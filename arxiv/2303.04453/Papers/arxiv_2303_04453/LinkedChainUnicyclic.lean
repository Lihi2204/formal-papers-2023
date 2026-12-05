module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453,
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_04453.ImplicitChordalBipartite

import PaperLib.Combinatorics.HereditaryGraph.ChordalBipartiteSpeed
import Mathlib.Tactic.FinCases
import Papers.arxiv_2303_04453.FactorialProperties
import Papers.arxiv_2303_04453.Preliminaries

/-!
# Linked Chain Graphs, $D_k$-Free, and Chain-Free Chordal Bipartite Implicit Representations

This module formalizes the remainder of Subsection 4.3 (*Subclasses of chordal bipartite graphs*,
`main.tex` lines 973–1097) of Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, and
Viktor Zamaraev, *Graph parameters, implicit representations and factorial properties*
(`arXiv:2303.04453`). All proofs in this module rely exclusively on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04453.IsLinkedChainGraph.isChordalBipartite`,
  `Papers.arxiv_2303_04453.IsLinkedChainGraph.isInducedSubgraphFree_s222`,
  `Papers.arxiv_2303_04453.unbounded_symmDiff_linkedChainGraph`,
  `Papers.arxiv_2303_04453.unbounded_symmDiff_s222Free_chordalBipartite`: linked chain graphs are
  $S_{2,2,2}$-free chordal bipartite and have unbounded symmetric difference (`main.tex` lines
  973–978).
- `Papers.arxiv_2303_04453.thm_dk_free`,
  `Papers.arxiv_2303_04453.admitsImplicitRepresentation_graphQFree_chordalBipartite`,
  `Papers.arxiv_2303_04453.admitsImplicitRepresentation_graphAFree_chordalBipartite`,
  `Papers.arxiv_2303_04453.not_hasAtMostFactorialSpeed_dkFree_bipartite`,
  `Papers.arxiv_2303_04453.not_admitsImplicitRepresentation_dkFree_bipartite`: Theorem
  `\label{thm:dk-free}` (`main.tex` lines 1024–1052) for $D_k$-free, $Q$-free, and $A$-free chordal
  bipartite graphs.
- `Papers.arxiv_2303_04453.admitsImplicitRepresentation_universalChainFree_chordalBipartite`,
  `Papers.arxiv_2303_04453.thm_chain_free_chordal_bipartite`: chordal bipartite graphs avoiding a
  fixed chain graph admit an implicit representation (`main.tex` lines 1054–1097).
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

/-! ### 1. Linked Chain Graphs and Unbounded Symmetric Difference -/

section LinkedChainGraphs

private lemma no_matching_two_of_isChainGraph_union {V : Type*} {G : SimpleGraph V}
    {A D : Set V} (hAD : Disjoint A D) (hA : G.IsIndepSet A) (hD : G.IsIndepSet D)
    (hch : (G.induce (A ∪ D)).IsChainGraph)
    {x₀ x₁ y₀ y₁ : V} (hx₀ : x₀ ∈ A) (hx₁ : x₁ ∈ A) (hy₀ : y₀ ∈ D) (hy₁ : y₁ ∈ D)
    (hx_ne : x₀ ≠ x₁) (hy_ne : y₀ ≠ y₁)
    (h00 : G.Adj x₀ y₀) (h11 : G.Adj x₁ y₁) (hn01 : ¬ G.Adj x₀ y₁) (hn10 : ¬ G.Adj x₁ y₀) :
    False := by
  have hfree := (isChainGraph_induce_union_iff G hAD hA hD).mp hch
  let topF : Fin 2 → A := fun i ↦ if i = 0 then ⟨x₀, hx₀⟩ else ⟨x₁, hx₁⟩
  let botF : Fin 2 → D := fun j ↦ if j = 0 then ⟨y₀, hy₀⟩ else ⟨y₁, hy₁⟩
  have htop_inj : Function.Injective topF := fun i₁ i₂ h ↦ by
    have hv : (topF i₁).1 = (topF i₂).1 := congrArg Subtype.val h
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp [topF] at hv <;>
      first | rfl | exact (hx_ne hv).elim | exact (hx_ne hv.symm).elim
  have hbot_inj : Function.Injective botF := fun j₁ j₂ h ↦ by
    have hv : (botF j₁).1 = (botF j₂).1 := congrArg Subtype.val h
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp [botF] at hv <;>
      first | rfl | exact (hy_ne hv).elim | exact (hy_ne hv.symm).elim
  refine ((BipartiteGraph.isInducedSubgraphFree_iff _ _).mp hfree).false
    ⟨⟨topF, htop_inj⟩, ⟨botF, hbot_inj⟩, fun {i j} ↦ ?_⟩
  change G.Adj (topF i).1 (botF j).1 ↔ (BipartiteGraph.matching 2).Adj i j
  fin_cases i <;> fin_cases j <;> dsimp [topF, botF]
  · exact iff_of_true h00 (by simp)
  · exact iff_of_false hn01 (by simp)
  · exact iff_of_false hn10 (by simp)
  · exact iff_of_true h11 (by simp)

/-- Every linked chain graph is chordal bipartite (`main.tex` lines 976–978). -/
theorem IsLinkedChainGraph.isChordalBipartite {V : Type*} {G : SimpleGraph V}
    (hG : IsLinkedChainGraph G) : G.IsChordalBipartite := by
  obtain ⟨A, B, C, hAB, hAC, _, huniv, hbip, hchB, hchC⟩ := isLinkedChainGraph_iff.mp hG
  have hA_ind : G.IsIndepSet A := fun _ hx _ hy _ hadj ↦
    Set.disjoint_left.mp hbip.disjoint hy (hbip.mem_of_mem_adj hx hadj)
  have hBC_ind : G.IsIndepSet (B ∪ C) := fun _ hx _ hy _ hadj ↦
    Set.disjoint_left.mp hbip.symm.disjoint hy (hbip.symm.mem_of_mem_adj hx hadj)
  have hB_ind : G.IsIndepSet B := hBC_ind.mono Set.subset_union_left
  have hC_ind : G.IsIndepSet C := hBC_ind.mono Set.subset_union_right
  rw [isChordalBipartite_iff_forall_isEmpty_cycleGraph_embedding]
  refine ⟨hbip.isBipartite, fun m hm6 ↦ ⟨fun f₀ ↦ ?_⟩⟩
  let shift_iso : cycleGraph m ≃g cycleGraph m :=
    { toEquiv :=
        { toFun := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
          invFun := fun i ↦ ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          left_inv := fun ⟨i, hi⟩ ↦ Fin.ext (by
            dsimp
            by_cases hlast : i + 1 = m
            · rw [hlast, Nat.mod_self]; simp; omega
            · have hm1 : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm1, show i + 1 + m - 1 = i + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi])
          right_inv := fun ⟨i, hi⟩ ↦ Fin.ext (by
            dsimp
            by_cases h0 : i = 0
            · subst h0; simp only [zero_add, Nat.self_sub_mod]
              rw [show m - 1 + 1 = m by omega, Nat.mod_self]
            · have hm1 : (i + m - 1) % m = i - 1 := by
                rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hm1, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]) }
      map_rel_iff' := by
        intro ⟨i, hi⟩ ⟨j, hj⟩
        have cadj : ∀ a b : Fin m, (cycleGraph m).Adj a b ↔
            (a.1 + 1) % m = b.1 ∨ (b.1 + 1) % m = a.1 := fun a b ↦ by
          rw [cycleGraph_adj']
          have step : ∀ x y : Fin m, (y - x).1 = 1 ↔ (x.1 + 1) % m = y.1 := fun x y ↦ by
            rcases Nat.lt_or_ge y.1 x.1 with hlt | hge
            · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]
              by_cases hx_end : x.1 + 1 = m
              · rw [hx_end, Nat.mod_self]; omega
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)]
              rcases (by omega : x.1 + 1 < m ∨ x.1 + 1 = m) with h1 | h2
              · rw [Nat.mod_eq_of_lt h1]; omega
              · rw [h2, Nat.mod_self]; omega
          rw [step b a, step a b, or_comm]
        rw [cadj, cadj]; dsimp
        have mod_inj : ∀ x < m, ∀ y < m, (x + 1) % m = (y + 1) % m ↔ x = y := fun x hx y hy ↦ by
          refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
          by_cases hx1 : x + 1 = m <;> by_cases hy1 : y + 1 = m
          · omega
          · rw [hx1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [hy1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
        rw [mod_inj ((i + 1) % m) (Nat.mod_lt _ (by omega)) j hj,
          mod_inj ((j + 1) % m) (Nat.mod_lt _ (by omega)) i hi] }
  have hex_f : ∃ f : cycleGraph m ↪g G, f ⟨0, by omega⟩ ∈ A := by
    rcases (Set.mem_union (f₀ ⟨0, by omega⟩) A (B ∪ C)).mp (huniv ▸ Set.mem_univ _) with hA | hBC
    · exact ⟨f₀, hA⟩
    · refine ⟨f₀.comp shift_iso.toEmbedding, ?_⟩
      have hadj01 : (cycleGraph m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        rw [cycleGraph_adj']; right
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (Nat.zero_le 1))]; rfl
      have h1 : shift_iso ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp [shift_iso]; exact Nat.mod_eq_of_lt (by omega : 1 < m))
      change f₀ (shift_iso ⟨0, by omega⟩) ∈ A
      rw [h1]
      exact hbip.symm.mem_of_mem_adj hBC (f₀.map_rel_iff.mpr hadj01)
  obtain ⟨f, hf0⟩ := hex_f
  have cyc_adj : ∀ i j : ℕ, (hi : i < m) → (hj : j < m) →
      (G.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩) ↔ (i + 1) % m = j ∨ (j + 1) % m = i) := by
    intro i j hi hj
    rw [f.map_rel_iff, cycleGraph_adj']
    have step : ∀ x y : Fin m, (y - x).1 = 1 ↔ (x.1 + 1) % m = y.1 := fun x y ↦ by
      rcases Nat.lt_or_ge y.1 x.1 with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]
        by_cases hx_end : x.1 + 1 = m
        · rw [hx_end, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)]
        rcases (by omega : x.1 + 1 < m ∨ x.1 + 1 = m) with h1 | h2
        · rw [Nat.mod_eq_of_lt h1]; omega
        · rw [h2, Nat.mod_self]; omega
    rw [step ⟨j, hj⟩ ⟨i, hi⟩, step ⟨i, hi⟩ ⟨j, hj⟩, or_comm]
  have step_adj : ∀ k : ℕ, (hk : k + 1 < m) → G.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) :=
    fun k hk ↦ (cyc_adj k (k + 1) (by omega) hk).mpr (Or.inl (Nat.mod_eq_of_lt hk))
  have hf1 : f ⟨1, by omega⟩ ∈ B ∪ C := hbip.mem_of_mem_adj hf0 (step_adj 0 (by omega))
  have hf2 : f ⟨2, by omega⟩ ∈ A := hbip.symm.mem_of_mem_adj hf1 (step_adj 1 (by omega))
  have hf3 : f ⟨3, by omega⟩ ∈ B ∪ C := hbip.mem_of_mem_adj hf2 (step_adj 2 (by omega))
  have hf4 : f ⟨4, by omega⟩ ∈ A := hbip.symm.mem_of_mem_adj hf3 (step_adj 3 (by omega))
  have hf5 : f ⟨5, by omega⟩ ∈ B ∪ C := hbip.mem_of_mem_adj hf4 (step_adj 4 (by omega))
  have f_ne : ∀ i j : ℕ, (hi : i < m) → (hj : j < m) → i ≠ j → f ⟨i, hi⟩ ≠ f ⟨j, hj⟩ :=
    fun _ _ _ _ hne heq ↦ hne (congrArg Fin.val (f.injective heq))
  have nadj_03 : ¬ G.Adj (f ⟨0, by omega⟩) (f ⟨3, by omega⟩) := by
    rw [cyc_adj 0 3 (by omega) (by omega), Nat.mod_eq_of_lt (by omega : 1 < m)]
    rcases (by omega : 4 < m ∨ 4 = m) with h1 | h2
    · rw [Nat.mod_eq_of_lt h1]; omega
    · omega
  have nadj_41 : ¬ G.Adj (f ⟨4, by omega⟩) (f ⟨1, by omega⟩) := by
    rw [cyc_adj 4 1 (by omega) (by omega), Nat.mod_eq_of_lt (by omega : 2 < m),
      Nat.mod_eq_of_lt (by omega : 5 < m)]
    omega
  have nadj_25 : ¬ G.Adj (f ⟨2, by omega⟩) (f ⟨5, by omega⟩) := by
    rw [cyc_adj 2 5 (by omega) (by omega), Nat.mod_eq_of_lt (by omega : 3 < m)]
    rcases (by omega : 6 < m ∨ 6 = m) with h1 | h2
    · rw [Nat.mod_eq_of_lt h1]; omega
    · rw [← h2, Nat.mod_self]; omega
  have pair_01 : ∀ {D : Set V}, Disjoint A D → G.IsIndepSet D →
      (G.induce (A ∪ D)).IsChainGraph → f ⟨1, by omega⟩ ∈ D → f ⟨3, by omega⟩ ∈ D → False :=
    fun hAD hD hch h1D h3D ↦
      no_matching_two_of_isChainGraph_union hAD hA_ind hD hch hf0 hf4 h1D h3D
        (f_ne 0 4 (by omega) (by omega) (by decide))
        (f_ne 1 3 (by omega) (by omega) (by decide))
        (step_adj 0 (by omega)) (step_adj 3 (by omega)).symm nadj_03 nadj_41
  have pair_02 : ∀ {D : Set V}, Disjoint A D → G.IsIndepSet D →
      (G.induce (A ∪ D)).IsChainGraph → f ⟨1, by omega⟩ ∈ D → f ⟨5, by omega⟩ ∈ D → False :=
    fun hAD hD hch h1D h5D ↦
      no_matching_two_of_isChainGraph_union hAD hA_ind hD hch hf2 hf4 h1D h5D
        (f_ne 2 4 (by omega) (by omega) (by decide))
        (f_ne 1 5 (by omega) (by omega) (by decide))
        (step_adj 1 (by omega)).symm (step_adj 4 (by omega)) nadj_25 nadj_41
  have pair_12 : ∀ {D : Set V}, Disjoint A D → G.IsIndepSet D →
      (G.induce (A ∪ D)).IsChainGraph → f ⟨3, by omega⟩ ∈ D → f ⟨5, by omega⟩ ∈ D → False := by
    intro D hAD hD hch h3D h5D
    by_cases hm_eq6 : m = 6
    · have hadj_05 : G.Adj (f ⟨0, by omega⟩) (f ⟨5, by omega⟩) := by
        rw [cyc_adj 0 5 (by omega) (by omega)]; right; subst hm_eq6; rfl
      exact no_matching_two_of_isChainGraph_union hAD hA_ind hD hch hf2 hf0 h3D h5D
        (f_ne 2 0 (by omega) (by omega) (by decide))
        (f_ne 3 5 (by omega) (by omega) (by decide))
        (step_adj 2 (by omega)) hadj_05 nadj_25 nadj_03
    · have hm7 : 7 ≤ m := by omega
      have hadj_56 := step_adj 5 (by omega)
      have hf6 : f ⟨6, by omega⟩ ∈ A := hbip.symm.mem_of_mem_adj hf5 hadj_56
      have nadj_63 : ¬ G.Adj (f ⟨6, by omega⟩) (f ⟨3, by omega⟩) := by
        rw [cyc_adj 6 3 (by omega) (by omega), Nat.mod_eq_of_lt (by omega : 4 < m)]
        rcases (by omega : 7 < m ∨ 7 = m) with h1 | h2
        · rw [Nat.mod_eq_of_lt h1]; omega
        · rw [← h2, Nat.mod_self]; omega
      exact no_matching_two_of_isChainGraph_union hAD hA_ind hD hch hf2 hf6 h3D h5D
        (f_ne 2 6 (by omega) (by omega) (by decide))
        (f_ne 3 5 (by omega) (by omega) (by decide))
        (step_adj 2 (by omega)) hadj_56.symm nadj_25 nadj_63
  rcases hf1 with h1B | h1C <;> rcases hf3 with h3B | h3C <;> rcases hf5 with h5B | h5C
  · exact pair_01 hAB hB_ind hchB h1B h3B
  · exact pair_01 hAB hB_ind hchB h1B h3B
  · exact pair_02 hAB hB_ind hchB h1B h5B
  · exact pair_12 hAC hC_ind hchC h3C h5C
  · exact pair_12 hAB hB_ind hchB h3B h5B
  · exact pair_02 hAC hC_ind hchC h1C h5C
  · exact pair_01 hAC hC_ind hchC h1C h3C
  · exact pair_01 hAC hC_ind hchC h1C h3C

/-- Every linked chain graph is $S_{2,2,2}$-free (`main.tex` lines 976–978). -/
theorem IsLinkedChainGraph.isInducedSubgraphFree_s222 {V : Type*} {G : SimpleGraph V}
    (hG : IsLinkedChainGraph G) :
    G.IsInducedSubgraphFree (subdividedThreeStar 2 2 2) := by
  obtain ⟨A, B, C, hAB, hAC, _, huniv, hbip, hchB, hchC⟩ := isLinkedChainGraph_iff.mp hG
  have hA_ind : G.IsIndepSet A := fun _ hx _ hy _ hadj ↦
    Set.disjoint_left.mp hbip.disjoint hy (hbip.mem_of_mem_adj hx hadj)
  have hBC_ind : G.IsIndepSet (B ∪ C) := fun _ hx _ hy _ hadj ↦
    Set.disjoint_left.mp hbip.symm.disjoint hy (hbip.symm.mem_of_mem_adj hx hadj)
  have hB_ind : G.IsIndepSet B := hBC_ind.mono Set.subset_union_left
  have hC_ind : G.IsIndepSet C := hBC_ind.mono Set.subset_union_right
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let u : Fin 3 → Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2)
    | 0 => some (.inl 0) | 1 => some (.inr (.inl 0)) | 2 => some (.inr (.inr 0))
  let w : Fin 3 → Option (Fin 2 ⊕ Fin 2 ⊕ Fin 2)
    | 0 => some (.inl 1) | 1 => some (.inr (.inl 1)) | 2 => some (.inr (.inr 1))
  have hcu : ∀ r : Fin 3, G.Adj (f none) (f (u r)) := fun r ↦
    f.map_rel_iff.mpr (by fin_cases r <;> decide)
  have huw_iff : ∀ r s : Fin 3, G.Adj (f (u r)) (f (w s)) ↔ r = s := fun r s ↦
    f.map_rel_iff.trans (by fin_cases r <;> fin_cases s <;> decide)
  have hu_ne : ∀ {r s : Fin 3}, r ≠ s → f (u r) ≠ f (u s) := fun {r s} hrs heq ↦ by
    have := f.injective heq
    fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | cases this
  have hw_ne : ∀ {r s : Fin 3}, r ≠ s → f (w r) ≠ f (w s) := fun {r s} hrs heq ↦ by
    have := f.injective heq
    fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | cases this
  rcases (Set.mem_union (f none) A (B ∪ C)).mp (huniv ▸ Set.mem_univ _) with hcA | hcBC
  · have huBC : ∀ r, f (u r) ∈ B ∪ C := fun r ↦ hbip.mem_of_mem_adj hcA (hcu r)
    have hwA : ∀ r, f (w r) ∈ A := fun r ↦
      hbip.symm.mem_of_mem_adj (huBC r) ((huw_iff r r).mpr rfl)
    have ref_pair : ∀ (r s : Fin 3) {D : Set V}, r ≠ s → Disjoint A D → G.IsIndepSet D →
        (G.induce (A ∪ D)).IsChainGraph → f (u r) ∈ D → f (u s) ∈ D → False :=
      fun r s {_} hrs hAD hD hch hrD hsD ↦
        no_matching_two_of_isChainGraph_union hAD hA_ind hD hch (hwA r) (hwA s) hrD hsD
          (hw_ne hrs) (hu_ne hrs)
          ((huw_iff r r).mpr rfl).symm ((huw_iff s s).mpr rfl).symm
          (mt Adj.symm (mt (huw_iff s r).mp hrs.symm))
          (mt Adj.symm (mt (huw_iff r s).mp hrs))
    rcases huBC 0 with h0B | h0C <;> rcases huBC 1 with h1B | h1C <;>
      rcases huBC 2 with h2B | h2C
    · exact ref_pair 0 1 (by decide) hAB hB_ind hchB h0B h1B
    · exact ref_pair 0 1 (by decide) hAB hB_ind hchB h0B h1B
    · exact ref_pair 0 2 (by decide) hAB hB_ind hchB h0B h2B
    · exact ref_pair 1 2 (by decide) hAC hC_ind hchC h1C h2C
    · exact ref_pair 1 2 (by decide) hAB hB_ind hchB h1B h2B
    · exact ref_pair 0 2 (by decide) hAC hC_ind hchC h0C h2C
    · exact ref_pair 0 1 (by decide) hAC hC_ind hchC h0C h1C
    · exact ref_pair 0 1 (by decide) hAC hC_ind hchC h0C h1C
  · have huA : ∀ r, f (u r) ∈ A := fun r ↦ hbip.symm.mem_of_mem_adj hcBC (hcu r)
    have hwBC : ∀ r, f (w r) ∈ B ∪ C := fun r ↦
      hbip.mem_of_mem_adj (huA r) ((huw_iff r r).mpr rfl)
    have ref_pair : ∀ (r s : Fin 3) {D : Set V}, r ≠ s → Disjoint A D → G.IsIndepSet D →
        (G.induce (A ∪ D)).IsChainGraph → f (w r) ∈ D → f (w s) ∈ D → False :=
      fun r s {_} hrs hAD hD hch hrD hsD ↦
        no_matching_two_of_isChainGraph_union hAD hA_ind hD hch (huA r) (huA s) hrD hsD
          (hu_ne hrs) (hw_ne hrs)
          ((huw_iff r r).mpr rfl) ((huw_iff s s).mpr rfl)
          (mt (huw_iff r s).mp hrs) (mt (huw_iff s r).mp hrs.symm)
    rcases hwBC 0 with h0B | h0C <;> rcases hwBC 1 with h1B | h1C <;>
      rcases hwBC 2 with h2B | h2C
    · exact ref_pair 0 1 (by decide) hAB hB_ind hchB h0B h1B
    · exact ref_pair 0 1 (by decide) hAB hB_ind hchB h0B h1B
    · exact ref_pair 0 2 (by decide) hAB hB_ind hchB h0B h2B
    · exact ref_pair 1 2 (by decide) hAC hC_ind hchC h1C h2C
    · exact ref_pair 1 2 (by decide) hAB hB_ind hchB h1B h2B
    · exact ref_pair 0 2 (by decide) hAC hC_ind hchC h0C h2C
    · exact ref_pair 0 1 (by decide) hAC hC_ind hchC h0C h1C
    · exact ref_pair 0 1 (by decide) hAC hC_ind hchC h0C h1C

private abbrev lcgVert (s : ℕ) :=
  (Fin s × Fin s × Fin (s * s + 1)) ⊕ Fin (s * (s * s + 1) - 1) ⊕ Fin (s * (s * s + 1) - 1)

private def lcgBVal {s : ℕ} (a : Fin s × Fin s × Fin (s * s + 1)) : ℕ :=
  a.1.1 * (s * s + 1) + a.2.2.1

private def lcgCVal {s : ℕ} (a : Fin s × Fin s × Fin (s * s + 1)) : ℕ :=
  a.2.1.1 * (s * s + 1) + (s * a.2.2.1) % (s * s + 1)

private def linkedChainWitness (s : ℕ) : SimpleGraph (lcgVert s) where
  Adj x y :=
    match x, y with
    | .inl a, .inr (.inl b) | .inr (.inl b), .inl a => lcgBVal a ≤ b.1
    | .inl a, .inr (.inr c) | .inr (.inr c), .inl a => lcgCVal a ≤ c.1
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with a₁ | (b₁ | c₁) <;> rcases y with a₂ | (b₂ | c₂) <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with a | (b | c) <;> exact h⟩

private lemma isLinkedChainGraph_linkedChainWitness (s : ℕ) :
    IsLinkedChainGraph (linkedChainWitness s) := by
  let V := lcgVert s
  let G := linkedChainWitness s
  let A : Set V := Set.range Sum.inl
  let B : Set V := Set.range (Sum.inr ∘ Sum.inl)
  let C : Set V := Set.range (Sum.inr ∘ Sum.inr)
  have hAB : Disjoint A B := Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h)
  have hAC : Disjoint A C := Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h)
  have hBC : Disjoint B C := Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h)
  have huniv : A ∪ (B ∪ C) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, C, Set.mem_range,
      Function.comp_apply]
    rcases x with a | (b | c)
    exacts [Or.inl ⟨a, rfl⟩, Or.inr (Or.inl ⟨b, rfl⟩), Or.inr (Or.inr ⟨c, rfl⟩)]
  have hbip : G.IsBipartiteWith A (B ∪ C) :=
    ⟨Disjoint.union_right hAB hAC, fun {x y} hadj ↦ by
      rcases x with a₁ | (b₁ | c₁) <;> rcases y with a₂ | (b₂ | c₂)
      · exact False.elim hadj
      · exact Or.inl ⟨⟨a₁, rfl⟩, Or.inl ⟨b₂, rfl⟩⟩
      · exact Or.inl ⟨⟨a₁, rfl⟩, Or.inr ⟨c₂, rfl⟩⟩
      · exact Or.inr ⟨Or.inl ⟨b₁, rfl⟩, ⟨a₂, rfl⟩⟩
      · exact False.elim hadj
      · exact False.elim hadj
      · exact Or.inr ⟨Or.inr ⟨c₁, rfl⟩, ⟨a₂, rfl⟩⟩
      · exact False.elim hadj
      · exact False.elim hadj⟩
  have hchB : (G.induce (A ∪ B)).IsChainGraph := by
    rw [isChainGraph_iff_exists_isNestedBipartition]
    let UB : Set (A ∪ B : Set V) := {z | z.1 ∈ B}
    let WA : Set (A ∪ B : Set V) := {z | z.1 ∈ A}
    refine ⟨UB, WA, isNestedBipartition_of_left
      ⟨hAB.symm.preimage Subtype.val, fun {x y} hadj ↦ ?_⟩
      (Set.eq_univ_of_forall fun z ↦ z.2.symm) fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    · rcases x.2 with ⟨a₁, hx⟩ | ⟨b₁, hx⟩ <;> rcases y.2 with ⟨a₂, hy⟩ | ⟨b₂, hy⟩
      · change G.Adj x.1 y.1 at hadj; rw [← hx, ← hy] at hadj; exact False.elim hadj
      · exact Or.inr ⟨⟨a₁, hx⟩, ⟨b₂, hy⟩⟩
      · exact Or.inl ⟨⟨b₁, hx⟩, ⟨a₂, hy⟩⟩
      · change G.Adj x.1 y.1 at hadj; rw [← hx, ← hy] at hadj; exact False.elim hadj
    · obtain ⟨b₁, hb₁⟩ := hx₁; obtain ⟨b₂, hb₂⟩ := hx₂
      rcases le_total b₁.1 b₂.1 with hle | hge
      · refine Or.inl fun z hz ↦ ?_
        change G.Adj x₁.1 z.1 at hz; change G.Adj x₂.1 z.1
        rw [← hb₁] at hz; rw [← hb₂]
        rcases hz_eq : z.1 with a | (_ | _)
        · rw [hz_eq] at hz; exact Nat.le_trans hz hle
        · rw [hz_eq] at hz; exact False.elim hz
        · rw [hz_eq] at hz; exact False.elim hz
      · refine Or.inr fun z hz ↦ ?_
        change G.Adj x₂.1 z.1 at hz; change G.Adj x₁.1 z.1
        rw [← hb₂] at hz; rw [← hb₁]
        rcases hz_eq : z.1 with a | (_ | _)
        · rw [hz_eq] at hz; exact Nat.le_trans hz hge
        · rw [hz_eq] at hz; exact False.elim hz
        · rw [hz_eq] at hz; exact False.elim hz
  have hchC : (G.induce (A ∪ C)).IsChainGraph := by
    rw [isChainGraph_iff_exists_isNestedBipartition]
    let UC : Set (A ∪ C : Set V) := {z | z.1 ∈ C}
    let WA : Set (A ∪ C : Set V) := {z | z.1 ∈ A}
    refine ⟨UC, WA, isNestedBipartition_of_left
      ⟨hAC.symm.preimage Subtype.val, fun {x y} hadj ↦ ?_⟩
      (Set.eq_univ_of_forall fun z ↦ z.2.symm) fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    · rcases x.2 with ⟨a₁, hx⟩ | ⟨c₁, hx⟩ <;> rcases y.2 with ⟨a₂, hy⟩ | ⟨c₂, hy⟩
      · change G.Adj x.1 y.1 at hadj; rw [← hx, ← hy] at hadj; exact False.elim hadj
      · exact Or.inr ⟨⟨a₁, hx⟩, ⟨c₂, hy⟩⟩
      · exact Or.inl ⟨⟨c₁, hx⟩, ⟨a₂, hy⟩⟩
      · change G.Adj x.1 y.1 at hadj; rw [← hx, ← hy] at hadj; exact False.elim hadj
    · obtain ⟨c₁, hc₁⟩ := hx₁; obtain ⟨c₂, hc₂⟩ := hx₂
      rcases le_total c₁.1 c₂.1 with hle | hge
      · refine Or.inl fun z hz ↦ ?_
        change G.Adj x₁.1 z.1 at hz; change G.Adj x₂.1 z.1
        rw [← hc₁] at hz; rw [← hc₂]
        rcases hz_eq : z.1 with a | (_ | _)
        · rw [hz_eq] at hz; exact Nat.le_trans hz hle
        · rw [hz_eq] at hz; exact False.elim hz
        · rw [hz_eq] at hz; exact False.elim hz
      · refine Or.inr fun z hz ↦ ?_
        change G.Adj x₂.1 z.1 at hz; change G.Adj x₁.1 z.1
        rw [← hc₂] at hz; rw [← hc₁]
        rcases hz_eq : z.1 with a | (_ | _)
        · rw [hz_eq] at hz; exact Nat.le_trans hz hge
        · rw [hz_eq] at hz; exact False.elim hz
        · rw [hz_eq] at hz; exact False.elim hz
  exact isLinkedChainGraph_iff.mpr ⟨A, B, C, hAB, hAC, hBC, huniv, hbip, hchB, hchC⟩

private lemma mul_inv_mod_sq_add_one {s w : ℕ} (hs : 1 ≤ s) (hw : w < s * s + 1) :
    (s * (((s * s + 1 - s) * w) % (s * s + 1))) % (s * s + 1) = w := by
  let Q := s * s + 1
  have hunit : (s * (Q - s)) % Q = 1 := by
    have hsq : s ≤ s * s := Nat.le_mul_self s
    have heq : s * (Q - s) = (s - 1) * Q + 1 := by
      dsimp only [Q]
      zify [hs, hsq, (by omega : s ≤ s * s + 1)]
      ring
    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by dsimp [Q]; omega)]
  change (s * (((Q - s) * w) % Q)) % Q = w
  rw [Nat.mul_mod s, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
    Nat.mul_mod (s * (Q - s)), hunit, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hw]

private lemma lcg_dist_sum_ge {s : ℕ} (hs : 2 ≤ s)
    {a₁ a₂ : Fin s × Fin s × Fin (s * s + 1)} (hne : a₁ ≠ a₂) :
    s ≤ ((lcgBVal a₁ : ℤ) - lcgBVal a₂).natAbs + ((lcgCVal a₁ : ℤ) - lcgCVal a₂).natAbs := by
  by_contra hlt
  let Q : ℕ := s * s + 1
  let db : ℤ := (lcgBVal a₁ : ℤ) - lcgBVal a₂
  let dc : ℤ := (lcgCVal a₁ : ℤ) - lcgCVal a₂
  have hdb_lt : db.natAbs < s := by omega
  have hdc_lt : dc.natAbs < s := by omega
  have hmod : ∀ a : Fin s × Fin s × Fin Q, ((lcgCVal a : ℤ) - s * lcgBVal a) % Q = 0 := fun a ↦ by
    have hb_mod : (lcgBVal a) % Q = a.2.2.1 := by
      dsimp only [lcgBVal]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.2.2.2]
    have hc_mod : (lcgCVal a) % Q = (s * a.2.2.1) % Q := by
      dsimp only [lcgCVal]
      rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
    have hnat : (lcgCVal a) % Q = (s * lcgBVal a) % Q := by
      rw [hc_mod, ← hb_mod, Nat.mul_mod s (lcgBVal a % Q), Nat.mod_mod, ← Nat.mul_mod]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hnat)
  have hdvd : (Q : ℤ) ∣ (dc - s * db) := by
    have hdiff : dc - s * db =
        ((lcgCVal a₁ : ℤ) - s * lcgBVal a₁) - ((lcgCVal a₂ : ℤ) - s * lcgBVal a₂) := by
      dsimp [db, dc]; ring
    rw [hdiff]
    exact dvd_sub (Int.dvd_of_emod_eq_zero (hmod a₁)) (Int.dvd_of_emod_eq_zero (hmod a₂))
  obtain ⟨q, hq⟩ := hdvd
  have hdb_abs : -(s : ℤ) + 1 ≤ db ∧ db ≤ (s : ℤ) - 1 := by
    have := Int.abs_eq_natAbs db; omega
  have hdc_abs : -(s : ℤ) + 1 ≤ dc ∧ dc ≤ (s : ℤ) - 1 := by
    have := Int.abs_eq_natAbs dc; omega
  have hbound1 : -((Q : ℤ) - 1) ≤ dc - s * db := by dsimp [Q]; nlinarith
  have hbound2 : dc - s * db ≤ (Q : ℤ) - 1 := by dsimp [Q]; nlinarith
  have hq0 : q = 0 := by
    by_contra hq_ne
    rcases lt_or_gt_of_ne hq_ne with hqn | hqp
    · have : q ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q := by omega
      nlinarith
  have hzero : dc = s * db := by rw [hq0, mul_zero] at hq; linarith
  have hdb0 : db = 0 := by
    by_contra hdb_ne
    rcases lt_or_gt_of_ne hdb_ne with hbn | hbp
    · have : db ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ db := by omega
      nlinarith
  have hdc0 : dc = 0 := by rw [hdb0, mul_zero] at hzero; exact hzero
  have hb_eq : lcgBVal a₁ = lcgBVal a₂ := by dsimp [db] at hdb0; omega
  have hc_eq : lcgCVal a₁ = lcgCVal a₂ := by dsimp [dc] at hdc0; omega
  have hr_eq : a₁.2.2 = a₂.2.2 := Fin.ext (by
    have h1 : lcgBVal a₁ % Q = a₁.2.2.1 := by
      dsimp [lcgBVal]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a₁.2.2.2]
    have h2 : lcgBVal a₂ % Q = a₂.2.2.1 := by
      dsimp [lcgBVal]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a₂.2.2.2]
    rw [← h1, ← h2, hb_eq])
  have hk1_eq : a₁.1 = a₂.1 := Fin.ext (by
    dsimp [lcgBVal] at hb_eq; rw [hr_eq] at hb_eq
    have hmul : a₁.1.1 * Q = a₂.1.1 * Q := by dsimp [Q]; omega
    exact Nat.eq_of_mul_eq_mul_right (by dsimp [Q]; positivity) hmul)
  have hk2_eq : a₁.2.1 = a₂.2.1 := Fin.ext (by
    dsimp [lcgCVal] at hc_eq; rw [hr_eq] at hc_eq
    have hmul : a₁.2.1.1 * Q = a₂.2.1.1 * Q := by dsimp [Q]; omega
    exact Nat.eq_of_mul_eq_mul_right (by dsimp [Q]; positivity) hmul)
  exact hne (Prod.ext hk1_eq (Prod.ext hk2_eq hr_eq))

/-- **Unbounded symmetric difference for linked chain graphs (`main.tex` lines 974–978)**: for
every `d : ℕ`, there exists a finite nonempty vertex type `V` and a linked chain graph
`H : SimpleGraph V` satisfying `d < H.symmDiff`. -/
theorem unbounded_symmDiff_linkedChainGraph (d : ℕ) :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (H : SimpleGraph V),
      IsLinkedChainGraph H ∧ d < H.symmDiff := by
  let s : ℕ := d + 3
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  let Q : ℕ := s * s + 1
  let M : ℕ := s * Q
  let V := lcgVert s
  let H := linkedChainWitness s
  have hneV : Nonempty V := ⟨.inl (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by positivity⟩)⟩
  refine ⟨V, inferInstance, hneV, H, isLinkedChainGraph_linkedChainWitness s, ?_⟩
  by_contra hle
  have hSD := (hasSymmDiffLE_iff H d).mp ((H.symmDiff_le_iff d).mp (not_lt.mp hle))
  have hcardV : 2 ≤ (Set.univ : Set V).ncard := by
    rw [Set.ncard_univ]
    have h1 : 2 ≤ Fintype.card V := by
      let f2 : Fin 2 → V := fun i ↦
        .inl (⟨i.1, by omega⟩, ⟨0, by omega⟩, ⟨0, by positivity⟩)
      have hf2 : Function.Injective f2 := fun i j h ↦ by
        have hv := Fin.mk.inj (Prod.mk.inj (Sum.inl.inj h)).1
        exact Fin.ext hv
      exact (Fintype.card_fin 2) ▸ Fintype.card_le_of_injective f2 hf2
    rwa [← Fintype.card_eq_nat_card]
  obtain ⟨x, _, y, _, hxy, hpair⟩ := hSD Set.univ (Set.toFinite _) hcardV
  have hpair_H : H.symmDiffPair x y ≤ d := by
    let isoUniv : H.induce Set.univ ≃g H :=
      { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
    have heq : (H.induce Set.univ).symmDiffPair ⟨x, trivial⟩ ⟨y, trivial⟩ = H.symmDiffPair x y :=
      (isoUniv.symmDiffPair_eq ⟨x, trivial⟩ ⟨y, trivial⟩).symm
    rwa [heq] at hpair
  suffices hbig : d + 1 ≤ H.symmDiffPair x y by omega
  have bVal_lt : ∀ a : Fin s × Fin s × Fin Q, lcgBVal a < M := fun a ↦ by
    dsimp [lcgBVal, M, Q]
    calc a.1.1 * (s * s + 1) + a.2.2.1
        < a.1.1 * (s * s + 1) + (s * s + 1) := Nat.add_lt_add_left a.2.2.2 _
      _ = (a.1.1 + 1) * (s * s + 1) := by ring
      _ ≤ s * (s * s + 1) := Nat.mul_le_mul_right _ a.1.2
  have cVal_lt : ∀ a : Fin s × Fin s × Fin Q, lcgCVal a < M := fun a ↦ by
    dsimp [lcgCVal, M, Q]
    have hmod_lt : (s * a.2.2.1) % (s * s + 1) < s * s + 1 := Nat.mod_lt _ (by positivity)
    calc a.2.1.1 * (s * s + 1) + (s * a.2.2.1) % (s * s + 1)
        < a.2.1.1 * (s * s + 1) + (s * s + 1) := Nat.add_lt_add_left hmod_lt _
      _ = (a.2.1.1 + 1) * (s * s + 1) := by ring
      _ ≤ s * (s * s + 1) := Nat.mul_le_mul_right _ a.2.1.2
  have sd_ge_of_inj : ∀ {k : ℕ} (g : Fin k → V), Function.Injective g →
      (∀ i : Fin k, g i ≠ x ∧ g i ≠ y ∧ (H.Adj x (g i) ↔ ¬ H.Adj y (g i))) →
      k ≤ H.symmDiffPair x y := fun {k} g hginj hgprop ↦ by
    rw [symmDiffPair_def]
    calc k = (Set.range g).ncard := by rw [Set.ncard_range_of_injective hginj, Nat.card_fin]
      _ ≤ {z : V | z ≠ x ∧ z ≠ y ∧ (H.Adj x z ↔ ¬ H.Adj y z)}.ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hgprop i) (Set.toFinite _)
  have bc_symmDiff_ge : ∀ (b₀ c₀ : Fin (M - 1)),
      d + 1 ≤ H.symmDiffPair (.inr (.inl b₀)) (.inr (.inr c₀)) := fun b₀ c₀ ↦ by
    let U_b : Set (Fin s × Fin s × Fin Q) := {a | lcgBVal a ≤ b₀.1}
    let V_c : Set (Fin s × Fin s × Fin Q) := {a | lcgCVal a ≤ c₀.1}
    have sd_uv : (U_b \ V_c).ncard + (V_c \ U_b).ncard ≤
        H.symmDiffPair (.inr (.inl b₀)) (.inr (.inr c₀)) := by
      rw [H.symmDiffPair_eq_add_ncard_sdiff_of_not_adj (by intro h; exact h)]
      have h1 : (U_b \ V_c).ncard ≤ (H.neighborSet (.inr (.inl b₀)) \
          H.neighborSet (.inr (.inr c₀))).ncard := by
        rw [← Set.ncard_image_of_injective (U_b \ V_c) Sum.inl_injective]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro _ ⟨a, ⟨haU, haV⟩, rfl⟩; exact ⟨haU, haV⟩
      have h2 : (V_c \ U_b).ncard ≤ (H.neighborSet (.inr (.inr c₀)) \
          H.neighborSet (.inr (.inl b₀))).ncard := by
        rw [← Set.ncard_image_of_injective (V_c \ U_b) Sum.inl_injective]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro _ ⟨a, ⟨haV, haU⟩, rfl⟩; exact ⟨haV, haU⟩
      exact Nat.add_le_add h1 h2
    have g2_bound : (s - 1) * Q ≤ c₀.1 → s - 1 ≤ (V_c \ U_b).ncard := fun hc_ge ↦ by
      let g2 : Fin (s - 1) → Fin s × Fin s × Fin Q :=
        fun j ↦ (⟨s - 1, by omega⟩, ⟨j.1, by omega⟩, ⟨Q - 1, by dsimp [Q]; omega⟩)
      have hg2_inj : Function.Injective g2 := fun j₁ j₂ h ↦
        Fin.ext (Fin.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1)
      have hg2_mem : Set.range g2 ⊆ V_c \ U_b := by
        rintro _ ⟨j, rfl⟩
        refine ⟨?_, ?_⟩
        · change j.1 * Q + (s * (Q - 1)) % Q ≤ c₀.1
          have hmod : (s * (Q - 1)) % Q < Q := Nat.mod_lt _ (by dsimp [Q]; positivity)
          have hj : j.1 + 1 ≤ s - 1 := by have := j.2; omega
          exact le_of_lt (calc j.1 * Q + (s * (Q - 1)) % Q
              < j.1 * Q + Q := Nat.add_lt_add_left hmod _
            _ = (j.1 + 1) * Q := by ring
            _ ≤ (s - 1) * Q := Nat.mul_le_mul_right Q hj
            _ ≤ c₀.1 := hc_ge)
        · change ¬ (s - 1) * Q + (Q - 1) ≤ b₀.1
          have hb_lt : b₀.1 < s * Q - 1 := b₀.2
          have hM_eq : (s - 1) * Q + (Q - 1) = s * Q - 1 := by
            have hs1 : 1 ≤ s := by omega
            have hQ1 : 1 ≤ Q := by dsimp [Q]; omega
            zify [hs1, hQ1, (by dsimp [Q]; nlinarith : 1 ≤ s * Q)]; ring
          omega
      rw [← Nat.card_fin (s - 1), ← Set.ncard_range_of_injective hg2_inj]
      exact Set.ncard_le_ncard hg2_mem (Set.toFinite _)
    by_cases hb_ltQ : b₀.1 < Q
    · let g0 : Fin (s - 1) → Fin s × Fin s × Fin Q :=
        fun j ↦ (⟨j.1 + 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by dsimp [Q]; positivity⟩)
      have hg0_inj : Function.Injective g0 := fun j₁ j₂ h ↦ by
        have := Fin.mk.inj (Prod.mk.inj h).1; exact Fin.ext (by omega)
      have hg0_mem : Set.range g0 ⊆ V_c \ U_b := by
        rintro _ ⟨j, rfl⟩
        refine ⟨by change 0 * Q + (s * 0) % Q ≤ c₀.1; simp, ?_⟩
        change ¬ (j.1 + 1) * Q + 0 ≤ b₀.1
        have : Q ≤ (j.1 + 1) * Q := Nat.le_mul_of_pos_left Q (by omega)
        omega
      have hge : s - 1 ≤ (V_c \ U_b).ncard := by
        rw [← Nat.card_fin (s - 1), ← Set.ncard_range_of_injective hg0_inj]
        exact Set.ncard_le_ncard hg0_mem (Set.toFinite _)
      have : d + 1 ≤ s - 1 := by dsimp [s]; omega
      omega
    · by_cases hc_lt_last : c₀.1 < (s - 1) * Q
      · let g1 : Fin Q → Fin s × Fin s × Fin Q :=
          fun r ↦ (⟨0, by omega⟩, ⟨s - 1, by omega⟩, r)
        have hg1_inj : Function.Injective g1 := fun r₁ r₂ h ↦
          (Prod.mk.inj (Prod.mk.inj h).2).2
        have hg1_mem : Set.range g1 ⊆ U_b \ V_c := by
          rintro _ ⟨r, rfl⟩
          refine ⟨by change 0 * Q + r.1 ≤ b₀.1; have := r.2; omega, ?_⟩
          change ¬ (s - 1) * Q + (s * r.1) % Q ≤ c₀.1
          omega
        have hge : Q ≤ (U_b \ V_c).ncard :=
          calc Q = (Set.range g1).ncard := by
                rw [Set.ncard_range_of_injective hg1_inj, Nat.card_fin]
            _ ≤ (U_b \ V_c).ncard := Set.ncard_le_ncard hg1_mem (Set.toFinite _)
        have : d + 1 ≤ Q := by dsimp [Q, s]; nlinarith
        omega
      · have hge := g2_bound (by omega)
        have : d + 1 ≤ s - 1 := by dsimp [s]; omega
        omega
  rcases x with a₁ | (b₁ | c₁) <;> rcases y with a₂ | (b₂ | c₂)
  · have ha_ne : a₁ ≠ a₂ := fun h ↦ hxy (congrArg Sum.inl h)
    have hsum := lcg_dist_sum_ge hs2 ha_ne
    let db : ℕ := ((lcgBVal a₁ : ℤ) - lcgBVal a₂).natAbs
    let dc : ℕ := ((lcgCVal a₁ : ℤ) - lcgCVal a₂).natAbs
    have hb_int : ∀ i : Fin db, min (lcgBVal a₁) (lcgBVal a₂) + i.1 < M - 1 := fun i ↦ by
      have h1 := bVal_lt a₁; have h2 := bVal_lt a₂
      have hi := i.2; dsimp [db] at hi; omega
    have hc_int : ∀ j : Fin dc, min (lcgCVal a₁) (lcgCVal a₂) + j.1 < M - 1 := fun j ↦ by
      have h1 := cVal_lt a₁; have h2 := cVal_lt a₂
      have hj := j.2; dsimp [dc] at hj; omega
    let gAA : Fin db ⊕ Fin dc → V := fun
      | .inl i => .inr (.inl ⟨min (lcgBVal a₁) (lcgBVal a₂) + i.1, hb_int i⟩)
      | .inr j => .inr (.inr ⟨min (lcgCVal a₁) (lcgCVal a₂) + j.1, hc_int j⟩)
    have hgAA_inj : Function.Injective gAA := by
      rintro (i₁ | j₁) (i₂ | j₂) h <;> dsimp [gAA] at h
      · have hv := Fin.mk.inj (Sum.inl.inj (Sum.inr.inj h))
        exact congrArg Sum.inl (Fin.ext (by omega))
      · cases Sum.inr.inj h
      · cases Sum.inr.inj h
      · have hv := Fin.mk.inj (Sum.inr.inj (Sum.inr.inj h))
        exact congrArg Sum.inr (Fin.ext (by omega))
    have hgAA_prop : ∀ u : Fin db ⊕ Fin dc,
        gAA u ≠ .inl a₁ ∧ gAA u ≠ .inl a₂ ∧
          (H.Adj (.inl a₁) (gAA u) ↔ ¬ H.Adj (.inl a₂) (gAA u)) := by
      rintro (i | j) <;> refine ⟨by simp [gAA], by simp [gAA], ?_⟩
      · change lcgBVal a₁ ≤ min (lcgBVal a₁) (lcgBVal a₂) + i.1 ↔
          ¬ lcgBVal a₂ ≤ min (lcgBVal a₁) (lcgBVal a₂) + i.1
        have hi := i.2; dsimp [db] at hi; omega
      · change lcgCVal a₁ ≤ min (lcgCVal a₁) (lcgCVal a₂) + j.1 ↔
          ¬ lcgCVal a₂ ≤ min (lcgCVal a₁) (lcgCVal a₂) + j.1
        have hj := j.2; dsimp [dc] at hj; omega
    rw [symmDiffPair_def]
    calc d + 1 ≤ s := by dsimp [s]; omega
      _ ≤ db + dc := hsum
      _ = (Set.range gAA).ncard := by
          rw [Set.ncard_range_of_injective hgAA_inj, Nat.card_sum, Nat.card_fin, Nat.card_fin]
      _ ≤ _ := Set.ncard_le_ncard (by rintro _ ⟨u, rfl⟩; exact hgAA_prop u) (Set.toFinite _)
  · let cand : Fin s → V := fun k₂ ↦ .inl (⟨0, by omega⟩, k₂, ⟨0, by positivity⟩)
    have hcand_adj : ∀ k₂ : Fin s, H.Adj (.inr (.inl b₂)) (cand k₂) := fun _ ↦ by
      change lcgBVal (⟨0, _⟩, _, ⟨0, _⟩) ≤ b₂.1; simp [lcgBVal]
    let S_cand : Set V := (Set.range cand) \ {.inl a₁}
    have hcand_inj : Function.Injective cand := fun _ _ h ↦
      (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).1
    have hS_ge : d + 1 ≤ S_cand.ncard := by
      have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.range cand) ({.inl a₁} : Set V)
      have h2 : (Set.range cand ∩ {.inl a₁}).ncard ≤ ({.inl a₁} : Set V).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      rw [Set.ncard_range_of_injective hcand_inj, Nat.card_fin] at h1
      rw [Set.ncard_singleton] at h2
      dsimp only [S_cand]; dsimp [s] at h1; omega
    have hS_sub : S_cand ⊆ {z : V | z ≠ .inl a₁ ∧ z ≠ .inr (.inl b₂) ∧
        (H.Adj (.inl a₁) z ↔ ¬ H.Adj (.inr (.inl b₂)) z)} := by
      rintro _ ⟨⟨k₂, rfl⟩, hne1⟩
      exact ⟨Set.mem_singleton_iff.not.mp hne1, by simp [cand],
        iff_of_false (by intro h; exact h) (not_not.mpr (hcand_adj k₂))⟩
    rw [symmDiffPair_def]
    exact hS_ge.trans (Set.ncard_le_ncard hS_sub (Set.toFinite _))
  · let cand : Fin s → V := fun k₁ ↦ .inl (k₁, ⟨0, by omega⟩, ⟨0, by positivity⟩)
    have hcand_adj : ∀ k₁ : Fin s, H.Adj (.inr (.inr c₂)) (cand k₁) := fun _ ↦ by
      change lcgCVal (_, ⟨0, _⟩, ⟨0, _⟩) ≤ c₂.1; simp [lcgCVal]
    let S_cand : Set V := (Set.range cand) \ {.inl a₁}
    have hcand_inj : Function.Injective cand := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1
    have hS_ge : d + 1 ≤ S_cand.ncard := by
      have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.range cand) ({.inl a₁} : Set V)
      have h2 : (Set.range cand ∩ {.inl a₁}).ncard ≤ ({.inl a₁} : Set V).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      rw [Set.ncard_range_of_injective hcand_inj, Nat.card_fin] at h1
      rw [Set.ncard_singleton] at h2
      dsimp only [S_cand]; dsimp [s] at h1; omega
    have hS_sub : S_cand ⊆ {z : V | z ≠ .inl a₁ ∧ z ≠ .inr (.inr c₂) ∧
        (H.Adj (.inl a₁) z ↔ ¬ H.Adj (.inr (.inr c₂)) z)} := by
      rintro _ ⟨⟨k₁, rfl⟩, hne1⟩
      exact ⟨Set.mem_singleton_iff.not.mp hne1, by simp [cand],
        iff_of_false (by intro h; exact h) (not_not.mpr (hcand_adj k₁))⟩
    rw [symmDiffPair_def]
    exact hS_ge.trans (Set.ncard_le_ncard hS_sub (Set.toFinite _))
  · let cand : Fin s → V := fun k₂ ↦ .inl (⟨0, by omega⟩, k₂, ⟨0, by positivity⟩)
    have hcand_adj : ∀ k₂ : Fin s, H.Adj (.inr (.inl b₁)) (cand k₂) := fun _ ↦ by
      change lcgBVal (⟨0, _⟩, _, ⟨0, _⟩) ≤ b₁.1; simp [lcgBVal]
    let S_cand : Set V := (Set.range cand) \ {.inl a₂}
    have hcand_inj : Function.Injective cand := fun _ _ h ↦
      (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).1
    have hS_ge : d + 1 ≤ S_cand.ncard := by
      have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.range cand) ({.inl a₂} : Set V)
      have h2 : (Set.range cand ∩ {.inl a₂}).ncard ≤ ({.inl a₂} : Set V).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      rw [Set.ncard_range_of_injective hcand_inj, Nat.card_fin] at h1
      rw [Set.ncard_singleton] at h2
      dsimp only [S_cand]; dsimp [s] at h1; omega
    have hS_sub : S_cand ⊆ {z : V | z ≠ .inr (.inl b₁) ∧ z ≠ .inl a₂ ∧
        (H.Adj (.inr (.inl b₁)) z ↔ ¬ H.Adj (.inl a₂) z)} := by
      rintro _ ⟨⟨k₂, rfl⟩, hne2⟩
      exact ⟨by simp [cand], Set.mem_singleton_iff.not.mp hne2,
        iff_of_true (hcand_adj k₂) (by intro h; exact h)⟩
    rw [symmDiffPair_def]
    exact hS_ge.trans (Set.ncard_le_ncard hS_sub (Set.toFinite _))
  · have hb_ne : b₁.1 ≠ b₂.1 := fun h ↦ hxy (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext h))
    let bm := max b₁.1 b₂.1
    have hbm_lt : bm < M := by have := b₁.2; have := b₂.2; dsimp [bm, M, Q]; omega
    let q_bm : Fin s := ⟨bm / Q, (Nat.div_lt_iff_lt_mul (by dsimp [Q]; positivity)).mpr
      (by dsimp [M] at hbm_lt; omega)⟩
    let r_bm : Fin Q := ⟨bm % Q, Nat.mod_lt _ (by dsimp [Q]; positivity)⟩
    have hval_bm : ∀ k₂ : Fin s, lcgBVal (q_bm, k₂, r_bm) = bm := fun _ ↦ by
      dsimp [lcgBVal, q_bm, r_bm, Q]
      have hdiv := Nat.div_add_mod bm (s * s + 1)
      linarith
    let gBB : Fin s → V := fun k₂ ↦ .inl (q_bm, k₂, r_bm)
    have hgBB_inj : Function.Injective gBB := fun _ _ h ↦
      (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).1
    refine (by dsimp [s]; omega : d + 1 ≤ s).trans (sd_ge_of_inj gBB hgBB_inj fun k₂ ↦ ?_)
    refine ⟨by simp [gBB], by simp [gBB], ?_⟩
    change lcgBVal (q_bm, k₂, r_bm) ≤ b₁.1 ↔ ¬ lcgBVal (q_bm, k₂, r_bm) ≤ b₂.1
    rw [hval_bm k₂]; dsimp [bm]; omega
  · exact bc_symmDiff_ge b₁ c₂
  · let cand : Fin s → V := fun k₁ ↦ .inl (k₁, ⟨0, by omega⟩, ⟨0, by positivity⟩)
    have hcand_adj : ∀ k₁ : Fin s, H.Adj (.inr (.inr c₁)) (cand k₁) := fun _ ↦ by
      change lcgCVal (_, ⟨0, _⟩, ⟨0, _⟩) ≤ c₁.1; simp [lcgCVal]
    let S_cand : Set V := (Set.range cand) \ {.inl a₂}
    have hcand_inj : Function.Injective cand := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1
    have hS_ge : d + 1 ≤ S_cand.ncard := by
      have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.range cand) ({.inl a₂} : Set V)
      have h2 : (Set.range cand ∩ {.inl a₂}).ncard ≤ ({.inl a₂} : Set V).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      rw [Set.ncard_range_of_injective hcand_inj, Nat.card_fin] at h1
      rw [Set.ncard_singleton] at h2
      dsimp only [S_cand]; dsimp [s] at h1; omega
    have hS_sub : S_cand ⊆ {z : V | z ≠ .inr (.inr c₁) ∧ z ≠ .inl a₂ ∧
        (H.Adj (.inr (.inr c₁)) z ↔ ¬ H.Adj (.inl a₂) z)} := by
      rintro _ ⟨⟨k₁, rfl⟩, hne2⟩
      exact ⟨by simp [cand], Set.mem_singleton_iff.not.mp hne2,
        iff_of_true (hcand_adj k₁) (by intro h; exact h)⟩
    rw [symmDiffPair_def]
    exact hS_ge.trans (Set.ncard_le_ncard hS_sub (Set.toFinite _))
  · rw [H.symmDiffPair_comm]; exact bc_symmDiff_ge b₂ c₁
  · have hc_ne : c₁.1 ≠ c₂.1 := fun h ↦ hxy (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext h))
    let cm := max c₁.1 c₂.1
    have hcm_lt : cm < M := by have := c₁.2; have := c₂.2; dsimp [cm, M, Q]; omega
    let q_cm : Fin s := ⟨cm / Q, (Nat.div_lt_iff_lt_mul (by dsimp [Q]; positivity)).mpr
      (by dsimp [M] at hcm_lt; omega)⟩
    let r_cm : Fin Q := ⟨((Q - s) * (cm % Q)) % Q, Nat.mod_lt _ (by dsimp [Q]; positivity)⟩
    have hval_cm : ∀ k₁ : Fin s, lcgCVal (k₁, q_cm, r_cm) = cm := fun _ ↦ by
      dsimp [lcgCVal, q_cm, r_cm, Q]
      have hinv := mul_inv_mod_sq_add_one (by omega : 1 ≤ s) (Nat.mod_lt cm (by positivity))
      rw [hinv]
      have hdiv := Nat.div_add_mod cm (s * s + 1)
      linarith
    let gCC : Fin s → V := fun k₁ ↦ .inl (k₁, q_cm, r_cm)
    have hgCC_inj : Function.Injective gCC := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1
    refine (by dsimp [s]; omega : d + 1 ≤ s).trans (sd_ge_of_inj gCC hgCC_inj fun k₁ ↦ ?_)
    refine ⟨by simp [gCC], by simp [gCC], ?_⟩
    change lcgCVal (k₁, q_cm, r_cm) ≤ c₁.1 ↔ ¬ lcgCVal (k₁, q_cm, r_cm) ≤ c₂.1
    rw [hval_cm k₁]; dsimp [cm]; omega

/-- **Unbounded symmetric difference for $S_{2,2,2}$-free chordal bipartite graphs (`main.tex`
lines 974–978)**: for every `d : ℕ`, there exists a finite nonempty $S_{2,2,2}$-free chordal
bipartite graph `H` satisfying `d < H.symmDiff`. -/
theorem unbounded_symmDiff_s222Free_chordalBipartite (d : ℕ) :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (H : SimpleGraph V),
      H.IsChordalBipartite ∧ H.IsInducedSubgraphFree (subdividedThreeStar 2 2 2) ∧
        d < H.symmDiff := by
  obtain ⟨V, hfin, hne, H, hlcg, hd⟩ := unbounded_symmDiff_linkedChainGraph d
  exact ⟨V, hfin, hne, H, hlcg.isChordalBipartite, hlcg.isInducedSubgraphFree_s222, hd⟩

end LinkedChainGraphs

/-! ### 2. $D_k$-Free, $Q$-Free, and $A$-Free Chordal Bipartite Graphs -/

section DkFreeChordalBipartite

/-- Without chordality, the class of $D_k$-free bipartite graphs is superfactorial (`main.tex`
lines 1026–1027). -/
theorem not_hasAtMostFactorialSpeed_dkFree_bipartite (k : ℕ) :
    ¬ HasAtMostFactorialSpeed
        (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (dkGraph k)) := by
  refine not_hasAtMostFactorialSpeed_bipartiteFree_of_not_isAcyclic ?_
  intro hacyc
  let embC4 : cycleGraph 4 ↪g dkGraph k :=
    ⟨⟨Sum.inl, Sum.inl_injective⟩, fun {a b} ↦ dkGraph_adj_inl_inl k a b⟩
  exact (hacyc.embedding embC4) (cycleGraph.cycle 1) cycleGraph.isCycle_cycle

/-- Without chordality, the class of $D_k$-free bipartite graphs does not admit an implicit
representation (`main.tex` lines 1026–1027). -/
theorem not_admitsImplicitRepresentation_dkFree_bipartite (k : ℕ) :
    ¬ AdmitsImplicitRepresentation
        (fun ⦃_⦄ G ↦ G.IsBipartite ∧ G.IsInducedSubgraphFree (dkGraph k)) :=
  fun h ↦ not_hasAtMostFactorialSpeed_dkFree_bipartite k h.hasAtMostFactorialSpeed

/-- **Theorem (`\label{thm:dk-free}`, `main.tex` lines 1032–1052)**: For every `k : ℕ`, the
hereditary class of $D_k$-free chordal bipartite graphs admits an implicit representation. -/
theorem thm_dk_free (k : ℕ) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree (dkGraph k)) := by
  rw [(isHereditaryGraphClass_chordalBipartite_isInducedSubgraphFree
    (dkGraph k)).admitsImplicitRepresentation_iff_connected]
  let ChainC : GraphClass := fun ⦃_⦄ H ↦ H.IsChainGraph
  let OneF1 : GraphClass := fun ⦃_⦄ H ↦ IsOneSidedBipartiteFree H (f1tpBipartite k 1)
  let Z : GraphClass := ChainC.union OneF1
  have hZ : IsGraphClass Z :=
    isHereditaryGraphClass_chainGraphClass.isGraphClass.union
      (isHereditaryGraphClass_oneSidedBipartiteFree (f1tpBipartite k 1)).isGraphClass
  have hZ_imp : AdmitsImplicitRepresentation Z :=
    admitsImplicitRepresentation_chainGraphClass.union (lem_oneSided_f1t1 k)
  refine thm_local hZ hZ_imp 2 fun V _ _ G ⟨⟨hcb, hdk⟩, hconn⟩ ↦ ?_
  classical
  obtain ⟨v, hv_np5⟩ := hcb.exists_not_isP5Center
  refine ⟨Fin (Nat.card V), inferInstance, bfsLayerSet G v,
    fun i ↦ G.induce (bfsLayerSet G v i),
    isLocallyBoundedCovering_bfsLayerSet hconn hcb.isBipartite v, fun i ↦ ?_⟩
  rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ 2 ≤ i.1) with hi0 | hi1 | hi2
  · have hi_eq : i = ⟨0, Nat.card_pos⟩ := Fin.ext hi0
    subst hi_eq
    exact (GraphClass.union_apply _ _ _).mpr
      (Or.inl (isChainGraph_bfsLayerSet_zero hconn hcb.isBipartite v))
  · exact (GraphClass.union_apply _ _ _).mpr
      (Or.inl (isChainGraph_bfsLayerSet_one_of_not_isP5Center hconn hcb.isBipartite hv_np5 i hi1))
  · refine (GraphClass.union_apply _ _ _).mpr (Or.inr ?_)
    change IsOneSidedBipartiteFree (G.induce (bfsLayerSet G v i)) (f1tpBipartite k 1)
    rw [isOneSidedBipartiteFree_iff_exists_betweenParts_free]
    let S_i := bfsLayerSet G v i
    let A_i : Set S_i := {x | G.dist v x.1 = i.1}
    let B_i : Set S_i := {y | G.dist v y.1 = i.1 + 1}
    have hd_i : Disjoint A_i B_i := Set.disjoint_left.mpr fun z h0 h1 ↦ by
      change G.dist v z.1 = i.1 at h0; change G.dist v z.1 = i.1 + 1 at h1; omega
    have huniv_i : A_i ∪ B_i = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ mem_bfsLayerSet.mp z.2
    have hbip_i : (G.induce S_i).IsBipartiteWith A_i B_i :=
      ⟨hd_i, fun {x y} hadj ↦ by
        rcases mem_bfsLayerSet.mp x.2 with hx0 | hx1 <;>
          rcases mem_bfsLayerSet.mp y.2 with hy0 | hy1
        · exact False.elim (not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
            (congrArg (· % 2) (hx0.trans hy0.symm)) hadj)
        · exact Or.inl ⟨hx0, hy1⟩
        · exact Or.inr ⟨hx1, hy0⟩
        · exact False.elim (not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
            (congrArg (· % 2) (hx1.trans hy1.symm)) hadj)⟩
    refine ⟨A_i, B_i, hbip_i, huniv_i, hd_i,
      (BipartiteGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun emb ↦ ?_⟩⟩
    let a₀ : V := (emb.topEmbedding 0).1.1
    let a₁ : V := (emb.topEmbedding 1).1.1
    have ha₀_dist : G.dist v a₀ = i.1 := (emb.topEmbedding 0).2
    have ha₁_dist : G.dist v a₁ = i.1 := (emb.topEmbedding 1).2
    have ha_ne : a₀ ≠ a₁ := fun heq ↦ by
      have : emb.topEmbedding 0 = emb.topEmbedding 1 := Subtype.ext (Subtype.ext heq)
      exact absurd (emb.topEmbedding.injective this) (by decide)
    have ha_nadj : ¬ G.Adj a₀ a₁ :=
      not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite (by rw [ha₀_dist, ha₁_dist])
    let w_com : V := (emb.botEmbedding (.inr (.inr ()))).1.1
    have hw_dist : G.dist v w_com = i.1 + 1 := (emb.botEmbedding (.inr (.inr ()))).2
    have ha₀w : G.Adj a₀ w_com :=
      (emb.map_rel_iff (a := 0) (b := .inr (.inr ()))).mpr (by simp)
    have ha₁w : G.Adj a₁ w_com :=
      (emb.map_rel_iff (a := 1) (b := .inr (.inr ()))).mpr (by simp)
    by_cases hex_c : ∃ c : V, G.dist v c = i.1 - 1 ∧ G.Adj c a₀ ∧ G.Adj c a₁
    · obtain ⟨c, hc_dist, hca₀, hca₁⟩ := hex_c
      obtain ⟨d, hdc, hdd⟩ := exists_adj_dist_pred_of_reachable_ne
        (hconn.preconnected v c)
        (fun h ↦ by rw [h, G.dist_self] at hc_dist; omega)
      have hd_dist : G.dist v d = i.1 - 2 := by omega
      let q₀ : V := (emb.botEmbedding (.inr (.inl 0))).1.1
      let p_fn : Fin k → V := fun j ↦ (emb.botEmbedding (.inl j)).1.1
      let gDk : Fin 4 ⊕ Unit ⊕ Unit ⊕ Fin k → V
        | .inl 0 => c
        | .inl 1 => a₁
        | .inl 2 => w_com
        | .inl 3 => a₀
        | .inr (.inl ()) => d
        | .inr (.inr (.inl ())) => q₀
        | .inr (.inr (.inr j)) => p_fn j
      have hbot_dist : ∀ b : Fin k ⊕ Fin 1 ⊕ Unit,
          G.dist v (emb.botEmbedding b).1.1 = i.1 + 1 := fun b ↦ (emb.botEmbedding b).2
      have hbot_eq : ∀ {b₁ b₂ : Fin k ⊕ Fin 1 ⊕ Unit},
          (emb.botEmbedding b₁).1.1 = (emb.botEmbedding b₂).1.1 → b₁ = b₂ :=
        fun h ↦ emb.botEmbedding.injective (Subtype.ext (Subtype.ext h))
      have hdist_of : ∀ x : Fin 4 ⊕ Unit ⊕ Unit ⊕ Fin k,
          G.dist v (gDk x) =
            match x with
            | .inl 0 => i.1 - 1
            | .inl 1 | .inl 3 => i.1
            | .inl 2 => i.1 + 1
            | .inr (.inl ()) => i.1 - 2
            | .inr (.inr (.inl ())) => i.1 + 1
            | .inr (.inr (.inr _)) => i.1 + 1 := by
        rintro (a | (⟨⟩ | ⟨⟩ | j))
        · fin_cases a <;> first | exact hc_dist | exact ha₁_dist | exact hw_dist | exact ha₀_dist
        · exact hd_dist
        · exact hbot_dist (.inr (.inl 0))
        · exact hbot_dist (.inl j)
      have hgDk_inj : Function.Injective gDk := fun x y hxy ↦ by
        have hdx := hdist_of x; have hdy := hdist_of y
        rw [hxy] at hdx
        rcases x with a | (⟨⟩ | ⟨⟩ | j₁) <;> (try fin_cases a) <;>
          rcases y with b | (⟨⟩ | ⟨⟩ | j₂) <;> (try fin_cases b) <;>
          dsimp at hdx hdy <;> dsimp [gDk] at hxy <;>
          first | rfl
                | (exfalso; omega)
                | exact (ha_ne.symm hxy).elim
                | exact (ha_ne hxy).elim
                | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Sum.inl.inj (hbot_eq hxy))
                | cases hbot_eq hxy
      have hgDk_rel : ∀ {x y : Fin 4 ⊕ Unit ⊕ Unit ⊕ Fin k},
          G.Adj (gDk x) (gDk y) ↔ (dkGraph k).Adj x y := by
        have same_dist_nadj : ∀ {u w : V}, G.dist v u = G.dist v w → ¬ G.Adj u w :=
          fun h ↦ not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite (congrArg (· % 2) h)
        have hq₀_a₁ : G.Adj a₁ q₀ :=
          (emb.map_rel_iff (a := 1) (b := .inr (.inl 0))).mpr (by simp)
        have hq₀_na₀ : ¬ G.Adj a₀ q₀ :=
          (emb.map_rel_iff (a := 0) (b := .inr (.inl 0))).not.mpr (by simp)
        have hp_a₀ : ∀ j, G.Adj a₀ (p_fn j) := fun j ↦
          (emb.map_rel_iff (a := 0) (b := .inl j)).mpr (by simp)
        have hp_na₁ : ∀ j, ¬ G.Adj a₁ (p_fn j) := fun j ↦
          (emb.map_rel_iff (a := 1) (b := .inl j)).not.mpr (by simp)
        have hq₀_dist : G.dist v q₀ = i.1 + 1 := hbot_dist (.inr (.inl 0))
        have hp_dist : ∀ j, G.dist v (p_fn j) = i.1 + 1 := fun j ↦ hbot_dist (.inl j)
        have inl_inr : ∀ (a : Fin 4) (y : Unit ⊕ Unit ⊕ Fin k),
            G.Adj (gDk (.inl a)) (gDk (.inr y)) ↔ (dkGraph k).Adj (.inl a) (.inr y) := by
          rintro a (⟨⟩ | ⟨⟩ | j)
          · rw [dkGraph_adj_inl_pendantZero]
            fin_cases a <;> dsimp [gDk]
            · exact iff_of_true hdc.symm rfl
            · exact iff_of_false (mt Adj.symm (not_adj_of_dist_diff_gt_one hconn v d a₁
                (by omega))) (by decide)
            · exact iff_of_false (mt Adj.symm (not_adj_of_dist_diff_gt_one hconn v d w_com
                (by omega))) (by decide)
            · exact iff_of_false (mt Adj.symm (not_adj_of_dist_diff_gt_one hconn v d a₀
                (by omega))) (by decide)
          · rw [dkGraph_adj_inl_pendantOne]
            fin_cases a <;> dsimp [gDk]
            · exact iff_of_false (not_adj_of_dist_diff_gt_one hconn v c q₀
                (by rw [hc_dist, hq₀_dist]; omega)) (by decide)
            · exact iff_of_true hq₀_a₁ rfl
            · exact iff_of_false (same_dist_nadj (hw_dist.trans hq₀_dist.symm)) (by decide)
            · exact iff_of_false hq₀_na₀ (by decide)
          · rw [dkGraph_adj_inl_pendantThree]
            fin_cases a <;> dsimp [gDk]
            · exact iff_of_false (not_adj_of_dist_diff_gt_one hconn v c (p_fn j)
                (by rw [hc_dist, hp_dist j]; omega)) (by decide)
            · exact iff_of_false (hp_na₁ j) (by decide)
            · exact iff_of_false (same_dist_nadj (hw_dist.trans (hp_dist j).symm)) (by decide)
            · exact iff_of_true (hp_a₀ j) rfl
        rintro (a | x) (b | y)
        · rw [dkGraph_adj_inl_inl]
          fin_cases a <;> fin_cases b <;> dsimp [gDk]
          · exact iff_of_false (G.loopless.irrefl _) (by decide)
          · exact iff_of_true hca₁ (by decide)
          · exact iff_of_false (not_adj_of_dist_diff_gt_one hconn v c w_com (by omega)) (by decide)
          · exact iff_of_true hca₀ (by decide)
          · exact iff_of_true hca₁.symm (by decide)
          · exact iff_of_false (G.loopless.irrefl _) (by decide)
          · exact iff_of_true ha₁w (by decide)
          · exact iff_of_false (mt Adj.symm ha_nadj) (by decide)
          · exact iff_of_false (mt Adj.symm (not_adj_of_dist_diff_gt_one hconn v c w_com
              (by omega))) (by decide)
          · exact iff_of_true ha₁w.symm (by decide)
          · exact iff_of_false (G.loopless.irrefl _) (by decide)
          · exact iff_of_true ha₀w.symm (by decide)
          · exact iff_of_true hca₀.symm (by decide)
          · exact iff_of_false ha_nadj (by decide)
          · exact iff_of_true ha₀w (by decide)
          · exact iff_of_false (G.loopless.irrefl _) (by decide)
        · exact inl_inr a y
        · rw [G.adj_comm, (dkGraph k).adj_comm]; exact inl_inr b x
        · refine iff_of_false ?_ (not_dkGraph_adj_inr_inr k x y)
          rcases x with ⟨⟩ | ⟨⟩ | j₁ <;> rcases y with ⟨⟩ | ⟨⟩ | j₂ <;> dsimp [gDk]
          · exact G.loopless.irrefl d
          · exact not_adj_of_dist_diff_gt_one hconn v d q₀ (by rw [hd_dist, hq₀_dist]; omega)
          · exact not_adj_of_dist_diff_gt_one hconn v d (p_fn j₂)
              (by rw [hd_dist, hp_dist j₂]; omega)
          · exact mt Adj.symm
              (not_adj_of_dist_diff_gt_one hconn v d q₀ (by rw [hd_dist, hq₀_dist]; omega))
          · exact G.loopless.irrefl q₀
          · exact same_dist_nadj (hq₀_dist.trans (hp_dist j₂).symm)
          · exact mt Adj.symm
              (not_adj_of_dist_diff_gt_one hconn v d (p_fn j₁) (by rw [hd_dist, hp_dist j₁]; omega))
          · exact same_dist_nadj ((hp_dist j₁).trans hq₀_dist.symm)
          · exact same_dist_nadj ((hp_dist j₁).trans (hp_dist j₂).symm)
      exact ((isInducedSubgraphFree_iff _ _).mp hdk).false ⟨⟨gDk, hgDk_inj⟩, hgDk_rel⟩
    · obtain ⟨c₀, hc₀a₀, hdc₀⟩ := exists_adj_dist_pred_of_reachable_ne
        (hconn.preconnected v a₀) (fun h ↦ by rw [h, G.dist_self] at ha₀_dist; omega)
      obtain ⟨c₁, hc₁a₁, hdc₁⟩ := exists_adj_dist_pred_of_reachable_ne
        (hconn.preconnected v a₁) (fun h ↦ by rw [h, G.dist_self] at ha₁_dist; omega)
      obtain ⟨P, hP_path, hP_cl, hP_len2, hP_int⟩ :=
        exists_chordless_path_through_ball v (i.1 - 1) ha_ne ha_nadj
          ⟨c₀, hconn.preconnected v c₀, by omega, hc₀a₀⟩
          ⟨c₁, hconn.preconnected v c₁, by omega, hc₁a₁⟩
      have hlen4 : 4 ≤ P.length := by
        by_contra hlt4
        rcases (by omega : P.length = 2 ∨ P.length = 3) with h2 | h3
        · let z := P.getVert 1
          have ha₀z : G.Adj a₀ z := by
            have h := P.adj_getVert_succ (i := 0) (by omega)
            rwa [Walk.getVert_zero] at h
          have hza₁ : G.Adj z a₁ := by
            have h := P.adj_getVert_succ (i := 1) (by omega)
            rwa [show 1 + 1 = P.length by omega, Walk.getVert_length] at h
          have hz_int := hP_int z (P.getVert_mem_support 1)
            (G.ne_of_adj ha₀z).symm (G.ne_of_adj hza₁)
          obtain ⟨wz, hwz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
          have hle := G.dist_le (wz.concat ha₀z.symm)
          rw [Walk.length_concat, hwz, ha₀_dist] at hle
          exact hex_c ⟨z, by omega, ha₀z.symm, hza₁⟩
        · let z₁ := P.getVert 1
          let z₂ := P.getVert 2
          have h01 : G.Adj a₀ z₁ := by
            have h := P.adj_getVert_succ (i := 0) (by omega); rwa [Walk.getVert_zero] at h
          have h12 : G.Adj z₁ z₂ := P.adj_getVert_succ (i := 1) (by omega)
          have h23 : G.Adj z₂ a₁ := by
            have h := P.adj_getVert_succ (i := 2) (by omega)
            rwa [show 2 + 1 = P.length by omega, Walk.getVert_length] at h
          have hp01 : G.dist v a₀ % 2 ≠ G.dist v z₁ % 2 :=
            fun h ↦ not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite h h01
          have hp12 : G.dist v z₁ % 2 ≠ G.dist v z₂ % 2 :=
            fun h ↦ not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite h h12
          have hp23 : G.dist v z₂ % 2 ≠ G.dist v a₁ % 2 :=
            fun h ↦ not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite h h23
          omega
      refine not_isChordalBipartite_of_chordless_path_and_common_adj hcb ha_ne ha_nadj ha₀w ha₁w
        hP_path hP_cl hlen4 fun z hz hza₀ hza₁ ↦ ?_
      obtain ⟨_, hzd⟩ := hP_int z hz hza₀ hza₁
      exact ⟨fun hzw ↦ by rw [hzw, hw_dist] at hzd; omega,
        not_adj_of_dist_diff_gt_one hconn v z w_com (by omega)⟩

/-- Implicit representation for $Q$-free chordal bipartite graphs (`main.tex` lines 989,
1024–1026), deduced from `thm_dk_free 2`. -/
theorem admitsImplicitRepresentation_graphQFree_chordalBipartite :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree graphQ) :=
  (thm_dk_free 2).mono fun _ _ ⟨hcb, hQ⟩ ↦
    ⟨hcb, hQ.mono_right graphQ_isIndContained_dkGraph_two⟩

/-- Implicit representation for $A$-free chordal bipartite graphs (`main.tex` lines 989,
1024–1026), deduced from `thm_dk_free 0`. -/
theorem admitsImplicitRepresentation_graphAFree_chordalBipartite :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree graphA) :=
  (thm_dk_free 0).mono fun _ _ ⟨hcb, hA⟩ ↦
    ⟨hcb, hA.mono_right (graphA_isIndContained_dkGraph 0)⟩

end DkFreeChordalBipartite

/-! ### 3. Chordal Bipartite Graphs Avoiding a Fixed Chain Graph -/

section ChainFreeChordalBipartite

/-- For every `k : ℕ`, the hereditary class of $Z_k$-free chordal bipartite graphs
(`universalChainGraph k`-free chordal bipartite graphs) admits an implicit representation
(`main.tex` lines 1085–1097). -/
theorem admitsImplicitRepresentation_universalChainFree_chordalBipartite (k : ℕ) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree (universalChainGraph k)) := by
  induction k with
  | zero =>
    refine admitsImplicitRepresentation_cliqueOrIndepClass.mono fun V G ⟨_, h0⟩ ↦ ?_
    exact False.elim (((isInducedSubgraphFree_iff G (universalChainGraph 0)).mp h0).false
      ⟨⟨isEmptyElim, fun x ↦ isEmptyElim x⟩, fun {x} ↦ isEmptyElim x⟩)
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine admitsImplicitRepresentation_cliqueOrIndepClass.mono fun V G ⟨_, h1⟩ ↦ ?_
      rw [GraphClass.cliqueOrIndepClass_apply]
      refine Or.inr ?_
      ext u w; simp only [bot_adj, iff_false]
      intro hadj
      let g1 : Fin 1 ⊕ Fin 1 → V | .inl _ => u | .inr _ => w
      have hg1_inj : Function.Injective g1 := by
        rintro (i | i) (j | j) h <;> dsimp [g1] at h
        · exact congrArg Sum.inl (Subsingleton.elim i j)
        · exact (G.ne_of_adj hadj h).elim
        · exact (G.ne_of_adj hadj h.symm).elim
        · exact congrArg Sum.inr (Subsingleton.elim i j)
      have hg1_rel : ∀ {x y : Fin 1 ⊕ Fin 1},
          G.Adj (g1 x) (g1 y) ↔ (universalChainGraph 1).Adj x y := by
        rintro (i | i) (j | j) <;> dsimp [g1]
        · exact iff_of_false (G.loopless.irrefl u) (not_universalChainGraph_adj_inl_inl i j)
        · rw [universalChainGraph_adj_inl_inr, Subsingleton.elim i 0, Subsingleton.elim j 0]
          exact iff_of_true hadj le_rfl
        · rw [universalChainGraph_adj_inr_inl, Subsingleton.elim i 0, Subsingleton.elim j 0]
          exact iff_of_true hadj.symm le_rfl
        · exact iff_of_false (G.loopless.irrefl w) (not_universalChainGraph_adj_inr_inr i j)
      exact ((isInducedSubgraphFree_iff G (universalChainGraph 1)).mp h1).false
        ⟨⟨g1, hg1_inj⟩, hg1_rel⟩
    · have hk_pos : 1 ≤ k := by omega
      rw [(isHereditaryGraphClass_chordalBipartite_isInducedSubgraphFree
        (universalChainGraph (k + 1))).admitsImplicitRepresentation_iff_connected]
      let ChainC : GraphClass := fun ⦃_⦄ H ↦ H.IsChainGraph
      let ZK : GraphClass :=
        fun ⦃_⦄ H ↦ H.IsChordalBipartite ∧ H.IsInducedSubgraphFree (universalChainGraph k)
      let Z : GraphClass := ChainC.union ZK
      have hZ : IsGraphClass Z :=
        isHereditaryGraphClass_chainGraphClass.isGraphClass.union
          (isHereditaryGraphClass_chordalBipartite_isInducedSubgraphFree
            (universalChainGraph k)).isGraphClass
      have hZ_imp : AdmitsImplicitRepresentation Z :=
        admitsImplicitRepresentation_chainGraphClass.union ih
      refine thm_local hZ hZ_imp 2 fun V _ _ G ⟨⟨hcb, hzk1⟩, hconn⟩ ↦ ?_
      classical
      obtain ⟨v, hv_np5⟩ := hcb.exists_not_isP5Center
      refine ⟨Fin (Nat.card V), inferInstance, bfsLayerSet G v,
        fun i ↦ G.induce (bfsLayerSet G v i),
        isLocallyBoundedCovering_bfsLayerSet hconn hcb.isBipartite v, fun i ↦ ?_⟩
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ 2 ≤ i.1) with hi0 | hi1 | hi2
      · have hi_eq : i = ⟨0, Nat.card_pos⟩ := Fin.ext hi0
        subst hi_eq
        exact (GraphClass.union_apply _ _ _).mpr
          (Or.inl (isChainGraph_bfsLayerSet_zero hconn hcb.isBipartite v))
      · exact (GraphClass.union_apply _ _ _).mpr
          (Or.inl (isChainGraph_bfsLayerSet_one_of_not_isP5Center hconn hcb.isBipartite hv_np5
            i hi1))
      · refine (GraphClass.union_apply _ _ _).mpr (Or.inr ⟨hcb.induce _, ?_⟩)
        rw [isInducedSubgraphFree_iff]
        refine ⟨fun f₀ ↦ ?_⟩
        let idx0 : Fin k := ⟨0, hk_pos⟩
        let idxLast : Fin k := ⟨k - 1, by omega⟩
        have hex_f : ∃ f : universalChainGraph k ↪g G.induce (bfsLayerSet G v i),
            G.dist v (f (.inl idx0)).1 = i.1 := by
          rcases mem_bfsLayerSet.mp (f₀ (.inl idx0)).2 with hd0 | hd1
          · exact ⟨f₀, hd0⟩
          · refine ⟨f₀.comp (universalChainGraphSwapIso k).toEmbedding, ?_⟩
            have hadj_0L : G.Adj (f₀ (.inl idx0)).1 (f₀ (.inr idxLast)).1 :=
              f₀.map_rel_iff.mpr ((universalChainGraph_adj_inl_inr _ _).mpr (Nat.zero_le _))
            rcases mem_bfsLayerSet.mp (f₀ (.inr idxLast)).2 with hL0 | hL1
            · change G.dist v (f₀ (universalChainGraphSwapIso k (.inl idx0))).1 = i.1
              rw [universalChainGraphSwapIso_apply_inl]
              have hrev : idx0.rev = idxLast := Fin.ext (by simp [Fin.rev, idx0, idxLast])
              rwa [hrev]
            · exact False.elim (not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
                (congrArg (· % 2) (hd1.trans hL1.symm)) hadj_0L)
        obtain ⟨f, hf0_dist⟩ := hex_f
        let a : Fin k → V := fun r ↦ (f (.inl r)).1
        let b : Fin k → V := fun s ↦ (f (.inr s)).1
        have hbLast_dist : G.dist v (b idxLast) = i.1 + 1 := by
          have hadj : G.Adj (a idx0) (b idxLast) :=
            f.map_rel_iff.mpr ((universalChainGraph_adj_inl_inr _ _).mpr (Nat.zero_le _))
          rcases mem_bfsLayerSet.mp (f (.inr idxLast)).2 with h0 | h1
          · exact False.elim (not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
              (congrArg (· % 2) (hf0_dist.trans h0.symm)) hadj)
          · exact h1
        have ha_dist : ∀ r : Fin k, G.dist v (a r) = i.1 := fun r ↦ by
          have hadj : G.Adj (a r) (b idxLast) :=
            f.map_rel_iff.mpr ((universalChainGraph_adj_inl_inr _ _).mpr (Fin.le_def.mpr (by
              dsimp [idxLast]; omega)))
          rcases mem_bfsLayerSet.mp (f (.inl r)).2 with h0 | h1
          · exact h0
          · exact False.elim (not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
              (congrArg (· % 2) (h1.trans hbLast_dist.symm)) hadj)
        have hb_dist : ∀ s : Fin k, G.dist v (b s) = i.1 + 1 := fun s ↦ by
          have hadj : G.Adj (a idx0) (b s) :=
            f.map_rel_iff.mpr ((universalChainGraph_adj_inl_inr _ _).mpr (Nat.zero_le _))
          rcases mem_bfsLayerSet.mp (f (.inr s)).2 with h0 | h1
          · exact False.elim (not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
              (congrArg (· % 2) (hf0_dist.trans h0.symm)) hadj)
          · exact h1
        have ha_inj : Function.Injective a := fun r₁ r₂ h ↦
          Sum.inl.inj (f.injective (Subtype.ext h))
        have hb_inj : Function.Injective b := fun s₁ s₂ h ↦
          Sum.inr.inj (f.injective (Subtype.ext h))
        have no_2K2_prev : ∀ {r₁ r₂ : Fin k} {y₁ y₂ : V},
            G.dist v y₁ = i.1 - 1 → G.dist v y₂ = i.1 - 1 →
            G.Adj y₁ (a r₁) → G.Adj y₂ (a r₂) → ¬ G.Adj y₁ (a r₂) → ¬ G.Adj y₂ (a r₁) →
            False := by
          intro r₁ r₂ y₁ y₂ hy₁_d hy₂_d hy₁a₁ hy₂a₂ hny₁a₂ hny₂a₁
          have hr_ne : a r₁ ≠ a r₂ := fun h ↦ hny₁a₂ (h ▸ hy₁a₁)
          have hy_ne : y₁ ≠ y₂ := fun h ↦ hny₁a₂ (h ▸ hy₂a₂)
          have hy_nadj : ¬ G.Adj y₁ y₂ :=
            not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite (by rw [hy₁_d, hy₂_d])
          obtain ⟨z₁, hz₁y₁, hdz₁⟩ := exists_adj_dist_pred_of_reachable_ne
            (hconn.preconnected v y₁) (fun h ↦ by rw [h, G.dist_self] at hy₁_d; omega)
          obtain ⟨z₂, hz₂y₂, hdz₂⟩ := exists_adj_dist_pred_of_reachable_ne
            (hconn.preconnected v y₂) (fun h ↦ by rw [h, G.dist_self] at hy₂_d; omega)
          obtain ⟨Py, hPy_path, hPy_cl, hPy_len2, hPy_int⟩ :=
            exists_chordless_path_through_ball v (i.1 - 2) hy_ne hy_nadj
              ⟨z₁, hconn.preconnected v z₁, by omega, hz₁y₁⟩
              ⟨z₂, hconn.preconnected v z₂, by omega, hz₂y₂⟩
          have ha₁_bL : G.Adj (a r₁) (b idxLast) :=
            f.map_rel_iff.mpr ((universalChainGraph_adj_inl_inr _ _).mpr (Fin.le_def.mpr (by
              dsimp [idxLast]; omega)))
          have ha₂_bL : G.Adj (a r₂) (b idxLast) :=
            f.map_rel_iff.mpr ((universalChainGraph_adj_inl_inr _ _).mpr (Fin.le_def.mpr (by
              dsimp [idxLast]; omega)))
          let Qw : G.Walk y₁ y₂ :=
            .cons hy₁a₁ (.cons ha₁_bL (.cons ha₂_bL.symm (.cons hy₂a₂.symm .nil)))
          have hQw_path : Qw.IsPath := by
            rw [Walk.isPath_def]
            simp only [Qw, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
            refine ⟨⟨G.ne_of_adj hy₁a₁, fun h ↦ ?_, fun h ↦ ?_, hy_ne⟩,
              ⟨G.ne_of_adj ha₁_bL, hr_ne, fun h ↦ ?_⟩,
              ⟨(G.ne_of_adj ha₂_bL).symm, fun h ↦ ?_⟩, (G.ne_of_adj hy₂a₂).symm⟩
            · rw [h, hbLast_dist] at hy₁_d; omega
            · rw [h, ha_dist r₂] at hy₁_d; omega
            · rw [← h, ha_dist r₁] at hy₂_d; omega
            · rw [← h, hbLast_dist] at hy₂_d; omega
          have hQw_cl : Qw.IsChordless := by
            rw [Walk.isChordless_iff_forall_mem_edges]
            intro u w hu hw hadj
            simp only [Qw, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hu hw
            simp only [Qw, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
              or_false]
            have ha_nadj : ¬ G.Adj (a r₁) (a r₂) :=
              not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
                (by rw [ha_dist r₁, ha_dist r₂])
            have hy₁_nbL : ¬ G.Adj y₁ (b idxLast) :=
              not_adj_of_dist_diff_gt_one hconn v y₁ (b idxLast) (by omega)
            have hy₂_nbL : ¬ G.Adj y₂ (b idxLast) :=
              not_adj_of_dist_diff_gt_one hconn v y₂ (b idxLast) (by omega)
            rcases hu with rfl | rfl | rfl | rfl | rfl <;>
              rcases hw with rfl | rfl | rfl | rfl | rfl
            · exact (G.ne_of_adj hadj rfl).elim
            · exact Or.inl rfl
            · exact (hy₁_nbL hadj).elim
            · exact (hny₁a₂ hadj).elim
            · exact (hy_nadj hadj).elim
            · exact Or.inl Sym2.eq_swap
            · exact (G.ne_of_adj hadj rfl).elim
            · exact Or.inr (Or.inl rfl)
            · exact (ha_nadj hadj).elim
            · exact (hny₂a₁ hadj.symm).elim
            · exact (hy₁_nbL hadj.symm).elim
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact (G.ne_of_adj hadj rfl).elim
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact (hy₂_nbL hadj.symm).elim
            · exact (hny₁a₂ hadj.symm).elim
            · exact (ha_nadj hadj.symm).elim
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact (G.ne_of_adj hadj rfl).elim
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact (hy_nadj hadj.symm).elim
            · exact (hny₂a₁ hadj).elim
            · exact (hy₂_nbL hadj).elim
            · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
            · exact (G.ne_of_adj hadj rfl).elim
          refine not_isChordalBipartite_of_two_chordless_paths hcb hy_ne hy_nadj hPy_path hPy_cl
            hQw_path hQw_cl (by dsimp [Qw]; omega) fun z hz hzy₁ hzy₂ t ht hty₁ hty₂ ↦ ?_
          obtain ⟨_, hzd⟩ := hPy_int z hz hzy₁ hzy₂
          simp only [Qw, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          · exact (hty₁ rfl).elim
          · exact ⟨fun h ↦ by rw [h, ha_dist r₁] at hzd; omega,
              not_adj_of_dist_diff_gt_one hconn v z (a r₁) (by rw [ha_dist r₁]; omega)⟩
          · exact ⟨fun h ↦ by rw [h, hbLast_dist] at hzd; omega,
              not_adj_of_dist_diff_gt_one hconn v z (b idxLast) (by rw [hbLast_dist]; omega)⟩
          · exact ⟨fun h ↦ by rw [h, ha_dist r₂] at hzd; omega,
              not_adj_of_dist_diff_gt_one hconn v z (a r₂) (by rw [ha_dist r₂]; omega)⟩
          · exact (hty₂ rfl).elim
        have hex_y : ∀ r : Fin k, ∃ y : V, G.dist v y = i.1 - 1 ∧ G.Adj y (a r) := fun r ↦ by
          obtain ⟨y, hya, hdy⟩ := exists_adj_dist_pred_of_reachable_ne
            (hconn.preconnected v (a r))
            (fun h ↦ by have := ha_dist r; rw [h, G.dist_self] at this; omega)
          exact ⟨y, by have := ha_dist r; omega, hya⟩
        choose y_fn hy_dist hy_adj using hex_y
        obtain ⟨r_star, _, hr_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
          (fun r₀ ↦ ({r : Fin k | G.Adj (y_fn r₀) (a r)} : Set (Fin k)).ncard)
          ⟨idx0, Finset.mem_univ _⟩
        let y_star := y_fn r_star
        have hy_star_all : ∀ r : Fin k, G.Adj y_star (a r) := fun r' ↦ by
          by_contra hnot
          have hsub : insert r' {r : Fin k | G.Adj y_star (a r)} ⊆
              {r : Fin k | G.Adj (y_fn r') (a r)} := by
            rintro r (rfl | hr_adj)
            · exact hy_adj r
            · by_contra hnot2
              exact no_2K2_prev (hy_dist r_star) (hy_dist r') hr_adj (hy_adj r') hnot hnot2
          have hcard1 := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _)] at hcard1
          have hcard2 := hr_max r' (Finset.mem_univ _)
          dsimp only [y_star] at hcard1
          omega
        obtain ⟨x_star, hx_adj, hdx⟩ := exists_adj_dist_pred_of_reachable_ne
          (hconn.preconnected v y_star)
          (fun h ↦ by
            have := hy_dist r_star; dsimp [y_star] at h; rw [h, G.dist_self] at this; omega)
        have hx_star_dist : G.dist v x_star = i.1 - 2 := by
          have := hy_dist r_star; dsimp [y_star] at hdx; omega
        let gZ : Fin (k + 1) ⊕ Fin (k + 1) → V := fun
          | .inl r => if hr : r.1 < k then a ⟨r.1, hr⟩ else x_star
          | .inr s => if hs : s.1 < k then b ⟨s.1, hs⟩ else y_star
        have hgZ_parity : ∀ u : Fin (k + 1) ⊕ Fin (k + 1),
            match u with
            | .inl _ => G.dist v (gZ u) % 2 = i.1 % 2
            | .inr _ => G.dist v (gZ u) % 2 = (i.1 + 1) % 2 := by
          rintro (r | s) <;> dsimp [gZ]
          · split_ifs with hr
            · rw [ha_dist]
            · rw [hx_star_dist]; omega
          · split_ifs with hs
            · rw [hb_dist]
            · rw [hy_dist]; omega
        have hgZ_inj : Function.Injective gZ := by
          rintro (r₁ | s₁) (r₂ | s₂) h
          · dsimp [gZ] at h
            split_ifs at h with hr1 hr2 hr2'
            · exact congrArg Sum.inl (Fin.ext (Fin.mk.inj (ha_inj h)))
            · have h1 := ha_dist ⟨r₁.1, hr1⟩; rw [h, hx_star_dist] at h1; omega
            · have h1 := ha_dist ⟨r₂.1, hr2'⟩; rw [← h, hx_star_dist] at h1; omega
            · exact congrArg Sum.inl (Fin.ext (by omega))
          · have hp1 := hgZ_parity (.inl r₁); have hp2 := hgZ_parity (.inr s₂)
            dsimp at hp1 hp2; rw [h] at hp1; omega
          · have hp1 := hgZ_parity (.inr s₁); have hp2 := hgZ_parity (.inl r₂)
            dsimp at hp1 hp2; rw [h] at hp1; omega
          · dsimp [gZ] at h
            split_ifs at h with hs1 hs2 hs2'
            · exact congrArg Sum.inr (Fin.ext (Fin.mk.inj (hb_inj h)))
            · have h1 := hb_dist ⟨s₁.1, hs1⟩; rw [h, hy_dist] at h1; omega
            · have h1 := hb_dist ⟨s₂.1, hs2'⟩; rw [← h, hy_dist] at h1; omega
            · exact congrArg Sum.inr (Fin.ext (by omega))
        have hgZ_rel : ∀ {u w : Fin (k + 1) ⊕ Fin (k + 1)},
            G.Adj (gZ u) (gZ w) ↔ (universalChainGraph (k + 1)).Adj u w := by
          rintro (r | s) (r' | s')
          · refine iff_of_false ?_ (not_universalChainGraph_adj_inl_inl r r')
            exact not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
              ((hgZ_parity (.inl r)).trans (hgZ_parity (.inl r')).symm)
          · rw [universalChainGraph_adj_inl_inr, Fin.le_def]
            dsimp [gZ]
            split_ifs with hr hs hs'
            · exact f.map_rel_iff.trans ((universalChainGraph_adj_inl_inr _ _).trans Fin.le_def)
            · exact iff_of_true (hy_star_all ⟨r.1, hr⟩).symm (by omega)
            · refine iff_of_false ?_ (by omega)
              exact not_adj_of_dist_diff_gt_one hconn v x_star (b ⟨s'.1, hs'⟩)
                (by rw [hx_star_dist, hb_dist]; omega)
            · exact iff_of_true hx_adj (by omega)
          · rw [universalChainGraph_adj_inr_inl, Fin.le_def, G.adj_comm]
            dsimp [gZ]
            split_ifs with hr' hs hs'
            · exact f.map_rel_iff.trans ((universalChainGraph_adj_inl_inr _ _).trans Fin.le_def)
            · exact iff_of_true (hy_star_all ⟨r'.1, hr'⟩).symm (by omega)
            · refine iff_of_false ?_ (by omega)
              exact not_adj_of_dist_diff_gt_one hconn v x_star (b ⟨s.1, hs'⟩)
                (by rw [hx_star_dist, hb_dist]; omega)
            · exact iff_of_true hx_adj (by omega)
          · refine iff_of_false ?_ (not_universalChainGraph_adj_inr_inr s s')
            exact not_adj_of_conn_bip_dist_mod hconn hcb.isBipartite
              ((hgZ_parity (.inr s)).trans (hgZ_parity (.inr s')).symm)
        exact ((isInducedSubgraphFree_iff _ _).mp hzk1).false ⟨⟨gZ, hgZ_inj⟩, hgZ_rel⟩

/-- **Theorem (`main.tex` lines 1080–1097)**: For every finite chain graph `H`, the hereditary
class of `H`-free chordal bipartite graphs admits an implicit representation. -/
theorem thm_chain_free_chordal_bipartite {W : Type*} [Finite W]
    (H : SimpleGraph W) (hH : H.IsChainGraph) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree H) := by
  obtain ⟨emb⟩ := hH.nonempty_embedding_universalChainGraph (le_rfl : Nat.card W ≤ Nat.card W)
  exact (admitsImplicitRepresentation_universalChainFree_chordalBipartite (Nat.card W)).mono
    fun _ _ ⟨hcb, hf⟩ ↦ ⟨hcb, hf.mono_right emb.isIndContained⟩

end ChainFreeChordalBipartite

end Papers.arxiv_2303_04453
