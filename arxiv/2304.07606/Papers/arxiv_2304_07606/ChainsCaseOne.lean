module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "Singleton Coalition Graph Chains", arXiv:2304.07606,
   https://arxiv.org/abs/2304.07606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07606.ChainsMinDegreeOne

import Mathlib.Tactic.FinCases

/-!
# Minimum Degree Two Chains: Universal Vertices and the Family $\mathcal{H}_2^1$

Formalization of Theorem `\label{thmlscc21}` and Lemma `\label{lemcase1}` from Subsection 4.3 of
"Singleton Coalition Graph Chains" by Davood Bakhshesh, Michael A. Henning, and Dinabandhu Pradhan
(`arXiv:2304.07606`), proved under standard Lean axioms.

## Main declarations

- **Minimum degree two with a universal vertex**:
  `isMaxFiniteSCChain_one_of_minDegree_two_universal`,
  `sccLength_eq_one_of_minDegree_two_universal`.
- **Minimum degree two without universal vertices, Case $\mathcal{H}_2^1$**:
  `scChain_of_isInH21`.

## Source correspondence

Corresponds to Subsection 4.3 (lines 717--764) of `arXiv:2304.07606`
(`Singleton_Coalition_15_April_2023.tex`):
- `\label{thmlscc21}`: `isMaxFiniteSCChain_one_of_minDegree_two_universal`,
  `sccLength_eq_one_of_minDegree_two_universal`.
- `\label{lemcase1}`: `scChain_of_isInH21`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07606

open SimpleGraph

/-! ### 1. Minimum Degree Two with a Universal Vertex -/

section MinDegreeTwoUniversalChains

variable {V : Type*}

private lemma nonempty_of_graphMinDegree_pos' [Fintype V] {G : SimpleGraph V}
    (hpos : 0 < graphMinDegree G) : Nonempty V := by
  classical
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  rw [graphMinDegree_eq] at hpos
  have : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
  omega

/-- **Theorem**: If $G$ is an SP-graph with $\delta(G) = 2$ containing at
least one full vertex, then `IsMaxFiniteSCChain G 1`. -/
theorem isMaxFiniteSCChain_one_of_minDegree_two_universal [Fintype V] {G : SimpleGraph V}
    (hsp : IsSingletonPartitionGraph G) (hmd : graphMinDegree G = 2)
    (hfull : ∃ u : V, G.IsUniversal u) : IsMaxFiniteSCChain G 1 := by
  classical
  have : Nonempty V := nonempty_of_graphMinDegree_pos' (by rw [hmd]; decide)
  have hmin : G.minDegree = 2 := by rw [graphMinDegree_eq] at hmd; exact hmd
  have hcard3 : 3 ≤ Fintype.card V := by have := G.minDegree_lt_card; omega
  let I := singletonCoalitionGraph G
  rw [isMaxFiniteSCChain_def]
  refine ⟨fun i hi ↦ ?_, fun hspI ↦ ?_⟩
  · obtain rfl : i = 0 := by omega
    exact hsp
  by_cases hn3 : Fintype.card V = 3
  · obtain ⟨f, hf⟩ := hfull
    have hIbot : I = ⊥ := by
      ext u v; refine ⟨fun h ↦ ?_, fun h ↦ False.elim h⟩
      have hadj : G.Adj u v := by
        by_contra hna
        have huf : u ≠ f := fun h' ↦ h.2.1 ((isDominatingSet_singleton_iff_isUniversal G u).mpr
          (h' ▸ hf))
        have hvf : v ≠ f := fun h' ↦ h.2.2.1 ((isDominatingSet_singleton_iff_isUniversal G v).mpr
          (h' ▸ hf))
        have hc : ({u, v, f} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [Set.disjoint_singleton.mp h.1, huf]),
            Finset.card_pair hvf]
        have hdeg_u := hmin ▸ G.minDegree_le_degree u
        have hsub : G.neighborFinset u ⊆ {v, f} := fun w hw ↦ by
          have hwu : w ≠ u := (G.ne_of_adj ((G.mem_neighborFinset u w).mp hw)).symm
          have hmem := (Finset.eq_univ_of_card {u, v, f} (hc.trans hn3.symm)) ▸ Finset.mem_univ w
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl <;> [contradiction; simp; simp]
        have hnv : v ∉ G.neighborFinset u := fun hmem ↦ hna ((G.mem_neighborFinset u v).mp hmem)
        have hsub' : G.neighborFinset u ⊆ {f} := fun w hw ↦ by
          have hm := hsub hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> [exact absurd hw hnv; simp]
        have hle' := Finset.card_le_card hsub'
        rw [Finset.card_singleton, G.card_neighborFinset_eq_degree] at hle'; omega
      have hfu : ∀ w : V, u ≠ w → G.Adj u w := fun w hwu ↦ by
        by_cases hwf : w = f
        · subst hwf; exact (hf hwu.symm).symm
        · by_cases hwv : w = v
          · subst hwv; exact hadj
          · exfalso
            have hc : ({u, v, f, w} : Finset V).card = 4 := by
              have huv : u ≠ v := Set.disjoint_singleton.mp h.1
              have huf : u ≠ f := fun heq ↦ h.2.1
                ((isDominatingSet_singleton_iff_isUniversal G u).mpr (heq ▸ hf))
              have hvf : v ≠ f := fun heq ↦ h.2.2.1
                ((isDominatingSet_singleton_iff_isUniversal G v).mpr (heq ▸ hf))
              rw [Finset.card_insert_of_notMem (by simp [huv, huf, hwu]),
                Finset.card_insert_of_notMem (by simp [hvf, Ne.symm hwv]),
                Finset.card_pair (Ne.symm hwf)]
            have hle := Finset.card_le_univ ({u, v, f, w} : Finset V); omega
      exact h.2.1 ((isDominatingSet_singleton_iff_isUniversal G u).mpr hfu)
    have hmdI : graphMinDegree I = 0 := by
      rw [hIbot, graphMinDegree_eq, minDegree_eq_zero_iff]
      exact ⟨f, fun _ h ↦ False.elim h⟩
    obtain ⟨e⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero I hmdI).mp hspI
    have hadj : I.Adj (e.symm (.inr ⟨0, by omega⟩)) (e.symm (.inr ⟨1, by omega⟩)) :=
      e.symm.map_adj_iff.mpr (by simp [Fin.ext_iff])
    have hbot_adj : ∀ a b : V, ¬ I.Adj a b := by rw [hIbot]; intro _ _ h; exact h
    exact hbot_adj _ _ hadj
  · have h4 : 4 ≤ Fintype.card V := by omega
    let U := {v : V | G.IsUniversal v}
    have hUcard : U.ncard ≤ 2 := by
      by_contra hlt
      have h3u : 3 ≤ {v : V | G.IsUniversal v}.ncard := by dsimp [U] at hlt; omega
      obtain ⟨e⟩ := iso_cycleGraph_three_of_three_le_universal hmd h3u
      have := Fintype.card_congr e.toEquiv; simp at this; omega
    obtain ⟨f, hf⟩ := hfull
    by_cases h2 : 2 ≤ U.ncard
    · obtain ⟨f₁, f₂, hf₁, hf₂, hf12⟩ : ∃ f₁ f₂ : V, G.IsUniversal f₁ ∧ G.IsUniversal f₂ ∧
          f₁ ≠ f₂ := by
        have hpos : 0 < (U \ {f}).ncard := by
          have := Set.ncard_sdiff_singleton_of_mem (a := f) (s := U) hf; omega
        obtain ⟨f₂, hf₂⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
        exact ⟨f, f₂, hf, hf₂.1, Ne.symm hf₂.2⟩
      have hmdI : graphMinDegree I = 0 := by
        rw [graphMinDegree_eq, minDegree_eq_zero_iff]
        exact ⟨f₁, isIsolated_singletonCoalitionGraph_of_isUniversal hf₁⟩
      exact not_isSingletonPartitionGraph_bot_sum_top_of_two_iso (by omega) hmdI
        ⟨f₁, f₂, hf12, isIsolated_singletonCoalitionGraph_of_isUniversal hf₁,
          isIsolated_singletonCoalitionGraph_of_isUniversal hf₂⟩ hspI
    · have hUeq1 : U.ncard = 1 := by
        have hpos : 0 < U.ncard := Set.ncard_pos (Set.toFinite U) |>.mpr ⟨f, hf⟩
        omega
      have huniq : ∀ v : V, G.IsUniversal v → v = f := fun v hv ↦ by
        by_contra hvf
        have hc : ({f, v} : Set V).ncard ≤ U.ncard := Set.ncard_le_ncard (fun w hw ↦ by
          rcases hw with rfl | rfl <;> assumption) (Set.toFinite U)
        rw [Set.ncard_pair (Ne.symm hvf), hUeq1] at hc; omega
      have hF1 : IsInF1 (G.induce {v : V | v ≠ f}) := by
        rw [← coalitionNumber_eq_card_iff_induce_isInF1_of_unique_universal hmd hf huniq,
          ← isSingletonPartitionGraph_iff_coalitionNumber]
        exact hsp
      have hH1 : IsInH1 (singletonCoalitionGraph (G.induce {v : V | v ≠ f})) :=
        isInH1_singletonCoalitionGraph_of_isInF1 hF1
      have hmdI : graphMinDegree I = 0 := by
        rw [graphMinDegree_eq, minDegree_eq_zero_iff]
        exact ⟨f, isIsolated_singletonCoalitionGraph_of_isUniversal hf⟩
      obtain ⟨e⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero I hmdI).mp hspI
      have hef : e f = .inl 0 := by
        cases h : e f with
        | inl i => exact congrArg Sum.inl (Subsingleton.elim i 0)
        | inr i =>
          exfalso
          let j : Fin (Fintype.card V - 1) :=
            if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hij : i ≠ j := by dsimp [j]; split_ifs <;> simp [Fin.ext_iff] <;> omega
          have hadj : I.Adj (e.symm (e f)) (e.symm (.inr j)) :=
            e.symm.map_adj_iff.mpr (by rw [h]; simp [hij])
          rw [e.symm_apply_apply] at hadj
          exact isIsolated_singletonCoalitionGraph_of_isUniversal hf _ hadj
      have hne_inr : ∀ v : {v : V | v ≠ f}, ∃ i : Fin (Fintype.card V - 1), e v.1 = .inr i := by
        intro v
        cases h : e v.1 with
        | inl i =>
          exact absurd (e.injective ((h.trans (congrArg Sum.inl (Subsingleton.elim i 0))).trans
            hef.symm)) v.2
        | inr i => exact ⟨i, rfl⟩
      let eSub : {v : V | v ≠ f} ≃ Fin (Fintype.card V - 1) :=
        { toFun := fun v ↦ (hne_inr v).choose
          invFun := fun i ↦ ⟨e.symm (.inr i), fun h ↦ by
            have := congrArg e h; rw [e.apply_symm_apply, hef] at this; simp at this⟩
          left_inv := fun v ↦ by
            apply Subtype.ext
            exact e.injective (by rw [e.apply_symm_apply, ← (hne_inr v).choose_spec])
          right_inv := fun i ↦ by
            have hne' : e.symm (.inr i) ≠ f := fun h ↦ by
              have := congrArg e h; rw [e.apply_symm_apply, hef] at this; simp at this
            have hspec := (hne_inr ⟨e.symm (.inr i), hne'⟩).choose_spec
            have heq : Sum.inr i = Sum.inr (hne_inr ⟨e.symm (.inr i), hne'⟩).choose :=
              (e.apply_symm_apply (.inr i)).symm.trans hspec
            exact (Sum.inr.inj heq).symm }
      have eTop : I.induce {v : V | v ≠ f} ≃g (⊤ : SimpleGraph (Fin (Fintype.card V - 1))) :=
        { toEquiv := eSub
          map_rel_iff' := fun {a b} ↦ by
            have hi := (hne_inr a).choose_spec
            have hj := (hne_inr b).choose_spec
            change (eSub a ≠ eSub b) ↔ I.Adj a.1 b.1
            rw [← e.map_adj_iff, hi, hj, sum_adj]
            simp only [top_adj, eSub, Equiv.coe_fn_mk] }
      have eH1Top : singletonCoalitionGraph (G.induce {v : V | v ≠ f}) ≃g
          (⊤ : SimpleGraph (Fin (Fintype.card V - 1))) :=
        (singletonCoalitionGraphInduceNeIso hf).symm.trans eTop
      have hcard_sub : 2 ≤ Fintype.card {v : V | v ≠ f} := by
        have hc := Fintype.card_congr eSub
        rw [Fintype.card_fin] at hc; omega
      let a₀ := eH1Top.symm ⟨0, by omega⟩
      exact hH1.not_isUniversal a₀ fun w hwa ↦
        eH1Top.map_adj_iff.mp (by
          change (⊤ : SimpleGraph (Fin (Fintype.card V - 1))).Adj (eH1Top a₀) (eH1Top w)
          exact eH1Top.injective.ne hwa)

/-- **Theorem**: If $G$ is an SP-graph with $\delta(G) = 2$ containing at
least one full vertex, then $L_{\mathrm{SCC}}(G) = 1$. -/
theorem sccLength_eq_one_of_minDegree_two_universal [Fintype V] {G : SimpleGraph V}
    (hsp : IsSingletonPartitionGraph G) (hmd : graphMinDegree G = 2)
    (hfull : ∃ u : V, G.IsUniversal u) : sccLength G = 1 :=
  sccLength_eq_of_isMaxFiniteSCChain
    (isMaxFiniteSCChain_one_of_minDegree_two_universal hsp hmd hfull)

end MinDegreeTwoUniversalChains

/-! ### 2. Case $\mathcal{H}_2^1$ -/

section CaseH21

variable {V : Type*}

private def k4MinusEdge : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelK4MinusEdgeAdj : DecidableRel k4MinusEdge.Adj := fun u v ↦
  inferInstanceAs <| Decidable (u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)))

private def k4PlusDeg2 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.1 ∈ ({1, 2} : Finset ℕ) ∨ v.1 ∈ ({1, 2} : Finset ℕ)) ∨
    (u.1 = 0 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelK4PlusDeg2Adj : DecidableRel k4PlusDeg2.Adj := fun u v ↦
  inferInstanceAs <| Decidable (u ≠ v ∧ ((u.1 ∈ ({1, 2} : Finset ℕ) ∨
    v.1 ∈ ({1, 2} : Finset ℕ)) ∨ (u.1 = 0 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 0)))

private lemma k4MinusEdge_chain_props :
    IsSingletonPartitionGraph k4MinusEdge ∧
      Nonempty (singletonCoalitionGraph k4MinusEdge ≃g
        ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)))) ∧
      ¬ IsSingletonPartitionGraph ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) := by
  refine ⟨by decide, ⟨{
    toFun := fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inl 1 | 3 => .inr 1
    invFun := fun | .inl 0 => 1 | .inl 1 => 2 | .inr 0 => 0 | .inr 1 => 3
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := by rintro (a | a) <;> fin_cases a <;> rfl
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩, by decide⟩

private lemma k4PlusDeg2_chain_props :
    IsSingletonPartitionGraph k4PlusDeg2 ∧
      Nonempty (singletonCoalitionGraph k4PlusDeg2 ≃g
        ((⊥ : SimpleGraph (Fin 2)) ⊕g pathGraph 3)) ∧
      ¬ IsSingletonPartitionGraph ((⊥ : SimpleGraph (Fin 2)) ⊕g pathGraph 3) := by
  refine ⟨by decide, ⟨{
    toFun := fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inl 1 | 3 => .inr 1 | 4 => .inr 2
    invFun := fun | .inl 0 => 1 | .inl 1 => 2 | .inr 0 => 0 | .inr 1 => 3 | .inr 2 => 4
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := by rintro (a | a) <;> fin_cases a <;> rfl
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩, by decide⟩

/-- `\overline{K}_2 + K_3` is an SP-graph whose SC-graph is `\overline{K}_3 ∪ K_2` (non-SP). -/
lemma k2PlusK3_chain_props :
    IsSingletonPartitionGraph ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3))) ∧
      Nonempty (singletonCoalitionGraph
        ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3))) ≃g
          ((⊥ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2)))) ∧
      ¬ IsSingletonPartitionGraph ((⊥ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))) := by
  refine ⟨by decide, ⟨{
    toFun := fun | .inl i => .inr i | .inr j => .inl j
    invFun := fun | .inl j => .inr j | .inr i => .inl i
    left_inv := by rintro (a | b) <;> rfl
    right_inv := by rintro (b | a) <;> rfl
    map_rel_iff' := fun {u v} ↦ by
      rcases u with a | b <;> rcases v with c | d
      · fin_cases a <;> fin_cases c <;> decide
      · fin_cases a <;> fin_cases d <;> decide
      · fin_cases b <;> fin_cases c <;> decide
      · fin_cases b <;> fin_cases d <;> decide }⟩, by decide⟩

private lemma h21_two_or_three_cases [Fintype V] {B : SimpleGraph V}
    (hspB : IsSingletonPartitionGraph B) (hB : IsInH21 B) :
    Nonempty (B ≃g (⊤ : SimpleGraph (Fin 4))) ∨
    Nonempty (B ≃g ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 3)))) ∨
    Nonempty (B ≃g k4MinusEdge) ∨
    Nonempty (B ≃g k4PlusDeg2) := by
  classical
  rw [isInH21_def] at hB
  rcases hB with ⟨x', y', z', R₁', hxy, hxz, hyz, hd, huniv, hRne, hclq, hind, hR⟩
  have hxy_adj : B.Adj x' y' := hclq (by simp) (by simp) hxy
  have hxz_adj : B.Adj x' z' := hclq (by simp) (by simp) hxz
  have hyz_adj : B.Adj y' z' := hclq (by simp) (by simp) hyz
  have hnR : ∀ {r : V}, r ∈ R₁' → r ≠ x' ∧ r ≠ y' ∧ r ≠ z' := fun hr ↦ by
    have hm : _ ∉ ({x', y', z'} : Set V) := fun h ↦ Set.disjoint_left.mp hd h hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
  have hy_univ : B.IsUniversal y' := fun w hwy ↦ by
    have hm : w ∈ ({x', y', z'} ∪ R₁' : Set V) := huniv ▸ Set.mem_univ w
    rcases hm with (rfl | rfl | rfl) | hr
    · exact hclq (by simp) (by simp) hxy.symm
    · exact absurd rfl hwy
    · exact hclq (by simp) (by simp) hyz
    · exact (hR w hr).1
  have hz_univ : B.IsUniversal z' := fun w hwz ↦ by
    have hm : w ∈ ({x', y', z'} ∪ R₁' : Set V) := huniv ▸ Set.mem_univ w
    rcases hm with (rfl | rfl | rfl) | hr
    · exact hclq (by simp) (by simp) hxz.symm
    · exact hclq (by simp) (by simp) hyz.symm
    · exact absurd rfl hwz
    · exact (hR w hr).2
  let S₁ : Set V := {v : V | v ≠ y'}
  let z₁ : S₁ := ⟨z', hyz.symm⟩
  let S₂ : Set S₁ := {v : S₁ | v ≠ z₁}
  let B₂ := (B.induce S₁).induce S₂
  have hz₁_univ : (B.induce S₁).IsUniversal z₁ := fun w hw ↦
    hz_univ fun heq ↦ hw (Subtype.ext heq)
  have hsp2 : IsSingletonPartitionGraph B₂ :=
    (isSingletonPartitionGraph_iff_induce_ne hz₁_univ).mp
      ((isSingletonPartitionGraph_iff_induce_ne hy_univ).mp hspB)
  let x₂ : S₂ := ⟨⟨x', hxy⟩, fun heq ↦ hxz (congrArg Subtype.val heq)⟩
  have hS₂_cov : ∀ u : S₂, u = x₂ ∨ u.1.1 ∈ R₁' := fun u ↦ by
    have hm : u.1.1 ∈ ({x', y', z'} ∪ R₁' : Set V) := huniv ▸ Set.mem_univ u.1.1
    rcases hm with (hux | huy | huz) | hr
    · exact Or.inl (Subtype.ext (Subtype.ext hux))
    · exact absurd huy u.1.2
    · exact absurd (Subtype.ext (show u.1.1 = z' from huz)) u.2
    · exact Or.inr hr
  have hB₂_indep : ∀ u v : S₂, u ≠ x₂ → v ≠ x₂ → ¬ B₂.Adj u v := fun u v hu hv hadj ↦ by
    rcases hS₂_cov u with rfl | huR
    · exact hu rfl
    · rcases hS₂_cov v with rfl | hvR
      · exact hv rfl
      · exact hind huR hvR (fun heq ↦ B₂.ne_of_adj hadj (Subtype.ext (Subtype.ext heq))) hadj
  by_cases hx_all : ∀ r ∈ R₁', B.Adj x' r
  · have hx₂_univ : B₂.IsUniversal x₂ := fun u hu ↦ by
      rcases hS₂_cov u with rfl | huR
      · exact absurd rfl hu
      · exact hx_all u.1.1 huR
    let S₃ : Set S₂ := {u : S₂ | u ≠ x₂}
    let B₃ := B₂.induce S₃
    have hsp3 : IsSingletonPartitionGraph B₃ :=
      (isSingletonPartitionGraph_iff_induce_ne hx₂_univ).mp hsp2
    have hB₃bot : B₃ = ⊥ := by
      ext a b; refine ⟨fun hadj ↦ hB₂_indep a.1 b.1 a.2 b.2 hadj, fun h ↦ False.elim h⟩
    obtain ⟨r₀, hr₀⟩ := hRne
    have hr₀_ne : (⟨⟨r₀, (hnR hr₀).2.1⟩,
        fun h ↦ (hnR hr₀).2.2 (congrArg Subtype.val h)⟩ : S₂) ≠ x₂ :=
      fun h ↦ (hnR hr₀).1 (congrArg (fun z : S₂ ↦ z.1.1) h)
    have : Nonempty S₃ := ⟨⟨_, hr₀_ne⟩⟩
    have hmd3 : graphMinDegree B₃ = 0 := by
      rw [hB₃bot, graphMinDegree_eq, minDegree_eq_zero_iff]
      exact ⟨Classical.arbitrary S₃, fun _ h ↦ h⟩
    obtain ⟨e3⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero B₃ hmd3).mp hsp3
    have hc3 : Fintype.card S₃ ≤ 2 := by
      by_contra hgt
      have hadj : B₃.Adj (e3.symm (.inr ⟨0, by omega⟩)) (e3.symm (.inr ⟨1, by omega⟩)) :=
        e3.symm.map_adj_iff.mpr (by
          change ((⊥ : SimpleGraph (Fin 1)) ⊕g
            (⊤ : SimpleGraph (Fin (Fintype.card S₃ - 1)))).Adj
            (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩)
          simp [Fin.ext_iff])
      exact hB₂_indep _ _ (e3.symm (.inr ⟨0, by omega⟩)).2 (e3.symm (.inr ⟨1, by omega⟩)).2 hadj
    have h1 : Fintype.card S₁ = Fintype.card V - 1 := by
      have := Fintype.card_subtype_compl (fun v : V ↦ v = y')
      simp only [Fintype.card_unique] at this
      exact this
    have h2 : Fintype.card S₂ = Fintype.card S₁ - 1 := by
      have := Fintype.card_subtype_compl (fun v : S₁ ↦ v = z₁)
      simp only [Fintype.card_unique] at this
      exact this
    have h3 : Fintype.card S₃ = Fintype.card S₂ - 1 := by
      have := Fintype.card_subtype_compl (fun v : S₂ ↦ v = x₂)
      simp only [Fintype.card_unique] at this
      exact this
    have hcard_ge4 : 4 ≤ Fintype.card V := by
      have hc4 : ({x', y', z', r₀} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, (hnR hr₀).1.symm]),
          Finset.card_insert_of_notMem (by simp [hyz, (hnR hr₀).2.1.symm]),
          Finset.card_pair (hnR hr₀).2.2.symm]
      exact hc4 ▸ Finset.card_le_univ _
    have hcard_R1 : Fintype.card S₃ = 1 ∨ Fintype.card S₃ = 2 := by
      have : 1 ≤ Fintype.card S₃ := Fintype.card_pos; omega
    have hx_univ : B.IsUniversal x' := fun w hwx ↦ by
      have hm : w ∈ ({x', y', z'} ∪ R₁' : Set V) := huniv ▸ Set.mem_univ w
      rcases hm with (rfl | rfl | rfl) | hr
      · exact absurd rfl hwx
      · exact hclq (by simp) (by simp) hxy
      · exact hclq (by simp) (by simp) hxz
      · exact hx_all w hr
    rcases hcard_R1 with hc1 | hc2
    · left
      have hcard4 : Fintype.card V = 4 := by omega
      let f : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard4
      refine ⟨{ toEquiv := f, map_rel_iff' := fun {u v} ↦ ?_ }⟩
      rw [top_adj]
      refine ⟨fun hne ↦ ?_, fun hadj ↦ f.injective.ne (B.ne_of_adj hadj)⟩
      have huv : u ≠ v := fun h ↦ hne (congrArg f h)
      have hsub : Subsingleton S₃ := Fintype.card_le_one_iff_subsingleton.mp hc1.le
      by_cases hu : u = x' ∨ u = y' ∨ u = z'
      · rcases hu with rfl | rfl | rfl <;> [exact hx_univ huv; exact hy_univ huv; exact hz_univ huv]
      · by_cases hv : v = x' ∨ v = y' ∨ v = z'
        · rcases hv with rfl | rfl | rfl <;>
            [exact (hx_univ huv.symm).symm; exact (hy_univ huv.symm).symm;
             exact (hz_univ huv.symm).symm]
        · exfalso
          simp only [not_or] at hu hv
          let su : S₃ := ⟨⟨⟨u, hu.2.1⟩, fun h ↦ hu.2.2 (congrArg Subtype.val h)⟩,
            fun h ↦ hu.1 (congrArg (fun z : S₂ ↦ z.1.1) h)⟩
          let sv : S₃ := ⟨⟨⟨v, hv.2.1⟩, fun h ↦ hv.2.2 (congrArg Subtype.val h)⟩,
            fun h ↦ hv.1 (congrArg (fun z : S₂ ↦ z.1.1) h)⟩
          exact huv (congrArg (fun z : S₃ ↦ z.1.1.1) (Subsingleton.elim su sv))
    · right; left
      let eS3 : S₃ ≃ Fin 2 := Fintype.equivFinOfCardEq hc2
      let r_a := (eS3.symm 0).1.1.1
      let r_b := (eS3.symm 1).1.1.1
      have hrab : r_a ≠ r_b := fun h ↦ by
        have : eS3.symm 0 = eS3.symm 1 := Subtype.ext (Subtype.ext (Subtype.ext h))
        exact absurd (eS3.symm.injective this) (by decide)
      have hraR : r_a ∈ R₁' := by
        rcases hS₂_cov (eS3.symm 0).1 with h | hr
        · exact absurd h (eS3.symm 0).2
        · exact hr
      have hrbR : r_b ∈ R₁' := by
        rcases hS₂_cov (eS3.symm 1).1 with h | hr
        · exact absurd h (eS3.symm 1).2
        · exact hr
      have hR_cov : ∀ r ∈ R₁', r = r_a ∨ r = r_b := fun r hr ↦ by
        let sr : S₃ := ⟨⟨⟨r, (hnR hr).2.1⟩, fun h ↦ (hnR hr).2.2 (congrArg Subtype.val h)⟩,
          fun h ↦ (hnR hr).1 (congrArg (fun z : S₂ ↦ z.1.1) h)⟩
        have hk : eS3 sr = 0 ∨ eS3 sr = 1 := by
          generalize eS3 sr = k; fin_cases k <;> simp
        rcases hk with h0 | h1
        · left; have := eS3.symm_apply_apply sr; rw [h0] at this
          exact congrArg (fun z : S₃ ↦ z.1.1.1) this.symm
        · right; have := eS3.symm_apply_apply sr; rw [h1] at this
          exact congrArg (fun z : S₃ ↦ z.1.1.1) this.symm
      let fwd : Fin 2 ⊕ Fin 3 → V
        | .inl 0 => r_a | .inl 1 => r_b
        | .inr 0 => x' | .inr 1 => y' | .inr 2 => z'
      let bwd : V → Fin 2 ⊕ Fin 3 := fun v ↦
        if v = x' then .inr 0 else if v = y' then .inr 1 else if v = z' then .inr 2
        else if v = r_a then .inl 0 else .inl 1
      refine ⟨RelIso.symm {
        toFun := fwd, invFun := bwd
        left_inv := fun w ↦ by
          rcases w with i | j
          · fin_cases i
            · simp [fwd, bwd, (hnR hraR).1, (hnR hraR).2.1, (hnR hraR).2.2]
            · simp [fwd, bwd, (hnR hrbR).1, (hnR hrbR).2.1, (hnR hrbR).2.2, hrab.symm]
          · fin_cases j <;> simp [fwd, bwd, hxy.symm, hxz.symm, hyz.symm]
        right_inv := fun v ↦ by
          have hm : v ∈ ({x', y', z'} ∪ R₁' : Set V) := huniv ▸ Set.mem_univ v
          rcases hm with (rfl | rfl | rfl) | hr
          · simp [fwd, bwd]
          · simp [fwd, bwd, hxy.symm]
          · simp [fwd, bwd, hxz.symm, hyz.symm]
          · rcases hR_cov v hr with rfl | rfl
            · simp [fwd, bwd, (hnR hraR).1, (hnR hraR).2.1, (hnR hraR).2.2]
            · simp [fwd, bwd, (hnR hrbR).1, (hnR hrbR).2.1, (hnR hrbR).2.2, hrab.symm]
        map_rel_iff' := fun {u v} ↦ by
          rcases u with i | j <;> rcases v with i' | j'
          · fin_cases i <;> fin_cases i' <;> simp only [Equiv.coe_fn_mk, fwd, join_adj_inl,
              bot_adj, iff_false]
            · exact B.loopless.irrefl r_a
            · exact hind hraR hrbR hrab
            · exact hind hrbR hraR hrab.symm
            · exact B.loopless.irrefl r_b
          · fin_cases i <;> fin_cases j' <;> simp only [Equiv.coe_fn_mk, fwd, join_adj_inl_inr,
              iff_true]
            · exact (hx_all r_a hraR).symm
            · exact (hR r_a hraR).1.symm
            · exact (hR r_a hraR).2.symm
            · exact (hx_all r_b hrbR).symm
            · exact (hR r_b hrbR).1.symm
            · exact (hR r_b hrbR).2.symm
          · fin_cases j <;> fin_cases i' <;> simp only [Equiv.coe_fn_mk, fwd, join_adj_inr_inl,
              iff_true]
            · exact hx_all r_a hraR
            · exact hx_all r_b hrbR
            · exact (hR r_a hraR).1
            · exact (hR r_b hrbR).1
            · exact (hR r_a hraR).2
            · exact (hR r_b hrbR).2
          · fin_cases j <;> fin_cases j'
            · simp only [Equiv.coe_fn_mk, fwd, join_adj_inr, top_adj, ne_eq, not_true_eq_false,
                iff_false]; exact B.loopless.irrefl x'
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hxy_adj⟩
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hxz_adj⟩
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hxy_adj.symm⟩
            · simp only [Equiv.coe_fn_mk, fwd, join_adj_inr, top_adj, ne_eq, not_true_eq_false,
                iff_false]; exact B.loopless.irrefl y'
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hyz_adj⟩
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hxz_adj.symm⟩
            · exact ⟨fun _ ↦ by decide, fun _ ↦ hyz_adj.symm⟩
            · simp only [Equiv.coe_fn_mk, fwd, join_adj_inr, top_adj, ne_eq, not_true_eq_false,
                iff_false]; exact B.loopless.irrefl z' }⟩
  · push Not at hx_all
    obtain ⟨r₀, hr₀, hnxr₀⟩ := hx_all
    let s₀ : S₂ := ⟨⟨r₀, (hnR hr₀).2.1⟩, fun h ↦ (hnR hr₀).2.2 (congrArg Subtype.val h)⟩
    have hs₀_ne : s₀ ≠ x₂ := fun h ↦ (hnR hr₀).1 (congrArg (fun z : S₂ ↦ z.1.1) h)
    have hs₀_iso : B₂.IsIsolated s₀ := fun u hadj ↦ by
      rcases hS₂_cov u with rfl | huR
      · exact hnxr₀ hadj.symm
      · exact hB₂_indep s₀ u hs₀_ne (fun h ↦ (hnR huR).1 (congrArg (fun z : S₂ ↦ z.1.1) h)) hadj
    have : Nonempty S₂ := ⟨s₀⟩
    have hmd2 : graphMinDegree B₂ = 0 := by
      rw [graphMinDegree_eq, minDegree_eq_zero_iff]; exact ⟨s₀, hs₀_iso⟩
    obtain ⟨e2⟩ := (isSingletonPartitionGraph_iff_of_minDegree_zero B₂ hmd2).mp hsp2
    have hc2_ge2 : 2 ≤ Fintype.card S₂ := Fintype.one_lt_card_iff.mpr ⟨s₀, x₂, hs₀_ne⟩
    have hc2_le3 : Fintype.card S₂ ≤ 3 := by
      by_contra hgt
      let a₀ := e2.symm (.inr ⟨0, by omega⟩)
      let a₁ := e2.symm (.inr ⟨1, by omega⟩)
      let a₂ := e2.symm (.inr ⟨2, by omega⟩)
      have h01 : B₂.Adj a₀ a₁ := e2.symm.map_adj_iff.mpr (by
        change ((⊥ : SimpleGraph (Fin 1)) ⊕g
          (⊤ : SimpleGraph (Fin (Fintype.card S₂ - 1)))).Adj
          (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩); simp [Fin.ext_iff])
      have h02 : B₂.Adj a₀ a₂ := e2.symm.map_adj_iff.mpr (by
        change ((⊥ : SimpleGraph (Fin 1)) ⊕g
          (⊤ : SimpleGraph (Fin (Fintype.card S₂ - 1)))).Adj
          (.inr ⟨0, by omega⟩) (.inr ⟨2, by omega⟩); simp [Fin.ext_iff])
      have h12 : B₂.Adj a₁ a₂ := e2.symm.map_adj_iff.mpr (by
        change ((⊥ : SimpleGraph (Fin 1)) ⊕g
          (⊤ : SimpleGraph (Fin (Fintype.card S₂ - 1)))).Adj
          (.inr ⟨1, by omega⟩) (.inr ⟨2, by omega⟩); simp [Fin.ext_iff])
      by_cases ha0 : a₀ = x₂
      · exact hB₂_indep a₁ a₂ (fun h ↦ B₂.ne_of_adj h01 (ha0.trans h.symm))
          (fun h ↦ B₂.ne_of_adj h02 (ha0.trans h.symm)) h12
      · by_cases ha1 : a₁ = x₂
        · exact hB₂_indep a₀ a₂ ha0 (fun h ↦ B₂.ne_of_adj h12 (ha1.trans h.symm)) h02
        · exact hB₂_indep a₀ a₁ ha0 ha1 h01
    have hc2_cases : Fintype.card S₂ = 2 ∨ Fintype.card S₂ = 3 := by omega
    rcases hc2_cases with hcard2 | hcard3
    · right; right; left
      have hR_uniq : ∀ r ∈ R₁', r = r₀ := fun r hr ↦ by
        by_contra hrr₀
        let sr : S₂ := ⟨⟨r, (hnR hr).2.1⟩, fun h ↦ (hnR hr).2.2 (congrArg Subtype.val h)⟩
        have hsr_x : sr ≠ x₂ := fun h ↦ (hnR hr).1 (congrArg (fun z : S₂ ↦ z.1.1) h)
        have hsr_0 : sr ≠ s₀ := fun h ↦ hrr₀ (congrArg (fun z : S₂ ↦ z.1.1) h)
        have hc3 : ({x₂, s₀, sr} : Finset S₂).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hs₀_ne.symm, hsr_x.symm]),
            Finset.card_pair hsr_0.symm]
        have := Finset.card_le_univ ({x₂, s₀, sr} : Finset S₂); omega
      let fwd : Fin 4 → V
        | 0 => x' | 1 => y' | 2 => z' | 3 => r₀
      let bwd : V → Fin 4 := fun v ↦
        if v = x' then 0 else if v = y' then 1 else if v = z' then 2 else 3
      refine ⟨RelIso.symm {
        toFun := fwd, invFun := bwd
        left_inv := fun i ↦ by
          fin_cases i <;> simp [fwd, bwd, hxy.symm, hxz.symm, hyz.symm,
            (hnR hr₀).1, (hnR hr₀).2.1, (hnR hr₀).2.2]
        right_inv := fun v ↦ by
          have hm : v ∈ ({x', y', z'} ∪ R₁' : Set V) := huniv ▸ Set.mem_univ v
          rcases hm with (rfl | rfl | rfl) | hr
          · simp [fwd, bwd]
          · simp [fwd, bwd, hxy.symm]
          · simp [fwd, bwd, hxz.symm, hyz.symm]
          · obtain rfl := hR_uniq v hr
            simp [fwd, bwd, (hnR hr₀).1, (hnR hr₀).2.1, (hnR hr₀).2.2]
        map_rel_iff' := fun {u v} ↦ by
          fin_cases u <;> fin_cases v
          · exact ⟨fun h ↦ (B.loopless.irrefl x' h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxy_adj⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxz_adj⟩
          · exact ⟨fun h ↦ (hnxr₀ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxy_adj.symm⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl y' h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hyz_adj⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₀ hr₀).1⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxz_adj.symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hyz_adj.symm⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl z' h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₀ hr₀).2⟩
          · exact ⟨fun h ↦ (hnxr₀ h.symm).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₀ hr₀).1.symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₀ hr₀).2.symm⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl r₀ h).elim, fun h ↦ absurd h (by decide)⟩ }⟩
    · right; right; right
      have he2_s0 : e2 s₀ = .inl 0 := by
        cases h : e2 s₀ with
        | inl i => exact congrArg Sum.inl (Subsingleton.elim i 0)
        | inr i =>
          exfalso
          let j : Fin (Fintype.card S₂ - 1) :=
            if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hij : i ≠ j := by dsimp [j]; split_ifs <;> simp [Fin.ext_iff] <;> omega
          have hadj : B₂.Adj (e2.symm (e2 s₀)) (e2.symm (.inr j)) :=
            e2.symm.map_adj_iff.mpr (by rw [h]; simp [hij])
          rw [e2.symm_apply_apply] at hadj
          exact hs₀_iso _ hadj
      let a₀ := e2.symm (.inr ⟨0, by omega⟩)
      let a₁ := e2.symm (.inr ⟨1, by omega⟩)
      have ha01_adj : B₂.Adj a₀ a₁ := e2.symm.map_adj_iff.mpr (by
        change ((⊥ : SimpleGraph (Fin 1)) ⊕g
          (⊤ : SimpleGraph (Fin (Fintype.card S₂ - 1)))).Adj
          (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩); simp [Fin.ext_iff])
      have hor_x2 : a₀ = x₂ ∨ a₁ = x₂ := by
        by_contra hnot; push Not at hnot
        exact hB₂_indep a₀ a₁ hnot.1 hnot.2 ha01_adj
      obtain ⟨s₁, hs₁_ne_x, hs₁_ne_0, hxs₁_adj⟩ : ∃ s₁ : S₂, s₁ ≠ x₂ ∧ s₁ ≠ s₀ ∧ B₂.Adj x₂ s₁ := by
        rcases hor_x2 with ha0 | ha1
        · refine ⟨a₁, fun h ↦ B₂.ne_of_adj ha01_adj (ha0.trans h.symm), fun h ↦ ?_,
            ha0 ▸ ha01_adj⟩
          have := congrArg e2 h; simp [a₁, he2_s0] at this
        · refine ⟨a₀, fun h ↦ B₂.ne_of_adj ha01_adj (h.trans ha1.symm), fun h ↦ ?_,
            (ha1 ▸ ha01_adj).symm⟩
          have := congrArg e2 h; simp [a₀, he2_s0] at this
      let r₁ := s₁.1.1
      have hr₁R : r₁ ∈ R₁' := by
        rcases hS₂_cov s₁ with h | hr
        · exact absurd h hs₁_ne_x
        · exact hr
      have hr10 : r₁ ≠ r₀ := fun h ↦ hs₁_ne_0 (Subtype.ext (Subtype.ext h))
      have hxr₁ : B.Adj x' r₁ := hxs₁_adj
      have hR_cov : ∀ r ∈ R₁', r = r₀ ∨ r = r₁ := fun r hr ↦ by
        by_contra hnot; push Not at hnot
        let sr : S₂ := ⟨⟨r, (hnR hr).2.1⟩, fun h ↦ (hnR hr).2.2 (congrArg Subtype.val h)⟩
        have h1' : sr ≠ x₂ := fun h ↦ (hnR hr).1 (congrArg (fun z : S₂ ↦ z.1.1) h)
        have h2' : sr ≠ s₀ := fun h ↦ hnot.1 (congrArg (fun z : S₂ ↦ z.1.1) h)
        have h3' : sr ≠ s₁ := fun h ↦ hnot.2 (congrArg (fun z : S₂ ↦ z.1.1) h)
        have hc4 : ({x₂, s₀, s₁, sr} : Finset S₂).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hs₀_ne.symm, hs₁_ne_x.symm, h1'.symm]),
            Finset.card_insert_of_notMem (by simp [hs₁_ne_0.symm, h2'.symm]),
            Finset.card_pair h3'.symm]
        have := Finset.card_le_univ ({x₂, s₀, s₁, sr} : Finset S₂); omega
      let fwd : Fin 5 → V
        | 0 => x' | 1 => y' | 2 => z' | 3 => r₀ | 4 => r₁
      let bwd : V → Fin 5 := fun v ↦
        if v = x' then 0 else if v = y' then 1 else if v = z' then 2
        else if v = r₀ then 3 else 4
      refine ⟨RelIso.symm {
        toFun := fwd, invFun := bwd
        left_inv := fun i ↦ by
          fin_cases i <;> simp [fwd, bwd, hxy.symm, hxz.symm, hyz.symm,
            (hnR hr₀).1, (hnR hr₀).2.1, (hnR hr₀).2.2,
            (hnR hr₁R).1, (hnR hr₁R).2.1, (hnR hr₁R).2.2, hr10]
        right_inv := fun v ↦ by
          have hm : v ∈ ({x', y', z'} ∪ R₁' : Set V) := huniv ▸ Set.mem_univ v
          rcases hm with (rfl | rfl | rfl) | hr
          · simp [fwd, bwd]
          · simp [fwd, bwd, hxy.symm]
          · simp [fwd, bwd, hxz.symm, hyz.symm]
          · rcases hR_cov v hr with rfl | rfl
            · simp [fwd, bwd, (hnR hr₀).1, (hnR hr₀).2.1, (hnR hr₀).2.2]
            · simp [fwd, bwd, (hnR hr₁R).1, (hnR hr₁R).2.1, (hnR hr₁R).2.2, hr10]
        map_rel_iff' := fun {u v} ↦ by
          fin_cases u <;> fin_cases v
          · exact ⟨fun h ↦ (B.loopless.irrefl x' h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxy_adj⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxz_adj⟩
          · exact ⟨fun h ↦ (hnxr₀ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxr₁⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxy_adj.symm⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl y' h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hyz_adj⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₀ hr₀).1⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₁ hr₁R).1⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxz_adj.symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hyz_adj.symm⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl z' h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₀ hr₀).2⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₁ hr₁R).2⟩
          · exact ⟨fun h ↦ (hnxr₀ h.symm).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₀ hr₀).1.symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₀ hr₀).2.symm⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl r₀ h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ (hind hr₀ hr₁R hr10.symm h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ hxr₁.symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₁ hr₁R).1.symm⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ (hR r₁ hr₁R).2.symm⟩
          · exact ⟨fun h ↦ (hind hr₁R hr₀ hr10 h).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ (B.loopless.irrefl r₁ h).elim, fun h ↦ absurd h (by decide)⟩ }⟩

/-- **Lemma**: Characterization of the $G$-SC chain when
$B = \mathrm{CG}(G, \Gamma_1) \in \mathcal{H}_2^1$ is an SP-graph. -/
theorem scChain_of_isInH21 [Fintype V] {G : SimpleGraph V}
    (hspG : IsSingletonPartitionGraph G)
    (hspB : IsSingletonPartitionGraph (singletonCoalitionGraph G))
    (hB : IsInH21 (singletonCoalitionGraph G)) :
    HasMaxSCChain2 G (singletonCoalitionGraph G) (⊥ : SimpleGraph (Fin 4)) ∨
    HasMaxSCChain2 G (singletonCoalitionGraph G)
      ((⊥ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))) ∨
    HasMaxSCChain2 G (singletonCoalitionGraph G)
      ((⊥ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ∨
    HasMaxSCChain2 G (singletonCoalitionGraph G)
      ((⊥ : SimpleGraph (Fin 2)) ⊕g pathGraph 3) := by
  rcases h21_two_or_three_cases hspB hB with he | he | he | he
  · left
    obtain ⟨e⟩ := he
    obtain ⟨e2⟩ := singletonCoalitionGraph_top_fin_four_iso
    exact hasMaxSCChain2_of_iso hspG hspB Iso.refl
      ((singletonCoalitionGraphIso e).trans e2) not_isSingletonPartitionGraph_bot_fin_four
  · right; left
    obtain ⟨e⟩ := he
    obtain ⟨_, ⟨e2⟩, hnsp2⟩ := k2PlusK3_chain_props
    exact hasMaxSCChain2_of_iso hspG hspB Iso.refl
      ((singletonCoalitionGraphIso e).trans e2) hnsp2
  · right; right; left
    obtain ⟨e⟩ := he
    obtain ⟨_, ⟨e2⟩, hnsp2⟩ := k4MinusEdge_chain_props
    exact hasMaxSCChain2_of_iso hspG hspB Iso.refl
      ((singletonCoalitionGraphIso e).trans e2) hnsp2
  · right; right; right
    obtain ⟨e⟩ := he
    obtain ⟨_, ⟨e2⟩, hnsp2⟩ := k4PlusDeg2_chain_props
    exact hasMaxSCChain2_of_iso hspG hspB Iso.refl
      ((singletonCoalitionGraphIso e).trans e2) hnsp2

end CaseH21

end Papers.arxiv_2304_07606
