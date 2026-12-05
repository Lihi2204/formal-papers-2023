module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Independence Numbers of Trees, Unicyclic Graphs, Cycles, and Bicyclic Families

This module establishes the independence-number bounds and exact formulas used in Section 4 of
Jinwon Choi and Jooyeon Park, *The minimal spectral radius with given independence number*
(`arXiv:2304.06290`):

1. Monotonicity of `SimpleGraph.indepNum` under subgraph inclusion (`indepNum_mono_of_le`) and
   lower bounds `⌈|V| / 2⌉ ≤ G.indepNum` for trees (`ceil_half_le_indepNum_of_isTree`) and
   `⌊|V| / 2⌋ ≤ G.indepNum` for unicyclic graphs (`half_le_indepNum_of_isUnicyclic`).
2. Exact independence number `(cycleGraph n).indepNum = n / 2` (`indepNum_cycleGraph`) and its
   parity characterization (`indepNum_cycleGraph_of_odd`, `indepNum_cycleGraph_of_even`).
3. Exact independence numbers of the three canonical bicyclic families $P(m, p, q)$, $C(m, q)$,
   and $B(m, p, q)$ (`indepNum_thetaBicyclic`, `indepNum_coalescedCycles`,
   `indepNum_dumbbellBicyclic`).

## Main declarations

* `indepNum_mono_of_le`, `ceil_half_le_indepNum_of_colorable_two`,
  `ceil_half_le_indepNum_of_isTree`, `half_le_indepNum_of_isUnicyclic`.
* `indepNum_pathGraph`, `indepNum_cycleGraph`, `indepNum_cycleGraph_of_odd`,
  `indepNum_cycleGraph_of_even`.
* `indepNum_thetaBicyclic`, `indepNum_coalescedCycles`, `indepNum_dumbbellBicyclic`.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Section 4):

* Section 4 preamble (lines 450–462): `ceil_half_le_indepNum_of_isTree`,
  `indepNum_cycleGraph_of_odd`, `half_le_indepNum_of_isUnicyclic` (citing West,
  *Introduction to Graph Theory*, Exercise 3.1.41).
* Lemma 4.3: `indepNum_thetaBicyclic`, `indepNum_coalescedCycles`,
  `indepNum_dumbbellBicyclic`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. General Independence Bounds for Bipartite, Tree, and Unicyclic Graphs -/

section GeneralBounds

/-- Deleting edges cannot decrease the independence number on a fixed finite vertex set. -/
theorem indepNum_mono_of_le {V : Type*} [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    G.indepNum ≤ H.indepNum := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hind : H.IsIndepSet (s : Set V) := fun u hu v hv hne hadj ↦ hs.1 hu hv hne (hHG hadj)
  exact hs.2 ▸ hind.card_le_indepNum

/-- Every `2`-colorable finite simple graph has independence number at least `⌈|V| / 2⌉₊`. -/
theorem ceil_half_le_indepNum_of_colorable_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcol : G.Colorable 2) :
    ⌈(Fintype.card V : ℚ) / 2⌉₊ ≤ G.indepNum := by
  classical
  obtain ⟨c⟩ := hcol
  let s₀ : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let s₁ : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hs₀ : G.IsIndepSet (s₀ : Set V) := by
    intro u hu v hv _ hadj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, s₀] at hu hv
    exact c.valid hadj (hu.trans hv.symm)
  have hs₁ : G.IsIndepSet (s₁ : Set V) := by
    intro u hu v hv _ hadj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, s₁] at hu hv
    exact c.valid hadj (hu.trans hv.symm)
  have hsum : s₀.card + s₁.card = Fintype.card V := by
    have hdisj : Disjoint s₀ s₁ := Finset.disjoint_filter.mpr fun v _ h0 h1 ↦ by
      rw [h0] at h1; cases h1
    have hunion : s₀ ∪ s₁ = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s₀, s₁]
      rcases c v with ⟨_ | _ | k, hk⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hle₀ : s₀.card ≤ G.indepNum := hs₀.card_le_indepNum
  have hle₁ : s₁.card ≤ G.indepNum := hs₁.card_le_indepNum
  rw [ceil_half_nat_eq]
  omega

/-- Every finite tree has independence number at least `⌈|V| / 2⌉₊`. -/
theorem ceil_half_le_indepNum_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) :
    ⌈(Fintype.card V : ℚ) / 2⌉₊ ≤ G.indepNum :=
  ceil_half_le_indepNum_of_colorable_two hT.colorable_two

/-- Every finite unicyclic graph has independence number at least `⌊|V| / 2⌋`
(`Fintype.card V / 2`). In particular, when `Fintype.card V` is even,
`⌈|V| / 2⌉₊ ≤ G.indepNum`. -/
theorem half_le_indepNum_of_isUnicyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hU : G.IsUnicyclic) :
    Fintype.card V / 2 ≤ G.indepNum := by
  classical
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    have htree : G.IsTree := ⟨hU.1, hacyc⟩
    have hcard := htree.card_edgeFinset
    have hUcard := hU.2
    omega
  rw [IsAcyclic] at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨v₀, c, hc⟩ := hnot_acyc
  have : Nonempty V := ⟨v₀⟩
  let S : Set V := {u | u ≠ v₀}
  let H : SimpleGraph S := G.induce S
  have hH_acyc : H.IsAcyclic := by
    intro u p hp
    let pG : G.Walk u.1 u.1 := p.map ⟨Subtype.val, fun h ↦ h⟩
    have hpG : pG.IsCycle := hp.map Subtype.val_injective
    have hv₀_notMem : v₀ ∉ pG.support := by
      intro hmem
      rw [Walk.support_map] at hmem
      obtain ⟨w, _, hwv⟩ := List.mem_map.mp hmem
      exact w.2 hwv
    rcases c with _ | @⟨_, w, _, hadj_vw, p_tail⟩
    · simp at hc
    · let e₀ : Sym2 V := s(v₀, w)
      have he₀_mem : e₀ ∈ G.edgeFinset := mem_edgeFinset.mpr hadj_vw
      have he₀_not_tail : e₀ ∉ p_tail.edges := (List.nodup_cons.mp hc.edges_nodup).1
      let T : SimpleGraph V := G.deleteEdges {e₀}
      have hT_conn : T.Connected := by
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨q⟩ := hU.1 a b
        induction q with
        | nil => exact Reachable.refl _
        | @cons x y z hxy q ih =>
          refine Reachable.trans ?_ ih
          by_cases h_eq : s(x, y) = e₀
          · rw [Sym2.eq_iff] at h_eq
            rcases h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨p_tail.reverse.toDeleteEdges {e₀} fun e hm hmem ↦ by
                rw [Walk.edges_reverse, List.mem_reverse] at hm
                rw [Set.mem_singleton_iff] at hmem
                exact he₀_not_tail (hmem ▸ hm)⟩
            · exact ⟨p_tail.toDeleteEdges {e₀} fun e hm hmem ↦
                he₀_not_tail (by rw [Set.mem_singleton_iff] at hmem; exact hmem ▸ hm)⟩
          · exact Adj.reachable (deleteEdges_adj.mpr ⟨hxy, Set.notMem_singleton_iff.mpr h_eq⟩)
      have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := by
        have hsdiff : T.edgeFinset = G.edgeFinset \ {e₀} := by ext x; simp [T, mem_edgeFinset]
        rw [hsdiff, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he₀_mem),
          Finset.card_singleton, hU.2]
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
        omega
      have hT_tree : T.IsTree := isTree_iff_connected_and_card.mpr ⟨hT_conn, by
        simpa [Nat.card_eq_fintype_card, edgeFinset] using hT_edges⟩
      let fHT : H →g T :=
        ⟨Subtype.val, fun {a b} hadj ↦ deleteEdges_adj.mpr ⟨hadj, fun hmem ↦ by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact a.2 h1
          · exact b.2 h2⟩⟩
      exact hT_tree.isAcyclic _ (hp.map (f := fHT) Subtype.val_injective)
  have hH_col : H.Colorable 2 := hH_acyc.colorable_two
  have hH_bound := ceil_half_le_indepNum_of_colorable_two hH_col
  have hcard_S : Fintype.card S = Fintype.card V - 1 := by
    change Fintype.card {u : V // ¬ u = v₀} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl (fun u : V ↦ u = v₀)]
    simp
  have hle_G : H.indepNum ≤ G.indepNum := by
    obtain ⟨s, hs⟩ := H.exists_isNIndepSet_indepNum
    rw [← hs.2]
    have hindG :
        G.IsIndepSet ((s.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
      intro a ha b hb hne hadj
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact hs.1 ha' hb' (fun h ↦ hne (congrArg Subtype.val h)) hadj
    exact (Finset.card_map _).symm.trans_le hindG.card_le_indepNum
  rw [hcard_S, ceil_half_nat_eq] at hH_bound
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

end GeneralBounds

/-! ### 2. Path and Cycle Independence Numbers -/

section PathAndCycle

private lemma card_filter_even_fin (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ Even i.1).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.univ_succ, Finset.filter_cons]
    split_ifs with hev
    · rw [Finset.card_cons, Finset.filter_map]
      simp only [Function.Embedding.coeFn_mk, Function.comp_apply, Fin.val_succ,
        Nat.even_add_one, Finset.card_map]
      have hcomp : (Finset.univ.filter fun i : Fin n ↦ ¬ Even i.1).card +
          (Finset.univ.filter fun i : Fin n ↦ Even i.1).card = n := by
        have hu : (Finset.univ.filter fun i : Fin n ↦ ¬ Even i.1) ∪
            (Finset.univ.filter fun i : Fin n ↦ Even i.1) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Nat.not_even_iff_odd, iff_true]
          exact (Nat.even_or_odd i.1).symm
        have hd : Disjoint (Finset.univ.filter fun i : Fin n ↦ ¬ Even i.1)
            (Finset.univ.filter fun i : Fin n ↦ Even i.1) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      omega
    · exfalso; exact hev Even.zero

/-- The path graph `pathGraph n` has independence number `(n + 1) / 2`. -/
theorem indepNum_pathGraph (n : ℕ) : (pathGraph n).indepNum = (n + 1) / 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (pathGraph n).exists_isNIndepSet_indepNum
    rw [← hs.2]
    have hsub : s.image (fun i : Fin n ↦ i.1 / 2) ⊆ Finset.range ((n + 1) / 2) := by
      intro k hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range]
      have hi := i.2
      omega
    have hinj : Set.InjOn (fun i : Fin n ↦ i.1 / 2) (s : Set (Fin n)) := by
      intro a ha b hb hdiv
      dsimp only at hdiv
      by_contra hne
      have hval_ne : a.1 ≠ b.1 := Fin.val_ne_of_ne hne
      have hadj : (pathGraph n).Adj a b := by
        rw [pathGraph_adj]
        omega
      exact hs.1 ha hb hne hadj
    calc s.card = (s.image (fun i : Fin n ↦ i.1 / 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((n + 1) / 2)).card := Finset.card_le_card hsub
      _ = (n + 1) / 2 := Finset.card_range _
  · let s : Finset (Fin n) := Finset.univ.filter fun i ↦ Even i.1
    have hind : (pathGraph n).IsIndepSet (s : Set (Fin n)) := by
      intro a ha b hb hne hadj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, s] at ha hb
      rw [pathGraph_adj] at hadj
      rcases ha with ⟨ka, hka⟩
      rcases hb with ⟨kb, hkb⟩
      omega
    exact (card_filter_even_fin n).symm.trans_le hind.card_le_indepNum

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` has independence number `n / 2`. -/
theorem indepNum_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).indepNum = n / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hval_add_one : ∀ k : Fin (m + 2),
      (k + 1 : Fin (m + 2)).1 = if k.1 + 1 < m + 2 then k.1 + 1 else 0 := fun k ↦ by
    rw [Fin.val_add, Fin.val_one]
    have hk := k.2
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : k.1 + 1 = m + 2 := by omega
      rw [heq, Nat.mod_self]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cycleGraph (m + 2)).exists_isNIndepSet_indepNum
    rw [← hs.2]
    rcases eq_or_ne s ∅ with rfl | hne_empty
    · simp
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne_empty
      let shift : Fin (m + 2) → ℕ := fun i ↦
        if i₀.1 ≤ i.1 then i.1 - i₀.1 else i.1 + (m + 2) - i₀.1
      have hshift_lt : ∀ i : Fin (m + 2), shift i < m + 2 := fun i ↦ by
        dsimp [shift]; have := i.2; have := i₀.2; split_ifs <;> omega
      have hshift_i₀ : shift i₀ = 0 := by
        dsimp [shift]; rw [ite_eq_left le_rfl, Nat.sub_self]
      have hshift_ne_last : ∀ i ∈ s, shift i ≠ m + 1 := by
        intro i hi hlast
        have hne_i : i ≠ i₀ := fun heq ↦ by subst heq; rw [hshift_i₀] at hlast; omega
        have hadj : (cycleGraph (m + 2)).Adj i₀ i := by
          rw [cycleGraph_adj]
          dsimp [shift] at hlast
          have hi_lt := i.2; have hi₀_lt := i₀.2
          left
          rw [sub_eq_iff_eq_add, add_comm 1]
          ext
          rw [hval_add_one]
          split_ifs at hlast ⊢ <;> omega
        exact hs.1 hi₀ hi hne_i.symm hadj
      have hinj : Set.InjOn (fun i : Fin (m + 2) ↦ shift i / 2) (s : Set (Fin (m + 2))) := by
        intro a ha b hb hdiv
        dsimp only at hdiv
        by_contra hne
        have hval_ne : a.1 ≠ b.1 := Fin.val_ne_of_ne hne
        have ha_lt := hshift_lt a
        have hb_lt := hshift_lt b
        have ha_last := hshift_ne_last a ha
        have hb_last := hshift_ne_last b hb
        have hshift_ne : shift a ≠ shift b := by
          dsimp [shift]
          have ha2 := a.2; have hb2 := b.2; have hi₀2 := i₀.2
          split_ifs <;> omega
        have hdiff1 : shift a + 1 = shift b ∨ shift b + 1 = shift a := by omega
        have hadj : (cycleGraph (m + 2)).Adj a b := by
          rw [cycleGraph_adj]
          dsimp [shift] at hdiff1
          have ha2 := a.2; have hb2 := b.2; have hi₀2 := i₀.2
          rcases hdiff1 with h1 | h2
          · right; rw [sub_eq_iff_eq_add, add_comm 1]; ext; rw [hval_add_one]
            split_ifs at h1 ⊢ <;> omega
          · left; rw [sub_eq_iff_eq_add, add_comm 1]; ext; rw [hval_add_one]
            split_ifs at h2 ⊢ <;> omega
        exact hs.1 ha hb hne hadj
      have hsub : s.image (fun i : Fin (m + 2) ↦ shift i / 2) ⊆ Finset.range ((m + 2) / 2) := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        rw [Finset.mem_range]
        have hlt := hshift_lt i
        have hnl := hshift_ne_last i hi
        omega
      calc s.card = (s.image (fun i : Fin (m + 2) ↦ shift i / 2)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ((m + 2) / 2)).card := Finset.card_le_card hsub
        _ = (m + 2) / 2 := Finset.card_range _
  · let s : Finset (Fin (m + 2)) := Finset.univ.filter fun i ↦ Even i.1 ∧ i.1 + 1 < m + 2
    have hind : (cycleGraph (m + 2)).IsIndepSet (s : Set (Fin (m + 2))) := by
      intro a ha b hb hne hadj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, s] at ha hb
      rw [cycleGraph_adj] at hadj
      have ha2 := a.2; have hb2 := b.2
      rcases ha.1 with ⟨ka, hka⟩
      rcases hb.1 with ⟨kb, hkb⟩
      rcases hadj with h1 | h2
      · rw [sub_eq_iff_eq_add, add_comm 1] at h1
        have h1v := congrArg Fin.val h1
        rw [hval_add_one] at h1v
        split_ifs at h1v <;> omega
      · rw [sub_eq_iff_eq_add, add_comm 1] at h2
        have h2v := congrArg Fin.val h2
        rw [hval_add_one] at h2v
        split_ifs at h2v <;> omega
    have hcard : s.card = (m + 2) / 2 := by
      have hbij : s.image (fun i : Fin (m + 2) ↦ i.1 / 2) = Finset.range ((m + 2) / 2) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, s]
        constructor
        · rintro ⟨i, ⟨_, hi1⟩, rfl⟩; omega
        · intro hk
          refine ⟨⟨2 * k, by omega⟩, ⟨⟨k, by dsimp only; omega⟩, ?_⟩, ?_⟩
          · dsimp only; omega
          · dsimp only; omega
      have hinj : Set.InjOn (fun i : Fin (m + 2) ↦ i.1 / 2) (s : Set (Fin (m + 2))) := by
        intro a ha b hb hdiv
        dsimp only at hdiv
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, s] at ha hb
        rcases ha.1 with ⟨ka, hka⟩
        rcases hb.1 with ⟨kb, hkb⟩
        ext; omega
      rw [← Finset.card_image_of_injOn hinj, hbij, Finset.card_range]
    exact hcard.symm.trans_le hind.card_le_indepNum

/-- For odd `n ≥ 3`, `(cycleGraph n).indepNum = ⌈(n : ℚ) / 2⌉₊ - 1`. -/
theorem indepNum_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).indepNum = ⌈(n : ℚ) / 2⌉₊ - 1 := by
  rw [indepNum_cycleGraph hn, ceil_half_nat_eq]
  rcases hodd with ⟨k, rfl⟩
  omega

/-- For even `n ≥ 4`, `(cycleGraph n).indepNum = ⌈(n : ℚ) / 2⌉₊`. -/
theorem indepNum_cycleGraph_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (cycleGraph n).indepNum = ⌈(n : ℚ) / 2⌉₊ := by
  rw [indepNum_cycleGraph (by omega), ceil_half_nat_eq]
  rcases heven with ⟨k, rfl⟩
  omega

end PathAndCycle

/-! ### 3. Chain-Subset Upper Bounds and Bicyclic Family Independence Numbers -/

section BicyclicIndependence

private lemma card_chain_filter_le {L : ℕ} (S : Finset (Fin L))
    (hadj : ∀ i ∈ S, ∀ j ∈ S, i.1 + 1 = j.1 → False)
    {lo hi : ℕ} (hlo : ∀ i ∈ S, lo ≤ i.1) (hhi : ∀ i ∈ S, i.1 < hi) :
    S.card ≤ (hi - lo + 1) / 2 := by
  have hsub : S.image (fun i : Fin L ↦ (i.1 - lo) / 2) ⊆ Finset.range ((hi - lo + 1) / 2) := by
    intro k hk
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    have h1 := hlo i hiS
    have h2 := hhi i hiS
    omega
  have hinj : Set.InjOn (fun i : Fin L ↦ (i.1 - lo) / 2) (S : Set (Fin L)) := by
    intro a ha b hb hdiv
    dsimp only at hdiv
    by_contra hne
    have hval : a.1 ≠ b.1 := Fin.val_ne_of_ne hne
    have h1a := hlo a ha; have h1b := hlo b hb
    have hdiff : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by omega
    rcases hdiff with h1 | h2
    · exact hadj a ha b hb h1
    · exact hadj b hb a ha h2
  calc S.card = (S.image (fun i : Fin L ↦ (i.1 - lo) / 2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((hi - lo + 1) / 2)).card := Finset.card_le_card hsub
    _ = (hi - lo + 1) / 2 := Finset.card_range _

private def evenChainFinset (L : ℕ) (offset : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i : Fin L ↦ Even (i.1 + offset)

private lemma card_evenChainFinset (L : ℕ) {offset : ℕ} (hoff : offset ≤ 1) :
    (evenChainFinset L offset).card = (L + 1 - offset) / 2 := by
  have hbij : (evenChainFinset L offset).image (fun i : Fin L ↦ i.1 / 2) =
      Finset.range ((L + 1 - offset) / 2) := by
    ext k
    simp only [evenChainFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨r, hr⟩, rfl⟩; have := i.2; omega
    · intro hk
      refine ⟨⟨2 * k + offset, by omega⟩, ⟨k + offset, ?_⟩, ?_⟩
      · dsimp only; omega
      · simp only; omega
  have hinj : Set.InjOn (fun i : Fin L ↦ i.1 / 2)
      (evenChainFinset L offset : Set (Fin L)) := by
    intro a ha b hb hdiv
    dsimp only at hdiv
    simp only [evenChainFinset, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at ha hb
    rcases ha with ⟨ka, hka⟩
    rcases hb with ⟨kb, hkb⟩
    ext; omega
  rw [← Finset.card_image_of_injOn hinj, hbij, Finset.card_range]

private lemma card_inr_chainGraph_le {B E : Type*} [DecidableEq B] [DecidableEq E]
    {src dst : E → B} {len : E → ℕ} (s : Finset (B ⊕ Σ e : E, Fin (len e - 1)))
    (hind : (chainGraph src dst len).IsIndepSet (s : Set (B ⊕ Σ e : E, Fin (len e - 1))))
    (e : E) {lo hi : ℕ}
    (hlo : ∀ i : Fin (len e - 1),
      (Sum.inr ⟨e, i⟩ : B ⊕ Σ e' : E, Fin (len e' - 1)) ∈ s → lo ≤ i.1)
    (hhi : ∀ i : Fin (len e - 1),
      (Sum.inr ⟨e, i⟩ : B ⊕ Σ e' : E, Fin (len e' - 1)) ∈ s → i.1 < hi) :
    (Finset.univ.filter fun i : Fin (len e - 1) ↦
        (Sum.inr ⟨e, i⟩ : B ⊕ Σ e' : E, Fin (len e' - 1)) ∈ s).card ≤
      (hi - lo + 1) / 2 := by
  refine card_chain_filter_le _ (fun i hiS j hjS hij ↦ ?_)
    (fun i hiS ↦ hlo i (Finset.mem_filter.mp hiS).2)
    (fun i hiS ↦ hhi i (Finset.mem_filter.mp hiS).2)
  have hi_mem := (Finset.mem_filter.mp hiS).2
  have hj_mem := (Finset.mem_filter.mp hjS).2
  have hne : (Sum.inr ⟨e, i⟩ : B ⊕ Σ e' : E, Fin (len e' - 1)) ≠ Sum.inr ⟨e, j⟩ := by
    intro heq
    have hval := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).2)
    omega
  exact hind hi_mem hj_mem hne ((chainGraph_adj_inr_inr src dst len _ _).mpr ⟨rfl, Or.inl hij⟩)

private lemma card_inr_sum_fin3 {len : Fin 3 → ℕ}
    (s : Finset (Fin 2 ⊕ Σ e : Fin 3, Fin (len e - 1))) :
    (s.filter fun x ↦ x.isRight).card =
      (Finset.univ.filter fun i : Fin (len 0 - 1) ↦ Sum.inr ⟨0, i⟩ ∈ s).card +
      (Finset.univ.filter fun i : Fin (len 1 - 1) ↦ Sum.inr ⟨1, i⟩ ∈ s).card +
      (Finset.univ.filter fun i : Fin (len 2 - 1) ↦ Sum.inr ⟨2, i⟩ ∈ s).card := by
  classical
  let emb (e : Fin 3) : Fin (len e - 1) ↪ (Fin 2 ⊕ Σ e' : Fin 3, Fin (len e' - 1)) :=
    ⟨fun i ↦ Sum.inr ⟨e, i⟩, fun i j h ↦ by
      have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
      exact Fin.ext this⟩
  have hmap : ∀ e : Fin 3,
      (Finset.univ.filter fun i : Fin (len e - 1) ↦ Sum.inr ⟨e, i⟩ ∈ s).map (emb e) =
        s.filter fun x ↦ ∃ i, x = Sum.inr ⟨e, i⟩ := by
    intro e
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
    · rintro ⟨hx, i, rfl⟩; exact ⟨i, hx, rfl⟩
  have hpart : (s.filter fun x ↦ x.isRight) =
      ((s.filter fun x ↦ ∃ i, x = Sum.inr ⟨0, i⟩) ∪
       (s.filter fun x ↦ ∃ i, x = Sum.inr ⟨1, i⟩)) ∪
       (s.filter fun x ↦ ∃ i, x = Sum.inr ⟨2, i⟩) := by
    ext (b | ⟨e, i⟩)
    · simp
    · simp only [Finset.mem_filter, Sum.isRight_inr, and_true, Finset.mem_union,
        Sum.inr.injEq]
      constructor
      · intro hx; fin_cases e
        · exact Or.inl (Or.inl ⟨hx, i, rfl⟩)
        · exact Or.inl (Or.inr ⟨hx, i, rfl⟩)
        · exact Or.inr ⟨hx, i, rfl⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd01 : Disjoint (s.filter fun x ↦ ∃ i, x = Sum.inr ⟨0, i⟩)
      (s.filter fun x ↦ ∃ i, x = Sum.inr ⟨1, i⟩) :=
    Finset.disjoint_filter.mpr fun x _ ⟨_, h0⟩ ⟨_, h1⟩ ↦ by rw [h0] at h1; cases h1
  have hd012 : Disjoint ((s.filter fun x ↦ ∃ i, x = Sum.inr ⟨0, i⟩) ∪
      (s.filter fun x ↦ ∃ i, x = Sum.inr ⟨1, i⟩))
      (s.filter fun x ↦ ∃ i, x = Sum.inr ⟨2, i⟩) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter] at hx1 hx2
      rcases hx1 with ⟨_, _, h0⟩ | ⟨_, _, h1⟩ <;> obtain ⟨_, _, h2⟩ := hx2
      · rw [h0] at h2; cases h2
      · rw [h1] at h2; cases h2
  rw [hpart, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
    ← hmap 0, ← hmap 1, ← hmap 2, Finset.card_map, Finset.card_map, Finset.card_map]

private lemma card_inr_sum_fin2 {len : Fin 2 → ℕ}
    (s : Finset (Fin 1 ⊕ Σ e : Fin 2, Fin (len e - 1))) :
    (s.filter fun x ↦ x.isRight).card =
      (Finset.univ.filter fun i : Fin (len 0 - 1) ↦ Sum.inr ⟨0, i⟩ ∈ s).card +
      (Finset.univ.filter fun i : Fin (len 1 - 1) ↦ Sum.inr ⟨1, i⟩ ∈ s).card := by
  classical
  let emb (e : Fin 2) : Fin (len e - 1) ↪ (Fin 1 ⊕ Σ e' : Fin 2, Fin (len e' - 1)) :=
    ⟨fun i ↦ Sum.inr ⟨e, i⟩, fun i j h ↦ by
      have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
      exact Fin.ext this⟩
  have hmap : ∀ e : Fin 2,
      (Finset.univ.filter fun i : Fin (len e - 1) ↦ Sum.inr ⟨e, i⟩ ∈ s).map (emb e) =
        s.filter fun x ↦ ∃ i, x = Sum.inr ⟨e, i⟩ := by
    intro e
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
    · rintro ⟨hx, i, rfl⟩; exact ⟨i, hx, rfl⟩
  have hpart : (s.filter fun x ↦ x.isRight) =
      (s.filter fun x ↦ ∃ i, x = Sum.inr ⟨0, i⟩) ∪
      (s.filter fun x ↦ ∃ i, x = Sum.inr ⟨1, i⟩) := by
    ext (b | ⟨e, i⟩)
    · simp
    · simp only [Finset.mem_filter, Sum.isRight_inr, and_true, Finset.mem_union,
        Sum.inr.injEq]
      constructor
      · intro hx; fin_cases e
        · exact Or.inl ⟨hx, i, rfl⟩
        · exact Or.inr ⟨hx, i, rfl⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hd01 : Disjoint (s.filter fun x ↦ ∃ i, x = Sum.inr ⟨0, i⟩)
      (s.filter fun x ↦ ∃ i, x = Sum.inr ⟨1, i⟩) :=
    Finset.disjoint_filter.mpr fun x _ ⟨_, h0⟩ ⟨_, h1⟩ ↦ by rw [h0] at h1; cases h1
  rw [hpart, Finset.card_union_of_disjoint hd01, ← hmap 0, ← hmap 1,
    Finset.card_map, Finset.card_map]

private lemma card_split_fin1 {α : Type*} [DecidableEq α] (s : Finset (Fin 1 ⊕ α)) :
    s.card = (if Sum.inl 0 ∈ s then 1 else 0) + (s.filter fun x ↦ x.isRight).card := by
  have hpart : (s.filter fun x ↦ x.isLeft) ∪ (s.filter fun x ↦ x.isRight) = s := by
    ext (b | y) <;> simp
  have hdisj : Disjoint (s.filter fun x ↦ x.isLeft) (s.filter fun x ↦ x.isRight) :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by cases x <;> simp at h1 h2
  have hbij : (s.filter fun x ↦ x.isLeft) =
      (Finset.univ.filter fun b : Fin 1 ↦ Sum.inl b ∈ s).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (b | y)
    · fin_cases b; simp
    · simp
  have hleft : (s.filter fun x ↦ x.isLeft).card = if Sum.inl 0 ∈ s then 1 else 0 := by
    rw [hbij, Finset.card_map, Finset.card_filter, Fin.sum_univ_one]
  conv_lhs => rw [← hpart]
  rw [Finset.card_union_of_disjoint hdisj, hleft]

private lemma card_split_fin2 {α : Type*} [DecidableEq α] (s : Finset (Fin 2 ⊕ α)) :
    s.card = (if Sum.inl 0 ∈ s then 1 else 0) + (if Sum.inl 1 ∈ s then 1 else 0) +
      (s.filter fun x ↦ x.isRight).card := by
  have hpart : (s.filter fun x ↦ x.isLeft) ∪ (s.filter fun x ↦ x.isRight) = s := by
    ext (b | y) <;> simp
  have hdisj : Disjoint (s.filter fun x ↦ x.isLeft) (s.filter fun x ↦ x.isRight) :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by cases x <;> simp at h1 h2
  have hbij : (s.filter fun x ↦ x.isLeft) =
      (Finset.univ.filter fun b : Fin 2 ↦ Sum.inl b ∈ s).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (b | y) <;> simp
  have hleft : (s.filter fun x ↦ x.isLeft).card =
      (if Sum.inl 0 ∈ s then 1 else 0) + (if Sum.inl 1 ∈ s then 1 else 0) := by
    rw [hbij, Finset.card_map, Finset.card_filter, Fin.sum_univ_two]
  conv_lhs => rw [← hpart]
  rw [Finset.card_union_of_disjoint hdisj, hleft]

/-- Exact independence number of `coalescedCycles m q` ($C(m, q)$, `3 ≤ m`, `3 ≤ q`,
order `n = m + q - 1`). -/
theorem indepNum_coalescedCycles {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    (coalescedCycles m q).indepNum =
      if Odd m ∧ Odd q then ⌈((m + q - 1 : ℕ) : ℚ) / 2⌉₊ - 1
      else ⌈((m + q - 1 : ℕ) : ℚ) / 2⌉₊ := by
  classical
  have h_eq : (coalescedCycles m q).indepNum = m / 2 + q / 2 := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := (coalescedCycles m q).exists_isNIndepSet_indepNum
      rw [← hs.2, card_split_fin1, card_inr_sum_fin2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h_all : ∀ k, 1 ≤ k → (k - 1 - 0 + 1) / 2 = k / 2 := fun k hk ↦ by
        have h : k - 1 - 0 + 1 = k := by omega
        rw [h]
      have h_12 : ∀ k, 3 ≤ k → (k - 2 - 1 + 1) / 2 = (k - 2) / 2 := fun k hk ↦ by
        have h : k - 2 - 1 + 1 = k - 2 := by omega
        rw [h]
      by_cases h0 : Sum.inl 0 ∈ s
      · rw [ite_eq_left h0]
        have hc0 := card_inr_chainGraph_le (lo := 1) (hi := ![m, q] 0 - 2) s hs.1 0
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (by simp)
              ((coalescedCycles_adj_inl_inr m q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, q] 0 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h0 hi (by simp)
              ((coalescedCycles_adj_inl_inr m q 0 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        have hc1 := card_inr_chainGraph_le (lo := 1) (hi := ![m, q] 1 - 2) s hs.1 1
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (by simp)
              ((coalescedCycles_adj_inl_inr m q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, q] 1 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h0 hi (by simp)
              ((coalescedCycles_adj_inl_inr m q 0 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
        rw [h_12 m (by omega)] at hc0; rw [h_12 q (by omega)] at hc1
        omega
      · rw [ite_eq_right h0]
        have hc0 := card_inr_chainGraph_le s hs.1 0 (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ i.2)
        have hc1 := card_inr_chainGraph_le s hs.1 1 (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ i.2)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
        rw [h_all m (by omega)] at hc0; rw [h_all q (by omega)] at hc1
        omega
    · let emb (e : Fin 2) : Fin (![m, q] e - 1) ↪
          (Fin 1 ⊕ Σ e' : Fin 2, Fin (![m, q] e' - 1)) :=
        ⟨fun i ↦ Sum.inr ⟨e, i⟩, fun i j h ↦
          Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))⟩
      have hemb : ∀ e i, emb e i = Sum.inr ⟨e, i⟩ := fun _ _ ↦ rfl
      let S : Finset (Fin 1 ⊕ Σ e' : Fin 2, Fin (![m, q] e' - 1)) :=
        (evenChainFinset (![m, q] 0 - 1) 0).map (emb 0) ∪
        (evenChainFinset (![m, q] 1 - 1) 0).map (emb 1)
      have hdisj : Disjoint ((evenChainFinset (![m, q] 0 - 1) 0).map (emb 0))
          ((evenChainFinset (![m, q] 1 - 1) 0).map (emb 1)) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
          cases h
      have hind : (coalescedCycles m q).IsIndepSet (S : Set _) := by
        intro x hx y hy hne hadj
        simp only [S, Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
          evenChainFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rcases hx with ⟨i, ⟨ki, hki⟩, rfl⟩ | ⟨i, ⟨ki, hki⟩, rfl⟩ <;>
          rcases hy with ⟨j, ⟨kj, hkj⟩, rfl⟩ | ⟨j, ⟨kj, hkj⟩, rfl⟩ <;>
          rw [hemb, hemb] at hne <;>
          rw [hemb, hemb, coalescedCycles_adj_inr_inr] at hadj <;>
          dsimp only at hadj
        all_goals first
          | exact absurd hadj.1 (by decide)
          | exact hne (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by omega)))))
      calc m / 2 + q / 2 = S.card := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
              card_evenChainFinset _ (by decide), card_evenChainFinset _ (by decide)]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega
        _ ≤ (coalescedCycles m q).indepNum := hind.card_le_indepNum
  rw [h_eq, ceil_half_nat_eq]
  split_ifs with hodd
  · rcases hodd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩; omega
  · by_cases hm_odd : Odd m
    · rcases hm_odd with ⟨a, rfl⟩
      have hq_even : Even q := Nat.not_odd_iff_even.mp fun hqo ↦ hodd ⟨⟨a, rfl⟩, hqo⟩
      rcases hq_even with ⟨b, rfl⟩; omega
    · have hm_even : Even m := Nat.not_odd_iff_even.mp hm_odd
      rcases hm_even with ⟨a, rfl⟩; omega

/-- Exact independence number of `dumbbellBicyclic m p q` ($B(m, p, q)$, `3 ≤ m`, `1 ≤ p`,
`3 ≤ q`, order `n = m + p + q - 1`). -/
theorem indepNum_dumbbellBicyclic {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic m p q).indepNum =
      if (Odd m ∧ Odd p) ∨ (Odd m ∧ Odd q) ∨ (Odd p ∧ Odd q) then
        ⌈((m + p + q - 1 : ℕ) : ℚ) / 2⌉₊ - 1
      else ⌈((m + p + q - 1 : ℕ) : ℚ) / 2⌉₊ := by
  classical
  have h_eq : (dumbbellBicyclic m p q).indepNum = m / 2 + p / 2 + q / 2 := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := (dumbbellBicyclic m p q).exists_isNIndepSet_indepNum
      rw [← hs.2, card_split_fin2, card_inr_sum_fin3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hc0_all := card_inr_chainGraph_le s hs.1 0 (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ i.2)
      have hc1_all := card_inr_chainGraph_le s hs.1 1 (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ i.2)
      have hc2_all := card_inr_chainGraph_le s hs.1 2 (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ i.2)
      have h_all : ∀ k, 1 ≤ k → (k - 1 - 0 + 1) / 2 = k / 2 := fun k hk ↦ by
        have h : k - 1 - 0 + 1 = k := by omega
        rw [h]
      have h_12 : ∀ k, 2 ≤ k → (k - (2 + 1) + 1) / 2 = (k - 2) / 2 := fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | h3
        · decide
        · have h : k - (2 + 1) + 1 = k - 2 := by omega
          rw [h]
      have h_11 : ∀ k, 1 ≤ k → (k - (1 + 1) + 1) / 2 = (k - 1) / 2 := fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | h2
        · decide
        · have h : k - (1 + 1) + 1 = k - 1 := by omega
          rw [h]
      have h_02 : ∀ k, 2 ≤ k → (k - (2 + 0) + 1) / 2 = (k - 1) / 2 := fun k hk ↦ by
        have h : k - (2 + 0) + 1 = k - 1 := by omega
        rw [h]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        at hc0_all hc1_all hc2_all
      rw [h_all m (by omega)] at hc0_all
      rw [h_all p hp] at hc1_all
      rw [h_all q (by omega)] at hc2_all
      by_cases h0 : Sum.inl 0 ∈ s <;> by_cases h1 : Sum.inl 1 ∈ s
      · rw [ite_eq_left h0, ite_eq_left h1]
        have hp2 : 2 ≤ p := by
          by_contra hlt; have hp1 : p = 1 := by omega
          exact hs.1 h0 h1 (fun h ↦ by simp at h) ((dumbbellBicyclic_adj_inl_inl m p q 0 1).mpr
            ⟨by decide, 1, by simp [hp1], rfl⟩)
        have hc0 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 0 - 2) s hs.1 0
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 0 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h0 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        have hc1 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 1 - 2) s hs.1 1
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 1 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h1 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        have hc2 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 2 - 2) s hs.1 2
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h1 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 2 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h1 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Nat.sub_sub] at hc0 hc1 hc2
        rw [h_12 m (by omega)] at hc0; rw [h_12 p hp2] at hc1; rw [h_12 q (by omega)] at hc2
        omega
      · rw [ite_eq_left h0, ite_eq_right h1]
        have hc0 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 0 - 2) s hs.1 0
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 0 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h0 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        have hc1 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 1 - 1) s hs.1 1
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i _ ↦ i.2)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_sub] at hc0 hc1
        rw [h_12 m (by omega)] at hc0; rw [h_11 p hp] at hc1
        omega
      · rw [ite_eq_right h0, ite_eq_left h1]
        have hc1 := card_inr_chainGraph_le (lo := 0) (hi := ![m, p, q] 1 - 2) s hs.1 1
          (fun _ _ ↦ Nat.zero_le _)
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 1 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h1 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        have hc2 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 2 - 2) s hs.1 2
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h1 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 2 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h1 hi (fun h ↦ by simp at h)
              ((dumbbellBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        simp only [Matrix.cons_val_one, Matrix.cons_val, Nat.sub_sub] at hc1 hc2
        by_cases hp2 : 2 ≤ p
        · rw [h_02 p hp2] at hc1; rw [h_12 q (by omega)] at hc2; omega
        · have hp1 : p = 1 := by omega
          subst hp1; rw [h_12 q (by omega)] at hc2; omega
      · rw [ite_eq_right h0, ite_eq_right h1]
        omega
    · let emb (e : Fin 3) : Fin (![m, p, q] e - 1) ↪
          (Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) :=
        ⟨fun i ↦ Sum.inr ⟨e, i⟩, fun i j h ↦
          Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))⟩
      have hemb : ∀ e i, emb e i = Sum.inr ⟨e, i⟩ := fun _ _ ↦ rfl
      let S : Finset (Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) :=
        ((evenChainFinset (![m, p, q] 0 - 1) 0).map (emb 0) ∪
         (evenChainFinset (![m, p, q] 1 - 1) 0).map (emb 1)) ∪
         (evenChainFinset (![m, p, q] 2 - 1) 0).map (emb 2)
      have hd01 : Disjoint ((evenChainFinset (![m, p, q] 0 - 1) 0).map (emb 0))
          ((evenChainFinset (![m, p, q] 1 - 1) 0).map (emb 1)) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases h
      have hd012 : Disjoint ((evenChainFinset (![m, p, q] 0 - 1) 0).map (emb 0) ∪
          (evenChainFinset (![m, p, q] 1 - 1) 0).map (emb 1))
          ((evenChainFinset (![m, p, q] 2 - 1) 0).map (emb 2)) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h2
          rcases Finset.mem_union.mp h1 with h1a | h1b
          · obtain ⟨_, _, h⟩ := Finset.mem_map.mp h1a; cases h
          · obtain ⟨_, _, h⟩ := Finset.mem_map.mp h1b; cases h
      have hind : (dumbbellBicyclic m p q).IsIndepSet (S : Set _) := by
        intro x hx y hy hne hadj
        simp only [S, Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
          evenChainFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rcases hx with (⟨i, ⟨ki, hki⟩, rfl⟩ | ⟨i, ⟨ki, hki⟩, rfl⟩) | ⟨i, ⟨ki, hki⟩, rfl⟩ <;>
          rcases hy with (⟨j, ⟨kj, hkj⟩, rfl⟩ | ⟨j, ⟨kj, hkj⟩, rfl⟩) | ⟨j, ⟨kj, hkj⟩, rfl⟩ <;>
          rw [hemb, hemb] at hne <;>
          rw [hemb, hemb, dumbbellBicyclic_adj_inr_inr] at hadj <;>
          dsimp only at hadj
        all_goals first
          | exact absurd hadj.1 (by decide)
          | exact hne (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by omega)))))
      calc m / 2 + p / 2 + q / 2 = S.card := by
            rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
              Finset.card_map, Finset.card_map, Finset.card_map,
              card_evenChainFinset _ (by decide), card_evenChainFinset _ (by decide),
              card_evenChainFinset _ (by decide)]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        _ ≤ (dumbbellBicyclic m p q).indepNum := hind.card_le_indepNum
  rw [h_eq, ceil_half_nat_eq]
  split_ifs with htwo
  · rcases htwo with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩ | ⟨⟨b, rfl⟩, ⟨c, rfl⟩⟩ <;> omega
  · rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases Nat.even_or_odd p with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases Nat.even_or_odd q with ⟨c, rfl⟩ | ⟨c, rfl⟩
    all_goals first
      | exfalso; exact htwo (Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩)
      | exfalso; exact htwo (Or.inr (Or.inl ⟨⟨a, rfl⟩, ⟨c, rfl⟩⟩))
      | exfalso; exact htwo (Or.inr (Or.inr ⟨⟨b, rfl⟩, ⟨c, rfl⟩⟩))
      | omega

/-- Exact independence number of `thetaBicyclic m p q` ($P(m, p, q)$, `IsValidThetaParams m p q`,
order `n = m + p + q - 1`). -/
theorem indepNum_thetaBicyclic {m p q : ℕ} (h : IsValidThetaParams m p q) :
    (thetaBicyclic m p q).indepNum =
      if (Odd m ∧ Odd p ∧ Even q) ∨ (Odd m ∧ Even p ∧ Odd q) ∨ (Even m ∧ Odd p ∧ Odd q) then
        ⌈((m + p + q - 1 : ℕ) : ℚ) / 2⌉₊ - 1
      else ⌈((m + p + q - 1 : ℕ) : ℚ) / 2⌉₊ := by
  classical
  obtain ⟨hm, hp, hq, huniq⟩ := isValidThetaParams_iff.mp h
  have h_eq : (thetaBicyclic m p q).indepNum =
      max (m / 2 + p / 2 + q / 2) (1 + (m - 1) / 2 + (p - 1) / 2 + (q - 1) / 2) := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := (thetaBicyclic m p q).exists_isNIndepSet_indepNum
      rw [← hs.2, card_split_fin2, card_inr_sum_fin3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hc0_all := card_inr_chainGraph_le s hs.1 0 (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ i.2)
      have hc1_all := card_inr_chainGraph_le s hs.1 1 (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ i.2)
      have hc2_all := card_inr_chainGraph_le s hs.1 2 (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ i.2)
      have h_all : ∀ k, 1 ≤ k → (k - 1 - 0 + 1) / 2 = k / 2 := fun k hk ↦ by
        have h : k - 1 - 0 + 1 = k := by omega
        rw [h]
      have h_12 : ∀ k, 2 ≤ k → (k - (2 + 1) + 1) / 2 = (k - 2) / 2 := fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | h3
        · decide
        · have h : k - (2 + 1) + 1 = k - 2 := by omega
          rw [h]
      have h_11 : ∀ k, 1 ≤ k → (k - (1 + 1) + 1) / 2 = (k - 1) / 2 := fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | h2
        · decide
        · have h : k - (1 + 1) + 1 = k - 1 := by omega
          rw [h]
      have h_02 : ∀ k, 2 ≤ k → (k - (2 + 0) + 1) / 2 = (k - 1) / 2 := fun k hk ↦ by
        have h : k - (2 + 0) + 1 = k - 1 := by omega
        rw [h]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        at hc0_all hc1_all hc2_all
      rw [h_all m hm] at hc0_all
      rw [h_all p hp] at hc1_all
      rw [h_all q hq] at hc2_all
      by_cases h0 : Sum.inl 0 ∈ s <;> by_cases h1 : Sum.inl 1 ∈ s
      · rw [ite_eq_left h0, ite_eq_left h1]
        have hm2 : 2 ≤ m := by
          by_contra hlt; have hm1 : m = 1 := by omega
          exact hs.1 h0 h1 (by simp) ((thetaBicyclic_adj_inl_inl m p q 0 1).mpr
            ⟨by simp, 0, by simp [hm1], rfl⟩)
        have hp2 : 2 ≤ p := by
          by_contra hlt; have hp1 : p = 1 := by omega
          exact hs.1 h0 h1 (by simp) ((thetaBicyclic_adj_inl_inl m p q 0 1).mpr
            ⟨by simp, 1, by simp [hp1], rfl⟩)
        have hq2 : 2 ≤ q := by
          by_contra hlt; have hq1 : q = 1 := by omega
          exact hs.1 h0 h1 (by simp) ((thetaBicyclic_adj_inl_inl m p q 0 1).mpr
            ⟨by simp, 2, by simp [hq1], rfl⟩)
        have hc0 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 0 - 2) s hs.1 0
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 0 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h1 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        have hc1 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 1 - 2) s hs.1 1
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 1 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h1 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        have hc2 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 2 - 2) s hs.1 2
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 2 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h1 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Nat.sub_sub] at hc0 hc1 hc2
        rw [h_12 m hm2] at hc0; rw [h_12 p hp2] at hc1; rw [h_12 q hq2] at hc2
        refine le_max_of_le_left ?_
        omega
      · rw [ite_eq_left h0, ite_eq_right h1]
        have hc0 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 0 - 1) s hs.1 0
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i _ ↦ i.2)
        have hc1 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 1 - 1) s hs.1 1
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i _ ↦ i.2)
        have hc2 := card_inr_chainGraph_le (lo := 1) (hi := ![m, p, q] 2 - 1) s hs.1 2
          (fun i hi ↦ by
            by_contra hlt; have hi0 : i.1 = 0 := by omega
            exact hs.1 h0 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 0 _).mpr (Or.inl ⟨rfl, hi0⟩)))
          (fun i _ ↦ i.2)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Nat.sub_sub] at hc0 hc1 hc2
        rw [h_11 m hm] at hc0; rw [h_11 p hp] at hc1; rw [h_11 q hq] at hc2
        refine le_max_of_le_right ?_
        omega
      · rw [ite_eq_right h0, ite_eq_left h1]
        have hc0 := card_inr_chainGraph_le (lo := 0) (hi := ![m, p, q] 0 - 2) s hs.1 0
          (fun _ _ ↦ Nat.zero_le _)
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 0 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h1 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        have hc1 := card_inr_chainGraph_le (lo := 0) (hi := ![m, p, q] 1 - 2) s hs.1 1
          (fun _ _ ↦ Nat.zero_le _)
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 1 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h1 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        have hc2 := card_inr_chainGraph_le (lo := 0) (hi := ![m, p, q] 2 - 2) s hs.1 2
          (fun _ _ ↦ Nat.zero_le _)
          (fun i hi ↦ by
            by_contra hge
            have hi_end : i.1 + 1 = ![m, p, q] 2 - 1 := by have := i.2; simp at *; omega
            exact hs.1 h1 hi (by simp)
              ((thetaBicyclic_adj_inl_inr m p q 1 _).mpr (Or.inr ⟨rfl, hi_end⟩)))
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Nat.sub_sub] at hc0 hc1 hc2
        refine le_max_of_le_right ?_
        by_cases hm2 : 2 ≤ m
        · by_cases hp2 : 2 ≤ p
          · by_cases hq2 : 2 ≤ q
            · rw [h_02 m hm2] at hc0; rw [h_02 p hp2] at hc1; rw [h_02 q hq2] at hc2; omega
            · have hq1 : q = 1 := by omega
              subst hq1; rw [h_02 m hm2] at hc0; rw [h_02 p hp2] at hc1; omega
          · have hp1 : p = 1 := by omega
            subst hp1; rw [h_02 m hm2] at hc0; rw [h_02 q (by omega)] at hc2; omega
        · have hm1 : m = 1 := by omega
          subst hm1; rw [h_02 p (by omega)] at hc1; rw [h_02 q (by omega)] at hc2; omega
      · rw [ite_eq_right h0, ite_eq_right h1]
        refine le_max_of_le_left ?_
        omega
    · refine max_le ?_ ?_
      · let emb (e : Fin 3) : Fin (![m, p, q] e - 1) ↪
            (Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) :=
          ⟨fun i ↦ Sum.inr ⟨e, i⟩, fun i j h ↦
            Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))⟩
        have hemb : ∀ e i, emb e i = Sum.inr ⟨e, i⟩ := fun _ _ ↦ rfl
        let S : Finset (Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) :=
          ((evenChainFinset (![m, p, q] 0 - 1) 0).map (emb 0) ∪
           (evenChainFinset (![m, p, q] 1 - 1) 0).map (emb 1)) ∪
           (evenChainFinset (![m, p, q] 2 - 1) 0).map (emb 2)
        have hd01 : Disjoint ((evenChainFinset (![m, p, q] 0 - 1) 0).map (emb 0))
            ((evenChainFinset (![m, p, q] 1 - 1) 0).map (emb 1)) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases h
        have hd012 : Disjoint ((evenChainFinset (![m, p, q] 0 - 1) 0).map (emb 0) ∪
            (evenChainFinset (![m, p, q] 1 - 1) 0).map (emb 1))
            ((evenChainFinset (![m, p, q] 2 - 1) 0).map (emb 2)) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h2
            rcases Finset.mem_union.mp h1 with h1a | h1b
            · obtain ⟨_, _, h⟩ := Finset.mem_map.mp h1a; cases h
            · obtain ⟨_, _, h⟩ := Finset.mem_map.mp h1b; cases h
        have hind : (thetaBicyclic m p q).IsIndepSet (S : Set _) := by
          intro x hx y hy hne hadj
          simp only [S, Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
            evenChainFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          rcases hx with (⟨i, ⟨ki, hki⟩, rfl⟩ | ⟨i, ⟨ki, hki⟩, rfl⟩) | ⟨i, ⟨ki, hki⟩, rfl⟩ <;>
            rcases hy with (⟨j, ⟨kj, hkj⟩, rfl⟩ | ⟨j, ⟨kj, hkj⟩, rfl⟩) | ⟨j, ⟨kj, hkj⟩, rfl⟩ <;>
            rw [hemb, hemb] at hne <;>
            rw [hemb, hemb, thetaBicyclic_adj_inr_inr] at hadj <;>
            dsimp only at hadj
          all_goals first
            | exact absurd hadj.1 (by decide)
            | exact hne (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by omega)))))
        calc m / 2 + p / 2 + q / 2 = S.card := by
              rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
                Finset.card_map, Finset.card_map, Finset.card_map,
                card_evenChainFinset _ (by decide), card_evenChainFinset _ (by decide),
                card_evenChainFinset _ (by decide)]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          _ ≤ (thetaBicyclic m p q).indepNum := hind.card_le_indepNum
      · let emb (e : Fin 3) : Fin (![m, p, q] e - 1) ↪
            (Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) :=
          ⟨fun i ↦ Sum.inr ⟨e, i⟩, fun i j h ↦
            Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))⟩
        have hemb : ∀ e i, emb e i = Sum.inr ⟨e, i⟩ := fun _ _ ↦ rfl
        let S_inr : Finset (Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) :=
          ((evenChainFinset (![m, p, q] 0 - 1) 1).map (emb 0) ∪
           (evenChainFinset (![m, p, q] 1 - 1) 1).map (emb 1)) ∪
           (evenChainFinset (![m, p, q] 2 - 1) 1).map (emb 2)
        let S : Finset (Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) := insert (Sum.inl 0) S_inr
        have hd01 : Disjoint ((evenChainFinset (![m, p, q] 0 - 1) 1).map (emb 0))
            ((evenChainFinset (![m, p, q] 1 - 1) 1).map (emb 1)) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases h
        have hd012 : Disjoint ((evenChainFinset (![m, p, q] 0 - 1) 1).map (emb 0) ∪
            (evenChainFinset (![m, p, q] 1 - 1) 1).map (emb 1))
            ((evenChainFinset (![m, p, q] 2 - 1) 1).map (emb 2)) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h2
            rcases Finset.mem_union.mp h1 with h1a | h1b
            · obtain ⟨_, _, h⟩ := Finset.mem_map.mp h1a; cases h
            · obtain ⟨_, _, h⟩ := Finset.mem_map.mp h1b; cases h
        have hnot_mem : Sum.inl 0 ∉ S_inr := by
          simp only [S_inr, Finset.mem_union, Finset.mem_map, emb,
            reduceCtorEq, and_false, exists_false, or_self, not_false_eq_true]
        have hind : (thetaBicyclic m p q).IsIndepSet (S : Set _) := by
          intro x hx y hy hne hadj
          simp only [S, S_inr, Finset.coe_insert, Finset.coe_union, Finset.coe_map,
            Set.mem_insert_iff, Set.mem_union, Set.mem_image, evenChainFinset, Finset.mem_coe,
            Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          rcases hx with rfl | (⟨i, ⟨ki, hki⟩, rfl⟩ | ⟨i, ⟨ki, hki⟩, rfl⟩) | ⟨i, ⟨ki, hki⟩, rfl⟩ <;>
            rcases hy with rfl | (⟨j, ⟨kj, hkj⟩, rfl⟩ | ⟨j, ⟨kj, hkj⟩, rfl⟩) |
              ⟨j, ⟨kj, hkj⟩, rfl⟩ <;>
            try simp only [hemb] at hne hadj
          all_goals first
            | exact hne rfl
            | (rw [thetaBicyclic_adj_inl_inr] at hadj; simp at hadj; omega)
            | (rw [thetaBicyclic_adj_inr_inl] at hadj; simp at hadj; omega)
            | (rw [thetaBicyclic_adj_inr_inr] at hadj; dsimp only at hadj;
               exact absurd hadj.1 (by decide))
            | (rw [thetaBicyclic_adj_inr_inr] at hadj; dsimp only at hadj;
               exact hne (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by omega))))))
        calc 1 + (m - 1) / 2 + (p - 1) / 2 + (q - 1) / 2 = S.card := by
              rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_union_of_disjoint hd012,
                Finset.card_union_of_disjoint hd01, Finset.card_map, Finset.card_map,
                Finset.card_map, card_evenChainFinset _ (by decide),
                card_evenChainFinset _ (by decide), card_evenChainFinset _ (by decide)]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          _ ≤ (thetaBicyclic m p q).indepNum := hind.card_le_indepNum
  rw [h_eq, ceil_half_nat_eq]
  split_ifs with htwo
  · rcases htwo with ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ |
      ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ | ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ <;> omega
  · rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases Nat.even_or_odd p with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases Nat.even_or_odd q with ⟨c, rfl⟩ | ⟨c, rfl⟩
    all_goals first
      | exfalso; exact htwo (Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩)
      | exfalso; exact htwo (Or.inr (Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩))
      | exfalso; exact htwo (Or.inr (Or.inr ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩))
      | omega

end BicyclicIndependence

end Papers.arxiv_2304_06290
