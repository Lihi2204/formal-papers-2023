module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, "A note on universal graphs for spanning trees", arXiv:2311.01488,
   https://arxiv.org/abs/2311.01488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2311_01488.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Star-Forest Containment and Sequential Red-Edge Coloring

This module formalizes the combinatorial core of Section 2 of Győri, Li, Salia, and Tompkins,
*A note on universal graphs for spanning trees* (`arXiv:2311.01488`):

1. **Forest containment**: any graph containing all `n`-vertex trees as subgraphs contains every
   finite forest on at most `n` vertices (`IsTreeUniversal.isContained_of_isAcyclic`).
2. **Star forests $F_i$**: for $1 \le i \le \lfloor n / 2 \rfloor$, the canonical star forest
   `SimpleGraph.starForest i (n / i - 1)` consists of `i` vertex-disjoint stars of
   $\lfloor n / i \rfloor$ vertices each and embeds into any `n`-tree-universal graph
   (`IsTreeUniversal.starForest_isContained`).
3. **Sequential red-edge coloring**: inductively selecting a star disjoint from previously chosen
   centers $\{v_1, \dots, v_{i-1}\}$ and coloring its $\lfloor n / i \rfloor - 1$ edges red yields
   at least $\sum_{k=1}^{\lfloor n / 2 \rfloor} (\lfloor n / k \rfloor - 1)$ distinct edges
   (`exists_redEdges_of_isTreeUniversal`, `sum_div_sub_one_le_treeUniversalEdgeMin`).

## Main declarations

- `Papers.arxiv_2311_01488.IsTreeUniversal.isContained_of_isAcyclic`
- `Papers.arxiv_2311_01488.isAcyclic_starForest`
- `Papers.arxiv_2311_01488.IsTreeUniversal.starForest_isContained`
- `Papers.arxiv_2311_01488.exists_redEdges_of_isTreeUniversal`
- `Papers.arxiv_2311_01488.sum_div_sub_one_le_ncard_edgeSet`
- `Papers.arxiv_2311_01488.sum_div_sub_one_le_enatCard_edgeSet`
- `Papers.arxiv_2311_01488.sum_div_sub_one_le_treeUniversalEdgeMin`

## Source correspondence

- `main.tex` (Section 2, lines 135–154): forest containment
  observation, star forests $F_i$, sequential greedy coloring procedure, and the combinatorial
  red-edge count (`arXiv:2311.01488`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2311_01488

open SimpleGraph

private lemma mem_range_of_map_adj {W U : Type*} {F : SimpleGraph W} {ι : W ↪ U}
    {x y : U} (h : (F.map ι).Adj x y) : x ∈ Set.range ι ∧ y ∈ Set.range ι := by
  rcases h with ⟨_, a, b, _, rfl, rfl⟩
  exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

private lemma mem_range_of_mem_support_of_pos_length {W U : Type*} {F : SimpleGraph W} {ι : W ↪ U}
    {u v : U} : ∀ {w : (F.map ι).Walk u v}, 0 < w.length → ∀ x ∈ w.support, x ∈ Set.range ι
  | .nil, hpos, _, _ => by simp at hpos
  | .cons hadj .nil, _, x, hx => by
    have ⟨hu, hy⟩ := mem_range_of_map_adj hadj
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  | .cons hadj (.cons hadj' w'), _, x, hx => by
    have ⟨hu, _⟩ := mem_range_of_map_adj hadj
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu
    · exact mem_range_of_mem_support_of_pos_length (w := Walk.cons hadj' w') (Nat.succ_pos _) x hx'

private noncomputable def isoInduceRangeMap {W U : Type*} (F : SimpleGraph W) (ι : W ↪ U) :
    F ≃g (F.map ι).induce (Set.range ι) where
  toEquiv := Equiv.ofInjective ι ι.injective
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨_, u, v, huv, hu, hv⟩
      rw [← ι.injective hu, ← ι.injective hv]
      exact huv
    · intro hab
      exact ⟨ι.injective.ne (F.ne_of_adj hab), a, b, hab, rfl, rfl⟩

private lemma isAcyclic_map_of_embedding {W U : Type*} {F : SimpleGraph W}
    (hF : F.IsAcyclic) (ι : W ↪ U) : (F.map ι).IsAcyclic := by
  intro u c hc
  have hmem : ∀ x ∈ c.support, x ∈ Set.range ι :=
    mem_range_of_mem_support_of_pos_length (lt_of_lt_of_le (by decide) hc.three_le_length)
  let c' : ((F.map ι).induce (Set.range ι)).Walk
      ⟨u, hmem u c.start_mem_support⟩ ⟨u, hmem u c.start_mem_support⟩ :=
    c.induce (Set.range ι) hmem
  let φ := (SimpleGraph.Embedding.induce (Set.range ι) (G := F.map ι)).toHom
  have hmap : c'.map φ = c := Walk.map_induce c hmem
  have hsup : c'.support.map φ = c.support :=
    (Walk.support_map φ c').symm.trans (congrArg Walk.support hmap)
  have hed : c'.edges.map (Sym2.map φ) = c.edges :=
    (Walk.edges_map φ c').symm.trans (congrArg Walk.edges hmap)
  have hlen : c'.length = c.length :=
    (Walk.length_map φ c').symm.trans (congrArg Walk.length hmap)
  have hcyc' : c'.IsCycle := by
    refine Walk.IsCycle.mk ?_ ?_
    · refine Walk.IsCircuit.mk ?_ ?_
      · rw [Walk.isTrail_def]
        exact List.Nodup.of_map (Sym2.map φ) (hed.symm ▸ hc.edges_nodup)
      · intro hnil
        have hc0 : c.length = 0 := by rw [← hlen, hnil]; rfl
        have h3 := hc.three_le_length
        omega
    · have htail : c'.support.tail.map φ = c.support.tail := by
        rw [List.map_tail, hsup]
      exact List.Nodup.of_map φ (htail.symm ▸ hc.support_nodup)
  have hind : ((F.map ι).induce (Set.range ι)).IsAcyclic :=
    (isoInduceRangeMap F ι).isAcyclic_iff.mp hF
  exact hind c' hcyc'

private lemma isContained_map {W U : Type*} (F : SimpleGraph W) (ι : W ↪ U) :
    F ⊑ F.map ι :=
  ⟨⟨⟨ι, fun {a b} hab ↦ ⟨ι.injective.ne (F.ne_of_adj hab), a, b, hab, rfl, rfl⟩⟩, ι.injective⟩⟩

private lemma exists_disjoint_star_component {V : Type*} {G : SimpleGraph V} {t k : ℕ}
    (f : (SimpleGraph.starForest (t + 1) k).Copy G) {centers : Finset V}
    (hcard : centers.card ≤ t) :
    ∃ c : Fin (t + 1), ∀ x : Option (Fin k), f (c, x) ∉ centers := by
  by_contra h
  push Not at h
  choose x hx using h
  let g : Fin (t + 1) → centers := fun c ↦ ⟨f (c, x c), hx c⟩
  have hginj : Function.Injective g := by
    intro c₁ c₂ hEq
    have hfEq : f (c₁, x c₁) = f (c₂, x c₂) := congrArg Subtype.val hEq
    exact congrArg Prod.fst (f.injective hfEq)
  have hle := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

public section

/-- If `G` contains every `n`-vertex tree as a subgraph, then `G` contains every finite forest
(`IsAcyclic`) on at most `n` vertices. -/
theorem IsTreeUniversal.isContained_of_isAcyclic {n : ℕ} {V W : Type*} [Finite W]
    {G : SimpleGraph V} (hG : IsTreeUniversal n G) {F : SimpleGraph W}
    (hF : F.IsAcyclic) (hcard : Nat.card W ≤ n) : F ⊑ G := by
  by_cases hn : n = 0
  · subst hn
    have h0 : Nat.card W = 0 := Nat.eq_zero_of_le_zero hcard
    have : IsEmpty W := (Nat.card_eq_zero.mp h0).resolve_right (not_infinite_iff_finite.mpr ‹_›)
    exact SimpleGraph.IsContained.of_isEmpty
  · have : Fintype W := Fintype.ofFinite W
    have hcard' : Fintype.card W ≤ Fintype.card (Fin n) := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hcard
    rcases Function.Embedding.nonempty_of_card_le hcard' with ⟨ι⟩
    have hFmap : (F.map ι).IsAcyclic := isAcyclic_map_of_embedding hF ι
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    have htop_conn : (⊤ : SimpleGraph (Fin n)).Connected := by
      refine SimpleGraph.Connected.mk ?_
      intro a b
      by_cases hab : a = b
      · subst hab; exact Reachable.refl _
      · exact Adj.reachable hab
    rcases htop_conn.exists_isTree_le_of_le_of_isAcyclic le_top hFmap with
      ⟨T, hFmap_le_T, _, hT⟩
    exact (isContained_map F ι).trans
      ((SimpleGraph.IsContained.of_le hFmap_le_T).trans (isTreeUniversal_iff.mp hG T hT))

/-- Every star forest `SimpleGraph.starForest i k` is acyclic. -/
theorem isAcyclic_starForest (i k : ℕ) : (SimpleGraph.starForest i k).IsAcyclic := by
  rcases SimpleGraph.starForest_isIndContained_radiusTwoTree i k with ⟨e⟩
  exact (SimpleGraph.isTree_radiusTwoTree i k).isAcyclic.embedding e

/-- For `1 ≤ i ≤ n / 2`, the star forest $F_i$ consisting of `i` vertex-disjoint stars of
$\lfloor n / i \rfloor$ vertices each is contained in any `n`-tree-universal graph `G`. -/
theorem IsTreeUniversal.starForest_isContained {n i : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : IsTreeUniversal n G) (hi : 1 ≤ i) (hi2 : i ≤ n / 2) :
    SimpleGraph.starForest i (n / i - 1) ⊑ G := by
  have h2i : 2 * i ≤ n := by omega
  have hdiv : 2 ≤ n / i := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hcard : Nat.card (Fin i × Option (Fin (n / i - 1))) ≤ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fin, Nat.sub_add_cancel (by omega)]
    exact Nat.mul_div_le n i
  exact hG.isContained_of_isAcyclic (isAcyclic_starForest i (n / i - 1)) hcard

/-- Sequential greedy red-edge coloring: for every `t ≤ n / 2` and every `n`-tree-universal graph
`G`, there exist `t` star centers `centers : Finset V` and a set `redEdges : Finset (Sym2 V)` of
edges of `G`, each incident to at least one center in `centers`, with cardinality
$\sum_{k=1}^{t} (\lfloor n / k \rfloor - 1)$. -/
theorem exists_redEdges_of_isTreeUniversal {n t : ℕ} (ht : t ≤ n / 2) {V : Type*}
    {G : SimpleGraph V} (hG : IsTreeUniversal n G) :
    ∃ (centers : Finset V) (redEdges : Finset (Sym2 V)),
      centers.card = t ∧
      (redEdges : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (∀ e ∈ redEdges, ∃ v ∈ centers, v ∈ e) ∧
      redEdges.card = ∑ k ∈ Finset.Icc 1 t, (n / k - 1) := by
  classical
  induction t with
  | zero =>
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp⟩
  | succ t ih =>
    rcases ih (Nat.le_of_succ_le ht) with ⟨centers, redEdges, hCcard, hRsub, hRinc, hRcard⟩
    have hcopy : SimpleGraph.starForest (t + 1) (n / (t + 1) - 1) ⊑ G :=
      hG.starForest_isContained (Nat.succ_pos t) ht
    rcases hcopy with ⟨f⟩
    rcases exists_disjoint_star_component f hCcard.le with ⟨c, hc⟩
    let v : V := f (c, none)
    let edgeFun : Fin (n / (t + 1) - 1) → Sym2 V := fun j ↦ s(v, f (c, some j))
    let newEdges : Finset (Sym2 V) := Finset.univ.image edgeFun
    have hv_not_mem : v ∉ centers := hc none
    have hC'_card : (insert v centers).card = t + 1 := by
      rw [Finset.card_insert_of_notMem hv_not_mem, hCcard]
    have hnew_sub : (newEdges : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      simp only [Finset.mem_coe, newEdges, Finset.mem_image, Finset.mem_univ, true_and] at he
      rcases he with ⟨j, rfl⟩
      have hadj : (SimpleGraph.starForest (t + 1) (n / (t + 1) - 1)).Adj (c, none) (c, some j) :=
        ⟨rfl, SimpleGraph.optionStarGraph_adj_none_some _ j⟩
      exact f.toHom.map_rel hadj
    have hR'_sub : ((redEdges ∪ newEdges : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [Finset.coe_union]
      exact Set.union_subset hRsub hnew_sub
    have hR'_inc : ∀ e ∈ redEdges ∪ newEdges, ∃ u ∈ insert v centers, u ∈ e := by
      intro e he
      rcases Finset.mem_union.mp he with heR | heN
      · rcases hRinc e heR with ⟨u, huC, hue⟩
        exact ⟨u, Finset.mem_insert_of_mem huC, hue⟩
      · simp only [newEdges, Finset.mem_image, Finset.mem_univ, true_and] at heN
        rcases heN with ⟨j, rfl⟩
        exact ⟨v, Finset.mem_insert_self v centers, Sym2.mem_mk_left v _⟩
    have hdisj : Disjoint redEdges newEdges := by
      rw [Finset.disjoint_left]
      intro e heR heN
      rcases hRinc e heR with ⟨u, huC, hue⟩
      simp only [newEdges, Finset.mem_image, Finset.mem_univ, true_and] at heN
      rcases heN with ⟨j, rfl⟩
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact hc none huC
      · exact hc (some j) huC
    have hedge_inj : Function.Injective edgeFun := by
      intro j₁ j₂ hEq
      have hsym := Sym2.eq_iff.mp hEq
      rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Option.some_injective _ (congrArg Prod.snd (f.injective h2))
      · exact absurd (congrArg Prod.snd (f.injective h1)) (by simp)
    have hnew_card : newEdges.card = n / (t + 1) - 1 := by
      rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
    have hR'_card : (redEdges ∪ newEdges).card = ∑ k ∈ Finset.Icc 1 (t + 1), (n / k - 1) := by
      rw [Finset.card_union_of_disjoint hdisj, hRcard, hnew_card,
        Finset.sum_Icc_succ_top (Nat.succ_pos t)]
    exact ⟨insert v centers, redEdges ∪ newEdges, hC'_card, hR'_sub, hR'_inc, hR'_card⟩

/-- Combinatorial lower bound on the number of edges of any `n`-tree-universal graph `G` with
finite edge set: $\sum_{k=1}^{\lfloor n / 2 \rfloor} (\lfloor n / k \rfloor - 1) \le |E(G)|$. -/
theorem sum_div_sub_one_le_ncard_edgeSet {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : IsTreeUniversal n G) (hfin : G.edgeSet.Finite) :
    ∑ k ∈ Finset.Icc 1 (n / 2), (n / k - 1) ≤ G.edgeSet.ncard := by
  rcases exists_redEdges_of_isTreeUniversal (le_refl (n / 2)) hG with
    ⟨_, redEdges, _, hRsub, _, hRcard⟩
  calc ∑ k ∈ Finset.Icc 1 (n / 2), (n / k - 1)
      = redEdges.card := hRcard.symm
    _ = (redEdges : Set (Sym2 V)).ncard := (Set.ncard_coe_finset redEdges).symm
    _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard hRsub hfin

/-- Combinatorial lower bound in `ℕ∞` for any `n`-tree-universal graph `G` (finite or infinite). -/
theorem sum_div_sub_one_le_enatCard_edgeSet {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : IsTreeUniversal n G) :
    ((∑ k ∈ Finset.Icc 1 (n / 2), (n / k - 1) : ℕ) : ℕ∞) ≤ ENat.card G.edgeSet := by
  by_cases hfin : G.edgeSet.Finite
  · have : Finite G.edgeSet := hfin.to_subtype
    rw [ENat.card_eq_coe_natCard]
    exact Nat.cast_le.mpr (sum_div_sub_one_le_ncard_edgeSet hG hfin)
  · have : Infinite G.edgeSet := Set.infinite_coe_iff.mpr hfin
    simp

/-- Combinatorial lower bound on $\mathrm{s}^*(n)$:
$\sum_{k=1}^{\lfloor n / 2 \rfloor} (\lfloor n / k \rfloor - 1) \le \mathrm{s}^*(n)$. -/
theorem sum_div_sub_one_le_treeUniversalEdgeMin (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n / 2), (n / k - 1) ≤ treeUniversalEdgeMin n :=
  le_treeUniversalEdgeMin fun _ _ hG ↦ sum_div_sub_one_le_ncard_edgeSet hG (Set.toFinite _)

end

end Papers.arxiv_2311_01488
