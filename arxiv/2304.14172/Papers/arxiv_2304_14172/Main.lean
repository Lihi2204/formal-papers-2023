module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Gexin Yu, "A
   sufficient condition for a hypergraph to have a Berge-$k$-factor", arXiv:2304.14172,
   https://arxiv.org/abs/2304.14172v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.GraphFactor.KanoMatsuda
public import PaperLib.Combinatorics.SimpleGraph.Toughness.Basic
public import Papers.arxiv_2304_14172.CaseTwo
public import Papers.arxiv_2304_14172.MultiHypergraphBridge
public import Papers.arxiv_2304_14172.Witnesses

/-!
# Main Theorems: Berge-$k$-Factors in Tough Hypergraphs (`arXiv:2304.14172v3`)

Top-level assembly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
main results in *A sufficient condition for a hypergraph to have a Berge-$k$-factor*
(`arXiv:2304.14172v3`, 2026-01-05, by Yuping Gao, Songling Shan, and Gexin Yu):

- `thm2_2_kano_matsuda`: 1:1 recall of Theorem 2.1 (`arxiv.tex:246-254`, Kano–Matsuda 2001).
- `thm2_bipartite_two_k_factor`, `thm2_bipartite_two_k_factor_of_yToughness`: Theorem 1.1
  (`arxiv.tex:191-194`), existence of a bipartite `({0,2}, k)`-factor under `τ_Y(G) ≥ k`
  (`IsYTough G Y k` / `(k : EReal) ≤ yToughness G Y`), no isolated `X`-vertices, even `k * |Y|`,
  and `|Y| ≥ k + 1`.
- `thm2_k_factor_in_hypergraph`, `thm2_k_factor_in_hypergraph_of_hypergraphToughness`,
  `thm2_k_factor_in_hypergraph_multi`,
  `thm2_k_factor_in_hypergraph_multi_of_multiHypergraphToughness`:
  Corollary 1.2 (`arxiv.tex:198-200`), existence of a Berge-`k`-factor (`HasBergeKFactor H k` and
  `HasBergeKFactorMulti H k` allowing loops and parallel edges) in any `k`-tough or
  `τ(H) ≥ k` hypergraph with finite vertex set, `k ≥ 1`, `Even (k * |V(H)|)`, and
  `k + 1 ≤ |V(H)|`.
- `thm2_k_factor_in_hypergraph_simple_one`, `thm2_k_factor_in_hypergraph_simple_of_isLinear`,
  `thm2_k_factor_in_hypergraph_simple_of_complete`,
  `thm2_k_factor_in_hypergraph_simple_of_le_two_mul_add_one`,
  `thm2_k_factor_in_hypergraph_multi_simple_one`,
  `thm2_k_factor_in_hypergraph_multi_simple_of_isLinear`,
  `thm2_k_factor_in_hypergraph_multi_simple_of_le_two_mul_add_one`,
  `thm2_k_factor_in_hypergraph_multi_of_complete`,
  `thm2_k_factor_in_hypergraph_multi_simple_of_complete`: simple-graph Berge-`k`-factor
  specializations for `k = 1`, linear hypergraphs, Berge-complete hypergraphs, and `|V| ≤ 2k + 1`.
- `thm1_k_factor_in_graph`: Enomoto–Jackson–Katerinis–Saito (1985) graph corollary
  (`arxiv.tex:202-203`) on canonical `SimpleGraph.IsTough`, deduced from Corollary 1.2.
-/

public section

namespace Papers.arxiv_2304_14172

open Hypergraph SimpleGraph

section MainTheorems

variable {V : Type*}

/-- Theorem 2.1 (`arxiv.tex:246-254` of `arXiv:2304.14172v3`, Kano–Matsuda 2001): necessary and
sufficient condition for a finite simple graph to admit a partial parity `(g, f)`-factor with
respect to `W`. 1:1 recall from `PaperLib.Combinatorics.GraphFactor.KanoMatsuda`. -/
theorem thm2_2_kano_matsuda [Finite V] {G : SimpleGraph V} {W : Set V} {g f : V → ℤ}
    (hgf : ∀ v, g v ≤ f v) (hmod : ∀ v ∈ W, g v ≡ f v [ZMOD 2]) :
    G.HasPartialParityFactor W g f ↔
      ∀ A B : Finset V, Disjoint A B → 0 ≤ G.partialParityDelta W g f A B :=
  SimpleGraph.hasPartialParityFactor_iff_forall_partialParityDelta_nonneg hgf hmod

/-- Theorem 1.1 (`arxiv.tex:191-194` of `arXiv:2304.14172v3`): let `G[X, Y]` be a finite bipartite
graph with partition `X ∪ Y = Set.univ`, no isolated vertices from `X`, and `k ≥ 1`. If `G` is
`k`-`Y`-tough, `k * |Y|` is even, and `|Y| ≥ k + 1`, then `G` has a `({0,2}, k)`-factor. -/
theorem thm2_bipartite_two_k_factor [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (hno : NoIsolatedX G X)
    {k : ℕ} (hk : 1 ≤ k) (htough : IsYTough G Y k) (heven : Even (k * Y.ncard))
    (hYcard : k + 1 ≤ Y.ncard) :
    HasTwoKFactor G X Y k := by
  by_cases hcut : ∃ S, IsYCutset G Y S
  · rw [hasTwoKFactor_iff_hasPartialParityFactor hXY hcov]
    rw [thm2_2_kano_matsuda (twoKLower_le_twoKUpper X k)
      (fun v hv ↦ twoKLower_modEq_twoKUpper X k hv)]
    by_contra hnot
    push Not at hnot
    obtain ⟨A₀, B₀, hdisj, hlt⟩ := hnot
    have hbar : IsBarrier G X k A₀ B₀ := isBarrier_iff.mpr ⟨hdisj, hlt⟩
    obtain ⟨A, B, hB⟩ := exists_isBiasedBarrier_of_exists_barrier ⟨A₀, B₀, hbar⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · exact case_one_contradiction hXY hcov hno (by simpa using htough) hcut heven hB
    · exact case_two_contradiction hXY hcov hno hk2 htough hcut heven hB
  · exact hasTwoKFactor_of_not_exists_isYCutset hXY hk heven hYcard hcut

/-- Theorem 1.1 (`arxiv.tex:191-194` of `arXiv:2304.14172v3`), formulated directly with the
`EReal`-valued `Y`-toughness `yToughness G Y` (`τ_Y(G) ≥ k`). -/
theorem thm2_bipartite_two_k_factor_of_yToughness [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (hno : NoIsolatedX G X)
    {k : ℕ} (hk : 1 ≤ k) (htough : ((k : ℝ) : EReal) ≤ yToughness G Y)
    (heven : Even (k * Y.ncard)) (hYcard : k + 1 ≤ Y.ncard) :
    HasTwoKFactor G X Y k :=
  thm2_bipartite_two_k_factor hXY hcov hno hk (coe_le_yToughness_iff.mp htough) heven hYcard

/-- If deleting `V(H) \ {u, v}` leaves strictly fewer than `2` components, then `{u, v}` is a
hyperedge of `H`. -/
theorem twoEdges_of_delete_lt_two {H : Hypergraph V} (hVfin : V(H).Finite) {u v : V(H)}
    (huv : u ≠ v) (hcomp_lt : (hypergraphDelete H (V(H) \ {u.1, v.1})).componentCount < 2) :
    ({u.1, v.1} : Set V) ∈ E(H) := by
  let S : Set V := V(H) \ {u.1, v.1}
  change (hypergraphDelete H S).componentCount < 2 at hcomp_lt
  have hsub2 : ({u.1, v.1} : Set V) ⊆ V(H) := by
    rintro z (rfl | rfl)
    · exact u.2
    · exact v.2
  have hune : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have hVK : V(hypergraphDelete H S) = {u.1, v.1} := by
    rw [hypergraphDelete_vertexSet, Set.sdiff_sdiff_right, Set.sdiff_self, Set.empty_union,
      Set.inter_eq_right.mpr hsub2]
  have hcomp_pos : 0 < (hypergraphDelete H S).componentCount := by
    rw [Hypergraph.componentCount_def]
    refine (Set.ncard_pos (Hypergraph.finite_components
      (hVfin.subset (by rw [hypergraphDelete_vertexSet]; exact Set.sdiff_subset)))).mpr ?_
    exact ⟨(hypergraphDelete H S).componentOf u.1,
      Hypergraph.componentOf_mem_components (by rw [hVK]; exact Set.mem_insert _ _)⟩
  have hconn : (hypergraphDelete H S).IsConnected :=
    (Hypergraph.isConnected_iff_componentCount_eq_one _).mpr (by omega)
  have hreach := ((Hypergraph.isConnected_def _).mp hconn).2
    (show u.1 ∈ V(hypergraphDelete H S) by rw [hVK]; exact Set.mem_insert _ _)
    (show v.1 ∈ V(hypergraphDelete H S) by rw [hVK]; exact Set.mem_insert_of_mem _ rfl)
  obtain ⟨_, _, hr⟩ := (Hypergraph.vertReachable_def _ _ _).mp hreach
  have key : ∀ {a b : V}, Relation.ReflTransGen (hypergraphDelete H S).Adj a b →
      a ≠ b → a ∈ ({u.1, v.1} : Set V) → b ∈ ({u.1, v.1} : Set V) →
      ({u.1, v.1} : Set V) ∈ E(H) := by
    intro a b hrt
    induction hrt with
    | refl => intro hab; exact absurd rfl hab
    | @tail w b _ hadj ih =>
      intro hab ha hb
      rcases eq_or_ne w b with rfl | hwb
      · exact ih hab ha hb
      · obtain ⟨e, heK, hw, hb_e⟩ := hadj
        rw [hypergraphDelete_edgeSet] at heK
        obtain ⟨heH, hdisj⟩ := heK
        have he_sub : e ⊆ {u.1, v.1} := by
          intro z hz
          by_contra hzuv
          exact Set.disjoint_left.mp hdisj hz ⟨H.mem_vertexSet_of_mem_edgeSet heH hz, hzuv⟩
        have hw_mem : w ∈ ({u.1, v.1} : Set V) := he_sub hw
        have he_eq : e = {u.1, v.1} := by
          refine Set.Subset.antisymm he_sub ?_
          rcases hw_mem with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hwb
          · rintro z (rfl | rfl) <;> assumption
          · rintro z (rfl | rfl) <;> assumption
          · exact absurd rfl hwb
        exact he_eq ▸ heH
  exact key hr hune (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)

/-- Every finite-vertex `k`-tough hypergraph with `|V(H)| ≤ 2 * k + 1` contains every `2`-element
subset of `V(H)` as a hyperedge. -/
theorem twoEdges_of_isHypergraphTough_le_two_mul_add_one {H : Hypergraph V} (hVfin : V(H).Finite)
    {k : ℕ} (htough : IsHypergraphTough H k) (hVle : V(H).ncard ≤ 2 * k + 1)
    {u v : V(H)} (huv : u ≠ v) :
    ({u.1, v.1} : Set V) ∈ E(H) := by
  refine twoEdges_of_delete_lt_two hVfin huv ?_
  by_contra hnot
  have hcomp : 2 ≤ (hypergraphDelete H (V(H) \ {u.1, v.1})).componentCount := by omega
  have hSV : V(H) \ {u.1, v.1} ⊆ V(H) := Set.sdiff_subset
  have hsub2 : ({u.1, v.1} : Set V) ⊆ V(H) := by
    rintro z (rfl | rfl)
    · exact u.2
    · exact v.2
  have hune : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have hnc_add := Set.ncard_sdiff_add_ncard_of_subset hsub2 hVfin
  rw [Set.ncard_pair hune] at hnc_add
  have hineq := (isHypergraphTough_iff.mp htough) (V(H) \ {u.1, v.1}) hSV hcomp
  have hk_le : (2 * k : ℝ) ≤
      ((k : ℝ) * ((hypergraphDelete H (V(H) \ {u.1, v.1})).componentCount : ℝ)) := by
    have hcR : (2 : ℝ) ≤ ((hypergraphDelete H (V(H) \ {u.1, v.1})).componentCount : ℝ) := by
      exact_mod_cast hcomp
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hS_lt : ((V(H) \ {u.1, v.1}).ncard : ℝ) < (2 * k : ℝ) := by
    exact_mod_cast (by omega : (V(H) \ {u.1, v.1}).ncard < 2 * k)
  linarith

/-- Every finite-vertex `k`-tough hypergraph with `1 ≤ k`, `Even (k * |V(H)|)`, and
`k + 1 ≤ |V(H)| ≤ 2 * k + 1` admits a simple-graph Berge-`k`-factor
(`HasSimpleBergeKFactor H k`). -/
theorem hasSimpleBergeKFactor_of_isHypergraphTough_le_two_mul_add_one {H : Hypergraph V}
    (hVfin : V(H).Finite) {k : ℕ} (hk : 1 ≤ k) (htough : IsHypergraphTough H k)
    (heven : Even (k * V(H).ncard)) (hVcard : k + 1 ≤ V(H).ncard)
    (hVle : V(H).ncard ≤ 2 * k + 1) :
    HasSimpleBergeKFactor H k :=
  hasSimpleBergeKFactor_of_twoEdges hVfin hk hVcard heven
    fun _ _ huv ↦ twoEdges_of_isHypergraphTough_le_two_mul_add_one hVfin htough hVle huv

/-- Every hypergraph `H` with no cutset (`∀ S ⊆ V(H), c(H - S) < 2`) contains every `2`-element
subset of `V(H)` as a hyperedge and is `t`-tough for all `t : ℝ`. -/
theorem HasNoHypergraphCutset.twoEdges {H : Hypergraph V} (hc : HasNoHypergraphCutset H)
    (hVfin : V(H).Finite) {u v : V(H)} (huv : u ≠ v) :
    ({u.1, v.1} : Set V) ∈ E(H) :=
  twoEdges_of_delete_lt_two hVfin huv ((hasNoHypergraphCutset_iff.mp hc) _ Set.sdiff_subset)

/-- Every hypergraph with no cutset is vacuously `t`-tough for all `t : ℝ`. -/
theorem HasNoHypergraphCutset.isHypergraphTough {H : Hypergraph V}
    (hc : HasNoHypergraphCutset H) (t : ℝ) :
    IsHypergraphTough H t := by
  rw [isHypergraphTough_iff]
  intro S hSV hcomp
  exact absurd ((hasNoHypergraphCutset_iff.mp hc) S hSV) (by omega)

/-- Corollary 1.2 (`arxiv.tex:198-200` of `arXiv:2304.14172v3`): for any integer `k ≥ 1`, every
finite-vertex `k`-tough hypergraph `H` has a Berge-`k`-factor (`HasBergeKFactor H k`) if
`k * |V(H)|` is even and `|V(H)| ≥ k + 1`. -/
theorem thm2_k_factor_in_hypergraph {H : Hypergraph V} (hVfin : V(H).Finite) {k : ℕ}
    (hk : 1 ≤ k) (htough : IsHypergraphTough H k) (heven : Even (k * V(H).ncard))
    (hVcard : k + 1 ≤ V(H).ncard) :
    HasBergeKFactor H k := by
  let H' := stripEmptyEdges H
  have hVfin' : V(H').Finite := by simpa [H'] using hVfin
  have _ : Finite (V(H') ⊕ E(H')) := finite_leviVerts_of_finite_vertexSet hVfin'
  have hH'ne : H'.HasNonemptyEdges := stripEmptyEdges_hasNonemptyEdges H
  have htough' : IsHypergraphTough H' k :=
    (isHypergraphTough_stripEmptyEdges_iff H k).mpr htough
  have h2k : HasTwoKFactor H'.leviGraph (leviX H') (leviY H') k :=
    thm2_bipartite_two_k_factor
      (leviGraph_isBipartiteWith H')
      (leviX_union_leviY H')
      (leviGraph_noIsolatedX_of_hasNonemptyEdges hH'ne)
      hk
      ((isHypergraphTough_iff_leviGraph_isYTough H' hH'ne k).mp htough')
      (by simpa [H'] using heven)
      (by simpa [H'] using hVcard)
  rw [← hasBergeKFactor_stripEmptyEdges_iff H k]
  exact (hasBergeKFactor_iff_leviGraph_hasTwoKFactor H' k).mpr h2k

/-- Corollary 1.2 (`arxiv.tex:198-200` of `arXiv:2304.14172v3`) on
`MultiHypergraph V E` allowing loops and parallel hyperedges (`arxiv.tex:136-138, 149`). -/
theorem thm2_k_factor_in_hypergraph_multi {E : Type*} {H : MultiHypergraph V E} {k : ℕ}
    (hk : 1 ≤ k) (htough : IsMultiHypergraphTough H k) (heven : Even (k * H.verts.card))
    (hVcard : k + 1 ≤ H.verts.card) :
    HasBergeKFactorMulti H k := by
  let H' := stripEmptyEdgesMulti H
  have _ : Finite (H'.verts ⊕ H'.edges) := finite_leviVertsMulti H'
  have htough' : IsYTough H'.leviGraph (leviYMulti H') k :=
    (isMultiHypergraphTough_stripEmptyEdgesMulti_leviGraph H k).mp htough
  have h2k : HasTwoKFactor H'.leviGraph (leviXMulti H') (leviYMulti H') k :=
    thm2_bipartite_two_k_factor
      (leviGraphMulti_isBipartiteWith H')
      (leviXMulti_union_leviYMulti H')
      (leviGraphMulti_noIsolatedX_of_hasNonemptyEdges (stripEmptyEdgesMulti_hasNonemptyEdges H))
      hk htough' (by simpa [H'] using heven) (by simpa [H'] using hVcard)
  exact hasBergeKFactorMulti_of_stripEmptyEdges_leviGraph_hasTwoKFactor h2k

/-- Literal Gerbner–Palmer simple-graph Berge-`1`-factor version of Corollary 1.2 (`k = 1`). -/
theorem thm2_k_factor_in_hypergraph_simple_one {H : Hypergraph V} (hVfin : V(H).Finite)
    (htough : IsHypergraphTough H 1) (heven : Even V(H).ncard) (hVcard : 2 ≤ V(H).ncard) :
    HasSimpleBergeKFactor H 1 :=
  (hasSimpleBergeKFactor_one_iff_hasBergeKFactor_one H).mpr
    (thm2_k_factor_in_hypergraph hVfin le_rfl (by simpa using htough)
      (by simpa using heven) (by simpa using hVcard))

/-- Literal Gerbner–Palmer simple-graph Berge-`k`-factor version of Corollary 1.2 for linear
hypergraphs. -/
theorem thm2_k_factor_in_hypergraph_simple_of_isLinear {H : Hypergraph V}
    (hVfin : V(H).Finite) (hlin : H.IsLinear) {k : ℕ} (hk : 1 ≤ k)
    (htough : IsHypergraphTough H k) (heven : Even (k * V(H).ncard))
    (hVcard : k + 1 ≤ V(H).ncard) :
    HasSimpleBergeKFactor H k :=
  (hasSimpleBergeKFactor_iff_hasBergeKFactor_of_isLinear hlin k).mpr
    (thm2_k_factor_in_hypergraph hVfin hk htough heven hVcard)

/-- Literal Gerbner–Palmer simple-graph Berge-`k`-factor for Berge-complete hypergraphs
(`IsCompleteHypergraph H` = `ContainsSimpleBerge H ⊤`, `arXiv:2304.14172v3`, `arxiv.tex:160`),
proved directly by taking a `k`-factor of `(⊤ : SimpleGraph V(H))`. -/
theorem thm2_k_factor_in_hypergraph_simple_of_complete {H : Hypergraph V}
    (hVfin : V(H).Finite) (hc : IsCompleteHypergraph H) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even (k * V(H).ncard)) (hVcard : k + 1 ≤ V(H).ncard) :
    HasSimpleBergeKFactor H k := by
  have _ : Finite V(H) := hVfin.to_subtype
  let _ : Fintype V(H) := Fintype.ofFinite _
  have hcard : Fintype.card V(H) = V(H).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  obtain ⟨K, hKk⟩ := exists_isKFactor_top_of_even_mul hk (hcard ▸ hVcard) (hcard ▸ heven)
  obtain ⟨φ, hφ⟩ := containsSimpleBerge_iff.mp (isCompleteHypergraph_iff.mp hc)
  let emb : K.edgeSet ↪ (⊤ : SimpleGraph V(H)).edgeSet :=
    ⟨fun e ↦ ⟨e.1, SimpleGraph.edgeSet_mono (le_top : K ≤ ⊤) e.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : (⊤ : SimpleGraph V(H)).edgeSet ↦ x.1) h)⟩
  exact hasSimpleBergeKFactor_iff.mpr
    ⟨K, SimpleGraph.isKFactor_top_iff.mp hKk,
      containsSimpleBerge_iff.mpr ⟨emb.trans φ, fun e v hv ↦ hφ (emb e) v hv⟩⟩

/-- Corollary 1.2 (`arxiv.tex:175-176, 198-200`) formulated directly with `τ(H) ≥ k`
(`hypergraphToughness H`), unifying cutset-based `IsHypergraphTough` and the `τ(H) = ∞`
convention for Berge-complete hypergraphs. -/
theorem thm2_k_factor_in_hypergraph_of_hypergraphToughness {H : Hypergraph V}
    (hVfin : V(H).Finite) {k : ℕ} (hk : 1 ≤ k)
    (htough : ((k : ℝ) : EReal) ≤ hypergraphToughness H) (heven : Even (k * V(H).ncard))
    (hVcard : k + 1 ≤ V(H).ncard) :
    HasBergeKFactor H k := by
  rcases coe_le_hypergraphToughness_iff.mp htough with hc | ht
  · exact (thm2_k_factor_in_hypergraph_simple_of_complete
      hVfin hc hk heven hVcard).toHasBergeKFactor
  · exact thm2_k_factor_in_hypergraph hVfin hk ht heven hVcard

/-- Simple-graph Berge-`k`-factor for `k`-tough hypergraphs of order `|V(H)| ≤ 2 * k + 1`. -/
theorem thm2_k_factor_in_hypergraph_simple_of_le_two_mul_add_one {H : Hypergraph V}
    (hVfin : V(H).Finite) {k : ℕ} (hk : 1 ≤ k) (htough : IsHypergraphTough H k)
    (heven : Even (k * V(H).ncard)) (hVcard : k + 1 ≤ V(H).ncard)
    (hVle : V(H).ncard ≤ 2 * k + 1) :
    HasSimpleBergeKFactor H k :=
  hasSimpleBergeKFactor_of_isHypergraphTough_le_two_mul_add_one hVfin hk htough heven hVcard hVle

/-- Simple-graph Berge-`k`-factor for Berge-complete `MultiHypergraph`s. -/
theorem thm2_k_factor_in_hypergraph_multi_simple_of_complete {E : Type*}
    {H : MultiHypergraph V E} (hc : IsCompleteMultiHypergraph H) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even (k * H.verts.card)) (hVcard : k + 1 ≤ H.verts.card) :
    HasSimpleBergeKFactorMulti H k :=
  hasSimpleBergeKFactorMulti_of_isCompleteMultiHypergraph hc hk heven hVcard

/-- Multigraph Berge-`k`-factor for Berge-complete `MultiHypergraph`s. -/
theorem thm2_k_factor_in_hypergraph_multi_of_complete {E : Type*}
    {H : MultiHypergraph V E} (hc : IsCompleteMultiHypergraph H) {k : ℕ} (hk : 1 ≤ k)
    (heven : Even (k * H.verts.card)) (hVcard : k + 1 ≤ H.verts.card) :
    HasBergeKFactorMulti H k :=
  hasBergeKFactorMulti_of_isCompleteMultiHypergraph hc hk heven hVcard

/-- Corollary 1.2 (`arxiv.tex:175-176, 198-200`) on `MultiHypergraph V E` formulated directly with
`τ(H) ≥ k` (`multiHypergraphToughness H`). -/
theorem thm2_k_factor_in_hypergraph_multi_of_multiHypergraphToughness {E : Type*}
    {H : MultiHypergraph V E} {k : ℕ} (hk : 1 ≤ k)
    (htough : ((k : ℝ) : EReal) ≤ multiHypergraphToughness H)
    (heven : Even (k * H.verts.card)) (hVcard : k + 1 ≤ H.verts.card) :
    HasBergeKFactorMulti H k := by
  rcases coe_le_multiHypergraphToughness_iff.mp htough with hc | ht
  · exact thm2_k_factor_in_hypergraph_multi_of_complete hc hk heven hVcard
  · exact thm2_k_factor_in_hypergraph_multi hk ht heven hVcard

/-- Simple-graph Berge-`1`-factor for `1`-tough `MultiHypergraph`s (`k = 1`). -/
theorem thm2_k_factor_in_hypergraph_multi_simple_one {E : Type*}
    {H : MultiHypergraph V E} (htough : IsMultiHypergraphTough H 1)
    (heven : Even H.verts.card) (hVcard : 2 ≤ H.verts.card) :
    HasSimpleBergeKFactorMulti H 1 :=
  (hasSimpleBergeKFactorMulti_one_iff_hasBergeKFactorMulti_one H).mpr
    (thm2_k_factor_in_hypergraph_multi le_rfl (by simpa using htough)
      (by simpa using heven) (by simpa using hVcard))

/-- Simple-graph Berge-`k`-factor for `k`-tough `MultiHypergraph`s with injective incidence map
and linear simple projection. -/
theorem thm2_k_factor_in_hypergraph_multi_simple_of_isLinear {E : Type*}
    {H : MultiHypergraph V E}
    (hinj : ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, H.inc e₁ = H.inc e₂ → e₁ = e₂)
    (hlin : (toSimpleHypergraph H).IsLinear) {k : ℕ} (hk : 1 ≤ k)
    (htough : IsMultiHypergraphTough H k) (heven : Even (k * H.verts.card))
    (hVcard : k + 1 ≤ H.verts.card) :
    HasSimpleBergeKFactorMulti H k :=
  (hasSimpleBergeKFactorMulti_iff_hasBergeKFactorMulti_of_inc_inj_isLinear hinj hlin k).mpr
    (thm2_k_factor_in_hypergraph_multi hk htough heven hVcard)

/-- Simple-graph Berge-`k`-factor for `k`-tough `MultiHypergraph`s of order
`|V(H)| ≤ 2 * k + 1`. -/
theorem thm2_k_factor_in_hypergraph_multi_simple_of_le_two_mul_add_one {E : Type*}
    {H : MultiHypergraph V E} {k : ℕ} (hk : 1 ≤ k) (htough : IsMultiHypergraphTough H k)
    (heven : Even (k * H.verts.card)) (hVcard : k + 1 ≤ H.verts.card)
    (hVle : H.verts.card ≤ 2 * k + 1) :
    HasSimpleBergeKFactorMulti H k := by
  have hVfin : V(toSimpleHypergraph H).Finite := Finset.finite_toSet H.verts
  have hnc : V(toSimpleHypergraph H).ncard = H.verts.card := by
    rw [toSimpleHypergraph_vertexSet, Set.ncard_coe_finset]
  exact (hasSimpleBergeKFactor_of_isHypergraphTough_le_two_mul_add_one hVfin hk
    ((isMultiHypergraphTough_iff_toSimpleHypergraph H k).mp htough)
    (hnc.symm ▸ heven) (hnc.symm ▸ hVcard) (hnc.symm ▸ hVle)).toMulti

/-- Simple-graph Berge-`k`-factor for `k`-tough `MultiHypergraph`s whose simple projection
`toSimpleHypergraph H` is linear (no `H.inc`-injectivity assumption needed). -/
theorem thm2_k_factor_in_hypergraph_multi_simple_of_toSimpleHypergraph_isLinear {E : Type*}
    {H : MultiHypergraph V E} (hlin : (toSimpleHypergraph H).IsLinear) {k : ℕ} (hk : 1 ≤ k)
    (htough : IsMultiHypergraphTough H k) (heven : Even (k * H.verts.card))
    (hVcard : k + 1 ≤ H.verts.card) :
    HasSimpleBergeKFactorMulti H k := by
  have hVfin : V(toSimpleHypergraph H).Finite := Finset.finite_toSet H.verts
  have hnc : V(toSimpleHypergraph H).ncard = H.verts.card := by
    rw [toSimpleHypergraph_vertexSet, Set.ncard_coe_finset]
  exact (thm2_k_factor_in_hypergraph_simple_of_isLinear hVfin hlin hk
    ((isMultiHypergraphTough_iff_toSimpleHypergraph H k).mp htough)
    (hnc.symm ▸ heven) (hnc.symm ▸ hVcard)).toMulti

/-- Simple-graph Berge-`1`-factor from `τ(H) ≥ 1` (`hypergraphToughness H`). -/
theorem thm2_k_factor_in_hypergraph_simple_of_hypergraphToughness_one {H : Hypergraph V}
    (hVfin : V(H).Finite) (htough : ((1 : ℝ) : EReal) ≤ hypergraphToughness H)
    (heven : Even V(H).ncard) (hVcard : 2 ≤ V(H).ncard) :
    HasSimpleBergeKFactor H 1 := by
  rcases coe_le_hypergraphToughness_iff.mp htough with hc | ht
  · exact thm2_k_factor_in_hypergraph_simple_of_complete hVfin hc le_rfl
      (by simpa using heven) (by simpa using hVcard)
  · exact thm2_k_factor_in_hypergraph_simple_one hVfin ht heven hVcard

/-- Simple-graph Berge-`k`-factor for linear hypergraphs from `τ(H) ≥ k`
(`hypergraphToughness H`). -/
theorem thm2_k_factor_in_hypergraph_simple_of_hypergraphToughness_of_isLinear {H : Hypergraph V}
    (hVfin : V(H).Finite) (hlin : H.IsLinear) {k : ℕ} (hk : 1 ≤ k)
    (htough : ((k : ℝ) : EReal) ≤ hypergraphToughness H) (heven : Even (k * V(H).ncard))
    (hVcard : k + 1 ≤ V(H).ncard) :
    HasSimpleBergeKFactor H k := by
  rcases coe_le_hypergraphToughness_iff.mp htough with hc | ht
  · exact thm2_k_factor_in_hypergraph_simple_of_complete hVfin hc hk heven hVcard
  · exact thm2_k_factor_in_hypergraph_simple_of_isLinear hVfin hlin hk ht heven hVcard

/-- Simple-graph Berge-`k`-factor for hypergraphs of order `|V(H)| ≤ 2 * k + 1` from `τ(H) ≥ k`
(`hypergraphToughness H`). -/
theorem thm2_k_factor_in_hypergraph_simple_of_hypergraphToughness_le_two_mul_add_one
    {H : Hypergraph V} (hVfin : V(H).Finite) {k : ℕ} (hk : 1 ≤ k)
    (htough : ((k : ℝ) : EReal) ≤ hypergraphToughness H) (heven : Even (k * V(H).ncard))
    (hVcard : k + 1 ≤ V(H).ncard) (hVle : V(H).ncard ≤ 2 * k + 1) :
    HasSimpleBergeKFactor H k := by
  rcases coe_le_hypergraphToughness_iff.mp htough with hc | ht
  · exact thm2_k_factor_in_hypergraph_simple_of_complete hVfin hc hk heven hVcard
  · exact thm2_k_factor_in_hypergraph_simple_of_le_two_mul_add_one hVfin hk ht heven hVcard hVle

/-- Simple-graph Berge-`1`-factor for `MultiHypergraph`s from `τ(H) ≥ 1`
(`multiHypergraphToughness H`). -/
theorem thm2_k_factor_in_hypergraph_multi_simple_of_multiHypergraphToughness_one {E : Type*}
    {H : MultiHypergraph V E} (htough : ((1 : ℝ) : EReal) ≤ multiHypergraphToughness H)
    (heven : Even H.verts.card) (hVcard : 2 ≤ H.verts.card) :
    HasSimpleBergeKFactorMulti H 1 := by
  rcases coe_le_multiHypergraphToughness_iff.mp htough with hc | ht
  · exact thm2_k_factor_in_hypergraph_multi_simple_of_complete hc le_rfl
      (by simpa using heven) (by simpa using hVcard)
  · exact thm2_k_factor_in_hypergraph_multi_simple_one ht heven hVcard

/-- Simple-graph Berge-`k`-factor for `MultiHypergraph`s with linear simple projection from
`τ(H) ≥ k` (`multiHypergraphToughness H`). -/
theorem thm2_k_factor_in_hypergraph_multi_simple_of_multiHypergraphToughness_of_isLinear
    {E : Type*} {H : MultiHypergraph V E} (hlin : (toSimpleHypergraph H).IsLinear)
    {k : ℕ} (hk : 1 ≤ k) (htough : ((k : ℝ) : EReal) ≤ multiHypergraphToughness H)
    (heven : Even (k * H.verts.card)) (hVcard : k + 1 ≤ H.verts.card) :
    HasSimpleBergeKFactorMulti H k := by
  rcases coe_le_multiHypergraphToughness_iff.mp htough with hc | ht
  · exact thm2_k_factor_in_hypergraph_multi_simple_of_complete hc hk heven hVcard
  · exact thm2_k_factor_in_hypergraph_multi_simple_of_toSimpleHypergraph_isLinear
      hlin hk ht heven hVcard

/-- Simple-graph Berge-`k`-factor for `MultiHypergraph`s of order `|V(H)| ≤ 2 * k + 1` from
`τ(H) ≥ k` (`multiHypergraphToughness H`). -/
theorem thm2_k_factor_in_hypergraph_multi_simple_of_multiHypergraphToughness_le_two_mul_add_one
    {E : Type*} {H : MultiHypergraph V E} {k : ℕ} (hk : 1 ≤ k)
    (htough : ((k : ℝ) : EReal) ≤ multiHypergraphToughness H)
    (heven : Even (k * H.verts.card)) (hVcard : k + 1 ≤ H.verts.card)
    (hVle : H.verts.card ≤ 2 * k + 1) :
    HasSimpleBergeKFactorMulti H k := by
  rcases coe_le_multiHypergraphToughness_iff.mp htough with hc | ht
  · exact thm2_k_factor_in_hypergraph_multi_simple_of_complete hc hk heven hVcard
  · exact thm2_k_factor_in_hypergraph_multi_simple_of_le_two_mul_add_one hk ht heven hVcard hVle

private def simpleGraphToHypergraph (G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | ∃ u v : V, u ≠ v ∧ G.Adj u v ∧ e = {u, v}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma simpleGraphToHypergraph_isLinear (G : SimpleGraph V) :
    (simpleGraphToHypergraph G).IsLinear := by
  rw [Hypergraph.isLinear_def]
  intro e₁ he₁ e₂ he₂ hne
  obtain ⟨u₁, v₁, _, _, rfl⟩ := he₁
  obtain ⟨u₂, v₂, _, _, rfl⟩ := he₂
  by_contra hnot
  rw [Set.not_subsingleton_iff] at hnot
  obtain ⟨a, ha, b, hb, hab⟩ := hnot
  have hsub1 : ({a, b} : Set V) ⊆ {u₁, v₁} := by
    rintro z (rfl | rfl)
    · exact ha.1
    · exact hb.1
  have hsub2 : ({a, b} : Set V) ⊆ {u₂, v₂} := by
    rintro z (rfl | rfl)
    · exact ha.2
    · exact hb.2
  have hpair_le : ∀ x y : V, ({x, y} : Set V).ncard ≤ 2 := fun x y ↦
    (Set.ncard_insert_le x {y}).trans (by simp [Set.ncard_singleton])
  have heq1 : ({a, b} : Set V) = {u₁, v₁} := by
    refine Set.eq_of_subset_of_ncard_le hsub1 ?_ (Set.toFinite _)
    rw [Set.ncard_pair hab]
    exact hpair_le u₁ v₁
  have heq2 : ({a, b} : Set V) = {u₂, v₂} := by
    refine Set.eq_of_subset_of_ncard_le hsub2 ?_ (Set.toFinite _)
    rw [Set.ncard_pair hab]
    exact hpair_le u₂ v₂
  exact hne (heq1.symm.trans heq2)

private lemma simpleGraphToHypergraph_componentCount_delete (G : SimpleGraph V)
    (S : Set V) :
    (hypergraphDelete (simpleGraphToHypergraph G) S).componentCount = G.componentsCard S := by
  classical
  let H := hypergraphDelete (simpleGraphToHypergraph G) S
  have hV_eq : V(H) = Sᶜ := by
    rw [hypergraphDelete_vertexSet]; exact (Set.compl_eq_univ_sdiff S).symm
  have hadj_iff : ∀ u v : ↥(Sᶜ : Set V),
      (G.induce Sᶜ).Adj u v ↔
        (H.primalGraph.induce V(H)).Adj
          ⟨u.1, by rw [hV_eq]; exact u.2⟩
          ⟨v.1, by rw [hV_eq]; exact v.2⟩ := by
    intro u v
    rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj, Hypergraph.primalGraph_adj]
    constructor
    · intro huv
      have hne : u.1 ≠ v.1 := G.ne_of_adj huv
      refine ⟨hne, {u.1, v.1}, ?_, Or.inl rfl, Or.inr rfl⟩
      rw [hypergraphDelete_edgeSet]
      refine ⟨⟨u.1, v.1, hne, huv, rfl⟩, Set.disjoint_left.mpr ?_⟩
      rintro w (rfl | rfl)
      · exact u.2
      · exact v.2
    · rintro ⟨hne, e, heH, hu, hv⟩
      rw [hypergraphDelete_edgeSet] at heH
      obtain ⟨⟨a, b, _, hab, rfl⟩, _⟩ := heH
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with hua | hub <;> rcases hv with hva | hvb
      · exact absurd (hua.trans hva.symm) hne
      · rw [hua, hvb]; exact hab
      · rw [hub, hva]; exact hab.symm
      · exact absurd (hub.trans hvb.symm) hne
  have hreach_iff : ∀ u v : ↥(Sᶜ : Set V),
      (G.induce Sᶜ).Reachable u v ↔ H.VertReachable u.1 v.1 := by
    intro u v
    rw [← Hypergraph.primalGraph_induce_reachable_iff (H := H)
      (u := ⟨u.1, by rw [hV_eq]; exact u.2⟩) (v := ⟨v.1, by rw [hV_eq]; exact v.2⟩)]
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ _ _ h _ ih => exact (SimpleGraph.Adj.reachable ((hadj_iff _ _).mp h)).trans ih
    · rintro ⟨p⟩
      have key : ∀ {a b : V(H)}, (H.primalGraph.induce V(H)).Walk a b →
          ∀ {u' v' : ↥(Sᶜ : Set V)}, a.1 = u'.1 → b.1 = v'.1 →
          (G.induce Sᶜ).Reachable u' v' := by
        intro a b q
        induction q with
        | nil =>
          intro u' v' ha hb
          have : u' = v' := Subtype.ext (ha.symm.trans hb)
          subst this; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          intro u' v' ha hb
          have hyS : y.1 ∈ Sᶜ := hV_eq ▸ y.2
          have hstep : (G.induce Sᶜ).Adj u' ⟨y.1, hyS⟩ := by
            refine (hadj_iff u' ⟨y.1, hyS⟩).mpr ?_
            rw [SimpleGraph.induce_adj] at hxy ⊢
            exact ha ▸ hxy
          exact (SimpleGraph.Adj.reachable hstep).trans (ih rfl hb)
      exact key p rfl rfl
  let eqv : (G.induce Sᶜ).ConnectedComponent ≃ H.components :=
    { toFun := fun C ↦ C.liftOn (fun u ↦ ⟨H.componentOf u.1,
        H.componentOf_mem_components (by rw [hV_eq]; exact u.2)⟩) fun u v huv ↦
        Subtype.ext ((H.componentOf_eq_componentOf_iff (by rw [hV_eq]; exact u.2)).mpr
          ((hreach_iff u v).mp huv))
      invFun := fun ⟨D, hD⟩ ↦ (G.induce Sᶜ).connectedComponentMk
        ⟨(H.nonempty_of_mem_components hD).some,
          hV_eq ▸ H.subset_vertexSet_of_mem_components hD
            (H.nonempty_of_mem_components hD).some_mem⟩
      left_inv := fun C ↦ C.ind fun u ↦ by
        change (G.induce Sᶜ).connectedComponentMk _ = (G.induce Sᶜ).connectedComponentMk u
        symm; apply SimpleGraph.ConnectedComponent.sound
        have hmem := (H.nonempty_of_mem_components
          (H.componentOf_mem_components (by rw [hV_eq]; exact u.2))).some_mem
        rw [H.mem_componentOf_iff] at hmem
        exact (hreach_iff u _).mpr hmem
      right_inv := fun ⟨D, hD⟩ ↦ Subtype.ext
        (H.componentOf_eq_of_mem_components hD (H.nonempty_of_mem_components hD).some_mem) }
  rw [Hypergraph.componentCount_def, SimpleGraph.componentsCard_def, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr eqv).symm

/-- Enomoto–Jackson–Katerinis–Saito (1985) Corollary (`arXiv:2304.14172v3`, `arxiv.tex:202-203`):
for any integer `k ≥ 1`, every finite `k`-tough simple graph `G` has a `k`-factor if `k * |V|` is
even and `|V| ≥
  k + 1`. Deduced from Corollary 1.2 via `thm2_k_factor_in_hypergraph_simple_of_isLinear`. -/
theorem thm1_k_factor_in_graph [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (htough : G.IsTough k) (heven : Even (k * Nat.card V)) (hVcard : k + 1 ≤ Nat.card V) :
    ∃ F : SimpleGraph V, G.IsKFactor F k := by
  let H := simpleGraphToHypergraph G
  have hVH : V(H) = Set.univ := rfl
  have hVH_fin : V(H).Finite := Set.finite_univ
  have hVH_nc : V(H).ncard = Nat.card V := by rw [hVH, Set.ncard_univ]
  have hHtough : IsHypergraphTough H k := by
    rw [isHypergraphTough_iff]
    intro S _ hcomp
    rw [simpleGraphToHypergraph_componentCount_delete, SimpleGraph.componentsCard_def] at hcomp ⊢
    exact (SimpleGraph.isTough_iff.mp htough) S hcomp
  have hsimple := thm2_k_factor_in_hypergraph_simple_of_isLinear
    hVH_fin (simpleGraphToHypergraph_isLinear G) hk hHtough
    (hVH_nc.symm ▸ heven) (hVH_nc.symm ▸ hVcard)
  rw [hasSimpleBergeKFactor_iff] at hsimple
  obtain ⟨F₀, hF₀deg, hcb⟩ := hsimple
  rw [containsSimpleBerge_iff] at hcb
  obtain ⟨φe, hφe⟩ := hcb
  let eV : V ≃ V(H) := ⟨fun v ↦ ⟨v, Set.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let F : SimpleGraph V := F₀.map eV.symm.toEmbedding
  refine ⟨F, SimpleGraph.isKFactor_iff.mpr ⟨fun u v huv ↦ ?_, fun v ↦ ?_⟩⟩
  · rcases huv with ⟨_, u', v', hu'v', hu_eq, hv_eq⟩
    have he_mem : s(u', v') ∈ F₀.edgeSet := hu'v'
    obtain ⟨a, b, _, hab_adj, heq⟩ := (φe ⟨s(u', v'), he_mem⟩).2
    have hu_in : u'.1 ∈ ({a, b} : Set V) :=
      heq ▸ hφe ⟨s(u', v'), he_mem⟩ u' (by simp)
    have hv_in : v'.1 ∈ ({a, b} : Set V) :=
      heq ▸ hφe ⟨s(u', v'), he_mem⟩ v' (by simp)
    have hune : u'.1 ≠ v'.1 := fun h ↦ F₀.ne_of_adj hu'v' (Subtype.ext h)
    have hue : u'.1 = u := by simpa [eV] using hu_eq
    have hve : v'.1 = v := by simpa [eV] using hv_eq
    rcases hu_in with hua | hub <;> rcases hv_in with hva | hvb
    · exact absurd (hua.trans hva.symm) hune
    · rw [← hue, ← hve, hua, hvb]; exact hab_adj
    · rw [← hue, ← hve, hub, hva]; exact hab_adj.symm
    · exact absurd (hub.trans hvb.symm) hune
  · have hmap := F₀.neighborSet_map eV.symm.toEmbedding (eV v)
    have hv : eV.symm (eV v) = v := eV.symm_apply_apply v
    have hF : F.neighborSet v = eV.symm.toEmbedding '' F₀.neighborSet (eV v) := by
      simpa [F, hv] using hmap
    rw [hF, eV.symm.toEmbedding.injective.encard_image, hF₀deg (eV v)]

end MainTheorems

end Papers.arxiv_2304_14172
