module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Ramakrishnan K O, Biju K,
   "Distance Matrices for Conjugate Skew Gain Graphs", arXiv:2307.05718,
   https://arxiv.org/abs/2307.05718v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05718.DistanceCompatibility
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Paths

/-!
# Block Decomposition of Distance Compatibility

This module formalizes the block-level characterization of distance compatibility for conjugate
skew gain graphs (`arXiv:2307.05718v1`, Section 3, Theorem 3.3) using the canonical block and
block--cut forest theory of simple graphs:

1. **Block convexity and induced metrics**:
   - `Papers.arxiv_2307_05718.IsBlock.mem_support_of_isPath`: every simple path between two
     vertices of a block `B` stays inside `B` (via ear-addition cut-vertex freedom and block
     maximality).
   - `Papers.arxiv_2307_05718.IsBlock.dist_induce_eq`: distances in `G.induce B` agree with
     distances in `G`.
   - `Papers.arxiv_2307_05718.IsBlock.isDistCompat_induce`: restricting a distance-compatible
     gain function to any block preserves distance compatibility.
2. **Block characterization of distance compatibility**:
   - `Papers.arxiv_2307_05718.IsConjSkewGain.isDistCompat_iff_forall_isBlock`: a finite
     conjugate skew gain graph `(G, φ)` is distance compatible if and only if its restriction to
     every block `B` of `G` is distance compatible. The formalization removes the source
     connectedness hypothesis and establishes the equivalence for all finite simple graphs via
     strong induction on shortest-path length and cut-vertex separation in `G.blockCutGraph`.
3. **Multi-block non-vacuity witnesses (`diamondPendantGraph` on `Fin 5`)**:
   - `Papers.arxiv_2307_05718.diamondPendantGraph` attaches a pendant edge `{3, 4}` to the
     4-vertex diamond `{0, 1, 2, 3}`, yielding exactly two blocks (`{0, 1, 2, 3}` and `{3, 4}`)
     meeting at the cut vertex `3`.
   - `Papers.arxiv_2307_05718.witnessDiamondPendant`: a non-unit, non-real, unbalanced conjugate
     skew gain that is non-trivially distance compatible on the diamond block (having two distinct
     shortest paths `1 → 0 → 3` and `1 → 2 → 3` of equal gain `1 + i`) and on the pendant bridge
     block, hence globally distance compatible by the block characterization.
   - `Papers.arxiv_2307_05718.witnessDiamondPendantUncompat`: changing the `{0, 3}` gain breaks
     block distance compatibility on `{0, 1, 2, 3}` and hence global distance compatibility.

## Main declarations

* `Papers.arxiv_2307_05718.IsBlock.mem_support_of_isPath`
* `Papers.arxiv_2307_05718.IsBlock.dist_induce_eq`
* `Papers.arxiv_2307_05718.IsBlock.isDistCompat_induce`
* `Papers.arxiv_2307_05718.IsConjSkewGain.isDistCompat_iff_forall_isBlock`
* `Papers.arxiv_2307_05718.diamondPendantGraph`,
  `Papers.arxiv_2307_05718.isBlock_diamondPendantGraph_diamond`,
  `Papers.arxiv_2307_05718.isBlock_diamondPendantGraph_pendant`,
  `Papers.arxiv_2307_05718.eq_diamond_or_pendant_of_isBlock_diamondPendantGraph`,
  `Papers.arxiv_2307_05718.witnessDiamondPendant`,
  `Papers.arxiv_2307_05718.isDistCompat_witnessDiamondPendant`,
  `Papers.arxiv_2307_05718.witnessDiamondPendantUncompat`,
  `Papers.arxiv_2307_05718.not_isDistCompat_witnessDiamondPendantUncompat`

## Source correspondence

* `arXiv:2307.05718v1`, Section 3, Theorem 3.3 (block characterization of distance compatibility):
  `Papers.arxiv_2307_05718.IsConjSkewGain.isDistCompat_iff_forall_isBlock`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_05718

open SimpleGraph

/-! ### Block Convexity, Induced Distances, and Restriction -/

section Blocks

variable {V : Type*}

/-- Every vertex on a simple path whose endpoints lie in a block `B` belongs to `B`. -/
theorem IsBlock.mem_support_of_isPath {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hu : u ∈ B) (hv : v ∈ B) :
    ∀ x ∈ p.support, x ∈ B := by
  let C : Set V := B ∪ {y | y ∈ p.support}
  have hconn : (G.induce C).Connected :=
    induce_union_connected hB.connected.preconnected p.connected_induce_support.preconnected
      ⟨u, hu, p.start_mem_support⟩
  have hcut : ∀ x, ¬(G.induce C).IsCutVertex x :=
    hp.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex hu hv
  have hBC : B = C := hB.eq_of_subset hconn hcut Set.subset_union_left
  intro x hx
  rw [hBC]
  exact Or.inr hx

/-- Induced distance inside a block `B` agrees with graph distance in `G`. -/
theorem IsBlock.dist_induce_eq {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    (G.induce B).dist ⟨u, hu⟩ ⟨v, hv⟩ = G.dist u v := by
  have hreachB : (G.induce B).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := hB.connected ⟨u, hu⟩ ⟨v, hv⟩
  have hreachG : G.Reachable u v := hreachB.map (Embedding.induce B).toHom
  refine le_antisymm ?_ ((Embedding.induce B).toHom.dist_le hreachB)
  obtain ⟨p, hp, hplen⟩ := hreachG.exists_path_of_dist
  have hpB : ∀ x ∈ p.support, x ∈ B := IsBlock.mem_support_of_isPath hB hp hu hv
  have hle : (G.induce B).dist ⟨u, hu⟩ ⟨v, hv⟩ ≤ (p.induce B hpB).length :=
    dist_le (p.induce B hpB)
  have hlen : (p.induce B hpB).length = p.length :=
    (Walk.length_map (Embedding.induce B).toHom (p.induce B hpB)).symm.trans
      (congrArg Walk.length (Walk.map_induce p hpB))
  omega

private lemma isShortestPath_induce_of_isBlock {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) {p : G.Walk u v} (hp : IsShortestPath G p) :
    IsShortestPath (G.induce B)
      (p.induce B (IsBlock.mem_support_of_isPath hB hp.1 hu hv)) := by
  have hp_path : p.IsPath := (isShortestPath_iff.mp hp).1
  have hp_len : p.length = G.dist u v := (isShortestPath_iff.mp hp).2
  have hpB : ∀ x ∈ p.support, x ∈ B := IsBlock.mem_support_of_isPath hB hp_path hu hv
  refine isShortestPath_iff.mpr ⟨Walk.IsPath.of_map (f := (Embedding.induce B).toHom) ?_, ?_⟩
  · rw [Walk.map_induce]
    exact hp_path
  · calc
      (p.induce B hpB).length
          = ((p.induce B hpB).map (Embedding.induce B).toHom).length :=
            (Walk.length_map _ _).symm
      _ = p.length := congrArg Walk.length (Walk.map_induce p hpB)
      _ = G.dist u v := hp_len
      _ = (G.induce B).dist ⟨u, hu⟩ ⟨v, hv⟩ := (IsBlock.dist_induce_eq hB hu hv).symm

private lemma isShortestPath_map_induce_of_isBlock {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) {u v : B} {p : (G.induce B).Walk u v}
    (hp : IsShortestPath (G.induce B) p) :
    IsShortestPath G (p.map (Embedding.induce B).toHom) := by
  have hp_path : p.IsPath := (isShortestPath_iff.mp hp).1
  have hp_len : p.length = (G.induce B).dist u v := (isShortestPath_iff.mp hp).2
  refine isShortestPath_iff.mpr ⟨hp_path.map Subtype.val_injective, ?_⟩
  rw [Walk.length_map, hp_len, IsBlock.dist_induce_eq hB u.2 v.2]
  rfl

/-- Restricting a distance-compatible dart function to a block preserves distance compatibility on
the induced subgraph. -/
theorem IsBlock.isDistCompat_induce {G : SimpleGraph V} {φ : G.Dart → ℂ} {B : Set V}
    (hB : G.IsBlock B) (hcomp : IsDistCompat G φ) :
    IsDistCompat (G.induce B) (conjSkewPullback (Embedding.induce B).toHom φ) := by
  rw [isDistCompat_def] at hcomp ⊢
  intro u v huv
  have hcompat := hcomp (u : V) (v : V) (Subtype.coe_ne_coe.mpr huv)
  rw [areDistCompat_def, areArgDistCompat_def, areModDistCompat_def] at hcompat ⊢
  refine ⟨fun p q hp hq ↦ ?_, fun p q hp hq ↦ ?_⟩
  · rw [← walkGain_map (Embedding.induce B).toHom φ p,
      ← walkGain_map (Embedding.induce B).toHom φ q]
    exact hcompat.1 _ _ (isShortestPath_map_induce_of_isBlock hB hp)
      (isShortestPath_map_induce_of_isBlock hB hq)
  · rw [← walkGain_map (Embedding.induce B).toHom φ p,
      ← walkGain_map (Embedding.induce B).toHom φ q]
    exact hcompat.2 _ _ (isShortestPath_map_induce_of_isBlock hB hp)
      (isShortestPath_map_induce_of_isBlock hB hq)

end Blocks

/-! ### Block Characterization of Distance Compatibility -/

section Theorem3_3

variable {V : Type*}

private lemma walkGain_eq_of_forall_isBlock {G : SimpleGraph V} [Finite V] {φ : G.Dart → ℂ}
    (hφ : G.IsConjSkewGain φ)
    (hall : ∀ B : Set V, G.IsBlock B →
      IsDistCompat (G.induce B) (conjSkewPullback (Embedding.induce B).toHom φ)) :
    ∀ (n : ℕ) (u v : V) (p q : G.Walk u v),
      IsShortestPath G p → IsShortestPath G q → p.length = n →
        walkGain φ p = walkGain φ q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro u v p q hp hq hpn
    by_cases huv : u = v
    · subst huv
      have hp0 : p.length = 0 := by simpa using hp.2
      have hq0 : q.length = 0 := by simpa using hq.2
      rw [Walk.eq_of_length_le_one (p := p) (q := q) (by omega) (by omega)]
    · by_cases hsame : ∃ B : Set V, G.IsBlock B ∧ u ∈ B ∧ v ∈ B
      · obtain ⟨B, hB, huB, hvB⟩ := hsame
        let f : G.induce B →g G := (Embedding.induce B).toHom
        have hp' := isShortestPath_induce_of_isBlock hB huB hvB hp
        have hq' := isShortestPath_induce_of_isBlock hB huB hvB hq
        have hcompat := (IsConjSkewGain.areDistCompat_iff_walkGain_eq
          (hφ.conjSkewPullback f)).mp ((hall B hB).areDistCompat ⟨u, huB⟩ ⟨v, hvB⟩)
          _ _ hp' hq'
        simpa [f, walkGain_induce] using hcompat
      · push Not at hsame
        cases p with
        | nil => exact (huv rfl).elim
        | @cons _ x _ hadj p_tail =>
          obtain ⟨B, hB, huxB⟩ := hadj.exists_isBlock_superset_pair
          have huB : u ∈ B := huxB (by simp)
          have hxB : x ∈ B := huxB (by simp)
          obtain ⟨C, hC, hvC⟩ := G.exists_isBlock_mem v
          have hvB : v ∉ B := hsame B hB huB
          have hBC : B ≠ C := fun h ↦ hvB (h ▸ hvC)
          have hBC_ne : (Sum.inl ⟨B, hB⟩ : G.BlockCutVertex) ≠ Sum.inl ⟨C, hC⟩ := by
            intro h
            exact hBC (congrArg Subtype.val (Sum.inl.inj h))
          have hreach : G.blockCutGraph.Reachable (.inl ⟨B, hB⟩) (.inl ⟨C, hC⟩) :=
            (Walk.cons hadj p_tail).reachable.blockCutGraph_reachable_block_block
              ⟨B, hB⟩ ⟨C, hC⟩ huB hvC
          obtain ⟨π₀⟩ := hreach
          obtain ⟨π, hπ_path⟩ :
              ∃ π : G.blockCutGraph.Walk (.inl ⟨B, hB⟩) (.inl ⟨C, hC⟩), π.IsPath :=
            ⟨π₀.bypass, π₀.bypass_isPath⟩
          match π, hπ_path with
          | .nil, _ => exact (hBC_ne rfl).elim
          | .cons hπ π_tail, hπ_path =>
            rename_i y
            rcases y with D | c
            · exact (G.not_blockCutGraph_adj_block_block ⟨B, hB⟩ D hπ).elim
            · have hcB : (c : V) ∈ B := (G.blockCutGraph_adj_block_cutVertex ⟨B, hB⟩ c).1 hπ
              have hπ_tail_path : (.inl ⟨B, hB⟩ : G.BlockCutVertex) ∉ π_tail.support :=
                ((Walk.cons_isPath_iff _ _).mp hπ_path).2
              have hbridge : G.blockCutGraph.IsBridge s(.inr c, .inl ⟨B, hB⟩) :=
                isAcyclic_iff_forall_adj_isBridge.mp blockCutGraph_isAcyclic hπ.symm
              have h_every_bc : ∀ w : G.blockCutGraph.Walk (.inl ⟨B, hB⟩) (.inl ⟨C, hC⟩),
                  (.inr c : G.BlockCutVertex) ∈ w.support := by
                intro w
                have hmem := isBridge_iff_forall_walk_mem_edges.mp hbridge
                  (π_tail.append w.reverse)
                rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse,
                  Sym2.eq_swap] at hmem
                rcases hmem with hmem | hmem
                · exact absurd (Walk.fst_mem_support_of_mem_edges _ hmem) hπ_tail_path
                · exact Walk.snd_mem_support_of_mem_edges _ hmem
              have hvc : v ≠ (c : V) := fun h ↦ hvB (h ▸ hcB)
              have huc : u ≠ (c : V) := by
                intro huc_eq
                have hxc : x ≠ (c : V) := fun h ↦ hadj.ne (huc_eq.trans h.symm)
                have hc_tail : (c : V) ∈ p_tail.support :=
                  (CutVertex.forall_mem_support_iff_blockCutGraph c ⟨B, hB⟩ ⟨C, hC⟩
                    hxB hvC hxc hvc).mpr h_every_bc p_tail
                have hu_tail : u ∈ p_tail.support := huc_eq ▸ hc_tail
                exact ((Walk.cons_isPath_iff _ _).mp hp.1).2 hu_tail
              have hall_uv : ∀ r : G.Walk u v, (c : V) ∈ r.support :=
                (CutVertex.forall_mem_support_iff_blockCutGraph c ⟨B, hB⟩ ⟨C, hC⟩
                  huB hvC huc hvc).mpr h_every_bc
              have hcp : (c : V) ∈ (Walk.cons hadj p_tail).support := hall_uv _
              have hcq : (c : V) ∈ q.support := hall_uv q
              let p₁ := (Walk.cons hadj p_tail).takeUntil (c : V) hcp
              let p₂ := (Walk.cons hadj p_tail).dropUntil (c : V) hcp
              let q₁ := q.takeUntil (c : V) hcq
              let q₂ := q.dropUntil (c : V) hcq
              have hp₁ : IsShortestPath G p₁ :=
                ⟨hp.1.takeUntil hcp,
                  length_eq_dist_of_subwalk hp.2 (Walk.isSubwalk_takeUntil _ hcp)⟩
              have hp₂ : IsShortestPath G p₂ :=
                ⟨hp.1.dropUntil hcp,
                  length_eq_dist_of_subwalk hp.2 (Walk.isSubwalk_dropUntil _ hcp)⟩
              have hq₁ : IsShortestPath G q₁ :=
                ⟨hq.1.takeUntil hcq,
                  length_eq_dist_of_subwalk hq.2 (Walk.isSubwalk_takeUntil _ hcq)⟩
              have hq₂ : IsShortestPath G q₂ :=
                ⟨hq.1.dropUntil hcq,
                  length_eq_dist_of_subwalk hq.2 (Walk.isSubwalk_dropUntil _ hcq)⟩
              have hp₁_lt : p₁.length < n := by
                rw [← hpn]
                exact Walk.length_takeUntil_lt_length hcp hvc.symm
              have hp₂_lt : p₂.length < n := by
                rw [← hpn]
                exact Walk.length_dropUntil_lt_length hcp huc.symm
              have h1 : walkGain φ p₁ = walkGain φ q₁ :=
                ih p₁.length hp₁_lt u (c : V) p₁ q₁ hp₁ hq₁ rfl
              have h2 : walkGain φ p₂ = walkGain φ q₂ :=
                ih p₂.length hp₂_lt (c : V) v p₂ q₂ hp₂ hq₂ rfl
              calc
                walkGain φ (Walk.cons hadj p_tail)
                    = walkGain φ (p₁.append p₂) := by rw [Walk.take_spec]
                _ = walkGain φ p₁ * walkGain φ p₂ := walkGain_append φ p₁ p₂
                _ = walkGain φ q₁ * walkGain φ q₂ := by rw [h1, h2]
                _ = walkGain φ (q₁.append q₂) := (walkGain_append φ q₁ q₂).symm
                _ = walkGain φ q := by rw [Walk.take_spec]

/-- A finite conjugate skew gain graph `(G, φ)` is distance compatible if and only if its
restriction to every block `B` of `G` is distance compatible (generalizing the connected setting
without requiring `G.Connected`). -/
theorem IsConjSkewGain.isDistCompat_iff_forall_isBlock {G : SimpleGraph V} [Finite V]
    {φ : G.Dart → ℂ} (hφ : G.IsConjSkewGain φ) :
    IsDistCompat G φ ↔
      ∀ B : Set V, G.IsBlock B →
        IsDistCompat (G.induce B) (SimpleGraph.conjSkewPullback (Embedding.induce B).toHom φ) := by
  refine ⟨fun hcomp B hB ↦ IsBlock.isDistCompat_induce hB hcomp, fun hall ↦ ?_⟩
  exact (IsConjSkewGain.isDistCompat_iff_walkGain_eq hφ).mpr fun u v p q hp hq ↦
    walkGain_eq_of_forall_isBlock hφ hall p.length u v p q hp hq rfl

end Theorem3_3

/-! ### Concrete Multi-Block Non-Vacuity Witnesses -/

section Witnesses

/-- A 5-vertex simple graph obtained by attaching a pendant edge `{3, 4}` to the 4-vertex diamond
graph on `{0, 1, 2, 3}` (missing edge `{1, 3}`). Its two blocks are `{0, 1, 2, 3}` and
`{3, 4}`, sharing cut vertex `3`. -/
def diamondPendantGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    u ≠ v ∧
      ((u.val ≤ 3 ∧ v.val ≤ 3 ∧ ¬((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance on `diamondPendantGraph`. -/
instance instDecidableRelDiamondPendantGraphAdj : DecidableRel diamondPendantGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `diamondPendantGraph` is connected. -/
theorem connected_diamondPendantGraph : diamondPendantGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0 : ∀ x : Fin 5, diamondPendantGraph.Reachable x 0 := fun x ↦ by
    fin_cases x
    · rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : diamondPendantGraph.Adj 4 3)).trans
        (Adj.reachable (by decide : diamondPendantGraph.Adj 3 0))
  exact (h0 u).trans (h0 v).symm

private lemma diamondPendantGraph_not_isIsolated (v : Fin 5) :
    ¬diamondPendantGraph.IsIsolated v := by
  intro hiso
  fin_cases v
  · exact hiso 1 (by decide)
  · exact hiso 0 (by decide)
  · exact hiso 0 (by decide)
  · exact hiso 0 (by decide)
  · exact hiso 3 (by decide)

private lemma mem_edges_three_four_of_walk_four {a : Fin 5} (ha : a ≠ 4)
    (p : diamondPendantGraph.Walk a 4) : s(3, 4) ∈ p.edges := by
  have aux : ∀ {u v : Fin 5} (q : diamondPendantGraph.Walk u v),
      u ≠ 4 → v = 4 → s(3, 4) ∈ q.edges := by
    intro u v q hu hv
    induction q with
    | nil => exact absurd hv hu
    | @cons x y z h r ih =>
      by_cases hy : y = 4
      · subst hy
        have hx3 : x = 3 := by fin_cases x <;> simp_all [diamondPendantGraph]
        subst hx3
        exact List.Mem.head _
      · exact List.Mem.tail _ (ih hy hv)
  exact aux p ha rfl

private lemma three_mem_support_of_walk_four {a : Fin 5} (ha : a ≠ 4)
    (p : diamondPendantGraph.Walk a 4) : 3 ∈ p.support :=
  Walk.fst_mem_support_of_mem_edges p (mem_edges_three_four_of_walk_four ha p)

/-- The edge `s(3, 4)` is a bridge in `diamondPendantGraph`. -/
theorem isBridge_diamondPendantGraph_pendant :
    diamondPendantGraph.IsBridge s(3, 4) := by
  rw [isBridge_iff_forall_walk_mem_edges]
  exact fun p ↦ mem_edges_three_four_of_walk_four (by decide) p

/-- The pendant pair `{3, 4}` is a block of `diamondPendantGraph`. -/
theorem isBlock_diamondPendantGraph_pendant :
    diamondPendantGraph.IsBlock ({3, 4} : Set (Fin 5)) :=
  isBridge_diamondPendantGraph_pendant.isBlock_pair (by decide)

/-- The 4-vertex diamond `{0, 1, 2, 3}` is a block of `diamondPendantGraph`. -/
theorem isBlock_diamondPendantGraph_diamond :
    diamondPendantGraph.IsBlock ({0, 1, 2, 3} : Set (Fin 5)) := by
  let B : Set (Fin 5) := {0, 1, 2, 3}
  rw [isBlock_iff]
  have hconn : (diamondPendantGraph.induce B).Connected := by
    refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    have h0 : ∀ x : B, (diamondPendantGraph.induce B).Reachable x ⟨0, by simp [B]⟩ := fun x ↦ by
      rcases x with ⟨x, hx⟩
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact (induce_adj.mpr (by decide : diamondPendantGraph.Adj 1 0)).reachable
      · exact (induce_adj.mpr (by decide : diamondPendantGraph.Adj 2 0)).reachable
      · exact (induce_adj.mpr (by decide : diamondPendantGraph.Adj 3 0)).reachable
    exact (h0 ⟨a, ha⟩).trans (h0 ⟨b, hb⟩).symm
  have hcut : ∀ v : B, ¬(diamondPendantGraph.induce B).IsCutVertex v := by
    apply not_isCutVertex_induce_of_exists_walk
    intro x hx a ha b hb hax hbx
    by_cases hx0 : x = 0
    · subst hx0
      have ha123 : a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp_all [B]
      have hb123 : b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> simp_all [B]
      have h2 : ∀ z : Fin 5, (z = 1 ∨ z = 2 ∨ z = 3) →
          ∃ q : diamondPendantGraph.Walk z 2,
            ∀ y ∈ q.support, y ∈ B ∧ y ≠ 0 := fun z hz ↦ by
        rcases hz with rfl | rfl | rfl
        · exact ⟨(by decide : diamondPendantGraph.Adj 1 2).toWalk, by simp [B]⟩
        · exact ⟨Walk.nil, by simp [B]⟩
        · exact ⟨(by decide : diamondPendantGraph.Adj 3 2).toWalk, by simp [B]⟩
      obtain ⟨qa, hqa⟩ := h2 a ha123
      obtain ⟨qb, hqb⟩ := h2 b hb123
      refine ⟨qa.append qb.reverse, fun y hy ↦ ?_⟩
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
      rcases hy with hy | hy
      · exact hqa y hy
      · exact hqb y hy
    · have hadj_zero : ∀ z ∈ B, z ≠ x →
          ∃ q : diamondPendantGraph.Walk z 0,
            ∀ y ∈ q.support, y ∈ B ∧ y ≠ x := fun z hz hzx ↦ by
        simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨Walk.nil, by simp [B, hzx]⟩
        · exact ⟨(by decide : diamondPendantGraph.Adj 1 0).toWalk, by
            simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false]
            rintro y (rfl | rfl)
            · exact ⟨by simp [B], hzx⟩
            · exact ⟨by simp [B], Ne.symm hx0⟩⟩
        · exact ⟨(by decide : diamondPendantGraph.Adj 2 0).toWalk, by
            simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false]
            rintro y (rfl | rfl)
            · exact ⟨by simp [B], hzx⟩
            · exact ⟨by simp [B], Ne.symm hx0⟩⟩
        · exact ⟨(by decide : diamondPendantGraph.Adj 3 0).toWalk, by
            simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false]
            rintro y (rfl | rfl)
            · exact ⟨by simp [B], hzx⟩
            · exact ⟨by simp [B], Ne.symm hx0⟩⟩
      obtain ⟨qa, hqa⟩ := hadj_zero a ha hax
      obtain ⟨qb, hqb⟩ := hadj_zero b hb hbx
      refine ⟨qa.append qb.reverse, fun y hy ↦ ?_⟩
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
      rcases hy with hy | hy
      · exact hqa y hy
      · exact hqb y hy
  refine ⟨hconn, hcut, fun C hCconn hCcut hBC ↦ Set.Subset.antisymm hBC fun y hyC ↦ ?_⟩
  by_contra hyB
  have hy4 : y = 4 := by fin_cases y <;> simp_all [B]
  subst hy4
  have h0C : (0 : Fin 5) ∈ C := hBC (by simp)
  have h3C : (3 : Fin 5) ∈ C := hBC (by simp)
  refine hCcut ⟨3, h3C⟩ (isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨⟨0, h0C⟩, ⟨4, hyC⟩, by simp, by simp, hCconn ⟨0, h0C⟩ ⟨4, hyC⟩, fun p ↦ ?_⟩)
  have h3sup : (3 : Fin 5) ∈ (p.map (Embedding.induce C).toHom).support :=
    three_mem_support_of_walk_four (a := (0 : Fin 5)) (by decide)
      (p.map (Embedding.induce C).toHom)
  rw [Walk.support_map, List.mem_map] at h3sup
  obtain ⟨z, hz, hz3⟩ := h3sup
  have hz_eq : z = ⟨3, h3C⟩ := Subtype.ext hz3
  exact hz_eq ▸ hz

/-- Every block of `diamondPendantGraph` is either `{0, 1, 2, 3}` or `{3, 4}`. -/
theorem eq_diamond_or_pendant_of_isBlock_diamondPendantGraph {B : Set (Fin 5)}
    (hB : diamondPendantGraph.IsBlock B) :
    B = ({0, 1, 2, 3} : Set (Fin 5)) ∨ B = ({3, 4} : Set (Fin 5)) := by
  obtain ⟨a, haB⟩ := hB.nonempty
  have hB_nontriv : B.Nontrivial :=
    hB.nontrivial_of_not_isIsolated haB (diamondPendantGraph_not_isIsolated a)
  obtain ⟨b, hbB, hab⟩ := hB_nontriv.exists_ne a
  obtain ⟨w, hwB, hadj⟩ := hB.exists_adj_of_mem_of_ne haB hbB hab.symm
  by_cases ha4 : a = 4
  · subst ha4
    have hw3 : w = 3 := by fin_cases w <;> simp_all [diamondPendantGraph]
    subst hw3
    exact Or.inr (hB.eq_of_adj_mem isBlock_diamondPendantGraph_pendant hadj haB hwB
      (by simp) (by simp))
  · by_cases hw4 : w = 4
    · subst hw4
      have ha3 : a = 3 := by fin_cases a <;> simp_all [diamondPendantGraph]
      subst ha3
      exact Or.inr (hB.eq_of_adj_mem isBlock_diamondPendantGraph_pendant hadj haB hwB
        (by simp) (by simp))
    · have haD : a ∈ ({0, 1, 2, 3} : Set (Fin 5)) := by
        fin_cases a <;> simp_all
      have hwD : w ∈ ({0, 1, 2, 3} : Set (Fin 5)) := by
        fin_cases w <;> simp_all
      exact Or.inl (hB.eq_of_adj_mem isBlock_diamondPendantGraph_diamond hadj haB hwB haD hwD)

/-- The cut vertex `3` witnesses that `diamondPendantGraph` has distinct blocks `{0, 1, 2, 3}` and
`{3, 4}` meeting at `3`. -/
theorem isCutVertex_diamondPendantGraph_three : diamondPendantGraph.IsCutVertex 3 :=
  isBlock_diamondPendantGraph_diamond.isCutVertex_of_ne isBlock_diamondPendantGraph_pendant
    (by
      intro heq
      have h0 : (0 : Fin 5) ∈ ({3, 4} : Set (Fin 5)) := heq ▸ (by simp)
      simp at h0)
    (by simp) (by simp)

private lemma dist_diamondBlock_one_three :
    (diamondPendantGraph.induce ({0, 1, 2, 3} : Set (Fin 5))).dist
      ⟨1, by simp⟩ ⟨3, by simp⟩ = 2 := by
  let H := diamondPendantGraph.induce ({0, 1, 2, 3} : Set (Fin 5))
  let v1 : ↑({0, 1, 2, 3} : Set (Fin 5)) := ⟨1, by simp⟩
  let v0 : ↑({0, 1, 2, 3} : Set (Fin 5)) := ⟨0, by simp⟩
  let v3 : ↑({0, 1, 2, 3} : Set (Fin 5)) := ⟨3, by simp⟩
  have hle : H.dist v1 v3 ≤ 2 := by
    let w : H.Walk v1 v3 :=
      Walk.cons (v := v0) (induce_adj.mpr (by decide : diamondPendantGraph.Adj 1 0))
        (Walk.cons (induce_adj.mpr (by decide : diamondPendantGraph.Adj 0 3)) Walk.nil)
    exact (dist_le w).trans_eq rfl
  have hreach : H.Reachable v1 v3 := isBlock_diamondPendantGraph_diamond.connected v1 v3
  have hne0 : H.dist v1 v3 ≠ 0 :=
    (hreach.pos_dist_of_ne (by simp [v1, v3])).ne'
  have hne1 : H.dist v1 v3 ≠ 1 := by
    intro h1
    have hadj : H.Adj v1 v3 := dist_eq_one_iff_adj.mp h1
    exact (by decide : ¬diamondPendantGraph.Adj 1 3) (induce_adj.mp hadj)
  have hne0 : (diamondPendantGraph.induce ({0, 1, 2, 3} : Set (Fin 5))).dist
      ⟨1, by simp⟩ ⟨3, by simp⟩ ≠ 0 := hne0
  have hne1 : (diamondPendantGraph.induce ({0, 1, 2, 3} : Set (Fin 5))).dist
      ⟨1, by simp⟩ ⟨3, by simp⟩ ≠ 1 := hne1
  have hle : (diamondPendantGraph.induce ({0, 1, 2, 3} : Set (Fin 5))).dist
      ⟨1, by simp⟩ ⟨3, by simp⟩ ≤ 2 := hle
  omega

private lemma isDistCompat_of_pairwise_adj {W : Type*} {H : SimpleGraph W}
    (hadj : ∀ u v : W, u ≠ v → H.Adj u v) (ψ : H.Dart → ℂ) :
    IsDistCompat H ψ := by
  rw [isDistCompat_def]
  intro u v huv
  have hd : H.dist u v = 1 := dist_eq_one_iff_adj.mpr (hadj u v huv)
  rw [areDistCompat_def, areArgDistCompat_def, areModDistCompat_def]
  refine ⟨fun p q hp hq ↦ ?_, fun p q hp hq ↦ ?_⟩
  · have hpq : p = q := Walk.eq_of_length_le_one (hp.2.trans hd).le (hq.2.trans hd).le
    subst hpq
    exact ⟨0, by simp⟩
  · have hpq : p = q := Walk.eq_of_length_le_one (hp.2.trans hd).le (hq.2.trans hd).le
    subst hpq
    rfl

/-- Concrete non-unit, non-real, unbalanced conjugate skew gain on `diamondPendantGraph`:
matching the Figure 1 diamond gain on `{0, 1, 2, 3}` and assigning `3 * i` / `-3 * i` to the
pendant edge `{3, 4}`. -/
def witnessDiamondPendant : diamondPendantGraph.Dart → ℂ := fun d ↦
  match d.fst, d.snd with
  | 1, 2 => 1 + Complex.I
  | 2, 1 => 1 - Complex.I
  | 3, 0 => 1 - Complex.I
  | 0, 3 => 1 + Complex.I
  | 3, 4 => 3 * Complex.I
  | 4, 3 => -3 * Complex.I
  | _, _ => 1

/-- `witnessDiamondPendant` is a conjugate skew gain on `diamondPendantGraph`. -/
theorem isConjSkewGain_witnessDiamondPendant :
    diamondPendantGraph.IsConjSkewGain witnessDiamondPendant := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;> simp [witnessDiamondPendant, Complex.ext_iff]
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;> simp [witnessDiamondPendant, Complex.ext_iff]

/-- `witnessDiamondPendant` is unbalanced on `diamondPendantGraph` (the 3-cycle `0 → 1 → 2 → 0`
has gain `1 + i ≠ ‖1 + i‖`). -/
theorem not_isConjSkewBalanced_witnessDiamondPendant :
    ¬diamondPendantGraph.IsConjSkewBalanced witnessDiamondPendant := by
  intro hbal
  let c : diamondPendantGraph.Walk 0 0 :=
    Walk.cons (by decide : diamondPendantGraph.Adj 0 1)
      (Walk.cons (by decide : diamondPendantGraph.Adj 1 2)
        (Walk.cons (by decide : diamondPendantGraph.Adj 2 0) Walk.nil))
  have hc : c.IsCycle := by
    simp [c, Walk.isCycle_def, Walk.isTrail_def]
  have hgain : walkGain witnessDiamondPendant c = 1 + Complex.I := by
    simp [c, walkGain_cons, witnessDiamondPendant]
  have h := hbal 0 c hc
  rw [hgain] at h
  have him := congrArg Complex.im h
  simp at him

/-- The restriction of `witnessDiamondPendant` to the diamond block `{0, 1, 2, 3}` is distance
compatible. -/
theorem isDistCompat_witnessDiamondPendant_diamond :
    IsDistCompat (diamondPendantGraph.induce ({0, 1, 2, 3} : Set (Fin 5)))
      (conjSkewPullback (Embedding.induce ({0, 1, 2, 3} : Set (Fin 5))).toHom
        witnessDiamondPendant) := by
  let H := diamondPendantGraph.induce ({0, 1, 2, 3} : Set (Fin 5))
  let ψ := conjSkewPullback (Embedding.induce ({0, 1, 2, 3} : Set (Fin 5))).toHom
    witnessDiamondPendant
  have hψ : H.IsConjSkewGain ψ := isConjSkewGain_witnessDiamondPendant.conjSkewPullback _
  refine (IsConjSkewGain.isDistCompat_iff_walkGain_eq hψ).mpr ?_
  intro u v p q hp hq
  by_cases huv : u = v
  · subst huv
    have hp0 : p.length = 0 := by simpa using hp.2
    have hq0 : q.length = 0 := by simpa using hq.2
    rw [Walk.eq_of_length_le_one (p := p) (q := q) (by omega) (by omega)]
  · by_cases hadj : H.Adj u v
    · have hd1 : H.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
      have hp1 : p.length = 1 := hp.2.trans hd1
      have hq1 : q.length = 1 := hq.2.trans hd1
      rw [Walk.eq_of_length_le_one hp1.le hq1.le]
    · have hpair : ((u : Fin 5) = 1 ∧ (v : Fin 5) = 3) ∨
          ((u : Fin 5) = 3 ∧ (v : Fin 5) = 1) := by
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        have hne : u ≠ v := fun h ↦ huv (Subtype.ext h)
        have hnadj : ¬diamondPendantGraph.Adj u v := fun h ↦ hadj (induce_adj.mpr h)
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          simp_all [diamondPendantGraph]
      have hd_uv : H.dist u v = 2 := by
        rcases hpair with ⟨hu1, hv3⟩ | ⟨hu3, hv1⟩
        · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu1
          have hv_eq : v = ⟨3, by simp⟩ := Subtype.ext hv3
          simpa [hu_eq, hv_eq] using dist_diamondBlock_one_three
        · have hu_eq : u = ⟨3, by simp⟩ := Subtype.ext hu3
          have hv_eq : v = ⟨1, by simp⟩ := Subtype.ext hv1
          rw [hu_eq, hv_eq, dist_comm]
          exact dist_diamondBlock_one_three
      have walk_len_two_gain : ∀ {a b : ({0, 1, 2, 3} : Set (Fin 5))}
          (ha : ((a : Fin 5) = 1 ∧ (b : Fin 5) = 3) ∨
            ((a : Fin 5) = 3 ∧ (b : Fin 5) = 1))
          (r : H.Walk a b), r.length = 2 →
          walkGain ψ r = if (a : Fin 5) = 1 then 1 + Complex.I else 1 - Complex.I := by
        intro a b ha r hr
        match r with
        | .nil => simp at hr
        | .cons _ .nil => simp at hr
        | .cons h1 (.cons h2 .nil) =>
          rename_i mid
          rcases mid with ⟨m, hm⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases ha with ⟨ha1, hb3⟩ | ⟨ha3, hb1⟩
          · rcases hm with rfl | rfl | rfl | rfl
            · simp [ψ, ha1, hb3, walkGain_cons, conjSkewPullback_apply, witnessDiamondPendant]
            · exact False.elim (H.ne_of_adj h1 (Subtype.ext (ha1.trans rfl)))
            · simp [ψ, ha1, hb3, walkGain_cons, conjSkewPullback_apply, witnessDiamondPendant]
            · exact False.elim (H.ne_of_adj h2 (Subtype.ext hb3.symm))
          · rcases hm with rfl | rfl | rfl | rfl
            · simp [ψ, ha3, hb1, walkGain_cons, conjSkewPullback_apply, witnessDiamondPendant]
            · exact False.elim (H.ne_of_adj h2 (Subtype.ext hb1.symm))
            · simp [ψ, ha3, hb1, walkGain_cons, conjSkewPullback_apply, witnessDiamondPendant]
            · exact False.elim (H.ne_of_adj h1 (Subtype.ext (ha3.trans rfl)))
        | .cons _ (.cons _ (.cons _ _)) => simp at hr
      rw [walk_len_two_gain hpair p (hp.2.trans hd_uv),
        walk_len_two_gain hpair q (hq.2.trans hd_uv)]

/-- The restriction of `witnessDiamondPendant` to the pendant block `{3, 4}` is distance
compatible. -/
theorem isDistCompat_witnessDiamondPendant_pendant :
    IsDistCompat (diamondPendantGraph.induce ({3, 4} : Set (Fin 5)))
      (conjSkewPullback (Embedding.induce ({3, 4} : Set (Fin 5))).toHom
        witnessDiamondPendant) := by
  refine isDistCompat_of_pairwise_adj (fun u v huv ↦ ?_) _
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · exact induce_adj.mpr (by decide : diamondPendantGraph.Adj 3 4)
  · exact induce_adj.mpr (by decide : diamondPendantGraph.Adj 4 3)
  · exact (huv rfl).elim

/-- Applying the block characterization shows that `(diamondPendantGraph, witnessDiamondPendant)`
is distance compatible. -/
theorem isDistCompat_witnessDiamondPendant :
    IsDistCompat diamondPendantGraph witnessDiamondPendant := by
  refine (IsConjSkewGain.isDistCompat_iff_forall_isBlock
    isConjSkewGain_witnessDiamondPendant).mpr ?_
  intro B hB
  rcases eq_diamond_or_pendant_of_isBlock_diamondPendantGraph hB with rfl | rfl
  · exact isDistCompat_witnessDiamondPendant_diamond
  · exact isDistCompat_witnessDiamondPendant_pendant

/-- Modified conjugate skew gain on `diamondPendantGraph` assigning `2` to `0 ↔ 3`, which breaks
distance compatibility on the diamond block `{0, 1, 2, 3}`. -/
def witnessDiamondPendantUncompat : diamondPendantGraph.Dart → ℂ := fun d ↦
  match d.fst, d.snd with
  | 1, 2 => 1 + Complex.I
  | 2, 1 => 1 - Complex.I
  | 3, 0 => 2
  | 0, 3 => 2
  | 3, 4 => 3 * Complex.I
  | 4, 3 => -3 * Complex.I
  | _, _ => 1

/-- `witnessDiamondPendantUncompat` is a conjugate skew gain on `diamondPendantGraph`. -/
theorem isConjSkewGain_witnessDiamondPendantUncompat :
    diamondPendantGraph.IsConjSkewGain witnessDiamondPendantUncompat := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;> simp [witnessDiamondPendantUncompat, Complex.ext_iff]
  · rcases d with ⟨⟨u, v⟩, _⟩
    fin_cases u <;> fin_cases v <;> simp [witnessDiamondPendantUncompat, Complex.ext_iff]

/-- Negative witness via the block characterization: `witnessDiamondPendantUncompat` fails distance
compatibility on `{0, 1, 2, 3}` (the two shortest paths `1 → 0 → 3` and `1 → 2 → 3` have
unequal gain norms `2` and `‖1 + i‖`) and hence is not distance compatible on
`diamondPendantGraph`. -/
theorem not_isDistCompat_witnessDiamondPendantUncompat :
    ¬IsDistCompat diamondPendantGraph witnessDiamondPendantUncompat := by
  rw [IsConjSkewGain.isDistCompat_iff_forall_isBlock isConjSkewGain_witnessDiamondPendantUncompat]
  intro hall
  have hblock := hall _ isBlock_diamondPendantGraph_diamond
  let H := diamondPendantGraph.induce ({0, 1, 2, 3} : Set (Fin 5))
  let v1 : ↑({0, 1, 2, 3} : Set (Fin 5)) := ⟨1, by simp⟩
  let v0 : ↑({0, 1, 2, 3} : Set (Fin 5)) := ⟨0, by simp⟩
  let v2 : ↑({0, 1, 2, 3} : Set (Fin 5)) := ⟨2, by simp⟩
  let v3 : ↑({0, 1, 2, 3} : Set (Fin 5)) := ⟨3, by simp⟩
  let p : H.Walk v1 v3 :=
    Walk.cons (v := v0) (induce_adj.mpr (by decide : diamondPendantGraph.Adj 1 0))
      (Walk.cons (induce_adj.mpr (by decide : diamondPendantGraph.Adj 0 3)) Walk.nil)
  let q : H.Walk v1 v3 :=
    Walk.cons (v := v2) (induce_adj.mpr (by decide : diamondPendantGraph.Adj 1 2))
      (Walk.cons (induce_adj.mpr (by decide : diamondPendantGraph.Adj 2 3)) Walk.nil)
  have hp : IsShortestPath H p := by
    refine ⟨by simp [p, Walk.isPath_def, v1, v0, v3], ?_⟩
    simpa [p, v1, v3] using dist_diamondBlock_one_three.symm
  have hq : IsShortestPath H q := by
    refine ⟨by simp [q, Walk.isPath_def, v1, v2, v3], ?_⟩
    simpa [q, v1, v3] using dist_diamondBlock_one_three.symm
  have hmod := (hblock v1 v3 (by simp [v1, v3])).2 p q hp hq
  have hp_gain :
      walkGain (conjSkewPullback (Embedding.induce ({0, 1, 2, 3} : Set (Fin 5))).toHom
        witnessDiamondPendantUncompat) p = 2 := by
    simp [p, v1, v0, v3, walkGain_cons, walkGain_nil, conjSkewPullback_apply,
      witnessDiamondPendantUncompat]
  have hq_gain :
      walkGain (conjSkewPullback (Embedding.induce ({0, 1, 2, 3} : Set (Fin 5))).toHom
        witnessDiamondPendantUncompat) q = 1 + Complex.I := by
    simp [q, v1, v2, v3, walkGain_cons, walkGain_nil, conjSkewPullback_apply,
      witnessDiamondPendantUncompat]
  rw [hp_gain, hq_gain] at hmod
  have hsq : ‖(2 : ℂ)‖ ^ 2 = ‖(1 + Complex.I : ℂ)‖ ^ 2 := congrArg (· ^ 2) hmod
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
  norm_num [Complex.normSq_apply] at hsq

end Witnesses

end Papers.arxiv_2307_05718
