module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Mostafa
   Tavakoli, "Graphs whose mixed metric dimension is equal to their order", arXiv:2305.19620,
   https://arxiv.org/abs/2305.19620v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19620.Defs

/-!
# Graphs with Cut Vertices, Block Graphs, and Trees (`arXiv:2305.19620`, §3)

This module formalizes Section 3 of Ali Ghalavand, Sandi Klavžar, and Mostafa
Tavakoli, *Graphs whose mixed metric dimension is equal to their order* (`arXiv:2305.19620`),
analyzing the effect of cut vertices on mixed resolving sets and computing the mixed metric
dimension of block graphs and trees:

1. **Removing cut vertices from mixed resolving sets (`\label{thm:cut}`(i))**: for any simple graph
   `G` (finite or infinite, connected or disconnected), if `W` is a mixed metric generator of `G`
   and `v` is a cut vertex of `G`, then `W \ {v}` remains a mixed metric generator of `G`. On finite
   vertex types, inductively stripping all cut vertices shows that `W \ cutVertexSet G` and
   `Set.univ \ cutVertexSet G` are mixed metric generators of `G`.
2. **Upper bound and equality characterization (`\label{thm:cut}`(ii))**: on any finite vertex type
   `V`, `G.mixedMetricDim ≤ Fintype.card V - cutVertexCount G`, with equality if and only if every
   non-cut vertex `v` (`¬ G.IsCutVertex v`) has a maximal neighbor in `G`. In particular, no graph
   possessing a cut vertex is a max-mdim graph, and combining the equality characterization with
   `SimpleGraph.IsCutVertex.not_hasMaximalNeighbor` recovers `\label{thm:motivation}`.
3. **Block graphs and trees**: for every finite nontrivial block graph `G`,
   `G.mixedMetricDim = Fintype.card V - cutVertexCount G`; specializing to finite nontrivial trees
   identifies the non-cut vertices with the leaves (`G.degree v = 1`) and yields
   `G.mixedMetricDim = {v : V | G.degree v = 1}.ncard`.

## Main declarations

* `Papers.arxiv_2305_19620.isMixedMetricGenerator_diff_singleton_of_isCutVertex`
* `Papers.arxiv_2305_19620.isMixedMetricGenerator_diff_cutVertexSet`
* `Papers.arxiv_2305_19620.isMixedMetricGenerator_compl_cutVertexSet`
* `Papers.arxiv_2305_19620.mixedMetricDim_le_card_sub_cutVertexCount`
* `isMixedMetricGenerator_compl_union_cutVertexSet_of_not_hasMaximalNeighbor`
* `Papers.arxiv_2305_19620.mixedMetricDim_eq_card_sub_cutVertexCount_iff`
* `Papers.arxiv_2305_19620.not_isMaxMdim_of_isCutVertex`
* `Papers.arxiv_2305_19620.isMaxMdim_iff_forall_hasMaximalNeighbor_of_cutVertex_bound`
* `Papers.arxiv_2305_19620.mixedMetricDim_eq_card_sub_cutVertexCount_of_isBlockGraph`
* `Papers.arxiv_2305_19620.IsTree.not_isCutVertex_iff_degree_eq_one`
* `Papers.arxiv_2305_19620.IsTree.mixedMetricDim_eq_leaf_ncard`

## Source correspondence

* `main.tex` (`arXiv:2305.19620`, §3, lines 424–460):
  * Line 428: `not_isMaxMdim_of_isCutVertex`.
  * Lines 430–443, `\label{thm:cut}`(i):
    `isMixedMetricGenerator_diff_singleton_of_isCutVertex`,
    `isMixedMetricGenerator_diff_cutVertexSet`,
    `isMixedMetricGenerator_compl_cutVertexSet`.
  * Lines 434–446, `\label{thm:cut}`(ii):
    `mixedMetricDim_le_card_sub_cutVertexCount`,
    `isMixedMetricGenerator_compl_union_cutVertexSet_of_not_hasMaximalNeighbor`,
    `mixedMetricDim_eq_card_sub_cutVertexCount_iff`,
    `mixedMetricDim_eq_card_sub_cutVertexCount_iff_mem_sdiff`.
  * Line 448: `not_hasMaximalNeighbor_of_isCutVertex`,
    `isMaxMdim_iff_forall_hasMaximalNeighbor_of_cutVertex_bound`.
  * Lines 450–457, `\label{cor:block}`:
    `mixedMetricDim_eq_card_sub_cutVertexCount_of_isBlockGraph`.
  * Line 459: `IsTree.not_isCutVertex_iff_degree_eq_one`,
    `IsTree.mixedMetricDim_eq_leaf_ncard`.

## Formalization Notes

None in this module (`[Nontrivial V]` on block graphs and trees reflects the standard convention
$n(G) \ge 2$, since the $1$-vertex graph $K_1$ has $\mathrm{mdim}(K_1) = 0$, $\zeta(K_1) = 0$, and
zero degree-$1$ leaves).
-/

public section

namespace Papers.arxiv_2305_19620

open SimpleGraph

/-! ### 1. Removing Cut Vertices from Mixed Resolving Sets -/

section CutVertexStripping

variable {V : Type*}

/-- Walk-avoidance relation relative to a vertex `v`: `SameSide G v x y` holds when `x` and `y` are
connected by a walk in `G` whose support avoids `v` (i.e., `x` and `y` lie in the same connected
component of `G - v`). -/
private def SameSide (G : SimpleGraph V) (v x y : V) : Prop :=
  ∃ p : G.Walk x y, v ∉ p.support

private lemma SameSide.symm {G : SimpleGraph V} {v x y : V} (h : SameSide G v x y) :
    SameSide G v y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

private lemma SameSide.trans {G : SimpleGraph V} {v x y z : V} (hxy : SameSide G v x y)
    (hyz : SameSide G v y z) : SameSide G v x z := by
  obtain ⟨p, hp⟩ := hxy
  obtain ⟨q, hq⟩ := hyz
  exact ⟨p.append q, fun hm ↦ ((Walk.mem_support_append_iff p q).mp hm).elim hp hq⟩

/-- If no walk in `G` from `x` to `y` avoids `v`, then every walk from `x` to `y` passes through
`v`, so `G.edist x y = G.edist x v + G.edist v y`. -/
private lemma edist_eq_add_of_not_sameSide {G : SimpleGraph V} {v x y : V}
    (h : ¬ SameSide G v x y) : G.edist x y = G.edist x v + G.edist v y := by
  apply le_antisymm
  · exact SimpleGraph.edist_triangle
  · by_cases htop : G.edist x y = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe hn.symm
      have hv_mem : v ∈ p.support := by_contra fun hnot ↦ h ⟨p, hnot⟩
      classical
      let q₁ := p.takeUntil v hv_mem
      let q₂ := p.dropUntil v hv_mem
      have hlen : q₁.length + q₂.length = n := by
        have hspec := congrArg Walk.length (p.take_spec hv_mem)
        rw [Walk.length_append, hp] at hspec
        exact hspec
      calc
        G.edist x v + G.edist v y ≤ (q₁.length : ℕ∞) + (q₂.length : ℕ∞) :=
          add_le_add (G.edist_le q₁) (G.edist_le q₂)
        _ = ((q₁.length + q₂.length : ℕ) : ℕ∞) := (Nat.cast_add q₁.length q₂.length).symm
        _ = G.edist x y := by rw [hlen, hn]

/-- Along a shortest walk from `v` to `a ≠ v`, the first neighbor `u` of `v` lies in the same
`G - v` component as `a`. -/
private lemma exists_adj_sameSide {G : SimpleGraph V} {v a : V} (hreach : G.Reachable v a)
    (hav : a ≠ v) : ∃ u : V, G.Adj v u ∧ SameSide G v u a := by
  have htop : G.edist v a ≠ ⊤ := by
    obtain ⟨p₀⟩ := hreach
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top p₀.length) (G.edist_le p₀)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe hn.symm
  cases p with
  | nil => exact (hav rfl).elim
  | @cons _ u _ hvu q =>
    refine ⟨u, hvu, q, fun hvq ↦ ?_⟩
    classical
    let r := q.dropUntil v hvq
    have hlen_q : (q.takeUntil v hvq).length + r.length = q.length := by
      have hspec := congrArg Walk.length (q.take_spec hvq)
      rw [Walk.length_append] at hspec
      exact hspec
    have hlt : (r.length : ℕ∞) < G.edist v a := by
      rw [← hn]
      exact Nat.cast_lt.mpr (by simp only [Walk.length_cons] at hp; omega)
    exact (G.edist_le r).not_gt hlt

/-- Every cut vertex `v` of `G` has at least two neighbors `v₁` and `v₂` lying in distinct
components of `G - v`. -/
private lemma exists_two_neighbors_not_sameSide {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) :
    ∃ v₁ v₂ : V, G.Adj v v₁ ∧ G.Adj v v₂ ∧ ¬ SameSide G v v₁ v₂ := by
  obtain ⟨a, b, hav, hbv, ⟨p₀⟩, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  classical
  have hvp₀ : v ∈ p₀.support := hall p₀
  have hra : G.Reachable v a := ⟨(p₀.takeUntil v hvp₀).reverse⟩
  have hrb : G.Reachable v b := ⟨p₀.dropUntil v hvp₀⟩
  obtain ⟨v₁, hv₁, hsa⟩ := exists_adj_sameSide hra hav
  obtain ⟨v₂, hv₂, hsb⟩ := exists_adj_sameSide hrb hbv
  refine ⟨v₁, v₂, hv₁, hv₂, fun h12 ↦ ?_⟩
  obtain ⟨q, hq⟩ := hsa.symm.trans (h12.trans hsb)
  exact hq (hall q)

/-- If `W` is a mixed metric generator of `G` and `G.Adj v u`, then `W \ {v}` contains a vertex `w`
in the same `G - v` component as `u` (at finite distance from `v`), since no vertex outside that
component distinguishes `v` from the edge `s(v, u)`. -/
private lemma exists_mem_diff_sameSide_of_adj {G : SimpleGraph V} {W : Set V}
    (hW : G.IsMixedMetricGenerator W) {v u : V} (hvu : G.Adj v u) :
    ∃ w ∈ W \ {v}, SameSide G v w u ∧ G.edist v w ≠ ⊤ := by
  let e : G.edgeSet := ⟨s(v, u), hvu⟩
  obtain ⟨w, hwW, hdiff⟩ :=
    (G.isMixedMetricGenerator_def W).mp hW (Sum.inl_ne_inr (a := v) (b := e))
  have hwv : w ≠ v := by
    rintro rfl
    exact hdiff (by simp [e])
  have hside : SameSide G v w u := by
    by_contra hns
    have hadd := edist_eq_add_of_not_sameSide (G := G) hns
    have hle : G.edist w v ≤ G.edist w u := by
      rw [hadd]
      exact le_self_add
    exact hdiff (by simp [e, min_eq_left hle])
  have hfin : G.edist v w ≠ ⊤ := by
    obtain ⟨p, _⟩ := hside
    let q : G.Walk v w := Walk.cons hvu p.reverse
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top q.length) (G.edist_le q)
  exact ⟨w, ⟨hwW, hwv⟩, hside, hfin⟩

/-- Triangle inequality for extended element distances across an intermediate vertex `v`. -/
private lemma elemEDist_le_add_edist (G : SimpleGraph V) (v w : V) (z : V ⊕ G.edgeSet) :
    G.elemEDist w z ≤ G.elemEDist v z + G.edist v w := by
  rcases z with x | ⟨s, hs⟩
  · simpa [SimpleGraph.edist_comm, add_comm] using
      (SimpleGraph.edist_triangle : G.edist w x ≤ G.edist w v + G.edist v x)
  · induction s using Sym2.ind with
    | _ p q =>
      simp only [elemEDist_inr, edgeEDist_mk]
      have hp : G.edist w p ≤ G.edist v p + G.edist v w := by
        simpa [SimpleGraph.edist_comm, add_comm] using
          (SimpleGraph.edist_triangle : G.edist w p ≤ G.edist w v + G.edist v p)
      have hq : G.edist w q ≤ G.edist v q + G.edist v w := by
        simpa [SimpleGraph.edist_comm, add_comm] using
          (SimpleGraph.edist_triangle : G.edist w q ≤ G.edist w v + G.edist v q)
      rcases le_total (G.edist v p) (G.edist v q) with hle | hle
      · rw [min_eq_left hle]
        exact (min_le_left _ _).trans hp
      · rw [min_eq_right hle]
        exact (min_le_right _ _).trans hq

/-- Any element `z : V ⊕ G.edgeSet` at positive extended distance from `v` admits a representative
vertex `r ≠ v` such that every vertex `w` separated from `r` by `v` satisfies the exact additive
identity `G.elemEDist w z = G.elemEDist v z + G.edist v w`. -/
private lemma exists_rep_elemEDist_eq_add {G : SimpleGraph V} {v : V} {z : V ⊕ G.edgeSet}
    (hpos : 0 < G.elemEDist v z) :
    ∃ r : V, r ≠ v ∧ ∀ w : V, ¬ SameSide G v w r →
      G.elemEDist w z = G.elemEDist v z + G.edist v w := by
  rcases z with x | ⟨s, hs⟩
  · have hxv : x ≠ v := by
      rintro rfl
      simp at hpos
    refine ⟨x, hxv, fun w hns ↦ ?_⟩
    simp only [elemEDist_inl]
    rw [edist_eq_add_of_not_sameSide hns, SimpleGraph.edist_comm, add_comm]
  · induction s using Sym2.ind with
    | _ p q =>
      have hpq : G.Adj p q := hs
      have hv_notMem : v ∉ s(p, q) := fun hmem ↦
        hpos.ne' ((G.edgeEDist_eq_zero_iff).mpr hmem)
      have hpv : p ≠ v := fun h ↦ hv_notMem (by simp [h])
      have hqv : q ≠ v := fun h ↦ hv_notMem (by simp [h])
      have hpq_side : SameSide G v p q :=
        ⟨Walk.cons hpq .nil, by simp [hpv.symm, hqv.symm]⟩
      refine ⟨p, hpv, fun w hns_p ↦ ?_⟩
      have hns_q : ¬ SameSide G v w q := fun hside_q ↦
        hns_p (hside_q.trans hpq_side.symm)
      have hadd_p : G.edist w p = G.edist v p + G.edist v w := by
        rw [edist_eq_add_of_not_sameSide hns_p, SimpleGraph.edist_comm, add_comm]
      have hadd_q : G.edist w q = G.edist v q + G.edist v w := by
        rw [edist_eq_add_of_not_sameSide hns_q, SimpleGraph.edist_comm, add_comm]
      simp only [elemEDist_inr, edgeEDist_mk, hadd_p, hadd_q]
      rcases le_total (G.edist v p) (G.edist v q) with hle | hle
      · rw [min_eq_left hle, min_eq_left (add_le_add_left hle _)]
      · rw [min_eq_right hle, min_eq_right (add_le_add_left hle _)]

/-- Helper resolving an asymmetric pair `G.elemEDist v b < G.elemEDist v a` using two resolving
witnesses `w₁, w₂ ∈ W \ {v}` on distinct sides of the cut vertex `v`. -/
private lemma resolve_of_elemEDist_lt {G : SimpleGraph V} {W : Set V} {v w₁ w₂ : V}
    (hw₁ : w₁ ∈ W \ {v}) (hw₂ : w₂ ∈ W \ {v})
    (hfin₁ : G.edist v w₁ ≠ ⊤) (hfin₂ : G.edist v w₂ ≠ ⊤)
    (hns₁₂ : ¬ SameSide G v w₁ w₂) {a b : V ⊕ G.edgeSet}
    (hlt : G.elemEDist v b < G.elemEDist v a) :
    ∃ w ∈ W \ {v}, G.elemEDist w a ≠ G.elemEDist w b := by
  have hpos : 0 < G.elemEDist v a := pos_of_gt hlt
  by_cases htop : G.elemEDist v a = ⊤
  · have hwa_top : G.elemEDist w₁ a = ⊤ := by
      by_contra hne_top
      have hle := elemEDist_le_add_edist G w₁ v a
      have hfin₁' : G.edist w₁ v ≠ ⊤ := by rwa [SimpleGraph.edist_comm]
      have hlt_top : G.elemEDist w₁ a + G.edist w₁ v < ⊤ :=
        ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne_top, lt_top_iff_ne_top.mpr hfin₁'⟩
      exact (hle.trans_lt hlt_top).ne htop
    have hwb_lt : G.elemEDist w₁ b < ⊤ :=
      (elemEDist_le_add_edist G v w₁ b).trans_lt
        (ENat.add_lt_top.mpr ⟨htop ▸ hlt, lt_top_iff_ne_top.mpr hfin₁⟩)
    exact ⟨w₁, hw₁, fun hEq ↦ hwb_lt.ne (hEq.symm.trans hwa_top)⟩
  · obtain ⟨r, -, hrep⟩ := exists_rep_elemEDist_eq_add hpos
    have hex_w : ∃ w ∈ W \ {v}, ¬ SameSide G v w r ∧ G.edist v w ≠ ⊤ := by
      by_cases hs₁ : SameSide G v w₁ r
      · exact ⟨w₂, hw₂, fun hs₂ ↦ hns₁₂ (hs₁.trans hs₂.symm), hfin₂⟩
      · exact ⟨w₁, hw₁, hs₁, hfin₁⟩
    obtain ⟨w, hwW, hns_wr, hfin_w⟩ := hex_w
    have hwa : G.elemEDist w a = G.elemEDist v a + G.edist v w := hrep w hns_wr
    have hwb : G.elemEDist w b ≤ G.elemEDist v b + G.edist v w := elemEDist_le_add_edist G v w b
    obtain ⟨na, hna⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
    obtain ⟨nw, hnw⟩ := ENat.ne_top_iff_exists.mp hfin_w
    have hlt_nat : nb < na := by
      rw [← hna, ← hnb] at hlt
      exact Nat.cast_lt.mp hlt
    have hstrict : G.elemEDist w b < G.elemEDist w a := by
      refine hwb.trans_lt ?_
      rw [hwa, ← hna, ← hnb, ← hnw, ← Nat.cast_add, ← Nat.cast_add]
      exact Nat.cast_lt.mpr (by omega)
    exact ⟨w, hwW, hstrict.ne'⟩

/-- Removing a cut vertex `v` from any mixed metric generator `W` of a simple graph `G` yields a
mixed metric generator `W \ {v}` of `G`. -/
theorem isMixedMetricGenerator_diff_singleton_of_isCutVertex {G : SimpleGraph V} {W : Set V}
    {v : V} (hW : G.IsMixedMetricGenerator W) (hv : G.IsCutVertex v) :
    G.IsMixedMetricGenerator (W \ {v}) := by
  obtain ⟨v₁, v₂, hv₁, hv₂, hns₁₂⟩ := exists_two_neighbors_not_sameSide hv
  obtain ⟨w₁, hw₁, hs₁, hfin₁⟩ := exists_mem_diff_sameSide_of_adj hW hv₁
  obtain ⟨w₂, hw₂, hs₂, hfin₂⟩ := exists_mem_diff_sameSide_of_adj hW hv₂
  have hns_w : ¬ SameSide G v w₁ w₂ := fun h12 ↦
    hns₁₂ (hs₁.symm.trans (h12.trans hs₂))
  rw [isMixedMetricGenerator_def]
  intro a b hab
  rcases lt_trichotomy (G.elemEDist v a) (G.elemEDist v b) with hlt | hEq | hgt
  · obtain ⟨w, hw, hne⟩ := resolve_of_elemEDist_lt hw₁ hw₂ hfin₁ hfin₂ hns_w hlt
    exact ⟨w, hw, hne.symm⟩
  · obtain ⟨w, hwW, hne⟩ := (G.isMixedMetricGenerator_def W).mp hW hab
    have hwv : w ≠ v := fun h ↦ hne (h ▸ hEq)
    exact ⟨w, ⟨hwW, hwv⟩, hne⟩
  · exact resolve_of_elemEDist_lt hw₁ hw₂ hfin₁ hfin₂ hns_w hgt

/-- Removing all cut vertices from any mixed metric generator `W` of a finite simple graph `G`
yields a mixed metric generator `W \ cutVertexSet G`. -/
theorem isMixedMetricGenerator_diff_cutVertexSet [Finite V] {G : SimpleGraph V} {W : Set V}
    (hW : G.IsMixedMetricGenerator W) : G.IsMixedMetricGenerator (W \ cutVertexSet G) := by
  classical
  have hind : ∀ s : Finset V, (↑s : Set V) ⊆ cutVertexSet G →
      G.IsMixedMetricGenerator (W \ ↑s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simpa using hW
    | @insert u s hu ih =>
      intro hsub
      have hu_cut : G.IsCutVertex u :=
        mem_cutVertexSet_iff.mp (hsub (by simp))
      have hs_sub : (↑s : Set V) ⊆ cutVertexSet G := fun x hx ↦
        hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
      have hEq : W \ (↑(insert u s) : Set V) = (W \ ↑s) \ {u} := by
        ext x
        simp [and_comm, and_assoc]
      rw [hEq]
      exact isMixedMetricGenerator_diff_singleton_of_isCutVertex (ih hs_sub) hu_cut
  have hfin := (cutVertexSet G).toFinite
  simpa [hfin.coe_toFinset] using hind hfin.toFinset (by simp [hfin.coe_toFinset])

/-- On any finite vertex type `V`, the set of non-cut vertices `Set.univ \ cutVertexSet G` is a
mixed metric generator of `G`. -/
theorem isMixedMetricGenerator_compl_cutVertexSet [Finite V] (G : SimpleGraph V) :
    G.IsMixedMetricGenerator (Set.univ \ cutVertexSet G) :=
  isMixedMetricGenerator_diff_cutVertexSet G.isMixedMetricGenerator_univ

end CutVertexStripping

/-! ### 2. Cut-Vertex Upper Bound and Equality Characterization -/

section CutVertexBound

variable {V : Type*}

/-- On any finite vertex type `V`, the mixed metric dimension of `G` is at most
`Fintype.card V - cutVertexCount G`. -/
theorem mixedMetricDim_le_card_sub_cutVertexCount [Fintype V] (G : SimpleGraph V) :
    G.mixedMetricDim ≤ Fintype.card V - cutVertexCount G := by
  have hfin := (Set.univ \ cutVertexSet G).toFinite
  have hgen : G.IsMixedMetricGenerator (hfin.toFinset : Set V) := by
    simpa [hfin.coe_toFinset] using isMixedMetricGenerator_compl_cutVertexSet G
  have hle := mixedMetricDim_le_of_isMixedMetricGenerator hgen
  rwa [← Set.ncard_eq_toFinset_card _ hfin, ncard_compl_cutVertexSet] at hle

/-- If a vertex `v` of a finite graph `G` has no maximal neighbor, then
`Set.univ \ (cutVertexSet G ∪ {v})` is a mixed metric generator of `G`. -/
theorem isMixedMetricGenerator_compl_union_cutVertexSet_of_not_hasMaximalNeighbor [Finite V]
    {G : SimpleGraph V} {v : V} (hv : ¬ PaperLib.SimpleGraph.HasMaximalNeighbor G v) :
    G.IsMixedMetricGenerator (Set.univ \ (cutVertexSet G ∪ {v})) := by
  have hEq : Set.univ \ (cutVertexSet G ∪ {v}) = ({v}ᶜ : Set V) \ cutVertexSet G := by
    ext x
    simp
  rw [hEq]
  exact isMixedMetricGenerator_diff_cutVertexSet
    (PaperLib.SimpleGraph.isMixedMetricGenerator_compl_singleton_of_not_hasMaximalNeighbor hv)

/-- On any finite vertex type `V`, `G.mixedMetricDim = Fintype.card V - cutVertexCount G` holds if
and only if every non-cut vertex of `G` has a maximal neighbor in `G`. -/
theorem mixedMetricDim_eq_card_sub_cutVertexCount_iff [Fintype V] (G : SimpleGraph V) :
    G.mixedMetricDim = Fintype.card V - cutVertexCount G ↔
      ∀ v : V, ¬ G.IsCutVertex v → PaperLib.SimpleGraph.HasMaximalNeighbor G v := by
  refine ⟨fun hEq v hv_ncut ↦ by_contra fun hv_nmax ↦ ?_, fun hall ↦ ?_⟩
  · have hgen_set :=
      isMixedMetricGenerator_compl_union_cutVertexSet_of_not_hasMaximalNeighbor hv_nmax
    let T : Set V := Set.univ \ (cutVertexSet G ∪ {v})
    have hT_eq : T = (Set.univ \ cutVertexSet G) \ {v} := by
      ext x
      simp [T, and_comm]
    have hv_mem : v ∈ Set.univ \ cutVertexSet G := ⟨Set.mem_univ v, by simpa using hv_ncut⟩
    have hpos : 1 ≤ Fintype.card V - cutVertexCount G := by
      rw [← ncard_compl_cutVertexSet]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_mem⟩
    have hncard : T.ncard = Fintype.card V - cutVertexCount G - 1 := by
      rw [hT_eq, Set.ncard_sdiff_singleton_of_mem hv_mem, ncard_compl_cutVertexSet]
    have hfin := T.toFinite
    have hgen : G.IsMixedMetricGenerator (hfin.toFinset : Set V) := by
      simpa [T, hfin.coe_toFinset] using hgen_set
    have hle := mixedMetricDim_le_of_isMixedMetricGenerator hgen
    rw [← Set.ncard_eq_toFinset_card _ hfin, hncard, hEq] at hle
    omega
  · apply le_antisymm (mixedMetricDim_le_card_sub_cutVertexCount G)
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
    have hsub : Set.univ \ cutVertexSet G ⊆ (S : Set V) := by
      intro v hv
      exact mem_of_isMixedMetricGenerator_of_hasMaximalNeighbor hS
        (hall v (by simpa using hv.2))
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [ncard_compl_cutVertexSet, Set.ncard_coe_finset, hcard] at hle

/-- Set-difference form: `G.mixedMetricDim = Fintype.card V - cutVertexCount G` if and only if
every vertex `v ∈ Set.univ \ cutVertexSet G` has a maximal neighbor in `G`. -/
theorem mixedMetricDim_eq_card_sub_cutVertexCount_iff_mem_sdiff [Fintype V] (G : SimpleGraph V) :
    G.mixedMetricDim = Fintype.card V - cutVertexCount G ↔
      ∀ v ∈ Set.univ \ cutVertexSet G, PaperLib.SimpleGraph.HasMaximalNeighbor G v := by
  rw [mixedMetricDim_eq_card_sub_cutVertexCount_iff]
  simp

/-- No cut vertex of a simple graph has a maximal neighbor. -/
theorem not_hasMaximalNeighbor_of_isCutVertex {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) : ¬ PaperLib.SimpleGraph.HasMaximalNeighbor G v :=
  PaperLib.SimpleGraph.IsCutVertex.not_hasMaximalNeighbor hv

/-- No finite graph possessing a cut vertex is a max-mdim graph. -/
theorem not_isMaxMdim_of_isCutVertex [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) : ¬ IsMaxMdim G := by
  rw [isMaxMdim_iff]
  have hle := mixedMetricDim_le_card_sub_cutVertexCount G
  have hpos_cut : 1 ≤ cutVertexCount G := by
    rw [cutVertexCount_def]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, mem_cutVertexSet_iff.mpr hv⟩
  have hpos_card : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- Derivation of the maximal-neighbor characterization of max-mdim graphs directly from the
cut-vertex equality characterization and the fact that no cut vertex has a maximal neighbor. -/
theorem isMaxMdim_iff_forall_hasMaximalNeighbor_of_cutVertex_bound [Fintype V]
    (G : SimpleGraph V) : IsMaxMdim G ↔ ∀ v : V, PaperLib.SimpleGraph.HasMaximalNeighbor G v := by
  rw [isMaxMdim_iff]
  refine ⟨fun hdim v ↦ ?_, fun hall ↦ ?_⟩
  · have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hle := mixedMetricDim_le_card_sub_cutVertexCount G
    have hcut_le := cutVertexCount_le_card G
    have hzero : cutVertexCount G = 0 := by omega
    have hno_cut : ∀ u : V, ¬ G.IsCutVertex u := (cutVertexCount_eq_zero_iff G).mp hzero
    have hEq : G.mixedMetricDim = Fintype.card V - cutVertexCount G := by omega
    exact (mixedMetricDim_eq_card_sub_cutVertexCount_iff G).mp hEq v (hno_cut v)
  · have hno_cut : ∀ u : V, ¬ G.IsCutVertex u := fun u hu ↦
      PaperLib.SimpleGraph.IsCutVertex.not_hasMaximalNeighbor hu (hall u)
    have hzero : cutVertexCount G = 0 := (cutVertexCount_eq_zero_iff G).mpr hno_cut
    have hEq := (mixedMetricDim_eq_card_sub_cutVertexCount_iff G).mpr fun u _ ↦ hall u
    omega

end CutVertexBound

/-! ### 3. Block Graphs and Trees -/

section BlockGraphsAndTrees

variable {V : Type*}

/-- For every finite nontrivial block graph `G`,
`G.mixedMetricDim = Fintype.card V - cutVertexCount G`. -/
theorem mixedMetricDim_eq_card_sub_cutVertexCount_of_isBlockGraph [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : PaperLib.SimpleGraph.IsBlockGraph G) :
    G.mixedMetricDim = Fintype.card V - cutVertexCount G :=
  (mixedMetricDim_eq_card_sub_cutVertexCount_iff G).mpr fun _ hv ↦
    PaperLib.SimpleGraph.IsBlockGraph.hasMaximalNeighbor_of_not_isCutVertex hG hv

/-- In a finite nontrivial tree `G`, a vertex `v` is a non-cut vertex if and only if it is a leaf
(`G.degree v = 1`). -/
theorem IsTree.not_isCutVertex_iff_degree_eq_one [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (v : V) :
    ¬ G.IsCutVertex v ↔ G.degree v = 1 := by
  refine ⟨fun hv ↦ ?_, fun hdeg ↦ ?_⟩
  · obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v u
    have hpos : 1 ≤ G.degree v := by
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ y _ hvy _ =>
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset v y).mpr hvy⟩
    by_contra hne1
    have hgt1 : 1 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]
      omega
    obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp hgt1
    have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
    obtain ⟨B, ⟨hB, hvB⟩, huniq⟩ := not_isCutVertex_iff_existsUnique_isBlock_mem.mp hv
    obtain ⟨B₁, hB₁, hvxB⟩ := hvx.exists_isBlock_superset_pair
    obtain ⟨B₂, hB₂, hvyB⟩ := hvy.exists_isBlock_superset_pair
    have hB₁_eq : B₁ = B := huniq B₁ ⟨hB₁, hvxB (Set.mem_insert v {x})⟩
    have hB₂_eq : B₂ = B := huniq B₂ ⟨hB₂, hvyB (Set.mem_insert v {y})⟩
    have hxB : x ∈ B := hB₁_eq ▸ hvxB (Set.mem_insert_of_mem v (Set.mem_singleton x))
    have hyB : y ∈ B := hB₂_eq ▸ hvyB (Set.mem_insert_of_mem v (Set.mem_singleton y))
    have hnot_sub : ¬ B.Subsingleton := fun hsub ↦ hxy_ne (hsub hxB hyB)
    obtain ⟨a, b, -, rfl⟩ := hT.isAcyclic.exists_adj_pair_of_isBlock hB
      (Set.not_subsingleton_iff.mp hnot_sub)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvB hxB hyB
    rcases hvB with rfl | rfl <;> rcases hxB with rfl | rfl <;> rcases hyB with rfl | rfl
    all_goals first | exact hvx.ne rfl | exact hvy.ne rfl | exact hxy_ne rfl
  · obtain ⟨y, hvy, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hmax : PaperLib.SimpleGraph.HasMaximalNeighbor G v :=
      ⟨y, hvy, fun z hvz hzy ↦ (hzy (huniq z hvz)).elim⟩
    exact fun hv ↦ PaperLib.SimpleGraph.IsCutVertex.not_hasMaximalNeighbor hv hmax

/-- For every finite nontrivial tree `G`, the mixed metric dimension equals the number of leaves
`{v : V | G.degree v = 1}.ncard`. -/
theorem IsTree.mixedMetricDim_eq_leaf_ncard [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) :
    G.mixedMetricDim = {v : V | G.degree v = 1}.ncard := by
  have hset : Set.univ \ cutVertexSet G = {v : V | G.degree v = 1} := by
    ext v
    simp [IsTree.not_isCutVertex_iff_degree_eq_one hT v]
  rw [mixedMetricDim_eq_card_sub_cutVertexCount_of_isBlockGraph
    (PaperLib.SimpleGraph.IsTree.isBlockGraph hT), ← ncard_compl_cutVertexSet, hset]

end BlockGraphsAndTrees

end Papers.arxiv_2305_19620
