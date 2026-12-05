module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Zhi-Zhong Chen, Guohui Lin,
   Zhaohui Zhan, "An Approximation Algorithm for Covering Vertices by 4^+-Paths",
   arXiv:2304.12779, https://arxiv.org/abs/2304.12779. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12779.CompOpt

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Anchor Paths (Notation 7, Remark 1) and Lemma 9

This module formalizes **Notation 7 (`nota07`, `main.tex:822`)**, **Remark 1 (`remark01`,
`main.tex:834`)**, and **Lemma 9 (`lemma09`, `main.tex:847`)** of Gong–Chen–Lin–Zhan
(`arXiv:2304.12779`), together with the disjoint `anchorRegion` path-combining toolkit used across
Lemmas 10–14.

## Main definitions

- `RescueState.anchorRegion`: vertex region of an anchor subset `A` together with all satellites
  attached to anchors in `A`.

## Main results

- `RescueState.exists_satTail`, `RescueState.exists_anchorQ`, `RescueState.exists_anchorP`:
  **Notation 7** & **Remark 1** (`Q_v` of order `≥ 3` and `P_v` of order `≥ 5`).
- `RescueState.exists_extend_path`, `RescueState.exists_bridge_path`,
  `RescueState.compOpt_ge_of_disjoint_regions`: disjoint-region path builders.
- `lemma09_five_nonzeros`, `lemma09_four_nonzeros`: **Lemma 9**.
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section Notation07AndLemma09

variable {V : Type*}

/-- Every satellite element `S` attached to `(Kc, a, w)` contains a simple vertex-path inside
`S.toSubgraph` starting at `w` of order at least `2` (and at most `3`). -/
theorem RescueState.exists_satTail {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {S Kc : HComp G} {a w : V}
    (hsat : st.satMap S = some (Kc, a, w)) :
    ∃ l : List V, IsVertexPath (st.compGraph Kc) l ∧ l.head? = some w ∧
      2 ≤ l.length ∧ l.length ≤ 3 ∧ ∀ x ∈ l, x ∈ S.verts := by
  classical
  have hSmem : S ∈ st.satsOf Kc := st.mem_satsOf_iff.mpr ⟨a, w, hsat⟩
  have hbad : S.isBad := (st.sat_mem_bad S Kc a w hsat).2
  have hwS : w ∈ S.verts := (st.edge_valid S Kc a w hsat).2.1
  have hadj_of_S : ∀ {x y}, S.toSubgraph.Adj x y → (st.compGraph Kc).Adj x y := fun h =>
    (st.compGraph_adj_iff).mpr (Or.inr (Or.inl ⟨S, hSmem, h⟩))
  cases S with
  | fivePath p => exact absurd (HComp.isFivePath_fivePath p) (HComp.isBad_iff.mp hbad)
  | edge e =>
    have hw' : w = e.v ∨ w = e.w := by simpa [HComp.verts_edge, EdgeComp.verts_eq] using hwS
    have he_adj : (HComp.edge e).toSubgraph.Adj e.v e.w := by
      rw [HComp.toSubgraph_edge_adj_iff, EdgeComp.toSubgraph_eq, subgraphOfAdj_adj]
    rcases hw' with rfl | rfl
    · refine ⟨[e.v, e.w], ?_, rfl, by simp, by simp, ?_⟩
      · exact isVertexPath_iff.mpr
          ⟨by simp [e.adj.ne], List.isChain_cons_cons.mpr ⟨hadj_of_S he_adj, by simp⟩, by simp⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp [HComp.verts_edge, EdgeComp.verts_eq]
    · refine ⟨[e.w, e.v], ?_, rfl, by simp, by simp, ?_⟩
      · exact isVertexPath_iff.mpr
          ⟨by simp [e.adj.ne.symm],
            List.isChain_cons_cons.mpr ⟨hadj_of_S he_adj.symm, by simp⟩, by simp⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp [HComp.verts_edge, EdgeComp.verts_eq]
  | triangle v u z hnd hvu hvz huz =>
    let T : HComp G := .triangle v u z hnd hvu hvz huz
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
    have hTvu : T.toSubgraph.Adj v u := (HComp.toSubgraph_triangle_adj_iff).mpr (Or.inl rfl)
    have hTvz : T.toSubgraph.Adj v z :=
      (HComp.toSubgraph_triangle_adj_iff).mpr (Or.inr (Or.inl rfl))
    have hTuz : T.toSubgraph.Adj u z :=
      (HComp.toSubgraph_triangle_adj_iff).mpr (Or.inr (Or.inr rfl))
    have hw' : w = v ∨ w = u ∨ w = z := by simpa [HComp.verts_triangle] using hwS
    rcases hw' with h | h | h
    · refine ⟨[v, u, z], isVertexPath_iff.mpr ⟨hnd, ?_, by simp⟩, by simp [h], by simp, by simp, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨hadj_of_S hTvu,
          List.isChain_cons_cons.mpr ⟨hadj_of_S hTuz, by simp⟩⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp [HComp.verts_triangle]
    · refine ⟨[u, v, z], isVertexPath_iff.mpr ⟨?_, ?_, by simp⟩, by simp [h], by simp, by simp, ?_⟩
      · simp [Ne.symm hnd'.1.1, hnd'.2.1, hnd'.1.2]
      · exact List.isChain_cons_cons.mpr ⟨hadj_of_S hTvu.symm,
          List.isChain_cons_cons.mpr ⟨hadj_of_S hTvz, by simp⟩⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp [HComp.verts_triangle]
    · refine ⟨[z, v, u], isVertexPath_iff.mpr ⟨?_, ?_, by simp⟩, by simp [h], by simp, by simp, ?_⟩
      · simp [Ne.symm hnd'.1.2, Ne.symm hnd'.2.1, hnd'.1.1]
      · exact List.isChain_cons_cons.mpr ⟨hadj_of_S hTvz.symm,
          List.isChain_cons_cons.mpr ⟨hadj_of_S hTvu, by simp⟩⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp [HComp.verts_triangle]
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    let Kst : HComp G := .star c mSat extraSats hne hcn hmn hcm hextra
    have hKcm : Kst.toSubgraph.Adj c mSat :=
      (HComp.toSubgraph_star_adj_iff).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hw' : w = c ∨ w = mSat ∨ w ∈ extraSats := by simpa [HComp.verts_star] using hwS
    rcases hw' with h | h | hw_ex
    · refine ⟨[c, mSat], isVertexPath_iff.mpr ⟨by simp [hcm.ne], ?_, by simp⟩, by simp [h],
        by simp, by simp, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨hadj_of_S hKcm, by simp⟩
      · intro x hx; rw [HComp.verts_star]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · let u := hne.some
      have hu_ex : u ∈ extraSats := hne.some_mem
      have hKcu : Kst.toSubgraph.Adj c u :=
        (HComp.toSubgraph_star_adj_iff).mpr (Or.inl ⟨rfl, Or.inr hu_ex⟩)
      have hmu : mSat ≠ u := fun h' => hmn (h' ▸ hu_ex)
      have hcu : c ≠ u := fun h' => hcn (h' ▸ hu_ex)
      refine ⟨[mSat, c, u], isVertexPath_iff.mpr ⟨by simp [hcm.ne.symm, hmu, hcu], ?_, by simp⟩,
        by simp [h], by simp, by simp, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨hadj_of_S hKcm.symm,
          List.isChain_cons_cons.mpr ⟨hadj_of_S hKcu, by simp⟩⟩
      · intro x hx; rw [HComp.verts_star]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hu_ex)
    · have hKcw : Kst.toSubgraph.Adj c w :=
        (HComp.toSubgraph_star_adj_iff).mpr (Or.inl ⟨rfl, Or.inr hw_ex⟩)
      have hwc : w ≠ c := fun h => hcn (h ▸ hw_ex)
      have hwm : w ≠ mSat := fun h => hmn (h ▸ hw_ex)
      refine ⟨[w, c, mSat], isVertexPath_iff.mpr ⟨by simp [hwc, hwm, hcm.ne], ?_, by simp⟩, rfl,
        by simp, by simp, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨hadj_of_S hKcw.symm,
          List.isChain_cons_cons.mpr ⟨hadj_of_S hKcm, by simp⟩⟩
      · intro x hx; rw [HComp.verts_star]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hw_ex)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- The vertex region of an anchor subset `A ⊆ Kc.verts` inside `K`: `A` together with all
satellites attached to anchors in `A`. -/
def RescueState.anchorRegion {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) (A : Set V) : Set V :=
  A ∪ ⋃ a ∈ A, ⋃ S ∈ st.anchorSats Kc a, S.verts

/-- Characterization of membership in `RescueState.anchorRegion`. -/
theorem RescueState.mem_anchorRegion_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc : HComp G} {A : Set V} {x : V} :
    x ∈ st.anchorRegion Kc A ↔
      x ∈ A ∨ ∃ a ∈ A, ∃ S ∈ st.anchorSats Kc a, x ∈ S.verts := by
  simp only [RescueState.anchorRegion, Set.mem_union, Set.mem_iUnion, exists_prop]

/-- Disjoint anchor subsets of a center element `Kc` have disjoint `anchorRegion`s. -/
theorem RescueState.disjoint_anchorRegion {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc) {A₁ A₂ : Set V}
    (h1 : A₁ ⊆ Kc.verts) (h2 : A₂ ⊆ Kc.verts) (hdisj : Disjoint A₁ A₂) :
    Disjoint (st.anchorRegion Kc A₁) (st.anchorRegion Kc A₂) := by
  have hKcp := st.isCenter_iff.mp hKc
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases hx₁ with ha₁ | hs₁
  · rcases hx₂ with ha₂ | hs₂
    · exact Set.disjoint_left.mp hdisj ha₁ ha₂
    · simp only [Set.mem_iUnion, exists_prop] at hs₂
      obtain ⟨a₂, _, S₂, hS₂m, hxS₂⟩ := hs₂
      obtain ⟨w₂, hsat₂⟩ := st.mem_anchorSats_iff.mp hS₂m
      exact Set.disjoint_left.mp
        (res.disjoint_comps hKcp.1 (st.sat_mem_bad S₂ Kc a₂ w₂ hsat₂).1
          (st.center_valid S₂ Kc a₂ w₂ hsat₂).2.1.symm) (h1 ha₁) hxS₂
  · simp only [Set.mem_iUnion, exists_prop] at hs₁
    obtain ⟨a₁, ha₁, S₁, hS₁m, hxS₁⟩ := hs₁
    obtain ⟨w₁, hsat₁⟩ := st.mem_anchorSats_iff.mp hS₁m
    rcases hx₂ with ha₂ | hs₂
    · exact Set.disjoint_left.mp
        (res.disjoint_comps (st.sat_mem_bad S₁ Kc a₁ w₁ hsat₁).1 hKcp.1
          (st.center_valid S₁ Kc a₁ w₁ hsat₁).2.1) hxS₁ (h2 ha₂)
    · simp only [Set.mem_iUnion, exists_prop] at hs₂
      obtain ⟨a₂, ha₂, S₂, hS₂m, hxS₂⟩ := hs₂
      obtain ⟨w₂, hsat₂⟩ := st.mem_anchorSats_iff.mp hS₂m
      have hS₁S₂ : S₁ = S₂ := by
        by_contra hne
        exact Set.disjoint_left.mp
          (res.disjoint_comps (st.sat_mem_bad S₁ Kc a₁ w₁ hsat₁).1
            (st.sat_mem_bad S₂ Kc a₂ w₂ hsat₂).1 hne) hxS₁ hxS₂
      subst hS₁S₂
      rw [hsat₁] at hsat₂
      injection hsat₂ with hp
      have haeq : a₁ = a₂ := congrArg (fun t => t.2.1) hp
      exact Set.disjoint_left.mp hdisj ha₁ (haeq ▸ ha₂)

/-- **Notation 7 & Remark 1 (`Q_v`, `main.tex:828, 838`)**: Any anchor `a` with `1 ≤ anchorDeg Kc a`
has a vertex-path `Q_a` in `compGraph st Kc` starting at `a` of order `≥ 3` inside
`st.anchorRegion Kc {a}`. -/
theorem RescueState.exists_anchorQ {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc) {a : V}
    (hdeg : 1 ≤ st.anchorDeg Kc a) :
    ∃ q : List V, IsVertexPath (st.compGraph Kc) q ∧ q.head? = some a ∧
      3 ≤ q.length ∧ ∀ x ∈ q, x ∈ st.anchorRegion Kc {a} := by
  have hKcp := st.isCenter_iff.mp hKc
  have hne : (st.anchorSats Kc a).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    rw [← RescueState.anchorDeg_eq]; omega)
  obtain ⟨S, hSm⟩ := hne
  obtain ⟨w, hsat⟩ := st.mem_anchorSats_iff.mp hSm
  obtain ⟨t, ht_vp, ht_head, ht_len, _, ht_verts⟩ := st.exists_satTail hsat
  have hnot_a : a ∉ t := fun ha =>
    Set.disjoint_left.mp
      (res.disjoint_comps hKcp.1 (st.sat_mem_bad S Kc a w hsat).1
        (st.center_valid S Kc a w hsat).2.1.symm)
      (HComp.mem_verts_of_isAnchor (st.edge_valid S Kc a w hsat).1) (ht_verts a ha)
  have hcomp_aw : (st.compGraph Kc).Adj a w :=
    (st.compGraph_adj_iff).mpr (Or.inr (Or.inr ⟨S, a, w, hsat, Or.inl ⟨rfl, rfl⟩⟩))
  have hq_vp : IsVertexPath (st.compGraph Kc) (a :: t) := by
    have h1 : IsVertexPath (st.compGraph Kc) [a] :=
      isVertexPath_iff.mpr ⟨by simp, by simp, by simp⟩
    exact h1.append ht_vp (fun x hx => by simp only [List.mem_singleton] at hx; rwa [hx])
      (fun x hx y hy => by
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        rw [ht_head, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]
        exact hcomp_aw)
  refine ⟨a :: t, hq_vp, rfl, by simp; omega, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hxt
  · exact Or.inl rfl
  · exact Or.inr (Set.mem_biUnion rfl (Set.mem_biUnion hSm (ht_verts x hxt)))

/-- **Notation 7 & Remark 1 (`P_v`, `main.tex:829, 839`)**: Any `2`-anchor `a` has a vertex-path
`P_a` in `compGraph st Kc` of order `≥ 5` inside `st.anchorRegion Kc {a}`. -/
theorem RescueState.exists_anchorP {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc) {a : V}
    (hdeg : st.anchorDeg Kc a = 2) :
    ∃ p : List V, IsVertexPath (st.compGraph Kc) p ∧
      5 ≤ p.length ∧ ∀ x ∈ p, x ∈ st.anchorRegion Kc {a} := by
  have hKcp := st.isCenter_iff.mp hKc
  have hgt : 1 < (st.anchorSats Kc a).ncard := by rw [← RescueState.anchorDeg_eq]; omega
  obtain ⟨S₁, hS₁m, S₂, hS₂m, hne12⟩ := (Set.one_lt_ncard (st.finite_anchorSats Kc a)).mp hgt
  obtain ⟨w₁, hsat₁⟩ := st.mem_anchorSats_iff.mp hS₁m
  obtain ⟨w₂, hsat₂⟩ := st.mem_anchorSats_iff.mp hS₂m
  obtain ⟨t₁, ht₁_vp, ht₁_head, ht₁_len, _, ht₁_verts⟩ := st.exists_satTail hsat₁
  obtain ⟨t₂, ht₂_vp, ht₂_head, ht₂_len, _, ht₂_verts⟩ := st.exists_satTail hsat₂
  have hnot_a₁ : a ∉ t₁ := fun ha =>
    Set.disjoint_left.mp
      (res.disjoint_comps hKcp.1 (st.sat_mem_bad S₁ Kc a w₁ hsat₁).1
        (st.center_valid S₁ Kc a w₁ hsat₁).2.1.symm)
      (HComp.mem_verts_of_isAnchor (st.edge_valid S₁ Kc a w₁ hsat₁).1) (ht₁_verts a ha)
  have hnot_a₂ : a ∉ t₂ := fun ha =>
    Set.disjoint_left.mp
      (res.disjoint_comps hKcp.1 (st.sat_mem_bad S₂ Kc a w₂ hsat₂).1
        (st.center_valid S₂ Kc a w₂ hsat₂).2.1.symm)
      (HComp.mem_verts_of_isAnchor (st.edge_valid S₂ Kc a w₂ hsat₂).1) (ht₂_verts a ha)
  have hdisj12 : ∀ x ∈ t₁, x ∉ t₂ := fun x hx₁ hx₂ =>
    Set.disjoint_left.mp
      (res.disjoint_comps (st.sat_mem_bad S₁ Kc a w₁ hsat₁).1
        (st.sat_mem_bad S₂ Kc a w₂ hsat₂).1 hne12) (ht₁_verts x hx₁) (ht₂_verts x hx₂)
  have hrev₁ : IsVertexPath (st.compGraph Kc) t₁.reverse := ht₁_vp.reverse
  have hrev_last : t₁.reverse.getLast? = some w₁ := by
    rw [List.getLast?_reverse]; exact ht₁_head
  have hpart₁ : IsVertexPath (st.compGraph Kc) (t₁.reverse ++ [a]) :=
    hrev₁.append (isVertexPath_iff.mpr ⟨by simp, by simp, by simp⟩)
      (fun x hx ha => by
        simp only [List.mem_singleton] at ha
        exact hnot_a₁ (List.mem_reverse.mp (ha ▸ hx)))
      (fun x hx y hy => by
        rw [hrev_last, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]
        exact (st.compGraph_adj_iff).mpr (Or.inr (Or.inr ⟨S₁, a, w₁, hsat₁, Or.inr ⟨rfl, rfl⟩⟩)))
  have hfull : IsVertexPath (st.compGraph Kc) ((t₁.reverse ++ [a]) ++ t₂) :=
    hpart₁.append ht₂_vp
      (fun x hx hx₂ => by
        rcases List.mem_append.mp hx with hx₁ | hxa
        · exact hdisj12 x (List.mem_reverse.mp hx₁) hx₂
        · simp only [List.mem_singleton] at hxa
          exact hnot_a₂ (hxa ▸ hx₂))
      (fun x hx y hy => by
        rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
          Option.mem_def, Option.some.injEq] at hx
        rw [ht₂_head, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]
        exact (st.compGraph_adj_iff).mpr (Or.inr (Or.inr ⟨S₂, a, w₂, hsat₂, Or.inl ⟨rfl, rfl⟩⟩)))
  refine ⟨(t₁.reverse ++ [a]) ++ t₂, hfull, by simp; omega, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact Or.inr (Set.mem_biUnion rfl
        (Set.mem_biUnion hS₁m (ht₁_verts x (List.mem_reverse.mp h1a))))
    · simp only [List.mem_singleton] at h1b
      exact Or.inl h1b
  · exact Or.inr (Set.mem_biUnion rfl (Set.mem_biUnion hS₂m (ht₂_verts x h2)))

/-- Extending a vertex-path `mid` inside `Kc` from one endpoint `u` (`anchorDeg Kc u ≥ 1`) into a
satellite of `u`, giving a path of length `≥ mid.length + 2` inside
`anchorRegion Kc {x | x ∈ mid}`. -/
theorem RescueState.exists_extend_path {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc)
    {mid : List V} (hmid : IsVertexPath (st.compGraph Kc) mid)
    (hmid_sub : ∀ x ∈ mid, x ∈ Kc.verts) {u : V} (hu_head : mid.head? = some u)
    (hdeg : 1 ≤ st.anchorDeg Kc u) :
    ∃ l : List V, IsVertexPath (st.compGraph Kc) l ∧
      mid.length + 2 ≤ l.length ∧ ∀ x ∈ l, x ∈ st.anchorRegion Kc {x | x ∈ mid} := by
  have hKcp := st.isCenter_iff.mp hKc
  have hne : (st.anchorSats Kc u).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    rw [← RescueState.anchorDeg_eq]; omega)
  obtain ⟨S, hSm⟩ := hne
  obtain ⟨w, hsat⟩ := st.mem_anchorSats_iff.mp hSm
  obtain ⟨t, ht_vp, ht_head, ht_len, _, ht_verts⟩ := st.exists_satTail hsat
  have hdisj : ∀ x ∈ t.reverse, x ∉ mid := fun x hx hxmid =>
    Set.disjoint_left.mp
      (res.disjoint_comps (st.sat_mem_bad S Kc u w hsat).1 hKcp.1
        (st.center_valid S Kc u w hsat).2.1) (ht_verts x (List.mem_reverse.mp hx))
          (hmid_sub x hxmid)
  have hrev_last : t.reverse.getLast? = some w := by rw [List.getLast?_reverse]; exact ht_head
  have hl_vp : IsVertexPath (st.compGraph Kc) (t.reverse ++ mid) :=
    ht_vp.reverse.append hmid hdisj fun x hx y hy => by
      rw [hrev_last, Option.mem_def, Option.some.injEq] at hx
      rw [hu_head, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]
      exact (st.compGraph_adj_iff).mpr (Or.inr (Or.inr ⟨S, u, w, hsat, Or.inr ⟨rfl, rfl⟩⟩))
  have hu_mem : u ∈ mid := List.mem_of_head? hu_head
  refine ⟨t.reverse ++ mid, hl_vp, by simp; omega, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h1 | h2
  · exact Or.inr (Set.mem_biUnion hu_mem
      (Set.mem_biUnion hSm (ht_verts x (List.mem_reverse.mp h1))))
  · exact Or.inl h2

/-- Bridging a vertex-path `mid` inside `Kc` (`mid.length ≥ 2`) at BOTH endpoints `u, v`
(`anchorDeg ≥ 1` at each), giving a path of length `≥ mid.length + 4` inside
`anchorRegion Kc {x | x ∈ mid}`. -/
theorem RescueState.exists_bridge_path {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc)
    {mid : List V} (hmid : IsVertexPath (st.compGraph Kc) mid)
    (hmid_sub : ∀ x ∈ mid, x ∈ Kc.verts) {u v : V}
    (hu_head : mid.head? = some u) (hv_last : mid.getLast? = some v) (huv : u ≠ v)
    (hdegu : 1 ≤ st.anchorDeg Kc u) (hdegv : 1 ≤ st.anchorDeg Kc v) :
    ∃ l : List V, IsVertexPath (st.compGraph Kc) l ∧
      mid.length + 4 ≤ l.length ∧ ∀ x ∈ l, x ∈ st.anchorRegion Kc {x | x ∈ mid} := by
  have hKcp := st.isCenter_iff.mp hKc
  obtain ⟨S₁, hS₁m⟩ := Set.nonempty_of_ncard_ne_zero (show (st.anchorSats Kc u).ncard ≠ 0 by
    rw [← RescueState.anchorDeg_eq]; omega)
  obtain ⟨S₂, hS₂m⟩ := Set.nonempty_of_ncard_ne_zero (show (st.anchorSats Kc v).ncard ≠ 0 by
    rw [← RescueState.anchorDeg_eq]; omega)
  obtain ⟨w₁, hsat₁⟩ := st.mem_anchorSats_iff.mp hS₁m
  obtain ⟨w₂, hsat₂⟩ := st.mem_anchorSats_iff.mp hS₂m
  have hS12 : S₁ ≠ S₂ := by
    rintro rfl
    rw [hsat₁] at hsat₂
    injection hsat₂ with hp
    exact huv (congrArg (fun t => t.2.1) hp)
  obtain ⟨t₁, ht₁_vp, ht₁_head, ht₁_len, _, ht₁_verts⟩ := st.exists_satTail hsat₁
  obtain ⟨t₂, ht₂_vp, ht₂_head, ht₂_len, _, ht₂_verts⟩ := st.exists_satTail hsat₂
  have hdisj1m : ∀ x ∈ t₁.reverse, x ∉ mid := fun x hx hxm =>
    Set.disjoint_left.mp
      (res.disjoint_comps (st.sat_mem_bad S₁ Kc u w₁ hsat₁).1 hKcp.1
        (st.center_valid S₁ Kc u w₁ hsat₁).2.1)
      (ht₁_verts x (List.mem_reverse.mp hx)) (hmid_sub x hxm)
  have hdisj2m : ∀ x ∈ mid, x ∉ t₂ := fun x hxm hx₂ =>
    Set.disjoint_left.mp
      (res.disjoint_comps hKcp.1 (st.sat_mem_bad S₂ Kc v w₂ hsat₂).1
        (st.center_valid S₂ Kc v w₂ hsat₂).2.1.symm)
      (hmid_sub x hxm) (ht₂_verts x hx₂)
  have hdisj12 : ∀ x ∈ t₁.reverse, x ∉ t₂ := fun x hx₁ hx₂ =>
    Set.disjoint_left.mp
      (res.disjoint_comps (st.sat_mem_bad S₁ Kc u w₁ hsat₁).1
        (st.sat_mem_bad S₂ Kc v w₂ hsat₂).1 hS12)
      (ht₁_verts x (List.mem_reverse.mp hx₁)) (ht₂_verts x hx₂)
  have hrev_last : t₁.reverse.getLast? = some w₁ := by rw [List.getLast?_reverse]; exact ht₁_head
  have hpart₁ : IsVertexPath (st.compGraph Kc) (t₁.reverse ++ mid) :=
    ht₁_vp.reverse.append hmid hdisj1m fun x hx y hy => by
      rw [hrev_last, Option.mem_def, Option.some.injEq] at hx
      rw [hu_head, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]
      exact (st.compGraph_adj_iff).mpr (Or.inr (Or.inr ⟨S₁, u, w₁, hsat₁, Or.inr ⟨rfl, rfl⟩⟩))
  have hfull : IsVertexPath (st.compGraph Kc) ((t₁.reverse ++ mid) ++ t₂) :=
    hpart₁.append ht₂_vp
      (fun x hx hx₂ => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hdisj12 x h1 hx₂
        · exact hdisj2m x h2 hx₂)
      (fun x hx y hy => by
        rw [List.getLast?_append_of_ne_nil _ (isVertexPath_iff.mp hmid).2.2, hv_last,
          Option.mem_def, Option.some.injEq] at hx
        rw [ht₂_head, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]
        exact (st.compGraph_adj_iff).mpr (Or.inr (Or.inr ⟨S₂, v, w₂, hsat₂, Or.inl ⟨rfl, rfl⟩⟩)))
  have hu_mem : u ∈ mid := List.mem_of_head? hu_head
  have hv_mem : v ∈ mid := List.mem_of_getLast? hv_last
  refine ⟨(t₁.reverse ++ mid) ++ t₂, hfull, by simp; omega, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact Or.inr (Set.mem_biUnion hu_mem
        (Set.mem_biUnion hS₁m (ht₁_verts x (List.mem_reverse.mp h1a))))
    · exact Or.inl h1b
  · exact Or.inr (Set.mem_biUnion hv_mem (Set.mem_biUnion hS₂m (ht₂_verts x h2)))

/-- Any list of pairwise vertex-disjoint `4⁺`-vertex-paths in `H` yields a lower bound on `opt H`
equal to the sum of their lengths. -/
theorem opt_ge_sum_of_disjoint_vertexPaths [Finite V] {H : SimpleGraph V} (ls : List (List V))
    (hpaths : ∀ l ∈ ls, IsVertexPath H l ∧ 4 ≤ l.length)
    (hdisj : ls.Pairwise fun l₁ l₂ => ∀ x ∈ l₁, x ∉ l₂) :
    (ls.map List.length).sum ≤ opt H := by
  classical
  have hbuild : ∀ t : List (List V),
      (∀ l ∈ t, IsVertexPath H l ∧ 4 ≤ l.length) →
      (t.Pairwise fun l₁ l₂ => ∀ x ∈ l₁, x ∉ l₂) →
      ∃ ℱ : Set H.Subgraph, IsFeasiblePacking H ℱ ∧
        packingVertices ℱ = {x : V | ∃ l ∈ t, x ∈ l} ∧
        packingOrder ℱ = (t.map List.length).sum := by
    intro t
    induction t with
    | nil =>
      intro _ _
      refine ⟨∅, isFeasiblePacking_empty H, by ext x; simp [mem_packingVertices_iff],
        by simp⟩
    | cons l rest ih =>
      intro hp hd
      rw [List.pairwise_cons] at hd
      obtain ⟨hvp, h4⟩ := hp l List.mem_cons_self
      obtain ⟨P, hP, hPv, hPcard⟩ := hvp.exists_geKPath h4
      obtain ⟨ℱ, hℱ, hℱv, hℱord⟩ :=
        ih (fun q hq => hp q (List.mem_cons_of_mem l hq)) hd.2
      have hdisjP : Disjoint (packingVertices ({P} : Set H.Subgraph)) (packingVertices ℱ) := by
        rw [packingVertices_singleton, hPv, hℱv, Set.disjoint_left]
        rintro x hxl ⟨q, hq, hxq⟩
        exact hd.1 q hq x hxl hxq
      have hU : IsFeasiblePacking H ({P} ∪ ℱ) :=
        (isFeasiblePacking_singleton hP).union hℱ hdisjP
      refine ⟨{P} ∪ ℱ, hU, ?_, ?_⟩
      · ext x
        simp only [mem_packingVertices_iff, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro ⟨Q, rfl | hQ, hxQ⟩
          · exact ⟨l, Or.inl rfl, by rwa [hPv] at hxQ⟩
          · have hxF : x ∈ packingVertices ℱ := mem_packingVertices_iff.mpr ⟨Q, hQ, hxQ⟩
            rw [hℱv] at hxF
            obtain ⟨q, hq, hxq⟩ := hxF
            exact ⟨q, Or.inr hq, hxq⟩
        · rintro ⟨q, rfl | hq, hxq⟩
          · exact ⟨P, Or.inl rfl, by rwa [hPv]⟩
          · have hxF : x ∈ packingVertices ℱ := by rw [hℱv]; exact ⟨q, hq, hxq⟩
            obtain ⟨Q, hQ, hxQ⟩ := mem_packingVertices_iff.mp hxF
            exact ⟨Q, Or.inr hQ, hxQ⟩
      · rw [packingOrder_union_of_disjoint hdisjP, packingOrder_eq_ncard,
          packingVertices_singleton, hPcard, hℱord, List.map_cons, List.sum_cons]
  obtain ⟨ℱ, hℱ, _, hord⟩ := hbuild ls hpaths hdisj
  exact hord ▸ hℱ.packingOrder_le_opt

/-- Pairwise relation on a 3-element list without simplifying element terms. -/
theorem list_pairwise_three {α : Type*} {R : α → α → Prop} {a b c : α}
    (hab : R a b) (hac : R a c) (hbc : R b c) :
    [a, b, c].Pairwise R := by
  rw [List.pairwise_cons, List.pairwise_pair]
  exact ⟨fun x hx => by
    rw [List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hab
    · exact hac, hbc⟩

/-- Convenient specialization of `opt_ge_sum_of_disjoint_vertexPaths` to 1, 2, or 3 paths inside
disjoint `anchorRegion`s of a center element `Kc`. -/
theorem RescueState.compOpt_ge_of_disjoint_regions [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc)
    (items : List (List V × Set V))
    (hitems : ∀ item ∈ items,
      IsVertexPath (st.compGraph Kc) item.1 ∧ 4 ≤ item.1.length ∧
      item.2 ⊆ Kc.verts ∧ ∀ x ∈ item.1, x ∈ st.anchorRegion Kc item.2)
    (hdisj : items.Pairwise fun a b => Disjoint a.2 b.2) :
    (items.map fun item => item.1.length).sum ≤ st.compOpt Kc := by
  have h1 : (items.map fun item => item.1.length).sum =
      ((items.map Prod.fst).map List.length).sum := by simp [List.map_map, Function.comp_def]
  rw [h1, RescueState.compOpt_eq]
  apply opt_ge_sum_of_disjoint_vertexPaths (items.map Prod.fst)
  · intro l hl
    obtain ⟨item, hmem, rfl⟩ := List.mem_map.mp hl
    exact ⟨(hitems item hmem).1, (hitems item hmem).2.1⟩
  · rw [List.pairwise_map]
    refine hdisj.imp_of_mem fun {a b} ha hb hab x hxa hxb => ?_
    have ha' := hitems a ha
    have hb' := hitems b hb
    exact Set.disjoint_left.mp
      (st.disjoint_anchorRegion hKc ha'.2.2.1 hb'.2.2.1 hab)
      (ha'.2.2.2 x hxa) (hb'.2.2.2 x hxb)

/-- Convenience helper: any contiguous subpath of a $5$-path `p` is an `IsVertexPath` in
`st.compGraph (.fivePath p)` contained in `(HComp.fivePath p).verts`. -/
theorem RescueState.fivePath_subpath_2 {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {p : FivePathComp G} {a b : V}
    (hsub : p.toSubgraph.Adj a b) :
    IsVertexPath (st.compGraph (.fivePath p)) [a, b] ∧
    (∀ x ∈ [a, b], x ∈ (HComp.fivePath p).verts) := by
  have hab : (st.compGraph (.fivePath p)).Adj a b :=
    (st.compGraph_adj_iff).mpr (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr hsub))
  refine ⟨isVertexPath_iff.mpr
    ⟨by simp [hab.ne], List.isChain_cons_cons.mpr ⟨hab, by simp⟩, by simp⟩, ?_⟩
  intro x hx
  rw [HComp.verts_fivePath]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact p.verts_toSubgraph ▸ hsub.fst_mem
  · exact p.verts_toSubgraph ▸ hsub.snd_mem

/-- Three-vertex contiguous subpath of a $5$-path `p`. -/
theorem RescueState.fivePath_subpath_3 {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {p : FivePathComp G} {a b c : V}
    (hnd : [a, b, c].Nodup) (hab : p.toSubgraph.Adj a b) (hbc : p.toSubgraph.Adj b c) :
    IsVertexPath (st.compGraph (.fivePath p)) [a, b, c] ∧
    (∀ x ∈ [a, b, c], x ∈ (HComp.fivePath p).verts) := by
  have hab' : (st.compGraph (.fivePath p)).Adj a b :=
    (st.compGraph_adj_iff).mpr (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr hab))
  have hbc' : (st.compGraph (.fivePath p)).Adj b c :=
    (st.compGraph_adj_iff).mpr (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr hbc))
  refine ⟨isVertexPath_iff.mpr ⟨hnd, List.isChain_cons_cons.mpr ⟨hab',
    List.isChain_cons_cons.mpr ⟨hbc', by simp⟩⟩, by simp⟩, ?_⟩
  intro x hx
  rw [HComp.verts_fivePath]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact p.verts_toSubgraph ▸ hab.fst_mem
  · exact p.verts_toSubgraph ▸ hab.snd_mem
  · exact p.verts_toSubgraph ▸ hbc.snd_mem

/-- **Lemma 9 (`lemma09`, `main.tex:847`)**: Suppose `Kc` is a $5$-path `v₁ - v₂ - v₃ - v₄ - v₅`.
1. If all `5` anchors are nonzero (`1`- or `2`-anchors), then `compOpt ≥ 17` if one of `v₁, v₃, v₅`
   is a `2`-anchor, and `compOpt ≥ 13` otherwise.
2. If `4` anchors are nonzero (so exactly one is a `0`-anchor), then `compOpt ≥ 15` if one of
   `v₁, v₃, v₅` is a `2`-anchor, and `compOpt ≥ 12` otherwise. -/
theorem lemma09_five_nonzeros [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {p : FivePathComp G} (hKc : st.IsCenter (.fivePath p))
    (h1 : 1 ≤ st.anchorDeg (.fivePath p) p.v₁)
    (h2 : 1 ≤ st.anchorDeg (.fivePath p) p.v₂)
    (h3 : 1 ≤ st.anchorDeg (.fivePath p) p.v₃)
    (h4 : 1 ≤ st.anchorDeg (.fivePath p) p.v₄)
    (h5 : 1 ≤ st.anchorDeg (.fivePath p) p.v₅) :
    (st.anchorDeg (.fivePath p) p.v₁ = 2 ∨ st.anchorDeg (.fivePath p) p.v₃ = 2 ∨
      st.anchorDeg (.fivePath p) p.v₅ = 2 → 17 ≤ st.compOpt (.fivePath p)) ∧
    13 ≤ st.compOpt (.fivePath p) := by
  have hnd := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hv₁ : p.v₁ ∈ (HComp.fivePath p).verts := by
    simp [HComp.verts_fivePath, FivePathComp.verts_eq]
  have hv₂ : p.v₂ ∈ (HComp.fivePath p).verts := by
    simp [HComp.verts_fivePath, FivePathComp.verts_eq]
  have hv₃ : p.v₃ ∈ (HComp.fivePath p).verts := by
    simp [HComp.verts_fivePath, FivePathComp.verts_eq]
  have hv₄ : p.v₄ ∈ (HComp.fivePath p).verts := by
    simp [HComp.verts_fivePath, FivePathComp.verts_eq]
  have hv₅ : p.v₅ ∈ (HComp.fivePath p).verts := by
    simp [HComp.verts_fivePath, FivePathComp.verts_eq]
  have ⟨h12_vp, h12_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₁₂
  have ⟨h23_vp, h23_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₂₃
  have ⟨h34_vp, h34_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₃₄
  have ⟨h45_vp, h45_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₄₅
  have h345_nd : [p.v₃, p.v₄, p.v₅].Nodup := by simp [hnd.2.2.1.1, hnd.2.2.1.2, hnd.2.2.2.1]
  have ⟨h345_vp, h345_sub⟩ := st.fivePath_subpath_3 h345_nd p.toSubgraph_adj₃₄ p.toSubgraph_adj₄₅
  constructor
  · rintro (hd1 | hd3 | hd5)
    · -- `v₁` is a 2-anchor: `P_{v₁}` (≥5) + bridge `[v₂,v₃]` (≥6) + bridge `[v₄,v₅]` (≥6) = 17.
      obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ := st.exists_anchorP hKc hd1
      obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
        st.exists_bridge_path hKc h23_vp h23_sub rfl rfl hnd.2.1.1 h2 h3
      obtain ⟨l₃, hl₃_vp, hl₃_len, hl₃_reg⟩ :=
        st.exists_bridge_path hKc h45_vp h45_sub rfl rfl hnd.2.2.2.1 h4 h5
      have hge := st.compOpt_ge_of_disjoint_regions hKc
        [(l₁, {p.v₁}), (l₂, {x | x ∈ [p.v₂, p.v₃]}), (l₃, {x | x ∈ [p.v₄, p.v₅]})]
        (by
          intro item hitem
          rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hitem
          rcases hitem with rfl | rfl | rfl <;> dsimp only
          · exact ⟨hl₁_vp, by omega, by simpa using hv₁, hl₁_reg⟩
          · exact ⟨hl₂_vp, by simp at hl₂_len; omega, fun x hx => h23_sub x hx, hl₂_reg⟩
          · exact ⟨hl₃_vp, by simp at hl₃_len; omega, fun x hx => h45_sub x hx, hl₃_reg⟩)
        (by
          refine list_pairwise_three ?_ ?_ ?_ <;> rw [Set.disjoint_left] <;> intro x hx₁ hx₂ <;>
            simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons,
              List.not_mem_nil, or_false] at hx₁ hx₂
          · subst hx₁; rcases hx₂ with h | h
            · exact hnd.1.1 h
            · exact hnd.1.2.1 h
          · subst hx₁; rcases hx₂ with h | h
            · exact hnd.1.2.2.1 h
            · exact hnd.1.2.2.2 h
          · rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
            · exact hnd.2.1.2.1 h
            · exact hnd.2.1.2.2 h
            · exact hnd.2.2.1.1 h
            · exact hnd.2.2.1.2 h)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at hge hl₂_len hl₃_len
      omega
    · -- `v₃` is a 2-anchor: bridge `[v₁,v₂]` (≥6) + `P_{v₃}` (≥5) + bridge `[v₄,v₅]` (≥6) = 17.
      obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
        st.exists_bridge_path hKc h12_vp h12_sub rfl rfl hnd.1.1 h1 h2
      obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ := st.exists_anchorP hKc hd3
      obtain ⟨l₃, hl₃_vp, hl₃_len, hl₃_reg⟩ :=
        st.exists_bridge_path hKc h45_vp h45_sub rfl rfl hnd.2.2.2.1 h4 h5
      have hge := st.compOpt_ge_of_disjoint_regions hKc
        [(l₁, {x | x ∈ [p.v₁, p.v₂]}), (l₂, {p.v₃}), (l₃, {x | x ∈ [p.v₄, p.v₅]})]
        (by
          intro item hitem
          rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hitem
          rcases hitem with rfl | rfl | rfl <;> dsimp only
          · exact ⟨hl₁_vp, by simp at hl₁_len; omega, fun x hx => h12_sub x hx, hl₁_reg⟩
          · exact ⟨hl₂_vp, by omega, by simpa using hv₃, hl₂_reg⟩
          · exact ⟨hl₃_vp, by simp at hl₃_len; omega, fun x hx => h45_sub x hx, hl₃_reg⟩)
        (by
          refine list_pairwise_three ?_ ?_ ?_ <;> rw [Set.disjoint_left] <;> intro x hx₁ hx₂ <;>
            simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons,
              List.not_mem_nil, or_false] at hx₁ hx₂
          · subst hx₂; rcases hx₁ with h | h
            · exact hnd.1.2.1 h.symm
            · exact hnd.2.1.1 h.symm
          · rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
            · exact hnd.1.2.2.1 h
            · exact hnd.1.2.2.2 h
            · exact hnd.2.1.2.1 h
            · exact hnd.2.1.2.2 h
          · subst hx₁; rcases hx₂ with h | h
            · exact hnd.2.2.1.1 h
            · exact hnd.2.2.1.2 h)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at hge hl₁_len hl₃_len
      omega
    · -- `v₅` is a 2-anchor: bridge `[v₁,v₂]` (≥6) + bridge `[v₃,v₄]` (≥6) + `P_{v₅}` (≥5) = 17.
      obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
        st.exists_bridge_path hKc h12_vp h12_sub rfl rfl hnd.1.1 h1 h2
      obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
        st.exists_bridge_path hKc h34_vp h34_sub rfl rfl hnd.2.2.1.1 h3 h4
      obtain ⟨l₃, hl₃_vp, hl₃_len, hl₃_reg⟩ := st.exists_anchorP hKc hd5
      have hge := st.compOpt_ge_of_disjoint_regions hKc
        [(l₁, {x | x ∈ [p.v₁, p.v₂]}), (l₂, {x | x ∈ [p.v₃, p.v₄]}), (l₃, {p.v₅})]
        (by
          intro item hitem
          rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hitem
          rcases hitem with rfl | rfl | rfl <;> dsimp only
          · exact ⟨hl₁_vp, by simp at hl₁_len; omega, fun x hx => h12_sub x hx, hl₁_reg⟩
          · exact ⟨hl₂_vp, by simp at hl₂_len; omega, fun x hx => h34_sub x hx, hl₂_reg⟩
          · exact ⟨hl₃_vp, by omega, by simpa using hv₅, hl₃_reg⟩)
        (by
          refine list_pairwise_three ?_ ?_ ?_ <;> rw [Set.disjoint_left] <;> intro x hx₁ hx₂ <;>
            simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons,
              List.not_mem_nil, or_false] at hx₁ hx₂
          · rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
            · exact hnd.1.2.1 h
            · exact hnd.1.2.2.1 h
            · exact hnd.2.1.1 h
            · exact hnd.2.1.2.1 h
          · subst hx₂; rcases hx₁ with h | h
            · exact hnd.1.2.2.2 h.symm
            · exact hnd.2.1.2.2 h.symm
          · subst hx₂; rcases hx₁ with h | h
            · exact hnd.2.2.1.2 h.symm
            · exact hnd.2.2.2.1 h.symm)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at hge hl₁_len hl₂_len
      omega
  · -- General bound `≥ 13`: bridge `[v₁,v₂]` (≥6) + bridge `[v₃,v₄,v₅]` (≥7) = 13.
    obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
      st.exists_bridge_path hKc h12_vp h12_sub rfl rfl hnd.1.1 h1 h2
    obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
      st.exists_bridge_path hKc h345_vp h345_sub rfl rfl hnd.2.2.1.2 h3 h5
    have hge := st.compOpt_ge_of_disjoint_regions hKc
      [(l₁, {x | x ∈ [p.v₁, p.v₂]}), (l₂, {x | x ∈ [p.v₃, p.v₄, p.v₅]})]
      (by
        intro item hitem
        rw [List.mem_cons, List.mem_singleton] at hitem
        rcases hitem with rfl | rfl <;> dsimp only
        · exact ⟨hl₁_vp, by simp at hl₁_len; omega, fun x hx => h12_sub x hx, hl₁_reg⟩
        · exact ⟨hl₂_vp, by simp at hl₂_len; omega, fun x hx => h345_sub x hx, hl₂_reg⟩)
      (by
        rw [List.pairwise_pair]; dsimp only
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h | h
        · exact hnd.1.2.1 h
        · exact hnd.1.2.2.1 h
        · exact hnd.1.2.2.2 h
        · exact hnd.2.1.1 h
        · exact hnd.2.1.2.1 h
        · exact hnd.2.1.2.2 h)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at hge hl₁_len hl₂_len
    omega

/-- Helper: given any edge `[a, b]` of a $5$-path `p` where at least one of `a, b` has degree
`≥ 1`, there is a `4⁺`-path inside `anchorRegion {a, b}`, and a `6⁺`-path if both have degree
`≥ 1`. -/
theorem RescueState.fivePath_edge_path {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {p : FivePathComp G} (hKc : st.IsCenter (.fivePath p))
    {a b : V} (hab : p.toSubgraph.Adj a b)
    (h1 : 1 ≤ st.anchorDeg (.fivePath p) a ∨ 1 ≤ st.anchorDeg (.fivePath p) b) :
    ∃ l : List V, IsVertexPath (st.compGraph (.fivePath p)) l ∧
      4 ≤ l.length ∧ ∀ x ∈ l, x ∈ st.anchorRegion (.fivePath p) {x | x ∈ [a, b]} := by
  have ⟨hab_vp, hab_sub⟩ := st.fivePath_subpath_2 hab
  have ⟨hba_vp, hba_sub⟩ := st.fivePath_subpath_2 hab.symm
  rcases h1 with ha | hb
  · obtain ⟨l, hlvp, hllen, hlreg⟩ := st.exists_extend_path hKc hab_vp hab_sub rfl ha
    exact ⟨l, hlvp, by simp only [List.length_cons, List.length_nil] at hllen; omega, hlreg⟩
  · obtain ⟨l, hlvp, hllen, hlreg⟩ := st.exists_extend_path hKc hba_vp hba_sub rfl hb
    refine ⟨l, hlvp, by simp only [List.length_cons, List.length_nil] at hllen; omega,
      fun x hx => ?_⟩
    have hset : ({y : V | y ∈ [b, a]} : Set V) = {y : V | y ∈ [a, b]} := by
      ext y; simp [or_comm]
    rw [← hset]
    exact hlreg x hx

/-- **Lemma 9(2) (`lemma09`, `main.tex:856`)**: If `Kc` is a $5$-path and at least `4` anchors
are nonzero, then `compOpt ≥ 15` if one of `v₁, v₃, v₅` is a `2`-anchor, and `compOpt ≥ 12` in all
cases. -/
theorem lemma09_four_nonzeros [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {p : FivePathComp G} (hKc : st.IsCenter (.fivePath p))
    (h4nz : 4 ≤ (if 1 ≤ st.anchorDeg (.fivePath p) p.v₁ then 1 else 0) +
      (if 1 ≤ st.anchorDeg (.fivePath p) p.v₂ then 1 else 0) +
      (if 1 ≤ st.anchorDeg (.fivePath p) p.v₃ then 1 else 0) +
      (if 1 ≤ st.anchorDeg (.fivePath p) p.v₄ then 1 else 0) +
      (if 1 ≤ st.anchorDeg (.fivePath p) p.v₅ then 1 else 0)) :
    (st.anchorDeg (.fivePath p) p.v₁ = 2 ∨ st.anchorDeg (.fivePath p) p.v₃ = 2 ∨
      st.anchorDeg (.fivePath p) p.v₅ = 2 → 15 ≤ st.compOpt (.fivePath p)) ∧
    12 ≤ st.compOpt (.fivePath p) := by
  have hnd := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hv₁ : p.v₁ ∈ (HComp.fivePath p).verts := by
    simp [HComp.verts_fivePath, FivePathComp.verts_eq]
  have hv₃ : p.v₃ ∈ (HComp.fivePath p).verts := by
    simp [HComp.verts_fivePath, FivePathComp.verts_eq]
  have hv₅ : p.v₅ ∈ (HComp.fivePath p).verts := by
    simp [HComp.verts_fivePath, FivePathComp.verts_eq]
  have ⟨h12_vp, h12_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₁₂
  have ⟨h23_vp, h23_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₂₃
  have ⟨h34_vp, h34_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₃₄
  have ⟨h45_vp, h45_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₄₅
  have h123_nd : [p.v₁, p.v₂, p.v₃].Nodup := by simp [hnd.1.1, hnd.1.2.1, hnd.2.1.1]
  have h345_nd : [p.v₃, p.v₄, p.v₅].Nodup := by simp [hnd.2.2.1.1, hnd.2.2.1.2, hnd.2.2.2.1]
  have ⟨h123_vp, h123_sub⟩ := st.fivePath_subpath_3 h123_nd p.toSubgraph_adj₁₂ p.toSubgraph_adj₂₃
  have ⟨h345_vp, h345_sub⟩ := st.fivePath_subpath_3 h345_nd p.toSubgraph_adj₃₄ p.toSubgraph_adj₄₅
  -- Helper: given a 2-anchor `c` and two disjoint edges `[a₁,b₁]`, `[a₂,b₂]` where at least 3 of
  -- `{a₁, b₁, a₂, b₂}` are nonzero, `opt ≥ 5 + 6 + 4 = 15`.
  have h15_helper : ∀ (c a₁ b₁ a₂ b₂ : V),
      st.anchorDeg (.fivePath p) c = 2 → c ∈ (HComp.fivePath p).verts →
      p.toSubgraph.Adj a₁ b₁ → p.toSubgraph.Adj a₂ b₂ →
      Disjoint ({c} : Set V) {x | x ∈ [a₁, b₁]} →
      Disjoint ({c} : Set V) {x | x ∈ [a₂, b₂]} →
      Disjoint ({x : V | x ∈ [a₁, b₁]} : Set V) {x | x ∈ [a₂, b₂]} →
      3 ≤ (if 1 ≤ st.anchorDeg (.fivePath p) a₁ then 1 else 0) +
          (if 1 ≤ st.anchorDeg (.fivePath p) b₁ then 1 else 0) +
          (if 1 ≤ st.anchorDeg (.fivePath p) a₂ then 1 else 0) +
          (if 1 ≤ st.anchorDeg (.fivePath p) b₂ then 1 else 0) →
      15 ≤ st.compOpt (.fivePath p) := by
    intro c a₁ b₁ a₂ b₂ hdc hc hab₁ hab₂ hd_c1 hd_c2 hd_12 h3nz
    obtain ⟨lp, hlp_vp, hlp_len, hlp_reg⟩ := st.exists_anchorP hKc hdc
    have ⟨he1_vp, he1_sub⟩ := st.fivePath_subpath_2 hab₁
    have ⟨he2_vp, he2_sub⟩ := st.fivePath_subpath_2 hab₂
    by_cases hboth1 : 1 ≤ st.anchorDeg (.fivePath p) a₁ ∧ 1 ≤ st.anchorDeg (.fivePath p) b₁
    · obtain ⟨l1, hl1_vp, hl1_len, hl1_reg⟩ :=
        st.exists_bridge_path hKc he1_vp he1_sub rfl rfl hab₁.ne hboth1.1 hboth1.2
      have h2or : 1 ≤ st.anchorDeg (.fivePath p) a₂ ∨ 1 ≤ st.anchorDeg (.fivePath p) b₂ := by
        by_contra h; push Not at h
        have ha2 : ¬(1 ≤ st.anchorDeg (.fivePath p) a₂) := by omega
        have hb2 : ¬(1 ≤ st.anchorDeg (.fivePath p) b₂) := by omega
        simp only [ha2, hb2, ↓reduceIte] at h3nz
        split_ifs at h3nz <;> omega
      obtain ⟨l2, hl2_vp, hl2_len, hl2_reg⟩ := st.fivePath_edge_path hKc hab₂ h2or
      have hge := st.compOpt_ge_of_disjoint_regions hKc
        [(lp, {c}), (l1, {x | x ∈ [a₁, b₁]}), (l2, {x | x ∈ [a₂, b₂]})]
        (by
          intro item hitem
          rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hitem
          rcases hitem with rfl | rfl | rfl <;> dsimp only
          · exact ⟨hlp_vp, by omega, by simpa using hc, hlp_reg⟩
          · exact ⟨hl1_vp, by simp only [List.length_cons, List.length_nil] at hl1_len; omega,
            fun x hx => he1_sub x hx, hl1_reg⟩
          · exact ⟨hl2_vp, hl2_len, fun x hx => he2_sub x hx, hl2_reg⟩)
        (by
          exact list_pairwise_three hd_c1 hd_c2 hd_12)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at hge hl1_len
      omega
    · have h1or : 1 ≤ st.anchorDeg (.fivePath p) a₁ ∨ 1 ≤ st.anchorDeg (.fivePath p) b₁ := by
        by_contra h; push Not at h
        have ha1 : ¬(1 ≤ st.anchorDeg (.fivePath p) a₁) := by omega
        have hb1 : ¬(1 ≤ st.anchorDeg (.fivePath p) b₁) := by omega
        simp only [ha1, hb1, ↓reduceIte] at h3nz
        split_ifs at h3nz <;> omega
      have hboth2 : 1 ≤ st.anchorDeg (.fivePath p) a₂ ∧ 1 ≤ st.anchorDeg (.fivePath p) b₂ := by
        by_contra h
        split_ifs at h3nz <;> omega
      obtain ⟨l1, hl1_vp, hl1_len, hl1_reg⟩ := st.fivePath_edge_path hKc hab₁ h1or
      obtain ⟨l2, hl2_vp, hl2_len, hl2_reg⟩ :=
        st.exists_bridge_path hKc he2_vp he2_sub rfl rfl hab₂.ne hboth2.1 hboth2.2
      have hge := st.compOpt_ge_of_disjoint_regions hKc
        [(lp, {c}), (l1, {x | x ∈ [a₁, b₁]}), (l2, {x | x ∈ [a₂, b₂]})]
        (by
          intro item hitem
          rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hitem
          rcases hitem with rfl | rfl | rfl <;> dsimp only
          · exact ⟨hlp_vp, by omega, by simpa using hc, hlp_reg⟩
          · exact ⟨hl1_vp, hl1_len, fun x hx => he1_sub x hx, hl1_reg⟩
          · exact ⟨hl2_vp, by simp only [List.length_cons, List.length_nil] at hl2_len; omega,
            fun x hx => he2_sub x hx, hl2_reg⟩)
        (by
          exact list_pairwise_three hd_c1 hd_c2 hd_12)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at hge hl2_len
      omega
  constructor
  · rintro (hd1 | hd3 | hd5)
    · apply h15_helper p.v₁ p.v₂ p.v₃ p.v₄ p.v₅ hd1 hv₁ p.toSubgraph_adj₂₃ p.toSubgraph_adj₄₅
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with h | h; · exact hnd.1.1 h
        · exact hnd.1.2.1 h
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with h | h; · exact hnd.1.2.2.1 h
        · exact hnd.1.2.2.2 h
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq, List.mem_cons,
        List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hnd.2.1.2.1 h
        · exact hnd.2.1.2.2 h
        · exact hnd.2.2.1.1 h
        · exact hnd.2.2.1.2 h
      · have h1ge : 1 ≤ st.anchorDeg (.fivePath p) p.v₁ := by omega
        simp only [h1ge, ↓reduceIte] at h4nz
        omega
    · apply h15_helper p.v₃ p.v₁ p.v₂ p.v₄ p.v₅ hd3 hv₃ p.toSubgraph_adj₁₂ p.toSubgraph_adj₄₅
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with h | h; · exact hnd.1.2.1 h.symm
        · exact hnd.2.1.1 h.symm
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with h | h; · exact hnd.2.2.1.1 h
        · exact hnd.2.2.1.2 h
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq, List.mem_cons,
        List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hnd.1.2.2.1 h
        · exact hnd.1.2.2.2 h
        · exact hnd.2.1.2.1 h
        · exact hnd.2.1.2.2 h
      · have h3ge : 1 ≤ st.anchorDeg (.fivePath p) p.v₃ := by omega
        simp only [h3ge, ↓reduceIte] at h4nz
        omega
    · apply h15_helper p.v₅ p.v₁ p.v₂ p.v₃ p.v₄ hd5 hv₅ p.toSubgraph_adj₁₂ p.toSubgraph_adj₃₄
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with h | h; · exact hnd.1.2.2.2 h.symm
        · exact hnd.2.1.2.2 h.symm
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with h | h; · exact hnd.2.2.1.2 h.symm
        · exact hnd.2.2.2.1 h.symm
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq, List.mem_cons,
        List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hnd.1.2.1 h
        · exact hnd.1.2.2.1 h
        · exact hnd.2.1.1 h
        · exact hnd.2.1.2.1 h
      · have h5ge : 1 ≤ st.anchorDeg (.fivePath p) p.v₅ := by omega
        simp only [h5ge, ↓reduceIte] at h4nz
        omega
  · -- General bound `≥ 12`: check which single vertex (if any) is a 0-anchor!
    by_cases h1 : 1 ≤ st.anchorDeg (.fivePath p) p.v₁
    · by_cases h2 : 1 ≤ st.anchorDeg (.fivePath p) p.v₂
      · by_cases h3 : 1 ≤ st.anchorDeg (.fivePath p) p.v₃
        · by_cases h4 : 1 ≤ st.anchorDeg (.fivePath p) p.v₄
          · -- `v₁, v₂, v₃, v₄` are all nonzero: `[v₁, v₂]` (6) + `[v₃, v₄]` (6) = 12.
            obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
              st.exists_bridge_path hKc h12_vp h12_sub rfl rfl hnd.1.1 h1 h2
            obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
              st.exists_bridge_path hKc h34_vp h34_sub rfl rfl hnd.2.2.1.1 h3 h4
            have hge := st.compOpt_ge_of_disjoint_regions hKc
              [(l₁, {x | x ∈ [p.v₁, p.v₂]}), (l₂, {x | x ∈ [p.v₃, p.v₄]})]
              (by
                intro item hitem
                rw [List.mem_cons, List.mem_singleton] at hitem
                rcases hitem with rfl | rfl <;> dsimp only
                · exact ⟨hl₁_vp, by simp at hl₁_len; omega, fun x hx => h12_sub x hx, hl₁_reg⟩
                · exact ⟨hl₂_vp, by simp at hl₂_len; omega, fun x hx => h34_sub x hx, hl₂_reg⟩)
              (by
                rw [List.pairwise_pair]; dsimp only
                rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq,
                  List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
                rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                · exact hnd.1.2.1 h
                · exact hnd.1.2.2.1 h
                · exact hnd.2.1.1 h
                · exact hnd.2.1.2.1 h)
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
              List.length_nil] at hge hl₁_len hl₂_len
            omega
          · -- `v₄` is 0-anchor (`v₁,v₂,v₃,v₅` nonzero): `[v₁,v₂]` (6) + `[v₃,v₄,v₅]` (7) = 13.
            have h5 : 1 ≤ st.anchorDeg (.fivePath p) p.v₅ := by
              by_contra h5; simp only [h1, h2, h3, h4, h5, ↓reduceIte] at h4nz; omega
            obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
              st.exists_bridge_path hKc h12_vp h12_sub rfl rfl hnd.1.1 h1 h2
            obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
              st.exists_bridge_path hKc h345_vp h345_sub rfl rfl hnd.2.2.1.2 h3 h5
            have hge := st.compOpt_ge_of_disjoint_regions hKc
              [(l₁, {x | x ∈ [p.v₁, p.v₂]}), (l₂, {x | x ∈ [p.v₃, p.v₄, p.v₅]})]
              (by
                intro item hitem
                rw [List.mem_cons, List.mem_singleton] at hitem
                rcases hitem with rfl | rfl <;> dsimp only
                · exact ⟨hl₁_vp, by simp at hl₁_len; omega, fun x hx => h12_sub x hx, hl₁_reg⟩
                · exact ⟨hl₂_vp, by simp at hl₂_len; omega, fun x hx => h345_sub x hx, hl₂_reg⟩)
              (by
                rw [List.pairwise_pair]; dsimp only
                rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq,
                  List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
                rcases hx1 with rfl | rfl <;> rcases hx2 with h | h | h
                · exact hnd.1.2.1 h
                · exact hnd.1.2.2.1 h
                · exact hnd.1.2.2.2 h
                · exact hnd.2.1.1 h
                · exact hnd.2.1.2.1 h
                · exact hnd.2.1.2.2 h)
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
              List.length_nil] at hge hl₁_len hl₂_len
            omega
        · -- `v₃` is 0-anchor (`v₁,v₂,v₄,v₅` nonzero): `[v₁,v₂]` (6) + `[v₄,v₅]` (6) = 12.
          have h4 : 1 ≤ st.anchorDeg (.fivePath p) p.v₄ := by
            by_contra h4; simp only [h1, h2, h3, h4,
              ↓reduceIte] at h4nz; split_ifs at h4nz <;> omega
          have h5 : 1 ≤ st.anchorDeg (.fivePath p) p.v₅ := by
            by_contra h5; simp only [h1, h2, h3, h4, h5, ↓reduceIte] at h4nz; omega
          obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
            st.exists_bridge_path hKc h12_vp h12_sub rfl rfl hnd.1.1 h1 h2
          obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
            st.exists_bridge_path hKc h45_vp h45_sub rfl rfl hnd.2.2.2.1 h4 h5
          have hge := st.compOpt_ge_of_disjoint_regions hKc
            [(l₁, {x | x ∈ [p.v₁, p.v₂]}), (l₂, {x | x ∈ [p.v₄, p.v₅]})]
            (by
              intro item hitem
              rw [List.mem_cons, List.mem_singleton] at hitem
              rcases hitem with rfl | rfl <;> dsimp only
              · exact ⟨hl₁_vp, by simp at hl₁_len; omega, fun x hx => h12_sub x hx, hl₁_reg⟩
              · exact ⟨hl₂_vp, by simp at hl₂_len; omega, fun x hx => h45_sub x hx, hl₂_reg⟩)
            (by
              rw [List.pairwise_pair]; dsimp only
              rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq, List.mem_cons,
                List.not_mem_nil, or_false] at hx1 hx2
              rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
              · exact hnd.1.2.2.1 h
              · exact hnd.1.2.2.2 h
              · exact hnd.2.1.2.1 h
              · exact hnd.2.1.2.2 h)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
            List.length_nil] at hge hl₁_len hl₂_len
          omega
      · -- `v₂` is 0-anchor (`v₁,v₃,v₄,v₅` nonzero): `[v₁,v₂,v₃]` (7) + `[v₄,v₅]` (6) = 13.
        have h3 : 1 ≤ st.anchorDeg (.fivePath p) p.v₃ := by
          by_contra h3; simp only [h1, h2, h3, ↓reduceIte] at h4nz; split_ifs at h4nz <;> omega
        have h4 : 1 ≤ st.anchorDeg (.fivePath p) p.v₄ := by
          by_contra h4; simp only [h1, h2, h3, h4, ↓reduceIte] at h4nz; split_ifs at h4nz <;> omega
        have h5 : 1 ≤ st.anchorDeg (.fivePath p) p.v₅ := by
          by_contra h5; simp only [h1, h2, h3, h4, h5, ↓reduceIte] at h4nz; omega
        obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
          st.exists_bridge_path hKc h123_vp h123_sub rfl rfl hnd.1.2.1 h1 h3
        obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
          st.exists_bridge_path hKc h45_vp h45_sub rfl rfl hnd.2.2.2.1 h4 h5
        have hge := st.compOpt_ge_of_disjoint_regions hKc
          [(l₁, {x | x ∈ [p.v₁, p.v₂, p.v₃]}), (l₂, {x | x ∈ [p.v₄, p.v₅]})]
          (by
            intro item hitem
            rw [List.mem_cons, List.mem_singleton] at hitem
            rcases hitem with rfl | rfl <;> dsimp only
            · exact ⟨hl₁_vp, by simp at hl₁_len; omega, fun x hx => h123_sub x hx, hl₁_reg⟩
            · exact ⟨hl₂_vp, by simp at hl₂_len; omega, fun x hx => h45_sub x hx, hl₂_reg⟩)
          (by
            rw [List.pairwise_pair]; dsimp only
            rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq, List.mem_cons,
              List.not_mem_nil, or_false] at hx1 hx2
            rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h
            · exact hnd.1.2.2.1 h
            · exact hnd.1.2.2.2 h
            · exact hnd.2.1.2.1 h
            · exact hnd.2.1.2.2 h
            · exact hnd.2.2.1.1 h
            · exact hnd.2.2.1.2 h)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
          List.length_nil] at hge hl₁_len hl₂_len
        omega
    · -- `v₁` is 0-anchor, so `v₂, v₃, v₄, v₅` are nonzero: `[v₂, v₃]` (6) + `[v₄, v₅]` (6) = 12.
      have h2 : 1 ≤ st.anchorDeg (.fivePath p) p.v₂ := by
        by_contra h2; simp only [h1, h2, ↓reduceIte] at h4nz; split_ifs at h4nz <;> omega
      have h3 : 1 ≤ st.anchorDeg (.fivePath p) p.v₃ := by
        by_contra h3; simp only [h1, h2, h3, ↓reduceIte] at h4nz; split_ifs at h4nz <;> omega
      have h4 : 1 ≤ st.anchorDeg (.fivePath p) p.v₄ := by
        by_contra h4; simp only [h1, h2, h3, h4, ↓reduceIte] at h4nz; split_ifs at h4nz <;> omega
      have h5 : 1 ≤ st.anchorDeg (.fivePath p) p.v₅ := by
        by_contra h5; simp only [h1, h2, h3, h4, h5, ↓reduceIte] at h4nz; omega
      obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
        st.exists_bridge_path hKc h23_vp h23_sub rfl rfl hnd.2.1.1 h2 h3
      obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
        st.exists_bridge_path hKc h45_vp h45_sub rfl rfl hnd.2.2.2.1 h4 h5
      have hge := st.compOpt_ge_of_disjoint_regions hKc
        [(l₁, {x | x ∈ [p.v₂, p.v₃]}), (l₂, {x | x ∈ [p.v₄, p.v₅]})]
        (by
          intro item hitem
          rw [List.mem_cons, List.mem_singleton] at hitem
          rcases hitem with rfl | rfl <;> dsimp only
          · exact ⟨hl₁_vp, by simp at hl₁_len; omega, fun x hx => h23_sub x hx, hl₁_reg⟩
          · exact ⟨hl₂_vp, by simp at hl₂_len; omega, fun x hx => h45_sub x hx, hl₂_reg⟩)
        (by
          rw [List.pairwise_pair]; dsimp only
          rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq, List.mem_cons,
            List.not_mem_nil, or_false] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exact hnd.2.1.2.1 h
          · exact hnd.2.1.2.2 h
          · exact hnd.2.2.1.1 h
          · exact hnd.2.2.1.2 h)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at hge hl₁_len hl₂_len
      omega

end Notation07AndLemma09

end Papers.arxiv_2304_12779
