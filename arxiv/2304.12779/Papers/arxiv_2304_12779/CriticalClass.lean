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

public import Papers.arxiv_2304_12779.AnchorPaths

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Classification of Critical Components, Part I (Definition 8 and Lemmas 10–12)

This module formalizes **Definition 8 (`def08`, `main.tex:815`)** and **Lemmas 10–12
(`lemma10`–`lemma12`, `main.tex:893–1080`)** of Gong–Chen–Lin–Zhan (`arXiv:2304.12779`), classifying
all raw-critical components with `0`, `≥ 3`, or `2` `2`-anchors (Figure 1, multi-`2`-anchor cases).
See `CriticalClass13.lean` for **Lemma 13** (the `1`-`2`-anchor cases).

## Main definitions

- `RescueState.IsRawCritical`: Definition 8 (`14 * compOpt st Kc ≤ 11 * compS st Kc`, i.e.,
  `s(K) / opt(K) ≥ 14 / 11`).
- `RescueState.twoAnchorCount`: number of `2`-anchors of a center element `Kc`.
- `IsFig1FourteenTuple`: the 5 two-`2`-anchor structures with `s(K) = 14` in Figure 1 (up to
  left–right reversal of the $5$-path).

## Main results

- `lemma10`: components with `0` `2`-anchors satisfy `11 * s < 14 * opt` (not raw-critical).
- `lemma11`: components with `≥ 3` `2`-anchors satisfy parts 1–3 and are not raw-critical.
- `lemma12_edge`, `lemma12_fivePath`: complete classification of `2`-`2`-anchor components.
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section Def08AndHelpers

variable {V : Type*}

/-- **Definition 8 (`def08`, `main.tex:815`)**: A center component `K` of `H + C` is *raw-critical*
if `s(K) / opt(K) ≥ 14 / 11`, i.e., `14 * opt(K) ≤ 11 * s(K)`. -/
def RescueState.IsRawCritical {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : Prop :=
  st.IsCenter Kc ∧ 14 * st.compOpt Kc ≤ 11 * st.compS Kc

/-- Characterization of `RescueState.IsRawCritical`. -/
theorem RescueState.isRawCritical_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc : HComp G} :
    st.IsRawCritical Kc ↔ st.IsCenter Kc ∧ 14 * st.compOpt Kc ≤ 11 * st.compS Kc := by rfl

/-- If `11 * s(K) < 14 * opt(K)`, then `K` is not raw-critical. -/
theorem RescueState.not_isRawCritical_of_lt {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc : HComp G} (h : 11 * st.compS Kc < 14 * st.compOpt Kc) :
    ¬st.IsRawCritical Kc := fun hc => by have := (st.isRawCritical_iff.mp hc).2; omega

/-- Number of `2`-anchors in the component `K` centered at `Kc`. -/
noncomputable def RescueState.twoAnchorCount {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : ℕ :=
  {a : V | Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2}.ncard

/-- Exact formula for `twoAnchorCount` on a $5$-path center. -/
theorem RescueState.twoAnchorCount_fivePath {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (p : FivePathComp G) :
    st.twoAnchorCount (.fivePath p) =
      (if st.anchorDeg (.fivePath p) p.v₁ = 2 then 1 else 0) +
      (if st.anchorDeg (.fivePath p) p.v₂ = 2 then 1 else 0) +
      (if st.anchorDeg (.fivePath p) p.v₃ = 2 then 1 else 0) +
      (if st.anchorDeg (.fivePath p) p.v₄ = 2 then 1 else 0) +
      (if st.anchorDeg (.fivePath p) p.v₅ = 2 then 1 else 0) := by
  classical
  have hnd := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  let s : Finset V := {p.v₁, p.v₂, p.v₃, p.v₄, p.v₅}
  have heq : {a : V | (HComp.fivePath p).IsAnchor a ∧ st.anchorDeg (.fivePath p) a = 2} =
      ((s.filter fun a => st.anchorDeg (.fivePath p) a = 2) : Set V) := by
    ext x
    simp [s, HComp.isAnchor_fivePath_iff, FivePathComp.verts_eq]
  rw [RescueState.twoAnchorCount, heq, Set.ncard_coe_finset, Finset.card_filter]
  dsimp only [s]
  rw [Finset.sum_insert (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2]),
    Finset.sum_insert (by simp [hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2]),
    Finset.sum_insert (by simp [hnd.2.2.1.1, hnd.2.2.1.2]),
    Finset.sum_insert (by simp [hnd.2.2.2.1]), Finset.sum_singleton]
  omega

/-- Exact formula for `twoAnchorCount` on an edge center. -/
theorem RescueState.twoAnchorCount_edge {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (e : EdgeComp G) :
    st.twoAnchorCount (.edge e) =
      (if st.anchorDeg (.edge e) e.v = 2 then 1 else 0) +
      (if st.anchorDeg (.edge e) e.w = 2 then 1 else 0) := by
  classical
  let s : Finset V := {e.v, e.w}
  have heq : {a : V | (HComp.edge e).IsAnchor a ∧ st.anchorDeg (.edge e) a = 2} =
      ((s.filter fun a => st.anchorDeg (.edge e) a = 2) : Set V) := by
    ext x; simp [s, HComp.isAnchor_edge_iff, EdgeComp.verts_eq]
  rw [RescueState.twoAnchorCount, heq, Set.ncard_coe_finset, Finset.card_filter]
  dsimp only [s]
  rw [Finset.sum_pair e.adj.ne]

/-- Exact formula for `twoAnchorCount` on a star center. -/
theorem RescueState.twoAnchorCount_star {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (c mSat : V) (extraSats : Set V)
    (hne : extraSats.Nonempty) (hcn : c ∉ extraSats) (hmn : mSat ∉ extraSats)
    (hcm : G.Adj c mSat) (hextra : ∀ u ∈ extraSats, G.Adj c u) :
    st.twoAnchorCount (.star c mSat extraSats hne hcn hmn hcm hextra) =
      if st.anchorDeg (.star c mSat extraSats hne hcn hmn hcm hextra) c = 2 then 1 else 0 := by
  classical
  let Kst : HComp G := .star c mSat extraSats hne hcn hmn hcm hextra
  let s : Finset V := {c}
  have heq : {a : V | Kst.IsAnchor a ∧ st.anchorDeg Kst a = 2} =
      ((s.filter fun a => st.anchorDeg Kst a = 2) : Set V) := by
    ext x; simp [s, Kst, HComp.isAnchor_star_iff]
  rw [RescueState.twoAnchorCount, heq, Set.ncard_coe_finset, Finset.card_filter]
  simp only [s, Kst, Finset.sum_singleton]

/-- Elementary degree identity: for `d ≤ 2`,
`(if 1 ≤ d then 1 else 0) + (if d = 2 then 1 else 0) = d`. -/
theorem nz_add_two_eq {d : ℕ} (hd : d ≤ 2) :
    (if 1 ≤ d then 1 else 0) + (if d = 2 then 1 else 0) = d := by
  split_ifs <;> omega

/-- Any $5$-path component `p` satisfies `5 ≤ compOpt (.fivePath p)`. -/
theorem RescueState.fivePath_opt_ge_five [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (p : FivePathComp G) :
    5 ≤ st.compOpt (.fivePath p) := by
  have hvp : IsVertexPath (st.compGraph (.fivePath p)) [p.v₁, p.v₂, p.v₃, p.v₄, p.v₅] := by
    rw [isVertexPath_iff]
    refine ⟨p.nodup, ?_, by simp⟩
    have h12 : (st.compGraph (.fivePath p)).Adj p.v₁ p.v₂ :=
      (st.compGraph_adj_iff).mpr
        (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr p.toSubgraph_adj₁₂))
    have h23 : (st.compGraph (.fivePath p)).Adj p.v₂ p.v₃ :=
      (st.compGraph_adj_iff).mpr
        (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr p.toSubgraph_adj₂₃))
    have h34 : (st.compGraph (.fivePath p)).Adj p.v₃ p.v₄ :=
      (st.compGraph_adj_iff).mpr
        (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr p.toSubgraph_adj₃₄))
    have h45 : (st.compGraph (.fivePath p)).Adj p.v₄ p.v₅ :=
      (st.compGraph_adj_iff).mpr
        (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr p.toSubgraph_adj₄₅))
    exact List.isChain_cons_cons.mpr ⟨h12, List.isChain_cons_cons.mpr ⟨h23,
      List.isChain_cons_cons.mpr ⟨h34, List.isChain_cons_cons.mpr ⟨h45, by simp⟩⟩⟩⟩
  have hge := opt_ge_sum_of_disjoint_vertexPaths [[p.v₁, p.v₂, p.v₃, p.v₄, p.v₅]]
    (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact ⟨hvp, by simp⟩)
    (by simp)
  rw [RescueState.compOpt_eq]
  simpa using hge

/-- Full $5$-path vertex-path helper in `st.compGraph (.fivePath p)`. -/
theorem fivePath_full_vp {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (p : FivePathComp G) :
    IsVertexPath (st.compGraph (.fivePath p)) [p.v₁, p.v₂, p.v₃, p.v₄, p.v₅] ∧
    (∀ x ∈ [p.v₁, p.v₂, p.v₃, p.v₄, p.v₅], x ∈ (HComp.fivePath p).verts) := by
  have h12 : (st.compGraph (.fivePath p)).Adj p.v₁ p.v₂ :=
    (st.compGraph_adj_iff).mpr (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr p.toSubgraph_adj₁₂))
  have h23 : (st.compGraph (.fivePath p)).Adj p.v₂ p.v₃ :=
    (st.compGraph_adj_iff).mpr (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr p.toSubgraph_adj₂₃))
  have h34 : (st.compGraph (.fivePath p)).Adj p.v₃ p.v₄ :=
    (st.compGraph_adj_iff).mpr (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr p.toSubgraph_adj₃₄))
  have h45 : (st.compGraph (.fivePath p)).Adj p.v₄ p.v₅ :=
    (st.compGraph_adj_iff).mpr (Or.inl ((HComp.toSubgraph_fivePath_adj_iff).mpr p.toSubgraph_adj₄₅))
  refine ⟨isVertexPath_iff.mpr ⟨p.nodup,
    List.isChain_cons_cons.mpr ⟨h12, List.isChain_cons_cons.mpr ⟨h23,
      List.isChain_cons_cons.mpr ⟨h34, List.isChain_cons_cons.mpr ⟨h45, by simp⟩⟩⟩⟩,
    by simp⟩, ?_⟩
  intro x hx
  rw [HComp.verts_fivePath, FivePathComp.verts_eq]
  simpa using hx

/-- Helper: any single `4⁺`-vertex-path in `compGraph Kc` lower-bounds `compOpt Kc` by its
length. -/
private theorem compOpt_ge_of_vertexPath [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} {l : List V}
    (hlvp : IsVertexPath (st.compGraph Kc) l) (hlen : 4 ≤ l.length) :
    l.length ≤ st.compOpt Kc := by
  have hge := opt_ge_sum_of_disjoint_vertexPaths [l]
    (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨hlvp, hlen⟩)
    (by simp)
  rw [RescueState.compOpt_eq]
  simpa using hge

/-- If an endpoint (`v₁` or `v₅`) of a $5$-path `p` is nonzero, then `7 ≤ compOpt (.fivePath p)`. -/
theorem RescueState.fivePath_opt_ge_seven_of_end_nz [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p))
    (h : 1 ≤ st.anchorDeg (.fivePath p) p.v₁ ∨ 1 ≤ st.anchorDeg (.fivePath p) p.v₅) :
    7 ≤ st.compOpt (.fivePath p) := by
  obtain ⟨hvp, hsub⟩ := fivePath_full_vp st p
  rcases h with h1 | h5
  · obtain ⟨l, hlvp, hllen, _⟩ := st.exists_extend_path hKc hvp hsub rfl h1
    have h7 : 7 ≤ l.length := by simpa using hllen
    exact h7.trans (compOpt_ge_of_vertexPath st hlvp (by omega))
  · have hrev := hvp.reverse
    have hrev_sub : ∀ x ∈ [p.v₁, p.v₂, p.v₃, p.v₄, p.v₅].reverse, x ∈ (HComp.fivePath p).verts :=
      fun x hx => hsub x (List.mem_reverse.mp hx)
    obtain ⟨l, hlvp, hllen, _⟩ := st.exists_extend_path hKc hrev hrev_sub rfl h5
    have h7 : 7 ≤ l.length := by simpa using hllen
    exact h7.trans (compOpt_ge_of_vertexPath st hlvp (by omega))

/-- If both endpoints `v₁` and `v₅` of a $5$-path `p` are nonzero, then
`9 ≤ compOpt (.fivePath p)`. -/
theorem RescueState.fivePath_opt_ge_nine_of_both_ends_nz [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p))
    (h1 : 1 ≤ st.anchorDeg (.fivePath p) p.v₁) (h5 : 1 ≤ st.anchorDeg (.fivePath p) p.v₅) :
    9 ≤ st.compOpt (.fivePath p) := by
  have hnd := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨hvp, hsub⟩ := fivePath_full_vp st p
  obtain ⟨l, hlvp, hllen, _⟩ := st.exists_bridge_path hKc hvp hsub rfl rfl hnd.1.2.2.2 h1 h5
  have h9 : 9 ≤ l.length := by simpa using hllen
  exact h9.trans (compOpt_ge_of_vertexPath st hlvp (by omega))

/-- If `v₂` or `v₄` of a $5$-path `p` is nonzero, then `6 ≤ compOpt (.fivePath p)` (connecting
`Q_{v₂}` to the 4-subpath `[v₂, v₃, v₄, v₅]`, or symmetrically `Q_{v₄}` to `[v₄, v₃, v₂, v₁]`). -/
theorem RescueState.fivePath_opt_ge_six_of_internal_nz [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p))
    (h : 1 ≤ st.anchorDeg (.fivePath p) p.v₂ ∨ 1 ≤ st.anchorDeg (.fivePath p) p.v₄) :
    6 ≤ st.compOpt (.fivePath p) := by
  obtain ⟨hvp, hsub⟩ := fivePath_full_vp st p
  rcases h with h2 | h4
  · have hdrop : IsVertexPath (st.compGraph (.fivePath p)) [p.v₂, p.v₃, p.v₄, p.v₅] :=
      hvp.drop (n := 1) (by simp)
    have hdrop_sub : ∀ x ∈ [p.v₂, p.v₃, p.v₄, p.v₅], x ∈ (HComp.fivePath p).verts :=
      fun x hx => hsub x (List.mem_cons_of_mem p.v₁ hx)
    obtain ⟨l, hlvp, hllen, _⟩ := st.exists_extend_path hKc hdrop hdrop_sub rfl h2
    have h6 : 6 ≤ l.length := by simpa using hllen
    exact h6.trans (compOpt_ge_of_vertexPath st hlvp (by omega))
  · have htake : IsVertexPath (st.compGraph (.fivePath p)) [p.v₄, p.v₃, p.v₂, p.v₁] :=
      (hvp.take (n := 4) (by omega)).reverse
    have htake_sub : ∀ x ∈ [p.v₄, p.v₃, p.v₂, p.v₁], x ∈ (HComp.fivePath p).verts := by
      intro x hx; apply hsub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto
    obtain ⟨l, hlvp, hllen, _⟩ := st.exists_extend_path hKc htake htake_sub rfl h4
    have h6 : 6 ≤ l.length := by simpa using hllen
    exact h6.trans (compOpt_ge_of_vertexPath st hlvp (by omega))

/-- If at least two of the internal vertices `{v₂, v₃, v₄}` of a $5$-path `p` are nonzero, then
`8 ≤ compOpt (.fivePath p)`. -/
theorem RescueState.fivePath_opt_ge_eight_of_two_internal_nz [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p))
    (h : (1 ≤ st.anchorDeg (.fivePath p) p.v₂ ∧ 1 ≤ st.anchorDeg (.fivePath p) p.v₃) ∨
         (1 ≤ st.anchorDeg (.fivePath p) p.v₂ ∧ 1 ≤ st.anchorDeg (.fivePath p) p.v₄) ∨
         (1 ≤ st.anchorDeg (.fivePath p) p.v₃ ∧ 1 ≤ st.anchorDeg (.fivePath p) p.v₄)) :
    8 ≤ st.compOpt (.fivePath p) := by
  have hnd := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have ⟨_, h12_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₁₂
  have ⟨_, h23_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₂₃
  have ⟨_, h34_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₃₄
  have ⟨_, h45_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₄₅
  rcases h with ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
  · -- `[v₁, v₂]` (4) + `[v₃, v₄]` (4) = 8.
    obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
      st.fivePath_edge_path hKc p.toSubgraph_adj₁₂ (Or.inr h2)
    obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
      st.fivePath_edge_path hKc p.toSubgraph_adj₃₄ (Or.inl h3)
    have hge := st.compOpt_ge_of_disjoint_regions hKc
      [(l₁, {x | x ∈ [p.v₁, p.v₂]}), (l₂, {x | x ∈ [p.v₃, p.v₄]})]
      (by
        intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
        rcases hitem with rfl | rfl <;> dsimp only
        · exact ⟨hl₁_vp, hl₁_len, fun x hx => h12_sub x hx, hl₁_reg⟩
        · exact ⟨hl₂_vp, hl₂_len, fun x hx => h34_sub x hx, hl₂_reg⟩)
      (by
        rw [List.pairwise_pair]; dsimp only
        rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq, List.mem_cons,
          List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hnd.1.2.1 h
        · exact hnd.1.2.2.1 h
        · exact hnd.2.1.1 h
        · exact hnd.2.1.2.1 h)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge; omega
  · -- `[v₁, v₂]` (4) + `[v₄, v₅]` (4) = 8.
    obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
      st.fivePath_edge_path hKc p.toSubgraph_adj₁₂ (Or.inr h2)
    obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
      st.fivePath_edge_path hKc p.toSubgraph_adj₄₅ (Or.inl h4)
    have hge := st.compOpt_ge_of_disjoint_regions hKc
      [(l₁, {x | x ∈ [p.v₁, p.v₂]}), (l₂, {x | x ∈ [p.v₄, p.v₅]})]
      (by
        intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
        rcases hitem with rfl | rfl <;> dsimp only
        · exact ⟨hl₁_vp, hl₁_len, fun x hx => h12_sub x hx, hl₁_reg⟩
        · exact ⟨hl₂_vp, hl₂_len, fun x hx => h45_sub x hx, hl₂_reg⟩)
      (by
        rw [List.pairwise_pair]; dsimp only
        rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq, List.mem_cons,
          List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hnd.1.2.2.1 h
        · exact hnd.1.2.2.2 h
        · exact hnd.2.1.2.1 h
        · exact hnd.2.1.2.2 h)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge; omega
  · -- `[v₂, v₃]` (4) + `[v₄, v₅]` (4) = 8.
    obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
      st.fivePath_edge_path hKc p.toSubgraph_adj₂₃ (Or.inr h3)
    obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
      st.fivePath_edge_path hKc p.toSubgraph_adj₄₅ (Or.inl h4)
    have hge := st.compOpt_ge_of_disjoint_regions hKc
      [(l₁, {x | x ∈ [p.v₂, p.v₃]}), (l₂, {x | x ∈ [p.v₄, p.v₅]})]
      (by
        intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
        rcases hitem with rfl | rfl <;> dsimp only
        · exact ⟨hl₁_vp, hl₁_len, fun x hx => h23_sub x hx, hl₁_reg⟩
        · exact ⟨hl₂_vp, hl₂_len, fun x hx => h45_sub x hx, hl₂_reg⟩)
      (by
        rw [List.pairwise_pair]; dsimp only
        rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq, List.mem_cons,
          List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hnd.2.1.2.1 h
        · exact hnd.2.1.2.2 h
        · exact hnd.2.2.1.1 h
        · exact hnd.2.2.1.2 h)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge; omega

/-- Edge center: if at least one endpoint is nonzero, `4 ≤ compOpt (.edge e)`; if both are nonzero,
`6 ≤ compOpt (.edge e)`. -/
theorem RescueState.edge_opt_bounds [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {e : EdgeComp G} (hKc : st.IsCenter (.edge e)) :
    (1 ≤ st.anchorDeg (.edge e) e.v ∨ 1 ≤ st.anchorDeg (.edge e) e.w →
      4 ≤ st.compOpt (.edge e)) ∧
    (1 ≤ st.anchorDeg (.edge e) e.v ∧ 1 ≤ st.anchorDeg (.edge e) e.w →
      6 ≤ st.compOpt (.edge e)) := by
  have he_adj : (st.compGraph (.edge e)).Adj e.v e.w :=
    (st.compGraph_adj_iff).mpr (Or.inl ((HComp.toSubgraph_edge_adj_iff).mpr
      (by rw [EdgeComp.toSubgraph_eq, subgraphOfAdj_adj])))
  have hvw_vp : IsVertexPath (st.compGraph (.edge e)) [e.v, e.w] :=
    isVertexPath_iff.mpr ⟨by simp [e.adj.ne], List.isChain_cons_cons.mpr ⟨he_adj, by simp⟩, by simp⟩
  have hvw_sub : ∀ x ∈ [e.v, e.w], x ∈ (HComp.edge e).verts := by
    intro x hx; rw [HComp.verts_edge, EdgeComp.verts_eq]; simpa using hx
  constructor
  · rintro (hv | hw)
    · obtain ⟨l, hlvp, hllen, _⟩ := st.exists_extend_path hKc hvw_vp hvw_sub rfl hv
      have h4 : 4 ≤ l.length := by simpa using hllen
      exact h4.trans (compOpt_ge_of_vertexPath st hlvp h4)
    · have hwv_vp : IsVertexPath (st.compGraph (.edge e)) [e.w, e.v] := hvw_vp.reverse
      have hwv_sub : ∀ x ∈ [e.w, e.v], x ∈ (HComp.edge e).verts := by
        intro x hx; rw [HComp.verts_edge, EdgeComp.verts_eq]; simp only [List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
      obtain ⟨l, hlvp, hllen, _⟩ := st.exists_extend_path hKc hwv_vp hwv_sub rfl hw
      have h4 : 4 ≤ l.length := by simpa using hllen
      exact h4.trans (compOpt_ge_of_vertexPath st hlvp h4)
  · rintro ⟨hv, hw⟩
    obtain ⟨l, hlvp, hllen, _⟩ := st.exists_bridge_path hKc hvw_vp hvw_sub rfl rfl e.adj.ne hv hw
    have h6 : 6 ≤ l.length := by simpa using hllen
    exact h6.trans (compOpt_ge_of_vertexPath st hlvp (by omega))

/-- Star center: `1 ≤ anchorDeg Kst c` (always true for a star center) implies `4 ≤ compOpt Kst`. -/
theorem RescueState.star_opt_ge_four [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {c mSat : V} {extraSats : Set V}
    {hne : extraSats.Nonempty} {hcn : c ∉ extraSats} {hmn : mSat ∉ extraSats}
    {hcm : G.Adj c mSat} {hextra : ∀ u ∈ extraSats, G.Adj c u}
    (hKc : st.IsCenter (.star c mSat extraSats hne hcn hmn hcm hextra)) :
    4 ≤ st.compOpt (.star c mSat extraSats hne hcn hmn hcm hextra) := by
  let Kst : HComp G := .star c mSat extraSats hne hcn hmn hcm hextra
  have hKcp := st.isCenter_iff.mp hKc
  have hhas : ∃ S a w, st.satMap S = some (Kst, a, w) :=
    hKcp.2.2.resolve_left
      (HComp.isBad_iff.mp (HComp.isBad_star c mSat extraSats hne hcn hmn hcm hextra))
  obtain ⟨S, a, w, hsat⟩ := hhas
  have hac : a = c := (HComp.isAnchor_star_iff).mp (st.edge_valid S Kst a w hsat).1
  subst hac
  have hdeg : 1 ≤ st.anchorDeg Kst a := by
    rw [RescueState.anchorDeg_eq]
    exact (Set.ncard_pos (st.finite_anchorSats Kst a)).mpr ⟨S, st.mem_anchorSats_iff.mpr ⟨w, hsat⟩⟩
  have hcm_adj : (st.compGraph Kst).Adj a mSat :=
    (st.compGraph_adj_iff).mpr (Or.inl ((HComp.toSubgraph_star_adj_iff).mpr (Or.inl ⟨rfl,
      Or.inl rfl⟩)))
  have hvp : IsVertexPath (st.compGraph Kst) [a, mSat] :=
    isVertexPath_iff.mpr ⟨by simp [hcm.ne], List.isChain_cons_cons.mpr ⟨hcm_adj, by simp⟩, by simp⟩
  have hsub : ∀ x ∈ [a, mSat], x ∈ Kst.verts := by
    intro x hx; rw [HComp.verts_star]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  obtain ⟨l, hlvp, hllen, _⟩ := st.exists_extend_path hKc hvp hsub rfl hdeg
  have hge := opt_ge_sum_of_disjoint_vertexPaths [l]
    (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨hlvp,
      by simp only [List.length_cons, List.length_nil] at hllen; omega⟩)
    (by simp)
  rw [RescueState.compOpt_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil] at hge hllen; omega

end Def08AndHelpers

section Lemmas10And11

variable {V : Type*}

/-- **Lemma 10 (`lemma10`, `main.tex:893`)**: If a center component `K` of `H + C` has no
`2`-anchor, then `11 * s(K) < 14 * opt(K)` (i.e., `s(K) / opt(K) < 14 / 11`), so `K` is not
critical. -/
theorem lemma10 [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc)
    (h0 : st.twoAnchorCount Kc = 0) :
    11 * st.compS Kc < 14 * st.compOpt Kc ∧ ¬st.IsRawCritical Kc := by
  suffices hlt : 11 * st.compS Kc < 14 * st.compOpt Kc from
    ⟨hlt, st.not_isRawCritical_of_lt hlt⟩
  have hKcp := st.isCenter_iff.mp hKc
  cases Kc with
  | fivePath p =>
    rw [st.twoAnchorCount_fivePath] at h0
    have h1le : st.anchorDeg (.fivePath p) p.v₁ ≤ 1 := by
      have := st.anchorDeg_le_two (.fivePath p) p.v₁; split_ifs at h0 <;> omega
    have h2le : st.anchorDeg (.fivePath p) p.v₂ ≤ 1 := by
      have := st.anchorDeg_le_two (.fivePath p) p.v₂; split_ifs at h0 <;> omega
    have h3le : st.anchorDeg (.fivePath p) p.v₃ ≤ 1 := by
      have := st.anchorDeg_le_two (.fivePath p) p.v₃; split_ifs at h0 <;> omega
    have h4le : st.anchorDeg (.fivePath p) p.v₄ ≤ 1 := by
      have := st.anchorDeg_le_two (.fivePath p) p.v₄; split_ifs at h0 <;> omega
    have h5le : st.anchorDeg (.fivePath p) p.v₅ ≤ 1 := by
      have := st.anchorDeg_le_two (.fivePath p) p.v₅; split_ifs at h0 <;> omega
    have hs := st.compS_fivePath hKc
    set d₁ := st.anchorDeg (.fivePath p) p.v₁
    set d₂ := st.anchorDeg (.fivePath p) p.v₂
    set d₃ := st.anchorDeg (.fivePath p) p.v₃
    set d₄ := st.anchorDeg (.fivePath p) p.v₄
    set d₅ := st.anchorDeg (.fivePath p) p.v₅
    have hge5 := st.fivePath_opt_ge_five p
    by_cases hsum1 : d₁ + d₂ + d₃ + d₄ + d₅ ≤ 1
    · omega
    · by_cases hsum4 : 4 ≤ d₁ + d₂ + d₃ + d₄ + d₅
      · have hge12 := (lemma09_four_nonzeros st hKc (by split_ifs <;> omega)).2
        omega
      · by_cases hsum2 : d₁ + d₂ + d₃ + d₄ + d₅ = 2
        · by_cases hend : 1 ≤ d₁ ∨ 1 ≤ d₅
          · have hge7 := st.fivePath_opt_ge_seven_of_end_nz hKc hend
            omega
          · have hint : (1 ≤ d₂ ∧ 1 ≤ d₃) ∨ (1 ≤ d₂ ∧ 1 ≤ d₄) ∨ (1 ≤ d₃ ∧ 1 ≤ d₄) := by omega
            have hge8 := st.fivePath_opt_ge_eight_of_two_internal_nz hKc hint
            omega
        · -- `d₁ + d₂ + d₃ + d₄ + d₅ = 3` (`s = 10`).
          by_cases hboth : 1 ≤ d₁ ∧ 1 ≤ d₅
          · have hge9 := st.fivePath_opt_ge_nine_of_both_ends_nz hKc hboth.1 hboth.2
            omega
          · have hint : (1 ≤ d₂ ∧ 1 ≤ d₃) ∨ (1 ≤ d₂ ∧ 1 ≤ d₄) ∨ (1 ≤ d₃ ∧ 1 ≤ d₄) := by omega
            have hge8 := st.fivePath_opt_ge_eight_of_two_internal_nz hKc hint
            omega
  | edge e =>
    rw [st.twoAnchorCount_edge] at h0
    have hvle : st.anchorDeg (.edge e) e.v ≤ 1 := by
      have := st.anchorDeg_le_two (.edge e) e.v; split_ifs at h0 <;> omega
    have hwle : st.anchorDeg (.edge e) e.w ≤ 1 := by
      have := st.anchorDeg_le_two (.edge e) e.w; split_ifs at h0 <;> omega
    have hs := st.compS_edge hKc
    have hhas : ∃ S a w, st.satMap S = some (.edge e, a, w) :=
      hKcp.2.2.resolve_left (HComp.isBad_iff.mp (HComp.isBad_edge e))
    have hpos : 1 ≤ st.anchorDeg (.edge e) e.v + st.anchorDeg (.edge e) e.w := by
      obtain ⟨S, a, w, hsat⟩ := hhas
      have ha : a = e.v ∨ a = e.w := by
        simpa [HComp.isAnchor_edge_iff,
          EdgeComp.verts_eq] using (st.edge_valid S (.edge e) a w hsat).1
      have h1 : 1 ≤ st.anchorDeg (.edge e) a := by
        rw [RescueState.anchorDeg_eq]
        exact (Set.ncard_pos (st.finite_anchorSats (.edge e) a)).mpr
          ⟨S, st.mem_anchorSats_iff.mpr ⟨w, hsat⟩⟩
      rcases ha with rfl | rfl <;> omega
    have hb := st.edge_opt_bounds hKc
    by_cases hboth : 1 ≤ st.anchorDeg (.edge e) e.v ∧ 1 ≤ st.anchorDeg (.edge e) e.w
    · have hge6 := hb.2 hboth; omega
    · have hge4 := hb.1 (by omega); omega
  | triangle v w u hnd hvw hvu hwu =>
    exact absurd (HComp.isTriangle_triangle v w u hnd hvw hvu hwu) (st.lemma07.1 _ hKc)
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    rw [st.twoAnchorCount_star] at h0
    have hcle : st.anchorDeg (.star c mSat extraSats hne hcn hmn hcm hextra) c ≤ 1 := by
      have := st.anchorDeg_le_two (.star c mSat extraSats hne hcn hmn hcm hextra) c
      by_cases h2 : st.anchorDeg (.star c mSat extraSats hne hcn hmn hcm hextra) c = 2
      · simp only [h2, ↓reduceIte] at h0; omega
      · omega
    have hs := st.compS_star hKc
    have hge4 := st.star_opt_ge_four hKc
    omega

/-- Helper: any `k` distinct `2`-anchors of a $5$-path `p` give `5 * k ≤ compOpt (.fivePath p)`. -/
theorem RescueState.fivePath_opt_ge_five_mul_twoAnchorCount [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p)) :
    5 * st.twoAnchorCount (.fivePath p) ≤ st.compOpt (.fivePath p) := by
  classical
  have hnd := p.nodup
  let vs : List V := [p.v₁, p.v₂, p.v₃, p.v₄, p.v₅]
  let twos : List V := vs.filter fun a => decide (st.anchorDeg (.fivePath p) a = 2)
  have htwos_nd : twos.Nodup := hnd.filter _
  have htwos_len : twos.length = st.twoAnchorCount (.fivePath p) := by
    have hflen : ∀ l : List V,
        (l.filter fun a => decide (st.anchorDeg (.fivePath p) a = 2)).length =
          (l.map fun a => if st.anchorDeg (.fivePath p) a = 2 then 1 else 0).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih =>
        by_cases h : st.anchorDeg (.fivePath p) a = 2
        · simp [h, ih]; omega
        · simp [h, ih]
    rw [st.twoAnchorCount_fivePath, hflen vs]
    simp only [vs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hex : ∀ a : {a // a ∈ twos}, ∃ l : List V,
      IsVertexPath (st.compGraph (.fivePath p)) l ∧ 5 ≤ l.length ∧
      ∀ x ∈ l, x ∈ st.anchorRegion (.fivePath p) {a.1} := fun a => by
    have ha2 : st.anchorDeg (.fivePath p) a.1 = 2 := by
      have := (List.mem_filter.mp a.2).2
      simpa using this
    exact st.exists_anchorP hKc ha2
  choose fl hfl_vp hfl_len hfl_reg using hex
  let items : List (List V × Set V) := twos.attach.map fun a => (fl a, {a.1})
  have hge := st.compOpt_ge_of_disjoint_regions hKc items
    (by
      intro item hitem
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hitem
      dsimp only
      have hav : a.1 ∈ (HComp.fivePath p).verts := by
        rw [HComp.verts_fivePath, FivePathComp.verts_eq]
        have := (List.mem_filter.mp a.2).1
        simpa [vs] using this
      exact ⟨hfl_vp a, by have := hfl_len a; omega, by simpa using hav, hfl_reg a⟩)
    (by
      rw [List.pairwise_map]
      have hpw_att : twos.attach.Pairwise fun a b => a.1 ≠ b.1 := by
        have hpw_ne : twos.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp htwos_nd
        rw [← List.pairwise_map (f := Subtype.val)]
        simpa [List.attach_map_val] using hpw_ne
      exact hpw_att.imp fun hne => Set.disjoint_singleton.mpr hne)
  have hsum : 5 * twos.length ≤ (items.map fun item => item.1.length).sum := by
    have hmap : items.map (fun item => item.1.length) =
      twos.attach.map (fun a => (fl a).length) := by
      simp [items, List.map_map]
    rw [hmap]
    have h5 : ∀ t : List {a // a ∈ twos},
        5 * t.length ≤ (t.map fun a => (fl a).length).sum := by
      intro t
      induction t with
      | nil => simp
      | cons a rest ih =>
        have ha := hfl_len a
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    simpa [List.length_attach] using h5 twos.attach
  omega

/-- **Lemma 11 (`lemma11`, `main.tex:941`)**: If a center component `K` has at least `3`
`2`-anchors, then `Kc` is a $5$-path and:
1. `twoAnchorCount = 5 → s = 24 ∧ 25 ≤ opt`,
2. `twoAnchorCount = 4 → s ≤ 22 ∧ 20 ≤ opt`,
3. `twoAnchorCount = 3 → (s = 20 ∧ 17 ≤ opt) ∨ (s ≤ 18 ∧ 15 ≤ opt)`,
4. `11 * s < 14 * opt` and `¬IsRawCritical`. -/
theorem lemma11 [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc)
    (h3 : 3 ≤ st.twoAnchorCount Kc) :
    Kc.isFivePath ∧
    (st.twoAnchorCount Kc = 5 → st.compS Kc = 24 ∧ 25 ≤ st.compOpt Kc) ∧
    (st.twoAnchorCount Kc = 4 → st.compS Kc ≤ 22 ∧ 20 ≤ st.compOpt Kc) ∧
    (st.twoAnchorCount Kc = 3 →
      (st.compS Kc = 20 ∧ 17 ≤ st.compOpt Kc) ∨ (st.compS Kc ≤ 18 ∧ 15 ≤ st.compOpt Kc)) ∧
    11 * st.compS Kc < 14 * st.compOpt Kc ∧ ¬st.IsRawCritical Kc := by
  cases Kc with
  | edge e =>
    rw [st.twoAnchorCount_edge] at h3
    split_ifs at h3 <;> omega
  | triangle v w u hnd hvw hvu hwu =>
    exact absurd (HComp.isTriangle_triangle v w u hnd hvw hvu hwu) (st.lemma07.1 _ hKc)
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    rw [st.twoAnchorCount_star] at h3
    split_ifs at h3 <;> omega
  | fivePath p =>
    have h2cnt := st.twoAnchorCount_fivePath p
    have hs := st.compS_fivePath hKc
    have h5mul := st.fivePath_opt_ge_five_mul_twoAnchorCount hKc
    have hd1 := st.anchorDeg_le_two (.fivePath p) p.v₁
    have hd2 := st.anchorDeg_le_two (.fivePath p) p.v₂
    have hd3 := st.anchorDeg_le_two (.fivePath p) p.v₃
    have hd4 := st.anchorDeg_le_two (.fivePath p) p.v₄
    have hd5 := st.anchorDeg_le_two (.fivePath p) p.v₅
    have h5 : st.twoAnchorCount (.fivePath p) = 5 →
        st.compS (.fivePath p) = 24 ∧ 25 ≤ st.compOpt (.fivePath p) := by
      intro h; split_ifs at h2cnt <;> omega
    have h4 : st.twoAnchorCount (.fivePath p) = 4 →
        st.compS (.fivePath p) ≤ 22 ∧ 20 ≤ st.compOpt (.fivePath p) := by
      intro h; split_ifs at h2cnt <;> omega
    have h3case : st.twoAnchorCount (.fivePath p) = 3 →
        (st.compS (.fivePath p) = 20 ∧ 17 ≤ st.compOpt (.fivePath p)) ∨
        (st.compS (.fivePath p) ≤ 18 ∧ 15 ≤ st.compOpt (.fivePath p)) := by
      intro h
      by_cases hs20 : st.compS (.fivePath p) = 20
      · refine Or.inl ⟨hs20, ?_⟩
        -- All 5 anchors must be ≥ 1 and at least one of `v₁, v₃, v₅` is a 2-anchor!
        have hall : 1 ≤ st.anchorDeg (.fivePath p) p.v₁ ∧ 1 ≤ st.anchorDeg (.fivePath p) p.v₂ ∧
            1 ≤ st.anchorDeg (.fivePath p) p.v₃ ∧ 1 ≤ st.anchorDeg (.fivePath p) p.v₄ ∧
            1 ≤ st.anchorDeg (.fivePath p) p.v₅ := by
          split_ifs at h2cnt <;> omega
        have h135 : st.anchorDeg (.fivePath p) p.v₁ = 2 ∨ st.anchorDeg (.fivePath p) p.v₃ = 2 ∨
            st.anchorDeg (.fivePath p) p.v₅ = 2 := by
          split_ifs at h2cnt <;> omega
        exact (lemma09_five_nonzeros st hKc
          hall.1 hall.2.1 hall.2.2.1 hall.2.2.2.1 hall.2.2.2.2).1 h135
      · refine Or.inr ⟨?_, by omega⟩
        split_ifs at h2cnt <;> omega
    have hlt : 11 * st.compS (.fivePath p) < 14 * st.compOpt (.fivePath p) := by
      have hle5 : st.twoAnchorCount (.fivePath p) ≤ 5 := by split_ifs at h2cnt <;> omega
      have hcases : st.twoAnchorCount (.fivePath p) = 3 ∨
          st.twoAnchorCount (.fivePath p) = 4 ∨ st.twoAnchorCount (.fivePath p) = 5 := by omega
      rcases hcases with c3 | c4 | c5
      · rcases h3case c3 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
      · obtain ⟨a, b⟩ := h4 c4; omega
      · obtain ⟨a, b⟩ := h5 c5; omega
    exact ⟨HComp.isFivePath_fivePath p, h5, h4, h3case, hlt, st.not_isRawCritical_of_lt hlt⟩

end Lemmas10And11

section Lemma12

variable {V : Type*}

/-- The five Figure-1 structures with `s(K) = 14` and two `2`-anchors (up to left–right reversal of
the $5$-path `v₁ - v₂ - v₃ - v₄ - v₅`):
- **A**: `(2, 1, 2, 0, 0)` or `(0, 0, 2, 1, 2)`
- **B**: `(1, 2, 2, 0, 0)` or `(0, 0, 2, 2, 1)`
- **C**: `(1, 2, 0, 2, 0)` or `(0, 2, 0, 2, 1)`
- **D**: `(0, 2, 1, 2, 0)`
- **E**: `(2, 0, 0, 2, 1)` or `(1, 2, 0, 0, 2)` -/
def IsFig1FourteenTuple (d₁ d₂ d₃ d₄ d₅ : ℕ) : Prop :=
  (d₁ = 2 ∧ d₂ = 1 ∧ d₃ = 2 ∧ d₄ = 0 ∧ d₅ = 0) ∨
  (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 2 ∧ d₄ = 1 ∧ d₅ = 2) ∨
  (d₁ = 1 ∧ d₂ = 2 ∧ d₃ = 2 ∧ d₄ = 0 ∧ d₅ = 0) ∨
  (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 2 ∧ d₄ = 2 ∧ d₅ = 1) ∨
  (d₁ = 1 ∧ d₂ = 2 ∧ d₃ = 0 ∧ d₄ = 2 ∧ d₅ = 0) ∨
  (d₁ = 0 ∧ d₂ = 2 ∧ d₃ = 0 ∧ d₄ = 2 ∧ d₅ = 1) ∨
  (d₁ = 0 ∧ d₂ = 2 ∧ d₃ = 1 ∧ d₄ = 2 ∧ d₅ = 0) ∨
  (d₁ = 2 ∧ d₂ = 0 ∧ d₃ = 0 ∧ d₄ = 2 ∧ d₅ = 1) ∨
  (d₁ = 1 ∧ d₂ = 2 ∧ d₃ = 0 ∧ d₄ = 0 ∧ d₅ = 2)

/-- Characterization of `IsFig1FourteenTuple`. -/
theorem isFig1FourteenTuple_iff (d₁ d₂ d₃ d₄ d₅ : ℕ) :
    IsFig1FourteenTuple d₁ d₂ d₃ d₄ d₅ ↔
      (d₁ = 2 ∧ d₂ = 1 ∧ d₃ = 2 ∧ d₄ = 0 ∧ d₅ = 0) ∨
      (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 2 ∧ d₄ = 1 ∧ d₅ = 2) ∨
      (d₁ = 1 ∧ d₂ = 2 ∧ d₃ = 2 ∧ d₄ = 0 ∧ d₅ = 0) ∨
      (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 2 ∧ d₄ = 2 ∧ d₅ = 1) ∨
      (d₁ = 1 ∧ d₂ = 2 ∧ d₃ = 0 ∧ d₄ = 2 ∧ d₅ = 0) ∨
      (d₁ = 0 ∧ d₂ = 2 ∧ d₃ = 0 ∧ d₄ = 2 ∧ d₅ = 1) ∨
      (d₁ = 0 ∧ d₂ = 2 ∧ d₃ = 1 ∧ d₄ = 2 ∧ d₅ = 0) ∨
      (d₁ = 2 ∧ d₂ = 0 ∧ d₃ = 0 ∧ d₄ = 2 ∧ d₅ = 1) ∨
      (d₁ = 1 ∧ d₂ = 2 ∧ d₃ = 0 ∧ d₄ = 0 ∧ d₅ = 2) := by rfl

/-- Helper: two disjoint `2`-anchors `c₁, c₂` plus a disjoint edge `[a, b]` with at least one
nonzero endpoint give `14 ≤ compOpt (.fivePath p)`. -/
theorem fivePath_opt_ge_14_of_two_P_and_edge [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p)) {c₁ c₂ a b : V}
    (hc₁ : c₁ ∈ (HComp.fivePath p).verts) (hc₂ : c₂ ∈ (HComp.fivePath p).verts)
    (h12 : c₁ ≠ c₂) (hd₁ : st.anchorDeg (.fivePath p) c₁ = 2)
    (hd₂ : st.anchorDeg (.fivePath p) c₂ = 2)
    (hab : p.toSubgraph.Adj a b)
    (hdisj1 : c₁ ≠ a ∧ c₁ ≠ b) (hdisj2 : c₂ ≠ a ∧ c₂ ≠ b)
    (hnz : 1 ≤ st.anchorDeg (.fivePath p) a ∨ 1 ≤ st.anchorDeg (.fivePath p) b) :
    14 ≤ st.compOpt (.fivePath p) := by
  obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ := st.exists_anchorP hKc hd₁
  obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ := st.exists_anchorP hKc hd₂
  obtain ⟨l₃, hl₃_vp, hl₃_len, hl₃_reg⟩ := st.fivePath_edge_path hKc hab hnz
  have ⟨_, hab_sub⟩ := st.fivePath_subpath_2 hab
  have hge := st.compOpt_ge_of_disjoint_regions hKc
    [(l₁, {c₁}), (l₂, {c₂}), (l₃, {x | x ∈ [a, b]})]
    (by
      intro item hitem; rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hitem
      rcases hitem with rfl | rfl | rfl <;> dsimp only
      · exact ⟨hl₁_vp, by omega, by simpa using hc₁, hl₁_reg⟩
      · exact ⟨hl₂_vp, by omega, by simpa using hc₂, hl₂_reg⟩
      · exact ⟨hl₃_vp, hl₃_len, fun x hx => hab_sub x hx, hl₃_reg⟩)
    (by
      refine list_pairwise_three (Set.disjoint_singleton.mpr h12) ?_ ?_
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with rfl | rfl
        · exact hdisj1.1 rfl
        · exact hdisj1.2 rfl
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with rfl | rfl
        · exact hdisj2.1 rfl
        · exact hdisj2.2 rfl)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge; omega

/-- Helper: one `2`-anchor `c` plus a disjoint edge `[a, b]` with BOTH endpoints nonzero give
`11 ≤ compOpt (.fivePath p)`. -/
theorem fivePath_opt_ge_11_of_P_and_bridge [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p)) {c a b : V}
    (hc : c ∈ (HComp.fivePath p).verts) (hdc : st.anchorDeg (.fivePath p) c = 2)
    (hab : p.toSubgraph.Adj a b) (hdisj : c ≠ a ∧ c ≠ b)
    (ha : 1 ≤ st.anchorDeg (.fivePath p) a) (hb : 1 ≤ st.anchorDeg (.fivePath p) b) :
    11 ≤ st.compOpt (.fivePath p) := by
  obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ := st.exists_anchorP hKc hdc
  have ⟨hab_vp, hab_sub⟩ := st.fivePath_subpath_2 hab
  obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
    st.exists_bridge_path hKc hab_vp hab_sub rfl rfl hab.ne ha hb
  have hge := st.compOpt_ge_of_disjoint_regions hKc
    [(l₁, {c}), (l₂, {x | x ∈ [a, b]})]
    (by
      intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
      rcases hitem with rfl | rfl <;> dsimp only
      · exact ⟨hl₁_vp, by omega, by simpa using hc, hl₁_reg⟩
      · exact ⟨hl₂_vp, by simp only [List.length_cons, List.length_nil] at hl₂_len; omega,
          fun x hx => hab_sub x hx, hl₂_reg⟩)
    (by
      rw [List.pairwise_pair]; dsimp only
      rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
      rcases hx2 with rfl | rfl
      · exact hdisj.1 rfl
      · exact hdisj.2 rfl)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at hge hl₂_len; omega

/-- **Lemma 12 (edge case, `main.tex:974`)**: If an edge center has two `2`-anchors, then
`s(K) = 10`, `10 ≤ opt(K)`, and `K` is not raw-critical. -/
theorem lemma12_edge [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {e : EdgeComp G} (hKc : st.IsCenter (.edge e))
    (h2 : st.twoAnchorCount (.edge e) = 2) :
    st.compS (.edge e) = 10 ∧ 10 ≤ st.compOpt (.edge e) ∧ ¬st.IsRawCritical (.edge e) := by
  rw [st.twoAnchorCount_edge] at h2
  have hv2 : st.anchorDeg (.edge e) e.v = 2 := by split_ifs at h2 <;> omega
  have hw2 : st.anchorDeg (.edge e) e.w = 2 := by split_ifs at h2 <;> omega
  have hs : st.compS (.edge e) = 10 := by rw [st.compS_edge hKc, hv2, hw2]
  obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ := st.exists_anchorP hKc hv2
  obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ := st.exists_anchorP hKc hw2
  have hv : e.v ∈ (HComp.edge e).verts := by simp [HComp.verts_edge, EdgeComp.verts_eq]
  have hw : e.w ∈ (HComp.edge e).verts := by simp [HComp.verts_edge, EdgeComp.verts_eq]
  have hge := st.compOpt_ge_of_disjoint_regions hKc [(l₁, {e.v}), (l₂, {e.w})]
    (by
      intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
      rcases hitem with rfl | rfl <;> dsimp only
      · exact ⟨hl₁_vp, by omega, by simpa using hv, hl₁_reg⟩
      · exact ⟨hl₂_vp, by omega, by simpa using hw, hl₂_reg⟩)
    (by
      rw [List.pairwise_pair]; dsimp only
      exact Set.disjoint_singleton.mpr e.adj.ne)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge
  refine ⟨hs, by omega, st.not_isRawCritical_of_lt (by omega)⟩

/-- Pure arithmetic helper for Lemma 12 (`s = 14`): selecting the surviving pair of `2`-anchors
among five degrees `≤ 2`. -/
private theorem two_anchors_pair_cases {d₁ d₂ d₃ d₄ d₅ : ℕ}
    (h2cnt : 2 = (if d₁ = 2 then 1 else 0) + (if d₂ = 2 then 1 else 0) +
      (if d₃ = 2 then 1 else 0) + (if d₄ = 2 then 1 else 0) + (if d₅ = 2 then 1 else 0))
    (hnot12 : ¬(d₁ = 2 ∧ d₂ = 2)) (hnot45 : ¬(d₄ = 2 ∧ d₅ = 2)) (hnot15 : ¬(d₁ = 2 ∧ d₅ = 2)) :
    (d₁ = 2 ∧ d₃ = 2) ∨ (d₂ = 2 ∧ d₃ = 2) ∨ (d₃ = 2 ∧ d₄ = 2) ∨
    (d₃ = 2 ∧ d₅ = 2) ∨ (d₁ = 2 ∧ d₄ = 2) ∨ (d₂ = 2 ∧ d₅ = 2) ∨ (d₂ = 2 ∧ d₄ = 2) := by
  by_cases h1 : d₁ = 2 <;> by_cases h2 : d₂ = 2 <;> by_cases h3 : d₃ = 2 <;>
    by_cases h4 : d₄ = 2 <;> by_cases h5 : d₅ = 2 <;>
    simp only [h1, h2, h3, h4, h5, ↓reduceIte] at h2cnt <;> omega

/-- **Lemma 12 ($5$-path case, `main.tex:969`)**: Complete characterization of every $5$-path center
with exactly two `2`-anchors (statements 2–5). -/
theorem lemma12_fivePath [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {p : FivePathComp G} (hKc : st.IsCenter (.fivePath p))
    (h2 : st.twoAnchorCount (.fivePath p) = 2) :
    (st.compS (.fivePath p) ≤ 12 →
      10 ≤ st.compOpt (.fivePath p) ∧ ¬st.IsRawCritical (.fivePath p)) ∧
    (st.compS (.fivePath p) = 18 →
      (st.IsRawCritical (.fivePath p) →
        (st.compOpt (.fivePath p) = 13 ∨ st.compOpt (.fivePath p) = 14) ∧
        st.anchorDeg (.fivePath p) p.v₁ = 1 ∧ st.anchorDeg (.fivePath p) p.v₂ = 2 ∧
        st.anchorDeg (.fivePath p) p.v₃ = 1 ∧ st.anchorDeg (.fivePath p) p.v₄ = 2 ∧
        st.anchorDeg (.fivePath p) p.v₅ = 1) ∧
      (¬st.IsRawCritical (.fivePath p) → 15 ≤ st.compOpt (.fivePath p))) ∧
    (st.compS (.fivePath p) = 16 →
      (st.IsRawCritical (.fivePath p) →
        st.compOpt (.fivePath p) = 12 ∧
        st.anchorDeg (.fivePath p) p.v₂ = 2 ∧ st.anchorDeg (.fivePath p) p.v₄ = 2) ∧
      (¬st.IsRawCritical (.fivePath p) → 13 ≤ st.compOpt (.fivePath p))) ∧
    (st.compS (.fivePath p) = 14 →
      (st.IsRawCritical (.fivePath p) →
        st.compOpt (.fivePath p) = 11 ∧
        IsFig1FourteenTuple (st.anchorDeg (.fivePath p) p.v₁) (st.anchorDeg (.fivePath p) p.v₂)
          (st.anchorDeg (.fivePath p) p.v₃) (st.anchorDeg (.fivePath p) p.v₄)
          (st.anchorDeg (.fivePath p) p.v₅)) ∧
      (¬st.IsRawCritical (.fivePath p) → 12 ≤ st.compOpt (.fivePath p))) ∧
    st.compS (.fivePath p) ≤ 18 := by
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
  have h2cnt := st.twoAnchorCount_fivePath p
  rw [h2] at h2cnt
  have hs := st.compS_fivePath hKc
  have h10 : 10 ≤ st.compOpt (.fivePath p) := by
    have := st.fivePath_opt_ge_five_mul_twoAnchorCount hKc; omega
  have hd1 := st.anchorDeg_le_two (.fivePath p) p.v₁
  have hd2 := st.anchorDeg_le_two (.fivePath p) p.v₂
  have hd3 := st.anchorDeg_le_two (.fivePath p) p.v₃
  have hd4 := st.anchorDeg_le_two (.fivePath p) p.v₄
  have hd5 := st.anchorDeg_le_two (.fivePath p) p.v₅
  set d₁ := st.anchorDeg (.fivePath p) p.v₁
  set d₂ := st.anchorDeg (.fivePath p) p.v₂
  set d₃ := st.anchorDeg (.fivePath p) p.v₃
  set d₄ := st.anchorDeg (.fivePath p) p.v₄
  set d₅ := st.anchorDeg (.fivePath p) p.v₅
  have hs_le18 : st.compS (.fivePath p) ≤ 18 := by split_ifs at h2cnt <;> omega
  refine ⟨fun hle12 => ⟨h10, st.not_isRawCritical_of_lt (by omega)⟩, ?_, ?_, ?_, hs_le18⟩
  · -- Case `s = 18`: all 5 anchors are nonzero.
    intro hs18
    have hall : 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d₃ ∧ 1 ≤ d₄ ∧ 1 ≤ d₅ := by split_ifs at h2cnt <;> omega
    have hlem9 := lemma09_five_nonzeros st hKc hall.1 hall.2.1 hall.2.2.1 hall.2.2.2.1 hall.2.2.2.2
    constructor
    · intro hcrit
      have hcrit_le := (st.isRawCritical_iff.mp hcrit).2
      have hnot135 : ¬(d₁ = 2 ∨ d₃ = 2 ∨ d₅ = 2) := fun h => by have := hlem9.1 h; omega
      have h24 : d₁ = 1 ∧ d₂ = 2 ∧ d₃ = 1 ∧ d₄ = 2 ∧ d₅ = 1 := by
        split_ifs at h2cnt <;> omega
      exact ⟨by omega, h24⟩
    · intro hncrit
      by_contra hlt15
      exact hncrit (st.isRawCritical_iff.mpr ⟨hKc, by omega⟩)
  · -- Case `s = 16`: 4 nonzero anchors (2 two-anchors + 2 one-anchors + 1 zero-anchor).
    intro hs16
    have h4nz : 4 ≤ (if 1 ≤ d₁ then 1 else 0) + (if 1 ≤ d₂ then 1 else 0) +
        (if 1 ≤ d₃ then 1 else 0) + (if 1 ≤ d₄ then 1 else 0) + (if 1 ≤ d₅ then 1 else 0) := by
      have e1 := nz_add_two_eq hd1; have e2 := nz_add_two_eq hd2; have e3 := nz_add_two_eq hd3
      have e4 := nz_add_two_eq hd4; have e5 := nz_add_two_eq hd5
      omega
    have hlem9 := lemma09_four_nonzeros st hKc h4nz
    constructor
    · intro hcrit
      have hcrit_le := (st.isRawCritical_iff.mp hcrit).2
      have hnot135 : ¬(d₁ = 2 ∨ d₃ = 2 ∨ d₅ = 2) := fun h => by have := hlem9.1 h; omega
      have h24 : d₂ = 2 ∧ d₄ = 2 := by
        have h1ne : d₁ ≠ 2 := fun h => hnot135 (Or.inl h)
        have h3ne : d₃ ≠ 2 := fun h => hnot135 (Or.inr (Or.inl h))
        have h5ne : d₅ ≠ 2 := fun h => hnot135 (Or.inr (Or.inr h))
        simp only [h1ne, h3ne, h5ne, ↓reduceIte] at h2cnt
        split_ifs at h2cnt <;> omega
      exact ⟨by omega, h24⟩
    · intro hncrit
      by_contra hlt13
      exact hncrit (st.isRawCritical_iff.mpr ⟨hKc, by omega⟩)
  · -- Case `s = 14`: 2 two-anchors + 1 one-anchor + 2 zero-anchors (`d₁+d₂+d₃+d₄+d₅ = 5`).
    intro hs14
    constructor
    · intro hcrit
      have hcrit_le := (st.isRawCritical_iff.mp hcrit).2
      -- Rule out all non-Figure-1 pairs of 2-anchors and positions of the 1-anchor (`opt ≥ 14`).
      have hnot12 : ¬(d₁ = 2 ∧ d₂ = 2) := fun ⟨a, b⟩ => by
        have h345 : 1 ≤ d₃ ∨ 1 ≤ d₄ ∨ 1 ≤ d₅ := by split_ifs at h2cnt <;> omega
        have h14 : 14 ≤ st.compOpt (.fivePath p) := by
          rcases h345 with h3 | h4 | h5
          · exact fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₁ hv₂ hnd.1.1 a b
              p.toSubgraph_adj₃₄ ⟨hnd.1.2.1, hnd.1.2.2.1⟩ ⟨hnd.2.1.1, hnd.2.1.2.1⟩ (Or.inl h3)
          · exact fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₁ hv₂ hnd.1.1 a b
              p.toSubgraph_adj₃₄ ⟨hnd.1.2.1, hnd.1.2.2.1⟩ ⟨hnd.2.1.1, hnd.2.1.2.1⟩ (Or.inr h4)
          · exact fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₁ hv₂ hnd.1.1 a b
              p.toSubgraph_adj₄₅ ⟨hnd.1.2.2.1, hnd.1.2.2.2⟩ ⟨hnd.2.1.2.1, hnd.2.1.2.2⟩ (Or.inr h5)
        omega
      have hnot45 : ¬(d₄ = 2 ∧ d₅ = 2) := fun ⟨a, b⟩ => by
        have h123 : 1 ≤ d₁ ∨ 1 ≤ d₂ ∨ 1 ≤ d₃ := by split_ifs at h2cnt <;> omega
        have h14 : 14 ≤ st.compOpt (.fivePath p) := by
          rcases h123 with h1 | h2' | h3
          · exact fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₄ hv₅ hnd.2.2.2.1 a b
              p.toSubgraph_adj₁₂ ⟨(Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1)⟩
              ⟨(Ne.symm hnd.1.2.2.2), (Ne.symm hnd.2.1.2.2)⟩ (Or.inl h1)
          · exact fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₄ hv₅ hnd.2.2.2.1 a b
              p.toSubgraph_adj₁₂ ⟨(Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1)⟩
              ⟨(Ne.symm hnd.1.2.2.2), (Ne.symm hnd.2.1.2.2)⟩ (Or.inr h2')
          · exact fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₄ hv₅ hnd.2.2.2.1 a b
              p.toSubgraph_adj₂₃ ⟨(Ne.symm hnd.2.1.2.1), (Ne.symm hnd.2.2.1.1)⟩
              ⟨(Ne.symm hnd.2.1.2.2), (Ne.symm hnd.2.2.1.2)⟩ (Or.inr h3)
        omega
      have hnot15 : ¬(d₁ = 2 ∧ d₅ = 2) := fun ⟨a, b⟩ => by
        have h234 : 1 ≤ d₂ ∨ 1 ≤ d₃ ∨ 1 ≤ d₄ := by split_ifs at h2cnt <;> omega
        have h14 : 14 ≤ st.compOpt (.fivePath p) := by
          rcases h234 with h2' | h3 | h4
          · exact fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₁ hv₅ hnd.1.2.2.2 a b
              p.toSubgraph_adj₂₃ ⟨hnd.1.1, hnd.1.2.1⟩ ⟨(Ne.symm hnd.2.1.2.2), (Ne.symm hnd.2.2.1.2)⟩
              (Or.inl h2')
          · exact fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₁ hv₅ hnd.1.2.2.2 a b
              p.toSubgraph_adj₂₃ ⟨hnd.1.1, hnd.1.2.1⟩ ⟨(Ne.symm hnd.2.1.2.2), (Ne.symm hnd.2.2.1.2)⟩
              (Or.inr h3)
          · exact fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₁ hv₅ hnd.1.2.2.2 a b
              p.toSubgraph_adj₃₄ ⟨hnd.1.2.1, hnd.1.2.2.1⟩ ⟨(Ne.symm hnd.2.2.1.2),
                (Ne.symm hnd.2.2.2.1)⟩
              (Or.inr h4)
        omega
      have hnot13_45 : ¬(d₁ = 2 ∧ d₃ = 2 ∧ (1 ≤ d₄ ∨ 1 ≤ d₅)) := fun ⟨a, b, h45⟩ => by
        have h14 := fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₁ hv₃ hnd.1.2.1 a b
          p.toSubgraph_adj₄₅ ⟨hnd.1.2.2.1, hnd.1.2.2.2⟩ ⟨hnd.2.2.1.1, hnd.2.2.1.2⟩ h45
        omega
      have hnot23_45 : ¬(d₂ = 2 ∧ d₃ = 2 ∧ (1 ≤ d₄ ∨ 1 ≤ d₅)) := fun ⟨a, b, h45⟩ => by
        have h14 := fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₂ hv₃ hnd.2.1.1 a b
          p.toSubgraph_adj₄₅ ⟨hnd.2.1.2.1, hnd.2.1.2.2⟩ ⟨hnd.2.2.1.1, hnd.2.2.1.2⟩ h45
        omega
      have hnot34_12 : ¬(d₃ = 2 ∧ d₄ = 2 ∧ (1 ≤ d₁ ∨ 1 ≤ d₂)) := fun ⟨a, b, h12⟩ => by
        have h14 := fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₃ hv₄ hnd.2.2.1.1 a b
          p.toSubgraph_adj₁₂ ⟨(Ne.symm hnd.1.2.1), (Ne.symm hnd.2.1.1)⟩
          ⟨(Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1)⟩ h12
        omega
      have hnot35_12 : ¬(d₃ = 2 ∧ d₅ = 2 ∧ (1 ≤ d₁ ∨ 1 ≤ d₂)) := fun ⟨a, b, h12⟩ => by
        have h14 := fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₃ hv₅ hnd.2.2.1.2 a b
          p.toSubgraph_adj₁₂ ⟨(Ne.symm hnd.1.2.1), (Ne.symm hnd.2.1.1)⟩
          ⟨(Ne.symm hnd.1.2.2.2), (Ne.symm hnd.2.1.2.2)⟩ h12
        omega
      have hnot14_23 : ¬(d₁ = 2 ∧ d₄ = 2 ∧ (1 ≤ d₂ ∨ 1 ≤ d₃)) := fun ⟨a, b, h23⟩ => by
        have h14 := fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₁ hv₄ hnd.1.2.2.1 a b
          p.toSubgraph_adj₂₃ ⟨hnd.1.1, hnd.1.2.1⟩ ⟨(Ne.symm hnd.2.1.2.1), (Ne.symm hnd.2.2.1.1)⟩ h23
        omega
      have hnot25_34 : ¬(d₂ = 2 ∧ d₅ = 2 ∧ (1 ≤ d₃ ∨ 1 ≤ d₄)) := fun ⟨a, b, h34⟩ => by
        have h14 := fivePath_opt_ge_14_of_two_P_and_edge st hKc hv₂ hv₅ hnd.2.1.2.2 a b
          p.toSubgraph_adj₃₄ ⟨hnd.2.1.1, hnd.2.1.2.1⟩ ⟨(Ne.symm hnd.2.2.1.2),
            (Ne.symm hnd.2.2.2.1)⟩ h34
        omega
      have hfig1 : IsFig1FourteenTuple d₁ d₂ d₃ d₄ d₅ := by
        rw [isFig1FourteenTuple_iff]
        have hsum5 : d₁ + d₂ + d₃ + d₄ + d₅ = 5 := by omega
        have hpair : (d₁ = 2 ∧ d₃ = 2) ∨ (d₂ = 2 ∧ d₃ = 2) ∨ (d₃ = 2 ∧ d₄ = 2) ∨
            (d₃ = 2 ∧ d₅ = 2) ∨ (d₁ = 2 ∧ d₄ = 2) ∨ (d₂ = 2 ∧ d₅ = 2) ∨ (d₂ = 2 ∧ d₄ = 2) :=
          two_anchors_pair_cases h2cnt hnot12 hnot45 hnot15
        rcases hpair with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · have : d₄ = 0 ∧ d₅ = 0 := by omega
          exact Or.inl ⟨a, by omega, b, this.1, this.2⟩
        · have : d₄ = 0 ∧ d₅ = 0 := by omega
          exact Or.inr (Or.inr (Or.inl ⟨by omega, a, b, this.1, this.2⟩))
        · have : d₁ = 0 ∧ d₂ = 0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨this.1, this.2, a, b, by omega⟩)))
        · have : d₁ = 0 ∧ d₂ = 0 := by omega
          exact Or.inr (Or.inl ⟨this.1, this.2, a, by omega, b⟩)
        · have : d₂ = 0 ∧ d₃ = 0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨a, this.1, this.2, b, by omega⟩)))))))
        · have : d₃ = 0 ∧ d₄ = 0 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by omega, a, this.1, this.2, b⟩)))))))
        · have h135 : (d₁ = 1 ∧ d₃ = 0 ∧ d₅ = 0) ∨ (d₁ = 0 ∧ d₃ = 0 ∧ d₅ = 1) ∨
              (d₁ = 0 ∧ d₃ = 1 ∧ d₅ = 0) := by omega
          rcases h135 with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, a, y, b, z⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, a, y, b, z⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, a, y, b, z⟩))))))
      -- On every Figure-1 structure of `s = 14`, `11 ≤ opt` (`P + 6⁺-bridge`), hence `opt = 11`!
      have h11 : 11 ≤ st.compOpt (.fivePath p) := by
        rcases (isFig1FourteenTuple_iff _ _ _ _ _).mp hfig1 with
          ⟨h1, h2', h3, _, _⟩ | ⟨_, _, h3, h4, h5⟩ | ⟨h1, h2', h3, _, _⟩ |
          ⟨_, _, h3, h4, h5⟩ | ⟨h1, h2', _, h4, _⟩ | ⟨_, h2', _, h4, h5⟩ |
          ⟨_, h2', h3, h4, _⟩ | ⟨h1, _, _, h4, h5⟩ | ⟨h1, h2', _, _, h5⟩
        · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₃ h3 p.toSubgraph_adj₁₂
            ⟨(Ne.symm hnd.1.2.1), (Ne.symm hnd.2.1.1)⟩ (by omega) (by omega)
        · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₃ h3 p.toSubgraph_adj₄₅
            ⟨hnd.2.2.1.1, hnd.2.2.1.2⟩ (by omega) (by omega)
        · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₃ h3 p.toSubgraph_adj₁₂
            ⟨(Ne.symm hnd.1.2.1), (Ne.symm hnd.2.1.1)⟩ (by omega) (by omega)
        · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₃ h3 p.toSubgraph_adj₄₅
            ⟨hnd.2.2.1.1, hnd.2.2.1.2⟩ (by omega) (by omega)
        · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₄ h4 p.toSubgraph_adj₁₂
            ⟨(Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1)⟩ (by omega) (by omega)
        · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₂ h2' p.toSubgraph_adj₄₅
            ⟨hnd.2.1.2.1, hnd.2.1.2.2⟩ (by omega) (by omega)
        · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₄ h4 p.toSubgraph_adj₂₃
            ⟨(Ne.symm hnd.2.1.2.1), (Ne.symm hnd.2.2.1.1)⟩ (by omega) (by omega)
        · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₁ h1 p.toSubgraph_adj₄₅
            ⟨hnd.1.2.2.1, hnd.1.2.2.2⟩ (by omega) (by omega)
        · exact fivePath_opt_ge_11_of_P_and_bridge st hKc hv₅ h5 p.toSubgraph_adj₁₂
            ⟨(Ne.symm hnd.1.2.2.2), (Ne.symm hnd.2.1.2.2)⟩ (by omega) (by omega)
      exact ⟨by omega, hfig1⟩
    · intro hncrit
      by_contra hlt12
      exact hncrit (st.isRawCritical_iff.mpr ⟨hKc, by omega⟩)

end Lemma12

end Papers.arxiv_2304_12779
