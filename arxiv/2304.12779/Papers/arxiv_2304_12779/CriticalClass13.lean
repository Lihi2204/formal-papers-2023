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

public import Papers.arxiv_2304_12779.CriticalClass

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Classification of Critical Components, Part II (Lemma 13)

This module formalizes **Lemma 13 (`lemma13`, `main.tex:1082–1208`)** of Gong–Chen–Lin–Zhan
(`arXiv:2304.12779`), completely classifying all components with exactly one `2`-anchor (Figure 1,
single-`2`-anchor cases), including `opt(K) = 5` for the middle-`2`-anchor `(0, 0, 2, 0, 0)`
structure.

## Main results

- `lemma13_middle_opt_eq_five`: `compOpt st (.fivePath p) = 5` for degree tuple `(0, 0, 2, 0, 0)`.
- `lemma13_edge_star`: edge and star cases of **Lemma 13** (statements 1–2).
- `lemma13_fivePath`: $5$-path case of **Lemma 13** (statements 3–5).
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section Lemma13

variable {V : Type*}

/-- Helper: one `2`-anchor `c` plus a disjoint edge `[a, b]` with at least one nonzero endpoint
give `9 ≤ compOpt (.fivePath p)`. -/
private theorem fivePath_opt_ge_9_of_P_and_edge [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p)) {c a b : V}
    (hc : c ∈ (HComp.fivePath p).verts) (hdc : st.anchorDeg (.fivePath p) c = 2)
    (hab : p.toSubgraph.Adj a b) (hdisj : c ≠ a ∧ c ≠ b)
    (hnz : 1 ≤ st.anchorDeg (.fivePath p) a ∨ 1 ≤ st.anchorDeg (.fivePath p) b) :
    9 ≤ st.compOpt (.fivePath p) := by
  obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ := st.exists_anchorP hKc hdc
  obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ := st.fivePath_edge_path hKc hab hnz
  have ⟨_, hab_sub⟩ := st.fivePath_subpath_2 hab
  have hge := st.compOpt_ge_of_disjoint_regions hKc
    [(l₁, {c}), (l₂, {x | x ∈ [a, b]})]
    (by
      intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
      rcases hitem with rfl | rfl <;> dsimp only
      · exact ⟨hl₁_vp, by omega, by simpa using hc, hl₁_reg⟩
      · exact ⟨hl₂_vp, hl₂_len, fun x hx => hab_sub x hx, hl₂_reg⟩)
    (by
      rw [List.pairwise_pair]; dsimp only
      rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
      rcases hx2 with rfl | rfl
      · exact hdisj.1 rfl
      · exact hdisj.2 rfl)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge; omega

/-- Helper: one `2`-anchor `c` plus two disjoint nonzero edges `[a₁, b₁]` and `[a₂, b₂]` give
`13 ≤ compOpt (.fivePath p)`. -/
private theorem fivePath_opt_ge_13_of_P_and_two_edges [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p)) {c a₁ b₁ a₂ b₂ : V}
    (hc : c ∈ (HComp.fivePath p).verts) (hdc : st.anchorDeg (.fivePath p) c = 2)
    (hab₁ : p.toSubgraph.Adj a₁ b₁) (hab₂ : p.toSubgraph.Adj a₂ b₂)
    (hd1 : c ≠ a₁ ∧ c ≠ b₁) (hd2 : c ≠ a₂ ∧ c ≠ b₂)
    (hd12 : Disjoint ({x : V | x ∈ [a₁, b₁]} : Set V) {x | x ∈ [a₂, b₂]})
    (hnz1 : 1 ≤ st.anchorDeg (.fivePath p) a₁ ∨ 1 ≤ st.anchorDeg (.fivePath p) b₁)
    (hnz2 : 1 ≤ st.anchorDeg (.fivePath p) a₂ ∨ 1 ≤ st.anchorDeg (.fivePath p) b₂) :
    13 ≤ st.compOpt (.fivePath p) := by
  obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ := st.exists_anchorP hKc hdc
  obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ := st.fivePath_edge_path hKc hab₁ hnz1
  obtain ⟨l₃, hl₃_vp, hl₃_len, hl₃_reg⟩ := st.fivePath_edge_path hKc hab₂ hnz2
  have ⟨_, hab₁_sub⟩ := st.fivePath_subpath_2 hab₁
  have ⟨_, hab₂_sub⟩ := st.fivePath_subpath_2 hab₂
  have hge := st.compOpt_ge_of_disjoint_regions hKc
    [(l₁, {c}), (l₂, {x | x ∈ [a₁, b₁]}), (l₃, {x | x ∈ [a₂, b₂]})]
    (by
      intro item hitem; rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hitem
      rcases hitem with rfl | rfl | rfl <;> dsimp only
      · exact ⟨hl₁_vp, by omega, by simpa using hc, hl₁_reg⟩
      · exact ⟨hl₂_vp, hl₂_len, fun x hx => hab₁_sub x hx, hl₂_reg⟩
      · exact ⟨hl₃_vp, hl₃_len, fun x hx => hab₂_sub x hx, hl₃_reg⟩)
    (by
      refine list_pairwise_three ?_ ?_ hd12
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with rfl | rfl
        · exact hd1.1 rfl
        · exact hd1.2 rfl
      · rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with rfl | rfl
        · exact hd2.1 rfl
        · exact hd2.2 rfl)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge; omega

/-- Helper: one `2`-anchor `c` plus a disjoint 3-path `[a, b, d]` with both `a, d` nonzero give
`12 ≤ compOpt (.fivePath p)`. -/
private theorem fivePath_opt_ge_12_of_P_and_3bridge [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p)) {c a b d : V}
    (hc : c ∈ (HComp.fivePath p).verts) (hdc : st.anchorDeg (.fivePath p) c = 2)
    (hnd3 : [a, b, d].Nodup) (hab : p.toSubgraph.Adj a b) (hbd : p.toSubgraph.Adj b d)
    (hdisj : c ≠ a ∧ c ≠ b ∧ c ≠ d)
    (ha : 1 ≤ st.anchorDeg (.fivePath p) a) (hd : 1 ≤ st.anchorDeg (.fivePath p) d) :
    12 ≤ st.compOpt (.fivePath p) := by
  have had : a ≠ d := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3
    exact hnd3.1.2
  obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ := st.exists_anchorP hKc hdc
  have ⟨h3_vp, h3_sub⟩ := st.fivePath_subpath_3 hnd3 hab hbd
  obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
    st.exists_bridge_path hKc h3_vp h3_sub rfl rfl had ha hd
  have hge := st.compOpt_ge_of_disjoint_regions hKc
    [(l₁, {c}), (l₂, {x | x ∈ [a, b, d]})]
    (by
      intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
      rcases hitem with rfl | rfl <;> dsimp only
      · exact ⟨hl₁_vp, by omega, by simpa using hc, hl₁_reg⟩
      · exact ⟨hl₂_vp, by simp at hl₂_len; omega, fun x hx => h3_sub x hx, hl₂_reg⟩)
    (by
      rw [List.pairwise_pair]; dsimp only
      rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
      rcases hx2 with rfl | rfl | rfl
      · exact hdisj.1 rfl
      · exact hdisj.2.1 rfl
      · exact hdisj.2.2 rfl)
  simp at hge hl₂_len; omega

/-- Helper: one `2`-anchor at `v₁` or `v₅` gives `9 ≤ compOpt (.fivePath p)` using `P` (≥5) plus
the remaining 4-subpath of `p` (4). -/
private theorem fivePath_opt_ge_9_of_end_two [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) {p : FivePathComp G}
    (hKc : st.IsCenter (.fivePath p))
    (h : st.anchorDeg (.fivePath p) p.v₁ = 2 ∨ st.anchorDeg (.fivePath p) p.v₅ = 2) :
    9 ≤ st.compOpt (.fivePath p) := by
  have hnd := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hv₁ : p.v₁ ∈ (HComp.fivePath p).verts := by
    simp [HComp.verts_fivePath, FivePathComp.verts_eq]
  have hv₅ : p.v₅ ∈ (HComp.fivePath p).verts := by
    simp [HComp.verts_fivePath, FivePathComp.verts_eq]
  obtain ⟨hvp, hsub⟩ := fivePath_full_vp st p
  rcases h with hd1 | hd5
  · obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ := st.exists_anchorP hKc hd1
    have h4vp : IsVertexPath (st.compGraph (.fivePath p)) [p.v₂, p.v₃, p.v₄, p.v₅] :=
      hvp.drop (n := 1) (by simp)
    have h4sub : ∀ x ∈ [p.v₂, p.v₃, p.v₄, p.v₅], x ∈ (HComp.fivePath p).verts :=
      fun x hx => hsub x (List.mem_cons_of_mem p.v₁ hx)
    have hge := st.compOpt_ge_of_disjoint_regions hKc
      [(l₁, {p.v₁}), ([p.v₂, p.v₃, p.v₄, p.v₅], {x | x ∈ [p.v₂, p.v₃, p.v₄, p.v₅]})]
      (by
        intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
        rcases hitem with rfl | rfl <;> dsimp only
        · exact ⟨hl₁_vp, by omega, by simpa using hv₁, hl₁_reg⟩
        · exact ⟨h4vp, by simp, fun x hx => h4sub x hx,
            fun x hx => st.mem_anchorRegion_iff.mpr (Or.inl hx)⟩)
      (by
        rw [List.pairwise_pair]; dsimp only
        rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
          Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with h | h | h | h
        · exact hnd.1.1 h
        · exact hnd.1.2.1 h
        · exact hnd.1.2.2.1 h
        · exact hnd.1.2.2.2 h)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at hge; omega
  · obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ := st.exists_anchorP hKc hd5
    have h4vp : IsVertexPath (st.compGraph (.fivePath p)) [p.v₁, p.v₂, p.v₃, p.v₄] :=
      hvp.take (n := 4) (by omega)
    have h4sub : ∀ x ∈ [p.v₁, p.v₂, p.v₃, p.v₄], x ∈ (HComp.fivePath p).verts := by
      intro x hx; apply hsub; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
    have hge := st.compOpt_ge_of_disjoint_regions hKc
      [(l₁, {p.v₅}), ([p.v₁, p.v₂, p.v₃, p.v₄], {x | x ∈ [p.v₁, p.v₂, p.v₃, p.v₄]})]
      (by
        intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
        rcases hitem with rfl | rfl <;> dsimp only
        · exact ⟨hl₁_vp, by omega, by simpa using hv₅, hl₁_reg⟩
        · exact ⟨h4vp, by simp, fun x hx => h4sub x hx,
            fun x hx => st.mem_anchorRegion_iff.mpr (Or.inl hx)⟩)
      (by
        rw [List.pairwise_pair]; dsimp only
        rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_singleton_iff,
          Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2; subst hx1
        rcases hx2 with h | h | h | h
        · exact hnd.1.2.2.2 h.symm
        · exact hnd.2.1.2.2 h.symm
        · exact hnd.2.2.1.2 h.symm
        · exact hnd.2.2.2.1 h.symm)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at hge; omega

/-- **Lemma 13(5) exact middle bound (`main.tex:1196-1198`)**: When `Kc` is a $5$-path with degree
tuple `(0, 0, 2, 0, 0)` (only `v₃` has satellites), `compOpt st (.fivePath p) = 5`. -/
theorem lemma13_middle_opt_eq_five [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {p : FivePathComp G} (hKc : st.IsCenter (.fivePath p))
    (h1 : st.anchorDeg (.fivePath p) p.v₁ = 0) (h2 : st.anchorDeg (.fivePath p) p.v₂ = 0)
    (h4 : st.anchorDeg (.fivePath p) p.v₄ = 0)
    (h5 : st.anchorDeg (.fivePath p) p.v₅ = 0) :
    st.compOpt (.fivePath p) = 5 := by
  classical
  apply le_antisymm _ (st.fivePath_opt_ge_five p)
  -- By Lemma 8, it suffices to bound `opt ((st.compGraph (.fivePath p)).induce (st.prunedCompVerts
  -- ...))`!
  rw [← lemma08_opt_eq st hKc]
  -- Wait: EVERY vertex in `prunedCompVerts` has size at most `5 + 2*2 = 9`!
  -- Even better, directly show EVERY `4⁺`-path `P` in `st.compGraph (.fivePath p)` passes through
  -- `p.v₃` AND visits at most `2` vertices on each side of `p.v₃` (so `P.verts.ncard ≤ 5`, and
  -- at most one path exists in any feasible packing!).
  rw [lemma08_opt_eq st hKc, RescueState.compOpt_eq]
  obtain ⟨ℱ, hℱ, hℱord⟩ := exists_opt_packing (st.compGraph (.fivePath p))
  rw [← hℱord]
  have hℱp := isFeasiblePacking_iff.mp hℱ
  have hnd := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hKcp := st.isCenter_iff.mp hKc
  -- Every satellite `S ∈ st.satsOf (.fivePath p)` is attached ONLY at `p.v₃`, is NOT a triangle,
  -- and if a star, is attached at its center vertex (Lemma 7(2)).
  have hsat_v3 : ∀ S a w, st.satMap S = some (.fivePath p, a, w) →
      a = p.v₃ ∧ ¬S.isTriangle ∧ ¬S.IsStarSatellite w := by
    intro S a w hsat
    have hanc : a ∈ p.verts := (HComp.isAnchor_fivePath_iff).mp (st.edge_valid S _ a w hsat).1
    have hpos : 0 < st.anchorDeg (.fivePath p) a := by
      rw [RescueState.anchorDeg_eq]
      exact (Set.ncard_pos (st.finite_anchorSats _ a)).mpr
        ⟨S, st.mem_anchorSats_iff.mpr ⟨w, hsat⟩⟩
    have ha3 : a = p.v₃ := by
      rw [FivePathComp.verts_eq] at hanc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hanc
      rcases hanc with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · rfl
      · omega
      · omega
    subst ha3
    have hlem7 := st.lemma07.2.2 S (.fivePath p) p.v₃ w hsat
    have hnot_inm : ¬(HComp.fivePath p).IsInternalNonMiddle p.v₃ := by
      rw [HComp.isInternalNonMiddle_fivePath_iff]
      push Not
      exact ⟨(Ne.symm hnd.2.1.1), hnd.2.2.1.1⟩
    exact ⟨rfl, fun ht => hnot_inm (hlem7.2 (Or.inl ht)),
      fun hs => hnot_inm (hlem7.2 (Or.inr hs))⟩
  -- For any `x ≠ p.v₃` in `compGraph`, every neighbor of `x` in `compGraph \ {p.v₃}` has degree ≤ 1
  -- in `compGraph \ {p.v₃}`? Specifically, every simple vertex-path `q` NOT containing `p.v₃` has
  -- length `≤ 2` (except inside a star `u₁ - c - u₂` of length `≤ 3`) — NEVER `≥ 4`!
  -- And every simple vertex-path `q` starting at `p.v₃` (`q.head? = some p.v₃`) has length `≤ 3`!
  have hbranch_len : ∀ l : List V, IsVertexPath (st.compGraph (.fivePath p)) l →
      (l.head? = some p.v₃ → l.length ≤ 3) ∧
      (p.v₃ ∉ l → l.length ≤ 3) := by
    -- Inspect any 2-step move `x - y - z` where `y ≠ p.v₃`:
    -- If `x, y, z ∈ compGraph` with `y ≠ p.v₃`, `x ≠ z`, and `x ≠ p.v₃`, `z ≠ p.v₃`:
    -- show `y` must be the center of a star satellite `S`, and `x, z` must be satellites of `S`
    -- (so both `x` and `z` have unique neighbor `y`, hence no 4-path can avoid `p.v₃` and no
    -- path starting at `p.v₃` can reach length 4!).
    have hdeg1_of_step : ∀ {a b : V}, (st.compGraph (.fivePath p)).Adj a b →
        a = p.v₃ → ∀ c : V, (st.compGraph (.fivePath p)).Adj b c → c ≠ p.v₃ →
        ∀ d : V, (st.compGraph (.fivePath p)).Adj c d → d = b := by
      intro a b hab ha3 c hbc hc3 d hcd
      subst ha3
      -- Classify `b` (neighbor of `p.v₃` in `compGraph`): either `b = p.v₂`, `b = p.v₄`, or
      -- `b = w` for some satellite `S` attached at `(p.v₃, w)`.
      rcases (st.compGraph_adj_iff).mp hab with h1 | ⟨S, hSm, h2⟩ | ⟨S, a', w, hsat, h3⟩
      · -- `b ∈ {p.v₂, p.v₄}`: `c ≠ p.v₃` forces `c ∈ {p.v₁, p.v₅}`, whose unique neighbor is `b`!
        have hp_adj : p.toSubgraph.Adj p.v₃ b := (HComp.toSubgraph_fivePath_adj_iff).mp h1
        have hb24 : b = p.v₂ ∨ b = p.v₄ := by
          -- Only neighbors of `p.v₃` in `p.toSubgraph` are `p.v₂` and `p.v₄`.
          rcases p.toSubgraph_adj_cases hp_adj with
            ⟨h31, _⟩ | ⟨h32, _⟩ | ⟨h32, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h34, _⟩ | ⟨h34, _⟩ | ⟨h35, _⟩
          · exact absurd h31.symm hnd.1.2.1
          · exact absurd h32.symm hnd.2.1.1
          · exact absurd h32.symm hnd.2.1.1
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd h34 hnd.2.2.1.1
          · exact absurd h34 hnd.2.2.1.1
          · exact absurd h35 hnd.2.2.1.2
        have hno_sat_of_ne3 : ∀ {x : V}, x ∈ (HComp.fivePath p).verts → x ≠ p.v₃ →
            ∀ y, (st.compGraph (.fivePath p)).Adj x y → p.toSubgraph.Adj x y := by
          intro x hx hx3 y hxy
          rcases (st.compGraph_adj_iff).mp hxy with hxy1 | ⟨S', hS'm, hxy2⟩ | ⟨S', a', w', hsat',
            hxy3⟩
          · exact (HComp.toSubgraph_fivePath_adj_iff).mp hxy1
          · exfalso
            obtain ⟨a', w', hsat'⟩ := st.mem_satsOf_iff.mp hS'm
            exact Set.disjoint_left.mp
              (res.disjoint_comps hKcp.1 (st.sat_mem_bad S' (.fivePath p) a' w' hsat').1
                (st.center_valid S' (.fivePath p) a' w' hsat').2.1.symm)
              hx (S'.verts_toSubgraph ▸ hxy2.fst_mem)
          · exfalso
            have ha'3 := (hsat_v3 S' a' w' hsat').1
            rcases hxy3 with ⟨hxa', _⟩ | ⟨hxw', _⟩
            · exact hx3 (hxa'.trans ha'3)
            · exact Set.disjoint_left.mp
                (res.disjoint_comps hKcp.1 (st.sat_mem_bad S' (.fivePath p) a' w' hsat').1
                  (st.center_valid S' (.fivePath p) a' w' hsat').2.1.symm)
                hx (hxw' ▸ (st.edge_valid S' (.fivePath p) a' w' hsat').2.1)
        rcases hb24 with rfl | rfl
        · have hbc_p : p.toSubgraph.Adj p.v₂ c :=
            hno_sat_of_ne3 (by simp [HComp.verts_fivePath, FivePathComp.verts_eq]) hnd.2.1.1 c hbc
          have hc1 : c = p.v₁ := by
            rcases p.toSubgraph_adj_cases hbc_p with
              ⟨h21, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h23, _⟩ | ⟨h23, _⟩ | ⟨h24, _⟩ | ⟨h24, _⟩ | ⟨h25, _⟩
            · exact absurd h21.symm hnd.1.1
            · rfl
            · exact absurd rfl hc3
            · exact absurd h23 hnd.2.1.1
            · exact absurd h23 hnd.2.1.1
            · exact absurd h24 hnd.2.1.2.1
            · exact absurd h24 hnd.2.1.2.1
            · exact absurd h25 hnd.2.1.2.2
          subst hc1
          have hcd_p : p.toSubgraph.Adj p.v₁ d :=
            hno_sat_of_ne3 (by simp [HComp.verts_fivePath, FivePathComp.verts_eq]) hnd.1.2.1 d hcd
          rcases p.toSubgraph_adj_cases hcd_p with
            ⟨_, rfl⟩ | ⟨h12, _⟩ | ⟨h12, _⟩ | ⟨h13, _⟩ | ⟨h13, _⟩ | ⟨h14, _⟩ | ⟨h14, _⟩ | ⟨h15, _⟩
          · rfl
          · exact absurd h12 hnd.1.1
          · exact absurd h12 hnd.1.1
          · exact absurd h13 hnd.1.2.1
          · exact absurd h13 hnd.1.2.1
          · exact absurd h14 hnd.1.2.2.1
          · exact absurd h14 hnd.1.2.2.1
          · exact absurd h15 hnd.1.2.2.2
        · have hbc_p : p.toSubgraph.Adj p.v₄ c :=
            hno_sat_of_ne3 (by simp [HComp.verts_fivePath,
              FivePathComp.verts_eq]) (Ne.symm hnd.2.2.1.1) c hbc
          have hc5 : c = p.v₅ := by
            rcases p.toSubgraph_adj_cases hbc_p with
              ⟨h41, _⟩ | ⟨h42, _⟩ | ⟨h42, _⟩ | ⟨h43, _⟩ | ⟨h43, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h45, _⟩
            · exact absurd h41.symm hnd.1.2.2.1
            · exact absurd h42.symm hnd.2.1.2.1
            · exact absurd h42.symm hnd.2.1.2.1
            · exact absurd h43.symm hnd.2.2.1.1
            · exact absurd h43.symm hnd.2.2.1.1
            · exact absurd rfl hc3
            · rfl
            · exact absurd h45 hnd.2.2.2.1
          subst hc5
          have hcd_p : p.toSubgraph.Adj p.v₅ d :=
            hno_sat_of_ne3 (by simp [HComp.verts_fivePath,
              FivePathComp.verts_eq]) (Ne.symm hnd.2.2.1.2) d hcd
          rcases p.toSubgraph_adj_cases hcd_p with
            ⟨h51, _⟩ | ⟨h52, _⟩ | ⟨h52, _⟩ | ⟨h53, _⟩ | ⟨h53, _⟩ | ⟨h54, _⟩ | ⟨h54, _⟩ | ⟨_, rfl⟩
          · exact absurd h51.symm hnd.1.2.2.2
          · exact absurd h52.symm hnd.2.1.2.2
          · exact absurd h52.symm hnd.2.1.2.2
          · exact absurd h53.symm hnd.2.2.1.2
          · exact absurd h53.symm hnd.2.2.1.2
          · exact absurd h54.symm hnd.2.2.2.1
          · exact absurd h54.symm hnd.2.2.2.1
          · rfl
      · exfalso
        obtain ⟨a', w', hsat'⟩ := st.mem_satsOf_iff.mp hSm
        exact Set.disjoint_left.mp
          (res.disjoint_comps hKcp.1 (st.sat_mem_bad S (.fivePath p) a' w' hsat').1
            (st.center_valid S (.fivePath p) a' w' hsat').2.1.symm)
          (by simp [HComp.verts_fivePath, FivePathComp.verts_eq]) (S.verts_toSubgraph ▸ h2.fst_mem)
      · -- `b = w ∈ S.verts` for satellite `S` attached at `(p.v₃, w)`.
        have ⟨ha'3, hSntri, hSnsat⟩ := hsat_v3 S a' w hsat
        subst ha'3
        have hbw : b = w := by
          rcases h3 with ⟨_, rfl⟩ | ⟨h3w, _⟩
          · rfl
          · exfalso
            exact Set.disjoint_left.mp
              (res.disjoint_comps hKcp.1 (st.sat_mem_bad S (.fivePath p) p.v₃ w hsat).1
                (st.center_valid S (.fivePath p) p.v₃ w hsat).2.1.symm)
              (by simp [HComp.verts_fivePath, FivePathComp.verts_eq])
              (h3w ▸ (st.edge_valid S (.fivePath p) p.v₃ w hsat).2.1)
        subst hbw
        have hSmem := (st.sat_mem_bad S (.fivePath p) p.v₃ b hsat).1
        have hSbad := (st.sat_mem_bad S (.fivePath p) p.v₃ b hsat).2
        have hbS := (st.edge_valid S (.fivePath p) p.v₃ b hsat).2.1
        -- `c ≠ p.v₃` adjacent to `b ∈ S.verts` in `compGraph` forces `S.toSubgraph.Adj b c`!
        have hbc_S : S.toSubgraph.Adj b c := by
          rcases (st.compGraph_adj_iff).mp hbc with h1 | ⟨S', hS'm, h2⟩ | ⟨S', a'', w'', hsat'',
            h3'⟩
          · exfalso
            exact Set.disjoint_left.mp
              (res.disjoint_comps hSmem hKcp.1 (st.center_valid S (.fivePath p) p.v₃ b hsat).2.1)
              hbS ((HComp.fivePath p).verts_toSubgraph ▸ h1.fst_mem)
          · obtain ⟨a'', w'', hsat''⟩ := st.mem_satsOf_iff.mp hS'm
            have hEq : S = S' := by
              by_contra hne
              exact Set.disjoint_left.mp
                (res.disjoint_comps hSmem (st.sat_mem_bad S' (.fivePath p) a'' w'' hsat'').1 hne)
                hbS (S'.verts_toSubgraph ▸ h2.fst_mem)
            exact hEq ▸ h2
          · exfalso
            have ha''3 := (hsat_v3 S' a'' w'' hsat'').1
            rcases h3' with ⟨hb_a, _⟩ | ⟨hb_w, hc_a⟩
            · exact Set.disjoint_left.mp
                (res.disjoint_comps hSmem hKcp.1 (st.center_valid S (.fivePath p) p.v₃ b hsat).2.1)
                hbS (hb_a ▸ ha''3 ▸ by simp [HComp.verts_fivePath, FivePathComp.verts_eq])
            · exact hc3 (hc_a.trans ha''3)
        -- Now `c ∈ S.verts`, `c ≠ b`; `S` is an edge or a star with `b = center`, so `c` is a
        -- leaf of `S` AND `c ≠ b` cannot be incident to any rescue edge!
        have hcS : c ∈ S.verts := S.verts_toSubgraph ▸ hbc_S.snd_mem
        have hcb : c ≠ b := hbc_S.ne.symm
        have hcd_S : S.toSubgraph.Adj c d := by
          rcases (st.compGraph_adj_iff).mp hcd with h1 | ⟨S', hS'm, h2⟩ | ⟨S', a'', w'', hsat'',
            h3'⟩
          · exfalso
            exact Set.disjoint_left.mp
              (res.disjoint_comps hSmem hKcp.1 (st.center_valid S (.fivePath p) p.v₃ b hsat).2.1)
              hcS ((HComp.fivePath p).verts_toSubgraph ▸ h1.fst_mem)
          · obtain ⟨a'', w'', hsat''⟩ := st.mem_satsOf_iff.mp hS'm
            have hEq : S = S' := by
              by_contra hne
              exact Set.disjoint_left.mp
                (res.disjoint_comps hSmem (st.sat_mem_bad S' (.fivePath p) a'' w'' hsat'').1 hne)
                hcS (S'.verts_toSubgraph ▸ h2.fst_mem)
            exact hEq ▸ h2
          · exfalso
            have ha''3 := (hsat_v3 S' a'' w'' hsat'').1
            rcases h3' with ⟨hc_a, _⟩ | ⟨hc_w, _⟩
            · exact hc3 (hc_a.trans ha''3)
            · have hEq : S = S' := by
                by_contra hne
                exact Set.disjoint_left.mp
                  (res.disjoint_comps hSmem (st.sat_mem_bad S' (.fivePath p) a'' w'' hsat'').1 hne)
                  hcS (hc_w ▸ (st.edge_valid S' (.fivePath p) a'' w'' hsat'').2.1)
              subst hEq
              rw [hsat] at hsat''
              injection hsat'' with hp
              exact hcb (hc_w.trans (congrArg (fun t => t.2.2) hp).symm)
        cases S with
        | fivePath q => exact absurd (HComp.isFivePath_fivePath q) (HComp.isBad_iff.mp hSbad)
        | triangle v u z hnd' hvu hvz huz =>
          exact absurd (HComp.isTriangle_triangle v u z hnd' hvu hvz huz) hSntri
        | edge e =>
          rw [HComp.toSubgraph_edge_adj_iff, EdgeComp.toSubgraph_eq, subgraphOfAdj_adj,
            Sym2.eq_iff] at hbc_S hcd_S
          rcases hbc_S with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hcd_S with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact absurd (h3.trans h2.symm) e.adj.ne
          · exact h3.symm.trans h1
          · exact h4.symm.trans h2
          · exact absurd (h1.trans h4.symm) e.adj.ne
        | star cs mSat extraSats hne hcn hmn hcm hextra =>
          have hbc_eq : b = cs := by
            rw [HComp.verts_star] at hbS
            rcases hbS with rfl | hsat'
            · rfl
            · exact absurd ((HComp.isStarSatellite_star_iff).mpr hsat') hSnsat
          subst hbc_eq
          rcases (HComp.toSubgraph_star_adj_iff).mp hcd_S with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd rfl hcb
          · rfl
    -- Now prove both parts of `hbranch_len`!
    intro l hl
    have hlp := isVertexPath_iff.mp hl
    constructor
    · intro hhead
      by_contra hgt
      have h4 : 4 ≤ l.length := by omega
      have h0 : l[0]'(by omega) = p.v₃ := by
        cases l with
        | nil => exact absurd rfl hlp.2.2
        | cons a rest => simpa using hhead
      have ha01 := List.isChain_iff_getElem.mp hlp.2.1 0 (by omega)
      have ha12 := List.isChain_iff_getElem.mp hlp.2.1 1 (by omega)
      have ha23 := List.isChain_iff_getElem.mp hlp.2.1 2 (by omega)
      have h2ne3 : l[2]'(by omega) ≠ p.v₃ := fun h => by
        have := (List.Nodup.getElem_inj_iff hlp.1).mp (h.trans h0.symm); omega
      have h3eq1 := hdeg1_of_step ha01 h0 (l[2]'(by omega)) ha12 h2ne3 (l[3]'(by omega)) ha23
      have := (List.Nodup.getElem_inj_iff hlp.1).mp h3eq1
      omega
    · intro hnot3
      -- Any path avoiding `p.v₃` stays in ONE of `{p.v₁,p.v₂}`, `{p.v₄,p.v₅}`, or a single `S`,
      -- all of which have no `4⁺`-path!
      by_contra hgt
      have h4 : 4 ≤ l.length := by omega
      have h0mem : l[0]'(by omega) ∈ st.compVerts (.fivePath p) :=
        (st.mem_compVerts_of_compGraph_adj (List.isChain_iff_getElem.mp hlp.2.1 0 (by omega))).1
      -- Show `l` cannot cross between `H`-components without using `p.v₃`!
      have hno_cross : ∀ (M : HComp G), M ∈ res.comps →
          ∀ {x y : V}, (st.compGraph (.fivePath p)).Adj x y →
          x ∈ M.verts → x ≠ p.v₃ → y ≠ p.v₃ → y ∈ M.verts ∧ M.toSubgraph.Adj x y := by
        intro M hM x y hxy hx hx3 hy3
        rcases (st.compGraph_adj_iff).mp hxy with h1 | ⟨S, hSm, h2⟩ | ⟨S, a', w', hsat', h3'⟩
        · have hEq : M = .fivePath p := by
            by_contra hne
            exact Set.disjoint_left.mp (res.disjoint_comps hM hKcp.1 hne) hx
              ((HComp.fivePath p).verts_toSubgraph ▸ h1.fst_mem)
          subst hEq
          exact ⟨(HComp.fivePath p).verts_toSubgraph ▸ h1.snd_mem, h1⟩
        · obtain ⟨a', w', hsat'⟩ := st.mem_satsOf_iff.mp hSm
          have hEq : M = S := by
            by_contra hne
            exact Set.disjoint_left.mp
              (res.disjoint_comps hM (st.sat_mem_bad S (.fivePath p) a' w' hsat').1 hne) hx
              (S.verts_toSubgraph ▸ h2.fst_mem)
          subst hEq
          exact ⟨M.verts_toSubgraph ▸ h2.snd_mem, h2⟩
        · exfalso
          have ha'3 := (hsat_v3 S a' w' hsat').1
          rcases h3' with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hx3 ha'3
          · exact hy3 ha'3
      -- Find the unique `M ∈ res.comps` containing `l[0]`, then all `l[i]` stay in `M` with edges
      -- in `M.toSubgraph`!
      have hexM : ∃ M ∈ res.comps, l[0]'(by omega) ∈ M.verts ∧
          (M = .fivePath p ∨ (M.isBad ∧ ¬M.isTriangle)) := by
        rcases (st.mem_compVerts_iff).mp h0mem with h0p | ⟨S, hSm, h0S⟩
        · exact ⟨.fivePath p, hKcp.1, h0p, Or.inl rfl⟩
        · obtain ⟨a', w', hsat'⟩ := st.mem_satsOf_iff.mp hSm
          exact ⟨S, (st.sat_mem_bad S (.fivePath p) a' w' hsat').1, h0S,
            Or.inr ⟨(st.sat_mem_bad S (.fivePath p) a' w' hsat').2, (hsat_v3 S a' w' hsat').2.1⟩⟩
      obtain ⟨M, hMmem, h0M, hMtype⟩ := hexM
      have hallM : ∀ i (hi : i < l.length), l[i] ∈ M.verts := by
        intro i
        induction i with
        | zero => intro _; exact h0M
        | succ k ih =>
          intro hk
          have hprev := List.isChain_iff_getElem.mp hlp.2.1 k (by omega)
          have hne_k : l[k]'(by omega) ≠ p.v₃ := fun h => hnot3 (h ▸ List.getElem_mem _)
          have hne_s : l[k + 1]'hk ≠ p.v₃ := fun h => hnot3 (h ▸ List.getElem_mem _)
          exact (hno_cross M hMmem hprev (ih (by omega)) hne_k hne_s).1
      rcases hMtype with rfl | ⟨hMbad, _⟩
      · -- `l` lies in `{p.v₁, p.v₂, p.v₄, p.v₅}`, connected in `p.toSubgraph` avoiding `p.v₃`.
        -- Impossible since `{p.v₁, p.v₂}` and `{p.v₄, p.v₅}` have no edge between them in
        -- `p.toSubgraph`!
        have hside : ∀ i (hi : i < l.length),
            (l[i] = p.v₁ ∨ l[i] = p.v₂) ∨ (l[i] = p.v₄ ∨ l[i] = p.v₅) := by
          intro i hi
          have hm := hallM i hi
          rw [HComp.verts_fivePath, FivePathComp.verts_eq] at hm
          have hne : l[i] ≠ p.v₃ := fun h => hnot3 (h ▸ List.getElem_mem hi)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with h | h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact absurd h hne
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hstep_same : ∀ i (hi : i + 1 < l.length),
            ((l[i] = p.v₁ ∨ l[i] = p.v₂) ↔ (l[i + 1] = p.v₁ ∨ l[i + 1] = p.v₂)) := by
          intro i hi
          have hprev := List.isChain_iff_getElem.mp hlp.2.1 i hi
          have hadj := (hno_cross (.fivePath p) hKcp.1 hprev (hallM i (by omega))
            (fun h => hnot3 (h ▸ List.getElem_mem _))
            (fun h => hnot3 (h ▸ List.getElem_mem _))).2
          have hadj' : p.toSubgraph.Adj l[i] l[i + 1] := (HComp.toSubgraph_fivePath_adj_iff).mp hadj
          have hne_i : l[i]'(by omega) ≠ p.v₃ := fun h => hnot3 (h ▸ List.getElem_mem _)
          have hne_s : l[i + 1]'hi ≠ p.v₃ := fun h => hnot3 (h ▸ List.getElem_mem _)
          rcases p.toSubgraph_adj_cases hadj' with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · simp [h1, h2]
          · exact absurd h2 hne_s
          · exact absurd h1 hne_i
          · exact absurd h1 hne_i
          · exact absurd h2 hne_s
          · simp [h1, h2, (Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1), (Ne.symm hnd.1.2.2.2),
            (Ne.symm hnd.2.1.2.2)]
          · simp [h1, h2, (Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1), (Ne.symm hnd.1.2.2.2),
            (Ne.symm hnd.2.1.2.2)]
        -- Thus `l[0], l[1], l[2]` all lie in the same 2-element set, contradicting `l.Nodup`!
        have h01 := hstep_same 0 (by omega)
        have h12 := hstep_same 1 (by omega)
        have h012 : (l[0]'(by omega) = p.v₁ ∨ l[0]'(by omega) = p.v₂) →
            (l[1]'(by omega) = p.v₁ ∨ l[1]'(by omega) = p.v₂) ∧
            (l[2]'(by omega) = p.v₁ ∨ l[2]'(by omega) = p.v₂) := fun h =>
          ⟨h01.mp h, h12.mp (h01.mp h)⟩
        have h0ne1 : l[0]'(by omega) ≠ l[1]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hlp.1).mp h; omega
        have h0ne2 : l[0]'(by omega) ≠ l[2]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hlp.1).mp h; omega
        have h1ne2 : l[1]'(by omega) ≠ l[2]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hlp.1).mp h; omega
        rcases hside 0 (by omega) with hL | hR
        · obtain ⟨h1L, h2L⟩ := h012 hL
          rcases hL with a | a <;> rcases h1L with b | b <;> rcases h2L with c | c
          · exact h0ne1 (a.trans b.symm)
          · exact h0ne1 (a.trans b.symm)
          · exact h0ne2 (a.trans c.symm)
          · exact h1ne2 (b.trans c.symm)
          · exact h1ne2 (b.trans c.symm)
          · exact h0ne2 (a.trans c.symm)
          · exact h0ne1 (a.trans b.symm)
          · exact h0ne1 (a.trans b.symm)
        · have hnotL0 : ¬(l[0]'(by omega) = p.v₁ ∨ l[0]'(by omega) = p.v₂) := by
            rcases hR with h | h <;> simp [h, (Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1),
              (Ne.symm hnd.1.2.2.2), (Ne.symm hnd.2.1.2.2)]
          have h1R : l[1]'(by omega) = p.v₄ ∨ l[1]'(by omega) = p.v₅ :=
            (hside 1 (by omega)).resolve_left (fun h => hnotL0 (h01.mpr h))
          have h2R : l[2]'(by omega) = p.v₄ ∨ l[2]'(by omega) = p.v₅ :=
            (hside 2 (by omega)).resolve_left (fun h => hnotL0 (h01.mpr (h12.mpr h)))
          rcases hR with a | a <;> rcases h1R with b | b <;> rcases h2R with c | c
          · exact h0ne1 (a.trans b.symm)
          · exact h0ne1 (a.trans b.symm)
          · exact h0ne2 (a.trans c.symm)
          · exact h1ne2 (b.trans c.symm)
          · exact h1ne2 (b.trans c.symm)
          · exact h0ne2 (a.trans c.symm)
          · exact h0ne1 (a.trans b.symm)
          · exact h0ne1 (a.trans b.symm)
      · -- `M` is bad, so `G.induce M.verts` has NO `4⁺`-path (`res.bad_no_geFourPath`)!
        have hvpG : IsVertexPath G l := isVertexPath_iff.mpr
          ⟨hlp.1, hlp.2.1.imp fun _ _ h => st.compGraph_le (.fivePath p) h, hlp.2.2⟩
        obtain ⟨Q, hQ, hQv, _⟩ := hvpG.exists_geKPath h4
        have hQsub : Q.verts ⊆ M.verts := by
          intro x hx; rw [hQv] at hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          exact hallM i hi
        obtain ⟨Q', hQ', _⟩ := hQ.restrict_induce hQsub
        exact res.bad_no_geFourPath hMmem hMbad Q' hQ'
  -- Every `P ∈ ℱ` contains `p.v₃` and has `P.verts.ncard ≤ 5`, hence `ℱ` has at most 1 path!
  have hP_bound : ∀ P ∈ ℱ, p.v₃ ∈ P.verts ∧ P.verts.ncard ≤ 5 := by
    intro P hP
    obtain ⟨u, v, w, hw, hlen, rfl⟩ := isGeKPath_iff.mp (hℱp.1 P hP)
    have hvp : IsVertexPath (st.compGraph (.fivePath p)) w.support :=
      IsVertexPath.of_walk_isPath hw
    have h4 : 4 ≤ w.support.length := by rw [Walk.length_support]; exact hlen
    have hv3_in : p.v₃ ∈ w.support := by
      by_contra hnot
      have := (hbranch_len w.support hvp).2 hnot
      omega
    obtain ⟨k, hk, hkv3⟩ := List.getElem_of_mem hv3_in
    -- Left half: `(w.support.take (k + 1)).reverse` starts at `p.v₃`, length `k + 1 ≤ 3`!
    -- Right half: `w.support.drop k` starts at `p.v₃`, length `len - k ≤ 3`!
    have hleft : k + 1 ≤ 3 := by
      have htk := (hvp.take (n := k + 1) (by omega)).reverse
      have hhead : (w.support.take (k + 1)).reverse.head? = some p.v₃ := by
        rw [List.head?_reverse, List.getLast?_eq_getElem?, List.length_take,
          Nat.min_eq_left (show k + 1 ≤ w.support.length by omega), Nat.add_sub_cancel,
          List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hk, hkv3]
      have hle := (hbranch_len _ htk).1 hhead
      simp only [List.length_reverse, List.length_take, Nat.min_eq_left (show k + 1 ≤
        w.support.length by omega)] at hle
      exact hle
    have hright : w.support.length - k ≤ 3 := by
      have hdr := hvp.drop (n := k) hk
      have hhead : (w.support.drop k).head? = some p.v₃ := by
        rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero,
          List.getElem?_eq_getElem hk, hkv3]
      have hle := (hbranch_len _ hdr).1 hhead
      simp only [List.length_drop] at hle
      exact hle
    refine ⟨by simpa using hv3_in, ?_⟩
    rw [ncard_verts_toSubgraph_of_isPath hw, ← Walk.length_support]
    omega
  by_cases hempty : ℱ = ∅
  · subst hempty; simp
  · obtain ⟨P, hP⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have huniq : ℱ = {P} := by
      ext Q
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hQ
        by_contra hne
        exact Set.disjoint_left.mp (hℱp.2 hQ hP hne) (hP_bound Q hQ).1 (hP_bound P hP).1
      · rintro rfl; exact hP
    rw [huniq, packingOrder_eq_ncard, packingVertices_singleton]
    exact (hP_bound P hP).2

/-- **Lemma 13 (edge and star cases, `main.tex:1082–1090`)**. -/
theorem lemma13_edge_star [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) :
    (∀ e : EdgeComp G, st.IsCenter (.edge e) → st.twoAnchorCount (.edge e) = 1 →
      (st.IsRawCritical (.edge e) →
        st.compS (.edge e) = 8 ∧ st.compOpt (.edge e) = 6 ∧
        ((st.anchorDeg (.edge e) e.v = 2 ∧ st.anchorDeg (.edge e) e.w = 1) ∨
         (st.anchorDeg (.edge e) e.v = 1 ∧ st.anchorDeg (.edge e) e.w = 2))) ∧
      (¬st.IsRawCritical (.edge e) →
        (st.compS (.edge e) = 6 ∧ 5 ≤ st.compOpt (.edge e)) ∨
        (st.compS (.edge e) = 8 ∧ 7 ≤ st.compOpt (.edge e)))) ∧
    (∀ (c mSat : V) (extraSats : Set V) hne hcn hmn hcm hextra,
      let Kst : HComp G := .star c mSat extraSats hne hcn hmn hcm hextra
      st.IsCenter Kst → st.twoAnchorCount Kst = 1 →
        st.compS Kst = 6 ∧ 5 ≤ st.compOpt Kst ∧ ¬st.IsRawCritical Kst) := by
  constructor
  · intro e hKc h1
    rw [st.twoAnchorCount_edge] at h1
    have hs := st.compS_edge hKc
    have hvle := st.anchorDeg_le_two (.edge e) e.v
    have hwle := st.anchorDeg_le_two (.edge e) e.w
    have hge5 : 5 ≤ st.compOpt (.edge e) := by
      have hor : st.anchorDeg (.edge e) e.v = 2 ∨ st.anchorDeg (.edge e) e.w = 2 := by
        split_ifs at h1 <;> omega
      rcases hor with h2 | h2
      · obtain ⟨l, hlvp, hllen, _⟩ := st.exists_anchorP hKc h2
        have hge := opt_ge_sum_of_disjoint_vertexPaths [l]
          (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨hlvp, by omega⟩)
          (by simp)
        rw [RescueState.compOpt_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at hge; omega
      · obtain ⟨l, hlvp, hllen, _⟩ := st.exists_anchorP hKc h2
        have hge := opt_ge_sum_of_disjoint_vertexPaths [l]
          (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨hlvp, by omega⟩)
          (by simp)
        rw [RescueState.compOpt_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at hge; omega
    have hcases : (st.compS (.edge e) = 6) ∨
        (st.compS (.edge e) = 8 ∧
          ((st.anchorDeg (.edge e) e.v = 2 ∧ st.anchorDeg (.edge e) e.w = 1) ∨
           (st.anchorDeg (.edge e) e.v = 1 ∧ st.anchorDeg (.edge e) e.w = 2))) := by
      split_ifs at h1 <;> omega
    constructor
    · intro hcrit
      have hle := (st.isRawCritical_iff.mp hcrit).2
      rcases hcases with hs6 | ⟨hs8, hdeg⟩
      · omega
      · have hge6 := (st.edge_opt_bounds hKc).2 (by rcases hdeg with ⟨a, b⟩ | ⟨a, b⟩ <;> omega)
        exact ⟨hs8, by omega, hdeg⟩
    · intro hncrit
      rcases hcases with hs6 | ⟨hs8, _⟩
      · exact Or.inl ⟨hs6, hge5⟩
      · refine Or.inr ⟨hs8, ?_⟩
        by_contra hlt7
        exact hncrit (st.isRawCritical_iff.mpr ⟨hKc, by omega⟩)
  · intro c mSat extraSats hne hcn hmn hcm hextra Kst hKc h1
    rw [st.twoAnchorCount_star] at h1
    have hc2 : st.anchorDeg Kst c = 2 := by
      by_cases h2 : st.anchorDeg (.star c mSat extraSats hne hcn hmn hcm hextra) c = 2
      · exact h2
      · simp only [h2, ↓reduceIte] at h1; omega
    have hs : st.compS Kst = 6 := by rw [st.compS_star hKc, hc2]
    obtain ⟨l, hlvp, hllen, _⟩ := st.exists_anchorP hKc hc2
    have hge5 : 5 ≤ st.compOpt Kst := by
      have hge := opt_ge_sum_of_disjoint_vertexPaths [l]
        (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨hlvp, by omega⟩)
        (by simp)
      rw [RescueState.compOpt_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at hge; omega
    exact ⟨hs, hge5, st.not_isRawCritical_of_lt (by omega)⟩

/-- **Lemma 13 ($5$-path case, `main.tex:1091–1106`)**: Complete characterization of every $5$-path
center with exactly one `2`-anchor (statements 3–5). -/
theorem lemma13_fivePath [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {p : FivePathComp G} (hKc : st.IsCenter (.fivePath p))
    (h1 : st.twoAnchorCount (.fivePath p) = 1) :
    (12 ≤ st.compS (.fivePath p) →
      ((st.compS (.fivePath p) = 12 ∧ 10 ≤ st.compOpt (.fivePath p)) ∨
       (st.compS (.fivePath p) = 14 ∧ 12 ≤ st.compOpt (.fivePath p)) ∨
       (st.compS (.fivePath p) = 16 ∧ 13 ≤ st.compOpt (.fivePath p))) ∧
      ¬st.IsRawCritical (.fivePath p)) ∧
    (st.compS (.fivePath p) = 10 →
      (st.IsRawCritical (.fivePath p) →
        st.compOpt (.fivePath p) = 7 ∧
        ((st.anchorDeg (.fivePath p) p.v₁ = 1 ∧ st.anchorDeg (.fivePath p) p.v₂ = 2 ∧
          st.anchorDeg (.fivePath p) p.v₃ = 0 ∧ st.anchorDeg (.fivePath p) p.v₄ = 0 ∧
          st.anchorDeg (.fivePath p) p.v₅ = 0) ∨
         (st.anchorDeg (.fivePath p) p.v₁ = 0 ∧ st.anchorDeg (.fivePath p) p.v₂ = 0 ∧
          st.anchorDeg (.fivePath p) p.v₃ = 0 ∧ st.anchorDeg (.fivePath p) p.v₄ = 2 ∧
          st.anchorDeg (.fivePath p) p.v₅ = 1))) ∧
      (¬st.IsRawCritical (.fivePath p) → 8 ≤ st.compOpt (.fivePath p))) ∧
    (st.compS (.fivePath p) = 8 →
      (st.IsRawCritical (.fivePath p) →
        (st.compOpt (.fivePath p) = 6 ∧
          ((st.anchorDeg (.fivePath p) p.v₁ = 0 ∧ st.anchorDeg (.fivePath p) p.v₂ = 2 ∧
            st.anchorDeg (.fivePath p) p.v₃ = 0 ∧ st.anchorDeg (.fivePath p) p.v₄ = 0 ∧
            st.anchorDeg (.fivePath p) p.v₅ = 0) ∨
           (st.anchorDeg (.fivePath p) p.v₁ = 0 ∧ st.anchorDeg (.fivePath p) p.v₂ = 0 ∧
            st.anchorDeg (.fivePath p) p.v₃ = 0 ∧ st.anchorDeg (.fivePath p) p.v₄ = 2 ∧
            st.anchorDeg (.fivePath p) p.v₅ = 0))) ∨
        (st.compOpt (.fivePath p) = 5 ∧
          st.anchorDeg (.fivePath p) p.v₁ = 0 ∧ st.anchorDeg (.fivePath p) p.v₂ = 0 ∧
          st.anchorDeg (.fivePath p) p.v₃ = 2 ∧ st.anchorDeg (.fivePath p) p.v₄ = 0 ∧
          st.anchorDeg (.fivePath p) p.v₅ = 0)) ∧
      (¬st.IsRawCritical (.fivePath p) → 7 ≤ st.compOpt (.fivePath p))) ∧
    (8 ≤ st.compS (.fivePath p) ∧ st.compS (.fivePath p) ≤ 16) := by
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
  rw [h1] at h2cnt
  have hs := st.compS_fivePath hKc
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
  have hs_range : 8 ≤ st.compS (.fivePath p) ∧ st.compS (.fivePath p) ≤ 16 := by
    split_ifs at h2cnt <;> omega
  have h123_nd : [p.v₁, p.v₂, p.v₃].Nodup := by simp [hnd.1.1, hnd.1.2.1, hnd.2.1.1]
  have h234_nd : [p.v₂, p.v₃, p.v₄].Nodup := by simp [hnd.2.1.1, hnd.2.1.2.1, hnd.2.2.1.1]
  have h345_nd : [p.v₃, p.v₄, p.v₅].Nodup := by simp [hnd.2.2.1.1, hnd.2.2.1.2, hnd.2.2.2.1]
  refine ⟨?_, ?_, ?_, hs_range⟩
  · -- Part 3: `12 ≤ s` (`s ∈ {12, 14, 16}`).
    intro hge12
    have hcases : st.compS (.fivePath p) = 12 ∨ st.compS (.fivePath p) = 14 ∨
        st.compS (.fivePath p) = 16 := by split_ifs at h2cnt <;> omega
    have hmain : (st.compS (.fivePath p) = 12 ∧ 10 ≤ st.compOpt (.fivePath p)) ∨
        (st.compS (.fivePath p) = 14 ∧ 12 ≤ st.compOpt (.fivePath p)) ∨
        (st.compS (.fivePath p) = 16 ∧ 13 ≤ st.compOpt (.fivePath p)) := by
      rcases hcases with hs12 | hs14 | hs16
      · refine Or.inl ⟨hs12, ?_⟩
        -- 1 two-anchor + 2 one-anchors (`d₁+d₂+d₃+d₄+d₅ = 4`).
        by_cases hc3 : d₃ = 2
        · by_cases h12b : 1 ≤ d₁ ∧ 1 ≤ d₂
          · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₃ hc3 p.toSubgraph_adj₁₂
              ⟨(Ne.symm hnd.1.2.1), (Ne.symm hnd.2.1.1)⟩ h12b.1 h12b.2).trans' (by omega)
          · by_cases h45b : 1 ≤ d₄ ∧ 1 ≤ d₅
            · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₃ hc3 p.toSubgraph_adj₄₅
                ⟨hnd.2.2.1.1, hnd.2.2.1.2⟩ h45b.1 h45b.2).trans' (by omega)
            · have h12or : 1 ≤ d₁ ∨ 1 ≤ d₂ := by split_ifs at h2cnt <;> omega
              have h45or : 1 ≤ d₄ ∨ 1 ≤ d₅ := by split_ifs at h2cnt <;> omega
              have hdisj1245 : Disjoint ({x : V | x ∈ [p.v₁, p.v₂]} : Set V)
                  {x | x ∈ [p.v₄, p.v₅]} := by
                rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq,
                  List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
                rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                · exact hnd.1.2.2.1 h
                · exact hnd.1.2.2.2 h
                · exact hnd.2.1.2.1 h
                · exact hnd.2.1.2.2 h
              exact (fivePath_opt_ge_13_of_P_and_two_edges st hKc hv₃ hc3 p.toSubgraph_adj₁₂
                p.toSubgraph_adj₄₅ ⟨(Ne.symm hnd.1.2.1), (Ne.symm hnd.2.1.1)⟩ ⟨hnd.2.2.1.1,
                  hnd.2.2.1.2⟩
                hdisj1245 h12or h45or).trans' (by omega)
        · by_cases hc1 : d₁ = 2
          · -- Two 1-anchors in `{v₂, v₃, v₄, v₅}`: bridge between them + `P_{v₁}` gives `≥ 11`!
            have h2345 : (1 ≤ d₂ ∧ 1 ≤ d₃) ∨ (1 ≤ d₃ ∧ 1 ≤ d₄) ∨ (1 ≤ d₄ ∧ 1 ≤ d₅) ∨
                (1 ≤ d₂ ∧ 1 ≤ d₄) ∨ (1 ≤ d₃ ∧ 1 ≤ d₅) ∨ (1 ≤ d₂ ∧ 1 ≤ d₅) := by
              split_ifs at h2cnt <;> omega
            rcases h2345 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₁ hc1 p.toSubgraph_adj₂₃
                ⟨hnd.1.1, hnd.1.2.1⟩ a b).trans' (by omega)
            · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₁ hc1 p.toSubgraph_adj₃₄
                ⟨hnd.1.2.1, hnd.1.2.2.1⟩ a b).trans' (by omega)
            · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₁ hc1 p.toSubgraph_adj₄₅
                ⟨hnd.1.2.2.1, hnd.1.2.2.2⟩ a b).trans' (by omega)
            · exact (fivePath_opt_ge_12_of_P_and_3bridge st hKc hv₁ hc1 h234_nd
                p.toSubgraph_adj₂₃ p.toSubgraph_adj₃₄ ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1⟩ a b).trans'
                (by omega)
            · exact (fivePath_opt_ge_12_of_P_and_3bridge st hKc hv₁ hc1 h345_nd
                p.toSubgraph_adj₃₄ p.toSubgraph_adj₄₅ ⟨hnd.1.2.1, hnd.1.2.2.1,
                  hnd.1.2.2.2⟩ a b).trans'
                (by omega)
            · -- `d₂ ≥ 1, d₅ ≥ 1`: `P_{v₁}` (5) + `[v₂,v₃]` (4) + `[v₄,v₅]` (4) = 13!
              have hdisj : Disjoint ({x : V | x ∈ [p.v₂, p.v₃]} : Set V) {x | x ∈ [p.v₄,
                p.v₅]} := by
                rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq,
                  List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
                rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                · exact hnd.2.1.2.1 h
                · exact hnd.2.1.2.2 h
                · exact hnd.2.2.1.1 h
                · exact hnd.2.2.1.2 h
              exact (fivePath_opt_ge_13_of_P_and_two_edges st hKc hv₁ hc1 p.toSubgraph_adj₂₃
                p.toSubgraph_adj₄₅ ⟨hnd.1.1, hnd.1.2.1⟩ ⟨hnd.1.2.2.1, hnd.1.2.2.2⟩ hdisj
                (Or.inl a) (Or.inr b)).trans' (by omega)
          · by_cases hc5 : d₅ = 2
            · have h1234 : (1 ≤ d₁ ∧ 1 ≤ d₂) ∨ (1 ≤ d₂ ∧ 1 ≤ d₃) ∨ (1 ≤ d₃ ∧ 1 ≤ d₄) ∨
                  (1 ≤ d₁ ∧ 1 ≤ d₃) ∨ (1 ≤ d₂ ∧ 1 ≤ d₄) ∨ (1 ≤ d₁ ∧ 1 ≤ d₄) := by
                split_ifs at h2cnt <;> omega
              rcases h1234 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
              · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₅ hc5 p.toSubgraph_adj₁₂
                  ⟨(Ne.symm hnd.1.2.2.2), (Ne.symm hnd.2.1.2.2)⟩ a b).trans' (by omega)
              · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₅ hc5 p.toSubgraph_adj₂₃
                  ⟨(Ne.symm hnd.2.1.2.2), (Ne.symm hnd.2.2.1.2)⟩ a b).trans' (by omega)
              · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₅ hc5 p.toSubgraph_adj₃₄
                  ⟨(Ne.symm hnd.2.2.1.2), (Ne.symm hnd.2.2.2.1)⟩ a b).trans' (by omega)
              · exact (fivePath_opt_ge_12_of_P_and_3bridge st hKc hv₅ hc5 h123_nd
                  p.toSubgraph_adj₁₂ p.toSubgraph_adj₂₃
                  ⟨(Ne.symm hnd.1.2.2.2), (Ne.symm hnd.2.1.2.2),
                    (Ne.symm hnd.2.2.1.2)⟩ a b).trans' (by omega)
              · exact (fivePath_opt_ge_12_of_P_and_3bridge st hKc hv₅ hc5 h234_nd
                  p.toSubgraph_adj₂₃ p.toSubgraph_adj₃₄
                  ⟨(Ne.symm hnd.2.1.2.2), (Ne.symm hnd.2.2.1.2),
                    (Ne.symm hnd.2.2.2.1)⟩ a b).trans' (by omega)
              · have hdisj : Disjoint ({x : V | x ∈ [p.v₁, p.v₂]} : Set V) {x | x ∈ [p.v₃,
                p.v₄]} := by
                  rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq,
                    List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
                  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                  · exact hnd.1.2.1 h
                  · exact hnd.1.2.2.1 h
                  · exact hnd.2.1.1 h
                  · exact hnd.2.1.2.1 h
                exact (fivePath_opt_ge_13_of_P_and_two_edges st hKc hv₅ hc5 p.toSubgraph_adj₁₂
                  p.toSubgraph_adj₃₄ ⟨(Ne.symm hnd.1.2.2.2), (Ne.symm hnd.2.1.2.2)⟩
                  ⟨(Ne.symm hnd.2.2.1.2),
                    (Ne.symm hnd.2.2.2.1)⟩ hdisj (Or.inl a) (Or.inr b)).trans' (by omega)
            · by_cases hc2 : d₂ = 2
              · by_cases h1nz : 1 ≤ d₁
                · -- `[v₁, v₂]` (6) + one of `[v₃, v₄]` / `[v₄, v₅]` (4) = 10!
                  have h345 : (1 ≤ d₃ ∨ 1 ≤ d₄) ∨ (1 ≤ d₄ ∨ 1 ≤ d₅) := by
                    split_ifs at h2cnt <;> omega
                  have ⟨h12_vp, h12_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₁₂
                  obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
                    st.exists_bridge_path hKc h12_vp h12_sub rfl rfl hnd.1.1 h1nz
                      (show 1 ≤ d₂ by omega)
                  rcases h345 with h34 | h45
                  · obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
                      st.fivePath_edge_path hKc p.toSubgraph_adj₃₄ h34
                    have ⟨_, h34_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₃₄
                    have hge := st.compOpt_ge_of_disjoint_regions hKc
                      [(l₁, {x | x ∈ [p.v₁, p.v₂]}), (l₂, {x | x ∈ [p.v₃, p.v₄]})]
                      (by
                        intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
                        rcases hitem with rfl | rfl <;> dsimp only
                        · exact ⟨hl₁_vp, by
                            simp only [List.length_cons, List.length_nil] at hl₁_len; omega,
                            fun x hx => h12_sub x hx, hl₁_reg⟩
                        · exact ⟨hl₂_vp, hl₂_len, fun x hx => h34_sub x hx, hl₂_reg⟩)
                      (by
                        rw [List.pairwise_pair]; dsimp only
                        rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq,
                          List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
                        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                        · exact hnd.1.2.1 h
                        · exact hnd.1.2.2.1 h
                        · exact hnd.2.1.1 h
                        · exact hnd.2.1.2.1 h)
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      List.length_cons, List.length_nil] at hge hl₁_len; omega
                  · obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
                      st.fivePath_edge_path hKc p.toSubgraph_adj₄₅ h45
                    have ⟨_, h45_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₄₅
                    have hge := st.compOpt_ge_of_disjoint_regions hKc
                      [(l₁, {x | x ∈ [p.v₁, p.v₂]}), (l₂, {x | x ∈ [p.v₄, p.v₅]})]
                      (by
                        intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
                        rcases hitem with rfl | rfl <;> dsimp only
                        · exact ⟨hl₁_vp, by
                            simp only [List.length_cons, List.length_nil] at hl₁_len; omega,
                            fun x hx => h12_sub x hx, hl₁_reg⟩
                        · exact ⟨hl₂_vp, hl₂_len, fun x hx => h45_sub x hx, hl₂_reg⟩)
                      (by
                        rw [List.pairwise_pair]; dsimp only
                        rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq,
                          List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
                        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                        · exact hnd.1.2.2.1 h
                        · exact hnd.1.2.2.2 h
                        · exact hnd.2.1.2.1 h
                        · exact hnd.2.1.2.2 h)
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      List.length_cons, List.length_nil] at hge hl₁_len; omega
                · -- Two 1-anchors in `{v₃, v₄, v₅}` + `P_{v₂}` gives `≥ 11`!
                  have h345 : (1 ≤ d₃ ∧ 1 ≤ d₄) ∨ (1 ≤ d₄ ∧ 1 ≤ d₅) ∨ (1 ≤ d₃ ∧ 1 ≤ d₅) := by
                    split_ifs at h2cnt <;> omega
                  rcases h345 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
                  · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₂ hc2 p.toSubgraph_adj₃₄
                      ⟨hnd.2.1.1, hnd.2.1.2.1⟩ a b).trans' (by omega)
                  · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₂ hc2 p.toSubgraph_adj₄₅
                      ⟨hnd.2.1.2.1, hnd.2.1.2.2⟩ a b).trans' (by omega)
                  · exact (fivePath_opt_ge_12_of_P_and_3bridge st hKc hv₂ hc2 h345_nd
                      p.toSubgraph_adj₃₄ p.toSubgraph_adj₄₅
                      ⟨hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2⟩ a b).trans' (by omega)
              · -- `d₄ = 2`: mirror of `d₂ = 2`.
                have hc4 : d₄ = 2 := by split_ifs at h2cnt <;> omega
                by_cases h5nz : 1 ≤ d₅
                · have h123 : (1 ≤ d₁ ∨ 1 ≤ d₂) ∨ (1 ≤ d₂ ∨ 1 ≤ d₃) := by
                    split_ifs at h2cnt; omega
                  have ⟨h45_vp, h45_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₄₅
                  obtain ⟨l₁, hl₁_vp, hl₁_len, hl₁_reg⟩ :=
                    st.exists_bridge_path hKc h45_vp h45_sub rfl rfl hnd.2.2.2.1
                      (show 1 ≤ d₄ by omega) h5nz
                  rcases h123 with h12 | h23
                  · obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
                      st.fivePath_edge_path hKc p.toSubgraph_adj₁₂ h12
                    have ⟨_, h12_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₁₂
                    have hge := st.compOpt_ge_of_disjoint_regions hKc
                      [(l₁, {x | x ∈ [p.v₄, p.v₅]}), (l₂, {x | x ∈ [p.v₁, p.v₂]})]
                      (by
                        intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
                        rcases hitem with rfl | rfl <;> dsimp only
                        · exact ⟨hl₁_vp, by
                            simp only [List.length_cons, List.length_nil] at hl₁_len; omega,
                            fun x hx => h45_sub x hx, hl₁_reg⟩
                        · exact ⟨hl₂_vp, hl₂_len, fun x hx => h12_sub x hx, hl₂_reg⟩)
                      (by
                        rw [List.pairwise_pair]; dsimp only
                        rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq,
                          List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
                        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                        · exact hnd.1.2.2.1 h.symm
                        · exact hnd.2.1.2.1 h.symm
                        · exact hnd.1.2.2.2 h.symm
                        · exact hnd.2.1.2.2 h.symm)
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      List.length_cons, List.length_nil] at hge hl₁_len; omega
                  · obtain ⟨l₂, hl₂_vp, hl₂_len, hl₂_reg⟩ :=
                      st.fivePath_edge_path hKc p.toSubgraph_adj₂₃ h23
                    have ⟨_, h23_sub⟩ := st.fivePath_subpath_2 p.toSubgraph_adj₂₃
                    have hge := st.compOpt_ge_of_disjoint_regions hKc
                      [(l₁, {x | x ∈ [p.v₄, p.v₅]}), (l₂, {x | x ∈ [p.v₂, p.v₃]})]
                      (by
                        intro item hitem; rw [List.mem_cons, List.mem_singleton] at hitem
                        rcases hitem with rfl | rfl <;> dsimp only
                        · exact ⟨hl₁_vp, by
                            simp only [List.length_cons, List.length_nil] at hl₁_len; omega,
                            fun x hx => h45_sub x hx, hl₁_reg⟩
                        · exact ⟨hl₂_vp, hl₂_len, fun x hx => h23_sub x hx, hl₂_reg⟩)
                      (by
                        rw [List.pairwise_pair]; dsimp only
                        rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_ofPred_eq,
                          List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
                        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                        · exact hnd.2.1.2.1 h.symm
                        · exact hnd.2.2.1.1 h.symm
                        · exact hnd.2.1.2.2 h.symm
                        · exact hnd.2.2.1.2 h.symm)
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      List.length_cons, List.length_nil] at hge hl₁_len; omega
                · have h123 : (1 ≤ d₁ ∧ 1 ≤ d₂) ∨ (1 ≤ d₂ ∧ 1 ≤ d₃) ∨ (1 ≤ d₁ ∧ 1 ≤ d₃) := by
                    split_ifs at h2cnt; omega
                  rcases h123 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
                  · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₄ hc4 p.toSubgraph_adj₁₂
                      ⟨(Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1)⟩ a b).trans' (by omega)
                  · exact (fivePath_opt_ge_11_of_P_and_bridge st hKc hv₄ hc4 p.toSubgraph_adj₂₃
                      ⟨(Ne.symm hnd.2.1.2.1), (Ne.symm hnd.2.2.1.1)⟩ a b).trans' (by omega)
                  · exact (fivePath_opt_ge_12_of_P_and_3bridge st hKc hv₄ hc4 h123_nd
                      p.toSubgraph_adj₁₂ p.toSubgraph_adj₂₃
                      ⟨(Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1),
                        (Ne.symm hnd.2.2.1.1)⟩ a b).trans' (by omega)
      · refine Or.inr (Or.inl ⟨hs14, ?_⟩)
        have h4nz : 4 ≤ (if 1 ≤ d₁ then 1 else 0) + (if 1 ≤ d₂ then 1 else 0) +
            (if 1 ≤ d₃ then 1 else 0) + (if 1 ≤ d₄ then 1 else 0) + (if 1 ≤ d₅ then 1 else 0) := by
          have e1 := nz_add_two_eq hd1; have e2 := nz_add_two_eq hd2; have e3 := nz_add_two_eq hd3
          have e4 := nz_add_two_eq hd4; have e5 := nz_add_two_eq hd5
          omega
        exact (lemma09_four_nonzeros st hKc h4nz).2
      · refine Or.inr (Or.inr ⟨hs16, ?_⟩)
        have hall : 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d₃ ∧ 1 ≤ d₄ ∧ 1 ≤ d₅ := by split_ifs at h2cnt <;> omega
        exact (lemma09_five_nonzeros st hKc hall.1 hall.2.1 hall.2.2.1 hall.2.2.2.1 hall.2.2.2.2).2
    refine ⟨hmain, st.not_isRawCritical_of_lt ?_⟩
    rcases hmain with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · -- Part 4: `s = 10` (1 two-anchor + 1 one-anchor, `d₁+d₂+d₃+d₄+d₅ = 3`).
    intro hs10
    constructor
    · intro hcrit
      have hle := (st.isRawCritical_iff.mp hcrit).2
      have hnot1 : d₁ ≠ 2 := fun hc1 => by
        have := fivePath_opt_ge_9_of_end_two st hKc (Or.inl hc1); omega
      have hnot5 : d₅ ≠ 2 := fun hc5 => by
        have := fivePath_opt_ge_9_of_end_two st hKc (Or.inr hc5); omega
      have hnot3 : d₃ ≠ 2 := fun hc3 => by
        have h1245 : (1 ≤ d₁ ∨ 1 ≤ d₂) ∨ (1 ≤ d₄ ∨ 1 ≤ d₅) := by split_ifs at h2cnt <;> omega
        have h9 : 9 ≤ st.compOpt (.fivePath p) := by
          rcases h1245 with h12 | h45
          · exact fivePath_opt_ge_9_of_P_and_edge st hKc hv₃ hc3 p.toSubgraph_adj₁₂
              ⟨(Ne.symm hnd.1.2.1), (Ne.symm hnd.2.1.1)⟩ h12
          · exact fivePath_opt_ge_9_of_P_and_edge st hKc hv₃ hc3 p.toSubgraph_adj₄₅
              ⟨hnd.2.2.1.1, hnd.2.2.1.2⟩ h45
        omega
      have hnot2_345 : ¬(d₂ = 2 ∧ (1 ≤ d₃ ∨ 1 ≤ d₄ ∨ 1 ≤ d₅)) := fun ⟨hc2, h345⟩ => by
        have h9 : 9 ≤ st.compOpt (.fivePath p) := by
          rcases h345 with h3 | h4 | h5
          · exact fivePath_opt_ge_9_of_P_and_edge st hKc hv₂ hc2 p.toSubgraph_adj₃₄
              ⟨hnd.2.1.1, hnd.2.1.2.1⟩ (Or.inl h3)
          · exact fivePath_opt_ge_9_of_P_and_edge st hKc hv₂ hc2 p.toSubgraph_adj₃₄
              ⟨hnd.2.1.1, hnd.2.1.2.1⟩ (Or.inr h4)
          · exact fivePath_opt_ge_9_of_P_and_edge st hKc hv₂ hc2 p.toSubgraph_adj₄₅
              ⟨hnd.2.1.2.1, hnd.2.1.2.2⟩ (Or.inr h5)
        omega
      have hnot4_123 : ¬(d₄ = 2 ∧ (1 ≤ d₁ ∨ 1 ≤ d₂ ∨ 1 ≤ d₃)) := fun ⟨hc4, h123⟩ => by
        have h9 : 9 ≤ st.compOpt (.fivePath p) := by
          rcases h123 with h1' | h2' | h3
          · exact fivePath_opt_ge_9_of_P_and_edge st hKc hv₄ hc4 p.toSubgraph_adj₁₂
              ⟨(Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1)⟩ (Or.inl h1')
          · exact fivePath_opt_ge_9_of_P_and_edge st hKc hv₄ hc4 p.toSubgraph_adj₁₂
              ⟨(Ne.symm hnd.1.2.2.1), (Ne.symm hnd.2.1.2.1)⟩ (Or.inr h2')
          · exact fivePath_opt_ge_9_of_P_and_edge st hKc hv₄ hc4 p.toSubgraph_adj₂₃
              ⟨(Ne.symm hnd.2.1.2.1), (Ne.symm hnd.2.2.1.1)⟩ (Or.inr h3)
        omega
      have htup : (d₁ = 1 ∧ d₂ = 2 ∧ d₃ = 0 ∧ d₄ = 0 ∧ d₅ = 0) ∨
          (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 ∧ d₄ = 2 ∧ d₅ = 1) := by split_ifs at h2cnt <;> omega
      have hge7 : 7 ≤ st.compOpt (.fivePath p) :=
        st.fivePath_opt_ge_seven_of_end_nz hKc (by rcases htup with ⟨a, _⟩ | ⟨_, _, _, _,
          b⟩ <;> omega)
      exact ⟨by omega, htup⟩
    · intro hncrit
      by_contra hlt8
      exact hncrit (st.isRawCritical_iff.mpr ⟨hKc, by omega⟩)
  · -- Part 5: `s = 8` (1 two-anchor, 4 zero-anchors, `d₁+d₂+d₃+d₄+d₅ = 2`).
    intro hs8
    constructor
    · intro hcrit
      have hle := (st.isRawCritical_iff.mp hcrit).2
      have hnot1 : d₁ ≠ 2 := fun hc1 => by
        have := fivePath_opt_ge_9_of_end_two st hKc (Or.inl hc1); omega
      have hnot5 : d₅ ≠ 2 := fun hc5 => by
        have := fivePath_opt_ge_9_of_end_two st hKc (Or.inr hc5); omega
      have htup : (d₁ = 0 ∧ d₂ = 2 ∧ d₃ = 0 ∧ d₄ = 0 ∧ d₅ = 0) ∨
          (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 ∧ d₄ = 2 ∧ d₅ = 0) ∨
          (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 2 ∧ d₄ = 0 ∧ d₅ = 0) := by split_ifs at h2cnt <;> omega
      rcases htup with h2only | h4only | h3only
      · have hge6 := st.fivePath_opt_ge_six_of_internal_nz hKc (Or.inl (by omega))
        exact Or.inl ⟨by omega, Or.inl h2only⟩
      · have hge6 := st.fivePath_opt_ge_six_of_internal_nz hKc (Or.inr (by omega))
        exact Or.inl ⟨by omega, Or.inr h4only⟩
      · have heq5 := lemma13_middle_opt_eq_five st hKc h3only.1 h3only.2.1
          h3only.2.2.2.1 h3only.2.2.2.2
        exact Or.inr ⟨heq5, h3only⟩
    · intro hncrit
      by_contra hlt7
      exact hncrit (st.isRawCritical_iff.mpr ⟨hKc, by omega⟩)

end Lemma13

end Papers.arxiv_2304_12779
