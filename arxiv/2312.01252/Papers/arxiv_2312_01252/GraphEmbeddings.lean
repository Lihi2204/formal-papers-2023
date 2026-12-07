module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Fleischmann, Guillermo A. Gamboa Q.,
   Karthik C. S., Josef Matějka, Jakub Petr, "On Steiner Trees of the Regular Simplex",
   arXiv:2312.01252, https://arxiv.org/abs/2312.01252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01252.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Geometry.Euclidean.SteinerTree.Interiority
import Papers.arxiv_2312_01252.CoordinateBounds
import Mathlib.Analysis.Convex.Combination

/-!
# Section 6: Progress Towards Conjecture 1.3 (Characteristic-Vector Graph Embeddings)

This module formalizes Section 6 (`arxiv.tex:751-812`) of Fleischmann, Gamboa, Karthik C. S.,
Matějka, and Petr, *On Steiner Trees of the Regular Simplex* (`arXiv:2312.01252`), proved under
standard Lean axioms:

1. **Fullness of optimal Steiner trees of `graphEdgeTerminals G`**:
   for every finite simple graph `G` with `2 ≤ G.edgeFinset.card`, every terminal in
   `graphEdgeTerminals G` satisfies `0 ≤ ⟪u - x, w - x⟫` against all points `u, w` in
   `convexHull ℝ (graphEdgeTerminals G)`, so every optimal Steiner tree of `graphEdgeTerminals G`
   is full (`isFull_of_isOptimal_graphEdgeTerminals`).
2. **Lemma 6.2 (`arxiv.tex:761-811`) and Lemma 6.1 (`arxiv.tex:756-758`)**:
   * **Isolated-vertex counterexample (`lem_6_1_and_6_2_counterexample_isolated_vertices`)**:
     adding an isolated vertex to `starGraph 2` (`m = 2` edges) produces a disconnected graph with
     disjoint closed neighborhoods whose embedding achieves the global minimum Steiner cost `√2`
     over all `2`-edge simple graphs;
   * **Sharp repaired Lemma 6.2 (`lem_6_2_disjoint_closed_neighborhoods`)**: for any finite simple
     graph `G` without isolated vertices containing two vertices with disjoint closed neighborhoods,
     contracting non-overlapping vertex pairs produces a finite simple graph `G'` without isolated
     vertices with the same number of edges, pairwise overlapping closed neighborhoods, and strictly
     smaller optimal Steiner tree cost `infSteinerCost (graphEdgeTerminals G') <
     infSteinerCost (graphEdgeTerminals G)`;
   * **Sharp repaired Lemma 6.1 (`lem_6_1_min_steiner_graph_diam_le_two`)**: any finite simple graph
     `G` without isolated vertices (`1 ≤ G.edgeFinset.card`) minimizing
     `infSteinerCost (graphEdgeTerminals G)` among `m`-edge simple graphs without isolated vertices
     is connected and has diameter `G.diam ≤ 2`.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_01252

open PaperLib PaperLib.EuclideanGeometry

/-! ### 1. Universal Fullness of Optimal Steiner Trees of `graphEdgeTerminals G` -/

/-- Edge-set cardinality bridge between `Nat.card G.edgeSet` and `G.edgeFinset.card`. -/
private lemma natCard_edgeSet_eq {V : Type*}
    (G : _root_.SimpleGraph V) [inst : Fintype G.edgeSet] :
    Nat.card G.edgeSet = (@_root_.SimpleGraph.edgeFinset _ G inst).card := by
  rw [Nat.card_eq_fintype_card,
    Fintype.card_of_finset' (@_root_.SimpleGraph.edgeFinset _ G inst)
      (fun e ↦ @_root_.SimpleGraph.mem_edgeFinset _ G e inst)]

/-- Membership in `H.edgeFinset` implies membership in `H.edgeSet` for any `Fintype` instance. -/
private lemma mem_edgeSet_of_mem_edgeFinset {W : Type*} {H : _root_.SimpleGraph W}
    {e : Sym2 W} {inst : Fintype H.edgeSet}
    (h : e ∈ @_root_.SimpleGraph.edgeFinset _ H inst) : e ∈ H.edgeSet :=
  (@_root_.SimpleGraph.mem_edgeFinset _ H e inst).mp h

/-- `graphEdgeTerminals G` has cardinality `Nat.card G.edgeSet`. -/
private lemma card_graphEdgeTerminals_eq_natCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) :
    (graphEdgeTerminals G).card = Nat.card G.edgeSet := by
  classical
  rw [card_graphEdgeTerminals]
  exact (natCard_edgeSet_eq G).symm

/-- Coordinate evaluation of `edgeCharVec u v` when `u ≠ v`. -/
theorem edgeCharVec_apply_of_ne {V : Type*} [DecidableEq V]
    {u v : V} (huv : u ≠ v) (w : V) :
    edgeCharVec u v w = if w = u ∨ w = v then 1 else 0 := by
  simp only [edgeCharVec_eq_add_single, PiLp.add_apply, PiLp.single_apply]
  by_cases hwu : w = u
  · subst hwu; simp [huv]
  · by_cases hwv : w = v
    · subst hwv; simp [huv.symm]
    · simp [hwu, hwv]

/-- Any three embedded edge vectors `x, y, z ∈ graphEdgeTerminals G` satisfy
`0 ≤ ⟪y - x, z - x⟫`. -/
theorem inner_sub_nonneg_of_mem_graphEdgeTerminals {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {x y z : EuclideanSpace ℝ V}
    (hx : x ∈ graphEdgeTerminals G) (hy : y ∈ graphEdgeTerminals G)
    (hz : z ∈ graphEdgeTerminals G) :
    0 ≤ ⟪y - x, z - x⟫ := by
  classical
  obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨e₃, he₃, rfl⟩ := Finset.mem_image.mp hz
  have hadj₁ := G.mem_edgeFinset.mp he₁
  have hadj₂ := G.mem_edgeFinset.mp he₂
  have hadj₃ := G.mem_edgeFinset.mp he₃
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      induction e₃ using Sym2.ind with
      | _ p q =>
        have hab : a ≠ b := G.ne_of_adj hadj₁
        have hcd : c ≠ d := G.ne_of_adj hadj₂
        have hpq : p ≠ q := G.ne_of_adj hadj₃
        simp only [sym2EdgeCharVec_mk]
        have hnorm_ab : ⟪edgeCharVec a b, edgeCharVec a b⟫ = 2 := by
          calc ⟪edgeCharVec a b, edgeCharVec a b⟫
              = ⟪EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b (1 : ℝ),
                  edgeCharVec a b⟫ := by rw [← edgeCharVec_eq_add_single a b]
            _ = 2 := by
              rw [inner_add_left, EuclideanSpace.inner_single_left,
                EuclideanSpace.inner_single_left,
                edgeCharVec_apply_of_ne hab a, edgeCharVec_apply_of_ne hab b]
              simp
              norm_num
        have hip_nonneg : ∀ u₁ v₁ u₂ v₂ : V,
            0 ≤ ⟪edgeCharVec u₁ v₁, edgeCharVec u₂ v₂⟫ := fun u₁ v₁ u₂ v₂ ↦ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_nonneg fun w _ ↦ ?_
          simp only [star_trivial, edgeCharVec_eq_add_single, PiLp.add_apply, PiLp.single_apply]
          split_ifs <;> positivity
        have hip_le2 : ∀ u v : V, u ≠ v → ⟪edgeCharVec u v, edgeCharVec a b⟫ ≤ 2 := by
          intro u v huv
          have h1 : ⟪EuclideanSpace.single u (1 : ℝ), edgeCharVec a b⟫ ≤ 1 := by
            rw [EuclideanSpace.inner_single_left, edgeCharVec_apply_of_ne hab u]
            split_ifs <;> norm_num
          have h2 : ⟪EuclideanSpace.single v (1 : ℝ), edgeCharVec a b⟫ ≤ 1 := by
            rw [EuclideanSpace.inner_single_left, edgeCharVec_apply_of_ne hab v]
            split_ifs <;> norm_num
          rw [edgeCharVec_eq_add_single u v, inner_add_left]
          linarith
        -- Case split on whether {c, d} or {p, q} equals {a, b}, overlaps in 1 vertex, or 0!
        have hcount : ∀ u v : V, u ≠ v →
            ⟪edgeCharVec u v, edgeCharVec a b⟫ = 0 ∨
            ⟪edgeCharVec u v, edgeCharVec a b⟫ = 1 ∨
            s(u, v) = s(a, b) := by
          intro u v huv
          rw [edgeCharVec_eq_add_single u v, inner_add_left, EuclideanSpace.inner_single_left,
            EuclideanSpace.inner_single_left, edgeCharVec_apply_of_ne hab u,
            edgeCharVec_apply_of_ne hab v]
          by_cases hu : u = a ∨ u = b <;> by_cases hv : v = a ∨ v = b
          · refine Or.inr (Or.inr (Sym2.eq_iff.mpr ?_))
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (huv rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (huv rfl).elim
          · simp [hu, hv]
          · simp [hu, hv]
          · simp [hu, hv]
        have hexpand : ⟪edgeCharVec c d - edgeCharVec a b, edgeCharVec p q - edgeCharVec a b⟫ =
            ⟪edgeCharVec c d, edgeCharVec p q⟫ - ⟪edgeCharVec c d, edgeCharVec a b⟫ -
              ⟪edgeCharVec p q, edgeCharVec a b⟫ + 2 := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right, hnorm_ab,
            real_inner_comm (edgeCharVec a b) (edgeCharVec p q)]
          ring
        rcases hcount c d hcd with hc0 | hc1 | hcab
        · have hp_le := hip_le2 p q hpq
          have hnn := hip_nonneg c d p q
          linarith
        · rcases hcount p q hpq with hp0 | hp1 | hpab
          · have hnn := hip_nonneg c d p q
            linarith
          · have hnn := hip_nonneg c d p q
            linarith
          · have heq : edgeCharVec p q = edgeCharVec a b := by
              rw [← sym2EdgeCharVec_mk p q, hpab, sym2EdgeCharVec_mk]
            rw [heq, sub_self, inner_zero_right]
        · have heq : edgeCharVec c d = edgeCharVec a b := by
            rw [← sym2EdgeCharVec_mk c d, hcab, sym2EdgeCharVec_mk]
          rw [heq, sub_self, inner_zero_left]

/-- Every optimal Steiner tree `T` of `graphEdgeTerminals G` (`2 ≤ G.edgeFinset.card`) has all
terminals of degree `1` and is therefore full (`T.IsFull`). -/
theorem isFull_of_isOptimal_graphEdgeTerminals {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} (hG2 : 2 ≤ Nat.card G.edgeSet)
    {T : SteinerTree (graphEdgeTerminals G)} (hopt : T.IsOptimal) :
    (∀ p : ↥T.vertices, p.1 ∈ graphEdgeTerminals G → T.vertexDegree p = 1) ∧
      T.IsFull := by
  classical
  let P := graphEdgeTerminals G
  have hP2 : 2 ≤ P.card := by rwa [card_graphEdgeTerminals_eq_natCard]
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hconv := T.vertices_subset_convexHull hP_ne hopt.1
  have hleaf : ∀ p : ↥T.vertices, p.1 ∈ P → T.vertexDegree p = 1 := by
    intro p hp
    refine T.vertexDegree_eq_one_of_inner_nonneg hP2
      (fun u w hpu hpw huw ↦ T.two_pi_div_three_le_angle hopt.1 hpu hpw huw)
      (fun u w _ _ _ ↦ ?_)
    obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := Finset.mem_convexHull'.mp (hconv u.2)
    obtain ⟨β, hβ_nn, hβ_sum, hβ_eq⟩ := Finset.mem_convexHull'.mp (hconv w.2)
    have hu_sub : (u : EuclideanSpace ℝ V) - (p : _) = ∑ y ∈ P, α y • (y - (p : _)) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hα_eq, hα_sum, one_smul]
    have hw_sub : (w : EuclideanSpace ℝ V) - (p : _) = ∑ z ∈ P, β z • (z - (p : _)) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hβ_eq, hβ_sum, one_smul]
    rw [hu_sub, hw_sub, sum_inner]
    refine Finset.sum_nonneg fun y hy ↦ ?_
    rw [inner_sum]
    refine Finset.sum_nonneg fun z hz ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_nonneg (hα_nn y hy)
      (mul_nonneg (hβ_nn z hz) (inner_sub_nonneg_of_mem_graphEdgeTerminals hp hy hz))
  exact ⟨hleaf, (T.isFull_iff_forall_terminal_vertexDegree_eq_one hP2
    (hopt.isCandidateOptimal hP_ne).2).mpr hleaf⟩

/-! ### 2. Isolated-Vertex Counterexample to Unconditional Lemmas 6.1 and 6.2 -/

/-- Closed neighborhood `{v} ∪ G.neighborFinset v` of a vertex `v` in a finite simple graph `G`. -/
@[expose]
def closedNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) (v : V) : Finset V :=
  insert v (by classical exact G.neighborFinset v)

theorem closedNeighborhood_eq_insert {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) (v : V) :
    closedNeighborhood G v = insert v (by classical exact G.neighborFinset v) :=
  rfl

theorem mem_closedNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {v u : V} :
    u ∈ closedNeighborhood G v ↔ u = v ∨ G.Adj v u := by
  classical
  simp [closedNeighborhood, _root_.SimpleGraph.mem_neighborFinset]

/-- **Counterexample to Literal Unconditional Lemmas 6.1 and 6.2 (`arxiv.tex:756-763`)**:
when isolated vertices are permitted, adding an isolated vertex `3` to `K_{1, 2}` on `Fin 4` yields
a disconnected `2`-edge graph `G` (`¬ G.Connected`) having two vertices `0` and `3` with disjoint
closed neighborhoods (`Disjoint (closedNeighborhood G 0) (closedNeighborhood G 3)`), yet
`infSteinerCost (graphEdgeTerminals G) = √2` is already less than or equal to
`infSteinerCost (graphEdgeTerminals G')` for **every** finite simple graph `G'` with `2` edges. -/
theorem lem_6_1_and_6_2_counterexample_isolated_vertices :
    ∃ G : _root_.SimpleGraph (Fin 4),
      Nat.card G.edgeSet = 2 ∧
      ¬ G.Connected ∧
      Disjoint (closedNeighborhood G 0) (closedNeighborhood G 3) ∧
      ∀ (n : ℕ) (G' : _root_.SimpleGraph (Fin n)),
        Nat.card G'.edgeSet = 2 →
        infSteinerCost (graphEdgeTerminals G) ≤ infSteinerCost (graphEdgeTerminals G') := by
  classical
  let E_set : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2)}
  let G : _root_.SimpleGraph (Fin 4) := _root_.SimpleGraph.fromEdgeSet (E_set : Set (Sym2 (Fin 4)))
  have hG_edges_any : ∀ (inst : Fintype G.edgeSet),
      @_root_.SimpleGraph.edgeFinset _ G inst = E_set := fun inst ↦ by
    ext e
    rw [@_root_.SimpleGraph.mem_edgeFinset _ G e inst]
    induction e using Sym2.ind with
    | _ u v =>
      rw [_root_.SimpleGraph.mem_edgeSet, _root_.SimpleGraph.fromEdgeSet_adj]
      simp only [Finset.mem_coe]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rintro rfl
      fin_cases u <;> simp [E_set] at h
  have hG_card : Nat.card G.edgeSet = 2 := by
    rw [natCard_edgeSet_eq G, hG_edges_any _]; decide
  have hnot_conn : ¬ G.Connected := by
    intro hconn
    obtain ⟨wk⟩ := hconn 3 0
    cases wk with
    | @cons _ b _ hab _ =>
      have he : s((3 : Fin 4), b) ∈ E_set :=
        hG_edges_any (Fintype.ofFinite _) ▸
          (@_root_.SimpleGraph.mem_edgeFinset _ G s(3, b) (Fintype.ofFinite _)).mpr hab
      fin_cases b <;> simp [E_set] at he
  have hdisj : Disjoint (closedNeighborhood G 0) (closedNeighborhood G 3) := by
    rw [Finset.disjoint_left]
    intro v hv0 hv3
    simp only [closedNeighborhood, Finset.mem_insert,
      _root_.SimpleGraph.mem_neighborFinset] at hv0 hv3
    rcases hv3 with rfl | hadj3
    · rcases hv0 with h | hadj0
      · exact absurd h (by decide)
      · have he : s((0 : Fin 4), (3 : Fin 4)) ∈ E_set :=
          hG_edges_any (Fintype.ofFinite _) ▸
            (@_root_.SimpleGraph.mem_edgeFinset _ G s(0, 3) (Fintype.ofFinite _)).mpr hadj0
        simp [E_set] at he
    · have he : s((3 : Fin 4), v) ∈ E_set :=
        hG_edges_any (Fintype.ofFinite _) ▸
          (@_root_.SimpleGraph.mem_edgeFinset _ G s(3, v) (Fintype.ofFinite _)).mpr hadj3
      fin_cases v <;> simp [E_set] at he
  -- Upper bound infSteinerCost (graphEdgeTerminals G) ≤ √2
  have hcost_G : infSteinerCost (graphEdgeTerminals G) ≤ Real.sqrt 2 := by
    have hP_eq : graphEdgeTerminals G = {edgeCharVec 0 1, edgeCharVec 0 2} := by
      simp [graphEdgeTerminals_eq_image, hG_edges_any _, E_set]
    let p₁ : EuclideanSpace ℝ (Fin 4) := edgeCharVec 0 1
    let p₂ : EuclideanSpace ℝ (Fin 4) := edgeCharVec 0 2
    have hdist12 : dist p₁ p₂ = Real.sqrt 2 := by
      rw [EuclideanSpace.dist_eq]
      congr 1
      rw [Fin.sum_univ_four]
      dsimp only [p₁, p₂]
      simp only [edgeCharVec_apply_of_ne (by decide : (0 : Fin 4) ≠ 1),
        edgeCharVec_apply_of_ne (by decide : (0 : Fin 4) ≠ 2), Real.dist_eq]
      norm_num
    let f2 : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![p₁, p₂]
    let H2 : _root_.SimpleGraph (Fin 2) := ⊤
    have hH2_conn : H2.Connected := _root_.SimpleGraph.connected_top
    have hf2P : ∀ q ∈ graphEdgeTerminals G, ∃ i : Fin 2, f2 i = q := by
      intro q hq; rw [hP_eq] at hq
      rcases Finset.mem_insert.mp hq with rfl | hq2
      · exact ⟨0, rfl⟩
      · rw [Finset.mem_singleton.mp hq2]; exact ⟨1, rfl⟩
    obtain ⟨T₀, _, hT₀_le⟩ := exists_steinerTree_le_edge_sum H2 hH2_conn f2 hf2P
    have hH2_sum : ∀ (inst : Fintype H2.edgeSet),
        ∑ e ∈ @_root_.SimpleGraph.edgeFinset _ H2 inst, edgeLength f2 e = Real.sqrt 2 :=
      fun inst ↦ by
        have hE2 : @_root_.SimpleGraph.edgeFinset _ H2 inst = {s(0, 1)} := by
          ext e; rw [@_root_.SimpleGraph.mem_edgeFinset _ H2 e inst]
          induction e using Sym2.ind with | _ a b =>
            fin_cases a <;> fin_cases b <;> simp [H2]
        rw [hE2, Finset.sum_singleton, edgeLength_mk]
        exact hdist12
    exact (infSteinerCost_le_cost T₀).trans (hT₀_le.trans (hH2_sum _).le)
  -- Lower bound √2 ≤ infSteinerCost (graphEdgeTerminals G') for every 2-edge graph G'
  refine ⟨G, hG_card, hnot_conn, hdisj, fun n G' hG'2 ↦ hcost_G.trans ?_⟩
  have hP'_card : (graphEdgeTerminals G').card = 2 := by
    rwa [card_graphEdgeTerminals_eq_natCard]
  obtain ⟨x, y, hxy_ne, hP'_eq⟩ := Finset.card_eq_two.mp hP'_card
  have hx_in : x ∈ graphEdgeTerminals G' := hP'_eq ▸ Finset.mem_insert_self x {y}
  have hy_in : y ∈ graphEdgeTerminals G' :=
    hP'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have hdist_xy_ge : Real.sqrt 2 ≤ dist x y := by
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx_in
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hy_in
    have hadj₁ := G'.mem_edgeFinset.mp he₁
    have hadj₂ := G'.mem_edgeFinset.mp he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hne₁ : u₁ ≠ v₁ := G'.ne_of_adj hadj₁
        have hne₂ : u₂ ≠ v₂ := G'.ne_of_adj hadj₂
        have he12_ne : s(u₁, v₁) ≠ s(u₂, v₂) := fun h ↦ hxy_ne (congrArg sym2EdgeCharVec h)
        -- Find a coordinate w where edgeCharVec u₁ v₁ w ≠ edgeCharVec u₂ v₂ w, and another w'!
        have hex_diff : ∃ w₁ w₂ : Fin n, w₁ ≠ w₂ ∧
            |edgeCharVec u₁ v₁ w₁ - edgeCharVec u₂ v₂ w₁| = 1 ∧
            |edgeCharVec u₁ v₁ w₂ - edgeCharVec u₂ v₂ w₂| = 1 := by
          have hnot_sub1 : ¬ ({u₁, v₁} : Finset (Fin n)) ⊆ {u₂, v₂} := by
            intro hsub
            have heq_set : ({u₁, v₁} : Finset (Fin n)) = {u₂, v₂} :=
              Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_pair hne₁, Finset.card_pair hne₂])
            have hu1_in : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by
              rw [← heq_set]; exact Finset.mem_insert_self u₁ {v₁}
            have hv1_in : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) := by
              rw [← heq_set]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in hv1_in
            rcases hu1_in with rfl | rfl <;> rcases hv1_in with rfl | rfl
            · exact (hne₁ rfl).elim
            · exact he12_ne rfl
            · exact he12_ne Sym2.eq_swap
            · exact (hne₁ rfl).elim
          have hnot_sub2 : ¬ ({u₂, v₂} : Finset (Fin n)) ⊆ {u₁, v₁} := by
            intro hsub
            have heq_set : ({u₂, v₂} : Finset (Fin n)) = {u₁, v₁} :=
              Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_pair hne₂, Finset.card_pair hne₁])
            apply hnot_sub1; rw [heq_set]
          obtain ⟨w₁, hw₁_in, hw₁_not⟩ := Finset.not_subset.mp hnot_sub1
          obtain ⟨w₂, hw₂_in, hw₂_not⟩ := Finset.not_subset.mp hnot_sub2
          refine ⟨w₁, w₂, fun h ↦ hw₂_not (h ▸ hw₁_in), ?_, ?_⟩
          · rw [edgeCharVec_apply_of_ne hne₁ w₁, edgeCharVec_apply_of_ne hne₂ w₁]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_in hw₁_not
            simp only [hw₁_in, hw₁_not, ↓reduceIte]; norm_num
          · rw [edgeCharVec_apply_of_ne hne₁ w₂, edgeCharVec_apply_of_ne hne₂ w₂]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw₂_in hw₂_not
            simp only [hw₂_not, hw₂_in, ↓reduceIte]; norm_num
        obtain ⟨w₁, w₂, hw12, h1, h2⟩ := hex_diff
        simp only [sym2EdgeCharVec_mk]
        rw [EuclideanSpace.dist_eq]
        refine Real.sqrt_le_sqrt ?_
        have hpair : ∑ w ∈ ({w₁, w₂} : Finset (Fin n)),
            dist (edgeCharVec u₁ v₁ w) (edgeCharVec u₂ v₂ w) ^ 2 = 2 := by
          rw [Finset.sum_pair hw12, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
            ← sq_abs (edgeCharVec u₁ v₁ w₁ - _), ← sq_abs (edgeCharVec u₁ v₁ w₂ - _), h1, h2]
          norm_num
        rw [← hpair]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ sq_nonneg _
  -- Every Steiner tree T' on graphEdgeTerminals G' contains a path from x to y, so cost ≥ dist x y!
  obtain ⟨T₀, _⟩ := exists_spanning_steinerTree (⟨x, hx_in⟩ : (graphEdgeTerminals G').Nonempty)
  refine le_csInf ⟨T₀.cost, T₀, rfl⟩ ?_
  rintro _ ⟨T', rfl⟩
  let vx : ↥T'.vertices := ⟨x, T'.subset_vertices hx_in⟩
  let vy : ↥T'.vertices := ⟨y, T'.subset_vertices hy_in⟩
  obtain ⟨p, hp_path, _⟩ :=
    (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp T'.isTree).2 vx vy
  have hwalk_tri : ∀ (a b : ↥T'.vertices) (w : T'.graph.Walk a b),
      w.IsPath →
      dist a.1 b.1 ≤ ∑ e ∈ w.edges.toFinset, edgeLength (Subtype.val : ↥T'.vertices →
        _) e := by
    intro a b w
    induction w with
    | nil => intro _; simp
    | @cons a b c hab rest ih =>
      intro hw
      have hrest_path : rest.IsPath := hw.of_cons
      have ha_not_sup : a ∉ rest.support :=
        ((_root_.SimpleGraph.Walk.cons_isPath_iff hab rest).mp hw).2
      have he_not : s(a, b) ∉ rest.edges.toFinset := fun hm ↦
        ha_not_sup (rest.fst_mem_support_of_mem_edges (List.mem_toFinset.mp hm))
      simp only [_root_.SimpleGraph.Walk.edges_cons, List.toFinset_cons]
      rw [Finset.sum_insert he_not, edgeLength_mk]
      linarith [dist_triangle a.1 b.1 c.1, ih hrest_path]
  have hsub_edges : p.edges.toFinset ⊆ T'.graph.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact T'.graph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  exact hdist_xy_ge.trans ((hwalk_tri vx vy p hp_path).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub_edges
      fun e _ _ ↦ edgeLength_nonneg _ e).trans_eq T'.cost_eq_sum.symm))

/-! ### 3. Repaired Lemma 6.2 and Lemma 6.1 Under No Isolated Vertices -/

/-- Exact rearrangement lower bound for the coordinate contraction `(x_i, x_j) ↦ (max x_i x_j, 0)`
(`arxiv.tex:773-810`). -/
private lemma max_min_sq_rearrangement (x₁ x₂ y₁ y₂ : ℝ) :
    (max x₁ x₂ - max y₁ y₂) ^ 2 + (min x₁ x₂ - min y₁ y₂) ^ 2 ≤
      (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by
  rcases le_total x₁ x₂ with hx | hx <;> rcases le_total y₁ y₂ with hy | hy
  · simp [max_eq_right hx, min_eq_left hx, max_eq_right hy, min_eq_left hy, add_comm]
  · simp only [max_eq_right hx, min_eq_left hx, max_eq_left hy, min_eq_right hy]
    nlinarith
  · simp only [max_eq_left hx, min_eq_right hx, max_eq_right hy, min_eq_left hy]
    nlinarith
  · simp [max_eq_left hx, min_eq_right hx, max_eq_left hy, min_eq_right hy]

/-- Single-step vertex contraction for Lemma 6.2:
if `G : SimpleGraph V` has no isolated vertices and `i ≠ j` have disjoint closed neighborhoods in
`G`, then contracting `j` into `i` yields a graph `G₁` on `{v : V // v ≠ j}` without isolated
vertices such that `G₁.edgeFinset.card = G.edgeFinset.card` and
`infSteinerCost (graphEdgeTerminals G₁) < infSteinerCost (graphEdgeTerminals G)`. -/
theorem lem_6_2_step_contract_disjoint_closed_neighborhoods
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    {i j : V} (hdisj : Disjoint (closedNeighborhood G i) (closedNeighborhood G j)) :
    ∃ (_h_ij : i ≠ j) (G₁ : _root_.SimpleGraph {v : V // v ≠ j}),
      (∀ v : {v : V // v ≠ j}, ∃ w : {v : V // v ≠ j}, G₁.Adj v w) ∧
      Nat.card G₁.edgeSet = Nat.card G.edgeSet ∧
      infSteinerCost (graphEdgeTerminals G₁) < infSteinerCost (graphEdgeTerminals G) := by
  classical
  have hmem_closed_self : ∀ v : V, v ∈ closedNeighborhood G v :=
    fun v ↦ Finset.mem_insert_self v _
  have hmem_closed_adj : ∀ {u v : V}, G.Adj u v → v ∈ closedNeighborhood G u := fun {u v} h ↦ by
    rw [closedNeighborhood]
    exact Finset.mem_insert_of_mem ((G.mem_neighborFinset u v).mpr h)
  have hij_ne : i ≠ j := fun h ↦
    Finset.disjoint_left.mp hdisj (h ▸ hmem_closed_self i) (hmem_closed_self j)
  have hnot_adj_ij : ¬ G.Adj i j := fun hadj ↦
    Finset.disjoint_left.mp hdisj (hmem_closed_adj hadj) (hmem_closed_self j)
  have hno_common : ∀ k : V, ¬ (G.Adj i k ∧ G.Adj j k) := fun k ⟨h1, h2⟩ ↦
    Finset.disjoint_left.mp hdisj (hmem_closed_adj h1) (hmem_closed_adj h2)
  let V₁ := {v : V // v ≠ j}
  let ι : V → V₁ := fun v ↦ if hv : v = j then ⟨i, hij_ne⟩ else ⟨v, hv⟩
  have hι_j : ι j = ⟨i, hij_ne⟩ := by simp [ι]
  have hι_ne_j : ∀ {v : V} (hv : v ≠ j), ι v = ⟨v, hv⟩ := fun hv ↦ by simp [ι, hv]
  have hι_eq_iff : ∀ x y : V, ι x = ι y ↔
      x = y ∨ (x = j ∧ y = i) ∨ (x = i ∧ y = j) := by
    intro x y
    constructor
    · intro h
      have hv := congrArg Subtype.val h
      by_cases hxj : x = j <;> by_cases hyj : y = j
      · exact Or.inl (hxj.trans hyj.symm)
      · rw [hxj, hι_j, hι_ne_j hyj] at hv; exact Or.inr (Or.inl ⟨hxj, hv.symm⟩)
      · rw [hyj, hι_ne_j hxj, hι_j] at hv; exact Or.inr (Or.inr ⟨hv, hyj⟩)
      · rw [hι_ne_j hxj, hι_ne_j hyj] at hv; exact Or.inl hv
    · rintro (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · rfl
      · rw [hx, hy, hι_j, hι_ne_j hij_ne]
      · rw [hx, hy, hι_ne_j hij_ne, hι_j]
  let G₁ : _root_.SimpleGraph V₁ :=
    _root_.SimpleGraph.fromRel fun a b ↦
      G.Adj a.1 b.1 ∨ (a.1 = i ∧ G.Adj j b.1) ∨ (b.1 = i ∧ G.Adj j a.1)
  have hG₁_adj_iff : ∀ a b : V₁, G₁.Adj a b ↔
      G.Adj a.1 b.1 ∨ (a.1 = i ∧ G.Adj j b.1) ∨ (b.1 = i ∧ G.Adj j a.1) := by
    intro a b
    rw [_root_.SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro hab; subst hab
      rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact G.loopless.irrefl _ h1
      · exact hnot_adj_ij (h1 ▸ h2.symm)
      · exact hnot_adj_ij (h1 ▸ h2.symm)
  -- G₁ has no isolated vertices
  have hG₁_no_iso : ∀ a : V₁, ∃ b : V₁, G₁.Adj a b := by
    intro a
    obtain ⟨w, haw⟩ := hno_iso a.1
    by_cases hwj : w = j
    · exact ⟨⟨i, hij_ne⟩, (hG₁_adj_iff a ⟨i, hij_ne⟩).mpr (Or.inr (Or.inr ⟨rfl, (hwj ▸ haw).symm⟩))⟩
    · exact ⟨⟨w, hwj⟩, (hG₁_adj_iff a ⟨w, hwj⟩).mpr (Or.inl haw)⟩
  -- Sym2.map ι bijects G.edgeFinset with G₁.edgeFinset!
  have hG₁_card : Nat.card G₁.edgeSet = Nat.card G.edgeSet := by
    rw [natCard_edgeSet_eq G₁, natCard_edgeSet_eq G]
    symm
    refine Finset.card_bij (fun e _ ↦ Sym2.map ι e)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun e' he' ↦ ?_)
    · rw [_root_.SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ u v =>
        change G₁.Adj (ι u) (ι v)
        rw [hG₁_adj_iff]
        by_cases huj : u = j
        · have hvj : v ≠ j := fun h ↦ G.ne_of_adj he (huj.trans h.symm)
          rw [huj, hι_j, hι_ne_j hvj]
          exact Or.inr (Or.inl ⟨rfl, huj ▸ he⟩)
        · by_cases hvj : v = j
          · rw [hvj, hι_ne_j huj, hι_j]
            exact Or.inr (Or.inr ⟨rfl, (hvj ▸ he).symm⟩)
          · rw [hι_ne_j huj, hι_ne_j hvj]
            exact Or.inl he
    · rw [_root_.SimpleGraph.mem_edgeFinset] at he₁ he₂
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hinj_aux : ∀ (a₁ b₁ a₂ b₂ : V),
              G.Adj a₁ b₁ → G.Adj a₂ b₂ → ι a₁ = ι a₂ → ι b₁ = ι b₂ →
              s(a₁, b₁) = s(a₂, b₂) := by
            intro a₁ b₁ a₂ b₂ h1 h2 ha hb
            rcases (hι_eq_iff a₁ a₂).mp ha with rfl | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
            · rcases (hι_eq_iff b₁ b₂).mp hb with rfl | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
              · rfl
              · exact (hno_common a₁ ⟨(hb2 ▸ h2).symm, (hb1 ▸ h1).symm⟩).elim
              · exact (hno_common a₁ ⟨(hb1 ▸ h1).symm, (hb2 ▸ h2).symm⟩).elim
            · rcases (hι_eq_iff b₁ b₂).mp hb with rfl | ⟨hb1, _⟩ | ⟨hb1, _⟩
              · exact (hno_common b₁ ⟨ha2 ▸ h2, ha1 ▸ h1⟩).elim
              · exact (G.ne_of_adj h1 (ha1.trans hb1.symm)).elim
              · exact (hnot_adj_ij (hb1 ▸ (ha1 ▸ h1).symm)).elim
            · rcases (hι_eq_iff b₁ b₂).mp hb with rfl | ⟨hb1, _⟩ | ⟨hb1, _⟩
              · exact (hno_common b₁ ⟨ha1 ▸ h1, ha2 ▸ h2⟩).elim
              · exact (hnot_adj_ij (ha1 ▸ hb1 ▸ h1)).elim
              · exact (G.ne_of_adj h1 (ha1.trans hb1.symm)).elim
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hinj_aux u₁ v₁ u₂ v₂ he₁ he₂ ha hb
          · exact (hinj_aux u₁ v₁ v₂ u₂ he₁ he₂.symm ha hb).trans Sym2.eq_swap
    · rw [_root_.SimpleGraph.mem_edgeFinset] at he'
      induction e' using Sym2.ind with
      | _ a b =>
        rcases (hG₁_adj_iff a b).mp he' with hab | ⟨hai, hjb⟩ | ⟨hbi, hja⟩
        · refine ⟨s(a.1, b.1), G.mem_edgeFinset.mpr hab, ?_⟩
          change s(ι a.1, ι b.1) = s(a, b)
          rw [hι_ne_j a.2, hι_ne_j b.2]
        · refine ⟨s(j, b.1), G.mem_edgeFinset.mpr hjb, ?_⟩
          have ha_eq : (⟨i, hij_ne⟩ : V₁) = a := Subtype.ext hai.symm
          change s(ι j, ι b.1) = s(a, b)
          rw [hι_j, hι_ne_j b.2, ha_eq]
        · refine ⟨s(a.1, j), G.mem_edgeFinset.mpr hja.symm, ?_⟩
          have hb_eq : (⟨i, hij_ne⟩ : V₁) = b := Subtype.ext hbi.symm
          change s(ι a.1, ι j) = s(a, b)
          rw [hι_ne_j a.2, hι_j, hb_eq]
  -- Coordinate contraction Φ : ℝ^V → ℝ^{V₁}
  let Φ (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V₁ :=
    (WithLp.equiv 2 (V₁ → ℝ)).symm fun v ↦
      if v.1 = i then max (x i) (x j) else x v.1
  have hΦ_apply : ∀ (x : EuclideanSpace ℝ V) (v : V₁),
      Φ x v = if v.1 = i then max (x i) (x j) else x v.1 := fun _ _ ↦ rfl
  have hΦ_edge : ∀ u w : V, G.Adj u w → Φ (edgeCharVec u w) = edgeCharVec (ι u) (ι w) := by
    intro u w huw
    have huw_ne : u ≠ w := G.ne_of_adj huw
    have hι_ne : ι u ≠ ι w := fun h ↦ by
      rcases (hι_eq_iff u w).mp h with heq | ⟨hu, hw⟩ | ⟨hu, hw⟩
      · exact huw_ne heq
      · exact hnot_adj_ij (hw ▸ (hu ▸ huw).symm)
      · exact hnot_adj_ij (hu ▸ hw ▸ huw)
    ext a
    rw [hΦ_apply, edgeCharVec_apply_of_ne hι_ne a]
    by_cases hai : a.1 = i
    · have ha_eq : a = ⟨i, hij_ne⟩ := Subtype.ext hai
      have hι_eq_i : ∀ v : V, (⟨i, hij_ne⟩ = ι v) ↔ (i = v ∨ j = v) := fun v ↦ by
        rw [← hι_ne_j hij_ne, hι_eq_iff]
        tauto
      simp only [↓reduceIte, ha_eq, hι_eq_i,
        edgeCharVec_apply_of_ne huw_ne i, edgeCharVec_apply_of_ne huw_ne j]
      by_cases hi_uw : i = u ∨ i = w <;> by_cases hj_uw : j = u ∨ j = w <;>
        simp [hi_uw, hj_uw] <;> tauto
    · have hι_eq_a : ∀ v : V, (a = ι v) ↔ a.1 = v := fun v ↦ by
        by_cases hvj : v = j
        · rw [hvj, hι_j]
          exact ⟨fun h ↦ (hai (congrArg Subtype.val h)).elim, fun h ↦ (a.2 h).elim⟩
        · rw [hι_ne_j hvj]
          exact ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
      simp only [hai, ↓reduceIte, edgeCharVec_apply_of_ne huw_ne a.1, hι_eq_a]
  have hΦ_P : ∀ q ∈ graphEdgeTerminals G₁, ∃ p ∈ graphEdgeTerminals G, Φ p = q := by
    intro q hq
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hq
    have hadj' : e' ∈ G₁.edgeSet := mem_edgeSet_of_mem_edgeFinset he'
    induction e' using Sym2.ind with
    | _ a b =>
      rcases (hG₁_adj_iff a b).mp hadj' with hab | ⟨hai, hjb⟩ | ⟨hbi, hja⟩
      · refine ⟨edgeCharVec a.1 b.1, Finset.mem_image.mpr
          ⟨s(a.1, b.1), G.mem_edgeFinset.mpr hab, sym2EdgeCharVec_mk _ _⟩, ?_⟩
        rw [sym2EdgeCharVec_mk, hΦ_edge a.1 b.1 hab, hι_ne_j a.2, hι_ne_j b.2]
      · have ha_eq : (⟨i, hij_ne⟩ : V₁) = a := Subtype.ext hai.symm
        refine ⟨edgeCharVec j b.1, Finset.mem_image.mpr
          ⟨s(j, b.1), G.mem_edgeFinset.mpr hjb, sym2EdgeCharVec_mk _ _⟩, ?_⟩
        rw [sym2EdgeCharVec_mk, hΦ_edge j b.1 hjb, hι_j, hι_ne_j b.2, ha_eq]
      · have hb_eq : (⟨i, hij_ne⟩ : V₁) = b := Subtype.ext hbi.symm
        refine ⟨edgeCharVec a.1 j, Finset.mem_image.mpr
          ⟨s(a.1, j), G.mem_edgeFinset.mpr hja.symm, sym2EdgeCharVec_mk _ _⟩, ?_⟩
        rw [sym2EdgeCharVec_mk, hΦ_edge a.1 j hja.symm, hι_ne_j a.2, hι_j, hb_eq]
  -- Exact squared-distance identity and rearrangement lower bound under Φ
  have hΦ_dist_sq_eq : ∀ x y : EuclideanSpace ℝ V,
      dist (Φ x) (Φ y) ^ 2 +
        ((x i - y i) ^ 2 + (x j - y j) ^ 2 - (max (x i) (x j) - max (y i) (y j)) ^ 2) =
        dist x y ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    let S_rest : Finset V := (Finset.univ.erase i).erase j
    have hV_split : ∑ v : V, dist (x v) (y v) ^ 2 =
        (x i - y i) ^ 2 + (x j - y j) ^ 2 + ∑ v ∈ S_rest, dist (x v) (y v) ^ 2 := by
      have hi_mem : i ∈ (Finset.univ : Finset V) := Finset.mem_univ i
      have hj_mem : j ∈ (Finset.univ : Finset V).erase i :=
        Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem,
        Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      ring
    have hV₁_split : ∑ a : V₁, dist (Φ x a) (Φ y a) ^ 2 =
        (max (x i) (x j) - max (y i) (y j)) ^ 2 + ∑ v ∈ S_rest, dist (x v) (y v) ^ 2 := by
      have hi₁_mem : (⟨i, hij_ne⟩ : V₁) ∈ (Finset.univ : Finset V₁) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hi₁_mem]
      congr 1
      · simp [hΦ_apply, Real.dist_eq, sq_abs]
      · refine Finset.sum_bij (fun a _ ↦ a.1)
          (fun a ha ↦ Finset.mem_erase.mpr ⟨a.2, Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp ha).1 (Subtype.ext h), Finset.mem_univ a.1⟩⟩)
          (fun a₁ _ a₂ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
              (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
          (fun a ha ↦ ?_)
        have hai : a.1 ≠ i := fun h ↦ (Finset.mem_erase.mp ha).1 (Subtype.ext h)
        simp [hΦ_apply, hai]
    rw [hV_split, hV₁_split]
    ring
  have hΦ_dist_sq : ∀ x y : EuclideanSpace ℝ V,
      dist (Φ x) (Φ y) ^ 2 + (min (x i) (x j) - min (y i) (y j)) ^ 2 ≤ dist x y ^ 2 := by
    intro x y
    linarith [hΦ_dist_sq_eq x y, max_min_sq_rearrangement (x i) (x j) (y i) (y j)]
  have hΦ_lip : ∀ x y : EuclideanSpace ℝ V, dist (Φ x) (Φ y) ≤ dist x y := by
    intro x y
    have hsq := hΦ_dist_sq x y
    have hnn : 0 ≤ (min (x i) (x j) - min (y i) (y j)) ^ 2 := sq_nonneg _
    by_contra! hgt
    have := pow_lt_pow_left₀ hgt dist_nonneg (by decide : 2 ≠ 0)
    linarith
  -- Find distinct incident edges {i, ui} and {j, uj} in G
  obtain ⟨ui, hui⟩ := hno_iso i
  obtain ⟨uj, huj⟩ := hno_iso j
  let pi : EuclideanSpace ℝ V := edgeCharVec i ui
  let pj : EuclideanSpace ℝ V := edgeCharVec j uj
  have hpi_mem : pi ∈ graphEdgeTerminals G :=
    Finset.mem_image.mpr ⟨s(i, ui), G.mem_edgeFinset.mpr hui, sym2EdgeCharVec_mk _ _⟩
  have hpj_mem : pj ∈ graphEdgeTerminals G :=
    Finset.mem_image.mpr ⟨s(j, uj), G.mem_edgeFinset.mpr huj, sym2EdgeCharVec_mk _ _⟩
  have hui_ne_j : ui ≠ j := fun h ↦ hnot_adj_ij (h ▸ hui)
  have huj_ne_i : uj ≠ i := fun h ↦ hnot_adj_ij (h ▸ huj.symm)
  have hpi_coords : pi i = 1 ∧ pi j = 0 := by
    rw [edgeCharVec_apply_of_ne (G.ne_of_adj hui) i,
      edgeCharVec_apply_of_ne (G.ne_of_adj hui) j]
    simp [hij_ne.symm, hui_ne_j.symm]
  have hpj_coords : pj i = 0 ∧ pj j = 1 := by
    rw [edgeCharVec_apply_of_ne (G.ne_of_adj huj) i,
      edgeCharVec_apply_of_ne (G.ne_of_adj huj) j]
    simp [hij_ne, huj_ne_i.symm]
  have hpi_ne_pj : pi ≠ pj := fun h ↦ by
    have := congrArg (· i) h; linarith [hpi_coords.1, hpj_coords.1]
  have hm_ge2 : 2 ≤ Nat.card G.edgeSet := by
    rw [← card_graphEdgeTerminals_eq_natCard]
    exact Finset.one_lt_card.mpr ⟨pi, hpi_mem, pj, hpj_mem, hpi_ne_pj⟩
  -- Take an optimal Steiner tree T of graphEdgeTerminals G
  obtain ⟨T, hopt⟩ :=
    exists_isOptimal_steinerTree (⟨pi, hpi_mem⟩ : (graphEdgeTerminals G).Nonempty)
  have hfP₁ : ∀ q ∈ graphEdgeTerminals G₁, ∃ w : ↥T.vertices, Φ (w : _) = q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hΦ_P q hq
    exact ⟨⟨p, T.subset_vertices hp⟩, rfl⟩
  obtain ⟨T₁, _, hT₁_le⟩ :=
    exists_steinerTree_le_edge_sum T.graph T.isTree.connected
      (fun w : ↥T.vertices ↦ Φ (w : _)) hfP₁
  -- Exhibit one edge e* of T where dist (Φ u) (Φ v) < dist u v
  have hex_strict_edge : ∃ e ∈ T.graph.edgeFinset,
      edgeLength (fun w : ↥T.vertices ↦ Φ (w : _)) e <
        edgeLength (Subtype.val : ↥T.vertices → _) e := by
    obtain ⟨hleaf_P, hfull⟩ := isFull_of_isOptimal_graphEdgeTerminals hm_ge2 hopt
    let v_pi : ↥T.vertices := ⟨pi, T.subset_vertices hpi_mem⟩
    have hdeg1 : (T.graph.neighborFinset v_pi).card = 1 := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
      exact hleaf_P v_pi hpi_mem
    obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hdeg1
    have hadj_s : T.graph.Adj v_pi s :=
      (T.graph.mem_neighborFinset _ _).mp (hs_eq ▸ Finset.mem_singleton_self s)
    refine ⟨s(v_pi, s), T.graph.mem_edgeFinset.mpr hadj_s, ?_⟩
    simp only [edgeLength_mk]
    have hsq_lt : dist (Φ v_pi.1) (Φ s.1) ^ 2 < dist v_pi.1 s.1 ^ 2 := by
      by_cases hsP : s.1 ∈ graphEdgeTerminals G
      · have hs_deg1 : (T.graph.neighborFinset s).card = 1 := by
          rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
          exact hleaf_P s hsP
        have hs_nbr : T.graph.neighborFinset s = {v_pi} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨(T.graph.mem_neighborFinset _ _).mpr hadj_s.symm, fun z hz ↦
              Finset.card_le_one_iff.mp hs_deg1.le hz
                ((T.graph.mem_neighborFinset _ _).mpr hadj_s.symm)⟩
        obtain ⟨wk⟩ := T.isTree.connected v_pi ⟨pj, T.subset_vertices hpj_mem⟩
        have hstay : ∀ a b : ↥T.vertices, T.graph.Walk a b →
            (a = v_pi ∨ a = s) → (b = v_pi ∨ b = s) := by
          intro a b w ha
          induction w with
          | nil => exact ha
          | @cons z₁ z₂ _ hz₁₂ _ ih =>
            rcases ha with rfl | rfl
            · exact ih (Or.inr (Finset.mem_singleton.mp
                (hs_eq ▸ (T.graph.mem_neighborFinset _ _).mpr hz₁₂)))
            · exact ih (Or.inl (Finset.mem_singleton.mp
                (hs_nbr ▸ (T.graph.mem_neighborFinset _ _).mpr hz₁₂)))
        rcases hstay v_pi ⟨pj, T.subset_vertices hpj_mem⟩ wk (Or.inl rfl) with h1 | h2
        · exact (hpi_ne_pj (congrArg Subtype.val h1).symm).elim
        · have hs_pj : (s : EuclideanSpace ℝ V) = pj := (congrArg Subtype.val h2).symm
          have heq := hΦ_dist_sq_eq pi pj
          change dist (Φ pi) (Φ (s : _)) ^ 2 < dist pi (s : _) ^ 2
          rw [hs_pj]
          rw [hpi_coords.1, hpi_coords.2, hpj_coords.1, hpj_coords.2] at heq
          norm_num at heq
          linarith
      · obtain ⟨w, hw_pos, _, hw_eq⟩ := T.exists_pos_weights_of_isFull hfull
          (hopt.isCandidateOptimal ⟨pi, hpi_mem⟩) hsP
        have hp_nn : ∀ p ∈ graphEdgeTerminals G, ∀ k : V, 0 ≤ p k := by
          intro p hp k
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
          induction e using Sym2.ind with
          | _ a b =>
            simp only [sym2EdgeCharVec_mk, edgeCharVec_eq_add_single, PiLp.add_apply,
              PiLp.single_apply]
            split_ifs <;> positivity
        have hsi_pos : 0 < (s : EuclideanSpace ℝ V) i := by
          have hval : (s : EuclideanSpace ℝ V) i =
              ∑ p ∈ graphEdgeTerminals G, w p * p i := by
            have h1 := congrArg (fun z : EuclideanSpace ℝ V ↦ (WithLp.ofLp z) i) hw_eq.symm
            rw [WithLp.ofLp_sum, Finset.sum_apply] at h1
            exact h1
          rw [hval]
          have hle := Finset.single_le_sum
            (fun p hp ↦ mul_nonneg (hw_pos p hp).le (hp_nn p hp i)) hpi_mem
          have hpi_w : 0 < w pi * pi i := by rw [hpi_coords.1, mul_one]; exact hw_pos pi hpi_mem
          linarith
        have hsj_pos : 0 < (s : EuclideanSpace ℝ V) j := by
          have hval : (s : EuclideanSpace ℝ V) j =
              ∑ p ∈ graphEdgeTerminals G, w p * p j := by
            have h1 := congrArg (fun z : EuclideanSpace ℝ V ↦ (WithLp.ofLp z) j) hw_eq.symm
            rw [WithLp.ofLp_sum, Finset.sum_apply] at h1
            exact h1
          rw [hval]
          have hle := Finset.single_le_sum
            (fun p hp ↦ mul_nonneg (hw_pos p hp).le (hp_nn p hp j)) hpj_mem
          have hpj_w : 0 < w pj * pj j := by rw [hpj_coords.2, mul_one]; exact hw_pos pj hpj_mem
          linarith
        have hmin_pi : min (pi i) (pi j) = 0 := by rw [hpi_coords.1, hpi_coords.2]; norm_num
        have hmin_s : 0 < min (s.1 i) (s.1 j) := lt_min hsi_pos hsj_pos
        have hsq := hΦ_dist_sq pi s.1
        rw [hmin_pi, zero_sub, neg_sq] at hsq
        have hpos_sq : 0 < min (s.1 i) (s.1 j) ^ 2 := sq_pos_of_pos hmin_s
        change dist (Φ pi) (Φ s.1) ^ 2 < dist pi s.1 ^ 2
        linarith
    by_contra! hge
    have := pow_le_pow_left₀ dist_nonneg hge 2
    linarith
  obtain ⟨e₀, he₀, hlt₀⟩ := hex_strict_edge
  have hsum_lt :
      ∑ e ∈ T.graph.edgeFinset, edgeLength (fun w : ↥T.vertices ↦ Φ w.1) e < T.cost := by
    rw [T.cost_eq_sum]
    refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, he₀, hlt₀⟩
    induction e using Sym2.ind with
    | _ a b => simp only [edgeLength_mk]; exact hΦ_lip a.1 b.1
  have hcost_lt : infSteinerCost (graphEdgeTerminals G₁) < infSteinerCost (graphEdgeTerminals G)
    := by
    rw [infSteinerCost_eq_cost_of_isOptimal hopt]
    exact (infSteinerCost_le_cost T₁).trans_lt (hT₁_le.trans_lt hsum_lt)
  exact ⟨hij_ne, G₁, hG₁_no_iso, hG₁_card, hcost_lt⟩

private lemma infSteinerCost_le_of_image_linearIsometryEquiv
    {A B : Type*} [Fintype A] [Fintype B]
    (P₁ : Finset (EuclideanSpace ℝ A)) (P₂ : Finset (EuclideanSpace ℝ B))
    (L : EuclideanSpace ℝ A ≃ₗᵢ[ℝ] EuclideanSpace ℝ B)
    (hP₂ : ∀ q, q ∈ P₂ ↔ ∃ p ∈ P₁, L p = q) :
    infSteinerCost P₂ ≤ infSteinerCost P₁ := by
  classical
  by_cases hne₁ : P₁.Nonempty
  · obtain ⟨T, hopt⟩ := exists_isOptimal_steinerTree hne₁
    have hf : ∀ q ∈ P₂, ∃ z : ↥T.vertices, L z.1 = q := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := (hP₂ q).mp hq
      exact ⟨⟨p, T.subset_vertices hp⟩, rfl⟩
    obtain ⟨T₂, _, hT₂_le⟩ :=
      exists_steinerTree_le_edge_sum T.graph T.isTree.connected
        (fun z : ↥T.vertices ↦ L z.1) hf
    have hiso_sum :
        ∑ ed ∈ T.graph.edgeFinset, edgeLength (fun z : ↥T.vertices ↦ L z.1) ed = T.cost := by
      rw [T.cost_eq_sum]
      refine Finset.sum_congr rfl fun ed _ ↦ ?_
      induction ed using Sym2.ind with
      | _ z₁ z₂ => simp only [edgeLength_mk]; exact L.isometry.dist_eq z₁.1 z₂.1
    rw [infSteinerCost_eq_cost_of_isOptimal hopt]
    exact (infSteinerCost_le_cost T₂).trans (hT₂_le.trans hiso_sum.le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne₁
    subst hne₁
    have hP₂_empty : P₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      obtain ⟨p, hp, _⟩ := (hP₂ q).mp hq
      exact Finset.notMem_empty p hp
    rw [hP₂_empty]
    obtain ⟨T₀, _, hT₀_le⟩ :=
      exists_steinerTree_le_edge_sum (⊥ : _root_.SimpleGraph Unit)
        { preconnected := fun ⟨⟩ ⟨⟩ ↦ _root_.SimpleGraph.Reachable.refl (), nonempty := ⟨()⟩ }
        (fun _ ↦ (0 : EuclideanSpace ℝ B)) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    have hbot_empty : ∀ (inst : Fintype (⊥ : _root_.SimpleGraph Unit).edgeSet),
        @_root_.SimpleGraph.edgeFinset Unit ⊥ inst = ∅ := fun inst ↦
      Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        have hmem := (@_root_.SimpleGraph.mem_edgeFinset Unit ⊥ e inst).mp he
        induction e using Sym2.ind with | _ _ _ => exact hmem
    have hle0 : infSteinerCost (∅ : Finset (EuclideanSpace ℝ B)) ≤ 0 :=
      (infSteinerCost_le_cost T₀).trans
        (by rw [hbot_empty _, Finset.sum_empty] at hT₀_le; exact hT₀_le)
    have h0le : 0 ≤ infSteinerCost (∅ : Finset (EuclideanSpace ℝ A)) :=
      Real.sInf_nonneg (by rintro _ ⟨T, rfl⟩; exact T.cost_nonneg)
    exact hle0.trans h0le

/-- Relabeling invariance of `graphEdgeTerminals` and `infSteinerCost` under a vertex equivalence
`e : V ≃ W`. -/
private lemma comap_graphEdgeTerminals_props {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (G : _root_.SimpleGraph V) :
    let G' : _root_.SimpleGraph W := G.comap e.symm
    ((∀ v : V, ∃ w : V, G.Adj v w) → ∀ a : W, ∃ b : W, G'.Adj a b) ∧
    Nat.card G'.edgeSet = Nat.card G.edgeSet ∧
    ((∃ a b : W, Disjoint (closedNeighborhood G' a) (closedNeighborhood G' b)) ↔
      (∃ u v : V, Disjoint (closedNeighborhood G u) (closedNeighborhood G v))) ∧
    infSteinerCost (graphEdgeTerminals G') = infSteinerCost (graphEdgeTerminals G) := by
  classical
  let G' : _root_.SimpleGraph W := G.comap e.symm
  have hno_iso : (∀ v : V, ∃ w : V, G.Adj v w) → ∀ a : W, ∃ b : W, G'.Adj a b := by
    intro h a
    obtain ⟨w, hw⟩ := h (e.symm a)
    exact ⟨e w, by simpa [G'] using hw⟩
  have hcard : Nat.card G'.edgeSet = Nat.card G.edgeSet := by
    rw [natCard_edgeSet_eq G', natCard_edgeSet_eq G]
    symm
    refine Finset.card_bij (fun ed _ ↦ Sym2.map e ed)
      (fun ed hed ↦ by
        rw [_root_.SimpleGraph.mem_edgeFinset] at hed ⊢
        induction ed using Sym2.ind with | _ u v => simpa [G'] using hed)
      (fun ed₁ _ ed₂ _ h ↦ Sym2.map.injective e.injective h)
      (fun ed' hed' ↦ ⟨Sym2.map e.symm ed', by
        rw [_root_.SimpleGraph.mem_edgeFinset] at hed' ⊢
        induction ed' using Sym2.ind with | _ a b => exact hed', by
        simp [Sym2.map_map]⟩)
  have hN : ∀ a : W, closedNeighborhood G' a = (closedNeighborhood G (e.symm a)).image e := by
    intro a
    ext b
    simp only [closedNeighborhood, Finset.mem_insert, _root_.SimpleGraph.mem_neighborFinset,
      Finset.mem_image, G', _root_.SimpleGraph.comap_adj]
    constructor
    · rintro (rfl | hadj)
      · exact ⟨e.symm b, Or.inl rfl, e.apply_symm_apply b⟩
      · exact ⟨e.symm b, Or.inr hadj, e.apply_symm_apply b⟩
    · rintro ⟨u, rfl | hadj, rfl⟩
      · exact Or.inl (e.apply_symm_apply a)
      · exact Or.inr (by simpa using hadj)
  have hdisj_iff : (∃ a b : W, Disjoint (closedNeighborhood G' a) (closedNeighborhood G' b)) ↔
      (∃ u v : V, Disjoint (closedNeighborhood G u) (closedNeighborhood G v)) := by
    constructor
    · rintro ⟨a, b, hab⟩
      rw [hN a, hN b, Finset.disjoint_image e.injective] at hab
      exact ⟨e.symm a, e.symm b, hab⟩
    · rintro ⟨u, v, huv⟩
      refine ⟨e u, e v, ?_⟩
      rw [hN (e u), hN (e v), e.symm_apply_apply, e.symm_apply_apply,
        Finset.disjoint_image e.injective]
      exact huv
  -- Coordinate permutation linear isometry U : ℝ^V ≃ₗᵢ[ℝ] ℝ^W
  let U : EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ W :=
    { toFun := fun x ↦ (WithLp.equiv 2 (W → ℝ)).symm fun w ↦ x (e.symm w)
      invFun := fun y ↦ (WithLp.equiv 2 (V → ℝ)).symm fun v ↦ y (e v)
      left_inv := fun x ↦ by ext v; change x (e.symm (e v)) = x v; simp
      right_inv := fun y ↦ by ext w; change y (e (e.symm w)) = y w; simp
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Fintype.sum_equiv e.symm (fun w ↦ ‖x (e.symm w)‖ ^ 2) (fun v ↦ ‖x v‖ ^ 2)
          fun _ ↦ rfl }
  have hU_edge : ∀ u v : V, U (edgeCharVec u v) = edgeCharVec (e u) (e v) := by
    intro u v; ext w
    change edgeCharVec u v (e.symm w) = edgeCharVec (e u) (e v) w
    simp only [edgeCharVec_eq_add_single, PiLp.add_apply, PiLp.single_apply,
      Equiv.symm_apply_eq]
  have hU_P : graphEdgeTerminals G' = (graphEdgeTerminals G).image U := by
    ext q
    simp only [graphEdgeTerminals_eq_image, Finset.mem_image, _root_.SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨ed', hed', rfl⟩
      induction ed' using Sym2.ind with
      | _ a b =>
        refine ⟨_, ⟨s(e.symm a, e.symm b), hed', rfl⟩, ?_⟩
        simp [hU_edge]
    · rintro ⟨_, ⟨ed, hed, rfl⟩, rfl⟩
      induction ed using Sym2.ind with
      | _ u v =>
        refine ⟨s(e u, e v), ?_, ?_⟩
        · change G.Adj (e.symm (e u)) (e.symm (e v)); simpa using hed
        · simp [hU_edge]
  have hP_rev : graphEdgeTerminals G = (graphEdgeTerminals G').image U.symm := by
    rw [hU_P, Finset.image_image]
    ext p; simp
  exact ⟨hno_iso, hcard, hdisj_iff,
    le_antisymm
      (infSteinerCost_le_of_image_linearIsometryEquiv
        (graphEdgeTerminals G) (graphEdgeTerminals G') U
        (fun q ↦ by rw [hU_P, Finset.mem_image]))
      (infSteinerCost_le_of_image_linearIsometryEquiv
        (graphEdgeTerminals G') (graphEdgeTerminals G) U.symm
        (fun p ↦ by rw [hP_rev, Finset.mem_image]))⟩

/-- **Lemma 6.2 (Repaired Under No Isolated Vertices; `arxiv.tex:761-763`)**:
let `G` be a finite simple graph without isolated vertices containing two vertices with disjoint
closed neighborhoods. Then there exists a finite simple graph `G'` on `Fin n'` without isolated
vertices having the same number of edges (`Nat.card G'.edgeSet = Nat.card G.edgeSet`), all closed
neighborhoods of vertices pairwise overlapping, and strictly smaller optimal Steiner tree cost
`infSteinerCost (graphEdgeTerminals G') < infSteinerCost (graphEdgeTerminals G)`. -/
theorem lem_6_2_disjoint_closed_neighborhoods {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V)
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hdisj : ∃ i j : V, Disjoint (closedNeighborhood G i) (closedNeighborhood G j)) :
    ∃ (n' : ℕ) (G' : _root_.SimpleGraph (Fin n')),
      (∀ v : Fin n', ∃ w : Fin n', G'.Adj v w) ∧
      Nat.card G'.edgeSet = Nat.card G.edgeSet ∧
      (∀ a b : Fin n', ¬ Disjoint (closedNeighborhood G' a) (closedNeighborhood G' b)) ∧
      infSteinerCost (graphEdgeTerminals G') < infSteinerCost (graphEdgeTerminals G) := by
  classical
  have hfin : ∀ (n : ℕ) (H : _root_.SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      (∃ i j : Fin n, Disjoint (closedNeighborhood H i) (closedNeighborhood H j)) →
      ∃ (n' : ℕ) (G' : _root_.SimpleGraph (Fin n')),
        (∀ v : Fin n', ∃ w : Fin n', G'.Adj v w) ∧
        Nat.card G'.edgeSet = Nat.card H.edgeSet ∧
        (∀ a b : Fin n', ¬ Disjoint (closedNeighborhood G' a) (closedNeighborhood G' b)) ∧
        infSteinerCost (graphEdgeTerminals G') < infSteinerCost (graphEdgeTerminals H) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hH_no_iso ⟨i, j, hij⟩
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
      obtain ⟨_, H₁, hH₁_no_iso, hH₁_card, hH₁_lt⟩ :=
        lem_6_2_step_contract_disjoint_closed_neighborhoods hH_no_iso hij
      have hcard_V₁ : Fintype.card {v : Fin n // v ≠ j} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      let e₁ : {v : Fin n // v ≠ j} ≃ Fin (n - 1) :=
        (Fintype.equivFin _).trans (finCongr hcard_V₁)
      let H₂ : _root_.SimpleGraph (Fin (n - 1)) := H₁.comap e₁.symm
      obtain ⟨hH₂_imp, hH₂_card, _, hH₂_cost⟩ := comap_graphEdgeTerminals_props e₁ H₁
      have hH₂_no_iso := hH₂_imp hH₁_no_iso
      by_cases hmore : ∃ a b : Fin (n - 1),
          Disjoint (closedNeighborhood H₂ a) (closedNeighborhood H₂ b)
      · obtain ⟨n', G', hG'_iso, hG'_card, hG'_nd, hG'_lt⟩ :=
          ih (n - 1) (Nat.sub_lt hn_pos Nat.one_pos) H₂ hH₂_no_iso hmore
        exact ⟨n', G', hG'_iso, hG'_card.trans (hH₂_card.trans hH₁_card), hG'_nd,
          hG'_lt.trans (hH₂_cost.trans_lt hH₁_lt)⟩
      · push Not at hmore
        exact ⟨n - 1, H₂, hH₂_no_iso, hH₂_card.trans hH₁_card, hmore,
          hH₂_cost.trans_lt hH₁_lt⟩
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  obtain ⟨he₀_iso, he₀_card, he₀_disj, he₀_cost⟩ := comap_graphEdgeTerminals_props e₀ G
  obtain ⟨n', G', hG'_iso, hG'_card, hG'_nd, hG'_lt⟩ :=
    hfin (Fintype.card V) (G.comap e₀.symm) (he₀_iso hno_iso) (he₀_disj.mpr hdisj)
  exact ⟨n', G', hG'_iso, hG'_card.trans he₀_card, hG'_nd, hG'_lt.trans_le he₀_cost.le⟩

/-- **Lemma 6.1 (Repaired Under No Isolated Vertices; `arxiv.tex:756-758`)**:
for any finite simple graph `G` without isolated vertices having `1 ≤ G.edgeFinset.card`, if `G`
minimizes `infSteinerCost (graphEdgeTerminals G)` among all finite simple graphs without isolated
vertices with the same number of edges, then `G` is connected, every pair of vertices lies at
graph distance `≤ 2`, and `G.diam ≤ 2`. -/
theorem lem_6_1_min_steiner_graph_diam_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V)
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hm : 1 ≤ Nat.card G.edgeSet)
    (hmin : ∀ (n' : ℕ) (G' : _root_.SimpleGraph (Fin n')),
      (∀ v : Fin n', ∃ w : Fin n', G'.Adj v w) →
      Nat.card G'.edgeSet = Nat.card G.edgeSet →
      infSteinerCost (graphEdgeTerminals G) ≤ infSteinerCost (graphEdgeTerminals G')) :
    G.Connected ∧ G.diam ≤ 2 ∧ ∀ u v : V, G.dist u v ≤ 2 := by
  classical
  have hnot_disj : ∀ u v : V, ¬ Disjoint (closedNeighborhood G u) (closedNeighborhood G v) := by
    intro u v hdisj
    obtain ⟨n', G', hG'_iso, hG'_card, _, hG'_lt⟩ :=
      lem_6_2_disjoint_closed_neighborhoods G hno_iso ⟨u, v, hdisj⟩
    exact not_lt_of_ge (hmin n' G' hG'_iso hG'_card) hG'_lt
  have hwalk2 : ∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2 := by
    intro u v
    obtain ⟨z, hzu, hzv⟩ := Finset.not_disjoint_iff.mp (hnot_disj u v)
    simp only [closedNeighborhood, Finset.mem_insert, _root_.SimpleGraph.mem_neighborFinset]
      at hzu hzv
    rcases hzu with rfl | huz <;> rcases hzv with rfl | hvz
    · exact ⟨_root_.SimpleGraph.Walk.nil, by simp⟩
    · exact ⟨hvz.symm.toWalk, by simp⟩
    · exact ⟨huz.toWalk, by simp⟩
    · exact ⟨_root_.SimpleGraph.Walk.cons huz (_root_.SimpleGraph.Walk.cons hvz.symm .nil),
        by simp⟩
  have hne_V : Nonempty V := by
    have hm' : 1 ≤ G.edgeFinset.card := by rwa [← natCard_edgeSet_eq G]
    obtain ⟨ed, hed⟩ := Finset.card_pos.mp hm'
    induction ed using Sym2.ind with | _ a _ => exact ⟨a⟩
  have hconn : G.Connected :=
    { preconnected := fun u v ↦ ⟨(hwalk2 u v).choose⟩, nonempty := hne_V }
  have hdist_le : ∀ u v : V, G.dist u v ≤ 2 := by
    intro u v
    obtain ⟨p, hp⟩ := hwalk2 u v
    exact (_root_.SimpleGraph.dist_le p).trans hp
  obtain ⟨u₀, v₀, hd_eq⟩ := G.exists_dist_eq_diam
  exact ⟨hconn, hd_eq ▸ hdist_le u₀ v₀, hdist_le⟩

/-- Non-vacuity witness for Section 6: `starGraph 2` (`K_{1, 2}` on `Fin 3`) has `2` edges, no
isolated vertices, minimizes `infSteinerCost (graphEdgeTerminals ·)` over all `2`-edge finite simple
graphs without isolated vertices, is connected, and has diameter `≤ 2`. -/
theorem nonvacuity_section_6_star_two :
    (∀ v : Fin 3, ∃ w : Fin 3, (starGraph 2).Adj v w) ∧
    Nat.card (starGraph 2).edgeSet = 2 ∧
    (starGraph 2).Connected ∧
    (starGraph 2).diam ≤ 2 := by
  have hno_iso : ∀ v : Fin 3, ∃ w : Fin 3, (starGraph 2).Adj v w := by
    intro v
    fin_cases v
    · exact ⟨1, starGraph_adj_iff.mpr (Or.inl ⟨rfl, by decide⟩)⟩
    · exact ⟨0, starGraph_adj_iff.mpr (Or.inr ⟨rfl, by decide⟩)⟩
    · exact ⟨0, starGraph_adj_iff.mpr (Or.inr ⟨rfl, by decide⟩)⟩
  have hcard : Nat.card (starGraph 2).edgeSet = 2 := by
    rw [← card_graphEdgeTerminals_eq_natCard, card_graphEdgeTerminals]
    exact card_edgeFinset_starGraph 2
  -- Show infSteinerCost (graphEdgeTerminals (starGraph 2)) ≤ √2 ≤ infSteinerCost
  -- (graphEdgeTerminals G')
  have hmin : ∀ (n' : ℕ) (G' : _root_.SimpleGraph (Fin n')),
      (∀ v : Fin n', ∃ w : Fin n', G'.Adj v w) →
      Nat.card G'.edgeSet = Nat.card (starGraph 2).edgeSet →
      infSteinerCost (graphEdgeTerminals (starGraph 2)) ≤
        infSteinerCost (graphEdgeTerminals G') := by
    classical
    obtain ⟨G₀, hG₀_2, _, _, hG₀_min⟩ := lem_6_1_and_6_2_counterexample_isolated_vertices
    intro n' G' _ hG'
    rw [hcard] at hG'
    have hle1 : infSteinerCost (graphEdgeTerminals (starGraph 2)) ≤ Real.sqrt 2 := by
      have hE : ∀ (inst : Fintype (starGraph 2).edgeSet),
          @_root_.SimpleGraph.edgeFinset _ (starGraph 2) inst = {s(0, 1), s(0, 2)} := fun inst ↦ by
        ext ed; rw [@_root_.SimpleGraph.mem_edgeFinset _ (starGraph 2) ed inst]
        induction ed using Sym2.ind with | _ a b =>
          fin_cases a <;> fin_cases b <;> simp [starGraph_adj_iff]
      have hP : graphEdgeTerminals (starGraph 2) = {edgeCharVec 0 1, edgeCharVec 0 2} := by
        simp [graphEdgeTerminals_eq_image, hE _]
      let f2 : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![edgeCharVec 0 1, edgeCharVec 0 2]
      let H2 : _root_.SimpleGraph (Fin 2) := ⊤
      obtain ⟨T₀, _, hT₀_le⟩ :=
        exists_steinerTree_le_edge_sum (P := graphEdgeTerminals (starGraph 2))
          H2 _root_.SimpleGraph.connected_top f2 fun q hq ↦ by
          rw [hP] at hq
          rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact ⟨0, rfl⟩
          · rw [Finset.mem_singleton.mp hq2]; exact ⟨1, rfl⟩
      have hdist : dist (edgeCharVec (0 : Fin 3) 1) (edgeCharVec 0 2) = Real.sqrt 2 := by
        rw [EuclideanSpace.dist_eq]
        congr 1
        rw [Fin.sum_univ_three]
        simp only [edgeCharVec_apply_of_ne (by decide : (0 : Fin 3) ≠ 1),
          edgeCharVec_apply_of_ne (by decide : (0 : Fin 3) ≠ 2), Real.dist_eq]
        norm_num
      have hsum : ∀ (inst : Fintype H2.edgeSet),
          ∑ ed ∈ @_root_.SimpleGraph.edgeFinset _ H2 inst, edgeLength f2 ed = Real.sqrt 2 :=
        fun inst ↦ by
          have hH2_E : @_root_.SimpleGraph.edgeFinset _ H2 inst = {s(0, 1)} := by
            ext ed; rw [@_root_.SimpleGraph.mem_edgeFinset _ H2 ed inst]
            induction ed using Sym2.ind with | _ a b =>
              fin_cases a <;> fin_cases b <;> simp [H2]
          rw [hH2_E, Finset.sum_singleton, edgeLength_mk]; exact hdist
      exact (infSteinerCost_le_cost T₀).trans (hT₀_le.trans (hsum _).le)
    -- Direct lower bound √2 ≤ infSteinerCost (graphEdgeTerminals G₀)
    have hG₀_eq : infSteinerCost (graphEdgeTerminals (starGraph 2)) ≤
        infSteinerCost (graphEdgeTerminals G₀) := by
      have hP₀_2 : (graphEdgeTerminals G₀).card = 2 := by
        rwa [card_graphEdgeTerminals_eq_natCard]
      obtain ⟨x, y, hxy, hP₀_eq⟩ := Finset.card_eq_two.mp hP₀_2
      have hx : x ∈ graphEdgeTerminals G₀ := hP₀_eq ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ graphEdgeTerminals G₀ :=
        hP₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      obtain ⟨T_opt, hopt₀⟩ := exists_isOptimal_steinerTree ⟨x, hx⟩
      rw [infSteinerCost_eq_cost_of_isOptimal hopt₀]
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hy
      have hadj₁ := G₀.mem_edgeFinset.mp he₁
      have hadj₂ := G₀.mem_edgeFinset.mp he₂
      have hd_ge : Real.sqrt 2 ≤ dist (sym2EdgeCharVec e₁) (sym2EdgeCharVec e₂) := by
        induction e₁ using Sym2.ind with | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with | _ u₂ v₂ =>
            have hne1 : u₁ ≠ v₁ := G₀.ne_of_adj hadj₁
            have hne2 : u₂ ≠ v₂ := G₀.ne_of_adj hadj₂
            have hne12 : s(u₁, v₁) ≠ s(u₂, v₂) := fun h ↦ hxy (congrArg sym2EdgeCharVec h)
            have hns1 : ¬ ({u₁, v₁} : Finset (Fin 4)) ⊆ {u₂, v₂} := fun hs ↦ by
              have heq := Finset.eq_of_subset_of_card_le hs
                (by rw [Finset.card_pair hne1, Finset.card_pair hne2])
              have hu : u₁ ∈ ({u₂, v₂} : Finset (Fin 4)) := by
                rw [← heq]; exact Finset.mem_insert_self u₁ {v₁}
              have hv : v₁ ∈ ({u₂, v₂} : Finset (Fin 4)) := by
                rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact hne1 rfl
              · exact hne12 rfl
              · exact hne12 Sym2.eq_swap
              · exact hne1 rfl
            have hns2 : ¬ ({u₂, v₂} : Finset (Fin 4)) ⊆ {u₁, v₁} := fun hs ↦
              hns1 (Finset.eq_of_subset_of_card_le hs
                (by rw [Finset.card_pair hne2, Finset.card_pair hne1]) ▸ Finset.Subset.refl _)
            obtain ⟨w₁, hw₁_in, hw₁_not⟩ := Finset.not_subset.mp hns1
            obtain ⟨w₂, hw₂_in, hw₂_not⟩ := Finset.not_subset.mp hns2
            have hw12 : w₁ ≠ w₂ := fun h ↦ hw₂_not (h ▸ hw₁_in)
            simp only [sym2EdgeCharVec_mk, EuclideanSpace.dist_eq]
            refine Real.sqrt_le_sqrt ?_
            have hp2 : ∑ w ∈ ({w₁, w₂} : Finset (Fin 4)),
                dist (edgeCharVec u₁ v₁ w) (edgeCharVec u₂ v₂ w) ^ 2 = 2 := by
              rw [Finset.sum_pair hw12, edgeCharVec_apply_of_ne hne1 w₁,
                edgeCharVec_apply_of_ne hne2 w₁, edgeCharVec_apply_of_ne hne1 w₂,
                edgeCharVec_apply_of_ne hne2 w₂]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_in hw₁_not hw₂_in hw₂_not
              simp only [hw₁_in, hw₁_not, hw₂_not, hw₂_in, ↓reduceIte]
              norm_num
            rw [← hp2]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ sq_nonneg _
      obtain ⟨p, hp_path, _⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp T_opt.isTree).2
        ⟨sym2EdgeCharVec e₁, T_opt.subset_vertices hx⟩
        ⟨sym2EdgeCharVec e₂, T_opt.subset_vertices hy⟩
      have htri : ∀ (a b : ↥T_opt.vertices) (w : T_opt.graph.Walk a b), w.IsPath →
          dist a.1 b.1 ≤
            ∑ ed ∈ w.edges.toFinset, edgeLength (Subtype.val : ↥T_opt.vertices → _) ed := by
        intro a b w; induction w with
        | nil => intro _; simp
        | @cons a b c hab rest ih =>
          intro hw
          have ha_not : a ∉ rest.support :=
            ((_root_.SimpleGraph.Walk.cons_isPath_iff hab rest).mp hw).2
          have he_not : s(a, b) ∉ rest.edges.toFinset := fun hm ↦
            ha_not (rest.fst_mem_support_of_mem_edges (List.mem_toFinset.mp hm))
          simp only [_root_.SimpleGraph.Walk.edges_cons, List.toFinset_cons]
          rw [Finset.sum_insert he_not, edgeLength_mk]
          linarith [dist_triangle a.1 b.1 c.1, ih hw.of_cons]
      have hsub : p.edges.toFinset ⊆ T_opt.graph.edgeFinset := fun ed hed ↦
        T_opt.graph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hed))
      exact hle1.trans (hd_ge.trans ((htri _ _ p hp_path).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun ed _ _ ↦ edgeLength_nonneg _ ed).trans_eq T_opt.cost_eq_sum.symm)))
    exact hG₀_eq.trans (hG₀_min n' G' hG')
  obtain ⟨hconn, hdiam, _⟩ :=
    lem_6_1_min_steiner_graph_diam_le_two (starGraph 2) hno_iso (by rw [hcard]; decide) hmin
  exact ⟨hno_iso, hcard, hconn, hdiam⟩

end Papers.arxiv_2312_01252
