module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.Centrality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Universe-Polymorphic Centrality Lifts and Pointed Continuity

Canonical universe-polymorphic lifts of strictly local centrality measures to
`Graph.RootedMultigraphClass`, threshold vertex removal `G(R, r)`, ball-transfer lemmas, and
continuity of pointed and zero-extended threshold removal maps from Remco van der Hofstad and
Manish Pandey, *Connectivity of random graphs after centrality-based vertex removal*
(`arXiv:2303.16596v1`), proved under standard Lean axioms.

## Main declarations

- `liftRootedGraph`, `StrictlyLocalCentrality.evalClassUniv`: universe-polymorphic canonical lift
  and continuity of strictly local centrality functionals on `Graph.RootedMultigraphClass`.
- `killedGraph`, `isRootedMultigraphIso_killedGraph_ballSubgraph`: threshold vertex removal
  `G(R, r)` and finite-radius neighborhood transfer.
- `killedClassSurv`, `killedClassOpt`, `pullbackKilledOptBCF`, `pullbackKilledZeroBCF`,
  `empiricalRootedAvg_pullbackKilledZeroBCF`: continuous pointed removal maps and empirical-average
  pullback identities.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Definition A.4 of $G(R, r)$
  (lines 149--152) and Appendix B (lines 535--620).
-/

public section

namespace Papers.arxiv_2303_16596

universe u v

open BoundedContinuousFunction Filter Graph
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Universe-Polymorphic Canonical Lift of Strictly Local Centrality -/

/-- Lift a countable rooted multigraph `Graph ℕ (Sym2 ℕ × ℕ)` into universes `u, v`. -/
def liftRootedGraph (G : Graph ℕ (Sym2 ℕ × ℕ)) :
    Graph (ULift.{u} ℕ) (ULift.{v} (Sym2 ℕ × ℕ)) where
  vertexSet := {x | x.down ∈ V(G)}
  IsLink e x y := G.IsLink e.down x.down y.down
  edgeSet := {e | e.down ∈ E(G)}
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (h₁.eq_and_eq_or_eq_and_eq h₂).imp (fun h ↦ ULift.ext h.1) (fun h ↦ ULift.ext h.1)
  edge_mem_iff_exists_isLink _ :=
    ⟨fun he ↦ let ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
      ⟨ULift.up x, ULift.up y, hxy⟩, fun ⟨_, _, hxy⟩ ↦ hxy.edge_mem⟩
  left_mem_of_isLink _ _ _ h := h.left_mem

@[simp] theorem mem_vertexSet_liftRootedGraph (G : Graph ℕ (Sym2 ℕ × ℕ)) (x : ULift.{u} ℕ) :
    x ∈ V(liftRootedGraph.{u, v} G) ↔ x.down ∈ V(G) := by
  unfold liftRootedGraph; rfl

@[simp] theorem isLink_liftRootedGraph (G : Graph ℕ (Sym2 ℕ × ℕ)) (e : ULift.{v} (Sym2 ℕ × ℕ))
    (x y : ULift.{u} ℕ) :
    (liftRootedGraph.{u, v} G).IsLink e x y ↔ G.IsLink e.down x.down y.down := by
  unfold liftRootedGraph; rfl

theorem liftRootedGraph_isLocallyFinite {G : Graph ℕ (Sym2 ℕ × ℕ)} (hG : G.IsLocallyFinite) :
    (liftRootedGraph.{u, v} G).IsLocallyFinite :=
  (isLocallyFinite_iff _).mpr fun x _ ↦
    ((hG.finite_incidenceSet x.down).preimage ULift.down_injective.injOn).subset
      fun e ⟨y, hy⟩ ↦ ⟨y.down, (isLink_liftRootedGraph G e x y).mp hy⟩

private theorem liftRootedGraph_edgeMultiplicity (G : Graph ℕ (Sym2 ℕ × ℕ))
    (x y : ULift.{u} ℕ) :
    (liftRootedGraph.{u, v} G).edgeMultiplicity x y = G.edgeMultiplicity x.down y.down := by
  rw [edgeMultiplicity_def, edgeMultiplicity_def]
  refine Set.ncard_congr (fun e _ ↦ e.down) (fun e he ↦ (mem_linkEdgeSet_iff _ _ _ _).mpr
    ((isLink_liftRootedGraph.{u, v} G e x y).mp ((mem_linkEdgeSet_iff _ _ _ _).mp he)))
    (fun _ _ _ _ h ↦ ULift.ext h) fun e he ↦ ⟨ULift.up.{v} e, (mem_linkEdgeSet_iff _ _ _ _).mpr
      ((isLink_liftRootedGraph.{u, v} G (ULift.up.{v} e) x y).mpr
        ((mem_linkEdgeSet_iff _ _ _ _).mp he)), rfl⟩

theorem isRootedMultigraphIso_liftRootedGraph {G : Graph ℕ (Sym2 ℕ × ℕ)} {o : ℕ}
    (ho : o ∈ V(G)) :
    IsRootedMultigraphIso (liftRootedGraph.{u, v} G) (ULift.up.{u} o) G o :=
  (isRootedMultigraphIso_def _ _ _ _).mpr
    ⟨(mem_vertexSet_liftRootedGraph.{u, v} G (ULift.up.{u} o)).mpr ho, ho,
      ⟨fun w ↦ ⟨w.1.down, w.2⟩, fun w ↦ ⟨ULift.up.{u} w.1, w.2⟩,
        fun _ ↦ Subtype.ext (ULift.ext rfl), fun _ ↦ Subtype.ext rfl⟩,
      Subtype.ext rfl, fun x y ↦ liftRootedGraph_edgeMultiplicity.{u, v} G x.1 y.1⟩

theorem IsRootedMultigraphIso.liftRootedGraph {G₁ G₂ : Graph ℕ (Sym2 ℕ × ℕ)} {o₁ o₂ : ℕ}
    (hiso : IsRootedMultigraphIso G₁ o₁ G₂ o₂) :
    IsRootedMultigraphIso (liftRootedGraph.{u, v} G₁) (ULift.up.{u} o₁)
      (liftRootedGraph.{u, v} G₂) (ULift.up.{u} o₂) := by
  obtain ⟨ho₁, ho₂, _, _, _⟩ := (isRootedMultigraphIso_def _ _ _ _).mp hiso
  exact (isRootedMultigraphIso_liftRootedGraph.{u, v} ho₁).trans
    (hiso.trans (isRootedMultigraphIso_liftRootedGraph.{u, v} ho₂).symm)

theorem rootedComponentClass_liftRootedGraph {G : Graph ℕ (Sym2 ℕ × ℕ)} (hG : G.IsLocallyFinite)
    {o : ℕ} (ho : o ∈ V(G)) :
    rootedComponentClass (liftRootedGraph.{u, v} G) (liftRootedGraph_isLocallyFinite.{u, v} hG)
      (ULift.up.{u} o) ((mem_vertexSet_liftRootedGraph.{u, v} G (ULift.up.{u} o)).mpr ho) =
      rootedComponentClass G hG o ho := by
  rw [RootedMultigraphClass.eq_iff_forall_ball_eq]; intro r
  rw [RootedMultigraphClass.ball_rootedComponentClass,
    RootedMultigraphClass.ball_rootedComponentClass, rootedComponentClass_eq_iff_of_connected
      ((liftRootedGraph.{u, v} G).ballSubgraph_connected
        ((mem_vertexSet_liftRootedGraph.{u, v} G (ULift.up.{u} o)).mpr ho) r)
      (G.ballSubgraph_connected ho r)]
  exact (isRootedMultigraphIso_liftRootedGraph.{u, v} ho).ballSubgraph
    (liftRootedGraph_isLocallyFinite.{u, v} hG) hG r

theorem exists_lift_rep (x : RootedMultigraphClass) :
    ∃ M : RootedMultigraph, x = rootedComponentClass (liftRootedGraph.{u, v} M.graph)
      (liftRootedGraph_isLocallyFinite.{u, v} M.locallyFinite) (ULift.up.{u} M.root)
      ((mem_vertexSet_liftRootedGraph.{u, v} M.graph (ULift.up.{u} M.root)).mpr M.root_mem) :=
  let ⟨M, hM⟩ := RootedMultigraphClass.exists_rep x
  ⟨M, hM.trans (rootedComponentClass_liftRootedGraph.{u, v} M.locallyFinite M.root_mem).symm⟩

/-- Universe-polymorphic canonical lift of `StrictlyLocalCentrality.{u, v} N` to
`Graph.RootedMultigraphClass`. -/
noncomputable def StrictlyLocalCentrality.evalClassUniv {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) (x : RootedMultigraphClass) : ℝ :=
  let M := Classical.choose (exists_lift_rep.{u, v} x)
  R.eval (liftRootedGraph.{u, v} M.graph) (ULift.up.{u} M.root)

@[simp] theorem StrictlyLocalCentrality.evalClassUniv_rootedComponentClass {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) {α : Type u} {β : Type v} (G : Graph α β)
    (hloc : G.IsLocallyFinite) (o : α) (ho : o ∈ V(G)) :
    R.evalClassUniv (rootedComponentClass G hloc o ho) = R.eval G o := by
  dsimp [StrictlyLocalCentrality.evalClassUniv]
  let M := Classical.choose (exists_lift_rep.{u, v} (rootedComponentClass G hloc o ho))
  have hb := congrArg (RootedMultigraphClass.ball N)
    (Classical.choose_spec (exists_lift_rep.{u, v} (rootedComponentClass G hloc o ho)))
  rw [RootedMultigraphClass.ball_rootedComponentClass,
    RootedMultigraphClass.ball_rootedComponentClass,
    rootedComponentClass_eq_iff_of_connected (G.ballSubgraph_connected ho N)
      ((liftRootedGraph.{u, v} M.graph).ballSubgraph_connected
        ((mem_vertexSet_liftRootedGraph.{u, v} M.graph
          (ULift.up.{u} M.root)).mpr M.root_mem) N)] at hb
  exact (R.eval_eq_of_ball_iso hloc
    (liftRootedGraph_isLocallyFinite.{u, v} M.locallyFinite) hb).symm

theorem StrictlyLocalCentrality.evalClassUniv_nonneg {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) (x : RootedMultigraphClass) :
    0 ≤ R.evalClassUniv x := by
  obtain ⟨M, rfl⟩ := exists_lift_rep.{u, v} x
  rw [R.evalClassUniv_rootedComponentClass]
  exact R.eval_nonneg _ _ (liftRootedGraph_isLocallyFinite.{u, v} M.locallyFinite)
    ((mem_vertexSet_liftRootedGraph.{u, v} M.graph (ULift.up.{u} M.root)).mpr M.root_mem)

theorem StrictlyLocalCentrality.evalClassUniv_eq_evalClass {N : ℕ}
    (R : StrictlyLocalCentrality.{0, 0} N) (x : RootedMultigraphClass) :
    R.evalClassUniv x = R.evalClass x := by
  obtain ⟨M, rfl⟩ := RootedMultigraphClass.exists_rep x
  rw [R.evalClassUniv_rootedComponentClass, R.evalClass_rootedComponentClass]

theorem StrictlyLocalCentrality.evalClassUniv_eq_of_ball_eq {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) {x y : RootedMultigraphClass}
    (hxy : RootedMultigraphClass.ball N x = RootedMultigraphClass.ball N y) :
    R.evalClassUniv x = R.evalClassUniv y := by
  obtain ⟨Mx, rfl⟩ := exists_lift_rep.{u, v} x
  obtain ⟨My, rfl⟩ := exists_lift_rep.{u, v} y
  rw [RootedMultigraphClass.ball_rootedComponentClass,
    RootedMultigraphClass.ball_rootedComponentClass, rootedComponentClass_eq_iff_of_connected
      ((liftRootedGraph.{u, v} Mx.graph).ballSubgraph_connected
        ((mem_vertexSet_liftRootedGraph.{u, v} Mx.graph
          (ULift.up.{u} Mx.root)).mpr Mx.root_mem) N)
      ((liftRootedGraph.{u, v} My.graph).ballSubgraph_connected
        ((mem_vertexSet_liftRootedGraph.{u, v} My.graph
          (ULift.up.{u} My.root)).mpr My.root_mem) N)] at hxy
  rw [R.evalClassUniv_rootedComponentClass, R.evalClassUniv_rootedComponentClass]
  exact R.eval_eq_of_ball_iso (liftRootedGraph_isLocallyFinite.{u, v} Mx.locallyFinite)
    (liftRootedGraph_isLocallyFinite.{u, v} My.locallyFinite) hxy

private theorem evalClassUniv_eq_of_dist_lt {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N)
    {x y : RootedMultigraphClass} (hxy : dist y x < 1 / ((N : ℝ) + 1)) :
    R.evalClassUniv x = R.evalClassUniv y :=
  R.evalClassUniv_eq_of_ball_eq ((RootedMultigraphClass.dist_le_one_div_add_one_iff x y N).mp
    (le_of_lt (by simpa [dist_comm] using hxy)))

theorem StrictlyLocalCentrality.continuous_evalClassUniv {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) : Continuous R.evalClassUniv :=
  Metric.continuous_iff.mpr fun x _ hε ↦ ⟨1 / ((N : ℝ) + 1), by positivity, fun _ hy ↦ by
    simpa [Real.dist_eq, evalClassUniv_eq_of_dist_lt R hy]⟩

theorem StrictlyLocalCentrality.isClopen_evalClassUniv_le {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) :
    IsClopen {x : RootedMultigraphClass | R.evalClassUniv x ≤ r} :=
  ⟨isClosed_le R.continuous_evalClassUniv continuous_const, Metric.isOpen_iff.mpr fun _ hx ↦
    ⟨1 / ((N : ℝ) + 1), by positivity, fun _ hy ↦
      show R.evalClassUniv _ ≤ r from (evalClassUniv_eq_of_dist_lt R hy) ▸ hx⟩⟩

/-! ### 2. Threshold Vertex Removal, Ball Transfer, and Pointed Continuity -/

/-- The `r`-killed graph `G(R, r)` obtained by deleting all vertices `v` with `r < R.eval G v`. -/
def killedGraph {α : Type u} {β : Type v} {N : ℕ} (G : Graph α β)
    (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) : Graph α β :=
  G.deleteVerts {v | r < R.eval G v}

theorem killedGraph_def {α : Type u} {β : Type v} {N : ℕ} (G : Graph α β)
    (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) :
    killedGraph G R r = G.deleteVerts {v | r < R.eval G v} :=
  (fun _ ↦ by unfold killedGraph; rfl) R

theorem killedGraph_isLocallyFinite {α : Type u} {β : Type v} {N : ℕ} {G : Graph α β}
    (hG : G.IsLocallyFinite) (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) :
    (killedGraph G R r).IsLocallyFinite := hG.deleteVerts {v | r < R.eval G v}

theorem vertexSet_killedGraph {α : Type u} {β : Type v} {N : ℕ} (G : Graph α β)
    (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) :
    V(killedGraph G R r) = {v ∈ V(G) | R.eval G v ≤ r} := by
  ext v; simp [killedGraph_def G R r, not_lt]

@[simp] theorem mem_vertexSet_killedGraph {α : Type u} {β : Type v} {N : ℕ} (G : Graph α β)
    (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) (v : α) :
    v ∈ V(killedGraph G R r) ↔ v ∈ V(G) ∧ R.eval G v ≤ r := by
  rw [vertexSet_killedGraph G R r]; rfl

theorem killedGraph_isInducedSubgraph {α : Type u} {β : Type v} {N : ℕ}
    (G : Graph α β) (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) : killedGraph G R r ≤i G :=
  ⟨G.deleteVerts_le, fun _ _ _ hxy hx hy ↦ by
    rw [killedGraph_def, deleteVerts_isLink]
    rw [mem_vertexSet_killedGraph] at hx hy
    exact ⟨hxy, not_lt.mpr hx.2, not_lt.mpr hy.2⟩⟩

theorem ballSubgraph_isInducedSubgraph {α β : Type*} (G : Graph α β) (o : α) (M : ℕ) :
    G.ballSubgraph o M ≤i G :=
  ⟨G.induce_le (G.closedBallSet_subset_vertexSet o M), fun _ _ _ hxy hx hy ↦ by
    rw [ballSubgraph, induce_isLink]
    exact ⟨hxy, (vertexSet_ballSubgraph G o M).symm ▸ hx,
      (vertexSet_ballSubgraph G o M).symm ▸ hy⟩⟩

theorem isInducedSubgraph_edgeMultiplicity_eq {α β : Type*} {H G : Graph α β}
    (hHG : H ≤i G) {x y : α} (hx : x ∈ V(H)) (hy : y ∈ V(H)) :
    H.edgeMultiplicity x y = G.edgeMultiplicity x y := by
  rw [edgeMultiplicity_def, edgeMultiplicity_def]; congr 1; ext e
  simp only [mem_linkEdgeSet_iff]
  exact ⟨fun h ↦ hHG.le.isLink_mono h, fun h ↦ hHG.isLink_of_mem_mem h hx hy⟩

private theorem edist_support_le_length {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {w : V} (hw : w ∈ p.support) : G.edist u w ≤ p.length := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; subst hw; simp
  | @cons _ _ _ h q ih =>
      rcases List.mem_cons.mp (SimpleGraph.Walk.support_cons h q ▸ hw) with rfl | hw
      · simp
      · exact le_trans G.edist_triangle (by
          simpa [SimpleGraph.Walk.length_cons, Nat.cast_add, add_comm] using
            add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr h).le (ih hw))

private theorem exists_walk_transfer {α β : Type*} {H₁ H₂ G : Graph α β} (h₁ : H₁ ≤ G)
    (h₂ : H₂ ≤i G) {x y : V(H₁)} (p : H₁.toSimpleGraph.Walk x y)
    (hx : x.1 ∈ V(H₂)) (hy : y.1 ∈ V(H₂)) (hp : ∀ w ∈ p.support, w.1 ∈ V(H₂)) :
    ∃ q : H₂.toSimpleGraph.Walk ⟨x.1, hx⟩ ⟨y.1, hy⟩,
      q.length = p.length ∧ ∀ z ∈ q.support, ∃ w ∈ p.support, z.1 = w.1 := by
  induction p with
  | @nil u =>
      refine ⟨.nil, rfl, fun z hz ↦ ⟨u, by simp, ?_⟩⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact congrArg Subtype.val hz
  | @cons x z y h p' ih =>
      have hz : z.1 ∈ V(H₂) := hp z (by simp)
      obtain ⟨hne, e, he⟩ := (toSimpleGraph_adj _ _ _).mp h
      have hadj : H₂.toSimpleGraph.Adj ⟨x.1, hx⟩ ⟨z.1, hz⟩ := (toSimpleGraph_adj _ _ _).mpr
        ⟨fun hsub ↦ hne (Subtype.ext (congrArg (Subtype.val : V(H₂) → _) hsub)),
          ⟨e, h₂.isLink_of_mem_mem (h₁.isLink_mono he) hx hz⟩⟩
      obtain ⟨q', hq_len, hq_supp⟩ := ih hz hy fun w hw ↦ hp w (by simp [hw])
      refine ⟨.cons hadj q', by simp [hq_len], fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp (SimpleGraph.Walk.support_cons hadj q' ▸ hu) with rfl | hu
      · exact ⟨x, by simp, rfl⟩
      · obtain ⟨w, hw, hzw⟩ := hq_supp u hu; exact ⟨w, by simp [hw], hzw⟩

private theorem toSimpleGraph_adj_iff_edgeMultiplicity {α β : Type*} {G : Graph α β}
    (h₀ : G.IsLocallyFinite) {u v : V(G)} :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ 0 < G.edgeMultiplicity u.1 v.1 := by
  simp only [toSimpleGraph_adj, ne_eq, edgeMultiplicity_def,
    Set.ncard_pos (h₀.finite_linkEdgeSet u.1 v.1), Set.Nonempty, mem_linkEdgeSet_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨e, he⟩ ↦ ⟨e, he⟩, fun ⟨_, he⟩ ↦ he.adj⟩

private def toSimpleGraphIsoOfEdgeMultiplicity {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite)
    (φ : V(G₁) ≃ V(G₂))
    (hφ : ∀ x y : V(G₁), G₁.edgeMultiplicity x.1 y.1 = G₂.edgeMultiplicity (φ x).1 (φ y).1) :
    G₁.toSimpleGraph ≃g G₂.toSimpleGraph where
  toEquiv := φ
  map_rel_iff' {x y} := by
    rw [toSimpleGraph_adj_iff_edgeMultiplicity h₁, toSimpleGraph_adj_iff_edgeMultiplicity h₂,
      φ.injective.ne_iff, hφ x y]

private theorem edist_le_of_le {α β : Type*} {H G : Graph α β} (hHG : H ≤ G) (x y : V(H)) :
    G.toSimpleGraph.edist ⟨x.1, hHG.vertexSet_mono x.2⟩ ⟨y.1, hHG.vertexSet_mono y.2⟩ ≤
      H.toSimpleGraph.edist x y := by
  have hx : (toSimpleGraphHomOfLE hHG x : V(G)) = ⟨x.1, hHG.vertexSet_mono x.2⟩ :=
    Subtype.ext (coe_toSimpleGraphHomOfLE_apply hHG x)
  have hy : (toSimpleGraphHomOfLE hHG y : V(G)) = ⟨y.1, hHG.vertexSet_mono y.2⟩ :=
    Subtype.ext (coe_toSimpleGraphHomOfLE_apply hHG y)
  rw [← hx, ← hy]
  exact SimpleGraph.Hom.edist_le (toSimpleGraphHomOfLE hHG) x y

private theorem closedBallSet_mono_graph {α β : Type*} {H G : Graph α β} (hHG : H ≤ G)
    (o : α) (r : ℕ) : H.closedBallSet o r ⊆ G.closedBallSet o r := fun _ hx ↦
  let ⟨ho, hxH, hed⟩ := mem_closedBallSet_iff.mp hx
  mem_closedBallSet_iff.mpr ⟨hHG.vertexSet_mono ho, hHG.vertexSet_mono hxH,
    le_trans (edist_le_of_le hHG ⟨o, ho⟩ ⟨_, hxH⟩) hed⟩

private theorem edist_ballSubgraph_le {α β : Type*} (G : Graph α β) {o x y : α} {M l N : ℕ}
    (hx : x ∈ G.closedBallSet o l) (hlN : l + N ≤ M) (hyG : y ∈ V(G))
    (hed : G.toSimpleGraph.edist ⟨x, G.closedBallSet_subset_vertexSet o l hx⟩ ⟨y, hyG⟩ ≤ N) :
    ∃ (hxB : x ∈ V(G.ballSubgraph o M)) (hyB : y ∈ V(G.ballSubgraph o M)),
      (G.ballSubgraph o M).toSimpleGraph.edist ⟨x, hxB⟩ ⟨y, hyB⟩ ≤ N := by
  let B := G.ballSubgraph o M
  obtain ⟨hoG, hxG, hed_ox⟩ := mem_closedBallSet_iff.mp hx
  obtain ⟨p, hp_len⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top N) hed)
  have hsupp : ∀ w ∈ p.support, w.1 ∈ V(B) := fun w hw ↦ by
    rw [vertexSet_ballSubgraph, mem_closedBallSet_iff]
    refine ⟨hoG, w.2, le_trans (G.toSimpleGraph.edist_triangle (v := ⟨x, hxG⟩)) ?_⟩
    calc G.toSimpleGraph.edist ⟨o, hoG⟩ ⟨x, hxG⟩ + G.toSimpleGraph.edist ⟨x, hxG⟩ w
      _ ≤ (l : ℕ∞) + (p.length : ℕ∞) := add_le_add hed_ox (edist_support_le_length p hw)
      _ ≤ (l : ℕ∞) + (N : ℕ∞) := add_le_add le_rfl (hp_len ▸ hed)
      _ ≤ (M : ℕ∞) := by exact_mod_cast hlN
  have hxB : x ∈ V(B) := (vertexSet_ballSubgraph G o M).symm ▸ G.closedBallSet_mono o (by omega) hx
  have hyB : y ∈ V(B) := hsupp ⟨y, hyG⟩ p.end_mem_support
  obtain ⟨q, hq_len, _⟩ := exists_walk_transfer le_rfl (ballSubgraph_isInducedSubgraph G o M) p
    hxB hyB hsupp
  exact ⟨hxB, hyB, le_trans (SimpleGraph.edist_le q) (by rw [hq_len, hp_len]; exact hed)⟩

private theorem ballSubgraph_ballSubgraph_eq_of_mem_closedBallSet {α β : Type*}
    (G : Graph α β) {o x : α} {N l : ℕ} (hx : x ∈ G.closedBallSet o l) :
    (G.ballSubgraph o (N + l)).ballSubgraph x N = G.ballSubgraph x N := by
  let B := G.ballSubgraph o (N + l)
  have hBG := ballSubgraph_isInducedSubgraph G o (N + l)
  have hxB : x ∈ V(B) := (vertexSet_ballSubgraph G o (N + l)).symm ▸
    G.closedBallSet_mono o (Nat.le_add_left l N) hx
  have hV : V(B.ballSubgraph x N) = V(G.ballSubgraph x N) := by
    ext y; rw [vertexSet_ballSubgraph, vertexSet_ballSubgraph]
    refine ⟨fun hy ↦ let ⟨_, hyB, hed⟩ := mem_closedBallSet_iff.mp hy
      mem_closedBallSet_iff.mpr ⟨G.closedBallSet_subset_vertexSet o l hx, hBG.le.vertexSet_mono hyB,
        le_trans (edist_le_of_le hBG.le ⟨x, hxB⟩ ⟨y, hyB⟩) hed⟩,
     fun hy ↦ let ⟨_, hyG, hed⟩ := mem_closedBallSet_iff.mp hy
      let ⟨hxB', hyB, hedB⟩ := edist_ballSubgraph_le G hx (by omega) hyG hed
      mem_closedBallSet_iff.mpr ⟨hxB', hyB, hedB⟩⟩
  refine Graph.ext hV fun e u v ↦ ?_
  have h1 : B.ballSubgraph x N ≤i G := (ballSubgraph_isInducedSubgraph B x N).trans hBG
  have h2 : G.ballSubgraph x N ≤i G := ballSubgraph_isInducedSubgraph G x N
  exact ⟨fun huv ↦ h2.isLink_of_mem_mem (h1.le.isLink_mono huv) (hV ▸ huv.left_mem)
    (hV ▸ huv.right_mem), fun huv ↦ h1.isLink_of_mem_mem (h2.le.isLink_mono huv)
    (hV ▸ huv.left_mem) (hV ▸ huv.right_mem)⟩

private theorem mem_closedBallSet_of_ball_iso {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {o₁ : α₁} {o₂ : α₂}
    (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite) {M l : ℕ} (hlM : l ≤ M)
    (ho₁ : o₁ ∈ V(G₁)) (ho₂ : o₂ ∈ V(G₂))
    (φ : V(G₁.ballSubgraph o₁ M) ≃ V(G₂.ballSubgraph o₂ M))
    (hroot : φ ⟨o₁, G₁.self_mem_vertexSet_ballSubgraph ho₁ M⟩ =
      ⟨o₂, G₂.self_mem_vertexSet_ballSubgraph ho₂ M⟩)
    (hφ : ∀ u v : V(G₁.ballSubgraph o₁ M),
      (G₁.ballSubgraph o₁ M).edgeMultiplicity u.1 v.1 =
        (G₂.ballSubgraph o₂ M).edgeMultiplicity (φ u).1 (φ v).1)
    {x : α₁} (hx : x ∈ G₁.closedBallSet o₁ l) :
    (φ ⟨x, (vertexSet_ballSubgraph G₁ o₁ M).symm ▸ G₁.closedBallSet_mono o₁ hlM hx⟩).1 ∈
      G₂.closedBallSet o₂ l := by
  let ψ := toSimpleGraphIsoOfEdgeMultiplicity
    (ballSubgraph_isLocallyFinite h₁ o₁ M) (ballSubgraph_isLocallyFinite h₂ o₂ M) φ hφ
  obtain ⟨_, hxG₁, hed⟩ := mem_closedBallSet_iff.mp hx
  obtain ⟨ho₁B, hxB, hedB₁⟩ := edist_ballSubgraph_le (l := 0) (N := l) (M := M) G₁
    (G₁.self_mem_closedBallSet ho₁ 0) (by omega) hxG₁ hed
  have hedB₂ : (G₂.ballSubgraph o₂ M).toSimpleGraph.edist
      ⟨o₂, G₂.self_mem_vertexSet_ballSubgraph ho₂ M⟩ (φ ⟨x, hxB⟩) ≤ l := by
    calc (G₂.ballSubgraph o₂ M).toSimpleGraph.edist _ (φ ⟨x, hxB⟩)
      _ = (G₂.ballSubgraph o₂ M).toSimpleGraph.edist (ψ ⟨o₁, ho₁B⟩) (ψ ⟨x, hxB⟩) := by
          rw [← hroot]; rfl
      _ = (G₁.ballSubgraph o₁ M).toSimpleGraph.edist ⟨o₁, ho₁B⟩ ⟨x, hxB⟩ := ψ.edist_eq _ _
      _ ≤ l := hedB₁
  exact mem_closedBallSet_iff.mpr ⟨ho₂,
    (ballSubgraph_isInducedSubgraph G₂ o₂ M).le.vertexSet_mono (φ ⟨x, hxB⟩).2,
    le_trans (edist_le_of_le (ballSubgraph_isInducedSubgraph G₂ o₂ M).le
      ⟨o₂, G₂.self_mem_vertexSet_ballSubgraph ho₂ M⟩ (φ ⟨x, hxB⟩)) hedB₂⟩

theorem eval_eq_of_ball_iso_add {α₁ : Type u} {β₁ : Type v} {α₂ : Type u} {β₂ : Type v}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {o₁ : α₁} {o₂ : α₂}
    (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite)
    {N l : ℕ} (R : StrictlyLocalCentrality.{u, v} N)
    (ho₁ : o₁ ∈ V(G₁)) (ho₂ : o₂ ∈ V(G₂))
    (φ : V(G₁.ballSubgraph o₁ (N + l)) ≃ V(G₂.ballSubgraph o₂ (N + l)))
    (hroot : φ ⟨o₁, G₁.self_mem_vertexSet_ballSubgraph ho₁ (N + l)⟩ =
      ⟨o₂, G₂.self_mem_vertexSet_ballSubgraph ho₂ (N + l)⟩)
    (hφ : ∀ u v : V(G₁.ballSubgraph o₁ (N + l)),
      (G₁.ballSubgraph o₁ (N + l)).edgeMultiplicity u.1 v.1 =
        (G₂.ballSubgraph o₂ (N + l)).edgeMultiplicity (φ u).1 (φ v).1)
    {x : α₁} (hx : x ∈ G₁.closedBallSet o₁ l) :
    R.eval G₁ x = R.eval G₂
      (φ ⟨x, (vertexSet_ballSubgraph G₁ o₁ (N + l)).symm ▸
        G₁.closedBallSet_mono o₁ (Nat.le_add_left l N) hx⟩).1 := by
  let xB : V(G₁.ballSubgraph o₁ (N + l)) := ⟨x, (vertexSet_ballSubgraph G₁ o₁ (N + l)).symm ▸
    G₁.closedBallSet_mono o₁ (Nat.le_add_left l N) hx⟩
  have hx₂ : (φ xB).1 ∈ G₂.closedBallSet o₂ l :=
    mem_closedBallSet_of_ball_iso h₁ h₂ (Nat.le_add_left l N) ho₁ ho₂ φ hroot hφ hx
  have hisoN := ((isRootedMultigraphIso_def _ _ _ _).mpr ⟨xB.2, (φ xB).2, φ, rfl, hφ⟩).ballSubgraph
    (ballSubgraph_isLocallyFinite h₁ o₁ (N + l)) (ballSubgraph_isLocallyFinite h₂ o₂ (N + l)) N
  rw [ballSubgraph_ballSubgraph_eq_of_mem_closedBallSet G₁ hx,
    ballSubgraph_ballSubgraph_eq_of_mem_closedBallSet G₂ hx₂] at hisoN
  exact R.eval_eq_of_ball_iso h₁ h₂ hisoN

private theorem killedGraph_closedBallSet_map {α₁ : Type u} {β₁ : Type v}
    {α₂ : Type u} {β₂ : Type v} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite)
    {N l : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) {o₁ : α₁} {o₂ : α₂}
    (ho₁ : o₁ ∈ V(G₁)) (ho₂ : o₂ ∈ V(G₂)) (hRo₂ : R.eval G₂ o₂ ≤ r)
    (φ : V(G₁.ballSubgraph o₁ (N + l)) ≃ V(G₂.ballSubgraph o₂ (N + l)))
    (hroot : φ ⟨o₁, G₁.self_mem_vertexSet_ballSubgraph ho₁ (N + l)⟩ =
      ⟨o₂, G₂.self_mem_vertexSet_ballSubgraph ho₂ (N + l)⟩)
    (hφ : ∀ u v : V(G₁.ballSubgraph o₁ (N + l)),
      (G₁.ballSubgraph o₁ (N + l)).edgeMultiplicity u.1 v.1 =
        (G₂.ballSubgraph o₂ (N + l)).edgeMultiplicity (φ u).1 (φ v).1)
    {x : α₁} (hx : x ∈ (killedGraph G₁ R r).closedBallSet o₁ l) :
    (φ ⟨x, (vertexSet_ballSubgraph G₁ o₁ (N + l)).symm ▸ G₁.closedBallSet_mono o₁
      (Nat.le_add_left l N)
      (closedBallSet_mono_graph (killedGraph_isInducedSubgraph G₁ R r).le o₁ l hx)⟩).1 ∈
        (killedGraph G₂ R r).closedBallSet o₂ l := by
  let K₁ := killedGraph G₁ R r; let K₂ := killedGraph G₂ R r
  obtain ⟨ho₁K, _, hedK⟩ := mem_closedBallSet_iff.mp hx
  obtain ⟨p, hp_len⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top l) hedK)
  have hw_ball : ∀ w ∈ p.support, w.1 ∈ G₁.closedBallSet o₁ l ∧ R.eval G₁ w.1 ≤ r := fun w hw ↦
    ⟨closedBallSet_mono_graph (killedGraph_isInducedSubgraph G₁ R r).le o₁ l
      (mem_closedBallSet_iff.mpr ⟨ho₁K, w.2, le_trans (edist_support_le_length p hw)
        (hp_len ▸ hedK)⟩), ((mem_vertexSet_killedGraph G₁ R r w.1).mp w.2).2⟩
  have hB₁_mem : ∀ w ∈ p.support, w.1 ∈ V(G₁.ballSubgraph o₁ (N + l)) := fun w hw ↦
    (vertexSet_ballSubgraph G₁ o₁ (N + l)).symm ▸
      G₁.closedBallSet_mono o₁ (Nat.le_add_left l N) (hw_ball w hw).1
  obtain ⟨q₁, hq₁_len, hq₁_supp⟩ := exists_walk_transfer (killedGraph_isInducedSubgraph G₁ R r).le
    (ballSubgraph_isInducedSubgraph G₁ o₁ (N + l)) p
    (G₁.self_mem_vertexSet_ballSubgraph ho₁ (N + l)) (hB₁_mem _ p.end_mem_support) hB₁_mem
  let ψ := toSimpleGraphIsoOfEdgeMultiplicity.{u, v, u, v}
    (ballSubgraph_isLocallyFinite h₁ o₁ (N + l))
    (ballSubgraph_isLocallyFinite h₂ o₂ (N + l)) φ hφ
  let q₂ := q₁.map ψ.toHom
  have hq₂_supp : ∀ z ∈ q₂.support, z.1 ∈ V(K₂) := fun z hz ↦ by
    rcases List.mem_map.mp (SimpleGraph.Walk.support_map _ q₁ ▸ hz) with ⟨z₁, hz₁, rfl⟩
    obtain ⟨w, hw, hz₁w⟩ := hq₁_supp z₁ hz₁
    have heq := eval_eq_of_ball_iso_add h₁ h₂ R ho₁ ho₂ φ hroot hφ (hw_ball w hw).1
    refine (mem_vertexSet_killedGraph G₂ R r _).mpr
      ⟨(ballSubgraph_isInducedSubgraph G₂ o₂ (N + l)).le.vertexSet_mono (φ z₁).2, ?_⟩
    have hz₁_eq : z₁ = ⟨w.1, hB₁_mem w hw⟩ := Subtype.ext hz₁w
    change R.eval G₂ (φ z₁).1 ≤ r
    rw [hz₁_eq, ← heq]; exact (hw_ball w hw).2
  have ho₂K : o₂ ∈ V(K₂) := (mem_vertexSet_killedGraph G₂ R r o₂).mpr ⟨ho₂, hRo₂⟩
  obtain ⟨qK₂, hqK₂_len, _⟩ := exists_walk_transfer
    (ballSubgraph_isInducedSubgraph G₂ o₂ (N + l)).le
    (killedGraph_isInducedSubgraph G₂ R r) (q₂.copy (Subtype.ext (congrArg Subtype.val hroot)) rfl)
    ho₂K (hq₂_supp _ q₂.end_mem_support) (fun z hz ↦ hq₂_supp z (by simpa using hz))
  refine mem_closedBallSet_iff.mpr ⟨ho₂K, hq₂_supp _ q₂.end_mem_support,
    le_trans (SimpleGraph.edist_le qK₂) ?_⟩
  rw [hqK₂_len, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hq₁_len, hp_len]
  exact hedK

theorem isRootedMultigraphIso_killedGraph_ballSubgraph {α₁ : Type u} {β₁ : Type v}
    {α₂ : Type u} {β₂ : Type v} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite)
    {N l : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) {o₁ : α₁} {o₂ : α₂}
    (hRo₁ : R.eval G₁ o₁ ≤ r)
    (hiso : IsRootedMultigraphIso (G₁.ballSubgraph o₁ (N + l)) o₁
      (G₂.ballSubgraph o₂ (N + l)) o₂) :
    IsRootedMultigraphIso ((killedGraph G₁ R r).ballSubgraph o₁ l) o₁
      ((killedGraph G₂ R r).ballSubgraph o₂ l) o₂ := by
  obtain ⟨ho₁B, ho₂B, φ, hroot, hφ⟩ := (isRootedMultigraphIso_def _ _ _ _).mp hiso
  have ho₁ := G₁.closedBallSet_subset_vertexSet o₁ (N + l) ho₁B
  have ho₂ := G₂.closedBallSet_subset_vertexSet o₂ (N + l) ho₂B
  have hRo₂ : R.eval G₂ o₂ ≤ r := by
    have heq := eval_eq_of_ball_iso_add h₁ h₂ R ho₁ ho₂ φ hroot hφ (G₁.self_mem_closedBallSet ho₁ l)
    rw [congrArg Subtype.val hroot] at heq; linarith
  have hroot' : φ.symm ⟨o₂, G₂.self_mem_vertexSet_ballSubgraph ho₂ (N + l)⟩ =
      ⟨o₁, G₁.self_mem_vertexSet_ballSubgraph ho₁ (N + l)⟩ := φ.symm_apply_eq.mpr hroot.symm
  have hφ' : ∀ u v : V(G₂.ballSubgraph o₂ (N + l)),
      (G₂.ballSubgraph o₂ (N + l)).edgeMultiplicity u.1 v.1 =
        (G₁.ballSubgraph o₁ (N + l)).edgeMultiplicity (φ.symm u).1 (φ.symm v).1 := fun u v ↦ by
    simpa using (hφ (φ.symm u) (φ.symm v)).symm
  let lift₁ : V((killedGraph G₁ R r).ballSubgraph o₁ l) → V(G₁.ballSubgraph o₁ (N + l)) :=
    fun x ↦ ⟨x.1, (vertexSet_ballSubgraph G₁ o₁ (N + l)).symm ▸ G₁.closedBallSet_mono o₁
      (Nat.le_add_left l N) (closedBallSet_mono_graph (killedGraph_isInducedSubgraph G₁ R r).le
      o₁ l ((vertexSet_ballSubgraph _ o₁ l) ▸ x.2))⟩
  let lift₂ : V((killedGraph G₂ R r).ballSubgraph o₂ l) → V(G₂.ballSubgraph o₂ (N + l)) :=
    fun y ↦ ⟨y.1, (vertexSet_ballSubgraph G₂ o₂ (N + l)).symm ▸ G₂.closedBallSet_mono o₂
      (Nat.le_add_left l N) (closedBallSet_mono_graph (killedGraph_isInducedSubgraph G₂ R r).le
      o₂ l ((vertexSet_ballSubgraph _ o₂ l) ▸ y.2))⟩
  let mapF : V((killedGraph G₁ R r).ballSubgraph o₁ l) →
      V((killedGraph G₂ R r).ballSubgraph o₂ l) := fun x ↦ ⟨(φ (lift₁ x)).1,
    (vertexSet_ballSubgraph _ o₂ l).symm ▸
      killedGraph_closedBallSet_map h₁ h₂ R r ho₁ ho₂ hRo₂ φ hroot hφ x.2⟩
  let invF : V((killedGraph G₂ R r).ballSubgraph o₂ l) →
      V((killedGraph G₁ R r).ballSubgraph o₁ l) := fun y ↦ ⟨(φ.symm (lift₂ y)).1,
    (vertexSet_ballSubgraph _ o₁ l).symm ▸
      killedGraph_closedBallSet_map h₂ h₁ R r ho₂ ho₁ hRo₁ φ.symm hroot' hφ' y.2⟩
  refine (isRootedMultigraphIso_def _ _ _ _).mpr
    ⟨(killedGraph G₁ R r).self_mem_vertexSet_ballSubgraph
      ((mem_vertexSet_killedGraph G₁ R r o₁).mpr ⟨ho₁, hRo₁⟩) l,
     (killedGraph G₂ R r).self_mem_vertexSet_ballSubgraph
      ((mem_vertexSet_killedGraph G₂ R r o₂).mpr ⟨ho₂, hRo₂⟩) l,
    ⟨mapF, invF,
      fun x ↦ Subtype.ext (by
        have h : lift₂ (mapF x) = φ (lift₁ x) := Subtype.ext rfl
        change (φ.symm (lift₂ (mapF x))).1 = x.1; rw [h, φ.symm_apply_apply]),
      fun y ↦ Subtype.ext (by
        have h : lift₁ (invF y) = φ.symm (lift₂ y) := Subtype.ext rfl
        change (φ (lift₁ (invF y))).1 = y.1; rw [h, φ.apply_symm_apply])⟩,
    (by
      have hr : (φ ⟨o₁, ho₁B⟩).1 = o₂ :=
        congrArg (Subtype.val : V(G₂.ballSubgraph o₂ (N + l)) → α₂) hroot
      exact Subtype.ext hr), fun x y ↦ ?_⟩
  have h1 := (ballSubgraph_isInducedSubgraph (killedGraph G₁ R r) o₁ l).trans
    (killedGraph_isInducedSubgraph G₁ R r)
  have h2 := (ballSubgraph_isInducedSubgraph (killedGraph G₂ R r) o₂ l).trans
    (killedGraph_isInducedSubgraph G₂ R r)
  rw [isInducedSubgraph_edgeMultiplicity_eq h1 x.2 y.2,
    ← isInducedSubgraph_edgeMultiplicity_eq (ballSubgraph_isInducedSubgraph G₁ o₁ (N + l))
      (lift₁ x).2 (lift₁ y).2, hφ (lift₁ x) (lift₁ y),
    isInducedSubgraph_edgeMultiplicity_eq (ballSubgraph_isInducedSubgraph G₂ o₂ (N + l))
      (φ (lift₁ x)).2 (φ (lift₁ y)).2,
    ← isInducedSubgraph_edgeMultiplicity_eq h2 (mapF x).2 (mapF y).2]; rfl

theorem isRootedMultigraphIso_killedGraph_ballSubgraph_two_mul {α₁ : Type u} {β₁ : Type v}
    {α₂ : Type u} {β₂ : Type v} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite)
    {N l : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) {o₁ : α₁} {o₂ : α₂}
    (hRo₁ : R.eval G₁ o₁ ≤ r)
    (hiso : IsRootedMultigraphIso (G₁.ballSubgraph o₁ (2 * N + l)) o₁
      (G₂.ballSubgraph o₂ (2 * N + l)) o₂) :
    IsRootedMultigraphIso ((killedGraph G₁ R r).ballSubgraph o₁ l) o₁
      ((killedGraph G₂ R r).ballSubgraph o₂ l) o₂ := by
  have hiso' := hiso.ballSubgraph (ballSubgraph_isLocallyFinite h₁ o₁ (2 * N + l))
    (ballSubgraph_isLocallyFinite h₂ o₂ (2 * N + l)) (N + l)
  rw [ballSubgraph_ballSubgraph_of_le _ _ (by omega),
    ballSubgraph_ballSubgraph_of_le _ _ (by omega)] at hiso'
  exact isRootedMultigraphIso_killedGraph_ballSubgraph h₁ h₂ R r hRo₁ hiso'

/-- Surviving rooted class after removal `G(R, r)` when `R.evalClassUniv x ≤ r`, else `x`. -/
noncomputable def killedClassSurv {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (x : RootedMultigraphClass) : RootedMultigraphClass :=
  if hx : R.evalClassUniv x ≤ r then
    let M := Classical.choose (exists_lift_rep.{u, v} x)
    let G := liftRootedGraph.{u, v} M.graph
    let hG := liftRootedGraph_isLocallyFinite.{u, v} M.locallyFinite
    let o := ULift.up.{u} M.root
    have ho : o ∈ V(G) := (mem_vertexSet_liftRootedGraph.{u, v} M.graph o).mpr M.root_mem
    have hRx : x = rootedComponentClass G hG o ho :=
      Classical.choose_spec (exists_lift_rep.{u, v} x)
    have hRo : R.eval G o ≤ r := by rwa [← R.evalClassUniv_rootedComponentClass G hG o ho, ← hRx]
    rootedComponentClass (killedGraph G R r) (killedGraph_isLocallyFinite hG R r) o
      ((mem_vertexSet_killedGraph G R r o).mpr ⟨ho, hRo⟩)
  else x

theorem killedClassSurv_def {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) :
    killedClassSurv R r = fun x ↦
      if hx : R.evalClassUniv x ≤ r then
        let M := Classical.choose (exists_lift_rep.{u, v} x)
        let G := liftRootedGraph.{u, v} M.graph
        let hG := liftRootedGraph_isLocallyFinite.{u, v} M.locallyFinite
        let o := ULift.up.{u} M.root
        have ho : o ∈ V(G) := (mem_vertexSet_liftRootedGraph.{u, v} M.graph o).mpr M.root_mem
        have hRx : x = rootedComponentClass G hG o ho :=
          Classical.choose_spec (exists_lift_rep.{u, v} x)
        have hRo : R.eval G o ≤ r := by
          rwa [← R.evalClassUniv_rootedComponentClass G hG o ho, ← hRx]
        rootedComponentClass (killedGraph G R r) (killedGraph_isLocallyFinite hG R r) o
          ((mem_vertexSet_killedGraph G R r o).mpr ⟨ho, hRo⟩)
      else x := by
  unfold killedClassSurv; rfl

theorem killedClassSurv_rootedComponentClass {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N)
    (r : ℝ) {α : Type u} {β : Type v} (G : Graph α β) (hloc : G.IsLocallyFinite) (o : α)
    (ho : o ∈ V(G)) (hRo : R.eval G o ≤ r) :
    killedClassSurv R r (rootedComponentClass G hloc o ho) =
      rootedComponentClass (killedGraph G R r) (killedGraph_isLocallyFinite hloc R r) o
        ((mem_vertexSet_killedGraph G R r o).mpr ⟨ho, hRo⟩) := by
  have hx : R.evalClassUniv (rootedComponentClass G hloc o ho) ≤ r := by
    rwa [R.evalClassUniv_rootedComponentClass]
  rw [killedClassSurv, dite_eq_left_of_eq_true (eq_true hx)]
  let M := Classical.choose (exists_lift_rep.{u, v} (rootedComponentClass G hloc o ho))
  let G' := liftRootedGraph.{u, v} M.graph
  let hG' := liftRootedGraph_isLocallyFinite.{u, v} M.locallyFinite
  let o' := ULift.up.{u} M.root
  have ho' : o' ∈ V(G') := (mem_vertexSet_liftRootedGraph.{u, v} M.graph o').mpr M.root_mem
  have hRx : rootedComponentClass G hloc o ho = rootedComponentClass G' hG' o' ho' :=
    Classical.choose_spec (exists_lift_rep.{u, v} (rootedComponentClass G hloc o ho))
  have hRo' : R.eval G' o' ≤ r := by
    rwa [← R.evalClassUniv_rootedComponentClass G' hG' o' ho', ← hRx,
      R.evalClassUniv_rootedComponentClass]
  rw [RootedMultigraphClass.eq_iff_forall_ball_eq]; intro l
  have hb := congrArg (RootedMultigraphClass.ball (N + l)) hRx
  rw [RootedMultigraphClass.ball_rootedComponentClass,
    RootedMultigraphClass.ball_rootedComponentClass,
    rootedComponentClass_eq_iff_of_connected (G.ballSubgraph_connected ho (N + l))
      (G'.ballSubgraph_connected ho' (N + l))] at hb
  have hiso := isRootedMultigraphIso_killedGraph_ballSubgraph hloc hG' R r hRo hb
  rw [RootedMultigraphClass.ball_rootedComponentClass,
    RootedMultigraphClass.ball_rootedComponentClass,
    rootedComponentClass_eq_iff_of_connected
      ((killedGraph G' R r).ballSubgraph_connected
        ((mem_vertexSet_killedGraph G' R r o').mpr ⟨ho', hRo'⟩) l)
      ((killedGraph G R r).ballSubgraph_connected
        ((mem_vertexSet_killedGraph G R r o).mpr ⟨ho, hRo⟩) l)]
  exact hiso.symm

theorem killedClassSurv_eq_of_ball_eq {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    {l : ℕ} {x y : RootedMultigraphClass}
    (hxy : RootedMultigraphClass.ball (N + l) x = RootedMultigraphClass.ball (N + l) y) :
    RootedMultigraphClass.ball l (killedClassSurv R r x) =
      RootedMultigraphClass.ball l (killedClassSurv R r y) := by
  have hev : R.evalClassUniv x = R.evalClassUniv y := R.evalClassUniv_eq_of_ball_eq (by
    rw [← RootedMultigraphClass.ball_ball_of_le (Nat.le_add_right N l) x, hxy,
      RootedMultigraphClass.ball_ball_of_le (Nat.le_add_right N l) y])
  by_cases hx : R.evalClassUniv x ≤ r
  · obtain ⟨Mx, rfl⟩ := exists_lift_rep.{u, v} x
    obtain ⟨My, rfl⟩ := exists_lift_rep.{u, v} y
    let Gx := liftRootedGraph.{u, v} Mx.graph
    let Gy := liftRootedGraph.{u, v} My.graph
    have hGx := liftRootedGraph_isLocallyFinite.{u, v} Mx.locallyFinite
    have hGy := liftRootedGraph_isLocallyFinite.{u, v} My.locallyFinite
    let ox := ULift.up.{u} Mx.root
    let oy := ULift.up.{u} My.root
    have hox : ox ∈ V(Gx) := (mem_vertexSet_liftRootedGraph.{u, v} Mx.graph ox).mpr Mx.root_mem
    have hoy : oy ∈ V(Gy) := (mem_vertexSet_liftRootedGraph.{u, v} My.graph oy).mpr My.root_mem
    have hRx : R.eval Gx ox ≤ r := by
      rwa [← R.evalClassUniv_rootedComponentClass Gx hGx ox hox]
    have hRy : R.eval Gy oy ≤ r := by
      rwa [← R.evalClassUniv_rootedComponentClass Gy hGy oy hoy, ← hev]
    rw [killedClassSurv_rootedComponentClass R r Gx hGx ox hox hRx,
      killedClassSurv_rootedComponentClass R r Gy hGy oy hoy hRy,
      RootedMultigraphClass.ball_rootedComponentClass,
      RootedMultigraphClass.ball_rootedComponentClass,
      rootedComponentClass_eq_iff_of_connected
        ((killedGraph Gx R r).ballSubgraph_connected
          ((mem_vertexSet_killedGraph Gx R r ox).mpr ⟨hox, hRx⟩) l)
        ((killedGraph Gy R r).ballSubgraph_connected
          ((mem_vertexSet_killedGraph Gy R r oy).mpr ⟨hoy, hRy⟩) l)]
    rw [RootedMultigraphClass.ball_rootedComponentClass,
      RootedMultigraphClass.ball_rootedComponentClass,
      rootedComponentClass_eq_iff_of_connected (Gx.ballSubgraph_connected hox (N + l))
        (Gy.ballSubgraph_connected hoy (N + l))] at hxy
    exact isRootedMultigraphIso_killedGraph_ballSubgraph hGx hGy R r hRx hxy
  · have hy : ¬ R.evalClassUniv y ≤ r := fun h ↦ hx (hev ▸ h)
    rw [killedClassSurv, dite_eq_right_of_eq_false (eq_false hx),
      killedClassSurv, dite_eq_right_of_eq_false (eq_false hy),
      ← RootedMultigraphClass.ball_ball_of_le (Nat.le_add_left l N) x, hxy,
      RootedMultigraphClass.ball_ball_of_le (Nat.le_add_left l N) y]

theorem continuous_killedClassSurv {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) :
    Continuous (killedClassSurv R r) := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / (((N + l : ℕ) : ℝ) + 1), by positivity, fun y hy ↦ ?_⟩
  have hb := killedClassSurv_eq_of_ball_eq R r
    ((RootedMultigraphClass.dist_le_one_div_add_one_iff x y (N + l)).mp
      (le_of_lt (by simpa [dist_comm] using hy)))
  have hdist := (RootedMultigraphClass.dist_le_one_div_add_one_iff
    (killedClassSurv R r x) (killedClassSurv R r y) l).mpr hb
  rw [dist_comm] at hdist
  exact lt_of_le_of_lt hdist hl

/-- Disjoint-sum topology on `Option RootedMultigraphClass`. -/
noncomputable scoped instance instTopologicalSpaceOptionRootedMultigraphClass :
    TopologicalSpace (Option RootedMultigraphClass) :=
  TopologicalSpace.induced (Equiv.optionEquivSumPUnit.{0, 0} RootedMultigraphClass) inferInstance

/-- Pointed threshold removal map into `Option RootedMultigraphClass`. -/
noncomputable def killedClassOpt {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (x : RootedMultigraphClass) : Option RootedMultigraphClass :=
  if R.evalClassUniv x ≤ r then some (killedClassSurv R r x) else none

theorem killedClassOpt_def {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) :
    killedClassOpt R r =
      fun x ↦ if R.evalClassUniv x ≤ r then some (killedClassSurv R r x) else none :=
  (fun _ ↦ by unfold killedClassOpt; rfl) R

private theorem continuous_ite_evalClassUniv {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N)
    (r : ℝ) {α : Type*} [TopologicalSpace α] {f : RootedMultigraphClass → α}
    (hf : Continuous f) (c : α) :
    Continuous (fun x ↦ if R.evalClassUniv x ≤ r then f x else c) := by
  rw [continuous_iff_continuousAt]; intro x
  have hS := R.isClopen_evalClassUniv_le r
  by_cases hx : R.evalClassUniv x ≤ r
  · exact hf.continuousAt.congr_of_eventuallyEq (by
      filter_upwards [hS.isOpen.mem_nhds hx] with y hy
      exact ite_eq_left_iff.mpr fun h ↦ absurd hy h)
  · exact continuousAt_const.congr_of_eventuallyEq (by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hy)

theorem continuous_killedClassOpt {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) :
    Continuous (killedClassOpt R r) := by
  rw [continuous_induced_rng]
  have heq : (Equiv.optionEquivSumPUnit.{0, 0} RootedMultigraphClass) ∘ killedClassOpt R r =
      fun x ↦ if R.evalClassUniv x ≤ r then Sum.inl (killedClassSurv R r x)
        else Sum.inr PUnit.unit := by
    ext x; by_cases hx : R.evalClassUniv x ≤ r <;> simp [killedClassOpt_def, hx]
  rw [heq]
  exact continuous_ite_evalClassUniv R r (continuous_inl.comp (continuous_killedClassSurv R r)) _

/-- Pullback of a bounded continuous function on `Option RootedMultigraphClass` along
`killedClassOpt R r`. -/
noncomputable def pullbackKilledOptBCF {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (h : Option RootedMultigraphClass →ᵇ ℝ) : RootedMultigraphClass →ᵇ ℝ :=
  h.compContinuous ⟨killedClassOpt R r, continuous_killedClassOpt R r⟩

theorem pullbackKilledOptBCF_def {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (h : Option RootedMultigraphClass →ᵇ ℝ) :
    pullbackKilledOptBCF R r h =
      h.compContinuous ⟨killedClassOpt R r, continuous_killedClassOpt R r⟩ :=
  (fun _ ↦ by unfold pullbackKilledOptBCF; rfl) R

@[simp] theorem pullbackKilledOptBCF_apply {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N)
    (r : ℝ) (h : Option RootedMultigraphClass →ᵇ ℝ) (x : RootedMultigraphClass) :
    pullbackKilledOptBCF R r h x = h (killedClassOpt R r x) :=
  (fun _ ↦ by unfold pullbackKilledOptBCF; rfl) R

/-- Zero-extended pullback of a bounded continuous function on `RootedMultigraphClass` along
threshold vertex removal: `h (killedClassSurv R r x)` if `R.evalClassUniv x ≤ r`, `0` off. -/
noncomputable def pullbackKilledZeroBCF {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (h : RootedMultigraphClass →ᵇ ℝ) : RootedMultigraphClass →ᵇ ℝ where
  toContinuousMap := ⟨fun x ↦ if R.evalClassUniv x ≤ r then h (killedClassSurv R r x) else 0,
    continuous_ite_evalClassUniv R r (h.continuous.comp (continuous_killedClassSurv R r)) 0⟩
  map_bounded' := ⟨2 * ‖h‖, fun x y ↦ by
    have hb : ∀ z, |if R.evalClassUniv z ≤ r then h (killedClassSurv R r z) else 0| ≤ ‖h‖ :=
      fun z ↦ by
        split_ifs
        · simpa [Real.norm_eq_abs] using h.norm_coe_le_norm (killedClassSurv R r z)
        · simp
    rw [Real.dist_eq]; exact le_trans (abs_sub _ _) (by linarith [hb x, hb y])⟩

theorem pullbackKilledZeroBCF_def {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (h : RootedMultigraphClass →ᵇ ℝ) :
    (pullbackKilledZeroBCF R r h : RootedMultigraphClass → ℝ) =
      fun x ↦ if R.evalClassUniv x ≤ r then h (killedClassSurv R r x) else 0 :=
  (fun _ ↦ by unfold pullbackKilledZeroBCF; rfl) R

@[simp] theorem pullbackKilledZeroBCF_apply {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N)
    (r : ℝ) (h : RootedMultigraphClass →ᵇ ℝ) (x : RootedMultigraphClass) :
    pullbackKilledZeroBCF R r h x =
      if R.evalClassUniv x ≤ r then h (killedClassSurv R r x) else 0 :=
  (fun _ ↦ by unfold pullbackKilledZeroBCF; rfl) R

theorem pullbackKilledZeroBCF_eq_rootedComponentClass {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) (h : RootedMultigraphClass →ᵇ ℝ)
    {α : Type u} {β : Type v} (G : Graph α β) (hloc : G.IsLocallyFinite) (v : α)
    (hv : v ∈ V(G)) [Decidable (v ∈ V(killedGraph G R r))] :
    pullbackKilledZeroBCF R r h (rootedComponentClass G hloc v hv) =
      if hvK : v ∈ V(killedGraph G R r) then
        h (rootedComponentClass (killedGraph G R r) (killedGraph_isLocallyFinite hloc R r) v hvK)
      else 0 := by
  rw [pullbackKilledZeroBCF_apply, R.evalClassUniv_rootedComponentClass]
  by_cases hRv : R.eval G v ≤ r <;> by_cases hvK : v ∈ V(killedGraph G R r)
  · rw [dite_eq_left_of_eq_true (eq_true hvK), ite_eq_left_iff.mpr fun hc ↦ absurd hRv hc,
      killedClassSurv_rootedComponentClass R r G hloc v hv hRv]
  · exact absurd ((mem_vertexSet_killedGraph G R r v).mpr ⟨hv, hRv⟩) hvK
  · exact absurd ((mem_vertexSet_killedGraph G R r v).mp hvK).2 hRv
  · rw [dite_eq_right_of_eq_false (eq_false hvK), ite_eq_right_iff.mpr fun hc ↦ absurd hc hRv]

theorem empiricalRootedAvg_pullbackKilledZeroBCF {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) (h : RootedMultigraphClass →ᵇ ℝ)
    {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] (hloc : G.IsLocallyFinite) :
    (Nat.card V(killedGraph G R r) : ℝ) *
        (killedGraph G R r).empiricalRootedAvg (killedGraph_isLocallyFinite hloc R r) h =
      (Nat.card V(G) : ℝ) * G.empiricalRootedAvg hloc (pullbackKilledZeroBCF R r h) := by
  classical
  have : Finite V(killedGraph G R r) := Set.Finite.to_subtype
    ((Set.toFinite V(G)).subset fun _ hx ↦ ((mem_vertexSet_killedGraph G R r _).mp hx).1)
  rw [empiricalRootedAvg_def, empiricalRootedAvg_def]
  by_cases hK : V(killedGraph G R r).Nonempty
  · have hG : V(G).Nonempty := ⟨hK.some, ((mem_vertexSet_killedGraph G R r _).mp hK.some_mem).1⟩
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr
        ⟨hK.to_subtype, inferInstance⟩).ne'),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr
        ⟨hG.to_subtype, inferInstance⟩).ne')]
    let ι : V(killedGraph G R r) → V(G) :=
      fun v ↦ ⟨v.1, ((mem_vertexSet_killedGraph G R r v.1).mp v.2).1⟩
    have hι_inj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    rw [← tsum_subtype_eq_of_support_subset (s := Set.range ι) (fun v hv ↦ by
      by_contra hnot; apply hv
      dsimp only
      rw [pullbackKilledZeroBCF_eq_rootedComponentClass,
        dite_eq_right_of_eq_false (eq_false fun hm ↦ absurd ⟨⟨v.1, hm⟩, Subtype.ext rfl⟩ hnot)]),
      ← (Equiv.ofInjective ι hι_inj).tsum_eq]
    refine tsum_congr fun v ↦ ?_
    simp only [Equiv.ofInjective_apply, ι]
    rw [pullbackKilledZeroBCF_eq_rootedComponentClass, dite_eq_left_of_eq_true (eq_true v.2)]
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    have : IsEmpty V(killedGraph G R r) := by rw [hK]; infer_instance
    have h0 : ∀ v : V(G), pullbackKilledZeroBCF R r h
        (rootedComponentClass G hloc v.1 v.2) = 0 := fun v ↦ by
      rw [pullbackKilledZeroBCF_eq_rootedComponentClass,
        dite_eq_right_of_eq_false (eq_false (by rw [hK]; exact Set.notMem_empty _))]
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
    simp_rw [h0]
    rw [tsum_zero, zero_div, mul_zero]

end Papers.arxiv_2303_16596
