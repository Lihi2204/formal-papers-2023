module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.Subinstances
public import Papers.arxiv_2302_04747.DistanceScaling

import Mathlib.Tactic.Linarith

/-!
# Distance-Bound Preprocessing and Base-Case Helpers for Algorithm 1

This module formalizes the distance-bounded vertex-pruning preprocessing step of Algorithm 1
(`arXiv:2302.04747`, Sections 3 and 4), along with helper lemmas for positive integer edge costs,
single-terminal shortest-dipath exact solutions, and candidate solution comparison.

## Main definitions

* `Papers.arxiv_2302_04747.inducedEdgeToOrig`: injective edge index map from an induced
  sub-multidigraph `inducedGraph G U` back into `G`.
* `Papers.arxiv_2302_04747.MRDSTInstance.pruneByDist`,
  `Papers.arxiv_2302_04747.DSTInstance.pruneByDist`: preprocessing removing vertices at distance
  greater than `est` from the root(s).
* `Papers.arxiv_2302_04747.pickCheaper`: selection of the cheaper feasible edge subset among two
  optional candidates.
* `Papers.arxiv_2302_04747.mrdstSingleTerminalSol`: exact shortest-dipath solver for `|X| = 1`.

## Main results

* `Papers.arxiv_2302_04747.MRDSTInstance.distFromSet_pruneByDist_le`,
  `Papers.arxiv_2302_04747.DSTInstance.dist_pruneByDist_le`: every surviving vertex lies within
  distance `est` of the root(s) inside the preprocessed graph.
* `Papers.arxiv_2302_04747.MRDSTInstance.optCost_pruneByDist_le`,
  `Papers.arxiv_2302_04747.DSTInstance.optCost_pruneByDist_le`: preprocessing preserves
  feasibility and does not increase optimal cost when `optCost ≤ est`.
* `Papers.arxiv_2302_04747.optCost_pos_nat_of_posInt`: under positive integer edge costs, every
  feasible instance with nonempty terminal set has positive integer optimal cost.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph
open scoped List

/-! ### Induced-Subgraph Edge Maps and Distance-Bound Preprocessing -/

/-- Canonical edge equivalence between `(inducedGraph G U).edges` and edges of `G` with both
endpoints in `U`. -/
noncomputable def inducedEdgeEquiv (G : Graph) (U : Finset ℕ) :
    Fin (inducedGraph G U).edges.length ≃
      {e : Fin G.edges.length // decide (G.edges[e].1 ∈ U ∧ G.edges[e].2 ∈ U) = true} :=
  Classical.choose
    (exists_list_filter_equiv G.edges (fun e => decide (e.1 ∈ U ∧ e.2 ∈ U)))

/-- Original edge index in `G` corresponding to edge `j` of `inducedGraph G U`. -/
noncomputable def inducedEdgeToOrig (G : Graph) (U : Finset ℕ)
    (j : Fin (inducedGraph G U).edges.length) : Fin G.edges.length :=
  (inducedEdgeEquiv G U j).1

/-- `inducedEdgeToOrig` is injective. -/
theorem inducedEdgeToOrig_injective (G : Graph) (U : Finset ℕ) :
    Function.Injective (inducedEdgeToOrig G U) := fun _ _ h =>
  (inducedEdgeEquiv G U).injective (Subtype.ext h)

/-- Endpoints of edge `j` in `inducedGraph G U` agree with `inducedEdgeToOrig G U j` in `G`. -/
theorem inducedGraph_edges_getElem (G : Graph) (U : Finset ℕ)
    (j : Fin (inducedGraph G U).edges.length) :
    (inducedGraph G U).edges[j] = G.edges[inducedEdgeToOrig G U j] :=
  Classical.choose_spec
    (exists_list_filter_equiv G.edges (fun e => decide (e.1 ∈ U ∧ e.2 ∈ U))) j

/-- Every edge of `G` with both endpoints in `U` lies in the range of `inducedEdgeToOrig`. -/
theorem exists_inducedEdgeToOrig_eq (G : Graph) (U : Finset ℕ) {e : Fin G.edges.length}
    (hu : (G.edges[e]).1 ∈ U) (hv : (G.edges[e]).2 ∈ U) :
    ∃ j : Fin (inducedGraph G U).edges.length, inducedEdgeToOrig G U j = e :=
  ⟨(inducedEdgeEquiv G U).symm ⟨e, decide_eq_true ⟨hu, hv⟩⟩, by simp [inducedEdgeToOrig]⟩

/-- Edge-set cost is preserved when lifting edges from `inducedGraph G U` back to `G`. -/
theorem edgeSetCost_image_inducedEdgeToOrig (G : Graph) (U : Finset ℕ)
    (c : Fin G.edges.length → ℝ) (F : Finset (Fin (inducedGraph G U).edges.length)) :
    edgeSetCost c (F.image (inducedEdgeToOrig G U)) =
      edgeSetCost (fun j => c (inducedEdgeToOrig G U j)) F := by
  simp only [edgeSetCost_eq_sum]
  exact Finset.sum_image fun _ _ _ _ h => inducedEdgeToOrig_injective G U h

/-- The set of vertices of `I.graph` at distance at most `est` from `I.roots`. -/
@[expose] noncomputable def MRDSTInstance.reachableWithin (I : MRDSTInstance) (est : ℕ) :
    Finset ℕ := by
  classical
  exact (vertexFinset I.graph).filter fun v =>
    distFromSet I.graph I.cost I.roots v ≤ ((est : ℝ) : WithTop ℝ)

/-- Every root lies in `I.reachableWithin est`. -/
theorem MRDSTInstance.roots_sub_reachableWithin (I : MRDSTInstance) (est : ℕ) :
    I.roots ⊆ I.reachableWithin est := by
  intro r hr
  classical
  refine Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.roots_sub r hr), ?_⟩
  exact (distFromSet_le hr).trans ((dist_self I.cost_nonneg r).le.trans
    (WithTop.coe_le_coe.mpr (Nat.cast_nonneg est)))

/-- Preprocessing step of Algorithm 1 (multi-rooted): remove all vertices with
`distFromSet I.graph I.cost I.roots v > est`. -/
@[expose] noncomputable def MRDSTInstance.pruneByDist (I : MRDSTInstance) (est : ℕ)
    (hterms : ∀ t ∈ I.terminals, distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ)) :
    MRDSTInstance where
  graph := inducedGraph I.graph (I.reachableWithin est)
  cost j := I.cost (inducedEdgeToOrig I.graph (I.reachableWithin est) j)
  cost_nonneg _ := I.cost_nonneg _
  valid := validGraph_inducedGraph I.graph (I.reachableWithin est)
  roots := I.roots
  roots_sub r hr := Finset.mem_toList.mpr (I.roots_sub_reachableWithin est hr)
  roots_nonempty := I.roots_nonempty
  terminals := I.terminals
  terminals_sub t ht := by
    classical
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨mem_vertexFinset.mpr (I.terminals_sub t ht), hterms t ht⟩)
  disjoint_roots_terminals := I.disjoint_roots_terminals

/-- Preprocessing preserves planarity. -/
theorem MRDSTInstance.isPlanar_pruneByDist (I : MRDSTInstance) (hP : IsPlanar I.graph)
    (est : ℕ)
    (hterms : ∀ t ∈ I.terminals, distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ)) :
    IsPlanar (I.pruneByDist est hterms).graph :=
  isPlanar_inducedGraph I.valid hP (I.reachableWithin est)

/-- Every vertex of `I.pruneByDist est hterms` is reachable from `I.roots` within distance `est`. -/
theorem MRDSTInstance.distFromSet_pruneByDist_le (I : MRDSTInstance) (est : ℕ)
    (hterms : ∀ t ∈ I.terminals, distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ)) :
    ∀ v ∈ (I.pruneByDist est hterms).graph.vertices,
      distFromSet (I.pruneByDist est hterms).graph (I.pruneByDist est hterms).cost I.roots v ≤
        ((est : ℝ) : WithTop ℝ) := by
  classical
  let U := I.reachableWithin est
  let G' := inducedGraph I.graph U
  let c' : Fin G'.edges.length → ℝ := fun j => I.cost (inducedEdgeToOrig I.graph U j)
  intro v hv
  have hvU : v ∈ U := Finset.mem_toList.mp hv
  have hdv : distFromSet I.graph I.cost I.roots v ≤ ((est : ℝ) : WithTop ℝ) :=
    (Finset.mem_filter.mp hvU).2
  obtain ⟨r, hr, hdeq⟩ :=
    exists_mem_distFromSet_eq (G := I.graph) (c := I.cost) I.roots_nonempty v
  have hreach : Reachable I.graph Finset.univ r v := by
    rw [← dist_ne_top_iff_reachable (c := I.cost), ← hdeq]
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hdv
  obtain ⟨p, hp, hpcost, -⟩ := exists_min_dipath_of_reachable I.cost_nonneg hreach
  have hpcost_le : walkCost I.cost p ≤ (est : ℝ) := by
    rw [← WithTop.coe_le_coe, hpcost, ← hdeq]; exact hdv
  have hedges := dipath_edges_le_bound hr hp.isDiwalk hpcost_le
  have hlift : ∀ {a : ℕ} {l : List (Fin I.graph.edges.length)},
      IsDiwalk I.graph Finset.univ a v l →
      (∀ e ∈ l, (I.graph.edges[e]).1 ∈ U ∧ (I.graph.edges[e]).2 ∈ U) →
      ∃ l' : List (Fin G'.edges.length),
        IsDiwalk G' Finset.univ a v l' ∧ walkCost c' l' = walkCost I.cost l := by
    intro a l hl hlu
    induction l generalizing a with
    | nil =>
      rw [isDiwalk_nil] at hl
      exact ⟨[], by rw [isDiwalk_nil]; exact hl, by simp⟩
    | cons e es ih =>
      rw [isDiwalk_cons] at hl
      have heU := hlu e List.mem_cons_self
      obtain ⟨j, hj⟩ := exists_inducedEdgeToOrig_eq I.graph U heU.1 heU.2
      have hge : G'.edges[j] = I.graph.edges[e] :=
        (inducedGraph_edges_getElem I.graph U j).trans
          (congrArg (fun x : Fin I.graph.edges.length => I.graph.edges[x]) hj)
      obtain ⟨ls', hls', hcost'⟩ := ih hl.2.2 fun x hx => hlu x (List.mem_cons_of_mem e hx)
      refine ⟨j :: ls', ?_, ?_⟩
      · rw [isDiwalk_cons]
        exact ⟨Finset.mem_univ j, hge.symm ▸ hl.2.1, hge.symm ▸ hls'⟩
      · rw [walkCost_cons, walkCost_cons, hcost']
        simp only [c', hj]
  obtain ⟨p', hp', hpcost'⟩ := hlift hp.isDiwalk fun e he => by
    have hb := hedges e he
    exact ⟨Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.valid.endpoints_mem e).1, hb.1⟩,
      Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.valid.endpoints_mem e).2, hb.2.1⟩⟩
  exact (distFromSet_le hr).trans
    ((dist_le_walkCost (fun _ => I.cost_nonneg _) hp').trans
      (WithTop.coe_le_coe.mpr (hpcost'.le.trans hpcost_le)))

/-- Lifting a feasible solution of `I.pruneByDist est hterms` back to `I` preserves feasibility and
exact cost. -/
theorem MRDSTInstance.lift_feasible_pruneByDist (I : MRDSTInstance) (est : ℕ)
    (hterms : ∀ t ∈ I.terminals, distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ))
    {F' : Finset (Fin (I.pruneByDist est hterms).graph.edges.length)}
    (hF' : (I.pruneByDist est hterms).IsFeasible F') :
    let F := F'.image (inducedEdgeToOrig I.graph (I.reachableWithin est))
    I.IsFeasible F ∧ edgeSetCost I.cost F = edgeSetCost (I.pruneByDist est hterms).cost F' := by
  let U := I.reachableWithin est
  let origE := inducedEdgeToOrig I.graph U
  refine ⟨?_, edgeSetCost_image_inducedEdgeToOrig I.graph U I.cost F'⟩
  rw [MRDSTInstance.isFeasible_iff]
  intro t ht
  obtain ⟨r, hr, hreach⟩ := (MRDSTInstance.isFeasible_iff _ F').mp hF' t ht
  obtain ⟨p', hp'⟩ := reachable_iff_exists_isDipath.mp hreach
  refine ⟨r, hr, ?_⟩
  have hgen : ∀ {u w : ℕ} {l : List (Fin (I.pruneByDist est hterms).graph.edges.length)},
      IsDiwalk (I.pruneByDist est hterms).graph F' u w l →
        Reachable I.graph (F'.image origE) u w := by
    intro u w l hl
    induction l generalizing u with
    | nil => rw [isDiwalk_nil] at hl; subst hl; exact Reachable.refl _ _ _
    | cons j js ih =>
      rw [isDiwalk_cons] at hl
      have hge : (I.pruneByDist est hterms).graph.edges[j] = I.graph.edges[origE j] :=
        inducedGraph_edges_getElem I.graph U j
      have hstep :
          Reachable I.graph (F'.image origE) u ((I.pruneByDist est hterms).graph.edges[j]).2 :=
        Reachable.of_isDiwalk (p := [origE j]) (by
          rw [isDiwalk_cons, isDiwalk_nil]
          exact ⟨Finset.mem_image_of_mem _ hl.1, hge.symm ▸ hl.2.1, hge.symm ▸ rfl⟩)
      exact hstep.trans (ih hl.2.2)
  exact hgen hp'.isDiwalk

/-- When `I` is feasible with `I.optCost ≤ est`, the preprocessed instance `I.pruneByDist`
remains feasible with optimal cost at most `I.optCost`. -/
theorem MRDSTInstance.optCost_pruneByDist_le (I : MRDSTInstance) (hI : I.Feasible) (est : ℕ)
    (hopt : I.optCost ≤ (est : ℝ))
    (hterms : ∀ t ∈ I.terminals, distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ)) :
    (I.pruneByDist est hterms).Feasible ∧ (I.pruneByDist est hterms).optCost ≤ I.optCost := by
  classical
  let U := I.reachableWithin est
  let origE : Fin (I.pruneByDist est hterms).graph.edges.length → Fin I.graph.edges.length :=
    inducedEdgeToOrig I.graph U
  obtain ⟨Fopt, hFopt, hFopt_cost⟩ := I.exists_opt_solution hI
  obtain ⟨B, -, hBfeas, -, -, hBinc, -, hBcost_le⟩ := exists_feasible_branching_le_cost hFopt
  have hBcost_eq : edgeSetCost I.cost B = I.optCost :=
    le_antisymm (hBcost_le.trans_eq hFopt_cost) (I.optCost_le hBfeas)
  have hB_in_U : ∀ e ∈ B, (I.graph.edges[e]).1 ∈ U ∧ (I.graph.edges[e]).2 ∈ U := by
    intro e heB
    obtain ⟨r, hr, hreach⟩ := hBinc e heB
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
    have hdu : distFromSet I.graph I.cost I.roots (I.graph.edges[e]).1 ≤
        ((est : ℝ) : WithTop ℝ) := by
      have h1 : distFromSet I.graph I.cost I.roots (I.graph.edges[e]).1 ≤
          (walkCost I.cost p : WithTop ℝ) :=
        (distFromSet_le hr).trans (dist_le_walkCost I.cost_nonneg
          (hp.isDiwalk.mono (Finset.subset_univ _)))
      have h2 : walkCost I.cost p ≤ I.optCost := by
        rw [hp.walkCost_eq_edgeSetCost, ← hBcost_eq]
        exact edgeSetCost_mono I.cost_nonneg fun x hx =>
          hp.isDiwalk.mem_edges (List.mem_toFinset.mp hx)
      exact h1.trans (WithTop.coe_le_coe.mpr (h2.trans hopt))
    have hdv : distFromSet I.graph I.cost I.roots (I.graph.edges[e]).2 ≤
        ((est : ℝ) : WithTop ℝ) := by
      have hreach2 : Reachable I.graph B r (I.graph.edges[e]).2 :=
        hreach.trans (Reachable.of_isDiwalk (p := [e]) (by
          rw [isDiwalk_cons, isDiwalk_nil]; exact ⟨heB, rfl, rfl⟩))
      obtain ⟨p2, hp2⟩ := reachable_iff_exists_isDipath.mp hreach2
      have h1 : distFromSet I.graph I.cost I.roots (I.graph.edges[e]).2 ≤
          (walkCost I.cost p2 : WithTop ℝ) :=
        (distFromSet_le hr).trans (dist_le_walkCost I.cost_nonneg
          (hp2.isDiwalk.mono (Finset.subset_univ _)))
      have h2 : walkCost I.cost p2 ≤ I.optCost := by
        rw [hp2.walkCost_eq_edgeSetCost, ← hBcost_eq]
        exact edgeSetCost_mono I.cost_nonneg fun x hx =>
          hp2.isDiwalk.mem_edges (List.mem_toFinset.mp hx)
      exact h1.trans (WithTop.coe_le_coe.mpr (h2.trans hopt))
    exact ⟨Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.valid.endpoints_mem e).1, hdu⟩,
      Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.valid.endpoints_mem e).2, hdv⟩⟩
  let B' : Finset (Fin (I.pruneByDist est hterms).graph.edges.length) :=
    Finset.univ.filter fun j => origE j ∈ B
  have hB'_feas : (I.pruneByDist est hterms).IsFeasible B' := by
    rw [MRDSTInstance.isFeasible_iff]
    intro t ht
    obtain ⟨r, hr, hreach⟩ := (MRDSTInstance.isFeasible_iff I B).mp hBfeas t ht
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
    refine ⟨r, hr, ?_⟩
    have hgen : ∀ {u w : ℕ} {l : List (Fin I.graph.edges.length)},
        IsDiwalk I.graph B u w l → Reachable (I.pruneByDist est hterms).graph B' u w := by
      intro u w l hl
      induction l generalizing u with
      | nil => rw [isDiwalk_nil] at hl; subst hl; exact Reachable.refl _ _ _
      | cons e es ih =>
        rw [isDiwalk_cons] at hl
        have heU := hB_in_U e hl.1
        obtain ⟨j, hj⟩ := exists_inducedEdgeToOrig_eq I.graph U heU.1 heU.2
        let j' : Fin (I.pruneByDist est hterms).graph.edges.length := j
        have hjB' : j' ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ j', by
          show origE j' ∈ B; rw [show origE j' = e from hj]; exact hl.1⟩
        have hge : (I.pruneByDist est hterms).graph.edges[j'] = I.graph.edges[e] :=
          (inducedGraph_edges_getElem I.graph U j).trans
            (congrArg (fun x : Fin I.graph.edges.length => I.graph.edges[x]) hj)
        have hstep : Reachable (I.pruneByDist est hterms).graph B' u (I.graph.edges[e]).2 :=
          Reachable.of_isDiwalk (p := [j']) (by
            rw [isDiwalk_cons, isDiwalk_nil]; exact ⟨hjB', hge.symm ▸ hl.2.1, hge.symm ▸ rfl⟩)
        exact hstep.trans (ih hl.2.2)
    exact hgen hp.isDiwalk
  have hB'_img : B'.image origE = B := by
    ext e
    simp only [Finset.mem_image, B', Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, h, heq⟩ => heq ▸ h, fun heB => by
      have heU := hB_in_U e heB
      obtain ⟨j, hj⟩ := exists_inducedEdgeToOrig_eq I.graph U heU.1 heU.2
      exact ⟨j, by show origE j ∈ B; rw [show origE j = e from hj]; exact heB, hj⟩⟩
  have hB'_cost : edgeSetCost (I.pruneByDist est hterms).cost B' = I.optCost := by
    have hcost_eq := edgeSetCost_image_inducedEdgeToOrig I.graph U I.cost B'
    change edgeSetCost I.cost (B'.image origE) =
      edgeSetCost (I.pruneByDist est hterms).cost B' at hcost_eq
    rw [← hcost_eq, hB'_img, hBcost_eq]
  exact ⟨(I.pruneByDist est hterms).feasible_iff_exists.mpr ⟨B', hB'_feas⟩,
    ((I.pruneByDist est hterms).optCost_le hB'_feas).trans_eq hB'_cost⟩

/-- Preprocessing step of Algorithm 1 (single-rooted): remove vertices at distance `> est` from
`I.root`. -/
@[expose] noncomputable def DSTInstance.pruneByDist (I : DSTInstance) (est : ℕ)
    (hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ)) :
    DSTInstance where
  graph := inducedGraph I.graph (I.toMRDSTInstance.reachableWithin est)
  cost j := I.cost (inducedEdgeToOrig I.graph (I.toMRDSTInstance.reachableWithin est) j)
  cost_nonneg _ := I.cost_nonneg _
  valid := validGraph_inducedGraph I.graph (I.toMRDSTInstance.reachableWithin est)
  root := I.root
  root_mem := Finset.mem_toList.mpr
    (I.toMRDSTInstance.roots_sub_reachableWithin est (Finset.mem_singleton_self I.root))
  terminals := I.terminals
  terminals_sub t ht := by
    classical
    refine Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨mem_vertexFinset.mpr (I.terminals_sub t ht), ?_⟩)
    exact (distFromSet_le (Finset.mem_singleton_self I.root)).trans (hterms t ht)
  root_notMem_terminals := I.root_notMem_terminals

/-- Convert single-root terminal distance bounds to `distFromSet` bounds on `I.toMRDSTInstance`. -/
theorem DSTInstance.hterms_toMRDST (I : DSTInstance) {est : ℕ}
    (hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ)) :
    ∀ t ∈ I.toMRDSTInstance.terminals,
      distFromSet I.toMRDSTInstance.graph I.toMRDSTInstance.cost I.toMRDSTInstance.roots t ≤
        ((est : ℝ) : WithTop ℝ) := fun t ht =>
  (distFromSet_le (Finset.mem_singleton_self I.root)).trans (hterms t ht)

/-- Single-rooted preprocessing agrees with multi-rooted preprocessing via `toMRDSTInstance`. -/
theorem DSTInstance.pruneByDist_toMRDST (I : DSTInstance) (est : ℕ)
    (hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ)) :
    (I.pruneByDist est hterms).toMRDSTInstance =
      I.toMRDSTInstance.pruneByDist est (I.hterms_toMRDST hterms) :=
  MRDSTInstance.ext rfl (heq_of_eq rfl) rfl rfl

/-- Single-rooted preprocessing preserves planarity. -/
theorem DSTInstance.isPlanar_pruneByDist (I : DSTInstance) (hP : IsPlanar I.graph) (est : ℕ)
    (hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ)) :
    IsPlanar (I.pruneByDist est hterms).graph :=
  I.toMRDSTInstance.isPlanar_pruneByDist hP est (I.hterms_toMRDST hterms)

/-- Every vertex of `I.pruneByDist est hterms` has distance at most `est` from `I.root`. -/
theorem DSTInstance.dist_pruneByDist_le (I : DSTInstance) (est : ℕ)
    (hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ)) :
    ∀ v ∈ (I.pruneByDist est hterms).graph.vertices,
      dist (I.pruneByDist est hterms).graph (I.pruneByDist est hterms).cost I.root v ≤
        ((est : ℝ) : WithTop ℝ) := by
  intro v hv
  have h := I.toMRDSTInstance.distFromSet_pruneByDist_le est (I.hterms_toMRDST hterms) v hv
  obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq
    (G := (I.toMRDSTInstance.pruneByDist est (I.hterms_toMRDST hterms)).graph)
    (c := (I.toMRDSTInstance.pruneByDist est (I.hterms_toMRDST hterms)).cost)
    (Finset.singleton_nonempty I.root) v
  rw [Finset.mem_singleton.mp hr] at hdeq
  exact hdeq.symm.le.trans h

/-- Lifting a feasible solution of `I.pruneByDist est hterms` back to `I` preserves feasibility and
exact cost. -/
theorem DSTInstance.lift_feasible_pruneByDist (I : DSTInstance) (est : ℕ)
    (hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ))
    {F' : Finset (Fin (I.pruneByDist est hterms).graph.edges.length)}
    (hF' : (I.pruneByDist est hterms).IsFeasible F') :
    let F := F'.image (inducedEdgeToOrig I.graph (I.toMRDSTInstance.reachableWithin est))
    I.IsFeasible F ∧ edgeSetCost I.cost F = edgeSetCost (I.pruneByDist est hterms).cost F' := by
  let F'm : Finset (Fin
      (I.toMRDSTInstance.pruneByDist est (I.hterms_toMRDST hterms)).graph.edges.length) := F'
  have hF'm : (I.toMRDSTInstance.pruneByDist est (I.hterms_toMRDST hterms)).IsFeasible F'm := by
    rw [MRDSTInstance.isFeasible_iff]
    intro t ht
    exact ⟨I.root, Finset.mem_singleton_self I.root,
      (DSTInstance.isFeasible_iff _ _).mp hF' t ht⟩
  obtain ⟨h1, h2⟩ := I.toMRDSTInstance.lift_feasible_pruneByDist est (I.hterms_toMRDST hterms) hF'm
  exact ⟨(DSTInstance.isFeasible_iff_toMRDST _ _).mpr h1, h2⟩

/-- When `I` is feasible with `I.optCost ≤ est`, `I.pruneByDist est hterms` is feasible with optimal
cost at most `I.optCost`. -/
theorem DSTInstance.optCost_pruneByDist_le (I : DSTInstance) (hI : I.toMRDSTInstance.Feasible)
    (est : ℕ) (hopt : I.optCost ≤ (est : ℝ))
    (hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ)) :
    (I.pruneByDist est hterms).toMRDSTInstance.Feasible ∧
      (I.pruneByDist est hterms).optCost ≤ I.optCost := by
  rw [I.pruneByDist_toMRDST est hterms, DSTInstance.optCost_eq_toMRDST,
    DSTInstance.optCost_eq_toMRDST, I.pruneByDist_toMRDST est hterms]
  exact I.toMRDSTInstance.optCost_pruneByDist_le hI est
    (by simpa [DSTInstance.optCost_eq_toMRDST] using hopt) (I.hterms_toMRDST hterms)

/-! ### Helper Lemmas: Positive Integer Costs, Base Cases, and Candidate Selection -/

/-- Under positive integer edge costs (`c_e ≥ 1`), any feasible MR-DST instance with at least one
terminal has positive integer optimal cost `optCost = optNat ≥ 1`. -/
theorem optCost_pos_nat_of_posInt {I : MRDSTInstance} (hI : I.Feasible)
    (hXne : I.terminals.Nonempty)
    (hposInt : ∀ e : Fin I.graph.edges.length, ∃ m : ℕ, 1 ≤ m ∧ I.cost e = (m : ℝ)) :
    ∃ optNat : ℕ, 1 ≤ optNat ∧ I.optCost = (optNat : ℝ) := by
  classical
  obtain ⟨Fopt, hFopt, hFopt_cost⟩ := I.exists_opt_solution hI
  let m : Fin I.graph.edges.length → ℕ := fun e => Classical.choose (hposInt e)
  have hm_ge : ∀ e, 1 ≤ m e := fun e => (Classical.choose_spec (hposInt e)).1
  have hm_eq : ∀ e, I.cost e = (m e : ℝ) := fun e => (Classical.choose_spec (hposInt e)).2
  have hFne : Fopt.Nonempty := by
    obtain ⟨t, ht⟩ := hXne
    obtain ⟨r, hr, hreach⟩ := (MRDSTInstance.isFeasible_iff I Fopt).mp hFopt t ht
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
    have hw := hp.isDiwalk
    cases p with
    | nil =>
      rw [isDiwalk_nil] at hw
      exact (Finset.disjoint_left.mp I.disjoint_roots_terminals hr (hw ▸ ht)).elim
    | cons e es =>
      rw [isDiwalk_cons] at hw
      exact ⟨e, hw.1⟩
  obtain ⟨e₀, he₀⟩ := hFne
  refine ⟨∑ e ∈ Fopt, m e, ?_, ?_⟩
  · exact (hm_ge e₀).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he₀)
  · rw [← hFopt_cost, edgeSetCost_eq_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ => hm_eq e

/-- For any feasible MR-DST instance, every terminal lies at distance at most `I.optCost` from
`I.roots`. -/
theorem distFromSet_le_optCost {I : MRDSTInstance} (hI : I.Feasible) {t : ℕ}
    (ht : t ∈ I.terminals) :
    distFromSet I.graph I.cost I.roots t ≤ (I.optCost : WithTop ℝ) := by
  obtain ⟨Fopt, hFopt, hFopt_cost⟩ := I.exists_opt_solution hI
  obtain ⟨r, hr, hreach⟩ := (MRDSTInstance.isFeasible_iff I Fopt).mp hFopt t ht
  obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
  have h1 : distFromSet I.graph I.cost I.roots t ≤ (walkCost I.cost p : WithTop ℝ) :=
    (distFromSet_le hr).trans
      (dist_le_walkCost I.cost_nonneg (hp.isDiwalk.mono (Finset.subset_univ _)))
  have h2 : walkCost I.cost p ≤ I.optCost := by
    rw [hp.walkCost_eq_edgeSetCost, ← hFopt_cost]
    exact edgeSetCost_mono I.cost_nonneg fun e he =>
      hp.isDiwalk.mem_edges (List.mem_toFinset.mp he)
  exact h1.trans (WithTop.coe_le_coe.mpr h2)

/-- Single-rooted version of `distFromSet_le_optCost`. -/
theorem dist_le_optCost {I : DSTInstance} (hI : I.toMRDSTInstance.Feasible) {t : ℕ}
    (ht : t ∈ I.terminals) :
    dist I.graph I.cost I.root t ≤ (I.optCost : WithTop ℝ) := by
  have h := distFromSet_le_optCost hI ht
  obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq (G := I.graph) (c := I.cost)
    (Finset.singleton_nonempty I.root) t
  rw [Finset.mem_singleton.mp hr] at hdeq
  rw [DSTInstance.optCost_eq_toMRDST]
  exact hdeq.symm.le.trans h

/-- Pick the cheaper non-`none` candidate edge set with respect to edge costs `c`. -/
noncomputable def pickCheaper {G : Graph} (c : Fin G.edges.length → ℝ)
    (s₁ s₂ : Option (Finset (Fin G.edges.length))) :
    Option (Finset (Fin G.edges.length)) := by
  classical
  exact match s₁, s₂ with
  | none, s₂ => s₂
  | s₁, none => s₁
  | some F₁, some F₂ => if edgeSetCost c F₁ ≤ edgeSetCost c F₂ then some F₁ else some F₂

/-- Any output of `pickCheaper` comes from one of its two inputs. -/
theorem pickCheaper_mem {G : Graph} {c : Fin G.edges.length → ℝ}
    {s₁ s₂ : Option (Finset (Fin G.edges.length))} {F : Finset (Fin G.edges.length)}
    (h : pickCheaper c s₁ s₂ = some F) :
    s₁ = some F ∨ s₂ = some F := by
  cases s₁ with
  | none => exact Or.inr h
  | some F₁ =>
    cases s₂ with
    | none => exact Or.inl h
    | some F₂ =>
      dsimp only [pickCheaper] at h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inr h

/-- If the left candidate is `some F₁`, `pickCheaper` returns `some F` with cost `≤ cost F₁`. -/
theorem pickCheaper_le_left {G : Graph} {c : Fin G.edges.length → ℝ}
    {s₁ s₂ : Option (Finset (Fin G.edges.length))} {F₁ : Finset (Fin G.edges.length)}
    (h₁ : s₁ = some F₁) :
    ∃ F, pickCheaper c s₁ s₂ = some F ∧ edgeSetCost c F ≤ edgeSetCost c F₁ := by
  subst h₁
  cases s₂ with
  | none => exact ⟨F₁, rfl, le_rfl⟩
  | some F₂ =>
    dsimp only [pickCheaper]
    split_ifs with hle
    · exact ⟨F₁, rfl, le_rfl⟩
    · exact ⟨F₂, rfl, le_of_not_ge hle⟩

/-- If the right candidate is `some F₂`, `pickCheaper` returns `some F` with cost `≤ cost F₂`. -/
theorem pickCheaper_le_right {G : Graph} {c : Fin G.edges.length → ℝ}
    {s₁ s₂ : Option (Finset (Fin G.edges.length))} {F₂ : Finset (Fin G.edges.length)}
    (h₂ : s₂ = some F₂) :
    ∃ F, pickCheaper c s₁ s₂ = some F ∧ edgeSetCost c F ≤ edgeSetCost c F₂ := by
  subst h₂
  cases s₁ with
  | none => exact ⟨F₂, rfl, le_rfl⟩
  | some F₁ =>
    dsimp only [pickCheaper]
    split_ifs with hle
    · exact ⟨F₁, rfl, hle⟩
    · exact ⟨F₂, rfl, le_rfl⟩

/-- Exact shortest-dipath solver for a single-terminal MR-DST instance (`|X| = 1`) whose unique
terminal is within distance `est` of `I.roots`. -/
noncomputable def mrdstSingleTerminalSol (I : MRDSTInstance) (est : ℕ)
    (hcard : I.terminals.card = 1)
    (hterms : ∀ t ∈ I.terminals, distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ)) :
    Finset (Fin I.graph.edges.length) := by
  classical
  have h1 : ∃ t, I.terminals = {t} := Finset.card_eq_one.mp hcard
  let t := Classical.choose h1
  have ht : t ∈ I.terminals := by rw [Classical.choose_spec h1]; exact Finset.mem_singleton_self t
  have hroot := exists_mem_distFromSet_eq (G := I.graph) (c := I.cost) I.roots_nonempty t
  let r := Classical.choose hroot
  have hdeq := (Classical.choose_spec hroot).2
  have hreach : Reachable I.graph Finset.univ r t := by
    rw [← dist_ne_top_iff_reachable (c := I.cost), ← hdeq]
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hterms t ht)
  exact (Classical.choose (exists_min_dipath_of_reachable I.cost_nonneg hreach)).toFinset

/-- `mrdstSingleTerminalSol` is always feasible and attains `I.optCost`. -/
theorem mrdstSingleTerminalSol_spec (I : MRDSTInstance) (est : ℕ)
    (hcard : I.terminals.card = 1)
    (hterms : ∀ t ∈ I.terminals, distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ)) :
    I.IsFeasible (mrdstSingleTerminalSol I est hcard hterms) ∧
      edgeSetCost I.cost (mrdstSingleTerminalSol I est hcard hterms) = I.optCost := by
  classical
  have h1 : ∃ t, I.terminals = {t} := Finset.card_eq_one.mp hcard
  let t := Classical.choose h1
  have ht_eq : I.terminals = {t} := Classical.choose_spec h1
  have ht : t ∈ I.terminals := by rw [ht_eq]; exact Finset.mem_singleton_self t
  have hroot := exists_mem_distFromSet_eq (G := I.graph) (c := I.cost) I.roots_nonempty t
  let r := Classical.choose hroot
  have hr : r ∈ I.roots := (Classical.choose_spec hroot).1
  have hdeq : distFromSet I.graph I.cost I.roots t = dist I.graph I.cost r t :=
    (Classical.choose_spec hroot).2
  have hreach : Reachable I.graph Finset.univ r t := by
    rw [← dist_ne_top_iff_reachable (c := I.cost), ← hdeq]
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hterms t ht)
  let p := Classical.choose (exists_min_dipath_of_reachable I.cost_nonneg hreach)
  have hpspec := Classical.choose_spec (exists_min_dipath_of_reachable I.cost_nonneg hreach)
  have hp : IsDipath I.graph Finset.univ r t p := hpspec.1
  have hpcost : (walkCost I.cost p : WithTop ℝ) = dist I.graph I.cost r t := hpspec.2.1
  have hsol_eq : mrdstSingleTerminalSol I est hcard hterms = p.toFinset := rfl
  have hfeas : I.IsFeasible p.toFinset := by
    rw [MRDSTInstance.isFeasible_iff]
    intro x hx
    rw [ht_eq, Finset.mem_singleton] at hx
    subst hx
    refine ⟨r, hr, Reachable.of_isDiwalk (p := p) ?_⟩
    have hgen : ∀ {u w : ℕ} {l : List (Fin I.graph.edges.length)},
        IsDiwalk I.graph Finset.univ u w l → (∀ e ∈ l, e ∈ p.toFinset) →
        IsDiwalk I.graph p.toFinset u w l := by
      intro u w l hl hle
      induction l generalizing u with
      | nil => rw [isDiwalk_nil] at hl ⊢; exact hl
      | cons e es ih =>
        rw [isDiwalk_cons] at hl ⊢
        exact ⟨hle e List.mem_cons_self, hl.2.1,
          ih hl.2.2 fun y hy => hle y (List.mem_cons_of_mem e hy)⟩
    exact hgen hp.isDiwalk fun e he => List.mem_toFinset.mpr he
  have hI : I.Feasible := I.feasible_iff_exists.mpr ⟨p.toFinset, hfeas⟩
  have hcost_le : edgeSetCost I.cost p.toFinset ≤ I.optCost := by
    rw [← hp.walkCost_eq_edgeSetCost, ← WithTop.coe_le_coe, hpcost, ← hdeq]
    exact distFromSet_le_optCost hI ht
  rw [hsol_eq]
  exact ⟨hfeas, le_antisymm hcost_le (I.optCost_le hfeas)⟩

end Papers.arxiv_2302_04747
