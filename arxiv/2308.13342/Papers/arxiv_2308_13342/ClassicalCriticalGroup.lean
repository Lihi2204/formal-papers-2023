module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Papers.arxiv_2308_13342.SkewPivot

import PaperLib.Combinatorics.Graph.Degree
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Combinatorics.Graph.Connectivity.Bond

/-!
# Fundamental Cycles, Fundamental Cocycles, and the Signed Cycle--Cocycle Matrix

Formalization of Sections 2.1, 2.3, and 5 (fundamental cycles and cocycles, the signed
cycle--cocycle matrix `M(G⃗, T)`, block Schur-complement reductions, totally unimodular graphic
representations `(I_r | B)`, and the equivalence with the reduced Laplacian cokernel; with
`classicalCriticalGroup`, loop deletion invariance, disconnected extension, Kirchhoff's
Matrix--Tree Theorem, and the spanning-tree cardinality formula continued in
`Papers.«arxiv-2308.13342».ClassicalCriticalGroupExt`) from Merino--Moffatt--Noble under standard
Lean axioms.

## Source correspondence

Corresponds to `AAM_arxiv.tex` (§2.1, §2.3, §5):
- `\label{lem:cycoplanar}`: `dotProduct_signedFundCocycleVec_signedFundCycleVec`,
  `signedFundCycleVec_apply_eq_neg_signedFundCocycleVec`,
  `mem_fundamentalCycle_iff_mem_fundamentalCocycle`,
  `signedFundCycleVec_eq_self_iff_signedFundCocycleVec_eq_neg_self`.
- `\label{prop:criel}`: `signedCycleCocycleMatrix_submatrix_sumCompl`,
  `rowCokernelSignedCycleCocycleEquivRight`, `rowCokernelSignedCycleCocycleEquivLeft`.
- `\label{thm:classicalcritgroups}`: `reducedIncidence_cotree_eq_tree_mul_block`,
  `isTotallyUnimodular_one_fromCols_fundCocycleBlock`,
  `reducedLaplacian_submatrix_eq_mul`, `rowCokernelReducedLaplacianEquivCycleCocycle`,
  `rowCokernelReducedLaplacianEquivCycleCocycle_of_loopless` (and in
  `ClassicalCriticalGroupExt`: `classicalCriticalGroupEquivCycleCocycle`,
  `classicalCriticalGroupEquivReducedLaplacian`, `classicalCriticalGroupEquivZeroSumLaplacian`,
  `classicalCriticalGroupDeleteLoopEquiv`, `classicalCriticalGroupEquivPiConnectedComponent`).
-/

public section

namespace Papers.arxiv_2308_13342

open scoped Matrix Graph

/-! ### 1. Fundamental cycles and signed incidence vectors -/

section FundamentalCycle

variable {α β : Type*} {G : Graph α β} {T : Set β}

/-- The unique path in the spanning tree `G.restrict T` joining two vertices `u, v ∈ V(G)`. -/
noncomputable def treePath (hT : T ∈ G.spanningTreeSets) {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) : (G.restrict T).Walk u v :=
  (hT.2.isTree.existsUnique_isPath (by simpa using hu) (by simpa using hv)).choose

/-- `treePath hT hu hv` is a path in `G.restrict T`. -/
theorem treePath_isPath (hT : T ∈ G.spanningTreeSets) {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) : (treePath hT hu hv).IsPath :=
  (hT.2.isTree.existsUnique_isPath (by simpa using hu) (by simpa using hv)).choose_spec.1

/-- Uniqueness of paths in `G.restrict T` as `treePath hT hu hv`. -/
theorem treePath_unique (hT : T ∈ G.spanningTreeSets) {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) {p : (G.restrict T).Walk u v} (hp : p.IsPath) :
    p = treePath hT hu hv :=
  (hT.2.isTree.existsUnique_isPath (by simpa using hu) (by simpa using hv)).choose_spec.2 p hp

/-- Reversing `treePath hT hu hv` yields `treePath hT hv hu`. -/
theorem treePath_reverse (hT : T ∈ G.spanningTreeSets) {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    (treePath hT hu hv).reverse = treePath hT hv hu :=
  treePath_unique hT hv hu ((Graph.Walk.isPath_reverse _).mpr (treePath_isPath hT hu hv))

/-- A `treePath` with identical endpoints is the empty walk. -/
@[simp]
theorem treePath_self (hT : T ∈ G.spanningTreeSets) {u : α} (hu : u ∈ V(G)) :
    treePath hT hu hu = .nil :=
  (treePath_unique hT hu hu (by simp)).symm

/-- The fundamental cycle `C(T, e)` associated to a spanning tree `T` and a non-tree edge `e`. -/
noncomputable def fundamentalCycle (G : Graph α β) {T : Set β}
    (_hT : T ∈ G.spanningTreeSets) (e : E(G)) (_he : e.1 ∉ T) : Set β :=
  G.cycleMatroid.fundCircuit e.1 T

/-- Definitional expansion of `fundamentalCycle`. -/
theorem fundamentalCycle_def (G : Graph α β) {T : Set β} (hT : T ∈ G.spanningTreeSets)
    (e : E(G)) (he : e.1 ∉ T) :
    fundamentalCycle G hT e he = G.cycleMatroid.fundCircuit e.1 T := by
  rfl

/-- `e` belongs to `fundamentalCycle G hT e he`. -/
@[simp]
theorem mem_fundamentalCycle_self (hT : T ∈ G.spanningTreeSets) (e : E(G)) (he : e.1 ∉ T) :
    e.1 ∈ fundamentalCycle G hT e he :=
  Matroid.mem_fundCircuit G.cycleMatroid e.1 T

/-- `fundamentalCycle G hT e he` is contained in `insert e.1 T`. -/
theorem fundamentalCycle_subset_insert (hT : T ∈ G.spanningTreeSets) (e : E(G)) (he : e.1 ∉ T) :
    fundamentalCycle G hT e he ⊆ insert e.1 T :=
  Matroid.fundCircuit_subset_insert G.cycleMatroid e.1 T

/-- `fundamentalCycle G hT e he` is a circuit of the graphic cycle matroid `G.cycleMatroid`. -/
theorem fundamentalCycle_isCircuit (hT : T ∈ G.spanningTreeSets) (e : E(G)) (he : e.1 ∉ T) :
    G.cycleMatroid.IsCircuit (fundamentalCycle G hT e he) :=
  (hT.2.connected.mem_spanningTreeSets_iff_isBase.mp hT).fundCircuit_isCircuit
    (by simp) he

/-- Every cycle of `G` whose edges lie in `insert e.1 T` has edge set `fundamentalCycle G hT e he`.
-/
theorem eq_fundamentalCycle_of_isCycle_subset (hT : T ∈ G.spanningTreeSets) (e : E(G))
    (he : e.1 ∉ T) {u : α} {c : G.Walk u u} (hc : c.IsCycle)
    (hsub : {f | f ∈ c.edges} ⊆ insert e.1 T) :
    {f | f ∈ c.edges} = fundamentalCycle G hT e he := by
  have hBase : G.cycleMatroid.IsBase T := hT.2.connected.mem_spanningTreeSets_iff_isBase.mp hT
  have hCirc : G.cycleMatroid.IsCircuit {f | f ∈ c.edges} := by
    have hpos : 0 < c.length :=
      Nat.pos_of_ne_zero fun hz ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp hz)
    have hu : u ∈ V(G) := c.support_subset_vertexSet_of_pos hpos u c.start_mem_support
    exact Graph.cycleMatroid_isCircuit_iff.mpr ⟨u, hu, c, hc, rfl⟩
  exact hCirc.eq_fundCircuit_of_subset hBase.indep hsub

/-- Characterization of `fundamentalCycle G hT e he` via the unique `T`-path between the ends
of `e`. -/
theorem fundamentalCycle_eq_insert_path_edges (hT : T ∈ G.spanningTreeSets) (e : E(G))
    (he : e.1 ∉ T) {x y : α} (hlink : G.IsLink e.1 x y) {p : (G.restrict T).Walk y x}
    (hp : p.IsPath) :
    fundamentalCycle G hT e he = insert e.1 {f | f ∈ p.edges} := by
  let q : G.Walk y x := p.mapLe Graph.restrict_le
  have hq : q.IsPath := (Graph.Walk.isPath_mapLe Graph.restrict_le p).mpr hp
  have heq : e.1 ∉ q.edges := fun hmem ↦ by
    rw [Graph.Walk.edges_mapLe_eq_edges] at hmem
    exact he (p.edges_subset_edgeSet hmem).2
  have hc : (Graph.Walk.cons e.1 hlink q).IsCycle :=
    (Graph.Walk.cons_isCycle_iff e.1 hlink q).mpr ⟨hq, heq⟩
  have hsub : {f | f ∈ (Graph.Walk.cons e.1 hlink q).edges} ⊆ insert e.1 T := by
    intro f hf
    simp only [Set.mem_ofPred_eq, Graph.Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact Set.mem_insert _ _
    · rw [Graph.Walk.edges_mapLe_eq_edges] at hf
      exact Set.mem_insert_of_mem _ (p.edges_subset_edgeSet hf).2
  have hedges : {f | f ∈ (Graph.Walk.cons e.1 hlink q).edges} = insert e.1 {f | f ∈ p.edges} := by
    ext f
    simp [q, Graph.Walk.edges_mapLe_eq_edges]
  exact hedges ▸ (eq_fundamentalCycle_of_isCycle_subset hT e he hc hsub).symm

/-- `fundamentalCycle G hT e he` equals `insert e.1` applied to the edge set of the unique `T`-path
from `(o.head e).1` to `(o.tail e).1`. -/
theorem fundamentalCycle_eq_insert_treePath_edges (hT : T ∈ G.spanningTreeSets)
    (o : G.Orientation) (e : E(G)) (he : e.1 ∉ T) :
    fundamentalCycle G hT e he =
      insert e.1 {f | f ∈ (treePath hT (o.head e).2 (o.tail e).2).edges} :=
  fundamentalCycle_eq_insert_path_edges hT e he (o.isLink e)
    (treePath_isPath hT (o.head e).2 (o.tail e).2)

/-- The signed edge-traversal vector of a walk `p : G.Walk u v` under orientation `o`. -/
noncomputable def walkEdgeVec (o : G.Orientation) : {u v : α} → G.Walk u v → E(G) → ℤ
  | _, _, .nil => 0
  | _, _, @Graph.Walk.cons _ _ _ u w _ f h q =>
      fun g ↦
        @ite ℤ (g.1 = f) (Classical.propDecidable _)
          (@ite ℤ ((o.tail ⟨f, h.edge_mem⟩).1 = u ∧ (o.head ⟨f, h.edge_mem⟩).1 = w)
            (Classical.propDecidable _) 1 (-1)) 0 +
          walkEdgeVec o q g

/-- Evaluation of `walkEdgeVec` on the empty walk. -/
@[simp]
theorem walkEdgeVec_nil (o : G.Orientation) (u : α) :
    walkEdgeVec o (.nil : G.Walk u u) = 0 := by
  rfl

/-- Evaluation of `walkEdgeVec` on `cons`. -/
@[simp]
theorem walkEdgeVec_cons (o : G.Orientation) {u w v : α} (f : β) (h : G.IsLink f u w)
    (q : G.Walk w v) :
    walkEdgeVec o (.cons f h q) =
      (fun g ↦
        @ite ℤ (g.1 = f) (Classical.propDecidable _)
          (@ite ℤ ((o.tail ⟨f, h.edge_mem⟩).1 = u ∧ (o.head ⟨f, h.edge_mem⟩).1 = w)
            (Classical.propDecidable _) 1 (-1)) 0) +
        walkEdgeVec o q := by
  rfl

private lemma walkEdgeVec_apply_eq_zero_of_notMem (o : G.Orientation) {u v : α} (p : G.Walk u v)
    {g : E(G)} (hg : g.1 ∉ p.edges) : walkEdgeVec o p g = 0 := by
  classical
  induction p with
  | nil => simp
  | @cons u w v f h q ih =>
    have hfg : g.1 ≠ f := fun hfe ↦ hg (by simp [hfe])
    have hgq : g.1 ∉ q.edges := fun hmem ↦ hg (by simp [hmem])
    rw [walkEdgeVec_cons, Pi.add_apply, ih hgq, add_zero]
    exact ite_eq_right_iff.mpr fun h1 ↦ (hfg h1).elim

private lemma walkEdgeVec_apply_of_trail (o : G.Orientation) {u v : α} {p : G.Walk u v}
    (hp : p.IsTrail) {g : E(G)} :
    (walkEdgeVec o p g = 1 ∨ walkEdgeVec o p g = -1) ↔ g.1 ∈ p.edges := by
  classical
  induction p with
  | nil => simp
  | @cons u w v f h q ih =>
    have htr := (Graph.Walk.isTrail_cons f h q).mp hp
    have ih' := ih htr.1
    rw [walkEdgeVec_cons, Pi.add_apply, Graph.Walk.edges_cons, List.mem_cons]
    by_cases hg : g.1 = f
    · have hgq : g.1 ∉ q.edges := hg ▸ htr.2
      rw [walkEdgeVec_apply_eq_zero_of_notMem o q hgq, add_zero, ite_eq_left_iff.mpr (by tauto)]
      refine iff_of_true ?_ (Or.inl hg)
      split_ifs <;> simp
    · rw [ite_eq_right_iff.mpr (fun h1 ↦ (hg h1).elim), zero_add, ih', or_iff_right hg]

private lemma incidenceMatrix_mulVec_walkEdgeVec [Fintype E(G)] [DecidableEq α]
    (o : G.Orientation) {u v : α} (p : G.Walk u v) (hu : u ∈ V(G)) :
    o.incidenceMatrix ℤ *ᵥ walkEdgeVec o p =
      Pi.single ⟨u, hu⟩ (1 : ℤ) - Pi.single ⟨v, p.end_mem_vertexSet hu⟩ (1 : ℤ) := by
  classical
  induction p with
  | nil => simp
  | @cons u w v f h q ih =>
    have hw : w ∈ V(G) := h.right_mem
    let f' : E(G) := ⟨f, h.edge_mem⟩
    let d : E(G) → ℤ := fun g ↦
      if g.1 = f then (if (o.tail f').1 = u ∧ (o.head f').1 = w then 1 else -1) else 0
    have hd_eq : d = if (o.tail f').1 = u ∧ (o.head f').1 = w then Pi.single f' (1 : ℤ)
        else -Pi.single f' (1 : ℤ) := by
      ext g
      dsimp [d]
      by_cases hdir : (o.tail f').1 = u ∧ (o.head f').1 = w
      · simp [hdir, Pi.single_apply, Subtype.ext_iff, f']
      · simp only [hdir, ↓reduceIte, Pi.neg_apply, Pi.single_apply, Subtype.ext_iff, f']
        split_ifs <;> rfl
    have hcol : o.incidenceMatrix ℤ *ᵥ Pi.single f' (1 : ℤ) =
        Pi.single (o.tail f') (1 : ℤ) - Pi.single (o.head f') (1 : ℤ) := by
      ext z
      simp [Matrix.mulVec, dotProduct, o.incidenceMatrix_apply, Pi.single_apply, eq_comm]
    have hstep : o.incidenceMatrix ℤ *ᵥ d =
        Pi.single ⟨u, hu⟩ (1 : ℤ) - Pi.single ⟨w, hw⟩ (1 : ℤ) := by
      rw [hd_eq]
      split_ifs with hdir
      · have ht : o.tail f' = ⟨u, hu⟩ := Subtype.ext hdir.1
        have hh : o.head f' = ⟨w, hw⟩ := Subtype.ext hdir.2
        rw [hcol, ht, hh]
      · rcases (o.isLink f').eq_and_eq_or_eq_and_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hdir ⟨h1, h2⟩).elim
        · have ht : o.tail f' = ⟨w, hw⟩ := Subtype.ext h1
          have hh : o.head f' = ⟨u, hu⟩ := Subtype.ext h2
          rw [Matrix.mulVec_neg, hcol, ht, hh, neg_sub]
    have hcons : walkEdgeVec o (.cons f h q) = d + walkEdgeVec o q := by
      ext g
      simp only [walkEdgeVec_cons, Pi.add_apply, d, f']
      split_ifs <;> rfl
    rw [hcons, Matrix.mulVec_add, hstep, ih hw]
    abel

/-- The signed incidence vector of the fundamental cycle `C(T, e)` with respect to `o`. -/
noncomputable def signedFundCycleVec (G : Graph α β) (o : G.Orientation) {T : Set β}
    (hT : T ∈ G.spanningTreeSets) (e : E(G)) (_he : e.1 ∉ T) : E(G) → ℤ :=
  fun g ↦
    @ite ℤ (g = e) (Classical.propDecidable _) 1 0 +
      walkEdgeVec o ((treePath hT (o.head e).2 (o.tail e).2).mapLe Graph.restrict_le) g

/-- Definitional expansion of `signedFundCycleVec`. -/
theorem signedFundCycleVec_def (G : Graph α β) (o : G.Orientation) {T : Set β}
    (hT : T ∈ G.spanningTreeSets) (e : E(G)) (he : e.1 ∉ T) :
    signedFundCycleVec G o hT e he =
      (fun g ↦ @ite ℤ (g = e) (Classical.propDecidable _) 1 0) +
        walkEdgeVec o ((treePath hT (o.head e).2 (o.tail e).2).mapLe Graph.restrict_le) := by
  rfl

/-- Entrywise evaluation of `signedFundCycleVec` at the defining co-tree edge `e`. -/
@[simp]
theorem signedFundCycleVec_self (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    (e : E(G)) (he : e.1 ∉ T) :
    signedFundCycleVec G o hT e he e = 1 := by
  classical
  have hep : e.1 ∉ ((treePath hT (o.head e).2 (o.tail e).2).mapLe Graph.restrict_le).edges := by
    rw [Graph.Walk.edges_mapLe_eq_edges]
    intro hmem
    exact he ((treePath hT (o.head e).2 (o.tail e).2).edges_subset_edgeSet hmem).2
  rw [signedFundCycleVec_def, Pi.add_apply, walkEdgeVec_apply_eq_zero_of_notMem o _ hep, add_zero]
  simp

/-- On co-tree edges `g ∉ T`, `signedFundCycleVec G o hT e he g` vanishes unless `g = e`. -/
theorem signedFundCycleVec_apply_of_notMem_tree (o : G.Orientation)
    (hT : T ∈ G.spanningTreeSets) (e : E(G)) (he : e.1 ∉ T) {g : E(G)} (hg : g.1 ∉ T) :
    signedFundCycleVec G o hT e he g = @ite ℤ (g = e) (Classical.propDecidable _) 1 0 := by
  have hgp : g.1 ∉ ((treePath hT (o.head e).2 (o.tail e).2).mapLe Graph.restrict_le).edges := by
    rw [Graph.Walk.edges_mapLe_eq_edges]
    intro hmem
    exact hg ((treePath hT (o.head e).2 (o.tail e).2).edges_subset_edgeSet hmem).2
  rw [signedFundCycleVec_def, Pi.add_apply, walkEdgeVec_apply_eq_zero_of_notMem o _ hgp, add_zero]

/-- Outside `fundamentalCycle G hT e he`, `signedFundCycleVec` vanishes. -/
@[simp]
theorem signedFundCycleVec_apply_of_notMem_cycle (o : G.Orientation)
    (hT : T ∈ G.spanningTreeSets) (e : E(G)) (he : e.1 ∉ T) {g : E(G)}
    (hg : g.1 ∉ fundamentalCycle G hT e he) :
    signedFundCycleVec G o hT e he g = 0 := by
  rw [fundamentalCycle_eq_insert_treePath_edges hT o e he] at hg
  have hge : g ≠ e := fun heq ↦ hg (by simp [heq])
  have hgp : g.1 ∉ ((treePath hT (o.head e).2 (o.tail e).2).mapLe Graph.restrict_le).edges := by
    rw [Graph.Walk.edges_mapLe_eq_edges]
    exact fun hmem ↦ hg (Set.mem_insert_of_mem _ hmem)
  rw [signedFundCycleVec_def, Pi.add_apply, walkEdgeVec_apply_eq_zero_of_notMem o _ hgp, add_zero]
  simp [hge]

/-- Every entry of `signedFundCycleVec G o hT e he` on `fundamentalCycle` is `1` or `-1`. -/
theorem signedFundCycleVec_apply_mem_pm_one (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    (e : E(G)) (he : e.1 ∉ T) {g : E(G)} :
    (signedFundCycleVec G o hT e he g = 1 ∨ signedFundCycleVec G o hT e he g = -1) ↔
      g.1 ∈ fundamentalCycle G hT e he := by
  rw [fundamentalCycle_eq_insert_treePath_edges hT o e he]
  by_cases hge : g = e
  · subst hge; simp
  · have hge' : g.1 ≠ e.1 := fun hval ↦ hge (Subtype.ext hval)
    have htr : ((treePath hT (o.head e).2 (o.tail e).2).mapLe Graph.restrict_le).IsTrail :=
      ((Graph.Walk.isPath_mapLe Graph.restrict_le _).mpr
        (treePath_isPath hT (o.head e).2 (o.tail e).2)).isTrail
    have h0 : (@ite ℤ (g = e) (Classical.propDecidable _) 1 0) = 0 := by simp [hge]
    rw [signedFundCycleVec_def, Pi.add_apply, h0, zero_add,
      walkEdgeVec_apply_of_trail o htr, Graph.Walk.edges_mapLe_eq_edges, Set.mem_insert_iff,
      or_iff_right hge', Set.mem_ofPred_eq]

/-- Traversal orientation criterion: `signedFundCycleVec` equals `1` on `f ∈ C(T, e) \ {e}` if
and only if `f` is traversed from `(o.tail f).1` to `(o.head f).1` along the tree path from
`(o.head e).1` to `(o.tail e).1`. -/
theorem signedFundCycleVec_eq_one_iff_path (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    (e : E(G)) (he : e.1 ∉ T) {f : E(G)} (hf : f ≠ e) :
    signedFundCycleVec G o hT e he f = 1 ↔
      ∃ (hlink : (G.restrict T).IsLink f.1 (o.tail f).1 (o.head f).1)
        (q : (G.restrict T).Walk (o.head e).1 (o.tail f).1)
        (r : (G.restrict T).Walk (o.head f).1 (o.tail e).1),
        treePath hT (o.head e).2 (o.tail e).2 = q.append (.cons f.1 hlink r) := by
  classical
  let p := treePath hT (o.head e).2 (o.tail e).2
  have hp_tr : p.IsTrail := (treePath_isPath hT (o.head e).2 (o.tail e).2).isTrail
  have hval : signedFundCycleVec G o hT e he f = walkEdgeVec o (p.mapLe Graph.restrict_le) f := by
    have h0 : (@ite ℤ (f = e) (Classical.propDecidable _) 1 0) = 0 := by simp [hf]
    rw [signedFundCycleVec_def, Pi.add_apply, h0, zero_add]
  rw [hval]
  have aux : ∀ {u v : α} (w : (G.restrict T).Walk u v), w.IsTrail →
      (walkEdgeVec o (w.mapLe Graph.restrict_le) f = 1 ↔
        ∃ (hlink : (G.restrict T).IsLink f.1 (o.tail f).1 (o.head f).1)
          (q : (G.restrict T).Walk u (o.tail f).1) (r : (G.restrict T).Walk (o.head f).1 v),
          w = q.append (.cons f.1 hlink r)) := by
    intro u v w hw
    induction w with
    | nil =>
      simp only [Graph.Walk.mapLe_nil, walkEdgeVec_nil, Pi.zero_apply, zero_ne_one, false_iff]
      rintro ⟨hlink, q, r, hnil⟩
      have hlen := congrArg Graph.Walk.length hnil
      simp only [Graph.Walk.length_nil, Graph.Walk.length_append, Graph.Walk.length_cons] at hlen
      omega
    | @cons u x v g hg q ih =>
      have htr := (Graph.Walk.isTrail_cons g hg q).mp hw
      rw [Graph.Walk.mapLe_cons, walkEdgeVec_cons, Pi.add_apply]
      by_cases hfg : g = f.1
      · subst g
        have hfq : f.1 ∉ (q.mapLe Graph.restrict_le).edges := by
          rw [Graph.Walk.edges_mapLe_eq_edges]; exact htr.2
        have hq0 : walkEdgeVec o (q.mapLe Graph.restrict_le) f = 0 :=
          walkEdgeVec_apply_eq_zero_of_notMem o _ hfq
        let f' : E(G) := ⟨f.1, (Graph.restrict_le.isLink_mono hg).edge_mem⟩
        have hfeq : f' = f := Subtype.ext rfl
        have hite : (@ite ℤ (f.1 = f.1) (Classical.propDecidable _)
            (@ite ℤ ((o.tail f').1 = u ∧ (o.head f').1 = x) (Classical.propDecidable _) 1 (-1))
            0) = @ite ℤ ((o.tail f).1 = u ∧ (o.head f).1 = x)
              (Classical.propDecidable _) 1 (-1) := by
          simp [hfeq]
        rw [hq0, add_zero, hite]
        constructor
        · intro h1
          have hcond : (o.tail f).1 = u ∧ (o.head f).1 = x := by
            split_ifs at h1 with hc
            exact hc
          rcases hcond with ⟨hu, hx⟩
          subst u x
          exact ⟨hg, .nil, q, (Graph.Walk.nil_append _).symm⟩
        · rintro ⟨hlink, q', r', hcons⟩
          cases q' with
          | nil =>
            obtain rfl := hlink.right_unique hg
            simp
          | @cons _ z _ g' hg' q'' =>
            have hc := congrArg Graph.Walk.edges hcons
            simp only [Graph.Walk.cons_append, Graph.Walk.edges_cons, Graph.Walk.edges_append,
              List.cons.injEq] at hc
            have hmem : f.1 ∈ q.edges := by
              rw [hc.2]
              simp
            exact (htr.2 hmem).elim
      · have hzero : (@ite ℤ (f.1 = g) (Classical.propDecidable _)
            (@ite ℤ ((o.tail ⟨g, (Graph.restrict_le.isLink_mono hg).edge_mem⟩).1 = u ∧
              (o.head ⟨g, (Graph.restrict_le.isLink_mono hg).edge_mem⟩).1 = x)
              (Classical.propDecidable _) 1 (-1)) 0) = 0 := by
          simp [Ne.symm hfg]
        rw [hzero, zero_add, ih htr.1]
        constructor
        · rintro ⟨hlink, q', r', rfl⟩
          exact ⟨hlink, .cons g hg q', r', (Graph.Walk.cons_append _ _ _ _).symm⟩
        · rintro ⟨hlink, q', r', hcons⟩
          cases q' with
          | nil =>
            have hc := congrArg Graph.Walk.edges hcons
            simp only [Graph.Walk.nil_append, Graph.Walk.edges_cons, List.cons.injEq] at hc
            exact (hfg hc.1).elim
          | @cons _ z _ g' hg' q'' =>
            have hc := congrArg Graph.Walk.edges hcons
            simp only [Graph.Walk.cons_append, Graph.Walk.edges_cons, List.cons.injEq] at hc
            obtain ⟨rfl, htail⟩ := hc
            obtain rfl := hg.right_unique hg'
            exact ⟨hlink, q'', r', Graph.Walk.ext_edges htail⟩
  exact aux p hp_tr

/-- For a loop edge `e`, `signedFundCycleVec G o hT e he` is supported solely on `e`. -/
theorem signedFundCycleVec_of_isLoopAt (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    (e : E(G)) (he : e.1 ∉ T) {x : α} (hloop : G.IsLoopAt e.1 x) :
    signedFundCycleVec G o hT e he = fun g ↦ @ite ℤ (g = e) (Classical.propDecidable _) 1 0 := by
  have hte : o.head e = o.tail e :=
    ((o.tail_eq_head_iff_isLoopAt e).mpr <| by
      have : x = (o.tail e).1 := by
        rcases (Graph.isLink_self_iff.mpr hloop).eq_and_eq_or_eq_and_eq (o.isLink e) with
          ⟨h, _⟩ | ⟨_, h⟩ <;> exact h
      exact this ▸ hloop).symm
  have hp_nil : (treePath hT (o.head e).2 (o.tail e).2).edges = [] := by
    have hcopy : ((treePath hT (o.head e).2 (o.tail e).2).copy rfl
        (congrArg Subtype.val hte.symm)).IsPath :=
      (Graph.Walk.isPath_copy _ _ _).mpr (treePath_isPath hT (o.head e).2 (o.tail e).2)
    simpa using Graph.Walk.edges_eq_nil.mpr (Graph.Walk.isPath_iff_nil.mp hcopy)
  ext g
  rw [signedFundCycleVec_def, Pi.add_apply, walkEdgeVec_apply_eq_zero_of_notMem, add_zero]
  rw [Graph.Walk.edges_mapLe_eq_edges, hp_nil]
  simp

/-- **Fundamental Cycle Boundary Law**: `o.incidenceMatrix ℤ *ᵥ signedFundCycleVec G o hT e he = 0`.
-/
@[simp]
theorem incidenceMatrix_mulVec_signedFundCycleVec [Fintype E(G)]
    (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) (e : E(G)) (he : e.1 ∉ T) :
    o.incidenceMatrix ℤ *ᵥ signedFundCycleVec G o hT e he = 0 := by
  classical
  have hce : o.incidenceMatrix ℤ *ᵥ Pi.single e (1 : ℤ) =
      Pi.single (o.tail e) (1 : ℤ) - Pi.single (o.head e) (1 : ℤ) := by
    ext z
    simp [Matrix.mulVec, dotProduct, o.incidenceMatrix_apply, Pi.single_apply, eq_comm]
  have hpath := incidenceMatrix_mulVec_walkEdgeVec o
    ((treePath hT (o.head e).2 (o.tail e).2).mapLe Graph.restrict_le) (o.head e).2
  have hsplit : signedFundCycleVec G o hT e he =
      Pi.single e (1 : ℤ) +
        walkEdgeVec o ((treePath hT (o.head e).2 (o.tail e).2).mapLe Graph.restrict_le) := by
    ext g
    simp [signedFundCycleVec_def, Pi.single_apply, eq_comm]
  rw [hsplit, Matrix.mulVec_add, hce, hpath]
  have h1 : (⟨(o.head e).1, (o.head e).2⟩ : V(G)) = o.head e := rfl
  have h2 : (⟨(o.tail e).1, _⟩ : V(G)) = o.tail e := rfl
  rw [h1, h2]
  abel

/-- Reduced incidence boundary law: `o.reducedIncidenceMatrix q ℤ *ᵥ signedFundCycleVec ... = 0`.
-/
@[simp]
theorem reducedIncidenceMatrix_mulVec_signedFundCycleVec [Fintype E(G)]
    (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) (q : V(G)) (e : E(G)) (he : e.1 ∉ T) :
    o.reducedIncidenceMatrix q ℤ *ᵥ signedFundCycleVec G o hT e he = 0 := by
  ext v
  have hv := congrFun (incidenceMatrix_mulVec_signedFundCycleVec o hT e he) v.1
  simpa [Matrix.mulVec, dotProduct, o.reducedIncidenceMatrix_apply] using hv

end FundamentalCycle

/-! ### 2. Fundamental cocycles and signed incidence vectors -/

section FundamentalCocycle

variable {α β : Type*} {G : Graph α β} {T : Set β}

/-- The head-side reachability component of `G.restrict T \ {f}` for a spanning-tree edge `f`. -/
def fundCocycleHeadSet (o : G.Orientation) (T : Set β) (f : E(G)) : Set α :=
  {v : α | ((G.restrict T).deleteEdges {f.1}).Reachable (o.head f).1 v}

/-- Definitional expansion of `fundCocycleHeadSet`. -/
theorem fundCocycleHeadSet_def (o : G.Orientation) (T : Set β) (f : E(G)) :
    fundCocycleHeadSet o T f =
      {v : α | ((G.restrict T).deleteEdges {f.1}).Reachable (o.head f).1 v} := by
  rfl

private lemma fundCocycleHeadSet_subset_vertexSet (o : G.Orientation) (T : Set β) (f : E(G)) :
    fundCocycleHeadSet o T f ⊆ V(G) := fun _ hv ↦ by
  simpa using (Graph.Reachable.mono Graph.deleteEdges_le hv).right_mem

private lemma head_mem_fundCocycleHeadSet (o : G.Orientation) (T : Set β) (f : E(G)) :
    (o.head f).1 ∈ fundCocycleHeadSet o T f :=
  Graph.Reachable.refl (by simp)

private lemma tree_isLink_of_mem (_hT : T ∈ G.spanningTreeSets) (o : G.Orientation)
    {f : E(G)} (hf : f.1 ∈ T) :
    (G.restrict T).IsLink f.1 (o.tail f).1 (o.head f).1 :=
  ⟨hf, o.isLink f⟩

private lemma tail_notMem_fundCocycleHeadSet (hT : T ∈ G.spanningTreeSets) (o : G.Orientation)
    {f : E(G)} (hf : f.1 ∈ T) :
    (o.tail f).1 ∉ fundCocycleHeadSet o T f := by
  have hbr := hT.2.isTree.isForest.isBridge (by simp [hf, f.2] : f.1 ∈ E(G.restrict T))
  exact fun hr ↦ (hbr.not_reachable_deleteEdges (tree_isLink_of_mem hT o hf)) hr.symm

private lemma mem_fundCocycleHeadSet_or_tail (hT : T ∈ G.spanningTreeSets) (o : G.Orientation)
    {f : E(G)} (hf : f.1 ∈ T) {v : α} (hv : v ∈ V(G)) :
    v ∈ fundCocycleHeadSet o T f ∨
      ((G.restrict T).deleteEdges {f.1}).Reachable (o.tail f).1 v := by
  have hlink := tree_isLink_of_mem hT o hf
  have hreach : (G.restrict T).Reachable (o.tail f).1 v :=
    hT.2.isTree.connected.reachable (by simp) (by simpa using hv)
  rcases hlink.reachable_iff_reachable_deleteEdges_or.mp hreach with htail | hhead
  · exact Or.inr htail
  · exact Or.inl hhead

private lemma fundCocycleHeadSet_compl_eq_tailReach (hT : T ∈ G.spanningTreeSets)
    (o : G.Orientation) {f : E(G)} (hf : f.1 ∈ T) :
    V(G) \ fundCocycleHeadSet o T f =
      {v : α | ((G.restrict T).deleteEdges {f.1}).Reachable (o.tail f).1 v} := by
  ext v
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv, hnh⟩
    exact (mem_fundCocycleHeadSet_or_tail hT o hf hv).resolve_left hnh
  · intro htail
    have hv : v ∈ V(G) := by simpa using (Graph.Reachable.mono Graph.deleteEdges_le htail).right_mem
    refine ⟨hv, fun hhead ↦ ?_⟩
    exact tail_notMem_fundCocycleHeadSet hT o hf (hhead.trans htail.symm)

/-- The fundamental cocycle `C*(T, f)` associated to a spanning tree `T` and an edge `f ∈ T`,
defined as the edge cut of `G` separating the two components of `(G.restrict T).deleteEdges {f}`.
-/
noncomputable def fundamentalCocycle (G : Graph α β) {T : Set β}
    (_hT : T ∈ G.spanningTreeSets) (f : E(G)) (_hf : f.1 ∈ T) : Set β :=
  G.edgeCut {v : α | ((G.restrict T).deleteEdges {f.1}).Reachable (Classical.choose
    (G.exists_isLink_of_mem_edgeSet f.2)) v}

/-- Characterization of `fundamentalCocycle G hT f hf` as `G.edgeCut (fundCocycleHeadSet o T f)`.
-/
theorem fundamentalCocycle_eq_edgeCut_headSet (hT : T ∈ G.spanningTreeSets)
    (o : G.Orientation) (f : E(G)) (hf : f.1 ∈ T) :
    fundamentalCocycle G hT f hf = G.edgeCut (fundCocycleHeadSet o T f) := by
  rw [fundamentalCocycle]
  let a := Classical.choose (G.exists_isLink_of_mem_edgeSet f.2)
  obtain ⟨b, hab⟩ := Classical.choose_spec (G.exists_isLink_of_mem_edgeSet f.2)
  have haV : a ∈ V(G) := hab.left_mem
  rcases mem_fundCocycleHeadSet_or_tail hT o hf haV with ha_head | ha_tail
  · have hset : {v : α | ((G.restrict T).deleteEdges {f.1}).Reachable a v} =
        fundCocycleHeadSet o T f := by
      ext v
      exact ⟨fun hav ↦ ha_head.trans hav, fun hhv ↦ ha_head.symm.trans hhv⟩
    rw [hset]
  · have hset : {v : α | ((G.restrict T).deleteEdges {f.1}).Reachable a v} =
        V(G) \ fundCocycleHeadSet o T f := by
      rw [fundCocycleHeadSet_compl_eq_tailReach hT o hf]
      ext v
      exact ⟨fun hav ↦ ha_tail.trans hav, fun htv ↦ ha_tail.symm.trans htv⟩
    rw [hset, Graph.edgeCut_vertexSet_diff]

/-- `f` belongs to `fundamentalCocycle G hT f hf`. -/
@[simp]
theorem mem_fundamentalCocycle_self (hT : T ∈ G.spanningTreeSets) (f : E(G)) (hf : f.1 ∈ T) :
    f.1 ∈ fundamentalCocycle G hT f hf := by
  let o := Graph.Orientation.ofEdgeEnds G
  rw [fundamentalCocycle_eq_edgeCut_headSet hT o f hf, (o.isLink f).mem_edgeCut_iff]
  right
  exact ⟨head_mem_fundCocycleHeadSet o T f, tail_notMem_fundCocycleHeadSet hT o hf⟩

private lemma connected_induce_reachable_set {H : Graph α β} (hHG : H ≤ G) {x₀ : α}
    (hx₀ : x₀ ∈ V(H)) :
    (G.induce {v : α | H.Reachable x₀ v}).Connected := by
  let S : Set α := {v : α | H.Reachable x₀ v}
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨x₀, Graph.Reachable.refl hx₀⟩, fun x y hx hy ↦ ?_⟩
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hx.symm.trans hy)
  clear hy
  induction p with
  | nil => exact Graph.Reachable.refl hx
  | @cons a w b e he q ih =>
    have hw : w ∈ S := hx.trans he.reachable
    have haw : (G.induce S).IsLink e a w := ⟨hHG.isLink_mono he, hx, hw⟩
    exact haw.reachable.trans (ih hw)

/-- `fundamentalCocycle G hT f hf` is a bond (minimal nonempty edge cut) of `G`. -/
theorem fundamentalCocycle_isBond (hT : T ∈ G.spanningTreeSets) (f : E(G)) (hf : f.1 ∈ T) :
    G.IsBond (fundamentalCocycle G hT f hf) := by
  let o := Graph.Orientation.ofEdgeEnds G
  rw [fundamentalCocycle_eq_edgeCut_headSet hT o f hf]
  refine (hT.2.connected.isBond_edgeCut_iff
    (fundCocycleHeadSet_subset_vertexSet o T f)).mpr ⟨?_, ?_⟩
  · exact connected_induce_reachable_set (Graph.deleteEdges_le.trans Graph.restrict_le)
      (by simp)
  · rw [fundCocycleHeadSet_compl_eq_tailReach hT o hf]
    exact connected_induce_reachable_set (Graph.deleteEdges_le.trans Graph.restrict_le)
      (by simp)

/-- `fundamentalCocycle G hT f hf` meets `T` solely at `f.1`. -/
@[simp]
theorem fundamentalCocycle_inter_tree (hT : T ∈ G.spanningTreeSets) (f : E(G)) (hf : f.1 ∈ T) :
    fundamentalCocycle G hT f hf ∩ T = {f.1} := by
  let o := Graph.Orientation.ofEdgeEnds G
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨⟨mem_fundamentalCocycle_self hT f hf, hf⟩, fun g ⟨hgC, hgT⟩ ↦ ?_⟩
  by_contra hgf
  rw [fundamentalCocycle_eq_edgeCut_headSet hT o f hf, Graph.mem_edgeCut_iff] at hgC
  obtain ⟨x, y, hxy, hx, hy⟩ := hgC
  have hlink : ((G.restrict T).deleteEdges {f.1}).IsLink g x y := by
    rw [Graph.deleteEdges_isLink, Graph.restrict_isLink]
    exact ⟨⟨hgT, hxy⟩, hgf⟩
  exact hy (hx.trans hlink.reachable)

/-- Identification of `fundamentalCocycle G hT f hf` with the cycle-matroid fundamental cocircuit.
-/
theorem fundamentalCocycle_eq_fundCocircuit (hT : T ∈ G.spanningTreeSets) (f : E(G))
    (hf : f.1 ∈ T) :
    fundamentalCocycle G hT f hf = G.cycleMatroid.fundCocircuit f.1 T := by
  have hBase : G.cycleMatroid.IsBase T := hT.2.connected.mem_spanningTreeSets_iff_isBase.mp hT
  have hDualCirc : G.cycleMatroid✶.IsCircuit (fundamentalCocycle G hT f hf) := by
    rw [← Graph.bondMatroid_def, Graph.bondMatroid_isCircuit_iff]
    exact fundamentalCocycle_isBond hT f hf
  have hsub : fundamentalCocycle G hT f hf ⊆ insert f.1 (G.cycleMatroid✶.E \ T) := by
    intro g hg
    have hgE : g ∈ G.cycleMatroid✶.E := by
      rw [← Graph.bondMatroid_def, Graph.bondMatroid_ground]
      exact (fundamentalCocycle_isBond hT f hf).subset hg
    by_cases hgT : g ∈ T
    · have hmem : g ∈ ({f.1} : Set β) :=
        (fundamentalCocycle_inter_tree hT f hf) ▸ ⟨hg, hgT⟩
      rw [Set.mem_singleton_iff.mp hmem]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hgE, hgT⟩
  exact hDualCirc.eq_fundCircuit_of_subset hBase.compl_isBase_dual.indep hsub

/-- After deleting `fundamentalCocycle G hT f hf` from `G`, reachability from `(o.head f).1`
coincides with membership in `fundCocycleHeadSet o T f`. -/
theorem reachable_deleteEdges_fundamentalCocycle_head_iff (hT : T ∈ G.spanningTreeSets)
    (o : G.Orientation) (f : E(G)) (hf : f.1 ∈ T) (v : α) :
    (G.deleteEdges (fundamentalCocycle G hT f hf)).Reachable (o.head f).1 v ↔
      v ∈ fundCocycleHeadSet o T f := by
  rw [fundamentalCocycle_eq_edgeCut_headSet hT o f hf]
  constructor
  · intro hr
    have hcut : (G.deleteEdges (G.edgeCut (fundCocycleHeadSet o T f))).edgeCut
        (fundCocycleHeadSet o T f) = ∅ := by
      rw [Graph.edgeCut_deleteEdges, Set.sdiff_self]
    exact hr.mem_of_edgeCut_eq_empty hcut (head_mem_fundCocycleHeadSet o T f)
  · intro hv
    have hle : (G.restrict T).deleteEdges {f.1} ≤
        G.deleteEdges (G.edgeCut (fundCocycleHeadSet o T f)) := by
      rw [← fundamentalCocycle_eq_edgeCut_headSet hT o f hf]
      refine ⟨by simp, fun e a b ⟨⟨heT, heab⟩, hef⟩ ↦ ⟨heab, fun heC ↦ hef ?_⟩⟩
      have hmem : e ∈ ({f.1} : Set β) := (fundamentalCocycle_inter_tree hT f hf) ▸ ⟨heC, heT⟩
      exact Set.mem_singleton_iff.mp hmem
    exact Graph.Reachable.mono hle hv

/-- After deleting `fundamentalCocycle G hT f hf` from `G`, reachability from `(o.tail f).1`
coincides on `V(G)` with non-membership in `fundCocycleHeadSet o T f`. -/
theorem reachable_deleteEdges_fundamentalCocycle_tail_iff (hT : T ∈ G.spanningTreeSets)
    (o : G.Orientation) (f : E(G)) (hf : f.1 ∈ T) {v : α} (hv : v ∈ V(G)) :
    (G.deleteEdges (fundamentalCocycle G hT f hf)).Reachable (o.tail f).1 v ↔
      v ∉ fundCocycleHeadSet o T f := by
  have hset : V(G) \ fundCocycleHeadSet o T f =
      {w : α | ((G.restrict T).deleteEdges {f.1}).Reachable (o.tail f).1 w} :=
    fundCocycleHeadSet_compl_eq_tailReach hT o hf
  rw [fundamentalCocycle_eq_edgeCut_headSet hT o f hf]
  constructor
  · intro hr hhead
    have hcut : (G.deleteEdges (G.edgeCut (fundCocycleHeadSet o T f))).edgeCut
        (V(G) \ fundCocycleHeadSet o T f) = ∅ := by
      rw [Graph.edgeCut_deleteEdges, Graph.edgeCut_vertexSet_diff, Set.sdiff_self]
    have htv : (o.tail f).1 ∈ V(G) \ fundCocycleHeadSet o T f :=
      ⟨(o.tail f).2, tail_notMem_fundCocycleHeadSet hT o hf⟩
    exact (hr.mem_of_edgeCut_eq_empty hcut htv).2 hhead
  · intro hnh
    have htail : ((G.restrict T).deleteEdges {f.1}).Reachable (o.tail f).1 v := by
      have hmem : v ∈ V(G) \ fundCocycleHeadSet o T f := ⟨hv, hnh⟩
      simpa [hset] using hmem
    have hle : (G.restrict T).deleteEdges {f.1} ≤
        G.deleteEdges (G.edgeCut (fundCocycleHeadSet o T f)) := by
      rw [← fundamentalCocycle_eq_edgeCut_headSet hT o f hf]
      refine ⟨by simp, fun e a b ⟨⟨heT, heab⟩, hef⟩ ↦ ⟨heab, fun heC ↦ hef ?_⟩⟩
      have hmem : e ∈ ({f.1} : Set β) := (fundamentalCocycle_inter_tree hT f hf) ▸ ⟨heC, heT⟩
      exact Set.mem_singleton_iff.mp hmem
    exact Graph.Reachable.mono hle htail

/-- The signed incidence vector of the fundamental cocycle `C*(T, f)` with respect to `o`. -/
noncomputable def signedFundCocycleVec (G : Graph α β) (o : G.Orientation) {T : Set β}
    (_hT : T ∈ G.spanningTreeSets) (f : E(G)) (_hf : f.1 ∈ T) : E(G) → ℤ :=
  fun i ↦
    @ite ℤ ((o.head i).1 ∈ fundCocycleHeadSet o T f) (Classical.propDecidable _) 1 0 -
      @ite ℤ ((o.tail i).1 ∈ fundCocycleHeadSet o T f) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `signedFundCocycleVec`. -/
theorem signedFundCocycleVec_def (G : Graph α β) (o : G.Orientation) {T : Set β}
    (hT : T ∈ G.spanningTreeSets) (f : E(G)) (hf : f.1 ∈ T) :
    signedFundCocycleVec G o hT f hf =
      fun i ↦
        @ite ℤ ((o.head i).1 ∈ fundCocycleHeadSet o T f) (Classical.propDecidable _) 1 0 -
          @ite ℤ ((o.tail i).1 ∈ fundCocycleHeadSet o T f) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Evaluation of `signedFundCocycleVec` at its defining tree edge `f` equals `1`. -/
@[simp]
theorem signedFundCocycleVec_self (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    (f : E(G)) (hf : f.1 ∈ T) :
    signedFundCocycleVec G o hT f hf f = 1 := by
  rw [signedFundCocycleVec_def]
  simp [head_mem_fundCocycleHeadSet o T f, tail_notMem_fundCocycleHeadSet hT o hf]

/-- On tree edges `g ∈ T`, `signedFundCocycleVec G o hT f hf g` vanishes unless `g = f`. -/
theorem signedFundCocycleVec_apply_of_mem_tree (o : G.Orientation)
    (hT : T ∈ G.spanningTreeSets) (f : E(G)) (hf : f.1 ∈ T) {g : E(G)} (hg : g.1 ∈ T) :
    signedFundCocycleVec G o hT f hf g = @ite ℤ (g = f) (Classical.propDecidable _) 1 0 := by
  by_cases hgf : g = f
  · subst hgf; simp
  · have hgf' : g.1 ≠ f.1 := fun hval ↦ hgf (Subtype.ext hval)
    have hlink : ((G.restrict T).deleteEdges {f.1}).IsLink g.1 (o.tail g).1 (o.head g).1 := by
      rw [Graph.deleteEdges_isLink, Graph.restrict_isLink]
      exact ⟨⟨hg, o.isLink g⟩, hgf'⟩
    have hiff : (o.head g).1 ∈ fundCocycleHeadSet o T f ↔
        (o.tail g).1 ∈ fundCocycleHeadSet o T f :=
      ⟨fun hh ↦ hh.trans hlink.symm.reachable, fun ht ↦ ht.trans hlink.reachable⟩
    rw [signedFundCocycleVec_def]
    by_cases hh : (o.head g).1 ∈ fundCocycleHeadSet o T f
    · simp [hgf, hh, hiff.mp hh]
    · simp [hgf, hh, mt hiff.mpr hh]

/-- Outside `fundamentalCocycle G hT f hf`, `signedFundCocycleVec` vanishes. -/
@[simp]
theorem signedFundCocycleVec_apply_of_notMem_cocycle (o : G.Orientation)
    (hT : T ∈ G.spanningTreeSets) (f : E(G)) (hf : f.1 ∈ T) {i : E(G)}
    (hi : i.1 ∉ fundamentalCocycle G hT f hf) :
    signedFundCocycleVec G o hT f hf i = 0 := by
  rw [fundamentalCocycle_eq_edgeCut_headSet hT o f hf, (o.isLink i).mem_edgeCut_iff] at hi
  push Not at hi
  rw [signedFundCocycleVec_def]
  by_cases hh : (o.head i).1 ∈ fundCocycleHeadSet o T f
  · have ht : (o.tail i).1 ∈ fundCocycleHeadSet o T f := hi.2 hh
    simp [hh, ht]
  · have ht : (o.tail i).1 ∉ fundCocycleHeadSet o T f := fun h ↦ hh (hi.1 h)
    simp [hh, ht]

/-- Characterization of `signedFundCocycleVec = 1` via membership in `fundamentalCocycle` and
the component of `(o.head f).1` in `G \ C*(T, f)`. -/
theorem signedFundCocycleVec_apply_eq_one_iff (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    (f : E(G)) (hf : f.1 ∈ T) (i : E(G)) :
    signedFundCocycleVec G o hT f hf i = 1 ↔
      i.1 ∈ fundamentalCocycle G hT f hf ∧
        (G.deleteEdges (fundamentalCocycle G hT f hf)).Reachable (o.head f).1 (o.head i).1 := by
  rw [reachable_deleteEdges_fundamentalCocycle_head_iff hT o f hf,
    fundamentalCocycle_eq_edgeCut_headSet hT o f hf, (o.isLink i).mem_edgeCut_iff,
    signedFundCocycleVec_def]
  by_cases hh : (o.head i).1 ∈ fundCocycleHeadSet o T f <;>
    by_cases ht : (o.tail i).1 ∈ fundCocycleHeadSet o T f <;>
    simp [hh, ht]

/-- Characterization of `signedFundCocycleVec = -1` via membership in `fundamentalCocycle` and
the component of `(o.tail f).1` in `G \ C*(T, f)`. -/
theorem signedFundCocycleVec_apply_eq_neg_one_iff (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    (f : E(G)) (hf : f.1 ∈ T) (i : E(G)) :
    signedFundCocycleVec G o hT f hf i = -1 ↔
      i.1 ∈ fundamentalCocycle G hT f hf ∧
        (G.deleteEdges (fundamentalCocycle G hT f hf)).Reachable (o.tail f).1 (o.head i).1 := by
  rw [reachable_deleteEdges_fundamentalCocycle_tail_iff hT o f hf (o.head i).2,
    fundamentalCocycle_eq_edgeCut_headSet hT o f hf, (o.isLink i).mem_edgeCut_iff,
    signedFundCocycleVec_def]
  by_cases hh : (o.head i).1 ∈ fundCocycleHeadSet o T f <;>
    by_cases ht : (o.tail i).1 ∈ fundCocycleHeadSet o T f <;>
    simp [hh, ht]

/-- Every entry of `signedFundCocycleVec G o hT f hf` on `fundamentalCocycle` is `1` or `-1`. -/
theorem signedFundCocycleVec_apply_mem_pm_one (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    (f : E(G)) (hf : f.1 ∈ T) {i : E(G)} :
    (signedFundCocycleVec G o hT f hf i = 1 ∨ signedFundCocycleVec G o hT f hf i = -1) ↔
      i.1 ∈ fundamentalCocycle G hT f hf := by
  rw [fundamentalCocycle_eq_edgeCut_headSet hT o f hf, (o.isLink i).mem_edgeCut_iff,
    signedFundCocycleVec_def]
  by_cases hh : (o.head i).1 ∈ fundCocycleHeadSet o T f <;>
    by_cases ht : (o.tail i).1 ∈ fundCocycleHeadSet o T f <;>
    simp [hh, ht]

/-- Coboundary identity: `signedFundCocycleVec` is a coboundary `(-χ) ᵥ* o.incidenceMatrix ℤ`. -/
theorem signedFundCocycleVec_eq_vecMul_incidenceMatrix [Fintype V(G)] (o : G.Orientation)
    (hT : T ∈ G.spanningTreeSets) (f : E(G)) (hf : f.1 ∈ T) :
    signedFundCocycleVec G o hT f hf =
      (fun v : V(G) ↦ -@ite ℤ (v.1 ∈ fundCocycleHeadSet o T f) (Classical.propDecidable _) 1 0) ᵥ*
        o.incidenceMatrix ℤ := by
  ext i
  rw [o.vecMul_incidenceMatrix_apply, signedFundCocycleVec_def]
  ring

/-- Reduced coboundary identity: for every root `q : V(G)`, `signedFundCocycleVec G o hT f hf` lies
in the row span of `o.reducedIncidenceMatrix q ℤ`. -/
theorem signedFundCocycleVec_eq_vecMul_reducedIncidenceMatrix [Fintype V(G)] [DecidableEq α]
    (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) (q : V(G)) (f : E(G)) (hf : f.1 ∈ T) :
    (fun v : {v : V(G) // v ≠ q} ↦
      @ite ℤ (q.1 ∈ fundCocycleHeadSet o T f) (Classical.propDecidable _)
        (1 - @ite ℤ (v.1.1 ∈ fundCocycleHeadSet o T f) (Classical.propDecidable _) 1 0)
        (-@ite ℤ (v.1.1 ∈ fundCocycleHeadSet o T f) (Classical.propDecidable _) 1 0)) ᵥ*
      o.reducedIncidenceMatrix q ℤ =
      signedFundCocycleVec G o hT f hf := by
  classical
  let χ : V(G) → ℤ := fun v ↦ if v.1 ∈ fundCocycleHeadSet o T f then 1 else 0
  let ψfull : V(G) → ℤ := fun v ↦ if q.1 ∈ fundCocycleHeadSet o T f then 1 - χ v else -χ v
  have hψq : ψfull q = 0 := by
    dsimp [ψfull, χ]
    split_ifs <;> ring
  have hfull : ψfull ᵥ* o.incidenceMatrix ℤ = signedFundCocycleVec G o hT f hf := by
    rw [signedFundCocycleVec_eq_vecMul_incidenceMatrix o hT f hf]
    ext i
    rw [o.vecMul_incidenceMatrix_apply, o.vecMul_incidenceMatrix_apply]
    dsimp [ψfull, χ]
    split_ifs <;> ring
  rw [← hfull]
  ext i
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), hψq, zero_mul, zero_add]
  refine Finset.sum_bij (fun (v : {v : V(G) // v ≠ q}) _ ↦ v.1)
    (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, Finset.ne_of_mem_erase hv⟩, Finset.mem_univ _, rfl⟩)
    fun v _ ↦ by rw [o.reducedIncidenceMatrix_apply]

end FundamentalCocycle

/-! ### 3. Signed cycle–cocycle matrix and orthogonality (`\label{lem:cycoplanar}`) -/

section CycleCocycleMatrix

variable {α β : Type*} {G : Graph α β} {T : Set β}

/-- The signed cycle--cocycle matrix `M(G⃗, T)` indexed by `E(G) × E(G)`: row `e` is the signed
fundamental cocycle vector when `e ∈ T` and the signed fundamental cycle vector when `e ∉ T`. -/
noncomputable def signedCycleCocycleMatrix (G : Graph α β) (o : G.Orientation) {T : Set β}
    (hT : T ∈ G.spanningTreeSets) : Matrix E(G) E(G) ℤ :=
  Matrix.of fun e j ↦
    @dite ℤ (e.1 ∈ T) (Classical.propDecidable _)
      (fun he ↦ signedFundCocycleVec G o hT e he j)
      (fun he ↦ signedFundCycleVec G o hT e he j)

/-- Definitional expansion of `signedCycleCocycleMatrix` on a tree-edge row `e ∈ T`. -/
@[simp]
theorem signedCycleCocycleMatrix_apply_mem (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    {e : E(G)} (he : e.1 ∈ T) (j : E(G)) :
    signedCycleCocycleMatrix G o hT e j = signedFundCocycleVec G o hT e he j := by
  simp [signedCycleCocycleMatrix, dite_eq_left he]

/-- Definitional expansion of `signedCycleCocycleMatrix` on a co-tree-edge row `e ∉ T`. -/
@[simp]
theorem signedCycleCocycleMatrix_apply_notMem (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    {e : E(G)} (he : e.1 ∉ T) (j : E(G)) :
    signedCycleCocycleMatrix G o hT e j = signedFundCycleVec G o hT e he j := by
  simp [signedCycleCocycleMatrix, dite_eq_right he]

/-- **Cycle--Cocycle Orthogonality**: for any tree edge `f ∈ T` and co-tree edge `e ∉ T`, their
signed fundamental cocycle and cycle vectors are orthogonal over `ℤ`. -/
theorem dotProduct_signedFundCocycleVec_signedFundCycleVec [Finite V(G)] [Fintype E(G)]
    (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) (f : E(G)) (hf : f.1 ∈ T)
    (e : E(G)) (he : e.1 ∉ T) :
    signedFundCocycleVec G o hT f hf ⬝ᵥ signedFundCycleVec G o hT e he = 0 := by
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  rw [signedFundCocycleVec_eq_vecMul_incidenceMatrix o hT f hf, ← Matrix.dotProduct_mulVec,
    incidenceMatrix_mulVec_signedFundCycleVec, dotProduct_zero]

/-- **Lemma (`\label{lem:cycoplanar}`, entrywise sign skew-symmetry)**: for `f ∈ T` and `e ∉ T`,
the `f`-entry of the fundamental cycle vector of `e` is minus the `e`-entry of the fundamental
cocycle vector of `f`. -/
theorem signedFundCycleVec_apply_eq_neg_signedFundCocycleVec [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) (f : E(G)) (hf : f.1 ∈ T)
    (e : E(G)) (he : e.1 ∉ T) :
    signedFundCycleVec G o hT e he f = -signedFundCocycleVec G o hT f hf e := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hdot := dotProduct_signedFundCocycleVec_signedFundCycleVec o hT f hf e he
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : E(G) ↦ g.1 ∈ T)]
    at hdot
  have hTsum : ∑ g ∈ Finset.univ.filter (fun g : E(G) ↦ g.1 ∈ T),
      signedFundCocycleVec G o hT f hf g * signedFundCycleVec G o hT e he g =
      signedFundCycleVec G o hT e he f := by
    rw [Finset.sum_eq_single f]
    · simp
    · intro g hg hgf
      rw [signedFundCocycleVec_apply_of_mem_tree o hT f hf (Finset.mem_filter.mp hg).2]
      simp [hgf]
    · intro hnf
      exact (hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩)).elim
  have hNsum : ∑ g ∈ Finset.univ.filter (fun g : E(G) ↦ ¬ g.1 ∈ T),
      signedFundCocycleVec G o hT f hf g * signedFundCycleVec G o hT e he g =
      signedFundCocycleVec G o hT f hf e := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro g hg hge
      rw [signedFundCycleVec_apply_of_notMem_tree o hT e he (Finset.mem_filter.mp hg).2]
      simp [hge]
    · intro hne
      exact (hne (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)).elim
  rw [hTsum, hNsum] at hdot
  omega

/-- **Lemma (`\label{lem:cycoplanar}`, support duality)**: for `f ∈ T` and `e ∉ T`,
`f ∈ C(T, e)` if and only if `e ∈ C*(T, f)`. -/
theorem mem_fundamentalCycle_iff_mem_fundamentalCocycle (hT : T ∈ G.spanningTreeSets)
    (f : E(G)) (_hf : f.1 ∈ T) (e : E(G)) (_he : e.1 ∉ T) :
    f.1 ∈ fundamentalCycle G hT e _he ↔ e.1 ∈ fundamentalCocycle G hT f _hf := by
  rw [fundamentalCycle_def, fundamentalCocycle_eq_fundCocircuit]
  have hBase := hT.2.connected.mem_spanningTreeSets_iff_isBase.mp hT
  exact hBase.mem_fundCocircuit_iff_mem_fundCircuit.symm

/-- **Lemma (`\label{lem:cycoplanar}`, sign-opposition)**: for `f ∈ T` and `e ∉ T`, `e` and `f`
have the same sign (`1`) in the fundamental cycle vector of `e` if and only if they have opposite
signs (`-1` vs `1`) in the fundamental cocycle vector of `f`. -/
theorem signedFundCycleVec_eq_self_iff_signedFundCocycleVec_eq_neg_self
    [Finite V(G)] [Finite E(G)] (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    (f : E(G)) (hf : f.1 ∈ T) (e : E(G)) (he : e.1 ∉ T) :
    signedFundCycleVec G o hT e he f = signedFundCycleVec G o hT e he e ↔
      signedFundCocycleVec G o hT f hf e = -signedFundCocycleVec G o hT f hf f := by
  rw [signedFundCycleVec_self, signedFundCocycleVec_self,
    signedFundCycleVec_apply_eq_neg_signedFundCocycleVec o hT f hf e he]
  omega

end CycleCocycleMatrix

/-! ### 4. Block form, Proposition `prop:criel`, TU representation, and `thm:classicalcritgroups`
-/

section BlockAndLaplacian

variable {α β : Type*} {G : Graph α β} {T : Set β}

/-- The `T × (E \ T)` off-diagonal block `B` of the signed cycle--cocycle matrix `M(G⃗, T)`. -/
noncomputable def fundCocycleCotreeBlock (G : Graph α β) (o : G.Orientation) {T : Set β}
    (hT : T ∈ G.spanningTreeSets) :
    Matrix {e : E(G) // e.1 ∈ T} {e : E(G) // e.1 ∉ T} ℤ :=
  Matrix.of fun f e ↦ signedFundCocycleVec G o hT f.1 f.2 e.1

/-- Definitional expansion of `fundCocycleCotreeBlock`. -/
theorem fundCocycleCotreeBlock_def (G : Graph α β) (o : G.Orientation) {T : Set β}
    (hT : T ∈ G.spanningTreeSets) :
    fundCocycleCotreeBlock G o hT =
      Matrix.of fun f e ↦ signedFundCocycleVec G o hT f.1 f.2 e.1 := by
  rfl

/-- Entrywise evaluation of `fundCocycleCotreeBlock`. -/
@[simp]
theorem fundCocycleCotreeBlock_apply (o : G.Orientation) (hT : T ∈ G.spanningTreeSets)
    (f : {e : E(G) // e.1 ∈ T}) (e : {e : E(G) // e.1 ∉ T}) :
    fundCocycleCotreeBlock G o hT f e = signedFundCocycleVec G o hT f.1 f.2 e.1 := by
  rfl

/-- Block form of `signedCycleCocycleMatrix`: under the tree / co-tree decomposition of `E(G)`,
`M(G⃗, T)` has the form `Matrix.fromBlocks 1 B (-Bᵀ) 1`. -/
theorem signedCycleCocycleMatrix_submatrix_sumCompl [Finite V(G)] [Finite E(G)]
    [DecidableEq β] [DecidablePred (· ∈ T)] (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) :
    (signedCycleCocycleMatrix G o hT).submatrix
        (Equiv.sumCompl fun e : E(G) ↦ e.1 ∈ T)
        (Equiv.sumCompl fun e : E(G) ↦ e.1 ∈ T) =
      Matrix.fromBlocks (1 : Matrix {e : E(G) // e.1 ∈ T} {e : E(G) // e.1 ∈ T} ℤ)
        (fundCocycleCotreeBlock G o hT) (-(fundCocycleCotreeBlock G o hT)ᵀ)
        (1 : Matrix {e : E(G) // e.1 ∉ T} {e : E(G) // e.1 ∉ T} ℤ) := by
  classical
  ext (i | i) (j | j)
  · simp only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inl,
      signedCycleCocycleMatrix_apply_mem o hT i.2,
      signedFundCocycleVec_apply_of_mem_tree o hT i.1 i.2 j.2, Matrix.fromBlocks_apply₁₁]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show j.1 ≠ i.1 from fun h ↦ hij (Subtype.ext h.symm)]
  · simp [signedCycleCocycleMatrix_apply_mem o hT i.2]
  · simp only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl,
      signedCycleCocycleMatrix_apply_notMem o hT i.2, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
      Matrix.transpose_apply, fundCocycleCotreeBlock_apply]
    exact signedFundCycleVec_apply_eq_neg_signedFundCocycleVec o hT j.1 j.2 i.1 i.2
  · simp only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inr,
      signedCycleCocycleMatrix_apply_notMem o hT i.2,
      signedFundCycleVec_apply_of_notMem_tree o hT i.1 i.2 j.2, Matrix.fromBlocks_apply₂₂]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show j.1 ≠ i.1 from fun h ↦ hij (Subtype.ext h.symm)]

/-- **Proposition (`\label{prop:criel}`, right reduction)**: `rowCokernel (M(G⃗, T))` is
isomorphic to `rowCokernel (Bᵀ * B + 1)`. -/
noncomputable def rowCokernelSignedCycleCocycleEquivRight [Finite V(G)] [Fintype E(G)]
    [DecidableEq β] [DecidablePred (· ∈ T)]
    (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) :
    rowCokernel (signedCycleCocycleMatrix G o hT) ≃+
      rowCokernel ((fundCocycleCotreeBlock G o hT)ᵀ * fundCocycleCotreeBlock G o hT + 1) :=
  (rowCokernelEquivSubmatrix (Equiv.sumCompl fun e : E(G) ↦ e.1 ∈ T)
    (signedCycleCocycleMatrix G o hT)).symm.trans <|
    (QuotientAddGroup.quotientAddEquivOfEq
      (by rw [signedCycleCocycleMatrix_submatrix_sumCompl o hT])).trans
      (rowCokernelSchurRight (fundCocycleCotreeBlock G o hT) 1)

/-- **Proposition (`\label{prop:criel}`, left reduction)**: `rowCokernel (M(G⃗, T))` is
isomorphic to `rowCokernel (B * Bᵀ + 1)`. -/
noncomputable def rowCokernelSignedCycleCocycleEquivLeft [Finite V(G)] [Fintype E(G)]
    [DecidableEq β] [DecidablePred (· ∈ T)]
    (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) :
    rowCokernel (signedCycleCocycleMatrix G o hT) ≃+
      rowCokernel (1 + fundCocycleCotreeBlock G o hT * (fundCocycleCotreeBlock G o hT)ᵀ) :=
  (rowCokernelEquivSubmatrix (Equiv.sumCompl fun e : E(G) ↦ e.1 ∈ T)
    (signedCycleCocycleMatrix G o hT)).symm.trans <|
    (QuotientAddGroup.quotientAddEquivOfEq
      (by rw [signedCycleCocycleMatrix_submatrix_sumCompl o hT])).trans
      (rowCokernelSchurLeft (fundCocycleCotreeBlock G o hT) 1)

private lemma exists_tree_ne_root_equiv_treeEdges [Finite V(G)] [Finite E(G)]
    (hT : T ∈ G.spanningTreeSets) (q : V(G)) :
    Nonempty ({v : V(G) // v ≠ q} ≃ {e : E(G) // e.1 ∈ T}) := by
  classical
  let TG := G.restrict T
  have _ : Finite V(TG) := by
    change Finite (↥V(G)); infer_instance
  have _ : Finite E(TG) := by
    rw [Graph.edgeSet_restrict]
    exact ((Set.toFinite E(G)).subset Set.inter_subset_left).to_subtype
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let _ : Fintype V(TG) := Fintype.ofFinite V(TG)
  let _ : Fintype E(TG) := Fintype.ofFinite E(TG)
  let q' : V(TG) := ⟨q.1, q.2⟩
  let eV : {v : V(TG) // v ≠ q'} ≃ {v : V(G) // v ≠ q} :=
    { toFun := fun v ↦ ⟨⟨v.1.1, v.1.2⟩, fun h ↦ v.2 (Subtype.ext (congrArg Subtype.val h))⟩
      invFun := fun v ↦ ⟨⟨v.1.1, v.1.2⟩, fun h ↦ v.2 (Subtype.ext (congrArg Subtype.val h))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eE : E(TG) ≃ {e : E(G) // e.1 ∈ T} :=
    { toFun := fun e ↦ ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      invFun := fun e ↦ ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card {v : V(G) // v ≠ q} = Fintype.card {e : E(G) // e.1 ∈ T} := by
    rw [← Fintype.card_congr eV, ← Fintype.card_congr eE]
    exact hT.2.isTree.card_ne_root_eq_card_edgeSet q'
  exact ⟨Fintype.equivOfCardEq hcard⟩

private lemma isUnit_det_reducedIncidence_tree [Fintype V(G)]
    [DecidableEq α] (hT : T ∈ G.spanningTreeSets)
    (o : G.Orientation) (q : V(G)) (σ : {v : V(G) // v ≠ q} ≃ {e : E(G) // e.1 ∈ T}) :
    IsUnit (((o.reducedIncidenceMatrix q ℤ).submatrix id
      (fun f : {e : E(G) // e.1 ∈ T} ↦ f.1)).submatrix id σ).det := by
  classical
  let TG := G.restrict T
  have _ : Finite V(TG) := by
    change Finite (↥V(G)); infer_instance
  let _ : Fintype V(TG) := Fintype.ofFinite V(TG)
  let q' : V(TG) := ⟨q.1, q.2⟩
  let eV : {v : V(TG) // v ≠ q'} ≃ {v : V(G) // v ≠ q} :=
    { toFun := fun v ↦ ⟨⟨v.1.1, v.1.2⟩, fun h ↦ v.2 (Subtype.ext (congrArg Subtype.val h))⟩
      invFun := fun v ↦ ⟨⟨v.1.1, v.1.2⟩, fun h ↦ v.2 (Subtype.ext (congrArg Subtype.val h))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eE : E(TG) ≃ {e : E(G) // e.1 ∈ T} :=
    { toFun := fun e ↦ ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      invFun := fun e ↦ ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let τ : {v : V(TG) // v ≠ q'} ≃ E(TG) := (eV.trans σ).trans eE.symm
  have hunit := (o.restrict hT.2.le).isUnit_det_reducedIncidenceMatrix (R := ℤ) hT.2.isTree q' τ
  have hmat : (((o.restrict hT.2.le).reducedIncidenceMatrix q' ℤ).submatrix id τ) =
      (((o.reducedIncidenceMatrix q ℤ).submatrix id
        (fun f : {e : E(G) // e.1 ∈ T} ↦ f.1)).submatrix id σ).submatrix eV eV := by
    ext v w
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Matrix.submatrix_apply, id_eq, o.reducedIncidenceMatrix_restrict_apply hT.2.le]
    rfl
  rw [hmat, Matrix.det_submatrix_equiv_self eV] at hunit
  exact hunit

/-- Factorization of the co-tree columns of `o.reducedIncidenceMatrix q ℤ`: `D_N = D_T * B`. -/
theorem reducedIncidence_cotree_eq_tree_mul_block [Finite V(G)] [Fintype E(G)]
    [DecidablePred (· ∈ T)] (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) (q : V(G)) :
    (o.reducedIncidenceMatrix q ℤ).submatrix id (fun e : {e : E(G) // e.1 ∉ T} ↦ e.1) =
      (o.reducedIncidenceMatrix q ℤ).submatrix id (fun f : {e : E(G) // e.1 ∈ T} ↦ f.1) *
        fundCocycleCotreeBlock G o hT := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  ext v e
  have hv := congrFun (reducedIncidenceMatrix_mulVec_signedFundCycleVec o hT q e.1 e.2) v
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hv
  rw [← (Equiv.sumCompl fun g : E(G) ↦ g.1 ∈ T).sum_comp] at hv
  rw [Fintype.sum_sum_type] at hv
  have hN : ∑ g : {g : E(G) // ¬ g.1 ∈ T},
      o.reducedIncidenceMatrix q ℤ v g.1 * signedFundCycleVec G o hT e.1 e.2 g.1 =
      o.reducedIncidenceMatrix q ℤ v e.1 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro g _ hge
      rw [signedFundCycleVec_apply_of_notMem_tree o hT e.1 e.2 g.2]
      have hne : g.1 ≠ e.1 := fun hval ↦ hge (Subtype.ext hval)
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ e)).elim
  have hTsum : ∑ f : {f : E(G) // f.1 ∈ T},
      o.reducedIncidenceMatrix q ℤ v f.1 * signedFundCycleVec G o hT e.1 e.2 f.1 =
      -∑ f : {f : E(G) // f.1 ∈ T},
        o.reducedIncidenceMatrix q ℤ v f.1 * fundCocycleCotreeBlock G o hT f e := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [fundCocycleCotreeBlock_apply,
      signedFundCycleVec_apply_eq_neg_signedFundCocycleVec o hT f.1 f.2 e.1 e.2]
    ring
  change (∑ a₁ : {g : E(G) // g.1 ∈ T},
      o.reducedIncidenceMatrix q ℤ v a₁.1 * signedFundCycleVec G o hT e.1 e.2 a₁.1) +
    (∑ a₂ : {g : E(G) // ¬ g.1 ∈ T},
      o.reducedIncidenceMatrix q ℤ v a₂.1 * signedFundCycleVec G o hT e.1 e.2 a₂.1) = 0 at hv
  rw [hN, hTsum] at hv
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  omega

private lemma isTotallyUnimodular_incidenceMatrix (o : G.Orientation) :
    (o.incidenceMatrix ℤ).IsTotallyUnimodular := by
  classical
  intro k
  induction k with
  | zero => intro _ _ _ _; exact ⟨1, by simp⟩
  | succ k ih =>
    intro f g hf hg
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := (o.incidenceMatrix ℤ).submatrix f g
    by_cases hzero : ∃ j : Fin (k + 1), ∀ i : Fin (k + 1), B i j = 0
    · obtain ⟨j, hj⟩ := hzero
      exact ⟨0, by simpa using (Matrix.det_eq_zero_of_column_eq_zero j hj).symm⟩
    · by_cases hone : ∃ j i : Fin (k + 1),
          (B i j = 1 ∨ B i j = -1) ∧ ∀ i' : Fin (k + 1), i' ≠ i → B i' j = 0
      · obtain ⟨j, i, hBij, hrest⟩ := hone
        rw [Matrix.det_succ_column B j, Finset.sum_eq_single i
          (fun i' _ hi' ↦ by simp [hrest i' hi']) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        have hih := ih (f ∘ i.succAbove) (g ∘ j.succAbove)
          (hf.comp i.succAbove_right_injective) (hg.comp j.succAbove_right_injective)
        have hsign : B i j ∈ Set.range (SignType.cast : SignType → ℤ) :=
          hBij.elim (fun h ↦ ⟨1, by simp [h]⟩) (fun h ↦ ⟨-1, by simp [h]⟩)
        have hpow : ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) ∈
            Set.range (SignType.cast : SignType → ℤ) :=
          (Nat.even_or_odd ((i : ℕ) + (j : ℕ))).elim
            (fun h ↦ ⟨1, by simp [h.neg_one_pow]⟩) (fun h ↦ ⟨-1, by simp [h.neg_one_pow]⟩)
        change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
        exact mul_mem (mul_mem hpow hsign) hih
      · have hcolsum : ∀ j : Fin (k + 1), ∑ i : Fin (k + 1), B i j = 0 := by
          intro j
          have hne : o.tail (g j) ≠ o.head (g j) := fun heq ↦
            hzero ⟨j, fun i ↦ o.incidenceMatrix_apply_of_tail_eq_head heq (f i)⟩
          have hmem_t : ∃ i, f i = o.tail (g j) := by
            by_contra hnt
            push Not at hnt
            by_cases hnh : ∃ i, f i = o.head (g j)
            · obtain ⟨ih, hih⟩ := hnh
              refine hone ⟨j, ih, Or.inr ?_, fun i' hi' ↦ ?_⟩
              · change o.incidenceMatrix ℤ (f ih) (g j) = -1
                rw [hih, o.incidenceMatrix_apply_head_of_ne hne]
              · exact o.incidenceMatrix_apply_of_ne (Ne.symm (hnt i'))
                  fun hh ↦ hi' (hf (hh.symm.trans hih.symm))
            · push Not at hnh
              exact hzero ⟨j, fun i ↦
                o.incidenceMatrix_apply_of_ne (Ne.symm (hnt i)) (Ne.symm (hnh i))⟩
          have hmem_h : ∃ i, f i = o.head (g j) := by
            by_contra hnh
            push Not at hnh
            obtain ⟨it, hit⟩ := hmem_t
            refine hone ⟨j, it, Or.inl ?_, fun i' hi' ↦ ?_⟩
            · change o.incidenceMatrix ℤ (f it) (g j) = 1
              rw [hit, o.incidenceMatrix_apply_tail_of_ne hne]
            · exact o.incidenceMatrix_apply_of_ne (fun ht ↦ hi' (hf (ht.symm.trans hit.symm)))
                (Ne.symm (hnh i'))
          obtain ⟨it, hit⟩ := hmem_t
          obtain ⟨ih, hih⟩ := hmem_h
          have hith : it ≠ ih := fun heq ↦ hne (hit.symm.trans (congrArg f heq |>.trans hih))
          have hrest0 : ∀ i : Fin (k + 1), i ≠ it → i ≠ ih → B i j = 0 := fun i hi1 hi2 ↦
            o.incidenceMatrix_apply_of_ne (fun ht ↦ hi1 (hf (ht.symm.trans hit.symm)))
              (fun hh ↦ hi2 (hf (hh.symm.trans hih.symm)))
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ it),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hith.symm, Finset.mem_univ ih⟩)]
          have h0 : ∑ i ∈ (Finset.univ.erase it).erase ih, B i j = 0 :=
            Finset.sum_eq_zero fun i hi ↦
              hrest0 i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
                (Finset.ne_of_mem_erase hi)
          have ht1 : B it j = 1 := by
            change o.incidenceMatrix ℤ (f it) (g j) = 1
            rw [hit, o.incidenceMatrix_apply_tail_of_ne hne]
          have hh1 : B ih j = -1 := by
            change o.incidenceMatrix ℤ (f ih) (g j) = -1
            rw [hih, o.incidenceMatrix_apply_head_of_ne hne]
          rw [h0, ht1, hh1, add_zero, add_neg_cancel]
        refine ⟨0, ?_⟩
        rw [SignType.coe_zero, eq_comm]
        apply Int.cast_injective (α := ℚ)
        change (Int.castRingHom ℚ) B.det = 0
        rw [RingHom.map_det]
        refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨fun _ ↦ (1 : ℚ), fun h ↦
          one_ne_zero (congrFun h 0), ?_⟩
        ext j
        simpa [Matrix.vecMul, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (hcolsum j)

/-- **Total Unimodularity of `(I_r | B)`**: the standard binary/cycle-matroid representation
`Matrix.fromCols 1 B` over `ℤ` is totally unimodular. -/
theorem isTotallyUnimodular_one_fromCols_fundCocycleBlock [Finite V(G)] [Finite E(G)]
    [DecidableEq β] (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) :
    (Matrix.fromCols (1 : Matrix {e : E(G) // e.1 ∈ T} {e : E(G) // e.1 ∈ T} ℤ)
      (fundCocycleCotreeBlock G o hT)).IsTotallyUnimodular := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  rw [Matrix.one_fromCols_isTotallyUnimodular_iff]
  intro k rIdx cIdx hr hc
  let B := fundCocycleCotreeBlock G o hT
  obtain ⟨q⟩ := hT.2.connected.nonempty.to_subtype
  obtain ⟨σ⟩ := exists_tree_ne_root_equiv_treeEdges hT q
  let Dq := o.reducedIncidenceMatrix q ℤ
  let D_T := Dq.submatrix id (fun f : {e : E(G) // e.1 ∈ T} ↦ f.1)
  let D_T_sq := D_T.submatrix id σ
  have hunit : IsUnit D_T_sq.det := isUnit_det_reducedIncidence_tree hT o q σ
  let hcol : {e : E(G) // e.1 ∈ T} → E(G) := fun x ↦
    if hx : ∃ i : Fin k, rIdx i = x then (cIdx hx.choose).1 else x.1
  let M : Matrix {e : E(G) // e.1 ∈ T} {e : E(G) // e.1 ∈ T} ℤ :=
    Matrix.of fun i j ↦
      if hj : ∃ a : Fin k, rIdx a = j then B i (cIdx hj.choose)
      else (1 : Matrix {e : E(G) // e.1 ∈ T} {e : E(G) // e.1 ∈ T} ℤ) i j
  have hM_mul : D_T_sq * (M.submatrix σ σ) = (Dq.submatrix id (hcol ∘ σ)) := by
    ext u v
    rw [Matrix.mul_apply, Matrix.submatrix_apply]
    change ∑ w : {v : V(G) // v ≠ q}, D_T u (σ w) * M (σ w) (σ v) = Dq u (hcol (σ v))
    rw [σ.sum_comp (fun x ↦ D_T u x * M x (σ v))]
    dsimp [M, hcol]
    split_ifs with hv
    · have hfac := congrFun (congrFun (reducedIncidence_cotree_eq_tree_mul_block o hT q) u)
        (cIdx hv.choose)
      rw [Matrix.submatrix_apply, Matrix.mul_apply] at hfac
      exact hfac.symm
    · simp only [D_T, Matrix.submatrix_apply, id_eq, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp
  let ePart : Fin k ⊕ {x : {e : E(G) // e.1 ∈ T} // x ∉ Set.range rIdx} ≃
      {e : E(G) // e.1 ∈ T} :=
    { toFun := Sum.elim rIdx Subtype.val
      invFun := fun x ↦ if hx : ∃ i : Fin k, rIdx i = x then Sum.inl hx.choose
        else Sum.inr ⟨x, fun ⟨i, hi⟩ ↦ hx ⟨i, hi⟩⟩
      left_inv := fun s ↦ by
        rcases s with i | ⟨x, hx⟩
        · dsimp only
          split_ifs with hex
          · exact congrArg Sum.inl (hr hex.choose_spec)
          · exact (hex ⟨i, rfl⟩).elim
        · dsimp only
          split_ifs with hex
          · obtain ⟨i, hi⟩ := hex
            exact (hx ⟨i, hi⟩).elim
          · rfl
      right_inv := fun x ↦ by
        dsimp only
        split_ifs with hx
        · exact hx.choose_spec
        · rfl }
  have hM_sub : M.submatrix ePart ePart =
      Matrix.fromBlocks (B.submatrix rIdx cIdx) 0
        (Matrix.of fun (x : {x : {e : E(G) // e.1 ∈ T} // x ∉ Set.range rIdx}) (j : Fin k) ↦
          B x.1 (cIdx j)) 1 := by
    ext (i | x) (j | y)
    · simp only [Matrix.submatrix_apply, ePart, Equiv.coe_fn_mk, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, M, Matrix.of_apply]
      split_ifs with hex
      · rw [hr hex.choose_spec]
      · exact (hex ⟨j, rfl⟩).elim
    · have hne : rIdx i ≠ y.1 := fun h ↦ y.2 ⟨i, h⟩
      simp only [Matrix.submatrix_apply, ePart, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M, Matrix.of_apply]
      split_ifs with hex
      · obtain ⟨a, ha⟩ := hex
        exact (y.2 ⟨a, ha⟩).elim
      · exact Matrix.one_apply_ne hne
    · simp only [Matrix.submatrix_apply, ePart, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.of_apply, M]
      split_ifs with hex
      · rw [hr hex.choose_spec]
      · exact (hex ⟨j, rfl⟩).elim
    · simp only [Matrix.submatrix_apply, ePart, Equiv.coe_fn_mk, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₂, M, Matrix.of_apply]
      split_ifs with hex
      · obtain ⟨a, ha⟩ := hex
        exact (y.2 ⟨a, ha⟩).elim
      · simp [Matrix.one_apply, Subtype.ext_iff]
  have hM_det : M.det = (B.submatrix rIdx cIdx).det := by
    rw [← Matrix.det_submatrix_equiv_self ePart M, hM_sub, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one]
  have hDq_TU : Dq.IsTotallyUnimodular := by
    rw [show Dq = (o.incidenceMatrix ℤ).submatrix Subtype.val id from
      o.reducedIncidenceMatrix_def q ℤ]
    exact (isTotallyUnimodular_incidenceMatrix o).submatrix Subtype.val id
  have hDq_mem : (Dq.submatrix id (hcol ∘ σ)).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
    let eFin := (Fintype.equivFin {v : V(G) // v ≠ q}).symm
    rw [← Matrix.det_submatrix_equiv_self eFin (Dq.submatrix id (hcol ∘ σ)),
      Matrix.submatrix_submatrix]
    exact (Matrix.isTotallyUnimodular_iff Dq).mp hDq_TU _ _ _
  have hmul_det : D_T_sq.det * (B.submatrix rIdx cIdx).det =
      (Dq.submatrix id (hcol ∘ σ)).det := by
    rw [← hM_det, ← Matrix.det_submatrix_equiv_self σ M, ← Matrix.det_mul, hM_mul]
  rcases hDq_mem with ⟨s, hs⟩
  rcases Int.isUnit_iff.mp hunit with hd | hd
  · exact ⟨s, by change _ = (B.submatrix rIdx cIdx).det; rw [hs, ← hmul_det, hd, one_mul]⟩
  · refine ⟨-s, ?_⟩
    simp only [SignType.coe_neg]
    have hneg : (s : ℤ) = -(B.submatrix rIdx cIdx).det := by
      rw [hs, ← hmul_det, hd, neg_one_mul]
    have hneg' : -(s : ℤ) = (B.submatrix rIdx cIdx).det := by omega
    exact hneg'

/-- Incidence outer product: `o.incidenceMatrix ℤ * (o.incidenceMatrix ℤ)ᵀ` equals the unweighted
multigraph Laplacian `G.weightedLaplacian (fun _ ↦ 1)`. -/
theorem incidenceMatrix_mul_transpose_eq_weightedLaplacian [Finite V(G)] [Fintype E(G)]
    (o : G.Orientation) :
    o.incidenceMatrix ℤ * (o.incidenceMatrix ℤ)ᵀ = G.weightedLaplacian (fun _ ↦ (1 : ℤ)) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  ext x y
  rw [Matrix.mul_apply]
  have hfin : E(G).Finite := Set.toFinite E(G)
  let eqE : E(G) ≃ hfin.toFinset :=
    { toFun := fun e ↦ ⟨e.1, hfin.mem_toFinset.mpr e.2⟩
      invFun := fun e ↦ ⟨e.1, hfin.mem_toFinset.mp e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  by_cases hxy : x = y
  · subst hxy
    rw [Graph.weightedLaplacian_apply_self, finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hsum : ∑ e : E(G), o.incidenceMatrix ℤ x e * (o.incidenceMatrix ℤ)ᵀ e x =
        ∑ e : E(G), if G.IsNonloopAt e.1 x.1 then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Matrix.transpose_apply]
      by_cases hnl : G.IsNonloopAt e.1 x.1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hnl).elim]
        rcases (Graph.isNonloopAt_iff_inc_not_isLoopAt.mp hnl) with ⟨hinc, hnot⟩
        have hne : o.tail e ≠ o.head e := fun heq ↦
          hnot <| by
            have h1 : x.1 = (o.tail e).1 := by
              rcases hinc.eq_or_eq_of_isLink (o.isLink e) with h | h
              · exact h
              · exact h.trans (congrArg Subtype.val heq.symm)
            exact h1 ▸ ((o.tail_eq_head_iff_isLoopAt e).mp heq)
        rcases hinc.eq_or_eq_of_isLink (o.isLink e) with ht | hh
        · have htx : o.tail e = x := Subtype.ext ht.symm
          rw [← htx, o.incidenceMatrix_apply_tail_of_ne hne]; ring
        · have hhx : o.head e = x := Subtype.ext hh.symm
          rw [← hhx, o.incidenceMatrix_apply_head_of_ne hne]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ (hnl h).elim]
        by_cases hinc : G.Inc e.1 x.1
        · have hloop : G.IsLoopAt e.1 x.1 :=
            (Graph.isLoopAt_iff_inc_not_isNonloopAt.mpr ⟨hinc, hnl⟩)
          rw [o.incidenceMatrix_apply_of_isLoopAt hloop x, mul_zero]
        · rw [o.incidenceMatrix_apply_of_not_inc hinc, mul_zero]
    rw [hsum, ← Finset.sum_coe_sort hfin.toFinset]
    exact Fintype.sum_equiv eqE _ _ fun e ↦ by simp [eqE]
  · rw [Graph.weightedLaplacian_apply_of_ne G _ hxy, finsum_mem_eq_finite_toFinset_sum _ hfin,
      ← Finset.sum_neg_distrib]
    have hsum : ∑ e : E(G), o.incidenceMatrix ℤ x e * (o.incidenceMatrix ℤ)ᵀ e y =
        ∑ e : E(G), -@ite ℤ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _) 1 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Matrix.transpose_apply]
      by_cases hlk : G.IsLink e.1 x.1 y.1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hlk).elim]
        have hne : o.tail e ≠ o.head e := fun heq ↦ by
          rcases (o.isLink e).eq_and_eq_or_eq_and_eq hlk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hxy (Subtype.ext (h1.symm.trans ((congrArg Subtype.val heq).trans h2)))
          · exact hxy (Subtype.ext (h2.symm.trans ((congrArg Subtype.val heq).symm.trans h1)))
        rcases (o.isLink e).eq_and_eq_or_eq_and_eq hlk with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have htx : o.tail e = x := Subtype.ext ht
          have hhy : o.head e = y := Subtype.ext hh
          rw [← htx, ← hhy, o.incidenceMatrix_apply_tail_of_ne hne,
            o.incidenceMatrix_apply_head_of_ne hne]
          ring
        · have hty : o.tail e = y := Subtype.ext ht
          have hhx : o.head e = x := Subtype.ext hh
          rw [← hty, ← hhx, o.incidenceMatrix_apply_tail_of_ne hne,
            o.incidenceMatrix_apply_head_of_ne hne]
          ring
      · rw [ite_eq_right_iff.mpr fun h ↦ (hlk h).elim, neg_zero]
        have hboth : ¬ ((o.tail e = x ∧ o.head e = y) ∨ (o.tail e = y ∧ o.head e = x)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hlk (o.isLink e)
          · exact hlk (o.isLink e).symm
        by_cases hxt : o.tail e = x
        · have hyh : o.head e ≠ y := fun h ↦ hboth (Or.inl ⟨hxt, h⟩)
          have hyt : o.tail e ≠ y := fun h ↦ hxy (hxt.symm.trans h)
          rw [o.incidenceMatrix_apply_of_ne hyt hyh, mul_zero]
        · by_cases hxh : o.head e = x
          · have hyt : o.tail e ≠ y := fun h ↦ hboth (Or.inr ⟨h, hxh⟩)
            have hyh : o.head e ≠ y := fun h ↦ hxy (hxh.symm.trans h)
            rw [o.incidenceMatrix_apply_of_ne hyt hyh, mul_zero]
          · rw [o.incidenceMatrix_apply_of_ne hxt hxh, zero_mul]
    rw [hsum, ← Finset.sum_coe_sort hfin.toFinset]
    exact Fintype.sum_equiv eqE _ _ fun e ↦ by simp [eqE]

/-- Reduced incidence outer product:
`o.reducedIncidenceMatrix q ℤ * (o.reducedIncidenceMatrix q ℤ)ᵀ` equals
`G.reducedLaplacian (fun _ ↦ 1) q`. -/
theorem reducedIncidenceMatrix_mul_transpose_eq_reducedLaplacian [Finite V(G)] [Fintype E(G)]
    (o : G.Orientation) (q : V(G)) :
    o.reducedIncidenceMatrix q ℤ * (o.reducedIncidenceMatrix q ℤ)ᵀ =
      G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q := by
  ext x y
  have hxy := congrFun (congrFun (incidenceMatrix_mul_transpose_eq_weightedLaplacian o) x.1) y.1
  simpa [Matrix.mul_apply, o.reducedIncidenceMatrix_apply, Graph.reducedLaplacian_apply] using hxy

/-- Factorization of the reindexed reduced Laplacian:
`(G.reducedLaplacian 1 q).submatrix σ.symm σ.symm = D_T_sq * (1 + B * Bᵀ) * D_T_sqᵀ`. -/
theorem reducedLaplacian_submatrix_eq_mul [Finite V(G)] [Fintype E(G)]
    [DecidableEq β] [DecidablePred (· ∈ T)]
    (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) (q : V(G))
    (σ : {v : V(G) // v ≠ q} ≃ {e : E(G) // e.1 ∈ T}) :
    let D_T := (o.reducedIncidenceMatrix q ℤ).submatrix id (fun f : {e : E(G) // e.1 ∈ T} ↦ f.1)
    let D_T_sq := D_T.submatrix σ.symm id
    let B := fundCocycleCotreeBlock G o hT
    (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q).submatrix σ.symm σ.symm =
      D_T_sq * (1 + B * Bᵀ) * D_T_sqᵀ := by
  classical
  intro D_T D_T_sq B
  let Dq := o.reducedIncidenceMatrix q ℤ
  let D_N := Dq.submatrix id (fun e : {e : E(G) // e.1 ∉ T} ↦ e.1)
  have hDq_part : Dq.submatrix id (Equiv.sumCompl fun e : E(G) ↦ e.1 ∈ T) =
      Matrix.fromCols D_T D_N := by ext v (f | e) <;> rfl
  have hL : Dq * Dqᵀ = D_T * D_Tᵀ + D_N * D_Nᵀ := by
    have hmul : Dq * Dqᵀ = (Dq.submatrix id (Equiv.sumCompl fun e : E(G) ↦ e.1 ∈ T)) *
        (Dq.submatrix id (Equiv.sumCompl fun e : E(G) ↦ e.1 ∈ T))ᵀ := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact ((Equiv.sumCompl fun e : E(G) ↦ e.1 ∈ T).sum_comp
        (fun e ↦ Dq u e * Dq v e)).symm
    rw [hmul, hDq_part, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hDN : D_N = D_T * B := reducedIncidence_cotree_eq_tree_mul_block o hT q
  rw [← reducedIncidenceMatrix_mul_transpose_eq_reducedLaplacian o q, hL, hDN]
  have hfact : D_T * D_Tᵀ + D_T * B * (D_T * B)ᵀ = D_T * (1 + B * Bᵀ) * D_Tᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  rw [hfact]
  ext f g
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, D_T_sq, id_eq]

/-- **Theorem (`\label{thm:classicalcritgroups}`)**: for any connected finite multigraph `G`,
orientation `o`, spanning tree `T`, and vertex `q`,
`rowCokernel (G.reducedLaplacian 1 q) ≃+ rowCokernel (signedCycleCocycleMatrix G o hT)`. -/
noncomputable def rowCokernelReducedLaplacianEquivCycleCocycle [Fintype V(G)] [Fintype E(G)]
    [DecidableEq α] (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) (q : V(G)) :
    rowCokernel (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q) ≃+
      rowCokernel (signedCycleCocycleMatrix G o hT) := by
  classical
  let σ := (exists_tree_ne_root_equiv_treeEdges hT q).some
  let D_T := (o.reducedIncidenceMatrix q ℤ).submatrix id (fun f : {e : E(G) // e.1 ∈ T} ↦ f.1)
  let D_T_sq := D_T.submatrix σ.symm id
  have hunit : IsUnit D_T_sq.det := by
    have h0 := isUnit_det_reducedIncidence_tree hT o q σ
    have hsub : D_T_sq.submatrix σ σ = D_T.submatrix id σ := by ext x y; simp [D_T_sq]
    rwa [← Matrix.det_submatrix_equiv_self σ D_T_sq, hsub]
  have hunitT : IsUnit D_T_sqᵀ.det := by simpa using hunit
  have heq := reducedLaplacian_submatrix_eq_mul o hT q σ
  refine (rowCokernelEquivSubmatrix σ.symm (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q)).symm.trans ?_
  refine (QuotientAddGroup.quotientAddEquivOfEq (by rw [heq])).trans ?_
  refine (rowCokernelEquivOfUnitMul hunit hunitT).trans
    (rowCokernelSignedCycleCocycleEquivLeft o hT).symm

/-- Loopless specialization matching Theorem `\label{thm:classicalcritgroups}` verbatim. -/
@[nolint unusedArguments]
noncomputable def rowCokernelReducedLaplacianEquivCycleCocycle_of_loopless
    [Fintype V(G)] [Fintype E(G)] [DecidableEq α] [G.Loopless]
    (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) (q : V(G)) :
    rowCokernel (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q) ≃+
      rowCokernel (signedCycleCocycleMatrix G o hT) :=
  rowCokernelReducedLaplacianEquivCycleCocycle o hT q

end BlockAndLaplacian

end Papers.arxiv_2308_13342
