module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import Papers.arxiv_2308_10600.ExplicitAlgorithm
public import Papers.arxiv_2308_10600.ForestPathPartition

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.ForbiddenClique

/-!
# Shared Polynomial-Time Kernelization Primitives for `BRAC`

Provides the shared polynomial-time routines used by the feedback-edge, vertex-cover, and
neighborhood-diversity kernels of Sections 4–6 of arXiv:2308.10600:

* `twoCoreList`: polynomial-time iterated degree-`≤ 1` pruning matching `twoCoreVerts G.induced`
  exactly (`mem_twoCoreList_iff`, `twoCoreList_polyTime`).
* `rebuildKernelInstance`: canonical relabeling of an induced vertex list `kept` onto
  `0, ..., kept.length - 1` with edge-cap preservation and budget clamping `min (3 * m') b`,
  satisfying `rebuildKernelInstance_polyTime`, `rebuildKernelInstance_mem_iff`,
  `numEdges_rebuildKernelInstance`, and the quadratic encoding bound
  `length_encBRAC_rebuildKernelInstance_le`.
* `noInstanceBRAC`: constant-size no-instance `(K_6, 0, 0)` with `noInstanceBRAC ∉ BRAC`.

## Main definitions

* `peelStep`, `twoCoreList`: polynomial-time 2-core computation.
* `kernelEdges`, `rebuildKernelInstance`: canonical induced-subgraph instance builder.
* `noInstanceBRAC`: constant-size `K_6` no-instance.

## Main results

* `twoCoreList_polyTime`, `mem_twoCoreList_iff`, `hasBRACDrawing_twoCoreList_iff`.
* `rebuildKernelInstance_polyTime`, `rebuildKernelInstance_mem_iff`,
  `numEdges_rebuildKernelInstance`, `length_encBRAC_rebuildKernelInstance_le`.
* `not_mem_BRAC_noInstanceBRAC`.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Complexity Cslib.Polygonal Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### 1. Polynomial-Time 2-Core Pruning (`twoCoreList`) -/

/-- One round of executable 2-core pruning on a vertex list `cur`. -/
@[expose] def peelStep (G : Cslib.Complexity.Graph) (cur : List ℕ) : List ℕ :=
  cur.filter fun u => decide (2 ≤ cur.countP (G.adjBool u))

/-- Iterated executable 2-core vertex list of `G`. -/
@[expose] def twoCoreList (G : Cslib.Complexity.Graph) : List ℕ :=
  (List.range G.distinctVertices.length).foldl (fun cur _ => peelStep G cur) G.distinctVertices

private theorem peelStep_sublist (G : Cslib.Complexity.Graph) (cur : List ℕ) :
    (peelStep G cur).Sublist cur :=
  List.filter_sublist

/-- `peelStep` is computable in polynomial time. -/
theorem peelStep_polyTime :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => peelStep p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold peelStep
  polytime

/-- `twoCoreList` is computable in polynomial time. -/
@[fun_prop]
theorem twoCoreList_polyTime {γ : Type} {enc : γ ↪ List Bool} {G : γ → Cslib.Complexity.Graph}
    (hG : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun x => twoCoreList (G x)) enc (encList encNat) := by
  unfold twoCoreList
  have hdv : ComputableInPolyTime (fun x => (G x).distinctVertices) enc (encList encNat) := by
    polytime
  have hstep : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => peelStep p.1.1 p.1.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) :=
    peelStep_polyTime.comp (ComputableInPolyTime.fst _ _)
  have hfold := foldlWith_spec
    (par := G) (list := fun x => List.range (G x).distinctVertices.length)
    (init := fun x => (G x).distinctVertices)
    (step := fun g cur _ => peelStep g cur)
    hG (by polytime) hdv hstep
    (invariant := fun x _ cur => cur.Sublist (G x).distinctVertices)
    (fun _ => List.Sublist.refl _)
    (fun x _ cur _ _ hsub => (peelStep_sublist (G x) cur).trans hsub)
    (size := fun x => (encList encNat (G x).distinctVertices).length)
    hdv.polyBounded_length
    (fun x _ cur _ hsub => length_encList_sublist encNat hsub)
  exact hfold.1

private theorem peelStep_iterate_spec (G : Cslib.Complexity.Graph) (k : ℕ) :
    let L := (List.range k).foldl (fun cur _ => peelStep G cur) G.distinctVertices
    L.Nodup ∧ (∀ u ∈ L, u ∈ G.vertices) ∧
      ∀ u : {v // v ∈ G.vertices},
        u.1 ∈ L ↔ u ∈ (twoCoreStep G.induced)^[k] Finset.univ := by
  induction k with
  | zero =>
    refine ⟨G.nodup_distinctVertices, fun u hu => Graph.mem_distinctVertices.mp hu, fun u => ?_⟩
    simp [Graph.mem_distinctVertices, u.2]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Function.iterate_succ_apply']
    set L := (List.range k).foldl (fun cur _ => peelStep G cur) G.distinctVertices
    rcases ih with ⟨hnd, hsub, hmem⟩
    refine ⟨hnd.filter _, fun u hu => hsub u ((peelStep_sublist G L).subset hu), fun u => ?_⟩
    have hcnt : L.countP (G.adjBool u.1) =
        (((twoCoreStep G.induced)^[k] Finset.univ).filter (G.induced.Adj u)).card := by
      rw [List.countP_eq_length_filter]
      have hndf : (L.filter (G.adjBool u.1)).Nodup := hnd.filter _
      rw [← List.toFinset_card_of_nodup hndf]
      refine Finset.card_bij
        (fun w hw => ⟨w, hsub w (List.mem_of_mem_filter (List.mem_toFinset.mp hw))⟩)
        (fun w hw => by
          have hw' := List.mem_filter.mp (List.mem_toFinset.mp hw)
          refine Finset.mem_filter.mpr ⟨(hmem ⟨w, hsub w hw'.1⟩).mp hw'.1, ?_⟩
          exact (Graph.adjBool_eq_true_iff G _ _).mp hw'.2)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun w hw => by
          have hw' := Finset.mem_filter.mp hw
          refine ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨(hmem w).mpr hw'.1, (Graph.adjBool_eq_true_iff G _ _).mpr hw'.2⟩), Subtype.eta w w.2⟩)
    rw [mem_twoCoreStep_iff]
    simp only [peelStep, List.mem_filter, decide_eq_true_eq]
    rw [hmem u, hcnt]

/-- `twoCoreList G` has no duplicate vertices. -/
theorem nodup_twoCoreList (G : Cslib.Complexity.Graph) : (twoCoreList G).Nodup :=
  (peelStep_iterate_spec G G.distinctVertices.length).1

/-- Every vertex in `twoCoreList G` is a declared vertex of `G`. -/
theorem mem_twoCoreList_subset_vertices (G : Cslib.Complexity.Graph) {u : ℕ}
    (hu : u ∈ twoCoreList G) : u ∈ G.vertices :=
  (peelStep_iterate_spec G G.distinctVertices.length).2.1 u hu

/-- `twoCoreList G` agrees identically with `twoCoreVerts G.induced`. -/
theorem mem_twoCoreList_iff (G : Cslib.Complexity.Graph) (u : {v // v ∈ G.vertices}) :
    u.1 ∈ twoCoreList G ↔ u ∈ twoCoreVerts G.induced := by
  have hcard : G.distinctVertices.length = Fintype.card {v // v ∈ G.vertices} := by
    rw [Graph.length_distinctVertices]
    refine Finset.card_bij (fun v hv => ⟨v, List.mem_toFinset.mp hv⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun v _ => ⟨v.1, List.mem_toFinset.mpr v.2, Subtype.eta v v.2⟩)
  rw [twoCoreVerts_eq_iterate, ← hcard]
  exact (peelStep_iterate_spec G G.distinctVertices.length).2.2 u

/-- Passing to the induced subgraph on `twoCoreList inst.graph` preserves `BRAC` membership. -/
theorem hasBRACDrawing_twoCoreList_iff (inst : BRACInstance) :
    HasBRACDrawing (inst.graph.induced.induce {v | v.1 ∈ twoCoreList inst.graph})
        inst.b (fun e => inst.betaFn (Sym2.map Subtype.val e)) ↔
      inst ∈ BRAC := by
  have hset : ({v : {w // w ∈ inst.graph.vertices} | v.1 ∈ twoCoreList inst.graph} :
      Set {w // w ∈ inst.graph.vertices}) = (twoCoreVerts inst.graph.induced : Set _) := by
    ext v; exact mem_twoCoreList_iff inst.graph v
  rw [mem_BRAC_iff, hset]
  exact hasBRACDrawing_twoCore_iff

/-! ### 2. Canonical Induced-Subgraph Instance Builder (`rebuildKernelInstance`) -/

/-- Canonical ordered edge list `(i, j)` (`i < j`) induced by `G` on vertex list `kept`. -/
@[expose] def kernelEdges (G : Cslib.Complexity.Graph) (kept : List ℕ) : List (ℕ × ℕ) :=
  (List.range kept.length).flatMap fun i =>
    ((List.range kept.length).filter fun j =>
      decide (i < j) && G.adjBool (kept.getD i 0) (kept.getD j 0)).map fun j => (i, j)

/-- Canonical `BRACInstance` on `0, ..., kept.length - 1` induced by `kept`, with budget clamped
to `min (3 * |E'|) inst.b` and explicit per-edge capacities copied from `inst.edgeCaps`. -/
@[expose] def rebuildKernelInstance (inst : BRACInstance) (kept : List ℕ) : BRACInstance :=
  let es := kernelEdges inst.graph kept
  let caps := es.map fun e =>
    (e, edgeCapLookup inst.edgeCaps (kept.getD e.1 0) (kept.getD e.2 0))
  { graph := { vertices := List.range kept.length, edges := es }
    b := min (3 * es.length) inst.b
    edgeCaps := caps }

/-- Membership characterization for `kernelEdges G kept`. -/
theorem mem_kernelEdges_iff (G : Cslib.Complexity.Graph) (kept : List ℕ) (i j : ℕ) :
    (i, j) ∈ kernelEdges G kept ↔
      i < j ∧ j < kept.length ∧ G.toSimpleGraph.Adj (kept.getD i 0) (kept.getD j 0) := by
  simp only [kernelEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨i', _, j', ⟨hj', hij', hadj⟩, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact ⟨hij', hj', hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨i, lt_trans hij hj, j, ⟨hj, hij, hadj⟩, rfl⟩

/-- `kernelEdges G kept` has no duplicate pairs. -/
theorem nodup_kernelEdges (G : Cslib.Complexity.Graph) (kept : List ℕ) :
    (kernelEdges G kept).Nodup := by
  unfold kernelEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2, ?_⟩
  exact List.nodup_range.imp fun {i j} hij => by
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact hij (Prod.mk.inj h2).1.symm

section KernelEdgesPolyTime

attribute [local fun_prop] listGetD_comp edgeCapLookup_polyTime

/-- `kernelEdges` is computable in polynomial time (with unary indices). -/
theorem kernelEdges_unary_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {kept : γ → List ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hkept : ComputableInPolyTime kept enc (encList encNat)) :
    ComputableInPolyTime (fun x => kernelEdges (G x) (kept x)) enc
      (encList (encPair encUnary encUnary)) := by
  unfold kernelEdges
  refine flatMapWithInput (by polytime) ?_
  have hfilt : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (List.range (kept p.1).length).filter fun j =>
          decide (p.2 < j) && (G p.1).adjBool ((kept p.1).getD p.2 0) ((kept p.1).getD j 0))
      (encPair enc encUnary) (encList encUnary) := by
    polytime
  exact mapWithInput hfilt (by polytime)

/-- `rebuildKernelInstance` is computable in polynomial time. -/
@[fun_prop]
theorem rebuildKernelInstance_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → BRACInstance} {kept : γ → List ℕ}
    (hf : ComputableInPolyTime f enc encBRAC)
    (hkept : ComputableInPolyTime kept enc (encList encNat)) :
    ComputableInPolyTime (fun x => rebuildKernelInstance (f x) (kept x)) enc encBRAC := by
  unfold rebuildKernelInstance
  have hes_u := kernelEdges_unary_polyTime (encBRAC_graph_polyTime hf) hkept
  have hV : ComputableInPolyTime (fun x => List.range (kept x).length) enc (encList encNat) := by
    have hr : ComputableInPolyTime (fun x => List.range (kept x).length)
        enc (encList encUnary) := by
      polytime
    simpa only [Function.comp_def, List.map_id'] using (map unary_to_binary).comp hr
  have hpair_u2b : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, p.2))
      (encPair encUnary encUnary) (encPair encNat encNat) :=
    (unary_to_binary.comp (ComputableInPolyTime.fst _ _)).prod
      (unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  have hes_b : ComputableInPolyTime (fun x => kernelEdges (f x).graph (kept x)) enc
      (encList (encPair encNat encNat)) :=
    ((map hpair_u2b).comp hes_u).of_enc_eq fun x => by
      congr 1; exact (List.map_id _).symm
  have hgraph : ComputableInPolyTime
      (fun x => ({ vertices := List.range (kept x).length
                   edges := kernelEdges (f x).graph (kept x) } : Cslib.Complexity.Graph))
      enc encGraph :=
    encGraph_mk_polyTime hV hes_b
  have hb : ComputableInPolyTime
      (fun x => min (3 * (kernelEdges (f x).graph (kept x)).length) (f x).b) enc encNat :=
    unary_to_binary.comp
      (binary_min_unary' (by polytime) (encBRAC_b_polyTime hf))
  have hcaps : ComputableInPolyTime
      (fun x => (kernelEdges (f x).graph (kept x)).map fun e =>
        (e, edgeCapLookup (f x).edgeCaps ((kept x).getD e.1 0) ((kept x).getD e.2 0)))
      enc (encList (encPair (encPair encNat encNat) encNat)) := by
    refine mapWithInput hes_u ?_
    have he_b : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => q.2)
        (encPair enc (encPair encUnary encUnary)) (encPair encNat encNat) :=
      hpair_u2b.comp (ComputableInPolyTime.snd _ _)
    have hcap_u : ComputableInPolyTime
        (fun q : γ × (ℕ × ℕ) =>
          edgeCapLookup (f q.1).edgeCaps ((kept q.1).getD q.2.1 0) ((kept q.1).getD q.2.2 0))
        (encPair enc (encPair encUnary encUnary)) encUnary := by
      polytime
    exact he_b.prod (unary_to_binary.comp hcap_u)
  exact encBRAC_mk_polyTime hgraph hb hcaps

end KernelEdgesPolyTime

/-- Canonical graph isomorphism between `(rebuildKernelInstance inst kept).graph.induced` and
`inst.graph.induced.induce {v | v.1 ∈ kept}`. -/
noncomputable def rebuildKernelIso (inst : BRACInstance) {kept : List ℕ}
    (hnd : kept.Nodup) (hsub : ∀ u ∈ kept, u ∈ inst.graph.vertices) :
    (rebuildKernelInstance inst kept).graph.induced ≃g
      inst.graph.induced.induce {v | v.1 ∈ kept} := by
  classical
  let toFun : {v // v ∈ (rebuildKernelInstance inst kept).graph.vertices} →
      {v : {w // w ∈ inst.graph.vertices} // v.1 ∈ kept} := fun x =>
    have hx : x.1 < kept.length := by
      simpa [rebuildKernelInstance] using x.2
    ⟨⟨kept[x.1], hsub _ (List.getElem_mem hx)⟩, List.getElem_mem hx⟩
  let invFun : {v : {w // w ∈ inst.graph.vertices} // v.1 ∈ kept} →
      {v // v ∈ (rebuildKernelInstance inst kept).graph.vertices} := fun y =>
    ⟨kept.idxOf y.1.1, by
      simpa [rebuildKernelInstance] using List.idxOf_lt_length_of_mem y.2⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        have hx : x.1 < kept.length := by simpa [rebuildKernelInstance] using x.2
        apply Subtype.ext
        exact List.Nodup.idxOf_getElem hnd x.1 hx
      right_inv := fun y => by
        apply Subtype.ext; apply Subtype.ext
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem y.2)
      map_rel_iff' := by
        intro a b
        have ha : a.1 < kept.length := by simpa [rebuildKernelInstance] using a.2
        have hb : b.1 < kept.length := by simpa [rebuildKernelInstance] using b.2
        change inst.graph.toSimpleGraph.Adj kept[a.1] kept[b.1] ↔
          (rebuildKernelInstance inst kept).graph.toSimpleGraph.Adj a.1 b.1
        rw [Graph.toSimpleGraph_adj]
        change inst.graph.toSimpleGraph.Adj kept[a.1] kept[b.1] ↔
          a.1 ≠ b.1 ∧
            ((a.1, b.1) ∈ kernelEdges inst.graph kept ∨ (b.1, a.1) ∈ kernelEdges inst.graph kept)
        rw [mem_kernelEdges_iff, mem_kernelEdges_iff, List.getD_eq_getElem kept 0 ha,
          List.getD_eq_getElem kept 0 hb]
        constructor
        · intro hadj
          have hne : a.1 ≠ b.1 := fun h => hadj.ne (by simp [h])
          refine ⟨hne, ?_⟩
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · exact Or.inl ⟨hlt, hb, hadj⟩
          · exact Or.inr ⟨hlt, ha, hadj.symm⟩
        · rintro ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
          · exact h
          · exact h.symm }

/-- Exact `BRAC` equivalence for `rebuildKernelInstance` on any duplicate-free subset `kept`. -/
theorem rebuildKernelInstance_mem_iff (inst : BRACInstance) {kept : List ℕ}
    (hnd : kept.Nodup) (hsub : ∀ u ∈ kept, u ∈ inst.graph.vertices) :
    rebuildKernelInstance inst kept ∈ BRAC ↔
      HasBRACDrawing (inst.graph.induced.induce {v | v.1 ∈ kept}) inst.b
        (fun e => inst.betaFn (Sym2.map Subtype.val e)) := by
  classical
  let K := rebuildKernelInstance inst kept
  let iso := rebuildKernelIso inst hnd hsub
  have hedge_card : K.graph.induced.edgeFinset.card = (kernelEdges inst.graph kept).length := by
    have hndE := nodup_kernelEdges inst.graph kept
    rw [← List.toFinset_card_of_nodup hndE]
    symm
    refine Finset.card_bij
      (fun p hp =>
        let hp' := (mem_kernelEdges_iff inst.graph kept p.1 p.2).mp (List.mem_toFinset.mp hp)
        s((⟨p.1, by simpa [K, rebuildKernelInstance] using lt_trans hp'.1 hp'.2.1⟩ :
            {v // v ∈ K.graph.vertices}),
          ⟨p.2, by simpa [K, rebuildKernelInstance] using hp'.2.1⟩))
      (fun p hp => by
        have hp' := (mem_kernelEdges_iff inst.graph kept p.1 p.2).mp (List.mem_toFinset.mp hp)
        refine SimpleGraph.mem_edgeFinset.mpr (Graph.toSimpleGraph_adj.mpr
          ⟨Nat.ne_of_lt hp'.1, Or.inl (List.mem_toFinset.mp hp)⟩))
      (fun p1 hp1 p2 hp2 heq => by
        have h1 := (mem_kernelEdges_iff inst.graph kept p1.1 p1.2).mp (List.mem_toFinset.mp hp1)
        have h2 := (mem_kernelEdges_iff inst.graph kept p2.1 p2.2).mp (List.mem_toFinset.mp hp2)
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
        · have hfst := congrArg Subtype.val ha
          have hsnd := congrArg Subtype.val hb
          dsimp only at hfst hsnd; omega)
      (fun e he => by
        induction e using Sym2.ind with | _ u v =>
        have hadj := Graph.toSimpleGraph_adj.mp (SimpleGraph.mem_edgeFinset.mp he)
        rcases hadj.2 with h | h
        · exact ⟨(u.1, v.1), List.mem_toFinset.mpr h, rfl⟩
        · exact ⟨(v.1, u.1), List.mem_toFinset.mpr h, Sym2.eq_swap⟩)
  have hβ_agree : ∀ e ∈ K.graph.induced.edgeSet,
      K.betaFn e = inst.betaFn (Sym2.map Subtype.val (Sym2.map iso e)) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have hu : u.1 < kept.length := by simpa [K, rebuildKernelInstance] using u.2
    have hv : v.1 < kept.length := by simpa [K, rebuildKernelInstance] using v.2
    have hadj := Graph.toSimpleGraph_adj.mp he
    apply Fin.ext
    have hmap : Sym2.map Subtype.val (Sym2.map iso s(u, v)) = s((iso u).1, (iso v).1) := rfl
    rw [hmap, BRACInstance.betaFn_mk, BRACInstance.betaFn_mk]
    change edgeCapLookup K.edgeCaps u.1 v.1 =
      edgeCapLookup inst.edgeCaps kept[u.1] kept[v.1]
    have hlookup : ∀ (a b : ℕ) (ha : a < kept.length) (hb : b < kept.length),
        (a, b) ∈ kernelEdges inst.graph kept →
        edgeCapLookup K.edgeCaps a b = edgeCapLookup inst.edgeCaps kept[a] kept[b] := by
      intro a b ha hb hab
      have hfilt : (K.edgeCaps.filter fun p =>
          (decide (p.1.1 = a) && decide (p.1.2 = b)) ||
          (decide (p.1.1 = b) && decide (p.1.2 = a))) =
          [((a, b), edgeCapLookup inst.edgeCaps (kept.getD a 0) (kept.getD b 0))] := by
        have hndE := nodup_kernelEdges inst.graph kept
        have hpred : ∀ e ∈ kernelEdges inst.graph kept,
            ((decide (e.1 = a) && decide (e.2 = b)) ||
              (decide (e.1 = b) && decide (e.2 = a))) = decide (e = (a, b)) := by
          intro e he_mem
          have he_lt := ((mem_kernelEdges_iff inst.graph kept e.1 e.2).mp he_mem).1
          have hab_lt := ((mem_kernelEdges_iff inst.graph kept a b).mp hab).1
          by_cases h1 : e = (a, b)
          · subst h1; simp
          · simp only [h1, decide_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              decide_eq_false_iff_not]
            exact ⟨by rcases eq_or_ne e.1 a with hae | hae
                      · exact Or.inr fun hbe => h1 (Prod.ext hae hbe)
                      · exact Or.inl hae,
                   by rcases eq_or_ne e.1 b with hbe | hbe
                      · exact Or.inr fun hae => by omega
                      · exact Or.inl hbe⟩
        have hmap_filt : ∀ (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ),
            L.Nodup → (a, b) ∈ L →
            (∀ e ∈ L, ((decide (e.1 = a) && decide (e.2 = b)) ||
              (decide (e.1 = b) && decide (e.2 = a))) = decide (e = (a, b))) →
            ((L.map fun e => (e, f e)).filter fun p =>
              (decide (p.1.1 = a) && decide (p.1.2 = b)) ||
              (decide (p.1.1 = b) && decide (p.1.2 = a))) = [((a, b), f (a, b))] := by
          intro L f hndL hmemL hpr
          induction L with
          | nil => simp at hmemL
          | cons hd tl ih =>
            rw [List.nodup_cons] at hndL
            simp only [List.map_cons, List.filter_cons]
            rw [hpr hd List.mem_cons_self]
            by_cases heq : hd = (a, b)
            · subst heq
              simp only [decide_true, ↓reduceIte]
              congr 1
              rw [List.filter_eq_nil_iff]
              intro p hp
              obtain ⟨e, he_tl, rfl⟩ := List.mem_map.mp hp
              rw [hpr e (List.mem_cons_of_mem _ he_tl)]
              have hne_e : e ≠ (a, b) := fun h => hndL.1 (h ▸ he_tl)
              simp [hne_e]
            · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ih hndL.2 ((List.mem_cons.mp hmemL).resolve_left fun h => heq h.symm)
                fun e he_tl => hpr e (List.mem_cons_of_mem _ he_tl)
        exact hmap_filt (kernelEdges inst.graph kept)
          (fun e => edgeCapLookup inst.edgeCaps (kept.getD e.1 0) (kept.getD e.2 0))
          hndE hab hpred
      rw [edgeCapLookup_eq, hfilt]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero]
      rw [List.getD_eq_getElem kept 0 ha, List.getD_eq_getElem kept 0 hb]
      exact Nat.min_eq_right (edgeCapLookup_le _ _ _)
    rcases hadj.2 with h | h
    · exact hlookup u.1 v.1 hu hv h
    · rw [edgeCapLookup_symm, hlookup v.1 u.1 hv hu h, edgeCapLookup_symm]
  rw [mem_BRAC_iff, ← Iso.hasBRACDrawing_iff iso inst.b
    (fun e => inst.betaFn (Sym2.map Subtype.val e))]
  constructor
  · intro hK
    exact hK.mono_bounds (Nat.min_le_right _ _) fun e he => (hβ_agree e he).le
  · intro hI
    obtain ⟨D, hD⟩ := (hasBRACDrawing_iff _ _ _).mp hI
    have htot_le_3m : D.totalBends ≤ 3 * (kernelEdges inst.graph kept).length := by
      rw [D.totalBends_eq_sum]
      calc ∑ e : K.graph.induced.edgeSet, D.edgeBends e
          ≤ ∑ _e : K.graph.induced.edgeSet, 3 := by
            refine Finset.sum_le_sum fun e _ => ?_
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ u v =>
            have h1 : K.graph.induced.Adj u v := he
            change D.edgeBends ⟨s(u, v), h1⟩ ≤ 3
            rw [D.edgeBends_mk h1]
            exact (hD.edge_le h1).trans (Nat.le_of_lt_succ (inst.betaFn _).isLt)
        _ = 3 * Fintype.card K.graph.induced.edgeSet := by simp [mul_comm]
        _ = 3 * K.graph.induced.edgeFinset.card := by
            congr 1; exact (Set.toFinset_card _).symm
        _ = 3 * (kernelEdges inst.graph kept).length := by rw [hedge_card]
    refine (hasBRACDrawing_iff _ _ _).mpr
      ⟨D, hD.rac, fun u v huv => ?_, le_min htot_le_3m hD.total_le⟩
    rw [hβ_agree s(u, v) huv]
    exact hD.edge_le huv

/-- Exact edge count of `rebuildKernelInstance inst kept`. -/
theorem numEdges_rebuildKernelInstance (inst : BRACInstance) (kept : List ℕ) :
    numEdges (rebuildKernelInstance inst kept) = (kernelEdges inst.graph kept).length := by
  rw [numEdges_eq_card_edgeFinset]
  let K := rebuildKernelInstance inst kept
  have hndE := nodup_kernelEdges inst.graph kept
  rw [← List.toFinset_card_of_nodup hndE]
  symm
  refine Finset.card_bij
    (fun p hp =>
      let hp' := (mem_kernelEdges_iff inst.graph kept p.1 p.2).mp (List.mem_toFinset.mp hp)
      s((⟨p.1, by simpa [K, rebuildKernelInstance] using lt_trans hp'.1 hp'.2.1⟩ :
          {v // v ∈ K.graph.vertices}),
        ⟨p.2, by simpa [K, rebuildKernelInstance] using hp'.2.1⟩))
    (fun p hp => by
      have hp' := (mem_kernelEdges_iff inst.graph kept p.1 p.2).mp (List.mem_toFinset.mp hp)
      exact SimpleGraph.mem_edgeFinset.mpr (Graph.toSimpleGraph_adj.mpr
        ⟨Nat.ne_of_lt hp'.1, Or.inl (List.mem_toFinset.mp hp)⟩))
    (fun p1 hp1 p2 hp2 heq => by
      have h1 := (mem_kernelEdges_iff inst.graph kept p1.1 p1.2).mp (List.mem_toFinset.mp hp1)
      have h2 := (mem_kernelEdges_iff inst.graph kept p2.1 p2.2).mp (List.mem_toFinset.mp hp2)
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
      · have hfst := congrArg Subtype.val ha
        have hsnd := congrArg Subtype.val hb
        dsimp only at hfst hsnd; omega)
    (fun e he => by
      induction e using Sym2.ind with | _ u v =>
      have hadj := Graph.toSimpleGraph_adj.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases hadj.2 with h | h
      · exact ⟨(u.1, v.1), List.mem_toFinset.mpr h, rfl⟩
      · exact ⟨(v.1, u.1), List.mem_toFinset.mpr h, Sym2.eq_swap⟩)

/-- Universal quadratic encoding length bound for `rebuildKernelInstance inst kept`. -/
theorem length_encBRAC_rebuildKernelInstance_le (inst : BRACInstance) (kept : List ℕ) :
    (encBRAC (rebuildKernelInstance inst kept)).length ≤
      100 * (kept.length + (kernelEdges inst.graph kept).length + 1) ^ 2 := by
  set n := kept.length
  set es := kernelEdges inst.graph kept
  set m := es.length
  have hlog2_le : ∀ k : ℕ, Nat.log2 k ≤ k := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact ((Nat.log2_lt hk).mpr Nat.lt_two_pow_self).le
  have hlog_le : ∀ k : ℕ, (encNat k).length ≤ k + 1 := fun k =>
    (length_encNat_le_log2 le_rfl).trans (Nat.add_le_add_right (hlog2_le k) 1)
  have hV : (encList encNat (List.range n)).length ≤ n * (2 * (n + 1) + 1) := by
    refine (length_encList_le encNat (List.range n) (b := n + 1) fun v hv => ?_).trans
      (by simp)
    exact (hlog_le v).trans (by rw [List.mem_range] at hv; omega)
  have hE : (encList (encPair encNat encNat) es).length ≤ m * (2 * (3 * (n + 1) + 1) + 1) := by
    refine length_encList_le (encPair encNat encNat) es (b := 3 * (n + 1) + 1) fun e he => ?_
    have he' := (mem_kernelEdges_iff inst.graph kept e.1 e.2).mp he
    rw [length_encPair]
    have h1 := hlog_le e.1
    have h2 := hlog_le e.2
    omega
  have hb : (encNat (min (3 * m) inst.b)).length ≤ 3 * m + 1 :=
    (hlog_le _).trans (Nat.add_le_add_right (Nat.min_le_left _ _) 1)
  have hcaps : (encList (encPair (encPair encNat encNat) encNat)
      (es.map fun e =>
        (e, edgeCapLookup inst.edgeCaps (kept.getD e.1 0) (kept.getD e.2 0)))).length ≤
      m * (2 * (6 * (n + 1) + 7) + 1) := by
    refine (length_encList_le _ _ (b := 6 * (n + 1) + 7) fun p hp => ?_).trans
      (by rw [List.length_map])
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have he' := (mem_kernelEdges_iff inst.graph kept e.1 e.2).mp he
    rw [length_encPair, length_encPair]
    dsimp only
    have h1 := hlog_le e.1
    have h2 := hlog_le e.2
    have h3 : (encNat (edgeCapLookup inst.edgeCaps (kept.getD e.1 0) (kept.getD e.2 0))).length ≤
        4 := (hlog_le _).trans (Nat.add_le_add_right (edgeCapLookup_le _ _ _) 1)
    omega
  rw [length_encBRAC_eq]
  dsimp only [rebuildKernelInstance]
  rw [encGraph_apply, length_encPair]
  dsimp only
  change 2 * (2 * (encList encNat (List.range n)).length + 1 +
      (encList (encPair encNat encNat) es).length) + 1 +
    (2 * (encNat (min (3 * m) inst.b)).length + 1 +
      (encList (encPair (encPair encNat encNat) encNat)
        (es.map fun e =>
          (e, edgeCapLookup inst.edgeCaps (kept.getD e.1 0) (kept.getD e.2 0)))).length) ≤
    100 * (n + m + 1) ^ 2
  nlinarith

/-- Bend budget of `rebuildKernelInstance inst kept`. -/
theorem rebuildKernelInstance_b (inst : BRACInstance) (kept : List ℕ) :
    (rebuildKernelInstance inst kept).b =
      min (3 * (kernelEdges inst.graph kept).length) inst.b := by
  rfl

/-- Number of declared vertices of `rebuildKernelInstance inst kept` equals `kept.length`. -/
theorem rebuildKernelInstance_card_vertices (inst : BRACInstance) (kept : List ℕ) :
    Fintype.card {v // v ∈ (rebuildKernelInstance inst kept).graph.vertices} = kept.length := by
  let e : {v // v ∈ (rebuildKernelInstance inst kept).graph.vertices} ≃ Fin kept.length :=
    { toFun := fun v => ⟨v.1, by simpa [rebuildKernelInstance] using v.2⟩
      invFun := fun i => ⟨i.val, by simp [rebuildKernelInstance]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-! ### 3. Constant-Size No-Instance (`noInstanceBRAC`) -/

/-- Constant-size no-instance `(K_6, 0, [])` of `BRAC`. -/
@[expose] def noInstanceBRAC : BRACInstance :=
  { graph :=
      { vertices := List.range 6
        edges := (List.range 6).flatMap fun i =>
          ((List.range 6).filter fun j => decide (i < j)).map fun j => (i, j) }
    b := 0
    edgeCaps := [] }

/-- `noInstanceBRAC` is not in `BRAC` (since `K_6` admits no straight-line RAC drawing). -/
theorem not_mem_BRAC_noInstanceBRAC : noInstanceBRAC ∉ BRAC := by
  intro hmem
  rw [mem_BRAC_iff] at hmem
  change HasBRACDrawing noInstanceBRAC.graph.induced 0 noInstanceBRAC.betaFn at hmem
  rw [← hasStraightLineRACDrawing_iff_hasBRACDrawing_zero] at hmem
  let iso : SimpleGraph.completeGraph (Fin 6) ≃g noInstanceBRAC.graph.induced :=
    { toFun := fun i => ⟨i.val, by simp [noInstanceBRAC, i.isLt]⟩
      invFun := fun v => ⟨v.1, by simpa [noInstanceBRAC] using v.2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := by
        intro i j
        change noInstanceBRAC.graph.toSimpleGraph.Adj i.val j.val ↔ i ≠ j
        rw [Graph.toSimpleGraph_adj]
        have hi := i.isLt; have hj := j.isLt
        constructor
        · rintro ⟨hne, _⟩; exact fun h => hne (congrArg Fin.val h)
        · intro hne
          have hnev : i.val ≠ j.val := fun h => hne (Fin.ext h)
          refine ⟨hnev, ?_⟩
          rcases Nat.lt_or_gt_of_ne hnev with hlt | hlt
          · left
            simp only [noInstanceBRAC, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range, decide_eq_true_eq]
            exact ⟨i.val, hi, j.val, ⟨hj, hlt⟩, rfl⟩
          · right
            simp only [noInstanceBRAC, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range, decide_eq_true_eq]
            exact ⟨j.val, hj, i.val, ⟨hi, hlt⟩, rfl⟩ }
  exact not_hasStraightLineRACDrawing_completeGraph_six
    ((Iso.hasStraightLineRACDrawing_iff iso).mpr hmem)

/-- `numEdges noInstanceBRAC = 15`. -/
theorem numEdges_noInstanceBRAC : numEdges noInstanceBRAC = 15 := by
  decide

/-- Encoded length of `noInstanceBRAC` is bounded by a small constant (`≤ 2000`). -/
theorem length_encBRAC_noInstanceBRAC_le : (encBRAC noInstanceBRAC).length ≤ 2000 := by
  have hlog6 : ∀ k ≤ 6, (encNat k).length ≤ 3 := fun k hk =>
    (length_encNat_le_log2 hk).trans (by decide)
  have hV' : (encList encNat noInstanceBRAC.graph.vertices).length ≤ 42 := by
    refine (length_encList_le encNat _ (b := 3) fun v hv => ?_).trans (by decide)
    have : v < 6 := by simpa [noInstanceBRAC] using hv
    exact hlog6 v (by omega)
  have hE' : (encList (encPair encNat encNat) noInstanceBRAC.graph.edges).length ≤ 315 := by
    refine (length_encList_le (encPair encNat encNat) _ (b := 10) fun e he => ?_).trans ?_
    · simp only [noInstanceBRAC, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, decide_eq_true_eq] at he
      obtain ⟨i, hi, j, ⟨hj, _⟩, rfl⟩ := he
      rw [length_encPair]
      dsimp only
      have h1 := hlog6 i (by omega); have h2 := hlog6 j (by omega); omega
    · have hlen : noInstanceBRAC.graph.edges.length = 15 := by decide
      rw [hlen]
  have hb' : (encNat 0).length ≤ 3 := hlog6 0 (by omega)
  have hc' : (encList (encPair (encPair encNat encNat) encNat) []).length = 0 := by
    rw [length_encList]; rfl
  rw [length_encBRAC_eq]
  dsimp only [noInstanceBRAC] at hV' hE' ⊢
  rw [encGraph_apply, length_encPair]
  dsimp only
  omega

/-- Bend budget of `noInstanceBRAC` is `0`. -/
theorem noInstanceBRAC_b : noInstanceBRAC.b = 0 := by rfl

/-- `noInstanceBRAC` has `6` declared vertices. -/
theorem noInstanceBRAC_card_vertices :
    Fintype.card {v // v ∈ noInstanceBRAC.graph.vertices} = 6 := by
  let e : {v // v ∈ noInstanceBRAC.graph.vertices} ≃ Fin 6 :=
    { toFun := fun v => ⟨v.1, by simpa [noInstanceBRAC] using v.2⟩
      invFun := fun i => ⟨i.val, by simp [noInstanceBRAC]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

end Papers.arxiv_2308_10600
