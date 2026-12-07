module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# 2-Bounded 3-Set Packing (`3DM-2`): Problem Definition and 3-Regularization Gadgets

This module defines the `3DM-2` problem (`main.tex:732-736`) used as the source problem in
Proposition 1 (`prop:np2`) of Chamalee Wickrama Arachchi and Nikolaj Tatti,
*"Jaccard-constrained dense subgraph discovery"* (`arXiv:2308.15936`), together with the
3-regular simple-graph reduction gadgets used to prove `ThreeDM2` is `NP`-hard in
`Papers.arxiv_2308_15936.ThreeDM2Reduction`.
-/

public section

namespace Papers.arxiv_2308_15936

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- A triple of item indices represented as nested pairs for direct `encPair` compatibility. -/
abbrev ItemTriple := ℕ × (ℕ × ℕ)

/-- An instance of 2-bounded 3-set packing (`3DM-2`, `main.tex:732-736`): `numItems` items
`0, …, r - 1`, a family `sets` of 3-element subsets, and a target matching size `target`. -/
@[ext]
structure ThreeDM2Instance where
  /-- Number of items `r = |U|`. -/
  numItems : ℕ
  /-- Family `C` of sets of size 3. -/
  sets : List ItemTriple
  /-- Target matching size `p`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The 3-element finset represented by a triple `(a, (b, c))`. -/
@[expose] def tripleFinset (t : ItemTriple) : Finset ℕ := {t.1, t.2.1, t.2.2}

/-- Membership characterization for `tripleFinset`. -/
theorem mem_tripleFinset_iff (u : ℕ) (t : ItemTriple) :
    u ∈ tripleFinset t ↔ u = t.1 ∨ u = t.2.1 ∨ u = t.2.2 := by
  simp [tripleFinset]

/-- Decidable membership of an item `u` in a triple `t`. -/
@[expose] def tripleMemBool (u : ℕ) (t : ItemTriple) : Bool :=
  decide (u = t.1) || decide (u = t.2.1) || decide (u = t.2.2)

/-- Disjunctive characterization of `tripleMemBool`. -/
theorem tripleMemBool_eq_or (u : ℕ) (t : ItemTriple) :
    tripleMemBool u t = (decide (u = t.1) || decide (u = t.2.1) || decide (u = t.2.2)) :=
  rfl

/-- `tripleMemBool u t = true` iff `u ∈ tripleFinset t`. -/
theorem tripleMemBool_eq_true_iff (u : ℕ) (t : ItemTriple) :
    tripleMemBool u t = true ↔ u ∈ tripleFinset t := by
  simp [tripleMemBool, tripleFinset, or_assoc]

/-- Boolean test that a triple consists of three distinct items strictly below `r`. -/
@[expose] def validTripleBool (r : ℕ) (t : ItemTriple) : Bool :=
  decide (t.1 < r) && decide (t.2.1 < r) && decide (t.2.2 < r) &&
    decide (t.1 ≠ t.2.1) && decide (t.1 ≠ t.2.2) && decide (t.2.1 ≠ t.2.2)

/-- Conjunctive characterization of `validTripleBool`. -/
theorem validTripleBool_eq_and (r : ℕ) (t : ItemTriple) :
    validTripleBool r t =
      (decide (t.1 < r) && decide (t.2.1 < r) && decide (t.2.2 < r) &&
        decide (t.1 ≠ t.2.1) && decide (t.1 ≠ t.2.2) && decide (t.2.1 ≠ t.2.2)) :=
  rfl

/-- `validTripleBool` characterizes valid 3-element subsets of `{0, …, r - 1}`. -/
theorem validTripleBool_eq_true_iff (r : ℕ) (t : ItemTriple) :
    validTripleBool r t = true ↔
      t.1 < r ∧ t.2.1 < r ∧ t.2.2 < r ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  simp [validTripleBool, and_assoc]

/-- A `ThreeDM2Instance` is well-formed iff every set has 3 distinct items in `0, …, r - 1`
and every item `u < r` belongs to exactly two sets in `inst.sets`. -/
def ThreeDM2Instance.WellFormed (inst : ThreeDM2Instance) : Prop :=
  (∀ t ∈ inst.sets, t.1 < inst.numItems ∧ t.2.1 < inst.numItems ∧ t.2.2 < inst.numItems ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
    ∀ u < inst.numItems, (inst.sets.countP (tripleMemBool u)) = 2

/-- Characterization of `ThreeDM2Instance.WellFormed`. -/
theorem ThreeDM2Instance.wellFormed_iff {inst : ThreeDM2Instance} :
    inst.WellFormed ↔
      (∀ t ∈ inst.sets, t.1 < inst.numItems ∧ t.2.1 < inst.numItems ∧ t.2.2 < inst.numItems ∧
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
        ∀ u < inst.numItems, (inst.sets.countP (tripleMemBool u)) = 2 := by
  rfl

/-- Executable Boolean well-formedness check for `ThreeDM2Instance`. -/
@[expose] def ThreeDM2Instance.wellFormedBool (inst : ThreeDM2Instance) : Bool :=
  inst.sets.all (validTripleBool inst.numItems) &&
    (List.range inst.numItems).all fun u => decide (inst.sets.countP (tripleMemBool u) = 2)

/-- `wellFormedBool` decides `ThreeDM2Instance.WellFormed`. -/
theorem ThreeDM2Instance.wellFormedBool_eq_true_iff (inst : ThreeDM2Instance) :
    inst.wellFormedBool = true ↔ inst.WellFormed := by
  rcases inst with ⟨r, sets, p⟩
  simp [wellFormedBool, WellFormed, validTripleBool_eq_true_iff, List.all_eq_true, List.mem_range]

/-- A matching (set packing) in a `ThreeDM2Instance` is a collection of set indices whose triples
are pairwise disjoint. -/
def ThreeDM2Instance.IsMatching (inst : ThreeDM2Instance)
    (M : Finset (Fin inst.sets.length)) : Prop :=
  ∀ j₁ ∈ M, ∀ j₂ ∈ M, j₁ ≠ j₂ →
    Disjoint (tripleFinset inst.sets[j₁.val]) (tripleFinset inst.sets[j₂.val])

/-- Characterization of `ThreeDM2Instance.IsMatching`. -/
theorem ThreeDM2Instance.isMatching_iff {inst : ThreeDM2Instance}
    {M : Finset (Fin inst.sets.length)} :
    inst.IsMatching M ↔
      ∀ j₁ ∈ M, ∀ j₂ ∈ M, j₁ ≠ j₂ →
        Disjoint (tripleFinset inst.sets[j₁.val]) (tripleFinset inst.sets[j₂.val]) := by
  rfl

/-- The `3DM-2` decision problem: well-formed 2-bounded 3-set packing instances admitting a
matching of size `inst.target`. -/
def ThreeDM2 : Set ThreeDM2Instance :=
  {inst | inst.WellFormed ∧ ∃ M : Finset (Fin inst.sets.length),
    M.card = inst.target ∧ inst.IsMatching M}

/-- Membership characterization for `ThreeDM2`. -/
theorem mem_ThreeDM2_iff {inst : ThreeDM2Instance} :
    inst ∈ ThreeDM2 ↔ inst.WellFormed ∧ ∃ M : Finset (Fin inst.sets.length),
      M.card = inst.target ∧ inst.IsMatching M := by
  rfl

/-- Canonical encoding of `ThreeDM2Instance`: unary `numItems`, framed list of triples with
binary item labels, and binary `target`. -/
@[expose] def encThreeDM2Instance : ThreeDM2Instance ↪ List Bool :=
  ⟨fun x =>
    encPair (encPair encUnary (encList (encPair encNat (encPair encNat encNat)))) encNat
      ((x.numItems, x.sets), x.target),
   fun a b h => by
    have h' := (encPair _ _).injective h
    cases a
    cases b
    simp_all⟩

private theorem computableInPolyTime_threeDM2_fields :
    ComputableInPolyTime (fun x : ThreeDM2Instance => ((x.numItems, x.sets), x.target))
      encThreeDM2Instance
      (encPair (encPair encUnary (encList (encPair encNat (encPair encNat encNat)))) encNat) :=
  (ComputableInPolyTime.id' (encIn := encThreeDM2Instance)).of_enc_eq fun _ => rfl

/-- Projecting `numItems` in unary from `encThreeDM2Instance` is polynomial-time. -/
theorem computableInPolyTime_threeDM2_numItems :
    ComputableInPolyTime ThreeDM2Instance.numItems encThreeDM2Instance encUnary :=
  computableInPolyTime_threeDM2_fields.fst'.fst'

/-- Projecting `sets` from `encThreeDM2Instance` is polynomial-time. -/
theorem computableInPolyTime_threeDM2_sets :
    ComputableInPolyTime ThreeDM2Instance.sets encThreeDM2Instance
      (encList (encPair encNat (encPair encNat encNat))) :=
  computableInPolyTime_threeDM2_fields.fst'.snd'

/-- Projecting `target` in binary from `encThreeDM2Instance` is polynomial-time. -/
theorem computableInPolyTime_threeDM2_target :
    ComputableInPolyTime ThreeDM2Instance.target encThreeDM2Instance encNat :=
  computableInPolyTime_threeDM2_fields.snd'

/-- Constructing a `ThreeDM2Instance` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_mk_ThreeDM2Instance {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {cs : α → List ItemTriple} {p : α → ℕ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcs : ComputableInPolyTime cs encIn (encList (encPair encNat (encPair encNat encNat))))
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun a => ThreeDM2Instance.mk (r a) (cs a) (p a))
      encIn encThreeDM2Instance :=
  ((hr.prod hcs).prod hp).of_enc_eq fun _ => rfl

/-- Dual hypergraph of `K₄` with target matching size `p`: 6 items, 4 triples, every pair of
triples intersects, so the maximum matching size is `1`. -/
@[expose] def k4Dual (p : ℕ) : ThreeDM2Instance :=
  ⟨6, [(0, (1, 2)), (0, (3, 4)), (1, (3, 5)), (2, (4, 5))], p⟩

/-- `k4Dual p` has `6` items. -/
theorem k4Dual_numItems (p : ℕ) : (k4Dual p).numItems = 6 :=
  rfl

/-- `k4Dual p` has target matching size `p`. -/
theorem k4Dual_target (p : ℕ) : (k4Dual p).target = p :=
  rfl

/-- `k4Dual p` is a well-formed `3DM-2` instance for every `p`. -/
theorem k4Dual_wellFormed (p : ℕ) : (k4Dual p).WellFormed := by
  rw [← ThreeDM2Instance.wellFormedBool_eq_true_iff]
  change (k4Dual 0).wellFormedBool = true
  decide

/-- `k4Dual 0` is a yes-instance of `ThreeDM2`. -/
theorem k4Dual_zero_mem : k4Dual 0 ∈ ThreeDM2 :=
  ⟨k4Dual_wellFormed 0, ∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- `k4Dual 1` is a non-degenerate yes-instance of `ThreeDM2` (matching of size `1`). -/
theorem k4Dual_one_mem : k4Dual 1 ∈ ThreeDM2 := by
  refine ⟨k4Dual_wellFormed 1, {⟨0, by decide⟩}, rfl, ?_⟩
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_singleton] at hj₁ hj₂
  exact False.elim (hne (hj₁.trans hj₂.symm))

/-- `k4Dual 2` is a no-instance of `ThreeDM2` (any two distinct sets share an item). -/
theorem k4Dual_two_not_mem : k4Dual 2 ∉ ThreeDM2 := by
  rintro ⟨_, M, hcard, hmatch⟩
  have hcard2 : M.card = 2 := hcard
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
  have hdisj := hmatch j₁ hj₁ j₂ hj₂ hne
  have hall : ∀ a b : Fin 4, a ≠ b →
      ¬Disjoint (tripleFinset ([(0, (1, 2)), (0, (3, 4)), (1, (3, 5)), (2, (4, 5))][a.val]))
        (tripleFinset ([(0, (1, 2)), (0, (3, 4)), (1, (3, 5)), (2, (4, 5))][b.val])) := by
    decide
  exact hall j₁ j₂ hne hdisj

/-! ### 3-Regularization Gadgets for `IndependentSet ≤ₚ ThreeDM2` -/

namespace ThreeDM2Reduction

/-- Path width `2N - 1` for vertex expansion on an `N`-vertex graph. -/
@[expose] def pathWidth (N : ℕ) : ℕ := 2 * N - 1

/-- Vertex count `M₁ = N * (2N - 1)` of the max-degree-3 expanded graph `G₁`. -/
@[expose] def numVerts1 (N : ℕ) : ℕ := N * pathWidth N

/-- Path edges `(i*W + t, i*W + t + 1)` inside each vertex path `P_i` of `G₁`. -/
@[expose] def pathEdges1 (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun i =>
    (List.range (pathWidth N - 1)).map fun t =>
      (i * pathWidth N + t, i * pathWidth N + t + 1)

/-- Cross edges `(i*W + 2*j, j*W + 2*i)` for `i < j` adjacent in `G` (indexed by
`G.distinctVertices`). -/
@[expose] def crossEdges1 (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let N := V.length
  let W := pathWidth N
  (List.range N).flatMap fun i =>
    (List.range N).flatMap fun j =>
      if decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0) then
        [(i * W + 2 * j, j * W + 2 * i)]
      else []

/-- Complete edge list of the max-degree-3 graph `G₁`. -/
@[expose] def edges1 (G : Graph) : List (ℕ × ℕ) :=
  pathEdges1 G.distinctVertices.length ++ crossEdges1 G

/-- Degree of vertex `u` in an edge list `E` (counting incident pairs in `E`). -/
@[expose] def listDeg (E : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  E.countP fun e => decide (e.1 = u) || decide (e.2 = u)

/-- Multiset (as a list) of attachment vertices needing lollipop gadgets to reach degree `3`. -/
@[expose] def lollipopSlots (G : Graph) : List ℕ :=
  let E := edges1 G
  let M₁ := numVerts1 G.distinctVertices.length
  (List.range M₁).flatMap fun u => List.replicate (3 - listDeg E u) u

/-- The 8 edges of the `idx`-th 5-vertex lollipop gadget attached to vertex `u` starting at
`base = M₁ + 5 * idx`. -/
@[expose] def lollipopGadgetEdges (M₁ u idx : ℕ) : List (ℕ × ℕ) :=
  let b := M₁ + 5 * idx
  [(u, b), (b, b + 1), (b, b + 2), (b + 1, b + 3), (b + 1, b + 4),
    (b + 2, b + 3), (b + 2, b + 4), (b + 3, b + 4)]

/-- All lollipop edges for `G₂`. -/
@[expose] def lollipopEdges (G : Graph) : List (ℕ × ℕ) :=
  let M₁ := numVerts1 G.distinctVertices.length
  (lollipopSlots G).zipIdx.flatMap fun p => lollipopGadgetEdges M₁ p.1 p.2

/-- Total vertex count `V₂ = M₁ + 5 * D` of the 3-regular simple graph `G₂`. -/
@[expose] def numVerts2 (G : Graph) : ℕ :=
  numVerts1 G.distinctVertices.length + 5 * (lollipopSlots G).length

/-- Complete edge list of the 3-regular simple graph `G₂`. -/
@[expose] def edges2 (G : Graph) : List (ℕ × ℕ) :=
  edges1 G ++ lollipopEdges G

/-- Incident edge-index list for vertex `v` in `E`. -/
@[expose] def incidentEdgeIndices (E : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  (E.zipIdx.filter fun p => decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd

/-- Triple of the first three incident edge indices of vertex `v` in `E`. -/
@[expose] def vertexTriple (E : List (ℕ × ℕ)) (v : ℕ) : ItemTriple :=
  let idx := incidentEdgeIndices E v
  (idx.getD 0 0, (idx.getD 1 0, idx.getD 2 0))

/-- The dual `3DM-2` instance constructed from a nonempty `IndependentSetInstance`. -/
@[expose] def toThreeDM2Nonempty (x : IndependentSetInstance) : ThreeDM2Instance :=
  let N := x.graph.distinctVertices.length
  let E₂ := edges2 x.graph
  let V₂ := numVerts2 x.graph
  let D := (lollipopSlots x.graph).length
  ⟨E₂.length, (List.range V₂).map (vertexTriple E₂), x.m + N * (N - 1) + 2 * D⟩

/-- Complete polynomial-time reduction from `IndependentSet` to `ThreeDM2`. -/
@[expose] def independentSetToThreeDM2 (x : IndependentSetInstance) : ThreeDM2Instance :=
  if x.graph.distinctVertices.length == 0 then
    if x.m == 0 then k4Dual 0 else k4Dual 2
  else
    toThreeDM2Nonempty x

/-- Simple graph on `Fin (numVerts2 G)` corresponding to `edges2 G`. -/
def graph2 (G : Graph) : SimpleGraph (Fin (numVerts2 G)) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ edges2 G

/-- Formula for `pathWidth`. -/
theorem pathWidth_eq_two_mul_sub (N : ℕ) : pathWidth N = 2 * N - 1 :=
  rfl

/-- Product formula for `numVerts1`. -/
theorem numVerts1_eq_mul (N : ℕ) : numVerts1 N = N * pathWidth N :=
  rfl

/-- List expansion for `pathEdges1`. -/
theorem pathEdges1_eq_flatMap (N : ℕ) :
    pathEdges1 N = (List.range N).flatMap fun i =>
      (List.range (pathWidth N - 1)).map fun t =>
        (i * pathWidth N + t, i * pathWidth N + t + 1) :=
  rfl

/-- Decomposition of `edges1` into path and cross edges. -/
theorem edges1_eq_append (G : Graph) :
    edges1 G = pathEdges1 G.distinctVertices.length ++ crossEdges1 G :=
  rfl

/-- `countP` characterization of `listDeg`. -/
theorem listDeg_eq_countP (E : List (ℕ × ℕ)) (u : ℕ) :
    listDeg E u = E.countP fun e => decide (e.1 = u) || decide (e.2 = u) :=
  rfl

/-- `flatMap` characterization of `lollipopSlots`. -/
theorem lollipopSlots_eq_flatMap (G : Graph) :
    lollipopSlots G = (List.range (numVerts1 G.distinctVertices.length)).flatMap fun u =>
      List.replicate (3 - listDeg (edges1 G) u) u :=
  rfl

/-- Additive formula for `numVerts2`. -/
theorem numVerts2_eq_add (G : Graph) :
    numVerts2 G = numVerts1 G.distinctVertices.length + 5 * (lollipopSlots G).length :=
  rfl

/-- Decomposition of `edges2` into `edges1` and lollipop edges. -/
theorem edges2_eq_append (G : Graph) : edges2 G = edges1 G ++ lollipopEdges G :=
  rfl

/-- Coordinate characterization of `vertexTriple`. -/
theorem vertexTriple_eq_getD (E : List (ℕ × ℕ)) (v : ℕ) :
    vertexTriple E v =
      ((incidentEdgeIndices E v).getD 0 0,
        ((incidentEdgeIndices E v).getD 1 0, (incidentEdgeIndices E v).getD 2 0)) :=
  rfl

/-- Target matching size of `toThreeDM2Nonempty`. -/
theorem toThreeDM2Nonempty_target (x : IndependentSetInstance) :
    (toThreeDM2Nonempty x).target =
      x.m + x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) +
        2 * (lollipopSlots x.graph).length :=
  rfl

/-- Value of `independentSetToThreeDM2` when the input graph has no vertices. -/
theorem independentSetToThreeDM2_of_empty {x : IndependentSetInstance}
    (h : x.graph.distinctVertices.length = 0) :
    independentSetToThreeDM2 x = if x.m = 0 then k4Dual 0 else k4Dual 2 := by
  unfold independentSetToThreeDM2
  simp [h]

/-- Value of `independentSetToThreeDM2` when the input graph is nonempty. -/
theorem independentSetToThreeDM2_of_pos {x : IndependentSetInstance}
    (h : 0 < x.graph.distinctVertices.length) :
    independentSetToThreeDM2 x = toThreeDM2Nonempty x := by
  unfold independentSetToThreeDM2
  have hne : x.graph.distinctVertices.length ≠ 0 := Nat.ne_of_gt h
  simp [hne]

/-- Adjacency characterization for `graph2 G`. -/
theorem graph2_adj_iff {G : Graph} {u v : Fin (numVerts2 G)} :
    (graph2 G).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ edges2 G ∨ (v.val, u.val) ∈ edges2 G) :=
  SimpleGraph.fromRel_adj _ _ _

/-! #### List helpers for `zipIdx` and `countP` -/

private theorem map_fst_zipIdx {α : Type*} (l : List α) (s : ℕ) :
    (l.zipIdx s).map Prod.fst = l := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih => simp [List.zipIdx_cons, ih]

private theorem map_snd_zipIdx_aux {α : Type*} (l : List α) (s : ℕ) :
    (l.zipIdx s).map Prod.snd = (List.range l.length).map (· + s) := by
  induction l generalizing s with
  | nil => simp
  | cons a t ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
      List.map_map, ih, Nat.zero_add]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply]
    omega

private theorem map_snd_zipIdx {α : Type*} (l : List α) :
    l.zipIdx.map Prod.snd = List.range l.length := by
  simpa using map_snd_zipIdx_aux l 0

private theorem countP_flatMap {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.countP_append, ih]

/-! #### Membership and degree bounds in `G₁` and `G₂` -/

/-- Membership characterization for `pathEdges1`. -/
theorem mem_pathEdges1_iff {N : ℕ} {e : ℕ × ℕ} :
    e ∈ pathEdges1 N ↔
      ∃ i < N, ∃ t < pathWidth N - 1, e = (i * pathWidth N + t, i * pathWidth N + t + 1) := by
  simp only [pathEdges1, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, t, ht, rfl⟩; exact ⟨i, hi, t, ht, rfl⟩
  · rintro ⟨i, hi, t, ht, rfl⟩; exact ⟨i, hi, t, ht, rfl⟩

/-- Membership characterization for `crossEdges1`. -/
theorem mem_crossEdges1_iff {G : Graph} {e : ℕ × ℕ} :
    e ∈ crossEdges1 G ↔
      ∃ i < G.distinctVertices.length, ∃ j < G.distinctVertices.length,
        i < j ∧ G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) ∧
        e = (i * pathWidth G.distinctVertices.length + 2 * j,
          j * pathWidth G.distinctVertices.length + 2 * i) := by
  simp only [crossEdges1, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, he⟩
    split_ifs at he with hcond
    · simp only [List.mem_singleton] at he
      rw [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hcond
      exact ⟨i, hi, j, hj, hcond.1, hcond.2, he⟩
    · simp at he
  · rintro ⟨i, hi, j, hj, hij, hadj, rfl⟩
    refine ⟨i, hi, j, hj, ?_⟩
    have hcond : (decide (i < j) &&
        G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
      exact ⟨hij, hadj⟩
    simp only [hcond, ↓reduceIte, List.mem_singleton]

/-- Endpoints of every path edge satisfy `e.1 < e.2 < numVerts1 N`. -/
theorem pathEdges1_lt {N : ℕ} {e : ℕ × ℕ} (he : e ∈ pathEdges1 N) :
    e.1 < e.2 ∧ e.2 < numVerts1 N := by
  obtain ⟨i, hi, t, ht, rfl⟩ := mem_pathEdges1_iff.mp he
  refine ⟨by omega, ?_⟩
  have h1 : i * pathWidth N + t + 1 < (i + 1) * pathWidth N := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hi)

/-- Endpoints of every cross edge satisfy `e.1 < e.2 < numVerts1 N`. -/
theorem crossEdges1_lt {G : Graph} {e : ℕ × ℕ} (he : e ∈ crossEdges1 G) :
    e.1 < e.2 ∧ e.2 < numVerts1 G.distinctVertices.length := by
  obtain ⟨i, hi, j, hj, hij, -, rfl⟩ := mem_crossEdges1_iff.mp he
  have h2j : 2 * j < pathWidth G.distinctVertices.length := by unfold pathWidth; omega
  have h2i : 2 * i < pathWidth G.distinctVertices.length := by unfold pathWidth; omega
  have hlt1 : i * pathWidth G.distinctVertices.length + 2 * j <
      (i + 1) * pathWidth G.distinctVertices.length := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hle1 : (i + 1) * pathWidth G.distinctVertices.length ≤
      j * pathWidth G.distinctVertices.length := Nat.mul_le_mul_right _ hij
  have hlt2 : j * pathWidth G.distinctVertices.length + 2 * i <
      (j + 1) * pathWidth G.distinctVertices.length := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hle2 : (j + 1) * pathWidth G.distinctVertices.length ≤
      G.distinctVertices.length * pathWidth G.distinctVertices.length := Nat.mul_le_mul_right _ hj
  exact ⟨by omega, lt_of_lt_of_le hlt2 hle2⟩

/-- Endpoints of every edge in `edges1 G` satisfy `e.1 < e.2 < numVerts1 N`. -/
theorem edges1_lt {G : Graph} {e : ℕ × ℕ} (he : e ∈ edges1 G) :
    e.1 < e.2 ∧ e.2 < numVerts1 G.distinctVertices.length := by
  rcases List.mem_append.mp he with h | h
  · exact pathEdges1_lt h
  · exact crossEdges1_lt h

private theorem countP_pathEdges1_le (N u : ℕ) (hN : 0 < N) :
    listDeg (pathEdges1 N) u ≤ 2 := by
  have hW : 0 < pathWidth N := by unfold pathWidth; omega
  have hnodup : (pathEdges1 N).Nodup := by
    rw [pathEdges1, List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · exact List.nodup_range.map fun t₁ t₂ h => by have := (Prod.mk.inj h).1; omega
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab e h1 h2
      simp only [List.getElem_range] at h1 h2
      obtain ⟨t₁, ht₁, he₁⟩ := List.mem_map.mp h1
      obtain ⟨t₂, ht₂, he₂⟩ := List.mem_map.mp h2
      rw [List.mem_range] at ht₁ ht₂
      have heq : a * pathWidth N + t₁ = b * pathWidth N + t₂ := (Prod.mk.inj (he₁.trans he₂.symm)).1
      have hdiv1 : (a * pathWidth N + t₁) / pathWidth N = a := by
        rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hdiv2 : (b * pathWidth N + t₂) / pathWidth N = b := by
        rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hab_eq : a = b := hdiv1.symm.trans ((congrArg (· / pathWidth N) heq).trans hdiv2)
      omega
  have hsub : ((pathEdges1 N).filter fun e => decide (e.1 = u) || decide (e.2 = u)).toFinset ⊆
      ({(u - 1, u), (u, u + 1)} : Finset (ℕ × ℕ)) := by
    intro e he
    rw [List.mem_toFinset, List.mem_filter] at he
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_pathEdges1_iff.mp he.1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases he.2 with h1 | h2
    · right; subst h1; rfl
    · left; subst h2; exact Prod.ext (by omega) rfl
  have hle2 : ({(u - 1, u), (u, u + 1)} : Finset (ℕ × ℕ)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  rw [listDeg, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  exact (Finset.card_le_card hsub).trans hle2

private theorem countP_crossEdges1_le (G : Graph) (u : ℕ) (hN : 0 < G.distinctVertices.length) :
    listDeg (crossEdges1 G) u ≤ 1 := by
  have hW : 0 < pathWidth G.distinctVertices.length := by unfold pathWidth; omega
  have hbound : ∀ k < G.distinctVertices.length, 2 * k < pathWidth G.distinctVertices.length :=
    fun k hk => by unfold pathWidth; omega
  have hdiv : ∀ a b : ℕ, b < G.distinctVertices.length →
      (a * pathWidth G.distinctVertices.length + 2 * b) / pathWidth G.distinctVertices.length = a :=
    fun a b hb => by
      rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt (hbound b hb), Nat.add_zero]
  have hmod : ∀ a b : ℕ, b < G.distinctVertices.length →
      (a * pathWidth G.distinctVertices.length + 2 * b) % pathWidth G.distinctVertices.length =
        2 * b :=
    fun a b hb => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hbound b hb)]
  have hnodup : (crossEdges1 G).Nodup := by
    rw [crossEdges1, List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => by split_ifs <;> simp, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab e h1 h2
      simp only [List.getElem_range] at h1 h2
      split_ifs at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
      split_ifs at h2 <;> simp only [List.mem_singleton, List.not_mem_nil] at h2
      subst h1
      have := (Prod.mk.inj h2).1
      omega
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab e h1 h2
      simp only [List.getElem_range] at h1 h2
      obtain ⟨j₁, hj₁, he₁⟩ := List.mem_flatMap.mp h1
      obtain ⟨j₂, hj₂, he₂⟩ := List.mem_flatMap.mp h2
      rw [List.mem_range] at hj₁ hj₂
      split_ifs at he₁ <;> simp only [List.mem_singleton, List.not_mem_nil] at he₁
      split_ifs at he₂ <;> simp only [List.mem_singleton, List.not_mem_nil] at he₂
      subst he₁
      have heq : a * pathWidth G.distinctVertices.length + 2 * j₁ =
          b * pathWidth G.distinctVertices.length + 2 * j₂ := (Prod.mk.inj he₂).1
      have hab_eq : a = b :=
        (hdiv a j₁ hj₁).symm.trans
          ((congrArg (· / pathWidth G.distinctVertices.length) heq).trans (hdiv b j₂ hj₂))
      omega
  rw [listDeg, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
  rw [List.mem_toFinset, List.mem_filter] at he₁ he₂
  obtain ⟨i₁, hi₁, j₁, hj₁, hij₁, -, rfl⟩ := mem_crossEdges1_iff.mp he₁.1
  obtain ⟨i₂, hi₂, j₂, hj₂, hij₂, -, rfl⟩ := mem_crossEdges1_iff.mp he₂.1
  simp only [Bool.or_eq_true, decide_eq_true_eq] at he₁ he₂
  rcases he₁.2 with h1 | h1 <;> rcases he₂.2 with h2 | h2
  · have hq := h1.trans h2.symm
    have hi : i₁ = i₂ := (hdiv i₁ j₁ hj₁).symm.trans
      ((congrArg (· / pathWidth G.distinctVertices.length) hq).trans (hdiv i₂ j₂ hj₂))
    have hj : 2 * j₁ = 2 * j₂ := (hmod i₁ j₁ hj₁).symm.trans
      ((congrArg (· % pathWidth G.distinctVertices.length) hq).trans (hmod i₂ j₂ hj₂))
    have hj' : j₁ = j₂ := by omega
    subst hi; subst hj'; rfl
  · have hq := h1.trans h2.symm
    have hA : i₁ = j₂ := (hdiv i₁ j₁ hj₁).symm.trans
      ((congrArg (· / pathWidth G.distinctVertices.length) hq).trans (hdiv j₂ i₂ hi₂))
    have hB : 2 * j₁ = 2 * i₂ := (hmod i₁ j₁ hj₁).symm.trans
      ((congrArg (· % pathWidth G.distinctVertices.length) hq).trans (hmod j₂ i₂ hi₂))
    omega
  · have hq := h1.trans h2.symm
    have hA : j₁ = i₂ := (hdiv j₁ i₁ hi₁).symm.trans
      ((congrArg (· / pathWidth G.distinctVertices.length) hq).trans (hdiv i₂ j₂ hj₂))
    have hB : 2 * i₁ = 2 * j₂ := (hmod j₁ i₁ hi₁).symm.trans
      ((congrArg (· % pathWidth G.distinctVertices.length) hq).trans (hmod i₂ j₂ hj₂))
    omega
  · have hq := h1.trans h2.symm
    have hj : j₁ = j₂ := (hdiv j₁ i₁ hi₁).symm.trans
      ((congrArg (· / pathWidth G.distinctVertices.length) hq).trans (hdiv j₂ i₂ hi₂))
    have hi : 2 * i₁ = 2 * i₂ := (hmod j₁ i₁ hi₁).symm.trans
      ((congrArg (· % pathWidth G.distinctVertices.length) hq).trans (hmod j₂ i₂ hi₂))
    have hi' : i₁ = i₂ := by omega
    subst hi'; subst hj; rfl

/-- Every vertex has degree at most `3` in `edges1 G`. -/
theorem listDeg_edges1_le_three (G : Graph) (u : ℕ) (hN : 0 < G.distinctVertices.length) :
    listDeg (edges1 G) u ≤ 3 := by
  have h1 := countP_pathEdges1_le G.distinctVertices.length u hN
  have h2 := countP_crossEdges1_le G u hN
  unfold listDeg at h1 h2 ⊢
  rw [edges1, List.countP_append]
  omega

/-- Membership characterization for `lollipopGadgetEdges`. -/
theorem mem_lollipopGadgetEdges_iff {M₁ u idx : ℕ} {e : ℕ × ℕ} :
    e ∈ lollipopGadgetEdges M₁ u idx ↔
      let b := M₁ + 5 * idx
      e = (u, b) ∨ e = (b, b + 1) ∨ e = (b, b + 2) ∨ e = (b + 1, b + 3) ∨
        e = (b + 1, b + 4) ∨ e = (b + 2, b + 3) ∨ e = (b + 2, b + 4) ∨ e = (b + 3, b + 4) := by
  simp [lollipopGadgetEdges]

/-- Every vertex in `lollipopSlots G` lies strictly below `numVerts1`. -/
theorem mem_lollipopSlots_lt {G : Graph} {u : ℕ} (hu : u ∈ lollipopSlots G) :
    u < numVerts1 G.distinctVertices.length := by
  simp only [lollipopSlots, List.mem_flatMap, List.mem_range, List.mem_replicate] at hu
  obtain ⟨v, hv, _, rfl⟩ := hu
  exact hv

private theorem count_lollipopSlots {G : Graph} {u : ℕ}
    (hu : u < numVerts1 G.distinctVertices.length) :
    (lollipopSlots G).count u = 3 - listDeg (edges1 G) u := by
  unfold lollipopSlots
  have h : ∀ l : List ℕ, l.Nodup → u ∈ l →
      (l.flatMap fun v => List.replicate (3 - listDeg (edges1 G) v) v).count u =
        3 - listDeg (edges1 G) u := by
    intro l hnd hmem
    induction l with
    | nil => simp at hmem
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.count_append]
      rcases List.mem_cons.mp hmem with rfl | ht
      · have h0 : (t.flatMap fun v => List.replicate (3 - listDeg (edges1 G) v) v).count u = 0 := by
          rw [List.count_eq_zero]
          intro hcontra
          obtain ⟨v, hv, hrep⟩ := List.mem_flatMap.mp hcontra
          rw [List.mem_replicate] at hrep
          exact hnd.1 (hrep.2 ▸ hv)
        rw [h0, Nat.add_zero, List.count_replicate_self]
      · have hne : a ≠ u := fun h => hnd.1 (h ▸ ht)
        have h0 : (List.replicate (3 - listDeg (edges1 G) a) a).count u = 0 := by
          rw [List.count_eq_zero, List.mem_replicate]
          exact fun h => hne h.2.symm
        rw [h0, Nat.zero_add]
        exact ih hnd.2 ht
  exact h _ List.nodup_range (List.mem_range.mpr hu)

/-- Every edge of `edges2 G` has endpoints `e.1 < e.2 < numVerts2 G`. -/
theorem edges2_lt {G : Graph} {e : ℕ × ℕ} (he : e ∈ edges2 G) :
    e.1 < e.2 ∧ e.2 < numVerts2 G := by
  rcases List.mem_append.mp he with h | h
  · have ⟨h1, h2⟩ := edges1_lt h
    unfold numVerts2
    exact ⟨h1, by omega⟩
  · obtain ⟨⟨u, idx⟩, hp, hge⟩ := List.mem_flatMap.mp h
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
    obtain ⟨hidx, hu_eq⟩ := hp
    have hu_mem : u ∈ lollipopSlots G := by
      have h' : (lollipopSlots G)[idx] = u := hu_eq
      rw [← h']
      exact List.getElem_mem hidx
    have hu_lt : u < numVerts1 G.distinctVertices.length := mem_lollipopSlots_lt hu_mem
    rw [mem_lollipopGadgetEdges_iff] at hge
    unfold numVerts2
    rcases hge with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem countP_lollipopGadgetEdges_lt {M₁ u idx v : ℕ} (hv : v < M₁) :
    listDeg (lollipopGadgetEdges M₁ u idx) v = if u = v then 1 else 0 := by
  unfold listDeg lollipopGadgetEdges
  have h0 : M₁ + 5 * idx ≠ v := by omega
  have h1 : M₁ + 5 * idx + 1 ≠ v := by omega
  have h2 : M₁ + 5 * idx + 2 ≠ v := by omega
  have h3 : M₁ + 5 * idx + 3 ≠ v := by omega
  have h4 : M₁ + 5 * idx + 4 ≠ v := by omega
  by_cases huv : u = v
  · subst huv
    simp [h0, h1, h2, h3, h4]
  · simp [huv, h0, h1, h2, h3, h4]

private theorem countP_lollipopGadgetEdges_ge {M₁ u idx v : ℕ} (hu : u < M₁)
    (hv : M₁ ≤ v) :
    listDeg (lollipopGadgetEdges M₁ u idx) v =
      if M₁ + 5 * idx ≤ v ∧ v < M₁ + 5 * idx + 5 then 3 else 0 := by
  unfold listDeg lollipopGadgetEdges
  split_ifs with hin
  · have hcases : v = M₁ + 5 * idx ∨ v = M₁ + 5 * idx + 1 ∨ v = M₁ + 5 * idx + 2 ∨
        v = M₁ + 5 * idx + 3 ∨ v = M₁ + 5 * idx + 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      simp [show u ≠ M₁ + 5 * idx by omega, show u ≠ M₁ + 5 * idx + 1 by omega,
        show u ≠ M₁ + 5 * idx + 2 by omega, show u ≠ M₁ + 5 * idx + 3 by omega,
        show u ≠ M₁ + 5 * idx + 4 by omega]
  · have h0 : M₁ + 5 * idx ≠ v := by omega
    have h1 : M₁ + 5 * idx + 1 ≠ v := by omega
    have h2 : M₁ + 5 * idx + 2 ≠ v := by omega
    have h3 : M₁ + 5 * idx + 3 ≠ v := by omega
    have h4 : M₁ + 5 * idx + 4 ≠ v := by omega
    simp [show u ≠ v by omega, h0, h1, h2, h3, h4]

/-- **3-regularity of `G₂`**: every vertex `v < numVerts2 G` is incident to exactly `3` edges
in `edges2 G`. -/
theorem listDeg_edges2_eq_three {G : Graph} (hN : 0 < G.distinctVertices.length)
    {v : ℕ} (hv : v < numVerts2 G) : listDeg (edges2 G) v = 3 := by
  by_cases hv1 : v < numVerts1 G.distinctVertices.length
  · have hdeg1 : listDeg (edges1 G) v ≤ 3 := listDeg_edges1_le_three G v hN
    have hlop : listDeg (lollipopEdges G) v = 3 - listDeg (edges1 G) v := by
      unfold listDeg lollipopEdges
      rw [countP_flatMap]
      have hmap : (lollipopSlots G).zipIdx.map (fun p =>
            (lollipopGadgetEdges (numVerts1 G.distinctVertices.length) p.1 p.2).countP
              (fun e => decide (e.1 = v) || decide (e.2 = v))) =
          (lollipopSlots G).zipIdx.map (fun p => if p.1 = v then 1 else 0) :=
        List.map_congr_left fun p _ => countP_lollipopGadgetEdges_lt hv1
      rw [hmap]
      have hsum_count : ∀ l : List (ℕ × ℕ),
          (l.map fun p => if p.1 = v then 1 else 0).sum = (l.map Prod.fst).count v := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.count_cons, ih, beq_iff_eq]
          split_ifs <;> omega
      rw [hsum_count, map_fst_zipIdx]
      exact count_lollipopSlots hv1
    have happ : listDeg (edges2 G) v = listDeg (edges1 G) v + listDeg (lollipopEdges G) v := by
      unfold listDeg edges2; exact List.countP_append
    omega
  · have hge : numVerts1 G.distinctVertices.length ≤ v := Nat.le_of_not_lt hv1
    have h0 : listDeg (edges1 G) v = 0 := by
      unfold listDeg
      rw [List.countP_eq_zero]
      intro e he
      have ⟨h1, h2⟩ := edges1_lt he
      simp [show e.1 ≠ v by omega, show e.2 ≠ v by omega]
    have happ : listDeg (edges2 G) v = listDeg (edges1 G) v + listDeg (lollipopEdges G) v := by
      unfold listDeg edges2; exact List.countP_append
    rw [happ, h0, Nat.zero_add]
    have hhv : v < numVerts1 G.distinctVertices.length + 5 * (lollipopSlots G).length := hv
    have hk_lt : (v - numVerts1 G.distinctVertices.length) / 5 < (lollipopSlots G).length := by
      omega
    unfold listDeg lollipopEdges
    rw [countP_flatMap]
    have hmap : ∀ p ∈ (lollipopSlots G).zipIdx,
        (lollipopGadgetEdges (numVerts1 G.distinctVertices.length) p.1 p.2).countP
            (fun e => decide (e.1 = v) || decide (e.2 = v)) =
          if p.2 = (v - numVerts1 G.distinctVertices.length) / 5 then 3 else 0 := by
      intro p hp
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
      obtain ⟨hidx, heq⟩ := hp
      have hu_mem : p.1 ∈ lollipopSlots G := by
        have h' : (lollipopSlots G)[p.2] = p.1 := heq
        rw [← h']
        exact List.getElem_mem hidx
      have hu_lt : p.1 < numVerts1 G.distinctVertices.length := mem_lollipopSlots_lt hu_mem
      have hcg := countP_lollipopGadgetEdges_ge (idx := p.2) hu_lt hge
      unfold listDeg at hcg
      rw [hcg]
      have hiff : (numVerts1 G.distinctVertices.length + 5 * p.2 ≤ v ∧
          v < numVerts1 G.distinctVertices.length + 5 * p.2 + 5) ↔
          p.2 = (v - numVerts1 G.distinctVertices.length) / 5 := by omega
      simp [hiff]
    rw [List.map_congr_left hmap]
    have hsum_idx : ∀ (l : List (ℕ × ℕ)) (j : ℕ),
        (l.map fun p => if p.2 = j then 3 else 0).sum = 3 * (l.map Prod.snd).count j := by
      intro l j
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.count_cons, ih, beq_iff_eq]
        split_ifs <;> omega
    rw [hsum_idx, map_snd_zipIdx]
    have hcnt : (List.range (lollipopSlots G).length).count
        ((v - numVerts1 G.distinctVertices.length) / 5) = 1 := by
      rw [List.Nodup.count List.nodup_range]
      simp [List.mem_range, hk_lt]
    rw [hcnt]

private theorem length_incidentEdgeIndices {G : Graph} (hN : 0 < G.distinctVertices.length)
    {v : ℕ} (hv : v < numVerts2 G) :
    (incidentEdgeIndices (edges2 G) v).length = 3 := by
  unfold incidentEdgeIndices
  rw [List.length_map, ← List.countP_eq_length_filter]
  have hcnt : ((edges2 G).zipIdx.countP fun p => decide (p.1.1 = v) || decide (p.1.2 = v)) =
      listDeg (edges2 G) v := by
    unfold listDeg
    have haux : ∀ (l : List (ℕ × ℕ)) (s : ℕ),
        ((l.zipIdx s).countP fun p => decide (p.1.1 = v) || decide (p.1.2 = v)) =
          l.countP (fun e => decide (e.1 = v) || decide (e.2 = v)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih => intro s; simp only [List.zipIdx_cons, List.countP_cons, ih]
    exact haux _ 0
  rw [hcnt]
  exact listDeg_edges2_eq_three hN hv

private theorem mem_incidentEdgeIndices_iff (E : List (ℕ × ℕ)) (v idx : ℕ) :
    idx ∈ incidentEdgeIndices E v ↔
      ∃ h : idx < E.length, E[idx].1 = v ∨ E[idx].2 = v := by
  unfold incidentEdgeIndices
  simp only [List.mem_map, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e, i⟩, ⟨hmem, hor⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hmem
    obtain ⟨hi, he⟩ := hmem
    exact ⟨hi, he ▸ hor⟩
  · rintro ⟨hi, hor⟩
    refine ⟨(E[idx], idx), ⟨?_, hor⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    exact ⟨hi, rfl⟩

private theorem nodup_incidentEdgeIndices (E : List (ℕ × ℕ)) (v : ℕ) :
    (incidentEdgeIndices E v).Nodup := by
  unfold incidentEdgeIndices
  have hnd : (E.zipIdx.map Prod.snd).Nodup := by
    rw [map_snd_zipIdx]; exact List.nodup_range
  have hsub : List.Sublist
      ((E.zipIdx.filter fun p => decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd)
      (E.zipIdx.map Prod.snd) :=
    (List.filter_sublist).map Prod.snd
  exact hnd.sublist hsub

/-- Characterization of item membership in `vertexTriple (edges2 G) v`. -/
theorem mem_tripleFinset_vertexTriple_iff {G : Graph} (hN : 0 < G.distinctVertices.length)
    {v : ℕ} (hv : v < numVerts2 G) {idx : ℕ} :
    idx ∈ tripleFinset (vertexTriple (edges2 G) v) ↔
      ∃ h : idx < (edges2 G).length, (edges2 G)[idx].1 = v ∨ (edges2 G)[idx].2 = v := by
  have hlen := length_incidentEdgeIndices hN hv
  rcases hL : incidentEdgeIndices (edges2 G) v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;>
    simp [hL] at hlen
  rw [← mem_incidentEdgeIndices_iff (edges2 G) v idx]
  unfold vertexTriple
  rw [hL]
  simp [tripleFinset]

/-- `toThreeDM2Nonempty x` is always a well-formed `3DM-2` instance when `G` has at least one
declared vertex. -/
theorem toThreeDM2Nonempty_wellFormed (x : IndependentSetInstance)
    (hN : 0 < x.graph.distinctVertices.length) :
    (toThreeDM2Nonempty x).WellFormed := by
  rcases x with ⟨G, m⟩
  refine ⟨?_, ?_⟩
  · intro t ht
    simp only [toThreeDM2Nonempty, List.mem_map, List.mem_range] at ht
    obtain ⟨v, hv, rfl⟩ := ht
    have hlen := length_incidentEdgeIndices hN hv
    have hnd := nodup_incidentEdgeIndices (edges2 G) v
    rcases hL : incidentEdgeIndices (edges2 G) v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
      simp [hL] at hlen
    rw [hL] at hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have ha : a < (edges2 G).length :=
      ((mem_incidentEdgeIndices_iff (edges2 G) v a).mp (by rw [hL]; simp)).1
    have hb : b < (edges2 G).length :=
      ((mem_incidentEdgeIndices_iff (edges2 G) v b).mp (by rw [hL]; simp)).1
    have hc : c < (edges2 G).length :=
      ((mem_incidentEdgeIndices_iff (edges2 G) v c).mp (by rw [hL]; simp)).1
    simp only [toThreeDM2Nonempty, vertexTriple, hL, List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨ha, hb, hc, hnd.1.1, hnd.1.2, hnd.2.1⟩
  · intro idx hidx
    simp only [toThreeDM2Nonempty] at hidx ⊢
    rw [List.countP_map, List.countP_eq_length_filter]
    have hnd : ((List.range (numVerts2 G)).filter
        (tripleMemBool idx ∘ vertexTriple (edges2 G))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hlt := edges2_lt (List.getElem_mem hidx)
    have heq : ((List.range (numVerts2 G)).filter
        (tripleMemBool idx ∘ vertexTriple (edges2 G))).toFinset =
        {(edges2 G)[idx].1, (edges2 G)[idx].2} := by
      ext v
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Function.comp_apply,
        tripleMemBool_eq_true_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hmem⟩
        have ⟨_, hor⟩ := (mem_tripleFinset_vertexTriple_iff hN hv).mp hmem
        exact hor.imp Eq.symm Eq.symm
      · rintro (rfl | rfl)
        · exact ⟨lt_trans hlt.1 hlt.2,
            (mem_tripleFinset_vertexTriple_iff hN (lt_trans hlt.1 hlt.2)).mpr
              ⟨hidx, Or.inl rfl⟩⟩
        · exact ⟨hlt.2,
            (mem_tripleFinset_vertexTriple_iff hN hlt.2).mpr ⟨hidx, Or.inr rfl⟩⟩
    rw [heq, Finset.card_pair (Nat.ne_of_lt hlt.1)]

/-- Matchings of `toThreeDM2Nonempty x` correspond bijectively to independent sets of
`graph2 x.graph`. -/
theorem mem_toThreeDM2Nonempty_iff_indep (x : IndependentSetInstance)
    (hN : 0 < x.graph.distinctVertices.length) :
    toThreeDM2Nonempty x ∈ ThreeDM2 ↔
      ∃ S : Finset (Fin (numVerts2 x.graph)),
        S.card = (toThreeDM2Nonempty x).target ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬(graph2 x.graph).Adj u v := by
  rcases x with ⟨G, m⟩
  have hwf := toThreeDM2Nonempty_wellFormed ⟨G, m⟩ hN
  have hlen : (toThreeDM2Nonempty ⟨G, m⟩).sets.length = numVerts2 G := by
    simp [toThreeDM2Nonempty]
  let eFin : Fin (toThreeDM2Nonempty ⟨G, m⟩).sets.length ≃ Fin (numVerts2 G) :=
    (Fin.castOrderIso hlen).toEquiv
  have hset_eq : ∀ j : Fin (toThreeDM2Nonempty ⟨G, m⟩).sets.length,
      (toThreeDM2Nonempty ⟨G, m⟩).sets[j.val] = vertexTriple (edges2 G) j.val := by
    intro j
    simp [toThreeDM2Nonempty]
  have hdisj_iff : ∀ u v : Fin (numVerts2 G), u ≠ v →
      (Disjoint (tripleFinset (vertexTriple (edges2 G) u.val))
          (tripleFinset (vertexTriple (edges2 G) v.val)) ↔
        ¬(graph2 G).Adj u v) := by
    intro u v huv
    rw [Finset.disjoint_left, graph2_adj_iff]
    constructor
    · intro hdisj hadj
      rcases hadj.2 with hmem | hmem
      · obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
        have hu := (mem_tripleFinset_vertexTriple_iff hN u.isLt).mpr ⟨hidx, Or.inl (by rw [heq])⟩
        have hv := (mem_tripleFinset_vertexTriple_iff hN v.isLt).mpr ⟨hidx, Or.inr (by rw [heq])⟩
        exact hdisj hu hv
      · obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
        have hu := (mem_tripleFinset_vertexTriple_iff hN u.isLt).mpr ⟨hidx, Or.inr (by rw [heq])⟩
        have hv := (mem_tripleFinset_vertexTriple_iff hN v.isLt).mpr ⟨hidx, Or.inl (by rw [heq])⟩
        exact hdisj hu hv
    · intro hnadj idx hiu hiv
      have ⟨hidx, hu_inc⟩ := (mem_tripleFinset_vertexTriple_iff hN u.isLt).mp hiu
      have ⟨_, hv_inc⟩ := (mem_tripleFinset_vertexTriple_iff hN v.isLt).mp hiv
      apply hnadj
      refine ⟨huv, ?_⟩
      rcases hu_inc with h1 | h1 <;> rcases hv_inc with h2 | h2
      · exact False.elim (huv (Fin.ext (h1.symm.trans h2)))
      · left
        have he : (u.val, v.val) = (edges2 G)[idx] := Prod.ext h1.symm h2.symm
        rw [he]; exact List.getElem_mem hidx
      · right
        have he : (v.val, u.val) = (edges2 G)[idx] := Prod.ext h2.symm h1.symm
        rw [he]; exact List.getElem_mem hidx
      · exact False.elim (huv (Fin.ext (h1.symm.trans h2)))
  constructor
  · rintro ⟨_, M, hcard, hmatch⟩
    refine ⟨M.map eFin.toEmbedding, by rw [Finset.card_map, hcard], ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_map] at hu hv
    obtain ⟨j₁, hj₁, rfl⟩ := hu
    obtain ⟨j₂, hj₂, rfl⟩ := hv
    have hjne : j₁ ≠ j₂ := fun h => huv (congrArg _ h)
    have hd := hmatch j₁ hj₁ j₂ hj₂ hjne
    rw [hset_eq j₁, hset_eq j₂] at hd
    exact (hdisj_iff (eFin j₁) (eFin j₂) huv).mp hd
  · rintro ⟨S, hcard, hind⟩
    refine ⟨hwf, S.map eFin.symm.toEmbedding, by rw [Finset.card_map, hcard], ?_⟩
    intro j₁ hj₁ j₂ hj₂ hjne
    rw [Finset.mem_map] at hj₁ hj₂
    obtain ⟨u, hu, rfl⟩ := hj₁
    obtain ⟨v, hv, rfl⟩ := hj₂
    have huv : u ≠ v := fun h => hjne (congrArg _ h)
    rw [hset_eq, hset_eq]
    have hval1 : (eFin.symm.toEmbedding u).val = u.val := by simp [eFin]
    have hval2 : (eFin.symm.toEmbedding v).val = v.val := by simp [eFin]
    rw [hval1, hval2]
    exact (hdisj_iff u v huv).mpr (hind u hu v hv huv)

end ThreeDM2Reduction

end Papers.arxiv_2308_15936
