module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Max
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen

/-!
# Core definitions for activating 2 disjoint $st$-paths (`arXiv:2307.12646`)

Core multigraph, activation-cost, disjoint-path, and polynomial-time complexity definitions
for Zeev Nutov and Dawod Kahba, *A 1.5-approximation algorithm for activating 2 disjoint
$st$-paths* (`arXiv:2307.12646`, §1 and §3).

## Main definitions

* `ActivationEdge`, `ActivationInstance`: finite activation multigraphs bridged to Mathlib's
  `Graph (Fin n) (Fin m)` via `ActivationInstance.toGraph`.
* `HasTwoInternallyDisjointPaths`, `HasTwoEdgeDisjointPaths`: two edge-disjoint (and internally
  vertex-disjoint) $st$-paths in a Mathlib `Graph`, using TauCeti's `Graph.Walk` and
  `Graph.Walk.InternallyDisjoint`.
* `ActivationInstance.levelAt`, `ActivationInstance.actCost`, `ActivationInstance.Activates`:
  optimal per-vertex activation levels `ℓ_F(v)` and level assignments (§1, lines 102–127).
* `AugInstance`: instances of *Activation 2-DP Augmentation* (§1, lines 177–180).
* `ThreeCostEdge`, `ThreeCostInstance`: instances of *3-Cost Hamiltonian Activation 2-DP
  Augmentation* (§3, lines 385–436).
* `AdmitsPolyTimeExactAug`, `AdmitsPolyTimeExactThreeCost`, `AdmitsPolyTimeApproxTwoDP`,
  `AdmitsPolyTimeApproxTwoEDP`: genuine `Turing.MultiTapeTM.ComputableInPolyTime` problem
  solvability and approximation predicates.

## Main results

* `ActivationInstance.min_levelAssignment_eq_actCost`: equivalence between minimizing total level
  assignment value and minimizing `ℓ_F(V)` (§1, lines 105–110).
* `ActivationInstance.actCost_union_le`: subadditivity of activation costs across edge unions.
* `computableInPolyTime_actCostList`: polynomial-time evaluation of activation costs.
-/

public section

namespace Papers.arxiv_2307_12646

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Disjoint paths in Mathlib multigraphs -/

section DisjointPaths

variable {α β : Type*}

/-- A multigraph `G` contains two **edge-disjoint** `s`-`t` paths if there exist simple paths
`p, q : G.Walk s t` whose edge lists are disjoint. -/
def HasTwoEdgeDisjointPaths (G : Graph α β) (s t : α) : Prop :=
  ∃ p q : G.Walk s t, p.IsPath ∧ q.IsPath ∧ p.edges.Disjoint q.edges

/-- Characterization of `HasTwoEdgeDisjointPaths`. -/
theorem hasTwoEdgeDisjointPaths_iff {G : Graph α β} {s t : α} :
    HasTwoEdgeDisjointPaths G s t ↔
      ∃ p q : G.Walk s t, p.IsPath ∧ q.IsPath ∧ p.edges.Disjoint q.edges :=
  Iff.rfl

/-- A multigraph `G` contains two **internally disjoint** `s`-`t` paths if there exist simple
paths `p, q : G.Walk s t` that are both edge-disjoint and internally vertex-disjoint
(`p.InternallyDisjoint q`). Edge-disjointness prevents a single direct edge `st` from being
counted twice. -/
def HasTwoInternallyDisjointPaths (G : Graph α β) (s t : α) : Prop :=
  ∃ p q : G.Walk s t, p.IsPath ∧ q.IsPath ∧ p.edges.Disjoint q.edges ∧ p.InternallyDisjoint q

/-- Characterization of `HasTwoInternallyDisjointPaths`. -/
theorem hasTwoInternallyDisjointPaths_iff {G : Graph α β} {s t : α} :
    HasTwoInternallyDisjointPaths G s t ↔
      ∃ p q : G.Walk s t,
        p.IsPath ∧ q.IsPath ∧ p.edges.Disjoint q.edges ∧ p.InternallyDisjoint q :=
  Iff.rfl

/-- Two internally disjoint `st`-paths are in particular edge-disjoint. -/
theorem HasTwoInternallyDisjointPaths.toEdgeDisjoint {G : Graph α β} {s t : α}
    (h : HasTwoInternallyDisjointPaths G s t) : HasTwoEdgeDisjointPaths G s t :=
  let ⟨p, q, hp, hq, hed, _⟩ := h
  ⟨p, q, hp, hq, hed⟩

/-- Monotonicity of `HasTwoEdgeDisjointPaths` along subgraphs. -/
theorem HasTwoEdgeDisjointPaths.mono {G H : Graph α β} (hGH : G ≤ H) {s t : α}
    (h : HasTwoEdgeDisjointPaths G s t) : HasTwoEdgeDisjointPaths H s t := by
  obtain ⟨p, q, hp, hq, hed⟩ := h
  refine ⟨p.mapLe hGH, q.mapLe hGH, hp.mapLe hGH, hq.mapLe hGH, ?_⟩
  simpa only [Graph.Walk.edges_mapLe_eq_edges] using hed

/-- Monotonicity of `HasTwoInternallyDisjointPaths` along subgraphs. -/
theorem HasTwoInternallyDisjointPaths.mono {G H : Graph α β} (hGH : G ≤ H) {s t : α}
    (h : HasTwoInternallyDisjointPaths G s t) : HasTwoInternallyDisjointPaths H s t := by
  obtain ⟨p, q, hp, hq, hed, hid⟩ := h
  refine ⟨p.mapLe hGH, q.mapLe hGH, hp.mapLe hGH, hq.mapLe hGH, ?_, ?_⟩
  · simpa only [Graph.Walk.edges_mapLe_eq_edges] using hed
  · rw [Graph.Walk.internallyDisjoint_def] at hid ⊢
    intro v hvp hvq
    rw [Graph.Walk.support_mapLe_eq_support] at hvp hvq
    exact hid v hvp hvq

end DisjointPaths

/-! ### Activation multigraphs and encodings -/

/-- An undirected edge of an activation multigraph with endpoints `u`, `v` and non-negative
activation thresholds `costU` at `u` and `costV` at `v`. -/
@[ext]
structure ActivationEdge where
  /-- First endpoint vertex index. -/
  u : ℕ
  /-- Second endpoint vertex index. -/
  v : ℕ
  /-- Activation cost required at endpoint `u`. -/
  costU : ℕ
  /-- Activation cost required at endpoint `v`. -/
  costV : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `ActivationEdge` with unary vertex indices and binary activation costs. -/
enc_structure encActivationEdge : ActivationEdge where
  u : encUnary, v : encUnary, costU : encNat, costV : encNat

/-- Activation cost incurred by edge `e` at vertex `w` (`0` if `w` is not an endpoint of `e`). -/
@[expose] def ActivationEdge.costAt (e : ActivationEdge) (w : ℕ) : ℕ :=
  if w = e.u then e.costU else if w = e.v then e.costV else 0

/-- At endpoint `u`, `costAt` returns `costU`. -/
@[simp]
theorem ActivationEdge.costAt_u (e : ActivationEdge) : e.costAt e.u = e.costU := by
  simp [costAt]

/-- At endpoint `v` (distinct from `u`), `costAt` returns `costV`. -/
@[simp]
theorem ActivationEdge.costAt_v (e : ActivationEdge) (huv : e.u ≠ e.v) :
    e.costAt e.v = e.costV := by
  simp [costAt, huv.symm]

/-- At a non-endpoint `w`, `costAt` is `0`. -/
theorem ActivationEdge.costAt_of_ne (e : ActivationEdge) {w : ℕ} (hu : w ≠ e.u) (hv : w ≠ e.v) :
    e.costAt w = 0 := by
  simp [costAt, hu, hv]

/-- At `w = e.u`, `costAt` returns `e.costU`. -/
theorem ActivationEdge.costAt_of_eq_u (e : ActivationEdge) {w : ℕ} (h : w = e.u) :
    e.costAt w = e.costU := by
  subst h; exact e.costAt_u

/-- At `w = e.v` with `w ≠ e.u`, `costAt` returns `e.costV`. -/
theorem ActivationEdge.costAt_of_ne_u_eq_v (e : ActivationEdge) {w : ℕ}
    (hu : w ≠ e.u) (hv : w = e.v) : e.costAt w = e.costV := by
  subst hv; exact e.costAt_v hu.symm

/-- If `e.costAt w ≠ 0`, then `w` is an endpoint of `e`. -/
theorem ActivationEdge.eq_u_or_eq_v_of_costAt_ne_zero (e : ActivationEdge) {w : ℕ}
    (h : e.costAt w ≠ 0) : w = e.u ∨ w = e.v := by
  by_contra hne
  push Not at hne
  exact h (e.costAt_of_ne hne.1 hne.2)

/-- An instance of *Activation $k$-DP* / *Activation $k$-EDP*: a finite multigraph on
`{0, ..., numVerts - 1}` with activation-cost edges and terminal pair `(s, t)`. -/
@[ext]
structure ActivationInstance where
  /-- Number of vertices `|V|`. -/
  numVerts : ℕ
  /-- Edge list of the multigraph (parallel edges allowed). -/
  edges : List ActivationEdge
  /-- Source vertex `s`. -/
  s : ℕ
  /-- Sink vertex `t`. -/
  t : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `ActivationInstance` with unary vertex count/terminals and framed edge list. -/
enc_structure encActivationInstance : ActivationInstance where
  numVerts : encUnary, edges : (encList encActivationEdge), s : encUnary, t : encUnary

/-- Encoding of an edge-index list using unary indices. -/
abbrev encEdgeList : List ℕ ↪ List Bool := encList encUnary

/-- Encoding of an optional edge-index list. -/
abbrev encOptEdgeList : Option (List ℕ) ↪ List Bool := encOption encEdgeList

/-- Length upper bound for `encEdgeList (x :: xs)`. -/
theorem length_encEdgeList_cons_le (x : ℕ) (xs : List ℕ) :
    (encEdgeList (x :: xs)).length ≤ 2 * x + 2 + (encEdgeList xs).length := by
  dsimp only [encEdgeList]; enc_len

/-- Length upper bound for `encEdgeList [x]`. -/
theorem length_encEdgeList_singleton_le (x : ℕ) :
    (encEdgeList [x]).length ≤ 2 * x + 3 := by
  dsimp only [encEdgeList]; enc_len

namespace ActivationInstance

/-- An `ActivationInstance` is valid when `s, t < numVerts`, `s ≠ t`, and every edge connects two
distinct vertices `< numVerts`. -/
structure Valid (I : ActivationInstance) : Prop where
  /-- Source vertex is in bounds. -/
  s_lt : I.s < I.numVerts
  /-- Sink vertex is in bounds. -/
  t_lt : I.t < I.numVerts
  /-- Source and sink are distinct. -/
  s_ne_t : I.s ≠ I.t
  /-- Every edge has distinct in-bounds endpoints. -/
  edges_valid : ∀ e ∈ I.edges, e.u < I.numVerts ∧ e.v < I.numVerts ∧ e.u ≠ e.v

/-- Canonical source vertex as `Fin I.numVerts` for a valid instance. -/
@[expose] def srcFin {I : ActivationInstance} (h : I.Valid) : Fin I.numVerts := ⟨I.s, h.s_lt⟩

/-- Canonical sink vertex as `Fin I.numVerts` for a valid instance. -/
@[expose] def dstFin {I : ActivationInstance} (h : I.Valid) : Fin I.numVerts := ⟨I.t, h.t_lt⟩

/-- Underlying natural-number index of `srcFin`. -/
@[simp]
theorem val_srcFin {I : ActivationInstance} (h : I.Valid) : (I.srcFin h).val = I.s :=
  rfl

/-- Underlying natural-number index of `dstFin`. -/
@[simp]
theorem val_dstFin {I : ActivationInstance} (h : I.Valid) : (I.dstFin h).val = I.t :=
  rfl

/-- Convert a list of edge indices into a `Finset (Fin I.edges.length)` keeping in-bounds
indices. -/
def edgeFinset (I : ActivationInstance) (L : List ℕ) : Finset (Fin I.edges.length) :=
  Finset.univ.filter fun i : Fin I.edges.length => i.val ∈ L

/-- Membership characterization for `edgeFinset`. -/
@[simp]
theorem mem_edgeFinset {I : ActivationInstance} {L : List ℕ} {i : Fin I.edges.length} :
    i ∈ I.edgeFinset L ↔ i.val ∈ L := by
  simp [edgeFinset]

/-- The Mathlib `Graph (Fin I.numVerts) (Fin I.edges.length)` induced by an edge subset `F`. -/
def toGraph (I : ActivationInstance) (F : Set (Fin I.edges.length)) :
    Graph (Fin I.numVerts) (Fin I.edges.length) where
  vertexSet := Set.univ
  IsLink i x y :=
    i ∈ F ∧
    ((x.val = I.edges[i].u ∧ y.val = I.edges[i].v) ∨
     (x.val = I.edges[i].v ∧ y.val = I.edges[i].u))
  isLink_symm := by
    intro i _
    exact ⟨fun x y h => ⟨h.1, h.2.elim (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)
      (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro i x y v w h1 h2
    rcases h1.2 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases h2.2 with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · left; exact Fin.ext (hx.trans hv.symm)
    · right; exact Fin.ext (hx.trans hw.symm)
    · right; exact Fin.ext (hx.trans hw.symm)
    · left; exact Fin.ext (hx.trans hv.symm)
  left_mem_of_isLink := fun _ _ _ _ => Set.mem_univ _

/-- Link characterization in `I.toGraph F`. -/
theorem toGraph_isLink_iff (I : ActivationInstance) (F : Set (Fin I.edges.length))
    (i : Fin I.edges.length) (x y : Fin I.numVerts) :
    (I.toGraph F).IsLink i x y ↔
      i ∈ F ∧
      ((x.val = I.edges[i].u ∧ y.val = I.edges[i].v) ∨
       (x.val = I.edges[i].v ∧ y.val = I.edges[i].u)) :=
  Iff.rfl

/-- Every vertex belongs to the vertex set of `I.toGraph F`. -/
@[simp]
theorem toGraph_vertexSet (I : ActivationInstance) (F : Set (Fin I.edges.length)) :
    (I.toGraph F).vertexSet = Set.univ := by
  rfl

/-- Monotonicity of `toGraph` in the edge set. -/
theorem toGraph_mono (I : ActivationInstance) {F₁ F₂ : Set (Fin I.edges.length)}
    (h : F₁ ⊆ F₂) : I.toGraph F₁ ≤ I.toGraph F₂ where
  vertexSet_mono := le_rfl
  isLink_mono := fun _ _ _ hlink => ⟨h hlink.1, hlink.2⟩

/-- Optimal activation level `ℓ_F(v) = max {c_e^v : e ∈ δ_F(v)}` (with `max ∅ = 0`) at `v`. -/
def levelAt (I : ActivationInstance) (F : Finset (Fin I.edges.length)) (v : Fin I.numVerts) : ℕ :=
  F.sup fun i => (I.edges[i]).costAt v.val

/-- Activation cost `ℓ_F(S) = ∑_{v ∈ S} ℓ_F(v)` incurred by `F` on vertex subset `S`. -/
def actCostOn (I : ActivationInstance) (F : Finset (Fin I.edges.length))
    (S : Finset (Fin I.numVerts)) : ℕ :=
  ∑ v ∈ S, I.levelAt F v

/-- Total activation cost `ℓ_F(V) = ∑_{v ∈ V} ℓ_F(v)` of edge subset `F`. -/
def actCost (I : ActivationInstance) (F : Finset (Fin I.edges.length)) : ℕ :=
  I.actCostOn F Finset.univ

/-- `actCostOn` as a sum over `S`. -/
theorem actCostOn_eq_sum (I : ActivationInstance) (F : Finset (Fin I.edges.length))
    (S : Finset (Fin I.numVerts)) :
    I.actCostOn F S = ∑ v ∈ S, I.levelAt F v := by
  rfl

/-- `actCost` as a sum over all vertices. -/
theorem actCost_eq_sum (I : ActivationInstance) (F : Finset (Fin I.edges.length)) :
    I.actCost F = ∑ v : Fin I.numVerts, I.levelAt F v := by
  rfl

/-- `levelAt` of the empty edge set is `0`. -/
@[simp]
theorem levelAt_empty (I : ActivationInstance) (v : Fin I.numVerts) :
    I.levelAt ∅ v = 0 := by
  simp [levelAt]

/-- `actCost` of the empty edge set is `0`. -/
@[simp]
theorem actCost_empty (I : ActivationInstance) : I.actCost ∅ = 0 := by
  simp [actCost, actCostOn]

/-- Upper-bound characterization of `levelAt`. -/
theorem levelAt_le_iff (I : ActivationInstance) (F : Finset (Fin I.edges.length))
    (v : Fin I.numVerts) (l : ℕ) :
    I.levelAt F v ≤ l ↔ ∀ i ∈ F, (I.edges[i]).costAt v.val ≤ l := by
  simp [levelAt]

/-- Lower bound from a single edge in `F`. -/
theorem costAt_le_levelAt (I : ActivationInstance) {F : Finset (Fin I.edges.length)}
    {i : Fin I.edges.length} (hi : i ∈ F) (v : Fin I.numVerts) :
    (I.edges[i]).costAt v.val ≤ I.levelAt F v :=
  Finset.le_sup (f := fun j : Fin I.edges.length => (I.edges[j]).costAt v.val) hi

/-- Monotonicity of `levelAt` in the edge set. -/
@[gcongr]
theorem levelAt_mono (I : ActivationInstance) {F₁ F₂ : Finset (Fin I.edges.length)}
    (h : F₁ ⊆ F₂) (v : Fin I.numVerts) : I.levelAt F₁ v ≤ I.levelAt F₂ v :=
  Finset.sup_mono h

/-- Monotonicity of `actCostOn` in the edge set. -/
@[gcongr]
theorem actCostOn_mono (I : ActivationInstance) {F₁ F₂ : Finset (Fin I.edges.length)}
    (h : F₁ ⊆ F₂) (S : Finset (Fin I.numVerts)) : I.actCostOn F₁ S ≤ I.actCostOn F₂ S :=
  Finset.sum_le_sum fun v _ => I.levelAt_mono h v

/-- Monotonicity of `actCost` in the edge set. -/
@[gcongr]
theorem actCost_mono (I : ActivationInstance) {F₁ F₂ : Finset (Fin I.edges.length)}
    (h : F₁ ⊆ F₂) : I.actCost F₁ ≤ I.actCost F₂ :=
  I.actCostOn_mono h Finset.univ

/-- `levelAt` of a union is the maximum of the two levels. -/
theorem levelAt_union (I : ActivationInstance) (F₁ F₂ : Finset (Fin I.edges.length))
    (v : Fin I.numVerts) :
    I.levelAt (F₁ ∪ F₂) v = max (I.levelAt F₁ v) (I.levelAt F₂ v) :=
  Finset.sup_union

/-- Subadditivity of `levelAt` across edge unions. -/
theorem levelAt_union_le (I : ActivationInstance) (F₁ F₂ : Finset (Fin I.edges.length))
    (v : Fin I.numVerts) :
    I.levelAt (F₁ ∪ F₂) v ≤ I.levelAt F₁ v + I.levelAt F₂ v := by
  rw [levelAt_union]
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- Subadditivity of `actCost` across edge unions. -/
theorem actCost_union_le (I : ActivationInstance) (F₁ F₂ : Finset (Fin I.edges.length)) :
    I.actCost (F₁ ∪ F₂) ≤ I.actCost F₁ + I.actCost F₂ := by
  unfold actCost actCostOn
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => I.levelAt_union_le F₁ F₂ v

/-- A level assignment `l : Fin I.numVerts → ℕ` activates an edge `i` when both endpoints
satisfy `c_e^u ≤ l u` and `c_e^v ≤ l v` (§1, line 105). -/
def ActivatesEdge (I : ActivationInstance) (l : Fin I.numVerts → ℕ)
    (i : Fin I.edges.length) : Prop :=
  ∀ v : Fin I.numVerts, (I.edges[i]).costAt v.val ≤ l v

/-- A level assignment `l` activates an edge set `F` if it activates every edge in `F`. -/
def Activates (I : ActivationInstance) (l : Fin I.numVerts → ℕ)
    (F : Finset (Fin I.edges.length)) : Prop :=
  ∀ i ∈ F, I.ActivatesEdge l i

/-- Equivalence of the level-assignment and edge-set formulations (§1, lines 105–110):
`l` activates `F` iff `ℓ_F(v) ≤ l v` for every vertex `v`, and `ℓ_F` itself activates `F`,
so `ℓ_F(V)` is the minimum value `∑ v, l v` of a level assignment activating `F`. -/
theorem activates_iff_levelAt_le (I : ActivationInstance) (l : Fin I.numVerts → ℕ)
    (F : Finset (Fin I.edges.length)) :
    I.Activates l F ↔ ∀ v : Fin I.numVerts, I.levelAt F v ≤ l v := by
  simp only [Activates, ActivatesEdge, levelAt_le_iff]
  exact ⟨fun h v i hi => h i hi v, fun h i hi v => h v i hi⟩

/-- `ℓ_F` activates `F`, and every level assignment activating `F` has total value at least
`I.actCost F` (§1, lines 108–110). -/
theorem min_levelAssignment_eq_actCost (I : ActivationInstance)
    (F : Finset (Fin I.edges.length)) :
    I.Activates (I.levelAt F) F ∧
      ∀ l : Fin I.numVerts → ℕ, I.Activates l F → I.actCost F ≤ ∑ v : Fin I.numVerts, l v := by
  refine ⟨(I.activates_iff_levelAt_le _ F).2 fun _ => le_rfl, fun l hl => ?_⟩
  unfold actCost actCostOn
  exact Finset.sum_le_sum fun v _ => (I.activates_iff_levelAt_le l F).1 hl v

/-- Node-weighted special case (§1, lines 118–121): every edge incident to `v` has the same
activation cost `w v` at `v`. -/
def IsNodeWeighted (I : ActivationInstance) (w : Fin I.numVerts → ℕ) : Prop :=
  ∀ i : Fin I.edges.length, ∀ v : Fin I.numVerts,
    (v.val = I.edges[i].u ∨ v.val = I.edges[i].v) → (I.edges[i]).costAt v.val = w v

/-- Power-cost special case (§1, lines 123–126): every edge `e = uv` has symmetric activation
costs `c_e^u = c_e^v`. -/
def IsPowerCost (I : ActivationInstance) : Prop :=
  ∀ e ∈ I.edges, e.costU = e.costV

/-- Feasibility for *Activation 2-DP*: `F` contains two internally disjoint `st`-paths. -/
def IsFeasibleTwoDP (I : ActivationInstance) (h : I.Valid)
    (F : Finset (Fin I.edges.length)) : Prop :=
  HasTwoInternallyDisjointPaths (I.toGraph (F : Set (Fin I.edges.length)))
    (I.srcFin h) (I.dstFin h)

/-- Characterization of `ActivationInstance.IsFeasibleTwoDP`. -/
theorem isFeasibleTwoDP_iff (I : ActivationInstance) (h : I.Valid)
    (F : Finset (Fin I.edges.length)) :
    I.IsFeasibleTwoDP h F ↔
      HasTwoInternallyDisjointPaths (I.toGraph (F : Set (Fin I.edges.length)))
        (I.srcFin h) (I.dstFin h) :=
  Iff.rfl

/-- Feasibility for *Activation 2-EDP*: `F` contains two edge-disjoint `st`-paths. -/
def IsFeasibleTwoEDP (I : ActivationInstance) (h : I.Valid)
    (F : Finset (Fin I.edges.length)) : Prop :=
  HasTwoEdgeDisjointPaths (I.toGraph (F : Set (Fin I.edges.length)))
    (I.srcFin h) (I.dstFin h)

/-- Characterization of `ActivationInstance.IsFeasibleTwoEDP`. -/
theorem isFeasibleTwoEDP_iff (I : ActivationInstance) (h : I.Valid)
    (F : Finset (Fin I.edges.length)) :
    I.IsFeasibleTwoEDP h F ↔
      HasTwoEdgeDisjointPaths (I.toGraph (F : Set (Fin I.edges.length)))
        (I.srcFin h) (I.dstFin h) :=
  Iff.rfl

/-- Default sentinel edge for total list lookup. -/
private def defaultEdge : ActivationEdge := ⟨0, 0, 0, 0⟩

/-- Executable activation cost at vertex `v` for a list of edge indices `L`. -/
def levelAtList (I : ActivationInstance) (L : List ℕ) (v : ℕ) : ℕ :=
  L.foldl (fun acc idx =>
    if idx < I.edges.length then max acc ((I.edges.getD idx defaultEdge).costAt v)
    else acc) 0

/-- Executable total activation cost for a list of edge indices `L`. -/
def actCostList (I : ActivationInstance) (L : List ℕ) : ℕ :=
  ((List.range I.numVerts).map fun v => I.levelAtList L v).sum

private theorem foldl_max_levelAtList (I : ActivationInstance) (L : List ℕ) (v : ℕ) (init : ℕ) :
    L.foldl (fun acc idx =>
      if idx < I.edges.length then max acc ((I.edges.getD idx defaultEdge).costAt v)
      else acc) init =
      max init (I.levelAtList L v) := by
  induction L generalizing init with
  | nil => simp [levelAtList]
  | cons a t ih =>
    simp only [levelAtList, List.foldl_cons] at *
    by_cases ha : a < I.edges.length
    · simp only [ha, ↓reduceIte]
      rw [ih (max init _), ih (max 0 _), Nat.zero_max, Nat.max_assoc]
    · simp only [ha, ↓reduceIte]
      rw [ih init, ih 0, Nat.zero_max]

/-- `levelAtList` agrees with `levelAt` on `edgeFinset`. -/
theorem levelAtList_eq_levelAt (I : ActivationInstance) (L : List ℕ) (v : Fin I.numVerts) :
    I.levelAtList L v.val = I.levelAt (I.edgeFinset L) v := by
  apply le_antisymm
  · induction L with
    | nil => simp [levelAtList]
    | cons a t ih =>
      rw [levelAtList, List.foldl_cons]
      by_cases ha : a < I.edges.length
      · simp only [ha, ↓reduceIte]
        rw [foldl_max_levelAtList, Nat.zero_max]
        refine max_le ?_ (ih.trans (I.levelAt_mono
          (fun i hi => by simp only [mem_edgeFinset, List.mem_cons] at hi ⊢; right; exact hi) v))
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
        exact I.costAt_le_levelAt (i := ⟨a, ha⟩) (by simp) v
      · simp only [ha, ↓reduceIte]
        rw [foldl_max_levelAtList, Nat.zero_max]
        exact ih.trans (I.levelAt_mono
          (fun i hi => by simp only [mem_edgeFinset, List.mem_cons] at hi ⊢; right; exact hi) v)
  · rw [I.levelAt_le_iff]
    intro i hi
    rw [mem_edgeFinset] at hi
    induction L with
    | nil => simp at hi
    | cons a t ih =>
      rw [levelAtList, List.foldl_cons]
      rcases List.mem_cons.1 hi with rfl | ht
      · simp only [i.isLt, ↓reduceIte]
        rw [foldl_max_levelAtList, Nat.zero_max, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem i.isLt]
        exact le_max_left _ _
      · by_cases ha : a < I.edges.length
        · simp only [ha, ↓reduceIte]
          rw [foldl_max_levelAtList]
          exact le_trans (ih ht) (le_max_right _ _)
        · simp only [ha, ↓reduceIte]
          rw [foldl_max_levelAtList, Nat.zero_max]
          exact ih ht

/-- `actCostList` agrees with `actCost` on `edgeFinset`. -/
theorem actCostList_eq_actCost (I : ActivationInstance) (L : List ℕ) :
    I.actCostList L = I.actCost (I.edgeFinset L) := by
  unfold actCostList actCost actCostOn
  rw [← List.sum_ofFn (f := fun v : Fin I.numVerts => I.levelAt (I.edgeFinset L) v)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      I.levelAtList_eq_levelAt L ⟨i, hi1⟩]

/-- Normalize an edge-index list to a duplicate-free, in-bounds list of length
`≤ I.edges.length`. -/
def normalizeEdges (I : ActivationInstance) (L : List ℕ) : List ℕ :=
  (List.range I.edges.length).filter fun idx => L.any (· == idx)

/-- `normalizeEdges` preserves `edgeFinset`. -/
@[simp]
theorem edgeFinset_normalizeEdges (I : ActivationInstance) (L : List ℕ) :
    I.edgeFinset (I.normalizeEdges L) = I.edgeFinset L := by
  ext i
  simp [normalizeEdges, i.isLt]

/-- Every index in `normalizeEdges` is in bounds. -/
theorem lt_of_mem_normalizeEdges {I : ActivationInstance} {L : List ℕ} {idx : ℕ}
    (h : idx ∈ I.normalizeEdges L) : idx < I.edges.length := by
  simp only [normalizeEdges, List.mem_filter, List.mem_range] at h
  exact h.1

/-- `normalizeEdges` has length at most `I.edges.length`. -/
theorem length_normalizeEdges_le (I : ActivationInstance) (L : List ℕ) :
    (I.normalizeEdges L).length ≤ I.edges.length := by
  simpa [normalizeEdges] using List.length_filter_le (fun idx => L.any (· == idx))
    (List.range I.edges.length)

end ActivationInstance

/-! ### Augmentation instances and 3-cost Hamiltonian instances -/

/-- An instance of *Activation 2-DP Augmentation* (§1, lines 177–180): an activation multigraph
together with a zero-cost initial edge subset `zeroEdges` containing an `st`-path. -/
@[ext]
structure AugInstance where
  /-- Underlying activation multigraph. -/
  graph : ActivationInstance
  /-- Indices of zero-cost initial edges `E₀`. -/
  zeroEdges : List ℕ
  deriving DecidableEq, Repr

/-- Encoding of `AugInstance`. -/
enc_structure encAugInstance : AugInstance where
  graph : encActivationInstance, zeroEdges : encEdgeList

namespace AugInstance

/-- The initial zero-cost edge set `E₀` as a `Finset`. -/
def zeroSet (A : AugInstance) : Finset (Fin A.graph.edges.length) :=
  A.graph.edgeFinset A.zeroEdges

/-- Membership characterization for `AugInstance.zeroSet`. -/
@[simp]
theorem mem_zeroSet {A : AugInstance} {i : Fin A.graph.edges.length} :
    i ∈ A.zeroSet ↔ i.val ∈ A.zeroEdges := by
  simp [zeroSet]

/-- Validity of an *Activation 2-DP Augmentation* instance: the underlying graph is valid, all
initial edge indices are in bounds, and `G₀ = (V, E₀)` already connects `s` to `t`. -/
structure Valid (A : AugInstance) : Prop where
  /-- Underlying activation multigraph is valid. -/
  graph_valid : A.graph.Valid
  /-- All listed zero-cost edge indices are in bounds. -/
  zero_in_bounds : ∀ i ∈ A.zeroEdges, i < A.graph.edges.length
  /-- Initial zero-cost subgraph `G₀` contains an `st`-path. -/
  initial_reachable :
    (A.graph.toGraph (A.zeroSet : Set (Fin A.graph.edges.length))).Reachable
      (A.graph.srcFin graph_valid) (A.graph.dstFin graph_valid)

/-- Feasibility for *Activation 2-DP Augmentation*: `F ⊆ E \ E₀` and `G₀ ∪ F` contains two
internally disjoint `st`-paths. -/
def IsFeasible (A : AugInstance) (h : A.Valid)
    (F : Finset (Fin A.graph.edges.length)) : Prop :=
  Disjoint F A.zeroSet ∧
    HasTwoInternallyDisjointPaths
      (A.graph.toGraph ((A.zeroSet ∪ F : Finset _) : Set (Fin A.graph.edges.length)))
      (A.graph.srcFin h.graph_valid) (A.graph.dstFin h.graph_valid)

/-- Characterization of `AugInstance.IsFeasible`. -/
theorem isFeasible_iff (A : AugInstance) (h : A.Valid)
    (F : Finset (Fin A.graph.edges.length)) :
    A.IsFeasible h F ↔
      Disjoint F A.zeroSet ∧
        HasTwoInternallyDisjointPaths
          (A.graph.toGraph ((A.zeroSet ∪ F : Finset _) : Set (Fin A.graph.edges.length)))
          (A.graph.srcFin h.graph_valid) (A.graph.dstFin h.graph_valid) :=
  Iff.rfl

end AugInstance

/-- An edge in *3-Cost Hamiltonian Activation 2-DP Augmentation* (§3, lines 385–436): endpoints
`u < v` on the Hamiltonian path `0 - 1 - ⋯ - n`, endpoint activation costs `costU, costV`, and
ordinary middle cost `midCost`. -/
@[ext]
structure ThreeCostEdge where
  /-- Left endpoint `u` on `0 - 1 - ⋯ - n`. -/
  u : ℕ
  /-- Right endpoint `v` on `0 - 1 - ⋯ - n` (with `u < v`). -/
  v : ℕ
  /-- Activation cost at `u`. -/
  costU : ℕ
  /-- Ordinary ("middle") edge cost `c(e)`. -/
  midCost : ℕ
  /-- Activation cost at `v`. -/
  costV : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `ThreeCostEdge` with unary endpoints and binary costs. -/
enc_structure encThreeCostEdge : ThreeCostEdge where
  u : encUnary, v : encUnary, costU : encNat, midCost : encNat, costV : encNat

/-- Activation cost of a 3-cost edge `e` at vertex `w`. -/
@[expose] def ThreeCostEdge.costAt (e : ThreeCostEdge) (w : ℕ) : ℕ :=
  if w = e.u then e.costU else if w = e.v then e.costV else 0

/-- At `e.u`, `costAt` is `e.costU`. -/
@[simp]
theorem ThreeCostEdge.costAt_u (e : ThreeCostEdge) : e.costAt e.u = e.costU := by
  simp [costAt]

/-- At `e.v` (when `e.u ≠ e.v`), `costAt` is `e.costV`. -/
@[simp]
theorem ThreeCostEdge.costAt_v (e : ThreeCostEdge) (huv : e.u ≠ e.v) :
    e.costAt e.v = e.costV := by
  simp [costAt, huv.symm]

/-- At a non-endpoint `w`, `costAt` is `0`. -/
theorem ThreeCostEdge.costAt_of_ne (e : ThreeCostEdge) {w : ℕ} (hu : w ≠ e.u) (hv : w ≠ e.v) :
    e.costAt w = 0 := by
  simp [costAt, hu, hv]

/-- At `w = e.u`, `costAt` returns `e.costU`. -/
theorem ThreeCostEdge.costAt_of_eq_u (e : ThreeCostEdge) {w : ℕ} (h : w = e.u) :
    e.costAt w = e.costU := by
  subst h; exact e.costAt_u

/-- At `w = e.v` with `w ≠ e.u`, `costAt` returns `e.costV`. -/
theorem ThreeCostEdge.costAt_of_ne_u_eq_v (e : ThreeCostEdge) {w : ℕ}
    (hu : w ≠ e.u) (hv : w = e.v) : e.costAt w = e.costV := by
  subst hv; exact e.costAt_v hu.symm

/-- If `e.costAt w ≠ 0`, then `w` is an endpoint of `e`. -/
theorem ThreeCostEdge.eq_u_or_eq_v_of_costAt_ne_zero (e : ThreeCostEdge) {w : ℕ}
    (h : e.costAt w ≠ 0) : w = e.u ∨ w = e.v := by
  by_contra hne
  push Not at hne
  exact h (e.costAt_of_ne hne.1 hne.2)

/-- An instance of *3-Cost Hamiltonian Activation 2-DP Augmentation* (§3, lines 427–436):
vertex set `{0, 1, ..., n}` with zero-cost Hamiltonian `(0, n)`-path `P = 0 - 1 - ⋯ - n` and
augmenting edges `edges` outside `P` with three costs `(costU, midCost, costV)`. -/
@[ext]
structure ThreeCostInstance where
  /-- Length `n` of the Hamiltonian path `0 - 1 - ⋯ - n` (`n + 1` vertices). -/
  n : ℕ
  /-- List of augmenting 3-cost edges outside `P` (parallel edges allowed). -/
  edges : List ThreeCostEdge
  deriving DecidableEq, Repr

/-- Encoding of `ThreeCostInstance`. -/
enc_structure encThreeCostInstance : ThreeCostInstance where
  n : encUnary, edges : (encList encThreeCostEdge)

namespace ThreeCostInstance

/-- Validity of a `ThreeCostInstance`: `1 ≤ n` and every augmenting edge has `u < v ≤ n`. -/
structure Valid (I : ThreeCostInstance) : Prop where
  /-- The Hamiltonian path has at least one edge (`s = 0 ≠ n = t`). -/
  n_pos : 1 ≤ I.n
  /-- Every edge is oriented strictly forward along `0 < 1 < ⋯ < n`. -/
  edges_valid : ∀ e ∈ I.edges, e.u < e.v ∧ e.v ≤ I.n

/-- Convert a list of edge indices to a `Finset (Fin I.edges.length)`. -/
def edgeFinset (I : ThreeCostInstance) (L : List ℕ) : Finset (Fin I.edges.length) :=
  Finset.univ.filter fun i : Fin I.edges.length => i.val ∈ L

/-- Membership characterization for `ThreeCostInstance.edgeFinset`. -/
@[simp]
theorem mem_edgeFinset {I : ThreeCostInstance} {L : List ℕ} {i : Fin I.edges.length} :
    i ∈ I.edgeFinset L ↔ i.val ∈ L := by
  simp [edgeFinset]

/-- The Mathlib multigraph `P ∪ F` on `Fin (I.n + 1)` with edge type `Fin I.n ⊕ Fin I.edges.length`:
`Sum.inl k` is the Hamiltonian path edge `{k, k + 1}` and `Sum.inr i` (`i ∈ F`) is augmenting
edge `I.edges[i]`. -/
def toAugGraph (I : ThreeCostInstance) (F : Set (Fin I.edges.length)) :
    Graph (Fin (I.n + 1)) (Fin I.n ⊕ Fin I.edges.length) where
  vertexSet := Set.univ
  IsLink e x y :=
    match e with
    | Sum.inl k =>
      (x.val = k.val ∧ y.val = k.val + 1) ∨ (x.val = k.val + 1 ∧ y.val = k.val)
    | Sum.inr i =>
      i ∈ F ∧
      ((x.val = I.edges[i].u ∧ y.val = I.edges[i].v) ∨
       (x.val = I.edges[i].v ∧ y.val = I.edges[i].u))
  isLink_symm := by
    intro e _
    cases e with
    | inl k => exact ⟨fun x y h => h.elim (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)
        (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩)⟩
    | inr i => exact ⟨fun x y h => ⟨h.1, h.2.elim (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)
        (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h1 h2
    cases e with
    | inl k =>
      rcases h1 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases h2 with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · left; exact Fin.ext (hx.trans hv.symm)
      · right; exact Fin.ext (hx.trans hw.symm)
      · right; exact Fin.ext (hx.trans hw.symm)
      · left; exact Fin.ext (hx.trans hv.symm)
    | inr i =>
      rcases h1.2 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases h2.2 with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · left; exact Fin.ext (hx.trans hv.symm)
      · right; exact Fin.ext (hx.trans hw.symm)
      · right; exact Fin.ext (hx.trans hw.symm)
      · left; exact Fin.ext (hx.trans hv.symm)
  left_mem_of_isLink := fun _ _ _ _ => Set.mem_univ _

/-- Link characterization for `ThreeCostInstance.toAugGraph`. -/
theorem toAugGraph_isLink_inl (I : ThreeCostInstance) (F : Set (Fin I.edges.length))
    (k : Fin I.n) (x y : Fin (I.n + 1)) :
    (I.toAugGraph F).IsLink (Sum.inl k) x y ↔
      (x.val = k.val ∧ y.val = k.val + 1) ∨ (x.val = k.val + 1 ∧ y.val = k.val) :=
  Iff.rfl

/-- Link characterization for augmenting edges in `ThreeCostInstance.toAugGraph`. -/
theorem toAugGraph_isLink_inr (I : ThreeCostInstance) (F : Set (Fin I.edges.length))
    (i : Fin I.edges.length) (x y : Fin (I.n + 1)) :
    (I.toAugGraph F).IsLink (Sum.inr i) x y ↔
      i ∈ F ∧
      ((x.val = I.edges[i].u ∧ y.val = I.edges[i].v) ∨
       (x.val = I.edges[i].v ∧ y.val = I.edges[i].u)) :=
  Iff.rfl

/-- Every vertex lies in `(I.toAugGraph F).vertexSet`. -/
@[simp]
theorem toAugGraph_vertexSet (I : ThreeCostInstance) (F : Set (Fin I.edges.length)) :
    (I.toAugGraph F).vertexSet = Set.univ := by
  rfl

/-- Monotonicity of `toAugGraph` in `F`. -/
theorem toAugGraph_mono (I : ThreeCostInstance) {F₁ F₂ : Set (Fin I.edges.length)}
    (h : F₁ ⊆ F₂) : I.toAugGraph F₁ ≤ I.toAugGraph F₂ where
  vertexSet_mono := le_rfl
  isLink_mono := by
    intro e x y hlink
    cases e with
    | inl k => exact hlink
    | inr i => exact ⟨h hlink.1, hlink.2⟩

/-- Activation level `ℓ_F(v)` of edge set `F` at vertex `v : Fin (I.n + 1)`. -/
def levelAt (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) (v : Fin (I.n + 1)) : ℕ :=
  F.sup fun i => (I.edges[i]).costAt v.val

/-- Activation cost `ℓ_F(S)` of `F` on vertex subset `S`. -/
def actCostOn (I : ThreeCostInstance) (F : Finset (Fin I.edges.length))
    (S : Finset (Fin (I.n + 1))) : ℕ :=
  ∑ v ∈ S, I.levelAt F v

/-- Total activation cost `ℓ_F(V)` of `F`. -/
def actCost (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) : ℕ :=
  I.actCostOn F Finset.univ

/-- Ordinary middle cost `c(F) = ∑_{e ∈ F} c(e)`. -/
def midCostSum (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) : ℕ :=
  ∑ i ∈ F, I.edges[i].midCost

/-- Combined 3-cost objective `τ(F) = ℓ_F(V) + c(F)` (§3, line 430). -/
def totalCost (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) : ℕ :=
  I.actCost F + I.midCostSum F

/-- Feasibility of `F` for *3-Cost Hamiltonian Activation 2-DP Augmentation*: `P ∪ F` contains
two internally disjoint `(0, n)`-paths. -/
def IsFeasible (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) : Prop :=
  HasTwoInternallyDisjointPaths (I.toAugGraph (F : Set (Fin I.edges.length)))
    ⟨0, Nat.zero_lt_succ I.n⟩ ⟨I.n, Nat.lt_succ_self I.n⟩

/-- Characterization of `ThreeCostInstance.IsFeasible`. -/
theorem isFeasible_iff (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) :
    I.IsFeasible F ↔
      HasTwoInternallyDisjointPaths (I.toAugGraph (F : Set (Fin I.edges.length)))
        ⟨0, Nat.zero_lt_succ I.n⟩ ⟨I.n, Nat.lt_succ_self I.n⟩ :=
  Iff.rfl

/-- Combined 3-cost equation `τ(F) = ℓ_F(V) + c(F)`. -/
theorem totalCost_eq (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) :
    I.totalCost F = I.actCost F + I.midCostSum F := by
  rfl

/-- `actCost` is the sum of `levelAt` over all vertices. -/
theorem actCost_eq_sum (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) :
    I.actCost F = ∑ v : Fin (I.n + 1), I.levelAt F v := by
  rfl

/-- `actCostOn` is the sum of `levelAt` over `S`. -/
theorem actCostOn_eq_sum (I : ThreeCostInstance) (F : Finset (Fin I.edges.length))
    (S : Finset (Fin (I.n + 1))) :
    I.actCostOn F S = ∑ v ∈ S, I.levelAt F v := by
  rfl

/-- `midCostSum` is the sum of `midCost` over `F`. -/
theorem midCostSum_eq_sum (I : ThreeCostInstance) (F : Finset (Fin I.edges.length)) :
    I.midCostSum F = ∑ i ∈ F, I.edges[i].midCost := by
  rfl

/-- Optimal 3-cost value `opt ∈ ℕ∞` (`⊤` when infeasible). -/
noncomputable def optVal (I : ThreeCostInstance) : ℕ∞ :=
  ⨅ F : {F : Finset (Fin I.edges.length) // I.IsFeasible F}, (I.totalCost F.1 : ℕ∞)

/-- Characterization of `ThreeCostInstance.optVal`. -/
theorem optVal_eq (I : ThreeCostInstance) :
    I.optVal =
      ⨅ F : {F : Finset (Fin I.edges.length) // I.IsFeasible F}, (I.totalCost F.1 : ℕ∞) := by
  rfl

/-- `levelAt` of empty set is `0`. -/
@[simp]
theorem levelAt_empty (I : ThreeCostInstance) (v : Fin (I.n + 1)) :
    I.levelAt ∅ v = 0 := by
  simp [levelAt]

/-- Upper-bound characterization of `ThreeCostInstance.levelAt`. -/
theorem levelAt_le_iff (I : ThreeCostInstance) (F : Finset (Fin I.edges.length))
    (v : Fin (I.n + 1)) (l : ℕ) :
    I.levelAt F v ≤ l ↔ ∀ i ∈ F, (I.edges[i]).costAt v.val ≤ l := by
  simp [levelAt]

/-- Lower bound on `ThreeCostInstance.levelAt` from a member edge. -/
theorem costAt_le_levelAt (I : ThreeCostInstance) {F : Finset (Fin I.edges.length)}
    {i : Fin I.edges.length} (hi : i ∈ F) (v : Fin (I.n + 1)) :
    (I.edges[i]).costAt v.val ≤ I.levelAt F v :=
  Finset.le_sup (f := fun j : Fin I.edges.length => (I.edges[j]).costAt v.val) hi

/-- Monotonicity of `ThreeCostInstance.levelAt`. -/
@[gcongr]
theorem levelAt_mono (I : ThreeCostInstance) {F₁ F₂ : Finset (Fin I.edges.length)}
    (h : F₁ ⊆ F₂) (v : Fin (I.n + 1)) : I.levelAt F₁ v ≤ I.levelAt F₂ v :=
  Finset.sup_mono h

/-- Monotonicity of `ThreeCostInstance.totalCost`. -/
@[gcongr]
theorem totalCost_mono (I : ThreeCostInstance) {F₁ F₂ : Finset (Fin I.edges.length)}
    (h : F₁ ⊆ F₂) : I.totalCost F₁ ≤ I.totalCost F₂ := by
  unfold totalCost actCost actCostOn midCostSum
  exact Nat.add_le_add (Finset.sum_le_sum fun v _ => I.levelAt_mono h v)
    (Finset.sum_le_sum_of_subset h)

end ThreeCostInstance

/-! ### Formal problem-solvability and approximation specifications -/

/-- Exact polynomial-time solvability of *3-Cost Hamiltonian Activation 2-DP Augmentation*:
there exists a `ComputableInPolyTime` solver that, on every valid instance, returns `some L`
iff a feasible solution exists, and when feasible returns an optimal feasible solution. -/
def AdmitsPolyTimeExactThreeCost : Prop :=
  ∃ solve : ThreeCostInstance → Option (List ℕ),
    ComputableInPolyTime solve encThreeCostInstance encOptEdgeList ∧
    ∀ I : ThreeCostInstance, I.Valid →
      (∀ L, solve I = some L →
        I.IsFeasible (I.edgeFinset L) ∧
        ∀ F : Finset (Fin I.edges.length), I.IsFeasible F →
          I.totalCost (I.edgeFinset L) ≤ I.totalCost F) ∧
      (solve I = none → ∀ F : Finset (Fin I.edges.length), ¬ I.IsFeasible F)

/-- Characterization of `AdmitsPolyTimeExactThreeCost`. -/
theorem admitsPolyTimeExactThreeCost_iff :
    AdmitsPolyTimeExactThreeCost ↔
      ∃ solve : ThreeCostInstance → Option (List ℕ),
        ComputableInPolyTime solve encThreeCostInstance encOptEdgeList ∧
        ∀ I : ThreeCostInstance, I.Valid →
          (∀ L, solve I = some L →
            I.IsFeasible (I.edgeFinset L) ∧
            ∀ F : Finset (Fin I.edges.length), I.IsFeasible F →
              I.totalCost (I.edgeFinset L) ≤ I.totalCost F) ∧
          (solve I = none → ∀ F : Finset (Fin I.edges.length), ¬ I.IsFeasible F) :=
  Iff.rfl

/-- Exact polynomial-time solvability of *Activation 2-DP Augmentation* (§1, §3). -/
def AdmitsPolyTimeExactAug : Prop :=
  ∃ solve : AugInstance → Option (List ℕ),
    ComputableInPolyTime solve encAugInstance encOptEdgeList ∧
    ∀ (A : AugInstance) (hA : A.Valid),
      (∀ L, solve A = some L →
        A.IsFeasible hA (A.graph.edgeFinset L) ∧
        ∀ F : Finset (Fin A.graph.edges.length), A.IsFeasible hA F →
          A.graph.actCost (A.graph.edgeFinset L) ≤ A.graph.actCost F) ∧
      (solve A = none → ∀ F : Finset (Fin A.graph.edges.length), ¬ A.IsFeasible hA F)

/-- Characterization of `AdmitsPolyTimeExactAug`. -/
theorem admitsPolyTimeExactAug_iff :
    AdmitsPolyTimeExactAug ↔
      ∃ solve : AugInstance → Option (List ℕ),
        ComputableInPolyTime solve encAugInstance encOptEdgeList ∧
        ∀ (A : AugInstance) (hA : A.Valid),
          (∀ L, solve A = some L →
            A.IsFeasible hA (A.graph.edgeFinset L) ∧
            ∀ F : Finset (Fin A.graph.edges.length), A.IsFeasible hA F →
              A.graph.actCost (A.graph.edgeFinset L) ≤ A.graph.actCost F) ∧
          (solve A = none → ∀ F : Finset (Fin A.graph.edges.length), ¬ A.IsFeasible hA F) :=
  Iff.rfl

/-- Polynomial-time `(p / q)`-approximation for *Activation 2-DP* (with `0 < q ≤ p`, avoiding
division via `q * actCost sol ≤ p * actCost F`; ratio `1.5` is `p = 3, q = 2`). -/
def AdmitsPolyTimeApproxTwoDP (p q : ℕ) : Prop :=
  ∃ solve : ActivationInstance → Option (List ℕ),
    ComputableInPolyTime solve encActivationInstance encOptEdgeList ∧
    ∀ (I : ActivationInstance) (hI : I.Valid),
      (∀ L, solve I = some L →
        I.IsFeasibleTwoDP hI (I.edgeFinset L) ∧
        ∀ F : Finset (Fin I.edges.length), I.IsFeasibleTwoDP hI F →
          q * I.actCost (I.edgeFinset L) ≤ p * I.actCost F) ∧
      (solve I = none → ∀ F : Finset (Fin I.edges.length), ¬ I.IsFeasibleTwoDP hI F)

/-- Characterization of `AdmitsPolyTimeApproxTwoDP`. -/
theorem admitsPolyTimeApproxTwoDP_iff (p q : ℕ) :
    AdmitsPolyTimeApproxTwoDP p q ↔
      ∃ solve : ActivationInstance → Option (List ℕ),
        ComputableInPolyTime solve encActivationInstance encOptEdgeList ∧
        ∀ (I : ActivationInstance) (hI : I.Valid),
          (∀ L, solve I = some L →
            I.IsFeasibleTwoDP hI (I.edgeFinset L) ∧
            ∀ F : Finset (Fin I.edges.length), I.IsFeasibleTwoDP hI F →
              q * I.actCost (I.edgeFinset L) ≤ p * I.actCost F) ∧
          (solve I = none → ∀ F : Finset (Fin I.edges.length), ¬ I.IsFeasibleTwoDP hI F) :=
  Iff.rfl

/-- Polynomial-time `(p / q)`-approximation for *Activation 2-EDP* (`1.5` is `p = 3, q = 2`). -/
def AdmitsPolyTimeApproxTwoEDP (p q : ℕ) : Prop :=
  ∃ solve : ActivationInstance → Option (List ℕ),
    ComputableInPolyTime solve encActivationInstance encOptEdgeList ∧
    ∀ (I : ActivationInstance) (hI : I.Valid),
      (∀ L, solve I = some L →
        I.IsFeasibleTwoEDP hI (I.edgeFinset L) ∧
        ∀ F : Finset (Fin I.edges.length), I.IsFeasibleTwoEDP hI F →
          q * I.actCost (I.edgeFinset L) ≤ p * I.actCost F) ∧
      (solve I = none → ∀ F : Finset (Fin I.edges.length), ¬ I.IsFeasibleTwoEDP hI F)

/-- Characterization of `AdmitsPolyTimeApproxTwoEDP`. -/
theorem admitsPolyTimeApproxTwoEDP_iff (p q : ℕ) :
    AdmitsPolyTimeApproxTwoEDP p q ↔
      ∃ solve : ActivationInstance → Option (List ℕ),
        ComputableInPolyTime solve encActivationInstance encOptEdgeList ∧
        ∀ (I : ActivationInstance) (hI : I.Valid),
          (∀ L, solve I = some L →
            I.IsFeasibleTwoEDP hI (I.edgeFinset L) ∧
            ∀ F : Finset (Fin I.edges.length), I.IsFeasibleTwoEDP hI F →
              q * I.actCost (I.edgeFinset L) ≤ p * I.actCost F) ∧
          (solve I = none → ∀ F : Finset (Fin I.edges.length), ¬ I.IsFeasibleTwoEDP hI F) :=
  Iff.rfl

/-! ### Polynomial-time helper certificates for activation costs and normalization -/

/-- `ActivationEdge.costAt` is computable in polynomial time. -/
theorem computableInPolyTime_activationEdge_costAt :
    ComputableInPolyTime (fun p : ActivationEdge × ℕ => p.1.costAt p.2)
      (encPair encActivationEdge encUnary) encNat := by
  unfold ActivationEdge.costAt
  have hu : ComputableInPolyTime (fun p : ActivationEdge × ℕ => decide (p.2 = p.1.u))
      (encPair encActivationEdge encUnary) encBool := by
    have h := unary_beq (snd encActivationEdge encUnary)
      (encActivationEdge_u_polyTime (fst encActivationEdge encUnary))
    convert h using 1
  have hv : ComputableInPolyTime (fun p : ActivationEdge × ℕ => decide (p.2 = p.1.v))
      (encPair encActivationEdge encUnary) encBool := by
    have h := unary_beq (snd encActivationEdge encUnary)
      (encActivationEdge_v_polyTime (fst encActivationEdge encUnary))
    convert h using 1
  exact ite_decide hu
    (encActivationEdge_costU_polyTime (fst encActivationEdge encUnary))
    (ite_decide hv
      (encActivationEdge_costV_polyTime (fst encActivationEdge encUnary))
      (const 0))

/-- `ThreeCostEdge.costAt` is computable in polynomial time. -/
theorem computableInPolyTime_threeCostEdge_costAt :
    ComputableInPolyTime (fun p : ThreeCostEdge × ℕ => p.1.costAt p.2)
      (encPair encThreeCostEdge encUnary) encNat := by
  unfold ThreeCostEdge.costAt
  have hu : ComputableInPolyTime (fun p : ThreeCostEdge × ℕ => decide (p.2 = p.1.u))
      (encPair encThreeCostEdge encUnary) encBool := by
    have h := unary_beq (snd encThreeCostEdge encUnary)
      (encThreeCostEdge_u_polyTime (fst encThreeCostEdge encUnary))
    convert h using 1
  have hv : ComputableInPolyTime (fun p : ThreeCostEdge × ℕ => decide (p.2 = p.1.v))
      (encPair encThreeCostEdge encUnary) encBool := by
    have h := unary_beq (snd encThreeCostEdge encUnary)
      (encThreeCostEdge_v_polyTime (fst encThreeCostEdge encUnary))
    convert h using 1
  exact ite_decide hu
    (encThreeCostEdge_costU_polyTime (fst encThreeCostEdge encUnary))
    (ite_decide hv
      (encThreeCostEdge_costV_polyTime (fst encThreeCostEdge encUnary))
      (const 0))

/-- Polynomial-time certificate for `ActivationInstance.normalizeEdges`. -/
theorem computableInPolyTime_normalizeEdges :
    ComputableInPolyTime (fun p : ActivationInstance × List ℕ => p.1.normalizeEdges p.2)
      (encPair encActivationInstance encEdgeList) encEdgeList := by
  unfold ActivationInstance.normalizeEdges
  have hlen : ComputableInPolyTime
      (fun p : ActivationInstance × List ℕ => p.1.edges.length)
      (encPair encActivationInstance encEdgeList) encUnary :=
    (ComputableInPolyTime.length encActivationEdge).comp
      (encActivationInstance_edges_polyTime (fst encActivationInstance encEdgeList))
  have hrange : ComputableInPolyTime
      (fun p : ActivationInstance × List ℕ => List.range p.1.edges.length)
      (encPair encActivationInstance encEdgeList) encEdgeList :=
    ComputableInPolyTime.range.comp hlen
  have htest : ComputableInPolyTime
      (fun q : (ActivationInstance × List ℕ) × ℕ => q.1.2.any (· == q.2))
      (encPair (encPair encActivationInstance encEdgeList) encUnary) encBool := by
    refine ComputableInPolyTime.anyWithInput (encA := encUnary)
      (list := fun q : (ActivationInstance × List ℕ) × ℕ => q.1.2)
      (test := fun q x => x == q.2) ?_ ?_
    · exact (snd encActivationInstance encEdgeList).comp (fst _ _)
    · exact unary_beq (snd _ _) ((snd _ _).comp (fst _ _))
  exact filterWith htest id' hrange

/-- Polynomial-time certificate for `ActivationInstance.levelAtList`. -/
theorem computableInPolyTime_levelAtList :
    ComputableInPolyTime
      (fun p : (ActivationInstance × List ℕ) × ℕ => p.1.1.levelAtList p.1.2 p.2)
      (encPair (encPair encActivationInstance encEdgeList) encUnary) encNat := by
  unfold ActivationInstance.levelAtList
  let encIn := encPair (encPair encActivationInstance encEdgeList) encUnary
  let encPar := encPair encActivationInstance encUnary
  have hpar : ComputableInPolyTime
      (fun p : (ActivationInstance × List ℕ) × ℕ => (p.1.1, p.2)) encIn encPar :=
    ((fst encActivationInstance encEdgeList).comp (fst _ _)).prod (snd _ _)
  have hlist : ComputableInPolyTime
      (fun p : (ActivationInstance × List ℕ) × ℕ => p.1.2) encIn encEdgeList :=
    (snd encActivationInstance encEdgeList).comp (fst _ _)
  let stepFn : (ActivationInstance × ℕ) → ℕ → ℕ → ℕ :=
    fun par acc idx =>
      if idx < par.1.edges.length then
        max acc ((par.1.edges.getD idx ActivationInstance.defaultEdge).costAt par.2)
      else acc
  have hstep : ComputableInPolyTime
      (fun q : ((ActivationInstance × ℕ) × ℕ) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encNat) encUnary) encNat := by
    change ComputableInPolyTime
      (fun q : ((ActivationInstance × ℕ) × ℕ) × ℕ =>
        if q.2 < q.1.1.1.edges.length then
          max q.1.2 ((q.1.1.1.edges.getD q.2 ActivationInstance.defaultEdge).costAt q.1.1.2)
        else q.1.2)
      (encPair (encPair encPar encNat) encUnary) encNat
    have hedg : ComputableInPolyTime
        (fun q : ((ActivationInstance × ℕ) × ℕ) × ℕ => q.1.1.1.edges)
        (encPair (encPair encPar encNat) encUnary) (encList encActivationEdge) :=
      encActivationInstance_edges_polyTime
        ((fst encActivationInstance encUnary).comp ((fst encPar encNat).comp (fst _ _)))
    have hidx : ComputableInPolyTime
        (fun q : ((ActivationInstance × ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair encPar encNat) encUnary) encUnary := snd _ _
    have hlt : ComputableInPolyTime
        (fun q : ((ActivationInstance × ℕ) × ℕ) × ℕ => decide (q.2 < q.1.1.1.edges.length))
        (encPair (encPair encPar encNat) encUnary) encBool :=
      unary_lt' hidx ((ComputableInPolyTime.length encActivationEdge).comp hedg)
    have hget : ComputableInPolyTime
        (fun q : ((ActivationInstance × ℕ) × ℕ) × ℕ =>
          q.1.1.1.edges.getD q.2 ActivationInstance.defaultEdge)
        (encPair (encPair encPar encNat) encUnary) encActivationEdge :=
      listGetDWithInput hedg hidx ActivationInstance.defaultEdge
    have hacc : ComputableInPolyTime
        (fun q : ((ActivationInstance × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair encPar encNat) encUnary) encNat :=
      (snd encPar encNat).comp (fst _ _)
    have hcost : ComputableInPolyTime
        (fun q : ((ActivationInstance × ℕ) × ℕ) × ℕ =>
          (q.1.1.1.edges.getD q.2 ActivationInstance.defaultEdge).costAt q.1.1.2)
        (encPair (encPair encPar encNat) encUnary) encNat :=
      computableInPolyTime_activationEdge_costAt.comp
        (hget.prod ((snd encActivationInstance encUnary).comp
          ((fst encPar encNat).comp (fst _ _))))
    exact ite_decide hlt (binary_max' hacc hcost) hacc
  have hbound : PolyBounded (fun p : (ActivationInstance × List ℕ) × ℕ => (encIn p).length)
      (fun p => (encIn p).length) := PolyBounded.self
  refine (foldlWith_spec (encA := encUnary) (step := stepFn) hpar hlist (const 0) hstep
    (invariant := fun p _ acc => (encNat acc).length ≤ (encIn p).length)
    (fun p => by simp) ?_ hbound (fun _ _ _ _ h => h)).1
  intro p consumed acc idx _ hacc
  dsimp only [stepFn]
  by_cases ha : idx < p.1.1.edges.length
  · simp only [ha, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
    dsimp only [Option.getD_some]
    set e := p.1.1.edges[idx]
    rcases le_total acc (e.costAt p.2) with hle | hle
    · rw [max_eq_right hle]
      have hmem : e ∈ p.1.1.edges := List.getElem_mem ha
      have hle_edge : (encActivationEdge e).length ≤
          (encList encActivationEdge p.1.1.edges).length :=
        length_le_encList_of_mem encActivationEdge hmem
      have hcost_le : (encNat (e.costAt p.2)).length ≤ (encActivationEdge e).length := by
        unfold ActivationEdge.costAt
        split_ifs
        · exact encActivationEdge_costU_length_le e
        · exact encActivationEdge_costV_length_le e
        · simp
      have hedges_le := encActivationInstance_edges_length_le p.1.1
      have h1 := length_le_encPair_left encActivationInstance encEdgeList p.1
      have h2 := length_le_encPair_left (encPair encActivationInstance encEdgeList) encUnary p
      exact hcost_le.trans (hle_edge.trans (hedges_le.trans (h1.trans h2)))
    · rw [max_eq_left hle]
      exact hacc
  · simpa [ha] using hacc

/-- Polynomial-time certificate for `ActivationInstance.actCostList`. -/
theorem computableInPolyTime_actCostList :
    ComputableInPolyTime (fun p : ActivationInstance × List ℕ => p.1.actCostList p.2)
      (encPair encActivationInstance encEdgeList) encNat := by
  unfold ActivationInstance.actCostList
  have hrange : ComputableInPolyTime
      (fun p : ActivationInstance × List ℕ => List.range p.1.numVerts)
      (encPair encActivationInstance encEdgeList) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (encActivationInstance_numVerts_polyTime (fst encActivationInstance encEdgeList))
  have hmap : ComputableInPolyTime
      (fun p : ActivationInstance × List ℕ =>
        (List.range p.1.numVerts).map fun v => p.1.levelAtList p.2 v)
      (encPair encActivationInstance encEdgeList) (encList encNat) :=
    mapWith computableInPolyTime_levelAtList id' hrange
  exact binary_sum.comp hmap

end Papers.arxiv_2307_12646
