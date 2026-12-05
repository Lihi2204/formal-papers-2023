module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Trevyn Larson, Sarah Jones,
   Ray W. Simmonds, András Gyenis, Andrew Lucas, "Symplectic geometry and circuit quantization",
   arXiv:2304.08531 (v1), https://arxiv.org/abs/2304.08531, DOI:
   https://doi.org/10.1103/PRXQuantum.5.020309. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.TreePacking
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Graph Theory of Superconducting Circuits

This module formalizes Section 2.2 (`\label{sec:graph}`) and Appendix A.1 (`\label{app:gt}`) of
Andrew Osborne, Trevyn Larson, Sarah Jones, Ray W. Simmonds, András Gyenis, and Andrew Lucas,
*"Symplectic geometry and circuit quantization"* (`arXiv:2304.08531v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2304.08531».NodeChain`, `Papers.«arxiv-2304.08531».BranchChain`: integer 0-chains
  $\mathcal{D}(\mathcal{V})$ and 1-chains $\mathcal{D}(\mathcal{E})$.
* `Papers.«arxiv-2304.08531».fullIncidenceMatrix`: directed branch-to-node incidence matrix
  $A_{ev}$.
* `Papers.«arxiv-2304.08531».Circuit`, `Circuit.indEdges`, `Circuit.capSubgraph`,
  `Circuit.indSubgraph`, `Circuit.capOrientation`, `Circuit.capIncidenceMatrix`: connected
  circuits partitioned into capacitive and inductive branches, and capacitive incidence matrix
  $\Omega_{ev}$.
* `Papers.«arxiv-2304.08531».walkChain`, `Circuit.IsCapCycleChain`, `Circuit.capCycleChainSet`,
  `Circuit.indShuntedIslands`, `Circuit.capShuntedIslands`,
  `Papers.«arxiv-2304.08531».islandIndicator`, `Papers.«arxiv-2304.08531».islandIndicatorReal`:
  walk/cycle chains, inductively shunted islands $\Gamma_I$, capacitively shunted islands
  $\Gamma_C$, and island indicator vectors.
* `Papers.«arxiv-2304.08531».branchFluxOfNodeFlux`,
  `Papers.«arxiv-2304.08531».kvl_of_branchFluxOfNodeFlux`,
  `Papers.«arxiv-2304.08531».exists_nodeFlux_of_kvl`,
  `Papers.«arxiv-2304.08531».kirchhoffCurrentLaw_iff`: Kirchhoff's voltage and current laws.
* `Circuit.capIncidenceMatrix_left_ker_int_iff`, `Circuit.capIncidenceMatrix_left_ker_real_iff`,
  `Circuit.capIncidenceMatrix_right_ker_int_iff`, `Circuit.capIncidenceMatrix_right_ker_real_iff`,
  `Circuit.exists_unimodular_submatrix_capIncidenceMatrix`,
  `Circuit.rank_capIncidenceMatrix_eq`: nullspaces, unimodular submatrix, and rank of $\Omega$.
* `Circuit.capGenus`, `Circuit.capCycleRank`, `Circuit.capCycleRank_eq`,
  `Circuit.cyclomatic_identity`: topological genus $g$, cycle rank $b_1(C)$, and
  $g - 1 = b_1(C) - |\Gamma_I|$.
* `Papers.«arxiv-2304.08531».fig2Circuit`: concrete six-node, eight-branch circuit witness.

## Source correspondence

* Section 2.2 (`\label{sec:graph}`), Eqs. (2.8)–(2.11): `fullIncidenceMatrix`,
  `branchFluxOfNodeFlux`, `kvl_of_branchFluxOfNodeFlux`, `exists_nodeFlux_of_kvl`,
  `kirchhoffCurrentLaw_iff`, `Circuit.capIncidenceMatrix`.
* Appendix A.1 (`\label{app:gt}`), Definitions 1–4: `NodeChain`, `BranchChain`,
  `fullIncidenceMatrix`, `Circuit`, `Circuit.indEdges`, `Circuit.capSubgraph`,
  `Circuit.indSubgraph`, `Circuit.capOrientation`, `Circuit.capIncidenceMatrix`.
* Appendix A.1 (`\label{app:gt}`), Definitions 5–7: `walkChain`, `Circuit.IsCapCycleChain`,
  `Circuit.capCycleChainSet`, `Circuit.indShuntedIslands`, `Circuit.capShuntedIslands`,
  `islandIndicator`, `islandIndicatorReal`.
* Appendix A.1 (`\label{app:gt}`), Theorem 8 (`\label{thm110}`):
  `Circuit.capIncidenceMatrix_left_ker_int_iff`, `Circuit.capIncidenceMatrix_left_ker_real_iff`,
  `Circuit.capIncidenceMatrix_right_ker_int_iff`, `Circuit.capIncidenceMatrix_right_ker_real_iff`,
  `Circuit.exists_unimodular_submatrix_capIncidenceMatrix`, `Circuit.rank_capIncidenceMatrix_eq`.
* Appendix A.1 (`\label{app:gt}`), Corollary 9: `Circuit.capGenus`, `Circuit.capCycleRank`,
  `Circuit.capCycleRank_eq`, `Circuit.cyclomatic_identity` ($b_1(C)$ denotes the cycle space
  dimension $\dim_{\mathbb{R}} \mathrm{span}_{\mathbb{R}}(\Delta_C)$, written $|\Delta_C|$ in the
  source).
-/

@[expose] public section

open Set Function Matrix
open scoped Graph

namespace Papers.arxiv_2304_08531

/-! ### Chains, Directed Incidence Matrix, and Circuits -/

section ChainsAndIncidence

variable {α β : Type*}

/-- Integer 0-chains (formal integer linear combinations of vertices) on a multigraph `G`. -/
abbrev NodeChain (G : Graph α β) := V(G) →₀ ℤ

/-- Integer 1-chains (formal integer linear combinations of edges) on a multigraph `G`. -/
abbrev BranchChain (G : Graph α β) := E(G) →₀ ℤ

/-- The directed branch-to-node incidence matrix `A_{ev}` (`+1` at head, `-1` at tail, `0`
otherwise). -/
noncomputable def fullIncidenceMatrix {G : Graph α β} (o : G.Orientation)
    (R : Type*) [Ring R] : Matrix E(G) V(G) R := -(o.incidenceMatrix R)ᵀ

theorem fullIncidenceMatrix_def {G : Graph α β} (o : G.Orientation) (R : Type*) [Ring R] :
    fullIncidenceMatrix o R = -(o.incidenceMatrix R)ᵀ := rfl

@[simp, grind =]
theorem fullIncidenceMatrix_apply {G : Graph α β} {R : Type*} [Ring R] [DecidableEq α]
    (o : G.Orientation) (e : E(G)) (v : V(G)) :
    fullIncidenceMatrix o R e v =
      (if o.head e = v then (1 : R) else 0) - (if o.tail e = v then 1 else 0) := by
  rw [fullIncidenceMatrix_def, Matrix.neg_apply, Matrix.transpose_apply,
    o.incidenceMatrix_apply, neg_sub]

/-- For a nonloop edge (`o.tail e ≠ o.head e`), entry `(e, o.head e)` equals `1`. -/
theorem fullIncidenceMatrix_apply_head_of_ne {G : Graph α β} {R : Type*} [Ring R]
    (o : G.Orientation) {e : E(G)} (h : o.tail e ≠ o.head e) :
    fullIncidenceMatrix o R e (o.head e) = 1 := by
  rw [fullIncidenceMatrix_def, Matrix.neg_apply, Matrix.transpose_apply,
    o.incidenceMatrix_apply_head_of_ne h, neg_neg]

/-- For a nonloop edge (`o.tail e ≠ o.head e`), entry `(e, o.tail e)` equals `-1`. -/
theorem fullIncidenceMatrix_apply_tail_of_ne {G : Graph α β} {R : Type*} [Ring R]
    (o : G.Orientation) {e : E(G)} (h : o.tail e ≠ o.head e) :
    fullIncidenceMatrix o R e (o.tail e) = -1 := by
  rw [fullIncidenceMatrix_def, Matrix.neg_apply, Matrix.transpose_apply,
    o.incidenceMatrix_apply_tail_of_ne h]

/-- On a loopless multigraph, entry `(e, o.head e)` equals `1`. -/
theorem fullIncidenceMatrix_apply_head {G : Graph α β} {R : Type*} [Ring R] [G.Loopless]
    (o : G.Orientation) (e : E(G)) : fullIncidenceMatrix o R e (o.head e) = 1 := by
  rw [fullIncidenceMatrix_def, Matrix.neg_apply, Matrix.transpose_apply,
    o.incidenceMatrix_apply_head, neg_neg]

/-- On a loopless multigraph, entry `(e, o.tail e)` equals `-1`. -/
theorem fullIncidenceMatrix_apply_tail {G : Graph α β} {R : Type*} [Ring R] [G.Loopless]
    (o : G.Orientation) (e : E(G)) : fullIncidenceMatrix o R e (o.tail e) = -1 := by
  rw [fullIncidenceMatrix_def, Matrix.neg_apply, Matrix.transpose_apply,
    o.incidenceMatrix_apply_tail]

/-- Outside the endpoints of `e`, entry `(e, v)` of `fullIncidenceMatrix o R` is `0`. -/
theorem fullIncidenceMatrix_apply_of_ne {G : Graph α β} {R : Type*} [Ring R]
    (o : G.Orientation) {e : E(G)} {v : V(G)} (hh : o.head e ≠ v) (ht : o.tail e ≠ v) :
    fullIncidenceMatrix o R e v = 0 := by
  rw [fullIncidenceMatrix_def, Matrix.neg_apply, Matrix.transpose_apply,
    o.incidenceMatrix_apply_of_ne ht hh, neg_zero]

/-- Every loop row of `fullIncidenceMatrix o R` vanishes identically. -/
theorem fullIncidenceMatrix_apply_of_isLoopAt {G : Graph α β} {R : Type*} [Ring R]
    (o : G.Orientation) {e : E(G)} {x : α} (hl : G.IsLoopAt e.1 x) (v : V(G)) :
    fullIncidenceMatrix o R e v = 0 := by
  rw [fullIncidenceMatrix_def, Matrix.neg_apply, Matrix.transpose_apply,
    o.incidenceMatrix_apply_of_isLoopAt hl v, neg_zero]

/-- Every row of `fullIncidenceMatrix o R` sums to `0`. -/
theorem sum_fullIncidenceMatrix_row {G : Graph α β} {R : Type*} [Ring R] [Fintype V(G)]
    (o : G.Orientation) (e : E(G)) : ∑ v : V(G), fullIncidenceMatrix o R e v = 0 := by
  simp only [fullIncidenceMatrix_def, Matrix.neg_apply, Matrix.transpose_apply,
    Finset.sum_neg_distrib, o.sum_incidenceMatrix_col, neg_zero]

/-- Right multiplication of `fullIncidenceMatrix o R` by a vertex potential `φ` evaluates
head-minus-tail differences `φ (o.head e) - φ (o.tail e)`. -/
theorem fullIncidenceMatrix_mulVec_apply {G : Graph α β} {R : Type*} [Ring R] [Fintype V(G)]
    (o : G.Orientation) (φ : V(G) → R) (e : E(G)) :
    (fullIncidenceMatrix o R *ᵥ φ) e = φ (o.head e) - φ (o.tail e) := by
  classical
  simp only [mulVec, dotProduct, fullIncidenceMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Functoriality of `fullIncidenceMatrix` along ring homomorphisms. -/
theorem map_fullIncidenceMatrix {G : Graph α β} {R S : Type*} [Ring R] [Ring S]
    (o : G.Orientation) (f : R →+* S) :
    (fullIncidenceMatrix o R).map f = fullIncidenceMatrix o S := by
  ext e v; simp only [fullIncidenceMatrix_def, Matrix.map_apply, Matrix.neg_apply,
    Matrix.transpose_apply, map_neg, ← o.map_incidenceMatrix f]

/-- Restricting an orientation to `H ≤ G` restricts `fullIncidenceMatrix` to `E(H)` and `V(H)`. -/
theorem fullIncidenceMatrix_restrict_apply {G H : Graph α β} {R : Type*} [Ring R]
    (o : G.Orientation) (h : H ≤ G) (e : E(H)) (v : V(H)) :
    fullIncidenceMatrix (o.restrict h) R e v =
      fullIncidenceMatrix o R (Set.inclusion h.edgeSet_mono e)
        (Set.inclusion h.vertexSet_mono v) := by
  simp only [fullIncidenceMatrix_def, Matrix.neg_apply, Matrix.transpose_apply,
    o.incidenceMatrix_restrict_apply h]

end ChainsAndIncidence

/-! ### Circuit Structure and Capacitive / Inductive Subgraphs -/

section CircuitDefs

/-- An electrical circuit modeled as a connected directed multigraph partitioned into capacitive
branches `capEdges` and inductive branches `E(graph) \ capEdges`. -/
@[ext]
structure Circuit (α : Type*) (β : Type*) where
  /-- The underlying connected multigraph of the circuit. -/
  graph : Graph α β
  /-- The reference branch orientation of the circuit. -/
  orientation : graph.Orientation
  /-- The set of capacitive branches. -/
  capEdges : Set β
  /-- Every capacitive branch belongs to the edge set of `graph`. -/
  capEdges_subset : capEdges ⊆ E(graph)
  /-- The underlying circuit graph is connected. -/
  connected : graph.Connected

namespace Circuit

variable {α β : Type*} (C : Circuit α β)

/-- The set of inductive branches `E(C.graph) \ C.capEdges`. -/
def indEdges : Set β := E(C.graph) \ C.capEdges
theorem indEdges_def : C.indEdges = E(C.graph) \ C.capEdges := rfl
theorem indEdges_subset : C.indEdges ⊆ E(C.graph) := Set.sdiff_subset
theorem capEdges_union_indEdges : C.capEdges ∪ C.indEdges = E(C.graph) :=
  Set.union_sdiff_cancel C.capEdges_subset
theorem disjoint_capEdges_indEdges : Disjoint C.capEdges C.indEdges := disjoint_sdiff_self_right

/-- The capacitive subgraph `(V, C)` containing all circuit nodes and only capacitive edges. -/
def capSubgraph : Graph α β := C.graph.restrict C.capEdges
theorem capSubgraph_def : C.capSubgraph = C.graph.restrict C.capEdges := rfl

@[simp, grind =]
theorem vertexSet_capSubgraph : V(C.capSubgraph) = V(C.graph) := C.graph.vertexSet_restrict _

@[simp, grind =]
theorem edgeSet_capSubgraph : E(C.capSubgraph) = C.capEdges := by
  rw [capSubgraph_def, C.graph.edgeSet_restrict, Set.inter_eq_right.mpr C.capEdges_subset]

/-- The inductive subgraph `(V, I)` containing all circuit nodes and only inductive edges. -/
def indSubgraph : Graph α β := C.graph.restrict C.indEdges
theorem indSubgraph_def : C.indSubgraph = C.graph.restrict C.indEdges := rfl

@[simp, grind =]
theorem vertexSet_indSubgraph : V(C.indSubgraph) = V(C.graph) := C.graph.vertexSet_restrict _

@[simp, grind =]
theorem edgeSet_indSubgraph : E(C.indSubgraph) = C.indEdges := by
  rw [indSubgraph_def, C.graph.edgeSet_restrict, Set.inter_eq_right.mpr C.indEdges_subset]

/-- The orientation of the capacitive subgraph induced by `C.orientation`. -/
def capOrientation : C.capSubgraph.Orientation := C.orientation.restrict C.graph.restrict_le

/-- The reduced (capacitive) incidence matrix `Ω_{ev}` of the circuit over a ring `R`. -/
noncomputable def capIncidenceMatrix (R : Type*) [Ring R] :
    Matrix E(C.capSubgraph) V(C.capSubgraph) R := fullIncidenceMatrix C.capOrientation R

theorem capIncidenceMatrix_def (R : Type*) [Ring R] :
    C.capIncidenceMatrix R = fullIncidenceMatrix C.capOrientation R := rfl

@[simp, grind =]
theorem capIncidenceMatrix_apply {R : Type*} [Ring R] [DecidableEq α]
    (e : E(C.capSubgraph)) (v : V(C.capSubgraph)) :
    C.capIncidenceMatrix R e v =
      (if C.capOrientation.head e = v then (1 : R) else 0) -
        (if C.capOrientation.tail e = v then 1 else 0) :=
  fullIncidenceMatrix_apply C.capOrientation e v

theorem map_capIncidenceMatrix {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    (C.capIncidenceMatrix R).map f = C.capIncidenceMatrix S :=
  map_fullIncidenceMatrix C.capOrientation f

end Circuit

end CircuitDefs

/-! ### Walk Chains, Cycle Chains, and Shunted Islands -/

section WalkChainsAndIslands

variable {α β : Type*}

/-- The signed branch chain `E(G) → ℤ` associated to a walk `p : G.Walk u w` under orientation
`o` (`+1` along orientation, `-1` against). -/
noncomputable def walkChain {G : Graph α β} [DecidableEq β] (o : G.Orientation)
    {u w : α} (p : G.Walk u w) : E(G) → ℤ :=
  match p with
  | .nil => 0
  | .cons' x y _ e h q =>
    (by
      classical
      exact if (o.tail ⟨e, h.edge_mem⟩ : α) = x ∧ (o.head ⟨e, h.edge_mem⟩ : α) = y
        then Pi.single ⟨e, h.edge_mem⟩ 1
        else -Pi.single ⟨e, h.edge_mem⟩ 1) + walkChain o q

@[simp, grind =]
theorem walkChain_nil {G : Graph α β} [DecidableEq β] (o : G.Orientation) (u : α) :
    walkChain o (Graph.Walk.nil : G.Walk u u) = 0 := rfl

@[simp, grind =]
theorem walkChain_cons {G : Graph α β} [DecidableEq α] [DecidableEq β] (o : G.Orientation)
    {u v w : α} (e : β) (h : G.IsLink e u v) (q : G.Walk v w) :
    walkChain o (Graph.Walk.cons e h q) =
      (if (o.tail ⟨e, h.edge_mem⟩ : α) = u ∧ (o.head ⟨e, h.edge_mem⟩ : α) = v
        then Pi.single ⟨e, h.edge_mem⟩ 1
        else -Pi.single ⟨e, h.edge_mem⟩ 1) + walkChain o q := by
  dsimp [walkChain]; congr 1; split_ifs <;> rfl

/-- Walk chains are additive under walk concatenation. -/
theorem walkChain_append {G : Graph α β} [DecidableEq β] (o : G.Orientation)
    {u v w : α} (p : G.Walk u v) (q : G.Walk v w) :
    walkChain o (p.append q) = walkChain o p + walkChain o q := by
  classical
  induction p with
  | nil => simp
  | cons e h p ih => simp [ih, add_assoc]

/-- Walk chains vanish outside the edges traversed by the walk. -/
theorem walkChain_apply_eq_zero_of_notMem_edges {G : Graph α β} [DecidableEq β]
    (o : G.Orientation) {u w : α} (p : G.Walk u w) {e : E(G)} (he : e.1 ∉ p.edges) :
    walkChain o p e = 0 := by
  classical
  induction p with
  | nil => simp
  | @cons x y z f hf q ih =>
    rw [Graph.Walk.edges_cons, List.mem_cons, not_or] at he
    have hne : e ≠ ⟨f, hf.edge_mem⟩ := fun h ↦ he.1 (congrArg Subtype.val h)
    rw [walkChain_cons, Pi.add_apply, ih he.2, add_zero]
    split_ifs <;> simp [Pi.single_eq_of_ne hne]

/-- Reversing a path negates its walk chain. -/
theorem walkChain_reverse_of_isPath {G : Graph α β} [DecidableEq β] (o : G.Orientation)
    {u w : α} {p : G.Walk u w} (hp : p.IsPath) :
    walkChain o p.reverse = -walkChain o p := by
  classical
  induction p with
  | nil => simp
  | @cons x y z e h q ih =>
    have hq := (Graph.Walk.isPath_cons e h q).mp hp
    have hxy : x ≠ y := fun hEq ↦ hq.2 (hEq ▸ q.start_mem_support)
    rw [Graph.Walk.reverse_cons, walkChain_append, ih hq.1, Graph.IsLink.toWalk_eq_cons,
      walkChain_cons, walkChain_nil, add_zero, walkChain_cons, neg_add, add_comm]
    congr 1; let e' : E(G) := ⟨e, h.edge_mem⟩
    split_ifs with h1' h2'
    · exact absurd (h2'.1.symm.trans h1'.1) hxy
    · rw [neg_neg]
    · rfl
    · rcases h.eq_and_eq_or_eq_and_eq (o.isLink e') with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact absurd (And.intro ht.symm hh.symm)
          ‹¬ ((o.tail e' : α) = x ∧ (o.head e' : α) = y)›
      · exact absurd ⟨hh.symm, ht.symm⟩ h1'

/-- The algebraic boundary of a walk chain from `u` to `w` equals `|w⟩ - |u⟩`. -/
theorem walkChain_mul_fullIncidenceMatrix {G : Graph α β}
    [Fintype E(G)] [DecidableEq α] [DecidableEq β]
    (o : G.Orientation) {u w : α} (p : G.Walk u w) (hu : u ∈ V(G)) :
    walkChain o p ᵥ* fullIncidenceMatrix o ℤ =
      Pi.single (⟨w, p.end_mem_vertexSet hu⟩ : V(G)) 1 - Pi.single (⟨u, hu⟩ : V(G)) 1 := by
  induction p with
  | nil => ext v; simp
  | @cons u x w e h q ih =>
    have hx : x ∈ V(G) := h.right_mem; let e' : E(G) := ⟨e, h.edge_mem⟩
    have hstep : ((if (o.tail e' : α) = u ∧ (o.head e' : α) = x
        then Pi.single e' (1 : ℤ) else -Pi.single e' 1) ᵥ* fullIncidenceMatrix o ℤ) =
          Pi.single (⟨x, hx⟩ : V(G)) 1 - Pi.single (⟨u, hu⟩ : V(G)) 1 := by
      ext v; split_ifs with hcond
      · have ht : o.tail e' = ⟨u, hu⟩ := Subtype.ext hcond.1
        have hh : o.head e' = ⟨x, hx⟩ := Subtype.ext hcond.2
        simp [vecMul, dotProduct, fullIncidenceMatrix_apply, Pi.single_apply, ht, hh, eq_comm]
      · have hrev : (o.tail e' : α) = x ∧ (o.head e' : α) = u := by
          rcases (o.isLink e').eq_and_eq_or_eq_and_eq h with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact False.elim (hcond ⟨ht, hh⟩)
          · exact ⟨ht, hh⟩
        have ht : o.tail e' = ⟨x, hx⟩ := Subtype.ext hrev.1
        have hh : o.head e' = ⟨u, hu⟩ := Subtype.ext hrev.2
        simp [vecMul, dotProduct, fullIncidenceMatrix_apply, Pi.single_apply, ht, hh, eq_comm]
    rw [walkChain_cons, Matrix.add_vecMul, hstep, ih hx]; ext v; simp

/-- Every closed walk chain lies in the left kernel of `fullIncidenceMatrix o ℤ`. -/
theorem walkChain_mul_fullIncidenceMatrix_eq_zero {G : Graph α β}
    [Fintype E(G)] [DecidableEq β]
    (o : G.Orientation) {u : α} (p : G.Walk u u) :
    walkChain o p ᵥ* fullIncidenceMatrix o ℤ = 0 := by
  classical
  cases p with
  | nil => simp
  | cons e h q =>
    rw [walkChain_mul_fullIncidenceMatrix o (Graph.Walk.cons e h q) h.left_mem, sub_self]

/-- Predicate characterizing integer branch chains `E(C.capSubgraph) → ℤ` arising from simple
cycles in `C.capSubgraph`. -/
def Circuit.IsCapCycleChain (C : Circuit α β) [DecidableEq β]
    (α_vec : E(C.capSubgraph) → ℤ) : Prop :=
  ∃ (u : α) (p : C.capSubgraph.Walk u u), p.IsCycle ∧ α_vec = walkChain C.capOrientation p

theorem Circuit.isCapCycleChain_def (C : Circuit α β) [DecidableEq β]
    (α_vec : E(C.capSubgraph) → ℤ) :
    C.IsCapCycleChain α_vec ↔
      ∃ (u : α) (p : C.capSubgraph.Walk u u), p.IsCycle ∧ α_vec = walkChain C.capOrientation p :=
  Iff.rfl

/-- The set `Δ_C` of oriented cycle chains in the capacitive subgraph of `C`. -/
def Circuit.capCycleChainSet (C : Circuit α β) [DecidableEq β] :
    Set (E(C.capSubgraph) → ℤ) := {α_vec | C.IsCapCycleChain α_vec}

@[simp, grind =]
theorem Circuit.mem_capCycleChainSet_iff (C : Circuit α β) [DecidableEq β]
    (α_vec : E(C.capSubgraph) → ℤ) :
    α_vec ∈ C.capCycleChainSet ↔ C.IsCapCycleChain α_vec := Iff.rfl

/-- The real image of `C.capCycleChainSet` in `E(C.capSubgraph) → ℝ`. -/
noncomputable def Circuit.capCycleChainRealSet (C : Circuit α β) [DecidableEq β] :
    Set (E(C.capSubgraph) → ℝ) :=
  (fun (v : E(C.capSubgraph) → ℤ) (e : E(C.capSubgraph)) ↦ (v e : ℝ)) '' C.capCycleChainSet

/-- The inductively shunted islands `Γ_I` of `C` (connected components of `C.capSubgraph`). -/
def Circuit.indShuntedIslands (C : Circuit α β) : Set (Set α) := C.capSubgraph.componentPartition

theorem Circuit.indShuntedIslands_def (C : Circuit α β) :
    C.indShuntedIslands = C.capSubgraph.componentPartition := rfl

theorem Circuit.isVertexPartition_indShuntedIslands (C : Circuit α β) :
    C.capSubgraph.IsVertexPartition C.indShuntedIslands :=
  C.capSubgraph.isVertexPartition_componentPartition

/-- The capacitively shunted islands `Γ_C` of `C` (connected components of `C.indSubgraph`). -/
def Circuit.capShuntedIslands (C : Circuit α β) : Set (Set α) := C.indSubgraph.componentPartition

theorem Circuit.capShuntedIslands_def (C : Circuit α β) :
    C.capShuntedIslands = C.indSubgraph.componentPartition := rfl

theorem Circuit.isVertexPartition_capShuntedIslands (C : Circuit α β) :
    C.indSubgraph.IsVertexPartition C.capShuntedIslands :=
  C.indSubgraph.isVertexPartition_componentPartition

/-- Finiteness of capacitive-subgraph vertices inherited from the circuit graph. -/
instance Circuit.instFiniteVertexSetCapSubgraph (C : Circuit α β) [Finite V(C.graph)] :
    Finite V(C.capSubgraph) := by rw [C.vertexSet_capSubgraph]; infer_instance

/-- `Fintype` instance on capacitive-subgraph vertices inherited from `V(C.graph)`. -/
noncomputable instance Circuit.instFintypeVertexSetCapSubgraph (C : Circuit α β)
    [Fintype V(C.graph)] : Fintype V(C.capSubgraph) :=
  Fintype.ofEquiv V(C.graph)
    ⟨fun v ↦ ⟨v.1, Eq.mp (congrArg (v.1 ∈ ·) C.vertexSet_capSubgraph.symm) v.2⟩,
      fun v ↦ ⟨v.1, Eq.mp (congrArg (v.1 ∈ ·) C.vertexSet_capSubgraph) v.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Fintype` instance on capacitive-subgraph edges inherited from `E(C.graph)`. -/
noncomputable instance Circuit.instFintypeEdgeSetCapSubgraph (C : Circuit α β)
    [Fintype E(C.graph)] : Fintype E(C.capSubgraph) := by
  classical
  exact ((Set.toFinite E(C.graph)).subset (C.edgeSet_capSubgraph.symm ▸ C.capEdges_subset)).fintype

/-- `Fintype` instance on the partition of inductively shunted islands. -/
noncomputable instance Circuit.instFintypeIndShuntedIslands (C : Circuit α β)
    [Fintype V(C.graph)] : Fintype C.indShuntedIslands := by
  have _ : Finite V(C.capSubgraph) := Finite.of_fintype V(C.graph)
  exact C.isVertexPartition_indShuntedIslands.finite.fintype

/-- `Fintype` instance on the partition of capacitively shunted islands. -/
noncomputable instance Circuit.instFintypeCapShuntedIslands (C : Circuit α β)
    [Fintype V(C.graph)] : Fintype C.capShuntedIslands := by
  have _ : Finite V(C.indSubgraph) := by
    rw [C.vertexSet_indSubgraph]; exact Finite.of_fintype V(C.graph)
  exact C.isVertexPartition_capShuntedIslands.finite.fintype

/-- The number of inductively shunted islands equals `C.capSubgraph.componentCount`. -/
theorem Circuit.card_indShuntedIslands_eq_componentCount (C : Circuit α β) [Fintype V(C.graph)] :
    Fintype.card C.indShuntedIslands = C.capSubgraph.componentCount := by
  rw [← C.capSubgraph.ncard_componentPartition, ← C.indShuntedIslands_def,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Integer indicator vector `|U⟩ : V → ℤ` of a vertex subset `U ⊆ α` on a vertex subtype `V`. -/
noncomputable def islandIndicator {V : Set α} (U : Set α) (v : V) : ℤ :=
  @ite ℤ (v.1 ∈ U) (Classical.propDecidable _) 1 0

theorem islandIndicator_apply {V : Set α} (U : Set α) [DecidablePred (· ∈ U)] (v : V) :
    islandIndicator U v = if v.1 ∈ U then 1 else 0 := by dsimp [islandIndicator]; split_ifs <;> rfl

/-- Real indicator vector `V → ℝ` of a vertex subset `U ⊆ α` on a vertex subtype `V`. -/
noncomputable def islandIndicatorReal {V : Set α} (U : Set α) (v : V) : ℝ :=
  @ite ℝ (v.1 ∈ U) (Classical.propDecidable _) 1 0

theorem islandIndicatorReal_apply {V : Set α} (U : Set α) [DecidablePred (· ∈ U)] (v : V) :
    islandIndicatorReal U v = if v.1 ∈ U then 1 else 0 := by
  dsimp [islandIndicatorReal]; split_ifs <;> rfl

theorem islandIndicatorReal_eq_one_of_mem {V : Set α} {U : Set α} {v : V} (hv : v.1 ∈ U) :
    islandIndicatorReal U v = 1 := by classical simp [islandIndicatorReal, hv]

theorem islandIndicatorReal_eq_zero_of_notMem {V : Set α} {U : Set α} {v : V} (hv : v.1 ∉ U) :
    islandIndicatorReal U v = 0 := by classical simp [islandIndicatorReal, hv]

end WalkChainsAndIslands

/-! ### Kirchhoff's Voltage and Current Laws -/

section KirchhoffLaws

variable {α β : Type*}

/-- Branch fluxes `φ_e = φ (o.head e) - φ (o.tail e)` induced by node fluxes `φ : V(G) → ℝ`. -/
noncomputable def branchFluxOfNodeFlux {G : Graph α β} [Fintype V(G)]
    (o : G.Orientation) (φ : V(G) → ℝ) : E(G) → ℝ := fullIncidenceMatrix o ℝ *ᵥ φ

theorem branchFluxOfNodeFlux_def {G : Graph α β} [Fintype V(G)]
    (o : G.Orientation) (φ : V(G) → ℝ) :
    branchFluxOfNodeFlux o φ = fullIncidenceMatrix o ℝ *ᵥ φ := rfl

@[simp, grind =]
theorem branchFluxOfNodeFlux_apply {G : Graph α β} [Fintype V(G)]
    (o : G.Orientation) (φ : V(G) → ℝ) (e : E(G)) :
    branchFluxOfNodeFlux o φ e = φ (o.head e) - φ (o.tail e) :=
  fullIncidenceMatrix_mulVec_apply o φ e

/-- **Kirchhoff's Voltage Law (forward direction)**: branch fluxes derived from node fluxes
sum to zero around every closed walk. -/
theorem kvl_of_branchFluxOfNodeFlux {G : Graph α β}
    [Fintype V(G)] [Fintype E(G)] [DecidableEq β]
    (o : G.Orientation) (φ : V(G) → ℝ) {u : α} (p : G.Walk u u) :
    ∑ e : E(G), (walkChain o p e : ℝ) * branchFluxOfNodeFlux o φ e = 0 := by
  classical
  have hcast : (fun e : E(G) ↦ (walkChain o p e : ℝ)) ᵥ* fullIncidenceMatrix o ℝ = 0 := by
    ext v; have h0 := congrFun (walkChain_mul_fullIncidenceMatrix_eq_zero o p) v
    have hmap : ((walkChain o p ᵥ* fullIncidenceMatrix o ℤ) v : ℝ) =
        ((fun e : E(G) ↦ (walkChain o p e : ℝ)) ᵥ* fullIncidenceMatrix o ℝ) v := by
      simp [vecMul, dotProduct, fullIncidenceMatrix_apply]
    rw [← hmap, h0]; simp
  change dotProduct (fun e : E(G) ↦ (walkChain o p e : ℝ)) (fullIncidenceMatrix o ℝ *ᵥ φ) = 0
  rw [Matrix.dotProduct_mulVec, hcast, zero_dotProduct]

private noncomputable def walkWeightedSum {G : Graph α β} [Fintype E(G)] [DecidableEq β]
    (o : G.Orientation) (ψ : E(G) → ℝ) {u w : α} (p : G.Walk u w) : ℝ :=
  ∑ e : E(G), (walkChain o p e : ℝ) * ψ e

private theorem walkWeightedSum_nil {G : Graph α β} [Fintype E(G)] [DecidableEq β]
    (o : G.Orientation) (ψ : E(G) → ℝ) (u : α) :
    walkWeightedSum o ψ (Graph.Walk.nil : G.Walk u u) = 0 := by simp [walkWeightedSum]

private theorem walkWeightedSum_cons {G : Graph α β} [Fintype E(G)] [DecidableEq α] [DecidableEq β]
    (o : G.Orientation) (ψ : E(G) → ℝ) {u v w : α} (e : β) (h : G.IsLink e u v)
    (q : G.Walk v w) :
    walkWeightedSum o ψ (Graph.Walk.cons e h q) =
      (if (o.tail ⟨e, h.edge_mem⟩ : α) = u ∧ (o.head ⟨e, h.edge_mem⟩ : α) = v
        then 1 else -1) * ψ ⟨e, h.edge_mem⟩ + walkWeightedSum o ψ q := by
  dsimp [walkWeightedSum]; rw [walkChain_cons]
  let e' : E(G) := ⟨e, h.edge_mem⟩
  let step : E(G) → ℤ :=
    if (o.tail e' : α) = u ∧ (o.head e' : α) = v then Pi.single e' 1 else -Pi.single e' 1
  have hsplit : ∑ f : E(G), ((step + walkChain o q) f : ℝ) * ψ f =
      ∑ f : E(G), ((step f : ℝ) * ψ f + (walkChain o q f : ℝ) * ψ f) :=
    Finset.sum_congr rfl fun f _ ↦ by simp [add_mul]
  rw [hsplit, Finset.sum_add_distrib]; congr 1
  rw [Finset.sum_eq_single e']
  · dsimp [step, e']; split_ifs <;> simp
  · intro f _ hf; dsimp [step]; split_ifs <;> simp [Pi.single_eq_of_ne hf]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private theorem walkWeightedSum_append {G : Graph α β} [Fintype E(G)] [DecidableEq β]
    (o : G.Orientation) (ψ : E(G) → ℝ) {u v w : α} (p : G.Walk u v) (q : G.Walk v w) :
    walkWeightedSum o ψ (p.append q) = walkWeightedSum o ψ p + walkWeightedSum o ψ q := by
  dsimp [walkWeightedSum]; rw [walkChain_append, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ ↦ by simp [add_mul]

private noncomputable def forestUniquePath {F : Graph α β}
    {x y : α} (hr : F.Reachable x y) : F.Walk x y := hr.exists_isPath.choose

private theorem forestUniquePath_eq_of_isPath {G F : Graph α β} (hF : F.IsSpanningForest G)
    {x y : α} (hr : F.Reachable x y) {p : F.Walk x y} (hp : p.IsPath) :
    forestUniquePath hr = p := hF.isForest.eq_of_isPath hr.exists_isPath.choose_spec hp

private theorem forestUniquePath_step {G F : Graph α β} [Fintype E(G)] [DecidableEq β]
    (o : G.Orientation) (ψ : E(G) → ℝ) (hF : F.IsSpanningForest G)
    {x y z : α} {e : β} (hxy : F.Reachable x y) (he : F.IsLink e y z) :
    walkWeightedSum o ψ ((forestUniquePath (hxy.trans he.reachable)).mapLe hF.le) =
      walkWeightedSum o ψ ((forestUniquePath hxy).mapLe hF.le) +
        walkWeightedSum o ψ (he.mono hF.le).toWalk := by
  classical
  let p := forestUniquePath hxy; have hp : p.IsPath := hxy.exists_isPath.choose_spec
  by_cases hz : z ∈ p.support
  · let q := p.takeUntil z hz
    have hsym_path : he.symm.toWalk.IsPath :=
      he.symm.isPath_toWalk_iff.mpr fun hzy ↦ hF.isForest.loopless.not_isLoopAt e z (hzy ▸ he)
    have hp_eq : p = q.append he.symm.toWalk := by
      rw [← hF.isForest.eq_of_isPath (hp.dropUntil hz) hsym_path]
      exact (p.takeUntil_append_dropUntil hz).symm
    have hxz_eq : forestUniquePath (hxy.trans he.reachable) = q :=
      forestUniquePath_eq_of_isPath hF _ (hp.takeUntil hz)
    have hmap : p.mapLe hF.le = (q.mapLe hF.le).append (he.symm.mono hF.le).toWalk := by
      rw [hp_eq, Graph.Walk.mapLe_append, Graph.IsLink.toWalk_eq_cons, Graph.Walk.mapLe_cons,
        Graph.Walk.mapLe_nil, Graph.IsLink.toWalk_eq_cons]
    have hrev : walkWeightedSum o ψ (he.symm.mono hF.le).toWalk =
        -walkWeightedSum o ψ (he.mono hF.le).toWalk := by
      dsimp [walkWeightedSum]
      rw [← (he.mono hF.le).reverse_toWalk, walkChain_reverse_of_isPath o
        ((he.mono hF.le).isPath_toWalk_iff.mpr fun hyz ↦
          hF.isForest.loopless.not_isLoopAt e y (hyz ▸ he))]
      simp
    rw [hxz_eq, show (forestUniquePath hxy).mapLe hF.le = p.mapLe hF.le from rfl, hmap,
      walkWeightedSum_append, hrev]; ring
  · have hsupp : (p.append he.toWalk).support = p.support ++ [z] := by
      rw [Graph.Walk.support_append, Graph.IsLink.support_toWalk, List.tail_cons]
    have hp'_path : (p.append he.toWalk).IsPath := by
      rw [Graph.Walk.isPath_def, hsupp, List.nodup_append]
      exact ⟨hp.support_nodup, List.nodup_singleton z, fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact fun hEq ↦ hz (hEq ▸ ha)⟩
    have hxz_eq : forestUniquePath (hxy.trans he.reachable) = p.append he.toWalk :=
      forestUniquePath_eq_of_isPath hF _ hp'_path
    have hmap : (p.append he.toWalk).mapLe hF.le =
        (p.mapLe hF.le).append (he.mono hF.le).toWalk := by
      rw [Graph.Walk.mapLe_append, Graph.IsLink.toWalk_eq_cons, Graph.Walk.mapLe_cons,
        Graph.Walk.mapLe_nil, Graph.IsLink.toWalk_eq_cons]
    rw [hxz_eq, hmap, walkWeightedSum_append]

private theorem forestUniquePath_walk {G F : Graph α β} [Fintype E(G)] [DecidableEq β]
    (o : G.Orientation) (ψ : E(G) → ℝ) (hF : F.IsSpanningForest G)
    {x y z : α} (hxy : F.Reachable x y) (w : F.Walk y z) :
    walkWeightedSum o ψ ((forestUniquePath (hxy.trans (w.reachable hxy.right_mem))).mapLe hF.le) =
      walkWeightedSum o ψ ((forestUniquePath hxy).mapLe hF.le) +
        walkWeightedSum o ψ (w.mapLe hF.le) := by
  classical
  induction w with
  | nil => simp [walkWeightedSum_nil]
  | @cons a b c e he w' ih =>
    have h1 := forestUniquePath_step o ψ hF hxy he; have h2 := ih (hxy.trans he.reachable)
    simp only [Graph.Walk.mapLe_cons, Graph.IsLink.toWalk_eq_cons, walkWeightedSum_cons,
      walkWeightedSum_nil, add_zero] at h1 h2 ⊢; linarith

private theorem isLink_of_le_of_mem_edgeSet {G F : Graph α β} (hF : F ≤ G)
    {e : β} {u v : α} (heF : e ∈ E(F)) (heG : G.IsLink e u v) : F.IsLink e u v := by
  obtain ⟨x, y, hxy⟩ := F.exists_isLink_of_mem_edgeSet heF
  rcases (hxy.mono hF).eq_and_eq_or_eq_and_eq heG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hxy, hxy.symm]

/-- **Kirchhoff's Voltage Law (converse)**: on a finite multigraph `G`, any branch-flux assignment
`ψ : E(G) → ℝ` whose signed sum vanishes around every simple cycle arises from node fluxes
`φ : V(G) → ℝ`. -/
theorem exists_nodeFlux_of_kvl {G : Graph α β}
    [Fintype V(G)] [Fintype E(G)] [DecidableEq β]
    (o : G.Orientation) (ψ : E(G) → ℝ)
    (hkvl : ∀ (u : α) (p : G.Walk u u), p.IsCycle →
      ∑ e : E(G), (walkChain o p e : ℝ) * ψ e = 0) :
    ∃ φ : V(G) → ℝ, ψ = branchFluxOfNodeFlux o φ := by
  classical
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  let rootOf : F.ConnectedComponent → α := fun K ↦ K.property.nonempty.choose
  have hroot_mem : ∀ K : F.ConnectedComponent, rootOf K ∈ V(K.1) :=
    fun K ↦ K.property.nonempty.choose_spec
  have hreach_root : ∀ (v : V(G)),
      F.Reachable (rootOf (F.connectedComponentOf v.1 (hF.vertexSet_eq.symm ▸ v.2))) v.1 := by
    intro v; have hvF : v.1 ∈ V(F) := hF.vertexSet_eq.symm ▸ v.2
    let K := F.connectedComponentOf v.1 hvF
    exact (K.property.connected.reachable (hroot_mem K)
      (Graph.mem_vertexSet_connectedComponentOf_self hvF)).mono K.property.le
  let φ : V(G) → ℝ := fun v ↦
    walkWeightedSum o ψ ((forestUniquePath (hreach_root v)).mapLe hF.le)
  have hphi_eq : ∀ (w : V(G)) (K : F.ConnectedComponent) (hwK : w.1 ∈ V(K.1))
      (hrw : F.Reachable (rootOf K) w.1),
      φ w = walkWeightedSum o ψ ((forestUniquePath hrw).mapLe hF.le) := by
    intro w K hwK hrw
    have hK : F.connectedComponentOf w.1 (hF.vertexSet_eq.symm ▸ w.2) = K :=
      (K.eq_connectedComponentOf hwK).symm
    subst hK; dsimp [φ]
  refine ⟨φ, funext fun e ↦ ?_⟩; rw [branchFluxOfNodeFlux_apply]
  let u := o.tail e; let v := o.head e
  have heG : G.IsLink e.1 u.1 v.1 := o.isLink e
  have huvF : F.Reachable u.1 v.1 := hF.reachable_iff.mpr heG.reachable
  let K := F.connectedComponentOf u.1 (hF.vertexSet_eq.symm ▸ u.2)
  have huK : u.1 ∈ V(K.1) := Graph.mem_vertexSet_connectedComponentOf_self _
  have hvK : v.1 ∈ V(K.1) :=
    (Graph.mem_vertexSet_connectedComponentOf_iff (hF.vertexSet_eq.symm ▸ u.2)).mpr huvF
  have hru : F.Reachable (rootOf K) u.1 := hreach_root u
  have hrv : F.Reachable (rootOf K) v.1 := hru.trans huvF
  have hφu := hphi_eq u K huK hru; have hφv := hphi_eq v K hvK hrv
  have hstep_val : walkWeightedSum o ψ heG.toWalk = ψ e := by
    rw [Graph.IsLink.toWalk_eq_cons, walkWeightedSum_cons, walkWeightedSum_nil, add_zero]
    simp [u, v]
  by_cases heF : e.1 ∈ E(F)
  · have hlinkF : F.IsLink e.1 u.1 v.1 := isLink_of_le_of_mem_edgeSet hF.le heF heG
    have hstep := forestUniquePath_step o ψ hF hru hlinkF
    have hrv_eq : hru.trans hlinkF.reachable = hrv := rfl
    rw [hrv_eq] at hstep
    rw [hφv, hφu, hstep, show hlinkF.mono hF.le = heG from rfl, hstep_val]; ring
  · let p_vu : F.Walk v.1 u.1 := forestUniquePath huvF.symm
    have hp_vu : p_vu.IsPath := huvF.symm.exists_isPath.choose_spec
    have hwalk := forestUniquePath_walk o ψ hF hrv p_vu
    have hru_eq : hrv.trans (p_vu.reachable hrv.right_mem) = hru := rfl
    rw [hru_eq] at hwalk
    let cyc : G.Walk u.1 u.1 := Graph.Walk.cons e.1 heG (p_vu.mapLe hF.le)
    have hnot_mem : e.1 ∉ (p_vu.mapLe hF.le).edges := by
      rw [Graph.Walk.edges_mapLe_eq_edges]; exact fun hmem ↦ heF (p_vu.edges_subset_edgeSet hmem)
    have hcyc : cyc.IsCycle :=
      (Graph.Walk.cons_isCycle_iff e.1 heG (p_vu.mapLe hF.le)).mpr ⟨hp_vu.mapLe hF.le, hnot_mem⟩
    have hkvl_cyc : walkWeightedSum o ψ cyc = 0 := hkvl u.1 cyc hcyc
    rw [show cyc = Graph.Walk.cons e.1 heG (p_vu.mapLe hF.le) from rfl,
      walkWeightedSum_cons] at hkvl_cyc
    have hcond : (o.tail e : α) = u.1 ∧ (o.head e : α) = v.1 := ⟨rfl, rfl⟩
    simp only [hcond, and_self, ite_true, one_mul] at hkvl_cyc
    rw [hφv, hφu, hwalk]; linarith

/-- **Kirchhoff's Current Law**: nodal current conservation `∑ e, A_{ev} I_e = 0` at every node `v`
is equivalent to `I ᵥ* A = 0`. -/
theorem kirchhoffCurrentLaw_iff {G : Graph α β} [Fintype E(G)]
    (o : G.Orientation) (curr : E(G) → ℝ) :
    (∀ v : V(G), ∑ e : E(G), fullIncidenceMatrix o ℝ e v * curr e = 0) ↔
      curr ᵥ* fullIncidenceMatrix o ℝ = 0 := by
  constructor
  · intro h; ext v; simpa [vecMul, dotProduct, mul_comm] using h v
  · intro h v; have hv := congrFun h v; simpa [vecMul, dotProduct, mul_comm] using hv

end KirchhoffLaws

/-! ### Left and Right Nullspaces, Unimodularity, and Cyclomatic Identity -/

section NullspacesAndCyclomatic

variable {α β : Type*}

private theorem prod_eq_one_or_neg_one {ι : Type*} (s : Finset ι) (d : ι → ℤ)
    (hd : ∀ i ∈ s, d i = 1 ∨ d i = -1) : (∏ i ∈ s, d i) = 1 ∨ (∏ i ∈ s, d i) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hd a (Finset.mem_insert_self a s) with h1 | h1 <;>
      rcases ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi) with h2 | h2 <;> simp [h1, h2]

private theorem det_reindex_eq_of_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (instF₁ : Fintype κ) (instD₁ : DecidableEq κ) (instF₂ : Fintype κ) (instD₂ : DecidableEq κ)
    (M : Matrix ι ι ℤ) (N : Matrix κ κ ℤ) (e : ι ≃ κ) (h : M.reindex e e = N) :
    @Matrix.det κ instD₁ instF₁ ℤ _ N = @Matrix.det ι _ _ ℤ _ M := by
  have hF : instF₁ = instF₂ := Subsingleton.elim _ _
  have hD : instD₁ = instD₂ := Subsingleton.elim _ _
  subst hF; subst hD; subst h
  exact Matrix.det_reindex_self e M

private theorem exists_unimodular_submatrix_incidenceMatrix {H : Graph α β}
    [Fintype V(H)] (o : H.Orientation) :
    let n := Fintype.card V(H) - H.componentCount
    ∃ (rows : Fin n → V(H)) (cols : Fin n → E(H)),
      Function.Injective rows ∧ Function.Injective cols ∧
        (((o.incidenceMatrix ℤ).submatrix rows cols).det = 1 ∨
          ((o.incidenceMatrix ℤ).submatrix rows cols).det = -1) := by
  classical
  obtain ⟨F, hF⟩ := H.exists_isSpanningForest
  have _ : Fintype V(F) := by rw [hF.vertexSet_eq]; infer_instance
  have hFE_fin : E(F).Finite := hF.isForest.finite_edgeSet
  have _ : Fintype E(F) := hFE_fin.fintype
  have hFComp : Fintype F.ConnectedComponent := Fintype.ofFinite F.ConnectedComponent
  have _ : Fintype F.ConnectedComponent := hFComp
  let root : ∀ K : F.ConnectedComponent, V(K.1) := fun K ↦
    ⟨K.property.nonempty.choose, K.property.nonempty.choose_spec⟩
  have hK_finV : ∀ K : F.ConnectedComponent, Fintype V(K.1) := fun K ↦
    ((Set.toFinite V(F)).subset K.property.le.vertexSet_mono).fintype
  have hK_finE : ∀ K : F.ConnectedComponent, Fintype E(K.1) := fun K ↦
    (hFE_fin.subset K.property.le.edgeSet_mono).fintype
  have hK_tree : ∀ K : F.ConnectedComponent, K.1.IsTree := fun K ↦
    (K.1.isTree_def).mpr ⟨K.property.connected, hF.isForest.anti K.property.le⟩
  let edgeEquiv : ∀ K : F.ConnectedComponent, {v : V(K.1) // v ≠ root K} ≃ E(K.1) := fun K ↦ by
    have _ := hK_finV K; have _ := hK_finE K
    exact Fintype.equivOfCardEq ((hK_tree K).card_ne_root_eq_card_edgeSet (root K))
  let Idx := Σ K : F.ConnectedComponent, {v : V(K.1) // v ≠ root K}
  let instFinSub : ∀ K : F.ConnectedComponent, Fintype {v : V(K.1) // v ≠ root K} :=
    fun K ↦ @Subtype.fintype _ _ (Classical.decPred _) (hK_finV K)
  let instFinIdx : Fintype Idx := @Sigma.instFintype _ _ instFinSub hFComp
  have _ : Fintype Idx := instFinIdx
  let compEquiv : V(F) ≃ Σ K : F.ConnectedComponent, V(K.1) :=
    { toFun := fun v ↦
        ⟨F.connectedComponentOf v.1 v.2, ⟨v.1, Graph.mem_vertexSet_connectedComponentOf_self v.2⟩⟩
      invFun := fun ⟨K, v⟩ ↦ ⟨v.1, K.property.le.vertexSet_mono v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨K, v⟩ ↦ by
        have hK : F.connectedComponentOf v.1 (K.property.le.vertexSet_mono v.2) = K :=
          (K.eq_connectedComponentOf v.2).symm
        have hp : ∀ x,
            x ∈ V((F.connectedComponentOf v.1 (K.property.le.vertexSet_mono v.2)).1) ↔
              x ∈ V(K.1) := fun x ↦ by rw [hK]
        exact Sigma.ext hK ((Subtype.heq_iff_coe_eq hp).mpr rfl) }
  let vertSplit : ∀ K : F.ConnectedComponent, V(K.1) ≃ Unit ⊕ {v : V(K.1) // v ≠ root K} := fun K ↦
    { toFun := fun v ↦ if h : v = root K then Sum.inl () else Sum.inr ⟨v, h⟩
      invFun := fun | Sum.inl () => root K | Sum.inr v => v.1
      left_inv := fun v ↦ by
        dsimp only; split_ifs with h
        · exact h.symm
        · rfl
      right_inv := fun | Sum.inl () => by simp | Sum.inr v => by simp [v.2] }
  have hIdx_card : Fintype.card Idx = Fintype.card V(H) - H.componentCount := by
    have hv_card := Fintype.card_congr compEquiv
    have eVH : V(F) ≃ V(H) := ⟨fun v ↦ ⟨v.1, hF.vertexSet_eq ▸ v.2⟩,
      fun v ↦ ⟨v.1, hF.vertexSet_eq.symm ▸ v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_sigma, Fintype.card_congr eVH] at hv_card
    have hsum : ∑ K : F.ConnectedComponent, (@Fintype.card V(K.1) (hK_finV K)) =
        Fintype.card F.ConnectedComponent + Fintype.card Idx := by
      have hcardIdx : Fintype.card Idx =
          ∑ K : F.ConnectedComponent, @Fintype.card {v : V(K.1) // v ≠ root K} (instFinSub K) := by
        rw [show Fintype.card Idx = @Fintype.card _ (@Sigma.instFintype _ _ instFinSub _)
          from congrArg (@Fintype.card Idx) (Subsingleton.elim _ _)]
        exact Fintype.card_sigma
      have h1 : (∑ _K : F.ConnectedComponent, 1) = Fintype.card F.ConnectedComponent := by simp
      rw [hcardIdx, ← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      have _ := hK_finV K; simpa [add_comm] using Fintype.card_congr (vertSplit K)
    have hc_card : Fintype.card F.ConnectedComponent = H.componentCount := by
      rw [← hF.componentCount_eq, Graph.componentCount_def, Nat.card_eq_fintype_card]
    omega
  let rIdx : Idx → V(H) := fun ⟨K, v⟩ ↦
    ⟨v.1.1, hF.le.vertexSet_mono (K.property.le.vertexSet_mono v.1.2)⟩
  let cIdx : Idx → E(H) := fun ⟨K, v⟩ ↦
    ⟨(edgeEquiv K v).1, hF.le.edgeSet_mono (K.property.le.edgeSet_mono (edgeEquiv K v).2)⟩
  have hr_inj : Function.Injective rIdx := by
    rintro ⟨K₁, v₁⟩ ⟨K₂, v₂⟩ hEq
    have hval : v₁.1.1 = v₂.1.1 := congrArg Subtype.val hEq
    have hKeq : K₁ = K₂ := Graph.ConnectedComponent.eq_of_mem_of_mem v₁.1.2 (hval ▸ v₂.1.2)
    subst hKeq; exact congrArg (Sigma.mk K₁) (Subtype.ext (Subtype.ext hval))
  have hc_inj : Function.Injective cIdx := by
    rintro ⟨K₁, v₁⟩ ⟨K₂, v₂⟩ hEq
    have hval : (edgeEquiv K₁ v₁).1 = (edgeEquiv K₂ v₂).1 := congrArg Subtype.val hEq
    obtain ⟨x, y, hxy⟩ := K₁.1.exists_isLink_of_mem_edgeSet (edgeEquiv K₁ v₁).2
    have hxyF : F.IsLink (edgeEquiv K₂ v₂).1 x y := hval ▸ hxy.mono K₁.property.le
    obtain ⟨x₂, y₂, hxy₂⟩ := K₂.1.exists_isLink_of_mem_edgeSet (edgeEquiv K₂ v₂).2
    have hx₂ : x ∈ V(K₂.1) := by
      rcases hxyF.eq_and_eq_or_eq_and_eq (hxy₂.mono K₂.property.le) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [hxy₂.left_mem, hxy₂.right_mem]
    have hKeq : K₁ = K₂ := Graph.ConnectedComponent.eq_of_mem_of_mem hxy.left_mem hx₂
    subst hKeq; exact congrArg (Sigma.mk K₁) ((edgeEquiv K₁).injective (Subtype.ext hval))
  let B : Matrix Idx Idx ℤ := (o.incidenceMatrix ℤ).submatrix rIdx cIdx
  let ord : F.ConnectedComponent ≃ Fin (Fintype.card F.ConnectedComponent) :=
    Fintype.equivFin F.ConnectedComponent
  let blk : Idx → Fin (Fintype.card F.ConnectedComponent) := fun x ↦ ord x.1
  have hnot_mem_other : ∀ {K₁ K₂ : F.ConnectedComponent} (v₁ : {v : V(K₁.1) // v ≠ root K₁})
      (v₂ : {v : V(K₂.1) // v ≠ root K₂}), K₁ ≠ K₂ →
      ∀ {w : V(H)}, H.IsLink (cIdx ⟨K₂, v₂⟩).1 v₁.1.1 w.1 → False := by
    intro K₁ K₂ v₁ v₂ hne w hlinkH
    obtain ⟨x, y, hxy⟩ := K₂.1.exists_isLink_of_mem_edgeSet (edgeEquiv K₂ v₂).2
    have hxyH : H.IsLink (cIdx ⟨K₂, v₂⟩).1 x y := (hxy.mono K₂.property.le).mono hF.le
    rcases hlinkH.eq_and_eq_or_eq_and_eq hxyH with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hne (Graph.ConnectedComponent.eq_of_mem_of_mem v₁.1.2 hxy.left_mem)
    · exact hne (Graph.ConnectedComponent.eq_of_mem_of_mem v₁.1.2 hxy.right_mem)
  have hB_tri : B.BlockTriangular blk := by
    rintro ⟨K₁, v₁⟩ ⟨K₂, v₂⟩ hlt
    have hne : K₁ ≠ K₂ := fun hEq ↦ by subst hEq; exact lt_irrefl _ hlt
    simp only [B, Matrix.submatrix_apply]
    exact o.incidenceMatrix_apply_of_ne
      (fun ht ↦ hnot_mem_other v₁ v₂ hne (ht ▸ o.isLink (cIdx ⟨K₂, v₂⟩)))
      (fun hh ↦ hnot_mem_other v₁ v₂ hne (hh ▸ (o.isLink (cIdx ⟨K₂, v₂⟩)).symm))
  have hB_det : B.det = 1 ∨ B.det = -1 := by
    rw [hB_tri.det_fintype]
    refine prod_eq_one_or_neg_one Finset.univ _ fun k _ ↦ ?_
    let K := ord.symm k; have _ := hK_finV K; have _ := hK_finE K
    let eBlk : {i : Idx // blk i = k} ≃ {v : V(K.1) // v ≠ root K} :=
      { toFun := fun ⟨⟨K', v⟩, hk⟩ ↦
          have hK' : K' = K := ord.injective (hk.trans (ord.apply_symm_apply k).symm)
          ⟨⟨v.1.1, hK' ▸ v.1.2⟩, fun hEq ↦ v.2 (by
            subst hK'; exact Subtype.ext (congrArg Subtype.val hEq))⟩
        invFun := fun v ↦ ⟨⟨K, v⟩, by simp [blk, K]⟩
        left_inv := fun ⟨⟨K', v⟩, hk⟩ ↦ by
          have hK' : K' = K := ord.injective (hk.trans (ord.apply_symm_apply k).symm)
          subst hK'; rfl
        right_inv := fun v ↦ by ext; rfl }
    let oK : K.1.Orientation := (o.restrict hF.le).restrict K.property.le
    have hreidx : (B.toSquareBlock blk k).reindex eBlk eBlk =
        (oK.reducedIncidenceMatrix (root K) ℤ).submatrix id (edgeEquiv K) := by
      ext v₁ v₂
      simp only [Matrix.reindex_apply, Matrix.toSquareBlock, Matrix.submatrix_apply, id_eq,
        Graph.Orientation.reducedIncidenceMatrix_apply, eBlk, Equiv.coe_fn_symm_mk, B, oK]
      rw [(o.restrict hF.le).incidenceMatrix_restrict_apply K.property.le,
        o.incidenceMatrix_restrict_apply hF.le]; rfl
    rcases oK.det_reducedIncidenceMatrix_eq_one_or_neg_one
        (R := ℤ) (hK_tree K) (root K) (edgeEquiv K) with h0 | h0
    · exact Or.inl
        ((det_reindex_eq_of_eq _ _ inferInstance inferInstance _ _ eBlk hreidx).symm.trans h0)
    · exact Or.inr
        ((det_reindex_eq_of_eq _ _ inferInstance inferInstance _ _ eBlk hreidx).symm.trans h0)
  let eFin : Fin (Fintype.card V(H) - H.componentCount) ≃ Idx :=
    (Fintype.equivFinOfCardEq hIdx_card).symm
  refine ⟨rIdx ∘ eFin, cIdx ∘ eFin, hr_inj.comp eFin.injective, hc_inj.comp eFin.injective, ?_⟩
  have hsub : (o.incidenceMatrix ℤ).submatrix (rIdx ∘ eFin) (cIdx ∘ eFin) =
      B.submatrix eFin eFin := rfl
  rw [hsub, Matrix.det_submatrix_equiv_self eFin]; exact hB_det

private theorem vecMul_fullIncidenceMatrix_eq_zero_of_isForest {F : Graph α β}
    [Finite V(F)] [Fintype E(F)] (hF : F.IsForest) (oF : F.Orientation) (yF : E(F) → ℝ)
    (hker : yF ᵥ* fullIncidenceMatrix oF ℝ = 0) : yF = 0 := by
  classical
  have _ : Fintype V(F) := Fintype.ofFinite V(F)
  obtain ⟨rows, cols, _, hcols, hdet⟩ := exists_unimodular_submatrix_incidenceMatrix oF
  have hn_eq : Fintype.card V(F) - F.componentCount = Fintype.card E(F) := by
    have hnc := hF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    have hV : V(F).ncard = Fintype.card V(F) := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have hE : E(F).ncard = Fintype.card E(F) := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  have hcols_bij : Function.Bijective cols := by
    rw [Fintype.bijective_iff_injective_and_card]; exact ⟨hcols, by rw [Fintype.card_fin, hn_eq]⟩
  have hmul : (oF.incidenceMatrix ℝ) *ᵥ yF = 0 := by
    ext v; have hv := congrFun hker v
    simp only [fullIncidenceMatrix_def, Matrix.vecMul_neg, Matrix.vecMul_transpose,
      Pi.neg_apply] at hv
    exact neg_eq_zero.mp hv
  have hsub_mul : ((oF.incidenceMatrix ℝ).submatrix rows cols) *ᵥ (yF ∘ cols) = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_equiv (Equiv.ofBijective cols hcols_bij)
      (fun j ↦ oF.incidenceMatrix ℝ (rows i) (cols j) * yF (cols j))
      (fun e ↦ oF.incidenceMatrix ℝ (rows i) e * yF e) (fun _ ↦ rfl)]
    exact congrFun hmul (rows i)
  have hdet_ne : ((oF.incidenceMatrix ℝ).submatrix rows cols).det ≠ 0 := by
    have hmap : ((oF.incidenceMatrix ℤ).submatrix rows cols).map (Int.castRingHom ℝ) =
        (oF.incidenceMatrix ℝ).submatrix rows cols := by
      ext i j; change (Int.castRingHom ℝ) (oF.incidenceMatrix ℤ (rows i) (cols j)) =
        oF.incidenceMatrix ℝ (rows i) (cols j)
      rw [← oF.map_incidenceMatrix (Int.castRingHom ℝ), Matrix.map_apply]
    have hdetR : ((oF.incidenceMatrix ℝ).submatrix rows cols).det =
        (((oF.incidenceMatrix ℤ).submatrix rows cols).det : ℝ) := by
      rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
    rw [hdetR]; rcases hdet with hd | hd <;> simp [hd]
  have hy_comp : yF ∘ cols = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hdet_ne; rw [hsub_mul, Matrix.mulVec_zero]
  ext e; obtain ⟨j, rfl⟩ := hcols_bij.2 e; exact congrFun hy_comp j

private theorem exists_fundCycle_of_notMem_spanningForest {G F : Graph α β} [DecidableEq β]
    (hF : F.IsSpanningForest G) (o : G.Orientation) (e : E(G)) (he : e.1 ∉ E(F)) :
    ∃ (u : α) (p : G.Walk u u), p.IsCycle ∧ walkChain o p e = 1 ∧
      ∀ e' : E(G), e'.1 ∉ E(F) → e' ≠ e → walkChain o p e' = 0 := by
  classical
  obtain ⟨q, hq⟩ := (hF.reachable_iff.mpr (o.isLink e).symm.reachable).exists_isPath
  let qG := q.mapLe hF.le
  have hnot_qG : e.1 ∉ qG.edges := by
    rw [Graph.Walk.edges_mapLe_eq_edges]; exact fun hmem ↦ he (q.edges_subset_edgeSet hmem)
  let p := Graph.Walk.cons e.1 (o.isLink e) qG
  have hp_cyc : p.IsCycle :=
    (Graph.Walk.cons_isCycle_iff e.1 (o.isLink e) qG).mpr ⟨hq.mapLe hF.le, hnot_qG⟩
  refine ⟨(o.tail e).1, p, hp_cyc, ?_, fun e' he' hne ↦ ?_⟩
  · rw [walkChain_cons, Pi.add_apply, walkChain_apply_eq_zero_of_notMem_edges o qG hnot_qG,
      add_zero]
    have he_eq : (⟨e.1, (o.isLink e).edge_mem⟩ : E(G)) = e := Subtype.ext rfl
    rw [he_eq]
    have hcond : (o.tail e : α) = (o.tail e).1 ∧ (o.head e : α) = (o.head e).1 := ⟨rfl, rfl⟩
    split_ifs
    exact Pi.single_eq_same (M := fun _ : E(G) ↦ ℤ) e 1
  · refine walkChain_apply_eq_zero_of_notMem_edges o p ?_
    rw [Graph.Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨fun hEq ↦ hne (Subtype.ext hEq), fun hmem ↦ ?_⟩
    rw [Graph.Walk.edges_mapLe_eq_edges] at hmem; exact he' (q.edges_subset_edgeSet hmem)

private theorem walkChain_ring_vecMul_capIncidenceMatrix (C : Circuit α β)
    [Fintype E(C.graph)] [DecidableEq β] {R : Type*} [Ring R]
    {u : α} (p : C.capSubgraph.Walk u u) :
    (fun e : E(C.capSubgraph) ↦ (walkChain C.capOrientation p e : R)) ᵥ*
      C.capIncidenceMatrix R = 0 := by
  classical
  ext v
  have h0v : (walkChain C.capOrientation p ᵥ* C.capIncidenceMatrix ℤ) v = 0 :=
    congrFun (walkChain_mul_fullIncidenceMatrix_eq_zero C.capOrientation p) v
  have hmap : ((walkChain C.capOrientation p ᵥ* C.capIncidenceMatrix ℤ) v : R) =
      ((fun e ↦ (walkChain C.capOrientation p e : R)) ᵥ* C.capIncidenceMatrix R) v := by
    simp [vecMul, dotProduct]
  rw [← hmap, h0v]; simp

private theorem exists_coforest_cycle_expansion (C : Circuit α β)
    [Fintype E(C.graph)] [DecidableEq β]
    {F : Graph α β} [Fintype E(F)] [DecidablePred (· ∈ E(F))]
    (hF : F.IsSpanningForest C.capSubgraph)
    {R : Type*} [CommRing R] (α_vec : E(C.capSubgraph) → R)
    (hker : α_vec ᵥ* C.capIncidenceMatrix R = 0) :
    ∃ (cyc : {e : E(C.capSubgraph) // e.1 ∉ E(F)} → E(C.capSubgraph) → ℤ),
      (∀ e, C.IsCapCycleChain (cyc e)) ∧
      let y : E(C.capSubgraph) → R :=
        α_vec - ∑ e : {e : E(C.capSubgraph) // e.1 ∉ E(F)},
          α_vec e.1 • fun f ↦ (cyc e f : R)
      (∀ f : E(C.capSubgraph), f.1 ∉ E(F) → y f = 0) ∧
      (fun e : E(F) ↦ y ⟨e.1, hF.le.edgeSet_mono e.2⟩) ᵥ*
        fullIncidenceMatrix (C.capOrientation.restrict hF.le) R = 0 := by
  classical
  let CoEdge := {e : E(C.capSubgraph) // e.1 ∉ E(F)}
  have hex : ∀ e : CoEdge, ∃ (u : α) (p : C.capSubgraph.Walk u u), p.IsCycle ∧
      walkChain C.capOrientation p e.1 = 1 ∧
      ∀ e' : E(C.capSubgraph), e'.1 ∉ E(F) → e' ≠ e.1 → walkChain C.capOrientation p e' = 0 :=
    fun e ↦ exists_fundCycle_of_notMem_spanningForest hF C.capOrientation e.1 e.2
  let cyc : CoEdge → E(C.capSubgraph) → ℤ :=
    fun e ↦ walkChain C.capOrientation (hex e).choose_spec.choose
  let y : E(C.capSubgraph) → R :=
    α_vec - ∑ e : CoEdge, α_vec e.1 • fun f ↦ (cyc e f : R)
  have hy_cof : ∀ f : E(C.capSubgraph), f.1 ∉ E(F) → y f = 0 := by
    intro f hf; dsimp [y]; rw [Finset.sum_apply, Finset.sum_eq_single ⟨f, hf⟩]
    · rw [Pi.smul_apply, smul_eq_mul]; dsimp [cyc]
      rw [(hex ⟨f, hf⟩).choose_spec.choose_spec.2.1, Int.cast_one, mul_one, sub_self]
    · intro e _ hne
      have hne' : f ≠ e.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
      rw [Pi.smul_apply, smul_eq_mul]; dsimp [cyc]
      rw [(hex e).choose_spec.choose_spec.2.2 f hf hne', Int.cast_zero, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  refine ⟨cyc, fun e ↦ ⟨(hex e).choose, (hex e).choose_spec.choose,
    (hex e).choose_spec.choose_spec.1, rfl⟩, hy_cof, ?_⟩
  have hy_ker : y ᵥ* C.capIncidenceMatrix R = 0 := by
    dsimp [y]; rw [Matrix.sub_vecMul, hker, zero_sub, neg_eq_zero]; ext v
    simp only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hev := congrFun (walkChain_ring_vecMul_capIncidenceMatrix C (R := R)
      (hex e).choose_spec.choose) v
    simp only [vecMul, dotProduct, Pi.zero_apply] at hev
    calc
      ∑ f : E(C.capSubgraph), α_vec e.1 * (cyc e f : R) * C.capIncidenceMatrix R f v
          = α_vec e.1 * ∑ f : E(C.capSubgraph), (cyc e f : R) * C.capIncidenceMatrix R f v := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ by ring
      _ = 0 := by rw [hev, mul_zero]
  let eEquiv : E(F) ⊕ CoEdge ≃ E(C.capSubgraph) :=
    { toFun := fun | Sum.inl e => ⟨e.1, hF.le.edgeSet_mono e.2⟩ | Sum.inr e => e.1
      invFun := fun e ↦ if h : e.1 ∈ E(F) then Sum.inl ⟨e.1, h⟩ else Sum.inr ⟨e, h⟩
      left_inv := fun | Sum.inl e => by simp [e.2] | Sum.inr e => by simp [e.2]
      right_inv := fun e ↦ by dsimp only; split_ifs with h <;> rfl }
  ext v
  have hv := congrFun hy_ker ⟨v.1, hF.le.vertexSet_mono v.2⟩
  simp only [vecMul, dotProduct, Pi.zero_apply] at hv ⊢
  have hsum := Fintype.sum_equiv eEquiv
    (fun x ↦ y (eEquiv x) * C.capIncidenceMatrix R (eEquiv x) ⟨v.1, hF.le.vertexSet_mono v.2⟩)
    (fun x ↦ y x * C.capIncidenceMatrix R x ⟨v.1, hF.le.vertexSet_mono v.2⟩) (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_sum_type] at hv
  have hco_zero : ∑ e : CoEdge, y (eEquiv (Sum.inr e)) *
      C.capIncidenceMatrix R (eEquiv (Sum.inr e)) ⟨v.1, hF.le.vertexSet_mono v.2⟩ = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    change y e.1 * _ = 0; rw [hy_cof e.1 e.2, zero_mul]
  rw [hco_zero, add_zero] at hv; refine Eq.trans ?_ hv
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp [eEquiv]
  rw [C.capIncidenceMatrix_def, fullIncidenceMatrix_restrict_apply C.capOrientation hF.le e v]
  rfl

/-- **Integer Left Nullspace of `Ω`**: an integer branch chain `α_vec : E(C.capSubgraph) → ℤ`
satisfies `α_vec ᵥ* C.capIncidenceMatrix ℤ = 0` iff it belongs to
`Submodule.span ℤ C.capCycleChainSet`. -/
theorem Circuit.capIncidenceMatrix_left_ker_int_iff (C : Circuit α β)
    [Finite V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    (α_vec : E(C.capSubgraph) → ℤ) :
    α_vec ᵥ* C.capIncidenceMatrix ℤ = 0 ↔ α_vec ∈ Submodule.span ℤ C.capCycleChainSet := by
  classical
  constructor
  · intro hker
    obtain ⟨F, hF⟩ := C.capSubgraph.exists_isSpanningForest
    have _ : Finite V(F) := by rw [hF.vertexSet_eq, C.vertexSet_capSubgraph]; infer_instance
    have _ : Fintype E(F) := hF.isForest.finite_edgeSet.fintype
    obtain ⟨cyc, hcyc, hy_cof, hyF_ker⟩ := exists_coforest_cycle_expansion C hF α_vec hker
    let y : E(C.capSubgraph) → ℤ :=
      α_vec - ∑ e : {e : E(C.capSubgraph) // e.1 ∉ E(F)}, α_vec e.1 • fun f ↦ Int.cast (cyc e f)
    let yF : E(F) → ℤ := fun e ↦ y ⟨e.1, hF.le.edgeSet_mono e.2⟩
    let yFR : E(F) → ℝ := fun e ↦ (yF e : ℝ)
    have hyFR_ker : yFR ᵥ* fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℝ = 0 := by
      ext v; have h0v := congrFun hyF_ker v
      have hmap : ((yF ᵥ* fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℤ) v : ℝ) =
          (yFR ᵥ* fullIncidenceMatrix (C.capOrientation.restrict hF.le) ℝ) v := by
        simp [yFR, vecMul, dotProduct]
      rw [← hmap, h0v]; simp
    have hyFR0 := vecMul_fullIncidenceMatrix_eq_zero_of_isForest hF.isForest _ yFR hyFR_ker
    have hy0 : y = 0 := by
      ext f; by_cases hf : f.1 ∈ E(F)
      · exact Int.cast_eq_zero.mp (congrFun hyFR0 ⟨f.1, hf⟩)
      · exact hy_cof f hf
    rw [sub_eq_zero.mp hy0]
    refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simpa using hcyc e
  · intro hspan
    have hle : Submodule.span ℤ C.capCycleChainSet ≤
        LinearMap.ker (Matrix.vecMulLinear (C.capIncidenceMatrix ℤ)) := by
      rw [Submodule.span_le]; rintro _ ⟨u, p, _, rfl⟩
      exact walkChain_mul_fullIncidenceMatrix_eq_zero C.capOrientation p
    exact hle hspan

/-- **Real Left Nullspace of `Ω`**: a real branch vector `α_vec : E(C.capSubgraph) → ℝ` satisfies
`α_vec ᵥ* C.capIncidenceMatrix ℝ = 0` iff it belongs to
`Submodule.span ℝ C.capCycleChainRealSet`. -/
theorem Circuit.capIncidenceMatrix_left_ker_real_iff (C : Circuit α β)
    [Finite V(C.graph)] [Fintype E(C.graph)] [DecidableEq β]
    (α_vec : E(C.capSubgraph) → ℝ) :
    α_vec ᵥ* C.capIncidenceMatrix ℝ = 0 ↔ α_vec ∈ Submodule.span ℝ C.capCycleChainRealSet := by
  classical
  constructor
  · intro hker
    obtain ⟨F, hF⟩ := C.capSubgraph.exists_isSpanningForest
    have _ : Finite V(F) := by rw [hF.vertexSet_eq, C.vertexSet_capSubgraph]; infer_instance
    have _ : Fintype E(F) := hF.isForest.finite_edgeSet.fintype
    obtain ⟨cyc, hcyc, hy_cof, hyF_ker⟩ := exists_coforest_cycle_expansion C hF α_vec hker
    let y : E(C.capSubgraph) → ℝ :=
      α_vec - ∑ e : {e : E(C.capSubgraph) // e.1 ∉ E(F)}, α_vec e.1 • fun f ↦ (cyc e f : ℝ)
    have hyF0 := vecMul_fullIncidenceMatrix_eq_zero_of_isForest hF.isForest _ _ hyF_ker
    have hy0 : y = 0 := by
      ext f; by_cases hf : f.1 ∈ E(F)
      · exact congrFun hyF0 ⟨f.1, hf⟩
      · exact hy_cof f hf
    rw [sub_eq_zero.mp hy0]
    exact Submodule.sum_mem _ fun e _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨cyc e, hcyc e, rfl⟩)
  · intro hspan
    have hle : Submodule.span ℝ C.capCycleChainRealSet ≤
        LinearMap.ker (Matrix.vecMulLinear (C.capIncidenceMatrix ℝ)) := by
      rw [Submodule.span_le]; rintro _ ⟨v, ⟨u, p, _, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.vecMulLinear_apply]
      exact walkChain_ring_vecMul_capIncidenceMatrix C p
    exact hle hspan

private theorem capIncidenceMatrix_right_ker_ring_iff {R : Type*} [Ring R] (C : Circuit α β)
    [Fintype V(C.graph)] (β_vec : V(C.capSubgraph) → R) :
    C.capIncidenceMatrix R *ᵥ β_vec = 0 ↔
      ∃ c : C.indShuntedIslands → R,
        β_vec = ∑ U : C.indShuntedIslands, c U • fun v : V(C.capSubgraph) ↦
          @ite R (v.1 ∈ U.1) (Classical.propDecidable _) 1 0 := by
  classical
  have hpart := C.isVertexPartition_indShuntedIslands
  constructor
  · intro hker
    have hreach_eq : ∀ {a b : α} (ha : a ∈ V(C.capSubgraph)) (hb : b ∈ V(C.capSubgraph)),
        C.capSubgraph.Reachable a b → β_vec ⟨a, ha⟩ = β_vec ⟨b, hb⟩ := by
      intro a b ha hb hr; obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
      induction p with
      | nil => rfl
      | @cons u w z e h p ih =>
        let e' : E(C.capSubgraph) := ⟨e, h.edge_mem⟩
        have he_zero := congrFun hker e'
        rw [C.capIncidenceMatrix_def, fullIncidenceMatrix_mulVec_apply, Pi.zero_apply,
          sub_eq_zero] at he_zero
        have hab : β_vec ⟨u, h.left_mem⟩ = β_vec ⟨w, h.right_mem⟩ := by
          rcases h.eq_and_eq_or_eq_and_eq (C.capOrientation.isLink e') with
            ⟨hu, hw⟩ | ⟨hu, hw⟩
          · have hu' : (⟨u, h.left_mem⟩ : V(C.capSubgraph)) = C.capOrientation.tail e' :=
              Subtype.ext hu
            have hw' : (⟨w, h.right_mem⟩ : V(C.capSubgraph)) = C.capOrientation.head e' :=
              Subtype.ext hw
            rw [hu', hw', he_zero]
          · have hu' : (⟨u, h.left_mem⟩ : V(C.capSubgraph)) = C.capOrientation.head e' :=
              Subtype.ext hu
            have hw' : (⟨w, h.right_mem⟩ : V(C.capSubgraph)) = C.capOrientation.tail e' :=
              Subtype.ext hw
            rw [hu', hw', he_zero]
        exact hab.trans (ih h.right_mem hb)
    let rep : C.indShuntedIslands → V(C.capSubgraph) := fun U ↦
      ⟨(hpart.nonempty_of_mem U.2).some,
        hpart.subset_vertexSet U.2 (hpart.nonempty_of_mem U.2).some_mem⟩
    refine ⟨fun U ↦ β_vec (rep U), funext fun v ↦ ?_⟩
    obtain ⟨U₀, hU₀, hvU₀⟩ := hpart.exists_mem v.2
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨U₀, hU₀⟩]
    · rw [Pi.smul_apply, smul_eq_mul]
      have hite : @ite R (v.1 ∈ U₀) (Classical.propDecidable _) 1 0 = 1 := by
        split_ifs; rfl
      rw [hite, mul_one]
      obtain ⟨K, hKU₀⟩ := Graph.mem_componentPartition_iff.mp hU₀
      have hvK : v.1 ∈ V(K.1) := hKU₀.symm ▸ hvU₀
      have hrepK : (rep ⟨U₀, hU₀⟩).1 ∈ V(K.1) :=
        hKU₀.symm ▸ (hpart.nonempty_of_mem hU₀).some_mem
      exact hreach_eq v.2 (rep ⟨U₀, hU₀⟩).2
        ((K.property.connected.reachable hvK hrepK).mono K.property.le)
    · intro U _ hne
      have hv_not : v.1 ∉ U.1 := fun hvU ↦
        hne (Subtype.ext (hpart.eq_of_mem U.2 hU₀ hvU hvU₀))
      rw [Pi.smul_apply, smul_eq_mul]
      have hite : @ite R (v.1 ∈ U.1) (Classical.propDecidable _) 1 0 = 0 := by
        split_ifs; rfl
      rw [hite, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rintro ⟨c, rfl⟩; ext e
    rw [C.capIncidenceMatrix_def, fullIncidenceMatrix_mulVec_apply, Pi.zero_apply, sub_eq_zero]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    obtain ⟨K, hKU⟩ := Graph.mem_componentPartition_iff.mp U.2
    have hiff : (C.capOrientation.head e).1 ∈ U.1 ↔ (C.capOrientation.tail e).1 ∈ U.1 := by
      rw [← hKU]
      exact ⟨fun hh ↦ K.property.isClosedSubgraph.mem_vertexSet_of_reachable hh
          (C.capOrientation.isLink e).symm.reachable,
        fun ht ↦ K.property.isClosedSubgraph.mem_vertexSet_of_reachable ht
          (C.capOrientation.isLink e).reachable⟩
    by_cases ht : (C.capOrientation.tail e).1 ∈ U.1
    · have hh : (C.capOrientation.head e).1 ∈ U.1 := hiff.mpr ht
      congr 1; split_ifs; rfl
    · have hh : (C.capOrientation.head e).1 ∉ U.1 := fun h ↦ ht (hiff.mp h)
      congr 1; split_ifs; rfl

/-- **Integer Right Nullspace of `Ω`**: an integer node chain `β_vec : V(C.capSubgraph) → ℤ`
satisfies `C.capIncidenceMatrix ℤ *ᵥ β_vec = 0` iff it is an integer combination of island
indicator vectors of `C.indShuntedIslands`. -/
theorem Circuit.capIncidenceMatrix_right_ker_int_iff (C : Circuit α β) [Fintype V(C.graph)]
    (β_vec : V(C.capSubgraph) → ℤ) :
    C.capIncidenceMatrix ℤ *ᵥ β_vec = 0 ↔
      ∃ c : C.indShuntedIslands → ℤ,
        β_vec = ∑ U : C.indShuntedIslands, c U • islandIndicator U.1 :=
  capIncidenceMatrix_right_ker_ring_iff C β_vec

/-- **Real Right Nullspace of `Ω`**: a real node vector `β_vec : V(C.capSubgraph) → ℝ`
satisfies `C.capIncidenceMatrix ℝ *ᵥ β_vec = 0` iff it is a real combination of island indicator
vectors of `C.indShuntedIslands`. -/
theorem Circuit.capIncidenceMatrix_right_ker_real_iff (C : Circuit α β) [Fintype V(C.graph)]
    (β_vec : V(C.capSubgraph) → ℝ) :
    C.capIncidenceMatrix ℝ *ᵥ β_vec = 0 ↔
      ∃ c : C.indShuntedIslands → ℝ,
        β_vec = ∑ U : C.indShuntedIslands, c U • islandIndicatorReal U.1 :=
  capIncidenceMatrix_right_ker_ring_iff C β_vec

/-- **Unimodular Submatrix of `Ω`**: `C.capIncidenceMatrix ℤ` contains a square `n × n`
submatrix of size `n = |V| - |Γ_I|` with determinant `±1`. -/
theorem Circuit.exists_unimodular_submatrix_capIncidenceMatrix (C : Circuit α β)
    [Fintype V(C.graph)] [Finite E(C.graph)] :
    let n := Fintype.card V(C.graph) - Fintype.card C.indShuntedIslands
    ∃ (rows : Fin n → E(C.capSubgraph)) (cols : Fin n → V(C.capSubgraph)),
      Function.Injective rows ∧ Function.Injective cols ∧
        (((C.capIncidenceMatrix ℤ).submatrix rows cols).det = 1 ∨
          ((C.capIncidenceMatrix ℤ).submatrix rows cols).det = -1) := by
  intro n
  have _ : Finite E(C.capSubgraph) := (Set.toFinite E(C.graph)).subset
    (C.edgeSet_capSubgraph.symm ▸ C.capEdges_subset)
  let eVG : V(C.capSubgraph) ≃ V(C.graph) :=
    ⟨fun v ↦ ⟨v.1, by rw [← C.vertexSet_capSubgraph]; exact v.2⟩,
      fun v ↦ ⟨v.1, by rw [C.vertexSet_capSubgraph]; exact v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hn_eq : Fintype.card V(C.capSubgraph) - C.capSubgraph.componentCount = n := by
    rw [← C.card_indShuntedIslands_eq_componentCount]
    congr 1; exact Fintype.card_congr eVG
  obtain ⟨r₀, c₀, hr₀, hc₀, hdet₀⟩ :=
    exists_unimodular_submatrix_incidenceMatrix C.capOrientation
  let eN : Fin n ≃ Fin (Fintype.card V(C.capSubgraph) - C.capSubgraph.componentCount) :=
    finCongr hn_eq.symm
  let rows : Fin n → E(C.capSubgraph) := c₀ ∘ eN
  let cols : Fin n → V(C.capSubgraph) := r₀ ∘ eN
  refine ⟨rows, cols, hc₀.comp eN.injective, hr₀.comp eN.injective, ?_⟩
  have hmat : (C.capIncidenceMatrix ℤ).submatrix rows cols =
      -((C.capOrientation.incidenceMatrix ℤ).submatrix r₀ c₀)ᵀ.submatrix eN eN := by
    ext i j; rfl
  rw [hmat, Matrix.det_neg, Matrix.det_submatrix_equiv_self eN, Matrix.det_transpose]
  have hpow : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
    induction n with
    | zero => simp
    | succ k ih => rcases ih with h | h <;> simp [pow_succ, h]
  rcases hpow with hp | hp <;> rcases hdet₀ with hd | hd <;> simp [hp, hd]

/-- Over `ℝ`, `C.capIncidenceMatrix ℝ` contains an invertible square `n × n` submatrix of size
`n = |V| - |Γ_I|`. -/
theorem Circuit.exists_isUnit_submatrix_capIncidenceMatrix_real (C : Circuit α β)
    [Fintype V(C.graph)] [Finite E(C.graph)] :
    let n := Fintype.card V(C.graph) - Fintype.card C.indShuntedIslands
    ∃ (rows : Fin n → E(C.capSubgraph)) (cols : Fin n → V(C.capSubgraph)),
      Function.Injective rows ∧ Function.Injective cols ∧
        IsUnit ((C.capIncidenceMatrix ℝ).submatrix rows cols) := by
  intro n
  obtain ⟨rows, cols, hrows, hcols, hdet⟩ := C.exists_unimodular_submatrix_capIncidenceMatrix
  refine ⟨rows, cols, hrows, hcols, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  have hmap : ((C.capIncidenceMatrix ℤ).submatrix rows cols).map (Int.castRingHom ℝ) =
      (C.capIncidenceMatrix ℝ).submatrix rows cols := by
    ext i j; change (Int.castRingHom ℝ) (C.capIncidenceMatrix ℤ (rows i) (cols j)) =
      C.capIncidenceMatrix ℝ (rows i) (cols j)
    rw [← C.map_capIncidenceMatrix (Int.castRingHom ℝ), Matrix.map_apply]
  have hdetR : ((C.capIncidenceMatrix ℝ).submatrix rows cols).det =
      (((C.capIncidenceMatrix ℤ).submatrix rows cols).det : ℝ) := by
    rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  rw [hdetR]; rcases hdet with hd | hd <;> simp [hd]

private theorem card_indShuntedIslands_le_card_vertexSet (C : Circuit α β) [Fintype V(C.graph)] :
    Fintype.card C.indShuntedIslands ≤ Fintype.card V(C.graph) := by
  let eVG : V(C.capSubgraph) ≃ V(C.graph) :=
    ⟨fun v ↦ ⟨v.1, C.vertexSet_capSubgraph.subset v.2⟩,
      fun v ↦ ⟨v.1, C.vertexSet_capSubgraph.symm.subset v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [C.card_indShuntedIslands_eq_componentCount]
  have hcardV : V(C.capSubgraph).ncard = Fintype.card V(C.capSubgraph) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact (C.capSubgraph.componentCount_le_ncard_vertexSet).trans_eq
    (hcardV.trans (Fintype.card_congr eVG))

/-- **Rank Formula for `Ω`**: over `ℝ`, the rank of the capacitive incidence matrix equals
`|V| - |Γ_I|`. -/
theorem Circuit.rank_capIncidenceMatrix_eq (C : Circuit α β)
    [Fintype V(C.graph)] [Finite E(C.graph)] :
    Matrix.rank (C.capIncidenceMatrix ℝ) =
      Fintype.card V(C.graph) - Fintype.card C.indShuntedIslands := by
  let n := Fintype.card V(C.graph) - Fintype.card C.indShuntedIslands
  obtain ⟨rows, cols, _, _, hunit⟩ := C.exists_isUnit_submatrix_capIncidenceMatrix_real
  have hle_rank : n ≤ Matrix.rank (C.capIncidenceMatrix ℝ) := by
    have hr := Matrix.rank_of_isUnit _ hunit; rw [Fintype.card_fin] at hr
    change ((C.capIncidenceMatrix ℝ).submatrix rows cols).rank = n at hr
    rw [← hr]; exact Matrix.rank_submatrix_le (C.capIncidenceMatrix ℝ) rows cols
  let b : C.indShuntedIslands → (V(C.capSubgraph) → ℝ) := fun U ↦ islandIndicatorReal U.1
  have hb_li : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]; intro g hg U
    have hpart := C.isVertexPartition_indShuntedIslands
    let v : V(C.capSubgraph) := ⟨(hpart.nonempty_of_mem U.2).some,
      hpart.subset_vertexSet U.2 (hpart.nonempty_of_mem U.2).some_mem⟩
    have hv := congrFun hg v; rw [Finset.sum_apply, Finset.sum_eq_single U] at hv
    · dsimp [b] at hv
      have hv1 : islandIndicatorReal U.1 v = 1 :=
        islandIndicatorReal_eq_one_of_mem (hpart.nonempty_of_mem U.2).some_mem
      rw [hv1, mul_one] at hv; exact hv
    · intro U' _ hne; dsimp [b]
      have hv_not : v.1 ∉ U'.1 := fun hvU' ↦
        hne (Subtype.ext (hpart.eq_of_mem U'.2 U.2 hvU' (hpart.nonempty_of_mem U.2).some_mem))
      have hv0 : islandIndicatorReal U'.1 v = 0 := islandIndicatorReal_eq_zero_of_notMem hv_not
      rw [hv0, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hb_span : Submodule.span ℝ (Set.range b) =
      LinearMap.ker (C.capIncidenceMatrix ℝ).mulVecLin := by
    ext β_vec; rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, C.capIncidenceMatrix_right_ker_real_iff]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker (C.capIncidenceMatrix ℝ).mulVecLin) =
      Fintype.card C.indShuntedIslands := by rw [← hb_span, finrank_span_eq_card hb_li]
  have hrk_null := (C.capIncidenceMatrix ℝ).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hker_dim, Module.finrank_fintype_fun_eq_card] at hrk_null
  have hv_card : Fintype.card V(C.capSubgraph) = Fintype.card V(C.graph) :=
    Fintype.card_congr
      ⟨fun v ↦ ⟨v.1, C.vertexSet_capSubgraph.subset v.2⟩,
        fun v ↦ ⟨v.1, C.vertexSet_capSubgraph.symm.subset v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hisland_le := card_indShuntedIslands_le_card_vertexSet C
  change Matrix.rank (C.capIncidenceMatrix ℝ) = n; omega

/-- Graph-theoretic topological genus `g = |C| - |V| + 1` of the capacitive subgraph of `C`. -/
noncomputable def Circuit.capGenus (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] : ℤ :=
  (Fintype.card E(C.capSubgraph) : ℤ) - (Fintype.card V(C.graph) : ℤ) + 1

theorem Circuit.capGenus_def (C : Circuit α β) [Fintype V(C.graph)] [Fintype E(C.graph)] :
    C.capGenus = (Fintype.card E(C.capSubgraph) : ℤ) - (Fintype.card V(C.graph) : ℤ) + 1 := rfl

/-- Cycle rank (first Betti number) `b_1(C) = dim_ℝ ker(Ωᵀ)` of the capacitive subgraph of `C`. -/
noncomputable def Circuit.capCycleRank (C : Circuit α β) [Fintype E(C.graph)] : ℕ :=
  Module.finrank ℝ (LinearMap.ker (C.capIncidenceMatrix ℝ)ᵀ.mulVecLin)

theorem Circuit.capCycleRank_def (C : Circuit α β) [Fintype E(C.graph)] :
    C.capCycleRank = Module.finrank ℝ (LinearMap.ker (C.capIncidenceMatrix ℝ)ᵀ.mulVecLin) := rfl

/-- Exact formula `b_1(C) = |C| - (|V| - |Γ_I|)` for the capacitive cycle rank. -/
theorem Circuit.capCycleRank_eq (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    C.capCycleRank = Fintype.card E(C.capSubgraph) -
      (Fintype.card V(C.graph) - Fintype.card C.indShuntedIslands) := by
  have hrk := (C.capIncidenceMatrix ℝ)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, C.rank_capIncidenceMatrix_eq, ← C.capCycleRank_def,
    Module.finrank_fintype_fun_eq_card] at hrk; omega

/-- Integer-cast form `b_1(C) = |C| - |V| + |Γ_I|` of the capacitive cycle rank formula. -/
theorem Circuit.capCycleRank_coe_int_eq (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    (C.capCycleRank : ℤ) =
      (Fintype.card E(C.capSubgraph) : ℤ) - (Fintype.card V(C.graph) : ℤ) +
        (Fintype.card C.indShuntedIslands : ℤ) := by
  have h1 := C.capCycleRank_eq
  have h2 : Fintype.card V(C.graph) - Fintype.card C.indShuntedIslands ≤
      Fintype.card E(C.capSubgraph) := by
    rw [← C.rank_capIncidenceMatrix_eq]; exact (C.capIncidenceMatrix ℝ).rank_le_card_height
  have h3 := card_indShuntedIslands_le_card_vertexSet C
  omega

/-- **Cyclomatic Identity**: `g - 1 = b_1(C) - |Γ_I|` for every finite circuit `C`. -/
theorem Circuit.cyclomatic_identity (C : Circuit α β)
    [Fintype V(C.graph)] [Fintype E(C.graph)] :
    C.capGenus - 1 = (C.capCycleRank : ℤ) - (Fintype.card C.indShuntedIslands : ℤ) := by
  rw [C.capGenus_def, C.capCycleRank_coe_int_eq]; ring

end NullspacesAndCyclomatic

/-! ### Benchmark Circuit Witness -/

section BenchmarkWitness

/-- Tail incidence map for the six-node, eight-branch benchmark circuit `fig2Graph`. -/
def fig2Tail : Fin 8 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 2 | 6 => 4 | 7 => 5

/-- Head incidence map for the six-node, eight-branch benchmark circuit `fig2Graph`. -/
def fig2Head : Fin 8 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 4 | 4 => 3 | 5 => 3 | 6 => 5 | 7 => 0

/-- Six-node, eight-branch multigraph of the superconducting circuit with parallel capacitive
branches (`e₂, e₃` between `v₄` and `v₅`), parallel inductive branches (`e₄, e₅` between `v₃` and
`v₄`), and an isolated capacitive node (`v₆`). -/
def fig2Graph : Graph (Fin 6) (Fin 8) where
  vertexSet := Set.univ; edgeSet := Set.univ
  IsLink e x y := (x = fig2Tail e ∧ y = fig2Head e) ∨ (x = fig2Head e ∧ y = fig2Tail e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
    (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨fig2Tail e, fig2Head e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- `Fintype` instance on vertices of `fig2Graph`. -/
instance instFintypeVertexFig2Graph : Fintype V(fig2Graph) :=
  Fintype.ofEquiv (Fin 6) (Equiv.Set.univ (Fin 6)).symm
/-- `Fintype` instance on edges of `fig2Graph`. -/
instance instFintypeEdgeFig2Graph : Fintype E(fig2Graph) :=
  Fintype.ofEquiv (Fin 8) (Equiv.Set.univ (Fin 8)).symm

/-- Reference orientation for `fig2Graph`. -/
def fig2Orientation : fig2Graph.Orientation where
  tail e := ⟨fig2Tail e, trivial⟩; head e := ⟨fig2Head e, trivial⟩; isLink _ := Or.inl ⟨rfl, rfl⟩

/-- Connectedness of the six-node benchmark multigraph `fig2Graph`. -/
theorem fig2Graph_connected : fig2Graph.Connected := by
  rw [Graph.connected_iff_forall_reachable]; refine ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
  have hlink : ∀ e : Fin 8, fig2Graph.Reachable (fig2Tail e) (fig2Head e) :=
    fun e ↦ Graph.IsLink.reachable (G := fig2Graph) (Or.inl ⟨rfl, rfl⟩)
  have h0 : ∀ z : Fin 6, fig2Graph.Reachable 0 z := fun z ↦ match z with
    | ⟨0, _⟩ => Graph.Reachable.refl (Set.mem_univ 0) | ⟨1, _⟩ => hlink 0
    | ⟨2, _⟩ => (hlink 0).trans (hlink 1) | ⟨3, _⟩ => ((hlink 0).trans (hlink 1)).trans (hlink 4)
    | ⟨4, _⟩ => (((hlink 0).trans (hlink 1)).trans (hlink 4)).trans (hlink 2)
    | ⟨5, _⟩ => ((((hlink 0).trans (hlink 1)).trans (hlink 4)).trans (hlink 2)).trans (hlink 6)
  exact (h0 x).symm.trans (h0 y)

/-- Concrete `Circuit` instantiation on `fig2Graph` with four capacitive branches `{0, 1, 2, 3}`
and four inductive branches `{4, 5, 6, 7}`. -/
def fig2Circuit : Circuit (Fin 6) (Fin 8) where
  graph := fig2Graph; orientation := fig2Orientation; capEdges := {e : Fin 8 | e.1 < 4}
  capEdges_subset _ _ := trivial; connected := fig2Graph_connected

/-- `Fintype` instance on vertices of `fig2Circuit.graph`. -/
instance instFintypeVertexFig2Circuit : Fintype V(fig2Circuit.graph) :=
  inferInstanceAs (Fintype V(fig2Graph))
/-- `Fintype` instance on edges of `fig2Circuit.graph`. -/
instance instFintypeEdgeFig2Circuit : Fintype E(fig2Circuit.graph) :=
  inferInstanceAs (Fintype E(fig2Graph))

private def fig2Bucket (x : Fin 6) : Fin 3 := if x.1 < 3 then 0 else if x.1 < 5 then 1 else 2
private def fig2Island : Fin 3 → Set (Fin 6) := fun i ↦ {x : Fin 6 | fig2Bucket x = i}

/-- Verification of island count (`3`), capacitive incidence rank (`3`), cycle rank (`1`), and
topological genus (`-1`) on `fig2Circuit`. -/
theorem fig2Circuit_invariants :
    Fintype.card fig2Circuit.indShuntedIslands = 3 ∧
      Matrix.rank (fig2Circuit.capIncidenceMatrix ℝ) = 3 ∧
      fig2Circuit.capCycleRank = 1 ∧ fig2Circuit.capGenus = -1 := by
  have hV : Fintype.card V(fig2Circuit.graph) = 6 := by
    change Fintype.card (Set.univ : Set (Fin 6)) = 6
    rw [Fintype.card_congr (Equiv.Set.univ (Fin 6)), Fintype.card_fin]
  have hE : Fintype.card E(fig2Circuit.capSubgraph) = 4 := by
    let eCap : E(fig2Circuit.capSubgraph) ≃ Fin 4 :=
      { toFun := fun e ↦ ⟨e.1.1, e.2.2⟩, invFun := fun i ↦ ⟨⟨i.1, by omega⟩, ⟨trivial, i.2⟩⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eCap, Fintype.card_fin]
  have hrCap : ∀ e : Fin 8, e.1 < 4 →
      fig2Circuit.capSubgraph.Reachable (fig2Tail e) (fig2Head e) := fun e he ↦
    Graph.IsLink.reachable (G := fig2Circuit.capSubgraph) (e := e)
      (by simp [Circuit.capSubgraph_def, fig2Circuit, fig2Graph, fig2Tail, fig2Head, he])
  have hr01 : fig2Circuit.capSubgraph.Reachable 0 1 := hrCap 0 (by decide)
  have hr12 : fig2Circuit.capSubgraph.Reachable 1 2 := hrCap 1 (by decide)
  have hr34 : fig2Circuit.capSubgraph.Reachable 3 4 := hrCap 2 (by decide)
  have hreach_bucket : ∀ {a b : Fin 6},
      fig2Circuit.capSubgraph.Reachable a b ↔ fig2Bucket a = fig2Bucket b := by
    intro a b; constructor
    · intro hr; obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
      induction p with
      | nil => rfl
      | @cons u w z e he p ih =>
        obtain ⟨he_lt, he_link⟩ : e.1 < 4 ∧ fig2Graph.IsLink e u w := by
          simpa [Circuit.capSubgraph_def, fig2Circuit] using he
        have step_eq : fig2Bucket u = fig2Bucket w := by
          fin_cases e
          all_goals first | exact absurd he_lt (by decide)
                          | (rcases he_link with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
        exact step_eq.trans ih
    · intro hb; fin_cases a <;> fin_cases b <;> simp only [fig2Bucket] at hb
      all_goals
        first | exact absurd hb (by decide) | exact Graph.Reachable.refl trivial
              | exact hr01 | exact hr01.symm | exact hr12 | exact hr12.symm
              | exact hr01.trans hr12 | exact (hr01.trans hr12).symm | exact hr34 | exact hr34.symm
  have hcomp_set : fig2Circuit.indShuntedIslands = Set.range fig2Island := by
    ext S; simp only [Circuit.indShuntedIslands_def, Graph.mem_componentPartition_iff,
      Set.mem_range]; constructor
    · rintro ⟨K, rfl⟩; obtain ⟨x, hx⟩ := K.property.nonempty
      refine ⟨fig2Bucket x, ?_⟩; rw [(K.eq_connectedComponentOf hx)]; ext y
      rw [Graph.mem_vertexSet_connectedComponentOf_iff (G := fig2Circuit.capSubgraph)]
      simp only [fig2Island, Set.mem_ofPred_eq, hreach_bucket, eq_comm]
    · rintro ⟨i, rfl⟩
      let r : Fin 6 := match i with | 0 => 0 | 1 => 3 | 2 => 5
      have hr_bucket : fig2Bucket r = i := by fin_cases i <;> decide
      refine ⟨fig2Circuit.capSubgraph.connectedComponentOf r
        (by rw [fig2Circuit.vertexSet_capSubgraph]; trivial), ?_⟩; ext y
      rw [Graph.mem_vertexSet_connectedComponentOf_iff (G := fig2Circuit.capSubgraph)]
      simp only [fig2Island, Set.mem_ofPred_eq, hreach_bucket, hr_bucket, eq_comm]
  have hinj : Function.Injective fig2Island := by
    intro i j hEq; let pt : Fin 3 → Fin 6 := fun k ↦ match k with | 0 => 0 | 1 => 3 | 2 => 5
    have hi : pt i ∈ fig2Island i := by
      fin_cases i <;> simp only [pt, fig2Island, Set.mem_ofPred_eq] <;> decide
    have hj : pt i ∈ fig2Island j := by rwa [← hEq]
    revert hj; fin_cases i <;> fin_cases j <;>
      simp only [pt, fig2Island, Set.mem_ofPred_eq] <;> decide
  let fIsl : Fin 3 → fig2Circuit.indShuntedIslands :=
    fun i ↦ ⟨fig2Island i, hcomp_set ▸ Set.mem_range_self i⟩
  have hcard_islands : Fintype.card fig2Circuit.indShuntedIslands = 3 := by
    rw [← Fintype.card_congr (Equiv.ofBijective fIsl ⟨fun i j h ↦ hinj (congrArg Subtype.val h),
      fun S ↦ by obtain ⟨i, hi⟩ : ∃ i, fig2Island i = S.1 := by simpa [hcomp_set] using S.2
                 exact ⟨i, Subtype.ext hi⟩⟩), Fintype.card_fin]
  have hrk := fig2Circuit.rank_capIncidenceMatrix_eq; have hcyc := fig2Circuit.capCycleRank_eq
  have hgen : fig2Circuit.capGenus = -1 := by rw [fig2Circuit.capGenus_def, hE, hV]; norm_num
  refine ⟨hcard_islands, ?_, ?_, hgen⟩ <;> omega

end BenchmarkWitness

end Papers.arxiv_2304_08531
