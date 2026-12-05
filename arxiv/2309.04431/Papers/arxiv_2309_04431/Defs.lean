module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. R. Kschischang, F. Manganiello, A.
   Ravagnani, K. Savary, "External Codes for Multiple Unicast Networks via Interference
   Alignment", arXiv:2309.04431 (v1), https://arxiv.org/abs/2309.04431. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.FieldTheory.Finite.SepClosedSubfield
public import PaperLib.InformationTheory.Coding.AdversarialNetwork

/-!
# Core Definitions: Field Extensions, Multiple Unicast Networks, Network Codes, and `q`-LMUCs

This module defines the core mathematical structures of Section 2 of F. R. Kschischang, F.
Manganiello, A. Ravagnani, and K.
Savary, *External Codes for Multiple Unicast Networks via Interference Alignment*
(`arXiv:2309.04431v1`), built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Canonical degree-`m` finite field extensions** (`extIntermediateField`, `extField`):
   for any finite field `𝔽_q` and `m ≥ 1`, the fixed field `𝔽_{q^m}` inside
   `AlgebraicClosure 𝔽_q` of cardinality `q^m` and `𝔽_q`-dimension `m`.
2. **Multiple unicast networks** (`MultipleUnicastNetwork`, Definition 2):
   built over `DirectedMultigraph V E`, `DirectedMultigraph.IsAcyclic`, and
   `DirectedMultigraph.DirectedWalk`, together with indegree `∂⁻(V)` (`inDegree`), outdegree
   `∂⁺(V)` (`outDegree`), ordered incoming/outgoing edge selectors (`inEdge`, `outEdge`), and
   intermediate vertices `𝒱*` (`intermediateVertices`).
3. **Linear network codes** (`NetworkCode`, Definition 3), symbol propagation (`edgeSymbolAux`,
   `edgeSymbol`), single-use received vectors (`singleShotReceived`), and induced end-to-end
   transfer matrices (`inducedTransferMatrix`).
4. **`q`-ary linear multiple unicast channels** (`LMUC`, Definition 6):
   4-tuples `ℒ = (n, s, t, F)` with block transfer matrices `F_{i,j} ∈ 𝔽_q^{s_i × t_j}`, module
   matrix action (`LMUC.actMatrix`), projections `π_i` (`LMUC.proj`), and multi-use channel
   outputs (`LMUC.fullChannelOutput`, `LMUC.channelOutput`).

## Main declarations

* `Papers.arxiv_2309_04431.extField`: canonical degree-`m` extension field `𝔽_{q^m}` over `𝔽_q`.
* `Papers.arxiv_2309_04431.MultipleUnicastNetwork`: Definition 2.
* `Papers.arxiv_2309_04431.NetworkCode`: Definition 3 (linear network code for `𝒩`).
* `Papers.arxiv_2309_04431.LMUC`: Definition 6 (`\label{def:LMUC}`, `q`-LMUC).
-/

public section

namespace Papers.arxiv_2309_04431

open Matrix BigOperators

/-! ### 1. Canonical Degree-`m` Finite Field Extension `𝔽_{q^m}` -/

section ExtField

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- Given a finite field `Fq` of cardinality `q` and `m : ℕ` (with `max m 1` ensuring finiteness
for all `m : ℕ`), `extIntermediateField Fq m` is the fixed field inside `AlgebraicClosure Fq` of
the `(max m 1)`-th power of the arithmetic Frobenius `x ↦ x ^ q`. -/
noncomputable def extIntermediateField (m : ℕ) :
    IntermediateField Fq (AlgebraicClosure Fq) :=
  IntermediateField.fixedField
    (Subgroup.zpowers
      (FiniteField.frobeniusAlgEquivOfAlgebraic Fq (AlgebraicClosure Fq) ^ max m 1))

/-- The canonical degree-`m` field extension `𝔽_{q^m}` of a finite field `Fq` (for `m ≥ 1`),
realized as the carrier of `extIntermediateField Fq m` inside `AlgebraicClosure Fq`. -/
abbrev extField (m : ℕ) : Type _ :=
  ↥(extIntermediateField Fq m)

/-- The cardinality of `extField Fq m` as a natural number equals
`(Fintype.card Fq) ^ (max m 1)`. -/
theorem natCard_extField_eq_max (m : ℕ) :
    Nat.card (extField Fq m) = Fintype.card Fq ^ max m 1 :=
  TauCeti.natCard_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow
    Fq (AlgebraicClosure Fq) (Nat.ne_of_gt (Nat.le_max_right m 1))

/-- For `m ≥ 1`, `Nat.card (extField Fq m) = Fintype.card Fq ^ m`. -/
theorem natCard_extField {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (extField Fq m) = Fintype.card Fq ^ m := by
  rw [natCard_extField_eq_max, Nat.max_eq_left hm]

/-- The extension `extField Fq m` is always finite. -/
scoped instance instFiniteExtField (m : ℕ) : Finite (extField Fq m) := by
  apply Nat.finite_of_card_ne_zero
  rw [natCard_extField_eq_max]
  exact pow_ne_zero _ Fintype.card_ne_zero

/-- Noncomputable `Fintype` structure on `extField Fq m`. -/
noncomputable scoped instance instFintypeExtField (m : ℕ) : Fintype (extField Fq m) :=
  Fintype.ofFinite (extField Fq m)

/-- Classical `DecidableEq` instance on `extField Fq m`. -/
noncomputable scoped instance instDecidableEqExtField (m : ℕ) :
    DecidableEq (extField Fq m) :=
  Classical.typeDecidableEq _

/-- For `m ≥ 1`, `Fintype.card (extField Fq m) = Fintype.card Fq ^ m`. -/
@[simp]
theorem card_extField {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (extField Fq m) = Fintype.card Fq ^ m := by
  rw [← Nat.card_eq_fintype_card, natCard_extField Fq hm]

/-- The `Fq`-vector space dimension of `extField Fq m` equals `max m 1`. -/
theorem finrank_extField_eq_max (m : ℕ) :
    Module.finrank Fq (extField Fq m) = max m 1 :=
  TauCeti.finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow
    Fq (AlgebraicClosure Fq) (Nat.ne_of_gt (Nat.le_max_right m 1))

/-- For `m ≥ 1`, the degree `[𝔽_{q^m} : 𝔽_q]` of `extField Fq m` over `Fq` equals `m`. -/
@[simp]
theorem finrank_extField {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank Fq (extField Fq m) = m := by
  rw [finrank_extField_eq_max, Nat.max_eq_left hm]

end ExtField

/-! ### 2. Multiple Unicast Networks (Definition 2) -/

/-- Any directed multigraph admitting a strictly increasing vertex level function `topOrder` is
acyclic (`DirectedMultigraph.IsAcyclic`). -/
theorem isAcyclic_of_topOrder {V E : Type*} (G : DirectedMultigraph V E)
    (topOrder : V → ℕ) (htop : ∀ e : E, topOrder (G.src e) < topOrder (G.tgt e)) :
    G.IsAcyclic := by
  rw [DirectedMultigraph.isAcyclic_iff]
  intro v hcycle
  have hlt : ∀ {u w : V},
      Relation.TransGen (fun x y ↦ ∃ e : E, G.src e = x ∧ G.tgt e = y) u w →
        topOrder u < topOrder w := by
    intro u w h
    induction h with
    | single step =>
      rcases step with ⟨e, rfl, rfl⟩
      exact htop e
    | tail _ step ih =>
      rcases step with ⟨e, rfl, rfl⟩
      exact lt_trans ih (htop e)
  exact lt_irrefl _ (hlt hcycle)

/-- Helper establishing disjointness of ranges from pairwise distinctness. -/
theorem disjoint_range_of_ne {α β γ : Type*} {f : α → γ} {g : β → γ}
    (h : ∀ a b, f a ≠ g b) : Disjoint (Set.range f) (Set.range g) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and,
    forall_exists_index]
  rintro a rfl ⟨b, hgb⟩
  exact h a b hgb.symm

/-- **Definition 2**: A **multiple unicast network**
`𝒩 = (𝒱, ℰ, (S₁, …, Sₙ), (T₁, …, Tₙ))` consists of:
- (A) a finite, directed, acyclic multigraph `graph : DirectedMultigraph V E` with linearly ordered
  edge list `edges` (fixing local edge orderings at each vertex),
- (B) a positive integer `n ≥ 1`,
- (C) `n` distinct source vertices `S₁, …, Sₙ ∈ 𝒱`,
- (D) `n` distinct terminal (sink) vertices `T₁, …, Tₙ ∈ 𝒱`,
- (E) `{S₁, …, Sₙ} ∩ {T₁, …, Tₙ} = ∅`,
- (F) for every `i ∈ {1, …, n}`, a directed walk in `(𝒱, ℰ)` from `S_i` to `T_i`,
- (G) sources have no incoming edges and terminals have no outgoing edges,
- (H) for every vertex `v ∈ 𝒱`, a directed walk from some `S_i` to `v` and from `v` to some
  `T_j`. -/
structure MultipleUnicastNetwork (V E : Type*) [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] where
  /-- Underlying directed multigraph `(𝒱, ℰ)`. -/
  graph : DirectedMultigraph V E
  /-- Condition (A): `(𝒱, ℰ)` is acyclic. -/
  acyclic : graph.IsAcyclic
  /-- Linearly ordered list of all network edges `ℰ`. -/
  edges : List E
  /-- Each edge appears once in `edges`. -/
  edges_nodup : edges.Nodup
  /-- Every edge of `ℰ` belongs to `edges`. -/
  mem_edges : ∀ e : E, e ∈ edges
  /-- Number of source-terminal pairs `n`. -/
  n : ℕ
  /-- Condition (B): `n ≥ 1`. -/
  one_le_n : 1 ≤ n
  /-- Source vertices `(S₁, …, Sₙ)`. -/
  S : Fin n → V
  /-- Terminal (sink) vertices `(T₁, …, Tₙ)`. -/
  T : Fin n → V
  /-- Condition (C): `S₁, …, Sₙ` are distinct vertices. -/
  sources_injective : Function.Injective S
  /-- Condition (D): `T₁, …, Tₙ` are distinct vertices. -/
  terminals_injective : Function.Injective T
  /-- Condition (E): `{S₁, …, Sₙ} ∩ {T₁, …, Tₙ} = ∅`. -/
  disjoint_sources_terminals : Disjoint (Set.range S) (Set.range T)
  /-- Condition (F): for every `i ∈ {1, …, n}`, there exists a directed walk from `S_i` to
  `T_i`. -/
  source_to_terminal_path :
    ∀ i : Fin n, Nonempty (graph.DirectedWalk Finset.univ (S i) (T i))
  /-- Condition (G), part 1: sources do not have incoming edges. -/
  source_no_incoming : ∀ (i : Fin n) (e : E), graph.tgt e ≠ S i
  /-- Condition (G), part 2: terminals do not have outgoing edges. -/
  terminal_no_outgoing : ∀ (i : Fin n) (e : E), graph.src e ≠ T i
  /-- Condition (H), part 1: for every `v ∈ 𝒱`, there is a directed walk from some `S_i` to
  `v`. -/
  path_from_source :
    ∀ v : V, ∃ i : Fin n, Nonempty (graph.DirectedWalk Finset.univ (S i) v)
  /-- Condition (H), part 2: for every `v ∈ 𝒱`, there is a directed walk from `v` to some
  `T_j`. -/
  path_to_terminal :
    ∀ v : V, ∃ j : Fin n, Nonempty (graph.DirectedWalk Finset.univ v (T j))

namespace MultipleUnicastNetwork

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (N : MultipleUnicastNetwork V E)

/-- The ordered list of incoming edges incident to vertex `v ∈ 𝒱`. -/
@[expose] def inEdgesList (v : V) : List E :=
  N.edges.filter (fun e ↦ decide (N.graph.tgt e = v))

theorem inEdgesList_def (v : V) :
    N.inEdgesList v = N.edges.filter (fun e ↦ decide (N.graph.tgt e = v)) :=
  rfl

/-- The ordered list of outgoing edges incident from vertex `v ∈ 𝒱`. -/
@[expose] def outEdgesList (v : V) : List E :=
  N.edges.filter (fun e ↦ decide (N.graph.src e = v))

theorem outEdgesList_def (v : V) :
    N.outEdgesList v = N.edges.filter (fun e ↦ decide (N.graph.src e = v)) :=
  rfl

/-- Indegree `∂⁻(v)` of vertex `v ∈ 𝒱`: the number of edges incident to `v`. -/
@[expose] def inDegree (v : V) : ℕ :=
  (N.inEdgesList v).length

theorem inDegree_def (v : V) : N.inDegree v = (N.inEdgesList v).length :=
  rfl

/-- Outdegree `∂⁺(v)` of vertex `v ∈ 𝒱`: the number of edges incident from `v`. -/
@[expose] def outDegree (v : V) : ℕ :=
  (N.outEdgesList v).length

theorem outDegree_def (v : V) : N.outDegree v = (N.outEdgesList v).length :=
  rfl

/-- The `a`-th incoming edge at vertex `v` in increasing edge order. -/
@[expose] def inEdge (v : V) (a : Fin (N.inDegree v)) : E :=
  (N.inEdgesList v)[a.1]

theorem inEdge_def (v : V) (a : Fin (N.inDegree v)) :
    N.inEdge v a = (N.inEdgesList v)[a.1] :=
  rfl

/-- The `b`-th outgoing edge at vertex `v` in increasing edge order. -/
@[expose] def outEdge (v : V) (b : Fin (N.outDegree v)) : E :=
  (N.outEdgesList v)[b.1]

theorem outEdge_def (v : V) (b : Fin (N.outDegree v)) :
    N.outEdge v b = (N.outEdgesList v)[b.1] :=
  rfl

/-- The ordered `inDegree v` coincides with `N.graph.indeg v`. -/
theorem inDegree_eq_indeg (v : V) : N.inDegree v = N.graph.indeg v := by
  have hnodup : (N.inEdgesList v).Nodup := N.edges_nodup.filter _
  rw [inDegree_def, ← List.toFinset_card_of_nodup hnodup,
    DirectedMultigraph.indeg_def, DirectedMultigraph.inEdges_def]
  congr 1
  ext e
  simp [inEdgesList_def, N.mem_edges e]

/-- The ordered `outDegree v` coincides with `N.graph.outdeg v`. -/
theorem outDegree_eq_outdeg (v : V) : N.outDegree v = N.graph.outdeg v := by
  have hnodup : (N.outEdgesList v).Nodup := N.edges_nodup.filter _
  rw [outDegree_def, ← List.toFinset_card_of_nodup hnodup,
    DirectedMultigraph.outdeg_def, DirectedMultigraph.outEdges_def]
  congr 1
  ext e
  simp [outEdgesList_def, N.mem_edges e]

@[simp]
theorem tgt_inEdge (v : V) (a : Fin (N.inDegree v)) :
    N.graph.tgt (N.inEdge v a) = v := by
  have hmem : N.inEdge v a ∈ N.inEdgesList v := List.getElem_mem a.2
  simp only [inEdgesList_def, List.mem_filter, decide_eq_true_eq] at hmem
  exact hmem.2

@[simp]
theorem src_outEdge (v : V) (b : Fin (N.outDegree v)) :
    N.graph.src (N.outEdge v b) = v := by
  have hmem : N.outEdge v b ∈ N.outEdgesList v := List.getElem_mem b.2
  simp only [outEdgesList_def, List.mem_filter, decide_eq_true_eq] at hmem
  exact hmem.2

/-- The outgoing edges `outEdge v` at any vertex `v` are pairwise distinct. -/
theorem outEdge_injective (v : V) : Function.Injective (N.outEdge v) := by
  intro b₁ b₂ h
  have hnodup : (N.outEdgesList v).Nodup := N.edges_nodup.filter _
  exact Fin.ext (hnodup.getElem_inj_iff.mp h)

/-- Every edge `e` with `src e = v` appears as `N.outEdge v b` for a unique `b`. -/
theorem exists_outEdge_of_src_eq {v : V} {e : E} (h : N.graph.src e = v) :
    ∃ b : Fin (N.outDegree v), N.outEdge v b = e := by
  have hmem : e ∈ N.outEdgesList v := by
    simp [outEdgesList_def, N.mem_edges e, h]
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  exact ⟨⟨k, hk⟩, hget⟩

/-- The incoming edges `inEdge v` at any vertex `v` are pairwise distinct. -/
theorem inEdge_injective (v : V) : Function.Injective (N.inEdge v) := by
  intro a₁ a₂ h
  have hnodup : (N.inEdgesList v).Nodup := N.edges_nodup.filter _
  exact Fin.ext (hnodup.getElem_inj_iff.mp h)

/-- Every edge `e` with `tgt e = v` appears as `N.inEdge v a` for a unique `a`. -/
theorem exists_inEdge_of_tgt_eq {v : V} {e : E} (h : N.graph.tgt e = v) :
    ∃ a : Fin (N.inDegree v), N.inEdge v a = e := by
  have hmem : e ∈ N.inEdgesList v := by
    simp [inEdgesList_def, N.mem_edges e, h]
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  exact ⟨⟨k, hk⟩, hget⟩

/-- The set `𝒱* = 𝒱 \ ({S₁, …, Sₙ} ∪ {T₁, …, Tₙ})` of intermediate (nonsource and nonterminal)
network vertices. -/
def intermediateVertices : Set V :=
  Set.univ \ (Set.range N.S ∪ Set.range N.T)

theorem intermediateVertices_def :
    N.intermediateVertices = Set.univ \ (Set.range N.S ∪ Set.range N.T) := by
  rfl

@[simp]
theorem mem_intermediateVertices_iff (v : V) :
    v ∈ N.intermediateVertices ↔ (∀ i, N.S i ≠ v) ∧ (∀ j, N.T j ≠ v) := by
  simp [intermediateVertices_def, Set.mem_range, not_or]

/-- Every source `S_i` has indegree `∂⁻(S_i) = 0`. -/
@[simp]
theorem inDegree_source (i : Fin N.n) : N.inDegree (N.S i) = 0 := by
  simp only [inDegree_def, inEdgesList_def, List.length_eq_zero_iff, List.filter_eq_nil_iff,
    decide_eq_true_eq]
  intro e _
  exact N.source_no_incoming i e

/-- Every terminal `T_i` has outdegree `∂⁺(T_i) = 0`. -/
@[simp]
theorem outDegree_terminal (i : Fin N.n) : N.outDegree (N.T i) = 0 := by
  simp only [outDegree_def, outEdgesList_def, List.length_eq_zero_iff, List.filter_eq_nil_iff,
    decide_eq_true_eq]
  intro e _
  exact N.terminal_no_outgoing i e

end MultipleUnicastNetwork

/-! ### 3. Linear Network Codes and Transfer Matrices (Definition 3) -/

/-- **Definition 3**: A **linear network code** `ℱ` over `𝔽_q` for a multiple unicast network `𝒩`
is a tuple of local coding matrices `ℱ_V ∈ 𝔽_q^{∂⁻(V) × ∂⁺(V)}` indexed by the intermediate
network nodes `V ∈ 𝒱*` (stored as a family over `V` since `∂⁻(S_i) = 0` and `∂⁺(T_i) = 0` make
source and terminal matrices empty `0 × ∂⁺(S_i)` and `∂⁻(T_i) × 0`). -/
structure NetworkCode {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (N : MultipleUnicastNetwork V E) (Fq : Type*) where
  /-- The local linear coding matrix `ℱ_V ∈ 𝔽_q^{∂⁻(V) × ∂⁺(V)}` at vertex `V`. -/
  localMatrix : ∀ v : V, Matrix (Fin (N.inDegree v)) (Fin (N.outDegree v)) Fq

namespace NetworkCode

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {N : MultipleUnicastNetwork V E} {Fq : Type*}

/-- Pushforward of a linear network code along a function `f : Fq → S`. -/
@[expose] def map {S : Type*} (f : Fq → S) (F : NetworkCode N Fq) : NetworkCode N S where
  localMatrix v := (F.localMatrix v).map f

@[simp]
theorem map_localMatrix {S : Type*} (f : Fq → S) (F : NetworkCode N Fq) (v : V) :
    (F.map f).localMatrix v = (F.localMatrix v).map f :=
  rfl

variable [Semiring Fq]

/-- Auxiliary structural recursion on `fuel : ℕ` computing the symbol propagated along edge `e ∈ ℰ`
when source `S_i` transmits `x_i ∈ 𝔽_q^{∂⁺(S_i)}`. -/
@[expose] def edgeSymbolAux : ℕ → (F : NetworkCode N Fq) →
    (∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) → E → Fq
  | 0, _, _, _ => 0
  | fuel + 1, F, x, e =>
    let v := N.graph.src e
    (∑ i : Fin N.n, ∑ b : Fin (N.outDegree (N.S i)),
      if N.outEdge (N.S i) b = e then x i b else 0) +
    ∑ b : Fin (N.outDegree v),
      if N.outEdge v b = e then
        ∑ a : Fin (N.inDegree v),
          edgeSymbolAux fuel F x (N.inEdge v a) * F.localMatrix v a b
      else 0

@[simp]
theorem edgeSymbolAux_zero (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) :
    edgeSymbolAux 0 F x e = 0 :=
  rfl

theorem edgeSymbolAux_succ (fuel : ℕ) (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) :
    edgeSymbolAux (fuel + 1) F x e =
      (∑ i : Fin N.n, ∑ b : Fin (N.outDegree (N.S i)),
        if N.outEdge (N.S i) b = e then x i b else 0) +
      ∑ b : Fin (N.outDegree (N.graph.src e)),
        if N.outEdge (N.graph.src e) b = e then
          ∑ a : Fin (N.inDegree (N.graph.src e)),
            edgeSymbolAux fuel F x (N.inEdge (N.graph.src e) a) *
              F.localMatrix (N.graph.src e) a b
        else 0 :=
  rfl

/-- Given a network code `ℱ` for `𝒩` and single-use source input vectors
`x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq`, `edgeSymbol F x e` is the symbol propagated
along edge `e ∈ ℰ`, evaluated at the stabilizing depth bound `Fintype.card E + 1`. -/
@[expose] def edgeSymbol (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) : Fq :=
  edgeSymbolAux (Fintype.card E + 1) F x e

theorem edgeSymbol_def (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) :
    F.edgeSymbol x e = edgeSymbolAux (Fintype.card E + 1) F x e :=
  rfl

/-- The vector `y_j ∈ 𝔽_q^{∂⁻(T_j)}` observed by terminal `T_j` on its incoming edges in a single
channel use when source `S_i` transmits `x_i ∈ 𝔽_q^{∂⁺(S_i)}`. -/
@[expose] def singleShotReceived (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq)
    (j : Fin N.n) : Fin (N.inDegree (N.T j)) → Fq :=
  fun c ↦ F.edgeSymbol x (N.inEdge (N.T j) c)

@[simp]
theorem singleShotReceived_apply (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq)
    (j : Fin N.n) (c : Fin (N.inDegree (N.T j))) :
    F.singleShotReceived x j c = F.edgeSymbol x (N.inEdge (N.T j) c) :=
  rfl

/-- The end-to-end transfer matrix `F_{i,j} ∈ 𝔽_q^{∂⁺(S_i) × ∂⁻(T_j)}` from source `S_i` to
terminal `T_j` induced by the linear network code `ℱ`. -/
@[expose] def inducedTransferMatrix (F : NetworkCode N Fq)
    (i j : Fin N.n) :
    Matrix (Fin (N.outDegree (N.S i))) (Fin (N.inDegree (N.T j))) Fq :=
  fun a c ↦
    F.edgeSymbol
      (fun i' a' ↦ if N.outEdge (N.S i') a' = N.outEdge (N.S i) a then 1 else 0)
      (N.inEdge (N.T j) c)

theorem inducedTransferMatrix_apply (F : NetworkCode N Fq) (i j : Fin N.n)
    (a : Fin (N.outDegree (N.S i))) (c : Fin (N.inDegree (N.T j))) :
    F.inducedTransferMatrix i j a c =
      F.edgeSymbol
        (fun i' a' ↦ if N.outEdge (N.S i') a' = N.outEdge (N.S i) a then 1 else 0)
        (N.inEdge (N.T j) c) :=
  rfl

end NetworkCode

/-! ### 4. `q`-ary Linear Multiple Unicast Channels (`q`-LMUC, Definition 6) -/

/-- **Definition 6**: A **`q`-ary linear multiple unicast channel (`q`-LMUC)**
`ℒ = (n, s, t, F)` over a field `Fq` consists of:
- a positive integer `n ≥ 1` (number of source-terminal pairs),
- tuples `s = (s₁, …, sₙ) ∈ ℕ_+^n` and `t = (t₁, …, tₙ) ∈ ℕ_+^n` of positive integers,
- a block transfer matrix `F ∈ 𝔽_q^{s × t}` where `s = ∑_{i=1}^n s_i` and `t = ∑_{j=1}^n t_j`,
  indexed by `(Σ i : Fin n, Fin (s i)) × (Σ j : Fin n, Fin (t j))` so that block `F_{i,j}` has
  size `s_i × t_j`. -/
structure LMUC (Fq : Type*) where
  /-- Number of source-terminal pairs `n`. -/
  n : ℕ
  /-- Positivity of `n`: `n ≥ 1`. -/
  one_le_n : 1 ≤ n
  /-- Source outdegree tuple `s = (s₁, …, sₙ)`. -/
  s : Fin n → ℕ
  /-- Positivity of `s_i`: each `s_i ∈ ℕ = {1, 2, …}`. -/
  one_le_s : ∀ i : Fin n, 1 ≤ s i
  /-- Terminal indegree tuple `t = (t₁, …, tₙ)`. -/
  t : Fin n → ℕ
  /-- Positivity of `t_j`: each `t_j ∈ ℕ = {1, 2, …}`. -/
  one_le_t : ∀ j : Fin n, 1 ≤ t j
  /-- Full transfer matrix `F ∈ 𝔽_q^{s × t}` indexed by block coordinates. -/
  F : Matrix (Σ i : Fin n, Fin (s i)) (Σ j : Fin n, Fin (t j)) Fq

namespace LMUC

variable {Fq : Type*} (L : LMUC Fq)

instance instNeZeroN : NeZero L.n :=
  ⟨Nat.ne_of_gt L.one_le_n⟩

instance instNeZeroS (i : Fin L.n) : NeZero (L.s i) :=
  ⟨Nat.ne_of_gt (L.one_le_s i)⟩

instance instNeZeroT (j : Fin L.n) : NeZero (L.t j) :=
  ⟨Nat.ne_of_gt (L.one_le_t j)⟩

/-- Total number of source input symbols `s = ∑_{i=1}^n s_i`. -/
def totalSourceDim : ℕ :=
  ∑ i : Fin L.n, L.s i

theorem totalSourceDim_def : L.totalSourceDim = ∑ i : Fin L.n, L.s i := by
  rfl

/-- Total number of terminal output symbols `t = ∑_{j=1}^n t_j`. -/
def totalTerminalDim : ℕ :=
  ∑ j : Fin L.n, L.t j

theorem totalTerminalDim_def : L.totalTerminalDim = ∑ j : Fin L.n, L.t j := by
  rfl

/-- The `(i, j)` block `F_{i,j} ∈ 𝔽_q^{s_i × t_j}` of the transfer matrix `F`. -/
@[expose] def block (i j : Fin L.n) : Matrix (Fin (L.s i)) (Fin (L.t j)) Fq :=
  fun a b ↦ L.F ⟨i, a⟩ ⟨j, b⟩

@[simp]
theorem block_apply (i j : Fin L.n) (a : Fin (L.s i)) (b : Fin (L.t j)) :
    L.block i j a b = L.F ⟨i, a⟩ ⟨j, b⟩ :=
  rfl

/-- Constructor building an `LMUC` from its block matrices `F_{i,j} ∈ 𝔽_q^{s_i × t_j}`. -/
abbrev ofBlocks (n : ℕ) (hn : 1 ≤ n) (s t : Fin n → ℕ)
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j)
    (blocks : ∀ i j : Fin n, Matrix (Fin (s i)) (Fin (t j)) Fq) : LMUC Fq where
  n := n
  one_le_n := hn
  s := s
  one_le_s := hs
  t := t
  one_le_t := ht
  F := fun ⟨i, a⟩ ⟨j, b⟩ ↦ blocks i j a b

@[simp]
theorem block_ofBlocks (n : ℕ) (hn : 1 ≤ n) (s t : Fin n → ℕ)
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j)
    (blocks : ∀ i j : Fin n, Matrix (Fin (s i)) (Fin (t j)) Fq) (i j : Fin n) :
    (ofBlocks n hn s t hs ht blocks).block i j = blocks i j :=
  rfl

/-- Uncurrying a tuple of source inputs `x = (x₁, …, xₙ) ∈ E^{s_1} × ⋯ × E^{s_n}` into
a single row vector in `E^s`. -/
@[expose] def joinInput {E : Type*} (x : ∀ i : Fin L.n, Fin (L.s i) → E) :
    (Σ i : Fin L.n, Fin (L.s i)) → E :=
  fun ⟨i, a⟩ ↦ x i a

@[simp]
theorem joinInput_apply {E : Type*} (x : ∀ i : Fin L.n, Fin (L.s i) → E)
    (i : Fin L.n) (a : Fin (L.s i)) :
    L.joinInput x ⟨i, a⟩ = x i a :=
  rfl

/-- The projection `π_i : E^t → E^{t_i}` onto the `i`-th terminal's block of coordinates
(`FFAK.tex:558`). -/
@[expose] def proj {E : Type*} (i : Fin L.n) (y : (Σ j : Fin L.n, Fin (L.t j)) → E) :
    Fin (L.t i) → E :=
  fun b ↦ y ⟨i, b⟩

@[simp]
theorem proj_apply {E : Type*} (i : Fin L.n)
    (y : (Σ j : Fin L.n, Fin (L.t j)) → E) (b : Fin (L.t i)) :
    L.proj i y b = y ⟨i, b⟩ :=
  rfl

section ModuleAction

variable [CommSemiring Fq] {E : Type*} [AddCommMonoid E] [Module Fq E]

/-- Right action of an `𝔽_q`-matrix `M ∈ 𝔽_q^{A × B}` on a row vector `v ∈ E^A` over an
`𝔽_q`-module (or `𝔽_q`-algebra field extension `E = 𝔽_{q^m}`), sending `v` to the row vector
`b ↦ ∑ a, M_{a,b} • v_a`. -/
@[expose] def actMatrix {A B : Type*} [Fintype A] (v : A → E) (M : Matrix A B Fq) : B → E :=
  fun b ↦ ∑ a : A, M a b • v a

@[simp]
theorem actMatrix_apply {A B : Type*} [Fintype A] (v : A → E) (M : Matrix A B Fq) (b : B) :
    actMatrix v M b = ∑ a : A, M a b • v a :=
  rfl

/-- The full output vector `y = x F ∈ E^t` produced by input tuple `x = (x₁, …, xₙ) ∈ E^s`. -/
@[expose] def fullChannelOutput (x : ∀ i : Fin L.n, Fin (L.s i) → E) :
    (Σ j : Fin L.n, Fin (L.t j)) → E :=
  actMatrix (L.joinInput x) L.F

theorem fullChannelOutput_def (x : ∀ i : Fin L.n, Fin (L.s i) → E) :
    L.fullChannelOutput x = actMatrix (L.joinInput x) L.F :=
  rfl

/-- The output vector `y_i = π_i(x F) ∈ E^{t_i}` received by terminal `T_i`. -/
@[expose] def channelOutput (x : ∀ i : Fin L.n, Fin (L.s i) → E) (i : Fin L.n) :
    Fin (L.t i) → E :=
  L.proj i (L.fullChannelOutput x)

theorem channelOutput_def (x : ∀ i : Fin L.n, Fin (L.s i) → E) (i : Fin L.n) :
    L.channelOutput x i = L.proj i (L.fullChannelOutput x) :=
  rfl

end ModuleAction

end LMUC

end Papers.arxiv_2309_04431
