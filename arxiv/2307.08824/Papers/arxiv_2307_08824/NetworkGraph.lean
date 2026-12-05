module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naivedya Amarnani, Amaury De Burgos, Wayne
   Broughton, "Packing and Covering Triangles in Bilaterally-Complete Tripartite Graphs",
   arXiv:2307.08824, https://arxiv.org/abs/2307.08824, DOI:
   https://doi.org/10.1007/s00373-024-02845-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08824.BilaterallyComplete
public import Papers.arxiv_2307_08824.ClassicalTheorems

/-!
# Auxiliary Network Graph and Separator–Transversal Correspondence

This module formalizes the auxiliary directed network graph $H(G)$ and the separator–transversal
correspondences from Sections `\label{NWG}` and `\label{MTMPE}` of Naivedya Amarnani,
Amaury De Burgos, and Wayne Broughton, *"Packing and Covering Triangles in Bilaterally-Complete
Tripartite Graphs"* (`arXiv:2307.08824`), anchored to `main.tex`:

1. **Network vertices and digraph $H(G)$** (`TripartiteNetworkVertex`, `networkGraph`): source $s$,
   sink $t$, $|A|$ copies $B_a$ of $B$, middle vertices $V_{BC}$ indexed by $E_{BC}$, and $|A|$
   copies $C_a$ of $C$, with directed arcs $s \to B_a$, $b^{(a)} \to e$ when $b \in e$,
   $e \to c^{(a')}$ when $c \in e$, and $C_a \to t$.
2. **Canonical $s$–$t$ paths** (`canonicalNetworkPath`, `networkWalk_spec`): every directed walk
   from `source` to `sink` in $H(G)$ is a 4-arc path `[source, left a₁ b, mid e, right a₂ c,
   sink]` with $b, c \in e$ (and $e = s(b, c)$ when $B$ and $C$ are disjoint), together with
   computable layer extractors `networkPathLeft`, `networkPathMid`, and `networkPathRight`.
3. **Separator–transversal correspondences** (`networkSeparatorOfUniform`,
   `exists_networkSeparator_of_isUniformTriangleTransversal`,
   `exists_isTriangleTransversal_of_networkSeparator`,
   `min_networkSeparator_eq_minTriangleTransversal`): every uniform triangle transversal yields an
   `(s, t)`-vertex separator of the same size, every `(s, t)`-vertex separator yields a triangle
   transversal of the same size, and the minimum `(s, t)`-separator size of $H(G)$ equals
   $\tau_\triangle(G)$ when $G$ is apex-bilaterally-complete tripartite.
4. **Non-vacuity witness** on `bilateralFinFour`: an explicit canonical `source`–`sink` path, an
   `(s, t)`-vertex separator of size `1`, and `min_networkSeparator = 1 = τ_△`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2307_08824`:

- `TripartiteNetworkVertex`, `tripartiteNetworkVertexEquiv`,
  `instFintypeTripartiteNetworkVertex`, `card_tripartiteNetworkVertex`
- `networkGraph`, `networkGraph_def`, `networkGraph_adj`,
  `instDecidableRelNetworkGraphAdj`, `networkGraph_source_ne_sink`,
  `not_networkGraph_adj_source_sink`, and layer/endpoint adjacency lemmas
- `canonicalNetworkPath`, `canonicalNetworkPath_def`, `vertices_canonicalNetworkPath`,
  `isPath_canonicalNetworkPath`, `networkWalk_spec`, `networkWalk_spec_of_disjoint`,
  `networkPathEndpoints`, `networkPathLeft`, `networkPathMid`, `networkPathRight`
- `networkSeparatorOfUniform`, `card_networkSeparatorOfUniform`,
  `isVertexSeparator_networkSeparatorOfUniform`,
  `exists_networkSeparator_of_isUniformTriangleTransversal`,
  `exists_isTriangleTransversal_of_networkSeparator`,
  `isLeast_networkSeparator_minTriangleTransversal`,
  `min_networkSeparator_eq_minTriangleTransversal`
- Witnesses on `bilateralFinFour`: `bilateralFinFourNetworkPath`,
  `isPath_bilateralFinFourNetworkPath`, `bilateralFinFourNetworkSeparator`,
  `isVertexSeparator_bilateralFinFourNetworkSeparator`, `card_bilateralFinFourNetworkSeparator`,
  `not_isVertexSeparator_bilateralFinFour_empty`, `min_networkSeparator_bilateralFinFour_eq_one`

## Source correspondence

Anchored to `main.tex`:

- `\label{NWG}` (Network Graph $H(G)$): `TripartiteNetworkVertex`, `networkGraph`,
  `canonicalNetworkPath`, `networkWalk_spec`.
- `\label{MTMPE}` (Separator–Transversal Correspondences): `networkSeparatorOfUniform`,
  `exists_networkSeparator_of_isUniformTriangleTransversal`,
  `exists_isTriangleTransversal_of_networkSeparator`,
  `isLeast_networkSeparator_minTriangleTransversal`,
  `min_networkSeparator_eq_minTriangleTransversal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08824

open Finset SimpleGraph
open scoped Papers.arxiv_2307_08824

/-! ### Part 1: Vertices and Digraph $H(G)$ -/

section NetworkVertices

/-- Vertex type of the auxiliary directed network graph $H(G)$ built from vertex parts `A`, `B`,
`C` and cross-edge set `EBC`. -/
inductive TripartiteNetworkVertex {V : Type*} (A B C : Finset V) (EBC : Finset (Sym2 V))
  /-- Source vertex `s`. -/
  | source
  /-- Sink vertex `t`. -/
  | sink
  /-- Copy of `b ∈ B` indexed by `a ∈ A`. -/
  | left (a : A) (b : B)
  /-- Middle vertex representing an edge `e ∈ EBC`. -/
  | mid (e : EBC)
  /-- Copy of `c ∈ C` indexed by `a ∈ A`. -/
  | right (a : A) (c : C)
  deriving DecidableEq

/-- Explicit equivalence between `TripartiteNetworkVertex A B C EBC` and
`Unit ⊕ Unit ⊕ (A × B) ⊕ EBC ⊕ (A × C)`. -/
def tripartiteNetworkVertexEquiv {V : Type*} (A B C : Finset V) (EBC : Finset (Sym2 V)) :
    TripartiteNetworkVertex A B C EBC ≃ Unit ⊕ Unit ⊕ (↥A × ↥B) ⊕ ↥EBC ⊕ (↥A × ↥C) where
  toFun
    | .source => Sum.inl ()
    | .sink => Sum.inr (Sum.inl ())
    | .left a b => Sum.inr (Sum.inr (Sum.inl (a, b)))
    | .mid e => Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))
    | .right a c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, c))))
  invFun
    | Sum.inl _ => .source
    | Sum.inr (Sum.inl _) => .sink
    | Sum.inr (Sum.inr (Sum.inl p)) => .left p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => .mid e
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => .right p.1 p.2
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with u | u | p | e | p
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- Definitional expansion of `tripartiteNetworkVertexEquiv`. -/
lemma tripartiteNetworkVertexEquiv_def {V : Type*} (A B C : Finset V) (EBC : Finset (Sym2 V))
    (v : TripartiteNetworkVertex A B C EBC) :
    tripartiteNetworkVertexEquiv A B C EBC v = match v with
      | .source => Sum.inl ()
      | .sink => Sum.inr (Sum.inl ())
      | .left a b => Sum.inr (Sum.inr (Sum.inl (a, b)))
      | .mid e => Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))
      | .right a c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, c)))) := by
  cases v <;> rfl

/-- Evaluation of `tripartiteNetworkVertexEquiv` at `.source`. -/
@[simp, grind =]
theorem tripartiteNetworkVertexEquiv_source {V : Type*} (A B C : Finset V)
    (EBC : Finset (Sym2 V)) :
    tripartiteNetworkVertexEquiv A B C EBC .source = Sum.inl () :=
  rfl

/-- Evaluation of `tripartiteNetworkVertexEquiv` at `.sink`. -/
@[simp, grind =]
theorem tripartiteNetworkVertexEquiv_sink {V : Type*} (A B C : Finset V)
    (EBC : Finset (Sym2 V)) :
    tripartiteNetworkVertexEquiv A B C EBC .sink = Sum.inr (Sum.inl ()) :=
  rfl

/-- Evaluation of `tripartiteNetworkVertexEquiv` at `.left a b`. -/
@[simp, grind =]
theorem tripartiteNetworkVertexEquiv_left {V : Type*} (A B C : Finset V)
    (EBC : Finset (Sym2 V)) (a : A) (b : B) :
    tripartiteNetworkVertexEquiv A B C EBC (.left a b) = Sum.inr (Sum.inr (Sum.inl (a, b))) :=
  rfl

/-- Evaluation of `tripartiteNetworkVertexEquiv` at `.mid e`. -/
@[simp, grind =]
theorem tripartiteNetworkVertexEquiv_mid {V : Type*} (A B C : Finset V)
    (EBC : Finset (Sym2 V)) (e : EBC) :
    tripartiteNetworkVertexEquiv A B C EBC (.mid e) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) :=
  rfl

/-- Evaluation of `tripartiteNetworkVertexEquiv` at `.right a c`. -/
@[simp, grind =]
theorem tripartiteNetworkVertexEquiv_right {V : Type*} (A B C : Finset V)
    (EBC : Finset (Sym2 V)) (a : A) (c : C) :
    tripartiteNetworkVertexEquiv A B C EBC (.right a c) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, c)))) :=
  rfl

/-- Computable `Fintype` instance on `TripartiteNetworkVertex`. -/
instance instFintypeTripartiteNetworkVertex {V : Type*} (A B C : Finset V)
    (EBC : Finset (Sym2 V)) :
    Fintype (TripartiteNetworkVertex A B C EBC) :=
  Fintype.ofEquiv _ (tripartiteNetworkVertexEquiv A B C EBC).symm

/-- Exact vertex count of `TripartiteNetworkVertex A B C EBC`:
`2 + #A * #B + #EBC + #A * #C`. -/
theorem card_tripartiteNetworkVertex {V : Type*} (A B C : Finset V) (EBC : Finset (Sym2 V)) :
    Fintype.card (TripartiteNetworkVertex A B C EBC) = 2 + #A * #B + #EBC + #A * #C := by
  rw [Fintype.card_congr (tripartiteNetworkVertexEquiv A B C EBC)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_coe]
  omega

end NetworkVertices

section NetworkDigraph

/-- The auxiliary directed network graph $H(G)$ attached to `(G, A, B, C)`: arcs run
`source → left a b`, `left a b → mid e` when `(b : V) ∈ (e : Sym2 V)`, `mid e → right a c` when
`(c : V) ∈ (e : Sym2 V)`, and `right a c → sink`. -/
def networkGraph {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] :
    Digraph (TripartiteNetworkVertex A B C (crossEdges G B C)) where
  Adj u v := match u, v with
    | .source, .left _ _ => True
    | .left _ b, .mid e => (b : V) ∈ (e : Sym2 V)
    | .mid e, .right _ c => (c : V) ∈ (e : Sym2 V)
    | .right _ _, .sink => True
    | _, _ => False

/-- Definitional expansion of `networkGraph`. -/
lemma networkGraph_def {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] :
    networkGraph G A B C = ⟨fun u v ↦ match u, v with
      | .source, .left _ _ => True
      | .left _ b, .mid e => (b : V) ∈ (e : Sym2 V)
      | .mid e, .right _ c => (c : V) ∈ (e : Sym2 V)
      | .right _ _, .sink => True
      | _, _ => False⟩ :=
  rfl

/-- Logical characterization of adjacency in `networkGraph`. -/
theorem networkGraph_adj {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (u v : TripartiteNetworkVertex A B C (crossEdges G B C)) :
    (networkGraph G A B C).Adj u v ↔
      (u = .source ∧ ∃ a b, v = .left a b) ∨
      (∃ a b e, u = .left a b ∧ v = .mid e ∧ (b : V) ∈ (e : Sym2 V)) ∨
      (∃ e a c, u = .mid e ∧ v = .right a c ∧ (c : V) ∈ (e : Sym2 V)) ∨
      ((∃ a c, u = .right a c) ∧ v = .sink) := by
  cases u <;> cases v <;> simp [networkGraph_def]

/-- Computable `DecidableRel` instance for adjacency in `networkGraph`. -/
scoped instance instDecidableRelNetworkGraphAdj {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (networkGraph G A B C).Adj
  | .source, .left _ _ => isTrue trivial
  | .left _ b, .mid e => inferInstanceAs (Decidable ((b : V) ∈ (e : Sym2 V)))
  | .mid e, .right _ c => inferInstanceAs (Decidable ((c : V) ∈ (e : Sym2 V)))
  | .right _ _, .sink => isTrue trivial
  | .source, .source | .source, .mid _ | .source, .right _ _ | .source, .sink => isFalse id
  | .sink, _ => isFalse id
  | .left _ _, .source | .left _ _, .sink | .left _ _, .left _ _ | .left _ _, .right _ _ =>
    isFalse id
  | .mid _, .source | .mid _, .sink | .mid _, .left _ _ | .mid _, .mid _ => isFalse id
  | .right _ _, .source | .right _ _, .left _ _ | .right _ _, .mid _ | .right _ _, .right _ _ =>
    isFalse id

/-- The source and sink vertices of `TripartiteNetworkVertex` are distinct. -/
theorem networkGraph_source_ne_sink {V : Type*} {A B C : Finset V} {EBC : Finset (Sym2 V)} :
    (TripartiteNetworkVertex.source : TripartiteNetworkVertex A B C EBC) ≠ .sink := by
  intro h
  cases h

/-- There is no direct arc from `source` to `sink` in `networkGraph`. -/
@[simp]
theorem not_networkGraph_adj_source_sink {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] :
    ¬ (networkGraph G A B C).Adj .source .sink := by
  rw [networkGraph_adj]
  simp

/-- Adjacency characterization from `source` to `left a b`. -/
@[simp]
theorem networkGraph_adj_source_left {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] (a : A) (b : B) :
    (networkGraph G A B C).Adj .source (.left a b) := by
  rw [networkGraph_adj]
  exact Or.inl ⟨rfl, a, b, rfl⟩

/-- Adjacency characterization from `left a b` to `mid e`. -/
@[simp]
theorem networkGraph_adj_left_mid {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] (a : A) (b : B) (e : crossEdges G B C) :
    (networkGraph G A B C).Adj (.left a b) (.mid e) ↔ (b : V) ∈ (e : Sym2 V) := by
  rw [networkGraph_adj]
  simp

/-- Adjacency characterization from `mid e` to `right a c`. -/
@[simp]
theorem networkGraph_adj_mid_right {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] (e : crossEdges G B C) (a : A) (c : C) :
    (networkGraph G A B C).Adj (.mid e) (.right a c) ↔ (c : V) ∈ (e : Sym2 V) := by
  rw [networkGraph_adj]
  simp

/-- Adjacency characterization from `right a c` to `sink`. -/
@[simp]
theorem networkGraph_adj_right_sink {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] (a : A) (c : C) :
    (networkGraph G A B C).Adj (.right a c) .sink := by
  rw [networkGraph_adj]
  exact Or.inr (Or.inr (Or.inr ⟨⟨a, c, rfl⟩, rfl⟩))

/-- No arc leaves `sink` in `networkGraph`. -/
@[simp]
theorem not_networkGraph_adj_sink {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (v : TripartiteNetworkVertex A B C (crossEdges G B C)) :
    ¬ (networkGraph G A B C).Adj .sink v := by
  rw [networkGraph_adj]
  simp

/-- No arc enters `source` in `networkGraph`. -/
@[simp]
theorem not_networkGraph_adj_to_source {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (u : TripartiteNetworkVertex A B C (crossEdges G B C)) :
    ¬ (networkGraph G A B C).Adj u .source := by
  rw [networkGraph_adj]
  simp

/-- Inversion for an arc entering `sink` in `networkGraph`. -/
theorem networkGraph_adj_to_sink_iff {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (u : TripartiteNetworkVertex A B C (crossEdges G B C)) :
    (networkGraph G A B C).Adj u .sink ↔ ∃ a c, u = .right a c := by
  rw [networkGraph_adj]
  simp

/-- Inversion for an arc entering `right a c` in `networkGraph`. -/
theorem networkGraph_adj_to_right_iff {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (u : TripartiteNetworkVertex A B C (crossEdges G B C)) (a : A) (c : C) :
    (networkGraph G A B C).Adj u (.right a c) ↔ ∃ e, u = .mid e ∧ (c : V) ∈ (e : Sym2 V) := by
  rw [networkGraph_adj]
  simp

/-- Inversion for an arc entering `mid e` in `networkGraph`. -/
theorem networkGraph_adj_to_mid_iff {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (u : TripartiteNetworkVertex A B C (crossEdges G B C)) (e : crossEdges G B C) :
    (networkGraph G A B C).Adj u (.mid e) ↔ ∃ a b, u = .left a b ∧ (b : V) ∈ (e : Sym2 V) := by
  rw [networkGraph_adj]
  simp

/-- Inversion for an arc entering `left a b` in `networkGraph`. -/
theorem networkGraph_adj_to_left_iff {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (u : TripartiteNetworkVertex A B C (crossEdges G B C)) (a : A) (b : B) :
    (networkGraph G A B C).Adj u (.left a b) ↔ u = .source := by
  rw [networkGraph_adj]
  simp

/-- Inversion for an arc leaving `source` in `networkGraph`. -/
theorem networkGraph_adj_from_source_iff {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (v : TripartiteNetworkVertex A B C (crossEdges G B C)) :
    (networkGraph G A B C).Adj .source v ↔ ∃ a b, v = .left a b := by
  rw [networkGraph_adj]
  simp

/-- Inversion for an arc leaving `left a b` in `networkGraph`. -/
theorem networkGraph_adj_from_left_iff {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] (a : A) (b : B)
    (v : TripartiteNetworkVertex A B C (crossEdges G B C)) :
    (networkGraph G A B C).Adj (.left a b) v ↔ ∃ e, v = .mid e ∧ (b : V) ∈ (e : Sym2 V) := by
  rw [networkGraph_adj]
  simp

/-- Inversion for an arc leaving `mid e` in `networkGraph`. -/
theorem networkGraph_adj_from_mid_iff {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] (e : crossEdges G B C)
    (v : TripartiteNetworkVertex A B C (crossEdges G B C)) :
    (networkGraph G A B C).Adj (.mid e) v ↔ ∃ a c, v = .right a c ∧ (c : V) ∈ (e : Sym2 V) := by
  rw [networkGraph_adj]
  simp

/-- Inversion for an arc leaving `right a c` in `networkGraph`. -/
theorem networkGraph_adj_from_right_iff {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] (a : A) (c : C)
    (v : TripartiteNetworkVertex A B C (crossEdges G B C)) :
    (networkGraph G A B C).Adj (.right a c) v ↔ v = .sink := by
  rw [networkGraph_adj]
  simp

end NetworkDigraph

/-! ### Part 2: Canonical `source → sink` Paths and Layer Extractors -/

section CanonicalPaths

private lemma sym2_eq_mk_of_mem_of_ne {V : Type*} {x y : V} {e : Sym2 V}
    (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) : e = s(x, y) := by
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

/-- Canonical 4-arc directed `source → sink` path in `networkGraph` visiting
`left a₁ b`, `mid e`, and `right a₂ c`. -/
def canonicalNetworkPath {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (a₁ a₂ : A) (b : B) (c : C) (e : crossEdges G B C)
    (hb : (b : V) ∈ (e : Sym2 V)) (hc : (c : V) ∈ (e : Sym2 V)) :
    TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink :=
  ((((TauCeti.ArrowWalk.nil _).cons ⟨networkGraph_adj_source_left G A B C a₁ b⟩).cons
    ⟨(networkGraph_adj_left_mid G A B C a₁ b e).mpr hb⟩).cons
    ⟨(networkGraph_adj_mid_right G A B C e a₂ c).mpr hc⟩).cons
    ⟨networkGraph_adj_right_sink G A B C a₂ c⟩

/-- Definitional expansion of `canonicalNetworkPath`. -/
lemma canonicalNetworkPath_def {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (a₁ a₂ : A) (b : B) (c : C) (e : crossEdges G B C)
    (hb : (b : V) ∈ (e : Sym2 V)) (hc : (c : V) ∈ (e : Sym2 V)) :
    canonicalNetworkPath G A B C a₁ a₂ b c e hb hc =
      ((((TauCeti.ArrowWalk.nil _).cons ⟨networkGraph_adj_source_left G A B C a₁ b⟩).cons
        ⟨(networkGraph_adj_left_mid G A B C a₁ b e).mpr hb⟩).cons
        ⟨(networkGraph_adj_mid_right G A B C e a₂ c).mpr hc⟩).cons
        ⟨networkGraph_adj_right_sink G A B C a₂ c⟩ :=
  rfl

/-- The vertex list of `canonicalNetworkPath` is
`[.source, .left a₁ b, .mid e, .right a₂ c, .sink]`. -/
@[simp, grind =]
theorem vertices_canonicalNetworkPath {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (a₁ a₂ : A) (b : B) (c : C) (e : crossEdges G B C)
    (hb : (b : V) ∈ (e : Sym2 V)) (hc : (c : V) ∈ (e : Sym2 V)) :
    (canonicalNetworkPath G A B C a₁ a₂ b c e hb hc).vertices =
      [.source, .left a₁ b, .mid e, .right a₂ c, .sink] := by
  simp only [canonicalNetworkPath_def, TauCeti.ArrowWalk.vertices_cons,
    TauCeti.ArrowWalk.vertices_nil, List.concat_eq_append, List.cons_append, List.nil_append]

/-- Every `canonicalNetworkPath` is a simple directed path. -/
@[simp]
theorem isPath_canonicalNetworkPath {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (a₁ a₂ : A) (b : B) (c : C) (e : crossEdges G B C)
    (hb : (b : V) ∈ (e : Sym2 V)) (hc : (c : V) ∈ (e : Sym2 V)) :
    (canonicalNetworkPath G A B C a₁ a₂ b c e hb hc).IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, vertices_canonicalNetworkPath]
  simp

/-- Structural specification of every directed walk from `source` to `sink` in `networkGraph`: its
vertex sequence is `[.source, .left a₁ b, .mid e, .right a₂ c, .sink]` with
`(b : V) ∈ (e : Sym2 V)` and `(c : V) ∈ (e : Sym2 V)`. -/
theorem networkWalk_spec {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    ∃ (a₁ : A) (b : B) (e : crossEdges G B C) (a₂ : A) (c : C),
      (b : V) ∈ (e : Sym2 V) ∧ (c : V) ∈ (e : Sym2 V) ∧
      p.vertices = [.source, .left a₁ b, .mid e, .right a₂ c, .sink] := by
  cases p with
  | @cons u₄ _ p₄ e₄ =>
    obtain ⟨a₂, c, rfl⟩ := (networkGraph_adj_to_sink_iff G A B C u₄).mp e₄.down
    cases p₄ with
    | @cons u₃ _ p₃ e₃ =>
      obtain ⟨e, rfl, hc⟩ := (networkGraph_adj_to_right_iff G A B C u₃ a₂ c).mp e₃.down
      cases p₃ with
      | @cons u₂ _ p₂ e₂ =>
        obtain ⟨a₁, b, rfl, hb⟩ := (networkGraph_adj_to_mid_iff G A B C u₂ e).mp e₂.down
        cases p₂ with
        | @cons u₁ _ p₁ e₁ =>
          obtain rfl := (networkGraph_adj_to_left_iff G A B C u₁ a₁ b).mp e₁.down
          cases p₁ with
          | nil =>
            refine ⟨a₁, b, e, a₂, c, hb, hc, ?_⟩
            simp only [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
              List.concat_eq_append, List.cons_append, List.nil_append]
          | @cons u₀ _ p₀ e₀ =>
            exact False.elim (not_networkGraph_adj_to_source G A B C u₀ e₀.down)

/-- When `B` and `C` are disjoint, any directed `source → sink` walk in `networkGraph` has middle
edge `s((b : V), (c : V))`. -/
theorem networkWalk_spec_of_disjoint {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj] (hBC : Disjoint B C)
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    ∃ (a₁ : A) (b : B) (e : crossEdges G B C) (a₂ : A) (c : C),
      (b : V) ∈ (e : Sym2 V) ∧ (c : V) ∈ (e : Sym2 V) ∧ (e : Sym2 V) = s((b : V), (c : V)) ∧
      p.vertices = [.source, .left a₁ b, .mid e, .right a₂ c, .sink] := by
  obtain ⟨a₁, b, e, a₂, c, hb, hc, hp⟩ := networkWalk_spec p
  have hne : (b : V) ≠ (c : V) := fun hbc ↦ Finset.disjoint_left.mp hBC b.2 (hbc ▸ c.2)
  exact ⟨a₁, b, e, a₂, c, hb, hc, sym2_eq_mk_of_mem_of_ne hne hb hc, hp⟩

/-- Computably extract `((a₁, b), e, (a₂, c))` from any `source → sink` walk in
`networkGraph`. -/
def networkPathEndpoints {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    (A × B) × crossEdges G B C × (A × C) :=
  match p with
  | .cons (t := u₄) p₄ e₄ =>
    match u₄, p₄, e₄ with
    | .right a₂ c, p₄, _ =>
      match p₄ with
      | .cons (t := u₃) p₃ e₃ =>
        match u₃, p₃, e₃ with
        | .mid e, p₃, _ =>
          match p₃ with
          | .cons (t := u₂) _ e₂ =>
            match u₂, e₂ with
            | .left a₁ b, _ => ((a₁, b), e, (a₂, c))
            | .source, e₂ => False.elim (by
                have h := e₂.down
                rw [networkGraph_adj] at h
                simp at h)
            | .sink, e₂ => False.elim (not_networkGraph_adj_sink G A B C (.mid e) e₂.down)
            | .mid _, e₂ => False.elim (by
                have h := e₂.down
                rw [networkGraph_adj] at h
                simp at h)
            | .right _ _, e₂ => False.elim (by
                have h := e₂.down
                rw [networkGraph_adj] at h
                simp at h)
        | .source, _, e₃ => False.elim (by
            have h := e₃.down
            rw [networkGraph_adj] at h
            simp at h)
        | .sink, _, e₃ => False.elim (not_networkGraph_adj_sink G A B C (.right a₂ c) e₃.down)
        | .left _ _, _, e₃ => False.elim (by
            have h := e₃.down
            rw [networkGraph_adj] at h
            simp at h)
        | .right _ _, _, e₃ => False.elim (by
            have h := e₃.down
            rw [networkGraph_adj] at h
            simp at h)
    | .source, _, e₄ => False.elim (not_networkGraph_adj_source_sink G A B C e₄.down)
    | .sink, _, e₄ => False.elim (not_networkGraph_adj_sink G A B C .sink e₄.down)
    | .left _ _, _, e₄ => False.elim (by
        have h := e₄.down
        rw [networkGraph_adj] at h
        simp at h)
    | .mid _, _, e₄ => False.elim (by
        have h := e₄.down
        rw [networkGraph_adj] at h
        simp at h)

/-- Extract the `(a₁, b) : A × B` pair at the `left` layer of a `source → sink` walk in
`networkGraph`. -/
def networkPathLeft {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) : A × B :=
  (networkPathEndpoints p).1

/-- Definitional expansion of `networkPathLeft`. -/
lemma networkPathLeft_def {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    networkPathLeft p = (networkPathEndpoints p).1 :=
  rfl

/-- Extract the middle edge `e : crossEdges G B C` of a `source → sink` walk in
`networkGraph`. -/
def networkPathMid {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) : crossEdges G B C :=
  (networkPathEndpoints p).2.1

/-- Definitional expansion of `networkPathMid`. -/
lemma networkPathMid_def {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    networkPathMid p = (networkPathEndpoints p).2.1 :=
  rfl

/-- Extract the `(a₂, c) : A × C` pair at the `right` layer of a `source → sink` walk in
`networkGraph`. -/
def networkPathRight {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) : A × C :=
  (networkPathEndpoints p).2.2

/-- Definitional expansion of `networkPathRight`. -/
lemma networkPathRight_def {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    networkPathRight p = (networkPathEndpoints p).2.2 :=
  rfl

/-- Evaluation of `networkPathEndpoints` on `canonicalNetworkPath`. -/
@[simp, grind =]
theorem networkPathEndpoints_canonicalNetworkPath {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (a₁ a₂ : A) (b : B) (c : C) (e : crossEdges G B C)
    (hb : (b : V) ∈ (e : Sym2 V)) (hc : (c : V) ∈ (e : Sym2 V)) :
    networkPathEndpoints (canonicalNetworkPath G A B C a₁ a₂ b c e hb hc) =
      ((a₁, b), e, (a₂, c)) :=
  rfl

/-- Evaluation of `networkPathLeft` on `canonicalNetworkPath`. -/
@[simp, grind =]
theorem networkPathLeft_canonicalNetworkPath {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (a₁ a₂ : A) (b : B) (c : C) (e : crossEdges G B C)
    (hb : (b : V) ∈ (e : Sym2 V)) (hc : (c : V) ∈ (e : Sym2 V)) :
    networkPathLeft (canonicalNetworkPath G A B C a₁ a₂ b c e hb hc) = (a₁, b) :=
  rfl

/-- Evaluation of `networkPathMid` on `canonicalNetworkPath`. -/
@[simp, grind =]
theorem networkPathMid_canonicalNetworkPath {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (a₁ a₂ : A) (b : B) (c : C) (e : crossEdges G B C)
    (hb : (b : V) ∈ (e : Sym2 V)) (hc : (c : V) ∈ (e : Sym2 V)) :
    networkPathMid (canonicalNetworkPath G A B C a₁ a₂ b c e hb hc) = e :=
  rfl

/-- Evaluation of `networkPathRight` on `canonicalNetworkPath`. -/
@[simp, grind =]
theorem networkPathRight_canonicalNetworkPath {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj]
    (a₁ a₂ : A) (b : B) (c : C) (e : crossEdges G B C)
    (hb : (b : V) ∈ (e : Sym2 V)) (hc : (c : V) ∈ (e : Sym2 V)) :
    networkPathRight (canonicalNetworkPath G A B C a₁ a₂ b c e hb hc) = (a₂, c) :=
  rfl

private lemma exists_eq_canonicalNetworkPath {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    ∃ (a₁ : A) (b : B) (e : crossEdges G B C) (a₂ : A) (c : C)
      (hb : (b : V) ∈ (e : Sym2 V)) (hc : (c : V) ∈ (e : Sym2 V)),
      p = canonicalNetworkPath G A B C a₁ a₂ b c e hb hc := by
  obtain ⟨a₁, b, e, a₂, c, hb, hc, hp⟩ := networkWalk_spec p
  refine ⟨a₁, b, e, a₂, c, hb, hc, TauCeti.ArrowWalk.vertices_injective ?_⟩
  rw [hp, vertices_canonicalNetworkPath]

/-- Explicit vertex list of any `source → sink` walk in terms of `networkPathLeft`,
`networkPathMid`, and `networkPathRight`. -/
theorem vertices_eq_networkPath {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    p.vertices =
      [.source, .left (networkPathLeft p).1 (networkPathLeft p).2,
        .mid (networkPathMid p),
        .right (networkPathRight p).1 (networkPathRight p).2, .sink] := by
  obtain ⟨a₁, b, e, a₂, c, hb, hc, rfl⟩ := exists_eq_canonicalNetworkPath p
  simp

/-- Every `source → sink` walk in `networkGraph` visits its `left` vertex. -/
theorem left_mem_vertices_networkPath {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    TripartiteNetworkVertex.left (networkPathLeft p).1 (networkPathLeft p).2 ∈ p.vertices := by
  rw [vertices_eq_networkPath p]
  simp

/-- Every `source → sink` walk in `networkGraph` visits its `mid` vertex. -/
theorem mid_mem_vertices_networkPath {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    TripartiteNetworkVertex.mid (networkPathMid p) ∈ p.vertices := by
  rw [vertices_eq_networkPath p]
  simp

/-- Every `source → sink` walk in `networkGraph` visits its `right` vertex. -/
theorem right_mem_vertices_networkPath {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    TripartiteNetworkVertex.right (networkPathRight p).1 (networkPathRight p).2 ∈ p.vertices := by
  rw [vertices_eq_networkPath p]
  simp

/-- For any `source → sink` walk, the `B`-endpoint extracted by `networkPathLeft` belongs to
the middle edge `networkPathMid`. -/
theorem networkPathLeft_mem_mid {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    ((networkPathLeft p).2 : V) ∈ (networkPathMid p : Sym2 V) := by
  obtain ⟨a₁, b, e, a₂, c, hb, hc, rfl⟩ := exists_eq_canonicalNetworkPath p
  exact hb

/-- For any `source → sink` walk, the `C`-endpoint extracted by `networkPathRight` belongs to
the middle edge `networkPathMid`. -/
theorem networkPathRight_mem_mid {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    ((networkPathRight p).2 : V) ∈ (networkPathMid p : Sym2 V) := by
  obtain ⟨a₁, b, e, a₂, c, hb, hc, rfl⟩ := exists_eq_canonicalNetworkPath p
  exact hc

/-- When `B` and `C` are disjoint, the middle edge of any `source → sink` walk equals
`s(((networkPathLeft p).2 : V), ((networkPathRight p).2 : V))`. -/
theorem networkPathMid_eq_sym2_of_disjoint {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj] (hBC : Disjoint B C)
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    (networkPathMid p : Sym2 V) =
      s(((networkPathLeft p).2 : V), ((networkPathRight p).2 : V)) := by
  have hne : ((networkPathLeft p).2 : V) ≠ ((networkPathRight p).2 : V) :=
    fun hbc ↦ Finset.disjoint_left.mp hBC (networkPathLeft p).2.2 (hbc ▸ (networkPathRight p).2.2)
  exact sym2_eq_mk_of_mem_of_ne hne (networkPathLeft_mem_mid p) (networkPathRight_mem_mid p)

/-- Every `source → sink` walk in `networkGraph` equals its canonical path. -/
theorem eq_canonicalNetworkPath {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj]
    (p : TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    p = canonicalNetworkPath G A B C (networkPathLeft p).1 (networkPathRight p).1
      (networkPathLeft p).2 (networkPathRight p).2 (networkPathMid p)
      (networkPathLeft_mem_mid p) (networkPathRight_mem_mid p) := by
  apply TauCeti.ArrowWalk.vertices_injective
  rw [vertices_canonicalNetworkPath, vertices_eq_networkPath]

end CanonicalPaths

/-! ### Part 3: Separator ↔ Transversal Correspondences -/

section SeparatorTransversal

/-- The vertex set in `networkGraph` corresponding to a uniform pair `(E'BC, W)`
consisting of edges `E'BC ⊆ crossEdges G B C` and a vertex cover `W ⊆ B ∪ C`. -/
def networkSeparatorOfUniform {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] (E'BC : Finset (Sym2 V)) (W : Finset V) :
    Finset (TripartiteNetworkVertex A B C (crossEdges G B C)) :=
  ((Finset.univ : Finset (↥A × ↥B)).filter (fun p ↦ (p.2 : V) ∈ W)).image
      (fun p ↦ TripartiteNetworkVertex.left p.1 p.2) ∪
    (Finset.univ.filter (fun e : ↥(crossEdges G B C) ↦ (e : Sym2 V) ∈ E'BC)).image
      TripartiteNetworkVertex.mid ∪
    ((Finset.univ : Finset (↥A × ↥C)).filter (fun p ↦ (p.2 : V) ∈ W)).image
      (fun p ↦ TripartiteNetworkVertex.right p.1 p.2)

/-- Definitional expansion of `networkSeparatorOfUniform`. -/
lemma networkSeparatorOfUniform_def {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] (E'BC : Finset (Sym2 V)) (W : Finset V) :
    networkSeparatorOfUniform G A B C E'BC W =
      ((Finset.univ : Finset (↥A × ↥B)).filter (fun p ↦ (p.2 : V) ∈ W)).image
          (fun p ↦ TripartiteNetworkVertex.left p.1 p.2) ∪
        (Finset.univ.filter (fun e : ↥(crossEdges G B C) ↦ (e : Sym2 V) ∈ E'BC)).image
          TripartiteNetworkVertex.mid ∪
        ((Finset.univ : Finset (↥A × ↥C)).filter (fun p ↦ (p.2 : V) ∈ W)).image
          (fun p ↦ TripartiteNetworkVertex.right p.1 p.2) :=
  rfl

/-- `source` does not belong to `networkSeparatorOfUniform`. -/
@[simp]
theorem source_notMem_networkSeparatorOfUniform {V : Type*} (G : SimpleGraph V)
    (A B C : Finset V) [DecidableEq V] [DecidableRel G.Adj]
    (E'BC : Finset (Sym2 V)) (W : Finset V) :
    TripartiteNetworkVertex.source ∉ networkSeparatorOfUniform G A B C E'BC W := by
  simp [networkSeparatorOfUniform_def]

/-- `sink` does not belong to `networkSeparatorOfUniform`. -/
@[simp]
theorem sink_notMem_networkSeparatorOfUniform {V : Type*} (G : SimpleGraph V)
    (A B C : Finset V) [DecidableEq V] [DecidableRel G.Adj]
    (E'BC : Finset (Sym2 V)) (W : Finset V) :
    TripartiteNetworkVertex.sink ∉ networkSeparatorOfUniform G A B C E'BC W := by
  simp [networkSeparatorOfUniform_def]

/-- Membership of `left a b` in `networkSeparatorOfUniform`. -/
@[simp, grind =]
theorem left_mem_networkSeparatorOfUniform_iff {V : Type*} (G : SimpleGraph V)
    (A B C : Finset V) [DecidableEq V] [DecidableRel G.Adj]
    (E'BC : Finset (Sym2 V)) (W : Finset V) (a : A) (b : B) :
    TripartiteNetworkVertex.left a b ∈ networkSeparatorOfUniform G A B C E'BC W ↔
      (b : V) ∈ W := by
  simp [networkSeparatorOfUniform_def]

/-- Membership of `mid e` in `networkSeparatorOfUniform`. -/
@[simp, grind =]
theorem mid_mem_networkSeparatorOfUniform_iff {V : Type*} (G : SimpleGraph V)
    (A B C : Finset V) [DecidableEq V] [DecidableRel G.Adj]
    (E'BC : Finset (Sym2 V)) (W : Finset V) (e : crossEdges G B C) :
    TripartiteNetworkVertex.mid e ∈ networkSeparatorOfUniform G A B C E'BC W ↔
      (e : Sym2 V) ∈ E'BC := by
  simp [networkSeparatorOfUniform_def]

/-- Membership of `right a c` in `networkSeparatorOfUniform`. -/
@[simp, grind =]
theorem right_mem_networkSeparatorOfUniform_iff {V : Type*} (G : SimpleGraph V)
    (A B C : Finset V) [DecidableEq V] [DecidableRel G.Adj]
    (E'BC : Finset (Sym2 V)) (W : Finset V) (a : A) (c : C) :
    TripartiteNetworkVertex.right a c ∈ networkSeparatorOfUniform G A B C E'BC W ↔
      (c : V) ∈ W := by
  simp [networkSeparatorOfUniform_def]

/-- Whenever `B` and `C` are disjoint and `W` is a vertex cover of `bcResidualGraph G B C E'BC`,
`networkSeparatorOfUniform G A B C E'BC W` is a `(source, sink)`-vertex separator in
`networkGraph`. -/
theorem isVertexSeparator_networkSeparatorOfUniform {V : Type*} {G : SimpleGraph V}
    {A B C : Finset V} [DecidableEq V] [DecidableRel G.Adj] (hBC : Disjoint B C)
    {E'BC : Finset (Sym2 V)} {W : Finset V}
    (hVC : (bcResidualGraph G B C E'BC).IsVertexCover (W : Set V)) :
    IsVertexSeparator (networkGraph G A B C) .source .sink
      (networkSeparatorOfUniform G A B C E'BC W) := by
  rw [isVertexSeparator_iff_forall_walk]
  refine ⟨source_notMem_networkSeparatorOfUniform G A B C E'BC W,
    sink_notMem_networkSeparatorOfUniform G A B C E'BC W, fun p ↦ ?_⟩
  obtain ⟨a₁, b, e, a₂, c, _, _, he_eq, hp⟩ := networkWalk_spec_of_disjoint hBC p
  by_cases he_mem : (e : Sym2 V) ∈ E'BC
  · refine ⟨.mid e, ?_, (mid_mem_networkSeparatorOfUniform_iff G A B C E'BC W e).mpr he_mem⟩
    rw [hp]
    simp
  · have hadj : (bcResidualGraph G B C E'BC).Adj b c := by
      rw [bcResidualGraph_adj, ← he_eq]
      exact ⟨e.2, he_mem⟩
    rcases hVC hadj with hbW | hcW
    · refine ⟨.left a₁ b, ?_,
        (left_mem_networkSeparatorOfUniform_iff G A B C E'BC W a₁ b).mpr hbW⟩
      rw [hp]
      simp
    · refine ⟨.right a₂ c, ?_,
        (right_mem_networkSeparatorOfUniform_iff G A B C E'BC W a₂ c).mpr hcW⟩
      rw [hp]
      simp

/-- Cardinality of `networkSeparatorOfUniform G A B C E'BC W`: equals `#E'BC + #A * #W` when
`E'BC ⊆ crossEdges G B C`, `W ⊆ B ∪ C`, and `Disjoint B C`. -/
theorem card_networkSeparatorOfUniform {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj] (hBC : Disjoint B C) {E'BC : Finset (Sym2 V)}
    (hE'BC : E'BC ⊆ crossEdges G B C) {W : Finset V} (hW : W ⊆ B ∪ C) :
    #(networkSeparatorOfUniform G A B C E'BC W) = #E'BC + #A * #W := by
  let SL := ((Finset.univ : Finset (↥A × ↥B)).filter (fun p ↦ (p.2 : V) ∈ W)).image
    (fun p ↦ TripartiteNetworkVertex.left (C := C) (EBC := crossEdges G B C) p.1 p.2)
  let SM := (Finset.univ.filter (fun e : ↥(crossEdges G B C) ↦ (e : Sym2 V) ∈ E'BC)).image
    (TripartiteNetworkVertex.mid (A := A) (B := B) (C := C))
  let SR := ((Finset.univ : Finset (↥A × ↥C)).filter (fun p ↦ (p.2 : V) ∈ W)).image
    (fun p ↦ TripartiteNetworkVertex.right (B := B) (EBC := crossEdges G B C) p.1 p.2)
  have hdisjLM : Disjoint SL SM := by
    rw [Finset.disjoint_left]
    intro v hvL hvM
    cases v <;> simp [SL, SM] at hvL hvM
  have hdisjLRM : Disjoint (SL ∪ SM) SR := by
    rw [Finset.disjoint_left]
    intro v hvLR hvR
    cases v <;> simp [SL, SM, SR] at hvLR hvR
  have hcardS :
      #(networkSeparatorOfUniform G A B C E'BC W) = #SL + #SM + #SR := by
    rw [networkSeparatorOfUniform_def]
    change #(SL ∪ SM ∪ SR) = #SL + #SM + #SR
    rw [Finset.card_union_of_disjoint hdisjLRM, Finset.card_union_of_disjoint hdisjLM]
  have hinjL : Function.Injective
      (fun p : ↥A × ↥B ↦
        TripartiteNetworkVertex.left (C := C) (EBC := crossEdges G B C) p.1 p.2) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  have hinjM : Function.Injective
      (TripartiteNetworkVertex.mid (A := A) (B := B) (C := C) (EBC := crossEdges G B C)) :=
    fun _ _ h ↦ by cases h; rfl
  have hinjR : Function.Injective
      (fun p : ↥A × ↥C ↦
        TripartiteNetworkVertex.right (B := B) (EBC := crossEdges G B C) p.1 p.2) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  have hsubCard : ∀ S₀ : Finset V,
      #(Finset.univ.filter (fun x : ↥S₀ ↦ (x : V) ∈ W)) = #(S₀ ∩ W) := fun S₀ ↦ by
    refine Finset.card_bij (fun x _ ↦ (x : V)) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_inter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
    · intro _ _ _ _ heq
      exact Subtype.ext heq
    · intro v hv
      rw [Finset.mem_inter] at hv
      exact ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩
  have hcardL : #SL = #A * #(B ∩ W) := by
    have hprod :
        Finset.univ.filter (fun p : ↥A × ↥B ↦ (p.2 : V) ∈ W) =
          (Finset.univ : Finset ↥A) ×ˢ (Finset.univ.filter (fun b : ↥B ↦ (b : V) ∈ W)) := by
      ext ⟨a, b⟩
      simp
    rw [Finset.card_image_of_injective _ hinjL, hprod, Finset.card_product, Finset.card_univ,
      Fintype.card_coe, hsubCard B]
  have hcardR : #SR = #A * #(C ∩ W) := by
    have hprod :
        Finset.univ.filter (fun p : ↥A × ↥C ↦ (p.2 : V) ∈ W) =
          (Finset.univ : Finset ↥A) ×ˢ (Finset.univ.filter (fun c : ↥C ↦ (c : V) ∈ W)) := by
      ext ⟨a, c⟩
      simp
    rw [Finset.card_image_of_injective _ hinjR, hprod, Finset.card_product, Finset.card_univ,
      Fintype.card_coe, hsubCard C]
  have hcardM : #SM = #E'BC := by
    rw [Finset.card_image_of_injective _ hinjM]
    refine Finset.card_bij (fun e _ ↦ (e : Sym2 V)) ?_ ?_ ?_
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro _ _ _ _ heq
      exact Subtype.ext heq
    · intro e he
      exact ⟨⟨e, hE'BC he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hBCW : #(B ∩ W) + #(C ∩ W) = #W := by
    rw [← Finset.card_union_of_disjoint
        (hBC.mono Finset.inter_subset_left Finset.inter_subset_left),
      ← Finset.union_inter_distrib_right, Finset.inter_eq_right.mpr hW]
  rw [hcardS, hcardL, hcardM, hcardR, ← hBCW, Nat.mul_add]
  omega

/-- **Forward correspondence**: every uniform triangle transversal `E'` of an
apex-bilaterally-complete tripartite graph `G` yields a `(source, sink)`-vertex separator `V'` in
`networkGraph` of the same cardinality `#V' = #E'`. -/
theorem exists_networkSeparator_of_isUniformTriangleTransversal {V : Type*}
    {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {A B C : Finset V} (hApex : IsApexBilaterallyCompleteTripartite G A B C)
    {E' : Finset (Sym2 V)} (hU : IsUniformTriangleTransversal G A B C E') :
    ∃ V' : Finset (TripartiteNetworkVertex A B C (crossEdges G B C)),
      IsVertexSeparator (networkGraph G A B C) .source .sink V' ∧ #V' = #E' := by
  obtain ⟨E'BC, hE'BC, W, hW, hVC, _, hcard⟩ := hU.card_eq hApex
  have hBC : Disjoint B C := ((isTripartiteWith_iff G A B C).mp hApex.isTripartiteWith).2.2.1
  exact ⟨networkSeparatorOfUniform G A B C E'BC W,
    isVertexSeparator_networkSeparatorOfUniform hBC hVC,
    (card_networkSeparatorOfUniform hBC hE'BC hW).trans hcard.symm⟩

/-- **Converse correspondence**: every `(source, sink)`-vertex separator `V'` in `networkGraph` of
an apex-bilaterally-complete tripartite graph `G` yields a triangle transversal `E'` of `G` of
the same cardinality `#E' = #V'`. -/
theorem exists_isTriangleTransversal_of_networkSeparator {V : Type*}
    {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {A B C : Finset V} (hApex : IsApexBilaterallyCompleteTripartite G A B C)
    {V' : Finset (TripartiteNetworkVertex A B C (crossEdges G B C))}
    (hV' : IsVertexSeparator (networkGraph G A B C) .source .sink V') :
    ∃ E' : Finset (Sym2 V), G.IsTriangleTransversal E' ∧ #E' = #V' := by
  have hBC : Disjoint B C := ((isTripartiteWith_iff G A B C).mp hApex.isTripartiteWith).2.2.1
  let Vmid : Finset (crossEdges G B C) :=
    Finset.univ.filter (fun e ↦ TripartiteNetworkVertex.mid e ∈ V')
  let Vleft : Finset (↥A × ↥B) :=
    Finset.univ.filter (fun p ↦ TripartiteNetworkVertex.left p.1 p.2 ∈ V')
  let Vright : Finset (↥A × ↥C) :=
    Finset.univ.filter (fun p ↦ TripartiteNetworkVertex.right p.1 p.2 ∈ V')
  let E'BC : Finset (Sym2 V) := Vmid.image Subtype.val
  let WB : ↥A → Finset V := fun a ↦
    (Finset.univ.filter (fun b : ↥B ↦ TripartiteNetworkVertex.left a b ∈ V')).image Subtype.val
  let WC : ↥A → Finset V := fun a ↦
    (Finset.univ.filter (fun c : ↥C ↦ TripartiteNetworkVertex.right a c ∈ V')).image Subtype.val
  let W : V → Finset V := fun a ↦
    if ha : a ∈ A then WB ⟨a, ha⟩ ∪ WC ⟨a, ha⟩ else ∅
  have hE'BC : E'BC ⊆ crossEdges G B C := by
    intro e he
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    exact e'.2
  have hW_sub : ∀ a ∈ A, W a ⊆ B ∪ C := by
    intro a ha v hv
    simp only [W, ha, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, WB, WC] at hv
    rcases hv with ⟨b, _, rfl⟩ | ⟨c, _, rfl⟩
    · exact Finset.mem_union_left C b.2
    · exact Finset.mem_union_right B c.2
  have hW_vc : ∀ a ∈ A, (bcResidualGraph G B C E'BC).IsVertexCover (W a : Set V) := by
    intro a ha u v huv
    rw [bcResidualGraph_adj] at huv
    obtain ⟨hadj_bc, hnot_mem⟩ := huv
    have hmem_bc := (sym2_mem_crossEdges_iff.mp hadj_bc).2
    have hcase : ∀ (b c : V), b ∈ B → c ∈ C → s(b, c) ∈ crossEdges G B C →
        s(b, c) ∉ E'BC → b ∈ W a ∨ c ∈ W a := by
      intro b c hb hc hbc hnot
      let e : crossEdges G B C := ⟨s(b, c), hbc⟩
      let p := canonicalNetworkPath G A B C ⟨a, ha⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ e
        (Sym2.mem_mk_left b c) (Sym2.mem_mk_right b c)
      obtain ⟨x, hx, hxV'⟩ := (isVertexSeparator_iff_forall_walk.mp hV').2.2 p
      rw [vertices_canonicalNetworkPath] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hV'.notMem_left hxV')
      · refine Or.inl ?_
        simp only [W, ha, ↓reduceDIte, Finset.mem_union, WB]
        exact Or.inl (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hxV'⟩, rfl⟩)
      · exact False.elim (hnot (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hxV'⟩, rfl⟩))
      · refine Or.inr ?_
        simp only [W, ha, ↓reduceDIte, Finset.mem_union, WC]
        exact Or.inr (Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hxV'⟩, rfl⟩)
      · exact False.elim (hV'.notMem_right hxV')
    rcases hmem_bc with ⟨huB, hvC⟩ | ⟨huC, hvB⟩
    · exact hcase u v huB hvC hadj_bc hnot_mem
    · exact (hcase v u hvB huC (Sym2.eq_swap ▸ hadj_bc) (Sym2.eq_swap ▸ hnot_mem)).symm
  obtain ⟨hTr, hcardE'⟩ := hApex.isTriangleTransversal_of_bc_vertexCovers hE'BC
    (fun a ha ↦ ⟨hW_sub a ha, hW_vc a ha⟩)
  refine ⟨_, hTr, ?_⟩
  rw [hcardE']
  have hE'BC_card : #E'BC = #Vmid :=
    Finset.card_image_of_injective Vmid Subtype.val_injective
  have hW_card : ∀ a : ↥A, #(W a.1) =
      #(Finset.univ.filter (fun b : ↥B ↦ TripartiteNetworkVertex.left a b ∈ V')) +
      #(Finset.univ.filter (fun c : ↥C ↦ TripartiteNetworkVertex.right a c ∈ V')) := by
    intro a
    simp only [W, a.2, ↓reduceDIte]
    have hdisj_bc : Disjoint (WB a) (WC a) := by
      refine hBC.mono ?_ ?_
      · intro v hv
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
        exact b.2
      · intro v hv
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
        exact c.2
    rw [Finset.card_union_of_disjoint hdisj_bc,
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hsum_W : ∑ a ∈ A, #(W a) = #Vleft + #Vright := by
    rw [← Finset.sum_coe_sort A (fun a ↦ #(W a))]
    simp only [hW_card, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp only; rw [Finset.card_filter]
    · rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp only; rw [Finset.card_filter]
  let VL := Vleft.image
    (fun p ↦ TripartiteNetworkVertex.left (C := C) (EBC := crossEdges G B C) p.1 p.2)
  let VM := Vmid.image (TripartiteNetworkVertex.mid (A := A) (B := B) (C := C))
  let VR := Vright.image
    (fun p ↦ TripartiteNetworkVertex.right (B := B) (EBC := crossEdges G B C) p.1 p.2)
  have hV'_eq : V' = VL ∪ VM ∪ VR := by
    ext v
    cases v with
    | source =>
      simpa [VL, VM, VR] using hV'.notMem_left
    | sink =>
      simpa [VL, VM, VR] using hV'.notMem_right
    | left a b =>
      simp [VL, VM, VR, Vleft]
    | mid e =>
      simp [VL, VM, VR, Vmid]
    | right a c =>
      simp [VL, VM, VR, Vright]
  have hdisjLM : Disjoint VL VM := by
    rw [Finset.disjoint_left]
    intro v hvL hvM
    cases v <;> simp [VL, VM] at hvL hvM
  have hdisjLRM : Disjoint (VL ∪ VM) VR := by
    rw [Finset.disjoint_left]
    intro v hvLR hvR
    cases v <;> simp [VL, VM, VR] at hvLR hvR
  have hinjL : Function.Injective
      (fun p : ↥A × ↥B ↦
        TripartiteNetworkVertex.left (C := C) (EBC := crossEdges G B C) p.1 p.2) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  have hinjM : Function.Injective
      (TripartiteNetworkVertex.mid (A := A) (B := B) (C := C) (EBC := crossEdges G B C)) :=
    fun _ _ h ↦ by cases h; rfl
  have hinjR : Function.Injective
      (fun p : ↥A × ↥C ↦
        TripartiteNetworkVertex.right (B := B) (EBC := crossEdges G B C) p.1 p.2) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  have hV'_card : #V' = #Vleft + #Vmid + #Vright := by
    rw [hV'_eq, Finset.card_union_of_disjoint hdisjLRM, Finset.card_union_of_disjoint hdisjLM,
      Finset.card_image_of_injective _ hinjL, Finset.card_image_of_injective _ hinjM,
      Finset.card_image_of_injective _ hinjR]
  rw [hE'BC_card, hsum_W, hV'_card]
  omega

/-- Under `IsApexBilaterallyCompleteTripartite G A B C`, `G.minTriangleTransversal` is the least
cardinality of a `(source, sink)`-vertex separator in `networkGraph`. -/
theorem isLeast_networkSeparator_minTriangleTransversal {V : Type*}
    {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {A B C : Finset V} (hApex : IsApexBilaterallyCompleteTripartite G A B C) :
    IsLeast
      {n : ℕ | ∃ V' : Finset (TripartiteNetworkVertex A B C (crossEdges G B C)),
        IsVertexSeparator (networkGraph G A B C) .source .sink V' ∧ #V' = n}
      G.minTriangleTransversal := by
  refine ⟨?_, ?_⟩
  · obtain ⟨E', hU, hcard⟩ := hApex.exists_minTriangleTransversal_uniform
    obtain ⟨V', hV', hV'card⟩ :=
      exists_networkSeparator_of_isUniformTriangleTransversal hApex hU
    exact ⟨V', hV', hV'card.trans hcard⟩
  · rintro n ⟨V', hV', rfl⟩
    obtain ⟨E', hE', hcard⟩ := exists_isTriangleTransversal_of_networkSeparator hApex hV'
    exact hcard ▸ hE'.minTriangleTransversal_le

/-- **Minimum separator equality**: when `G` is apex-bilaterally-complete tripartite on
`(A, B, C)`, the minimum cardinality of a `(source, sink)`-vertex separator in `networkGraph`
equals `G.minTriangleTransversal`. -/
theorem min_networkSeparator_eq_minTriangleTransversal {V : Type*}
    {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {A B C : Finset V} (hApex : IsApexBilaterallyCompleteTripartite G A B C) :
    sInf
      {n : ℕ | ∃ V' : Finset (TripartiteNetworkVertex A B C (crossEdges G B C)),
        IsVertexSeparator (networkGraph G A B C) .source .sink V' ∧ #V' = n} =
      G.minTriangleTransversal :=
  (isLeast_networkSeparator_minTriangleTransversal hApex).csInf_eq

end SeparatorTransversal

/-! ### Part 4: Non-Vacuity Witness on `bilateralFinFour` -/

section Witnesses

/-- The cross-edge `s(1, 3)` belongs to `crossEdges bilateralFinFour {1, 2} {3}`. -/
theorem bilateralFinFour_one_three_mem_crossEdges :
    s((1 : Fin 4), 3) ∈ crossEdges bilateralFinFour {1, 2} {3} := by
  rw [sym2_mem_crossEdges_iff]
  exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩

/-- Canonical `source → sink` path in the network graph of `bilateralFinFour` through vertex `1`,
edge `s(1, 3)`, and vertex `3`. -/
def bilateralFinFourNetworkPath :
    TauCeti.ArrowWalk
      (networkGraph bilateralFinFour {0} {1, 2} {3}).AdjHom .source .sink :=
  canonicalNetworkPath bilateralFinFour {0} {1, 2} {3}
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
    ⟨s(1, 3), bilateralFinFour_one_three_mem_crossEdges⟩
    (Sym2.mem_mk_left 1 3) (Sym2.mem_mk_right 1 3)

/-- Definitional expansion of `bilateralFinFourNetworkPath`. -/
lemma bilateralFinFourNetworkPath_def :
    bilateralFinFourNetworkPath =
      canonicalNetworkPath bilateralFinFour {0} {1, 2} {3}
        ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
        ⟨s(1, 3), bilateralFinFour_one_three_mem_crossEdges⟩
        (Sym2.mem_mk_left 1 3) (Sym2.mem_mk_right 1 3) :=
  rfl

/-- `bilateralFinFourNetworkPath` is a directed path. -/
theorem isPath_bilateralFinFourNetworkPath : bilateralFinFourNetworkPath.IsPath :=
  isPath_canonicalNetworkPath ..

/-- The `(source, sink)`-vertex separator of size `1` in the network graph of `bilateralFinFour`
induced by the uniform transversal `{s(1, 3)}`. -/
def bilateralFinFourNetworkSeparator :
    Finset (TripartiteNetworkVertex ({0} : Finset (Fin 4)) {1, 2} {3}
      (crossEdges bilateralFinFour {1, 2} {3})) :=
  networkSeparatorOfUniform bilateralFinFour {0} {1, 2} {3} {s(1, 3)} ∅

/-- Definitional expansion of `bilateralFinFourNetworkSeparator`. -/
lemma bilateralFinFourNetworkSeparator_def :
    bilateralFinFourNetworkSeparator =
      networkSeparatorOfUniform bilateralFinFour {0} {1, 2} {3} {s(1, 3)} ∅ :=
  rfl

/-- `bilateralFinFourNetworkSeparator` is a `(source, sink)`-vertex separator in the network
graph of `bilateralFinFour`. -/
theorem isVertexSeparator_bilateralFinFourNetworkSeparator :
    IsVertexSeparator (networkGraph bilateralFinFour {0} {1, 2} {3}) .source .sink
      bilateralFinFourNetworkSeparator := by
  have hBC : Disjoint ({1, 2} : Finset (Fin 4)) {3} := by decide
  have hVC : (bcResidualGraph bilateralFinFour {1, 2} {3} {s(1, 3)}).IsVertexCover
      ((∅ : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u v huv
    rw [bcResidualGraph_adj] at huv
    exfalso
    have hmem := (sym2_mem_crossEdges_iff.mp huv.1).2
    have hadj : bilateralFinFour.Adj u v := (sym2_mem_crossEdges_iff.mp huv.1).1
    rcases hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain rfl := Finset.mem_singleton.mp hv
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact huv.2 (Finset.mem_singleton_self _)
      · obtain rfl := Finset.mem_singleton.mp hu
        exact absurd hadj (by decide)
    · obtain rfl := Finset.mem_singleton.mp hu
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact huv.2 (Sym2.eq_swap ▸ Finset.mem_singleton_self _)
      · obtain rfl := Finset.mem_singleton.mp hv
        exact absurd hadj (by decide)
  exact isVertexSeparator_networkSeparatorOfUniform hBC hVC

/-- `bilateralFinFourNetworkSeparator` has cardinality `1`. -/
theorem card_bilateralFinFourNetworkSeparator : #bilateralFinFourNetworkSeparator = 1 := by
  have hBC : Disjoint ({1, 2} : Finset (Fin 4)) {3} := by decide
  have hE'BC : ({s((1 : Fin 4), 3)} : Finset (Sym2 (Fin 4))) ⊆
      crossEdges bilateralFinFour {1, 2} {3} :=
    Finset.singleton_subset_iff.mpr bilateralFinFour_one_three_mem_crossEdges
  have hW : (∅ : Finset (Fin 4)) ⊆ ({1, 2} : Finset (Fin 4)) ∪ {3} := Finset.empty_subset _
  rw [bilateralFinFourNetworkSeparator_def, card_networkSeparatorOfUniform hBC hE'BC hW]
  simp

/-- The empty vertex set is not a `(source, sink)`-vertex separator in the network graph of
`bilateralFinFour` (non-tautology witness). -/
theorem not_isVertexSeparator_bilateralFinFour_empty :
    ¬ IsVertexSeparator (networkGraph bilateralFinFour {0} {1, 2} {3}) .source .sink ∅ := by
  rw [isVertexSeparator_iff_forall_walk]
  push Not
  intro _ _
  refine ⟨bilateralFinFourNetworkPath, fun v _ hv ↦ Finset.notMem_empty v hv⟩

/-- The minimum `(source, sink)`-separator size in the network graph of `bilateralFinFour`
equals `1`, matching `bilateralFinFour.minTriangleTransversal`. -/
theorem min_networkSeparator_bilateralFinFour_eq_one :
    sInf
      {n : ℕ | ∃ V' : Finset (TripartiteNetworkVertex ({0} : Finset (Fin 4)) {1, 2} {3}
        (crossEdges bilateralFinFour {1, 2} {3})),
        IsVertexSeparator (networkGraph bilateralFinFour {0} {1, 2} {3}) .source .sink V' ∧
        #V' = n} = 1 ∧
    sInf
      {n : ℕ | ∃ V' : Finset (TripartiteNetworkVertex ({0} : Finset (Fin 4)) {1, 2} {3}
        (crossEdges bilateralFinFour {1, 2} {3})),
        IsVertexSeparator (networkGraph bilateralFinFour {0} {1, 2} {3}) .source .sink V' ∧
        #V' = n} = bilateralFinFour.minTriangleTransversal := by
  have heq := min_networkSeparator_eq_minTriangleTransversal
    isApexBilaterallyCompleteTripartite_bilateralFinFour
  rw [heq, minTriangleTransversal_bilateralFinFour_eq_one]
  exact ⟨rfl, rfl⟩

end Witnesses

end Papers.arxiv_2307_08824
