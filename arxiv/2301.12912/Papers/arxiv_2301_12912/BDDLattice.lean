module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Overbeek, Jörg Endrullis, "A PBPO+
   Graph Rewriting Tutorial", arXiv:2301.12912, https://arxiv.org/abs/2301.12912, DOI:
   https://doi.org/10.4204/EPTCS.377.3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2301_12912.LabeledGraphs

/-!
# The BDD Complete Lattice (`L_BDD`), Example 8, and Binary Decision Diagrams

This module formalizes Section 5 (Definitions 13 and 15, and Example 8) of Overbeek and
Endrullis, *"A PBPO+ Graph Rewriting Tutorial"* (`arXiv:2301.12912`), together with the
structural properties of binary decision diagrams needed for Lemma 5.1 (acyclicity, path-length
bounds, reachability from the unique root, automatic finiteness for finite variable sets, and
subgraph depth).

## Main definitions

* `BDDLabel X`, `CompleteLattice (BDDLabel X)`: the complete lattice `(L_BDD, ≤)` over a variable
  type `X` (Definition 13).
* `DirGraph.Walk`: directed walks in a directed multigraph.
* `IsBDD`, `IsReducedBDD`, `LabeledGraph.rootedSubgraph`, `HasIsoSubgraph`: binary decision
  diagrams and reduced BDDs (Definition 15).

## Main results

* `example_8_replace_var`, `example_8_identity`: the two `PBPO+` lattice-rewriting rules and
  steps from Example 8.
* `IsBDD.acyclic`, `IsBDD.walk_length_le`, `IsBDD.reachable_from_root`, `IsBDD.finite_vertices`,
  `IsBDD.finite_edges`: structural properties of BDDs.
* `IsBDD.depth_lt_of_edge`, `HasIsoSubgraph.child`: key ingredients for the induction in
  Lemma 5.1.
-/

public section

namespace Papers.arxiv_2301_12912

open CategoryTheory

universe u w

section BDDLabelLattice

/-- Definition 13 (BDD Lattice): the label set `L_BDD = X ⊎ Bool ⊎ {X, Bool} ⊎ {⊤, ⊥}`. -/
inductive BDDLabel (X : Type w) : Type w
  /-- Bottom element `⊥`. -/
  | bot : BDDLabel X
  /-- Individual variable `x ∈ X`. -/
  | var : X → BDDLabel X
  /-- Individual Boolean value `b ∈ Bool`. -/
  | bool : Bool → BDDLabel X
  /-- Variable-class join `X`. -/
  | vars : BDDLabel X
  /-- Boolean-class join `Bool`. -/
  | bools : BDDLabel X
  /-- Top element `⊤`. -/
  | top : BDDLabel X

namespace BDDLabel

variable {X : Type w}

/-- Extract the underlying variable if a label is `.var x`. -/
@[expose]
def getVar : BDDLabel X → Option X
  | .var x => some x
  | _ => none

/-- Extract the underlying Boolean if a label is `.bool b`. -/
@[expose]
def getBool : BDDLabel X → Option Bool
  | .bool b => some b
  | _ => none

/-- The partial order `≤` on `L_BDD` (Definition 13). -/
@[expose]
def le : BDDLabel X → BDDLabel X → Prop
  | .bot, _ => True
  | _, .top => True
  | .var x, .var y => x = y
  | .var _, .vars => True
  | .vars, .vars => True
  | .bool b₁, .bool b₂ => b₁ = b₂
  | .bool _, .bools => True
  | .bools, .bools => True
  | _, _ => False

/-- Binary join on `BDDLabel X`. -/
noncomputable def supImpl (a b : BDDLabel X) : BDDLabel X := by
  classical
  exact match a, b with
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .var x, .var y => if x = y then .var x else .vars
  | .var _, .vars => .vars
  | .vars, .var _ => .vars
  | .vars, .vars => .vars
  | .bool b₁, .bool b₂ => if b₁ = b₂ then .bool b₁ else .bools
  | .bool _, .bools => .bools
  | .bools, .bool _ => .bools
  | .bools, .bools => .bools
  | _, _ => .top

/-- Binary meet on `BDDLabel X`. -/
noncomputable def infImpl (a b : BDDLabel X) : BDDLabel X := by
  classical
  exact match a, b with
  | .top, y => y
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .var x, .var y => if x = y then .var x else .bot
  | .var x, .vars => .var x
  | .vars, .var x => .var x
  | .vars, .vars => .vars
  | .bool b₁, .bool b₂ => if b₁ = b₂ then .bool b₁ else .bot
  | .bool b, .bools => .bool b
  | .bools, .bool b => .bool b
  | .bools, .bools => .bools
  | _, _ => .bot

private def isVarBranch : BDDLabel X → Prop
  | .var _ | .vars => True
  | _ => False

private def isBoolBranch : BDDLabel X → Prop
  | .bool _ | .bools => True
  | _ => False

/-- Supremum of an arbitrary subset of `BDDLabel X`. -/
noncomputable def sSupImpl (S : Set (BDDLabel X)) : BDDLabel X := by
  classical
  exact
    if (.top ∈ S) ∨ (∃ a ∈ S, isVarBranch a) ∧ (∃ b ∈ S, isBoolBranch b) then .top
    else if (.vars ∈ S) ∨ (∃ x y : X, x ≠ y ∧ .var x ∈ S ∧ .var y ∈ S) then .vars
    else if (.bools ∈ S) ∨ (.bool false ∈ S ∧ .bool true ∈ S) then .bools
    else if h : ∃ x : X, .var x ∈ S then .var h.choose
    else if h : ∃ b : Bool, .bool b ∈ S then .bool h.choose
    else .bot

/-- Every element of a subset `S` lies below `sSupImpl S` under `le`. -/
theorem le_sSupImpl (S : Set (BDDLabel X)) {a : BDDLabel X} (ha : a ∈ S) :
    le a (sSupImpl S) := by
  classical
  unfold sSupImpl
  split_ifs with h1 h2 h3 h4 h5
  · cases a <;> trivial
  · cases a with
    | bot => trivial
    | var x => trivial
    | vars => trivial
    | top => exact (h1 (Or.inl ha)).elim
    | bool b =>
      rcases h2 with hvs | ⟨x, _, _, hx, _⟩
      · exact (h1 (Or.inr ⟨⟨.vars, hvs, trivial⟩, ⟨.bool b, ha, trivial⟩⟩)).elim
      · exact (h1 (Or.inr ⟨⟨.var x, hx, trivial⟩, ⟨.bool b, ha, trivial⟩⟩)).elim
    | bools =>
      rcases h2 with hvs | ⟨x, _, _, hx, _⟩
      · exact (h1 (Or.inr ⟨⟨.vars, hvs, trivial⟩, ⟨.bools, ha, trivial⟩⟩)).elim
      · exact (h1 (Or.inr ⟨⟨.var x, hx, trivial⟩, ⟨.bools, ha, trivial⟩⟩)).elim
  · cases a with
    | bot => trivial
    | bool b => trivial
    | bools => trivial
    | top => exact (h1 (Or.inl ha)).elim
    | var x =>
      rcases h3 with hbs | ⟨hf, _⟩
      · exact (h1 (Or.inr ⟨⟨.var x, ha, trivial⟩, ⟨.bools, hbs, trivial⟩⟩)).elim
      · exact (h1 (Or.inr ⟨⟨.var x, ha, trivial⟩, ⟨.bool false, hf, trivial⟩⟩)).elim
    | vars => exact (h2 (Or.inl ha)).elim
  · cases a with
    | bot => trivial
    | top => exact (h1 (Or.inl ha)).elim
    | vars => exact (h2 (Or.inl ha)).elim
    | bools => exact (h3 (Or.inl ha)).elim
    | bool b => exact (h1 (Or.inr ⟨⟨.var h4.choose, h4.choose_spec, trivial⟩,
        ⟨.bool b, ha, trivial⟩⟩)).elim
    | var x =>
      by_cases hEq : x = h4.choose
      · exact hEq
      · exact (h2 (Or.inr ⟨x, h4.choose, hEq, ha, h4.choose_spec⟩)).elim
  · cases a with
    | bot => trivial
    | top => exact (h1 (Or.inl ha)).elim
    | vars => exact (h2 (Or.inl ha)).elim
    | bools => exact (h3 (Or.inl ha)).elim
    | var x => exact (h4 ⟨x, ha⟩).elim
    | bool b =>
      by_cases hEq : b = h5.choose
      · exact hEq
      · cases b <;> cases hc : h5.choose
        · exact (hEq (by rw [hc])).elim
        · exact (h3 (Or.inr ⟨ha, hc ▸ h5.choose_spec⟩)).elim
        · exact (h3 (Or.inr ⟨hc ▸ h5.choose_spec, ha⟩)).elim
        · exact (hEq (by rw [hc])).elim
  · cases a with
    | bot => trivial
    | top => exact (h1 (Or.inl ha)).elim
    | vars => exact (h2 (Or.inl ha)).elim
    | bools => exact (h3 (Or.inl ha)).elim
    | var x => exact (h4 ⟨x, ha⟩).elim
    | bool b => exact (h5 ⟨b, ha⟩).elim

/-- `sSupImpl S` lies below any upper bound of `S` under `le`. -/
theorem sSupImpl_le (S : Set (BDDLabel X)) {u : BDDLabel X} (hu : ∀ a ∈ S, le a u) :
    le (sSupImpl S) u := by
  classical
  unfold sSupImpl
  split_ifs with h1 h2 h3 h4 h5
  · rcases h1 with htop | ⟨⟨a, ha, hva⟩, ⟨b, hb, hbb⟩⟩
    · exact hu .top htop
    · have hau := hu a ha
      have hbu := hu b hb
      cases a <;> cases b <;> cases u <;> simp_all [isVarBranch, isBoolBranch, le]
  · rcases h2 with hvs | ⟨x, y, hxy, hx, hy⟩
    · exact hu .vars hvs
    · have hxu := hu (.var x) hx
      have hyu := hu (.var y) hy
      cases u <;> simp_all [le]
  · rcases h3 with hbs | ⟨hf, ht⟩
    · exact hu .bools hbs
    · have hfu := hu (.bool false) hf
      have htu := hu (.bool true) ht
      cases u <;> simp_all [le]
  · exact hu (.var h4.choose) h4.choose_spec
  · exact hu (.bool h5.choose) h5.choose_spec
  · trivial

/-- Infimum of an arbitrary subset of `BDDLabel X`. -/
noncomputable def sInfImpl (S : Set (BDDLabel X)) : BDDLabel X :=
  sSupImpl { u | ∀ a ∈ S, le u a }

/-- `sInfImpl S` lies below every element of `S` under `le`. -/
theorem sInfImpl_le (S : Set (BDDLabel X)) {a : BDDLabel X} (ha : a ∈ S) :
    le (sInfImpl S) a :=
  sSupImpl_le { u | ∀ b ∈ S, le u b } fun _ hu ↦ hu a ha

/-- Any lower bound of `S` lies below `sInfImpl S` under `le`. -/
theorem le_sInfImpl (S : Set (BDDLabel X)) {u : BDDLabel X} (hu : ∀ a ∈ S, le u a) :
    le u (sInfImpl S) :=
  le_sSupImpl { w | ∀ b ∈ S, le w b } hu

/-- Definition 13: `(L_BDD, ≤)` is a complete lattice. -/
noncomputable instance : CompleteLattice (BDDLabel X) where
  le := le
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [le]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [le]
  sup := supImpl
  le_sup_left a b := by
    classical
    cases a <;> cases b <;> simp only [supImpl] <;> (try split_ifs) <;> simp_all [le]
  le_sup_right a b := by
    classical
    cases a <;> cases b <;> simp only [supImpl] <;> (try split_ifs) <;> simp_all [le]
  sup_le a b c hac hbc := by
    classical
    cases a <;> cases b <;> cases c <;> simp only [supImpl] <;> (try split_ifs) <;>
      simp_all [le]
  inf := infImpl
  inf_le_left a b := by
    classical
    cases a <;> cases b <;> simp only [infImpl] <;> (try split_ifs) <;> simp_all [le]
  inf_le_right a b := by
    classical
    cases a <;> cases b <;> simp only [infImpl] <;> (try split_ifs) <;> simp_all [le]
  le_inf a b c hab hac := by
    classical
    cases a <;> cases b <;> cases c <;> simp only [infImpl] <;> (try split_ifs) <;>
      simp_all [le]
  top := .top
  le_top a := by cases a <;> trivial
  bot := .bot
  bot_le _ := trivial
  sSup := sSupImpl
  isLUB_sSup S := ⟨fun _ ha ↦ le_sSupImpl S ha, fun _ hu ↦ sSupImpl_le S hu⟩
  sInf := sInfImpl
  isGLB_sInf S := ⟨fun _ ha ↦ sInfImpl_le S ha, fun _ hu ↦ le_sInfImpl S hu⟩

@[simp]
theorem bot_eq : (⊥ : BDDLabel X) = .bot := rfl

@[simp]
theorem top_eq : (⊤ : BDDLabel X) = .top := rfl

@[simp]
theorem var_le_var_iff {x y : X} : (.var x : BDDLabel X) ≤ .var y ↔ x = y := Iff.rfl

@[simp]
theorem var_le_vars (x : X) : (.var x : BDDLabel X) ≤ .vars := trivial

@[simp]
theorem bool_le_bool_iff {b₁ b₂ : Bool} : (.bool b₁ : BDDLabel X) ≤ .bool b₂ ↔ b₁ = b₂ := Iff.rfl

@[simp]
theorem bool_le_bools (b : Bool) : (.bool b : BDDLabel X) ≤ .bools := trivial

/-- If `a ≤ .var x`, then `a = .bot` or `a = .var x`. -/
theorem eq_bot_or_eq_var_of_le_var {a : BDDLabel X} {x : X} (h : a ≤ .var x) :
    a = .bot ∨ a = .var x := by
  cases a <;> simp_all [LE.le, le]

/-- If `a ≤ .bool b`, then `a = .bot` or `a = .bool b`. -/
theorem eq_bot_or_eq_bool_of_le_bool {a : BDDLabel X} {b : Bool} (h : a ≤ .bool b) :
    a = .bot ∨ a = .bool b := by
  cases a <;> simp_all [LE.le, le]

/-- If `a ≤ .vars`, then `a = .bot`, `a = .vars`, or `a = .var x` for some `x`. -/
theorem le_vars_cases {a : BDDLabel X} (h : a ≤ .vars) :
    a = .bot ∨ a = .vars ∨ ∃ x : X, a = .var x := by
  cases a with
  | bot => exact Or.inl rfl
  | vars => exact Or.inr (Or.inl rfl)
  | var x => exact Or.inr (Or.inr ⟨x, rfl⟩)
  | bool _ => exact h.elim
  | bools => exact h.elim
  | top => exact h.elim

end BDDLabel

section Example8

variable {X : Type w}

/-- Example 8 (left rule): in the lattice category `(L_BDD, ≤)`, the rule replacing any `x ≤ X`
by the fixed variable `x₁` rewrites any `x₂ : X` to `x₁`. -/
theorem example_8_replace_var (x₁ x₂ : X) :
    let ρ : PBPORule (BDDLabel X) :=
      { L := ⊥, L' := .vars, K := ⊥, K' := ⊥, R := .var x₁
        l := 𝟙 ⊥
        r := homOfLE bot_le
        tL := homOfLE bot_le
        tK := 𝟙 ⊥
        l' := homOfLE bot_le
        isPullback := by
          rw [completeLattice_isPullback_iff]
          simp only [inf_idem] }
    PBPOStep ρ (homOfLE (bot_le : (⊥ : BDDLabel X) ≤ .var x₂))
      (homOfLE (BDDLabel.var_le_vars x₂)) (.var x₁) := by
  intro ρ
  rw [completeLattice_pbpoStep_iff]
  simp only [ρ, inf_bot_eq, bot_sup_eq]

/-- Example 8 (right rule): in `(L_BDD, ≤)`, the identity context rule matches any `y : L_BDD`
and rewrites `y` to `y`. -/
theorem example_8_identity (y : BDDLabel X) :
    let ρ : PBPORule (BDDLabel X) :=
      { L := ⊥, L' := ⊤, K := ⊥, K' := ⊤, R := ⊥
        l := 𝟙 ⊥
        r := 𝟙 ⊥
        tL := homOfLE bot_le
        tK := homOfLE bot_le
        l' := 𝟙 ⊤
        isPullback := by
          rw [completeLattice_isPullback_iff]
          simp only [inf_top_eq] }
    PBPOStep ρ (homOfLE (bot_le : (⊥ : BDDLabel X) ≤ y))
      (homOfLE (le_top : y ≤ ⊤)) y := by
  intro ρ
  rw [completeLattice_pbpoStep_iff]
  simp only [ρ, inf_top_eq, sup_bot_eq]

end Example8

end BDDLabelLattice

section DirectedWalks

namespace DirGraph

/-- A directed walk from `u` to `v` in a directed multigraph `G`. -/
inductive Walk (G : DirGraph.{u}) : G.V → G.V → Type u
  /-- Empty walk at vertex `v`. -/
  | nil (v : G.V) : Walk G v v
  /-- Prepend an edge `e` with `src e = u` and `tgt e = v` to a walk from `v` to `w`. -/
  | cons {u v w : G.V} (e : G.E) (hs : G.src e = u) (ht : G.tgt e = v)
      (p : Walk G v w) : Walk G u w

namespace Walk

variable {G : DirGraph.{u}}

/-- Number of edges in a directed walk. -/
@[expose]
def length {u v : G.V} : Walk G u v → ℕ
  | .nil _ => 0
  | .cons _ _ _ p => p.length + 1

/-- List of vertices visited by a directed walk (from start to end, inclusive). -/
@[expose]
def vertices {u v : G.V} : Walk G u v → List G.V
  | .nil w => [w]
  | @Walk.cons _ a _ _ _ _ _ p => a :: p.vertices

/-- Concatenation of two directed walks. -/
@[expose]
def append {a b c : G.V} : Walk G a b → Walk G b c → Walk G a c
  | .nil _, q => q
  | .cons e hs ht p, q => .cons e hs ht (p.append q)

/-- Map a directed walk along a graph homomorphism. -/
@[expose]
def map {H : DirGraph.{u}} (f : G ⟶ H) {u v : G.V} : Walk G u v → Walk H (f.toV u) (f.toV v)
  | .nil w => .nil (f.toV w)
  | .cons e hs ht p =>
    .cons (f.toE e) (by rw [← f.map_src, hs]) (by rw [← f.map_tgt, ht]) (p.map f)

@[simp]
theorem vertices_length {u v : G.V} (p : Walk G u v) : p.vertices.length = p.length + 1 := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp only [vertices, length, List.length_cons, ih]

@[simp]
theorem length_append {a b c : G.V} (p : Walk G a b) (q : Walk G b c) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp only [append, length, Nat.zero_add]
  | cons _ _ _ _ ih => simp only [append, length, ih, Nat.add_right_comm]

theorem end_mem_vertices {u v : G.V} (p : Walk G u v) : v ∈ p.vertices := by
  induction p with
  | nil _ => exact List.mem_singleton_self _
  | cons _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem start_mem_vertices {u v : G.V} (p : Walk G u v) : u ∈ p.vertices := by
  cases p with
  | nil _ => exact List.mem_singleton_self _
  | cons _ _ _ _ => exact List.mem_cons_self

/-- Append a single edge at the end of a walk. -/
@[expose]
def snoc {a b c : G.V} (p : Walk G a b) (e : G.E) (hs : G.src e = b) (ht : G.tgt e = c) :
    Walk G a c :=
  p.append (.cons e hs ht (.nil c))

/-- Appending a single edge to a walk increases its length by `1`. -/
@[simp]
theorem length_snoc {a b c : G.V} (p : Walk G a b) (e : G.E)
    (hs : G.src e = b) (ht : G.tgt e = c) :
    (p.snoc e hs ht).length = p.length + 1 := by
  simp only [snoc, length_append, length]

/-- List of edges traversed by a walk. -/
@[expose]
def edges {u v : G.V} : Walk G u v → List G.E
  | .nil _ => []
  | .cons e _ _ p => e :: p.edges

@[simp]
theorem edges_length {u v : G.V} (p : Walk G u v) : p.edges.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp only [edges, length, List.length_cons, ih]

/-- The list of vertices before the final vertex of a walk (all of which have outgoing edges). -/
@[expose]
def initVertices {u v : G.V} : Walk G u v → List G.V
  | .nil _ => []
  | @Walk.cons _ a _ _ _ _ _ p => a :: p.initVertices

@[simp]
theorem initVertices_length {u v : G.V} (p : Walk G u v) : p.initVertices.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp only [initVertices, length, List.length_cons, ih]

theorem vertices_eq_initVertices_append {u v : G.V} (p : Walk G u v) :
    p.vertices = p.initVertices ++ [v] := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp only [vertices, initVertices, List.cons_append, ih]

theorem mem_initVertices_has_outEdge {u v w : G.V} (p : Walk G u v) (hw : w ∈ p.initVertices) :
    ∃ e : G.E, G.src e = w := by
  induction p with
  | nil _ => cases hw
  | cons e hs _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact ⟨e, hs⟩
    · exact ih hmem

end Walk

end DirGraph

end DirectedWalks

section BDDDefinition

variable {X : Type u}

/-- A vertex `v` is a root of `D` if it has no incoming edges. -/
def IsRoot (D : LabeledGraph.{u, u} (BDDLabel X)) (v : D.graph.V) : Prop :=
  ∀ e : D.graph.E, D.graph.tgt e ≠ v

/-- Characterization of `IsRoot`. -/
theorem isRoot_iff (D : LabeledGraph.{u, u} (BDDLabel X)) (v : D.graph.V) :
    IsRoot D v ↔ ∀ e : D.graph.E, D.graph.tgt e ≠ v := Iff.rfl

/-- A vertex `v` is a leaf of `D` if it has no outgoing edges. -/
def IsLeaf (D : LabeledGraph.{u, u} (BDDLabel X)) (v : D.graph.V) : Prop :=
  ∀ e : D.graph.E, D.graph.src e ≠ v

/-- Characterization of `IsLeaf`. -/
theorem isLeaf_iff (D : LabeledGraph.{u, u} (BDDLabel X)) (v : D.graph.V) :
    IsLeaf D v ↔ ∀ e : D.graph.E, D.graph.src e ≠ v := Iff.rfl

/-- A vertex `v` is an internal node of `D` if it has at least one outgoing edge. -/
def IsInternal (D : LabeledGraph.{u, u} (BDDLabel X)) (v : D.graph.V) : Prop :=
  ∃ e : D.graph.E, D.graph.src e = v

/-- Characterization of `IsInternal`. -/
theorem isInternal_iff (D : LabeledGraph.{u, u} (BDDLabel X)) (v : D.graph.V) :
    IsInternal D v ↔ ∃ e : D.graph.E, D.graph.src e = v := Iff.rfl

theorem not_isLeaf_iff_isInternal {D : LabeledGraph.{u, u} (BDDLabel X)} {v : D.graph.V} :
    ¬ IsLeaf D v ↔ IsInternal D v := by
  simp only [IsLeaf, IsInternal, not_forall, Classical.not_not]

/-- The sequence of variable labels occurring along a directed walk in `D`. -/
def walkVarLabels (D : LabeledGraph.{u, u} (BDDLabel X)) {u v : D.graph.V}
    (p : DirGraph.Walk D.graph u v) : List X :=
  p.vertices.filterMap fun w ↦ (D.labelV w).getVar

@[simp]
theorem walkVarLabels_nil (D : LabeledGraph.{u, u} (BDDLabel X)) (v : D.graph.V) :
    walkVarLabels D (DirGraph.Walk.nil v) =
      match (D.labelV v).getVar with | some x => [x] | none => [] := by
  cases h : (D.labelV v).getVar <;>
    simp only [walkVarLabels, DirGraph.Walk.vertices, List.filterMap_cons, List.filterMap_nil, h]

@[simp]
theorem walkVarLabels_cons (D : LabeledGraph.{u, u} (BDDLabel X)) {a b c : D.graph.V}
    (e : D.graph.E) (hs : D.graph.src e = a) (ht : D.graph.tgt e = b)
    (p : DirGraph.Walk D.graph b c) :
    walkVarLabels D (DirGraph.Walk.cons e hs ht p) =
      match (D.labelV a).getVar with
      | some x => x :: walkVarLabels D p
      | none => walkVarLabels D p := by
  cases h : (D.labelV a).getVar <;>
    simp only [walkVarLabels, DirGraph.Walk.vertices, List.filterMap_cons, h]

/-- Definition 15 (Binary Decision Diagram [5]): a labeled directed graph in
`Graph^{(L_BDD, ≤)}` satisfying the five BDD invariants. -/
structure IsBDD (D : LabeledGraph.{u, u} (BDDLabel X)) : Prop where
  /-- 1. The graph has a single root (unique vertex of in-degree 0). -/
  unique_root : ∃! r : D.graph.V, IsRoot D r
  /-- 2a. All leaves are labeled from `Bool`. -/
  leaf_label : ∀ v : D.graph.V, IsLeaf D v → ∃ b : Bool, D.labelV v = .bool b
  /-- 2b. All edges are labeled from `Bool`. -/
  edge_label : ∀ e : D.graph.E, ∃ b : Bool, D.labelE e = .bool b
  /-- 3. All internal nodes are labeled from `X`. -/
  internal_label : ∀ v : D.graph.V, IsInternal D v → ∃ x : X, D.labelV v = .var x
  /-- 4. Every internal node has two outgoing edges, one labeled `0` (`false`) and one labeled
  `1` (`true`). -/
  internal_out : ∀ v : D.graph.V, IsInternal D v →
    ∀ b : Bool, ∃! e : D.graph.E, D.graph.src e = v ∧ D.labelE e = .bool b
  /-- 5. Variables are not repeated along paths. -/
  nodup_vars : ∀ {u v : D.graph.V} (p : DirGraph.Walk D.graph u v), (walkVarLabels D p).Nodup

/-- The rooted subgraph `D|_u` induced by all vertices reachable from `u`. -/
@[expose]
def LabeledGraph.rootedSubgraph (D : LabeledGraph.{u, u} (BDDLabel X)) (u : D.graph.V) :
    LabeledGraph.{u, u} (BDDLabel X) where
  graph :=
    { V := { w : D.graph.V // Nonempty (DirGraph.Walk D.graph u w) }
      E := { e : D.graph.E // Nonempty (DirGraph.Walk D.graph u (D.graph.src e)) }
      src e := ⟨D.graph.src e.1, e.2⟩
      tgt e := ⟨D.graph.tgt e.1, e.2.map fun p ↦ p.snoc e.1 rfl rfl⟩ }
  labelV w := D.labelV w.1
  labelE e := D.labelE e.1

/-- Two vertices `u, v` of `D` root isomorphic subgraphs if there is an isomorphism
`D|_u ≅ D|_v` in `Graph^{(L_BDD, ≤)}` sending root `u` to root `v`. -/
def HasIsoSubgraph (D : LabeledGraph.{u, u} (BDDLabel X)) (u v : D.graph.V) : Prop :=
  ∃ e : D.rootedSubgraph u ≅ D.rootedSubgraph v,
    e.hom.toHom.toV ⟨u, ⟨.nil u⟩⟩ = ⟨v, ⟨.nil v⟩⟩

/-- Characterization of `HasIsoSubgraph`. -/
theorem hasIsoSubgraph_iff (D : LabeledGraph.{u, u} (BDDLabel X)) (u v : D.graph.V) :
    HasIsoSubgraph D u v ↔
      ∃ e : D.rootedSubgraph u ≅ D.rootedSubgraph v,
        e.hom.toHom.toV ⟨u, ⟨.nil u⟩⟩ = ⟨v, ⟨.nil v⟩⟩ := Iff.rfl

/-- Definition 15 (Reduced BDD [5, Definition 5]): a BDD containing neither two distinct
isomorphic rooted subgraphs nor any internal node whose two outgoing edges target the same
child. -/
structure IsReducedBDD (D : LabeledGraph.{u, u} (BDDLabel X)) : Prop where
  /-- The graph is a BDD. -/
  isBDD : IsBDD D
  /-- 1. No two distinct vertices root isomorphic subgraphs. -/
  no_iso_subgraphs : ∀ u v : D.graph.V, HasIsoSubgraph D u v → u = v
  /-- 2. No internal node has its `0`-edge and `1`-edge target the same child. -/
  no_vacuous : ∀ (v : D.graph.V) (e₀ e₁ : D.graph.E),
    D.graph.src e₀ = v → D.labelE e₀ = .bool false →
    D.graph.src e₁ = v → D.labelE e₁ = .bool true →
    D.graph.tgt e₀ ≠ D.graph.tgt e₁

namespace IsBDD

variable {D : LabeledGraph.{u, u} (BDDLabel X)}

/-- A vertex with label `.bool b` in a BDD must be a leaf. -/
theorem isLeaf_of_labelV_bool (hD : IsBDD D) {v : D.graph.V} {b : Bool}
    (hv : D.labelV v = .bool b) : IsLeaf D v := by
  by_contra hnl
  obtain ⟨x, hx⟩ := hD.internal_label v (not_isLeaf_iff_isInternal.mp hnl)
  rw [hv] at hx
  cases hx

/-- A vertex with label `.var x` in a BDD must be an internal node. -/
theorem isInternal_of_labelV_var (hD : IsBDD D) {v : D.graph.V} {x : X}
    (hv : D.labelV v = .var x) : IsInternal D v := by
  by_contra hni
  have hleaf : IsLeaf D v := by
    intro e he
    exact hni ⟨e, he⟩
  obtain ⟨b, hb⟩ := hD.leaf_label v hleaf
  rw [hv] at hb
  cases hb

/-- Every BDD is acyclic: there is no nonempty directed walk from a vertex to itself. -/
theorem acyclic (hD : IsBDD D) {v : D.graph.V} (p : DirGraph.Walk D.graph v v) :
    p.length = 0 := by
  cases p with
  | nil _ => rfl
  | cons e hs ht q =>
    obtain ⟨x, hx⟩ := hD.internal_label v ⟨e, hs⟩
    have hnodup := hD.nodup_vars (.cons e hs ht q)
    simp only [walkVarLabels, DirGraph.Walk.vertices, List.filterMap_cons, hx, BDDLabel.getVar,
      List.nodup_cons] at hnodup
    have hvmem : v ∈ q.vertices := q.end_mem_vertices
    have hxmem : x ∈ q.vertices.filterMap (fun w ↦ (D.labelV w).getVar) :=
      List.mem_filterMap.mpr ⟨v, hvmem, by rw [hx]; rfl⟩
    exact (hnodup.1 hxmem).elim

/-- In particular, a BDD has no self-loops. -/
theorem no_self_loop (hD : IsBDD D) (e : D.graph.E) : D.graph.src e ≠ D.graph.tgt e := by
  intro heq
  have h0 := hD.acyclic (DirGraph.Walk.cons e rfl heq.symm (.nil (D.graph.src e)))
  cases h0

/-- The distinct variables visited strictly before the end of a walk bound its length by
`Nat.card X`. -/
theorem walk_length_le [Finite X] (hD : IsBDD D) {u v : D.graph.V}
    (p : DirGraph.Walk D.graph u v) : p.length ≤ Nat.card X := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hnodup := hD.nodup_vars p
  rw [walkVarLabels, p.vertices_eq_initVertices_append, List.filterMap_append] at hnodup
  have hinit_nodup : (p.initVertices.filterMap fun w ↦ (D.labelV w).getVar).Nodup :=
    (List.nodup_append.mp hnodup).1
  have hlen : (p.initVertices.filterMap fun w ↦ (D.labelV w).getVar).length = p.length := by
    rw [← p.initVertices_length]
    have hall : ∀ w ∈ p.initVertices, ((D.labelV w).getVar).isSome := fun w hw ↦ by
      obtain ⟨e, he⟩ := p.mem_initVertices_has_outEdge hw
      obtain ⟨x, hx⟩ := hD.internal_label w ⟨e, he⟩
      simp only [hx, BDDLabel.getVar, Option.isSome_some]
    clear hnodup hinit_nodup
    generalize p.initVertices = l at hall ⊢
    induction l with
    | nil => rfl
    | cons a tl ih =>
      have ha := hall a List.mem_cons_self
      cases hget : (D.labelV a).getVar with
      | none => simp only [hget, Option.isSome_none, Bool.false_eq_true] at ha
      | some x =>
        simp only [List.filterMap_cons, hget, List.length_cons]
        exact congrArg Nat.succ (ih fun w hw ↦ hall w (List.mem_cons_of_mem a hw))
  rw [← hlen, Nat.card_eq_fintype_card]
  exact hinit_nodup.length_le_card

/-- Every vertex in a BDD over a finite variable set is reachable from the unique root. -/
theorem reachable_from_root [Finite X] (hD : IsBDD D) {r : D.graph.V} (hr : IsRoot D r)
    (v : D.graph.V) : Nonempty (DirGraph.Walk D.graph r v) := by
  have haux : ∀ k : ℕ, ∀ (u : D.graph.V) (p : DirGraph.Walk D.graph u v),
      Nat.card X - p.length ≤ k → Nonempty (DirGraph.Walk D.graph r v) := by
    intro k
    induction k with
    | zero =>
      intro u p hk
      have hge : Nat.card X ≤ p.length := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hk)
      by_cases hroot : IsRoot D u
      · have hur : u = r := hD.unique_root.unique hroot hr
        exact ⟨hur ▸ p⟩
      · simp only [IsRoot, not_forall, Classical.not_not] at hroot
        obtain ⟨e, he⟩ := hroot
        have hlen := hD.walk_length_le (DirGraph.Walk.cons e rfl he p)
        simp only [DirGraph.Walk.length] at hlen
        omega
    | succ k ih =>
      intro u p hk
      by_cases hroot : IsRoot D u
      · have hur : u = r := hD.unique_root.unique hroot hr
        exact ⟨hur ▸ p⟩
      · simp only [IsRoot, not_forall, Classical.not_not] at hroot
        obtain ⟨e, he⟩ := hroot
        refine ih (D.graph.src e) (DirGraph.Walk.cons e rfl he p) ?_
        simp only [DirGraph.Walk.length]
        omega
  exact haux (Nat.card X) v (.nil v) (Nat.sub_le _ _)

/-- Walking along a sequence of Boolean edge labels from a starting vertex `u` reaches at most
one vertex. -/
theorem walk_target_unique_of_edgeLabels (hD : IsBDD D) {u v₁ v₂ : D.graph.V}
    (p₁ : DirGraph.Walk D.graph u v₁) (p₂ : DirGraph.Walk D.graph u v₂)
    (hlab : p₁.edges.map D.labelE = p₂.edges.map D.labelE) : v₁ = v₂ := by
  induction p₁ generalizing v₂ with
  | nil u =>
    cases p₂ with
    | nil _ => rfl
    | cons _ _ _ _ => simp only [DirGraph.Walk.edges, List.map_nil, List.map_cons,
        reduceCtorEq] at hlab
  | @cons a b c e₁ hs₁ ht₁ q₁ ih =>
    cases p₂ with
    | nil _ => simp only [DirGraph.Walk.edges, List.map_cons, List.map_nil,
        reduceCtorEq] at hlab
    | @cons _ b₂ _ e₂ hs₂ ht₂ q₂ =>
      simp only [DirGraph.Walk.edges, List.map_cons, List.cons.injEq] at hlab
      obtain ⟨hlabe, hrest⟩ := hlab
      obtain ⟨bit, hbit⟩ := hD.edge_label e₁
      have heeq : e₁ = e₂ :=
        (hD.internal_out a ⟨e₁, hs₁⟩ bit).unique ⟨hs₁, hbit⟩ ⟨hs₂, hlabe.symm.trans hbit⟩
      subst heeq
      have hbeq : b = b₂ := ht₁.symm.trans ht₂
      subst hbeq
      exact ih q₂ hrest

/-- Every BDD over a finite variable set has finitely many vertices. -/
theorem finite_vertices [Finite X] (hD : IsBDD D) : Finite D.graph.V := by
  classical
  obtain ⟨r, hr, _⟩ := hD.unique_root
  let PathCode := { l : List Bool // l.length ≤ Nat.card X }
  have hcode : ∀ v : D.graph.V,
      ∃ (p : DirGraph.Walk D.graph r v), p.length ≤ Nat.card X := fun v ↦ by
    obtain ⟨p⟩ := hD.reachable_from_root hr v
    exact ⟨p, hD.walk_length_le p⟩
  let encode : D.graph.V → PathCode := fun v ↦
    let p := (hcode v).choose
    ⟨p.edges.filterMap fun e ↦ (D.labelE e).getBool,
      (List.length_filterMap_le _ _).trans (p.edges_length ▸ (hcode v).choose_spec)⟩
  have hmap_eq : ∀ {u w : D.graph.V} (p : DirGraph.Walk D.graph u w),
      (p.edges.filterMap fun e ↦ (D.labelE e).getBool).map BDDLabel.bool =
        p.edges.map D.labelE := by
    intro u w p
    induction p with
    | nil _ => rfl
    | cons e _ _ _ ih =>
      obtain ⟨b, hb⟩ := hD.edge_label e
      simp only [DirGraph.Walk.edges, List.filterMap_cons, hb, BDDLabel.getBool, List.map_cons]
      exact congrArg (BDDLabel.bool b :: ·) ih
  have hinj : Function.Injective encode := by
    intro v₁ v₂ heq
    have hval : ((hcode v₁).choose.edges.filterMap fun e ↦ (D.labelE e).getBool) =
        ((hcode v₂).choose.edges.filterMap fun e ↦ (D.labelE e).getBool) :=
      congrArg Subtype.val heq
    have hlab : (hcode v₁).choose.edges.map D.labelE = (hcode v₂).choose.edges.map D.labelE := by
      rw [← hmap_eq (hcode v₁).choose, ← hmap_eq (hcode v₂).choose, hval]
    exact hD.walk_target_unique_of_edgeLabels (hcode v₁).choose (hcode v₂).choose hlab
  have hfinCode : Finite PathCode := by
    let emb : PathCode → (Fin (Nat.card X) → Option Bool) := fun ⟨l, _⟩ i ↦ l[i.1]?
    have hemb : Function.Injective emb := by
      rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
      apply Subtype.ext
      refine List.ext_getElem? fun n ↦ ?_
      by_cases hn : n < Nat.card X
      · exact congrFun heq ⟨n, hn⟩
      · have h1 : l₁.length ≤ n := hl₁.trans (Nat.le_of_not_lt hn)
        have h2 : l₂.length ≤ n := hl₂.trans (Nat.le_of_not_lt hn)
        rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    exact Finite.of_injective emb hemb
  exact Finite.of_injective encode hinj

/-- Every BDD over a finite variable set has finitely many edges. -/
theorem finite_edges [Finite X] (hD : IsBDD D) : Finite D.graph.E := by
  let _ : Finite D.graph.V := hD.finite_vertices
  let emb : D.graph.E → D.graph.V × Bool := fun e ↦
    (D.graph.src e, (hD.edge_label e).choose)
  have hinj : Function.Injective emb := by
    intro e₁ e₂ heq
    have hsrc : D.graph.src e₁ = D.graph.src e₂ := congrArg Prod.fst heq
    have hb : (hD.edge_label e₁).choose = (hD.edge_label e₂).choose := congrArg Prod.snd heq
    have hlab₁ : D.labelE e₁ = .bool (hD.edge_label e₁).choose := (hD.edge_label e₁).choose_spec
    have hlab₂ : D.labelE e₂ = .bool (hD.edge_label e₁).choose :=
      hb ▸ (hD.edge_label e₂).choose_spec
    exact (hD.internal_out (D.graph.src e₁) ⟨e₁, rfl⟩ _).unique
      ⟨rfl, hlab₁⟩ ⟨hsrc.symm, hlab₂⟩
  exact Finite.of_injective emb hinj

/-- The depth (maximum outgoing walk length) of a vertex `u` in a BDD. -/
noncomputable def depth (D : LabeledGraph.{u, u} (BDDLabel X)) (u : D.graph.V) : ℕ :=
  sSup { n : ℕ | ∃ (w : D.graph.V) (p : DirGraph.Walk D.graph u w), p.length = n }

/-- The set of walk lengths starting from `u` is bounded above by `Nat.card X`. -/
theorem depth_bddAbove [Finite X] (hD : IsBDD D) (u : D.graph.V) :
    BddAbove { n : ℕ | ∃ (w : D.graph.V) (p : DirGraph.Walk D.graph u w), p.length = n } :=
  ⟨Nat.card X, by rintro n ⟨w, p, rfl⟩; exact hD.walk_length_le p⟩

/-- Along any edge `e : u → v`, the depth strictly decreases: `depth v < depth u`. -/
theorem depth_lt_of_edge [Finite X] (hD : IsBDD D) {u v : D.graph.V} (e : D.graph.E)
    (hs : D.graph.src e = u) (ht : D.graph.tgt e = v) :
    depth D v < depth D u := by
  have hne :
      ({ n : ℕ | ∃ (w : D.graph.V) (p : DirGraph.Walk D.graph v w), p.length = n }).Nonempty :=
    ⟨0, v, .nil v, rfl⟩
  have hmem : depth D v ∈
      { n : ℕ | ∃ (w : D.graph.V) (p : DirGraph.Walk D.graph v w), p.length = n } :=
    Nat.sSup_mem hne (hD.depth_bddAbove v)
  obtain ⟨w, p, hp⟩ := hmem
  have hle : depth D v + 1 ≤ depth D u := by
    refine le_csSup (hD.depth_bddAbove u) ?_
    exact ⟨w, DirGraph.Walk.cons e hs ht p, by simp only [DirGraph.Walk.length, hp]⟩
  omega

/-- If two vertices `u, v` root isomorphic subgraphs and `e₁` is the `b`-edge out of `u` and
`e₂` is the `b`-edge out of `v`, then their targets also root isomorphic subgraphs. -/
theorem hasIsoSubgraph_child (hD : IsBDD D) {u v : D.graph.V} (hiso : HasIsoSubgraph D u v)
    {b : Bool} {e₁ e₂ : D.graph.E}
    (hs₁ : D.graph.src e₁ = u) (hl₁ : D.labelE e₁ = .bool b)
    (hs₂ : D.graph.src e₂ = v) (hl₂ : D.labelE e₂ = .bool b) :
    HasIsoSubgraph D (D.graph.tgt e₁) (D.graph.tgt e₂) := by
  rcases hiso with ⟨e, hroot⟩
  obtain ⟨hVbi, hEbi, hlabV, hlabE⟩ := (LabeledGraph.isIso_iff e.hom).mp inferInstance
  let e₁Sub : (D.rootedSubgraph u).graph.E := ⟨e₁, ⟨hs₁.symm ▸ .nil u⟩⟩
  let e₁Img : (D.rootedSubgraph v).graph.E := e.hom.toHom.toE e₁Sub
  have he₁Img_src : D.graph.src e₁Img.1 = v := by
    have h := e.hom.toHom.map_src e₁Sub
    have hsrcSub : (D.rootedSubgraph u).graph.src e₁Sub = ⟨u, ⟨.nil u⟩⟩ := Subtype.ext hs₁
    rw [hsrcSub, hroot] at h
    exact (congrArg Subtype.val h).symm
  have he₁Img_lab : D.labelE e₁Img.1 = .bool b := by
    have h := hlabE e₁Sub
    exact h.symm.trans hl₁
  have he₁Img_eq : e₁Img.1 = e₂ :=
    (hD.internal_out v ⟨e₂, hs₂⟩ b).unique ⟨he₁Img_src, he₁Img_lab⟩ ⟨hs₂, hl₂⟩
  have hchild_map : e.hom.toHom.toV ⟨D.graph.tgt e₁, ⟨.cons e₁ hs₁ rfl (.nil _)⟩⟩ =
      ⟨D.graph.tgt e₂, ⟨.cons e₂ hs₂ rfl (.nil _)⟩⟩ := by
    have h := e.hom.toHom.map_tgt e₁Sub
    have htgtSub : (D.rootedSubgraph u).graph.tgt e₁Sub =
        ⟨D.graph.tgt e₁, ⟨.cons e₁ hs₁ rfl (.nil _)⟩⟩ := Subtype.ext rfl
    rw [htgtSub] at h
    exact Subtype.ext ((congrArg Subtype.val h).trans (congrArg D.graph.tgt he₁Img_eq))
  have hinv_root : e.inv.toHom.toV ⟨v, ⟨.nil v⟩⟩ = ⟨u, ⟨.nil u⟩⟩ := by
    rw [← hroot]
    exact congrFun (congrArg (fun f : D.rootedSubgraph u ⟶ D.rootedSubgraph u ↦ f.toHom.toV)
      e.hom_inv_id) _
  have hinv_child : e.inv.toHom.toV ⟨D.graph.tgt e₂, ⟨.cons e₂ hs₂ rfl (.nil _)⟩⟩ =
      ⟨D.graph.tgt e₁, ⟨.cons e₁ hs₁ rfl (.nil _)⟩⟩ := by
    rw [← hchild_map]
    exact congrFun (congrArg (fun f : D.rootedSubgraph u ⟶ D.rootedSubgraph u ↦ f.toHom.toV)
      e.hom_inv_id) _
  -- Clean direct walk transport along `e.hom` and `e.inv`:
  have transportV : ∀ (g : D.rootedSubgraph u ⟶ D.rootedSubgraph v)
      {a b : D.graph.V} (ha : Nonempty (DirGraph.Walk D.graph u a))
      (p : DirGraph.Walk D.graph a b),
      DirGraph.Walk D.graph (g.toHom.toV ⟨a, ha⟩).1
        (g.toHom.toV ⟨b, ha.map fun q ↦ q.append p⟩).1 := by
    intro g a b ha p
    induction p with
    | nil _ => exact .nil _
    | @cons x y z f hfs hft q ih =>
      let fSub : (D.rootedSubgraph u).graph.E := ⟨f, hfs.symm ▸ ha⟩
      have hsrc' : D.graph.src (g.toHom.toE fSub).1 = (g.toHom.toV ⟨x, ha⟩).1 := by
        have h := g.toHom.map_src fSub
        have hs' : (D.rootedSubgraph u).graph.src fSub = ⟨x, ha⟩ := Subtype.ext hfs
        rw [hs'] at h
        exact (congrArg Subtype.val h).symm
      have htgt' : D.graph.tgt (g.toHom.toE fSub).1 =
          (g.toHom.toV ⟨y, ha.map fun r ↦ r.snoc f hfs hft⟩).1 := by
        have h := g.toHom.map_tgt fSub
        have ht' : (D.rootedSubgraph u).graph.tgt fSub =
            ⟨y, ha.map fun r ↦ r.snoc f hfs hft⟩ := Subtype.ext hft
        rw [ht'] at h
        exact (congrArg Subtype.val h).symm
      exact .cons (g.toHom.toE fSub).1 hsrc' htgt' (ih (ha.map fun r ↦ r.snoc f hfs hft))
  have transportVInv : ∀ (g : D.rootedSubgraph v ⟶ D.rootedSubgraph u)
      {a b : D.graph.V} (ha : Nonempty (DirGraph.Walk D.graph v a))
      (p : DirGraph.Walk D.graph a b),
      DirGraph.Walk D.graph (g.toHom.toV ⟨a, ha⟩).1
        (g.toHom.toV ⟨b, ha.map fun q ↦ q.append p⟩).1 := by
    intro g a b ha p
    induction p with
    | nil _ => exact .nil _
    | @cons x y z f hfs hft q ih =>
      let fSub : (D.rootedSubgraph v).graph.E := ⟨f, hfs.symm ▸ ha⟩
      have hsrc' : D.graph.src (g.toHom.toE fSub).1 = (g.toHom.toV ⟨x, ha⟩).1 := by
        have h := g.toHom.map_src fSub
        have hs' : (D.rootedSubgraph v).graph.src fSub = ⟨x, ha⟩ := Subtype.ext hfs
        rw [hs'] at h
        exact (congrArg Subtype.val h).symm
      have htgt' : D.graph.tgt (g.toHom.toE fSub).1 =
          (g.toHom.toV ⟨y, ha.map fun r ↦ r.snoc f hfs hft⟩).1 := by
        have h := g.toHom.map_tgt fSub
        have ht' : (D.rootedSubgraph v).graph.tgt fSub =
            ⟨y, ha.map fun r ↦ r.snoc f hfs hft⟩ := Subtype.ext hft
        rw [ht'] at h
        exact (congrArg Subtype.val h).symm
      exact .cons (g.toHom.toE fSub).1 hsrc' htgt' (ih (ha.map fun r ↦ r.snoc f hfs hft))
  let toV : (D.rootedSubgraph (D.graph.tgt e₁)).graph.V →
      (D.rootedSubgraph (D.graph.tgt e₂)).graph.V := fun ⟨w, hw⟩ ↦
    ⟨(e.hom.toHom.toV ⟨w, hw.map fun p ↦ .cons e₁ hs₁ rfl p⟩).1,
      hw.map fun p ↦ by
        have htr := transportV e.hom ⟨.cons e₁ hs₁ rfl (.nil _)⟩ p
        rw [congrArg Subtype.val hchild_map] at htr
        exact htr⟩
  let invV : (D.rootedSubgraph (D.graph.tgt e₂)).graph.V →
      (D.rootedSubgraph (D.graph.tgt e₁)).graph.V := fun ⟨w, hw⟩ ↦
    ⟨(e.inv.toHom.toV ⟨w, hw.map fun p ↦ .cons e₂ hs₂ rfl p⟩).1,
      hw.map fun p ↦ by
        have htr := transportVInv e.inv ⟨.cons e₂ hs₂ rfl (.nil _)⟩ p
        rw [congrArg Subtype.val hinv_child] at htr
        exact htr⟩
  let toE : (D.rootedSubgraph (D.graph.tgt e₁)).graph.E →
      (D.rootedSubgraph (D.graph.tgt e₂)).graph.E := fun ⟨f, hf⟩ ↦
    ⟨(e.hom.toHom.toE ⟨f, hf.map fun p ↦ .cons e₁ hs₁ rfl p⟩).1,
      hf.map fun p ↦ by
        have htr := transportV e.hom ⟨.cons e₁ hs₁ rfl (.nil _)⟩ p
        rw [congrArg Subtype.val hchild_map] at htr
        have hms : (e.hom.toHom.toV ⟨D.graph.src f, ⟨.cons e₁ hs₁ rfl p⟩⟩).1 =
            D.graph.src (e.hom.toHom.toE ⟨f, ⟨.cons e₁ hs₁ rfl p⟩⟩).1 :=
          congrArg Subtype.val (e.hom.toHom.map_src ⟨f, ⟨.cons e₁ hs₁ rfl p⟩⟩)
        rw [← hms]
        exact htr⟩
  let invE : (D.rootedSubgraph (D.graph.tgt e₂)).graph.E →
      (D.rootedSubgraph (D.graph.tgt e₁)).graph.E := fun ⟨f, hf⟩ ↦
    ⟨(e.inv.toHom.toE ⟨f, hf.map fun p ↦ .cons e₂ hs₂ rfl p⟩).1,
      hf.map fun p ↦ by
        have htr := transportVInv e.inv ⟨.cons e₂ hs₂ rfl (.nil _)⟩ p
        rw [congrArg Subtype.val hinv_child] at htr
        have hms : (e.inv.toHom.toV ⟨D.graph.src f, ⟨.cons e₂ hs₂ rfl p⟩⟩).1 =
            D.graph.src (e.inv.toHom.toE ⟨f, ⟨.cons e₂ hs₂ rfl p⟩⟩).1 :=
          congrArg Subtype.val (e.inv.toHom.map_src ⟨f, ⟨.cons e₂ hs₂ rfl p⟩⟩)
        rw [← hms]
        exact htr⟩
  let eV : (D.rootedSubgraph (D.graph.tgt e₁)).graph.V ≃
      (D.rootedSubgraph (D.graph.tgt e₂)).graph.V :=
    { toFun := toV
      invFun := invV
      left_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext
        have h := congrFun
          (congrArg (fun f : D.rootedSubgraph u ⟶ D.rootedSubgraph u ↦ f.toHom.toV) e.hom_inv_id)
          ⟨w, hw.map fun p ↦ .cons e₁ hs₁ rfl p⟩
        have hv := congrArg Subtype.val h
        exact hv
      right_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext
        have h := congrFun
          (congrArg (fun f : D.rootedSubgraph v ⟶ D.rootedSubgraph v ↦ f.toHom.toV) e.inv_hom_id)
          ⟨w, hw.map fun p ↦ .cons e₂ hs₂ rfl p⟩
        have hv := congrArg Subtype.val h
        exact hv }
  let eE : (D.rootedSubgraph (D.graph.tgt e₁)).graph.E ≃
      (D.rootedSubgraph (D.graph.tgt e₂)).graph.E :=
    { toFun := toE
      invFun := invE
      left_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext
        have h := congrFun
          (congrArg (fun g : D.rootedSubgraph u ⟶ D.rootedSubgraph u ↦ g.toHom.toE) e.hom_inv_id)
          ⟨f, hf.map fun p ↦ .cons e₁ hs₁ rfl p⟩
        have hv := congrArg Subtype.val h
        exact hv
      right_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext
        have h := congrFun
          (congrArg (fun g : D.rootedSubgraph v ⟶ D.rootedSubgraph v ↦ g.toHom.toE) e.inv_hom_id)
          ⟨f, hf.map fun p ↦ .cons e₂ hs₂ rfl p⟩
        have hv := congrArg Subtype.val h
        exact hv }
  have hsrc_iso : ∀ x : (D.rootedSubgraph (D.graph.tgt e₁)).graph.E,
      eV ((D.rootedSubgraph (D.graph.tgt e₁)).graph.src x) =
        (D.rootedSubgraph (D.graph.tgt e₂)).graph.src (eE x) := by
    intro x
    apply Subtype.ext
    have h := congrArg Subtype.val
      (e.hom.toHom.map_src ⟨x.1, x.2.map fun p ↦ .cons e₁ hs₁ rfl p⟩)
    exact h
  have htgt_iso : ∀ x : (D.rootedSubgraph (D.graph.tgt e₁)).graph.E,
      eV ((D.rootedSubgraph (D.graph.tgt e₁)).graph.tgt x) =
        (D.rootedSubgraph (D.graph.tgt e₂)).graph.tgt (eE x) := by
    intro x
    apply Subtype.ext
    have h := congrArg Subtype.val
      (e.hom.toHom.map_tgt ⟨x.1, x.2.map fun p ↦ .cons e₁ hs₁ rfl p⟩)
    exact h
  have hlabV_iso : ∀ x : (D.rootedSubgraph (D.graph.tgt e₁)).graph.V,
      (D.rootedSubgraph (D.graph.tgt e₁)).labelV x =
        (D.rootedSubgraph (D.graph.tgt e₂)).labelV (eV x) :=
    fun x ↦ hlabV ⟨x.1, x.2.map fun p ↦ .cons e₁ hs₁ rfl p⟩
  have hlabE_iso : ∀ x : (D.rootedSubgraph (D.graph.tgt e₁)).graph.E,
      (D.rootedSubgraph (D.graph.tgt e₁)).labelE x =
        (D.rootedSubgraph (D.graph.tgt e₂)).labelE (eE x) :=
    fun x ↦ hlabE ⟨x.1, x.2.map fun p ↦ .cons e₁ hs₁ rfl p⟩
  refine ⟨LabeledGraph.isoOfEquiv eV eE hsrc_iso htgt_iso hlabV_iso hlabE_iso, ?_⟩
  refine (LabeledGraph.isoOfEquiv_hom_toV eV eE hsrc_iso htgt_iso hlabV_iso hlabE_iso _).trans ?_
  apply Subtype.ext
  have h := congrArg Subtype.val hchild_map
  exact h

/-- `IsBDD` is preserved under isomorphism in `Graph^{(L_BDD, ≤)}`. -/
theorem of_iso {D₁ D₂ : LabeledGraph.{u, u} (BDDLabel X)} (e : D₁ ≅ D₂) (h₁ : IsBDD D₁) :
    IsBDD D₂ := by
  obtain ⟨hVbi, hEbi, hlabV, hlabE⟩ := (LabeledGraph.isIso_iff e.hom).mp inferInstance
  have hinvV : ∀ v, e.hom.toHom.toV (e.inv.toHom.toV v) = v := fun v ↦ by
    have h := congrFun (congrArg (fun f : D₂ ⟶ D₂ ↦ f.toHom.toV) e.inv_hom_id) v
    exact h
  have hhomV : ∀ v, e.inv.toHom.toV (e.hom.toHom.toV v) = v := fun v ↦ by
    have h := congrFun (congrArg (fun f : D₁ ⟶ D₁ ↦ f.toHom.toV) e.hom_inv_id) v
    exact h
  have hinvE : ∀ x, e.hom.toHom.toE (e.inv.toHom.toE x) = x := fun x ↦ by
    have h := congrFun (congrArg (fun f : D₂ ⟶ D₂ ↦ f.toHom.toE) e.inv_hom_id) x
    exact h
  have hroot_iff : ∀ v : D₁.graph.V, IsRoot D₂ (e.hom.toHom.toV v) ↔ IsRoot D₁ v := by
    intro v
    constructor
    · intro hr x hx
      refine hr (e.hom.toHom.toE x) ?_
      rw [← e.hom.toHom.map_tgt, hx]
    · intro hr y hy
      refine hr (e.inv.toHom.toE y) ?_
      have h1 : D₁.graph.tgt (e.inv.toHom.toE y) = e.inv.toHom.toV (D₂.graph.tgt y) :=
        (e.inv.toHom.map_tgt y).symm
      rw [h1, hy, hhomV]
  have hleaf_iff : ∀ v : D₁.graph.V, IsLeaf D₂ (e.hom.toHom.toV v) ↔ IsLeaf D₁ v := by
    intro v
    constructor
    · intro hl x hx
      refine hl (e.hom.toHom.toE x) ?_
      rw [← e.hom.toHom.map_src, hx]
    · intro hl y hy
      refine hl (e.inv.toHom.toE y) ?_
      have h1 : D₁.graph.src (e.inv.toHom.toE y) = e.inv.toHom.toV (D₂.graph.src y) :=
        (e.inv.toHom.map_src y).symm
      rw [h1, hy, hhomV]
  have hint_iff : ∀ v : D₁.graph.V, IsInternal D₂ (e.hom.toHom.toV v) ↔ IsInternal D₁ v := by
    intro v
    rw [← not_isLeaf_iff_isInternal, ← not_isLeaf_iff_isInternal, hleaf_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hru⟩ := h₁.unique_root
    refine ⟨e.hom.toHom.toV r, (hroot_iff r).mpr hr, fun y hy ↦ ?_⟩
    obtain ⟨v, rfl⟩ := hVbi.2 y
    exact congrArg e.hom.toHom.toV (hru v ((hroot_iff v).mp hy))
  · intro y hy
    obtain ⟨v, rfl⟩ := hVbi.2 y
    obtain ⟨b, hb⟩ := h₁.leaf_label v ((hleaf_iff v).mp hy)
    exact ⟨b, (hlabV v).symm.trans hb⟩
  · intro y
    obtain ⟨x, rfl⟩ := hEbi.2 y
    obtain ⟨b, hb⟩ := h₁.edge_label x
    exact ⟨b, (hlabE x).symm.trans hb⟩
  · intro y hy
    obtain ⟨v, rfl⟩ := hVbi.2 y
    obtain ⟨x, hx⟩ := h₁.internal_label v ((hint_iff v).mp hy)
    exact ⟨x, (hlabV v).symm.trans hx⟩
  · intro y hy b
    obtain ⟨v, rfl⟩ := hVbi.2 y
    obtain ⟨x, ⟨hxs, hxl⟩, hxu⟩ := h₁.internal_out v ((hint_iff v).mp hy) b
    refine ⟨e.hom.toHom.toE x, ⟨by rw [← e.hom.toHom.map_src, hxs], (hlabE x).symm.trans hxl⟩,
      fun y' ⟨hy's, hy'l⟩ ↦ ?_⟩
    obtain ⟨x', rfl⟩ := hEbi.2 y'
    have hx's : D₁.graph.src x' = v := hVbi.1 (by rw [e.hom.toHom.map_src, hy's])
    have hx'l : D₁.labelE x' = .bool b := (hlabE x').trans hy'l
    exact congrArg e.hom.toHom.toE (hxu x' ⟨hx's, hx'l⟩)
  · intro u v p
    have hvars : walkVarLabels D₂ p = walkVarLabels D₁ (p.map e.inv.toHom) := by
      induction p with
      | nil w =>
        simp only [walkVarLabels, DirGraph.Walk.map, DirGraph.Walk.vertices, List.filterMap_cons,
          List.filterMap_nil]
        have hlv : D₁.labelV (e.inv.toHom.toV w) = D₂.labelV w := by
          have h := hlabV (e.inv.toHom.toV w)
          rw [hinvV] at h
          exact h
        rw [hlv]
      | @cons a b c f hs ht q ih =>
        simp only [walkVarLabels, DirGraph.Walk.map, DirGraph.Walk.vertices, List.filterMap_cons]
        have hlv : D₁.labelV (e.inv.toHom.toV a) = D₂.labelV a := by
          have h := hlabV (e.inv.toHom.toV a)
          rw [hinvV] at h
          exact h
        rw [hlv]
        cases (D₂.labelV a).getVar with
        | none => exact ih
        | some x => exact congrArg (x :: ·) ih
    rw [hvars]
    exact h₁.nodup_vars (p.map e.inv.toHom)

end IsBDD

end BDDDefinition

end Papers.arxiv_2301_12912
