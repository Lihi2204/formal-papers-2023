module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchita Goyal, Rekha Santhanam,
   "Cofibration category structures on the category of graphs", arXiv:2301.13587,
   https://arxiv.org/abs/2301.13587. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Category of Finite Undirected Graphs (Allowing Loops)

This module formalizes the category `\mathcal{G}` of finite undirected graphs without multiple
edges (allowing self-loops) and edge-preserving vertex maps from Section 2 of Goyal and Santhanam
(`arXiv:2301.13587`), built directly on `Digraph` and `Digraph.IsSymmetric`.

## Main declarations

- `FinSymGraph`: bundled finite symmetric digraph (undirected graph allowing loops), with
  `CategoryTheory.Category FinSymGraph` where morphisms are `Digraph.Hom G.graph H.graph`.
- `FinSymGraph.IsSimple`, `FinSymGraph.IsLoopedAt`: loopless (simple) graphs and looped vertices.
- `FinSymGraph.IsInducedEmbedding`: injective edge-preserving and edge-reflecting morphisms.
- `FinSymGraph.emptyGraph`, `FinSymGraph.isInitialEmptyGraph`: initial empty graph.
- `FinSymGraph.loopPoint`, `FinSymGraph.isTerminalLoopPoint`: terminal looped vertex.
- `FinSymGraph.prod`: categorical product `G \times H`.
- `FinSymGraph.sum`: disjoint union (coproduct) `G \oplus H`.
- `FinSymGraph.quotient`: quotient graph by an equivalence relation on vertices, including
  `FinSymGraph.quotientByImage` (`G / f(A)`).
- `FinSymGraph.pushout`, `FinSymGraph.isPushout_pushout`: explicit pushouts in `FinSymGraph`.
- `FinSymGraph.intervalGraph`, `FinSymGraph.cycleGraph`, `FinSymGraph.completeGraph`,
  `FinSymGraph.discreteGraph`: standard finite graph families `I_n`, `C_n`, `K_n`, `\overline{K_n}`.

## Source correspondence

- `main.tex`:
  - Section 2 (`Preliminaries`): `FinSymGraph`, `FinSymGraph.IsSimple`, `FinSymGraph.IsLoopedAt`,
    `FinSymGraph.prod`, `FinSymGraph.intervalGraph`.
  - Section 3 (`Non existence of cofibration category structure on`
    `(\mathcal{G}, \mathcal{W}_\times)`): `FinSymGraph.emptyGraph`,
    `FinSymGraph.isInitialEmptyGraph`, `FinSymGraph.quotientByImage`, `FinSymGraph.pushout`,
    `FinSymGraph.isPushout_pushout`.
-/

public section

namespace Papers.arxiv_2301_13587

open CategoryTheory CategoryTheory.Limits

/-- A finite undirected graph without multiple edges (allowing self-loops), represented as a
symmetric `Digraph` on a finite vertex type. -/
structure FinSymGraph where
  /-- The underlying vertex type. -/
  V : Type
  /-- Finiteness witness for the vertex type. -/
  [fintypeV : Fintype V]
  /-- The symmetric adjacency relation (allowing loops `graph.Adj v v`). -/
  graph : Digraph V
  /-- Symmetry of the adjacency relation. -/
  symm : graph.IsSymmetric

/-- Scoped `Fintype` instance on the vertex type of a `FinSymGraph`. -/
scoped instance instFintypeV (G : FinSymGraph) : Fintype G.V := G.fintypeV

namespace FinSymGraph

/-- Construct a `FinSymGraph` from a symmetric relation on a finite type. -/
@[expose] def ofRel {V : Type} [Fintype V] (r : V → V → Prop) (hs : ∀ ⦃u v⦄, r u v → r v u) :
    FinSymGraph where
  V := V
  graph := ⟨r⟩
  symm := hs

/-- Adjacency in `G : FinSymGraph`. -/
abbrev Adj (G : FinSymGraph) (u v : G.V) : Prop := G.graph.Adj u v

/-- Symmetry of adjacency in `G : FinSymGraph`. -/
theorem adj_symm (G : FinSymGraph) {u v : G.V} (h : G.Adj u v) : G.Adj v u :=
  G.symm h

/-- Symmetry equivalence of adjacency in `G : FinSymGraph`. -/
theorem adj_comm (G : FinSymGraph) (u v : G.V) : G.Adj u v ↔ G.Adj v u :=
  ⟨fun h ↦ G.symm h, fun h ↦ G.symm h⟩

/-- A vertex `v` of `G` is looped if `v` is adjacent to itself. -/
@[expose] def IsLoopedAt (G : FinSymGraph) (v : G.V) : Prop := G.Adj v v

/-- Definitional unfolding of `IsLoopedAt`. -/
lemma isLoopedAt_def (G : FinSymGraph) (v : G.V) : G.IsLoopedAt v = G.Adj v v := rfl

/-- A graph in `FinSymGraph` is simple if it has no loops (`Digraph.IsLoopless`). -/
@[expose] def IsSimple (G : FinSymGraph) : Prop := G.graph.IsLoopless

/-- Definitional unfolding of `IsSimple`. -/
lemma isSimple_def (G : FinSymGraph) : G.IsSimple = G.graph.IsLoopless := rfl

/-- Characterization of `IsSimple` via `IsLoopedAt`. -/
@[simp] theorem isSimple_iff_not_isLoopedAt (G : FinSymGraph) :
    G.IsSimple ↔ ∀ v : G.V, ¬ G.IsLoopedAt v := by rfl

instance : Category FinSymGraph where
  Hom G H := Digraph.Hom G.graph H.graph
  id G := RelHom.id G.graph.Adj
  comp f g := RelHom.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Coerce morphisms `G ⟶ H` in `FinSymGraph` to vertex functions `G.V → H.V`. -/
scoped instance instCoeFunHom {G H : FinSymGraph} : CoeFun (G ⟶ H) fun _ ↦ G.V → H.V :=
  ⟨fun f ↦ f.toFun⟩

/-- Extensionality for morphisms in `FinSymGraph`. -/
@[ext] theorem hom_ext {G H : FinSymGraph} {f g : G ⟶ H} (h : ∀ v : G.V, f v = g v) : f = g :=
  RelHom.ext h

/-- Evaluation of the identity morphism in `FinSymGraph`. -/
@[simp] theorem id_apply (G : FinSymGraph) (v : G.V) : (𝟙 G : G ⟶ G) v = v := rfl

/-- Evaluation of morphism composition in `FinSymGraph`. -/
@[simp] theorem comp_apply {G H K : FinSymGraph} (f : G ⟶ H) (g : H ⟶ K) (v : G.V) :
    (f ≫ g) v = g (f v) := rfl

/-- Edge preservation for morphisms in `FinSymGraph`. -/
theorem map_adj {G H : FinSymGraph} (f : G ⟶ H) {u v : G.V} (h : G.Adj u v) :
    H.Adj (f u) (f v) :=
  f.map_rel h

/-- An isomorphism in `FinSymGraph` yields a `Digraph.Iso`. -/
@[expose] def isoToDigraphIso {G H : FinSymGraph} (e : G ≅ H) : G.graph.Iso H.graph where
  toFun := e.hom
  invFun := e.inv
  left_inv v := congrArg (fun k : G ⟶ G ↦ k v) e.hom_inv_id
  right_inv w := congrArg (fun k : H ⟶ H ↦ k w) e.inv_hom_id
  map_rel_iff' {u v} :=
    ⟨fun h ↦ by
      change H.Adj (e.hom u) (e.hom v) at h
      have h' := map_adj e.inv h
      have hu : e.inv (e.hom u) = u := congrArg (fun k : G ⟶ G ↦ k u) e.hom_inv_id
      have hv : e.inv (e.hom v) = v := congrArg (fun k : G ⟶ G ↦ k v) e.hom_inv_id
      rwa [hu, hv] at h',
     fun h ↦ map_adj e.hom h⟩

/-- A `Digraph.Iso` between underlying graphs induces an isomorphism in `FinSymGraph`. -/
@[expose] def digraphIsoToIso {G H : FinSymGraph} (e : G.graph.Iso H.graph) : G ≅ H where
  hom := ⟨e.toFun, fun h ↦ e.map_rel_iff.mpr h⟩
  inv := ⟨e.invFun, fun {a b} h ↦ by
    apply e.map_rel_iff.mp
    change H.Adj (e.toFun (e.invFun a)) (e.toFun (e.invFun b))
    rw [e.right_inv a, e.right_inv b]
    exact h⟩
  hom_inv_id := hom_ext fun v ↦ e.symm_apply_apply v
  inv_hom_id := hom_ext fun w ↦ e.apply_symm_apply w

/-- Nonempty isomorphism in `FinSymGraph` is equivalent to nonempty `Digraph.Iso`. -/
theorem nonempty_iso_iff_nonempty_digraphIso (G H : FinSymGraph) :
    Nonempty (G ≅ H) ↔ Nonempty (G.graph.Iso H.graph) :=
  ⟨fun ⟨e⟩ ↦ ⟨isoToDigraphIso e⟩, fun ⟨e⟩ ↦ ⟨digraphIsoToIso e⟩⟩

/-- Isomorphisms preserve and reflect `IsSimple`. -/
theorem isSimple_iff_of_iso {G H : FinSymGraph} (e : G ≅ H) : G.IsSimple ↔ H.IsSimple :=
  (isoToDigraphIso e).isLoopless_iff

/-- If there is a morphism from a non-simple graph `G` to `H`, then `H` is not simple. -/
theorem not_isSimple_of_hom {G H : FinSymGraph} (f : G ⟶ H) (hG : ¬ G.IsSimple) : ¬ H.IsSimple := by
  intro hH
  apply hG
  intro v hv
  exact hH (f v) (map_adj f hv)

/-- A morphism `f : G ⟶ H` is an induced inclusion (embedding) if it is injective and reflects
adjacency (`G.Adj u v ↔ H.Adj (f u) (f v)`). -/
@[expose] def IsInducedEmbedding {G H : FinSymGraph} (f : G ⟶ H) : Prop :=
  Function.Injective f ∧ ∀ ⦃u v : G.V⦄, H.Adj (f u) (f v) → G.Adj u v

/-- Definitional unfolding of `IsInducedEmbedding`. -/
lemma isInducedEmbedding_def {G H : FinSymGraph} (f : G ⟶ H) :
    IsInducedEmbedding f =
      (Function.Injective f ∧ ∀ ⦃u v : G.V⦄, H.Adj (f u) (f v) → G.Adj u v) := rfl

/-- Characterization of `IsInducedEmbedding`. -/
theorem isInducedEmbedding_iff {G H : FinSymGraph} (f : G ⟶ H) :
    IsInducedEmbedding f ↔
      Function.Injective f ∧ ∀ ⦃u v : G.V⦄, H.Adj (f u) (f v) → G.Adj u v :=
  Iff.rfl

/-- Identity morphisms are induced embeddings. -/
theorem isInducedEmbedding_id (G : FinSymGraph) : IsInducedEmbedding (𝟙 G) :=
  ⟨Function.injective_id, fun _ _ h ↦ h⟩

/-- Composition of induced embeddings is an induced embedding. -/
theorem IsInducedEmbedding.comp {G H K : FinSymGraph} {f : G ⟶ H} {g : H ⟶ K}
    (hf : IsInducedEmbedding f) (hg : IsInducedEmbedding g) : IsInducedEmbedding (f ≫ g) :=
  ⟨hg.1.comp hf.1, fun _ _ h ↦ hf.2 (hg.2 h)⟩

/-- If `f ≫ g` is an induced embedding, then `f` is an induced embedding. -/
theorem isInducedEmbedding_of_comp {G H K : FinSymGraph} {f : G ⟶ H} {g : H ⟶ K}
    (hfg : IsInducedEmbedding (f ≫ g)) : IsInducedEmbedding f :=
  ⟨Function.Injective.of_comp hfg.1, fun _ _ h ↦ hfg.2 (map_adj g h)⟩

/-- Isomorphisms in `FinSymGraph` are induced embeddings. -/
theorem isInducedEmbedding_of_isIso {G H : FinSymGraph} (f : G ⟶ H) [IsIso f] :
    IsInducedEmbedding f := by
  have h1 : Function.Injective f := fun u v h ↦ by
    have hu : (asIso f).inv (f u) = u := congrArg (fun k : G ⟶ G ↦ k u) (asIso f).hom_inv_id
    have hv : (asIso f).inv (f v) = v := congrArg (fun k : G ⟶ G ↦ k v) (asIso f).hom_inv_id
    rw [← hu, ← hv, h]
  refine ⟨h1, fun {u v} h ↦ ?_⟩
  have h' := map_adj (asIso f).inv h
  have hu : (asIso f).inv (f u) = u := congrArg (fun k : G ⟶ G ↦ k u) (asIso f).hom_inv_id
  have hv : (asIso f).inv (f v) = v := congrArg (fun k : G ⟶ G ↦ k v) (asIso f).hom_inv_id
  rwa [hu, hv] at h'

/-- The induced subgraph of `G` on a vertex subset `S : Set G.V`. -/
@[expose] def induce (G : FinSymGraph) (S : Set G.V) [Fintype S] : FinSymGraph where
  V := S
  graph := G.graph.induce S
  symm := G.symm.induce S

/-- Adjacency in `G.induce S` coincides with adjacency in `G`. -/
@[simp] theorem induce_adj (G : FinSymGraph) (S : Set G.V) [Fintype S] (u v : S) :
    (G.induce S).Adj u v ↔ G.Adj u.1 v.1 :=
  Digraph.induce_adj

/-- Canonical induced inclusion morphism `G.induce S ⟶ G`. -/
@[expose] def induceHom (G : FinSymGraph) (S : Set G.V) [Fintype S] : G.induce S ⟶ G where
  toFun := Subtype.val
  map_rel' h := (induce_adj G S _ _).mp h

/-- Evaluation of `induceHom`. -/
@[simp] theorem induceHom_apply (G : FinSymGraph) (S : Set G.V) [Fintype S] (x : S) :
    G.induceHom S x = x.1 := rfl

/-- `induceHom` is an induced embedding. -/
theorem isInducedEmbedding_induceHom (G : FinSymGraph) (S : Set G.V) [Fintype S] :
    IsInducedEmbedding (induceHom G S) :=
  ⟨Subtype.val_injective, fun u v h ↦ (induce_adj G S u v).mpr h⟩

/-- The empty graph on `Empty`, which is initial in `FinSymGraph`. -/
@[expose] def emptyGraph : FinSymGraph where
  V := Empty
  graph := ⊥
  symm := Digraph.isSymmetric_bot

/-- `emptyGraph` is an initial object in `FinSymGraph`. -/
@[expose] def isInitialEmptyGraph : IsInitial emptyGraph :=
  IsInitial.ofUniqueHom
    (fun _G ↦ ⟨Empty.elim, fun {u} ↦ Empty.elim u⟩)
    (fun _ _ ↦ hom_ext fun u ↦ Empty.elim u)

/-- Any morphism into `emptyGraph` has an empty domain. -/
theorem isEmpty_of_hom_emptyGraph {_G : FinSymGraph} (f : _G ⟶ emptyGraph) : IsEmpty _G.V :=
  ⟨fun v ↦ Empty.elim (f v)⟩

/-- The single looped vertex `K_1^\circ`, which is terminal in `FinSymGraph`. -/
@[expose] def loopPoint : FinSymGraph where
  V := Unit
  graph := ⊤
  symm := Digraph.isSymmetric_top

/-- Every pair of vertices in `loopPoint` is adjacent. -/
@[simp] theorem loopPoint_adj (u v : loopPoint.V) : loopPoint.Adj u v := trivial

/-- `loopPoint` is a terminal object in `FinSymGraph`. -/
@[expose] def isTerminalLoopPoint : IsTerminal loopPoint :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨fun _ ↦ (), fun _ ↦ trivial⟩)
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)

/-- The categorical product `G \times H` of two finite symmetric graphs (Definition 2.2):
`(g, h) \sim (g', h')` iff `g \sim_G g'` and `h \sim_H h'`. -/
@[expose] def prod (G H : FinSymGraph) : FinSymGraph where
  V := G.V × H.V
  graph := ⟨fun p q ↦ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2⟩
  symm _ _ h := ⟨G.symm h.1, H.symm h.2⟩

/-- First projection out of `G.prod H`. -/
@[expose] def prodFst (G H : FinSymGraph) : G.prod H ⟶ G where
  toFun := Prod.fst
  map_rel' h := h.1

/-- Second projection out of `G.prod H`. -/
@[expose] def prodSnd (G H : FinSymGraph) : G.prod H ⟶ H where
  toFun := Prod.snd
  map_rel' h := h.2

/-- Pairing of two morphisms into `G.prod H`. -/
@[expose] def prodLift {X G H : FinSymGraph} (f : X ⟶ G) (g : X ⟶ H) : X ⟶ G.prod H where
  toFun x := (f x, g x)
  map_rel' h := ⟨map_adj f h, map_adj g h⟩

/-- Disjoint union `G \oplus H` (coproduct) of two finite symmetric graphs. -/
@[expose] def sum (G H : FinSymGraph) : FinSymGraph where
  V := G.V ⊕ H.V
  graph :=
    ⟨fun x y ↦ match x, y with
      | .inl g₁, .inl g₂ => G.Adj g₁ g₂
      | .inr h₁, .inr h₂ => H.Adj h₁ h₂
      | _, _ => False⟩
  symm x y h := by
    cases x <;> cases y <;> simp_all only
    · exact G.symm h
    · exact H.symm h

/-- Left coproduct injection `G ⟶ G.sum H`. -/
@[expose] def sumInl (G H : FinSymGraph) : G ⟶ G.sum H where
  toFun := Sum.inl
  map_rel' h := h

/-- Right coproduct injection `H ⟶ G.sum H`. -/
@[expose] def sumInr (G H : FinSymGraph) : H ⟶ G.sum H where
  toFun := Sum.inr
  map_rel' h := h

/-- Coproduct cotuple `[f, g] : G.sum H ⟶ K`. -/
@[expose] def sumDesc {G H K : FinSymGraph} (f : G ⟶ K) (g : H ⟶ K) : G.sum H ⟶ K where
  toFun x := Sum.elim (fun a ↦ f a) (fun b ↦ g b) x
  map_rel' {x y} h := by
    cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢
    · exact map_adj f h
    · exact False.elim h
    · exact False.elim h
    · exact map_adj g h

/-- Quotient of a finite symmetric graph `G` by a binary relation `r` on `G.V`:
vertices are `Quot r`, and `[x] \sim [y]` iff there exist `x' \sim_r x`, `y' \sim_r y` with
`G.Adj x' y'`. -/
@[expose] noncomputable def quotient (G : FinSymGraph) (r : G.V → G.V → Prop) : FinSymGraph where
  V := Quot r
  fintypeV := by
    classical
    exact Fintype.ofSurjective (Quot.mk r) Quot.exists_rep
  graph :=
    ⟨fun u v ↦ ∃ x y : G.V, Quot.mk r x = u ∧ Quot.mk r y = v ∧ G.Adj x y⟩
  symm _ _ := fun ⟨x, y, hx, hy, hadj⟩ ↦ ⟨y, x, hy, hx, G.symm hadj⟩

/-- Canonical projection `G ⟶ G.quotient r`. -/
@[expose] def quotientMk (G : FinSymGraph) (r : G.V → G.V → Prop) : G ⟶ G.quotient r where
  toFun := Quot.mk r
  map_rel' h := ⟨_, _, rfl, rfl, h⟩

/-- Universal property of `G.quotient r`: any morphism `f : G ⟶ H` constant on `r`-related pairs
descends to `G.quotient r ⟶ H`. -/
@[expose] def quotientLift {G H : FinSymGraph} (r : G.V → G.V → Prop) (f : G ⟶ H)
    (hr : ∀ ⦃a b : G.V⦄, r a b → f a = f b) : G.quotient r ⟶ H where
  toFun := Quot.lift (fun v ↦ f v) hr
  map_rel' := by
    rintro _ _ ⟨x, y, rfl, rfl, hadj⟩
    exact map_adj f hadj

/-- Quotient of `G` obtained by collapsing all vertices in the image of `f : A ⟶ G` to a single
vertex (Definition 3.4, denoted `G / f(A)`). -/
@[expose] noncomputable def quotientByImage {A G : FinSymGraph} (f : A ⟶ G) : FinSymGraph :=
  G.quotient fun x y ↦ (∃ a₁ : A.V, f a₁ = x) ∧ (∃ a₂ : A.V, f a₂ = y)

/-- Explicit pushout of a span `B \xleftarrow{f} A \xrightarrow{g} C` in `FinSymGraph`. -/
@[expose] noncomputable def pushout {A B C : FinSymGraph} (f : A ⟶ B) (g : A ⟶ C) :
    FinSymGraph :=
  (B.sum C).quotient fun x y ↦ ∃ a : A.V, x = .inl (f a) ∧ y = .inr (g a)

/-- Left leg `B ⟶ pushout f g` of the explicit pushout. -/
@[expose] noncomputable def pushoutInl {A B C : FinSymGraph} (f : A ⟶ B) (g : A ⟶ C) :
    B ⟶ pushout f g :=
  sumInl B C ≫ quotientMk (B.sum C) _

/-- Right leg `C ⟶ pushout f g` of the explicit pushout. -/
@[expose] noncomputable def pushoutInr {A B C : FinSymGraph} (f : A ⟶ B) (g : A ⟶ C) :
    C ⟶ pushout f g :=
  sumInr B C ≫ quotientMk (B.sum C) _

/-- Commutativity of the explicit pushout square. -/
theorem pushout_comm {A B C : FinSymGraph} (f : A ⟶ B) (g : A ⟶ C) :
    f ≫ pushoutInl f g = g ≫ pushoutInr f g :=
  hom_ext fun a ↦ Quot.sound ⟨a, rfl, rfl⟩

/-- The explicit pushout square is a categorical pushout in `FinSymGraph`. -/
theorem isPushout_pushout {A B C : FinSymGraph} (f : A ⟶ B) (g : A ⟶ C) :
    IsPushout f g (pushoutInl f g) (pushoutInr f g) where
  w := pushout_comm f g
  isColimit' := ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ quotientLift _ (sumDesc s.inl s.inr) fun _ _ ⟨a, hx, hy⟩ ↦ by
      subst hx hy
      exact congrArg (fun k : A ⟶ s.pt ↦ k a) s.condition)
    (fun _ ↦ hom_ext fun _ ↦ rfl)
    (fun _ ↦ hom_ext fun _ ↦ rfl)
    (fun s m hml hmr ↦ hom_ext fun v ↦ Quot.inductionOn v fun x ↦ by
      cases x with
      | inl b => exact congrArg (fun k : B ⟶ s.pt ↦ k b) hml
      | inr c => exact congrArg (fun k : C ⟶ s.pt ↦ k c) hmr)⟩

/-- Any pushout in `FinSymGraph` is isomorphic to `pushout f g`. -/
@[expose] noncomputable def isoPushoutOfIsPushout {A B C P : FinSymGraph} {f : A ⟶ B}
    {g : A ⟶ C} {inl : B ⟶ P} {inr : C ⟶ P} (hP : IsPushout f g inl inr) :
    pushout f g ≅ P :=
  IsColimit.coconePointUniqueUpToIso (isPushout_pushout f g).isColimit hP.isColimit

/-- The interval graph `I_n` on `Fin (n + 1)` with edges `|i - j| \le 1` (including loops). -/
@[expose] def intervalGraph (n : ℕ) : FinSymGraph where
  V := Fin (n + 1)
  graph := ⟨fun i j ↦ i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1⟩
  symm _ _ h := ⟨h.2, h.1⟩

/-- Adjacency characterization for `intervalGraph n`. -/
@[simp] theorem intervalGraph_adj (n : ℕ) (i j : (intervalGraph n).V) :
    (intervalGraph n).Adj i j ↔ i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1 :=
  Iff.rfl

/-- The simple cycle graph `C_n` on `Fin n` (for `n \ge 3`, edges `i - j \equiv \pm 1 \pmod n`). -/
@[expose] def cycleGraph (n : ℕ) (_hn : 3 ≤ n := by omega) : FinSymGraph where
  V := Fin n
  graph := ⟨fun i j ↦ (i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1⟩
  symm _ _ h := h.symm

/-- Adjacency characterization for `cycleGraph n`. -/
@[simp] theorem cycleGraph_adj (n : ℕ) (hn : 3 ≤ n) (i j : (cycleGraph n hn).V) :
    (cycleGraph n hn).Adj i j ↔ (i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1 :=
  Iff.rfl

/-- `cycleGraph n` is simple (`n \ge 3`). -/
theorem isSimple_cycleGraph (n : ℕ) (hn : 3 ≤ n) : (cycleGraph n hn).IsSimple := by
  intro i h
  have h1 : (i.1 + 1) % n = i.1 := h.elim id id
  have hi : i.1 < n := i.2
  by_cases hlast : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlast] at h1
    omega
  · have heq : i.1 + 1 = n := by omega
    rw [heq, Nat.mod_self] at h1
    omega

/-- The simple complete graph `K_n` on `Fin n`. -/
@[expose] def completeGraph (n : ℕ) : FinSymGraph where
  V := Fin n
  graph := ⟨fun i j ↦ i ≠ j⟩
  symm _ _ h := h.symm

/-- Adjacency characterization for `completeGraph n`. -/
@[simp] theorem completeGraph_adj (n : ℕ) (i j : (completeGraph n).V) :
    (completeGraph n).Adj i j ↔ i ≠ j :=
  Iff.rfl

/-- `completeGraph n` is simple. -/
theorem isSimple_completeGraph (n : ℕ) : (completeGraph n).IsSimple :=
  fun _ h ↦ h rfl

/-- The discrete (edgeless) graph on `Fin n`. -/
@[expose] def discreteGraph (n : ℕ) : FinSymGraph where
  V := Fin n
  graph := ⊥
  symm := Digraph.isSymmetric_bot

end FinSymGraph

end Papers.arxiv_2301_13587
