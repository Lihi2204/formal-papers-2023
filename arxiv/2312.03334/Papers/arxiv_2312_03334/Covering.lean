module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartnick, Merlin Incerti-Medici,
   "Automorphisms of self-similar trees", arXiv:2312.03334, https://arxiv.org/abs/2312.03334.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Prefunctor
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Combinatorics.Quiver.Arborescence
import Mathlib.Logic.Function.Basic

/-!
# Rooted Directed Graphs, Coverings, and Universal Covering Trees

Formalization in Lean with standard axioms of Sections 2.1 and 2.2 of Tobias Hartnick and
Merlin Incerti-Medici, *Automorphisms of self-similar trees* (`arXiv:2312.03334`).

## Main declarations

* `RootedGraph`, `RootedGraph.children`, `RootedGraph.inducedSubgraph`, `IsConnected`, `IsTree`:
  rooted directed multigraphs backed by `Quiver`, child sets, reachable induced subgraphs `A_v`,
  connectedness, and trees (arborescences), together with path and edge uniqueness
  (`IsTree.path_unique`, `IsTree.hom_subsingleton`), root incoming-edge emptiness
  (`IsTree.isEmpty_costar_root`), and subtree closure (`IsTree.inducedSubgraph`).
* `RootedHom` (`A →rq B`), `RootedIso` (`A ≃rq B`), `RootedAut`, `instGroupRootedAut`:
  root-preserving morphisms, two-sided inverse isomorphisms, and the automorphism group.
* `HasUPLP`, `IsCovering`, `IsCoveringQuotient`, `coveringLocal_iff_uplp`,
  `isCovering_iff_star_bijective_of_isConnected`, `rootedIsoOfCoveringOfInjective`,
  `isoOfCoveringOfInjective`, `rootedIsoOfCoveringToTree`, `isoOfCoveringToTree`:
  the unique path lifting property, covering morphisms, covering quotients, local-to-global
  characterizations, and isomorphism criteria for injective coverings and coverings onto trees.
* `universalCover`, `universalCoverProj`, `isTree_universalCover`,
  `isCovering_universalCoverProj`, `universalCoverProjIsoOfIsTree`, `universalCoverMap`,
  `universalCoverProj_comp_universalCoverMap`, `isCovering_universalCoverMap`,
  `universalCoverIsoOfCovering`, `unique_tree_covering`:
  construction of the universal covering tree `T_A` and its universal property.
* `universalCoverProjRestrict`, `isCovering_universalCoverProjRestrict`,
  `existsUnique_lift_inducedSubgraphIso`, `existsUnique_lift_aut`, `subtreeIso_of_proj_eq`:
  restriction of the universal covering projection to subtrees and unique lifting of subtree
  isomorphisms and graph automorphisms.
* `twoVertexParallelGraph`, `twoVertexSwapAut`, `twoVertexSwapAut_ne_one`,
  `exists_nonTree_connected_universalCover`:
  concrete two-vertex parallel-edge witness verifying joint non-vacuity and nontrivial
  automorphism lifting.

## Source correspondence

* Section 2.1 (Notation: Graphs, trees, and morphisms):
  `RootedGraph`, `RootedGraph.children`, `RootedGraph.inducedSubgraph`, `IsConnected`, `IsTree`,
  `RootedHom`, `RootedIso`, `RootedAut`.
* Section 2.2:
  - Proposition `\label{Covering1}`: `coveringLocal_iff_uplp`.
  - Definition (Covering morphism & covering quotient): `IsCovering`, `IsCoveringQuotient`.
  - Corollary `\label{CoveringCrit}`: `isCovering_iff_star_bijective_of_isConnected`.
  - Lemma `\label{InjectiveCovering}`: `rootedIsoOfCoveringOfInjective`,
    `isoOfCoveringOfInjective`.
  - Corollary `\label{TreeCovering}`: `rootedIsoOfCoveringToTree`, `isoOfCoveringToTree`.
  - Construction (Universal covering tree): `universalCover`, `universalCoverProj`,
    `isTree_universalCover`, `isCovering_universalCoverProj`.
  - Remark `\label{UP}` (i)–(iv): `universalCoverProjIsoOfIsTree`, `universalCoverMap`,
    `universalCoverProj_comp_universalCoverMap`, `isCovering_universalCoverMap`,
    `universalCoverIsoOfCovering`, `unique_tree_covering`.
  - Construction (Universal covering tree of a subgraph): `universalCoverProjRestrict`,
    `isCovering_universalCoverProjRestrict`.
  - Corollary `\label{LiftingAut}`: `existsUnique_lift_inducedSubgraphIso`.
  - Corollary `\label{Cov1}` (i)–(ii): `existsUnique_lift_aut`, `subtreeIso_of_proj_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_03334

universe u u₁ u₂ u₃ u₄ v v₁ v₂ v₃ v₄

protected theorem homEqOfHEq {V : Type*} [Quiver V] {X₁ Y₁ X₂ Y₂ : V}
    {x : X₁ ⟶ Y₁} {y : X₂ ⟶ Y₂} (hX : X₂ = X₁) (hY : Y₂ = Y₁) (h : x ≍ y) :
    x = Quiver.homOfEq y hX hY := by
  subst hX hY
  exact eq_of_heq h

private theorem toPath_heq_of_homOfEq {V : Type*} [Quiver V] {x y₁ y₂ : V}
    (hy : y₂ = y₁) (e : x ⟶ y₂) :
    (Quiver.homOfEq e rfl hy).toPath ≍ e.toPath := by
  subst hy
  rfl

private theorem length_mapPath {U V : Type*} [Quiver U] [Quiver V] (F : U ⥤q V)
    {a b : U} : ∀ (p : Quiver.Path a b), (F.mapPath p).length = p.length
  | .nil => rfl
  | .cons q _ => by simp [length_mapPath F q]

private theorem mapPath_cast {U V : Type*} [Quiver U] [Quiver V] (F : U ⥤q V)
    {a₁ a₂ b₁ b₂ : U} (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Quiver.Path a₁ b₁) :
    F.mapPath (p.cast ha hb) =
      (F.mapPath p).cast (congrArg F.obj ha) (congrArg F.obj hb) := by
  subst ha hb
  rfl

/-! ### Rooted directed multigraphs, induced subgraphs, and trees -/

/-- A rooted directed multigraph `A = (Q, E, s, t, ε)`, consisting of a vertex type `V` equipped
with a `Quiver` structure and a distinguished root vertex `root : V`. -/
structure RootedGraph : Type (max (u + 1) (v + 1)) where
  /-- The vertex set of the rooted directed multigraph. -/
  V : Type u
  /-- The oriented edge structure on `V`. -/
  [quiver : Quiver.{v} V]
  /-- The distinguished root vertex. -/
  root : V

instance : CoeSort RootedGraph.{u, v} (Type u) where
  coe A := A.V

instance (A : RootedGraph.{u, v}) : Quiver.{v} A :=
  A.quiver

namespace RootedGraph

/-- The set of children of a vertex `v` in a rooted directed multigraph `A`, consisting of all
vertices reachable from `v` by a single directed edge. -/
def children (A : RootedGraph.{u, v}) (v : A) : Set A :=
  { w | Nonempty (v ⟶ w) }

@[simp, grind =]
theorem mem_children_iff (A : RootedGraph.{u, v}) (v w : A) :
    w ∈ A.children v ↔ Nonempty (v ⟶ w) :=
  Iff.rfl

/-- The induced subgraph `A_v` of `A` rooted at `v`, whose vertices are all vertices reachable
from `v` by a directed path and whose arrows are all arrows of `A` between such vertices. -/
def inducedSubgraph (A : RootedGraph.{u, v}) (v : A) : RootedGraph.{u, v} where
  V := { w : A // Nonempty (Quiver.Path v w) }
  quiver := ⟨fun u w ↦ u.1 ⟶ w.1⟩
  root := ⟨v, ⟨Quiver.Path.nil⟩⟩

@[simp, grind =]
theorem inducedSubgraph_root (A : RootedGraph.{u, v}) (v : A) :
    (A.inducedSubgraph v).root = ⟨v, ⟨Quiver.Path.nil⟩⟩ :=
  rfl

/-- The canonical full-subquiver inclusion prefunctor from `A.inducedSubgraph v` to `A`. -/
@[simps]
def inducedSubgraphIncl (A : RootedGraph.{u, v}) (v : A) : A.inducedSubgraph v ⥤q A where
  obj w := w.1
  map e := e

/-- Lift a directed path in `A` starting at `u.1` to a directed path in `A.inducedSubgraph v`. -/
def inducedSubgraphLiftPath {A : RootedGraph.{u, v}} {v : A} (u : A.inducedSubgraph v) :
    ∀ {w : A} (p : Quiver.Path u.1 w),
      Quiver.Path u ⟨w, u.2.elim fun q ↦ ⟨q.comp p⟩⟩
  | _, .nil => .nil
  | _, .cons q e => (inducedSubgraphLiftPath u q).cons e

@[simp]
theorem mapPath_inducedSubgraphIncl_liftPath {A : RootedGraph.{u, v}} {v : A}
    (u : A.inducedSubgraph v) {w : A} (p : Quiver.Path u.1 w) :
    (A.inducedSubgraphIncl v).mapPath (inducedSubgraphLiftPath u p) = p := by
  induction p with
  | nil => rfl
  | cons _ e ih => exact congrArg (·.cons e) ih

@[simp]
theorem inducedSubgraphLiftPath_mapPath {A : RootedGraph.{u, v}} {v : A}
    {u w : A.inducedSubgraph v} (p : Quiver.Path u w) :
    inducedSubgraphLiftPath u ((A.inducedSubgraphIncl v).mapPath p) = p := by
  induction p with
  | nil => rfl
  | cons _ e ih => exact congrArg (·.cons e) ih

/-- The inclusion `A.inducedSubgraphIncl v` is injective on directed paths. -/
theorem mapPath_inducedSubgraphIncl_injective {A : RootedGraph.{u, v}} {v : A}
    {u w : A.inducedSubgraph v} :
    Function.Injective (fun p : Quiver.Path u w ↦ (A.inducedSubgraphIncl v).mapPath p) := by
  intro p q h
  have hp := inducedSubgraphLiftPath_mapPath p
  have hq := inducedSubgraphLiftPath_mapPath q
  dsimp only [inducedSubgraphIncl] at hp hq h
  rw [← hp, ← hq, h]

/-- Canonical bijection between outgoing edges from `u` in `A.inducedSubgraph v` and outgoing
edges from `u.1` in `A`. -/
@[simps]
def inducedSubgraphStarEquiv (A : RootedGraph.{u, v}) (v : A) (u : A.inducedSubgraph v) :
    Quiver.Star u ≃ Quiver.Star u.1 where
  toFun s := ⟨s.1.1, s.2⟩
  invFun s := ⟨⟨s.1, u.2.elim fun q ↦ ⟨q.cons s.2⟩⟩, s.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

end RootedGraph

open RootedGraph

/-- A rooted directed multigraph `A` is connected if every vertex is reachable from the root by
a directed path. -/
def IsConnected (A : RootedGraph.{u, v}) : Prop :=
  ∀ v : A, Nonempty (Quiver.Path A.root v)

/-- A rooted directed multigraph `A` is a tree if there is a unique directed path from the root
to every vertex. -/
def IsTree (A : RootedGraph.{u, v}) : Prop :=
  ∀ v : A, Nonempty (Unique (Quiver.Path A.root v))

/-- `A` is connected if and only if the target projection on paths from `A.root` is surjective. -/
theorem isConnected_iff_surjective_target (A : RootedGraph.{u, v}) :
    IsConnected A ↔ Function.Surjective (Sigma.fst : Quiver.PathStar A.root → A) := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨p⟩ := h v
    exact ⟨⟨v, p⟩, rfl⟩
  · obtain ⟨⟨w, p⟩, rfl⟩ := h v
    exact ⟨p⟩

/-- `A` is a tree if and only if the target projection on paths from `A.root` is bijective. -/
theorem isTree_iff_bijective_target (A : RootedGraph.{u, v}) :
    IsTree A ↔ Function.Bijective (Sigma.fst : Quiver.PathStar A.root → A) := by
  refine ⟨fun h ↦ ⟨?_, (isConnected_iff_surjective_target A).mp fun v ↦ ⟨(h v).some.default⟩⟩,
    fun h v ↦ ?_⟩
  · rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ (rfl : v₁ = v₂)
    obtain ⟨u⟩ := h v₁
    rw [u.uniq p₁, u.uniq p₂]
  · obtain ⟨⟨w, p⟩, hw⟩ := h.2 v
    dsimp only at hw
    subst hw
    refine ⟨{ default := p, uniq := fun q ↦ ?_ }⟩
    have hsigma : (⟨w, q⟩ : Quiver.PathStar A.root) = ⟨w, p⟩ := h.1 rfl
    exact eq_of_heq (Sigma.mk.inj_iff.mp hsigma).2

/-- Every tree is connected. -/
theorem IsTree.isConnected {A : RootedGraph.{u, v}} (hA : IsTree A) : IsConnected A :=
  fun v ↦ ⟨(hA v).some.default⟩

/-- In a tree, there is at most one directed path between any two vertices. -/
theorem IsTree.path_unique {A : RootedGraph.{u, v}} (hA : IsTree A) (u w : A) :
    Subsingleton (Quiver.Path u w) := by
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨r⟩ := hA.isConnected u
  obtain ⟨hu⟩ := hA w
  exact Quiver.Path.comp_injective_right r
    ((hu.uniq (r.comp p)).trans (hu.uniq (r.comp q)).symm)

/-- In a tree, there is at most one directed edge between any two vertices. -/
theorem IsTree.hom_subsingleton {A : RootedGraph.{u, v}} (hA : IsTree A) (u w : A) :
    Subsingleton (u ⟶ w) := by
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  have h : e₁.toPath = e₂.toPath := (hA.path_unique u w).elim _ _
  exact eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h)

/-- In a tree, the root vertex has no incoming directed edges (`Quiver.Costar A.root` is empty). -/
theorem IsTree.isEmpty_costar_root {A : RootedGraph.{u, v}} (hA : IsTree A) :
    IsEmpty (Quiver.Costar A.root) := by
  refine ⟨fun ⟨u, e⟩ ↦ ?_⟩
  obtain ⟨p⟩ := hA.isConnected u
  obtain ⟨hu⟩ := hA A.root
  have hlen : (p.cons e).length = (Quiver.Path.nil : Quiver.Path A.root A.root).length :=
    congrArg Quiver.Path.length ((hu.uniq (p.cons e)).trans (hu.uniq Quiver.Path.nil).symm)
  simp at hlen

/-- Every induced subgraph `A_v` rooted at a vertex `v` is connected. -/
theorem isConnected_inducedSubgraph (A : RootedGraph.{u, v}) (v : A) :
    IsConnected (A.inducedSubgraph v) :=
  fun w ↦ w.2.elim fun p ↦ ⟨inducedSubgraphLiftPath (A.inducedSubgraph v).root p⟩

/-- Any induced subgraph `A_v` of a tree `A` is again a tree. -/
theorem IsTree.inducedSubgraph {A : RootedGraph.{u, v}} (hA : IsTree A) (v : A) :
    IsTree (A.inducedSubgraph v) := by
  intro w
  obtain ⟨p⟩ := w.2
  let hp : Quiver.Path (A.inducedSubgraph v).root w :=
    inducedSubgraphLiftPath (A.inducedSubgraph v).root p
  refine ⟨{ default := hp, uniq := fun q ↦ ?_ }⟩
  apply mapPath_inducedSubgraphIncl_injective
  exact (hA.path_unique v w.1).elim _ _

/-! ### Morphisms, isomorphisms, and automorphism groups -/

/-- A morphism `p : A →rq B` of rooted directed multigraphs, consisting of a quiver prefunctor
that preserves the distinguished root vertex. -/
@[ext]
structure RootedHom (A : RootedGraph.{u₁, v₁}) (B : RootedGraph.{u₂, v₂}) :
    Type (max u₁ v₁ u₂ v₂) where
  /-- The underlying prefunctor of quivers. -/
  toPrefunctor : A ⥤q B
  /-- Preservation of the root vertex. -/
  map_root : toPrefunctor.obj A.root = B.root

/-- Rooted graph morphism `A →rq B`. -/
scoped infixr:25 " →rq " => RootedHom

namespace RootedHom

/-- The vertex map of a rooted graph morphism. -/
abbrev obj {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (p : A →rq B) : A → B :=
  p.toPrefunctor.obj

/-- The edge map of a rooted graph morphism. -/
abbrev map {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (p : A →rq B)
    {u v : A} : (u ⟶ v) → (p.obj u ⟶ p.obj v) :=
  p.toPrefunctor.map

@[simp, grind =]
theorem obj_root {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (p : A →rq B) :
    p.obj A.root = B.root :=
  p.map_root

/-- Extensionality for `RootedHom` via pointwise equality on vertices and casted equality on
edges. -/
theorem ext' {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} {p q : A →rq B}
    (h_obj : ∀ v : A, p.obj v = q.obj v)
    (h_map : ∀ (u v : A) (e : u ⟶ v),
      p.map e = Quiver.homOfEq (q.map e) (h_obj u).symm (h_obj v).symm) :
    p = q := by
  rcases p with ⟨⟨pObj, pMap⟩, _⟩
  rcases q with ⟨⟨qObj, qMap⟩, _⟩
  obtain rfl : pObj = qObj := funext h_obj
  simp only [mk.injEq, Prefunctor.mk.injEq, heq_eq_eq, true_and]
  ext u v e
  simpa only [Quiver.homOfEq_rfl] using h_map u v e

/-- The identity morphism on a rooted directed multigraph. -/
@[simps]
def id (A : RootedGraph.{u, v}) : A →rq A where
  toPrefunctor := 𝟭q A
  map_root := rfl

instance (A : RootedGraph.{u, v}) : Inhabited (A →rq A) :=
  ⟨id A⟩

/-- Composition of rooted graph morphisms: `(g.comp f).obj x = g.obj (f.obj x)`. -/
@[simps]
def comp {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} {C : RootedGraph.{u₃, v₃}}
    (g : B →rq C) (f : A →rq B) : A →rq C where
  toPrefunctor := f.toPrefunctor ⋙q g.toPrefunctor
  map_root := by simp [f.map_root, g.map_root]

@[simp]
theorem comp_id {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (p : A →rq B) :
    p.comp (id A) = p :=
  RootedHom.ext rfl

@[simp]
theorem id_comp {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (p : A →rq B) :
    (id B).comp p = p :=
  RootedHom.ext rfl

@[simp]
theorem comp_assoc {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    {C : RootedGraph.{u₃, v₃}} {D : RootedGraph.{u₄, v₄}}
    (h : C →rq D) (g : B →rq C) (f : A →rq B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  RootedHom.ext rfl

/-- Restriction of a rooted graph morphism `p : A →rq B` to the induced subgraph `A_v`,
mapping into `B_{p(v)}`. -/
def restrictInduced {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (p : A →rq B) (v : A) : A.inducedSubgraph v →rq B.inducedSubgraph (p.obj v) where
  toPrefunctor :=
    { obj := fun w ↦ ⟨p.obj w.1, w.2.elim fun γ ↦ ⟨p.toPrefunctor.mapPath γ⟩⟩
      map := fun e ↦ p.map e }
  map_root := rfl

@[simp, grind =]
theorem restrictInduced_obj_coe {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (p : A →rq B) (v : A) (w : A.inducedSubgraph v) :
    ((p.restrictInduced v).obj w).1 = p.obj w.1 :=
  rfl

@[simp, grind =]
theorem restrictInduced_map {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (p : A →rq B) (v : A) {u w : A.inducedSubgraph v} (e : u ⟶ w) :
    (p.restrictInduced v).map e = p.map e :=
  rfl

end RootedHom

/-- An isomorphism `e : A ≃rq B` of rooted directed multigraphs, given by a two-sided inverse
pair of rooted graph morphisms. -/
@[ext]
structure RootedIso (A : RootedGraph.{u₁, v₁}) (B : RootedGraph.{u₂, v₂}) :
    Type (max u₁ v₁ u₂ v₂) where
  /-- The forward rooted graph morphism. -/
  toRootedHom : A →rq B
  /-- The inverse rooted graph morphism. -/
  invRootedHom : B →rq A
  /-- Left inverse law: `invRootedHom.comp toRootedHom = RootedHom.id A`. -/
  left_inv : invRootedHom.comp toRootedHom = RootedHom.id A
  /-- Right inverse law: `toRootedHom.comp invRootedHom = RootedHom.id B`. -/
  right_inv : toRootedHom.comp invRootedHom = RootedHom.id B

/-- Rooted graph isomorphism `A ≃rq B`. -/
scoped infixl:25 " ≃rq " => RootedIso

namespace RootedIso

/-- Underlying prefunctor of a rooted graph isomorphism. -/
abbrev toPrefunctor {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (e : A ≃rq B) :
    A ⥤q B :=
  e.toRootedHom.toPrefunctor

theorem toPrefunctor_eq {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (e : A ≃rq B) :
    e.toRootedHom.toPrefunctor = e.toPrefunctor :=
  rfl

/-- Vertex map of a rooted graph isomorphism. -/
abbrev obj {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (e : A ≃rq B) : A → B :=
  e.toRootedHom.obj

/-- Edge map of a rooted graph isomorphism. -/
abbrev map {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (e : A ≃rq B)
    {u v : A} : (u ⟶ v) → (e.obj u ⟶ e.obj v) :=
  e.toRootedHom.map

@[grind =]
theorem obj_root {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (e : A ≃rq B) :
    e.obj A.root = B.root :=
  e.toRootedHom.map_root

/-- Two rooted graph isomorphisms with the same forward morphism are equal. -/
theorem toRootedHom_injective {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} :
    Function.Injective (toRootedHom : (A ≃rq B) → (A →rq B)) := by
  intro e₁ e₂ h
  have hinv : e₁.invRootedHom = e₂.invRootedHom := by
    calc
      e₁.invRootedHom = (RootedHom.id A).comp e₁.invRootedHom := (RootedHom.id_comp _).symm
      _ = (e₂.invRootedHom.comp e₂.toRootedHom).comp e₁.invRootedHom := by rw [e₂.left_inv]
      _ = e₂.invRootedHom.comp (e₁.toRootedHom.comp e₁.invRootedHom) := by
        rw [h, RootedHom.comp_assoc]
      _ = e₂.invRootedHom.comp (RootedHom.id B) := by rw [e₁.right_inv]
      _ = e₂.invRootedHom := RootedHom.comp_id _
  exact RootedIso.ext h hinv

/-- Extensionality for `RootedIso` via forward morphisms. -/
theorem ext' {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} {e₁ e₂ : A ≃rq B}
    (h : e₁.toRootedHom = e₂.toRootedHom) : e₁ = e₂ :=
  toRootedHom_injective h

/-- The identity isomorphism on a rooted directed multigraph. -/
@[simps]
def id (A : RootedGraph.{u, v}) : A ≃rq A where
  toRootedHom := RootedHom.id A
  invRootedHom := RootedHom.id A
  left_inv := rfl
  right_inv := rfl

/-- Reflexivity isomorphism (`RootedIso.id A`). -/
abbrev refl (A : RootedGraph.{u, v}) : A ≃rq A :=
  id A

instance (A : RootedGraph.{u, v}) : Inhabited (A ≃rq A) :=
  ⟨id A⟩

/-- The inverse of a rooted graph isomorphism. -/
@[simps]
def symm {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (e : A ≃rq B) : B ≃rq A where
  toRootedHom := e.invRootedHom
  invRootedHom := e.toRootedHom
  left_inv := e.right_inv
  right_inv := e.left_inv

@[simp]
theorem symm_symm {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (e : A ≃rq B) :
    e.symm.symm = e :=
  rfl

/-- Composition of rooted graph isomorphisms: `(e₂.comp e₁).obj x = e₂.obj (e₁.obj x)`. -/
@[simps]
def comp {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} {C : RootedGraph.{u₃, v₃}}
    (e₂ : B ≃rq C) (e₁ : A ≃rq B) : A ≃rq C where
  toRootedHom := e₂.toRootedHom.comp e₁.toRootedHom
  invRootedHom := e₁.invRootedHom.comp e₂.invRootedHom
  left_inv := by
    rw [RootedHom.comp_assoc, ← RootedHom.comp_assoc e₂.invRootedHom, e₂.left_inv,
      RootedHom.id_comp, e₁.left_inv]
  right_inv := by
    rw [RootedHom.comp_assoc, ← RootedHom.comp_assoc e₁.toRootedHom, e₁.right_inv,
      RootedHom.id_comp, e₂.right_inv]

/-- Transitivity of rooted graph isomorphisms (`e₁` followed by `e₂`). -/
abbrev trans {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} {C : RootedGraph.{u₃, v₃}}
    (e₁ : A ≃rq B) (e₂ : B ≃rq C) : A ≃rq C :=
  e₂.comp e₁

@[simp]
theorem symm_apply_apply {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) (x : A) : e.symm.obj (e.obj x) = x := by
  change (e.invRootedHom.comp e.toRootedHom).obj x = x
  rw [e.left_inv]
  rfl

@[simp]
theorem apply_symm_apply {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) (y : B) : e.obj (e.symm.obj y) = y := by
  change (e.toRootedHom.comp e.invRootedHom).obj y = y
  rw [e.right_inv]
  rfl

/-- The vertex equivalence induced by a rooted graph isomorphism. -/
@[simps]
def objEquiv {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (e : A ≃rq B) : A ≃ B where
  toFun := e.obj
  invFun := e.symm.obj
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply

/-- The vertex map of a rooted graph isomorphism is bijective. -/
theorem obj_bijective {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (e : A ≃rq B) :
    Function.Bijective e.obj :=
  e.objEquiv.bijective

/-- The outgoing-star equivalence induced by a rooted graph isomorphism. -/
@[simps]
def starEquiv {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) (v : A) : Quiver.Star v ≃ Quiver.Star (e.obj v) where
  toFun s := ⟨e.obj s.1, e.map s.2⟩
  invFun s :=
    ⟨e.symm.obj s.1, Quiver.homOfEq (e.symm.map s.2) (e.symm_apply_apply v) rfl⟩
  left_inv s := by
    rcases s with ⟨w, f⟩
    refine Sigma.ext (e.symm_apply_apply w) ?_
    have hcomp : e.symm.map (e.map f) ≍ f :=
      Quiver.heq_of_homOfEq_ext _ _
        (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor e.left_inv) f)
    exact (Quiver.homOfEq_heq (e.symm_apply_apply v) rfl _).trans hcomp
  right_inv s := by
    rcases s with ⟨w, f⟩
    refine Sigma.ext (e.apply_symm_apply w) ?_
    change e.toPrefunctor.map (Quiver.homOfEq (e.symm.map f) (e.symm_apply_apply v) rfl) ≍ f
    rw [Prefunctor.homOfEq_map]
    have hcomp : e.map (e.symm.map f) ≍ f :=
      Quiver.heq_of_homOfEq_ext _ _
        (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor e.right_inv) f)
    exact (Quiver.homOfEq_heq _ rfl _).trans hcomp

/-- Canonical isomorphism between induced subgraphs at equal vertices. -/
def inducedSubgraphOfEq (A : RootedGraph.{u, v}) {u w : A} (h : u = w) :
    A.inducedSubgraph u ≃rq A.inducedSubgraph w := by
  subst h
  exact id _

end RootedIso

/-- The group of rooted automorphisms of a rooted directed multigraph `A`. -/
abbrev RootedAut (A : RootedGraph.{u, v}) : Type (max u v) :=
  A ≃rq A

namespace RootedAut

instance (A : RootedGraph.{u, v}) : Group (RootedAut A) where
  one := RootedIso.id A
  mul g f := RootedIso.comp g f
  inv g := g.symm
  mul_assoc _ _ _ := RootedIso.ext (RootedHom.comp_assoc _ _ _) (RootedHom.comp_assoc _ _ _)
  one_mul _ := RootedIso.ext (RootedHom.id_comp _) (RootedHom.comp_id _)
  mul_one _ := RootedIso.ext (RootedHom.comp_id _) (RootedHom.id_comp _)
  inv_mul_cancel g := RootedIso.ext g.left_inv g.left_inv

@[simp]
theorem one_toRootedHom (A : RootedGraph.{u, v}) :
    (1 : RootedAut A).toRootedHom = RootedHom.id A :=
  rfl

@[simp]
theorem mul_toRootedHom {A : RootedGraph.{u, v}} (g f : RootedAut A) :
    (g * f).toRootedHom = g.toRootedHom.comp f.toRootedHom :=
  rfl

@[simp]
theorem inv_toRootedHom {A : RootedGraph.{u, v}} (g : RootedAut A) :
    (g⁻¹).toRootedHom = g.invRootedHom :=
  rfl

end RootedAut

/-! ### Unique path lifting property and covering morphisms -/

/-- A morphism `p : A →rq B` has the unique path lifting property (UPLP) if for every vertex
`q : A`, the induced map `Quiver.PathStar q → Quiver.PathStar (p.obj q)` on paths emanating
from `q` is bijective. -/
def HasUPLP {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (p : A →rq B) : Prop :=
  ∀ q : A, Function.Bijective (p.toPrefunctor.pathStar q)

/-- A rooted graph morphism restricts to a bijection on outgoing edges at every vertex if and
only if it has the unique path lifting property. -/
theorem coveringLocal_iff_uplp {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (p : A →rq B) :
    (∀ q : A, Function.Bijective (p.toPrefunctor.star q)) ↔ HasUPLP p := by
  refine ⟨fun h q ↦ p.toPrefunctor.pathStar_bijective h q, fun h q ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨w₁, e₁⟩ ⟨w₂, e₂⟩ he
    dsimp only [Prefunctor.star] at he
    rcases Sigma.mk.inj_iff.mp he with ⟨hw, he'⟩
    have he_eq : p.toPrefunctor.map e₁ = Quiver.homOfEq (p.toPrefunctor.map e₂) rfl hw.symm :=
      Papers.arxiv_2312_03334.homEqOfHEq rfl hw.symm he'
    have hp : p.toPrefunctor.pathStar q ⟨w₁, e₁.toPath⟩ =
        p.toPrefunctor.pathStar q ⟨w₂, e₂.toPath⟩ := by
      refine Sigma.ext hw ?_
      simp only [Prefunctor.pathStar_apply, Prefunctor.mapPath_toPath]
      rw [he_eq]
      exact toPath_heq_of_homOfEq hw.symm (p.toPrefunctor.map e₂)
    have hq := (h q).1 hp
    rcases Sigma.mk.inj_iff.mp hq with ⟨hw₀, hp'⟩
    subst hw₀
    cases eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons (eq_of_heq hp'))
    rfl
  · rintro ⟨w', e'⟩
    obtain ⟨⟨w, γ⟩, hγ⟩ := (h q).2 ⟨w', e'.toPath⟩
    cases γ with
    | nil =>
      have hlen := congrArg (fun x : Quiver.PathStar (p.obj q) ↦ x.2.length) hγ
      simp at hlen
    | cons γ₀ e =>
      have hlen := congrArg (fun x : Quiver.PathStar (p.obj q) ↦ x.2.length) hγ
      simp only [Prefunctor.pathStar_apply, Prefunctor.mapPath_cons, Quiver.Path.length_cons,
        Quiver.Hom.toPath, Quiver.Path.length_nil, Nat.add_right_cancel_iff] at hlen
      have hlen₀ : γ₀.length = 0 := (length_mapPath p.toPrefunctor γ₀).symm.trans hlen
      obtain rfl := Quiver.Path.eq_of_length_zero γ₀ hlen₀
      obtain rfl := Quiver.Path.eq_nil_of_length_zero γ₀ hlen₀
      rcases Sigma.mk.inj_iff.mp hγ with ⟨hw, hp'⟩
      dsimp only [Prefunctor.pathStar_apply] at hw hp'
      subst hw
      have hp'' := eq_of_heq hp'
      rw [Prefunctor.mapPath_cons] at hp''
      cases eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons hp'')
      exact ⟨⟨w, e⟩, rfl⟩

/-- A morphism `p : A →rq B` is a covering morphism if `p.obj` is surjective and `p` has the
unique path lifting property. -/
def IsCovering {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} (p : A →rq B) : Prop :=
  Function.Surjective p.obj ∧ HasUPLP p

/-- `B` is a covering quotient of `A` (equivalently, `A` covers `B`) if there exists a covering
morphism `A →rq B`. -/
def IsCoveringQuotient (A : RootedGraph.{u₁, v₁}) (B : RootedGraph.{u₂, v₂}) : Prop :=
  Nonempty { p : A →rq B // IsCovering p }

theorem IsCovering.star_bijective {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    {p : A →rq B} (hp : IsCovering p) (q : A) :
    Function.Bijective (p.toPrefunctor.star q) :=
  (coveringLocal_iff_uplp p).mpr hp.2 q

/-- Composition of covering morphisms is a covering morphism. -/
theorem IsCovering.comp {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    {C : RootedGraph.{u₃, v₃}} {g : B →rq C} {f : A →rq B}
    (hg : IsCovering g) (hf : IsCovering f) : IsCovering (g.comp f) := by
  refine ⟨hg.1.comp hf.1, (coveringLocal_iff_uplp (g.comp f)).mp fun q ↦ ?_⟩
  rw [RootedHom.comp_toPrefunctor, Prefunctor.star_comp]
  exact (hg.star_bijective (f.obj q)).comp (hf.star_bijective q)

/-- Every rooted graph isomorphism is a covering morphism. -/
theorem RootedIso.isCovering {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) : IsCovering e.toRootedHom :=
  ⟨e.obj_bijective.surjective, (coveringLocal_iff_uplp e.toRootedHom).mp fun v ↦
    (e.starEquiv v).bijective⟩

/-- If `B` is connected, a morphism `p : A →rq B` is a covering morphism if and only if it
restricts to a bijection on outgoing edges at every vertex of `A`. -/
theorem isCovering_iff_star_bijective_of_isConnected {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (p : A →rq B) (hB : IsConnected B) :
    IsCovering p ↔ ∀ q : A, Function.Bijective (p.toPrefunctor.star q) := by
  refine ⟨fun hp ↦ hp.star_bijective, fun h ↦ ?_⟩
  have huplp : HasUPLP p := (coveringLocal_iff_uplp p).mp h
  refine ⟨fun b ↦ ?_, huplp⟩
  obtain ⟨γ'⟩ := hB b
  obtain ⟨⟨a, γ⟩, hγ⟩ := (huplp A.root).2 ⟨b, γ'.cast p.map_root.symm rfl⟩
  exact ⟨a, (Sigma.mk.inj_iff.mp hγ).1⟩

/-- Explicit isomorphism induced by a covering morphism that is injective on vertices. -/
noncomputable def rootedIsoOfCoveringOfInjective {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} {p : A →rq B} (hp : IsCovering p)
    (hinj : Function.Injective p.obj) : A ≃rq B := by
  let eObj : A ≃ B := Equiv.ofBijective p.obj ⟨hinj, hp.1⟩
  let eStar (a : A) : Quiver.Star a ≃ Quiver.Star (p.obj a) :=
    Equiv.ofBijective (p.toPrefunctor.star a) (hp.star_bijective a)
  let invObj : B → A := eObj.symm
  let liftStar {b₁ b₂ : B} (f : b₁ ⟶ b₂) : Quiver.Star (invObj b₁) :=
    (eStar (invObj b₁)).symm
      ⟨p.obj (invObj b₂), Quiver.homOfEq f (eObj.apply_symm_apply b₁).symm
        (eObj.apply_symm_apply b₂).symm⟩
  have h_lift_fst : ∀ {b₁ b₂ : B} (f : b₁ ⟶ b₂), (liftStar f).1 = invObj b₂ := by
    intro b₁ b₂ f
    apply hinj
    exact (Sigma.mk.inj_iff.mp ((eStar (invObj b₁)).apply_symm_apply _)).1
  have h_lift_snd : ∀ {b₁ b₂ : B} (f : b₁ ⟶ b₂),
      p.map (liftStar f).2 ≍ f := by
    intro b₁ b₂ f
    have hsnd := (Sigma.mk.inj_iff.mp ((eStar (invObj b₁)).apply_symm_apply
      ⟨p.obj (invObj b₂), Quiver.homOfEq f (eObj.apply_symm_apply b₁).symm
        (eObj.apply_symm_apply b₂).symm⟩)).2
    exact hsnd.trans (Quiver.homOfEq_heq _ _ f)
  let invMap {b₁ b₂ : B} (f : b₁ ⟶ b₂) : invObj b₁ ⟶ invObj b₂ :=
    Quiver.homOfEq (liftStar f).2 rfl (h_lift_fst f)
  let invHom : B →rq A :=
    { toPrefunctor :=
        { obj := invObj
          map := invMap }
      map_root := by
        dsimp [invObj]
        rw [← p.map_root]
        exact eObj.symm_apply_apply A.root }
  refine
    { toRootedHom := p
      invRootedHom := invHom
      left_inv := ?_
      right_inv := ?_ }
  · refine RootedHom.ext' (fun a ↦ eObj.symm_apply_apply a) fun a₁ a₂ e ↦ ?_
    have h_a₁ : invObj (p.obj a₁) = a₁ := eObj.symm_apply_apply a₁
    let s₀ : Quiver.Star (invObj (p.obj a₁)) :=
      ⟨a₂, Quiver.homOfEq e h_a₁.symm rfl⟩
    have hstar_eq : liftStar (p.map e) = s₀ := by
      apply (eStar (invObj (p.obj a₁))).injective
      rw [(eStar (invObj (p.obj a₁))).apply_symm_apply]
      refine Sigma.ext (congrArg p.obj (eObj.symm_apply_apply a₂)) ?_
      have h1 : Quiver.homOfEq (p.map e) (eObj.apply_symm_apply (p.obj a₁)).symm
          (eObj.apply_symm_apply (p.obj a₂)).symm ≍ p.map e :=
        Quiver.homOfEq_heq _ _ (p.map e)
      have h2 : p.toPrefunctor.map s₀.2 ≍ p.map e := by
        change p.toPrefunctor.map (Quiver.homOfEq e h_a₁.symm rfl) ≍ p.map e
        rw [Prefunctor.homOfEq_map]
        exact Quiver.homOfEq_heq _ _ (p.map e)
      exact h1.trans h2.symm
    have h_snd_heq : (liftStar (p.map e)).2 ≍ e := by
      have h_s₀ : s₀.2 ≍ e := Quiver.homOfEq_heq h_a₁.symm rfl e
      rw [hstar_eq]
      exact h_s₀
    exact Papers.arxiv_2312_03334.homEqOfHEq (eObj.symm_apply_apply a₁).symm
      (eObj.symm_apply_apply a₂).symm
      ((Quiver.homOfEq_heq rfl (h_lift_fst (p.map e)) _).trans h_snd_heq)
  · refine RootedHom.ext' (fun b ↦ eObj.apply_symm_apply b) fun b₁ b₂ f ↦ ?_
    have hmap_heq : p.map (invMap f) ≍ f := by
      change p.toPrefunctor.map (Quiver.homOfEq (liftStar f).2 rfl (h_lift_fst f)) ≍ f
      rw [Prefunctor.homOfEq_map]
      exact (Quiver.homOfEq_heq rfl _ _).trans (h_lift_snd f)
    exact Papers.arxiv_2312_03334.homEqOfHEq (eObj.apply_symm_apply b₁).symm
      (eObj.apply_symm_apply b₂).symm hmap_heq

@[simp]
theorem rootedIsoOfCoveringOfInjective_toRootedHom {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} {p : A →rq B} (hp : IsCovering p)
    (hinj : Function.Injective p.obj) :
    (rootedIsoOfCoveringOfInjective hp hinj).toRootedHom = p :=
  rfl

/-- If `p : A →rq B` is a covering morphism of connected graphs and `p.obj` is injective,
then `A` and `B` are isomorphic. -/
theorem isoOfCoveringOfInjective {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} :
    IsConnected A → IsConnected B → ∀ {p : A →rq B}, IsCovering p →
      Function.Injective p.obj → Nonempty (A ≃rq B) :=
  fun _ _ _ hp hinj ↦ ⟨rootedIsoOfCoveringOfInjective hp hinj⟩

/-- A covering morphism from a connected graph into a tree is injective on vertices. -/
theorem injective_obj_of_covering_to_tree {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hA : IsConnected A) (hB : IsTree B) {p : A →rq B}
    (hp : IsCovering p) : Function.Injective p.obj := by
  intro q₁ q₂ hq
  obtain ⟨γ₁⟩ := hA q₁
  obtain ⟨γ₂⟩ := hA q₂
  obtain ⟨u⟩ := hB (p.obj q₁)
  have hpath : (p.toPrefunctor.mapPath γ₁).cast p.map_root rfl =
      (p.toPrefunctor.mapPath γ₂).cast p.map_root hq.symm :=
    (u.uniq _).trans (u.uniq _).symm
  have hstar : p.toPrefunctor.pathStar A.root ⟨q₁, γ₁⟩ =
      p.toPrefunctor.pathStar A.root ⟨q₂, γ₂⟩ := by
    refine Sigma.ext hq ?_
    exact (Quiver.Path.cast_heq p.map_root rfl _).symm.trans
      ((heq_of_eq hpath).trans (Quiver.Path.cast_heq p.map_root hq.symm _))
  exact (Sigma.mk.inj_iff.mp ((hp.2 A.root).1 hstar)).1

/-- Explicit isomorphism induced by a covering morphism from a connected graph onto a tree. -/
noncomputable def rootedIsoOfCoveringToTree {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hA : IsConnected A) (hB : IsTree B) {p : A →rq B}
    (hp : IsCovering p) : A ≃rq B :=
  rootedIsoOfCoveringOfInjective hp (injective_obj_of_covering_to_tree hA hB hp)

@[simp]
theorem rootedIsoOfCoveringToTree_toRootedHom {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hA : IsConnected A) (hB : IsTree B) {p : A →rq B}
    (hp : IsCovering p) :
    (rootedIsoOfCoveringToTree hA hB hp).toRootedHom = p :=
  rfl

/-- If `A` is connected and `B` is a tree, any covering morphism `p : A →rq B` induces an
isomorphism `A ≃rq B`. -/
theorem isoOfCoveringToTree {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (hA : IsConnected A) (hB : IsTree B) {p : A →rq B} (hp : IsCovering p) :
    Nonempty (A ≃rq B) :=
  ⟨rootedIsoOfCoveringToTree hA hB hp⟩

/-! ### Universal covering tree and universal property -/

/-- The universal covering tree `T_A` of a rooted directed multigraph `A`, whose vertices are
finite directed paths emanating from `A.root` and whose edges append a single edge of `A`. -/
def universalCover (A : RootedGraph.{u, v}) : RootedGraph.{max u v, v} where
  V := Quiver.PathStar A.root
  quiver := ⟨fun x y ↦ { e : x.1 ⟶ y.1 // y.2 = x.2.cons e }⟩
  root := ⟨A.root, Quiver.Path.nil⟩

@[simp, grind =]
theorem universalCover_root (A : RootedGraph.{u, v}) :
    (universalCover A).root = ⟨A.root, Quiver.Path.nil⟩ :=
  rfl

/-- The universal covering projection `π : T_A →rq A`, sending each path from `A.root` to its
target vertex and each extension edge to the appended edge of `A`. -/
def universalCoverProj (A : RootedGraph.{u, v}) : universalCover A →rq A where
  toPrefunctor :=
    { obj := fun x ↦ x.1
      map := fun e ↦ e.1 }
  map_root := rfl

@[simp, grind =]
theorem universalCoverProj_obj (A : RootedGraph.{u, v}) (x : universalCover A) :
    (universalCoverProj A).obj x = x.1 :=
  rfl

@[simp, grind =]
theorem universalCoverProj_map (A : RootedGraph.{u, v}) {x y : universalCover A} (e : x ⟶ y) :
    (universalCoverProj A).map e = e.1 :=
  rfl

/-- The universal covering graph `T_A` is a tree for every rooted directed multigraph `A`. -/
theorem isTree_universalCover (A : RootedGraph.{u, v}) : IsTree (universalCover A) := by
  let arb : Quiver.Arborescence (universalCover A) :=
    Quiver.arborescenceMk (universalCover A).root (fun x ↦ x.2.length)
      (fun _ _ e ↦ by simp [e.2])
      (fun a b c e f ↦ by
        have hcons : a.2.cons e.1 = b.2.cons f.1 := e.2.symm.trans f.2
        have hab : a = b := Sigma.ext (Quiver.Path.obj_eq_of_cons_eq_cons hcons)
          (Quiver.Path.heq_of_cons_eq_cons hcons)
        refine ⟨hab, ?_⟩
        subst hab
        cases Subtype.ext (eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons hcons))
        rfl)
      (fun ⟨v, p⟩ ↦ by
        cases p with
        | nil => exact Or.inl rfl
        | cons p₀ e => exact Or.inr ⟨⟨_, p₀⟩, ⟨⟨e, rfl⟩⟩⟩)
  exact fun b ↦ ⟨arb.uniquePath b⟩

/-- The universal covering graph `T_A` is connected for every rooted directed multigraph `A`. -/
theorem isConnected_universalCover (A : RootedGraph.{u, v}) : IsConnected (universalCover A) :=
  (isTree_universalCover A).isConnected

protected theorem universalCoverHom_heq {A : RootedGraph.{u, v}} {x : universalCover A}
    {v : A} {p₁ p₂ : Quiver.Path A.root v} (hp : p₁ = p₂) (e : x.1 ⟶ v)
    (h₁ : p₁ = x.2.cons e) (h₂ : p₂ = x.2.cons e) :
    (⟨e, h₁⟩ : x ⟶ ⟨v, p₁⟩) ≍ (⟨e, h₂⟩ : x ⟶ ⟨v, p₂⟩) := by
  cases hp
  rfl

/-- Canonical bijection between outgoing edges from `x` in `universalCover A` and outgoing
edges from `x.1` in `A`. -/
def universalCoverStarEquiv (A : RootedGraph.{u, v}) (x : universalCover A) :
    Quiver.Star x ≃ Quiver.Star ((universalCoverProj A).obj x) where
  toFun s := ⟨s.1.1, s.2.1⟩
  invFun s :=
    let e : x.1 ⟶ s.1 := s.2
    let y : universalCover A := ⟨s.1, x.2.cons e⟩
    ⟨y, (⟨e, rfl⟩ : x ⟶ y)⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨e, he⟩⟩ ↦
    Sigma.ext (Sigma.ext rfl (heq_of_eq he.symm))
      (Papers.arxiv_2312_03334.universalCoverHom_heq he.symm e rfl he)
  right_inv := fun ⟨_, _⟩ ↦ rfl

@[simp]
theorem universalCoverStarEquiv_apply_fst (A : RootedGraph.{u, v}) (x : universalCover A)
    (s : Quiver.Star x) :
    (@DFunLike.coe (Quiver.Star x ≃ Quiver.Star x.1) _ _ _
      (universalCoverStarEquiv A x) s).1 = s.1.1 :=
  rfl

@[simp]
theorem universalCoverStarEquiv_apply_snd (A : RootedGraph.{u, v}) (x : universalCover A)
    (s : Quiver.Star x) :
    (@DFunLike.coe (Quiver.Star x ≃ Quiver.Star x.1) _ _ _
      (universalCoverStarEquiv A x) s).2 = s.2.1 :=
  rfl

@[simp]
theorem universalCoverStarEquiv_symm_apply_fst_fst (A : RootedGraph.{u, v})
    (x : universalCover A) (s : Quiver.Star x.1) :
    (@Equiv.symm (Quiver.Star x) (Quiver.Star x.1)
      (universalCoverStarEquiv A x) s).1.1 = s.1 :=
  rfl

@[simp]
theorem universalCoverStarEquiv_symm_apply_fst_snd (A : RootedGraph.{u, v})
    (x : universalCover A) (s : Quiver.Star x.1) :
    (@Equiv.symm (Quiver.Star x) (Quiver.Star x.1)
      (universalCoverStarEquiv A x) s).1.2 = x.2.cons s.2 :=
  rfl

@[simp]
theorem universalCoverStarEquiv_symm_apply_snd_coe (A : RootedGraph.{u, v})
    (x : universalCover A) (s : Quiver.Star x.1) :
    (@Equiv.symm (Quiver.Star x) (Quiver.Star x.1)
      (universalCoverStarEquiv A x) s).2.1 = s.2 :=
  rfl

theorem universalCoverStarEquiv_coe (A : RootedGraph.{u, v}) (x : universalCover A) :
    ⇑(universalCoverStarEquiv A x) = (universalCoverProj A).toPrefunctor.star x :=
  rfl

/-- The universal covering projection always satisfies the unique path lifting property. -/
theorem hasUPLP_universalCoverProj (A : RootedGraph.{u, v}) :
    HasUPLP (universalCoverProj A) :=
  (coveringLocal_iff_uplp (universalCoverProj A)).mp fun x ↦ by
    rw [← universalCoverStarEquiv_coe]
    exact (universalCoverStarEquiv A x).bijective

/-- If `A` is connected, the universal covering projection `π : T_A →rq A` is a covering
morphism. -/
theorem isCovering_universalCoverProj (A : RootedGraph.{u, v}) (hA : IsConnected A) :
    IsCovering (universalCoverProj A) :=
  (isCovering_iff_star_bijective_of_isConnected (universalCoverProj A) hA).mpr fun x ↦ by
    rw [← universalCoverStarEquiv_coe]
    exact (universalCoverStarEquiv A x).bijective

/-- If `A` is a tree, the universal covering projection induces an isomorphism
`universalCover A ≃rq A`. -/
noncomputable def universalCoverProjIsoOfIsTree (A : RootedGraph.{u, v}) (hA : IsTree A) :
    universalCover A ≃rq A :=
  rootedIsoOfCoveringToTree (isConnected_universalCover A) hA
    (isCovering_universalCoverProj A hA.isConnected)

@[simp]
theorem universalCoverProjIsoOfIsTree_toRootedHom (A : RootedGraph.{u, v}) (hA : IsTree A) :
    (universalCoverProjIsoOfIsTree A hA).toRootedHom = universalCoverProj A :=
  rfl

protected theorem pathStarMkRootEq {B : RootedGraph.{u, v}} {b : B} (hb : b = B.root) :
    (⟨b, (Quiver.Path.nil : Quiver.Path b b).cast hb rfl⟩ : Quiver.PathStar B.root) =
      ⟨B.root, Quiver.Path.nil⟩ := by
  subst hb
  rfl

/-- Functorial action `T_p : T_A →rq T_B` of a morphism `p : A →rq B` on universal covering
trees. -/
def universalCoverMap {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (p : A →rq B) : universalCover A →rq universalCover B where
  toPrefunctor :=
    { obj := fun x ↦ ⟨p.obj x.1, (p.toPrefunctor.mapPath x.2).cast p.map_root rfl⟩
      map := fun {x y} e ↦
        ⟨p.map e.1, by
          rcases e with ⟨e₀, he⟩
          dsimp only
          rw [he, Prefunctor.mapPath_cons, Quiver.Path.cast_cons]
          rfl⟩ }
  map_root := Papers.arxiv_2312_03334.pathStarMkRootEq p.map_root

@[simp, grind =]
theorem universalCoverMap_obj {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (p : A →rq B) (x : universalCover A) :
    (universalCoverMap p).obj x =
      ⟨p.obj x.1, (p.toPrefunctor.mapPath x.2).cast p.map_root rfl⟩ :=
  rfl

@[simp, grind =]
theorem universalCoverMap_map {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (p : A →rq B) {x y : universalCover A} (e : x ⟶ y) :
    ((universalCoverMap p).map e).1 = p.map e.1 :=
  rfl

/-- The induced map `T_p` intertwines the universal covering projections. -/
theorem universalCoverProj_comp_universalCoverMap {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (p : A →rq B) :
    (universalCoverProj B).comp (universalCoverMap p) = p.comp (universalCoverProj A) :=
  RootedHom.ext rfl

/-- If `p : A →rq B` is a covering morphism between connected graphs, then `T_p` is also a
covering morphism. -/
theorem isCovering_universalCoverMap {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}} :
    IsConnected A → IsConnected B → ∀ {p : A →rq B}, IsCovering p →
      IsCovering (universalCoverMap p) := by
  intro _ _ p hp
  refine (isCovering_iff_star_bijective_of_isConnected (universalCoverMap p)
    (isConnected_universalCover B)).mpr fun x ↦ ?_
  have hcomm :
      ((universalCoverProj B).toPrefunctor.star ((universalCoverMap p).obj x) ∘
        (universalCoverMap p).toPrefunctor.star x) =
      (p.toPrefunctor.star ((universalCoverProj A).obj x) ∘
        (universalCoverProj A).toPrefunctor.star x) :=
    rfl
  have hBstar : Function.Bijective
      ((universalCoverProj B).toPrefunctor.star ((universalCoverMap p).obj x)) := by
    rw [← universalCoverStarEquiv_coe]
    exact (universalCoverStarEquiv B ((universalCoverMap p).obj x)).bijective
  have hAstar : Function.Bijective ((universalCoverProj A).toPrefunctor.star x) := by
    rw [← universalCoverStarEquiv_coe]
    exact (universalCoverStarEquiv A x).bijective
  have hpstar := hp.star_bijective ((universalCoverProj A).obj x)
  exact (Function.Bijective.of_comp_iff' hBstar _).mp (hcomm ▸ hpstar.comp hAstar)

/-- A covering morphism between connected graphs induces an isomorphism between their
universal covering trees. -/
noncomputable def universalCoverIsoOfCovering {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hA : IsConnected A) (hB : IsConnected B) {p : A →rq B}
    (hp : IsCovering p) : universalCover A ≃rq universalCover B :=
  rootedIsoOfCoveringToTree (isConnected_universalCover A) (isTree_universalCover B)
    (isCovering_universalCoverMap hA hB hp)

@[simp]
theorem universalCoverIsoOfCovering_toRootedHom {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hA : IsConnected A) (hB : IsConnected B) {p : A →rq B}
    (hp : IsCovering p) :
    (universalCoverIsoOfCovering hA hB hp).toRootedHom = universalCoverMap p :=
  rfl

/-- Any covering morphism from a tree `T` onto a connected graph `A` factors through an
isomorphism `φ : T ≃rq universalCover A` intertwining `p` with `universalCoverProj A`. -/
theorem unique_tree_covering {A : RootedGraph.{u₁, v₁}} {T : RootedGraph.{u₂, v₂}}
    (hA : IsConnected A) (hT : IsTree T) (p : T →rq A) (hp : IsCovering p) :
    ∃ φ : T ≃rq universalCover A, (universalCoverProj A).comp φ.toRootedHom = p := by
  let e₁ : universalCover T ≃rq T := universalCoverProjIsoOfIsTree T hT
  let e₂ : universalCover T ≃rq universalCover A :=
    universalCoverIsoOfCovering hT.isConnected hA hp
  refine ⟨e₁.symm.trans e₂, ?_⟩
  calc
    (universalCoverProj A).comp (e₁.symm.trans e₂).toRootedHom
      = ((universalCoverProj A).comp (universalCoverMap p)).comp e₁.invRootedHom := by
        simp [e₂, RootedHom.comp_assoc]
    _ = (p.comp (universalCoverProj T)).comp e₁.invRootedHom := by
        rw [universalCoverProj_comp_universalCoverMap p]
    _ = p.comp (e₁.toRootedHom.comp e₁.invRootedHom) := by
        simp [e₁, RootedHom.comp_assoc]
    _ = p := by
        rw [e₁.right_inv, RootedHom.comp_id]

/-! ### Subtree restrictions and unique lifting of automorphisms -/

private def liftPathStar {C : RootedGraph.{u₁, v₁}} {D : RootedGraph.{u₂, v₂}}
    (f : C →rq D) {c : C} (γ : Quiver.Path C.root c) : Quiver.PathStar D.root :=
  ⟨f.obj c, (f.toPrefunctor.mapPath γ).cast f.map_root rfl⟩

private theorem mapPath_heq_of_eq {C : RootedGraph.{u₁, v₁}} {E : RootedGraph.{u₃, v₃}}
    {f₁ f₂ : C →rq E} (h : f₁ = f₂) {a b : C} (γ : Quiver.Path a b) :
    f₁.toPrefunctor.mapPath γ ≍ f₂.toPrefunctor.mapPath γ := by
  cases h
  rfl

private theorem pathStar_liftPathStar_eq {C : RootedGraph.{u₁, v₁}}
    {D : RootedGraph.{u₂, v₂}} {E : RootedGraph.{u₃, v₃}}
    {q : D →rq E} {f₁ f₂ : C →rq D} (h : q.comp f₁ = q.comp f₂)
    {c : C} (γ : Quiver.Path C.root c) :
    q.toPrefunctor.pathStar D.root (liftPathStar f₁ γ) =
      q.toPrefunctor.pathStar D.root (liftPathStar f₂ γ) := by
  have hobj : (q.comp f₁).obj c = (q.comp f₂).obj c :=
    congrArg (fun ξ : C →rq E ↦ ξ.obj c) h
  refine Sigma.ext hobj ?_
  dsimp only [Prefunctor.pathStar_apply, liftPathStar]
  rw [mapPath_cast, mapPath_cast]
  have hp₁ : (q.toPrefunctor.mapPath (f₁.toPrefunctor.mapPath γ)).cast
      (congrArg q.obj f₁.map_root) (rfl : q.obj (f₁.obj c) = q.obj (f₁.obj c)) ≍
      (q.comp f₁).toPrefunctor.mapPath γ := by
    rw [← Prefunctor.mapPath_comp_apply]
    exact Quiver.Path.cast_heq _ _ _
  have hp₂ : (q.toPrefunctor.mapPath (f₂.toPrefunctor.mapPath γ)).cast
      (congrArg q.obj f₂.map_root) (rfl : q.obj (f₂.obj c) = q.obj (f₂.obj c)) ≍
      (q.comp f₂).toPrefunctor.mapPath γ := by
    rw [← Prefunctor.mapPath_comp_apply]
    exact Quiver.Path.cast_heq _ _ _
  exact hp₁.trans ((mapPath_heq_of_eq h γ).trans hp₂.symm)

/-- Two morphisms from a connected graph `C` into `D` whose compositions with a UPLP morphism
`q : D →rq E` agree must be equal. -/
theorem eq_of_comp_eq_of_hasUPLP {C : RootedGraph.{u₁, v₁}} {D : RootedGraph.{u₂, v₂}}
    {E : RootedGraph.{u₃, v₃}} (hC : IsConnected C) {q : D →rq E} (hq : HasUPLP q)
    {f₁ f₂ : C →rq D} (h : q.comp f₁ = q.comp f₂) : f₁ = f₂ := by
  have h_obj : ∀ c : C, f₁.obj c = f₂.obj c := by
    intro c
    obtain ⟨γ⟩ := hC c
    exact (Sigma.mk.inj_iff.mp ((hq D.root).1 (pathStar_liftPathStar_eq h γ))).1
  refine RootedHom.ext' h_obj fun c₁ c₂ e ↦ ?_
  obtain ⟨γ⟩ := hC c₁
  have hcons := (hq D.root).1 (pathStar_liftPathStar_eq h (γ.cons e))
  have hcons_heq :
      ((f₁.toPrefunctor.mapPath γ).cast f₁.map_root rfl).cons (f₁.map e) ≍
        ((f₂.toPrefunctor.mapPath γ).cast f₂.map_root rfl).cons (f₂.map e) := by
    simpa [liftPathStar, Quiver.Path.cast_cons] using (Sigma.mk.inj_iff.mp hcons).2
  have hcons_eq :
      ((f₁.toPrefunctor.mapPath γ).cast f₁.map_root rfl).cons (f₁.map e) =
        ((f₂.toPrefunctor.mapPath γ).cast f₂.map_root rfl).cons
          ((f₂.map e).cast rfl (h_obj c₂).symm) := by
    have h1 := (Quiver.Path.eq_cast_iff_heq rfl (h_obj c₂).symm
      (((f₂.toPrefunctor.mapPath γ).cast f₂.map_root rfl).cons (f₂.map e))
      (((f₁.toPrefunctor.mapPath γ).cast f₁.map_root rfl).cons (f₁.map e))).mpr hcons_heq
    rw [Quiver.Path.cast_cons, Quiver.Path.cast_rfl_rfl] at h1
    exact h1
  have hmap_heq : f₁.map e ≍ f₂.map e :=
    (Quiver.Path.hom_heq_of_cons_eq_cons hcons_eq).trans
      (Quiver.Hom.cast_heq rfl (h_obj c₂).symm (f₂.map e))
  exact Papers.arxiv_2312_03334.homEqOfHEq (h_obj c₁).symm (h_obj c₂).symm hmap_heq

/-- Restriction of `universalCoverProj A` to the subtree `(universalCover A).inducedSubgraph γ`,
mapping onto the induced subgraph `A.inducedSubgraph ((universalCoverProj A).obj γ)`. -/
def universalCoverProjRestrict (A : RootedGraph.{u, v}) (γ : universalCover A) :
    (universalCover A).inducedSubgraph γ →rq
      A.inducedSubgraph ((universalCoverProj A).obj γ) :=
  (universalCoverProj A).restrictInduced γ

@[simp, grind =]
theorem universalCoverProjRestrict_obj_coe (A : RootedGraph.{u, v}) (γ : universalCover A)
    (w : (universalCover A).inducedSubgraph γ) :
    ((universalCoverProjRestrict A γ).obj w).1 = (universalCoverProj A).obj w.1 :=
  rfl

@[simp, grind =]
theorem universalCoverProjRestrict_map (A : RootedGraph.{u, v}) (γ : universalCover A)
    {u w : (universalCover A).inducedSubgraph γ} (e : u ⟶ w) :
    (universalCoverProjRestrict A γ).map e = (universalCoverProj A).map e :=
  rfl

/-- The restriction of `universalCoverProj A` to `(universalCover A).inducedSubgraph γ` is a
covering morphism onto `A.inducedSubgraph ((universalCoverProj A).obj γ)`. -/
theorem isCovering_universalCoverProjRestrict (A : RootedGraph.{u, v})
    (γ : universalCover A) :
    IsCovering (universalCoverProjRestrict A γ) := by
  refine (isCovering_iff_star_bijective_of_isConnected (universalCoverProjRestrict A γ)
    (isConnected_inducedSubgraph A _)).mpr fun w ↦ ?_
  have hcomm :
      (inducedSubgraphStarEquiv A ((universalCoverProj A).obj γ)
          ((universalCoverProjRestrict A γ).obj w) ∘
        (universalCoverProjRestrict A γ).toPrefunctor.star w) =
      ((universalCoverProj A).toPrefunctor.star w.1 ∘
        inducedSubgraphStarEquiv (universalCover A) γ w) := by
    ext ⟨z, e⟩ <;> rfl
  have h1 : Function.Bijective
      (inducedSubgraphStarEquiv A ((universalCoverProj A).obj γ)
        ((universalCoverProjRestrict A γ).obj w)) :=
    (inducedSubgraphStarEquiv _ _ _).bijective
  have h2 : Function.Bijective
      ((universalCoverProj A).toPrefunctor.star w.1 ∘
        inducedSubgraphStarEquiv (universalCover A) γ w) :=
    (universalCoverStarEquiv A w.1).bijective.comp
      (inducedSubgraphStarEquiv (universalCover A) γ w).bijective
  exact (Function.Bijective.of_comp_iff' h1 _).mp (hcomm ▸ h2)

/-- For a connected graph `A` and vertices `γ, γ'` of `universalCover A`, any rooted isomorphism
`g₀ : A.inducedSubgraph (π.obj γ) ≃rq A.inducedSubgraph (π.obj γ')` lifts uniquely to a
rooted isomorphism
`g : (universalCover A).inducedSubgraph γ ≃rq (universalCover A).inducedSubgraph γ'` intertwining
the restricted covering projections. -/
theorem existsUnique_lift_inducedSubgraphIso {A : RootedGraph.{u, v}} :
    IsConnected A → ∀ (γ γ' : universalCover A)
      (g₀ : A.inducedSubgraph ((universalCoverProj A).obj γ) ≃rq
        A.inducedSubgraph ((universalCoverProj A).obj γ')),
      ∃! g : (universalCover A).inducedSubgraph γ ≃rq (universalCover A).inducedSubgraph γ',
        (universalCoverProjRestrict A γ').comp g.toRootedHom =
          g₀.toRootedHom.comp (universalCoverProjRestrict A γ) := by
  intro _ γ γ' g₀
  let Tγ := (universalCover A).inducedSubgraph γ
  let Tγ' := (universalCover A).inducedSubgraph γ'
  let Aq' := A.inducedSubgraph ((universalCoverProj A).obj γ')
  have hTγ : IsTree Tγ := (isTree_universalCover A).inducedSubgraph γ
  have hTγ' : IsTree Tγ' := (isTree_universalCover A).inducedSubgraph γ'
  have hAq' : IsConnected Aq' := isConnected_inducedSubgraph A _
  have hp : IsCovering (g₀.toRootedHom.comp (universalCoverProjRestrict A γ)) :=
    g₀.isCovering.comp (isCovering_universalCoverProjRestrict A γ)
  obtain ⟨φ, hφ⟩ := unique_tree_covering hAq' hTγ
    (g₀.toRootedHom.comp (universalCoverProjRestrict A γ)) hp
  obtain ⟨φ', hφ'⟩ := unique_tree_covering hAq' hTγ' (universalCoverProjRestrict A γ')
    (isCovering_universalCoverProjRestrict A γ')
  refine ⟨φ.trans φ'.symm, ?_, fun g' hg' ↦ ?_⟩
  · calc
      (universalCoverProjRestrict A γ').comp (φ.trans φ'.symm).toRootedHom
        = ((universalCoverProj Aq').comp φ'.toRootedHom).comp
            (φ'.invRootedHom.comp φ.toRootedHom) := by
          rw [hφ']
          rfl
      _ = (universalCoverProj Aq').comp
            ((φ'.toRootedHom.comp φ'.invRootedHom).comp φ.toRootedHom) := by
          simp only [RootedHom.comp_assoc]
      _ = (universalCoverProj Aq').comp φ.toRootedHom := by
          rw [φ'.right_inv, RootedHom.id_comp]
      _ = g₀.toRootedHom.comp (universalCoverProjRestrict A γ) := hφ
  · apply RootedIso.toRootedHom_injective
    refine eq_of_comp_eq_of_hasUPLP (isConnected_inducedSubgraph (universalCover A) γ)
      (isCovering_universalCoverProjRestrict A γ').2 ?_
    rw [hg']
    calc
      g₀.toRootedHom.comp (universalCoverProjRestrict A γ)
        = (universalCoverProj Aq').comp φ.toRootedHom := hφ.symm
      _ = (universalCoverProj Aq').comp
            ((φ'.toRootedHom.comp φ'.invRootedHom).comp φ.toRootedHom) := by
          rw [φ'.right_inv, RootedHom.id_comp]
      _ = ((universalCoverProj Aq').comp φ'.toRootedHom).comp
            (φ'.invRootedHom.comp φ.toRootedHom) := by
          simp only [RootedHom.comp_assoc]
      _ = (universalCoverProjRestrict A γ').comp (φ.trans φ'.symm).toRootedHom := by
          rw [hφ']
          rfl

/-- Every rooted automorphism `g₀` of a connected graph `A` lifts uniquely to a rooted
automorphism `g` of `universalCover A` intertwining `universalCoverProj A`. -/
theorem existsUnique_lift_aut {A : RootedGraph.{u, v}} (hA : IsConnected A)
    (g₀ : RootedAut A) :
    ∃! g : RootedAut (universalCover A),
      (universalCoverProj A).comp g.toRootedHom =
        g₀.toRootedHom.comp (universalCoverProj A) := by
  refine ⟨universalCoverIsoOfCovering hA hA g₀.isCovering,
    universalCoverProj_comp_universalCoverMap g₀.toRootedHom, fun g' hg' ↦ ?_⟩
  apply RootedIso.toRootedHom_injective
  exact eq_of_comp_eq_of_hasUPLP (isConnected_universalCover A)
    (hasUPLP_universalCoverProj A)
    (hg'.trans (universalCoverProj_comp_universalCoverMap g₀.toRootedHom).symm)

/-- If `A` is connected and `v, w` are vertices of `universalCover A` with the same projection
`(universalCoverProj A).obj v = (universalCoverProj A).obj w`, then the subtrees
`(universalCover A).inducedSubgraph v` and `(universalCover A).inducedSubgraph w` are
isomorphic as rooted graphs. -/
theorem subtreeIso_of_proj_eq {A : RootedGraph.{u, v}} (hA : IsConnected A)
    (v w : universalCover A)
    (hvw : (universalCoverProj A).obj v = (universalCoverProj A).obj w) :
    Nonempty ((universalCover A).inducedSubgraph v ≃rq (universalCover A).inducedSubgraph w) := by
  obtain ⟨g, -⟩ := existsUnique_lift_inducedSubgraphIso hA v w
    (RootedIso.inducedSubgraphOfEq A hvw)
  exact ⟨g⟩

/-! ### Concrete non-trivial witness -/

/-- Edge type for `twoVertexParallelGraph`: two parallel edges from `false` to `true`. -/
def twoVertexParallelHom : Bool → Bool → Type
  | false, true => Bool
  | _, _ => Empty

/-- A concrete two-vertex rooted directed multigraph with root `false`, second vertex `true`, and
two parallel directed edges from `false` to `true`. -/
def twoVertexParallelGraph : RootedGraph.{0, 0} where
  V := Bool
  quiver := ⟨twoVertexParallelHom⟩
  root := false

/-- `twoVertexParallelGraph` is connected. -/
theorem isConnected_twoVertexParallelGraph : IsConnected twoVertexParallelGraph
  | false => ⟨Quiver.Path.nil⟩
  | true => ⟨Quiver.Hom.toPath (false : twoVertexParallelHom false true)⟩

/-- `twoVertexParallelGraph` is not a tree, since it has two distinct parallel edges from the
root `false` to `true`. -/
theorem not_isTree_twoVertexParallelGraph : ¬ IsTree twoVertexParallelGraph := by
  intro h
  obtain ⟨u⟩ := h (true : Bool)
  have hp : Quiver.Hom.toPath (false : twoVertexParallelHom false true) =
      Quiver.Hom.toPath (true : twoVertexParallelHom false true) :=
    (u.uniq _).trans (u.uniq _).symm
  cases hp

/-- Non-trivial rooted automorphism of `twoVertexParallelGraph` swapping its two parallel edges. -/
def twoVertexSwapAut : RootedAut twoVertexParallelGraph where
  toRootedHom :=
    { toPrefunctor :=
        { obj := id
          map := fun {u v} ↦ match u, v with
            | false, true => Bool.not
            | false, false => id
            | true, false => id
            | true, true => id }
      map_root := rfl }
  invRootedHom :=
    { toPrefunctor :=
        { obj := id
          map := fun {u v} ↦ match u, v with
            | false, true => Bool.not
            | false, false => id
            | true, false => id
            | true, true => id }
      map_root := rfl }
  left_inv := RootedHom.ext (Prefunctor.ext (fun _ ↦ rfl) fun u v e ↦ by
    cases u <;> cases v <;> cases e <;> rfl)
  right_inv := RootedHom.ext (Prefunctor.ext (fun _ ↦ rfl) fun u v e ↦ by
    cases u <;> cases v <;> cases e <;> rfl)

/-- `twoVertexSwapAut` is a non-identity automorphism of `twoVertexParallelGraph`. -/
theorem twoVertexSwapAut_ne_one : twoVertexSwapAut ≠ 1 := by
  intro h
  have hmap := Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor
    (congrArg RootedIso.toRootedHom h)) (X := (false : Bool)) (Y := (true : Bool))
    (false : twoVertexParallelHom false true)
  cases hmap

/-- The universal cover of `twoVertexParallelGraph` is a tree. -/
theorem isTree_universalCover_twoVertexParallelGraph :
    IsTree (universalCover twoVertexParallelGraph) :=
  isTree_universalCover twoVertexParallelGraph

/-- The universal covering projection of `twoVertexParallelGraph` is a covering morphism. -/
theorem isCovering_universalCoverProj_twoVertexParallelGraph :
    IsCovering (universalCoverProj twoVertexParallelGraph) :=
  isCovering_universalCoverProj twoVertexParallelGraph isConnected_twoVertexParallelGraph

/-- `twoVertexParallelGraph` is a covering quotient of its universal covering tree. -/
theorem isCoveringQuotient_twoVertexParallelGraph :
    IsCoveringQuotient (universalCover twoVertexParallelGraph) twoVertexParallelGraph :=
  ⟨⟨universalCoverProj twoVertexParallelGraph,
    isCovering_universalCoverProj_twoVertexParallelGraph⟩⟩

/-- Joint non-vacuity witness: there exist a connected non-tree `A`, a tree `T`, and a covering
morphism `p : T →rq A`. -/
theorem exists_nonTree_connected_universalCover :
    ∃ (A T : RootedGraph.{0, 0}) (p : T →rq A),
      IsConnected A ∧ ¬ IsTree A ∧ IsTree T ∧ IsCovering p :=
  ⟨twoVertexParallelGraph, universalCover twoVertexParallelGraph,
    universalCoverProj twoVertexParallelGraph,
    isConnected_twoVertexParallelGraph,
    not_isTree_twoVertexParallelGraph,
    isTree_universalCover_twoVertexParallelGraph,
    isCovering_universalCoverProj_twoVertexParallelGraph⟩

end Papers.arxiv_2312_03334
