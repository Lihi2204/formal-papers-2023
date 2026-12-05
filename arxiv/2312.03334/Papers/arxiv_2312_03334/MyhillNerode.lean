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

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2312_03334.Automata
public import Papers.arxiv_2312_03334.Covering

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Geometric Myhill–Nerode Theory and Minimal Covering Quotients

Formalization under standard Lean axioms of Sections 4.2, 4.3, and 4.5 (plus Section 1.2
geometrically minimal DFAs and Prop. `\label{GeomMinIntro}`) of Tobias Hartnick and Merlin
Incerti-Medici, *Automorphisms of self-similar trees* (`arXiv:2312.03334`).

## Main declarations & source correspondence
* Sec. 1.2 & 4.3: `IsLocallyFinite`, `IsFiniteGraph`, `IsMinimalGraph`,
  `IsGeometricallyMinimal`, `geometricallyMinimal_underlying_iso`,
  `isGeometricallyMinimal_iff_min_vertices`.
* Sec. 4.2: `nerodeRel`, `ConeType`, `HasFinitelyManyConeTypes`, `SelfSimilarStructure`,
  `liftIdSubtreeIso`, `inducedRigidSelfSimilarStructure`, `inducedMaximalSelfSimilarStructure`,
  `minimalQuotient`, `minimalQuotientProj`, `belkBleakMatucci_tfae`, `IsSelfSimilarTree`.
* Sec. 4.3: `exists_covering_to_minimalQuotient`, `covering_to_minimal_obj_eq`,
  `card_vertices_ge_minimal`, `card_edges_ge_minimal`, `iso_of_card_vertices_eq_minimal`,
  `iso_of_card_edges_eq_minimal`, `roseGraph`, `card_minimalQuotient_ge_two_of_nonregular`,
  `edgeAut`, `edgeAutMulEquivProd`, `aut_eq_edgeAut_of_isMinimal`.
* Sec. 4.5: `IsTypePreserving`, `IsAutRigid`,
  `minimalCanonicalIso`, `minimalRigidSelfSimilarStructure`,
  `isAutRigid_minimalRigidSelfSimilarStructure`, `stateReached_aut_eq_of_isGeometricallyMinimal`,
  `exists_rigid_and_autRigid_selfSimilarStructure`.
* Errata: `\label{example:pathlanguagetree}` ll. 626–629 (`threeVertexForkGraph`);
  `\label{MinCovQ2}`(ii) l. 689 (`threeVertexLeafGraph`).
-/

public section

namespace Papers.arxiv_2312_03334

universe u v w u₁ v₁ u₂ v₂

/-! ### 1. Locally finite and finite graphs, subtree restriction, and edge automorphisms -/

/-- A rooted graph `A` is locally finite if every vertex has finitely many outgoing edges. -/
@[expose] def IsLocallyFinite (A : RootedGraph.{u, v}) : Prop := ∀ v : A, Finite (Quiver.Star v)

/-- A rooted graph `A` is finite if both its vertex type and `Quiver.Total A` are finite. -/
@[expose] def IsFiniteGraph (A : RootedGraph.{u, v}) : Prop := Finite A ∧ Finite (Quiver.Total A)

theorem IsFiniteGraph.finite_vertices {A : RootedGraph.{u, v}} (hA : IsFiniteGraph A) : Finite A :=
  hA.1
theorem IsFiniteGraph.finite_edges {A : RootedGraph.{u, v}} (hA : IsFiniteGraph A) :
    Finite (Quiver.Total A) := hA.2

/-- Canonical equivalence `Quiver.Total A ≃ Σ v : A, Quiver.Star v`. -/
@[expose] def totalEquivSigmaStar (A : RootedGraph.{u, v}) :
    Quiver.Total A ≃ Σ v : A, Quiver.Star v where
  toFun e := ⟨e.left, ⟨e.right, e.hom⟩⟩; invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem totalEquivSigmaStar_apply (A : RootedGraph.{u, v}) (e : Quiver.Total A) :
    totalEquivSigmaStar A e = ⟨e.left, ⟨e.right, e.hom⟩⟩ := rfl

theorem IsFiniteGraph.isLocallyFinite {A : RootedGraph.{u, v}} (hA : IsFiniteGraph A) :
    IsLocallyFinite A := fun v ↦ have : Finite (Quiver.Total A) := hA.2
  Finite.of_injective (fun s : Quiver.Star v ↦ (⟨v, s.1, s.2⟩ : Quiver.Total A))
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

theorem isFiniteGraph_of_finite_of_isLocallyFinite {A : RootedGraph.{u, v}} [Finite A]
    (hloc : IsLocallyFinite A) : IsFiniteGraph A := have : ∀ v : A, Finite (Quiver.Star v) := hloc
  ⟨inferInstance, Finite.of_equiv _ (totalEquivSigmaStar A).symm⟩

theorem isLocallyFinite_universalCover {A : RootedGraph.{u, v}} (hA : IsLocallyFinite A) :
    IsLocallyFinite (universalCover A) := fun x ↦ have : Finite (Quiver.Star x.1) := hA x.1
  Finite.of_equiv (Quiver.Star x.1) (universalCoverStarEquiv A x).symm

theorem isLocallyFinite_inducedSubgraph {A : RootedGraph.{u, v}} (hA : IsLocallyFinite A)
    (v : A) : IsLocallyFinite (A.inducedSubgraph v) := fun u ↦
  have : Finite (Quiver.Star u.1) := hA u.1
  Finite.of_equiv (Quiver.Star u.1) (A.inducedSubgraphStarEquiv v u).symm

theorem isLocallyFinite_of_iso {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) (hA : IsLocallyFinite A) : IsLocallyFinite B := fun b ↦
  have : Finite (Quiver.Star (e.symm.obj b)) := hA _; Finite.of_equiv _ (e.symm.starEquiv b).symm

theorem isConnected_of_iso {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) (hA : IsConnected A) : IsConnected B := fun b ↦
  (hA (e.symm.obj b)).elim fun p ↦
    ⟨(e.toPrefunctor.mapPath p).cast e.obj_root (e.apply_symm_apply b)⟩

theorem isConnected_of_covering {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (hA : IsConnected A) {p : A →rq B} (hp : IsCovering p) : IsConnected B := fun b ↦
  let ⟨a, ha⟩ := hp.1 b; (hA a).elim fun γ ↦ ⟨(p.toPrefunctor.mapPath γ).cast p.map_root ha⟩

/-- The total-edge equivalence induced by a rooted graph isomorphism. -/
@[expose] def RootedIso.totalEquiv {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) : Quiver.Total A ≃ Quiver.Total B :=
  (totalEquivSigmaStar A).trans
    ((Equiv.sigmaCongr e.objEquiv fun v ↦ e.starEquiv v).trans (totalEquivSigmaStar B).symm)

theorem isFiniteGraph_of_iso {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) (hA : IsFiniteGraph A) : IsFiniteGraph B :=
  have : Finite A := hA.1; have : Finite (Quiver.Total A) := hA.2
  ⟨Finite.of_equiv A e.objEquiv, Finite.of_equiv (Quiver.Total A) e.totalEquiv⟩

theorem isFiniteGraph_partialDFA {Q : Type u} {Alph : Type v} [Finite Q] [Finite Alph]
    (A : PartialDFA Q Alph) : IsFiniteGraph A.toRootedGraph :=
  have : Finite A.toRootedGraph.V := show Finite Q from inferInstance
  ⟨inferInstance, Finite.of_injective
    (fun e : Quiver.Total A.toRootedGraph ↦ (e.left, A.inducedLabelling e, e.right))
    (totalLabelling_injective A.isAdmissibleLabelling_inducedLabelling)⟩

theorem isFiniteGraph_inducedSubgraph {A : RootedGraph.{u, v}} (hA : IsFiniteGraph A) (v : A) :
    IsFiniteGraph (A.inducedSubgraph v) :=
  have : Finite A := hA.1; have : Finite (A.inducedSubgraph v) := Subtype.finite
  isFiniteGraph_of_finite_of_isLocallyFinite (isLocallyFinite_inducedSubgraph hA.isLocallyFinite v)

/-- Build a rooted graph isomorphism from a root-preserving vertex equivalence and hom equivs. -/
@[expose] def rootedIsoOfEquiv {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (eV : A ≃ B) (hroot : eV A.root = B.root)
    (eHom : ∀ x y : A, (x ⟶ y) ≃ (eV x ⟶ eV y)) : A ≃rq B where
  toRootedHom := ⟨⟨eV, fun {x y} f ↦ eHom x y f⟩, hroot⟩
  invRootedHom := ⟨⟨eV.symm, fun {x y} f ↦ (eHom (eV.symm x) (eV.symm y)).symm
    (Quiver.homOfEq f (eV.apply_symm_apply x).symm (eV.apply_symm_apply y).symm)⟩,
    by change eV.symm B.root = A.root; rw [← hroot, eV.symm_apply_apply]⟩
  left_inv := RootedHom.ext' eV.symm_apply_apply fun x y f ↦ Papers.arxiv_2312_03334.homEqOfHEq
    (eV.symm_apply_apply x).symm (eV.symm_apply_apply y).symm <| by
      have haux (x' y' : A) (hx : eV x' = eV x) (hy : eV y' = eV y) :
          (eHom x' y').symm (Quiver.homOfEq (eHom x y f) hx.symm hy.symm) ≍ f := by
        obtain rfl := eV.injective hx; obtain rfl := eV.injective hy
        exact heq_of_eq ((eHom x' y').symm_apply_apply f)
      exact haux _ _ (eV.apply_symm_apply _) (eV.apply_symm_apply _)
  right_inv := RootedHom.ext' eV.apply_symm_apply fun x y _ ↦
    (eHom (eV.symm x) (eV.symm y)).apply_symm_apply _

@[simp] theorem rootedIsoOfEquiv_obj {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (eV : A ≃ B) (hroot : eV A.root = B.root) (eHom : ∀ x y : A, (x ⟶ y) ≃ (eV x ⟶ eV y))
    (x : A) : (rootedIsoOfEquiv eV hroot eHom).obj x = eV x := rfl

@[simp] theorem inducedSubgraphOfEq_obj_coe {A : RootedGraph.{u, v}} {u w : A} (h : u = w)
    (x : A.inducedSubgraph u) : ((RootedIso.inducedSubgraphOfEq A h).obj x).1 = x.1 := by
  subst h; rfl

theorem inducedSubgraphOfEq_map_heq {A : RootedGraph.{u, v}} {u w : A} (h : u = w)
    {x y : A.inducedSubgraph u} (e : x ⟶ y) :
    (RootedIso.inducedSubgraphOfEq A h).map e ≍ e := by subst h; rfl

/-- Restriction of `φ : A ≃rq B` to `A.inducedSubgraph u ≃rq B.inducedSubgraph (φ.obj u)`. -/
@[expose] def RootedIso.restrictInduced {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (φ : A ≃rq B) (u : A) : A.inducedSubgraph u ≃rq B.inducedSubgraph (φ.obj u) where
  toRootedHom := φ.toRootedHom.restrictInduced u; invRootedHom := ⟨⟨fun w ↦ ⟨φ.symm.obj w.1,
    w.2.elim fun γ ↦ ⟨(φ.symm.toPrefunctor.mapPath γ).cast (φ.symm_apply_apply u) rfl⟩⟩,
    fun e ↦ φ.symm.map e⟩, Subtype.ext (φ.symm_apply_apply u)⟩
  left_inv := RootedHom.ext' (fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)) fun _ _ e ↦
    Papers.arxiv_2312_03334.homEqOfHEq (V := A.inducedSubgraph u) _ _
      (Quiver.heq_of_homOfEq_ext (V := A) _ _
        (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor φ.left_inv) e))
  right_inv := RootedHom.ext' (fun x ↦ Subtype.ext (φ.apply_symm_apply x.1)) fun _ _ e ↦
    Papers.arxiv_2312_03334.homEqOfHEq (V := B.inducedSubgraph (φ.obj u)) _ _
      (Quiver.heq_of_homOfEq_ext (V := B) _ _
        (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor φ.right_inv) e))

@[simp] theorem RootedIso.restrictInduced_obj_coe {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (φ : A ≃rq B) (u : A) (x : A.inducedSubgraph u) :
    ((φ.restrictInduced u).obj x).1 = φ.obj x.1 := rfl

/-- Canonical isomorphism `(A.inducedSubgraph v).inducedSubgraph u ≃rq A.inducedSubgraph u.1`. -/
@[expose] def inducedSubgraphInducedSubgraphIso (A : RootedGraph.{u, v}) {v : A}
    (u : A.inducedSubgraph v) :
    (A.inducedSubgraph v).inducedSubgraph u ≃rq A.inducedSubgraph u.1 where
  toRootedHom := ⟨⟨fun x ↦ ⟨x.1.1, x.2.elim fun p ↦ ⟨(A.inducedSubgraphIncl v).mapPath p⟩⟩,
    fun e ↦ e⟩, rfl⟩
  invRootedHom := ⟨⟨fun x ↦ ⟨⟨x.1, u.2.elim fun p ↦ x.2.elim fun q ↦ ⟨p.comp q⟩⟩,
    x.2.elim fun q ↦ ⟨RootedGraph.inducedSubgraphLiftPath u q⟩⟩, fun e ↦ e⟩, rfl⟩
  left_inv := RootedHom.ext' (fun _ ↦ rfl) fun _ _ _ ↦ rfl
  right_inv := RootedHom.ext' (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-- Restriction of `φ : T.inducedSubgraph v ≃rq T.inducedSubgraph w` to the subtree at `u`. -/
@[expose] def restrictSubtreeIso (T : RootedGraph.{u, v}) {v w : T}
    (φ : T.inducedSubgraph v ≃rq T.inducedSubgraph w) (u : T.inducedSubgraph v) :
    T.inducedSubgraph u.1 ≃rq T.inducedSubgraph (φ.obj u).1 :=
  (inducedSubgraphInducedSubgraphIso T u).symm.trans
    ((φ.restrictInduced u).trans (inducedSubgraphInducedSubgraphIso T (φ.obj u)))

@[simp] theorem restrictSubtreeIso_obj_val (T : RootedGraph.{u, v}) {v w : T}
    (φ : T.inducedSubgraph v ≃rq T.inducedSubgraph w) (u : T.inducedSubgraph v)
    (x : T.inducedSubgraph u.1) : ((restrictSubtreeIso T φ u).obj x).1 =
      (φ.obj ⟨x.1, u.2.elim fun p ↦ x.2.elim fun q ↦ ⟨p.comp q⟩⟩).1 := rfl

/-- Outgoing-edge map `Quiver.Star v₁ → Quiver.Star v₂` induced by a rooted isomorphism
`φ : T.inducedSubgraph v₁ ≃rq T.inducedSubgraph v₂`. -/
@[expose] protected def starMapOfSubtreeIso {T : RootedGraph.{u, v}} {v₁ v₂ : T}
    (φ : T.inducedSubgraph v₁ ≃rq T.inducedSubgraph v₂) (s : Quiver.Star v₁) : Quiver.Star v₂ :=
  ⟨(φ.obj ⟨s.1, ⟨s.2.toPath⟩⟩).1, Quiver.homOfEq (V := T.inducedSubgraph v₂)
    (φ.map (s.2 : _ ⟶ ⟨s.1, ⟨s.2.toPath⟩⟩)) φ.obj_root rfl⟩

protected theorem starMapOfSubtreeIso_inv {T : RootedGraph.{u, v}} {v₁ v₂ : T}
    (φ : T.inducedSubgraph v₁ ≃rq T.inducedSubgraph v₂) (s : Quiver.Star v₁) :
    Papers.arxiv_2312_03334.starMapOfSubtreeIso φ.symm
      (Papers.arxiv_2312_03334.starMapOfSubtreeIso φ s) = s := by
  rcases s with ⟨w, e⟩
  let u : T.inducedSubgraph v₁ := ⟨w, ⟨e.toPath⟩⟩; let e₀ : (T.inducedSubgraph v₁).root ⟶ u := e
  refine Sigma.ext (congrArg Subtype.val (φ.symm_apply_apply u)) ?_
  dsimp only [Papers.arxiv_2312_03334.starMapOfSubtreeIso]
  refine (Quiver.homOfEq_heq (V := T.inducedSubgraph v₁) _ _ _).trans ?_
  change φ.symm.toPrefunctor.map
    (Quiver.homOfEq (V := T.inducedSubgraph v₂) (φ.map e₀) φ.obj_root rfl) ≍ e
  rw [Prefunctor.homOfEq_map]
  exact (Quiver.homOfEq_heq (V := T.inducedSubgraph v₁) _ _ _).trans
    (Quiver.heq_of_homOfEq_ext (V := T.inducedSubgraph v₁) _ _
      (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor φ.left_inv) e₀))

/-- Outgoing-edge equivalence `Quiver.Star v₁ ≃ Quiver.Star v₂` induced by
`φ : T.inducedSubgraph v₁ ≃rq T.inducedSubgraph v₂`. -/
@[expose] def starEquivOfInducedSubgraphIso {T : RootedGraph.{u, v}} {v₁ v₂ : T}
    (φ : T.inducedSubgraph v₁ ≃rq T.inducedSubgraph v₂) : Quiver.Star v₁ ≃ Quiver.Star v₂ where
  toFun := Papers.arxiv_2312_03334.starMapOfSubtreeIso φ
  invFun := Papers.arxiv_2312_03334.starMapOfSubtreeIso φ.symm
  left_inv := Papers.arxiv_2312_03334.starMapOfSubtreeIso_inv φ
  right_inv := Papers.arxiv_2312_03334.starMapOfSubtreeIso_inv φ.symm

theorem starEquivOfInducedSubgraphIso_apply_fst {T : RootedGraph.{u, v}} {v₁ v₂ : T}
    (φ : T.inducedSubgraph v₁ ≃rq T.inducedSubgraph v₂) (s : Quiver.Star v₁) :
    (starEquivOfInducedSubgraphIso φ s).1 = (φ.obj ⟨s.1, ⟨s.2.toPath⟩⟩).1 := rfl

/-- Vertex action `RootedAut A →* Equiv.Perm A` (Remark `\label{EdgeAutomorphisms}`). -/
@[expose] def autVertexAction (A : RootedGraph.{u, v}) : RootedAut A →* Equiv.Perm A where
  toFun g := g.objEquiv; map_one' := Equiv.ext fun _ ↦ rfl; map_mul' _ _ := Equiv.ext fun _ ↦ rfl

@[simp] theorem autVertexAction_apply (A : RootedGraph.{u, v}) (g : RootedAut A) (v : A) :
    autVertexAction A g v = g.obj v := rfl

/-- The normal subgroup `\Aut_0(A)` of edge automorphisms (Remark `\label{EdgeAutomorphisms}`). -/
@[expose] def edgeAut (A : RootedGraph.{u, v}) : Subgroup (RootedAut A) := (autVertexAction A).ker

@[simp] theorem mem_edgeAut_iff {A : RootedGraph.{u, v}} {g : RootedAut A} :
    g ∈ edgeAut A ↔ ∀ v : A, g.obj v = v := Equiv.ext_iff

theorem mem_edgeAut_iff_obj_eq_id {A : RootedGraph.{u, v}} {g : RootedAut A} :
    g ∈ edgeAut A ↔ g.obj = id := by rw [mem_edgeAut_iff, funext_iff]; rfl

/-- Isomorphism `∏_{q₁, q₂} Sym(q₁ ⟶ q₂) ≃* \Aut_0(A)` (Remark `\label{EdgeAutomorphisms}`). -/
def edgeAutMulEquivProd (A : RootedGraph.{u, v}) :
    (∀ q₁ q₂ : A, Equiv.Perm (q₁ ⟶ q₂)) ≃* edgeAut A where
  toFun σ := ⟨{
    toRootedHom := ⟨⟨id, fun {q₁ q₂} e ↦ σ q₁ q₂ e⟩, rfl⟩
    invRootedHom := ⟨⟨id, fun {q₁ q₂} e ↦ (σ q₁ q₂).symm e⟩, rfl⟩
    left_inv := RootedHom.ext' (fun _ ↦ rfl) fun q₁ q₂ e ↦ (σ q₁ q₂).symm_apply_apply e
    right_inv := RootedHom.ext' (fun _ ↦ rfl) fun q₁ q₂ e ↦ (σ q₁ q₂).apply_symm_apply e },
    (mem_edgeAut_iff).mpr fun _ ↦ rfl⟩
  invFun g q₁ q₂ :=
    let hobj := (mem_edgeAut_iff).mp g.2
    let hinv (v : A) : g.1.symm.obj v = v := by simpa only [hobj v] using g.1.symm_apply_apply v
    { toFun := fun e ↦ Quiver.homOfEq (g.1.map e) (hobj q₁) (hobj q₂)
      invFun := fun e ↦ Quiver.homOfEq (g.1.symm.map e) (hinv q₁) (hinv q₂)
      left_inv := fun e ↦ eq_of_heq <| (Quiver.homOfEq_heq _ _ _).trans <| by
        change g.1.symm.toPrefunctor.map (Quiver.homOfEq (g.1.map e) (hobj q₁) (hobj q₂)) ≍ e
        rw [Prefunctor.homOfEq_map]
        exact (Quiver.homOfEq_heq _ _ _).trans (Quiver.heq_of_homOfEq_ext _ _
          (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor g.1.left_inv) e))
      right_inv := fun e ↦ eq_of_heq <| (Quiver.homOfEq_heq _ _ _).trans <| by
        change g.1.toPrefunctor.map (Quiver.homOfEq (g.1.symm.map e) (hinv q₁) (hinv q₂)) ≍ e
        rw [Prefunctor.homOfEq_map]
        exact (Quiver.homOfEq_heq _ _ _).trans (Quiver.heq_of_homOfEq_ext _ _
          (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor g.1.right_inv) e)) }
  left_inv _ := by ext _ _ _; rfl
  right_inv g := Subtype.ext <| RootedIso.ext' <|
    RootedHom.ext' (fun v ↦ ((mem_edgeAut_iff).mp g.2 v).symm) fun q₁ q₂ _ ↦
      Papers.arxiv_2312_03334.homEqOfHEq ((mem_edgeAut_iff).mp g.2 q₁)
        ((mem_edgeAut_iff).mp g.2 q₂) (Quiver.homOfEq_heq _ _ _)
  map_mul' _ _ := Subtype.ext <| RootedIso.ext' <| RootedHom.ext' (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-! ### 2. Cone types, self-similar structures, minimal quotients, and Belk–Bleak–Matucci -/

/-- Geometric Nerode congruence: `v ≡ w` iff `T.inducedSubgraph v ≃rq T.inducedSubgraph w`. -/
@[expose] def nerodeRel (T : RootedGraph.{u, v}) (v w : T) : Prop :=
  Nonempty (T.inducedSubgraph v ≃rq T.inducedSubgraph w)

@[simp] theorem nerodeRel_iff (T : RootedGraph.{u, v}) (v w : T) :
    nerodeRel T v w ↔ Nonempty (T.inducedSubgraph v ≃rq T.inducedSubgraph w) := Iff.rfl

theorem nerodeRel_equivalence (T : RootedGraph.{u, v}) : Equivalence (nerodeRel T) where
  refl v := ⟨RootedIso.refl (T.inducedSubgraph v)⟩; symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
  trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩

/-- The `Setoid` of `nerodeRel T` on vertices of `T`. -/
@[expose] def nerodeSetoid (T : RootedGraph.{u, v}) : Setoid T where
  r := nerodeRel T; iseqv := nerodeRel_equivalence T

/-- The type of cone types of `T` (`Quotient (nerodeSetoid T)`). -/
abbrev ConeType (T : RootedGraph.{u, v}) : Type u := Quotient (nerodeSetoid T)

theorem coneType_eq_iff {T : RootedGraph.{u, v}} {v w : T} :
    (⟦v⟧ : ConeType T) = ⟦w⟧ ↔ nerodeRel T v w := Quotient.eq (r := nerodeSetoid T)

/-- `T` has finitely many cone types if `ConeType T` is finite. -/
@[expose] def HasFinitelyManyConeTypes (T : RootedGraph.{u, v}) : Prop := Finite (ConeType T)

/-- A self-similar structure on `T` satisfying (M0)–(M3) (Def. `\label{def:selfsimilartree}`). -/
structure SelfSimilarStructure (T : RootedGraph.{u, v}) : Type (max u v (w + 1)) where
  /-- The finite non-empty set of vertex types `M`. -/
  Types : Type w
  /-- Finiteness of `Types`. -/
  [finite_types : Finite Types]
  /-- Non-emptiness of `Types`. -/
  [nonempty_types : Nonempty Types]
  /-- The vertex type assignment `V(T) → Types`. -/
  typeOf : T → Types
  /-- Distinguished subtree isomorphisms `\Mor(u, v)` for same-type vertices. -/
  mor : ∀ u v : T, typeOf u = typeOf v → Set (T.inducedSubgraph u ≃rq T.inducedSubgraph v)
  /-- Non-emptiness of `\Mor(u, v)`. -/
  mor_nonempty : ∀ u v (h : typeOf u = typeOf v), (mor u v h).Nonempty
  /-- Axiom (M0): morphisms preserve vertex types on the entire subtree. -/
  map_typeOf : ∀ {u v : T} {φ} (h : typeOf u = typeOf v), φ ∈ mor u v h →
    ∀ u' : T.inducedSubgraph u, typeOf u'.1 = typeOf (φ.obj u').1
  /-- Axiom (M1): closure under inverses. -/
  symm_mem : ∀ {u v : T} {φ} (h : typeOf u = typeOf v), φ ∈ mor u v h → φ.symm ∈ mor v u h.symm
  /-- Axiom (M2): closure under composition. -/
  comp_mem : ∀ {u v z : T} {φ ψ} (h₁ : typeOf u = typeOf v) (h₂ : typeOf v = typeOf z),
    φ ∈ mor u v h₁ → ψ ∈ mor v z h₂ → ψ.comp φ ∈ mor u z (h₁.trans h₂)
  /-- Axiom (M3): closure under restriction to subtrees. -/
  restrict_mem : ∀ {v z : T} {φ} (h : typeOf v = typeOf z) (hφ : φ ∈ mor v z h)
    (u : T.inducedSubgraph v), restrictSubtreeIso T φ u ∈ mor u.1 (φ.obj u).1 (map_typeOf h hφ u)

/-- A self-similar structure `S` is rigid if `|\Mor(u, v)| ≤ 1` for all same-type `u, v`. -/
@[expose] def SelfSimilarStructure.IsRigid {T : RootedGraph.{u, v}}
    (S : SelfSimilarStructure.{u, v, w} T) : Prop :=
  ∀ u v (h : S.typeOf u = S.typeOf v), (S.mor u v h).Subsingleton

private theorem restrictInduced_conj_cancel {T₁ : RootedGraph.{u₁, v₁}} {T₂ : RootedGraph.{u₂, v₂}}
    (φ : T₁ ≃rq T₂) {u v : T₁} (ξ : T₁.inducedSubgraph u ≃rq T₁.inducedSubgraph v) :
    (φ.restrictInduced v).invRootedHom.comp (((φ.restrictInduced v).toRootedHom.comp
      (ξ.toRootedHom.comp (φ.restrictInduced u).invRootedHom)).comp
      (φ.restrictInduced u).toRootedHom) = ξ.toRootedHom := by
  simp only [RootedHom.comp_assoc, RootedIso.left_inv, RootedHom.comp_id]
  rw [← RootedHom.comp_assoc, RootedIso.left_inv, RootedHom.id_comp]

private theorem restrictInduced_conj_symm_cancel {T₁ : RootedGraph.{u₁, v₁}}
    {T₂ : RootedGraph.{u₂, v₂}} (φ : T₁ ≃rq T₂) {u v : T₁}
    (ξ : T₂.inducedSubgraph (φ.obj u) ≃rq T₂.inducedSubgraph (φ.obj v)) :
    (φ.restrictInduced v).comp (((φ.restrictInduced v).symm.comp
      (ξ.comp (φ.restrictInduced u))).comp (φ.restrictInduced u).symm) = ξ := by
  apply RootedIso.ext'; simp only [RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom,
    RootedHom.comp_assoc, RootedIso.right_inv, RootedHom.comp_id]
  rw [← RootedHom.comp_assoc, RootedIso.right_inv, RootedHom.id_comp]

private theorem transport_restrict_eq {T₁ : RootedGraph.{u₁, v₁}} {T₂ : RootedGraph.{u₂, v₂}}
    (φ : T₁ ≃rq T₂) {v z : T₁} (ψ : T₁.inducedSubgraph v ≃rq T₁.inducedSubgraph z)
    (u : T₁.inducedSubgraph v)
    (hobj : (((φ.restrictInduced z).comp (ψ.comp (φ.restrictInduced v).symm)).obj
      ((φ.restrictInduced v).obj u)).1 = φ.obj (ψ.obj u).1) :
    (φ.restrictInduced (ψ.obj u).1).comp
        ((restrictSubtreeIso T₁ ψ u).comp (φ.restrictInduced u.1).symm) =
      (RootedIso.inducedSubgraphOfEq T₂ hobj).comp (restrictSubtreeIso T₂
        ((φ.restrictInduced z).comp (ψ.comp (φ.restrictInduced v).symm))
        ((φ.restrictInduced v).obj u)) := by
  apply RootedIso.ext'
  have hsub (x : T₂.inducedSubgraph (φ.obj u.1)) : ((φ.restrictInduced (ψ.obj u).1).comp
      ((restrictSubtreeIso T₁ ψ u).comp (φ.restrictInduced u.1).symm)).obj x =
      ((RootedIso.inducedSubgraphOfEq T₂ hobj).comp (restrictSubtreeIso T₂
        ((φ.restrictInduced z).comp (ψ.comp (φ.restrictInduced v).symm))
        ((φ.restrictInduced v).obj u))).obj x :=
    Subtype.ext <| by
      change _ = ((RootedIso.inducedSubgraphOfEq T₂ hobj).obj _).1
      rw [inducedSubgraphOfEq_obj_coe]; rfl
  exact RootedHom.ext' hsub fun x y e ↦ Papers.arxiv_2312_03334.homEqOfHEq
    (V := T₂.inducedSubgraph (φ.obj (ψ.obj u).1)) (hsub x).symm (hsub y).symm
    (inducedSubgraphOfEq_map_heq hobj ((restrictSubtreeIso T₂
      ((φ.restrictInduced z).comp (ψ.comp (φ.restrictInduced v).symm))
      ((φ.restrictInduced v).obj u)).map e)).symm

/-- Transport a self-similar structure back along a rooted graph isomorphism `φ : T₁ ≃rq T₂`. -/
@[expose] def SelfSimilarStructure.transport {T₁ : RootedGraph.{u₁, v₁}}
    {T₂ : RootedGraph.{u₂, v₂}} (φ : T₁ ≃rq T₂)
    (S : SelfSimilarStructure.{u₂, v₂, w} T₂) : SelfSimilarStructure.{u₁, v₁, w} T₁ where
  Types := S.Types; finite_types := S.finite_types; nonempty_types := S.nonempty_types
  typeOf v := S.typeOf (φ.obj v)
  mor u v h := { ψ | (φ.restrictInduced v).comp (ψ.comp (φ.restrictInduced u).symm) ∈
    S.mor (φ.obj u) (φ.obj v) h }
  mor_nonempty u v h := let ⟨ξ, hξ⟩ := S.mor_nonempty (φ.obj u) (φ.obj v) h
    ⟨(φ.restrictInduced v).symm.comp (ξ.comp (φ.restrictInduced u)),
      by simpa only [Set.mem_ofPred_eq, restrictInduced_conj_symm_cancel] using hξ⟩
  map_typeOf := fun {u v ψ} h hψ u' ↦ by
    have hobj : (((φ.restrictInduced v).comp (ψ.comp (φ.restrictInduced u).symm)).obj
        ((φ.restrictInduced u).obj u')).1 = φ.obj (ψ.obj u').1 := by
      change φ.obj (ψ.obj ((φ.restrictInduced u).symm.obj ((φ.restrictInduced u).obj u'))).1 = _
      rw [RootedIso.symm_apply_apply]
    simpa only [RootedIso.restrictInduced_obj_coe, hobj] using
      S.map_typeOf h hψ ((φ.restrictInduced u).obj u')
  symm_mem := fun {u v ψ} h hψ ↦ by
    have hEq : ((φ.restrictInduced v).comp (ψ.comp (φ.restrictInduced u).symm)).symm =
        (φ.restrictInduced u).comp (ψ.symm.comp (φ.restrictInduced v).symm) :=
      RootedIso.ext' (by simp [RootedHom.comp_assoc])
    simpa only [Set.mem_ofPred_eq, ← hEq] using S.symm_mem h hψ
  comp_mem := fun {u v z ψ₁ ψ₂} h₁ h₂ hψ₁ hψ₂ ↦ by
    have hEq : ((φ.restrictInduced z).comp (ψ₂.comp (φ.restrictInduced v).symm)).comp
        ((φ.restrictInduced v).comp (ψ₁.comp (φ.restrictInduced u).symm)) =
        (φ.restrictInduced z).comp ((ψ₂.comp ψ₁).comp (φ.restrictInduced u).symm) := by
      apply RootedIso.ext'; simp only [RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom,
        RootedHom.comp_assoc]; congr 1; congr 1
      rw [← RootedHom.comp_assoc (φ.restrictInduced v).invRootedHom, RootedIso.left_inv,
        RootedHom.id_comp]
    simpa only [Set.mem_ofPred_eq, ← hEq] using S.comp_mem h₁ h₂ hψ₁ hψ₂
  restrict_mem := fun {v z ψ} h hψ u ↦ by
    have hres := S.restrict_mem h hψ ((φ.restrictInduced v).obj u)
    have hobj : (((φ.restrictInduced z).comp (ψ.comp (φ.restrictInduced v).symm)).obj
        ((φ.restrictInduced v).obj u)).1 = φ.obj (ψ.obj u).1 := by
      change φ.obj (ψ.obj ((φ.restrictInduced v).symm.obj ((φ.restrictInduced v).obj u))).1 = _
      rw [RootedIso.symm_apply_apply]
    have hcast : ∀ {a b : T₂} (hab : a = b)
        (ξ : T₂.inducedSubgraph (φ.obj u.1) ≃rq T₂.inducedSubgraph a)
        (h₁ : S.typeOf (φ.obj u.1) = S.typeOf a) (h₂ : S.typeOf (φ.obj u.1) = S.typeOf b),
        ξ ∈ S.mor _ a h₁ → (RootedIso.inducedSubgraphOfEq T₂ hab).comp ξ ∈ S.mor _ b h₂ := by
      rintro a _ rfl ξ h₁ _ hξ
      simpa only [show (RootedIso.inducedSubgraphOfEq T₂ (rfl : a = a)).comp ξ = ξ from
        RootedIso.ext' (RootedHom.id_comp _)] using hξ
    change ((φ.restrictInduced (ψ.obj u).1).comp
      ((restrictSubtreeIso T₁ ψ u).comp (φ.restrictInduced u.1).symm)) ∈ S.mor _ _ _
    rw [transport_restrict_eq φ ψ u hobj]
    exact hcast hobj _ (S.map_typeOf h hψ ((φ.restrictInduced v).obj u))
      (S.map_typeOf h hψ ((φ.restrictInduced v).obj u) ▸ congrArg S.typeOf hobj) hres

theorem SelfSimilarStructure.IsRigid.transport {T₁ : RootedGraph.{u₁, v₁}}
    {T₂ : RootedGraph.{u₂, v₂}} (φ : T₁ ≃rq T₂) {S : SelfSimilarStructure.{u₂, v₂, w} T₂}
    (hS : S.IsRigid) : (S.transport φ).IsRigid := fun u v h ψ₁ hψ₁ ψ₂ hψ₂ ↦ by
  apply RootedIso.ext'
  rw [← restrictInduced_conj_cancel φ ψ₁, ← restrictInduced_conj_cancel φ ψ₂]
  exact congrArg (fun ζ ↦ (φ.restrictInduced v).invRootedHom.comp
    (ζ.comp (φ.restrictInduced u).toRootedHom))
    (congrArg RootedIso.toRootedHom (hS (φ.obj u) (φ.obj v) h hψ₁ hψ₂))

/-! #### Lifting subtree isomorphisms and induced self-similar structures -/

theorem isCovering_restrictInduced_of_isCovering {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} {p : A →rq B} (hp : IsCovering p) (v : A) :
    IsCovering (p.restrictInduced v) := by
  refine (isCovering_iff_star_bijective_of_isConnected (p.restrictInduced v)
    (isConnected_inducedSubgraph B _)).mpr fun w ↦ ?_
  have hcomm : (B.inducedSubgraphStarEquiv (p.obj v) ((p.restrictInduced v).obj w) ∘
      (p.restrictInduced v).toPrefunctor.star w) =
      (p.toPrefunctor.star w.1 ∘ A.inducedSubgraphStarEquiv v w) := by ext ⟨_, _⟩ <;> rfl
  exact (Function.Bijective.of_comp_iff' (B.inducedSubgraphStarEquiv _ _).bijective _).mp
    (hcomm ▸ (hp.star_bijective w.1).comp (A.inducedSubgraphStarEquiv v w).bijective)

theorem existsUnique_lift_subtreeIso_of_covering {T : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π)
    (v w : T) (g₀ : B.inducedSubgraph (π.obj v) ≃rq B.inducedSubgraph (π.obj w)) :
    ∃! φ : T.inducedSubgraph v ≃rq T.inducedSubgraph w,
      (π.restrictInduced w).comp φ.toRootedHom = g₀.toRootedHom.comp (π.restrictInduced v) := by
  have hcov_v := g₀.isCovering.comp (isCovering_restrictInduced_of_isCovering hπ v)
  have hcov_w := isCovering_restrictInduced_of_isCovering hπ w
  obtain ⟨α, hα⟩ :=
    unique_tree_covering (isConnected_inducedSubgraph B _) (hT.inducedSubgraph v) _ hcov_v
  obtain ⟨β, hβ⟩ :=
    unique_tree_covering (isConnected_inducedSubgraph B _) (hT.inducedSubgraph w) _ hcov_w
  have hcomm : (π.restrictInduced w).comp (α.trans β.symm).toRootedHom =
      g₀.toRootedHom.comp (π.restrictInduced v) := by
    have h2 : (π.restrictInduced w).comp β.invRootedHom = universalCoverProj _ := by
      rw [← hβ, RootedHom.comp_assoc, β.right_inv, RootedHom.comp_id]
    change (π.restrictInduced w).comp (β.invRootedHom.comp α.toRootedHom) = _
    rw [← RootedHom.comp_assoc, h2]; exact hα
  exact ⟨α.trans β.symm, hcomm, fun φ' hφ' ↦ RootedIso.toRootedHom_injective <|
    eq_of_comp_eq_of_hasUPLP (isConnected_inducedSubgraph T v) hcov_w.2 (hφ'.trans hcomm.symm)⟩

/-- Transport an edge automorphism across equal base vertices. -/
protected def conjEdgeAut (B : RootedGraph.{u, v}) {q₁ q₂ : B} (h : q₁ = q₂)
    (ψ : edgeAut (B.inducedSubgraph q₁)) : edgeAut (B.inducedSubgraph q₂) := by subst h; exact ψ

@[simp] private theorem conjEdgeAut_one (B : RootedGraph.{u, v}) {q₁ q₂ : B} (h : q₁ = q₂) :
    Papers.arxiv_2312_03334.conjEdgeAut B h 1 = 1 := by subst h; rfl

/-- Restriction of an edge automorphism on `B_q` to an edge automorphism on `B_{u.1}`. -/
protected def restrictEdgeAut (B : RootedGraph.{u, v}) {q : B}
    (ψ : edgeAut (B.inducedSubgraph q)) (u : B.inducedSubgraph q) :
    edgeAut (B.inducedSubgraph u.1) :=
  edgeAutMulEquivProd (B.inducedSubgraph u.1) fun x y ↦
    (edgeAutMulEquivProd (B.inducedSubgraph q)).symm ψ
      ⟨x.1, u.2.elim fun p ↦ x.2.elim fun r ↦ ⟨p.comp r⟩⟩
      ⟨y.1, u.2.elim fun p ↦ y.2.elim fun r ↦ ⟨p.comp r⟩⟩

/-- Unique lift of an edge automorphism `ψ ∈ edgeAut (B.inducedSubgraph (π.obj v))` along a
covering `π : T →rq B` from a tree `T` whenever `π.obj v = π.obj w`. -/
noncomputable def liftEdgeAutOfCovering {T : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) {v w : T} (h : π.obj v = π.obj w)
    (ψ : edgeAut (B.inducedSubgraph (π.obj v))) : T.inducedSubgraph v ≃rq T.inducedSubgraph w :=
  (existsUnique_lift_subtreeIso_of_covering hT hπ v w
    ((RootedIso.inducedSubgraphOfEq B h).comp ψ.1)).choose

protected theorem liftEdgeAutOfCovering_spec {T : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) {v w : T} (h : π.obj v = π.obj w)
    (ψ : edgeAut (B.inducedSubgraph (π.obj v))) :
    (π.restrictInduced w).comp (liftEdgeAutOfCovering hT hπ h ψ).toRootedHom =
      ((RootedIso.inducedSubgraphOfEq B h).comp ψ.1).toRootedHom.comp (π.restrictInduced v) :=
  (existsUnique_lift_subtreeIso_of_covering hT hπ v w _).choose_spec.1

protected theorem liftEdgeAutOfCovering_unique {T : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) {v w : T} (h : π.obj v = π.obj w)
    (ψ : edgeAut (B.inducedSubgraph (π.obj v))) {φ : T.inducedSubgraph v ≃rq T.inducedSubgraph w}
    (hφ : (π.restrictInduced w).comp φ.toRootedHom =
      ((RootedIso.inducedSubgraphOfEq B h).comp ψ.1).toRootedHom.comp (π.restrictInduced v)) :
    φ = liftEdgeAutOfCovering hT hπ h ψ :=
  (existsUnique_lift_subtreeIso_of_covering hT hπ v w _).choose_spec.2 φ hφ

protected theorem liftEdgeAutOfCovering_obj {T : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) {v w : T} (h : π.obj v = π.obj w)
    (ψ : edgeAut (B.inducedSubgraph (π.obj v))) (u : T.inducedSubgraph v) :
    π.obj u.1 = π.obj ((liftEdgeAutOfCovering hT hπ h ψ).obj u).1 := by
  have hspec := congrArg (fun ξ ↦ (ξ.obj u).1)
    (Papers.arxiv_2312_03334.liftEdgeAutOfCovering_spec hT hπ h ψ)
  have hψ : ψ.1.obj ((π.restrictInduced v).obj u) = (π.restrictInduced v).obj u :=
    (mem_edgeAut_iff).mp ψ.2 _
  change π.obj ((liftEdgeAutOfCovering hT hπ h ψ).obj u).1 =
    ((RootedIso.inducedSubgraphOfEq B h).obj (ψ.1.obj ((π.restrictInduced v).obj u))).1 at hspec
  rw [hψ, inducedSubgraphOfEq_obj_coe] at hspec; exact hspec.symm

protected theorem liftEdgeAutOfCovering_symm {T : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) {v w : T} (h : π.obj v = π.obj w)
    (ψ : edgeAut (B.inducedSubgraph (π.obj v))) : (liftEdgeAutOfCovering hT hπ h ψ).symm =
      liftEdgeAutOfCovering hT hπ h.symm (Papers.arxiv_2312_03334.conjEdgeAut B h ψ⁻¹) := by
  refine Papers.arxiv_2312_03334.liftEdgeAutOfCovering_unique hT hπ h.symm _ ?_
  have hinv_eq : ∀ {q₁ q₂ : B} (hq : q₁ = q₂) (ξ : edgeAut (B.inducedSubgraph q₁)),
      ((RootedIso.inducedSubgraphOfEq B hq.symm).comp
        (Papers.arxiv_2312_03334.conjEdgeAut B hq ξ⁻¹).1).toRootedHom =
        ((RootedIso.inducedSubgraphOfEq B hq).comp ξ.1).invRootedHom := by rintro _ _ rfl _; rfl
  let φ := liftEdgeAutOfCovering hT hπ h ψ; let g := (RootedIso.inducedSubgraphOfEq B h).comp ψ.1
  have h1 : (π.restrictInduced v).comp φ.symm.toRootedHom =
      (g.invRootedHom.comp (g.toRootedHom.comp (π.restrictInduced v))).comp φ.invRootedHom := by
    rw [← RootedHom.comp_assoc g.invRootedHom, g.left_inv, RootedHom.id_comp]; rfl
  rw [hinv_eq h ψ, h1, ← Papers.arxiv_2312_03334.liftEdgeAutOfCovering_spec hT hπ h ψ,
    RootedHom.comp_assoc g.invRootedHom, RootedHom.comp_assoc (π.restrictInduced w),
    φ.right_inv, RootedHom.comp_id]

protected theorem liftEdgeAutOfCovering_comp {T : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) {u v z : T}
    (h₁ : π.obj u = π.obj v) (h₂ : π.obj v = π.obj z)
    (ψ₁ : edgeAut (B.inducedSubgraph (π.obj u))) (ψ₂ : edgeAut (B.inducedSubgraph (π.obj v))) :
    (liftEdgeAutOfCovering hT hπ h₂ ψ₂).comp (liftEdgeAutOfCovering hT hπ h₁ ψ₁) =
      liftEdgeAutOfCovering hT hπ (h₁.trans h₂)
        (Papers.arxiv_2312_03334.conjEdgeAut B h₁.symm ψ₂ * ψ₁) := by
  refine Papers.arxiv_2312_03334.liftEdgeAutOfCovering_unique hT hπ (h₁.trans h₂) _ ?_
  have hcomp_eq : ∀ {q₁ q₂ q₃ : B} (hq₁ : q₁ = q₂) (hq₂ : q₂ = q₃)
      (ξ₁ : edgeAut (B.inducedSubgraph q₁)) (ξ₂ : edgeAut (B.inducedSubgraph q₂)),
      ((RootedIso.inducedSubgraphOfEq B (hq₁.trans hq₂)).comp
        (Papers.arxiv_2312_03334.conjEdgeAut B hq₁.symm ξ₂ * ξ₁).1).toRootedHom =
        ((RootedIso.inducedSubgraphOfEq B hq₂).comp ξ₂.1).toRootedHom.comp
          ((RootedIso.inducedSubgraphOfEq B hq₁).comp ξ₁.1).toRootedHom := by
    rintro _ _ _ rfl rfl _ _; rfl
  rw [hcomp_eq h₁ h₂ ψ₁ ψ₂, RootedHom.comp_assoc,
    ← Papers.arxiv_2312_03334.liftEdgeAutOfCovering_spec hT hπ h₁ ψ₁,
    ← RootedHom.comp_assoc, ← Papers.arxiv_2312_03334.liftEdgeAutOfCovering_spec hT hπ h₂ ψ₂,
    RootedHom.comp_assoc]; rfl

protected theorem liftEdgeAutOfCovering_restrict {T : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) {v w : T}
    (h : π.obj v = π.obj w) (ψ : edgeAut (B.inducedSubgraph (π.obj v)))
    (u : T.inducedSubgraph v) :
    restrictSubtreeIso T (liftEdgeAutOfCovering hT hπ h ψ) u =
      liftEdgeAutOfCovering hT hπ (Papers.arxiv_2312_03334.liftEdgeAutOfCovering_obj hT hπ h ψ u)
        (Papers.arxiv_2312_03334.restrictEdgeAut B ψ ((π.restrictInduced v).obj u)) := by
  let ψ_res := Papers.arxiv_2312_03334.restrictEdgeAut B ψ ((π.restrictInduced v).obj u)
  have hu := Papers.arxiv_2312_03334.liftEdgeAutOfCovering_obj hT hπ h ψ u
  refine Papers.arxiv_2312_03334.liftEdgeAutOfCovering_unique hT hπ hu ψ_res ?_
  have hobj (z : T.inducedSubgraph u.1) :
      (π.restrictInduced ((liftEdgeAutOfCovering hT hπ h ψ).obj u).1).obj
        ((restrictSubtreeIso T (liftEdgeAutOfCovering hT hπ h ψ) u).obj z) =
      ((RootedIso.inducedSubgraphOfEq B hu).comp ψ_res.1).obj ((π.restrictInduced u.1).obj z) :=
    Subtype.ext <| by
      have hψz : ψ_res.1.obj ((π.restrictInduced u.1).obj z) = (π.restrictInduced u.1).obj z :=
        (mem_edgeAut_iff).mp ψ_res.2 _
      change π.obj ((restrictSubtreeIso T _ u).obj z).1 =
        ((RootedIso.inducedSubgraphOfEq B hu).obj (ψ_res.1.obj ((π.restrictInduced u.1).obj z))).1
      rw [hψz, inducedSubgraphOfEq_obj_coe, restrictSubtreeIso_obj_val]
      exact (Papers.arxiv_2312_03334.liftEdgeAutOfCovering_obj hT hπ h ψ ⟨z.1, _⟩).symm
  refine RootedHom.ext' hobj fun x y e ↦ ?_
  let x' : T.inducedSubgraph v := ⟨x.1, u.2.elim fun p ↦ x.2.elim fun q ↦ ⟨p.comp q⟩⟩
  let y' : T.inducedSubgraph v := ⟨y.1, u.2.elim fun p ↦ y.2.elim fun q ↦ ⟨p.comp q⟩⟩
  let e' : x' ⟶ y' := e
  have hmap := Quiver.heq_of_homOfEq_ext _ _ (Prefunctor.congr_hom (congrArg RootedHom.toPrefunctor
    (Papers.arxiv_2312_03334.liftEdgeAutOfCovering_spec hT hπ h ψ)) (X := x') (Y := y') e')
  have hψ_heq : ψ_res.1.map ((π.restrictInduced u.1).map e) ≍
      ψ.1.map ((π.restrictInduced v).map e') :=
    Quiver.homOfEq_heq (V := B.inducedSubgraph (π.obj v)) _ _ _
  exact Papers.arxiv_2312_03334.homEqOfHEq
    (V := B.inducedSubgraph (π.obj ((liftEdgeAutOfCovering hT hπ h ψ).obj u).1))
    (hobj x).symm (hobj y).symm (hmap.trans ((inducedSubgraphOfEq_map_heq h _).trans
      (hψ_heq.symm.trans (inducedSubgraphOfEq_map_heq hu _).symm)))

/-- Unique subtree isomorphism `T_v ≃rq T_w` lifting the identity on `B_{π(v)}` along a covering
`π : T →rq B` whenever `π.obj v = π.obj w`. -/
@[expose] noncomputable def coveringCanonicalIso {T : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) {v w : T}
    (h : π.obj v = π.obj w) : T.inducedSubgraph v ≃rq T.inducedSubgraph w :=
  liftEdgeAutOfCovering hT hπ h 1

theorem coveringCanonicalIso_spec {T : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) {v w : T} (h : π.obj v = π.obj w) :
    (π.restrictInduced w).comp (coveringCanonicalIso hT hπ h).toRootedHom =
      (RootedIso.inducedSubgraphOfEq B h).toRootedHom.comp (π.restrictInduced v) := by
  simpa only [coveringCanonicalIso, OneMemClass.coe_one, RootedIso.comp_toRootedHom,
    RootedAut.one_toRootedHom, RootedHom.comp_id] using
    Papers.arxiv_2312_03334.liftEdgeAutOfCovering_spec hT hπ h 1

/-- The rigid self-similar structure on `T` induced by a covering `π : T →rq B` onto a finite
graph `B` (Constructions `\label{example:pathlanguagetree}` and `\label{AutRigMN}`). -/
@[expose] noncomputable def coveringRigidSelfSimilarStructure {T : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} [Finite B] (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) :
    SelfSimilarStructure.{u₁, v₁, u₂} T where
  Types := B; finite_types := inferInstance; nonempty_types := ⟨B.root⟩; typeOf := π.obj
  mor v w h := {coveringCanonicalIso hT hπ h}
  mor_nonempty v w h := ⟨coveringCanonicalIso hT hπ h, rfl⟩
  map_typeOf := fun h hφ u' ↦ by
    obtain rfl := Set.mem_singleton_iff.mp hφ
    exact Papers.arxiv_2312_03334.liftEdgeAutOfCovering_obj hT hπ h 1 u'
  symm_mem := fun h hφ ↦ by
    obtain rfl := Set.mem_singleton_iff.mp hφ; rw [Set.mem_singleton_iff]
    exact (Papers.arxiv_2312_03334.liftEdgeAutOfCovering_symm hT hπ h 1).trans
      (by rw [inv_one, conjEdgeAut_one]; rfl)
  comp_mem := fun h₁ h₂ hφ hψ ↦ by
    obtain rfl := Set.mem_singleton_iff.mp hφ; obtain rfl := Set.mem_singleton_iff.mp hψ
    rw [Set.mem_singleton_iff]
    exact (Papers.arxiv_2312_03334.liftEdgeAutOfCovering_comp hT hπ h₁ h₂ 1 1).trans
      (by rw [conjEdgeAut_one, mul_one]; rfl)
  restrict_mem := fun h hφ u ↦ by
    obtain rfl := Set.mem_singleton_iff.mp hφ; rw [Set.mem_singleton_iff]
    have hr : Papers.arxiv_2312_03334.restrictEdgeAut B 1 ((π.restrictInduced _).obj u) = 1 := by
      unfold Papers.arxiv_2312_03334.restrictEdgeAut; rw [map_one]; exact MulEquiv.map_one _
    exact (Papers.arxiv_2312_03334.liftEdgeAutOfCovering_restrict hT hπ h 1 u).trans
      (by rw [hr]; rfl)

theorem isRigid_coveringRigidSelfSimilarStructure {T : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} [Finite B] (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) :
    (coveringRigidSelfSimilarStructure hT hπ).IsRigid := fun _ _ _ ↦ Set.subsingleton_singleton

/-- Unique lift of the identity on `A_q` to `(universalCover A)_v ≃rq (universalCover A)_w`
(Construction `\label{example:pathlanguagetree}`). -/
noncomputable def liftIdSubtreeIso (A : RootedGraph.{u, v}) (hA : IsConnected A)
    {v w : universalCover A} (h : (universalCoverProj A).obj v = (universalCoverProj A).obj w) :
    (universalCover A).inducedSubgraph v ≃rq (universalCover A).inducedSubgraph w :=
  coveringCanonicalIso (isTree_universalCover A) (isCovering_universalCoverProj A hA) h

/-- The rigid self-similar structure `S_A` on `universalCover A` induced by a finite connected
graph `A` (Construction `\label{example:pathlanguagetree}`). -/
@[expose] noncomputable def inducedRigidSelfSimilarStructure (A : RootedGraph.{u, v})
    (hconn : IsConnected A) (hfin : IsFiniteGraph A) :
    SelfSimilarStructure.{max u v, v, u} (universalCover A) :=
  let _ : Finite A := hfin.finite_vertices
  coveringRigidSelfSimilarStructure
    (isTree_universalCover A) (isCovering_universalCoverProj A hconn)

theorem isRigid_inducedRigidSelfSimilarStructure (A : RootedGraph.{u, v}) (hconn : IsConnected A)
    (hfin : IsFiniteGraph A) : (inducedRigidSelfSimilarStructure A hconn hfin).IsRigid :=
  let _ : Finite A := hfin.finite_vertices
  isRigid_coveringRigidSelfSimilarStructure (isTree_universalCover A)
    (isCovering_universalCoverProj A hconn)

/-- The maximal self-similar structure `S_A^{\max}` on `universalCover A` induced by a finite
connected graph `A` (sharp repair of Construction `\label{example:pathlanguagetree}`, lifting
edge automorphisms `\psi \in \Aut_0(A_{\pi_0(v)})`). -/
@[expose] noncomputable def inducedMaximalSelfSimilarStructure (A : RootedGraph.{u, v})
    (hconn : IsConnected A) (hfin : IsFiniteGraph A) :
    SelfSimilarStructure.{max u v, v, u} (universalCover A) where
  Types := A; finite_types := hfin.finite_vertices; nonempty_types := ⟨A.root⟩
  typeOf := (universalCoverProj A).obj; mor v w h := Set.range
    (liftEdgeAutOfCovering (isTree_universalCover A) (isCovering_universalCoverProj A hconn) h)
  mor_nonempty v w h := ⟨_, ⟨1, rfl⟩⟩
  map_typeOf := fun h ⟨ψ, hψ⟩ u' ↦ hψ ▸ Papers.arxiv_2312_03334.liftEdgeAutOfCovering_obj
    (isTree_universalCover A) (isCovering_universalCoverProj A hconn) h ψ u'
  symm_mem := fun h ⟨ψ, hψ⟩ ↦ ⟨_, hψ ▸ (Papers.arxiv_2312_03334.liftEdgeAutOfCovering_symm
    (isTree_universalCover A) (isCovering_universalCoverProj A hconn) h ψ).symm⟩
  comp_mem := fun h₁ h₂ ⟨ψ₁, hψ₁⟩ ⟨ψ₂, hψ₂⟩ ↦ ⟨_, hψ₁ ▸ hψ₂ ▸
    (Papers.arxiv_2312_03334.liftEdgeAutOfCovering_comp (isTree_universalCover A)
      (isCovering_universalCoverProj A hconn) h₁ h₂ ψ₁ ψ₂).symm⟩
  restrict_mem := fun h ⟨ψ, hψ⟩ u ↦ ⟨Papers.arxiv_2312_03334.restrictEdgeAut A ψ
    (((universalCoverProj A).restrictInduced _).obj u), by subst hψ; exact
      (Papers.arxiv_2312_03334.liftEdgeAutOfCovering_restrict (isTree_universalCover A)
        (isCovering_universalCoverProj A hconn) h ψ u).symm⟩

/-! #### Minimal covering quotient (Construction `\label{MinQuot}`) and Theorem `\label{BBMThm}` -/

/-- The minimal covering quotient `\overline{A}` of `T` (Construction `\label{MinQuot}`). -/
@[expose] noncomputable def minimalQuotient (T : RootedGraph.{u, v}) :
    RootedGraph.{u, max u v} where
  V := ConeType T
  quiver := ⟨fun q₁ q₂ ↦ { s : Quiver.Star (Quotient.out q₁) // (⟦s.1⟧ : ConeType T) = q₂ }⟩
  root := ⟦T.root⟧

@[simp] theorem minimalQuotient_root (T : RootedGraph.{u, v}) :
    (minimalQuotient T).root = (⟦T.root⟧ : ConeType T) := rfl

/-- Canonical equivalence `Quiver.Star q ≃ Quiver.Star (Quotient.out q)` in `minimalQuotient T`. -/
@[expose] noncomputable def minimalQuotientStarEquiv (T : RootedGraph.{u, v})
    (q : minimalQuotient T) : Quiver.Star q ≃ Quiver.Star (Quotient.out (q : ConeType T)) where
  toFun s := s.2.1; invFun s := ⟨(⟦s.1⟧ : ConeType T), ⟨s, rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, hs⟩⟩ ↦ by subst hs; rfl
  right_inv _ := rfl

theorem starEquivOfInducedSubgraphIso_coneType {T : RootedGraph.{u, v}} {v₁ v₂ : T}
    (φ : T.inducedSubgraph v₁ ≃rq T.inducedSubgraph v₂) (s : Quiver.Star v₁) :
    (⟦(starEquivOfInducedSubgraphIso φ s).1⟧ : ConeType T) = ⟦s.1⟧ :=
  coneType_eq_iff.mpr
    ((nerodeRel_iff _ _ _).mpr ⟨(restrictSubtreeIso T φ ⟨s.1, ⟨s.2.toPath⟩⟩).symm⟩)

/-- Section independence (Construction `\label{MinQuot}`): outgoing edges from any `v₁ : T` with
`⟦v₁⟧ = q₁` into cone type `q₂` biject onto arrows `q₁ ⟶ q₂` in `minimalQuotient T`. -/
noncomputable def minimalQuotientHomEquiv (T : RootedGraph.{u, v}) {v₁ : T}
    {q₁ q₂ : minimalQuotient T} (hv₁ : (⟦v₁⟧ : ConeType T) = q₁) :
    { s : Quiver.Star v₁ // (⟦s.1⟧ : ConeType T) = q₂ } ≃ (q₁ ⟶ q₂) :=
  let φ := ((nerodeRel_iff _ _ _).mp
    (coneType_eq_iff.mp (hv₁.trans (Quotient.out_eq (q₁ : ConeType T)).symm))).some
  let e := starEquivOfInducedSubgraphIso φ
  { toFun := fun s ↦ ⟨e s.1, (starEquivOfInducedSubgraphIso_coneType φ s.1).trans s.2⟩
    invFun := fun s ↦ ⟨e.symm s.1, (starEquivOfInducedSubgraphIso_coneType φ
      (e.symm s.1)).symm.trans (by rw [e.apply_symm_apply]; exact s.2)⟩
    left_inv := fun s ↦ Subtype.ext (e.symm_apply_apply s.1)
    right_inv := fun s ↦ Subtype.ext (e.apply_symm_apply s.1) }

theorem natCard_minimalQuotient_hom (T : RootedGraph.{u, v}) {v₁ : T}
    {q₁ q₂ : minimalQuotient T} (hv₁ : (⟦v₁⟧ : ConeType T) = q₁) :
    Nat.card (q₁ ⟶ q₂) = Nat.card { s : Quiver.Star v₁ // (⟦s.1⟧ : ConeType T) = q₂ } :=
  Nat.card_congr (minimalQuotientHomEquiv T hv₁).symm

/-- Canonical covering projection `\overline{\pi} : T →rq minimalQuotient T`
(Construction `\label{MinQuot}`). -/
@[expose] noncomputable def minimalQuotientProj (T : RootedGraph.{u, v}) :
    T →rq minimalQuotient T where
  toPrefunctor :=
    { obj := fun v ↦ (⟦v⟧ : ConeType T)
      map := fun {v₁ v₂} e ↦
        let φ := ((nerodeRel_iff _ _ _).mp
          (coneType_eq_iff.mp (Quotient.out_eq (⟦v₁⟧ : ConeType T)).symm)).some
        ⟨starEquivOfInducedSubgraphIso φ ⟨v₂, e⟩,
          starEquivOfInducedSubgraphIso_coneType φ ⟨v₂, e⟩⟩ }
  map_root := rfl

@[simp] theorem minimalQuotientProj_obj (T : RootedGraph.{u, v}) (v : T) :
    (minimalQuotientProj T).obj v = (⟦v⟧ : ConeType T) := rfl

theorem isCovering_minimalQuotientProj (T : RootedGraph.{u, v}) :
    IsCovering (minimalQuotientProj T) := by
  refine ⟨Quotient.mk_surjective, (coveringLocal_iff_uplp (minimalQuotientProj T)).mp fun v ↦ ?_⟩
  let φ := ((nerodeRel_iff _ _ _).mp
    (coneType_eq_iff.mp (Quotient.out_eq (⟦v⟧ : ConeType T)).symm)).some
  have hcomp : (minimalQuotientStarEquiv T (⟦v⟧ : ConeType T) ∘
      (minimalQuotientProj T).toPrefunctor.star v) = starEquivOfInducedSubgraphIso φ := rfl
  exact (Function.Bijective.of_comp_iff' (minimalQuotientStarEquiv T _).bijective _).mp
    (hcomp ▸ (starEquivOfInducedSubgraphIso φ).bijective)

theorem isConnected_minimalQuotient {T : RootedGraph.{u, v}} (hT : IsConnected T) :
    IsConnected (minimalQuotient T) := isConnected_of_covering hT (isCovering_minimalQuotientProj T)

theorem isFiniteGraph_minimalQuotient {T : RootedGraph.{u, v}} (hloc : IsLocallyFinite T)
    (hfin : HasFinitelyManyConeTypes T) : IsFiniteGraph (minimalQuotient T) :=
  have : Finite (minimalQuotient T) := hfin
  isFiniteGraph_of_finite_of_isLocallyFinite fun q ↦
    have : Finite (Quiver.Star (Quotient.out (q : ConeType T))) := hloc _
    Finite.of_equiv _ (minimalQuotientStarEquiv T q).symm

/-- A rooted isomorphism `φ : T₁ ≃rq T₂` induces `minimalQuotient T₁ ≃rq minimalQuotient T₂`. -/
noncomputable def minimalQuotientIsoOfIso {T₁ : RootedGraph.{u₁, v₁}} {T₂ : RootedGraph.{u₂, v₂}}
    (φ : T₁ ≃rq T₂) : minimalQuotient T₁ ≃rq minimalQuotient T₂ :=
  let eV : ConeType T₁ ≃ ConeType T₂ :=
    { toFun := Quotient.lift (fun v ↦ (⟦φ.obj v⟧ : ConeType T₂)) fun v w ⟨ξ⟩ ↦
        coneType_eq_iff.mpr ⟨(φ.restrictInduced v).symm.trans (ξ.trans (φ.restrictInduced w))⟩
      invFun := Quotient.lift (fun v ↦ (⟦φ.symm.obj v⟧ : ConeType T₁)) fun v w ⟨ξ⟩ ↦
        coneType_eq_iff.mpr
          ⟨(φ.symm.restrictInduced v).symm.trans (ξ.trans (φ.symm.restrictInduced w))⟩
      left_inv := Quotient.ind fun v ↦ congrArg (Quotient.mk _) (φ.symm_apply_apply v)
      right_inv := Quotient.ind fun v ↦ congrArg (Quotient.mk _) (φ.apply_symm_apply v) }
  rootedIsoOfEquiv eV (congrArg (Quotient.mk _) φ.obj_root) fun q₁ q₂ ↦
    let q₁' : ConeType T₁ := q₁
    have hq₁ : (⟦φ.obj (Quotient.out q₁')⟧ : ConeType T₂) = eV q₁' := by
      change eV (⟦Quotient.out q₁'⟧ : ConeType T₁) = eV q₁'; rw [Quotient.out_eq]
    ({ toFun := fun ⟨s, hs⟩ ↦
         ⟨φ.starEquiv (Quotient.out q₁') s, by change eV (⟦s.1⟧ : ConeType T₁) = eV q₂; rw [hs]⟩
       invFun := fun ⟨s, hs⟩ ↦ ⟨(φ.starEquiv (Quotient.out q₁')).symm s, eV.injective <| by
           change (⟦φ.obj (φ.symm.obj s.1)⟧ : ConeType T₂) = eV q₂; rw [φ.apply_symm_apply, hs]⟩
       left_inv := fun ⟨s, _⟩ ↦ Subtype.ext ((φ.starEquiv _).symm_apply_apply s)
       right_inv := fun ⟨s, _⟩ ↦ Subtype.ext ((φ.starEquiv _).apply_symm_apply s) } :
      { s : Quiver.Star (Quotient.out q₁') // (⟦s.1⟧ : ConeType T₁) = q₂ } ≃
        { s : Quiver.Star (φ.obj (Quotient.out q₁')) // (⟦s.1⟧ : ConeType T₂) = eV q₂ }).trans
      (minimalQuotientHomEquiv T₂ hq₁)

private def pathLanguageTreeEquivOfLanguageEq {Q₁ : Type u₁} {Q₂ : Type u₂} {Alph : Type v}
    {A₁ : PartialDFA Q₁ Alph} {A₂ : PartialDFA Q₂ Alph} (h : A₁.language = A₂.language) :
    PathLanguageTree A₁ ≃rq PathLanguageTree A₂ where
  toRootedHom := ⟨⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun e ↦ e⟩, rfl⟩
  invRootedHom := ⟨⟨fun x ↦ ⟨x.1, h.symm ▸ x.2⟩, fun e ↦ e⟩, rfl⟩
  left_inv := RootedHom.ext' (fun _ ↦ rfl) fun _ _ _ ↦ rfl
  right_inv := RootedHom.ext' (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-- Belk–Bleak–Matucci theorem (Theorem `\label{BBMThm}`): five-way characterization of
self-similar trees among locally finite trees. -/
theorem belkBleakMatucci_tfae {T : RootedGraph.{u, v}} (hT : IsTree T) (hloc : IsLocallyFinite T) :
    List.TFAE [HasFinitelyManyConeTypes T, Nonempty (SelfSimilarStructure.{u, v, u} T),
      ∃ S : SelfSimilarStructure.{u, v, u} T, S.IsRigid,
      ∃ (Q : Type u) (Alph : Type (max u v)) (_ : Finite Q) (_ : Finite Alph)
        (A : PartialDFA Q Alph), Nonempty (T ≃rq PathLanguageTree A),
      ∃ (A : RootedGraph.{u, max u v}),
        IsConnected A ∧ IsFiniteGraph A ∧ Nonempty (T ≃rq universalCover A)] := by
  tfae_have 1 → 5 := fun hfin ↦
    let ⟨φ, _⟩ := unique_tree_covering (isConnected_minimalQuotient hT.isConnected) hT
      (minimalQuotientProj T) (isCovering_minimalQuotientProj T)
    ⟨minimalQuotient T, isConnected_minimalQuotient hT.isConnected,
      isFiniteGraph_minimalQuotient hloc hfin, ⟨φ⟩⟩
  tfae_have 5 → 3 := fun ⟨A, hconn, hfin, ⟨φ⟩⟩ ↦
    ⟨(inducedRigidSelfSimilarStructure A hconn hfin).transport φ,
      (isRigid_inducedRigidSelfSimilarStructure A hconn hfin).transport φ⟩
  tfae_have 3 → 2 := fun ⟨S, _⟩ ↦ ⟨S⟩
  tfae_have 2 → 1 := fun ⟨S⟩ ↦ by
    have : Finite S.Types := S.finite_types; have : Finite (Set.range S.typeOf) := Subtype.finite
    refine Finite.of_surjective (fun x : Set.range S.typeOf ↦ (⟦x.2.choose⟧ : ConeType T))
      fun q ↦ ?_; obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    exact ⟨⟨S.typeOf v, v, rfl⟩, coneType_eq_iff.mpr
      ⟨(S.mor_nonempty _ v (⟨v, rfl⟩ : ∃ u, S.typeOf u = S.typeOf v).choose_spec).some⟩⟩
  tfae_have 5 → 4 := fun ⟨A, hconn, hfin, ⟨φ⟩⟩ ↦
    have : Finite A := hfin.1; have : Finite (Quiver.Total A) := hfin.2
    let D := PartialDFA.ofAdmissibleLabelling A (canonicalOptionLabelling A)
    let eDA := PartialDFA.toRootedGraph_ofAdmissibleLabelling A (canonicalOptionLabelling A)
      (isAdmissibleLabelling_canonicalOptionLabelling A)
    let eCov := universalCoverIsoOfCovering (isConnected_of_iso eDA.symm hconn) hconn eDA.isCovering
    ⟨A, Option (Quiver.Total A), inferInstance, inferInstance, D,
      ⟨φ.trans (eCov.symm.trans (universalCoverEquivPathLanguageTree D))⟩⟩
  tfae_have 4 → 5 := fun ⟨Q, Alph, hQ, hAlph, A, ⟨φ⟩⟩ ↦
    have : Finite Q := hQ; have : Finite Alph := hAlph; let A' := A.reachableClosure A.start
    have : Finite { q' : Q // A.IsReachable A.start q' } := Subtype.finite
    ⟨A'.toRootedGraph,
      A'.isConnected_toRootedGraph_iff_isReduced.mpr (A.isReduced_reachableClosure A.start),
      isFiniteGraph_partialDFA A',
      ⟨φ.trans ((pathLanguageTreeEquivOfLanguageEq A.language_reachableClosure_start.symm).trans
        (universalCoverEquivPathLanguageTree A').symm)⟩⟩
  tfae_finish

/-- A self-similar tree is a locally finite tree with finitely many cone types (Section 4.2). -/
@[expose] def IsSelfSimilarTree (T : RootedGraph.{u, v}) : Prop :=
  IsTree T ∧ IsLocallyFinite T ∧ HasFinitelyManyConeTypes T

theorem IsSelfSimilarTree.isTree {T : RootedGraph.{u, v}} (hT : IsSelfSimilarTree T) : IsTree T :=
  hT.1
theorem IsSelfSimilarTree.isLocallyFinite {T : RootedGraph.{u, v}} (hT : IsSelfSimilarTree T) :
    IsLocallyFinite T := hT.2.1
theorem IsSelfSimilarTree.hasFinitelyManyConeTypes {T : RootedGraph.{u, v}}
    (hT : IsSelfSimilarTree T) : HasFinitelyManyConeTypes T := hT.2.2

theorem hasFinitelyManyConeTypes_universalCover {A : RootedGraph.{u, v}} (hconn : IsConnected A)
    (hfin : IsFiniteGraph A) : HasFinitelyManyConeTypes (universalCover A) := by
  have : Finite A := hfin.1; have hcov := isCovering_universalCoverProj A hconn
  refine Finite.of_surjective (fun a : A ↦ (⟦(hcov.1 a).choose⟧ : ConeType (universalCover A)))
    fun q ↦ ?_; obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact ⟨(universalCoverProj A).obj x,
    coneType_eq_iff.mpr (subtreeIso_of_proj_eq hconn _ x (hcov.1 _).choose_spec)⟩

/-! ### 3. Minimal covering quotients (Section 4.3) -/

/-- A rooted graph `A` is minimal if it is connected, finite, and isomorphic to
`minimalQuotient (universalCover A)`. -/
@[expose] def IsMinimalGraph (A : RootedGraph.{u, v}) : Prop :=
  IsConnected A ∧ IsFiniteGraph A ∧ Nonempty (A ≃rq minimalQuotient (universalCover A))

theorem IsMinimalGraph.isConnected {A : RootedGraph.{u, v}} (hA : IsMinimalGraph A) :
    IsConnected A := hA.1
theorem IsMinimalGraph.isFiniteGraph {A : RootedGraph.{u, v}} (hA : IsMinimalGraph A) :
    IsFiniteGraph A := hA.2.1
theorem IsMinimalGraph.isLocallyFinite {A : RootedGraph.{u, v}} (hA : IsMinimalGraph A) :
    IsLocallyFinite A := hA.2.1.isLocallyFinite
theorem IsMinimalGraph.iso_minimalQuotient {A : RootedGraph.{u, v}} (hA : IsMinimalGraph A) :
    Nonempty (A ≃rq minimalQuotient (universalCover A)) := hA.2.2

theorem isMinimalGraph_minimalQuotient {T : RootedGraph.{u, v}} (hT : IsSelfSimilarTree T) :
    IsMinimalGraph (minimalQuotient T) :=
  have hconn := isConnected_minimalQuotient hT.isTree.isConnected
  let ⟨φ, _⟩ :=
    unique_tree_covering hconn hT.isTree (minimalQuotientProj T) (isCovering_minimalQuotientProj T)
  ⟨hconn, isFiniteGraph_minimalQuotient hT.isLocallyFinite hT.hasFinitelyManyConeTypes,
    ⟨minimalQuotientIsoOfIso φ⟩⟩

theorem exists_covering_to_minimalQuotient_of_isTree {T : RootedGraph.{u₁, v₁}}
    {A : RootedGraph.{u₂, v₂}} (hT : IsTree T) {p : T →rq A} (hp : IsCovering p) :
    ∃ q : A →rq minimalQuotient T, IsCovering q ∧ ∀ v : T, q.obj (p.obj v) = ⟦v⟧ := by
  have hAconn := isConnected_of_covering hT.isConnected hp
  obtain ⟨φ, hφ⟩ := unique_tree_covering hAconn hT p hp
  have hner {v w : T} (hvw : p.obj v = p.obj w) : (⟦v⟧ : ConeType T) = ⟦w⟧ :=
    let ⟨ξ⟩ := subtreeIso_of_proj_eq hAconn (φ.obj v) (φ.obj w)
      ((congrArg (fun ξ : T →rq A ↦ ξ.obj v) hφ).trans
        (hvw.trans (congrArg (fun ξ : T →rq A ↦ ξ.obj w) hφ).symm))
    coneType_eq_iff.mpr ⟨(φ.restrictInduced v).trans (ξ.trans (φ.restrictInduced w).symm)⟩
  let liftV (a : A) : T := (hp.1 a).choose
  have hliftV (a : A) : p.obj (liftV a) = a := (hp.1 a).choose_spec
  let qObj (a : A) : minimalQuotient T := (⟦liftV a⟧ : ConeType T)
  have hqObj_comp (v : T) : qObj (p.obj v) = ⟦v⟧ := hner (hliftV (p.obj v))
  let pStar (a : A) : Quiver.Star (liftV a) ≃ Quiver.Star a :=
    (Equiv.ofBijective (p.toPrefunctor.star (liftV a)) (hp.star_bijective (liftV a))).trans
      (Equiv.cast (congrArg Quiver.Star (hliftV a)))
  let starMap (a : A) : Quiver.Star a ≃ Quiver.Star (qObj a) :=
    (pStar a).symm.trans (Equiv.ofBijective ((minimalQuotientProj T).toPrefunctor.star (liftV a))
      ((isCovering_minimalQuotientProj T).star_bijective (liftV a)))
  have hstar_fst {a₁ a₂ : A} (e : a₁ ⟶ a₂) : (starMap a₁ ⟨a₂, e⟩).1 = qObj a₂ := by
    have hcast : ∀ {x y : A} (h : x = y) (z : Quiver.Star x),
        ((Equiv.cast (congrArg Quiver.Star h) : Quiver.Star x ≃ Quiver.Star y) z).1 = z.1 := by
      rintro _ _ rfl _; rfl
    have h1 := congrArg Sigma.fst ((pStar a₁).apply_symm_apply ⟨a₂, e⟩)
    rw [Equiv.trans_apply, hcast (hliftV a₁)] at h1
    exact (hqObj_comp ((pStar a₁).symm ⟨a₂, e⟩).1).symm.trans (congrArg qObj h1)
  let q : A →rq minimalQuotient T :=
    ⟨⟨qObj, fun {a₁ a₂} e ↦ Quiver.homOfEq (starMap a₁ ⟨a₂, e⟩).2 rfl (hstar_fst e)⟩,
      by rw [← p.map_root]; exact hqObj_comp T.root⟩
  have hq_star (a : A) : q.toPrefunctor.star a = starMap a :=
    funext fun ⟨_, e⟩ ↦ Sigma.ext (hstar_fst e).symm (Quiver.homOfEq_heq rfl (hstar_fst e) _)
  refine ⟨q, ⟨fun y ↦ ?_, (coveringLocal_iff_uplp q).mp fun a ↦ hq_star a ▸ (starMap a).bijective⟩,
    hqObj_comp⟩
  obtain ⟨v, rfl⟩ := Quotient.exists_rep (y : ConeType T); exact ⟨p.obj v, hqObj_comp v⟩

/-- Proposition `\label{MinCovQ1}`: every covering quotient `A` of a self-similar tree `T` covers
`minimalQuotient T` compatibly on vertices. -/
theorem exists_covering_to_minimalQuotient {T : RootedGraph.{u₁, v₁}} {A : RootedGraph.{u₂, v₂}}
    (hT : IsSelfSimilarTree T) {p : T →rq A} (hp : IsCovering p) :
    ∃ q : A →rq minimalQuotient T, IsCovering q ∧ ∀ v : T, q.obj (p.obj v) = ⟦v⟧ :=
  exists_covering_to_minimalQuotient_of_isTree hT.isTree hp

/-- Every covering morphism `T →rq minimalQuotient T` from a tree sends `v` to `⟦v⟧`. -/
theorem covering_to_minimalQuotient_obj_eq {T : RootedGraph.{u, v}} (hT : IsTree T)
    {p : T →rq minimalQuotient T} (hp : IsCovering p) (v : T) : p.obj v = ⟦v⟧ := by
  have hB := isConnected_minimalQuotient hT.isConnected; obtain ⟨φ₁, hφ₁⟩ :=
    unique_tree_covering hB hT (minimalQuotientProj T) (isCovering_minimalQuotientProj T)
  obtain ⟨φ₂, hφ₂⟩ := unique_tree_covering hB hT p hp; let g : RootedAut T := φ₂.trans φ₁.symm
  have hcomp : (minimalQuotientProj T).comp g.toRootedHom = p := by
    have h1 : (minimalQuotientProj T).comp g.toRootedHom =
        ((universalCoverProj _).comp φ₁.toRootedHom).comp
          (φ₁.invRootedHom.comp φ₂.toRootedHom) := by rw [hφ₁]; rfl
    rw [h1, RootedHom.comp_assoc, ← RootedHom.comp_assoc φ₁.toRootedHom, φ₁.right_inv,
      RootedHom.id_comp, hφ₂]
  exact (congrArg (fun ξ : T →rq minimalQuotient T ↦ ξ.obj v) hcomp.symm).trans
    (coneType_eq_iff.mpr ⟨(g.restrictInduced v).symm⟩)

/-- Proposition `\label{MNUniqueness}`: any two coverings from a connected graph `A` onto a
minimal graph `B` agree on vertices. -/
theorem covering_to_minimal_obj_eq {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (hA : IsConnected A) (hB : IsMinimalGraph B) {p₁ p₂ : A →rq B}
    (hp₁ : IsCovering p₁) (hp₂ : IsCovering p₂) : p₁.obj = p₂.obj := by
  obtain ⟨e⟩ := hB.iso_minimalQuotient
  let ψ := (universalCoverIsoOfCovering hA hB.isConnected hp₁).symm
  let q := (universalCoverProj A).comp ψ.toRootedHom
  have hq : IsCovering q := (isCovering_universalCoverProj A hA).comp ψ.isCovering
  funext a; obtain ⟨x, rfl⟩ := hq.1 a; apply e.obj_bijective.injective
  exact (covering_to_minimalQuotient_obj_eq (isTree_universalCover B)
      (e.isCovering.comp (hp₁.comp hq)) x).trans
    (covering_to_minimalQuotient_obj_eq (isTree_universalCover B)
      (e.isCovering.comp (hp₂.comp hq)) x).symm

/-- A finite connected graph `A` is minimal iff `nerodeRel` implies equal projection in `A`. -/
theorem isMinimalGraph_iff_nerodeRel_implies_proj_eq {A : RootedGraph.{u, v}}
    (hconn : IsConnected A) (hfin : IsFiniteGraph A) :
    IsMinimalGraph A ↔ ∀ u v : universalCover A, nerodeRel (universalCover A) u v →
        (universalCoverProj A).obj u = (universalCoverProj A).obj v := by
  refine ⟨fun hmin u v hner ↦ ?_, fun hner ↦ ?_⟩
  · obtain ⟨e⟩ := hmin.iso_minimalQuotient
    have hcov := e.isCovering.comp (isCovering_universalCoverProj A hconn)
    exact e.obj_bijective.injective <|
      (covering_to_minimalQuotient_obj_eq (isTree_universalCover A) hcov u).trans
        ((coneType_eq_iff.mpr hner).trans
          (covering_to_minimalQuotient_obj_eq (isTree_universalCover A) hcov v).symm)
  · obtain ⟨q, hq, hq_comp⟩ := exists_covering_to_minimalQuotient_of_isTree
      (isTree_universalCover A) (isCovering_universalCoverProj A hconn)
    have hq_inj : Function.Injective q.obj := fun a₁ a₂ ha ↦ by
      obtain ⟨u, rfl⟩ := (isCovering_universalCoverProj A hconn).1 a₁
      obtain ⟨v, rfl⟩ := (isCovering_universalCoverProj A hconn).1 a₂
      exact hner u v (coneType_eq_iff.mp (by rw [← hq_comp u, ← hq_comp v, ha]))
    exact ⟨hconn, hfin, ⟨rootedIsoOfCoveringOfInjective hq hq_inj⟩⟩

/-- Every reachable induced subgraph `A_q` of a minimal graph `A` is again minimal. -/
theorem isMinimalGraph_inducedSubgraph {A : RootedGraph.{u, v}} (hA : IsMinimalGraph A) (q : A) :
    IsMinimalGraph (A.inducedSubgraph q) := by
  have hconn := isConnected_inducedSubgraph A q
  have hfin := isFiniteGraph_inducedSubgraph hA.isFiniteGraph q
  rw [isMinimalGraph_iff_nerodeRel_implies_proj_eq hconn hfin]; intro u v ⟨ξ⟩
  obtain ⟨x₀, hx₀⟩ := (isCovering_universalCoverProj A hA.isConnected).1 q
  let eSub := RootedIso.inducedSubgraphOfEq A hx₀
  obtain ⟨φ, hφ⟩ := unique_tree_covering hconn ((isTree_universalCover A).inducedSubgraph x₀) _
    (eSub.isCovering.comp (isCovering_universalCoverProjRestrict A x₀))
  have hproj := (isMinimalGraph_iff_nerodeRel_implies_proj_eq hA.isConnected hA.isFiniteGraph).mp hA
    (φ.symm.obj u).1 (φ.symm.obj v).1
    ⟨(inducedSubgraphInducedSubgraphIso (universalCover A) (φ.symm.obj u)).symm.trans
      ((φ.restrictInduced _).trans ((RootedIso.inducedSubgraphOfEq _ (φ.apply_symm_apply u)).trans
        (ξ.trans ((RootedIso.inducedSubgraphOfEq _ (φ.apply_symm_apply v)).symm.trans
          ((φ.restrictInduced _).symm.trans (inducedSubgraphInducedSubgraphIso _ _))))))⟩
  have hval (z : universalCover (A.inducedSubgraph q)) :
      ((universalCoverProj (A.inducedSubgraph q)).obj z).1 =
        (universalCoverProj A).obj (φ.symm.obj z).1 := by
    have h1 := congrArg (fun ζ ↦ (ζ.obj (φ.symm.obj z)).1) hφ
    change ((universalCoverProj (A.inducedSubgraph q)).obj (φ.obj (φ.symm.obj z))).1 =
      (eSub.obj ((universalCoverProjRestrict A x₀).obj (φ.symm.obj z))).1 at h1
    rw [φ.apply_symm_apply, inducedSubgraphOfEq_obj_coe, universalCoverProjRestrict_obj_coe] at h1
    exact h1
  exact Subtype.ext ((hval u).trans (hproj.trans (hval v).symm))

/-! #### Vertex and edge minimality (Corollary `\label{MinCovQ2}`) -/

private noncomputable def totalEquivSigmaFiberStar {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} {p : A →rq B} (hp : IsCovering p) :
    Quiver.Total A ≃ Σ b : B, { a : A // p.obj a = b } × Quiver.Star b :=
  let starEq (b : B) (a : { a : A // p.obj a = b }) : Quiver.Star a.1 ≃ Quiver.Star b :=
    (Equiv.ofBijective (p.toPrefunctor.star a.1) (hp.star_bijective a.1)).trans
      (Equiv.cast (congrArg Quiver.Star a.2))
  { toFun := fun e ↦
      ⟨p.obj e.left, ⟨e.left, rfl⟩, starEq (p.obj e.left) ⟨e.left, rfl⟩ ⟨e.right, e.hom⟩⟩
    invFun := fun s ↦ let st := (starEq s.1 s.2.1).symm s.2.2; ⟨s.2.1.1, st.1, st.2⟩
    left_inv := fun ⟨u, v, e⟩ ↦ by
      dsimp only; have h := (starEq (p.obj u) ⟨u, rfl⟩).symm_apply_apply ⟨v, e⟩
      rcases h_eq : (starEq (p.obj u) ⟨u, rfl⟩).symm
          (starEq (p.obj u) ⟨u, rfl⟩ ⟨v, e⟩) with ⟨v', e'⟩
      rw [h_eq] at h; rcases Sigma.mk.inj_iff.mp h with ⟨rfl, he⟩; cases eq_of_heq he; rfl
    right_inv := fun ⟨b, ⟨a, ha⟩, st⟩ ↦ by
      subst ha; dsimp only; exact Sigma.ext rfl
        (heq_of_eq (Prod.ext rfl ((starEq (p.obj a) ⟨a, rfl⟩).apply_symm_apply st))) }

private theorem natCard_total_of_covering {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    [Fintype B] (hAfin : IsFiniteGraph A) (hBfin : IsFiniteGraph B) {p : A →rq B}
    (hp : IsCovering p) : Nat.card (Quiver.Total A) =
      ∑ b : B, Nat.card { a : A // p.obj a = b } * Nat.card (Quiver.Star b) := by
  have : Finite A := hAfin.1; have : ∀ b : B, Finite (Quiver.Star b) := hBfin.isLocallyFinite
  have : ∀ b : B, Finite ({ a : A // p.obj a = b } × Quiver.Star b) := fun _ ↦ inferInstance
  rw [Nat.card_congr (totalEquivSigmaFiberStar hp), Nat.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_prod _ _

private theorem natCard_total_eq_sum_star {B : RootedGraph.{u, v}} [Fintype B]
    (hBfin : IsFiniteGraph B) : Nat.card (Quiver.Total B) = ∑ b : B, Nat.card (Quiver.Star b) := by
  have : ∀ b : B, Finite (Quiver.Star b) := hBfin.isLocallyFinite
  rw [Nat.card_congr (totalEquivSigmaStar B), Nat.card_sigma]

/-- Corollary `\label{MinCovQ2}`(i), vertices. -/
theorem card_vertices_ge_minimal {T : RootedGraph.{u₁, v₁}} {A : RootedGraph.{u₂, v₂}}
    (hT : IsSelfSimilarTree T) (hAfin : IsFiniteGraph A) {p : T →rq A} (hp : IsCovering p) :
    Nat.card (minimalQuotient T) ≤ Nat.card A := by
  have : Finite A := hAfin.1; obtain ⟨q, hq, _⟩ := exists_covering_to_minimalQuotient hT hp
  exact Nat.card_le_card_of_surjective q.obj hq.1

/-- Corollary `\label{MinCovQ2}`(i), edges. -/
theorem card_edges_ge_minimal {T : RootedGraph.{u₁, v₁}} {A : RootedGraph.{u₂, v₂}}
    (hT : IsSelfSimilarTree T) (hAfin : IsFiniteGraph A) {p : T →rq A} (hp : IsCovering p) :
    Nat.card (Quiver.Total (minimalQuotient T)) ≤ Nat.card (Quiver.Total A) := by
  have : Finite A := hAfin.1
  have hBfin := isFiniteGraph_minimalQuotient hT.isLocallyFinite hT.hasFinitelyManyConeTypes
  have : Finite (minimalQuotient T) := hBfin.1
  let : Fintype (minimalQuotient T) := Fintype.ofFinite (minimalQuotient T)
  obtain ⟨q, hq, _⟩ := exists_covering_to_minimalQuotient hT hp
  rw [natCard_total_of_covering hAfin hBfin hq, natCard_total_eq_sum_star hBfin]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  obtain ⟨a, ha⟩ := hq.1 b; have : Nonempty { a : A // q.obj a = b } := ⟨⟨a, ha⟩⟩
  exact Nat.le_mul_of_pos_left _ Nat.card_pos

/-- Corollary `\label{MinCovQ2}`(ii), vertices. -/
theorem iso_of_card_vertices_eq_minimal {T : RootedGraph.{u₁, v₁}} {A : RootedGraph.{u₂, v₂}}
    (hT : IsSelfSimilarTree T) (hAfin : IsFiniteGraph A) {p : T →rq A} (hp : IsCovering p)
    (hcard : Nat.card A = Nat.card (minimalQuotient T)) :
    Nonempty (A ≃rq minimalQuotient T) := by
  have : Finite A := hAfin.1
  obtain ⟨q, hq, _⟩ := exists_covering_to_minimalQuotient hT hp
  exact ⟨rootedIsoOfCoveringOfInjective hq
    ((Nat.bijective_iff_surjective_and_card q.obj).mpr ⟨hq.1, hcard⟩).injective⟩

/-- Corollary `\label{MinCovQ2}`(ii), edges (sharp repair with sink-free hypothesis). -/
theorem iso_of_card_edges_eq_minimal {T : RootedGraph.{u₁, v₁}} {A : RootedGraph.{u₂, v₂}}
    (hT : IsSelfSimilarTree T) (hAfin : IsFiniteGraph A) {p : T →rq A} (hp : IsCovering p)
    (hsink : ∀ a : A, Nonempty (Quiver.Star a))
    (hcard : Nat.card (Quiver.Total A) = Nat.card (Quiver.Total (minimalQuotient T))) :
    Nonempty (A ≃rq minimalQuotient T) := by
  have : Finite A := hAfin.1
  have hBfin := isFiniteGraph_minimalQuotient hT.isLocallyFinite hT.hasFinitelyManyConeTypes
  have : Finite (minimalQuotient T) := hBfin.1
  let : Fintype (minimalQuotient T) := Fintype.ofFinite (minimalQuotient T)
  obtain ⟨q, hq, _⟩ := exists_covering_to_minimalQuotient hT hp
  rw [natCard_total_of_covering hAfin hBfin hq, natCard_total_eq_sum_star hBfin] at hcard
  have hle (b : minimalQuotient T) : Nat.card (Quiver.Star b) ≤
      Nat.card { a : A // q.obj a = b } * Nat.card (Quiver.Star b) :=
    let ⟨a, ha⟩ := hq.1 b; have : Nonempty { a : A // q.obj a = b } := ⟨⟨a, ha⟩⟩
    Nat.le_mul_of_pos_left _ Nat.card_pos
  have hfib_eq (b : minimalQuotient T) : Nat.card { a : A // q.obj a = b } = 1 := by
    have hterm : Nat.card { a : A // q.obj a = b } * Nat.card (Quiver.Star b) =
        Nat.card (Quiver.Star b) := by
      by_contra hne; exact absurd hcard (ne_of_gt <| Finset.sum_lt_sum (fun x _ ↦ hle x)
        ⟨b, Finset.mem_univ b, lt_of_le_of_ne (hle b) (Ne.symm hne)⟩)
    obtain ⟨a, ha⟩ := hq.1 b; obtain ⟨s⟩ := hsink a
    have : Nonempty (Quiver.Star b) := ⟨ha ▸ q.toPrefunctor.star a s⟩
    have : Finite (Quiver.Star b) := hBfin.isLocallyFinite b
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (by simpa only [one_mul] using hterm)
  have hv_card : Nat.card A = Nat.card (minimalQuotient T) := by
    let eFib : A ≃ Σ b : minimalQuotient T, { a : A // q.obj a = b } :=
      ⟨fun a ↦ ⟨q.obj a, ⟨a, rfl⟩⟩, fun s ↦ s.2.1, fun _ ↦ rfl, fun ⟨_, ⟨_, ha⟩⟩ ↦ by subst ha; rfl⟩
    rw [Nat.card_congr eFib, Nat.card_sigma, Nat.card_eq_fintype_card]; simp [hfib_eq]
  exact iso_of_card_vertices_eq_minimal hT hAfin hp hv_card

/-! #### Geometrically minimal DFAs, Corollary `\label{AutEdge}`, Example `\label{SmallExamples}` -/

/-- A partial DFA `A` is geometrically minimal if `A.toRootedGraph` is a minimal graph. -/
@[expose] def IsGeometricallyMinimal {Q : Type u} {Alph : Type v} (A : PartialDFA Q Alph) : Prop :=
  IsMinimalGraph A.toRootedGraph

/-- Proposition `\label{GeomMinIntro}`: geometrically minimal DFAs with isomorphic path language
trees have isomorphic underlying rooted directed multigraphs. -/
theorem geometricallyMinimal_underlying_iso {Q₁ : Type u₁} {Alph₁ : Type v₁}
    {Q₂ : Type u₂} {Alph₂ : Type v₂} {A₁ : PartialDFA Q₁ Alph₁} {A₂ : PartialDFA Q₂ Alph₂}
    (h₁ : IsGeometricallyMinimal A₁) (h₂ : IsGeometricallyMinimal A₂)
    (hT : Nonempty (PathLanguageTree A₁ ≃rq PathLanguageTree A₂)) :
    Nonempty (A₁.toRootedGraph ≃rq A₂.toRootedGraph) := by
  obtain ⟨e₁⟩ := h₁.iso_minimalQuotient; obtain ⟨e₂⟩ := h₂.iso_minimalQuotient; obtain ⟨φ⟩ := hT
  exact ⟨e₁.trans ((minimalQuotientIsoOfIso ((universalCoverEquivPathLanguageTree A₁).trans
    (φ.trans (universalCoverEquivPathLanguageTree A₂).symm))).trans e₂.symm)⟩

theorem card_vertices_le_of_isGeometricallyMinimal {Q₁ : Type u₁} {Alph₁ : Type v₁}
    {Q₂ : Type u₂} {Alph₂ : Type v₂} [Finite Q₂] [Finite Alph₂]
    {A₁ : PartialDFA Q₁ Alph₁} {A₂ : PartialDFA Q₂ Alph₂}
    (h₁ : IsGeometricallyMinimal A₁) (h₂red : A₂.IsReduced)
    (hT : Nonempty (PathLanguageTree A₂ ≃rq PathLanguageTree A₁)) : Nat.card Q₁ ≤ Nat.card Q₂ := by
  obtain ⟨e₁⟩ := h₁.iso_minimalQuotient; obtain ⟨φ⟩ := hT
  let ψ := (universalCoverEquivPathLanguageTree A₁).trans
    (φ.symm.trans (universalCoverEquivPathLanguageTree A₂).symm)
  have hT₁_ss : IsSelfSimilarTree (universalCover A₁.toRootedGraph) :=
    ⟨isTree_universalCover _, isLocallyFinite_universalCover h₁.isLocallyFinite,
      hasFinitelyManyConeTypes_universalCover h₁.isConnected h₁.isFiniteGraph⟩
  have hcov := (isCovering_universalCoverProj A₂.toRootedGraph
    (A₂.isConnected_toRootedGraph_iff_isReduced.mpr h₂red)).comp ψ.isCovering
  exact (Nat.card_congr e₁.objEquiv).symm ▸
    card_vertices_ge_minimal hT₁_ss (isFiniteGraph_partialDFA A₂) hcov

/-- Characterization of geometrically minimal DFAs by minimal vertex count (Section 1.2 & 4.3). -/
theorem isGeometricallyMinimal_iff_min_vertices {Q : Type u} {Alph : Type v}
    [Finite Q] [Finite Alph] (A : PartialDFA Q Alph) (hA : A.IsReduced) :
    IsGeometricallyMinimal A ↔ ∀ (Q' : Type u) (Alph' : Type v) [Finite Q'] [Finite Alph']
        (B : PartialDFA Q' Alph'), B.IsReduced →
        Nonempty (PathLanguageTree B ≃rq PathLanguageTree A) → Nat.card Q ≤ Nat.card Q' := by
  refine ⟨fun hmin Q' Alph' _ _ B hBred hT ↦
    card_vertices_le_of_isGeometricallyMinimal hmin hBred hT, fun hmin ↦ ?_⟩
  have hAconn := A.isConnected_toRootedGraph_iff_isReduced.mpr hA
  have hAfin := isFiniteGraph_partialDFA A; let T := universalCover A.toRootedGraph
  have hTss : IsSelfSimilarTree T := ⟨isTree_universalCover _,
    isLocallyFinite_universalCover hAfin.isLocallyFinite,
    hasFinitelyManyConeTypes_universalCover hAconn hAfin⟩
  let M := minimalQuotient T; have hMconn := isConnected_minimalQuotient hTss.isTree.isConnected
  have hMfin := isFiniteGraph_minimalQuotient hTss.isLocallyFinite hTss.hasFinitelyManyConeTypes
  have : Finite M := hMfin.1; have : Finite (Quiver.Total M) := hMfin.2
  let eQ' : M ≃ ULift.{u} (Fin (Nat.card M)) := (Finite.equivFin M).trans Equiv.ulift.symm
  let eAlph' : Quiver.Total M ≃ ULift.{v} (Fin (Nat.card (Quiver.Total M))) :=
    (Finite.equivFin (Quiver.Total M)).trans Equiv.ulift.symm
  have hℓM : IsAdmissibleLabelling M (eAlph' : EdgeLabelling M _) := by
    intro q ⟨v₁, f₁⟩ ⟨v₂, f₂⟩ h; cases eAlph'.injective h; rfl
  let D₀ := PartialDFA.ofAdmissibleLabelling M (eAlph' : EdgeLabelling M _)
  let B : PartialDFA (ULift.{u} (Fin (Nat.card M)))
      (ULift.{v} (Fin (Nat.card (Quiver.Total M)))) :=
    { step := fun q a ↦ (D₀.step (eQ'.symm q) a).map eQ', start := eQ' M.root }
  let eBD₀ : B.toRootedGraph ≃rq D₀.toRootedGraph :=
    rootedIsoOfEquiv eQ'.symm (eQ'.symm_apply_apply M.root) fun q₁ q₂ ↦
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, by cases hstep : D₀.step (eQ'.symm q₁) a with
          | none => change Option.map eQ' _ = some q₂ at ha; simp [hstep] at ha
          | some r =>
            change Option.map eQ' _ = some q₂ at ha; rw [hstep, Option.map_some] at ha
            exact congrArg some ((eQ'.symm_apply_apply r).symm.trans
              (congrArg eQ'.symm (Option.some.inj ha)))⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨a,
          (congrArg (Option.map eQ') ha).trans (congrArg some (eQ'.apply_symm_apply q₂))⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eBM := eBD₀.trans (PartialDFA.toRootedGraph_ofAdmissibleLabelling M _ hℓM)
  have hBconn := isConnected_of_iso eBM.symm hMconn
  obtain ⟨φTM, _⟩ := unique_tree_covering hMconn hTss.isTree
    (minimalQuotientProj T) (isCovering_minimalQuotientProj T)
  let ePLT : PathLanguageTree B ≃rq PathLanguageTree A :=
    (universalCoverEquivPathLanguageTree B).symm.trans
      ((universalCoverIsoOfCovering hBconn hMconn eBM.isCovering).trans
        (φTM.symm.trans (universalCoverEquivPathLanguageTree A)))
  have hle := hmin _ _ B (B.isConnected_toRootedGraph_iff_isReduced.mp hBconn) ⟨ePLT⟩
  have hge :=
    card_vertices_ge_minimal hTss hAfin (isCovering_universalCoverProj A.toRootedGraph hAconn)
  exact ⟨hAconn, hAfin, iso_of_card_vertices_eq_minimal hTss hAfin
    (isCovering_universalCoverProj A.toRootedGraph hAconn)
    (le_antisymm ((Nat.card_congr eQ'.symm) ▸ hle) hge)⟩

/-- Every rooted automorphism of a minimal graph fixes vertices (Corollary `\label{AutEdge}`). -/
theorem aut_obj_eq_id_of_isMinimal {A : RootedGraph.{u, v}} (hA : IsMinimalGraph A)
    (g : RootedAut A) : g.obj = id :=
  covering_to_minimal_obj_eq hA.isConnected hA g.isCovering (RootedIso.id A).isCovering

/-- Corollary `\label{AutEdge}`: `\Aut(A) = \Aut_0(A)` for every minimal graph `A`. -/
theorem aut_eq_edgeAut_of_isMinimal {A : RootedGraph.{u, v}} (hA : IsMinimalGraph A) :
    edgeAut A = ⊤ := SetLike.ext fun g ↦
  ⟨fun _ ↦ trivial, fun _ ↦ mem_edgeAut_iff_obj_eq_id.mpr (aut_obj_eq_id_of_isMinimal hA g)⟩

/-- The oriented rose on `r` petals (Example `\label{SmallExamples}`). -/
@[expose] def roseGraph (r : ℕ) : RootedGraph.{0, 0} where
  V := Unit; quiver := ⟨fun _ _ ↦ Fin r⟩; root := ()

theorem isMinimalGraph_roseGraph (r : ℕ) : IsMinimalGraph (roseGraph r) :=
  have hconn : IsConnected (roseGraph r) := fun () ↦ ⟨Quiver.Path.nil⟩
  have : Finite (roseGraph r) := show Finite Unit from inferInstance
  have hfin : IsFiniteGraph (roseGraph r) :=
    isFiniteGraph_of_finite_of_isLocallyFinite fun () ↦ Finite.of_equiv (Fin r)
      ⟨fun i ↦ ⟨(), i⟩, fun s ↦ s.2, fun _ ↦ rfl, fun ⟨(), _⟩ ↦ rfl⟩
  (isMinimalGraph_iff_nerodeRel_implies_proj_eq hconn hfin).mpr fun _ _ _ ↦ rfl

/-- Example `\label{SmallExamples}`: a non-regular self-similar tree has minimal covering quotient
of cardinality at least `2`. -/
theorem card_minimalQuotient_ge_two_of_nonregular {T : RootedGraph.{u, v}}
    (hT : IsSelfSimilarTree T) {v w : T}
    (hne : Nat.card (Quiver.Star v) ≠ Nat.card (Quiver.Star w)) :
    2 ≤ Nat.card (minimalQuotient T) := by
  have hqne : (⟦v⟧ : ConeType T) ≠ ⟦w⟧ := fun h ↦
    let ⟨φ⟩ := coneType_eq_iff.mp h; hne (Nat.card_congr (starEquivOfInducedSubgraphIso φ))
  have : Finite (minimalQuotient T) := hT.hasFinitelyManyConeTypes
  let f : Bool → minimalQuotient T := fun b ↦ if b then ⟦w⟧ else ⟦v⟧
  have hfinj : Function.Injective f := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> first | rfl | exact absurd h hqne | exact absurd h.symm hqne
  simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using
    Nat.card_le_card_of_injective f hfinj

/-! ### 4. Aut-rigid self-similar structures (Section 4.5) -/

/-- `g : RootedAut T` is type-preserving for `S` if `S.typeOf (g.obj v) = S.typeOf v`. -/
@[expose] def IsTypePreserving {T : RootedGraph.{u, v}} (S : SelfSimilarStructure.{u, v, w} T)
    (g : RootedAut T) : Prop := ∀ v : T, S.typeOf (g.obj v) = S.typeOf v

/-- `S` is Aut-rigid if every rooted automorphism of `T` is type-preserving for `S`. -/
@[expose] def IsAutRigid {T : RootedGraph.{u, v}} (S : SelfSimilarStructure.{u, v, w} T) : Prop :=
  ∀ g : RootedAut T, IsTypePreserving S g

/-- Canonical subtree isomorphism `\phi_{v,w} : T_v ≃rq T_w` lifting the identity along a covering
`\pi : T →rq B` (Construction `\label{AutRigMN}`). -/
@[expose] noncomputable def minimalCanonicalIso {T : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hT : IsTree T) {π : T →rq B} (hπ : IsCovering π) {v w : T}
    (h : π.obj v = π.obj w) : T.inducedSubgraph v ≃rq T.inducedSubgraph w :=
  coveringCanonicalIso hT hπ h

/-- The rigid self-similar structure `S_\pi` associated to a covering `\pi : T →rq B` onto a
minimal graph `B` (Construction `\label{AutRigMN}`). -/
@[expose] noncomputable def minimalRigidSelfSimilarStructure {T : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hT : IsTree T) (hB : IsMinimalGraph B)
    {π : T →rq B} (hπ : IsCovering π) : SelfSimilarStructure.{u₁, v₁, u₂} T :=
  let _ : Finite B := hB.isFiniteGraph.finite_vertices; coveringRigidSelfSimilarStructure hT hπ

@[simp] theorem minimalRigidSelfSimilarStructure_typeOf {T : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hT : IsTree T) (hB : IsMinimalGraph B)
    {π : T →rq B} (hπ : IsCovering π) (v : T) :
    (minimalRigidSelfSimilarStructure hT hB hπ).typeOf v = π.obj v := rfl

theorem isRigid_minimalRigidSelfSimilarStructure {T : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hT : IsTree T) (hB : IsMinimalGraph B)
    {π : T →rq B} (hπ : IsCovering π) : (minimalRigidSelfSimilarStructure hT hB hπ).IsRigid :=
  let _ : Finite B := hB.isFiniteGraph.finite_vertices
  isRigid_coveringRigidSelfSimilarStructure hT hπ

/-- Proposition `\label{S0}`: for every covering `\pi : T →rq B` onto a minimal graph `B`, the
associated rigid self-similar structure `S_\pi` is Aut-rigid. -/
theorem isAutRigid_minimalRigidSelfSimilarStructure {T : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} (hT : IsTree T) (hB : IsMinimalGraph B)
    {π : T →rq B} (hπ : IsCovering π) : IsAutRigid (minimalRigidSelfSimilarStructure hT hB hπ) :=
  fun g v ↦ congrFun (covering_to_minimal_obj_eq hT.isConnected hB (hπ.comp g.isCovering) hπ) v

/-- For a geometrically minimal DFA `A`, vertices of `PathLanguageTree A` with isomorphic
subtrees reach the same state of `A`. -/
theorem stateReached_eq_of_subtreeIso_of_isGeometricallyMinimal {Q : Type u} {Alph : Type v}
    {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) {v w : PathLanguageTree A}
    (h : Nonempty ((PathLanguageTree A).inducedSubgraph v ≃rq
      (PathLanguageTree A).inducedSubgraph w)) :
    A.stateReached v.1 v.2 = A.stateReached w.1 w.2 := by
  let e := universalCoverEquivPathLanguageTree A; obtain ⟨ξ⟩ := h
  have hproj := (isMinimalGraph_iff_nerodeRel_implies_proj_eq hA.isConnected hA.isFiniteGraph).mp hA
    (e.symm.obj v) (e.symm.obj w)
    ⟨(e.symm.restrictInduced v).symm.trans (ξ.trans (e.symm.restrictInduced w))⟩
  have hval (z : PathLanguageTree A) :
      A.stateReached z.1 z.2 = (universalCoverProj A.toRootedGraph).obj (e.symm.obj z) := by
    have h1 := congrArg (fun ζ ↦ ζ.obj (e.symm.obj z))
      (pathLanguageTreeProj_comp_universalCoverEquivPathLanguageTree A)
    change (pathLanguageTreeProj A).obj (e.obj (e.symm.obj z)) = _ at h1
    rw [e.apply_symm_apply, pathLanguageTreeProj_obj] at h1; exact h1
  exact (hval v).trans (hproj.trans (hval w).symm)

/-- For a geometrically minimal DFA `A`, every automorphism of `PathLanguageTree A` preserves the
reached state `A.stateReached v.1 v.2` at every vertex `v`. -/
theorem stateReached_aut_eq_of_isGeometricallyMinimal {Q : Type u} {Alph : Type v}
    {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A) :
    A.stateReached (g.obj v).1 (g.obj v).2 = A.stateReached v.1 v.2 :=
  stateReached_eq_of_subtreeIso_of_isGeometricallyMinimal hA ⟨(g.restrictInduced v).symm⟩

/-- Corollary (Section 4.5, line 876): every self-similar tree admits a rigid and Aut-rigid
self-similar structure. -/
theorem exists_rigid_and_autRigid_selfSimilarStructure {T : RootedGraph.{u, v}}
    (hT : IsSelfSimilarTree T) :
    ∃ S : SelfSimilarStructure.{u, v, u} T, S.IsRigid ∧ IsAutRigid S :=
  let hB := isMinimalGraph_minimalQuotient hT; let hπ := isCovering_minimalQuotientProj T
  ⟨minimalRigidSelfSimilarStructure hT.isTree hB hπ,
    isRigid_minimalRigidSelfSimilarStructure hT.isTree hB hπ,
    isAutRigid_minimalRigidSelfSimilarStructure hT.isTree hB hπ⟩

/-! ### 5. Counterexamples for source discrepancies -/

/-- Edge family for `threeVertexForkGraph`: `0 → 1`, `0 → 2`, `1 → 1`, `2 → 2`. -/
@[expose] def threeVertexForkHom : Fin 3 → Fin 3 → Type
  | 0, 1 | 0, 2 | 1, 1 | 2, 2 => Unit
  | _, _ => Empty

/-- Sink-free 3-vertex connected finite graph (`0 → 1`, `0 → 2`, `1 → 1`, `2 → 2`). -/
@[expose] def threeVertexForkGraph : RootedGraph.{0, 0} where
  V := Fin 3; quiver := ⟨threeVertexForkHom⟩; root := 0

theorem isConnected_threeVertexForkGraph : IsConnected threeVertexForkGraph
  | ⟨0, _⟩ => ⟨Quiver.Path.nil⟩
  | ⟨1, _⟩ => ⟨Quiver.Hom.toPath (V := threeVertexForkGraph) (() : threeVertexForkHom 0 1)⟩
  | ⟨2, _⟩ => ⟨Quiver.Hom.toPath (V := threeVertexForkGraph) (() : threeVertexForkHom 0 2)⟩

private theorem isFiniteGraph_fin3 (H : Fin 3 → Fin 3 → Type)
    (hfin : ∀ v w : Fin 3, Finite (H v w)) :
    IsFiniteGraph ({ V := Fin 3, quiver := ⟨H⟩, root := (0 : Fin 3) } : RootedGraph.{0, 0}) :=
  have : Finite ({ V := Fin 3, quiver := ⟨H⟩, root := (0 : Fin 3) } : RootedGraph.{0, 0}) :=
    show Finite (Fin 3) from inferInstance
  isFiniteGraph_of_finite_of_isLocallyFinite fun (v : Fin 3) ↦
    have : ∀ w : Fin 3, Finite (H v w) := hfin v
    show Finite (Σ w : Fin 3, H v w) from inferInstance

theorem isFiniteGraph_threeVertexForkGraph : IsFiniteGraph threeVertexForkGraph :=
  isFiniteGraph_fin3 threeVertexForkHom fun v w ↦ by
    fin_cases v <;> fin_cases w <;>
      first | exact (inferInstance : Finite Unit) | exact (inferInstance : Finite Empty)

/-- Counterexample to the un-repaired `S_A^{\max}` formula in Construction
`\label{example:pathlanguagetree}` (lines 626–629): a rooted automorphism `\psi` of `A_0` whose
unique lift `\hat\psi` fails axiom (M0). -/
theorem exists_lift_aut_not_typePreserving_threeVertexFork :
    let A := threeVertexForkGraph; let r : universalCover A := (universalCover A).root
    ∃ (ψ : RootedAut (A.inducedSubgraph ((universalCoverProj A).obj r)))
      (φ : (universalCover A).inducedSubgraph r ≃rq (universalCover A).inducedSubgraph r),
      (universalCoverProjRestrict A r).comp φ.toRootedHom =
        ψ.toRootedHom.comp (universalCoverProjRestrict A r) ∧
      ∃ u' : (universalCover A).inducedSubgraph r,
        (universalCoverProj A).obj (φ.obj u').1 ≠ (universalCoverProj A).obj u'.1 := by
  intro A r; let swapFin : Fin 3 ≃ Fin 3 :=
    { toFun := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
      invFun := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let eHom : ∀ x y : Fin 3, threeVertexForkHom x y ≃ threeVertexForkHom (swapFin x) (swapFin y)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
    | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => Equiv.refl _
  let ψ := (rootedIsoOfEquiv swapFin rfl eHom : RootedAut A).restrictInduced (0 : Fin 3)
  obtain ⟨φ, hφ, _⟩ := existsUnique_lift_inducedSubgraphIso isConnected_threeVertexForkGraph r r ψ
  let u' : (universalCover A).inducedSubgraph r :=
    ⟨⟨(1 : Fin 3), Quiver.Hom.toPath (V := A) (() : threeVertexForkHom 0 1)⟩,
      ⟨Quiver.Hom.toPath ⟨(() : threeVertexForkHom 0 1), rfl⟩⟩⟩
  refine ⟨ψ, φ, hφ, u', ?_⟩; have h1 := congrArg (fun ξ ↦ (ξ.obj u').1) hφ
  change (universalCoverProj A).obj (φ.obj u').1 = swapFin 1 at h1; rw [h1]; intro h; cases h

/-- Edge family for `threeVertexLeafGraph`: `0 → 0`, `0 → 1`, `0 → 2`. -/
@[expose] def threeVertexLeafHom : Fin 3 → Fin 3 → Type
  | 0, 0 | 0, 1 | 0, 2 => Unit
  | _, _ => Empty

/-- 3-vertex connected finite graph (`0 → 0`, `0 → 1`, `0 → 2`) with infinite universal cover and
two sink vertices `1, 2`. -/
@[expose] def threeVertexLeafGraph : RootedGraph.{0, 0} where
  V := Fin 3; quiver := ⟨threeVertexLeafHom⟩; root := 0

theorem isConnected_threeVertexLeafGraph : IsConnected threeVertexLeafGraph
  | ⟨0, _⟩ => ⟨Quiver.Path.nil⟩
  | ⟨1, _⟩ => ⟨Quiver.Hom.toPath (V := threeVertexLeafGraph) (() : threeVertexLeafHom 0 1)⟩
  | ⟨2, _⟩ => ⟨Quiver.Hom.toPath (V := threeVertexLeafGraph) (() : threeVertexLeafHom 0 2)⟩

theorem isFiniteGraph_threeVertexLeafGraph : IsFiniteGraph threeVertexLeafGraph :=
  isFiniteGraph_fin3 threeVertexLeafHom fun v w ↦ by
    fin_cases v <;> fin_cases w <;>
      first | exact (inferInstance : Finite Unit) | exact (inferInstance : Finite Empty)

private theorem isEmpty_threeVertexLeafHom {a w : Fin 3} (ha : a ≠ 0) :
    IsEmpty (threeVertexLeafHom a w) := by
  fin_cases a <;> [exact absurd rfl ha; (fin_cases w <;> exact ⟨Empty.elim⟩);
    (fin_cases w <;> exact ⟨Empty.elim⟩)]

/-- Counterexample to the un-repaired edge-count clause of Corollary `\label{MinCovQ2}`(ii)
(line 689): `threeVertexLeafGraph` has `3` edges matching `minimalQuotient T`, yet `3 ≠ 2`
vertices so `A ≇ minimalQuotient T`. -/
theorem exists_nonIso_covering_same_card_edges :
    let A := threeVertexLeafGraph; let T := universalCover A
    IsSelfSimilarTree T ∧ IsConnected A ∧ IsFiniteGraph A ∧ IsCovering (universalCoverProj A) ∧
      Nat.card (Quiver.Total A) = Nat.card (Quiver.Total (minimalQuotient T)) ∧
      ¬ Nonempty (A ≃rq minimalQuotient T) := by
  intro A T
  have hconn := isConnected_threeVertexLeafGraph; have hfin := isFiniteGraph_threeVertexLeafGraph
  have hcov := isCovering_universalCoverProj A hconn
  have hTss : IsSelfSimilarTree T := ⟨isTree_universalCover A,
    isLocallyFinite_universalCover hfin.isLocallyFinite,
    hasFinitelyManyConeTypes_universalCover hconn hfin⟩
  obtain ⟨q, hq, hq_comp⟩ := exists_covering_to_minimalQuotient hTss hcov
  have hleaf_sub {v : T} (hv : (v.1 : Fin 3) ≠ (0 : Fin 3)) (x : T.inducedSubgraph v) :
      x = (T.inducedSubgraph v).root := let ⟨_, ⟨p⟩⟩ := x; Subtype.ext <| by
    have hfirst {y : T} (r : Quiver.Path v y) : y = v := by
      induction r with | nil => rfl | cons _ f ih =>
        subst ih; exact (isEmpty_threeVertexLeafHom hv).elim f.1
    exact hfirst p
  have emp {v : T} (hv : (v.1 : Fin 3) ≠ (0 : Fin 3)) {x y : T.inducedSubgraph v}
      (e : x ⟶ y) : False := (isEmpty_threeVertexLeafHom hv).elim
    ((congrArg (fun z : T ↦ z.1) (congrArg Subtype.val (hleaf_sub hv x))) ▸ e.1)
  have hq12 : q.obj (1 : Fin 3) = q.obj (2 : Fin 3) := by
    let v1 : T := ⟨(1 : Fin 3), Quiver.Hom.toPath (V := A) (() : threeVertexLeafHom 0 1)⟩
    let v2 : T := ⟨(2 : Fin 3), Quiver.Hom.toPath (V := A) (() : threeVertexLeafHom 0 2)⟩
    have hv1 : (v1.1 : Fin 3) ≠ (0 : Fin 3) := (by decide : (1 : Fin 3) ≠ 0)
    have hv2 : (v2.1 : Fin 3) ≠ (0 : Fin 3) := (by decide : (2 : Fin 3) ≠ 0)
    change q.obj ((universalCoverProj A).obj v1) = q.obj ((universalCoverProj A).obj v2)
    rw [hq_comp v1, hq_comp v2]; refine coneType_eq_iff.mpr ((nerodeRel_iff _ _ _).mpr ⟨{
      toRootedHom := ⟨⟨fun _ ↦ (T.inducedSubgraph v2).root, fun e ↦ (emp hv1 e).elim⟩, rfl⟩
      invRootedHom := ⟨⟨fun _ ↦ (T.inducedSubgraph v1).root, fun e ↦ (emp hv2 e).elim⟩, rfl⟩
      left_inv := RootedHom.ext' (fun x ↦ (hleaf_sub hv1 x).symm) fun _ _ e ↦ (emp hv1 e).elim
      right_inv :=
        RootedHom.ext' (fun x ↦ (hleaf_sub hv2 x).symm) fun _ _ e ↦ (emp hv2 e).elim }⟩)
  have hBfin := isFiniteGraph_minimalQuotient hTss.isLocallyFinite hTss.hasFinitelyManyConeTypes
  have hnot_iso : ¬ Nonempty (A ≃rq minimalQuotient T) := fun ⟨e⟩ ↦ have : Finite A := hfin.1
    absurd (((Nat.bijective_iff_surjective_and_card q.obj).mpr
      ⟨hq.1, Nat.card_congr e.objEquiv⟩).injective hq12) (by decide : (1 : Fin 3) ≠ 2)
  have hstar_zero (a : Fin 3) (ha : a ≠ 0) : Nat.card (Quiver.Star (U := A) a) = 0 :=
    Nat.card_eq_zero.mpr <| Or.inl ⟨fun ⟨_, e⟩ ↦ (isEmpty_threeVertexLeafHom ha).elim e⟩
  have hq0_ne_1 : q.obj (0 : Fin 3) ≠ q.obj (1 : Fin 3) := fun h ↦ by
    have h0 : Nat.card (Quiver.Star (U := A) (0 : Fin 3)) =
        Nat.card (Quiver.Star (q.obj (0 : Fin 3))) :=
      Nat.card_congr (Equiv.ofBijective (q.toPrefunctor.star (0 : Fin 3)) (hq.star_bijective _))
    have h1 : Nat.card (Quiver.Star (U := A) (1 : Fin 3)) =
        Nat.card (Quiver.Star (q.obj (1 : Fin 3))) :=
      Nat.card_congr (Equiv.ofBijective (q.toPrefunctor.star (1 : Fin 3)) (hq.star_bijective _))
    have : Nonempty (Quiver.Star (U := A) (0 : Fin 3)) :=
      ⟨⟨(0 : Fin 3), (() : threeVertexLeafHom 0 0)⟩⟩
    have : Finite (Quiver.Star (U := threeVertexLeafGraph) (0 : Fin 3)) :=
      hfin.isLocallyFinite (0 : Fin 3)
    exact Nat.ne_of_gt Nat.card_pos (h0.trans ((congrArg (fun x ↦ Nat.card (Quiver.Star x)) h).trans
      (h1.symm.trans (hstar_zero 1 (by decide)))))
  have hedges : Nat.card (Quiver.Total A) = Nat.card (Quiver.Total (minimalQuotient T)) := by
    have : Finite (minimalQuotient T) := hBfin.1
    let : Fintype (minimalQuotient T) := Fintype.ofFinite (minimalQuotient T)
    rw [natCard_total_of_covering hfin hBfin hq, natCard_total_eq_sum_star hBfin]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; obtain ⟨(a : Fin 3), rfl⟩ := hq.1 b
    by_cases ha0 : a = 0
    · subst ha0
      have heq : { x : A // q.obj x = q.obj (0 : Fin 3) } ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨(0 : Fin 3), rfl⟩, fun ⟨(x : Fin 3), hx⟩ ↦ Subtype.ext <| by
          fin_cases x <;> first | rfl | exact absurd hx.symm hq0_ne_1 |
            (rw [hq12] at hq0_ne_1; exact absurd hx.symm hq0_ne_1), fun () ↦ rfl⟩
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_unit, one_mul]
    · rw [← Nat.card_congr (Equiv.ofBijective (q.toPrefunctor.star a) (hq.star_bijective a)),
        hstar_zero a ha0, mul_zero]
  exact ⟨hTss, hconn, hfin, hcov, hedges, hnot_iso⟩

end Papers.arxiv_2312_03334
