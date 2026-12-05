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

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Image
public import Papers.arxiv_2312_03334.Automata
public import Papers.arxiv_2312_03334.Covering
public import Papers.arxiv_2312_03334.MyhillNerode
public import Papers.arxiv_2312_03334.Portraits

import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Action of Tree Automorphisms on Regular Languages and Five-State Examples

Formalization under standard Lean axioms of Section 6 (geometric minimization, path pushing, path
lifting, and conjugated automorphism action on regular languages) together with all four examples
based on the five-state automaton of Tobias Hartnick and Merlin Incerti-Medici, *Automorphisms of
self-similar trees* (`arXiv:2312.03334`).

## Main declarations

* `coveringEdgeFiber`, `FiberAlph`, `fiberLabelling`, `mem_fiberLabelling_iff`,
  `fiberLabelling_injective`, `isAdmissibleLabelling_fiberLabelling`, `geometricMinimizationDFA`,
  `isGeometricallyMinimal_geometricMinimizationDFA`:
  edge-fiber alphabet, admissible fiber labelling, and geometric minimization of a partial DFA
  along a covering morphism.
* `pathLanguageTreePushIso`, `wordPushEquiv`, `pathPush`, `pathPush_eq_wordPushEquiv`,
  `conjAutAction`, `conjAutAction_apply_obj`, `conjAutAction_apply_obj_val`:
  path pushing between path language trees and the conjugated action of the automorphism group on
  regular languages.
* `existsUnique_lift_edge_from`, `existsUnique_lift_second_edge`, `pathLiftFrom`,
  `pathLiftFrom_eq_wordPushEquiv_symm`:
  unique edge-representative lifting and the inductive path-lifting algorithm realizing the inverse
  of word pushing.
* `FiveState`, `FourAlph`, `fiveStateDFA`, `SixAlph`, `twoStateMinDFA`, `fiveStateToTwoState`,
  `isReduced_fiveStateDFA`, `isCovering_fiveStateToTwoState`, `isMinimalGraph_twoStateMinDFA`,
  `natCard_minimalQuotient_fiveStateDFA`, `not_isMinimalGraph_fiveStateDFA`:
  the five-state automaton, its two-state minimal covering quotient, and the explicit covering
  morphism with its six edge fibers.
* `language_reachableClosure_Y_eq_Z`, `language_reachableClosure_eq_iff`,
  `natCard_languageNerodeQuotient_fiveStateDFA`, `edgeAut_fiveStateDFA_eq_top`,
  `not_isAutRigid_inducedRigidSelfSimilarStructure_fiveStateDFA`, `examplePortrait`,
  `definesAut_examplePortrait`, `exampleAut`, `fiveState_wordPush_baacdc`,
  `examplePortrait_evalWord_step2`, `fiveState_wordLift_step3`, `exampleConjAut_apply_baacdc`:
  all four paper examples on the five-state automaton.

## Source correspondence

* Section 6:
  - Construction (Geometric minimization of `A`) and `\eqref{ell'}`: `coveringEdgeFiber`,
    `FiberAlph`, `fiberLabelling`, `mem_fiberLabelling_iff`, `isAdmissibleLabelling_fiberLabelling`,
    `geometricMinimizationDFA`, `isGeometricallyMinimal_geometricMinimizationDFA`.
  - Remark (Action on `L`) and Construction (Path pushing): `pathLanguageTreePushIso`,
    `wordPushEquiv`, `pathPush`, `pathPush_eq_wordPushEquiv`, `conjAutAction`.
  - Lemma `\label{lem:choosingtherightrepresentative}`: `existsUnique_lift_second_edge`.
  - Construction `\label{con:Algorithmtoliftwords}` (Path lifting): `pathLiftFrom`,
    `pathLiftFrom_eq_wordPushEquiv_symm`.
* Section 4.3, Example `\label{exam:geometric.vs.language.myhill.nerode}`:
  `language_reachableClosure_Y_eq_Z`, `language_reachableClosure_eq_iff`,
  `natCard_languageNerodeQuotient_fiveStateDFA`.
* Section 4.3, Example `\label{exam:minimal.vs.geometrically.minimal}`:
  `edgeAut_fiveStateDFA_eq_top`, `edgeAut_eq_top_and_not_isMinimalGraph_fiveStateDFA`.
* Section 4.5, Example (non-Aut-rigid rigid self-similar structure):
  `not_isAutRigid_inducedRigidSelfSimilarStructure_fiveStateDFA`.
* Section 6, Example `\label{exam:how.to.switch.labelings}`:
  `fiveStateDFA`, `twoStateMinDFA`, `fiveStateToTwoState`, `examplePortrait`,
  `definesAut_examplePortrait`, `fiveState_wordPush_baacdc`, `examplePortrait_evalWord_step2`,
  `fiveState_wordLift_step3`, `exampleConjAut_apply_baacdc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03334

universe u v u₁ v₁ u₂ v₂

/-! ### 1. Geometric minimization, path pushing, and path lifting (Section 6) -/

section GeometricMinimization

variable {Q : Type u} {Alph : Type v}

private theorem star_eq_of_total_eq {G : RootedGraph.{u₁, v₁}} {a b₁ b₂ : G}
    {f₁ : a ⟶ b₁} {f₂ : a ⟶ b₂}
    (h : (⟨a, b₁, f₁⟩ : Quiver.Total G) = ⟨a, b₂, f₂⟩) :
    (⟨b₁, f₁⟩ : Quiver.Star a) = ⟨b₂, f₂⟩ := by
  cases h
  rfl

private theorem total_map_surjective_of_isCovering {G₁ : RootedGraph.{u₁, v₁}}
    {G₂ : RootedGraph.{u₂, v₂}} {p : G₁ →rq G₂} (hp : IsCovering p) (e' : Quiver.Total G₂) :
    ∃ e : Quiver.Total G₁, (⟨p.obj e.left, p.obj e.right, p.map e.hom⟩ : Quiver.Total G₂) = e' := by
  rcases e' with ⟨b₁, b₂, f⟩
  obtain ⟨a₁, ha₁⟩ := hp.1 b₁
  subst ha₁
  obtain ⟨⟨a₂, e⟩, he⟩ := (hp.star_bijective a₁).2 ⟨b₂, f⟩
  rcases Sigma.mk.inj_iff.mp he with ⟨ha₂, hmap⟩
  refine ⟨⟨a₁, a₂, e⟩, ?_⟩
  dsimp only
  subst ha₂
  cases eq_of_heq hmap
  rfl

private theorem isCovering_universalCoverMap_of_isCovering {G₁ : RootedGraph.{u₁, v₁}}
    {G₂ : RootedGraph.{u₂, v₂}} {p : G₁ →rq G₂} (hp : IsCovering p) :
    IsCovering (universalCoverMap p) := by
  refine (isCovering_iff_star_bijective_of_isConnected (universalCoverMap p)
    (isConnected_universalCover G₂)).mpr fun x ↦ ?_
  have hcomm :
      ((universalCoverProj G₂).toPrefunctor.star ((universalCoverMap p).obj x) ∘
        (universalCoverMap p).toPrefunctor.star x) =
      (p.toPrefunctor.star ((universalCoverProj G₁).obj x) ∘
        (universalCoverProj G₁).toPrefunctor.star x) := rfl
  have h₂ : Function.Bijective
      ((universalCoverProj G₂).toPrefunctor.star ((universalCoverMap p).obj x)) := by
    rw [← universalCoverStarEquiv_coe]
    exact (universalCoverStarEquiv G₂ ((universalCoverMap p).obj x)).bijective
  have h₁ : Function.Bijective ((universalCoverProj G₁).toPrefunctor.star x) := by
    rw [← universalCoverStarEquiv_coe]
    exact (universalCoverStarEquiv G₁ x).bijective
  exact (Function.Bijective.of_comp_iff' h₂ _).mp
    (hcomm ▸ (hp.star_bijective ((universalCoverProj G₁).obj x)).comp h₁)

private noncomputable def universalCoverIsoOfCovering' {G₁ : RootedGraph.{u₁, v₁}}
    {G₂ : RootedGraph.{u₂, v₂}} {p : G₁ →rq G₂} (hp : IsCovering p) :
    universalCover G₁ ≃rq universalCover G₂ :=
  rootedIsoOfCoveringToTree (isConnected_universalCover G₁) (isTree_universalCover G₂)
    (isCovering_universalCoverMap_of_isCovering hp)

private theorem toWord_cast (A : PartialDFA Q Alph) {q₁ q₂ q₁' q₂' : A.toRootedGraph}
    (h₁ : q₁ = q₁') (h₂ : q₂ = q₂') (γ : Quiver.Path q₁ q₂) :
    A.toWord (γ.cast h₁ h₂) = A.toWord γ := by
  subst h₁ h₂
  rfl

private theorem ofWord_eq_of_toWord_eq (A : PartialDFA Q Alph) {q q' : A.toRootedGraph}
    (γ : Quiver.Path q q') {w : List Alph} (hword : A.toWord γ = w)
    (hw : A.eval? q w = some q') : A.ofWord q w hw = γ := by
  subst hword
  exact A.ofWord_toWord γ

private theorem ofWord_cons_eq (A : PartialDFA Q Alph) (q q₁ q' : A.toRootedGraph) (a : Alph)
    (w : List Alph) (h : A.step q a = some q₁) (hw' : A.eval? q₁ w = some q')
    (hw : A.eval? q (a :: w) = some q') :
    A.ofWord q (a :: w) hw =
      (Quiver.Hom.toPath (⟨a, h⟩ : q ⟶ q₁)).comp (A.ofWord q₁ w hw') := by
  refine ofWord_eq_of_toWord_eq A _ ?_ hw
  rw [A.toWord_comp, A.toWord_ofWord]
  rfl

/-- The edge fiber `p₁⁻¹(e')` of a rooted graph morphism `p : A.toRootedGraph →rq B` over an
edge `e' : Quiver.Total B`. -/
def coveringEdgeFiber {A : PartialDFA Q Alph} {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (e' : Quiver.Total B) :
    Set (Quiver.Total A.toRootedGraph) :=
  { e | (⟨p.obj e.left, p.obj e.right, p.map e.hom⟩ : Quiver.Total B) = e' }

@[simp, grind =]
theorem mem_coveringEdgeFiber_iff {A : PartialDFA Q Alph} {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (e : Quiver.Total A.toRootedGraph) (e' : Quiver.Total B) :
    e ∈ coveringEdgeFiber p e' ↔
      (⟨p.obj e.left, p.obj e.right, p.map e.hom⟩ : Quiver.Total B) = e' :=
  Iff.rfl

/-- The edge-fiber alphabet `Σ' = { p₁⁻¹(e') | e' ∈ E(B) }` associated to a morphism
`p : A.toRootedGraph →rq B`. -/
@[expose] def FiberAlph {A : PartialDFA Q Alph} {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) : Type (max u v) :=
  Set.range (coveringEdgeFiber p)

/-- The canonical fiber labelling `ℓ' : E(B) → FiberAlph p`, sending each edge `e'` to its fiber
`coveringEdgeFiber p e'`. -/
def fiberLabelling {A : PartialDFA Q Alph} {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) : EdgeLabelling B (FiberAlph p) :=
  fun e' ↦ ⟨coveringEdgeFiber p e', e', rfl⟩

/-- Equation `\eqref{ell'}`: an edge `e` of `A` lies in the fiber label `ℓ'(e')` if and only if
`p` maps `e` to `e'`. -/
@[simp, grind =]
theorem mem_fiberLabelling_iff {A : PartialDFA Q Alph} {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (e : Quiver.Total A.toRootedGraph) (e' : Quiver.Total B) :
    e ∈ (fiberLabelling p e').1 ↔
      (⟨p.obj e.left, p.obj e.right, p.map e.hom⟩ : Quiver.Total B) = e' :=
  Iff.rfl

/-- For a covering morphism `p : A.toRootedGraph →rq B`, the edge-fiber labelling `fiberLabelling p`
is globally injective on edges of `B`. -/
theorem fiberLabelling_injective {A : PartialDFA Q Alph} {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p) :
    Function.Injective (fiberLabelling p) := by
  intro e'₁ e'₂ h
  obtain ⟨e, he⟩ := total_map_surjective_of_isCovering hp e'₁
  have h1 : e ∈ (fiberLabelling p e'₁).1 := (mem_fiberLabelling_iff p e e'₁).mpr he
  rw [h, mem_fiberLabelling_iff] at h1
  exact he.symm.trans h1

/-- For a covering morphism `p : A.toRootedGraph →rq B`, `fiberLabelling p` is an admissible edge
labelling of `B`. -/
theorem isAdmissibleLabelling_fiberLabelling {A : PartialDFA Q Alph} {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p) :
    IsAdmissibleLabelling B (fiberLabelling p) := by
  intro q' ⟨v₁, f₁⟩ ⟨v₂, f₂⟩ h
  exact star_eq_of_total_eq (fiberLabelling_injective p hp h)

/-- The geometric minimization partial DFA `A' = (B, ℓ')` over `FiberAlph p` associated to a
partial DFA `A` and a rooted graph morphism `p : A.toRootedGraph →rq B`. -/
@[expose] noncomputable def geometricMinimizationDFA (A : PartialDFA Q Alph)
    {B : RootedGraph.{u₂, v₂}} (p : A.toRootedGraph →rq B) : PartialDFA B (FiberAlph p) :=
  PartialDFA.ofAdmissibleLabelling B (fiberLabelling p)

@[simp]
theorem geometricMinimizationDFA_start (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) :
    (geometricMinimizationDFA A p).start = B.root :=
  rfl

theorem geometricMinimizationDFA_step_fiberLabelling (A : PartialDFA Q Alph)
    {B : RootedGraph.{u₂, v₂}} {p : A.toRootedGraph →rq B} (hp : IsCovering p)
    {q'₁ q'₂ : B} (e' : q'₁ ⟶ q'₂) :
    (geometricMinimizationDFA A p).step q'₁ (fiberLabelling p ⟨q'₁, q'₂, e'⟩) = some q'₂ :=
  PartialDFA.ofAdmissibleLabelling_step_self B (fiberLabelling p)
    (isAdmissibleLabelling_fiberLabelling p hp) e'

/-- Minimality of rooted graphs is invariant under rooted graph isomorphism. -/
theorem isMinimalGraph_of_iso {G₁ : RootedGraph.{u₁, v₁}} {G₂ : RootedGraph.{u₂, v₂}}
    (e : G₁ ≃rq G₂) (h₂ : IsMinimalGraph G₂) : IsMinimalGraph G₁ := by
  have hconn₁ : IsConnected G₁ := isConnected_of_iso e.symm h₂.isConnected
  have hfin₁ : IsFiniteGraph G₁ := isFiniteGraph_of_iso e.symm h₂.isFiniteGraph
  obtain ⟨eM⟩ := h₂.iso_minimalQuotient
  let eUC : universalCover G₁ ≃rq universalCover G₂ :=
    universalCoverIsoOfCovering hconn₁ h₂.isConnected e.isCovering
  exact ⟨hconn₁, hfin₁, ⟨e.trans (eM.trans (minimalQuotientIsoOfIso eUC).symm)⟩⟩

/-- If `p : A.toRootedGraph →rq B` is a covering onto a minimal graph `B`, then
`geometricMinimizationDFA A p` is geometrically minimal. -/
theorem isGeometricallyMinimal_geometricMinimizationDFA (A : PartialDFA Q Alph)
    {B : RootedGraph.{u₂, v₂}} {p : A.toRootedGraph →rq B} (hp : IsCovering p)
    (hB : IsMinimalGraph B) : IsGeometricallyMinimal (geometricMinimizationDFA A p) :=
  isMinimalGraph_of_iso
    (PartialDFA.toRootedGraph_ofAdmissibleLabelling B (fiberLabelling p)
      (isAdmissibleLabelling_fiberLabelling p hp)) hB

private noncomputable def coveringToGeometricMinimization (A : PartialDFA Q Alph)
    {B : RootedGraph.{u₂, v₂}} (p : A.toRootedGraph →rq B) (hp : IsCovering p) :
    A.toRootedGraph →rq (geometricMinimizationDFA A p).toRootedGraph :=
  (PartialDFA.toRootedGraph_ofAdmissibleLabelling B (fiberLabelling p)
    (isAdmissibleLabelling_fiberLabelling p hp)).invRootedHom.comp p

private theorem isCovering_coveringToGeometricMinimization (A : PartialDFA Q Alph)
    {B : RootedGraph.{u₂, v₂}} (p : A.toRootedGraph →rq B) (hp : IsCovering p) :
    IsCovering (coveringToGeometricMinimization A p hp) :=
  (PartialDFA.toRootedGraph_ofAdmissibleLabelling B (fiberLabelling p)
    (isAdmissibleLabelling_fiberLabelling p hp)).symm.isCovering.comp hp

/-- Canonical rooted tree isomorphism `PathLanguageTree A ≃rq PathLanguageTree A'` induced by a
covering morphism `p : A.toRootedGraph →rq B`. -/
noncomputable def pathLanguageTreePushIso (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p) :
    PathLanguageTree A ≃rq PathLanguageTree (geometricMinimizationDFA A p) :=
  (universalCoverEquivPathLanguageTree A).symm.trans
    ((universalCoverIsoOfCovering' (isCovering_coveringToGeometricMinimization A p hp)).trans
      (universalCoverEquivPathLanguageTree (geometricMinimizationDFA A p)))

/-- Word-pushing bijection `P : L_A ≃ L_{A'}` induced by `pathLanguageTreePushIso`. -/
noncomputable def wordPushEquiv (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p) :
    { w // w ∈ A.language } ≃ { w' // w' ∈ (geometricMinimizationDFA A p).language } :=
  (pathLanguageTreePushIso A p hp).objEquiv

/-- Explicit step-by-step path pushing algorithm (Section 6, Construction: Path pushing), mapping
an accepted word `α₁ ⋯ α_n` starting at `q` to the fiber sequence
`[q₀, α₁, q₁] ⋯ [q_{n-1}, α_n, q_n]`. -/
def pathPush (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) :
    ∀ (q : Q) (w : List Alph), (A.eval? q w).isSome → List (FiberAlph p)
  | _, [], _ => []
  | q, a :: w, hw =>
    match h : A.step q a with
    | none => False.elim (by simp [PartialDFA.eval?_cons, h] at hw)
    | some q₁ =>
      have hw' : (A.eval? q₁ w).isSome := by simpa [PartialDFA.eval?_cons, h] using hw
      let e : Quiver.Hom (V := A.toRootedGraph) q q₁ := ⟨a, h⟩
      fiberLabelling p ⟨p.obj q, p.obj q₁, p.map e⟩ :: pathPush A p q₁ w hw'

@[simp]
theorem pathPush_nil (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (q : Q) (hw : (A.eval? q []).isSome := rfl) :
    pathPush A p q [] hw = [] := by
  rfl

theorem pathPush_cons_of_step (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) {q q₁ : Q} {a : Alph} {w : List Alph}
    (h : A.step q a = some q₁) (hw' : (A.eval? q₁ w).isSome)
    (hw : (A.eval? q (a :: w)).isSome := by simpa [PartialDFA.eval?_cons, h] using hw') :
    pathPush A p q (a :: w) hw =
      fiberLabelling p
        ⟨p.obj q, p.obj q₁, p.map (⟨a, h⟩ : Quiver.Hom (V := A.toRootedGraph) q q₁)⟩ ::
        pathPush A p q₁ w hw' := by
  conv_lhs => unfold pathPush
  split
  · rename_i h'; exact absurd (h'.symm.trans h) (by simp)
  · rename_i q₂ h'
    obtain rfl : q₂ = q₁ := Option.some.inj (h'.symm.trans h)
    rfl

private theorem pathPush_eq_toWord_mapPath (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p) :
    ∀ (q : Q) (w : List Alph) {q' : Q} (hw : A.eval? q w = some q')
      (hw' : (A.eval? q w).isSome := Option.isSome_iff_exists.mpr ⟨q', hw⟩),
      pathPush A p q w hw' =
        (geometricMinimizationDFA A p).toWord
          ((coveringToGeometricMinimization A p hp).toPrefunctor.mapPath (A.ofWord q w hw))
  | q, [], q', hw, _ => by
    obtain rfl : q = q' := Option.some.inj hw
    rfl
  | q, a :: w, q', hw, hw' => by
    cases h : A.step q a with
    | none => simp [PartialDFA.eval?_cons, h] at hw
    | some q₁ =>
      have hw₁ : A.eval? q₁ w = some q' := by simpa [PartialDFA.eval?_cons, h] using hw
      have hw₁' : (A.eval? q₁ w).isSome := Option.isSome_iff_exists.mpr ⟨q', hw₁⟩
      have h1 :
          (geometricMinimizationDFA A p).toWord
            ((coveringToGeometricMinimization A p hp).toPrefunctor.mapPath
              (A.ofWord q (a :: w) hw)) =
          (geometricMinimizationDFA A p).toWord
            ((coveringToGeometricMinimization A p hp).toPrefunctor.mapPath
              (Quiver.Hom.toPath (⟨a, h⟩ : Quiver.Hom (V := A.toRootedGraph) q q₁))) ++
          (geometricMinimizationDFA A p).toWord
            ((coveringToGeometricMinimization A p hp).toPrefunctor.mapPath
              (A.ofWord q₁ w hw₁)) := by
        have heq := congrArg
          (fun γ ↦ (geometricMinimizationDFA A p).toWord
            ((coveringToGeometricMinimization A p hp).toPrefunctor.mapPath γ))
          (ofWord_cons_eq A q q₁ q' a w h hw₁ hw)
        exact heq.trans
          ((congrArg (geometricMinimizationDFA A p).toWord
            (Prefunctor.mapPath_comp
              (coveringToGeometricMinimization A p hp).toPrefunctor _ _)).trans
            (PartialDFA.toWord_comp _ _ _))
      have h2 :
          fiberLabelling p
            ⟨p.obj q, p.obj q₁, p.map (⟨a, h⟩ : Quiver.Hom (V := A.toRootedGraph) q q₁)⟩ ::
            pathPush A p q₁ w hw₁' =
          (geometricMinimizationDFA A p).toWord
            ((coveringToGeometricMinimization A p hp).toPrefunctor.mapPath
              (Quiver.Hom.toPath (⟨a, h⟩ : Quiver.Hom (V := A.toRootedGraph) q q₁))) ++
          (geometricMinimizationDFA A p).toWord
            ((coveringToGeometricMinimization A p hp).toPrefunctor.mapPath
              (A.ofWord q₁ w hw₁)) :=
        congrArg (List.cons _) (pathPush_eq_toWord_mapPath A p hp q₁ w hw₁ hw₁')
      exact (pathPush_cons_of_step A p h hw₁' hw').trans (h2.trans h1.symm)

/-- Explicit step-by-step path pushing coincides with `wordPushEquiv A p hp`. -/
theorem pathPush_eq_wordPushEquiv (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p) (w : { w // w ∈ A.language }) :
    pathPush A p A.start w.1 w.2 = (wordPushEquiv A p hp w).1 := by
  have h1 := pathPush_eq_toWord_mapPath A p hp A.start w.1
    (A.eval?_eq_some_stateReached w.1 w.2) w.2
  have h2 : (wordPushEquiv A p hp w).1 =
      (geometricMinimizationDFA A p).toWord
        (((coveringToGeometricMinimization A p hp).toPrefunctor.mapPath
          (A.ofWord A.start w.1 (A.eval?_eq_some_stateReached w.1 w.2))).cast
            (coveringToGeometricMinimization A p hp).map_root rfl) := rfl
  exact h1.trans ((toWord_cast (geometricMinimizationDFA A p) _ _ _).symm.trans h2.symm)

/-- Conjugation isomorphism `RootedAut G₂ ≃* RootedAut G₁` along `φ : G₁ ≃rq G₂`. -/
def rootedAutConjIso {G₁ : RootedGraph.{u₁, v₁}} {G₂ : RootedGraph.{u₂, v₂}} (φ : G₁ ≃rq G₂) :
    RootedAut G₂ ≃* RootedAut G₁ where
  toFun g := (φ.symm.comp g).comp φ
  invFun f := (φ.comp f).comp φ.symm
  left_inv g := by
    apply RootedIso.ext'
    simp only [RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom, RootedHom.comp_assoc,
      RootedIso.right_inv, RootedHom.comp_id]
    rw [← RootedHom.comp_assoc φ.toRootedHom, φ.right_inv, RootedHom.id_comp]
  right_inv f := by
    apply RootedIso.ext'
    simp only [RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom, RootedHom.comp_assoc,
      RootedIso.left_inv, RootedHom.comp_id]
    rw [← RootedHom.comp_assoc φ.invRootedHom, φ.left_inv, RootedHom.id_comp]
  map_mul' g₁ g₂ := by
    apply RootedIso.ext'
    simp only [RootedAut.mul_toRootedHom, RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom,
      RootedHom.comp_assoc]
    congr 1; congr 1
    rw [← RootedHom.comp_assoc φ.toRootedHom, φ.right_inv, RootedHom.id_comp]

@[simp]
theorem rootedAutConjIso_apply_obj {G₁ : RootedGraph.{u₁, v₁}} {G₂ : RootedGraph.{u₂, v₂}}
    (φ : G₁ ≃rq G₂) (g : RootedAut G₂) (v : G₁) :
    (rootedAutConjIso φ g).obj v = φ.symm.obj (g.obj (φ.obj v)) := by
  rfl

/-- Conjugated group isomorphism between `RootedAut (PathLanguageTree A')` and
`RootedAut (PathLanguageTree A)` induced by `pathLanguageTreePushIso` (Section 6, Remark:
Action on `L`). -/
noncomputable def conjAutAction (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p) :
    RootedAut (PathLanguageTree (geometricMinimizationDFA A p)) ≃*
      RootedAut (PathLanguageTree A) :=
  rootedAutConjIso (pathLanguageTreePushIso A p hp)

@[simp]
theorem conjAutAction_apply_obj (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p)
    (g : RootedAut (PathLanguageTree (geometricMinimizationDFA A p)))
    (v : PathLanguageTree A) :
    (conjAutAction A p hp g).obj v = (wordPushEquiv A p hp).symm (g.obj (wordPushEquiv A p hp v)) :=
  by rfl

theorem conjAutAction_apply_obj_val (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p)
    (g : RootedAut (PathLanguageTree (geometricMinimizationDFA A p)))
    (v : PathLanguageTree A) :
    ((conjAutAction A p hp g).obj v).1 =
      ((wordPushEquiv A p hp).symm (g.obj (wordPushEquiv A p hp v))).1 := by
  rfl

/-- Unique lifting of a single edge of `B` starting at `p.obj q` to an edge of `A` starting at
`q` in the corresponding edge fiber. -/
theorem existsUnique_lift_edge_from {A : PartialDFA Q Alph} {B : RootedGraph.{u₂, v₂}}
    {p : A.toRootedGraph →rq B} (hp : IsCovering p) (q : Q) {q'₂ : B} (e' : p.obj q ⟶ q'₂) :
    ∃! e : Quiver.Total A.toRootedGraph,
      e ∈ (fiberLabelling p ⟨p.obj q, q'₂, e'⟩).1 ∧ e.left = q := by
  obtain ⟨⟨q₂, f⟩, hf⟩ := (hp.star_bijective q).2 ⟨q'₂, e'⟩
  rcases Sigma.mk.inj_iff.mp hf with ⟨hq₂, hf'⟩
  refine ⟨⟨q, q₂, f⟩, ⟨?_, rfl⟩, ?_⟩
  · rw [mem_fiberLabelling_iff]
    dsimp only
    subst hq₂
    cases eq_of_heq hf'
    rfl
  · rintro ⟨u, v, g⟩ ⟨hg_mem, rfl⟩
    rw [mem_fiberLabelling_iff] at hg_mem
    have hstar : p.toPrefunctor.star u ⟨v, g⟩ = ⟨q'₂, e'⟩ := star_eq_of_total_eq hg_mem
    have heq := (hp.star_bijective u).1 (hstar.trans hf.symm)
    rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hgf⟩
    cases eq_of_heq hgf
    rfl

/-- Lemma `\label{lem:choosingtherightrepresentative}`: given a length-two path `e'₁ * e'₂` in `B`
and a lift `e₁ ∈ ℓ'(e'₁)` in `A`, there exists a unique lift `e₂ ∈ ℓ'(e'₂)` with
`e₂.left = e₁.right`. -/
theorem existsUnique_lift_second_edge {A : PartialDFA Q Alph} {B : RootedGraph.{u₂, v₂}}
    {p : A.toRootedGraph →rq B} (hp : IsCovering p) {q'₀ q'₁ q'₂ : B}
    (e'₁ : q'₀ ⟶ q'₁) (e'₂ : q'₁ ⟶ q'₂) (e₁ : Quiver.Total A.toRootedGraph)
    (he₁ : e₁ ∈ (fiberLabelling p ⟨q'₀, q'₁, e'₁⟩).1) :
    ∃! e₂ : Quiver.Total A.toRootedGraph,
      e₂ ∈ (fiberLabelling p ⟨q'₁, q'₂, e'₂⟩).1 ∧ e₂.left = e₁.right := by
  rw [mem_fiberLabelling_iff] at he₁
  have hq₁ : p.obj e₁.right = q'₁ := congrArg Quiver.Total.right he₁
  subst hq₁
  exact existsUnique_lift_edge_from hp e₁.right e'₂

/-- Inductive path-lifting algorithm (Construction `\label{con:Algorithmtoliftwords}`): lifts a
word `w'` accepted by `geometricMinimizationDFA A p` from `p.obj q` step-by-step via the unique
edge representative at each state. -/
noncomputable def pathLiftFrom (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p) :
    ∀ (q : Q) (w' : List (FiberAlph p)),
      ((geometricMinimizationDFA A p).eval? (p.obj q) w').isSome → List Alph
  | _, [], _ => []
  | q, a' :: rest, hw' =>
    match hstep : (geometricMinimizationDFA A p).step (p.obj q) a' with
    | none => False.elim (by simp [PartialDFA.eval?_cons, hstep] at hw')
    | some q'₁ =>
      let eB := PartialDFA.toRootedGraph_ofAdmissibleLabelling B (fiberLabelling p)
        (isAdmissibleLabelling_fiberLabelling p hp)
      let e' : p.obj q ⟶ q'₁ :=
        eB.map (⟨a', hstep⟩ : Quiver.Hom (V := (geometricMinimizationDFA A p).toRootedGraph)
          (p.obj q) q'₁)
      let ex := existsUnique_lift_edge_from hp q e'
      let e := ex.choose
      have hq' : p.obj e.right = q'₁ :=
        congrArg Quiver.Total.right ((mem_fiberLabelling_iff p e _).mp ex.choose_spec.1.1)
      have hrest : ((geometricMinimizationDFA A p).eval? (p.obj e.right) rest).isSome := by
        rw [hq']
        simpa [PartialDFA.eval?_cons, hstep] using hw'
      e.hom.1 :: pathLiftFrom A p hp e.right rest hrest

@[simp]
theorem pathLiftFrom_nil (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p) (q : Q)
    (hw' : ((geometricMinimizationDFA A p).eval? (p.obj q) []).isSome := rfl) :
    pathLiftFrom A p hp q [] hw' = [] := by
  rfl

private theorem pathLiftFrom_spec (A : PartialDFA Q Alph) {B : RootedGraph.{u₂, v₂}}
    (p : A.toRootedGraph →rq B) (hp : IsCovering p) :
    ∀ (q : Q) (w' : List (FiberAlph p))
      (hw' : ((geometricMinimizationDFA A p).eval? (p.obj q) w').isSome),
      ∃ hA : (A.eval? q (pathLiftFrom A p hp q w' hw')).isSome,
        pathPush A p q (pathLiftFrom A p hp q w' hw') hA = w'
  | _, [], _ => ⟨rfl, rfl⟩
  | q, a' :: rest, hw' => by
    cases hstep : (geometricMinimizationDFA A p).step (p.obj q) a' with
    | none => simp [PartialDFA.eval?_cons, hstep] at hw'
    | some q'₁ =>
      let eB := PartialDFA.toRootedGraph_ofAdmissibleLabelling B (fiberLabelling p)
        (isAdmissibleLabelling_fiberLabelling p hp)
      let e' : p.obj q ⟶ q'₁ :=
        eB.map (⟨a', hstep⟩ : Quiver.Hom (V := (geometricMinimizationDFA A p).toRootedGraph)
          (p.obj q) q'₁)
      let ex := existsUnique_lift_edge_from hp q e'
      let e := ex.choose
      have he_mem : e ∈ (fiberLabelling p ⟨p.obj q, q'₁, e'⟩).1 := ex.choose_spec.1.1
      have he_left : e.left = q := ex.choose_spec.1.2
      have htot : (⟨p.obj e.left, p.obj e.right, p.map e.hom⟩ : Quiver.Total B) =
          ⟨p.obj q, q'₁, e'⟩ := (mem_fiberLabelling_iff p e _).mp he_mem
      have hq' : p.obj e.right = q'₁ := congrArg Quiver.Total.right htot
      have hrest : ((geometricMinimizationDFA A p).eval? (p.obj e.right) rest).isSome := by
        rw [hq']
        simpa [PartialDFA.eval?_cons, hstep] using hw'
      have hlift_eq : pathLiftFrom A p hp q (a' :: rest) hw' =
          e.hom.1 :: pathLiftFrom A p hp e.right rest hrest := by
        conv_lhs => unfold pathLiftFrom
        split
        · rename_i h'; exact absurd (h'.symm.trans hstep) (by simp)
        · rename_i q'₂ h'
          obtain rfl : q'₂ = q'₁ := Option.some.inj (h'.symm.trans hstep)
          rfl
      obtain ⟨hA_rest, hpush_rest⟩ := pathLiftFrom_spec A p hp e.right rest hrest
      have hstepA : A.step q e.hom.1 = some e.right := he_left ▸ e.hom.2
      have hA_cons : (A.eval? q (e.hom.1 :: pathLiftFrom A p hp e.right rest hrest)).isSome := by
        rw [PartialDFA.eval?_cons, hstepA]
        exact hA_rest
      have hA : (A.eval? q (pathLiftFrom A p hp q (a' :: rest) hw')).isSome :=
        hlift_eq ▸ hA_cons
      refine ⟨hA, ?_⟩
      have hlab : fiberLabelling p ⟨p.obj q, q'₁, e'⟩ = a' :=
        isLabelPreserving_toRootedGraph_ofAdmissibleLabelling B (fiberLabelling p)
          (isAdmissibleLabelling_fiberLabelling p hp)
          (⟨a', hstep⟩ : Quiver.Hom (V := (geometricMinimizationDFA A p).toRootedGraph)
            (p.obj q) q'₁)
      have hhead : fiberLabelling p
          ⟨p.obj q, p.obj e.right,
            p.map (⟨e.hom.1, hstepA⟩ : Quiver.Hom (V := A.toRootedGraph) q e.right)⟩ = a' := by
        have hhe : (⟨p.obj q, p.obj e.right,
            p.map (⟨e.hom.1, hstepA⟩ : Quiver.Hom (V := A.toRootedGraph) q e.right)⟩ :
              Quiver.Total B) = ⟨p.obj q, q'₁, e'⟩ := by
          rcases e with ⟨u, v, f⟩
          dsimp only at he_left htot hstepA ⊢
          subst he_left
          exact htot
        rw [hhe, hlab]
      have hpush_cons := pathPush_cons_of_step A p hstepA hA_rest hA_cons
      rw [hhead, hpush_rest] at hpush_cons
      have hcast : ∀ (u₁ u₂ : List Alph) (hu : u₁ = u₂) (h₁ : (A.eval? q u₁).isSome)
          (h₂ : (A.eval? q u₂).isSome), pathPush A p q u₁ h₁ = pathPush A p q u₂ h₂ := by
        rintro u _ rfl _ _; rfl
      exact (hcast _ _ hlift_eq hA hA_cons).trans hpush_cons

/-- Every word in `(geometricMinimizationDFA A p).language` is evaluable from `p.obj A.start`. -/
theorem eval?_isSome_of_mem_language_geometricMinimizationDFA (A : PartialDFA Q Alph)
    {B : RootedGraph.{u₂, v₂}} (p : A.toRootedGraph →rq B)
    (w' : { w' // w' ∈ (geometricMinimizationDFA A p).language }) :
    ((geometricMinimizationDFA A p).eval? (p.obj A.start) w'.1).isSome := by
  have h : p.obj A.start = (geometricMinimizationDFA A p).start :=
    p.map_root.trans (geometricMinimizationDFA_start A p).symm
  rw [h]
  exact (PartialDFA.mem_language_iff _ _).mp w'.2

/-- The inductive path-lifting algorithm realizes `(wordPushEquiv A p hp).symm`
(Construction `\label{con:Algorithmtoliftwords}`). -/
theorem pathLiftFrom_eq_wordPushEquiv_symm (A : PartialDFA Q Alph)
    {B : RootedGraph.{u₂, v₂}} (p : A.toRootedGraph →rq B) (hp : IsCovering p)
    (w' : { w' // w' ∈ (geometricMinimizationDFA A p).language })
    (hw' : ((geometricMinimizationDFA A p).eval? (p.obj A.start) w'.1).isSome :=
      eval?_isSome_of_mem_language_geometricMinimizationDFA A p w') :
    pathLiftFrom A p hp A.start w'.1 hw' = ((wordPushEquiv A p hp).symm w').1 := by
  obtain ⟨hA, hpush⟩ := pathLiftFrom_spec A p hp A.start w'.1 hw'
  let v : { w // w ∈ A.language } := ⟨pathLiftFrom A p hp A.start w'.1 hw', hA⟩
  have hv : wordPushEquiv A p hp v = w' :=
    Subtype.ext ((pathPush_eq_wordPushEquiv A p hp v).symm.trans hpush)
  exact (congrArg Subtype.val ((wordPushEquiv A p hp).symm_apply_apply v)).symm.trans
    (congrArg (fun x ↦ ((wordPushEquiv A p hp).symm x).1) hv)

end GeometricMinimization

/-! ### 2. The five-state automaton and its two-state minimal quotient (Figures 1 & 4) -/

/-- The five states `ε, W, X, Y, Z` of the paper's running example automaton (Figures 1 and 4). -/
inductive FiveState : Type
  | eps | W | X | Y | Z
  deriving DecidableEq

instance : Fintype FiveState where
  elems := {.eps, .W, .X, .Y, .Z}
  complete x := by cases x <;> decide

/-- The four-letter alphabet `{a, b, c, d}` of `fiveStateDFA`. -/
inductive FourAlph : Type
  | a | b | c | d
  deriving DecidableEq

instance : Fintype FourAlph where
  elems := {.a, .b, .c, .d}
  complete x := by cases x <;> decide

/-- The five-state partial DFA from Figures 1 and 4 (Section 6, Example
`\label{exam:how.to.switch.labelings}`). -/
def fiveStateDFA : PartialDFA FiveState FourAlph where
  step
    | .eps, .a => some .W
    | .eps, .b => some .X
    | .eps, .c => some .Y
    | .eps, .d => some .Z
    | .W, .a => some .W
    | .W, .c => some .Y
    | .X, .b => some .X
    | .X, .a => some .W
    | .Y, .c => some .Y
    | .Y, .d => some .Z
    | .Z, .d => some .Z
    | .Z, .c => some .Y
    | _, _ => none
  start := .eps

/-- The six-letter fiber alphabet `{α₁, α₂, α₃, α₄, β₁, β₂}` of the two-state geometric
minimization `twoStateMinDFA`. -/
inductive SixAlph : Type
  | α1 | α2 | α3 | α4 | β1 | β2
  deriving DecidableEq

instance : Fintype SixAlph where
  elems := {.α1, .α2, .α3, .α4, .β1, .β2}
  complete x := by cases x <;> decide

/-- The two-state minimal covering quotient DFA `A'` over `SixAlph` with root state `false` (`ε'`)
and non-root state `true` (`v`). -/
def twoStateMinDFA : PartialDFA Bool SixAlph where
  step
    | false, .α1 | false, .α2 | false, .α3 | false, .α4 => some true
    | true, .β1 | true, .β2 => some true
    | _, _ => none
  start := false

private def fiveStateToTwoStateObj : FiveState → Bool
  | .eps => false
  | _ => true

private def fiveStateToTwoStateMap {q₁ q₂ : fiveStateDFA.toRootedGraph} (e : q₁ ⟶ q₂) :
    Quiver.Hom (V := twoStateMinDFA.toRootedGraph)
      (fiveStateToTwoStateObj q₁) (fiveStateToTwoStateObj q₂) :=
  match q₁, q₂, e with
  | .eps, .W, ⟨.a, _⟩ => ⟨.α1, rfl⟩
  | .eps, .X, ⟨.b, _⟩ => ⟨.α2, rfl⟩
  | .eps, .Y, ⟨.c, _⟩ => ⟨.α3, rfl⟩
  | .eps, .Z, ⟨.d, _⟩ => ⟨.α4, rfl⟩
  | .W, .W, ⟨.a, _⟩ => ⟨.β1, rfl⟩
  | .W, .Y, ⟨.c, _⟩ => ⟨.β2, rfl⟩
  | .X, .X, ⟨.b, _⟩ => ⟨.β1, rfl⟩
  | .X, .W, ⟨.a, _⟩ => ⟨.β2, rfl⟩
  | .Y, .Y, ⟨.c, _⟩ => ⟨.β1, rfl⟩
  | .Y, .Z, ⟨.d, _⟩ => ⟨.β2, rfl⟩
  | .Z, .Z, ⟨.d, _⟩ => ⟨.β1, rfl⟩
  | .Z, .Y, ⟨.c, _⟩ => ⟨.β2, rfl⟩

/-- Explicit covering morphism from `fiveStateDFA.toRootedGraph` to `twoStateMinDFA.toRootedGraph`
whose six edge fibers match lines 1357–1359 of the paper. -/
def fiveStateToTwoState : fiveStateDFA.toRootedGraph →rq twoStateMinDFA.toRootedGraph where
  toPrefunctor :=
    { obj := fiveStateToTwoStateObj
      map := fiveStateToTwoStateMap }
  map_root := rfl

/-- `fiveStateDFA` is reduced: all five states are reachable from `.eps` in at most one step. -/
theorem isReduced_fiveStateDFA : fiveStateDFA.IsReduced
  | .eps => ⟨[], rfl⟩
  | .W => ⟨[.a], rfl⟩
  | .X => ⟨[.b], rfl⟩
  | .Y => ⟨[.c], rfl⟩
  | .Z => ⟨[.d], rfl⟩

/-- `twoStateMinDFA` is reduced: `false` is reached by `[]` and `true` by `[.α1]`. -/
theorem isReduced_twoStateMinDFA : twoStateMinDFA.IsReduced
  | false => ⟨[], rfl⟩
  | true => ⟨[.α1], rfl⟩

/-- `fiveStateToTwoState` is a covering morphism onto `twoStateMinDFA.toRootedGraph`. -/
theorem isCovering_fiveStateToTwoState : IsCovering fiveStateToTwoState := by
  refine (isCovering_iff_star_bijective_of_isConnected fiveStateToTwoState
    (twoStateMinDFA.isConnected_toRootedGraph_iff_isReduced.mpr isReduced_twoStateMinDFA)).mpr ?_
  intro q
  refine ⟨?_, ?_⟩
  · rintro ⟨q₁, ⟨x₁, h₁⟩⟩ ⟨q₂, ⟨x₂, h₂⟩⟩ heq
    cases q <;> cases x₁ <;> cases x₂ <;> cases h₁ <;> cases h₂ <;>
      first | rfl | cases heq
  · rintro ⟨b, ⟨x, hx⟩⟩
    change twoStateMinDFA.step (fiveStateToTwoStateObj q) x = some b at hx
    cases q <;> cases x <;> cases hx
    · exact ⟨⟨.W, ⟨.a, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.X, ⟨.b, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.Y, ⟨.c, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.Z, ⟨.d, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.W, ⟨.a, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.Y, ⟨.c, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.X, ⟨.b, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.W, ⟨.a, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.Y, ⟨.c, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.Z, ⟨.d, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.Z, ⟨.d, rfl⟩⟩, rfl⟩
    · exact ⟨⟨.Y, ⟨.c, rfl⟩⟩, rfl⟩

private def twoStateStarFalseEquiv :
    Quiver.Star (U := twoStateMinDFA.toRootedGraph) false ≃ Fin 4 where
  toFun
    | ⟨true, ⟨.α1, _⟩⟩ => 0
    | ⟨true, ⟨.α2, _⟩⟩ => 1
    | ⟨true, ⟨.α3, _⟩⟩ => 2
    | ⟨true, ⟨.α4, _⟩⟩ => 3
  invFun
    | ⟨0, _⟩ => ⟨true, ⟨.α1, rfl⟩⟩
    | ⟨1, _⟩ => ⟨true, ⟨.α2, rfl⟩⟩
    | ⟨2, _⟩ => ⟨true, ⟨.α3, rfl⟩⟩
    | ⟨3, _⟩ => ⟨true, ⟨.α4, rfl⟩⟩
  left_inv := fun ⟨_, ⟨x, hx⟩⟩ ↦ by cases x <;> cases hx <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl

private def twoStateStarTrueEquiv :
    Quiver.Star (U := twoStateMinDFA.toRootedGraph) true ≃ Fin 2 where
  toFun
    | ⟨true, ⟨.β1, _⟩⟩ => 0
    | ⟨true, ⟨.β2, _⟩⟩ => 1
  invFun
    | ⟨0, _⟩ => ⟨true, ⟨.β1, rfl⟩⟩
    | ⟨1, _⟩ => ⟨true, ⟨.β2, rfl⟩⟩
  left_inv := fun ⟨_, ⟨x, hx⟩⟩ ↦ by cases x <;> cases hx <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl

/-- `twoStateMinDFA.toRootedGraph` is a minimal graph: its two vertices have distinct out-degrees
`4` and `2`. -/
theorem isMinimalGraph_twoStateMinDFA : IsMinimalGraph twoStateMinDFA.toRootedGraph := by
  have hconn := twoStateMinDFA.isConnected_toRootedGraph_iff_isReduced.mpr isReduced_twoStateMinDFA
  have hfin := isFiniteGraph_partialDFA twoStateMinDFA
  rw [isMinimalGraph_iff_nerodeRel_implies_proj_eq hconn hfin]
  intro u v ⟨φ⟩
  have hcard : Nat.card (Quiver.Star u.1) = Nat.card (Quiver.Star v.1) := by
    have h1 := Nat.card_congr (universalCoverStarEquiv twoStateMinDFA.toRootedGraph u)
    have h2 := Nat.card_congr (universalCoverStarEquiv twoStateMinDFA.toRootedGraph v)
    have h3 := Nat.card_congr (starEquivOfInducedSubgraphIso φ)
    exact h1.symm.trans (h3.trans h2)
  cases hu : u.1 <;> cases hv : v.1
  · exact hu.trans hv.symm
  · rw [hu, hv, Nat.card_congr twoStateStarFalseEquiv, Nat.card_congr twoStateStarTrueEquiv,
      Nat.card_fin, Nat.card_fin] at hcard
    exact absurd hcard (by decide)
  · rw [hu, hv, Nat.card_congr twoStateStarFalseEquiv, Nat.card_congr twoStateStarTrueEquiv,
      Nat.card_fin, Nat.card_fin] at hcard
    exact absurd hcard (by decide)
  · exact hu.trans hv.symm

/-- `twoStateMinDFA` is geometrically minimal. -/
theorem isGeometricallyMinimal_twoStateMinDFA : IsGeometricallyMinimal twoStateMinDFA :=
  isMinimalGraph_twoStateMinDFA

/-- The minimal covering quotient of `PathLanguageTree fiveStateDFA` has exactly `2` vertices
(Example `\label{SmallExamples}`). -/
theorem natCard_minimalQuotient_fiveStateDFA :
    Nat.card (minimalQuotient (PathLanguageTree fiveStateDFA)) = 2 := by
  have hconn5 := fiveStateDFA.isConnected_toRootedGraph_iff_isReduced.mpr isReduced_fiveStateDFA
  have hconn2 := twoStateMinDFA.isConnected_toRootedGraph_iff_isReduced.mpr isReduced_twoStateMinDFA
  obtain ⟨eM2⟩ := isMinimalGraph_twoStateMinDFA.iso_minimalQuotient
  let eTree : PathLanguageTree fiveStateDFA ≃rq universalCover twoStateMinDFA.toRootedGraph :=
    (universalCoverEquivPathLanguageTree fiveStateDFA).symm.trans
      (universalCoverIsoOfCovering hconn5 hconn2 isCovering_fiveStateToTwoState)
  let eQuot : minimalQuotient (PathLanguageTree fiveStateDFA) ≃rq twoStateMinDFA.toRootedGraph :=
    (minimalQuotientIsoOfIso eTree).trans eM2.symm
  rw [Nat.card_congr eQuot.objEquiv]
  change Nat.card Bool = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private def fiveStateEquivFin5 : FiveState ≃ Fin 5 where
  toFun
    | .eps => 0
    | .W => 1
    | .X => 2
    | .Y => 3
    | .Z => 4
  invFun
    | ⟨0, _⟩ => .eps
    | ⟨1, _⟩ => .W
    | ⟨2, _⟩ => .X
    | ⟨3, _⟩ => .Y
    | ⟨4, _⟩ => .Z
  left_inv q := by cases q <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `fiveStateDFA.toRootedGraph` is not minimal, since it has `5` vertices while its minimal
covering quotient has `2` vertices. -/
theorem not_isMinimalGraph_fiveStateDFA : ¬ IsMinimalGraph fiveStateDFA.toRootedGraph := by
  intro hmin
  obtain ⟨e⟩ := hmin.iso_minimalQuotient
  let eQ := e.trans (minimalQuotientIsoOfIso (universalCoverEquivPathLanguageTree fiveStateDFA))
  have hcard : Nat.card FiveState = 2 :=
    (Nat.card_congr eQ.objEquiv).trans natCard_minimalQuotient_fiveStateDFA
  rw [Nat.card_congr fiveStateEquivFin5, Nat.card_fin] at hcard
  exact absurd hcard (by decide)

/-- `fiveStateDFA` is not geometrically minimal. -/
theorem not_isGeometricallyMinimal_fiveStateDFA : ¬ IsGeometricallyMinimal fiveStateDFA :=
  not_isMinimalGraph_fiveStateDFA

/-! ### 3. Example `\label{exam:geometric.vs.language.myhill.nerode}` (Section 4.3) -/

private theorem map_step_reachableClosure {Q : Type u} {Alph : Type v}
    (A : PartialDFA Q Alph) (q : Q) (s : { q' : Q // A.IsReachable q q' }) (x : Alph) :
    ((A.reachableClosure q).step s x).map Subtype.val = A.step s.1 x := by
  change Option.map Subtype.val (match h : A.step s.1 x with
    | none => (none : Option { q' : Q // A.IsReachable q q' })
    | some q'' => some ⟨q'', A.isReachable_trans s.2 ⟨[x], by simpa using h⟩⟩) = A.step s.1 x
  split <;> rename_i h <;> exact h.symm

private theorem map_eval?_reachableClosure {Q : Type u} {Alph : Type v}
    (A : PartialDFA Q Alph) (q : Q) (s : { q' : Q // A.IsReachable q q' }) (w : List Alph) :
    ((A.reachableClosure q).eval? s w).map Subtype.val = A.eval? s.1 w := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [PartialDFA.eval?_cons, PartialDFA.eval?_cons]
    have hstep := map_step_reachableClosure A q s x
    cases h : (A.reachableClosure q).step s x with
    | none => rw [h] at hstep; rw [← hstep]; rfl
    | some s' => rw [h] at hstep; rw [← hstep]; exact ih s'

private theorem mem_language_reachableClosure_iff {Q : Type u} {Alph : Type v}
    (A : PartialDFA Q Alph) (q : Q) (w : List Alph) :
    w ∈ (A.reachableClosure q).language ↔ (A.eval? q w).isSome := by
  rw [PartialDFA.mem_language_iff, ← Option.isSome_map (f := Subtype.val),
    map_eval?_reachableClosure]
  rfl

/-- Example `\label{exam:geometric.vs.language.myhill.nerode}` (part 1): states `Y` and `Z` of
`fiveStateDFA` are classically Myhill–Nerode equivalent. -/
theorem language_reachableClosure_Y_eq_Z :
    (fiveStateDFA.reachableClosure .Y).language = (fiveStateDFA.reachableClosure .Z).language := by
  ext w
  rw [mem_language_reachableClosure_iff, mem_language_reachableClosure_iff]
  cases w with
  | nil => rfl
  | cons x w' =>
    have hstep : fiveStateDFA.step .Y x = fiveStateDFA.step .Z x := by cases x <;> rfl
    rw [PartialDFA.eval?_cons, PartialDFA.eval?_cons, hstep]

/-- Example `\label{exam:geometric.vs.language.myhill.nerode}` (part 2): two states of
`fiveStateDFA` are classically Myhill–Nerode equivalent if and only if they are equal or form the
pair `{Y, Z}`. -/
theorem language_reachableClosure_eq_iff (q₁ q₂ : FiveState) :
    (fiveStateDFA.reachableClosure q₁).language = (fiveStateDFA.reachableClosure q₂).language ↔
      q₁ = q₂ ∨ (q₁ = .Y ∧ q₂ = .Z) ∨ (q₁ = .Z ∧ q₂ = .Y) := by
  constructor
  · intro h
    have hmem (x : FourAlph) :
        (fiveStateDFA.step q₁ x).isSome ↔ (fiveStateDFA.step q₂ x).isSome := by
      have h1 := congrFun (congrArg Membership.mem h) [x]
      simp only [mem_language_reachableClosure_iff, PartialDFA.eval?_singleton, eq_iff_iff] at h1
      exact h1
    cases q₁ <;> cases q₂
    · exact Or.inl rfl
    · exact absurd ((hmem .b).mp rfl) (by decide)
    · exact absurd ((hmem .c).mp rfl) (by decide)
    · exact absurd ((hmem .a).mp rfl) (by decide)
    · exact absurd ((hmem .a).mp rfl) (by decide)
    · exact absurd ((hmem .b).mpr rfl) (by decide)
    · exact Or.inl rfl
    · exact absurd ((hmem .c).mp rfl) (by decide)
    · exact absurd ((hmem .a).mp rfl) (by decide)
    · exact absurd ((hmem .a).mp rfl) (by decide)
    · exact absurd ((hmem .c).mpr rfl) (by decide)
    · exact absurd ((hmem .c).mpr rfl) (by decide)
    · exact Or.inl rfl
    · exact absurd ((hmem .a).mp rfl) (by decide)
    · exact absurd ((hmem .a).mp rfl) (by decide)
    · exact absurd ((hmem .a).mpr rfl) (by decide)
    · exact absurd ((hmem .a).mpr rfl) (by decide)
    · exact absurd ((hmem .a).mpr rfl) (by decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd ((hmem .a).mpr rfl) (by decide)
    · exact absurd ((hmem .a).mpr rfl) (by decide)
    · exact absurd ((hmem .a).mpr rfl) (by decide)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact language_reachableClosure_Y_eq_Z
    · exact language_reachableClosure_Y_eq_Z.symm

private def fiveStateToFin4 : FiveState → Fin 4
  | .eps => 0
  | .W => 1
  | .X => 2
  | .Y => 3
  | .Z => 3

/-- Example `\label{exam:geometric.vs.language.myhill.nerode}` (part 3): the classical
language-minimal Myhill–Nerode quotient of `fiveStateDFA` has `4` states, whereas its minimal
covering quotient has only `2` vertices (`natCard_minimalQuotient_fiveStateDFA`). -/
theorem natCard_languageNerodeQuotient_fiveStateDFA :
    Nat.card (Quotient (Setoid.ker fun q : FiveState ↦ (fiveStateDFA.reachableClosure q).language))
      = 4 := by
  let S := Setoid.ker fun q : FiveState ↦ (fiveStateDFA.reachableClosure q).language
  let e : Quotient S ≃ Fin 4 :=
    { toFun := Quotient.lift fiveStateToFin4 fun q₁ q₂ h ↦ by
        rcases (language_reachableClosure_eq_iff q₁ q₂).mp h with
          rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      invFun := fun
        | ⟨0, _⟩ => Quotient.mk S .eps
        | ⟨1, _⟩ => Quotient.mk S .W
        | ⟨2, _⟩ => Quotient.mk S .X
        | ⟨3, _⟩ => Quotient.mk S .Y
      left_inv := Quotient.ind fun q ↦ by
        cases q
        · rfl
        · rfl
        · rfl
        · rfl
        · exact Quotient.sound language_reachableClosure_Y_eq_Z
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-! ### 4. Example `\label{exam:minimal.vs.geometrically.minimal}` (Section 4.3) -/

private theorem fiveState_incoming_X {u : fiveStateDFA.toRootedGraph}
    (e : Quiver.Hom (V := fiveStateDFA.toRootedGraph) u .X) : u = .eps ∨ u = .X := by
  rcases e with ⟨x, hx⟩
  cases u <;> cases x <;> cases hx
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem fiveState_outgoing_X {v : fiveStateDFA.toRootedGraph}
    (e : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .X v) : v = .X ∨ v = .W := by
  rcases e with ⟨x, hx⟩
  cases x <;> cases hx
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem fiveState_outgoing_W {v : fiveStateDFA.toRootedGraph}
    (e : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .W v) : v = .W ∨ v = .Y := by
  rcases e with ⟨x, hx⟩
  cases x <;> cases hx
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Example `\label{exam:minimal.vs.geometrically.minimal}`: every rooted graph automorphism of
`fiveStateDFA.toRootedGraph` fixes all five vertices, i.e.,
`edgeAut fiveStateDFA.toRootedGraph = ⊤`. -/
theorem edgeAut_fiveStateDFA_eq_top : edgeAut fiveStateDFA.toRootedGraph = ⊤ := by
  refine SetLike.ext fun g ↦ ⟨fun _ ↦ trivial, fun _ ↦ (mem_edgeAut_iff).mpr ?_⟩
  have heps : g.obj .eps = .eps := g.obj_root
  have hsymm_eps : g.symm.obj .eps = .eps := g.symm.obj_root
  have hX : g.obj .X = .X := by
    have hcontra (r : FiveState) (hr_eps : r ≠ .eps) (hr_ne : r ≠ g.obj .X)
        (e : Quiver.Hom (V := fiveStateDFA.toRootedGraph) r (g.obj .X)) : False := by
      let e' : Quiver.Hom (V := fiveStateDFA.toRootedGraph) (g.symm.obj r) .X :=
        Quiver.homOfEq (g.symm.map e) rfl (g.symm_apply_apply .X)
      rcases fiveState_incoming_X e' with h | h
      · exact hr_eps (g.symm.obj_bijective.injective (h.trans hsymm_eps.symm))
      · exact hr_ne (g.symm.obj_bijective.injective (h.trans (g.symm_apply_apply .X).symm))
    cases hq : g.obj .X
    · exact absurd (g.obj_bijective.injective (hq.trans heps.symm)) (fun h ↦ by cases h)
    · exact False.elim (hcontra .X (fun h ↦ by cases h) (hq ▸ fun h ↦ by cases h)
        (hq ▸ (⟨.a, rfl⟩ : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .X .W)))
    · rfl
    · exact False.elim (hcontra .W (fun h ↦ by cases h) (hq ▸ fun h ↦ by cases h)
        (hq ▸ (⟨.c, rfl⟩ : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .W .Y)))
    · exact False.elim (hcontra .Y (fun h ↦ by cases h) (hq ▸ fun h ↦ by cases h)
        (hq ▸ (⟨.d, rfl⟩ : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .Y .Z)))
  have hW : g.obj .W = .W := by
    let e' : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .X (g.obj .W) :=
      Quiver.homOfEq (g.map (⟨.a, rfl⟩ : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .X .W)) hX rfl
    rcases fiveState_outgoing_X e' with h | h
    · exact absurd (g.obj_bijective.injective (h.trans hX.symm)) (fun h' ↦ by cases h')
    · exact h
  have hY : g.obj .Y = .Y := by
    let e' : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .W (g.obj .Y) :=
      Quiver.homOfEq (g.map (⟨.c, rfl⟩ : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .W .Y)) hW rfl
    rcases fiveState_outgoing_W e' with h | h
    · exact absurd (g.obj_bijective.injective (h.trans hW.symm)) (fun h' ↦ by cases h')
    · exact h
  have hZ : g.obj .Z = .Z := by
    cases hz : g.obj .Z
    · exact absurd (g.obj_bijective.injective (hz.trans heps.symm)) (fun h ↦ by cases h)
    · exact absurd (g.obj_bijective.injective (hz.trans hW.symm)) (fun h ↦ by cases h)
    · exact absurd (g.obj_bijective.injective (hz.trans hX.symm)) (fun h ↦ by cases h)
    · exact absurd (g.obj_bijective.injective (hz.trans hY.symm)) (fun h ↦ by cases h)
    · rfl
  intro q
  cases q
  · exact heps
  · exact hW
  · exact hX
  · exact hY
  · exact hZ

/-- Refutation of the converse of Corollary `\label{AutEdge}` (Example
`\label{exam:minimal.vs.geometrically.minimal}`): `fiveStateDFA.toRootedGraph` satisfies
`\Aut(A) = \Aut_0(A)` yet is not minimal. -/
theorem edgeAut_eq_top_and_not_isMinimalGraph_fiveStateDFA :
    edgeAut fiveStateDFA.toRootedGraph = ⊤ ∧ ¬ IsMinimalGraph fiveStateDFA.toRootedGraph :=
  ⟨edgeAut_fiveStateDFA_eq_top, not_isMinimalGraph_fiveStateDFA⟩

/-! ### 5. Example (Section 4.5): non-Aut-rigid rigid self-similar structure -/

private def swapAlpha12 : SixAlph ≃ SixAlph where
  toFun
    | .α1 => .α2
    | .α2 => .α1
    | x => x
  invFun
    | .α1 => .α2
    | .α2 => .α1
    | x => x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private theorem twoStateMinDFA_step_swapAlpha12 (q : Bool) (x : SixAlph) :
    twoStateMinDFA.step q (swapAlpha12 x) = twoStateMinDFA.step q x := by
  cases q <;> cases x <;> rfl

private def twoStateSwapAlpha12Aut : RootedAut twoStateMinDFA.toRootedGraph :=
  rootedIsoOfEquiv (Equiv.refl Bool) rfl fun q₁ _q₂ ↦
    { toFun := fun ⟨x, hx⟩ ↦ ⟨swapAlpha12 x, (twoStateMinDFA_step_swapAlpha12 q₁ x).trans hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨swapAlpha12 x, (twoStateMinDFA_step_swapAlpha12 q₁ x).trans hx⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (swapAlpha12.left_inv x)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (swapAlpha12.right_inv x) }

/-- Example (Section 4.5, lines 881–885): the rigid self-similar structure on
`universalCover fiveStateDFA.toRootedGraph` induced by the covering onto
`fiveStateDFA.toRootedGraph` is not Aut-rigid, since swapping the `[a]` and `[b]` subtrees maps a
vertex of type `W` to a vertex of type `X`. -/
theorem not_isAutRigid_inducedRigidSelfSimilarStructure_fiveStateDFA :
    ¬ IsAutRigid (inducedRigidSelfSimilarStructure fiveStateDFA.toRootedGraph
      (fiveStateDFA.isConnected_toRootedGraph_iff_isReduced.mpr isReduced_fiveStateDFA)
      (isFiniteGraph_partialDFA fiveStateDFA)) := by
  intro hrig
  have hconn5 := fiveStateDFA.isConnected_toRootedGraph_iff_isReduced.mpr isReduced_fiveStateDFA
  have hconn2 := twoStateMinDFA.isConnected_toRootedGraph_iff_isReduced.mpr isReduced_twoStateMinDFA
  let eCov : universalCover fiveStateDFA.toRootedGraph ≃rq
      universalCover twoStateMinDFA.toRootedGraph :=
    universalCoverIsoOfCovering hconn5 hconn2 isCovering_fiveStateToTwoState
  let g₂ : RootedAut (universalCover twoStateMinDFA.toRootedGraph) :=
    universalCoverIsoOfCovering hconn2 hconn2 twoStateSwapAlpha12Aut.isCovering
  let g : RootedAut (universalCover fiveStateDFA.toRootedGraph) := rootedAutConjIso eCov g₂
  let vW : universalCover fiveStateDFA.toRootedGraph :=
    ⟨.W, Quiver.Hom.toPath (⟨.a, rfl⟩ : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .eps .W)⟩
  let vX : universalCover fiveStateDFA.toRootedGraph :=
    ⟨.X, Quiver.Hom.toPath (⟨.b, rfl⟩ : Quiver.Hom (V := fiveStateDFA.toRootedGraph) .eps .X)⟩
  have hgvW : g.obj vW = vX := by
    have he1 : eCov.toRootedHom = universalCoverMap fiveStateToTwoState := rfl
    have he2 : g₂.toRootedHom = universalCoverMap twoStateSwapAlpha12Aut.toRootedHom := rfl
    have hstep : g₂.obj (eCov.obj vW) = eCov.obj vX := by
      change g₂.toRootedHom.toPrefunctor.obj (eCov.toRootedHom.toPrefunctor.obj vW) =
        eCov.toRootedHom.toPrefunctor.obj vX
      rw [he1, he2]
      rfl
    change eCov.symm.obj (g₂.obj (eCov.obj vW)) = vX
    rw [hstep, eCov.symm_apply_apply]
  have htype := hrig g vW
  change (universalCoverProj fiveStateDFA.toRootedGraph).obj (g.obj vW) =
    (universalCoverProj fiveStateDFA.toRootedGraph).obj vW at htype
  rw [hgvW] at htype
  cases htype

/-! ### 6. Example `\label{exam:how.to.switch.labelings}` (Section 6) -/

/-- The unique directed edge of `twoStateMinDFA.toRootedGraph` carrying a given letter of
`SixAlph`. -/
def edgeOfSixAlph : SixAlph → Quiver.Total twoStateMinDFA.toRootedGraph
  | .α1 => ⟨false, true, ⟨.α1, rfl⟩⟩
  | .α2 => ⟨false, true, ⟨.α2, rfl⟩⟩
  | .α3 => ⟨false, true, ⟨.α3, rfl⟩⟩
  | .α4 => ⟨false, true, ⟨.α4, rfl⟩⟩
  | .β1 => ⟨true, true, ⟨.β1, rfl⟩⟩
  | .β2 => ⟨true, true, ⟨.β2, rfl⟩⟩

private theorem edgeOfSixAlph_hom_eq (e' : Quiver.Total twoStateMinDFA.toRootedGraph) :
    edgeOfSixAlph e'.hom.1 = e' := by
  rcases e' with ⟨q₁, q₂, ⟨x, hx⟩⟩
  cases q₁ <;> cases x <;> cases hx <;> rfl

/-- Explicit bijection between `SixAlph` and `FiberAlph fiveStateToTwoState`. -/
noncomputable def sixAlphEquivFiberAlph : SixAlph ≃ FiberAlph fiveStateToTwoState :=
  Equiv.ofBijective (fun x ↦ fiberLabelling fiveStateToTwoState (edgeOfSixAlph x))
    ⟨fun x₁ x₂ h ↦ by
      have htot := fiberLabelling_injective fiveStateToTwoState isCovering_fiveStateToTwoState h
      have h1 : (edgeOfSixAlph x₁).hom.1 = x₁ := by cases x₁ <;> rfl
      have h2 : (edgeOfSixAlph x₂).hom.1 = x₂ := by cases x₂ <;> rfl
      rw [← h1, ← h2, htot],
     fun ⟨s, e', he'⟩ ↦ ⟨e'.hom.1, Subtype.ext <|
      (congrArg (fun t ↦ (fiberLabelling fiveStateToTwoState t).1)
        (edgeOfSixAlph_hom_eq e')).trans he'⟩⟩

theorem sixAlphEquivFiberAlph_apply (x : SixAlph) :
    sixAlphEquivFiberAlph x = fiberLabelling fiveStateToTwoState (edgeOfSixAlph x) := by
  rfl

private theorem geometricMinimizationDFA_fiveState_step (q : Bool) (x : SixAlph) :
    (geometricMinimizationDFA fiveStateDFA fiveStateToTwoState).step q (sixAlphEquivFiberAlph x) =
      twoStateMinDFA.step q x := by
  cases h : twoStateMinDFA.step q x with
  | some q' =>
    have he : edgeOfSixAlph x = ⟨q, q', ⟨x, h⟩⟩ :=
      edgeOfSixAlph_hom_eq ⟨q, q', ⟨x, h⟩⟩
    rw [sixAlphEquivFiberAlph_apply, he]
    exact geometricMinimizationDFA_step_fiberLabelling fiveStateDFA
      isCovering_fiveStateToTwoState
      (⟨x, h⟩ : Quiver.Hom (V := twoStateMinDFA.toRootedGraph) q q')
  | none =>
    cases h' : (geometricMinimizationDFA fiveStateDFA fiveStateToTwoState).step q
        (sixAlphEquivFiberAlph x) with
    | none => rfl
    | some q' =>
      obtain ⟨s, hs⟩ := PartialDFA.exists_star_of_ofAdmissibleLabelling_step h'
      have htot := fiberLabelling_injective fiveStateToTwoState isCovering_fiveStateToTwoState hs
      have hx : s.2.1 = x := by
        have h1 := congrArg (fun t : Quiver.Total twoStateMinDFA.toRootedGraph ↦ t.hom.1) htot
        dsimp only at h1
        exact h1.trans (by cases x <;> rfl)
      have hstep : twoStateMinDFA.step q x = some s.1 := hx ▸ s.2.2
      rw [h] at hstep
      cases hstep

private theorem geometricMinimizationDFA_fiveState_eval?_map (q : Bool) (w : List SixAlph) :
    (geometricMinimizationDFA fiveStateDFA fiveStateToTwoState).eval? q
        (w.map sixAlphEquivFiberAlph) =
      twoStateMinDFA.eval? q w := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih =>
    have h1 :
        (geometricMinimizationDFA fiveStateDFA fiveStateToTwoState).eval? q
          (sixAlphEquivFiberAlph x :: w.map sixAlphEquivFiberAlph) =
        ((geometricMinimizationDFA fiveStateDFA fiveStateToTwoState).step q
          (sixAlphEquivFiberAlph x)).bind
          (fun q' ↦ (geometricMinimizationDFA fiveStateDFA fiveStateToTwoState).eval? q'
            (w.map sixAlphEquivFiberAlph)) := rfl
    have h2 : twoStateMinDFA.eval? q (x :: w) =
        (twoStateMinDFA.step q x).bind (fun q' ↦ twoStateMinDFA.eval? q' w) := rfl
    refine h1.trans ?_
    rw [geometricMinimizationDFA_fiveState_step]
    refine (?_ : _ = _).trans h2.symm
    cases twoStateMinDFA.step q x with
    | none => rfl
    | some q' => exact ih q'

private theorem plt_homOfEq_val {Q : Type u} {Alph : Type v} {A : PartialDFA Q Alph}
    {u₁ u₂ v₁ v₂ : PathLanguageTree A} (e : u₁ ⟶ v₁) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    (Quiver.homOfEq e hu hv).1 = e.1 := by
  subst hu; subst hv; rfl

/-- Canonical rooted isomorphism between `PathLanguageTree twoStateMinDFA` and
`PathLanguageTree (geometricMinimizationDFA fiveStateDFA fiveStateToTwoState)` given by
relabelling letters along `sixAlphEquivFiberAlph`. -/
noncomputable def pathLanguageTreeTwoStateIsoGeomMin :
    PathLanguageTree twoStateMinDFA ≃rq
      PathLanguageTree (geometricMinimizationDFA fiveStateDFA fiveStateToTwoState) where
  toRootedHom :=
    { toPrefunctor :=
        { obj := fun v ↦
            ⟨v.1.map sixAlphEquivFiberAlph, by
              have h := geometricMinimizationDFA_fiveState_eval?_map false v.1
              change ((geometricMinimizationDFA fiveStateDFA fiveStateToTwoState).eval? false
                (v.1.map sixAlphEquivFiberAlph)).isSome = true
              rw [h]
              exact v.2⟩
          map := fun {u v} e ↦
            ⟨sixAlphEquivFiberAlph e.1, by simp [e.2]⟩ }
      map_root := rfl }
  invRootedHom :=
    { toPrefunctor :=
        { obj := fun v ↦
            ⟨v.1.map sixAlphEquivFiberAlph.symm, by
              have hinv :
                  (v.1.map sixAlphEquivFiberAlph.symm).map sixAlphEquivFiberAlph = v.1 := by
                simp
              have h := geometricMinimizationDFA_fiveState_eval?_map false
                (v.1.map sixAlphEquivFiberAlph.symm)
              rw [hinv] at h
              change (twoStateMinDFA.eval? false (v.1.map sixAlphEquivFiberAlph.symm)).isSome = true
              rw [← h]
              exact v.2⟩
          map := fun {u v} e ↦
            ⟨sixAlphEquivFiberAlph.symm e.1, by simp [e.2]⟩ }
      map_root := rfl }
  left_inv := RootedHom.ext'
    (fun v ↦ Subtype.ext (by
      change (v.1.map sixAlphEquivFiberAlph).map sixAlphEquivFiberAlph.symm = v.1
      simp))
    (fun _ _ e ↦ Subtype.ext (by
      rw [plt_homOfEq_val]
      exact sixAlphEquivFiberAlph.symm_apply_apply e.1))
  right_inv := RootedHom.ext'
    (fun v ↦ Subtype.ext (by
      change (v.1.map sixAlphEquivFiberAlph.symm).map sixAlphEquivFiberAlph = v.1
      simp))
    (fun _ _ e ↦ Subtype.ext (by
      rw [plt_homOfEq_val]
      exact sixAlphEquivFiberAlph.apply_symm_apply e.1))

/-- Word-pushing isomorphism `PathLanguageTree fiveStateDFA ≃rq PathLanguageTree twoStateMinDFA`
obtained by composing `pathLanguageTreePushIso` with `pathLanguageTreeTwoStateIsoGeomMin.symm`. -/
noncomputable def fiveStatePushIso :
    PathLanguageTree fiveStateDFA ≃rq PathLanguageTree twoStateMinDFA :=
  (pathLanguageTreePushIso fiveStateDFA fiveStateToTwoState isCovering_fiveStateToTwoState).trans
    pathLanguageTreeTwoStateIsoGeomMin.symm

private def swapBeta12 : SixAlph ≃ SixAlph where
  toFun
    | .β1 => .β2
    | .β2 => .β1
    | x => x
  invFun
    | .β1 => .β2
    | .β2 => .β1
    | x => x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def exampleLocalPerm : List SixAlph → SixAlph ≃ SixAlph
  | [] => swapAlpha12
  | [.α2] => swapBeta12
  | [.α2, .β2, .β1, .β2] => swapBeta12
  | _ => Equiv.refl SixAlph

private theorem twoStateMinDFA_step_exampleLocalPerm (q : Bool) (pfx : List SixAlph) (x : SixAlph) :
    twoStateMinDFA.step q (exampleLocalPerm pfx x) = twoStateMinDFA.step q x := by
  dsimp only [exampleLocalPerm]
  split
  · exact twoStateMinDFA_step_swapAlpha12 q x
  · cases q <;> cases x <;> rfl
  · cases q <;> cases x <;> rfl
  · rfl

/-- The explicit admissible portrait `σ'` for `twoStateMinDFA` from Example
`\label{exam:how.to.switch.labelings}` (line 1362): swapping `α₁ ↔ α₂` at `[]`, `β₁ ↔ β₂` at
`[α₂]` and `[α₂, β₂, β₁, β₂]`, and acting as the identity elsewhere. -/
def examplePortrait : Portrait twoStateMinDFA where
  atVertex v :=
    { toFun := fun x ↦ exampleLocalPerm v.1 x.1
      inj' := fun _ _ h ↦ Subtype.ext ((exampleLocalPerm v.1).injective h) }

private theorem twoStateMinDFA_eval?_evalWord_examplePortrait (w : List SixAlph)
    (hw : w ∈ twoStateMinDFA.language) :
    twoStateMinDFA.eval? false (examplePortrait.evalWord w) = twoStateMinDFA.eval? false w := by
  induction w using List.reverseRecOn with
  | nil => rw [examplePortrait.evalWord_nil]
  | append_singleton u x ih =>
    have hu : u ∈ twoStateMinDFA.language := twoStateMinDFA.prefix_mem_language hw
    have hev := examplePortrait.evalWord_append_singleton ⟨u, hu⟩ ⟨x, hw⟩
    rw [hev, PartialDFA.eval?_append_singleton, PartialDFA.eval?_append_singleton, ih hu]
    cases h : twoStateMinDFA.eval? false u with
    | none => rfl
    | some q => exact twoStateMinDFA_step_exampleLocalPerm q u x

/-- `examplePortrait` defines a rooted automorphism of `PathLanguageTree twoStateMinDFA`. -/
theorem definesAut_examplePortrait : DefinesAut twoStateMinDFA examplePortrait := by
  have hiff := (definesAut_tfae twoStateMinDFA examplePortrait).out 1 3 (h₁ := rfl) (h₂ := rfl)
  rw [hiff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    change (twoStateMinDFA.eval? false (examplePortrait.evalWord w)).isSome = true
    rw [twoStateMinDFA_eval?_evalWord_examplePortrait w hw]
    exact hw
  · rintro v _ ⟨x, -, rfl⟩
    rw [mem_outgoingLabelSet_iff, ← examplePortrait.evalWord_append_singleton v x]
    change (twoStateMinDFA.eval? false (examplePortrait.evalWord (v.1 ++ [x.1]))).isSome = true
    rw [twoStateMinDFA_eval?_evalWord_examplePortrait (v.1 ++ [x.1]) x.2]
    exact x.2

/-- The unique rooted automorphism of `PathLanguageTree twoStateMinDFA` whose portrait is
`examplePortrait`. -/
noncomputable def exampleAut : RootedAut (PathLanguageTree twoStateMinDFA) :=
  definesAut_examplePortrait.choose

theorem portraitOfAut_exampleAut :
    portraitOfAut twoStateMinDFA exampleAut = examplePortrait :=
  definesAut_examplePortrait.choose_spec

theorem mem_language_fiveState_baacdc :
    [.b, .a, .a, .c, .d, .c] ∈ fiveStateDFA.language := by
  rfl

theorem mem_language_twoState_step2 :
    [.α2, .β2, .β1, .β2, .β2, .β2] ∈ twoStateMinDFA.language := by
  rfl

theorem mem_language_twoState_step3 :
    [.α1, .β1, .β1, .β2, .β1, .β2] ∈ twoStateMinDFA.language := by
  rfl

theorem mem_language_fiveState_aaaccd :
    [.a, .a, .a, .c, .c, .d] ∈ fiveStateDFA.language := by
  rfl

private theorem fiveStatePushIso_obj_val (v : PathLanguageTree fiveStateDFA) :
    (fiveStatePushIso.obj v).1 =
      ((wordPushEquiv fiveStateDFA fiveStateToTwoState isCovering_fiveStateToTwoState v).1).map
        sixAlphEquivFiberAlph.symm :=
  rfl

/-- Example `\label{exam:how.to.switch.labelings}`, Step 1 (path pushing): `pathPush` sends
`baacdc` to `α₂β₂β₁β₂β₂β₂` (in `FiberAlph fiveStateToTwoState`). -/
theorem pathPush_fiveState_baacdc :
    pathPush fiveStateDFA fiveStateToTwoState fiveStateDFA.start [.b, .a, .a, .c, .d, .c]
        mem_language_fiveState_baacdc =
      [.α2, .β2, .β1, .β2, .β2, .β2].map sixAlphEquivFiberAlph := by
  simp only [List.map_cons, List.map_nil, sixAlphEquivFiberAlph_apply]
  rfl

/-- Example `\label{exam:how.to.switch.labelings}`, Step 1 (word pushing in `SixAlph`):
`P(baacdc) = α₂β₂β₁β₂β₂β₂`. -/
theorem fiveState_wordPush_baacdc :
    (fiveStatePushIso.obj ⟨[.b, .a, .a, .c, .d, .c], mem_language_fiveState_baacdc⟩).1 =
      [.α2, .β2, .β1, .β2, .β2, .β2] := by
  refine (fiveStatePushIso_obj_val _).trans ?_
  rw [← pathPush_eq_wordPushEquiv, pathPush_fiveState_baacdc]
  simp

/-- Example `\label{exam:how.to.switch.labelings}`, Step 2 (portrait evaluation):
`σ'(α₂β₂β₁β₂β₂β₂) = α₁β₁β₁β₂β₁β₂`. -/
theorem examplePortrait_evalWord_step2 :
    examplePortrait.evalWord [.α2, .β2, .β1, .β2, .β2, .β2] =
      [.α1, .β1, .β1, .β2, .β1, .β2] := by
  have h1 := examplePortrait.evalWord_append_singleton
    ⟨[], rfl⟩ ⟨.α2, rfl⟩
  have h2 := examplePortrait.evalWord_append_singleton
    ⟨[.α2], rfl⟩ ⟨.β2, rfl⟩
  have h3 := examplePortrait.evalWord_append_singleton
    ⟨[.α2, .β2], rfl⟩ ⟨.β1, rfl⟩
  have h4 := examplePortrait.evalWord_append_singleton
    ⟨[.α2, .β2, .β1], rfl⟩ ⟨.β2, rfl⟩
  have h5 := examplePortrait.evalWord_append_singleton
    ⟨[.α2, .β2, .β1, .β2], rfl⟩ ⟨.β2, rfl⟩
  have h6 := examplePortrait.evalWord_append_singleton
    ⟨[.α2, .β2, .β1, .β2, .β2], rfl⟩ ⟨.β2, rfl⟩
  change examplePortrait.evalWord ([.α2, .β2, .β1, .β2, .β2] ++ [.β2]) = _
  rw [h6]
  change examplePortrait.evalWord ([.α2, .β2, .β1, .β2] ++ [.β2]) ++ _ = _
  rw [h5]
  change (examplePortrait.evalWord ([.α2, .β2, .β1] ++ [.β2]) ++ _) ++ _ = _
  rw [h4]
  change ((examplePortrait.evalWord ([.α2, .β2] ++ [.β1]) ++ _) ++ _) ++ _ = _
  rw [h3]
  change (((examplePortrait.evalWord ([.α2] ++ [.β2]) ++ _) ++ _) ++ _) ++ _ = _
  rw [h2]
  change ((((examplePortrait.evalWord ([] ++ [.α2]) ++ _) ++ _) ++ _) ++ _) ++ _ = _
  rw [h1]
  rfl

private theorem pathPush_fiveState_aaaccd :
    pathPush fiveStateDFA fiveStateToTwoState fiveStateDFA.start [.a, .a, .a, .c, .c, .d]
        mem_language_fiveState_aaaccd =
      [.α1, .β1, .β1, .β2, .β1, .β2].map sixAlphEquivFiberAlph := by
  simp only [List.map_cons, List.map_nil, sixAlphEquivFiberAlph_apply]
  rfl

/-- Example `\label{exam:how.to.switch.labelings}`, Step 3 (word lifting in `SixAlph`):
`P⁻¹(α₁β₁β₁β₂β₁β₂) = aaaccd`. -/
theorem fiveState_wordLift_step3 :
    (fiveStatePushIso.symm.obj ⟨[.α1, .β1, .β1, .β2, .β1, .β2], mem_language_twoState_step3⟩).1 =
      [.a, .a, .a, .c, .c, .d] := by
  let v : PathLanguageTree fiveStateDFA :=
    ⟨[.a, .a, .a, .c, .c, .d], mem_language_fiveState_aaaccd⟩
  let u : PathLanguageTree twoStateMinDFA :=
    ⟨[.α1, .β1, .β1, .β2, .β1, .β2], mem_language_twoState_step3⟩
  have hpush_val : (fiveStatePushIso.obj v).1 = u.1 := by
    rw [fiveStatePushIso_obj_val, ← pathPush_eq_wordPushEquiv, pathPush_fiveState_aaaccd]
    simp [u]
  have hpush : fiveStatePushIso.obj v = u := Subtype.ext hpush_val
  have hsymm : fiveStatePushIso.symm.obj u = v := by
    rw [← hpush, fiveStatePushIso.symm_apply_apply]
  exact congrArg Subtype.val hsymm

/-- Membership of the lifted fiber word `α₁β₁β₁β₂β₁β₂` in `geometricMinimizationDFA`. -/
theorem eval?_geometricMinimizationDFA_fiveState_step3 :
    ((geometricMinimizationDFA fiveStateDFA fiveStateToTwoState).eval?
      (fiveStateToTwoState.obj fiveStateDFA.start)
      ([.α1, .β1, .β1, .β2, .β1, .β2].map sixAlphEquivFiberAlph)).isSome := by
  change ((geometricMinimizationDFA fiveStateDFA fiveStateToTwoState).eval? false
    ([.α1, .β1, .β1, .β2, .β1, .β2].map sixAlphEquivFiberAlph)).isSome = true
  rw [geometricMinimizationDFA_fiveState_eval?_map]
  exact mem_language_twoState_step3

/-- Example `\label{exam:how.to.switch.labelings}`, Step 3 (inductive `pathLiftFrom`):
lifting `α₁β₁β₁β₂β₁β₂` (mapped into `FiberAlph fiveStateToTwoState`) produces `aaaccd`. -/
theorem pathLiftFrom_fiveState_step3 :
    pathLiftFrom fiveStateDFA fiveStateToTwoState isCovering_fiveStateToTwoState
      fiveStateDFA.start
      ([.α1, .β1, .β1, .β2, .β1, .β2].map sixAlphEquivFiberAlph)
      eval?_geometricMinimizationDFA_fiveState_step3 =
      [.a, .a, .a, .c, .c, .d] := by
  let w' : { w' // w' ∈ (geometricMinimizationDFA fiveStateDFA fiveStateToTwoState).language } :=
    pathLanguageTreeTwoStateIsoGeomMin.obj
      ⟨[.α1, .β1, .β1, .β2, .β1, .β2], mem_language_twoState_step3⟩
  have h1 := pathLiftFrom_eq_wordPushEquiv_symm fiveStateDFA fiveStateToTwoState
    isCovering_fiveStateToTwoState w'
  exact h1.trans fiveState_wordLift_step3

/-- Example `\label{exam:how.to.switch.labelings}` (combined conjugated action): the automorphism
associated to `examplePortrait` acts on `fiveStateDFA.language` via `conjAutAction` by sending
`baacdc` to `aaaccd`. -/
theorem exampleConjAut_apply_baacdc :
    ((conjAutAction fiveStateDFA fiveStateToTwoState isCovering_fiveStateToTwoState
      ((pathLanguageTreeTwoStateIsoGeomMin.comp exampleAut).comp
        pathLanguageTreeTwoStateIsoGeomMin.symm)).obj
      ⟨[.b, .a, .a, .c, .d, .c], mem_language_fiveState_baacdc⟩).1 =
      [.a, .a, .a, .c, .c, .d] := by
  let v : PathLanguageTree fiveStateDFA :=
    ⟨[.b, .a, .a, .c, .d, .c], mem_language_fiveState_baacdc⟩
  let u₂ : PathLanguageTree twoStateMinDFA :=
    ⟨[.α2, .β2, .β1, .β2, .β2, .β2], mem_language_twoState_step2⟩
  let u₃ : PathLanguageTree twoStateMinDFA :=
    ⟨[.α1, .β1, .β1, .β2, .β1, .β2], mem_language_twoState_step3⟩
  have hpush : fiveStatePushIso.obj v = u₂ := Subtype.ext fiveState_wordPush_baacdc
  have haut : exampleAut.obj u₂ = u₃ := Subtype.ext <| by
    rw [← portraitOfAut_apply_word twoStateMinDFA exampleAut u₂, portraitOfAut_exampleAut]
    exact examplePortrait_evalWord_step2
  change (fiveStatePushIso.symm.obj (exampleAut.obj (fiveStatePushIso.obj v))).1 = _
  rw [hpush, haut]
  exact fiveState_wordLift_step3

end Papers.arxiv_2312_03334
