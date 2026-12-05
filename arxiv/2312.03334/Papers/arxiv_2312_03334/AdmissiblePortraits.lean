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
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Papers.arxiv_2312_03334.Automata
public import Papers.arxiv_2312_03334.Covering
public import Papers.arxiv_2312_03334.MyhillNerode
public import Papers.arxiv_2312_03334.Portraits
public import Papers.arxiv_2312_03334.TreeAutTopology

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Infix
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Neighborhoods

/-!
# Admissible Portraits, Retractions onto Rigid Stabilizers, and Basic Generators

Formalization under standard Lean axioms of Sections 5.1–5.3 (together with Theorem
`\label{IntroMain1}` and the Section 1.5 Corollary) of Tobias Hartnick and Merlin Incerti-Medici,
*Automorphisms of self-similar trees* (`arXiv:2312.03334`).

## Main declarations & source correspondence

* Sec. 1.3 & 5.1 (`\label{prop:Isomorphisms.of.subtrees.are.automorphisms.of.sublanguage}`,
  `\eqref{gvw}`, `\eqref{PreSigmas}`):
  `IsAdmissiblePortrait`, `AdmissiblePortrait`, `AdmissiblePortrait.toPortrait`,
  `isAdmissiblePortrait_iff_exists_admissiblePortrait`, `AdmissiblePortrait.toPortrait_injective`,
  `canonicalShiftIso`, `canonicalShiftIso_obj_append`, `canonicalShiftIso_eq_minimalCanonicalIso`,
  `localAdEquiv`, `localAdEquiv_canonicalShiftIso`, `subtreeIso_obj_append_eq_localAd`,
  `eq_localAdEquiv_of_append`, `localAction`, `aut_obj_append_eq_localAction`,
  `localAction_unique`, `step_portraitOfAut_eq`, `admissiblePermOfAut`, `admissiblePortraitOfAut`,
  `admissiblePortraitOfAut_toPortrait`, `isAdmissiblePortrait_of_definesAut`.
* Sec. 5.2 (`\label{PortraitInfProd}`, `\eqref{retpre}`, `\eqref{PortraitLocal}`,
  `\eqref{PortraitRistn}`): `LevelSym`, `levelPortrait`, `levelPortrait_mul_of_mem_ristLevel`,
  `levelPortraitRistHom`, `mem_ker_levelPortraitRistHom_iff`, `ker_levelPortraitRistHom`,
  `map_ker_levelPortraitRistHom`, `levelPortrait_infProdRist`, `levelPortrait_infProdRist_eq_comp`,
  `ristVertexMulEquivAutSubtree`, `retVertex`, `retVertex_of_mem_ristVertex`, `retLevel`,
  `retLevel_of_mem_ristLevel`, `retVertex_obj_append`, `portraitOfAut_retVertex`,
  `portraitOfAut_retLevel`, `admissiblePermOfAut_retLevel`.
* Sec. 1.3, 1.5, & 5.3: `edgeAutOfAdmissiblePerm`, `edgeAutOfAdmissiblePerm_injective`,
  `basicAut`, `pathLanguageTreeProj_comp_basicAut`, `basicAut_unique_lift`,
  `portraitOfAut_basicAut`, `basicAutAt`, `portraitOfAut_basicAutAt`, `basicAutAt_ne_one_iff`,
  `basicGenerators`, `basicClosure`, `levelPortrait_ristLevel_inter_basicClosure_surjective`,
  `levelPortraitRistHom_surjective`, `admissiblePortraitOfAut_surjective_on_basicClosure`,
  `definesAut_iff_isAdmissiblePortrait`, `portraitEquivAdmissible`, `basicClosure_eq_top`.
* Non-vacuity witness: `isGeometricallyMinimal_twoStateDFA`, `twoStateSwapPerm`,
  `twoStateSwapPerm_ne_one`, `twoStateBasicAutAt_ne_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03334

universe u v

section

variable {Q : Type u} {Alph : Type v}

/-! ### Private auxiliary helpers -/

private theorem ristVertex_fix_outside {A : PartialDFA Q Alph} {v : PathLanguageTree A}
    {g : RootedAut (PathLanguageTree A)} (hg : g ∈ ristVertex A v)
    {w : PathLanguageTree A} (hw : ¬ v.1 <+: w.1) : g.obj w = w :=
  (mem_ristVertex_iff A v g).mp hg w hw

private theorem ristVertex_fix_self {A : PartialDFA Q Alph} {v : PathLanguageTree A}
    {g : RootedAut (PathLanguageTree A)} (hg : g ∈ ristVertex A v) : g.obj v = v :=
  (mem_vertexStab_iff A v g).mp (ristVertex_le_vertexStab A v hg)

private theorem plt_prefix_append_drop {u w : List Alph} (h : u <+: w) :
    u ++ w.drop u.length = w := by obtain ⟨t, rfl⟩ := h; simp

private theorem plt_inducedSubgraph_aut_ext {A : PartialDFA Q Alph} {v w : PathLanguageTree A}
    {φ₁ φ₂ : (PathLanguageTree A).inducedSubgraph v ≃rq (PathLanguageTree A).inducedSubgraph w}
    (h : ∀ x : (PathLanguageTree A).inducedSubgraph v, (φ₁.obj x).1 = (φ₂.obj x).1) :
    φ₁ = φ₂ :=
  RootedIso.toRootedHom_injective <| RootedHom.ext' (fun x ↦ Subtype.ext (h x)) fun _ _ _ ↦
    (((isTree_pathLanguageTree A).inducedSubgraph w).hom_subsingleton _ _).elim _ _

private theorem eq_of_not_prefix_of_prefix_append_singleton {v w : List Alph} {a : Alph}
    (hnot : ¬ v <+: w) (hpre : v <+: w ++ [a]) : w ++ [a] = v := by
  obtain ⟨t, ht⟩ := hpre
  cases t using List.reverseRecOn with
  | nil => simpa using ht.symm
  | append_singleton t b =>
    have hcat : (v ++ t) ++ [b] = w ++ [a] := (List.append_assoc v t [b]).trans ht
    have hlen : (v ++ t).length = w.length := by
      have h1 := congrArg List.length hcat
      simp only [List.length_append, List.length_singleton] at h1 ⊢; omega
    exact False.elim (hnot ⟨t, List.append_inj_left hcat hlen⟩)

private def mkTakeLevelVertex (A : PartialDFA Q Alph) (n : ℕ) (w : PathLanguageTree A)
    (hn : n ≤ w.1.length) : LevelVertex A n :=
  ⟨⟨w.1.take n, A.prefix_mem_language (u := w.1.take n) (w := w.1.drop n)
      (by rw [List.take_append_drop]; exact w.2)⟩, List.length_take_of_le hn⟩

private theorem portraitOfAut_eq_of_obj_eq {A : PartialDFA Q Alph}
    {g₁ g₂ : RootedAut (PathLanguageTree A)} {v : PathLanguageTree A} (x : OutgoingLabels A v)
    (hv : g₁.obj v = g₂.obj v)
    (hw : g₁.obj ⟨v.1 ++ [x.1], x.2⟩ = g₂.obj ⟨v.1 ++ [x.1], x.2⟩) :
    (portraitOfAut A g₁).atVertex v x = (portraitOfAut A g₂).atVertex v x := by
  have h1 := obj_append_singleton_eq A g₁ v x; have h2 := obj_append_singleton_eq A g₂ v x
  rw [hv, hw] at h1; exact List.singleton_inj.mp (List.append_inj_right (h1.symm.trans h2) rfl)

private theorem dfa_homOfEq_val' {A : PartialDFA Q Alph} {q₁ q₂ q₁' q₂' : A.toRootedGraph}
    (h1 : q₁ = q₂) (h2 : q₁' = q₂') (e : q₁ ⟶ q₁') : (Quiver.homOfEq e h1 h2).1 = e.1 := by
  subst h1 h2; rfl

private theorem rootedIso_conj_left_inv {X Y Z : RootedGraph.{v, v}}
    (e₁ : X ≃rq Y) (e₂ : X ≃rq Z) (φ : Y ≃rq Z) :
    e₁.symm.trans ((e₁.trans (φ.trans e₂.symm)).trans e₂) = φ := by
  apply RootedIso.ext'
  simp only [RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom, RootedHom.comp_assoc,
    e₁.right_inv, RootedHom.comp_id]
  rw [← RootedHom.comp_assoc, e₂.right_inv, RootedHom.id_comp]

private theorem rootedIso_conj_right_inv {X Y Z : RootedGraph.{v, v}}
    (e₁ : X ≃rq Y) (e₂ : X ≃rq Z) (ψ : RootedAut X) :
    e₁.trans ((e₁.symm.trans (ψ.trans e₂)).trans e₂.symm) = ψ := by
  apply RootedIso.ext'
  simp only [RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom, RootedHom.comp_assoc,
    e₁.left_inv, RootedHom.comp_id]
  rw [← RootedHom.comp_assoc, e₂.left_inv, RootedHom.id_comp]

private theorem admissiblePerm_ext {A : PartialDFA Q Alph} {q : Q}
    {π₁ π₂ : AdmissiblePerm A q} (h : ∀ a : StateLabels A q, (π₁.1 a).1 = (π₂.1 a).1) :
    π₁ = π₂ :=
  Subtype.ext (Equiv.ext fun a ↦ Subtype.ext (h a))

/-! ### 1. Admissible portraits & local isomorphisms (Section 5.1) -/

/-- A portrait `σ` over `A` is admissible if at every vertex `v`, `σ.atVertex v` is induced by an
admissible permutation in `Sym(q(v))` (Section 5.1). -/
def IsAdmissiblePortrait (A : PartialDFA Q Alph) (σ : Portrait A) : Prop :=
  ∀ v : PathLanguageTree A, ∃ π : AdmissiblePerm A (A.stateReached v.1 v.2),
    ∀ x : OutgoingLabels A v, σ.atVertex v x = (π.1 (outgoingLabelsEquivStateLabels A v x)).1

theorem isAdmissiblePortrait_def (A : PartialDFA Q Alph) (σ : Portrait A) :
    IsAdmissiblePortrait A σ ↔
      ∀ v : PathLanguageTree A, ∃ π : AdmissiblePerm A (A.stateReached v.1 v.2),
        ∀ x : OutgoingLabels A v,
          σ.atVertex v x = (π.1 (outgoingLabelsEquivStateLabels A v x)).1 := by rfl

/-- The type `∏_{v ∈ V(T_A)} Sym(q(v))` of admissible portraits over `A`. -/
abbrev AdmissiblePortrait (A : PartialDFA Q Alph) : Type v :=
  ∀ v : PathLanguageTree A, AdmissiblePerm A (A.stateReached v.1 v.2)

/-- Coerce an admissible portrait `σ : AdmissiblePortrait A` to an abstract `Portrait A`. -/
def AdmissiblePortrait.toPortrait {A : PartialDFA Q Alph} (σ : AdmissiblePortrait A) :
    Portrait A where
  atVertex v :=
    { toFun := fun x ↦ ((σ v).1 (outgoingLabelsEquivStateLabels A v x)).1
      inj' := fun _ _ h ↦
        (outgoingLabelsEquivStateLabels A v).injective ((σ v).1.injective (Subtype.ext h)) }

@[simp] theorem AdmissiblePortrait.toPortrait_atVertex {A : PartialDFA Q Alph}
    (σ : AdmissiblePortrait A) (v : PathLanguageTree A) (x : OutgoingLabels A v) :
    σ.toPortrait.atVertex v x = ((σ v).1 (outgoingLabelsEquivStateLabels A v x)).1 := by rfl

/-- A portrait `σ` is admissible if and only if it arises from an `AdmissiblePortrait A`. -/
theorem isAdmissiblePortrait_iff_exists_admissiblePortrait {A : PartialDFA Q Alph}
    (σ : Portrait A) :
    IsAdmissiblePortrait A σ ↔ ∃ τ : AdmissiblePortrait A, τ.toPortrait = σ := by
  refine ⟨fun h ↦ ⟨fun v ↦ (h v).choose, ?_⟩, ?_⟩
  · ext v x; exact ((h v).choose_spec x).symm
  · rintro ⟨τ, rfl⟩ v; exact ⟨τ v, fun _ ↦ rfl⟩

/-- The canonical coercion `AdmissiblePortrait.toPortrait` is injective. -/
theorem AdmissiblePortrait.toPortrait_injective (A : PartialDFA Q Alph) :
    Function.Injective (AdmissiblePortrait.toPortrait (A := A)) := by
  intro σ₁ σ₂ h; funext v; refine admissiblePerm_ext fun a ↦ ?_
  let x : OutgoingLabels A v := (outgoingLabelsEquivStateLabels A v).symm a
  have hx := congrArg (fun p : Portrait A ↦ p.atVertex v x) h
  simpa only [AdmissiblePortrait.toPortrait_atVertex, Equiv.apply_symm_apply, x] using hx

/-- Canonical rooted tree isomorphism between `PathLanguageTree (A.reachableClosure q₁)` and
`PathLanguageTree (A.reachableClosure q₂)` when `q₁ = q₂`. -/
def reachableClosureTreeOfEq (A : PartialDFA Q Alph) {q₁ q₂ : Q} (h : q₁ = q₂) :
    PathLanguageTree (A.reachableClosure q₁) ≃rq PathLanguageTree (A.reachableClosure q₂) := by
  subst h; exact RootedIso.id _

@[simp] theorem reachableClosureTreeOfEq_obj_val (A : PartialDFA Q Alph) {q₁ q₂ : Q} (h : q₁ = q₂)
    (u : PathLanguageTree (A.reachableClosure q₁)) :
    ((reachableClosureTreeOfEq A h).obj u).1 = u.1 := by subst h; rfl

@[simp] theorem reachableClosureTreeOfEq_symm (A : PartialDFA Q Alph) {q₁ q₂ : Q} (h : q₁ = q₂) :
    (reachableClosureTreeOfEq A h).symm = reachableClosureTreeOfEq A h.symm := by subst h; rfl

/-- Canonical shift isomorphism `φ_{v,w} : T_v ≃rq T_w` between induced subtrees of
`PathLanguageTree A` at vertices reaching the same state `q(v) = q(w)`, mapping `v ++ u ↦ w ++ u`.
-/
def canonicalShiftIso (A : PartialDFA Q Alph) {v w : PathLanguageTree A}
    (hq : A.stateReached v.1 v.2 = A.stateReached w.1 w.2) :
    (PathLanguageTree A).inducedSubgraph v ≃rq (PathLanguageTree A).inducedSubgraph w :=
  (subtreeEquivReachableClosure A v).symm.trans
    ((reachableClosureTreeOfEq A hq).trans (subtreeEquivReachableClosure A w))

@[simp]
theorem canonicalShiftIso_obj_append (A : PartialDFA Q Alph) {v w : PathLanguageTree A}
    (hq : A.stateReached v.1 v.2 = A.stateReached w.1 w.2) (u : List Alph)
    (hu : v.1 ++ u ∈ A.language) (hp : Nonempty (Quiver.Path v ⟨v.1 ++ u, hu⟩)) :
    ((canonicalShiftIso A hq).obj ⟨⟨v.1 ++ u, hu⟩, hp⟩).1.1 = w.1 ++ u := by
  unfold canonicalShiftIso
  change ((subtreeEquivReachableClosure A w).obj ((reachableClosureTreeOfEq A hq).obj
    ((subtreeEquivReachableClosure A v).symm.obj ⟨⟨v.1 ++ u, hu⟩, hp⟩))).1.1 = w.1 ++ u
  rw [subtreeEquivReachableClosure_obj_val, reachableClosureTreeOfEq_obj_val,
    subtreeEquivReachableClosure_symm_obj_append]

theorem canonicalShiftIso_obj_val (A : PartialDFA Q Alph) {v w : PathLanguageTree A}
    (hq : A.stateReached v.1 v.2 = A.stateReached w.1 w.2)
    (x : (PathLanguageTree A).inducedSubgraph v) :
    ((canonicalShiftIso A hq).obj x).1.1 = w.1 ++ x.1.1.drop v.1.length := by
  have hpre : v.1 <+: x.1.1 := (mem_inducedSubgraph_pathLanguageTree_iff A v x.1).mp x.2
  have hx1 : (⟨v.1 ++ x.1.1.drop v.1.length, (plt_prefix_append_drop hpre).symm ▸ x.1.2⟩ :
      PathLanguageTree A) = x.1 := Subtype.ext (plt_prefix_append_drop hpre)
  have hx : x = ⟨⟨v.1 ++ x.1.1.drop v.1.length, (plt_prefix_append_drop hpre).symm ▸ x.1.2⟩,
      hx1.symm ▸ x.2⟩ := Subtype.ext hx1.symm
  conv_lhs => rw [hx]
  exact canonicalShiftIso_obj_append A hq _ _ _

theorem canonicalShiftIso_symm (A : PartialDFA Q Alph) {v w : PathLanguageTree A}
    (hq : A.stateReached v.1 v.2 = A.stateReached w.1 w.2) :
    (canonicalShiftIso A hq).symm = canonicalShiftIso A hq.symm := by
  refine plt_inducedSubgraph_aut_ext fun x ↦ Subtype.ext ?_
  let y := (canonicalShiftIso A hq).symm.obj x
  have hy : ((canonicalShiftIso A hq).obj y).1.1 = x.1.1 :=
    congrArg (fun z : (PathLanguageTree A).inducedSubgraph w ↦ z.1.1)
      ((canonicalShiftIso A hq).apply_symm_apply x)
  rw [canonicalShiftIso_obj_val A hq y] at hy
  have hdrop : y.1.1.drop v.1.length = x.1.1.drop w.1.length := by
    simpa [List.drop_left] using congrArg (List.drop w.1.length) hy
  have hypre : v.1 <+: y.1.1 := (mem_inducedSubgraph_pathLanguageTree_iff A v y.1).mp y.2
  rw [canonicalShiftIso_obj_val A hq.symm x, ← hdrop, plt_prefix_append_drop hypre]

/-- For a reduced DFA `A`, `canonicalShiftIso A hq` coincides with `minimalCanonicalIso` (the
unique lift of the identity on `A_q` along `pathLanguageTreeProj A`). -/
theorem canonicalShiftIso_eq_minimalCanonicalIso {A : PartialDFA Q Alph} (hA : A.IsReduced)
    {v w : PathLanguageTree A} (hq : A.stateReached v.1 v.2 = A.stateReached w.1 w.2) :
    canonicalShiftIso A hq =
      minimalCanonicalIso (isTree_pathLanguageTree A) (isCovering_pathLanguageTreeProj hA) hq := by
  refine Papers.arxiv_2312_03334.liftEdgeAutOfCovering_unique
    (isTree_pathLanguageTree A) (isCovering_pathLanguageTreeProj hA) hq 1 ?_
  have hobj : ∀ x : (PathLanguageTree A).inducedSubgraph v,
      ((pathLanguageTreeProj A).restrictInduced w).obj ((canonicalShiftIso A hq).obj x) =
        ((RootedIso.inducedSubgraphOfEq A.toRootedGraph hq).comp
          (1 : edgeAut (A.toRootedGraph.inducedSubgraph ((pathLanguageTreeProj A).obj v))).1).obj
            (((pathLanguageTreeProj A).restrictInduced v).obj x) := by
    intro x
    apply Subtype.ext
    have hpre : v.1 <+: x.1.1 := (mem_inducedSubgraph_pathLanguageTree_iff A v x.1).mp x.2
    have hrhs : (((RootedIso.inducedSubgraphOfEq A.toRootedGraph hq).comp
        (1 : edgeAut (A.toRootedGraph.inducedSubgraph ((pathLanguageTreeProj A).obj v))).1).obj
          (((pathLanguageTreeProj A).restrictInduced v).obj x)).1 = A.stateReached x.1.1 x.1.2 :=
      inducedSubgraphOfEq_obj_coe hq (((pathLanguageTreeProj A).restrictInduced v).obj x)
    rw [hrhs]
    apply A.stateReached_eq_of_eval?
    rw [canonicalShiftIso_obj_val A hq x, PartialDFA.eval?_append,
      PartialDFA.eval?_eq_some_stateReached A w.1 w.2, ← hq]
    have hev : A.eval? A.start (v.1 ++ x.1.1.drop v.1.length) = some (A.stateReached x.1.1 x.1.2) :=
      by rw [plt_prefix_append_drop hpre]; exact A.eval?_eq_some_stateReached x.1.1 x.1.2
    rwa [PartialDFA.eval?_append, PartialDFA.eval?_eq_some_stateReached A v.1 v.2] at hev
  refine RootedHom.ext' hobj fun x y e ↦ Subtype.ext ?_
  have hprex : v.1 <+: x.1.1 := (mem_inducedSubgraph_pathLanguageTree_iff A v x.1).mp x.2
  have hfx := canonicalShiftIso_obj_val A hq x; have hfy := canonicalShiftIso_obj_val A hq y
  have hy_drop : y.1.1.drop v.1.length = x.1.1.drop v.1.length ++ [e.1] := by
    have h1 : y.1.1 = v.1 ++ (x.1.1.drop v.1.length ++ [e.1]) := by
      rw [← List.append_assoc, plt_prefix_append_drop hprex]; exact e.2
    exact (congrArg (List.drop v.1.length) h1).trans List.drop_left
  have hmap_val : ((canonicalShiftIso A hq).map e).1 = e.1 := by
    have h2 : ((canonicalShiftIso A hq).obj x).1.1 ++ [((canonicalShiftIso A hq).map e).1] =
        ((canonicalShiftIso A hq).obj x).1.1 ++ [e.1] := by
      rw [← ((canonicalShiftIso A hq).map e).2, hfy, hy_drop, ← List.append_assoc, ← hfx]
    exact List.singleton_inj.mp (List.append_inj_right h2 rfl)
  have hhom : ∀ {z₁ z₂ w₁ w₂ : A.toRootedGraph.inducedSubgraph (A.stateReached w.1 w.2)}
      (h₁ : z₁ = w₁) (h₂ : z₂ = w₂) (f : z₁ ⟶ z₂), (Quiver.homOfEq f h₁ h₂).1 = f.1 := by
    rintro _ _ _ _ rfl rfl _; rfl
  have hsubst : ∀ {q₁ q₂ : A.toRootedGraph} (hh : q₁ = q₂)
      {a b : A.toRootedGraph.inducedSubgraph q₁} (f : a ⟶ b),
      ((RootedIso.inducedSubgraphOfEq A.toRootedGraph hh).map f).1 = f.1 := by
    rintro _ _ rfl _ _ _; rfl
  have h1 : ((((RootedIso.inducedSubgraphOfEq A.toRootedGraph hq).comp
      (1 : edgeAut (A.toRootedGraph.inducedSubgraph
        ((pathLanguageTreeProj A).obj v))).1).toRootedHom.comp
      ((pathLanguageTreeProj A).restrictInduced v)).map e).1 = e.1 :=
    hsubst hq (((pathLanguageTreeProj A).restrictInduced v).map e)
  exact hmap_val.trans ((hhom _ _ _).trans h1).symm

/-- Proposition `\label{prop:Isomorphisms.of.subtrees.are.automorphisms.of.sublanguage}` (ii):
the bijection `Ad_{v,w} : Iso(T_v, T_w) ≃ Aut(T_{A[q(v)]})`, sending `φ ↦ ι_w⁻¹ ∘ φ ∘ ι_v`. -/
def localAdEquiv (A : PartialDFA Q Alph) {v w : PathLanguageTree A}
    (hq : A.stateReached v.1 v.2 = A.stateReached w.1 w.2) :
    ((PathLanguageTree A).inducedSubgraph v ≃rq (PathLanguageTree A).inducedSubgraph w) ≃
      RootedAut (PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2))) where
  toFun φ :=
    (subtreeEquivReachableClosure A v).trans
      (φ.trans ((reachableClosureTreeOfEq A hq).trans (subtreeEquivReachableClosure A w)).symm)
  invFun ψ :=
    (subtreeEquivReachableClosure A v).symm.trans
      (ψ.trans ((reachableClosureTreeOfEq A hq).trans (subtreeEquivReachableClosure A w)))
  left_inv φ := rootedIso_conj_left_inv (subtreeEquivReachableClosure A v)
    ((reachableClosureTreeOfEq A hq).trans (subtreeEquivReachableClosure A w)) φ
  right_inv ψ := rootedIso_conj_right_inv (subtreeEquivReachableClosure A v)
    ((reachableClosureTreeOfEq A hq).trans (subtreeEquivReachableClosure A w)) ψ

/-- `localAdEquiv` sends the canonical shift isomorphism `φ_{v,w}` to `1`. -/
theorem localAdEquiv_canonicalShiftIso (A : PartialDFA Q Alph) {v w : PathLanguageTree A}
    (hq : A.stateReached v.1 v.2 = A.stateReached w.1 w.2) :
    localAdEquiv A hq (canonicalShiftIso A hq) = 1 := by
  let ιv := subtreeEquivReachableClosure A v
  let ιw := (reachableClosureTreeOfEq A hq).trans (subtreeEquivReachableClosure A w)
  apply RootedIso.ext'
  change (ιw.invRootedHom.comp ((ιw.toRootedHom.comp ιv.invRootedHom).comp ιv.toRootedHom)) =
    RootedHom.id _
  rw [RootedHom.comp_assoc, ιv.left_inv, RootedHom.comp_id, ιw.left_inv]

/-- Proposition `\label{prop:Isomorphisms.of.subtrees.are.automorphisms.of.sublanguage}` (iii):
`φ(v ++ u) = w ++ Ad_{v,w}(φ)(u)`. -/
theorem subtreeIso_obj_append_eq_localAd (A : PartialDFA Q Alph) {v w : PathLanguageTree A}
    (hq : A.stateReached v.1 v.2 = A.stateReached w.1 w.2)
    (φ : (PathLanguageTree A).inducedSubgraph v ≃rq (PathLanguageTree A).inducedSubgraph w)
    (u : PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2))) :
    (φ.obj ⟨⟨v.1 ++ u.1, (append_mem_language_iff_mem_reachableClosure A v u.1).mpr u.2⟩,
      (mem_inducedSubgraph_pathLanguageTree_iff A v _).mpr ⟨u.1, rfl⟩⟩).1.1 =
      w.1 ++ ((localAdEquiv A hq φ).obj u).1 := by
  let ιw := (reachableClosureTreeOfEq A hq).trans (subtreeEquivReachableClosure A w)
  have hu : (⟨⟨v.1 ++ u.1, (append_mem_language_iff_mem_reachableClosure A v u.1).mpr u.2⟩,
      (mem_inducedSubgraph_pathLanguageTree_iff A v _).mpr ⟨u.1, rfl⟩⟩ :
        (PathLanguageTree A).inducedSubgraph v) = (subtreeEquivReachableClosure A v).obj u :=
    Subtype.ext (Subtype.ext (subtreeEquivReachableClosure_obj_val A v u).symm)
  rw [hu, (ιw.apply_symm_apply (φ.obj ((subtreeEquivReachableClosure A v).obj u))).symm]
  change ((subtreeEquivReachableClosure A w).obj
    ((reachableClosureTreeOfEq A hq).obj ((localAdEquiv A hq φ).obj u))).1.1 = _
  rw [subtreeEquivReachableClosure_obj_val, reachableClosureTreeOfEq_obj_val]

/-- Uniqueness in Proposition
`\label{prop:Isomorphisms.of.subtrees.are.automorphisms.of.sublanguage}` (iii). -/
theorem eq_localAdEquiv_of_append (A : PartialDFA Q Alph) {v w : PathLanguageTree A}
    (hq : A.stateReached v.1 v.2 = A.stateReached w.1 w.2)
    (φ : (PathLanguageTree A).inducedSubgraph v ≃rq (PathLanguageTree A).inducedSubgraph w)
    (ψ : RootedAut (PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2))))
    (hψ : ∀ u : PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2)),
      (φ.obj ⟨⟨v.1 ++ u.1, (append_mem_language_iff_mem_reachableClosure A v u.1).mpr u.2⟩,
        (mem_inducedSubgraph_pathLanguageTree_iff A v _).mpr ⟨u.1, rfl⟩⟩).1.1 =
        w.1 ++ (ψ.obj u).1) :
    ψ = localAdEquiv A hq φ :=
  rootedAut_ext_obj fun u ↦ Subtype.ext <|
    List.append_inj_right ((hψ u).symm.trans (subtreeIso_obj_append_eq_localAd A hq φ u)) rfl

/-- The local action `ᵥg := Ad_{v, g(v)}(g|_{T_v}) ∈ Aut(T_{A[q(v)]})` of `g ∈ Aut(T_A)` at `v`
(Section 5.1, equation `\eqref{gvw}`). -/
def localAction {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A) :
    RootedAut (PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2))) :=
  localAdEquiv A (stateReached_aut_eq_of_isGeometricallyMinimal hA g v).symm (g.restrictInduced v)

/-- Equation `\eqref{gvw}`: `g(v ++ u) = g(v) ++ (ᵥg)(u)`. -/
theorem aut_obj_append_eq_localAction {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A)
    (u : PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2))) :
    (g.obj ⟨v.1 ++ u.1, (append_mem_language_iff_mem_reachableClosure A v u.1).mpr u.2⟩).1 =
      (g.obj v).1 ++ ((localAction hA g v).obj u).1 :=
  subtreeIso_obj_append_eq_localAd A
    (stateReached_aut_eq_of_isGeometricallyMinimal hA g v).symm (g.restrictInduced v) u

/-- The local action `localAction hA g v` is the unique automorphism satisfying `\eqref{gvw}`. -/
theorem localAction_unique {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A)
    (ψ : RootedAut (PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2))))
    (hψ : ∀ u : PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2)),
      (g.obj ⟨v.1 ++ u.1, (append_mem_language_iff_mem_reachableClosure A v u.1).mpr u.2⟩).1 =
        (g.obj v).1 ++ (ψ.obj u).1) :
    ψ = localAction hA g v :=
  eq_localAdEquiv_of_append A
    (stateReached_aut_eq_of_isGeometricallyMinimal hA g v).symm (g.restrictInduced v) ψ hψ

/-- Lemma (Admissibility, equation `\eqref{PreSigmas}`): for a geometrically minimal DFA `A`,
every local portrait map `ᵥσ(g)` preserves the transition target `A.step q(v)`. -/
theorem step_portraitOfAut_eq {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A) (x : OutgoingLabels A v) :
    A.step (A.stateReached v.1 v.2) ((portraitOfAut A g).atVertex v x) =
      A.step (A.stateReached v.1 v.2) x.1 := by
  let w : PathLanguageTree A := ⟨v.1 ++ [x.1], x.2⟩
  have hgw_word := obj_append_singleton_eq A g v x
  have hgw_lang : (g.obj v).1 ++ [(portraitOfAut A g).atVertex v x] ∈ A.language :=
    hgw_word ▸ (g.obj w).2
  have hstep_gw : A.step (A.stateReached (g.obj v).1 (g.obj v).2)
      ((portraitOfAut A g).atVertex v x) = some (A.stateReached (g.obj w).1 (g.obj w).2) :=
    (A.step_stateReached_of_append_singleton hgw_lang (g.obj v).2).trans
      (congrArg some (by congr 1; exact hgw_word.symm))
  rw [stateReached_aut_eq_of_isGeometricallyMinimal hA g v,
    stateReached_aut_eq_of_isGeometricallyMinimal hA g w] at hstep_gw
  exact hstep_gw.trans (A.step_stateReached_of_append_singleton x.2 v.2).symm

/-- The admissible local permutation `ᵥσ(g) ∈ Sym(q(v))` extracted from `g ∈ Aut(T_A)` at `v`. -/
def admissiblePermOfAut {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A) :
    AdmissiblePerm A (A.stateReached v.1 v.2) := by
  let q := A.stateReached v.1 v.2
  have hqv : A.stateReached (g.obj v).1 (g.obj v).2 = q :=
    stateReached_aut_eq_of_isGeometricallyMinimal hA g v
  let toFun : StateLabels A q → StateLabels A q := fun a ↦
    let x := (outgoingLabelsEquivStateLabels A v).symm a
    ⟨(portraitOfAut A g).atVertex v x, (step_portraitOfAut_eq hA g v x).symm ▸ a.2⟩
  let invFun : StateLabels A q → StateLabels A q := fun b ↦
    let y : OutgoingLabels A (g.obj v) :=
      ⟨b.1, (A.mem_language_append_singleton_iff (g.obj v).1 (g.obj v).2 b.1).mpr (hqv.symm ▸ b.2)⟩
    ⟨(portraitOfAut A g⁻¹).atVertex (g.obj v) y,
      (hqv ▸ step_portraitOfAut_eq hA g⁻¹ (g.obj v) y).symm ▸ b.2⟩
  refine ⟨⟨toFun, invFun, fun a ↦ Subtype.ext ?_, fun b ↦ Subtype.ext ?_⟩,
    fun a ↦ step_portraitOfAut_eq hA g v ((outgoingLabelsEquivStateLabels A v).symm a)⟩
  · let x : OutgoingLabels A v := (outgoingLabelsEquivStateLabels A v).symm a
    have hgw := obj_append_singleton_eq A g v x
    let y : OutgoingLabels A (g.obj v) :=
      ⟨(portraitOfAut A g).atVertex v x,
        (A.mem_language_append_singleton_iff (g.obj v).1 (g.obj v).2 _).mpr
          (hqv.symm ▸ (step_portraitOfAut_eq hA g v x).symm ▸ a.2)⟩
    have h1 := obj_append_singleton_eq A g⁻¹ (g.obj v) y
    have hwy : (⟨(g.obj v).1 ++ [y.1], y.2⟩ : PathLanguageTree A) = g.obj ⟨v.1 ++ [x.1], x.2⟩ :=
      Subtype.ext hgw.symm
    have hlhs : (g⁻¹.obj ⟨(g.obj v).1 ++ [y.1], y.2⟩).1 = v.1 ++ [x.1] :=
      (congrArg (fun z : PathLanguageTree A ↦ (g⁻¹.obj z).1) hwy).trans
        (congrArg Subtype.val (g.symm_apply_apply ⟨v.1 ++ [x.1], x.2⟩))
    have hrhs : (g⁻¹.obj (g.obj v)).1 = v.1 := congrArg Subtype.val (g.symm_apply_apply v)
    exact (List.singleton_inj.mp (List.append_inj_right
      (hlhs.symm.trans (h1.trans (congrArg (· ++ _) hrhs))) rfl)).symm
  · let y : OutgoingLabels A (g.obj v) :=
      ⟨b.1, (A.mem_language_append_singleton_iff (g.obj v).1 (g.obj v).2 b.1).mpr (hqv.symm ▸ b.2)⟩
    let x : OutgoingLabels A v :=
      ⟨(portraitOfAut A g⁻¹).atVertex (g.obj v) y,
        (A.mem_language_append_singleton_iff v.1 v.2 _).mpr
          ((hqv ▸ step_portraitOfAut_eq hA g⁻¹ (g.obj v) y).symm ▸ b.2)⟩
    have h1 := obj_append_singleton_eq A g⁻¹ (g.obj v) y
    have h1v : (g⁻¹.obj (g.obj v)).1 = v.1 := congrArg Subtype.val (g.symm_apply_apply v)
    have hwx : (⟨v.1 ++ [x.1], x.2⟩ : PathLanguageTree A) =
        g⁻¹.obj ⟨(g.obj v).1 ++ [y.1], y.2⟩ :=
      Subtype.ext ((congrArg (· ++ _) h1v.symm).trans h1.symm)
    have h2 := obj_append_singleton_eq A g v x
    have hlhs : (g.obj ⟨v.1 ++ [x.1], x.2⟩).1 = (g.obj v).1 ++ [y.1] :=
      (congrArg (fun z : PathLanguageTree A ↦ (g.obj z).1) hwx).trans
        (congrArg Subtype.val (g.apply_symm_apply ⟨(g.obj v).1 ++ [y.1], y.2⟩))
    exact (List.singleton_inj.mp (List.append_inj_right (hlhs.symm.trans h2) rfl)).symm

@[simp] theorem admissiblePermOfAut_apply_coe {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A)
    (x : OutgoingLabels A v) :
    ((admissiblePermOfAut hA g v).1 (outgoingLabelsEquivStateLabels A v x)).1 =
      (portraitOfAut A g).atVertex v x := by rfl

theorem admissiblePermOfAut_apply_val {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A)
    (a : StateLabels A (A.stateReached v.1 v.2)) :
    ((admissiblePermOfAut hA g v).1 a).1 =
      (portraitOfAut A g).atVertex v ((outgoingLabelsEquivStateLabels A v).symm a) := by rfl

@[simp] theorem admissiblePermOfAut_one {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (v : PathLanguageTree A) : admissiblePermOfAut hA 1 v = 1 := admissiblePerm_ext fun _ ↦ rfl

/-- Cocycle identity for `admissiblePermOfAut` under composition `g₁ * g₂`:
`ᵥσ(g₁ g₂) = _{g₂(v)}σ(g₁) ∘ ᵥσ(g₂)`. -/
theorem admissiblePermOfAut_mul_apply_val {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g₁ g₂ : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A)
    (a : StateLabels A (A.stateReached v.1 v.2)) :
    ((admissiblePermOfAut hA (g₁ * g₂) v).1 a).1 =
      ((admissiblePermOfAut hA g₁ (g₂.obj v)).1
        ⟨((admissiblePermOfAut hA g₂ v).1 a).1,
          (stateReached_aut_eq_of_isGeometricallyMinimal hA g₂ v).symm ▸
            ((admissiblePermOfAut hA g₂ v).1 a).2⟩).1 := by
  let x : OutgoingLabels A v := (outgoingLabelsEquivStateLabels A v).symm a
  have h2 := obj_append_singleton_eq A g₂ v x
  let y : OutgoingLabels A (g₂.obj v) :=
    ⟨(portraitOfAut A g₂).atVertex v x, h2 ▸ (g₂.obj ⟨v.1 ++ [x.1], x.2⟩).2⟩
  have h12 := obj_append_singleton_eq A (g₁ * g₂) v x
  have h1 := obj_append_singleton_eq A g₁ (g₂.obj v) y
  change (g₁.obj (g₂.obj ⟨v.1 ++ [x.1], x.2⟩)).1 =
    (g₁.obj (g₂.obj v)).1 ++ [(portraitOfAut A (g₁ * g₂)).atVertex v x] at h12
  rw [show g₂.obj ⟨v.1 ++ [x.1], x.2⟩ = ⟨(g₂.obj v).1 ++ [y.1], y.2⟩ from Subtype.ext h2] at h12
  exact List.singleton_inj.mp (List.append_inj_right (h12.symm.trans h1) rfl)

/-- The admissible portrait `σ(g) ∈ ∏_{v} Sym(q(v))` of an automorphism `g ∈ Aut(T_A)`. -/
def admissiblePortraitOfAut {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : RootedAut (PathLanguageTree A)) : AdmissiblePortrait A :=
  fun v ↦ admissiblePermOfAut hA g v

@[simp] theorem admissiblePortraitOfAut_apply {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) (g : RootedAut (PathLanguageTree A)) (v : PathLanguageTree A) :
    admissiblePortraitOfAut hA g v = admissiblePermOfAut hA g v := by rfl

/-- Coercing `admissiblePortraitOfAut hA g` back to `Portrait A` recovers `portraitOfAut A g`. -/
theorem admissiblePortraitOfAut_toPortrait {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) (g : RootedAut (PathLanguageTree A)) :
    (admissiblePortraitOfAut hA g).toPortrait = portraitOfAut A g := by ext v x; rfl

/-- The admissible portrait map `admissiblePortraitOfAut hA` is injective. -/
theorem admissiblePortraitOfAut_injective {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) : Function.Injective (admissiblePortraitOfAut hA) :=
  fun g₁ g₂ h ↦ portraitOfAut_injective A <| by
    rw [← admissiblePortraitOfAut_toPortrait hA g₁, ← admissiblePortraitOfAut_toPortrait hA g₂, h]

/-- Theorem `\label{thm:main.result.on.local.permutations}`: if a portrait `σ` defines an
automorphism of `PathLanguageTree A` for a geometrically minimal DFA `A`, then `σ` is admissible.
-/
theorem isAdmissiblePortrait_of_definesAut {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) {σ : Portrait A} (hσ : DefinesAut A σ) :
    IsAdmissiblePortrait A σ := by
  obtain ⟨g, rfl⟩ := hσ
  exact (isAdmissiblePortrait_iff_exists_admissiblePortrait _).mpr
    ⟨admissiblePortraitOfAut hA g, admissiblePortraitOfAut_toPortrait hA g⟩

/-! ### 2. Level admissible permutations & retractions onto rigid stabilizers (Section 5.2) -/

/-- The group `Sym(n) = ∏_{v ∈ V(T)_n} Sym(q(v))` of admissible permutations at level `n`. -/
abbrev LevelSym (A : PartialDFA Q Alph) (n : ℕ) : Type v :=
  ∀ v : LevelVertex A n, AdmissiblePerm A (A.stateReached v.1.1 v.1.2)

/-- The level-`n` portrait map `σ_n : Aut(T_A) → Sym(n)` (Section 5.2). -/
def levelPortrait {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) (n : ℕ)
    (g : RootedAut (PathLanguageTree A)) : LevelSym A n := fun v ↦ admissiblePermOfAut hA g v.1

@[simp] theorem levelPortrait_apply {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) (n : ℕ)
    (g : RootedAut (PathLanguageTree A)) (v : LevelVertex A n) :
    levelPortrait hA n g v = admissiblePermOfAut hA g v.1 := by rfl

/-- Lemma `\label{RistPortrait}` on `LevelSym`: for `g ∈ Aut(T_A)` and `h ∈ Rist(n)`,
`σ_n(g * h) = σ_n(g) * σ_n(h)`. -/
theorem levelPortrait_mul_of_mem_ristLevel {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) (n : ℕ) (g : RootedAut (PathLanguageTree A))
    {h : RootedAut (PathLanguageTree A)} (hh : h ∈ ristLevel A n) :
    levelPortrait hA n (g * h) = levelPortrait hA n g * levelPortrait hA n h :=
  funext fun v ↦ admissiblePerm_ext fun a ↦
    portraitOfAut_mul_of_mem_ristLevel_eq A g hh v.2 ((outgoingLabelsEquivStateLabels A v.1).symm a)

/-- The group homomorphism `σ_n|_{Rist(n)} : Rist(n) →* Sym(n)`. -/
def levelPortraitRistHom {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) (n : ℕ) :
    ristLevel A n →* LevelSym A n where
  toFun h := levelPortrait hA n h.1
  map_one' := funext fun v ↦ admissiblePermOfAut_one hA v.1
  map_mul' g h := levelPortrait_mul_of_mem_ristLevel hA n g.1 h.2

@[simp] theorem levelPortraitRistHom_apply {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (n : ℕ) (h : ristLevel A n) : levelPortraitRistHom hA n h = levelPortrait hA n h.1 := by rfl

/-- An element `h ∈ Rist(n)` lies in `ker (levelPortraitRistHom hA n)` if and only if
`h ∈ Rist(n + 1)`. -/
theorem mem_ker_levelPortraitRistHom_iff {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (h : ristLevel A n) :
    h ∈ (levelPortraitRistHom hA n).ker ↔ h.1 ∈ ristLevel A (n + 1) := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun hker ↦ (mem_ristLevel_iff A (n + 1) h.1).mpr fun w hw ↦ ?_,
    fun h1 ↦ funext fun v ↦ admissiblePerm_ext fun a ↦
      portraitOfAut_of_mem_ristLevel_lt A h1 (by rw [v.2]; exact Nat.lt_succ_self n)
        ((outgoingLabelsEquivStateLabels A v.1).symm a)⟩
  rcases Nat.lt_or_eq_of_le hw with hlt | heq
  · exact eq_of_mem_ristLevel h.2 (Nat.lt_succ_iff.mp hlt)
  · have hne : w.1 ≠ [] := fun hnil ↦ by simp [hnil] at heq
    let u := w.1.dropLast; let a := w.1.getLast hne
    have hw_eq : w.1 = u ++ [a] := (List.dropLast_append_getLast hne).symm
    let v : LevelVertex A n := ⟨⟨u, A.prefix_mem_language (hw_eq ▸ w.2)⟩, by simp [u, heq]⟩
    let x : OutgoingLabels A v.1 := ⟨a, hw_eq ▸ w.2⟩
    have hport : (portraitOfAut A h.1).atVertex v.1 x = a :=
      congrArg (fun π : AdmissiblePerm A (A.stateReached v.1.1 v.1.2) ↦
        (π.1 (outgoingLabelsEquivStateLabels A v.1 x)).1) (congrFun hker v)
    have hobj := obj_append_singleton_eq A h.1 v.1 x
    rw [eq_of_mem_ristLevel h.2 (le_of_eq v.2), hport] at hobj
    rw [show w = ⟨v.1.1 ++ [x.1], x.2⟩ from Subtype.ext hw_eq]
    exact Subtype.ext hobj

/-- The kernel of `levelPortraitRistHom hA n` is `Rist(n + 1)` as a subgroup of `Rist(n)`. -/
theorem ker_levelPortraitRistHom {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) :
    (levelPortraitRistHom hA n).ker = (ristLevel A (n + 1)).subgroupOf (ristLevel A n) :=
  Subgroup.ext fun h ↦ mem_ker_levelPortraitRistHom_iff hA n h

/-- Pushing `ker (levelPortraitRistHom hA n)` into `Aut(T_A)` recovers `Rist(n + 1)`. -/
theorem map_ker_levelPortraitRistHom {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) :
    (levelPortraitRistHom hA n).ker.map (ristLevel A n).subtype = ristLevel A (n + 1) := by
  rw [ker_levelPortraitRistHom, Subgroup.subgroupOf_map_subtype,
    inf_eq_left.mpr (ristLevel_antitone A (Nat.le_succ n))]

/-- Corollary `\label{PortraitInfProd}` (first equality) in terms of `levelPortrait`. -/
theorem levelPortrait_infProdRist {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : ∀ n : ℕ, ristLevel A n) (N : ℕ) :
    levelPortrait hA N (infProdRist A g) = levelPortrait hA N (partialProdRist A g (N + 1)) :=
  funext fun v ↦ admissiblePerm_ext fun a ↦
    portraitOfAut_infProdRist A g N v ((outgoingLabelsEquivStateLabels A v.1).symm a)

/-- Corollary `\label{PortraitInfProd}` (second equality) in terms of `levelPortrait`. -/
theorem levelPortrait_infProdRist_eq_comp {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : ∀ n : ℕ, ristLevel A n) (N : ℕ) :
    levelPortrait hA N (infProdRist A g) =
      levelPortrait hA N (partialProdRist A g N) * levelPortrait hA N (g N).1 := by
  rw [levelPortrait_infProdRist, partialProdRist_succ,
    levelPortrait_mul_of_mem_ristLevel hA N _ (g N).2]

/-! #### Retractions onto rigid stabilizers (Construction `\label{Defret}`) -/

private noncomputable def extendSubtreeAutHom (A : PartialDFA Q Alph) (v : PathLanguageTree A)
    (ψ : RootedAut ((PathLanguageTree A).inducedSubgraph v)) :
    PathLanguageTree A →rq PathLanguageTree A := by
  classical
  refine ⟨⟨fun w ↦ if h : v.1 <+: w.1 then
      (ψ.obj ⟨w, (mem_inducedSubgraph_pathLanguageTree_iff A v w).mpr h⟩).1 else w,
    fun {x y} e ↦ ?_⟩, ?_⟩
  · split_ifs with hx hy hy
    · let x' : (PathLanguageTree A).inducedSubgraph v :=
        ⟨x, (mem_inducedSubgraph_pathLanguageTree_iff A v x).mpr hx⟩
      let y' : (PathLanguageTree A).inducedSubgraph v :=
        ⟨y, (mem_inducedSubgraph_pathLanguageTree_iff A v y).mpr hy⟩
      exact ψ.map (e : x' ⟶ y')
    · exact False.elim (hy (hx.trans ⟨[e.1], e.2.symm⟩))
    · have hy_eq : y = v := Subtype.ext (e.2.trans
        (eq_of_not_prefix_of_prefix_append_singleton hx (e.2 ▸ hy)))
      have hψy : (ψ.obj ⟨y, (mem_inducedSubgraph_pathLanguageTree_iff A v y).mpr hy⟩).1 = y := by
        have hroot : (⟨y, (mem_inducedSubgraph_pathLanguageTree_iff A v y).mpr hy⟩ :
            (PathLanguageTree A).inducedSubgraph v) =
            ((PathLanguageTree A).inducedSubgraph v).root := Subtype.ext hy_eq
        rw [hroot, ψ.obj_root, hy_eq]; rfl
      exact Quiver.homOfEq e rfl hψy.symm
    · exact e
  · dsimp only; split_ifs with hr
    · have hv : v = (PathLanguageTree A).root := Subtype.ext (List.prefix_nil.mp hr)
      have hroot : (⟨(PathLanguageTree A).root,
          (mem_inducedSubgraph_pathLanguageTree_iff A v _).mpr hr⟩ :
          (PathLanguageTree A).inducedSubgraph v) =
          ((PathLanguageTree A).inducedSubgraph v).root := Subtype.ext hv.symm
      rw [hroot, ψ.obj_root]; exact hv
    · rfl

private theorem extendSubtreeAutHom_obj_of_prefix (A : PartialDFA Q Alph) (v : PathLanguageTree A)
    (ψ : RootedAut ((PathLanguageTree A).inducedSubgraph v)) {w : PathLanguageTree A}
    (hw : v.1 <+: w.1) :
    (extendSubtreeAutHom A v ψ).obj w =
      (ψ.obj ⟨w, (mem_inducedSubgraph_pathLanguageTree_iff A v w).mpr hw⟩).1 := by
  classical
  change (if h : v.1 <+: w.1 then (ψ.obj ⟨w, _⟩).1 else w) = _
  rw [dite_eq_left hw]

private theorem extendSubtreeAutHom_obj_of_not_prefix (A : PartialDFA Q Alph)
    (v : PathLanguageTree A) (ψ : RootedAut ((PathLanguageTree A).inducedSubgraph v))
    {w : PathLanguageTree A} (hw : ¬ v.1 <+: w.1) :
    (extendSubtreeAutHom A v ψ).obj w = w := by
  classical
  change (if h : v.1 <+: w.1 then (ψ.obj ⟨w, _⟩).1 else w) = w
  rw [dite_eq_right hw]

private theorem extendSubtreeAutHom_comp_symm (A : PartialDFA Q Alph) (v : PathLanguageTree A)
    (ψ : RootedAut ((PathLanguageTree A).inducedSubgraph v)) :
    (extendSubtreeAutHom A v ψ.symm).comp (extendSubtreeAutHom A v ψ) = RootedHom.id _ :=
  RootedHom.ext' (fun w ↦ by
    change (extendSubtreeAutHom A v ψ.symm).obj ((extendSubtreeAutHom A v ψ).obj w) = w
    by_cases hw : v.1 <+: w.1
    · let x : (PathLanguageTree A).inducedSubgraph v :=
        ⟨w, (mem_inducedSubgraph_pathLanguageTree_iff A v w).mpr hw⟩
      have hψx : v.1 <+: (ψ.obj x).1.1 :=
        (mem_inducedSubgraph_pathLanguageTree_iff A v (ψ.obj x).1).mp (ψ.obj x).2
      rw [extendSubtreeAutHom_obj_of_prefix A v ψ hw,
        extendSubtreeAutHom_obj_of_prefix A v ψ.symm hψx]
      exact congrArg Subtype.val (ψ.symm_apply_apply x)
    · rw [extendSubtreeAutHom_obj_of_not_prefix A v ψ hw,
        extendSubtreeAutHom_obj_of_not_prefix A v ψ.symm hw])
    (fun _ _ _ ↦ ((isTree_pathLanguageTree A).hom_subsingleton _ _).elim _ _)

private noncomputable def extendSubtreeAut (A : PartialDFA Q Alph) (v : PathLanguageTree A)
    (ψ : RootedAut ((PathLanguageTree A).inducedSubgraph v)) : ristVertex A v :=
  let g : RootedAut (PathLanguageTree A) :=
    ⟨extendSubtreeAutHom A v ψ, extendSubtreeAutHom A v ψ.symm,
      extendSubtreeAutHom_comp_symm A v ψ, extendSubtreeAutHom_comp_symm A v ψ.symm⟩
  ⟨g, (mem_ristVertex_iff A v g).mpr fun _ hw ↦ extendSubtreeAutHom_obj_of_not_prefix A v ψ hw⟩

private def restrictRistVertexHom (A : PartialDFA Q Alph) (v : PathLanguageTree A)
    (h : ristVertex A v) :
    (PathLanguageTree A).inducedSubgraph v →rq (PathLanguageTree A).inducedSubgraph v :=
  ⟨⟨fun x ↦ ⟨h.1.obj x.1, (mem_inducedSubgraph_pathLanguageTree_iff A v _).mpr
      ((prefix_of_mem_ristVertex h.2 x.1).mpr
        ((mem_inducedSubgraph_pathLanguageTree_iff A v x.1).mp x.2))⟩,
    fun e ↦ h.1.map e⟩, Subtype.ext (ristVertex_fix_self h.2)⟩

private def restrictRistVertexToSubtree (A : PartialDFA Q Alph) (v : PathLanguageTree A)
    (h : ristVertex A v) : RootedAut ((PathLanguageTree A).inducedSubgraph v) :=
  ⟨restrictRistVertexHom A v h, restrictRistVertexHom A v h⁻¹,
    RootedHom.ext' (fun x ↦ Subtype.ext (h.1.symm_apply_apply x.1))
      (fun _ _ _ ↦ (((isTree_pathLanguageTree A).inducedSubgraph v).hom_subsingleton _ _).elim _ _),
    RootedHom.ext' (fun x ↦ Subtype.ext (h.1.apply_symm_apply x.1))
      (fun _ _ _ ↦ (((isTree_pathLanguageTree A).inducedSubgraph v).hom_subsingleton _ _).elim _ _)⟩

/-- Construction `\label{Defret}`: the canonical group isomorphism `p_v : Rist(v) ≃* Aut(T_v)`
whose inverse `s_v` extends subtree automorphisms by the identity outside `T_v`. -/
noncomputable def ristVertexMulEquivAutSubtree (A : PartialDFA Q Alph) (v : PathLanguageTree A) :
    ristVertex A v ≃* RootedAut ((PathLanguageTree A).inducedSubgraph v) where
  toFun := restrictRistVertexToSubtree A v
  invFun := extendSubtreeAut A v
  left_inv h := Subtype.ext <| rootedAut_ext_obj fun w ↦ by
    by_cases hw : v.1 <+: w.1
    · exact extendSubtreeAutHom_obj_of_prefix A v (restrictRistVertexToSubtree A v h) hw
    · exact (extendSubtreeAutHom_obj_of_not_prefix A v _ hw).trans
        (ristVertex_fix_outside h.2 hw).symm
  right_inv ψ := plt_inducedSubgraph_aut_ext fun x ↦
    extendSubtreeAutHom_obj_of_prefix A v ψ
      ((mem_inducedSubgraph_pathLanguageTree_iff A v x.1).mp x.2)
  map_mul' _ _ := plt_inducedSubgraph_aut_ext fun _ ↦ rfl

@[simp]
theorem ristVertexMulEquivAutSubtree_apply_obj_val (A : PartialDFA Q Alph)
    (v : PathLanguageTree A) (h : ristVertex A v) (x : (PathLanguageTree A).inducedSubgraph v) :
    ((ristVertexMulEquivAutSubtree A v h).obj x).1 = h.1.obj x.1 := by rfl

theorem ristVertexMulEquivAutSubtree_symm_obj_of_prefix (A : PartialDFA Q Alph)
    (v : PathLanguageTree A) (ψ : RootedAut ((PathLanguageTree A).inducedSubgraph v))
    {w : PathLanguageTree A} (hw : v.1 <+: w.1) :
    ((ristVertexMulEquivAutSubtree A v).symm ψ).1.obj w =
      (ψ.obj ⟨w, (mem_inducedSubgraph_pathLanguageTree_iff A v w).mpr hw⟩).1 :=
  extendSubtreeAutHom_obj_of_prefix A v ψ hw

theorem ristVertexMulEquivAutSubtree_symm_obj_of_not_prefix (A : PartialDFA Q Alph)
    (v : PathLanguageTree A) (ψ : RootedAut ((PathLanguageTree A).inducedSubgraph v))
    {w : PathLanguageTree A} (hw : ¬ v.1 <+: w.1) :
    ((ristVertexMulEquivAutSubtree A v).symm ψ).1.obj w = w :=
  ristVertex_fix_outside ((ristVertexMulEquivAutSubtree A v).symm ψ).2 hw

/-- Construction `\label{Defret}`: the canonical retraction `ret_v : Aut(T_A) → Rist(v)` sending
`g ↦ s_v(φ_{g(v), v} ∘ g|_{T_v})`. -/
noncomputable def retVertex {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (v : PathLanguageTree A) (g : RootedAut (PathLanguageTree A)) : ristVertex A v :=
  (ristVertexMulEquivAutSubtree A v).symm
    ((canonicalShiftIso A (stateReached_aut_eq_of_isGeometricallyMinimal hA g v)).comp
      (g.restrictInduced v))

/-- If `g` fixes `v`, then `retVertex hA v g` agrees with `g` on the entire subtree `T_v`. -/
theorem retVertex_obj_of_obj_eq {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    {v : PathLanguageTree A} {g : RootedAut (PathLanguageTree A)} (hgv : g.obj v = v)
    {w : PathLanguageTree A} (hw : v.1 <+: w.1) :
    (retVertex hA v g).1.obj w = g.obj w := by
  unfold retVertex
  rw [ristVertexMulEquivAutSubtree_symm_obj_of_prefix A v _ hw]
  apply Subtype.ext
  change ((canonicalShiftIso A (stateReached_aut_eq_of_isGeometricallyMinimal hA g v)).obj
    ((g.restrictInduced v).obj ⟨w, _⟩)).1.1 = (g.obj w).1
  rw [canonicalShiftIso_obj_val]
  have hpre : (g.obj v).1 <+: (g.obj w).1 := (prefix_aut_obj_iff g v w).mpr hw
  have h1 := plt_prefix_append_drop hpre
  change v.1 ++ (g.obj w).1.drop (g.obj v).1.length = (g.obj w).1
  rw [hgv] at h1 ⊢; exact h1

/-- Construction `\label{Defret}`: `retVertex hA v` is a retraction onto `Rist(v)`. -/
theorem retVertex_of_mem_ristVertex {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (v : PathLanguageTree A) (h : ristVertex A v) :
    retVertex hA v h.1 = h :=
  Subtype.ext <| rootedAut_ext_obj fun w ↦ by
    by_cases hw : v.1 <+: w.1
    · exact retVertex_obj_of_obj_eq hA (ristVertex_fix_self h.2) hw
    · rw [ristVertex_fix_outside (retVertex hA v h.1).2 hw, ristVertex_fix_outside h.2 hw]

/-- Construction `\label{Defret}`: the canonical retraction `ret_n : Aut(T_A) → Rist(n)`
defined by `g ↦ ∏_{v ∈ V(T)_n} ret_v(g)`. -/
noncomputable def retLevel {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) [Finite Alph]
    (n : ℕ) (g : RootedAut (PathLanguageTree A)) : ristLevel A n :=
  ristLevelMulEquivProd A n (fun v ↦ retVertex hA v.1 g)

/-- Construction `\label{Defret}`: `retLevel hA n` is a retraction onto `Rist(n)`. -/
theorem retLevel_of_mem_ristLevel {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (h : ristLevel A n) :
    retLevel hA n h.1 = h := by
  unfold retLevel
  apply (ristLevelMulEquivProd A n).symm.injective
  rw [MulEquiv.symm_apply_apply]; funext v
  refine Subtype.ext <| rootedAut_ext_obj fun w ↦ ?_
  by_cases hw : v.1.1 <+: w.1
  · rw [retVertex_obj_of_obj_eq hA (eq_of_mem_ristLevel h.2 (le_of_eq v.2)) hw,
      ristLevelMulEquivProd_symm_obj_of_prefix A n h v hw]
  · rw [ristVertex_fix_outside (retVertex hA v.1 h.1).2 hw,
      ristVertex_fix_outside ((ristLevelMulEquivProd A n).symm h v).2 hw]

/-- Lemma (`\eqref{retpre}`): on the subtree `T_v`, `retVertex hA v g` acts via the local action
`localAction hA g v`: `ret_v(g)(v ++ w) = v ++ (ᵥg)(w)`. -/
theorem retVertex_obj_append {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (v : PathLanguageTree A) (g : RootedAut (PathLanguageTree A))
    (w : PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2))) :
    ((retVertex hA v g).1.obj
      ⟨v.1 ++ w.1, (append_mem_language_iff_mem_reachableClosure A v w.1).mpr w.2⟩).1 =
      v.1 ++ ((localAction hA g v).obj w).1 := by
  let x : PathLanguageTree A :=
    ⟨v.1 ++ w.1, (append_mem_language_iff_mem_reachableClosure A v w.1).mpr w.2⟩
  have hx : v.1 <+: x.1 := ⟨w.1, rfl⟩
  unfold retVertex; rw [ristVertexMulEquivAutSubtree_symm_obj_of_prefix A v _ hx]
  have hgx : ((g.restrictInduced v).obj
      ⟨x, (mem_inducedSubgraph_pathLanguageTree_iff A v x).mpr hx⟩).1.1 =
      (g.obj v).1 ++ ((localAction hA g v).obj w).1 := aut_obj_append_eq_localAction hA g v w
  have hgx_eq : (g.restrictInduced v).obj
      ⟨x, (mem_inducedSubgraph_pathLanguageTree_iff A v x).mpr hx⟩ =
      ⟨⟨(g.obj v).1 ++ ((localAction hA g v).obj w).1, hgx ▸ (g.obj x).2⟩,
        (mem_inducedSubgraph_pathLanguageTree_iff A (g.obj v) _).mpr ⟨_, rfl⟩⟩ :=
    Subtype.ext (Subtype.ext hgx)
  change ((canonicalShiftIso A (stateReached_aut_eq_of_isGeometricallyMinimal hA g v)).obj
    ((g.restrictInduced v).obj _)).1.1 = _
  rw [hgx_eq, canonicalShiftIso_obj_append]

/-- Corollary (`\eqref{PortraitLocal}`): the portrait of `retVertex hA v g` agrees with the
portrait of `g` on `T_v` and is the identity outside `T_v`. -/
theorem portraitOfAut_retVertex {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (v : PathLanguageTree A) (g : RootedAut (PathLanguageTree A)) (w : PathLanguageTree A)
    (x : OutgoingLabels A w) [Decidable (v.1 <+: w.1)] :
    (portraitOfAut A (retVertex hA v g).1).atVertex w x =
      if v.1 <+: w.1 then (portraitOfAut A g).atVertex w x else x.1 := by
  split_ifs with hvw
  · let u := w.1.drop v.1.length
    have hvu : v.1 ++ u = w.1 := plt_prefix_append_drop hvw
    let u' : PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2)) :=
      ⟨u, (append_mem_language_iff_mem_reachableClosure A v u).mp (hvu ▸ w.2)⟩
    let ux' : OutgoingLabels (A.reachableClosure (A.stateReached v.1 v.2)) u' :=
      ⟨x.1, (append_mem_language_iff_mem_reachableClosure A v (u ++ [x.1])).mp
        (by rw [← List.append_assoc, hvu]; exact x.2)⟩
    have hw_eq : w = ⟨v.1 ++ u'.1, (append_mem_language_iff_mem_reachableClosure A v u'.1).mpr
        u'.2⟩ := Subtype.ext hvu.symm
    have hwx_eq : (⟨w.1 ++ [x.1], x.2⟩ : PathLanguageTree A) =
        ⟨v.1 ++ (u'.1 ++ [ux'.1]),
          (append_mem_language_iff_mem_reachableClosure A v (u'.1 ++ [ux'.1])).mpr ux'.2⟩ :=
      Subtype.ext (by change w.1 ++ [x.1] = v.1 ++ (u ++ [x.1]); rw [← List.append_assoc, hvu])
    have hloc := obj_append_singleton_eq _ (localAction hA g v) u' ux'
    have hret_step := obj_append_singleton_eq A (retVertex hA v g).1 w x
    have hret_w : ((retVertex hA v g).1.obj w).1 = v.1 ++ ((localAction hA g v).obj u').1 := by
      rw [hw_eq]; exact retVertex_obj_append hA v g u'
    have hret_wx : ((retVertex hA v g).1.obj ⟨w.1 ++ [x.1], x.2⟩).1 =
        v.1 ++ ((localAction hA g v).obj ⟨u'.1 ++ [ux'.1], ux'.2⟩).1 := by
      rw [hwx_eq]; exact retVertex_obj_append hA v g ⟨u'.1 ++ [ux'.1], ux'.2⟩
    rw [hret_wx, hret_w, hloc, ← List.append_assoc] at hret_step
    have hg_step := obj_append_singleton_eq A g w x
    have hg_w : (g.obj w).1 = (g.obj v).1 ++ ((localAction hA g v).obj u').1 := by
      rw [hw_eq]; exact aut_obj_append_eq_localAction hA g v u'
    have hg_wx : (g.obj ⟨w.1 ++ [x.1], x.2⟩).1 =
        (g.obj v).1 ++ ((localAction hA g v).obj ⟨u'.1 ++ [ux'.1], ux'.2⟩).1 := by
      rw [hwx_eq]; exact aut_obj_append_eq_localAction hA g v ⟨u'.1 ++ [ux'.1], ux'.2⟩
    rw [hg_wx, hg_w, hloc, ← List.append_assoc] at hg_step
    exact (List.singleton_inj.mp (List.append_inj_right hret_step rfl)).symm.trans
      (List.singleton_inj.mp (List.append_inj_right hg_step rfl))
  · have hhw : (retVertex hA v g).1.obj w = w := ristVertex_fix_outside (retVertex hA v g).2 hvw
    let wx : PathLanguageTree A := ⟨w.1 ++ [x.1], x.2⟩
    have hhwx : (retVertex hA v g).1.obj wx = wx := by
      by_cases hvwx : v.1 <+: wx.1
      · rw [show wx = v from Subtype.ext (eq_of_not_prefix_of_prefix_append_singleton hvw hvwx)]
        exact ristVertex_fix_self (retVertex hA v g).2
      · exact ristVertex_fix_outside (retVertex hA v g).2 hvwx
    have hstep := obj_append_singleton_eq A (retVertex hA v g).1 w x
    change ((retVertex hA v g).1.obj wx).1 =
      ((retVertex hA v g).1.obj w).1 ++ [(portraitOfAut A (retVertex hA v g).1).atVertex w x]
      at hstep
    rw [hhwx, hhw] at hstep
    exact (List.singleton_inj.mp (List.append_inj_right hstep rfl)).symm

/-- Equation `\eqref{PortraitRistn}`: the portrait of `retLevel hA n g` agrees with that of `g`
at vertices of depth `≥ n` and is the identity at vertices of depth `< n`. -/
theorem portraitOfAut_retLevel {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (g : RootedAut (PathLanguageTree A)) (w : PathLanguageTree A)
    (x : OutgoingLabels A w) :
    (portraitOfAut A (retLevel hA n g).1).atVertex w x =
      if n ≤ w.1.length then (portraitOfAut A g).atVertex w x else x.1 := by
  split_ifs with hn
  · let v₀ : LevelVertex A n := mkTakeLevelVertex A n w hn
    have hpre : v₀.1.1 <+: w.1 := List.take_prefix n w.1
    have hport := portraitOfAut_eq_of_obj_eq x
      (ristLevelMulEquivProd_obj_of_prefix A n (fun v ↦ retVertex hA v.1 g) v₀ hpre)
      (ristLevelMulEquivProd_obj_of_prefix A n (fun v ↦ retVertex hA v.1 g) v₀
        (hpre.trans (List.prefix_append w.1 [x.1])))
    classical
    unfold retLevel
    rw [hport, portraitOfAut_retVertex, ite_eq_left hpre]
  · exact portraitOfAut_of_mem_ristLevel_lt A (retLevel hA n g).2 (Nat.lt_of_not_le hn) x

/-- Local-permutation form of equation `\eqref{PortraitRistn}` for `retLevel hA n g`. -/
theorem admissiblePermOfAut_retLevel {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] (n : ℕ) (g : RootedAut (PathLanguageTree A)) (w : PathLanguageTree A) :
    admissiblePermOfAut hA (retLevel hA n g).1 w =
      if n ≤ w.1.length then admissiblePermOfAut hA g w else 1 := by
  split_ifs with hn
  · refine admissiblePerm_ext fun a ↦ ?_
    have h := portraitOfAut_retLevel hA n g w ((outgoingLabelsEquivStateLabels A w).symm a)
    rwa [ite_eq_left hn] at h
  · refine admissiblePerm_ext fun a ↦ ?_
    have h := portraitOfAut_retLevel hA n g w ((outgoingLabelsEquivStateLabels A w).symm a)
    rwa [ite_eq_right hn] at h

/-! ### 3. Basic automorphisms & portrait bijection (Section 5.3) -/

private noncomputable def edgeAutOfAdmissiblePermMap (A : PartialDFA Q Alph) (q : A.toRootedGraph.V)
    (σ : AdmissiblePerm A q) {q₁ q₂ : A.toRootedGraph.V} (e : q₁ ⟶ q₂) : q₁ ⟶ q₂ := by
  classical
  exact if h : q₁ = q then
    let s : StateLabels A q := ⟨e.1, Option.isSome_iff_exists.mpr ⟨q₂, h ▸ e.2⟩⟩
    ⟨(σ.1 s).1, by subst h; exact (σ.2 s).trans e.2⟩
  else e

private theorem edgeAutOfAdmissiblePermMap_eq (A : PartialDFA Q Alph) (q : A.toRootedGraph.V)
    (σ : AdmissiblePerm A q) {q₁ q₂ : A.toRootedGraph.V} (hq : q₁ = q) (e : q₁ ⟶ q₂) :
    (edgeAutOfAdmissiblePermMap A q σ e).1 =
      (σ.1 ⟨e.1, Option.isSome_iff_exists.mpr ⟨q₂, hq ▸ e.2⟩⟩).1 :=
  congrArg Subtype.val (dite_eq_left hq)

private theorem edgeAutOfAdmissiblePermMap_ne (A : PartialDFA Q Alph) (q : A.toRootedGraph.V)
    (σ : AdmissiblePerm A q) {q₁ q₂ : A.toRootedGraph.V} (hne : q₁ ≠ q) (e : q₁ ⟶ q₂) :
    edgeAutOfAdmissiblePermMap A q σ e = e :=
  dite_eq_right hne

private theorem edgeAutOfAdmissiblePermMap_inv (A : PartialDFA Q Alph) (q : A.toRootedGraph.V)
    (σ : AdmissiblePerm A q) {q₁ q₂ : A.toRootedGraph.V} (e : q₁ ⟶ q₂) :
    edgeAutOfAdmissiblePermMap A q σ⁻¹ (edgeAutOfAdmissiblePermMap A q σ e) = e := by
  by_cases h : q₁ = q
  · apply Subtype.ext
    rw [edgeAutOfAdmissiblePermMap_eq A q σ⁻¹ h]
    have h1 : (⟨(edgeAutOfAdmissiblePermMap A q σ e).1, Option.isSome_iff_exists.mpr
        ⟨q₂, h ▸ (edgeAutOfAdmissiblePermMap A q σ e).2⟩⟩ : StateLabels A q) =
        σ.1 ⟨e.1, Option.isSome_iff_exists.mpr ⟨q₂, h ▸ e.2⟩⟩ :=
      Subtype.ext (edgeAutOfAdmissiblePermMap_eq A q σ h e)
    rw [h1]
    exact congrArg Subtype.val
      (σ.1.symm_apply_apply ⟨e.1, Option.isSome_iff_exists.mpr ⟨q₂, h ▸ e.2⟩⟩)
  · rw [edgeAutOfAdmissiblePermMap_ne A q σ h, edgeAutOfAdmissiblePermMap_ne A q σ⁻¹ h]

private theorem edgeAutOfAdmissiblePermMap_mul (A : PartialDFA Q Alph) (q : A.toRootedGraph.V)
    (σ₁ σ₂ : AdmissiblePerm A q) {q₁ q₂ : A.toRootedGraph.V} (e : q₁ ⟶ q₂) :
    edgeAutOfAdmissiblePermMap A q (σ₁ * σ₂) e =
      edgeAutOfAdmissiblePermMap A q σ₁ (edgeAutOfAdmissiblePermMap A q σ₂ e) := by
  by_cases h : q₁ = q
  · apply Subtype.ext
    rw [edgeAutOfAdmissiblePermMap_eq A q (σ₁ * σ₂) h, edgeAutOfAdmissiblePermMap_eq A q σ₁ h]
    have h2 : (⟨(edgeAutOfAdmissiblePermMap A q σ₂ e).1, Option.isSome_iff_exists.mpr
        ⟨q₂, h ▸ (edgeAutOfAdmissiblePermMap A q σ₂ e).2⟩⟩ : StateLabels A q) =
        σ₂.1 ⟨e.1, Option.isSome_iff_exists.mpr ⟨q₂, h ▸ e.2⟩⟩ :=
      Subtype.ext (edgeAutOfAdmissiblePermMap_eq A q σ₂ h e)
    rw [h2]; rfl
  · rw [edgeAutOfAdmissiblePermMap_ne A q (σ₁ * σ₂) h,
      edgeAutOfAdmissiblePermMap_ne A q σ₂ h, edgeAutOfAdmissiblePermMap_ne A q σ₁ h]

/-- Construction `\label{con:basic.automorphisms}`: the canonical embedding
`Sym(q) →* Aut_0(A)` fixing all vertices and permuting edges emanating from `q` by `σ`. -/
noncomputable def edgeAutOfAdmissiblePerm (A : PartialDFA Q Alph) (q : Q) :
    AdmissiblePerm A q →* edgeAut A.toRootedGraph where
  toFun σ :=
    ⟨{ toRootedHom := ⟨⟨id, fun e ↦ edgeAutOfAdmissiblePermMap A q σ e⟩, rfl⟩
       invRootedHom := ⟨⟨id, fun e ↦ edgeAutOfAdmissiblePermMap A q σ⁻¹ e⟩, rfl⟩
       left_inv := RootedHom.ext' (fun _ ↦ rfl) fun _ _ e ↦
         edgeAutOfAdmissiblePermMap_inv A q σ e
       right_inv := RootedHom.ext' (fun _ ↦ rfl) fun _ _ e ↦ by
         have h := edgeAutOfAdmissiblePermMap_inv A q σ⁻¹ e; rwa [inv_inv] at h },
     mem_edgeAut_iff.mpr fun _ ↦ rfl⟩
  map_one' := Subtype.ext <| RootedIso.ext' <| RootedHom.ext' (fun _ ↦ rfl) fun q₁ _ e ↦ by
    let q' : A.toRootedGraph.V := q
    by_cases h : q₁ = q'
    · exact Subtype.ext (edgeAutOfAdmissiblePermMap_eq A q' 1 h e)
    · exact edgeAutOfAdmissiblePermMap_ne A q' 1 h e
  map_mul' σ₁ σ₂ := Subtype.ext <| RootedIso.ext' <|
    RootedHom.ext' (fun _ ↦ rfl) fun _ _ e ↦ Subtype.ext <| by
      rw [dfa_homOfEq_val']
      exact congrArg Subtype.val (edgeAutOfAdmissiblePermMap_mul A q σ₁ σ₂ e)

@[simp]
theorem edgeAutOfAdmissiblePerm_obj (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    (q₁ : A.toRootedGraph) : (edgeAutOfAdmissiblePerm A q σ).1.obj q₁ = q₁ := by rfl

theorem edgeAutOfAdmissiblePerm_map_eq (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    {q₁ q₂ : A.toRootedGraph.V} (hq : q₁ = q) (e : q₁ ⟶ q₂) :
    ((edgeAutOfAdmissiblePerm A q σ).1.map e).1 =
      (σ.1 ⟨e.1, Option.isSome_iff_exists.mpr ⟨q₂, hq ▸ e.2⟩⟩).1 :=
  edgeAutOfAdmissiblePermMap_eq A q σ hq e

theorem edgeAutOfAdmissiblePerm_map_ne (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    {q₁ q₂ : A.toRootedGraph.V} (hne : q₁ ≠ q) (e : q₁ ⟶ q₂) :
    ((edgeAutOfAdmissiblePerm A q σ).1.map e).1 = e.1 :=
  congrArg Subtype.val (edgeAutOfAdmissiblePermMap_ne A q σ hne e)

/-- Construction `\label{con:basic.automorphisms}`: the homomorphism `Sym(q) →* Aut_0(A)` is
injective. -/
theorem edgeAutOfAdmissiblePerm_injective (A : PartialDFA Q Alph) (q : Q) :
    Function.Injective (edgeAutOfAdmissiblePerm A q) := fun σ₁ σ₂ h ↦
  admissiblePerm_ext fun a ↦ by
    let q₀ : A.toRootedGraph.V := q
    let q₁ : A.toRootedGraph.V := Option.get (A.step q a.1) a.2
    let e : q₀ ⟶ q₁ := ⟨a.1, (Option.some_get a.2).symm⟩
    have he := congrArg (fun g : edgeAut A.toRootedGraph ↦ (g.1.map e).1) h
    have h1 := edgeAutOfAdmissiblePerm_map_eq A q σ₁ (rfl : q₀ = q) e
    have h2 := edgeAutOfAdmissiblePerm_map_eq A q σ₂ (rfl : q₀ = q) e
    exact h1.symm.trans (he.trans h2)

private noncomputable def basicAutLetter (A : PartialDFA Q Alph) (q : Q)
    (σ : AdmissiblePerm A q) (q₀ : Q) (a : Alph) : Alph := by
  classical
  exact if q₀ = q then
    if ha : (A.step q a).isSome then (σ.1 ⟨a, ha⟩).1 else a
  else a

private theorem basicAutLetter_eq_of_isSome (A : PartialDFA Q Alph) (q : Q)
    (σ : AdmissiblePerm A q) {a : Alph} (ha : (A.step q a).isSome) :
    basicAutLetter A q σ q a = (σ.1 ⟨a, ha⟩).1 := by
  classical
  unfold basicAutLetter; rw [ite_eq_left rfl, dite_eq_left ha]

private theorem basicAutLetter_eq_of_not_isSome (A : PartialDFA Q Alph) (q : Q)
    (σ : AdmissiblePerm A q) {a : Alph} (ha : ¬ (A.step q a).isSome) :
    basicAutLetter A q σ q a = a := by
  classical
  unfold basicAutLetter; rw [ite_eq_left rfl, dite_eq_right ha]

private theorem basicAutLetter_ne (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    {q₀ : Q} (hne : q₀ ≠ q) (a : Alph) : basicAutLetter A q σ q₀ a = a := by
  classical
  unfold basicAutLetter; rw [ite_eq_right hne]

private theorem step_basicAutLetter (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    (q₀ : Q) (a : Alph) : A.step q₀ (basicAutLetter A q σ q₀ a) = A.step q₀ a := by
  by_cases hq : q₀ = q
  · subst q₀
    by_cases ha : (A.step q a).isSome
    · rw [basicAutLetter_eq_of_isSome A q σ ha]; exact σ.2 ⟨a, ha⟩
    · rw [basicAutLetter_eq_of_not_isSome A q σ ha]
  · rw [basicAutLetter_ne A q σ hq]

private theorem basicAutLetter_inv (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    (q₀ : Q) (a : Alph) : basicAutLetter A q σ⁻¹ q₀ (basicAutLetter A q σ q₀ a) = a := by
  by_cases hq : q₀ = q
  · subst q₀
    by_cases ha : (A.step q a).isSome
    · rw [basicAutLetter_eq_of_isSome A q σ ha,
        basicAutLetter_eq_of_isSome A q σ⁻¹ (σ.1 ⟨a, ha⟩).2]
      exact congrArg Subtype.val (σ.1.symm_apply_apply ⟨a, ha⟩)
    · rw [basicAutLetter_eq_of_not_isSome A q σ ha, basicAutLetter_eq_of_not_isSome A q σ⁻¹ ha]
  · rw [basicAutLetter_ne A q σ hq, basicAutLetter_ne A q σ⁻¹ hq]

private noncomputable def basicAutWord (A : PartialDFA Q Alph) (q : Q)
    (σ : AdmissiblePerm A q) : Q → List Alph → List Alph
  | _, [] => []
  | q₀, a :: w =>
    let a' := basicAutLetter A q σ q₀ a
    match A.step q₀ a with
    | none => a' :: w
    | some q₁ => a' :: basicAutWord A q σ q₁ w

private theorem basicAutWord_cons (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    (q₀ : Q) (a : Alph) (w : List Alph) :
    basicAutWord A q σ q₀ (a :: w) =
      match A.step q₀ a with
      | none => basicAutLetter A q σ q₀ a :: w
      | some q₁ => basicAutLetter A q σ q₀ a :: basicAutWord A q σ q₁ w := rfl

private theorem eval?_basicAutWord (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    (q₀ : Q) (w : List Alph) : A.eval? q₀ (basicAutWord A q σ q₀ w) = A.eval? q₀ w := by
  induction w generalizing q₀ with
  | nil => rfl
  | cons a w ih =>
    rw [basicAutWord_cons, PartialDFA.eval?_cons]
    cases h : A.step q₀ a with
    | none => rw [PartialDFA.eval?_cons, step_basicAutLetter, h]
    | some q₁ => rw [PartialDFA.eval?_cons, step_basicAutLetter, h]; exact ih q₁

private theorem basicAutWord_inv (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    (q₀ : Q) (w : List Alph) : basicAutWord A q σ⁻¹ q₀ (basicAutWord A q σ q₀ w) = w := by
  induction w generalizing q₀ with
  | nil => rfl
  | cons a w ih =>
    rw [basicAutWord_cons]
    cases h : A.step q₀ a with
    | none => rw [basicAutWord_cons, step_basicAutLetter, h, basicAutLetter_inv]
    | some q₁ =>
      rw [basicAutWord_cons, step_basicAutLetter, h, basicAutLetter_inv]
      dsimp only
      rw [ih q₁]

private theorem basicAutWord_append_singleton (A : PartialDFA Q Alph) (q : Q)
    (σ : AdmissiblePerm A q) (q₀ : Q) (u : List Alph) {q₁ : Q} (hu : A.eval? q₀ u = some q₁)
    (a : Alph) :
    basicAutWord A q σ q₀ (u ++ [a]) =
      basicAutWord A q σ q₀ u ++ [basicAutLetter A q σ q₁ a] := by
  induction u generalizing q₀ with
  | nil =>
    obtain rfl : q₀ = q₁ := Option.some.inj hu
    simp only [List.nil_append, basicAutWord_cons]; cases A.step q₀ a <;> rfl
  | cons b u ih =>
    rw [PartialDFA.eval?_cons] at hu
    cases h : A.step q₀ b with
    | none => simp [h] at hu
    | some q₂ =>
      have hu' : A.eval? q₂ u = some q₁ := by simpa [h] using hu
      simp only [List.cons_append, basicAutWord_cons, h, ih q₂ hu']

private noncomputable def basicAutHom (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q) :
    PathLanguageTree A →rq PathLanguageTree A where
  toPrefunctor :=
    { obj := fun v ↦
        ⟨basicAutWord A q σ A.start v.1, by
          rw [PartialDFA.mem_language_iff, eval?_basicAutWord]; exact v.2⟩
      map := fun {u _} e ↦
        ⟨basicAutLetter A q σ (A.stateReached u.1 u.2) e.1,
          (congrArg (basicAutWord A q σ A.start) e.2).trans
            (basicAutWord_append_singleton A q σ A.start u.1
              (A.eval?_eq_some_stateReached u.1 u.2) e.1)⟩ }
  map_root := rfl

/-- Construction `\label{con:basic.automorphisms}`: the basic automorphism `g_σ ∈ Aut(T_A)`
lifting `edgeAutOfAdmissiblePerm A q σ`. -/
noncomputable def basicAut (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q) :
    RootedAut (PathLanguageTree A) where
  toRootedHom := basicAutHom A q σ
  invRootedHom := basicAutHom A q σ⁻¹
  left_inv := RootedHom.ext' (fun v ↦ Subtype.ext (basicAutWord_inv A q σ A.start v.1))
    (fun _ _ _ ↦ ((isTree_pathLanguageTree A).hom_subsingleton _ _).elim _ _)
  right_inv := RootedHom.ext'
    (fun v ↦ Subtype.ext (by have h := basicAutWord_inv A q σ⁻¹ A.start v.1; rwa [inv_inv] at h))
    (fun _ _ _ ↦ ((isTree_pathLanguageTree A).hom_subsingleton _ _).elim _ _)

/-- `basicAut A q σ` lifts `edgeAutOfAdmissiblePerm A q σ` along `pathLanguageTreeProj A`. -/
theorem pathLanguageTreeProj_comp_basicAut (A : PartialDFA Q Alph) (q : Q)
    (σ : AdmissiblePerm A q) :
    (pathLanguageTreeProj A).comp (basicAut A q σ).toRootedHom =
      (edgeAutOfAdmissiblePerm A q σ).1.toRootedHom.comp (pathLanguageTreeProj A) := by
  have hobj : ∀ v : PathLanguageTree A,
      ((pathLanguageTreeProj A).comp (basicAut A q σ).toRootedHom).obj v =
        ((edgeAutOfAdmissiblePerm A q σ).1.toRootedHom.comp (pathLanguageTreeProj A)).obj v :=
    fun v ↦ A.stateReached_eq_of_eval?
      ((eval?_basicAutWord A q σ A.start v.1).trans (A.eval?_eq_some_stateReached v.1 v.2))
  refine RootedHom.ext' hobj fun u v e ↦ Subtype.ext ?_
  rw [dfa_homOfEq_val']
  change basicAutLetter A q σ (A.stateReached u.1 u.2) e.1 =
    ((edgeAutOfAdmissiblePerm A q σ).1.map ((pathLanguageTreeProj A).map e)).1
  by_cases hu : A.stateReached u.1 u.2 = q
  · have hmap := edgeAutOfAdmissiblePerm_map_eq A q σ hu ((pathLanguageTreeProj A).map e)
    subst hu
    exact (basicAutLetter_eq_of_isSome A (A.stateReached u.1 u.2) σ
      (Option.isSome_iff_exists.mpr ⟨A.stateReached v.1 v.2,
        ((pathLanguageTreeProj A).map e).2⟩)).trans hmap.symm
  · exact (basicAutLetter_ne A q σ hu e.1).trans
      (edgeAutOfAdmissiblePerm_map_ne A q σ hu ((pathLanguageTreeProj A).map e)).symm

/-- `basicAut A q σ` is the unique lift of `edgeAutOfAdmissiblePerm A q σ` along
`pathLanguageTreeProj A`. -/
theorem basicAut_unique_lift (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    {g : RootedAut (PathLanguageTree A)}
    (hg : (pathLanguageTreeProj A).comp g.toRootedHom =
      (edgeAutOfAdmissiblePerm A q σ).1.toRootedHom.comp (pathLanguageTreeProj A)) :
    g = basicAut A q σ :=
  RootedIso.toRootedHom_injective <| eq_of_comp_eq_of_hasUPLP
    (isTree_pathLanguageTree A).isConnected
    ((coveringLocal_iff_uplp (pathLanguageTreeProj A)).mp fun v ↦
      (pathLanguageTreeStarEquiv_coe A v) ▸ (pathLanguageTreeStarEquiv A v).bijective)
    (hg.trans (pathLanguageTreeProj_comp_basicAut A q σ).symm)

@[simp]
theorem basicAut_one (A : PartialDFA Q Alph) (q : Q) : basicAut A q 1 = 1 :=
  (basicAut_unique_lift A q 1 (by simp)).symm

/-- Equation `\eqref{Portraitgsigma}`: the portrait of `basicAut A q σ` acts as `σ` at every
vertex of type `q` and as the identity elsewhere. -/
theorem portraitOfAut_basicAut (A : PartialDFA Q Alph) (q : Q) (σ : AdmissiblePerm A q)
    (v : PathLanguageTree A) (x : OutgoingLabels A v) [Decidable (A.stateReached v.1 v.2 = q)] :
    (portraitOfAut A (basicAut A q σ)).atVertex v x =
      if h : A.stateReached v.1 v.2 = q then
        (σ.1 ⟨x.1, h ▸ (outgoingLabelsEquivStateLabels A v x).2⟩).1
      else x.1 := by
  change basicAutLetter A q σ (A.stateReached v.1 v.2) x.1 = _
  split_ifs with hq
  · subst hq
    exact basicAutLetter_eq_of_isSome A (A.stateReached v.1 v.2) σ
      (outgoingLabelsEquivStateLabels A v x).2
  · exact basicAutLetter_ne A q σ hq x.1

/-- Construction `\label{con:basic.automorphisms}` (`\eqref{gsigmaw}`): the localized basic
automorphism `g_σ^w := ret_w(g_σ) ∈ Rist(w)`. -/
noncomputable def basicAutAt {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (q : Q) (σ : AdmissiblePerm A q) (w : PathLanguageTree A) :
    RootedAut (PathLanguageTree A) :=
  (retVertex hA w (basicAut A q σ)).1

theorem basicAutAt_mem_ristVertex {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (q : Q) (σ : AdmissiblePerm A q) (w : PathLanguageTree A) :
    basicAutAt hA q σ w ∈ ristVertex A w := (retVertex hA w (basicAut A q σ)).2

@[simp]
theorem basicAutAt_one {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (q : Q) (w : PathLanguageTree A) : basicAutAt hA q 1 w = 1 := by
  unfold basicAutAt; rw [basicAut_one]
  exact congrArg Subtype.val (retVertex_of_mem_ristVertex hA w 1)

/-- Equation `\eqref{BasicPortrait}`: the portrait of `basicAutAt hA q σ w` acts as `σ` at
vertices `v` in `T_w` of type `q` and as the identity elsewhere. -/
theorem portraitOfAut_basicAutAt {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (q : Q) (σ : AdmissiblePerm A q) (w v : PathLanguageTree A) (x : OutgoingLabels A v)
    [Decidable (w.1 <+: v.1 ∧ A.stateReached v.1 v.2 = q)] :
    (portraitOfAut A (basicAutAt hA q σ w)).atVertex v x =
      if h : w.1 <+: v.1 ∧ A.stateReached v.1 v.2 = q then
        (σ.1 ⟨x.1, h.2 ▸ (outgoingLabelsEquivStateLabels A v x).2⟩).1
      else x.1 := by
  classical
  unfold basicAutAt
  rw [portraitOfAut_retVertex, portraitOfAut_basicAut]
  split_ifs with h1 h2 h3 <;> first | rfl | exact False.elim (by tauto)

/-- At `w` itself with `q = q(w)`, `basicAutAt hA (q(w)) σ w` has local permutation `σ`. -/
theorem admissiblePermOfAut_basicAutAt_self {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) (w : PathLanguageTree A)
    (σ : AdmissiblePerm A (A.stateReached w.1 w.2)) :
    admissiblePermOfAut hA (basicAutAt hA (A.stateReached w.1 w.2) σ w) w = σ := by
  classical
  refine admissiblePerm_ext fun a ↦ ?_
  have h := portraitOfAut_basicAutAt hA (A.stateReached w.1 w.2) σ w w
    ((outgoingLabelsEquivStateLabels A w).symm a)
  rwa [dite_eq_left ⟨List.prefix_refl w.1, rfl⟩] at h

/-- Construction `\label{con:basic.automorphisms}`: `g_σ^w ≠ 1` if and only if `σ ≠ 1` and `q` is
reachable from `q(w)`. -/
theorem basicAutAt_ne_one_iff {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (q : Q) (σ : AdmissiblePerm A q) (w : PathLanguageTree A) :
    basicAutAt hA q σ w ≠ 1 ↔ σ ≠ 1 ∧ A.IsReachable (A.stateReached w.1 w.2) q := by
  classical
  refine ⟨fun hne ↦ ⟨fun hσ ↦ hne (hσ ▸ basicAutAt_one hA q w), ?_⟩, ?_⟩
  · by_contra hnot; apply hne; apply portraitOfAut_injective A; ext v x
    rw [portraitOfAut_basicAutAt]
    split_ifs with h
    · obtain ⟨u, hu⟩ := h.1
      have h1 : A.eval? A.start v.1 = some q := h.2 ▸ A.eval?_eq_some_stateReached v.1 v.2
      rw [← hu, PartialDFA.eval?_append, PartialDFA.eval?_eq_some_stateReached A w.1 w.2] at h1
      exact False.elim (hnot ⟨u, h1⟩)
    · rfl
  · rintro ⟨hσ, u, hu⟩ h1
    have hwu_eval : A.eval? A.start (w.1 ++ u) = some q := by
      rw [PartialDFA.eval?_append, PartialDFA.eval?_eq_some_stateReached A w.1 w.2]; exact hu
    let v : PathLanguageTree A := ⟨w.1 ++ u, Option.isSome_iff_exists.mpr ⟨q, hwu_eval⟩⟩
    have hqv : A.stateReached v.1 v.2 = q := A.stateReached_eq_of_eval? hwu_eval
    apply hσ; refine admissiblePerm_ext fun a ↦ ?_
    let x : OutgoingLabels A v :=
      ⟨a.1, (A.mem_language_append_singleton_iff v.1 v.2 a.1).mpr (hqv.symm ▸ a.2)⟩
    have hport := congrArg (fun g : RootedAut (PathLanguageTree A) ↦
      (portraitOfAut A g).atVertex v x) h1
    rwa [portraitOfAut_basicAutAt, dite_eq_left ⟨⟨u, rfl⟩, hqv⟩] at hport

/-- The set of nontrivial basic automorphisms `g_σ^w` with `q` reachable from `q(w)` and
`σ ∈ Sym(q) \ {1}` (Theorem `\label{PortraitBijection+}` & Corollary `\label{Generators}`). -/
def basicGenerators {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) :
    Set (RootedAut (PathLanguageTree A)) :=
  { g | ∃ (w : PathLanguageTree A) (q : Q) (_ : A.IsReachable (A.stateReached w.1 w.2) q)
      (σ : AdmissiblePerm A q), σ ≠ 1 ∧ g = basicAutAt hA q σ w }

theorem mem_basicGenerators_iff {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (g : RootedAut (PathLanguageTree A)) :
    g ∈ basicGenerators hA ↔
      ∃ (w : PathLanguageTree A) (q : Q) (_ : A.IsReachable (A.stateReached w.1 w.2) q)
        (σ : AdmissiblePerm A q), σ ≠ 1 ∧ g = basicAutAt hA q σ w := by rfl

/-- The closed subgroup `G < Aut(T_A)` topologically generated by `basicGenerators hA`
(Theorem `\label{PortraitBijection+}`). -/
def basicClosure {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) :
    Subgroup (RootedAut (PathLanguageTree A)) :=
  (Subgroup.closure (basicGenerators hA)).topologicalClosure

theorem basicAutAt_mem_basicClosure {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    (w : PathLanguageTree A) {q : Q} (hreach : A.IsReachable (A.stateReached w.1 w.2) q)
    (σ : AdmissiblePerm A q) : basicAutAt hA q σ w ∈ basicClosure hA := by
  by_cases hσ : σ = 1
  · subst hσ; rw [basicAutAt_one]; exact one_mem _
  · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨w, q, hreach, σ, hσ, rfl⟩)

private theorem ristLevelMulEquivProd_single (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ)
    [DecidableEq (LevelVertex A n)] (v₀ : LevelVertex A n) (h₀ : ristVertex A v₀.1) :
    (ristLevelMulEquivProd A n (fun v ↦ if h : v = v₀ then h ▸ h₀ else 1)).1 = h₀.1 := by
  refine rootedAut_ext_obj fun w ↦ ?_
  by_cases hw : v₀.1.1 <+: w.1
  · rw [ristLevelMulEquivProd_obj_of_prefix A n _ v₀ hw, dite_eq_left rfl]
  · rw [ristVertex_fix_outside h₀.2 hw]
    by_cases hlen : w.1.length < n
    · exact eq_of_mem_ristLevel (ristLevelMulEquivProd A n _).2 (le_of_lt hlen)
    · let v₁ : LevelVertex A n := mkTakeLevelVertex A n w (Nat.le_of_not_lt hlen)
      have hv₁_pre : v₁.1.1 <+: w.1 := List.take_prefix n w.1
      rw [ristLevelMulEquivProd_obj_of_prefix A n _ v₁ hv₁_pre,
        dite_eq_right (fun (h : v₁ = v₀) ↦ hw (h ▸ hv₁_pre))]
      rfl

/-- Lemma `\label{gammaSection}`: for every `n : ℕ`, the level-`n` portrait map
`σ_n : Rist(n) ∩ G → Sym(n)` is surjective. -/
theorem levelPortrait_ristLevel_inter_basicClosure_surjective {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) :
    ∀ τ : LevelSym A n,
      ∃ g : RootedAut (PathLanguageTree A),
        g ∈ ristLevel A n ∧ g ∈ basicClosure hA ∧ levelPortrait hA n g = τ := by
  classical
  intro τ
  let φ : ∀ v : LevelVertex A n, ristVertex A v.1 := fun v ↦
    retVertex hA v.1 (basicAut A (A.stateReached v.1.1 v.1.2) (τ v))
  let gRist : ristLevel A n := ristLevelMulEquivProd A n φ
  let : Fintype (LevelVertex A n) := Fintype.ofFinite (LevelVertex A n)
  have hmem_finset : ∀ s : Finset (LevelVertex A n),
      (ristLevelMulEquivProd A n (fun v ↦ if v ∈ s then φ v else 1)).1 ∈ basicClosure hA := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have h1 : (fun v : LevelVertex A n ↦ if v ∈ (∅ : Finset _) then φ v else 1) = 1 :=
        funext fun _ ↦ rfl
      rw [h1, map_one]; exact one_mem _
    | insert a s ha ih =>
      let singleA : ∀ v : LevelVertex A n, ristVertex A v.1 :=
        fun v ↦ if h : v = a then h ▸ φ a else 1
      let restS : ∀ v : LevelVertex A n, ristVertex A v.1 := fun v ↦ if v ∈ s then φ v else 1
      have hprod : (fun v : LevelVertex A n ↦ if v ∈ insert a s then φ v else 1) =
          singleA * restS := funext fun v ↦ by
        by_cases hva : v = a
        · subst hva; simp [singleA, restS, ha]
        · simp [singleA, restS, hva]
      rw [hprod, map_mul]
      refine mul_mem ?_ ih
      rw [ristLevelMulEquivProd_single A n a (φ a)]
      exact basicAutAt_mem_basicClosure hA a.1 (A.isReachable_refl _) (τ a)
  refine ⟨gRist.1, gRist.2, by simpa [gRist] using hmem_finset Finset.univ, funext fun v ↦
    admissiblePerm_ext fun a ↦ ?_⟩
  let x : OutgoingLabels A v.1 := (outgoingLabelsEquivStateLabels A v.1).symm a
  have hport := portraitOfAut_eq_of_obj_eq x
    (ristLevelMulEquivProd_obj_of_prefix A n φ v (List.prefix_refl v.1.1))
    (ristLevelMulEquivProd_obj_of_prefix A n φ v (List.prefix_append v.1.1 [x.1]))
  exact (admissiblePermOfAut_apply_val hA gRist.1 v.1 a).trans (hport.trans
    (congrArg (fun π : AdmissiblePerm A (A.stateReached v.1.1 v.1.2) ↦ (π.1 a).1)
      (admissiblePermOfAut_basicAutAt_self hA v.1 (τ v))))

/-- The level-`n` portrait homomorphism `levelPortraitRistHom hA n : Rist(n) →* Sym(n)` is
surjective. -/
theorem levelPortraitRistHom_surjective {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) :
    Function.Surjective (levelPortraitRistHom hA n) := fun τ ↦
  let ⟨g, hgRist, _, hport⟩ := levelPortrait_ristLevel_inter_basicClosure_surjective hA n τ
  ⟨⟨g, hgRist⟩, hport⟩

private noncomputable def chooseLevelBasicAut {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (n : ℕ) (τ : LevelSym A n) :
    { g : ristLevel A n // g.1 ∈ basicClosure hA ∧ levelPortrait hA n g.1 = τ } :=
  let h := levelPortrait_ristLevel_inter_basicClosure_surjective hA n τ
  ⟨⟨h.choose, h.choose_spec.1⟩, h.choose_spec.2.1, h.choose_spec.2.2⟩

private noncomputable def portraitBuildProd {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (σ : AdmissiblePortrait A) :
    ℕ → { p : RootedAut (PathLanguageTree A) // p ∈ basicClosure hA }
  | 0 => ⟨1, one_mem _⟩
  | n + 1 =>
    let p := portraitBuildProd hA σ n
    let step := chooseLevelBasicAut hA n
      ((levelPortrait hA n p.1)⁻¹ * fun v : LevelVertex A n ↦ σ v.1)
    ⟨p.1 * step.1.1, mul_mem p.2 step.2.1⟩

private noncomputable def portraitBuildFactor {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (σ : AdmissiblePortrait A) (n : ℕ) :
    ristLevel A n :=
  (chooseLevelBasicAut hA n
    ((levelPortrait hA n (portraitBuildProd hA σ n).1)⁻¹ * fun v : LevelVertex A n ↦ σ v.1)).1

private theorem partialProdRist_portraitBuildFactor {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (σ : AdmissiblePortrait A) (n : ℕ) :
    partialProdRist A (portraitBuildFactor hA σ) n = (portraitBuildProd hA σ n).1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partialProdRist_succ, ih]; rfl

/-- Theorem `\label{PortraitBijection+}`: the admissible portrait map `σ` is surjective when
restricted to the closed subgroup `basicClosure hA` generated by basic automorphisms. -/
theorem admissiblePortraitOfAut_surjective_on_basicClosure {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] :
    ∀ σ : AdmissiblePortrait A, ∃ g ∈ basicClosure hA, admissiblePortraitOfAut hA g = σ := by
  intro σ
  let gSeq := portraitBuildFactor hA σ; let g := infProdRist A gSeq
  have hg_mem : g ∈ basicClosure hA :=
    (Subgroup.closure (basicGenerators hA)).isClosed_topologicalClosure.mem_of_tendsto
      (tendsto_partialProdRist A gSeq) (Filter.Eventually.of_forall fun n ↦ by
        rw [SetLike.mem_coe, partialProdRist_portraitBuildFactor hA σ n]
        exact (portraitBuildProd hA σ n).2)
  refine ⟨g, hg_mem, funext fun v ↦ ?_⟩
  let N := v.1.length
  have hstep : levelPortrait hA N (gSeq N).1 =
      (levelPortrait hA N (partialProdRist A gSeq N))⁻¹ * fun u : LevelVertex A N ↦ σ u.1 := by
    rw [partialProdRist_portraitBuildFactor hA σ N]
    exact (chooseLevelBasicAut hA N
      ((levelPortrait hA N (portraitBuildProd hA σ N).1)⁻¹ *
        fun u : LevelVertex A N ↦ σ u.1)).2.2
  have hlevel : levelPortrait hA N g = fun u : LevelVertex A N ↦ σ u.1 := by
    rw [levelPortrait_infProdRist_eq_comp hA gSeq N, hstep, mul_inv_cancel_left]
  exact congrFun hlevel ⟨v, rfl⟩

/-- Theorem `\label{PortraitBijection}` and Theorem `\label{IntroMain1}`: for a geometrically
minimal DFA `A` over a finite alphabet, a portrait defines an automorphism of `PathLanguageTree A`
if and only if it is admissible. -/
theorem definesAut_iff_isAdmissiblePortrait {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (σ : Portrait A) :
    DefinesAut A σ ↔ IsAdmissiblePortrait A σ := by
  refine ⟨isAdmissiblePortrait_of_definesAut hA, fun hσ ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := (isAdmissiblePortrait_iff_exists_admissiblePortrait σ).mp hσ
  obtain ⟨g, -, hg⟩ := admissiblePortraitOfAut_surjective_on_basicClosure hA τ
  exact ⟨g, by rw [← admissiblePortraitOfAut_toPortrait hA g, hg]⟩

/-- Theorem `\label{PortraitBijection}`: the canonical bijection
`Aut(T_A) ≃ ∏_{v ∈ V(T_A)} Sym(q(v))` sending each automorphism to its admissible portrait. -/
noncomputable def portraitEquivAdmissible {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] :
    RootedAut (PathLanguageTree A) ≃ AdmissiblePortrait A :=
  Equiv.ofBijective (admissiblePortraitOfAut hA)
    ⟨admissiblePortraitOfAut_injective hA, fun σ ↦
      let ⟨g, _, hg⟩ := admissiblePortraitOfAut_surjective_on_basicClosure hA σ; ⟨g, hg⟩⟩

@[simp]
theorem portraitEquivAdmissible_apply {A : PartialDFA Q Alph}
    (hA : IsGeometricallyMinimal A) [Finite Alph] (g : RootedAut (PathLanguageTree A)) :
    portraitEquivAdmissible hA g = admissiblePortraitOfAut hA g := by rfl

/-- Corollary `\label{Generators}` and Section 1.5 Corollary: for a geometrically minimal DFA `A`
over a finite alphabet, `Aut(T_A)` is topologically generated by the basic automorphisms `g_σ^w`
with `w ∈ V(T_A)`, `q` reachable from `q(w)`, and `σ ∈ Sym(q) \ {1}`. -/
theorem basicClosure_eq_top {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A)
    [Finite Alph] : basicClosure hA = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨g', hg', heq⟩ :=
    admissiblePortraitOfAut_surjective_on_basicClosure hA (admissiblePortraitOfAut hA g)
  exact admissiblePortraitOfAut_injective hA heq ▸ hg'

end

/-! ### Concrete non-vacuity witness on `twoStateDFA` -/

/-- `twoStateDFA` (from `Portraits.lean`) is geometrically minimal: its two states `false` and
`true` have distinct out-degrees `2` and `1`. -/
theorem isGeometricallyMinimal_twoStateDFA : IsGeometricallyMinimal twoStateDFA := by
  have hconn := twoStateDFA.isConnected_toRootedGraph_iff_isReduced.mpr isReduced_twoStateDFA
  have hfin := isFiniteGraph_partialDFA twoStateDFA
  refine (isMinimalGraph_iff_nerodeRel_implies_proj_eq hconn hfin).mpr ?_
  intro u v ⟨φ⟩
  have hcard : Nat.card (Quiver.Star u.1) = Nat.card (Quiver.Star v.1) :=
    (Nat.card_congr (universalCoverStarEquiv _ u)).symm.trans
      ((Nat.card_congr (starEquivOfInducedSubgraphIso φ)).trans
        (Nat.card_congr (universalCoverStarEquiv _ v)))
  have hfalse : Nat.card (Quiver.Star (U := twoStateDFA.toRootedGraph) false) = 2 := by
    let e : Quiver.Star (U := twoStateDFA.toRootedGraph) false ≃ Fin 2 :=
      ⟨fun s ↦ s.2.1, fun a ↦ ⟨true, ⟨a, rfl⟩⟩,
        fun ⟨q', a, ha⟩ ↦ by obtain rfl : true = q' := Option.some.inj ha; rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have htrue : Nat.card (Quiver.Star (U := twoStateDFA.toRootedGraph) true) = 1 := by
    let e : Quiver.Star (U := twoStateDFA.toRootedGraph) true ≃ Unit :=
      ⟨fun _ ↦ (), fun () ↦ ⟨false, ⟨0, rfl⟩⟩,
        (fun ⟨q', a, ha⟩ ↦ by
          fin_cases a
          · obtain rfl : false = q' := Option.some.inj ha; rfl
          · cases ha),
        fun () ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]
  cases hu : u.1 <;> cases hv : v.1 <;>
    simp only [universalCoverProj_obj, hu, hv] at hcard ⊢ <;>
    first | rfl | (rw [hfalse, htrue] at hcard; cases hcard)

/-- The nontrivial admissible permutation at state `false` of `twoStateDFA` swapping `0` and `1`. -/
def twoStateSwapPerm : AdmissiblePerm twoStateDFA false :=
  ⟨{ toFun := fun a ↦ ⟨swapBit a.1, by rcases a with ⟨a, _⟩; fin_cases a <;> rfl⟩
     invFun := fun a ↦ ⟨swapBit a.1, by rcases a with ⟨a, _⟩; fin_cases a <;> rfl⟩
     left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (by fin_cases a <;> rfl)
     right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (by fin_cases a <;> rfl) },
   fun ⟨a, _⟩ ↦ by fin_cases a <;> rfl⟩

/-- `twoStateSwapPerm` is nontrivial. -/
theorem twoStateSwapPerm_ne_one : twoStateSwapPerm ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun π : AdmissiblePerm twoStateDFA false ↦ (π.1 ⟨0, rfl⟩).1) h
  cases h0

/-- Joint non-vacuity witness: `twoStateDFA` is geometrically minimal over a finite alphabet,
has a nontrivial basic generator `g_{twoStateSwapPerm}^{root} ∈ basicGenerators`, and satisfies
`basicClosure = ⊤`. -/
theorem twoStateBasicAutAt_ne_one :
    let hA := isGeometricallyMinimal_twoStateDFA
    let g := basicAutAt hA false twoStateSwapPerm (PathLanguageTree twoStateDFA).root
    g ≠ 1 ∧ g ∈ basicGenerators hA ∧ basicClosure hA = ⊤ :=
  ⟨(basicAutAt_ne_one_iff isGeometricallyMinimal_twoStateDFA false twoStateSwapPerm
      (PathLanguageTree twoStateDFA).root).mpr
      ⟨twoStateSwapPerm_ne_one, twoStateDFA.isReachable_refl false⟩,
   ⟨(PathLanguageTree twoStateDFA).root, false, twoStateDFA.isReachable_refl false,
      twoStateSwapPerm, twoStateSwapPerm_ne_one, rfl⟩,
   basicClosure_eq_top isGeometricallyMinimal_twoStateDFA⟩

end Papers.arxiv_2312_03334
