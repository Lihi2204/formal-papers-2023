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

public import Mathlib.Data.List.TFAE
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2312_03334.AdmissiblePortraits
public import Papers.arxiv_2312_03334.Automata
public import Papers.arxiv_2312_03334.Covering
public import Papers.arxiv_2312_03334.MyhillNerode
public import Papers.arxiv_2312_03334.Portraits

import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Size of the Automorphism Group of a Self-Similar Tree

Formalization under standard Lean axioms of Section 5.5 and the Section 1.3 Size Corollary of
Tobias Hartnick and Merlin Incerti-Medici, *Automorphisms of self-similar trees*
(`arXiv:2312.03334`).

## Main declarations & source correspondence

* Sec. 1.3 & 5.5 (double edges & recurrent double edges): `IsDoubleEdge`, `IsDoubleEdgeSource`,
  `PathUsesEdge`, `PathUsesEdge.reachable_source`, `IsRecurrentDoubleEdge`,
  `isRecurrentDoubleEdge_iff`, `HasRecurrentDoubleEdge`, `hasRecurrentDoubleEdge_of_covering`,
  `hasRecurrentDoubleEdge_iff_of_iso`, `hasRecurrentDoubleEdge_minimalQuotient_of_covering`.
* Path-pigeonhole & permutable vertices: `exists_loop_and_path_of_card_le_length`,
  `infinite_path_iff_exists_loop`, `IsPermutableVertex`,
  `nontrivial_admissiblePerm_iff_isDoubleEdgeSource`,
  `isPermutableVertex_iff_nontrivial_admissiblePerm`,
  `infinite_permutableVertex_iff_hasRecurrentDoubleEdge`,
  `finite_admissiblePortrait_of_finite_permutableVertex`,
  `continuum_le_mk_admissiblePortrait_of_infinite_permutableVertex`,
  `mk_admissiblePortrait_le_continuum`,
  `mk_admissiblePortrait_eq_continuum_of_infinite_permutableVertex`.
* Sec. 5.5 Main Theorem & Corollary: `rootedAutMulEquivOfIso`,
  `aut_size_tfae`, `card_rootedAut_finite_or_continuum`.
* Sec. 1.3 Size Corollary: `infinite_rootedAut_pathLanguageTree_iff`,
  `uncountable_rootedAut_pathLanguageTree_iff`,
  `card_rootedAut_pathLanguageTree_finite_or_continuum`.
* Non-vacuity witnesses (continuum & finite nontrivial cases):
  `hasRecurrentDoubleEdge_twoStateDFA`, `infinite_rootedAut_twoStateDFA`,
  `card_rootedAut_twoStateDFA`, `finiteTwoStateDFA`, `isGeometricallyMinimal_finiteTwoStateDFA`,
  `not_hasRecurrentDoubleEdge_finiteTwoStateDFA`, `finite_rootedAut_finiteTwoStateDFA`,
  `nontrivial_rootedAut_finiteTwoStateDFA`, `natCard_rootedAut_finiteTwoStateDFA`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03334

universe u v u₁ v₁ u₂ v₂

/-! ### Private auxiliary path helpers -/

private theorem length_mapPath {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (F : A ⥤q B) {a b : A} : ∀ (p : Quiver.Path a b), (F.mapPath p).length = p.length
  | .nil => rfl
  | .cons q _ => by simp [length_mapPath F q]

private theorem length_cast {A : RootedGraph.{u, v}} {a₁ a₂ b₁ b₂ : A}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Quiver.Path a₁ b₁) :
    (p.cast ha hb).length = p.length := by subst ha hb; rfl

private def vertexAt {A : RootedGraph.{u, v}} {a : A} :
    ∀ {b : A} (p : Quiver.Path a b) (i : ℕ), i ≤ p.length → A
  | _, .nil, _, _ => a
  | c, .cons p _, i, _ => if h : i ≤ p.length then vertexAt p i h else c

private theorem vertexAt_length {A : RootedGraph.{u, v}} {a : A} :
    ∀ {b : A} (p : Quiver.Path a b), vertexAt p p.length le_rfl = b
  | _, .nil => rfl
  | _, .cons p _ => by simp [vertexAt]

private def subPath {A : RootedGraph.{u, v}} {a : A} :
    ∀ {b : A} (p : Quiver.Path a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length),
      Quiver.Path (vertexAt p i (hij.trans hj)) (vertexAt p j hj)
  | _, .nil, _, _, _, _ => .nil
  | c, .cons p e, i, j, hij, hj =>
    if hi' : i ≤ p.length then
      if hj' : j ≤ p.length then
        (subPath p hij hj').cast (by simp [vertexAt, hi']) (by simp [vertexAt, hj'])
      else
        (((subPath p hi' le_rfl).cast rfl (vertexAt_length p)).cons e).cast
          (by simp [vertexAt, hi']) (by simp [vertexAt, hj'])
    else
      have hj' : ¬ j ≤ p.length := fun h ↦ hi' (hij.trans h)
      (Quiver.Path.nil : Quiver.Path c c).cast (by simp [vertexAt, hi']) (by simp [vertexAt, hj'])

private theorem length_subPath {A : RootedGraph.{u, v}} {a : A} :
    ∀ {b : A} (p : Quiver.Path a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length),
      (subPath p hij hj).length = j - i
  | _, .nil, i, j, hij, hj => by
    simp only [Quiver.Path.length_nil] at hj
    have hi : i = 0 := Nat.eq_zero_of_le_zero (hij.trans hj)
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hi hj0; rfl
  | _, .cons p e, i, j, hij, hj => by
    simp only [subPath]
    split_ifs with hi' hj'
    · rw [length_cast, length_subPath p hij hj']
    · rw [length_cast, Quiver.Path.length_cons, length_cast, length_subPath p hi' le_rfl]
      simp only [Quiver.Path.length_cons] at hj; omega
    · rw [length_cast, Quiver.Path.length_nil]
      simp only [Quiver.Path.length_cons] at hj; omega

private def pathPow {A : RootedGraph.{u, v}} {r : A} (γ : Quiver.Path r r) :
    ℕ → Quiver.Path r r
  | 0 => .nil
  | k + 1 => (pathPow γ k).comp γ

private theorem length_pathPow {A : RootedGraph.{u, v}} {r : A} (γ : Quiver.Path r r) (k : ℕ) :
    (pathPow γ k).length = k * γ.length := by
  induction k with
  | zero => simp [pathPow]
  | succ k ih => simp [pathPow, Quiver.Path.length_comp, ih, Nat.succ_mul]

private theorem finite_paths_of_length {A : RootedGraph.{u, v}} (hfin : IsFiniteGraph A)
    (a : A) : ∀ n : ℕ, Finite (Σ b : A, { p : Quiver.Path a b // p.length = n })
  | 0 => by
    have : Subsingleton (Σ b : A, { p : Quiver.Path a b // p.length = 0 }) := ⟨by
      rintro ⟨_, p₁, hp₁⟩ ⟨_, p₂, hp₂⟩
      cases p₁ with
      | nil => cases p₂ with | nil => rfl | cons _ _ => simp at hp₂
      | cons _ _ => simp at hp₁⟩
    infer_instance
  | n + 1 => by
    have := finite_paths_of_length hfin a n
    have := hfin.finite_edges
    let split : (Σ c : A, { p : Quiver.Path a c // p.length = n + 1 }) →
        (Σ b : A, { q : Quiver.Path a b // q.length = n }) × Quiver.Total A :=
      fun ⟨c, p, hp⟩ ↦ match p, hp with
        | .cons (b := b) q e, hp => (⟨b, q, Nat.succ.inj hp⟩, ⟨b, c, e⟩)
    refine Finite.of_injective split fun ⟨_, p₁, hp₁⟩ ⟨_, p₂, hp₂⟩ h ↦ ?_
    cases p₁ with
    | nil => simp at hp₁
    | cons _ _ =>
      cases p₂ with
      | nil => simp at hp₂
      | cons _ _ =>
        simp only [split, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h; cases h2; cases h1; rfl

private theorem finite_paths_lt {A : RootedGraph.{u, v}} (hfin : IsFiniteGraph A)
    (a q : A) : ∀ N : ℕ, Finite { p : Quiver.Path a q // p.length < N }
  | 0 => by
    have : IsEmpty { p : Quiver.Path a q // p.length < 0 } := ⟨fun ⟨_, hp⟩ ↦ by omega⟩
    infer_instance
  | N + 1 => by
    have := finite_paths_lt hfin a q N
    have := finite_paths_of_length hfin a N
    let f : { p : Quiver.Path a q // p.length < N + 1 } →
        { p : Quiver.Path a q // p.length < N } ⊕
          (Σ b : A, { p : Quiver.Path a b // p.length = N }) :=
      fun ⟨p, hp⟩ ↦ if h : p.length < N then Sum.inl ⟨p, h⟩ else Sum.inr ⟨q, p, by omega⟩
    refine Finite.of_injective f fun ⟨_, _⟩ ⟨_, _⟩ h ↦ ?_
    simp only [f] at h; split_ifs at h <;> cases h <;> rfl

private theorem sigma_cast_eq {A : RootedGraph.{u, v}} (x : universalCover A) {q : A}
    (h : x.1 = q) : (⟨q, x.2.cast rfl h⟩ : universalCover A) = x := by cases x; cases h; rfl

private theorem cast_snd_of_eq {A : RootedGraph.{u, v}} {x y : universalCover A}
    (h : x = y) (hq : x.1 = y.1) : x.2.cast rfl hq = y.2 := by cases h; rfl

/-! ### 1. Double Edges and Recurrent Double Edges (Sections 1.3 & 5.5) -/

/-- A pair `(e₁, e₂)` of distinct oriented edges in `A` with the same source `q` and target `q'`
is a *double edge* of `A` (Sections 1.3 & 5.5). -/
def IsDoubleEdge (A : RootedGraph.{u, v}) {q q' : A} (e₁ e₂ : q ⟶ q') : Prop :=
  e₁ ≠ e₂

@[simp, grind =]
theorem isDoubleEdge_iff (A : RootedGraph.{u, v}) {q q' : A} (e₁ e₂ : q ⟶ q') :
    IsDoubleEdge A e₁ e₂ ↔ e₁ ≠ e₂ :=
  Iff.rfl

/-- A vertex `q` of a rooted directed multigraph `A` is the source of a double edge in `A`. -/
def IsDoubleEdgeSource (A : RootedGraph.{u, v}) (q : A) : Prop :=
  ∃ (q' : A) (e₁ e₂ : q ⟶ q'), IsDoubleEdge A e₁ e₂

theorem isDoubleEdgeSource_def (A : RootedGraph.{u, v}) (q : A) :
    IsDoubleEdgeSource A q ↔ ∃ (q' : A) (e₁ e₂ : q ⟶ q'), IsDoubleEdge A e₁ e₂ :=
  Iff.rfl

/-- Predicate expressing that an oriented path `p : Quiver.Path a b` in `A` traverses a given
edge `e : x ⟶ y`. -/
inductive PathUsesEdge {A : RootedGraph.{u, v}} :
    ∀ {a b : A}, Quiver.Path a b → ∀ {x y : A}, (x ⟶ y) → Prop
  /-- The last edge of `p.cons e` is traversed by `p.cons e`. -/
  | cons_head {a b c : A} (p : Quiver.Path a b) (e : b ⟶ c) :
      PathUsesEdge (p.cons e) e
  /-- Any edge traversed by `p` is also traversed by `p.cons e'`. -/
  | cons_tail {a b c : A} {p : Quiver.Path a b} (e' : b ⟶ c) {x y : A} {e : x ⟶ y} :
      PathUsesEdge p e → PathUsesEdge (p.cons e') e

/-- If a path from `a` to `b` traverses an edge `e : x ⟶ y`, then `x` is reachable from `a`. -/
theorem PathUsesEdge.reachable_source {A : RootedGraph.{u, v}} {a b x y : A}
    {p : Quiver.Path a b} {e : x ⟶ y} (h : PathUsesEdge p e) :
    Nonempty (Quiver.Path a x) := by
  induction h with
  | cons_head p _ => exact ⟨p⟩
  | cons_tail _ _ ih => exact ih

/-- A double edge `(e₁, e₂)` from `q` to `q'` in `A` is *recurrent* if there exists a nontrivial
oriented loop `γ` in `A` that either traverses `e₁` or `e₂`, or from whose basepoint the common
source `q` can be reached (Sections 1.3 & 5.5). -/
def IsRecurrentDoubleEdge (A : RootedGraph.{u, v}) {q q' : A} (e₁ e₂ : q ⟶ q') : Prop :=
  IsDoubleEdge A e₁ e₂ ∧
    ∃ (r : A) (γ : Quiver.Path r r), 0 < γ.length ∧
      (PathUsesEdge γ e₁ ∨ PathUsesEdge γ e₂ ∨ Nonempty (Quiver.Path r q))

/-- Simplified characterization of a recurrent double edge: `e₁ ≠ e₂` and the common source `q` is
reachable from some vertex `r` supporting a nontrivial oriented loop `γ : Quiver.Path r r`. -/
theorem isRecurrentDoubleEdge_iff (A : RootedGraph.{u, v}) {q q' : A} (e₁ e₂ : q ⟶ q') :
    IsRecurrentDoubleEdge A e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ (r : A) (γ : Quiver.Path r r), 0 < γ.length ∧ Nonempty (Quiver.Path r q) := by
  constructor
  · rintro ⟨hne, r, γ, hγ, h₁ | h₂ | h₃⟩
    · exact ⟨hne, r, γ, hγ, h₁.reachable_source⟩
    · exact ⟨hne, r, γ, hγ, h₂.reachable_source⟩
    · exact ⟨hne, r, γ, hγ, h₃⟩
  · rintro ⟨hne, r, γ, hγ, hreach⟩
    exact ⟨hne, r, γ, hγ, Or.inr (Or.inr hreach)⟩

/-- A rooted directed multigraph `A` contains a recurrent double edge. -/
def HasRecurrentDoubleEdge (A : RootedGraph.{u, v}) : Prop :=
  ∃ (q q' : A) (e₁ e₂ : q ⟶ q'), IsRecurrentDoubleEdge A e₁ e₂

theorem hasRecurrentDoubleEdge_def (A : RootedGraph.{u, v}) :
    HasRecurrentDoubleEdge A ↔
      ∃ (q q' : A) (e₁ e₂ : q ⟶ q'), IsRecurrentDoubleEdge A e₁ e₂ :=
  Iff.rfl

/-- Recurrent double edges push forward along covering morphisms `p : A →rq B`. -/
theorem hasRecurrentDoubleEdge_of_covering {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    {p : A →rq B} (hp : IsCovering p) (hA : HasRecurrentDoubleEdge A) :
    HasRecurrentDoubleEdge B := by
  obtain ⟨q, q', e₁, e₂, hrec⟩ := hA
  obtain ⟨hne, r, γ, hγ, ⟨δ⟩⟩ := (isRecurrentDoubleEdge_iff A e₁ e₂).mp hrec
  refine ⟨p.obj q, p.obj q', p.map e₁, p.map e₂, (isRecurrentDoubleEdge_iff B _ _).mpr ?_⟩
  refine ⟨fun hmap ↦ hne ?_, p.obj r, p.toPrefunctor.mapPath γ,
    by rw [length_mapPath]; exact hγ, ⟨p.toPrefunctor.mapPath δ⟩⟩
  have hstar : p.toPrefunctor.star q ⟨q', e₁⟩ = p.toPrefunctor.star q ⟨q', e₂⟩ :=
    Sigma.ext rfl (heq_of_eq hmap)
  exact eq_of_heq (Sigma.mk.inj_iff.mp ((hp.star_bijective q).1 hstar)).2

/-- Existence of a recurrent double edge is invariant under rooted graph isomorphism. -/
theorem hasRecurrentDoubleEdge_iff_of_iso {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) : HasRecurrentDoubleEdge A ↔ HasRecurrentDoubleEdge B :=
  ⟨hasRecurrentDoubleEdge_of_covering e.isCovering,
    hasRecurrentDoubleEdge_of_covering e.symm.isCovering⟩

/-- Any covering quotient `A` of a self-similar tree `T` having a recurrent double edge forces
the Myhill–Nerode graph `minimalQuotient T` to have a recurrent double edge (Section 5.5). -/
theorem hasRecurrentDoubleEdge_minimalQuotient_of_covering {T : RootedGraph.{u₁, v₁}}
    {A : RootedGraph.{u₂, v₂}} (hT : IsSelfSimilarTree T) {p : T →rq A} (hp : IsCovering p)
    (hA : HasRecurrentDoubleEdge A) : HasRecurrentDoubleEdge (minimalQuotient T) :=
  let ⟨_, hq, _⟩ := exists_covering_to_minimalQuotient hT hp
  hasRecurrentDoubleEdge_of_covering hq hA

/-! ### 2. Paths and Permutable Vertices in Finite Connected Graphs -/

/-- Path-pigeonhole lemma: in a graph with finitely many vertices, any path of length at least
`Nat.card A` visits a repeated vertex, yielding a nontrivial loop `γ : Quiver.Path r r` from
whose basepoint the endpoint `q` is reachable. -/
theorem exists_loop_and_path_of_card_le_length {A : RootedGraph.{u, v}} [Finite A]
    {a q : A} (p : Quiver.Path a q) (hlen : Nat.card A ≤ p.length) :
    ∃ (r : A) (γ : Quiver.Path r r), 0 < γ.length ∧ Nonempty (Quiver.Path r q) := by
  have : Fintype A := Fintype.ofFinite A
  have hlt : Fintype.card A < Fintype.card (Fin (p.length + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
  let f : Fin (p.length + 1) → A := fun i ↦ vertexAt p i.1 (Nat.lt_succ_iff.mp i.2)
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  obtain ⟨i₁, i₂, hlt', heq'⟩ :
      ∃ i₁ i₂ : Fin (p.length + 1), i₁.1 < i₂.1 ∧ f i₁ = f i₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i, j, h, hfeq⟩
    · exact ⟨j, i, h, hfeq.symm⟩
  have hi₁ : i₁.1 ≤ p.length := Nat.lt_succ_iff.mp i₁.2
  have hi₂ : i₂.1 ≤ p.length := Nat.lt_succ_iff.mp i₂.2
  refine ⟨vertexAt p i₁.1 hi₁, (subPath p (le_of_lt hlt') hi₂).cast rfl heq'.symm, ?_,
    ⟨(subPath p hi₁ le_rfl).cast rfl (vertexAt_length p)⟩⟩
  rw [length_cast, length_subPath]; omega

/-- In a finite connected rooted graph `A`, there are infinitely many paths from the root to a
vertex `q` if and only if `q` is reachable from some vertex `r` supporting a nontrivial loop. -/
theorem infinite_path_iff_exists_loop {A : RootedGraph.{u, v}} (hconn : IsConnected A)
    (hfin : IsFiniteGraph A) (q : A) :
    Infinite (Quiver.Path A.root q) ↔
      ∃ (r : A) (γ : Quiver.Path r r), 0 < γ.length ∧ Nonempty (Quiver.Path r q) := by
  have := hfin.finite_vertices
  constructor
  · intro hinf
    have hlong : ∃ p : Quiver.Path A.root q, Nat.card A ≤ p.length := by
      by_contra h; push Not at h
      have := finite_paths_lt hfin A.root q (Nat.card A)
      have : Finite (Quiver.Path A.root q) :=
        Finite.of_injective (fun p : Quiver.Path A.root q ↦
          (⟨p, h p⟩ : { p : Quiver.Path A.root q // p.length < Nat.card A }))
          fun _ _ heq ↦ congrArg Subtype.val heq
      exact not_finite (Quiver.Path A.root q)
    obtain ⟨p, hp⟩ := hlong
    exact exists_loop_and_path_of_card_le_length p hp
  · rintro ⟨r, γ, hγ, ⟨δ⟩⟩
    obtain ⟨α⟩ := hconn r
    refine Infinite.of_injective (fun k : ℕ ↦ α.comp ((pathPow γ k).comp δ)) fun k₁ k₂ hk ↦ ?_
    have hlen := congrArg Quiver.Path.length hk
    simp only [Quiver.Path.length_comp, length_pathPow] at hlen
    exact Nat.eq_of_mul_eq_mul_right hγ (by omega)

/-- A vertex `v` of `PathLanguageTree A` is *permutable* if its projected state `q(v)` in
`A.toRootedGraph` is the source of a double edge (Section 5.5). -/
def IsPermutableVertex {Q : Type u} {Alph : Type v} (A : PartialDFA Q Alph)
    (v : PathLanguageTree A) : Prop :=
  IsDoubleEdgeSource A.toRootedGraph (A.stateReached v.1 v.2)

theorem isPermutableVertex_def {Q : Type u} {Alph : Type v} (A : PartialDFA Q Alph)
    (v : PathLanguageTree A) :
    IsPermutableVertex A v ↔ IsDoubleEdgeSource A.toRootedGraph (A.stateReached v.1 v.2) :=
  Iff.rfl

/-- The admissible permutation group `Sym(q)` at a state `q` is nontrivial if and only if `q`
is the source of a double edge in `A.toRootedGraph`. -/
theorem nontrivial_admissiblePerm_iff_isDoubleEdgeSource {Q : Type u} {Alph : Type v}
    (A : PartialDFA Q Alph) (q : Q) :
    Nontrivial (AdmissiblePerm A q) ↔ IsDoubleEdgeSource A.toRootedGraph q := by
  classical
  rw [(admissiblePermMulEquivProd A q).toEquiv.nontrivial_congr,
    isDoubleEdgeSource_def A.toRootedGraph q]
  constructor
  · rintro ⟨f, g, hfg⟩
    obtain ⟨q', hq'⟩ := Function.ne_iff.mp hfg
    by_contra hno; push Not at hno
    have hsub : Subsingleton (TransitionLabels A q q') := ⟨fun e₁ e₂ ↦ by
      by_contra hne; exact hno q' e₁ e₂ hne⟩
    exact hq' (Equiv.ext fun _ ↦ Subsingleton.elim _ _)
  · rintro ⟨q', e₁, e₂, hne⟩
    let q₀ : Q := q'
    let t₁ : TransitionLabels A q q₀ := e₁
    let t₂ : TransitionLabels A q q₀ := e₂
    let σ : Equiv.Perm (TransitionLabels A q q₀) := Equiv.swap t₁ t₂
    have hσ : σ ≠ 1 := fun h ↦ hne.symm <| by
      have h1 : σ t₁ = (1 : Equiv.Perm (TransitionLabels A q q₀)) t₁ :=
        congrArg (fun τ : Equiv.Perm (TransitionLabels A q q₀) ↦ τ t₁) h
      have h1' : t₂ = t₁ := by simpa [σ] using h1
      exact h1'
    refine ⟨Function.update (1 : ∀ r, Equiv.Perm (TransitionLabels A q r)) q₀ σ, 1,
      fun h ↦ hσ ?_⟩
    simpa using congrFun h q₀

/-- A vertex `v` of `PathLanguageTree A` is permutable if and only if `AdmissiblePerm A q(v)`
is nontrivial. -/
theorem isPermutableVertex_iff_nontrivial_admissiblePerm {Q : Type u} {Alph : Type v}
    (A : PartialDFA Q Alph) (v : PathLanguageTree A) :
    IsPermutableVertex A v ↔ Nontrivial (AdmissiblePerm A (A.stateReached v.1 v.2)) :=
  (nontrivial_admissiblePerm_iff_isDoubleEdgeSource A (A.stateReached v.1 v.2)).symm

private def stateFiberEquivPath {Q : Type u} {Alph : Type v} (A : PartialDFA Q Alph) (q : Q) :
    { v : PathLanguageTree A // A.stateReached v.1 v.2 = q } ≃
      Quiver.Path A.toRootedGraph.root q := by
  let e := universalCoverEquivPathLanguageTree A
  have hproj : ∀ x : universalCover A.toRootedGraph,
      A.stateReached (e.obj x).1 (e.obj x).2 = x.1 := fun x ↦
    congrArg (fun ξ : universalCover A.toRootedGraph →rq A.toRootedGraph ↦ ξ.obj x)
      (pathLanguageTreeProj_comp_universalCoverEquivPathLanguageTree A)
  have hproj_symm : ∀ v : PathLanguageTree A,
      (e.symm.obj v).1 = A.stateReached v.1 v.2 := fun v ↦ by
    have h1 := hproj (e.symm.obj v); rw [e.apply_symm_apply] at h1; exact h1.symm
  exact
    { toFun := fun ⟨v, hv⟩ ↦ (e.symm.obj v).2.cast rfl ((hproj_symm v).trans hv)
      invFun := fun p ↦ ⟨e.obj ⟨q, p⟩, hproj ⟨q, p⟩⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        change e.obj ⟨q, (e.symm.obj v).2.cast rfl ((hproj_symm v).trans hv)⟩ = v
        rw [sigma_cast_eq (e.symm.obj v) ((hproj_symm v).trans hv), e.apply_symm_apply]
      right_inv := fun p ↦
        cast_snd_of_eq (e.symm_apply_apply (⟨q, p⟩ : universalCover A.toRootedGraph)) _ }

private theorem stateFiberEquivPath_heq {Q : Type u} {Alph : Type v} (A : PartialDFA Q Alph)
    {q₁ q₂ : Q} (hq : q₁ = q₂) (v : PathLanguageTree A)
    (h₁ : A.stateReached v.1 v.2 = q₁) (h₂ : A.stateReached v.1 v.2 = q₂) :
    stateFiberEquivPath A q₁ ⟨v, h₁⟩ ≍ stateFiberEquivPath A q₂ ⟨v, h₂⟩ := by subst hq; rfl

/-- For a geometrically minimal DFA `A`, `PathLanguageTree A` has infinitely many permutable
vertices if and only if `A.toRootedGraph` contains a recurrent double edge. -/
theorem infinite_permutableVertex_iff_hasRecurrentDoubleEdge {Q : Type u} {Alph : Type v}
    {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) :
    Infinite { v : PathLanguageTree A // IsPermutableVertex A v } ↔
      HasRecurrentDoubleEdge A.toRootedGraph := by
  let eSigma : { v : PathLanguageTree A // IsPermutableVertex A v } ≃
      Σ q : { q : A.toRootedGraph // IsDoubleEdgeSource A.toRootedGraph q },
        Quiver.Path A.toRootedGraph.root q.1 :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨⟨A.stateReached v.1 v.2, hv⟩, stateFiberEquivPath A _ ⟨v, rfl⟩⟩
      invFun := fun ⟨⟨q, hq⟩, p⟩ ↦
        ⟨((stateFiberEquivPath A q).symm p).1, by
          change IsDoubleEdgeSource A.toRootedGraph (A.stateReached _ _)
          rw [((stateFiberEquivPath A q).symm p).2]; exact hq⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by simp only [Equiv.symm_apply_apply])
      right_inv := fun ⟨⟨q, _⟩, p⟩ ↦ by
        let w := (stateFiberEquivPath A q).symm p
        refine Sigma.ext (Subtype.ext w.2) ?_
        exact (stateFiberEquivPath_heq A w.2 w.1 rfl w.2).trans
          (heq_of_eq ((stateFiberEquivPath A q).apply_symm_apply p)) }
  rw [eSigma.infinite_iff]
  have : Finite A.toRootedGraph := hA.isFiniteGraph.finite_vertices
  have : Finite { q : A.toRootedGraph // IsDoubleEdgeSource A.toRootedGraph q } := inferInstance
  constructor
  · intro hinf
    have hex : ∃ q : { q : A.toRootedGraph // IsDoubleEdgeSource A.toRootedGraph q },
        Infinite (Quiver.Path A.toRootedGraph.root q.1) := by
      by_contra hno; push Not at hno
      have : ∀ q : { q : A.toRootedGraph // IsDoubleEdgeSource A.toRootedGraph q },
          Finite (Quiver.Path A.toRootedGraph.root q.1) := hno
      exact not_finite (Σ q : { q : A.toRootedGraph // IsDoubleEdgeSource A.toRootedGraph q },
        Quiver.Path A.toRootedGraph.root q.1)
    obtain ⟨⟨q, q', e₁, e₂, hne⟩, hinfq⟩ := hex
    obtain ⟨r, γ, hγ, hreach⟩ :=
      (infinite_path_iff_exists_loop hA.isConnected hA.isFiniteGraph q).mp hinfq
    exact ⟨q, q', e₁, e₂, (isRecurrentDoubleEdge_iff A.toRootedGraph e₁ e₂).mpr
      ⟨hne, r, γ, hγ, hreach⟩⟩
  · rintro ⟨q, q', e₁, e₂, hrec⟩
    obtain ⟨hne, r, γ, hγ, hreach⟩ := (isRecurrentDoubleEdge_iff A.toRootedGraph e₁ e₂).mp hrec
    have hq : IsDoubleEdgeSource A.toRootedGraph q := ⟨q', e₁, e₂, hne⟩
    have : Infinite (Quiver.Path A.toRootedGraph.root q) :=
      (infinite_path_iff_exists_loop hA.isConnected hA.isFiniteGraph q).mpr ⟨r, γ, hγ, hreach⟩
    exact Infinite.of_injective
      (fun p : Quiver.Path A.toRootedGraph.root q ↦ (⟨⟨q, hq⟩, p⟩ :
        Σ q : { q : A.toRootedGraph // IsDoubleEdgeSource A.toRootedGraph q },
          Quiver.Path A.toRootedGraph.root q.1))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem finite_admissiblePerm {Q : Type u} {Alph : Type v} [Finite Alph]
    (A : PartialDFA Q Alph) (q : Q) : Finite (AdmissiblePerm A q) := by
  have : Finite (StateLabels A q) := Subtype.finite
  have : Fintype (StateLabels A q) := Fintype.ofFinite _
  have : Finite (Equiv.Perm (StateLabels A q)) := inferInstance
  exact Subtype.finite

/-- If `PathLanguageTree A` has only finitely many permutable vertices, then
`AdmissiblePortrait A` is finite. -/
theorem finite_admissiblePortrait_of_finite_permutableVertex {Q : Type u} {Alph : Type v}
    [Finite Alph] (A : PartialDFA Q Alph)
    (hfin : Finite { v : PathLanguageTree A // IsPermutableVertex A v }) :
    Finite (AdmissiblePortrait A) := by
  have := hfin
  have : ∀ v : { v : PathLanguageTree A // IsPermutableVertex A v },
      Finite (AdmissiblePerm A (A.stateReached v.1.1 v.1.2)) := fun _ ↦ finite_admissiblePerm A _
  let res : AdmissiblePortrait A →
      ∀ v : { v : PathLanguageTree A // IsPermutableVertex A v },
        AdmissiblePerm A (A.stateReached v.1.1 v.1.2) := fun σ v ↦ σ v.1
  refine Finite.of_injective res fun σ₁ σ₂ h ↦ funext fun v ↦ ?_
  by_cases hv : IsPermutableVertex A v
  · exact congrFun h ⟨v, hv⟩
  · exact (not_nontrivial_iff_subsingleton.mp
      (mt (isPermutableVertex_iff_nontrivial_admissiblePerm A v).mpr hv)).elim _ _

/-- If `PathLanguageTree A` has infinitely many permutable vertices, then `(ℕ → Bool)` embeds into
`AdmissiblePortrait A`, giving `Cardinal.continuum ≤ Cardinal.mk (AdmissiblePortrait A)`. -/
theorem continuum_le_mk_admissiblePortrait_of_infinite_permutableVertex {Q : Type u}
    {Alph : Type v} (A : PartialDFA Q Alph)
    (hinf : Infinite { v : PathLanguageTree A // IsPermutableVertex A v }) :
    Cardinal.continuum ≤ Cardinal.mk (AdmissiblePortrait A) := by
  classical
  have := hinf
  let emb : ℕ ↪ { v : PathLanguageTree A // IsPermutableVertex A v } := Infinite.natEmbedding _
  have hex : ∀ n : ℕ, ∃ π : AdmissiblePerm A (A.stateReached (emb n).1.1 (emb n).1.2), π ≠ 1 :=
    fun n ↦ by
      have : Nontrivial (AdmissiblePerm A (A.stateReached (emb n).1.1 (emb n).1.2)) :=
        (isPermutableVertex_iff_nontrivial_admissiblePerm A (emb n).1).mp (emb n).2
      exact exists_ne 1
  let π : ∀ n : ℕ, AdmissiblePerm A (A.stateReached (emb n).1.1 (emb n).1.2) :=
    fun n ↦ (hex n).choose
  let embedFun : (ℕ → Bool) → AdmissiblePortrait A := fun f v ↦
    if h : ∃ n : ℕ, (emb n).1 = v then
      if f h.choose then h.choose_spec ▸ π h.choose else 1
    else 1
  have hembed_at : ∀ (f : ℕ → Bool) (n : ℕ),
      embedFun f (emb n).1 = if f n then π n else 1 := fun f n ↦ by
    have hexn : ∃ m : ℕ, (emb m).1 = (emb n).1 := ⟨n, rfl⟩
    simp only [embedFun, hexn, ↓reduceDIte]
    have haux : ∀ m (hm : (emb m).1 = (emb n).1),
        (if f m = true then hm ▸ π m else 1) = (if f n = true then π n else 1) := by
      intro m hm; obtain rfl : m = n := emb.injective (Subtype.ext hm); rfl
    exact haux hexn.choose hexn.choose_spec
  have hinj : Function.Injective embedFun := fun f₁ f₂ hf ↦ funext fun n ↦ by
    have h1 := congrFun hf (emb n).1
    rw [hembed_at f₁ n, hembed_at f₂ n] at h1
    cases hf₁ : f₁ n <;> cases hf₂ : f₂ n <;> simp only [hf₁, hf₂, ↓reduceIte] at h1 ⊢
    · exact False.elim ((hex n).choose_spec h1.symm)
    · exact False.elim ((hex n).choose_spec h1)
  have hmk_le : Cardinal.mk (ULift.{v} (ℕ → Bool)) ≤ Cardinal.mk (AdmissiblePortrait A) :=
    Cardinal.mk_le_of_injective (f := fun x : ULift.{v} (ℕ → Bool) ↦ embedFun x.down)
      fun _ _ h ↦ ULift.ext (hinj h)
  have hbool : Cardinal.mk (ℕ → Bool) = Cardinal.continuum.{0} := by
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id,
      Cardinal.two_power_aleph0]
  simpa [Cardinal.mk_uLift, hbool, Cardinal.lift_continuum] using hmk_le

/-- If `PathLanguageTree A` has infinitely many permutable vertices, then `AdmissiblePortrait A`
is uncountable. -/
theorem not_countable_admissiblePortrait_of_infinite_permutableVertex {Q : Type u} {Alph : Type v}
    (A : PartialDFA Q Alph)
    (hinf : Infinite { v : PathLanguageTree A // IsPermutableVertex A v }) :
    ¬ Countable (AdmissiblePortrait A) := fun _ ↦
  not_lt_of_ge ((continuum_le_mk_admissiblePortrait_of_infinite_permutableVertex A hinf).trans
    Cardinal.mk_le_aleph0) Cardinal.aleph0_lt_continuum

/-- For any partial DFA `A` over a finite alphabet,
`Cardinal.mk (AdmissiblePortrait A) ≤ Cardinal.continuum`. -/
theorem mk_admissiblePortrait_le_continuum {Q : Type u} {Alph : Type v} [Finite Alph]
    (A : PartialDFA Q Alph) :
    Cardinal.mk (AdmissiblePortrait A) ≤ Cardinal.continuum := by
  classical
  have : Countable Alph := Finite.to_countable
  have : Countable (List Alph) := inferInstance
  have : Countable (PathLanguageTree A) := Subtype.countable
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat (PathLanguageTree A)
  have hκex : ∀ v : PathLanguageTree A,
      ∃ κ : AdmissiblePerm A (A.stateReached v.1 v.2) → ℕ, Function.Injective κ := fun v ↦ by
    have := finite_admissiblePerm A (A.stateReached v.1 v.2)
    exact Countable.exists_injective_nat _
  let κ : ∀ v : PathLanguageTree A, AdmissiblePerm A (A.stateReached v.1 v.2) → ℕ :=
    fun v ↦ (hκex v).choose
  let encode : AdmissiblePortrait A → ULift.{v} (ℕ → ℕ) := fun σ ↦
    ULift.up fun n ↦ if h : ∃ v : PathLanguageTree A, ι v = n then κ h.choose (σ h.choose) else 0
  have henc_inj : Function.Injective encode := fun σ₁ σ₂ h ↦ funext fun v ↦ by
    have hv := congrFun (congrArg ULift.down h) (ι v)
    have hexv : ∃ u : PathLanguageTree A, ι u = ι v := ⟨v, rfl⟩
    simp only [encode, hexv, ↓reduceDIte] at hv
    have haux : ∀ u (hu : ι u = ι v), κ u (σ₁ u) = κ u (σ₂ u) → σ₁ v = σ₂ v := fun u hu hκeq ↦ by
      obtain rfl := hι hu; exact (hκex u).choose_spec hκeq
    exact haux hexv.choose hexv.choose_spec hv
  have hnat : Cardinal.mk (ℕ → ℕ) = Cardinal.continuum.{0} := by
    simp only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.aleph0_power_aleph0]
  simpa [Cardinal.mk_uLift, hnat, Cardinal.lift_continuum] using
    Cardinal.mk_le_of_injective henc_inj

/-- If `PathLanguageTree A` over a finite alphabet has infinitely many permutable vertices, then
`Cardinal.mk (AdmissiblePortrait A) = Cardinal.continuum`. -/
theorem mk_admissiblePortrait_eq_continuum_of_infinite_permutableVertex {Q : Type u}
    {Alph : Type v} [Finite Alph] (A : PartialDFA Q Alph)
    (hinf : Infinite { v : PathLanguageTree A // IsPermutableVertex A v }) :
    Cardinal.mk (AdmissiblePortrait A) = Cardinal.continuum :=
  le_antisymm (mk_admissiblePortrait_le_continuum A)
    (continuum_le_mk_admissiblePortrait_of_infinite_permutableVertex A hinf)

/-! ### 3. Main Theorem and Corollaries (Sections 1.3 & 5.5) -/

/-- A rooted graph isomorphism `A ≃rq B` induces a group isomorphism
`RootedAut A ≃* RootedAut B` by conjugation. -/
def rootedAutMulEquivOfIso {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) : RootedAut A ≃* RootedAut B where
  toFun g := (e.comp g).comp e.symm
  invFun h := (e.symm.comp h).comp e
  left_inv g := by
    apply RootedIso.toRootedHom_injective
    simp only [RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom, RootedHom.comp_assoc]
    rw [← RootedHom.comp_assoc e.invRootedHom e.toRootedHom, e.left_inv, RootedHom.id_comp,
      RootedHom.comp_id]
  right_inv h := by
    apply RootedIso.toRootedHom_injective
    simp only [RootedIso.comp_toRootedHom, RootedIso.symm_toRootedHom, RootedHom.comp_assoc]
    rw [← RootedHom.comp_assoc e.toRootedHom e.invRootedHom, e.right_inv, RootedHom.id_comp,
      RootedHom.comp_id]
  map_mul' g f := by
    apply RootedIso.toRootedHom_injective
    simp only [RootedAut.mul_toRootedHom, RootedIso.comp_toRootedHom,
      RootedIso.symm_toRootedHom, RootedHom.comp_assoc]
    rw [← RootedHom.comp_assoc e.invRootedHom e.toRootedHom, e.left_inv, RootedHom.id_comp]

@[simp]
theorem rootedAutMulEquivOfIso_apply {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) (g : RootedAut A) :
    rootedAutMulEquivOfIso e g = (e.comp g).comp e.symm := by rfl

/-- Minimality of a rooted directed multigraph is preserved under rooted isomorphism. -/
private theorem isMinimalGraph_of_iso {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    (e : A ≃rq B) (hB : IsMinimalGraph B) : IsMinimalGraph A := by
  have hAconn : IsConnected A := isConnected_of_iso e.symm hB.isConnected
  obtain ⟨eB⟩ := hB.iso_minimalQuotient
  obtain ⟨φ, _⟩ := unique_tree_covering hB.isConnected (isTree_universalCover A) _
    (e.isCovering.comp (isCovering_universalCoverProj A hAconn))
  exact ⟨hAconn, isFiniteGraph_of_iso e.symm hB.isFiniteGraph,
    ⟨(e.trans eB).trans (minimalQuotientIsoOfIso φ).symm⟩⟩

/-- Introduction Corollary (Section 1.3) and Section 5.5 dichotomy for a geometrically minimal
DFA: `Aut(PathLanguageTree A)` is infinite if and only if `A.toRootedGraph` contains a recurrent
double edge. -/
theorem infinite_rootedAut_pathLanguageTree_iff {Q : Type u} {Alph : Type v} [Finite Alph]
    {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) :
    Infinite (RootedAut (PathLanguageTree A)) ↔ HasRecurrentDoubleEdge A.toRootedGraph := by
  rw [(portraitEquivAdmissible hA).infinite_iff,
    ← infinite_permutableVertex_iff_hasRecurrentDoubleEdge hA]
  refine ⟨fun hinf ↦ by
    by_contra hnot
    have := finite_admissiblePortrait_of_finite_permutableVertex A (not_infinite_iff_finite.mp hnot)
    exact not_finite (AdmissiblePortrait A),
    fun hinf ↦ not_finite_iff_infinite.mp fun _ ↦
      not_countable_admissiblePortrait_of_infinite_permutableVertex A hinf Finite.to_countable⟩

/-- Introduction Corollary (Section 1.3): for a geometrically minimal DFA `A` over a finite
alphabet, `Aut(PathLanguageTree A)` is uncountable if and only if `A.toRootedGraph` contains a
recurrent double edge. -/
theorem uncountable_rootedAut_pathLanguageTree_iff {Q : Type u} {Alph : Type v} [Finite Alph]
    {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) :
    ¬ Countable (RootedAut (PathLanguageTree A)) ↔ HasRecurrentDoubleEdge A.toRootedGraph := by
  rw [(portraitEquivAdmissible hA).countable_iff,
    ← infinite_permutableVertex_iff_hasRecurrentDoubleEdge hA]
  refine ⟨fun hnc ↦ by
    by_contra hnot
    have := finite_admissiblePortrait_of_finite_permutableVertex A (not_infinite_iff_finite.mp hnot)
    exact hnc Finite.to_countable,
    not_countable_admissiblePortrait_of_infinite_permutableVertex A⟩

/-- For a geometrically minimal DFA `A` over a finite alphabet, `Aut(PathLanguageTree A)` is
either finite or has the cardinality of the continuum. -/
theorem card_rootedAut_pathLanguageTree_finite_or_continuum {Q : Type u} {Alph : Type v}
    [Finite Alph] {A : PartialDFA Q Alph} (hA : IsGeometricallyMinimal A) :
    Finite (RootedAut (PathLanguageTree A)) ∨
      Cardinal.mk (RootedAut (PathLanguageTree A)) = Cardinal.continuum := by
  by_cases h : HasRecurrentDoubleEdge A.toRootedGraph
  · right
    rw [Cardinal.mk_congr (portraitEquivAdmissible hA)]
    exact mk_admissiblePortrait_eq_continuum_of_infinite_permutableVertex A
      ((infinite_permutableVertex_iff_hasRecurrentDoubleEdge hA).mpr h)
  · exact Or.inl (not_infinite_iff_finite.mp (mt (infinite_rootedAut_pathLanguageTree_iff hA).mp h))

/-- Helper realizing any self-similar tree `T` as the path language tree of a geometrically
minimal partial DFA `A` over the finite edge alphabet `Quiver.Total (minimalQuotient T)`. -/
private theorem exists_geomMinimalDFA_of_isSelfSimilarTree {T : RootedGraph.{u, v}}
    (hT : IsSelfSimilarTree T) :
    ∃ (A : PartialDFA (minimalQuotient T) (Quiver.Total (minimalQuotient T))),
      Finite (Quiver.Total (minimalQuotient T)) ∧
      IsGeometricallyMinimal A ∧
      Nonempty (A.toRootedGraph ≃rq minimalQuotient T) ∧
      Nonempty (T ≃rq PathLanguageTree A) := by
  let M := minimalQuotient T
  have hM : IsMinimalGraph M := isMinimalGraph_minimalQuotient hT
  let ℓ := canonicalLabelling M
  have hℓ : IsAdmissibleLabelling M ℓ := isAdmissibleLabelling_canonicalLabelling M
  let A := PartialDFA.ofAdmissibleLabelling M ℓ
  let eM : A.toRootedGraph ≃rq M := PartialDFA.toRootedGraph_ofAdmissibleLabelling M ℓ hℓ
  have hA : IsGeometricallyMinimal A := isMinimalGraph_of_iso eM hM
  obtain ⟨φ, _⟩ := unique_tree_covering hA.isConnected hT.isTree _
    (eM.symm.isCovering.comp (isCovering_minimalQuotientProj T))
  exact ⟨A, hM.isFiniteGraph.finite_edges, hA, ⟨eM⟩,
    ⟨φ.trans (universalCoverEquivPathLanguageTree A)⟩⟩

/-- Main Theorem of Section 5.5: for any self-similar tree `T`, the following four conditions are
equivalent:
1. some covering quotient of `T` contains a recurrent double edge;
2. the Myhill–Nerode graph `minimalQuotient T` contains a recurrent double edge;
3. `RootedAut T` is infinite;
4. `RootedAut T` is uncountable. -/
theorem aut_size_tfae {T : RootedGraph.{u, v}} (hT : IsSelfSimilarTree T) :
    List.TFAE [
      ∃ (A : RootedGraph.{u, max u v}) (p : T →rq A), IsCovering p ∧ HasRecurrentDoubleEdge A,
      HasRecurrentDoubleEdge (minimalQuotient T),
      Infinite (RootedAut T),
      ¬ Countable (RootedAut T) ] := by
  obtain ⟨A, hfinE, hA, ⟨eM⟩, ⟨ψ⟩⟩ := exists_geomMinimalDFA_of_isSelfSimilarTree hT
  have := hfinE
  have heqAut : RootedAut T ≃ RootedAut (PathLanguageTree A) := (rootedAutMulEquivOfIso ψ).toEquiv
  tfae_have 1 → 2 := fun ⟨_, _, hp, hB⟩ ↦
    hasRecurrentDoubleEdge_minimalQuotient_of_covering hT hp hB
  tfae_have 2 → 1 := fun h ↦
    ⟨minimalQuotient T, minimalQuotientProj T, isCovering_minimalQuotientProj T, h⟩
  tfae_have 2 → 4 := fun h ↦ by
    rw [heqAut.countable_iff, uncountable_rootedAut_pathLanguageTree_iff hA]
    exact (hasRecurrentDoubleEdge_iff_of_iso eM).mpr h
  tfae_have 4 → 3 := fun hnc ↦ not_finite_iff_infinite.mp fun _ ↦ hnc Finite.to_countable
  tfae_have 3 → 2 := fun hinf ↦ by
    rw [heqAut.infinite_iff, infinite_rootedAut_pathLanguageTree_iff hA] at hinf
    exact (hasRecurrentDoubleEdge_iff_of_iso eM).mp hinf
  tfae_finish

/-- Corollary of Section 5.5: the automorphism group of a self-similar tree `T` is either finite
or has the cardinality of the continuum. -/
theorem card_rootedAut_finite_or_continuum {T : RootedGraph.{u, v}} (hT : IsSelfSimilarTree T) :
    Finite (RootedAut T) ∨ Cardinal.mk (RootedAut T) = Cardinal.continuum := by
  obtain ⟨A, hfinE, hA, _, ⟨ψ⟩⟩ := exists_geomMinimalDFA_of_isSelfSimilarTree hT
  have := hfinE
  have heqAut : RootedAut T ≃ RootedAut (PathLanguageTree A) := (rootedAutMulEquivOfIso ψ).toEquiv
  rcases card_rootedAut_pathLanguageTree_finite_or_continuum hA with hfin | hcard
  · exact Or.inl (Finite.of_equiv _ heqAut.symm)
  · exact Or.inr ((Cardinal.mk_congr heqAut).trans hcard)

/-! ### 4. Concrete Non-Vacuity Witnesses (Continuum & Finite Nontrivial Cases) -/

/-- The `twoStateDFA` from `Portraits.lean` contains a recurrent double edge: two distinct edges
`0, 1` from `false` to `true` lying on the 2-cycle `false → true → false`. -/
theorem hasRecurrentDoubleEdge_twoStateDFA :
    HasRecurrentDoubleEdge twoStateDFA.toRootedGraph := by
  let e₀ : @Quiver.Hom twoStateDFA.toRootedGraph twoStateDFA.toRootedGraph.quiver false true :=
    ⟨0, rfl⟩
  let e₁ : @Quiver.Hom twoStateDFA.toRootedGraph twoStateDFA.toRootedGraph.quiver false true :=
    ⟨1, rfl⟩
  let eBack : @Quiver.Hom twoStateDFA.toRootedGraph twoStateDFA.toRootedGraph.quiver true false :=
    ⟨0, rfl⟩
  let γ : @Quiver.Path twoStateDFA.toRootedGraph twoStateDFA.toRootedGraph.quiver false false :=
    (Quiver.Path.nil.cons e₀).cons eBack
  refine ⟨false, true, e₀, e₁,
    (isRecurrentDoubleEdge_iff twoStateDFA.toRootedGraph e₀ e₁).mpr ?_⟩
  exact ⟨(fun h ↦ by cases congrArg Subtype.val h), false, γ,
    Nat.zero_lt_succ _, ⟨Quiver.Path.nil⟩⟩

/-- Concrete continuum witness: `RootedAut (PathLanguageTree twoStateDFA)` is infinite. -/
theorem infinite_rootedAut_twoStateDFA :
    Infinite (RootedAut (PathLanguageTree twoStateDFA)) :=
  (infinite_rootedAut_pathLanguageTree_iff isGeometricallyMinimal_twoStateDFA).mpr
    hasRecurrentDoubleEdge_twoStateDFA

/-- Concrete continuum witness: `RootedAut (PathLanguageTree twoStateDFA)` has the exact
cardinality of the continuum. -/
theorem card_rootedAut_twoStateDFA :
    Cardinal.mk (RootedAut (PathLanguageTree twoStateDFA)) = Cardinal.continuum := by
  rcases card_rootedAut_pathLanguageTree_finite_or_continuum
      isGeometricallyMinimal_twoStateDFA with hfin | hcard
  · exact False.elim (not_finite_iff_infinite.mpr infinite_rootedAut_twoStateDFA hfin)
  · exact hcard

/-- A 2-state partial DFA with a non-recurrent double edge at `false` (`0, 1 : false → true`)
and a single self-loop `0 : true → true`, whose path language tree has a finite, nontrivial
automorphism group of order `2`. -/
def finiteTwoStateDFA : PartialDFA Bool (Fin 2) where
  start := false
  step
    | false, _ => some true
    | true, 0 => some true
    | true, 1 => none

/-- `finiteTwoStateDFA` is reduced: `false` is the start state and `true` is reached via `[0]`. -/
theorem isReduced_finiteTwoStateDFA : finiteTwoStateDFA.IsReduced
  | false => ⟨[], rfl⟩
  | true => ⟨[0], rfl⟩

/-- `finiteTwoStateDFA` is geometrically minimal: `false` has out-degree `2` while `true` has
out-degree `1`. -/
theorem isGeometricallyMinimal_finiteTwoStateDFA :
    IsGeometricallyMinimal finiteTwoStateDFA := by
  have hconn := finiteTwoStateDFA.isConnected_toRootedGraph_iff_isReduced.mpr
    isReduced_finiteTwoStateDFA
  refine (isMinimalGraph_iff_nerodeRel_implies_proj_eq hconn
    (isFiniteGraph_partialDFA finiteTwoStateDFA)).mpr fun u v ⟨φ⟩ ↦ ?_
  have hcard : Nat.card (Quiver.Star u.1) = Nat.card (Quiver.Star v.1) :=
    (Nat.card_congr (universalCoverStarEquiv _ u)).symm.trans
      ((Nat.card_congr (starEquivOfInducedSubgraphIso φ)).trans
        (Nat.card_congr (universalCoverStarEquiv _ v)))
  have hfalse : Nat.card (Quiver.Star (U := finiteTwoStateDFA.toRootedGraph) false) = 2 := by
    let e : Quiver.Star (U := finiteTwoStateDFA.toRootedGraph) false ≃ Fin 2 :=
      ⟨fun s ↦ s.2.1, fun a ↦ ⟨true, ⟨a, rfl⟩⟩,
        fun ⟨q', a, ha⟩ ↦ by obtain rfl : true = q' := Option.some.inj ha; rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have htrue : Nat.card (Quiver.Star (U := finiteTwoStateDFA.toRootedGraph) true) = 1 := by
    let e : Quiver.Star (U := finiteTwoStateDFA.toRootedGraph) true ≃ Unit :=
      ⟨fun _ ↦ (), fun () ↦ ⟨true, ⟨0, rfl⟩⟩,
        (fun ⟨q', a, ha⟩ ↦ by
          fin_cases a
          · obtain rfl : true = q' := Option.some.inj ha; rfl
          · cases ha),
        fun () ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]
  cases hu : u.1 <;> cases hv : v.1 <;>
    simp only [universalCoverProj_obj, hu, hv] at hcard ⊢ <;>
    first | rfl | (rw [hfalse, htrue] at hcard; cases hcard)

private theorem finiteTwoStateDFA_edge_target {x y : finiteTwoStateDFA.toRootedGraph}
    (e : x ⟶ y) : y = true := by
  rcases e with ⟨a, ha⟩
  cases x <;> fin_cases a <;> first | exact (Option.some.inj ha).symm | cases ha

private theorem finiteTwoStateDFA_path_target_of_pos {x y : finiteTwoStateDFA.toRootedGraph}
    (p : Quiver.Path x y) (hp : 0 < p.length) : y = true := by
  cases p with | nil => simp at hp | cons _ e => exact finiteTwoStateDFA_edge_target e

/-- `finiteTwoStateDFA.toRootedGraph` has no recurrent double edge: every nontrivial loop is
based at `true`, from which `false` (the unique double-edge source) is unreachable. -/
theorem not_hasRecurrentDoubleEdge_finiteTwoStateDFA :
    ¬ HasRecurrentDoubleEdge finiteTwoStateDFA.toRootedGraph := by
  rintro ⟨q, q', e₁, e₂, hrec⟩
  obtain ⟨hne, r, γ, hγ, ⟨δ⟩⟩ :=
    (isRecurrentDoubleEdge_iff finiteTwoStateDFA.toRootedGraph e₁ e₂).mp hrec
  have hr : r = true := finiteTwoStateDFA_path_target_of_pos γ hγ
  have hq : q = false := by
    cases q with
    | false => rfl
    | true =>
      exfalso; rcases e₁ with ⟨a₁, ha₁⟩; rcases e₂ with ⟨a₂, ha₂⟩
      fin_cases a₁ <;> fin_cases a₂
      · exact hne rfl
      · cases ha₂
      · cases ha₁
      · cases ha₁
  subst hr hq
  cases δ with | cons _ e => exact Bool.false_ne_true (finiteTwoStateDFA_edge_target e)

/-- Concrete finite witness: `RootedAut (PathLanguageTree finiteTwoStateDFA)` is finite. -/
theorem finite_rootedAut_finiteTwoStateDFA :
    Finite (RootedAut (PathLanguageTree finiteTwoStateDFA)) :=
  not_infinite_iff_finite.mp <|
    mt (infinite_rootedAut_pathLanguageTree_iff isGeometricallyMinimal_finiteTwoStateDFA).mp
      not_hasRecurrentDoubleEdge_finiteTwoStateDFA

/-- Concrete finite nontrivial witness: `RootedAut (PathLanguageTree finiteTwoStateDFA)` has
exact cardinality `2` (hence is finite and nontrivial). -/
theorem natCard_rootedAut_finiteTwoStateDFA :
    Nat.card (RootedAut (PathLanguageTree finiteTwoStateDFA)) = 2 := by
  classical
  have hstate : ∀ v : PathLanguageTree finiteTwoStateDFA,
      v ≠ (PathLanguageTree finiteTwoStateDFA).root →
        finiteTwoStateDFA.stateReached v.1 v.2 = true := by
    rintro ⟨w, hw⟩ hne
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons a t =>
      have h1 : finiteTwoStateDFA.eval? false (a :: t) = finiteTwoStateDFA.eval? true t := rfl
      have hreach : ∀ (u : List (Fin 2)), (finiteTwoStateDFA.eval? true u).isSome →
          finiteTwoStateDFA.eval? true u = some true := fun u ↦ by
        induction u with
        | nil => intro _; rfl
        | cons b u ih =>
          intro hu; fin_cases b
          · exact ih hu
          · cases hu
      have hw' : (finiteTwoStateDFA.eval? true t).isSome = true := by
        have : (finiteTwoStateDFA.eval? false (a :: t)).isSome = true := hw
        rwa [h1] at this
      exact finiteTwoStateDFA.stateReached_eq_of_eval? (h1.trans (hreach t hw'))
  have htrueSub : Subsingleton (AdmissiblePerm finiteTwoStateDFA true) := by
    refine not_nontrivial_iff_subsingleton.mp ?_
    rw [nontrivial_admissiblePerm_iff_isDoubleEdgeSource,
      isDoubleEdgeSource_def finiteTwoStateDFA.toRootedGraph true]
    rintro ⟨_, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hne⟩
    fin_cases a₁ <;> fin_cases a₂
    · exact hne rfl
    · cases ha₂
    · cases ha₁
    · cases ha₁
  let eRoot : AdmissiblePortrait finiteTwoStateDFA ≃ AdmissiblePerm finiteTwoStateDFA false :=
    { toFun := fun σ ↦ σ (PathLanguageTree finiteTwoStateDFA).root
      invFun := fun π v ↦
        if h : v = (PathLanguageTree finiteTwoStateDFA).root then h ▸ π
        else (hstate v h).symm ▸ (1 : AdmissiblePerm finiteTwoStateDFA true)
      left_inv := fun σ ↦ funext fun v ↦ by
        by_cases h : v = (PathLanguageTree finiteTwoStateDFA).root
        · subst h; simp only [↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          have hsub : Subsingleton (AdmissiblePerm finiteTwoStateDFA
              (finiteTwoStateDFA.stateReached v.1 v.2)) := by rw [hstate v h]; exact htrueSub
          exact hsub.elim _ _
      right_inv := fun _ ↦ by simp only [↓reduceDIte] }
  let ePerm : AdmissiblePerm finiteTwoStateDFA false ≃ Equiv.Perm (Fin 2) :=
    { toFun := fun π ↦
        { toFun := fun a ↦ (π.1 ⟨a, rfl⟩).1
          invFun := fun a ↦ (π.1.symm ⟨a, rfl⟩).1
          left_inv := fun a ↦ congrArg Subtype.val (π.1.symm_apply_apply ⟨a, rfl⟩)
          right_inv := fun a ↦ congrArg Subtype.val (π.1.apply_symm_apply ⟨a, rfl⟩) }
      invFun := fun τ ↦
        ⟨{ toFun := fun a ↦ ⟨τ a.1, rfl⟩
           invFun := fun a ↦ ⟨τ.symm a.1, rfl⟩
           left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (τ.symm_apply_apply a)
           right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (τ.apply_symm_apply a) },
         fun _ ↦ rfl⟩
      left_inv := fun _ ↦ by ext ⟨_, _⟩; rfl
      right_inv := fun _ ↦ by ext _; rfl }
  have eTotal : RootedAut (PathLanguageTree finiteTwoStateDFA) ≃ Equiv.Perm (Fin 2) :=
    ((portraitEquivAdmissible isGeometricallyMinimal_finiteTwoStateDFA).trans eRoot).trans ePerm
  rw [Nat.card_congr eTotal, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

/-- Concrete finite nontrivial witness: `RootedAut (PathLanguageTree finiteTwoStateDFA)` is
nontrivial (as well as finite). -/
theorem nontrivial_rootedAut_finiteTwoStateDFA :
    Nontrivial (RootedAut (PathLanguageTree finiteTwoStateDFA)) := by
  have := finite_rootedAut_finiteTwoStateDFA
  exact Finite.one_lt_card_iff_nontrivial.mp (by rw [natCard_rootedAut_finiteTwoStateDFA]; omega)

end Papers.arxiv_2312_03334
