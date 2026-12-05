module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.CoherentMVAlgebras

/-!
# Section 6.1: Symbolic and Algebraic Probabilistic Unification Problems

Formalizes Section 6.1 of Flaminio and Ugolini (*Encoding de Finetti's coherence within
Łukasiewicz logic and MV-algebras*, `arXiv:2303.06963`):
- Symbolic probabilistic unification problems (`SymbProbUnifProblem`), probabilistic substitutions
  (`ProbSubst`), symbolic unifiers (`SymbProbUnifier`), the generality preorder `⊑`, and the
  associated poset (`SymbUnifPoset`).
- Algebraic probabilistic unification problems (`AlgProbUnifProblem`), nonemptiness of coherent
  sets (`eventsCoherentSetCube_nonempty`), characterization of trivial one-point problem algebras
  (`AlgProbUnifProblem.subsingleton_algebra_iff_problemSet_eq_empty`), iterated quotient
  realization (`AlgProbUnifProblem.iteratedQuotientEquiv`), realization of every finitely presented
  MV-algebra (`exists_algProbUnifProblem_of_isFinitelyPresentedMV`), algebraic unifiers
  (`AlgProbUnifier`), the generality preorder `⪯`, and the poset (`AlgUnifPoset`).

## Main declarations

- `Papers.arxiv_2303_06963.SymbProbUnifProblem`, `Papers.arxiv_2303_06963.ProbSubst`
- `Papers.arxiv_2303_06963.SymbProbUnifier`, `Papers.arxiv_2303_06963.SymbUnifPoset`
- `Papers.arxiv_2303_06963.AlgProbUnifProblem`,
  `Papers.arxiv_2303_06963.AlgProbUnifProblem.algebra`
- `Papers.arxiv_2303_06963.eventsCoherentSetCube_nonempty`
- `Papers.arxiv_2303_06963.AlgProbUnifProblem.problemSet_eq_empty_iff`
- `Papers.arxiv_2303_06963.AlgProbUnifProblem.subsingleton_algebra_iff_problemSet_eq_empty`
- `Papers.arxiv_2303_06963.exists_algProbUnifProblem_of_isFinitelyPresentedMV`
- `Papers.arxiv_2303_06963.AlgProbUnifier`, `Papers.arxiv_2303_06963.AlgUnifPoset`

## Source correspondence

- Definition 6.1 (, `main.tex:1024-1030`) and
  (`main.tex:1026-1028`) — `SymbProbUnifProblem`
- Symbolic unifiers and generality preorder (,
  , `main.tex:1032-1044`) — `ProbSubst`, `SymbProbUnifier`,
  `SymbProbUnifier.MoreGeneral`, `SymbProbUnifier.moreGeneral_iff_forall_modalForm`
- Lemma 6.2 (`main.tex:1045-1070`) — `instPreorderSymbProbUnifier`
- Definition 6.3 (`main.tex:1072-1074`) — `SymbUnifPoset`
- Definition 6.4 (`main.tex:1097-1102`) — `AlgProbUnifProblem`, `AlgProbUnifProblem.algebra`,
  `AlgProbUnifProblem.isFinitelyPresented`, `eventsCoherentSetCube_map_var_finRange`,
  `exists_algProbUnifProblem_of_isFinitelyPresentedMV`, `AlgProbUnifier`
- Remark 6.5 (`main.tex:1104-1106`) — `eventsCoherentSetCube_nonempty`,
  `AlgProbUnifProblem.problemSet_eq_empty_iff`,
  `AlgProbUnifProblem.subsingleton_algebra_iff_problemSet_eq_empty`
- Definition 6.6 (, `main.tex:1108-1113`) — `AlgProbUnifier.MoreGeneral`,
  `instPreorderAlgProbUnifier`, `AlgUnifPoset`
- Iterated quotient presentation (`main.tex:1154-1158`) —
  `AlgProbUnifProblem.iteratedQuotientEquiv`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section TermAndLiftHelpers

/-- Associativity of `MVTerm.bind`. -/
theorem mvTerm_bind_bind {U V W : Type*} (t : MVTerm U) (σ : U → MVTerm V)
    (τ : V → MVTerm W) : (t.bind σ).bind τ = t.bind fun x ↦ (σ x).bind τ := by
  induction t with
  | var _ | zero => rfl
  | neg _ ih => rw [MVTerm.bind_neg, MVTerm.bind_neg, MVTerm.bind_neg, ih]
  | add _ _ ih1 ih2 => rw [MVTerm.bind_add, MVTerm.bind_add, MVTerm.bind_add, ih1, ih2]

/-- Identity law for `MVTerm.bind` at `MVTerm.var`. -/
theorem mvTerm_bind_var_id {V : Type*} (t : MVTerm V) : t.bind MVTerm.var = t := by
  induction t with
  | var _ | zero => rfl
  | neg _ ih => rw [MVTerm.bind_neg, ih]
  | add _ _ ih1 ih2 => rw [MVTerm.bind_add, ih1, ih2]

/-- Interaction between `FreeMVAlgebra.mk` and term substitution `MVTerm.bind`. -/
theorem freeMV_mk_bind {V W : Type*} (t : MVTerm V) (σ : V → MVTerm W) :
    MVAlgebra.FreeMVAlgebra.mk (t.bind σ) = t.eval fun i ↦ MVAlgebra.FreeMVAlgebra.mk (σ i) := by
  induction t with
  | var _ | zero => rfl
  | neg _ ih => rw [MVTerm.bind_neg, MVAlgebra.FreeMVAlgebra.mk_neg, MVTerm.eval_neg, ih]
  | add _ _ ih1 ih2 =>
    rw [MVTerm.bind_add, MVAlgebra.FreeMVAlgebra.mk_add, MVTerm.eval_add, ih1, ih2]

/-- Canonical `MVEquiv A (ULift.{u} A)` built from `ULift.mvHomUp` and `ULift.mvHomDown`. -/
def mvEquivULift.{u, v} (A : Type v) [MVAlgebra A] : MVEquiv A (ULift.{u} A) where
  toFun := ULift.mvHomUp.{u} A
  invFun := ULift.mvHomDown.{u} A
  left_inv _ := rfl
  right_inv _ := rfl
  map_mvZero' := (ULift.mvHomUp.{u} A).map_mvZero
  map_mvNeg' := (ULift.mvHomUp.{u} A).map_mvNeg
  map_mvAdd' := (ULift.mvHomUp.{u} A).map_mvAdd

@[simp] theorem mvEquivULift_apply.{u, v} (A : Type v) [MVAlgebra A] (x : A) :
    mvEquivULift.{u} A x = ULift.up x := rfl

@[simp] theorem mvEquivULift_symm_apply.{u, v} (A : Type v) [MVAlgebra A] (x : ULift.{u} A) :
    (mvEquivULift.{u} A).symm x = x.down := rfl

private lemma idxOf_get_fin {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : Fin l.length) (hmem : l.get i ∈ l) :
    (⟨l.idxOf (l.get i), List.idxOf_lt_length_iff.mpr hmem⟩ : Fin l.length) = i := by
  refine Fin.ext ?_
  dsimp only
  rw [List.get_eq_getElem]
  exact hnd.idxOf_getElem i.1 i.2

/-- Roundtrip `translateBulletFin es (t.map es.get) = t` for duplicate-free event lists `es`. -/
theorem translateBulletFin_map_get {es : List EventForm} (hnd : es.Nodup)
    (t : MVTerm (Fin es.length)) :
    translateBulletFin es (t.map es.get) = t := by
  induction t with
  | var i =>
    have hmem : es.get i ∈ es := List.get_mem _ _
    have hp : (MVTerm.var i).map es.get = P (es.get i) := rfl
    rw [hp, translateBulletFin_p hmem]
    exact congrArg MVTerm.var (idxOf_get_fin hnd i hmem)
  | zero => rfl
  | neg _ ih => rw [MVTerm.map_neg, translateBulletFin_neg, ih]
  | add _ _ ih1 ih2 => rw [MVTerm.map_add, translateBulletFin_add, ih1, ih2]

/-- Every modal event occurring in `t.map es.get` belongs to `es`. -/
theorem modalEvents_map_get_subset (es : List EventForm) (t : MVTerm (Fin es.length)) :
    ∀ φ ∈ modalEvents (t.map es.get), φ ∈ es := by
  induction t with
  | var i =>
    intro φ hφ
    have hmem : (MVTerm.var i).map es.get = P (es.get i) := rfl
    rw [hmem, modalEvents_p, Finset.mem_singleton] at hφ
    exact hφ ▸ List.get_mem _ _
  | zero =>
    intro φ hφ
    rw [MVTerm.map_zero, modalEvents_zero] at hφ
    exact False.elim (Finset.notMem_empty _ hφ)
  | neg _ ih =>
    intro φ hφ
    rw [MVTerm.map_neg, modalEvents_neg] at hφ
    exact ih φ hφ
  | add _ _ ih1 ih2 =>
    intro φ hφ
    rw [MVTerm.map_add, modalEvents_add, Finset.mem_union] at hφ
    exact hφ.elim (ih1 φ) (ih2 φ)

end TermAndLiftHelpers

section SymbolicProblems

/-- A symbolic probabilistic unification problem for `FP(Ł, Ł)`: a duplicate-free event context
`events` and finitely many modal identities `eqs` whose occurring atomic events belong to `events`.
-/
structure SymbProbUnifProblem where
  /-- Common finite duplicate-free list of inner events `ℰ = [φ₁, ..., φ_k]`. -/
  events : List EventForm
  /-- Duplicate-freeness of `events`. -/
  nodup : events.Nodup
  /-- Finite list of modal identities `t_i[P(φ)] = u_i[P(φ)]`. -/
  eqs : List (ModalForm × ModalForm)
  /-- All atomic modal events appearing in `eqs` belong to `events`. -/
  events_sub : ∀ p ∈ eqs, (∀ φ ∈ modalEvents p.1, φ ∈ events) ∧
    (∀ φ ∈ modalEvents p.2, φ ∈ events)

@[ext] theorem SymbProbUnifProblem.ext {I₁ I₂ : SymbProbUnifProblem}
    (he : I₁.events = I₂.events) (hq : I₁.eqs = I₂.eqs) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only [mk.injEq]; exact ⟨he, hq⟩

/-- A probabilistic substitution from event context `src` into target event context `dst`: an
outer map `EventForm → ModalForm` landing in modal formulas over `dst` and preserving `⊢_FP`
equivalences over `src`. -/
structure ProbSubst (src dst : List EventForm) where
  /-- Underlying substitution `φ ↦ σ(P(φ))` on `EventForm`. -/
  toFun : EventForm → ModalForm
  /-- Images of events in `src` only involve atomic events in `dst`. -/
  mapsTo : ∀ φ ∈ src, ∀ ψ ∈ modalEvents (toFun φ), ψ ∈ dst
  /-- Preservation of `⊢_FP`-equivalence over `src`. -/
  isProbSubst : IsProbSubstitution src.toFinset toFun

/-- Identity probabilistic substitution `P : EventForm → ModalForm` on `es`. -/
def ProbSubst.id (es : List EventForm) : ProbSubst es es where
  toFun := P
  mapsTo φ hφ ψ hψ := by
    rw [modalEvents_p, Finset.mem_singleton] at hψ
    exact hψ ▸ hφ
  isProbSubst := isProbSubstitution_id es.toFinset

@[simp] theorem ProbSubst.id_toFun (es : List EventForm) : (ProbSubst.id es).toFun = P := rfl

/-- Composition `δ ∘ τ` of probabilistic substitutions `τ : ProbSubst es gs` and
`δ : ProbSubst gs hs`. -/
def ProbSubst.comp {es gs hs : List EventForm} (δ : ProbSubst gs hs) (τ : ProbSubst es gs) :
    ProbSubst es hs where
  toFun := fun φ ↦ outerSubst δ.toFun (τ.toFun φ)
  mapsTo φ hφ ψ hψ := by
    have hsub : modalEvents (outerSubst δ.toFun (τ.toFun φ)) ⊆ hs.toFinset :=
      modalEvents_outerSubst_subset (fun γ hγ χ hχ ↦
        List.mem_toFinset.mpr (δ.mapsTo γ (List.mem_toFinset.mp hγ) χ hχ))
        (fun χ hχ ↦ List.mem_toFinset.mpr (τ.mapsTo φ hφ χ hχ))
    exact List.mem_toFinset.mp (hsub hψ)
  isProbSubst := isProbSubstitution_comp τ.isProbSubst δ.isProbSubst fun γ hγ χ hχ ↦
    List.mem_toFinset.mpr (τ.mapsTo γ (List.mem_toFinset.mp hγ) χ hχ)

@[simp] theorem ProbSubst.comp_toFun {es gs hs : List EventForm} (δ : ProbSubst gs hs)
    (τ : ProbSubst es gs) : (δ.comp τ).toFun = fun φ ↦ outerSubst δ.toFun (τ.toFun φ) := rfl

/-- A symbolic probabilistic unifier for `I : SymbProbUnifProblem`: a duplicate-free target event
context `target` and a probabilistic substitution `subst` unifying every equation of `I` in
`FP(Ł, Ł)`. -/
structure SymbProbUnifier (I : SymbProbUnifProblem) where
  /-- Target duplicate-free event list `σ(ℰ)`. -/
  target : List EventForm
  /-- Duplicate-freeness of `target`. -/
  targetNodup : target.Nodup
  /-- Underlying probabilistic substitution `I.events → target`. -/
  subst : ProbSubst I.events target
  /-- Verification condition `⊢_FP σ(t_i) ↔ σ(u_i)` for all `(t_i, u_i) ∈ I.eqs`. -/
  unifies : ∀ p ∈ I.eqs,
    FP.Provable (MVTerm.equiv (outerSubst subst.toFun p.1) (outerSubst subst.toFun p.2))

/-- Generality preorder `σ ⊑ τ` (`τ` is more general than `σ`) on symbolic probabilistic unifiers
for `I`. -/
def SymbProbUnifier.MoreGeneral {I : SymbProbUnifProblem} (σ τ : SymbProbUnifier I) : Prop :=
  ∃ δ : ProbSubst τ.target σ.target,
    ∀ φ ∈ I.events,
      FP.Provable (MVTerm.equiv (σ.subst.toFun φ) (outerSubst δ.toFun (τ.subst.toFun φ)))

/-- Definitional unfolding of `SymbProbUnifier.MoreGeneral`. -/
theorem SymbProbUnifier.moreGeneral_def {I : SymbProbUnifProblem} (σ τ : SymbProbUnifier I) :
    σ.MoreGeneral τ = (∃ δ : ProbSubst τ.target σ.target,
      ∀ φ ∈ I.events,
        FP.Provable (MVTerm.equiv (σ.subst.toFun φ) (outerSubst δ.toFun (τ.subst.toFun φ)))) :=
  rfl

private lemma fp_isTheorem_equiv_outerSubst {E : List EventForm}
    {σ₁ σ₂ : EventForm → ModalForm} (Φ : ModalForm) (hΦ : ∀ φ ∈ modalEvents Φ, φ ∈ E)
    (heq : ∀ φ ∈ E, FP.Provable (MVTerm.equiv (σ₁ φ) (σ₂ φ))) :
    FP.Provable (MVTerm.equiv (outerSubst σ₁ Φ) (outerSubst σ₂ Φ)) := by
  induction Φ with
  | var φ =>
    exact heq φ (hΦ φ (by rw [← P_def, modalEvents_p]; exact Finset.mem_singleton_self _))
  | zero => exact FP.derivable_equiv_refl .zero
  | neg _ ih =>
    exact FP.derivable_equiv_neg (ih fun φ hφ ↦ hΦ φ (by simpa [modalEvents_neg] using hφ))
  | add _ _ ih1 ih2 =>
    exact FP.derivable_equiv_add
      (ih1 fun φ hφ ↦ hΦ φ (by simp [modalEvents_add, hφ]))
      (ih2 fun φ hφ ↦ hΦ φ (by simp [modalEvents_add, hφ]))

/-- Equivalence of `σ ⊑ τ` with termwise provable equivalence `⊢_FP σ(Φ) ↔ (δ ∘ τ)(Φ)` across all
modal formulas `Φ` over `I.events`. -/
theorem SymbProbUnifier.moreGeneral_iff_forall_modalForm {I : SymbProbUnifProblem}
    {σ τ : SymbProbUnifier I} :
    σ.MoreGeneral τ ↔ ∃ δ : ProbSubst τ.target σ.target,
      ∀ Φ : ModalForm, (∀ φ ∈ modalEvents Φ, φ ∈ I.events) →
        FP.Provable (MVTerm.equiv (outerSubst σ.subst.toFun Φ)
          (outerSubst (fun φ ↦ outerSubst δ.toFun (τ.subst.toFun φ)) Φ)) := by
  refine ⟨fun ⟨δ, hδ⟩ ↦ ⟨δ, fun Φ hΦ ↦ fp_isTheorem_equiv_outerSubst Φ hΦ hδ⟩,
    fun ⟨δ, hΦ⟩ ↦ ⟨δ, fun φ hmem ↦ ?_⟩⟩
  simpa only [outerSubst_p] using hΦ (P φ) fun ψ hψ ↦ by
    rw [modalEvents_p, Finset.mem_singleton] at hψ; exact hψ ▸ hmem

/-- Preorder structure on symbolic probabilistic unifiers ordered by generality. -/
instance instPreorderSymbProbUnifier (I : SymbProbUnifProblem) : Preorder (SymbProbUnifier I) where
  le := SymbProbUnifier.MoreGeneral
  le_refl σ := by
    refine ⟨ProbSubst.id σ.target, fun φ _ ↦ ?_⟩
    rw [ProbSubst.id_toFun, outerSubst_id]
    exact FP.derivable_equiv_refl (σ.subst.toFun φ)
  le_trans σ τ ρ := fun ⟨δ₁, h₁⟩ ⟨δ₂, h₂⟩ ↦ by
    refine ⟨δ₁.comp δ₂, fun φ hφ ↦ ?_⟩
    have hτ : modalEvents (τ.subst.toFun φ) ⊆ τ.target.toFinset := fun ψ hψ ↦
      List.mem_toFinset.mpr (τ.subst.mapsTo φ hφ ψ hψ)
    have hδ₂ρ : modalEvents (outerSubst δ₂.toFun (ρ.subst.toFun φ)) ⊆ τ.target.toFinset :=
      modalEvents_outerSubst_subset
        (fun γ hγ χ hχ ↦ List.mem_toFinset.mpr (δ₂.mapsTo γ (List.mem_toFinset.mp hγ) χ hχ))
        (fun χ hχ ↦ List.mem_toFinset.mpr (ρ.subst.mapsTo φ hφ χ hχ))
    have hstep := δ₁.isProbSubst (τ.subst.toFun φ) (outerSubst δ₂.toFun (ρ.subst.toFun φ))
      hτ hδ₂ρ (h₂ φ hφ)
    rw [outerSubst_comp] at hstep
    exact FP.derivable_equiv_trans (h₁ φ hφ) hstep

/-- Poset `(U_I, ⊑)` of equivalence classes of equally general symbolic unifiers. -/
abbrev SymbUnifPoset (I : SymbProbUnifProblem) : Type :=
  Antisymmetrization (SymbProbUnifier I) (· ≤ ·)

/-- Order-isomorphism between `SymbUnifPoset` for equal problems. -/
def symbUnifPosetCongr {I₁ I₂ : SymbProbUnifProblem} (h : I₁ = I₂) :
    SymbUnifPoset I₁ ≃o SymbUnifPoset I₂ :=
  h ▸ OrderIso.refl _

end SymbolicProblems

section AlgebraicProblems

/-- An algebraic probabilistic unification problem `F(ℰ, 𝒫) = Free(ℰ) / (𝒞_ℰ ∩ 𝒫_𝒫)`: determined
by a finite duplicate-free event list `events` and a finite list `pres` of MV-algebra identities in
`Fin events.length`. -/
structure AlgProbUnifProblem where
  /-- Duplicate-free list of inner events `ℰ`. -/
  events : List EventForm
  /-- Duplicate-freeness of `events`. -/
  nodup : events.Nodup
  /-- Finite presentation `𝒫` of identities over variables `p_{φ₁}, ..., p_{φ_k}`. -/
  pres : List (MVTerm (Fin events.length) × MVTerm (Fin events.length))

/-- Conjunction term `⋀_{(t,u) ∈ F.pres} (t ↔ u)` cutting out `𝒫_𝒫`. -/
def AlgProbUnifProblem.presTerm (F : AlgProbUnifProblem) : MVTerm (Fin F.events.length) :=
  MVTerm.conjList (F.pres.map fun p ↦ MVTerm.equiv p.1 p.2)

/-- Definitional unfolding of `AlgProbUnifProblem.presTerm`. -/
theorem AlgProbUnifProblem.presTerm_def (F : AlgProbUnifProblem) :
    F.presTerm = MVTerm.conjList (F.pres.map fun p ↦ MVTerm.equiv p.1 p.2) := rfl

/-- Rational polyhedron `𝒫_𝒫 ⊆ [0, 1]^{|ℰ|}` defined by the presentation `F.pres`. -/
noncomputable def AlgProbUnifProblem.presPolyhedron (F : AlgProbUnifProblem) :
    Set (Fin F.events.length → unitInterval) :=
  F.presTerm.oneset

/-- Definitional unfolding of `AlgProbUnifProblem.presPolyhedron`. -/
theorem AlgProbUnifProblem.presPolyhedron_def (F : AlgProbUnifProblem) :
    F.presPolyhedron = F.presTerm.oneset := rfl

/-- Rational polyhedron `𝒞_ℰ ∩ 𝒫_𝒫` defining the finitely presented MV-algebra `F(ℰ, 𝒫)`. -/
noncomputable def AlgProbUnifProblem.problemSet (F : AlgProbUnifProblem) :
    Set (Fin F.events.length → unitInterval) :=
  eventsCoherentSetCube F.events ∩ F.presPolyhedron

/-- Definitional unfolding of `AlgProbUnifProblem.problemSet`. -/
theorem AlgProbUnifProblem.problemSet_def (F : AlgProbUnifProblem) :
    F.problemSet = eventsCoherentSetCube F.events ∩ F.presPolyhedron := rfl

/-- The finitely presented MV-algebra `F(ℰ, 𝒫) = Free(ℰ) / (𝒞_ℰ ∩ 𝒫_𝒫)`. -/
noncomputable abbrev AlgProbUnifProblem.algebra (F : AlgProbUnifProblem) : Type :=
  freeQuotient F.events.length F.problemSet

/-- `F.presPolyhedron` is a rational polyhedron in `[0, 1]^{|F.events|}`. -/
theorem AlgProbUnifProblem.isRationalPolyhedronCube_presPolyhedron (F : AlgProbUnifProblem) :
    McNaughton.IsRationalPolyhedronCube F.events.length F.presPolyhedron :=
  F.presTerm.isRationalPolyhedronCube_oneset

/-- `F.problemSet` is a rational polyhedron in `[0, 1]^{|F.events|}`. -/
theorem AlgProbUnifProblem.isRationalPolyhedronCube_problemSet (F : AlgProbUnifProblem) :
    McNaughton.IsRationalPolyhedronCube F.events.length F.problemSet :=
  (isRationalPolyhedronCube_eventsCoherentSetCube F.events).inter
    F.isRationalPolyhedronCube_presPolyhedron

/-- Every problem algebra `F.algebra` is a finitely presented MV-algebra. -/
theorem AlgProbUnifProblem.isFinitelyPresented (F : AlgProbUnifProblem) :
    IsFinitelyPresentedMV F.algebra :=
  ⟨F.events.length, F.problemSet, F.isRationalPolyhedronCube_problemSet, ⟨MVEquiv.refl _⟩⟩

/-- Every coherent set `eventsCoherentSetCube es` is nonempty. -/
theorem eventsCoherentSetCube_nonempty (es : List EventForm) :
    (eventsCoherentSetCube es).Nonempty := by
  obtain ⟨_, p, hp, _⟩ := isRationalPolytopeCube_coherentSetCube (eventsTuple es)
  exact ⟨p, hp⟩

/-- Voidness of `F.problemSet = eventsCoherentSetCube F.events ∩ F.presPolyhedron` splits into
either an inconsistent Łukasiewicz presentation (`F.presPolyhedron = ∅`) or a consistent
presentation disjoint from `eventsCoherentSetCube F.events`. -/
theorem AlgProbUnifProblem.problemSet_eq_empty_iff (F : AlgProbUnifProblem) :
    F.problemSet = ∅ ↔ F.presPolyhedron = ∅ ∨
      (F.presPolyhedron.Nonempty ∧
        Disjoint (eventsCoherentSetCube F.events) F.presPolyhedron) := by
  rw [AlgProbUnifProblem.problemSet_def, ← Set.disjoint_iff_inter_eq_empty]
  constructor
  · intro hdisj
    rcases F.presPolyhedron.eq_empty_or_nonempty with hemp | hne
    · exact Or.inl hemp
    · exact Or.inr ⟨hne, hdisj⟩
  · rintro (hemp | ⟨_, hdisj⟩)
    · rw [hemp]; exact disjoint_bot_right
    · exact hdisj

/-- The algebra `F.algebra` of an algebraic probabilistic unification problem is trivial (a
one-point subsingleton MV-algebra) if and only if `F.problemSet = ∅`. -/
theorem AlgProbUnifProblem.subsingleton_algebra_iff_problemSet_eq_empty (F : AlgProbUnifProblem) :
    Subsingleton F.algebra ↔ F.problemSet = ∅ := by
  constructor
  · intro hsub
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hq : (MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk MVAlgebra.mvZero =
        MVAlgebra.mvOne := Subsingleton.elim _ _
    have hmem : (MVAlgebra.mvZero : MVAlgebra.FreeMVAlgebra (Fin F.events.length)) ∈
        MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet :=
      ((MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk_eq_one_iff).mp hq
    have hx1 := (MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff.mp hmem) hx
    rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, MVAlgebra.FreeMVAlgebra.evalCube_def,
      MVAlgebra.FreeMVAlgebra.eval_def, MVHom.map_mvZero] at hx1
    have hc := congrArg Subtype.val hx1
    rw [coe_mvZero_icc, coe_mvOne_icc] at hc
    exact zero_ne_one hc
  · intro hemp
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    induction q₁ using MVAlgebra.Filter.quotient_induction_on with | _ f₁ =>
    induction q₂ using MVAlgebra.Filter.quotient_induction_on with | _ f₂ =>
    rw [MVAlgebra.Filter.quotientMk_eq_iff, hemp, MVAlgebra.FreeMVAlgebra.polyFilter_empty]
    exact ⟨MVAlgebra.Filter.mem_top _, MVAlgebra.Filter.mem_top _⟩

private lemma filter_span_presPairs {V : Type*} (l : List (MVTerm V × MVTerm V)) :
    MVAlgebra.Filter.span
        (⋃ p ∈ ({p : MVTerm V × MVTerm V | p ∈ l} : Set (MVTerm V × MVTerm V)),
          {MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk p.1) (MVAlgebra.FreeMVAlgebra.mk p.2),
            MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk p.2) (MVAlgebra.FreeMVAlgebra.mk p.1)}) =
      MVAlgebra.Filter.principal
        (MVAlgebra.FreeMVAlgebra.mk (MVTerm.conjList (l.map fun p ↦ MVTerm.equiv p.1 p.2))) := by
  induction l with
  | nil =>
    simp only [List.not_mem_nil, Set.ofPred_false, Set.mem_empty_iff_false, Set.iUnion_of_empty,
      Set.iUnion_empty, MVAlgebra.Filter.span_empty, List.map_nil, MVTerm.conjList_nil]
    change _ = MVAlgebra.Filter.principal (MVAlgebra.mvOne : MVAlgebra.FreeMVAlgebra V)
    rw [MVAlgebra.Filter.principal_mvOne]
  | cons a t ih =>
    let x₁ : MVAlgebra.FreeMVAlgebra V :=
      MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk a.1) (MVAlgebra.FreeMVAlgebra.mk a.2)
    let x₂ : MVAlgebra.FreeMVAlgebra V :=
      MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk a.2) (MVAlgebra.FreeMVAlgebra.mk a.1)
    let S₁ : Set (MVAlgebra.FreeMVAlgebra V) := {x₁, x₂}
    let S₂ : Set (MVAlgebra.FreeMVAlgebra V) :=
      ⋃ p ∈ ({p : MVTerm V × MVTerm V | p ∈ t} : Set (MVTerm V × MVTerm V)),
        {MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk p.1) (MVAlgebra.FreeMVAlgebra.mk p.2),
          MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk p.2) (MVAlgebra.FreeMVAlgebra.mk p.1)}
    have hunion : (⋃ p ∈ ({p : MVTerm V × MVTerm V | p ∈ a :: t} :
        Set (MVTerm V × MVTerm V)),
          {MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk p.1) (MVAlgebra.FreeMVAlgebra.mk p.2),
            MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk p.2)
              (MVAlgebra.FreeMVAlgebra.mk p.1)}) = S₁ ∪ S₂ := by
      ext z
      simp only [S₁, S₂, x₁, x₂, Set.mem_iUnion, Set.mem_ofPred_eq, List.mem_cons, exists_prop,
        Set.mem_union]
      constructor
      · rintro ⟨p, hmem, hz⟩
        rcases hmem with rfl | hp
        · exact Or.inl hz
        · exact Or.inr ⟨p, hp, hz⟩
      · rintro (hz | ⟨p, hp, hz⟩)
        · exact ⟨a, Or.inl rfl, hz⟩
        · exact ⟨p, Or.inr hp, hz⟩
    have hs1 : MVAlgebra.Filter.span S₁ = MVAlgebra.Filter.principal
        (MVAlgebra.FreeMVAlgebra.mk (MVTerm.equiv a.1 a.2)) := by
      have hpair : S₁ = ({x₁} : Set _) ∪ ({x₂} : Set _) := by
        ext z; simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
      rw [hpair, MVAlgebra.Filter.span_union, MVAlgebra.Filter.span_singleton,
        MVAlgebra.Filter.span_singleton, MVAlgebra.Filter.principal_sup_eq_mvMul]
      rfl
    rw [hunion, MVAlgebra.Filter.span_union, hs1, ih, MVAlgebra.Filter.principal_sup,
      List.map_cons, MVTerm.conjList_cons]
    rfl

/-- Set of pairs `(mk t_i, mk u_i)` generating the presentation congruence of `F`. -/
def AlgProbUnifProblem.presFreePairs (F : AlgProbUnifProblem) :
    Set (MVAlgebra.FreeMVAlgebra (Fin F.events.length) ×
      MVAlgebra.FreeMVAlgebra (Fin F.events.length)) :=
  (fun p : MVTerm (Fin F.events.length) × MVTerm (Fin F.events.length) ↦
    (MVAlgebra.FreeMVAlgebra.mk p.1, MVAlgebra.FreeMVAlgebra.mk p.2)) '' {p | p ∈ F.pres}

/-- The congruence generated by `F.presFreePairs` in `Free(ℰ)` corresponds to `polyFilter 𝒫_𝒫`. -/
theorem AlgProbUnifProblem.span_presFreePairs (F : AlgProbUnifProblem) :
    MVCongruence.span F.presFreePairs =
      (MVAlgebra.FreeMVAlgebra.polyFilter F.presPolyhedron).toCongruence := by
  apply MVCongruence.orderIsoFilter.injective
  rw [MVCongruence.orderIsoFilter_apply, MVCongruence.orderIsoFilter_apply,
    MVCongruence.toFilter_span, MVAlgebra.Filter.toFilter_toCongruence,
    AlgProbUnifProblem.presPolyhedron_def, MVTerm.oneset_def,
    MVAlgebra.FreeMVAlgebra.polyFilter_principal_eq_of_oneset
      (f := MVAlgebra.FreeMVAlgebra.mk F.presTerm) rfl]
  have himg : (⋃ q ∈ F.presFreePairs, {MVAlgebra.mvImp q.1 q.2, MVAlgebra.mvImp q.2 q.1}) =
      (⋃ p ∈ ({p : MVTerm (Fin F.events.length) × MVTerm (Fin F.events.length) |
          p ∈ F.pres} : Set _),
        {MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk p.1) (MVAlgebra.FreeMVAlgebra.mk p.2),
          MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk p.2) (MVAlgebra.FreeMVAlgebra.mk p.1)}) := by
    ext z; simp only [AlgProbUnifProblem.presFreePairs, Set.mem_iUnion, Set.mem_image,
      Set.mem_ofPred_eq, Prod.exists, exists_prop]
    constructor
    · rintro ⟨_, _, ⟨t, u, htu, hmk⟩, hz⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
      exact ⟨t, u, htu, hz⟩
    · rintro ⟨t, u, htu, hz⟩
      exact ⟨_, _, ⟨t, u, htu, rfl⟩, hz⟩
  rw [himg, filter_span_presPairs]; rfl

/-- Iterated quotient realization of `F(ℰ, 𝒫)` as the quotient of `Free(ℰ) / 𝒞_ℰ` by the
congruence generated by the images of `F.presFreePairs`. -/
noncomputable def AlgProbUnifProblem.iteratedQuotientEquiv (F : AlgProbUnifProblem) :
    MVEquiv F.algebra
      (MVCongruence.span
        ((fun p : MVAlgebra.FreeMVAlgebra (Fin F.events.length) ×
            MVAlgebra.FreeMVAlgebra (Fin F.events.length) ↦
          ((MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube F.events)).quotientMk p.1,
            (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube F.events)).quotientMk p.2))
          '' F.presFreePairs)).toFilter.Quotient :=
  (propFOIntersection (isRationalPolyhedronCube_eventsCoherentSetCube F.events)
    F.isRationalPolyhedronCube_presPolyhedron F.span_presFreePairs).symm

/-- The coherent set of distinct propositional variables `[.var 0, ..., .var (k - 1)]` is the full
unit cube `[0, 1]^k`. -/
theorem eventsCoherentSetCube_map_var_finRange (k : ℕ) :
    eventsCoherentSetCube ((List.finRange k).map fun i : Fin k ↦ MVTerm.var i.1) = Set.univ := by
  let es : List EventForm := (List.finRange k).map fun i : Fin k ↦ MVTerm.var i.1
  have hlen : es.length = k := by simp [es]
  ext β; simp only [Set.mem_univ, iff_true, eventsCoherentSetCube_def, mem_coherentSetCube_iff]
  let v : Fin (eventsVars es).length → unitInterval := fun j ↦
    if hj : (eventsVars es).get j < es.length then β ⟨(eventsVars es).get j, hj⟩
    else MVAlgebra.mvZero
  refine subset_convexHull ℝ _ ⟨v, funext fun i ↦ ?_⟩
  have hi : es.get i = MVTerm.var i.1 := by simp [es]
  have hmem : (i.1 : ℕ) ∈ eventsVars es := mem_eventsVars.mpr
    ⟨MVTerm.var i.1, List.mem_map.mpr ⟨Fin.cast hlen i, List.mem_finRange _, rfl⟩,
      mem_eventVars_var _⟩
  have hv_var : eventsTuple es i = MVAlgebra.FreeMVAlgebra.var ⟨(eventsVars es).idxOf i.1,
      List.idxOf_lt_length_iff.mpr hmem⟩ := by
    change (es.get i).eval (varInFree (eventsVars es)) = _
    rw [hi, MVTerm.eval_var]
    change (if h : i.1 ∈ eventsVars es then _ else _) = _
    simp only [hmem, ↓reduceDIte]
  change ((MVAlgebra.FreeMVAlgebra.evalCube (eventsTuple es i) v : unitInterval) : ℝ) = (β i : ℝ)
  rw [hv_var, MVAlgebra.FreeMVAlgebra.evalCube_var]
  have hget : (eventsVars es).get ⟨(eventsVars es).idxOf i.1, List.idxOf_lt_length_iff.mpr hmem⟩ =
      i.1 := by
    simp only [List.get_eq_getElem, List.getElem_idxOf]
  have hlt : (eventsVars es).get ⟨(eventsVars es).idxOf i.1,
      List.idxOf_lt_length_iff.mpr hmem⟩ < es.length := lt_of_eq_of_lt hget i.2
  dsimp only [v]
  simp only [hlt, ↓reduceDIte]
  congr 2
  exact Fin.ext hget

/-- Every finitely presented MV-algebra `A` is isomorphic to `F.algebra` for an algebraic
probabilistic unification problem `F`. -/
theorem exists_algProbUnifProblem_of_isFinitelyPresentedMV {A : Type*} [MVAlgebra A]
    (hA : IsFinitelyPresentedMV A) :
    ∃ F : AlgProbUnifProblem, Nonempty (MVEquiv A F.algebra) := by
  obtain ⟨k, P, hP, ⟨e⟩⟩ := hA
  obtain ⟨χ, hχ⟩ := McNaughton.exists_term_oneset_eq_of_isRationalPolyhedronCube hP
  let es : List EventForm := (List.finRange k).map fun i : Fin k ↦ MVTerm.var i.1
  have hlen : es.length = k := by simp [es]
  have hnd : es.Nodup := (List.nodup_finRange k).map fun _ _ h ↦ Fin.ext (MVTerm.var.inj h)
  let F : AlgProbUnifProblem :=
    { events := es
      nodup := hnd
      pres := [(χ.map (Fin.cast hlen.symm), .one)] }
  have hset : F.problemSet =
      (fun β : Fin es.length → unitInterval ↦ β ∘ Fin.cast hlen.symm) ⁻¹' P := by
    have hco : eventsCoherentSetCube es = Set.univ := eventsCoherentSetCube_map_var_finRange k
    change eventsCoherentSetCube es ∩ F.presPolyhedron = _
    rw [hco, Set.univ_inter]
    ext β
    simp only [AlgProbUnifProblem.presPolyhedron_def, AlgProbUnifProblem.presTerm_def, F,
      List.map_cons, List.map_nil, MVTerm.conjList_cons, MVTerm.conjList_nil,
      MVTerm.mem_oneset_iff, MVTerm.eval_inf, MVTerm.eval_one, MVAlgebra.mvInf_eq_mvMul_mvImp,
      MVAlgebra.mvImp_one, MVAlgebra.mvMul_one, MVTerm.eval_equiv_eq_one_iff, MVTerm.eval_map,
      Set.mem_preimage]
    rw [← hχ, MVTerm.mem_oneset_iff]
  let z : McNaughton.ZHomeomorph P F.problemSet :=
    { toZMap := ⟨fun j ↦ McNaughton.McNaughtonFun.proj (Fin.cast hlen j)⟩
      invZMap := ⟨fun i ↦ McNaughton.McNaughtonFun.proj (Fin.cast hlen.symm i)⟩
      mapsTo := fun x hx ↦ by
        rw [hset]; change (fun i ↦ x (Fin.cast hlen (Fin.cast hlen.symm i))) ∈ P
        simpa [Function.comp_def] using hx
      invMapsTo := fun y hy ↦ by rw [hset] at hy; exact hy
      left_inv := fun x _ ↦ funext fun i ↦ by simp
      right_inv := fun y _ ↦ funext fun j ↦ by simp }
  exact ⟨F, ⟨e.trans (MVAlgebra.FreeMVAlgebra.polyQuotientMVEquivOfZHomeomorph z)⟩⟩

/-- An algebraic probabilistic unifier for `F`: a homomorphism `F.algebra → C` into a coherent
MV-algebra `C : Type u`. -/
structure AlgProbUnifier.{u} (F : AlgProbUnifProblem) where
  /-- Carrier type `C` of the coherent MV-algebra. -/
  codomain : Type u
  /-- MV-algebra structure on `codomain`. -/
  instMV : MVAlgebra codomain
  /-- Witness that `codomain` is a coherent MV-algebra. -/
  coherent : @IsCoherentMV codomain instMV
  /-- MV-homomorphism `F(ℰ, 𝒫) → C`. -/
  hom : @MVHom F.algebra codomain _ instMV

/-- Generality preorder `u₁ ⪯ u₂` (`u₂` is more general than `u₁`): there exists an MV-homomorphism
`p : u₂.codomain → u₁.codomain` with `p ∘ u₂.hom = u₁.hom`. -/
def AlgProbUnifier.MoreGeneral.{u} {F : AlgProbUnifProblem} (u₁ u₂ : AlgProbUnifier.{u} F) : Prop :=
  let _ := u₁.instMV
  let _ := u₂.instMV
  ∃ p : MVHom u₂.codomain u₁.codomain, p.comp u₂.hom = u₁.hom

/-- Definitional unfolding of `AlgProbUnifier.MoreGeneral`. -/
theorem AlgProbUnifier.moreGeneral_def.{u} {F : AlgProbUnifProblem}
    (u₁ u₂ : AlgProbUnifier.{u} F) :
    u₁.MoreGeneral u₂ =
      (let _ := u₁.instMV
       let _ := u₂.instMV
       ∃ p : MVHom u₂.codomain u₁.codomain, p.comp u₂.hom = u₁.hom) :=
  rfl

/-- Preorder structure on algebraic probabilistic unifiers ordered by generality. -/
instance instPreorderAlgProbUnifier.{u} (F : AlgProbUnifProblem) :
    Preorder (AlgProbUnifier.{u} F) where
  le := AlgProbUnifier.MoreGeneral
  le_refl u := by
    let _ := u.instMV
    exact ⟨MVHom.id u.codomain, MVHom.id_comp u.hom⟩
  le_trans u₁ u₂ u₃ := by
    let _ := u₁.instMV; let _ := u₂.instMV; let _ := u₃.instMV
    rintro ⟨p₁₂, h₁₂⟩ ⟨p₂₃, h₂₃⟩
    exact ⟨p₁₂.comp p₂₃, by rw [MVHom.comp_assoc, h₂₃, h₁₂]⟩

/-- Poset `(U_{F(ℰ, 𝒫)}, ⪯)` of equivalence classes of equally general algebraic unifiers. -/
abbrev AlgUnifPoset.{u} (F : AlgProbUnifProblem) : Type (u + 1) :=
  Antisymmetrization (AlgProbUnifier.{u} F) (· ≤ ·)

/-- Order-isomorphism between `AlgUnifPoset` for equal problems. -/
def algUnifPosetCongr.{u} {F₁ F₂ : AlgProbUnifProblem} (h : F₁ = F₂) :
    AlgUnifPoset.{u} F₁ ≃o AlgUnifPoset.{u} F₂ :=
  h ▸ OrderIso.refl _

end AlgebraicProblems

end Papers.arxiv_2303_06963
