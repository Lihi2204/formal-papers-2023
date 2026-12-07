module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v2), https://arxiv.org/abs/2310.08374v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.Doctrine
public import PaperLib.ModelTheory.Semantics.Lindenbaum.Basic
public import PaperLib.ModelTheory.Semantics.Lindenbaum.Quantifiers
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Equivalence
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.ModelTheory.Term.Substitution

/-!
# Syntactic Category of Contexts and Lindenbaum–Tarski Doctrine

This module formalizes Examples 2.3(b), 2.6(b), and 2.10(b) of Francesca Guffanti,
"Rich doctrines and Henkin's Theorem" (`arXiv:2310.08374v2`), constructing the syntactic
category of contexts $\mathbb{C}\mathrm{tx}_{\mathcal{L}}$ and the Lindenbaum–Tarski
doctrine $\mathtt{LT}^{\mathcal{L}}_{\mathcal{T}} :
\mathbb{C}\mathrm{tx}_{\mathcal{L}}^{\mathrm{op}} \to \mathrm{Pos}$ for an arbitrary
one-sorted first-order language `L : FirstOrder.Language.{u, v}` and theory `T : L.Theory`.

## Main declarations

- `CtxCat`: the category of contexts $\mathbb{C}\mathrm{tx}_{\mathcal{L}}$, whose objects are
  context arities `n : ℕ` (representing finite lists of `n` distinct variables `Fin n`) and whose
  morphisms `⟨n⟩ ⟶ ⟨m⟩` are `m`-tuples of terms `Fin m → L.Term (Fin n)`, equipped with
  `Category`, `HasTerminal`, `HasBinaryProducts`, and `HasFiniteProducts` instances and
  canonical product/terminal isomorphisms (`ctxTerminalIso`, `ctxProdIso`).
- `syntacticDoctrine`: the Lindenbaum–Tarski doctrine
  $\mathtt{LT}^{\mathcal{L}}_{\mathcal{T}}$ over `CtxCat L` with fibers
  `T.Lindenbaum (Fin X.arity)` and reindexing given by simultaneous term substitution.
- Structural instances on `syntacticDoctrine L T`: `IsPrimary` (Example 2.6(b)), `HasBot`,
  `IsBounded`, `HasFiniteJoins`, `IsImplicative`, `IsHeyting`, `IsBoolean`, `IsElementary`
  (Example 2.10(b), with fibered equality $\bigwedge_{i : \mathrm{Fin}\,n} (x_i = x_i')$),
  `IsExistential`, and `IsUniversal`.
- `syntacticDoctrine_nontrivial_fibers_iff`: all fibers of `syntacticDoctrine L T` are
  non-trivial if and only if `T.IsSatisfiable`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite FirstOrder FirstOrder.Language

universe u v w

/-! ### Category of contexts `CtxCat L` -/

/-- An object of the syntactic category of contexts $\mathbb{C}\mathrm{tx}_{\mathcal{L}}$,
representing a finite list of `arity` distinct variables `Fin arity`. -/
@[ext]
structure CtxCat (L : Language.{u, v}) : Type where
  /-- The number of free variables in the context. -/
  arity : ℕ

namespace CtxCat

variable {L : Language.{u, v}}

/-- Category structure on `CtxCat L`, where morphisms `⟨n⟩ ⟶ ⟨m⟩` are `m`-tuples of terms
in context `Fin n`. -/
instance instCategory (L : Language.{u, v}) : Category.{u} (CtxCat L) where
  Hom A B := Fin B.arity → L.Term (Fin A.arity)
  id A i := Term.var i
  comp f g k := (g k).subst f
  id_comp f := by
    funext k
    exact Term.subst_var (f k)
  comp_id f := rfl
  assoc f g h := by
    funext k
    exact (Term.subst_subst (h k) g f).symm

/-- Extensionality for morphisms in `CtxCat L`. -/
@[ext]
theorem hom_ext {A B : CtxCat L} {f g : A ⟶ B} (h : ∀ k : Fin B.arity, f k = g k) :
    f = g :=
  funext h

/-- Evaluation of the identity morphism in `CtxCat L`. -/
@[simp] theorem id_apply (A : CtxCat L) (i : Fin A.arity) :
    (𝟙 A : A ⟶ A) i = Term.var i := rfl

/-- Evaluation of morphism composition in `CtxCat L`. -/
@[simp] theorem comp_apply {A B C : CtxCat L} (f : A ⟶ B) (g : B ⟶ C) (k : Fin C.arity) :
    (f ≫ g) k = (g k).subst f := rfl

/-- Evaluating a term `t : L.Term (Fin A.arity)` under a valuation `v : Fin A.arity → M`
after substituting a `CtxCat` morphism. -/
theorem realize_subst_hom {M : Type w} [L.Structure M] {A B : CtxCat L} (f : A ⟶ B)
    (t : L.Term (Fin B.arity)) (v : Fin A.arity → M) :
    (t.subst f).realize v = t.realize (fun k ↦ (f k).realize v) :=
  Term.realize_subst

/-- The empty context `⟨0⟩` is terminal in `CtxCat L`. -/
def isTerminalZero (L : Language.{u, v}) : IsTerminal (⟨0⟩ : CtxCat L) :=
  IsTerminal.ofUniqueHom (fun _ ↦ Fin.elim0) fun _ f ↦ by
    funext k
    exact Fin.elim0 k

/-- Terminal object instance on the syntactic context category `CtxCat L`. -/
instance instHasTerminal (L : Language.{u, v}) : HasTerminal (CtxCat L) :=
  (isTerminalZero L).hasTerminal

/-- Explicit binary product cone in `CtxCat L` with vertex `⟨A.arity + B.arity⟩`. -/
def binaryProductCone (A B : CtxCat L) : BinaryFan A B :=
  BinaryFan.mk (P := (⟨A.arity + B.arity⟩ : CtxCat L))
    (fun i ↦ Term.var (Fin.castAdd B.arity i))
    (fun j ↦ Term.var (Fin.natAdd A.arity j))

/-- The explicit binary product cone `⟨A.arity + B.arity⟩` is a limit cone in `CtxCat L`. -/
def binaryProductIsLimit (A B : CtxCat L) : IsLimit (binaryProductCone A B) :=
  BinaryFan.IsLimit.mk _
    (fun {T} f g ↦ Fin.addCases f g)
    (fun {T} f g ↦ by
      funext i
      change (Term.var (Fin.castAdd B.arity i)).subst (Fin.addCases f g) = f i
      simp [Term.subst, Fin.addCases_left])
    (fun {T} f g ↦ by
      funext j
      change (Term.var (Fin.natAdd A.arity j)).subst (Fin.addCases f g) = g j
      simp [Term.subst, Fin.addCases_right])
    (fun {T} f g m hm₁ hm₂ ↦ by
      dsimp only [binaryProductCone] at m hm₁ hm₂
      funext k
      have h1 : ∀ i : Fin A.arity,
          (Term.var (Fin.castAdd B.arity i)).subst m = f i := fun i ↦ congrFun hm₁ i
      have h2 : ∀ j : Fin B.arity,
          (Term.var (Fin.natAdd A.arity j)).subst m = g j := fun j ↦ congrFun hm₂ j
      change m k = Fin.addCases f g k
      induction k using Fin.addCases with
      | left i =>
        rw [Fin.addCases_left]
        simpa [Term.subst] using h1 i
      | right j =>
        rw [Fin.addCases_right]
        simpa [Term.subst] using h2 j)

/-- Binary products instance on the syntactic context category `CtxCat L`. -/
instance instHasBinaryProducts (L : Language.{u, v}) : HasBinaryProducts (CtxCat L) :=
  ⟨fun F ↦
    let A := F.obj ⟨WalkingPair.left⟩
    let B := F.obj ⟨WalkingPair.right⟩
    have : HasBinaryProduct A B := HasLimit.mk ⟨binaryProductCone A B, binaryProductIsLimit A B⟩
    hasLimit_of_iso (diagramIsoPair F).symm⟩

/-- Finite products instance on the syntactic context category `CtxCat L`. -/
instance instHasFiniteProducts (L : Language.{u, v}) : HasFiniteProducts (CtxCat L) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- Canonical isomorphism `(⊤_ (CtxCat L)) ≅ ⟨0⟩` in `CtxCat L`. -/
def ctxTerminalIso (L : Language.{u, v}) : (⊤_ (CtxCat L)) ≅ ⟨0⟩ :=
  terminalIsoIsTerminal (isTerminalZero L)

/-- Canonical isomorphism `(A ⨯ B) ≅ ⟨A.arity + B.arity⟩` in `CtxCat L`. -/
def ctxProdIso (A B : CtxCat L) : (A ⨯ B) ≅ ⟨A.arity + B.arity⟩ :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (binaryProductIsLimit A B)

/-- Left projection component of `(ctxProdIso A B).hom`. -/
@[simp] theorem ctxProdIso_hom_castAdd (A B : CtxCat L) (i : Fin A.arity) :
    (ctxProdIso A B).hom (Fin.castAdd B.arity i) = (prod.fst : A ⨯ B ⟶ A) i := by
  have h : (ctxProdIso A B).hom ≫ (binaryProductCone A B).fst = prod.fst :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (binaryProductIsLimit A B) ⟨WalkingPair.left⟩
  have hi := congrFun h i
  simpa [binaryProductCone, Term.subst] using hi

/-- Right projection component of `(ctxProdIso A B).hom`. -/
@[simp] theorem ctxProdIso_hom_natAdd (A B : CtxCat L) (j : Fin B.arity) :
    (ctxProdIso A B).hom (Fin.natAdd A.arity j) = (prod.snd : A ⨯ B ⟶ B) j := by
  have h : (ctxProdIso A B).hom ≫ (binaryProductCone A B).snd = prod.snd :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (binaryProductIsLimit A B) ⟨WalkingPair.right⟩
  have hj := congrFun h j
  simpa [binaryProductCone, Term.subst] using hj

/-- Left projection of `(ctxProdIso A B).inv`. -/
@[simp] theorem ctxProdIso_inv_fst (A B : CtxCat L) :
    (ctxProdIso A B).inv ≫ (prod.fst : A ⨯ B ⟶ A) =
      (fun i ↦ Term.var (Fin.castAdd B.arity i)) :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _)
    (binaryProductIsLimit A B) ⟨WalkingPair.left⟩

/-- Right projection of `(ctxProdIso A B).inv`. -/
@[simp] theorem ctxProdIso_inv_snd (A B : CtxCat L) :
    (ctxProdIso A B).inv ≫ (prod.snd : A ⨯ B ⟶ B) =
      (fun j ↦ Term.var (Fin.natAdd A.arity j)) :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _)
    (binaryProductIsLimit A B) ⟨WalkingPair.right⟩

/-- Componentwise formula for `prod.lift f g ≫ (ctxProdIso A B).hom` on `Fin.castAdd` and
`Fin.natAdd`. -/
theorem ctxProd_lift_comp_iso_hom {Z A B : CtxCat L} (f : Z ⟶ A) (g : Z ⟶ B) :
    prod.lift f g ≫ (ctxProdIso A B).hom = Fin.addCases f g := by
  funext k
  induction k using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left, comp_apply, ctxProdIso_hom_castAdd]
    exact congrFun (prod.lift_fst f g) i
  | right j =>
    rw [Fin.addCases_right, comp_apply, ctxProdIso_hom_natAdd]
    exact congrFun (prod.lift_snd f g) j

/-- Evaluating `(ctxProdIso A B).inv` under a combined tuple `Fin.addCases u v` recovers `u` on
the first factor projection and `v` on the second factor projection. -/
@[simp] theorem realize_ctxProdIso_inv_fst {M : Type w} [L.Structure M]
    (A B : CtxCat L) (u : Fin A.arity → M) (v : Fin B.arity → M) (i : Fin A.arity) :
    ((prod.fst : A ⨯ B ⟶ A) i).realize (fun k ↦ ((ctxProdIso A B).inv k).realize
      (Fin.addCases u v)) = u i := by
  have h : ((ctxProdIso A B).inv ≫ (prod.fst : A ⨯ B ⟶ A)) i =
      Term.var (Fin.castAdd B.arity i) := congrFun (ctxProdIso_inv_fst A B) i
  rw [comp_apply] at h
  have hr := congrArg (Term.realize (Fin.addCases u v)) h
  rw [Term.realize_subst] at hr
  simpa [Term.realize_var, Fin.addCases_left] using hr

/-- Evaluating `(ctxProdIso A B).inv` under a combined tuple `Fin.addCases u v` recovers `v` on
the second factor projection. -/
@[simp] theorem realize_ctxProdIso_inv_snd {M : Type w} [L.Structure M]
    (A B : CtxCat L) (u : Fin A.arity → M) (v : Fin B.arity → M) (j : Fin B.arity) :
    ((prod.snd : A ⨯ B ⟶ B) j).realize (fun k ↦ ((ctxProdIso A B).inv k).realize
      (Fin.addCases u v)) = v j := by
  have h : ((ctxProdIso A B).inv ≫ (prod.snd : A ⨯ B ⟶ B)) j =
      Term.var (Fin.natAdd A.arity j) := congrFun (ctxProdIso_inv_snd A B) j
  rw [comp_apply] at h
  have hr := congrArg (Term.realize (Fin.addCases u v)) h
  rw [Term.realize_subst] at hr
  simpa [Term.realize_var, Fin.addCases_right] using hr

/-- Evaluation of `prod.lift f g` along a morphism component in `CtxCat L`. -/
@[simp] theorem realize_prod_lift_fst {M : Type w} [L.Structure M] {Z A B : CtxCat L}
    (f : Z ⟶ A) (g : Z ⟶ B) (v : Fin Z.arity → M) (i : Fin A.arity) :
    ((prod.fst : A ⨯ B ⟶ A) i).realize (fun k ↦ (prod.lift f g k).realize v) =
      (f i).realize v := by
  have h := congrFun (prod.lift_fst f g) i
  rw [comp_apply] at h
  have hr := congrArg (Term.realize v) h
  rwa [Term.realize_subst] at hr

/-- Evaluation of the second projection after `prod.lift f g` in `CtxCat L`. -/
@[simp] theorem realize_prod_lift_snd {M : Type w} [L.Structure M] {Z A B : CtxCat L}
    (f : Z ⟶ A) (g : Z ⟶ B) (v : Fin Z.arity → M) (j : Fin B.arity) :
    ((prod.snd : A ⨯ B ⟶ B) j).realize (fun k ↦ (prod.lift f g k).realize v) =
      (g j).realize v := by
  have h := congrFun (prod.lift_snd f g) j
  rw [comp_apply] at h
  have hr := congrArg (Term.realize v) h
  rwa [Term.realize_subst] at hr

/-- Evaluation of `prod.map f g` along the first projection in `CtxCat L`. -/
@[simp] theorem realize_prod_map_fst {M : Type w} [L.Structure M] {A B C D : CtxCat L}
    (f : A ⟶ C) (g : B ⟶ D) (v : Fin (A ⨯ B).arity → M) (i : Fin C.arity) :
    ((prod.fst : C ⨯ D ⟶ C) i).realize (fun k ↦ (prod.map f g k).realize v) =
      (f i).realize (fun a ↦ ((prod.fst : A ⨯ B ⟶ A) a).realize v) := by
  have h := congrFun (prod.map_fst f g) i
  rw [comp_apply, comp_apply] at h
  have hr := congrArg (Term.realize v) h
  rwa [Term.realize_subst, Term.realize_subst] at hr

/-- Evaluation of `prod.map f g` along the second projection in `CtxCat L`. -/
@[simp] theorem realize_prod_map_snd {M : Type w} [L.Structure M] {A B C D : CtxCat L}
    (f : A ⟶ C) (g : B ⟶ D) (v : Fin (A ⨯ B).arity → M) (j : Fin D.arity) :
    ((prod.snd : C ⨯ D ⟶ D) j).realize (fun k ↦ (prod.map f g k).realize v) =
      (g j).realize (fun b ↦ ((prod.snd : A ⨯ B ⟶ B) b).realize v) := by
  have h := congrFun (prod.map_snd f g) j
  rw [comp_apply, comp_apply] at h
  have hr := congrArg (Term.realize v) h
  rwa [Term.realize_subst, Term.realize_subst] at hr

/-- Every pair of valuations `(u, v)` on contexts `A` and `B` arises from a unique valuation on
the categorical product `A ⨯ B`. -/
theorem exists_valuation_prod {M : Type w} [L.Structure M] (A B : CtxCat L)
    (u : Fin A.arity → M) (v : Fin B.arity → M) :
    ∃ w : Fin (A ⨯ B).arity → M,
      (∀ i : Fin A.arity, ((prod.fst : A ⨯ B ⟶ A) i).realize w = u i) ∧
      (∀ j : Fin B.arity, ((prod.snd : A ⨯ B ⟶ B) j).realize w = v j) := by
  refine ⟨fun k ↦ ((ctxProdIso A B).inv k).realize (Fin.addCases u v), ?_, ?_⟩
  · intro i
    exact realize_ctxProdIso_inv_fst A B u v i
  · intro j
    exact realize_ctxProdIso_inv_snd A B u v j

end CtxCat

/-! ### Substitution API on `L.Formula` and `T.Lindenbaum` -/

section FormulaSubst

variable {L : Language.{u, v}} {T : L.Theory} {α β γ : Type*}

private lemma formula_realize_subst {M : Type w} [L.Structure M] (φ : L.Formula α)
    (ts : α → L.Term β) (v : β → M) :
    Formula.Realize (φ.subst ts) v ↔ φ.Realize (fun a ↦ (ts a).realize v) :=
  BoundedFormula.realize_subst

private lemma formula_subst_imp_subst {φ ψ : L.Formula α} (ts : α → L.Term β)
    (h : φ ⟹[T] ψ) :
    (φ.subst ts : L.Formula β) ⟹[T] (ψ.subst ts : L.Formula β) := by
  intro M v xs
  have hxs : xs = default := Subsingleton.elim _ _
  subst hxs
  rw [BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize,
    formula_realize_subst, formula_realize_subst]
  exact BoundedFormula.realize_imp.1
    (Theory.ModelsBoundedFormula.realize_boundedFormula h M (v := fun a ↦ (ts a).realize v))

private lemma formula_subst_iff_subst {φ ψ : L.Formula α} (ts : α → L.Term β)
    (h : φ ⇔[T] ψ) :
    (φ.subst ts : L.Formula β) ⇔[T] (ψ.subst ts : L.Formula β) :=
  Theory.imp_antisymm (formula_subst_imp_subst ts h.mp) (formula_subst_imp_subst ts h.mpr)

private lemma formula_subst_var_iff (φ : L.Formula α) :
    (φ.subst Term.var : L.Formula α) ⇔[T] φ := by
  intro M v xs
  have hxs : xs = default := Subsingleton.elim _ _
  subst hxs
  rw [BoundedFormula.realize_iff, ← Formula.Realize, ← Formula.Realize,
    formula_realize_subst]
  simp [Term.realize_var]

private lemma formula_subst_subst_iff (φ : L.Formula α)
    (f : α → L.Term β) (g : β → L.Term γ) :
    ((φ.subst f).subst g : L.Formula γ) ⇔[T]
      (φ.subst (fun a ↦ (f a).subst g) : L.Formula γ) := by
  intro M v xs
  have hxs : xs = default := Subsingleton.elim _ _
  subst hxs
  rw [BoundedFormula.realize_iff, ← Formula.Realize, ← Formula.Realize,
    formula_realize_subst, formula_realize_subst, formula_realize_subst]
  simp only [Term.realize_subst]

private lemma formula_subst_bot (ts : α → L.Term β) :
    ((⊥ : L.Formula α).subst ts : L.Formula β) = ⊥ := rfl

private lemma formula_subst_imp (φ ψ : L.Formula α) (ts : α → L.Term β) :
    ((φ.imp ψ).subst ts : L.Formula β) = (φ.subst ts).imp (ψ.subst ts) := rfl

private lemma formula_subst_not (φ : L.Formula α) (ts : α → L.Term β) :
    ((∼φ).subst ts : L.Formula β) = ∼(φ.subst ts) := rfl

private lemma formula_subst_top (ts : α → L.Term β) :
    ((⊤ : L.Formula α).subst ts : L.Formula β) = ⊤ := rfl

private lemma formula_subst_inf (φ ψ : L.Formula α) (ts : α → L.Term β) :
    ((φ ⊓ ψ).subst ts : L.Formula β) = (φ.subst ts) ⊓ (ψ.subst ts) := rfl

private lemma formula_subst_sup (φ ψ : L.Formula α) (ts : α → L.Term β) :
    ((φ ⊔ ψ).subst ts : L.Formula β) = (φ.subst ts) ⊔ (ψ.subst ts) := rfl

end FormulaSubst

/-! ### Syntactic (Lindenbaum–Tarski) doctrine `syntacticDoctrine L T` -/

/-- Reindexing map `T.Lindenbaum α →o T.Lindenbaum β` induced by simultaneous term substitution
`ts : α → L.Term β`. -/
def lindenbaumSubst {L : Language.{u, v}} (T : L.Theory) {α β : Type*}
    (ts : α → L.Term β) : T.Lindenbaum α →o T.Lindenbaum β where
  toFun := Quotient.map (fun φ : L.Formula α ↦ φ.subst ts)
    fun _ _ (h : _ ⇔[T] _) ↦ formula_subst_iff_subst ts h
  monotone' := Theory.BoundedLindenbaum.ind₂ fun _ _ h ↦
    Theory.BoundedLindenbaum.mk_le_mk.2
      (formula_subst_imp_subst ts (Theory.BoundedLindenbaum.mk_le_mk.1 h))

/-- Action of `lindenbaumSubst` on quotient classes `[φ]_T`. -/
@[simp] theorem lindenbaumSubst_mk {L : Language.{u, v}} (T : L.Theory) {α β : Type*}
    (ts : α → L.Term β) (φ : L.Formula α) :
    lindenbaumSubst T ts (Theory.BoundedLindenbaum.mk φ) =
      Theory.BoundedLindenbaum.mk (φ.subst ts) := by rfl

/-- The syntactic (Lindenbaum–Tarski) doctrine $\mathtt{LT}^{\mathcal{L}}_{\mathcal{T}} :
\mathbb{C}\mathrm{tx}_{\mathcal{L}}^{\mathrm{op}} \to \mathrm{Pos}$ for a first-order language
`L` and theory `T`, sending a context `⟨n⟩` to `T.Lindenbaum (Fin n)` and a tuple of terms
`ts : ⟨n⟩ ⟶ ⟨m⟩` to simultaneous substitution. -/
abbrev syntacticDoctrine (L : Language.{u, v}) (T : L.Theory) :
    Doctrine.{0, u, max u v} where
  C := CtxCat L
  cat := CtxCat.instCategory L
  finProd := CtxCat.instHasFiniteProducts L
  P :=
    { obj := fun X ↦ PartOrd.of (T.Lindenbaum (Fin (unop X).arity))
      map := fun {X Y} f ↦ PartOrd.ofHom (lindenbaumSubst T f.unop)
      map_id := fun X ↦ by
        ext a
        refine Theory.BoundedLindenbaum.ind (fun φ ↦ ?_) a
        exact Theory.BoundedLindenbaum.mk_eq_mk.2 (formula_subst_var_iff φ)
      map_comp := fun {X Y Z} f g ↦ by
        ext a
        refine Theory.BoundedLindenbaum.ind (fun φ ↦ ?_) a
        exact Theory.BoundedLindenbaum.mk_eq_mk.2
          (formula_subst_subst_iff φ f.unop g.unop).symm }

section SyntacticAPI

variable {L : Language.{u, v}} {T : L.Theory}

/-- Base category of `syntacticDoctrine L T` is `CtxCat L`. -/
theorem syntacticDoctrine_C (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).C = CtxCat L := rfl

/-- Fiber of `syntacticDoctrine L T` over context `X` is `T.Lindenbaum (Fin X.arity)`. -/
theorem syntacticDoctrine_fiber (X : CtxCat L) :
    (syntacticDoctrine L T).fiber X = T.Lindenbaum (Fin X.arity) := rfl

/-- Reindexing in `syntacticDoctrine L T` acts by simultaneous term substitution. -/
@[simp] theorem syntacticDoctrine_reindex_mk {X Y : CtxCat L} (f : X ⟶ Y)
    (φ : L.Formula (Fin Y.arity)) :
    (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk φ) =
      Theory.BoundedLindenbaum.mk (φ.subst f) := by rfl

private lemma lindenbaum_le_inf_iff {α : Type*} (x a b : T.Lindenbaum α) :
    x ≤ a ⊓ b ↔ x ≤ a ∧ x ≤ b := _root_.le_inf_iff

private lemma lindenbaum_sup_le_iff {α : Type*} (a b x : T.Lindenbaum α) :
    a ⊔ b ≤ x ↔ a ≤ x ∧ b ≤ x := _root_.sup_le_iff

private lemma lindenbaum_le_himp_iff {α : Type*} (x a b : T.Lindenbaum α) :
    x ≤ a ⇨ b ↔ x ⊓ a ≤ b := _root_.le_himp_iff

/-- `syntacticDoctrine L T` is a primary doctrine with conjunction `⊓` and `⊤`. -/
instance instIsPrimarySyntacticDoctrine (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).IsPrimary where
  exists_top X := ⟨(⊤ : T.Lindenbaum (Fin X.arity)), fun a ↦ le_top (a := a)⟩
  exists_inf X a b := ⟨a ⊓ b, fun x ↦ lindenbaum_le_inf_iff x a b⟩
  reindex_top {X Y} f tY htY a := by
    have ht : tY = (⊤ : T.Lindenbaum (Fin Y.arity)) :=
      le_antisymm le_top (htY (⊤ : T.Lindenbaum (Fin Y.arity)))
    subst ht
    change a ≤ (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk ⊤)
    rw [syntacticDoctrine_reindex_mk, formula_subst_top, Theory.BoundedLindenbaum.mk_top]
    exact le_top
  reindex_inf {X Y} f a b m hm x := by
    have hm_eq : m = a ⊓ b :=
      le_antisymm (le_inf ((hm m).mp le_rfl).1 ((hm m).mp le_rfl).2)
        ((hm (a ⊓ b)).mpr ⟨inf_le_left, inf_le_right⟩)
    subst hm_eq
    refine Theory.BoundedLindenbaum.ind₂ (fun φ ψ ↦ ?_) a b
    change x ≤ (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk (φ ⊓ ψ)) ↔
      x ≤ (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk φ) ∧
        x ≤ (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk ψ)
    rw [syntacticDoctrine_reindex_mk, syntacticDoctrine_reindex_mk,
      syntacticDoctrine_reindex_mk, formula_subst_inf, Theory.BoundedLindenbaum.mk_inf,
      lindenbaum_le_inf_iff]

/-- Top element of `syntacticDoctrine L T` at context `X` is `⊤` in `T.Lindenbaum (Fin X.arity)`. -/
@[simp] theorem syntacticDoctrine_top (X : CtxCat L) :
    (syntacticDoctrine L T).top X = (⊤ : T.Lindenbaum (Fin X.arity)) :=
  ((syntacticDoctrine L T).eq_top_of_forall_le fun a ↦ le_top (a := a)).symm

/-- Binary meet in `syntacticDoctrine L T` at context `X` is `a ⊓ b` in `T.Lindenbaum`. -/
@[simp] theorem syntacticDoctrine_inf (X : CtxCat L) (a b : T.Lindenbaum (Fin X.arity)) :
    (syntacticDoctrine L T).inf X a b = a ⊓ b :=
  ((syntacticDoctrine L T).eq_inf_of_iff fun x ↦ lindenbaum_le_inf_iff x a b).symm

/-- `syntacticDoctrine L T` has bottom elements given by `⊥`. -/
instance instHasBotSyntacticDoctrine (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).HasBot where
  exists_bot X := ⟨(⊥ : T.Lindenbaum (Fin X.arity)), fun a ↦ bot_le (a := a)⟩
  reindex_bot {X Y} f bY hbY a := by
    have hb : bY = (⊥ : T.Lindenbaum (Fin Y.arity)) :=
      le_antisymm (hbY (⊥ : T.Lindenbaum (Fin Y.arity))) bot_le
    subst hb
    change (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk ⊥) ≤ a
    rw [syntacticDoctrine_reindex_mk, formula_subst_bot, Theory.BoundedLindenbaum.mk_bot]
    exact bot_le

/-- Bottom element of `syntacticDoctrine L T` at context `X` is `⊥` in `T.Lindenbaum`. -/
@[simp] theorem syntacticDoctrine_bot (X : CtxCat L) :
    (syntacticDoctrine L T).bot X = (⊥ : T.Lindenbaum (Fin X.arity)) :=
  ((syntacticDoctrine L T).eq_bot_of_forall_le fun a ↦ bot_le (a := a)).symm

/-- `syntacticDoctrine L T` is bounded. -/
theorem syntacticDoctrine_isBounded (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).IsBounded := inferInstance

/-- Bounded top element of `syntacticDoctrine L T` at context `X` is `⊤`. -/
@[simp] theorem syntacticDoctrine_boundedTop (X : CtxCat L) :
    (syntacticDoctrine L T).boundedTop X = (⊤ : T.Lindenbaum (Fin X.arity)) := by
  rw [(syntacticDoctrine L T).boundedTop_eq_top, syntacticDoctrine_top]

/-- `syntacticDoctrine L T` has finite joins given by disjunction `⊔`. -/
instance instHasFiniteJoinsSyntacticDoctrine (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).HasFiniteJoins where
  exists_sup X a b := ⟨a ⊔ b, fun x ↦ lindenbaum_sup_le_iff a b x⟩
  reindex_sup {X Y} f a b j hj x := by
    have hj_eq : j = a ⊔ b :=
      le_antisymm ((hj (a ⊔ b)).mpr ⟨le_sup_left, le_sup_right⟩)
        (sup_le ((hj j).mp le_rfl).1 ((hj j).mp le_rfl).2)
    subst hj_eq
    refine Theory.BoundedLindenbaum.ind₂ (fun φ ψ ↦ ?_) a b
    change (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk (φ ⊔ ψ)) ≤ x ↔
      (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk φ) ≤ x ∧
        (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk ψ) ≤ x
    rw [syntacticDoctrine_reindex_mk, syntacticDoctrine_reindex_mk,
      syntacticDoctrine_reindex_mk, formula_subst_sup, Theory.BoundedLindenbaum.mk_sup,
      lindenbaum_sup_le_iff]

/-- Binary join in `syntacticDoctrine L T` at context `X` is `a ⊔ b`. -/
@[simp] theorem syntacticDoctrine_sup (X : CtxCat L) (a b : T.Lindenbaum (Fin X.arity)) :
    (syntacticDoctrine L T).sup X a b = a ⊔ b :=
  ((syntacticDoctrine L T).eq_sup_of_iff fun x ↦ lindenbaum_sup_le_iff a b x).symm

/-- `syntacticDoctrine L T` is implicational with relative pseudocomplement `⇨`. -/
instance instIsImplicativeSyntacticDoctrine (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).IsImplicative where
  exists_imp X a b := ⟨a ⇨ b, fun x ↦ by
    rw [syntacticDoctrine_inf]
    exact lindenbaum_le_himp_iff x a b⟩
  reindex_imp {X Y} f a b c hc x := by
    have hc_eq : c = a ⇨ b := by
      apply le_antisymm
      · exact (lindenbaum_le_himp_iff c a b).mpr (by
          have h := (hc c).mp le_rfl
          rwa [syntacticDoctrine_inf] at h)
      · exact (hc (a ⇨ b)).mpr (by
          rw [syntacticDoctrine_inf]
          exact (lindenbaum_le_himp_iff (a ⇨ b) a b).mp le_rfl)
    subst hc_eq
    refine Theory.BoundedLindenbaum.ind₂ (fun φ ψ ↦ ?_) a b
    change x ≤ (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk (φ.imp ψ)) ↔
      (syntacticDoctrine L T).inf X x
        ((syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk φ)) ≤
        (syntacticDoctrine L T).reindex f (Theory.BoundedLindenbaum.mk ψ)
    rw [syntacticDoctrine_inf, syntacticDoctrine_reindex_mk, syntacticDoctrine_reindex_mk,
      syntacticDoctrine_reindex_mk, formula_subst_imp, Theory.BoundedLindenbaum.mk_imp,
      lindenbaum_le_himp_iff]

/-- Implication in `syntacticDoctrine L T` at context `X` is Heyting implication `a ⇨ b`. -/
@[simp] theorem syntacticDoctrine_imp (X : CtxCat L) (a b : T.Lindenbaum (Fin X.arity)) :
    (syntacticDoctrine L T).imp X a b = a ⇨ b :=
  ((syntacticDoctrine L T).eq_imp_of_iff fun x ↦ by
    rw [syntacticDoctrine_inf]
    exact lindenbaum_le_himp_iff x a b).symm

/-- Negation in `syntacticDoctrine L T` at context `X` is Boolean complement `aᶜ`. -/
@[simp] theorem syntacticDoctrine_neg (X : CtxCat L) (a : T.Lindenbaum (Fin X.arity)) :
    (syntacticDoctrine L T).neg X a = aᶜ := by
  rw [(syntacticDoctrine L T).neg_def, syntacticDoctrine_imp, syntacticDoctrine_bot,
    himp_bot]

/-- `syntacticDoctrine L T` is a Heyting doctrine. -/
instance instIsHeytingSyntacticDoctrine (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).IsHeyting where

/-- `syntacticDoctrine L T` is a Boolean doctrine. -/
instance instIsBooleanSyntacticDoctrine (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).IsBoolean where
  neg_neg X a := by
    rw [syntacticDoctrine_neg, syntacticDoctrine_neg, compl_compl]

/-! ### Elementary structure on `syntacticDoctrine L T` (Example 2.10(b)) -/

/-- The formula $\bigwedge_{i : \mathrm{Fin}\,A.\mathrm{arity}} (x_i = x_i')$ in context
`A ⨯ A` of `CtxCat L`. -/
private def diagEqFormula (A : CtxCat L) : L.Formula (Fin (A ⨯ A).arity) :=
  Formula.iInf fun i : Fin A.arity ↦
    Term.equal ((prod.fst : A ⨯ A ⟶ A) i) ((prod.snd : A ⨯ A ⟶ A) i)

private lemma diagEqFormula_realize {M : Type w} [L.Structure M] (A : CtxCat L)
    (v : Fin (A ⨯ A).arity → M) :
    (diagEqFormula A).Realize v ↔
      ∀ i : Fin A.arity,
        ((prod.fst : A ⨯ A ⟶ A) i).realize v = ((prod.snd : A ⨯ A ⟶ A) i).realize v := by
  simp [diagEqFormula, Formula.realize_iInf, Formula.realize_equal]

private def syntacticDiag (T : L.Theory) (A : CtxCat L) :
    (syntacticDoctrine L T).fiber (A ⨯ A) :=
  Theory.BoundedLindenbaum.mk (diagEqFormula A)

private lemma syntacticDiag_axioms (L : Language.{u, v}) (T : L.Theory) :
    (∀ A : CtxCat L, (syntacticDoctrine L T).top A ≤
        (syntacticDoctrine L T).reindex (prod.lift (𝟙 A) (𝟙 A)) (syntacticDiag T A)) ∧
    (∀ (A : CtxCat L) (α : (syntacticDoctrine L T).fiber A),
        (syntacticDoctrine L T).inf (A ⨯ A)
            ((syntacticDoctrine L T).reindex prod.fst α) (syntacticDiag T A) ≤
          (syntacticDoctrine L T).reindex prod.snd α) ∧
    (∀ A B : CtxCat L,
        (syntacticDoctrine L T).inf ((A ⨯ B) ⨯ (A ⨯ B))
          ((syntacticDoctrine L T).reindex
            (prod.map (prod.fst : A ⨯ B ⟶ A) (prod.fst : A ⨯ B ⟶ A)) (syntacticDiag T A))
          ((syntacticDoctrine L T).reindex
            (prod.map (prod.snd : A ⨯ B ⟶ B) (prod.snd : A ⨯ B ⟶ B)) (syntacticDiag T B)) ≤
          syntacticDiag T (A ⨯ B)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    rw [syntacticDoctrine_top, ← Theory.BoundedLindenbaum.mk_top]
    change Theory.BoundedLindenbaum.mk (⊤ : L.Formula (Fin A.arity)) ≤
      (syntacticDoctrine L T).reindex (prod.lift (𝟙 A) (𝟙 A))
        (Theory.BoundedLindenbaum.mk (diagEqFormula A))
    rw [syntacticDoctrine_reindex_mk, Theory.BoundedLindenbaum.mk_le_mk]
    intro M v xs
    have hxs : xs = default := Subsingleton.elim _ _
    subst hxs
    rw [BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize,
      formula_realize_subst, diagEqFormula_realize]
    intro _ i
    rw [CtxCat.realize_prod_lift_fst, CtxCat.realize_prod_lift_snd]
  · intro A α
    refine Theory.BoundedLindenbaum.ind (fun φ ↦ ?_) α
    rw [syntacticDoctrine_inf]
    change (syntacticDoctrine L T).reindex prod.fst (Theory.BoundedLindenbaum.mk φ) ⊓
        Theory.BoundedLindenbaum.mk (diagEqFormula A) ≤
      (syntacticDoctrine L T).reindex prod.snd (Theory.BoundedLindenbaum.mk φ)
    rw [syntacticDoctrine_reindex_mk, syntacticDoctrine_reindex_mk,
      ← Theory.BoundedLindenbaum.mk_inf, Theory.BoundedLindenbaum.mk_le_mk]
    intro M v xs
    have hxs : xs = default := Subsingleton.elim _ _
    subst hxs
    rw [BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize,
      Formula.realize_inf, formula_realize_subst, formula_realize_subst,
      diagEqFormula_realize]
    rintro ⟨hφ, heq⟩
    have hfun : (fun i ↦ ((prod.fst : A ⨯ A ⟶ A) i).realize v) =
        (fun i ↦ ((prod.snd : A ⨯ A ⟶ A) i).realize v) := funext heq
    rwa [← hfun]
  · intro A B
    rw [syntacticDoctrine_inf]
    change (syntacticDoctrine L T).reindex
          (prod.map (prod.fst : A ⨯ B ⟶ A) (prod.fst : A ⨯ B ⟶ A))
          (Theory.BoundedLindenbaum.mk (diagEqFormula A)) ⊓
        (syntacticDoctrine L T).reindex
          (prod.map (prod.snd : A ⨯ B ⟶ B) (prod.snd : A ⨯ B ⟶ B))
          (Theory.BoundedLindenbaum.mk (diagEqFormula B)) ≤
      Theory.BoundedLindenbaum.mk (diagEqFormula (A ⨯ B))
    rw [syntacticDoctrine_reindex_mk, syntacticDoctrine_reindex_mk,
      ← Theory.BoundedLindenbaum.mk_inf, Theory.BoundedLindenbaum.mk_le_mk]
    intro M v xs
    have hxs : xs = default := Subsingleton.elim _ _
    subst hxs
    rw [BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize,
      Formula.realize_inf, formula_realize_subst, formula_realize_subst,
      diagEqFormula_realize, diagEqFormula_realize, diagEqFormula_realize]
    rintro ⟨hA, hB⟩ k
    simp only [CtxCat.realize_prod_map_fst, CtxCat.realize_prod_map_snd] at hA hB
    have hterm_proj : ∀ (w₁ w₂ : Fin (A ⨯ B).arity → M),
        (∀ i : Fin A.arity, ((prod.fst : A ⨯ B ⟶ A) i).realize w₁ =
          ((prod.fst : A ⨯ B ⟶ A) i).realize w₂) →
        (∀ j : Fin B.arity, ((prod.snd : A ⨯ B ⟶ B) j).realize w₁ =
          ((prod.snd : A ⨯ B ⟶ B) j).realize w₂) →
        ∀ c : Fin (A ⨯ B).arity, w₁ c = w₂ c := by
      intro w₁ w₂ hf hg c
      have h1 : ∀ c : Fin (A ⨯ B).arity,
          (((CtxCat.ctxProdIso A B).hom ≫ (CtxCat.ctxProdIso A B).inv) c).realize w₁ =
            (((CtxCat.ctxProdIso A B).hom ≫ (CtxCat.ctxProdIso A B).inv) c).realize w₂ := by
        intro c'
        rw [CtxCat.comp_apply]
        have hcomp : ((CtxCat.ctxProdIso A B).inv c').realize
            (fun d ↦ ((CtxCat.ctxProdIso A B).hom d).realize w₁) =
            ((CtxCat.ctxProdIso A B).inv c').realize
              (fun d ↦ ((CtxCat.ctxProdIso A B).hom d).realize w₂) := by
          congr 1
          funext d
          have hd := Fin.addCases_castAdd_natAdd
            ((CtxCat.ctxProdIso A B).hom) d
          rw [← hd]
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) d
          · rw [Fin.addCases_left, CtxCat.ctxProdIso_hom_castAdd]
            exact hf i
          · rw [Fin.addCases_right, CtxCat.ctxProdIso_hom_natAdd]
            exact hg j
        simpa [Term.realize_subst] using hcomp
      have h2 := h1 c
      rw [(CtxCat.ctxProdIso A B).hom_inv_id, CtxCat.id_apply, Term.realize_var,
        Term.realize_var] at h2
      exact h2
    exact hterm_proj
      (fun c ↦ ((prod.fst : (A ⨯ B) ⨯ (A ⨯ B) ⟶ A ⨯ B) c).realize v)
      (fun c ↦ ((prod.snd : (A ⨯ B) ⨯ (A ⨯ B) ⟶ A ⨯ B) c).realize v)
      hA hB k

/-- `syntacticDoctrine L T` is an elementary doctrine with fibered equality
given by $\bigwedge_{i : \mathrm{Fin}\,n} (x_i = x_i')$ on `A ⨯ A`. -/
instance instIsElementarySyntacticDoctrine (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).IsElementary where
  exists_eq := ⟨syntacticDiag T, syntacticDiag_axioms L T⟩

/-- Characterization of fibered equality in `syntacticDoctrine L T`. -/
theorem syntacticDoctrine_eq (A : CtxCat L) :
    Doctrine.IsElementary.eq (syntacticDoctrine L T) A =
      Theory.BoundedLindenbaum.mk (Formula.iInf fun i : Fin A.arity ↦
        Term.equal ((prod.fst : A ⨯ A ⟶ A) i) ((prod.snd : A ⨯ A ⟶ A) i)) :=
  (Doctrine.IsElementary.eq_unique (syntacticDoctrine L T) (syntacticDiag T)
    (syntacticDiag_axioms L T).1 (syntacticDiag_axioms L T).2.1
    (syntacticDiag_axioms L T).2.2 A).symm

/-- Canonical fibered equality over `⟨n⟩` transported along `(ctxProdIso ⟨n⟩ ⟨n⟩).inv` is
literally $\bigwedge_{i : \mathrm{Fin}\,n} (x_i = x_i')$ in `T.Lindenbaum (Fin (n + n))`. -/
theorem syntacticDoctrine_reindex_ctxProdIso_inv_eq (n : ℕ) :
    (syntacticDoctrine L T).reindex (CtxCat.ctxProdIso ⟨n⟩ ⟨n⟩).inv
        (Doctrine.IsElementary.eq (syntacticDoctrine L T) ⟨n⟩) =
      Theory.BoundedLindenbaum.mk (Formula.iInf fun i : Fin n ↦
        Term.equal (Term.var (Fin.castAdd n i)) (Term.var (Fin.natAdd n i))) := by
  rw [syntacticDoctrine_eq, syntacticDoctrine_reindex_mk, Theory.BoundedLindenbaum.mk_eq_mk]
  intro M v xs
  have hxs : xs = default := Subsingleton.elim _ _
  subst hxs
  rw [BoundedFormula.realize_iff, ← Formula.Realize, ← Formula.Realize,
    formula_realize_subst, Formula.realize_iInf, Formula.realize_iInf]
  refine forall_congr' fun i ↦ ?_
  rw [Formula.realize_equal, Formula.realize_equal, Term.realize_var, Term.realize_var]
  have h1 : ((prod.fst : (⟨n⟩ : CtxCat L) ⨯ ⟨n⟩ ⟶ ⟨n⟩) i).realize
      (fun k ↦ ((CtxCat.ctxProdIso ⟨n⟩ ⟨n⟩).inv k).realize v) = v (Fin.castAdd n i) := by
    have h := congrFun (CtxCat.ctxProdIso_inv_fst (L := L) ⟨n⟩ ⟨n⟩) i
    rw [CtxCat.comp_apply] at h
    have hr := congrArg (Term.realize v) h
    rw [Term.realize_subst, Term.realize_var] at hr
    exact hr
  have h2 : ((prod.snd : (⟨n⟩ : CtxCat L) ⨯ ⟨n⟩ ⟶ ⟨n⟩) i).realize
      (fun k ↦ ((CtxCat.ctxProdIso ⟨n⟩ ⟨n⟩).inv k).realize v) = v (Fin.natAdd n i) := by
    have h := congrFun (CtxCat.ctxProdIso_inv_snd (L := L) ⟨n⟩ ⟨n⟩) i
    rw [CtxCat.comp_apply] at h
    have hr := congrArg (Term.realize v) h
    rw [Term.realize_subst, Term.realize_var] at hr
    exact hr
  rw [h1, h2]

/-! ### Existential, universal, and nontriviality properties -/

/-- Existential quantification formula over the second factor of `C ⨯ B` in `CtxCat L`. -/
def exQuantFormula (C B : CtxCat L) (φ : L.Formula (Fin (C ⨯ B).arity)) :
    L.Formula (Fin C.arity) :=
  Formula.iExs (Fin B.arity)
    (φ.subst fun k ↦ ((CtxCat.ctxProdIso C B).inv k).relabel
      (Fin.addCases Sum.inl Sum.inr))

private lemma exQuantFormula_realize {M : Type w} [L.Structure M] (C B : CtxCat L)
    (φ : L.Formula (Fin (C ⨯ B).arity)) (u : Fin C.arity → M) :
    (exQuantFormula C B φ).Realize u ↔
      ∃ v : Fin B.arity → M,
        φ.Realize (fun k ↦ ((CtxCat.ctxProdIso C B).inv k).realize (Fin.addCases u v)) := by
  rw [exQuantFormula, Formula.realize_iExs]
  refine exists_congr fun v ↦ ?_
  rw [formula_realize_subst]
  refine iff_of_eq (congrArg φ.Realize ?_)
  funext k
  rw [Term.realize_relabel]
  refine congrArg (fun g ↦ ((CtxCat.ctxProdIso C B).inv k).realize g) ?_
  funext s
  induction s using Fin.addCases with
  | left i => simp [Fin.addCases_left]
  | right j => simp [Fin.addCases_right]

private lemma exQuantFormula_realize_iff_exists_fst {M : Type w} [L.Structure M]
    (C B : CtxCat L) (φ : L.Formula (Fin (C ⨯ B).arity)) (u : Fin C.arity → M) :
    (exQuantFormula C B φ).Realize u ↔
      ∃ w : Fin (C ⨯ B).arity → M,
        (∀ i : Fin C.arity, ((prod.fst : C ⨯ B ⟶ C) i).realize w = u i) ∧ φ.Realize w := by
  rw [exQuantFormula_realize]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun k ↦ ((CtxCat.ctxProdIso C B).inv k).realize (Fin.addCases u v), ?_, hv⟩
    intro i
    exact CtxCat.realize_ctxProdIso_inv_fst C B u v i
  · rintro ⟨w, hwu, hwφ⟩
    let v : Fin B.arity → M := fun j ↦ ((prod.snd : C ⨯ B ⟶ B) j).realize w
    refine ⟨v, ?_⟩
    have hweq : (fun k ↦ ((CtxCat.ctxProdIso C B).inv k).realize (Fin.addCases u v)) = w := by
      have hid := congrFun (CtxCat.ctxProdIso C B).hom_inv_id
      have hadd : Fin.addCases u v =
          fun k ↦ ((CtxCat.ctxProdIso C B).hom k).realize w := by
        funext k
        induction k using Fin.addCases with
        | left i =>
          rw [Fin.addCases_left, CtxCat.ctxProdIso_hom_castAdd]
          exact (hwu i).symm
        | right j => rw [Fin.addCases_right, CtxCat.ctxProdIso_hom_natAdd]
      rw [hadd]
      funext k
      have hk := congrArg (Term.realize w) (hid k)
      rw [CtxCat.comp_apply, Term.realize_subst, CtxCat.id_apply, Term.realize_var] at hk
      exact hk
    rwa [hweq]

private lemma exQuantFormula_imp_exQuantFormula (C B : CtxCat L)
    {φ ψ : L.Formula (Fin (C ⨯ B).arity)} (h : φ ⟹[T] ψ) :
    (exQuantFormula C B φ : L.Formula (Fin C.arity)) ⟹[T] exQuantFormula C B ψ := by
  intro M v xs
  have hxs : xs = default := Subsingleton.elim _ _
  subst hxs
  rw [BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize,
    exQuantFormula_realize_iff_exists_fst, exQuantFormula_realize_iff_exists_fst]
  rintro ⟨w, hwu, hwφ⟩
  exact ⟨w, hwu, BoundedFormula.realize_imp.1
    (Theory.ModelsBoundedFormula.realize_boundedFormula h M (v := w)) hwφ⟩

private lemma exQuantFormula_iff_exQuantFormula (C B : CtxCat L)
    {φ ψ : L.Formula (Fin (C ⨯ B).arity)} (h : φ ⇔[T] ψ) :
    (exQuantFormula C B φ : L.Formula (Fin C.arity)) ⇔[T] exQuantFormula C B ψ :=
  Theory.imp_antisymm (exQuantFormula_imp_exQuantFormula C B h.mp)
    (exQuantFormula_imp_exQuantFormula C B h.mpr)

private def syntacticExistsQuant (T : L.Theory) (C B : CtxCat L) :
    (syntacticDoctrine L T).fiber (C ⨯ B) →o (syntacticDoctrine L T).fiber C where
  toFun := Quotient.map (exQuantFormula C B)
    fun _ _ (h : _ ⇔[T] _) ↦ exQuantFormula_iff_exQuantFormula C B h
  monotone' := Theory.BoundedLindenbaum.ind₂ fun _ _ h ↦
    Theory.BoundedLindenbaum.mk_le_mk.2
      (exQuantFormula_imp_exQuantFormula C B (Theory.BoundedLindenbaum.mk_le_mk.1 h))

private lemma syntacticExistsQuant_mk (C B : CtxCat L)
    (φ : L.Formula (Fin (C ⨯ B).arity)) :
    syntacticExistsQuant T C B (Theory.BoundedLindenbaum.mk φ) =
      Theory.BoundedLindenbaum.mk (exQuantFormula C B φ) := rfl

/-- `syntacticDoctrine L T` is an existential doctrine with existential quantification given by
quantifying out the variables of the second context factor. -/
instance instIsExistentialSyntacticDoctrine (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).IsExistential where
  exists_quant := by
    refine ⟨syntacticExistsQuant T, ?_, ?_, ?_⟩
    · intro C B α β
      refine Theory.BoundedLindenbaum.ind (fun φ ↦
        Theory.BoundedLindenbaum.ind (fun ψ ↦ ?_) β) α
      rw [syntacticExistsQuant_mk, syntacticDoctrine_reindex_mk,
        Theory.BoundedLindenbaum.mk_le_mk, Theory.BoundedLindenbaum.mk_le_mk]
      constructor
      · intro h M w xs
        have hxs : xs = default := Subsingleton.elim _ _
        subst hxs
        rw [BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize,
          formula_realize_subst]
        intro hwφ
        have hex : (exQuantFormula C B φ).Realize
            (fun i ↦ ((prod.fst : C ⨯ B ⟶ C) i).realize w) := by
          rw [exQuantFormula_realize_iff_exists_fst]
          exact ⟨w, fun _ ↦ rfl, hwφ⟩
        exact BoundedFormula.realize_imp.1
          (Theory.ModelsBoundedFormula.realize_boundedFormula h M
            (v := fun i ↦ ((prod.fst : C ⨯ B ⟶ C) i).realize w)) hex
      · intro h M u xs
        have hxs : xs = default := Subsingleton.elim _ _
        subst hxs
        rw [BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize,
          exQuantFormula_realize_iff_exists_fst]
        rintro ⟨w, hwu, hwφ⟩
        have hψ := BoundedFormula.realize_imp.1
          (Theory.ModelsBoundedFormula.realize_boundedFormula h M (v := w) (xs := default))
        rw [← Formula.Realize, ← Formula.Realize, formula_realize_subst] at hψ
        have h' := hψ hwφ
        have hfun : (fun i ↦ ((prod.fst : C ⨯ B ⟶ C) i).realize w) = u := funext hwu
        rwa [hfun] at h'
    · intro C C' B f α
      refine Theory.BoundedLindenbaum.ind (fun φ ↦ ?_) α
      rw [syntacticDoctrine_reindex_mk, syntacticExistsQuant_mk, syntacticExistsQuant_mk,
        syntacticDoctrine_reindex_mk, Theory.BoundedLindenbaum.mk_eq_mk]
      intro M u xs
      have hxs : xs = default := Subsingleton.elim _ _
      subst hxs
      rw [BoundedFormula.realize_iff, ← Formula.Realize, ← Formula.Realize,
        exQuantFormula_realize_iff_exists_fst, formula_realize_subst,
        exQuantFormula_realize_iff_exists_fst]
      constructor
      · rintro ⟨w, hwu, hwφ⟩
        rw [formula_realize_subst] at hwφ
        refine ⟨fun k ↦ (prod.map f (𝟙 B) k).realize w, fun i ↦ ?_, hwφ⟩
        rw [CtxCat.realize_prod_map_fst]
        refine Eq.trans ?_ (congrArg (fun g ↦ (f i).realize g) (funext hwu))
        rfl
      · rintro ⟨w', hw'u, hw'φ⟩
        obtain ⟨w, hw1, hw2⟩ := CtxCat.exists_valuation_prod C B u
          (fun j ↦ ((prod.snd : C' ⨯ B ⟶ B) j).realize w')
        refine ⟨w, hw1, ?_⟩
        rw [formula_realize_subst]
        have hweq : (fun k ↦ (prod.map f (𝟙 B) k).realize w) = w' := by
          have hid := congrFun (CtxCat.ctxProdIso C' B).hom_inv_id
          have hadd : (fun k ↦ ((CtxCat.ctxProdIso C' B).hom k).realize
              (fun c ↦ (prod.map f (𝟙 B) c).realize w)) =
              fun k ↦ ((CtxCat.ctxProdIso C' B).hom k).realize w' := by
            funext k
            induction k using Fin.addCases with
            | left i =>
              rw [CtxCat.ctxProdIso_hom_castAdd, CtxCat.realize_prod_map_fst]
              have hcongr : (fun a ↦ ((prod.fst : C ⨯ B ⟶ C) a).realize w) = u := funext hw1
              rw [hcongr]
              exact (hw'u i).symm
            | right j =>
              rw [CtxCat.ctxProdIso_hom_natAdd, CtxCat.realize_prod_map_snd]
              have hcongr : (fun b ↦ ((prod.snd : C ⨯ B ⟶ B) b).realize w) =
                  fun j ↦ ((prod.snd : C' ⨯ B ⟶ B) j).realize w' := funext hw2
              rw [hcongr]
              simp [CtxCat.id_apply, Term.realize_var]
          funext c
          have hc1 := congrArg (Term.realize (fun c ↦ (prod.map f (𝟙 B) c).realize w)) (hid c)
          have hc2 := congrArg (Term.realize w') (hid c)
          rw [CtxCat.comp_apply, Term.realize_subst, CtxCat.id_apply,
            Term.realize_var] at hc1 hc2
          rw [← hc1, ← hc2]
          exact congrArg (fun g ↦ ((CtxCat.ctxProdIso C' B).inv c).realize g) hadd
        rwa [hweq]
    · intro C B α β
      refine Theory.BoundedLindenbaum.ind (fun φ ↦
        Theory.BoundedLindenbaum.ind (fun ψ ↦ ?_) β) α
      rw [syntacticDoctrine_inf, syntacticDoctrine_inf, syntacticDoctrine_reindex_mk,
        ← Theory.BoundedLindenbaum.mk_inf, syntacticExistsQuant_mk, syntacticExistsQuant_mk,
        ← Theory.BoundedLindenbaum.mk_inf, Theory.BoundedLindenbaum.mk_eq_mk]
      intro M u xs
      have hxs : xs = default := Subsingleton.elim _ _
      subst hxs
      rw [BoundedFormula.realize_iff, ← Formula.Realize, ← Formula.Realize,
        Formula.realize_inf, exQuantFormula_realize_iff_exists_fst,
        exQuantFormula_realize_iff_exists_fst]
      constructor
      · rintro ⟨w, hwu, hw⟩
        rw [Formula.realize_inf, formula_realize_subst] at hw
        have hfun : (fun i ↦ ((prod.fst : C ⨯ B ⟶ C) i).realize w) = u := funext hwu
        exact ⟨⟨w, hwu, hw.1⟩, hfun ▸ hw.2⟩
      · rintro ⟨⟨w, hwu, hwφ⟩, huψ⟩
        refine ⟨w, hwu, ?_⟩
        rw [Formula.realize_inf, formula_realize_subst]
        have hfun : (fun i ↦ ((prod.fst : C ⨯ B ⟶ C) i).realize w) = u := funext hwu
        exact ⟨hwφ, hfun.symm ▸ huψ⟩

/-- `syntacticDoctrine L T` is a universal doctrine. -/
theorem syntacticDoctrine_isUniversal (L : Language.{u, v}) (T : L.Theory) :
    (syntacticDoctrine L T).IsUniversal := inferInstance

/-- Characterization of `existsQuant` on formula classes in `syntacticDoctrine L T`. -/
theorem syntacticDoctrine_existsQuant_mk (C B : CtxCat L)
    (φ : L.Formula (Fin (C ⨯ B).arity)) :
    (syntacticDoctrine L T).existsQuant C B (Theory.BoundedLindenbaum.mk φ) =
      Theory.BoundedLindenbaum.mk (exQuantFormula C B φ) := by
  symm
  apply (syntacticDoctrine L T).eq_existsQuant_of_adj
  intro β
  refine Theory.BoundedLindenbaum.ind (fun ψ ↦ ?_) β
  rw [syntacticDoctrine_reindex_mk, Theory.BoundedLindenbaum.mk_le_mk,
    Theory.BoundedLindenbaum.mk_le_mk]
  constructor
  · intro h M w xs
    have hxs : xs = default := Subsingleton.elim _ _
    subst hxs
    rw [BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize,
      formula_realize_subst]
    intro hwφ
    have hex : (exQuantFormula C B φ).Realize
        (fun i ↦ ((prod.fst : C ⨯ B ⟶ C) i).realize w) := by
      rw [exQuantFormula_realize_iff_exists_fst]
      exact ⟨w, fun _ ↦ rfl, hwφ⟩
    exact BoundedFormula.realize_imp.1
      (Theory.ModelsBoundedFormula.realize_boundedFormula h M
        (v := fun i ↦ ((prod.fst : C ⨯ B ⟶ C) i).realize w)) hex
  · intro h M u xs
    have hxs : xs = default := Subsingleton.elim _ _
    subst hxs
    rw [BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize,
      exQuantFormula_realize_iff_exists_fst]
    rintro ⟨w, hwu, hwφ⟩
    have hψ := BoundedFormula.realize_imp.1
      (Theory.ModelsBoundedFormula.realize_boundedFormula h M (v := w) (xs := default))
    rw [← Formula.Realize, ← Formula.Realize, formula_realize_subst] at hψ
    have h' := hψ hwφ
    have hfun : (fun i ↦ ((prod.fst : C ⨯ B ⟶ C) i).realize w) = u := funext hwu
    rwa [hfun] at h'

/-- All fibers of `syntacticDoctrine L T` are non-trivial if and only if `T` is satisfiable. -/
theorem syntacticDoctrine_nontrivial_fibers_iff (L : Language.{u, v}) (T : L.Theory) :
    (∀ X : CtxCat L, Nontrivial ((syntacticDoctrine L T).fiber X)) ↔ T.IsSatisfiable := by
  constructor
  · intro h
    exact (Theory.BoundedLindenbaum.nontrivial_iff (T := T) (α := Fin 0) (n := 0)).1 (h ⟨0⟩)
  · intro hsat X
    exact (Theory.BoundedLindenbaum.nontrivial_iff (T := T) (α := Fin X.arity) (n := 0)).2 hsat

end SyntacticAPI

end Papers.arxiv_2310_08374

