module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Pym, Eike Ritter, Edmund Robinson,
   "Categorical Proof-Theoretic Semantics", arXiv:2302.09031, https://arxiv.org/abs/2302.09031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2302_09031.WorldCategory
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

import PaperLib.Logic.Intuitionistic.Kripke
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Coproduct Interpretation of Disjunction and Incompleteness

Formalization of Section 6 (`\label{sec:disjunction}`,
lines 1838–1964) of Pym, Ritter, and Robinson, *Categorical Proof-Theoretic Semantics*
(`arXiv:2302.09031`), under standard Lean axioms:

- **Coproduct disjunction interpretation**: `coprodSemObj` and `coprodSemSet` replace Sandqvist's
  second-order disjunction clause by `Limits.coprod`, defining validity `CoprodCatValid`.
- **Strong disjunction / distributivity property**: `coprodImpOrNatTrans` constructs a canonical
  natural transformation `coprodSemObj (p ⊃ (q ∨ r)) ⟶ coprodSemObj ((p ⊃ q) ∨ (p ⊃ r))` and
  `coprodCatValid_imp_or_distrib` derives global validity of `(p ⊃ (q ∨ r)) ⊃ ((p ⊃ q) ∨
  (p ⊃ r))`.
- **Harrop atomic-implication chain generalization**: `atomImpChain`, `atomImpChainRule`,
  `atomImpChainCanonicalSection`, `elimAtomImpChainRule`, and `coprodAtomImpChainDisjMap`, together
  with `not_natural_coprodAtomImpChainDisjMap_nil` documenting the base-extension naturality
  obstruction on `insert r B`.
- **Failure of completeness**: Kripke countermodel on `Order.ForkPoset` showing
  `not_njProvable_imp_or_distrib`, yielding `coprodCatValid_and_not_njProvable` and
  `coprodCatValid_incompleteness_nat`.

## Main declarations

- `coprodSemObj`, `coprodSemSet`, `CoprodCatValid`: coproduct-based presheaf semantics.
- `coprodImpOrNatTrans`, `nonempty_coprodImpOrNatTrans`, `coprodCatValid_imp_or_distrib`: canonical
  distributivity morphism and validity.
- `atomImpChain`, `atomImpChainRule`, `atomImpChainCanonicalSection`, `elimAtomImpChainRule`,
  `coprodAtomImpChainDisjMap`, `not_natural_coprodAtomImpChainDisjMap_nil`: Harrop implication
  chain construction (L1944–1960) and naturality counterexample (L1906–1930).
- `not_njProvable_imp_or_distrib`, `coprodCatValid_and_not_njProvable`,
  `coprodCatValid_incompleteness_nat`: failure of intuitionistic completeness for `CoprodCatValid`.

## Source correspondence

- `sn-cpts.tex` (`\label{thm:interpretation-of-v}`, L1886–1964):
  `coprodSemObj`, `coprodImpOrNatTrans`, `atomImpChain`, `coprodAtomImpChainDisjMap`,
  `not_njProvable_imp_or_distrib`.

## Formalization Notes

- `\label{thm:interpretation-of-v}` (L1906–1930): extending `B` by `insert ⟨[], p⟩ B` fails
  naturality when `⟨[], p⟩ ∈ B' \ B` (`not_natural_coprodAtomImpChainDisjMap_nil`); extending the
  context to `(B, p :: P)` yields the genuine natural transformation `coprodImpOrNatTrans`.
-/

public section

namespace Papers.arxiv_2302_09031

open CategoryTheory MonoidalCategory Opposite

universe u

section CoprodPresheafHelpers

variable {W : Type u} [Category.{u} W] {A : Type u}

private abbrev presheafCurryEquiv (F G H : Wᵒᵖ ⥤ Type u) :
    (G ⟶ F.functorHom H) ≃ (F ⊗ G ⟶ H) :=
  FunctorToTypes.functorHomEquiv.{u} F G H

private def functorHomMap {F₁ F₂ G₁ G₂ : Wᵒᵖ ⥤ Type u}
    (α : F₂ ⟶ F₁) (β : G₁ ⟶ G₂) : F₁.functorHom G₁ ⟶ F₂.functorHom G₂ where
  app X := ↾fun (x : (F₁.functorHom G₁).obj X) ↦
    ({ app := fun Y u ↦ α.app Y ≫ x.app Y u ≫ β.app Y
       naturality := fun {Y Z} g u ↦ by
         rw [α.naturality_assoc g, ← Category.assoc (F₁.map g), x.naturality g u]
         simp only [Category.assoc, β.naturality g] } : (F₂.functorHom G₂).obj X)
  naturality {_ _} _ := TypeCat.Hom.ext (TypeCat.Fun.ext
    (funext fun _ ↦ Functor.functorHom_ext fun _ _ ↦ rfl))

private def functorHomCongr {F₁ F₂ G₁ G₂ : Wᵒᵖ ⥤ Type u}
    (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) : F₁.functorHom G₁ ≅ F₂.functorHom G₂ where
  hom := functorHomMap eF.inv eG.hom
  inv := functorHomMap eF.hom eG.inv
  hom_inv_id := NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
    funext fun x ↦ Functor.functorHom_ext fun Y u ↦ by
      change eF.hom.app Y ≫ (eF.inv.app Y ≫ x.app Y u ≫ eG.hom.app Y) ≫ eG.inv.app Y = x.app Y u
      simp
  inv_hom_id := NatTrans.ext <| funext fun _ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <|
    funext fun x ↦ Functor.functorHom_ext fun Y u ↦ by
      change eF.inv.app Y ≫ (eF.hom.app Y ≫ x.app Y u ≫ eG.inv.app Y) ≫ eG.hom.app Y = x.app Y u
      simp

private def functorHomGlobal {F G : Wᵒᵖ ⥤ Type u} (H : Wᵒᵖ ⥤ Type u) (α : F ⟶ G) :
    H ⟶ F.functorHom G :=
  (presheafCurryEquiv F H G).symm (CartesianMonoidalCategory.fst F H ≫ α)


end CoprodPresheafHelpers

section CoprodBaseHelpers

variable {A : Type u}

private lemma substLift_var_eq_lift {B : Base A} {P Q : List A}
    (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) :
    ∀ (R : List A) {a : A} (v : BaseVar a (R ++ P)),
      BaseDeriv.substLift (fun {x} (w : BaseVar x P) ↦ BaseDeriv.var (B := B) (ρ w)) R v =
        .var (BaseVar.lift ρ R v)
  | [], _, _ | _ :: _, _, .head => rfl
  | _ :: xs, _, .tail v => by
      simp only [BaseDeriv.substLift_cons_tail, BaseDeriv.weakenHead_def,
        substLift_var_eq_lift ρ xs v, BaseDeriv.weaken_var, BaseVar.lift_cons_tail]

private lemma subst_var_eq_weaken {B : Base A} {P Q : List A}
    (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) :
    ∀ {r : A} (d : BaseDeriv B P r), d.subst (fun v ↦ BaseDeriv.var (ρ v)) = d.weaken ρ
  | _, .var _ => rfl
  | _, .app R hR f => congrArg (BaseDeriv.app R hR) (funext fun i ↦ by
      rw [BaseDeriv.subst_congr (fun v ↦ substLift_var_eq_lift ρ (R.premises[i]).1 v) (f i),
        subst_var_eq_weaken _ (f i)])

private def liftConsHom {w₁ w₂ : BaseCtx A} (u : w₁ ⟶ w₂) (a : A) :
    (⟨w₁.base, a :: w₁.ctx⟩ : BaseCtx A) ⟶ ⟨w₂.base, a :: w₂.ctx⟩ where
  le_base := u.le_base
  substMap := BaseDeriv.substLift u.substMap [a]

private lemma liftConsHom_comp_ofConsTail {w₁ w₂ : BaseCtx A} (u : w₁ ⟶ w₂) (a : A) :
    liftConsHom u a ≫ BaseCtx.ofConsTail w₂.base a w₂.ctx =
      BaseCtx.ofConsTail w₁.base a w₁.ctx ≫ u := BaseCtx.Hom.ext fun v ↦ by
  simp only [BaseCtx.comp_substMap, BaseCtx.ofConsTail_substMap, BaseDeriv.mono_var,
    BaseDeriv.subst_var, liftConsHom, BaseDeriv.substLift_cons_tail, BaseDeriv.substLift_nil,
    BaseDeriv.weakenHead_def]
  change (u.substMap v).weaken (fun w ↦ .tail w) =
    ((u.substMap v).mono Set.Subset.rfl).subst (fun w ↦ .var (.tail w))
  rw [BaseDeriv.mono_refl, subst_var_eq_weaken]

private def castConcl {C : Base A} {P : List A} {a b : A} (h : a = b) (d : BaseDeriv C P a) :
    BaseDeriv C P b := h ▸ d

private lemma castConcl_mono {C D : Base A} (hCD : C ⊆ D) {P : List A} {a b : A}
    (h : a = b) (d : BaseDeriv C P a) :
    (castConcl h d).mono hCD = castConcl h (d.mono hCD) := by
  cases h; rfl

end CoprodBaseHelpers

/-! ### Section 6: Coproduct Interpretation of Disjunction & Incompleteness -/

section CoproductDisjunction

variable {A : Type u}

/-- Modified presheaf interpretation replacing Sandqvist's disjunction clause by the categorical
binary coproduct `Limits.coprod` in `(BaseCtx A)ᵒᵖ ⥤ Type u`. -/
@[expose] noncomputable def coprodSemObj : IntFormula A → ((BaseCtx A)ᵒᵖ ⥤ Type u)
  | .var p => semAtom p
  | .bot => forallAtoms semAtom
  | .and φ ψ => coprodSemObj φ ⊗ coprodSemObj ψ
  | .imp φ ψ => (coprodSemObj φ).functorHom (coprodSemObj ψ)
  | .or φ ψ => Limits.coprod (coprodSemObj φ) (coprodSemObj ψ)

@[simp] lemma coprodSemObj_var (p : A) : coprodSemObj (IntFormula.var p) = semAtom p := rfl
@[simp] lemma coprodSemObj_bot : coprodSemObj (.bot : IntFormula A) = forallAtoms semAtom := rfl
@[simp] lemma coprodSemObj_and (φ ψ : IntFormula A) :
    coprodSemObj (φ.and ψ) = (coprodSemObj φ ⊗ coprodSemObj ψ) := rfl
@[simp] lemma coprodSemObj_imp (φ ψ : IntFormula A) :
    coprodSemObj (φ.imp ψ) = (coprodSemObj φ).functorHom (coprodSemObj ψ) := rfl
@[simp] lemma coprodSemObj_or (φ ψ : IntFormula A) :
    coprodSemObj (φ.or ψ) = Limits.coprod (coprodSemObj φ) (coprodSemObj ψ) := rfl

/-- Set-context interpretation under `coprodSemObj`. -/
noncomputable def coprodSemSet (Γ : Set (IntFormula A)) : (BaseCtx A)ᵒᵖ ⥤ Type u where
  obj w := ∀ γ : Γ, (coprodSemObj γ.1).obj w
  map {_ _} f := ↾fun s γ ↦ (coprodSemObj γ.1).map f (s γ)
  map_id _ := by ext s γ; simp
  map_comp _ _ := by ext s γ; simp

/-- Categorical validity under the coproduct interpretation of disjunction. -/
def CoprodCatValid (Γ : Set (IntFormula A)) (φ : IntFormula A) : Prop :=
  Nonempty (coprodSemSet Γ ⟶ coprodSemObj φ)

lemma coprodCatValid_def (Γ : Set (IntFormula A)) (φ : IntFormula A) :
    CoprodCatValid Γ φ = Nonempty (coprodSemSet Γ ⟶ coprodSemObj φ) := by
  delta CoprodCatValid; rfl

@[simp, grind =] lemma coprodCatValid_iff {Γ : Set (IntFormula A)} {φ : IntFormula A} :
    CoprodCatValid Γ φ ↔ Nonempty (coprodSemSet Γ ⟶ coprodSemObj φ) := by
  rw [coprodCatValid_def]

private def consSubstEnv {B : Base A} {p : A} {P Q : List A}
    (Ψ : BaseDeriv B Q p) (σ : ∀ {a}, BaseVar a P → BaseDeriv B Q a) :
    ∀ {a}, BaseVar a (p :: P) → BaseDeriv B Q a
  | _, .head => Ψ | _, .tail v => σ v

private def abstractConsVar (F : (BaseCtx A)ᵒᵖ ⥤ Type u) {w : BaseCtx A} {p : A}
    (x : F.obj (op ⟨w.base, p :: w.ctx⟩)) : ((semAtom p).functorHom F).obj (op w) where
  app Y u := ↾fun (Ψ : BaseDeriv Y.unop.base Y.unop.ctx p) ↦
    let f : Y.unop ⟶ ⟨w.base, p :: w.ctx⟩ :=
      { le_base := u.unop.le_base, substMap := consSubstEnv Ψ u.unop.substMap }
    F.map f.op x
  naturality {Y₁ Y₂} h u := ConcreteCategory.hom_ext _ _ fun Ψ ↦ by
    let wCons : BaseCtx A := ⟨w.base, p :: w.ctx⟩
    let f₁ : Y₁.unop ⟶ wCons :=
      { le_base := u.unop.le_base, substMap := consSubstEnv Ψ u.unop.substMap }
    let f₂ : Y₂.unop ⟶ wCons :=
      { le_base := (u ≫ h).unop.le_base
        substMap := consSubstEnv ((semAtom p).map h Ψ) (u ≫ h).unop.substMap }
    have hf : f₂ = h.unop ≫ f₁ := BaseCtx.Hom.ext fun (v : BaseVar _ (p :: w.ctx)) ↦ by
      cases v <;> rfl
    change F.map f₂.op x = F.map h (F.map f₁.op x)
    rw [hf, op_comp]
    exact congr($(F.map_comp f₁.op h) x)

private lemma homObjOfConsDeriv_liftConsHom {p s : A} {w₁ w₂ : BaseCtx A}
    (g : w₂ ⟶ w₁) (d : BaseDeriv w₁.base (p :: w₁.ctx) s) :
    abstractConsVar (semAtom s) (w := w₂)
        ((d.mono g.le_base).subst (BaseDeriv.substLift g.substMap [p])) =
      ((semAtom p).functorHom (semAtom s)).map g.op (abstractConsVar (semAtom s) (w := w₁) d) := by
  refine Functor.functorHom_ext fun Y u ↦ ?_
  ext (Ψ : BaseDeriv Y.unop.base Y.unop.ctx p)
  change (((d.mono g.le_base).subst (BaseDeriv.substLift g.substMap [p])).mono
      u.unop.le_base).subst (consSubstEnv Ψ u.unop.substMap) =
    (d.mono (g.le_base.trans u.unop.le_base)).subst (consSubstEnv Ψ (u.unop ≫ g).substMap)
  rw [BaseDeriv.mono_subst, BaseDeriv.subst_subst, BaseDeriv.mono_trans]
  refine BaseDeriv.subst_congr (fun v ↦ ?_) (d.mono _)
  cases v with
  | head => rfl
  | tail w =>
      simp only [BaseDeriv.substLift_cons_tail, BaseDeriv.substLift_nil,
        BaseDeriv.weakenHead_def, BaseDeriv.mono_weaken, BaseDeriv.weaken_subst]; rfl

private def sumImpOrNatTrans (p q r : A) :
    (semAtom p).functorHom (FunctorToTypes.coprod (semAtom q) (semAtom r)) ⟶
      FunctorToTypes.coprod
        ((semAtom p).functorHom (semAtom q)) ((semAtom p).functorHom (semAtom r)) where
  app w := ↾fun η ↦
    match η.app (op ⟨w.unop.base, p :: w.unop.ctx⟩)
        (BaseCtx.ofConsTail w.unop.base p w.unop.ctx).op (.var .head) with
    | .inl dq => .inl (abstractConsVar (semAtom q) (w := w.unop) dq)
    | .inr dr => .inr (abstractConsVar (semAtom r) (w := w.unop) dr)
  naturality {w₁ w₂} g := by
    ext η
    have hcomm : (BaseCtx.ofConsTail w₁.unop.base p w₁.unop.ctx).op ≫ (liftConsHom g.unop p).op =
        g ≫ (BaseCtx.ofConsTail w₂.unop.base p w₂.unop.ctx).op :=
      Quiver.Hom.unop_inj (liftConsHom_comp_ofConsTail g.unop p)
    have hnat := congr($(η.naturality (liftConsHom g.unop p).op
      (BaseCtx.ofConsTail w₁.unop.base p w₁.unop.ctx).op)
      (BaseDeriv.var (.head : BaseVar p (p :: w₁.unop.ctx))))
    change η.app (op ⟨w₂.unop.base, p :: w₂.unop.ctx⟩)
        ((BaseCtx.ofConsTail w₁.unop.base p w₁.unop.ctx).op ≫ (liftConsHom g.unop p).op)
        (.var .head) =
      Sum.map ((semAtom q).map (liftConsHom g.unop p).op)
        ((semAtom r).map (liftConsHom g.unop p).op)
        (η.app (op ⟨w₁.unop.base, p :: w₁.unop.ctx⟩)
          (BaseCtx.ofConsTail w₁.unop.base p w₁.unop.ctx).op (.var .head)) at hnat
    rw [hcomm] at hnat
    change (match η.app (op ⟨w₂.unop.base, p :: w₂.unop.ctx⟩)
          (g ≫ (BaseCtx.ofConsTail w₂.unop.base p w₂.unop.ctx).op) (.var .head) with
        | .inl dq => Sum.inl (abstractConsVar (semAtom q) (w := w₂.unop) dq)
        | .inr dr => Sum.inr (abstractConsVar (semAtom r) (w := w₂.unop) dr)) =
      Sum.map (((semAtom p).functorHom (semAtom q)).map g)
        (((semAtom p).functorHom (semAtom r)).map g)
        (match η.app (op ⟨w₁.unop.base, p :: w₁.unop.ctx⟩)
            (BaseCtx.ofConsTail w₁.unop.base p w₁.unop.ctx).op (.var .head) with
        | .inl dq => Sum.inl (abstractConsVar (semAtom q) (w := w₁.unop) dq)
        | .inr dr => Sum.inr (abstractConsVar (semAtom r) (w := w₁.unop) dr))
    rw [hnat]
    cases η.app (op ⟨w₁.unop.base, p :: w₁.unop.ctx⟩)
        (BaseCtx.ofConsTail w₁.unop.base p w₁.unop.ctx).op (.var .head) with
    | inl dq => exact congrArg Sum.inl (homObjOfConsDeriv_liftConsHom g.unop dq)
    | inr dr => exact congrArg Sum.inr (homObjOfConsDeriv_liftConsHom g.unop dr)

/-- Under the binary-coproduct interpretation of disjunction, there is a canonical natural
transformation from `coprodSemObj (p ⊃ (q ∨ r))` to `coprodSemObj ((p ⊃ q) ∨ (p ⊃ r))` for all
atoms `p q r : A`. -/
noncomputable def coprodImpOrNatTrans (p q r : A) :
    coprodSemObj ((IntFormula.var p).imp ((IntFormula.var q).or (.var r))) ⟶
      coprodSemObj (((IntFormula.var p).imp (.var q)).or ((IntFormula.var p).imp (.var r))) :=
  functorHomMap (𝟙 (semAtom p)) (FunctorToTypes.binaryCoproductIso (semAtom q) (semAtom r)).hom ≫
    sumImpOrNatTrans p q r ≫
    (FunctorToTypes.binaryCoproductIso
      ((semAtom p).functorHom (semAtom q)) ((semAtom p).functorHom (semAtom r))).inv

/-- Nonemptiness of natural transformations from `coprodSemObj (p ⊃ (q ∨ r))` to
`coprodSemObj ((p ⊃ q) ∨ (p ⊃ r))` for all atoms `p q r : A`. -/
theorem nonempty_coprodImpOrNatTrans (p q r : A) :
    Nonempty (coprodSemObj ((IntFormula.var p).imp ((IntFormula.var q).or (.var r))) ⟶
      coprodSemObj (((IntFormula.var p).imp (.var q)).or ((IntFormula.var p).imp (.var r)))) :=
  ⟨coprodImpOrNatTrans p q r⟩

/-- Global validity under `CoprodCatValid` of `(p ⊃ (q ∨ r)) ⊃ ((p ⊃ q) ∨ (p ⊃ r))`. -/
theorem coprodCatValid_imp_or_distrib (p q r : A) :
    CoprodCatValid (∅ : Set (IntFormula A))
      (((IntFormula.var p).imp ((IntFormula.var q).or (.var r))).imp
        (((IntFormula.var p).imp (.var q)).or ((IntFormula.var p).imp (.var r)))) :=
  ⟨functorHomGlobal (coprodSemSet ∅) (coprodImpOrNatTrans p q r)⟩

/-- Iterated atomic implication formula `p₁ ⊃ ⋯ ⊃ pₙ ⊃ p₀`. -/
@[expose] def atomImpChain : List A → A → IntFormula A
  | [], p₀ => .var p₀
  | p :: ps, p₀ => (IntFormula.var p).imp (atomImpChain ps p₀)

@[simp] lemma atomImpChain_nil (p₀ : A) : atomImpChain ([] : List A) p₀ = .var p₀ := rfl
@[simp] lemma atomImpChain_cons (p : A) (ps : List A) (p₀ : A) :
    atomImpChain (p :: ps) p₀ = (IntFormula.var p).imp (atomImpChain ps p₀) := rfl

/-- First-order atomic rule `((⇒ p₁), ..., (⇒ pₙ)) ⇒ p₀` associated to `atomImpChain ps p₀`. -/
@[expose] def atomImpChainRule (ps : List A) (p₀ : A) : BaseRule A :=
  ⟨ps.map (fun a ↦ ([], a)), p₀⟩

lemma atomImpChainRule_def (ps : List A) (p₀ : A) :
    atomImpChainRule ps p₀ = ⟨ps.map (fun a ↦ ([], a)), p₀⟩ := rfl

private noncomputable def evalAtomImpChain :
    ∀ {ps : List A} {p₀ : A} {w : BaseCtx A},
      (coprodSemObj (atomImpChain ps p₀)).obj (op w) →
      ((i : Fin ps.length) → BaseDeriv w.base w.ctx ps[i]) → BaseDeriv w.base w.ctx p₀
  | [], _, _, d, _ => d
  | _ :: ps, _, w, f, args =>
      evalAtomImpChain (ps := ps)
        (f.app (op w) (𝟙 (op w)) (args ⟨0, Nat.zero_lt_succ _⟩)) (fun i ↦ args i.succ)

private lemma evalAtomImpChain_map :
    ∀ {ps : List A} {p₀ : A} {w₁ w₂ : BaseCtx A} (h : w₂ ⟶ w₁)
      (Ψ : (coprodSemObj (atomImpChain ps p₀)).obj (op w₁))
      (args : (i : Fin ps.length) → BaseDeriv w₁.base w₁.ctx ps[i]),
      (semAtom p₀).map h.op (evalAtomImpChain Ψ args) =
        evalAtomImpChain ((coprodSemObj (atomImpChain ps p₀)).map h.op Ψ)
          (fun i ↦ (semAtom ps[i]).map h.op (args i))
  | [], _, _, _, _, _, _ => rfl
  | p :: ps, p₀, w₁, w₂, h, Ψ, args => by
      dsimp only [evalAtomImpChain]; rw [evalAtomImpChain_map h]; congr 1
      have hnat := congr($(Ψ.naturality h.op (𝟙 (op w₁))) (args ⟨0, Nat.zero_lt_succ _⟩))
      change Ψ.app (op w₂) (𝟙 (op w₁) ≫ h.op)
          ((semAtom p).map h.op (args ⟨0, Nat.zero_lt_succ _⟩)) =
        (coprodSemObj (atomImpChain ps p₀)).map h.op
          (Ψ.app (op w₁) (𝟙 (op w₁)) (args ⟨0, Nat.zero_lt_succ _⟩)) at hnat
      have hid : 𝟙 (op w₁) ≫ h.op = h.op ≫ 𝟙 (op w₂) := by simp
      rw [hid] at hnat; exact hnat.symm

private noncomputable def abstractConsChain :
    ∀ (ps : List A) {p₀ : A} {B : Base A} {P : List A},
      BaseDeriv B (ps.reverse ++ P) p₀ → (coprodSemObj (atomImpChain ps p₀)).obj (op ⟨B, P⟩)
  | [], _, _, _, d => d
  | p :: ps, p₀, B, P, d =>
      have hd : BaseDeriv B (ps.reverse ++ (p :: P)) p₀ := by
        simpa [List.reverse_cons, List.append_assoc] using d
      abstractConsVar (coprodSemObj (atomImpChain ps p₀)) (w := ⟨B, P⟩)
        (abstractConsChain ps hd)

/-- Canonical inhabitant of `(coprodSemObj (atomImpChain ps p₀)).obj (op w)` whenever
`atomImpChainRule ps p₀ ∈ w.base`. -/
noncomputable def atomImpChainCanonicalSection (ps : List A) (p₀ : A) {w : BaseCtx A}
    (hR : atomImpChainRule ps p₀ ∈ w.base) :
    (coprodSemObj (atomImpChain ps p₀)).obj (op w) :=
  abstractConsChain ps (B := w.base) (P := w.ctx) <|
    .app (atomImpChainRule ps p₀) hR fun ⟨idx, hidx⟩ ↦
      have hj : idx < ps.length := by simpa [atomImpChainRule] using hidx
      have hmem : ps[idx]'hj ∈ ps.reverse ++ w.ctx :=
        List.mem_append_left _ (List.mem_reverse.mpr (List.getElem_mem hj))
      have hv : BaseVar (ps[idx]'hj) ([] ++ (ps.reverse ++ w.ctx)) :=
        Classical.choice (BaseVar.nonempty_iff_mem.mpr hmem)
      by simpa [atomImpChainRule] using BaseDeriv.var hv

private lemma castConcl_subst {C : Base A} {P Q : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv C Q a)
    {a b : A} (h : a = b) (d : BaseDeriv C P a) :
    (castConcl h d).subst σ = castConcl h (d.subst σ) := by
  cases h; rfl

private def castCtxDeriv {D : Base A} {P₁ P₂ : List A} (hP : P₁ = P₂) {r : A}
    (d : BaseDeriv D P₁ r) : BaseDeriv D P₂ r := hP ▸ d

private def castCtxVar {P₁ P₂ : List A} (hP : P₁ = P₂) {a : A} (v : BaseVar a P₁) :
    BaseVar a P₂ := hP ▸ v

private lemma castCtxVar_cons_head {P₁ P₂ : List A} (hP : P₁ = P₂) (x : A) :
    castCtxVar (congrArg (x :: ·) hP) (.head : BaseVar x (x :: P₁)) = .head := by
  cases hP; rfl

private lemma castCtxVar_cons_tail {P₁ P₂ : List A} (hP : P₁ = P₂) (x : A) {a : A}
    (v : BaseVar a P₁) :
    castCtxVar (congrArg (x :: ·) hP) (.tail v : BaseVar a (x :: P₁)) =
      .tail (castCtxVar hP v) := by
  cases hP; rfl

private lemma castCtxDeriv_cons_head {D : Base A} {P₁ P₂ : List A} (hP : P₁ = P₂) (x : A) :
    castCtxDeriv (congrArg (x :: ·) hP) (.var .head : BaseDeriv D (x :: P₁) x) = .var .head := by
  cases hP; rfl

private lemma castCtxDeriv_weakenHead {D : Base A} {P₁ P₂ : List A} (hP : P₁ = P₂) (x : A)
    {r : A} (d : BaseDeriv D P₁ r) :
    castCtxDeriv (congrArg (x :: ·) hP) (d.weakenHead x) =
      (castCtxDeriv hP d).weakenHead x := by
  cases hP; rfl

private lemma substLift_append {D : Base A} {Q₁ Q₂ : List A}
    (τ : ∀ {a}, BaseVar a Q₁ → BaseDeriv D Q₂ a) (L S : List A) :
    ∀ {a : A} (v : BaseVar a ((L ++ S) ++ Q₁)),
      castCtxDeriv (List.append_assoc L S Q₂) (BaseDeriv.substLift τ (L ++ S) v) =
        BaseDeriv.substLift (BaseDeriv.substLift τ S) L
          (castCtxVar (List.append_assoc L S Q₁) v) := by
  induction L with
  | nil =>
      intro a v
      have h₁ : List.append_assoc ([] : List A) S Q₁ = rfl := Subsingleton.elim _ _
      have h₂ : List.append_assoc ([] : List A) S Q₂ = rfl := Subsingleton.elim _ _
      rw [h₁, h₂]; rfl
  | cons x xs ih =>
      intro a v
      have h₁ : List.append_assoc (x :: xs) S Q₁ = congrArg (x :: ·) (List.append_assoc xs S Q₁) :=
        Subsingleton.elim _ _
      have h₂ : List.append_assoc (x :: xs) S Q₂ = congrArg (x :: ·) (List.append_assoc xs S Q₂) :=
        Subsingleton.elim _ _
      simp only [List.cons_append] at v ⊢
      cases v with
      | head =>
          rw [h₁, h₂, castCtxVar_cons_head (List.append_assoc xs S Q₁) x,
            BaseDeriv.substLift_cons_head]
          exact castCtxDeriv_cons_head (List.append_assoc xs S Q₂) x
      | tail w =>
          rw [h₁, h₂, castCtxVar_cons_tail (List.append_assoc xs S Q₁) x w,
            BaseDeriv.substLift_cons_tail, BaseDeriv.substLift_cons_tail,
            castCtxDeriv_weakenHead (List.append_assoc xs S Q₂) x, ih w]

private lemma mono_subst_castCtxDeriv {D₁ D₂ : Base A} (hD : D₁ ⊆ D₂)
    {P₁ P₂ Q₁ Q₂ : List A} (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
    (σ₁ : ∀ {a}, BaseVar a P₁ → BaseDeriv D₂ Q₁ a)
    (σ₂ : ∀ {a}, BaseVar a P₂ → BaseDeriv D₂ Q₂ a)
    (hσ : ∀ {a} (v : BaseVar a P₁), castCtxDeriv hQ (σ₁ v) = σ₂ (castCtxVar hP v))
    {r : A} (d : BaseDeriv D₁ P₁ r) :
    ((castCtxDeriv hP d).mono hD).subst σ₂ = castCtxDeriv hQ ((d.mono hD).subst σ₁) := by
  subst hP hQ
  dsimp only [castCtxDeriv, castCtxVar] at hσ ⊢
  exact BaseDeriv.subst_congr (fun v ↦ (hσ v).symm) (d.mono hD)

private noncomputable def elimAtomImpChainDerivAux {ps : List A} {p₀ : A} {B D : Base A}
    (hBD : B ⊆ D) {P Q : List A} (σ : ∀ {a}, BaseVar a P → BaseDeriv D Q a)
    (Ψ : (coprodSemObj (atomImpChain ps p₀)).obj (op ⟨D, Q⟩)) :
    ∀ {ctx : List A} {s : A},
      BaseDeriv (insert (atomImpChainRule ps p₀) B) ctx s →
      ∀ {S : List A}, ctx = S ++ P → BaseDeriv D (S ++ Q) s
  | _, _, .var v, S, hctx => BaseDeriv.substLift σ S (hctx ▸ v)
  | ctx, _, .app R hR args, S, hctx => by
      classical
      exact if h : R = atomImpChainRule ps p₀ then
        let ΨS := (coprodSemObj (atomImpChain ps p₀)).map (BaseCtx.ofAppendRight D S Q).op Ψ
        let premDerivs : (j : Fin ps.length) → BaseDeriv D (S ++ Q) ps[j] := fun ⟨idx, hidx⟩ ↦
          let i : Fin R.premises.length := ⟨idx, by simpa [h, atomImpChainRule] using hidx⟩
          have hp1 : (R.premises[i]).1 ++ ctx = S ++ P := by simp [h, atomImpChainRule, i, hctx]
          have hp2 : (R.premises[i]).2 = ps[idx] := by simp [h, atomImpChainRule, i]
          castConcl hp2 (elimAtomImpChainDerivAux hBD σ Ψ (args i) hp1)
        have hconc : R.conclusion = p₀ := by simp [h, atomImpChainRule]
        castConcl hconc.symm (evalAtomImpChain ΨS premDerivs)
      else
        .app R (hBD ((Set.mem_insert_iff.mp hR).resolve_left h)) fun i ↦
          castCtxDeriv (List.append_assoc (R.premises[i]).1 S Q)
            (elimAtomImpChainDerivAux hBD σ Ψ (args i) (by simp [hctx, List.append_assoc]))

private lemma substLift_appendRight {D : Base A} {Q₁ Q₂ : List A}
    (τ : ∀ {a}, BaseVar a Q₁ → BaseDeriv D Q₂ a) :
    ∀ (S : List A) {a : A} (v : BaseVar a Q₁),
      BaseDeriv.substLift τ S (BaseVar.appendRight S v) = (τ v).weakenPrefix S
  | [], _, v => (BaseDeriv.weaken_id (τ v)).symm
  | _ :: xs, _, v => by
      simp only [BaseVar.appendRight, BaseDeriv.substLift_cons_tail,
        substLift_appendRight τ xs v, BaseDeriv.weakenHead_def, BaseDeriv.weakenPrefix_def,
        BaseDeriv.weaken_weaken]

private lemma ofAppendRight_liftSubst {D₁ D₂ : Base A} (hD : D₁ ⊆ D₂) {S Q₁ Q₂ : List A}
    (τ : ∀ {a}, BaseVar a Q₁ → BaseDeriv D₂ Q₂ a) :
    ({ le_base := hD, substMap := BaseDeriv.substLift τ S } :
        BaseCtx.Hom ⟨D₂, S ++ Q₂⟩ ⟨D₁, S ++ Q₁⟩) ≫ BaseCtx.ofAppendRight D₁ S Q₁ =
      BaseCtx.ofAppendRight D₂ S Q₂ ≫
        ({ le_base := hD, substMap := τ } : BaseCtx.Hom ⟨D₂, Q₂⟩ ⟨D₁, Q₁⟩) :=
  BaseCtx.Hom.ext fun v ↦ by
    change BaseDeriv.substLift τ S (BaseVar.appendRight S v) =
      ((τ v).mono Set.Subset.rfl).subst (fun w ↦ .var (BaseVar.appendRight S w))
    rw [substLift_appendRight, BaseDeriv.mono_refl, subst_var_eq_weaken, BaseDeriv.weakenPrefix_def]

private lemma substLift_comp_mono {D₁ D₂ : Base A} (hD : D₁ ⊆ D₂) {P Q₁ Q₂ : List A}
    (σ : ∀ {a}, BaseVar a P → BaseDeriv D₁ Q₁ a) (τ : ∀ {a}, BaseVar a Q₁ → BaseDeriv D₂ Q₂ a) :
    ∀ (S : List A) {a : A} (v : BaseVar a (S ++ P)),
      ((BaseDeriv.substLift σ S v).mono hD).subst (BaseDeriv.substLift τ S) =
        BaseDeriv.substLift (fun w ↦ ((σ w).mono hD).subst τ) S v
  | [], _, _ | _ :: _, _, .head => rfl
  | q :: xs, _, .tail v => by
      simp only [BaseDeriv.substLift_cons_tail, BaseDeriv.weakenHead_def, BaseDeriv.mono_weaken,
        BaseDeriv.weaken_subst]
      exact (BaseDeriv.subst_weaken _ _ _).symm.trans
        (congrArg (BaseDeriv.weakenHead q) (substLift_comp_mono hD σ τ xs v))

private lemma elimAtomImpChainDerivAux_naturality {ps : List A} {p₀ : A} {B D₁ D₂ : Base A}
    {P Q₁ Q₂ : List A} (u : (⟨D₁, Q₁⟩ : BaseCtx A) ⟶ ⟨B, P⟩)
    (h : (⟨D₂, Q₂⟩ : BaseCtx A) ⟶ ⟨D₁, Q₁⟩)
    (Ψ : (coprodSemObj (atomImpChain ps p₀)).obj (op ⟨D₁, Q₁⟩)) :
    ∀ {ctx : List A} {s : A}
      (d : BaseDeriv (insert (atomImpChainRule ps p₀) B) ctx s)
      {S : List A} (hctx : ctx = S ++ P),
      ((elimAtomImpChainDerivAux u.le_base u.substMap Ψ d hctx).mono h.le_base).subst
          (BaseDeriv.substLift h.substMap S) =
        elimAtomImpChainDerivAux (u.le_base.trans h.le_base) (h ≫ u).substMap
          ((coprodSemObj (atomImpChain ps p₀)).map h.op Ψ) d hctx := by
  intro ctx s d
  induction d with
  | var v =>
      intro S hctx; subst hctx
      dsimp only [elimAtomImpChainDerivAux]
      exact substLift_comp_mono h.le_base u.substMap h.substMap S v
  | app R hR args ih =>
      intro S hctx; subst hctx; classical
      dsimp only [elimAtomImpChainDerivAux]
      by_cases hEqR : R = atomImpChainRule ps p₀
      · subst hEqR; simp only [↓reduceDIte]
        let G := coprodSemObj (atomImpChain ps p₀)
        let hLift : (⟨D₂, S ++ Q₂⟩ : BaseCtx A) ⟶ ⟨D₁, S ++ Q₁⟩ :=
          { le_base := h.le_base, substMap := BaseDeriv.substLift h.substMap S }
        have heval := evalAtomImpChain_map hLift
          (G.map (BaseCtx.ofAppendRight D₁ S Q₁).op Ψ)
          (fun ⟨idx, hidx⟩ ↦
            let i : Fin (atomImpChainRule ps p₀).premises.length :=
              ⟨idx, by simpa [atomImpChainRule] using hidx⟩
            have hp2 : ((atomImpChainRule ps p₀).premises[i]).2 = ps[idx] := by
              simp [atomImpChainRule, i]
            castConcl hp2 (elimAtomImpChainDerivAux u.le_base u.substMap Ψ (args i)
              (by simp [atomImpChainRule, i])))
        change ((castConcl _ _).mono hLift.le_base).subst hLift.substMap = castConcl _ _
        rw [castConcl_mono, castConcl_subst]
        refine congrArg (castConcl _) ?_
        change (semAtom p₀).map hLift.op _ = _
        rw [heval]
        have hcomm : (BaseCtx.ofAppendRight D₁ S Q₁).op ≫ hLift.op =
            h.op ≫ (BaseCtx.ofAppendRight D₂ S Q₂).op :=
          Quiver.Hom.unop_inj (ofAppendRight_liftSubst h.le_base h.substMap)
        have hΨ : G.map hLift.op (G.map (BaseCtx.ofAppendRight D₁ S Q₁).op Ψ) =
            G.map (BaseCtx.ofAppendRight D₂ S Q₂).op (G.map h.op Ψ) := by
          have hc₁ := congr($(G.map_comp (BaseCtx.ofAppendRight D₁ S Q₁).op hLift.op) Ψ)
          have hc₂ := congr($(G.map_comp h.op (BaseCtx.ofAppendRight D₂ S Q₂).op) Ψ)
          exact hc₁.symm.trans ((congrArg (fun k ↦ G.map k Ψ) hcomm).trans hc₂)
        rw [hΨ]
        congr 1; funext ⟨idx, hidx⟩
        have hrec := ih ⟨idx, by simpa [atomImpChainRule] using hidx⟩ (S := S)
          (by simp [atomImpChainRule])
        change ((castConcl _ _).mono hLift.le_base).subst hLift.substMap = castConcl _ _
        rw [castConcl_mono, castConcl_subst]
        exact congrArg (castConcl _) hrec
      · simp only [hEqR, ↓reduceDIte, BaseDeriv.mono_app, BaseDeriv.subst_app]
        refine congrArg (BaseDeriv.app R _) (funext fun i ↦ ?_)
        have hrec := ih i (List.append_assoc (R.premises[i]).1 S P).symm
        exact (mono_subst_castCtxDeriv h.le_base
          (List.append_assoc (R.premises[i]).1 S Q₁)
          (List.append_assoc (R.premises[i]).1 S Q₂)
          (BaseDeriv.substLift h.substMap ((R.premises[i]).1 ++ S))
          (BaseDeriv.substLift (BaseDeriv.substLift h.substMap S) (R.premises[i]).1)
          (fun v ↦ substLift_append h.substMap (R.premises[i]).1 S v) _).trans
          (congrArg (castCtxDeriv _) hrec)

/-- Universal elimination property of `insert (atomImpChainRule ps p₀) w.base`: any derivation of
an atom `s` in `insert (atomImpChainRule ps p₀) w.base` induces a section of
`coprodSemObj ((atomImpChain ps p₀).imp (.var s))` at `w`. -/
noncomputable def elimAtomImpChainRule {ps : List A} {p₀ s : A} {w : BaseCtx A}
    (d : BaseDeriv (insert (atomImpChainRule ps p₀) w.base) w.ctx s) :
    (coprodSemObj ((atomImpChain ps p₀).imp (.var s))).obj (op w) where
  app Y u := ↾fun Ψ ↦ elimAtomImpChainDerivAux u.unop.le_base u.unop.substMap Ψ d (S := []) rfl
  naturality {_ _} h u := by
    ext Ψ; exact (elimAtomImpChainDerivAux_naturality u.unop h.unop Ψ d (S := []) rfl).symm

/-- Componentwise disjunction-distribution map for Harrop atomic implication chains
$\phi = p_1 \supset \cdots \supset p_n \supset p_0$: for every world `w = (B, P)`, sends sections
of `coprodSemObj (φ ⊃ (q ∨ r))` at `op w` to sections of `coprodSemObj ((φ ⊃ q) ∨ (φ ⊃ r))` at
`op w`. -/
noncomputable def coprodAtomImpChainDisjMap (ps : List A) (p₀ q r : A) (w : BaseCtx A) :
    (coprodSemObj ((atomImpChain ps p₀).imp ((IntFormula.var q).or (.var r)))).obj (op w) →
      (coprodSemObj (((atomImpChain ps p₀).imp (.var q)).or
        ((atomImpChain ps p₀).imp (.var r)))).obj (op w) := fun η ↦
  let C : Base A := insert (atomImpChainRule ps p₀) w.base
  let wC : BaseCtx A := ⟨C, w.ctx⟩
  let ι : wC ⟶ w := BaseCtx.ofInclusion (Set.subset_insert _ _) w.ctx
  let Φ₀ := atomImpChainCanonicalSection ps p₀ (w := wC) (Set.mem_insert _ _)
  let sSum : BaseDeriv C w.ctx q ⊕ BaseDeriv C w.ctx r :=
    (FunctorToTypes.binaryCoproductIso (semAtom q) (semAtom r)).hom.app (op wC)
      (η.app (op wC) ι.op Φ₀)
  (FunctorToTypes.binaryCoproductIso
    (coprodSemObj ((atomImpChain ps p₀).imp (.var q)))
    (coprodSemObj ((atomImpChain ps p₀).imp (.var r)))).inv.app (op w)
    (Sum.map elimAtomImpChainRule elimAtomImpChainRule sSum)

private def zeroPremDeriv {B : Base A} {P : List A} {p : A} (hR : (⟨[], p⟩ : BaseRule A) ∈ B) :
    BaseDeriv B P p :=
  .app ⟨[], p⟩ hR fun i ↦ nomatch i

/-- The naive base-extension family `coprodAtomImpChainDisjMap [] p p p` (adjoining the rule
`⟨[], p⟩` to `w.base`) fails naturality in `w : BaseCtx A` when `⟨[], p⟩ ∈ B' \ B`, motivating the
context-extension construction `coprodImpOrNatTrans`. -/
theorem not_natural_coprodAtomImpChainDisjMap_nil (p : A) :
    ¬ ∃ θ : coprodSemObj ((IntFormula.var p).imp ((IntFormula.var p).or (.var p))) ⟶
        coprodSemObj (((IntFormula.var p).imp (.var p)).or ((IntFormula.var p).imp (.var p))),
      ∀ (w : BaseCtx A)
        (x : (coprodSemObj ((IntFormula.var p).imp ((IntFormula.var p).or (.var p)))).obj (op w)),
        θ.app (op w) x = coprodAtomImpChainDisjMap [] p p p w x := by
  rintro ⟨θ, hθ⟩
  let R₀ : BaseRule A := atomImpChainRule [] p
  let wR : BaseCtx A := ⟨{R₀}, [p]⟩
  let w₀ : BaseCtx A := ⟨∅, [p]⟩
  let g : wR ⟶ w₀ :=
    { le_base := Set.empty_subset _
      substMap := fun {a} v ↦
        match a, v with
        | _, .head => zeroPremDeriv (B := {R₀}) (P := [p]) (Set.mem_singleton R₀)
        | _, .tail w => nomatch w }
  let η : (coprodSemObj ((IntFormula.var p).imp ((IntFormula.var p).or (.var p)))).obj (op w₀) :=
    { app := fun Y u ↦ ↾fun _ ↦
        (Limits.coprod.inl (X := semAtom p) (Y := semAtom p)).app Y (u.unop.substMap .head)
      naturality := fun {_ _} h u ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        NatTrans.naturality_apply (Limits.coprod.inl (X := semAtom p) (Y := semAtom p)) h
          (u.unop.substMap .head) }
  let isoOut := FunctorToTypes.binaryCoproductIso
    (coprodSemObj ((atomImpChain ([] : List A) p).imp (.var p)))
    (coprodSemObj ((atomImpChain ([] : List A) p).imp (.var p)))
  let θ' := θ ≫ isoOut.hom
  have hnat := NatTrans.naturality_apply θ' g.op η
  have step (w : BaseCtx A)
      (x : (coprodSemObj ((atomImpChain ([] : List A) p).imp
        ((IntFormula.var p).or (.var p)))).obj (op w)) :
      θ'.app (op w) x = Sum.map (elimAtomImpChainRule (ps := []) (p₀ := p) (w := w))
        (elimAtomImpChainRule (ps := []) (p₀ := p) (w := w))
        ((FunctorToTypes.binaryCoproductIso (semAtom p) (semAtom p)).hom.app
          (op ⟨insert (atomImpChainRule [] p) w.base, w.ctx⟩)
          (x.app (op ⟨insert (atomImpChainRule [] p) w.base, w.ctx⟩)
            (BaseCtx.ofInclusion (Set.subset_insert _ _) w.ctx).op
            (atomImpChainCanonicalSection [] p (Set.mem_insert _ _)))) :=
    (congrArg (isoOut.hom.app (op w)) (hθ w x)).trans
      (Iso.inv_hom_id_app_apply isoOut (op w) _)
  have h1 : (FunctorToTypes.binaryCoproductIso (semAtom p) (semAtom p)).hom.app
      (op ⟨insert (atomImpChainRule [] p) w₀.base, w₀.ctx⟩)
      (η.app (op ⟨insert (atomImpChainRule [] p) w₀.base, w₀.ctx⟩)
        (BaseCtx.ofInclusion (Set.subset_insert _ _) w₀.ctx).op
        (atomImpChainCanonicalSection [] p (Set.mem_insert _ _))) =
      .inl (.var .head) :=
    FunctorToTypes.inl_comp_binaryCoproductIso_hom_apply (semAtom p) (semAtom p)
      (op ⟨insert R₀ ∅, [p]⟩) (.var .head)
  have h2 : (FunctorToTypes.binaryCoproductIso (semAtom p) (semAtom p)).hom.app
      (op ⟨insert (atomImpChainRule [] p) wR.base, wR.ctx⟩)
      ((((coprodSemObj ((atomImpChain ([] : List A) p).imp
        ((IntFormula.var p).or (.var p)))).map g.op η).app
        (op ⟨insert (atomImpChainRule [] p) wR.base, wR.ctx⟩)
        (BaseCtx.ofInclusion (Set.subset_insert _ _) wR.ctx).op
        (atomImpChainCanonicalSection [] p (Set.mem_insert _ _)))) =
      .inl (zeroPremDeriv (Set.mem_insert R₀ {R₀})) := by
    have harg : ((((coprodSemObj ((atomImpChain ([] : List A) p).imp
        ((IntFormula.var p).or (.var p)))).map g.op η).app
        (op ⟨insert R₀ {R₀}, [p]⟩)
        (BaseCtx.ofInclusion (Set.subset_insert _ _) [p]).op
        (atomImpChainCanonicalSection [] p (Set.mem_insert _ _)))) =
      (Limits.coprod.inl (X := semAtom p) (Y := semAtom p)).app (op ⟨insert R₀ {R₀}, [p]⟩)
        (zeroPremDeriv (Set.mem_insert R₀ {R₀})) :=
      congrArg ((Limits.coprod.inl (X := semAtom p) (Y := semAtom p)).app _)
        (congrArg (BaseDeriv.app R₀ (Set.mem_insert R₀ {R₀})) (funext fun i ↦ nomatch i))
    exact (congrArg ((FunctorToTypes.binaryCoproductIso (semAtom p) (semAtom p)).hom.app
      (op ⟨insert R₀ {R₀}, [p]⟩)) harg).trans
      (FunctorToTypes.inl_comp_binaryCoproductIso_hom_apply (semAtom p) (semAtom p)
        (op ⟨insert R₀ {R₀}, [p]⟩) (zeroPremDeriv (Set.mem_insert R₀ {R₀})))
  let liftElim (w : BaseCtx A) :=
    Sum.map (elimAtomImpChainRule (ps := []) (p₀ := p) (s := p) (w := w))
      (elimAtomImpChainRule (ps := []) (p₀ := p) (s := p) (w := w))
  have hsum : (Sum.inl (elimAtomImpChainRule (ps := []) (p₀ := p) (w := wR)
      (zeroPremDeriv (Set.mem_insert R₀ {R₀}))) :
      (FunctorToTypes.coprod (coprodSemObj ((atomImpChain ([] : List A) p).imp (.var p)))
        (coprodSemObj ((atomImpChain ([] : List A) p).imp (.var p)))).obj (op wR)) =
      (FunctorToTypes.coprod (coprodSemObj ((atomImpChain ([] : List A) p).imp (.var p)))
        (coprodSemObj ((atomImpChain ([] : List A) p).imp (.var p)))).map g.op
        (Sum.inl (elimAtomImpChainRule (ps := []) (p₀ := p) (w := w₀) (.var .head))) :=
    (congrArg (liftElim wR) h2).symm.trans <|
      (step wR (((coprodSemObj _).map g.op) η)).symm.trans <|
        hnat.trans <| congrArg ((FunctorToTypes.coprod _ _).map g.op) <|
          (step w₀ η).trans (congrArg (liftElim w₀) h1)
  dsimp only [FunctorToTypes.coprod_map, ConcreteCategory.hom_ofHom, Sum.map] at hsum
  injection hsum with hhom
  have heval :
      (elimAtomImpChainRule (ps := []) (p₀ := p) (w := wR)
        (zeroPremDeriv (Set.mem_insert R₀ {R₀}))).app (op wR) (𝟙 (op wR)) (.var .head) =
      (((semAtom p).functorHom (semAtom p)).map g.op
        (elimAtomImpChainRule (ps := []) (p₀ := p) (w := w₀) (.var .head))).app
        (op wR) (𝟙 (op wR)) (.var .head) :=
    DFunLike.congr_fun (congrArg ConcreteCategory.hom
      (Functor.HomObj.congr_app hhom (op wR) (𝟙 (op wR))))
      (BaseDeriv.var (.head : BaseVar p [p]))
  let isVar : ∀ {B : Base A} {P : List A} {r : A}, BaseDeriv B P r → Bool
    | _, _, _, .var _ => true | _, _, _, .app _ _ _ => false
  have hbool := congrArg isVar heval
  have hL : isVar ((elimAtomImpChainRule (ps := []) (p₀ := p) (w := wR)
      (zeroPremDeriv (Set.mem_insert R₀ {R₀}))).app (op wR) (𝟙 (op wR))
      (.var .head)) = true := by
    classical
    change isVar (elimAtomImpChainDerivAux (ps := []) (p₀ := p) Set.Subset.rfl BaseDeriv.var
      (.var .head) (zeroPremDeriv (Set.mem_insert R₀ {R₀})) (S := []) rfl) = true
    simp only [elimAtomImpChainDerivAux, zeroPremDeriv, R₀, atomImpChainRule, List.map_nil,
      ↓reduceDIte, evalAtomImpChain, castConcl]
    rfl
  have hR2 : isVar ((((semAtom p).functorHom (semAtom p)).map g.op
      (elimAtomImpChainRule (ps := []) (p₀ := p) (w := w₀) (.var .head))).app
      (op wR) (𝟙 (op wR)) (.var .head)) = false := by
    change isVar (((zeroPremDeriv (P := [p]) (Set.mem_singleton R₀)).mono
      Set.Subset.rfl).subst BaseDeriv.var) = false
    simp [zeroPremDeriv, isVar]
  rw [hL, hR2] at hbool
  exact Bool.noConfusion hbool

/-- Kripke refutation on `Order.ForkPoset` showing that `(p ⊃ (q ∨ r)) ⊃ ((p ⊃ q) ∨ (p ⊃ r))` is
not derivable in natural deduction whenever `p, q, r` are pairwise distinct atoms. -/
theorem not_njProvable_imp_or_distrib {p q r : A} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ NJProvable (∅ : Set (IntFormula A))
      (((IntFormula.var p).imp ((IntFormula.var q).or (.var r))).imp
        (((IntFormula.var p).imp (.var q)).or ((IntFormula.var p).imp (.var r)))) := by
  classical
  intro hprov
  let upP : UpperSet Order.ForkPoset :=
    ⟨{x | Order.ForkPoset.left ≤ x ∨ Order.ForkPoset.right ≤ x},
      fun _ _ hxy hx ↦ hx.elim (fun h ↦ Or.inl (h.trans hxy)) (fun h ↦ Or.inr (h.trans hxy))⟩
  let V : A → UpperSet Order.ForkPoset := fun a ↦
    if a = p then upP else if a = q then UpperSet.Ici Order.ForkPoset.left
    else if a = r then UpperSet.Ici Order.ForkPoset.right else ⊤
  have hVp : V p = upP := by simp [V]
  have hVq : V q = UpperSet.Ici Order.ForkPoset.left := by simp [V, hpq.symm]
  have hVr : V r = UpperSet.Ici Order.ForkPoset.right := by simp [V, hpr.symm, hqr.symm]
  have hforces := (njProvable_iff_intProvable.mp hprov).forces_of_forall_forces
    (V := V) (w₀ := Order.ForkPoset.root) (fun _ h ↦ h.elim)
  rw [IntFormula.forces_imp] at hforces
  have hprem : IntFormula.Forces V Order.ForkPoset.root
      ((IntFormula.var p).imp ((IntFormula.var q).or (.var r))) := by
    rw [IntFormula.forces_imp]; intro u _ hup
    rw [IntFormula.forces_var, hVp] at hup
    rw [IntFormula.forces_or, IntFormula.forces_var, IntFormula.forces_var, hVq, hVr]
    exact hup
  rcases (IntFormula.forces_or _ _ _ _).mp (hforces le_rfl hprem) with hleft | hright
  · rw [IntFormula.forces_imp] at hleft
    have hq := hleft (Order.ForkPoset.root_le Order.ForkPoset.right)
      (by rw [IntFormula.forces_var, hVp]; exact Or.inr le_rfl)
    rw [IntFormula.forces_var, hVq, UpperSet.mem_Ici_iff] at hq
    exact Order.ForkPoset.not_left_le_right hq
  · rw [IntFormula.forces_imp] at hright
    have hr := hright (Order.ForkPoset.root_le Order.ForkPoset.left)
      (by rw [IntFormula.forces_var, hVp]; exact Or.inl le_rfl)
    rw [IntFormula.forces_var, hVr, UpperSet.mem_Ici_iff] at hr
    exact Order.ForkPoset.not_right_le_left hr

/-- Incompleteness of categorical semantics under the binary-coproduct interpretation of
disjunction: for any three distinct atoms `p, q, r : A`, the formula
`(p ⊃ (q ∨ r)) ⊃ ((p ⊃ q) ∨ (p ⊃ r))` is valid in `CoprodCatValid` yet unprovable in `NJProvable`.
-/
theorem coprodCatValid_and_not_njProvable {p q r : A} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let φ := (((IntFormula.var p).imp ((IntFormula.var q).or (.var r))).imp
      (((IntFormula.var p).imp (.var q)).or ((IntFormula.var p).imp (.var r))))
    CoprodCatValid (∅ : Set (IntFormula A)) φ ∧ ¬ NJProvable (∅ : Set (IntFormula A)) φ :=
  ⟨coprodCatValid_imp_or_distrib p q r, not_njProvable_imp_or_distrib hpq hpr hqr⟩

/-- Concrete non-vacuity witness on `A = ℕ` (`p = 0, q = 1, r = 2`) refuting completeness of
`CoprodCatValid` over an infinite atom carrier. -/
theorem coprodCatValid_incompleteness_nat :
    ∃ φ : IntFormula ℕ,
      CoprodCatValid (∅ : Set (IntFormula ℕ)) φ ∧ ¬ NJProvable (∅ : Set (IntFormula ℕ)) φ :=
  ⟨_, coprodCatValid_and_not_njProvable (p := 0) (q := 1) (r := 2)
    (by decide) (by decide) (by decide)⟩

end CoproductDisjunction

end Papers.arxiv_2302_09031
