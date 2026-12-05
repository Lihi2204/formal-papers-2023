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

import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic

/-!
# Logical Metatheory: Direct Categorical Soundness and Completeness

Formalization of Section 5 (`\label{sec:metatheory}`, lines 1594–1835) of Pym, Ritter, and Robinson,
*Categorical Proof-Theoretic Semantics* (`arXiv:2302.09031`), under standard Lean axioms:

- **Section 5.1 — Direct Categorical Soundness**:
  Structural induction on `NJDeriv L φ` constructing canonical natural transformations
  `njDerivSem : semList L ⟶ semObj φ` (with inner structural induction on `χ` for `semOrElim`
  and `semBotElim`), yielding `CatValidList`, `CatValid`, and `CatBValid` from `NJProvable` and
  `IntProvable`.
- **Section 5.2 — Flattening Natural Transformations & Completeness**:
  Simultaneous structural induction constructing mutual natural transformations between
  `semRestrict (extWorldProp B) φ` and `semRestrict (extWorldProp B) (.var (F.flat φ))` for every
  `φ ∈ Δ` when `baseN F ⊆ B`, restricted to $\mathcal{W}_{\mathcal{B}, (Y : Q)}$; direct
  categorical completeness `CatValid Γ φ → NJProvable Γ φ` for `Γ.Finite` and `[Infinite A]`, plus
  sharpness witnesses.

## Main declarations

- `semOrIntroLeft`, `semOrIntroRight`, `semBotElim`, `semOrElim`, `njDerivSem`,
  `catValidList_of_njDeriv`, `catValid_of_njProvable`, `catValid_of_intProvable`,
  `catBValid_of_njProvable`: categorical soundness.
- `flatteningNatTransExtPair`, `semToFlatExt`, `flatToSemExt`, `extWorldCtxInclusion`,
  `semToFlatCtx`, `flatToSemCtx`, `exists_flattening_natTrans_ctx`,
  `not_isUpwardClosedWorldProp_extWorldCtxProp`,
  `isEmpty_semRestrict_imp_iso_functorHom_extWorldCtx`: flattening transformations and
  subcategory errata.
- `njProvable_of_baseDeriv_baseN`, `njProvable_of_catValid`, `intProvable_of_catValid`,
  `catValid_iff_njProvable`, `catValid_not_njProvable_infinite_ctx`,
  `catValid_not_njProvable_finite_atoms`: categorical completeness.

## Source correspondence

- `sn-cpts.tex` (`\label{thm:CatSoundness}`, L1639–1723):
  `semOrIntroLeft`, `semOrIntroRight`, `semBotElim`, `semOrElim`, `njDerivSem`,
  `catValid_of_njProvable`.
- `sn-cpts.tex` (`\label{lemma:logCompl}`, L1757–1810):
  `flatteningNatTransExtPair`, `semToFlatExt`, `flatToSemExt`, `semToFlatCtx`, `flatToSemCtx`.
- `sn-cpts.tex` (`\label{thm:CatCompleteness}`, L1812–1821):
  `njProvable_of_baseDeriv_baseN`, `njProvable_of_catValid`, `catValid_iff_njProvable`.

## Formalization Notes

- `\label{lemma:logCompl}` (L1763, L1783–1790, L1804–1807): $\mathcal{W}_{\mathcal{B}, (Y : Q)}$
  is not upward-closed (`not_isUpwardClosedWorldProp_extWorldCtxProp`), its intrinsic exponential
  differs from the restricted global exponential
  (`isEmpty_semRestrict_imp_iso_functorHom_extWorldCtx`), the proof omits $\bot$, and L1806 invokes
  $(\phi_i \supset p)^\flat$ for arbitrary $p \in A$ outside finite $\Delta$. Proving both maps on
  $\mathcal{W}_{\mathcal{B}}$ via `IsBaseNRule.orE` and restricting repairs all cases.
- `\label{thm:CatCompleteness}` (L1812–1821): requires `Γ.Finite` and `[Infinite A]`
  (`catValid_not_njProvable_infinite_ctx`, `catValid_not_njProvable_finite_atoms`).
-/

public section

namespace Papers.arxiv_2302_09031

open CategoryTheory MonoidalCategory Opposite

universe u

/-! ### Presheaf Combinators -/

section PresheafCombinators

variable {W : Type u} [Category.{u} W] {A : Type u}

private abbrev presheafCurryEquiv (F G H : Wᵒᵖ ⥤ Type u) :
    (G ⟶ F.functorHom H) ≃ (F ⊗ G ⟶ H) :=
  FunctorToTypes.functorHomEquiv.{u} F G H

private def forallAtomsProj {K : A → (Wᵒᵖ ⥤ Type u)} (p : A) : forallAtoms K ⟶ K p where
  app w := ↾fun (s : ∀ a : A, (K a).obj w) ↦ s p

private def forallAtomsLift {H : Wᵒᵖ ⥤ Type u} {K : A → (Wᵒᵖ ⥤ Type u)}
    (α : ∀ p : A, H ⟶ K p) : H ⟶ forallAtoms K where
  app w := ↾fun (x : H.obj w) (p : A) ↦ (α p).app w x
  naturality {_ _} f := ConcreteCategory.hom_ext _ _ fun x ↦
    funext fun p ↦ NatTrans.naturality_apply (α p) f x

private def forallAtomsCongr {K₁ K₂ : A → (Wᵒᵖ ⥤ Type u)} (e : ∀ p : A, K₁ p ≅ K₂ p) :
    forallAtoms K₁ ≅ forallAtoms K₂ where
  hom := forallAtomsLift fun p ↦ forallAtomsProj p ≫ (e p).hom
  inv := forallAtomsLift fun p ↦ forallAtomsProj p ≫ (e p).inv
  hom_inv_id := by ext w s; funext p; exact Iso.hom_inv_id_app_apply (e p) w (s p)
  inv_hom_id := by ext w s; funext p; exact Iso.inv_hom_id_app_apply (e p) w (s p)

private def functorHomApp {F G H : Wᵒᵖ ⥤ Type u}
    (f : G ⟶ F.functorHom H) (x : G ⟶ F) : G ⟶ H :=
  CartesianMonoidalCategory.lift x (𝟙 G) ≫ presheafCurryEquiv F G H f

private def swapLeftTensor (X Y Z : Wᵒᵖ ⥤ Type u) : X ⊗ (Y ⊗ Z) ⟶ Y ⊗ (X ⊗ Z) :=
  (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom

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

end PresheafCombinators

/-! ### Section 5.1: Direct Categorical Soundness -/

section CategoricalSoundness

variable {A : Type u}

/-- Left disjunction introduction morphism `semObj φ ⟶ semObj (φ.or ψ)`. -/
def semOrIntroLeft (φ ψ : IntFormula A) : semObj φ ⟶ semObj (φ.or ψ) :=
  forallAtomsLift fun p ↦
    let F₁ := (semObj φ).functorHom (semAtom p)
    let F₂ := (semObj ψ).functorHom (semAtom p)
    (presheafCurryEquiv F₁ (semObj φ) (F₂.functorHom (semAtom p))).symm <|
      (presheafCurryEquiv F₂ (F₁ ⊗ semObj φ) (semAtom p)).symm <|
        CartesianMonoidalCategory.snd F₂ (F₁ ⊗ semObj φ) ≫
          (β_ F₁ (semObj φ)).hom ≫ presheafCurryEquiv (semObj φ) F₁ (semAtom p) (𝟙 F₁)

/-- Right disjunction introduction morphism `semObj ψ ⟶ semObj (φ.or ψ)`. -/
def semOrIntroRight (φ ψ : IntFormula A) : semObj ψ ⟶ semObj (φ.or ψ) :=
  forallAtomsLift fun p ↦
    let F₁ := (semObj φ).functorHom (semAtom p)
    let F₂ := (semObj ψ).functorHom (semAtom p)
    (presheafCurryEquiv F₁ (semObj ψ) (F₂.functorHom (semAtom p))).symm <|
      (presheafCurryEquiv F₂ (F₁ ⊗ semObj ψ) (semAtom p)).symm <|
        CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.snd F₂ (F₁ ⊗ semObj ψ) ≫
              CartesianMonoidalCategory.snd F₁ (semObj ψ))
            (CartesianMonoidalCategory.fst F₂ (F₁ ⊗ semObj ψ)) ≫
          presheafCurryEquiv (semObj ψ) F₂ (semAtom p) (𝟙 F₂)

/-- Ex falso quodlibet morphism `semObj .bot ⟶ semObj χ` for arbitrary target formulas `χ`. -/
def semBotElim : ∀ χ : IntFormula A, semObj .bot ⟶ semObj χ
  | .var p => forallAtomsProj p
  | .bot => 𝟙 (semObj .bot)
  | .and χ₁ χ₂ => CartesianMonoidalCategory.lift (semBotElim χ₁) (semBotElim χ₂)
  | .imp χ₁ χ₂ =>
      (presheafCurryEquiv (semObj χ₁) (semObj .bot) (semObj χ₂)).symm
        (CartesianMonoidalCategory.snd (semObj χ₁) (semObj .bot) ≫ semBotElim χ₂)
  | .or χ₁ χ₂ => semBotElim χ₁ ≫ semOrIntroLeft χ₁ χ₂

private def semOrElimAtom {φ ψ : IntFormula A} {G : (BaseCtx A)ᵒᵖ ⥤ Type u} (p : A)
    (ηOr : G ⟶ semObj (φ.or ψ)) (η₁ : semObj φ ⊗ G ⟶ semAtom p)
    (η₂ : semObj ψ ⊗ G ⟶ semAtom p) : G ⟶ semAtom p :=
  functorHomApp
    (functorHomApp (ηOr ≫ forallAtomsProj p)
      ((presheafCurryEquiv (semObj φ) G (semAtom p)).symm η₁))
    ((presheafCurryEquiv (semObj ψ) G (semAtom p)).symm η₂)

/-- Disjunction elimination combinator for arbitrary target formulas `χ`, proved by structural
induction on `χ` over any context presheaf `G`. -/
def semOrElim {φ ψ : IntFormula A} :
    ∀ {χ : IntFormula A} {G : (BaseCtx A)ᵒᵖ ⥤ Type u},
      (G ⟶ semObj (φ.or ψ)) → (semObj φ ⊗ G ⟶ semObj χ) → (semObj ψ ⊗ G ⟶ semObj χ) →
      (G ⟶ semObj χ)
  | .var p, _, ηOr, η₁, η₂ => semOrElimAtom p ηOr η₁ η₂
  | .bot, _, ηOr, η₁, η₂ =>
      forallAtomsLift fun p ↦ semOrElimAtom p ηOr (η₁ ≫ forallAtomsProj p) (η₂ ≫ forallAtomsProj p)
  | .and _ _, _, ηOr, η₁, η₂ =>
      CartesianMonoidalCategory.lift
        (semOrElim ηOr (η₁ ≫ CartesianMonoidalCategory.fst _ _)
          (η₂ ≫ CartesianMonoidalCategory.fst _ _))
        (semOrElim ηOr (η₁ ≫ CartesianMonoidalCategory.snd _ _)
          (η₂ ≫ CartesianMonoidalCategory.snd _ _))
  | .imp χ₁ χ₂, G, ηOr, η₁, η₂ =>
      (presheafCurryEquiv (semObj χ₁) G (semObj χ₂)).symm <|
        semOrElim (CartesianMonoidalCategory.snd (semObj χ₁) G ≫ ηOr)
          (swapLeftTensor (semObj φ) (semObj χ₁) G ≫
            presheafCurryEquiv (semObj χ₁) (semObj φ ⊗ G) (semObj χ₂) η₁)
          (swapLeftTensor (semObj ψ) (semObj χ₁) G ≫
            presheafCurryEquiv (semObj χ₁) (semObj ψ ⊗ G) (semObj χ₂) η₂)
  | .or χ₁ χ₂, G, ηOr, η₁, η₂ =>
      forallAtomsLift fun p ↦
        let F₁ := (semObj χ₁).functorHom (semAtom p)
        let F₂ := (semObj χ₂).functorHom (semAtom p)
        let G₁ := F₁ ⊗ G
        let G₂ := F₂ ⊗ G₁
        let projG : G₂ ⟶ G :=
          CartesianMonoidalCategory.snd F₂ G₁ ≫ CartesianMonoidalCategory.snd F₁ G
        let projF₁ : G₂ ⟶ F₁ :=
          CartesianMonoidalCategory.snd F₂ G₁ ≫ CartesianMonoidalCategory.fst F₁ G
        let projF₂ : G₂ ⟶ F₂ := CartesianMonoidalCategory.fst F₂ G₁
        let mkBranch {θ : IntFormula A} (ηθ : semObj θ ⊗ G ⟶ semObj (χ₁.or χ₂)) :
            semObj θ ⊗ G₂ ⟶ semAtom p :=
          functorHomApp
            (functorHomApp ((semObj θ ◁ projG) ≫ ηθ ≫ forallAtomsProj p)
              (CartesianMonoidalCategory.snd (semObj θ) G₂ ≫ projF₁))
            (CartesianMonoidalCategory.snd (semObj θ) G₂ ≫ projF₂)
        (presheafCurryEquiv F₁ G (F₂.functorHom (semAtom p))).symm <|
          (presheafCurryEquiv F₂ G₁ (semAtom p)).symm <|
            semOrElimAtom p (projG ≫ ηOr) (mkBranch η₁) (mkBranch η₂)

/-- Direct categorical interpretation of a natural deduction derivation `d : NJDeriv L φ` as a
natural transformation `semList L ⟶ semObj φ` over `(BaseCtx A)ᵒᵖ`. -/
noncomputable def njDerivSem :
    ∀ {L : List (IntFormula A)} {φ : IntFormula A}, NJDeriv L φ → (semList L ⟶ semObj φ)
  | L, _, .hyp h => semListToSemSet L ≫ semSetProj h
  | _, φ, .botE d => njDerivSem d ≫ semBotElim φ
  | _, _, .andI d₁ d₂ => CartesianMonoidalCategory.lift (njDerivSem d₁) (njDerivSem d₂)
  | _, _, .andEL d => njDerivSem d ≫ CartesianMonoidalCategory.fst _ _
  | _, _, .andER d => njDerivSem d ≫ CartesianMonoidalCategory.snd _ _
  | _, _, .orIL d => njDerivSem d ≫ semOrIntroLeft _ _
  | _, _, .orIR d => njDerivSem d ≫ semOrIntroRight _ _
  | _, _, .orE d d₁ d₂ => semOrElim (njDerivSem d) (njDerivSem d₁) (njDerivSem d₂)
  | L, _, .impI (φ := φ) (ψ := ψ) d =>
      (presheafCurryEquiv (semObj φ) (semList L) (semObj ψ)).symm (njDerivSem d)
  | _, _, .impE d₁ d₂ => functorHomApp (njDerivSem d₂) (njDerivSem d₁)

/-- List-context categorical soundness: `NJDeriv L φ` induces `CatValidList L φ`. -/
theorem catValidList_of_njDeriv {L : List (IntFormula A)} {φ : IntFormula A}
    (d : NJDeriv L φ) : CatValidList L φ := ⟨njDerivSem d⟩

/-- Relative list-context categorical soundness over any base `B : Base A`. -/
theorem catBValidList_of_njDeriv (B : Base A) {L : List (IntFormula A)} {φ : IntFormula A}
    (d : NJDeriv L φ) : CatBValidList B L φ :=
  ⟨Functor.whiskerLeft (extWorldProp B).ι.op (njDerivSem d)⟩

/-- Categorical soundness: natural deduction provability `NJProvable Γ φ` implies categorical
validity `CatValid Γ φ` unconditionally for every atom type `A` and assumption set `Γ`. -/
theorem catValid_of_njProvable {Γ : Set (IntFormula A)} {φ : IntFormula A}
    (h : NJProvable Γ φ) : CatValid Γ φ := by
  rcases h with ⟨L, hL, ⟨d⟩⟩; exact ⟨semSetToSemList hL ≫ njDerivSem d⟩

/-- Categorical soundness for Hilbert-style intuitionistic provability `IntProvable Γ φ`. -/
theorem catValid_of_intProvable {Γ : Set (IntFormula A)} {φ : IntFormula A}
    (h : IntProvable Γ φ) : CatValid Γ φ :=
  catValid_of_njProvable (njProvable_iff_intProvable.mpr h)

/-- Relative categorical soundness over any base `B : Base A`. -/
theorem catBValid_of_njProvable (B : Base A) {Γ : Set (IntFormula A)} {φ : IntFormula A}
    (h : NJProvable Γ φ) : CatBValid B Γ φ := by
  rcases catValid_of_njProvable h with ⟨η⟩; exact ⟨Functor.whiskerLeft (extWorldProp B).ι.op η⟩

end CategoricalSoundness

/-! ### Section 5.2: Flattening Natural Transformations & Completeness -/

section CategoricalCompleteness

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

private def derivApp1 {B : Base A} {P Q₁ : List A} {q₁ r : A}
    (hR : (⟨[(Q₁, q₁)], r⟩ : BaseRule A) ∈ B)
    (d₁ : BaseDeriv B (Q₁ ++ P) q₁) : BaseDeriv B P r :=
  .app ⟨[(Q₁, q₁)], r⟩ hR fun | ⟨0, _⟩ => d₁

private lemma derivApp1_mono_subst {B C : Base A} (hBC : B ⊆ C) {P P' Q₁ : List A} {q₁ r : A}
    (σ : ∀ {a}, BaseVar a P → BaseDeriv C P' a)
    (hR : (⟨[(Q₁, q₁)], r⟩ : BaseRule A) ∈ B) (d₁ : BaseDeriv B (Q₁ ++ P) q₁) :
    ((derivApp1 hR d₁).mono hBC).subst σ =
      derivApp1 (hBC hR) ((d₁.mono hBC).subst (BaseDeriv.substLift σ Q₁)) :=
  congrArg (BaseDeriv.app _ (hBC hR)) (funext fun | ⟨0, _⟩ => rfl)

private def derivApp2 {B : Base A} {P Q₁ Q₂ : List A} {q₁ q₂ r : A}
    (hR : (⟨[(Q₁, q₁), (Q₂, q₂)], r⟩ : BaseRule A) ∈ B)
    (d₁ : BaseDeriv B (Q₁ ++ P) q₁) (d₂ : BaseDeriv B (Q₂ ++ P) q₂) : BaseDeriv B P r :=
  .app ⟨[(Q₁, q₁), (Q₂, q₂)], r⟩ hR fun | ⟨0, _⟩ => d₁ | ⟨1, _⟩ => d₂

private lemma derivApp2_mono_subst {B C : Base A} (hBC : B ⊆ C) {P P' Q₁ Q₂ : List A}
    {q₁ q₂ r : A} (σ : ∀ {a}, BaseVar a P → BaseDeriv C P' a)
    (hR : (⟨[(Q₁, q₁), (Q₂, q₂)], r⟩ : BaseRule A) ∈ B)
    (d₁ : BaseDeriv B (Q₁ ++ P) q₁) (d₂ : BaseDeriv B (Q₂ ++ P) q₂) :
    ((derivApp2 hR d₁ d₂).mono hBC).subst σ =
      derivApp2 (hBC hR) ((d₁.mono hBC).subst (BaseDeriv.substLift σ Q₁))
        ((d₂.mono hBC).subst (BaseDeriv.substLift σ Q₂)) :=
  congrArg (BaseDeriv.app _ (hBC hR)) (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private def derivApp3 {B : Base A} {P Q₁ Q₂ Q₃ : List A} {q₁ q₂ q₃ r : A}
    (hR : (⟨[(Q₁, q₁), (Q₂, q₂), (Q₃, q₃)], r⟩ : BaseRule A) ∈ B)
    (d₁ : BaseDeriv B (Q₁ ++ P) q₁) (d₂ : BaseDeriv B (Q₂ ++ P) q₂)
    (d₃ : BaseDeriv B (Q₃ ++ P) q₃) : BaseDeriv B P r :=
  .app ⟨[(Q₁, q₁), (Q₂, q₂), (Q₃, q₃)], r⟩ hR fun
    | ⟨0, _⟩ => d₁ | ⟨1, _⟩ => d₂ | ⟨2, _⟩ => d₃

private lemma derivApp3_mono_subst {B C : Base A} (hBC : B ⊆ C) {P P' Q₁ Q₂ Q₃ : List A}
    {q₁ q₂ q₃ r : A} (σ : ∀ {a}, BaseVar a P → BaseDeriv C P' a)
    (hR : (⟨[(Q₁, q₁), (Q₂, q₂), (Q₃, q₃)], r⟩ : BaseRule A) ∈ B)
    (d₁ : BaseDeriv B (Q₁ ++ P) q₁) (d₂ : BaseDeriv B (Q₂ ++ P) q₂)
    (d₃ : BaseDeriv B (Q₃ ++ P) q₃) :
    ((derivApp3 hR d₁ d₂ d₃).mono hBC).subst σ =
      derivApp3 (hBC hR) ((d₁.mono hBC).subst (BaseDeriv.substLift σ Q₁))
        ((d₂.mono hBC).subst (BaseDeriv.substLift σ Q₂))
        ((d₃.mono hBC).subst (BaseDeriv.substLift σ Q₃)) :=
  congrArg (BaseDeriv.app _ (hBC hR))
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

private def restrictTensorIso (P : ObjectProperty (BaseCtx A)) (F G : (BaseCtx A)ᵒᵖ ⥤ Type u) :
    restrictPresheaf P (F ⊗ G) ≅ restrictPresheaf P F ⊗ restrictPresheaf P G :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

private def restrictForallAtomsIso (P : ObjectProperty (BaseCtx A))
    (K : A → ((BaseCtx A)ᵒᵖ ⥤ Type u)) :
    restrictPresheaf P (forallAtoms K) ≅ forallAtoms (fun p ↦ restrictPresheaf P (K p)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

private def semRestrictOrIso {P : ObjectProperty (BaseCtx A)} (hP : IsUpwardClosedWorldProp P)
    (φ ψ : IntFormula A) :
    semRestrict P (φ.or ψ) ≅
      sandqvistOr (fun p ↦ semRestrict P (.var p)) (semRestrict P φ) (semRestrict P ψ) :=
  restrictForallAtomsIso P _ ≪≫ forallAtomsCongr fun p ↦
    let e₁ := restrictFunctorHomIso hP (semObj φ) (semAtom p)
    let e₂ := restrictFunctorHomIso hP (semObj ψ) (semAtom p)
    let eMid := restrictFunctorHomIso hP ((semObj ψ).functorHom (semAtom p)) (semAtom p)
    let eOuter := restrictFunctorHomIso hP
      ((semObj φ).functorHom (semAtom p))
      (((semObj ψ).functorHom (semAtom p)).functorHom (semAtom p))
    eOuter ≪≫ functorHomCongr e₁ (eMid ≪≫ functorHomCongr e₂ (Iso.refl _))

private abbrev semAtomExt (B : Base A) (a : A) : (ExtWorldCat B)ᵒᵖ ⥤ Type u :=
  semRestrict (extWorldProp B) (.var a)

private def consWorldExt {B : Base A} (W : ExtWorldCat B) (a : A) : ExtWorldCat B :=
  ⟨⟨W.obj.base, a :: W.obj.ctx⟩, W.property⟩

private def consTailHomExt {B : Base A} (W : ExtWorldCat B) (a : A) : consWorldExt W a ⟶ W :=
  ObjectProperty.homMk (BaseCtx.ofConsTail W.obj.base a W.obj.ctx)

private def evalConsHeadExt (B : Base A) (a b : A) (W : (ExtWorldCat B)ᵒᵖ)
    (g : ((semAtomExt B a).functorHom (semAtomExt B b)).obj W) :
    BaseDeriv W.unop.obj.base (a :: W.unop.obj.ctx) b :=
  g.app (op (consWorldExt W.unop a)) (consTailHomExt W.unop a).op
    (BaseDeriv.var (.head : BaseVar a (a :: W.unop.obj.ctx)))

private lemma evalConsHeadExt_map (B : Base A) (a b : A) {W₁ W₂ : (ExtWorldCat B)ᵒᵖ}
    (f : W₁ ⟶ W₂) (g : ((semAtomExt B a).functorHom (semAtomExt B b)).obj W₁) :
    ((evalConsHeadExt B a b W₁ g).mono f.unop.hom.le_base).subst
        (BaseDeriv.substLift f.unop.hom.substMap [a]) =
      evalConsHeadExt B a b W₂ (((semAtomExt B a).functorHom (semAtomExt B b)).map f g) := by
  let fLift : op (consWorldExt W₁.unop a) ⟶ op (consWorldExt W₂.unop a) :=
    (ObjectProperty.homMk (liftConsHom f.unop.hom a)).op
  have hcomm : (consTailHomExt W₁.unop a).op ≫ fLift = f ≫ (consTailHomExt W₂.unop a).op := by
    apply Quiver.Hom.unop_inj; ext : 1; exact liftConsHom_comp_ofConsTail f.unop.hom a
  have hnat := congr($(g.naturality fLift (consTailHomExt W₁.unop a).op)
    (BaseDeriv.var (.head : BaseVar a (a :: W₁.unop.obj.ctx))))
  change g.app (op (consWorldExt W₂.unop a)) ((consTailHomExt W₁.unop a).op ≫ fLift)
      (.var .head) = _ at hnat
  rw [hcomm] at hnat; exact hnat.symm

private def atomRule1Nat {B : Base A} {q₁ r : A} (hR : (⟨[([], q₁)], r⟩ : BaseRule A) ∈ B) :
    semAtomExt B q₁ ⟶ semAtomExt B r where
  app W := ↾fun (d : BaseDeriv W.unop.obj.base W.unop.obj.ctx q₁) ↦ derivApp1 (W.unop.property hR) d
  naturality {W₁ _} f := ConcreteCategory.hom_ext _ _ fun d ↦
    (derivApp1_mono_subst (Q₁ := []) f.unop.hom.le_base f.unop.hom.substMap
      (W₁.unop.property hR) d).symm

private def atomRule2Nat {B : Base A} {q₁ q₂ r : A}
    (hR : (⟨[([], q₁), ([], q₂)], r⟩ : BaseRule A) ∈ B) :
    semAtomExt B q₁ ⊗ semAtomExt B q₂ ⟶ semAtomExt B r where
  app W := ↾fun (x : BaseDeriv W.unop.obj.base W.unop.obj.ctx q₁ ×
      BaseDeriv W.unop.obj.base W.unop.obj.ctx q₂) ↦ derivApp2 (W.unop.property hR) x.1 x.2
  naturality {W₁ _} f := ConcreteCategory.hom_ext _ _ fun x ↦
    (derivApp2_mono_subst (Q₁ := []) (Q₂ := []) f.unop.hom.le_base
      f.unop.hom.substMap (W₁.unop.property hR) x.1 x.2).symm

private def baseNImpINat {Δ : Finset (IntFormula A)} {F : FlatteningData Δ} {B : Base A}
    (hNB : baseN F ⊆ B) {φ ψ : IntFormula A} (h : φ.imp ψ ∈ Δ) :
    (semAtomExt B (F.flat φ)).functorHom (semAtomExt B (F.flat ψ)) ⟶
      semAtomExt B (F.flat (φ.imp ψ)) where
  app W := ↾fun g ↦
    derivApp1 (W.unop.property (hNB (IsBaseNRule.impI h)))
      (evalConsHeadExt B (F.flat φ) (F.flat ψ) W g)
  naturality {W₁ _} f := ConcreteCategory.hom_ext _ _ fun g ↦
    (derivApp1_mono_subst f.unop.hom.le_base f.unop.hom.substMap
      (W₁.unop.property (hNB (IsBaseNRule.impI h)))
      (evalConsHeadExt B (F.flat φ) (F.flat ψ) W₁ g)).trans
      (congrArg (derivApp1 _) (evalConsHeadExt_map B (F.flat φ) (F.flat ψ) f g)) |>.symm

private def baseNOrENat {Δ : Finset (IntFormula A)} {F : FlatteningData Δ} {B : Base A}
    (hNB : baseN F ⊆ B) (p : A) {φ ψ : IntFormula A} (h : φ.or ψ ∈ Δ) :
    semAtomExt B (F.flat (φ.or ψ)) ⊗
      ((semAtomExt B (F.flat φ)).functorHom (semAtomExt B p) ⊗
        (semAtomExt B (F.flat ψ)).functorHom (semAtomExt B p)) ⟶ semAtomExt B p where
  app W := ↾fun (x : BaseDeriv W.unop.obj.base W.unop.obj.ctx (F.flat (φ.or ψ)) ×
      (((semAtomExt B (F.flat φ)).functorHom (semAtomExt B p)).obj W ×
        ((semAtomExt B (F.flat ψ)).functorHom (semAtomExt B p)).obj W)) ↦
    derivApp3 (W.unop.property (hNB (IsBaseNRule.orE p h))) x.1
      (evalConsHeadExt B (F.flat φ) p W x.2.1) (evalConsHeadExt B (F.flat ψ) p W x.2.2)
  naturality {W₁ _} f := ConcreteCategory.hom_ext _ _ fun ⟨d₀, g₁, g₂⟩ ↦ by
    have hstep := derivApp3_mono_subst f.unop.hom.le_base f.unop.hom.substMap
      (W₁.unop.property (hNB (IsBaseNRule.orE p h)))
      (d₀ : BaseDeriv W₁.unop.obj.base ([] ++ W₁.unop.obj.ctx) (F.flat (φ.or ψ)))
      (evalConsHeadExt B (F.flat φ) p W₁ g₁) (evalConsHeadExt B (F.flat ψ) p W₁ g₂)
    rw [evalConsHeadExt_map, evalConsHeadExt_map] at hstep; exact hstep.symm

/-- Simultaneous structural induction constructing mutual natural transformations between
`semRestrict (extWorldProp B) φ` and `semRestrict (extWorldProp B) (.var (F.flat φ))` on
`ExtWorldCat B` whenever `baseN F ⊆ B` and `φ ∈ Δ`. -/
def flatteningNatTransExtPair {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B : Base A} (hNB : baseN F ⊆ B) :
    ∀ {φ : IntFormula A}, φ ∈ Δ →
      (semRestrict (extWorldProp B) φ ⟶ semRestrict (extWorldProp B) (.var (F.flat φ))) ×
      (semRestrict (extWorldProp B) (.var (F.flat φ)) ⟶ semRestrict (extWorldProp B) φ)
  | .var p, _ => (eqToHom (by rw [F.flat_var p]), eqToHom (by rw [F.flat_var p]))
  | .bot, hφ =>
      let eBot := restrictForallAtomsIso (extWorldProp B) semAtom
      (eBot.hom ≫ forallAtomsProj (F.flat .bot),
       forallAtomsLift (fun p ↦ atomRule1Nat (hNB (IsBaseNRule.bot p hφ))) ≫ eBot.inv)
  | .and φ₁ φ₂, hφ =>
      let ih₁ := flatteningNatTransExtPair hΔ F hNB (hΔ.and_left hφ)
      let ih₂ := flatteningNatTransExtPair hΔ F hNB (hΔ.and_right hφ)
      let eAnd := restrictTensorIso (extWorldProp B) (semObj φ₁) (semObj φ₂)
      (eAnd.hom ≫ (ih₁.1 ⊗ₘ ih₂.1) ≫ atomRule2Nat (hNB (IsBaseNRule.andI hφ)),
       CartesianMonoidalCategory.lift
         (atomRule1Nat (hNB (IsBaseNRule.andEL hφ)) ≫ ih₁.2)
         (atomRule1Nat (hNB (IsBaseNRule.andER hφ)) ≫ ih₂.2) ≫ eAnd.inv)
  | .imp φ₁ φ₂, hφ =>
      let ih₁ := flatteningNatTransExtPair hΔ F hNB (hΔ.imp_left hφ)
      let ih₂ := flatteningNatTransExtPair hΔ F hNB (hΔ.imp_right hφ)
      let eImp := semRestrictImpIso (isUpwardClosedWorldProp_extWorldProp B) φ₁ φ₂
      let sem₁ := semRestrict (extWorldProp B) φ₁
      let sem₂ := semRestrict (extWorldProp B) φ₂
      let flatImp := semAtomExt B (F.flat (φ₁.imp φ₂))
      (eImp.hom ≫ functorHomMap ih₁.2 ih₂.1 ≫ baseNImpINat hNB hφ,
       ((presheafCurryEquiv sem₁ flatImp sem₂).symm
         ((β_ sem₁ flatImp).hom ≫ (flatImp ◁ ih₁.1) ≫
           atomRule2Nat (hNB (IsBaseNRule.impE hφ)) ≫ ih₂.2)) ≫ eImp.inv)
  | .or φ₁ φ₂, hφ =>
      let ih₁ := flatteningNatTransExtPair hΔ F hNB (hΔ.or_left hφ)
      let ih₂ := flatteningNatTransExtPair hΔ F hNB (hΔ.or_right hφ)
      let eOr := semRestrictOrIso (isUpwardClosedWorldProp_extWorldProp B) φ₁ φ₂
      let sem₁ := semRestrict (extWorldProp B) φ₁
      let sem₂ := semRestrict (extWorldProp B) φ₂
      let r := F.flat (φ₁.or φ₂)
      let g₁ := functorHomGlobal (semRestrict (extWorldProp B) (φ₁.or φ₂))
        (ih₁.1 ≫ atomRule1Nat (hNB (IsBaseNRule.orIL hφ)))
      let g₂ := functorHomGlobal (semRestrict (extWorldProp B) (φ₁.or φ₂))
        (ih₂.1 ≫ atomRule1Nat (hNB (IsBaseNRule.orIR hφ)))
      let toFlat := functorHomApp (functorHomApp (eOr.hom ≫ forallAtomsProj r) g₁) g₂
      let fromFlatBody (p : A) :
          semAtomExt B r ⟶
            (sem₁.functorHom (semAtomExt B p)).functorHom
              ((sem₂.functorHom (semAtomExt B p)).functorHom (semAtomExt B p)) :=
        let F₁ := sem₁.functorHom (semAtomExt B p)
        let F₂ := sem₂.functorHom (semAtomExt B p)
        let G₁ := F₁ ⊗ semAtomExt B r
        let G₂ := F₂ ⊗ G₁
        let pR : G₂ ⟶ semAtomExt B r :=
          CartesianMonoidalCategory.snd F₂ G₁ ≫ CartesianMonoidalCategory.snd F₁ (semAtomExt B r)
        let pF₁ : G₂ ⟶ (semAtomExt B (F.flat φ₁)).functorHom (semAtomExt B p) :=
          CartesianMonoidalCategory.snd F₂ G₁ ≫ CartesianMonoidalCategory.fst F₁ (semAtomExt B r) ≫
            functorHomMap ih₁.2 (𝟙 (semAtomExt B p))
        let pF₂ : G₂ ⟶ (semAtomExt B (F.flat φ₂)).functorHom (semAtomExt B p) :=
          CartesianMonoidalCategory.fst F₂ G₁ ≫ functorHomMap ih₂.2 (𝟙 (semAtomExt B p))
        (presheafCurryEquiv F₁ (semAtomExt B r) (F₂.functorHom (semAtomExt B p))).symm <|
          (presheafCurryEquiv F₂ G₁ (semAtomExt B p)).symm <|
            CartesianMonoidalCategory.lift pR (CartesianMonoidalCategory.lift pF₁ pF₂) ≫
              baseNOrENat hNB p hφ
      (toFlat, forallAtomsLift fromFlatBody ≫ eOr.inv)

/-- Natural transformation $\llbracket \phi \rrbracket^{\mathcal{W}_{\mathcal{B}}} \to
\llbracket \phi^\flat \rrbracket^{\mathcal{W}_{\mathcal{B}}}$ on `ExtWorldCat B`. -/
def semToFlatExt {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B : Base A} (hNB : baseN F ⊆ B) {φ : IntFormula A} (hφ : φ ∈ Δ) :
    semRestrict (extWorldProp B) φ ⟶ semRestrict (extWorldProp B) (.var (F.flat φ)) :=
  (flatteningNatTransExtPair hΔ F hNB hφ).1

/-- Natural transformation $\llbracket \phi^\flat \rrbracket^{\mathcal{W}_{\mathcal{B}}} \to
\llbracket \phi \rrbracket^{\mathcal{W}_{\mathcal{B}}}$ on `ExtWorldCat B`. -/
def flatToSemExt {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B : Base A} (hNB : baseN F ⊆ B) {φ : IntFormula A} (hφ : φ ∈ Δ) :
    semRestrict (extWorldProp B) (.var (F.flat φ)) ⟶ semRestrict (extWorldProp B) φ :=
  (flatteningNatTransExtPair hΔ F hNB hφ).2

/-- Full subcategory inclusion $\mathcal{W}_{\mathcal{B}, Q} \hookrightarrow
\mathcal{W}_{\mathcal{B}}$ forgetting `w.ctx = Q`. -/
def extWorldCtxInclusion (B : Base A) (Q : List A) : ExtWorldCtxCat B Q ⥤ ExtWorldCat B where
  obj w := ⟨w.obj, w.property.1⟩
  map f := ObjectProperty.homMk f.hom

/-- Natural transformation $\llbracket \phi \rrbracket^{\mathcal{W}_{\mathcal{B}, Q}} \to
\llbracket \phi^\flat \rrbracket^{\mathcal{W}_{\mathcal{B}, Q}}$ on `ExtWorldCtxCat B Q`. -/
def semToFlatCtx {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B : Base A} (hNB : baseN F ⊆ B) (Q : List A)
    {φ : IntFormula A} (hφ : φ ∈ Δ) :
    semRestrict (extWorldCtxProp B Q) φ ⟶ semRestrict (extWorldCtxProp B Q) (.var (F.flat φ)) where
  app w := (semToFlatExt hΔ F hNB hφ).app ((extWorldCtxInclusion B Q).op.obj w)
  naturality {_ _} f := (semToFlatExt hΔ F hNB hφ).naturality ((extWorldCtxInclusion B Q).op.map f)

/-- Natural transformation $\llbracket \phi^\flat \rrbracket^{\mathcal{W}_{\mathcal{B}, Q}} \to
\llbracket \phi \rrbracket^{\mathcal{W}_{\mathcal{B}, Q}}$ on `ExtWorldCtxCat B Q`. -/
def flatToSemCtx {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B : Base A} (hNB : baseN F ⊆ B) (Q : List A)
    {φ : IntFormula A} (hφ : φ ∈ Δ) :
    semRestrict (extWorldCtxProp B Q) (.var (F.flat φ)) ⟶ semRestrict (extWorldCtxProp B Q) φ where
  app w := (flatToSemExt hΔ F hNB hφ).app ((extWorldCtxInclusion B Q).op.obj w)
  naturality {_ _} f := (flatToSemExt hΔ F hNB hφ).naturality ((extWorldCtxInclusion B Q).op.map f)

/-- Mutual existence of natural transformations between `semRestrict (extWorldCtxProp B Q) φ` and
`semRestrict (extWorldCtxProp B Q) (.var (F.flat φ))` whenever `baseN F ⊆ B` and `φ ∈ Δ`. -/
theorem exists_flattening_natTrans_ctx {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B : Base A} (hNB : baseN F ⊆ B) (Q : List A)
    {φ : IntFormula A} (hφ : φ ∈ Δ) :
    Nonempty (semRestrict (extWorldCtxProp B Q) φ ⟶
        semRestrict (extWorldCtxProp B Q) (.var (F.flat φ))) ∧
      Nonempty (semRestrict (extWorldCtxProp B Q) (.var (F.flat φ)) ⟶
        semRestrict (extWorldCtxProp B Q) φ) :=
  ⟨⟨semToFlatCtx hΔ F hNB Q hφ⟩, ⟨flatToSemCtx hΔ F hNB Q hφ⟩⟩

/-- Over any nonempty atom type `A`, `extWorldCtxProp B Q` is not upward-closed under incoming
morphisms in $\mathcal{W}$. -/
theorem not_isUpwardClosedWorldProp_extWorldCtxProp [Nonempty A] (B : Base A) (Q : List A) :
    ¬ IsUpwardClosedWorldProp (extWorldCtxProp B Q) := by
  obtain ⟨a⟩ := ‹Nonempty A›; intro hup
  exact List.cons_ne_self a Q (hup (BaseCtx.ofConsTail B a Q) ⟨Set.Subset.rfl, rfl⟩).2

private def castConcl {C : Base A} {P : List A} {a b : A} (h : a = b) (d : BaseDeriv C P a) :
    BaseDeriv C P b := h ▸ d

private lemma castConcl_mono {C D : Base A} (hCD : C ⊆ D) {P : List A} {a b : A}
    (h : a = b) (d : BaseDeriv C P a) :
    (castConcl h d).mono hCD = castConcl h (d.mono hCD) := by
  cases h; rfl

private noncomputable def dupHomogeneousRoot {C : Base A} {r : A} :
    BaseDeriv C [] r → BaseDeriv C [] r
  | .var v => nomatch v
  | .app R hR args => by
      classical
      exact if h : ∀ i : Fin R.premises.length, (R.premises[i]).2 = R.conclusion then
        .app R hR fun i ↦
          castConcl (h i).symm ((BaseDeriv.app R hR args).weakenPrefix (R.premises[i]).1)
      else .app R hR args

private lemma dupHomogeneousRoot_mono {C D : Base A} (hCD : C ⊆ D) {r : A}
    (d : BaseDeriv C [] r) :
    (dupHomogeneousRoot d).mono hCD = dupHomogeneousRoot (d.mono hCD) := by
  cases d with
  | var v => cases v
  | app R hR args =>
      classical
      dsimp only [dupHomogeneousRoot, BaseDeriv.mono_app]
      split_ifs with h
      · simp only [BaseDeriv.mono_app]
        refine congrArg (BaseDeriv.app R (hCD hR)) (funext fun i ↦ ?_)
        rw [castConcl_mono, BaseDeriv.weakenPrefix_def, BaseDeriv.mono_weaken, BaseDeriv.mono_app,
          ← BaseDeriv.weakenPrefix_def]
      · simp only [BaseDeriv.mono_app]

private def firstBranchDepth {C : Base A} : ∀ {P : List A} {r : A}, BaseDeriv C P r → ℕ
  | _, _, .var _ => 0
  | _, _, .app R _ args =>
      if h0 : 0 < R.premises.length then firstBranchDepth (args ⟨0, h0⟩) + 1 else 1

private lemma firstBranchDepth_weaken {C : Base A} :
    ∀ {P Q : List A} (ρ : ∀ {a}, BaseVar a P → BaseVar a Q) {r : A} (d : BaseDeriv C P r),
      firstBranchDepth (d.weaken ρ) = firstBranchDepth d
  | _, _, _, _, .var _ => rfl
  | _, _, ρ, _, .app R _ args => by
      dsimp only [BaseDeriv.weaken_app, firstBranchDepth]
      split_ifs with h0
      · exact congrArg (· + 1) (firstBranchDepth_weaken _ (args ⟨0, h0⟩))
      · rfl

/-- On $\mathcal{W}_{\emptyset, []}$, the restricted global implication presheaf
`semRestrict (extWorldCtxProp ∅ []) ((var p).imp (var p))` is not isomorphic to the intrinsic
subcategory exponential `(semRestrict ... (var p)).functorHom (semRestrict ... (var p))`. -/
theorem isEmpty_semRestrict_imp_iso_functorHom_extWorldCtx (p : A) :
    IsEmpty (semRestrict (extWorldCtxProp (∅ : Base A) []) ((IntFormula.var p).imp (.var p)) ≅
      (semRestrict (extWorldCtxProp (∅ : Base A) []) (.var p)).functorHom
        (semRestrict (extWorldCtxProp (∅ : Base A) []) (.var p))) := by
  refine ⟨fun e ↦ ?_⟩
  let w₀ : ExtWorldCtxCat (∅ : Base A) [] := ⟨⟨∅, []⟩, Set.Subset.rfl, rfl⟩
  have hsub : Subsingleton
      ((semRestrict (extWorldCtxProp (∅ : Base A) [])
        ((IntFormula.var p).imp (.var p))).obj (op w₀)) := by
    refine ⟨fun f₁ f₂ ↦ Functor.functorHom_ext fun Y u ↦ ?_⟩
    ext (d : BaseDeriv Y.unop.base Y.unop.ctx p)
    let u₀ : (⟨∅, [p]⟩ : BaseCtx A) ⟶ ⟨∅, []⟩ :=
      { le_base := Set.Subset.rfl, substMap := fun v ↦ nomatch v }
    have huniq : ∀ x : BaseDeriv (∅ : Base A) [p] p, x = .var .head := fun x ↦ by
      cases x with
      | app _ hR _ => cases hR
      | var v => cases v with | head => rfl | tail w => cases w
    let g : Y.unop ⟶ ⟨∅, [p]⟩ :=
      { le_base := Set.empty_subset _, substMap := fun | .head => d | .tail w => nomatch w }
    have hgu : u₀.op ≫ g.op = u := Quiver.Hom.unop_inj (BaseCtx.Hom.ext fun v ↦ nomatch v)
    have calcVal : ∀ f : ((semAtom p).functorHom (semAtom p)).obj (op ⟨∅, []⟩),
        f.app Y u d = d := fun f ↦ by
      have hnat := congr($(f.naturality g.op u₀.op) (BaseDeriv.var (.head : BaseVar p [p])))
      change f.app (op Y.unop) (u₀.op ≫ g.op) d =
        (semAtom p).map g.op (f.app (op ⟨∅, [p]⟩) u₀.op (.var .head)) at hnat
      rw [hgu, huniq (f.app (op ⟨∅, [p]⟩) u₀.op (.var .head))] at hnat; exact hnat
    exact (calcVal f₁).trans (calcVal f₂).symm
  let F₀ := semRestrict (extWorldCtxProp (∅ : Base A) []) (.var p)
  let castCtx {C : Base A} {P : List A} (hP : P = []) : BaseDeriv C P p ≃ BaseDeriv C [] p :=
    hP ▸ Equiv.refl _
  let b₁ : (F₀.functorHom F₀).obj (op w₀) := { app := fun _ _ ↦ 𝟙 _, naturality := fun _ _ ↦ rfl }
  let b₂ : (F₀.functorHom F₀).obj (op w₀) :=
    { app := fun V _ ↦
        (↾fun (d : BaseDeriv V.unop.obj.base V.unop.obj.ctx p) ↦
          (castCtx V.unop.property.2).symm (dupHomogeneousRoot (castCtx V.unop.property.2 d)) :
          F₀.obj V ⟶ F₀.obj V)
      naturality := fun {V₁ V₂} g _ ↦ by
        rcases V₁ with ⟨⟨⟨C₁, P₁⟩, _, hP₁⟩⟩; rcases V₂ with ⟨⟨⟨C₂, P₂⟩, _, hP₂⟩⟩
        dsimp only at hP₁ hP₂; subst hP₁ hP₂
        ext (d : BaseDeriv C₁ [] p)
        have hsubst : ∀ x : BaseDeriv C₂ [] p, x.subst g.unop.hom.substMap = x := fun x ↦
          (BaseDeriv.subst_congr (fun (v : BaseVar _ []) ↦ nomatch v) x).trans
            (BaseDeriv.subst_id x)
        change dupHomogeneousRoot ((d.mono g.unop.hom.le_base).subst g.unop.hom.substMap) =
          ((dupHomogeneousRoot d).mono g.unop.hom.le_base).subst g.unop.hom.substMap
        rw [hsubst, hsubst, dupHomogeneousRoot_mono] }
  have hne : b₁ ≠ b₂ := fun heq ↦ by
    let R₀ : BaseRule A := ⟨[([p], p)], p⟩
    let wR : ExtWorldCtxCat (∅ : Base A) [] := ⟨⟨{R₀}, []⟩, Set.empty_subset _, rfl⟩
    let uR : op w₀ ⟶ op wR :=
      (ObjectProperty.homMk
        ({ le_base := Set.empty_subset _, substMap := fun (v : BaseVar _ []) ↦ nomatch v } :
          (⟨{R₀}, []⟩ : BaseCtx A) ⟶ ⟨∅, []⟩)).op
    let d₀ : BaseDeriv {R₀} [] p := derivApp1 (Set.mem_singleton R₀) (.var .head)
    have happ := congrArg firstBranchDepth (congr($(Functor.HomObj.congr_app heq (op wR) uR) d₀))
    have hL : firstBranchDepth (d₀ : BaseDeriv {R₀} [] p) = 1 := rfl
    have hR2 : firstBranchDepth (dupHomogeneousRoot d₀) = 2 := by
      classical
      have hhom : ∀ i : Fin R₀.premises.length, (R₀.premises[i]).2 = R₀.conclusion :=
        fun | ⟨0, _⟩ => rfl
      have hd₀ : dupHomogeneousRoot d₀ =
          .app R₀ (Set.mem_singleton R₀) (fun | ⟨0, _⟩ => d₀.weakenPrefix [p]) := by
        dsimp only [d₀, derivApp1, dupHomogeneousRoot]
        split_ifs with hh
        · exact congrArg (BaseDeriv.app R₀ (Set.mem_singleton R₀)) (funext fun | ⟨0, _⟩ => rfl)
        · exact absurd hhom hh
      rw [hd₀]
      change (if h0 : 0 < R₀.premises.length then
        firstBranchDepth (d₀.weakenPrefix [p]) + 1 else 1) = 2
      simp only [R₀, List.length_singleton, Nat.zero_lt_one, ↓reduceDIte,
        BaseDeriv.weakenPrefix_def, firstBranchDepth_weaken]
      rfl
    change firstBranchDepth d₀ = firstBranchDepth (dupHomogeneousRoot d₀) at happ
    rw [hL, hR2] at happ; omega
  exact hne ((e.app (op w₀)).toEquiv.symm.injective (Subsingleton.elim _ _))

/-- Translation of atomic derivations `BaseDeriv (baseN F) P p` in the simulation base `baseN F`
into natural deduction derivations `NJDeriv (P.map F.natOp) (F.natOp p)`. -/
theorem njProvable_of_baseDeriv_baseN {Δ : Finset (IntFormula A)}
    (hΔ : IsSubformulaClosed Δ) (F : FlatteningData Δ) :
    ∀ {P : List A} {p : A},
      BaseDeriv (baseN F) P p → Nonempty (NJDeriv (P.map F.natOp) (F.natOp p))
  | _, _, .var v => ⟨.hyp (List.mem_map_of_mem v.toMem)⟩
  | P, _, .app R hR d => by
      have ih : ∀ i : Fin R.premises.length,
          Nonempty (NJDeriv (((R.premises[i]).1 ++ P).map F.natOp) (F.natOp (R.premises[i]).2)) :=
        fun i ↦ njProvable_of_baseDeriv_baseN hΔ F (d i)
      cases hR with
      | @impI φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd ↦ (F.natOp_flat h).symm ▸ ⟨.impI
          (by simpa [F.natOp_flat (hΔ.imp_left h), F.natOp_flat (hΔ.imp_right h)] using hd)⟩
      | @impE φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd₀ ↦ (ih ⟨1, by simp⟩).elim fun hd₁ ↦
          (F.natOp_flat (hΔ.imp_right h)).symm ▸ ⟨.impE
            (by simpa [F.natOp_flat (hΔ.imp_left h)] using hd₁)
            (by simpa [F.natOp_flat h] using hd₀)⟩
      | @andI φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd₀ ↦ (ih ⟨1, by simp⟩).elim fun hd₁ ↦
          (F.natOp_flat h).symm ▸ ⟨.andI (by simpa [F.natOp_flat (hΔ.and_left h)] using hd₀)
            (by simpa [F.natOp_flat (hΔ.and_right h)] using hd₁)⟩
      | @andEL φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd ↦
          (F.natOp_flat (hΔ.and_left h)).symm ▸ ⟨.andEL (by simpa [F.natOp_flat h] using hd)⟩
      | @andER φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd ↦
          (F.natOp_flat (hΔ.and_right h)).symm ▸ ⟨.andER (by simpa [F.natOp_flat h] using hd)⟩
      | @orIL φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd ↦
          (F.natOp_flat h).symm ▸ ⟨.orIL (by simpa [F.natOp_flat (hΔ.or_left h)] using hd)⟩
      | @orIR φ ψ h => exact (ih ⟨0, by simp⟩).elim fun hd ↦
          (F.natOp_flat h).symm ▸ ⟨.orIR (by simpa [F.natOp_flat (hΔ.or_right h)] using hd)⟩
      | @orE φ ψ p h => exact (ih ⟨0, by simp⟩).elim fun hd₀ ↦ (ih ⟨1, by simp⟩).elim fun hd₁ ↦
          (ih ⟨2, by simp⟩).elim fun hd₂ ↦ ⟨.orE (by simpa [F.natOp_flat h] using hd₀)
            (by simpa [F.natOp_flat (hΔ.or_left h)] using hd₁)
            (by simpa [F.natOp_flat (hΔ.or_right h)] using hd₂)⟩
      | bot p h =>
          exact (ih ⟨0, by simp⟩).elim fun hd ↦ ⟨.botE (by simpa [F.natOp_flat h] using hd)⟩

private def formulaSubList : IntFormula A → List (IntFormula A)
  | .var p => [.var p] | .bot => [.bot]
  | .and φ ψ => (.and φ ψ) :: (formulaSubList φ ++ formulaSubList ψ)
  | .or φ ψ => (.or φ ψ) :: (formulaSubList φ ++ formulaSubList ψ)
  | .imp φ ψ => (.imp φ ψ) :: (formulaSubList φ ++ formulaSubList ψ)

private lemma self_mem_formulaSubList : ∀ φ : IntFormula A, φ ∈ formulaSubList φ
  | .var _ | .bot | .and _ _ | .or _ _ | .imp _ _ => List.mem_cons_self

private lemma formulaSubList_closed {χ ψ θ : IntFormula A}
    (hψ : ψ ∈ formulaSubList θ) (him : IntFormula.ImmediateSubformula χ ψ) :
    χ ∈ formulaSubList θ := by
  induction θ with
  | var _ | bot => simp only [formulaSubList, List.mem_singleton] at hψ; subst hψ; cases him
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
      simp only [formulaSubList, List.mem_cons, List.mem_append] at hψ
      rcases hψ with rfl | hmem | hmem
      · simp only [IntFormula.immediateSubformula_and, IntFormula.immediateSubformula_or,
          IntFormula.immediateSubformula_imp] at him
        rcases him with rfl | rfl
        exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_formulaSubList _)),
          List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_formulaSubList _))]
      exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (iha hmem)),
        List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hmem))]

/-- Categorical completeness for finite `Finset` contexts over an infinite atom carrier. -/
theorem njProvable_of_catValid_finset [Infinite A] {Γ₀ : Finset (IntFormula A)} {φ : IntFormula A}
    (hvalid : CatValid (↑Γ₀ : Set (IntFormula A)) φ) :
    NJProvable (↑Γ₀ : Set (IntFormula A)) φ := by
  classical
  rcases hvalid with ⟨η⟩
  let Δ : Finset (IntFormula A) := (insert φ Γ₀).biUnion fun ψ ↦ (formulaSubList ψ).toFinset
  have hΔ : IsSubformulaClosed Δ := fun {χ ψ} hψ him ↦ by
    simp only [Δ, Finset.mem_biUnion, List.mem_toFinset] at hψ ⊢
    rcases hψ with ⟨θ, hθ, hmem⟩; exact ⟨θ, hθ, formulaSubList_closed hmem him⟩
  have hφΔ : φ ∈ Δ := Finset.mem_biUnion.mpr
    ⟨φ, Finset.mem_insert_self _ _, List.mem_toFinset.mpr (self_mem_formulaSubList φ)⟩
  have hΓΔ : ∀ γ ∈ Γ₀, γ ∈ Δ := fun γ hγ ↦ Finset.mem_biUnion.mpr
    ⟨γ, Finset.mem_insert_of_mem hγ, List.mem_toFinset.mpr (self_mem_formulaSubList γ)⟩
  obtain ⟨F⟩ := exists_flatteningData Δ
  let L : List (IntFormula A) := Γ₀.toList
  let P : List A := L.map F.flat
  let w₀ : ExtWorldCat (baseN F) := ⟨⟨baseN F, P⟩, Set.Subset.rfl⟩
  let s₀ : (semSet (↑Γ₀ : Set (IntFormula A))).obj (op w₀.obj) := fun ⟨γ, hγ⟩ ↦
    let vγ := Classical.choice (BaseVar.nonempty_iff_mem.mpr
      (List.mem_map_of_mem (Finset.mem_toList.mpr hγ)))
    (flatToSemExt hΔ F Set.Subset.rfl (hΓΔ γ hγ)).app (op w₀) (.var vγ)
  let dFlat : BaseDeriv (baseN F) P (F.flat φ) :=
    (semToFlatExt hΔ F Set.Subset.rfl hφΔ).app (op w₀) (η.app (op w₀.obj) s₀)
  obtain ⟨dNJ⟩ := njProvable_of_baseDeriv_baseN hΔ F dFlat
  have hmap : P.map F.natOp = L := by
    simp only [P, List.map_map]
    exact (List.map_congr_left fun γ hγ ↦
      F.natOp_flat (hΓΔ γ (Finset.mem_toList.mp hγ))).trans (List.map_id L)
  rw [hmap, F.natOp_flat hφΔ] at dNJ
  exact ⟨L, fun ψ hψ ↦ Finset.mem_toList.mp hψ, ⟨dNJ⟩⟩

/-- Categorical completeness: over an infinite atom type `A`, `CatValid Γ φ` from a finite
assumption set `Γ` implies `NJProvable Γ φ`. -/
theorem njProvable_of_catValid [Infinite A] {Γ : Set (IntFormula A)} (hΓ : Γ.Finite)
    {φ : IntFormula A} (hvalid : CatValid Γ φ) : NJProvable Γ φ := by
  have hcoe : (↑hΓ.toFinset : Set (IntFormula A)) = Γ := hΓ.coe_toFinset
  rw [← hcoe] at hvalid ⊢; exact njProvable_of_catValid_finset hvalid

/-- Categorical completeness with respect to Hilbert-style provability `IntProvable Γ φ`. -/
theorem intProvable_of_catValid [Infinite A] {Γ : Set (IntFormula A)} (hΓ : Γ.Finite)
    {φ : IntFormula A} (hvalid : CatValid Γ φ) : IntProvable Γ φ :=
  njProvable_iff_intProvable.mp (njProvable_of_catValid hΓ hvalid)

/-- Equivalence between categorical validity `CatValid Γ φ` and natural deduction provability
`NJProvable Γ φ` for finite assumption sets over infinite atom carriers. -/
theorem catValid_iff_njProvable [Infinite A] {Γ : Set (IntFormula A)} (hΓ : Γ.Finite)
    {φ : IntFormula A} : CatValid Γ φ ↔ NJProvable Γ φ :=
  ⟨njProvable_of_catValid hΓ, catValid_of_njProvable⟩

/-- Sharpness witness for `Γ.Finite`: over `ℕ`, `Set.range IntFormula.var ⊨ ⊥` holds categorically.
-/
theorem catValid_range_var_bot :
    CatValid (Set.range (IntFormula.var : ℕ → IntFormula ℕ)) .bot :=
  ⟨{ app := fun _ ↦ ↾fun s (p : ℕ) ↦ s ⟨.var p, ⟨p, rfl⟩⟩, naturality := fun _ _ _ ↦ rfl }⟩

/-- Sharpness of `Γ.Finite`: over `ℕ`, `CatValid Γ φ → NJProvable Γ φ` fails for the infinite
context `Γ = Set.range IntFormula.var`. -/
theorem catValid_not_njProvable_infinite_ctx :
    CatValid (Set.range (IntFormula.var : ℕ → IntFormula ℕ)) .bot ∧
      ¬ NJProvable (Set.range (IntFormula.var : ℕ → IntFormula ℕ)) .bot :=
  ⟨catValid_range_var_bot, not_njProvable_range_var_bot⟩

/-- Sharpness witness for `[Infinite A]`: over `PUnit`, `{var ()} ⊨ ⊥` holds categorically. -/
theorem catValid_singleton_var_bot_punit :
    CatValid ({IntFormula.var ()} : Set (IntFormula PUnit)) .bot :=
  ⟨{ app := fun _ ↦ ↾fun s (p : PUnit) ↦ p.casesOn (s ⟨.var (), rfl⟩)
     naturality := fun _ _ _ ↦ by ext s; funext ⟨⟩; rfl }⟩

/-- Sharpness of `[Infinite A]`: over `PUnit`, `CatValid Γ φ → NJProvable Γ φ` fails for the finite
context `Γ = {var ()}`. -/
theorem catValid_not_njProvable_finite_atoms :
    CatValid ({IntFormula.var ()} : Set (IntFormula PUnit)) .bot ∧
      ¬ NJProvable ({IntFormula.var ()} : Set (IntFormula PUnit)) .bot :=
  ⟨catValid_singleton_var_bot_punit, not_njProvable_singleton_var_bot_punit⟩

end CategoricalCompleteness

end Papers.arxiv_2302_09031
