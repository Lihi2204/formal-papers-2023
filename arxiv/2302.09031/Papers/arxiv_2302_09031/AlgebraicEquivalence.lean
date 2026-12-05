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
# Algebraic Soundness, Completeness, and Categorical Equivalence

Formalization of Section 3 (`\label{lem:algSoundInd}`, lines 859–1118) of Pym, Ritter, and Robinson,
*Categorical Proof-Theoretic Semantics* (`arXiv:2302.09031`), establishing the equivalence
between Sandqvist's base-extension consequence relation and categorical base-extension validity
under standard Lean axioms.

## Main declarations

- `IsBaseDisjointFlattening`, `exists_flatteningData_disjoint`,
  `exists_flatteningData_of_baseAtoms_finite`: freshness condition ensuring non-atomic flattened
  formulas avoid `baseAtoms B` (L859–862) and existence when `(baseAtoms B)ᶜ.Infinite`.
- `semBotToSemObj`, `semOrInl`, `semOrInr`, `semRestrictOrElim`, `semRuleApp`: categorical
  combinators for falsum elimination, disjunction introduction/elimination, and base-rule
  application on restricted presheaf categories.
- `algSoundIndList`, `algSoundInd`, `not_algSoundInd_without_disjoint`: inductive natural
  transformation construction and counterexample demonstrating the
  necessity of disjointness from `baseAtoms B`.
- `catBValid_of_bConseq`, `catBValid_of_bConseq_of_finite`, `catBValidList_of_bConseq`:
  algebraic soundness.
- `bConseq_of_catBValid`, `bConseq_of_catBValid_of_finite`, `bConseq_of_catBValidList`,
  `bConseq_iff_catBValid`, `bConseq_iff_catBValidList`: algebraic completeness and relative
  equivalence, together with unconditional structural clauses for atoms, conjunctions,
  implications, disjunctions, and falsum.
- `valid_of_catValid`, `catValid_of_valid`, `valid_iff_catValid`, `valid_iff_catValidList`:
  equivalence between global base-extension validity and categorical validity.

## Source correspondence

- `sn-cpts.tex` (L859–862): `IsBaseDisjointFlattening`,
  `exists_flatteningData_disjoint`.
- `sn-cpts.tex` (`\label{lem:algSoundInd}`, L863–1026):
  `algSoundIndList`, `algSoundInd`, `not_algSoundInd_without_disjoint`.
- `sn-cpts.tex` (`\label{lem:alg-sound}`, L1029–1044):
  `catBValid_of_bConseq`, `catBValidList_of_bConseq`.
- `sn-cpts.tex` (`\label{lem:alg-complete}`, L1054–1109):
  `baseProvable_of_catBValidList_atoms`, `catBValid_and_iff`, `catBValidList_and_left_iff`,
  `catBValidList_imp_right_iff`, `catBValid_or_right_iff`, `bConseq_of_catBValid`,
  `bConseq_of_catBValidList`.
- `sn-cpts.tex` (`\label{prop:equiv}`, L1112–1117):
  `valid_iff_catValid`, `valid_iff_catValidList`.

## Formalization Notes

- `\label{lem:algSoundInd}` (L859–1026): non-atomic flattened atoms `δ^♭` (`δ ∈ Δ` non-atomic)
  must be disjoint from `baseAtoms B` (`not_algSoundInd_without_disjoint` refutes the conclusion
  when a non-atomic flattened atom occurs in `B`, whereas atomic `γ ∈ Γ` cannot and need not be
  renamed away from `baseAtoms B`); the proof case list omits the falsum rule
  `(⇒ ⊥^♭) ⇒ p` of `N_{Δ^♭}` (`\label{def:N}`, L582) and the `p^♮ = ⊥` subcase of `∨E`; and the
  `∨E` subcase `p^♮ = φ₁ ∨ φ₂` (L1008, L1011, L1020–1021) writes `p` for the bound atom `q` and
  `μ^φ, μ^ψ` for `μ^{ψ₁}, μ^{ψ₂}`.
- `\label{lem:alg-sound}` (L1030) and `\label{lem:alg-complete}` (L1058): `Γ ⊩_B φ` must use the
  repaired base consequence `BConseq B Γ φ` concluding at `C ⊇ B` rather than the literal L512
  `(Inf)` clause `LiteralBConseq` (`catBValid_empty_singleton_var_self` vs
  `not_literalBConseq_empty_var_self`), and the proof of `\label{lem:alg-complete}` omits `⊥`.
-/

public section

namespace Papers.arxiv_2302_09031

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

universe u

/-! ### Disjoint Flattening Data (`sn-cpts.tex`, L859–862) -/

section DisjointFlattening

variable {A : Type u}

/-- A flattening `F : FlatteningData Δ` is base-disjoint from `B : Base A` if every non-atomic
formula `δ ∈ Δ` is sent by `F.flat` to an atom outside `baseAtoms B`. Atomic formulas `.var q`
are fixed by `F.flat` and already satisfy `F.natOp q = .var q`. -/
def IsBaseDisjointFlattening {Δ : Finset (IntFormula A)} (F : FlatteningData Δ)
    (B : Base A) : Prop :=
  ∀ δ ∈ Δ, (∀ q : A, δ ≠ .var q) → F.flat δ ∉ baseAtoms B

lemma isBaseDisjointFlattening_def {Δ : Finset (IntFormula A)} (F : FlatteningData Δ)
    (B : Base A) :
    IsBaseDisjointFlattening F B =
      ∀ δ ∈ Δ, (∀ q : A, δ ≠ .var q) → F.flat δ ∉ baseAtoms B := by
  rfl

@[simp, grind =]
lemma isBaseDisjointFlattening_iff {Δ : Finset (IntFormula A)} {F : FlatteningData Δ}
    {B : Base A} :
    IsBaseDisjointFlattening F B ↔
      ∀ δ ∈ Δ, (∀ q : A, δ ≠ .var q) → F.flat δ ∉ baseAtoms B := by
  rfl

/-- Under `IsBaseDisjointFlattening F B`, `F.natOp` fixes every atom occurring in `B`. -/
theorem IsBaseDisjointFlattening.natOp_eq_var {Δ : Finset (IntFormula A)} {F : FlatteningData Δ}
    {B : Base A} (hdisj : IsBaseDisjointFlattening F B) {a : A} (ha : a ∈ baseAtoms B) :
    F.natOp a = .var a :=
  F.natOp_eq_var_of_forall_ne fun δ hδ hna heq ↦ hdisj δ hδ hna (heq ▸ ha)

private def subformulasOf : IntFormula A → List (IntFormula A)
  | .var p => [.var p] | .bot => [.bot]
  | .and φ ψ => (.and φ ψ) :: (subformulasOf φ ++ subformulasOf ψ)
  | .or φ ψ => (.or φ ψ) :: (subformulasOf φ ++ subformulasOf ψ)
  | .imp φ ψ => (.imp φ ψ) :: (subformulasOf φ ++ subformulasOf ψ)

private lemma self_mem_subformulasOf : ∀ φ : IntFormula A, φ ∈ subformulasOf φ
  | .var _ | .bot | .and _ _ | .or _ _ | .imp _ _ => List.mem_cons_self

private lemma subformulasOf_mem_of_immediate {χ ψ θ : IntFormula A}
    (hψ : ψ ∈ subformulasOf θ) (him : IntFormula.ImmediateSubformula χ ψ) :
    χ ∈ subformulasOf θ := by
  induction θ with
  | var _ | bot => simp only [subformulasOf, List.mem_singleton] at hψ; subst hψ; cases him
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [subformulasOf, List.mem_cons, List.mem_append] at hψ
    rcases hψ with rfl | hmem | hmem
    · simp only [IntFormula.immediateSubformula_and, IntFormula.immediateSubformula_or,
        IntFormula.immediateSubformula_imp] at him
      rcases him with rfl | rfl
      exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_subformulasOf _)),
        List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_subformulasOf _))]
    exacts [List.mem_cons_of_mem _ (List.mem_append_left _ (iha hmem)),
      List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hmem))]

private def subformulaClosure [DecidableEq A] (L : List (IntFormula A))
    (φ : IntFormula A) : Finset (IntFormula A) :=
  (φ :: L).toFinset.biUnion fun ψ ↦ (subformulasOf ψ).toFinset

private lemma isSubformulaClosed_subformulaClosure [DecidableEq A] (L : List (IntFormula A))
    (φ : IntFormula A) : IsSubformulaClosed (subformulaClosure L φ) := by
  intro χ ψ hψ him
  simp only [subformulaClosure, Finset.mem_biUnion, List.mem_toFinset] at hψ ⊢
  rcases hψ with ⟨θ, hθ, hmem⟩
  exact ⟨θ, hθ, subformulasOf_mem_of_immediate hmem him⟩

private lemma mem_subformulaClosure_self [DecidableEq A] (L : List (IntFormula A))
    (φ : IntFormula A) : φ ∈ subformulaClosure L φ :=
  Finset.mem_biUnion.mpr
    ⟨φ, List.mem_toFinset.mpr List.mem_cons_self,
      List.mem_toFinset.mpr (self_mem_subformulasOf φ)⟩

private lemma mem_subformulaClosure_of_mem [DecidableEq A] {L : List (IntFormula A)}
    {φ γ : IntFormula A} (hγ : γ ∈ L) : γ ∈ subformulaClosure L φ :=
  Finset.mem_biUnion.mpr
    ⟨γ, List.mem_toFinset.mpr (List.mem_cons_of_mem φ hγ),
      List.mem_toFinset.mpr (self_mem_subformulasOf γ)⟩

private lemma exists_fresh_disjoint_list {B : Base A} (hB : (baseAtoms B)ᶜ.Infinite)
    (used : Finset A) :
    ∀ L : List (IntFormula A),
      ∃ f : IntFormula A → A,
        (∀ x ∈ L, f x ∉ baseAtoms B ∧ f x ∉ used) ∧ Set.InjOn f {x | x ∈ L}
  | [] => ⟨fun _ ↦ hB.nonempty.some, nofun, nofun⟩
  | x :: xs => by
    classical
    obtain ⟨f, hfresh, hinj⟩ := exists_fresh_disjoint_list hB used xs
    by_cases hx : x ∈ xs
    · refine ⟨f, fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hfresh x hx) (hfresh y),
        fun y₁ hy₁ y₂ hy₂ heq ↦ hinj ?_ ?_ heq⟩
      exacts [(List.mem_cons.mp hy₁).elim (· ▸ hx) id,
        (List.mem_cons.mp hy₂).elim (· ▸ hx) id]
    · have hinf : ((baseAtoms B)ᶜ \ ((used ∪ xs.toFinset.image f : Finset A) : Set A)).Infinite :=
        hB.sdiff (Finset.finite_toSet _)
      obtain ⟨a, haB, haUsed⟩ := hinf.nonempty
      simp only [Finset.coe_union, Finset.coe_image, List.coe_toFinset, Set.mem_union,
        Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq, not_or, not_exists, not_and] at haUsed
      refine ⟨fun y ↦ if y = x then a else f y, fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ heq ↦ ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hxs
        · simp only [↓reduceIte]; exact ⟨haB, haUsed.1⟩
        · simp only [ne_of_mem_of_not_mem hxs hx, ↓reduceIte]; exact hfresh y hxs
      · rcases List.mem_cons.mp hy₁ with rfl | h1 <;>
          rcases List.mem_cons.mp hy₂ with rfl | h2
        · rfl
        · simp only [↓reduceIte, ne_of_mem_of_not_mem h2 hx] at heq
          exact absurd heq.symm (haUsed.2 y₂ h2)
        · simp only [ne_of_mem_of_not_mem h1 hx, ↓reduceIte] at heq
          exact absurd heq (haUsed.2 y₁ h1)
        · simp only [ne_of_mem_of_not_mem h1 hx, ne_of_mem_of_not_mem h2 hx, ↓reduceIte] at heq
          exact hinj h1 h2 heq

/-- Whenever `(baseAtoms B)ᶜ` is infinite, every finite formula set `Δ` admits a flattening
`F : FlatteningData Δ` whose non-atomic flattened atoms avoid `baseAtoms B`. -/
theorem exists_flatteningData_disjoint {B : Base A} (hB : (baseAtoms B)ᶜ.Infinite)
    (Δ : Finset (IntFormula A)) :
    ∃ F : FlatteningData Δ, IsBaseDisjointFlattening F B := by
  classical
  let nonAtoms : List (IntFormula A) := (Δ.filter fun δ ↦ !isAtomicFormula δ).toList
  obtain ⟨f, hfresh, hinj⟩ :=
    exists_fresh_disjoint_list hB (Δ.biUnion fun ψ ↦ ψ.varList.toFinset) nonAtoms
  have memNA : ∀ {δ}, δ ∈ Δ → (∀ p : A, δ ≠ .var p) → δ ∈ nonAtoms := fun hδ hna ↦ by
    simp only [nonAtoms, Finset.mem_toList, Finset.mem_filter]
    exact ⟨hδ, by simp [isAtomicFormula_eq_false_iff.mpr hna]⟩
  refine ⟨⟨fun δ ↦ match δ with | .var p => p | _ => f δ, fun _ ↦ rfl, ?_, ?_⟩, ?_⟩
  · intro δ hδ hna ψ hψ hmem
    cases δ with
    | var p => exact absurd rfl (hna p)
    | bot | and _ _ | or _ _ | imp _ _ =>
      exact (hfresh _ (memNA hδ hna)).2 (Finset.mem_biUnion.mpr
        ⟨ψ, hψ, List.mem_toFinset.mpr (IntFormula.mem_varList_iff.mpr hmem)⟩)
  · intro δ₁ h₁ δ₂ h₂ heq
    refine hinj (memNA h₁.1 h₁.2) (memNA h₂.1 h₂.2) ?_
    cases δ₁ with
    | var p => exact absurd rfl (h₁.2 p)
    | bot | and _ _ | or _ _ | imp _ _ =>
      cases δ₂ with
      | var q => exact absurd rfl (h₂.2 q)
      | bot | and _ _ | or _ _ | imp _ _ => exact heq
  · intro δ hδ hna
    cases δ with
    | var p => exact absurd rfl (hna p)
    | bot | and _ _ | or _ _ | imp _ _ => exact (hfresh _ (memNA hδ hna)).1

/-- Over an infinite atom carrier `A`, any base `B` using only finitely many atoms admits a
base-disjoint flattening for every finite formula set `Δ`. -/
theorem exists_flatteningData_of_baseAtoms_finite [Infinite A] {B : Base A}
    (hB : (baseAtoms B).Finite) (Δ : Finset (IntFormula A)) :
    ∃ F : FlatteningData Δ, IsBaseDisjointFlattening F B :=
  exists_flatteningData_disjoint hB.infinite_compl Δ

end DisjointFlattening

/-! ### Categorical Combinators on Presheaves and Restricted Subcategories -/

section CategoricalCombinators

variable {A : Type u}

private def forallAtomsProj {W : Type u} [Category.{u} W] (K : A → (Wᵒᵖ ⥤ Type u)) (p : A) :
    forallAtoms K ⟶ K p where
  app _ := ↾fun s ↦ s p

private def forallAtomsLift {W : Type u} [Category.{u} W] {H : Wᵒᵖ ⥤ Type u}
    {K : A → (Wᵒᵖ ⥤ Type u)} (f : ∀ p : A, H ⟶ K p) : H ⟶ forallAtoms K where
  app X := ↾fun x p ↦ (f p).app X x
  naturality {_ _} g := ConcreteCategory.hom_ext _ _ fun x ↦
    funext fun p ↦ NatTrans.naturality_apply (f p) g x

private def restrictForallAtomsProj (P : ObjectProperty (BaseCtx A))
    (K : A → ((BaseCtx A)ᵒᵖ ⥤ Type u)) (p : A) :
    restrictPresheaf P (forallAtoms K) ⟶ restrictPresheaf P (K p) :=
  Functor.whiskerLeft P.ι.op (forallAtomsProj K p)

private def restrictForallAtomsLift (P : ObjectProperty (BaseCtx A))
    {H : (P.FullSubcategory)ᵒᵖ ⥤ Type u} {K : A → ((BaseCtx A)ᵒᵖ ⥤ Type u)}
    (f : ∀ p : A, H ⟶ restrictPresheaf P (K p)) :
    H ⟶ restrictPresheaf P (forallAtoms K) where
  app X := ↾fun x p ↦ (f p).app X x
  naturality {_ _} g := ConcreteCategory.hom_ext _ _ fun x ↦
    funext fun p ↦ NatTrans.naturality_apply (f p) g x

/-- Ex falso quodlibet natural transformation $\llbracket \bot \rrbracket \to \llbracket \chi
\rrbracket$ on `(BaseCtx A)ᵒᵖ ⥤ Type u` for every formula `χ : IntFormula A`. -/
def semBotToSemObj : ∀ (χ : IntFormula A), semObj .bot ⟶ semObj χ
  | .var p => forallAtomsProj semAtom p
  | .bot => 𝟙 _
  | .and χ₁ χ₂ => lift (semBotToSemObj χ₁) (semBotToSemObj χ₂)
  | .imp χ₁ χ₂ =>
      (FunctorToTypes.functorHomEquiv.{u} (semObj χ₁) (semObj .bot) (semObj χ₂)).symm
        (snd _ _ ≫ semBotToSemObj χ₂)
  | .or χ₁ χ₂ =>
      forallAtomsLift fun p ↦
        (FunctorToTypes.functorHomEquiv.{u} ((semObj χ₁).functorHom (semAtom p)) (semObj .bot)
          (((semObj χ₂).functorHom (semAtom p)).functorHom (semAtom p))).symm <|
          (FunctorToTypes.functorHomEquiv.{u} ((semObj χ₂).functorHom (semAtom p))
            (((semObj χ₁).functorHom (semAtom p)) ⊗ semObj .bot) (semAtom p)).symm
            (snd _ _ ≫ snd _ _ ≫ forallAtomsProj semAtom p)

/-- Left disjunction introduction natural transformation $\llbracket \psi_1 \rrbracket \to
\llbracket \psi_1 \vee \psi_2 \rrbracket$ on `(BaseCtx A)ᵒᵖ ⥤ Type u`. -/
def semOrInl (ψ₁ ψ₂ : IntFormula A) : semObj ψ₁ ⟶ semObj (ψ₁.or ψ₂) :=
  forallAtomsLift fun p ↦
    let E₁ := (semObj ψ₁).functorHom (semAtom p)
    let E₂ := (semObj ψ₂).functorHom (semAtom p)
    let ev₁ := FunctorToTypes.functorHomEquiv.{u} (semObj ψ₁) E₁ (semAtom p) (𝟙 E₁)
    (FunctorToTypes.functorHomEquiv.{u} E₁ (semObj ψ₁) (E₂.functorHom (semAtom p))).symm <|
      (FunctorToTypes.functorHomEquiv.{u} E₂ (E₁ ⊗ semObj ψ₁) (semAtom p)).symm
        (snd E₂ (E₁ ⊗ semObj ψ₁) ≫ (β_ E₁ (semObj ψ₁)).hom ≫ ev₁)

/-- Right disjunction introduction natural transformation $\llbracket \psi_2 \rrbracket \to
\llbracket \psi_1 \vee \psi_2 \rrbracket$ on `(BaseCtx A)ᵒᵖ ⥤ Type u`. -/
def semOrInr (ψ₁ ψ₂ : IntFormula A) : semObj ψ₂ ⟶ semObj (ψ₁.or ψ₂) :=
  forallAtomsLift fun p ↦
    let E₁ := (semObj ψ₁).functorHom (semAtom p)
    let E₂ := (semObj ψ₂).functorHom (semAtom p)
    let ev₂ := FunctorToTypes.functorHomEquiv.{u} (semObj ψ₂) E₂ (semAtom p) (𝟙 E₂)
    (FunctorToTypes.functorHomEquiv.{u} E₁ (semObj ψ₂) (E₂.functorHom (semAtom p))).symm <|
      (FunctorToTypes.functorHomEquiv.{u} E₂ (E₁ ⊗ semObj ψ₂) (semAtom p)).symm
        (lift (snd E₂ (E₁ ⊗ semObj ψ₂) ≫ snd E₁ (semObj ψ₂)) (fst E₂ (E₁ ⊗ semObj ψ₂)) ≫ ev₂)

private def tensorSwapRight {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Z) ⊗ Y :=
  lift (lift (fst (X ⊗ Y) Z ≫ fst X Y) (snd (X ⊗ Y) Z)) (fst (X ⊗ Y) Z ≫ snd X Y)

private def semRestrictOrElimVar {P : ObjectProperty (BaseCtx A)}
    (hP : IsUpwardClosedWorldProp P) {ψ₁ ψ₂ : IntFormula A} (q : A)
    {H : (P.FullSubcategory)ᵒᵖ ⥤ Type u}
    (η₀ : H ⟶ semRestrict P (ψ₁.or ψ₂))
    (η₁ : H ⊗ semRestrict P ψ₁ ⟶ semRestrict P (.var q))
    (η₂ : H ⊗ semRestrict P ψ₂ ⟶ semRestrict P (.var q)) :
    H ⟶ semRestrict P (.var q) :=
  let K : A → ((BaseCtx A)ᵒᵖ ⥤ Type u) := fun p ↦
    semObj ((ψ₁.imp (.var p)).imp ((ψ₂.imp (.var p)).imp (.var p)))
  let η₀q := η₀ ≫ restrictForallAtomsProj P K q
  let η₁' := restrictCurryEquiv hP H (semObj ψ₁) (semAtom q) η₁
  let η₂' := restrictCurryEquiv hP H (semObj ψ₂) (semAtom q) η₂
  let u₁ := (restrictCurryEquiv hP H (semObj (ψ₁.imp (.var q)))
    (semObj ((ψ₂.imp (.var q)).imp (.var q)))).symm η₀q
  let u₂ := (restrictCurryEquiv hP (H ⊗ semRestrict P (ψ₁.imp (.var q)))
    (semObj (ψ₂.imp (.var q))) (semAtom q)).symm u₁
  lift (lift (𝟙 H) η₁') η₂' ≫ u₂

private def semRestrictOrElimImp {P : ObjectProperty (BaseCtx A)}
    (hP : IsUpwardClosedWorldProp P) {ψ₁ ψ₂ φ₁ φ₂ : IntFormula A}
    (ih₂ : ∀ {H' : (P.FullSubcategory)ᵒᵖ ⥤ Type u},
      (H' ⟶ semRestrict P (ψ₁.or ψ₂)) → (H' ⊗ semRestrict P ψ₁ ⟶ semRestrict P φ₂) →
      (H' ⊗ semRestrict P ψ₂ ⟶ semRestrict P φ₂) → (H' ⟶ semRestrict P φ₂))
    {H : (P.FullSubcategory)ᵒᵖ ⥤ Type u}
    (η₀ : H ⟶ semRestrict P (ψ₁.or ψ₂))
    (η₁ : H ⊗ semRestrict P ψ₁ ⟶ semRestrict P (φ₁.imp φ₂))
    (η₂ : H ⊗ semRestrict P ψ₂ ⟶ semRestrict P (φ₁.imp φ₂)) :
    H ⟶ semRestrict P (φ₁.imp φ₂) :=
  let μ₁ := tensorSwapRight H (semRestrict P φ₁) (semRestrict P ψ₁) ≫
    (restrictCurryEquiv hP (H ⊗ semRestrict P ψ₁) (semObj φ₁) (semObj φ₂)).symm η₁
  let μ₂ := tensorSwapRight H (semRestrict P φ₁) (semRestrict P ψ₂) ≫
    (restrictCurryEquiv hP (H ⊗ semRestrict P ψ₂) (semObj φ₁) (semObj φ₂)).symm η₂
  restrictCurryEquiv hP H (semObj φ₁) (semObj φ₂) (ih₂ (fst H (semRestrict P φ₁) ≫ η₀) μ₁ μ₂)

/-- Categorical disjunction elimination on an upward-closed full subcategory `P`: given
`η₀ : H ⟶ semRestrict P (ψ₁.or ψ₂)` and branches `η₁ : H ⊗ semRestrict P ψ₁ ⟶ semRestrict P χ`
and `η₂ : H ⊗ semRestrict P ψ₂ ⟶ semRestrict P χ`, constructs `H ⟶ semRestrict P χ` by structural
recursion on `χ`. -/
def semRestrictOrElim {P : ObjectProperty (BaseCtx A)} (hP : IsUpwardClosedWorldProp P)
    {ψ₁ ψ₂ : IntFormula A} :
    ∀ (χ : IntFormula A) {H : (P.FullSubcategory)ᵒᵖ ⥤ Type u},
      (H ⟶ semRestrict P (ψ₁.or ψ₂)) → (H ⊗ semRestrict P ψ₁ ⟶ semRestrict P χ) →
      (H ⊗ semRestrict P ψ₂ ⟶ semRestrict P χ) → (H ⟶ semRestrict P χ)
  | .var q, _, η₀, η₁, η₂ => semRestrictOrElimVar hP q η₀ η₁ η₂
  | .bot, _, η₀, η₁, η₂ =>
      restrictForallAtomsLift P fun q ↦ semRestrictOrElimVar hP q η₀
        (η₁ ≫ restrictForallAtomsProj P semAtom q) (η₂ ≫ restrictForallAtomsProj P semAtom q)
  | .and φ₁ φ₂, _, η₀, η₁, η₂ =>
      lift (semRestrictOrElim hP φ₁ η₀ (η₁ ≫ fst (semRestrict P φ₁) (semRestrict P φ₂))
              (η₂ ≫ fst (semRestrict P φ₁) (semRestrict P φ₂)))
        (semRestrictOrElim hP φ₂ η₀ (η₁ ≫ snd (semRestrict P φ₁) (semRestrict P φ₂))
          (η₂ ≫ snd (semRestrict P φ₁) (semRestrict P φ₂)))
  | .imp _ φ₂, _, η₀, η₁, η₂ => semRestrictOrElimImp hP (semRestrictOrElim hP φ₂) η₀ η₁ η₂
  | .or φ₁ φ₂, _, η₀, η₁, η₂ =>
      let K : A → ((BaseCtx A)ᵒᵖ ⥤ Type u) := fun q ↦
        semObj ((φ₁.imp (.var q)).imp ((φ₂.imp (.var q)).imp (.var q)))
      restrictForallAtomsLift P fun q ↦
        semRestrictOrElimImp hP
          (semRestrictOrElimImp hP (fun h₀ h₁ h₂ ↦ semRestrictOrElimVar hP q h₀ h₁ h₂))
          η₀ (η₁ ≫ restrictForallAtomsProj P K q) (η₂ ≫ restrictForallAtomsProj P K q)

private def semAtomListVars (C : Base A) {P : List A} :
    ∀ (Q : List A), (∀ {a : A}, BaseVar a Q → BaseVar a P) → (semAtomList Q).obj (op ⟨C, P⟩)
  | [], _ => PUnit.unit
  | _ :: Q', ρ => (.var (ρ .head), semAtomListVars C Q' fun v ↦ ρ (.tail v))

private lemma semAtomListVars_map {C C' : Base A} {P P' : List A}
    (τ : (⟨C', P'⟩ : BaseCtx A) ⟶ ⟨C, P⟩) :
    ∀ (Q : List A) (ρ : ∀ {a : A}, BaseVar a Q → BaseVar a P)
      (ρ' : ∀ {a : A}, BaseVar a Q → BaseVar a P'),
      (∀ {a : A} (v : BaseVar a Q), BaseCtx.Hom.substMap τ (ρ v) = .var (ρ' v)) →
      (semAtomList Q).map (op τ) (semAtomListVars C Q ρ) = semAtomListVars C' Q ρ'
  | [], _, _, _ => rfl
  | _ :: Q', ρ, ρ', hτ => Prod.ext (hτ .head)
      (semAtomListVars_map τ Q' (fun v ↦ ρ (.tail v)) (fun v ↦ ρ' (.tail v)) fun v ↦ hτ (.tail v))

private lemma substLift_appendLeft {C : Base A} {Q Q' : List A}
    (σ : ∀ {a : A}, BaseVar a Q → BaseDeriv C Q' a) :
    ∀ (S : List A) {a : A} (v : BaseVar a S),
      BaseDeriv.substLift σ S (BaseVar.appendLeft Q v) = .var (BaseVar.appendLeft Q' v)
  | _ :: _, _, .head => rfl
  | q :: xs, _, .tail v => by
      change (BaseDeriv.substLift σ xs (BaseVar.appendLeft Q v)).weakenHead q =
        .var (.tail (BaseVar.appendLeft Q' v))
      rw [substLift_appendLeft σ xs v]; rfl

private lemma substLift_appendRight {C : Base A} {Q Q' : List A}
    (σ : ∀ {a : A}, BaseVar a Q → BaseDeriv C Q' a) :
    ∀ (S : List A) {a : A} (v : BaseVar a Q),
      BaseDeriv.substLift σ S (BaseVar.appendRight S v) =
        (σ v).subst (fun w ↦ .var (BaseVar.appendRight S w))
  | [], _, v => (BaseDeriv.subst_id (σ v)).symm
  | q :: xs, _, v => by
      change (BaseDeriv.substLift σ xs (BaseVar.appendRight xs v)).weakenHead q =
        (σ v).subst (fun w ↦ .var (.tail (BaseVar.appendRight xs w)))
      rw [substLift_appendRight σ xs v, BaseDeriv.weakenHead_def, BaseDeriv.subst_weaken]; rfl

/-- Natural transformation interpreting an application of an atomic rule `R ∈ B` across the full
subcategory $\mathcal{W}_{\mathcal{B}}$. -/
def semRuleApp {B : Base A} {R : BaseRule A} (hR : R ∈ B) {H : (ExtWorldCat B)ᵒᵖ ⥤ Type u}
    (hprems : ∀ i : Fin R.premises.length,
      H ⊗ restrictPresheaf (extWorldProp B) (semAtomList (R.premises[i]).1) ⟶
        semRestrict (extWorldProp B) (.var (R.premises[i]).2)) :
    H ⟶ semRestrict (extWorldProp B) (.var R.conclusion) where
  app W := ↾fun (x : H.obj W) ↦
    let C := W.unop.obj.base
    let Q := W.unop.obj.ctx
    let hBC : B ⊆ C := W.unop.property
    BaseDeriv.app R (hBC hR) fun i ↦
      let S := (R.premises[i]).1
      let W_i : (ExtWorldCat B)ᵒᵖ := op ⟨⟨C, S ++ Q⟩, hBC⟩
      let π_R : W ⟶ W_i := (ObjectProperty.homMk (BaseCtx.ofAppendRight C S Q)).op
      (hprems i).app W_i (H.map π_R x, semAtomListVars C S (BaseVar.appendLeft Q))
  naturality {W W'} θ := ConcreteCategory.hom_ext _ _ fun x ↦ by
    rcases W with ⟨⟨⟨C, Q⟩, hBC⟩⟩
    rcases W' with ⟨⟨⟨C', Q'⟩, hBC'⟩⟩
    let τ : BaseCtx.Hom ⟨C', Q'⟩ ⟨C, Q⟩ := θ.unop.hom
    symm
    change ((BaseDeriv.app R (hBC hR) _).mono τ.le_base).subst τ.substMap =
      BaseDeriv.app R (hBC' hR) _
    refine congrArg (BaseDeriv.app R (hBC' hR)) (funext fun i ↦ ?_)
    let S := (R.premises[i]).1
    let obj_i : ExtWorldCat B := ⟨⟨C, S ++ Q⟩, hBC⟩
    let obj_i' : ExtWorldCat B := ⟨⟨C', S ++ Q'⟩, hBC'⟩
    let τ_i : (⟨C', S ++ Q'⟩ : BaseCtx A) ⟶ ⟨C, S ++ Q⟩ :=
      BaseCtx.Hom.mk τ.le_base (BaseDeriv.substLift τ.substMap S)
    let θ_i : op obj_i ⟶ op obj_i' := (ObjectProperty.homMk (X := obj_i') (Y := obj_i) τ_i).op
    let π_R : op (⟨⟨C, Q⟩, hBC⟩ : ExtWorldCat B) ⟶ op obj_i :=
      (ObjectProperty.homMk (X := obj_i) (Y := ⟨⟨C, Q⟩, hBC⟩) (BaseCtx.ofAppendRight C S Q)).op
    let π_R' : op (⟨⟨C', Q'⟩, hBC'⟩ : ExtWorldCat B) ⟶ op obj_i' :=
      (ObjectProperty.homMk (X := obj_i') (Y := ⟨⟨C', Q'⟩, hBC'⟩)
        (BaseCtx.ofAppendRight C' S Q')).op
    let y : (H ⊗ restrictPresheaf (extWorldProp B) (semAtomList S)).obj (op obj_i) :=
      (H.map π_R x, semAtomListVars C S (BaseVar.appendLeft Q))
    have hnat := NatTrans.naturality_apply (D := Type u) (hprems i) θ_i y
    refine hnat.symm.trans (congrArg ((hprems i).app (op obj_i')) (Prod.ext ?_ ?_))
    · have hcomm : π_R ≫ θ_i = θ ≫ π_R' :=
        Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (BaseCtx.Hom.ext fun v ↦
          (substLift_appendRight τ.substMap S v).trans
            (by dsimp [θ_i, τ_i, π_R, π_R', τ]; rw [BaseDeriv.mono_refl]; rfl)))
      exact congrArg (fun (m : H.obj (op ⟨⟨C, Q⟩, hBC⟩) ⟶ H.obj (op obj_i')) ↦
          ConcreteCategory.hom m x)
        ((H.map_comp _ _).symm.trans (congrArg H.map hcomm |>.trans (H.map_comp _ _)))
    · exact semAtomListVars_map τ_i S (BaseVar.appendLeft Q) (BaseVar.appendLeft Q')
        fun v ↦ substLift_appendLeft τ.substMap S v

private def semListVarProj (P : ObjectProperty (BaseCtx A)) (f : A → IntFormula A) :
    ∀ {L : List A} {p : A}, BaseVar p L → (semListRestrict P (L.map f) ⟶ semRestrict P (f p))
  | _ :: xs, _, .head => fst (semRestrict P (f _)) (semListRestrict P (xs.map f))
  | _ :: xs, _, .tail v =>
      snd (semRestrict P (f _)) (semListRestrict P (xs.map f)) ≫ semListVarProj P f v

private noncomputable def semListMemProj (P : ObjectProperty (BaseCtx A)) :
    ∀ {L : List (IntFormula A)} {γ : IntFormula A},
      γ ∈ L → (semListRestrict P L ⟶ semRestrict P γ)
  | φ :: xs, γ, h => by
      classical
      exact if heq : γ = φ then
        fst (semRestrict P φ) (semListRestrict P xs) ≫ eqToHom (congrArg (semRestrict P) heq.symm)
      else
        snd (semRestrict P φ) (semListRestrict P xs) ≫
          semListMemProj P ((List.mem_cons.mp h).resolve_left heq)

private def semListAppendFromTensor (P : ObjectProperty (BaseCtx A)) :
    ∀ (L₁ L₂ : List (IntFormula A)),
      semListRestrict P L₁ ⊗ semListRestrict P L₂ ⟶ semListRestrict P (L₁ ++ L₂)
  | [], L₂ => snd (semListRestrict P []) (semListRestrict P L₂)
  | φ :: L₁, L₂ =>
      let X := semRestrict P φ ⊗ semListRestrict P L₁
      let Y := semListRestrict P L₂
      lift (fst X Y ≫ fst (semRestrict P φ) (semListRestrict P L₁))
        (lift (fst X Y ≫ snd (semRestrict P φ) (semListRestrict P L₁)) (snd X Y) ≫
          semListAppendFromTensor P L₁ L₂)

end CategoricalCombinators

/-! ### Lemma `\label{lem:algSoundInd}` and Disjointness Sharpness (`sn-cpts.tex`, L859–1026) -/

section AlgSoundInd

variable {A : Type u}

private def tensorAssocMid {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Z ⊗ Y) :=
  lift (fst (X ⊗ Y) Z ≫ fst X Y) (lift (snd (X ⊗ Y) Z) (fst (X ⊗ Y) Z ≫ snd X Y))

private theorem exists_algSoundIndList {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B : Base A} (hdisj : IsBaseDisjointFlattening F B)
    (L : List (IntFormula A)) (hL : ∀ γ ∈ L, γ ∈ Δ) :
    ∀ {P : List A} {p : A},
      BaseDeriv (B ∪ (baseN F ∪ {R | ∃ γ ∈ L, R = ⟨[], F.flat γ⟩})) P p →
      Nonempty (semListRestrict (extWorldProp B) L ⊗
          semListRestrict (extWorldProp B) (P.map F.natOp) ⟶
        semRestrict (extWorldProp B) (F.natOp p))
  | _, _, .var v => ⟨snd _ _ ≫ semListVarProj (extWorldProp B) F.natOp v⟩
  | P, _, .app R hR d => by
      classical
      let W' := extWorldProp B
      have hUp : IsUpwardClosedWorldProp W' := isUpwardClosedWorldProp_extWorldProp B
      let H := semListRestrict W' L ⊗ semListRestrict W' (P.map F.natOp)
      have ih : ∀ i : Fin R.premises.length,
          semListRestrict W' L ⊗ semListRestrict W' (((R.premises[i]).1 ++ P).map F.natOp) ⟶
            semRestrict W' (F.natOp (R.premises[i]).2) :=
        fun i ↦ (exists_algSoundIndList hΔ F hdisj L hL (d i)).some
      rcases hR with hRB | hRN | ⟨γ, hγL, rfl⟩
      · have hr : F.natOp R.conclusion = .var R.conclusion :=
          hdisj.natOp_eq_var ⟨R, hRB, Or.inl rfl⟩
        refine ⟨semRuleApp hRB (fun i ↦ ?_) ≫ eqToHom (congrArg (semRestrict W') hr.symm)⟩
        let S := (R.premises[i]).1
        let q := (R.premises[i]).2
        have hmem : (S, q) ∈ R.premises := List.getElem_mem i.isLt
        have hq : F.natOp q = .var q :=
          hdisj.natOp_eq_var ⟨R, hRB, Or.inr ⟨(S, q), hmem, Or.inr rfl⟩⟩
        have hS : S.map F.natOp = S.map IntFormula.var :=
          List.map_congr_left fun a ha ↦
            hdisj.natOp_eq_var ⟨R, hRB, Or.inr ⟨(S, q), hmem, Or.inl ha⟩⟩
        have hctx : (S ++ P).map F.natOp = S.map IntFormula.var ++ P.map F.natOp := by
          rw [List.map_append, hS]
        exact tensorAssocMid (semListRestrict W' L) (semListRestrict W' (P.map F.natOp))
            (restrictPresheaf W' (semAtomList S)) ≫
          lift (fst _ _) (snd _ _ ≫ semListAppendFromTensor W' (S.map .var) (P.map F.natOp) ≫
            eqToHom (congrArg (semListRestrict W') hctx.symm)) ≫
          ih i ≫ eqToHom (congrArg (semRestrict W') hq)
      · cases hRN with
        | @impI ψ₁ ψ₂ h =>
            have hctx : ([F.flat ψ₁] ++ P).map F.natOp = ψ₁ :: P.map F.natOp := by
              simp [F.natOp_flat (hΔ.imp_left h)]
            have body : H ⊗ semRestrict W' ψ₁ ⟶ semRestrict W' ψ₂ :=
              tensorAssocMid (semListRestrict W' L) (semListRestrict W' (P.map F.natOp))
                  (semRestrict W' ψ₁) ≫
                lift (fst _ _) (snd _ _ ≫ eqToHom (congrArg (semListRestrict W') hctx.symm)) ≫
                ih ⟨0, by simp⟩ ≫
                eqToHom (congrArg (semRestrict W') (F.natOp_flat (hΔ.imp_right h)))
            exact ⟨restrictCurryEquiv hUp H (semObj ψ₁) (semObj ψ₂) body ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat h).symm)⟩
        | @impE ψ₁ ψ₂ h =>
            have h₀ := ih ⟨0, by simp⟩ ≫ eqToHom (congrArg (semRestrict W') (F.natOp_flat h))
            have h₁ := ih ⟨1, by simp⟩ ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat (hΔ.imp_left h)))
            exact ⟨lift (𝟙 H) h₁ ≫ (restrictCurryEquiv hUp H (semObj ψ₁) (semObj ψ₂)).symm h₀ ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat (hΔ.imp_right h)).symm)⟩
        | @andI ψ₁ ψ₂ h =>
            have h₀ := ih ⟨0, by simp⟩ ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat (hΔ.and_left h)))
            have h₁ := ih ⟨1, by simp⟩ ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat (hΔ.and_right h)))
            exact ⟨lift h₀ h₁ ≫ eqToHom (congrArg (semRestrict W') (F.natOp_flat h).symm)⟩
        | @andEL ψ₁ ψ₂ h =>
            exact ⟨ih ⟨0, by simp⟩ ≫ eqToHom (congrArg (semRestrict W') (F.natOp_flat h)) ≫
              fst (semRestrict W' ψ₁) (semRestrict W' ψ₂) ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat (hΔ.and_left h)).symm)⟩
        | @andER ψ₁ ψ₂ h =>
            exact ⟨ih ⟨0, by simp⟩ ≫ eqToHom (congrArg (semRestrict W') (F.natOp_flat h)) ≫
              snd (semRestrict W' ψ₁) (semRestrict W' ψ₂) ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat (hΔ.and_right h)).symm)⟩
        | @orIL ψ₁ ψ₂ h =>
            exact ⟨ih ⟨0, by simp⟩ ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat (hΔ.or_left h))) ≫
              Functor.whiskerLeft W'.ι.op (semOrInl ψ₁ ψ₂) ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat h).symm)⟩
        | @orIR ψ₁ ψ₂ h =>
            exact ⟨ih ⟨0, by simp⟩ ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat (hΔ.or_right h))) ≫
              Functor.whiskerLeft W'.ι.op (semOrInr ψ₁ ψ₂) ≫
              eqToHom (congrArg (semRestrict W') (F.natOp_flat h).symm)⟩
        | @orE ψ₁ ψ₂ p h =>
            have h₀ := ih ⟨0, by simp⟩ ≫ eqToHom (congrArg (semRestrict W') (F.natOp_flat h))
            have hctx₁ : ([F.flat ψ₁] ++ P).map F.natOp = ψ₁ :: P.map F.natOp := by
              simp [F.natOp_flat (hΔ.or_left h)]
            have hctx₂ : ([F.flat ψ₂] ++ P).map F.natOp = ψ₂ :: P.map F.natOp := by
              simp [F.natOp_flat (hΔ.or_right h)]
            have h₁ := tensorAssocMid (semListRestrict W' L) (semListRestrict W' (P.map F.natOp))
                (semRestrict W' ψ₁) ≫
              lift (fst _ _) (snd _ _ ≫ eqToHom (congrArg (semListRestrict W') hctx₁.symm)) ≫
              ih ⟨1, by simp⟩
            have h₂ := tensorAssocMid (semListRestrict W' L) (semListRestrict W' (P.map F.natOp))
                (semRestrict W' ψ₂) ≫
              lift (fst _ _) (snd _ _ ≫ eqToHom (congrArg (semListRestrict W') hctx₂.symm)) ≫
              ih ⟨2, by simp⟩
            exact ⟨semRestrictOrElim hUp (F.natOp p) h₀ h₁ h₂⟩
        | bot p h =>
            exact ⟨ih ⟨0, by simp⟩ ≫ eqToHom (congrArg (semRestrict W') (F.natOp_flat h)) ≫
              Functor.whiskerLeft W'.ι.op (semBotToSemObj (F.natOp p))⟩
      · exact ⟨fst _ _ ≫ semListMemProj W' hγL ≫
          eqToHom (congrArg (semRestrict W') (F.natOp_flat (hL γ hγL)).symm)⟩

/-- Ordered list-context inductive natural transformation construction: if `Δ` is
subformula-closed, contains every `γ ∈ L`, `F : FlatteningData Δ` is base-disjoint from `B`, and
`P ⊢_{B'} p` in `B' = B ∪ (baseN F ∪ {⟨[], F.flat γ⟩ | γ ∈ L})`, produces a natural transformation
$\llbracket L \rrbracket^{\mathcal{W}_{\mathcal{B}}} \times
\llbracket P^\natural \rrbracket^{\mathcal{W}_{\mathcal{B}}} \to
\llbracket p^\natural \rrbracket^{\mathcal{W}_{\mathcal{B}}}$. -/
noncomputable def algSoundIndList {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B : Base A} (hdisj : IsBaseDisjointFlattening F B)
    (L : List (IntFormula A)) (hL : ∀ γ ∈ L, γ ∈ Δ) {P : List A} {p : A}
    (d : BaseDeriv (B ∪ (baseN F ∪ {R | ∃ γ ∈ L, R = ⟨[], F.flat γ⟩})) P p) :
    semListRestrict (extWorldProp B) L ⊗ semListRestrict (extWorldProp B) (P.map F.natOp) ⟶
      semRestrict (extWorldProp B) (F.natOp p) :=
  (exists_algSoundIndList hΔ F hdisj L hL d).some

/-- Finite-set context inductive natural transformation construction: given a derivation
`P ⊢_{B ∪ baseNWith F Γ₀} p` under `IsBaseDisjointFlattening F B`, constructs a natural
transformation $\llbracket \Gamma_0 \rrbracket^{\mathcal{W}_{\mathcal{B}}} \times
\llbracket P^\natural \rrbracket^{\mathcal{W}_{\mathcal{B}}} \to
\llbracket p^\natural \rrbracket^{\mathcal{W}_{\mathcal{B}}}$. -/
noncomputable def algSoundInd {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B : Base A} (hdisj : IsBaseDisjointFlattening F B)
    {Γ₀ : Finset (IntFormula A)} (hΓ : Γ₀ ⊆ Δ) {P : List A} {p : A}
    (d : BaseDeriv (B ∪ baseNWith F Γ₀) P p) :
    semSetRestrict (extWorldProp B) (↑Γ₀ : Set (IntFormula A)) ⊗
        semListRestrict (extWorldProp B) (P.map F.natOp) ⟶
      semRestrict (extWorldProp B) (F.natOp p) := by
  classical
  have hbase : B ∪ baseNWith F Γ₀ =
      B ∪ (baseN F ∪ {R | ∃ γ ∈ Γ₀.toList, R = ⟨[], F.flat γ⟩}) := by
    change B ∪ (baseN F ∪ {R | ∃ γ ∈ Γ₀, R = ⟨[], F.flat γ⟩}) = _
    simp only [Finset.mem_toList]
  exact lift (fst _ _ ≫ Functor.whiskerLeft (extWorldProp B).ι.op
        (semSetToSemList fun _ h ↦ Finset.mem_toList.mp h)) (snd _ _) ≫
    algSoundIndList hΔ F hdisj Γ₀.toList (fun _ h ↦ hΓ (Finset.mem_toList.mp h)) (hbase ▸ d)

/-- Counterexample showing `IsBaseDisjointFlattening F B` cannot be omitted when `F` is fixed:
if `(.var 0).and (.var 1) ∈ Δ` is flattened to `2 ∈ baseAtoms B` with `B = {⟨[], 2⟩}`, then
`[] ⊢_{B'} 2` holds in `B' = B ∪ baseNWith F ∅`, yet no natural transformation exists into
`semRestrict (extWorldProp B) (F.natOp 2)`. -/
theorem not_algSoundInd_without_disjoint :
    ∃ (Δ : Finset (IntFormula ℕ)) (_ : IsSubformulaClosed Δ) (F : FlatteningData Δ) (B : Base ℕ),
      Nonempty (BaseDeriv (B ∪ baseNWith F ∅) [] 2) ∧
        IsEmpty (semListRestrict (extWorldProp B) [] ⊗
            semListRestrict (extWorldProp B) (([] : List ℕ).map F.natOp) ⟶
          semRestrict (extWorldProp B) (F.natOp 2)) := by
  let φ : IntFormula ℕ := (IntFormula.var 0).and (.var 1)
  let Δ : Finset (IntFormula ℕ) := {.var 0, .var 1, φ}
  have hΔ : IsSubformulaClosed Δ := by
    intro χ ψ hψ him
    simp only [Δ, φ, Finset.mem_insert, Finset.mem_singleton] at hψ ⊢
    rcases hψ with rfl | rfl | rfl
    · cases him
    · cases him
    · simp only [IntFormula.immediateSubformula_and] at him
      rcases him with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  let F : FlatteningData Δ :=
    { flat := fun δ ↦ match δ with | .var p => p | _ => 2
      flat_var := fun _ ↦ rfl
      flat_not_mem_varSet := by
        intro δ _ hna ψ hψ
        cases δ with
        | var p => exact absurd rfl (hna p)
        | bot | and _ _ | or _ _ | imp _ _ =>
          simp only [Δ, φ, Finset.mem_insert, Finset.mem_singleton] at hψ
          rcases hψ with rfl | rfl | rfl <;> simp
      flat_injOn := by
        intro δ₁ ⟨h₁m, h₁na⟩ δ₂ ⟨h₂m, h₂na⟩ _
        simp only [Δ, φ, Finset.mem_insert, Finset.mem_singleton] at h₁m h₂m
        rcases h₁m with rfl | rfl | rfl
        · exact absurd rfl (h₁na 0)
        · exact absurd rfl (h₁na 1)
        · rcases h₂m with rfl | rfl | rfl
          · exact absurd rfl (h₂na 0)
          · exact absurd rfl (h₂na 1)
          · rfl }
  let B : Base ℕ := {⟨[], 2⟩}
  have honly : ∀ {P : List ℕ} {r : ℕ}, BaseDeriv B P r → P = [] → r = 2 := by
    intro P r d hP
    cases d with
    | var v => subst hP; cases v
    | app R hR _ => have hRe : R = ⟨[], 2⟩ := hR; rw [hRe]
  have hnat2 : F.natOp 2 = φ := F.natOp_flat (δ := φ) (by simp [Δ, φ])
  refine ⟨Δ, hΔ, F, B, ⟨.app0 ⟨[], 2⟩ (Or.inl rfl) rfl⟩, ⟨fun η ↦ ?_⟩⟩
  let W₀ : (ExtWorldCat B)ᵒᵖ := op ⟨⟨B, []⟩, Set.Subset.rfl⟩
  have hsec := η.app W₀ (PUnit.unit, PUnit.unit)
  rw [hnat2] at hsec
  exact absurd (honly hsec.1 rfl) (by decide)

end AlgSoundInd

/-! ### Lemma `\label{lem:alg-sound}` — Algebraic Soundness (`sn-cpts.tex`, L1029–1044) -/

section AlgebraicSoundness

variable {A : Type u}

/-- Algebraic soundness in ordered list-context form: if `(baseAtoms B)ᶜ` is infinite and
`{ψ | ψ ∈ L} ⊩_B φ`, then `CatBValidList B L φ` holds. -/
theorem catBValidList_of_bConseq {B : Base A} (hB : (baseAtoms B)ᶜ.Infinite)
    {L : List (IntFormula A)} {φ : IntFormula A}
    (hconseq : BConseq B {ψ | ψ ∈ L} φ) : CatBValidList B L φ := by
  classical
  let Δ := subformulaClosure L φ
  have hΔ : IsSubformulaClosed Δ := isSubformulaClosed_subformulaClosure L φ
  have hφΔ : φ ∈ Δ := mem_subformulaClosure_self L φ
  have hLΔ : ∀ γ ∈ L, γ ∈ Δ := fun _ hγ ↦ mem_subformulaClosure_of_mem hγ
  obtain ⟨F, hdisj⟩ := exists_flatteningData_disjoint hB Δ
  let B' : Base A := B ∪ (baseN F ∪ {R | ∃ γ ∈ L, R = ⟨[], F.flat γ⟩})
  have hNB' : baseN F ⊆ B' := fun _ h ↦ Or.inr (Or.inl h)
  have hLvalid : ∀ γ ∈ L, BValid B' γ := fun γ hγ ↦
    (bValid_iff_bValid_flat_of_baseN_subset hΔ F (hLΔ γ hγ) hNB').mpr
      ⟨.app0 ⟨[], F.flat γ⟩ (Or.inr (Or.inr ⟨γ, hγ, rfl⟩)) rfl⟩
  obtain ⟨d⟩ : BaseProvable B' [] (F.flat φ) :=
    (bValid_iff_bValid_flat_of_baseN_subset hΔ F hφΔ hNB').mp
      (hconseq B' Set.subset_union_left hLvalid)
  let unitHom : semListRestrict (extWorldProp B) L ⟶ semListRestrict (extWorldProp B) [] :=
    { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }
  exact ⟨lift (𝟙 _) unitHom ≫ algSoundIndList hΔ F hdisj L hLΔ d ≫
    eqToHom (congrArg (semRestrict (extWorldProp B)) (F.natOp_flat hφΔ))⟩

/-- Algebraic soundness: if `(baseAtoms B)ᶜ` is infinite and `Γ` is finite, then `BConseq B Γ φ`
implies `CatBValid B Γ φ`. -/
theorem catBValid_of_bConseq {B : Base A} (hB : (baseAtoms B)ᶜ.Infinite)
    {Γ : Set (IntFormula A)} (hΓ : Γ.Finite) {φ : IntFormula A}
    (hconseq : BConseq B Γ φ) : CatBValid B Γ φ := by
  classical
  let L := hΓ.toFinset.toList
  have hset : {ψ | ψ ∈ L} = Γ := by ext ψ; simp [L]
  rw [← hset] at hconseq ⊢
  exact catBValidList_iff_catBValid.mp (catBValidList_of_bConseq hB hconseq)

/-- Algebraic soundness for bases using finitely many atoms over an infinite atom carrier. -/
theorem catBValid_of_bConseq_of_finite [Infinite A] {B : Base A} (hB : (baseAtoms B).Finite)
    {Γ : Set (IntFormula A)} (hΓ : Γ.Finite) {φ : IntFormula A}
    (hconseq : BConseq B Γ φ) : CatBValid B Γ φ :=
  catBValid_of_bConseq hB.infinite_compl hΓ hconseq

/-- Global algebraic soundness in list-context form (`B = ∅`). -/
theorem catValidList_of_valid [Infinite A] {L : List (IntFormula A)} {φ : IntFormula A}
    (hvalid : Valid {ψ | ψ ∈ L} φ) : CatValidList L φ := by
  have hB : (baseAtoms (∅ : Base A))ᶜ.Infinite := by
    rw [baseAtoms_empty]; exact Set.finite_empty.infinite_compl
  exact catValidList_iff_catValid.mpr <| catValid_iff_catBValid_empty.mpr <|
    catBValidList_iff_catBValid.mp <|
      catBValidList_of_bConseq hB (valid_iff_bConseq_empty.mp hvalid)

/-- Global algebraic soundness (`B = ∅`) for finite hypothesis sets `Γ`. -/
theorem catValid_of_valid [Infinite A] {Γ : Set (IntFormula A)} (hΓ : Γ.Finite)
    {φ : IntFormula A} (hvalid : Valid Γ φ) : CatValid Γ φ := by
  have hB : (baseAtoms (∅ : Base A))ᶜ.Infinite := by
    rw [baseAtoms_empty]; exact Set.finite_empty.infinite_compl
  exact catValid_iff_catBValid_empty.mpr
    (catBValid_of_bConseq hB hΓ (valid_iff_bConseq_empty.mp hvalid))

end AlgebraicSoundness

/-! ### Lemma `\label{lem:alg-complete}` — Algebraic Completeness (`sn-cpts.tex`, L1054–1109) -/

section AlgebraicCompleteness

variable {A : Type u}

/-- Unconditional atomic base case of algebraic completeness: evaluating a natural transformation
$\llbracket P \rrbracket^{\mathcal{W}_{\mathcal{B}}} \to
\llbracket p \rrbracket^{\mathcal{W}_{\mathcal{B}}}$ at `(B, P)` on the identity context yields
`P ⊢_B p`. -/
theorem baseProvable_of_catBValidList_atoms {B : Base A} {P : List A} {p : A}
    (h : CatBValidList B (P.map IntFormula.var) (.var p)) : BaseProvable B P p :=
  let ⟨η⟩ := h; ⟨η.app (op ⟨⟨B, P⟩, Set.Subset.rfl⟩) (semAtomListVars B P fun v ↦ v)⟩

/-- Unconditional atomic consequence clause of algebraic completeness. -/
theorem bConseq_of_catBValidList_atoms {B : Base A} {P : List A} {p : A}
    (h : CatBValidList B (P.map IntFormula.var) (.var p)) :
    BConseq B {ψ | ψ ∈ P.map IntFormula.var} (.var p) := by
  obtain ⟨d⟩ := baseProvable_of_catBValidList_atoms h
  exact fun _ hBC hC ↦ ⟨(d.mono hBC).subst fun v ↦ (hC _ (List.mem_map_of_mem v.toMem)).some⟩

/-- Unconditional empty-context atomic evaluation: `CatBValid B ∅ (.var p)` implies
`BValid B (.var p)`. -/
theorem bValid_of_catBValid_empty_var {B : Base A} {p : A}
    (h : CatBValid B ∅ (.var p)) : BValid B (.var p) :=
  let ⟨η⟩ := h; ⟨η.app (op ⟨⟨B, []⟩, Set.Subset.rfl⟩) nofun⟩

/-- Unconditional empty-context falsum evaluation: `CatBValid B ∅ .bot` implies
`BValid B .bot`. -/
theorem bValid_of_catBValid_empty_bot {B : Base A}
    (h : CatBValid B ∅ .bot) : BValid B .bot :=
  let ⟨η⟩ := h; fun p ↦ ⟨η.app (op ⟨⟨B, []⟩, Set.Subset.rfl⟩) nofun p⟩

/-- Structural conjunction right-rule for `CatBValid`. -/
theorem catBValid_and_iff {B : Base A} {Γ : Set (IntFormula A)} {φ₁ φ₂ : IntFormula A} :
    CatBValid B Γ (φ₁.and φ₂) ↔ CatBValid B Γ φ₁ ∧ CatBValid B Γ φ₂ :=
  ⟨fun ⟨η⟩ ↦ ⟨⟨η ≫ fst (semRestrict (extWorldProp B) φ₁) (semRestrict (extWorldProp B) φ₂)⟩,
    ⟨η ≫ snd (semRestrict (extWorldProp B) φ₁) (semRestrict (extWorldProp B) φ₂)⟩⟩,
   fun ⟨⟨η₁⟩, ⟨η₂⟩⟩ ↦ ⟨lift η₁ η₂⟩⟩

/-- Structural conjunction left-rule for `CatBValidList`. -/
theorem catBValidList_and_left_iff {B : Base A} {L : List (IntFormula A)}
    {φ₁ φ₂ φ : IntFormula A} :
    CatBValidList B ((φ₁.and φ₂) :: L) φ ↔ CatBValidList B (φ₁ :: φ₂ :: L) φ :=
  ⟨fun ⟨η⟩ ↦ ⟨(α_ (semRestrict (extWorldProp B) φ₁) (semRestrict (extWorldProp B) φ₂)
      (semListRestrict (extWorldProp B) L)).inv ≫ η⟩,
   fun ⟨η⟩ ↦ ⟨(α_ (semRestrict (extWorldProp B) φ₁) (semRestrict (extWorldProp B) φ₂)
      (semListRestrict (extWorldProp B) L)).hom ≫ η⟩⟩

/-- Structural implication right-rule for `CatBValidList`. -/
theorem catBValidList_imp_right_iff {B : Base A} {L : List (IntFormula A)}
    {φ₁ φ₂ : IntFormula A} :
    CatBValidList B L (φ₁.imp φ₂) ↔ CatBValidList B (φ₁ :: L) φ₂ := by
  have hUp := isUpwardClosedWorldProp_extWorldProp B
  refine ⟨fun ⟨η⟩ ↦ ⟨(β_ (semRestrict (extWorldProp B) φ₁)
      (semListRestrict (extWorldProp B) L)).hom ≫
      (restrictCurryEquiv hUp (semListRestrict (extWorldProp B) L)
        (semObj φ₁) (semObj φ₂)).symm η⟩,
    fun ⟨η⟩ ↦ ⟨restrictCurryEquiv hUp (semListRestrict (extWorldProp B) L)
      (semObj φ₁) (semObj φ₂)
      ((β_ (semListRestrict (extWorldProp B) L) (semRestrict (extWorldProp B) φ₁)).hom ≫ η)⟩⟩

/-- Structural disjunction right-rule for `CatBValid`. -/
theorem catBValid_or_right_iff {B : Base A} {Γ : Set (IntFormula A)} {φ₁ φ₂ : IntFormula A} :
    CatBValid B Γ (φ₁.or φ₂) ↔
      ∀ p : A, CatBValid B Γ ((φ₁.imp (.var p)).imp ((φ₂.imp (.var p)).imp (.var p))) := by
  let K : A → ((BaseCtx A)ᵒᵖ ⥤ Type u) := fun p ↦
    semObj ((φ₁.imp (.var p)).imp ((φ₂.imp (.var p)).imp (.var p)))
  refine ⟨fun ⟨η⟩ p ↦ ⟨η ≫ restrictForallAtomsProj (extWorldProp B) K p⟩, fun h ↦ ?_⟩
  classical
  exact ⟨restrictForallAtomsLift (extWorldProp B) (K := K) fun p ↦ (h p).some⟩

private def ruleApp1_0 {B₁ : Base A} {q r : A} (hR : ⟨[([], q)], r⟩ ∈ B₁)
    {H : (ExtWorldCat B₁)ᵒᵖ ⥤ Type u} (η : H ⟶ semRestrict (extWorldProp B₁) (.var q)) :
    H ⟶ semRestrict (extWorldProp B₁) (.var r) :=
  semRuleApp hR fun | ⟨0, _⟩ => fst _ _ ≫ η

private def ruleApp2_0 {B₁ : Base A} {q₁ q₂ r : A} (hR : ⟨[([], q₁), ([], q₂)], r⟩ ∈ B₁)
    {H : (ExtWorldCat B₁)ᵒᵖ ⥤ Type u}
    (η₁ : H ⟶ semRestrict (extWorldProp B₁) (.var q₁))
    (η₂ : H ⟶ semRestrict (extWorldProp B₁) (.var q₂)) :
    H ⟶ semRestrict (extWorldProp B₁) (.var r) :=
  semRuleApp hR fun | ⟨0, _⟩ => fst _ _ ≫ η₁ | ⟨1, _⟩ => fst _ _ ≫ η₂

private def ruleApp1_1 {B₁ : Base A} {a q r : A} (hR : ⟨[([a], q)], r⟩ ∈ B₁)
    {H : (ExtWorldCat B₁)ᵒᵖ ⥤ Type u}
    (η : H ⊗ semRestrict (extWorldProp B₁) (.var a) ⟶ semRestrict (extWorldProp B₁) (.var q)) :
    H ⟶ semRestrict (extWorldProp B₁) (.var r) :=
  semRuleApp hR fun
    | ⟨0, _⟩ => lift (fst _ _) (snd _ _ ≫
        fst (semRestrict (extWorldProp B₁) (.var a)) (semListRestrict (extWorldProp B₁) [])) ≫ η

private def ruleApp3_orE {B₁ : Base A} {q₀ a₁ a₂ p : A}
    (hR : ⟨[([], q₀), ([a₁], p), ([a₂], p)], p⟩ ∈ B₁) {H : (ExtWorldCat B₁)ᵒᵖ ⥤ Type u}
    (η₀ : H ⟶ semRestrict (extWorldProp B₁) (.var q₀))
    (η₁ : H ⊗ semRestrict (extWorldProp B₁) (.var a₁) ⟶ semRestrict (extWorldProp B₁) (.var p))
    (η₂ : H ⊗ semRestrict (extWorldProp B₁) (.var a₂) ⟶ semRestrict (extWorldProp B₁) (.var p)) :
    H ⟶ semRestrict (extWorldProp B₁) (.var p) :=
  semRuleApp hR fun
    | ⟨0, _⟩ => fst _ _ ≫ η₀
    | ⟨1, _⟩ => lift (fst _ _) (snd _ _ ≫
        fst (semRestrict (extWorldProp B₁) (.var a₁)) (semListRestrict (extWorldProp B₁) [])) ≫ η₁
    | ⟨2, _⟩ => lift (fst _ _) (snd _ _ ≫
        fst (semRestrict (extWorldProp B₁) (.var a₂)) (semListRestrict (extWorldProp B₁) [])) ≫ η₂

private def flatSemPair {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B₁ : Base A} (hNB₁ : baseN F ⊆ B₁) :
    ∀ (δ : IntFormula A), δ ∈ Δ →
      (semRestrict (extWorldProp B₁) (.var (F.flat δ)) ⟶ semRestrict (extWorldProp B₁) δ) ×
        (semRestrict (extWorldProp B₁) δ ⟶ semRestrict (extWorldProp B₁) (.var (F.flat δ)))
  | .var p, _ => (eqToHom (by rw [F.flat_var p]), eqToHom (by rw [F.flat_var p]))
  | .bot, hδ =>
      (restrictForallAtomsLift (extWorldProp B₁) fun p ↦ ruleApp1_0 (hNB₁ (.bot p hδ)) (𝟙 _),
       restrictForallAtomsProj (extWorldProp B₁) semAtom (F.flat .bot))
  | .and ψ₁ ψ₂, hδ =>
      let W₁ := extWorldProp B₁
      let p₁ := flatSemPair hΔ F hNB₁ ψ₁ (hΔ.and_left hδ)
      let p₂ := flatSemPair hΔ F hNB₁ ψ₂ (hΔ.and_right hδ)
      (lift (ruleApp1_0 (hNB₁ (.andEL hδ)) (𝟙 _) ≫ p₁.1)
        (ruleApp1_0 (hNB₁ (.andER hδ)) (𝟙 _) ≫ p₂.1),
       ruleApp2_0 (hNB₁ (.andI hδ)) (fst (semRestrict W₁ ψ₁) (semRestrict W₁ ψ₂) ≫ p₁.2)
        (snd (semRestrict W₁ ψ₁) (semRestrict W₁ ψ₂) ≫ p₂.2))
  | .imp ψ₁ ψ₂, hδ =>
      let W₁ := extWorldProp B₁
      let hUp := isUpwardClosedWorldProp_extWorldProp B₁
      let p₁ := flatSemPair hΔ F hNB₁ ψ₁ (hΔ.imp_left hδ)
      let p₂ := flatSemPair hΔ F hNB₁ ψ₂ (hΔ.imp_right hδ)
      let ev := (restrictCurryEquiv hUp (semRestrict W₁ (ψ₁.imp ψ₂))
        (semObj ψ₁) (semObj ψ₂)).symm (𝟙 _)
      (restrictCurryEquiv hUp (semRestrict W₁ (.var (F.flat (ψ₁.imp ψ₂)))) (semObj ψ₁) (semObj ψ₂)
        (ruleApp2_0 (hNB₁ (.impE hδ)) (fst _ _) (snd _ _ ≫ p₁.2) ≫ p₂.1),
       ruleApp1_1 (hNB₁ (.impI hδ)) (lift (fst _ _) (snd _ _ ≫ p₁.1) ≫ ev ≫ p₂.2))
  | .or ψ₁ ψ₂, hδ =>
      let W₁ := extWorldProp B₁
      let hUp := isUpwardClosedWorldProp_extWorldProp B₁
      let p₁ := flatSemPair hΔ F hNB₁ ψ₁ (hΔ.or_left hδ)
      let p₂ := flatSemPair hΔ F hNB₁ ψ₂ (hΔ.or_right hδ)
      let q := F.flat (ψ₁.or ψ₂)
      let toSem : semRestrict W₁ (.var q) ⟶ semRestrict W₁ (ψ₁.or ψ₂) :=
        restrictForallAtomsLift W₁ fun p ↦
          let E₁ := semRestrict W₁ (ψ₁.imp (.var p))
          let E₂ := semRestrict W₁ (ψ₂.imp (.var p))
          let ev₁ := (restrictCurryEquiv hUp E₁ (semObj ψ₁) (semAtom p)).symm (𝟙 _)
          let ev₂ := (restrictCurryEquiv hUp E₂ (semObj ψ₂) (semAtom p)).symm (𝟙 _)
          let body : (semRestrict W₁ (.var q) ⊗ E₁) ⊗ E₂ ⟶ semRestrict W₁ (.var p) :=
            ruleApp3_orE (hNB₁ (.orE p hδ)) (fst _ _ ≫ fst _ _)
              (lift (fst _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _ ≫ p₁.1) ≫ ev₁)
              (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ p₂.1) ≫ ev₂)
          restrictCurryEquiv hUp (semRestrict W₁ (.var q)) (semObj (ψ₁.imp (.var p)))
            (semObj ((ψ₂.imp (.var p)).imp (.var p)))
            (restrictCurryEquiv hUp (semRestrict W₁ (.var q) ⊗ E₁)
              (semObj (ψ₂.imp (.var p))) (semAtom p) body)
      let toFlat : semRestrict W₁ (ψ₁.or ψ₂) ⟶ semRestrict W₁ (.var q) :=
        semRestrictOrElimVar hUp q (𝟙 _)
          (snd _ _ ≫ p₁.2 ≫ ruleApp1_0 (hNB₁ (.orIL hδ)) (𝟙 _))
          (snd _ _ ≫ p₂.2 ≫ ruleApp1_0 (hNB₁ (.orIR hδ)) (𝟙 _))
      (toSem, toFlat)

private def flatListToSemList {Δ : Finset (IntFormula A)} (hΔ : IsSubformulaClosed Δ)
    (F : FlatteningData Δ) {B₁ : Base A} (hNB₁ : baseN F ⊆ B₁) :
    ∀ (L : List (IntFormula A)), (∀ γ ∈ L, γ ∈ Δ) →
      (restrictPresheaf (extWorldProp B₁) (semAtomList (L.map F.flat)) ⟶
        semListRestrict (extWorldProp B₁) L)
  | [], _ => 𝟙 _
  | γ :: L', hL =>
      let W₁ := extWorldProp B₁
      lift (fst (semRestrict W₁ (.var (F.flat γ)))
            (restrictPresheaf W₁ (semAtomList (L'.map F.flat))) ≫
            (flatSemPair hΔ F hNB₁ γ (hL γ List.mem_cons_self)).1)
        (snd (semRestrict W₁ (.var (F.flat γ)))
          (restrictPresheaf W₁ (semAtomList (L'.map F.flat))) ≫
          flatListToSemList hΔ F hNB₁ L' fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem γ hψ))

private def addEmptyRules (C : Base A) : List A → Base A
  | [] => C | a :: Q => insert ⟨[], a⟩ (addEmptyRules C Q)

private lemma subset_addEmptyRules (C : Base A) : ∀ (Q : List A), C ⊆ addEmptyRules C Q
  | [] => Set.Subset.rfl | _ :: Q => (subset_addEmptyRules C Q).trans (Set.subset_insert _ _)

private lemma baseProvable_mem_addEmptyRules (C : Base A) :
    ∀ {Q : List A} {a : A}, a ∈ Q → BaseProvable (addEmptyRules C Q) [] a
  | _ :: _, _, List.Mem.head _ => ⟨.app0 ⟨[], _⟩ (Set.mem_insert _ _) rfl⟩
  | _ :: _, _, List.Mem.tail _ h =>
      (baseProvable_mem_addEmptyRules C h).mono (Set.subset_insert _ _)

private lemma baseProvable_of_addEmptyRules {C : Base A} :
    ∀ (Q : List A) {P : List A} {q : A},
      BaseProvable (addEmptyRules C Q) P q → BaseProvable C (P ++ Q) q
  | [], _, _, ⟨d⟩ => ⟨List.append_nil _ ▸ d⟩
  | a :: Q, P, _, ⟨d⟩ => by
      classical
      exact baseProvable_of_addEmptyRules Q ⟨d.ofInsertEmptyRule⟩ |>.elim fun d' ↦
        ⟨List.append_assoc P [a] Q ▸ d'⟩

/-- Soundness of atomic derivations in `B ∪ baseN F` under a base-disjoint flattening `F`:
any derivation `BaseDeriv (B ∪ baseN F) P p` validates `F.natOp p` in every extension `C ⊇ B`
that validates `F.natOp a` for all `a ∈ P`. -/
theorem bValid_of_baseDeriv_union_baseN {Δ : Finset (IntFormula A)}
    (hΔ : IsSubformulaClosed Δ) (F : FlatteningData Δ) {B : Base A}
    (hdisj : IsBaseDisjointFlattening F B) :
    ∀ {P : List A} {p : A}, BaseDeriv (B ∪ baseN F) P p →
      ∀ {C : Base A}, B ⊆ C → (∀ a ∈ P, BValid C (F.natOp a)) → BValid C (F.natOp p)
  | _, _, .var v, _, _, hP => hP _ v.toMem
  | P, _, .app R hR d, C, hBC, hP => by
      classical
      have ih : ∀ (i : Fin R.premises.length) {D : Base A}, B ⊆ D →
          (∀ a ∈ (R.premises[i]).1 ++ P, BValid D (F.natOp a)) →
          BValid D (F.natOp (R.premises[i]).2) :=
        fun i {_} hBD hDP ↦ bValid_of_baseDeriv_union_baseN hΔ F hdisj (d i) hBD hDP
      rcases hR with hRB | hRN
      · have hr : F.natOp R.conclusion = .var R.conclusion :=
          hdisj.natOp_eq_var ⟨R, hRB, Or.inl rfl⟩
        rw [hr, bValid_var]
        refine BaseProvable.app (hBC hRB) fun pq hpq ↦ ?_
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hpq
        let idx : Fin R.premises.length := ⟨i, hi⟩
        have hmem : (pq.1, pq.2) ∈ R.premises := pq.eta.symm ▸ hpq
        have hq : F.natOp pq.2 = .var pq.2 :=
          hdisj.natOp_eq_var ⟨R, hRB, Or.inr ⟨(pq.1, pq.2), hmem, Or.inr rfl⟩⟩
        let D := addEmptyRules C pq.1
        have hCD : C ⊆ D := subset_addEmptyRules C pq.1
        have hDctx : ∀ a ∈ (R.premises[idx]).1 ++ P, BValid D (F.natOp a) := by
          rw [show R.premises[idx] = pq from heq]
          intro a ha
          rcases List.mem_append.mp ha with haQ | haP
          · rw [hdisj.natOp_eq_var ⟨R, hRB, Or.inr ⟨(pq.1, pq.2), hmem, Or.inl haQ⟩⟩, bValid_var]
            exact baseProvable_mem_addEmptyRules C haQ
          · exact (hP a haP).mono hCD
        have hDq : BValid D (F.natOp pq.2) := by
          simpa [idx, heq] using ih idx (hBC.trans hCD) hDctx
        rw [hq, bValid_var] at hDq
        have hCp := baseProvable_of_addEmptyRules pq.1 hDq
        rw [List.nil_append] at hCp
        exact BaseProvable.weaken (by simp) hCp
      · cases hRN with
        | @impI ψ₁ ψ₂ h =>
            rw [F.natOp_flat h]; intro D hCD hDψ₁
            have h₁ := ih ⟨0, by simp⟩ (hBC.trans hCD) fun a ha ↦
              (List.mem_cons.mp ha).elim
                (fun heq ↦ by simpa [heq, F.natOp_flat (hΔ.imp_left h)] using hDψ₁)
                (fun haP ↦ (hP a haP).mono hCD)
            simpa [F.natOp_flat (hΔ.imp_right h)] using h₁
        | @impE ψ₁ ψ₂ h =>
            have h₀ : BValid C (ψ₁.imp ψ₂) := by
              simpa [F.natOp_flat h] using ih ⟨0, by simp⟩ hBC hP
            have h₁ : BValid C ψ₁ := by
              simpa [F.natOp_flat (hΔ.imp_left h)] using ih ⟨1, by simp⟩ hBC hP
            simpa [F.natOp_flat (hΔ.imp_right h)] using h₀ C Set.Subset.rfl h₁
        | @andI ψ₁ ψ₂ h =>
            rw [F.natOp_flat h]
            exact ⟨by simpa [F.natOp_flat (hΔ.and_left h)] using ih ⟨0, by simp⟩ hBC hP,
              by simpa [F.natOp_flat (hΔ.and_right h)] using ih ⟨1, by simp⟩ hBC hP⟩
        | @andEL ψ₁ ψ₂ h =>
            have h₀ : BValid C (ψ₁.and ψ₂) := by
              simpa [F.natOp_flat h] using ih ⟨0, by simp⟩ hBC hP
            simpa [F.natOp_flat (hΔ.and_left h)] using h₀.1
        | @andER ψ₁ ψ₂ h =>
            have h₀ : BValid C (ψ₁.and ψ₂) := by
              simpa [F.natOp_flat h] using ih ⟨0, by simp⟩ hBC hP
            simpa [F.natOp_flat (hΔ.and_right h)] using h₀.2
        | @orIL ψ₁ ψ₂ h =>
            have h₀ : BValid C ψ₁ := by
              simpa [F.natOp_flat (hΔ.or_left h)] using ih ⟨0, by simp⟩ hBC hP
            rw [F.natOp_flat h]; exact fun _ D hCD k₁ _ ↦ k₁ D Set.Subset.rfl (h₀.mono hCD)
        | @orIR ψ₁ ψ₂ h =>
            have h₀ : BValid C ψ₂ := by
              simpa [F.natOp_flat (hΔ.or_right h)] using ih ⟨0, by simp⟩ hBC hP
            rw [F.natOp_flat h]; exact fun _ D hCD _ k₂ ↦ k₂ D Set.Subset.rfl (h₀.mono hCD)
        | @orE ψ₁ ψ₂ p h =>
            have h₀ : BValid C (ψ₁.or ψ₂) := by
              simpa [F.natOp_flat h] using ih ⟨0, by simp⟩ hBC hP
            refine bValid_of_orE h₀
              (fun D hCD hD₁ ↦ ih ⟨1, by simp⟩ (hBC.trans hCD) fun a ha ↦ ?_)
              (fun D hCD hD₂ ↦ ih ⟨2, by simp⟩ (hBC.trans hCD) fun a ha ↦ ?_)
            · exact (List.mem_cons.mp ha).elim
                (fun heq ↦ by simpa [heq, F.natOp_flat (hΔ.or_left h)] using hD₁)
                (fun haP ↦ (hP a haP).mono hCD)
            · exact (List.mem_cons.mp ha).elim
                (fun heq ↦ by simpa [heq, F.natOp_flat (hΔ.or_right h)] using hD₂)
                (fun haP ↦ (hP a haP).mono hCD)
        | bot p h =>
            have h₀ : BValid C .bot := by simpa [F.natOp_flat h] using ih ⟨0, by simp⟩ hBC hP
            exact bValid_of_bValid_bot h₀ (F.natOp p)

/-- Algebraic completeness in ordered list-context form: if `(baseAtoms B)ᶜ` is infinite and
`CatBValidList B L φ` holds, then `{ψ | ψ ∈ L} ⊩_B φ` holds across all extensions `C ⊇ B`. -/
theorem bConseq_of_catBValidList {B : Base A} (hB : (baseAtoms B)ᶜ.Infinite)
    {L : List (IntFormula A)} {φ : IntFormula A}
    (hcat : CatBValidList B L φ) : BConseq B {ψ | ψ ∈ L} φ := by
  classical
  rcases hcat with ⟨η⟩
  let Δ := subformulaClosure L φ
  have hΔ : IsSubformulaClosed Δ := isSubformulaClosed_subformulaClosure L φ
  have hφΔ : φ ∈ Δ := mem_subformulaClosure_self L φ
  have hLΔ : ∀ γ ∈ L, γ ∈ Δ := fun _ hγ ↦ mem_subformulaClosure_of_mem hγ
  obtain ⟨F, hdisj⟩ := exists_flatteningData_disjoint hB Δ
  let B₁ : Base A := B ∪ baseN F
  have hNB₁ : baseN F ⊆ B₁ := Set.subset_union_right
  let η₁ : semListRestrict (extWorldProp B₁) L ⟶ semRestrict (extWorldProp B₁) φ :=
    Functor.whiskerLeft (ObjectProperty.ιOfLE (fun _ hw ↦ Set.subset_union_left.trans hw)).op η
  let θ := flatListToSemList hΔ F hNB₁ L hLΔ ≫ η₁ ≫ (flatSemPair hΔ F hNB₁ φ hφΔ).2
  let d : BaseDeriv B₁ (L.map F.flat) (F.flat φ) :=
    θ.app (op ⟨⟨B₁, L.map F.flat⟩, Set.Subset.rfl⟩)
      (semAtomListVars B₁ (L.map F.flat) fun v ↦ v)
  intro C hBC hC
  have hnatP : ∀ a ∈ L.map F.flat, BValid C (F.natOp a) := fun a ha ↦ by
    obtain ⟨γ, hγL, rfl⟩ := List.mem_map.mp ha
    simpa [F.natOp_flat (hLΔ γ hγL)] using hC γ hγL
  simpa [F.natOp_flat hφΔ] using bValid_of_baseDeriv_union_baseN hΔ F hdisj d hBC hnatP

/-- Algebraic completeness: if `(baseAtoms B)ᶜ` is infinite and `Γ` is finite, then
`CatBValid B Γ φ` implies `BConseq B Γ φ`. -/
theorem bConseq_of_catBValid {B : Base A} (hB : (baseAtoms B)ᶜ.Infinite)
    {Γ : Set (IntFormula A)} (hΓ : Γ.Finite) {φ : IntFormula A}
    (hcat : CatBValid B Γ φ) : BConseq B Γ φ := by
  classical
  let L := hΓ.toFinset.toList
  have hset : {ψ | ψ ∈ L} = Γ := by ext ψ; simp [L]
  exact hset ▸ bConseq_of_catBValidList hB (catBValidList_iff_catBValid.mpr (hset.symm ▸ hcat))

/-- Algebraic completeness for bases using finitely many atoms over an infinite atom carrier. -/
theorem bConseq_of_catBValid_of_finite [Infinite A] {B : Base A} (hB : (baseAtoms B).Finite)
    {Γ : Set (IntFormula A)} (hΓ : Γ.Finite) {φ : IntFormula A}
    (hcat : CatBValid B Γ φ) : BConseq B Γ φ :=
  bConseq_of_catBValid hB.infinite_compl hΓ hcat

/-- Relative equivalence between `BConseq B {ψ | ψ ∈ L} φ` and `CatBValidList B L φ` whenever
`(baseAtoms B)ᶜ` is infinite. -/
theorem bConseq_iff_catBValidList {B : Base A} (hB : (baseAtoms B)ᶜ.Infinite)
    {L : List (IntFormula A)} {φ : IntFormula A} :
    BConseq B {ψ | ψ ∈ L} φ ↔ CatBValidList B L φ :=
  ⟨catBValidList_of_bConseq hB, bConseq_of_catBValidList hB⟩

/-- Relative equivalence between `BConseq B Γ φ` and `CatBValid B Γ φ` for finite `Γ` whenever
`(baseAtoms B)ᶜ` is infinite. -/
theorem bConseq_iff_catBValid {B : Base A} (hB : (baseAtoms B)ᶜ.Infinite)
    {Γ : Set (IntFormula A)} (hΓ : Γ.Finite) {φ : IntFormula A} :
    BConseq B Γ φ ↔ CatBValid B Γ φ :=
  ⟨catBValid_of_bConseq hB hΓ, bConseq_of_catBValid hB hΓ⟩

/-- Counterexample witness pairing with `not_literalBConseq_empty_var_self`: `CatBValid ∅ {var 0}
(var 0)` holds via projection, confirming algebraic completeness requires `BConseq` rather than
`LiteralBConseq`. -/
theorem catBValid_empty_singleton_var_self :
    CatBValid (∅ : Base ℕ) {IntFormula.var 0} (.var 0) :=
  ⟨Functor.whiskerLeft (extWorldProp (∅ : Base ℕ)).ι.op (semSetProj rfl)⟩

end AlgebraicCompleteness

/-! ### Proposition `\label{prop:equiv}` — Equivalence (`sn-cpts.tex`, L1112–1117) -/

section Equivalence

variable {A : Type u}

/-- Global algebraic completeness in list-context form (`B = ∅`): `CatValidList L φ` implies
`Valid {ψ | ψ ∈ L} φ` over an infinite atom carrier. -/
theorem valid_of_catValidList [Infinite A] {L : List (IntFormula A)} {φ : IntFormula A}
    (hcat : CatValidList L φ) : Valid {ψ | ψ ∈ L} φ := by
  have hB : (baseAtoms (∅ : Base A))ᶜ.Infinite := by
    rw [baseAtoms_empty]; exact Set.finite_empty.infinite_compl
  exact valid_iff_bConseq_empty.mpr <| bConseq_of_catBValidList hB <|
    catBValidList_iff_catBValid.mpr <|
      catValid_iff_catBValid_empty.mp (catValidList_iff_catValid.mp hcat)

/-- Global algebraic completeness (`B = ∅`) for finite hypothesis sets `Γ`: `CatValid Γ φ` implies
`Valid Γ φ` over an infinite atom carrier. -/
theorem valid_of_catValid [Infinite A] {Γ : Set (IntFormula A)} (hΓ : Γ.Finite)
    {φ : IntFormula A} (hcat : CatValid Γ φ) : Valid Γ φ := by
  have hB : (baseAtoms (∅ : Base A))ᶜ.Infinite := by
    rw [baseAtoms_empty]; exact Set.finite_empty.infinite_compl
  exact valid_iff_bConseq_empty.mpr
    (bConseq_of_catBValid hB hΓ (catValid_iff_catBValid_empty.mp hcat))

/-- Equivalence in ordered list-context form: over an infinite atom carrier, Sandqvist
base-extension validity `{ψ | ψ ∈ L} ⊩ φ` is equivalent to `CatValidList L φ`. -/
theorem valid_iff_catValidList [Infinite A] {L : List (IntFormula A)} {φ : IntFormula A} :
    Valid {ψ | ψ ∈ L} φ ↔ CatValidList L φ :=
  ⟨catValidList_of_valid, valid_of_catValidList⟩

/-- Equivalence between global Sandqvist base-extension validity `Valid Γ φ` and categorical
base-extension validity `CatValid Γ φ` for finite hypothesis sets `Γ` over an infinite atom
carrier. -/
theorem valid_iff_catValid [Infinite A] {Γ : Set (IntFormula A)} (hΓ : Γ.Finite)
    {φ : IntFormula A} :
    Valid Γ φ ↔ CatValid Γ φ :=
  ⟨catValid_of_valid hΓ, valid_of_catValid hΓ⟩

/-- Non-vacuity witness: intuitionistic distribution of conjunction over disjunction is
categorically valid over `ℕ`. -/
theorem catValid_and_or_distrib :
    CatValid (∅ : Set (IntFormula ℕ))
      (((IntFormula.var 0).and ((IntFormula.var 1).or (.var 2))).imp
        (((IntFormula.var 0).and (.var 1)).or ((IntFormula.var 0).and (.var 2)))) := by
  refine (valid_iff_catValid Set.finite_empty).mp (Valid.of_njProvable ⟨[], nofun, ⟨?_⟩⟩)
  exact .impI (.orE (.andER (.hyp List.mem_cons_self))
    (.orIL (.andI (.andEL (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
      (.hyp List.mem_cons_self)))
    (.orIR (.andI (.andEL (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
      (.hyp List.mem_cons_self))))

/-- Negative non-vacuity witness: excluded middle is not categorically valid over `ℕ`. -/
theorem not_catValid_em :
    ¬ CatValid (∅ : Set (IntFormula ℕ)) ((IntFormula.var 0).or (IntFormula.var 0).neg) :=
  fun h ↦ not_valid_em (0 : ℕ) ((valid_iff_catValid Set.finite_empty).mpr h)

/-- Sharpness witness for `(baseAtoms B)ᶜ.Infinite`: for the countable base `B = Set.range
(fun n : ℕ ↦ ⟨[], n⟩)` on `ℕ`, `baseAtoms B = Set.univ` and no `FlatteningData {IntFormula.bot}`
can be base-disjoint with `B`. -/
theorem exists_countable_base_no_disjoint_flattening :
    ∃ (f : ℕ → BaseRule ℕ) (Δ : Finset (IntFormula ℕ)),
      Δ.Nonempty ∧
        ∀ F : FlatteningData Δ, ¬ IsBaseDisjointFlattening F (Set.range f) := by
  let f : ℕ → BaseRule ℕ := fun n ↦ ⟨[], n⟩
  refine ⟨f, {.bot}, ⟨.bot, Finset.mem_singleton_self _⟩, fun F hdisj ↦ ?_⟩
  have hnot := hdisj .bot (Finset.mem_singleton_self _) (by simp)
  exact hnot ⟨f (F.flat .bot), ⟨F.flat .bot, rfl⟩, Or.inl rfl⟩

end Equivalence

end Papers.arxiv_2302_09031
