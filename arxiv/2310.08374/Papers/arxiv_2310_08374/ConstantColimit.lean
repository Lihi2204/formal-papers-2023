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

public import Papers.arxiv_2310_08374.DirectedColimit
public import Papers.arxiv_2310_08374.ConstantList

/-!
# The Directed Colimit Doctrine `constColimit P Λ` (`P̲`)

This module formalizes the constant-adjunction directed colimit `P̲ : C̲ᵒᵖ ⥤ PartOrd` of
Section 3.1 (including Remark 3.8) of Francesca Guffanti, "Rich doctrines and
Henkin's Theorem" (`arXiv:2310.08374v2`). The object-dependent index-family variant (Remark 3.9)
is formalized in `DepConstantColimit.lean`.

Given a doctrine `P : Cᵒᵖ ⥤ PartOrd` and an index type `Λ`, the doctrine `constColimit P Λ` is
the directed colimit of the diagram `constDiagram P Λ : ConstList P Λ ⥤ Doctrine`.

## Main declarations

- `constColimit`, `constColimitHom`: the colimit doctrine `P̲` and canonical doctrine morphism
  `(F̲, 𝔣̲) : P → P̲`.
- `constColimObj`, `colimObjMk_constDiagram`, `constColimObjEquiv`, `constColimTerminalIso`,
  `constColimProdIso`: explicit identification of the objects and finite products of `C̲` with
  those of `P.C`.
- `constColimHomMk`, `constColimHomMk_le`, `constColimHomMk_eq_iff`,
  `constColimHomMk_surjective`, `constColimHomMk_nil`: explicit presentation of morphisms
  `[(f, l)] : A ⇢ B` in `C̲`.
- `constColimFiberMk`, `constColimFiberMk_le`, `constColimFiberMk_le_iff`,
  `constColimFiberMk_eq_iff`, `constColimFiberMk_surjective`, `constColimFiber_ind`,
  `constColimit_reindex_constColimFiberMk`: explicit presentation of fibers `P̲(A)` and reindexing
  in a common upper bound.
- `constColimitListConst`, `constColimitConst`, `constColimit_reindex_constColimitConst`: the
  adjoined constants `[(id_{∏ X_a}, l)]` and `[(id_X, [(X, k)])]` and their reindexing action.
- `listConstTuple`, `constColimitCoconeHom`, `constColimitExtend`, `constColimitHom_comp_extend`,
  `constColimitExtend_const`, `constColimitExtend_listConst`, `constColimitExtend_fiberMk`,
  `constColimitExtend_unique`, `constColimitExtend_existsUnique`: the universal property of `P̲`
  (Remark 3.8) and structural preservation for cocone legs.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w uL u' v' w'

/-! ### The constant-colimit doctrine `constColimit P Λ` and objects of its base category -/

section ObjectsAndHom

variable (P : Doctrine.{u, v, w}) (Λ : Type uL)

/-- The directed colimit doctrine `P̲ : C̲ᵒᵖ ⥤ PartOrd` obtained by freely adjoining constants
indexed by `Λ` for every object of `P.C`. -/
abbrev constColimit : Doctrine.{max u uL, max u uL v, max u uL w} :=
  directedColimit (constDiagram P Λ)

/-- The canonical doctrine morphism `(F̲, 𝔣̲) : P → P̲` from `P` into `constColimit P Λ`. -/
@[expose] def constColimitHom : Doctrine.Hom P (constColimit P Λ) :=
  (addConstHom P (⊤_ P.C)).comp (directedColimitInj (constDiagram P Λ) ConstList.nil)

/-- Definitional formula for `constColimitHom`. -/
theorem constColimitHom_def :
    constColimitHom P Λ =
      (addConstHom P (⊤_ P.C)).comp (directedColimitInj (constDiagram P Λ) ConstList.nil) := rfl

/-- At every constant list `l`, composing `addConstHom P (listProd P l.entries)` with the `l`-th
colimit injection recovers `constColimitHom P Λ`. -/
theorem addConstHom_comp_directedColimitInj (l : ConstList P Λ) :
    (addConstHom P (listProd P l.entries)).comp (directedColimitInj (constDiagram P Λ) l) =
      constColimitHom P Λ := by
  let ιl : Doctrine.Hom (addConst P (listProd P l.entries)) (constColimit P Λ) :=
    directedColimitInj (constDiagram P Λ) l
  let ι0 : Doctrine.Hom (addConst P (⊤_ P.C)) (constColimit P Λ) :=
    directedColimitInj (constDiagram P Λ) ConstList.nil
  have h1 : (addConstHom P (⊤_ P.C)).comp (constDiagramMap P (ConstList.nil_le l)) =
      addConstHom P (listProd P l.entries) :=
    addConstHom_comp_constDiagramMap P (ConstList.nil_le l)
  have h2 : (constDiagramMap P (ConstList.nil_le l)).comp ιl = ι0 :=
    directedColimitInj_comp (constDiagram P Λ) (ConstList.nil_le l)
  calc (addConstHom P (listProd P l.entries)).comp ιl
      = ((addConstHom P (⊤_ P.C)).comp (constDiagramMap P (ConstList.nil_le l))).comp ιl := by
        rw [h1]
    _ = (addConstHom P (⊤_ P.C)).comp ((constDiagramMap P (ConstList.nil_le l)).comp ιl) :=
        Doctrine.Hom.comp_assoc _ _ _
    _ = (addConstHom P (⊤_ P.C)).comp ι0 := by rw [h2]
    _ = constColimitHom P Λ := rfl

/-- Canonical object embedding `P.C → (constColimit P Λ).C` sending `A` to the class of `⟨A⟩` at
the empty list `ConstList.nil`. -/
@[expose] def constColimObj (A : P.C) : (constColimit P Λ).C :=
  colimObjMk (constDiagram P Λ) ConstList.nil ⟨A⟩

/-- Definitional formula for `constColimObj`. -/
theorem constColimObj_def (A : P.C) :
    constColimObj P Λ A = colimObjMk (constDiagram P Λ) ConstList.nil ⟨A⟩ := rfl

/-- The canonical object class `colimObjMk (constDiagram P Λ) l A` depends only on `A.obj`. -/
@[simp] theorem colimObjMk_constDiagram (l : ConstList P Λ)
    (A : AddConstCat P (listProd P l.entries)) :
    colimObjMk (constDiagram P Λ) l A = constColimObj P Λ A.obj :=
  colimObjMk_map_obj (constDiagram P Λ) (ConstList.nil_le l) ⟨A.obj⟩

/-- Object action of `constColimitHom P Λ`. -/
@[simp] theorem constColimitHom_base_obj (A : P.C) :
    (constColimitHom P Λ).base.obj A = constColimObj P Λ A := rfl

/-- `constColimObj P Λ` is injective. -/
theorem constColimObj_injective : Function.Injective (constColimObj P Λ) := by
  intro A B h
  have h' := (colimObjMk_eq_iff (constDiagram P Λ) (i := ConstList.nil) (j := ConstList.nil)
    ⟨A⟩ ⟨B⟩).mp h
  rcases h' with ⟨k, h₁, h₂, heq⟩
  exact congrArg AddConstCat.obj heq

/-- `constColimObj P Λ` is surjective. -/
theorem constColimObj_surjective : Function.Surjective (constColimObj P Λ) := by
  intro x
  obtain ⟨l, A, rfl⟩ := colimObj_exists_rep (constDiagram P Λ) x
  exact ⟨A.obj, (colimObjMk_constDiagram P Λ l A).symm⟩

/-- Induction principle for objects of `(constColimit P Λ).C`. -/
@[elab_as_elim] theorem constColimObj_ind {Q : (constColimit P Λ).C → Prop}
    (h : ∀ A : P.C, Q (constColimObj P Λ A)) (x : (constColimit P Λ).C) : Q x := by
  obtain ⟨A, rfl⟩ := constColimObj_surjective P Λ x
  exact h A

/-- Canonical bijection `P.C ≃ (constColimit P Λ).C` identifying the objects of `C̲` with `P.C`. -/
def constColimObjEquiv : P.C ≃ (constColimit P Λ).C :=
  Equiv.ofBijective (constColimObj P Λ)
    ⟨constColimObj_injective P Λ, constColimObj_surjective P Λ⟩

@[simp] theorem constColimObjEquiv_apply (A : P.C) :
    constColimObjEquiv P Λ A = constColimObj P Λ A := by rfl

@[simp] theorem constColimObjEquiv_symm_constColimObj (A : P.C) :
    (constColimObjEquiv P Λ).symm (constColimObj P Λ A) = A :=
  (constColimObjEquiv P Λ).symm_apply_apply A

/-- `constColimObj P Λ (⊤_ P.C)` is terminal in `(constColimit P Λ).C`. -/
def constColimIsTerminal : IsTerminal (constColimObj P Λ (⊤_ P.C)) :=
  (colimIsTerminal (constDiagram P Λ) ConstList.nil).ofIso
    ((directedColimitInj (constDiagram P Λ) ConstList.nil).base.mapIso
      (addConstTerminalIso P (⊤_ P.C)))

/-- Canonical terminal isomorphism `⊤_ (constColimit P Λ).C ≅ constColimObj P Λ (⊤_ P.C)`. -/
def constColimTerminalIso : (⊤_ (constColimit P Λ).C) ≅ constColimObj P Λ (⊤_ P.C) :=
  terminalIsTerminal.uniqueUpToIso (constColimIsTerminal P Λ)

@[simp] theorem constColimTerminalIso_inv :
    (constColimTerminalIso P Λ).inv = terminal.from (constColimObj P Λ (⊤_ P.C)) :=
  terminal.hom_ext _ _

theorem constColimTerminalIso_hom_eq (l : ConstList P Λ) :
    (constColimTerminalIso P Λ).hom =
      (colimTerminalIso (constDiagram P Λ) l).hom ≫
        colimHomMk (constDiagram P Λ) l (addConstTerminalIso P (listProd P l.entries)).hom ≫
        eqToHom (colimObjMk_constDiagram P Λ l ⟨⊤_ P.C⟩) :=
  (constColimIsTerminal P Λ).hom_ext _ _

/-- Canonical binary product isomorphism
`constColimObj P Λ A ⨯ constColimObj P Λ B ≅ constColimObj P Λ (A ⨯ B)`. -/
def constColimProdIso (A B : P.C) :
    constColimObj P Λ A ⨯ constColimObj P Λ B ≅ constColimObj P Λ (A ⨯ B) :=
  colimProdIso (constDiagram P Λ) ConstList.nil ⟨A⟩ ⟨B⟩ ≪≫
    (directedColimitInj (constDiagram P Λ) ConstList.nil).base.mapIso
      (addConstProdIso P (⊤_ P.C) ⟨A⟩ ⟨B⟩)

@[simp] theorem constColimProdIso_inv_fst (A B : P.C) :
    (constColimProdIso P Λ A B).inv ≫ prod.fst = (constColimitHom P Λ).base.map prod.fst := by
  let A₀ : ((constDiagram P Λ).obj ConstList.nil).C := ⟨A⟩
  let B₀ : ((constDiagram P Λ).obj ConstList.nil).C := ⟨B⟩
  let AB₀ : ((constDiagram P Λ).obj ConstList.nil).C := ⟨A ⨯ B⟩
  let e : (A₀ ⨯ B₀) ≅ AB₀ := addConstProdIso P (⊤_ P.C) ⟨A⟩ ⟨B⟩
  have h1 : (directedColimitInj (constDiagram P Λ) ConstList.nil).base.map e.inv ≫
      (colimProdIso (constDiagram P Λ) ConstList.nil A₀ B₀).inv ≫ prod.fst =
      colimHomMk (constDiagram P Λ) ConstList.nil (e.inv ≫ prod.fst) := by
    rw [colimProdIso_inv_fst, directedColimitInj_base_map, ← colimHomMk_comp]
  have h2 : e.inv ≫ (prod.fst : A₀ ⨯ B₀ ⟶ A₀) =
      (addConstHom P (⊤_ P.C)).base.map (prod.fst : A ⨯ B ⟶ A) :=
    addConstProdIso_inv_fst P (⊤_ P.C) ⟨A⟩ ⟨B⟩
  have h3 : ((directedColimitInj (constDiagram P Λ) ConstList.nil).base.map e.inv ≫
      (colimProdIso (constDiagram P Λ) ConstList.nil A₀ B₀).inv) ≫ prod.fst =
      colimHomMk (constDiagram P Λ) ConstList.nil
        ((addConstHom P (⊤_ P.C)).base.map (prod.fst : A ⨯ B ⟶ A)) := by
    rw [Category.assoc, h1, h2]
    rfl
  exact h3

@[simp] theorem constColimProdIso_inv_snd (A B : P.C) :
    (constColimProdIso P Λ A B).inv ≫ prod.snd = (constColimitHom P Λ).base.map prod.snd := by
  let A₀ : ((constDiagram P Λ).obj ConstList.nil).C := ⟨A⟩
  let B₀ : ((constDiagram P Λ).obj ConstList.nil).C := ⟨B⟩
  let AB₀ : ((constDiagram P Λ).obj ConstList.nil).C := ⟨A ⨯ B⟩
  let e : (A₀ ⨯ B₀) ≅ AB₀ := addConstProdIso P (⊤_ P.C) ⟨A⟩ ⟨B⟩
  have h1 : (directedColimitInj (constDiagram P Λ) ConstList.nil).base.map e.inv ≫
      (colimProdIso (constDiagram P Λ) ConstList.nil A₀ B₀).inv ≫ prod.snd =
      colimHomMk (constDiagram P Λ) ConstList.nil (e.inv ≫ prod.snd) := by
    rw [colimProdIso_inv_snd, directedColimitInj_base_map, ← colimHomMk_comp]
  have h2 : e.inv ≫ (prod.snd : A₀ ⨯ B₀ ⟶ B₀) =
      (addConstHom P (⊤_ P.C)).base.map (prod.snd : A ⨯ B ⟶ B) :=
    addConstProdIso_inv_snd P (⊤_ P.C) ⟨A⟩ ⟨B⟩
  have h3 : ((directedColimitInj (constDiagram P Λ) ConstList.nil).base.map e.inv ≫
      (colimProdIso (constDiagram P Λ) ConstList.nil A₀ B₀).inv) ≫ prod.snd =
      colimHomMk (constDiagram P Λ) ConstList.nil
        ((addConstHom P (⊤_ P.C)).base.map (prod.snd : A ⨯ B ⟶ B)) := by
    rw [Category.assoc, h1, h2]
    rfl
  exact h3

@[simp] theorem constColimProdIso_hom_fst (A B : P.C) :
    (constColimProdIso P Λ A B).hom ≫ (constColimitHom P Λ).base.map prod.fst = prod.fst :=
  (congrArg ((constColimProdIso P Λ A B).hom ≫ ·) (constColimProdIso_inv_fst P Λ A B).symm).trans
    (Iso.hom_inv_id_assoc _ _)

@[simp] theorem constColimProdIso_hom_snd (A B : P.C) :
    (constColimProdIso P Λ A B).hom ≫ (constColimitHom P Λ).base.map prod.snd = prod.snd :=
  (congrArg ((constColimProdIso P Λ A B).hom ≫ ·) (constColimProdIso_inv_snd P Λ A B).symm).trans
    (Iso.hom_inv_id_assoc _ _)

end ObjectsAndHom

/-! ### Explicit description of arrows in `(constColimit P Λ).C` -/

section Arrows

variable (P : Doctrine.{u, v, w}) (Λ : Type uL)

/-- Arrow constructor `[(f, l)] : constColimObj P Λ A ⟶ constColimObj P Λ B` represented by a
`P.C`-morphism `f : listProd P l.entries ⨯ A ⟶ B` at constant list `l`. -/
def constColimHomMk (l : ConstList P Λ) {A B : P.C}
    (f : listProd P l.entries ⨯ A ⟶ B) :
    constColimObj P Λ A ⟶ constColimObj P Λ B :=
  eqToHom (colimObjMk_constDiagram P Λ l ⟨A⟩).symm ≫
    colimHomMk (constDiagram P Λ) l (AddConstCat.fromBase (A := ⟨A⟩) (B := ⟨B⟩) f) ≫
    eqToHom (colimObjMk_constDiagram P Λ l ⟨B⟩)

/-- Definitional formula for `constColimHomMk`. -/
theorem constColimHomMk_def (l : ConstList P Λ) {A B : P.C}
    (f : listProd P l.entries ⨯ A ⟶ B) :
    constColimHomMk P Λ l f =
      eqToHom (colimObjMk_constDiagram P Λ l ⟨A⟩).symm ≫
        colimHomMk (constDiagram P Λ) l (AddConstCat.fromBase (A := ⟨A⟩) (B := ⟨B⟩) f) ≫
        eqToHom (colimObjMk_constDiagram P Λ l ⟨B⟩) := by rfl

/-- Transition invariance of `constColimHomMk` along a list inclusion `h : l₁ ≤ l₂`. -/
theorem constColimHomMk_le {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) {A B : P.C}
    (f : listProd P l₁.entries ⨯ A ⟶ B) :
    constColimHomMk P Λ l₂ (prod.map (listProdProj P h) (𝟙 A) ≫ f) =
      constColimHomMk P Λ l₁ f := by
  rw [constColimHomMk_def, constColimHomMk_def]
  let A₁ : ((constDiagram P Λ).obj l₁).C := ⟨A⟩
  let B₁ : ((constDiagram P Λ).obj l₁).C := ⟨B⟩
  let f' : A₁ ⟶ B₁ := AddConstCat.fromBase (A := ⟨A⟩) (B := ⟨B⟩) f
  have hA₁ : colimObjMk (constDiagram P Λ) l₁ A₁ = constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l₁ ⟨A⟩
  have hB₁ : colimObjMk (constDiagram P Λ) l₁ B₁ = constColimObj P Λ B :=
    colimObjMk_constDiagram P Λ l₁ ⟨B⟩
  have hA₂ : colimObjMk (constDiagram P Λ) l₂ (((constDiagram P Λ).map (homOfLE h)).base.obj A₁) =
      constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l₂ ⟨A⟩
  have hB₂ : colimObjMk (constDiagram P Λ) l₂ (((constDiagram P Λ).map (homOfLE h)).base.obj B₁) =
      constColimObj P Λ B :=
    colimObjMk_constDiagram P Λ l₂ ⟨B⟩
  have hmap := colimHomMk_map (constDiagram P Λ) h f'
  have hstep : eqToHom hA₂.symm ≫
      colimHomMk (constDiagram P Λ) l₂ (((constDiagram P Λ).map (homOfLE h)).base.map f') ≫
      eqToHom hB₂ =
      eqToHom hA₁.symm ≫ colimHomMk (constDiagram P Λ) l₁ f' ≫ eqToHom hB₁ := by
    rw [hmap]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact hstep

/-- Characterization of equality of arrow classes `[(f₁, l₁)] = [(f₂, l₂)]` in `C̲`. -/
theorem constColimHomMk_eq_iff {l₁ l₂ : ConstList P Λ} {A B : P.C}
    (f₁ : listProd P l₁.entries ⨯ A ⟶ B) (f₂ : listProd P l₂.entries ⨯ A ⟶ B) :
    constColimHomMk P Λ l₁ f₁ = constColimHomMk P Λ l₂ f₂ ↔
      ∃ (l₃ : ConstList P Λ) (h₁ : l₁ ≤ l₃) (h₂ : l₂ ≤ l₃),
        prod.map (listProdProj P h₁) (𝟙 A) ≫ f₁ =
          prod.map (listProdProj P h₂) (𝟙 A) ≫ f₂ := by
  let A₁ : ((constDiagram P Λ).obj l₁).C := ⟨A⟩
  let B₁ : ((constDiagram P Λ).obj l₁).C := ⟨B⟩
  let A₂ : ((constDiagram P Λ).obj l₂).C := ⟨A⟩
  let B₂ : ((constDiagram P Λ).obj l₂).C := ⟨B⟩
  let g₁ : A₁ ⟶ B₁ := AddConstCat.fromBase (A := ⟨A⟩) (B := ⟨B⟩) f₁
  let g₂ : A₂ ⟶ B₂ := AddConstCat.fromBase (A := ⟨A⟩) (B := ⟨B⟩) f₂
  have hA₁ : colimObjMk (constDiagram P Λ) l₁ A₁ = constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l₁ ⟨A⟩
  have hB₁ : colimObjMk (constDiagram P Λ) l₁ B₁ = constColimObj P Λ B :=
    colimObjMk_constDiagram P Λ l₁ ⟨B⟩
  have hA₂ : colimObjMk (constDiagram P Λ) l₂ A₂ = constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l₂ ⟨A⟩
  have hB₂ : colimObjMk (constDiagram P Λ) l₂ B₂ = constColimObj P Λ B :=
    colimObjMk_constDiagram P Λ l₂ ⟨B⟩
  have hA : colimObjMk (constDiagram P Λ) l₁ A₁ = colimObjMk (constDiagram P Λ) l₂ A₂ :=
    hA₁.trans hA₂.symm
  have hB : colimObjMk (constDiagram P Λ) l₁ B₁ = colimObjMk (constDiagram P Λ) l₂ B₂ :=
    hB₁.trans hB₂.symm
  have hiff : constColimHomMk P Λ l₁ f₁ = constColimHomMk P Λ l₂ f₂ ↔
      colimHomMk (constDiagram P Λ) l₁ g₁ =
        eqToHom hA ≫ colimHomMk (constDiagram P Λ) l₂ g₂ ≫ eqToHom hB.symm := by
    change eqToHom hA₁.symm ≫ colimHomMk (constDiagram P Λ) l₁ g₁ ≫ eqToHom hB₁ =
        eqToHom hA₂.symm ≫ colimHomMk (constDiagram P Λ) l₂ g₂ ≫ eqToHom hB₂ ↔ _
    constructor
    · intro h
      have h' := congrArg (fun u ↦ eqToHom hA₁ ≫ u ≫ eqToHom hB₁.symm) h
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h'
    · intro h
      rw [h]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [hiff, colimHomMk_eq_iff (constDiagram P Λ) g₁ g₂ hA hB]
  constructor
  · rintro ⟨l₃, h₁, h₂, eA, eB, hf⟩
    refine ⟨l₃, h₁, h₂, ?_⟩
    let m₁ : (⟨A⟩ : AddConstCat P (listProd P l₃.entries)) ⟶ ⟨B⟩ :=
      ((constDiagram P Λ).map (homOfLE h₁)).base.map g₁
    let m₂ : (⟨A⟩ : AddConstCat P (listProd P l₃.entries)) ⟶ ⟨B⟩ :=
      ((constDiagram P Λ).map (homOfLE h₂)).base.map g₂
    have h : m₁ = 𝟙 _ ≫ m₂ ≫ 𝟙 _ := hf
    rw [Category.id_comp, Category.comp_id] at h
    exact congrArg AddConstCat.toBase h
  · rintro ⟨l₃, h₁, h₂, hf⟩
    refine ⟨l₃, h₁, h₂, rfl, rfl, ?_⟩
    let m₁ : (⟨A⟩ : AddConstCat P (listProd P l₃.entries)) ⟶ ⟨B⟩ :=
      ((constDiagram P Λ).map (homOfLE h₁)).base.map g₁
    let m₂ : (⟨A⟩ : AddConstCat P (listProd P l₃.entries)) ⟶ ⟨B⟩ :=
      ((constDiagram P Λ).map (homOfLE h₂)).base.map g₂
    have h : m₁ = 𝟙 _ ≫ m₂ ≫ 𝟙 _ := by
      rw [Category.id_comp, Category.comp_id]
      exact hf
    exact h

/-- Same-list equality criterion for `constColimHomMk`. -/
theorem constColimHomMk_eq_iff_same (l : ConstList P Λ) {A B : P.C}
    (f₁ f₂ : listProd P l.entries ⨯ A ⟶ B) :
    constColimHomMk P Λ l f₁ = constColimHomMk P Λ l f₂ ↔
      ∃ (l' : ConstList P Λ) (h : l ≤ l'),
        prod.map (listProdProj P h) (𝟙 A) ≫ f₁ =
          prod.map (listProdProj P h) (𝟙 A) ≫ f₂ := by
  rw [constColimHomMk_eq_iff]
  constructor
  · rintro ⟨l', h₁, _, hf⟩
    exact ⟨l', h₁, hf⟩
  · rintro ⟨l', h, hf⟩
    exact ⟨l', h, h, hf⟩

/-- The identity arrow in `C̲` is represented by `prod.snd` at any constant list `l`. -/
@[simp] theorem constColimHomMk_id (l : ConstList P Λ) (A : P.C) :
    constColimHomMk P Λ l (prod.snd : listProd P l.entries ⨯ A ⟶ A) =
      𝟙 (constColimObj P Λ A) := by
  rw [constColimHomMk_def]
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  have hA : colimObjMk (constDiagram P Λ) l A' = constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l ⟨A⟩
  have hid : colimHomMk (constDiagram P Λ) l (𝟙 A') = 𝟙 (colimObjMk (constDiagram P Λ) l A') :=
    colimHomMk_id (constDiagram P Λ) l A'
  change eqToHom hA.symm ≫ colimHomMk (constDiagram P Λ) l (𝟙 A') ≫ eqToHom hA = _
  rw [hid]
  simp

/-- Same-list composition of arrow classes in `C̲`. -/
theorem constColimHomMk_comp_same (l : ConstList P Λ) {A B C : P.C}
    (f : listProd P l.entries ⨯ A ⟶ B) (g : listProd P l.entries ⨯ B ⟶ C) :
    constColimHomMk P Λ l f ≫ constColimHomMk P Λ l g =
      constColimHomMk P Λ l (prod.lift prod.fst f ≫ g) := by
  rw [constColimHomMk_def, constColimHomMk_def, constColimHomMk_def]
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  let B' : ((constDiagram P Λ).obj l).C := ⟨B⟩
  let C' : ((constDiagram P Λ).obj l).C := ⟨C⟩
  let f' : A' ⟶ B' := AddConstCat.fromBase (A := ⟨A⟩) (B := ⟨B⟩) f
  let g' : B' ⟶ C' := AddConstCat.fromBase (A := ⟨B⟩) (B := ⟨C⟩) g
  have hcomp : colimHomMk (constDiagram P Λ) l f' ≫ colimHomMk (constDiagram P Λ) l g' =
      colimHomMk (constDiagram P Λ) l (f' ≫ g') :=
    (colimHomMk_comp (constDiagram P Λ) l f' g').symm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (colimHomMk (constDiagram P Λ) l f')]
  exact congrArg (fun u ↦ eqToHom (colimObjMk_constDiagram P Λ l ⟨A⟩).symm ≫ u ≫
    eqToHom (colimObjMk_constDiagram P Λ l ⟨C⟩)) hcomp

/-- Composition of arrow classes in `C̲` evaluated at any common upper bound `l₃ ≥ l₁, l₂`. -/
theorem constColimHomMk_comp {l₁ l₂ l₃ : ConstList P Λ} (h₁ : l₁ ≤ l₃) (h₂ : l₂ ≤ l₃)
    {A B C : P.C} (f : listProd P l₁.entries ⨯ A ⟶ B) (g : listProd P l₂.entries ⨯ B ⟶ C) :
    constColimHomMk P Λ l₁ f ≫ constColimHomMk P Λ l₂ g =
      constColimHomMk P Λ l₃
        (prod.lift (prod.fst ≫ listProdProj P h₂)
          (prod.map (listProdProj P h₁) (𝟙 A) ≫ f) ≫ g) := by
  rw [← constColimHomMk_le P Λ h₁ f, ← constColimHomMk_le P Λ h₂ g,
    constColimHomMk_comp_same]
  congr 1
  rw [← Category.assoc]
  congr 1
  apply prod.hom_ext <;> simp

/-- Every morphism `constColimObj P Λ A ⟶ constColimObj P Λ B` in `C̲` is of the form
`constColimHomMk P Λ l g` for some constant list `l` and `g : listProd P l.entries ⨯ A ⟶ B`. -/
theorem constColimHomMk_surjective {A B : P.C}
    (f : constColimObj P Λ A ⟶ constColimObj P Λ B) :
    ∃ (l : ConstList P Λ) (g : listProd P l.entries ⨯ A ⟶ B),
      constColimHomMk P Λ l g = f := by
  obtain ⟨l, hl, g, hf⟩ := colimHom_exists_rep_same (constDiagram P Λ) f
  refine ⟨l, AddConstCat.toBase g, ?_⟩
  rw [constColimHomMk_def]
  exact hf.symm

/-- Relation between `constColimHomMk` at `ConstList.nil` and `(constColimitHom P Λ).base.map`
on `prod.snd ≫ f`. -/
theorem constColimHomMk_nil_snd {A B : P.C} (f : A ⟶ B) :
    constColimHomMk P Λ ConstList.nil (prod.snd ≫ f) = (constColimitHom P Λ).base.map f := by
  let f' : constColimObj P Λ A ⟶ constColimObj P Λ B := (constColimitHom P Λ).base.map f
  have h : 𝟙 (constColimObj P Λ A) ≫ f' ≫ 𝟙 (constColimObj P Λ B) = f' := by
    rw [Category.id_comp, Category.comp_id]
  exact h

/-- Relation between `constColimHomMk` at `ConstList.nil` and `(constColimitHom P Λ).base.map`. -/
theorem constColimHomMk_nil {A B : P.C} (f : listProd P ConstList.nil.entries ⨯ A ⟶ B) :
    constColimHomMk P Λ ConstList.nil f =
      (constColimitHom P Λ).base.map ((prod.leftUnitor A).inv ≫ f) := by
  rw [← constColimHomMk_nil_snd]
  congr 1
  let f' : (⊤_ P.C) ⨯ A ⟶ B := f
  have h : (prod.snd : (⊤_ P.C) ⨯ A ⟶ A) ≫ (prod.leftUnitor A).inv = 𝟙 ((⊤_ P.C) ⨯ A) := by
    apply prod.hom_ext
    · exact terminal.hom_ext _ _
    · simp [Limits.prod.leftUnitor]
  change f' = prod.snd ≫ (prod.leftUnitor A).inv ≫ f'
  rw [← Category.assoc, h, Category.id_comp]

/-- `(constColimitHom P Λ).base.map f` is represented by `prod.snd ≫ f` at any constant list `l`. -/
theorem constColimitHom_base_map_eq (l : ConstList P Λ) {A B : P.C} (f : A ⟶ B) :
    (constColimitHom P Λ).base.map f = constColimHomMk P Λ l (prod.snd ≫ f) := by
  rw [← constColimHomMk_nil_snd, ← constColimHomMk_le P Λ (ConstList.nil_le l)]
  congr 1
  rw [listProdProj_nil]
  change prod.map (terminal.from (listProd P l.entries)) (𝟙 A) ≫ prod.snd ≫ f = prod.snd ≫ f
  rw [prod.map_snd_assoc, Category.id_comp]

end Arrows

/-! ### Explicit description of fibers and reindexing in `constColimit P Λ` -/

section Fibers

variable (P : Doctrine.{u, v, w}) (Λ : Type uL)

/-- Fiber constructor `[(φ, l)] : (constColimit P Λ).fiber (constColimObj P Λ A)` represented by
`φ : P.fiber (listProd P l.entries ⨯ A)` at constant list `l`. -/
def constColimFiberMk (l : ConstList P Λ) {A : P.C}
    (φ : P.fiber (listProd P l.entries ⨯ A)) :
    (constColimit P Λ).fiber (constColimObj P Λ A) :=
  (constColimit P Λ).reindex (eqToHom (colimObjMk_constDiagram P Λ l ⟨A⟩).symm)
    (colimFiberMk (constDiagram P Λ) l ⟨A⟩ φ)

/-- Definitional formula for `constColimFiberMk`. -/
theorem constColimFiberMk_def (l : ConstList P Λ) {A : P.C}
    (φ : P.fiber (listProd P l.entries ⨯ A)) :
    constColimFiberMk P Λ l φ =
      (constColimit P Λ).reindex (eqToHom (colimObjMk_constDiagram P Λ l ⟨A⟩).symm)
        (colimFiberMk (constDiagram P Λ) l ⟨A⟩ φ) := by rfl

/-- `constColimFiberMk P Λ l` is monotone in the predicate argument. -/
theorem constColimFiberMk_mono (l : ConstList P Λ) (A : P.C) :
    Monotone (constColimFiberMk P Λ l (A := A)) := fun _ _ h ↦
  (constColimit P Λ).reindex_mono _ (colimFiberMk_mono (constDiagram P Λ) l ⟨A⟩ h)

/-- Transition invariance of `constColimFiberMk` along a list inclusion `h : l₁ ≤ l₂`. -/
theorem constColimFiberMk_le {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) {A : P.C}
    (φ : P.fiber (listProd P l₁.entries ⨯ A)) :
    constColimFiberMk P Λ l₂ (P.reindex (prod.map (listProdProj P h) (𝟙 A)) φ) =
      constColimFiberMk P Λ l₁ φ := by
  rw [constColimFiberMk_def, constColimFiberMk_def]
  let A₁ : ((constDiagram P Λ).obj l₁).C := ⟨A⟩
  have hA₁ : colimObjMk (constDiagram P Λ) l₁ A₁ = constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l₁ ⟨A⟩
  have hA₂ : colimObjMk (constDiagram P Λ) l₂ (((constDiagram P Λ).map (homOfLE h)).base.obj A₁) =
      constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l₂ ⟨A⟩
  have hmap := colimFiberMk_map (constDiagram P Λ) h A₁ φ
  have hstep :
      (constColimit P Λ).reindex (eqToHom hA₂.symm)
          (colimFiberMk (constDiagram P Λ) l₂ (((constDiagram P Λ).map (homOfLE h)).base.obj A₁)
            (((constDiagram P Λ).map (homOfLE h)).app A₁ φ)) =
        (constColimit P Λ).reindex (eqToHom hA₁.symm)
          (colimFiberMk (constDiagram P Λ) l₁ A₁ φ) := by
    rw [← hmap, ← (constColimit P Λ).reindex_comp, eqToHom_trans]
  exact hstep

/-- Characterization of the fiber order `[(φ₁, l₁)] ≤ [(φ₂, l₂)]` in `P̲(A)`. -/
theorem constColimFiberMk_le_iff {l₁ l₂ : ConstList P Λ} {A : P.C}
    (φ₁ : P.fiber (listProd P l₁.entries ⨯ A))
    (φ₂ : P.fiber (listProd P l₂.entries ⨯ A)) :
    constColimFiberMk P Λ l₁ φ₁ ≤ constColimFiberMk P Λ l₂ φ₂ ↔
      ∃ (l₃ : ConstList P Λ) (h₁ : l₁ ≤ l₃) (h₂ : l₂ ≤ l₃),
        P.reindex (prod.map (listProdProj P h₁) (𝟙 A)) φ₁ ≤
          P.reindex (prod.map (listProdProj P h₂) (𝟙 A)) φ₂ := by
  constructor
  · intro hle
    let l₀ := l₁.union l₂
    have hl₁ : l₁ ≤ l₀ := ConstList.le_union_left l₁ l₂
    have hl₂ : l₂ ≤ l₀ := ConstList.le_union_right l₁ l₂
    rw [← constColimFiberMk_le P Λ hl₁ φ₁, ← constColimFiberMk_le P Λ hl₂ φ₂,
      constColimFiberMk_def, constColimFiberMk_def] at hle
    have hle' := (constColimit P Λ).reindex_mono
      (eqToHom (colimObjMk_constDiagram P Λ l₀ ⟨A⟩)) hle
    rw [← (constColimit P Λ).reindex_comp, ← (constColimit P Λ).reindex_comp,
      eqToHom_trans, eqToHom_refl, (constColimit P Λ).reindex_id,
      (constColimit P Λ).reindex_id] at hle'
    let A₀ : ((constDiagram P Λ).obj l₀).C := ⟨A⟩
    have hle'' := (colimFiberMk_le_iff (constDiagram P Λ) l₀ A₀
      (P.reindex (prod.map (listProdProj P hl₁) (𝟙 A)) φ₁)
      (P.reindex (prod.map (listProdProj P hl₂) (𝟙 A)) φ₂)).mp hle'
    rcases hle'' with ⟨l₃, h₀₃, h₃⟩
    refine ⟨l₃, hl₁.trans h₀₃, hl₂.trans h₀₃, ?_⟩
    change P.reindex (prod.map (listProdProj P h₀₃) (𝟙 A))
        (P.reindex (prod.map (listProdProj P hl₁) (𝟙 A)) φ₁) ≤
      P.reindex (prod.map (listProdProj P h₀₃) (𝟙 A))
        (P.reindex (prod.map (listProdProj P hl₂) (𝟙 A)) φ₂) at h₃
    rwa [← P.reindex_comp, ← P.reindex_comp, prod.map_map, prod.map_map,
      listProdProj_comp, listProdProj_comp, Category.comp_id] at h₃
  · rintro ⟨l₃, h₁, h₂, hle⟩
    rw [← constColimFiberMk_le P Λ h₁ φ₁, ← constColimFiberMk_le P Λ h₂ φ₂]
    exact constColimFiberMk_mono P Λ l₃ A hle

/-- Characterization of equality `[(φ₁, l₁)] = [(φ₂, l₂)]` in `P̲(A)`. -/
theorem constColimFiberMk_eq_iff {l₁ l₂ : ConstList P Λ} {A : P.C}
    (φ₁ : P.fiber (listProd P l₁.entries ⨯ A))
    (φ₂ : P.fiber (listProd P l₂.entries ⨯ A)) :
    constColimFiberMk P Λ l₁ φ₁ = constColimFiberMk P Λ l₂ φ₂ ↔
      ∃ (l₃ : ConstList P Λ) (h₁ : l₁ ≤ l₃) (h₂ : l₂ ≤ l₃),
        P.reindex (prod.map (listProdProj P h₁) (𝟙 A)) φ₁ =
          P.reindex (prod.map (listProdProj P h₂) (𝟙 A)) φ₂ := by
  constructor
  · intro heq
    let l₀ := l₁.union l₂
    have hl₁ : l₁ ≤ l₀ := ConstList.le_union_left l₁ l₂
    have hl₂ : l₂ ≤ l₀ := ConstList.le_union_right l₁ l₂
    rw [← constColimFiberMk_le P Λ hl₁ φ₁, ← constColimFiberMk_le P Λ hl₂ φ₂,
      constColimFiberMk_def, constColimFiberMk_def] at heq
    have heq' := congrArg
      ((constColimit P Λ).reindex (eqToHom (colimObjMk_constDiagram P Λ l₀ ⟨A⟩))) heq
    rw [← (constColimit P Λ).reindex_comp, ← (constColimit P Λ).reindex_comp,
      eqToHom_trans, eqToHom_refl, (constColimit P Λ).reindex_id,
      (constColimit P Λ).reindex_id] at heq'
    let A₀ : ((constDiagram P Λ).obj l₀).C := ⟨A⟩
    have heq'' := (colimFiberMk_eq_iff (constDiagram P Λ) l₀ A₀
      (P.reindex (prod.map (listProdProj P hl₁) (𝟙 A)) φ₁)
      (P.reindex (prod.map (listProdProj P hl₂) (𝟙 A)) φ₂)).mp heq'
    rcases heq'' with ⟨l₃, h₀₃, h₃⟩
    refine ⟨l₃, hl₁.trans h₀₃, hl₂.trans h₀₃, ?_⟩
    change P.reindex (prod.map (listProdProj P h₀₃) (𝟙 A))
        (P.reindex (prod.map (listProdProj P hl₁) (𝟙 A)) φ₁) =
      P.reindex (prod.map (listProdProj P h₀₃) (𝟙 A))
        (P.reindex (prod.map (listProdProj P hl₂) (𝟙 A)) φ₂) at h₃
    rwa [← P.reindex_comp, ← P.reindex_comp, prod.map_map, prod.map_map,
      listProdProj_comp, listProdProj_comp, Category.comp_id] at h₃
  · rintro ⟨l₃, h₁, h₂, heq⟩
    rw [← constColimFiberMk_le P Λ h₁ φ₁, ← constColimFiberMk_le P Λ h₂ φ₂, heq]

/-- Every element of `(constColimit P Λ).fiber (constColimObj P Λ A)` is of the form
`constColimFiberMk P Λ l φ` for some constant list `l` and `φ : P.fiber (listProd P l.entries ⨯ A)`.
-/
theorem constColimFiberMk_surjective {A : P.C}
    (u : (constColimit P Λ).fiber (constColimObj P Λ A)) :
    ∃ (l : ConstList P Λ) (φ : P.fiber (listProd P l.entries ⨯ A)),
      constColimFiberMk P Λ l φ = u := by
  obtain ⟨l, _, φ, hu⟩ := colimFiber_exists_rep (constDiagram P Λ) ConstList.nil ⟨A⟩ u
  exact ⟨l, φ, hu.symm⟩

/-- Induction principle for fiber elements of `constColimit P Λ`. -/
@[elab_as_elim] theorem constColimFiber_ind {A : P.C}
    {Q : (constColimit P Λ).fiber (constColimObj P Λ A) → Prop}
    (h : ∀ (l : ConstList P Λ) (φ : P.fiber (listProd P l.entries ⨯ A)),
      Q (constColimFiberMk P Λ l φ))
    (u : (constColimit P Λ).fiber (constColimObj P Λ A)) : Q u := by
  obtain ⟨l, φ, rfl⟩ := constColimFiberMk_surjective P Λ u
  exact h l φ

/-- Any two elements of `(constColimit P Λ).fiber (constColimObj P Λ A)` have representatives at a
common constant list `l`. -/
theorem constColimFiber_exists_rep₂ {A : P.C}
    (u v : (constColimit P Λ).fiber (constColimObj P Λ A)) :
    ∃ (l : ConstList P Λ) (φ ψ : P.fiber (listProd P l.entries ⨯ A)),
      constColimFiberMk P Λ l φ = u ∧ constColimFiberMk P Λ l ψ = v := by
  obtain ⟨l₁, φ₁, rfl⟩ := constColimFiberMk_surjective P Λ u
  obtain ⟨l₂, ψ₂, rfl⟩ := constColimFiberMk_surjective P Λ v
  exact ⟨l₁.union l₂,
    P.reindex (prod.map (listProdProj P (ConstList.le_union_left l₁ l₂)) (𝟙 A)) φ₁,
    P.reindex (prod.map (listProdProj P (ConstList.le_union_right l₁ l₂)) (𝟙 A)) ψ₂,
    constColimFiberMk_le P Λ _ φ₁, constColimFiberMk_le P Λ _ ψ₂⟩

/-- Relation between `constColimFiberMk` at `ConstList.nil` and `(constColimitHom P Λ).app` on
`P.reindex prod.snd φ`. -/
theorem constColimFiberMk_nil_snd {A : P.C} (φ : P.fiber A) :
    constColimFiberMk P Λ ConstList.nil (P.reindex prod.snd φ) =
      (constColimitHom P Λ).app A φ := by
  rw [constColimFiberMk_def]
  change (constColimit P Λ).reindex (𝟙 _) (colimFiberMk (constDiagram P Λ) ConstList.nil ⟨A⟩ _) = _
  rw [(constColimit P Λ).reindex_id]
  rfl

/-- Relation between `constColimFiberMk` at `ConstList.nil` and `(constColimitHom P Λ).app`. -/
theorem constColimFiberMk_nil {A : P.C}
    (φ : P.fiber (listProd P ConstList.nil.entries ⨯ A)) :
    constColimFiberMk P Λ ConstList.nil φ =
      (constColimitHom P Λ).app A (P.reindex (prod.leftUnitor A).inv φ) := by
  rw [← constColimFiberMk_nil_snd]
  congr 1
  let φ' : P.fiber ((⊤_ P.C) ⨯ A) := φ
  have h : (prod.snd : (⊤_ P.C) ⨯ A ⟶ A) ≫ (prod.leftUnitor A).inv = 𝟙 ((⊤_ P.C) ⨯ A) := by
    apply prod.hom_ext
    · exact terminal.hom_ext _ _
    · simp [Limits.prod.leftUnitor]
  change φ' = P.reindex prod.snd (P.reindex (prod.leftUnitor A).inv φ')
  rw [← P.reindex_comp, h, P.reindex_id]

/-- `(constColimitHom P Λ).app A φ` is represented by `P.reindex prod.snd φ` at any list `l`. -/
theorem constColimitHom_app_eq (l : ConstList P Λ) {A : P.C} (φ : P.fiber A) :
    (constColimitHom P Λ).app A φ = constColimFiberMk P Λ l (P.reindex prod.snd φ) := by
  rw [← constColimFiberMk_nil_snd, ← constColimFiberMk_le P Λ (ConstList.nil_le l),
    listProdProj_nil]
  congr 1
  change P.reindex (prod.map (terminal.from (listProd P l.entries)) (𝟙 A))
      (P.reindex prod.snd φ) = P.reindex prod.snd φ
  rw [← P.reindex_comp, prod.map_snd, Category.comp_id]

/-- Same-list reindexing formula in `constColimit P Λ`. -/
@[simp] theorem constColimit_reindex_constColimFiberMk_same (l : ConstList P Λ)
    {A B : P.C} (f : listProd P l.entries ⨯ A ⟶ B)
    (ψ : P.fiber (listProd P l.entries ⨯ B)) :
    (constColimit P Λ).reindex (constColimHomMk P Λ l f) (constColimFiberMk P Λ l ψ) =
      constColimFiberMk P Λ l (P.reindex (prod.lift prod.fst f) ψ) := by
  rw [constColimHomMk_def, constColimFiberMk_def, constColimFiberMk_def,
    ← (constColimit P Λ).reindex_comp]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  let B' : ((constDiagram P Λ).obj l).C := ⟨B⟩
  let f' : A' ⟶ B' := AddConstCat.fromBase (A := ⟨A⟩) (B := ⟨B⟩) f
  have hre := directedColimit_reindex_colimHomMk (constDiagram P Λ) l f' ψ
  rw [(constColimit P Λ).reindex_comp]
  exact congrArg ((constColimit P Λ).reindex (eqToHom (colimObjMk_constDiagram P Λ l ⟨A⟩).symm)) hre

/-- Explicit reindexing formula in `constColimit P Λ` at any common upper bound `l₃ ≥ l₁, l₂`. -/
theorem constColimit_reindex_constColimFiberMk {l₁ l₂ l₃ : ConstList P Λ}
    (h₁ : l₁ ≤ l₃) (h₂ : l₂ ≤ l₃) {A B : P.C}
    (f : listProd P l₁.entries ⨯ A ⟶ B)
    (ψ : P.fiber (listProd P l₂.entries ⨯ B)) :
    (constColimit P Λ).reindex (constColimHomMk P Λ l₁ f) (constColimFiberMk P Λ l₂ ψ) =
      constColimFiberMk P Λ l₃
        (P.reindex
          (prod.lift (prod.fst ≫ listProdProj P h₂)
            (prod.map (listProdProj P h₁) (𝟙 A) ≫ f)) ψ) := by
  rw [← constColimHomMk_le P Λ h₁ f, ← constColimFiberMk_le P Λ h₂ ψ,
    constColimit_reindex_constColimFiberMk_same, ← P.reindex_comp]
  have hm :
      prod.lift prod.fst (prod.map (listProdProj P h₁) (𝟙 A) ≫ f) ≫
          prod.map (listProdProj P h₂) (𝟙 B) =
        prod.lift (prod.fst ≫ listProdProj P h₂) (prod.map (listProdProj P h₁) (𝟙 A) ≫ f) := by
    apply prod.hom_ext <;> simp
  rw [hm]

/-- Lifting a closed predicate `P.reindex prod.fst α` from `l` to `ConstList.cons (B, d) l hd`
pulls back along `prod.fst : listProd P l.entries ⨯ B ⟶ listProd P l.entries`. -/
theorem constColimFiberMk_cons_fst {l : ConstList P Λ} {B : P.C} {d : Λ}
    (hd : (B, d) ∉ l.entries) (α : P.fiber (listProd P l.entries)) :
    constColimFiberMk P Λ l
        (P.reindex (prod.fst : listProd P l.entries ⨯ ⊤_ P.C ⟶ listProd P l.entries) α) =
      constColimFiberMk P Λ (ConstList.cons (B, d) l hd)
        (P.reindex
          (prod.fst : (listProd P l.entries ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P l.entries ⨯ B)
          (P.reindex prod.fst α)) := by
  rw [← constColimFiberMk_le P Λ (ConstList.le_cons (B, d) l hd), listProdProj_le_cons]
  congr 1
  change P.reindex
      (prod.map (prod.fst : listProd P l.entries ⨯ B ⟶ listProd P l.entries) (𝟙 (⊤_ P.C)))
      (P.reindex (prod.fst : listProd P l.entries ⨯ ⊤_ P.C ⟶ listProd P l.entries) α) =
    P.reindex (prod.fst : (listProd P l.entries ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P l.entries ⨯ B)
      (P.reindex prod.fst α)
  rw [← P.reindex_comp, ← P.reindex_comp, prod.map_fst]

end Fibers

/-! ### Canonical added constants in `constColimit P Λ` -/

section CanonicalConstants

variable (P : Doctrine.{u, v, w}) (Λ : Type uL)

/-- The canonical tuple constant `[(id_{∏ X_a}, l)] : ⊤_ C̲ ⟶ listProd P l.entries` associated to
a constant list `l`. -/
def constColimitListConst (l : ConstList P Λ) :
    ⊤_ (constColimit P Λ).C ⟶ constColimObj P Λ (listProd P l.entries) :=
  (constColimTerminalIso P Λ).hom ≫
    constColimHomMk P Λ l (prod.fst : listProd P l.entries ⨯ ⊤_ P.C ⟶ listProd P l.entries)

/-- Definitional formula for `constColimitListConst`. -/
theorem constColimitListConst_def (l : ConstList P Λ) :
    constColimitListConst P Λ l =
      (constColimTerminalIso P Λ).hom ≫
        constColimHomMk P Λ l
          (prod.fst : listProd P l.entries ⨯ ⊤_ P.C ⟶ listProd P l.entries) := by rfl

/-- The canonical new constant `[(id_X, [(X, k)])] : ⊤_ C̲ ⟶ X` of sort `X : P.C` labeled by
`k : Λ`. -/
def constColimitConst (X : P.C) (k : Λ) :
    ⊤_ (constColimit P Λ).C ⟶ constColimObj P Λ X :=
  (constColimTerminalIso P Λ).hom ≫
    constColimHomMk P Λ (ConstList.singleton (X, k))
      (prod.fst ≫ prod.snd : listProd P [(X, k)] ⨯ ⊤_ P.C ⟶ X)

/-- Definitional formula for `constColimitConst`. -/
theorem constColimitConst_def (X : P.C) (k : Λ) :
    constColimitConst P Λ X k =
      (constColimTerminalIso P Λ).hom ≫
        constColimHomMk P Λ (ConstList.singleton (X, k))
          (prod.fst ≫ prod.snd : listProd P [(X, k)] ⨯ ⊤_ P.C ⟶ X) := by rfl

/-- `constColimitListConst P Λ l` coincides with the image of `addConstNewConst` under the `l`-th
colimit injection (up to the canonical terminal isomorphism). -/
theorem constColimitListConst_eq_inj_newConst (l : ConstList P Λ) :
    constColimitListConst P Λ l =
      (colimTerminalIso (constDiagram P Λ) l).hom ≫
        (directedColimitInj (constDiagram P Λ) l).base.map
          (addConstNewConst P (listProd P l.entries)) ≫
        eqToHom (colimObjMk_constDiagram P Λ l ⟨listProd P l.entries⟩) := by
  rw [constColimitListConst_def, constColimTerminalIso_hom_eq P Λ l, constColimHomMk_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  let f₁ : (⊤_ ((constDiagram P Λ).obj l).C) ⟶ (⟨⊤_ P.C⟩ : ((constDiagram P Λ).obj l).C) :=
    (addConstTerminalIso P (listProd P l.entries)).hom
  let f₂ : (⟨⊤_ P.C⟩ : ((constDiagram P Λ).obj l).C) ⟶ ⟨listProd P l.entries⟩ :=
    AddConstCat.fromBase (A := ⟨⊤_ P.C⟩) (B := ⟨listProd P l.entries⟩) prod.fst
  have hcomp : colimHomMk (constDiagram P Λ) l f₁ ≫ colimHomMk (constDiagram P Λ) l f₂ =
      colimHomMk (constDiagram P Λ) l (f₁ ≫ f₂) :=
    (colimHomMk_comp (constDiagram P Λ) l f₁ f₂).symm
  rw [← Category.assoc (colimHomMk (constDiagram P Λ) l f₁), hcomp]
  congr 2
  have h1 : (addConstTerminalIso P (listProd P l.entries)).hom ≫
      terminal.from (⟨⊤_ P.C⟩ : AddConstCat P (listProd P l.entries)) = 𝟙 _ :=
    terminal.hom_ext _ _
  have h2 : AddConstCat.fromBase (P := P) (X := listProd P l.entries)
      (A := ⟨⊤_ P.C⟩) (B := ⟨listProd P l.entries⟩) prod.fst =
      terminal.from (⟨⊤_ P.C⟩ : AddConstCat P (listProd P l.entries)) ≫
        addConstNewConst P (listProd P l.entries) :=
    (terminal_from_comp_addConstNewConst P (listProd P l.entries) ⟨⊤_ P.C⟩).symm
  change (addConstTerminalIso P (listProd P l.entries)).hom ≫
      AddConstCat.fromBase (P := P) (X := listProd P l.entries)
        (A := ⟨⊤_ P.C⟩) (B := ⟨listProd P l.entries⟩) prod.fst =
      addConstNewConst P (listProd P l.entries)
  rw [h2, ← Category.assoc, h1, Category.id_comp]

/-- Projection compatibility of `constColimitListConst` along a list inclusion `h : l₁ ≤ l₂`. -/
@[simp] theorem constColimitListConst_comp_proj {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    constColimitListConst P Λ l₂ ≫ (constColimitHom P Λ).base.map (listProdProj P h) =
      constColimitListConst P Λ l₁ := by
  let g : constColimObj P Λ (listProd P l₂.entries) ⟶
      constColimObj P Λ (listProd P l₁.entries) :=
    (constColimitHom P Λ).base.map (listProdProj P h)
  have hm : g = constColimHomMk P Λ l₂ (prod.snd ≫ listProdProj P h) :=
    constColimitHom_base_map_eq P Λ l₂ (listProdProj P h)
  have hgoal : constColimitListConst P Λ l₂ ≫ g = constColimitListConst P Λ l₁ := by
    rw [hm, constColimitListConst_def, constColimitListConst_def, Category.assoc,
      constColimHomMk_comp_same, ← constColimHomMk_le P Λ h]
    congr 2
    rw [← Category.assoc, prod.lift_snd, prod.map_fst]
  exact hgoal

/-- Projecting `constColimitListConst P Λ l` onto the coordinate `(X, k) ∈ l.entries` recovers
`constColimitConst P Λ X k`. -/
@[simp] theorem constColimitListConst_comp_coord (l : ConstList P Λ) (X : P.C) (k : Λ)
    (hp : (X, k) ∈ l.entries) :
    constColimitListConst P Λ l ≫
        (constColimitHom P Λ).base.map (listProdCoord P l.entries (X, k) hp) =
      constColimitConst P Λ X k := by
  have hle : ConstList.singleton (X, k) ≤ l := (ConstList.singleton_le_iff (X, k) l).mpr hp
  let g : constColimObj P Λ (listProd P l.entries) ⟶ constColimObj P Λ X :=
    (constColimitHom P Λ).base.map (listProdCoord P l.entries (X, k) hp)
  have hm : g = constColimHomMk P Λ l (prod.snd ≫ listProdCoord P l.entries (X, k) hp) :=
    constColimitHom_base_map_eq P Λ l (listProdCoord P l.entries (X, k) hp)
  have hgoal : constColimitListConst P Λ l ≫ g = constColimitConst P Λ X k := by
    let f₀ : listProd P (ConstList.singleton (X, k)).entries ⨯ ⊤_ P.C ⟶ X := prod.fst ≫ prod.snd
    have hle_eq := constColimHomMk_le P Λ hle f₀
    rw [hm, constColimitListConst_def, constColimitConst_def, Category.assoc,
      constColimHomMk_comp_same]
    refine congrArg ((constColimTerminalIso P Λ).hom ≫ ·) ?_
    refine Eq.trans ?_ hle_eq
    congr 1
    let p : listProd P l.entries ⟶ listProd P [] ⨯ X := listProdProj P hle
    have hps : p ≫ prod.snd = listProdCoord P l.entries (X, k) hp :=
      listProdProj_singleton P (X, k) hle
    change prod.lift prod.fst prod.fst ≫ prod.snd ≫ listProdCoord P l.entries (X, k) hp =
      prod.map p (𝟙 (⊤_ P.C)) ≫
        (prod.fst : (listProd P [] ⨯ X) ⨯ ⊤_ P.C ⟶ listProd P [] ⨯ X) ≫ prod.snd
    rw [← Category.assoc, prod.lift_snd, prod.map_fst_assoc, hps]
  exact hgoal

/-- Reindexing `[(φ, l)]` along the arrow part of `constColimitConst P Λ B d` when
`(B, d) ∉ l.entries` yields `[(φ, (B, d) :: l)]` at `constColimObj P Λ (⊤_ P.C)`. -/
theorem constColimit_reindex_constHom_fiberMk {l : ConstList P Λ} {B : P.C} {d : Λ}
    (hd : (B, d) ∉ l.entries) (φ : P.fiber (listProd P l.entries ⨯ B)) :
    (constColimit P Λ).reindex
        (constColimHomMk P Λ (ConstList.singleton (B, d))
          (prod.fst ≫ prod.snd : listProd P (ConstList.singleton (B, d)).entries ⨯ ⊤_ P.C ⟶ B))
        (constColimFiberMk P Λ l φ) =
      constColimFiberMk P Λ (ConstList.cons (B, d) l hd)
        (P.reindex (prod.fst : (listProd P l.entries ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P l.entries ⨯ B)
          φ) := by
  let lStar := ConstList.cons (B, d) l hd
  have h₁ : ConstList.singleton (B, d) ≤ lStar :=
    (ConstList.singleton_le_iff (B, d) lStar).mpr List.mem_cons_self
  have h₂ : l ≤ lStar := ConstList.le_cons (B, d) l hd
  rw [constColimit_reindex_constColimFiberMk P Λ h₁ h₂]
  have hm :
      prod.lift (prod.fst ≫ listProdProj P h₂)
          (prod.map (listProdProj P h₁) (𝟙 (⊤_ P.C)) ≫
            (prod.fst ≫ prod.snd :
              listProd P (ConstList.singleton (B, d)).entries ⨯ ⊤_ P.C ⟶ B)) =
        (prod.fst : (listProd P l.entries ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P l.entries ⨯ B) := by
    apply prod.hom_ext
    · simp only [prod.lift_fst]
      change prod.fst ≫ listProdProj P (ConstList.le_cons (B, d) l hd) = prod.fst ≫ prod.fst
      rw [listProdProj_le_cons]
      rfl
    · simp only [prod.lift_snd]
      let p1 : listProd P l.entries ⨯ B ⟶ listProd P [] ⨯ B := listProdProj P h₁
      have hproj : p1 ≫ (prod.snd : listProd P [] ⨯ B ⟶ B) = prod.snd :=
        (listProdProj_singleton P (B, d) h₁).trans
          (listProdCoord_head P (B, d) l.entries List.mem_cons_self)
      change prod.map p1 (𝟙 (⊤_ P.C)) ≫
          (prod.fst : (listProd P [] ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P [] ⨯ B) ≫ prod.snd =
        prod.fst ≫ prod.snd
      rw [prod.map_fst_assoc, hproj]
  exact congrArg (constColimFiberMk P Λ lStar) (congrArg (fun g ↦ P.reindex g φ) hm)

/-- Reindexing `[(φ, l)]` along `constColimitConst P Λ B d` when `(B, d) ∉ l.entries` produces
`[(φ, (B, d) :: l)]` at `⊤_ (constColimit P Λ).C`. -/
theorem constColimit_reindex_constColimitConst {l : ConstList P Λ} {B : P.C} {d : Λ}
    (hd : (B, d) ∉ l.entries) (φ : P.fiber (listProd P l.entries ⨯ B)) :
    (constColimit P Λ).reindex (constColimitConst P Λ B d) (constColimFiberMk P Λ l φ) =
      (constColimit P Λ).reindex (constColimTerminalIso P Λ).hom
        (constColimFiberMk P Λ (ConstList.cons (B, d) l hd)
          (P.reindex (prod.fst : (listProd P l.entries ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P l.entries ⨯ B)
            φ)) := by
  rw [constColimitConst_def, (constColimit P Λ).reindex_comp]
  exact congrArg ((constColimit P Λ).reindex (constColimTerminalIso P Λ).hom)
    (constColimit_reindex_constHom_fiberMk P Λ hd φ)

/-- Reindexing `(constColimitHom P Λ).app (listProd P l.entries) ψ` along
`constColimitListConst P Λ l` produces `[(P.reindex prod.fst ψ, l)]` at `⊤_ (constColimit P Λ).C`.
-/
theorem constColimit_reindex_constColimitListConst (l : ConstList P Λ)
    (ψ : P.fiber (listProd P l.entries)) :
    (constColimit P Λ).reindex (constColimitListConst P Λ l)
        ((constColimitHom P Λ).app (listProd P l.entries) ψ) =
      (constColimit P Λ).reindex (constColimTerminalIso P Λ).hom
        (constColimFiberMk P Λ l
          (P.reindex (prod.fst : listProd P l.entries ⨯ ⊤_ P.C ⟶ listProd P l.entries) ψ)) := by
  rw [constColimitHom_app_eq P Λ l, constColimitListConst_def, (constColimit P Λ).reindex_comp,
    constColimit_reindex_constColimFiberMk_same, ← P.reindex_comp, prod.lift_snd]

end CanonicalConstants

/-! ### Universal property of `constColimit P Λ` (Remark 3.8) -/

section UniversalProperty

variable (P : Doctrine.{u, v, w}) (Λ : Type uL)

/-- Extensionality for `evalConstList`: any morphism `u : ⊤_ D ⟶ H.obj (listProd P l)` whose
postcompositions with `H.map (listProdCoord P l p hp)` agree with `c p` equals
`evalConstList P H c l`. -/
theorem evalConstList_ext {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : ∀ p : P.C × Λ, ⊤_ D ⟶ H.obj p.1)
    {l : List (P.C × Λ)} (hnd : l.Nodup) {u : ⊤_ D ⟶ H.obj (listProd P l)}
    (hu : ∀ p (hp : p ∈ l), u ≫ H.map (listProdCoord P l p hp) = c p) :
    u = evalConstList P H c l := by
  induction l with
  | nil =>
    exact (cancel_mono (terminalComparison H)).mp (terminal.hom_ext _ _)
  | cons q l ih =>
    apply (cancel_mono (prodComparison H (listProd P l) q.1)).mp
    apply prod.hom_ext
    · rw [evalConstList_cons, Category.assoc, Category.assoc, Category.assoc,
        IsIso.inv_hom_id_assoc, prod.lift_fst, prodComparison_fst]
      apply ih (List.nodup_cons.mp hnd).2
      intro p hp
      rw [Category.assoc, ← H.map_comp, ← listProdCoord_tail_of_nodup P q p l hnd hp]
      exact hu p (List.mem_cons_of_mem q hp)
    · rw [evalConstList_cons, Category.assoc, Category.assoc, Category.assoc,
        IsIso.inv_hom_id_assoc, prod.lift_snd, prodComparison_snd]
      simpa only [listProdCoord_head] using hu q List.mem_cons_self

variable (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
  (c : (X : P.C) → Λ → (⊤_ R.C ⟶ H.base.obj X))

/-- Product tuple `⊤_ R.C ⟶ H.base.obj (listProd P l.entries)` assembling the chosen constants
`c X k` for a constant list `l`. -/
def listConstTuple (l : ConstList P Λ) : ⊤_ R.C ⟶ H.base.obj (listProd P l.entries) :=
  evalConstList P H.base (fun p ↦ c p.1 p.2) l.entries

theorem listConstTuple_def (l : ConstList P Λ) :
    listConstTuple P Λ R H c l = evalConstList P H.base (fun p ↦ c p.1 p.2) l.entries := by rfl

@[simp] theorem listConstTuple_comp_map_coord (l : ConstList P Λ) (X : P.C) (k : Λ)
    (hp : (X, k) ∈ l.entries) :
    listConstTuple P Λ R H c l ≫ H.base.map (listProdCoord P l.entries (X, k) hp) = c X k :=
  evalConstList_comp_map_coord P H.base (fun p ↦ c p.1 p.2) l.entries (X, k) hp

@[simp] theorem listConstTuple_comp_map_proj {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    listConstTuple P Λ R H c l₂ ≫ H.base.map (listProdProj P h) = listConstTuple P Λ R H c l₁ :=
  evalConstList_comp_map_proj P H.base (fun p ↦ c p.1 p.2) h

/-- The `l`-th cocone leg `addConst P (listProd P l.entries) ⟶ R` induced by `H : P → R` and `c`.
-/
def constColimitCoconeHom (l : ConstList P Λ) :
    Doctrine.Hom (addConst P (listProd P l.entries)) R :=
  addConstDesc P (listProd P l.entries) H (listConstTuple P Λ R H c l)

theorem constColimitCoconeHom_def (l : ConstList P Λ) :
    constColimitCoconeHom P Λ R H c l =
      addConstDesc P (listProd P l.entries) H (listConstTuple P Λ R H c l) := by rfl

/-- Cocone compatibility of `constColimitCoconeHom` along `constDiagram P Λ`. -/
theorem constColimitCoconeHom_compat {l₁ l₂ : ConstList P Λ} (h : l₁ ≤ l₂) :
    ((constDiagram P Λ).map (homOfLE h)).comp (constColimitCoconeHom P Λ R H c l₂) =
      constColimitCoconeHom P Λ R H c l₁ :=
  constDiagramMap_comp_addConstDesc P H (fun p ↦ c p.1 p.2) h

/-- The universal doctrine morphism `constColimit P Λ ⟶ R` extending `H : P → R` along a family
of constants `c : (X : P.C) → Λ → (⊤_ R.C ⟶ H.base.obj X)`. -/
def constColimitExtend : Doctrine.Hom (constColimit P Λ) R :=
  directedColimitDesc (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c)

/-- The mediating functor `constColimitExtendBase` preserves finite products. -/
instance preservesFiniteProducts_constColimitExtend :
    PreservesFiniteProducts (constColimitExtend P Λ R H c).base :=
  (constColimitExtend P Λ R H c).preservesFiniteProducts

theorem constColimitExtend_def :
    constColimitExtend P Λ R H c =
      directedColimitDesc (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
        (constColimitCoconeHom_compat P Λ R H c) := by rfl

/-- Object action of `constColimitExtend P Λ R H c`. -/
@[simp] theorem constColimitExtend_base_obj (A : P.C) :
    (constColimitExtend P Λ R H c).base.obj (constColimObj P Λ A) = H.base.obj A :=
  directedColimitDesc_base_obj (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) ConstList.nil ⟨A⟩

/-- Factorization of `constColimitExtend` on each colimit injection `l`. -/
@[simp] theorem directedColimitInj_comp_constColimitExtend (l : ConstList P Λ) :
    (directedColimitInj (constDiagram P Λ) l).comp (constColimitExtend P Λ R H c) =
      constColimitCoconeHom P Λ R H c l :=
  directedColimitInj_comp_desc (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) l

/-- Precomposing `constColimitExtend P Λ R H c` with `constColimitHom P Λ` recovers `H`. -/
@[simp] theorem constColimitHom_comp_extend :
    (constColimitHom P Λ).comp (constColimitExtend P Λ R H c) = H := by
  let ι0 : Doctrine.Hom (addConst P (⊤_ P.C)) (constColimit P Λ) :=
    directedColimitInj (constDiagram P Λ) ConstList.nil
  have hinj : ι0.comp (constColimitExtend P Λ R H c) =
      constColimitCoconeHom P Λ R H c ConstList.nil :=
    directedColimitInj_comp_constColimitExtend P Λ R H c ConstList.nil
  calc (constColimitHom P Λ).comp (constColimitExtend P Λ R H c)
      = ((addConstHom P (⊤_ P.C)).comp ι0).comp (constColimitExtend P Λ R H c) := rfl
    _ = (addConstHom P (⊤_ P.C)).comp (ι0.comp (constColimitExtend P Λ R H c)) :=
        Doctrine.Hom.comp_assoc _ _ _
    _ = (addConstHom P (⊤_ P.C)).comp (constColimitCoconeHom P Λ R H c ConstList.nil) := by
        rw [hinj]
    _ = H := addConstHom_comp_addConstDesc P (⊤_ P.C) H (listConstTuple P Λ R H c ConstList.nil)

/-- Explicit action of `constColimitExtend P Λ R H c` on an arrow class `constColimHomMk P Λ l f`.
-/
theorem constColimitExtend_base_map (l : ConstList P Λ) {A B : P.C}
    (f : listProd P l.entries ⨯ A ⟶ B) :
    (constColimitExtend P Λ R H c).base.map (constColimHomMk P Λ l f) =
      eqToHom (constColimitExtend_base_obj P Λ R H c A) ≫
        addConstSubst (listProd P l.entries) H (listConstTuple P Λ R H c l) A ≫
        H.base.map f ≫
        eqToHom (constColimitExtend_base_obj P Λ R H c B).symm := by
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  let B' : ((constDiagram P Λ).obj l).C := ⟨B⟩
  let f' : A' ⟶ B' := AddConstCat.fromBase (A := ⟨A⟩) (B := ⟨B⟩) f
  have hA : colimObjMk (constDiagram P Λ) l A' = constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l ⟨A⟩
  have hB : colimObjMk (constDiagram P Λ) l B' = constColimObj P Λ B :=
    colimObjMk_constDiagram P Λ l ⟨B⟩
  have hA_ext : (constColimitExtend P Λ R H c).base.obj (colimObjMk (constDiagram P Λ) l A') =
      H.base.obj A :=
    directedColimitDesc_base_obj (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
      (constColimitCoconeHom_compat P Λ R H c) l A'
  have hB_ext : (constColimitExtend P Λ R H c).base.obj (colimObjMk (constDiagram P Λ) l B') =
      H.base.obj B :=
    directedColimitDesc_base_obj (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
      (constColimitCoconeHom_compat P Λ R H c) l B'
  have hmap : (constColimitExtend P Λ R H c).base.map (colimHomMk (constDiagram P Λ) l f') =
      eqToHom hA_ext ≫
        (addConstSubst (listProd P l.entries) H (listConstTuple P Λ R H c l) A ≫ H.base.map f) ≫
        eqToHom hB_ext.symm :=
    directedColimitDesc_base_map (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
      (constColimitCoconeHom_compat P Λ R H c) l f'
  change (constColimitExtend P Λ R H c).base.map
      (eqToHom hA.symm ≫ colimHomMk (constDiagram P Λ) l f' ≫ eqToHom hB) = _
  rw [(constColimitExtend P Λ R H c).base.map_comp,
    (constColimitExtend P Λ R H c).base.map_comp, eqToHom_map, eqToHom_map, hmap]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Explicit action of `constColimitExtend P Λ R H c` on a fiber element
`constColimFiberMk P Λ l φ`. -/
theorem constColimitExtend_fiberMk (l : ConstList P Λ) {A : P.C}
    (φ : P.fiber (listProd P l.entries ⨯ A)) :
    (constColimitExtend P Λ R H c).app (constColimObj P Λ A) (constColimFiberMk P Λ l φ) =
      R.reindex
        (eqToHom (constColimitExtend_base_obj P Λ R H c A) ≫
          addConstSubst (listProd P l.entries) H (listConstTuple P Λ R H c l) A)
        (H.app (listProd P l.entries ⨯ A) φ) := by
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  have hA : colimObjMk (constDiagram P Λ) l A' = constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l ⟨A⟩
  have hA_ext : (constColimitExtend P Λ R H c).base.obj (colimObjMk (constDiagram P Λ) l A') =
      H.base.obj A :=
    directedColimitDesc_base_obj (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
      (constColimitCoconeHom_compat P Λ R H c) l A'
  have happ : (constColimitExtend P Λ R H c).app (colimObjMk (constDiagram P Λ) l A')
        (colimFiberMk (constDiagram P Λ) l A' φ) =
      R.reindex (eqToHom hA_ext)
        (R.reindex (addConstSubst (listProd P l.entries) H (listConstTuple P Λ R H c l) A)
          (H.app (listProd P l.entries ⨯ A) φ)) :=
    directedColimitDesc_app (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
      (constColimitCoconeHom_compat P Λ R H c) l A' φ
  change (constColimitExtend P Λ R H c).app (constColimObj P Λ A)
      ((constColimit P Λ).reindex (eqToHom hA.symm)
        (colimFiberMk (constDiagram P Λ) l A' φ)) = _
  rw [(constColimitExtend P Λ R H c).app_reindex, happ, ← R.reindex_comp, ← R.reindex_comp,
    eqToHom_map, eqToHom_trans]

/-- Action of `constColimitExtend P Λ R H c` on the tuple constant `constColimitListConst P Λ l`. -/
theorem constColimitExtend_listConst (l : ConstList P Λ) :
    (constColimitExtend P Λ R H c).base.map (constColimitListConst P Λ l) ≫
        eqToHom (constColimitExtend_base_obj P Λ R H c (listProd P l.entries)) =
      terminalComparison (constColimitExtend P Λ R H c).base ≫ listConstTuple P Λ R H c l := by
  let leg : Doctrine.Hom ((constDiagram P Λ).obj l) R := constColimitCoconeHom P Λ R H c l
  let T : ((constDiagram P Λ).obj l).C := ⊤_ ((constDiagram P Λ).obj l).C
  let A : ((constDiagram P Λ).obj l).C := ⟨listProd P l.entries⟩
  let f₀ : T ⟶ A := addConstNewConst P (listProd P l.entries)
  have hA : colimObjMk (constDiagram P Λ) l A = constColimObj P Λ (listProd P l.entries) :=
    colimObjMk_constDiagram P Λ l ⟨listProd P l.entries⟩
  have hT : (constColimitExtend P Λ R H c).base.obj (colimObjMk (constDiagram P Λ) l T) =
      leg.base.obj T :=
    directedColimitDesc_base_obj (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
      (constColimitCoconeHom_compat P Λ R H c) l T
  have hA_ext : (constColimitExtend P Λ R H c).base.obj (colimObjMk (constDiagram P Λ) l A) =
      H.base.obj (listProd P l.entries) :=
    directedColimitDesc_base_obj (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
      (constColimitCoconeHom_compat P Λ R H c) l A
  let f₀_eval : leg.base.obj T ⟶ H.base.obj (listProd P l.entries) := leg.base.map f₀
  have hmap : (constColimitExtend P Λ R H c).base.map (colimHomMk (constDiagram P Λ) l f₀) =
      eqToHom hT ≫ f₀_eval ≫ eqToHom hA_ext.symm :=
    directedColimitDesc_base_map (constDiagram P Λ) R (constColimitCoconeHom P Λ R H c)
      (constColimitCoconeHom_compat P Λ R H c) l f₀
  have hnew : f₀_eval = terminalComparison leg.base ≫ listConstTuple P Λ R H c l :=
    addConstDesc_map_newConst P (listProd P l.entries) H (listConstTuple P Λ R H c l)
  have hcomp :
      (constColimitExtend P Λ R H c).base.map (colimTerminalIso (constDiagram P Λ) l).hom ≫
        eqToHom hT ≫ terminalComparison leg.base =
      terminalComparison (constColimitExtend P Λ R H c).base :=
    terminal.hom_ext _ _
  have hlc : constColimitListConst P Λ l =
      (colimTerminalIso (constDiagram P Λ) l).hom ≫
        colimHomMk (constDiagram P Λ) l f₀ ≫ eqToHom hA :=
    constColimitListConst_eq_inj_newConst P Λ l
  rw [hlc, (constColimitExtend P Λ R H c).base.map_comp,
    (constColimitExtend P Λ R H c).base.map_comp, eqToHom_map, hmap, hnew]
  let g₁ : (constColimitExtend P Λ R H c).base.obj (⊤_ (constColimit P Λ).C) ⟶ leg.base.obj T :=
    (constColimitExtend P Λ R H c).base.map (colimTerminalIso (constDiagram P Λ) l).hom ≫
      eqToHom hT
  let g₂ : leg.base.obj T ⟶ H.base.obj (listProd P l.entries) :=
    terminalComparison leg.base ≫ listConstTuple P Λ R H c l
  have h1 : eqToHom hA_ext.symm ≫
      eqToHom (congrArg (constColimitExtend P Λ R H c).base.obj hA) ≫
      eqToHom (constColimitExtend_base_obj P Λ R H c (listProd P l.entries)) =
      𝟙 (H.base.obj (listProd P l.entries)) := by
    simp only [eqToHom_trans, eqToHom_refl]
  have h2 : (g₂ ≫ eqToHom hA_ext.symm) ≫
      eqToHom (congrArg (constColimitExtend P Λ R H c).base.obj hA) ≫
      eqToHom (constColimitExtend_base_obj P Λ R H c (listProd P l.entries)) = g₂ := by
    rw [Category.assoc, h1, Category.comp_id]
  have h3 : g₁ ≫ g₂ =
      terminalComparison (constColimitExtend P Λ R H c).base ≫ listConstTuple P Λ R H c l := by
    dsimp only [g₁, g₂]
    rw [Category.assoc, ← Category.assoc (eqToHom hT), ← Category.assoc, hcomp]
  calc
    ((constColimitExtend P Λ R H c).base.map (colimTerminalIso (constDiagram P Λ) l).hom ≫
        (eqToHom hT ≫ g₂ ≫ eqToHom hA_ext.symm) ≫
          eqToHom (congrArg (constColimitExtend P Λ R H c).base.obj hA)) ≫
        eqToHom (constColimitExtend_base_obj P Λ R H c (listProd P l.entries))
      = g₁ ≫ (g₂ ≫ eqToHom hA_ext.symm) ≫
          eqToHom (congrArg (constColimitExtend P Λ R H c).base.obj hA) ≫
          eqToHom (constColimitExtend_base_obj P Λ R H c (listProd P l.entries)) := by
            dsimp only [g₁]
            simp only [Category.assoc]
    _ = g₁ ≫ g₂ := by rw [h2]
    _ = terminalComparison (constColimitExtend P Λ R H c).base ≫
        listConstTuple P Λ R H c l := h3

/-- Inverse `terminalComparison` form of `constColimitExtend_listConst`. -/
theorem inv_terminalComparison_comp_constColimitExtend_listConst (l : ConstList P Λ) :
    inv (terminalComparison (constColimitExtend P Λ R H c).base) ≫
        (constColimitExtend P Λ R H c).base.map (constColimitListConst P Λ l) ≫
        eqToHom (constColimitExtend_base_obj P Λ R H c (listProd P l.entries)) =
      listConstTuple P Λ R H c l := by
  rw [constColimitExtend_listConst, IsIso.inv_hom_id_assoc]

/-- Action of `constColimitExtend P Λ R H c` on each individual constant
`constColimitConst P Λ X k`. -/
theorem constColimitExtend_const (X : P.C) (k : Λ) :
    (constColimitExtend P Λ R H c).base.map (constColimitConst P Λ X k) ≫
        eqToHom (constColimitExtend_base_obj P Λ R H c X) =
      terminalComparison (constColimitExtend P Λ R H c).base ≫ c X k := by
  let l := ConstList.singleton (P := P) (X, k)
  have hmem : (X, k) ∈ l.entries := List.mem_cons_self
  let u : ⊤_ (constColimit P Λ).C ⟶ constColimObj P Λ (listProd P l.entries) :=
    constColimitListConst P Λ l
  let v : constColimObj P Λ (listProd P l.entries) ⟶ constColimObj P Λ X :=
    (constColimitHom P Λ).base.map (listProdCoord P l.entries (X, k) hmem)
  have hconst : constColimitConst P Λ X k = u ≫ v :=
    (constColimitListConst_comp_coord P Λ l X k hmem).symm
  have hmap_rev := hom_eq_comp_map (constColimitHom_comp_extend P Λ R H c).symm
    (listProdCoord P l.entries (X, k) hmem)
  have hmap :
      (constColimitExtend P Λ R H c).base.map v ≫
          eqToHom (constColimitExtend_base_obj P Λ R H c X) =
        eqToHom (constColimitExtend_base_obj P Λ R H c (listProd P l.entries)) ≫
          H.base.map (listProdCoord P l.entries (X, k) hmem) := by
    have hmap_rev' :
        H.base.map (listProdCoord P l.entries (X, k) hmem) =
          eqToHom (constColimitExtend_base_obj P Λ R H c (listProd P l.entries)).symm ≫
            (constColimitExtend P Λ R H c).base.map v ≫
            eqToHom (constColimitExtend_base_obj P Λ R H c X) := hmap_rev
    rw [hmap_rev']
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hconst, (constColimitExtend P Λ R H c).base.map_comp, Category.assoc, hmap,
    ← Category.assoc, constColimitExtend_listConst, Category.assoc, listConstTuple_comp_map_coord]

/-- Inverse `terminalComparison` form of `constColimitExtend_const`. -/
theorem inv_terminalComparison_comp_constColimitExtend_const (X : P.C) (k : Λ) :
    inv (terminalComparison (constColimitExtend P Λ R H c).base) ≫
        (constColimitExtend P Λ R H c).base.map (constColimitConst P Λ X k) ≫
        eqToHom (constColimitExtend_base_obj P Λ R H c X) =
      c X k := by
  rw [constColimitExtend_const, IsIso.inv_hom_id_assoc]

/-- Strict uniqueness of `constColimitExtend P Λ R H c`: any doctrine morphism
`G : constColimit P Λ → R` agreeing with `H` on `constColimitHom P Λ` and with `c` on every
`constColimitConst P Λ X k` equals `constColimitExtend P Λ R H c`. -/
theorem constColimitExtend_unique (G : Doctrine.Hom (constColimit P Λ) R)
    (hcomp : (constColimitHom P Λ).comp G = H)
    (hconst : ∀ (X : P.C) (k : Λ),
      G.base.map (constColimitConst P Λ X k) ≫
          eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp) =
        terminalComparison G.base ≫ c X k) :
    G = constColimitExtend P Λ R H c := by
  have : PreservesFiniteProducts G.base := G.preservesFiniteProducts
  rw [constColimitExtend_def]
  apply directedColimitDesc_unique
  intro l
  rw [constColimitCoconeHom_def]
  let ψ : Doctrine.Hom (addConst P (listProd P l.entries)) R :=
    (directedColimitInj (constDiagram P Λ) l).comp G
  have hcomp_l : (addConstHom P (listProd P l.entries)).comp ψ = H :=
    (Doctrine.Hom.comp_assoc (addConstHom P (listProd P l.entries))
        (directedColimitInj (constDiagram P Λ) l) G).symm.trans
      ((congrArg (·.comp G) (addConstHom_comp_directedColimitInj P Λ l)).trans hcomp)
  apply addConstDesc_eq P (listProd P l.entries) H (listConstTuple P Λ R H c l) ψ hcomp_l
  have hobj : G.base.obj (constColimObj P Λ (listProd P l.entries)) =
      H.base.obj (listProd P l.entries) :=
    congrArg (fun ξ ↦ ξ.base.obj (listProd P l.entries)) hcomp
  have hψ_eq : ψ.base.map (addConstNewConst P (listProd P l.entries)) ≫
      eqToHom (congrArg (fun ξ ↦ ξ.base.obj (listProd P l.entries)) hcomp_l) =
      G.base.map (colimTerminalIso (constDiagram P Λ) l).inv ≫
        G.base.map (constColimitListConst P Λ l) ≫ eqToHom hobj := by
    let A : ((constDiagram P Λ).obj l).C := ⟨listProd P l.entries⟩
    let f₀ : (⊤_ ((constDiagram P Λ).obj l).C) ⟶ A :=
      addConstNewConst P (listProd P l.entries)
    have hA : colimObjMk (constDiagram P Λ) l A = constColimObj P Λ (listProd P l.entries) :=
      colimObjMk_constDiagram P Λ l ⟨listProd P l.entries⟩
    have hlc : constColimitListConst P Λ l =
        (colimTerminalIso (constDiagram P Λ) l).hom ≫
          colimHomMk (constDiagram P Λ) l f₀ ≫ eqToHom hA :=
      constColimitListConst_eq_inj_newConst P Λ l
    rw [hlc, G.base.map_comp, G.base.map_comp, eqToHom_map]
    simp only [Category.assoc, ← G.base.map_comp_assoc, Iso.inv_hom_id_assoc]
    have heq : eqToHom (congrArg G.base.obj hA) ≫ eqToHom hobj =
        eqToHom (congrArg (fun ξ ↦ ξ.base.obj (listProd P l.entries)) hcomp_l) :=
      eqToHom_trans _ _
    rw [heq]
    rfl
  have hterm : G.base.map (colimTerminalIso (constDiagram P Λ) l).inv ≫
      terminalComparison G.base = terminalComparison ψ.base :=
    terminal.hom_ext _ _
  have hgoal :
      G.base.map (colimTerminalIso (constDiagram P Λ) l).inv ≫
        G.base.map (constColimitListConst P Λ l) ≫ eqToHom hobj =
      (G.base.map (colimTerminalIso (constDiagram P Λ) l).inv ≫
        terminalComparison G.base) ≫ listConstTuple P Λ R H c l := by
    rw [Category.assoc]
    congr 1
    have hu : inv (terminalComparison G.base) ≫
        G.base.map (constColimitListConst P Λ l) ≫ eqToHom hobj =
        listConstTuple P Λ R H c l := by
      rw [listConstTuple_def]
      apply evalConstList_ext P Λ H.base (fun p ↦ c p.1 p.2) l.nodup
      intro p hp
      rcases p with ⟨X, k⟩
      let u : ⊤_ (constColimit P Λ).C ⟶ constColimObj P Λ (listProd P l.entries) :=
        constColimitListConst P Λ l
      let v : constColimObj P Λ (listProd P l.entries) ⟶ constColimObj P Λ X :=
        (constColimitHom P Λ).base.map (listProdCoord P l.entries (X, k) hp)
      have hmap : H.base.map (listProdCoord P l.entries (X, k) hp) =
          eqToHom hobj.symm ≫ G.base.map v ≫
            eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp) :=
        hom_eq_comp_map hcomp.symm (listProdCoord P l.entries (X, k) hp)
      rw [Category.assoc, Category.assoc]
      change inv (terminalComparison G.base) ≫
          G.base.map u ≫ eqToHom hobj ≫ H.base.map (listProdCoord P l.entries (X, k) hp) = c X k
      rw [hmap, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← G.base.map_comp_assoc]
      have hcoord : u ≫ v = constColimitConst P Λ X k :=
        constColimitListConst_comp_coord P Λ l X k hp
      rw [hcoord, hconst X k, IsIso.inv_hom_id_assoc]
    rw [← hu, IsIso.hom_inv_id_assoc]
  exact hψ_eq.trans (hgoal.trans (congrArg (· ≫ listConstTuple P Λ R H c l) hterm))

/-- Existence and strict uniqueness form of the construction. -/
theorem constColimitExtend_existsUnique :
    ∃! G : Doctrine.Hom (constColimit P Λ) R,
      ∃ hcomp : (constColimitHom P Λ).comp G = H,
        ∀ (X : P.C) (k : Λ),
          G.base.map (constColimitConst P Λ X k) ≫
              eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp) =
            terminalComparison G.base ≫ c X k := by
  refine ⟨constColimitExtend P Λ R H c,
    ⟨constColimitHom_comp_extend P Λ R H c, fun X k ↦ constColimitExtend_const P Λ R H c X k⟩,
    ?_⟩
  rintro G ⟨hcomp, hconst⟩
  exact constColimitExtend_unique P Λ R H c G hcomp hconst

/-! #### Preservation of additional structures by cocone legs `constColimitCoconeHom` -/

theorem constColimitCoconeHom_isPrimary [P.IsPrimary] [R.IsPrimary] (hH : H.IsPrimary)
    (l : ConstList P Λ) : (constColimitCoconeHom P Λ R H c l).IsPrimary :=
  addConstDesc_isPrimary P (listProd P l.entries) H (listConstTuple P Λ R H c l) hH

theorem constColimitCoconeHom_hasBot [P.HasBot] [R.HasBot] (hH : H.HasBot)
    (l : ConstList P Λ) : (constColimitCoconeHom P Λ R H c l).HasBot :=
  addConstDesc_hasBot P (listProd P l.entries) H (listConstTuple P Λ R H c l) hH

theorem constColimitCoconeHom_isBounded [P.IsBounded] [R.IsBounded] (hH : H.IsBounded)
    (l : ConstList P Λ) : (constColimitCoconeHom P Λ R H c l).IsBounded :=
  addConstDesc_isBounded P (listProd P l.entries) H (listConstTuple P Λ R H c l) hH

theorem constColimitCoconeHom_hasFiniteJoins [P.HasFiniteJoins] [R.HasFiniteJoins]
    (hH : H.HasFiniteJoins) (l : ConstList P Λ) :
    (constColimitCoconeHom P Λ R H c l).HasFiniteJoins :=
  addConstDesc_hasFiniteJoins P (listProd P l.entries) H (listConstTuple P Λ R H c l) hH

theorem constColimitCoconeHom_isImplicative [P.IsImplicative] [R.IsImplicative]
    (hH : H.IsImplicative) (l : ConstList P Λ) :
    (constColimitCoconeHom P Λ R H c l).IsImplicative :=
  addConstDesc_isImplicative P (listProd P l.entries) H (listConstTuple P Λ R H c l) hH

theorem constColimitCoconeHom_isHeyting [P.IsHeyting] [R.IsHeyting] (hH : H.IsHeyting)
    (l : ConstList P Λ) : (constColimitCoconeHom P Λ R H c l).IsHeyting :=
  addConstDesc_isHeyting P (listProd P l.entries) H (listConstTuple P Λ R H c l) hH

theorem constColimitCoconeHom_isBoolean [P.IsBoolean] [R.IsBoolean] (hH : H.IsBoolean)
    (l : ConstList P Λ) : (constColimitCoconeHom P Λ R H c l).IsBoolean :=
  addConstDesc_isBoolean P (listProd P l.entries) H (listConstTuple P Λ R H c l) hH

theorem constColimitCoconeHom_isElementary [P.IsElementary] [R.IsElementary]
    (hH : H.IsElementary) (l : ConstList P Λ) :
    (constColimitCoconeHom P Λ R H c l).IsElementary :=
  addConstDesc_isElementary P (listProd P l.entries) H (listConstTuple P Λ R H c l) hH

theorem constColimitCoconeHom_isExistential [P.IsExistential] [R.IsExistential]
    (hH : H.IsExistential) (l : ConstList P Λ) :
    (constColimitCoconeHom P Λ R H c l).IsExistential :=
  addConstDesc_isExistential P (listProd P l.entries) H (listConstTuple P Λ R H c l) hH

theorem constColimitCoconeHom_isUniversal [P.IsUniversal] [R.IsUniversal]
    (hH : H.IsUniversal) (l : ConstList P Λ) :
    (constColimitCoconeHom P Λ R H c l).IsUniversal :=
  addConstDesc_isUniversal P (listProd P l.entries) H (listConstTuple P Λ R H c l) hH

end UniversalProperty

end Papers.arxiv_2310_08374
