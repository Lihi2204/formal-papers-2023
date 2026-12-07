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
# Object-Dependent Constant Colimit `depConstColimit P Λ` (Remark 3.9)

This module formalizes Remark 3.9 of Francesca Guffanti, "Rich doctrines and Henkin's Theorem"
(`arXiv:2310.08374v2`), constructing the directed colimit doctrine `depConstColimit P Λ` obtained
by freely adjoining a family of constants indexed by an object-dependent family `Λ : P.C → Type uL`
and establishing its universal property.

## Main declarations

- `evalDepConstList`, `evalDepConstList_comp_map_coord`, `evalDepConstList_ext`,
  `evalDepConstList_comp_map_proj`, `depConstDiagramMap_comp_addConstDesc`: evaluation of an
  object-dependent constant family on finite lists and cocone compatibility along
  `depConstDiagram P Λ`.
- `depConstColimit`, `depConstColimitHom`, `depConstColimObj`, `depConstColimObjEquiv`: the
  colimit doctrine, canonical inclusion morphism, and identification of base objects with `P.C`.
- `depConstColimitListConst`, `depConstColimitConst`, `depConstColimitListConst_comp_proj`,
  `depConstColimitListConst_comp_coord`: canonical tuple and individual adjoined constants.
- `depConstColimitCoconeHom`, `depConstColimitExtend`, `depConstColimitHom_comp_extend`,
  `depConstColimitExtend_listConst`, `depConstColimitExtend_const`,
  `depConstColimitExtend_unique`, `depConstColimitExtend_existsUnique`: the universal property of
  `depConstColimit P Λ` (Remark 3.9).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w uL u' v' w'

/-! ### Remark 3.9: Object-dependent cardinal variant `depConstColimit P Λ` -/

section DependentColimit

variable (P : Doctrine.{u, v, w}) (Λ : P.C → Type uL)

/-- Evaluate a dependent family of constants `c : ∀ X, Λ X → (⊤_ D ⟶ H.obj X)` on a dependent
constant list `l` to obtain a morphism `⊤_ D ⟶ H.obj (depListProd P l)`. -/
def evalDepConstList {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : (X : P.C) → Λ X → (⊤_ D ⟶ H.obj X)) :
    (l : List (Σ X : P.C, Λ X)) → (⊤_ D ⟶ H.obj (depListProd P l))
  | [] => inv (terminalComparison H)
  | p :: l =>
    prod.lift (evalDepConstList H c l) (c p.1 p.2) ≫
      inv (prodComparison H (depListProd P l) p.1)

@[simp] theorem evalDepConstList_nil {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : (X : P.C) → Λ X → (⊤_ D ⟶ H.obj X)) :
    evalDepConstList P Λ H c [] = inv (terminalComparison H) := by rfl

@[simp] theorem evalDepConstList_cons {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : (X : P.C) → Λ X → (⊤_ D ⟶ H.obj X))
    (p : Σ X : P.C, Λ X) (l : List (Σ X : P.C, Λ X)) :
    evalDepConstList P Λ H c (p :: l) =
      prod.lift (evalDepConstList P Λ H c l) (c p.1 p.2) ≫
        inv (prodComparison H (depListProd P l) p.1) := by rfl

@[simp] theorem evalDepConstList_comp_map_coord {D : Type u'} [Category.{v'} D]
    [HasFiniteProducts D] (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : (X : P.C) → Λ X → (⊤_ D ⟶ H.obj X)) :
    ∀ (l : List (Σ X : P.C, Λ X)) (p : Σ X : P.C, Λ X) (hp : p ∈ l),
      evalDepConstList P Λ H c l ≫ H.map (depListProdCoord P l p hp) = c p.1 p.2
  | [], _, hp => absurd hp List.not_mem_nil
  | q :: l, p, hp => by
    by_cases hpq : p = q
    · subst hpq
      rw [evalDepConstList_cons, depListProdCoord_head, Category.assoc,
        inv_prodComparison_map_snd, prod.lift_snd]
    · rw [evalDepConstList_cons, depListProdCoord_tail P q p l hpq hp, H.map_comp,
        Category.assoc, inv_prodComparison_map_fst_assoc, prod.lift_fst_assoc]
      exact evalDepConstList_comp_map_coord H c l p ((List.mem_cons.mp hp).resolve_left hpq)

theorem evalDepConstList_ext {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : (X : P.C) → Λ X → (⊤_ D ⟶ H.obj X))
    {l : List (Σ X : P.C, Λ X)} (hnd : l.Nodup) {u : ⊤_ D ⟶ H.obj (depListProd P l)}
    (hu : ∀ p (hp : p ∈ l), u ≫ H.map (depListProdCoord P l p hp) = c p.1 p.2) :
    u = evalDepConstList P Λ H c l := by
  induction l with
  | nil => exact (cancel_mono (terminalComparison H)).mp (terminal.hom_ext _ _)
  | cons q l ih =>
    apply (cancel_mono (prodComparison H (depListProd P l) q.1)).mp
    apply prod.hom_ext
    · simp only [evalDepConstList_cons, Category.assoc, IsIso.inv_hom_id_assoc, prod.lift_fst]
      rw [prodComparison_fst]
      apply ih (List.nodup_cons.mp hnd).2
      intro p hp
      rw [Category.assoc, ← H.map_comp, ← depListProdCoord_tail_of_nodup P q p l hnd hp]
      exact hu p (List.mem_cons_of_mem q hp)
    · simp only [evalDepConstList_cons, Category.assoc, IsIso.inv_hom_id_assoc, prod.lift_snd]
      rw [prodComparison_snd]
      simpa only [depListProdCoord_head] using hu q List.mem_cons_self

@[simp] theorem evalDepConstList_comp_map_proj {D : Type u'} [Category.{v'} D]
    [HasFiniteProducts D] (H : P.C ⥤ D) [PreservesFiniteProducts H]
    (c : (X : P.C) → Λ X → (⊤_ D ⟶ H.obj X))
    {l₁ l₂ : DepConstList P Λ} (h : l₁ ≤ l₂) :
    evalDepConstList P Λ H c l₂.entries ≫ H.map (depListProdProj P h) =
      evalDepConstList P Λ H c l₁.entries := by
  apply evalDepConstList_ext P Λ H c l₁.nodup
  intro p hp
  rw [Category.assoc, ← H.map_comp, depListProdProj_comp_coord, evalDepConstList_comp_map_coord]

/-- Cocone compatibility for `addConstDesc` evaluated on a dependent family of constants along
`depConstDiagram P Λ`. -/
theorem depConstDiagramMap_comp_addConstDesc {R : Doctrine.{u', v', w'}}
    (H : Doctrine.Hom P R) (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X))
    {l₁ l₂ : DepConstList P Λ} (h : l₁ ≤ l₂) :
    (depConstDiagramMap P h).comp
        (addConstDesc P (depListProd P l₂.entries) H (evalDepConstList P Λ H.base c l₂.entries)) =
      addConstDesc P (depListProd P l₁.entries) H (evalDepConstList P Λ H.base c l₁.entries) := by
  let ψ₂ := addConstDesc P (depListProd P l₂.entries) H (evalDepConstList P Λ H.base c l₂.entries)
  have hcomp :
      (addConstHom P (depListProd P l₁.entries)).comp ((depConstDiagramMap P h).comp ψ₂) = H := by
    rw [← Doctrine.Hom.comp_assoc, addConstHom_comp_depConstDiagramMap,
      addConstHom_comp_addConstDesc]
  refine addConstDesc_eq P (depListProd P l₁.entries) H
    (evalDepConstList P Λ H.base c l₁.entries) ((depConstDiagramMap P h).comp ψ₂) hcomp ?_
  change ψ₂.base.map ((depConstDiagramMap P h).base.map (addConstNewConst P _)) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  let T₁ : AddConstCat P (depListProd P l₂.entries) :=
    ⟨(⊤_ (AddConstCat P (depListProd P l₁.entries))).obj⟩
  let X₁ : AddConstCat P (depListProd P l₂.entries) := ⟨depListProd P l₁.entries⟩
  have hnew :
      ((depConstDiagramMap P h).base.map (addConstNewConst P (depListProd P l₁.entries)) :
          T₁ ⟶ X₁) =
        terminal.from T₁ ≫ addConstNewConst P (depListProd P l₂.entries) ≫
          (addConstHom P (depListProd P l₂.entries)).base.map (depListProdProj P h) := by
    rw [← Category.assoc]
    change prod.map (depListProdProj P h) (𝟙 _) ≫ prod.fst =
      AddConstCat.toBase
        ((terminal.from T₁ ≫ addConstNewConst P _) ≫ AddConstCat.ofHom (depListProdProj P h))
    rw [AddConstCat.comp_ofHom_toBase, terminal_from_comp_addConstNewConst, prod.map_fst]
  have hmap : ψ₂.base.map
      ((addConstHom P (depListProd P l₂.entries)).base.map (depListProdProj P h)) =
      H.base.map (depListProdProj P h) := by
    dsimp only [ψ₂]
    rw [AddConstCat.ofHom_toBase, H.base.map_comp, ← Category.assoc,
      addConstSubst_comp_map_snd, Category.id_comp]
  have hrhs : ψ₂.base.map (terminal.from T₁ ≫ addConstNewConst P (depListProd P l₂.entries) ≫
        (addConstHom P (depListProd P l₂.entries)).base.map (depListProdProj P h)) =
      terminal.from (ψ₂.base.obj T₁) ≫ evalDepConstList P Λ H.base c l₁.entries := by
    rw [ψ₂.base.map_comp, ψ₂.base.map_comp, addConstDesc_map_newConst, hmap,
      Category.assoc (terminalComparison _), evalDepConstList_comp_map_proj, ← Category.assoc]
    congr 1
    exact terminal.hom_ext _ _
  exact (congrArg (fun f : T₁ ⟶ X₁ ↦ ψ₂.base.map f) hnew).trans hrhs

/-- The directed colimit doctrine `depConstColimit P Λ` for an object-dependent family of index
types `Λ : P.C → Type uL`. -/
abbrev depConstColimit : Doctrine.{max u uL, max u uL v, max u uL w} :=
  directedColimit (depConstDiagram P Λ)

/-- The canonical doctrine morphism `P → depConstColimit P Λ`. -/
@[expose] def depConstColimitHom : Doctrine.Hom P (depConstColimit P Λ) :=
  (addConstHom P (⊤_ P.C)).comp (directedColimitInj (depConstDiagram P Λ) DepConstList.nil)

theorem depConstColimitHom_def :
    depConstColimitHom P Λ =
      (addConstHom P (⊤_ P.C)).comp
        (directedColimitInj (depConstDiagram P Λ) DepConstList.nil) := rfl

theorem addConstHom_comp_directedColimitInj_dep (l : DepConstList P Λ) :
    (addConstHom P (depListProd P l.entries)).comp (directedColimitInj (depConstDiagram P Λ) l) =
      depConstColimitHom P Λ := by
  have hnil : DepConstList.nil ≤ l := fun _ hp ↦ absurd hp List.not_mem_nil
  have h1 : (addConstHom P (⊤_ P.C)).comp ((depConstDiagram P Λ).map (homOfLE hnil)) =
      addConstHom P (depListProd P l.entries) :=
    addConstHom_comp_depConstDiagramMap P hnil
  have h2 := directedColimitInj_comp (depConstDiagram P Λ) hnil
  exact (congrArg (fun ξ : Doctrine.Hom P ((depConstDiagram P Λ).obj l) ↦
      ξ.comp (directedColimitInj (depConstDiagram P Λ) l)) h1.symm).trans
    ((Doctrine.Hom.comp_assoc _ _ _).trans
      (congrArg (fun ξ ↦ (addConstHom P (⊤_ P.C)).comp ξ) h2))

/-- Canonical object embedding `P.C → (depConstColimit P Λ).C`. -/
@[expose] def depConstColimObj (A : P.C) : (depConstColimit P Λ).C :=
  colimObjMk (depConstDiagram P Λ) DepConstList.nil ⟨A⟩

@[simp] theorem colimObjMk_depConstDiagram (l : DepConstList P Λ)
    (A : AddConstCat P (depListProd P l.entries)) :
    colimObjMk (depConstDiagram P Λ) l A = depConstColimObj P Λ A.obj := by
  have hnil : DepConstList.nil ≤ l := fun _ hp ↦ absurd hp List.not_mem_nil
  exact colimObjMk_map_obj (depConstDiagram P Λ) hnil ⟨A.obj⟩

@[simp] theorem depConstColimitHom_base_obj (A : P.C) :
    (depConstColimitHom P Λ).base.obj A = depConstColimObj P Λ A := rfl

/-- Canonical bijection `P.C ≃ (depConstColimit P Λ).C`. -/
def depConstColimObjEquiv : P.C ≃ (depConstColimit P Λ).C :=
  Equiv.ofBijective (depConstColimObj P Λ)
    ⟨fun A B h ↦ by
      have h' := (colimObjMk_eq_iff (depConstDiagram P Λ) (i := DepConstList.nil)
        (j := DepConstList.nil) ⟨A⟩ ⟨B⟩).mp h
      rcases h' with ⟨_, _, _, heq⟩
      exact congrArg AddConstCat.obj heq,
     fun x ↦ by
      obtain ⟨l, A, rfl⟩ := colimObj_exists_rep (depConstDiagram P Λ) x
      exact ⟨A.obj, (colimObjMk_depConstDiagram P Λ l A).symm⟩⟩

/-- Canonical tuple constant `⊤_ (depConstColimit P Λ).C ⟶ depConstColimObj P Λ (depListProd P l)`
associated to a dependent constant list `l`. -/
def depConstColimitListConst (l : DepConstList P Λ) :
    ⊤_ (depConstColimit P Λ).C ⟶ depConstColimObj P Λ (depListProd P l.entries) :=
  (colimTerminalIso (depConstDiagram P Λ) l).hom ≫
    (directedColimitInj (depConstDiagram P Λ) l).base.map
      (addConstNewConst P (depListProd P l.entries)) ≫
    eqToHom (colimObjMk_depConstDiagram P Λ l ⟨depListProd P l.entries⟩)

/-- Canonical new constant `⊤_ (depConstColimit P Λ).C ⟶ depConstColimObj P Λ X` of sort `X`
labeled by `k : Λ X`. -/
def depConstColimitConst (X : P.C) (k : Λ X) :
    ⊤_ (depConstColimit P Λ).C ⟶ depConstColimObj P Λ X :=
  depConstColimitListConst P Λ (DepConstList.cons ⟨X, k⟩ DepConstList.nil List.not_mem_nil) ≫
    (depConstColimitHom P Λ).base.map (prod.snd : (⊤_ P.C) ⨯ X ⟶ X)

theorem depConstColimitListConst_comp_proj {l₁ l₂ : DepConstList P Λ} (h : l₁ ≤ l₂) :
    depConstColimitListConst P Λ l₂ ≫ (depConstColimitHom P Λ).base.map (depListProdProj P h) =
      depConstColimitListConst P Λ l₁ := by
  let A₂ : ((depConstDiagram P Λ).obj l₂).C := ⟨depListProd P l₂.entries⟩
  let A₁' : ((depConstDiagram P Λ).obj l₁).C := ⟨depListProd P l₁.entries⟩
  let A₁ : ((depConstDiagram P Λ).obj l₂).C :=
    ((depConstDiagram P Λ).map (homOfLE h)).base.obj A₁'
  have hA₂ : colimObjMk (depConstDiagram P Λ) l₂ A₂ =
      depConstColimObj P Λ (depListProd P l₂.entries) :=
    colimObjMk_depConstDiagram P Λ l₂ ⟨depListProd P l₂.entries⟩
  have hA₁' : colimObjMk (depConstDiagram P Λ) l₁ A₁' =
      depConstColimObj P Λ (depListProd P l₁.entries) :=
    colimObjMk_depConstDiagram P Λ l₁ ⟨depListProd P l₁.entries⟩
  have hA₁ : colimObjMk (depConstDiagram P Λ) l₂ A₁ =
      depConstColimObj P Λ (depListProd P l₁.entries) :=
    (colimObjMk_map_obj (depConstDiagram P Λ) h A₁').trans hA₁'
  let f₁ : (⊤_ ((depConstDiagram P Λ).obj l₂).C) ⟶ A₂ :=
    addConstNewConst P (depListProd P l₂.entries)
  let f₂ : A₂ ⟶ A₁ :=
    (addConstHom P (depListProd P l₂.entries)).base.map (depListProdProj P h)
  let f₀ : ((depConstDiagram P Λ).map (homOfLE h)).base.obj (⊤_ ((depConstDiagram P Λ).obj l₁).C) ⟶
      (⊤_ ((depConstDiagram P Λ).obj l₂).C) :=
    terminal.from _
  have hmap_l₂ : (depConstColimitHom P Λ).base.map (depListProdProj P h) =
      eqToHom hA₂.symm ≫ colimHomMk (depConstDiagram P Λ) l₂ f₂ ≫ eqToHom hA₁ :=
    hom_eq_comp_map (addConstHom_comp_directedColimitInj_dep P Λ l₂).symm (depListProdProj P h)
  have hterm :
      (colimTerminalIso (depConstDiagram P Λ) l₂).hom =
        (colimTerminalIso (depConstDiagram P Λ) l₁).hom ≫
          eqToHom (colimObjMk_map_obj (depConstDiagram P Λ) h _).symm ≫
          colimHomMk (depConstDiagram P Λ) l₂ f₀ :=
    (colimIsTerminal (depConstDiagram P Λ) l₂).hom_ext _ _
  let f₁' : (⊤_ ((depConstDiagram P Λ).obj l₁).C) ⟶ A₁' :=
    addConstNewConst P (depListProd P l₁.entries)
  have hnew : f₀ ≫ f₁ ≫ f₂ =
      ((depConstDiagram P Λ).map (homOfLE h)).base.map f₁' := by
    let T₁ : AddConstCat P (depListProd P l₂.entries) :=
      ⟨(⊤_ (AddConstCat P (depListProd P l₁.entries))).obj⟩
    let X₁ : AddConstCat P (depListProd P l₂.entries) := ⟨depListProd P l₁.entries⟩
    have haux :
        (terminal.from T₁ ≫ addConstNewConst P (depListProd P l₂.entries) ≫
            (addConstHom P (depListProd P l₂.entries)).base.map (depListProdProj P h) :
            T₁ ⟶ X₁) =
          (depConstDiagramMap P h).base.map (addConstNewConst P (depListProd P l₁.entries)) := by
      rw [← Category.assoc]
      change AddConstCat.toBase
          ((terminal.from T₁ ≫ addConstNewConst P _) ≫ AddConstCat.ofHom (depListProdProj P h)) =
        prod.map (depListProdProj P h) (𝟙 _) ≫ prod.fst
      rw [AddConstCat.comp_ofHom_toBase, terminal_from_comp_addConstNewConst, prod.map_fst]
    exact haux
  have hmain :
      ((colimTerminalIso (depConstDiagram P Λ) l₂).hom ≫
          colimHomMk (depConstDiagram P Λ) l₂ f₁ ≫ eqToHom hA₂) ≫
        (eqToHom hA₂.symm ≫ colimHomMk (depConstDiagram P Λ) l₂ f₂ ≫ eqToHom hA₁) =
      (colimTerminalIso (depConstDiagram P Λ) l₁).hom ≫
        colimHomMk (depConstDiagram P Λ) l₁ f₁' ≫
        eqToHom hA₁' := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (colimHomMk (depConstDiagram P Λ) l₂ f₁), ← colimHomMk_comp, hterm,
      Category.assoc, Category.assoc, ← Category.assoc (colimHomMk (depConstDiagram P Λ) l₂ f₀),
      ← colimHomMk_comp, hnew, colimHomMk_map (depConstDiagram P Λ) h]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (congrArg (depConstColimitListConst P Λ l₂ ≫ ·) hmap_l₂).trans hmain

theorem depConstColimitListConst_comp_coord (l : DepConstList P Λ) (X : P.C) (k : Λ X)
    (hp : ⟨X, k⟩ ∈ l.entries) :
    depConstColimitListConst P Λ l ≫
        (depConstColimitHom P Λ).base.map (depListProdCoord P l.entries ⟨X, k⟩ hp) =
      depConstColimitConst P Λ X k := by
  let s : DepConstList P Λ := DepConstList.cons ⟨X, k⟩ DepConstList.nil List.not_mem_nil
  have hle : s ≤ l := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hp
    · exact absurd hq' List.not_mem_nil
  have hmem : (⟨X, k⟩ : Σ Y : P.C, Λ Y) ∈ s.entries := List.mem_cons_self
  have hcoord : depListProdCoord P l.entries ⟨X, k⟩ hp =
      depListProdProj P hle ≫ depListProdCoord P s.entries ⟨X, k⟩ hmem :=
    (depListProdProj_comp_coord P hle ⟨X, k⟩ hmem).symm
  have hhead : depListProdCoord P s.entries ⟨X, k⟩ hmem = (prod.snd : (⊤_ P.C) ⨯ X ⟶ X) :=
    depListProdCoord_head P ⟨X, k⟩ [] List.mem_cons_self
  let g : depConstColimObj P Λ (depListProd P l.entries) ⟶
      depConstColimObj P Λ (depListProd P s.entries) :=
    (depConstColimitHom P Λ).base.map (depListProdProj P hle)
  let k' : depConstColimObj P Λ (depListProd P s.entries) ⟶ depConstColimObj P Λ X :=
    (depConstColimitHom P Λ).base.map (depListProdCoord P s.entries ⟨X, k⟩ hmem)
  have hmc :
      ((depConstColimitHom P Λ).base.map
          (depListProdProj P hle ≫ depListProdCoord P s.entries ⟨X, k⟩ hmem) :
          depConstColimObj P Λ (depListProd P l.entries) ⟶ depConstColimObj P Λ X) =
        g ≫ k' :=
    (depConstColimitHom P Λ).base.map_comp _ _
  have hproj : depConstColimitListConst P Λ l ≫ g = depConstColimitListConst P Λ s :=
    depConstColimitListConst_comp_proj P Λ hle
  have hstep : depConstColimitListConst P Λ l ≫
      (depConstColimitHom P Λ).base.map
        (depListProdProj P hle ≫ depListProdCoord P s.entries ⟨X, k⟩ hmem) =
      depConstColimitListConst P Λ s ≫ k' :=
    (congrArg (depConstColimitListConst P Λ l ≫ ·) hmc).trans
      ((Category.assoc (depConstColimitListConst P Λ l) g k').symm.trans
        (congrArg (· ≫ k') hproj))
  have h1 : depConstColimitListConst P Λ l ≫
      (depConstColimitHom P Λ).base.map (depListProdCoord P l.entries ⟨X, k⟩ hp) =
      depConstColimitListConst P Λ s ≫ k' :=
    (congrArg (fun f ↦ depConstColimitListConst P Λ l ≫ (depConstColimitHom P Λ).base.map f)
      hcoord).trans hstep
  have h2 : depConstColimitListConst P Λ s ≫ k' = depConstColimitConst P Λ X k :=
    congrArg (fun f ↦ depConstColimitListConst P Λ s ≫ (depConstColimitHom P Λ).base.map f) hhead
  exact h1.trans h2

/-- Cocone leg `addConst P (depListProd P l.entries) ⟶ R` induced by `H : P → R` and a dependent
family of constants `c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X)`. -/
def depConstColimitCoconeHom (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X)) (l : DepConstList P Λ) :
    Doctrine.Hom (addConst P (depListProd P l.entries)) R :=
  addConstDesc P (depListProd P l.entries) H (evalDepConstList P Λ H.base c l.entries)

theorem depConstColimitCoconeHom_def (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X)) (l : DepConstList P Λ) :
    depConstColimitCoconeHom P Λ R H c l =
      addConstDesc P (depListProd P l.entries) H (evalDepConstList P Λ H.base c l.entries) :=
  by rfl

theorem depConstColimitCoconeHom_compat (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X))
    {l₁ l₂ : DepConstList P Λ} (h : l₁ ≤ l₂) :
    ((depConstDiagram P Λ).map (homOfLE h)).comp (depConstColimitCoconeHom P Λ R H c l₂) =
      depConstColimitCoconeHom P Λ R H c l₁ :=
  depConstDiagramMap_comp_addConstDesc P Λ H c h

/-- Universal doctrine morphism `depConstColimit P Λ ⟶ R` for an object-dependent family of
constants `c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X)`. -/
def depConstColimitExtend (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X)) :
    Doctrine.Hom (depConstColimit P Λ) R :=
  directedColimitDesc (depConstDiagram P Λ) R (depConstColimitCoconeHom P Λ R H c)
    (depConstColimitCoconeHom_compat P Λ R H c)

@[simp] theorem depConstColimitExtend_base_obj (R : Doctrine.{u', v', w'})
    (H : Doctrine.Hom P R) (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X)) (A : P.C) :
    (depConstColimitExtend P Λ R H c).base.obj (depConstColimObj P Λ A) = H.base.obj A :=
  directedColimitDesc_base_obj (depConstDiagram P Λ) R (depConstColimitCoconeHom P Λ R H c)
    (depConstColimitCoconeHom_compat P Λ R H c) DepConstList.nil ⟨A⟩

/-- Precomposing `depConstColimitExtend P Λ R H c` with `depConstColimitHom P Λ` recovers `H`. -/
@[simp] theorem depConstColimitHom_comp_extend (R : Doctrine.{u', v', w'})
    (H : Doctrine.Hom P R) (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X)) :
    (depConstColimitHom P Λ).comp (depConstColimitExtend P Λ R H c) = H := by
  have hinj := directedColimitInj_comp_desc (depConstDiagram P Λ) R
    (depConstColimitCoconeHom P Λ R H c) (depConstColimitCoconeHom_compat P Λ R H c)
    DepConstList.nil
  exact (Doctrine.Hom.comp_assoc (addConstHom P (⊤_ P.C))
      (directedColimitInj (depConstDiagram P Λ) DepConstList.nil)
      (depConstColimitExtend P Λ R H c)).trans
    ((congrArg (fun ξ : Doctrine.Hom ((depConstDiagram P Λ).obj DepConstList.nil) R ↦
        (addConstHom P (⊤_ P.C)).comp ξ) hinj).trans
      (addConstHom_comp_addConstDesc P (⊤_ P.C) H (evalDepConstList P Λ H.base c [])))

/-- Action of `depConstColimitExtend` on `depConstColimitListConst`. -/
theorem depConstColimitExtend_listConst (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X)) (l : DepConstList P Λ) :
    (depConstColimitExtend P Λ R H c).base.map (depConstColimitListConst P Λ l) ≫
        eqToHom (depConstColimitExtend_base_obj P Λ R H c (depListProd P l.entries)) =
      terminalComparison (depConstColimitExtend P Λ R H c).base ≫
        evalDepConstList P Λ H.base c l.entries := by
  let A : ((depConstDiagram P Λ).obj l).C := ⟨depListProd P l.entries⟩
  let f₀ : (⊤_ ((depConstDiagram P Λ).obj l).C) ⟶ A :=
    addConstNewConst P (depListProd P l.entries)
  have hA : colimObjMk (depConstDiagram P Λ) l A = depConstColimObj P Λ (depListProd P l.entries) :=
    colimObjMk_depConstDiagram P Λ l ⟨depListProd P l.entries⟩
  have hT : (depConstColimitExtend P Λ R H c).base.obj
        (colimObjMk (depConstDiagram P Λ) l (⊤_ ((depConstDiagram P Λ).obj l).C)) =
      (depConstColimitCoconeHom P Λ R H c l).base.obj (⊤_ ((depConstDiagram P Λ).obj l).C) :=
    directedColimitDesc_base_obj (depConstDiagram P Λ) R
      (depConstColimitCoconeHom P Λ R H c) (depConstColimitCoconeHom_compat P Λ R H c) l _
  have hA_ext : (depConstColimitExtend P Λ R H c).base.obj (colimObjMk (depConstDiagram P Λ) l A) =
      H.base.obj (depListProd P l.entries) :=
    directedColimitDesc_base_obj (depConstDiagram P Λ) R
      (depConstColimitCoconeHom P Λ R H c) (depConstColimitCoconeHom_compat P Λ R H c) l A
  let f₀_eval : (depConstColimitCoconeHom P Λ R H c l).base.obj
        (⊤_ ((depConstDiagram P Λ).obj l).C) ⟶
      H.base.obj (depListProd P l.entries) :=
    (depConstColimitCoconeHom P Λ R H c l).base.map f₀
  have hmap :
      (depConstColimitExtend P Λ R H c).base.map (colimHomMk (depConstDiagram P Λ) l f₀) =
        eqToHom hT ≫ f₀_eval ≫ eqToHom hA_ext.symm :=
    directedColimitDesc_base_map (depConstDiagram P Λ) R
      (depConstColimitCoconeHom P Λ R H c) (depConstColimitCoconeHom_compat P Λ R H c) l f₀
  have hnew : f₀_eval =
      terminalComparison (depConstColimitCoconeHom P Λ R H c l).base ≫
        evalDepConstList P Λ H.base c l.entries :=
    addConstDesc_map_newConst P (depListProd P l.entries) H
      (evalDepConstList P Λ H.base c l.entries)
  have hcomp :
      (depConstColimitExtend P Λ R H c).base.map (colimTerminalIso (depConstDiagram P Λ) l).hom ≫
        eqToHom hT ≫ terminalComparison (depConstColimitCoconeHom P Λ R H c l).base =
      terminalComparison (depConstColimitExtend P Λ R H c).base :=
    terminal.hom_ext _ _
  change (depConstColimitExtend P Λ R H c).base.map
      ((colimTerminalIso (depConstDiagram P Λ) l).hom ≫
        colimHomMk (depConstDiagram P Λ) l f₀ ≫ eqToHom hA) ≫ _ = _
  rw [(depConstColimitExtend P Λ R H c).base.map_comp,
    (depConstColimitExtend P Λ R H c).base.map_comp, eqToHom_map, hmap, hnew]
  let g₁ : (depConstColimitExtend P Λ R H c).base.obj (⊤_ (depConstColimit P Λ).C) ⟶
      (depConstColimitCoconeHom P Λ R H c l).base.obj (⊤_ ((depConstDiagram P Λ).obj l).C) :=
    (depConstColimitExtend P Λ R H c).base.map (colimTerminalIso (depConstDiagram P Λ) l).hom ≫
      eqToHom hT
  let g₂ : (depConstColimitCoconeHom P Λ R H c l).base.obj (⊤_ ((depConstDiagram P Λ).obj l).C) ⟶
      H.base.obj (depListProd P l.entries) :=
    terminalComparison (depConstColimitCoconeHom P Λ R H c l).base ≫
      evalDepConstList P Λ H.base c l.entries
  have h1 : eqToHom hA_ext.symm ≫
      eqToHom (congrArg (depConstColimitExtend P Λ R H c).base.obj hA) ≫
      eqToHom (depConstColimitExtend_base_obj P Λ R H c (depListProd P l.entries)) =
      𝟙 (H.base.obj (depListProd P l.entries)) := by
    simp only [eqToHom_trans, eqToHom_refl]
  have h2 : (g₂ ≫ eqToHom hA_ext.symm) ≫
      eqToHom (congrArg (depConstColimitExtend P Λ R H c).base.obj hA) ≫
      eqToHom (depConstColimitExtend_base_obj P Λ R H c (depListProd P l.entries)) = g₂ := by
    rw [Category.assoc, h1, Category.comp_id]
  have h3 : g₁ ≫ g₂ =
      terminalComparison (depConstColimitExtend P Λ R H c).base ≫
        evalDepConstList P Λ H.base c l.entries := by
    let α : (depConstColimitExtend P Λ R H c).base.obj (⊤_ (depConstColimit P Λ).C) ⟶
        (depConstColimitCoconeHom P Λ R H c l).base.obj (⊤_ ((depConstDiagram P Λ).obj l).C) :=
      (depConstColimitExtend P Λ R H c).base.map (colimTerminalIso (depConstDiagram P Λ) l).hom ≫
        eqToHom hT
    let β : (depConstColimitCoconeHom P Λ R H c l).base.obj
          (⊤_ ((depConstDiagram P Λ).obj l).C) ⟶ ⊤_ R.C :=
      terminalComparison (depConstColimitCoconeHom P Λ R H c l).base
    have hαβ : α ≫ β = terminalComparison (depConstColimitExtend P Λ R H c).base :=
      (Category.assoc _ _ _).trans hcomp
    exact (Category.assoc α β (evalDepConstList P Λ H.base c l.entries)).symm.trans
      (congrArg (· ≫ evalDepConstList P Λ H.base c l.entries) hαβ)
  calc
    ((depConstColimitExtend P Λ R H c).base.map (colimTerminalIso (depConstDiagram P Λ) l).hom ≫
        (eqToHom hT ≫ g₂ ≫ eqToHom hA_ext.symm) ≫
          eqToHom (congrArg (depConstColimitExtend P Λ R H c).base.obj hA)) ≫
        eqToHom (depConstColimitExtend_base_obj P Λ R H c (depListProd P l.entries))
      = g₁ ≫ (g₂ ≫ eqToHom hA_ext.symm) ≫
          eqToHom (congrArg (depConstColimitExtend P Λ R H c).base.obj hA) ≫
          eqToHom (depConstColimitExtend_base_obj P Λ R H c (depListProd P l.entries)) := by
            dsimp only [g₁]
            simp only [Category.assoc]
    _ = g₁ ≫ g₂ := by rw [h2]
    _ = terminalComparison (depConstColimitExtend P Λ R H c).base ≫
        evalDepConstList P Λ H.base c l.entries := h3

/-- Action of `depConstColimitExtend` on each individual constant `depConstColimitConst P Λ X k`. -/
theorem depConstColimitExtend_const (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X)) (X : P.C) (k : Λ X) :
    (depConstColimitExtend P Λ R H c).base.map (depConstColimitConst P Λ X k) ≫
        eqToHom (depConstColimitExtend_base_obj P Λ R H c X) =
      terminalComparison (depConstColimitExtend P Λ R H c).base ≫ c X k := by
  let s : DepConstList P Λ := DepConstList.cons ⟨X, k⟩ DepConstList.nil List.not_mem_nil
  have hmem : (⟨X, k⟩ : Σ Y : P.C, Λ Y) ∈ s.entries := List.mem_cons_self
  let u : ⊤_ (depConstColimit P Λ).C ⟶ depConstColimObj P Λ (depListProd P s.entries) :=
    depConstColimitListConst P Λ s
  let v : depConstColimObj P Λ (depListProd P s.entries) ⟶ depConstColimObj P Λ X :=
    (depConstColimitHom P Λ).base.map (depListProdCoord P s.entries ⟨X, k⟩ hmem)
  have hconst : depConstColimitConst P Λ X k = u ≫ v :=
    (depConstColimitListConst_comp_coord P Λ s X k hmem).symm
  have hmap_rev := hom_eq_comp_map (depConstColimitHom_comp_extend P Λ R H c).symm
    (depListProdCoord P s.entries ⟨X, k⟩ hmem)
  have hmap :
      (depConstColimitExtend P Λ R H c).base.map v ≫
          eqToHom (depConstColimitExtend_base_obj P Λ R H c X) =
        eqToHom (depConstColimitExtend_base_obj P Λ R H c (depListProd P s.entries)) ≫
          H.base.map (depListProdCoord P s.entries ⟨X, k⟩ hmem) := by
    have hmap_rev' :
        H.base.map (depListProdCoord P s.entries ⟨X, k⟩ hmem) =
          eqToHom (depConstColimitExtend_base_obj P Λ R H c (depListProd P s.entries)).symm ≫
            (depConstColimitExtend P Λ R H c).base.map v ≫
            eqToHom (depConstColimitExtend_base_obj P Λ R H c X) := hmap_rev
    rw [hmap_rev']
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hconst, (depConstColimitExtend P Λ R H c).base.map_comp, Category.assoc, hmap,
    ← Category.assoc, depConstColimitExtend_listConst, Category.assoc,
    evalDepConstList_comp_map_coord]

/-- Strict uniqueness of `depConstColimitExtend`. -/
theorem depConstColimitExtend_unique (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X))
    (G : Doctrine.Hom (depConstColimit P Λ) R)
    (hcomp : (depConstColimitHom P Λ).comp G = H)
    (hconst : ∀ (X : P.C) (k : Λ X),
      G.base.map (depConstColimitConst P Λ X k) ≫
          eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp) =
        terminalComparison G.base ≫ c X k) :
    G = depConstColimitExtend P Λ R H c := by
  have : PreservesFiniteProducts G.base := G.preservesFiniteProducts
  dsimp only [depConstColimitExtend]
  apply directedColimitDesc_unique
  intro l
  rw [depConstColimitCoconeHom_def]
  let ψ : Doctrine.Hom (addConst P (depListProd P l.entries)) R :=
    (directedColimitInj (depConstDiagram P Λ) l).comp G
  have hcomp_l : (addConstHom P (depListProd P l.entries)).comp ψ = H :=
    (Doctrine.Hom.comp_assoc (addConstHom P (depListProd P l.entries))
        (directedColimitInj (depConstDiagram P Λ) l) G).symm.trans
      ((congrArg (·.comp G) (addConstHom_comp_directedColimitInj_dep P Λ l)).trans hcomp)
  apply addConstDesc_eq P (depListProd P l.entries) H (evalDepConstList P Λ H.base c l.entries)
    ψ hcomp_l
  have hobj : G.base.obj (depConstColimObj P Λ (depListProd P l.entries)) =
      H.base.obj (depListProd P l.entries) :=
    congrArg (fun ξ ↦ ξ.base.obj (depListProd P l.entries)) hcomp
  have hψ_eq : ψ.base.map (addConstNewConst P (depListProd P l.entries)) ≫
      eqToHom (congrArg (fun ξ ↦ ξ.base.obj (depListProd P l.entries)) hcomp_l) =
      G.base.map (colimTerminalIso (depConstDiagram P Λ) l).inv ≫
        G.base.map (depConstColimitListConst P Λ l) ≫ eqToHom hobj := by
    let A : ((depConstDiagram P Λ).obj l).C := ⟨depListProd P l.entries⟩
    let f₀ : (⊤_ ((depConstDiagram P Λ).obj l).C) ⟶ A :=
      addConstNewConst P (depListProd P l.entries)
    have hA : colimObjMk (depConstDiagram P Λ) l A =
        depConstColimObj P Λ (depListProd P l.entries) :=
      colimObjMk_depConstDiagram P Λ l ⟨depListProd P l.entries⟩
    have hlc : depConstColimitListConst P Λ l =
        (colimTerminalIso (depConstDiagram P Λ) l).hom ≫
          colimHomMk (depConstDiagram P Λ) l f₀ ≫ eqToHom hA := rfl
    rw [hlc, G.base.map_comp, G.base.map_comp, eqToHom_map]
    simp only [Category.assoc, ← G.base.map_comp_assoc, Iso.inv_hom_id_assoc]
    have heq : eqToHom (congrArg G.base.obj hA) ≫ eqToHom hobj =
        eqToHom (congrArg (fun ξ ↦ ξ.base.obj (depListProd P l.entries)) hcomp_l) :=
      eqToHom_trans _ _
    rw [heq]
    rfl
  have hterm : G.base.map (colimTerminalIso (depConstDiagram P Λ) l).inv ≫
      terminalComparison G.base = terminalComparison ψ.base :=
    terminal.hom_ext _ _
  have hgoal :
      G.base.map (colimTerminalIso (depConstDiagram P Λ) l).inv ≫
        G.base.map (depConstColimitListConst P Λ l) ≫ eqToHom hobj =
      (G.base.map (colimTerminalIso (depConstDiagram P Λ) l).inv ≫
        terminalComparison G.base) ≫ evalDepConstList P Λ H.base c l.entries := by
    rw [Category.assoc]
    congr 1
    have hu : inv (terminalComparison G.base) ≫
        G.base.map (depConstColimitListConst P Λ l) ≫ eqToHom hobj =
        evalDepConstList P Λ H.base c l.entries := by
      apply evalDepConstList_ext P Λ H.base c l.nodup
      intro p hp
      rcases p with ⟨X, k⟩
      let u : ⊤_ (depConstColimit P Λ).C ⟶ depConstColimObj P Λ (depListProd P l.entries) :=
        depConstColimitListConst P Λ l
      let v : depConstColimObj P Λ (depListProd P l.entries) ⟶ depConstColimObj P Λ X :=
        (depConstColimitHom P Λ).base.map (depListProdCoord P l.entries ⟨X, k⟩ hp)
      have hmap : H.base.map (depListProdCoord P l.entries ⟨X, k⟩ hp) =
          eqToHom hobj.symm ≫ G.base.map v ≫
            eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp) :=
        hom_eq_comp_map hcomp.symm (depListProdCoord P l.entries ⟨X, k⟩ hp)
      rw [Category.assoc, Category.assoc]
      change inv (terminalComparison G.base) ≫
          G.base.map u ≫ eqToHom hobj ≫ H.base.map (depListProdCoord P l.entries ⟨X, k⟩ hp) = c X k
      rw [hmap, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← G.base.map_comp_assoc]
      have hcoord : u ≫ v = depConstColimitConst P Λ X k :=
        depConstColimitListConst_comp_coord P Λ l X k hp
      rw [hcoord, hconst X k, IsIso.inv_hom_id_assoc]
    rw [← hu, IsIso.hom_inv_id_assoc]
  exact hψ_eq.trans (hgoal.trans
    (congrArg (· ≫ evalDepConstList P Λ H.base c l.entries) hterm))

/-- Existence and strict uniqueness form of the construction. -/
theorem depConstColimitExtend_existsUnique (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (c : (X : P.C) → Λ X → (⊤_ R.C ⟶ H.base.obj X)) :
    ∃! G : Doctrine.Hom (depConstColimit P Λ) R,
      ∃ hcomp : (depConstColimitHom P Λ).comp G = H,
        ∀ (X : P.C) (k : Λ X),
          G.base.map (depConstColimitConst P Λ X k) ≫
              eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp) =
            terminalComparison G.base ≫ c X k := by
  refine ⟨depConstColimitExtend P Λ R H c,
    ⟨depConstColimitHom_comp_extend P Λ R H c,
      fun X k ↦ depConstColimitExtend_const P Λ R H c X k⟩, ?_⟩
  rintro G ⟨hcomp, hconst⟩
  exact depConstColimitExtend_unique P Λ R H c G hcomp hconst

end DependentColimit

end Papers.arxiv_2310_08374
