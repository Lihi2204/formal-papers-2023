module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v1), https://arxiv.org/abs/2310.08374v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08374.DirectedColimitAlgebraic

/-!
# Elementary, Existential, and Universal Structure of Directed Colimits of Doctrines

This module formalizes the remaining three parts of Proposition `prop:addit_struct` (Section 3 and
Appendix A.1 of Francesca Guffanti, "Rich doctrines and Henkin's Theorem", `arXiv:2310.08374v1`),
proving that directed colimits of doctrines preserve and reflect:

1. Elementarity (`Doctrine.IsElementary`): `directedColimit_isElementary`,
   `directedColimit_eqPred_mk`, `directedColimitInj_isElementary`,
   `directedColimitDesc_isElementary`.
2. Existentiality (`Doctrine.IsExistential`): `directedColimit_isExistential`,
   `directedColimit_existsQuant_mk`, `directedColimitInj_isExistential`,
   `directedColimitDesc_isExistential`.
3. Universality (`Doctrine.IsUniversal`): `directedColimit_isUniversal`,
   `directedColimit_forallQuant_mk`, `directedColimitInj_isUniversal`,
   `directedColimitDesc_isUniversal`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits

universe uI u v w u' v' w'

section Helpers

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w})

private lemma reindex_eqToHom_le_iff {P : Doctrine.{u, v, w}} {X Y : P.C} (e : X = Y)
    (α β : P.fiber Y) :
    P.reindex (eqToHom e) α ≤ P.reindex (eqToHom e) β ↔ α ≤ β := by
  subst e
  simp

private lemma reindex_iso_le_iff {P : Doctrine.{u, v, w}} {X Y : P.C} (e : X ≅ Y)
    (α β : P.fiber Y) :
    P.reindex e.hom α ≤ P.reindex e.hom β ↔ α ≤ β := by
  constructor
  · intro h
    have h' := P.reindex_mono e.inv h
    simpa using h'
  · exact fun h ↦ P.reindex_mono e.hom h

omit [Nonempty I] in
private lemma colimHomMk_prodComparison_comp_inv {k l : I} (h : k ≤ l) (A B : (D.obj k).C) :
    colimHomMk D l (prodComparison (D.map (homOfLE h)).base A B) ≫
        (colimProdIso D l ((D.map (homOfLE h)).base.obj A)
          ((D.map (homOfLE h)).base.obj B)).inv =
      eqToHom (colimObjMk_map_obj D h (A ⨯ B)) ≫
        (colimProdIso D k A B).inv ≫
        prod.map (eqToHom (colimObjMk_map_obj D h A).symm)
          (eqToHom (colimObjMk_map_obj D h B).symm) := by
  apply prod.hom_ext
  · simp only [Category.assoc, colimProdIso_inv_fst, prod.map_fst]
    rw [← colimHomMk_comp, prodComparison_fst, colimHomMk_map D h prod.fst,
      ← Category.assoc (colimProdIso D k A B).inv, colimProdIso_inv_fst]
  · simp only [Category.assoc, colimProdIso_inv_snd, prod.map_snd]
    rw [← colimHomMk_comp, prodComparison_snd, colimHomMk_map D h prod.snd,
      ← Category.assoc (colimProdIso D k A B).inv, colimProdIso_inv_snd]

omit [Nonempty I] in
private lemma colimProdIso_hom_comp_eqToHom {k l : I} (h : k ≤ l) (A B : (D.obj k).C) :
    (colimProdIso D k A B).hom ≫ eqToHom (colimObjMk_map_obj D h (A ⨯ B)).symm ≫
        colimHomMk D l (prodComparison (D.map (homOfLE h)).base A B) =
      prod.map (eqToHom (colimObjMk_map_obj D h A).symm)
          (eqToHom (colimObjMk_map_obj D h B).symm) ≫
        (colimProdIso D l ((D.map (homOfLE h)).base.obj A)
          ((D.map (homOfLE h)).base.obj B)).hom := by
  have h1 := congrArg (fun f ↦
    (colimProdIso D k A B).hom ≫ eqToHom (colimObjMk_map_obj D h (A ⨯ B)).symm ≫ f ≫
      (colimProdIso D l ((D.map (homOfLE h)).base.obj A)
        ((D.map (homOfLE h)).base.obj B)).hom)
    (colimHomMk_prodComparison_comp_inv D h A B)
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc] using h1

omit [Nonempty I] in
private lemma colimProdIso_hom_eqToHom_symm {k l : I} (h : k ≤ l) (A B : (D.obj k).C) :
    (colimProdIso D k A B).hom ≫ eqToHom (colimObjMk_map_obj D h (A ⨯ B)).symm =
      prod.map (eqToHom (colimObjMk_map_obj D h A).symm)
          (eqToHom (colimObjMk_map_obj D h B).symm) ≫
        (colimProdIso D l ((D.map (homOfLE h)).base.obj A)
          ((D.map (homOfLE h)).base.obj B)).hom ≫
        colimHomMk D l (inv (prodComparison (D.map (homOfLE h)).base A B)) := by
  have h1 := congrArg
    (fun f ↦ f ≫ colimHomMk D l (inv (prodComparison (D.map (homOfLE h)).base A B)))
    (colimProdIso_hom_comp_eqToHom D h A B)
  rw [Category.assoc, Category.assoc, ← colimHomMk_comp, IsIso.hom_inv_id, colimHomMk_id,
    Category.comp_id] at h1
  simpa only [Category.assoc] using h1

private lemma colimFiber_exists_rep_obj (x : (directedColimit D).C)
    (u : (directedColimit D).fiber x) :
    ∃ (l : I) (A : (D.obj l).C) (hx : colimObjMk D l A = x) (α : (D.obj l).fiber A),
      u = (directedColimit D).reindex (eqToHom hx.symm) (colimFiberMk D l A α) := by
  obtain ⟨k, A₀, rfl⟩ := colimObj_exists_rep D x
  obtain ⟨l, hl, α, hu⟩ := colimFiber_exists_rep D k A₀ u
  exact ⟨l, (D.map (homOfLE hl)).base.obj A₀, colimObjMk_map_obj D hl A₀, α, hu⟩

private lemma colimFiber_prod_exists_rep (k : I) (A B : (D.obj k).C)
    (u : (directedColimit D).fiber (colimObjMk D k A ⨯ colimObjMk D k B)) :
    ∃ (l : I) (hl : k ≤ l)
      (α : (D.obj l).fiber ((D.map (homOfLE hl)).base.obj A ⨯ (D.map (homOfLE hl)).base.obj B)),
      u = (directedColimit D).reindex
          (prod.map (eqToHom (colimObjMk_map_obj D hl A).symm)
            (eqToHom (colimObjMk_map_obj D hl B).symm))
          ((directedColimit D).reindex
            (colimProdIso D l ((D.map (homOfLE hl)).base.obj A)
              ((D.map (homOfLE hl)).base.obj B)).hom
            (colimFiberMk D l _ α)) := by
  obtain ⟨l, hl, α₀, hα₀⟩ := colimFiber_exists_rep D k (A ⨯ B)
    ((directedColimit D).reindex (colimProdIso D k A B).inv u)
  let α : (D.obj l).fiber
      ((D.map (homOfLE hl)).base.obj A ⨯ (D.map (homOfLE hl)).base.obj B) :=
    (D.obj l).reindex (inv (prodComparison (D.map (homOfLE hl)).base A B)) α₀
  refine ⟨l, hl, α, ?_⟩
  have hu : u = (directedColimit D).reindex (colimProdIso D k A B).hom
      ((directedColimit D).reindex (colimProdIso D k A B).inv u) := by
    simp
  rw [hu, hα₀, ← (directedColimit D).reindex_comp, colimProdIso_hom_eqToHom_symm D hl A B,
    (directedColimit D).reindex_comp, (directedColimit D).reindex_comp,
    directedColimit_reindex_colimHomMk]

private lemma colimFiber_prod_exists_rep_obj (x y : (directedColimit D).C)
    (u : (directedColimit D).fiber (x ⨯ y)) :
    ∃ (l : I) (A B : (D.obj l).C) (hx : colimObjMk D l A = x) (hy : colimObjMk D l B = y)
      (α : (D.obj l).fiber (A ⨯ B)),
      u = (directedColimit D).reindex (prod.map (eqToHom hx.symm) (eqToHom hy.symm))
        ((directedColimit D).reindex (colimProdIso D l A B).hom
          (colimFiberMk D l (A ⨯ B) α)) := by
  obtain ⟨k, A₀, B₀, rfl, rfl⟩ := colimObj_exists_common_rep₂ D x y
  obtain ⟨l, hl, α, hu⟩ := colimFiber_prod_exists_rep D k A₀ B₀ u
  exact ⟨l, (D.map (homOfLE hl)).base.obj A₀, (D.map (homOfLE hl)).base.obj B₀,
    colimObjMk_map_obj D hl A₀, colimObjMk_map_obj D hl B₀, α, hu⟩

private lemma colimHom_prod_fiber_exists_rep {x x' y : (directedColimit D).C}
    (f : x ⟶ x') (u : (directedColimit D).fiber (x' ⨯ y)) :
    ∃ (l : I) (C C' B : (D.obj l).C)
      (hx : colimObjMk D l C = x) (hx' : colimObjMk D l C' = x')
      (hy : colimObjMk D l B = y)
      (g : C ⟶ C') (α : (D.obj l).fiber (C' ⨯ B)),
      f = eqToHom hx.symm ≫ colimHomMk D l g ≫ eqToHom hx' ∧
      u = (directedColimit D).reindex (prod.map (eqToHom hx'.symm) (eqToHom hy.symm))
        ((directedColimit D).reindex (colimProdIso D l C' B).hom
          (colimFiberMk D l (C' ⨯ B) α)) := by
  obtain ⟨k₀, C₀, C₀', g₀, rfl, rfl, rfl⟩ := colimHom_exists_rep_obj D f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  obtain ⟨j, B₀, rfl⟩ := colimObj_exists_rep D y
  obtain ⟨k, hk₀, hj⟩ := exists_ge_ge k₀ j
  let C₁ := (D.map (homOfLE hk₀)).base.obj C₀
  let C₁' := (D.map (homOfLE hk₀)).base.obj C₀'
  let B₁ := (D.map (homOfLE hj)).base.obj B₀
  let u₁ : (directedColimit D).fiber (colimObjMk D k C₁' ⨯ colimObjMk D k B₁) :=
    (directedColimit D).reindex
      (prod.map (eqToHom (colimObjMk_map_obj D hk₀ C₀'))
        (eqToHom (colimObjMk_map_obj D hj B₀))) u
  obtain ⟨l, hl, α, hu₁⟩ := colimFiber_prod_exists_rep D k C₁' B₁ u₁
  have hk₀l : k₀ ≤ l := hk₀.trans hl
  have hjl : j ≤ l := hj.trans hl
  refine ⟨l, (D.map (homOfLE hl)).base.obj C₁, (D.map (homOfLE hl)).base.obj C₁',
    (D.map (homOfLE hl)).base.obj B₁,
    (colimObjMk_map_obj D hl C₁).trans (colimObjMk_map_obj D hk₀ C₀),
    (colimObjMk_map_obj D hl C₁').trans (colimObjMk_map_obj D hk₀ C₀'),
    (colimObjMk_map_obj D hl B₁).trans (colimObjMk_map_obj D hj B₀),
    (D.map (homOfLE hl)).base.map ((D.map (homOfLE hk₀)).base.map g₀), α, ?_, ?_⟩
  · rw [colimHomMk_map D hl, colimHomMk_map D hk₀]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id]
  · have hu : u = (directedColimit D).reindex
        (prod.map (eqToHom (colimObjMk_map_obj D hk₀ C₀').symm)
          (eqToHom (colimObjMk_map_obj D hj B₀).symm)) u₁ := by
      dsimp only [u₁]
      rw [← (directedColimit D).reindex_comp, prod.map_map, eqToHom_trans, eqToHom_trans,
        eqToHom_refl, eqToHom_refl, prod.map_id_id, (directedColimit D).reindex_id]
    rw [hu, hu₁, ← (directedColimit D).reindex_comp, prod.map_map, eqToHom_trans, eqToHom_trans]

private lemma colimFiber_prod_and_fst_exists_rep (x y : (directedColimit D).C)
    (u : (directedColimit D).fiber (x ⨯ y)) (v : (directedColimit D).fiber x) :
    ∃ (l : I) (C B : (D.obj l).C)
      (hx : colimObjMk D l C = x) (hy : colimObjMk D l B = y)
      (α : (D.obj l).fiber (C ⨯ B)) (β : (D.obj l).fiber C),
      u = (directedColimit D).reindex (prod.map (eqToHom hx.symm) (eqToHom hy.symm))
        ((directedColimit D).reindex (colimProdIso D l C B).hom
          (colimFiberMk D l (C ⨯ B) α)) ∧
      v = (directedColimit D).reindex (eqToHom hx.symm) (colimFiberMk D l C β) := by
  obtain ⟨k, C₀, B₀, rfl, rfl, α₀, hu⟩ := colimFiber_prod_exists_rep_obj D x y u
  simp only [eqToHom_refl, prod.map_id_id, (directedColimit D).reindex_id] at hu
  obtain ⟨l, hl, β, hv⟩ := colimFiber_exists_rep D k C₀ v
  let α : (D.obj l).fiber
      ((D.map (homOfLE hl)).base.obj C₀ ⨯ (D.map (homOfLE hl)).base.obj B₀) :=
    (D.obj l).reindex (inv (prodComparison (D.map (homOfLE hl)).base C₀ B₀))
      ((D.map (homOfLE hl)).app (C₀ ⨯ B₀) α₀)
  refine ⟨l, (D.map (homOfLE hl)).base.obj C₀, (D.map (homOfLE hl)).base.obj B₀,
    colimObjMk_map_obj D hl C₀, colimObjMk_map_obj D hl B₀, α, β, ?_, hv⟩
  rw [hu, ← colimFiberMk_map D hl (C₀ ⨯ B₀) α₀, ← (directedColimit D).reindex_comp,
    colimProdIso_hom_eqToHom_symm D hl C₀ B₀, (directedColimit D).reindex_comp,
    (directedColimit D).reindex_comp, directedColimit_reindex_colimHomMk]

private lemma inv_prodComparison_directedColimitDesc_comp
    (R : Doctrine.{u', v', w'}) (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (k : I) (C B : (D.obj k).C)
    [IsIso (prodComparison (directedColimitDesc D R g hg).base
      (colimObjMk D k C) (colimObjMk D k B))] :
    inv (prodComparison (directedColimitDesc D R g hg).base
        (colimObjMk D k C) (colimObjMk D k B)) ≫
      (directedColimitDesc D R g hg).base.map (colimProdIso D k C B).hom ≫
      eqToHom (directedColimitDesc_base_obj D R g hg k (C ⨯ B)) =
      prod.map (eqToHom (directedColimitDesc_base_obj D R g hg k C))
          (eqToHom (directedColimitDesc_base_obj D R g hg k B)) ≫
        inv (prodComparison (g k).base C B) := by
  have h1 := prodComparison_directedColimitDesc D R g hg k C B
  have h2 := congrArg (fun f ↦
    inv (prodComparison (directedColimitDesc D R g hg).base
        (colimObjMk D k C) (colimObjMk D k B)) ≫
      f ≫
      prod.map (eqToHom (directedColimitDesc_base_obj D R g hg k C))
        (eqToHom (directedColimitDesc_base_obj D R g hg k B)) ≫
      inv (prodComparison (g k).base C B)) h1
  simp only [IsIso.inv_hom_id_assoc, Category.assoc] at h2
  rw [← Category.assoc (prod.map (eqToHom _) (eqToHom _)), prod.map_map, eqToHom_trans,
    eqToHom_trans, eqToHom_refl, eqToHom_refl, prod.map_id_id, Category.id_comp,
    IsIso.hom_inv_id, Category.comp_id] at h2
  exact h2.symm

end Helpers

/-! ### 1. Elementarity (`Doctrine.IsElementary`) -/

section Elementary

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w}) [∀ i, (D.obj i).IsElementary]

private def colimEqPred (x : (directedColimit D).C) : (directedColimit D).fiber (x ⨯ x) :=
  let e : x = colimObjMk D (colimObjRep D x).1 (colimObjRep D x).2 := (colimObjRep_eq D x).symm
  (directedColimit D).reindex (prod.map (eqToHom e) (eqToHom e))
    ((directedColimit D).reindex
      (colimProdIso D (colimObjRep D x).1 (colimObjRep D x).2 (colimObjRep D x).2).hom
      (colimFiberMk D (colimObjRep D x).1 ((colimObjRep D x).2 ⨯ (colimObjRep D x).2)
        (Doctrine.IsElementary.eq (D.obj (colimObjRep D x).1) (colimObjRep D x).2)))

private lemma colimEq_reindex_map
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsElementary)
    {k l : I} (hl : k ≤ l) (A : (D.obj k).C) :
    (directedColimit D).reindex (colimProdIso D k A A).hom
        (colimFiberMk D k (A ⨯ A) (Doctrine.IsElementary.eq (D.obj k) A)) =
      (directedColimit D).reindex
        (prod.map (eqToHom (colimObjMk_map_obj D hl A).symm)
          (eqToHom (colimObjMk_map_obj D hl A).symm))
        ((directedColimit D).reindex
          (colimProdIso D l ((D.map (homOfLE hl)).base.obj A)
            ((D.map (homOfLE hl)).base.obj A)).hom
          (colimFiberMk D l _
            (Doctrine.IsElementary.eq (D.obj l) ((D.map (homOfLE hl)).base.obj A)))) := by
  rw [← colimFiberMk_map D hl (A ⨯ A) (Doctrine.IsElementary.eq (D.obj k) A),
    (hD hl).map_eq A, ← directedColimit_reindex_colimHomMk,
    ← (directedColimit D).reindex_comp, ← (directedColimit D).reindex_comp, Category.assoc,
    colimProdIso_hom_comp_eqToHom D hl A A, (directedColimit D).reindex_comp]

private lemma colimEq_mk_congr {l : I} {A₁ A₂ : (D.obj l).C} (e : A₁ = A₂) :
    (directedColimit D).reindex (colimProdIso D l A₁ A₁).hom
        (colimFiberMk D l (A₁ ⨯ A₁) (Doctrine.IsElementary.eq (D.obj l) A₁)) =
      (directedColimit D).reindex
        (prod.map (eqToHom (congrArg (colimObjMk D l) e))
          (eqToHom (congrArg (colimObjMk D l) e)))
        ((directedColimit D).reindex (colimProdIso D l A₂ A₂).hom
          (colimFiberMk D l (A₂ ⨯ A₂) (Doctrine.IsElementary.eq (D.obj l) A₂))) := by
  subst e
  simp [(directedColimit D).reindex_id]

private lemma colimEqPred_mk
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsElementary)
    (k : I) (A : (D.obj k).C) :
    colimEqPred D (colimObjMk D k A) =
      (directedColimit D).reindex (colimProdIso D k A A).hom
        (colimFiberMk D k (A ⨯ A) (Doctrine.IsElementary.eq (D.obj k) A)) := by
  dsimp only [colimEqPred]
  obtain ⟨l, hl₁, hl₂, e⟩ := colimObjRep_rel D (colimObjMk D k A) rfl
  rw [colimEq_reindex_map D hD hl₁ (colimObjRep D (colimObjMk D k A)).2,
    colimEq_reindex_map D hD hl₂ A, colimEq_mk_congr D e,
    ← (directedColimit D).reindex_comp, ← (directedColimit D).reindex_comp,
    prod.map_map, prod.map_map, eqToHom_trans, eqToHom_trans]

private lemma colimEqPred_le_reindex_map_prod
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsElementary)
    {x y : (directedColimit D).C} (f : x ⟶ y) :
    colimEqPred D x ≤ (directedColimit D).reindex (prod.map f f) (colimEqPred D y) := by
  obtain ⟨k, A, B, f', rfl, rfl, rfl⟩ := colimHom_exists_rep_obj D f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [colimEqPred_mk D hD k A, colimEqPred_mk D hD k B, ← (directedColimit D).reindex_comp]
  have hmap : prod.map (colimHomMk D k f') (colimHomMk D k f') ≫ (colimProdIso D k B B).hom =
      (colimProdIso D k A A).hom ≫ colimHomMk D k (prod.map f' f') := by
    rw [← colimProdIso_hom_comp_colimHomMk_prod_map]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hmap, (directedColimit D).reindex_comp, directedColimit_reindex_colimHomMk]
  exact (directedColimit D).reindex_mono _
    (colimFiberMk_mono D k (A ⨯ A) (Doctrine.IsElementary.eq_le_reindex_map_prod (D.obj k) f'))

private lemma eq_eqToHom {R : Doctrine.{u', v', w'}} [R.IsElementary]
    {X Y : R.C} (e : X = Y) :
    R.reindex (prod.map (eqToHom e) (eqToHom e)) (Doctrine.IsElementary.eq R Y) =
      Doctrine.IsElementary.eq R X := by
  subst e
  simp

private lemma colim_isElementary_ax1
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsElementary)
    (x : (directedColimit D).C) :
    @Doctrine.top (directedColimit D)
        (directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary)) x ≤
      (directedColimit D).reindex (prod.lift (𝟙 x) (𝟙 x)) (colimEqPred D x) := by
  obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
  rw [directedColimit_top_mk D (fun h ↦ (hD h).toIsPrimary) k A, colimEqPred_mk D hD k A,
    ← (directedColimit D).reindex_comp]
  have hdiag : prod.lift (𝟙 (colimObjMk D k A)) (𝟙 (colimObjMk D k A)) ≫
        (colimProdIso D k A A).hom =
      colimHomMk D k (prod.lift (𝟙 A) (𝟙 A)) := by
    have h1 := colimProdIso_hom_comp_colimHomMk_prod_lift D k (𝟙 A) (𝟙 A)
    simp only [colimHomMk_id] at h1
    rw [← h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hdiag, directedColimit_reindex_colimHomMk]
  exact colimFiberMk_mono D k A (Doctrine.IsElementary.top_le_reindex_diag_eq (D.obj k) A)

private lemma colim_isElementary_ax2
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsElementary)
    (x : (directedColimit D).C) (u : (directedColimit D).fiber x) :
    @Doctrine.inf (directedColimit D)
        (directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary))
        (x ⨯ x) ((directedColimit D).reindex prod.fst u) (colimEqPred D x) ≤
      (directedColimit D).reindex prod.snd u := by
  have := directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary)
  obtain ⟨l, A, rfl, α, hu⟩ := colimFiber_exists_rep_obj D x u
  simp only [eqToHom_refl, (directedColimit D).reindex_id] at hu
  subst hu
  rw [colimEqPred_mk D hD l A, ← colimProdIso_hom_fst D l A A, ← colimProdIso_hom_snd D l A A,
    (directedColimit D).reindex_comp, (directedColimit D).reindex_comp,
    directedColimit_reindex_colimHomMk, directedColimit_reindex_colimHomMk,
    ← (directedColimit D).reindex_inf,
    directedColimit_inf_mk D (fun h ↦ (hD h).toIsPrimary)]
  exact (directedColimit D).reindex_mono _
    (colimFiberMk_mono D l (A ⨯ A) (Doctrine.IsElementary.reindex_fst_inf_eq_le (D.obj l) A α))

private lemma colim_isElementary_ax3
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsElementary)
    (x y : (directedColimit D).C) :
    @Doctrine.inf (directedColimit D)
        (directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary))
        ((x ⨯ y) ⨯ (x ⨯ y))
        ((directedColimit D).reindex (prod.map prod.fst prod.fst) (colimEqPred D x))
        ((directedColimit D).reindex (prod.map prod.snd prod.snd) (colimEqPred D y)) ≤
      colimEqPred D (x ⨯ y) := by
  have := directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary)
  obtain ⟨k, A, B, rfl, rfl⟩ := colimObj_exists_common_rep₂ D x y
  let e := colimProdIso D k A B
  have hle_rhs : (directedColimit D).reindex (prod.map e.hom e.hom)
        (colimEqPred D (colimObjMk D k (A ⨯ B))) ≤
      colimEqPred D (colimObjMk D k A ⨯ colimObjMk D k B) := by
    have h1 := (directedColimit D).reindex_mono (prod.map e.hom e.hom)
      (colimEqPred_le_reindex_map_prod D hD e.inv)
    rw [← (directedColimit D).reindex_comp, prod.map_map, e.hom_inv_id, prod.map_id_id,
      (directedColimit D).reindex_id] at h1
    exact h1
  refine le_trans ?_ hle_rhs
  rw [colimEqPred_mk D hD k A, colimEqPred_mk D hD k B, colimEqPred_mk D hD k (A ⨯ B),
    ← (directedColimit D).reindex_comp, ← (directedColimit D).reindex_comp,
    ← (directedColimit D).reindex_comp]
  let Φ : (colimObjMk D k A ⨯ colimObjMk D k B) ⨯ (colimObjMk D k A ⨯ colimObjMk D k B) ⟶
      colimObjMk D k ((A ⨯ B) ⨯ (A ⨯ B)) :=
    prod.map e.hom e.hom ≫ (colimProdIso D k (A ⨯ B) (A ⨯ B)).hom
  have hΦ₁ : Φ ≫ colimHomMk D k (prod.map (prod.fst : A ⨯ B ⟶ A) prod.fst) =
      prod.map prod.fst prod.fst ≫ (colimProdIso D k A A).hom := by
    rw [← cancel_mono (colimProdIso D k A A).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply prod.hom_ext
    · simp only [Φ, Category.assoc, colimProdIso_inv_fst, prod.map_fst]
      rw [← colimHomMk_comp, prod.map_fst, colimHomMk_comp,
        ← Category.assoc (colimProdIso D k (A ⨯ B) (A ⨯ B)).hom, colimProdIso_hom_fst,
        ← Category.assoc (prod.map e.hom e.hom), prod.map_fst, Category.assoc,
        colimProdIso_hom_fst]
    · simp only [Φ, Category.assoc, colimProdIso_inv_snd, prod.map_snd]
      rw [← colimHomMk_comp, prod.map_snd, colimHomMk_comp,
        ← Category.assoc (colimProdIso D k (A ⨯ B) (A ⨯ B)).hom, colimProdIso_hom_snd,
        ← Category.assoc (prod.map e.hom e.hom), prod.map_snd, Category.assoc,
        colimProdIso_hom_fst]
  have hΦ₂ : Φ ≫ colimHomMk D k (prod.map (prod.snd : A ⨯ B ⟶ B) prod.snd) =
      prod.map prod.snd prod.snd ≫ (colimProdIso D k B B).hom := by
    rw [← cancel_mono (colimProdIso D k B B).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply prod.hom_ext
    · simp only [Φ, Category.assoc, colimProdIso_inv_fst, prod.map_fst]
      rw [← colimHomMk_comp, prod.map_fst, colimHomMk_comp,
        ← Category.assoc (colimProdIso D k (A ⨯ B) (A ⨯ B)).hom, colimProdIso_hom_fst,
        ← Category.assoc (prod.map e.hom e.hom), prod.map_fst, Category.assoc,
        colimProdIso_hom_snd]
    · simp only [Φ, Category.assoc, colimProdIso_inv_snd, prod.map_snd]
      rw [← colimHomMk_comp, prod.map_snd, colimHomMk_comp,
        ← Category.assoc (colimProdIso D k (A ⨯ B) (A ⨯ B)).hom, colimProdIso_hom_snd,
        ← Category.assoc (prod.map e.hom e.hom), prod.map_snd, Category.assoc,
        colimProdIso_hom_snd]
  rw [← hΦ₁, ← hΦ₂, (directedColimit D).reindex_comp Φ, (directedColimit D).reindex_comp Φ,
    directedColimit_reindex_colimHomMk, directedColimit_reindex_colimHomMk,
    ← (directedColimit D).reindex_inf,
    directedColimit_inf_mk D (fun h ↦ (hD h).toIsPrimary)]
  exact (directedColimit D).reindex_mono Φ
    (colimFiberMk_mono D k ((A ⨯ B) ⨯ (A ⨯ B))
      (Doctrine.IsElementary.eq_box_le_eq_prod (D.obj k) A B))

/-- The directed colimit of elementary doctrines and elementary morphisms is elementary. -/
theorem directedColimit_isElementary
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsElementary) :
    (directedColimit D).IsElementary where
  toIsPrimary := directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary)
  exists_eq :=
    ⟨colimEqPred D, colim_isElementary_ax1 D hD, colim_isElementary_ax2 D hD,
      colim_isElementary_ax3 D hD⟩

/-- Fibered equality `Doctrine.IsElementary.eq` in `directedColimit D` on a representative object
`colimObjMk D k A`, computed via `colimProdIso`. -/
@[simp] theorem directedColimit_eqPred_mk
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsElementary)
    (k : I) (A : (D.obj k).C) :
    @Doctrine.IsElementary.eq (directedColimit D) (directedColimit_isElementary D hD)
        (colimObjMk D k A) =
      (directedColimit D).reindex (colimProdIso D k A A).hom
        (colimFiberMk D k (A ⨯ A) (Doctrine.IsElementary.eq (D.obj k) A)) := by
  have := directedColimit_isElementary D hD
  have heq := Doctrine.IsElementary.eq_unique (directedColimit D) (colimEqPred D)
    (colim_isElementary_ax1 D hD) (colim_isElementary_ax2 D hD) (colim_isElementary_ax3 D hD)
    (colimObjMk D k A)
  exact heq.symm.trans (colimEqPred_mk D hD k A)

/-- Each colimit injection `directedColimitInj D i` is an elementary doctrine morphism. -/
theorem directedColimitInj_isElementary
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsElementary) (i : I) :
    @Doctrine.Hom.IsElementary (D.obj i) (directedColimit D) _
      (directedColimit_isElementary D hD) (directedColimitInj D i) := by
  have := directedColimit_isElementary D hD
  refine ⟨directedColimitInj_isPrimary D (fun h ↦ (hD h).toIsPrimary) i, fun A ↦ ?_⟩
  rw [directedColimitInj_app, prodComparison_directedColimitInj, directedColimit_eqPred_mk D hD,
    ← (directedColimit D).reindex_comp, Iso.inv_hom_id, (directedColimit D).reindex_id]

/-- The universal mediating morphism `directedColimitDesc D R g hg` is elementary whenever `R` and
each cocone leg `g i` are elementary. -/
theorem directedColimitDesc_isElementary
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsElementary)
    (R : Doctrine.{u', v', w'}) [R.IsElementary]
    (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (hgE : ∀ i : I, (g i).IsElementary) :
    @Doctrine.Hom.IsElementary (directedColimit D) R
      (directedColimit_isElementary D hD) _ (directedColimitDesc D R g hg) := by
  have := directedColimit_isElementary D hD
  refine ⟨directedColimitDesc_isPrimary D (fun h ↦ (hD h).toIsPrimary) R g hg
    (fun i ↦ (hgE i).toIsPrimary), fun x ↦ ?_⟩
  obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
  rw [directedColimit_eqPred_mk D hD, (directedColimitDesc D R g hg).app_reindex,
    directedColimitDesc_app, (hgE k).map_eq A, prodComparison_directedColimitDesc,
    R.reindex_comp, R.reindex_comp, R.reindex_comp, eq_eqToHom,
    ← R.reindex_comp, ← R.reindex_comp]

end Elementary

/-! ### 2. Existentiality (`Doctrine.IsExistential`) -/

section Existential

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w}) [∀ i, (D.obj i).IsExistential]

private lemma colim_existsQuant_mk_le_iff
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsExistential)
    (k : I) (C B : (D.obj k).C) (α : (D.obj k).fiber (C ⨯ B))
    (v : (directedColimit D).fiber (colimObjMk D k C)) :
    colimFiberMk D k C ((D.obj k).existsQuant C B α) ≤ v ↔
      (directedColimit D).reindex (colimProdIso D k C B).hom (colimFiberMk D k (C ⨯ B) α) ≤
        (directedColimit D).reindex prod.fst v := by
  obtain ⟨l, hl, β, rfl⟩ := colimFiber_exists_rep D k C v
  rw [← colimFiberMk_map D hl C ((D.obj k).existsQuant C B α),
    reindex_eqToHom_le_iff, (hD hl).map_exists C B α]
  let eIso : colimObjMk D k C ⨯ colimObjMk D k B ≅
      colimObjMk D l ((D.map (homOfLE hl)).base.obj C ⨯ (D.map (homOfLE hl)).base.obj B) :=
    prod.mapIso (eqToIso (colimObjMk_map_obj D hl C).symm)
      (eqToIso (colimObjMk_map_obj D hl B).symm) ≪≫
    colimProdIso D l ((D.map (homOfLE hl)).base.obj C) ((D.map (homOfLE hl)).base.obj B)
  have hlhs : (directedColimit D).reindex (colimProdIso D k C B).hom
        (colimFiberMk D k (C ⨯ B) α) =
      (directedColimit D).reindex eIso.hom
        (colimFiberMk D l _
          ((D.obj l).reindex (inv (prodComparison (D.map (homOfLE hl)).base C B))
            ((D.map (homOfLE hl)).app (C ⨯ B) α))) := by
    rw [← colimFiberMk_map D hl (C ⨯ B) α, ← (directedColimit D).reindex_comp,
      colimProdIso_hom_eqToHom_symm D hl C B, ← Category.assoc,
      (directedColimit D).reindex_comp, directedColimit_reindex_colimHomMk]
    rfl
  have hrhs : (directedColimit D).reindex prod.fst
        ((directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl C).symm)
          (colimFiberMk D l _ β)) =
      (directedColimit D).reindex eIso.hom
        (colimFiberMk D l _ ((D.obj l).reindex prod.fst β)) := by
    rw [← (directedColimit D).reindex_comp]
    have hp : (prod.fst : colimObjMk D k C ⨯ colimObjMk D k B ⟶ colimObjMk D k C) ≫
        eqToHom (colimObjMk_map_obj D hl C).symm =
        eIso.hom ≫ colimHomMk D l (prod.fst :
          (D.map (homOfLE hl)).base.obj C ⨯ (D.map (homOfLE hl)).base.obj B ⟶
          (D.map (homOfLE hl)).base.obj C) := by
      simp only [eIso, Iso.trans_hom, prod.mapIso_hom, eqToIso.hom, Category.assoc,
        colimProdIso_hom_fst, prod.map_fst]
    rw [hp, (directedColimit D).reindex_comp, directedColimit_reindex_colimHomMk]
  rw [hlhs, hrhs, reindex_iso_le_iff, colimFiberMk_le_iff, colimFiberMk_le_iff]
  constructor
  · rintro ⟨m, hm, hle⟩
    refine ⟨m, hm, ?_⟩
    rw [(hD hm).map_exists, (D.obj m).existsQuant_le_iff] at hle
    have hle' := (D.obj m).reindex_mono (prodComparison (D.map (homOfLE hm)).base _ _) hle
    rw [← (D.obj m).reindex_comp, IsIso.hom_inv_id, (D.obj m).reindex_id,
      ← (D.obj m).reindex_comp, prodComparison_fst, ← (D.map (homOfLE hm)).app_reindex] at hle'
    exact hle'
  · rintro ⟨m, hm, hle⟩
    refine ⟨m, hm, ?_⟩
    rw [(hD hm).map_exists, (D.obj m).existsQuant_le_iff]
    have hle' := (D.obj m).reindex_mono (inv (prodComparison (D.map (homOfLE hm)).base _ _)) hle
    refine hle'.trans_eq ?_
    rw [(D.map (homOfLE hm)).app_reindex, ← (D.obj m).reindex_comp, inv_prodComparison_map_fst]

private lemma colim_exists_leftAdj
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsExistential)
    (x y : (directedColimit D).C) (u : (directedColimit D).fiber (x ⨯ y)) :
    ∃ γ : (directedColimit D).fiber x,
      ∀ v : (directedColimit D).fiber x, γ ≤ v ↔ u ≤ (directedColimit D).reindex prod.fst v := by
  obtain ⟨k, C, B, rfl, rfl, α, hu⟩ := colimFiber_prod_exists_rep_obj D x y u
  simp only [eqToHom_refl, prod.map_id_id, (directedColimit D).reindex_id] at hu
  subst hu
  exact ⟨colimFiberMk D k C ((D.obj k).existsQuant C B α),
    colim_existsQuant_mk_le_iff D hD k C B α⟩

private lemma existsQuant_eqToHom {R : Doctrine.{u', v', w'}} [R.IsExistential]
    {X X' Y Y' : R.C} (eX : X = X') (eY : Y = Y') (α : R.fiber (X' ⨯ Y')) :
    R.reindex (eqToHom eX) (R.existsQuant X' Y' α) =
      R.existsQuant X Y (R.reindex (prod.map (eqToHom eX) (eqToHom eY)) α) := by
  subst eX
  subst eY
  simp

/-- The directed colimit of existential doctrines and existential morphisms is existential. -/
theorem directedColimit_isExistential
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsExistential) :
    (directedColimit D).IsExistential where
  toIsPrimary := directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary)
  exists_quant := by
    have := directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary)
    let exFun (x y : (directedColimit D).C) (u : (directedColimit D).fiber (x ⨯ y)) :
        (directedColimit D).fiber x :=
      (colim_exists_leftAdj D hD x y u).choose
    have hex_adj : ∀ (x y : (directedColimit D).C)
        (u : (directedColimit D).fiber (x ⨯ y)) (v : (directedColimit D).fiber x),
        exFun x y u ≤ v ↔ u ≤ (directedColimit D).reindex prod.fst v :=
      fun x y u v ↦ (colim_exists_leftAdj D hD x y u).choose_spec v
    have hex_mk : ∀ (k : I) (C B : (D.obj k).C) (α : (D.obj k).fiber (C ⨯ B)),
        exFun (colimObjMk D k C) (colimObjMk D k B)
          ((directedColimit D).reindex (colimProdIso D k C B).hom (colimFiberMk D k (C ⨯ B) α)) =
          colimFiberMk D k C ((D.obj k).existsQuant C B α) := fun k C B α ↦
      le_antisymm
        ((hex_adj _ _ _ _).mpr ((colim_existsQuant_mk_le_iff D hD k C B α _).mp le_rfl))
        ((colim_existsQuant_mk_le_iff D hD k C B α _).mpr ((hex_adj _ _ _ _).mp le_rfl))
    let ex : ∀ (x y : (directedColimit D).C),
        (directedColimit D).fiber (x ⨯ y) →o (directedColimit D).fiber x :=
      fun x y ↦
        { toFun := exFun x y
          monotone' := fun a b hab ↦
            (hex_adj x y a (exFun x y b)).mpr
              (hab.trans ((hex_adj x y b (exFun x y b)).mp le_rfl)) }
    refine ⟨ex, hex_adj, ?_, ?_⟩
    · intro x x' y f u
      obtain ⟨l, C, C', B, rfl, rfl, rfl, g, α, hf, hu⟩ := colimHom_prod_fiber_exists_rep D f u
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, prod.map_id_id,
        (directedColimit D).reindex_id] at hf hu
      subst hf
      subst hu
      change exFun _ _ _ = (directedColimit D).reindex (colimHomMk D l g) (exFun _ _ _)
      rw [hex_mk l C' B α, directedColimit_reindex_colimHomMk,
        ← (directedColimit D).reindex_comp]
      have hmap : prod.map (colimHomMk D l g) (𝟙 (colimObjMk D l B)) ≫
            (colimProdIso D l C' B).hom =
          (colimProdIso D l C B).hom ≫ colimHomMk D l (prod.map g (𝟙 B)) := by
        rw [← colimHomMk_id D l B, ← colimProdIso_hom_comp_colimHomMk_prod_map]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hmap, (directedColimit D).reindex_comp, directedColimit_reindex_colimHomMk,
        hex_mk l C B, (D.obj l).existsQuant_reindex_map_id]
    · intro x y u v
      obtain ⟨l, C, B, rfl, rfl, α, β, hu, hv⟩ := colimFiber_prod_and_fst_exists_rep D x y u v
      simp only [eqToHom_refl, prod.map_id_id, (directedColimit D).reindex_id] at hu hv
      subst hu
      subst hv
      change exFun _ _ _ = (directedColimit D).inf _ (exFun _ _ _) _
      rw [hex_mk l C B α, ← colimProdIso_hom_fst D l C B, (directedColimit D).reindex_comp,
        directedColimit_reindex_colimHomMk, ← (directedColimit D).reindex_inf,
        directedColimit_inf_mk D (fun h ↦ (hD h).toIsPrimary), hex_mk l C B,
        (D.obj l).existsQuant_inf_reindex_fst,
        directedColimit_inf_mk D (fun h ↦ (hD h).toIsPrimary)]

/-- Existential quantification in `directedColimit D` on same-index representatives, computed via
`colimProdIso`. -/
@[simp] theorem directedColimit_existsQuant_mk
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsExistential)
    (k : I) (C B : (D.obj k).C) (α : (D.obj k).fiber (C ⨯ B)) :
    @Doctrine.existsQuant (directedColimit D) (directedColimit_isExistential D hD)
        (colimObjMk D k C) (colimObjMk D k B)
        ((directedColimit D).reindex (colimProdIso D k C B).hom (colimFiberMk D k (C ⨯ B) α)) =
      colimFiberMk D k C ((D.obj k).existsQuant C B α) := by
  have := directedColimit_isExistential D hD
  exact ((directedColimit D).eq_existsQuant_of_adj
    (colim_existsQuant_mk_le_iff D hD k C B α)).symm

/-- Each colimit injection `directedColimitInj D i` is an existential doctrine morphism. -/
theorem directedColimitInj_isExistential
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsExistential) (i : I) :
    @Doctrine.Hom.IsExistential (D.obj i) (directedColimit D) _
      (directedColimit_isExistential D hD) (directedColimitInj D i) := by
  have := directedColimit_isExistential D hD
  refine ⟨directedColimitInj_isPrimary D (fun h ↦ (hD h).toIsPrimary) i, fun C B α ↦ ?_⟩
  rw [directedColimitInj_app, directedColimitInj_app, inv_prodComparison_directedColimitInj]
  exact (directedColimit_existsQuant_mk D hD i C B α).symm

/-- The universal mediating morphism `directedColimitDesc D R g hg` is existential whenever `R` and
each cocone leg `g i` are existential. -/
theorem directedColimitDesc_isExistential
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsExistential)
    (R : Doctrine.{u', v', w'}) [R.IsExistential]
    (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (hgE : ∀ i : I, (g i).IsExistential) :
    @Doctrine.Hom.IsExistential (directedColimit D) R
      (directedColimit_isExistential D hD) _ (directedColimitDesc D R g hg) := by
  have := directedColimit_isExistential D hD
  refine ⟨directedColimitDesc_isPrimary D (fun h ↦ (hD h).toIsPrimary) R g hg
    (fun i ↦ (hgE i).toIsPrimary), fun x y u ↦ ?_⟩
  obtain ⟨k, C, B, rfl, rfl, α, hu⟩ := colimFiber_prod_exists_rep_obj D x y u
  simp only [eqToHom_refl, prod.map_id_id, (directedColimit D).reindex_id] at hu
  subst hu
  rw [directedColimit_existsQuant_mk D hD, directedColimitDesc_app, (hgE k).map_exists,
    existsQuant_eqToHom (directedColimitDesc_base_obj D R g hg k C)
      (directedColimitDesc_base_obj D R g hg k B),
    (directedColimitDesc D R g hg).app_reindex, directedColimitDesc_app,
    ← R.reindex_comp, ← R.reindex_comp, ← R.reindex_comp, Category.assoc,
    inv_prodComparison_directedColimitDesc_comp]

end Existential

/-! ### 3. Universality (`Doctrine.IsUniversal`) -/

section Universal

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w}) [∀ i, (D.obj i).IsUniversal]

private lemma colim_le_forallQuant_mk_iff
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsUniversal)
    (k : I) (C B : (D.obj k).C) (α : (D.obj k).fiber (C ⨯ B))
    (v : (directedColimit D).fiber (colimObjMk D k C)) :
    v ≤ colimFiberMk D k C ((D.obj k).forallQuant C B α) ↔
      (directedColimit D).reindex prod.fst v ≤
        (directedColimit D).reindex (colimProdIso D k C B).hom (colimFiberMk D k (C ⨯ B) α) := by
  obtain ⟨l, hl, β, rfl⟩ := colimFiber_exists_rep D k C v
  rw [← colimFiberMk_map D hl C ((D.obj k).forallQuant C B α),
    reindex_eqToHom_le_iff, (hD hl).map_forall C B α]
  let eIso : colimObjMk D k C ⨯ colimObjMk D k B ≅
      colimObjMk D l ((D.map (homOfLE hl)).base.obj C ⨯ (D.map (homOfLE hl)).base.obj B) :=
    prod.mapIso (eqToIso (colimObjMk_map_obj D hl C).symm)
      (eqToIso (colimObjMk_map_obj D hl B).symm) ≪≫
    colimProdIso D l ((D.map (homOfLE hl)).base.obj C) ((D.map (homOfLE hl)).base.obj B)
  have hrhs : (directedColimit D).reindex (colimProdIso D k C B).hom
        (colimFiberMk D k (C ⨯ B) α) =
      (directedColimit D).reindex eIso.hom
        (colimFiberMk D l _
          ((D.obj l).reindex (inv (prodComparison (D.map (homOfLE hl)).base C B))
            ((D.map (homOfLE hl)).app (C ⨯ B) α))) := by
    rw [← colimFiberMk_map D hl (C ⨯ B) α, ← (directedColimit D).reindex_comp,
      colimProdIso_hom_eqToHom_symm D hl C B, ← Category.assoc,
      (directedColimit D).reindex_comp, directedColimit_reindex_colimHomMk]
    rfl
  have hlhs : (directedColimit D).reindex prod.fst
        ((directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl C).symm)
          (colimFiberMk D l _ β)) =
      (directedColimit D).reindex eIso.hom
        (colimFiberMk D l _ ((D.obj l).reindex prod.fst β)) := by
    rw [← (directedColimit D).reindex_comp]
    have hp : (prod.fst : colimObjMk D k C ⨯ colimObjMk D k B ⟶ colimObjMk D k C) ≫
        eqToHom (colimObjMk_map_obj D hl C).symm =
        eIso.hom ≫ colimHomMk D l (prod.fst :
          (D.map (homOfLE hl)).base.obj C ⨯ (D.map (homOfLE hl)).base.obj B ⟶
          (D.map (homOfLE hl)).base.obj C) := by
      simp only [eIso, Iso.trans_hom, prod.mapIso_hom, eqToIso.hom, Category.assoc,
        colimProdIso_hom_fst, prod.map_fst]
    rw [hp, (directedColimit D).reindex_comp, directedColimit_reindex_colimHomMk]
  rw [hlhs, hrhs, reindex_iso_le_iff, colimFiberMk_le_iff, colimFiberMk_le_iff]
  constructor
  · rintro ⟨m, hm, hle⟩
    refine ⟨m, hm, ?_⟩
    rw [(hD hm).map_forall, (D.obj m).le_forallQuant_iff] at hle
    have hle' := (D.obj m).reindex_mono (prodComparison (D.map (homOfLE hm)).base _ _) hle
    rw [← (D.obj m).reindex_comp, prodComparison_fst, ← (D.map (homOfLE hm)).app_reindex,
      ← (D.obj m).reindex_comp, IsIso.hom_inv_id, (D.obj m).reindex_id] at hle'
    exact hle'
  · rintro ⟨m, hm, hle⟩
    refine ⟨m, hm, ?_⟩
    rw [(hD hm).map_forall, (D.obj m).le_forallQuant_iff]
    have hle' := (D.obj m).reindex_mono (inv (prodComparison (D.map (homOfLE hm)).base _ _)) hle
    rw [(D.map (homOfLE hm)).app_reindex, ← (D.obj m).reindex_comp,
      inv_prodComparison_map_fst] at hle'
    exact hle'

private lemma colim_exists_rightAdj
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsUniversal)
    (x y : (directedColimit D).C) (u : (directedColimit D).fiber (x ⨯ y)) :
    ∃ γ : (directedColimit D).fiber x,
      ∀ v : (directedColimit D).fiber x, v ≤ γ ↔ (directedColimit D).reindex prod.fst v ≤ u := by
  obtain ⟨k, C, B, rfl, rfl, α, hu⟩ := colimFiber_prod_exists_rep_obj D x y u
  simp only [eqToHom_refl, prod.map_id_id, (directedColimit D).reindex_id] at hu
  subst hu
  exact ⟨colimFiberMk D k C ((D.obj k).forallQuant C B α),
    colim_le_forallQuant_mk_iff D hD k C B α⟩

private lemma forallQuant_eqToHom {R : Doctrine.{u', v', w'}} [R.IsUniversal]
    {X X' Y Y' : R.C} (eX : X = X') (eY : Y = Y') (α : R.fiber (X' ⨯ Y')) :
    R.reindex (eqToHom eX) (R.forallQuant X' Y' α) =
      R.forallQuant X Y (R.reindex (prod.map (eqToHom eX) (eqToHom eY)) α) := by
  subst eX
  subst eY
  simp

/-- The directed colimit of universal doctrines and universal morphisms is universal. -/
theorem directedColimit_isUniversal
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsUniversal) :
    (directedColimit D).IsUniversal where
  exists_quant := by
    let faFun (x y : (directedColimit D).C) (u : (directedColimit D).fiber (x ⨯ y)) :
        (directedColimit D).fiber x :=
      (colim_exists_rightAdj D hD x y u).choose
    have hfa_adj : ∀ (x y : (directedColimit D).C)
        (v : (directedColimit D).fiber x) (u : (directedColimit D).fiber (x ⨯ y)),
        v ≤ faFun x y u ↔ (directedColimit D).reindex prod.fst v ≤ u :=
      fun x y v u ↦ (colim_exists_rightAdj D hD x y u).choose_spec v
    have hfa_mk : ∀ (k : I) (C B : (D.obj k).C) (α : (D.obj k).fiber (C ⨯ B)),
        faFun (colimObjMk D k C) (colimObjMk D k B)
          ((directedColimit D).reindex (colimProdIso D k C B).hom (colimFiberMk D k (C ⨯ B) α)) =
          colimFiberMk D k C ((D.obj k).forallQuant C B α) := fun k C B α ↦
      le_antisymm
        ((colim_le_forallQuant_mk_iff D hD k C B α _).mpr ((hfa_adj _ _ _ _).mp le_rfl))
        ((hfa_adj _ _ _ _).mpr ((colim_le_forallQuant_mk_iff D hD k C B α _).mp le_rfl))
    let fa : ∀ (x y : (directedColimit D).C),
        (directedColimit D).fiber (x ⨯ y) →o (directedColimit D).fiber x :=
      fun x y ↦
        { toFun := faFun x y
          monotone' := fun a b hab ↦
            (hfa_adj x y (faFun x y a) b).mpr
              (((hfa_adj x y (faFun x y a) a).mp le_rfl).trans hab) }
    refine ⟨fa, hfa_adj, ?_⟩
    intro x x' y f u
    obtain ⟨l, C, C', B, rfl, rfl, rfl, g, α, hf, hu⟩ := colimHom_prod_fiber_exists_rep D f u
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, prod.map_id_id,
      (directedColimit D).reindex_id] at hf hu
    subst hf
    subst hu
    change (directedColimit D).reindex (colimHomMk D l g) (faFun _ _ _) = faFun _ _ _
    rw [hfa_mk l C' B α, directedColimit_reindex_colimHomMk,
      ← (directedColimit D).reindex_comp]
    have hmap : prod.map (colimHomMk D l g) (𝟙 (colimObjMk D l B)) ≫
          (colimProdIso D l C' B).hom =
        (colimProdIso D l C B).hom ≫ colimHomMk D l (prod.map g (𝟙 B)) := by
      rw [← colimHomMk_id D l B, ← colimProdIso_hom_comp_colimHomMk_prod_map]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hmap, (directedColimit D).reindex_comp, directedColimit_reindex_colimHomMk,
      hfa_mk l C B, (D.obj l).forallQuant_reindex_map_id]

/-- Universal quantification in `directedColimit D` on same-index representatives, computed via
`colimProdIso`. -/
@[simp] theorem directedColimit_forallQuant_mk
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsUniversal)
    (k : I) (C B : (D.obj k).C) (α : (D.obj k).fiber (C ⨯ B)) :
    @Doctrine.forallQuant (directedColimit D) (directedColimit_isUniversal D hD)
        (colimObjMk D k C) (colimObjMk D k B)
        ((directedColimit D).reindex (colimProdIso D k C B).hom (colimFiberMk D k (C ⨯ B) α)) =
      colimFiberMk D k C ((D.obj k).forallQuant C B α) := by
  have := directedColimit_isUniversal D hD
  exact ((directedColimit D).eq_forallQuant_of_adj
    (colim_le_forallQuant_mk_iff D hD k C B α)).symm

/-- Each colimit injection `directedColimitInj D i` is a universal doctrine morphism. -/
theorem directedColimitInj_isUniversal
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsUniversal) (i : I) :
    @Doctrine.Hom.IsUniversal (D.obj i) (directedColimit D) _
      (directedColimit_isUniversal D hD) (directedColimitInj D i) := by
  have := directedColimit_isUniversal D hD
  refine ⟨fun C B α ↦ ?_⟩
  rw [directedColimitInj_app, directedColimitInj_app, inv_prodComparison_directedColimitInj]
  exact (directedColimit_forallQuant_mk D hD i C B α).symm

/-- The universal mediating morphism `directedColimitDesc D R g hg` is universal whenever `R` and
each cocone leg `g i` are universal. -/
theorem directedColimitDesc_isUniversal
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsUniversal)
    (R : Doctrine.{u', v', w'}) [R.IsUniversal]
    (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (hgU : ∀ i : I, (g i).IsUniversal) :
    @Doctrine.Hom.IsUniversal (directedColimit D) R
      (directedColimit_isUniversal D hD) _ (directedColimitDesc D R g hg) := by
  have := directedColimit_isUniversal D hD
  refine ⟨fun x y u ↦ ?_⟩
  obtain ⟨k, C, B, rfl, rfl, α, hu⟩ := colimFiber_prod_exists_rep_obj D x y u
  simp only [eqToHom_refl, prod.map_id_id, (directedColimit D).reindex_id] at hu
  subst hu
  rw [directedColimit_forallQuant_mk D hD, directedColimitDesc_app, (hgU k).map_forall,
    forallQuant_eqToHom (directedColimitDesc_base_obj D R g hg k C)
      (directedColimitDesc_base_obj D R g hg k B),
    (directedColimitDesc D R g hg).app_reindex, directedColimitDesc_app,
    ← R.reindex_comp, ← R.reindex_comp, ← R.reindex_comp, Category.assoc,
    inv_prodComparison_directedColimitDesc_comp]

end Universal

end Papers.arxiv_2310_08374
