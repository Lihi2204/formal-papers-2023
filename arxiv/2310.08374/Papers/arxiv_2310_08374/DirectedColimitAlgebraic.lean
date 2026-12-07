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

/-!
# Algebraic and Propositional Structure of Directed Colimits of Doctrines

This module formalizes the algebraic and propositional part of Proposition `prop:addit_struct`
(Section 3 and Appendix A.1 of Francesca Guffanti, "Rich doctrines and Henkin's Theorem",
`arXiv:2310.08374v2`), proving that directed colimits of doctrines preserve and reflect all seven
algebraic and propositional doctrine structures:

1. Primary (`Doctrine.IsPrimary`): `directedColimit_isPrimary`, `directedColimit_top_mk`,
   `directedColimit_inf_mk`, `directedColimitInj_isPrimary`, `directedColimitDesc_isPrimary`.
2. Bottom (`Doctrine.HasBot`): `directedColimit_hasBot`, `directedColimit_bot_mk`,
   `directedColimitInj_hasBot`, `directedColimitDesc_hasBot`.
3. Bounded (`Doctrine.IsBounded`): `directedColimit_isBounded`, `directedColimit_boundedTop_mk`,
   `directedColimitInj_isBounded`, `directedColimitDesc_isBounded`.
4. Finite joins (`Doctrine.HasFiniteJoins`): `directedColimit_hasFiniteJoins`,
   `directedColimit_sup_mk`, `directedColimitInj_hasFiniteJoins`,
   `directedColimitDesc_hasFiniteJoins`.
5. Implicational (`Doctrine.IsImplicative`): `directedColimit_isImplicative`,
   `directedColimit_imp_mk`, `directedColimit_neg_mk`, `directedColimitInj_isImplicative`,
   `directedColimitDesc_isImplicative`.
6. Heyting (`Doctrine.IsHeyting`): `directedColimit_isHeyting`, `directedColimitInj_isHeyting`,
   `directedColimitDesc_isHeyting`.
7. Boolean (`Doctrine.IsBoolean`): `directedColimit_isBoolean`, `directedColimitInj_isBoolean`,
   `directedColimitDesc_isBoolean`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits

universe uI u v w u' v' w' u'' v'' w''

section Helpers

private lemma hom_eq_comp_app {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} {φ : Doctrine.Hom P Q} {ψ : Doctrine.Hom Q R}
    {χ : Doctrine.Hom P R} (h : χ = φ.comp ψ) (A : P.C) (α : P.fiber A) :
    χ.app A α =
      R.reindex (eqToHom (hom_eq_comp_obj h A)) (ψ.app (φ.base.obj A) (φ.app A α)) := by
  subst h
  change ψ.app (φ.base.obj A) (φ.app A α) =
    R.reindex (𝟙 _) (ψ.app (φ.base.obj A) (φ.app A α))
  simp

private lemma dmap_app_le_trans {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {k l m : I} (hkl : k ≤ l) (hlm : l ≤ m) {A : (D.obj k).C} {α β : (D.obj k).fiber A}
    (h : (D.map (homOfLE hkl)).app A α ≤ (D.map (homOfLE hkl)).app A β) :
    (D.map (homOfLE (hkl.trans hlm))).app A α ≤
      (D.map (homOfLE (hkl.trans hlm))).app A β := by
  have h1 := (D.obj m).reindex_mono (eqToHom (dmap_trans_obj D hkl hlm A))
    ((D.map (homOfLE hlm)).app_mono _ h)
  rw [← hom_eq_comp_app (dmap_trans D hkl hlm),
    ← hom_eq_comp_app (dmap_trans D hkl hlm)] at h1
  exact h1

private lemma reindex_eqToHom_le_iff {P : Doctrine.{u, v, w}} {X Y : P.C} (e : X = Y)
    (α β : P.fiber Y) :
    P.reindex (eqToHom e) α ≤ P.reindex (eqToHom e) β ↔ α ≤ β := by
  subst e
  simp

private lemma le_reindex_eqToHom_iff {P : Doctrine.{u, v, w}} {X Y : P.C} (e : X = Y)
    (α : P.fiber X) (β : P.fiber Y) :
    α ≤ P.reindex (eqToHom e) β ↔ P.reindex (eqToHom e.symm) α ≤ β := by
  subst e
  simp

private lemma reindex_eqToHom_le_iff_left {P : Doctrine.{u, v, w}} {X Y : P.C} (e : X = Y)
    (α : P.fiber Y) (β : P.fiber X) :
    P.reindex (eqToHom e) α ≤ β ↔ α ≤ P.reindex (eqToHom e.symm) β := by
  subst e
  simp

private lemma reindex_colimHomMk_lift {I : Type uI} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] (D : I ⥤ Doctrine.{u, v, w}) {k l : I} (hl : k ≤ l)
    {A B : (D.obj k).C} (f' : A ⟶ B)
    (γ : (D.obj l).fiber ((D.map (homOfLE hl)).base.obj B)) :
    (directedColimit D).reindex (colimHomMk D k f')
        ((directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
          (colimFiberMk D l _ γ)) =
      (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl A).symm)
        (colimFiberMk D l _ ((D.obj l).reindex ((D.map (homOfLE hl)).base.map f') γ)) := by
  have hstep : colimHomMk D k f' ≫ eqToHom (colimObjMk_map_obj D hl B).symm =
      eqToHom (colimObjMk_map_obj D hl A).symm ≫
        colimHomMk D l ((D.map (homOfLE hl)).base.map f') := by
    rw [colimHomMk_map D hl f']
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← (directedColimit D).reindex_comp, hstep, (directedColimit D).reindex_comp,
    directedColimit_reindex_colimHomMk]

private lemma colim_top_le_mk {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (D : I ⥤ Doctrine.{u, v, w}) (t : ∀ i (A : (D.obj i).C), (D.obj i).fiber A)
    (ht_le : ∀ i A a, a ≤ t i A)
    (ht_map : ∀ {i j : I} (h : i ≤ j) (A : (D.obj i).C),
      (D.map (homOfLE h)).app A (t i A) = t j ((D.map (homOfLE h)).base.obj A))
    (k : I) (A : (D.obj k).C) (u : (directedColimit D).fiber (colimObjMk D k A)) :
    u ≤ colimFiberMk D k A (t k A) := by
  obtain ⟨l, hl, γ, rfl⟩ := colimFiber_exists_rep D k A u
  rw [← colimFiberMk_map D hl A (t k A), reindex_eqToHom_le_iff, ht_map hl A]
  exact colimFiberMk_mono D l _ (ht_le l _ γ)

private lemma colim_exists_top {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (D : I ⥤ Doctrine.{u, v, w}) (t : ∀ i (A : (D.obj i).C), (D.obj i).fiber A)
    (ht_le : ∀ i A a, a ≤ t i A)
    (ht_map : ∀ {i j : I} (h : i ≤ j) (A : (D.obj i).C),
      (D.map (homOfLE h)).app A (t i A) = t j ((D.map (homOfLE h)).base.obj A))
    (x : (directedColimit D).C) :
    ∃ tX : (directedColimit D).fiber x, ∀ u : (directedColimit D).fiber x, u ≤ tX := by
  obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
  exact ⟨colimFiberMk D k A (t k A), colim_top_le_mk D t ht_le ht_map k A⟩

private lemma colim_reindex_top {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (D : I ⥤ Doctrine.{u, v, w}) (t : ∀ i (A : (D.obj i).C), (D.obj i).fiber A)
    (ht_le : ∀ i A a, a ≤ t i A)
    (ht_map : ∀ {i j : I} (h : i ≤ j) (A : (D.obj i).C),
      (D.map (homOfLE h)).app A (t i A) = t j ((D.map (homOfLE h)).base.obj A))
    (ht_reindex : ∀ i {A B : (D.obj i).C} (f : A ⟶ B), (D.obj i).reindex f (t i B) = t i A)
    {x y : (directedColimit D).C} (f : x ⟶ y) (tY : (directedColimit D).fiber y)
    (htY : ∀ u : (directedColimit D).fiber y, u ≤ tY)
    (u : (directedColimit D).fiber x) :
    u ≤ (directedColimit D).reindex f tY := by
  obtain ⟨k, A, B, f', rfl, rfl, rfl⟩ := colimHom_exists_rep_obj D f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have htEq : tY = colimFiberMk D k B (t k B) :=
    le_antisymm (colim_top_le_mk D t ht_le ht_map k B tY) (htY _)
  rw [htEq, directedColimit_reindex_colimHomMk, ht_reindex k f']
  exact colim_top_le_mk D t ht_le ht_map k A u

end Helpers

/-! ### 1. Primary structure -/

section Primary

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w}) [∀ i, (D.obj i).IsPrimary]

private lemma colim_le_inf_mk_iff
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsPrimary)
    (k : I) (A : (D.obj k).C) (α β : (D.obj k).fiber A)
    (w : (directedColimit D).fiber (colimObjMk D k A)) :
    w ≤ colimFiberMk D k A ((D.obj k).inf A α β) ↔
      w ≤ colimFiberMk D k A α ∧ w ≤ colimFiberMk D k A β := by
  obtain ⟨l, hl, γ, rfl⟩ := colimFiber_exists_rep D k A w
  rw [← colimFiberMk_map D hl A ((D.obj k).inf A α β),
    ← colimFiberMk_map D hl A α, ← colimFiberMk_map D hl A β,
    reindex_eqToHom_le_iff, reindex_eqToHom_le_iff, reindex_eqToHom_le_iff,
    (hD hl).map_inf A α β]
  set B := (D.map (homOfLE hl)).base.obj A
  set α' := (D.map (homOfLE hl)).app A α
  set β' := (D.map (homOfLE hl)).app A β
  constructor
  · intro h
    exact ⟨h.trans (colimFiberMk_mono D l B ((D.obj l).inf_le_left α' β')),
      h.trans (colimFiberMk_mono D l B ((D.obj l).inf_le_right α' β'))⟩
  · rintro ⟨h1, h2⟩
    rw [colimFiberMk_le_iff] at h1 h2 ⊢
    rcases h1 with ⟨m₁, hm₁, hle₁⟩
    rcases h2 with ⟨m₂, hm₂, hle₂⟩
    obtain ⟨m, h₁, h₂⟩ := exists_ge_ge m₁ m₂
    refine ⟨m, hm₁.trans h₁, ?_⟩
    rw [(hD (hm₁.trans h₁)).map_inf B α' β']
    exact (D.obj m).le_inf
      (dmap_app_le_trans D hm₁ h₁ hle₁)
      (dmap_app_le_trans D hm₂ h₂ hle₂)

/-- The directed colimit of primary doctrines and primary morphisms is primary. -/
theorem directedColimit_isPrimary
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsPrimary) :
    (directedColimit D).IsPrimary where
  exists_top := colim_exists_top D (fun i A ↦ (D.obj i).top A)
    (fun i _ a ↦ (D.obj i).le_top a) (fun h A ↦ (hD h).map_top A)
  exists_inf x u v := by
    obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
    obtain ⟨l, hl, α, β, rfl, rfl⟩ := colimFiber_exists_rep₂ D k A u v
    refine ⟨(directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl A).symm)
      (colimFiberMk D l _ ((D.obj l).inf _ α β)), fun w ↦ ?_⟩
    rw [le_reindex_eqToHom_iff, le_reindex_eqToHom_iff, le_reindex_eqToHom_iff]
    exact colim_le_inf_mk_iff D hD l _ α β _
  reindex_top := colim_reindex_top D (fun i A ↦ (D.obj i).top A)
    (fun i _ a ↦ (D.obj i).le_top a) (fun h A ↦ (hD h).map_top A)
    (fun i {_ _} f ↦ (D.obj i).reindex_top f)
  reindex_inf {x y} f a b m hm w := by
    obtain ⟨k, A, B, f', rfl, rfl, rfl⟩ := colimHom_exists_rep_obj D f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨l, hl, α, β, rfl, rfl⟩ := colimFiber_exists_rep₂ D k B a b
    have hmEq : m = (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
        (colimFiberMk D l _ ((D.obj l).inf _ α β)) := by
      have hspec : ∀ z, z ≤ (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
            (colimFiberMk D l _ ((D.obj l).inf _ α β)) ↔
          z ≤ (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
            (colimFiberMk D l _ α) ∧
          z ≤ (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
            (colimFiberMk D l _ β) := fun z ↦ by
        rw [le_reindex_eqToHom_iff, le_reindex_eqToHom_iff, le_reindex_eqToHom_iff]
        exact colim_le_inf_mk_iff D hD l _ α β _
      exact le_antisymm ((hspec m).mpr ((hm m).mp le_rfl)) ((hm _).mpr ((hspec _).mp le_rfl))
    rw [hmEq, reindex_colimHomMk_lift, reindex_colimHomMk_lift, reindex_colimHomMk_lift,
      (D.obj l).reindex_inf, le_reindex_eqToHom_iff, le_reindex_eqToHom_iff,
      le_reindex_eqToHom_iff]
    exact colim_le_inf_mk_iff D hD l _ _ _ _

/-- Top element of `directedColimit D` on a representative object `colimObjMk D k A`. -/
@[simp] theorem directedColimit_top_mk
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsPrimary)
    (k : I) (A : (D.obj k).C) :
    @Doctrine.top (directedColimit D) (directedColimit_isPrimary D hD) (colimObjMk D k A) =
      colimFiberMk D k A ((D.obj k).top A) := by
  have := directedColimit_isPrimary D hD
  exact ((directedColimit D).eq_top_of_forall_le
    (colim_top_le_mk D (fun i B ↦ (D.obj i).top B) (fun i _ a ↦ (D.obj i).le_top a)
      (fun h B ↦ (hD h).map_top B) k A)).symm

/-- Binary meet in `directedColimit D` on same-index representatives. -/
@[simp] theorem directedColimit_inf_mk
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsPrimary)
    (k : I) (A : (D.obj k).C) (α β : (D.obj k).fiber A) :
    @Doctrine.inf (directedColimit D) (directedColimit_isPrimary D hD)
        (colimObjMk D k A) (colimFiberMk D k A α) (colimFiberMk D k A β) =
      colimFiberMk D k A ((D.obj k).inf A α β) := by
  have := directedColimit_isPrimary D hD
  exact ((directedColimit D).eq_inf_of_iff (colim_le_inf_mk_iff D hD k A α β)).symm

/-- Each colimit injection `directedColimitInj D i` is a primary doctrine morphism. -/
theorem directedColimitInj_isPrimary
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsPrimary) (i : I) :
    @Doctrine.Hom.IsPrimary (D.obj i) (directedColimit D) _
      (directedColimit_isPrimary D hD) (directedColimitInj D i) := by
  have := directedColimit_isPrimary D hD
  exact
    { map_top := fun A ↦ by simp [directedColimit_top_mk D hD]
      map_inf := fun A α β ↦ by simp [directedColimit_inf_mk D hD] }

/-- The universal mediating morphism `directedColimitDesc D R g hg` is primary whenever `R` and
each cocone leg `g i` are primary. -/
theorem directedColimitDesc_isPrimary
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsPrimary)
    (R : Doctrine.{u', v', w'}) [R.IsPrimary]
    (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (hgP : ∀ i : I, (g i).IsPrimary) :
    @Doctrine.Hom.IsPrimary (directedColimit D) R
      (directedColimit_isPrimary D hD) _ (directedColimitDesc D R g hg) := by
  have := directedColimit_isPrimary D hD
  refine ⟨fun x ↦ ?_, fun x u v ↦ ?_⟩
  · obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
    rw [directedColimit_top_mk D hD, directedColimitDesc_app, (hgP k).map_top, R.reindex_top]
  · obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
    obtain ⟨l, hl, α, β, rfl, rfl⟩ := colimFiber_exists_rep₂ D k A u v
    rw [← (directedColimit D).reindex_inf, (directedColimitDesc D R g hg).app_reindex,
      (directedColimitDesc D R g hg).app_reindex, (directedColimitDesc D R g hg).app_reindex,
      directedColimit_inf_mk D hD, directedColimitDesc_app, directedColimitDesc_app,
      directedColimitDesc_app, (hgP l).map_inf, R.reindex_inf, R.reindex_inf]

end Primary

/-! ### 2. Bottom elements and bounded structure -/

section BotAndBounded

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w})

private lemma colim_bot_le_mk [∀ i, (D.obj i).HasBot]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasBot)
    (k : I) (A : (D.obj k).C) (u : (directedColimit D).fiber (colimObjMk D k A)) :
    colimFiberMk D k A ((D.obj k).bot A) ≤ u := by
  obtain ⟨l, hl, γ, rfl⟩ := colimFiber_exists_rep D k A u
  rw [← colimFiberMk_map D hl A ((D.obj k).bot A), reindex_eqToHom_le_iff, (hD hl).map_bot A]
  exact colimFiberMk_mono D l _ ((D.obj l).bot_le γ)

/-- The directed colimit of doctrines with bottom elements and bottom-preserving morphisms has
bottom elements. -/
theorem directedColimit_hasBot [∀ i, (D.obj i).HasBot]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasBot) :
    (directedColimit D).HasBot where
  exists_bot x := by
    obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
    exact ⟨colimFiberMk D k A ((D.obj k).bot A), colim_bot_le_mk D hD k A⟩
  reindex_bot {x y} f bY hbY u := by
    obtain ⟨k, A, B, f', rfl, rfl, rfl⟩ := colimHom_exists_rep_obj D f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hbEq : bY = colimFiberMk D k B ((D.obj k).bot B) :=
      le_antisymm (hbY _) (colim_bot_le_mk D hD k B bY)
    rw [hbEq, directedColimit_reindex_colimHomMk, (D.obj k).reindex_bot f']
    exact colim_bot_le_mk D hD k A u

/-- Bottom element of `directedColimit D` on a representative object `colimObjMk D k A`. -/
@[simp] theorem directedColimit_bot_mk [∀ i, (D.obj i).HasBot]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasBot)
    (k : I) (A : (D.obj k).C) :
    @Doctrine.bot (directedColimit D) (directedColimit_hasBot D hD) (colimObjMk D k A) =
      colimFiberMk D k A ((D.obj k).bot A) := by
  have := directedColimit_hasBot D hD
  exact ((directedColimit D).eq_bot_of_forall_le (colim_bot_le_mk D hD k A)).symm

/-- Each colimit injection `directedColimitInj D i` preserves bottom elements. -/
theorem directedColimitInj_hasBot [∀ i, (D.obj i).HasBot]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasBot) (i : I) :
    @Doctrine.Hom.HasBot (D.obj i) (directedColimit D) _
      (directedColimit_hasBot D hD) (directedColimitInj D i) := by
  have := directedColimit_hasBot D hD
  exact ⟨fun A ↦ by simp [directedColimit_bot_mk D hD]⟩

/-- The universal mediating morphism `directedColimitDesc D R g hg` preserves bottom elements
whenever `R` and each cocone leg `g i` do. -/
theorem directedColimitDesc_hasBot [∀ i, (D.obj i).HasBot]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasBot)
    (R : Doctrine.{u', v', w'}) [R.HasBot]
    (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (hgB : ∀ i : I, (g i).HasBot) :
    @Doctrine.Hom.HasBot (directedColimit D) R
      (directedColimit_hasBot D hD) _ (directedColimitDesc D R g hg) := by
  have := directedColimit_hasBot D hD
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
  rw [directedColimit_bot_mk D hD, directedColimitDesc_app, (hgB k).map_bot, R.reindex_bot]

/-- The directed colimit of bounded doctrines and bounded morphisms is bounded. -/
theorem directedColimit_isBounded [∀ i, (D.obj i).IsBounded]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsBounded) :
    (directedColimit D).IsBounded where
  toHasBot := directedColimit_hasBot D (fun h ↦ (hD h).toHasBot)
  exists_top := colim_exists_top D (fun i A ↦ (D.obj i).boundedTop A)
    (fun i _ a ↦ (D.obj i).le_boundedTop a) (fun h A ↦ (hD h).map_top A)
  reindex_top := colim_reindex_top D (fun i A ↦ (D.obj i).boundedTop A)
    (fun i _ a ↦ (D.obj i).le_boundedTop a) (fun h A ↦ (hD h).map_top A)
    (fun i {_ _} f ↦ (D.obj i).reindex_boundedTop f)

/-- Bounded top element of `directedColimit D` on a representative object `colimObjMk D k A`. -/
@[simp] theorem directedColimit_boundedTop_mk [∀ i, (D.obj i).IsBounded]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsBounded)
    (k : I) (A : (D.obj k).C) :
    @Doctrine.boundedTop (directedColimit D) (directedColimit_isBounded D hD)
        (colimObjMk D k A) =
      colimFiberMk D k A ((D.obj k).boundedTop A) := by
  have := directedColimit_isBounded D hD
  exact le_antisymm
    (colim_top_le_mk D (fun i B ↦ (D.obj i).boundedTop B)
      (fun i _ a ↦ (D.obj i).le_boundedTop a) (fun h B ↦ (hD h).map_top B) k A _)
    ((directedColimit D).le_boundedTop _)

/-- Each colimit injection `directedColimitInj D i` is a bounded doctrine morphism. -/
theorem directedColimitInj_isBounded [∀ i, (D.obj i).IsBounded]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsBounded) (i : I) :
    @Doctrine.Hom.IsBounded (D.obj i) (directedColimit D) _
      (directedColimit_isBounded D hD) (directedColimitInj D i) := by
  have := directedColimit_isBounded D hD
  exact
    { toHasBot := directedColimitInj_hasBot D (fun h ↦ (hD h).toHasBot) i
      map_top := fun A ↦ by simp [directedColimit_boundedTop_mk D hD] }

/-- The universal mediating morphism `directedColimitDesc D R g hg` is bounded whenever `R` and
each cocone leg `g i` are bounded. -/
theorem directedColimitDesc_isBounded [∀ i, (D.obj i).IsBounded]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsBounded)
    (R : Doctrine.{u', v', w'}) [R.IsBounded]
    (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (hgB : ∀ i : I, (g i).IsBounded) :
    @Doctrine.Hom.IsBounded (directedColimit D) R
      (directedColimit_isBounded D hD) _ (directedColimitDesc D R g hg) := by
  have := directedColimit_isBounded D hD
  refine ⟨directedColimitDesc_hasBot D (fun h ↦ (hD h).toHasBot) R g hg
    (fun i ↦ (hgB i).toHasBot), fun x ↦ ?_⟩
  obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
  rw [directedColimit_boundedTop_mk D hD, directedColimitDesc_app, (hgB k).map_top,
    R.reindex_boundedTop]

end BotAndBounded

/-! ### 3. Finite joins (binary joins and bottom) -/

section FiniteJoins

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w}) [∀ i, (D.obj i).HasFiniteJoins]

private lemma colim_sup_mk_le_iff
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasFiniteJoins)
    (k : I) (A : (D.obj k).C) (α β : (D.obj k).fiber A)
    (w : (directedColimit D).fiber (colimObjMk D k A)) :
    colimFiberMk D k A ((D.obj k).sup A α β) ≤ w ↔
      colimFiberMk D k A α ≤ w ∧ colimFiberMk D k A β ≤ w := by
  obtain ⟨l, hl, γ, rfl⟩ := colimFiber_exists_rep D k A w
  rw [← colimFiberMk_map D hl A ((D.obj k).sup A α β),
    ← colimFiberMk_map D hl A α, ← colimFiberMk_map D hl A β,
    reindex_eqToHom_le_iff, reindex_eqToHom_le_iff, reindex_eqToHom_le_iff,
    (hD hl).map_sup A α β]
  set B := (D.map (homOfLE hl)).base.obj A
  set α' := (D.map (homOfLE hl)).app A α
  set β' := (D.map (homOfLE hl)).app A β
  constructor
  · intro h
    exact ⟨(colimFiberMk_mono D l B ((D.obj l).le_sup_left α' β')).trans h,
      (colimFiberMk_mono D l B ((D.obj l).le_sup_right α' β')).trans h⟩
  · rintro ⟨h1, h2⟩
    rw [colimFiberMk_le_iff] at h1 h2 ⊢
    rcases h1 with ⟨m₁, hm₁, hle₁⟩
    rcases h2 with ⟨m₂, hm₂, hle₂⟩
    obtain ⟨m, h₁, h₂⟩ := exists_ge_ge m₁ m₂
    refine ⟨m, hm₁.trans h₁, ?_⟩
    rw [(hD (hm₁.trans h₁)).map_sup B α' β']
    exact (D.obj m).sup_le
      (dmap_app_le_trans D hm₁ h₁ hle₁)
      (dmap_app_le_trans D hm₂ h₂ hle₂)

/-- The directed colimit of doctrines with finite joins and join-preserving morphisms has finite
joins. -/
theorem directedColimit_hasFiniteJoins
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasFiniteJoins) :
    (directedColimit D).HasFiniteJoins where
  toHasBot := directedColimit_hasBot D (fun h ↦ (hD h).toHasBot)
  exists_sup x u v := by
    obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
    obtain ⟨l, hl, α, β, rfl, rfl⟩ := colimFiber_exists_rep₂ D k A u v
    refine ⟨(directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl A).symm)
      (colimFiberMk D l _ ((D.obj l).sup _ α β)), fun w ↦ ?_⟩
    rw [reindex_eqToHom_le_iff_left, reindex_eqToHom_le_iff_left, reindex_eqToHom_le_iff_left]
    exact colim_sup_mk_le_iff D hD l _ α β _
  reindex_sup {x y} f a b j hj w := by
    obtain ⟨k, A, B, f', rfl, rfl, rfl⟩ := colimHom_exists_rep_obj D f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨l, hl, α, β, rfl, rfl⟩ := colimFiber_exists_rep₂ D k B a b
    have hjEq : j = (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
        (colimFiberMk D l _ ((D.obj l).sup _ α β)) := by
      have hspec : ∀ z, (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
            (colimFiberMk D l _ ((D.obj l).sup _ α β)) ≤ z ↔
          (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
            (colimFiberMk D l _ α) ≤ z ∧
          (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
            (colimFiberMk D l _ β) ≤ z := fun z ↦ by
        rw [reindex_eqToHom_le_iff_left, reindex_eqToHom_le_iff_left, reindex_eqToHom_le_iff_left]
        exact colim_sup_mk_le_iff D hD l _ α β _
      exact le_antisymm ((hj _).mpr ((hspec _).mp le_rfl)) ((hspec j).mpr ((hj j).mp le_rfl))
    rw [hjEq, reindex_colimHomMk_lift, reindex_colimHomMk_lift, reindex_colimHomMk_lift,
      (D.obj l).reindex_sup, reindex_eqToHom_le_iff_left, reindex_eqToHom_le_iff_left,
      reindex_eqToHom_le_iff_left]
    exact colim_sup_mk_le_iff D hD l _ _ _ _

/-- Binary join in `directedColimit D` on same-index representatives. -/
@[simp] theorem directedColimit_sup_mk
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasFiniteJoins)
    (k : I) (A : (D.obj k).C) (α β : (D.obj k).fiber A) :
    @Doctrine.sup (directedColimit D) (directedColimit_hasFiniteJoins D hD)
        (colimObjMk D k A) (colimFiberMk D k A α) (colimFiberMk D k A β) =
      colimFiberMk D k A ((D.obj k).sup A α β) := by
  have := directedColimit_hasFiniteJoins D hD
  exact ((directedColimit D).eq_sup_of_iff (colim_sup_mk_le_iff D hD k A α β)).symm

/-- Each colimit injection `directedColimitInj D i` preserves finite joins. -/
theorem directedColimitInj_hasFiniteJoins
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasFiniteJoins) (i : I) :
    @Doctrine.Hom.HasFiniteJoins (D.obj i) (directedColimit D) _
      (directedColimit_hasFiniteJoins D hD) (directedColimitInj D i) := by
  have := directedColimit_hasFiniteJoins D hD
  exact
    { toHasBot := directedColimitInj_hasBot D (fun h ↦ (hD h).toHasBot) i
      map_sup := fun A α β ↦ by simp [directedColimit_sup_mk D hD] }

/-- The universal mediating morphism `directedColimitDesc D R g hg` preserves finite joins
whenever `R` and each cocone leg `g i` do. -/
theorem directedColimitDesc_hasFiniteJoins
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasFiniteJoins)
    (R : Doctrine.{u', v', w'}) [R.HasFiniteJoins]
    (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (hgJ : ∀ i : I, (g i).HasFiniteJoins) :
    @Doctrine.Hom.HasFiniteJoins (directedColimit D) R
      (directedColimit_hasFiniteJoins D hD) _ (directedColimitDesc D R g hg) := by
  have := directedColimit_hasFiniteJoins D hD
  refine ⟨directedColimitDesc_hasBot D (fun h ↦ (hD h).toHasBot) R g hg
    (fun i ↦ (hgJ i).toHasBot), fun x u v ↦ ?_⟩
  obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
  obtain ⟨l, hl, α, β, rfl, rfl⟩ := colimFiber_exists_rep₂ D k A u v
  rw [← (directedColimit D).reindex_sup, (directedColimitDesc D R g hg).app_reindex,
    (directedColimitDesc D R g hg).app_reindex, (directedColimitDesc D R g hg).app_reindex,
    directedColimit_sup_mk D hD, directedColimitDesc_app, directedColimitDesc_app,
    directedColimitDesc_app, (hgJ l).map_sup, R.reindex_sup, R.reindex_sup]

end FiniteJoins

/-! ### 4. Implicational structure -/

section Implicative

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w}) [∀ i, (D.obj i).IsImplicative]

private lemma colim_le_imp_mk_iff
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsImplicative)
    (k : I) (A : (D.obj k).C) (α β : (D.obj k).fiber A)
    (w : (directedColimit D).fiber (colimObjMk D k A)) :
    w ≤ colimFiberMk D k A ((D.obj k).imp A α β) ↔
      @Doctrine.inf (directedColimit D)
        (directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary))
        (colimObjMk D k A) w (colimFiberMk D k A α) ≤
        colimFiberMk D k A β := by
  have := directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary)
  obtain ⟨l, hl, γ, rfl⟩ := colimFiber_exists_rep D k A w
  rw [← colimFiberMk_map D hl A ((D.obj k).imp A α β),
    ← colimFiberMk_map D hl A α, ← colimFiberMk_map D hl A β,
    ← (directedColimit D).reindex_inf, reindex_eqToHom_le_iff, reindex_eqToHom_le_iff,
    (hD hl).map_imp A α β, directedColimit_inf_mk D (fun h ↦ (hD h).toIsPrimary)]
  rw [colimFiberMk_le_iff, colimFiberMk_le_iff]
  constructor
  · rintro ⟨m, hm, hle⟩
    refine ⟨m, hm, ?_⟩
    rw [(hD hm).map_imp _ _ _, (D.obj m).le_imp_iff] at hle
    rwa [(hD hm).map_inf _ _ _]
  · rintro ⟨m, hm, hle⟩
    refine ⟨m, hm, ?_⟩
    rw [(hD hm).map_inf _ _ _] at hle
    rw [(hD hm).map_imp _ _ _, (D.obj m).le_imp_iff]
    exact hle

/-- The directed colimit of implicational doctrines and implicational morphisms is implicational. -/
theorem directedColimit_isImplicative
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsImplicative) :
    (directedColimit D).IsImplicative where
  toIsPrimary := directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary)
  exists_imp x u v := by
    have := directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary)
    obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
    obtain ⟨l, hl, α, β, rfl, rfl⟩ := colimFiber_exists_rep₂ D k A u v
    refine ⟨(directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl A).symm)
      (colimFiberMk D l _ ((D.obj l).imp _ α β)), fun w ↦ ?_⟩
    have hw : w = (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl A).symm)
        ((directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl A)) w) := by
      rw [← (directedColimit D).reindex_comp, eqToHom_trans, eqToHom_refl,
        (directedColimit D).reindex_id]
    conv_rhs => rw [hw, ← (directedColimit D).reindex_inf]
    rw [le_reindex_eqToHom_iff, reindex_eqToHom_le_iff]
    exact colim_le_imp_mk_iff D hD l _ α β _
  reindex_imp {x y} f a b c hc w := by
    have := directedColimit_isPrimary D (fun h ↦ (hD h).toIsPrimary)
    obtain ⟨k, A, B, f', rfl, rfl, rfl⟩ := colimHom_exists_rep_obj D f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨l, hl, α, β, rfl, rfl⟩ := colimFiber_exists_rep₂ D k B a b
    have hspec : ∀ z, z ≤ (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
          (colimFiberMk D l _ ((D.obj l).imp _ α β)) ↔
        (directedColimit D).inf (colimObjMk D k B) z
          ((directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
            (colimFiberMk D l _ α)) ≤
        (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
          (colimFiberMk D l _ β) := fun z ↦ by
      have hz : z = (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
          ((directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B)) z) := by
        rw [← (directedColimit D).reindex_comp, eqToHom_trans, eqToHom_refl,
          (directedColimit D).reindex_id]
      conv_rhs => rw [hz, ← (directedColimit D).reindex_inf]
      rw [le_reindex_eqToHom_iff, reindex_eqToHom_le_iff]
      exact colim_le_imp_mk_iff D hD l _ α β _
    have hcEq : c = (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl B).symm)
        (colimFiberMk D l _ ((D.obj l).imp _ α β)) :=
      le_antisymm ((hspec c).mpr ((hc c).mp le_rfl)) ((hc _).mpr ((hspec _).mp le_rfl))
    rw [hcEq, reindex_colimHomMk_lift, reindex_colimHomMk_lift, reindex_colimHomMk_lift,
      (D.obj l).reindex_imp]
    have hw : w = (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl A).symm)
        ((directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl A)) w) := by
      rw [← (directedColimit D).reindex_comp, eqToHom_trans, eqToHom_refl,
        (directedColimit D).reindex_id]
    conv_rhs => rw [hw, ← (directedColimit D).reindex_inf]
    rw [le_reindex_eqToHom_iff, reindex_eqToHom_le_iff]
    exact colim_le_imp_mk_iff D hD l _ _ _ _

/-- Implication in `directedColimit D` on same-index representatives. -/
@[simp] theorem directedColimit_imp_mk
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsImplicative)
    (k : I) (A : (D.obj k).C) (α β : (D.obj k).fiber A) :
    @Doctrine.imp (directedColimit D) (directedColimit_isImplicative D hD)
        (colimObjMk D k A) (colimFiberMk D k A α) (colimFiberMk D k A β) =
      colimFiberMk D k A ((D.obj k).imp A α β) := by
  have := directedColimit_isImplicative D hD
  exact ((directedColimit D).eq_imp_of_iff (colim_le_imp_mk_iff D hD k A α β)).symm

/-- Negation (pseudocomplement) in `directedColimit D` on a representative element. -/
@[simp] theorem directedColimit_neg_mk [∀ i, (D.obj i).HasBot]
    (hDi : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsImplicative)
    (hDb : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).HasBot)
    (k : I) (A : (D.obj k).C) (α : (D.obj k).fiber A) :
    @Doctrine.neg (directedColimit D) (directedColimit_isImplicative D hDi)
        (directedColimit_hasBot D hDb) (colimObjMk D k A) (colimFiberMk D k A α) =
      colimFiberMk D k A ((D.obj k).neg A α) := by
  have := directedColimit_isImplicative D hDi
  have := directedColimit_hasBot D hDb
  rw [Doctrine.neg_def, Doctrine.neg_def, directedColimit_bot_mk D hDb,
    directedColimit_imp_mk D hDi]

/-- Each colimit injection `directedColimitInj D i` is an implicational doctrine morphism. -/
theorem directedColimitInj_isImplicative
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsImplicative) (i : I) :
    @Doctrine.Hom.IsImplicative (D.obj i) (directedColimit D) _
      (directedColimit_isImplicative D hD) (directedColimitInj D i) := by
  have := directedColimit_isImplicative D hD
  exact
    { toIsPrimary := directedColimitInj_isPrimary D (fun h ↦ (hD h).toIsPrimary) i
      map_imp := fun A α β ↦ by simp [directedColimit_imp_mk D hD] }

/-- The universal mediating morphism `directedColimitDesc D R g hg` is implicational whenever `R`
and each cocone leg `g i` are implicational. -/
theorem directedColimitDesc_isImplicative
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsImplicative)
    (R : Doctrine.{u', v', w'}) [R.IsImplicative]
    (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (hgI : ∀ i : I, (g i).IsImplicative) :
    @Doctrine.Hom.IsImplicative (directedColimit D) R
      (directedColimit_isImplicative D hD) _ (directedColimitDesc D R g hg) := by
  have := directedColimit_isImplicative D hD
  refine ⟨directedColimitDesc_isPrimary D (fun h ↦ (hD h).toIsPrimary) R g hg
    (fun i ↦ (hgI i).toIsPrimary), fun x u v ↦ ?_⟩
  obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
  obtain ⟨l, hl, α, β, rfl, rfl⟩ := colimFiber_exists_rep₂ D k A u v
  rw [← (directedColimit D).reindex_imp, (directedColimitDesc D R g hg).app_reindex,
    (directedColimitDesc D R g hg).app_reindex, (directedColimitDesc D R g hg).app_reindex,
    directedColimit_imp_mk D hD, directedColimitDesc_app, directedColimitDesc_app,
    directedColimitDesc_app, (hgI l).map_imp, R.reindex_imp, R.reindex_imp]

end Implicative

/-! ### 5. Heyting and Boolean structures -/

section HeytingAndBoolean

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w})

/-- The directed colimit of Heyting doctrines and Heyting morphisms is Heyting. -/
theorem directedColimit_isHeyting [∀ i, (D.obj i).IsHeyting]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsHeyting) :
    (directedColimit D).IsHeyting where
  toIsImplicative := directedColimit_isImplicative D (fun h ↦ (hD h).toIsImplicative)
  toHasFiniteJoins := directedColimit_hasFiniteJoins D (fun h ↦ (hD h).toHasFiniteJoins)

/-- Each colimit injection `directedColimitInj D i` is a Heyting doctrine morphism. -/
theorem directedColimitInj_isHeyting [∀ i, (D.obj i).IsHeyting]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsHeyting) (i : I) :
    @Doctrine.Hom.IsHeyting (D.obj i) (directedColimit D) _
      (directedColimit_isHeyting D hD) (directedColimitInj D i) := by
  have := directedColimit_isHeyting D hD
  exact ⟨directedColimitInj_isImplicative D (fun h ↦ (hD h).toIsImplicative) i,
    directedColimitInj_hasFiniteJoins D (fun h ↦ (hD h).toHasFiniteJoins) i⟩

/-- The universal mediating morphism `directedColimitDesc D R g hg` is Heyting whenever `R` and
each cocone leg `g i` are Heyting. -/
theorem directedColimitDesc_isHeyting [∀ i, (D.obj i).IsHeyting]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsHeyting)
    (R : Doctrine.{u', v', w'}) [R.IsHeyting]
    (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (hgH : ∀ i : I, (g i).IsHeyting) :
    @Doctrine.Hom.IsHeyting (directedColimit D) R
      (directedColimit_isHeyting D hD) _ (directedColimitDesc D R g hg) := by
  have := directedColimit_isHeyting D hD
  exact ⟨directedColimitDesc_isImplicative D (fun h ↦ (hD h).toIsImplicative) R g hg
      (fun i ↦ (hgH i).toIsImplicative),
    directedColimitDesc_hasFiniteJoins D (fun h ↦ (hD h).toHasFiniteJoins) R g hg
      (fun i ↦ (hgH i).toHasFiniteJoins)⟩

/-- The directed colimit of Boolean doctrines and Boolean morphisms is Boolean. -/
theorem directedColimit_isBoolean [∀ i, (D.obj i).IsBoolean]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsBoolean) :
    (directedColimit D).IsBoolean where
  toIsHeyting := directedColimit_isHeyting D hD
  neg_neg x u := by
    have := directedColimit_isHeyting D hD
    obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
    obtain ⟨l, hl, α, rfl⟩ := colimFiber_exists_rep D k A u
    rw [← (directedColimit D).reindex_neg, ← (directedColimit D).reindex_neg,
      directedColimit_neg_mk D (fun h ↦ (hD h).toIsImplicative) (fun h ↦ (hD h).toHasBot),
      directedColimit_neg_mk D (fun h ↦ (hD h).toIsImplicative) (fun h ↦ (hD h).toHasBot),
      (D.obj l).neg_neg]

/-- Each colimit injection `directedColimitInj D i` is a Boolean doctrine morphism. -/
theorem directedColimitInj_isBoolean [∀ i, (D.obj i).IsBoolean]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsBoolean) (i : I) :
    @Doctrine.Hom.IsBoolean (D.obj i) (directedColimit D) _
      (directedColimit_isBoolean D hD) (directedColimitInj D i) :=
  directedColimitInj_isHeyting D hD i

/-- The universal mediating morphism `directedColimitDesc D R g hg` is Boolean whenever `R` and
each cocone leg `g i` are Boolean. -/
theorem directedColimitDesc_isBoolean [∀ i, (D.obj i).IsBoolean]
    (hD : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).IsBoolean)
    (R : Doctrine.{u', v', w'}) [R.IsBoolean]
    (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
    (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)
    (hgB : ∀ i : I, (g i).IsBoolean) :
    @Doctrine.Hom.IsBoolean (directedColimit D) R
      (directedColimit_isBoolean D hD) _ (directedColimitDesc D R g hg) :=
  directedColimitDesc_isHeyting D hD R g hg hgB

end HeytingAndBoolean

end Papers.arxiv_2310_08374
