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

public import Papers.arxiv_2310_08374.DirectedColimitBase
public import Mathlib.Order.Antisymmetrization

/-!
# Directed Colimits of Doctrines

This module formalizes Proposition `prop:dir_colim` and Appendix A Proposition `prop:dir_colim_app`
of Francesca Guffanti, "Rich doctrines and Henkin's Theorem" (`arXiv:2310.08374v2`), proving that
the category of doctrines `CategoryTheory.Doctrine` admits colimits indexed by any nonempty directed
preorder `I`.

Building on the colimit base category `ColimCat D` constructed in `DirectedColimitBase`, given
`I : Type uI` with `[Preorder I] [Nonempty I] [IsDirectedOrder I]` and a diagram
`D : I ⥤ Doctrine.{u, v, w}`:

- `ColimFiber D x : Type (max uI w)` is the fiber poset `P_•(x)` obtained as the
  `Antisymmetrization` of the directed system of fibers, assembled into the colimit doctrine
  `directedColimit D : Doctrine.{max uI u, max uI v, max uI w}`.
- `directedColimitInj D i : Doctrine.Hom (D.obj i) (directedColimit D)` forms a cocone into
  `directedColimit D`, and `directedColimitDesc D R g hg : Doctrine.Hom (directedColimit D) R`
  establishes its cross-universe universal property (`directedColimitInj_comp_desc`,
  `directedColimitDesc_unique`).
- `directedColimitCocone`, `directedColimitIsColimit`, `hasColimit_of_directed`, and
  `hasColimitsOfShape_of_directed` package this into Mathlib's `CategoryTheory.Limits` API.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe uI u v w u' v' w' u'' v'' w''

section FiberHelpers

private lemma hom_eq_id_app {P : Doctrine.{u, v, w}} {φ : Doctrine.Hom P P}
    (h : φ = Doctrine.Hom.id P) (A : P.C) (α : P.fiber A) :
    φ.app A α = P.reindex (eqToHom (hom_eq_id_obj h A)) α := by
  subst h
  change α = P.reindex (𝟙 A) α
  simp

private lemma hom_eq_comp_app {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} {φ : Doctrine.Hom P Q} {ψ : Doctrine.Hom Q R}
    {χ : Doctrine.Hom P R} (h : χ = φ.comp ψ) (A : P.C) (α : P.fiber A) :
    χ.app A α =
      R.reindex (eqToHom (hom_eq_comp_obj h A)) (ψ.app (φ.base.obj A) (φ.app A α)) := by
  subst h
  change ψ.app (φ.base.obj A) (φ.app A α) =
    R.reindex (𝟙 _) (ψ.app (φ.base.obj A) (φ.app A α))
  simp

private lemma doctrineHom_ext {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    {φ ψ : Doctrine.Hom P R}
    (hobj : ∀ A : P.C, φ.base.obj A = ψ.base.obj A)
    (hmap : ∀ {A B : P.C} (f : A ⟶ B),
      φ.base.map f = eqToHom (hobj A) ≫ ψ.base.map f ≫ eqToHom (hobj B).symm)
    (happ : ∀ (A : P.C) (α : P.fiber A),
      φ.app A α = R.reindex (eqToHom (hobj A)) (ψ.app A α)) :
    φ = ψ := by
  have hbase : φ.base = ψ.base := CategoryTheory.Functor.ext hobj (fun _ _ f ↦ hmap f)
  cases φ
  cases ψ
  dsimp at hbase
  subst hbase
  congr 1
  funext A
  ext α
  simpa using happ A α

private def liftFiber {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i k m : I} {hik : i ≤ k} (hkm : k ≤ m) {A : (D.obj i).C}
    (α : (D.obj k).fiber ((D.map (homOfLE hik)).base.obj A)) :
    (D.obj m).fiber ((D.map (homOfLE (hik.trans hkm))).base.obj A) :=
  (D.obj m).reindex (eqToHom (dmap_trans_obj D hik hkm A))
    ((D.map (homOfLE hkm)).app ((D.map (homOfLE hik)).base.obj A) α)

private lemma liftFiber_mono {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i k m : I} {hik : i ≤ k} (hkm : k ≤ m) {A : (D.obj i).C}
    {α β : (D.obj k).fiber ((D.map (homOfLE hik)).base.obj A)} (h : α ≤ β) :
    liftFiber D hkm α ≤ liftFiber D hkm β :=
  (D.obj m).reindex_mono _ ((D.map (homOfLE hkm)).app_mono _ h)

private lemma liftFiber_refl {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i k : I} {hik : i ≤ k} {A : (D.obj i).C}
    (α : (D.obj k).fiber ((D.map (homOfLE hik)).base.obj A)) :
    liftFiber D (le_refl k) α = α := by
  dsimp only [liftFiber]
  rw [hom_eq_id_app (dmap_refl D k), ← (D.obj k).reindex_comp, eqToHom_trans,
    eqToHom_refl, (D.obj k).reindex_id]

private lemma liftFiber_liftFiber {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i k m n : I} {hik : i ≤ k} (hkm : k ≤ m) (hmn : m ≤ n) {A : (D.obj i).C}
    (α : (D.obj k).fiber ((D.map (homOfLE hik)).base.obj A)) :
    liftFiber D hmn (liftFiber D hkm α) = liftFiber D (hkm.trans hmn) α := by
  dsimp only [liftFiber]
  rw [(D.map (homOfLE hmn)).app_reindex, ← (D.obj n).reindex_comp, eqToHom_map,
    eqToHom_trans, hom_eq_comp_app (dmap_trans D hkm hmn), ← (D.obj n).reindex_comp,
    eqToHom_trans]

private lemma liftFiber_reindex {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i j k m : I} {hik : i ≤ k} {hjk : j ≤ k} (hkm : k ≤ m)
    {A : (D.obj i).C} {B : (D.obj j).C}
    (f : (D.map (homOfLE hik)).base.obj A ⟶ (D.map (homOfLE hjk)).base.obj B)
    (β : (D.obj k).fiber ((D.map (homOfLE hjk)).base.obj B)) :
    liftFiber D hkm ((D.obj k).reindex f β) =
      (D.obj m).reindex (colimLiftHom D hkm f) (liftFiber D hkm β) := by
  dsimp only [liftFiber]
  rw [colimLiftHom_def, (D.map (homOfLE hkm)).app_reindex, ← (D.obj m).reindex_comp,
    ← (D.obj m).reindex_comp]
  congr 1
  simp

private lemma liftFiber_reindex_eqToHom {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i₁ i₂ k m : I} {hi₁ : i₁ ≤ k} {hi₂ : i₂ ≤ k} (hkm : k ≤ m)
    {A₁ : (D.obj i₁).C} {A₂ : (D.obj i₂).C}
    (e : (D.map (homOfLE hi₁)).base.obj A₁ = (D.map (homOfLE hi₂)).base.obj A₂)
    (α : (D.obj k).fiber ((D.map (homOfLE hi₂)).base.obj A₂)) :
    liftFiber D hkm ((D.obj k).reindex (eqToHom e) α) =
      (D.obj m).reindex (eqToHom (liftObjEq D hkm e)) (liftFiber D hkm α) := by
  have h := liftFiber_reindex D hkm (eqToHom e) α
  simpa [colimLiftHom_def, eqToHom_map] using h

end FiberHelpers

/-! ### Colimit fibers `ColimFiber D x` and reindexing -/

section ColimFiberDef

variable {I : Type uI} [Preorder I] [IsDirectedOrder I] (D : I ⥤ Doctrine.{u, v, w})

private structure ColimFiberRep (x : ColimCat D) : Type (max uI w) where
  k : I
  hk : (colimObjRep D x).1 ≤ k
  elem : (D.obj k).fiber ((D.map (homOfLE hk)).base.obj (colimObjRep D x).2)

private def colimFiberRel {x : ColimCat D} (r₁ r₂ : ColimFiberRep D x) : Prop :=
  ∃ (m : I) (hm₁ : r₁.k ≤ m) (hm₂ : r₂.k ≤ m),
    liftFiber D hm₁ r₁.elem ≤ liftFiber D hm₂ r₂.elem

private instance instPreorderColimFiberRep (x : ColimCat D) :
    Preorder (ColimFiberRep D x) where
  le := colimFiberRel D
  le_refl r := ⟨r.k, le_rfl, le_rfl, by simp [liftFiber_refl]⟩
  le_trans r₁ r₂ r₃ h₁₂ h₂₃ := by
    rcases h₁₂ with ⟨m₁, hm₁, hm₂, e₁₂⟩
    rcases h₂₃ with ⟨m₂, hn₂, hn₃, e₂₃⟩
    obtain ⟨p, hp₁, hp₂⟩ := exists_ge_ge m₁ m₂
    refine ⟨p, hm₁.trans hp₁, hn₃.trans hp₂, ?_⟩
    have h₁ := liftFiber_mono D hp₁ e₁₂
    have h₂ := liftFiber_mono D hp₂ e₂₃
    rw [liftFiber_liftFiber, liftFiber_liftFiber] at h₁ h₂
    exact h₁.trans h₂

/-- The fiber poset `P_•(x)` over `x : ColimCat D`, defined as the antisymmetrization of the
directed preorder of local predicates. -/
def ColimFiber (x : ColimCat D) : Type (max uI w) :=
  Antisymmetrization (ColimFiberRep D x) (· ≤ ·)

/-- Partial order structure on `ColimFiber D x`. -/
@[instance_reducible]
def colimFiberOrder (x : ColimCat D) : PartialOrder (ColimFiber D x) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (ColimFiberRep D x) (· ≤ ·)))

/-- Partial order on the directed colimit fiber `ColimFiber D x`. -/
instance instPartialOrderColimFiber (x : ColimCat D) : PartialOrder (ColimFiber D x) :=
  colimFiberOrder D x

private lemma liftFiber_reindex_app {x : ColimCat D} {k m p : I} {A : (D.obj k).C}
    (hkm : k ≤ m) (hxm : (colimObjRep D x).1 ≤ m) (hmp : m ≤ p)
    (e : (D.map (homOfLE hxm)).base.obj (colimObjRep D x).2 =
      (D.map (homOfLE hkm)).base.obj A)
    (α : (D.obj k).fiber A) :
    liftFiber D hmp ((D.obj m).reindex (eqToHom e) ((D.map (homOfLE hkm)).app A α)) =
      (D.obj p).reindex (eqToHom (liftObjEq D hmp e))
        ((D.map (homOfLE (hkm.trans hmp))).app A α) := by
  rw [liftFiber_reindex_eqToHom]
  dsimp only [liftFiber]
  rw [hom_eq_comp_app (dmap_trans D hkm hmp), ← (D.obj p).reindex_comp, eqToHom_trans]

private def colimFiberOfRep {x : ColimCat D} {k : I} {A : (D.obj k).C}
    (hx : colimObjMk D k A = x) (α : (D.obj k).fiber A) : ColimFiber D x :=
  let h := colimObjRep_rel D x hx
  let m := Classical.choose h
  let hm := Classical.choose_spec h
  let elem : (D.obj m).fiber ((D.map (homOfLE hm.1)).base.obj (colimObjRep D x).2) :=
    (D.obj m).reindex (eqToHom hm.2.2) ((D.map (homOfLE hm.2.1)).app A α)
  toAntisymmetrization _ ⟨m, hm.1, elem⟩

private lemma colimFiberOfRep_eq_mk_of {x : ColimCat D} {k m : I} {A : (D.obj k).C}
    (hx : colimObjMk D k A = x) (α : (D.obj k).fiber A)
    (hkm : k ≤ m) (hxm : (colimObjRep D x).1 ≤ m)
    (e : (D.map (homOfLE hxm)).base.obj (colimObjRep D x).2 =
      (D.map (homOfLE hkm)).base.obj A) :
    colimFiberOfRep D hx α =
      toAntisymmetrization _
        ⟨m, hxm, (D.obj m).reindex (eqToHom e) ((D.map (homOfLE hkm)).app A α)⟩ := by
  dsimp only [colimFiberOfRep]
  set m₀ := Classical.choose (colimObjRep_rel D x hx)
  set hm₀ := Classical.choose_spec (colimObjRep_rel D x hx)
  obtain ⟨p, hp₀, hp⟩ := exists_ge_ge m₀ m
  have heq : liftFiber D hp₀ ((D.obj m₀).reindex (eqToHom hm₀.2.2)
      ((D.map (homOfLE hm₀.2.1)).app A α)) =
      liftFiber D hp ((D.obj m).reindex (eqToHom e) ((D.map (homOfLE hkm)).app A α)) := by
    rw [liftFiber_reindex_app D hm₀.2.1 hm₀.1 hp₀ hm₀.2.2 α,
      liftFiber_reindex_app D hkm hxm hp e α]
  exact Quotient.sound ⟨⟨p, hp₀, hp, heq.le⟩, ⟨p, hp, hp₀, heq.symm.le⟩⟩

private lemma colimFiberOfRep_reindex_eq {x : ColimCat D} {k : I} {A B : (D.obj k).C}
    (hx : colimObjMk D k A = x) (e : A = B) (β : (D.obj k).fiber B) :
    colimFiberOfRep D hx ((D.obj k).reindex (eqToHom e) β) =
      colimFiberOfRep D ((congrArg (colimObjMk D k) e.symm).trans hx) β := by
  subst e
  simp

private lemma colimFiberOfRep_le_iff {x : ColimCat D}
    {k₁ k₂ : I} {A₁ : (D.obj k₁).C} {A₂ : (D.obj k₂).C}
    (hx₁ : colimObjMk D k₁ A₁ = x) (hx₂ : colimObjMk D k₂ A₂ = x)
    (α₁ : (D.obj k₁).fiber A₁) (α₂ : (D.obj k₂).fiber A₂) :
    colimFiberOfRep D hx₁ α₁ ≤ colimFiberOfRep D hx₂ α₂ ↔
      ∃ (m : I) (hm₁ : k₁ ≤ m) (hm₂ : k₂ ≤ m)
        (e : (D.map (homOfLE hm₁)).base.obj A₁ = (D.map (homOfLE hm₂)).base.obj A₂),
        (D.map (homOfLE hm₁)).app A₁ α₁ ≤
          (D.obj m).reindex (eqToHom e) ((D.map (homOfLE hm₂)).app A₂ α₂) := by
  obtain ⟨l₁, hl₁x, hl₁k, e₁⟩ := colimObjRep_rel D x hx₁
  obtain ⟨l₂, hl₂x, hl₂k, e₂⟩ := colimObjRep_rel D x hx₂
  obtain ⟨m₀, hm₀₁, hm₀₂⟩ := exists_ge_ge l₁ l₂
  have hk₁ : k₁ ≤ m₀ := hl₁k.trans hm₀₁
  have hk₂ : k₂ ≤ m₀ := hl₂k.trans hm₀₂
  have hx₀₁ : (colimObjRep D x).1 ≤ m₀ := hl₁x.trans hm₀₁
  have hx₀₂ : (colimObjRep D x).1 ≤ m₀ := hl₂x.trans hm₀₂
  have eA₁ := liftObjEq D hm₀₁ e₁
  have eA₂ := liftObjEq D hm₀₂ e₂
  let r₁ : ColimFiberRep D x :=
    ⟨m₀, hx₀₁, (D.obj m₀).reindex (eqToHom eA₁) ((D.map (homOfLE hk₁)).app A₁ α₁)⟩
  let r₂ : ColimFiberRep D x :=
    ⟨m₀, hx₀₂, (D.obj m₀).reindex (eqToHom eA₂) ((D.map (homOfLE hk₂)).app A₂ α₂)⟩
  rw [colimFiberOfRep_eq_mk_of D hx₁ α₁ hk₁ hx₀₁ eA₁,
    colimFiberOfRep_eq_mk_of D hx₂ α₂ hk₂ hx₀₂ eA₂]
  change (toAntisymmetrization (· ≤ ·) r₁ ≤ toAntisymmetrization (· ≤ ·) r₂) ↔ _
  rw [toAntisymmetrization_le_toAntisymmetrization_iff]
  constructor
  · rintro ⟨m, hma, hmb, hle⟩
    dsimp only [r₁, r₂] at hma hmb hle
    rw [liftFiber_reindex_app D hk₁ hx₀₁ hma eA₁ α₁,
      liftFiber_reindex_app D hk₂ hx₀₂ hmb eA₂ α₂] at hle
    refine ⟨m, hk₁.trans hma, hk₂.trans hmb,
      (liftObjEq D hma eA₁).symm.trans (liftObjEq D hmb eA₂), ?_⟩
    have hle' := (D.obj m).reindex_mono (eqToHom (liftObjEq D hma eA₁).symm) hle
    rw [← (D.obj m).reindex_comp, eqToHom_trans, eqToHom_refl, (D.obj m).reindex_id,
      ← (D.obj m).reindex_comp, eqToHom_trans] at hle'
    exact hle'
  · rintro ⟨m, hm₁, hm₂, e, hle⟩
    obtain ⟨p, hpm₀, hpm⟩ := exists_ge_ge m₀ m
    refine ⟨p, hpm₀, hpm₀, ?_⟩
    dsimp only [r₁, r₂]
    rw [liftFiber_reindex_app D hk₁ hx₀₁ hpm₀ eA₁ α₁,
      liftFiber_reindex_app D hk₂ hx₀₂ hpm₀ eA₂ α₂,
      hom_eq_comp_app (dmap_trans D hm₁ hpm), hom_eq_comp_app (dmap_trans D hm₂ hpm),
      ← (D.obj p).reindex_comp, ← (D.obj p).reindex_comp, eqToHom_trans, eqToHom_trans]
    have hle' := (D.map (homOfLE hpm)).app_mono _ hle
    rw [(D.map (homOfLE hpm)).app_reindex] at hle'
    have hle'' := (D.obj p).reindex_mono
      (eqToHom ((liftObjEq D hpm₀ eA₁).trans (dmap_trans_obj D hm₁ hpm A₁))) hle'
    rw [← (D.obj p).reindex_comp, eqToHom_map, eqToHom_trans] at hle''
    exact hle''

private def colimReindexRep {x y : ColimCat D}
    (r_f : ColimHomRep D x y) (r_β : ColimFiberRep D y) : ColimFiberRep D x :=
  let m := Classical.choose (exists_ge_ge r_f.k r_β.k)
  let hm := Classical.choose_spec (exists_ge_ge r_f.k r_β.k)
  ⟨m, r_f.hx.trans hm.1,
    (D.obj m).reindex (colimLiftHom D hm.1 r_f.hom) (liftFiber D hm.2 r_β.elem)⟩

private lemma colimReindexRep_mk_le {x y : ColimCat D}
    (r_f : ColimHomRep D x y) (r_β : ColimFiberRep D y)
    {m : I} (hm₁ : r_f.k ≤ m) (hm₂ : r_β.k ≤ m) :
    AntisymmRel (· ≤ ·) (colimReindexRep D r_f r_β)
      ⟨m, r_f.hx.trans hm₁,
        (D.obj m).reindex (colimLiftHom D hm₁ r_f.hom) (liftFiber D hm₂ r_β.elem)⟩ := by
  let m₀ := Classical.choose (exists_ge_ge r_f.k r_β.k)
  have hm₀ := Classical.choose_spec (exists_ge_ge r_f.k r_β.k)
  obtain ⟨p, hp₀, hp⟩ := exists_ge_ge m₀ m
  have heq : liftFiber D hp₀
        ((D.obj m₀).reindex (colimLiftHom D hm₀.1 r_f.hom) (liftFiber D hm₀.2 r_β.elem)) =
      liftFiber D hp
        ((D.obj m).reindex (colimLiftHom D hm₁ r_f.hom) (liftFiber D hm₂ r_β.elem)) := by
    rw [liftFiber_reindex, liftFiber_reindex, colimLiftHom_trans, colimLiftHom_trans,
      liftFiber_liftFiber, liftFiber_liftFiber]
  exact ⟨⟨p, hp₀, hp, heq.le⟩, ⟨p, hp, hp₀, heq.symm.le⟩⟩

private lemma colimReindexRep_mono {x y : ColimCat D}
    {r_f r_f' : ColimHomRep D x y} (hf : ColimHomRep.Rel D r_f r_f')
    {r₁ r₂ : ColimFiberRep D y} (hr : r₁ ≤ r₂) :
    colimReindexRep D r_f r₁ ≤ colimReindexRep D r_f' r₂ := by
  rw [ColimHomRep.rel_iff] at hf
  rcases hf with ⟨mf, hmf₁, hmf₂, ef⟩
  rcases hr with ⟨mr, hmr₁, hmr₂, er⟩
  obtain ⟨p, hpf, hpr⟩ := exists_ge_ge mf mr
  have ef' : colimLiftHom D (hmf₁.trans hpf) r_f.hom =
      colimLiftHom D (hmf₂.trans hpf) r_f'.hom := by
    have h := congrArg (colimLiftHom D hpf) ef
    simpa only [colimLiftHom_trans] using h
  have er' : liftFiber D (hmr₁.trans hpr) r₁.elem ≤
      liftFiber D (hmr₂.trans hpr) r₂.elem := by
    have h := liftFiber_mono D hpr er
    simpa only [liftFiber_liftFiber] using h
  have c₁ := (colimReindexRep_mk_le D r_f r₁ (hmf₁.trans hpf) (hmr₁.trans hpr)).1
  have c₂ := (colimReindexRep_mk_le D r_f' r₂ (hmf₂.trans hpf) (hmr₂.trans hpr)).2
  have hmid :
      (⟨p, r_f.hx.trans (hmf₁.trans hpf),
          (D.obj p).reindex (colimLiftHom D (hmf₁.trans hpf) r_f.hom)
            (liftFiber D (hmr₁.trans hpr) r₁.elem)⟩ : ColimFiberRep D x) ≤
        ⟨p, r_f'.hx.trans (hmf₂.trans hpf),
          (D.obj p).reindex (colimLiftHom D (hmf₂.trans hpf) r_f'.hom)
            (liftFiber D (hmr₂.trans hpr) r₂.elem)⟩ := by
    refine ⟨p, le_rfl, le_rfl, ?_⟩
    rw [liftFiber_refl, liftFiber_refl, ef']
    exact (D.obj p).reindex_mono _ er'
  exact c₁.trans (hmid.trans c₂)

/-- Monotone reindexing map `P_•(f) : ColimFiber D y →o ColimFiber D x`. -/
def colimReindex {x y : ColimCat D} (f : x ⟶ y) : ColimFiber D y →o ColimFiber D x :=
  let r_f := ColimHomRep.out D f
  OrderHom.antisymmetrization
    ⟨colimReindexRep D r_f, fun _ _ h ↦
      colimReindexRep_mono D ((ColimHomRep.rel_equiv D x y).refl r_f) h⟩

private lemma colimReindex_mk_mk {x y : ColimCat D} (f : x ⟶ y)
    (r_f : ColimHomRep D x y) (hf : ColimHomRep.mkHom D r_f = f)
    (r_β : ColimFiberRep D y) {m : I} (hm₁ : r_f.k ≤ m) (hm₂ : r_β.k ≤ m) :
    colimReindex D f (toAntisymmetrization _ r_β) =
      toAntisymmetrization _
        ⟨m, r_f.hx.trans hm₁,
          (D.obj m).reindex (colimLiftHom D hm₁ r_f.hom) (liftFiber D hm₂ r_β.elem)⟩ := by
  dsimp only [colimReindex]
  apply Quotient.sound
  have hrel : ColimHomRep.Rel D (ColimHomRep.out D f) r_f :=
    (ColimHomRep.mkHom_eq_iff D _ _).mp ((ColimHomRep.mkHom_out D f).trans hf.symm)
  have h1 := colimReindexRep_mono D hrel (le_refl r_β)
  have h2 := colimReindexRep_mono D ((ColimHomRep.rel_equiv D x y).symm hrel) (le_refl r_β)
  exact ⟨h1.trans (colimReindexRep_mk_le D r_f r_β hm₁ hm₂).1,
    (colimReindexRep_mk_le D r_f r_β hm₁ hm₂).2.trans h2⟩

private lemma colimReindex_id (x : ColimCat D) (u : ColimFiber D x) :
    colimReindex D (𝟙 x) u = u := by
  induction u using Antisymmetrization.induction_on with
  | h r =>
    have hle : (ColimHomRep.idRep D x).k ≤ r.k := le_of_eq_of_le (ColimHomRep.idRep_k D x) r.hk
    rw [colimReindex_mk_mk D (𝟙 x) (ColimHomRep.idRep D x) (ColimHomRep.mkHom_idRep D x) r hle
      le_rfl]
    have heq : (D.obj r.k).reindex (colimLiftHom D hle (ColimHomRep.idRep D x).hom)
        (liftFiber D (le_refl r.k) r.elem) = r.elem := by
      rw [liftFiber_refl, ColimHomRep.liftHom_idRep]
      simp
    exact congrArg (fun γ ↦ toAntisymmetrization (· ≤ ·)
      (⟨r.k, r.hk, γ⟩ : ColimFiberRep D x)) heq

private lemma colimReindex_comp {x y z : ColimCat D} (f : x ⟶ y) (g : y ⟶ z)
    (u : ColimFiber D z) :
    colimReindex D (f ≫ g) u = colimReindex D f (colimReindex D g u) := by
  induction u using Antisymmetrization.induction_on with
  | h r_γ =>
    let r_f := ColimHomRep.out D f
    let r_g := ColimHomRep.out D g
    have hf : ColimHomRep.mkHom D r_f = f := ColimHomRep.mkHom_out D f
    have hg : ColimHomRep.mkHom D r_g = g := ColimHomRep.mkHom_out D g
    obtain ⟨m, hmf, hmg, hmr⟩ := directed_of₃ (· ≤ ·) r_f.k r_g.k r_γ.k
    let r_fg : ColimHomRep D x z :=
      ⟨m, r_f.hx.trans hmf, r_g.hy.trans hmg,
        colimLiftHom D hmf r_f.hom ≫ colimLiftHom D hmg r_g.hom⟩
    have hfg : ColimHomRep.mkHom D r_fg = f ≫ g := by
      rw [← hf, ← hg, ColimHomRep.mkHom_comp D r_f r_g hmf hmg]
    rw [colimReindex_mk_mk D (f ≫ g) r_fg hfg r_γ (le_refl m) hmr,
      colimReindex_mk_mk D g r_g hg r_γ hmg hmr,
      colimReindex_mk_mk D f r_f hf _ hmf (le_refl m)]
    have heq : (D.obj m).reindex (colimLiftHom D (le_refl m) r_fg.hom)
          (liftFiber D hmr r_γ.elem) =
        (D.obj m).reindex (colimLiftHom D hmf r_f.hom)
          (liftFiber D (le_refl m)
            ((D.obj m).reindex (colimLiftHom D hmg r_g.hom) (liftFiber D hmr r_γ.elem))) := by
      rw [colimLiftHom_refl, liftFiber_refl]
      dsimp only [r_fg]
      rw [(D.obj m).reindex_comp]
    exact congrArg (fun γ ↦ toAntisymmetrization (· ≤ ·)
      (⟨m, r_f.hx.trans hmf, γ⟩ : ColimFiberRep D x)) heq

private lemma colimReindex_eqToHom_colimFiberOfRep {x x' : ColimCat D} {k : I}
    {A : (D.obj k).C} (hx : colimObjMk D k A = x) (hxy : x' = x) (α : (D.obj k).fiber A) :
    colimReindex D (eqToHom hxy) (colimFiberOfRep D hx α) =
      colimFiberOfRep D (hx.trans hxy.symm) α := by
  subst hxy
  simp [colimReindex_id]

end ColimFiberDef

/-! ### The colimit doctrine `directedColimit D` and fiber constructor `colimFiberMk` -/

section DirectedColimitDef

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w})

/-- The contravariant presheaf of colimit fibers `(ColimCat D)ᵒᵖ ⥤ PartOrd`. -/
@[expose] def colimPresheaf : (ColimCat D)ᵒᵖ ⥤ PartOrd.{max uI w} where
  obj x := PartOrd.of (ColimFiber D (unop x))
  map f := PartOrd.ofHom (colimReindex D f.unop)
  map_id x := by
    ext u
    exact colimReindex_id D (unop x) u
  map_comp f g := by
    ext u
    exact colimReindex_comp D g.unop f.unop u

/-- The directed colimit doctrine `P_• : ℂ_•ᵒᵖ ⥤ Pos` of `D : I ⥤ Doctrine`. -/
abbrev directedColimit : Doctrine.{max uI u, max uI v, max uI w} where
  C := ColimCat D
  cat := instCategoryColimCat D
  finProd := instHasFiniteProductsColimCat D
  P := colimPresheaf D

/-- Canonical fiber constructor `[α] : (directedColimit D).fiber (colimObjMk D k A)`. -/
def colimFiberMk (k : I) (A : (D.obj k).C) (α : (D.obj k).fiber A) :
    (directedColimit D).fiber (colimObjMk D k A) :=
  colimFiberOfRep D rfl α

/-- `colimFiberMk D k A` is monotone. -/
theorem colimFiberMk_mono (k : I) (A : (D.obj k).C) : Monotone (colimFiberMk D k A) := by
  intro α β h
  change colimFiberOfRep D rfl α ≤ colimFiberOfRep D rfl β
  rw [colimFiberOfRep_le_iff]
  exact ⟨k, le_rfl, le_rfl, rfl, by simpa using (D.map (homOfLE (le_refl k))).app_mono A h⟩

/-- Same-index characterization of `≤` in `(directedColimit D).fiber (colimObjMk D k A)`. -/
theorem colimFiberMk_le_iff (k : I) (A : (D.obj k).C) (α β : (D.obj k).fiber A) :
    colimFiberMk D k A α ≤ colimFiberMk D k A β ↔
      ∃ (l : I) (hl : k ≤ l),
        (D.map (homOfLE hl)).app A α ≤ (D.map (homOfLE hl)).app A β := by
  change colimFiberOfRep D rfl α ≤ colimFiberOfRep D rfl β ↔ _
  rw [colimFiberOfRep_le_iff]
  constructor
  · rintro ⟨m, hm₁, hm₂, e, hle⟩
    refine ⟨m, hm₁, ?_⟩
    simpa [eqToHom_refl] using hle
  · rintro ⟨l, hl, hle⟩
    exact ⟨l, hl, hl, rfl, by simpa using hle⟩

/-- Same-index characterization of `=` in `(directedColimit D).fiber (colimObjMk D k A)`. -/
theorem colimFiberMk_eq_iff (k : I) (A : (D.obj k).C) (α β : (D.obj k).fiber A) :
    colimFiberMk D k A α = colimFiberMk D k A β ↔
      ∃ (l : I) (hl : k ≤ l),
        (D.map (homOfLE hl)).app A α = (D.map (homOfLE hl)).app A β := by
  rw [le_antisymm_iff, colimFiberMk_le_iff, colimFiberMk_le_iff]
  constructor
  · rintro ⟨⟨l₁, hl₁, h₁⟩, ⟨l₂, hl₂, h₂⟩⟩
    obtain ⟨m, hm₁, hm₂⟩ := exists_ge_ge l₁ l₂
    refine ⟨m, hl₁.trans hm₁, le_antisymm ?_ ?_⟩
    · have h1' := (D.obj m).reindex_mono (eqToHom (dmap_trans_obj D hl₁ hm₁ A))
        ((D.map (homOfLE hm₁)).app_mono _ h₁)
      rw [← hom_eq_comp_app (dmap_trans D hl₁ hm₁),
        ← hom_eq_comp_app (dmap_trans D hl₁ hm₁)] at h1'
      exact h1'
    · have h2' := (D.obj m).reindex_mono (eqToHom (dmap_trans_obj D hl₂ hm₂ A))
        ((D.map (homOfLE hm₂)).app_mono _ h₂)
      rw [← hom_eq_comp_app (dmap_trans D hl₂ hm₂),
        ← hom_eq_comp_app (dmap_trans D hl₂ hm₂)] at h2'
      exact h2'
  · rintro ⟨l, hl, heq⟩
    exact ⟨⟨l, hl, heq.le⟩, ⟨l, hl, heq.symm.le⟩⟩

/-- Reindexing along `colimHomMk D k f` commutes with `colimFiberMk`. -/
@[simp] theorem directedColimit_reindex_colimHomMk (k : I) {A B : (D.obj k).C}
    (f : A ⟶ B) (β : (D.obj k).fiber B) :
    (directedColimit D).reindex (colimHomMk D k f) (colimFiberMk D k B β) =
      colimFiberMk D k A ((D.obj k).reindex f β) := by
  change colimReindex D (colimHomMk D k f) (colimFiberOfRep D rfl β) =
    colimFiberOfRep D rfl ((D.obj k).reindex f β)
  obtain ⟨l₁, hl₁x, hl₁k, e₁⟩ := colimObjRep_rel D (colimObjMk D k A) rfl
  obtain ⟨l₂, hl₂y, hl₂k, e₂⟩ := colimObjRep_rel D (colimObjMk D k B) rfl
  obtain ⟨m, hm₁, hm₂⟩ := exists_ge_ge l₁ l₂
  have hkm : k ≤ m := hl₁k.trans hm₁
  have hxm : (colimObjRep D (colimObjMk D k A)).1 ≤ m := hl₁x.trans hm₁
  have hym : (colimObjRep D (colimObjMk D k B)).1 ≤ m := hl₂y.trans hm₂
  have eA := liftObjEq D hm₁ e₁
  have eB := liftObjEq D hm₂ e₂
  let r_f : ColimHomRep D (colimObjMk D k A) (colimObjMk D k B) :=
    ⟨m, hxm, hym, eqToHom eA ≫ (D.map (homOfLE hkm)).base.map f ≫ eqToHom eB.symm⟩
  have hrf : ColimHomRep.mkHom D r_f = colimHomMk D k f :=
    (colimHomMk_eq_mkHom D f hkm hxm hym eA eB).symm
  rw [colimFiberOfRep_eq_mk_of D rfl β hkm hym eB,
    colimFiberOfRep_eq_mk_of D rfl ((D.obj k).reindex f β) hkm hxm eA,
    colimReindex_mk_mk D (colimHomMk D k f) r_f hrf _ (le_refl m) (le_refl m)]
  have heq : (D.obj m).reindex (colimLiftHom D (le_refl m) r_f.hom)
      (liftFiber D (le_refl m)
        ((D.obj m).reindex (eqToHom eB) ((D.map (homOfLE hkm)).app B β))) =
      (D.obj m).reindex (eqToHom eA)
        ((D.map (homOfLE hkm)).app A ((D.obj k).reindex f β)) := by
    rw [colimLiftHom_refl, liftFiber_refl, (D.map (homOfLE hkm)).app_reindex,
      ← (D.obj m).reindex_comp, ← (D.obj m).reindex_comp]
    congr 1
    dsimp only [r_f]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact congrArg (fun γ ↦ toAntisymmetrization (· ≤ ·)
    (⟨m, hxm, γ⟩ : ColimFiberRep D (colimObjMk D k A))) heq

/-- Transition fiber maps commute with `colimFiberMk` (via `eqToHom`). -/
@[simp] theorem colimFiberMk_map {k l : I} (h : k ≤ l) (A : (D.obj k).C)
    (α : (D.obj k).fiber A) :
    (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D h A).symm)
        (colimFiberMk D l ((D.map (homOfLE h)).base.obj A) ((D.map (homOfLE h)).app A α)) =
      colimFiberMk D k A α := by
  change colimReindex D (eqToHom (colimObjMk_map_obj D h A).symm) (colimFiberOfRep D rfl _) =
    colimFiberOfRep D rfl α
  rw [colimReindex_eqToHom_colimFiberOfRep, le_antisymm_iff]
  have hid : ∀ γ : (D.obj l).fiber ((D.map (homOfLE h)).base.obj A),
      (D.map (homOfLE (le_refl l))).app _ γ =
        (D.obj l).reindex (eqToHom (dmap_refl_obj D l _)) γ :=
    fun γ ↦ hom_eq_id_app (dmap_refl D l) _ γ
  constructor <;> rw [colimFiberOfRep_le_iff]
  · refine ⟨l, le_rfl, h, dmap_refl_obj D l _, ?_⟩
    rw [hid]
  · refine ⟨l, h, le_rfl, (dmap_refl_obj D l _).symm, ?_⟩
    rw [hid, ← (D.obj l).reindex_comp, eqToHom_trans, eqToHom_refl, (D.obj l).reindex_id]

/-- Inverse `eqToHom` form of `colimFiberMk_map`. -/
theorem colimFiberMk_map_symm {k l : I} (h : k ≤ l) (A : (D.obj k).C)
    (α : (D.obj k).fiber A) :
    colimFiberMk D l ((D.map (homOfLE h)).base.obj A) ((D.map (homOfLE h)).app A α) =
      (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D h A))
        (colimFiberMk D k A α) := by
  rw [← colimFiberMk_map D h A α, ← (directedColimit D).reindex_comp, eqToHom_trans,
    eqToHom_refl, (directedColimit D).reindex_id]

/-- Heterogeneous equality form of `colimFiberMk_map`. -/
theorem colimFiberMk_map_heq {k l : I} (h : k ≤ l) (A : (D.obj k).C)
    (α : (D.obj k).fiber A) :
    HEq (colimFiberMk D l ((D.map (homOfLE h)).base.obj A) ((D.map (homOfLE h)).app A α))
      (colimFiberMk D k A α) := by
  rw [← colimFiberMk_map D h A α]
  have hgen : ∀ {x y : (directedColimit D).C} (e : x = y) (u : (directedColimit D).fiber y),
      HEq u ((directedColimit D).reindex (eqToHom e) u) := fun e u ↦ by
    cases e
    rw [eqToHom_refl, (directedColimit D).reindex_id]
  exact hgen (colimObjMk_map_obj D h A).symm _

/-- Every element of `(directedColimit D).fiber (colimObjMk D k A)` arises at some `l ≥ k`. -/
theorem colimFiber_exists_rep (k : I) (A : (D.obj k).C)
    (u : (directedColimit D).fiber (colimObjMk D k A)) :
    ∃ (l : I) (h : k ≤ l) (α : (D.obj l).fiber ((D.map (homOfLE h)).base.obj A)),
      u = (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D h A).symm)
        (colimFiberMk D l ((D.map (homOfLE h)).base.obj A) α) := by
  induction u using Antisymmetrization.induction_on with
  | h r =>
    obtain ⟨m, hmx, hmk, e⟩ := colimObjRep_rel D (colimObjMk D k A) rfl
    obtain ⟨l, hlr, hlm⟩ := exists_ge_ge r.k m
    have hlx : (colimObjRep D (colimObjMk D k A)).1 ≤ l := hmx.trans hlm
    have hkl : k ≤ l := hmk.trans hlm
    have el := liftObjEq D hlm e
    let α : (D.obj l).fiber ((D.map (homOfLE hkl)).base.obj A) :=
      (D.obj l).reindex (eqToHom el.symm) (liftFiber D hlr r.elem)
    refine ⟨l, hkl, α, ?_⟩
    change toAntisymmetrization _ r =
      colimReindex D (eqToHom (colimObjMk_map_obj D hkl A).symm) (colimFiberOfRep D rfl α)
    rw [colimReindex_eqToHom_colimFiberOfRep, colimFiberOfRep_eq_mk_of D _ α (le_refl l) hlx
      (el.trans (dmap_refl_obj D l _).symm)]
    have heq : liftFiber D hlr r.elem =
        liftFiber D (le_refl l)
          ((D.obj l).reindex (eqToHom (el.trans (dmap_refl_obj D l _).symm))
            ((D.map (homOfLE (le_refl l))).app _ α)) := by
      rw [liftFiber_refl]
      dsimp only [α]
      rw [hom_eq_id_app (dmap_refl D l), ← (D.obj l).reindex_comp, ← (D.obj l).reindex_comp,
        eqToHom_trans, eqToHom_trans, eqToHom_refl, (D.obj l).reindex_id]
    exact Quotient.sound ⟨⟨l, hlr, le_rfl, heq.le⟩, ⟨l, le_rfl, hlr, heq.symm.le⟩⟩

/-- Any two elements of `(directedColimit D).fiber (colimObjMk D k A)` arise at a common
`l ≥ k`. -/
theorem colimFiber_exists_rep₂ (k : I) (A : (D.obj k).C)
    (u v : (directedColimit D).fiber (colimObjMk D k A)) :
    ∃ (l : I) (h : k ≤ l) (α β : (D.obj l).fiber ((D.map (homOfLE h)).base.obj A)),
      u = (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D h A).symm)
          (colimFiberMk D l _ α) ∧
        v = (directedColimit D).reindex (eqToHom (colimObjMk_map_obj D h A).symm)
          (colimFiberMk D l _ β) := by
  obtain ⟨l₁, h₁, α₁, hu⟩ := colimFiber_exists_rep D k A u
  obtain ⟨l₂, h₂, β₂, hv⟩ := colimFiber_exists_rep D k A v
  obtain ⟨l, hm₁, hm₂⟩ := exists_ge_ge l₁ l₂
  have h : k ≤ l := h₁.trans hm₁
  let α : (D.obj l).fiber ((D.map (homOfLE h)).base.obj A) :=
    (D.obj l).reindex (eqToHom (dmap_trans_obj D h₁ hm₁ A)) ((D.map (homOfLE hm₁)).app _ α₁)
  let β : (D.obj l).fiber ((D.map (homOfLE h)).base.obj A) :=
    (D.obj l).reindex (eqToHom (dmap_trans_obj D h₂ hm₂ A)) ((D.map (homOfLE hm₂)).app _ β₂)
  refine ⟨l, h, α, β, ?_, ?_⟩
  · rw [hu, ← colimFiberMk_map D hm₁ _ α₁, ← (directedColimit D).reindex_comp]
    have hsub : colimFiberMk D l ((D.map (homOfLE h)).base.obj A) α =
        (directedColimit D).reindex (eqToHom (congrArg (colimObjMk D l)
          (dmap_trans_obj D h₁ hm₁ A)))
          (colimFiberMk D l _ ((D.map (homOfLE hm₁)).app _ α₁)) := by
      change colimFiberOfRep D rfl α =
        colimReindex D (eqToHom (congrArg (colimObjMk D l) (dmap_trans_obj D h₁ hm₁ A)))
          (colimFiberOfRep D rfl _)
      rw [colimReindex_eqToHom_colimFiberOfRep]
      exact colimFiberOfRep_reindex_eq D rfl (dmap_trans_obj D h₁ hm₁ A) _
    rw [hsub, ← (directedColimit D).reindex_comp, eqToHom_trans, eqToHom_trans]
  · rw [hv, ← colimFiberMk_map D hm₂ _ β₂, ← (directedColimit D).reindex_comp]
    have hsub : colimFiberMk D l ((D.map (homOfLE h)).base.obj A) β =
        (directedColimit D).reindex (eqToHom (congrArg (colimObjMk D l)
          (dmap_trans_obj D h₂ hm₂ A)))
          (colimFiberMk D l _ ((D.map (homOfLE hm₂)).app _ β₂)) := by
      change colimFiberOfRep D rfl β =
        colimReindex D (eqToHom (congrArg (colimObjMk D l) (dmap_trans_obj D h₂ hm₂ A)))
          (colimFiberOfRep D rfl _)
      rw [colimReindex_eqToHom_colimFiberOfRep]
      exact colimFiberOfRep_reindex_eq D rfl (dmap_trans_obj D h₂ hm₂ A) _
    rw [hsub, ← (directedColimit D).reindex_comp, eqToHom_trans, eqToHom_trans]

end DirectedColimitDef

/-! ### Universal cocone and universal property (`prop:dir_colim` / `prop:dir_colim_app`) -/

section UniversalProperty

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]
  (D : I ⥤ Doctrine.{u, v, w})

/-- The canonical `i`-th cocone leg `(F_i, 𝔣_i) : D.obj i → directedColimit D`. -/
abbrev directedColimitInj (i : I) : Doctrine.Hom (D.obj i) (directedColimit D) where
  base := directedColimitInjBase D i
  preservesFiniteProducts := preservesFiniteProducts_directedColimitInjBase D i
  app A := ⟨colimFiberMk D i A, colimFiberMk_mono D i A⟩
  naturality f α := (directedColimit_reindex_colimHomMk D i f α).symm

theorem directedColimitInj_base_obj (i : I) (A : (D.obj i).C) :
    (directedColimitInj D i).base.obj A = colimObjMk D i A := rfl

@[simp] theorem directedColimitInj_base_map (i : I) {A B : (D.obj i).C} (f : A ⟶ B) :
    (directedColimitInj D i).base.map f = colimHomMk D i f := rfl

@[simp] theorem directedColimitInj_app (i : I) (A : (D.obj i).C) (α : (D.obj i).fiber A) :
    (directedColimitInj D i).app A α = colimFiberMk D i A α := rfl

theorem prodComparison_directedColimitInj (i : I) (A B : (D.obj i).C) :
    prodComparison (directedColimitInj D i).base A B = (colimProdIso D i A B).inv :=
  prodComparison_directedColimitInjBase D i A B

theorem inv_prodComparison_directedColimitInj (i : I) (A B : (D.obj i).C) :
    inv (prodComparison (directedColimitInj D i).base A B) = (colimProdIso D i A B).hom := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [prodComparison_directedColimitInj, Iso.inv_hom_id]

@[simp] theorem terminalComparison_directedColimitInj (i : I) :
    terminalComparison (directedColimitInj D i).base = (colimTerminalIso D i).inv :=
  terminal.hom_ext _ _

/-- The cocone compatibility `(D.map (homOfLE h)).comp (directedColimitInj D j) =
directedColimitInj D i` for `h : i ≤ j`. -/
theorem directedColimitInj_comp {i j : I} (h : i ≤ j) :
    (D.map (homOfLE h)).comp (directedColimitInj D j) = directedColimitInj D i := by
  apply doctrineHom_ext (fun A ↦ colimObjMk_map_obj D h A)
  · intro A B f
    exact colimHomMk_map D h f
  · intro A α
    exact colimFiberMk_map_symm D h A α

section Desc

variable (R : Doctrine.{u', v', w'}) (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
  (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)

private def directedColimitDescRepApp (x : ColimCat D) (r : ColimFiberRep D x) :
    R.fiber ((directedColimitDescBase D R g hg).obj x) :=
  let hx0 : (g (colimObjRep D x).1).base.obj (colimObjRep D x).2 =
      (directedColimitDescBase D R g hg).obj x :=
    (directedColimitDescBase_obj D R g hg (colimObjRep D x).1 (colimObjRep D x).2).symm.trans
      (congrArg (directedColimitDescBase D R g hg).obj (colimObjRep_eq D x))
  let hx : (directedColimitDescBase D R g hg).obj x =
      (g r.k).base.obj ((D.map (homOfLE r.hk)).base.obj (colimObjRep D x).2) :=
    hx0.symm.trans (hom_eq_comp_obj (hg r.hk).symm _)
  R.reindex (eqToHom hx) ((g r.k).app _ r.elem)

omit [Nonempty I] in
private lemma directedColimitDescRepApp_mono (x : ColimCat D)
    {r₁ r₂ : ColimFiberRep D x} (hr : r₁ ≤ r₂) :
    directedColimitDescRepApp D R g hg x r₁ ≤ directedColimitDescRepApp D R g hg x r₂ := by
  rcases hr with ⟨m, hm₁, hm₂, hle⟩
  dsimp only [directedColimitDescRepApp]
  have hx0 : (directedColimitDescBase D R g hg).obj x =
      (g (colimObjRep D x).1).base.obj (colimObjRep D x).2 :=
    (congrArg (directedColimitDescBase D R g hg).obj (colimObjRep_eq D x)).symm.trans
      (directedColimitDescBase_obj D R g hg (colimObjRep D x).1 (colimObjRep D x).2)
  have hle' := (g m).app_mono _ hle
  rw [liftFiber, liftFiber, (g m).app_reindex, (g m).app_reindex] at hle'
  have h1 := hom_eq_comp_app (hg hm₁).symm
    ((D.map (homOfLE r₁.hk)).base.obj (colimObjRep D x).2) r₁.elem
  have h2 := hom_eq_comp_app (hg hm₂).symm
    ((D.map (homOfLE r₂.hk)).base.obj (colimObjRep D x).2) r₂.elem
  have hle'' := R.reindex_mono
    (eqToHom (hx0.trans (hom_eq_comp_obj (hg (r₁.hk.trans hm₁)).symm (colimObjRep D x).2))) hle'
  rw [← R.reindex_comp, ← R.reindex_comp, eqToHom_map, eqToHom_map,
    eqToHom_trans, eqToHom_trans] at hle''
  have hL : R.reindex (eqToHom (show (directedColimitDescBase D R g hg).obj x =
        (g m).base.obj ((D.map (homOfLE hm₁)).base.obj
          ((D.map (homOfLE r₁.hk)).base.obj (colimObjRep D x).2)) by
          rw [← dmap_trans_obj D r₁.hk hm₁]
          exact hx0.trans (hom_eq_comp_obj (hg (r₁.hk.trans hm₁)).symm _)))
      ((g m).app _ ((D.map (homOfLE hm₁)).app _ r₁.elem)) =
      R.reindex (eqToHom (hx0.trans (hom_eq_comp_obj (hg r₁.hk).symm _)))
        ((g r₁.k).app _ r₁.elem) := by
    rw [h1, ← R.reindex_comp, eqToHom_trans]
  have hR : R.reindex (eqToHom (show (directedColimitDescBase D R g hg).obj x =
        (g m).base.obj ((D.map (homOfLE hm₂)).base.obj
          ((D.map (homOfLE r₂.hk)).base.obj (colimObjRep D x).2)) by
          rw [← dmap_trans_obj D r₂.hk hm₂]
          exact hx0.trans (hom_eq_comp_obj (hg (r₂.hk.trans hm₂)).symm _)))
      ((g m).app _ ((D.map (homOfLE hm₂)).app _ r₂.elem)) =
      R.reindex (eqToHom (hx0.trans (hom_eq_comp_obj (hg r₂.hk).symm _)))
        ((g r₂.k).app _ r₂.elem) := by
    rw [h2, ← R.reindex_comp, eqToHom_trans]
  rwa [hL, hR] at hle''

private def directedColimitDescApp (x : ColimCat D) :
    ColimFiber D x →o R.fiber ((directedColimitDescBase D R g hg).obj x) where
  toFun := Quotient.lift (directedColimitDescRepApp D R g hg x) fun r₁ r₂ h ↦
    le_antisymm (directedColimitDescRepApp_mono D R g hg x h.1)
      (directedColimitDescRepApp_mono D R g hg x h.2)
  monotone' a b hab := by
    induction a using Antisymmetrization.induction_on with
    | h r₁ =>
      induction b using Antisymmetrization.induction_on with
      | h r₂ => exact directedColimitDescRepApp_mono D R g hg x hab

private lemma directedColimitDescApp_colimFiberMk (i : I) (A : (D.obj i).C)
    (α : (D.obj i).fiber A) :
    directedColimitDescApp D R g hg (colimObjMk D i A) (colimFiberMk D i A α) =
      R.reindex (eqToHom (directedColimitDescBase_obj D R g hg i A)) ((g i).app A α) := by
  dsimp only [colimFiberMk, colimFiberOfRep, directedColimitDescApp, directedColimitDescRepApp]
  set h := colimObjRep_rel D (colimObjMk D i A) rfl
  set m := Classical.choose h
  set hm := Classical.choose_spec h
  change R.reindex (eqToHom _) ((g m).app _ ((D.obj m).reindex (eqToHom hm.2.2)
    ((D.map (homOfLE hm.2.1)).app A α))) = _
  rw [(g m).app_reindex, ← R.reindex_comp, eqToHom_map, eqToHom_trans,
    hom_eq_comp_app (hg hm.2.1).symm A α, ← R.reindex_comp, eqToHom_trans]

/-- The universal doctrine morphism `(G, 𝔤) : directedColimit D → R` induced by a cocone
`g : ∀ i, Doctrine.Hom (D.obj i) R`. -/
def directedColimitDesc : Doctrine.Hom (directedColimit D) R where
  base := directedColimitDescBase D R g hg
  preservesFiniteProducts := preservesFiniteProducts_directedColimitDescBase D R g hg
  app x := directedColimitDescApp D R g hg x
  naturality {x y} f u := by
    obtain ⟨k, A, B, f', rfl, rfl, rfl⟩ := colimHom_exists_rep_obj D f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    obtain ⟨l, hl, β, hu⟩ := colimFiber_exists_rep D k B u
    have hstep : colimHomMk D k f' ≫ eqToHom (colimObjMk_map_obj D hl B).symm =
        eqToHom (colimObjMk_map_obj D hl A).symm ≫
          colimHomMk D l ((D.map (homOfLE hl)).base.map f') := by
      rw [colimHomMk_map D hl f']
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hu, ← (directedColimit D).reindex_comp, hstep, (directedColimit D).reindex_comp,
      directedColimit_reindex_colimHomMk]
    have hre : ∀ (C : (D.obj k).C)
        (γ : (D.obj l).fiber ((D.map (homOfLE hl)).base.obj C)),
        directedColimitDescApp D R g hg (colimObjMk D k C)
          ((directedColimit D).reindex (eqToHom (colimObjMk_map_obj D hl C).symm)
            (colimFiberMk D l _ γ)) =
          R.reindex (eqToHom ((directedColimitDescBase_obj D R g hg k C).trans
            (hom_eq_comp_obj (hg hl).symm C))) ((g l).app _ γ) := fun C γ ↦ by
      change directedColimitDescApp D R g hg (colimObjMk D k C)
          (colimReindex D (eqToHom (colimObjMk_map_obj D hl C).symm)
            (colimFiberOfRep D rfl γ)) = _
      rw [colimReindex_eqToHom_colimFiberOfRep]
      dsimp only [colimFiberOfRep, directedColimitDescApp, directedColimitDescRepApp]
      set h := colimObjRep_rel D (colimObjMk D k C) (colimObjMk_map_obj D hl C)
      set m := Classical.choose h
      set hm := Classical.choose_spec h
      change R.reindex (eqToHom _) ((g m).app _ ((D.obj m).reindex (eqToHom hm.2.2)
        ((D.map (homOfLE hm.2.1)).app _ γ))) = _
      rw [(g m).app_reindex, ← R.reindex_comp, eqToHom_map, eqToHom_trans,
        hom_eq_comp_app (hg hm.2.1).symm _ γ, ← R.reindex_comp, eqToHom_trans]
    change directedColimitDescApp D R g hg (colimObjMk D k A) _ =
      R.reindex ((directedColimitDescBase D R g hg).map (colimHomMk D k f'))
        (directedColimitDescApp D R g hg (colimObjMk D k B) _)
    rw [hre A _, hre B β, directedColimitDescBase_map, (g l).app_reindex,
      ← R.reindex_comp, ← R.reindex_comp, hom_eq_comp_map (hg hl).symm f']
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

@[simp] theorem directedColimitDesc_base_obj (i : I) (A : (D.obj i).C) :
    (directedColimitDesc D R g hg).base.obj (colimObjMk D i A) = (g i).base.obj A := by
  dsimp only [directedColimitDesc]
  exact directedColimitDescBase_obj D R g hg i A

theorem directedColimitDesc_base_map (k : I) {A B : (D.obj k).C} (f : A ⟶ B) :
    (directedColimitDesc D R g hg).base.map (colimHomMk D k f) =
      eqToHom (directedColimitDesc_base_obj D R g hg k A) ≫ (g k).base.map f ≫
        eqToHom (directedColimitDesc_base_obj D R g hg k B).symm := by
  dsimp only [directedColimitDesc]
  exact directedColimitDescBase_map D R g hg k f

@[simp] theorem directedColimitDesc_app (i : I) (A : (D.obj i).C) (α : (D.obj i).fiber A) :
    (directedColimitDesc D R g hg).app (colimObjMk D i A) (colimFiberMk D i A α) =
      R.reindex (eqToHom (directedColimitDesc_base_obj D R g hg i A)) ((g i).app A α) := by
  dsimp only [directedColimitDesc]
  exact directedColimitDescApp_colimFiberMk D R g hg i A α

theorem prodComparison_directedColimitDesc (k : I) (A B : (D.obj k).C) :
    prodComparison (directedColimitDesc D R g hg).base (colimObjMk D k A) (colimObjMk D k B) =
      (directedColimitDesc D R g hg).base.map (colimProdIso D k A B).hom ≫
        eqToHom (directedColimitDesc_base_obj D R g hg k (A ⨯ B)) ≫
        prodComparison (g k).base A B ≫
        prod.map (eqToHom (directedColimitDesc_base_obj D R g hg k A).symm)
          (eqToHom (directedColimitDesc_base_obj D R g hg k B).symm) := by
  dsimp only [directedColimitDesc]
  exact prodComparison_directedColimitDescBase D R g hg k A B

/-- Universal property factorization
`(directedColimitInj D i).comp (directedColimitDesc D R g hg) = g i`. -/
@[simp] theorem directedColimitInj_comp_desc (i : I) :
    (directedColimitInj D i).comp (directedColimitDesc D R g hg) = g i := by
  apply doctrineHom_ext (fun A ↦ directedColimitDesc_base_obj D R g hg i A)
  · intro A B f
    exact directedColimitDesc_base_map D R g hg i f
  · intro A α
    exact directedColimitDesc_app D R g hg i A α

/-- Uniqueness of the universal factorization `directedColimitDesc D R g hg`. -/
theorem directedColimitDesc_unique (ψ : Doctrine.Hom (directedColimit D) R)
    (hψ : ∀ i : I, (directedColimitInj D i).comp ψ = g i) :
    ψ = directedColimitDesc D R g hg := by
  have hobj : ∀ x : (directedColimit D).C,
      ψ.base.obj x = (directedColimitDesc D R g hg).base.obj x := by
    intro x
    obtain ⟨i, A, rfl⟩ := colimObj_exists_rep D x
    exact (hom_eq_comp_obj (hψ i).symm A).symm.trans
      (directedColimitDesc_base_obj D R g hg i A).symm
  apply doctrineHom_ext hobj
  · intro x y f
    obtain ⟨k, A, B, f', rfl, rfl, rfl⟩ := colimHom_exists_rep_obj D f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hmap := hom_eq_comp_map (hψ k).symm f'
    have hdesc := directedColimitDesc_base_map D R g hg k f'
    rw [hdesc, hmap]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  · intro x u
    obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
    obtain ⟨l, hl, α, hu⟩ := colimFiber_exists_rep D k A u
    rw [hu, ψ.naturality, (directedColimitDesc D R g hg).naturality]
    have hl_app := hom_eq_comp_app (hψ l).symm ((D.map (homOfLE hl)).base.obj A) α
    have hl_desc := directedColimitDesc_app D R g hg l ((D.map (homOfLE hl)).base.obj A) α
    have hstep : ψ.app (colimObjMk D l ((D.map (homOfLE hl)).base.obj A))
        (colimFiberMk D l _ α) =
        R.reindex (eqToHom (hobj (colimObjMk D l ((D.map (homOfLE hl)).base.obj A))))
          ((directedColimitDesc D R g hg).app (colimObjMk D l _) (colimFiberMk D l _ α)) := by
      rw [hl_desc, hl_app, ← R.reindex_comp, ← R.reindex_comp,
        eqToHom_trans, eqToHom_trans, eqToHom_refl, R.reindex_id]
      rfl
    rw [hstep, ← R.reindex_comp, ← R.reindex_comp, eqToHom_map, eqToHom_map,
      eqToHom_trans, eqToHom_trans]

end Desc

end UniversalProperty

/-! ### Categorical `Cocone`, `IsColimit`, `HasColimit`, and `HasColimitsOfShape` -/

section CategoricalColimit

variable {I : Type uI} [Preorder I] [Nonempty I] [IsDirectedOrder I]

/-- The colimit cocone over `D : I ⥤ Doctrine.{max uI u, max uI v, max uI w}` with vertex
`directedColimit D`. -/
abbrev directedColimitCocone (D : I ⥤ Doctrine.{max uI u, max uI v, max uI w}) :
    Limits.Cocone D where
  pt := directedColimit D
  ι :=
    { app := directedColimitInj D
      naturality := fun {i j} f ↦ by
        have hf : homOfLE f.le = f := homOfLE_leOfHom f
        rw [← hf]
        change (D.map (homOfLE f.le)).comp (directedColimitInj D j) =
          (directedColimitInj D i).comp (Doctrine.Hom.id (directedColimit D))
        rw [Doctrine.Hom.comp_id, directedColimitInj_comp] }

/-- Proof that `directedColimitCocone D` is a colimit cocone in `Doctrine`. -/
def directedColimitIsColimit (D : I ⥤ Doctrine.{max uI u, max uI v, max uI w}) :
    Limits.IsColimit (directedColimitCocone D) where
  desc s := directedColimitDesc D s.pt s.ι.app fun {_ j} h ↦
    (Doctrine.comp_eq_hom_comp (D.map (homOfLE h)) (s.ι.app j)).symm.trans (s.w (homOfLE h))
  fac s i := directedColimitInj_comp_desc D s.pt s.ι.app _ i
  uniq s m hm := directedColimitDesc_unique D s.pt s.ι.app _ m fun i ↦
    (Doctrine.comp_eq_hom_comp (directedColimitInj D i) m).symm.trans (hm i)

/-- Every diagram of doctrines indexed by a nonempty directed preorder admits a colimit. -/
theorem hasColimit_of_directed (D : I ⥤ Doctrine.{max uI u, max uI v, max uI w}) :
    Limits.HasColimit D :=
  Limits.HasColimit.mk ⟨directedColimitCocone D, directedColimitIsColimit D⟩

end CategoricalColimit

/-- The category of doctrines has colimits of shape `I` for every nonempty directed preorder
`I`. -/
theorem hasColimitsOfShape_of_directed (I : Type uI) [Preorder I] [Nonempty I]
    [IsDirectedOrder I] :
    Limits.HasColimitsOfShape I (Doctrine.{max uI u, max uI v, max uI w}) :=
  ⟨fun D ↦ hasColimit_of_directed D⟩

end Papers.arxiv_2310_08374
