module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bayer, Aleksey Gonus, Christoph
   Benzmüller, Dana S. Scott, "Category Theory in Isabelle/HOL as a Basis for Meta-logical
   Investigation", arXiv:2306.09074 (v1), https://arxiv.org/abs/2306.09074, DOI:
   https://doi.org/10.1007/978-3-031-42753-4_5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Types.Basic
public import Papers.arxiv_2306_09074.ElementaryTopos

/-!
# Section 3 Concrete Model: The Category of Sets as an Elementary Topos in Free Logic

Constructs concrete, non-degenerate instances of the free-logic natural isomorphism structure and
the elementary topos hierarchy from Sections 2.2 and 3 of Bayer, Gonus, Benzmüller, and Scott
(`arXiv:2306.09074v1`):
- **Identity Natural Transformation and Natural Isomorphism (`FreeNatTrans2.id`,
  `FreeInvNatTrans.refl`, `paper.tex:188`)**: Exhibits the identity natural transformation and
  reflexive natural isomorphism on any `FreeFunctor`.
- **The Category of Sets as an Elementary Topos (`SetFreeCategory`, `paper.tex:205-220`)**:
  Instantiates `FreeCartesianCategory (FreeMor (Type u))`,
  `FreeCartesianClosedCategory (FreeMor (Type u))`, and `FreeTopos (FreeMor (Type u))` with
  terminal object `PUnit`, binary products `X × Y`, exponential objects `X → Y`, and subobject
  classifier `ULift.{u} Prop`.

## Main declarations

- `Papers.«arxiv-2306.09074».FreeNatTrans2.id`, `FreeInvNatTrans.refl`: Identity natural
  transformation and natural isomorphism (`paper.tex:188`).
- `Papers.«arxiv-2306.09074».instFreeCartesianCategorySet`: Concrete `FreeCartesianCategory`
  structure on `FreeMor (Type u)` (`paper.tex:205-209`).
- `Papers.«arxiv-2306.09074».instFreeCartesianClosedCategorySet`: Concrete
  `FreeCartesianClosedCategory` structure on `FreeMor (Type u)` (`paper.tex:209`).
- `Papers.«arxiv-2306.09074».instFreeToposSet`: Concrete `FreeTopos` structure on
  `FreeMor (Type u)` (`paper.tex:213-220`, Figure 2 `fig:topos`).
-/

public section

namespace Papers.arxiv_2306_09074

open CategoryTheory

universe u v

/-! ### Identity Natural Transformation and Natural Isomorphism (`paper.tex:188`) -/

namespace FreeNatTrans2

variable {α : Type u} {β : Type v} [FreeCategory α] [FreeCategory β]

/-- The identity natural transformation `F ⇒ F` on any `FreeFunctor α β`. -/
def id (F : FreeFunctor α β) : FreeNatTrans2 F F where
  app := F
  app_isHom hA := (F.map_idEx hA).isHom_self
  naturality x := by
    by_cases hx : FreeCategory.E x
    · intro _
      have hFx : FreeCategory.E (F x) := F.map_exists x hx
      have hFxHom := FreeCategory.isHom_self_of_exists hFx
      have hdom : F (FreeCategory.dom x) = FreeCategory.dom (F x) :=
        (F.map_dom x) (Or.inr ((FreeCategory.exists_dom_iff (F x)).mpr hFx))
      have hcod : F (FreeCategory.cod x) = FreeCategory.cod (F x) :=
        (F.map_cod x) (Or.inr ((FreeCategory.exists_cod_iff (F x)).mpr hFx))
      rw [hdom, hcod, hFxHom.comp_right_id, hFxHom.comp_left_id]
    · apply klEq_of_not_exists
      · intro hE
        have h1 : FreeCategory.E (F x) :=
          (FreeCategory.exists_dom_iff (F x)).mp
            ((FreeCategory.exists_comp_iff (F x) (F (FreeCategory.dom x))).mp hE).2.1
        exact hx ((F.map_exists_iff x).mp h1)
      · intro hE
        have h2 : FreeCategory.E (F x) :=
          (FreeCategory.exists_cod_iff (F x)).mp
            ((FreeCategory.exists_comp_iff (F (FreeCategory.cod x)) (F x)).mp hE).2.2
        exact hx ((F.map_exists_iff x).mp h2)

end FreeNatTrans2

namespace FreeInvNatTrans

variable {α : Type u} {β : Type v} [FreeCategory α] [FreeCategory β]

/-- Reflexivity of `FreeInvNatTrans`: the identity natural isomorphism on `F : FreeFunctor α β`. -/
def refl (F : FreeFunctor α β) : FreeInvNatTrans F F where
  hom := FreeNatTrans2.id F
  inv := FreeNatTrans2.id F
  inv_comp_hom hA := (F.map_idEx hA).comp_self
  hom_comp_inv hA := (F.map_idEx hA).comp_self

end FreeInvNatTrans

/-! ### Helper API for `FreeMor C` -/

namespace FreeMor

variable {C : Type u} [Category.{v} C]

/-- Object `X : C` viewed as an existing identity morphism `some ⟨X, X, 𝟙 X⟩` in `FreeMor C`. -/
@[expose]
def idMor (X : C) : FreeMor C :=
  some ⟨X, X, 𝟙 X⟩

/-- Morphism `f : X ⟶ Y` viewed as an existing element `some ⟨X, Y, f⟩` in `FreeMor C`. -/
@[expose]
def homMor {X Y : C} (f : X ⟶ Y) : FreeMor C :=
  some ⟨X, Y, f⟩

@[simp]
theorem E_idMor (X : C) : FreeCategory.E (idMor X) := by
  rfl

@[simp]
theorem E_homMor {X Y : C} (f : X ⟶ Y) : FreeCategory.E (homMor f) := by
  rfl

@[simp]
theorem dom_homMor {X Y : C} (f : X ⟶ Y) : FreeCategory.dom (homMor f) = idMor X := by
  rfl

@[simp]
theorem cod_homMor {X Y : C} (f : X ⟶ Y) : FreeCategory.cod (homMor f) = idMor Y := by
  rfl

theorem idEx_idMor (X : C) : FreeCategory.IdEx (idMor X) :=
  ⟨rfl, rfl, rfl⟩

theorem isHom_homMor {X Y : C} (f : X ⟶ Y) :
    FreeCategory.IsHom (homMor f) (idMor X) (idMor Y) :=
  ⟨rfl, rfl, rfl⟩

@[simp]
theorem comp_homMor {X Y Z : C} (g : Y ⟶ Z) (f : X ⟶ Y) :
    FreeCategory.comp (homMor g) (homMor f) = homMor (f ≫ g) := by
  change FreeMor.comp (some ⟨Y, Z, g⟩) (some ⟨X, Y, f⟩) = some ⟨X, Z, f ≫ g⟩
  exact FreeMor.comp_some_same X Y Z g f

theorem homMor_inj {X Y : C} {f g : X ⟶ Y} (h : homMor f = homMor g) : f = g := by
  injection h with h1
  injection h1 with _ h2
  injection h2 with _ h3

theorem eq_idMor_of_idEx {A : FreeMor C} (hA : FreeCategory.IdEx A) :
    ∃ X : C, A = idMor X := by
  rcases A with _ | ⟨X, Y, f⟩
  · exact (FreeMor.not_E_none hA.1).elim
  have hXY : X = Y :=
    congrArg (fun m => match m with | some s => s.2.1 | none => X) hA.2.1
  cases hXY
  exact ⟨X, hA.2.1.symm⟩

theorem eq_homMor_of_isHom {f : FreeMor C} {X Y : C}
    (hf : FreeCategory.IsHom f (idMor X) (idMor Y)) :
    ∃ mf : X ⟶ Y, f = homMor mf := by
  rcases f with _ | ⟨W, Z, mf⟩
  · exact (FreeMor.not_E_none hf.1).elim
  have hW : W = X :=
    congrArg (fun m => match m with | some s => s.1 | none => X) hf.2.1
  cases hW
  have hZ : Z = Y :=
    congrArg (fun m => match m with | some s => s.1 | none => Y) hf.2.2
  cases hZ
  exact ⟨mf, rfl⟩

end FreeMor

/-! ### The Category of Sets `FreeMor (Type u)` as an Elementary Topos (`paper.tex:205-220`) -/

/-- Concrete `FreeCartesianCategory` instance on the one-sorted category of sets
`FreeMor (Type u)` (`paper.tex:205-209`). -/
noncomputable instance instFreeCartesianCategorySet :
    FreeCartesianCategory (FreeMor (Type u)) where
  one := FreeMor.idMor PUnit
  termMor A :=
    match A with
    | some ⟨X, _, _⟩ => FreeMor.homMor (TypeCat.ofHom (fun _ : X => PUnit.unit))
    | none => none
  idEx_one := FreeMor.idEx_idMor PUnit
  termMor_isHom {A} hA := by
    rcases FreeMor.eq_idMor_of_idEx hA with ⟨X, rfl⟩
    exact FreeMor.isHom_homMor _
  termMor_unique {A u} hA hu := by
    rcases FreeMor.eq_idMor_of_idEx hA with ⟨X, rfl⟩
    rcases FreeMor.eq_homMor_of_isHom hu with ⟨mu, rfl⟩
    change FreeMor.homMor mu = FreeMor.homMor (TypeCat.ofHom (fun _ : X => PUnit.unit))
    congr 1
  prodObj A B :=
    match A, B with
    | some ⟨X, _, _⟩, some ⟨Y, _, _⟩ => FreeMor.idMor (X × Y)
    | _, _ => none
  fstProj A B :=
    match A, B with
    | some ⟨X, _, _⟩, some ⟨Y, _, _⟩ => FreeMor.homMor (TypeCat.ofHom (@Prod.fst X Y))
    | _, _ => none
  sndProj A B :=
    match A, B with
    | some ⟨X, _, _⟩, some ⟨Y, _, _⟩ => FreeMor.homMor (TypeCat.ofHom (@Prod.snd X Y))
    | _, _ => none
  isBinaryProduct_prod {A B} hA hB := by
    rcases FreeMor.eq_idMor_of_idEx hA with ⟨X, rfl⟩
    rcases FreeMor.eq_idMor_of_idEx hB with ⟨Y, rfl⟩
    refine ⟨FreeMor.idEx_idMor X, FreeMor.idEx_idMor Y, FreeMor.idEx_idMor (X × Y),
      FreeMor.isHom_homMor _, FreeMor.isHom_homMor _, ?_⟩
    intro Z f g hf hg
    rcases FreeMor.eq_idMor_of_idEx hf.idEx_dom with ⟨W, rfl⟩
    rcases FreeMor.eq_homMor_of_isHom hf with ⟨mf, rfl⟩
    rcases FreeMor.eq_homMor_of_isHom hg with ⟨mg, rfl⟩
    refine ⟨FreeMor.homMor (TypeCat.ofHom (fun w : W => (mf w, mg w))), ?_, ?_⟩
    · refine ⟨FreeMor.isHom_homMor _, ?_, ?_⟩
      · have hEq :
            FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom (@Prod.fst X Y)))
              (FreeMor.homMor (TypeCat.ofHom (fun w : W => (mf w, mg w)))) =
              FreeMor.homMor mf := by
          rw [FreeMor.comp_homMor]
          rfl
        exact ⟨hEq, hEq.symm ▸ rfl, rfl⟩
      · have hEq :
            FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom (@Prod.snd X Y)))
              (FreeMor.homMor (TypeCat.ofHom (fun w : W => (mf w, mg w)))) =
              FreeMor.homMor mg := by
          rw [FreeMor.comp_homMor]
          rfl
        exact ⟨hEq, hEq.symm ▸ rfl, rfl⟩
    · rintro u ⟨hu, h1, h2⟩
      rcases FreeMor.eq_homMor_of_isHom hu with ⟨mu, rfl⟩
      have h1_eq :
          FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom (@Prod.fst X Y)))
            (FreeMor.homMor mu) = FreeMor.homMor mf :=
        h1.1
      have h2_eq :
          FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom (@Prod.snd X Y)))
            (FreeMor.homMor mu) = FreeMor.homMor mg :=
        h2.1
      rw [FreeMor.comp_homMor] at h1_eq h2_eq
      have h1' := FreeMor.homMor_inj h1_eq
      have h2' := FreeMor.homMor_inj h2_eq
      congr 1
      ext w
      · exact congr($h1' w)
      · exact congr($h2' w)

/-- Concrete `FreeCartesianClosedCategory` instance on the one-sorted category of sets
`FreeMor (Type u)` (`paper.tex:209`). -/
noncomputable instance instFreeCartesianClosedCategorySet :
    FreeCartesianClosedCategory (FreeMor (Type u)) where
  expObj B A :=
    match A, B with
    | some ⟨X, _, _⟩, some ⟨Y, _, _⟩ => FreeMor.idMor (X → Y)
    | _, _ => none
  evalMor A B :=
    match A, B with
    | some ⟨X, _, _⟩, some ⟨Y, _, _⟩ =>
        FreeMor.homMor (TypeCat.ofHom (fun p : (X → Y) × X => p.1 p.2))
    | _, _ => none
  idEx_expObj {A B} hA hB := by
    rcases FreeMor.eq_idMor_of_idEx hA with ⟨X, rfl⟩
    rcases FreeMor.eq_idMor_of_idEx hB with ⟨Y, rfl⟩
    exact FreeMor.idEx_idMor (X → Y)
  evalMor_isHom {A B} hA hB := by
    rcases FreeMor.eq_idMor_of_idEx hA with ⟨X, rfl⟩
    rcases FreeMor.eq_idMor_of_idEx hB with ⟨Y, rfl⟩
    exact FreeMor.isHom_homMor _
  exp_universal {A B C f} hA hB hC hf := by
    rcases FreeMor.eq_idMor_of_idEx hA with ⟨X, rfl⟩
    rcases FreeMor.eq_idMor_of_idEx hB with ⟨Y, rfl⟩
    rcases FreeMor.eq_idMor_of_idEx hC with ⟨Z, rfl⟩
    rcases FreeMor.eq_homMor_of_isHom hf with ⟨mf, rfl⟩
    let mg : Z ⟶ (X → Y) := TypeCat.ofHom (fun z x => mf (z, x))
    refine ⟨FreeMor.homMor mg, ?_, ?_⟩
    · refine ⟨FreeMor.isHom_homMor mg, ?_⟩
      let mh : (Z × X) ⟶ ((X → Y) × X) := TypeCat.ofHom (fun p => (mg p.1, p.2))
      refine ⟨FreeMor.homMor mh, FreeMor.isHom_homMor mh, ?_, ?_, ?_⟩
      · change FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom Prod.fst)) (FreeMor.homMor mh) =
          FreeCategory.comp (FreeMor.homMor mg) (FreeMor.homMor (TypeCat.ofHom Prod.fst))
        rw [FreeMor.comp_homMor, FreeMor.comp_homMor]
        rfl
      · change FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom Prod.snd)) (FreeMor.homMor mh) =
          FreeMor.homMor (TypeCat.ofHom Prod.snd)
        rw [FreeMor.comp_homMor]
        rfl
      · change FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom (fun p : (X → Y) × X => p.1 p.2)))
          (FreeMor.homMor mh) = FreeMor.homMor mf
        rw [FreeMor.comp_homMor]
        rfl
    · rintro g ⟨hg, h, hh, h1, h2, hev⟩
      rcases FreeMor.eq_homMor_of_isHom hg with ⟨mg', rfl⟩
      rcases FreeMor.eq_homMor_of_isHom hh with ⟨mh', rfl⟩
      change FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom Prod.fst)) (FreeMor.homMor mh') =
        FreeCategory.comp (FreeMor.homMor mg') (FreeMor.homMor (TypeCat.ofHom Prod.fst)) at h1
      change FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom Prod.snd)) (FreeMor.homMor mh') =
        FreeMor.homMor (TypeCat.ofHom Prod.snd) at h2
      change FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom (fun p : (X → Y) × X => p.1 p.2)))
        (FreeMor.homMor mh') = FreeMor.homMor mf at hev
      rw [FreeMor.comp_homMor, FreeMor.comp_homMor] at h1
      rw [FreeMor.comp_homMor] at h2 hev
      have h1' := FreeMor.homMor_inj h1
      have h2' := FreeMor.homMor_inj h2
      have hev' := FreeMor.homMor_inj hev
      congr 1
      ext z x
      have hp1 : (mh' (z, x)).1 = mg' z := congr($h1' (z, x))
      have hp2 : (mh' (z, x)).2 = x := congr($h2' (z, x))
      have hev_zx : (mh' (z, x)).1 (mh' (z, x)).2 = mf (z, x) := congr($hev' (z, x))
      rw [hp1, hp2] at hev_zx
      exact hev_zx

/-- In `FreeMor (Type u)`, every monomorphism `FreeMor.homMor ms` (`isMonic`) has an injective
underlying function `Function.Injective ms`. -/
theorem injective_of_isMonic_homMor {X Y : Type u} {ms : X ⟶ Y}
    (hms : FreeCategory.isMonic (FreeMor.homMor ms)) :
    Function.Injective ms := by
  intro x₁ x₂ hEq
  let g₁ : PUnit ⟶ X := TypeCat.ofHom (fun _ => x₁)
  let g₂ : PUnit ⟶ X := TypeCat.ofHom (fun _ => x₂)
  have hComp :
      exEq FreeCategory.E
        (FreeCategory.comp (FreeMor.homMor ms) (FreeMor.homMor g₁))
        (FreeCategory.comp (FreeMor.homMor ms) (FreeMor.homMor g₂)) := by
    rw [FreeMor.comp_homMor, FreeMor.comp_homMor]
    refine ⟨?_, rfl, rfl⟩
    congr 1
    ext u
    exact hEq
  have hgEq := FreeMor.homMor_inj (hms.2 (FreeMor.homMor g₁) (FreeMor.homMor g₂) hComp).1
  exact congr($hgEq PUnit.unit)

/-- Concrete `FreeTopos` instance on the one-sorted category of sets `FreeMor (Type u)`
(`paper.tex:205, 213-220`, Figure 2 `fig:topos`). -/
noncomputable instance instFreeToposSet : FreeTopos (FreeMor (Type u)) where
  subobjectClassifier := FreeMor.idMor (ULift.{u} Prop)
  trueMor := FreeMor.homMor (TypeCat.ofHom (fun _ : PUnit => ULift.up True))
  idEx_subobjectClassifier := FreeMor.idEx_idMor (ULift.{u} Prop)
  trueMap := FreeMor.isHom_homMor _
  toposProperty s hs := by
    rcases s with _ | ⟨X, Y, ms⟩
    · exact (FreeMor.not_E_none hs.1).elim
    have hinj : Function.Injective ms := injective_of_isMonic_homMor hs
    let mχ : Y ⟶ ULift.{u} Prop := TypeCat.ofHom (fun y => ULift.up (∃ x : X, ms x = y))
    refine ⟨FreeMor.homMor mχ, ?_, ?_⟩
    · refine ⟨FreeMor.isHom_homMor mχ, ?_⟩
      refine ⟨?_, ?_⟩
      · change exEq FreeCategory.E
          (FreeCategory.comp (FreeMor.homMor mχ) (FreeMor.homMor ms))
          (FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom (fun _ : PUnit => ULift.up True)))
            (FreeMor.homMor (TypeCat.ofHom (fun _ : X => PUnit.unit))))
        rw [FreeMor.comp_homMor, FreeMor.comp_homMor]
        refine ⟨?_, rfl, rfl⟩
        congr 1
        ext x
        exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
      · intro k₁ k₂ hk
        have hEk₁ : FreeCategory.E (FreeCategory.comp (FreeMor.homMor mχ) k₁) := hk.2.1
        have hEk₂ :
            FreeCategory.E
              (FreeCategory.comp
                (FreeMor.homMor (TypeCat.ofHom (fun _ : PUnit => ULift.up True))) k₂) :=
          hk.2.2
        rcases k₁ with _ | ⟨Z₁, Y₁, mk₁⟩
        · exact (FreeMor.not_E_none
            ((FreeCategory.exists_cod_iff none).mp
              ((FreeCategory.exists_comp_iff _ none).mp hEk₁).2.2)).elim
        rcases k₂ with _ | ⟨Z₂, P₂, mk₂⟩
        · exact (FreeMor.not_E_none
            ((FreeCategory.exists_cod_iff none).mp
              ((FreeCategory.exists_comp_iff _ none).mp hEk₂).2.2)).elim
        have hY₁ : Y₁ = Y := by
          have h1 := ((FreeCategory.exists_comp_iff (FreeMor.homMor mχ)
            (some ⟨Z₁, Y₁, mk₁⟩)).mp hEk₁).1
          exact (congrArg (fun m => match m with | some s => s.1 | none => Y) h1).symm
        cases hY₁
        have hP₂ : P₂ = PUnit := by
          have h1 := ((FreeCategory.exists_comp_iff
            (FreeMor.homMor (TypeCat.ofHom (fun _ : PUnit => ULift.up True)))
            (some ⟨Z₂, P₂, mk₂⟩)).mp hEk₂).1
          exact (congrArg (fun m => match m with | some s => s.1 | none => PUnit) h1).symm
        cases hP₂
        have hZ : Z₁ = Z₂ := by
          have h1 : FreeCategory.dom (FreeCategory.comp (FreeMor.homMor mχ) (FreeMor.homMor mk₁)) =
              FreeCategory.dom
                (FreeCategory.comp
                  (FreeMor.homMor (TypeCat.ofHom (fun _ : PUnit => ULift.up True)))
                  (FreeMor.homMor mk₂)) :=
            congrArg FreeCategory.dom hk.1
          rw [FreeMor.comp_homMor, FreeMor.comp_homMor] at h1
          exact congrArg (fun m => match m with | some s => s.1 | none => Z₁) h1
        cases hZ
        have hEq_χ :
            ∀ z : Z₁, ∃ x : X, ms x = mk₁ z := by
          intro z
          have h1 := hk.1
          change FreeCategory.comp (FreeMor.homMor mχ) (FreeMor.homMor mk₁) =
            FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom (fun _ : PUnit => ULift.up True)))
              (FreeMor.homMor mk₂) at h1
          rw [FreeMor.comp_homMor, FreeMor.comp_homMor] at h1
          have h2 := congr($(FreeMor.homMor_inj h1) z)
          have h3 : (ULift.up (∃ x : X, ms x = mk₁ z) : ULift.{u} Prop).down =
              (ULift.up True : ULift.{u} Prop).down :=
            congrArg ULift.down h2
          exact of_eq_true h3
        classical
        let mu : Z₁ ⟶ X := TypeCat.ofHom (fun z => Classical.choose (hEq_χ z))
        refine ⟨FreeMor.homMor mu, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · change exEq FreeCategory.E
              (FreeCategory.comp (FreeMor.homMor ms) (FreeMor.homMor mu))
              (FreeMor.homMor mk₁)
            rw [FreeMor.comp_homMor]
            refine ⟨?_, rfl, rfl⟩
            congr 1
            ext z
            exact Classical.choose_spec (hEq_χ z)
          · change exEq FreeCategory.E
              (FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom (fun _ : X => PUnit.unit)))
                (FreeMor.homMor mu))
              (FreeMor.homMor mk₂)
            rw [FreeMor.comp_homMor]
            refine ⟨?_, rfl, rfl⟩
            congr 1
        · rintro u ⟨hu1, _⟩
          have hEu : FreeCategory.E (FreeCategory.comp (FreeMor.homMor ms) u) := hu1.2.1
          rcases u with _ | ⟨Zu, Xu, mu'⟩
          · exact (FreeMor.not_E_none
              ((FreeCategory.exists_cod_iff none).mp
                ((FreeCategory.exists_comp_iff _ none).mp hEu).2.2)).elim
          have hXu : Xu = X := by
            have h1 := ((FreeCategory.exists_comp_iff (FreeMor.homMor ms)
              (some ⟨Zu, Xu, mu'⟩)).mp hEu).1
            exact (congrArg (fun m => match m with | some s => s.1 | none => X) h1).symm
          cases hXu
          have hZu : Zu = Z₁ := by
            have h1 : FreeCategory.dom (FreeCategory.comp (FreeMor.homMor ms)
                (FreeMor.homMor mu')) = FreeCategory.dom (FreeMor.homMor mk₁) :=
              congrArg FreeCategory.dom hu1.1
            rw [FreeMor.comp_homMor] at h1
            exact congrArg (fun m => match m with | some s => s.1 | none => Z₁) h1
          cases hZu
          have hu1_eq :
              FreeCategory.comp (FreeMor.homMor ms) (FreeMor.homMor mu') =
                FreeMor.homMor mk₁ :=
            hu1.1
          rw [FreeMor.comp_homMor] at hu1_eq
          have hmu' := FreeMor.homMor_inj hu1_eq
          change FreeMor.homMor mu' = FreeMor.homMor mu
          congr 1
          ext z
          apply hinj
          have h1 : ms (mu' z) = mk₁ z := congr($hmu' z)
          exact h1.trans (Classical.choose_spec (hEq_χ z)).symm
    · rintro χ' ⟨hχ', hpb'⟩
      rcases FreeMor.eq_homMor_of_isHom hχ' with ⟨mχ', rfl⟩
      congr 1
      ext y
      constructor
      · intro hy
        let k₁ : PUnit ⟶ Y := TypeCat.ofHom (fun _ => y)
        let k₂ : PUnit ⟶ PUnit := 𝟙 PUnit
        have hComm :
            exEq FreeCategory.E
              (FreeCategory.comp (FreeMor.homMor mχ') (FreeMor.homMor k₁))
              (FreeCategory.comp
                (FreeMor.homMor (TypeCat.ofHom (fun _ : PUnit => ULift.up True)))
                (FreeMor.homMor k₂)) := by
          rw [FreeMor.comp_homMor, FreeMor.comp_homMor]
          refine ⟨?_, rfl, rfl⟩
          congr 1
          ext u
          exact ⟨fun _ => trivial, fun _ => hy⟩
        rcases hpb'.2 (FreeMor.homMor k₁) (FreeMor.homMor k₂) hComm with ⟨u, ⟨hu1, _⟩, _⟩
        have hEu : FreeCategory.E (FreeCategory.comp (FreeMor.homMor ms) u) := hu1.2.1
        rcases u with _ | ⟨Zu, Xu, mu⟩
        · exact (FreeMor.not_E_none
            ((FreeCategory.exists_cod_iff none).mp
              ((FreeCategory.exists_comp_iff _ none).mp hEu).2.2)).elim
        have hXu : Xu = X := by
          have h1 := ((FreeCategory.exists_comp_iff (FreeMor.homMor ms)
            (some ⟨Zu, Xu, mu⟩)).mp hEu).1
          exact (congrArg (fun m => match m with | some s => s.1 | none => X) h1).symm
        cases hXu
        have hZu : Zu = PUnit := by
          have h1 : FreeCategory.dom (FreeCategory.comp (FreeMor.homMor ms) (FreeMor.homMor mu)) =
              FreeCategory.dom (FreeMor.homMor k₁) :=
            congrArg FreeCategory.dom hu1.1
          rw [FreeMor.comp_homMor] at h1
          exact congrArg (fun m => match m with | some s => s.1 | none => PUnit) h1
        cases hZu
        have hu1_eq :
            FreeCategory.comp (FreeMor.homMor ms) (FreeMor.homMor mu) =
              FreeMor.homMor k₁ :=
          hu1.1
        rw [FreeMor.comp_homMor] at hu1_eq
        have hmu := FreeMor.homMor_inj hu1_eq
        exact ⟨mu PUnit.unit, congr($hmu PUnit.unit)⟩
      · rintro ⟨x, rfl⟩
        have h1 := hpb'.1.1
        change FreeCategory.comp (FreeMor.homMor mχ') (FreeMor.homMor ms) =
          FreeCategory.comp (FreeMor.homMor (TypeCat.ofHom (fun _ : PUnit => ULift.up True)))
            (FreeMor.homMor (TypeCat.ofHom (fun _ : X => PUnit.unit))) at h1
        rw [FreeMor.comp_homMor, FreeMor.comp_homMor] at h1
        have h2 := congr($(FreeMor.homMor_inj h1) x)
        exact of_eq_true (congrArg ULift.down h2)

/-- **Concrete Counterexample Witness for Literal Figure 2 Typing (`fig:topos`, `paper.tex:215`,
`topos.png`)**:
In the concrete elementary topos `FreeMor (Type u)`, the inclusion `PEmpty ⟶ PUnit` is a
monomorphism (`FreeCategory.isMonic`), yet admits no morphism `χ : dom s → Ω` forming a pullback
diagram with `!₁ (dom s)` and `t` (whereas the repaired `FreeTopos.toposProperty` with
`χ : cod s → Ω` uniquely classifies it via `instFreeToposSet`). -/
theorem exists_monic_not_toposPropertyLiteral :
    ∃ s : FreeMor (Type u),
      FreeCategory.isMonic s ∧
      ∀ χ : FreeMor (Type u),
        FreeCategory.IsHom χ (FreeCategory.dom s)
          (FreeTopos.subobjectClassifier (α := FreeMor (Type u))) →
        ¬ FreeCategory.isPullbackDiagram
            (FreeCartesianCategory.termMor (FreeCategory.dom s))
            s (FreeTopos.trueMor (α := FreeMor (Type u))) χ := by
  let ms : PEmpty.{u + 1} ⟶ PUnit.{u + 1} := TypeCat.ofHom PEmpty.elim
  let s : FreeMor (Type u) := FreeMor.homMor ms
  refine ⟨s, ?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro g h hgh
    have hEg : FreeCategory.E (FreeCategory.comp s g) := hgh.2.1
    have hEh : FreeCategory.E (FreeCategory.comp s h) := hgh.2.2
    rcases g with _ | ⟨Zg, Xg, mg⟩
    · exact (FreeMor.not_E_none
        ((FreeCategory.exists_cod_iff none).mp
          ((FreeCategory.exists_comp_iff s none).mp hEg).2.2)).elim
    rcases h with _ | ⟨Zh, Xh, mh⟩
    · exact (FreeMor.not_E_none
        ((FreeCategory.exists_cod_iff none).mp
          ((FreeCategory.exists_comp_iff s none).mp hEh).2.2)).elim
    have hXg : Xg = PEmpty := by
      have h1 := ((FreeCategory.exists_comp_iff s (some ⟨Zg, Xg, mg⟩)).mp hEg).1
      exact (congrArg (fun m => match m with | some r => r.1 | none => PEmpty) h1).symm
    cases hXg
    have hXh : Xh = PEmpty := by
      have h1 := ((FreeCategory.exists_comp_iff s (some ⟨Zh, Xh, mh⟩)).mp hEh).1
      exact (congrArg (fun m => match m with | some r => r.1 | none => PEmpty) h1).symm
    cases hXh
    have hZ : Zg = Zh := by
      have h1 : FreeCategory.dom (FreeCategory.comp s (FreeMor.homMor mg)) =
          FreeCategory.dom (FreeCategory.comp s (FreeMor.homMor mh)) :=
        congrArg FreeCategory.dom hgh.1
      rw [FreeMor.comp_homMor, FreeMor.comp_homMor] at h1
      exact congrArg (fun m => match m with | some r => r.1 | none => Zg) h1
    cases hZ
    refine ⟨?_, rfl, rfl⟩
    change FreeMor.homMor mg = FreeMor.homMor mh
    congr 1
    ext z
    exact PEmpty.elim (mg z)
  · intro χ hχ hpb
    have hdom_cod := toposPropertyLiteral_dom_eq_cod hχ hpb
    have hEmptyUnit : PEmpty.{u + 1} = PUnit.{u + 1} :=
      congrArg (fun m => match m with | some r => r.1 | none => PEmpty.{u + 1}) hdom_cod
    exact PEmpty.elim (cast hEmptyUnit.symm PUnit.unit)

end Papers.arxiv_2306_09074
