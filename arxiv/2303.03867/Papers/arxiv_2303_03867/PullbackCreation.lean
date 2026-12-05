module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Boccali, Andrea Laretto, Fosco
   Loregian, Stefano Luneia, "Completeness for categories of generalized automata",
   arXiv:2303.03867, https://arxiv.org/abs/2303.03867, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.20. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Creates

/-!
# Strict Pullback Stability and Creation of Limits and Colimits for Endofunctor Algebras

Formalization of the categorical limit-creation infrastructure used in the proof of Theorem 3.6 of
Guido Boccali, Andrea Laretto, Fosco Loregian, and Stefano Luneia, *Completeness for categories of
generalized automata* (`arXiv:2303.03867`, `DOI:10.4230/LIPIcs.CALCO.2023.20`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We establish:
- Pullback stability of strict limit creation along limit-preserving functors (Mac Lane,
  *Categories for the Working Mathematician*, V.6, Ex. 3).
- Strict creation of all limits of any shape `J` by `Endofunctor.Algebra.forget F`.
- Creation of colimits of shape `J` by `Endofunctor.Algebra.forget F` whenever `F` preserves
  colimits of shape `J`.

## Main declarations

- `Papers.arxiv_2303_03867.StrictCreatesLimitsOfShape`: strict limit creation along a functor.
- `Papers.arxiv_2303_03867.StrictCategoryPullback`: strict pullback square of categories.
- `Papers.arxiv_2303_03867.createsLimitsOfStrictPullback`: pullback stability of strict
  limit creation along limit-preserving functors.
- `Papers.arxiv_2303_03867.algebraForgetStrictCreatesLimitsOfShape`,
  `Papers.arxiv_2303_03867.instCreatesLimitsOfShapeAlgebraForget`,
  `Papers.arxiv_2303_03867.instCreatesColimitsOfShapeAlgebraForget`: limit and colimit creation
  for `Endofunctor.Algebra.forget F`.

## Source correspondence

- `\label{limcolim}`, `\label{proof_of_limcolim}` (pullback stability and endofunctor-algebra
  limit/colimit creation): `StrictCreatesLimitsOfShape`, `StrictCategoryPullback`,
  `createsLimitsOfStrictPullback`, `algebraForgetStrictCreatesLimitsOfShape`,
  `instCreatesLimitsOfShapeAlgebraForget`, `instCreatesColimitsOfShapeAlgebraForget`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03867

open CategoryTheory CategoryTheory.Limits

universe w' w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ v u

section PullbackStabilityAndCreation

/-- A functor `U : C ⥤ K` strictly creates limits of shape `J` if every limit cone in `K`
under a diagram `D ⋙ U` lifts strictly on the nose to a limit cone in `C` and `U` reflects
limits of shape `J`. -/
structure StrictCreatesLimitsOfShape (J : Type w) [Category.{w'} J]
    {C : Type u₁} [Category.{v₁} C] {K : Type u₂} [Category.{v₂} K] (U : C ⥤ K) where
  /-- `U` reflects limits of shape `J`. -/
  reflectsLimitsOfShape : ReflectsLimitsOfShape J U
  /-- Strict cone lift along `U`. -/
  liftCone : ∀ {D : J ⥤ C} (c : Cone (D ⋙ U)), IsLimit c → Cone D
  /-- The lifted cone maps strictly on the nose to `c`. -/
  mapCone_liftCone : ∀ {D : J ⥤ C} (c : Cone (D ⋙ U)) (hc : IsLimit c),
    U.mapCone (liftCone c hc) = c
  /-- The lifted cone is a limit cone in `C`. -/
  isLimit_liftCone : ∀ {D : J ⥤ C} (c : Cone (D ⋙ U)) (hc : IsLimit c),
    IsLimit (liftCone c hc)

/-- A strict pullback square of categories along `U : C ⥤ K` and `V : B ⥤ K`. -/
structure StrictCategoryPullback
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] {K : Type u₄} [Category.{v₄} K]
    (U' : A ⥤ B) (V' : A ⥤ C) (V : B ⥤ K) (U : C ⥤ K) where
  /-- Strict commutativity of the square. -/
  comm : U' ⋙ V = V' ⋙ U
  /-- Object-level lifting into `A` for compatible objects `b : B` and `c : C`. -/
  objLift : ∀ (b : B) (c : C), V.obj b = U.obj c → A
  /-- Projection `U'` of `objLift`. -/
  U'_objLift : ∀ (b : B) (c : C) (h : V.obj b = U.obj c), U'.obj (objLift b c h) = b
  /-- Projection `V'` of `objLift`. -/
  V'_objLift : ∀ (b : B) (c : C) (h : V.obj b = U.obj c), V'.obj (objLift b c h) = c
  /-- Morphism-level lifting into `A` for compatible morphisms. -/
  mapLift : ∀ {a₁ a₂ : A} (fB : U'.obj a₁ ⟶ U'.obj a₂) (fC : V'.obj a₁ ⟶ V'.obj a₂),
    eqToHom (Functor.congr_obj comm a₁).symm ≫ V.map fB ≫ eqToHom (Functor.congr_obj comm a₂) =
      U.map fC → (a₁ ⟶ a₂)
  /-- Projection `U'` of `mapLift`. -/
  U'_mapLift : ∀ {a₁ a₂ : A} (fB : U'.obj a₁ ⟶ U'.obj a₂) (fC : V'.obj a₁ ⟶ V'.obj a₂)
    (h : eqToHom (Functor.congr_obj comm a₁).symm ≫ V.map fB ≫
      eqToHom (Functor.congr_obj comm a₂) = U.map fC),
    U'.map (mapLift fB fC h) = fB
  /-- Projection `V'` of `mapLift`. -/
  V'_mapLift : ∀ {a₁ a₂ : A} (fB : U'.obj a₁ ⟶ U'.obj a₂) (fC : V'.obj a₁ ⟶ V'.obj a₂)
    (h : eqToHom (Functor.congr_obj comm a₁).symm ≫ V.map fB ≫
      eqToHom (Functor.congr_obj comm a₂) = U.map fC),
    V'.map (mapLift fB fC h) = fC
  /-- Joint faithfulness of `(U', V')`. -/
  hom_ext : ∀ {a₁ a₂ : A} {f g : a₁ ⟶ a₂},
    U'.map f = U'.map g → V'.map f = V'.map g → f = g

/-- Mac Lane, *Categories for the Working Mathematician*, V.6, Ex. 3:
in a strict pullback square of categories, if `U` strictly creates limits of shape `J` and `V`
preserves limits of shape `J`, then `U'` creates limits of shape `J`. -/
@[instance_reducible]
noncomputable def createsLimitsOfStrictPullback
    {J : Type w} [Category.{w'} J]
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] {K : Type u₄} [Category.{v₄} K]
    {U' : A ⥤ B} {V' : A ⥤ C} {V : B ⥤ K} {U : C ⥤ K}
    (pb : StrictCategoryPullback U' V' V U)
    (hU : StrictCreatesLimitsOfShape J U) [PreservesLimitsOfShape J V] :
    CreatesLimitsOfShape J U' where
  CreatesLimit {D} :=
    have : ReflectsLimitsOfShape J U := hU.reflectsLimitsOfShape
    let α : (D ⋙ U') ⋙ V ≅ (D ⋙ V') ⋙ U :=
      NatIso.ofComponents
        (fun j ↦ eqToIso (Functor.congr_obj pb.comm (D.obj j)))
        (fun {j₁ j₂} g ↦ by
          have hsq := Functor.congr_hom pb.comm (D.map g)
          dsimp at hsq ⊢
          simp [hsq])
    { reflects := fun {c} hc ↦
        ⟨by
          have hcB : IsLimit (U'.mapCone c) := hc
          have hcV : IsLimit (V.mapCone (U'.mapCone c)) := isLimitOfPreserves V hcB
          have hcU : IsLimit (U.mapCone (V'.mapCone c)) := by
            refine (IsLimit.postcomposeHomEquiv α.symm (U.mapCone (V'.mapCone c))).toFun ?_
            refine IsLimit.ofIsoLimit hcV
              (Cone.ext (eqToIso (Functor.congr_obj pb.comm c.pt)) fun j ↦ ?_)
            have hsq := Functor.congr_hom pb.comm (c.π.app j)
            dsimp [Functor.mapCone, α] at hsq ⊢
            simp [hsq]
          have hcC : IsLimit (V'.mapCone c) := isLimitOfReflects U hcU
          refine
            { lift := fun s ↦ pb.mapLift (hcB.lift (U'.mapCone s)) (hcC.lift (V'.mapCone s)) (by
                have hB : ∀ j, hcB.lift (U'.mapCone s) ≫ U'.map (c.π.app j) = U'.map (s.π.app j) :=
                  hcB.fac (U'.mapCone s)
                have hC : ∀ j, hcC.lift (V'.mapCone s) ≫ V'.map (c.π.app j) = V'.map (s.π.app j) :=
                  hcC.fac (V'.mapCone s)
                refine hcU.hom_ext fun j ↦ ?_
                have hsqc := Functor.congr_hom pb.comm (c.π.app j)
                have hsqs := Functor.congr_hom pb.comm (s.π.app j)
                dsimp [Functor.mapCone] at hsqc hsqs ⊢
                have hsub : eqToHom (Functor.congr_obj pb.comm c.pt) ≫
                    U.map (V'.map (c.π.app j)) =
                    V.map (U'.map (c.π.app j)) ≫
                      eqToHom (Functor.congr_obj pb.comm (D.obj j)) := by
                  simp only [hsqc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
                calc
                  (eqToHom (Functor.congr_obj pb.comm s.pt).symm ≫
                      V.map (hcB.lift (U'.mapCone s)) ≫ eqToHom (Functor.congr_obj pb.comm c.pt)) ≫
                      U.map (V'.map (c.π.app j))
                    = eqToHom (Functor.congr_obj pb.comm s.pt).symm ≫
                        V.map (hcB.lift (U'.mapCone s)) ≫
                        (eqToHom (Functor.congr_obj pb.comm c.pt) ≫
                          U.map (V'.map (c.π.app j))) := by
                      simp only [Category.assoc]
                  _ = eqToHom (Functor.congr_obj pb.comm s.pt).symm ≫
                        V.map (hcB.lift (U'.mapCone s)) ≫
                        (V.map (U'.map (c.π.app j)) ≫
                          eqToHom (Functor.congr_obj pb.comm (D.obj j))) := by
                      rw [hsub]
                  _ = eqToHom (Functor.congr_obj pb.comm s.pt).symm ≫
                        V.map (hcB.lift (U'.mapCone s) ≫ U'.map (c.π.app j)) ≫
                        eqToHom (Functor.congr_obj pb.comm (D.obj j)) := by
                      simp only [Functor.map_comp, Category.assoc]
                  _ = eqToHom (Functor.congr_obj pb.comm s.pt).symm ≫
                        V.map (U'.map (s.π.app j)) ≫
                        eqToHom (Functor.congr_obj pb.comm (D.obj j)) := by
                      rw [hB j]
                  _ = U.map (V'.map (s.π.app j)) := by
                      simp only [hsqs, ← Category.assoc, eqToHom_trans, eqToHom_refl,
                        Category.id_comp]
                      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
                  _ = U.map (hcC.lift (V'.mapCone s) ≫ V'.map (c.π.app j)) := by
                      rw [hC j]
                  _ = U.map (hcC.lift (V'.mapCone s)) ≫ U.map (V'.map (c.π.app j)) :=
                      U.map_comp _ _)
              fac := fun s j ↦ pb.hom_ext
                (by
                  dsimp [Functor.mapCone]
                  rw [U'.map_comp, pb.U'_mapLift]
                  exact hcB.fac (U'.mapCone s) j)
                (by
                  dsimp [Functor.mapCone]
                  rw [V'.map_comp, pb.V'_mapLift]
                  exact hcC.fac (V'.mapCone s) j)
              uniq := fun s m hm ↦ pb.hom_ext
                (by
                  rw [pb.U'_mapLift]
                  refine hcB.uniq (U'.mapCone s) (U'.map m) fun j ↦ ?_
                  dsimp [Functor.mapCone]
                  rw [← U'.map_comp]
                  exact congrArg (fun k ↦ U'.map k) (hm j))
                (by
                  rw [pb.V'_mapLift]
                  refine hcC.uniq (V'.mapCone s) (V'.map m) fun j ↦ ?_
                  dsimp [Functor.mapCone]
                  rw [← V'.map_comp]
                  exact congrArg (fun k ↦ V'.map k) (hm j)) }⟩
      lifts := fun cB hcB ↦ by
        let cK : Cone ((D ⋙ V') ⋙ U) :=
          (Cone.postcompose α.hom).obj (V.mapCone cB)
        have hcK : IsLimit cK :=
          (IsLimit.postcomposeHomEquiv α (V.mapCone cB)).invFun (isLimitOfPreserves V hcB)
        let cC : Cone (D ⋙ V') := hU.liftCone cK hcK
        have hcC_map : U.mapCone cC = cK := hU.mapCone_liftCone cK hcK
        have hpt : V.obj cB.pt = U.obj cC.pt :=
          (congrArg Cone.pt hcC_map).symm
        have cone_app : ∀ {c₁ c₂ : Cone ((D ⋙ V') ⋙ U)} (p : c₁ = c₂) (j : J),
            c₁.π.app j = eqToHom (congrArg Cone.pt p) ≫ c₂.π.app j := fun p j ↦ by
          cases p
          simp
        refine
          { liftedCone :=
              { pt := pb.objLift cB.pt cC.pt hpt
                π :=
                  { app := fun j ↦ pb.mapLift
                      (eqToHom (pb.U'_objLift cB.pt cC.pt hpt) ≫ cB.π.app j)
                      (eqToHom (pb.V'_objLift cB.pt cC.pt hpt) ≫ cC.π.app j)
                      (by
                        have hj := cone_app hcC_map j
                        dsimp [cK, α, Functor.mapCone] at hj ⊢
                        simp only [Functor.map_comp, Category.assoc]
                        rw [hj]
                        simp only [eqToHom_map, ← Category.assoc, eqToHom_trans])
                    naturality := fun j₁ j₂ g ↦ pb.hom_ext
                      (by simp [pb.U'_mapLift, ← cB.w g])
                      (by simp [pb.V'_mapLift, ← cC.w g]) } }
            validLift := Cone.ext (eqToIso (pb.U'_objLift cB.pt cC.pt hpt))
              (fun j ↦ by simp [pb.U'_mapLift]) } }

section EndofunctorAlgebraCreation

variable {K : Type u} [Category.{v} K] (F : K ⥤ K)

/-- For any endofunctor `F : K ⥤ K`, `Endofunctor.Algebra.forget F` strictly creates all
limits of any shape `J`. -/
noncomputable def algebraForgetStrictCreatesLimitsOfShape (J : Type w) [Category.{w'} J] :
    StrictCreatesLimitsOfShape J (Endofunctor.Algebra.forget F) where
  reflectsLimitsOfShape :=
    { reflectsLimit := fun {D} ↦
        { reflects := fun {c} hc ↦
            ⟨{ lift := fun s ↦
                { f := hc.lift ((Endofunctor.Algebra.forget F).mapCone s)
                  h := hc.hom_ext fun j ↦ by
                    let l : s.pt.a ⟶ c.pt.a :=
                      hc.lift ((Endofunctor.Algebra.forget F).mapCone s)
                    have hfac : l ≫ (c.π.app j).f = (s.π.app j).f :=
                      hc.fac ((Endofunctor.Algebra.forget F).mapCone s) j
                    have hc_h : F.map (c.π.app j).f ≫ (D.obj j).str =
                        c.pt.str ≫ (c.π.app j).f := (c.π.app j).h
                    have hs_h : F.map (s.π.app j).f ≫ (D.obj j).str =
                        s.pt.str ≫ (s.π.app j).f := (s.π.app j).h
                    change (F.map l ≫ c.pt.str) ≫ (c.π.app j).f =
                      (s.pt.str ≫ l) ≫ (c.π.app j).f
                    rw [Category.assoc, ← hc_h, ← F.map_comp_assoc, hfac, hs_h,
                      Category.assoc, hfac] }
               fac := fun s j ↦ Endofunctor.Algebra.ext (hc.fac _ j)
               uniq := fun s m hm ↦ Endofunctor.Algebra.ext
                 (hc.uniq ((Endofunctor.Algebra.forget F).mapCone s) m.f
                   (fun j ↦ congrArg Endofunctor.Algebra.Hom.f (hm j))) }⟩ } }
  liftCone {D} c hc :=
    let πj (j : J) : c.pt ⟶ (D.obj j).a := c.π.app j
    let strj (j : J) : F.obj (D.obj j).a ⟶ (Endofunctor.Algebra.forget F).obj (D.obj j) :=
      (D.obj j).str
    have dh (j₁ j₂ : J) (g : j₁ ⟶ j₂) :
        F.map (D.map g).f ≫ strj j₂ =
          (D.obj j₁).str ≫ (Endofunctor.Algebra.forget F).map (D.map g) :=
      (D.map g).h
    let strCone : Cone (D ⋙ Endofunctor.Algebra.forget F) :=
      { pt := F.obj c.pt
        π :=
          { app := fun j ↦ F.map (πj j) ≫ strj j
            naturality := fun j₁ j₂ g ↦ by
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
                Functor.comp_map]
              have hw : πj j₁ ≫ (D.map g).f = πj j₂ := c.w g
              rw [Category.id_comp, ← hw, F.map_comp, Category.assoc, dh j₁ j₂ g,
                Category.assoc]
              rfl } }
    let str : F.obj c.pt ⟶ c.pt := hc.lift strCone
    have hstr (j : J) : str ≫ πj j = F.map (πj j) ≫ (D.obj j).str :=
      hc.fac strCone j
    { pt := { a := c.pt, str := str }
      π :=
        { app := fun j ↦ { f := πj j, h := (hstr j).symm }
          naturality := fun j₁ j₂ g ↦ Endofunctor.Algebra.ext (by
            have hw : πj j₁ ≫ (D.map g).f = πj j₂ := c.w g
            exact (Category.id_comp _).trans hw.symm) } }
  mapCone_liftCone _ _ := rfl
  isLimit_liftCone {D} c hc :=
    let πj (j : J) : c.pt ⟶ (D.obj j).a := c.π.app j
    let strj (j : J) : F.obj (D.obj j).a ⟶ (Endofunctor.Algebra.forget F).obj (D.obj j) :=
      (D.obj j).str
    have dh (j₁ j₂ : J) (g : j₁ ⟶ j₂) :
        F.map (D.map g).f ≫ strj j₂ =
          (D.obj j₁).str ≫ (Endofunctor.Algebra.forget F).map (D.map g) :=
      (D.map g).h
    let strCone : Cone (D ⋙ Endofunctor.Algebra.forget F) :=
      { pt := F.obj c.pt
        π :=
          { app := fun j ↦ F.map (πj j) ≫ strj j
            naturality := fun j₁ j₂ g ↦ by
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
                Functor.comp_map]
              have hw : πj j₁ ≫ (D.map g).f = πj j₂ := c.w g
              rw [Category.id_comp, ← hw, F.map_comp, Category.assoc, dh j₁ j₂ g,
                Category.assoc]
              rfl } }
    let str : F.obj c.pt ⟶ c.pt := hc.lift strCone
    have hstr (j : J) : str ≫ πj j = F.map (πj j) ≫ (D.obj j).str :=
      hc.fac strCone j
    { lift := fun s ↦
        let l : s.pt.a ⟶ c.pt := hc.lift ((Endofunctor.Algebra.forget F).mapCone s)
        have hfac (j : J) : l ≫ πj j = (s.π.app j).f :=
          hc.fac ((Endofunctor.Algebra.forget F).mapCone s) j
        have hs_h (j : J) : F.map (s.π.app j).f ≫ (D.obj j).str =
            s.pt.str ≫ (s.π.app j).f := (s.π.app j).h
        { f := l
          h := hc.hom_ext fun j ↦ by
            have hstr' : hc.lift strCone ≫ πj j = F.map (πj j) ≫ (D.obj j).str :=
              hstr j
            change (F.map l ≫ hc.lift strCone) ≫ πj j = (s.pt.str ≫ l) ≫ πj j
            rw [Category.assoc, hstr', ← F.map_comp_assoc, hfac j, hs_h j,
              Category.assoc, hfac j] }
      fac := fun s j ↦ Endofunctor.Algebra.ext (hc.fac _ j)
      uniq := fun s m hm ↦ Endofunctor.Algebra.ext
        (hc.uniq ((Endofunctor.Algebra.forget F).mapCone s) m.f
          (fun j ↦ congrArg Endofunctor.Algebra.Hom.f (hm j))) }

/-- `Endofunctor.Algebra.forget F` creates limits of any shape `J`. -/
noncomputable scoped instance instCreatesLimitsOfShapeAlgebraForget (J : Type w) [Category.{w'} J] :
    CreatesLimitsOfShape J (Endofunctor.Algebra.forget F) where
  CreatesLimit :=
    let h := algebraForgetStrictCreatesLimitsOfShape F J
    createsLimitOfReflectsIso fun c hc ↦
      { liftedCone := h.liftCone c hc
        validLift := eqToIso (h.mapCone_liftCone c hc)
        makesLimit := h.isLimit_liftCone c hc }

/-- If `F : K ⥤ K` preserves colimits of shape `J`, then `Endofunctor.Algebra.forget F`
creates colimits of shape `J`. -/
noncomputable scoped instance instCreatesColimitsOfShapeAlgebraForget
    (J : Type w) [Category.{w'} J] [PreservesColimitsOfShape J F] :
    CreatesColimitsOfShape J (Endofunctor.Algebra.forget F) where
  CreatesColimit {D} :=
    createsColimitOfReflectsIso fun c hc ↦
      let strCocone : Cocone ((D ⋙ Endofunctor.Algebra.forget F) ⋙ F) :=
        { pt := c.pt
          ι :=
            { app := fun j ↦ (D.obj j).str ≫ c.ι.app j
              naturality := fun j₁ j₂ g ↦ by
                have hw : (D.map g).f ≫ c.ι.app j₂ = c.ι.app j₁ := c.w g
                exact ((D.map g).h_assoc (c.ι.app j₂)).trans
                  ((congrArg ((D.obj j₁).str ≫ ·) hw).trans (Category.comp_id _).symm) } }
      let str : F.obj c.pt ⟶ c.pt := (isColimitOfPreserves F hc).desc strCocone
      have hstr (j : J) : F.map (c.ι.app j) ≫ str = (D.obj j).str ≫ c.ι.app j :=
        (isColimitOfPreserves F hc).fac strCocone j
      let lc : Cocone D :=
        { pt := { a := c.pt, str := str }
          ι :=
            { app := fun j ↦ { f := c.ι.app j, h := hstr j }
              naturality := fun j₁ j₂ g ↦ Endofunctor.Algebra.ext (by
                have hw : (D.map g).f ≫ c.ι.app j₂ = c.ι.app j₁ := c.w g
                exact hw.trans (Category.comp_id _).symm) } }
      { liftedCocone := lc
        validLift := Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _
        makesColimit :=
          { desc := fun s ↦
              let d : c.pt ⟶ s.pt.a := hc.desc ((Endofunctor.Algebra.forget F).mapCocone s)
              have hfac (j : J) : c.ι.app j ≫ d = (s.ι.app j).f :=
                hc.fac ((Endofunctor.Algebra.forget F).mapCocone s) j
              { f := d
                h := (isColimitOfPreserves F hc).hom_ext fun j ↦
                  (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ s.pt.str) ((F.map_comp _ _).symm.trans
                      (congrArg F.map (hfac j)))).trans
                      ((s.ι.app j).h.trans
                        ((congrArg ((D.obj j).str ≫ ·) (hfac j).symm).trans
                          ((Category.assoc _ _ _).symm.trans
                            ((congrArg (· ≫ d) (hstr j).symm).trans (Category.assoc _ _ _)))))) }
            fac := fun s j ↦ Endofunctor.Algebra.ext (hc.fac _ j)
            uniq := fun s m hm ↦ Endofunctor.Algebra.ext
              (hc.uniq ((Endofunctor.Algebra.forget F).mapCocone s) m.f
                (fun j ↦ congrArg Endofunctor.Algebra.Hom.f (hm j))) } }

end EndofunctorAlgebraCreation

end PullbackStabilityAndCreation

end Papers.arxiv_2303_03867
