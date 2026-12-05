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

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Papers.arxiv_2303_03867.PullbackAndLimits
public import Papers.arxiv_2303_03867.PullbackCreation

/-!
# Colimits and Connected Limits for $F$-Automata

Formalization of the colimit and connected-limit parts of Theorem 3.6 of Guido Boccali, Andrea
Laretto, Fosco Loregian, and Stefano Luneia, *Completeness for categories of generalized automata*
(`arXiv:2303.03867`, `DOI:10.4230/LIPIcs.CALCO.2023.20`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

We establish:
- Strict pullback witnesses for `FMealyMachine F O` and `FMooreMachine F O`.
- Creation and existence of all connected limits (including equalizers) in `FMealyMachine F O`
  and `FMooreMachine F O` via pullback stability of strict limit creation.
- Creation of colimits of shape `J` by `FMealyMachine.forget F O` and `FMooreMachine.forget F O`
  whenever `F` preserves colimits of shape `J`, and existence of all colimits when `F` is a
  left adjoint.

## Main declarations

- `Papers.arxiv_2303_03867.FMealyMachine.strictCategoryPullback`,
  `Papers.arxiv_2303_03867.FMooreMachine.strictCategoryPullback`: strict pullback witnesses
  for `F`-Mealy and `F`-Moore machines.
- `Papers.arxiv_2303_03867.FMealyMachine.instCreatesLimitsOfShapeForgetOfIsConnected`,
  `Papers.arxiv_2303_03867.FMooreMachine.instCreatesLimitsOfShapeForgetOfIsConnected`,
  `Papers.arxiv_2303_03867.FMealyMachine.hasEqualizers`,
  `Papers.arxiv_2303_03867.FMooreMachine.hasEqualizers`: creation and existence of connected
  limits (and in particular equalizers).
- `Papers.arxiv_2303_03867.FMealyMachine.instCreatesColimitsOfShapeForget`,
  `Papers.arxiv_2303_03867.FMooreMachine.instCreatesColimitsOfShapeForget`,
  `Papers.arxiv_2303_03867.FMealyMachine.hasColimitsOfSize_of_isLeftAdjoint`,
  `Papers.arxiv_2303_03867.FMooreMachine.hasColimitsOfSize_of_isLeftAdjoint`: creation and
  existence of colimits when `F` preserves colimits (in particular when `F ⊣ R`).

## Source correspondence

- `\label{limcolim}`, `\label{proof_of_limcolim}` (connected limits and colimits):
  `FMealyMachine.strictCategoryPullback`,
  `FMealyMachine.instCreatesLimitsOfShapeToCostructuredArrowOfIsConnected`,
  `FMealyMachine.instCreatesLimitsOfShapeForgetOfIsConnected`,
  `FMealyMachine.hasLimitsOfShape_of_isConnected`, `FMealyMachine.hasEqualizers`,
  `FMealyMachine.instCreatesColimitsOfShapeForget`,
  `FMealyMachine.hasColimitsOfShape_of_isLeftAdjoint`,
  `FMealyMachine.hasColimitsOfSize_of_isLeftAdjoint`,
  `FMooreMachine.strictCategoryPullback`,
  `FMooreMachine.instCreatesLimitsOfShapeToOverOfIsConnected`,
  `FMooreMachine.instCreatesLimitsOfShapeForgetOfIsConnected`,
  `FMooreMachine.hasLimitsOfShape_of_isConnected`, `FMooreMachine.hasEqualizers`,
  `FMooreMachine.instCreatesColimitsOfShapeForget`,
  `FMooreMachine.hasColimitsOfShape_of_isLeftAdjoint`,
  `FMooreMachine.hasColimitsOfSize_of_isLeftAdjoint`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03867

open CategoryTheory CategoryTheory.Limits

universe w' w v u

section MachineColimitsAndConnectedLimits

variable {K : Type u} [Category.{v} K] (F : K ⥤ K) (O : K)

namespace FMealyMachine

/-- Strict pullback witness for `FMealyMachine F O`. -/
def strictCategoryPullback :
    StrictCategoryPullback (toCostructuredArrow F O) (toAlgebra F O)
      (CostructuredArrow.proj F O) (Endofunctor.Algebra.forget F) where
  comm := rfl
  objLift b c h :=
    { carrier := c.a
      next := c.str
      out := F.map (eqToHom h.symm) ≫ b.hom }
  U'_objLift _ _ h := CostructuredArrow.obj_ext _ _ h.symm rfl
  V'_objLift _ _ _ := rfl
  mapLift fB fC h :=
    { hom := fC.f
      next_comm := fC.h
      out_comm := by
        have hfB : 𝟙 _ ≫ fB.left ≫ 𝟙 _ = fC.f := h
        rw [Category.id_comp, Category.comp_id] at hfB
        rw [← hfB]
        exact CostructuredArrow.w fB }
  U'_mapLift fB fC h := by
    apply CostructuredArrow.ext
    have hfB : 𝟙 _ ≫ fB.left ≫ 𝟙 _ = fC.f := h
    rw [Category.id_comp, Category.comp_id] at hfB
    exact hfB.symm
  V'_mapLift _ _ _ := rfl
  hom_ext _ hV := hom_ext (congrArg Endofunctor.Algebra.Hom.f hV)

/-- When `[IsConnected J]`, `toCostructuredArrow F O` creates limits of shape `J` by pullback
stability (`createsLimitsOfStrictPullback`). -/
noncomputable instance instCreatesLimitsOfShapeToCostructuredArrowOfIsConnected
    (J : Type w) [Category.{w'} J] [IsConnected J] :
    CreatesLimitsOfShape J (toCostructuredArrow F O) :=
  createsLimitsOfStrictPullback (strictCategoryPullback F O)
    (algebraForgetStrictCreatesLimitsOfShape F J)

/-- When `[IsConnected J]`, the forgetful functor `FMealyMachine.forget F O` creates limits
of shape `J`. -/
noncomputable instance instCreatesLimitsOfShapeForgetOfIsConnected
    (J : Type w) [Category.{w'} J] [IsConnected J] :
    CreatesLimitsOfShape J (forget F O) :=
  compCreatesLimitsOfShape (toCostructuredArrow F O) (CostructuredArrow.proj F O)

/-- Theorem 3.6 (`\label{limcolim}`, connected limits): `FMealyMachine F O` admits all
connected limits of shape `J` that `K` admits. -/
theorem hasLimitsOfShape_of_isConnected (J : Type w) [Category.{w'} J] [IsConnected J]
    [HasLimitsOfShape J K] : HasLimitsOfShape J (FMealyMachine F O) where
  has_limit D := hasLimit_of_created D (forget F O)

/-- Theorem 3.6 (`\label{limcolim}`, equalizers): `FMealyMachine F O` admits equalizers
whenever `K` admits equalizers, since `WalkingParallelPair` is connected. -/
theorem hasEqualizers [HasEqualizers K] : HasEqualizers (FMealyMachine F O) :=
  hasLimitsOfShape_of_isConnected F O WalkingParallelPair

/-- Whenever `F` preserves colimits of shape `J`, the forgetful functor `FMealyMachine.forget F O`
creates colimits of shape `J`. -/
noncomputable instance instCreatesColimitsOfShapeForget
    (J : Type w) [Category.{w'} J] [PreservesColimitsOfShape J F] :
    CreatesColimitsOfShape J (forget F O) where
  CreatesColimit {D} :=
    createsColimitOfReflectsIso fun c hc ↦
      let nextCocone : Cocone ((D ⋙ forget F O) ⋙ F) :=
        { pt := c.pt
          ι :=
            { app := fun j ↦ (D.obj j).next ≫ c.ι.app j
              naturality := fun j₁ j₂ g ↦ by
                have hw : (D.map g).hom ≫ c.ι.app j₂ = c.ι.app j₁ := c.w g
                exact ((D.map g).next_comm_assoc (c.ι.app j₂)).trans
                  ((congrArg ((D.obj j₁).next ≫ ·) hw).trans (Category.comp_id _).symm) } }
      let outCocone : Cocone ((D ⋙ forget F O) ⋙ F) :=
        { pt := O
          ι :=
            { app := fun j ↦ (D.obj j).out
              naturality := fun j₁ j₂ g ↦
                ((D.map g).out_comm).trans (Category.comp_id _).symm } }
      let nextStr : F.obj c.pt ⟶ c.pt := (isColimitOfPreserves F hc).desc nextCocone
      let outStr : F.obj c.pt ⟶ O := (isColimitOfPreserves F hc).desc outCocone
      have hnext (j : J) : F.map (c.ι.app j) ≫ nextStr = (D.obj j).next ≫ c.ι.app j :=
        (isColimitOfPreserves F hc).fac nextCocone j
      have hout (j : J) : F.map (c.ι.app j) ≫ outStr = (D.obj j).out :=
        (isColimitOfPreserves F hc).fac outCocone j
      let lc : Cocone D :=
        { pt := { carrier := c.pt, next := nextStr, out := outStr }
          ι :=
            { app := fun j ↦
                { hom := c.ι.app j
                  next_comm := hnext j
                  out_comm := hout j }
              naturality := fun j₁ j₂ g ↦ hom_ext (by
                have hw : (D.map g).hom ≫ c.ι.app j₂ = c.ι.app j₁ := c.w g
                exact hw.trans (Category.comp_id _).symm) } }
      { liftedCocone := lc
        validLift := Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _
        makesColimit :=
          { desc := fun s ↦
              let d : c.pt ⟶ s.pt.carrier := hc.desc ((forget F O).mapCocone s)
              have hfac (j : J) : c.ι.app j ≫ d = (s.ι.app j).hom :=
                hc.fac ((forget F O).mapCocone s) j
              { hom := d
                next_comm := (isColimitOfPreserves F hc).hom_ext fun j ↦
                  (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ s.pt.next) ((F.map_comp _ _).symm.trans
                      (congrArg F.map (hfac j)))).trans
                      ((s.ι.app j).next_comm.trans
                        ((congrArg ((D.obj j).next ≫ ·) (hfac j).symm).trans
                          ((Category.assoc _ _ _).symm.trans
                            ((congrArg (· ≫ d) (hnext j).symm).trans (Category.assoc _ _ _))))))
                out_comm := (isColimitOfPreserves F hc).hom_ext fun j ↦
                  (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ s.pt.out) ((F.map_comp _ _).symm.trans
                      (congrArg F.map (hfac j)))).trans
                      ((s.ι.app j).out_comm.trans (hout j).symm)) }
            fac := fun s j ↦ hom_ext (hc.fac _ j)
            uniq := fun s m hm ↦ hom_ext
              (hc.uniq ((forget F O).mapCocone s) m.hom
                (fun j ↦ congrArg Hom.hom (hm j))) } }

/-- Theorem 3.6 (`\label{limcolim}`, colimits): if `F` is a left adjoint (`F.IsLeftAdjoint`)
and `K` admits colimits of shape `J`, then `FMealyMachine F O` admits colimits of shape `J`. -/
theorem hasColimitsOfShape_of_isLeftAdjoint (J : Type w) [Category.{w'} J]
    [F.IsLeftAdjoint] [HasColimitsOfShape J K] : HasColimitsOfShape J (FMealyMachine F O) where
  has_colimit D := hasColimit_of_created D (forget F O)

/-- Theorem 3.6 (`\label{limcolim}`, colimits): if `F` is a left adjoint (`F.IsLeftAdjoint`)
and `K` admits colimits of size `(w', w)`, then `FMealyMachine F O` admits colimits of size
`(w', w)`. -/
theorem hasColimitsOfSize_of_isLeftAdjoint [F.IsLeftAdjoint] [HasColimitsOfSize.{w', w} K] :
    HasColimitsOfSize.{w', w} (FMealyMachine F O) where
  has_colimits_of_shape J _ := hasColimitsOfShape_of_isLeftAdjoint F O J

end FMealyMachine

namespace FMooreMachine

/-- Strict pullback witness for `FMooreMachine F O`. -/
def strictCategoryPullback :
    StrictCategoryPullback (toOver F O) (toAlgebra F O)
      (Over.forget O) (Endofunctor.Algebra.forget F) where
  comm := rfl
  objLift b c h :=
    { carrier := c.a
      next := c.str
      out := eqToHom h.symm ≫ b.hom }
  U'_objLift _ _ h := CostructuredArrow.obj_ext _ _ h.symm rfl
  V'_objLift _ _ _ := rfl
  mapLift fB fC h :=
    { hom := fC.f
      next_comm := fC.h
      out_comm := by
        have hfB : 𝟙 _ ≫ fB.left ≫ 𝟙 _ = fC.f := h
        rw [Category.id_comp, Category.comp_id] at hfB
        rw [← hfB]
        exact Over.w fB }
  U'_mapLift fB fC h := by
    apply Over.OverMorphism.ext
    have hfB : 𝟙 _ ≫ fB.left ≫ 𝟙 _ = fC.f := h
    rw [Category.id_comp, Category.comp_id] at hfB
    exact hfB.symm
  V'_mapLift _ _ _ := rfl
  hom_ext _ hV := hom_ext (congrArg Endofunctor.Algebra.Hom.f hV)

/-- When `[IsConnected J]`, `toOver F O` creates limits of shape `J` by pullback stability
(`createsLimitsOfStrictPullback`). -/
noncomputable instance instCreatesLimitsOfShapeToOverOfIsConnected
    (J : Type w) [Category.{w'} J] [IsConnected J] :
    CreatesLimitsOfShape J (toOver F O) :=
  createsLimitsOfStrictPullback (strictCategoryPullback F O)
    (algebraForgetStrictCreatesLimitsOfShape F J)

/-- When `[IsConnected J]`, the forgetful functor `FMooreMachine.forget F O` creates limits
of shape `J`. -/
noncomputable instance instCreatesLimitsOfShapeForgetOfIsConnected
    (J : Type w) [Category.{w'} J] [IsConnected J] :
    CreatesLimitsOfShape J (forget F O) :=
  compCreatesLimitsOfShape (toOver F O) (Over.forget O)

/-- Theorem 3.6 (`\label{limcolim}`, connected limits): `FMooreMachine F O` admits all
connected limits of shape `J` that `K` admits. -/
theorem hasLimitsOfShape_of_isConnected (J : Type w) [Category.{w'} J] [IsConnected J]
    [HasLimitsOfShape J K] : HasLimitsOfShape J (FMooreMachine F O) where
  has_limit D := hasLimit_of_created D (forget F O)

/-- Theorem 3.6 (`\label{limcolim}`, equalizers): `FMooreMachine F O` admits equalizers
whenever `K` admits equalizers, since `WalkingParallelPair` is connected. -/
theorem hasEqualizers [HasEqualizers K] : HasEqualizers (FMooreMachine F O) :=
  hasLimitsOfShape_of_isConnected F O WalkingParallelPair

/-- Whenever `F` preserves colimits of shape `J`, the forgetful functor `FMooreMachine.forget F O`
creates colimits of shape `J`. -/
noncomputable instance instCreatesColimitsOfShapeForget
    (J : Type w) [Category.{w'} J] [PreservesColimitsOfShape J F] :
    CreatesColimitsOfShape J (forget F O) where
  CreatesColimit {D} :=
    createsColimitOfReflectsIso fun c hc ↦
      let nextCocone : Cocone ((D ⋙ forget F O) ⋙ F) :=
        { pt := c.pt
          ι :=
            { app := fun j ↦ (D.obj j).next ≫ c.ι.app j
              naturality := fun j₁ j₂ g ↦ by
                have hw : (D.map g).hom ≫ c.ι.app j₂ = c.ι.app j₁ := c.w g
                exact ((D.map g).next_comm_assoc (c.ι.app j₂)).trans
                  ((congrArg ((D.obj j₁).next ≫ ·) hw).trans (Category.comp_id _).symm) } }
      let outCocone : Cocone (D ⋙ forget F O) :=
        { pt := O
          ι :=
            { app := fun j ↦ (D.obj j).out
              naturality := fun j₁ j₂ g ↦
                ((D.map g).out_comm).trans (Category.comp_id _).symm } }
      let nextStr : F.obj c.pt ⟶ c.pt := (isColimitOfPreserves F hc).desc nextCocone
      let outStr : c.pt ⟶ O := hc.desc outCocone
      have hnext (j : J) : F.map (c.ι.app j) ≫ nextStr = (D.obj j).next ≫ c.ι.app j :=
        (isColimitOfPreserves F hc).fac nextCocone j
      have hout (j : J) : c.ι.app j ≫ outStr = (D.obj j).out :=
        hc.fac outCocone j
      let lc : Cocone D :=
        { pt := { carrier := c.pt, next := nextStr, out := outStr }
          ι :=
            { app := fun j ↦
                { hom := c.ι.app j
                  next_comm := hnext j
                  out_comm := hout j }
              naturality := fun j₁ j₂ g ↦ hom_ext (by
                have hw : (D.map g).hom ≫ c.ι.app j₂ = c.ι.app j₁ := c.w g
                exact hw.trans (Category.comp_id _).symm) } }
      { liftedCocone := lc
        validLift := Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _
        makesColimit :=
          { desc := fun s ↦
              let d : c.pt ⟶ s.pt.carrier := hc.desc ((forget F O).mapCocone s)
              have hfac (j : J) : c.ι.app j ≫ d = (s.ι.app j).hom :=
                hc.fac ((forget F O).mapCocone s) j
              { hom := d
                next_comm := (isColimitOfPreserves F hc).hom_ext fun j ↦
                  (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ s.pt.next) ((F.map_comp _ _).symm.trans
                      (congrArg F.map (hfac j)))).trans
                      ((s.ι.app j).next_comm.trans
                        ((congrArg ((D.obj j).next ≫ ·) (hfac j).symm).trans
                          ((Category.assoc _ _ _).symm.trans
                            ((congrArg (· ≫ d) (hnext j).symm).trans (Category.assoc _ _ _))))))
                out_comm := hc.hom_ext fun j ↦
                  (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ s.pt.out) (hfac j)).trans
                      ((s.ι.app j).out_comm.trans (hout j).symm)) }
            fac := fun s j ↦ hom_ext (hc.fac _ j)
            uniq := fun s m hm ↦ hom_ext
              (hc.uniq ((forget F O).mapCocone s) m.hom
                (fun j ↦ congrArg Hom.hom (hm j))) } }

/-- Theorem 3.6 (`\label{limcolim}`, colimits): if `F` is a left adjoint (`F.IsLeftAdjoint`)
and `K` admits colimits of shape `J`, then `FMooreMachine F O` admits colimits of shape `J`. -/
theorem hasColimitsOfShape_of_isLeftAdjoint (J : Type w) [Category.{w'} J]
    [F.IsLeftAdjoint] [HasColimitsOfShape J K] : HasColimitsOfShape J (FMooreMachine F O) where
  has_colimit D := hasColimit_of_created D (forget F O)

/-- Theorem 3.6 (`\label{limcolim}`, colimits): if `F` is a left adjoint (`F.IsLeftAdjoint`)
and `K` admits colimits of size `(w', w)`, then `FMooreMachine F O` admits colimits of size
`(w', w)`. -/
theorem hasColimitsOfSize_of_isLeftAdjoint [F.IsLeftAdjoint] [HasColimitsOfSize.{w', w} K] :
    HasColimitsOfSize.{w', w} (FMooreMachine F O) where
  has_colimits_of_shape J _ := hasColimitsOfShape_of_isLeftAdjoint F O J

end FMooreMachine

end MachineColimitsAndConnectedLimits

end Papers.arxiv_2303_03867
