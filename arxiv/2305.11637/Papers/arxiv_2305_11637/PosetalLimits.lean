module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Sarti, Jamie Vicary, "Posetal
   Diagrams for Logically-Structured Semistrict Higher Categories", arXiv:2305.11637,
   https://arxiv.org/abs/2305.11637, DOI: https://doi.org/10.4204/EPTCS.397.15. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11637.LimitProcedure
public import Papers.arxiv_2305_11637.PosetalDiagram
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Limits of Posetal Diagrams

This module formalizes Section 3.2 of Chiara Sarti and Jamie Vicary, *"Posetal Diagrams for
Logically-Structured Semistrict Higher Categories"* (`arXiv:2305.11637v4`): continuity of the
inclusion `FinBddDistLat ⥤ FinPartOrd` (`lemma:dlatposcont`), pointwise limits of pullback squares
and the equalizer diagram chase (`figequaliserofpullbacksquares`), closure of `PosetalDiagram C`
under equalizers (`prop:posdiagsubcateqclosed`) and finite products (`prop:posdiagsubcatprodclosed`)
taken in `LabelledInterval C`, finite completeness of `PosetalDiagram C` (`cor:mainresult`), and
joint non-vacuity checks on non-trivial posetal diagrams. All proofs use only the standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2305_11637.forget₂_finBddDistLat_preservesLimitsOfSize`,
  `Papers.arxiv_2305_11637.forget₂_finBddDistLat_preservesFiniteLimits`: preservation of limits
  by `forget₂ FinBddDistLat FinPartOrd` (`lemma:dlatposcont`).
- `Papers.arxiv_2305_11637.isPullback_of_isLimit`,
  `Papers.arxiv_2305_11637.isPullback_of_fork_isLimit`: pointwise limits (and equalizers,
  `figequaliserofpullbacksquares`) of pullback squares are pullback squares.
- `Papers.arxiv_2305_11637.isLocalFunctor_of_isPointwiseLimit`,
  `Papers.arxiv_2305_11637.posetalLimitConeFrom`,
  `Papers.arxiv_2305_11637.isLimit_posetalLimitConeFrom`: lifting Construction `constr:limit`
  cones to `PosetalDiagram C`.
- `Papers.arxiv_2305_11637.hasEqualizers_posetalDiagram`,
  `Papers.arxiv_2305_11637.preservesEqualizers_posetalToLabelled`,
  `Papers.arxiv_2305_11637.posetalEqualizer_closed_in_labelledInterval`: closure under equalizers
  (`prop:posdiagsubcateqclosed`).
- `Papers.arxiv_2305_11637.prodPosetalDiagram`,
  `Papers.arxiv_2305_11637.terminalPosetalDiagram`,
  `Papers.arxiv_2305_11637.hasFiniteProducts_posetalDiagram`,
  `Papers.arxiv_2305_11637.preservesFiniteProducts_posetalToLabelled`: closure under finite
  products via `Interval.prodOrderIso` and `(1, Δ_1)` (`prop:posdiagsubcatprodclosed`).
- `Papers.arxiv_2305_11637.hasFiniteLimits_posetalDiagram`,
  `Papers.arxiv_2305_11637.preservesFiniteLimits_posetalToLabelled`,
  `Papers.arxiv_2305_11637.hasLimitsOfShape_posetalDiagram`: finite completeness of
  `PosetalDiagram C` and continuity of `posetalToLabelled C` (`cor:mainresult`).
- `Papers.arxiv_2305_11637.exDiamondPosetalDiagram`,
  `Papers.arxiv_2305_11637.exDiamond_nonvacuity_finiteLimits`: joint non-vacuity check on
  `DiamondPoset` in `Type`.

## Source correspondence (`posetal.tex`, `arXiv:2305.11637v4`)

- `lemma:dlatposcont` (`posetal.tex:823-843`):
  `forget₂_finBddDistLat_preservesLimitsOfSize`,
  `forget₂_finBddDistLat_preservesFiniteLimits`
- `figequaliserofpullbacksquares` (`posetal.tex:240-276`, `863`):
  `isPullback_of_fork_isLimit`, `isPullback_of_isLimit`
- `prop:posdiagsubcateqclosed` (`posetal.tex:845-864`):
  `hasEqualizers_posetalDiagram`, `preservesEqualizers_posetalToLabelled`,
  `posetalEqualizer_closed_in_labelledInterval`
- `prop:posdiagsubcatprodclosed` (`posetal.tex:866-879`):
  `prodPosetalDiagram`, `terminalPosetalDiagram`, `hasFiniteProducts_posetalDiagram`,
  `preservesFiniteProducts_posetalToLabelled`
- `cor:mainresult` (`posetal.tex:881-888`):
  `hasLimitsOfShape_posetalDiagram`, `hasFiniteLimits_posetalDiagram`,
  `preservesFiniteLimits_posetalToLabelled`
-/

public section

namespace Papers.arxiv_2305_11637

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v' u'

section ForgetfulContinuity

/-- The inclusion `forget₂ FinBddDistLat.{w} FinPartOrd.{w}` preserves limits of any size
(`lemma:dlatposcont`, proved in `PaperLib.Order.Lattice.FiniteBirkhoffDuality` via Birkhoff
duality). -/
theorem forget₂_finBddDistLat_preservesLimitsOfSize.{w₁, w₂} :
    PreservesLimitsOfSize.{w₁, w₂} (forget₂ FinBddDistLat.{w} FinPartOrd.{w}) :=
  Order.preservesLimitsOfSize_forget₂_finBddDistLat_finPartOrd.{w, w₁, w₂}

/-- The subcategory inclusion `forget₂ FinBddDistLat.{w} FinPartOrd.{w}` preserves all finite
limits (`lemma:dlatposcont`). -/
theorem forget₂_finBddDistLat_preservesFiniteLimits :
    PreservesFiniteLimits (forget₂ FinBddDistLat.{w} FinPartOrd.{w}) :=
  Order.preservesFiniteLimits_forget₂_finBddDistLat_finPartOrd

end ForgetfulContinuity

section PullbacksOfLimits

/-- In any category `C`, the `J`-limit of a diagram of pullback squares is a pullback square. -/
theorem isPullback_of_isLimit {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C]
    {D_d D_a D_c D_b : J ⥤ C}
    (Fst : D_d ⟶ D_a) (Snd : D_d ⟶ D_c) (F : D_a ⟶ D_b) (G : D_c ⟶ D_b)
    (hpb : ∀ j : J, IsPullback (Fst.app j) (Snd.app j) (F.app j) (G.app j))
    {c_d : Cone D_d} (hd : IsLimit c_d)
    {c_a : Cone D_a} (ha : IsLimit c_a)
    {c_c : Cone D_c} (hc : IsLimit c_c)
    {c_b : Cone D_b} (hb : IsLimit c_b)
    {fst : c_d.pt ⟶ c_a.pt} {snd : c_d.pt ⟶ c_c.pt}
    {f : c_a.pt ⟶ c_b.pt} {g : c_c.pt ⟶ c_b.pt}
    (hfst : ∀ j : J, fst ≫ c_a.π.app j = c_d.π.app j ≫ Fst.app j)
    (hsnd : ∀ j : J, snd ≫ c_c.π.app j = c_d.π.app j ≫ Snd.app j)
    (hf : ∀ j : J, f ≫ c_b.π.app j = c_a.π.app j ≫ F.app j)
    (hg : ∀ j : J, g ≫ c_b.π.app j = c_c.π.app j ≫ G.app j) :
    IsPullback fst snd f g := by
  refine IsPullback.mk' ?_ ?_ ?_
  · refine hb.hom_ext fun j ↦ ?_
    rw [Category.assoc, hf j, ← Category.assoc, hfst j, Category.assoc, (hpb j).w,
      ← Category.assoc, ← hsnd j, Category.assoc, ← hg j, Category.assoc]
  · intro T φ φ' h₁ h₂
    refine hd.hom_ext fun j ↦ (hpb j).hom_ext ?_ ?_
    · rw [Category.assoc, ← hfst j, ← Category.assoc, h₁, Category.assoc, hfst j, Category.assoc]
    · rw [Category.assoc, ← hsnd j, ← Category.assoc, h₂, Category.assoc, hsnd j, Category.assoc]
  · intro T a b hcomm
    have hcomp : ∀ j : J,
        (a ≫ c_a.π.app j) ≫ F.app j = (b ≫ c_c.π.app j) ≫ G.app j := fun j ↦ by
      rw [Category.assoc, ← hf j, ← Category.assoc, hcomm, Category.assoc, hg j, Category.assoc]
    let k : ∀ j : J, T ⟶ D_d.obj j := fun j ↦
      (hpb j).lift (a ≫ c_a.π.app j) (b ≫ c_c.π.app j) (hcomp j)
    let coneK : Cone D_d :=
      { pt := T
        π :=
          { app := k
            naturality := fun {j j'} u ↦ by
              dsimp only [CategoryTheory.Functor.const_obj_obj,
                CategoryTheory.Functor.const_obj_map]
              rw [Category.id_comp]
              refine (hpb j').hom_ext ?_ ?_
              · rw [Category.assoc, Fst.naturality u, ← Category.assoc,
                  (hpb j).lift_fst, Category.assoc, c_a.w u, (hpb j').lift_fst]
              · rw [Category.assoc, Snd.naturality u, ← Category.assoc,
                  (hpb j).lift_snd, Category.assoc, c_c.w u, (hpb j').lift_snd] } }
    refine ⟨hd.lift coneK, ha.hom_ext fun j ↦ ?_, hc.hom_ext fun j ↦ ?_⟩
    · rw [Category.assoc, hfst j, ← Category.assoc, hd.fac coneK j, (hpb j).lift_fst]
    · rw [Category.assoc, hsnd j, ← Category.assoc, hd.fac coneK j, (hpb j).lift_snd]

/-- Direct diagram-chase lemma (`figequaliserofpullbacksquares`, `posetal.tex:240-276, 863`):
given two pullback squares `X` and `Y` connected by parallel morphisms equalized pointwise at the
four corners, the resulting square on the equalizer objects is a pullback square. -/
theorem isPullback_of_fork_isLimit {C : Type u} [Category.{v} C]
    {X_d X_a X_c X_b Y_d Y_a Y_c Y_b : C}
    {x_fst : X_d ⟶ X_a} {x_snd : X_d ⟶ X_c} {x_f : X_a ⟶ X_b} {x_g : X_c ⟶ X_b}
    {y_fst : Y_d ⟶ Y_a} {y_snd : Y_d ⟶ Y_c} {y_f : Y_a ⟶ Y_b} {y_g : Y_c ⟶ Y_b}
    (hx : IsPullback x_fst x_snd x_f x_g) (hy : IsPullback y_fst y_snd y_f y_g)
    {u_d v_d : X_d ⟶ Y_d} {u_a v_a : X_a ⟶ Y_a}
    {u_c v_c : X_c ⟶ Y_c} {u_b v_b : X_b ⟶ Y_b}
    (hufst : x_fst ≫ u_a = u_d ≫ y_fst) (hvfst : x_fst ≫ v_a = v_d ≫ y_fst)
    (husnd : x_snd ≫ u_c = u_d ≫ y_snd) (hvsnd : x_snd ≫ v_c = v_d ≫ y_snd)
    {fd : Fork u_d v_d} (hfd : IsLimit fd)
    {fa : Fork u_a v_a} (hfa : IsLimit fa)
    {fc : Fork u_c v_c} (hfc : IsLimit fc)
    {fb : Fork u_b v_b} (hfb : IsLimit fb)
    {w_fst : fd.pt ⟶ fa.pt} {w_snd : fd.pt ⟶ fc.pt}
    {w_f : fa.pt ⟶ fb.pt} {w_g : fc.pt ⟶ fb.pt}
    (hwfst : w_fst ≫ fa.ι = fd.ι ≫ x_fst) (hwsnd : w_snd ≫ fc.ι = fd.ι ≫ x_snd)
    (hwf : w_f ≫ fb.ι = fa.ι ≫ x_f) (hwg : w_g ≫ fb.ι = fc.ι ≫ x_g) :
    IsPullback w_fst w_snd w_f w_g := by
  refine IsPullback.mk' ?_ ?_ ?_
  · refine Fork.IsLimit.hom_ext hfb ?_
    rw [Category.assoc, hwf, ← Category.assoc, hwfst, Category.assoc, hx.w,
      ← Category.assoc, ← hwsnd, Category.assoc, ← hwg, Category.assoc]
  · intro T φ φ' h₁ h₂
    refine Fork.IsLimit.hom_ext hfd (hx.hom_ext ?_ ?_)
    · rw [Category.assoc, ← hwfst, ← Category.assoc, h₁, Category.assoc, hwfst, Category.assoc]
    · rw [Category.assoc, ← hwsnd, ← Category.assoc, h₂, Category.assoc, hwsnd, Category.assoc]
  · intro T a b hcomm
    have hab : (a ≫ fa.ι) ≫ x_f = (b ≫ fc.ι) ≫ x_g := by
      rw [Category.assoc, ← hwf, ← Category.assoc, hcomm, Category.assoc, hwg, Category.assoc]
    let k : T ⟶ X_d := hx.lift (a ≫ fa.ι) (b ≫ fc.ι) hab
    have hk_eq : k ≫ u_d = k ≫ v_d := by
      refine hy.hom_ext ?_ ?_
      · rw [Category.assoc, ← hufst, Category.assoc, ← hvfst, ← Category.assoc, ← Category.assoc,
          hx.lift_fst, Category.assoc, Category.assoc, fa.condition]
      · rw [Category.assoc, ← husnd, Category.assoc, ← hvsnd, ← Category.assoc, ← Category.assoc,
          hx.lift_snd, Category.assoc, Category.assoc, fc.condition]
    let ℓ : T ⟶ fd.pt := Fork.IsLimit.lift hfd k hk_eq
    have hℓ : ℓ ≫ fd.ι = k := Fork.IsLimit.lift_ι hfd (t := Fork.ofι k hk_eq)
    refine ⟨ℓ, Fork.IsLimit.hom_ext hfa ?_, Fork.IsLimit.hom_ext hfc ?_⟩
    · rw [Category.assoc, hwfst, ← Category.assoc, hℓ, hx.lift_fst]
    · rw [Category.assoc, hwsnd, ← Category.assoc, hℓ, hx.lift_snd]

private lemma isPullback_prod_map {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {P₁ A₁ B₁ X₁ P₂ A₂ B₂ X₂ : C}
    {fst₁ : P₁ ⟶ A₁} {snd₁ : P₁ ⟶ B₁} {f₁ : A₁ ⟶ X₁} {g₁ : B₁ ⟶ X₁}
    {fst₂ : P₂ ⟶ A₂} {snd₂ : P₂ ⟶ B₂} {f₂ : A₂ ⟶ X₂} {g₂ : B₂ ⟶ X₂}
    (h₁ : IsPullback fst₁ snd₁ f₁ g₁) (h₂ : IsPullback fst₂ snd₂ f₂ g₂) :
    IsPullback (prod.map fst₁ fst₂) (prod.map snd₁ snd₂) (prod.map f₁ f₂) (prod.map g₁ g₂) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · ext <;> simp [h₁.w, h₂.w]
  · intro T φ φ' ha hb
    refine prod.hom_ext (h₁.hom_ext ?_ ?_) (h₂.hom_ext ?_ ?_)
    · simpa using congrArg (· ≫ prod.fst) ha
    · simpa using congrArg (· ≫ prod.fst) hb
    · simpa using congrArg (· ≫ prod.snd) ha
    · simpa using congrArg (· ≫ prod.snd) hb
  · intro T a b hcomm
    have hc₁ : (a ≫ prod.fst) ≫ f₁ = (b ≫ prod.fst) ≫ g₁ := by
      simpa using congrArg (· ≫ prod.fst) hcomm
    have hc₂ : (a ≫ prod.snd) ≫ f₂ = (b ≫ prod.snd) ≫ g₂ := by
      simpa using congrArg (· ≫ prod.snd) hcomm
    refine ⟨prod.lift (h₁.lift (a ≫ prod.fst) (b ≫ prod.fst) hc₁)
        (h₂.lift (a ≫ prod.snd) (b ≫ prod.snd) hc₂), ?_, ?_⟩
    · ext <;> simp
    · ext <;> simp

end PullbacksOfLimits

section PosetalLimitProcedure

/-- Map a cone over `G ⋙ posetalShapeForget.{w} C` in `FinBddDistLat.{w}` to a cone over
`(G ⋙ posetalToLabelled.{w} C) ⋙ shapeForget.{w} C` in `FinPartOrd.{w}`. -/
@[expose, reducible] noncomputable def forgetBaseCone {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ PosetalDiagram.{w} C}
    (cBdd : Cone (G ⋙ posetalShapeForget.{w} C)) :
    Cone ((G ⋙ posetalToLabelled.{w} C) ⋙ shapeForget.{w} C) :=
  (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).mapCone cBdd

lemma forgetBaseCone_pt {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ PosetalDiagram.{w} C}
    (cBdd : Cone (G ⋙ posetalShapeForget.{w} C)) :
    (forgetBaseCone cBdd).pt = (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj cBdd.pt := rfl

lemma forgetBaseCone_π_app {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ PosetalDiagram.{w} C}
    (cBdd : Cone (G ⋙ posetalShapeForget.{w} C)) (j : J) :
    (forgetBaseCone cBdd).π.app j =
      (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map (cBdd.π.app j) := rfl

private noncomputable def baseEvalSquareNat {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ PosetalDiagram.{w} C}
    (cBdd : Cone (G ⋙ posetalShapeForget.{w} C))
    {p q : intervalPoset.{w} (forgetBaseCone cBdd).pt} (u : p ⟶ q) :
    (limitBaseDiagram (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd) ⋙
        (evaluation _ C).obj p) ⟶
      (limitBaseDiagram (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd) ⋙
        (evaluation _ C).obj q) where
  app j := ((limitBaseDiagram (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd)).obj j).map u
  naturality {_ _} h :=
    (((limitBaseDiagram (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd)).map h).naturality
      u).symm

/-- Any pointwise limit cone `d` over `limitBaseDiagram (G ⋙ posetalToLabelled C) (forgetBaseCone
cBdd)` has a local limit functor `d.pt`, whenever the base cone `cBdd` lives in `FinBddDistLat`. -/
theorem isLocalFunctor_of_isPointwiseLimit {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ PosetalDiagram.{w} C}
    (cBdd : Cone (G ⋙ posetalShapeForget.{w} C))
    {d : Cone (limitBaseDiagram (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd))}
    (hd : IsPointwiseLimit d) : IsLocalFunctor d.pt := by
  rw [isLocalFunctor_iff]
  rw [isPointwiseLimit_iff] at hd
  intro p a x b fst snd f f' hatom hpb
  let Fst := baseEvalSquareNat cBdd fst
  let Snd := baseEvalSquareNat cBdd snd
  let F := baseEvalSquareNat cBdd f
  let Gnat := baseEvalSquareNat cBdd f'
  have hpbj : ∀ j : J, IsPullback (Fst.app j) (Snd.app j) (F.app j) (Gnat.app j) := fun j ↦
    (G.obj j).isLocal.map_isPullback
      (finBddDistLat_map_isAtomicCospan (cBdd.π.app j) hatom)
      (finBddDistLat_map_isPullback (cBdd.π.app j) hpb)
  exact isPullback_of_isLimit Fst Snd F Gnat hpbj
    (hd p).some (hd a).some (hd b).some (hd x).some
    (fun j ↦ by
      have hn := (d.π.app j).naturality fst
      dsimp only [CategoryTheory.Functor.const_obj_obj,
        CategoryTheory.Functor.const_obj_map] at hn
      exact hn)
    (fun j ↦ by
      have hn := (d.π.app j).naturality snd
      dsimp only [CategoryTheory.Functor.const_obj_obj,
        CategoryTheory.Functor.const_obj_map] at hn
      exact hn)
    (fun j ↦ by
      have hn := (d.π.app j).naturality f
      dsimp only [CategoryTheory.Functor.const_obj_obj,
        CategoryTheory.Functor.const_obj_map] at hn
      exact hn)
    (fun j ↦ by
      have hn := (d.π.app j).naturality f'
      dsimp only [CategoryTheory.Functor.const_obj_obj,
        CategoryTheory.Functor.const_obj_map] at hn
      exact hn)

private lemma eqToHom_functor_app {A : Type u'} [Category.{v'} A] {B : Type u} [Category.{v} B]
    {F₁ F₂ : A ⥤ B} (h : F₁ = F₂) (x : A) :
    (eqToHom h : F₁ ⟶ F₂).app x = eqToHom (CategoryTheory.Functor.congr_obj h x) := by
  subst h; rfl

private lemma eqToHom_bun_app' {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {G H : ((labelledIntervalBun.{w} C).obj (Opposite.op P) : Type (max w u v))}
    (h : G = H) (p : intervalPoset.{w} P) :
    (eqToHom h : G ⟶ H).app p = eqToHom (CategoryTheory.Functor.congr_obj h p) := by
  subst h; rfl

private lemma posetalLimitConeFrom_nat {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (G : J ⥤ PosetalDiagram.{w} C)
    (cBdd : Cone (G ⋙ posetalShapeForget.{w} C))
    {d : Cone (limitBaseDiagram (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd))}
    (hd : IsPointwiseLimit d) {j j' : J} (h : j ⟶ j') :
    (𝟙 (⟨cBdd.pt, d.pt, isLocalFunctor_of_isPointwiseLimit cBdd hd⟩ : PosetalDiagram.{w} C) ≫
        ({ base := cBdd.π.app j', fiber := d.π.app j' } :
          (⟨cBdd.pt, d.pt, isLocalFunctor_of_isPointwiseLimit cBdd hd⟩ : PosetalDiagram.{w} C) ⟶
            G.obj j')) =
      ({ base := cBdd.π.app j, fiber := d.π.app j } :
        (⟨cBdd.pt, d.pt, isLocalFunctor_of_isPointwiseLimit cBdd hd⟩ : PosetalDiagram.{w} C) ⟶
          G.obj j) ≫ G.map h := by
  rw [Category.id_comp]
  refine PosetalDiagram.hom_ext ?_ ?_
  · simpa only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
      posetalShapeForget_obj, posetalShapeForget_map,
      PosetalDiagram.comp_base] using (cBdd.w h).symm
  · apply CategoryTheory.NatTrans.ext
    funext p
    have hdw := CategoryTheory.NatTrans.congr_app (d.w h) p
    rw [CategoryTheory.NatTrans.comp_app, limitBaseDiagram_map_app] at hdw
    rw [CategoryTheory.NatTrans.comp_app, PosetalDiagram.comp_fiber,
      CategoryTheory.NatTrans.comp_app, CategoryTheory.NatTrans.comp_app,
      CategoryTheory.Functor.whiskerLeft_app, eqToHom_functor_app, eqToHom_functor_app]
    dsimp only
    erw [← hdw]
    rw [Category.assoc, Category.assoc, CategoryTheory.eqToHom_trans]
    rfl

/-- Assemble a cone over `G : J ⥤ PosetalDiagram.{w} C` from a base cone `cBdd` in
`FinBddDistLat.{w}` and a pointwise limit cone `d` over `limitBaseDiagram`. -/
noncomputable def posetalLimitConeFrom {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (G : J ⥤ PosetalDiagram.{w} C)
    (cBdd : Cone (G ⋙ posetalShapeForget.{w} C))
    {d : Cone (limitBaseDiagram (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd))}
    (hd : IsPointwiseLimit d) : Cone G where
  pt := ⟨cBdd.pt, d.pt, isLocalFunctor_of_isPointwiseLimit cBdd hd⟩
  π :=
    { app := fun j ↦
        { base := cBdd.π.app j
          fiber := d.π.app j }
      naturality := fun {_ _} h ↦ posetalLimitConeFrom_nat G cBdd hd h }

/-- The image of `posetalLimitConeFrom G cBdd hd` under `posetalToLabelled.{w} C` is isomorphic
to `limitProcedureConeFrom (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd) d`. -/
noncomputable def posetalLimitConeFrom_mapCone_iso {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (G : J ⥤ PosetalDiagram.{w} C)
    (cBdd : Cone (G ⋙ posetalShapeForget.{w} C))
    {d : Cone (limitBaseDiagram (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd))}
    (hd : IsPointwiseLimit d) :
    (posetalToLabelled.{w} C).mapCone (posetalLimitConeFrom G cBdd hd) ≅
      limitProcedureConeFrom (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd) d :=
  Cone.ext (Iso.refl _) fun j ↦ by
    dsimp only [CategoryTheory.Functor.mapCone_pt, CategoryTheory.Functor.mapCone_π_app,
      Iso.refl_hom]
    erw [Category.id_comp, limitProcedureConeFrom_π_app_eq]
    rfl

/-- If `cBdd` is a limit cone whose image `forgetBaseCone cBdd` is a limit cone in `FinPartOrd`,
and `d` is a pointwise limit cone, then `(posetalToLabelled C).mapCone (posetalLimitConeFrom ...)`
is a limit cone in `LabelledInterval C`. -/
noncomputable def isLimit_mapCone_posetalLimitConeFrom {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ PosetalDiagram.{w} C}
    {cBdd : Cone (G ⋙ posetalShapeForget.{w} C)}
    (hc₀ : IsLimit (forgetBaseCone cBdd))
    {d : Cone (limitBaseDiagram (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd))}
    (hd : IsPointwiseLimit d) :
    IsLimit ((posetalToLabelled.{w} C).mapCone (posetalLimitConeFrom G cBdd hd)) :=
  IsLimit.ofIsoLimit (isLimit_limitProcedureCone hc₀ hd)
    (posetalLimitConeFrom_mapCone_iso G cBdd hd).symm

private lemma intervalMap_naturality_eqToHom {C : Type u} [Category.{v} C]
    {P Q : FinPartOrd.{w}} {F : (intervalPoset.{w} Q : Type w) ⥤ C}
    {b₁ b₂ : P ⟶ Q} (hb : b₁ = b₂) {p q : intervalPoset.{w} P} (u : p ⟶ q) :
    F.map ((intervalMapFunctor b₁).map u) ≫
        eqToHom (congrArg F.obj
          (CategoryTheory.Functor.congr_obj (congrArg intervalMapFunctor hb) q)) =
      eqToHom (congrArg F.obj
          (CategoryTheory.Functor.congr_obj (congrArg intervalMapFunctor hb) p)) ≫
        F.map ((intervalMapFunctor b₂).map u) := by
  subst hb; simp only [CategoryTheory.eqToHom_refl, Category.comp_id, Category.id_comp]

private noncomputable def fromPosetalBunFiber {C : Type u} [Category.{v} C]
    {X Y : PosetalDiagram.{w} C}
    (ℓ : (posetalToLabelled.{w} C).obj X ⟶ (posetalToLabelled.{w} C).obj Y) :
    X.fiber ⟶ intervalMapFunctor ℓ.base ⋙ Y.fiber :=
  ℓ.fiber

private noncomputable def liftToPosetalHom {C : Type u} [Category.{v} C]
    {X Y : PosetalDiagram.{w} C} (b : X.shape ⟶ Y.shape)
    (ℓ : (posetalToLabelled.{w} C).obj X ⟶ (posetalToLabelled.{w} C).obj Y)
    (hb : ℓ.base = (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map b) : X ⟶ Y where
  base := b
  fiber :=
    let ℓf := fromPosetalBunFiber ℓ
    { app := fun p ↦ ℓf.app p ≫
        eqToHom (congrArg Y.fiber.obj
          (CategoryTheory.Functor.congr_obj (congrArg intervalMapFunctor hb) p))
      naturality := fun {p q} u ↦ by
        have hn : X.fiber.map u ≫ ℓf.app q =
            ℓf.app p ≫ Y.fiber.map ((intervalMapFunctor ℓ.base).map u) :=
          ℓf.naturality u
        dsimp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map]
        erw [← Category.assoc, hn, Category.assoc, Category.assoc]
        exact congrArg (ℓf.app p ≫ ·) (intervalMap_naturality_eqToHom hb u) }

private lemma liftToPosetalHom_map {C : Type u} [Category.{v} C]
    {X Y : PosetalDiagram.{w} C} (b : X.shape ⟶ Y.shape)
    (ℓ : (posetalToLabelled.{w} C).obj X ⟶ (posetalToLabelled.{w} C).obj Y)
    (hb : ℓ.base = (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map b) :
    (posetalToLabelled.{w} C).map (liftToPosetalHom b ℓ hb) = ℓ := by
  refine IndexedBundle.hom_ext hb.symm ?_
  apply CategoryTheory.NatTrans.ext
  funext p
  have hcomp : ∀ {G H K :
      ((labelledIntervalBun.{w} C).obj (op ((posetalToLabelled.{w} C).obj X).base) : Type _)}
      (α : G ⟶ H) (β : H ⟶ K), (α ≫ β).app p = α.app p ≫ β.app p := fun _ _ ↦ rfl
  erw [posetalToLabelled_map_fiber, hcomp, eqToHom_bun_app']
  rfl

/-- Whenever `cBdd` is a limit cone in `FinBddDistLat` whose underlying `FinPartOrd` cone
`forgetBaseCone cBdd` is also a limit cone, and `d` is a pointwise limit cone,
`posetalLimitConeFrom G cBdd hd` is a limit cone in `PosetalDiagram.{w} C`. -/
noncomputable def isLimit_posetalLimitConeFrom {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ PosetalDiagram.{w} C}
    {cBdd : Cone (G ⋙ posetalShapeForget.{w} C)} (hcBdd : IsLimit cBdd)
    (hc₀ : IsLimit (forgetBaseCone cBdd))
    {d : Cone (limitBaseDiagram (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd))}
    (hd : IsPointwiseLimit d) :
    IsLimit (posetalLimitConeFrom G cBdd hd) := by
  let Lcone := (posetalToLabelled.{w} C).mapCone (posetalLimitConeFrom G cBdd hd)
  let hLimL : IsLimit Lcone := isLimit_mapCone_posetalLimitConeFrom hc₀ hd
  let hbase_eq (s : Cone G) :
      (hLimL.lift ((posetalToLabelled.{w} C).mapCone s)).base =
        (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map
          (hcBdd.lift ((posetalShapeForget.{w} C).mapCone s)) := by
    refine hc₀.hom_ext fun j ↦ ?_
    have hfacL := congrArg IndexedBundle.Hom.base
      (hLimL.fac ((posetalToLabelled.{w} C).mapCone s) j)
    have hfacB := congrArg (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map
      (hcBdd.fac ((posetalShapeForget.{w} C).mapCone s) j)
    rw [CategoryTheory.Functor.map_comp] at hfacB
    exact hfacL.trans hfacB.symm
  let mkLift (s : Cone G) : s.pt ⟶ (posetalLimitConeFrom G cBdd hd).pt :=
    liftToPosetalHom (hcBdd.lift ((posetalShapeForget.{w} C).mapCone s))
      (hLimL.lift ((posetalToLabelled.{w} C).mapCone s)) (hbase_eq s)
  have hmap_lift : ∀ s : Cone G,
      (posetalToLabelled.{w} C).map (mkLift s) =
        hLimL.lift ((posetalToLabelled.{w} C).mapCone s) :=
    fun s ↦ liftToPosetalHom_map _ _ (hbase_eq s)
  exact
    { lift := mkLift
      fac := fun s j ↦ posetalToLabelled_map_injective (by
        rw [CategoryTheory.Functor.map_comp, hmap_lift s]
        exact hLimL.fac ((posetalToLabelled.{w} C).mapCone s) j)
      uniq := fun s m hm ↦ posetalToLabelled_map_injective (by
        rw [hmap_lift s]
        exact hLimL.uniq ((posetalToLabelled.{w} C).mapCone s)
          ((posetalToLabelled.{w} C).map m) fun j ↦ by
            dsimp only [Lcone, CategoryTheory.Functor.mapCone_π_app]
            rw [← CategoryTheory.Functor.map_comp, hm j]) }

private lemma hasLimit_finBddDistLat_of_fin {J : Type u'} [SmallCategory J] [FinCategory J]
    {C : Type u} [Category.{v} C] (G : J ⥤ PosetalDiagram.{w} C) :
    HasLimit (G ⋙ posetalShapeForget.{w} C) :=
  let _ : HasLimitsOfShape J FinBddDistLat.{w} := Order.hasLimitsOfShape_finBddDistLat.{w} J
  inferInstance

/-- For any finite small category `J` and category `C` with `J`-limits, `PosetalDiagram.{w} C`
admits all `J`-limits via `posetalLimitConeFrom`. -/
instance hasLimitsOfShape_posetalDiagram (J : Type u') [SmallCategory J] [FinCategory J]
    (C : Type u) [Category.{v} C] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (PosetalDiagram.{w} C) where
  has_limit G :=
    let _ := hasLimit_finBddDistLat_of_fin G
    let cBdd := limit.cone (G ⋙ posetalShapeForget.{w} C)
    let hcBdd := limit.isLimit (G ⋙ posetalShapeForget.{w} C)
    let _ : PreservesFiniteLimits (forget₂ FinBddDistLat.{w} FinPartOrd.{w}) :=
      forget₂_finBddDistLat_preservesFiniteLimits.{w}
    let hc₀ : IsLimit (forgetBaseCone cBdd) :=
      isLimitOfPreserves (forget₂ FinBddDistLat.{w} FinPartOrd.{w}) hcBdd
    let fld := defaultFiberLimitData (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd)
    let hd := isPointwiseLimit_limitFiberCone (G ⋙ posetalToLabelled.{w} C)
      (forgetBaseCone cBdd) fld
    HasLimit.mk
      { cone := posetalLimitConeFrom G cBdd hd
        isLimit := isLimit_posetalLimitConeFrom hcBdd hc₀ hd }

/-- For any finite small category `J` and category `C` with `J`-limits, the inclusion
`posetalToLabelled.{w} C : PosetalDiagram.{w} C ⥤ LabelledInterval.{w} C` preserves `J`-limits. -/
theorem preservesLimitsOfShape_posetalToLabelled (J : Type u') [SmallCategory J] [FinCategory J]
    (C : Type u) [Category.{v} C] [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (posetalToLabelled.{w} C) where
  preservesLimit {G} :=
    let _ := hasLimit_finBddDistLat_of_fin G
    let cBdd := limit.cone (G ⋙ posetalShapeForget.{w} C)
    let hcBdd := limit.isLimit (G ⋙ posetalShapeForget.{w} C)
    let _ : PreservesFiniteLimits (forget₂ FinBddDistLat.{w} FinPartOrd.{w}) :=
      forget₂_finBddDistLat_preservesFiniteLimits.{w}
    let hc₀ : IsLimit (forgetBaseCone cBdd) :=
      isLimitOfPreserves (forget₂ FinBddDistLat.{w} FinPartOrd.{w}) hcBdd
    let fld := defaultFiberLimitData (G ⋙ posetalToLabelled.{w} C) (forgetBaseCone cBdd)
    let hd := isPointwiseLimit_limitFiberCone (G ⋙ posetalToLabelled.{w} C)
      (forgetBaseCone cBdd) fld
    preservesLimit_of_preserves_limit_cone
      (isLimit_posetalLimitConeFrom hcBdd hc₀ hd)
      (isLimit_mapCone_posetalLimitConeFrom hc₀ hd)

end PosetalLimitProcedure

section EqualizersAndProducts

/-- If `C` has equalizers, then `PosetalDiagram.{w} C` has equalizers
(`prop:posdiagsubcateqclosed`). -/
instance hasEqualizers_posetalDiagram (C : Type u) [Category.{v} C] [HasEqualizers C] :
    HasEqualizers (PosetalDiagram.{w} C) :=
  hasLimitsOfShape_posetalDiagram WalkingParallelPair C

/-- If `C` has equalizers, then `posetalToLabelled.{w} C` preserves equalizers, showing
`PosetalDiagram.{w} C` is closed under equalizers taken in `LabelledInterval.{w} C`
(`prop:posdiagsubcateqclosed`). -/
theorem preservesEqualizers_posetalToLabelled (C : Type u) [Category.{v} C] [HasEqualizers C] :
    PreservesLimitsOfShape WalkingParallelPair (posetalToLabelled.{w} C) :=
  preservesLimitsOfShape_posetalToLabelled WalkingParallelPair C

/-- Explicit equalizer closure in `LabelledInterval.{w} C` (`prop:posdiagsubcateqclosed`):
for any parallel pair `f, g : X ⟶ Y` in `PosetalDiagram.{w} C`, there exists an equalizer fork in
`PosetalDiagram.{w} C` whose image under `posetalToLabelled.{w} C` is a limit equalizer fork in
`LabelledInterval.{w} C`. -/
theorem posetalEqualizer_closed_in_labelledInterval {C : Type u} [Category.{v} C]
    [HasEqualizers C] {X Y : PosetalDiagram.{w} C} (f g : X ⟶ Y) :
    ∃ (E : PosetalDiagram.{w} C) (e : E ⟶ X) (heq : e ≫ f = e ≫ g),
      Nonempty (IsLimit (Fork.ofι e heq)) ∧
      Nonempty (IsLimit (Fork.ofι ((posetalToLabelled.{w} C).map e)
        (show (posetalToLabelled.{w} C).map e ≫ (posetalToLabelled.{w} C).map f =
            (posetalToLabelled.{w} C).map e ≫ (posetalToLabelled.{w} C).map g by
          rw [← CategoryTheory.Functor.map_comp, heq, CategoryTheory.Functor.map_comp]))) := by
  let _ : PreservesLimitsOfShape WalkingParallelPair (posetalToLabelled.{w} C) :=
    preservesEqualizers_posetalToLabelled C
  let E : PosetalDiagram.{w} C := equalizer f g
  let e : E ⟶ X := equalizer.ι f g
  have heq : e ≫ f = e ≫ g := equalizer.condition f g
  have hfork : IsLimit (Fork.ofι e heq) := equalizerIsEqualizer f g
  have hpres := isLimitOfPreserves (posetalToLabelled.{w} C) hfork
  exact ⟨E, e, heq, ⟨hfork⟩, ⟨(isLimitMapConeForkEquiv (posetalToLabelled.{w} C) heq) hpres⟩⟩

/-- First product projection morphism `P × Q ⟶ P` in `FinBddDistLat.{w}`. -/
@[expose] noncomputable def finBddDistLatProdFst (P Q : FinBddDistLat.{w}) :
    FinBddDistLat.of (P × Q) ⟶ P :=
  FinBddDistLat.ofHom
    { toFun := Prod.fst
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl }

/-- Second product projection morphism `P × Q ⟶ Q` in `FinBddDistLat.{w}`. -/
@[expose] noncomputable def finBddDistLatProdSnd (P Q : FinBddDistLat.{w}) :
    FinBddDistLat.of (P × Q) ⟶ Q :=
  FinBddDistLat.ofHom
    { toFun := Prod.snd
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl }

/-- First projection functor `[X.shape × Y.shape] ⥤ [X.shape]` on interval posets. -/
@[expose] noncomputable def prodProjFst {C : Type u} [Category.{v} C]
    (X Y : PosetalDiagram.{w} C) :
    (intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj
        (FinBddDistLat.of (X.shape × Y.shape))) : Type w) ⥤
      (intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj X.shape) : Type w) :=
  intervalMapFunctor
    ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map (finBddDistLatProdFst X.shape Y.shape))

/-- Second projection functor `[X.shape × Y.shape] ⥤ [Y.shape]` on interval posets. -/
@[expose] noncomputable def prodProjSnd {C : Type u} [Category.{v} C]
    (X Y : PosetalDiagram.{w} C) :
    (intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj
        (FinBddDistLat.of (X.shape × Y.shape))) : Type w) ⥤
      (intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj Y.shape) : Type w) :=
  intervalMapFunctor
    ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map (finBddDistLatProdSnd X.shape Y.shape))

/-- Fiber functor of the binary product of two posetal diagrams `X, Y : PosetalDiagram.{w} C`,
sending `[z, z']` in `[X.shape × Y.shape]` (identified with `[X.shape] × [Y.shape]` via
`Interval.prodOrderIso`) to `X.fiber [z.1, z'.1] ⨯ Y.fiber [z.2, z'.2]`. -/
@[expose] noncomputable def prodPosetalFiber {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) :
    (intervalPoset.{w}
        ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj (FinBddDistLat.of (X.shape × Y.shape))) :
      Type w) ⥤ C where
  obj z :=
    X.fiber.obj ((prodProjFst X Y).obj z) ⨯ Y.fiber.obj ((prodProjSnd X Y).obj z)
  map {z₁ z₂} h :=
    prod.map (X.fiber.map ((prodProjFst X Y).map h)) (Y.fiber.map ((prodProjSnd X Y).map h))
  map_id z := by simp
  map_comp {z₁ z₂ z₃} h₁ h₂ := by simp

@[simp] lemma prodPosetalFiber_obj {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C)
    (z : intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj
      (FinBddDistLat.of (X.shape × Y.shape)))) :
    (prodPosetalFiber X Y).obj z =
      (X.fiber.obj ((prodProjFst X Y).obj z) ⨯ Y.fiber.obj ((prodProjSnd X Y).obj z)) :=
  rfl

@[simp] lemma prodPosetalFiber_map {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C)
    {z₁ z₂ : intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj
      (FinBddDistLat.of (X.shape × Y.shape)))} (h : z₁ ⟶ z₂) :
    (prodPosetalFiber X Y).map h =
      prod.map (X.fiber.map ((prodProjFst X Y).map h))
        (Y.fiber.map ((prodProjSnd X Y).map h)) :=
  rfl

lemma prodPosetalFiber_obj_prodOrderIso {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] (X Y : PosetalDiagram.{w} C)
    (z : intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj
      (FinBddDistLat.of (X.shape × Y.shape)))) :
    (prodPosetalFiber X Y).obj z =
      (X.fiber.obj (Interval.prodOrderIso X.shape Y.shape (intervalPosetOrderIso _ z)).1 ⨯
        Y.fiber.obj (Interval.prodOrderIso X.shape Y.shape (intervalPosetOrderIso _ z)).2) :=
  rfl

/-- Locality of `prodPosetalFiber X Y`, proved via `Interval.prodOrderIso` (`lemma:prodintintprod`)
and preservation of atomic cospans and pullbacks by the projections
(`cor:lathompreservesatomiccospans`) (`prop:posdiagsubcatprodclosed`). -/
theorem prodPosetalFiber_isLocal {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) : IsLocalFunctor (prodPosetalFiber X Y) := by
  rw [isLocalFunctor_iff]
  intro p a x b fst snd f f' hatom hpb
  have hx := X.isLocal.map_isPullback
    (finBddDistLat_map_isAtomicCospan (finBddDistLatProdFst X.shape Y.shape) hatom)
    (finBddDistLat_map_isPullback (finBddDistLatProdFst X.shape Y.shape) hpb)
  have hy := Y.isLocal.map_isPullback
    (finBddDistLat_map_isAtomicCospan (finBddDistLatProdSnd X.shape Y.shape) hatom)
    (finBddDistLat_map_isPullback (finBddDistLatProdSnd X.shape Y.shape) hpb)
  exact isPullback_prod_map hx hy

/-- Explicit binary product object `(X.shape × Y.shape, prodPosetalFiber X Y)` in
`PosetalDiagram.{w} C` (`prop:posdiagsubcatprodclosed`). -/
@[expose] noncomputable def prodPosetalDiagram {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) : PosetalDiagram.{w} C where
  shape := FinBddDistLat.of (X.shape × Y.shape)
  fiber := prodPosetalFiber X Y
  isLocal := prodPosetalFiber_isLocal X Y

/-- First product projection morphism `prodPosetalDiagram X Y ⟶ X` in `PosetalDiagram.{w} C`. -/
noncomputable def prodPosetalFst {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) : prodPosetalDiagram X Y ⟶ X where
  base := finBddDistLatProdFst X.shape Y.shape
  fiber :=
    { app := fun _ ↦ prod.fst
      naturality := fun {_ _} h ↦
        (congrArg (· ≫ prod.fst) (prodPosetalFiber_map X Y h)).trans (prod.map_fst _ _) }

/-- Second product projection morphism `prodPosetalDiagram X Y ⟶ Y` in `PosetalDiagram.{w} C`. -/
noncomputable def prodPosetalSnd {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) : prodPosetalDiagram X Y ⟶ Y where
  base := finBddDistLatProdSnd X.shape Y.shape
  fiber :=
    { app := fun _ ↦ prod.snd
      naturality := fun {_ _} h ↦
        (congrArg (· ≫ prod.snd) (prodPosetalFiber_map X Y h)).trans (prod.map_snd _ _) }

private lemma prodPosetalFst_base {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) :
    (prodPosetalFst X Y).base = finBddDistLatProdFst X.shape Y.shape := rfl

private lemma prodPosetalSnd_base {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) :
    (prodPosetalSnd X Y).base = finBddDistLatProdSnd X.shape Y.shape := rfl

private lemma prodPosetalFst_fiber_app {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C)
    (z : intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj
      (prodPosetalDiagram X Y).shape)) :
    (prodPosetalFst X Y).fiber.app z = prod.fst := rfl

private lemma prodPosetalSnd_fiber_app {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C)
    (z : intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj
      (prodPosetalDiagram X Y).shape)) :
    (prodPosetalSnd X Y).fiber.app z = prod.snd := rfl

/-- Explicit binary product cone in `PosetalDiagram.{w} C` with vertex `prodPosetalDiagram X Y`. -/
@[expose] noncomputable def prodPosetalCone {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) : BinaryFan X Y :=
  BinaryFan.mk (prodPosetalFst X Y) (prodPosetalSnd X Y)

private lemma prodPosetalCone_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) :
    (prodPosetalCone X Y).fst = prodPosetalFst X Y := rfl

private lemma prodPosetalCone_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) :
    (prodPosetalCone X Y).snd = prodPosetalSnd X Y := rfl

private noncomputable def prodBasePairing {P Q R : FinBddDistLat.{w}}
    (b₁ : R ⟶ P) (b₂ : R ⟶ Q) : R ⟶ FinBddDistLat.of (P × Q) :=
  FinBddDistLat.ofHom
    { toFun := fun t ↦ (b₁ t, b₂ t)
      map_sup' := fun t₁ t₂ ↦ Prod.ext (map_sup b₁.hom t₁ t₂) (map_sup b₂.hom t₁ t₂)
      map_inf' := fun t₁ t₂ ↦ Prod.ext (map_inf b₁.hom t₁ t₂) (map_inf b₂.hom t₁ t₂)
      map_top' := Prod.ext (map_top b₁.hom) (map_top b₂.hom)
      map_bot' := Prod.ext (map_bot b₁.hom) (map_bot b₂.hom) }

private lemma eqToHom_cancel_right_of_eq {C : Type u} [Category.{v} C]
    {a b c d : C} {f : a ⟶ b} {g : a ⟶ c} {h₁ : b = d} {h₂ : c = d}
    (H : f ≫ eqToHom h₁ = g ≫ eqToHom h₂) (hbc : b = c) :
    f = g ≫ eqToHom hbc.symm := by
  subst hbc h₁; simpa using H

private lemma prodPosetal_uniq_fiber {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {T X Y : PosetalDiagram.{w} C}
    {z : intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj T.shape)}
    {b_m b_p : T.shape ⟶ (prodPosetalDiagram X Y).shape} (hb : b_m = b_p)
    (mf : T.fiber.obj z ⟶ (prodPosetalFiber X Y).obj
      ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map b_m)).obj z))
    (ff : T.fiber.obj z ⟶ X.fiber.obj
      ((prodProjFst X Y).obj
        ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map b_p)).obj z)))
    (gf : T.fiber.obj z ⟶ Y.fiber.obj
      ((prodProjSnd X Y).obj
        ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map b_p)).obj z)))
    (hf : mf ≫ prod.fst = ff ≫ eqToHom (by rw [hb]))
    (hg : mf ≫ prod.snd = gf ≫ eqToHom (by rw [hb])) :
    mf = prod.lift ff gf ≫ eqToHom (by rw [hb]; rfl) := by
  subst hb
  have hf' : mf ≫ prod.fst = ff := by
    simpa only [prodPosetalFiber_obj, CategoryTheory.eqToHom_refl, Category.comp_id] using hf
  have hg' : mf ≫ prod.snd = gf := by
    simpa only [prodPosetalFiber_obj, CategoryTheory.eqToHom_refl, Category.comp_id] using hg
  have heq : prod.lift ff gf ≫ eqToHom (by rfl :
      (X.fiber.obj ((prodProjFst X Y).obj
          ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map b_m)).obj z)) ⨯
        Y.fiber.obj ((prodProjSnd X Y).obj
          ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map b_m)).obj z))) =
      (prodPosetalFiber X Y).obj
        ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map b_m)).obj z)) =
      prod.lift ff gf := by
    erw [CategoryTheory.eqToHom_refl, Category.comp_id]
  erw [heq]
  apply prod.hom_ext
  · rw [prod.lift_fst]; exact hf'
  · rw [prod.lift_snd]; exact hg'

private lemma prodBasePairing_fst {P Q R : FinBddDistLat.{w}}
    (b₁ : R ⟶ P) (b₂ : R ⟶ Q) :
    prodBasePairing b₁ b₂ ≫ finBddDistLatProdFst P Q = b₁ := by
  apply FinBddDistLat.hom_ext; ext t; rfl

private lemma prodBasePairing_snd {P Q R : FinBddDistLat.{w}}
    (b₁ : R ⟶ P) (b₂ : R ⟶ Q) :
    prodBasePairing b₁ b₂ ≫ finBddDistLatProdSnd P Q = b₂ := by
  apply FinBddDistLat.hom_ext; ext t; rfl

private lemma eqToHom_prod_cancel {C : Type u} [Category.{v} C]
    {a b c d : C} (f : a ⟶ b) (h₁ : b = c) (h₂ : c = d) (h₃ : b = d) :
    (f ≫ eqToHom h₁) ≫ eqToHom h₂ = f ≫ eqToHom h₃ := by
  subst h₁ h₂; simp

private lemma posetalHomApp_eq {C : Type u} [Category.{v} C]
    {X Y : PosetalDiagram.{w} C} {f g : X ⟶ Y} (h : f = g)
    (z : intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj X.shape)) :
    f.fiber.app z = g.fiber.app z ≫ eqToHom (by rw [h]) := by
  subst h; simp only [CategoryTheory.eqToHom_refl, Category.comp_id]

private lemma prod_lift_prodPosetalFiber_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {T X Y : PosetalDiagram.{w} C} (f : T ⟶ X) (g : T ⟶ Y)
    {z₁ z₂ : intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj T.shape)}
    (h : z₁ ⟶ z₂) :
    (prod.lift (f.fiber.app z₁) (g.fiber.app z₁) ≫
      (prodPosetalFiber X Y).map
        ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map
          (prodBasePairing f.base g.base))).map h)) ≫ prod.fst =
      f.fiber.app z₁ ≫
        (intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map f.base) ⋙
          X.fiber).map h := by
  change (prod.lift (f.fiber.app z₁) (g.fiber.app z₁) ≫
      prod.map
        (X.fiber.map ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map
          f.base)).map h))
        (Y.fiber.map ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map
          g.base)).map h))) ≫ prod.fst = _
  rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst]
  rfl

private lemma prod_lift_prodPosetalFiber_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {T X Y : PosetalDiagram.{w} C} (f : T ⟶ X) (g : T ⟶ Y)
    {z₁ z₂ : intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj T.shape)}
    (h : z₁ ⟶ z₂) :
    (prod.lift (f.fiber.app z₁) (g.fiber.app z₁) ≫
      (prodPosetalFiber X Y).map
        ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map
          (prodBasePairing f.base g.base))).map h)) ≫ prod.snd =
      g.fiber.app z₁ ≫
        (intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g.base) ⋙
          Y.fiber).map h := by
  change (prod.lift (f.fiber.app z₁) (g.fiber.app z₁) ≫
      prod.map
        (X.fiber.map ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map
          f.base)).map h))
        (Y.fiber.map ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map
          g.base)).map h))) ≫ prod.snd = _
  rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd]
  rfl

private noncomputable def prodPosetalLift {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X Y T : PosetalDiagram.{w} C} (f : T ⟶ X) (g : T ⟶ Y) :
    T ⟶ prodPosetalDiagram X Y where
  base := prodBasePairing f.base g.base
  fiber :=
    { app := fun z ↦ prod.lift (f.fiber.app z) (g.fiber.app z)
      naturality := fun {z₁ z₂} h ↦ by
        apply prod.hom_ext
        · erw [Category.assoc, prod.lift_fst, prod_lift_prodPosetalFiber_fst f g h]
          exact f.fiber.naturality h
        · erw [Category.assoc, prod.lift_snd, prod_lift_prodPosetalFiber_snd f g h]
          exact g.fiber.naturality h }

private lemma prodPosetalLift_base {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X Y T : PosetalDiagram.{w} C} (f : T ⟶ X) (g : T ⟶ Y) :
    (prodPosetalLift f g).base = prodBasePairing f.base g.base := rfl

private lemma prodPosetalLift_fiber_app {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X Y T : PosetalDiagram.{w} C} (f : T ⟶ X) (g : T ⟶ Y)
    (z : intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj T.shape)) :
    (prodPosetalLift f g).fiber.app z = prod.lift (f.fiber.app z) (g.fiber.app z) := rfl

private lemma prodPosetalLift_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X Y T : PosetalDiagram.{w} C} (f : T ⟶ X) (g : T ⟶ Y) :
    prodPosetalLift f g ≫ (prodPosetalCone X Y).fst = f := by
  rw [prodPosetalCone_fst]
  have hb : (prodPosetalLift f g ≫ prodPosetalFst X Y).base = f.base := by
    apply FinBddDistLat.hom_ext; ext t; rfl
  refine PosetalDiagram.hom_ext hb ?_
  apply CategoryTheory.NatTrans.ext; funext z
  rw [CategoryTheory.NatTrans.comp_app, PosetalDiagram.comp_fiber,
    CategoryTheory.NatTrans.comp_app, CategoryTheory.NatTrans.comp_app,
    CategoryTheory.Functor.whiskerLeft_app, eqToHom_functor_app, eqToHom_functor_app,
    prodPosetalLift_fiber_app, prodPosetalFst_fiber_app]
  erw [← Category.assoc, prod.lift_fst]
  rfl

private lemma prodPosetalLift_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {X Y T : PosetalDiagram.{w} C} (f : T ⟶ X) (g : T ⟶ Y) :
    prodPosetalLift f g ≫ (prodPosetalCone X Y).snd = g := by
  rw [prodPosetalCone_snd]
  have hb : (prodPosetalLift f g ≫ prodPosetalSnd X Y).base = g.base := by
    apply FinBddDistLat.hom_ext; ext t; rfl
  refine PosetalDiagram.hom_ext hb ?_
  apply CategoryTheory.NatTrans.ext; funext z
  rw [CategoryTheory.NatTrans.comp_app, PosetalDiagram.comp_fiber,
    CategoryTheory.NatTrans.comp_app, CategoryTheory.NatTrans.comp_app,
    CategoryTheory.Functor.whiskerLeft_app, eqToHom_functor_app, eqToHom_functor_app,
    prodPosetalLift_fiber_app, prodPosetalSnd_fiber_app]
  erw [← Category.assoc, prod.lift_snd]
  rfl

/-- Explicit limit binary product cone in `PosetalDiagram.{w} C` using `prodPosetalDiagram X Y`. -/
noncomputable def isLimit_prodPosetalCone {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : PosetalDiagram.{w} C) : IsLimit (prodPosetalCone X Y) :=
  BinaryFan.IsLimit.mk (prodPosetalCone X Y)
    (fun f g ↦ prodPosetalLift f g)
    (fun f g ↦ prodPosetalLift_fst f g)
    (fun f g ↦ prodPosetalLift_snd f g)
    (fun {T} f g m hm₁ hm₂ ↦ by
      let m' : T ⟶ prodPosetalDiagram X Y := m
      have hm₁' : m' ≫ prodPosetalFst X Y = f := hm₁
      have hm₂' : m' ≫ prodPosetalSnd X Y = g := hm₂
      have hb : m'.base = prodBasePairing f.base g.base := by
        apply FinBddDistLat.hom_ext
        ext t
        refine Prod.ext ?_ ?_
        · exact congrArg (fun k : T ⟶ X ↦ k.base.hom t) hm₁'
        · exact congrArg (fun k : T ⟶ Y ↦ k.base.hom t) hm₂'
      refine PosetalDiagram.hom_ext hb ?_
      apply CategoryTheory.NatTrans.ext; funext z
      dsimp only [CategoryTheory.NatTrans.comp_app]
      rw [eqToHom_functor_app]
      have h1 := posetalHomApp_eq hm₁' z
      rw [PosetalDiagram.comp_fiber, CategoryTheory.NatTrans.comp_app,
        CategoryTheory.NatTrans.comp_app, CategoryTheory.Functor.whiskerLeft_app,
        eqToHom_functor_app, prodPosetalFst_fiber_app] at h1
      have h2 := posetalHomApp_eq hm₂' z
      rw [PosetalDiagram.comp_fiber, CategoryTheory.NatTrans.comp_app,
        CategoryTheory.NatTrans.comp_app, CategoryTheory.Functor.whiskerLeft_app,
        eqToHom_functor_app, prodPosetalSnd_fiber_app] at h2
      erw [← Category.assoc] at h1 h2
      have h1' := eqToHom_cancel_right_of_eq h1 (by rw [hb]; rfl)
      have h2' := eqToHom_cancel_right_of_eq h2 (by rw [hb]; rfl)
      exact prodPosetal_uniq_fiber hb (m'.fiber.app z) (f.fiber.app z) (g.fiber.app z) h1' h2')

/-- The image of `prodPosetalCone X Y` under `posetalToLabelled.{w} C` is a limit binary product
cone in `LabelledInterval.{w} C` (`prop:posdiagsubcatprodclosed`). -/
noncomputable def isLimit_map_prodPosetalCone {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] (X Y : PosetalDiagram.{w} C) :
    IsLimit ((posetalToLabelled.{w} C).mapCone (prodPosetalCone X Y)) :=
  let _ : PreservesLimitsOfShape (Discrete WalkingPair) (posetalToLabelled.{w} C) :=
    preservesLimitsOfShape_posetalToLabelled (Discrete WalkingPair) C
  isLimitOfPreserves (posetalToLabelled.{w} C) (isLimit_prodPosetalCone X Y)

/-- Any constant functor `J ⥤ C` at a terminal object is local (`prop:posdiagsubcatprodclosed`). -/
theorem isLocalFunctor_const_isTerminal {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {T : C} (hT : IsTerminal T) :
    IsLocalFunctor ((CategoryTheory.Functor.const J).obj T) := by
  rw [isLocalFunctor_iff]
  intro p a x b fst snd f f' _ _
  refine IsPullback.mk' ?_ ?_ ?_
  · exact hT.hom_ext _ _
  · intro _ _ _ _ _; exact hT.hom_ext _ _
  · intro W _ _ _; exact ⟨hT.from W, hT.hom_ext _ _, hT.hom_ext _ _⟩

/-- The terminal posetal diagram `(1, Δ_1)` over the one-element lattice `PUnit`
(`prop:posdiagsubcatprodclosed`). -/
@[expose] noncomputable def terminalPosetalDiagram (C : Type u) [Category.{v} C] [HasTerminal C] :
    PosetalDiagram.{w} C where
  shape := FinBddDistLat.of PUnit.{w + 1}
  fiber := (CategoryTheory.Functor.const _).obj (⊤_ C)
  isLocal := isLocalFunctor_const_isTerminal terminalIsTerminal

/-- `(1, Δ_1)` is terminal in `PosetalDiagram.{w} C` (`prop:posdiagsubcatprodclosed`). -/
noncomputable def isTerminal_terminalPosetalDiagram (C : Type u) [Category.{v} C]
    [HasTerminal C] : IsTerminal (terminalPosetalDiagram.{w} C) :=
  IsTerminal.ofUniqueHom
    (fun X ↦
      { base := FinBddDistLat.ofHom
          { toFun := fun _ ↦ PUnit.unit
            map_sup' := fun _ _ ↦ rfl
            map_inf' := fun _ _ ↦ rfl
            map_top' := rfl
            map_bot' := rfl }
        fiber :=
          { app := fun _ ↦ terminal.from _
            naturality := fun {_ _} _ ↦ terminal.hom_ext _ _ } })
    (fun X m ↦ PosetalDiagram.hom_ext (by ext _; rfl) (by
      apply CategoryTheory.NatTrans.ext; funext _; exact terminal.hom_ext _ _))

/-- `(posetalToLabelled.{w} C).obj (terminalPosetalDiagram.{w} C)` is terminal in
`LabelledInterval.{w} C` (`prop:posdiagsubcatprodclosed`). -/
noncomputable def isTerminal_map_terminalPosetalDiagram (C : Type u) [Category.{v} C]
    [HasTerminal C] :
    IsTerminal ((posetalToLabelled.{w} C).obj (terminalPosetalDiagram.{w} C)) :=
  IsTerminal.ofUniqueHom
    (fun X ↦
      toBunHom
        (FinPartOrd.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩)
        { app := fun _ ↦ terminal.from _
          naturality := fun {_ _} _ ↦ terminal.hom_ext _ _ })
    (fun X m ↦ IndexedBundle.hom_ext (by ext _; rfl) (by
      apply CategoryTheory.NatTrans.ext; funext _; exact terminal.hom_ext _ _))

/-- If `C` has finite products, then `PosetalDiagram.{w} C` has finite products
(`prop:posdiagsubcatprodclosed`). -/
instance hasFiniteProducts_posetalDiagram (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    HasFiniteProducts (PosetalDiagram.{w} C) :=
  have : HasBinaryProducts (PosetalDiagram.{w} C) :=
    hasLimitsOfShape_posetalDiagram (Discrete WalkingPair) C
  have : HasTerminal (PosetalDiagram.{w} C) :=
    hasLimitsOfShape_posetalDiagram (Discrete PEmpty.{1}) C
  hasFiniteProducts_of_has_binary_and_terminal

/-- If `C` has finite products, then `posetalToLabelled.{w} C` preserves finite products, showing
`PosetalDiagram.{w} C` is closed under finite products taken in `LabelledInterval.{w} C`
(`prop:posdiagsubcatprodclosed`). -/
theorem preservesFiniteProducts_posetalToLabelled (C : Type u) [Category.{v} C]
    [HasFiniteProducts C] :
    PreservesFiniteProducts (posetalToLabelled.{w} C) :=
  have : PreservesLimitsOfShape (Discrete WalkingPair) (posetalToLabelled.{w} C) :=
    preservesLimitsOfShape_posetalToLabelled (Discrete WalkingPair) C
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (posetalToLabelled.{w} C) :=
    preservesLimitsOfShape_posetalToLabelled (Discrete PEmpty.{1}) C
  PreservesFiniteProducts.of_preserves_binary_and_terminal (posetalToLabelled.{w} C)

end EqualizersAndProducts

section MainResult

/-- If `C` has all finite limits, then `PosetalDiagram.{w} C` has all finite limits
(`cor:mainresult`, proved from `prop:posdiagsubcateqclosed` and `prop:posdiagsubcatprodclosed`). -/
instance hasFiniteLimits_posetalDiagram (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    HasFiniteLimits (PosetalDiagram.{w} C) :=
  have : HasEqualizers (PosetalDiagram.{w} C) := hasEqualizers_posetalDiagram C
  have : HasFiniteProducts (PosetalDiagram.{w} C) := hasFiniteProducts_posetalDiagram C
  hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- If `C` has all finite limits, then the inclusion `posetalToLabelled.{w} C` preserves all
finite limits (`cor:mainresult`). -/
theorem preservesFiniteLimits_posetalToLabelled (C : Type u) [Category.{v} C]
    [HasFiniteLimits C] :
    PreservesFiniteLimits (posetalToLabelled.{w} C) :=
  have : HasEqualizers (PosetalDiagram.{w} C) := hasEqualizers_posetalDiagram C
  have : HasFiniteProducts (PosetalDiagram.{w} C) := hasFiniteProducts_posetalDiagram C
  have : PreservesLimitsOfShape WalkingParallelPair (posetalToLabelled.{w} C) :=
    preservesEqualizers_posetalToLabelled C
  have : PreservesFiniteProducts (posetalToLabelled.{w} C) :=
    preservesFiniteProducts_posetalToLabelled C
  preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts (posetalToLabelled.{w} C)

end MainResult

section NonVacuity

/-- Binary join on the four-element diamond lattice `{a < b, c < d}`. -/
@[expose] def diamondSup (x y : DiamondPoset) : DiamondPoset :=
  match x, y with
  | .a, z | z, .a => z
  | .d, _ | _, .d => .d
  | .b, .b => .b
  | .c, .c => .c
  | .b, .c | .c, .b => .d

/-- Binary meet on the four-element diamond lattice `{a < b, c < d}`. -/
@[expose] def diamondInf (x y : DiamondPoset) : DiamondPoset :=
  match x, y with
  | .a, _ | _, .a => .a
  | .d, z | z, .d => z
  | .b, .b => .b
  | .c, .c => .c
  | .b, .c | .c, .b => .a

/-- Distributive lattice structure on the four-element diamond poset `DiamondPoset`. -/
@[instance_reducible, expose]
def diamondDistribLattice : DistribLattice DiamondPoset where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := le_refl
  le_trans := @le_trans DiamondPoset _
  le_antisymm := @le_antisymm DiamondPoset _
  lt_iff_le_not_ge := @lt_iff_le_not_ge DiamondPoset _
  sup := diamondSup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z h₁ h₂ := by
    cases x <;> cases y <;> cases z <;> revert h₁ h₂ <;> decide
  inf := diamondInf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z h₁ h₂ := by
    cases x <;> cases y <;> cases z <;> revert h₁ h₂ <;> decide
  le_sup_inf x y z := by
    cases x <;> cases y <;> cases z <;> decide

/-- Bounded order structure on `DiamondPoset` with bottom `.a` and top `.d`. -/
@[instance_reducible, expose]
def diamondBoundedOrder : BoundedOrder DiamondPoset where
  top := .d
  bot := .a
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- `DiamondPoset` packaged as an object of `FinBddDistLat.{0}`. -/
@[expose] noncomputable def diamondFinBddDistLat : FinBddDistLat.{0} :=
  @FinBddDistLat.of DiamondPoset diamondDistribLattice diamondBoundedOrder DiamondPoset.instFintype

/-- The Section 2.1 diamond diagram `(DiamondPoset, exDiamondLocalFunctor)` packaged as an object
of `PosetalDiagram.{0} Type`. -/
@[expose] noncomputable def exDiamondPosetalDiagram : PosetalDiagram.{0} Type where
  shape := diamondFinBddDistLat
  fiber := exDiamondLocalFunctor
  isLocal := exDiamondLocalFunctor_isLocal

private def exDiamondConstTrueEndoNat :
    exDiamondLocalFunctor ⟶ exDiamondLocalFunctor where
  app z := ↾(match z with
    | ⟨.a, .c, _⟩ | ⟨.b, .d, _⟩ | ⟨.a, .d, _⟩ => fun _ ↦ true
    | _ => id)
  naturality {z₁ z₂} h := by
    rcases z₁ with ⟨x₁, x₂, hx⟩
    rcases z₂ with ⟨y₁, y₂, hy⟩
    have h₁ : x₁ ≤ y₁ := (Interval.le_iff.mp (leOfHom h)).1
    have h₂ : y₂ ≤ x₂ := (Interval.le_iff.mp (leOfHom h)).2
    ext u
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
      first
      | exact absurd hx (by decide) | exact absurd hy (by decide)
      | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
      | rfl

/-- Non-identity endomorphism of `exDiamondPosetalDiagram` sending every element in `[a, c]`,
`[b, d]`, and `[a, d]` to `true`. -/
noncomputable def exDiamondConstTrueEndo :
    exDiamondPosetalDiagram ⟶ exDiamondPosetalDiagram where
  base := 𝟙 exDiamondPosetalDiagram.shape
  fiber := exDiamondConstTrueEndoNat ≫
    eqToHom (by
      rw [CategoryTheory.Functor.map_id, intervalMapFunctor_id,
        CategoryTheory.Functor.id_comp]
      rfl)

private lemma posetalHomApp_eq_diamond {X Y : PosetalDiagram.{0} Type} {f g : X ⟶ Y}
    (h : f = g) (z : intervalPoset.{0} ((forget₂ FinBddDistLat.{0} FinPartOrd.{0}).obj X.shape)) :
    f.fiber.app z = g.fiber.app z ≫ eqToHom (by rw [h]) := by
  subst h; simp only [CategoryTheory.eqToHom_refl, Category.comp_id]

private lemma eq_of_eqToHom_eq_comp_eqToHom {C : Type u} [Category.{v} C]
    {a b c : C} {h₁ : a = b} {h₂ : a = c} {h₃ : c = b} {f : a ⟶ a}
    (H : eqToHom h₁ = (f ≫ eqToHom h₂) ≫ eqToHom h₃) : 𝟙 a = f := by
  subst h₂ h₃; simpa using H

private lemma exDiamond_id_ne_constTrue :
    𝟙 exDiamondPosetalDiagram ≠ exDiamondConstTrueEndo := by
  intro h
  let z : intervalPoset.{0} ((forget₂ FinBddDistLat.{0} FinPartOrd.{0}).obj
      exDiamondPosetalDiagram.shape) := (⟨.a, .d, by decide⟩ : Interval DiamondPoset)
  have hfa := posetalHomApp_eq_diamond h z
  let idD : PosetalDiagram.Hom exDiamondPosetalDiagram exDiamondPosetalDiagram :=
    𝟙 exDiamondPosetalDiagram
  have hid : idD.fiber.app z = eqToHom (by
      rw [PosetalDiagram.id_base, CategoryTheory.Functor.map_id,
        intervalMapFunctor_id, CategoryTheory.Functor.id_comp]) := by
    rw [PosetalDiagram.id_fiber, eqToHom_functor_app]
  have hco : exDiamondConstTrueEndo.fiber.app z =
      exDiamondConstTrueEndoNat.app ⟨.a, .d, by decide⟩ ≫ eqToHom rfl := by
    dsimp only [exDiamondConstTrueEndo]
    erw [CategoryTheory.NatTrans.comp_app, eqToHom_functor_app]
    rfl
  rw [hid, hco] at hfa
  have hfa' : (𝟙 Bool : Bool ⟶ Bool) =
      exDiamondConstTrueEndoNat.app ⟨.a, .d, by decide⟩ :=
    eq_of_eqToHom_eq_comp_eqToHom hfa
  exact Bool.false_ne_true (congrArg (fun f : Bool ⟶ Bool ↦ f false) hfa')

/-- Joint non-vacuity check on `Type`: `PosetalDiagram.{0} Type` admits all finite limits and
`posetalToLabelled.{0} Type` preserves them, witnessed jointly on the non-degenerate diamond
diagram `exDiamondPosetalDiagram` (distinct fiber cardinalities `1` and `2`, non-trivial parallel
endomorphisms `𝟙 ≠ exDiamondConstTrueEndo`, non-trivial equalizer, and product shape of
cardinality `16`). -/
theorem exDiamond_nonvacuity_finiteLimits :
    HasFiniteLimits (PosetalDiagram.{0} Type) ∧
      PreservesFiniteLimits (posetalToLabelled.{0} Type) ∧
      (𝟙 exDiamondPosetalDiagram ≠ exDiamondConstTrueEndo) ∧
      Fintype.card (prodPosetalDiagram exDiamondPosetalDiagram exDiamondPosetalDiagram).shape = 16 ∧
      Nonempty (equalizer (𝟙 exDiamondPosetalDiagram) exDiamondConstTrueEndo ⟶
        exDiamondPosetalDiagram) := by
  refine ⟨inferInstance, preservesFiniteLimits_posetalToLabelled Type,
    exDiamond_id_ne_constTrue, ?_, ?_⟩
  · have h4 : Fintype.card DiamondPoset = 4 := by
      rw [Fintype.card_congr
        ⟨fun | .a => (0 : Fin 4) | .b => 1 | .c => 2 | .d => 3,
         fun | 0 => .a | 1 => .b | 2 => .c | 3 => .d,
         fun x ↦ by cases x <;> rfl,
         fun i ↦ by fin_cases i <;> rfl⟩, Fintype.card_fin]
    change Fintype.card (DiamondPoset × DiamondPoset) = 16
    rw [Fintype.card_prod, h4]
  · exact ⟨equalizer.ι _ _⟩

end NonVacuity

end Papers.arxiv_2305_11637
