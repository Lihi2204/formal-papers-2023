module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Fernández Vilaboa, Ramón
   González Rodríguez, Brais Ramos Pérez, "Categorical isomorphisms for Hopf braces",
   arXiv:2311.05235 (v1), https://arxiv.org/abs/2311.05235v1, DOI:
   https://doi.org/10.15672/hujms.1511335. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2311_05235.Defs

import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linearized Skew Brace Example on `ZMod 4` in `ModuleCat ℚ`

This file constructs a non-degenerate 4-dimensional finite cocommutative brace triple in
`ModuleCat.{0} ℚ` arising from the linearization of the non-trivial skew brace `(ZMod 4, +, ∘)`,
illustrating the skew brace linearization motivation of the Introduction of `arXiv:2311.05235v1`
under standard Lean axioms.

First, we show that any braided strong monoidal functor `F : C ⥤ D` pushes forward brace triples
(`BraceTriple.mapBraidedFunctor`) while preserving cocommutativity. Next, we construct the
set-theoretic brace triple `zmod4TypeBraceTriple : BraceTriple (Type 0)` on
`Multiplicative (ZMod 4)` with action `γ(x, y) = (1 + 2x)y` and second-group inversion `T = id`
(corresponding to the Klein four-group circle operation `x ∘ y = x + (1 + 2x)y`). Finally,
pushing forward along the braided monoidal free module functor `ModuleCat.free ℚ` yields
`zmod4RatBraceTriple` and its finite cocommutative packaging
`zmod4RatCocBraceTripleFinite : CocBraceTripleFinite (ModuleCat.{0} ℚ)`, with explicit separation
proofs showing `hopf.mul ≠ mulBT`, `hopf.antipode ≠ braceAntipode`, and non-trivial brace action
`gamma`.

## Main declarations

* `Papers.arxiv_2311_05235.BraceTriple.mapBraidedFunctor`: pushforward of a `BraceTriple C`
  along a braided strong monoidal functor `F : C ⥤ D`, preserving cocommutativity.
* `Papers.arxiv_2311_05235.zmod4TypeBraceTriple`: set-theoretic cocommutative brace triple on
  `Multiplicative (ZMod 4)` in `Type 0`.
* `Papers.arxiv_2311_05235.isFiniteObj_free`: free `R`-modules on finite types are finite
  (`HasLeftDual`) objects in `ModuleCat R`.
* `Papers.arxiv_2311_05235.zmod4RatBraceTriple`,
  `Papers.arxiv_2311_05235.zmod4RatCocBraceTripleFinite`: the 4-dimensional linearized skew
  brace in `ModuleCat.{0} ℚ` as a finite cocommutative brace triple.
* `Papers.arxiv_2311_05235.zmod4RatBraceTriple_mul_ne_mulBT`,
  `Papers.arxiv_2311_05235.zmod4RatBraceTriple_antipode_ne_braceAntipode`,
  `Papers.arxiv_2311_05235.zmod4RatBraceTriple_gamma_ne_trivial`: explicit non-degeneracy
  theorems witnessing distinct multiplications, distinct antipodes, and a non-trivial brace
  action.

## Source correspondence

* `main.tex` (`arXiv:2311.05235v1`):
  - Introduction, `\label{ccskewbraces}` (linearization of skew braces into cocommutative Hopf
    braces) and Section 2, `\label{BTdef}`: `BraceTriple.mapBraidedFunctor`,
    `zmod4TypeBraceTriple`, `zmod4RatBraceTriple`, `zmod4RatCocBraceTripleFinite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05235

open CategoryTheory MonoidalCategory BraidedCategory
open MonObj ComonObj BimonObj HopfObj

/-! ### Pushforward of brace triples along braided strong monoidal functors -/

namespace BraceTriple

section MapBraidedFunctor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [BraidedCategory D]

private lemma isComonHom_laxMonoidal_μ (F : C ⥤ D) [F.Braided] (A B : C)
    [ComonObj A] [ComonObj B] :
    let _ : ComonObj (F.obj A) := Functor.obj.instComonObj A F
    let _ : ComonObj (F.obj B) := Functor.obj.instComonObj B F
    let _ : ComonObj (F.obj (A ⊗ B)) := Functor.obj.instComonObj (A ⊗ B) F
    IsComonHom (Functor.LaxMonoidal.μ F A B) := by
  let _ : ComonObj (F.obj A) := Functor.obj.instComonObj A F
  let _ : ComonObj (F.obj B) := Functor.obj.instComonObj B F
  let _ : ComonObj (F.obj (A ⊗ B)) := Functor.obj.instComonObj (A ⊗ B) F
  refine { hom_counit := ?_, hom_comul := ?_ }
  · change Functor.LaxMonoidal.μ F A B ≫ (F.map ε[A ⊗ B] ≫ Functor.OplaxMonoidal.η F) =
      ((F.map ε[A] ≫ Functor.OplaxMonoidal.η F) ⊗ₘ
        (F.map ε[B] ≫ Functor.OplaxMonoidal.η F)) ≫ (λ_ (𝟙_ D)).hom
    rw [Comon.tensorObj_counit, F.map_comp, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.map_leftUnitor_assoc,
      Functor.Monoidal.μ_δ_assoc]
    simp [tensorHom_def]
  · rw [Comon.tensorObj_comul, Category.assoc]
    change Functor.LaxMonoidal.μ F A B ≫
        (F.map Δ[A ⊗ B] ≫ Functor.OplaxMonoidal.δ F (A ⊗ B) (A ⊗ B)) =
      ((F.map Δ[A] ≫ Functor.OplaxMonoidal.δ F A A) ⊗ₘ
        (F.map Δ[B] ≫ Functor.OplaxMonoidal.δ F B B)) ≫
        tensorμ (F.obj A) (F.obj A) (F.obj B) (F.obj B) ≫
        (Functor.LaxMonoidal.μ F A B ⊗ₘ Functor.LaxMonoidal.μ F A B)
    rw [← cancel_mono (Functor.LaxMonoidal.μ F (A ⊗ B) (A ⊗ B))]
    simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id, Comon.tensorObj_comul,
      F.map_comp, tensorμ_comp_μ_tensorHom_μ_comp_μ]
    rw [tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id,
      Functor.LaxMonoidal.μ_natural_assoc]

/-- Pushforward of a brace triple `H : BraceTriple C` along a braided strong monoidal functor
`F : C ⥤ D`, equipping `F.obj H.X` with `F.hopfObj H.X`, action
`LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma`, and second antipode `F.map H.braceAntipode`. -/
@[expose]
noncomputable def mapBraidedFunctor (F : C ⥤ D) [F.Braided] (H : BraceTriple C) :
    BraceTriple D :=
  let _ : HopfObj H.X := H.hopf
  { X := F.obj H.X
    hopf := F.hopfObj H.X
    gamma := Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma
    braceAntipode := F.map H.braceAntipode
    isIso_antipode := by
      let _ : IsIso H.hopf.antipode := H.isIso_antipode
      change IsIso (F.map H.hopf.antipode)
      infer_instance
    gamma_braiding_comul := by
      change (F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ▷ F.obj H.X ≫
          (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).hom ≫
          F.obj H.X ◁ (β_ (F.obj H.X) (F.obj H.X)).hom ≫
          (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).inv ≫
          (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ▷ F.obj H.X =
        ((F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ≫
            (β_ (F.obj H.X) (F.obj H.X)).hom) ▷ F.obj H.X ≫
          (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).hom ≫
          F.obj H.X ◁ (β_ (F.obj H.X) (F.obj H.X)).hom ≫
          (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).inv ≫
          (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ▷ F.obj H.X
      have hmid :
          Functor.OplaxMonoidal.δ F H.X H.X ▷ F.obj H.X ≫
            (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).hom ≫
            F.obj H.X ◁ (β_ (F.obj H.X) (F.obj H.X)).hom ≫
            (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).inv ≫
            (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ▷ F.obj H.X =
          Functor.LaxMonoidal.μ F (H.X ⊗ H.X) H.X ≫
            F.map ((α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).hom ≫
              (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X) ≫
            Functor.OplaxMonoidal.δ F H.X H.X := by
        simp only [F.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft,
          Functor.map_braiding, Functor.Monoidal.map_associator_inv,
          Functor.Monoidal.map_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          comp_whiskerRight, Category.assoc]
        simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
          Functor.Monoidal.μ_δ, Category.comp_id]
      have hbr :
          Functor.OplaxMonoidal.δ F H.X H.X ≫ (β_ (F.obj H.X) (F.obj H.X)).hom =
            F.map (β_ H.X H.X).hom ≫ Functor.OplaxMonoidal.δ F H.X H.X := by
        rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
          Category.comp_id]
      rw [comp_whiskerRight_assoc, hmid, Category.assoc (F.map H.hopf.comul), hbr,
        ← F.map_comp_assoc, comp_whiskerRight_assoc, hmid,
        Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
        ← F.map_comp_assoc, ← F.map_comp_assoc, H.gamma_braiding_comul]
    isComonHom_gamma := by
      let _ : ComonObj (F.obj H.X) := Functor.obj.instComonObj H.X F
      let _ : ComonObj (F.obj (H.X ⊗ H.X)) := Functor.obj.instComonObj (H.X ⊗ H.X) F
      have hμ : IsComonHom (Functor.LaxMonoidal.μ F H.X H.X) := isComonHom_laxMonoidal_μ F H.X H.X
      have hγ : IsComonHom H.gamma := H.isComonHom_gamma
      infer_instance
    gamma_mul := by
      change F.obj H.X ◁ (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.hopf.mul) ≫
          (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) =
        (F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ▷ (F.obj H.X ⊗ F.obj H.X) ≫
          tensorμ (F.obj H.X) (F.obj H.X) (F.obj H.X) (F.obj H.X) ≫
          ((Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ⊗ₘ
            (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma)) ≫
          (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.hopf.mul)
      have hlhs :
          F.obj H.X ◁ (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.hopf.mul) ≫
            (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) =
          F.obj H.X ◁ Functor.LaxMonoidal.μ F H.X H.X ≫
            Functor.LaxMonoidal.μ F H.X (H.X ⊗ H.X) ≫ F.map (H.X ◁ H.hopf.mul ≫ H.gamma) := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
          F.map_comp]
      rw [hlhs, H.gamma_mul]
      rw [← tensorHom_comp_tensorHom, Category.assoc,
        Functor.LaxMonoidal.μ_natural_assoc, tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc]
      rw [tensorHom_def (Functor.LaxMonoidal.μ F H.X H.X) (Functor.LaxMonoidal.μ F H.X H.X),
        Category.assoc, ← comp_whiskerRight_assoc, Category.assoc, Functor.Monoidal.δ_μ,
        Category.comp_id, ← whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_left_assoc]
      simp only [F.map_comp]
    gamma_gamma := by
      change F.obj H.X ◁ (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ≫
          (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) =
        (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).inv ≫
          ((F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ▷ F.obj H.X ≫
            (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).hom ≫
            F.obj H.X ◁ (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ≫
            (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.hopf.mul)) ▷ F.obj H.X ≫
          (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma)
      have hmulBT :
          (F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ▷ F.obj H.X ≫
            (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).hom ≫
            F.obj H.X ◁ (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ≫
            (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.hopf.mul) =
          Functor.LaxMonoidal.μ F H.X H.X ≫
            F.map (H.hopf.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.hopf.mul) := by
        simp only [F.map_comp, Functor.Monoidal.map_whiskerRight,
          Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft,
          MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        simp only [Functor.Monoidal.μ_δ_assoc]
      rw [hmulBT, comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
        ← F.map_comp, ← Functor.LaxMonoidal.associativity_inv_assoc,
        ← F.map_comp, ← H.gamma_gamma, F.map_comp, MonoidalCategory.whiskerLeft_comp_assoc,
        Functor.LaxMonoidal.μ_natural_right_assoc]
    one_gamma := by
      change (Functor.LaxMonoidal.ε F ≫ F.map H.hopf.one) ▷ F.obj H.X ≫
          (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) = (λ_ (F.obj H.X)).hom
      rw [comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp,
        H.one_gamma, Functor.LaxMonoidal.left_unitality]
    isIso_braceAntipode := by
      let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
      infer_instance
    braceAntipode_comul := by
      change F.map H.braceAntipode ≫ (F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) =
        (F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ≫
          (F.map H.braceAntipode ⊗ₘ F.map H.braceAntipode) ≫
          (β_ (F.obj H.X) (F.obj H.X)).hom
      rw [← F.map_comp_assoc, H.braceAntipode_comul]
      simp only [F.map_comp, Category.assoc, Functor.OplaxMonoidal.δ_natural_assoc,
        Functor.map_braiding, Functor.Monoidal.μ_δ, Category.comp_id]
    braceAntipode_counit := by
      change F.map H.braceAntipode ≫ (F.map H.hopf.counit ≫ Functor.OplaxMonoidal.η F) =
        F.map H.hopf.counit ≫ Functor.OplaxMonoidal.η F
      rw [← F.map_comp_assoc, H.braceAntipode_counit]
    mul_gamma_braceAntipode_comul := by
      change (F.map H.braceAntipode ≫ (F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X)) ▷
            F.obj H.X ≫
          (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).hom ≫
          F.obj H.X ◁ (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ≫
          (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.hopf.mul) =
        ((F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ≫
            (F.map H.braceAntipode ⊗ₘ F.map H.braceAntipode)) ▷ F.obj H.X ≫
          (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).hom ≫
          F.obj H.X ◁ (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ≫
          (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.hopf.mul)
      have htail :
          Functor.OplaxMonoidal.δ F H.X H.X ▷ F.obj H.X ≫
            (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).hom ≫
            F.obj H.X ◁ (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ≫
            (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.hopf.mul) =
          Functor.LaxMonoidal.μ F (H.X ⊗ H.X) H.X ≫
            F.map ((α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.hopf.mul) := by
        simp only [F.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
        simp only [Functor.Monoidal.μ_δ_assoc]
      rw [← F.map_comp_assoc, comp_whiskerRight_assoc, htail,
        Category.assoc, Functor.OplaxMonoidal.δ_natural, ← F.map_comp_assoc,
        comp_whiskerRight_assoc, htail,
        Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
        ← F.map_comp, ← F.map_comp, H.mul_gamma_braceAntipode_comul]
    comul_whiskerLeft_braceAntipode_gamma := by
      change (F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ≫
          F.obj H.X ◁ F.map H.braceAntipode ≫
          Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma = F.map H.hopf.antipode
      rw [Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.δ_μ_assoc,
        ← F.map_comp, ← F.map_comp, H.comul_whiskerLeft_braceAntipode_gamma]
    comul_whiskerRight_braceAntipode_gamma := by
      let _ : IsIso H.hopf.antipode := H.isIso_antipode
      change (F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ≫
          F.map H.braceAntipode ▷ F.obj H.X ≫
          Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma =
        F.map H.braceAntipode ≫ inv (F.map H.hopf.antipode)
      rw [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.δ_μ_assoc,
        ← F.map_comp, ← F.map_comp, H.comul_whiskerRight_braceAntipode_gamma, F.map_comp,
        Functor.map_inv] }

@[simp]
lemma mapBraidedFunctor_X (F : C ⥤ D) [F.Braided] (H : BraceTriple C) :
    (H.mapBraidedFunctor F).X = F.obj H.X := by rfl

@[simp]
lemma mapBraidedFunctor_hopf (F : C ⥤ D) [F.Braided] (H : BraceTriple C) :
    (H.mapBraidedFunctor F).hopf = (let _ : HopfObj H.X := H.hopf; F.hopfObj H.X) := by rfl

@[simp]
lemma mapBraidedFunctor_gamma (F : C ⥤ D) [F.Braided] (H : BraceTriple C) :
    (H.mapBraidedFunctor F).gamma = Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma := by rfl

@[simp]
lemma mapBraidedFunctor_braceAntipode (F : C ⥤ D) [F.Braided] (H : BraceTriple C) :
    (H.mapBraidedFunctor F).braceAntipode = F.map H.braceAntipode := by rfl

/-- The modified multiplication `mulBT` commutes with pushforward along a braided strong monoidal
functor `F`. -/
@[simp]
lemma mapBraidedFunctor_mulBT (F : C ⥤ D) [F.Braided] (H : BraceTriple C) :
    (H.mapBraidedFunctor F).mulBT = Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.mulBT := by
  let _ : HopfObj H.X := H.hopf
  rw [BraceTriple.mulBT_def, BraceTriple.mulBT_def]
  change (F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ▷ F.obj H.X ≫
      (α_ (F.obj H.X) (F.obj H.X) (F.obj H.X)).hom ≫
      F.obj H.X ◁ (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.gamma) ≫
      (Functor.LaxMonoidal.μ F H.X H.X ≫ F.map H.hopf.mul) =
    Functor.LaxMonoidal.μ F H.X H.X ≫
      F.map (H.hopf.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.hopf.mul)
  simp only [F.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_whiskerLeft, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  simp only [Functor.Monoidal.μ_δ_assoc]

/-- Pushing forward a cocommutative brace triple along a braided strong monoidal functor yields a
cocommutative brace triple. -/
theorem isCocommutative_mapBraidedFunctor (F : C ⥤ D) [F.Braided] (H : BraceTriple C)
    (hH : H.isCocommutative) : (H.mapBraidedFunctor F).isCocommutative := by
  let _ : HopfObj H.X := H.hopf
  let _ : IsCommComonObj H.X := (isCocommutative_iff H).mp hH
  rw [isCocommutative_iff]
  refine @IsCommComonObj.mk D _ _ _ (F.obj H.X) (Functor.obj.instComonObj H.X F) ?_
  change (F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X) ≫
      (β_ (F.obj H.X) (F.obj H.X)).hom =
    F.map H.hopf.comul ≫ Functor.OplaxMonoidal.δ F H.X H.X
  have hbr :
      Functor.OplaxMonoidal.δ F H.X H.X ≫ (β_ (F.obj H.X) (F.obj H.X)).hom =
        F.map (β_ H.X H.X).hom ≫ Functor.OplaxMonoidal.δ F H.X H.X := by
    rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  rw [Category.assoc, hbr, ← F.map_comp_assoc, IsCommComonObj.comul_comm]

end MapBraidedFunctor

end BraceTriple

/-! ### Set-theoretic skew brace on `ZMod 4` in `Type 0` -/

/-- The non-trivial skew brace action `γ(x, y) = (1 + 2x)y` on `ZMod 4`. -/
def skewGammaZMod4 (x y : ZMod 4) : ZMod 4 :=
  (1 + 2 * x) * y

@[simp]
lemma skewGammaZMod4_apply (x y : ZMod 4) : skewGammaZMod4 x y = (1 + 2 * x) * y := by rfl

/-- The second group operation `x ∘ y = x + (1 + 2x)y` on `ZMod 4` (isomorphic to the Klein
four-group `ℤ/2ℤ × ℤ/2ℤ`). -/
def skewCircleZMod4 (x y : ZMod 4) : ZMod 4 :=
  x + skewGammaZMod4 x y

@[simp]
lemma skewCircleZMod4_apply (x y : ZMod 4) :
    skewCircleZMod4 x y = x + (1 + 2 * x) * y := by rfl

private lemma skewGammaZMod4_diag (x : ZMod 4) : skewGammaZMod4 x x = -x := by
  fin_cases x <;> decide

/-- Internal group object structure on `Multiplicative (ZMod 4)` in `Type 0` representing the
cyclic additive group `(ZMod 4, 0, +, -)`. -/
@[instance_reducible]
def zmod4GrpObj : GrpObj (Multiplicative (ZMod 4)) where
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  one_mul := ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, x⟩ ↦ one_mul x
  mul_one := ConcreteCategory.hom_ext _ _ fun ⟨x, ⟨⟩⟩ ↦ mul_one x
  mul_assoc := ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, z⟩ ↦ mul_assoc x y z
  inv := ↾fun x ↦ x⁻¹
  left_inv := ConcreteCategory.hom_ext _ _ fun x ↦ inv_mul_cancel x
  right_inv := ConcreteCategory.hom_ext _ _ fun x ↦ mul_inv_cancel x

/-- Cartesian Hopf object structure on `Multiplicative (ZMod 4)` in `Type 0`. -/
@[expose, instance_reducible]
noncomputable def zmod4TypeHopfObj : HopfObj (Multiplicative (ZMod 4)) :=
  let _ : GrpObj (Multiplicative (ZMod 4)) := zmod4GrpObj
  GrpObj.cartesianHopfObj (Multiplicative (ZMod 4))

private lemma zmod4TypeHopfObj_antipode_comp_self :
    zmod4TypeHopfObj.antipode ≫ zmod4TypeHopfObj.antipode =
      𝟙 (Multiplicative (ZMod 4)) :=
  ConcreteCategory.hom_ext _ _ fun x ↦ inv_inv x

/-- Set-theoretic brace triple on `Multiplicative (ZMod 4)` in `Type 0` encoding the skew brace
`(ZMod 4, +, ∘)` with action `skewGammaZMod4` and involutive circle-antipode `id`. -/
@[expose]
noncomputable def zmod4TypeBraceTriple : BraceTriple (Type 0) where
  X := Multiplicative (ZMod 4)
  hopf := zmod4TypeHopfObj
  gamma := ↾fun p : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ↦
    Multiplicative.ofAdd (skewGammaZMod4 (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2))
  braceAntipode := 𝟙 (Multiplicative (ZMod 4))
  isIso_antipode := by
    exact ⟨⟨zmod4TypeHopfObj.antipode,
      zmod4TypeHopfObj_antipode_comp_self, zmod4TypeHopfObj_antipode_comp_self⟩⟩
  gamma_braiding_comul := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl
  isComonHom_gamma := by
    let _ : ComonObj (Multiplicative (ZMod 4)) := zmod4TypeHopfObj.toComonObj
    exact { hom_counit := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl
            hom_comul := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl }
  gamma_mul := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, y, z⟩ ↦ ?_
    change Multiplicative.ofAdd (skewGammaZMod4 (Multiplicative.toAdd x)
        (Multiplicative.toAdd y + Multiplicative.toAdd z)) =
      Multiplicative.ofAdd (skewGammaZMod4 (Multiplicative.toAdd x) (Multiplicative.toAdd y) +
        skewGammaZMod4 (Multiplicative.toAdd x) (Multiplicative.toAdd z))
    simp only [skewGammaZMod4_apply]
    congr 1
    ring
  gamma_gamma := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, y, z⟩ ↦ ?_
    change Multiplicative.ofAdd (skewGammaZMod4 (Multiplicative.toAdd x)
        (skewGammaZMod4 (Multiplicative.toAdd y) (Multiplicative.toAdd z))) =
      Multiplicative.ofAdd (skewGammaZMod4 (Multiplicative.toAdd x +
        skewGammaZMod4 (Multiplicative.toAdd x) (Multiplicative.toAdd y))
        (Multiplicative.toAdd z))
    simp only [skewGammaZMod4_apply]
    congr 1
    ring
  one_gamma := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨⟩, x⟩ ↦ ?_
    change Multiplicative.ofAdd (skewGammaZMod4 0 (Multiplicative.toAdd x)) = x
    simp
  isIso_braceAntipode := inferInstance
  braceAntipode_comul := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  braceAntipode_counit := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  mul_gamma_braceAntipode_comul := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl
  comul_whiskerLeft_braceAntipode_gamma := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change Multiplicative.ofAdd (skewGammaZMod4 (Multiplicative.toAdd x)
      (Multiplicative.toAdd x)) = Multiplicative.ofAdd (-Multiplicative.toAdd x)
    rw [skewGammaZMod4_diag]
  comul_whiskerRight_braceAntipode_gamma := by
    let _ : IsIso zmod4TypeHopfObj.antipode :=
      ⟨⟨zmod4TypeHopfObj.antipode,
        zmod4TypeHopfObj_antipode_comp_self, zmod4TypeHopfObj_antipode_comp_self⟩⟩
    have hinv : inv zmod4TypeHopfObj.antipode = zmod4TypeHopfObj.antipode :=
      IsIso.inv_eq_of_hom_inv_id zmod4TypeHopfObj_antipode_comp_self
    rw [hinv, Category.id_comp]
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change Multiplicative.ofAdd (skewGammaZMod4 (Multiplicative.toAdd x)
      (Multiplicative.toAdd x)) = Multiplicative.ofAdd (-Multiplicative.toAdd x)
    rw [skewGammaZMod4_diag]

/-- The set-theoretic brace triple `zmod4TypeBraceTriple` is cocommutative. -/
theorem zmod4TypeBraceTriple_isCocommutative : zmod4TypeBraceTriple.isCocommutative := by
  rw [BraceTriple.isCocommutative_iff]
  exact @IsCommComonObj.mk (Type 0) _ _ _ (Multiplicative (ZMod 4))
    zmod4TypeHopfObj.toComonObj (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-! ### Braided strong monoidal and finite-duality API for `ModuleCat.free` -/

section ModuleCatFree

universe u

/-- For any commutative ring `R`, the free module functor `ModuleCat.free R : Type u ⥤ ModuleCat R`
is a braided strong monoidal functor. -/
@[instance_reducible]
noncomputable def moduleCatFreeBraided (R : Type u) [CommRing R] :
    (ModuleCat.free R).Braided where
  braided X Y := by
    rw [← cancel_epi (Functor.OplaxMonoidal.δ (ModuleCat.free R) X Y)]
    apply ModuleCat.free_hom_ext
    rintro ⟨x, y⟩
    simp
    rfl

/-- Self-dual exact pairing on `(ModuleCat.free R).obj G` for any commutative ring `R` and finite
decidable type `G`, given by the diagonal basis coevaluation `∑ g, e_g ⊗ e_g` and Kronecker
delta evaluation `e_g ⊗ e_h ↦ δ_{g,h}`. -/
@[instance_reducible]
noncomputable def exactPairingFree (R : Type u) [CommRing R] (G : Type u)
    [Fintype G] [DecidableEq G] :
    ExactPairing ((ModuleCat.free R).obj G) ((ModuleCat.free R).obj G) where
  coevaluation' :=
    let T : ModuleCat.{u} R := (ModuleCat.free R).obj G ⊗ (ModuleCat.free R).obj G
    ModuleCat.ofHom (LinearMap.toSpanSingleton R T
      (∑ g : G, ModuleCat.freeMk g ⊗ₜ[R] ModuleCat.freeMk g))
  evaluation' :=
    Functor.LaxMonoidal.μ (ModuleCat.free R) G G ≫
      ModuleCat.freeDesc (↾fun p : G × G ↦ if p.1 = p.2 then (1 : R) else 0)
  coevaluation_evaluation' := by
    set M : ModuleCat.{u} R := (ModuleCat.free R).obj G
    rw [← cancel_epi (ρ_ M).inv]
    apply ModuleCat.free_hom_ext
    intro h
    rw [Iso.inv_hom_id_assoc]
    simp only [ConcreteCategory.comp_apply]
    rw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.ofHom_apply, LinearMap.toSpanSingleton_apply, one_smul]
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    have hterm : ∀ g : G,
        ((Functor.LaxMonoidal.μ (ModuleCat.free R) G G ≫
            ModuleCat.freeDesc (M := 𝟙_ (ModuleCat.{u} R))
              (↾fun p : G × G ↦ if p.1 = p.2 then (1 : R) else 0)) ▷
              (ModuleCat.free R).obj G)
          (((α_ ((ModuleCat.free R).obj G) ((ModuleCat.free R).obj G)
              ((ModuleCat.free R).obj G)).inv)
            (ModuleCat.freeMk h ⊗ₜ[R] (ModuleCat.freeMk g ⊗ₜ[R] ModuleCat.freeMk g))) =
        if h = g then (1 : R) ⊗ₜ[R] ModuleCat.freeMk g else 0 := by
      intro g
      rw [ModuleCat.MonoidalCategory.associator_inv_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply]
      simp only [ConcreteCategory.comp_apply]
      rw [ModuleCat.free_μ_freeMk_tmul_freeMk, ModuleCat.freeDesc_apply]
      dsimp
      split_ifs
      · rfl
      · exact TensorProduct.zero_tmul _ _
    simp_rw [hterm]
    simp
  evaluation_coevaluation' := by
    set M : ModuleCat.{u} R := (ModuleCat.free R).obj G
    rw [← cancel_epi (λ_ M).inv]
    apply ModuleCat.free_hom_ext
    intro h
    rw [Iso.inv_hom_id_assoc]
    simp only [ConcreteCategory.comp_apply]
    rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.ofHom_apply, LinearMap.toSpanSingleton_apply, one_smul]
    rw [TensorProduct.sum_tmul, map_sum, map_sum]
    have hterm : ∀ g : G,
        ((ModuleCat.free R).obj G ◁ (Functor.LaxMonoidal.μ (ModuleCat.free R) G G ≫
            ModuleCat.freeDesc (M := 𝟙_ (ModuleCat.{u} R))
              (↾fun p : G × G ↦ if p.1 = p.2 then (1 : R) else 0)))
          (((α_ ((ModuleCat.free R).obj G) ((ModuleCat.free R).obj G)
              ((ModuleCat.free R).obj G)).hom)
            ((ModuleCat.freeMk g ⊗ₜ[R] ModuleCat.freeMk g) ⊗ₜ[R] ModuleCat.freeMk h)) =
        if g = h then ModuleCat.freeMk g ⊗ₜ[R] (1 : R) else 0 := by
      intro g
      rw [ModuleCat.MonoidalCategory.associator_hom_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply]
      simp only [ConcreteCategory.comp_apply]
      rw [ModuleCat.free_μ_freeMk_tmul_freeMk, ModuleCat.freeDesc_apply]
      dsimp
      split_ifs
      · rfl
      · exact TensorProduct.tmul_zero _ _
    simp_rw [hterm]
    simp

/-- For any commutative ring `R` and finite type `G`, the free `R`-module
`(ModuleCat.free R).obj G` is a finite object (`HasLeftDual`) in `ModuleCat R`. -/
theorem isFiniteObj_free (R : Type u) [CommRing R] (G : Type u) [Finite G] :
    IsFiniteObj ((ModuleCat.free R).obj G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [isFiniteObj_iff]
  exact ⟨@HasLeftDual.mk _ _ _ _ ((ModuleCat.free R).obj G) (exactPairingFree R G)⟩

private lemma freeMk_injective {R : Type u} [CommRing R] [Nontrivial R] {X : Type u} :
    Function.Injective (ModuleCat.freeMk (R := R) (X := X)) := by
  classical
  intro x y hxy
  have h1 := congrArg
    (ModuleCat.freeDesc (R := R) (M := 𝟙_ (ModuleCat.{u} R))
      (↾fun z : X ↦ if z = x then (1 : R) else 0)) hxy
  simp only [ModuleCat.freeDesc_apply] at h1
  change (if x = x then (1 : R) else 0) = (if y = x then (1 : R) else 0) at h1
  simp only [↓reduceIte] at h1
  by_cases hyx : y = x
  · exact hyx.symm
  · simp only [hyx, ↓reduceIte] at h1
    exact False.elim (one_ne_zero h1)

end ModuleCatFree

/-! ### 4-dimensional linearized skew brace in `ModuleCat.{0} ℚ` -/

/-- The 4-dimensional linearized skew brace on `ℚ[Multiplicative (ZMod 4)]` in `ModuleCat.{0} ℚ`,
obtained by pushing `zmod4TypeBraceTriple` forward along `ModuleCat.free ℚ`. -/
@[expose]
noncomputable def zmod4RatBraceTriple : BraceTriple (ModuleCat.{0} ℚ) :=
  let _ : (ModuleCat.free ℚ).Braided := moduleCatFreeBraided ℚ
  zmod4TypeBraceTriple.mapBraidedFunctor (ModuleCat.free ℚ)

@[simp]
lemma zmod4RatBraceTriple_X :
    zmod4RatBraceTriple.X = (ModuleCat.free ℚ).obj (Multiplicative (ZMod 4)) := by rfl

/-- `zmod4RatBraceTriple` is a cocommutative brace triple in `ModuleCat.{0} ℚ`. -/
theorem zmod4RatBraceTriple_isCocommutative : zmod4RatBraceTriple.isCocommutative := by
  let _ : (ModuleCat.free ℚ).Braided := moduleCatFreeBraided ℚ
  exact zmod4TypeBraceTriple.isCocommutative_mapBraidedFunctor (ModuleCat.free ℚ)
    zmod4TypeBraceTriple_isCocommutative

/-- `zmod4RatBraceTriple` is a finite brace triple (`HasLeftDual` carrier) in `ModuleCat.{0} ℚ`. -/
theorem zmod4RatBraceTriple_isFinite : zmod4RatBraceTriple.isFinite := by
  rw [BraceTriple.isFinite_iff]
  exact isFiniteObj_free ℚ (Multiplicative (ZMod 4))

/-- `zmod4RatBraceTriple` is both cocommutative and finite in `ModuleCat.{0} ℚ`. -/
theorem zmod4RatBraceTriple_isFiniteCocommutative :
    zmod4RatBraceTriple.isFiniteCocommutative := by
  rw [BraceTriple.isFiniteCocommutative_iff]
  exact ⟨zmod4RatBraceTriple_isCocommutative, zmod4RatBraceTriple_isFinite⟩

/-- Packaging of `zmod4RatBraceTriple` in `CocBraceTriple (ModuleCat.{0} ℚ)`. -/
noncomputable def zmod4RatCocBraceTriple : CocBraceTriple (ModuleCat.{0} ℚ) :=
  ⟨zmod4RatBraceTriple,
    (BraceTriple.isCocommutativeProp_apply zmod4RatBraceTriple).mpr
      zmod4RatBraceTriple_isCocommutative⟩

/-- Packaging of `zmod4RatBraceTriple` in `BraceTripleFinite (ModuleCat.{0} ℚ)`. -/
noncomputable def zmod4RatBraceTripleFinite : BraceTripleFinite (ModuleCat.{0} ℚ) :=
  ⟨zmod4RatBraceTriple,
    (BraceTriple.isFiniteProp_apply zmod4RatBraceTriple).mpr zmod4RatBraceTriple_isFinite⟩

/-- Packaging of `zmod4RatBraceTriple` in `CocBraceTripleFinite (ModuleCat.{0} ℚ)`. -/
noncomputable def zmod4RatCocBraceTripleFinite : CocBraceTripleFinite (ModuleCat.{0} ℚ) :=
  ⟨zmod4RatBraceTriple,
    (BraceTriple.isFiniteCocommutativeProp_apply zmod4RatBraceTriple).mpr
      zmod4RatBraceTriple_isFiniteCocommutative⟩

@[simp]
lemma zmod4RatCocBraceTriple_obj : zmod4RatCocBraceTriple.obj = zmod4RatBraceTriple := by rfl

@[simp]
lemma zmod4RatBraceTripleFinite_obj :
    zmod4RatBraceTripleFinite.obj = zmod4RatBraceTriple := by rfl

@[simp]
lemma zmod4RatCocBraceTripleFinite_obj :
    zmod4RatCocBraceTripleFinite.obj = zmod4RatBraceTriple := by rfl

/-! ### Explicit basis evaluation and non-degeneracy theorems -/

@[simp]
lemma zmod4RatBraceTriple_mul_tmul (x y : Multiplicative (ZMod 4)) :
    zmod4RatBraceTriple.hopf.mul (ModuleCat.freeMk x ⊗ₜ[ℚ] ModuleCat.freeMk y) =
      ModuleCat.freeMk (x * y) := by
  let _ : (ModuleCat.free ℚ).Braided := moduleCatFreeBraided ℚ
  let _ : HopfObj (Multiplicative (ZMod 4)) := zmod4TypeHopfObj
  change ((ModuleCat.free ℚ).bimonObj (Multiplicative (ZMod 4))).mul
      (ModuleCat.freeMk x ⊗ₜ[ℚ] ModuleCat.freeMk y) = ModuleCat.freeMk (x * y)
  rw [Functor.bimonObj_mul]
  simp only [ConcreteCategory.comp_apply, ModuleCat.free_μ_freeMk_tmul_freeMk,
    ModuleCat.free_map_apply]
  rfl

@[simp]
lemma zmod4RatBraceTriple_gamma_tmul (x y : Multiplicative (ZMod 4)) :
    zmod4RatBraceTriple.gamma (ModuleCat.freeMk x ⊗ₜ[ℚ] ModuleCat.freeMk y) =
      ModuleCat.freeMk (Multiplicative.ofAdd
        (skewGammaZMod4 (Multiplicative.toAdd x) (Multiplicative.toAdd y))) := by
  let _ : (ModuleCat.free ℚ).Braided := moduleCatFreeBraided ℚ
  change (Functor.LaxMonoidal.μ (ModuleCat.free ℚ) (Multiplicative (ZMod 4))
        (Multiplicative (ZMod 4)) ≫
      (ModuleCat.free ℚ).map (↾fun p : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ↦
        Multiplicative.ofAdd (skewGammaZMod4 (Multiplicative.toAdd p.1)
          (Multiplicative.toAdd p.2))))
      (ModuleCat.freeMk x ⊗ₜ[ℚ] ModuleCat.freeMk y) = _
  simp only [ConcreteCategory.comp_apply, ModuleCat.free_μ_freeMk_tmul_freeMk,
    ModuleCat.free_map_apply]
  rfl

@[simp]
lemma zmod4RatBraceTriple_mulBT_tmul (x y : Multiplicative (ZMod 4)) :
    zmod4RatBraceTriple.mulBT (ModuleCat.freeMk x ⊗ₜ[ℚ] ModuleCat.freeMk y) =
      ModuleCat.freeMk (Multiplicative.ofAdd
        (skewCircleZMod4 (Multiplicative.toAdd x) (Multiplicative.toAdd y))) := by
  let _ : (ModuleCat.free ℚ).Braided := moduleCatFreeBraided ℚ
  change (zmod4TypeBraceTriple.mapBraidedFunctor (ModuleCat.free ℚ)).mulBT
      (ModuleCat.freeMk x ⊗ₜ[ℚ] ModuleCat.freeMk y) = _
  rw [BraceTriple.mapBraidedFunctor_mulBT]
  have hmul : zmod4TypeBraceTriple.mulBT =
      (↾fun p : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ↦
        Multiplicative.ofAdd (skewCircleZMod4 (Multiplicative.toAdd p.1)
          (Multiplicative.toAdd p.2))) := by
    rw [BraceTriple.mulBT_def]
    exact ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ rfl
  rw [hmul]
  change (Functor.LaxMonoidal.μ (ModuleCat.free ℚ) (Multiplicative (ZMod 4))
        (Multiplicative (ZMod 4)) ≫
      (ModuleCat.free ℚ).map (↾fun p : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ↦
        Multiplicative.ofAdd (skewCircleZMod4 (Multiplicative.toAdd p.1)
          (Multiplicative.toAdd p.2))))
      (ModuleCat.freeMk x ⊗ₜ[ℚ] ModuleCat.freeMk y) = _
  simp only [ConcreteCategory.comp_apply, ModuleCat.free_μ_freeMk_tmul_freeMk,
    ModuleCat.free_map_apply]
  rfl

@[simp]
lemma zmod4RatBraceTriple_antipode_apply (x : Multiplicative (ZMod 4)) :
    zmod4RatBraceTriple.hopf.antipode (ModuleCat.freeMk x) = ModuleCat.freeMk x⁻¹ := by
  let _ : (ModuleCat.free ℚ).Braided := moduleCatFreeBraided ℚ
  let _ : HopfObj (Multiplicative (ZMod 4)) := zmod4TypeHopfObj
  change ((ModuleCat.free ℚ).hopfObj (Multiplicative (ZMod 4))).antipode
      (ModuleCat.freeMk x) = ModuleCat.freeMk x⁻¹
  rw [Functor.hopfObj_antipode, ModuleCat.free_map_apply]
  rfl

@[simp]
lemma zmod4RatBraceTriple_braceAntipode_apply (x : Multiplicative (ZMod 4)) :
    zmod4RatBraceTriple.braceAntipode (ModuleCat.freeMk x) = ModuleCat.freeMk x := by
  let _ : (ModuleCat.free ℚ).Braided := moduleCatFreeBraided ℚ
  change ((ModuleCat.free ℚ).map (𝟙 (Multiplicative (ZMod 4)))) (ModuleCat.freeMk x) =
    ModuleCat.freeMk x
  rw [ModuleCat.free_map_apply]
  rfl

@[simp]
lemma zmod4RatBraceTriple_counit_apply (x : Multiplicative (ZMod 4)) :
    zmod4RatBraceTriple.hopf.counit (ModuleCat.freeMk x) = (1 : ℚ) := by
  let _ : (ModuleCat.free ℚ).Braided := moduleCatFreeBraided ℚ
  let _ : HopfObj (Multiplicative (ZMod 4)) := zmod4TypeHopfObj
  change ((ModuleCat.free ℚ).bimonObj (Multiplicative (ZMod 4))).counit
      (ModuleCat.freeMk x) = (1 : ℚ)
  rw [Functor.bimonObj_counit]
  simp only [ConcreteCategory.comp_apply, ModuleCat.free_map_apply, ModuleCat.free_η_freeMk]

/-- Non-degeneracy of the two multiplications: in `zmod4RatBraceTriple`, the group-algebra
multiplication `hopf.mul` (`1 + 1 = 2` in `ZMod 4`) is distinct from the modified brace
multiplication `mulBT` (`1 ∘ 1 = 0` in `ZMod 4`). -/
theorem zmod4RatBraceTriple_mul_ne_mulBT :
    zmod4RatBraceTriple.hopf.mul ≠ zmod4RatBraceTriple.mulBT := by
  intro h
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have heval :
      zmod4RatBraceTriple.hopf.mul (ModuleCat.freeMk g ⊗ₜ[ℚ] ModuleCat.freeMk g) =
        zmod4RatBraceTriple.mulBT (ModuleCat.freeMk g ⊗ₜ[ℚ] ModuleCat.freeMk g) :=
    congrArg (fun f ↦ f (ModuleCat.freeMk g ⊗ₜ[ℚ] ModuleCat.freeMk g)) h
  rw [zmod4RatBraceTriple_mul_tmul, zmod4RatBraceTriple_mulBT_tmul] at heval
  have hg : g * g = Multiplicative.ofAdd (skewCircleZMod4 1 1) :=
    freeMk_injective heval
  have hmod : (1 + 1 : ZMod 4) = skewCircleZMod4 1 1 :=
    congrArg Multiplicative.toAdd hg
  rw [skewCircleZMod4_apply] at hmod
  revert hmod
  decide

/-- Non-degeneracy of the two antipodes: in `zmod4RatBraceTriple`, the first Hopf antipode
`hopf.antipode` (`1 ↦ -1 = 3` in `ZMod 4`) is distinct from the second antipode `braceAntipode`
(`1 ↦ 1` in `ZMod 4`). -/
theorem zmod4RatBraceTriple_antipode_ne_braceAntipode :
    zmod4RatBraceTriple.hopf.antipode ≠ zmod4RatBraceTriple.braceAntipode := by
  intro h
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have heval :
      zmod4RatBraceTriple.hopf.antipode (ModuleCat.freeMk g) =
        zmod4RatBraceTriple.braceAntipode (ModuleCat.freeMk g) :=
    congrArg (fun f ↦ f (ModuleCat.freeMk g)) h
  rw [zmod4RatBraceTriple_antipode_apply, zmod4RatBraceTriple_braceAntipode_apply] at heval
  have hg : g⁻¹ = g := freeMk_injective heval
  have hmod : (-1 : ZMod 4) = 1 := congrArg Multiplicative.toAdd hg
  revert hmod
  decide

/-- Non-triviality of the brace action: in `zmod4RatBraceTriple`, `gamma` (`γ(1, 1) = 3` in
`ZMod 4`) is distinct from the trivial counit action `(hopf.counit ▷ X) ≫ (λ_ X).hom`
(`(1, 1) ↦ 1` in `ZMod 4`). -/
theorem zmod4RatBraceTriple_gamma_ne_trivial :
    zmod4RatBraceTriple.gamma ≠
      (zmod4RatBraceTriple.hopf.counit ▷ zmod4RatBraceTriple.X) ≫
        (λ_ zmod4RatBraceTriple.X).hom := by
  intro h
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have heval :
      zmod4RatBraceTriple.gamma (ModuleCat.freeMk g ⊗ₜ[ℚ] ModuleCat.freeMk g) =
        ((zmod4RatBraceTriple.hopf.counit ▷ zmod4RatBraceTriple.X) ≫
          (λ_ zmod4RatBraceTriple.X).hom)
          (ModuleCat.freeMk g ⊗ₜ[ℚ] ModuleCat.freeMk g) :=
    congrArg (fun f ↦ f (ModuleCat.freeMk g ⊗ₜ[ℚ] ModuleCat.freeMk g)) h
  have hrhs :
      ((zmod4RatBraceTriple.hopf.counit ▷ zmod4RatBraceTriple.X) ≫
        (λ_ zmod4RatBraceTriple.X).hom)
        (ModuleCat.freeMk g ⊗ₜ[ℚ] ModuleCat.freeMk g) = ModuleCat.freeMk g := by
    let _ : (ModuleCat.free ℚ).Braided := moduleCatFreeBraided ℚ
    let _ : HopfObj (Multiplicative (ZMod 4)) := zmod4TypeHopfObj
    simp only [ConcreteCategory.comp_apply]
    change ((λ_ ((ModuleCat.free ℚ).obj (Multiplicative (ZMod 4)))).hom)
      ((((ModuleCat.free ℚ).bimonObj (Multiplicative (ZMod 4))).counit ▷
        (ModuleCat.free ℚ).obj (Multiplicative (ZMod 4)))
        (ModuleCat.freeMk g ⊗ₜ[ℚ] ModuleCat.freeMk g)) = ModuleCat.freeMk g
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply, Functor.bimonObj_counit]
    simp only [ConcreteCategory.comp_apply, ModuleCat.free_map_apply, ModuleCat.free_η_freeMk,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul]
  rw [zmod4RatBraceTriple_gamma_tmul, hrhs] at heval
  have hg : Multiplicative.ofAdd (skewGammaZMod4 1 1) = g :=
    freeMk_injective heval
  have hmod : skewGammaZMod4 1 1 = 1 := congrArg Multiplicative.toAdd hg
  rw [skewGammaZMod4_apply] at hmod
  revert hmod
  decide

end Papers.arxiv_2311_05235
