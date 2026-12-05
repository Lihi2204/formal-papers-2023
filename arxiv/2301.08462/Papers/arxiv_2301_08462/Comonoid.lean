module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Mo, "The structure of simply colored
   coalgebras", arXiv:2301.08462, https://arxiv.org/abs/2301.08462. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Preadditive

import Mathlib.LinearAlgebra.Prod

/-!
# Comonoid Retractions and Reduced Comultiplication in Monoidal Categories

This module formalizes Section 2.1 ("Simply colored comonoid") of Yang Mo,
*The structure of simply colored coalgebras* (`arXiv:2301.08462`).

Working in an arbitrary (not necessarily strict) monoidal category `C` via `CategoryTheory.Comon C`,
we formalize comonoid retractions `ι : S ⟶ X`, `δ : X ⟶ S` (`ι ≫ δ = 𝟙 S`), the associated
idempotent comonoid endomorphism `idem = δ ≫ ι`, the left and right `S`-coactions `omegaL` and
`omegaR` (and their `X`-valued idempotent versions `omegaLIdem` and `omegaRIdem`), the five
`S`-bicomodule axioms, all compatibility identities between comultiplication and the retraction
coactions, and—when `C` is preadditive and monoidal preadditive—the reduced comultiplication
`reducedComul = Δ - omegaRIdem - omegaLIdem` together with its coassociativity. We conclude with a
non-degenerate instantiation in `ModuleCat ℤ` on the rank-2 set-like comonoid `ℤ × ℤ`.

## Main declarations

- `ComonoidRetraction`: split comonoid retraction `ι : S ⟶ X`, `δ : X ⟶ S` with `ι ≫ δ = 𝟙 S`.
- `ComonoidRetraction.idem`, `idem_comp_idem`, `idem_counit`, `idem_comul`,
  `isSplitMono_ι_tensor`: idempotent comonoid endomorphism and split subcomonoid tensor property.
- `ComonoidRetraction.omegaL`, `ComonoidRetraction.omegaR`, `ComonoidRetraction.omegaLIdem`,
  `ComonoidRetraction.omegaRIdem`: induced left and right coactions.
- `omegaR_coassoc`, `omegaR_counit`, `omegaL_coassoc`, `omegaL_counit`, `omegaL_omegaR_compat`
  (and their `Idem` variants): the five bicomodule axioms.
- `comul_omegaRIdem_eq_omegaLIdem`, `omegaLIdem_comul_eq`, `comul_omegaRIdem_right_eq`,
  `omegaRIdem_compat_*`, `omegaLIdem_compat_*`: comultiplication–coaction compatibility laws.
- `ComonoidRetraction.reducedComul`, `ComonoidRetraction.reducedComul_coassoc`: reduced
  comultiplication and coassociativity in a monoidal preadditive category.
- `unitComon_counit`, `unitComon_comul`, `unitRetraction_omegaR_eq`,
  `unitRetraction_omegaRIdem_eq`, `tildeDelta`, `hatDelta`, `hatDelta_eq`: Section 2.1.2 unit
  comonoid retraction and iterative filtration maps.
- `intPairComon`, `intPairRetraction`, `intPairRetraction_reducedComul_ne_zero`: concrete
  non-degenerate witness in `ModuleCat ℤ`.

## Source correspondence

- `main.tex` (Section 2.1, `arXiv:2301.08462`):
  - Comonoid retraction, split subcomonoid Remark (L264–L279): `ComonoidRetraction`, `idem`,
    `idem_comp_idem`, `idem_counit`, `idem_comul`, `isSplitMono_ι_tensor`.
  - Proposition (L282–L333, eqs. (2.4)–(2.8)): `omegaR_coassoc`, `omegaR_counit`, `omegaL_coassoc`,
    `omegaL_counit`, `omegaL_omegaR_compat`, and their `omegaLIdem`/`omegaRIdem` counterparts.
  - Remark (L335–L393, eqs. (2.9)–(2.13)): `comul_omegaR_eq_omegaL`, `omegaL_comul_eq`,
    `comul_omegaR_right_eq`, `comul_omegaRIdem_eq_omegaLIdem`, `omegaLIdem_comul_eq`,
    `comul_omegaRIdem_right_eq`, `omegaRIdem_compat_*`, `omegaLIdem_compat_*`.
  - Definition (L395–L397) and Theorem `\label{1}` (L404–L435): `reducedComul`,
    `reducedComul_coassoc`.
  - Section 2.1.2 discussion (L439–L455): `unitComon_counit`, `unitComon_comul`,
    `unitRetraction_omegaR_eq`, `unitRetraction_omegaRIdem_eq`, `tildeDelta`, `hatDelta`,
    `hatDelta_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08462

open CategoryTheory MonoidalCategory
open scoped ComonObj

universe u v

/-! ### 1. General bicomodule and compatibility lemmas for a comonoid morphism -/

section ComonHomHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : Comon C}

private lemma comonHom_omegaR_coassoc (f : X ⟶ Y) :
    (Δ[X.X] ≫ (X.X ◁ f.hom)) ≫ ((Δ[X.X] ≫ (X.X ◁ f.hom)) ▷ Y.X) ≫ (α_ X.X Y.X Y.X).hom =
      (Δ[X.X] ≫ (X.X ◁ f.hom)) ≫ (X.X ◁ Δ[Y.X]) := by
  calc
    (Δ[X.X] ≫ (X.X ◁ f.hom)) ≫ ((Δ[X.X] ≫ (X.X ◁ f.hom)) ▷ Y.X) ≫ (α_ X.X Y.X Y.X).hom
        = Δ[X.X] ≫ ((Δ[X.X] ≫ (X.X ◁ f.hom)) ▷ X.X) ≫ ((X.X ⊗ Y.X) ◁ f.hom) ≫
            (α_ X.X Y.X Y.X).hom := by
          simp only [Category.assoc, whisker_exchange_assoc]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ ((X.X ◁ f.hom) ▷ X.X) ≫ (α_ X.X Y.X X.X).hom ≫
            (X.X ◁ (Y.X ◁ f.hom)) := by
          simp only [comp_whiskerRight, Category.assoc, associator_naturality_right]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ (α_ X.X X.X X.X).hom ≫ (X.X ◁ (f.hom ▷ X.X)) ≫
            (X.X ◁ (Y.X ◁ f.hom)) := by
          simp only [associator_naturality_middle_assoc]
    _ = Δ[X.X] ≫ (X.X ◁ Δ[X.X]) ≫ (X.X ◁ (f.hom ⊗ₘ f.hom)) := by
          rw [← ComonObj.comul_assoc_assoc, ← whiskerLeft_comp, ← tensorHom_def]
    _ = Δ[X.X] ≫ (X.X ◁ (Δ[X.X] ≫ (f.hom ⊗ₘ f.hom))) := by
          rw [whiskerLeft_comp]
    _ = Δ[X.X] ≫ (X.X ◁ (f.hom ≫ Δ[Y.X])) := by
          rw [IsComonHom.hom_comul]
    _ = (Δ[X.X] ≫ (X.X ◁ f.hom)) ≫ (X.X ◁ Δ[Y.X]) := by
          rw [whiskerLeft_comp, Category.assoc]

private lemma comonHom_omegaR_counit (f : X ⟶ Y) :
    (Δ[X.X] ≫ (X.X ◁ f.hom)) ≫ (X.X ◁ ε[Y.X]) = (ρ_ X.X).inv := by
  rw [Category.assoc, ← whiskerLeft_comp, IsComonHom.hom_counit, ComonObj.comul_counit]

private lemma comonHom_omegaL_coassoc (f : X ⟶ Y) :
    (Δ[X.X] ≫ (f.hom ▷ X.X)) ≫ (Y.X ◁ (Δ[X.X] ≫ (f.hom ▷ X.X))) =
      (Δ[X.X] ≫ (f.hom ▷ X.X)) ≫ (Δ[Y.X] ▷ X.X) ≫ (α_ Y.X Y.X X.X).hom := by
  calc
    (Δ[X.X] ≫ (f.hom ▷ X.X)) ≫ (Y.X ◁ (Δ[X.X] ≫ (f.hom ▷ X.X)))
        = Δ[X.X] ≫ (X.X ◁ (Δ[X.X] ≫ (f.hom ▷ X.X))) ≫ (f.hom ▷ (Y.X ⊗ X.X)) := by
          simp only [Category.assoc, ← whisker_exchange]
    _ = Δ[X.X] ≫ (X.X ◁ Δ[X.X]) ≫ (X.X ◁ (f.hom ▷ X.X)) ≫ (f.hom ▷ (Y.X ⊗ X.X)) := by
          simp only [whiskerLeft_comp, Category.assoc]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ (α_ X.X X.X X.X).hom ≫ (X.X ◁ (f.hom ▷ X.X)) ≫
            (f.hom ▷ (Y.X ⊗ X.X)) := by
          rw [ComonObj.comul_assoc_assoc]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ ((X.X ◁ f.hom) ▷ X.X) ≫ (α_ X.X Y.X X.X).hom ≫
            (f.hom ▷ (Y.X ⊗ X.X)) := by
          rw [← associator_naturality_middle_assoc]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ ((X.X ◁ f.hom) ▷ X.X) ≫ ((f.hom ▷ Y.X) ▷ X.X) ≫
            (α_ Y.X Y.X X.X).hom := by
          rw [← associator_naturality_left]
    _ = Δ[X.X] ≫ ((Δ[X.X] ≫ (f.hom ⊗ₘ f.hom)) ▷ X.X) ≫ (α_ Y.X Y.X X.X).hom := by
          simp only [comp_whiskerRight, tensorHom_def', Category.assoc]
    _ = Δ[X.X] ≫ ((f.hom ≫ Δ[Y.X]) ▷ X.X) ≫ (α_ Y.X Y.X X.X).hom := by
          rw [IsComonHom.hom_comul]
    _ = (Δ[X.X] ≫ (f.hom ▷ X.X)) ≫ (Δ[Y.X] ▷ X.X) ≫ (α_ Y.X Y.X X.X).hom := by
          simp only [comp_whiskerRight, Category.assoc]

private lemma comonHom_omegaL_counit (f : X ⟶ Y) :
    (Δ[X.X] ≫ (f.hom ▷ X.X)) ≫ (ε[Y.X] ▷ X.X) = (λ_ X.X).inv := by
  rw [Category.assoc, ← comp_whiskerRight, IsComonHom.hom_counit, ComonObj.counit_comul]

private lemma comonHom_omegaL_omegaR_compat (f : X ⟶ Y) :
    (Δ[X.X] ≫ (X.X ◁ f.hom)) ≫ ((Δ[X.X] ≫ (f.hom ▷ X.X)) ▷ Y.X) ≫ (α_ Y.X X.X Y.X).hom =
      (Δ[X.X] ≫ (f.hom ▷ X.X)) ≫ (Y.X ◁ (Δ[X.X] ≫ (X.X ◁ f.hom))) := by
  calc
    (Δ[X.X] ≫ (X.X ◁ f.hom)) ≫ ((Δ[X.X] ≫ (f.hom ▷ X.X)) ▷ Y.X) ≫ (α_ Y.X X.X Y.X).hom
        = Δ[X.X] ≫ ((Δ[X.X] ≫ (f.hom ▷ X.X)) ▷ X.X) ≫ ((Y.X ⊗ X.X) ◁ f.hom) ≫
            (α_ Y.X X.X Y.X).hom := by
          simp only [Category.assoc, whisker_exchange_assoc]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ ((f.hom ▷ X.X) ▷ X.X) ≫ (α_ Y.X X.X X.X).hom ≫
            (Y.X ◁ (X.X ◁ f.hom)) := by
          simp only [comp_whiskerRight, Category.assoc, associator_naturality_right]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ (α_ X.X X.X X.X).hom ≫ (f.hom ▷ (X.X ⊗ X.X)) ≫
            (Y.X ◁ (X.X ◁ f.hom)) := by
          rw [← associator_naturality_left_assoc]
    _ = Δ[X.X] ≫ (X.X ◁ Δ[X.X]) ≫ (f.hom ▷ (X.X ⊗ X.X)) ≫ (Y.X ◁ (X.X ◁ f.hom)) := by
          rw [← ComonObj.comul_assoc_assoc]
    _ = Δ[X.X] ≫ (f.hom ▷ X.X) ≫ (Y.X ◁ Δ[X.X]) ≫ (Y.X ◁ (X.X ◁ f.hom)) := by
          rw [whisker_exchange_assoc]
    _ = (Δ[X.X] ≫ (f.hom ▷ X.X)) ≫ (Y.X ◁ (Δ[X.X] ≫ (X.X ◁ f.hom))) := by
          rw [whiskerLeft_comp, Category.assoc]

private lemma comonHom_comul_omegaR_eq_omegaL (f : X ⟶ Y) :
    Δ[X.X] ≫ ((Δ[X.X] ≫ (X.X ◁ f.hom)) ▷ X.X) ≫ (α_ X.X Y.X X.X).hom =
      Δ[X.X] ≫ (X.X ◁ (Δ[X.X] ≫ (f.hom ▷ X.X))) := by
  calc
    Δ[X.X] ≫ ((Δ[X.X] ≫ (X.X ◁ f.hom)) ▷ X.X) ≫ (α_ X.X Y.X X.X).hom
        = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ ((X.X ◁ f.hom) ▷ X.X) ≫ (α_ X.X Y.X X.X).hom := by
          simp only [comp_whiskerRight, Category.assoc]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ (α_ X.X X.X X.X).hom ≫ (X.X ◁ (f.hom ▷ X.X)) := by
          rw [associator_naturality_middle]
    _ = Δ[X.X] ≫ (X.X ◁ Δ[X.X]) ≫ (X.X ◁ (f.hom ▷ X.X)) := by
          rw [← ComonObj.comul_assoc_assoc]
    _ = Δ[X.X] ≫ (X.X ◁ (Δ[X.X] ≫ (f.hom ▷ X.X))) := by
          rw [whiskerLeft_comp]

private lemma comonHom_omegaL_comul_eq (f : X ⟶ Y) :
    (Δ[X.X] ≫ (f.hom ▷ X.X)) ≫ (Y.X ◁ Δ[X.X]) =
      Δ[X.X] ≫ ((Δ[X.X] ≫ (f.hom ▷ X.X)) ▷ X.X) ≫ (α_ Y.X X.X X.X).hom := by
  calc
    (Δ[X.X] ≫ (f.hom ▷ X.X)) ≫ (Y.X ◁ Δ[X.X])
        = Δ[X.X] ≫ (X.X ◁ Δ[X.X]) ≫ (f.hom ▷ (X.X ⊗ X.X)) := by
          rw [Category.assoc, ← whisker_exchange]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ (α_ X.X X.X X.X).hom ≫ (f.hom ▷ (X.X ⊗ X.X)) := by
          rw [ComonObj.comul_assoc_assoc]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ ((f.hom ▷ X.X) ▷ X.X) ≫ (α_ Y.X X.X X.X).hom := by
          rw [← associator_naturality_left]
    _ = Δ[X.X] ≫ ((Δ[X.X] ≫ (f.hom ▷ X.X)) ▷ X.X) ≫ (α_ Y.X X.X X.X).hom := by
          rw [comp_whiskerRight, Category.assoc]

private lemma comonHom_comul_omegaR_right_eq (f : X ⟶ Y) :
    Δ[X.X] ≫ (X.X ◁ (Δ[X.X] ≫ (X.X ◁ f.hom))) =
      (Δ[X.X] ≫ (X.X ◁ f.hom)) ≫ (Δ[X.X] ▷ Y.X) ≫ (α_ X.X X.X Y.X).hom := by
  calc
    Δ[X.X] ≫ (X.X ◁ (Δ[X.X] ≫ (X.X ◁ f.hom)))
        = Δ[X.X] ≫ (X.X ◁ Δ[X.X]) ≫ (X.X ◁ (X.X ◁ f.hom)) := by
          rw [whiskerLeft_comp]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ (α_ X.X X.X X.X).hom ≫ (X.X ◁ (X.X ◁ f.hom)) := by
          rw [ComonObj.comul_assoc_assoc]
    _ = Δ[X.X] ≫ (Δ[X.X] ▷ X.X) ≫ ((X.X ⊗ X.X) ◁ f.hom) ≫ (α_ X.X X.X Y.X).hom := by
          rw [← associator_naturality_right]
    _ = (Δ[X.X] ≫ (X.X ◁ f.hom)) ≫ (Δ[X.X] ▷ Y.X) ≫ (α_ X.X X.X Y.X).hom := by
          rw [Category.assoc, whisker_exchange_assoc]

end ComonHomHelpers

/-! ### 2. Comonoid retractions, bicomodule axioms, and compatibility equations -/

/-- A comonoid retraction between comonoids `X` and `S` in a monoidal category `C`: a section
`ι : S ⟶ X` and retraction `δ : X ⟶ S` in `Comon C` satisfying `ι ≫ δ = 𝟙 S`. -/
@[ext]
structure ComonoidRetraction {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X S : Comon C) where
  /-- The split monomorphism of comonoids `ι : S ⟶ X`. -/
  ι : S ⟶ X
  /-- The comonoid retraction `δ : X ⟶ S`. -/
  δ : X ⟶ S
  /-- The retraction identity `ι ≫ δ = 𝟙 S`. -/
  retract : ι ≫ δ = 𝟙 S

namespace ComonoidRetraction

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X S : Comon C}
variable (r : ComonoidRetraction X S)

/-- The retraction identity on underlying morphisms in `C`. -/
@[simp] theorem retract_hom : r.ι.hom ≫ r.δ.hom = 𝟙 S.X :=
  congrArg Comon.Hom.hom r.retract

/-- The section `ι : S ⟶ X` is a split monomorphism in `Comon C`. -/
theorem isSplitMono_ι : IsSplitMono r.ι :=
  ⟨⟨r.δ, r.retract⟩⟩

/-- The retraction `δ : X ⟶ S` is a split epimorphism in `Comon C`. -/
theorem isSplitEpi_δ : IsSplitEpi r.δ :=
  ⟨⟨r.ι, r.retract⟩⟩

/-- The underlying morphism `ι.hom : S.X ⟶ X.X` is a split monomorphism in `C`. -/
theorem isSplitMono_ι_hom : IsSplitMono r.ι.hom :=
  ⟨⟨r.δ.hom, r.retract_hom⟩⟩

/-- The tensor square `ι.hom ⊗ₘ ι.hom : S.X ⊗ S.X ⟶ X.X ⊗ X.X` is a split monomorphism in `C`
(by the interchange law), so `ι(S)` is a well-defined subcomonoid of `X`. -/
theorem isSplitMono_ι_tensor : IsSplitMono (r.ι.hom ⊗ₘ r.ι.hom) :=
  ⟨⟨r.δ.hom ⊗ₘ r.δ.hom, by rw [tensorHom_comp_tensorHom, r.retract_hom, id_tensorHom_id]⟩⟩

/-- The idempotent comonoid endomorphism `δ ≫ ι : X ⟶ X` associated to a comonoid retraction. -/
def idem : X ⟶ X := r.δ ≫ r.ι

/-- Definitional unfolding of `ComonoidRetraction.idem`. -/
theorem idem_def : r.idem = r.δ ≫ r.ι := (rfl)

/-- The underlying morphism of `r.idem` is `r.δ.hom ≫ r.ι.hom`. -/
@[simp] theorem idem_hom : r.idem.hom = r.δ.hom ≫ r.ι.hom := (rfl)

/-- Equation (2.1): `r.idem` is idempotent in `Comon C`. -/
@[simp] theorem idem_comp_idem : r.idem ≫ r.idem = r.idem := by
  rw [idem_def, Category.assoc, ← Category.assoc r.ι, r.retract, Category.id_comp]

/-- Equation (2.1) on underlying morphisms in `C`. -/
theorem idem_hom_comp_idem_hom : r.idem.hom ≫ r.idem.hom = r.idem.hom :=
  congrArg Comon.Hom.hom r.idem_comp_idem

/-- Equation (2.2): `r.idem` preserves the counit of `X`. -/
theorem idem_counit : r.idem.hom ≫ ε[X.X] = ε[X.X] :=
  IsComonHom.hom_counit r.idem.hom

/-- Equation (2.3): `r.idem` commutes with the comultiplication of `X`. -/
theorem idem_comul : r.idem.hom ≫ Δ[X.X] = Δ[X.X] ≫ (r.idem.hom ⊗ₘ r.idem.hom) :=
  IsComonHom.hom_comul r.idem.hom

/-- The left `S`-coaction `ω_l = Δ ≫ (δ ▷ X) : X.X ⟶ S.X ⊗ X.X`. -/
def omegaL : X.X ⟶ S.X ⊗ X.X := Δ[X.X] ≫ (r.δ.hom ▷ X.X)

/-- Definitional unfolding of `ComonoidRetraction.omegaL`. -/
theorem omegaL_def : r.omegaL = Δ[X.X] ≫ (r.δ.hom ▷ X.X) := (rfl)

/-- The right `S`-coaction `ω_r = Δ ≫ (X ◁ δ) : X.X ⟶ X.X ⊗ S.X`. -/
def omegaR : X.X ⟶ X.X ⊗ S.X := Δ[X.X] ≫ (X.X ◁ r.δ.hom)

/-- Definitional unfolding of `ComonoidRetraction.omegaR`. -/
theorem omegaR_def : r.omegaR = Δ[X.X] ≫ (X.X ◁ r.δ.hom) := (rfl)

/-- The `X`-valued left coaction `Δ ≫ (idem ▷ X) : X.X ⟶ X.X ⊗ X.X` obtained by identifying `S`
with `ι(S) ⊆ X`. -/
def omegaLIdem : X.X ⟶ X.X ⊗ X.X := Δ[X.X] ≫ (r.idem.hom ▷ X.X)

/-- Definitional unfolding of `ComonoidRetraction.omegaLIdem`. -/
theorem omegaLIdem_def : r.omegaLIdem = Δ[X.X] ≫ (r.idem.hom ▷ X.X) := (rfl)

/-- The `X`-valued right coaction `Δ ≫ (X ◁ idem) : X.X ⟶ X.X ⊗ X.X` obtained by identifying `S`
with `ι(S) ⊆ X`. -/
def omegaRIdem : X.X ⟶ X.X ⊗ X.X := Δ[X.X] ≫ (X.X ◁ r.idem.hom)

/-- Definitional unfolding of `ComonoidRetraction.omegaRIdem`. -/
theorem omegaRIdem_def : r.omegaRIdem = Δ[X.X] ≫ (X.X ◁ r.idem.hom) := (rfl)

/-- `omegaLIdem` factors through `omegaL` followed by `ι ▷ X`. -/
theorem omegaLIdem_eq : r.omegaLIdem = r.omegaL ≫ (r.ι.hom ▷ X.X) := by
  rw [omegaLIdem_def, omegaL_def, idem_hom, comp_whiskerRight, Category.assoc]

/-- `omegaRIdem` factors through `omegaR` followed by `X ◁ ι`. -/
theorem omegaRIdem_eq : r.omegaRIdem = r.omegaR ≫ (X.X ◁ r.ι.hom) := by
  rw [omegaRIdem_def, omegaR_def, idem_hom, whiskerLeft_comp, Category.assoc]

/-! #### Bicomodule axioms (Proposition, Section 2.1) -/

/-- Right coassociativity of `omegaR`: `(ω_r ▷ S) ≫ α` after `ω_r` equals `(X ◁ Δ_S)` after `ω_r`.
-/
theorem omegaR_coassoc :
    r.omegaR ≫ (r.omegaR ▷ S.X) ≫ (α_ X.X S.X S.X).hom = r.omegaR ≫ (X.X ◁ Δ[S.X]) :=
  comonHom_omegaR_coassoc r.δ

/-- Right counit axiom for `omegaR` (in unitor-inverse form). -/
theorem omegaR_counit_inv : r.omegaR ≫ (X.X ◁ ε[S.X]) = (ρ_ X.X).inv :=
  comonHom_omegaR_counit r.δ

/-- Right counit axiom for `omegaR`: `ω_r ≫ (X ◁ ε_S) ≫ ρ_X = 𝟙 X`. -/
theorem omegaR_counit : r.omegaR ≫ (X.X ◁ ε[S.X]) ≫ (ρ_ X.X).hom = 𝟙 X.X := by
  rw [← Category.assoc, r.omegaR_counit_inv, Iso.inv_hom_id]

/-- Left coassociativity of `omegaL`: `(S ◁ ω_l)` after `ω_l` equals `(Δ_S ▷ X) ≫ α` after `ω_l`.
-/
theorem omegaL_coassoc :
    r.omegaL ≫ (S.X ◁ r.omegaL) = r.omegaL ≫ (Δ[S.X] ▷ X.X) ≫ (α_ S.X S.X X.X).hom :=
  comonHom_omegaL_coassoc r.δ

/-- Left counit axiom for `omegaL` (in unitor-inverse form). -/
theorem omegaL_counit_inv : r.omegaL ≫ (ε[S.X] ▷ X.X) = (λ_ X.X).inv :=
  comonHom_omegaL_counit r.δ

/-- Left counit axiom for `omegaL`: `ω_l ≫ (ε_S ▷ X) ≫ λ_X = 𝟙 X`. -/
theorem omegaL_counit : r.omegaL ≫ (ε[S.X] ▷ X.X) ≫ (λ_ X.X).hom = 𝟙 X.X := by
  rw [← Category.assoc, r.omegaL_counit_inv, Iso.inv_hom_id]

/-- Bicomodule compatibility of `omegaL` and `omegaR`:
`ω_r ≫ (ω_l ▷ S) ≫ α = ω_l ≫ (S ◁ ω_r)`. -/
theorem omegaL_omegaR_compat :
    r.omegaR ≫ (r.omegaL ▷ S.X) ≫ (α_ S.X X.X S.X).hom = r.omegaL ≫ (S.X ◁ r.omegaR) :=
  comonHom_omegaL_omegaR_compat r.δ

/-- Right coassociativity for the `X`-valued coaction `omegaRIdem`. -/
theorem omegaRIdem_coassoc :
    r.omegaRIdem ≫ (r.omegaRIdem ▷ X.X) ≫ (α_ X.X X.X X.X).hom =
      r.omegaRIdem ≫ (X.X ◁ Δ[X.X]) :=
  comonHom_omegaR_coassoc r.idem

/-- Right counit axiom for `omegaRIdem`. -/
theorem omegaRIdem_counit : r.omegaRIdem ≫ (X.X ◁ ε[X.X]) ≫ (ρ_ X.X).hom = 𝟙 X.X := by
  rw [omegaRIdem_def, ← Category.assoc, comonHom_omegaR_counit r.idem, Iso.inv_hom_id]

/-- Left coassociativity for the `X`-valued coaction `omegaLIdem`. -/
theorem omegaLIdem_coassoc :
    r.omegaLIdem ≫ (X.X ◁ r.omegaLIdem) =
      r.omegaLIdem ≫ (Δ[X.X] ▷ X.X) ≫ (α_ X.X X.X X.X).hom :=
  comonHom_omegaL_coassoc r.idem

/-- Left counit axiom for `omegaLIdem`. -/
theorem omegaLIdem_counit : r.omegaLIdem ≫ (ε[X.X] ▷ X.X) ≫ (λ_ X.X).hom = 𝟙 X.X := by
  rw [omegaLIdem_def, ← Category.assoc, comonHom_omegaL_counit r.idem, Iso.inv_hom_id]

/-- Bicomodule compatibility of `omegaLIdem` and `omegaRIdem`. -/
theorem omegaLIdem_omegaRIdem_compat :
    r.omegaRIdem ≫ (r.omegaLIdem ▷ X.X) ≫ (α_ X.X X.X X.X).hom =
      r.omegaLIdem ≫ (X.X ◁ r.omegaRIdem) :=
  comonHom_omegaL_omegaR_compat r.idem

/-! #### Compatibility equations (Remark, Section 2.1, eqs. (2.9)–(2.13)) -/

/-- Compatibility equation (2.9) for `omegaR` and `omegaL`:
`Δ ≫ (ω_r ▷ X) ≫ α = Δ ≫ (X ◁ ω_l)`. -/
theorem comul_omegaR_eq_omegaL :
    Δ[X.X] ≫ (r.omegaR ▷ X.X) ≫ (α_ X.X S.X X.X).hom = Δ[X.X] ≫ (X.X ◁ r.omegaL) :=
  comonHom_comul_omegaR_eq_omegaL r.δ

/-- Compatibility equation (2.10) for `omegaL` and `Δ`:
`ω_l ≫ (S ◁ Δ) = Δ ≫ (ω_l ▷ X) ≫ α`. -/
theorem omegaL_comul_eq :
    r.omegaL ≫ (S.X ◁ Δ[X.X]) = Δ[X.X] ≫ (r.omegaL ▷ X.X) ≫ (α_ S.X X.X X.X).hom :=
  comonHom_omegaL_comul_eq r.δ

/-- Compatibility equation (2.11) for `omegaR` and `Δ`:
`Δ ≫ (X ◁ ω_r) = ω_r ≫ (Δ ▷ S) ≫ α`. -/
theorem comul_omegaR_right_eq :
    Δ[X.X] ≫ (X.X ◁ r.omegaR) = r.omegaR ≫ (Δ[X.X] ▷ S.X) ≫ (α_ X.X X.X S.X).hom :=
  comonHom_comul_omegaR_right_eq r.δ

/-- Compatibility equation (2.9) for `omegaRIdem` and `omegaLIdem`. -/
theorem comul_omegaRIdem_eq_omegaLIdem :
    Δ[X.X] ≫ (r.omegaRIdem ▷ X.X) ≫ (α_ X.X X.X X.X).hom = Δ[X.X] ≫ (X.X ◁ r.omegaLIdem) :=
  comonHom_comul_omegaR_eq_omegaL r.idem

/-- Compatibility equation (2.10) for `omegaLIdem` and `Δ`. -/
theorem omegaLIdem_comul_eq :
    r.omegaLIdem ≫ (X.X ◁ Δ[X.X]) = Δ[X.X] ≫ (r.omegaLIdem ▷ X.X) ≫ (α_ X.X X.X X.X).hom :=
  comonHom_omegaL_comul_eq r.idem

/-- Compatibility equation (2.11) for `omegaRIdem` and `Δ`. -/
theorem comul_omegaRIdem_right_eq :
    Δ[X.X] ≫ (X.X ◁ r.omegaRIdem) = r.omegaRIdem ≫ (Δ[X.X] ▷ X.X) ≫ (α_ X.X X.X X.X).hom :=
  comonHom_comul_omegaR_right_eq r.idem

private lemma idem_comp_omegaRIdem :
    r.idem.hom ≫ r.omegaRIdem = r.idem.hom ≫ Δ[X.X] := by
  have h1 : (r.idem.hom ⊗ₘ r.idem.hom) ≫ (X.X ◁ r.idem.hom) = r.idem.hom ⊗ₘ r.idem.hom := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, r.idem_hom_comp_idem_hom]
  rw [omegaRIdem_def, ← Category.assoc, r.idem_comul, Category.assoc, h1]

private lemma idem_comp_omegaLIdem :
    r.idem.hom ≫ r.omegaLIdem = r.idem.hom ≫ Δ[X.X] := by
  have h1 : (r.idem.hom ⊗ₘ r.idem.hom) ≫ (r.idem.hom ▷ X.X) = r.idem.hom ⊗ₘ r.idem.hom := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, r.idem_hom_comp_idem_hom]
  rw [omegaLIdem_def, ← Category.assoc, r.idem_comul, Category.assoc, h1]

/-- Compatibility equation (2.12a): `ω_r ≫ (X ◁ ω_r) = ω_r ≫ (X ◁ Δ)`. -/
theorem omegaRIdem_compat_right :
    r.omegaRIdem ≫ (X.X ◁ r.omegaRIdem) = r.omegaRIdem ≫ (X.X ◁ Δ[X.X]) := by
  calc
    r.omegaRIdem ≫ (X.X ◁ r.omegaRIdem)
        = (Δ[X.X] ≫ (X.X ◁ r.idem.hom)) ≫ (X.X ◁ r.omegaRIdem) := by
          congr 1
    _ = Δ[X.X] ≫ (X.X ◁ (r.idem.hom ≫ r.omegaRIdem)) := by
          rw [Category.assoc, ← whiskerLeft_comp]
    _ = Δ[X.X] ≫ (X.X ◁ (r.idem.hom ≫ Δ[X.X])) := by
          rw [r.idem_comp_omegaRIdem]
    _ = r.omegaRIdem ≫ (X.X ◁ Δ[X.X]) := by
          rw [whiskerLeft_comp, ← Category.assoc, ← omegaRIdem_def]

/-- Compatibility equation (2.12b): `ω_r ≫ (X ◁ ω_l) = ω_r ≫ (X ◁ Δ)`. -/
theorem omegaRIdem_compat_left :
    r.omegaRIdem ≫ (X.X ◁ r.omegaLIdem) = r.omegaRIdem ≫ (X.X ◁ Δ[X.X]) := by
  calc
    r.omegaRIdem ≫ (X.X ◁ r.omegaLIdem)
        = Δ[X.X] ≫ (X.X ◁ (r.idem.hom ≫ r.omegaLIdem)) := by
          rw [omegaRIdem_def, Category.assoc, ← whiskerLeft_comp]
    _ = Δ[X.X] ≫ (X.X ◁ (r.idem.hom ≫ Δ[X.X])) := by
          rw [r.idem_comp_omegaLIdem]
    _ = r.omegaRIdem ≫ (X.X ◁ Δ[X.X]) := by
          rw [whiskerLeft_comp, ← Category.assoc, ← omegaRIdem_def]

/-- Compatibility equation (2.12c): `ω_r ≫ (X ◁ ω_r) = ω_r ≫ (X ◁ ω_l)`. -/
theorem omegaRIdem_compat_right_eq_left :
    r.omegaRIdem ≫ (X.X ◁ r.omegaRIdem) = r.omegaRIdem ≫ (X.X ◁ r.omegaLIdem) :=
  r.omegaRIdem_compat_right.trans r.omegaRIdem_compat_left.symm

/-- Compatibility equation (2.13a): `ω_l ≫ (ω_l ▷ X) ≫ α = ω_l ≫ (Δ ▷ X) ≫ α`. -/
theorem omegaLIdem_compat_left :
    r.omegaLIdem ≫ (r.omegaLIdem ▷ X.X) ≫ (α_ X.X X.X X.X).hom =
      r.omegaLIdem ≫ (Δ[X.X] ▷ X.X) ≫ (α_ X.X X.X X.X).hom := by
  have hbase : r.omegaLIdem ≫ (r.omegaLIdem ▷ X.X) = r.omegaLIdem ≫ (Δ[X.X] ▷ X.X) := by
    calc
      r.omegaLIdem ≫ (r.omegaLIdem ▷ X.X)
          = (Δ[X.X] ≫ (r.idem.hom ▷ X.X)) ≫ (r.omegaLIdem ▷ X.X) := by
            congr 1
      _ = Δ[X.X] ≫ ((r.idem.hom ≫ r.omegaLIdem) ▷ X.X) := by
            rw [Category.assoc, ← comp_whiskerRight]
      _ = Δ[X.X] ≫ ((r.idem.hom ≫ Δ[X.X]) ▷ X.X) := by
            rw [r.idem_comp_omegaLIdem]
      _ = r.omegaLIdem ≫ (Δ[X.X] ▷ X.X) := by
            rw [comp_whiskerRight, ← Category.assoc, ← omegaLIdem_def]
  rw [← Category.assoc, hbase, Category.assoc]

/-- Compatibility equation (2.13b): `ω_l ≫ (ω_r ▷ X) ≫ α = ω_l ≫ (Δ ▷ X) ≫ α`. -/
theorem omegaLIdem_compat_right :
    r.omegaLIdem ≫ (r.omegaRIdem ▷ X.X) ≫ (α_ X.X X.X X.X).hom =
      r.omegaLIdem ≫ (Δ[X.X] ▷ X.X) ≫ (α_ X.X X.X X.X).hom := by
  have hbase : r.omegaLIdem ≫ (r.omegaRIdem ▷ X.X) = r.omegaLIdem ≫ (Δ[X.X] ▷ X.X) := by
    calc
      r.omegaLIdem ≫ (r.omegaRIdem ▷ X.X)
          = Δ[X.X] ≫ ((r.idem.hom ≫ r.omegaRIdem) ▷ X.X) := by
            rw [omegaLIdem_def, Category.assoc, ← comp_whiskerRight]
      _ = Δ[X.X] ≫ ((r.idem.hom ≫ Δ[X.X]) ▷ X.X) := by
            rw [r.idem_comp_omegaRIdem]
      _ = r.omegaLIdem ≫ (Δ[X.X] ▷ X.X) := by
            rw [comp_whiskerRight, ← Category.assoc, ← omegaLIdem_def]
  rw [← Category.assoc, hbase, Category.assoc]

/-- Compatibility equation (2.13c): `ω_l ≫ (ω_l ▷ X) ≫ α = ω_l ≫ (ω_r ▷ X) ≫ α`. -/
theorem omegaLIdem_compat_left_eq_right :
    r.omegaLIdem ≫ (r.omegaLIdem ▷ X.X) ≫ (α_ X.X X.X X.X).hom =
      r.omegaLIdem ≫ (r.omegaRIdem ▷ X.X) ≫ (α_ X.X X.X X.X).hom :=
  r.omegaLIdem_compat_left.trans r.omegaLIdem_compat_right.symm

end Monoidal

/-! ### 3. Reduced comultiplication and coassociativity (Theorem `\label{1}`) -/

section PreadditiveDef

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
variable {X S : Comon C} (r : ComonoidRetraction X S)

/-- The reduced comultiplication `Δ̄ = Δ - ω_r - ω_l : X.X ⟶ X.X ⊗ X.X` associated to a comonoid
retraction `r` in a preadditive monoidal category. -/
def reducedComul : X.X ⟶ X.X ⊗ X.X :=
  Δ[X.X] - r.omegaRIdem - r.omegaLIdem

/-- Definitional unfolding of `ComonoidRetraction.reducedComul`. -/
theorem reducedComul_def : r.reducedComul = Δ[X.X] - r.omegaRIdem - r.omegaLIdem := (rfl)

end PreadditiveDef

section MonoidalPreadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
variable [MonoidalPreadditive C] {X S : Comon C} (r : ComonoidRetraction X S)

private lemma whiskerRight_sub {A B D : C} (f g : A ⟶ B) :
    (f - g) ▷ D = f ▷ D - g ▷ D := by
  apply eq_sub_of_add_eq
  rw [← MonoidalPreadditive.add_whiskerRight, sub_add_cancel]

private lemma whiskerLeft_sub {A B D : C} (f g : A ⟶ B) :
    D ◁ (f - g) = D ◁ f - D ◁ g := by
  apply eq_sub_of_add_eq
  rw [← MonoidalPreadditive.whiskerLeft_add, sub_add_cancel]

/-- Coassociativity of the reduced comultiplication in any monoidal preadditive category:
`Δ̄ ≫ (Δ̄ ▷ X) ≫ α = Δ̄ ≫ (X ◁ Δ̄)`. -/
theorem reducedComul_coassoc :
    r.reducedComul ≫ (r.reducedComul ▷ X.X) ≫ (α_ X.X X.X X.X).hom =
      r.reducedComul ≫ (X.X ◁ r.reducedComul) := by
  rw [reducedComul_def]
  simp only [whiskerRight_sub, whiskerLeft_sub, Preadditive.sub_comp, Preadditive.comp_sub]
  rw [← ComonObj.comul_assoc,
    r.comul_omegaRIdem_eq_omegaLIdem,
    ← r.omegaLIdem_comul_eq,
    ← r.comul_omegaRIdem_right_eq,
    r.omegaRIdem_coassoc,
    r.omegaLIdem_omegaRIdem_compat,
    r.omegaRIdem_compat_right,
    r.omegaRIdem_compat_left,
    r.omegaLIdem_compat_right,
    r.omegaLIdem_compat_left,
    ← r.omegaLIdem_coassoc]
  abel

end MonoidalPreadditive

end ComonoidRetraction

/-! ### 4. Unit comonoid, set-like coproduct, and iterative filtration (Section 2.1.2) -/

section CooperadFiltration

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The monoidal unit `𝟙_ C` carries its canonical comonoid structure `Comon.trivial C`, with
counit `𝟙 (𝟙_ C)` and comultiplication `(λ_ (𝟙_ C)).inv`. -/
theorem unitComon_counit : ε[(Comon.trivial C).X] = 𝟙 (𝟙_ C) := (rfl)

/-- The comultiplication of the unit comonoid `Comon.trivial C` is `(λ_ (𝟙_ C)).inv`. -/
theorem unitComon_comul : Δ[(Comon.trivial C).X] = (λ_ (𝟙_ C)).inv := (rfl)

/-- For a comonoid retraction onto the unit comonoid `Comon.trivial C`, the right coaction
`omegaR` equals `(ρ_ X).inv`. -/
theorem unitRetraction_omegaR_eq {X : Comon C} (r : ComonoidRetraction X (Comon.trivial C)) :
    r.omegaR = (ρ_ X.X).inv := by
  let f : X.X ⟶ X.X ⊗ 𝟙_ C := r.omegaR
  have h1 : f ≫ (X.X ◁ 𝟙 (𝟙_ C)) = (ρ_ X.X).inv := r.omegaR_counit_inv
  rw [whiskerLeft_id, Category.comp_id] at h1
  exact h1

/-- For a comonoid retraction onto the unit comonoid `Comon.trivial C`, `r.omegaRIdem` factors as
`(ρ_ X).inv ≫ (X ◁ ι)` ("adding a level made up of the unique set-like element", Section 2.1.2). -/
theorem unitRetraction_omegaRIdem_eq {X : Comon C} (r : ComonoidRetraction X (Comon.trivial C)) :
    r.omegaRIdem = (ρ_ X.X).inv ≫ (X.X ◁ r.ι.hom) := by
  rw [r.omegaRIdem_eq, unitRetraction_omegaR_eq]; rfl

/-- Right-nested tensor power `X^{\otimes (n + 1)}` in a monoidal category `C`. -/
@[expose] def rightTensorPow (X : C) : ℕ → C
  | 0 => X
  | n + 1 => X ⊗ rightTensorPow X n

/-- Base case `rightTensorPow X 0 = X`. -/
@[simp] theorem rightTensorPow_zero (X : C) : rightTensorPow X 0 = X := (rfl)

/-- Recursive step `rightTensorPow X (n + 1) = X ⊗ rightTensorPow X n`. -/
@[simp] theorem rightTensorPow_succ (X : C) (n : ℕ) :
    rightTensorPow X (n + 1) = X ⊗ rightTensorPow X n := (rfl)

variable [Preadditive C] {X S : Comon C} (r : ComonoidRetraction X S)

/-- First-stage cooperadic-style map `Δ̃^1 = Δ + ω_r : X ⟶ X ⊗ X` from Section 2.1.2. -/
def tildeDeltaOne : X.X ⟶ X.X ⊗ X.X :=
  Δ[X.X] + r.omegaRIdem

/-- Definitional unfolding of `tildeDeltaOne`. -/
theorem tildeDeltaOne_def : tildeDeltaOne r = Δ[X.X] + r.omegaRIdem := (rfl)

/-- Iterative cooperadic-style maps `Δ̃^n : X ⟶ X^{\otimes (n + 1)}` from Section 2.1.2:
`Δ̃^0 = id` and `Δ̃^{n+1} = Δ̃^1 ≫ (X ◁ Δ̃^n)`. -/
def tildeDelta : (n : ℕ) → (X.X ⟶ rightTensorPow X.X n)
  | 0 => 𝟙 X.X
  | n + 1 => tildeDeltaOne r ≫ (X.X ◁ tildeDelta n)

/-- Base case `tildeDelta r 0 = 𝟙 X.X`. -/
@[simp] theorem tildeDelta_zero : tildeDelta r 0 = 𝟙 X.X := (rfl)

/-- Recursive step `tildeDelta r (n + 1) = tildeDeltaOne r ≫ (X.X ◁ tildeDelta r n)`. -/
@[simp] theorem tildeDelta_succ (n : ℕ) :
    tildeDelta r (n + 1) = tildeDeltaOne r ≫ (X.X ◁ tildeDelta r n) := (rfl)

/-- For `n = 1`, `tildeDelta r 1 = tildeDeltaOne r = Δ + ω_r`. -/
theorem tildeDelta_one : tildeDelta r 1 = tildeDeltaOne r := by
  change tildeDeltaOne r ≫ (X.X ◁ 𝟙 X.X) = tildeDeltaOne r
  rw [whiskerLeft_id, Category.comp_id]

/-- Filtered cooperadic-style maps `Δ̂^{n+1} = Δ̃^{n+1} - (ω_r ≫ (X ◁ Δ̃^n))` from Section 2.1.2,
whose kernels define the conilpotency filtration `F_{n+1} X = ker Δ̂^{n+1}`. -/
def hatDelta (n : ℕ) : X.X ⟶ rightTensorPow X.X (n + 1) :=
  tildeDelta r (n + 1) - (r.omegaRIdem ≫ (X.X ◁ tildeDelta r n) : X.X ⟶ rightTensorPow X.X (n + 1))

/-- Definitional unfolding of `hatDelta`. -/
theorem hatDelta_def (n : ℕ) :
    hatDelta r n =
      tildeDelta r (n + 1) -
        (r.omegaRIdem ≫ (X.X ◁ tildeDelta r n) : X.X ⟶ rightTensorPow X.X (n + 1)) := (rfl)

/-- Simplification of `hatDelta r n`: `Δ̂^{n+1} = Δ ≫ (X ◁ Δ̃^n)`. -/
theorem hatDelta_eq (n : ℕ) :
    hatDelta r n = (Δ[X.X] ≫ (X.X ◁ tildeDelta r n) : X.X ⟶ rightTensorPow X.X (n + 1)) := by
  rw [hatDelta_def, tildeDelta_succ, tildeDeltaOne_def]
  change (Δ[X.X] + r.omegaRIdem) ≫ (X.X ◁ tildeDelta r n) -
    r.omegaRIdem ≫ (X.X ◁ tildeDelta r n) = Δ[X.X] ≫ (X.X ◁ tildeDelta r n)
  rw [Preadditive.add_comp, add_sub_cancel_right]

end CooperadFiltration

/-! ### 5. Concrete non-degenerate witness in `ModuleCat ℤ` -/

section Witness

open scoped TensorProduct

private def intPairCounit : ModuleCat.of ℤ (ℤ × ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ) :=
  ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ)

private noncomputable def intPairComul :
    ModuleCat.of ℤ (ℤ × ℤ) ⟶ ModuleCat.of ℤ (ℤ × ℤ) ⊗ ModuleCat.of ℤ (ℤ × ℤ) :=
  ModuleCat.ofHom
    ((LinearMap.toSpanSingleton ℤ (TensorProduct ℤ (ℤ × ℤ) (ℤ × ℤ))
        (((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)))).comp (LinearMap.fst ℤ ℤ ℤ) +
      (LinearMap.toSpanSingleton ℤ (TensorProduct ℤ (ℤ × ℤ) (ℤ × ℤ))
        (((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ)))).comp (LinearMap.snd ℤ ℤ ℤ))

private lemma intPairCounit_apply (a b : ℤ) : intPairCounit (a, b) = a + b := (rfl)

private lemma intPairComul_apply (a b : ℤ) :
    intPairComul (a, b) =
      a • (((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ))) +
        b • (((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))) := (rfl)

@[instance_reducible]
private noncomputable def intPairComonObj : ComonObj (ModuleCat.of ℤ (ℤ × ℤ)) where
  counit := intPairCounit
  comul := intPairComul
  counit_comul := by
    refine ModuleCat.hom_ext (LinearMap.ext fun p ↦ ?_)
    rcases p with ⟨a, b⟩
    change (intPairCounit ▷ ModuleCat.of ℤ (ℤ × ℤ)) (intPairComul (a, b)) =
      (1 : ℤ) ⊗ₜ[ℤ] (a, b)
    rw [intPairComul_apply, map_add, map_smul, map_smul,
      ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,
      intPairCounit_apply, intPairCounit_apply, add_zero, zero_add]
    have h1 : a • ((1 : ℤ) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ))) = (1 : ℤ) ⊗ₜ[ℤ] (a, (0 : ℤ)) := by
      rw [← TensorProduct.tmul_smul]; simp
    have h2 : b • ((1 : ℤ) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))) = (1 : ℤ) ⊗ₜ[ℤ] ((0 : ℤ), b) := by
      rw [← TensorProduct.tmul_smul]; simp
    rw [h1, h2, ← TensorProduct.tmul_add]
    simp
  comul_counit := by
    refine ModuleCat.hom_ext (LinearMap.ext fun p ↦ ?_)
    rcases p with ⟨a, b⟩
    change (ModuleCat.of ℤ (ℤ × ℤ) ◁ intPairCounit) (intPairComul (a, b)) =
      (a, b) ⊗ₜ[ℤ] (1 : ℤ)
    rw [intPairComul_apply, map_add, map_smul, map_smul,
      ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply,
      intPairCounit_apply, intPairCounit_apply, add_zero, zero_add]
    have h1 : a • (((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] (1 : ℤ)) = (a, (0 : ℤ)) ⊗ₜ[ℤ] (1 : ℤ) := by
      rw [TensorProduct.smul_tmul']; simp
    have h2 : b • (((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] (1 : ℤ)) = ((0 : ℤ), b) ⊗ₜ[ℤ] (1 : ℤ) := by
      rw [TensorProduct.smul_tmul']; simp
    rw [h1, h2, ← TensorProduct.add_tmul]
    simp
  comul_assoc := by
    refine ModuleCat.hom_ext (LinearMap.ext fun p ↦ ?_)
    rcases p with ⟨a, b⟩
    change (ModuleCat.of ℤ (ℤ × ℤ) ◁ intPairComul) (intPairComul (a, b)) =
      (α_ (ModuleCat.of ℤ (ℤ × ℤ)) (ModuleCat.of ℤ (ℤ × ℤ)) (ModuleCat.of ℤ (ℤ × ℤ))).hom
        ((intPairComul ▷ ModuleCat.of ℤ (ℤ × ℤ)) (intPairComul (a, b)))
    rw [intPairComul_apply, map_add, map_smul, map_smul,
      ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply,
      map_add, map_smul, map_smul,
      ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,
      intPairComul_apply, intPairComul_apply]
    simp only [zero_smul, one_smul, add_zero, zero_add, map_add]
    rw [map_smul, map_smul,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply]

/-- The rank-2 set-like comonoid `ℤ × ℤ` in `ModuleCat ℤ`, with set-like basis `(1, 0)` and
`(0, 1)`. -/
noncomputable def intPairComon : Comon (ModuleCat.{0} ℤ) where
  X := ModuleCat.of ℤ (ℤ × ℤ)
  comon := intPairComonObj

/-- The non-degenerate comonoid retraction from the rank-2 comonoid `ℤ × ℤ` onto the trivial
monoidal-unit comonoid `ℤ` in `ModuleCat ℤ`, with section `z ↦ (z, 0)` and retraction
`(a, b) ↦ a + b`. -/
noncomputable def intPairRetraction :
    ComonoidRetraction intPairComon (Comon.trivial (ModuleCat.{0} ℤ)) where
  ι := Comon.Hom.mk' (ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ))
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun (z : ℤ) ↦ ?_)
      change intPairCounit (z, (0 : ℤ)) = z
      rw [intPairCounit_apply, add_zero])
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun (z : ℤ) ↦ ?_)
      change intPairComul (z, (0 : ℤ)) =
        (ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ) ⊗ₘ ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ))
          ((1 : ℤ) ⊗ₜ[ℤ] z)
      rw [intPairComul_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
      change z • (((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ))) +
          (0 : ℤ) • (((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))) =
        ((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] (z, (0 : ℤ))
      rw [zero_smul, add_zero, ← TensorProduct.tmul_smul]
      simp)
  δ := Comon.Hom.mk' intPairCounit
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun _ ↦ ?_)
      rfl)
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun p ↦ ?_)
      rcases p with ⟨a, b⟩
      change (1 : ℤ) ⊗ₜ[ℤ] (intPairCounit (a, b)) =
        (intPairCounit ⊗ₘ intPairCounit) (intPairComul (a, b))
      rw [intPairComul_apply, map_add, map_smul, map_smul,
        ModuleCat.MonoidalCategory.tensorHom_tmul,
        ModuleCat.MonoidalCategory.tensorHom_tmul,
        intPairCounit_apply, intPairCounit_apply, intPairCounit_apply, add_zero, zero_add]
      have h1 : a • ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = (1 : ℤ) ⊗ₜ[ℤ] a := by
        rw [← TensorProduct.tmul_smul]; simp
      have h2 : b • ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = (1 : ℤ) ⊗ₜ[ℤ] b := by
        rw [← TensorProduct.tmul_smul]; simp
      rw [h1, h2, ← TensorProduct.tmul_add])
  retract := by
    refine Comon.ext (ModuleCat.hom_ext (LinearMap.ext fun (z : ℤ) ↦ ?_))
    change intPairCounit (z, (0 : ℤ)) = z
    rw [intPairCounit_apply, add_zero]

/-- Non-vacuity witness: the reduced comultiplication of `intPairRetraction` is nonzero (and
satisfies coassociativity by `reducedComul_coassoc`). -/
theorem intPairRetraction_reducedComul_ne_zero :
    intPairRetraction.reducedComul ≠ 0 := by
  intro hzero
  let ev : TensorProduct ℤ (ℤ × ℤ) (ℤ × ℤ) →ₗ[ℤ] ℤ :=
    TensorProduct.lift (LinearMap.mk₂ ℤ (fun (p q : ℤ × ℤ) ↦ p.2 * q.2)
      (fun p₁ p₂ q ↦ by simp [add_mul])
      (fun c p q ↦ by simp [mul_assoc])
      (fun p q₁ q₂ ↦ by simp [mul_add])
      (fun c p q ↦ by simp [mul_left_comm]))
  have h1 : ev (intPairRetraction.reducedComul.hom (0, 1)) = 0 := by
    rw [hzero]; rfl
  let idemM : ModuleCat.of ℤ (ℤ × ℤ) ⟶ ModuleCat.of ℤ (ℤ × ℤ) := intPairRetraction.idem.hom
  have hidem : idemM ((0 : ℤ), (1 : ℤ)) = (1, 0) := by
    change (intPairCounit (0, 1), (0 : ℤ)) = (1, 0)
    rw [intPairCounit_apply, zero_add]
  have hcom : intPairComul ((0 : ℤ), (1 : ℤ)) =
      ((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ)) := by
    rw [intPairComul_apply, zero_smul, one_smul, zero_add]
  have hR : (ModuleCat.of ℤ (ℤ × ℤ) ◁ idemM) (intPairComul ((0 : ℤ), (1 : ℤ))) =
      ((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)) := by
    rw [hcom, ModuleCat.MonoidalCategory.whiskerLeft_apply, hidem]
  have hL : (idemM ▷ ModuleCat.of ℤ (ℤ × ℤ)) (intPairComul ((0 : ℤ), (1 : ℤ))) =
      ((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ)) := by
    rw [hcom, ModuleCat.MonoidalCategory.whiskerRight_apply, hidem]
  have heval : (intPairRetraction.reducedComul.hom ((0 : ℤ), (1 : ℤ)) :
      TensorProduct ℤ (ℤ × ℤ) (ℤ × ℤ)) =
      ((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ)) -
      ((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)) -
      ((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ)) := by
    change intPairComul ((0 : ℤ), (1 : ℤ)) -
      (ModuleCat.of ℤ (ℤ × ℤ) ◁ idemM) (intPairComul ((0 : ℤ), (1 : ℤ))) -
      (idemM ▷ ModuleCat.of ℤ (ℤ × ℤ)) (intPairComul ((0 : ℤ), (1 : ℤ))) = _
    rw [hR, hL, hcom]
  have hev_tmul (p q : ℤ × ℤ) : ev (p ⊗ₜ[ℤ] q) = p.2 * q.2 :=
    TensorProduct.lift.tmul p q
  have h2 : ev (intPairRetraction.reducedComul.hom (0, 1)) = 1 := by
    rw [heval, map_sub, map_sub, hev_tmul, hev_tmul, hev_tmul]
    norm_num
  exact one_ne_zero (h2.symm.trans h1)

end Witness

end Papers.arxiv_2301_08462
