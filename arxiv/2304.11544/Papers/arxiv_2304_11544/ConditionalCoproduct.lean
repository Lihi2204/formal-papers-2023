/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfgang Herfort, Karl H. Hofmann,
   Francesco G. Russo, "A short note on coproducts of abelian pro-Lie groups", arXiv:2304.11544
   (v1), https://arxiv.org/abs/2304.11544v1, DOI: https://doi.org/10.1007/s00605-023-01915-1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11544.ConvergentFamily
import all PaperLib.Topology.TopologicalGroup.ProLieGroup.TopGrpCat

/-!
# Conditional Coproducts and Uniqueness up to Isomorphism (`arXiv:2304.11544v1`)

This module develops the API and uniqueness theory for conditional coproducts of topological groups
and abelian pro-Lie groups from `cond-3.tex` (`arXiv:2304.11544v1`,
2023-04-23), strictly inside `namespace Papers.arxiv_2304_11544` under standard Lean axioms:

1. **Conditional coproduct API (`\label{d:condprod}`, `cond-3.tex:174-184`)**:
   - Full subcategory API (`P : ObjectProperty TopGrpCat.{u}`) for
     `Papers.arxiv_2304_11544.IsConditionalCoproductOfSub` and
     `Papers.arxiv_2304_11544.IsConditionalCoproductSub` (convergence of coprojections, universal
     factorization, epimorphic uniqueness on coprojections, and transport along categorical
     isomorphisms).
   - Equivalence bridge (`isConditionalCoproductOf_iff_sub`, `isConditionalCoproduct_iff_sub`) and
     corresponding API in `AbProLieGrpCat` for `Papers.arxiv_2304_11544.IsConditionalCoproductOf`
     and `Papers.arxiv_2304_11544.IsConditionalCoproduct`.
2. **Uniqueness of conditional coproducts (`\label{p:condprodunique}`, `cond-3.tex:217-260`)**:
   - Canonical compatibility isomorphisms (`conditionalCoproductSubIso`,
     `conditionalCoproductIso`), unique isomorphism theorems
     (`isConditionalCoproductOfSub_unique_iso`, `isConditionalCoproductOf_unique_iso`), existence of
     isomorphisms (`isConditionalCoproductSub_nonempty_iso`, `isConditionalCoproduct_nonempty_iso`),
     and induced topological group isomorphisms (`conditionalCoproductSubContinuousMulEquiv`,
     `conditionalCoproductContinuousMulEquiv`).

## Main declarations

- `Papers.arxiv_2304_11544.IsConditionalCoproductOfSub.isConvergentInSub`,
  `Papers.arxiv_2304_11544.IsConditionalCoproductOfSub.existsUnique_lift`,
  `Papers.arxiv_2304_11544.IsConditionalCoproductOfSub.eq_of_comp_eq`,
  `Papers.arxiv_2304_11544.IsConditionalCoproductOfSub.of_iso`,
  `Papers.arxiv_2304_11544.IsConditionalCoproductSub.of_iso`
- `Papers.arxiv_2304_11544.isConditionalCoproductOf_iff_sub`,
  `Papers.arxiv_2304_11544.isConditionalCoproduct_iff_sub`,
  `Papers.arxiv_2304_11544.IsConditionalCoproductOf.isConvergentInAbProLie`,
  `Papers.arxiv_2304_11544.IsConditionalCoproductOf.existsUnique_lift`,
  `Papers.arxiv_2304_11544.IsConditionalCoproductOf.eq_of_comp_eq`,
  `Papers.arxiv_2304_11544.IsConditionalCoproductOf.of_iso`,
  `Papers.arxiv_2304_11544.IsConditionalCoproduct.of_iso`
- `Papers.arxiv_2304_11544.conditionalCoproductSubIso`,
  `Papers.arxiv_2304_11544.conditionalCoproductSubIso_hom_comp`,
  `Papers.arxiv_2304_11544.conditionalCoproductSubIso_inv_comp`,
  `Papers.arxiv_2304_11544.isConditionalCoproductOfSub_unique_iso`,
  `Papers.arxiv_2304_11544.isConditionalCoproductSub_nonempty_iso`,
  `Papers.arxiv_2304_11544.conditionalCoproductSubContinuousMulEquiv`,
  `Papers.arxiv_2304_11544.conditionalCoproductSubContinuousMulEquiv_apply_coproj`
- `Papers.arxiv_2304_11544.conditionalCoproductIso`,
  `Papers.arxiv_2304_11544.conditionalCoproductIso_hom_comp`,
  `Papers.arxiv_2304_11544.conditionalCoproductIso_inv_comp`,
  `Papers.arxiv_2304_11544.isConditionalCoproductOf_unique_iso`,
  `Papers.arxiv_2304_11544.isConditionalCoproduct_nonempty_iso`,
  `Papers.arxiv_2304_11544.conditionalCoproductContinuousMulEquiv`,
  `Papers.arxiv_2304_11544.conditionalCoproductContinuousMulEquiv_apply_coproj`

## Source correspondence

- `cond-3.tex` (`arXiv:2304.11544v1`, 2023-04-23):
  - `\label{d:condprod}` (`cond-3.tex:174-184`): conditional coproduct API and `AbProLieGrpCat`
    bridge (`Papers.arxiv_2304_11544.IsConditionalCoproductOfSub`,
    `Papers.arxiv_2304_11544.IsConditionalCoproductSub`,
    `Papers.arxiv_2304_11544.IsConditionalCoproductOf`,
    `Papers.arxiv_2304_11544.IsConditionalCoproduct`)
  - `\label{p:condprodunique}` (`cond-3.tex:217-260`):
    `Papers.arxiv_2304_11544.conditionalCoproductSubIso`,
    `Papers.arxiv_2304_11544.isConditionalCoproductOfSub_unique_iso`,
    `Papers.arxiv_2304_11544.conditionalCoproductIso`,
    `Papers.arxiv_2304_11544.isConditionalCoproductOf_unique_iso`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11544

open CategoryTheory Filter PaperLib TopologicalSpace
open scoped Topology

universe v u

section FullSubcategoryAPI

/-- The coprojections of a conditional coproduct in `P.FullSubcategory` form a convergent
family. -/
theorem IsConditionalCoproductOfSub.isConvergentInSub {P : ObjectProperty TopGrpCat.{u}}
    {J : Type v} {A : J → P.FullSubcategory} {G : P.FullSubcategory} {τ : ∀ j : J, A j ⟶ G}
    (hG : IsConditionalCoproductOfSub A G τ) :
    IsConvergentInSub τ :=
  ((isConditionalCoproductOfSub_iff A G τ).mp hG).1

/-- Universal factorization of any convergent family through a conditional coproduct in
`P.FullSubcategory`. -/
theorem IsConditionalCoproductOfSub.existsUnique_lift {P : ObjectProperty TopGrpCat.{u}}
    {J : Type v} {A : J → P.FullSubcategory} {G : P.FullSubcategory} {τ : ∀ j : J, A j ⟶ G}
    (hG : IsConditionalCoproductOfSub A G τ) {H : P.FullSubcategory} {ψ : ∀ j : J, A j ⟶ H}
    (hψ : IsConvergentInSub ψ) :
    ∃! ω : G ⟶ H, ∀ j : J, τ j ≫ ω = ψ j :=
  ((isConditionalCoproductOfSub_iff A G τ).mp hG).2 H ψ hψ

/-- Two morphisms out of a conditional coproduct in `P.FullSubcategory` agree once their
compositions with all coprojections agree. -/
theorem IsConditionalCoproductOfSub.eq_of_comp_eq {P : ObjectProperty TopGrpCat.{u}}
    {J : Type v} {A : J → P.FullSubcategory} {G H : P.FullSubcategory} {τ : ∀ j : J, A j ⟶ G}
    (hG : IsConditionalCoproductOfSub A G τ) {ω₁ ω₂ : G ⟶ H}
    (h : ∀ j : J, τ j ≫ ω₁ = τ j ≫ ω₂) :
    ω₁ = ω₂ := by
  have hconv : IsConvergentInSub fun j ↦ τ j ≫ ω₁ := hG.isConvergentInSub.comp_right ω₁
  obtain ⟨ω₀, -, huniq⟩ := hG.existsUnique_lift hconv
  exact (huniq ω₁ fun _ ↦ rfl).trans (huniq ω₂ fun j ↦ (h j).symm).symm

/-- Transporting a conditional coproduct in `P.FullSubcategory` along a categorical
isomorphism. -/
theorem IsConditionalCoproductOfSub.of_iso {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {G G' : P.FullSubcategory} {τ : ∀ j : J, A j ⟶ G}
    (hG : IsConditionalCoproductOfSub A G τ) (e : G ≅ G') :
    IsConditionalCoproductOfSub A G' fun j ↦ τ j ≫ e.hom := by
  refine (isConditionalCoproductOfSub_iff A G' _).mpr
    ⟨hG.isConvergentInSub.comp_right e.hom, fun H ψ hψ ↦ ?_⟩
  obtain ⟨ω₀, hω₀, huniq⟩ := hG.existsUnique_lift hψ
  refine ⟨e.inv ≫ ω₀, fun j ↦ ?_, fun ω hω ↦ ?_⟩
  · rw [Category.assoc, e.hom_inv_id_assoc, hω₀ j]
  · have hcomp : e.hom ≫ ω = ω₀ := huniq (e.hom ≫ ω) fun j ↦ by
      rw [← Category.assoc]
      exact hω j
    calc
      ω = (e.inv ≫ e.hom) ≫ ω := by rw [e.inv_hom_id, Category.id_comp]
      _ = e.inv ≫ ω₀ := by rw [Category.assoc, hcomp]

/-- An object isomorphic to a conditional coproduct in `P.FullSubcategory` is again a
conditional coproduct. -/
theorem IsConditionalCoproductSub.of_iso {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {G G' : P.FullSubcategory} (hG : IsConditionalCoproductSub A G)
    (e : G ≅ G') :
    IsConditionalCoproductSub A G' := by
  obtain ⟨τ, hτ⟩ := (isConditionalCoproductSub_iff A G).mp hG
  exact (isConditionalCoproductSub_iff A G').mpr ⟨fun j ↦ τ j ≫ e.hom, hτ.of_iso e⟩

end FullSubcategoryAPI

section AbProLieAPI

/-- Equivalence between `IsConditionalCoproductOf` in `AbProLieGrpCat` and the general
full-subcategory predicate `IsConditionalCoproductOfSub`. -/
theorem isConditionalCoproductOf_iff_sub {J : Type v} (A : J → AbProLieGrpCat.{u})
    (G : AbProLieGrpCat.{u}) (τ : ∀ j : J, A j ⟶ G) :
    IsConditionalCoproductOf A G τ ↔
      IsConditionalCoproductOfSub (P := TopGrpCat.isAbelianProLieProp) A G τ := by
  rw [isConditionalCoproductOf_iff, isConditionalCoproductOfSub_iff,
    isConvergentInAbProLie_iff_sub]
  refine and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun H ψ ↦ ?_
  rw [isConvergentInAbProLie_iff_sub]

/-- Equivalence between `IsConditionalCoproduct` in `AbProLieGrpCat` and the general
full-subcategory predicate `IsConditionalCoproductSub`. -/
theorem isConditionalCoproduct_iff_sub {J : Type v} (A : J → AbProLieGrpCat.{u})
    (G : AbProLieGrpCat.{u}) :
    IsConditionalCoproduct A G ↔
      IsConditionalCoproductSub (P := TopGrpCat.isAbelianProLieProp) A G := by
  simp only [isConditionalCoproduct_iff, isConditionalCoproductSub_iff,
    isConditionalCoproductOf_iff_sub]

/-- The coprojections of a conditional coproduct in `AbProLieGrpCat` form a convergent
family. -/
theorem IsConditionalCoproductOf.isConvergentInAbProLie {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {G : AbProLieGrpCat.{u}} {τ : ∀ j : J, A j ⟶ G}
    (hG : IsConditionalCoproductOf A G τ) :
    IsConvergentInAbProLie τ :=
  ((isConditionalCoproductOf_iff A G τ).mp hG).1

/-- Universal factorization of any convergent family through a conditional coproduct in
`AbProLieGrpCat`. -/
theorem IsConditionalCoproductOf.existsUnique_lift {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {G : AbProLieGrpCat.{u}} {τ : ∀ j : J, A j ⟶ G}
    (hG : IsConditionalCoproductOf A G τ) {H : AbProLieGrpCat.{u}} {ψ : ∀ j : J, A j ⟶ H}
    (hψ : IsConvergentInAbProLie ψ) :
    ∃! ω : G ⟶ H, ∀ j : J, τ j ≫ ω = ψ j :=
  ((isConditionalCoproductOf_iff A G τ).mp hG).2 H ψ hψ

/-- Two morphisms out of a conditional coproduct in `AbProLieGrpCat` agree once their
compositions with all coprojections agree. -/
theorem IsConditionalCoproductOf.eq_of_comp_eq {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {G H : AbProLieGrpCat.{u}} {τ : ∀ j : J, A j ⟶ G}
    (hG : IsConditionalCoproductOf A G τ) {ω₁ ω₂ : G ⟶ H}
    (h : ∀ j : J, τ j ≫ ω₁ = τ j ≫ ω₂) :
    ω₁ = ω₂ :=
  ((isConditionalCoproductOf_iff_sub A G τ).mp hG).eq_of_comp_eq h

/-- Transporting a conditional coproduct in `AbProLieGrpCat` along a categorical
isomorphism. -/
theorem IsConditionalCoproductOf.of_iso {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {G G' : AbProLieGrpCat.{u}} {τ : ∀ j : J, A j ⟶ G}
    (hG : IsConditionalCoproductOf A G τ) (e : G ≅ G') :
    IsConditionalCoproductOf A G' fun j ↦ τ j ≫ e.hom :=
  (isConditionalCoproductOf_iff_sub A G' _).mpr
    (((isConditionalCoproductOf_iff_sub A G τ).mp hG).of_iso e)

/-- An object isomorphic to a conditional coproduct in `AbProLieGrpCat` is again a
conditional coproduct. -/
theorem IsConditionalCoproduct.of_iso {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {G G' : AbProLieGrpCat.{u}} (hG : IsConditionalCoproduct A G) (e : G ≅ G') :
    IsConditionalCoproduct A G' :=
  (isConditionalCoproduct_iff_sub A G').mpr
    (((isConditionalCoproduct_iff_sub A G).mp hG).of_iso e)

end AbProLieAPI

section UniquenessInSubcategory

/-- The canonical isomorphism `G ≅ G'` between two conditional coproducts of the same family
`(A j)` in `P.FullSubcategory`, compatible with their coprojections `τ` and `τ'`. -/
noncomputable def conditionalCoproductSubIso {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {G G' : P.FullSubcategory} {τ : ∀ j : J, A j ⟶ G}
    {τ' : ∀ j : J, A j ⟶ G'} (hG : IsConditionalCoproductOfSub A G τ)
    (hG' : IsConditionalCoproductOfSub A G' τ') :
    G ≅ G' where
  hom := (hG.existsUnique_lift hG'.isConvergentInSub).choose
  inv := (hG'.existsUnique_lift hG.isConvergentInSub).choose
  hom_inv_id := by
    refine hG.eq_of_comp_eq fun j ↦ ?_
    have h1 := (hG.existsUnique_lift hG'.isConvergentInSub).choose_spec.1 j
    have h2 := (hG'.existsUnique_lift hG.isConvergentInSub).choose_spec.1 j
    rw [← Category.assoc, h1, h2, Category.comp_id]
  inv_hom_id := by
    refine hG'.eq_of_comp_eq fun j ↦ ?_
    have h1 := (hG.existsUnique_lift hG'.isConvergentInSub).choose_spec.1 j
    have h2 := (hG'.existsUnique_lift hG.isConvergentInSub).choose_spec.1 j
    rw [← Category.assoc, h2, h1, Category.comp_id]

@[simp]
theorem conditionalCoproductSubIso_hom_comp {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {G G' : P.FullSubcategory} {τ : ∀ j : J, A j ⟶ G}
    {τ' : ∀ j : J, A j ⟶ G'} (hG : IsConditionalCoproductOfSub A G τ)
    (hG' : IsConditionalCoproductOfSub A G' τ') (j : J) :
    τ j ≫ (conditionalCoproductSubIso hG hG').hom = τ' j :=
  (hG.existsUnique_lift hG'.isConvergentInSub).choose_spec.1 j

@[simp]
theorem conditionalCoproductSubIso_inv_comp {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {G G' : P.FullSubcategory} {τ : ∀ j : J, A j ⟶ G}
    {τ' : ∀ j : J, A j ⟶ G'} (hG : IsConditionalCoproductOfSub A G τ)
    (hG' : IsConditionalCoproductOfSub A G' τ') (j : J) :
    τ' j ≫ (conditionalCoproductSubIso hG hG').inv = τ j :=
  (hG'.existsUnique_lift hG.isConvergentInSub).choose_spec.1 j

/-- Any two conditional coproducts `(G, τ)` and `(G', τ')` of the same family in a full
subcategory `P.FullSubcategory` of `TopGrpCat` admit a unique isomorphism `lam : G ≅ G'` satisfying
`τ j ≫ lam.hom = τ' j` for all `j : J`. -/
theorem isConditionalCoproductOfSub_unique_iso {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {G G' : P.FullSubcategory} {τ : ∀ j : J, A j ⟶ G}
    {τ' : ∀ j : J, A j ⟶ G'} (hG : IsConditionalCoproductOfSub A G τ)
    (hG' : IsConditionalCoproductOfSub A G' τ') :
    ∃! lam : G ≅ G', ∀ j : J, τ j ≫ lam.hom = τ' j := by
  refine ⟨conditionalCoproductSubIso hG hG', conditionalCoproductSubIso_hom_comp hG hG', ?_⟩
  intro lam hlam
  refine CategoryTheory.Iso.ext ?_
  exact hG.eq_of_comp_eq fun j ↦
    (hlam j).trans (conditionalCoproductSubIso_hom_comp hG hG' j).symm

/-- Any two conditional coproducts of the same family in `P.FullSubcategory` are isomorphic. -/
theorem isConditionalCoproductSub_nonempty_iso {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {G G' : P.FullSubcategory} (hG : IsConditionalCoproductSub A G)
    (hG' : IsConditionalCoproductSub A G') :
    Nonempty (G ≅ G') := by
  obtain ⟨_, hτ⟩ := (isConditionalCoproductSub_iff A G).mp hG
  obtain ⟨_, hτ'⟩ := (isConditionalCoproductSub_iff A G').mp hG'
  exact ⟨conditionalCoproductSubIso hτ hτ'⟩

/-- The topological group isomorphism `G.obj ≃ₜ* G'.obj` induced by two conditional coproducts of
the same family in `P.FullSubcategory`. -/
noncomputable def conditionalCoproductSubContinuousMulEquiv {P : ObjectProperty TopGrpCat.{u}}
    {J : Type v} {A : J → P.FullSubcategory} {G G' : P.FullSubcategory} {τ : ∀ j : J, A j ⟶ G}
    {τ' : ∀ j : J, A j ⟶ G'} (hG : IsConditionalCoproductOfSub A G τ)
    (hG' : IsConditionalCoproductOfSub A G' τ') :
    G.obj ≃ₜ* G'.obj :=
  (P.ι.mapIso (conditionalCoproductSubIso hG hG')).toContinuousMulEquiv

@[simp]
theorem conditionalCoproductSubContinuousMulEquiv_apply_coproj {P : ObjectProperty TopGrpCat.{u}}
    {J : Type v} {A : J → P.FullSubcategory} {G G' : P.FullSubcategory} {τ : ∀ j : J, A j ⟶ G}
    {τ' : ∀ j : J, A j ⟶ G'} (hG : IsConditionalCoproductOfSub A G τ)
    (hG' : IsConditionalCoproductOfSub A G' τ') (j : J) (a : (A j).obj) :
    conditionalCoproductSubContinuousMulEquiv hG hG' (TopGrpCat.fullSubcategoryToHom (τ j) a) =
      TopGrpCat.fullSubcategoryToHom (τ' j) a := by
  have hcomp :=
    congrArg TopGrpCat.fullSubcategoryToHom (conditionalCoproductSubIso_hom_comp hG hG' j)
  rw [TopGrpCat.fullSubcategoryToHom_comp] at hcomp
  exact DFunLike.congr_fun hcomp a

end UniquenessInSubcategory

section UniquenessInAbProLie

/-- The canonical isomorphism `G ≅ G'` between two conditional coproducts of the same family in
`AbProLieGrpCat`, compatible with their coprojections `τ` and `τ'`. -/
noncomputable def conditionalCoproductIso {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {G G' : AbProLieGrpCat.{u}} {τ : ∀ j : J, A j ⟶ G} {τ' : ∀ j : J, A j ⟶ G'}
    (hG : IsConditionalCoproductOf A G τ) (hG' : IsConditionalCoproductOf A G' τ') :
    G ≅ G' :=
  conditionalCoproductSubIso
    ((isConditionalCoproductOf_iff_sub A G τ).mp hG)
    ((isConditionalCoproductOf_iff_sub A G' τ').mp hG')

@[simp]
theorem conditionalCoproductIso_hom_comp {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {G G' : AbProLieGrpCat.{u}} {τ : ∀ j : J, A j ⟶ G} {τ' : ∀ j : J, A j ⟶ G'}
    (hG : IsConditionalCoproductOf A G τ) (hG' : IsConditionalCoproductOf A G' τ') (j : J) :
    τ j ≫ (conditionalCoproductIso hG hG').hom = τ' j :=
  conditionalCoproductSubIso_hom_comp
    ((isConditionalCoproductOf_iff_sub A G τ).mp hG)
    ((isConditionalCoproductOf_iff_sub A G' τ').mp hG') j

@[simp]
theorem conditionalCoproductIso_inv_comp {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {G G' : AbProLieGrpCat.{u}} {τ : ∀ j : J, A j ⟶ G} {τ' : ∀ j : J, A j ⟶ G'}
    (hG : IsConditionalCoproductOf A G τ) (hG' : IsConditionalCoproductOf A G' τ') (j : J) :
    τ' j ≫ (conditionalCoproductIso hG hG').inv = τ j :=
  conditionalCoproductSubIso_inv_comp
    ((isConditionalCoproductOf_iff_sub A G τ).mp hG)
    ((isConditionalCoproductOf_iff_sub A G' τ').mp hG') j

/-- Any two conditional coproducts `(G, τ)` and `(G', τ')` of the same family in `AbProLieGrpCat`
admit a unique isomorphism `lam : G ≅ G'` satisfying `τ j ≫ lam.hom = τ' j` for all `j : J`. -/
theorem isConditionalCoproductOf_unique_iso {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {G G' : AbProLieGrpCat.{u}} {τ : ∀ j : J, A j ⟶ G} {τ' : ∀ j : J, A j ⟶ G'}
    (hG : IsConditionalCoproductOf A G τ) (hG' : IsConditionalCoproductOf A G' τ') :
    ∃! lam : G ≅ G', ∀ j : J, τ j ≫ lam.hom = τ' j :=
  isConditionalCoproductOfSub_unique_iso
    ((isConditionalCoproductOf_iff_sub A G τ).mp hG)
    ((isConditionalCoproductOf_iff_sub A G' τ').mp hG')

/-- Any two conditional coproducts of the same family in `AbProLieGrpCat` are isomorphic. -/
theorem isConditionalCoproduct_nonempty_iso {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {G G' : AbProLieGrpCat.{u}} (hG : IsConditionalCoproduct A G)
    (hG' : IsConditionalCoproduct A G') :
    Nonempty (G ≅ G') :=
  isConditionalCoproductSub_nonempty_iso
    ((isConditionalCoproduct_iff_sub A G).mp hG)
    ((isConditionalCoproduct_iff_sub A G').mp hG')

/-- The topological group isomorphism `G ≃ₜ* G'` between two conditional coproducts of the same
family in `AbProLieGrpCat`. -/
noncomputable def conditionalCoproductContinuousMulEquiv {J : Type v}
    {A : J → AbProLieGrpCat.{u}} {G G' : AbProLieGrpCat.{u}} {τ : ∀ j : J, A j ⟶ G}
    {τ' : ∀ j : J, A j ⟶ G'} (hG : IsConditionalCoproductOf A G τ)
    (hG' : IsConditionalCoproductOf A G' τ') :
    G ≃ₜ* G' :=
  conditionalCoproductSubContinuousMulEquiv
    ((isConditionalCoproductOf_iff_sub A G τ).mp hG)
    ((isConditionalCoproductOf_iff_sub A G' τ').mp hG')

@[simp]
theorem conditionalCoproductContinuousMulEquiv_apply_coproj {J : Type v}
    {A : J → AbProLieGrpCat.{u}} {G G' : AbProLieGrpCat.{u}} {τ : ∀ j : J, A j ⟶ G}
    {τ' : ∀ j : J, A j ⟶ G'} (hG : IsConditionalCoproductOf A G τ)
    (hG' : IsConditionalCoproductOf A G' τ') (j : J) (a : A j) :
    conditionalCoproductContinuousMulEquiv hG hG' (τ j a) = τ' j a :=
  conditionalCoproductSubContinuousMulEquiv_apply_coproj
    ((isConditionalCoproductOf_iff_sub A G τ).mp hG)
    ((isConditionalCoproductOf_iff_sub A G' τ').mp hG') j a

end UniquenessInAbProLie

end Papers.arxiv_2304_11544
