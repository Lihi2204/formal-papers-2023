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

public import PaperLib.Topology.TopologicalGroup.ProLieGroup.Basic
public import PaperLib.Topology.TopologicalGroup.ProLieGroup.LieQuotient
public import PaperLib.Topology.TopologicalGroup.ProLieGroup.ProjectiveLimit
public import PaperLib.Topology.TopologicalGroup.ProLieGroup.TopGrpCat

/-!
# Definitions for Convergent Families and Conditional Coproducts (`arXiv:2304.11544v1`)

This module collects the paper's core definitions from
`cond-3.tex` (`arXiv:2304.11544v1`, 2023-04-23), strictly inside
`namespace Papers.arxiv_2304_11544`:

1. **Convergent families (`\label{d:convergent}`, `cond-3.tex:138-148`)**:
   - `IsConvergentFamily`: convergence of a family of continuous group homomorphisms
     $(\phi_j \colon A_j \to H)_{j \in J}$ into a topological group $H$,
   - `IsConvergentInTopGrp`, `IsConvergentInSub`, `IsConvergentInAbProLie`: categorical
     specializations in `TopGrpCat`, arbitrary full subcategories `P.FullSubcategory`, and
     `AbProLieGrpCat`.
2. **Conditional coproducts (`\label{d:condprod}`, `cond-3.tex:174-184`)**:
   - `IsConditionalCoproductOfSub`, `IsConditionalCoproductSub`: universal property in any full
     subcategory `P.FullSubcategory` of `TopGrpCat`,
   - `IsConditionalCoproductOf`, `IsConditionalCoproduct`: universal property in
     `AbProLieGrpCat`.
-/

public section

namespace Papers.arxiv_2304_11544

open CategoryTheory Filter PaperLib TopologicalSpace
open scoped Topology

universe v u

section ConvergentDefinitions

/-- A family `φ : ∀ j : J, A j →ₜ* H` of continuous group homomorphisms into a topological group
`H` is **convergent** (`IsConvergentFamily`) if for every identity
neighborhood $U \in \mathcal{N}(1_H)$, the set $\{j \in J \mid \phi_j(A_j) \not\subseteq U\}$ is
finite. -/
def IsConvergentFamily {J : Type*} {A : J → Type*} {H : Type*} [∀ j, Group (A j)]
    [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H] (φ : ∀ j : J, A j →ₜ* H) :
    Prop :=
  ∀ U ∈ 𝓝 (1 : H), {j : J | ¬ Set.range (φ j) ⊆ U}.Finite

/-- Definitional characterization of `IsConvergentFamily`. -/
theorem isConvergentFamily_def {J : Type*} {A : J → Type*} {H : Type*} [∀ j, Group (A j)]
    [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H] (φ : ∀ j : J, A j →ₜ* H) :
    IsConvergentFamily φ = ∀ U ∈ 𝓝 (1 : H), {j : J | ¬ Set.range (φ j) ⊆ U}.Finite :=
  propext Iff.rfl

@[simp, grind =]
theorem isConvergentFamily_iff {J : Type*} {A : J → Type*} {H : Type*} [∀ j, Group (A j)]
    [∀ j, TopologicalSpace (A j)] [Group H] [TopologicalSpace H] (φ : ∀ j : J, A j →ₜ* H) :
    IsConvergentFamily φ ↔ ∀ U ∈ 𝓝 (1 : H), {j : J | ¬ Set.range (φ j) ⊆ U}.Finite :=
  Iff.rfl

/-- A family of morphisms `φ : ∀ j : J, A j ⟶ H` in `TopGrpCat` is **convergent**
(`IsConvergentInTopGrp`) if its underlying family of continuous homomorphisms is convergent. -/
def IsConvergentInTopGrp {J : Type v} {A : J → TopGrpCat.{u}} {H : TopGrpCat.{u}}
    (φ : ∀ j : J, A j ⟶ H) : Prop :=
  IsConvergentFamily fun j ↦ TopGrpCat.toContinuousMonoidHom (φ j)

/-- Definitional characterization of `IsConvergentInTopGrp`. -/
theorem isConvergentInTopGrp_def {J : Type v} {A : J → TopGrpCat.{u}} {H : TopGrpCat.{u}}
    (φ : ∀ j : J, A j ⟶ H) :
    IsConvergentInTopGrp φ =
      IsConvergentFamily fun j ↦ TopGrpCat.toContinuousMonoidHom (φ j) :=
  propext Iff.rfl

@[simp, grind =]
theorem isConvergentInTopGrp_iff {J : Type v} {A : J → TopGrpCat.{u}} {H : TopGrpCat.{u}}
    (φ : ∀ j : J, A j ⟶ H) :
    IsConvergentInTopGrp φ ↔
      ∀ U ∈ 𝓝 (1 : H), {j : J | ¬ Set.range (φ j : A j → H) ⊆ U}.Finite := by
  rw [isConvergentInTopGrp_def, isConvergentFamily_iff]
  refine forall₂_congr fun U _ ↦ ?_
  have hr : ∀ j : J,
      Set.range (TopGrpCat.toContinuousMonoidHom (φ j)) = Set.range (φ j : A j → H) := by
    intro j
    ext y
    simp
  simp_rw [hr]

/-- A family of morphisms `φ : ∀ j : J, A j ⟶ H` in a full subcategory `P.FullSubcategory` of
`TopGrpCat` is **convergent** (`IsConvergentInSub`) if its underlying family of continuous
homomorphisms is convergent. -/
def IsConvergentInSub {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {H : P.FullSubcategory} (φ : ∀ j : J, A j ⟶ H) : Prop :=
  IsConvergentFamily fun j ↦ TopGrpCat.fullSubcategoryToHom (φ j)

/-- Definitional characterization of `IsConvergentInSub`. -/
theorem isConvergentInSub_def {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {H : P.FullSubcategory} (φ : ∀ j : J, A j ⟶ H) :
    IsConvergentInSub φ =
      IsConvergentFamily fun j ↦ TopGrpCat.fullSubcategoryToHom (φ j) :=
  propext Iff.rfl

@[grind =]
theorem isConvergentInSub_iff {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    {A : J → P.FullSubcategory} {H : P.FullSubcategory} (φ : ∀ j : J, A j ⟶ H) :
    IsConvergentInSub φ ↔
      IsConvergentFamily fun j ↦ TopGrpCat.fullSubcategoryToHom (φ j) :=
  Iff.rfl

/-- A family of morphisms `φ : ∀ j : J, A j ⟶ H` in `AbProLieGrpCat` is **convergent**
(`IsConvergentInAbProLie`) if its underlying family of continuous homomorphisms is convergent. -/
def IsConvergentInAbProLie {J : Type v} {A : J → AbProLieGrpCat.{u}} {H : AbProLieGrpCat.{u}}
    (φ : ∀ j : J, A j ⟶ H) : Prop :=
  IsConvergentFamily fun j ↦ AbProLieGrpCat.toContinuousMonoidHom (φ j)

/-- Definitional characterization of `IsConvergentInAbProLie`. -/
theorem isConvergentInAbProLie_def {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {H : AbProLieGrpCat.{u}} (φ : ∀ j : J, A j ⟶ H) :
    IsConvergentInAbProLie φ =
      IsConvergentFamily fun j ↦ AbProLieGrpCat.toContinuousMonoidHom (φ j) :=
  propext Iff.rfl

@[grind =]
theorem isConvergentInAbProLie_iff {J : Type v} {A : J → AbProLieGrpCat.{u}}
    {H : AbProLieGrpCat.{u}} (φ : ∀ j : J, A j ⟶ H) :
    IsConvergentInAbProLie φ ↔
      IsConvergentFamily fun j ↦ AbProLieGrpCat.toContinuousMonoidHom (φ j) :=
  Iff.rfl

end ConvergentDefinitions

section ConditionalCoproductDefinitions

/-- In a full subcategory `P.FullSubcategory` of `TopGrpCat`, an object `G` together with a family
of morphisms `τ : ∀ j : J, A j ⟶ G` is a **conditional coproduct**
(`IsConditionalCoproductOfSub`) of `A` if `τ` is convergent and every convergent family
`ψ : ∀ j : J, A j ⟶ H` in `P.FullSubcategory` factors uniquely through `τ`. -/
def IsConditionalCoproductOfSub {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    (A : J → P.FullSubcategory) (G : P.FullSubcategory) (τ : ∀ j : J, A j ⟶ G) : Prop :=
  IsConvergentInSub τ ∧
    ∀ (H : P.FullSubcategory) (ψ : ∀ j : J, A j ⟶ H),
      IsConvergentInSub ψ →
        ∃! ω : G ⟶ H, ∀ j : J, τ j ≫ ω = ψ j

/-- Definitional characterization of `IsConditionalCoproductOfSub`. -/
theorem isConditionalCoproductOfSub_def {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    (A : J → P.FullSubcategory) (G : P.FullSubcategory) (τ : ∀ j : J, A j ⟶ G) :
    IsConditionalCoproductOfSub A G τ =
      (IsConvergentInSub τ ∧
        ∀ (H : P.FullSubcategory) (ψ : ∀ j : J, A j ⟶ H),
          IsConvergentInSub ψ →
            ∃! ω : G ⟶ H, ∀ j : J, τ j ≫ ω = ψ j) :=
  propext Iff.rfl

@[grind =]
theorem isConditionalCoproductOfSub_iff {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    (A : J → P.FullSubcategory) (G : P.FullSubcategory) (τ : ∀ j : J, A j ⟶ G) :
    IsConditionalCoproductOfSub A G τ ↔
      IsConvergentInSub τ ∧
        ∀ (H : P.FullSubcategory) (ψ : ∀ j : J, A j ⟶ H),
          IsConvergentInSub ψ →
            ∃! ω : G ⟶ H, ∀ j : J, τ j ≫ ω = ψ j :=
  Iff.rfl

/-- An object `G` in `P.FullSubcategory` is a **conditional coproduct**
(`IsConditionalCoproductSub`) of `A` if there exists a family of coprojections
`τ : ∀ j : J, A j ⟶ G` satisfying `IsConditionalCoproductOfSub A G τ`. -/
def IsConditionalCoproductSub {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    (A : J → P.FullSubcategory) (G : P.FullSubcategory) : Prop :=
  ∃ τ : ∀ j : J, A j ⟶ G, IsConditionalCoproductOfSub A G τ

/-- Definitional characterization of `IsConditionalCoproductSub`. -/
theorem isConditionalCoproductSub_def {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    (A : J → P.FullSubcategory) (G : P.FullSubcategory) :
    IsConditionalCoproductSub A G =
      ∃ τ : ∀ j : J, A j ⟶ G, IsConditionalCoproductOfSub A G τ :=
  propext Iff.rfl

@[grind =]
theorem isConditionalCoproductSub_iff {P : ObjectProperty TopGrpCat.{u}} {J : Type v}
    (A : J → P.FullSubcategory) (G : P.FullSubcategory) :
    IsConditionalCoproductSub A G ↔
      ∃ τ : ∀ j : J, A j ⟶ G, IsConditionalCoproductOfSub A G τ :=
  Iff.rfl

/-- In `AbProLieGrpCat`, an object `G` together with morphisms `τ : ∀ j : J, A j ⟶ G` is a
**conditional coproduct** (`IsConditionalCoproductOf`) of `A` if `τ` is
convergent and every convergent family `ψ : ∀ j : J, A j ⟶ H` in `AbProLieGrpCat` factors uniquely
through `τ`. -/
def IsConditionalCoproductOf {J : Type v} (A : J → AbProLieGrpCat.{u}) (G : AbProLieGrpCat.{u})
    (τ : ∀ j : J, A j ⟶ G) : Prop :=
  IsConvergentInAbProLie τ ∧
    ∀ (H : AbProLieGrpCat.{u}) (ψ : ∀ j : J, A j ⟶ H),
      IsConvergentInAbProLie ψ →
        ∃! ω : G ⟶ H, ∀ j : J, τ j ≫ ω = ψ j

/-- Definitional characterization of `IsConditionalCoproductOf`. -/
theorem isConditionalCoproductOf_def {J : Type v} (A : J → AbProLieGrpCat.{u})
    (G : AbProLieGrpCat.{u}) (τ : ∀ j : J, A j ⟶ G) :
    IsConditionalCoproductOf A G τ =
      (IsConvergentInAbProLie τ ∧
        ∀ (H : AbProLieGrpCat.{u}) (ψ : ∀ j : J, A j ⟶ H),
          IsConvergentInAbProLie ψ →
            ∃! ω : G ⟶ H, ∀ j : J, τ j ≫ ω = ψ j) :=
  propext Iff.rfl

@[grind =]
theorem isConditionalCoproductOf_iff {J : Type v} (A : J → AbProLieGrpCat.{u})
    (G : AbProLieGrpCat.{u}) (τ : ∀ j : J, A j ⟶ G) :
    IsConditionalCoproductOf A G τ ↔
      IsConvergentInAbProLie τ ∧
        ∀ (H : AbProLieGrpCat.{u}) (ψ : ∀ j : J, A j ⟶ H),
          IsConvergentInAbProLie ψ →
            ∃! ω : G ⟶ H, ∀ j : J, τ j ≫ ω = ψ j :=
  Iff.rfl

/-- An object `G` of `AbProLieGrpCat` is a **conditional coproduct** (`IsConditionalCoproduct`)
of `A` if there exists a family of coprojections `τ : ∀ j : J, A j ⟶ G` satisfying
`IsConditionalCoproductOf A G τ`. -/
def IsConditionalCoproduct {J : Type v} (A : J → AbProLieGrpCat.{u})
    (G : AbProLieGrpCat.{u}) : Prop :=
  ∃ τ : ∀ j : J, A j ⟶ G, IsConditionalCoproductOf A G τ

/-- Definitional characterization of `IsConditionalCoproduct`. -/
theorem isConditionalCoproduct_def {J : Type v} (A : J → AbProLieGrpCat.{u})
    (G : AbProLieGrpCat.{u}) :
    IsConditionalCoproduct A G =
      ∃ τ : ∀ j : J, A j ⟶ G, IsConditionalCoproductOf A G τ :=
  propext Iff.rfl

@[grind =]
theorem isConditionalCoproduct_iff {J : Type v} (A : J → AbProLieGrpCat.{u})
    (G : AbProLieGrpCat.{u}) :
    IsConditionalCoproduct A G ↔
      ∃ τ : ∀ j : J, A j ⟶ G, IsConditionalCoproductOf A G τ :=
  Iff.rfl

end ConditionalCoproductDefinitions

end Papers.arxiv_2304_11544
