module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, Miroslav Husek, Jiri Rosicky,
   Walter Tholen, "Smallness in Topology", arXiv:2302.00050 (arXiv:2302.00050v1),
   https://arxiv.org/abs/2302.00050v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.SetTheory.Cardinal.Cofinality.Basic

import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Data.Set.Finite.Lattice

/-!
# Categorical Smallness Notions and Colimit Closure

This module develops the categorical definitions of finite and `λ`-smallness (presentability,
generation, and continuous-chain smallness relative to a morphism class `M`), their basic
structural properties (monotonicity, retract and isomorphism closure, initial-object smallness,
and categorical presentability bridges), the equivalence with the coupled factorization condition
via cofinal upper-set restrictions `Set.Ici k`, and closure of morphism classes under directed
colimits and colimits of continuous chains, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_00050.PreservesColimitFactorization`,
  `Papers.arxiv_2302_00050.CoupledColimitFactorization`,
  `Papers.arxiv_2302_00050.DiagramIn`: colimit factorization and `M`-diagram predicates.
- `Papers.arxiv_2302_00050.IsFinitelyPresentableObj`,
  `Papers.arxiv_2302_00050.IsFinitelyGeneratedWRT`,
  `Papers.arxiv_2302_00050.IsFinitelyGeneratedObj`,
  `Papers.arxiv_2302_00050.IsFinitelySmallWRT`: poset-directed and continuous-chain smallness,
  together with `λ`-generalizations `IsLambdaPresentableObj`, `IsLambdaGeneratedWRT`,
  `IsLambdaGeneratedObj`, and `IsLambdaSmallWRT`.
- `Papers.arxiv_2302_00050.isFinitelyGeneratedWRT_iff_coupled`,
  `Papers.arxiv_2302_00050.isFinitelySmallWRT_iff_coupled`,
  `Papers.arxiv_2302_00050.PreservesColimitFactorization.exists_eq_of_ge`: equivalence with the
  coupled factorization condition via cofinal upper-set restrictions `Set.Ici k`.
- `Papers.arxiv_2302_00050.IsClosedUnderDirectedColimits`,
  `Papers.arxiv_2302_00050.IsClosedUnderContinuousChains`: closure of morphism classes under
  directed colimits and colimits of continuous chains.

## Source correspondence

- `arXiv:2302.00050v1`, Section 1 (`main.tex:100-130`): `IsFinitelySmallWRT`, `IsLambdaSmallWRT`.
- `arXiv:2302.00050v1`, Definition 2.1 (`main.tex:242-258`): `IsFinitelyPresentableObj`,
  `IsFinitelyGeneratedObj`, `IsFinitelyGeneratedWRT`, `IsFinitelySmallWRT`.
- `arXiv:2302.00050v1`, Remark 2.2 (`main.tex:260-280`): `isFinitelyGeneratedWRT_iff_coupled`,
  `isFinitelySmallWRT_iff_coupled`, `PreservesColimitFactorization.exists_eq_of_ge`.
- `arXiv:2302.00050v1`, Section 3 (`main.tex:319-330`): `IsClosedUnderDirectedColimits`,
  `IsClosedUnderContinuousChains`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00050

open CategoryTheory Limits Cardinal

universe w w' v₁ u₁

section ColimitFactorization

variable {C : Type u₁} [Category.{v₁} C]

/-- Essential unique factorization of morphisms from `X` through a cocone `c` of `D`: every
morphism `X ⟶ c.pt` factors through some cocone leg `c.ι.app i`, and any two morphisms
`X ⟶ D.obj i` equalized by `c.ι.app i` are merged by some diagram morphism `i ⟶ j`. -/
def PreservesColimitFactorization {J : Type w} [Category.{w'} J]
    (D : J ⥤ C) (c : Cocone D) (X : C) : Prop :=
  (∀ f : X ⟶ c.pt, ∃ (i : J) (g : X ⟶ D.obj i), g ≫ c.ι.app i = f) ∧
    ∀ (i : J) (g g' : X ⟶ D.obj i),
      g ≫ c.ι.app i = g' ≫ c.ι.app i →
        ∃ (j : J) (hij : i ⟶ j), g ≫ D.map hij = g' ≫ D.map hij

theorem preservesColimitFactorization_def {J : Type w} [Category.{w'} J]
    (D : J ⥤ C) (c : Cocone D) (X : C) :
    PreservesColimitFactorization D c X =
      ((∀ f : X ⟶ c.pt, ∃ (i : J) (g : X ⟶ D.obj i), g ≫ c.ι.app i = f) ∧
        ∀ (i : J) (g g' : X ⟶ D.obj i),
          g ≫ c.ι.app i = g' ≫ c.ι.app i →
            ∃ (j : J) (hij : i ⟶ j), g ≫ D.map hij = g' ≫ D.map hij) := by
  rfl

@[simp, grind =]
theorem preservesColimitFactorization_iff {J : Type w} [Category.{w'} J]
    {D : J ⥤ C} {c : Cocone D} {X : C} :
    PreservesColimitFactorization D c X ↔
      (∀ f : X ⟶ c.pt, ∃ (i : J) (g : X ⟶ D.obj i), g ≫ c.ι.app i = f) ∧
        ∀ (i : J) (g g' : X ⟶ D.obj i),
          g ≫ c.ι.app i = g' ≫ c.ι.app i →
            ∃ (j : J) (hij : i ⟶ j), g ≫ D.map hij = g' ≫ D.map hij :=
  Iff.rfl

/-- Coupled existential factorization of morphisms `f : X ⟶ c.pt` through some stage `i : J`
together with essential uniqueness at that stage `i`. -/
def CoupledColimitFactorization {J : Type w} [Category.{w'} J]
    (D : J ⥤ C) (c : Cocone D) (X : C) : Prop :=
  ∀ f : X ⟶ c.pt, ∃ i : J,
    (∃ g : X ⟶ D.obj i, g ≫ c.ι.app i = f) ∧
      ∀ g g' : X ⟶ D.obj i, g ≫ c.ι.app i = f → g' ≫ c.ι.app i = f →
        ∃ (j : J) (hij : i ⟶ j), g ≫ D.map hij = g' ≫ D.map hij

theorem coupledColimitFactorization_def {J : Type w} [Category.{w'} J]
    (D : J ⥤ C) (c : Cocone D) (X : C) :
    CoupledColimitFactorization D c X =
      ∀ f : X ⟶ c.pt, ∃ i : J,
        (∃ g : X ⟶ D.obj i, g ≫ c.ι.app i = f) ∧
          ∀ g g' : X ⟶ D.obj i, g ≫ c.ι.app i = f → g' ≫ c.ι.app i = f →
            ∃ (j : J) (hij : i ⟶ j), g ≫ D.map hij = g' ≫ D.map hij := by
  rfl

@[simp, grind =]
theorem coupledColimitFactorization_iff {J : Type w} [Category.{w'} J]
    {D : J ⥤ C} {c : Cocone D} {X : C} :
    CoupledColimitFactorization D c X ↔
      ∀ f : X ⟶ c.pt, ∃ i : J,
        (∃ g : X ⟶ D.obj i, g ≫ c.ι.app i = f) ∧
          ∀ g g' : X ⟶ D.obj i, g ≫ c.ι.app i = f → g' ≫ c.ι.app i = f →
            ∃ (j : J) (hij : i ⟶ j), g ≫ D.map hij = g' ≫ D.map hij :=
  Iff.rfl

/-- Extract existence of a stage factorization from `PreservesColimitFactorization`. -/
theorem PreservesColimitFactorization.exists_hom {J : Type w} [Category.{w'} J]
    {D : J ⥤ C} {c : Cocone D} {X : C} (h : PreservesColimitFactorization D c X)
    (f : X ⟶ c.pt) : ∃ (i : J) (g : X ⟶ D.obj i), g ≫ c.ι.app i = f :=
  h.1 f

/-- Extract stagewise essential uniqueness from `PreservesColimitFactorization`. -/
theorem PreservesColimitFactorization.exists_eq {J : Type w} [Category.{w'} J]
    {D : J ⥤ C} {c : Cocone D} {X : C} (h : PreservesColimitFactorization D c X)
    {i : J} (g g' : X ⟶ D.obj i) (hgg' : g ≫ c.ι.app i = g' ≫ c.ι.app i) :
    ∃ (j : J) (hij : i ⟶ j), g ≫ D.map hij = g' ≫ D.map hij :=
  h.2 i g g' hgg'

/-- Over a filtered index category `J`, any two factorizations at possibly distinct stages `i₁, i₂`
that agree in `c.pt` are merged at a common later stage `k`. -/
theorem PreservesColimitFactorization.exists_eq₂ {J : Type w} [Category.{w'} J] [IsFiltered J]
    {D : J ⥤ C} {c : Cocone D} {X : C} (h : PreservesColimitFactorization D c X)
    {i₁ i₂ : J} (g₁ : X ⟶ D.obj i₁) (g₂ : X ⟶ D.obj i₂)
    (hg : g₁ ≫ c.ι.app i₁ = g₂ ≫ c.ι.app i₂) :
    ∃ (k : J) (u₁ : i₁ ⟶ k) (u₂ : i₂ ⟶ k), g₁ ≫ D.map u₁ = g₂ ≫ D.map u₂ := by
  let m := IsFiltered.max i₁ i₂
  let u₁ : i₁ ⟶ m := IsFiltered.leftToMax i₁ i₂
  let u₂ : i₂ ⟶ m := IsFiltered.rightToMax i₁ i₂
  have hm : (g₁ ≫ D.map u₁) ≫ c.ι.app m = (g₂ ≫ D.map u₂) ≫ c.ι.app m := by
    simp only [Category.assoc, c.w, hg]
  obtain ⟨k, hk, heq⟩ := h.exists_eq (g₁ ≫ D.map u₁) (g₂ ≫ D.map u₂) hm
  exact ⟨k, u₁ ≫ hk, u₂ ≫ hk, by simpa only [Functor.map_comp, Category.assoc] using heq⟩

/-- `PreservesColimitFactorization` immediately implies `CoupledColimitFactorization`. -/
theorem PreservesColimitFactorization.coupledColimitFactorization
    {J : Type w} [Category.{w'} J] {D : J ⥤ C} {c : Cocone D} {X : C}
    (h : PreservesColimitFactorization D c X) : CoupledColimitFactorization D c X := by
  intro f
  obtain ⟨i, g, hg⟩ := h.1 f
  exact ⟨i, ⟨g, hg⟩, fun g₁ g₂ h₁ h₂ ↦ h.2 i g₁ g₂ (h₁.trans h₂.symm)⟩

/-- Strengthened uniqueness condition: for any `k ≥ i` in a preorder `J`, any two morphisms
`h, h' : X ⟶ D.obj k` equalized by `c.ι.app k` are merged by some connecting map `k ≤ j`. -/
theorem PreservesColimitFactorization.exists_eq_of_ge {J : Type w} [Preorder J]
    {D : J ⥤ C} {c : Cocone D} {X : C} (hX : PreservesColimitFactorization D c X)
    {i k : J} (_hik : i ≤ k) {f : X ⟶ c.pt} (h h' : X ⟶ D.obj k)
    (hh : h ≫ c.ι.app k = f) (hh' : h' ≫ c.ι.app k = f) :
    ∃ (j : J) (hkj : k ≤ j), h ≫ D.map (homOfLE hkj) = h' ≫ D.map (homOfLE hkj) := by
  obtain ⟨j, hkj, heq⟩ := hX.2 k h h' (hh.trans hh'.symm)
  exact ⟨j, leOfHom hkj, heq⟩

/-- Predicate asserting that all connecting morphisms of a diagram `D : J ⥤ C` belong to `M`. -/
def DiagramIn (M : MorphismProperty C) {J : Type w} [Category.{w'} J] (D : J ⥤ C) : Prop :=
  ∀ ⦃i j : J⦄ (u : i ⟶ j), M (D.map u)

theorem diagramIn_def (M : MorphismProperty C) {J : Type w} [Category.{w'} J] (D : J ⥤ C) :
    DiagramIn M D = ∀ ⦃i j : J⦄ (u : i ⟶ j), M (D.map u) := by
  rfl

@[simp, grind =]
theorem diagramIn_iff {M : MorphismProperty C} {J : Type w} [Category.{w'} J] {D : J ⥤ C} :
    DiagramIn M D ↔ ∀ ⦃i j : J⦄ (u : i ⟶ j), M (D.map u) :=
  Iff.rfl

/-- Every diagram belongs to the top morphism property `⊤`. -/
theorem diagramIn_top {J : Type w} [Category.{w'} J] (D : J ⥤ C) :
    DiagramIn (⊤ : MorphismProperty C) D :=
  fun _ _ _ ↦ trivial

/-- `DiagramIn` is covariant in the morphism property `M`. -/
theorem DiagramIn.mono {M₁ M₂ : MorphismProperty C} (hM : M₁ ≤ M₂)
    {J : Type w} [Category.{w'} J] {D : J ⥤ C} (hD : DiagramIn M₁ D) : DiagramIn M₂ D :=
  fun _ _ u ↦ hM _ (hD u)

/-- Precomposing an `M`-diagram with any functor preserves `DiagramIn M`. -/
theorem DiagramIn.whisker {M : MorphismProperty C} {J' : Type*} [Category* J']
    {J : Type w} [Category.{w'} J] (F : J' ⥤ J) {D : J ⥤ C} (hD : DiagramIn M D) :
    DiagramIn M (F ⋙ D) :=
  fun _ _ u ↦ hD (F.map u)

end ColimitFactorization

section SmallnessNotions

variable {C : Type u₁} [Category.{v₁} C]

/-- A preorder `I` is `λ`-directed if every subset of cardinality strictly less than `λ` admits an
upper bound in `I`. -/
def IsLambdaDirectedPoset (lam : Cardinal.{w}) (I : Type w) [Preorder I] : Prop :=
  ∀ S : Set I, #S < lam → ∃ u : I, ∀ s ∈ S, s ≤ u

theorem isLambdaDirectedPoset_def (lam : Cardinal.{w}) (I : Type w) [Preorder I] :
    IsLambdaDirectedPoset lam I = ∀ S : Set I, #S < lam → ∃ u : I, ∀ s ∈ S, s ≤ u := by
  rfl

@[simp, grind =]
theorem isLambdaDirectedPoset_iff {lam : Cardinal.{w}} {I : Type w} [Preorder I] :
    IsLambdaDirectedPoset lam I ↔ ∀ S : Set I, #S < lam → ∃ u : I, ∀ s ∈ S, s ≤ u :=
  Iff.rfl

/-- A preorder is `ℵ₀`-directed if and only if it is nonempty and upward directed. -/
theorem isLambdaDirectedPoset_aleph0_iff (I : Type w) [Preorder I] :
    IsLambdaDirectedPoset ℵ₀ I ↔ IsDirected I (· ≤ ·) ∧ Nonempty I := by
  rw [isLambdaDirectedPoset_iff]
  constructor
  · intro h
    obtain ⟨u₀, _⟩ := h ∅ (by simp [Cardinal.aleph0_pos])
    refine ⟨⟨fun a b ↦ ?_⟩, ⟨u₀⟩⟩
    obtain ⟨u, hu⟩ := h {a, b} (lt_aleph0_iff_set_finite.mpr (Set.toFinite {a, b}))
    exact ⟨u, hu a (by simp), hu b (by simp)⟩
  · rintro ⟨hdir, hne⟩ S hS
    have : IsDirected I (· ≤ ·) := hdir
    have : Nonempty I := hne
    have hfin : S.Finite := lt_aleph0_iff_set_finite.mp hS
    obtain ⟨u, hu⟩ := hfin.bddAbove
    exact ⟨u, hu⟩

/-- A `λ`-directed preorder for a regular cardinal `λ` is a `λ`-filtered category. -/
theorem IsLambdaDirectedPoset.isCardinalFiltered {lam : Cardinal.{w}}
    {I : Type w} [Preorder I] (hI : IsLambdaDirectedPoset lam I) [Fact lam.IsRegular] :
    IsCardinalFiltered I lam := by
  refine isCardinalFiltered_preorder I lam fun K s hK ↦ ?_
  have hrange : #(Set.range s) < lam := Cardinal.mk_range_le.trans_lt hK
  obtain ⟨u, hu⟩ := hI (Set.range s) hrange
  exact ⟨u, fun k ↦ hu (s k) (Set.mem_range_self k)⟩

/-- An object `X : C` is finitely presentable with respect to poset-directed colimits in universe
`w` if `Hom(X, -)` preserves colimits of all nonempty directed poset diagrams `I ⥤ C`. -/
def IsFinitelyPresentableObj (X : C) : Prop :=
  ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (D : I ⥤ C) (c : Cocone D) (_hc : IsColimit c),
    PreservesColimitFactorization D c X

theorem isFinitelyPresentableObj_def (X : C) :
    IsFinitelyPresentableObj.{w} X =
      ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (D : I ⥤ C) (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X := by
  rfl

@[simp, grind =]
theorem isFinitelyPresentableObj_iff {X : C} :
    IsFinitelyPresentableObj.{w} X ↔
      ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (D : I ⥤ C) (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X :=
  Iff.rfl

/-- An object `X : C` is finitely generated with respect to a morphism class `M` (in universe `w`)
if `Hom(X, -)` preserves colimits of all nonempty directed poset diagrams with connecting maps in
`M`. -/
def IsFinitelyGeneratedWRT (M : MorphismProperty C) (X : C) : Prop :=
  ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (D : I ⥤ C) (_hD : DiagramIn M D) (c : Cocone D) (_hc : IsColimit c),
    PreservesColimitFactorization D c X

theorem isFinitelyGeneratedWRT_def (M : MorphismProperty C) (X : C) :
    IsFinitelyGeneratedWRT.{w} M X =
      ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (D : I ⥤ C) (_hD : DiagramIn M D) (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X := by
  rfl

@[simp, grind =]
theorem isFinitelyGeneratedWRT_iff {M : MorphismProperty C} {X : C} :
    IsFinitelyGeneratedWRT.{w} M X ↔
      ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (D : I ⥤ C) (_hD : DiagramIn M D) (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X :=
  Iff.rfl

/-- An object `X : C` is finitely generated (in universe `w`) if `Hom(X, -)` preserves colimits of
directed poset diagrams of monomorphisms. -/
def IsFinitelyGeneratedObj (X : C) : Prop :=
  IsFinitelyGeneratedWRT.{w} (MorphismProperty.monomorphisms C) X

theorem isFinitelyGeneratedObj_def (X : C) :
    IsFinitelyGeneratedObj.{w} X =
      IsFinitelyGeneratedWRT.{w} (MorphismProperty.monomorphisms C) X := by
  rfl

@[simp, grind =]
theorem isFinitelyGeneratedObj_iff {X : C} :
    IsFinitelyGeneratedObj.{w} X ↔
      IsFinitelyGeneratedWRT.{w} (MorphismProperty.monomorphisms C) X :=
  Iff.rfl

/-- An object `X : C` is finitely small with respect to `M` (in universe `w`) if `Hom(X, -)`
preserves colimits of all continuous chains (indexed by nonempty well-ordered sets without maximum,
equivalently limit ordinals) with connecting morphisms in `M`. -/
def IsFinitelySmallWRT (M : MorphismProperty C) (X : C) : Prop :=
  ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
    (D : J ⥤ C) [D.IsWellOrderContinuous] (_hD : DiagramIn M D)
    (c : Cocone D) (_hc : IsColimit c),
    PreservesColimitFactorization D c X

theorem isFinitelySmallWRT_def (M : MorphismProperty C) (X : C) :
    IsFinitelySmallWRT.{w} M X =
      ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
        (D : J ⥤ C) [D.IsWellOrderContinuous] (_hD : DiagramIn M D)
        (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X := by
  rfl

@[simp, grind =]
theorem isFinitelySmallWRT_iff {M : MorphismProperty C} {X : C} :
    IsFinitelySmallWRT.{w} M X ↔
      ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
        (D : J ⥤ C) [D.IsWellOrderContinuous] (_hD : DiagramIn M D)
        (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X :=
  Iff.rfl

/-- An object `X : C` is `λ`-presentable with respect to `λ`-directed poset colimits if `Hom(X, -)`
preserves colimits of all `λ`-directed poset diagrams. -/
def IsLambdaPresentableObj (lam : Cardinal.{w}) (X : C) : Prop :=
  ∀ (I : Type w) [PartialOrder I] (_hI : IsLambdaDirectedPoset lam I)
    (D : I ⥤ C) (c : Cocone D) (_hc : IsColimit c),
    PreservesColimitFactorization D c X

theorem isLambdaPresentableObj_def (lam : Cardinal.{w}) (X : C) :
    IsLambdaPresentableObj.{w} lam X =
      ∀ (I : Type w) [PartialOrder I] (_hI : IsLambdaDirectedPoset lam I)
        (D : I ⥤ C) (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X := by
  rfl

@[simp, grind =]
theorem isLambdaPresentableObj_iff {lam : Cardinal.{w}} {X : C} :
    IsLambdaPresentableObj.{w} lam X ↔
      ∀ (I : Type w) [PartialOrder I] (_hI : IsLambdaDirectedPoset lam I)
        (D : I ⥤ C) (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X :=
  Iff.rfl

/-- An object `X : C` is `λ`-generated with respect to `M` if `Hom(X, -)` preserves colimits of
all `λ`-directed poset diagrams with connecting morphisms in `M`. -/
def IsLambdaGeneratedWRT (lam : Cardinal.{w}) (M : MorphismProperty C) (X : C) : Prop :=
  ∀ (I : Type w) [PartialOrder I] (_hI : IsLambdaDirectedPoset lam I)
    (D : I ⥤ C) (_hD : DiagramIn M D) (c : Cocone D) (_hc : IsColimit c),
    PreservesColimitFactorization D c X

theorem isLambdaGeneratedWRT_def (lam : Cardinal.{w}) (M : MorphismProperty C) (X : C) :
    IsLambdaGeneratedWRT.{w} lam M X =
      ∀ (I : Type w) [PartialOrder I] (_hI : IsLambdaDirectedPoset lam I)
        (D : I ⥤ C) (_hD : DiagramIn M D) (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X := by
  rfl

@[simp, grind =]
theorem isLambdaGeneratedWRT_iff {lam : Cardinal.{w}} {M : MorphismProperty C} {X : C} :
    IsLambdaGeneratedWRT.{w} lam M X ↔
      ∀ (I : Type w) [PartialOrder I] (_hI : IsLambdaDirectedPoset lam I)
        (D : I ⥤ C) (_hD : DiagramIn M D) (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X :=
  Iff.rfl

/-- An object `X : C` is `λ`-generated if `Hom(X, -)` preserves colimits of `λ`-directed poset
diagrams of monomorphisms. -/
def IsLambdaGeneratedObj (lam : Cardinal.{w}) (X : C) : Prop :=
  IsLambdaGeneratedWRT.{w} lam (MorphismProperty.monomorphisms C) X

theorem isLambdaGeneratedObj_def (lam : Cardinal.{w}) (X : C) :
    IsLambdaGeneratedObj.{w} lam X =
      IsLambdaGeneratedWRT.{w} lam (MorphismProperty.monomorphisms C) X := by
  rfl

@[simp, grind =]
theorem isLambdaGeneratedObj_iff {lam : Cardinal.{w}} {X : C} :
    IsLambdaGeneratedObj.{w} lam X ↔
      IsLambdaGeneratedWRT.{w} lam (MorphismProperty.monomorphisms C) X :=
  Iff.rfl

/-- An object `X : C` is `λ`-small with respect to `M` if `Hom(X, -)` preserves colimits of all
continuous chains in `M` indexed by nonempty well-ordered sets without maximum of cofinality at
least `λ`. -/
def IsLambdaSmallWRT (lam : Cardinal.{w}) (M : MorphismProperty C) (X : C) : Prop :=
  ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
    (_hcof : lam ≤ Order.cof J) (D : J ⥤ C) [D.IsWellOrderContinuous] (_hD : DiagramIn M D)
    (c : Cocone D) (_hc : IsColimit c),
    PreservesColimitFactorization D c X

theorem isLambdaSmallWRT_def (lam : Cardinal.{w}) (M : MorphismProperty C) (X : C) :
    IsLambdaSmallWRT.{w} lam M X =
      ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
        (_hcof : lam ≤ Order.cof J) (D : J ⥤ C) [D.IsWellOrderContinuous] (_hD : DiagramIn M D)
        (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X := by
  rfl

@[simp, grind =]
theorem isLambdaSmallWRT_iff {lam : Cardinal.{w}} {M : MorphismProperty C} {X : C} :
    IsLambdaSmallWRT.{w} lam M X ↔
      ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
        (_hcof : lam ≤ Order.cof J) (D : J ⥤ C) [D.IsWellOrderContinuous] (_hD : DiagramIn M D)
        (c : Cocone D) (_hc : IsColimit c),
        PreservesColimitFactorization D c X :=
  Iff.rfl

/-- `ℵ₀`-presentability over posets coincides with `IsFinitelyPresentableObj`. -/
theorem isLambdaPresentableObj_aleph0_iff {X : C} :
    IsLambdaPresentableObj.{w} ℵ₀ X ↔ IsFinitelyPresentableObj.{w} X := by
  constructor
  · intro h I _ _ _ D c hc
    exact h I ((isLambdaDirectedPoset_aleph0_iff I).mpr ⟨inferInstance, inferInstance⟩) D c hc
  · intro h I _ hI D c hc
    obtain ⟨hdir, hne⟩ := (isLambdaDirectedPoset_aleph0_iff I).mp hI
    exact @h I _ hdir hne D c hc

/-- `ℵ₀`-generation relative to `M` coincides with `IsFinitelyGeneratedWRT M`. -/
theorem isLambdaGeneratedWRT_aleph0_iff {M : MorphismProperty C} {X : C} :
    IsLambdaGeneratedWRT.{w} ℵ₀ M X ↔ IsFinitelyGeneratedWRT.{w} M X := by
  constructor
  · intro h I _ _ _ D hD c hc
    exact h I ((isLambdaDirectedPoset_aleph0_iff I).mpr ⟨inferInstance, inferInstance⟩) D hD c hc
  · intro h I _ hI D hD c hc
    obtain ⟨hdir, hne⟩ := (isLambdaDirectedPoset_aleph0_iff I).mp hI
    exact @h I _ hdir hne D hD c hc

/-- `ℵ₀`-generation coincides with `IsFinitelyGeneratedObj`. -/
theorem isLambdaGeneratedObj_aleph0_iff {X : C} :
    IsLambdaGeneratedObj.{w} ℵ₀ X ↔ IsFinitelyGeneratedObj.{w} X :=
  isLambdaGeneratedWRT_aleph0_iff

/-- `ℵ₀`-smallness relative to `M` coincides with `IsFinitelySmallWRT M`. -/
theorem isLambdaSmallWRT_aleph0_iff {M : MorphismProperty C} {X : C} :
    IsLambdaSmallWRT.{w} ℵ₀ M X ↔ IsFinitelySmallWRT.{w} M X := by
  constructor
  · intro h J _ _ _ _ D _ hD c hc
    exact h J Order.aleph0_le_cof D hD c hc
  · intro h J _ _ _ _ _ D _ hD c hc
    exact h J D hD c hc

/-- Categorical `κ`-presentability (`CategoryTheory.IsCardinalPresentable`) implies poset-directed
`κ`-presentability (`IsLambdaPresentableObj`). -/
theorem isLambdaPresentableObj_of_isCardinalPresentable (lam : Cardinal.{w}) [Fact lam.IsRegular]
    {X : C} [IsCardinalPresentable.{w} X lam] : IsLambdaPresentableObj.{w} lam X := by
  intro I _ hI D c hc
  have : IsCardinalFiltered I lam := hI.isCardinalFiltered
  exact ⟨fun f ↦ IsCardinalPresentable.exists_hom_of_isColimit (κ := lam) hc f,
    fun i g g' hgg' ↦ IsCardinalPresentable.exists_eq_of_isColimit' (κ := lam) hc g g' hgg'⟩

/-- Categorical finite presentability (`CategoryTheory.IsFinitelyPresentable`) implies poset
finite presentability (`IsFinitelyPresentableObj`). -/
theorem isFinitelyPresentableObj_of_isFinitelyPresentable {X : C}
    [IsFinitelyPresentable.{w} X] : IsFinitelyPresentableObj.{w} X := by
  have : Fact (ℵ₀ : Cardinal.{w}).IsRegular := Cardinal.fact_isRegular_aleph0
  exact isLambdaPresentableObj_aleph0_iff.mp (isLambdaPresentableObj_of_isCardinalPresentable ℵ₀)

/-- Poset finite presentability is finite generation with respect to `⊤`. -/
theorem isFinitelyPresentableObj_iff_isFinitelyGeneratedWRT_top {X : C} :
    IsFinitelyPresentableObj.{w} X ↔ IsFinitelyGeneratedWRT.{w} ⊤ X :=
  ⟨fun h I _ _ _ D _ c hc ↦ h I D c hc, fun h I _ _ _ D c hc ↦ h I D (diagramIn_top D) c hc⟩

/-- Poset `λ`-presentability is `λ`-generation with respect to `⊤`. -/
theorem isLambdaPresentableObj_iff_isLambdaGeneratedWRT_top {lam : Cardinal.{w}} {X : C} :
    IsLambdaPresentableObj.{w} lam X ↔ IsLambdaGeneratedWRT.{w} lam ⊤ X :=
  ⟨fun h I _ hI D _ c hc ↦ h I hI D c hc,
    fun h I _ hI D c hc ↦ h I hI D (diagramIn_top D) c hc⟩

/-- `IsFinitelyGeneratedWRT` is contravariant in the morphism class `M`. -/
theorem IsFinitelyGeneratedWRT.antitone {M₁ M₂ : MorphismProperty C} (hM : M₁ ≤ M₂)
    {X : C} (hX : IsFinitelyGeneratedWRT.{w} M₂ X) : IsFinitelyGeneratedWRT.{w} M₁ X :=
  fun I _ _ _ D hD c hc ↦ hX I D (hD.mono hM) c hc

/-- `IsFinitelySmallWRT` is contravariant in the morphism class `M`. -/
theorem IsFinitelySmallWRT.antitone {M₁ M₂ : MorphismProperty C} (hM : M₁ ≤ M₂)
    {X : C} (hX : IsFinitelySmallWRT.{w} M₂ X) : IsFinitelySmallWRT.{w} M₁ X :=
  fun J _ _ _ _ D _ hD c hc ↦ hX J D (hD.mono hM) c hc

/-- `IsLambdaGeneratedWRT` is contravariant in the morphism class `M`. -/
theorem IsLambdaGeneratedWRT.antitone {lam : Cardinal.{w}} {M₁ M₂ : MorphismProperty C}
    (hM : M₁ ≤ M₂) {X : C} (hX : IsLambdaGeneratedWRT.{w} lam M₂ X) :
    IsLambdaGeneratedWRT.{w} lam M₁ X :=
  fun I _ hI D hD c hc ↦ hX I hI D (hD.mono hM) c hc

/-- `IsLambdaSmallWRT` is contravariant in the morphism class `M`. -/
theorem IsLambdaSmallWRT.antitone {lam : Cardinal.{w}} {M₁ M₂ : MorphismProperty C}
    (hM : M₁ ≤ M₂) {X : C} (hX : IsLambdaSmallWRT.{w} lam M₂ X) :
    IsLambdaSmallWRT.{w} lam M₁ X :=
  fun J _ _ _ _ hcof D _ hD c hc ↦ hX J hcof D (hD.mono hM) c hc

/-- Every finitely presentable object is finitely generated with respect to any `M`. -/
theorem IsFinitelyPresentableObj.isFinitelyGeneratedWRT {X : C}
    (hX : IsFinitelyPresentableObj.{w} X) (M : MorphismProperty C) :
    IsFinitelyGeneratedWRT.{w} M X :=
  (isFinitelyPresentableObj_iff_isFinitelyGeneratedWRT_top.mp hX).antitone le_top

/-- Every finitely presentable object is finitely generated. -/
theorem IsFinitelyPresentableObj.isFinitelyGeneratedObj {X : C}
    (hX : IsFinitelyPresentableObj.{w} X) : IsFinitelyGeneratedObj.{w} X :=
  hX.isFinitelyGeneratedWRT _

/-- Every `λ`-presentable object is `λ`-generated with respect to any `M`. -/
theorem IsLambdaPresentableObj.isLambdaGeneratedWRT {lam : Cardinal.{w}} {X : C}
    (hX : IsLambdaPresentableObj.{w} lam X) (M : MorphismProperty C) :
    IsLambdaGeneratedWRT.{w} lam M X :=
  (isLambdaPresentableObj_iff_isLambdaGeneratedWRT_top.mp hX).antitone le_top

/-- Every `λ`-presentable object is `λ`-generated. -/
theorem IsLambdaPresentableObj.isLambdaGeneratedObj {lam : Cardinal.{w}} {X : C}
    (hX : IsLambdaPresentableObj.{w} lam X) : IsLambdaGeneratedObj.{w} lam X :=
  hX.isLambdaGeneratedWRT _

/-- Every linear order `J` of cofinality at least `λ` is `λ`-directed. -/
theorem isLambdaDirectedPoset_of_le_cof {lam : Cardinal.{w}} {J : Type w} [LinearOrder J]
    (hcof : lam ≤ Order.cof J) : IsLambdaDirectedPoset lam J := by
  intro S hS
  have hlt : #S < Order.cof J := hS.trans_le hcof
  have hncof : ¬ IsCofinal S := fun h ↦ not_le_of_gt hlt (Order.cof_le h)
  simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at hncof
  obtain ⟨u, hu⟩ := hncof
  exact ⟨u, fun s hs ↦ (hu s hs).le⟩

/-- Every object that is `λ`-generated with respect to `M` is `λ`-small with respect to `M`. -/
theorem IsLambdaGeneratedWRT.isLambdaSmallWRT {lam : Cardinal.{w}} {M : MorphismProperty C}
    {X : C} (hX : IsLambdaGeneratedWRT.{w} lam M X) : IsLambdaSmallWRT.{w} lam M X :=
  fun J _ _ _ _ hcof D _ hD c hc ↦ hX J (isLambdaDirectedPoset_of_le_cof hcof) D hD c hc

/-- Every object that is finitely generated with respect to `M` is finitely small with respect to
`M`. -/
theorem IsFinitelyGeneratedWRT.isFinitelySmallWRT {M : MorphismProperty C} {X : C}
    (hX : IsFinitelyGeneratedWRT.{w} M X) : IsFinitelySmallWRT.{w} M X :=
  fun J _ _ _ _ D _ hD c hc ↦ hX J D hD c hc

/-- Any initial object satisfies `PreservesColimitFactorization` for every nonempty diagram. -/
theorem isInitial_preservesColimitFactorization {J : Type w} [Category.{w'} J] [Nonempty J]
    (D : J ⥤ C) (c : Cocone D) {X : C} (hX : IsInitial X) :
    PreservesColimitFactorization D c X := by
  let i₀ : J := Classical.arbitrary J
  refine ⟨fun f ↦ ⟨i₀, hX.to (D.obj i₀), hX.hom_ext _ _⟩, fun i g g' _ ↦ ⟨i, 𝟙 i, hX.hom_ext _ _⟩⟩

/-- Every initial object is categorically `κ`-presentable for any regular cardinal `κ`. -/
theorem isCardinalPresentable_of_isInitial {lam : Cardinal.{w}}
    {X : C} (hX : IsInitial X) [Fact lam.IsRegular] : IsCardinalPresentable.{w} X lam := by
  refine IsCardinalPresentable.mk fun J _ _ F c _ ↦ ?_
  have : Nonempty J := IsCardinalFiltered.nonempty J lam
  exact isInitial_preservesColimitFactorization F c hX

/-- Every initial object is categorically finitely presentable. -/
theorem isFinitelyPresentable_of_isInitial {X : C} (hX : IsInitial X) :
    IsFinitelyPresentable.{w} X := by
  have : Fact (ℵ₀ : Cardinal.{w}).IsRegular := Cardinal.fact_isRegular_aleph0
  exact isCardinalPresentable_of_isInitial hX

/-- Every initial object is finitely presentable over directed posets. -/
theorem isFinitelyPresentableObj_of_isInitial {X : C} (hX : IsInitial X) :
    IsFinitelyPresentableObj.{w} X :=
  fun _ _ _ _ D c _ ↦ isInitial_preservesColimitFactorization D c hX

/-- Every initial object is finitely generated with respect to any morphism class `M`. -/
theorem isFinitelyGeneratedWRT_of_isInitial (M : MorphismProperty C) {X : C} (hX : IsInitial X) :
    IsFinitelyGeneratedWRT.{w} M X :=
  (isFinitelyPresentableObj_of_isInitial hX).isFinitelyGeneratedWRT M

/-- Every initial object is finitely small with respect to any morphism class `M`. -/
theorem isFinitelySmallWRT_of_isInitial (M : MorphismProperty C) {X : C} (hX : IsInitial X) :
    IsFinitelySmallWRT.{w} M X :=
  (isFinitelyGeneratedWRT_of_isInitial M hX).isFinitelySmallWRT

/-- `PreservesColimitFactorization` is closed under retracts (`s ≫ r = 𝟙 X`). -/
theorem PreservesColimitFactorization.of_retract {J : Type w} [Category.{w'} J]
    {D : J ⥤ C} {c : Cocone D} {X Y : C} (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X)
    (hY : PreservesColimitFactorization D c Y) : PreservesColimitFactorization D c X := by
  refine ⟨fun f ↦ ?_, fun i g g' hgg' ↦ ?_⟩
  · obtain ⟨i, g, hg⟩ := hY.1 (r ≫ f)
    exact ⟨i, s ≫ g, by rw [Category.assoc, hg, ← Category.assoc, hsr, Category.id_comp]⟩
  · have hrg : (r ≫ g) ≫ c.ι.app i = (r ≫ g') ≫ c.ι.app i := by
      simp only [Category.assoc, hgg']
    obtain ⟨j, hij, heq⟩ := hY.2 i (r ≫ g) (r ≫ g') hrg
    refine ⟨j, hij, ?_⟩
    calc
      g ≫ D.map hij = (s ≫ r) ≫ g ≫ D.map hij := by rw [hsr, Category.id_comp]
      _ = s ≫ (r ≫ g) ≫ D.map hij := by simp only [Category.assoc]
      _ = s ≫ (r ≫ g') ≫ D.map hij := by rw [heq]
      _ = (s ≫ r) ≫ g' ≫ D.map hij := by simp only [Category.assoc]
      _ = g' ≫ D.map hij := by rw [hsr, Category.id_comp]

/-- `IsFinitelyPresentableObj` is closed under retracts. -/
theorem IsFinitelyPresentableObj.of_retract {X Y : C} (s : X ⟶ Y) (r : Y ⟶ X)
    (hsr : s ≫ r = 𝟙 X) (hY : IsFinitelyPresentableObj.{w} Y) :
    IsFinitelyPresentableObj.{w} X :=
  fun I _ _ _ D c hc ↦ (hY I D c hc).of_retract s r hsr

/-- `IsFinitelyGeneratedWRT` is closed under retracts. -/
theorem IsFinitelyGeneratedWRT.of_retract {M : MorphismProperty C} {X Y : C}
    (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X) (hY : IsFinitelyGeneratedWRT.{w} M Y) :
    IsFinitelyGeneratedWRT.{w} M X :=
  fun I _ _ _ D hD c hc ↦ (hY I D hD c hc).of_retract s r hsr

/-- `IsFinitelyGeneratedObj` is closed under retracts. -/
theorem IsFinitelyGeneratedObj.of_retract {X Y : C} (s : X ⟶ Y) (r : Y ⟶ X)
    (hsr : s ≫ r = 𝟙 X) (hY : IsFinitelyGeneratedObj.{w} Y) :
    IsFinitelyGeneratedObj.{w} X :=
  IsFinitelyGeneratedWRT.of_retract s r hsr hY

/-- `IsFinitelySmallWRT` is closed under retracts. -/
theorem IsFinitelySmallWRT.of_retract {M : MorphismProperty C} {X Y : C}
    (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X) (hY : IsFinitelySmallWRT.{w} M Y) :
    IsFinitelySmallWRT.{w} M X :=
  fun J _ _ _ _ D _ hD c hc ↦ (hY J D hD c hc).of_retract s r hsr

/-- `IsLambdaGeneratedWRT` is closed under retracts. -/
theorem IsLambdaGeneratedWRT.of_retract {lam : Cardinal.{w}} {M : MorphismProperty C} {X Y : C}
    (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X) (hY : IsLambdaGeneratedWRT.{w} lam M Y) :
    IsLambdaGeneratedWRT.{w} lam M X :=
  fun I _ hI D hD c hc ↦ (hY I hI D hD c hc).of_retract s r hsr

/-- `IsLambdaSmallWRT` is closed under retracts. -/
theorem IsLambdaSmallWRT.of_retract {lam : Cardinal.{w}} {M : MorphismProperty C} {X Y : C}
    (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X) (hY : IsLambdaSmallWRT.{w} lam M Y) :
    IsLambdaSmallWRT.{w} lam M X :=
  fun J _ _ _ _ hcof D _ hD c hc ↦ (hY J hcof D hD c hc).of_retract s r hsr

/-- `IsFinitelyPresentableObj` is invariant under isomorphism. -/
theorem IsFinitelyPresentableObj.of_iso {X Y : C} (e : X ≅ Y)
    (hX : IsFinitelyPresentableObj.{w} X) : IsFinitelyPresentableObj.{w} Y :=
  hX.of_retract e.inv e.hom e.inv_hom_id

/-- `IsFinitelyGeneratedWRT` is invariant under isomorphism. -/
theorem IsFinitelyGeneratedWRT.of_iso {M : MorphismProperty C} {X Y : C} (e : X ≅ Y)
    (hX : IsFinitelyGeneratedWRT.{w} M X) : IsFinitelyGeneratedWRT.{w} M Y :=
  hX.of_retract e.inv e.hom e.inv_hom_id

/-- `IsFinitelySmallWRT` is invariant under isomorphism. -/
theorem IsFinitelySmallWRT.of_iso {M : MorphismProperty C} {X Y : C} (e : X ≅ Y)
    (hX : IsFinitelySmallWRT.{w} M X) : IsFinitelySmallWRT.{w} M Y :=
  hX.of_retract e.inv e.hom e.inv_hom_id

end SmallnessNotions

section CofinalUpperSet

variable {C : Type u₁} [Category.{v₁} C]

private theorem isDirected_setIci {I : Type w} [Preorder I] [IsDirected I (· ≤ ·)] (k : I) :
    IsDirected (Set.Ici k) (· ≤ ·) :=
  ⟨fun a b ↦
    let ⟨m, ha, hb⟩ := exists_ge_ge a.1 b.1
    ⟨⟨m, a.2.trans ha⟩, ha, hb⟩⟩

private theorem final_setIci {I : Type w} [Preorder I] [IsDirected I (· ≤ ·)] (k : I) :
    (Subtype.mono_coe (· ∈ Set.Ici k)).functor.Final := by
  have : IsDirected (Set.Ici k) (· ≤ ·) := isDirected_setIci k
  rw [Monotone.final_functor_iff]
  intro i
  obtain ⟨m, hk, hi⟩ := exists_ge_ge k i
  exact ⟨⟨m, hk⟩, hi⟩

private theorem noMaxOrder_setIci {J : Type w} [Preorder J] [NoMaxOrder J] (k : J) :
    NoMaxOrder (Set.Ici k) :=
  ⟨fun a ↦
    let ⟨b, hab⟩ := exists_gt a.1
    ⟨⟨b, a.2.trans hab.le⟩, hab⟩⟩

/-- Quantifying the coupled factorization condition over all directed `M`-posets is equivalent to
`IsFinitelyGeneratedWRT M X`, via restriction to cofinal upper sets `Set.Ici k`. -/
theorem isFinitelyGeneratedWRT_iff_coupled {M : MorphismProperty C} {X : C} :
    IsFinitelyGeneratedWRT.{w} M X ↔
      ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (D : I ⥤ C) (_hD : DiagramIn M D) (c : Cocone D) (_hc : IsColimit c),
        CoupledColimitFactorization D c X := by
  refine ⟨fun h I _ _ _ D hD c hc ↦ (h I D hD c hc).coupledColimitFactorization, fun h ↦ ?_⟩
  intro I _ _ _ D hD c hc
  refine ⟨fun f ↦ ?_, fun k g g' hgg' ↦ ?_⟩
  · obtain ⟨i, ⟨g, hg⟩, _⟩ := h I D hD c hc f
    exact ⟨i, g, hg⟩
  · have : IsDirected (Set.Ici k) (· ≤ ·) := isDirected_setIci k
    have : Nonempty (Set.Ici k) := ⟨⟨k, le_rfl⟩⟩
    let ιk : Set.Ici k ⥤ I := (Subtype.mono_coe (· ∈ Set.Ici k)).functor
    have : ιk.Final := final_setIci k
    let ck : Cocone (ιk ⋙ D) := c.whisker ιk
    have hck : IsColimit ck := (Functor.Final.isColimitWhiskerEquiv ιk c).symm hc
    obtain ⟨l, _, hl⟩ := h (Set.Ici k) (ιk ⋙ D) (hD.whisker ιk) ck hck (g ≫ c.ι.app k)
    have hkl : k ≤ l.1 := l.2
    have hg₁ : (g ≫ D.map (homOfLE hkl)) ≫ ck.ι.app l = g ≫ c.ι.app k := by
      change (g ≫ D.map (homOfLE hkl)) ≫ c.ι.app l.1 = g ≫ c.ι.app k
      rw [Category.assoc, c.w]
    have hg₂ : (g' ≫ D.map (homOfLE hkl)) ≫ ck.ι.app l = g ≫ c.ι.app k := by
      change (g' ≫ D.map (homOfLE hkl)) ≫ c.ι.app l.1 = g ≫ c.ι.app k
      rw [Category.assoc, c.w, hgg']
    obtain ⟨j, hlj, heq⟩ := hl (g ≫ D.map (homOfLE hkl)) (g' ≫ D.map (homOfLE hkl)) hg₁ hg₂
    have hkj : k ≤ j.1 := hkl.trans (leOfHom hlj)
    refine ⟨j.1, homOfLE hkj, ?_⟩
    have hcomp : D.map (homOfLE hkl) ≫ (ιk ⋙ D).map hlj = D.map (homOfLE hkj) := by
      change D.map (homOfLE hkl) ≫ D.map (ιk.map hlj) = D.map (homOfLE hkj)
      rw [← D.map_comp]
      rfl
    simpa only [Category.assoc, hcomp] using heq

/-- Quantifying the coupled factorization condition over all continuous `M`-chains is equivalent to
`IsFinitelySmallWRT M X`, via restriction to cofinal upper chains `Set.Ici k`. -/
theorem isFinitelySmallWRT_iff_coupled {M : MorphismProperty C} {X : C} :
    IsFinitelySmallWRT.{w} M X ↔
      ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
        (D : J ⥤ C) [D.IsWellOrderContinuous] (_hD : DiagramIn M D)
        (c : Cocone D) (_hc : IsColimit c),
        CoupledColimitFactorization D c X := by
  refine ⟨fun h J _ _ _ _ D _ hD c hc ↦ (h J D hD c hc).coupledColimitFactorization, fun h ↦ ?_⟩
  intro J _ _ _ _ D _ hD c hc
  refine ⟨fun f ↦ ?_, fun k g g' hgg' ↦ ?_⟩
  · obtain ⟨i, ⟨g, hg⟩, _⟩ := h J D hD c hc f
    exact ⟨i, g, hg⟩
  · have : Nonempty (Set.Ici k) := ⟨⟨k, le_rfl⟩⟩
    have : NoMaxOrder (Set.Ici k) := noMaxOrder_setIci k
    let ιk : Set.Ici k ⥤ J := (Subtype.mono_coe (· ∈ Set.Ici k)).functor
    have : ιk.Final := final_setIci k
    let ck : Cocone (ιk ⋙ D) := c.whisker ιk
    have hck : IsColimit ck := (Functor.Final.isColimitWhiskerEquiv ιk c).symm hc
    obtain ⟨l, _, hl⟩ := h (Set.Ici k) (ιk ⋙ D) (hD.whisker ιk) ck hck (g ≫ c.ι.app k)
    have hkl : k ≤ l.1 := l.2
    have hg₁ : (g ≫ D.map (homOfLE hkl)) ≫ ck.ι.app l = g ≫ c.ι.app k := by
      change (g ≫ D.map (homOfLE hkl)) ≫ c.ι.app l.1 = g ≫ c.ι.app k
      rw [Category.assoc, c.w]
    have hg₂ : (g' ≫ D.map (homOfLE hkl)) ≫ ck.ι.app l = g ≫ c.ι.app k := by
      change (g' ≫ D.map (homOfLE hkl)) ≫ c.ι.app l.1 = g ≫ c.ι.app k
      rw [Category.assoc, c.w, hgg']
    obtain ⟨j, hlj, heq⟩ := hl (g ≫ D.map (homOfLE hkl)) (g' ≫ D.map (homOfLE hkl)) hg₁ hg₂
    have hkj : k ≤ j.1 := hkl.trans (leOfHom hlj)
    refine ⟨j.1, homOfLE hkj, ?_⟩
    have hcomp : D.map (homOfLE hkl) ≫ (ιk ⋙ D).map hlj = D.map (homOfLE hkj) := by
      change D.map (homOfLE hkl) ≫ D.map (ιk.map hlj) = D.map (homOfLE hkj)
      rw [← D.map_comp]
      rfl
    simpa only [Category.assoc, hcomp] using heq

end CofinalUpperSet

section ColimitClosure

variable {C : Type u₁} [Category.{v₁} C]

/-- A morphism class `M` is closed under directed colimits (in universe `w`) if for every directed
poset diagram `D` with connecting maps in `M` and colimit cocone `(c, hc)`, all colimit legs
`c.ι.app i` lie in `M` and every cocone `s` with legs in `M` has `hc.desc s ∈ M`. -/
def IsClosedUnderDirectedColimits (M : MorphismProperty C) : Prop :=
  ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (D : I ⥤ C) (_hD : DiagramIn M D) (c : Cocone D) (hc : IsColimit c),
    (∀ i : I, M (c.ι.app i)) ∧ ∀ s : Cocone D, (∀ i : I, M (s.ι.app i)) → M (hc.desc s)

theorem isClosedUnderDirectedColimits_def (M : MorphismProperty C) :
    IsClosedUnderDirectedColimits.{w} M =
      ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (D : I ⥤ C) (_hD : DiagramIn M D) (c : Cocone D) (hc : IsColimit c),
        (∀ i : I, M (c.ι.app i)) ∧ ∀ s : Cocone D, (∀ i : I, M (s.ι.app i)) → M (hc.desc s) := by
  rfl

@[simp, grind =]
theorem isClosedUnderDirectedColimits_iff {M : MorphismProperty C} :
    IsClosedUnderDirectedColimits.{w} M ↔
      ∀ (I : Type w) [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (D : I ⥤ C) (_hD : DiagramIn M D) (c : Cocone D) (hc : IsColimit c),
        (∀ i : I, M (c.ι.app i)) ∧ ∀ s : Cocone D, (∀ i : I, M (s.ι.app i)) → M (hc.desc s) :=
  Iff.rfl

/-- A morphism class `M` is closed under colimits of continuous chains (in universe `w`) if for
every continuous chain `D` with connecting maps in `M` and colimit cocone `(c, hc)`, all colimit
legs `c.ι.app j` lie in `M` and every cocone `s` with legs in `M` has `hc.desc s ∈ M`. -/
def IsClosedUnderContinuousChains (M : MorphismProperty C) : Prop :=
  ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
    (D : J ⥤ C) [D.IsWellOrderContinuous] (_hD : DiagramIn M D)
    (c : Cocone D) (hc : IsColimit c),
    (∀ j : J, M (c.ι.app j)) ∧ ∀ s : Cocone D, (∀ j : J, M (s.ι.app j)) → M (hc.desc s)

theorem isClosedUnderContinuousChains_def (M : MorphismProperty C) :
    IsClosedUnderContinuousChains.{w} M =
      ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
        (D : J ⥤ C) [D.IsWellOrderContinuous] (_hD : DiagramIn M D)
        (c : Cocone D) (hc : IsColimit c),
        (∀ j : J, M (c.ι.app j)) ∧ ∀ s : Cocone D, (∀ j : J, M (s.ι.app j)) → M (hc.desc s) := by
  rfl

@[simp, grind =]
theorem isClosedUnderContinuousChains_iff {M : MorphismProperty C} :
    IsClosedUnderContinuousChains.{w} M ↔
      ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
        (D : J ⥤ C) [D.IsWellOrderContinuous] (_hD : DiagramIn M D)
        (c : Cocone D) (hc : IsColimit c),
        (∀ j : J, M (c.ι.app j)) ∧ ∀ s : Cocone D, (∀ j : J, M (s.ι.app j)) → M (hc.desc s) :=
  Iff.rfl

/-- Closure under all directed colimits implies closure under colimits of continuous chains. -/
theorem IsClosedUnderDirectedColimits.isClosedUnderContinuousChains {M : MorphismProperty C}
    (hM : IsClosedUnderDirectedColimits.{w} M) : IsClosedUnderContinuousChains.{w} M :=
  fun J _ _ _ _ D _ hD c hc ↦ hM J D hD c hc

end ColimitClosure

end Papers.arxiv_2302_00050
