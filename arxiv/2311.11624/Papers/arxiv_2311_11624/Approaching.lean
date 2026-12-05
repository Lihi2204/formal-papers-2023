module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.TopCat.Basic

import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Sequences

/-!
# Metrizable Spaces, Homotopy Category, and Approaching Maps

This module formalizes §2.1 (*Spaces*) and §2.3 (*Approaching maps*) of Vladislav Zemlyanoy,
*Fine shape of metrizable spaces as a left fraction localization* (`arXiv:2311.11624`,
`fSh_frac.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Categories $\mathrm{M}$ and $\mathrm{hM}$**: the full subcategory `MetrizableCat` of
   `TopCat` spanned by metrizable topological spaces (`isMetrizableTopObj`), the homotopy
   congruence `metrizableHomotopyRel`, the quotient homotopy category `MetrizableHomotopyCat`,
   and the characterization of isomorphisms in `MetrizableHomotopyCat` as homotopy equivalences.
2. **Approaching maps**: sequential definition of $X$-$Y$-approaching continuous maps
   `IsApproachingMap X Y φ` for `φ : C(↥(Xᶜ), ↥(Yᶜ))`, sequential approximation of points of a
   deformation-negligible subset from its complement, equivalence with the accumulation-point
   (`MapClusterPt`) criterion on metrizable spaces, closure under identity and composition, and
   homeomorphism invariance.
3. **Categories $\mathrm{MAppr}$ and $\mathrm{hMAppr}$**: the approaching category
   `ApproachingObj` / `ApproachingCat` of pairs `(M, X)` with metrizable `M` and closed
   deformation-negligible `X ⊆ M`, cylinder complement homeomorphism
   `complProdUnivHomeomorph`, approaching homotopies `ApproachingHomotopy` and
   `ApproachingHomotopic` (reflexivity, symmetry, transitivity, horizontal/left/right
   composition), the congruence `approachingHomotopyRel`, and the quotient category
   `ApproachingHomotopyCat`.
4. **Map extensions and extension sets**: the extension relation `ExtendsMap` (and induced
   approaching maps and approaching homotopies from ambient extensions), the extension set
   `extensionSet X Y φ` ($X(\phi)$), and the existence, uniqueness, continuity, and maximality
   of the canonical extension map `extensionMap` and combined map `combinedExtensionMap`.

## Main declarations

- `Papers.arxiv_2311_11624.MetrizableCat`, `Papers.arxiv_2311_11624.MetrizableHomotopyCat`,
  `Papers.arxiv_2311_11624.toHomotopyCat`,
  `Papers.arxiv_2311_11624.isIso_toHomotopyCat_map_iff`
- `Papers.arxiv_2311_11624.exists_seq_compl_tendsto_of_isDeformationNegligible`,
  `Papers.arxiv_2311_11624.IsApproachingMap`,
  `Papers.arxiv_2311_11624.isApproachingMap_iff_mapClusterPt`
- `Papers.arxiv_2311_11624.ApproachingObj`, `Papers.arxiv_2311_11624.ApproachingHom`,
  `Papers.arxiv_2311_11624.ApproachingCat`, `Papers.arxiv_2311_11624.complProdUnivHomeomorph`,
  `Papers.arxiv_2311_11624.ApproachingHomotopy`,
  `Papers.arxiv_2311_11624.ApproachingHomotopic`,
  `Papers.arxiv_2311_11624.ApproachingHomotopyCat`,
  `Papers.arxiv_2311_11624.toApproachingHomotopyCat`
- `Papers.arxiv_2311_11624.ExtendsMap`,
  `Papers.arxiv_2311_11624.IsApproachingMap.of_extendsMap`,
  `Papers.arxiv_2311_11624.extensionSet`, `Papers.arxiv_2311_11624.extensionMap`,
  `Papers.arxiv_2311_11624.combinedExtensionMap`,
  `Papers.arxiv_2311_11624.extendsOnSubspace_iff_subset_extensionSet`

## Source correspondence

- `fSh_frac.tex:113-127, 446-466` (Definitions 1.1, 2.9, 2.10):
  `TopologicalSpace.IsDeformationNegligible`, `IsApproachingMap`,
  `isApproachingMap_iff_mapClusterPt`
- `fSh_frac.tex:272-296` (§2.1, Definition 2.1): `isMetrizableTopObj`, `MetrizableCat`,
  `metrizableHomotopyRel`, `MetrizableHomotopyCat`, `toHomotopyCat`
- `fSh_frac.tex:468-502` (Definitions 2.11, 2.12): `isApproachingMap_id`,
  `IsApproachingMap.comp`, `ApproachingObj`, `ApproachingHom`, `ApproachingCat`,
  `ApproachingHomotopy`, `ApproachingHomotopic`, `ApproachingHomotopyCat`,
  `toApproachingHomotopyCat`
- `fSh_frac.tex:509-537` (Definition 2.13, Proposition 2.14, Remark 2.15):
  `ExtendsMap`, `IsApproachingMap.of_extendsMap`, `extensionSet`, `extensionMap`,
  `combinedExtensionMap`, `extendsOnSubspace_iff_subset_extensionSet`,
  `exists_seq_compl_tendsto_of_isDeformationNegligible`
- `fSh_frac.tex:541-548` (Definition 2.16): `TopologicalSpace.IsAdditiveHomotopy`,
  `TopologicalSpace.IsAdditiveDeformationNegligible`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u v w

/-! ### 1. Category $\mathrm{M}$ and Homotopy Category $\mathrm{hM}$ -/

/-- Object property on `TopCat` selecting metrizable topological spaces. -/
def isMetrizableTopObj : ObjectProperty TopCat.{u} := fun X ↦ MetrizableSpace (X : Type u)

/-- Unapplied definitional equation for `isMetrizableTopObj`. -/
theorem isMetrizableTopObj_def :
    isMetrizableTopObj.{u} = fun (X : TopCat.{u}) ↦ MetrizableSpace (X : Type u) := by rfl

/-- Characterization of `isMetrizableTopObj`. -/
@[simp, grind =]
theorem isMetrizableTopObj_iff (X : TopCat.{u}) :
    isMetrizableTopObj X ↔ MetrizableSpace (X : Type u) := Iff.rfl

/-- The category $\mathrm{M}$ of metrizable topological spaces and continuous maps, realized as
the full subcategory of `TopCat` spanned by `isMetrizableTopObj`. -/
abbrev MetrizableCat : Type (u + 1) := ObjectProperty.FullSubcategory isMetrizableTopObj.{u}

/-- Every object of `MetrizableCat` carries a `MetrizableSpace` instance on its underlying
`TopCat` object. -/
instance instMetrizableSpaceObj (X : MetrizableCat.{u}) : MetrizableSpace (X.obj : Type u) :=
  X.property

/-- Bundle a metrizable topological space as an object of `MetrizableCat`. -/
def MetrizableCat.of (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    MetrizableCat.{u} :=
  ⟨TopCat.of X, (isMetrizableTopObj_iff (TopCat.of X)).mpr inferInstance⟩

/-- Definitional equation for `MetrizableCat.of`. -/
theorem MetrizableCat.of_def (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    MetrizableCat.of X =
      ⟨TopCat.of X, (isMetrizableTopObj_iff (TopCat.of X)).mpr inferInstance⟩ := by rfl

/-- Underlying `TopCat` object of `MetrizableCat.of X`. -/
@[simp]
theorem MetrizableCat.of_obj (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    (MetrizableCat.of X).obj = TopCat.of X := by rfl

/-- Bundle a continuous map `C(X.obj, Y.obj)` as a morphism in `MetrizableCat`. -/
def MetrizableCat.ofHom {X Y : MetrizableCat.{u}} (f : C(X.obj, Y.obj)) : X ⟶ Y :=
  ObjectProperty.homMk (TopCat.ofHom f)

/-- Definitional equation for `MetrizableCat.ofHom`. -/
theorem MetrizableCat.ofHom_def {X Y : MetrizableCat.{u}} (f : C(X.obj, Y.obj)) :
    MetrizableCat.ofHom f = ObjectProperty.homMk (TopCat.ofHom f) := by rfl

/-- Underlying `TopCat` morphism of `MetrizableCat.ofHom f`. -/
theorem MetrizableCat.ofHom_hom {X Y : MetrizableCat.{u}} (f : C(X.obj, Y.obj)) :
    (MetrizableCat.ofHom f).hom = TopCat.ofHom f := by rfl

/-- Underlying `ContinuousMap` of `MetrizableCat.ofHom f`. -/
@[simp]
theorem MetrizableCat.ofHom_hom_hom {X Y : MetrizableCat.{u}} (f : C(X.obj, Y.obj)) :
    (MetrizableCat.ofHom f).hom.hom = f := by rfl

/-- Underlying `ContinuousMap` of the identity morphism in `MetrizableCat`. -/
@[simp]
theorem MetrizableCat.id_hom_hom (X : MetrizableCat.{u}) :
    (𝟙 X : X ⟶ X).hom.hom = ContinuousMap.id X.obj := by rfl

/-- Underlying `ContinuousMap` of a composition in `MetrizableCat`. -/
@[simp]
theorem MetrizableCat.comp_hom_hom {X Y Z : MetrizableCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.hom = g.hom.hom.comp f.hom.hom := by rfl

/-- Morphisms in `MetrizableCat` are determined by their underlying `ContinuousMap`. -/
theorem MetrizableCat.hom_ext {X Y : MetrizableCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.hom = g.hom.hom) : f = g :=
  InducedCategory.hom_ext (TopCat.hom_ext h)

/-- Bundling the identity `ContinuousMap` yields the identity morphism in `MetrizableCat`. -/
@[simp]
theorem MetrizableCat.ofHom_id (X : MetrizableCat.{u}) :
    MetrizableCat.ofHom (ContinuousMap.id X.obj) = 𝟙 X := by
  apply MetrizableCat.hom_ext; simp

/-- Bundling a composition of continuous maps yields the categorical composition in
`MetrizableCat`. -/
@[simp]
theorem MetrizableCat.ofHom_comp {X Y Z : MetrizableCat.{u}} (f : C(X.obj, Y.obj))
    (g : C(Y.obj, Z.obj)) :
    MetrizableCat.ofHom (g.comp f) = MetrizableCat.ofHom f ≫ MetrizableCat.ofHom g := by
  apply MetrizableCat.hom_ext; simp

/-- Re-bundling the underlying `ContinuousMap` of a `MetrizableCat` morphism recovers it. -/
@[simp]
theorem MetrizableCat.ofHom_hom_hom_self {X Y : MetrizableCat.{u}} (f : X ⟶ Y) :
    MetrizableCat.ofHom f.hom.hom = f := by
  apply MetrizableCat.hom_ext; simp

/-- Isomorphism in `MetrizableCat` induced by a homeomorphism between underlying spaces. -/
def MetrizableCat.isoOfHomeomorph {X Y : MetrizableCat.{u}} (e : X.obj ≃ₜ Y.obj) : X ≅ Y :=
  isMetrizableTopObj.isoMk (TopCat.isoOfHomeo e)

/-- Definitional equation for `MetrizableCat.isoOfHomeomorph`. -/
theorem MetrizableCat.isoOfHomeomorph_def {X Y : MetrizableCat.{u}} (e : X.obj ≃ₜ Y.obj) :
    MetrizableCat.isoOfHomeomorph e = isMetrizableTopObj.isoMk (TopCat.isoOfHomeo e) := by rfl

/-- Forward `ContinuousMap` of `MetrizableCat.isoOfHomeomorph e`. -/
@[simp]
theorem MetrizableCat.isoOfHomeomorph_hom_hom_hom {X Y : MetrizableCat.{u}}
    (e : X.obj ≃ₜ Y.obj) :
    (MetrizableCat.isoOfHomeomorph e).hom.hom.hom = (e : C(X.obj, Y.obj)) := by rfl

/-- Inverse `ContinuousMap` of `MetrizableCat.isoOfHomeomorph e`. -/
@[simp]
theorem MetrizableCat.isoOfHomeomorph_inv_hom_hom {X Y : MetrizableCat.{u}}
    (e : X.obj ≃ₜ Y.obj) :
    (MetrizableCat.isoOfHomeomorph e).inv.hom.hom = (e.symm : C(Y.obj, X.obj)) := by rfl

/-- Homotopy relation on morphisms of `MetrizableCat`. -/
def metrizableHomotopyRel : HomRel MetrizableCat.{u} :=
  fun _ _ f g ↦ ContinuousMap.Homotopic f.hom.hom g.hom.hom

/-- Unapplied definitional equation for `metrizableHomotopyRel`. -/
theorem metrizableHomotopyRel_def :
    metrizableHomotopyRel.{u} =
      fun _ _ f g ↦ ContinuousMap.Homotopic f.hom.hom g.hom.hom := by rfl

/-- Characterization of `metrizableHomotopyRel`. -/
@[simp, grind =]
theorem metrizableHomotopyRel_iff {X Y : MetrizableCat.{u}} (f g : X ⟶ Y) :
    metrizableHomotopyRel f g ↔ ContinuousMap.Homotopic f.hom.hom g.hom.hom := Iff.rfl

/-- Homotopy of continuous maps forms a categorical congruence on `MetrizableCat`. -/
instance instCongruenceMetrizableHomotopyRel :
    CategoryTheory.Congruence metrizableHomotopyRel.{u} where
  equivalence :=
    ⟨fun f ↦ ContinuousMap.Homotopic.refl f.hom.hom, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  comp_left f _ _ hg := hg.comp (ContinuousMap.Homotopic.refl f.hom.hom)
  comp_right g hf := (ContinuousMap.Homotopic.refl g.hom.hom).comp hf

/-- The homotopy category $\mathrm{hM}$ of metrizable spaces and homotopy classes of maps. -/
abbrev MetrizableHomotopyCat : Type (u + 1) :=
  CategoryTheory.Quotient metrizableHomotopyRel.{u}

/-- The canonical projection functor $\mathrm{M} \to \mathrm{hM}$. -/
def toHomotopyCat : MetrizableCat.{u} ⥤ MetrizableHomotopyCat.{u} :=
  CategoryTheory.Quotient.functor metrizableHomotopyRel.{u}

/-- Definitional equation for `toHomotopyCat`. -/
theorem toHomotopyCat_def :
    toHomotopyCat.{u} = CategoryTheory.Quotient.functor metrizableHomotopyRel.{u} := by rfl

/-- The projection functor `toHomotopyCat` is full. -/
instance instFullToHomotopyCat : toHomotopyCat.{u}.Full := by
  rw [toHomotopyCat_def]; infer_instance

/-- The projection functor `toHomotopyCat` is essentially surjective. -/
instance instEssSurjToHomotopyCat : toHomotopyCat.{u}.EssSurj := by
  rw [toHomotopyCat_def]; infer_instance

/-- Two morphisms of `MetrizableCat` have equal images in `MetrizableHomotopyCat` if and only if
their underlying continuous maps are homotopic. -/
@[simp]
theorem toHomotopyCat_map_eq_iff {X Y : MetrizableCat.{u}} (f g : X ⟶ Y) :
    toHomotopyCat.map f = toHomotopyCat.map g ↔
      ContinuousMap.Homotopic f.hom.hom g.hom.hom := by
  rw [toHomotopyCat_def, CategoryTheory.Quotient.functor_map_eq_iff, metrizableHomotopyRel_iff]

/-- Isomorphism in `MetrizableHomotopyCat` induced by a homotopy equivalence. -/
def MetrizableHomotopyCat.isoOfHomotopyEquiv {X Y : MetrizableCat.{u}}
    (e : ContinuousMap.HomotopyEquiv X.obj Y.obj) :
    toHomotopyCat.obj X ≅ toHomotopyCat.obj Y where
  hom := toHomotopyCat.map (MetrizableCat.ofHom e.toFun)
  inv := toHomotopyCat.map (MetrizableCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← toHomotopyCat.map_comp, ← toHomotopyCat.map_id, toHomotopyCat_map_eq_iff]
    simpa using e.left_inv
  inv_hom_id := by
    rw [← toHomotopyCat.map_comp, ← toHomotopyCat.map_id, toHomotopyCat_map_eq_iff]
    simpa using e.right_inv

/-- Forward morphism of `MetrizableHomotopyCat.isoOfHomotopyEquiv e`. -/
@[simp]
theorem MetrizableHomotopyCat.isoOfHomotopyEquiv_hom {X Y : MetrizableCat.{u}}
    (e : ContinuousMap.HomotopyEquiv X.obj Y.obj) :
    (MetrizableHomotopyCat.isoOfHomotopyEquiv e).hom =
      toHomotopyCat.map (MetrizableCat.ofHom e.toFun) := by rfl

/-- Inverse morphism of `MetrizableHomotopyCat.isoOfHomotopyEquiv e`. -/
@[simp]
theorem MetrizableHomotopyCat.isoOfHomotopyEquiv_inv {X Y : MetrizableCat.{u}}
    (e : ContinuousMap.HomotopyEquiv X.obj Y.obj) :
    (MetrizableHomotopyCat.isoOfHomotopyEquiv e).inv =
      toHomotopyCat.map (MetrizableCat.ofHom e.invFun) := by rfl

/-- A morphism `toHomotopyCat.map f` in `MetrizableHomotopyCat` is an isomorphism if and only if
`f.hom.hom` admits a two-sided homotopy inverse. -/
theorem isIso_toHomotopyCat_map_iff {X Y : MetrizableCat.{u}} (f : X ⟶ Y) :
    IsIso (toHomotopyCat.map f) ↔
      ∃ g : C(Y.obj, X.obj),
        (g.comp f.hom.hom).Homotopic (ContinuousMap.id X.obj) ∧
          (f.hom.hom.comp g).Homotopic (ContinuousMap.id Y.obj) := by
  constructor
  · intro hIso
    obtain ⟨gMor, hgMor⟩ := toHomotopyCat.map_surjective (inv (toHomotopyCat.map f))
    refine ⟨gMor.hom.hom, ?_, ?_⟩
    · have h1 : toHomotopyCat.map (f ≫ gMor) = toHomotopyCat.map (𝟙 X) := by
        rw [toHomotopyCat.map_comp, hgMor, IsIso.hom_inv_id, toHomotopyCat.map_id]
      exact (toHomotopyCat_map_eq_iff (f ≫ gMor) (𝟙 X)).mp h1
    · have h2 : toHomotopyCat.map (gMor ≫ f) = toHomotopyCat.map (𝟙 Y) := by
        rw [toHomotopyCat.map_comp, hgMor, IsIso.inv_hom_id, toHomotopyCat.map_id]
      exact (toHomotopyCat_map_eq_iff (gMor ≫ f) (𝟙 Y)).mp h2
  · rintro ⟨g, hgf, hfg⟩
    let e : ContinuousMap.HomotopyEquiv X.obj Y.obj := ⟨f.hom.hom, g, hgf, hfg⟩
    have heq : toHomotopyCat.map f = (MetrizableHomotopyCat.isoOfHomotopyEquiv e).hom := by
      simp [e]
    rw [heq]; infer_instance

/-! ### 2. Approaching Maps and Equivalence of Sequential vs Accumulation Criteria -/

/-- Every point of a deformation-negligible subset $X \subseteq M$ is the limit in $M$ of a
sequence in the complement $M \setminus X$. -/
theorem exists_seq_compl_tendsto_of_isDeformationNegligible {M : Type*} [TopologicalSpace M]
    {X : Set M} (hX : IsDeformationNegligible X) :
    ∀ x ∈ X, ∃ u : ℕ → ↥(Xᶜ), Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) := by
  intro x _
  obtain ⟨u, hu, hlim⟩ := hX.exists_seq_notMem_tendsto x
  exact ⟨fun k ↦ ⟨u k, hu k⟩, hlim⟩

/-- A continuous map $\varphi : M \setminus X \to N \setminus Y$ is *$X$-$Y$-approaching* if for
every sequence $\{m_k\} \subseteq M \setminus X$ converging in $M$ to a point $x \in X$, the image
sequence $\{\varphi(m_k)\}$ admits a subsequence converging in $N$ to a point $y \in Y$. -/
def IsApproachingMap {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (X : Set M) (Y : Set N) (φ : C(↥(Xᶜ), ↥(Yᶜ))) : Prop :=
  ∀ (u : ℕ → ↥(Xᶜ)) (x : M), x ∈ X →
    Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) →
    ∃ y ∈ Y, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun k ↦ (φ (u (ns k)) : N)) atTop (𝓝 y)

/-- Unapplied definitional equation for `IsApproachingMap`. -/
theorem isApproachingMap_def {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (X : Set M) (Y : Set N) (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    IsApproachingMap X Y φ =
      ∀ (u : ℕ → ↥(Xᶜ)) (x : M), x ∈ X →
        Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) →
        ∃ y ∈ Y, ∃ ns : ℕ → ℕ, StrictMono ns ∧
          Tendsto (fun k ↦ (φ (u (ns k)) : N)) atTop (𝓝 y) := by rfl

/-- Characterization of `IsApproachingMap`. -/
@[simp, grind =]
theorem isApproachingMap_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (X : Set M) (Y : Set N) (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    IsApproachingMap X Y φ ↔
      ∀ (u : ℕ → ↥(Xᶜ)) (x : M), x ∈ X →
        Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) →
        ∃ y ∈ Y, ∃ ns : ℕ → ℕ, StrictMono ns ∧
          Tendsto (fun k ↦ (φ (u (ns k)) : N)) atTop (𝓝 y) := Iff.rfl

/-- On metrizable spaces, a continuous map $\varphi : M \setminus X \to N \setminus Y$ is
$X$-$Y$-approaching if and only if every sequence in $M \setminus X$ having a cluster point in $X$
is mapped by $\varphi$ to a sequence having a cluster point in $Y$. -/
theorem isApproachingMap_iff_mapClusterPt {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N] (X : Set M) (Y : Set N)
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    IsApproachingMap X Y φ ↔
      ∀ u : ℕ → ↥(Xᶜ), (∃ x ∈ X, MapClusterPt x atTop (fun k ↦ (u k : M))) →
        ∃ y ∈ Y, MapClusterPt y atTop (fun k ↦ (φ (u k) : N)) := by
  constructor
  · intro hφ u ⟨x, hx, hcl⟩
    obtain ⟨θ, hθ, hlim⟩ := hcl.tendsto_subseq
    obtain ⟨y, hy, ns, hns, hy_lim⟩ := hφ (u ∘ θ) x hx hlim
    refine ⟨y, hy, ?_⟩
    have hcl_sub : MapClusterPt y atTop ((fun k ↦ (φ (u k) : N)) ∘ (θ ∘ ns)) :=
      hy_lim.mapClusterPt
    rw [mapClusterPt_comp] at hcl_sub
    rw [mapClusterPt_def] at hcl_sub ⊢
    exact hcl_sub.mono (map_mono (hθ.comp hns).tendsto_atTop)
  · intro hcl_imp u x hx hlim
    obtain ⟨y, hy, hy_cl⟩ := hcl_imp u ⟨x, hx, hlim.mapClusterPt⟩
    obtain ⟨ns, hns, hy_lim⟩ := hy_cl.tendsto_subseq
    exact ⟨y, hy, ns, hns, hy_lim⟩

/-- The identity continuous map on $M \setminus X$ is $X$-$X$-approaching. -/
theorem isApproachingMap_id {M : Type*} [TopologicalSpace M] (X : Set M) :
    IsApproachingMap X X (ContinuousMap.id ↥(Xᶜ)) :=
  fun _ x hx hlim ↦ ⟨x, hx, id, strictMono_id, hlim⟩

/-- The composition of approaching maps is an approaching map. -/
theorem IsApproachingMap.comp {M N L : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace L] {X : Set M} {Y : Set N} {Z : Set L} {ψ : C(↥(Yᶜ), ↥(Zᶜ))}
    {φ : C(↥(Xᶜ), ↥(Yᶜ))} (hψ : IsApproachingMap Y Z ψ) (hφ : IsApproachingMap X Y φ) :
    IsApproachingMap X Z (ψ.comp φ) := by
  intro u x hx hlim
  obtain ⟨y, hy, ns₁, hns₁, hy_lim⟩ := hφ u x hx hlim
  obtain ⟨z, hz, ns₂, hns₂, hz_lim⟩ := hψ (fun k ↦ φ (u (ns₁ k))) y hy hy_lim
  exact ⟨z, hz, ns₁ ∘ ns₂, hns₁.comp hns₂, hz_lim⟩

/-- Homeomorphism between complement subspaces induced by an ambient homeomorphism `e` sending
`X` onto `Y`. -/
def complHomeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (e : M ≃ₜ N) (hXY : e '' X = Y) : ↥(Xᶜ) ≃ₜ ↥(Yᶜ) where
  toFun m := ⟨e m.1, fun hy ↦ m.2 (by
    rw [← hXY] at hy
    rcases hy with ⟨x, hx, hxe⟩
    exact e.injective hxe ▸ hx)⟩
  invFun n := ⟨e.symm n.1, fun hx ↦ n.2 (by
    have hmem : e (e.symm n.1) ∈ e '' X := mem_image_of_mem e hx
    rw [hXY, e.apply_symm_apply] at hmem
    exact hmem)⟩
  left_inv m := Subtype.ext (e.symm_apply_apply m.1)
  right_inv n := Subtype.ext (e.apply_symm_apply n.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Ambient coercion of `complHomeomorph`. -/
@[simp]
theorem complHomeomorph_apply_coe {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (e : M ≃ₜ N) (hXY : e '' X = Y) (m : ↥(Xᶜ)) :
    (complHomeomorph e hXY m : N) = e m.1 := by rfl

/-- Ambient coercion of `(complHomeomorph e hXY).symm`. -/
@[simp]
theorem complHomeomorph_symm_apply_coe {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (e : M ≃ₜ N) (hXY : e '' X = Y) (n : ↥(Yᶜ)) :
    ((complHomeomorph e hXY).symm n : M) = e.symm n.1 := by rfl

/-- The restriction of an ambient homeomorphism `e : M ≃ₜ N` with `e '' X = Y` to complements is
an $X$-$Y$-approaching map. -/
theorem isApproachingMap_complHomeomorph {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N} (e : M ≃ₜ N) (hXY : e '' X = Y) :
    IsApproachingMap X Y (complHomeomorph e hXY : C(↥(Xᶜ), ↥(Yᶜ))) := by
  intro u x hx hlim
  refine ⟨e x, hXY ▸ mem_image_of_mem e hx, id, strictMono_id, ?_⟩
  exact (e.continuous.continuousAt.tendsto.comp hlim).congr fun k ↦
    (complHomeomorph_apply_coe e hXY (u k)).symm

/-- Homeomorphism invariance of `IsApproachingMap` under ambient pair homeomorphisms on both
domain and codomain. -/
theorem isApproachingMap_congr_homeomorph {M M' N N' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
    {X : Set M} {X' : Set M'} {Y : Set N} {Y' : Set N'}
    (eM : M ≃ₜ M') (hX : eM '' X = X') (eN : N ≃ₜ N') (hY : eN '' Y = Y')
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    IsApproachingMap X' Y'
      ((complHomeomorph eN hY : C(↥(Yᶜ), ↥(Y'ᶜ))).comp
        (φ.comp ((complHomeomorph eM hX).symm : C(↥(X'ᶜ), ↥(Xᶜ))))) ↔
      IsApproachingMap X Y φ := by
  have hX_symm : eM.symm '' X' = X := by rw [← hX]; ext m; simp
  have hY_symm : eN.symm '' Y' = Y := by rw [← hY]; ext n; simp
  constructor
  · intro hφ'
    have hcomp := (isApproachingMap_complHomeomorph eN.symm hY_symm).comp
      (hφ'.comp (isApproachingMap_complHomeomorph eM hX))
    convert hcomp using 1
    ext m; simp
  · intro hφ
    have hM_symm :
        ((complHomeomorph eM hX).symm : C(↥(X'ᶜ), ↥(Xᶜ))) =
          (complHomeomorph eM.symm hX_symm : C(↥(X'ᶜ), ↥(Xᶜ))) := by
      ext m; simp
    rw [hM_symm]
    exact (isApproachingMap_complHomeomorph eN hY).comp
      (hφ.comp (isApproachingMap_complHomeomorph eM.symm hX_symm))

/-! ### 3. Approaching Category $\mathrm{MAppr}$ and Homotopy Category $\mathrm{hMAppr}$ -/

/-- An object of the approaching category $\mathrm{MAppr}$: a metrizable ambient space $M$
equipped with a closed deformation-negligible subset $X \subseteq M$. -/
structure ApproachingObj : Type (u + 1) where
  /-- The ambient metrizable topological space $M$. -/
  ambient : Type u
  /-- Topological structure on `ambient`. -/
  [instTop : TopologicalSpace ambient]
  /-- Metrizability of `ambient`. -/
  [instMetrizable : MetrizableSpace ambient]
  /-- The closed deformation-negligible subset $X \subseteq M$. -/
  sub : Set ambient
  /-- Proof that `sub` is closed and deformation-negligible in `ambient`. -/
  negligible : IsDeformationNegligible sub

/-- Ambient topological space instance for an `ApproachingObj`. -/
scoped instance instTopologicalSpaceApproachingObj (A : ApproachingObj.{u}) :
    TopologicalSpace A.ambient := A.instTop

/-- Ambient metrizable space instance for an `ApproachingObj`. -/
scoped instance instMetrizableSpaceApproachingObj (A : ApproachingObj.{u}) :
    MetrizableSpace A.ambient := A.instMetrizable

/-- The open complement $M \setminus X$ associated to an object `(M, X)` of `ApproachingObj`. -/
abbrev ApproachingObj.compl (A : ApproachingObj.{u}) : Type u := ↥(A.subᶜ)

/-- The complement `A.compl` of any `ApproachingObj` is metrizable. -/
instance instMetrizableSpaceApproachingCompl (A : ApproachingObj.{u}) :
    MetrizableSpace A.compl := inferInstance

/-- The distinguished subset `A.sub` of an `ApproachingObj` is closed in `A.ambient`. -/
theorem ApproachingObj.isClosed_sub (A : ApproachingObj.{u}) : IsClosed A.sub :=
  A.negligible.isClosed

/-- The complement `A.subᶜ` of an `ApproachingObj` is open in `A.ambient`. -/
theorem ApproachingObj.isOpen_compl (A : ApproachingObj.{u}) : IsOpen A.subᶜ :=
  A.isClosed_sub.isOpen_compl

/-- A morphism in $\mathrm{MAppr}$ from `(M, X)` to `(N, Y)`: a continuous $X$-$Y$-approaching map
`M \ X → N \ Y`. -/
@[ext]
structure ApproachingHom (A B : ApproachingObj.{u}) : Type u where
  /-- The underlying continuous map `A.compl → B.compl`. -/
  toContinuousMap : C(A.compl, B.compl)
  /-- Proof that `toContinuousMap` is approaching from `A.sub` to `B.sub`. -/
  approaching : IsApproachingMap A.sub B.sub toContinuousMap

/-- `FunLike` instance on `ApproachingHom A B` coercing morphisms to maps `A.compl → B.compl`. -/
instance instFunLikeApproachingHom (A B : ApproachingObj.{u}) :
    FunLike (ApproachingHom A B) A.compl B.compl :=
  ⟨fun φ ↦ φ.toContinuousMap, fun _ _ h ↦ ApproachingHom.ext (DFunLike.coe_injective h)⟩

/-- `ContinuousMapClass` instance on `ApproachingHom A B`. -/
instance instContinuousMapClassApproachingHom (A B : ApproachingObj.{u}) :
    ContinuousMapClass (ApproachingHom A B) A.compl B.compl where
  map_continuous φ := φ.toContinuousMap.continuous

/-- Coercion of `φ.toContinuousMap` agrees with function coercion of `φ`. -/
@[simp]
theorem ApproachingHom.coe_toContinuousMap {A B : ApproachingObj.{u}} (φ : ApproachingHom A B) :
    ⇑φ.toContinuousMap = ⇑φ := by rfl

/-- Applying `φ.toContinuousMap` agrees with applying `φ`. -/
@[simp]
theorem ApproachingHom.toContinuousMap_apply {A B : ApproachingObj.{u}} (φ : ApproachingHom A B)
    (m : A.compl) : φ.toContinuousMap m = φ m := by rfl

/-- Applying `ApproachingHom.mk` evaluates the underlying `ContinuousMap`. -/
@[simp]
theorem ApproachingHom.mk_apply {A B : ApproachingObj.{u}} (φ : C(A.compl, B.compl))
    (hφ : IsApproachingMap A.sub B.sub φ) (m : A.compl) :
    (ApproachingHom.mk φ hφ) m = φ m := by rfl

/-- The identity approaching morphism on `A : ApproachingObj`. -/
def ApproachingHom.id (A : ApproachingObj.{u}) : ApproachingHom A A :=
  ⟨ContinuousMap.id A.compl, isApproachingMap_id A.sub⟩

/-- Definitional equation for `ApproachingHom.id`. -/
theorem ApproachingHom.id_def (A : ApproachingObj.{u}) :
    ApproachingHom.id A = ⟨ContinuousMap.id A.compl, isApproachingMap_id A.sub⟩ := by rfl

/-- Underlying `ContinuousMap` of `ApproachingHom.id A`. -/
@[simp]
theorem ApproachingHom.id_toContinuousMap (A : ApproachingObj.{u}) :
    (ApproachingHom.id A).toContinuousMap = ContinuousMap.id A.compl := by rfl

/-- Pointwise evaluation of `ApproachingHom.id A`. -/
@[simp]
theorem ApproachingHom.id_apply (A : ApproachingObj.{u}) (m : A.compl) :
    ApproachingHom.id A m = m := by rfl

/-- Composition of approaching morphisms `ψ ∘ φ`. -/
def ApproachingHom.comp {A B C : ApproachingObj.{u}} (ψ : ApproachingHom B C)
    (φ : ApproachingHom A B) : ApproachingHom A C :=
  ⟨ψ.toContinuousMap.comp φ.toContinuousMap, ψ.approaching.comp φ.approaching⟩

/-- Definitional equation for `ApproachingHom.comp`. -/
theorem ApproachingHom.comp_def {A B C : ApproachingObj.{u}} (ψ : ApproachingHom B C)
    (φ : ApproachingHom A B) :
    ApproachingHom.comp ψ φ =
      ⟨ψ.toContinuousMap.comp φ.toContinuousMap, ψ.approaching.comp φ.approaching⟩ := by rfl

/-- Underlying `ContinuousMap` of `ApproachingHom.comp ψ φ`. -/
@[simp]
theorem ApproachingHom.comp_toContinuousMap {A B C : ApproachingObj.{u}} (ψ : ApproachingHom B C)
    (φ : ApproachingHom A B) :
    (ApproachingHom.comp ψ φ).toContinuousMap = ψ.toContinuousMap.comp φ.toContinuousMap := by rfl

/-- Pointwise evaluation of `ApproachingHom.comp ψ φ`. -/
@[simp]
theorem ApproachingHom.comp_apply {A B C : ApproachingObj.{u}} (ψ : ApproachingHom B C)
    (φ : ApproachingHom A B) (m : A.compl) :
    ApproachingHom.comp ψ φ m = ψ (φ m) := by rfl

/-- Category structure on `ApproachingObj` ($\mathrm{MAppr}$). -/
instance instCategoryApproachingObj : Category.{u} ApproachingObj.{u} where
  Hom A B := ApproachingHom A B
  id A := ApproachingHom.id A
  comp φ ψ := ApproachingHom.comp ψ φ
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

/-- The approaching category $\mathrm{MAppr}$. -/
abbrev ApproachingCat : Type (u + 1) := ApproachingObj.{u}

/-- `CoeFun` instance on categorical morphisms `A ⟶ B` in `ApproachingCat`. -/
instance instCoeFunApproachingCatHom (A B : ApproachingObj.{u}) :
    CoeFun (A ⟶ B) (fun _ ↦ A.compl → B.compl) :=
  ⟨fun φ ↦ ⇑φ.toContinuousMap⟩

/-- Underlying `ContinuousMap` of the categorical identity `𝟙 A` in `ApproachingCat`. -/
@[simp]
theorem ApproachingObj.id_toContinuousMap (A : ApproachingObj.{u}) :
    (𝟙 A : A ⟶ A).toContinuousMap = ContinuousMap.id A.compl := by rfl

/-- Underlying `ContinuousMap` of a categorical composition `φ ≫ ψ` in `ApproachingCat`. -/
@[simp]
theorem ApproachingObj.comp_toContinuousMap {A B C : ApproachingObj.{u}} (φ : A ⟶ B)
    (ψ : B ⟶ C) : (φ ≫ ψ).toContinuousMap = ψ.toContinuousMap.comp φ.toContinuousMap := by rfl

/-- Pointwise evaluation of `𝟙 A` in `ApproachingCat`. -/
theorem ApproachingObj.id_apply (A : ApproachingObj.{u}) (m : A.compl) :
    (𝟙 A : A ⟶ A) m = m := by rfl

/-- Pointwise evaluation of `φ ≫ ψ` in `ApproachingCat`. -/
theorem ApproachingObj.comp_apply {A B C : ApproachingObj.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
    (m : A.compl) : (φ ≫ ψ) m = ψ (φ m) := by rfl

/-- Canonical homeomorphism $(M \setminus X) \times [0, 1] \simeq_t
(M \times [0, 1]) \setminus (X \times [0, 1])$. -/
def complProdUnivHomeomorph {M : Type*} [TopologicalSpace M] (X : Set M) :
    ↥(Xᶜ) × unitInterval ≃ₜ ↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ) where
  toFun p := ⟨(p.1.1, p.2), fun h ↦ p.1.2 h.1⟩
  invFun q := (⟨q.1.1, fun hx ↦ q.2 ⟨hx, mem_univ q.1.2⟩⟩, q.1.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)

/-- Ambient coercion of `complProdUnivHomeomorph X p`. -/
@[simp]
theorem complProdUnivHomeomorph_apply_coe {M : Type*} [TopologicalSpace M] (X : Set M)
    (p : ↥(Xᶜ) × unitInterval) :
    (complProdUnivHomeomorph X p : M × unitInterval) = (p.1.1, p.2) := by rfl

/-- First projection of `(complProdUnivHomeomorph X).symm q` in $M$. -/
@[simp]
theorem complProdUnivHomeomorph_symm_apply_fst_coe {M : Type*} [TopologicalSpace M] (X : Set M)
    (q : ↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ)) :
    (((complProdUnivHomeomorph X).symm q).1 : M) = q.1.1 := by rfl

/-- Time coordinate of `(complProdUnivHomeomorph X).symm q`. -/
@[simp]
theorem complProdUnivHomeomorph_symm_apply_snd {M : Type*} [TopologicalSpace M] (X : Set M)
    (q : ↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ)) :
    ((complProdUnivHomeomorph X).symm q).2 = q.1.2 := by rfl

/-- Characterization of the cylinder approaching condition for a map
`Φ : C(↥(Xᶜ) × unitInterval, ↥(Yᶜ))` in terms of sequences `m_k → x ∈ X` and arbitrary time
sequences `t_k ∈ [0, 1]`. -/
theorem isApproachingMap_comp_complProdUnivHomeomorph_symm_iff {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {X : Set M} {Y : Set N}
    (Φ : C(↥(Xᶜ) × unitInterval, ↥(Yᶜ))) :
    IsApproachingMap (X ×ˢ (Set.univ : Set unitInterval)) Y
        (Φ.comp ((complProdUnivHomeomorph X).symm :
          C(↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ), ↥(Xᶜ) × unitInterval))) ↔
      ∀ (m : ℕ → ↥(Xᶜ)) (t : ℕ → unitInterval) (x : M), x ∈ X →
        Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x) →
        ∃ y ∈ Y, ∃ ns : ℕ → ℕ, StrictMono ns ∧
          Tendsto (fun k ↦ (Φ (m (ns k), t (ns k)) : N)) atTop (𝓝 y) := by
  constructor
  · intro hΦ m t x hx hm
    obtain ⟨t₀, ns₁, hns₁, ht₀⟩ := CompactSpace.tendsto_subseq t
    let w : ℕ → ↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ) :=
      fun k ↦ complProdUnivHomeomorph X (m (ns₁ k), t (ns₁ k))
    have hw : Tendsto (fun k ↦ (w k : M × unitInterval)) atTop (𝓝 (x, t₀)) := by
      rw [nhds_prod_eq]
      exact ((hm.comp hns₁.tendsto_atTop).prodMk ht₀).congr fun k ↦
        (complProdUnivHomeomorph_apply_coe X _).symm
    obtain ⟨y, hy, ns₂, hns₂, hy_lim⟩ := hΦ w (x, t₀) ⟨hx, mem_univ t₀⟩ hw
    refine ⟨y, hy, ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
    simpa [w] using hy_lim
  · intro hΦ w p hp hw
    rw [nhds_prod_eq, Filter.tendsto_prod_iff'] at hw
    let m : ℕ → ↥(Xᶜ) := fun k ↦ ((complProdUnivHomeomorph X).symm (w k)).1
    let t : ℕ → unitInterval := fun k ↦ ((complProdUnivHomeomorph X).symm (w k)).2
    have hm : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 p.1) :=
      hw.1.congr fun k ↦ (complProdUnivHomeomorph_symm_apply_fst_coe X (w k)).symm
    obtain ⟨y, hy, ns, hns, hy_lim⟩ := hΦ m t p.1 hp.1 hm
    exact ⟨y, hy, ns, hns, hy_lim⟩

/-- An *approaching homotopy* between continuous maps `φ ψ : C(↥(Xᶜ), ↥(Yᶜ))`: a continuous
$(X \times [0, 1]$-$Y$-approaching map on $(M \times [0, 1]) \setminus (X \times [0, 1])$
restricting to `φ` at time `0` and to `ψ` at time `1`. -/
@[ext]
structure ApproachingHomotopy {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} (φ ψ : C(↥(Xᶜ), ↥(Yᶜ))) where
  /-- The underlying continuous map on $(M \times [0, 1]) \setminus (X \times [0, 1])$. -/
  toContinuousMap : C(↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ), ↥(Yᶜ))
  /-- Proof that `toContinuousMap` is $(X \times [0, 1]$-$Y$-approaching. -/
  approaching : IsApproachingMap (X ×ˢ (Set.univ : Set unitInterval)) Y toContinuousMap
  /-- Boundary condition at `t = 0`. -/
  apply_zero : ∀ m : ↥(Xᶜ), toContinuousMap ⟨(m.1, 0), fun h ↦ m.2 h.1⟩ = φ m
  /-- Boundary condition at `t = 1`. -/
  apply_one : ∀ m : ↥(Xᶜ), toContinuousMap ⟨(m.1, 1), fun h ↦ m.2 h.1⟩ = ψ m

section ApproachingHomotopyAPI

variable {M N L : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
  {X : Set M} {Y : Set N} {Z : Set L}

/-- Transport an `ApproachingHomotopy` across `complProdUnivHomeomorph` to a continuous map on
`↥(Xᶜ) × unitInterval`. -/
def ApproachingHomotopy.toProd {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))} (H : ApproachingHomotopy φ ψ) :
    C(↥(Xᶜ) × unitInterval, ↥(Yᶜ)) :=
  H.toContinuousMap.comp (complProdUnivHomeomorph X :
    C(↥(Xᶜ) × unitInterval, ↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ)))

/-- Definitional equation for `ApproachingHomotopy.toProd`. -/
theorem ApproachingHomotopy.toProd_def {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))} (H : ApproachingHomotopy φ ψ) :
    H.toProd = H.toContinuousMap.comp (complProdUnivHomeomorph X :
      C(↥(Xᶜ) × unitInterval, ↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ))) := by rfl

/-- Evaluation of `ApproachingHomotopy.toProd` at `(m, t)`. -/
theorem ApproachingHomotopy.toProd_apply {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))} (H : ApproachingHomotopy φ ψ)
    (m : ↥(Xᶜ)) (t : unitInterval) :
    H.toProd (m, t) = H.toContinuousMap ⟨(m.1, t), fun h ↦ m.2 h.1⟩ := by rfl

/-- Evaluation of `ApproachingHomotopy.toProd` at time `0`. -/
@[simp]
theorem ApproachingHomotopy.toProd_zero {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))} (H : ApproachingHomotopy φ ψ)
    (m : ↥(Xᶜ)) : H.toProd (m, 0) = φ m := by
  rw [H.toProd_apply, H.apply_zero]

/-- Evaluation of `ApproachingHomotopy.toProd` at time `1`. -/
@[simp]
theorem ApproachingHomotopy.toProd_one {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))} (H : ApproachingHomotopy φ ψ)
    (m : ↥(Xᶜ)) : H.toProd (m, 1) = ψ m := by
  rw [H.toProd_apply, H.apply_one]

/-- Sequential approaching property of `H.toProd` for any sequence `m_k → x ∈ X` and arbitrary
times `t_k ∈ [0, 1]`. -/
theorem ApproachingHomotopy.exists_subseq_tendsto_toProd {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (H : ApproachingHomotopy φ ψ) {m : ℕ → ↥(Xᶜ)} (t : ℕ → unitInterval) {x : M} (hx : x ∈ X)
    (hm : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x)) :
    ∃ y ∈ Y, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun k ↦ (H.toProd (m (ns k), t (ns k)) : N)) atTop (𝓝 y) := by
  have heq :
      H.toProd.comp ((complProdUnivHomeomorph X).symm :
        C(↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ), ↥(Xᶜ) × unitInterval)) =
      H.toContinuousMap := by
    ext q; rw [ContinuousMap.comp_apply, H.toProd_def, ContinuousMap.comp_apply]; simp
  exact (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff H.toProd).mp
    (heq.symm ▸ H.approaching) m t x hx hm

/-- Ergonomic constructor for `ApproachingHomotopy` from a product map
`Φ : C(↥(Xᶜ) × unitInterval, ↥(Yᶜ))` satisfying the sequential approaching criterion. -/
def ApproachingHomotopy.ofProd {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (Φ : C(↥(Xᶜ) × unitInterval, ↥(Yᶜ)))
    (h_appr : ∀ (m : ℕ → ↥(Xᶜ)) (t : ℕ → unitInterval) (x : M), x ∈ X →
      Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x) →
      ∃ y ∈ Y, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Φ (m (ns k), t (ns k)) : N)) atTop (𝓝 y))
    (h0 : ∀ m : ↥(Xᶜ), Φ (m, 0) = φ m) (h1 : ∀ m : ↥(Xᶜ), Φ (m, 1) = ψ m) :
    ApproachingHomotopy φ ψ where
  toContinuousMap := Φ.comp ((complProdUnivHomeomorph X).symm :
    C(↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ), ↥(Xᶜ) × unitInterval))
  approaching := (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff Φ).mpr h_appr
  apply_zero m := by
    change Φ ((complProdUnivHomeomorph X).symm (complProdUnivHomeomorph X (m, 0))) = φ m
    simpa using h0 m
  apply_one m := by
    change Φ ((complProdUnivHomeomorph X).symm (complProdUnivHomeomorph X (m, 1))) = ψ m
    simpa using h1 m

/-- Applying `toProd` to `ApproachingHomotopy.ofProd` recovers the original product map `Φ`. -/
@[simp]
theorem ApproachingHomotopy.toProd_ofProd {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (Φ : C(↥(Xᶜ) × unitInterval, ↥(Yᶜ)))
    (h_appr : ∀ (m : ℕ → ↥(Xᶜ)) (t : ℕ → unitInterval) (x : M), x ∈ X →
      Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x) →
      ∃ y ∈ Y, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Φ (m (ns k), t (ns k)) : N)) atTop (𝓝 y))
    (h0 : ∀ m : ↥(Xᶜ), Φ (m, 0) = φ m) (h1 : ∀ m : ↥(Xᶜ), Φ (m, 1) = ψ m) :
    (ApproachingHomotopy.ofProd Φ h_appr h0 h1).toProd = Φ := by
  ext ⟨m, t⟩
  change (Φ ((complProdUnivHomeomorph X).symm (complProdUnivHomeomorph X (m, t))) : N) =
    (Φ (m, t) : N)
  simp

/-- Forget the approaching condition to obtain an ordinary `ContinuousMap.Homotopy φ ψ`. -/
def ApproachingHomotopy.toHomotopy {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))} (H : ApproachingHomotopy φ ψ) :
    ContinuousMap.Homotopy φ ψ where
  toContinuousMap := H.toProd.comp
    (Homeomorph.prodComm unitInterval ↥(Xᶜ) : C(unitInterval × ↥(Xᶜ), ↥(Xᶜ) × unitInterval))
  map_zero_left m := H.toProd_zero m
  map_one_left m := H.toProd_one m

/-- Pointwise evaluation of `ApproachingHomotopy.toHomotopy`. -/
@[simp]
theorem ApproachingHomotopy.toHomotopy_apply {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (H : ApproachingHomotopy φ ψ) (t : unitInterval) (m : ↥(Xᶜ)) :
    H.toHomotopy (t, m) = H.toProd (m, t) := by rfl

/-- The left endpoint `φ` of an `ApproachingHomotopy φ ψ` is automatically $X$-$Y$-approaching. -/
theorem ApproachingHomotopy.isApproachingMap_left {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (H : ApproachingHomotopy φ ψ) : IsApproachingMap X Y φ := by
  intro u x hx hu
  obtain ⟨y, hy, ns, hns, hlim⟩ := H.exists_subseq_tendsto_toProd (fun _ ↦ 0) hx hu
  exact ⟨y, hy, ns, hns, hlim.congr fun k ↦ by rw [H.toProd_zero]⟩

/-- The right endpoint `ψ` of an `ApproachingHomotopy φ ψ` is automatically $X$-$Y$-approaching. -/
theorem ApproachingHomotopy.isApproachingMap_right {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (H : ApproachingHomotopy φ ψ) : IsApproachingMap X Y ψ := by
  intro u x hx hu
  obtain ⟨y, hy, ns, hns, hlim⟩ := H.exists_subseq_tendsto_toProd (fun _ ↦ 1) hx hu
  exact ⟨y, hy, ns, hns, hlim.congr fun k ↦ by rw [H.toProd_one]⟩

/-- Reflexive `ApproachingHomotopy` on an approaching map `φ`. -/
def ApproachingHomotopy.refl {φ : C(↥(Xᶜ), ↥(Yᶜ))} (hφ : IsApproachingMap X Y φ) :
    ApproachingHomotopy φ φ :=
  ApproachingHomotopy.ofProd (φ.comp ContinuousMap.fst)
    (fun m _ x hx hm ↦ hφ m x hx hm) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Symmetric `ApproachingHomotopy` reversing time via `unitInterval.symmHomeomorph`. -/
def ApproachingHomotopy.symm {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))} (H : ApproachingHomotopy φ ψ) :
    ApproachingHomotopy ψ φ :=
  ApproachingHomotopy.ofProd
    (H.toProd.comp ((ContinuousMap.id ↥(Xᶜ)).prodMap
      (unitInterval.symmHomeomorph : C(unitInterval, unitInterval))))
    (fun _ t _ hx hm ↦ H.exists_subseq_tendsto_toProd (fun k ↦ σ (t k)) hx hm)
    (fun m ↦ by
      change H.toProd (m, unitInterval.symmHomeomorph 0) = ψ m
      rw [unitInterval.symmHomeomorph_apply, unitInterval.symm_zero, H.toProd_one])
    (fun m ↦ by
      change H.toProd (m, unitInterval.symmHomeomorph 1) = φ m
      rw [unitInterval.symmHomeomorph_apply, unitInterval.symm_one, H.toProd_zero])

/-- Transitive `ApproachingHomotopy` concatenating `H₁` and `H₂` at `t = 1 / 2`. -/
noncomputable def ApproachingHomotopy.trans {φ χ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (H₁ : ApproachingHomotopy φ χ) (H₂ : ApproachingHomotopy χ ψ) :
    ApproachingHomotopy φ ψ := by
  classical
  let F : ContinuousMap.Homotopy φ ψ := H₁.toHomotopy.trans H₂.toHomotopy
  let Φ : C(↥(Xᶜ) × unitInterval, ↥(Yᶜ)) := F.toContinuousMap.comp
    (Homeomorph.prodComm ↥(Xᶜ) unitInterval : C(↥(Xᶜ) × unitInterval, unitInterval × ↥(Xᶜ)))
  refine ApproachingHomotopy.ofProd Φ (fun m t x hx hm ↦ ?_)
    (fun m ↦ by simp [Φ, F]) (fun m ↦ by simp [Φ, F])
  by_cases hfreq : ∃ᶠ k in atTop, (t k : ℝ) ≤ 1 / 2
  · obtain ⟨ns₁, hns₁, hle⟩ := Filter.extraction_of_frequently_atTop hfreq
    let t₁ : ℕ → unitInterval := fun k ↦
      ⟨2 * (t (ns₁ k) : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨(t (ns₁ k)).2.1, hle k⟩⟩
    obtain ⟨y, hy, ns₂, hns₂, hy_lim⟩ :=
      H₁.exists_subseq_tendsto_toProd t₁ hx (hm.comp hns₁.tendsto_atTop)
    refine ⟨y, hy, ns₁ ∘ ns₂, hns₁.comp hns₂, hy_lim.congr fun k ↦ ?_⟩
    have hk : (t (ns₁ (ns₂ k)) : ℝ) ≤ 1 / 2 := hle (ns₂ k)
    dsimp [Φ, F, Function.comp_apply]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with hcond
    · rw [H₁.toHomotopy_apply]
    · exact False.elim (hcond hk)
  · have hfreq₂ : ∃ᶠ k in atTop, ¬ ((t k : ℝ) ≤ 1 / 2) := by
      rw [Filter.not_frequently] at hfreq; exact hfreq.frequently
    obtain ⟨ns₁, hns₁, hgt⟩ := Filter.extraction_of_frequently_atTop hfreq₂
    have hge : ∀ k, (1 : ℝ) / 2 ≤ (t (ns₁ k) : ℝ) := fun k ↦ le_of_not_ge (hgt k)
    let t₂ : ℕ → unitInterval := fun k ↦
      ⟨2 * (t (ns₁ k) : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨hge k, (t (ns₁ k)).2.2⟩⟩
    obtain ⟨y, hy, ns₂, hns₂, hy_lim⟩ :=
      H₂.exists_subseq_tendsto_toProd t₂ hx (hm.comp hns₁.tendsto_atTop)
    refine ⟨y, hy, ns₁ ∘ ns₂, hns₁.comp hns₂, hy_lim.congr fun k ↦ ?_⟩
    have hk : ¬ ((t (ns₁ (ns₂ k)) : ℝ) ≤ 1 / 2) := hgt (ns₂ k)
    dsimp [Φ, F, Function.comp_apply]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with hcond
    · exact False.elim (hk hcond)
    · rw [H₂.toHomotopy_apply]

/-- Horizontal composition of two approaching homotopies `Hψ` and `Hφ`. -/
def ApproachingHomotopy.comp {ψ₁ ψ₂ : C(↥(Yᶜ), ↥(Zᶜ))} {φ₁ φ₂ : C(↥(Xᶜ), ↥(Yᶜ))}
    (Hψ : ApproachingHomotopy ψ₁ ψ₂) (Hφ : ApproachingHomotopy φ₁ φ₂) :
    ApproachingHomotopy (ψ₁.comp φ₁) (ψ₂.comp φ₂) :=
  ApproachingHomotopy.ofProd (Hψ.toProd.comp (Hφ.toProd.prodMk ContinuousMap.snd))
    (fun _ t _ hx hm ↦ by
      obtain ⟨y, hy, ns₁, hns₁, hy_lim⟩ := Hφ.exists_subseq_tendsto_toProd t hx hm
      obtain ⟨z, hz, ns₂, hns₂, hz_lim⟩ :=
        Hψ.exists_subseq_tendsto_toProd (fun k ↦ t (ns₁ k)) hy hy_lim
      exact ⟨z, hz, ns₁ ∘ ns₂, hns₁.comp hns₂, hz_lim⟩)
    (fun m ↦ by simp [ContinuousMap.comp_apply, Hφ.toProd_zero, Hψ.toProd_zero])
    (fun m ↦ by simp [ContinuousMap.comp_apply, Hφ.toProd_one, Hψ.toProd_one])

/-- Postcomposition of an `ApproachingHomotopy` with an approaching map `η` on the left. -/
def ApproachingHomotopy.compLeft {η : C(↥(Yᶜ), ↥(Zᶜ))} (hη : IsApproachingMap Y Z η)
    {φ₁ φ₂ : C(↥(Xᶜ), ↥(Yᶜ))} (H : ApproachingHomotopy φ₁ φ₂) :
    ApproachingHomotopy (η.comp φ₁) (η.comp φ₂) where
  toContinuousMap := η.comp H.toContinuousMap
  approaching := hη.comp H.approaching
  apply_zero m := congrArg η (H.apply_zero m)
  apply_one m := congrArg η (H.apply_one m)

/-- Precomposition of an `ApproachingHomotopy` with an approaching map `ξ` on the right. -/
def ApproachingHomotopy.compRight {W : Type*} [TopologicalSpace W] {V : Set W}
    {φ₁ φ₂ : C(↥(Xᶜ), ↥(Yᶜ))} (H : ApproachingHomotopy φ₁ φ₂)
    {ξ : C(↥(Vᶜ), ↥(Xᶜ))} (hξ : IsApproachingMap V X ξ) :
    ApproachingHomotopy (φ₁.comp ξ) (φ₂.comp ξ) :=
  H.comp (ApproachingHomotopy.refl hξ)

/-- Two continuous maps `φ ψ : C(↥(Xᶜ), ↥(Yᶜ))` are *approaching homotopic* if there exists an
`ApproachingHomotopy φ ψ`. -/
def ApproachingHomotopic (φ ψ : C(↥(Xᶜ), ↥(Yᶜ))) : Prop :=
  Nonempty (ApproachingHomotopy φ ψ)

/-- Unapplied definitional equation for `ApproachingHomotopic`. -/
theorem approachingHomotopic_def (φ ψ : C(↥(Xᶜ), ↥(Yᶜ))) :
    ApproachingHomotopic φ ψ = Nonempty (ApproachingHomotopy φ ψ) := by rfl

/-- Characterization of `ApproachingHomotopic`. -/
@[simp, grind =]
theorem approachingHomotopic_iff (φ ψ : C(↥(Xᶜ), ↥(Yᶜ))) :
    ApproachingHomotopic φ ψ ↔ Nonempty (ApproachingHomotopy φ ψ) := Iff.rfl

/-- Every approaching map is approaching homotopic to itself. -/
theorem ApproachingHomotopic.refl {φ : C(↥(Xᶜ), ↥(Yᶜ))} (hφ : IsApproachingMap X Y φ) :
    ApproachingHomotopic φ φ := ⟨ApproachingHomotopy.refl hφ⟩

/-- Symmetry of `ApproachingHomotopic`. -/
theorem ApproachingHomotopic.symm {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))} (h : ApproachingHomotopic φ ψ) :
    ApproachingHomotopic ψ φ := let ⟨H⟩ := h; ⟨H.symm⟩

/-- Transitivity of `ApproachingHomotopic`. -/
theorem ApproachingHomotopic.trans {φ χ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (h₁ : ApproachingHomotopic φ χ) (h₂ : ApproachingHomotopic χ ψ) :
    ApproachingHomotopic φ ψ := let ⟨H₁⟩ := h₁; let ⟨H₂⟩ := h₂; ⟨H₁.trans H₂⟩

/-- Horizontal composition preserves `ApproachingHomotopic`. -/
theorem ApproachingHomotopic.comp {ψ₁ ψ₂ : C(↥(Yᶜ), ↥(Zᶜ))} {φ₁ φ₂ : C(↥(Xᶜ), ↥(Yᶜ))}
    (hψ : ApproachingHomotopic ψ₁ ψ₂) (hφ : ApproachingHomotopic φ₁ φ₂) :
    ApproachingHomotopic (ψ₁.comp φ₁) (ψ₂.comp φ₂) :=
  let ⟨Hψ⟩ := hψ; let ⟨Hφ⟩ := hφ; ⟨Hψ.comp Hφ⟩

/-- Left composition with an approaching map preserves `ApproachingHomotopic`. -/
theorem ApproachingHomotopic.compLeft {η : C(↥(Yᶜ), ↥(Zᶜ))} (hη : IsApproachingMap Y Z η)
    {φ₁ φ₂ : C(↥(Xᶜ), ↥(Yᶜ))} (h : ApproachingHomotopic φ₁ φ₂) :
    ApproachingHomotopic (η.comp φ₁) (η.comp φ₂) := let ⟨H⟩ := h; ⟨H.compLeft hη⟩

/-- Right composition with an approaching map preserves `ApproachingHomotopic`. -/
theorem ApproachingHomotopic.compRight {W : Type*} [TopologicalSpace W] {V : Set W}
    {φ₁ φ₂ : C(↥(Xᶜ), ↥(Yᶜ))} (h : ApproachingHomotopic φ₁ φ₂)
    {ξ : C(↥(Vᶜ), ↥(Xᶜ))} (hξ : IsApproachingMap V X ξ) :
    ApproachingHomotopic (φ₁.comp ξ) (φ₂.comp ξ) := let ⟨H⟩ := h; ⟨H.compRight hξ⟩

/-- Approaching homotopy implies ordinary homotopy of continuous maps on the complements. -/
theorem ApproachingHomotopic.toHomotopic {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (h : ApproachingHomotopic φ ψ) : ContinuousMap.Homotopic φ ψ := let ⟨H⟩ := h; ⟨H.toHomotopy⟩

end ApproachingHomotopyAPI

/-- Approaching homotopy relation on morphisms of `ApproachingCat` ($\mathrm{MAppr}$). -/
def approachingHomotopyRel : HomRel ApproachingCat.{u} :=
  fun _ _ φ ψ ↦ ApproachingHomotopic φ.toContinuousMap ψ.toContinuousMap

/-- Unapplied definitional equation for `approachingHomotopyRel`. -/
theorem approachingHomotopyRel_def :
    approachingHomotopyRel.{u} =
      fun _ _ φ ψ ↦ ApproachingHomotopic φ.toContinuousMap ψ.toContinuousMap := by rfl

/-- Characterization of `approachingHomotopyRel`. -/
@[simp, grind =]
theorem approachingHomotopyRel_iff {A B : ApproachingCat.{u}} (φ ψ : A ⟶ B) :
    approachingHomotopyRel φ ψ ↔
      ApproachingHomotopic φ.toContinuousMap ψ.toContinuousMap := Iff.rfl

/-- Approaching homotopy is an equivalence relation on each hom-type `A ⟶ B` of
`ApproachingCat`. -/
theorem equivalence_approachingHomotopyRel (A B : ApproachingCat.{u}) :
    Equivalence (@approachingHomotopyRel.{u} A B) :=
  ⟨fun φ ↦ ApproachingHomotopic.refl φ.approaching, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Approaching homotopy forms a categorical congruence on `ApproachingCat`. -/
instance instCongruenceApproachingHomotopyRel :
    CategoryTheory.Congruence approachingHomotopyRel.{u} where
  equivalence := equivalence_approachingHomotopyRel _ _
  comp_left φ _ _ hψ := hψ.compRight φ.approaching
  comp_right ψ hφ := hφ.compLeft ψ.approaching

/-- The approaching homotopy category $\mathrm{hMAppr}$. -/
abbrev ApproachingHomotopyCat : Type (u + 1) :=
  CategoryTheory.Quotient approachingHomotopyRel.{u}

/-- Canonical projection functor $\mathrm{MAppr} \to \mathrm{hMAppr}$. -/
def toApproachingHomotopyCat : ApproachingCat.{u} ⥤ ApproachingHomotopyCat.{u} :=
  CategoryTheory.Quotient.functor approachingHomotopyRel.{u}

/-- Definitional equation for `toApproachingHomotopyCat`. -/
theorem toApproachingHomotopyCat_def :
    toApproachingHomotopyCat.{u} =
      CategoryTheory.Quotient.functor approachingHomotopyRel.{u} := by rfl

/-- The projection functor `toApproachingHomotopyCat` is full. -/
instance instFullToApproachingHomotopyCat : toApproachingHomotopyCat.{u}.Full := by
  rw [toApproachingHomotopyCat_def]; infer_instance

/-- The projection functor `toApproachingHomotopyCat` is essentially surjective. -/
instance instEssSurjToApproachingHomotopyCat : toApproachingHomotopyCat.{u}.EssSurj := by
  rw [toApproachingHomotopyCat_def]; infer_instance

/-- Two morphisms of `ApproachingCat` have equal images in `ApproachingHomotopyCat` if and only
if their underlying continuous maps are approaching homotopic. -/
@[simp]
theorem toApproachingHomotopyCat_map_eq_iff {A B : ApproachingCat.{u}} (φ ψ : A ⟶ B) :
    toApproachingHomotopyCat.map φ = toApproachingHomotopyCat.map ψ ↔
      ApproachingHomotopic φ.toContinuousMap ψ.toContinuousMap := by
  rw [toApproachingHomotopyCat_def, CategoryTheory.Quotient.functor_map_eq_iff,
    approachingHomotopyRel_iff]

/-! ### 4. Map Extensions and Extension Set $X(\phi)$ -/

section MapExtensions

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A continuous map `φ : C(↥(Xᶜ), ↥(Yᶜ))` *extends* `f : C(X, Y)` via an ambient continuous map
`fBar : C(M, N)` if `fBar` agrees with `f` on `X`, agrees with `φ` on `Xᶜ`, and satisfies
`fBar ⁻¹' Y = X`. -/
def ExtendsMap (X : Set M) (Y : Set N) (φ : C(↥(Xᶜ), ↥(Yᶜ))) (f : C(X, Y))
    (fBar : C(M, N)) : Prop :=
  (∀ x : X, fBar x.1 = (f x).1) ∧ (∀ m : ↥(Xᶜ), fBar m.1 = (φ m).1) ∧ fBar ⁻¹' Y = X

/-- Unapplied definitional equation for `ExtendsMap`. -/
theorem extendsMap_def (X : Set M) (Y : Set N) (φ : C(↥(Xᶜ), ↥(Yᶜ))) (f : C(X, Y))
    (fBar : C(M, N)) :
    ExtendsMap X Y φ f fBar =
      ((∀ x : X, fBar x.1 = (f x).1) ∧ (∀ m : ↥(Xᶜ), fBar m.1 = (φ m).1) ∧
        fBar ⁻¹' Y = X) := by rfl

/-- Characterization of `ExtendsMap`. -/
@[simp, grind =]
theorem extendsMap_iff (X : Set M) (Y : Set N) (φ : C(↥(Xᶜ), ↥(Yᶜ))) (f : C(X, Y))
    (fBar : C(M, N)) :
    ExtendsMap X Y φ f fBar ↔
      (∀ x : X, fBar x.1 = (f x).1) ∧ (∀ m : ↥(Xᶜ), fBar m.1 = (φ m).1) ∧
        fBar ⁻¹' Y = X := Iff.rfl

/-- Restrict an ambient continuous map `fBar : C(M, N)` satisfying `fBar ⁻¹' Y = X` to the
complements `C(↥(Xᶜ), ↥(Yᶜ))`. -/
def restrictComplOfPreimage {X : Set M} {Y : Set N} (fBar : C(M, N))
    (hpre : fBar ⁻¹' Y = X) : C(↥(Xᶜ), ↥(Yᶜ)) :=
  ⟨fun m ↦ ⟨fBar m.1, fun hy ↦ m.2 (by
      have hm : m.1 ∈ fBar ⁻¹' Y := hy
      rwa [hpre] at hm)⟩,
    (fBar.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Ambient evaluation of `restrictComplOfPreimage`. -/
@[simp]
theorem restrictComplOfPreimage_apply_coe {X : Set M} {Y : Set N} (fBar : C(M, N))
    (hpre : fBar ⁻¹' Y = X) (m : ↥(Xᶜ)) :
    (restrictComplOfPreimage fBar hpre m : N) = fBar m.1 := by rfl

/-- Any continuous map `φ : C(↥(Xᶜ), ↥(Yᶜ))` admitting a continuous ambient map `fBar : C(M, N)`
that agrees with `φ` on `Xᶜ` and maps `X` into `Y` is automatically $X$-$Y$-approaching. -/
theorem isApproachingMap_of_ambient_extension {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))}
    (fBar : C(M, N)) (hφ : ∀ m : ↥(Xᶜ), fBar m.1 = (φ m).1) (hXY : MapsTo fBar X Y) :
    IsApproachingMap X Y φ := by
  intro u x hx hu
  refine ⟨fBar x, hXY hx, id, strictMono_id, ?_⟩
  exact (fBar.continuous.continuousAt.tendsto.comp hu).congr fun k ↦ hφ (u k)

/-- Any continuous map `φ : C(↥(Xᶜ), ↥(Yᶜ))` extending a map `f : C(X, Y)` via `ExtendsMap` is
automatically $X$-$Y$-approaching. -/
theorem IsApproachingMap.of_extendsMap {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))}
    {f : C(X, Y)} {fBar : C(M, N)} (hext : ExtendsMap X Y φ f fBar) :
    IsApproachingMap X Y φ :=
  isApproachingMap_of_ambient_extension fBar hext.2.1
    (fun _ hx ↦ by rw [← hext.2.2] at hx; exact hx)

/-- The restriction `restrictComplOfPreimage fBar hpre` of an ambient continuous map with
`fBar ⁻¹' Y = X` is $X$-$Y$-approaching. -/
theorem isApproachingMap_restrictComplOfPreimage {X : Set M} {Y : Set N} (fBar : C(M, N))
    (hpre : fBar ⁻¹' Y = X) : IsApproachingMap X Y (restrictComplOfPreimage fBar hpre) :=
  isApproachingMap_of_ambient_extension fBar
    (fun m ↦ (restrictComplOfPreimage_apply_coe _ _ m).symm)
    (fun _ hx ↦ by rw [← hpre] at hx; exact hx)

/-- An ambient continuous homotopy `FBar : C(M × unitInterval, N)` satisfying
`FBar ⁻¹' Y = X ×ˢ Set.univ` restricts on `(X ×ˢ Set.univ)ᶜ` to an `ApproachingHomotopy` between
any maps `φ ψ : C(↥(Xᶜ), ↥(Yᶜ))` matching its slices at `0` and `1`. -/
def ApproachingHomotopy.ofExtension {X : Set M} {Y : Set N} {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (FBar : C(M × unitInterval, N))
    (hpre : FBar ⁻¹' Y = X ×ˢ (Set.univ : Set unitInterval))
    (h0 : ∀ m : ↥(Xᶜ), FBar (m.1, 0) = (φ m).1)
    (h1 : ∀ m : ↥(Xᶜ), FBar (m.1, 1) = (ψ m).1) :
    ApproachingHomotopy φ ψ where
  toContinuousMap := restrictComplOfPreimage FBar hpre
  approaching := isApproachingMap_restrictComplOfPreimage FBar hpre
  apply_zero m := Subtype.ext ((restrictComplOfPreimage_apply_coe FBar hpre _).trans (h0 m))
  apply_one m := Subtype.ext ((restrictComplOfPreimage_apply_coe FBar hpre _).trans (h1 m))

/-- Existence of an ambient homotopy `FBar : C(M × unitInterval, N)` with
`FBar ⁻¹' Y = X ×ˢ Set.univ` matching `φ` at `0` and `ψ` at `1` implies `ApproachingHomotopic φ ψ`.
-/
theorem ApproachingHomotopic.of_extension {X : Set M} {Y : Set N} {φ ψ : C(↥(Xᶜ), ↥(Yᶜ))}
    (FBar : C(M × unitInterval, N))
    (hpre : FBar ⁻¹' Y = X ×ˢ (Set.univ : Set unitInterval))
    (h0 : ∀ m : ↥(Xᶜ), FBar (m.1, 0) = (φ m).1)
    (h1 : ∀ m : ↥(Xᶜ), FBar (m.1, 1) = (ψ m).1) :
    ApproachingHomotopic φ ψ :=
  ⟨ApproachingHomotopy.ofExtension FBar hpre h0 h1⟩

/-- The *extension set* $X(\varphi)$ of `φ : C(↥(Xᶜ), ↥(Yᶜ))`: the set of points `x ∈ X` for
which there exists `y ∈ Y` such that every sequence in `Xᶜ` converging to `x` has its `φ`-image
converging to `y`. -/
def extensionSet (X : Set M) (Y : Set N) (φ : C(↥(Xᶜ), ↥(Yᶜ))) : Set M :=
  { x ∈ X | ∃ y ∈ Y, ∀ u : ℕ → ↥(Xᶜ),
    Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) → Tendsto (fun k ↦ (φ (u k) : N)) atTop (𝓝 y) }

/-- Unapplied definitional equation for `extensionSet`. -/
theorem extensionSet_def (X : Set M) (Y : Set N) (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    extensionSet X Y φ =
      { x ∈ X | ∃ y ∈ Y, ∀ u : ℕ → ↥(Xᶜ),
        Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) →
        Tendsto (fun k ↦ (φ (u k) : N)) atTop (𝓝 y) } := by rfl

/-- Membership characterization for `extensionSet`. -/
@[simp, grind =]
theorem mem_extensionSet_iff {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))} {x : M} :
    x ∈ extensionSet X Y φ ↔
      x ∈ X ∧ ∃ y ∈ Y, ∀ u : ℕ → ↥(Xᶜ),
        Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) →
        Tendsto (fun k ↦ (φ (u k) : N)) atTop (𝓝 y) := Iff.rfl

/-- The extension set `extensionSet X Y φ` is contained in `X`. -/
theorem extensionSet_subset (X : Set M) (Y : Set N) (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    extensionSet X Y φ ⊆ X := fun _ hx ↦ hx.1

/-- For deformation-negligible `X` and Hausdorff `N`, the limit value `y ∈ Y` witnessing
`x ∈ extensionSet X Y φ` is unique. -/
theorem existsUnique_limit_of_mem_extensionSet [T2Space N] {X : Set M} {Y : Set N}
    (hX : IsDeformationNegligible X) {φ : C(↥(Xᶜ), ↥(Yᶜ))} {x : M}
    (hx : x ∈ extensionSet X Y φ) :
    ∃! y : N, y ∈ Y ∧ ∀ u : ℕ → ↥(Xᶜ),
      Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) → Tendsto (fun k ↦ (φ (u k) : N)) atTop (𝓝 y) := by
  obtain ⟨hxX, y, hyY, hy⟩ := hx
  refine ⟨y, ⟨hyY, hy⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_seq_compl_tendsto_of_isDeformationNegligible hX x hxX
  exact tendsto_nhds_unique (hy' u hu) (hy u hu)

private noncomputable def extensionFunAux {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (x : ↥(extensionSet X Y φ)) : ↥Y :=
  ⟨Classical.choose x.2.2, (Classical.choose_spec x.2.2).1⟩

private lemma tendsto_extensionFunAux {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))}
    (x : ↥(extensionSet X Y φ)) {u : ℕ → ↥(Xᶜ)}
    (hu : Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x.1)) :
    Tendsto (fun k ↦ (φ (u k) : N)) atTop (𝓝 (extensionFunAux φ x : N)) :=
  (Classical.choose_spec x.2.2).2 u hu

private noncomputable def combinedExtensionFunAux {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (z : ↥(Xᶜ ∪ extensionSet X Y φ)) : N := by
  classical
  exact if hz : z.1 ∈ Xᶜ then (φ ⟨z.1, hz⟩ : N)
    else (extensionFunAux φ ⟨z.1, z.2.resolve_left hz⟩ : N)

private lemma combinedExtensionFunAux_eq_of_mem_compl {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (z : ↥(Xᶜ ∪ extensionSet X Y φ)) (hz : z.1 ∈ Xᶜ) :
    combinedExtensionFunAux φ z = (φ ⟨z.1, hz⟩ : N) := by
  dsimp [combinedExtensionFunAux]; split_ifs; rfl

private lemma combinedExtensionFunAux_eq_of_mem_extensionSet {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (z : ↥(Xᶜ ∪ extensionSet X Y φ)) (hz : z.1 ∈ extensionSet X Y φ) :
    combinedExtensionFunAux φ z = (extensionFunAux φ ⟨z.1, hz⟩ : N) := by
  have hnot : z.1 ∉ Xᶜ := fun h ↦ h hz.1
  dsimp [combinedExtensionFunAux]; split_ifs; rfl

private lemma continuous_combinedExtensionFunAux [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    Continuous (combinedExtensionFunAux (Y := Y) φ) := by
  rw [continuous_iff_seqContinuous]
  intro w z hw
  have hwM : Tendsto (fun k ↦ (w k : M)) atTop (𝓝 z.1) := tendsto_subtype_rng.mp hw
  by_cases hz : z.1 ∈ Xᶜ
  · have hev : ∀ᶠ k in atTop, (w k : M) ∈ Xᶜ :=
      hwM.eventually (hX.isClosed.isOpen_compl.mem_nhds hz)
    let z₀ : ↥(Xᶜ) := ⟨z.1, hz⟩
    rw [combinedExtensionFunAux_eq_of_mem_compl φ z hz]
    classical
    let u : ℕ → ↥(Xᶜ) := fun k ↦ if hk : (w k : M) ∈ Xᶜ then ⟨(w k : M), hk⟩ else z₀
    have hu_eq : ∀ k (hk : (w k : M) ∈ Xᶜ), u k = ⟨(w k : M), hk⟩ := by
      intro k hk; dsimp [u]; split_ifs; rfl
    have hu_lim : Tendsto u atTop (𝓝 z₀) := by
      rw [tendsto_subtype_rng]
      refine hwM.congr' ?_
      filter_upwards [hev] with k hk
      rw [hu_eq k hk]
    have hφ_lim : Tendsto (fun k ↦ (φ (u k) : N)) atTop (𝓝 (φ z₀ : N)) :=
      (continuous_subtype_val.comp φ.continuous).continuousAt.tendsto.comp hu_lim
    refine hφ_lim.congr' ?_
    filter_upwards [hev] with k hk
    change (φ (u k) : N) = combinedExtensionFunAux φ (w k)
    rw [hu_eq k hk, combinedExtensionFunAux_eq_of_mem_compl φ (w k) hk]
  · have hzE : z.1 ∈ extensionSet X Y φ := z.2.resolve_left hz
    let x₀ : ↥(extensionSet X Y φ) := ⟨z.1, hzE⟩
    rw [combinedExtensionFunAux_eq_of_mem_extensionSet φ z hzE]
    let : MetricSpace M := metrizableSpaceMetric M
    let : MetricSpace N := metrizableSpaceMetric N
    have hex_u : ∀ k : ℕ, ∃ uk : ↥(Xᶜ),
        dist (uk : M) (w k : M) < 1 / ((k : ℝ) + 1) ∧
          dist (φ uk : N) (combinedExtensionFunAux φ (w k)) < 1 / ((k : ℝ) + 1) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      by_cases hwk : (w k : M) ∈ Xᶜ
      · refine ⟨⟨(w k : M), hwk⟩, by rw [dist_self]; exact hpos, ?_⟩
        rw [combinedExtensionFunAux_eq_of_mem_compl φ (w k) hwk, dist_self]
        exact hpos
      · have hwkE : (w k : M) ∈ extensionSet X Y φ := (w k).2.resolve_left hwk
        let xk : ↥(extensionSet X Y φ) := ⟨(w k : M), hwkE⟩
        rw [combinedExtensionFunAux_eq_of_mem_extensionSet φ (w k) hwkE]
        obtain ⟨v, hv⟩ := exists_seq_compl_tendsto_of_isDeformationNegligible hX xk.1 xk.2.1
        have hvφ := tendsto_extensionFunAux xk hv
        have hev₁ := hv.eventually (Metric.ball_mem_nhds xk.1 hpos)
        have hev₂ := hvφ.eventually (Metric.ball_mem_nhds (extensionFunAux φ xk : N) hpos)
        obtain ⟨j, hj₁, hj₂⟩ := (hev₁.and hev₂).exists
        exact ⟨v j, Metric.mem_ball.mp hj₁, Metric.mem_ball.mp hj₂⟩
    choose u hu_distM hu_distN using hex_u
    have h_inv_zero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hu_lim : Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x₀.1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 := hwM.eventually (Metric.ball_mem_nhds x₀.1 (half_pos hε))
      have h2 := h_inv_zero.eventually (eventually_lt_nhds (half_pos hε))
      filter_upwards [h1, h2] with k hk₁ hk₂
      calc dist (u k : M) x₀.1
          ≤ dist (u k : M) (w k : M) + dist (w k : M) x₀.1 := dist_triangle _ _ _
        _ < (1 / ((k : ℝ) + 1)) + ε / 2 := add_lt_add (hu_distM k) (Metric.mem_ball.mp hk₁)
        _ < ε / 2 + ε / 2 := add_lt_add_left hk₂ _
        _ = ε := add_halves ε
    have huφ_lim := tendsto_extensionFunAux x₀ hu_lim
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := huφ_lim.eventually
      (Metric.ball_mem_nhds (extensionFunAux φ x₀ : N) (half_pos hε))
    have h2 := h_inv_zero.eventually (eventually_lt_nhds (half_pos hε))
    filter_upwards [h1, h2] with k hk₁ hk₂
    calc dist (combinedExtensionFunAux φ (w k)) (extensionFunAux φ x₀ : N)
        ≤ dist (combinedExtensionFunAux φ (w k)) (φ (u k) : N) +
            dist (φ (u k) : N) (extensionFunAux φ x₀ : N) := dist_triangle _ _ _
      _ = dist (φ (u k) : N) (combinedExtensionFunAux φ (w k)) +
            dist (φ (u k) : N) (extensionFunAux φ x₀ : N) := by rw [dist_comm]
      _ < (1 / ((k : ℝ) + 1)) + ε / 2 := add_lt_add (hu_distN k) (Metric.mem_ball.mp hk₁)
      _ < ε / 2 + ε / 2 := add_lt_add_left hk₂ _
      _ = ε := add_halves ε

/-- The combined continuous extension map on $(M \setminus X) \cup X(\varphi) \to N$ agreeing
with `φ` on `Xᶜ` and sending each `x ∈ extensionSet X Y φ` to its unique limit in `Y`. -/
noncomputable def combinedExtensionMap [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    C(↥(Xᶜ ∪ extensionSet X Y φ), N) :=
  ⟨combinedExtensionFunAux (Y := Y) φ, continuous_combinedExtensionFunAux hX φ⟩

/-- The canonical continuous extension map $f : X(\varphi) \to Y$ on `extensionSet X Y φ`. -/
noncomputable def extensionMap [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    C(↥(extensionSet X Y φ), ↥Y) :=
  ⟨extensionFunAux φ, by
    let incl : ↥(extensionSet X Y φ) → ↥(Xᶜ ∪ extensionSet X Y φ) :=
      fun x ↦ ⟨x.1, Or.inr x.2⟩
    have hincl : Continuous incl :=
      (continuous_subtype_val : Continuous (Subtype.val : ↥(extensionSet X Y φ) → M)).subtype_mk
        fun x ↦ Or.inr x.2
    have hcont : Continuous (fun x : ↥(extensionSet X Y φ) ↦
        combinedExtensionMap (Y := Y) hX φ (incl x)) :=
      (combinedExtensionMap hX φ).continuous.comp hincl
    have heq : (fun x : ↥(extensionSet X Y φ) ↦ (extensionFunAux φ x : N)) =
        fun x ↦ combinedExtensionMap (Y := Y) hX φ (incl x) :=
      funext fun x ↦ (combinedExtensionFunAux_eq_of_mem_extensionSet φ (incl x) x.2).symm
    exact (heq ▸ hcont).subtype_mk fun x ↦ (extensionFunAux φ x).2⟩

/-- Evaluation of `combinedExtensionMap` on any point whose underlying coordinate lies in `Xᶜ`. -/
theorem combinedExtensionMap_eq_of_mem_compl [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (z : ↥(Xᶜ ∪ extensionSet X Y φ)) (hz : z.1 ∈ Xᶜ) :
    combinedExtensionMap (Y := Y) hX φ z = (φ ⟨z.1, hz⟩ : N) :=
  combinedExtensionFunAux_eq_of_mem_compl φ z hz

/-- Evaluation of `combinedExtensionMap` on any point whose underlying coordinate lies in
`extensionSet X Y φ`. -/
theorem combinedExtensionMap_eq_of_mem_extensionSet [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (z : ↥(Xᶜ ∪ extensionSet X Y φ)) (hz : z.1 ∈ extensionSet X Y φ) :
    combinedExtensionMap (Y := Y) hX φ z = (extensionMap hX φ ⟨z.1, hz⟩ : N) :=
  combinedExtensionFunAux_eq_of_mem_extensionSet φ z hz

/-- On `Xᶜ`, `combinedExtensionMap` agrees with `φ`. -/
@[simp]
theorem combinedExtensionMap_of_mem_compl [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (m : ↥(Xᶜ)) :
    combinedExtensionMap (Y := Y) hX φ ⟨m.1, Or.inl m.2⟩ = (φ m : N) :=
  combinedExtensionFunAux_eq_of_mem_compl φ ⟨m.1, Or.inl m.2⟩ m.2

/-- On `extensionSet X Y φ`, `combinedExtensionMap` agrees with `extensionMap`. -/
@[simp]
theorem combinedExtensionMap_of_mem_extensionSet [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (x : ↥(extensionSet X Y φ)) :
    combinedExtensionMap (Y := Y) hX φ ⟨x.1, Or.inr x.2⟩ = (extensionMap hX φ x : N) :=
  combinedExtensionFunAux_eq_of_mem_extensionSet φ ⟨x.1, Or.inr x.2⟩ x.2

/-- For any `x : ↥(extensionSet X Y φ)` and any sequence `u : ℕ → ↥(Xᶜ)` converging to `x.1`,
the images `φ (u k)` converge in `N` to `extensionMap hX φ x`. -/
theorem tendsto_extensionMap [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (x : ↥(extensionSet X Y φ)) {u : ℕ → ↥(Xᶜ)}
    (hu : Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x.1)) :
    Tendsto (fun k ↦ (φ (u k) : N)) atTop (𝓝 (extensionMap hX φ x : N)) :=
  tendsto_extensionFunAux x hu

/-- A map `φ : C(↥(Xᶜ), ↥(Yᶜ))` *extends on a subspace* `A ⊆ X` by `f' : C(A, Y)` if `φ` and `f'`
combine into a single continuous map `C(↥(Xᶜ ∪ A), N)`. -/
def ExtendsOnSubspace (X : Set M) {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (A : Set M)
    (f' : C(A, Y)) : Prop :=
  ∃ g : C(↥(Xᶜ ∪ A), N),
    (∀ m : ↥(Xᶜ), g ⟨m.1, Or.inl m.2⟩ = (φ m).1) ∧ (∀ a : A, g ⟨a.1, Or.inr a.2⟩ = (f' a).1)

/-- Unapplied definitional equation for `ExtendsOnSubspace`. -/
theorem extendsOnSubspace_def (X : Set M) {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (A : Set M)
    (f' : C(A, Y)) :
    ExtendsOnSubspace X φ A f' =
      ∃ g : C(↥(Xᶜ ∪ A), N),
        (∀ m : ↥(Xᶜ), g ⟨m.1, Or.inl m.2⟩ = (φ m).1) ∧
          (∀ a : A, g ⟨a.1, Or.inr a.2⟩ = (f' a).1) := by rfl

/-- Characterization of `ExtendsOnSubspace`. -/
@[simp, grind =]
theorem extendsOnSubspace_iff (X : Set M) {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (A : Set M)
    (f' : C(A, Y)) :
    ExtendsOnSubspace X φ A f' ↔
      ∃ g : C(↥(Xᶜ ∪ A), N),
        (∀ m : ↥(Xᶜ), g ⟨m.1, Or.inl m.2⟩ = (φ m).1) ∧
          (∀ a : A, g ⟨a.1, Or.inr a.2⟩ = (f' a).1) := Iff.rfl

/-- The canonical map `extensionMap hX φ` combines continuously with `φ` on
`Xᶜ ∪ extensionSet X Y φ`. -/
theorem extendsOnSubspace_extensionMap [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    ExtendsOnSubspace X φ (extensionSet X Y φ) (extensionMap hX φ) :=
  ⟨combinedExtensionMap hX φ,
    combinedExtensionMap_of_mem_compl hX φ,
    combinedExtensionMap_of_mem_extensionSet hX φ⟩

/-- Maximality and uniqueness characterization of `extensionSet` and `extensionMap`: for any
subset `A ⊆ X` and continuous map `f' : C(A, Y)`, `φ` combines continuously with `f'` on `Xᶜ ∪ A`
if and only if `A ⊆ extensionSet X Y φ` and `f'` coincides with the restriction of `extensionMap`.
-/
theorem extendsOnSubspace_iff_subset_extensionSet [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    {A : Set M} (hAX : A ⊆ X) (f' : C(A, Y)) :
    ExtendsOnSubspace X φ A f' ↔
      ∃ hAE : A ⊆ extensionSet X Y φ,
        ∀ a : A, f' a = extensionMap hX φ ⟨a.1, hAE a.2⟩ := by
  constructor
  · rintro ⟨g, hg_compl, hg_A⟩
    have hAE : A ⊆ extensionSet X Y φ := by
      intro x hxA
      refine ⟨hAX hxA, (f' ⟨x, hxA⟩).1, (f' ⟨x, hxA⟩).2, fun u hu ↦ ?_⟩
      let u' : ℕ → ↥(Xᶜ ∪ A) := fun k ↦ ⟨(u k).1, Or.inl (u k).2⟩
      have hu' : Tendsto u' atTop (𝓝 ⟨x, Or.inr hxA⟩) := tendsto_subtype_rng.mpr hu
      have hg_lim : Tendsto (fun k ↦ g (u' k)) atTop (𝓝 (g ⟨x, Or.inr hxA⟩)) :=
        g.continuous.continuousAt.tendsto.comp hu'
      rw [hg_A ⟨x, hxA⟩] at hg_lim
      exact hg_lim.congr fun k ↦ hg_compl (u k)
    refine ⟨hAE, fun a ↦ Subtype.ext ?_⟩
    obtain ⟨u, hu⟩ := exists_seq_compl_tendsto_of_isDeformationNegligible hX a.1 (hAX a.2)
    let u' : ℕ → ↥(Xᶜ ∪ A) := fun k ↦ ⟨(u k).1, Or.inl (u k).2⟩
    have hu' : Tendsto u' atTop (𝓝 ⟨a.1, Or.inr a.2⟩) := tendsto_subtype_rng.mpr hu
    have hg_lim : Tendsto (fun k ↦ (φ (u k) : N)) atTop (𝓝 (f' a : N)) := by
      have h1 : Tendsto (fun k ↦ g (u' k)) atTop (𝓝 (g ⟨a.1, Or.inr a.2⟩)) :=
        g.continuous.continuousAt.tendsto.comp hu'
      rw [hg_A a] at h1
      exact h1.congr fun k ↦ hg_compl (u k)
    exact tendsto_nhds_unique hg_lim (tendsto_extensionMap hX φ ⟨a.1, hAE a.2⟩ hu)
  · rintro ⟨hAE, hf'⟩
    have hsub : Xᶜ ∪ A ⊆ Xᶜ ∪ extensionSet X Y φ := Set.union_subset_union_right Xᶜ hAE
    let incl : C(↥(Xᶜ ∪ A), ↥(Xᶜ ∪ extensionSet X Y φ)) :=
      ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
    refine ⟨(combinedExtensionMap hX φ).comp incl, fun m ↦ ?_, fun a ↦ ?_⟩
    · exact combinedExtensionMap_of_mem_compl hX φ m
    · rw [hf' a]; exact combinedExtensionMap_of_mem_extensionSet hX φ ⟨a.1, hAE a.2⟩

/-- Uniqueness of `extensionMap`: any continuous map `f₁ : C(↥(extensionSet X Y φ), ↥Y)` that
combines continuously with `φ` on `Xᶜ ∪ extensionSet X Y φ` is equal to `extensionMap hX φ`. -/
theorem extensionMap_unique [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    {f₁ : C(↥(extensionSet X Y φ), ↥Y)}
    (hf₁ : ExtendsOnSubspace X φ (extensionSet X Y φ) f₁) :
    f₁ = extensionMap hX φ := by
  obtain ⟨_, h_eq⟩ :=
    (extendsOnSubspace_iff_subset_extensionSet hX φ (extensionSet_subset X Y φ) f₁).mp hf₁
  ext x; exact congrArg Subtype.val (h_eq x)

/-- Uniqueness of `combinedExtensionMap`: any continuous map on `Xᶜ ∪ extensionSet X Y φ` agreeing
with `φ` on `Xᶜ` and with `extensionMap hX φ` on `extensionSet X Y φ` equals
`combinedExtensionMap hX φ`. -/
theorem combinedExtensionMap_unique [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    {g : C(↥(Xᶜ ∪ extensionSet X Y φ), N)}
    (hg_compl : ∀ m : ↥(Xᶜ), g ⟨m.1, Or.inl m.2⟩ = (φ m).1)
    (hg_ext : ∀ x : ↥(extensionSet X Y φ), g ⟨x.1, Or.inr x.2⟩ = (extensionMap hX φ x).1) :
    g = combinedExtensionMap hX φ := by
  ext ⟨z, hz | hz⟩
  · exact (hg_compl ⟨z, hz⟩).trans (combinedExtensionMap_of_mem_compl hX φ ⟨z, hz⟩).symm
  · exact (hg_ext ⟨z, hz⟩).trans (combinedExtensionMap_of_mem_extensionSet hX φ ⟨z, hz⟩).symm

/-- For deformation-negligible `X ⊆ M` in metrizable ambient spaces `M` and `N`, a map
`φ : C(↥(Xᶜ), ↥(Yᶜ))` extends across all of `X` via `ExtendsMap` if and only if
`extensionSet X Y φ = X`. -/
theorem exists_extendsMap_iff_extensionSet_eq [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hX : IsDeformationNegligible X) (φ : C(↥(Xᶜ), ↥(Yᶜ))) :
    (∃ (f : C(X, Y)) (fBar : C(M, N)), ExtendsMap X Y φ f fBar) ↔
      extensionSet X Y φ = X := by
  constructor
  · rintro ⟨f, fBar, hf, hφ, _⟩
    have hext : ExtendsOnSubspace X φ X f :=
      ⟨fBar.comp ⟨Subtype.val, continuous_subtype_val⟩, hφ, hf⟩
    obtain ⟨hXE, _⟩ :=
      (extendsOnSubspace_iff_subset_extensionSet hX φ Subset.rfl f).mp hext
    exact Subset.antisymm (extensionSet_subset X Y φ) hXE
  · intro hEq
    let inclX : C(↥X, ↥(extensionSet X Y φ)) :=
      ⟨fun x ↦ ⟨x.1, hEq.symm ▸ x.2⟩,
        (continuous_subtype_val : Continuous (Subtype.val : ↥X → M)).subtype_mk _⟩
    let f : C(X, Y) := (extensionMap hX φ).comp inclX
    have huniv : ∀ m : M, m ∈ Xᶜ ∪ extensionSet X Y φ := by
      intro m; rw [hEq, compl_union_self]; trivial
    let toUnion : C(M, ↥(Xᶜ ∪ extensionSet X Y φ)) :=
      ⟨fun m ↦ ⟨m, huniv m⟩, continuous_id.subtype_mk _⟩
    let fBar : C(M, N) := (combinedExtensionMap hX φ).comp toUnion
    refine ⟨f, fBar, fun x ↦ ?_, fun m ↦ ?_, ?_⟩
    · exact combinedExtensionMap_of_mem_extensionSet hX φ ⟨x.1, hEq.symm ▸ x.2⟩
    · exact combinedExtensionMap_of_mem_compl hX φ m
    · ext m
      simp only [mem_preimage]
      by_cases hm : m ∈ X
      · have hval : fBar m = (f ⟨m, hm⟩).1 :=
          combinedExtensionMap_of_mem_extensionSet hX φ ⟨m, hEq.symm ▸ hm⟩
        rw [hval]
        exact ⟨fun _ ↦ hm, fun _ ↦ (f ⟨m, hm⟩).2⟩
      · have hval : fBar m = (φ ⟨m, hm⟩).1 :=
          combinedExtensionMap_of_mem_compl hX φ ⟨m, hm⟩
        rw [hval]
        exact ⟨fun hy ↦ False.elim ((φ ⟨m, hm⟩).2 hy), fun hx ↦ False.elim (hm hx)⟩

end MapExtensions

end Papers.arxiv_2311_11624
