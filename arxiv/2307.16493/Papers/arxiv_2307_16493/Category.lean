module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazmiye Alemdar, Hasan Arslan, "A Note on
   the Soft Group Category", arXiv:2307.16493 (v1), https://arxiv.org/abs/2307.16493v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Basic
public import Papers.arxiv_2307_16493.Preliminaries

/-!
# The Soft Group Category, Soft Kernels, Monomorphisms, and Epimorphisms

This module formalizes Section 3 of Nazmiye Alemdar and Hasan Arslan, *A Note on the Soft Group
Category* (`arXiv:2307.16493v1`), proved under standard Lean axioms. We equip bundled soft
groups `SoftGrpCat` with their `CategoryTheory.LargeCategory` structure, relate categorical
isomorphisms to soft group isomorphisms, construct forgetful functors to `GrpCat` and `Type`,
introduce the soft kernel of a soft group homomorphism, and establish the characterizations of
monomorphisms, split monomorphisms, and epimorphisms in `SoftGrpCat`.

## Main declarations

* `Papers.arxiv_2307_16493.instCategorySoftGrpCat`: the `LargeCategory` instance on
  `SoftGrpCat.{u}` with morphisms `SoftGroupHom X Y`, identity `SoftGroupHom.id X`, and
  diagrammatic composition `u ≫ v = v.comp u`.
* `Papers.arxiv_2307_16493.hom_ext` and `Papers.arxiv_2307_16493.hom_eq_iff`: extensionality
  of morphisms in `SoftGrpCat` via equality of underlying group homomorphisms and parameter maps.
* `Papers.arxiv_2307_16493.isIso_iff_isSoftGroupIso` and
  `Papers.arxiv_2307_16493.nonempty_iso_iff_areSoftGroupIso`: equivalence between categorical
  isomorphisms in `SoftGrpCat` and soft group isomorphisms.
* `Papers.arxiv_2307_16493.forgetGrp` and `Papers.arxiv_2307_16493.forgetParam`: forgetful
  functors from `SoftGrpCat.{u}` to `GrpCat.{u}` and `Type u`.
* `Papers.arxiv_2307_16493.SoftGroupHom.softKernelParamSet`,
  `Papers.arxiv_2307_16493.SoftGroupHom.softKernel`,
  `Papers.arxiv_2307_16493.SoftGroupHom.softKernelSoftSet`, and
  `Papers.arxiv_2307_16493.SoftGroupHom.softKernelIncl`: the soft kernel parameter subset
  `A' = {x ∈ A | F(x) = ker f}`, the restricted soft group `(F', A')_G`, its `SoftSet` soft
  subset view, and its canonical inclusion morphism into `X`.
* `Papers.arxiv_2307_16493.SoftGroupHom.HasNonemptySoftKernel`,
  `Papers.arxiv_2307_16493.softKernelParamSet_id_zmod2CompleteSoftGrp`, and
  `Papers.arxiv_2307_16493.softHomOfGroupHom`: existence predicate, empty-kernel-parameter
  witness on `zmod2CompleteSoftGrp`, and general realization of any group homomorphism `f : G →* K`
  as a soft group homomorphism with nonempty soft kernel.
* `Papers.arxiv_2307_16493.injective_hom_iff_isTrivialSoftGroup_softKernel`: when `F(x) = ker f`
  for some `x ∈ A`, `f` is injective if and only if the soft kernel is a trivial soft group.
* `Papers.arxiv_2307_16493.injective_of_mono`, `Papers.arxiv_2307_16493.mono_of_injective`,
  and `Papers.arxiv_2307_16493.mono_iff_injective_of_exists_ker`: monomorphism criteria in
  `SoftGrpCat`.
* `Papers.arxiv_2307_16493.injective_of_splitMono`: split monomorphisms in `SoftGrpCat` have
  injective underlying group homomorphisms and parameter maps.
* `Papers.arxiv_2307_16493.epi_of_epi_hom_and_surjective_paramMap` and
  `Papers.arxiv_2307_16493.epi_of_surjective`: epimorphism criteria in `SoftGrpCat`.

## Source correspondence

* Section 3, Proposition 3.1 (`main.tex` lines 171–177): `instCategorySoftGrpCat`, `id_hom_cat`,
  `id_paramMap_cat`, `comp_hom_cat`, `comp_paramMap_cat`, `isIso_iff_isSoftGroupIso`,
  `nonempty_iso_iff_areSoftGroupIso`, `forgetGrp`, `forgetParam`.
* Section 3, Definition 3.2 and Equation (2) `\label{kernel}` (`main.tex` lines 181–187):
  `SoftGroupHom.softKernelParamSet`, `SoftGroupHom.softKernel`,
  `SoftGroupHom.softKernelSoftSet`, `SoftGroupHom.softKernelSoftSet_le_toSoftSet`,
  `SoftGroupHom.softKernelIncl`.
* Section 3, Remark 3.3 (`main.tex` lines 188–190): `SoftGroupHom.HasNonemptySoftKernel`,
  `softKernelParamSet_id_zmod2CompleteSoftGrp`, `not_hasNonemptySoftKernel_id_zmod2CompleteSoftGrp`,
  `softHomOfGroupHom`, `hasNonemptySoftKernel_softHomOfGroupHom`.
* Section 3, Theorem 3.4 (`main.tex` lines 192–199):
  `injective_hom_iff_isTrivialSoftGroup_softKernel`.
* Section 3, Definition 3.5 `\label{equality}` (`main.tex` lines 201–203): `hom_ext`, `hom_eq_iff`.
* Section 3, Theorem 3.6 (`main.tex` lines 205–286): `injective_of_mono`.
* Section 3, Theorem 3.7 (`main.tex` lines 288–294): `mono_of_injective`,
  `mono_iff_injective_of_exists_ker`.
* Section 3, Theorem 3.8 (`main.tex` lines 296–302): `injective_of_splitMono`,
  `SplitMono.injective_hom_and_paramMap`.
* Section 3, Theorem 3.9 (`main.tex` lines 304–310): `epi_of_epi_hom_and_surjective_paramMap`,
  `epi_of_surjective`.

## Formalization Notes

* In the first paragraph of the proof of Theorem 3.6 (`main.tex` line 225, `arXiv:2307.16493v1`),
  to show that `ker f = {e}` when `(f, p) : (F, A)_G → (H, B)_K` is monic and `F(x) = ker f` for
  some `x ∈ A`, the proof compares `(i_{ker f}, i_{A'})` with `(f', i_{A'})` from the soft group
  `(F', A')_{ker f}` (where `F'(a) = ker f` on `ker f`) to `(F, A)_G`, with `f' : ker f → G`
  defined by `f'(z) = e`. Whenever `ker f ≠ {e}` and `A' ≠ ∅`, however, the image of `F'(a)` under
  `f'` is `{e}` rather than `ker f = F(i_{A'}(a))`, so `(f', i_{A'})` does not commute with the
  power-set diagram of Definition 2.6 (`not_isSoftGroupHom_one_zmod2KerSoftGrp`, contrasted with
  `isSoftGroupHom_subtype_zmod2KerSoftGrp`). Theorem 3.6 itself holds as stated
  (`injective_of_mono`) by testing monicity against the two coordinate-projection morphisms from
  the completely soft group over `ker f × ker f` mapped to a witness `x₀ ∈ A'`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16493

open CategoryTheory

universe u

/-! ### Category structure on soft groups, morphism equality, and forgetful functors -/

/-- Category structure on bundled soft groups `SoftGrpCat`, with morphisms `SoftGroupHom X Y`,
identity `SoftGroupHom.id X`, and diagrammatic composition `u ≫ v = v.comp u`. -/
scoped instance instCategorySoftGrpCat : CategoryTheory.LargeCategory SoftGrpCat.{u} where
  Hom X Y := SoftGroupHom X Y
  id X := SoftGroupHom.id X
  comp u v := v.comp u
  id_comp u := by exact SoftGroupHom.comp_id u
  comp_id u := by exact SoftGroupHom.id_comp u
  assoc u v w := by exact (SoftGroupHom.comp_assoc w v u).symm

/-- Underlying group homomorphism of the categorical identity `𝟙 X` in `SoftGrpCat`. -/
@[simp, grind =]
theorem id_hom_cat (X : SoftGrpCat.{u}) : (𝟙 X : X ⟶ X).hom = MonoidHom.id X.Grp := rfl

/-- Underlying parameter map of the categorical identity `𝟙 X` in `SoftGrpCat`. -/
@[simp, grind =]
theorem id_paramMap_cat (X : SoftGrpCat.{u}) : (𝟙 X : X ⟶ X).paramMap = _root_.id := rfl

/-- Underlying group homomorphism of categorical composition `u ≫ v` in `SoftGrpCat`. -/
@[simp, grind =]
theorem comp_hom_cat {X Y Z : SoftGrpCat.{u}} (u : X ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).hom = v.hom.comp u.hom := rfl

/-- Underlying parameter map of categorical composition `u ≫ v` in `SoftGrpCat`. -/
@[simp, grind =]
theorem comp_paramMap_cat {X Y Z : SoftGrpCat.{u}} (u : X ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).paramMap = v.paramMap ∘ u.paramMap := rfl

/-- Extensionality for morphisms in `SoftGrpCat`: two morphisms `u, v : X ⟶ Y` are equal when
their underlying group homomorphisms and parameter maps coincide. -/
@[scoped ext]
theorem hom_ext {X Y : SoftGrpCat.{u}} {u v : X ⟶ Y}
    (hhom : u.hom = v.hom) (hparam : u.paramMap = v.paramMap) : u = v :=
  SoftGroupHom.ext hhom hparam

/-- Two morphisms in `SoftGrpCat` are equal if and only if both their underlying group
homomorphisms and their parameter maps are equal. -/
theorem hom_eq_iff {X Y : SoftGrpCat.{u}} {u v : X ⟶ Y} :
    u = v ↔ u.hom = v.hom ∧ u.paramMap = v.paramMap :=
  ⟨fun h ↦ ⟨congrArg SoftGroup.SoftGroupHom.hom h, congrArg SoftGroup.SoftGroupHom.paramMap h⟩,
    fun ⟨hhom, hparam⟩ ↦ hom_ext hhom hparam⟩

/-- A morphism in `SoftGrpCat` is a categorical isomorphism if and only if it is a soft group
isomorphism (its group homomorphism and parameter map are both bijective). -/
theorem isIso_iff_isSoftGroupIso {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    CategoryTheory.IsIso u ↔ u.IsSoftGroupIso := by
  refine ⟨fun _ ↦ ?_, fun hu ↦ ⟨⟨u.invOfIso hu, u.invOfIso_comp hu, u.comp_invOfIso hu⟩⟩⟩
  let v : Y ⟶ X := inv u
  have huv : u ≫ v = 𝟙 X := IsIso.hom_inv_id u
  have hvu : v ≫ u = 𝟙 Y := IsIso.inv_hom_id u
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Function.LeftInverse.injective (g := v.hom) fun g ↦
      congrArg (fun w : X ⟶ X ↦ w.hom g) huv
  · exact Function.RightInverse.surjective (g := v.hom) fun k ↦
      congrArg (fun w : Y ⟶ Y ↦ w.hom k) hvu
  · exact Function.LeftInverse.injective (g := v.paramMap) fun a ↦
      congrArg (fun w : X ⟶ X ↦ w.paramMap a) huv
  · exact Function.RightInverse.surjective (g := v.paramMap) fun b ↦
      congrArg (fun w : Y ⟶ Y ↦ w.paramMap b) hvu

/-- Two objects in `SoftGrpCat` are categorically isomorphic (`Nonempty (X ≅ Y)`) if and only if
they are isomorphic as soft groups (`AreSoftGroupIso X Y`). -/
theorem nonempty_iso_iff_areSoftGroupIso (X Y : SoftGrpCat.{u}) :
    Nonempty (X ≅ Y) ↔ AreSoftGroupIso X Y := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.hom, (isIso_iff_isSoftGroupIso e.hom).mp inferInstance⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  let u' : X ⟶ Y := u
  have : CategoryTheory.IsIso u' := (isIso_iff_isSoftGroupIso u').mpr hu
  exact ⟨asIso u'⟩

/-- Forgetful functor from `SoftGrpCat` to `GrpCat` sending `(F, A)_G` to `G` and `(f, p)` to `f`.
-/
def forgetGrp : SoftGrpCat.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of X.Grp
  map u := GrpCat.ofHom u.hom
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- Object action of `forgetGrp`. -/
@[simp]
theorem forgetGrp_obj (X : SoftGrpCat.{u}) : forgetGrp.obj X = GrpCat.of X.Grp := rfl

/-- Morphism action of `forgetGrp`. -/
@[simp]
theorem forgetGrp_map {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    forgetGrp.map u = GrpCat.ofHom u.hom := rfl

/-- Forgetful functor from `SoftGrpCat` to `Type u` sending `(F, A)_G` to its parameter type `A`
and `(f, p)` to `p`. -/
def forgetParam : SoftGrpCat.{u} ⥤ Type u where
  obj X := X.Param
  map u := TypeCat.ofHom u.paramMap
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- Object action of `forgetParam`. -/
@[simp]
theorem forgetParam_obj (X : SoftGrpCat.{u}) : forgetParam.obj X = X.Param := rfl

/-- Morphism action of `forgetParam`. -/
@[simp]
theorem forgetParam_map {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    forgetParam.map u = TypeCat.ofHom u.paramMap := rfl

/-! ### Soft kernels of soft group homomorphisms -/

namespace SoftGroupHom

/-- The soft kernel parameter subset `A' = {x ∈ A | F(x) = ker f}` of a soft group homomorphism
`u = (f, p) : (F, A)_G → (H, B)_K`. -/
def softKernelParamSet {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : Set X.Param :=
  {x : X.Param | X.approx x = u.hom.ker}

/-- Definitional unfolding of `SoftGroupHom.softKernelParamSet`. -/
theorem softKernelParamSet_def {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.softKernelParamSet = {x : X.Param | X.approx x = u.hom.ker} := rfl

/-- Membership in `u.softKernelParamSet` holds precisely when `X.approx x = u.hom.ker`. -/
@[simp, grind =]
theorem mem_softKernelParamSet_iff {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) (x : X.Param) :
    x ∈ u.softKernelParamSet ↔ X.approx x = u.hom.ker := Iff.rfl

/-- The soft kernel `(F', A')_G` of a soft group homomorphism `u = (f, p) : (F, A)_G → (H, B)_K`,
defined by restricting `F` to `A' = {x ∈ A | F(x) = ker f}` over the ambient group `G`. -/
def softKernel {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : SoftGrpCat.{u} :=
  X.restrict u.softKernelParamSet

/-- Definitional unfolding of `SoftGroupHom.softKernel`. -/
theorem softKernel_def {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.softKernel = X.restrict u.softKernelParamSet := rfl

/-- Underlying group of `u.softKernel`. -/
@[simp]
theorem softKernel_grp {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) : u.softKernel.Grp = X.Grp := rfl

/-- Parameter type of `u.softKernel`. -/
@[simp]
theorem softKernel_param {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.softKernel.Param = ↥u.softKernelParamSet := rfl

/-- Subgroup approximation of `u.softKernel` at `a : u.softKernelParamSet`. -/
@[simp, grind =]
theorem softKernel_approx {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) (a : u.softKernelParamSet) :
    u.softKernel.approx a = X.approx a.1 := rfl

/-- Every approximation subgroup of `u.softKernel` equals `u.hom.ker`. -/
theorem softKernel_approx_eq_ker {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) (a : u.softKernelParamSet) :
    u.softKernel.approx a = u.hom.ker :=
  a.2

/-- Unbundled `SoftSet` view `(F', A')` of the soft kernel of `u` over `X.Grp` with parameter
universe `X.Param`. -/
def softKernelSoftSet {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : SoftSet X.Grp X.Param :=
  X.restrictSoftSet u.softKernelParamSet

/-- Definitional unfolding of `SoftGroupHom.softKernelSoftSet`. -/
theorem softKernelSoftSet_def {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.softKernelSoftSet = X.restrictSoftSet u.softKernelParamSet := rfl

/-- The soft kernel `u.softKernelSoftSet` satisfies the unbundled `SoftSet.IsSoftGroup` predicate.
-/
theorem isSoftGroup_softKernelSoftSet {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.softKernelSoftSet.IsSoftGroup :=
  X.isSoftGroup_restrictSoftSet u.softKernelParamSet

/-- Viewed as soft sets over `X.Grp`, the soft kernel `(F', A')` is a soft subset of `(F, A)`. -/
theorem softKernelSoftSet_le_toSoftSet {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.softKernelSoftSet ≤ X.toSoftSet :=
  X.restrictSoftSet_le_toSoftSet u.softKernelParamSet

/-- Canonical inclusion morphism `(1_G, i_{A'}) : u.softKernel ⟶ X` from the soft kernel of `u`
into its domain soft group `X`. -/
def softKernelIncl {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : u.softKernel ⟶ X where
  hom := MonoidHom.id X.Grp
  paramMap := Subtype.val
  map_approx := by
    intro a
    exact Subgroup.map_id (X.approx a.1)

/-- Underlying group homomorphism of `u.softKernelIncl`. -/
@[simp, grind =]
theorem softKernelIncl_hom {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.softKernelIncl.hom = MonoidHom.id X.Grp := rfl

/-- Underlying parameter inclusion map of `u.softKernelIncl`. -/
@[simp, grind =]
theorem softKernelIncl_paramMap {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.softKernelIncl.paramMap = Subtype.val := rfl

/-- Predicate that `u : X ⟶ Y` admits at least one parameter `x : X.Param` with
`X.approx x = u.hom.ker`, so that its soft kernel has a nonempty parameter set. -/
def HasNonemptySoftKernel {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : Prop :=
  ∃ x : X.Param, X.approx x = u.hom.ker

/-- Definitional unfolding of `SoftGroupHom.HasNonemptySoftKernel`. -/
theorem hasNonemptySoftKernel_def {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.HasNonemptySoftKernel = (∃ x : X.Param, X.approx x = u.hom.ker) := rfl

/-- `u.HasNonemptySoftKernel` holds if and only if the parameter type `u.softKernel.Param` is
nonempty. -/
theorem hasNonemptySoftKernel_iff_nonempty_param {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.HasNonemptySoftKernel ↔ Nonempty u.softKernel.Param :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩⟩, fun ⟨⟨x, hx⟩⟩ ↦ ⟨x, hx⟩⟩

/-- `u.HasNonemptySoftKernel` holds if and only if `u.softKernelParamSet` is nonempty. -/
theorem hasNonemptySoftKernel_iff_nonempty_set {X Y : SoftGrpCat.{u}} (u : X ⟶ Y) :
    u.HasNonemptySoftKernel ↔ u.softKernelParamSet.Nonempty := Iff.rfl

end SoftGroupHom

/-- The identity morphism on `zmod2CompleteSoftGrp` has empty soft kernel parameter set, witnessing
that `u.softKernelParamSet` can be empty when no parameter realizes `u.hom.ker`. -/
theorem softKernelParamSet_id_zmod2CompleteSoftGrp :
    SoftGroupHom.softKernelParamSet (𝟙 zmod2CompleteSoftGrp) = ∅ := by
  ext x
  simp only [SoftGroupHom.mem_softKernelParamSet_iff, id_hom_cat, MonoidHom.ker_id,
    Set.mem_empty_iff_false, iff_false]
  intro h
  rcases x with ⟨⟩
  exact not_isTrivialSoftGroup_zmod2CompleteSoftGrp fun ⟨⟩ ↦ h

/-- The identity morphism on `zmod2CompleteSoftGrp` does not have a nonempty soft kernel. -/
theorem not_hasNonemptySoftKernel_id_zmod2CompleteSoftGrp :
    ¬ SoftGroupHom.HasNonemptySoftKernel (𝟙 zmod2CompleteSoftGrp) := by
  rw [SoftGroupHom.hasNonemptySoftKernel_iff_nonempty_set,
    softKernelParamSet_id_zmod2CompleteSoftGrp]
  exact Set.not_nonempty_empty

/-- Explicit soft group homomorphism realizing an arbitrary group homomorphism `f : G →* K` with
singleton parameter sets and `F(*) = f.ker`, `H(*) = ⊥`, so that its soft kernel is nonempty. -/
def softHomOfGroupHom {G K : Type u} [Group G] [Group K] (f : G →* K) :
    SoftGrpCat.mkOf G PUnit.{u + 1} (fun _ ↦ f.ker) ⟶
      SoftGrpCat.mkOf K PUnit.{u + 1} (fun _ ↦ ⊥) where
  hom := f
  paramMap := fun _ ↦ PUnit.unit
  map_approx := by
    intro _
    change f.ker.map f = ⊥
    ext k
    simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.mem_bot]
    exact ⟨fun ⟨_, hg, hfk⟩ ↦ hfk.symm.trans hg,
      fun hk ↦ ⟨1, map_one f, (map_one f).trans hk.symm⟩⟩

/-- Underlying group homomorphism of `softHomOfGroupHom f`. -/
@[simp, grind =]
theorem softHomOfGroupHom_hom {G K : Type u} [Group G] [Group K] (f : G →* K) :
    (softHomOfGroupHom f).hom = f := rfl

/-- Underlying parameter map of `softHomOfGroupHom f`. -/
@[simp, grind =]
theorem softHomOfGroupHom_paramMap {G K : Type u} [Group G] [Group K] (f : G →* K) :
    (softHomOfGroupHom f).paramMap = fun _ ↦ PUnit.unit := rfl

/-- Every group homomorphism `f : G →* K` induces a soft group homomorphism `softHomOfGroupHom f`
with nonempty soft kernel. -/
theorem hasNonemptySoftKernel_softHomOfGroupHom {G K : Type u} [Group G] [Group K] (f : G →* K) :
    (softHomOfGroupHom f).HasNonemptySoftKernel :=
  ⟨PUnit.unit, rfl⟩

/-- If `u : X ⟶ Y` satisfies `X.approx x = u.hom.ker` for some `x : X.Param`, then `u.hom` is
injective if and only if the soft kernel `u.softKernel` is a trivial soft group. -/
theorem injective_hom_iff_isTrivialSoftGroup_softKernel {X Y : SoftGrpCat.{u}} (u : X ⟶ Y)
    (hx : ∃ x : X.Param, X.approx x = u.hom.ker) :
    Function.Injective u.hom ↔ IsTrivialSoftGroup u.softKernel := by
  rw [← MonoidHom.ker_eq_bot_iff, isTrivialSoftGroup_iff]
  refine ⟨fun hker a ↦ ?_, fun htriv ↦ ?_⟩
  · exact a.2.trans hker
  · obtain ⟨x, hx_eq⟩ := hx
    exact hx_eq.symm.trans (htriv ⟨x, hx_eq⟩)

/-! ### Monomorphisms, split monomorphisms, and epimorphisms in `SoftGrpCat` -/

/-- If `u : X ⟶ Y` is a monomorphism in `SoftGrpCat` and `X.approx x = u.hom.ker` for some
`x : X.Param`, then both `u.hom` and `u.paramMap` are injective. -/
theorem injective_of_mono {X Y : SoftGrpCat.{u}} (u : X ⟶ Y)
    (hx : ∃ x : X.Param, X.approx x = u.hom.ker) [CategoryTheory.Mono u] :
    Function.Injective u.hom ∧ Function.Injective u.paramMap := by
  obtain ⟨x₀, hx₀⟩ := hx
  have hf : Function.Injective u.hom := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro z hz
    let W : SoftGrpCat.{u} :=
      SoftGrpCat.mkOf (↥u.hom.ker × ↥u.hom.ker) PUnit.{u + 1} (fun _ ↦ ⊤)
    let g₁ : (↥u.hom.ker × ↥u.hom.ker) →* X.Grp :=
      u.hom.ker.subtype.comp (MonoidHom.fst ↥u.hom.ker ↥u.hom.ker)
    let g₂ : (↥u.hom.ker × ↥u.hom.ker) →* X.Grp :=
      u.hom.ker.subtype.comp (MonoidHom.snd ↥u.hom.ker ↥u.hom.ker)
    let w₁ : W ⟶ X :=
      { hom := g₁
        paramMap := fun _ ↦ x₀
        map_approx := by
          intro _
          change (⊤ : Subgroup (↥u.hom.ker × ↥u.hom.ker)).map g₁ = X.approx x₀
          rw [hx₀]
          ext g
          simp only [Subgroup.mem_map, Subgroup.mem_top, true_and]
          exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.1.2, fun hg ↦ ⟨(⟨g, hg⟩, 1), rfl⟩⟩ }
    let w₂ : W ⟶ X :=
      { hom := g₂
        paramMap := fun _ ↦ x₀
        map_approx := by
          intro _
          change (⊤ : Subgroup (↥u.hom.ker × ↥u.hom.ker)).map g₂ = X.approx x₀
          rw [hx₀]
          ext g
          simp only [Subgroup.mem_map, Subgroup.mem_top, true_and]
          exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.2.2, fun hg ↦ ⟨(1, ⟨g, hg⟩), rfl⟩⟩ }
    have hw_comp : w₁ ≫ u = w₂ ≫ u := by
      apply hom_ext
      · ext p
        change u.hom p.1.1 = u.hom p.2.1
        rw [MonoidHom.mem_ker.mp p.1.2, MonoidHom.mem_ker.mp p.2.2]
      · rfl
    have hw : w₁ = w₂ := (cancel_mono u).mp hw_comp
    have hval : w₁.hom (⟨z, hz⟩, 1) = w₂.hom (⟨z, hz⟩, 1) :=
      congrArg (fun w : W ⟶ X ↦ w.hom (⟨z, hz⟩, 1)) hw
    exact Subgroup.mem_bot.mpr hval
  refine ⟨hf, ?_⟩
  intro x y hxy
  classical
  have hFxy : X.approx x = X.approx y := by
    have hmap : (X.approx x).map u.hom = (X.approx y).map u.hom := by
      rw [u.map_approx x, hxy, u.map_approx y]
    ext g
    exact ⟨fun hg ↦ (Subgroup.mem_map_iff_mem hf).mp (hmap ▸ Subgroup.mem_map_of_mem u.hom hg),
      fun hg ↦ (Subgroup.mem_map_iff_mem hf).mp (hmap.symm ▸ Subgroup.mem_map_of_mem u.hom hg)⟩
  let p₁ : X.Param → X.Param := fun a ↦ if a = x ∨ a = y then x else a
  let p₂ : X.Param → X.Param := fun a ↦ if a = x ∨ a = y then y else a
  let v₁ : X ⟶ X :=
    { hom := MonoidHom.id X.Grp
      paramMap := p₁
      map_approx := by
        intro a
        rw [Subgroup.map_id]
        dsimp only [p₁]
        split_ifs with ha
        · rcases ha with rfl | rfl
          · rfl
          · exact hFxy.symm
        · rfl }
  let v₂ : X ⟶ X :=
    { hom := MonoidHom.id X.Grp
      paramMap := p₂
      map_approx := by
        intro a
        rw [Subgroup.map_id]
        dsimp only [p₂]
        split_ifs with ha
        · rcases ha with rfl | rfl
          · exact hFxy
          · rfl
        · rfl }
  have hv_comp : v₁ ≫ u = v₂ ≫ u := by
    apply hom_ext
    · rfl
    · funext a
      change u.paramMap (p₁ a) = u.paramMap (p₂ a)
      dsimp only [p₁, p₂]
      split_ifs with ha
      · exact hxy
      · rfl
  have hv : v₁ = v₂ := (cancel_mono u).mp hv_comp
  have hx_eval : v₁.paramMap x = v₂.paramMap x :=
    congrArg (fun v : X ⟶ X ↦ v.paramMap x) hv
  simpa [v₁, v₂, p₁, p₂] using hx_eval

/-! ### Benchmark witness for the kernel-inclusion proof step over `Multiplicative (ZMod 2)` -/

/-- Trivial-homomorphism morphism `zmod2CompleteSoftGrp ⟶ zmod2TrivialSoftGrp` over
`Multiplicative (ZMod 2)` with singleton parameter sets, whose kernel `⊤` is realized at
`PUnit.unit`. -/
def zmod2TrivialHom : zmod2CompleteSoftGrp ⟶ zmod2TrivialSoftGrp where
  hom := 1
  paramMap := _root_.id
  map_approx := by
    intro _
    change (⊤ : Subgroup (Multiplicative (ZMod 2))).map (1 : _ →* _) = ⊥
    ext k
    simp only [Subgroup.mem_map, Subgroup.mem_top, MonoidHom.one_apply, true_and, Subgroup.mem_bot]
    exact ⟨fun ⟨_, hk⟩ ↦ hk.symm, fun hk ↦ ⟨1, hk.symm⟩⟩

/-- Underlying group homomorphism of `zmod2TrivialHom`. -/
@[simp, grind =]
theorem zmod2TrivialHom_hom : zmod2TrivialHom.hom = 1 := rfl

/-- Underlying parameter map of `zmod2TrivialHom`. -/
@[simp, grind =]
theorem zmod2TrivialHom_paramMap : zmod2TrivialHom.paramMap = _root_.id := rfl

/-- `zmod2TrivialHom` satisfies `HasNonemptySoftKernel` since `zmod2CompleteSoftGrp.approx () = ⊤`
coincides with `ker 1 = ⊤`. -/
theorem hasNonemptySoftKernel_zmod2TrivialHom : zmod2TrivialHom.HasNonemptySoftKernel :=
  ⟨PUnit.unit, MonoidHom.ker_one.symm⟩

/-- Soft group `(F', A')_{ker f}` over the kernel subgroup `↥zmod2TrivialHom.hom.ker` with
parameter type `zmod2TrivialHom.softKernelParamSet` and full subgroup approximation `⊤`. -/
def zmod2KerSoftGrp : SoftGrpCat.{0} :=
  SoftGrpCat.mkOf ↥zmod2TrivialHom.hom.ker zmod2TrivialHom.softKernelParamSet (fun _ ↦ ⊤)

/-- Pairing the subgroup inclusion `zmod2TrivialHom.hom.ker.subtype` with the parameter inclusion
`Subtype.val` yields a valid soft group homomorphism `zmod2KerSoftGrp → zmod2CompleteSoftGrp`. -/
theorem isSoftGroupHom_subtype_zmod2KerSoftGrp :
    IsSoftGroupHom (X := zmod2KerSoftGrp) (Y := zmod2CompleteSoftGrp)
      zmod2TrivialHom.hom.ker.subtype Subtype.val := by
  refine (isSoftGroupHom_iff_map (X := zmod2KerSoftGrp) (Y := zmod2CompleteSoftGrp)
    zmod2TrivialHom.hom.ker.subtype Subtype.val).mpr fun a ↦ ?_
  change (⊤ : Subgroup ↥zmod2TrivialHom.hom.ker).map zmod2TrivialHom.hom.ker.subtype =
    zmod2CompleteSoftGrp.approx a.1
  rw [a.2]
  ext g
  simp only [Subgroup.mem_map, Subgroup.mem_top, Subgroup.coe_subtype, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hg ↦ ⟨⟨g, hg⟩, rfl⟩⟩

/-- Pairing the trivial group homomorphism `1 : zmod2KerSoftGrp.Grp →* zmod2CompleteSoftGrp.Grp`
with the parameter inclusion `Subtype.val` does not satisfy `IsSoftGroupHom`, because the image of
`⊤` under `1` is `⊥ ≠ ⊤`. -/
theorem not_isSoftGroupHom_one_zmod2KerSoftGrp :
    ¬ IsSoftGroupHom (X := zmod2KerSoftGrp) (Y := zmod2CompleteSoftGrp) 1 Subtype.val := by
  intro h
  have h' := (isSoftGroupHom_iff_map (X := zmod2KerSoftGrp) (Y := zmod2CompleteSoftGrp)
    1 Subtype.val).mp h
  have ha₀ : PUnit.unit ∈ zmod2TrivialHom.softKernelParamSet := MonoidHom.ker_one.symm
  have hmap := h' ⟨PUnit.unit, ha₀⟩
  let g₀ : zmod2CompleteSoftGrp.Grp := Multiplicative.ofAdd (1 : ZMod 2)
  have hmem : g₀ ∈ (zmod2KerSoftGrp.approx ⟨PUnit.unit, ha₀⟩).map
      (1 : zmod2KerSoftGrp.Grp →* zmod2CompleteSoftGrp.Grp) :=
    hmap.symm ▸ Subgroup.mem_top g₀
  rcases Subgroup.mem_map.mp hmem with ⟨_, _, h1⟩
  cases Multiplicative.ofAdd.injective h1.symm

/-! ### Sufficiency for monomorphisms, split monomorphisms, and epimorphisms -/

/-- If both `u.hom` and `u.paramMap` are injective, then `u` is a monomorphism in `SoftGrpCat`. -/
theorem mono_of_injective {X Y : SoftGrpCat.{u}} (u : X ⟶ Y)
    (hf : Function.Injective u.hom) (hp : Function.Injective u.paramMap) :
    CategoryTheory.Mono u := by
  refine ⟨fun {Z} v₁ v₂ h ↦ hom_ext ?_ ?_⟩
  · ext z
    exact hf (congrArg (fun w : Z ⟶ Y ↦ w.hom z) h)
  · funext c
    exact hp (congrArg (fun w : Z ⟶ Y ↦ w.paramMap c) h)

/-- Under the kernel-realization hypothesis `∃ x : X.Param, X.approx x = u.hom.ker`, a morphism
`u : X ⟶ Y` in `SoftGrpCat` is a monomorphism if and only if both `u.hom` and `u.paramMap` are
injective. -/
theorem mono_iff_injective_of_exists_ker {X Y : SoftGrpCat.{u}} (u : X ⟶ Y)
    (hx : ∃ x : X.Param, X.approx x = u.hom.ker) :
    CategoryTheory.Mono u ↔ Function.Injective u.hom ∧ Function.Injective u.paramMap :=
  ⟨fun _ ↦ injective_of_mono u hx, fun ⟨hf, hp⟩ ↦ mono_of_injective u hf hp⟩

/-- Explicit `CategoryTheory.SplitMono` data for `u : X ⟶ Y` in `SoftGrpCat` implies that both
`u.hom` and `u.paramMap` are injective. -/
theorem SplitMono.injective_hom_and_paramMap {X Y : SoftGrpCat.{u}} {u : X ⟶ Y}
    (h : CategoryTheory.SplitMono u) :
    Function.Injective u.hom ∧ Function.Injective u.paramMap :=
  ⟨Function.LeftInverse.injective (g := h.retraction.hom) fun g ↦
      congrArg (fun w : X ⟶ X ↦ w.hom g) h.id,
    Function.LeftInverse.injective (g := h.retraction.paramMap) fun a ↦
      congrArg (fun w : X ⟶ X ↦ w.paramMap a) h.id⟩

/-- If `u : X ⟶ Y` is a split monomorphism in `SoftGrpCat`, then both `u.hom` and `u.paramMap` are
injective. -/
theorem injective_of_splitMono {X Y : SoftGrpCat.{u}} (u : X ⟶ Y)
    [CategoryTheory.IsSplitMono u] :
    Function.Injective u.hom ∧ Function.Injective u.paramMap := by
  rcases ‹CategoryTheory.IsSplitMono u›.exists_splitMono with ⟨h⟩
  exact SplitMono.injective_hom_and_paramMap h

/-- If `GrpCat.ofHom u.hom` is an epimorphism in `GrpCat` and `u.paramMap` is surjective, then `u`
is an epimorphism in `SoftGrpCat`. -/
theorem epi_of_epi_hom_and_surjective_paramMap {X Y : SoftGrpCat.{u}} (u : X ⟶ Y)
    [CategoryTheory.Epi (GrpCat.ofHom u.hom)] (hp : Function.Surjective u.paramMap) :
    CategoryTheory.Epi u := by
  refine ⟨fun {Z} v₁ v₂ h ↦ hom_ext ?_ ?_⟩
  · have hgrp : GrpCat.ofHom u.hom ≫ GrpCat.ofHom v₁.hom =
        GrpCat.ofHom u.hom ≫ GrpCat.ofHom v₂.hom :=
      congrArg GrpCat.ofHom (congrArg SoftGroup.SoftGroupHom.hom h)
    exact GrpCat.ofHom_injective ((cancel_epi (GrpCat.ofHom u.hom)).mp hgrp)
  · funext b
    obtain ⟨a, rfl⟩ := hp b
    exact congrArg (fun w : X ⟶ Z ↦ w.paramMap a) h

/-- If both `u.hom` and `u.paramMap` are surjective, then `u` is an epimorphism in `SoftGrpCat`. -/
theorem epi_of_surjective {X Y : SoftGrpCat.{u}} (u : X ⟶ Y)
    (hf : Function.Surjective u.hom) (hp : Function.Surjective u.paramMap) :
    CategoryTheory.Epi u := by
  have : CategoryTheory.Epi (GrpCat.ofHom u.hom) := by
    refine ⟨fun g₁ g₂ hg ↦ GrpCat.ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ConcreteCategory.congr_hom hg x
  exact epi_of_epi_hom_and_surjective_paramMap u hp

end Papers.arxiv_2307_16493
