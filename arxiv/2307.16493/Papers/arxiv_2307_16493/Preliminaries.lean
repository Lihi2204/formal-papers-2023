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

public import PaperLib.AlgebraicTopology.Homotopy.SoftGrpCat.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Soft Sets, Soft Groups, Morphisms, and Soft Products

This module formalizes the preliminary definitions and foundational theorems on soft sets, soft
groups, soft group homomorphisms, soft group isomorphisms, and binary and finite soft products
from Section 2 of Nazmiye Alemdar and Hasan Arslan, *A Note on the Soft Group Category*
(`arXiv:2307.16493v1`), proved under standard Lean axioms. The general textbook definitions and
foundational properties are imported from `PaperLib.AlgebraicTopology.Homotopy.SoftGrpCat.Basic`
and re-exported in `namespace Papers.arxiv_2307_16493`, together with the paper's benchmark
constructions over `Multiplicative (ZMod 2)`.

## Main declarations

* `Papers.arxiv_2307_16493.SoftSet`: a soft set `(F, A)` over a universe `U` with parameter
  subset `A ⊆ E` and set-valued approximation map `F : A → Set U`.
* `Papers.arxiv_2307_16493.SoftSet.IsSoftSubset` and `SoftSet.instPartialOrder`: the soft subset
  relation `(F, A) ⊑ (G, B)` and its partial order structure.
* `Papers.arxiv_2307_16493.SoftSet.IsSoftGroup`: predicate that every approximation `F(a)` of a
  soft set over a group `G` is a subgroup of `G`.
* `Papers.arxiv_2307_16493.SoftGrpCat`: bundled soft groups `(F, A)_G`, equipped with conversions
  to and from `SoftSet` (`SoftGrpCat.toSoftSet`, `SoftGrpCat.restrictSoftSet`,
  `SoftGrpCat.restrict`, `SoftSet.toSoftGrpCat`).
* `Papers.arxiv_2307_16493.IsTrivialSoftGroup` and
  `Papers.arxiv_2307_16493.IsCompletelySoftGroup`: trivial (`F(x) = {1}`) and completely soft
  (`F(x) = G`) groups.
* `Papers.arxiv_2307_16493.IsSoftGroupHom` and `Papers.arxiv_2307_16493.SoftGroupHom`:
  unbundled power-set diagram predicate and bundled morphisms `(f, p) : (F, A)_G → (H, B)_K`,
  together with identity and composition (`IsSoftGroupHom.comp`, `SoftGroupHom.comp`).
* `Papers.arxiv_2307_16493.SoftGroupHom.IsSoftGroupIso`,
  `Papers.arxiv_2307_16493.SoftGroupHom.invOfIso`, and
  `Papers.arxiv_2307_16493.AreSoftGroupIso`: soft group isomorphisms, explicit inverses, and the
  isomorphism equivalence relation.
* `Papers.arxiv_2307_16493.softProd` and `Papers.arxiv_2307_16493.finSoftProd`: binary and
  finite `n`-fold soft products of soft groups, plus benchmark non-equivalence checks over
  `Multiplicative (ZMod 2)`.

## Source correspondence

* Section 2, Definition 2.1 (`main.tex` lines 95–97): `SoftSet`.
* Section 2, Definition 2.2 (`main.tex` lines 99–105): `SoftSet.IsSoftSubset`,
  `SoftSet.instPartialOrder`.
* Section 2, Definition 2.3 (`main.tex` lines 108–112): `SoftSet.IsSoftGroup`, `SoftGrpCat`,
  `SoftGrpCat.toSoftSet`, `SoftSet.toSoftGrpCat`.
* Section 2, Definition 2.4 (`main.tex` lines 114–116): `IsTrivialSoftGroup`.
* Section 2, Definition 2.5 (`main.tex` lines 118–120): `IsCompletelySoftGroup`.
* Section 2, Definition 2.6 and Diagram (1) `\label{sgh}` (`main.tex` lines 122–141):
  `IsSoftGroupHom`, `isSoftGroupHom_iff_map`, `SoftGroupHom`, `SoftGroupHom.image_approxSet_comp`.
* Section 2, Definition 2.7 (`main.tex` lines 144–147): `SoftGroupHom.IsSoftGroupIso`,
  `SoftGroupHom.invOfIso`, `AreSoftGroupIso`.
* Section 2, Theorem 2.8 `\label{composition}` (`main.tex` lines 149–151): `IsSoftGroupHom.comp`,
  `SoftGroupHom.comp`.
* Section 2, Definition 2.9 (`main.tex` lines 153–158): `softProd`.
* Section 2, Definition 2.10 `\label{gproduct}` (`main.tex` lines 161–166): `finSoftProd`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2307_16493

universe u v

/-! ### Soft sets and soft subsets -/

/-- A soft set `(F, A)` over a universal type `U` relative to a parameter universe `E`, consisting
of a parameter subset `paramSet : Set E` and an approximation map `approx : paramSet → Set U`. -/
abbrev SoftSet (U : Type u) (E : Type v) := SoftGroup.SoftSet U E

namespace SoftSet

/-- Extensionality for soft sets given equality of parameter subsets and pointwise equality of
approximations along that subset equality. -/
theorem ext_of_paramSet_eq {U : Type u} {E : Type v} {S₁ S₂ : SoftSet U E}
    (hP : S₁.paramSet = S₂.paramSet)
    (hA : ∀ a : S₁.paramSet, S₁.approx a = S₂.approx ⟨a.1, hP ▸ a.2⟩) : S₁ = S₂ :=
  SoftGroup.SoftSet.ext_of_paramSet_eq hP hA

/-- A soft set `S₁ = (F, A)` is a soft subset of `S₂ = (G, B)` over the same universe `U` if
`A ⊆ B` and `F(a) = G(a)` for every `a ∈ A`. -/
abbrev IsSoftSubset {U : Type u} {E : Type v} (S₁ S₂ : SoftSet U E) : Prop :=
  SoftGroup.SoftSet.IsSoftSubset S₁ S₂

/-- Definitional unfolding of `SoftSet.IsSoftSubset`. -/
theorem isSoftSubset_def {U : Type u} {E : Type v} (S₁ S₂ : SoftSet U E) :
    S₁.IsSoftSubset S₂ =
      (∃ h : S₁.paramSet ⊆ S₂.paramSet,
        ∀ a : S₁.paramSet, S₁.approx a = S₂.approx ⟨a.1, h a.2⟩) :=
  SoftGroup.SoftSet.isSoftSubset_def S₁ S₂

/-- Characterization of `SoftSet.IsSoftSubset` in terms of parameter inclusion and pointwise
agreement of approximations. -/
theorem isSoftSubset_iff {U : Type u} {E : Type v} (S₁ S₂ : SoftSet U E) :
    S₁.IsSoftSubset S₂ ↔
      ∃ h : S₁.paramSet ⊆ S₂.paramSet,
        ∀ a : S₁.paramSet, S₁.approx a = S₂.approx ⟨a.1, h a.2⟩ :=
  SoftGroup.SoftSet.isSoftSubset_iff S₁ S₂

/-- Reflexivity of the soft subset relation. -/
theorem IsSoftSubset.refl {U : Type u} {E : Type v} (S : SoftSet U E) : S.IsSoftSubset S :=
  SoftGroup.SoftSet.IsSoftSubset.refl S

/-- Transitivity of the soft subset relation. -/
theorem IsSoftSubset.trans {U : Type u} {E : Type v} {S₁ S₂ S₃ : SoftSet U E}
    (h₁₂ : S₁.IsSoftSubset S₂) (h₂₃ : S₂.IsSoftSubset S₃) : S₁.IsSoftSubset S₃ :=
  SoftGroup.SoftSet.IsSoftSubset.trans h₁₂ h₂₃

/-- Antisymmetry of the soft subset relation. -/
theorem IsSoftSubset.antisymm {U : Type u} {E : Type v} {S₁ S₂ : SoftSet U E}
    (h₁₂ : S₁.IsSoftSubset S₂) (h₂₁ : S₂.IsSoftSubset S₁) : S₁ = S₂ :=
  SoftGroup.SoftSet.IsSoftSubset.antisymm h₁₂ h₂₁

/-- Partial order on `SoftSet U E` induced by the soft subset relation `IsSoftSubset`. -/
abbrev instPartialOrder {U : Type u} {E : Type v} : PartialOrder (SoftSet U E) :=
  SoftGroup.SoftSet.instPartialOrder

/-- Order relation on `SoftSet U E` agrees with `SoftSet.IsSoftSubset`. -/
theorem le_iff_isSoftSubset {U : Type u} {E : Type v} (S₁ S₂ : SoftSet U E) :
    (S₁ ≤ S₂) ↔ S₁.IsSoftSubset S₂ :=
  SoftGroup.SoftSet.le_iff_isSoftSubset S₁ S₂

/-! ### Soft groups over a group `G` and bundled soft group objects -/

/-- A soft set `(F, A)` over a group `G` is a soft group over `G` if `F(a)` is the carrier of a
subgroup of `G` for every parameter `a ∈ A`. -/
abbrev IsSoftGroup {G : Type u} [Group G] {E : Type v} (S : SoftSet G E) : Prop :=
  SoftGroup.SoftSet.IsSoftGroup S

/-- Definitional unfolding of `SoftSet.IsSoftGroup`. -/
theorem isSoftGroup_def {G : Type u} [Group G] {E : Type v} (S : SoftSet G E) :
    S.IsSoftGroup = (∀ a : S.paramSet, ∃ H : Subgroup G, (H : Set G) = S.approx a) :=
  SoftGroup.SoftSet.isSoftGroup_def S

/-- Pointwise subgroup characterization of `SoftSet.IsSoftGroup`. -/
theorem isSoftGroup_iff {G : Type u} [Group G] {E : Type v} (S : SoftSet G E) :
    S.IsSoftGroup ↔ ∀ a : S.paramSet, ∃ H : Subgroup G, (H : Set G) = S.approx a :=
  SoftGroup.SoftSet.isSoftGroup_iff S

end SoftSet

/-- A bundled soft group `(F, A)_G`, consisting of a group `Grp`, a parameter type `Param`, and a
subgroup-valued approximation map `approx : Param → Subgroup Grp`. -/
abbrev SoftGrpCat : Type (u + 1) := SoftGroup.SoftGrpCat.{u}

namespace SoftGrpCat

/-- Constructor helper building `(F, A)_G` from an explicit group `G`, parameter type `A`, and
subgroup family `F : A → Subgroup G`. -/
abbrev mkOf (G : Type u) [Group G] (A : Type u) (F : A → Subgroup G) : SoftGrpCat.{u} :=
  SoftGroup.SoftGrpCat.mkOf G A F

/-- Underlying group of `SoftGrpCat.mkOf G A F`. -/
theorem mkOf_grp (G : Type u) [Group G] (A : Type u) (F : A → Subgroup G) :
    (mkOf G A F).Grp = G :=
  SoftGroup.SoftGrpCat.mkOf_grp G A F

/-- Parameter type of `SoftGrpCat.mkOf G A F`. -/
theorem mkOf_param (G : Type u) [Group G] (A : Type u) (F : A → Subgroup G) :
    (mkOf G A F).Param = A :=
  SoftGroup.SoftGrpCat.mkOf_param G A F

/-- Subgroup approximation of `SoftGrpCat.mkOf G A F` at a parameter `a`. -/
theorem mkOf_approx (G : Type u) [Group G] (A : Type u) (F : A → Subgroup G) (a : A) :
    (mkOf G A F).approx a = F a :=
  SoftGroup.SoftGrpCat.mkOf_approx G A F a

/-- The underlying set-valued approximation map `A → Set G` of a bundled soft group `(F, A)_G`. -/
abbrev approxSet (X : SoftGrpCat.{u}) (a : X.Param) : Set X.Grp :=
  SoftGroup.SoftGrpCat.approxSet X a

/-- Definitional unfolding of `SoftGrpCat.approxSet` as a function `X.Param → Set X.Grp`. -/
theorem approxSet_def (X : SoftGrpCat.{u}) :
    X.approxSet = fun a ↦ (X.approx a : Set X.Grp) :=
  SoftGroup.SoftGrpCat.approxSet_def X

/-- Evaluation of `SoftGrpCat.approxSet` as the carrier set of `X.approx a`. -/
theorem approxSet_apply (X : SoftGrpCat.{u}) (a : X.Param) :
    X.approxSet a = (X.approx a : Set X.Grp) :=
  SoftGroup.SoftGrpCat.approxSet_apply X a

/-- Membership in `X.approxSet a` agrees with membership in the subgroup `X.approx a`. -/
theorem mem_approxSet_iff {X : SoftGrpCat.{u}} {a : X.Param} {g : X.Grp} :
    g ∈ X.approxSet a ↔ g ∈ X.approx a :=
  SoftGroup.SoftGrpCat.mem_approxSet_iff

/-- View a bundled soft group `(F, A)_G` as a `SoftSet` over `X.Grp` with full parameter set
`Set.univ ⊆ X.Param`. -/
abbrev toSoftSet (X : SoftGrpCat.{u}) : SoftSet X.Grp X.Param :=
  SoftGroup.SoftGrpCat.toSoftSet X

/-- Parameter subset of `X.toSoftSet`. -/
theorem toSoftSet_paramSet (X : SoftGrpCat.{u}) : X.toSoftSet.paramSet = Set.univ :=
  SoftGroup.SoftGrpCat.toSoftSet_paramSet X

/-- Approximation map of `X.toSoftSet`. -/
theorem toSoftSet_approx (X : SoftGrpCat.{u}) (a : X.toSoftSet.paramSet) :
    X.toSoftSet.approx a = (X.approx a.1 : Set X.Grp) :=
  SoftGroup.SoftGrpCat.toSoftSet_approx X a

/-- Every bundled soft group `(F, A)_G` yields a soft group in the unbundled `SoftSet` sense. -/
theorem isSoftGroup_toSoftSet (X : SoftGrpCat.{u}) : X.toSoftSet.IsSoftGroup :=
  SoftGroup.SoftGrpCat.isSoftGroup_toSoftSet X

/-- Restrict a bundled soft group `(F, A)_G` to a parameter subset `A' ⊆ A` as a `SoftSet` over
`X.Grp` with parameter universe `X.Param`. -/
abbrev restrictSoftSet (X : SoftGrpCat.{u}) (A' : Set X.Param) : SoftSet X.Grp X.Param :=
  SoftGroup.SoftGrpCat.restrictSoftSet X A'

/-- Parameter subset of `X.restrictSoftSet A'`. -/
theorem restrictSoftSet_paramSet (X : SoftGrpCat.{u}) (A' : Set X.Param) :
    (X.restrictSoftSet A').paramSet = A' :=
  SoftGroup.SoftGrpCat.restrictSoftSet_paramSet X A'

/-- Approximation map of `X.restrictSoftSet A'`. -/
theorem restrictSoftSet_approx (X : SoftGrpCat.{u}) (A' : Set X.Param)
    (a : (X.restrictSoftSet A').paramSet) :
    (X.restrictSoftSet A').approx a = (X.approx a.1 : Set X.Grp) :=
  SoftGroup.SoftGrpCat.restrictSoftSet_approx X A' a

/-- Restricting `(F, A)_G` to any parameter subset `A' ⊆ A` yields a soft group over `X.Grp`. -/
theorem isSoftGroup_restrictSoftSet (X : SoftGrpCat.{u}) (A' : Set X.Param) :
    (X.restrictSoftSet A').IsSoftGroup :=
  SoftGroup.SoftGrpCat.isSoftGroup_restrictSoftSet X A'

/-- Any parameter restriction `(F|_{A'}, A')` of `(F, A)_G` is a soft subset of `(F, A)_G`. -/
theorem restrictSoftSet_le_toSoftSet (X : SoftGrpCat.{u}) (A' : Set X.Param) :
    X.restrictSoftSet A' ≤ X.toSoftSet :=
  SoftGroup.SoftGrpCat.restrictSoftSet_le_toSoftSet X A'

/-- Restrict a bundled soft group `(F, A)_G` to a parameter subset `A' ⊆ A` as an object of
`SoftGrpCat`. -/
abbrev restrict (X : SoftGrpCat.{u}) (A' : Set X.Param) : SoftGrpCat.{u} :=
  SoftGroup.SoftGrpCat.restrict X A'

/-- Underlying group of `X.restrict A'`. -/
theorem restrict_grp (X : SoftGrpCat.{u}) (A' : Set X.Param) : (X.restrict A').Grp = X.Grp :=
  SoftGroup.SoftGrpCat.restrict_grp X A'

/-- Parameter type of `X.restrict A'`. -/
theorem restrict_param (X : SoftGrpCat.{u}) (A' : Set X.Param) :
    (X.restrict A').Param = ↥A' :=
  SoftGroup.SoftGrpCat.restrict_param X A'

/-- Subgroup approximation of `X.restrict A'` at `a : A'`. -/
theorem restrict_approx (X : SoftGrpCat.{u}) (A' : Set X.Param) (a : A') :
    (X.restrict A').approx a = X.approx a.1 :=
  SoftGroup.SoftGrpCat.restrict_approx X A' a

end SoftGrpCat

/-- Turn an unbundled soft set `S` over `G` satisfying `S.IsSoftGroup` into a bundled object of
`SoftGrpCat`, recovering each subgroup `F(a) ≤ G` canonically from its carrier set `S.approx a`. -/
abbrev SoftSet.toSoftGrpCat {G E : Type u} [Group G] (S : SoftSet G E) (hS : S.IsSoftGroup) :
    SoftGrpCat.{u} :=
  SoftGroup.SoftSet.toSoftGrpCat S hS

/-- Underlying group of `S.toSoftGrpCat hS`. -/
theorem SoftSet.toSoftGrpCat_grp {G E : Type u} [Group G] (S : SoftSet G E) (hS : S.IsSoftGroup) :
    (S.toSoftGrpCat hS).Grp = G :=
  SoftGroup.SoftSet.toSoftGrpCat_grp S hS

/-- Parameter type of `S.toSoftGrpCat hS`. -/
theorem SoftSet.toSoftGrpCat_param {G E : Type u} [Group G] (S : SoftSet G E)
    (hS : S.IsSoftGroup) : (S.toSoftGrpCat hS).Param = ↥S.paramSet :=
  SoftGroup.SoftSet.toSoftGrpCat_param S hS

/-- The carrier set of `(S.toSoftGrpCat hS).approx a` coincides with `S.approx a`. -/
theorem SoftSet.coe_toSoftGrpCat_approx {G E : Type u} [Group G] (S : SoftSet G E)
    (hS : S.IsSoftGroup) (a : S.paramSet) :
    SetLike.coe ((S.toSoftGrpCat hS).approx a) = S.approx a :=
  SoftGroup.SoftSet.coe_toSoftGrpCat_approx S hS a

/-- Uniqueness of the subgroup recovered by `SoftSet.toSoftGrpCat` from its carrier set. -/
theorem SoftSet.toSoftGrpCat_approx_eq {G E : Type u} [Group G] (S : SoftSet G E)
    (hS : S.IsSoftGroup) (a : S.paramSet) {H : Subgroup G} (hH : (H : Set G) = S.approx a) :
    (S.toSoftGrpCat hS).approx a = H :=
  SoftGroup.SoftSet.toSoftGrpCat_approx_eq S hS a hH

/-! ### Trivial and completely soft groups -/

/-- A soft group `(F, A)_G` is trivial (or an identity soft group) if `F(x) = ⊥` (`{1}`) for all
`x ∈ A`. -/
abbrev IsTrivialSoftGroup (X : SoftGrpCat.{u}) : Prop :=
  SoftGroup.IsTrivialSoftGroup X

/-- Definitional unfolding of `IsTrivialSoftGroup`. -/
theorem isTrivialSoftGroup_def (X : SoftGrpCat.{u}) :
    IsTrivialSoftGroup X = (∀ x : X.Param, X.approx x = ⊥) :=
  SoftGroup.isTrivialSoftGroup_def X

/-- Subgroup-level characterization of `IsTrivialSoftGroup`. -/
theorem isTrivialSoftGroup_iff (X : SoftGrpCat.{u}) :
    IsTrivialSoftGroup X ↔ ∀ x : X.Param, X.approx x = ⊥ :=
  SoftGroup.isTrivialSoftGroup_iff X

/-- Set-level characterization of `IsTrivialSoftGroup`: every approximation set equals `{1}`. -/
theorem isTrivialSoftGroup_iff_approxSet (X : SoftGrpCat.{u}) :
    IsTrivialSoftGroup X ↔ ∀ x : X.Param, X.approxSet x = {1} :=
  SoftGroup.isTrivialSoftGroup_iff_approxSet X

/-- A soft group `(F, A)_G` is a completely soft group if `F(x) = ⊤` (`G`) for all `x ∈ A`. -/
abbrev IsCompletelySoftGroup (X : SoftGrpCat.{u}) : Prop :=
  SoftGroup.IsCompletelySoftGroup X

/-- Definitional unfolding of `IsCompletelySoftGroup`. -/
theorem isCompletelySoftGroup_def (X : SoftGrpCat.{u}) :
    IsCompletelySoftGroup X = (∀ x : X.Param, X.approx x = ⊤) :=
  SoftGroup.isCompletelySoftGroup_def X

/-- Subgroup-level characterization of `IsCompletelySoftGroup`. -/
theorem isCompletelySoftGroup_iff (X : SoftGrpCat.{u}) :
    IsCompletelySoftGroup X ↔ ∀ x : X.Param, X.approx x = ⊤ :=
  SoftGroup.isCompletelySoftGroup_iff X

/-- Set-level characterization of `IsCompletelySoftGroup`: every approximation set equals
`Set.univ`. -/
theorem isCompletelySoftGroup_iff_approxSet (X : SoftGrpCat.{u}) :
    IsCompletelySoftGroup X ↔ ∀ x : X.Param, X.approxSet x = Set.univ :=
  SoftGroup.isCompletelySoftGroup_iff_approxSet X

/-! ### Soft group homomorphisms, isomorphisms, and composition -/

/-- A pair `(f, p)` consisting of a group homomorphism `f : X.Grp →* Y.Grp` and a parameter map
`p : X.Param → Y.Param` is a soft group homomorphism from `X = (F, A)_G` to `Y = (H, B)_K` if the
power-set diagram `(Set.image f) ∘ F = H ∘ p` commutes. -/
abbrev IsSoftGroupHom {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp) (p : X.Param → Y.Param) : Prop :=
  SoftGroup.IsSoftGroupHom f p

/-- Definitional unfolding of `IsSoftGroupHom`. -/
theorem isSoftGroupHom_def {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp) (p : X.Param → Y.Param) :
    IsSoftGroupHom f p = ((Set.image f) ∘ X.approxSet = Y.approxSet ∘ p) :=
  SoftGroup.isSoftGroupHom_def f p

/-- Commutativity of the power-set diagram `(Set.image f) ∘ F = H ∘ p` is equivalent to pointwise
equality `(F a).map f = H (p a)` of subgroups for every parameter `a`. -/
theorem isSoftGroupHom_iff_map {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp)
    (p : X.Param → Y.Param) :
    IsSoftGroupHom f p ↔ ∀ a : X.Param, (X.approx a).map f = Y.approx (p a) :=
  SoftGroup.isSoftGroupHom_iff_map f p

/-- The composition `(g.comp f, q ∘ p)` of two soft group homomorphisms `(f, p)` and `(g, q)` is a
soft group homomorphism. -/
theorem IsSoftGroupHom.comp {X Y Z : SoftGrpCat.{u}}
    {f : X.Grp →* Y.Grp} {p : X.Param → Y.Param}
    {g : Y.Grp →* Z.Grp} {q : Y.Param → Z.Param}
    (hg : IsSoftGroupHom g q) (hf : IsSoftGroupHom f p) :
    IsSoftGroupHom (g.comp f) (q ∘ p) :=
  SoftGroup.IsSoftGroupHom.comp hg hf

/-- A bundled soft group homomorphism `(f, p) : X → Y` between soft groups `X = (F, A)_G` and
`Y = (H, B)_K`. -/
abbrev SoftGroupHom (X Y : SoftGrpCat.{u}) := SoftGroup.SoftGroupHom X Y

namespace SoftGroupHom

/-- Extensionality for bundled soft group homomorphisms. -/
theorem ext {X Y : SoftGrpCat.{u}} {u v : SoftGroupHom X Y}
    (hhom : u.hom = v.hom) (hparam : u.paramMap = v.paramMap) : u = v :=
  SoftGroup.SoftGroupHom.ext hhom hparam

/-- Pointwise subgroup compatibility of a bundled `SoftGroupHom`. -/
theorem map_approx_apply {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (a : X.Param) :
    (X.approx a).map u.hom = Y.approx (u.paramMap a) :=
  SoftGroup.SoftGroupHom.map_approx_apply u a

/-- Every bundled `SoftGroupHom` satisfies the power-set diagram predicate `IsSoftGroupHom`. -/
theorem isSoftGroupHom {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) :
    IsSoftGroupHom u.hom u.paramMap :=
  SoftGroup.SoftGroupHom.isSoftGroupHom u

/-- Power-set commutative diagram `(Set.image u.hom) ∘ X.approxSet = Y.approxSet ∘ u.paramMap` for
a bundled soft group homomorphism `u`. -/
theorem image_approxSet_comp {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) :
    (Set.image u.hom) ∘ X.approxSet = Y.approxSet ∘ u.paramMap :=
  SoftGroup.SoftGroupHom.image_approxSet_comp u

/-- Bundle an unbundled pair `(f, p)` satisfying `IsSoftGroupHom f p` into a `SoftGroupHom`. -/
abbrev ofIsSoftGroupHom {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp) (p : X.Param → Y.Param)
    (h : IsSoftGroupHom f p) : SoftGroupHom X Y :=
  SoftGroup.SoftGroupHom.ofIsSoftGroupHom f p h

/-- Underlying group homomorphism of `ofIsSoftGroupHom f p h`. -/
theorem ofIsSoftGroupHom_hom {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp) (p : X.Param → Y.Param)
    (h : IsSoftGroupHom f p) : (ofIsSoftGroupHom f p h).hom = f :=
  SoftGroup.SoftGroupHom.ofIsSoftGroupHom_hom f p h

/-- Underlying parameter map of `ofIsSoftGroupHom f p h`. -/
theorem ofIsSoftGroupHom_paramMap {X Y : SoftGrpCat.{u}} (f : X.Grp →* Y.Grp)
    (p : X.Param → Y.Param) (h : IsSoftGroupHom f p) :
    (ofIsSoftGroupHom f p h).paramMap = p :=
  SoftGroup.SoftGroupHom.ofIsSoftGroupHom_paramMap f p h

/-- Identity soft group homomorphism `(1_G, 1_A)` on a soft group `X = (F, A)_G`. -/
abbrev id (X : SoftGrpCat.{u}) : SoftGroupHom X X :=
  SoftGroup.SoftGroupHom.id X

/-- Underlying group homomorphism of `SoftGroupHom.id X`. -/
theorem id_hom (X : SoftGrpCat.{u}) : (id X).hom = MonoidHom.id X.Grp :=
  SoftGroup.SoftGroupHom.id_hom X

/-- Underlying parameter map of `SoftGroupHom.id X`. -/
theorem id_paramMap (X : SoftGrpCat.{u}) : (id X).paramMap = _root_.id :=
  SoftGroup.SoftGroupHom.id_paramMap X

/-- Composition `v.comp u : X → Z` of two bundled soft group homomorphisms `u : X → Y` and
`v : Y → Z`. -/
abbrev comp {X Y Z : SoftGrpCat.{u}} (v : SoftGroupHom Y Z) (u : SoftGroupHom X Y) :
    SoftGroupHom X Z :=
  SoftGroup.SoftGroupHom.comp v u

/-- Underlying group homomorphism of `v.comp u`. -/
theorem comp_hom {X Y Z : SoftGrpCat.{u}} (v : SoftGroupHom Y Z) (u : SoftGroupHom X Y) :
    (v.comp u).hom = v.hom.comp u.hom :=
  SoftGroup.SoftGroupHom.comp_hom v u

/-- Underlying parameter map of `v.comp u`. -/
theorem comp_paramMap {X Y Z : SoftGrpCat.{u}} (v : SoftGroupHom Y Z) (u : SoftGroupHom X Y) :
    (v.comp u).paramMap = v.paramMap ∘ u.paramMap :=
  SoftGroup.SoftGroupHom.comp_paramMap v u

/-- Associativity of composition of soft group homomorphisms. -/
theorem comp_assoc {W X Y Z : SoftGrpCat.{u}} (w : SoftGroupHom Y Z) (v : SoftGroupHom X Y)
    (u : SoftGroupHom W X) : (w.comp v).comp u = w.comp (v.comp u) :=
  SoftGroup.SoftGroupHom.comp_assoc w v u

/-- Left identity law for `SoftGroupHom.comp`. -/
theorem id_comp {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : (id Y).comp u = u :=
  SoftGroup.SoftGroupHom.id_comp u

/-- Right identity law for `SoftGroupHom.comp`. -/
theorem comp_id {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : u.comp (id X) = u :=
  SoftGroup.SoftGroupHom.comp_id u

/-- A soft group homomorphism `u = (f, p)` is a soft group isomorphism if `f` is a bijective group
homomorphism (hence a group isomorphism) and `p` is a bijection. -/
abbrev IsSoftGroupIso {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) : Prop :=
  SoftGroup.SoftGroupHom.IsSoftGroupIso u

/-- Definitional unfolding of `SoftGroupHom.IsSoftGroupIso`. -/
theorem isSoftGroupIso_def {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) :
    u.IsSoftGroupIso = (Function.Bijective u.hom ∧ Function.Bijective u.paramMap) :=
  SoftGroup.SoftGroupHom.isSoftGroupIso_def u

/-- Characterization of `SoftGroupHom.IsSoftGroupIso` via bijectivity of both components. -/
theorem isSoftGroupIso_iff {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) :
    u.IsSoftGroupIso ↔ Function.Bijective u.hom ∧ Function.Bijective u.paramMap :=
  SoftGroup.SoftGroupHom.isSoftGroupIso_iff u

/-- The identity soft group homomorphism is a soft group isomorphism. -/
theorem IsSoftGroupIso.id (X : SoftGrpCat.{u}) : (id X).IsSoftGroupIso :=
  SoftGroup.SoftGroupHom.IsSoftGroupIso.id X

/-- Soft group isomorphisms are closed under composition. -/
theorem IsSoftGroupIso.comp {X Y Z : SoftGrpCat.{u}} {v : SoftGroupHom Y Z} {u : SoftGroupHom X Y}
    (hv : v.IsSoftGroupIso) (hu : u.IsSoftGroupIso) : (v.comp u).IsSoftGroupIso :=
  SoftGroup.SoftGroupHom.IsSoftGroupIso.comp hv hu

/-- Explicit inverse soft group homomorphism `u⁻¹ : Y → X` of a soft group isomorphism
`u : X → Y`. -/
noncomputable abbrev invOfIso {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y)
    (hu : u.IsSoftGroupIso) : SoftGroupHom Y X :=
  SoftGroup.SoftGroupHom.invOfIso u hu

/-- Left inverse cancellation `(u.invOfIso hu).hom (u.hom g) = g` on underlying group elements. -/
theorem invOfIso_hom_apply {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (hu : u.IsSoftGroupIso)
    (g : X.Grp) : (u.invOfIso hu).hom (u.hom g) = g :=
  SoftGroup.SoftGroupHom.invOfIso_hom_apply u hu g

/-- Right inverse cancellation `u.hom ((u.invOfIso hu).hom k) = k` on underlying group elements. -/
theorem hom_invOfIso_apply {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (hu : u.IsSoftGroupIso)
    (k : Y.Grp) : u.hom ((u.invOfIso hu).hom k) = k :=
  SoftGroup.SoftGroupHom.hom_invOfIso_apply u hu k

/-- Left inverse cancellation `(u.invOfIso hu).paramMap (u.paramMap a) = a` on parameters. -/
theorem invOfIso_paramMap_apply {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y)
    (hu : u.IsSoftGroupIso) (a : X.Param) : (u.invOfIso hu).paramMap (u.paramMap a) = a :=
  SoftGroup.SoftGroupHom.invOfIso_paramMap_apply u hu a

/-- Right inverse cancellation `u.paramMap ((u.invOfIso hu).paramMap b) = b` on parameters. -/
theorem paramMap_invOfIso_apply {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y)
    (hu : u.IsSoftGroupIso) (b : Y.Param) : u.paramMap ((u.invOfIso hu).paramMap b) = b :=
  SoftGroup.SoftGroupHom.paramMap_invOfIso_apply u hu b

/-- Left inverse identity `(u.invOfIso hu).comp u = id X`. -/
theorem invOfIso_comp {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (hu : u.IsSoftGroupIso) :
    (u.invOfIso hu).comp u = id X :=
  SoftGroup.SoftGroupHom.invOfIso_comp u hu

/-- Right inverse identity `u.comp (u.invOfIso hu) = id Y`. -/
theorem comp_invOfIso {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y) (hu : u.IsSoftGroupIso) :
    u.comp (u.invOfIso hu) = id Y :=
  SoftGroup.SoftGroupHom.comp_invOfIso u hu

/-- The inverse `u.invOfIso hu` of a soft group isomorphism `u` is itself a soft group
isomorphism. -/
theorem isSoftGroupIso_invOfIso {X Y : SoftGrpCat.{u}} (u : SoftGroupHom X Y)
    (hu : u.IsSoftGroupIso) : (u.invOfIso hu).IsSoftGroupIso :=
  SoftGroup.SoftGroupHom.isSoftGroupIso_invOfIso u hu

end SoftGroupHom

/-- Two soft groups `X` and `Y` are isomorphic (`X ≅ Y`) if there exists a soft group isomorphism
between them. -/
abbrev AreSoftGroupIso (X Y : SoftGrpCat.{u}) : Prop :=
  SoftGroup.AreSoftGroupIso X Y

/-- Definitional unfolding of `AreSoftGroupIso`. -/
theorem areSoftGroupIso_def (X Y : SoftGrpCat.{u}) :
    AreSoftGroupIso X Y = (∃ u : SoftGroupHom X Y, u.IsSoftGroupIso) :=
  SoftGroup.areSoftGroupIso_def X Y

/-- Existential characterization of `AreSoftGroupIso`. -/
theorem areSoftGroupIso_iff (X Y : SoftGrpCat.{u}) :
    AreSoftGroupIso X Y ↔ ∃ u : SoftGroupHom X Y, u.IsSoftGroupIso :=
  SoftGroup.areSoftGroupIso_iff X Y

/-- Reflexivity of soft group isomorphism. -/
theorem AreSoftGroupIso.refl (X : SoftGrpCat.{u}) : AreSoftGroupIso X X :=
  SoftGroup.AreSoftGroupIso.refl X

/-- Symmetry of soft group isomorphism. -/
theorem AreSoftGroupIso.symm {X Y : SoftGrpCat.{u}} (h : AreSoftGroupIso X Y) :
    AreSoftGroupIso Y X :=
  SoftGroup.AreSoftGroupIso.symm h

/-- Transitivity of soft group isomorphism. -/
theorem AreSoftGroupIso.trans {X Y Z : SoftGrpCat.{u}} (h₁ : AreSoftGroupIso X Y)
    (h₂ : AreSoftGroupIso Y Z) : AreSoftGroupIso X Z :=
  SoftGroup.AreSoftGroupIso.trans h₁ h₂

/-- Soft group isomorphism preserves `IsTrivialSoftGroup`. -/
theorem AreSoftGroupIso.isTrivialSoftGroup_iff {X Y : SoftGrpCat.{u}} (h : AreSoftGroupIso X Y) :
    IsTrivialSoftGroup X ↔ IsTrivialSoftGroup Y :=
  SoftGroup.AreSoftGroupIso.isTrivialSoftGroup_iff h

/-- Soft group isomorphism preserves `IsCompletelySoftGroup`. -/
theorem AreSoftGroupIso.isCompletelySoftGroup_iff {X Y : SoftGrpCat.{u}}
    (h : AreSoftGroupIso X Y) : IsCompletelySoftGroup X ↔ IsCompletelySoftGroup Y :=
  SoftGroup.AreSoftGroupIso.isCompletelySoftGroup_iff h

/-! ### Binary and finite soft products -/

/-- Binary soft product `(F, A)_G ×̂ (H, B)_K = (U, A × B)_{G × K}` with `U(x, y) = F(x) × H(y)`. -/
abbrev softProd (X Y : SoftGrpCat.{u}) : SoftGrpCat.{u} :=
  SoftGroup.softProd X Y

/-- Underlying group of `softProd X Y`. -/
theorem softProd_grp (X Y : SoftGrpCat.{u}) : (softProd X Y).Grp = (X.Grp × Y.Grp) :=
  SoftGroup.softProd_grp X Y

/-- Parameter type of `softProd X Y`. -/
theorem softProd_param (X Y : SoftGrpCat.{u}) : (softProd X Y).Param = (X.Param × Y.Param) :=
  SoftGroup.softProd_param X Y

/-- Subgroup approximation of `softProd X Y` at `(x, y)`. -/
theorem softProd_approx (X Y : SoftGrpCat.{u}) (p : X.Param × Y.Param) :
    (softProd X Y).approx p = (X.approx p.1).prod (Y.approx p.2) :=
  SoftGroup.softProd_approx X Y p

/-- Set-level approximation of `softProd X Y` at `(x, y)` as the Cartesian product
`F(x) ×ˢ H(y)`. -/
theorem softProd_approxSet (X Y : SoftGrpCat.{u}) (x : X.Param) (y : Y.Param) :
    (softProd X Y).approxSet (x, y) = X.approxSet x ×ˢ Y.approxSet y :=
  SoftGroup.softProd_approxSet X Y x y

/-- Finite `n`-fold soft product `(F₁, A₁)_{G₁} ×̂ ⋯ ×̂ (Fₙ, Aₙ)_{Gₙ}` with underlying group
`∀ i : Fin n, (X i).Grp`, parameter type `∀ i : Fin n, (X i).Param`, and pointwise product
approximation `U(x) = ∏ᵢ Fᵢ(xᵢ)`. -/
abbrev finSoftProd {n : ℕ} (X : Fin n → SoftGrpCat.{u}) : SoftGrpCat.{u} :=
  SoftGroup.finSoftProd X

/-- Underlying group of `finSoftProd X`. -/
theorem finSoftProd_grp {n : ℕ} (X : Fin n → SoftGrpCat.{u}) :
    (finSoftProd X).Grp = (∀ i : Fin n, (X i).Grp) :=
  SoftGroup.finSoftProd_grp X

/-- Parameter type of `finSoftProd X`. -/
theorem finSoftProd_param {n : ℕ} (X : Fin n → SoftGrpCat.{u}) :
    (finSoftProd X).Param = (∀ i : Fin n, (X i).Param) :=
  SoftGroup.finSoftProd_param X

/-- Subgroup approximation of `finSoftProd X` at `x`. -/
theorem finSoftProd_approx {n : ℕ} (X : Fin n → SoftGrpCat.{u}) (x : ∀ i : Fin n, (X i).Param) :
    (finSoftProd X).approx x = Subgroup.pi Set.univ (fun i ↦ (X i).approx (x i)) :=
  SoftGroup.finSoftProd_approx X x

/-- Membership in `(finSoftProd X).approx x` is coordinatewise membership in `(X i).approx (x i)`.
-/
theorem mem_finSoftProd_approx_iff {n : ℕ} {X : Fin n → SoftGrpCat.{u}}
    {x : ∀ i : Fin n, (X i).Param} {g : ∀ i : Fin n, (X i).Grp} :
    g ∈ (finSoftProd X).approx x ↔ ∀ i : Fin n, g i ∈ (X i).approx (x i) :=
  SoftGroup.mem_finSoftProd_approx_iff

/-- Set-level approximation of `finSoftProd X` at `x` as `Set.univ.pi`. -/
theorem finSoftProd_approxSet {n : ℕ} (X : Fin n → SoftGrpCat.{u})
    (x : ∀ i : Fin n, (X i).Param) :
    (finSoftProd X).approxSet x = Set.univ.pi (fun i ↦ (X i).approxSet (x i)) :=
  SoftGroup.finSoftProd_approxSet X x

/-! ### Non-degenerate benchmark sanity checks on `Multiplicative (ZMod 2)` -/

/-- Over a nontrivial group with a nonempty parameter type, a trivial soft group is never a
completely soft group. -/
theorem not_isCompletelySoftGroup_of_isTrivialSoftGroup {X : SoftGrpCat.{u}} [Nontrivial X.Grp]
    [Nonempty X.Param] (h : IsTrivialSoftGroup X) : ¬ IsCompletelySoftGroup X :=
  SoftGroup.not_isCompletelySoftGroup_of_isTrivialSoftGroup h

/-- Over a nontrivial group with a nonempty parameter type, a completely soft group is never a
trivial soft group. -/
theorem not_isTrivialSoftGroup_of_isCompletelySoftGroup {X : SoftGrpCat.{u}} [Nontrivial X.Grp]
    [Nonempty X.Param] (h : IsCompletelySoftGroup X) : ¬ IsTrivialSoftGroup X :=
  SoftGroup.not_isTrivialSoftGroup_of_isCompletelySoftGroup h

/-- Benchmark trivial soft group over `Multiplicative (ZMod 2)` with singleton parameter type. -/
@[expose]
def zmod2TrivialSoftGrp : SoftGrpCat.{0} :=
  SoftGrpCat.mkOf (Multiplicative (ZMod 2)) PUnit (fun _ ↦ ⊥)

/-- Benchmark completely soft group over `Multiplicative (ZMod 2)` with singleton parameter type. -/
@[expose]
def zmod2CompleteSoftGrp : SoftGrpCat.{0} :=
  SoftGrpCat.mkOf (Multiplicative (ZMod 2)) PUnit (fun _ ↦ ⊤)

/-- `zmod2TrivialSoftGrp` is a trivial soft group. -/
theorem isTrivialSoftGroup_zmod2TrivialSoftGrp : IsTrivialSoftGroup zmod2TrivialSoftGrp :=
  (isTrivialSoftGroup_iff _).mpr fun _ ↦ rfl

/-- `zmod2CompleteSoftGrp` is a completely soft group. -/
theorem isCompletelySoftGroup_zmod2CompleteSoftGrp :
    IsCompletelySoftGroup zmod2CompleteSoftGrp :=
  (isCompletelySoftGroup_iff _).mpr fun _ ↦ rfl

/-- `zmod2TrivialSoftGrp` is not a completely soft group. -/
theorem not_isCompletelySoftGroup_zmod2TrivialSoftGrp :
    ¬ IsCompletelySoftGroup zmod2TrivialSoftGrp := by
  have : Nontrivial zmod2TrivialSoftGrp.Grp :=
    ⟨Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2),
      fun h ↦ by cases Multiplicative.ofAdd.injective h⟩
  have : Nonempty zmod2TrivialSoftGrp.Param := ⟨PUnit.unit⟩
  exact not_isCompletelySoftGroup_of_isTrivialSoftGroup isTrivialSoftGroup_zmod2TrivialSoftGrp

/-- `zmod2CompleteSoftGrp` is not a trivial soft group. -/
theorem not_isTrivialSoftGroup_zmod2CompleteSoftGrp :
    ¬ IsTrivialSoftGroup zmod2CompleteSoftGrp := by
  have : Nontrivial zmod2CompleteSoftGrp.Grp :=
    ⟨Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2),
      fun h ↦ by cases Multiplicative.ofAdd.injective h⟩
  have : Nonempty zmod2CompleteSoftGrp.Param := ⟨PUnit.unit⟩
  exact not_isTrivialSoftGroup_of_isCompletelySoftGroup isCompletelySoftGroup_zmod2CompleteSoftGrp

/-- The trivial and completely soft groups over `Multiplicative (ZMod 2)` with singleton parameter
type are not isomorphic as soft groups. -/
theorem not_areSoftGroupIso_zmod2Trivial_zmod2Complete :
    ¬ AreSoftGroupIso zmod2TrivialSoftGrp zmod2CompleteSoftGrp := by
  intro hIso
  exact not_isCompletelySoftGroup_zmod2TrivialSoftGrp
    (hIso.isCompletelySoftGroup_iff.mpr isCompletelySoftGroup_zmod2CompleteSoftGrp)

end Papers.arxiv_2307_16493
