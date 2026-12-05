module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarl G. Taxerås Flaten, "Formalising Yoneda
   Ext in Univalent Foundations", arXiv:2302.12678 (v1), https://arxiv.org/abs/2302.12678v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic
public import TauCeti.Data.ZMod.MulCastHom

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Group.ULift

/-!
# Short Exact Sequences of Abelian Groups

This file defines the type `AbSES B A` of short exact sequences `0 → A → M → B → 0` of abelian
groups (using the contravariant-first argument order `(B A : AddCommGrpCat.{u})`), equips it
with extensionality, bridges it to Mathlib's `CategoryTheory.ShortComplex`,
`TauCeti.ExactStructure.Extension`, and `AddGroupExtension`, defines the trivial extension
`AbSES.trivial` and splitting predicate `AbSES.Splits`, and constructs non-split benchmark
extensions (`intTwoSES`, `zmodFourSES`, and `zmodFourSESULift`).

## Main declarations

* `Papers.arxiv_2302_12678.AbSES`: short exact sequences `0 → A → middle → B → 0` in
  `AddCommGrpCat.{u}`.
* `Papers.arxiv_2302_12678.AbSES.ext`: extensionality for `AbSES` via equality of `middle`
  and heterogeneous equality of `inclusion` and `projection`.
* `Papers.arxiv_2302_12678.AbSES.toShortComplex`, `AbSES.shortExact`, `AbSES.ofShortExact`,
  `AbSES.equivShortExact`: correspondence with `CategoryTheory.ShortComplex.ShortExact` in
  `AddCommGrpCat`.
* `Papers.arxiv_2302_12678.AbSES.toExactExtension`, `AbSES.ofExactExtension`,
  `AbSES.equivExactExtension`: correspondence with
  `(TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension`.
* `Papers.arxiv_2302_12678.AbSES.toAddGroupExtension`, `AbSES.ofAddGroupExtension`,
  `AbSES.ofSurjective`: correspondence with `AddGroupExtension` and kernel extensions of
  surjective homomorphisms.
* `Papers.arxiv_2302_12678.AbSES.trivial`, `AbSES.Splits`, `AbSES.splits_iff_exists_retraction`,
  `AbSES.splits_iff_exists_iso_trivial`: the canonical split extension `A ⊞ B` and splitting
  characterizations.
* `Papers.arxiv_2302_12678.intTwoSES`, `Papers.arxiv_2302_12678.zmodFourSES`,
  `Papers.arxiv_2302_12678.zmodFourSESULift`: non-split benchmark extensions.

## Source correspondence

* `yext.tex` (`ssec:ses`, `list:abses`): `AbSES`, `AbSES.trivial`, and exactness equivalences.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12678

open CategoryTheory Limits

universe u v

/-- A short exact sequence `0 → A → middle → B → 0` of abelian groups in universe `u`.
Following the convention of Flaten's formalisation of Yoneda Ext, `B` (the quotient) comes
before `A` (the kernel) in the parameter order of `AbSES B A`. -/
structure AbSES (B A : AddCommGrpCat.{u}) : Type (u + 1) where
  /-- The middle abelian group `E` in `0 → A → E → B → 0`. -/
  middle : AddCommGrpCat.{u}
  /-- The monomorphism `A ⟶ middle`. -/
  inclusion : A ⟶ middle
  /-- The epimorphism `middle ⟶ B`. -/
  projection : middle ⟶ B
  /-- Injectivity of the inclusion homomorphism. -/
  inclusion_injective : Function.Injective inclusion
  /-- Surjectivity of the projection homomorphism. -/
  projection_surjective : Function.Surjective projection
  /-- Exactness at the middle term: the range of `inclusion` equals the kernel of
  `projection`. -/
  range_inclusion_eq_ker_projection : inclusion.hom.range = projection.hom.ker

namespace AbSES

section BasicAPI

variable {B A : AddCommGrpCat.{u}}

/-- Extensionality for `AbSES B A`: two short exact sequences are equal when their middle
groups agree and their `inclusion` and `projection` morphisms are heterogeneously equal. -/
@[ext]
theorem ext {E F : AbSES B A} (hm : E.middle = F.middle)
    (hi : HEq E.inclusion F.inclusion) (hp : HEq E.projection F.projection) : E = F := by
  cases E with
  | mk mE iE pE hiE hpE hexE =>
    cases F with
    | mk mF iF pF hiF hpF hexF =>
      dsimp at hm hi hp
      subst hm
      cases hi
      cases hp
      rfl

/-- Extensionality for `AbSES B A` phrased via `eqToHom` along an equality of middle
groups. -/
theorem ext_eqToHom {E F : AbSES B A} (hm : E.middle = F.middle)
    (hi : E.inclusion ≫ eqToHom hm = F.inclusion)
    (hp : eqToHom hm ≫ F.projection = E.projection) : E = F := by
  cases E
  cases F
  dsimp at hm
  subst hm
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hi hp
  subst hi
  subst hp
  rfl

/-- An element of `A` maps to zero under `E.inclusion` if and only if it is zero. -/
@[simp]
theorem inclusion_apply_eq_zero_iff (E : AbSES B A) (a : A) : E.inclusion a = 0 ↔ a = 0 :=
  ⟨fun h ↦ E.inclusion_injective (h.trans (map_zero E.inclusion.hom).symm),
   fun h ↦ h ▸ map_zero E.inclusion.hom⟩

/-- Two elements of `A` have the same image under `E.inclusion` if and only if they are
equal. -/
theorem inclusion_eq_iff (E : AbSES B A) (a₁ a₂ : A) :
    E.inclusion a₁ = E.inclusion a₂ ↔ a₁ = a₂ :=
  ⟨fun h ↦ E.inclusion_injective h, fun h ↦ h ▸ rfl⟩

/-- The projection kills every element in the image of the inclusion. -/
@[simp]
theorem projection_inclusion (E : AbSES B A) (a : A) :
    E.projection (E.inclusion a) = 0 := by
  have h : E.inclusion a ∈ E.inclusion.hom.range := ⟨a, rfl⟩
  rw [E.range_inclusion_eq_ker_projection] at h
  exact h

/-- The composite `E.inclusion ≫ E.projection` is the zero morphism. -/
@[simp]
theorem inclusion_comp_projection (E : AbSES B A) : E.inclusion ≫ E.projection = 0 := by
  ext a
  exact E.projection_inclusion a

/-- An element of `E.middle` lies in the range of `E.inclusion` if and only if its
projection to `B` vanishes. -/
theorem mem_range_inclusion_iff (E : AbSES B A) (x : E.middle) :
    x ∈ E.inclusion.hom.range ↔ E.projection x = 0 := by
  rw [E.range_inclusion_eq_ker_projection, AddMonoidHom.mem_ker]

/-- An element of `E.middle` has a preimage in `A` under `E.inclusion` if and only if its
projection to `B` vanishes. -/
theorem exists_inclusion_eq_iff (E : AbSES B A) (x : E.middle) :
    (∃ a : A, E.inclusion a = x) ↔ E.projection x = 0 :=
  E.mem_range_inclusion_iff x

/-- Every element in the kernel of `E.projection` lifts uniquely to `A` along
`E.inclusion`. -/
theorem existsUnique_inclusion_of_projection_eq_zero (E : AbSES B A) {x : E.middle}
    (hx : E.projection x = 0) : ∃! a : A, E.inclusion a = x := by
  obtain ⟨a, ha⟩ := (E.mem_range_inclusion_iff x).mpr hx
  exact ⟨a, ha, fun a' ha' ↦ E.inclusion_injective (ha'.trans ha.symm)⟩

/-- `E.inclusion` is a categorical monomorphism in `AddCommGrpCat`. -/
theorem mono_inclusion (E : AbSES B A) : Mono E.inclusion :=
  (AddCommGrpCat.mono_iff_injective E.inclusion).mpr E.inclusion_injective

/-- `E.projection` is a categorical epimorphism in `AddCommGrpCat`. -/
theorem epi_projection (E : AbSES B A) : Epi E.projection :=
  (AddCommGrpCat.epi_iff_surjective E.projection).mpr E.projection_surjective

/-- Viewing `E : AbSES B A` as a categorical `ShortComplex AddCommGrpCat.{u}`. -/
def toShortComplex (E : AbSES B A) : ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk E.inclusion E.projection E.inclusion_comp_projection

/-- `E.toShortComplex.X₁` is `A`. -/
@[simp]
theorem toShortComplex_X₁ (E : AbSES B A) : E.toShortComplex.X₁ = A := rfl

/-- `E.toShortComplex.X₂` is `E.middle`. -/
@[simp]
theorem toShortComplex_X₂ (E : AbSES B A) : E.toShortComplex.X₂ = E.middle := rfl

/-- `E.toShortComplex.X₃` is `B`. -/
@[simp]
theorem toShortComplex_X₃ (E : AbSES B A) : E.toShortComplex.X₃ = B := rfl

/-- `E.toShortComplex.f` is `E.inclusion`. -/
@[simp]
theorem toShortComplex_f (E : AbSES B A) : E.toShortComplex.f = E.inclusion := rfl

/-- `E.toShortComplex.g` is `E.projection`. -/
@[simp]
theorem toShortComplex_g (E : AbSES B A) : E.toShortComplex.g = E.projection := rfl

/-- Every `E : AbSES B A` yields a short exact `ShortComplex` in `AddCommGrpCat`. -/
theorem shortExact (E : AbSES B A) : E.toShortComplex.ShortExact where
  exact := (ShortComplex.ab_exact_iff_range_eq_ker (S := E.toShortComplex)).mpr
    E.range_inclusion_eq_ker_projection
  mono_f := E.mono_inclusion
  epi_g := E.epi_projection

/-- `A` is a categorical kernel of `E.projection`. -/
noncomputable def isLimitKernelFork (E : AbSES B A) :
    IsLimit (KernelFork.ofι E.inclusion E.inclusion_comp_projection) :=
  E.shortExact.fIsKernel

/-- `B` is a categorical cokernel of `E.inclusion`. -/
noncomputable def isColimitCokernelCofork (E : AbSES B A) :
    IsColimit (CokernelCofork.ofπ E.projection E.inclusion_comp_projection) :=
  E.shortExact.gIsCokernel

/-- Constructing an `AbSES S.X₃ S.X₁` from a short exact `ShortComplex` of abelian
groups. -/
def ofShortExact {S : ShortComplex AddCommGrpCat.{u}} (hS : S.ShortExact) :
    AbSES S.X₃ S.X₁ where
  middle := S.X₂
  inclusion := S.f
  projection := S.g
  inclusion_injective := hS.ab_injective_f
  projection_surjective := hS.ab_surjective_g
  range_inclusion_eq_ker_projection := hS.exact.ab_range_eq_ker

/-- The middle group of `ofShortExact hS` is `S.X₂`. -/
@[simp]
theorem ofShortExact_middle {S : ShortComplex AddCommGrpCat.{u}} (hS : S.ShortExact) :
    (ofShortExact hS).middle = S.X₂ := rfl

/-- The inclusion of `ofShortExact hS` is `S.f`. -/
@[simp]
theorem ofShortExact_inclusion {S : ShortComplex AddCommGrpCat.{u}} (hS : S.ShortExact) :
    (ofShortExact hS).inclusion = S.f := rfl

/-- The projection of `ofShortExact hS` is `S.g`. -/
@[simp]
theorem ofShortExact_projection {S : ShortComplex AddCommGrpCat.{u}} (hS : S.ShortExact) :
    (ofShortExact hS).projection = S.g := rfl

/-- Converting `ofShortExact hS` back to `ShortComplex` recovers `S`. -/
@[simp]
theorem toShortComplex_ofShortExact {S : ShortComplex AddCommGrpCat.{u}}
    (hS : S.ShortExact) : (ofShortExact hS).toShortComplex = S := rfl

/-- Converting `E.shortExact` back to `AbSES` recovers `E`. -/
@[simp]
theorem ofShortExact_shortExact (E : AbSES B A) : ofShortExact E.shortExact = E := rfl

/-- Converting `E : AbSES B A` into a canonical `TauCeti.ExactStructure.Extension` for the
abelian exact structure on `AddCommGrpCat.{u}`. -/
def toExactExtension (E : AbSES B A) :
    (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension B A where
  obj := E.middle
  f := E.inclusion
  g := E.projection
  zero := E.inclusion_comp_projection
  conflation := (TauCeti.ExactStructure.abelian_conflation E.toShortComplex).mpr E.shortExact

/-- The middle object of `E.toExactExtension` is `E.middle`. -/
@[simp]
theorem toExactExtension_obj (E : AbSES B A) : E.toExactExtension.obj = E.middle := rfl

/-- The inflation morphism of `E.toExactExtension` is `E.inclusion`. -/
@[simp]
theorem toExactExtension_f (E : AbSES B A) : E.toExactExtension.f = E.inclusion := rfl

/-- The deflation morphism of `E.toExactExtension` is `E.projection`. -/
@[simp]
theorem toExactExtension_g (E : AbSES B A) : E.toExactExtension.g = E.projection := rfl

/-- Converting a `TauCeti.ExactStructure.Extension` in `AddCommGrpCat.{u}` into an
`AbSES B A`. -/
noncomputable def ofExactExtension
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension B A) :
    AbSES B A :=
  ofShortExact e.shortExact

/-- The middle group of `ofExactExtension e` is `e.obj`. -/
@[simp]
theorem ofExactExtension_middle
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension B A) :
    (ofExactExtension e).middle = e.obj := rfl

/-- The inclusion of `ofExactExtension e` is `e.f`. -/
@[simp]
theorem ofExactExtension_inclusion
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension B A) :
    (ofExactExtension e).inclusion = e.f := rfl

/-- The projection of `ofExactExtension e` is `e.g`. -/
@[simp]
theorem ofExactExtension_projection
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension B A) :
    (ofExactExtension e).projection = e.g := rfl

/-- Converting `E.toExactExtension` back to `AbSES` recovers `E`. -/
@[simp]
theorem ofExactExtension_toExactExtension (E : AbSES B A) :
    ofExactExtension E.toExactExtension = E := rfl

/-- Converting `ofExactExtension e` back to `TauCeti.ExactStructure.Extension` recovers `e`. -/
@[simp]
theorem toExactExtension_ofExactExtension
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension B A) :
    (ofExactExtension e).toExactExtension = e := rfl

/-- Canonical equivalence between `AbSES B A` and
`(TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension B A`. -/
noncomputable def equivExactExtension (B A : AddCommGrpCat.{u}) :
    AbSES B A ≃ (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension B A where
  toFun := toExactExtension
  invFun := ofExactExtension
  left_inv := ofExactExtension_toExactExtension
  right_inv := toExactExtension_ofExactExtension

/-- Applying `equivExactExtension B A` to `E` yields `E.toExactExtension`. -/
@[simp]
theorem equivExactExtension_apply (E : AbSES B A) :
    equivExactExtension B A E = E.toExactExtension := rfl

/-- Applying `(equivExactExtension B A).symm` to `e` yields `ofExactExtension e`. -/
@[simp]
theorem equivExactExtension_symm_apply
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension B A) :
    (equivExactExtension B A).symm e = ofExactExtension e := rfl

/-- Canonical equivalence between `AbSES B A` and short exact `ShortComplex` objects in
`AddCommGrpCat.{u}` with fixed endpoints `X₁ = A` and `X₃ = B`. -/
def equivShortExact (B A : AddCommGrpCat.{u}) :
    AbSES B A ≃
      { S : ShortComplex AddCommGrpCat.{u} // S.ShortExact ∧ S.X₁ = A ∧ S.X₃ = B } where
  toFun E := ⟨E.toShortComplex, E.shortExact, rfl, rfl⟩
  invFun := fun ⟨S, hS, h₁, h₃⟩ ↦ h₃ ▸ h₁ ▸ ofShortExact hS
  left_inv _ := rfl
  right_inv := fun ⟨S, hS, h₁, h₃⟩ ↦ by
    apply Subtype.ext
    cases S
    dsimp at h₁ h₃
    subst h₁
    subst h₃
    rfl

/-- Applying `equivShortExact B A` to `E` yields `⟨E.toShortComplex, E.shortExact, rfl, rfl⟩`. -/
@[simp]
theorem equivShortExact_apply (E : AbSES B A) :
    equivShortExact B A E = ⟨E.toShortComplex, E.shortExact, rfl, rfl⟩ := rfl

/-- Converting `E : AbSES B A` into an unbundled `AddGroupExtension A E.middle B`. -/
def toAddGroupExtension (E : AbSES B A) : AddGroupExtension A E.middle B where
  inl := E.inclusion.hom
  rightHom := E.projection.hom
  inl_injective := E.inclusion_injective
  range_inl_eq_ker_rightHom := E.range_inclusion_eq_ker_projection
  rightHom_surjective := E.projection_surjective

/-- The inclusion of `E.toAddGroupExtension` is `E.inclusion.hom`. -/
@[simp]
theorem toAddGroupExtension_inl (E : AbSES B A) :
    E.toAddGroupExtension.inl = E.inclusion.hom := rfl

/-- The projection of `E.toAddGroupExtension` is `E.projection.hom`. -/
@[simp]
theorem toAddGroupExtension_rightHom (E : AbSES B A) :
    E.toAddGroupExtension.rightHom = E.projection.hom := rfl

/-- Converting an `AddGroupExtension A M B` (with `M` commutative) into
`AbSES B A`. -/
def ofAddGroupExtension {M : Type u} [AddCommGroup M] (S : AddGroupExtension A M B) :
    AbSES B A where
  middle := AddCommGrpCat.of M
  inclusion := AddCommGrpCat.ofHom S.inl
  projection := AddCommGrpCat.ofHom S.rightHom
  inclusion_injective := S.inl_injective
  projection_surjective := S.rightHom_surjective
  range_inclusion_eq_ker_projection := S.range_inl_eq_ker_rightHom

/-- The middle group of `ofAddGroupExtension S` is `AddCommGrpCat.of M`. -/
@[simp]
theorem ofAddGroupExtension_middle {M : Type u} [AddCommGroup M]
    (S : AddGroupExtension A M B) :
    (ofAddGroupExtension S).middle = AddCommGrpCat.of M := rfl

/-- The inclusion of `ofAddGroupExtension S` is `AddCommGrpCat.ofHom S.inl`. -/
@[simp]
theorem ofAddGroupExtension_inclusion {M : Type u} [AddCommGroup M]
    (S : AddGroupExtension A M B) :
    (ofAddGroupExtension S).inclusion = AddCommGrpCat.ofHom S.inl := rfl

/-- The projection of `ofAddGroupExtension S` is `AddCommGrpCat.ofHom S.rightHom`. -/
@[simp]
theorem ofAddGroupExtension_projection {M : Type u} [AddCommGroup M]
    (S : AddGroupExtension A M B) :
    (ofAddGroupExtension S).projection = AddCommGrpCat.ofHom S.rightHom := rfl

/-- Converting `ofAddGroupExtension S` back to `AddGroupExtension` recovers `S`. -/
@[simp]
theorem toAddGroupExtension_ofAddGroupExtension {M : Type u} [AddCommGroup M]
    (S : AddGroupExtension A M B) :
    (ofAddGroupExtension S).toAddGroupExtension = S := rfl

/-- Converting `E.toAddGroupExtension` back to `AbSES` recovers `E`. -/
@[simp]
theorem ofAddGroupExtension_toAddGroupExtension (E : AbSES B A) :
    ofAddGroupExtension E.toAddGroupExtension = E := rfl

/-- The short exact sequence `0 → ker p → M →[p] B → 0` associated to a surjective
homomorphism `p : M ⟶ B`. -/
def ofSurjective {M B : AddCommGrpCat.{u}} (p : M ⟶ B)
    (hp : Function.Surjective p) : AbSES B (AddCommGrpCat.of p.hom.ker) where
  middle := M
  inclusion := AddCommGrpCat.ofHom p.hom.ker.subtype
  projection := p
  inclusion_injective := p.hom.ker.subtype_injective
  projection_surjective := hp
  range_inclusion_eq_ker_projection := p.hom.ker.range_subtype

/-- The middle group of `ofSurjective p hp` is `M`. -/
@[simp]
theorem ofSurjective_middle {M B : AddCommGrpCat.{u}} (p : M ⟶ B)
    (hp : Function.Surjective p) : (ofSurjective p hp).middle = M := rfl

/-- The inclusion of `ofSurjective p hp` is the kernel subtype inclusion. -/
@[simp]
theorem ofSurjective_inclusion {M B : AddCommGrpCat.{u}} (p : M ⟶ B)
    (hp : Function.Surjective p) :
    (ofSurjective p hp).inclusion = AddCommGrpCat.ofHom p.hom.ker.subtype := rfl

/-- The projection of `ofSurjective p hp` is `p`. -/
@[simp]
theorem ofSurjective_projection {M B : AddCommGrpCat.{u}} (p : M ⟶ B)
    (hp : Function.Surjective p) : (ofSurjective p hp).projection = p := rfl

end BasicAPI

section TrivialAndSplitting

variable (B A : AddCommGrpCat.{u})

/-- The trivial short exact sequence `0 → A → A ⊕ B → B → 0` given by the categorical
biproduct `A ⊞ B`. -/
noncomputable def trivial : AbSES B A where
  middle := A ⊞ B
  inclusion := biprod.inl
  projection := biprod.snd
  inclusion_injective := fun a₁ a₂ h ↦ by
    have h' := congrArg (fun x ↦ (biprod.fst : A ⊞ B ⟶ A) x) h
    simpa [← AddCommGrpCat.comp_apply] using h'
  projection_surjective := fun b ↦
    ⟨(biprod.inr : B ⟶ A ⊞ B) b, by simp [← AddCommGrpCat.comp_apply]⟩
  range_inclusion_eq_ker_projection :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct A B).exact.ab_range_eq_ker

/-- The middle group of the trivial short exact sequence is `A ⊞ B`. -/
@[simp]
theorem trivial_middle : (trivial B A).middle = (A ⊞ B) := rfl

/-- The inclusion of the trivial short exact sequence is `biprod.inl`. -/
@[simp]
theorem trivial_inclusion : (trivial B A).inclusion = biprod.inl := rfl

/-- The projection of the trivial short exact sequence is `biprod.snd`. -/
@[simp]
theorem trivial_projection : (trivial B A).projection = biprod.snd := rfl

/-- `AbSES B A` is inhabited by the trivial short exact sequence. -/
noncomputable instance : Inhabited (AbSES B A) := ⟨trivial B A⟩

variable {B A}

/-- A short exact sequence `E : AbSES B A` splits if its projection admits a
homomorphic right inverse (section) `s : B ⟶ E.middle`. -/
def Splits (E : AbSES B A) : Prop :=
  ∃ s : B ⟶ E.middle, s ≫ E.projection = 𝟙 B

/-- Unfolding lemma for `AbSES.Splits`. -/
theorem splits_def (E : AbSES B A) :
    E.Splits ↔ ∃ s : B ⟶ E.middle, s ≫ E.projection = 𝟙 B :=
  Iff.rfl

/-- A short exact sequence `E : AbSES B A` splits if and only if its projection admits a
homomorphic right inverse (section). -/
theorem splits_iff_exists_section (E : AbSES B A) :
    E.Splits ↔ ∃ s : B ⟶ E.middle, s ≫ E.projection = 𝟙 B :=
  Iff.rfl

/-- Splitting in `AbSES` is equivalent to having a categorical `ShortComplex.Splitting`
for `E.toShortComplex`. -/
theorem splits_iff_nonempty_shortComplexSplitting (E : AbSES B A) :
    E.Splits ↔ Nonempty E.toShortComplex.Splitting := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨ShortComplex.Splitting.ofExactOfSection E.toShortComplex
      E.shortExact.exact s hs E.shortExact.mono_f⟩
  · rintro ⟨sp⟩
    exact ⟨sp.s, sp.s_g⟩

/-- A short exact sequence `E : AbSES B A` splits if and only if its inclusion admits a
left retraction `r : E.middle ⟶ A`. -/
theorem splits_iff_exists_retraction (E : AbSES B A) :
    E.Splits ↔ ∃ r : E.middle ⟶ A, E.inclusion ≫ r = 𝟙 A := by
  rw [splits_iff_nonempty_shortComplexSplitting]
  constructor
  · rintro ⟨sp⟩
    exact ⟨sp.r, sp.f_r⟩
  · rintro ⟨r, hr⟩
    exact ⟨ShortComplex.Splitting.ofExactOfRetraction E.toShortComplex
      E.shortExact.exact r hr E.shortExact.epi_g⟩

/-- A short exact sequence splits if and only if its underlying `AddGroupExtension`
admits a splitting. -/
theorem splits_iff_nonempty_addGroupExtensionSplitting (E : AbSES B A) :
    E.Splits ↔ Nonempty E.toAddGroupExtension.Splitting := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨{ toAddMonoidHom := s.hom, rightInverse_rightHom := fun b ↦ ?_ }⟩
    have hb := congrArg (fun f : B ⟶ B ↦ f b) hs
    simpa [AddCommGrpCat.comp_apply] using hb
  · rintro ⟨s⟩
    refine ⟨AddCommGrpCat.ofHom s.toAddMonoidHom, ?_⟩
    ext b
    exact s.rightHom_splitting b

/-- A short exact sequence `E : AbSES B A` splits if and only if there is an isomorphism
`E.middle ≅ A ⊞ B` commuting with the inclusions and projections. -/
theorem splits_iff_exists_iso_trivial (E : AbSES B A) :
    E.Splits ↔ ∃ φ : E.middle ≅ (trivial B A).middle,
      E.inclusion ≫ φ.hom = (trivial B A).inclusion ∧
        φ.hom ≫ (trivial B A).projection = E.projection := by
  dsimp only [trivial]
  constructor
  · intro h
    obtain ⟨sp⟩ := (splits_iff_nonempty_shortComplexSplitting E).mp h
    refine ⟨sp.isoBinaryBiproduct, ?_, biprod.lift_snd sp.r E.projection⟩
    apply biprod.hom_ext
    · rw [Category.assoc, sp.isoBinaryBiproduct_hom]
      change (E.toShortComplex.f ≫ biprod.lift sp.r E.toShortComplex.g) ≫ biprod.fst =
        biprod.inl ≫ biprod.fst
      rw [Category.assoc, biprod.lift_fst, biprod.inl_fst]
      exact sp.f_r
    · rw [Category.assoc, sp.isoBinaryBiproduct_hom]
      change (E.toShortComplex.f ≫ biprod.lift sp.r E.toShortComplex.g) ≫ biprod.snd =
        biprod.inl ≫ biprod.snd
      rw [Category.assoc, biprod.lift_snd, biprod.inl_snd]
      exact E.toShortComplex.zero
  · rintro ⟨φ, _, hproj⟩
    refine ⟨biprod.inr ≫ φ.inv, ?_⟩
    have hinv : φ.inv ≫ E.projection = biprod.snd := by
      rw [Iso.inv_comp_eq]
      exact hproj.symm
    rw [Category.assoc, hinv, biprod.inr_snd]

/-- The trivial short exact sequence `AbSES.trivial B A` splits. -/
theorem trivial_splits : (trivial B A).Splits :=
  ⟨biprod.inr, biprod.inr_snd⟩

end TrivialAndSplitting

section UniverseLift

/-- Universe-lift a short exact sequence `E : AbSES B A` to `ULift.{v} B` and
`ULift.{v} A`. -/
def ulift {B A : AddCommGrpCat.{u}} (E : AbSES B A) :
    AbSES (AddCommGrpCat.of (ULift.{v} B)) (AddCommGrpCat.of (ULift.{v} A)) where
  middle := AddCommGrpCat.of (ULift.{v} E.middle)
  inclusion := AddCommGrpCat.uliftFunctor.{v, u}.map E.inclusion
  projection := AddCommGrpCat.uliftFunctor.{v, u}.map E.projection
  inclusion_injective := fun _ _ h ↦
    ULift.ext (E.inclusion_injective (congrArg ULift.down h))
  projection_surjective := fun b ↦
    let ⟨x, hx⟩ := E.projection_surjective b.down
    ⟨ULift.up x, ULift.ext hx⟩
  range_inclusion_eq_ker_projection := by
    ext x
    simp only [AddCommGrpCat.uliftFunctor_map, AddCommGrpCat.hom_ofHom,
      AddMonoidHom.mem_range, AddMonoidHom.mem_ker, AddMonoidHom.coe_comp,
      AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
    constructor
    · rintro ⟨a, ha⟩
      have hdown : E.inclusion a.down = x.down := congrArg ULift.down ha
      have h0 : E.projection x.down = 0 := by
        rw [← hdown]
        exact E.projection_inclusion a.down
      exact ULift.ext h0
    · intro hx
      have h0 : E.projection x.down = 0 := congrArg ULift.down hx
      obtain ⟨a, ha⟩ := (E.mem_range_inclusion_iff x.down).mpr h0
      exact ⟨ULift.up a, ULift.ext ha⟩

/-- Universe-lifting preserves and reflects splitting. -/
theorem splits_ulift_iff {B A : AddCommGrpCat.{u}} (E : AbSES B A) :
    E.ulift.{u, v}.Splits ↔ E.Splits := by
  constructor
  · rintro ⟨s, hs⟩
    let s₀ : B →+ E.middle :=
      (AddEquiv.ulift : ULift.{v} E.middle ≃+ E.middle).toAddMonoidHom.comp
        (s.hom.comp (AddEquiv.ulift : ULift.{v} B ≃+ B).symm.toAddMonoidHom)
    refine ⟨AddCommGrpCat.ofHom s₀, ?_⟩
    ext b
    exact congrArg
      (fun f : AddCommGrpCat.of (ULift.{v} B) ⟶ AddCommGrpCat.of (ULift.{v} B) ↦
        (f (ULift.up b)).down) hs
  · rintro ⟨s, hs⟩
    refine ⟨AddCommGrpCat.uliftFunctor.{v, u}.map s, ?_⟩
    ext b
    exact congrArg (fun f : B ⟶ B ↦ f b.down) hs

end UniverseLift

end AbSES

section Benchmarks

private lemma map_one_add_self_eq_zero {M : Type*} [AddCommGroup M] (f : ZMod 2 →+ M) :
    f 1 + f 1 = 0 := by
  have hmap : f ((1 : ZMod 2) + 1) = f 1 + f 1 := map_add f 1 1
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, map_zero] at hmap
  exact hmap.symm

/-- The non-split short exact sequence `0 → ℤ →[2·] ℤ → ℤ/2 → 0`. -/
def intTwoSES : AbSES (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of ℤ) where
  middle := AddCommGrpCat.of ℤ
  inclusion := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (2 : ℤ))
  projection := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))
  inclusion_injective := fun _ _ h ↦ mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h
  projection_surjective := fun y ↦
    let ⟨a, ha⟩ := ZMod.intCast_surjective (n := 2) y
    ⟨a, ha⟩
  range_inclusion_eq_ker_projection := by
    ext x
    rw [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_ofHom, AddMonoidHom.mem_range,
      AddMonoidHom.mem_ker]
    change (∃ y : ℤ, 2 * y = x) ↔ (x : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
    exact exists_congr fun _ ↦ eq_comm

/-- `intTwoSES` does not split: the only element of `ℤ` killed by `2` is `0`, which does
not project to `1 : ZMod 2`. -/
theorem not_splits_intTwoSES : ¬ intTwoSES.Splits := by
  rintro ⟨s, hs⟩
  dsimp only [intTwoSES] at s hs
  obtain ⟨x, hx⟩ : ∃ x : ℤ, s.hom 1 = x := ⟨s.hom 1, rfl⟩
  have hx2 : x + x = 0 := hx ▸ map_one_add_self_eq_zero s.hom
  have hx0 : x = 0 := by omega
  have hproj : ((x : ℤ) : ZMod 2) = 1 := by
    have hc := congrArg (fun f : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2) ↦
      f (1 : ZMod 2)) hs
    change ((s.hom 1 : ℤ) : ZMod 2) = 1 at hc
    rwa [hx] at hc
  rw [hx0, Int.cast_zero] at hproj
  exact (by decide : (0 : ZMod 2) ≠ 1) hproj

/-- The non-split short exact sequence `0 → ℤ/2 →[2·] ℤ/4 → ℤ/2 → 0`. -/
def zmodFourSES : AbSES (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2)) where
  middle := AddCommGrpCat.of (ZMod 4)
  inclusion := AddCommGrpCat.ofHom (ZMod.mulCastHom (m := 2) (n := 4) 2 rfl)
  projection := AddCommGrpCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  inclusion_injective := ZMod.mulCastHom_injective (m := 2) (n := 4) 2 rfl two_ne_zero
  projection_surjective := fun y ↦ ZMod.castHom_surjective (by decide : 2 ∣ 4) y
  range_inclusion_eq_ker_projection := by
    ext y
    exact (ZMod.exact_mulCastHom_castHom (m := 2) (n := 4) 2 rfl y).symm

/-- `zmodFourSES` does not split: every element of `ℤ/4` mapping to `1 : ℤ/2` is `1` or
`3`, neither of which has additive order dividing `2`. -/
theorem not_splits_zmodFourSES : ¬ zmodFourSES.Splits := by
  rintro ⟨s, hs⟩
  dsimp only [zmodFourSES] at s hs
  obtain ⟨x, hx⟩ : ∃ x : ZMod 4, s.hom (1 : ZMod 2) = x := ⟨_, rfl⟩
  have hx2 : x + x = 0 := hx ▸ map_one_add_self_eq_zero s.hom
  have hproj : (ZMod.cast x : ZMod 2) = 1 := by
    have hc := congrArg (fun f : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2) ↦
      f (1 : ZMod 2)) hs
    change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (s.hom (1 : ZMod 2)) = 1 at hc
    rwa [hx, ZMod.castHom_apply] at hc
  fin_cases x <;> revert hx2 hproj <;> decide

/-- The universe-lifted non-split short exact sequence
`0 → ULift (ℤ/2) → ULift (ℤ/4) → ULift (ℤ/2) → 0` in universe `u`. -/
def zmodFourSESULift :
    AbSES (AddCommGrpCat.of (ULift.{u} (ZMod 2)))
      (AddCommGrpCat.of (ULift.{u} (ZMod 2))) :=
  zmodFourSES.ulift.{0, u}

/-- `zmodFourSESULift` does not split in any universe `u`. -/
theorem not_splits_zmodFourSESULift : ¬ zmodFourSESULift.{u}.Splits :=
  fun h ↦ not_splits_zmodFourSES ((AbSES.splits_ulift_iff zmodFourSES).mp h)

end Benchmarks

end Papers.arxiv_2302_12678
