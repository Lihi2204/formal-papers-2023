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
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2302_12678.PathData

/-!
# Pullbacks, Pushouts, Bifunctoriality, and Retakh Naturality

This module formalizes pullbacks and pushouts of short exact sequences of abelian groups in
`AbSES`, proves their universal properties, splitting preservation, and $1$-functoriality in
each variable (both pointwise and as natural isomorphisms of functors), establishes the pullback
and pushout recognition criteria together with the commutativity of pullback and pushout along
a morphism square, deduces the bifunctoriality of `Ext1`, and proves full bifunctor naturality
of Retakh's loop-space isomorphism `π₁(AbSES B A) ≅ Hom(B, A)` in both variables, all under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12678.pullback` and `Papers.arxiv_2302_12678.pullbackLift`: pullback of
  a short exact sequence along a homomorphism `g : B' ⟶ B`, its universal property, splitting
  preservation (`pullback_splits_of_splits`), and trivialization (`pullbackTrivialIso`).
* `Papers.arxiv_2302_12678.pushout` and `Papers.arxiv_2302_12678.pushoutDesc`: pushout of a
  short exact sequence along a homomorphism `f : A ⟶ A'`, its universal property, splitting
  preservation (`pushout_splits_of_splits`), and trivialization (`pushoutTrivialIso`).
* `Papers.arxiv_2302_12678.pullbackFunctor`, `Papers.arxiv_2302_12678.pullbackPointedFunctor`,
  `Papers.arxiv_2302_12678.pushoutFunctor`, and `Papers.arxiv_2302_12678.pushoutPointedFunctor`:
  $1$-functoriality of `AbSES` as pointed groupoids, together with pointwise and functorial
  identity, composition, and congruence isomorphisms (`pullbackIdIso`, `pullbackIdNatIso`,
  `pullbackCompIso`, `pullbackCompNatIso`, `pullbackCongrIso`, `pushoutIdIso`, `pushoutIdNatIso`,
  `pushoutCompIso`, `pushoutCompNatIso`, `pushoutCongrIso`).
* `Papers.arxiv_2302_12678.pullbackCharacterisationIso`,
  `Papers.arxiv_2302_12678.pullbackCharacterisationIsoOfEq`,
  `Papers.arxiv_2302_12678.pushoutCharacterisationIso`,
  `Papers.arxiv_2302_12678.pushoutCharacterisationIsoOfEq`,
  `Papers.arxiv_2302_12678.pushoutPullbackIsoOfSquare`,
  `Papers.arxiv_2302_12678.pushoutPullbackIso`, and
  `Papers.arxiv_2302_12678.pushoutPullbackNatIso`: recognition of pullbacks and pushouts from
  morphisms of short exact sequences and bifunctor interchange between pushout and pullback.
* `Papers.arxiv_2302_12678.pullbackExt1`, `Papers.arxiv_2302_12678.pushoutExt1`, and
  `Papers.arxiv_2302_12678.pushoutExt1_eq_pullbackExt1_of_square`: functorial actions and
  bifunctor interchange on `Ext1`.
* `Papers.arxiv_2302_12678.pi1Map_pullback_retakhForward`,
  `Papers.arxiv_2302_12678.retakhBackward_pi1Map_pullback`,
  `Papers.arxiv_2302_12678.pi1Map_pushout_retakhForward`,
  `Papers.arxiv_2302_12678.retakhBackward_pi1Map_pushout`,
  `Papers.arxiv_2302_12678.homBifunctor`, `Papers.arxiv_2302_12678.homMulBifunctor`,
  `Papers.arxiv_2302_12678.pi1AbSESBifunctor`, and `Papers.arxiv_2302_12678.retakhNatIso`:
  full naturality of Retakh's loop-space isomorphism in both variables.

## Source correspondence

* `yext.tex` (`prop:retakh`, lines 421–423): naturality of Retakh's loop-space isomorphism in
  both variables.
* `yext.tex` (`prop:pullback-characterisation`, lines 466–552): pullbacks, pushouts,
  $1$-functoriality of `AbSES`, characterization of pullbacks and pushouts, square interchange
  `f_*(E) ≅ g^*(F)`, and bifunctoriality of `AbSES` and `Ext1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12678

open CategoryTheory Limits

universe u

/-- Promote a `PathDataIso E F` to a categorical isomorphism `E ≅ F` in the groupoid `AbSES B A`. -/
@[simps]
def PathDataIso.toCatIso {B A : AddCommGrpCat.{u}} {E F : AbSES B A}
    (p : PathDataIso E F) : E ≅ F where
  hom := p
  inv := p.inv
  hom_inv_id := PathDataIso.hom_ext p.iso.hom_inv_id
  inv_hom_id := PathDataIso.hom_ext p.iso.inv_hom_id

section Pullback

variable {B' B A : AddCommGrpCat.{u}}

/-- The underlying additive subgroup `{ (e, b') ∈ E.middle × B' | E.projection e = g b' }` of the
pullback of a short exact sequence `E : AbSES B A` along `g : B' ⟶ B`. -/
def pullbackSubgroup (g : B' ⟶ B) (E : AbSES B A) : AddSubgroup (E.middle × B') where
  carrier := { x : E.middle × B' | E.projection x.1 = g x.2 }
  zero_mem' := by
    change E.projection 0 = g 0
    simp
  add_mem' {x y} hx hy := by
    change E.projection (x.1 + y.1) = g (x.2 + y.2)
    simp [show E.projection x.1 = g x.2 from hx, show E.projection y.1 = g y.2 from hy]
  neg_mem' {x} hx := by
    change E.projection (-x.1) = g (-x.2)
    simp [show E.projection x.1 = g x.2 from hx]

@[simp]
theorem mem_pullbackSubgroup (g : B' ⟶ B) (E : AbSES B A) (x : E.middle × B') :
    x ∈ pullbackSubgroup g E ↔ E.projection x.1 = g x.2 :=
  Iff.rfl

/-- Pullback of a short exact sequence `E : AbSES B A` along a homomorphism `g : B' ⟶ B`. -/
def pullback (g : B' ⟶ B) (E : AbSES B A) : AbSES B' A where
  middle := AddCommGrpCat.of (pullbackSubgroup g E)
  inclusion := AddCommGrpCat.ofHom
    { toFun := fun a ↦ ⟨(E.inclusion a, 0), by
        change E.projection (E.inclusion a) = g 0
        simp⟩
      map_zero' := Subtype.ext (Prod.ext (by simp) rfl)
      map_add' := fun a₁ a₂ ↦ Subtype.ext (Prod.ext (by simp) (by simp)) }
  projection := AddCommGrpCat.ofHom
    { toFun := fun x ↦ x.1.2
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  inclusion_injective := fun a₁ a₂ h ↦
    E.inclusion_injective (congrArg (fun x : pullbackSubgroup g E ↦ x.1.1) h)
  projection_surjective := fun b' ↦ by
    obtain ⟨e, he⟩ := E.projection_surjective (g b')
    exact ⟨⟨(e, b'), he⟩, rfl⟩
  range_inclusion_eq_ker_projection := by
    ext x
    simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.mem_range, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · intro hx
      have hproj : E.projection x.1.1 = 0 := by
        rw [x.2, hx, map_zero]
      obtain ⟨a, ha⟩ := (E.exists_inclusion_eq_iff x.1.1).mpr hproj
      exact ⟨a, Subtype.ext (Prod.ext ha hx.symm)⟩

/-- First projection `(pullback g E).middle ⟶ E.middle` from the pullback extension. -/
def pullbackFst (g : B' ⟶ B) (E : AbSES B A) : (pullback g E).middle ⟶ E.middle :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ x.1.1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

@[simp]
theorem pullback_inclusion_apply (g : B' ⟶ B) (E : AbSES B A) (a : A) :
    ((pullback g E).inclusion a).1 = (E.inclusion a, 0) :=
  rfl

@[simp]
theorem pullback_projection_apply (g : B' ⟶ B) (E : AbSES B A) (x : (pullback g E).middle) :
    (pullback g E).projection x = x.1.2 :=
  rfl

@[simp]
theorem pullbackFst_apply (g : B' ⟶ B) (E : AbSES B A) (x : (pullback g E).middle) :
    pullbackFst g E x = x.1.1 :=
  rfl

@[reassoc (attr := simp)]
theorem pullbackFst_inclusion (g : B' ⟶ B) (E : AbSES B A) :
    (pullback g E).inclusion ≫ pullbackFst g E = E.inclusion := by
  ext a
  rfl

@[reassoc (attr := simp)]
theorem pullbackFst_projection (g : B' ⟶ B) (E : AbSES B A) :
    pullbackFst g E ≫ E.projection = (pullback g E).projection ≫ g := by
  ext x
  exact x.2

/-- Universal property of `(pullback g E).middle`: morphisms `h₁ : M ⟶ E.middle` and
`h₂ : M ⟶ B'` satisfying `h₁ ≫ E.projection = h₂ ≫ g` induce a unique morphism into
`(pullback g E).middle`. -/
def pullbackLift {M : AddCommGrpCat.{u}} {g : B' ⟶ B} {E : AbSES B A}
    (h₁ : M ⟶ E.middle) (h₂ : M ⟶ B') (hcomm : h₁ ≫ E.projection = h₂ ≫ g) :
    M ⟶ (pullback g E).middle :=
  AddCommGrpCat.ofHom
    { toFun := fun m ↦ ⟨(h₁ m, h₂ m), congrArg (fun f : M ⟶ B ↦ f m) hcomm⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero h₁.hom) (map_zero h₂.hom))
      map_add' := fun m₁ m₂ ↦
        Subtype.ext (Prod.ext (map_add h₁.hom m₁ m₂) (map_add h₂.hom m₁ m₂)) }

@[reassoc (attr := simp)]
theorem pullbackLift_fst {M : AddCommGrpCat.{u}} {g : B' ⟶ B} {E : AbSES B A}
    (h₁ : M ⟶ E.middle) (h₂ : M ⟶ B') (hcomm : h₁ ≫ E.projection = h₂ ≫ g) :
    pullbackLift h₁ h₂ hcomm ≫ pullbackFst g E = h₁ := by
  ext m
  rfl

@[reassoc (attr := simp)]
theorem pullbackLift_projection {M : AddCommGrpCat.{u}} {g : B' ⟶ B} {E : AbSES B A}
    (h₁ : M ⟶ E.middle) (h₂ : M ⟶ B') (hcomm : h₁ ≫ E.projection = h₂ ≫ g) :
    pullbackLift h₁ h₂ hcomm ≫ (pullback g E).projection = h₂ := by
  ext m
  rfl

/-- Uniqueness for morphisms into `(pullback g E).middle`. -/
theorem pullback_hom_ext {M : AddCommGrpCat.{u}} {g : B' ⟶ B} {E : AbSES B A}
    {u v : M ⟶ (pullback g E).middle}
    (hfst : u ≫ pullbackFst g E = v ≫ pullbackFst g E)
    (hproj : u ≫ (pullback g E).projection = v ≫ (pullback g E).projection) :
    u = v := by
  ext m
  apply Subtype.ext
  exact Prod.ext
    (congrArg (fun f : M ⟶ E.middle ↦ f m) hfst)
    (congrArg (fun f : M ⟶ B' ↦ f m) hproj)

/-- Pullback preserves splitting of short exact sequences. -/
theorem pullback_splits_of_splits {g : B' ⟶ B} {E : AbSES B A} (hE : E.Splits) :
    (pullback g E).Splits := by
  obtain ⟨s, hs⟩ := hE
  refine ⟨pullbackLift (g ≫ s) (𝟙 B') ?_, pullbackLift_projection _ _ _⟩
  rw [Category.assoc, hs, Category.comp_id, Category.id_comp]

/-- The pullback of the trivial short exact sequence splits. -/
theorem pullback_trivial_splits (g : B' ⟶ B) (A : AddCommGrpCat.{u}) :
    (pullback g (AbSES.trivial B A)).Splits :=
  pullback_splits_of_splits AbSES.trivial_splits

/-- Path data comparing `AbSES.trivial B' A` with `pullback g (AbSES.trivial B A)`. -/
noncomputable def pullbackTrivialInvPathData (g : B' ⟶ B) (A : AddCommGrpCat.{u}) :
    PathData (AbSES.trivial B' A) (pullback g (AbSES.trivial B A)) where
  hom :=
    let h₁ : (AbSES.trivial B' A).middle ⟶ (AbSES.trivial B A).middle :=
      biprod.fst ≫ biprod.inl + biprod.snd ≫ g ≫ biprod.inr
    pullbackLift h₁ (AbSES.trivial B' A).projection (by
      dsimp only [h₁]
      simp [Preadditive.add_comp])
  comm_left := by
    apply pullback_hom_ext
    · rw [Category.assoc, pullbackLift_fst, pullbackFst_inclusion]
      simp [Preadditive.comp_add]
    · rw [Category.assoc, pullbackLift_projection, AbSES.inclusion_comp_projection,
        AbSES.inclusion_comp_projection]
  comm_right := pullbackLift_projection _ _ _

/-- Canonical isomorphism `pullback g (AbSES.trivial B A) ≅ AbSES.trivial B' A`. -/
noncomputable def pullbackTrivialIso (g : B' ⟶ B) (A : AddCommGrpCat.{u}) :
    pullback g (AbSES.trivial B A) ≅ AbSES.trivial B' A :=
  (pullbackTrivialInvPathData g A).toPathDataIso.inv.toCatIso

end Pullback

section Pushout

variable {B A A' : AddCommGrpCat.{u}}

/-- The subgroup `{ (f a, -E.inclusion a) | a : A }` of `A' × E.middle` quotiented out in the
pushout of a short exact sequence `E : AbSES B A` along `f : A ⟶ A'`. -/
def pushoutRelSubgroup (f : A ⟶ A') (E : AbSES B A) : AddSubgroup (A' × E.middle) :=
  (AddMonoidHom.prod f.hom (-E.inclusion.hom)).range

@[simp]
theorem mem_pushoutRelSubgroup (f : A ⟶ A') (E : AbSES B A) (p : A' × E.middle) :
    p ∈ pushoutRelSubgroup f E ↔ ∃ a : A, (f a, -E.inclusion a) = p :=
  Iff.rfl

/-- Auxiliary homomorphism `A' × E.middle →+ B` projecting onto the second factor and applying
`E.projection`. -/
def pushoutProjHom (E : AbSES B A) : A' × E.middle →+ B where
  toFun p := E.projection p.2
  map_zero' := map_zero E.projection.hom
  map_add' p q := map_add E.projection.hom p.2 q.2

/-- The pushout relation subgroup lies in the kernel of `pushoutProjHom E`. -/
theorem pushoutRelSubgroup_le_ker_proj (f : A ⟶ A') (E : AbSES B A) :
    pushoutRelSubgroup f E ≤ (pushoutProjHom E).ker := by
  rintro _ ⟨a, rfl⟩
  simp [pushoutProjHom]

/-- Pushout of a short exact sequence `E : AbSES B A` along a homomorphism `f : A ⟶ A'`. -/
def pushout (f : A ⟶ A') (E : AbSES B A) : AbSES B A' where
  middle := AddCommGrpCat.of ((A' × E.middle) ⧸ pushoutRelSubgroup f E)
  inclusion := AddCommGrpCat.ofHom
    ((QuotientAddGroup.mk' (pushoutRelSubgroup f E)).comp (AddMonoidHom.inl A' E.middle))
  projection := AddCommGrpCat.ofHom
    (QuotientAddGroup.lift (pushoutRelSubgroup f E) (pushoutProjHom E)
      (pushoutRelSubgroup_le_ker_proj f E))
  inclusion_injective := fun a₁ a₂ h ↦ by
    have hmem : -(a₁, (0 : E.middle)) + (a₂, (0 : E.middle)) ∈ pushoutRelSubgroup f E :=
      (QuotientAddGroup.eq).mp h
    obtain ⟨a, ha⟩ := hmem
    have ha0 : -E.inclusion a = 0 := by
      simpa using congrArg Prod.snd ha
    have ha' : a = 0 := E.inclusion_injective ((neg_eq_zero.mp ha0).trans (map_zero _).symm)
    have h12 : f a = -a₁ + a₂ := by
      simpa using congrArg Prod.fst ha
    rw [ha', map_zero] at h12
    exact eq_of_neg_add_eq_zero h12.symm
  projection_surjective := fun b ↦ by
    obtain ⟨x, hx⟩ := E.projection_surjective b
    refine ⟨QuotientAddGroup.mk ((0 : A'), x), ?_⟩
    exact (QuotientAddGroup.lift_mk (pushoutRelSubgroup f E)
      (pushoutRelSubgroup_le_ker_proj f E) ((0 : A'), x)).trans hx
  range_inclusion_eq_ker_projection := by
    ext q
    obtain ⟨⟨a', x⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.mem_range, AddMonoidHom.coe_comp,
      QuotientAddGroup.coe_mk', AddMonoidHom.inl_apply, Function.comp_apply,
      AddMonoidHom.mem_ker]
    rw [QuotientAddGroup.lift_mk (pushoutRelSubgroup f E) (pushoutRelSubgroup_le_ker_proj f E)]
    constructor
    · rintro ⟨c, hc⟩
      have hproj := congrArg
        (QuotientAddGroup.lift (pushoutRelSubgroup f E) (pushoutProjHom E)
          (pushoutRelSubgroup_le_ker_proj f E)) hc
      rw [QuotientAddGroup.lift_mk (pushoutRelSubgroup f E)
          (pushoutRelSubgroup_le_ker_proj f E),
        QuotientAddGroup.lift_mk (pushoutRelSubgroup f E)
          (pushoutRelSubgroup_le_ker_proj f E)] at hproj
      simpa [pushoutProjHom] using hproj.symm
    · intro hx
      obtain ⟨a, ha⟩ := (E.exists_inclusion_eq_iff x).mpr hx
      refine ⟨a' + f a, (QuotientAddGroup.eq).mpr ?_⟩
      refine ⟨-a, ?_⟩
      change (f (-a), -E.inclusion (-a)) = -(a' + f a, (0 : E.middle)) + (a', x)
      ext <;> simp [ha, add_comm]

/-- Canonical homomorphism `E.middle ⟶ (pushout f E).middle` sending `x` to `[(0, x)]`. -/
def pushoutInr (f : A ⟶ A') (E : AbSES B A) : E.middle ⟶ (pushout f E).middle :=
  AddCommGrpCat.ofHom
    ((QuotientAddGroup.mk' (pushoutRelSubgroup f E)).comp (AddMonoidHom.inr A' E.middle))

@[simp]
theorem pushout_inclusion_apply (f : A ⟶ A') (E : AbSES B A) (a' : A') :
    (pushout f E).inclusion a' = QuotientAddGroup.mk (a', (0 : E.middle)) :=
  rfl

@[simp]
theorem pushout_projection_mk (f : A ⟶ A') (E : AbSES B A) (a' : A') (x : E.middle) :
    (pushout f E).projection (QuotientAddGroup.mk (a', x)) = E.projection x :=
  QuotientAddGroup.lift_mk (pushoutRelSubgroup f E) (pushoutRelSubgroup_le_ker_proj f E) (a', x)

@[simp]
theorem pushoutInr_apply (f : A ⟶ A') (E : AbSES B A) (x : E.middle) :
    pushoutInr f E x = QuotientAddGroup.mk ((0 : A'), x) :=
  rfl

@[reassoc (attr := simp)]
theorem pushoutInr_inclusion (f : A ⟶ A') (E : AbSES B A) :
    E.inclusion ≫ pushoutInr f E = f ≫ (pushout f E).inclusion := by
  ext a
  apply (QuotientAddGroup.eq).mpr
  refine ⟨a, ?_⟩
  change (f a, -E.inclusion a) = -((0 : A'), E.inclusion a) + (f a, (0 : E.middle))
  simp

@[reassoc (attr := simp)]
theorem pushoutInr_projection (f : A ⟶ A') (E : AbSES B A) :
    pushoutInr f E ≫ (pushout f E).projection = E.projection := by
  ext x
  exact pushout_projection_mk f E 0 x

/-- Universal property of `(pushout f E).middle`: morphisms `h₁ : A' ⟶ M` and `h₂ : E.middle ⟶ M`
satisfying `f ≫ h₁ = E.inclusion ≫ h₂` induce a unique morphism `(pushout f E).middle ⟶ M`. -/
def pushoutDesc {M : AddCommGrpCat.{u}} {f : A ⟶ A'} {E : AbSES B A}
    (h₁ : A' ⟶ M) (h₂ : E.middle ⟶ M) (hcomm : f ≫ h₁ = E.inclusion ≫ h₂) :
    (pushout f E).middle ⟶ M :=
  AddCommGrpCat.ofHom
    (QuotientAddGroup.lift (pushoutRelSubgroup f E)
      { toFun := fun p : A' × E.middle ↦ h₁ p.1 + h₂ p.2
        map_zero' := by simp
        map_add' := fun p q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, map_add]
          abel }
      (by
        rintro _ ⟨a, rfl⟩
        have ha : h₁ (f a) = h₂ (E.inclusion a) := congrArg (fun g : A ⟶ M ↦ g a) hcomm
        change h₁ (f a) + h₂ (-E.inclusion a) = 0
        rw [map_neg, ha, add_neg_cancel]))

@[reassoc (attr := simp)]
theorem pushout_inclusion_desc {M : AddCommGrpCat.{u}} {f : A ⟶ A'} {E : AbSES B A}
    (h₁ : A' ⟶ M) (h₂ : E.middle ⟶ M) (hcomm : f ≫ h₁ = E.inclusion ≫ h₂) :
    (pushout f E).inclusion ≫ pushoutDesc h₁ h₂ hcomm = h₁ := by
  ext a'
  simp [pushoutDesc, pushout]

@[reassoc (attr := simp)]
theorem pushoutInr_desc {M : AddCommGrpCat.{u}} {f : A ⟶ A'} {E : AbSES B A}
    (h₁ : A' ⟶ M) (h₂ : E.middle ⟶ M) (hcomm : f ≫ h₁ = E.inclusion ≫ h₂) :
    pushoutInr f E ≫ pushoutDesc h₁ h₂ hcomm = h₂ := by
  ext x
  simp [pushoutDesc, pushout, pushoutInr]

/-- Uniqueness for morphisms out of `(pushout f E).middle`. -/
theorem pushout_hom_ext {M : AddCommGrpCat.{u}} {f : A ⟶ A'} {E : AbSES B A}
    {u v : (pushout f E).middle ⟶ M}
    (hincl : (pushout f E).inclusion ≫ u = (pushout f E).inclusion ≫ v)
    (hinr : pushoutInr f E ≫ u = pushoutInr f E ≫ v) :
    u = v := by
  ext q
  obtain ⟨⟨a', x⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hsplit : (QuotientAddGroup.mk (a', x) : (pushout f E).middle) =
      (pushout f E).inclusion a' + pushoutInr f E x := by
    have hsum : (a', x) = (a', (0 : E.middle)) + ((0 : A'), x) := by simp
    change (QuotientAddGroup.mk' (pushoutRelSubgroup f E)) (a', x) =
      (QuotientAddGroup.mk' (pushoutRelSubgroup f E)) (a', (0 : E.middle)) +
        (QuotientAddGroup.mk' (pushoutRelSubgroup f E)) ((0 : A'), x)
    rw [hsum, map_add]
  rw [hsplit, map_add, map_add]
  congr 1
  · exact congrArg (fun g : A' ⟶ M ↦ g a') hincl
  · exact congrArg (fun g : E.middle ⟶ M ↦ g x) hinr

/-- Pushout preserves splitting of short exact sequences. -/
theorem pushout_splits_of_splits {f : A ⟶ A'} {E : AbSES B A} (hE : E.Splits) :
    (pushout f E).Splits := by
  obtain ⟨s, hs⟩ := hE
  refine ⟨s ≫ pushoutInr f E, ?_⟩
  rw [Category.assoc, pushoutInr_projection, hs]

/-- The pushout of the trivial short exact sequence splits. -/
theorem pushout_trivial_splits (B : AddCommGrpCat.{u}) (f : A ⟶ A') :
    (pushout f (AbSES.trivial B A)).Splits :=
  pushout_splits_of_splits AbSES.trivial_splits

/-- Path data comparing `pushout f (AbSES.trivial B A)` with `AbSES.trivial B A'`. -/
noncomputable def pushoutTrivialPathData (B : AddCommGrpCat.{u}) (f : A ⟶ A') :
    PathData (pushout f (AbSES.trivial B A)) (AbSES.trivial B A') where
  hom :=
    let h₁ : A' ⟶ (AbSES.trivial B A').middle := (AbSES.trivial B A').inclusion
    let h₂ : (AbSES.trivial B A).middle ⟶ (AbSES.trivial B A').middle :=
      biprod.fst ≫ f ≫ biprod.inl + biprod.snd ≫ biprod.inr
    pushoutDesc h₁ h₂ (by
      dsimp only [h₁, h₂]
      simp [Preadditive.comp_add])
  comm_left := pushout_inclusion_desc _ _ _
  comm_right := by
    apply pushout_hom_ext
    · rw [← Category.assoc, pushout_inclusion_desc]
      simp
    · rw [← Category.assoc, pushoutInr_desc, pushoutInr_projection]
      simp [Preadditive.add_comp]

/-- Canonical isomorphism `pushout f (AbSES.trivial B A) ≅ AbSES.trivial B A'`. -/
noncomputable def pushoutTrivialIso (B : AddCommGrpCat.{u}) (f : A ⟶ A') :
    pushout f (AbSES.trivial B A) ≅ AbSES.trivial B A' :=
  (pushoutTrivialPathData B f).toPathDataIso.toCatIso

end Pushout

section Functoriality

variable {B'' B' B A A' A'' : AddCommGrpCat.{u}}

/-- Underlying `PathData` for the functorial action of `pullback g` on morphisms. -/
def pullbackMapPathData (g : B' ⟶ B) {E F : AbSES B A} (p : E ⟶ F) :
    PathData (pullback g E) (pullback g F) where
  hom := pullbackLift (pullbackFst g E ≫ p.iso.hom) (pullback g E).projection (by simp)
  comm_left := by
    apply pullback_hom_ext <;> simp
  comm_right := pullbackLift_projection _ _ _

/-- Functorial action of `pullback g` on morphisms in `AbSES B A`. -/
noncomputable def pullbackMap (g : B' ⟶ B) {E F : AbSES B A} (p : E ⟶ F) :
    pullback g E ⟶ pullback g F :=
  (pullbackMapPathData g p).toPathDataIso

@[simp]
theorem pullbackMap_iso_hom (g : B' ⟶ B) {E F : AbSES B A} (p : E ⟶ F) :
    (pullbackMap g p).iso.hom =
      pullbackLift (pullbackFst g E ≫ p.iso.hom) (pullback g E).projection (by simp) :=
  (pullbackMapPathData g p).toPathDataIso_iso_hom

/-- Pullback along `g : B' ⟶ B` as a functor `AbSES B A ⥤ AbSES B' A`. -/
noncomputable def pullbackFunctor (g : B' ⟶ B) (A : AddCommGrpCat.{u}) :
    AbSES B A ⥤ AbSES B' A where
  obj := pullback g
  map := pullbackMap g
  map_id E := by
    apply PathDataIso.hom_ext
    apply pullback_hom_ext <;> simp
  map_comp p q := by
    apply PathDataIso.hom_ext
    apply pullback_hom_ext <;> simp

/-- Pullback along `g : B' ⟶ B` as a pointed functor between pointed groupoids of extensions. -/
noncomputable def pullbackPointedFunctor (g : B' ⟶ B) (A : AddCommGrpCat.{u}) :
    PointedFunctor (abSESPointedGroupoid B A) (abSESPointedGroupoid B' A) where
  toFunctor := pullbackFunctor g A
  mapPt := pullbackTrivialIso g A

/-- Underlying `PathData` for the functorial action of `pushout f` on morphisms. -/
def pushoutMapPathData (f : A ⟶ A') {E F : AbSES B A} (p : E ⟶ F) :
    PathData (pushout f E) (pushout f F) where
  hom := pushoutDesc (pushout f F).inclusion (p.iso.hom ≫ pushoutInr f F) (by simp)
  comm_left := pushout_inclusion_desc _ _ _
  comm_right := by
    apply pushout_hom_ext <;> simp

/-- Functorial action of `pushout f` on morphisms in `AbSES B A`. -/
noncomputable def pushoutMap (f : A ⟶ A') {E F : AbSES B A} (p : E ⟶ F) :
    pushout f E ⟶ pushout f F :=
  (pushoutMapPathData f p).toPathDataIso

@[simp]
theorem pushoutMap_iso_hom (f : A ⟶ A') {E F : AbSES B A} (p : E ⟶ F) :
    (pushoutMap f p).iso.hom =
      pushoutDesc (pushout f F).inclusion (p.iso.hom ≫ pushoutInr f F) (by simp) :=
  (pushoutMapPathData f p).toPathDataIso_iso_hom

/-- Pushout along `f : A ⟶ A'` as a functor `AbSES B A ⥤ AbSES B A'`. -/
noncomputable def pushoutFunctor (B : AddCommGrpCat.{u}) (f : A ⟶ A') :
    AbSES B A ⥤ AbSES B A' where
  obj := pushout f
  map := pushoutMap f
  map_id E := by
    apply PathDataIso.hom_ext
    apply pushout_hom_ext <;> simp
  map_comp p q := by
    apply PathDataIso.hom_ext
    apply pushout_hom_ext <;> simp

/-- Pushout along `f : A ⟶ A'` as a pointed functor between pointed groupoids of extensions. -/
noncomputable def pushoutPointedFunctor (B : AddCommGrpCat.{u}) (f : A ⟶ A') :
    PointedFunctor (abSESPointedGroupoid B A) (abSESPointedGroupoid B A') where
  toFunctor := pushoutFunctor B f
  mapPt := pushoutTrivialIso B f

/-- Underlying `PathData` for `pullbackIdIso`. -/
def pullbackIdPathData (E : AbSES B A) : PathData (pullback (𝟙 B) E) E where
  hom := pullbackFst (𝟙 B) E
  comm_left := pullbackFst_inclusion (𝟙 B) E
  comm_right := by
    rw [pullbackFst_projection, Category.comp_id]

/-- Canonical isomorphism `pullback (𝟙 B) E ≅ E`. -/
noncomputable def pullbackIdIso (E : AbSES B A) : pullback (𝟙 B) E ≅ E :=
  (pullbackIdPathData E).toPathDataIso.toCatIso

/-- Underlying `PathData` for `pullbackCompIso`. -/
def pullbackCompPathData (g₁ : B'' ⟶ B') (g₂ : B' ⟶ B) (E : AbSES B A) :
    PathData (pullback (g₁ ≫ g₂) E) (pullback g₁ (pullback g₂ E)) where
  hom := pullbackLift
    (pullbackLift (pullbackFst (g₁ ≫ g₂) E) ((pullback (g₁ ≫ g₂) E).projection ≫ g₁) (by simp))
    (pullback (g₁ ≫ g₂) E).projection (by simp)
  comm_left := by
    apply pullback_hom_ext
    · apply pullback_hom_ext
      · simp
      · simp only [Category.assoc, pullbackLift_fst_assoc, pullbackLift_projection,
          pullbackFst_inclusion_assoc, AbSES.inclusion_comp_projection]
        rw [← Category.assoc, AbSES.inclusion_comp_projection, Limits.zero_comp]
    · rw [Category.assoc, pullbackLift_projection, AbSES.inclusion_comp_projection,
        AbSES.inclusion_comp_projection]
  comm_right := pullbackLift_projection _ _ _

/-- Canonical isomorphism `pullback (g₁ ≫ g₂) E ≅ pullback g₁ (pullback g₂ E)`. -/
noncomputable def pullbackCompIso (g₁ : B'' ⟶ B') (g₂ : B' ⟶ B) (E : AbSES B A) :
    pullback (g₁ ≫ g₂) E ≅ pullback g₁ (pullback g₂ E) :=
  (pullbackCompPathData g₁ g₂ E).toPathDataIso.toCatIso

/-- Underlying `PathData` for `pullbackCongrIso`. -/
def pullbackCongrPathData {g₁ g₂ : B' ⟶ B} (h : g₁ = g₂) (E : AbSES B A) :
    PathData (pullback g₁ E) (pullback g₂ E) where
  hom := pullbackLift (pullbackFst g₁ E) (pullback g₁ E).projection (by subst h; simp)
  comm_left := by
    apply pullback_hom_ext <;> simp
  comm_right := pullbackLift_projection _ _ _

/-- Canonical isomorphism `pullback g₁ E ≅ pullback g₂ E` induced by an equality `g₁ = g₂`. -/
noncomputable def pullbackCongrIso {g₁ g₂ : B' ⟶ B} (h : g₁ = g₂) (E : AbSES B A) :
    pullback g₁ E ≅ pullback g₂ E :=
  (pullbackCongrPathData h E).toPathDataIso.toCatIso

/-- Underlying `PathData` for `pushoutIdIso`. -/
def pushoutIdPathData (E : AbSES B A) : PathData (pushout (𝟙 A) E) E where
  hom := pushoutDesc E.inclusion (𝟙 E.middle) (by simp)
  comm_left := pushout_inclusion_desc _ _ _
  comm_right := by
    apply pushout_hom_ext <;> simp

/-- Canonical isomorphism `pushout (𝟙 A) E ≅ E`. -/
noncomputable def pushoutIdIso (E : AbSES B A) : pushout (𝟙 A) E ≅ E :=
  (pushoutIdPathData E).toPathDataIso.toCatIso

/-- Underlying `PathData` for `pushoutCompIso`. -/
def pushoutCompPathData (f₁ : A ⟶ A') (f₂ : A' ⟶ A'') (E : AbSES B A) :
    PathData (pushout (f₁ ≫ f₂) E) (pushout f₂ (pushout f₁ E)) where
  hom := pushoutDesc (pushout f₂ (pushout f₁ E)).inclusion
    (pushoutInr f₁ E ≫ pushoutInr f₂ (pushout f₁ E)) (by simp)
  comm_left := pushout_inclusion_desc _ _ _
  comm_right := by
    apply pushout_hom_ext <;> simp

/-- Canonical isomorphism `pushout (f₁ ≫ f₂) E ≅ pushout f₂ (pushout f₁ E)`. -/
noncomputable def pushoutCompIso (f₁ : A ⟶ A') (f₂ : A' ⟶ A'') (E : AbSES B A) :
    pushout (f₁ ≫ f₂) E ≅ pushout f₂ (pushout f₁ E) :=
  (pushoutCompPathData f₁ f₂ E).toPathDataIso.toCatIso

/-- Underlying `PathData` for `pushoutCongrIso`. -/
def pushoutCongrPathData {f₁ f₂ : A ⟶ A'} (h : f₁ = f₂) (E : AbSES B A) :
    PathData (pushout f₁ E) (pushout f₂ E) := by
  subst h
  exact
    { hom := pushoutDesc (pushout f₁ E).inclusion (pushoutInr f₁ E) (by simp)
      comm_left := pushout_inclusion_desc _ _ _
      comm_right := by apply pushout_hom_ext <;> simp }

/-- Canonical isomorphism `pushout f₁ E ≅ pushout f₂ E` induced by an equality `f₁ = f₂`. -/
noncomputable def pushoutCongrIso {f₁ f₂ : A ⟶ A'} (h : f₁ = f₂) (E : AbSES B A) :
    pushout f₁ E ≅ pushout f₂ E :=
  (pushoutCongrPathData h E).toPathDataIso.toCatIso

/-- Natural isomorphism `pullbackFunctor (𝟙 B) A ≅ 𝟭 (AbSES B A)`. -/
noncomputable def pullbackIdNatIso (B A : AddCommGrpCat.{u}) :
    pullbackFunctor (𝟙 B) A ≅ 𝟭 (AbSES B A) :=
  NatIso.ofComponents pullbackIdIso fun {E F} p ↦ by
    apply PathDataIso.hom_ext
    simp [pullbackFunctor, pullbackIdIso, pullbackIdPathData]

/-- Natural isomorphism
`pullbackFunctor (g₁ ≫ g₂) A ≅ pullbackFunctor g₂ A ⋙ pullbackFunctor g₁ A`. -/
noncomputable def pullbackCompNatIso {B'' B' B : AddCommGrpCat.{u}} (g₁ : B'' ⟶ B')
    (g₂ : B' ⟶ B) (A : AddCommGrpCat.{u}) :
    pullbackFunctor (g₁ ≫ g₂) A ≅ pullbackFunctor g₂ A ⋙ pullbackFunctor g₁ A :=
  NatIso.ofComponents (pullbackCompIso g₁ g₂) fun {E F} p ↦ by
    apply PathDataIso.hom_ext
    apply pullback_hom_ext
    · apply pullback_hom_ext
      · simp [pullbackFunctor, pullbackCompIso, pullbackCompPathData]
      · simp [pullbackFunctor, pullbackCompIso, pullbackCompPathData]
    · simp [pullbackFunctor, pullbackCompIso, pullbackCompPathData]

/-- Natural isomorphism `pushoutFunctor B (𝟙 A) ≅ 𝟭 (AbSES B A)`. -/
noncomputable def pushoutIdNatIso (B A : AddCommGrpCat.{u}) :
    pushoutFunctor B (𝟙 A) ≅ 𝟭 (AbSES B A) :=
  NatIso.ofComponents pushoutIdIso fun {E F} p ↦ by
    apply PathDataIso.hom_ext
    apply pushout_hom_ext <;> simp [pushoutFunctor, pushoutIdIso, pushoutIdPathData]

/-- Natural isomorphism
`pushoutFunctor B (f₁ ≫ f₂) ≅ pushoutFunctor B f₁ ⋙ pushoutFunctor B f₂`. -/
noncomputable def pushoutCompNatIso (B : AddCommGrpCat.{u}) {A A' A'' : AddCommGrpCat.{u}}
    (f₁ : A ⟶ A') (f₂ : A' ⟶ A'') :
    pushoutFunctor B (f₁ ≫ f₂) ≅ pushoutFunctor B f₁ ⋙ pushoutFunctor B f₂ :=
  NatIso.ofComponents (pushoutCompIso f₁ f₂) fun {E F} p ↦ by
    apply PathDataIso.hom_ext
    apply pushout_hom_ext <;> simp [pushoutFunctor, pushoutCompIso, pushoutCompPathData]

/-- `pullbackIdIso` at the trivial extension coincides with `pullbackTrivialIso (𝟙 B) A`. -/
theorem pullbackIdIso_trivial (B A : AddCommGrpCat.{u}) :
    (pullbackIdIso (AbSES.trivial B A)).hom = (pullbackTrivialIso (𝟙 B) A).hom := by
  have hid :
      (pullbackTrivialIso (𝟙 B) A).inv ≫ (pullbackIdIso (AbSES.trivial B A)).hom =
        𝟙 (AbSES.trivial B A) := by
    apply PathDataIso.hom_ext
    have hinv :
        (pullbackTrivialIso (𝟙 B) A).inv.iso.hom =
          (pullbackTrivialInvPathData (𝟙 B) A).hom :=
      (pullbackTrivialInvPathData (𝟙 B) A).toPathDataIso_iso_hom
    change
      (pullbackTrivialIso (𝟙 B) A).inv.iso.hom ≫
          (pullbackIdIso (AbSES.trivial B A)).hom.iso.hom =
        𝟙 (AbSES.trivial B A).middle
    rw [hinv]
    dsimp only [pullbackTrivialInvPathData, pullbackIdIso, pullbackIdPathData,
      PathDataIso.toCatIso]
    rw [PathData.toPathDataIso_iso_hom, pullbackLift_fst]
    apply biprod.hom_ext' <;> simp
  calc
    (pullbackIdIso (AbSES.trivial B A)).hom
        = ((pullbackTrivialIso (𝟙 B) A).hom ≫ (pullbackTrivialIso (𝟙 B) A).inv) ≫
            (pullbackIdIso (AbSES.trivial B A)).hom := by
          rw [Iso.hom_inv_id, Category.id_comp]
    _ = (pullbackTrivialIso (𝟙 B) A).hom ≫
          ((pullbackTrivialIso (𝟙 B) A).inv ≫ (pullbackIdIso (AbSES.trivial B A)).hom) := by
          rw [Category.assoc]
    _ = (pullbackTrivialIso (𝟙 B) A).hom := by
          rw [hid, Category.comp_id]

/-- `pullbackCompIso` preserves the basepoint trivializations `pullbackTrivialIso`. -/
theorem pullbackCompIso_trivial {B'' B' B A : AddCommGrpCat.{u}}
    (g₁ : B'' ⟶ B') (g₂ : B' ⟶ B) :
    (pullbackCompIso g₁ g₂ (AbSES.trivial B A)).hom ≫
        pullbackMap g₁ (pullbackTrivialIso g₂ A).hom ≫ (pullbackTrivialIso g₁ A).hom =
      (pullbackTrivialIso (g₁ ≫ g₂) A).hom := by
  let trivMap : ∀ {C D : AddCommGrpCat.{u}} (g : C ⟶ D),
      (AbSES.trivial C A).middle ⟶ (AbSES.trivial D A).middle := fun g ↦
    biprod.fst ≫ biprod.inl + biprod.snd ≫ g ≫ biprod.inr
  have hinv : ∀ {C D : AddCommGrpCat.{u}} (g : C ⟶ D),
      (pullbackTrivialIso g A).inv.iso.hom = (pullbackTrivialInvPathData g A).hom :=
    fun g ↦ (pullbackTrivialInvPathData g A).toPathDataIso_iso_hom
  have hfst : ∀ {C D : AddCommGrpCat.{u}} (g : C ⟶ D),
      (pullbackTrivialInvPathData g A).hom ≫ pullbackFst g (AbSES.trivial D A) = trivMap g :=
    fun g ↦ by dsimp only [pullbackTrivialInvPathData, trivMap]; exact pullbackLift_fst _ _ _
  have hproj : ∀ {C D : AddCommGrpCat.{u}} (g : C ⟶ D),
      (pullbackTrivialInvPathData g A).hom ≫ (pullback g (AbSES.trivial D A)).projection =
        (AbSES.trivial C A).projection :=
    fun g ↦ by dsimp only [pullbackTrivialInvPathData]; exact pullbackLift_projection _ _ _
  have hcomp_fst_fst :
      (pullbackCompIso g₁ g₂ (AbSES.trivial B A)).hom.iso.hom ≫
          pullbackFst g₁ (pullback g₂ (AbSES.trivial B A)) ≫
          pullbackFst g₂ (AbSES.trivial B A) =
        pullbackFst (g₁ ≫ g₂) (AbSES.trivial B A) := by
    dsimp only [pullbackCompIso, pullbackCompPathData, PathDataIso.toCatIso]
    rw [PathData.toPathDataIso_iso_hom, ← Category.assoc, pullbackLift_fst, pullbackLift_fst]
  have hcomp_fst_proj :
      (pullbackCompIso g₁ g₂ (AbSES.trivial B A)).hom.iso.hom ≫
          pullbackFst g₁ (pullback g₂ (AbSES.trivial B A)) ≫
          (pullback g₂ (AbSES.trivial B A)).projection =
        (pullback (g₁ ≫ g₂) (AbSES.trivial B A)).projection ≫ g₁ := by
    dsimp only [pullbackCompIso, pullbackCompPathData, PathDataIso.toCatIso]
    rw [PathData.toPathDataIso_iso_hom, ← Category.assoc, pullbackLift_fst,
      pullbackLift_projection]
  have hcomp_proj :
      (pullbackCompIso g₁ g₂ (AbSES.trivial B A)).hom.iso.hom ≫
          (pullback g₁ (pullback g₂ (AbSES.trivial B A))).projection =
        (pullback (g₁ ≫ g₂) (AbSES.trivial B A)).projection := by
    dsimp only [pullbackCompIso, pullbackCompPathData, PathDataIso.toCatIso]
    rw [PathData.toPathDataIso_iso_hom, pullbackLift_projection]
  have hmain :
      (pullbackTrivialIso (g₁ ≫ g₂) A).inv ≫
          (pullbackCompIso g₁ g₂ (AbSES.trivial B A)).hom =
        (pullbackTrivialIso g₁ A).inv ≫ pullbackMap g₁ (pullbackTrivialIso g₂ A).inv := by
    apply PathDataIso.hom_ext
    change (pullbackTrivialIso (g₁ ≫ g₂) A).inv.iso.hom ≫
          (pullbackCompIso g₁ g₂ (AbSES.trivial B A)).hom.iso.hom =
        (pullbackTrivialIso g₁ A).inv.iso.hom ≫
          (pullbackMap g₁ (pullbackTrivialIso g₂ A).inv).iso.hom
    rw [hinv (g₁ ≫ g₂), hinv g₁]
    apply pullback_hom_ext
    · apply pullback_hom_ext
      · rw [Category.assoc, Category.assoc, hcomp_fst_fst, hfst (g₁ ≫ g₂), Category.assoc,
          Category.assoc, ← Category.assoc _ (pullbackFst g₁ _), pullbackMap_iso_hom,
          pullbackLift_fst, Category.assoc (pullbackFst g₁ _), hinv g₂, hfst g₂,
          ← Category.assoc, hfst g₁]
        apply biprod.hom_ext' <;> simp [trivMap, Preadditive.comp_add, Preadditive.add_comp]
      · rw [Category.assoc, Category.assoc, hcomp_fst_proj, ← Category.assoc, hproj (g₁ ≫ g₂),
          Category.assoc, Category.assoc, ← Category.assoc _ (pullbackFst g₁ _),
          pullbackMap_iso_hom, pullbackLift_fst, Category.assoc (pullbackFst g₁ _), hinv g₂,
          hproj g₂, ← Category.assoc, hfst g₁]
        apply biprod.hom_ext' <;> simp [trivMap, Preadditive.add_comp]
    · rw [Category.assoc, hcomp_proj, hproj (g₁ ≫ g₂), Category.assoc, pullbackMap_iso_hom,
        pullbackLift_projection, hproj g₁]
  have hm_inv :
      pullbackMap g₁ (pullbackTrivialIso g₂ A).inv ≫
          pullbackMap g₁ (pullbackTrivialIso g₂ A).hom =
        𝟙 (pullback g₁ (AbSES.trivial B' A)) := by
    change (pullbackFunctor g₁ A).map (pullbackTrivialIso g₂ A).inv ≫
          (pullbackFunctor g₁ A).map (pullbackTrivialIso g₂ A).hom =
        𝟙 ((pullbackFunctor g₁ A).obj (AbSES.trivial B' A))
    rw [← (pullbackFunctor g₁ A).map_comp, Iso.inv_hom_id, (pullbackFunctor g₁ A).map_id]
  have hid :
      (pullbackTrivialIso (g₁ ≫ g₂) A).inv ≫
          (pullbackCompIso g₁ g₂ (AbSES.trivial B A)).hom ≫
          pullbackMap g₁ (pullbackTrivialIso g₂ A).hom ≫ (pullbackTrivialIso g₁ A).hom =
        𝟙 (AbSES.trivial B'' A) := by
    rw [← Category.assoc, hmain, Category.assoc, ← Category.assoc (pullbackMap _ _), hm_inv,
      Category.id_comp, Iso.inv_hom_id]
  rw [← Category.id_comp ((pullbackCompIso g₁ g₂ (AbSES.trivial B A)).hom ≫ _),
    ← Iso.hom_inv_id (pullbackTrivialIso (g₁ ≫ g₂) A), Category.assoc, hid, Category.comp_id]

/-- `pullbackCongrIso` preserves the basepoint trivializations `pullbackTrivialIso`. -/
theorem pullbackCongrIso_trivial {B' B A : AddCommGrpCat.{u}} {g₁ g₂ : B' ⟶ B} (h : g₁ = g₂) :
    (pullbackCongrIso h (AbSES.trivial B A)).hom ≫ (pullbackTrivialIso g₂ A).hom =
      (pullbackTrivialIso g₁ A).hom := by
  subst h
  have hid :
      (pullbackCongrIso rfl (AbSES.trivial B A)).hom = 𝟙 (pullback g₁ (AbSES.trivial B A)) := by
    apply PathDataIso.hom_ext
    apply pullback_hom_ext
    · dsimp only [pullbackCongrIso, pullbackCongrPathData, PathDataIso.toCatIso]
      rw [PathData.toPathDataIso_iso_hom, abSES_id_iso, Iso.refl_hom, pullbackLift_fst,
        Category.id_comp]
    · dsimp only [pullbackCongrIso, pullbackCongrPathData, PathDataIso.toCatIso]
      rw [PathData.toPathDataIso_iso_hom, abSES_id_iso, Iso.refl_hom, pullbackLift_projection,
        Category.id_comp]
  rw [hid, Category.id_comp]

/-- `pushoutIdIso` at the trivial extension coincides with `pushoutTrivialIso B (𝟙 A)`. -/
theorem pushoutIdIso_trivial (B A : AddCommGrpCat.{u}) :
    (pushoutIdIso (AbSES.trivial B A)).hom = (pushoutTrivialIso B (𝟙 A)).hom := by
  apply PathDataIso.hom_ext
  apply pushout_hom_ext
  · dsimp only [pushoutIdIso, pushoutIdPathData, pushoutTrivialIso, pushoutTrivialPathData,
      PathDataIso.toCatIso]
    rw [PathData.toPathDataIso_iso_hom, PathData.toPathDataIso_iso_hom, pushout_inclusion_desc,
      pushout_inclusion_desc]
  · dsimp only [pushoutIdIso, pushoutIdPathData, pushoutTrivialIso, pushoutTrivialPathData,
      PathDataIso.toCatIso]
    rw [PathData.toPathDataIso_iso_hom, PathData.toPathDataIso_iso_hom, pushoutInr_desc,
      pushoutInr_desc]
    apply biprod.hom_ext' <;> simp

/-- `pushoutCompIso` preserves the basepoint trivializations `pushoutTrivialIso`. -/
theorem pushoutCompIso_trivial {B A A' A'' : AddCommGrpCat.{u}}
    (f₁ : A ⟶ A') (f₂ : A' ⟶ A'') :
    (pushoutCompIso f₁ f₂ (AbSES.trivial B A)).hom ≫
        pushoutMap f₂ (pushoutTrivialIso B f₁).hom ≫ (pushoutTrivialIso B f₂).hom =
      (pushoutTrivialIso B (f₁ ≫ f₂)).hom := by
  let trivMap : ∀ {C D : AddCommGrpCat.{u}} (f : C ⟶ D),
      (AbSES.trivial B C).middle ⟶ (AbSES.trivial B D).middle := fun f ↦
    biprod.fst ≫ f ≫ biprod.inl + biprod.snd ≫ biprod.inr
  have hincl : ∀ {C D : AddCommGrpCat.{u}} (f : C ⟶ D),
      (pushout f (AbSES.trivial B C)).inclusion ≫ (pushoutTrivialIso B f).hom.iso.hom =
        (AbSES.trivial B D).inclusion := fun f ↦ by
    dsimp only [pushoutTrivialIso, PathDataIso.toCatIso]
    rw [PathData.toPathDataIso_iso_hom]
    dsimp only [pushoutTrivialPathData]
    exact pushout_inclusion_desc _ _ _
  have hinr : ∀ {C D : AddCommGrpCat.{u}} (f : C ⟶ D),
      pushoutInr f (AbSES.trivial B C) ≫ (pushoutTrivialIso B f).hom.iso.hom = trivMap f :=
    fun f ↦ by
      dsimp only [pushoutTrivialIso, PathDataIso.toCatIso]
      rw [PathData.toPathDataIso_iso_hom]
      dsimp only [pushoutTrivialPathData, trivMap]
      exact pushoutInr_desc _ _ _
  have hcomp_incl :
      (pushout (f₁ ≫ f₂) (AbSES.trivial B A)).inclusion ≫
          (pushoutCompIso f₁ f₂ (AbSES.trivial B A)).hom.iso.hom =
        (pushout f₂ (pushout f₁ (AbSES.trivial B A))).inclusion := by
    dsimp only [pushoutCompIso, PathDataIso.toCatIso]
    rw [PathData.toPathDataIso_iso_hom]
    dsimp only [pushoutCompPathData]
    exact pushout_inclusion_desc _ _ _
  have hcomp_inr :
      pushoutInr (f₁ ≫ f₂) (AbSES.trivial B A) ≫
          (pushoutCompIso f₁ f₂ (AbSES.trivial B A)).hom.iso.hom =
        pushoutInr f₁ (AbSES.trivial B A) ≫ pushoutInr f₂ (pushout f₁ (AbSES.trivial B A)) := by
    dsimp only [pushoutCompIso, PathDataIso.toCatIso]
    rw [PathData.toPathDataIso_iso_hom]
    dsimp only [pushoutCompPathData]
    exact pushoutInr_desc _ _ _
  apply PathDataIso.hom_ext
  apply pushout_hom_ext
  · simp only [abSES_comp_iso, Iso.trans_hom]
    rw [← Category.assoc, ← Category.assoc, hcomp_incl, pushoutMap_iso_hom,
      pushout_inclusion_desc, hincl f₂, hincl (f₁ ≫ f₂)]
  · simp only [abSES_comp_iso, Iso.trans_hom]
    rw [← Category.assoc, ← Category.assoc, hcomp_inr, Category.assoc (pushoutInr f₁ _),
      pushoutMap_iso_hom, pushoutInr_desc, ← Category.assoc (pushoutInr f₁ _), hinr f₁,
      Category.assoc, hinr f₂, hinr (f₁ ≫ f₂)]
    apply biprod.hom_ext' <;> simp [trivMap, Preadditive.comp_add, Preadditive.add_comp]

/-- `pushoutCongrIso` preserves the basepoint trivializations `pushoutTrivialIso`. -/
theorem pushoutCongrIso_trivial {B A A' : AddCommGrpCat.{u}} {f₁ f₂ : A ⟶ A'} (h : f₁ = f₂) :
    (pushoutCongrIso h (AbSES.trivial B A)).hom ≫ (pushoutTrivialIso B f₂).hom =
      (pushoutTrivialIso B f₁).hom := by
  subst h
  have hid :
      (pushoutCongrIso rfl (AbSES.trivial B A)).hom = 𝟙 (pushout f₁ (AbSES.trivial B A)) := by
    apply PathDataIso.hom_ext
    apply pushout_hom_ext
    · dsimp only [pushoutCongrIso, pushoutCongrPathData, PathDataIso.toCatIso]
      rw [PathData.toPathDataIso_iso_hom, abSES_id_iso, Iso.refl_hom, pushout_inclusion_desc,
        Category.comp_id]
    · dsimp only [pushoutCongrIso, pushoutCongrPathData, PathDataIso.toCatIso]
      rw [PathData.toPathDataIso_iso_hom, abSES_id_iso, Iso.refl_hom, pushoutInr_desc,
        Category.comp_id]
  rw [hid, Category.id_comp]

end Functoriality

section CharacterisationAndBifunctor

variable {B' B A A' : AddCommGrpCat.{u}}

/-- Underlying `PathData` for `pullbackCharacterisationIso`. -/
def pullbackCharacterisationPathData {E' : AbSES B' A} {E : AbSES B A} {g : B' ⟶ B}
    (φ : E'.middle ⟶ E.middle) (hleft : E'.inclusion ≫ φ = E.inclusion)
    (hright : φ ≫ E.projection = E'.projection ≫ g) :
    PathData E' (pullback g E) where
  hom := pullbackLift φ E'.projection hright
  comm_left := by
    apply pullback_hom_ext <;> simp [hleft]
  comm_right := pullbackLift_projection _ _ _

/-- Characterization of pullbacks: a morphism of short exact sequences from `E'` to `E` with
identity on `A` and `g : B' ⟶ B` on the quotient induces `E' ≅ pullback g E`. -/
noncomputable def pullbackCharacterisationIso {E' : AbSES B' A} {E : AbSES B A} {g : B' ⟶ B}
    (φ : E'.middle ⟶ E.middle) (hleft : E'.inclusion ≫ φ = E.inclusion)
    (hright : φ ≫ E.projection = E'.projection ≫ g) :
    E' ≅ pullback g E :=
  (pullbackCharacterisationPathData φ hleft hright).toPathDataIso.toCatIso

/-- Characterization of pullbacks with an explicit homomorphism `α : A ⟶ A` equal to `𝟙 A` on the
left vertical arrow. -/
noncomputable def pullbackCharacterisationIsoOfEq {E' : AbSES B' A} {E : AbSES B A} {g : B' ⟶ B}
    (α : A ⟶ A) (hα : α = 𝟙 A) (φ : E'.middle ⟶ E.middle)
    (hleft : E'.inclusion ≫ φ = α ≫ E.inclusion)
    (hright : φ ≫ E.projection = E'.projection ≫ g) :
    E' ≅ pullback g E :=
  pullbackCharacterisationIso φ (by rw [hleft, hα, Category.id_comp]) hright

/-- Underlying `PathData` for `pushoutCharacterisationIso`. -/
def pushoutCharacterisationPathData {E : AbSES B A} {E' : AbSES B A'} {f : A ⟶ A'}
    (φ : E.middle ⟶ E'.middle) (hleft : E.inclusion ≫ φ = f ≫ E'.inclusion)
    (hright : φ ≫ E'.projection = E.projection) :
    PathData (pushout f E) E' where
  hom := pushoutDesc E'.inclusion φ hleft.symm
  comm_left := pushout_inclusion_desc _ _ _
  comm_right := by
    apply pushout_hom_ext <;> simp [hright]

/-- Characterization of pushouts: a morphism of short exact sequences from `E` to `E'` with
`f : A ⟶ A'` on the kernel and identity on `B` induces `pushout f E ≅ E'`. -/
noncomputable def pushoutCharacterisationIso {E : AbSES B A} {E' : AbSES B A'} {f : A ⟶ A'}
    (φ : E.middle ⟶ E'.middle) (hleft : E.inclusion ≫ φ = f ≫ E'.inclusion)
    (hright : φ ≫ E'.projection = E.projection) :
    pushout f E ≅ E' :=
  (pushoutCharacterisationPathData φ hleft hright).toPathDataIso.toCatIso

/-- Characterization of pushouts with an explicit homomorphism `β : B ⟶ B` equal to `𝟙 B` on the
right vertical arrow. -/
noncomputable def pushoutCharacterisationIsoOfEq {E : AbSES B A} {E' : AbSES B A'} {f : A ⟶ A'}
    (β : B ⟶ B) (hβ : β = 𝟙 B) (φ : E.middle ⟶ E'.middle)
    (hleft : E.inclusion ≫ φ = f ≫ E'.inclusion)
    (hright : φ ≫ E'.projection = E.projection ≫ β) :
    pushout f E ≅ E' :=
  pushoutCharacterisationIso φ hleft (by rw [hright, hβ, Category.comp_id])

/-- Any morphism of short exact sequences from `E : AbSES B' A` to `F : AbSES B A'` over
`f : A ⟶ A'` and `g : B' ⟶ B` induces an isomorphism `pushout f E ≅ pullback g F`. -/
noncomputable def pushoutPullbackIsoOfSquare {E : AbSES B' A} {F : AbSES B A'}
    {f : A ⟶ A'} {g : B' ⟶ B} (φ : E.middle ⟶ F.middle)
    (hleft : E.inclusion ≫ φ = f ≫ F.inclusion)
    (hright : φ ≫ F.projection = E.projection ≫ g) :
    pushout f E ≅ pullback g F :=
  pullbackCharacterisationIso (pushoutDesc F.inclusion φ hleft.symm)
    (pushout_inclusion_desc _ _ _)
    (by
      apply pushout_hom_ext
      · simp only [← Category.assoc, pushout_inclusion_desc, AbSES.inclusion_comp_projection,
          Limits.zero_comp]
      · simp [hright])

/-- Bifunctor interchange isomorphism `pushout f (pullback g E) ≅ pullback g (pushout f E)`. -/
noncomputable def pushoutPullbackIso (f : A ⟶ A') (g : B' ⟶ B) (E : AbSES B A) :
    pushout f (pullback g E) ≅ pullback g (pushout f E) :=
  pushoutPullbackIsoOfSquare (pullbackFst g E ≫ pushoutInr f E) (by simp) (by simp)

/-- Natural isomorphism witnessing the bifunctor interchange
`pullbackFunctor g A ⋙ pushoutFunctor B' f ≅ pushoutFunctor B f ⋙ pullbackFunctor g A'`. -/
noncomputable def pushoutPullbackNatIso (f : A ⟶ A') (g : B' ⟶ B) :
    pullbackFunctor g A ⋙ pushoutFunctor B' f ≅
      pushoutFunctor B f ⋙ pullbackFunctor g A' :=
  NatIso.ofComponents (pushoutPullbackIso f g) fun {E F} p ↦ by
    apply PathDataIso.hom_ext
    apply pushout_hom_ext
    · apply pullback_hom_ext <;> simp [pullbackFunctor, pushoutFunctor]
    · apply pullback_hom_ext
      · simp [pullbackFunctor, pushoutFunctor, pushoutPullbackIso,
          pushoutPullbackIsoOfSquare, pullbackCharacterisationIso,
          pullbackCharacterisationPathData]
      · simp [pullbackFunctor, pushoutFunctor, pushoutPullbackIso,
          pushoutPullbackIsoOfSquare, pullbackCharacterisationIso,
          pullbackCharacterisationPathData]

/-- Contravariant action of `g : B' ⟶ B` on `Ext1 B A → Ext1 B' A`. -/
noncomputable def pullbackExt1 (g : B' ⟶ B) : Ext1 B A → Ext1 B' A :=
  pi0Map (pullbackPointedFunctor g A)

/-- Covariant action of `f : A ⟶ A'` on `Ext1 B A → Ext1 B A'`. -/
noncomputable def pushoutExt1 (f : A ⟶ A') : Ext1 B A → Ext1 B A' :=
  pi0Map (pushoutPointedFunctor B f)

@[simp]
theorem pullbackExt1_mk (g : B' ⟶ B) (E : AbSES B A) :
    pullbackExt1 g (Ext1.mk E) = Ext1.mk (pullback g E) :=
  rfl

@[simp]
theorem pushoutExt1_mk (f : A ⟶ A') (E : AbSES B A) :
    pushoutExt1 f (Ext1.mk E) = Ext1.mk (pushout f E) :=
  rfl

@[simp]
theorem pullbackExt1_pt (g : B' ⟶ B) :
    pullbackExt1 g (Ext1.pt B A) = Ext1.pt B' A :=
  pi0Map_pt (pullbackPointedFunctor g A)

@[simp]
theorem pushoutExt1_pt (f : A ⟶ A') :
    pushoutExt1 f (Ext1.pt B A) = Ext1.pt B A' :=
  pi0Map_pt (pushoutPointedFunctor B f)

@[simp]
theorem pullbackExt1_id (x : Ext1 B A) :
    pullbackExt1 (𝟙 B) x = x := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  exact Ext1.mk_eq_mk_iff.mpr ⟨(pullbackIdIso E).hom⟩

@[simp]
theorem pullbackExt1_comp {B'' : AddCommGrpCat.{u}} (g₁ : B'' ⟶ B') (g₂ : B' ⟶ B)
    (x : Ext1 B A) :
    pullbackExt1 (g₁ ≫ g₂) x = pullbackExt1 g₁ (pullbackExt1 g₂ x) := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  exact Ext1.mk_eq_mk_iff.mpr ⟨(pullbackCompIso g₁ g₂ E).hom⟩

@[simp]
theorem pushoutExt1_id (x : Ext1 B A) :
    pushoutExt1 (𝟙 A) x = x := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  exact Ext1.mk_eq_mk_iff.mpr ⟨(pushoutIdIso E).hom⟩

@[simp]
theorem pushoutExt1_comp {A'' : AddCommGrpCat.{u}} (f₁ : A ⟶ A') (f₂ : A' ⟶ A'')
    (x : Ext1 B A) :
    pushoutExt1 (f₁ ≫ f₂) x = pushoutExt1 f₂ (pushoutExt1 f₁ x) := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  exact Ext1.mk_eq_mk_iff.mpr ⟨(pushoutCompIso f₁ f₂ E).hom⟩

@[simp]
theorem pushoutExt1_pullbackExt1 (f : A ⟶ A') (g : B' ⟶ B) (x : Ext1 B A) :
    pushoutExt1 f (pullbackExt1 g x) = pullbackExt1 g (pushoutExt1 f x) := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  exact Ext1.mk_eq_mk_iff.mpr ⟨(pushoutPullbackIso f g E).hom⟩

/-- Any morphism of short exact sequences from `E : AbSES B' A` to `F : AbSES B A'` over
`f : A ⟶ A'` and `g : B' ⟶ B` yields `pushoutExt1 f (Ext1.mk E) = pullbackExt1 g (Ext1.mk F)`. -/
theorem pushoutExt1_eq_pullbackExt1_of_square {E : AbSES B' A} {F : AbSES B A'}
    {f : A ⟶ A'} {g : B' ⟶ B} (φ : E.middle ⟶ F.middle)
    (hleft : E.inclusion ≫ φ = f ≫ F.inclusion)
    (hright : φ ≫ F.projection = E.projection ≫ g) :
    pushoutExt1 f (Ext1.mk E) = pullbackExt1 g (Ext1.mk F) :=
  Ext1.mk_eq_mk_iff.mpr ⟨(pushoutPullbackIsoOfSquare φ hleft hright).hom⟩

/-- Congruence for `pullbackExt1` along equal homomorphisms. -/
theorem pullbackExt1_congr {g₁ g₂ : B' ⟶ B} (h : g₁ = g₂) (x : Ext1 B A) :
    pullbackExt1 g₁ x = pullbackExt1 g₂ x :=
  h ▸ rfl

/-- Congruence for `pushoutExt1` along equal homomorphisms. -/
theorem pushoutExt1_congr {f₁ f₂ : A ⟶ A'} (h : f₁ = f₂) (x : Ext1 B A) :
    pushoutExt1 f₁ x = pushoutExt1 f₂ x :=
  h ▸ rfl

end CharacterisationAndBifunctor

section RetakhNaturality

/-- Naturality of `retakhForward` under pullback along `g : B' ⟶ B`. -/
theorem pi1Map_pullback_retakhForward {B' B : AddCommGrpCat.{u}} (g : B' ⟶ B)
    (A : AddCommGrpCat.{u}) (φ : B ⟶ A) :
    pi1Map (pullbackPointedFunctor g A) (retakhForward φ) = retakhForward (g ≫ φ) := by
  apply pi1.ext
  apply PathDataIso.hom_ext
  have hinv : (pullbackTrivialIso g A).inv.iso.hom = (pullbackTrivialInvPathData g A).hom :=
    (pullbackTrivialInvPathData g A).toPathDataIso_iso_hom
  let h₁ : (AbSES.trivial B' A).middle ⟶ (AbSES.trivial B A).middle :=
    biprod.fst ≫ biprod.inl + biprod.snd ≫ g ≫ biprod.inr
  let r₁ : (AbSES.trivial B' A).middle ⟶ (AbSES.trivial B' A).middle := retakhForwardHom (g ≫ φ)
  let r₂ : (AbSES.trivial B A).middle ⟶ (AbSES.trivial B A).middle := retakhForwardHom φ
  have hfst_triv :
      (pullbackTrivialInvPathData g A).hom ≫ pullbackFst g (AbSES.trivial B A) = h₁ := by
    dsimp only [pullbackTrivialInvPathData, h₁]
    exact pullbackLift_fst _ _ _
  have hproj_triv :
      (pullbackTrivialInvPathData g A).hom ≫ (pullback g (AbSES.trivial B A)).projection =
        (AbSES.trivial B' A).projection := by
    dsimp only [pullbackTrivialInvPathData]
    exact pullbackLift_projection _ _ _
  have hbiprod : h₁ ≫ r₂ = r₁ ≫ h₁ := by
    change (biprod.fst ≫ biprod.inl + biprod.snd ≫ g ≫ biprod.inr) ≫
        (𝟙 (A ⊞ B) + biprod.snd ≫ φ ≫ biprod.inl) =
      (𝟙 (A ⊞ B') + biprod.snd ≫ (g ≫ φ) ≫ biprod.inl) ≫
        (biprod.fst ≫ biprod.inl + biprod.snd ≫ g ≫ biprod.inr)
    apply biprod.hom_ext' <;> simp [Preadditive.comp_add, Preadditive.add_comp, add_comm]
  have hconj :
      (pullbackTrivialIso g A).inv.iso.hom ≫
          (pullbackMap g (retakhForwardPathDataIso φ)).iso.hom =
        r₁ ≫ (pullbackTrivialIso g A).inv.iso.hom := by
    rw [hinv]
    apply pullback_hom_ext
    · calc
        ((pullbackTrivialInvPathData g A).hom ≫
            (pullbackMap g (retakhForwardPathDataIso φ)).iso.hom) ≫
            pullbackFst g (AbSES.trivial B A)
            = ((pullbackTrivialInvPathData g A).hom ≫
                pullbackFst g (AbSES.trivial B A)) ≫ r₂ := by
              rw [Category.assoc, pullbackMap_iso_hom, pullbackLift_fst, ← Category.assoc]
              rfl
        _ = h₁ ≫ r₂ := by rw [hfst_triv]
        _ = r₁ ≫ h₁ := hbiprod
        _ = (r₁ ≫ (pullbackTrivialInvPathData g A).hom) ≫
              pullbackFst g (AbSES.trivial B A) := by
              rw [Category.assoc, hfst_triv]
    · calc
        ((pullbackTrivialInvPathData g A).hom ≫
            (pullbackMap g (retakhForwardPathDataIso φ)).iso.hom) ≫
            (pullback g (AbSES.trivial B A)).projection
            = (AbSES.trivial B' A).projection := by
              rw [Category.assoc, pullbackMap_iso_hom, pullbackLift_projection, hproj_triv]
        _ = r₁ ≫ (AbSES.trivial B' A).projection :=
              (retakhForwardHom_snd (g ≫ φ)).symm
        _ = (r₁ ≫ (pullbackTrivialInvPathData g A).hom) ≫
              (pullback g (AbSES.trivial B A)).projection := by
              rw [Category.assoc, hproj_triv]
  have hid :
      (pullbackTrivialIso g A).inv.iso.hom ≫ (pullbackTrivialIso g A).hom.iso.hom =
        𝟙 (AbSES.trivial B' A).middle :=
    congrArg (fun q : PathDataIso (AbSES.trivial B' A) (AbSES.trivial B' A) ↦ q.iso.hom)
      (pullbackTrivialIso g A).inv_hom_id
  have hpi1 :
      (pi1.toHom (pi1Map (pullbackPointedFunctor g A) (retakhForward φ))).iso.hom =
        (pullbackTrivialIso g A).inv.iso.hom ≫
          (pullbackMap g (retakhForwardPathDataIso φ)).iso.hom ≫
          (pullbackTrivialIso g A).hom.iso.hom :=
    congrArg (fun q : PathDataIso (AbSES.trivial B' A) (AbSES.trivial B' A) ↦ q.iso.hom)
      (pi1Map_toHom (pullbackPointedFunctor g A) (retakhForward φ))
  change (pi1.toHom (pi1Map (pullbackPointedFunctor g A) (retakhForward φ))).iso.hom = r₁
  rw [hpi1, ← Category.assoc, hconj]
  change (r₁ ≫ (pullbackTrivialIso g A).inv.iso.hom) ≫
      (pullbackTrivialIso g A).hom.iso.hom = r₁
  rw [Category.assoc r₁, hid, Category.comp_id]

/-- Naturality of `retakhBackward` under pullback along `g : B' ⟶ B`. -/
theorem retakhBackward_pi1Map_pullback {B' B A : AddCommGrpCat.{u}} (g : B' ⟶ B)
    (γ : pi1 (abSESPointedGroupoid B A)) :
    retakhBackward (pi1Map (pullbackPointedFunctor g A) γ) = g ≫ retakhBackward γ := by
  let φ : B ⟶ A := retakhBackward γ
  have hγ : γ = retakhForward φ := (retakhForward_retakhBackward γ).symm
  rw [hγ, pi1Map_pullback_retakhForward, retakhBackward_retakhForward,
    retakhBackward_retakhForward]

/-- Naturality of `retakhForward` under pushout along `f : A ⟶ A'`. -/
theorem pi1Map_pushout_retakhForward (B : AddCommGrpCat.{u}) {A A' : AddCommGrpCat.{u}}
    (f : A ⟶ A') (φ : B ⟶ A) :
    pi1Map (pushoutPointedFunctor B f) (retakhForward φ) = retakhForward (φ ≫ f) := by
  apply pi1.ext
  apply PathDataIso.hom_ext
  have hhom : (pushoutTrivialIso B f).hom.iso.hom = (pushoutTrivialPathData B f).hom :=
    (pushoutTrivialPathData B f).toPathDataIso_iso_hom
  let h₂ : (AbSES.trivial B A).middle ⟶ (AbSES.trivial B A').middle :=
    biprod.fst ≫ f ≫ biprod.inl + biprod.snd ≫ biprod.inr
  let r₁ : (AbSES.trivial B A).middle ⟶ (AbSES.trivial B A).middle := retakhForwardHom φ
  let r₂ : (AbSES.trivial B A').middle ⟶ (AbSES.trivial B A').middle := retakhForwardHom (φ ≫ f)
  have hincl_triv :
      (pushout f (AbSES.trivial B A)).inclusion ≫ (pushoutTrivialPathData B f).hom =
        (AbSES.trivial B A').inclusion := by
    dsimp only [pushoutTrivialPathData]
    exact pushout_inclusion_desc _ _ _
  have hinr_triv :
      pushoutInr f (AbSES.trivial B A) ≫ (pushoutTrivialPathData B f).hom = h₂ := by
    dsimp only [pushoutTrivialPathData, h₂]
    exact pushoutInr_desc _ _ _
  have hbiprod : r₁ ≫ h₂ = h₂ ≫ r₂ := by
    change (𝟙 (A ⊞ B) + biprod.snd ≫ φ ≫ biprod.inl) ≫
        (biprod.fst ≫ f ≫ biprod.inl + biprod.snd ≫ biprod.inr) =
      (biprod.fst ≫ f ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
        (𝟙 (A' ⊞ B) + biprod.snd ≫ (φ ≫ f) ≫ biprod.inl)
    apply biprod.hom_ext' <;> simp [Preadditive.comp_add, Preadditive.add_comp, add_comm]
  have hconj :
      (pushoutMap f (retakhForwardPathDataIso φ)).iso.hom ≫
          (pushoutTrivialIso B f).hom.iso.hom =
        (pushoutTrivialIso B f).hom.iso.hom ≫ r₂ := by
    rw [hhom]
    apply pushout_hom_ext
    · calc
        (pushout f (AbSES.trivial B A)).inclusion ≫
            (pushoutMap f (retakhForwardPathDataIso φ)).iso.hom ≫
            (pushoutTrivialPathData B f).hom
            = (AbSES.trivial B A').inclusion := by
              rw [← Category.assoc, pushoutMap_iso_hom, pushout_inclusion_desc, hincl_triv]
        _ = (AbSES.trivial B A').inclusion ≫ r₂ :=
              (retakhForwardHom_inl (φ ≫ f)).symm
        _ = (pushout f (AbSES.trivial B A)).inclusion ≫
              (pushoutTrivialPathData B f).hom ≫ r₂ := by
              rw [← Category.assoc, hincl_triv]
    · calc
        pushoutInr f (AbSES.trivial B A) ≫
            (pushoutMap f (retakhForwardPathDataIso φ)).iso.hom ≫
            (pushoutTrivialPathData B f).hom
            = r₁ ≫ (pushoutInr f (AbSES.trivial B A) ≫ (pushoutTrivialPathData B f).hom) := by
              rw [← Category.assoc, pushoutMap_iso_hom, pushoutInr_desc, Category.assoc]
              rfl
        _ = r₁ ≫ h₂ := by rw [hinr_triv]
        _ = h₂ ≫ r₂ := hbiprod
        _ = pushoutInr f (AbSES.trivial B A) ≫
              (pushoutTrivialPathData B f).hom ≫ r₂ := by
              rw [← Category.assoc, hinr_triv]
  have hid :
      (pushoutTrivialIso B f).inv.iso.hom ≫ (pushoutTrivialIso B f).hom.iso.hom =
        𝟙 (AbSES.trivial B A').middle :=
    congrArg (fun q : PathDataIso (AbSES.trivial B A') (AbSES.trivial B A') ↦ q.iso.hom)
      (pushoutTrivialIso B f).inv_hom_id
  have hpi1 :
      (pi1.toHom (pi1Map (pushoutPointedFunctor B f) (retakhForward φ))).iso.hom =
        (pushoutTrivialIso B f).inv.iso.hom ≫
          (pushoutMap f (retakhForwardPathDataIso φ)).iso.hom ≫
          (pushoutTrivialIso B f).hom.iso.hom :=
    congrArg (fun q : PathDataIso (AbSES.trivial B A') (AbSES.trivial B A') ↦ q.iso.hom)
      (pi1Map_toHom (pushoutPointedFunctor B f) (retakhForward φ))
  change (pi1.toHom (pi1Map (pushoutPointedFunctor B f) (retakhForward φ))).iso.hom = r₂
  rw [hpi1, hconj]
  change (pushoutTrivialIso B f).inv.iso.hom ≫ (pushoutTrivialIso B f).hom.iso.hom ≫ r₂ = r₂
  rw [← Category.assoc, hid, Category.id_comp]

/-- Naturality of `retakhBackward` under pushout along `f : A ⟶ A'`. -/
theorem retakhBackward_pi1Map_pushout (B : AddCommGrpCat.{u}) {A A' : AddCommGrpCat.{u}}
    (f : A ⟶ A') (γ : pi1 (abSESPointedGroupoid B A)) :
    retakhBackward (pi1Map (pushoutPointedFunctor B f) γ) = retakhBackward γ ≫ f := by
  let φ : B ⟶ A := retakhBackward γ
  have hγ : γ = retakhForward φ := (retakhForward_retakhBackward γ).symm
  rw [hγ, pi1Map_pushout_retakhForward, retakhBackward_retakhForward,
    retakhBackward_retakhForward]

/-- Contravariant naturality of `retakhMulEquiv` in the first variable `B`. -/
theorem retakhMulEquiv_naturality_left {B' B A : AddCommGrpCat.{u}} (g : B' ⟶ B)
    (φ : Multiplicative (B ⟶ A)) :
    pi1Map (pullbackPointedFunctor g A) (retakhMulEquiv B A φ) =
      retakhMulEquiv B' A (Multiplicative.ofAdd (g ≫ Multiplicative.toAdd φ)) :=
  pi1Map_pullback_retakhForward g A (Multiplicative.toAdd φ)

/-- Covariant naturality of `retakhMulEquiv` in the second variable `A`. -/
theorem retakhMulEquiv_naturality_right {B A A' : AddCommGrpCat.{u}} (f : A ⟶ A')
    (φ : Multiplicative (B ⟶ A)) :
    pi1Map (pushoutPointedFunctor B f) (retakhMulEquiv B A φ) =
      retakhMulEquiv B A' (Multiplicative.ofAdd (Multiplicative.toAdd φ ≫ f)) :=
  pi1Map_pushout_retakhForward B f (Multiplicative.toAdd φ)

/-- Contravariant naturality of `retakhAddEquiv` in the first variable `B`. -/
theorem retakhAddEquiv_naturality_left {B' B A : AddCommGrpCat.{u}} (g : B' ⟶ B)
    (φ : B ⟶ A) :
    Additive.ofMul (pi1Map (pullbackPointedFunctor g A) (Additive.toMul (retakhAddEquiv B A φ))) =
      retakhAddEquiv B' A (g ≫ φ) :=
  congrArg Additive.ofMul (pi1Map_pullback_retakhForward g A φ)

/-- Covariant naturality of `retakhAddEquiv` in the second variable `A`. -/
theorem retakhAddEquiv_naturality_right {B A A' : AddCommGrpCat.{u}} (f : A ⟶ A')
    (φ : B ⟶ A) :
    Additive.ofMul (pi1Map (pushoutPointedFunctor B f) (Additive.toMul (retakhAddEquiv B A φ))) =
      retakhAddEquiv B A' (φ ≫ f) :=
  congrArg Additive.ofMul (pi1Map_pushout_retakhForward B f φ)

/-- The `Hom` bifunctor `AddCommGrpCatᵒᵖ ⥤ AddCommGrpCat ⥤ AddCommGrpCat` sending `(B, A)` to the
abelian group `AddCommGrpCat.of (B.unop ⟶ A)`. -/
def homBifunctor : AddCommGrpCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj B :=
    { obj := fun A ↦ AddCommGrpCat.of (B.unop ⟶ A)
      map := fun {A _} f ↦ AddCommGrpCat.ofHom
        { toFun := fun φ : B.unop ⟶ A ↦ φ ≫ f
          map_zero' := Limits.zero_comp
          map_add' := fun φ ψ ↦ Preadditive.add_comp _ _ _ φ ψ f }
      map_id := fun _ ↦ AddCommGrpCat.ext fun φ ↦ Category.comp_id φ
      map_comp := fun f₁ f₂ ↦ AddCommGrpCat.ext fun φ ↦ (Category.assoc φ f₁ f₂).symm }
  map {B₁ _} g :=
    { app := fun A ↦ AddCommGrpCat.ofHom
        { toFun := fun φ : B₁.unop ⟶ A ↦ g.unop ≫ φ
          map_zero' := Limits.comp_zero
          map_add' := fun φ ψ ↦ Preadditive.comp_add _ _ _ g.unop φ ψ }
      naturality := fun {_ _} f ↦ AddCommGrpCat.ext fun φ ↦ (Category.assoc g.unop φ f).symm }
  map_id _ := NatTrans.ext (funext fun _ ↦ AddCommGrpCat.ext fun φ ↦ Category.id_comp φ)
  map_comp g₁ g₂ := NatTrans.ext (funext fun _ ↦ AddCommGrpCat.ext fun φ ↦
    Category.assoc g₂.unop g₁.unop φ)

/-- Multiplicative form of the `Hom` bifunctor `AddCommGrpCatᵒᵖ ⥤ AddCommGrpCat ⥤ GrpCat` sending
`(B, A)` to `GrpCat.of (Multiplicative (B.unop ⟶ A))`. -/
def homMulBifunctor : AddCommGrpCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} ⥤ GrpCat.{u} where
  obj B :=
    { obj := fun A ↦ GrpCat.of (Multiplicative (B.unop ⟶ A))
      map := fun {A _} f ↦ GrpCat.ofHom
        (AddMonoidHom.toMultiplicative
          { toFun := fun φ : B.unop ⟶ A ↦ φ ≫ f
            map_zero' := Limits.zero_comp
            map_add' := fun φ ψ ↦ Preadditive.add_comp _ _ _ φ ψ f })
      map_id := fun A ↦ GrpCat.ext fun φ ↦ by
        change Multiplicative.ofAdd (Multiplicative.toAdd φ ≫ 𝟙 A) = φ
        simp
      map_comp := fun f₁ f₂ ↦ GrpCat.ext fun φ ↦ by
        change Multiplicative.ofAdd (Multiplicative.toAdd φ ≫ f₁ ≫ f₂) =
          Multiplicative.ofAdd ((Multiplicative.toAdd φ ≫ f₁) ≫ f₂)
        rw [Category.assoc] }
  map {B₁ _} g :=
    { app := fun A ↦ GrpCat.ofHom
        (AddMonoidHom.toMultiplicative
          { toFun := fun φ : B₁.unop ⟶ A ↦ g.unop ≫ φ
            map_zero' := Limits.comp_zero
            map_add' := fun φ ψ ↦ Preadditive.comp_add _ _ _ g.unop φ ψ })
      naturality := fun {_ _} f ↦ GrpCat.ext fun φ ↦ by
        change Multiplicative.ofAdd (g.unop ≫ (Multiplicative.toAdd φ ≫ f)) =
          Multiplicative.ofAdd ((g.unop ≫ Multiplicative.toAdd φ) ≫ f)
        rw [Category.assoc] }
  map_id B := NatTrans.ext (funext fun _ ↦ GrpCat.ext fun φ ↦ by
    change Multiplicative.ofAdd (𝟙 B.unop ≫ Multiplicative.toAdd φ) = φ
    simp)
  map_comp g₁ g₂ := NatTrans.ext (funext fun _ ↦ GrpCat.ext fun φ ↦ by
    change Multiplicative.ofAdd ((g₂.unop ≫ g₁.unop) ≫ Multiplicative.toAdd φ) =
      Multiplicative.ofAdd (g₂.unop ≫ g₁.unop ≫ Multiplicative.toAdd φ)
    rw [Category.assoc])

/-- The fundamental-group bifunctor `AddCommGrpCatᵒᵖ ⥤ AddCommGrpCat ⥤ GrpCat` sending `(B, A)` to
the loop space `GrpCat.of (pi1 (abSESPointedGroupoid B.unop A))`. -/
noncomputable def pi1AbSESBifunctor : AddCommGrpCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} ⥤ GrpCat.{u} where
  obj B :=
    { obj := fun A ↦ GrpCat.of (pi1 (abSESPointedGroupoid B.unop A))
      map := fun {_ _} f ↦ GrpCat.ofHom (pi1Map (pushoutPointedFunctor B.unop f))
      map_id := fun A ↦ GrpCat.ext fun γ ↦ by
        have hγ : γ = retakhForward (retakhBackward γ) := (retakhForward_retakhBackward γ).symm
        change pi1Map (pushoutPointedFunctor B.unop (𝟙 A)) γ = γ
        rw [hγ, pi1Map_pushout_retakhForward, Category.comp_id]
      map_comp := fun f₁ f₂ ↦ GrpCat.ext fun γ ↦ by
        have hγ : γ = retakhForward (retakhBackward γ) := (retakhForward_retakhBackward γ).symm
        change pi1Map (pushoutPointedFunctor B.unop (f₁ ≫ f₂)) γ =
          pi1Map (pushoutPointedFunctor B.unop f₂) (pi1Map (pushoutPointedFunctor B.unop f₁) γ)
        rw [hγ, pi1Map_pushout_retakhForward, pi1Map_pushout_retakhForward,
          pi1Map_pushout_retakhForward, Category.assoc] }
  map {B₁ B₂} g :=
    { app := fun A ↦ GrpCat.ofHom (pi1Map (pullbackPointedFunctor g.unop A))
      naturality := fun {A A'} f ↦ GrpCat.ext fun γ ↦ by
        have hγ : γ = retakhForward (retakhBackward γ) := (retakhForward_retakhBackward γ).symm
        change pi1Map (pullbackPointedFunctor g.unop A')
            (pi1Map (pushoutPointedFunctor B₁.unop f) γ) =
          pi1Map (pushoutPointedFunctor B₂.unop f)
            (pi1Map (pullbackPointedFunctor g.unop A) γ)
        rw [hγ, pi1Map_pushout_retakhForward, pi1Map_pullback_retakhForward,
          pi1Map_pullback_retakhForward, pi1Map_pushout_retakhForward, Category.assoc] }
  map_id B := NatTrans.ext (funext fun A ↦ GrpCat.ext fun γ ↦ by
    have hγ : γ = retakhForward (retakhBackward γ) := (retakhForward_retakhBackward γ).symm
    change pi1Map (pullbackPointedFunctor (𝟙 B.unop) A) γ = γ
    rw [hγ, pi1Map_pullback_retakhForward, Category.id_comp])
  map_comp g₁ g₂ := NatTrans.ext (funext fun A ↦ GrpCat.ext fun γ ↦ by
    have hγ : γ = retakhForward (retakhBackward γ) := (retakhForward_retakhBackward γ).symm
    change pi1Map (pullbackPointedFunctor (g₂.unop ≫ g₁.unop) A) γ =
      pi1Map (pullbackPointedFunctor g₂.unop A) (pi1Map (pullbackPointedFunctor g₁.unop A) γ)
    rw [hγ, pi1Map_pullback_retakhForward, pi1Map_pullback_retakhForward,
      pi1Map_pullback_retakhForward, Category.assoc])

/-- Natural isomorphism of bifunctors `homMulBifunctor ≅ pi1AbSESBifunctor`, packaging Retakh's
loop-space isomorphism together with its naturality in both variables. -/
noncomputable def retakhNatIso : homMulBifunctor.{u} ≅ pi1AbSESBifunctor.{u} :=
  NatIso.ofComponents
    (fun B ↦ NatIso.ofComponents
      (fun A ↦ (retakhMulEquiv B.unop A).toGrpIso)
      (fun {A A'} f ↦ GrpCat.ext fun φ ↦ by
        change retakhMulEquiv B.unop A' (Multiplicative.ofAdd (Multiplicative.toAdd φ ≫ f)) =
          pi1Map (pushoutPointedFunctor B.unop f) (retakhMulEquiv B.unop A φ)
        exact (retakhMulEquiv_naturality_right f φ).symm))
    (fun {B₁ B₂} g ↦ NatTrans.ext (funext fun A ↦ GrpCat.ext fun φ ↦ by
      change retakhMulEquiv B₂.unop A (Multiplicative.ofAdd (g.unop ≫ Multiplicative.toAdd φ)) =
        pi1Map (pullbackPointedFunctor g.unop A) (retakhMulEquiv B₁.unop A φ)
      exact (retakhMulEquiv_naturality_left g.unop φ).symm))

end RetakhNaturality

end Papers.arxiv_2302_12678
