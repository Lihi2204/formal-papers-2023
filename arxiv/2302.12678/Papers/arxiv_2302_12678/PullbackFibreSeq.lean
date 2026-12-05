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
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2302_12678.BaerSum

/-!
# The Pullback Fibre Sequence and Six-Term Exact Sequence

This module formalizes the pullback fibre sequence of groupoids of short exact sequences
`AbSES B G ⥤ AbSES E G ⥤ AbSES A G` associated to a short exact sequence `0 → A → E → B → 0`,
contraction of the fibres of the comparison functor, the identification of the homotopy-theoretic
connecting map with pushout, the six-term exact sequence of abelian groups for `Hom(-, G)` and
`Ext1(-, G)`, and the calculation `Ext1(ℤ/n, A) ≃+ A / nA` for cyclic groups (both in `Type 0`
and universe-polymorphically via `ULift`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12678.quotientSection`, `Papers.arxiv_2302_12678.quotientSubgroup`, and
  `Papers.arxiv_2302_12678.quotientSES`: construction of the quotient extension
  `0 → G → F/A → B → 0` from a trivialization of `i^*(F)`.
* `Papers.arxiv_2302_12678.pullbackQuotientSESIso`,
  `Papers.arxiv_2302_12678.pullbackCompTrivialIso`,
  `Papers.arxiv_2302_12678.cxfibPullback_fiber_iso`, and
  `Papers.arxiv_2302_12678.pullback_isFibreSequence`: equivalence between `AbSES B G` and the
  homotopy fibre of `i^* : AbSES E G ⥤ AbSES A G`, establishing that `(p^*, i^*)` is a fibre
  sequence.
* `Papers.arxiv_2302_12678.connectingHom`, `Papers.arxiv_2302_12678.connectingAddMonoidHom`,
  `Papers.arxiv_2302_12678.connectingPi1Pi0_pullback_retakhForward`,
  `Papers.arxiv_2302_12678.sixTermSequence`,
  `Papers.arxiv_2302_12678.sixTermSequence_mono_zero`, and
  `Papers.arxiv_2302_12678.sixTermSequence_exact`:
  exactness of the six-term sequence for `Hom(-, G)` and `Ext1(-, G)`.
* `Papers.arxiv_2302_12678.cyclicSES`, `Papers.arxiv_2302_12678.cyclicSESULift`,
  `Papers.arxiv_2302_12678.ext1ZModEquiv`, `Papers.arxiv_2302_12678.ext1ZModAddEquiv`,
  `Papers.arxiv_2302_12678.ext1ZModULiftAddEquiv`, and the `OfPos` wrappers:
  computation of `Ext1` for cyclic groups `ZMod n`.

## Source correspondence

* `yext.tex` (`sec:fibre-sequence`, `thm:pullback-fibre-sequence`, `eq:cxfib-hfiber-path-data`,
  `eq:loops-hom`, `prop:six-term`, `cor:ext-cyclic`, lines 609–783): pullback fibre sequence,
  naturality of Retakh's isomorphism (exported from `PullbackPushout`), six-term exact sequence,
  and `Ext1(ℤ/n, A)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12678

open CategoryTheory Limits

universe u

section QuotientConstruction

variable {B A G : AddCommGrpCat.{u}}

/-- The section `A ⟶ F.middle` induced by a trivialization
`triv : pullback E₀.inclusion F ≅ AbSES.trivial A G` of the pullback of `F` along
`E₀.inclusion`. -/
noncomputable def quotientSection (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) : A ⟶ F.middle :=
  biprod.inr ≫ triv.inv.iso.hom ≫ pullbackFst E₀.inclusion F

/-- Composing `quotientSection E₀ F triv` with `F.projection` recovers `E₀.inclusion`. -/
@[reassoc (attr := simp)]
theorem quotientSection_comp_projection (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) :
    quotientSection E₀ F triv ≫ F.projection = E₀.inclusion := by
  refine AddCommGrpCat.ext fun a ↦ ?_
  let inrA : (AbSES.trivial A G).middle := (biprod.inr : A ⟶ G ⊞ A) a
  have h1 : F.projection (quotientSection E₀ F triv a) =
      E₀.inclusion ((triv.inv.iso.hom inrA).1.2) := by
    change F.projection (triv.inv.iso.hom inrA).1.1 = E₀.inclusion (triv.inv.iso.hom inrA).1.2
    exact (triv.inv.iso.hom inrA).2
  have h2 : (triv.inv.iso.hom inrA).1.2 = a := by
    have hR := congrArg (fun f : (AbSES.trivial A G).middle ⟶ A ↦ f inrA) triv.inv.comm_right
    have hR' : (triv.inv.iso.hom inrA).1.2 =
        (biprod.snd : G ⊞ A ⟶ A) ((biprod.inr : A ⟶ G ⊞ A) a) := hR
    rw [hR', ← AddCommGrpCat.comp_apply, biprod.inr_snd, AddCommGrpCat.id_apply]
  change F.projection (quotientSection E₀ F triv a) = E₀.inclusion a
  rw [h1, h2]

/-- The section `quotientSection E₀ F triv : A ⟶ F.middle` is injective. -/
theorem quotientSection_injective (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) :
    Function.Injective (quotientSection E₀ F triv) := by
  intro a₁ a₂ h
  apply E₀.inclusion_injective
  have h' := congrArg F.projection h
  simpa [← AddCommGrpCat.comp_apply] using h'

/-- The image subgroup of `quotientSection E₀ F triv` inside `F.middle`. -/
noncomputable def quotientSubgroup (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) : AddSubgroup F.middle :=
  (quotientSection E₀ F triv).hom.range

@[simp]
theorem mem_quotientSubgroup (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) (y : F.middle) :
    y ∈ quotientSubgroup E₀ F triv ↔ ∃ a : A, quotientSection E₀ F triv a = y :=
  Iff.rfl

/-- `quotientSubgroup E₀ F triv` lies in the kernel of `F.projection ≫ E₀.projection`. -/
theorem quotientSubgroup_le_ker (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) :
    quotientSubgroup E₀ F triv ≤ (F.projection ≫ E₀.projection).hom.ker := by
  rintro _ ⟨a, rfl⟩
  rw [AddMonoidHom.mem_ker]
  change (quotientSection E₀ F triv ≫ F.projection ≫ E₀.projection) a = 0
  rw [← Category.assoc, quotientSection_comp_projection, AbSES.inclusion_comp_projection]
  rfl

private theorem quotientSES_inclusion_injective_aux (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) (g : G) (a : A)
    (h : quotientSection E₀ F triv a = F.inclusion g) : g = 0 := by
  let x₁ : (pullback E₀.inclusion F).middle :=
    triv.inv.iso.hom ((biprod.inr : A ⟶ (AbSES.trivial A G).middle) a)
  let x₂ : (pullback E₀.inclusion F).middle := (pullback E₀.inclusion F).inclusion g
  have hx12 : x₁ = x₂ := by
    refine Subtype.ext (Prod.ext h (E₀.inclusion_injective ?_))
    exact x₁.2.symm.trans ((congrArg F.projection h).trans x₂.2)
  have hlhs : triv.hom.iso.hom x₁ = (biprod.inr : A ⟶ (AbSES.trivial A G).middle) a := by
    let inrA : (AbSES.trivial A G).middle := (biprod.inr : A ⟶ G ⊞ A) a
    have hinv : triv.inv.iso.hom ≫ triv.hom.iso.hom = 𝟙 (AbSES.trivial A G).middle :=
      congrArg (fun p : PathDataIso (AbSES.trivial A G) (AbSES.trivial A G) ↦ p.iso.hom)
        triv.inv_hom_id
    change (triv.inv.iso.hom ≫ triv.hom.iso.hom) inrA = inrA
    rw [hinv]; rfl
  have hrhs : triv.hom.iso.hom x₂ = (biprod.inl : G ⟶ (AbSES.trivial A G).middle) g :=
    congrArg (fun f : G ⟶ (AbSES.trivial A G).middle ↦ f g) triv.hom.comm_left
  have htriv : (biprod.inr : A ⟶ (AbSES.trivial A G).middle) a =
      (biprod.inl : G ⟶ (AbSES.trivial A G).middle) g := by
    rw [← hlhs, ← hrhs, congrArg triv.hom.iso.hom hx12]
  have hfst := congrArg (biprod.fst : (AbSES.trivial A G).middle ⟶ G) htriv
  have h0 : (0 : G) = g := by simpa [← AddCommGrpCat.comp_apply] using hfst
  exact h0.symm

/-- Given `E₀ : AbSES B A`, `F : AbSES E₀.middle G`, and a trivialization
`triv : pullback E₀.inclusion F ≅ AbSES.trivial A G`, the quotient short exact sequence
`0 → G → F/A → B → 0` in `AbSES B G`. -/
noncomputable def quotientSES (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) : AbSES B G where
  middle := AddCommGrpCat.of (F.middle ⧸ quotientSubgroup E₀ F triv)
  inclusion := F.inclusion ≫ AddCommGrpCat.ofHom (QuotientAddGroup.mk' (quotientSubgroup E₀ F triv))
  projection := AddCommGrpCat.ofHom
    (QuotientAddGroup.lift (quotientSubgroup E₀ F triv) (F.projection ≫ E₀.projection).hom
      (quotientSubgroup_le_ker E₀ F triv))
  inclusion_injective := fun g₁ g₂ hg ↦ by
    have hsub :
        AddCommGrpCat.ofHom (QuotientAddGroup.mk' (quotientSubgroup E₀ F triv))
          (F.inclusion (g₁ - g₂)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hg
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hsub
    exact sub_eq_zero.mp (quotientSES_inclusion_injective_aux E₀ F triv (g₁ - g₂) a ha)
  projection_surjective := fun b ↦ by
    obtain ⟨e, he⟩ := E₀.projection_surjective b
    obtain ⟨y, hy⟩ := F.projection_surjective e
    exact ⟨QuotientAddGroup.mk y, by change E₀.projection (F.projection y) = b; rw [hy, he]⟩
  range_inclusion_eq_ker_projection := by
    ext q
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, AddCommGrpCat.hom_ofHom,
      QuotientAddGroup.lift_mk (quotientSubgroup E₀ F triv) (quotientSubgroup_le_ker E₀ F triv)]
    change (∃ g : G,
        QuotientAddGroup.mk (F.inclusion g) =
          (QuotientAddGroup.mk y : F.middle ⧸ quotientSubgroup E₀ F triv)) ↔
      E₀.projection (F.projection y) = 0
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨a, ha⟩ := (QuotientAddGroup.eq).mp hg
      have hy : y = F.inclusion g + quotientSection E₀ F triv a := by
        have ha' : quotientSection E₀ F triv a = -(F.inclusion g) + y := ha
        rw [ha', add_neg_cancel_left]
      have hsec : F.projection (quotientSection E₀ F triv a) = E₀.inclusion a :=
        congrArg (fun f : A ⟶ E₀.middle ↦ f a) (quotientSection_comp_projection E₀ F triv)
      rw [hy, map_add, F.projection_inclusion, hsec, zero_add, E₀.projection_inclusion]
    · intro hy
      obtain ⟨a, ha⟩ := (E₀.exists_inclusion_eq_iff (F.projection y)).mpr hy
      have hdiff : F.projection (y - quotientSection E₀ F triv a) = 0 := by
        rw [map_sub]
        change F.projection y - (quotientSection E₀ F triv ≫ F.projection) a = 0
        rw [quotientSection_comp_projection, ha, sub_self]
      obtain ⟨g, hg⟩ := (F.exists_inclusion_eq_iff (y - quotientSection E₀ F triv a)).mpr hdiff
      refine ⟨g, (QuotientAddGroup.eq).mpr ⟨a, ?_⟩⟩
      change quotientSection E₀ F triv a = -(F.inclusion g) + y
      rw [hg]; abel_nf

@[simp]
theorem quotientSES_inclusion_apply (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) (g : G) :
    (quotientSES E₀ F triv).inclusion g = QuotientAddGroup.mk (F.inclusion g) :=
  rfl

@[simp]
theorem quotientSES_projection_mk (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) (y : F.middle) :
    (quotientSES E₀ F triv).projection (QuotientAddGroup.mk y) = E₀.projection (F.projection y) :=
  QuotientAddGroup.lift_mk (quotientSubgroup E₀ F triv) (quotientSubgroup_le_ker E₀ F triv) y

end QuotientConstruction

section PullbackFibreSequence

variable {B A G : AddCommGrpCat.{u}}

/-- Pulling `quotientSES E₀ F triv` back along `E₀.projection` recovers `F` up to isomorphism in
`AbSES E₀.middle G`. -/
noncomputable def pullbackQuotientSESIso (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) :
    pullback E₀.projection (quotientSES E₀ F triv) ≅ F :=
  (pullbackCharacterisationIso
    (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (quotientSubgroup E₀ F triv)))
    rfl
    (by ext y; rfl)).symm

private theorem pullbackQuotientSESIso_inv_apply (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) (y : F.middle) :
    ((pullbackQuotientSESIso E₀ F triv).inv.iso.hom y).1 =
      (QuotientAddGroup.mk y, F.projection y) :=
  rfl

private theorem pullbackQuotientSESIso_hom_quotientSection (E₀ : AbSES B A)
    (F : AbSES E₀.middle G) (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) (a : A) :
    (pullbackQuotientSESIso E₀ F triv).hom.iso.hom
        ⟨((0 : (quotientSES E₀ F triv).middle), E₀.inclusion a), by
          change (quotientSES E₀ F triv).projection 0 = E₀.projection (E₀.inclusion a)
          rw [map_zero, E₀.projection_inclusion]⟩ =
      quotientSection E₀ F triv a := by
  have hinv :
      (pullbackQuotientSESIso E₀ F triv).inv.iso.hom (quotientSection E₀ F triv a) =
        ⟨((0 : (quotientSES E₀ F triv).middle), E₀.inclusion a), by
          change (quotientSES E₀ F triv).projection 0 = E₀.projection (E₀.inclusion a)
          rw [map_zero, E₀.projection_inclusion]⟩ := by
    apply Subtype.ext
    rw [pullbackQuotientSESIso_inv_apply]
    exact Prod.ext ((QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩)
      (congrArg (fun f : A ⟶ E₀.middle ↦ f a) (quotientSection_comp_projection E₀ F triv))
  rw [← hinv]
  have hid :
      (pullbackQuotientSESIso E₀ F triv).inv.iso.hom ≫
        (pullbackQuotientSESIso E₀ F triv).hom.iso.hom = 𝟙 F.middle :=
    congrArg (fun p : PathDataIso F F ↦ p.iso.hom) (pullbackQuotientSESIso E₀ F triv).inv_hom_id
  exact congrArg (fun f : F.middle ⟶ F.middle ↦ f (quotientSection E₀ F triv a)) hid

/-- Underlying `PathData` comparing `AbSES.trivial A G` with `pullback (0 : A ⟶ B) Y`. -/
noncomputable def pullbackZeroInvPathData (A : AddCommGrpCat.{u}) (Y : AbSES B G) :
    PathData (AbSES.trivial A G) (pullback (0 : A ⟶ B) Y) where
  hom := pullbackLift (biprod.fst ≫ Y.inclusion) biprod.snd (by simp)
  comm_left := by apply pullback_hom_ext <;> simp
  comm_right := pullbackLift_projection _ _ _

/-- Canonical isomorphism `pullback (0 : A ⟶ B) Y ≅ AbSES.trivial A G`. -/
noncomputable def pullbackZeroIso (A : AddCommGrpCat.{u}) (Y : AbSES B G) :
    pullback (0 : A ⟶ B) Y ≅ AbSES.trivial A G :=
  (pullbackZeroInvPathData A Y).toPathDataIso.inv.toCatIso

/-- Componentwise isomorphism trivializing `pullback E₀.inclusion (pullback E₀.projection Y)`
for `Y : AbSES B G`. -/
noncomputable def pullbackCompTrivialComponentIso (E₀ : AbSES B A) (Y : AbSES B G) :
    pullback E₀.inclusion (pullback E₀.projection Y) ≅ AbSES.trivial A G :=
  (pullbackCompIso E₀.inclusion E₀.projection Y).symm ≪≫
    pullbackCongrIso E₀.inclusion_comp_projection Y ≪≫
    pullbackZeroIso A Y

private theorem pullbackZeroIso_inv_fst (A : AddCommGrpCat.{u}) (Y : AbSES B G) :
    (pullbackZeroIso A Y).inv.iso.hom ≫ pullbackFst (0 : A ⟶ B) Y = biprod.fst ≫ Y.inclusion :=
  pullbackLift_fst _ _ (by simp)

private theorem pullbackZeroIso_inv_projection (A : AddCommGrpCat.{u}) (Y : AbSES B G) :
    (pullbackZeroIso A Y).inv.iso.hom ≫ (pullback (0 : A ⟶ B) Y).projection = biprod.snd :=
  pullbackLift_projection _ _ (by simp)

private theorem pullbackCongrIso_inv_fst {B' : AddCommGrpCat.{u}} {g₁ g₂ : B' ⟶ B} (h : g₁ = g₂)
    (E : AbSES B A) :
    (pullbackCongrIso h E).inv.iso.hom ≫ pullbackFst g₁ E = pullbackFst g₂ E := by
  have h1 : (pullbackCongrIso h E).hom.iso.hom ≫ pullbackFst g₂ E = pullbackFst g₁ E :=
    pullbackLift_fst _ _ (by subst h; simp)
  have hid :
      (pullbackCongrIso h E).inv.iso.hom ≫ (pullbackCongrIso h E).hom.iso.hom =
        𝟙 (pullback g₂ E).middle :=
    congrArg (fun p : PathDataIso (pullback g₂ E) (pullback g₂ E) ↦ p.iso.hom)
      (pullbackCongrIso h E).inv_hom_id
  rw [← h1, ← Category.assoc, hid, Category.id_comp]

private theorem pullbackCompIso_hom_projection {B'' B' : AddCommGrpCat.{u}}
    (g₁ : B'' ⟶ B') (g₂ : B' ⟶ B) (E : AbSES B A) :
    (pullbackCompIso g₁ g₂ E).hom.iso.hom ≫ (pullback g₁ (pullback g₂ E)).projection =
      (pullback (g₁ ≫ g₂) E).projection :=
  pullbackLift_projection _ _ (by simp)

private theorem pullbackCompIso_hom_fst_fst {B'' B' : AddCommGrpCat.{u}}
    (g₁ : B'' ⟶ B') (g₂ : B' ⟶ B) (E : AbSES B A) :
    (pullbackCompIso g₁ g₂ E).hom.iso.hom ≫
        pullbackFst g₁ (pullback g₂ E) ≫ pullbackFst g₂ E =
      pullbackFst (g₁ ≫ g₂) E := by
  change pullbackLift
      (pullbackLift (pullbackFst (g₁ ≫ g₂) E) ((pullback (g₁ ≫ g₂) E).projection ≫ g₁) (by simp))
      (pullback (g₁ ≫ g₂) E).projection (by simp) ≫
    pullbackFst g₁ (pullback g₂ E) ≫ pullbackFst g₂ E = pullbackFst (g₁ ≫ g₂) E
  rw [← Category.assoc, pullbackLift_fst, pullbackLift_fst]

private theorem pullbackCompIso_hom_fst_projection {B'' B' : AddCommGrpCat.{u}}
    (g₁ : B'' ⟶ B') (g₂ : B' ⟶ B) (E : AbSES B A) :
    (pullbackCompIso g₁ g₂ E).hom.iso.hom ≫
        pullbackFst g₁ (pullback g₂ E) ≫ (pullback g₂ E).projection =
      (pullback (g₁ ≫ g₂) E).projection ≫ g₁ := by
  change pullbackLift
      (pullbackLift (pullbackFst (g₁ ≫ g₂) E) ((pullback (g₁ ≫ g₂) E).projection ≫ g₁) (by simp))
      (pullback (g₁ ≫ g₂) E).projection (by simp) ≫
    pullbackFst g₁ (pullback g₂ E) ≫ (pullback g₂ E).projection =
    (pullback (g₁ ≫ g₂) E).projection ≫ g₁
  rw [← Category.assoc, pullbackLift_fst, pullbackLift_projection]

private theorem pullbackCompTrivialComponentIso_inv_eq (E₀ : AbSES B A) (Y : AbSES B G) :
    (pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom =
      (pullbackZeroIso A Y).inv.iso.hom ≫
        (pullbackCongrIso E₀.inclusion_comp_projection Y).inv.iso.hom ≫
        (pullbackCompIso E₀.inclusion E₀.projection Y).hom.iso.hom := by
  simp only [pullbackCompTrivialComponentIso, Iso.trans_inv, Iso.symm_inv, abSES_comp_iso,
    Iso.trans_hom, Category.assoc]

private theorem pullbackCompTrivialComponentIso_inv_projection (E₀ : AbSES B A)
    (Y : AbSES B G) :
    (pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom ≫
        (pullback E₀.inclusion (pullback E₀.projection Y)).projection =
      biprod.snd := by
  rw [pullbackCompTrivialComponentIso_inv_eq, Category.assoc, Category.assoc,
    pullbackCompIso_hom_projection,
    (pullbackCongrIso E₀.inclusion_comp_projection Y).inv.comm_right,
    pullbackZeroIso_inv_projection]

private theorem pullbackCompTrivialComponentIso_inv_fst_fst (E₀ : AbSES B A)
    (Y : AbSES B G) :
    (pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom ≫
        pullbackFst E₀.inclusion (pullback E₀.projection Y) ≫
        pullbackFst E₀.projection Y =
      biprod.fst ≫ Y.inclusion := by
  rw [pullbackCompTrivialComponentIso_inv_eq, Category.assoc, Category.assoc,
    pullbackCompIso_hom_fst_fst, pullbackCongrIso_inv_fst, pullbackZeroIso_inv_fst]

private theorem pullbackCompTrivialComponentIso_inv_fst_projection (E₀ : AbSES B A)
    (Y : AbSES B G) :
    (pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom ≫
        pullbackFst E₀.inclusion (pullback E₀.projection Y) ≫
        (pullback E₀.projection Y).projection =
      biprod.snd ≫ E₀.inclusion := by
  rw [pullbackCompTrivialComponentIso_inv_eq, Category.assoc, Category.assoc,
    pullbackCompIso_hom_fst_projection, ← Category.assoc _ _ E₀.inclusion,
    (pullbackCongrIso E₀.inclusion_comp_projection Y).inv.comm_right,
    ← Category.assoc, pullbackZeroIso_inv_projection]; rfl

private theorem pullbackCompTrivialComponentIso_inv_naturality (E₀ : AbSES B A)
    {Y₁ Y₂ : AbSES B G} (f : Y₁ ⟶ Y₂) :
    (pullbackCompTrivialComponentIso E₀ Y₁).inv ≫
        pullbackMap E₀.inclusion (pullbackMap E₀.projection f) =
      (pullbackCompTrivialComponentIso E₀ Y₂).inv := by
  apply PathDataIso.hom_ext
  apply pullback_hom_ext
  · apply pullback_hom_ext
    · simp only [abSES_comp_iso, Iso.trans_hom, Category.assoc, pullbackMap_iso_hom,
        pullbackLift_fst]
      have hL2 :
          ((biprod.fst : (AbSES.trivial A G).middle ⟶ G) ≫ Y₁.inclusion) ≫ f.iso.hom =
          (biprod.fst : (AbSES.trivial A G).middle ⟶ G) ≫ Y₂.inclusion := by
        rw [Category.assoc, f.comm_left]
      have hL :
          (pullbackCompTrivialComponentIso E₀ Y₁).inv.iso.hom ≫
            pullbackFst E₀.inclusion (pullback E₀.projection Y₁) ≫
            pullbackFst E₀.projection Y₁ ≫ f.iso.hom =
          (biprod.fst : (AbSES.trivial A G).middle ⟶ G) ≫ Y₂.inclusion := by
        rw [← Category.assoc _ _ f.iso.hom, ← Category.assoc _ _ f.iso.hom,
          pullbackCompTrivialComponentIso_inv_fst_fst]
        exact hL2
      rw [hL, pullbackCompTrivialComponentIso_inv_fst_fst]
    · simp only [abSES_comp_iso, Iso.trans_hom, Category.assoc, pullbackMap_iso_hom,
        pullbackLift_fst, pullbackLift_projection]
      rw [pullbackCompTrivialComponentIso_inv_fst_projection,
        pullbackCompTrivialComponentIso_inv_fst_projection]
  · simp only [abSES_comp_iso, Iso.trans_hom, Category.assoc, pullbackMap_iso_hom,
      pullbackLift_projection]
    rw [pullbackCompTrivialComponentIso_inv_projection,
      pullbackCompTrivialComponentIso_inv_projection]

/-- Canonical natural trivialization of the composite pullback functor
`(pullbackPointedFunctor E₀.projection G).toFunctor ⋙
(pullbackPointedFunctor E₀.inclusion G).toFunctor`. -/
noncomputable def pullbackCompTrivialIso (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    (pullbackPointedFunctor E₀.projection G).toFunctor ⋙
        (pullbackPointedFunctor E₀.inclusion G).toFunctor ≅
      (Functor.const (AbSES B G)).obj (AbSES.trivial A G) :=
  NatIso.ofComponents (fun Y : AbSES B G ↦ pullbackCompTrivialComponentIso E₀ Y)
    fun {Y₁ Y₂} f ↦ by
      let Y₁' : AbSES B G := Y₁
      let Y₂' : AbSES B G := Y₂
      change pullbackMap E₀.inclusion (pullbackMap E₀.projection (f : Y₁' ⟶ Y₂')) ≫
          (pullbackCompTrivialComponentIso E₀ Y₂').hom =
        (pullbackCompTrivialComponentIso E₀ Y₁').hom ≫ 𝟙 (AbSES.trivial A G)
      rw [Category.comp_id, ← Iso.eq_comp_inv, ← Iso.inv_comp_eq]
      exact pullbackCompTrivialComponentIso_inv_naturality E₀ (f : Y₁' ⟶ Y₂')

private theorem pullbackTrivialIso_inv_fst {B' B A : AddCommGrpCat.{u}} (g : B' ⟶ B) :
    (pullbackTrivialIso g A).inv.iso.hom ≫ pullbackFst g (AbSES.trivial B A) =
      biprod.fst ≫ biprod.inl + biprod.snd ≫ g ≫ biprod.inr :=
  pullbackLift_fst (biprod.fst ≫ biprod.inl + biprod.snd ≫ g ≫ biprod.inr)
    (AbSES.trivial B' A).projection (by simp [Preadditive.add_comp])

private theorem pullbackTrivialIso_inv_projection {B' B A : AddCommGrpCat.{u}} (g : B' ⟶ B) :
    (pullbackTrivialIso g A).inv.iso.hom ≫ (pullback g (AbSES.trivial B A)).projection =
      biprod.snd :=
  pullbackLift_projection (biprod.fst ≫ biprod.inl + biprod.snd ≫ g ≫ biprod.inr)
    (AbSES.trivial B' A).projection (by simp [Preadditive.add_comp])

/-- Basepoint compatibility for `pullbackCompTrivialIso E₀ G`. -/
theorem pullbackCompTrivialIso_pt (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    (pullbackCompTrivialIso E₀ G).hom.app (AbSES.trivial B G) =
      (pullbackPointedFunctor E₀.inclusion G).toFunctor.map
          (pullbackPointedFunctor E₀.projection G).mapPt.hom ≫
        (pullbackPointedFunctor E₀.inclusion G).mapPt.hom := by
  have hR1 :
      (pullbackTrivialIso E₀.inclusion G).inv.iso.hom ≫
        pullbackFst E₀.inclusion (AbSES.trivial E₀.middle G) =
      (biprod.fst : (AbSES.trivial A G).middle ⟶ G) ≫ biprod.inl +
        (biprod.snd : (AbSES.trivial A G).middle ⟶ A) ≫ E₀.inclusion ≫ biprod.inr :=
    pullbackTrivialIso_inv_fst E₀.inclusion
  have hR2 :
      (pullbackTrivialIso E₀.projection G).inv.iso.hom ≫
        pullbackFst E₀.projection (AbSES.trivial B G) =
      (biprod.fst : (AbSES.trivial E₀.middle G).middle ⟶ G) ≫ biprod.inl +
        (biprod.snd : (AbSES.trivial E₀.middle G).middle ⟶ E₀.middle) ≫
          E₀.projection ≫ biprod.inr :=
    pullbackTrivialIso_inv_fst E₀.projection
  have hinv :
      (pullbackCompTrivialComponentIso E₀ (AbSES.trivial B G)).inv =
        (pullbackTrivialIso E₀.inclusion G).inv ≫
          pullbackMap E₀.inclusion (pullbackTrivialIso E₀.projection G).inv := by
    apply PathDataIso.hom_ext
    apply pullback_hom_ext
    · apply pullback_hom_ext
      · rw [Category.assoc, pullbackCompTrivialComponentIso_inv_fst_fst, abSES_comp_iso,
          Iso.trans_hom]
        simp only [Category.assoc, pullbackMap_iso_hom, pullbackLift_fst]
        have hdom :
            ((biprod.fst : (AbSES.trivial A G).middle ⟶ G) ≫ biprod.inl +
              (biprod.snd : (AbSES.trivial A G).middle ⟶ A) ≫ E₀.inclusion ≫ biprod.inr) ≫
            ((biprod.fst : (AbSES.trivial E₀.middle G).middle ⟶ G) ≫ biprod.inl +
              (biprod.snd : (AbSES.trivial E₀.middle G).middle ⟶ E₀.middle) ≫
                E₀.projection ≫ biprod.inr) =
            (biprod.fst : (AbSES.trivial A G).middle ⟶ G) ≫
              (biprod.inl : G ⟶ (AbSES.trivial B G).middle) := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            biprod.inl_fst_assoc, biprod.inr_fst_assoc, biprod.inl_snd_assoc, biprod.inr_snd_assoc,
            Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
          rw [← Category.assoc E₀.inclusion, E₀.inclusion_comp_projection,
            Limits.zero_comp, Limits.comp_zero, add_zero]
        have hstep1 := congrArg ((pullbackTrivialIso E₀.inclusion G).inv.iso.hom ≫
          pullbackFst E₀.inclusion (AbSES.trivial E₀.middle G) ≫ ·) hR2
        have hstep2 := Eq.trans (Category.assoc _ _ _).symm
          (congrArg (· ≫ ((biprod.fst : (AbSES.trivial E₀.middle G).middle ⟶ G) ≫ biprod.inl +
            (biprod.snd : (AbSES.trivial E₀.middle G).middle ⟶ E₀.middle) ≫
              E₀.projection ≫ biprod.inr)) hR1)
        exact (hstep1.trans (hstep2.trans hdom)).symm
      · rw [Category.assoc, pullbackCompTrivialComponentIso_inv_fst_projection, abSES_comp_iso,
          Iso.trans_hom]
        simp only [Category.assoc, pullbackMap_iso_hom, pullbackLift_fst,
          pullbackTrivialIso_inv_projection]
        have hdom :
            ((biprod.fst : (AbSES.trivial A G).middle ⟶ G) ≫ biprod.inl +
              (biprod.snd : (AbSES.trivial A G).middle ⟶ A) ≫ E₀.inclusion ≫ biprod.inr) ≫
            (biprod.snd : (AbSES.trivial E₀.middle G).middle ⟶ E₀.middle) =
            (biprod.snd : (AbSES.trivial A G).middle ⟶ A) ≫ E₀.inclusion := by
          rw [Preadditive.add_comp, Category.assoc, Category.assoc, biprod.inl_snd,
            Limits.comp_zero, zero_add, Category.assoc, biprod.inr_snd, Category.comp_id]
        have hstep1 := Eq.trans (Category.assoc _ _ _).symm
          (congrArg (· ≫ (biprod.snd : (AbSES.trivial E₀.middle G).middle ⟶ E₀.middle)) hR1)
        exact (hstep1.trans hdom).symm
    · rw [pullbackCompTrivialComponentIso_inv_projection, abSES_comp_iso, Iso.trans_hom,
        Category.assoc, pullbackMap_iso_hom, pullbackLift_projection,
        pullbackTrivialIso_inv_projection]
  have h1 :
      (pullbackCompTrivialComponentIso E₀ (AbSES.trivial B G)).inv ≫
          pullbackMap E₀.inclusion (pullbackTrivialIso E₀.projection G).hom ≫
          (pullbackTrivialIso E₀.inclusion G).hom =
        𝟙 (AbSES.trivial A G) := by
    rw [hinv, Category.assoc]
    have hmap :
        pullbackMap E₀.inclusion (pullbackTrivialIso E₀.projection G).inv ≫
            pullbackMap E₀.inclusion (pullbackTrivialIso E₀.projection G).hom =
          𝟙 (pullback E₀.inclusion (AbSES.trivial E₀.middle G)) := by
      change (pullbackFunctor E₀.inclusion G).map (pullbackTrivialIso E₀.projection G).inv ≫
          (pullbackFunctor E₀.inclusion G).map (pullbackTrivialIso E₀.projection G).hom = _
      rw [← (pullbackFunctor E₀.inclusion G).map_comp, Iso.inv_hom_id,
        (pullbackFunctor E₀.inclusion G).map_id]; rfl
    rw [← Category.assoc (pullbackMap E₀.inclusion (pullbackTrivialIso E₀.projection G).inv),
      hmap, Category.id_comp, Iso.inv_hom_id]
  change (pullbackCompTrivialComponentIso E₀ (AbSES.trivial B G)).hom =
    pullbackMap E₀.inclusion (pullbackTrivialIso E₀.projection G).hom ≫
      (pullbackTrivialIso E₀.inclusion G).hom
  rw [← Category.comp_id (pullbackCompTrivialComponentIso E₀ (AbSES.trivial B G)).hom, ← h1,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Comparison functor `cxfib` from `AbSES B G` to the homotopy fibre of
`pullbackFunctor E₀.inclusion G`. -/
noncomputable def cxfibPullback (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    AbSES B G ⥤
      HomotopyFiber (pullbackFunctor E₀.inclusion G) (AbSES.trivial A G) :=
  cxfib (pullbackPointedFunctor E₀.projection G) (pullbackPointedFunctor E₀.inclusion G)
    (pullbackCompTrivialIso E₀ G)

private theorem pullbackCompTrivialComponentIso_inv_inl (E₀ : AbSES B A) (Y : AbSES B G)
    (g : G) :
    (pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom ((biprod.inl : G ⟶ G ⊞ A) g) =
      (pullback E₀.inclusion (pullback E₀.projection Y)).inclusion g := by
  let inlG : (AbSES.trivial A G).middle := (biprod.inl : G ⟶ G ⊞ A) g
  have h1 :
      (((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom inlG).1).1.1.1 = Y.inclusion g := by
    have h' : (((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom inlG).1).1.1.1 =
        Y.inclusion ((biprod.fst : G ⊞ A ⟶ G) ((biprod.inl : G ⟶ G ⊞ A) g)) :=
      congrArg (fun f : (AbSES.trivial A G).middle ⟶ Y.middle ↦ f inlG)
        (pullbackCompTrivialComponentIso_inv_fst_fst E₀ Y)
    rw [h']; congr 1
    rw [← AddCommGrpCat.comp_apply, biprod.inl_fst, AddCommGrpCat.id_apply]
  have h2 : (((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom inlG).1).1.1.2 = 0 := by
    have h' : (((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom inlG).1).1.1.2 =
        E₀.inclusion ((biprod.snd : G ⊞ A ⟶ A) ((biprod.inl : G ⟶ G ⊞ A) g)) :=
      congrArg (fun f : (AbSES.trivial A G).middle ⟶ E₀.middle ↦ f inlG)
        (pullbackCompTrivialComponentIso_inv_fst_projection E₀ Y)
    rw [h', ← map_zero E₀.inclusion.hom]; congr 1
    rw [← AddCommGrpCat.comp_apply, biprod.inl_snd, AddCommGrpCat.zero_apply]
  have h3 : ((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom inlG).1.2 = 0 := by
    have h' : ((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom inlG).1.2 =
        (biprod.snd : G ⊞ A ⟶ A) ((biprod.inl : G ⟶ G ⊞ A) g) :=
      congrArg (fun f : (AbSES.trivial A G).middle ⟶ A ↦ f inlG)
        (pullbackCompTrivialComponentIso_inv_projection E₀ Y)
    rw [h', ← AddCommGrpCat.comp_apply, biprod.inl_snd, AddCommGrpCat.zero_apply]
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h1 h2)) h3)

private theorem pullbackCompTrivialComponentIso_inv_inr_fst (E₀ : AbSES B A) (Y : AbSES B G)
    (a : A) :
    pullbackFst E₀.inclusion (pullback E₀.projection Y)
        ((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom ((biprod.inr : A ⟶ G ⊞ A) a)) =
      ⟨((0 : Y.middle), E₀.inclusion a), by
        change Y.projection 0 = E₀.projection (E₀.inclusion a)
        rw [map_zero, E₀.projection_inclusion]⟩ := by
  let inrA : (AbSES.trivial A G).middle := (biprod.inr : A ⟶ G ⊞ A) a
  have h1 : (((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom inrA).1).1.1.1 = 0 := by
    have h' : (((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom inrA).1).1.1.1 =
        Y.inclusion ((biprod.fst : G ⊞ A ⟶ G) ((biprod.inr : A ⟶ G ⊞ A) a)) :=
      congrArg (fun f : (AbSES.trivial A G).middle ⟶ Y.middle ↦ f inrA)
        (pullbackCompTrivialComponentIso_inv_fst_fst E₀ Y)
    rw [h', ← map_zero Y.inclusion.hom]; congr 1
    rw [← AddCommGrpCat.comp_apply, biprod.inr_fst, AddCommGrpCat.zero_apply]
  have h2 : (((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom inrA).1).1.1.2 =
      E₀.inclusion a := by
    have h' : (((pullbackCompTrivialComponentIso E₀ Y).inv.iso.hom inrA).1).1.1.2 =
        E₀.inclusion ((biprod.snd : G ⊞ A ⟶ A) ((biprod.inr : A ⟶ G ⊞ A) a)) :=
      congrArg (fun f : (AbSES.trivial A G).middle ⟶ E₀.middle ↦ f inrA)
        (pullbackCompTrivialComponentIso_inv_fst_projection E₀ Y)
    rw [h']; congr 1
    rw [← AddCommGrpCat.comp_apply, biprod.inr_snd, AddCommGrpCat.id_apply]
  exact Subtype.ext (Prod.ext h1 h2)

/-- Naturality square relating `pullbackQuotientSESIso E₀ F triv` and
`pullbackCompTrivialComponentIso E₀ (quotientSES E₀ F triv)`. -/
theorem cxfibPullbackObjQuotient_comm (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) :
    pullbackMap E₀.inclusion (pullbackQuotientSESIso E₀ F triv).hom ≫ triv.hom =
      (pullbackCompTrivialComponentIso E₀ (quotientSES E₀ F triv)).hom := by
  let Q := quotientSES E₀ F triv
  let q := pullbackQuotientSESIso E₀ F triv
  have hinv :
      (pullbackCompTrivialComponentIso E₀ Q).inv ≫ pullbackMap E₀.inclusion q.hom = triv.inv := by
    apply PathDataIso.hom_ext
    apply pullback_hom_ext
    · apply biprod.hom_ext'
      · ext g
        let inlG : (AbSES.trivial A G).middle := (biprod.inl : G ⟶ G ⊞ A) g
        have htrivL : triv.inv.iso.hom inlG = (pullback E₀.inclusion F).inclusion g :=
          congrArg (fun f : G ⟶ (pullback E₀.inclusion F).middle ↦ f g) triv.inv.comm_left
        change q.hom.iso.hom (pullbackFst E₀.inclusion (pullback E₀.projection Q)
            ((pullbackCompTrivialComponentIso E₀ Q).inv.iso.hom inlG)) =
          pullbackFst E₀.inclusion F (triv.inv.iso.hom inlG)
        rw [pullbackCompTrivialComponentIso_inv_inl, htrivL]
        exact congrArg (fun f : G ⟶ F.middle ↦ f g) q.hom.comm_left
      · ext a
        let inrA : (AbSES.trivial A G).middle := (biprod.inr : A ⟶ G ⊞ A) a
        change q.hom.iso.hom (pullbackFst E₀.inclusion (pullback E₀.projection Q)
            ((pullbackCompTrivialComponentIso E₀ Q).inv.iso.hom inrA)) =
          quotientSection E₀ F triv a
        rw [pullbackCompTrivialComponentIso_inv_inr_fst, pullbackQuotientSESIso_hom_quotientSection]
    · simp only [abSES_comp_iso, Iso.trans_hom, Category.assoc, pullbackMap_iso_hom,
        pullbackLift_projection]
      rw [pullbackCompTrivialComponentIso_inv_projection]
      have htrivR : triv.inv.iso.hom ≫ (pullback E₀.inclusion F).projection = biprod.snd := by
        simpa using triv.inv.comm_right
      rw [htrivR]
  rw [← Iso.eq_comp_inv, ← hinv, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Isomorphism `(cxfibPullback E₀ G).obj (quotientSES E₀ F triv) ≅ ⟨F, triv⟩` in the homotopy
fibre of `pullbackFunctor E₀.inclusion G`. -/
noncomputable def cxfibPullbackObjQuotientIso (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) :
    (cxfibPullback E₀ G).obj (quotientSES E₀ F triv) ≅ ⟨F, triv⟩ where
  hom :=
    { hom := (pullbackQuotientSESIso E₀ F triv).hom
      comm := cxfibPullbackObjQuotient_comm E₀ F triv }
  inv :=
    { hom := (pullbackQuotientSESIso E₀ F triv).inv
      comm := by
        let Q := quotientSES E₀ F triv
        have hhom := cxfibPullbackObjQuotient_comm E₀ F triv
        change pullbackMap E₀.inclusion (pullbackQuotientSESIso E₀ F triv).inv ≫
          (pullbackCompTrivialComponentIso E₀ Q).hom = triv.hom
        rw [← hhom, ← Category.assoc]
        have hcomp :
            pullbackMap E₀.inclusion (pullbackQuotientSESIso E₀ F triv).inv ≫
              pullbackMap E₀.inclusion (pullbackQuotientSESIso E₀ F triv).hom =
            𝟙 (pullback E₀.inclusion F) := by
          change (pullbackFunctor E₀.inclusion G).map
              (pullbackQuotientSESIso E₀ F triv).inv ≫
            (pullbackFunctor E₀.inclusion G).map
              (pullbackQuotientSESIso E₀ F triv).hom = _
          rw [← (pullbackFunctor E₀.inclusion G).map_comp,
            (pullbackQuotientSESIso E₀ F triv).inv_hom_id,
            (pullbackFunctor E₀.inclusion G).map_id]; rfl
        rw [hcomp, Category.id_comp] }
  hom_inv_id := by
    apply HomotopyFiber.hom_ext
    exact (pullbackQuotientSESIso E₀ F triv).hom_inv_id
  inv_hom_id := by
    apply HomotopyFiber.hom_ext
    exact (pullbackQuotientSESIso E₀ F triv).inv_hom_id

private theorem pullbackFst_projection_surjective (E₀ : AbSES B A) (Y : AbSES B G) :
    Function.Surjective (pullbackFst E₀.projection Y) := by
  intro y
  obtain ⟨e, he⟩ := E₀.projection_surjective (Y.projection y)
  exact ⟨⟨(y, e), he.symm⟩, rfl⟩

private theorem cxfibPullback_full_lift {E₀ : AbSES B A} {Y₁ Y₂ : AbSES B G}
    (φ : (cxfibPullback E₀ G).obj Y₁ ⟶ (cxfibPullback E₀ G).obj Y₂) :
    ∃ f : Y₁ ⟶ Y₂, (cxfibPullback E₀ G).map f = φ := by
  let ψ₀ : pullback E₀.projection Y₁ ⟶ pullback E₀.projection Y₂ := φ.hom
  have hcomm :
      (pullbackCompTrivialComponentIso E₀ Y₁).inv ≫ pullbackMap E₀.inclusion ψ₀ =
        (pullbackCompTrivialComponentIso E₀ Y₂).inv := by
    have h : pullbackMap E₀.inclusion ψ₀ ≫ (pullbackCompTrivialComponentIso E₀ Y₂).hom =
        (pullbackCompTrivialComponentIso E₀ Y₁).hom := φ.comm
    rw [Iso.inv_comp_eq, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hfix :
      ∀ a : A,
        ψ₀.iso.hom
            ⟨(0, E₀.inclusion a), by
              change Y₁.projection 0 = E₀.projection (E₀.inclusion a)
              rw [map_zero, E₀.projection_inclusion]⟩ =
          ⟨(0, E₀.inclusion a), by
            change Y₂.projection 0 = E₀.projection (E₀.inclusion a)
            rw [map_zero, E₀.projection_inclusion]⟩ := by
    intro a
    let inrA : (AbSES.trivial A G).middle := (biprod.inr : A ⟶ G ⊞ A) a
    have hcomp := congrArg
      (fun p : PathDataIso (AbSES.trivial A G) (pullback E₀.inclusion (pullback E₀.projection Y₂)) ↦
        (pullbackFst E₀.inclusion (pullback E₀.projection Y₂)) (p.iso.hom inrA))
      hcomm
    have hlhs :
        (pullbackFst E₀.inclusion (pullback E₀.projection Y₂))
            (((pullbackCompTrivialComponentIso E₀ Y₁).inv ≫
              pullbackMap E₀.inclusion ψ₀).iso.hom inrA) =
          ψ₀.iso.hom
            ⟨(0, E₀.inclusion a), by
              change Y₁.projection 0 = E₀.projection (E₀.inclusion a)
              rw [map_zero, E₀.projection_inclusion]⟩ := by
      change ψ₀.iso.hom
          (pullbackFst E₀.inclusion (pullback E₀.projection Y₁)
            ((pullbackCompTrivialComponentIso E₀ Y₁).inv.iso.hom inrA)) = _
      rw [pullbackCompTrivialComponentIso_inv_inr_fst]
    rw [hlhs, pullbackCompTrivialComponentIso_inv_inr_fst] at hcomp
    exact hcomp
  let π₁ : (pullback E₀.projection Y₁).middle →+ Y₁.middle := (pullbackFst E₀.projection Y₁).hom
  let g₁ : (pullback E₀.projection Y₁).middle →+ Y₂.middle :=
    (ψ₀.iso.hom ≫ pullbackFst E₀.projection Y₂).hom
  have hker : π₁.ker ≤ g₁.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx ⊢
    have hx1 : x.1.1 = 0 := hx
    have he : E₀.projection x.1.2 = 0 := by rw [← x.2, hx1, map_zero]
    obtain ⟨a, ha⟩ := (E₀.exists_inclusion_eq_iff x.1.2).mpr he
    have hx_eq :
        x =
          ⟨(0, E₀.inclusion a), by
            change Y₁.projection 0 = E₀.projection (E₀.inclusion a)
            rw [map_zero, E₀.projection_inclusion]⟩ :=
      Subtype.ext (Prod.ext hx1 ha.symm)
    change (ψ₀.iso.hom x).1.1 = 0
    rw [hx_eq, hfix a]
  let ψ : Y₁.middle ⟶ Y₂.middle := AddCommGrpCat.ofHom
    ((QuotientAddGroup.lift π₁.ker g₁ hker).comp
      (QuotientAddGroup.quotientKerEquivOfSurjective π₁
        (pullbackFst_projection_surjective E₀ Y₁)).symm.toAddMonoidHom)
  have hψ_compat :
      pullbackFst E₀.projection Y₁ ≫ ψ = ψ₀.iso.hom ≫ pullbackFst E₀.projection Y₂ := by
    ext x
    change (QuotientAddGroup.lift π₁.ker g₁ hker)
        ((QuotientAddGroup.quotientKerEquivOfSurjective π₁
          (pullbackFst_projection_surjective E₀ Y₁)).symm
          ((QuotientAddGroup.quotientKerEquivOfSurjective π₁
            (pullbackFst_projection_surjective E₀ Y₁)) (QuotientAddGroup.mk x))) =
      g₁ x
    rw [AddEquiv.symm_apply_apply, QuotientAddGroup.lift_mk]
  let pd : PathData Y₁ Y₂ :=
    { hom := ψ
      comm_left := by
        rw [← pullbackFst_inclusion E₀.projection Y₁, Category.assoc, hψ_compat,
          ← Category.assoc, ψ₀.comm_left, pullbackFst_inclusion]
      comm_right := by
        have hepi : Epi (pullbackFst E₀.projection Y₁) :=
          (AddCommGrpCat.epi_iff_surjective _).mpr (pullbackFst_projection_surjective E₀ Y₁)
        rw [← cancel_epi (pullbackFst E₀.projection Y₁), ← Category.assoc, hψ_compat,
          Category.assoc, pullbackFst_projection, ← Category.assoc ψ₀.iso.hom,
          ψ₀.comm_right, pullbackFst_projection] }
  refine ⟨pd.toPathDataIso, ?_⟩
  apply HomotopyFiber.hom_ext
  apply PathDataIso.hom_ext
  apply pullback_hom_ext
  · change (pullbackMap E₀.projection pd.toPathDataIso).iso.hom ≫ pullbackFst E₀.projection Y₂ =
      ψ₀.iso.hom ≫ pullbackFst E₀.projection Y₂
    rw [pullbackMap_iso_hom, pullbackLift_fst, pd.toPathDataIso_iso_hom, hψ_compat]
  · change (pullbackMap E₀.projection pd.toPathDataIso).iso.hom ≫
        (pullback E₀.projection Y₂).projection =
      ψ₀.iso.hom ≫ (pullback E₀.projection Y₂).projection
    rw [pullbackMap_iso_hom, pullbackLift_projection, ψ₀.comm_right]

/-- The comparison functor `cxfibPullback E₀ G` is an equivalence of categories. -/
theorem cxfibPullback_isEquivalence (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    (cxfibPullback E₀ G).IsEquivalence where
  faithful :=
    { map_injective := fun {Y₁ Y₂} {f₁ f₂} h ↦ by
        have hhom := congrArg HomotopyFiberHom.hom h
        change pullbackMap E₀.projection f₁ = pullbackMap E₀.projection f₂ at hhom
        have hfst : pullbackFst E₀.projection Y₁ ≫ f₁.iso.hom =
            pullbackFst E₀.projection Y₁ ≫ f₂.iso.hom := by
          have h1 := congrArg
            (fun p : PathDataIso (pullback E₀.projection Y₁) (pullback E₀.projection Y₂) ↦
              p.iso.hom ≫ pullbackFst E₀.projection Y₂) hhom
          simpa [pullbackMap_iso_hom, pullbackLift_fst] using h1
        have hepi : Epi (pullbackFst E₀.projection Y₁) :=
          (AddCommGrpCat.epi_iff_surjective _).mpr (pullbackFst_projection_surjective E₀ Y₁)
        apply PathDataIso.hom_ext
        exact (cancel_epi (pullbackFst E₀.projection Y₁)).mp hfst }
  full := { map_surjective := fun φ ↦ cxfibPullback_full_lift φ }
  essSurj :=
    { mem_essImage := fun ⟨F, triv⟩ ↦
        ⟨quotientSES E₀ F triv, ⟨cxfibPullbackObjQuotientIso E₀ F triv⟩⟩ }

/-- Contraction of the fibre of `cxfibPullback E₀ G` over `⟨F, triv⟩`: any `(Y, q')` in the
fibre over `⟨F, triv⟩` is canonically isomorphic to `(quotientSES E₀ F triv, q)` in
`HomotopyFiber (cxfibPullback E₀ G) ⟨F, triv⟩`. -/
noncomputable def cxfibPullback_fiber_iso (E₀ : AbSES B A) (F : AbSES E₀.middle G)
    (triv : pullback E₀.inclusion F ≅ AbSES.trivial A G) (Y : AbSES B G)
    (q' : (cxfibPullback E₀ G).obj Y ≅ ⟨F, triv⟩) :
    (⟨quotientSES E₀ F triv, cxfibPullbackObjQuotientIso E₀ F triv⟩ :
      HomotopyFiber (cxfibPullback E₀ G) ⟨F, triv⟩) ≅ ⟨Y, q'⟩ := by
  have := cxfibPullback_isEquivalence E₀ G
  exact HomotopyFiber.isoMk
    ((cxfibPullback E₀ G).preimageIso (cxfibPullbackObjQuotientIso E₀ F triv ≪≫ q'.symm))
    (by
      rw [Functor.preimageIso_hom, Functor.map_preimage]
      simp)

/-- For any short exact sequence `0 → A →[i] E →[p] B → 0` and abelian group `G`, pullback induces
a fibre sequence `AbSES B G ⥤ AbSES E G ⥤ AbSES A G` of pointed groupoids. -/
theorem pullback_isFibreSequence (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    IsFibreSequence (pullbackPointedFunctor E₀.projection G)
      (pullbackPointedFunctor E₀.inclusion G) :=
  IsFibreSequence.ofEquivalence (pullbackCompTrivialIso E₀ G) (pullbackCompTrivialIso_pt E₀ G)
    (cxfibPullback_isEquivalence E₀ G)

end PullbackFibreSequence

section RetakhNaturality

/- Naturality of Retakh's isomorphism under pullback (`pi1Map_pullback_retakhForward` and
`retakhBackward_pi1Map_pullback`, `\label{eq:loops-hom}` of `yext.tex:717-727`) is exported from
`Papers.arxiv_2302_12678.PullbackPushout` and brought into scope via `BaerSum`. -/

end RetakhNaturality

section SixTermExactSequence

variable {B A : AddCommGrpCat.{u}}

/-- The connecting map `(A ⟶ G) → Ext1 B G` associated to a short exact sequence `E₀ : AbSES B A`,
sending `φ : A ⟶ G` to the class of the pushout `pushout φ E₀`. -/
noncomputable def connectingHom (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (φ : A ⟶ G) :
    Ext1 B G :=
  Ext1.mk (pushout φ E₀)

/-- Canonical isomorphism identifying `pushout φ E₀` with the quotient extension
`quotientSES E₀ (AbSES.trivial E₀.middle G) (pullbackTrivialIso E₀.inclusion G ≪≫
(retakhForward φ).toIso)` associated to the loop `retakhForward φ`. -/
noncomputable def quotientSES_fiberTwist_iso (E₀ : AbSES B A) (G : AddCommGrpCat.{u})
    (φ : A ⟶ G) :
    pushout φ E₀ ≅
      quotientSES E₀ (AbSES.trivial E₀.middle G)
        (pullbackTrivialIso E₀.inclusion G ≪≫
          ((retakhForward φ).toIso : AbSES.trivial A G ≅ AbSES.trivial A G)) := by
  let triv :
      pullback E₀.inclusion (AbSES.trivial E₀.middle G) ≅ AbSES.trivial A G :=
    pullbackTrivialIso E₀.inclusion G ≪≫
      ((retakhForward φ).toIso : AbSES.trivial A G ≅ AbSES.trivial A G)
  let mkHom : G ⊞ E₀.middle ⟶
      (quotientSES E₀ (AbSES.trivial E₀.middle G) triv).middle :=
    AddCommGrpCat.ofHom
      (QuotientAddGroup.mk' (quotientSubgroup E₀ (AbSES.trivial E₀.middle G) triv))
  have hsec_hom :
      (quotientSection E₀ (AbSES.trivial E₀.middle G) triv : A ⟶ G ⊞ E₀.middle) =
        (-φ) ≫ (biprod.inl : G ⟶ G ⊞ E₀.middle) +
          E₀.inclusion ≫ (biprod.inr : E₀.middle ⟶ G ⊞ E₀.middle) := by
    have hr :
        (biprod.inr : A ⟶ G ⊞ A) ≫ retakhForwardHom (-φ) =
          (biprod.inr : A ⟶ G ⊞ A) + (-φ) ≫ (biprod.inl : G ⟶ G ⊞ A) := by
      change (biprod.inr : A ⟶ G ⊞ A) ≫
          (𝟙 (G ⊞ A) + (biprod.snd : G ⊞ A ⟶ A) ≫ (-φ) ≫ (biprod.inl : G ⟶ G ⊞ A)) = _
      rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc, ← Category.assoc,
        biprod.inr_snd, Category.id_comp]
    have hpf :
        ((pullbackTrivialIso E₀.inclusion G).inv.iso.hom ≫
            pullbackFst E₀.inclusion (AbSES.trivial E₀.middle G) : G ⊞ A ⟶ G ⊞ E₀.middle) =
          (biprod.fst : G ⊞ A ⟶ G) ≫ (biprod.inl : G ⟶ G ⊞ E₀.middle) +
            (biprod.snd : G ⊞ A ⟶ A) ≫ E₀.inclusion ≫
              (biprod.inr : E₀.middle ⟶ G ⊞ E₀.middle) :=
      pullbackLift_fst _ _ (by simp [Preadditive.add_comp])
    change ((biprod.inr : A ⟶ G ⊞ A) ≫ retakhForwardHom (-φ)) ≫
        ((pullbackTrivialIso E₀.inclusion G).inv.iso.hom ≫
          pullbackFst E₀.inclusion (AbSES.trivial E₀.middle G) : G ⊞ A ⟶ G ⊞ E₀.middle) = _
    rw [hr, hpf]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      biprod.inr_fst_assoc, biprod.inr_snd_assoc, biprod.inl_fst_assoc, biprod.inl_snd_assoc,
      Limits.zero_comp, Limits.comp_zero, zero_add, add_zero]
  let ψ : E₀.middle ⟶ (quotientSES E₀ (AbSES.trivial E₀.middle G) triv).middle :=
    (biprod.inr : E₀.middle ⟶ G ⊞ E₀.middle) ≫ mkHom
  refine pushoutCharacterisationIso ψ ?_ ?_
  · have hq0 :
        (quotientSection E₀ (AbSES.trivial E₀.middle G) triv : A ⟶ G ⊞ E₀.middle) ≫
          mkHom = 0 := by
      ext a
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    have hq0' :
        ((-φ) ≫ (biprod.inl : G ⟶ G ⊞ E₀.middle) +
            E₀.inclusion ≫ (biprod.inr : E₀.middle ⟶ G ⊞ E₀.middle)) ≫ mkHom = 0 := by
      rw [← hsec_hom]
      exact hq0
    rw [Preadditive.add_comp, Preadditive.neg_comp, Preadditive.neg_comp,
      Category.assoc, Category.assoc] at hq0'
    have hincl :
        (quotientSES E₀ (AbSES.trivial E₀.middle G) triv).inclusion =
          (biprod.inl : G ⟶ G ⊞ E₀.middle) ≫ mkHom := rfl
    rw [hincl]
    exact (eq_of_neg_add_eq_zero hq0').symm
  · have hmk_proj :
        mkHom ≫ (quotientSES E₀ (AbSES.trivial E₀.middle G) triv).projection =
          (biprod.snd : G ⊞ E₀.middle ⟶ E₀.middle) ≫ E₀.projection := by
      ext y
      exact quotientSES_projection_mk E₀ (AbSES.trivial E₀.middle G) triv y
    change ((biprod.inr : E₀.middle ⟶ G ⊞ E₀.middle) ≫ mkHom) ≫
        (quotientSES E₀ (AbSES.trivial E₀.middle G) triv).projection = E₀.projection
    rw [Category.assoc, hmk_proj, ← Category.assoc, biprod.inr_snd, Category.id_comp]

/-- Identification of the homotopy-theoretic connecting map (for the canonical trivialization
`pullbackCompTrivialIso E₀ G`) with the pushout connecting map `connectingHom E₀ G`. -/
theorem connectingPi1Pi0_pullback_retakhForward (E₀ : AbSES B A) (G : AddCommGrpCat.{u})
    (φ : A ⟶ G) :
    connectingPi1Pi0Of (pullbackCompTrivialIso E₀ G) (cxfibPullback_isEquivalence E₀ G)
        (retakhForward φ) =
      connectingHom E₀ G φ := by
  have := cxfibPullback_isEquivalence E₀ G
  let p := pullbackPointedFunctor E₀.inclusion G
  let fibObj := fiberTwist p (retakhForward φ)
  let pre := (cxfibPullback E₀ G).objPreimage fibObj
  have e₁ : (cxfibPullback E₀ G).obj pre ≅ fibObj :=
    (cxfibPullback E₀ G).objObjPreimageIso fibObj
  have e₂ :
      (cxfibPullback E₀ G).obj (quotientSES E₀ fibObj.obj fibObj.iso) ≅ fibObj :=
    cxfibPullbackObjQuotientIso E₀ fibObj.obj fibObj.iso
  have e₃ : pre ≅ quotientSES E₀ fibObj.obj fibObj.iso :=
    (cxfibPullback E₀ G).preimageIso (e₁ ≪≫ e₂.symm)
  have e₄ : pushout φ E₀ ≅ quotientSES E₀ fibObj.obj fibObj.iso :=
    quotientSES_fiberTwist_iso E₀ G φ
  exact Ext1.mk_eq_mk_iff_iso.mpr ⟨e₃ ≪≫ e₄.symm⟩

/-- Precomposition with `E₀.projection` is injective on `(B ⟶ G) → (E₀.middle ⟶ G)`. -/
theorem precomp_projection_injective (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    Function.Injective (fun f : B ⟶ G ↦ E₀.projection ≫ f) := by
  intro f₁ f₂ h
  refine AddCommGrpCat.ext fun b ↦ ?_
  obtain ⟨e, rfl⟩ := E₀.projection_surjective b
  exact congrArg (fun k : E₀.middle ⟶ G ↦ k e) h

/-- Exactness at `E₀.middle ⟶ G`: `E₀.inclusion ≫ f = 0` if and only if `f` factors through
`E₀.projection`. -/
theorem precomp_inclusion_eq_zero_iff (E₀ : AbSES B A) (G : AddCommGrpCat.{u})
    (f : E₀.middle ⟶ G) :
    E₀.inclusion ≫ f = 0 ↔ ∃ h : B ⟶ G, E₀.projection ≫ h = f := by
  refine ⟨fun hf ↦ ⟨(CokernelCofork.IsColimit.desc' E₀.isColimitCokernelCofork f hf).1,
      (CokernelCofork.IsColimit.desc' E₀.isColimitCokernelCofork f hf).2⟩, ?_⟩
  rintro ⟨h, rfl⟩
  rw [← Category.assoc, AbSES.inclusion_comp_projection, Limits.zero_comp]

/-- Exactness at `A ⟶ G`: `connectingHom E₀ G φ = Ext1.pt B G` if and only if `φ` extends along
`E₀.inclusion`. -/
theorem connectingHom_eq_pt_iff (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (φ : A ⟶ G) :
    connectingHom E₀ G φ = Ext1.pt B G ↔ ∃ f : E₀.middle ⟶ G, E₀.inclusion ≫ f = φ := by
  rw [connectingHom, Ext1.mk_eq_pt_iff_splits, AbSES.splits_iff_exists_retraction]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨pushoutInr φ E₀ ≫ r, ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨pushoutDesc (𝟙 G) f (by simp [hf]), pushout_inclusion_desc _ _ _⟩⟩
  rw [← Category.assoc, pushoutInr_inclusion, Category.assoc, hr, Category.comp_id]

/-- On the existentially chosen `connectingPi1Pi0 (pullback_isFibreSequence E₀ G)`, vanishing
coincides with vanishing of `connectingHom E₀ G`. -/
theorem connectingPi1Pi0_pullback_retakhForward_eq_pt_iff (E₀ : AbSES B A)
    (G : AddCommGrpCat.{u}) (φ : A ⟶ G) :
    connectingPi1Pi0 (pullback_isFibreSequence E₀ G) (retakhForward φ) = Ext1.pt B G ↔
      connectingHom E₀ G φ = Ext1.pt B G := by
  change connectingPi1Pi0 (pullback_isFibreSequence E₀ G) (retakhForward φ) =
      pi0Pt (abSESPointedGroupoid B G) ↔
    connectingHom E₀ G φ = Ext1.pt B G
  rw [connectingPi1Pi0_fibreSequence_eq_pt_iff, connectingHom_eq_pt_iff]
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨retakhBackward δ, ?_⟩
    have h' := congrArg retakhBackward hδ
    rw [retakhBackward_pi1Map_pullback, retakhBackward_retakhForward] at h'
    exact h'
  · rintro ⟨f, hf⟩
    exact ⟨retakhForward f, by rw [pi1Map_pullback_retakhForward, hf]⟩

/-- Exactness at `Ext1 B G`: `pullbackExt1 E₀.projection x = Ext1.pt E₀.middle G` if and only if
`x` lies in the image of `connectingHom E₀ G`. -/
theorem pullbackExt1_projection_eq_pt_iff (E₀ : AbSES B A) (G : AddCommGrpCat.{u})
    (x : Ext1 B G) :
    pullbackExt1 E₀.projection x = Ext1.pt E₀.middle G ↔
      ∃ φ : A ⟶ G, connectingHom E₀ G φ = x := by
  obtain ⟨X, rfl⟩ := Ext1.exists_rep x
  rw [pullbackExt1_mk, Ext1.mk_eq_pt_iff_splits]
  constructor
  · rintro ⟨s, hs⟩
    let h₂ : E₀.middle ⟶ X.middle := s ≫ pullbackFst E₀.projection X
    have hh₂_proj : h₂ ≫ X.projection = E₀.projection := by
      dsimp [h₂]
      rw [Category.assoc, pullbackFst_projection, ← Category.assoc, hs, Category.id_comp]
    have hzero : (E₀.inclusion ≫ h₂) ≫ X.projection = 0 := by
      rw [Category.assoc, hh₂_proj, AbSES.inclusion_comp_projection]
    let k := KernelFork.IsLimit.lift' X.isLimitKernelFork (E₀.inclusion ≫ h₂) hzero
    refine ⟨k.1, ?_⟩
    rw [connectingHom]
    exact Ext1.mk_eq_mk_iff.mpr ⟨(pushoutCharacterisationIso h₂ k.2.symm hh₂_proj).hom⟩
  · rintro ⟨φ, hφ⟩
    have hsplit : (pullback E₀.projection (pushout φ E₀)).Splits :=
      ⟨pullbackLift (pushoutInr φ E₀) (𝟙 E₀.middle) (by simp), pullbackLift_projection _ _ _⟩
    obtain ⟨p⟩ := Ext1.mk_eq_mk_iff.mp hφ
    have hiso : pullback E₀.projection (pushout φ E₀) ≅ pullback E₀.projection X :=
      (pullbackFunctor E₀.projection G).mapIso p.toCatIso
    rw [← Ext1.mk_eq_pt_iff_splits] at hsplit ⊢
    exact (Ext1.mk_eq_mk_iff.mpr ⟨hiso.hom⟩).symm.trans hsplit

/-- Exactness at `Ext1 E₀.middle G`: `pullbackExt1 E₀.inclusion y = Ext1.pt A G` if and only if
`y` lies in the image of `pullbackExt1 E₀.projection`. -/
theorem pullbackExt1_inclusion_eq_pt_iff (E₀ : AbSES B A) (G : AddCommGrpCat.{u})
    (y : Ext1 E₀.middle G) :
    pullbackExt1 E₀.inclusion y = Ext1.pt A G ↔
      ∃ x : Ext1 B G, pullbackExt1 E₀.projection x = y :=
  pi0Map_eq_pt_iff_mem_range_pi0Map (pullback_isFibreSequence E₀ G) y

/-- The connecting map `(A ⟶ G) →+ Ext1 B G` as an additive group homomorphism under the Baer
sum. -/
noncomputable def connectingAddMonoidHom (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    (A ⟶ G) →+ Ext1 B G where
  toFun := connectingHom E₀ G
  map_zero' := (connectingHom_eq_pt_iff E₀ G 0).mpr ⟨0, Limits.comp_zero⟩
  map_add' φ₁ φ₂ := pushoutExt1_add φ₁ φ₂ (Ext1.mk E₀)

@[simp]
theorem connectingAddMonoidHom_apply (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (φ : A ⟶ G) :
    connectingAddMonoidHom E₀ G φ = connectingHom E₀ G φ :=
  rfl

/-- The six-term exact sequence
`Hom(B, G) → Hom(E₀.middle, G) → Hom(A, G) → Ext1(B, G) → Ext1(E₀.middle, G) → Ext1(A, G)`
as a `ComposableArrows AddCommGrpCat.{u + 1} 5`. -/
noncomputable def sixTermSequence (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    ComposableArrows AddCommGrpCat.{u + 1} 5 :=
  let precomp {X Y : AddCommGrpCat.{u}} (f : X ⟶ Y) :
      AddCommGrpCat.of (ULift.{u + 1} (Y ⟶ G)) ⟶ AddCommGrpCat.of (ULift.{u + 1} (X ⟶ G)) :=
    AddCommGrpCat.ofHom
      { toFun := fun g ↦ ULift.up (f ≫ g.down)
        map_zero' := ULift.ext Limits.comp_zero
        map_add' := fun g₁ g₂ ↦ ULift.ext (Preadditive.comp_add _ _ _ f g₁.down g₂.down) }
  let conn :
      AddCommGrpCat.of (ULift.{u + 1} (A ⟶ G)) ⟶ AddCommGrpCat.of (Ext1 B G) :=
    AddCommGrpCat.ofHom
      { toFun := fun φ ↦ connectingAddMonoidHom E₀ G φ.down
        map_zero' := (connectingAddMonoidHom E₀ G).map_zero
        map_add' := fun φ₁ φ₂ ↦ (connectingAddMonoidHom E₀ G).map_add φ₁.down φ₂.down }
  ComposableArrows.mk₅
    (precomp E₀.projection)
    (precomp E₀.inclusion)
    conn
    (AddCommGrpCat.ofHom (pullbackExt1AddMonoidHom E₀.projection G))
    (AddCommGrpCat.ofHom (pullbackExt1AddMonoidHom E₀.inclusion G))

/-- The first arrow `Hom(B, G) ⟶ Hom(E₀.middle, G)` in `sixTermSequence E₀ G` is a
monomorphism. -/
theorem sixTermSequence_mono_zero (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    Mono ((sixTermSequence E₀ G).map' 0 1) := by
  rw [AddCommGrpCat.mono_iff_injective]
  intro f₁ f₂ h
  apply ULift.ext
  exact precomp_projection_injective E₀ G (congrArg ULift.down h)

private theorem sixTermSequence_exact_step0 (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    (ComposableArrows.mk₂ ((sixTermSequence E₀ G).map' 0 1)
      ((sixTermSequence E₀ G).map' 1 2)).Exact := by
  have w₀ : (sixTermSequence E₀ G).map' 0 1 ≫ (sixTermSequence E₀ G).map' 1 2 = 0 := by
    refine AddCommGrpCat.ext fun f ↦ ULift.ext ?_
    change E₀.inclusion ≫ E₀.projection ≫ f.down = 0
    rw [← Category.assoc, AbSES.inclusion_comp_projection, Limits.zero_comp]
  refine ComposableArrows.exact₂_mk _ w₀ ?_
  rw [ShortComplex.ab_exact_iff]
  intro f hf
  obtain ⟨h, hh⟩ := (precomp_inclusion_eq_zero_iff E₀ G f.down).mp (congrArg ULift.down hf)
  exact ⟨ULift.up h, ULift.ext hh⟩

private theorem sixTermSequence_exact_step1 (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    (ComposableArrows.mk₂ ((sixTermSequence E₀ G).map' 1 2)
      ((sixTermSequence E₀ G).map' 2 3)).Exact := by
  have w₁ : (sixTermSequence E₀ G).map' 1 2 ≫ (sixTermSequence E₀ G).map' 2 3 = 0 := by
    refine AddCommGrpCat.ext fun f ↦ ?_
    exact (connectingHom_eq_pt_iff E₀ G (E₀.inclusion ≫ f.down)).mpr ⟨f.down, rfl⟩
  refine ComposableArrows.exact₂_mk _ w₁ ?_
  rw [ShortComplex.ab_exact_iff]
  intro φ hφ
  obtain ⟨f, hf⟩ := (connectingHom_eq_pt_iff E₀ G φ.down).mp hφ
  exact ⟨ULift.up f, ULift.ext hf⟩

private theorem sixTermSequence_exact_step2 (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    (ComposableArrows.mk₂ ((sixTermSequence E₀ G).map' 2 3)
      ((sixTermSequence E₀ G).map' 3 4)).Exact := by
  have w₂ : (sixTermSequence E₀ G).map' 2 3 ≫ (sixTermSequence E₀ G).map' 3 4 = 0 := by
    refine AddCommGrpCat.ext fun φ ↦ ?_
    exact (pullbackExt1_projection_eq_pt_iff E₀ G (connectingHom E₀ G φ.down)).mpr ⟨φ.down, rfl⟩
  refine ComposableArrows.exact₂_mk _ w₂ ?_
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  obtain ⟨φ, hφ⟩ := (pullbackExt1_projection_eq_pt_iff E₀ G x).mp hx
  exact ⟨ULift.up φ, hφ⟩

private theorem sixTermSequence_exact_step3 (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    (ComposableArrows.mk₂ ((sixTermSequence E₀ G).map' 3 4)
      ((sixTermSequence E₀ G).map' 4 5)).Exact := by
  have w₃ : (sixTermSequence E₀ G).map' 3 4 ≫ (sixTermSequence E₀ G).map' 4 5 = 0 := by
    refine AddCommGrpCat.ext fun x ↦ ?_
    exact (pullbackExt1_inclusion_eq_pt_iff E₀ G (pullbackExt1 E₀.projection x)).mpr ⟨x, rfl⟩
  refine ComposableArrows.exact₂_mk _ w₃ ?_
  rw [ShortComplex.ab_exact_iff]
  intro y hy
  exact (pullbackExt1_inclusion_eq_pt_iff E₀ G y).mp hy

/-- Exactness of the six-term sequence `sixTermSequence E₀ G` in `AddCommGrpCat.{u + 1}`
(Proposition `\label{prop:six-term}` / Mac Lane Theorem III.3.4). -/
theorem sixTermSequence_exact (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    (sixTermSequence E₀ G).Exact := by
  refine ComposableArrows.exact_of_δ₀ (sixTermSequence_exact_step0 E₀ G) ?_
  refine ComposableArrows.exact_of_δ₀ (sixTermSequence_exact_step1 E₀ G) ?_
  refine ComposableArrows.exact_of_δ₀ (sixTermSequence_exact_step2 E₀ G) ?_
  exact sixTermSequence_exact_step3 E₀ G

end SixTermExactSequence

section CyclicGroups

/-- The short exact sequence `0 → ℤ →[n·] ℤ → ℤ/n → 0` for a positive integer `n`. -/
def cyclicSES (n : ℕ) [NeZero n] :
    AbSES (AddCommGrpCat.of (ZMod n)) (AddCommGrpCat.of ℤ) where
  middle := AddCommGrpCat.of ℤ
  inclusion := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (n : ℤ))
  projection := AddCommGrpCat.ofHom (Int.castAddHom (ZMod n))
  inclusion_injective := fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) h
  projection_surjective := fun y ↦ let ⟨a, ha⟩ := ZMod.intCast_surjective (n := n) y; ⟨a, ha⟩
  range_inclusion_eq_ker_projection := by
    ext x
    rw [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_ofHom, AddMonoidHom.mem_range,
      AddMonoidHom.mem_ker]
    change (∃ y : ℤ, (n : ℤ) * y = x) ↔ (x : ZMod n) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun _ ↦ eq_comm

@[simp]
theorem cyclicSES_middle (n : ℕ) [NeZero n] : (cyclicSES n).middle = AddCommGrpCat.of ℤ := rfl

@[simp]
theorem cyclicSES_inclusion (n : ℕ) [NeZero n] :
    (cyclicSES n).inclusion = AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (n : ℤ)) := rfl

@[simp]
theorem cyclicSES_projection (n : ℕ) [NeZero n] :
    (cyclicSES n).projection = AddCommGrpCat.ofHom (Int.castAddHom (ZMod n)) := rfl

/-- Scalar multiplication by `k : ℤ` as an additive endomorphism of `A`. -/
def zsmulHom (k : ℤ) (A : AddCommGrpCat.{u}) : A →+ A where
  toFun a := k • a
  map_zero' := zsmul_zero k
  map_add' a b := smul_add k a b

/-- Equivalence identifying `AddCommGrpCat.of ℤ ⟶ A` with `A` via evaluation at `1 : ℤ`. -/
def intHomEquiv (A : AddCommGrpCat.{0}) : (AddCommGrpCat.of ℤ ⟶ A) ≃ A where
  toFun φ := φ.hom (1 : ℤ)
  invFun a := AddCommGrpCat.ofHom
    { toFun := fun k : ℤ ↦ k • a
      map_zero' := zero_zsmul a
      map_add' := fun k₁ k₂ ↦ add_zsmul a k₁ k₂ }
  left_inv φ := by
    refine AddCommGrpCat.ext fun k ↦ ?_
    change (k : ℤ) • φ.hom (1 : ℤ) = φ.hom k
    rw [← map_zsmul φ.hom, zsmul_eq_mul, mul_one]; rfl
  right_inv a := one_zsmul a

/-- Congruence of `connectingHom (cyclicSES n) A` modulo `nA`. -/
theorem connectingHom_cyclicSES_congr (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0})
    (a₁ a₂ : A) (h : QuotientAddGroup.leftRel (zsmulHom (n : ℤ) A).range a₁ a₂) :
    connectingHom (cyclicSES n) A ((intHomEquiv A).symm a₁) =
      connectingHom (cyclicSES n) A ((intHomEquiv A).symm a₂) := by
  rw [QuotientAddGroup.leftRel_apply] at h
  obtain ⟨b, hb⟩ := h
  change (n : ℤ) • b = -a₁ + a₂ at hb
  let φ₁ : AddCommGrpCat.of ℤ ⟶ A := (intHomEquiv A).symm a₁
  let φ₂ : AddCommGrpCat.of ℤ ⟶ A := (intHomEquiv A).symm a₂
  let f : (cyclicSES n).middle ⟶ A := (intHomEquiv A).symm b
  have hcomm :
      φ₂ ≫ (pushout φ₂ (cyclicSES n)).inclusion =
        φ₁ ≫ (pushout φ₂ (cyclicSES n)).inclusion +
          (cyclicSES n).inclusion ≫ f ≫ (pushout φ₂ (cyclicSES n)).inclusion := by
    refine AddCommGrpCat.ext fun k ↦ ?_
    have hk : f ((cyclicSES n).inclusion k) = -φ₁ k + φ₂ k := by
      change ((n : ℤ) * (k : ℤ)) • b = -((k : ℤ) • a₁) + (k : ℤ) • a₂
      rw [mul_comm, mul_zsmul, hb, smul_add, smul_neg]
    change (pushout φ₂ (cyclicSES n)).inclusion (φ₂ k) =
      (pushout φ₂ (cyclicSES n)).inclusion (φ₁ k) +
        (pushout φ₂ (cyclicSES n)).inclusion (f ((cyclicSES n).inclusion k))
    rw [← map_add, hk, add_neg_cancel_left]
  have hcomm' : φ₁ ≫ (pushout φ₂ (cyclicSES n)).inclusion =
      (cyclicSES n).inclusion ≫
        (pushoutInr φ₂ (cyclicSES n) - f ≫ (pushout φ₂ (cyclicSES n)).inclusion) := by
    rw [Preadditive.comp_sub, pushoutInr_inclusion, hcomm]; abel_nf
  let pd : PathData (pushout φ₁ (cyclicSES n)) (pushout φ₂ (cyclicSES n)) :=
    { hom := pushoutDesc (pushout φ₂ (cyclicSES n)).inclusion
        (pushoutInr φ₂ (cyclicSES n) - f ≫ (pushout φ₂ (cyclicSES n)).inclusion) hcomm'
      comm_left := pushout_inclusion_desc _ _ _
      comm_right := by
        apply pushout_hom_ext
        · rw [← Category.assoc, pushout_inclusion_desc, AbSES.inclusion_comp_projection,
            AbSES.inclusion_comp_projection]
        · rw [← Category.assoc, pushoutInr_desc, Preadditive.sub_comp, pushoutInr_projection,
            Category.assoc, AbSES.inclusion_comp_projection, Limits.comp_zero, sub_zero,
            pushoutInr_projection] }
  exact Ext1.mk_eq_mk_iff_pathData.mpr ⟨pd⟩

/-- Descent of the connecting homomorphism along `A ⧸ nA → Ext1 (AddCommGrpCat.of (ZMod n)) A`. -/
noncomputable def liftCyclicExt1 (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0}) :
    (A ⧸ (zsmulHom (n : ℤ) A).range) → Ext1 (AddCommGrpCat.of (ZMod n)) A :=
  Quotient.lift (fun a : A ↦ connectingHom (cyclicSES n) A ((intHomEquiv A).symm a))
    (connectingHom_cyclicSES_congr n A)

private def cyclicMidOne (n : ℕ) [NeZero n] : (cyclicSES n).middle := (1 : ℤ)

private def cyclicMidZero (n : ℕ) [NeZero n] : (cyclicSES n).middle := (0 : ℤ)

private theorem pushout_cyclicSES_mk_eq (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0})
    (φ : AddCommGrpCat.of ℤ ⟶ A) {a₁ a₂ : A} {x₁ x₂ : (cyclicSES n).middle} (m : ℤ)
    (ha : φ.hom m = -a₁ + a₂) (hx : -((n : ℤ) * m) = -(x₁ : ℤ) + (x₂ : ℤ)) :
    (QuotientAddGroup.mk (a₁, x₁) : (pushout φ (cyclicSES n)).middle) =
      QuotientAddGroup.mk (a₂, x₂) :=
  (QuotientAddGroup.eq).mpr ⟨m, Prod.ext ha hx⟩

private theorem pushout_cyclicSES_rel_one (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0})
    (φ : AddCommGrpCat.of ℤ ⟶ A) :
    (pushout φ (cyclicSES n)).inclusion (φ.hom (1 : ℤ)) =
      (n : ℤ) • pushoutInr φ (cyclicSES n) (cyclicMidOne n) := by
  rw [pushout_inclusion_apply, pushoutInr_apply]
  change (QuotientAddGroup.mk' (pushoutRelSubgroup φ (cyclicSES n)))
      (φ.hom (1 : ℤ), cyclicMidZero n) =
    (n : ℤ) • (QuotientAddGroup.mk' (pushoutRelSubgroup φ (cyclicSES n)))
      ((0 : A), cyclicMidOne n)
  rw [← map_zsmul]
  exact pushout_cyclicSES_mk_eq n A φ (-1 : ℤ) (by simp)
    (by change -((n : ℤ) * -1) = -0 + n * 1; omega)

private theorem pushout_cyclicSES_smul_mk_one (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0})
    (φ : AddCommGrpCat.of ℤ ⟶ A) (a : A) :
    (n : ℤ) • (QuotientAddGroup.mk (a, cyclicMidOne n) :
        (pushout φ (cyclicSES n)).middle) =
      (pushout φ (cyclicSES n)).inclusion ((n : ℤ) • a + φ.hom (1 : ℤ)) := by
  rw [pushout_inclusion_apply]
  change (n : ℤ) • (QuotientAddGroup.mk' (pushoutRelSubgroup φ (cyclicSES n)))
      (a, cyclicMidOne n) =
    (QuotientAddGroup.mk' (pushoutRelSubgroup φ (cyclicSES n)))
      ((n : ℤ) • a + φ.hom (1 : ℤ), cyclicMidZero n)
  rw [← map_zsmul]
  exact pushout_cyclicSES_mk_eq n A φ (1 : ℤ)
    (by change φ.hom 1 = -((n : ℤ) • a) + ((n : ℤ) • a + φ.hom 1); abel_nf)
    (by change -((n : ℤ) * 1) = -(n * 1) + 0; omega)

/-- Injectivity of `liftCyclicExt1 n A`. -/
theorem liftCyclicExt1_injective (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0}) :
    Function.Injective (liftCyclicExt1 n A) := by
  intro q₁ q₂ hq
  obtain ⟨a₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
  obtain ⟨a₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
  let φ₁ : AddCommGrpCat.of ℤ ⟶ A := (intHomEquiv A).symm a₁
  let φ₂ : AddCommGrpCat.of ℤ ⟶ A := (intHomEquiv A).symm a₂
  obtain ⟨p⟩ := Ext1.mk_eq_mk_iff_pathData.mp hq
  obtain ⟨⟨a₀, x₀⟩, hx₀⟩ :=
    QuotientAddGroup.mk_surjective (p.hom (pushoutInr φ₁ (cyclicSES n) (cyclicMidOne n)))
  let x₀' : ℤ := x₀
  have hproj : (x₀' : ZMod n) = (1 : ZMod n) := by
    have hp := congrArg (pushout φ₂ (cyclicSES n)).projection hx₀
    rw [pushout_projection_mk, p.projection_hom, ← AddCommGrpCat.comp_apply,
      pushoutInr_projection, cyclicSES_projection] at hp
    change (x₀' : ZMod n) = ((1 : ℤ) : ZMod n) at hp
    rwa [Int.cast_one] at hp
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x₀' - 1) n).mp
    (by rw [Int.cast_sub, Int.cast_one, sub_eq_zero]; exact hproj)
  let a' : A := a₀ + φ₂.hom m
  have hp1 : p.hom (pushoutInr φ₁ (cyclicSES n) (cyclicMidOne n)) =
      QuotientAddGroup.mk (a', cyclicMidOne n) := by
    rw [← hx₀]
    exact pushout_cyclicSES_mk_eq n A φ₂ m
      (by change φ₂.hom m = -a₀ + (a₀ + φ₂.hom m); abel_nf)
      (by change -((n : ℤ) * m) = -x₀' + 1; omega)
  have hincl_eq : (pushout φ₂ (cyclicSES n)).inclusion (φ₁.hom (1 : ℤ)) =
      (pushout φ₂ (cyclicSES n)).inclusion ((n : ℤ) • a' + φ₂.hom (1 : ℤ)) := by
    have hstep4 :
        (n : ℤ) • p.hom (pushoutInr φ₁ (cyclicSES n) (cyclicMidOne n)) =
          (n : ℤ) • (QuotientAddGroup.mk (a', cyclicMidOne n) :
            (pushout φ₂ (cyclicSES n)).middle) :=
      congrArg (fun z : (pushout φ₂ (cyclicSES n)).middle ↦ (n : ℤ) • z) hp1
    rw [← p.hom_inclusion (φ₁.hom (1 : ℤ)), pushout_cyclicSES_rel_one n A φ₁,
      map_zsmul p.hom.hom, hstep4, pushout_cyclicSES_smul_mk_one]
  have ha_eq : a₁ = (n : ℤ) • a' + a₂ := by
    have h1 := (pushout φ₂ (cyclicSES n)).inclusion_injective hincl_eq
    have ha₁ : φ₁.hom (1 : ℤ) = a₁ := (intHomEquiv A).apply_symm_apply a₁
    have ha₂ : φ₂.hom (1 : ℤ) = a₂ := (intHomEquiv A).apply_symm_apply a₂
    rwa [ha₁, ha₂] at h1
  apply (QuotientAddGroup.eq).mpr
  refine ⟨-a', ?_⟩
  change (n : ℤ) • (-a') = -a₁ + a₂
  rw [smul_neg, ha_eq]; abel

/-- Surjectivity of `liftCyclicExt1 n A`. -/
theorem liftCyclicExt1_surjective (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0}) :
    Function.Surjective (liftCyclicExt1 n A) := by
  intro x
  have _ : Subsingleton (Ext1 (cyclicSES n).middle A) := subsingleton_ext1_int A
  have hpt : pullbackExt1 (cyclicSES n).projection x = Ext1.pt (cyclicSES n).middle A :=
    Subsingleton.elim _ _
  obtain ⟨φ, rfl⟩ := (pullbackExt1_projection_eq_pt_iff (cyclicSES n) A x).mp hpt
  refine ⟨QuotientAddGroup.mk (intHomEquiv A φ), ?_⟩
  change connectingHom (cyclicSES n) A ((intHomEquiv A).symm (intHomEquiv A φ)) =
    connectingHom (cyclicSES n) A φ
  rw [(intHomEquiv A).symm_apply_apply]

/-- Canonical bijection `Ext1 (AddCommGrpCat.of (ZMod n)) A ≃ (A ⧸ (zsmulHom (n : ℤ) A).range)`
computing `Ext1(ℤ/n, A) ≃ A / nA` for any positive integer `n` and abelian group `A`. -/
noncomputable def ext1ZModEquiv (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0}) :
    Ext1 (AddCommGrpCat.of (ZMod n)) A ≃ (A ⧸ (zsmulHom (n : ℤ) A).range) :=
  (Equiv.ofBijective (liftCyclicExt1 n A)
    ⟨liftCyclicExt1_injective n A, liftCyclicExt1_surjective n A⟩).symm

private theorem intHomEquiv_symm_zero (A : AddCommGrpCat.{0}) :
    (intHomEquiv A).symm 0 = 0 := by
  refine AddCommGrpCat.ext fun k ↦ ?_
  change (k : ℤ) • (0 : A) = 0
  exact smul_zero (k : ℤ)

private theorem intHomEquiv_symm_add (A : AddCommGrpCat.{0}) (a₁ a₂ : A) :
    (intHomEquiv A).symm (a₁ + a₂) = (intHomEquiv A).symm a₁ + (intHomEquiv A).symm a₂ := by
  refine AddCommGrpCat.ext fun k ↦ ?_
  change (k : ℤ) • (a₁ + a₂) = (k : ℤ) • a₁ + (k : ℤ) • a₂
  exact smul_add (k : ℤ) a₁ a₂

/-- Additive group homomorphism `A ⧸ nA →+ Ext1 (AddCommGrpCat.of (ZMod n)) A` induced by the
connecting homomorphism of `0 → ℤ →[n·] ℤ → ℤ/n → 0`. -/
noncomputable def liftCyclicExt1AddMonoidHom (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0}) :
    (A ⧸ (zsmulHom (n : ℤ) A).range) →+ Ext1 (AddCommGrpCat.of (ZMod n)) A where
  toFun := liftCyclicExt1 n A
  map_zero' := by
    change connectingHom (cyclicSES n) A ((intHomEquiv A).symm 0) = 0
    rw [intHomEquiv_symm_zero]
    exact (connectingHom_eq_pt_iff (cyclicSES n) A 0).mpr ⟨0, Limits.comp_zero⟩
  map_add' q₁ q₂ := by
    obtain ⟨a₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨a₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    change connectingHom (cyclicSES n) A ((intHomEquiv A).symm (a₁ + a₂)) =
      connectingHom (cyclicSES n) A ((intHomEquiv A).symm a₁) +
        connectingHom (cyclicSES n) A ((intHomEquiv A).symm a₂)
    rw [intHomEquiv_symm_add]
    exact pushoutExt1_add ((intHomEquiv A).symm a₁) ((intHomEquiv A).symm a₂)
      (Ext1.mk (cyclicSES n))

/-- Additive group isomorphism
`Ext1 (AddCommGrpCat.of (ZMod n)) A ≃+ (A ⧸ (zsmulHom (n : ℤ) A).range)` computing
`Ext¹(ℤ/n, A) ≅ A / nA` as abelian groups under the Baer sum (Corollary `\label{cor:ext-cyclic}`).
-/
noncomputable def ext1ZModAddEquiv (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0}) :
    Ext1 (AddCommGrpCat.of (ZMod n)) A ≃+ (A ⧸ (zsmulHom (n : ℤ) A).range) :=
  (AddEquiv.ofBijective (liftCyclicExt1AddMonoidHom n A)
    ⟨liftCyclicExt1_injective n A, liftCyclicExt1_surjective n A⟩).symm

@[simp]
theorem ext1ZModAddEquiv_symm_apply (n : ℕ) [NeZero n] (A : AddCommGrpCat.{0})
    (q : A ⧸ (zsmulHom (n : ℤ) A).range) :
    (ext1ZModAddEquiv n A).symm q = liftCyclicExt1 n A q :=
  rfl

/-- Universe-lifted cyclic short exact sequence `0 → ULift ℤ →[n·] ULift ℤ → ULift (ℤ/n) → 0`
in universe `u`. -/
def cyclicSESULift (n : ℕ) [NeZero n] :
    AbSES (AddCommGrpCat.of (ULift.{u} (ZMod n))) (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  (cyclicSES n).ulift.{0, u}

/-- Universe-polymorphic equivalence identifying `AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A` with `A`
via evaluation at `ULift.up 1`. -/
def intULiftHomEquiv (A : AddCommGrpCat.{u}) :
    (AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A) ≃+ A where
  toFun φ := φ.hom (ULift.up (1 : ℤ))
  invFun a := AddCommGrpCat.ofHom
    { toFun := fun k : ULift.{u} ℤ ↦ k.down • a
      map_zero' := zero_zsmul a
      map_add' := fun k₁ k₂ ↦ add_zsmul a k₁.down k₂.down }
  left_inv φ := by
    refine AddCommGrpCat.ext fun k ↦ ?_
    change k.down • φ.hom (ULift.up (1 : ℤ)) = φ.hom k
    have hk : k = k.down • ULift.up (1 : ℤ) := ULift.ext (by simp)
    conv_rhs => rw [hk, map_zsmul]
  right_inv a := one_zsmul a
  map_add' _ _ := rfl

/-- Kernel characterization for `a ↦ connectingHom (cyclicSESULift.{u} n) A
((intULiftHomEquiv A).symm a)`. -/
theorem connectingULift_mem_ker_iff (n : ℕ) [NeZero n] (A : AddCommGrpCat.{u}) (a : A) :
    ((connectingAddMonoidHom (cyclicSESULift.{u} n) A).comp
        (intULiftHomEquiv A).symm.toAddMonoidHom) a = 0 ↔
      a ∈ (zsmulHom (n : ℤ) A).range := by
  change connectingHom (cyclicSESULift.{u} n) A ((intULiftHomEquiv A).symm a) = Ext1.pt _ _ ↔
    ∃ b : A, (n : ℤ) • b = a
  rw [connectingHom_eq_pt_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.hom (ULift.up (1 : ℤ)), ?_⟩
    have h1 :
        ((cyclicSESULift.{u} n).inclusion ≫ f).hom (ULift.up (1 : ℤ)) =
          ((intULiftHomEquiv A).symm a).hom (ULift.up (1 : ℤ)) :=
      congrArg (fun g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A ↦ g.hom (ULift.up (1 : ℤ))) hf
    let oneU : (cyclicSESULift.{u} n).middle := ULift.up (1 : ℤ)
    have hincl : (cyclicSESULift.{u} n).inclusion oneU = (n : ℤ) • oneU :=
      ULift.ext (by
        change ((n : ℤ) * (1 : ℤ)) = (n : ℤ) • (1 : ℤ)
        simp)
    have hL : ((cyclicSESULift.{u} n).inclusion ≫ f).hom (ULift.up (1 : ℤ)) =
        (n : ℤ) • f.hom (ULift.up (1 : ℤ)) := by
      change f.hom ((cyclicSESULift.{u} n).inclusion oneU) = (n : ℤ) • f.hom oneU
      rw [hincl, map_zsmul]
    have hR : ((intULiftHomEquiv A).symm a).hom (ULift.up (1 : ℤ)) = a :=
      (intULiftHomEquiv A).apply_symm_apply a
    exact hL.symm.trans (h1.trans hR)
  · rintro ⟨b, rfl⟩
    refine ⟨(intULiftHomEquiv A).symm b, ?_⟩
    refine AddCommGrpCat.ext fun k ↦ ?_
    change ((n : ℤ) * k.down) • b = k.down • ((n : ℤ) • b)
    rw [mul_comm, mul_zsmul]

/-- Universe-polymorphic additive group homomorphism
`A ⧸ nA →+ Ext1 (AddCommGrpCat.of (ULift.{u} (ZMod n))) A`. -/
noncomputable def liftCyclicExt1ULiftAddMonoidHom (n : ℕ) [NeZero n] (A : AddCommGrpCat.{u}) :
    (A ⧸ (zsmulHom (n : ℤ) A).range) →+
      Ext1 (AddCommGrpCat.of (ULift.{u} (ZMod n))) A :=
  QuotientAddGroup.lift (zsmulHom (n : ℤ) A).range
    ((connectingAddMonoidHom (cyclicSESULift.{u} n) A).comp
      (intULiftHomEquiv A).symm.toAddMonoidHom)
    (fun a ha ↦ (connectingULift_mem_ker_iff n A a).mpr ha)

/-- Universe-polymorphic additive group isomorphism
`Ext1 (AddCommGrpCat.of (ULift.{u} (ZMod n))) A ≃+ (A ⧸ (zsmulHom (n : ℤ) A).range)` for any
universe `u`, positive integer `n`, and abelian group `A : AddCommGrpCat.{u}`. -/
noncomputable def ext1ZModULiftAddEquiv (n : ℕ) [NeZero n] (A : AddCommGrpCat.{u}) :
    Ext1 (AddCommGrpCat.of (ULift.{u} (ZMod n))) A ≃+
      (A ⧸ (zsmulHom (n : ℤ) A).range) :=
  (AddEquiv.ofBijective (liftCyclicExt1ULiftAddMonoidHom n A)
    ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
        rw [QuotientAddGroup.eq_zero_iff]
        change ((connectingAddMonoidHom (cyclicSESULift.{u} n) A).comp
          (intULiftHomEquiv A).symm.toAddMonoidHom) a = 0 at hq
        exact (connectingULift_mem_ker_iff n A a).mp hq,
      fun x ↦ by
        have hpt : pullbackExt1 (cyclicSESULift.{u} n).projection x =
            Ext1.pt (cyclicSESULift.{u} n).middle A :=
          ext1_ulift_int_eq_zero A _
        obtain ⟨φ, rfl⟩ :=
          (pullbackExt1_projection_eq_pt_iff (cyclicSESULift.{u} n) A x).mp hpt
        refine ⟨QuotientAddGroup.mk (intULiftHomEquiv A φ), ?_⟩
        change connectingHom (cyclicSESULift.{u} n) A
            ((intULiftHomEquiv A).symm (intULiftHomEquiv A φ)) =
          connectingHom (cyclicSESULift.{u} n) A φ
        rw [(intULiftHomEquiv A).symm_apply_apply]⟩).symm

/-- Additive group isomorphism `Ext1 (AddCommGrpCat.of (ZMod n)) A ≃+ A / nA` taking an
explicit positivity hypothesis `0 < n`. -/
noncomputable def ext1ZModAddEquivOfPos (n : ℕ) (hn : 0 < n) (A : AddCommGrpCat.{0}) :
    Ext1 (AddCommGrpCat.of (ZMod n)) A ≃+ (A ⧸ (zsmulHom (n : ℤ) A).range) :=
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  ext1ZModAddEquiv n A

/-- Universe-polymorphic additive group isomorphism
`Ext1 (AddCommGrpCat.of (ULift.{u} (ZMod n))) A ≃+ A / nA` taking an explicit positivity
hypothesis `0 < n`. -/
noncomputable def ext1ZModULiftAddEquivOfPos (n : ℕ) (hn : 0 < n) (A : AddCommGrpCat.{u}) :
    Ext1 (AddCommGrpCat.of (ULift.{u} (ZMod n))) A ≃+
      (A ⧸ (zsmulHom (n : ℤ) A).range) :=
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  ext1ZModULiftAddEquiv n A

end CyclicGroups

end Papers.arxiv_2302_12678
