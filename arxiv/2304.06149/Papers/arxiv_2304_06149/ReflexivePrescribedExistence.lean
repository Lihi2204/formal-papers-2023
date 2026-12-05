module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Generalized
   inverses, ideals, and projectors in rings", arXiv:2304.06149,
   https://arxiv.org/abs/2304.06149v4, DOI: https://doi.org/10.2298/FIL2419715M. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06149.ReflexivePrescribedExpressions

import Mathlib.Tactic.TFAE

/-!
# $\{1,2\}$-Inverses with Prescribed Ideals: Group Isomorphism, Existence, and Idempotents

Section 6 (second half, `main.tex:1682–1881`) of Morillas (*Generalized inverses, ideals, and
projectors in rings*, `arXiv:2304.06149v4`) under standard Lean axioms.

## Main declarations & source correspondence (`arXiv:2304.06149v4`, `main.tex:1682–1881`)

-  (`1687–1731`):
  `mulLeftRestrictAddHom`, `mulLeftRestrictAddEquiv`, `reflexiveRprinRannEndo`,
  `reflexiveRprinRannEndo_range`, `reflexiveRprinRannEndo_ker`,
  `reflexiveRprinRannEndo_apply_self`, `existsUnique_mem_rightIdeal_mul_eq_projector_one`,
  `isReflexiveRprinRannInverse_addEquiv_tfae`,
  `isReflexiveRprinRannInverse_reflexiveRprinRannEndo_one`.
-  (`1738–1755`):
  `mulRightRestrictAddHom`, `mulRightRestrictAddEquiv`, `reflexiveLprinLannEndo`,
  `reflexiveLprinLannEndo_range`, `reflexiveLprinLannEndo_ker`,
  `reflexiveLprinLannEndo_apply_self`, `existsUnique_mem_leftIdeal_mul_eq_projector_one`,
  `isReflexiveLprinLannInverse_addEquiv_tfae`,
  `isReflexiveLprinLannInverse_reflexiveLprinLannEndo_one`.
-  (`1764–1802`): `hasReflexiveRprinRannInverse_tfae`.
-  (`1805–1816`): `hasReflexiveLprinLannInverse_tfae`.
-  (`1824–1845`): `hasReflexiveRprinLprinInverse_tfae` and
  the erratum counterexample `exists_ring_hasReflexiveRprinLprinInverse_not_isCompl_mulRight_lann`.
-  (`1850–1881`):
  `exists_isIdempotentElem_span_right_rightAnnihilator_of_hasOuterRprinRannInverse`,
  `exists_isIdempotentElem_span_right_rightAnnihilator_of_hasReflexiveRprinRannInverse`,
  `exists_isIdempotentElem_span_left_leftAnnihilator_of_hasOuterLprinLannInverse`,
  `exists_isIdempotentElem_span_left_leftAnnihilator_of_hasReflexiveLprinLannInverse`,
  `exists_isIdempotentElem_span_right_span_left_of_hasOuterRprinLprinInverse`,
  `exists_isIdempotentElem_span_right_span_left_of_hasReflexiveRprinLprinInverse`,
  `exists_isIdempotentElem_rightAnnihilator_leftAnnihilator_of_hasOuterRannLannInverse`,
  `exists_isIdempotentElem_rightAnnihilator_leftAnnihilator_of_hasReflexiveRannLannInverse`,
  together with direct corollaries from the equivalent existence conditions.

## Formalization Notes

-  item (3) (`main.tex:1831`) prints
  $\mathcal{R} = \mathcal{S} a \oplus \mathrm{lann}(\mathcal{S})$ in place of
  $\mathcal{R} = \mathcal{S}' a \oplus \mathrm{lann}(\mathcal{S})$ (cf. item (4) at `1833`, which
  uses $\mathcal{S}' a$). Refuted as printed on `AddMonoid.End (ℤ × ℤ)` by
  `exists_ring_hasReflexiveRprinLprinInverse_not_isCompl_mulRight_lann`;
  `hasReflexiveRprinLprinInverse_tfae` formalizes the repaired equivalence with
  `rightMulLeftIdeal S' a`.
-/

public section

namespace Papers.arxiv_2304_06149

/-! ### Private submodule-equality helpers -/

section PrivateHelpers

variable {R : Type*} [Ring R]

private lemma rightIdeal_eq_of_toAddSubgroup_eq {S T : Submodule Rᵐᵒᵖ R}
    (h : S.toAddSubgroup = T.toAddSubgroup) : S = T := by
  ext r; exact SetLike.ext_iff.mp h r

private lemma leftIdeal_eq_of_toAddSubgroup_eq {S T : Submodule R R}
    (h : S.toAddSubgroup = T.toAddSubgroup) : S = T := by
  ext r; exact SetLike.ext_iff.mp h r

private lemma eq_zero_of_inf_right_eq_bot {r : R} {A B : Submodule Rᵐᵒᵖ R}
    (h : A ⊓ B = ⊥) (hA : r ∈ A) (hB : r ∈ B) : r = 0 :=
  (Submodule.mem_bot _).mp (by rw [← h]; exact ⟨hA, hB⟩)

private lemma eq_zero_of_inf_left_eq_bot {r : R} {A B : Submodule R R}
    (h : A ⊓ B = ⊥) (hA : r ∈ A) (hB : r ∈ B) : r = 0 :=
  (Submodule.mem_bot _).mp (by rw [← h]; exact ⟨hA, hB⟩)

end PrivateHelpers

/-! ### Group isomorphism characterization: right principal ideal & right annihilator -/

section RightGroupIsomorphism

variable {R : Type*} [Ring R]

/-- Restriction of left multiplication $\varphi_a$ to a right ideal `S` as an additive
homomorphism into the principal right ideal $a\mathcal{R}$. -/
def mulLeftRestrictAddHom (a : R) (S : Submodule Rᵐᵒᵖ R) :
    S.toAddSubgroup →+ (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup where
  toFun s := ⟨a * s.1, mul_right_mem_span_singleton_right a s.1⟩
  map_zero' := Subtype.ext (mul_zero a)
  map_add' s₁ s₂ := Subtype.ext (mul_add a s₁.1 s₂.1)

/-- Definitional unfolding of `mulLeftRestrictAddHom`. -/
theorem mulLeftRestrictAddHom_def (a : R) (S : Submodule Rᵐᵒᵖ R) :
    mulLeftRestrictAddHom a S =
      { toFun := fun s ↦ ⟨a * s.1, mul_right_mem_span_singleton_right a s.1⟩
        map_zero' := Subtype.ext (mul_zero a)
        map_add' := fun s₁ s₂ ↦ Subtype.ext (mul_add a s₁.1 s₂.1) } := (rfl)

/-- Pointwise evaluation of `mulLeftRestrictAddHom`. -/
@[simp]
theorem mulLeftRestrictAddHom_apply (a : R) (S : Submodule Rᵐᵒᵖ R) (s : S.toAddSubgroup) :
    (mulLeftRestrictAddHom a S s : R) = a * s.1 := (rfl)

/-- Uniqueness in a complement `S` of `rann(a)` for the equation `a * b₁ = a * b₂`. -/
theorem eq_of_mem_rightIdeal_mul_eq {a b₁ b₂ : R} {S : Submodule Rᵐᵒᵖ R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hb₁ : b₁ ∈ S) (hb₂ : b₂ ∈ S) (heq : a * b₁ = a * b₂) : b₁ = b₂ := by
  have hsubAnn : b₁ - b₂ ∈ (Ring.elemRightAnnihilator a).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, Ring.mem_rightAnnihilator_iff, mul_sub, heq, sub_self]
  exact sub_eq_zero.mp (AddSubgroup.disjoint_def.mp hS.disjoint (S.sub_mem hb₁ hb₂) hsubAnn)

/-- When $\mathcal{R} = \mathcal{S} \oplus \mathrm{rann}(a)$, the restriction
$(\varphi_a)|_{\mathcal{S}} : \mathcal{S} \to a\mathcal{R}$ is bijective. -/
theorem bijective_mulLeftRestrictAddHom (a : R) (S : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup) :
    Function.Bijective (mulLeftRestrictAddHom a S) := by
  refine ⟨fun s₁ s₂ h ↦ Subtype.ext (eq_of_mem_rightIdeal_mul_eq hS s₁.2 s₂.2 ?_), fun y ↦ ?_⟩
  · simpa only [mulLeftRestrictAddHom_apply] using congrArg Subtype.val h
  · obtain ⟨r, hr⟩ := mem_span_singleton_right_iff.mp y.2
    refine ⟨⟨projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS r,
      projector_apply_mem hS r⟩, Subtype.ext ?_⟩
    rw [mulLeftRestrictAddHom_apply, ← hr]
    dsimp only
    rw [← projector_one_mul_eq hS r, ← mul_assoc,
      (rightIdeal_projector_one_mul_eq_iff hS a).2.mpr le_rfl]

/-- Group isomorphism $(\varphi_a)|_{\mathcal{S}} : \mathcal{S} \simeq_+ a\mathcal{R}$ when
$\mathcal{R} = \mathcal{S} \oplus \mathrm{rann}(a)$. -/
noncomputable def mulLeftRestrictAddEquiv (a : R) (S : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup) :
    S.toAddSubgroup ≃+ (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup :=
  AddEquiv.ofBijective (mulLeftRestrictAddHom a S) (bijective_mulLeftRestrictAddHom a S hS)

/-- Definitional unfolding of `mulLeftRestrictAddEquiv`. -/
theorem mulLeftRestrictAddEquiv_def (a : R) (S : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup) :
    mulLeftRestrictAddEquiv a S hS =
      AddEquiv.ofBijective (mulLeftRestrictAddHom a S)
        (bijective_mulLeftRestrictAddHom a S hS) := (rfl)

/-- Forward evaluation of `mulLeftRestrictAddEquiv`. -/
@[simp]
theorem mulLeftRestrictAddEquiv_apply (a : R) (S : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (s : S.toAddSubgroup) : (mulLeftRestrictAddEquiv a S hS s : R) = a * s.1 := (rfl)

/-- Left multiplication by `a` cancels `(mulLeftRestrictAddEquiv a S hS).symm`. -/
@[simp]
theorem mul_mulLeftRestrictAddEquiv_symm (a : R) (S : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (y : (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup) :
    a * ((mulLeftRestrictAddEquiv a S hS).symm y : R) = y.1 := by
  simpa only [mulLeftRestrictAddEquiv_apply] using
    congrArg Subtype.val ((mulLeftRestrictAddEquiv a S hS).apply_symm_apply y)

/-- Characterization of `(mulLeftRestrictAddEquiv a S hS).symm y = s`. -/
theorem mulLeftRestrictAddEquiv_symm_eq_iff (a : R) (S : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    {y : (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup} {s : S.toAddSubgroup} :
    (mulLeftRestrictAddEquiv a S hS).symm y = s ↔ a * s.1 = y.1 := by
  rw [(mulLeftRestrictAddEquiv a S hS).symm_apply_eq, Subtype.ext_iff,
    mulLeftRestrictAddEquiv_apply, eq_comm]

/-- Evaluating `(mulLeftRestrictAddEquiv a S hS).symm` on `a * r` yields
$\rho_{\mathcal{S},\mathrm{rann}(a)}(r)$. -/
@[simp]
theorem mulLeftRestrictAddEquiv_symm_mul (a : R) (S : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup) (r : R) :
    ((mulLeftRestrictAddEquiv a S hS).symm
      ⟨a * r, mul_right_mem_span_singleton_right a r⟩ : R) =
      projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS r := by
  have heq : (mulLeftRestrictAddEquiv a S hS).symm
      ⟨a * r, mul_right_mem_span_singleton_right a r⟩ =
      ⟨projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS r,
        projector_apply_mem hS r⟩ := by
    rw [mulLeftRestrictAddEquiv_symm_eq_iff]; dsimp only
    rw [← projector_one_mul_eq hS r, ← mul_assoc,
      (rightIdeal_projector_one_mul_eq_iff hS a).2.mpr le_rfl]
  exact congrArg Subtype.val heq

/-- The group endomorphism
$\psi(r) = ((\varphi_a)|_{\mathcal{S}})^{-1}(\rho_{a\mathcal{R},\mathcal{T}}(r))$ on `R`. -/
noncomputable def reflexiveRprinRannEndo (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    R →+ R :=
  S.toAddSubgroup.subtype.comp
    ((mulLeftRestrictAddEquiv a S hS).symm.toAddMonoidHom.comp
      ((projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT).codRestrict
        (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup (projector_apply_mem hT)))

/-- Definitional unfolding of `reflexiveRprinRannEndo`. -/
theorem reflexiveRprinRannEndo_def (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    reflexiveRprinRannEndo a S T hS hT =
      S.toAddSubgroup.subtype.comp
        ((mulLeftRestrictAddEquiv a S hS).symm.toAddMonoidHom.comp
          ((projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
              T.toAddSubgroup hT).codRestrict
            (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup (projector_apply_mem hT))) := (rfl)

/-- Pointwise evaluation of `reflexiveRprinRannEndo`. -/
@[simp]
theorem reflexiveRprinRannEndo_apply (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) (r : R) :
    reflexiveRprinRannEndo a S T hS hT r =
      ((mulLeftRestrictAddEquiv a S hS).symm
        ⟨projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT r,
          projector_apply_mem hT r⟩ : R) := (rfl)

/-- Every value of `reflexiveRprinRannEndo` lies in `S`. -/
lemma reflexiveRprinRannEndo_apply_mem (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) (r : R) :
    reflexiveRprinRannEndo a S T hS hT r ∈ S :=
  ((mulLeftRestrictAddEquiv a S hS).symm
    ⟨projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT r,
      projector_apply_mem hT r⟩).2

/-- Left multiplication by `a` recovers $\rho_{a\mathcal{R},\mathcal{T}}(r)$ from $\psi(r)$. -/
theorem mul_reflexiveRprinRannEndo_apply (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) (r : R) :
    a * reflexiveRprinRannEndo a S T hS hT r =
      projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT r :=
  mul_mulLeftRestrictAddEquiv_symm a S hS _

/-- Characterization of `reflexiveRprinRannEndo a S T hS hT r = s`. -/
theorem reflexiveRprinRannEndo_apply_eq_iff (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) {r s : R} :
    reflexiveRprinRannEndo a S T hS hT r = s ↔
      s ∈ S ∧ a * s =
        projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT r :=
  ⟨fun h ↦ h ▸ ⟨reflexiveRprinRannEndo_apply_mem a S T hS hT r,
      mul_reflexiveRprinRannEndo_apply a S T hS hT r⟩,
    fun ⟨hsS, has⟩ ↦ eq_of_mem_rightIdeal_mul_eq hS
      (reflexiveRprinRannEndo_apply_mem a S T hS hT r) hsS
      ((mul_reflexiveRprinRannEndo_apply a S T hS hT r).trans has.symm)⟩

/-- The image of `reflexiveRprinRannEndo` equals `S`. -/
@[simp]
theorem reflexiveRprinRannEndo_range (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    (reflexiveRprinRannEndo a S T hS hT).range = S.toAddSubgroup := by
  ext s; rw [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup]
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ reflexiveRprinRannEndo_apply_mem a S T hS hT r, fun hsS ↦
    ⟨a * s, (reflexiveRprinRannEndo_apply_eq_iff a S T hS hT).mpr
      ⟨hsS, (projector_apply_of_mem_left hT (mul_right_mem_span_singleton_right a s)).symm⟩⟩⟩

/-- The kernel of `reflexiveRprinRannEndo` equals `T`. -/
@[simp]
theorem reflexiveRprinRannEndo_ker (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    (reflexiveRprinRannEndo a S T hS hT).ker = T.toAddSubgroup := by
  ext r
  rw [AddMonoidHom.mem_ker, reflexiveRprinRannEndo_apply_eq_iff, Submodule.mem_toAddSubgroup]
  simp only [S.zero_mem, true_and, mul_zero]
  rw [eq_comm, projector_apply_eq_zero_iff, Submodule.mem_toAddSubgroup]

/-- Evaluating `reflexiveRprinRannEndo` at `a` yields $\rho_{\mathcal{S},\mathrm{rann}(a)}(1)$. -/
theorem reflexiveRprinRannEndo_apply_self (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    reflexiveRprinRannEndo a S T hS hT a =
      projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 := by
  rw [reflexiveRprinRannEndo_apply_eq_iff]
  refine ⟨projector_apply_mem hS 1, ?_⟩
  rw [(rightIdeal_projector_one_mul_eq_iff hS a).2.mpr le_rfl,
    projector_apply_of_mem_left hT (Submodule.subset_span rfl)]

/-- Existence and uniqueness of `b ∈ S` solving `a * b = ρ_{aR, T}(1)`. -/
theorem existsUnique_mem_rightIdeal_mul_eq_projector_one (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    ∃! b : R, b ∈ S ∧
      a * b = projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 :=
  ⟨reflexiveRprinRannEndo a S T hS hT 1,
    ⟨reflexiveRprinRannEndo_apply_mem a S T hS hT 1,
      mul_reflexiveRprinRannEndo_apply a S T hS hT 1⟩,
    fun _ ⟨hbS, hab⟩ ↦ eq_of_mem_rightIdeal_mul_eq hS hbS
      (reflexiveRprinRannEndo_apply_mem a S T hS hT 1)
      (hab.trans (mul_reflexiveRprinRannEndo_apply a S T hS hT 1).symm)⟩

/-- Three-way group isomorphism characterization of `IsReflexiveRprinRannInverse a S T b`. -/
theorem isReflexiveRprinRannInverse_addEquiv_tfae (a b : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    List.TFAE
      [b ∈ S ∧
         a * b = projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1,
       reflexiveRprinRannEndo a S T hS hT = AddMonoidHom.mulLeft b,
       IsReflexiveRprinRannInverse a S T b] := by
  tfae_have 1 → 2 := by
    rintro ⟨hbS, hab⟩; ext r
    rw [AddMonoidHom.coe_mulLeft, reflexiveRprinRannEndo_apply_eq_iff]
    refine ⟨?_, by rw [← mul_assoc, hab, projector_one_mul_eq hT r]⟩
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      S.smul_mem (MulOpposite.op r) hbS
  tfae_have 2 → 3 := by
    intro hψ
    have hspan : Submodule.span Rᵐᵒᵖ ({b} : Set R) = S := rightIdeal_eq_of_toAddSubgroup_eq
      (by rw [← range_mulLeft_eq_span_right, ← hψ, reflexiveRprinRannEndo_range])
    have hrann : Ring.elemRightAnnihilator b = T := rightIdeal_eq_of_toAddSubgroup_eq
      (by rw [← ker_mulLeft_eq_rightAnnihilator, ← hψ, reflexiveRprinRannEndo_ker])
    have hba : b * a =
        projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 := by
      simpa only [AddMonoidHom.coe_mulLeft] using
        (DFunLike.congr_fun hψ.symm a).trans (reflexiveRprinRannEndo_apply_self a S T hS hT)
    have haba : a * b * a = a := by
      rw [mul_assoc, hba]; exact (rightIdeal_projector_one_mul_eq_iff hS a).2.mpr le_rfl
    have hbab : b * a * b = b := by
      rw [hba, projector_one_mul_eq hS b]
      exact projector_apply_of_mem_left hS (hspan ▸ Submodule.subset_span rfl)
    exact isReflexiveRprinRannInverse_iff.mpr
      ⟨isSemigroupInverse_iff.mpr ⟨haba, hbab⟩, hspan, hrann⟩
  tfae_have 3 → 1 := by
    intro hb
    obtain ⟨hsemi, hspan, hrann⟩ := isReflexiveRprinRannInverse_iff.mp hb
    have hp := hrann ▸ isSemigroupInverse_iff_eqProjector_mulLeft_mul.mp hsemi
    refine ⟨hspan ▸ Submodule.subset_span rfl, ?_⟩
    simpa only [AddMonoidHom.coe_mulLeft, mul_one] using DFunLike.congr_fun (hp.eq hT) 1
  tfae_finish

/-- Explicit realization of `IsReflexiveRprinRannInverse` via `reflexiveRprinRannEndo ... 1`. -/
theorem isReflexiveRprinRannInverse_reflexiveRprinRannEndo_one (a : R) (S T : Submodule Rᵐᵒᵖ R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    IsReflexiveRprinRannInverse a S T (reflexiveRprinRannEndo a S T hS hT 1) :=
  ((isReflexiveRprinRannInverse_addEquiv_tfae a _ S T hS hT).out 1 3).mp
    (And.intro (reflexiveRprinRannEndo_apply_mem a S T hS hT 1)
      (mul_reflexiveRprinRannEndo_apply a S T hS hT 1))

end RightGroupIsomorphism

/-! ### Group isomorphism characterization: left principal ideal & left annihilator -/

section LeftGroupIsomorphism

variable {R : Type*} [Ring R]

/-- Restriction of right multiplication ${}_a\varphi$ to a left ideal `S` as an additive
homomorphism into the principal left ideal $\mathcal{R}a$. -/
def mulRightRestrictAddHom (a : R) (S : Submodule R R) :
    S.toAddSubgroup →+ (Submodule.span R ({a} : Set R)).toAddSubgroup where
  toFun s := ⟨s.1 * a, mul_left_mem_span_singleton_left s.1 a⟩
  map_zero' := Subtype.ext (zero_mul a)
  map_add' s₁ s₂ := Subtype.ext (add_mul s₁.1 s₂.1 a)

/-- Definitional unfolding of `mulRightRestrictAddHom`. -/
theorem mulRightRestrictAddHom_def (a : R) (S : Submodule R R) :
    mulRightRestrictAddHom a S =
      { toFun := fun s ↦ ⟨s.1 * a, mul_left_mem_span_singleton_left s.1 a⟩
        map_zero' := Subtype.ext (zero_mul a)
        map_add' := fun s₁ s₂ ↦ Subtype.ext (add_mul s₁.1 s₂.1 a) } := (rfl)

/-- Pointwise evaluation of `mulRightRestrictAddHom`. -/
@[simp]
theorem mulRightRestrictAddHom_apply (a : R) (S : Submodule R R) (s : S.toAddSubgroup) :
    (mulRightRestrictAddHom a S s : R) = s.1 * a := (rfl)

/-- Uniqueness in a complement `S` of `lann(a)` for the equation `b₁ * a = b₂ * a`. -/
theorem eq_of_mem_leftIdeal_mul_eq {a b₁ b₂ : R} {S : Submodule R R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hb₁ : b₁ ∈ S) (hb₂ : b₂ ∈ S) (heq : b₁ * a = b₂ * a) : b₁ = b₂ := by
  have hsubAnn : b₁ - b₂ ∈ (Ring.elemLeftAnnihilator a).toAddSubgroup := by
    rw [Submodule.mem_toAddSubgroup, Ring.mem_leftAnnihilator_iff, sub_mul, heq, sub_self]
  exact sub_eq_zero.mp (AddSubgroup.disjoint_def.mp hS.disjoint (S.sub_mem hb₁ hb₂) hsubAnn)

/-- When $\mathcal{R} = \mathcal{S} \oplus \mathrm{lann}(a)$, the restriction
$({}_a\varphi)|_{\mathcal{S}} : \mathcal{S} \to \mathcal{R}a$ is bijective. -/
theorem bijective_mulRightRestrictAddHom (a : R) (S : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup) :
    Function.Bijective (mulRightRestrictAddHom a S) := by
  refine ⟨fun s₁ s₂ h ↦ Subtype.ext (eq_of_mem_leftIdeal_mul_eq hS s₁.2 s₂.2 ?_), fun y ↦ ?_⟩
  · simpa only [mulRightRestrictAddHom_apply] using congrArg Subtype.val h
  · obtain ⟨r, hr⟩ := mem_span_singleton_left_iff.mp y.2
    refine ⟨⟨projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS r,
      projector_apply_mem hS r⟩, Subtype.ext ?_⟩
    rw [mulRightRestrictAddHom_apply, ← hr]
    dsimp only
    rw [← mul_projector_one_eq hS r, mul_assoc,
      (leftIdeal_mul_projector_one_eq_iff hS a).2.mpr le_rfl]

/-- Group isomorphism $({}_a\varphi)|_{\mathcal{S}} : \mathcal{S} \simeq_+ \mathcal{R}a$ when
$\mathcal{R} = \mathcal{S} \oplus \mathrm{lann}(a)$. -/
noncomputable def mulRightRestrictAddEquiv (a : R) (S : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup) :
    S.toAddSubgroup ≃+ (Submodule.span R ({a} : Set R)).toAddSubgroup :=
  AddEquiv.ofBijective (mulRightRestrictAddHom a S) (bijective_mulRightRestrictAddHom a S hS)

/-- Definitional unfolding of `mulRightRestrictAddEquiv`. -/
theorem mulRightRestrictAddEquiv_def (a : R) (S : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup) :
    mulRightRestrictAddEquiv a S hS =
      AddEquiv.ofBijective (mulRightRestrictAddHom a S)
        (bijective_mulRightRestrictAddHom a S hS) := (rfl)

/-- Forward evaluation of `mulRightRestrictAddEquiv`. -/
@[simp]
theorem mulRightRestrictAddEquiv_apply (a : R) (S : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (s : S.toAddSubgroup) : (mulRightRestrictAddEquiv a S hS s : R) = s.1 * a := (rfl)

/-- Right multiplication by `a` cancels `(mulRightRestrictAddEquiv a S hS).symm`. -/
@[simp]
theorem mulRightRestrictAddEquiv_symm_mul (a : R) (S : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (y : (Submodule.span R ({a} : Set R)).toAddSubgroup) :
    ((mulRightRestrictAddEquiv a S hS).symm y : R) * a = y.1 := by
  simpa only [mulRightRestrictAddEquiv_apply] using
    congrArg Subtype.val ((mulRightRestrictAddEquiv a S hS).apply_symm_apply y)

/-- Characterization of `(mulRightRestrictAddEquiv a S hS).symm y = s`. -/
theorem mulRightRestrictAddEquiv_symm_eq_iff (a : R) (S : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    {y : (Submodule.span R ({a} : Set R)).toAddSubgroup} {s : S.toAddSubgroup} :
    (mulRightRestrictAddEquiv a S hS).symm y = s ↔ s.1 * a = y.1 := by
  rw [(mulRightRestrictAddEquiv a S hS).symm_apply_eq, Subtype.ext_iff,
    mulRightRestrictAddEquiv_apply, eq_comm]

/-- Evaluating `(mulRightRestrictAddEquiv a S hS).symm` on `r * a` yields
$\rho_{\mathcal{S},\mathrm{lann}(a)}(r)$. -/
@[simp]
theorem mulRightRestrictAddEquiv_symm_mul_left (a : R) (S : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup) (r : R) :
    ((mulRightRestrictAddEquiv a S hS).symm
      ⟨r * a, mul_left_mem_span_singleton_left r a⟩ : R) =
      projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS r := by
  have heq : (mulRightRestrictAddEquiv a S hS).symm
      ⟨r * a, mul_left_mem_span_singleton_left r a⟩ =
      ⟨projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS r,
        projector_apply_mem hS r⟩ := by
    rw [mulRightRestrictAddEquiv_symm_eq_iff]; dsimp only
    rw [← mul_projector_one_eq hS r, mul_assoc,
      (leftIdeal_mul_projector_one_eq_iff hS a).2.mpr le_rfl]
  exact congrArg Subtype.val heq

/-- The group endomorphism
$\psi(r) = (({}_a\varphi)|_{\mathcal{S}})^{-1}(\rho_{\mathcal{R}a,\mathcal{T}}(r))$ on `R`. -/
noncomputable def reflexiveLprinLannEndo (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    R →+ R :=
  S.toAddSubgroup.subtype.comp
    ((mulRightRestrictAddEquiv a S hS).symm.toAddMonoidHom.comp
      ((projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT).codRestrict
        (Submodule.span R ({a} : Set R)).toAddSubgroup (projector_apply_mem hT)))

/-- Definitional unfolding of `reflexiveLprinLannEndo`. -/
theorem reflexiveLprinLannEndo_def (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    reflexiveLprinLannEndo a S T hS hT =
      S.toAddSubgroup.subtype.comp
        ((mulRightRestrictAddEquiv a S hS).symm.toAddMonoidHom.comp
          ((projector (Submodule.span R ({a} : Set R)).toAddSubgroup
              T.toAddSubgroup hT).codRestrict
            (Submodule.span R ({a} : Set R)).toAddSubgroup (projector_apply_mem hT))) := (rfl)

/-- Pointwise evaluation of `reflexiveLprinLannEndo`. -/
@[simp]
theorem reflexiveLprinLannEndo_apply (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) (r : R) :
    reflexiveLprinLannEndo a S T hS hT r =
      ((mulRightRestrictAddEquiv a S hS).symm
        ⟨projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT r,
          projector_apply_mem hT r⟩ : R) := (rfl)

/-- Every value of `reflexiveLprinLannEndo` lies in `S`. -/
lemma reflexiveLprinLannEndo_apply_mem (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) (r : R) :
    reflexiveLprinLannEndo a S T hS hT r ∈ S :=
  ((mulRightRestrictAddEquiv a S hS).symm
    ⟨projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT r,
      projector_apply_mem hT r⟩).2

/-- Right multiplication by `a` recovers $\rho_{\mathcal{R}a,\mathcal{T}}(r)$ from $\psi(r)$. -/
theorem reflexiveLprinLannEndo_apply_mul (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) (r : R) :
    reflexiveLprinLannEndo a S T hS hT r * a =
      projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT r :=
  mulRightRestrictAddEquiv_symm_mul a S hS _

/-- Characterization of `reflexiveLprinLannEndo a S T hS hT r = s`. -/
theorem reflexiveLprinLannEndo_apply_eq_iff (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) {r s : R} :
    reflexiveLprinLannEndo a S T hS hT r = s ↔
      s ∈ S ∧ s * a =
        projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT r :=
  ⟨fun h ↦ h ▸ ⟨reflexiveLprinLannEndo_apply_mem a S T hS hT r,
      reflexiveLprinLannEndo_apply_mul a S T hS hT r⟩,
    fun ⟨hsS, hsa⟩ ↦ eq_of_mem_leftIdeal_mul_eq hS
      (reflexiveLprinLannEndo_apply_mem a S T hS hT r) hsS
      ((reflexiveLprinLannEndo_apply_mul a S T hS hT r).trans hsa.symm)⟩

/-- The image of `reflexiveLprinLannEndo` equals `S`. -/
@[simp]
theorem reflexiveLprinLannEndo_range (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    (reflexiveLprinLannEndo a S T hS hT).range = S.toAddSubgroup := by
  ext s; rw [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup]
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ reflexiveLprinLannEndo_apply_mem a S T hS hT r, fun hsS ↦
    ⟨s * a, (reflexiveLprinLannEndo_apply_eq_iff a S T hS hT).mpr
      ⟨hsS, (projector_apply_of_mem_left hT (mul_left_mem_span_singleton_left s a)).symm⟩⟩⟩

/-- The kernel of `reflexiveLprinLannEndo` equals `T`. -/
@[simp]
theorem reflexiveLprinLannEndo_ker (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    (reflexiveLprinLannEndo a S T hS hT).ker = T.toAddSubgroup := by
  ext r
  rw [AddMonoidHom.mem_ker, reflexiveLprinLannEndo_apply_eq_iff, Submodule.mem_toAddSubgroup]
  simp only [S.zero_mem, true_and, zero_mul]
  rw [eq_comm, projector_apply_eq_zero_iff, Submodule.mem_toAddSubgroup]

/-- Evaluating `reflexiveLprinLannEndo` at `a` yields $\rho_{\mathcal{S},\mathrm{lann}(a)}(1)$. -/
theorem reflexiveLprinLannEndo_apply_self (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    reflexiveLprinLannEndo a S T hS hT a =
      projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 := by
  rw [reflexiveLprinLannEndo_apply_eq_iff]
  refine ⟨projector_apply_mem hS 1, ?_⟩
  rw [(leftIdeal_mul_projector_one_eq_iff hS a).2.mpr le_rfl,
    projector_apply_of_mem_left hT (Submodule.subset_span rfl)]

/-- Existence and uniqueness of `b ∈ S` solving `b * a = ρ_{Ra, T}(1)`. -/
theorem existsUnique_mem_leftIdeal_mul_eq_projector_one (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    ∃! b : R, b ∈ S ∧
      b * a = projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 :=
  ⟨reflexiveLprinLannEndo a S T hS hT 1,
    ⟨reflexiveLprinLannEndo_apply_mem a S T hS hT 1,
      reflexiveLprinLannEndo_apply_mul a S T hS hT 1⟩,
    fun _ ⟨hbS, hba⟩ ↦ eq_of_mem_leftIdeal_mul_eq hS hbS
      (reflexiveLprinLannEndo_apply_mem a S T hS hT 1)
      (hba.trans (reflexiveLprinLannEndo_apply_mul a S T hS hT 1).symm)⟩

/-- Three-way group isomorphism characterization of `IsReflexiveLprinLannInverse a S T b`. -/
theorem isReflexiveLprinLannInverse_addEquiv_tfae (a b : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    List.TFAE
      [b ∈ S ∧
         b * a = projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1,
       reflexiveLprinLannEndo a S T hS hT = AddMonoidHom.mulRight b,
       IsReflexiveLprinLannInverse a S T b] := by
  tfae_have 1 → 2 := by
    rintro ⟨hbS, hba⟩; ext r
    rw [AddMonoidHom.mulRight_apply, reflexiveLprinLannEndo_apply_eq_iff]
    refine ⟨by simpa only [smul_eq_mul] using S.smul_mem r hbS,
      by rw [mul_assoc, hba, mul_projector_one_eq hT r]⟩
  tfae_have 2 → 3 := by
    intro hψ
    have hspan : Submodule.span R ({b} : Set R) = S := leftIdeal_eq_of_toAddSubgroup_eq
      (by rw [← range_mulRight_eq_span_left, ← hψ, reflexiveLprinLannEndo_range])
    have hlann : Ring.elemLeftAnnihilator b = T := leftIdeal_eq_of_toAddSubgroup_eq
      (by rw [← ker_mulRight_eq_leftAnnihilator, ← hψ, reflexiveLprinLannEndo_ker])
    have hab : a * b =
        projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 := by
      simpa only [AddMonoidHom.mulRight_apply] using
        (DFunLike.congr_fun hψ.symm a).trans (reflexiveLprinLannEndo_apply_self a S T hS hT)
    have haba : a * b * a = a := by
      rw [hab]; exact (leftIdeal_mul_projector_one_eq_iff hS a).2.mpr le_rfl
    have hbab : b * a * b = b := by
      rw [mul_assoc, hab, mul_projector_one_eq hS b]
      exact projector_apply_of_mem_left hS (hspan ▸ Submodule.subset_span rfl)
    exact isReflexiveLprinLannInverse_iff.mpr
      ⟨isSemigroupInverse_iff.mpr ⟨haba, hbab⟩, hspan, hlann⟩
  tfae_have 3 → 1 := by
    intro hb
    obtain ⟨hsemi, hspan, hlann⟩ := isReflexiveLprinLannInverse_iff.mp hb
    have hp := hlann ▸ isSemigroupInverse_iff_eqProjector_mulRight_swap.mp hsemi
    refine ⟨hspan ▸ Submodule.subset_span rfl, ?_⟩
    simpa only [AddMonoidHom.mulRight_apply, one_mul] using DFunLike.congr_fun (hp.eq hT) 1
  tfae_finish

/-- Explicit realization of `IsReflexiveLprinLannInverse` via `reflexiveLprinLannEndo ... 1`. -/
theorem isReflexiveLprinLannInverse_reflexiveLprinLannEndo_one (a : R) (S T : Submodule R R)
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    IsReflexiveLprinLannInverse a S T (reflexiveLprinLannEndo a S T hS hT 1) :=
  ((isReflexiveLprinLannInverse_addEquiv_tfae a _ S T hS hT).out 1 3).mp
    (And.intro (reflexiveLprinLannEndo_apply_mem a S T hS hT 1)
      (reflexiveLprinLannEndo_apply_mul a S T hS hT 1))

end LeftGroupIsomorphism

/-! ### Existence theorems for prescribed `{1,2}`-inverses -/

section ReflexiveExistenceTheorems

variable {R : Type*} [Ring R]

/-- Four-way existence characterization for `HasReflexiveRprinRannInverse a S T`. -/
theorem hasReflexiveRprinRannInverse_tfae (a : R) (S T : Submodule Rᵐᵒᵖ R) :
    List.TFAE
      [HasReflexiveRprinRannInverse a S T,
       IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)) T ∧
         IsCompl S (Ring.elemRightAnnihilator a),
       IsCompl (leftMulRightIdeal a S) T ∧
         Ring.elemRightAnnihilator a ⊓ S = ⊥ ∧
         Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊓ T = ⊥,
       ∃ x ∈ S,
         EqProjector (AddMonoidHom.mulLeft (a * x)) (leftMulRightIdeal a S).toAddSubgroup
             T.toAddSubgroup ∧
           Ring.elemRightAnnihilator a ⊓ S = ⊥ ∧
           Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊓ T = ⊥] := by
  tfae_have 1 → 2 := by
    intro h; obtain ⟨x, hx⟩ := hasReflexiveRprinRannInverse_iff.mp h
    obtain ⟨hsemi, hS, hT⟩ := isReflexiveRprinRannInverse_iff.mp hx
    have hax := hT ▸ isSemigroupInverse_iff_eqProjector_mulLeft_mul.mp hsemi
    have hxa := hS ▸ isSemigroupInverse_iff_eqProjector_mulLeft_swap.mp hsemi
    exact ⟨isCompl_rightIdeal_toAddSubgroup_iff.mpr hax.isCompl,
      isCompl_rightIdeal_toAddSubgroup_iff.mpr hxa.isCompl⟩
  tfae_have 2 → 3 := by
    rintro ⟨hT, hS⟩
    have hS' := isCompl_rightIdeal_toAddSubgroup_iff.mp hS
    have hEq : leftMulRightIdeal a S = Submodule.span Rᵐᵒᵖ ({a} : Set R) := by
      refine le_antisymm (fun _ hr ↦ ?_) (fun _ hr ↦ ?_)
      · obtain ⟨s, _, rfl⟩ := mem_leftMulRightIdeal_iff.mp hr
        exact mul_right_mem_span_singleton_right a s
      · obtain ⟨s, rfl⟩ := mem_span_singleton_right_iff.mp hr
        refine mem_leftMulRightIdeal_iff.mpr
          ⟨projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS' s,
            projector_apply_mem hS' s, ?_⟩
        rw [← projector_one_mul_eq hS' s, ← mul_assoc,
          (rightIdeal_projector_one_mul_eq_iff hS' a).2.mpr le_rfl]
    exact ⟨hEq.symm ▸ hT, disjoint_iff.mp hS.disjoint.symm, disjoint_iff.mp hT.disjoint⟩
  tfae_have 3 → 1 := by
    rintro ⟨hcompl, hdisjS, hdisjT⟩
    obtain ⟨x, hx⟩ := hasOuterRprinRannInverse_iff.mp
      (((hasOuterRprinRannInverse_tfae a S T).out 3 1).mp (And.intro hcompl hdisjS))
    have hinner : IsInnerInverse a x := by
      rw [isInnerInverse_iff, ← sub_eq_zero]
      refine eq_zero_of_inf_right_eq_bot hdisjT ?_ ?_
      · rw [show a * x * a - a = a * (x * a - 1) by rw [mul_sub, mul_one, mul_assoc]]
        exact mul_right_mem_span_singleton_right a (x * a - 1)
      · rw [← hx.rightAnnihilator_eq, Ring.mem_rightAnnihilator_iff, mul_sub,
          ← mul_assoc x (a * x) a, ← mul_assoc x a x, hx.mul_self, sub_self]
    exact hasReflexiveRprinRannInverse_iff.mpr
      ⟨x, (isReflexiveRprinRannInverse_def a S T x).mpr ⟨hx, hinner⟩⟩
  tfae_have 3 ↔ 4 := by
    have h := (hasOuterRprinRannInverse_tfae a S T).out 3 2
    exact ⟨fun ⟨hcompl, hdisjS, hdisjT⟩ ↦
        let ⟨x, hxS, hp, _⟩ := h.mp ⟨hcompl, hdisjS⟩
        ⟨x, hxS, hp, hdisjS, hdisjT⟩,
      fun ⟨x, hxS, hp, hdisjS, hdisjT⟩ ↦
        ⟨(h.mpr ⟨x, hxS, hp, hdisjS⟩).1, hdisjS, hdisjT⟩⟩
  tfae_finish

/-- Four-way existence characterization for `HasReflexiveLprinLannInverse a S T`. -/
theorem hasReflexiveLprinLannInverse_tfae (a : R) (S T : Submodule R R) :
    List.TFAE
      [HasReflexiveLprinLannInverse a S T,
       IsCompl (Submodule.span R ({a} : Set R)) T ∧
         IsCompl S (Ring.elemLeftAnnihilator a),
       IsCompl (rightMulLeftIdeal S a) T ∧
         Ring.elemLeftAnnihilator a ⊓ S = ⊥ ∧
         Submodule.span R ({a} : Set R) ⊓ T = ⊥,
       ∃ x ∈ S,
         EqProjector (AddMonoidHom.mulRight (x * a)) (rightMulLeftIdeal S a).toAddSubgroup
             T.toAddSubgroup ∧
           Ring.elemLeftAnnihilator a ⊓ S = ⊥ ∧
           Submodule.span R ({a} : Set R) ⊓ T = ⊥] := by
  tfae_have 1 → 2 := by
    intro h; obtain ⟨x, hx⟩ := hasReflexiveLprinLannInverse_iff.mp h
    obtain ⟨hsemi, hS, hT⟩ := isReflexiveLprinLannInverse_iff.mp hx
    have hxa := hT ▸ isSemigroupInverse_iff_eqProjector_mulRight_swap.mp hsemi
    have hax := hS ▸ isSemigroupInverse_iff_eqProjector_mulRight_mul.mp hsemi
    exact ⟨isCompl_leftIdeal_toAddSubgroup_iff.mpr hxa.isCompl,
      isCompl_leftIdeal_toAddSubgroup_iff.mpr hax.isCompl⟩
  tfae_have 2 → 3 := by
    rintro ⟨hT, hS⟩
    have hS' := isCompl_leftIdeal_toAddSubgroup_iff.mp hS
    have hEq : rightMulLeftIdeal S a = Submodule.span R ({a} : Set R) := by
      refine le_antisymm (fun _ hr ↦ ?_) (fun _ hr ↦ ?_)
      · obtain ⟨s, _, rfl⟩ := mem_rightMulLeftIdeal_iff.mp hr
        exact mul_left_mem_span_singleton_left s a
      · obtain ⟨s, rfl⟩ := mem_span_singleton_left_iff.mp hr
        refine mem_rightMulLeftIdeal_iff.mpr
          ⟨projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS' s,
            projector_apply_mem hS' s, ?_⟩
        rw [← mul_projector_one_eq hS' s, mul_assoc,
          (leftIdeal_mul_projector_one_eq_iff hS' a).2.mpr le_rfl]
    exact ⟨hEq.symm ▸ hT, disjoint_iff.mp hS.disjoint.symm, disjoint_iff.mp hT.disjoint⟩
  tfae_have 3 → 1 := by
    rintro ⟨hcompl, hdisjS, hdisjT⟩
    obtain ⟨x, hx⟩ := hasOuterLprinLannInverse_iff.mp
      (((hasOuterLprinLannInverse_tfae a S T).out 3 1).mp (And.intro hcompl hdisjS))
    have hinner : IsInnerInverse a x := by
      rw [isInnerInverse_iff, ← sub_eq_zero]
      refine eq_zero_of_inf_left_eq_bot hdisjT ?_ ?_
      · rw [show a * x * a - a = (a * x - 1) * a by rw [sub_mul, one_mul]]
        exact mul_left_mem_span_singleton_left (a * x - 1) a
      · rw [← hx.leftAnnihilator_eq, Ring.mem_leftAnnihilator_iff, sub_mul,
          mul_assoc a x a, mul_assoc a (x * a) x, hx.mul_self, sub_self]
    exact hasReflexiveLprinLannInverse_iff.mpr
      ⟨x, (isReflexiveLprinLannInverse_def a S T x).mpr ⟨hx, hinner⟩⟩
  tfae_have 3 ↔ 4 := by
    have h := (hasOuterLprinLannInverse_tfae a S T).out 3 2
    exact ⟨fun ⟨hcompl, hdisjS, hdisjT⟩ ↦
        let ⟨x, hxS, hp, _⟩ := h.mp ⟨hcompl, hdisjS⟩
        ⟨x, hxS, hp, hdisjS, hdisjT⟩,
      fun ⟨x, hxS, hp, hdisjS, hdisjT⟩ ↦
        ⟨(h.mpr ⟨x, hxS, hp, hdisjS⟩).1, hdisjS, hdisjT⟩⟩
  tfae_finish

/-- Four-way existence characterization for `HasReflexiveRprinLprinInverse a S S'` (using the
repaired left ideal `rightMulLeftIdeal S' a` in the third item). -/
theorem hasReflexiveRprinLprinInverse_tfae (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) :
    List.TFAE
      [HasReflexiveRprinLprinInverse a S S',
       IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)) (Ring.rightAnnihilator (S' : Set R)) ∧
         IsCompl S (Ring.elemRightAnnihilator a) ∧
         IsCompl (Submodule.span R ({a} : Set R)) (Ring.leftAnnihilator (S : Set R)) ∧
         IsCompl S' (Ring.elemLeftAnnihilator a),
       IsCompl (leftMulRightIdeal a S) (Ring.rightAnnihilator (S' : Set R)) ∧
         Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊓ Ring.rightAnnihilator (S' : Set R) = ⊥ ∧
         IsCompl (rightMulLeftIdeal S' a) (Ring.leftAnnihilator (S : Set R)) ∧
         Submodule.span R ({a} : Set R) ⊓ Ring.leftAnnihilator (S : Set R) = ⊥,
       ∃ x ∈ (S : Set R) ∩ S',
         EqProjector (AddMonoidHom.mulLeft (a * x)) (leftMulRightIdeal a S).toAddSubgroup
             (Ring.rightAnnihilator (S' : Set R)).toAddSubgroup ∧
           Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊓ Ring.rightAnnihilator (S' : Set R) = ⊥ ∧
           EqProjector (AddMonoidHom.mulRight (x * a)) (rightMulLeftIdeal S' a).toAddSubgroup
             (Ring.leftAnnihilator (S : Set R)).toAddSubgroup ∧
           Submodule.span R ({a} : Set R) ⊓ Ring.leftAnnihilator (S : Set R) = ⊥] := by
  tfae_have 1 → 2 := by
    intro h; obtain ⟨x, hx⟩ := hasReflexiveRprinLprinInverse_iff.mp h
    have hR :=
      ((hasReflexiveRprinRannInverse_tfae a S (Ring.rightAnnihilator (S' : Set R))).out 1 2).mp
        (hasReflexiveRprinRannInverse_iff.mpr ⟨x, hx.isReflexiveRprinRannInverse⟩)
    have hL :=
      ((hasReflexiveLprinLannInverse_tfae a S' (Ring.leftAnnihilator (S : Set R))).out 1 2).mp
        (hasReflexiveLprinLannInverse_iff.mpr ⟨x, hx.isReflexiveLprinLannInverse⟩)
    exact ⟨hR.1, hR.2, hL.1, hL.2⟩
  tfae_have 2 → 3 := by
    rintro ⟨hR1, hR2, hL1, hL2⟩
    have hR :=
      ((hasReflexiveRprinRannInverse_tfae a S (Ring.rightAnnihilator (S' : Set R))).out 2 3).mp
        (And.intro hR1 hR2)
    have hL :=
      ((hasReflexiveLprinLannInverse_tfae a S' (Ring.leftAnnihilator (S : Set R))).out 2 3).mp
        (And.intro hL1 hL2)
    exact ⟨hR.1, hR.2.2, hL.1, hL.2.2⟩
  tfae_have 3 → 1 := by
    rintro ⟨hR, hdisjR, hL, _⟩
    obtain ⟨x, hx⟩ := hasOuterRprinLprinInverse_iff.mp
      (((hasOuterRprinLprinInverse_tfae a S S').out 2 1).mp (And.intro hR hL))
    have hinner : IsInnerInverse a x := by
      rw [isInnerInverse_iff, ← sub_eq_zero]
      refine eq_zero_of_inf_right_eq_bot hdisjR ?_ ?_
      · rw [show a * x * a - a = a * (x * a - 1) by rw [mul_sub, mul_one, mul_assoc]]
        exact mul_right_mem_span_singleton_right a (x * a - 1)
      · rw [← hx.isOuterRprinRannInverse.rightAnnihilator_eq, Ring.mem_rightAnnihilator_iff,
          mul_sub, ← mul_assoc x (a * x) a, ← mul_assoc x a x, hx.mul_self, sub_self]
    exact hasReflexiveRprinLprinInverse_iff.mpr
      ⟨x, (isReflexiveRprinLprinInverse_def a S S' x).mpr ⟨hx, hinner⟩⟩
  tfae_have 1 → 4 := by
    intro h; obtain ⟨x, hx⟩ := hasReflexiveRprinLprinInverse_iff.mp h
    obtain ⟨hxo, _⟩ := (isReflexiveRprinLprinInverse_def a S S' x).mp hx
    have hR :=
      ((hasReflexiveRprinRannInverse_tfae a S (Ring.rightAnnihilator (S' : Set R))).out 1 3).mp
        (hasReflexiveRprinRannInverse_iff.mpr ⟨x, hx.isReflexiveRprinRannInverse⟩)
    have hL :=
      ((hasReflexiveLprinLannInverse_tfae a S' (Ring.leftAnnihilator (S : Set R))).out 1 3).mp
        (hasReflexiveLprinLannInverse_iff.mpr ⟨x, hx.isReflexiveLprinLannInverse⟩)
    exact ⟨x, ⟨hxo.mem_right, hxo.mem_left⟩,
      hxo.isOuterRprinRannInverse.eqProjector_mulLeft_ax, hR.2.2,
      hxo.isOuterLprinLannInverse.eqProjector_mulRight_xa, hL.2.2⟩
  tfae_have 4 → 3 := fun ⟨_, _, hpR, hdisjR, hpL, hdisjL⟩ ↦
    ⟨isCompl_rightIdeal_toAddSubgroup_iff.mpr hpR.isCompl, hdisjR,
      isCompl_leftIdeal_toAddSubgroup_iff.mpr hpL.isCompl, hdisjL⟩
  tfae_finish

end ReflexiveExistenceTheorems

/-! ### Source-erratum counterexample for $\mathcal{S}a \oplus \mathrm{lann}(\mathcal{S})$ -/

section ErratumCounterexample

private abbrev z2End : Type := AddMonoid.End (ℤ × ℤ)

private lemma z2End_nontrivial : Nontrivial z2End :=
  ⟨⟨1, 0, fun h ↦ (by decide : (1 : ℤ) ≠ 0) (congrArg (fun f : z2End ↦ (f (1, 0)).1) h)⟩⟩

private def z2E12 : z2End :=
  { toFun := fun p ↦ (p.2, 0), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

private def z2E21 : z2End :=
  { toFun := fun p ↦ (0, p.1), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

private lemma z2E12_z2E21_semigroup : IsSemigroupInverse z2E12 z2E21 := by
  rw [isSemigroupInverse_iff]; constructor <;> (ext p <;> rfl)

/-- Counterexample in `AddMonoid.End (ℤ × ℤ)` showing that `HasReflexiveRprinLprinInverse a S S'`
can hold while $\mathcal{S}a + \mathrm{lann}(\mathcal{S})$ fails to span the ring (in particular,
$\mathcal{S}a$ and $\mathrm{lann}(\mathcal{S})$ are not complementary additive subgroups, refuting
the misprinted $\mathcal{R} = \mathcal{S}a \oplus \mathrm{lann}(\mathcal{S})$). -/
theorem exists_ring_hasReflexiveRprinLprinInverse_not_isCompl_mulRight_lann :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a : R)
      (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R),
      HasReflexiveRprinLprinInverse a S S' ∧
        ¬ IsCompl (S.toAddSubgroup.map (AddMonoidHom.mulRight a))
            (Ring.leftAnnihilator (S : Set R)).toAddSubgroup ∧
        ∃ r : R, ∀ s ∈ S, ∀ t ∈ Ring.leftAnnihilator (S : Set R), s * a + t ≠ r := by
  let S : Submodule z2Endᵐᵒᵖ z2End := Submodule.span z2Endᵐᵒᵖ ({z2E21} : Set z2End)
  let S' : Submodule z2End z2End := Submodule.span z2End ({z2E21} : Set z2End)
  have hnot : ∀ s ∈ S, ∀ t ∈ Ring.leftAnnihilator (S : Set z2End), s * z2E12 + t ≠ z2E12 := by
    intro s hs t ht heq
    obtain ⟨u, rfl⟩ := mem_span_singleton_right_iff.mp hs
    have htz : t * z2E21 = 0 :=
      Ring.mem_leftAnnihilator.mp ht z2E21 (Submodule.subset_span rfl)
    have ht01 : (t (0, 1)).1 = 0 := congrArg (fun f : z2End ↦ (f (1, 0)).1) htz
    have h1 := congrArg (fun f : z2End ↦ (f (0, 1)).1) heq
    have h0 : ((z2E21 * u * z2E12 + t) (0, 1)).1 = 0 := by
      change (z2E21 (u (z2E12 (0, 1)))).1 + (t (0, 1)).1 = 0; rw [ht01]; rfl
    rw [h0] at h1; exact (by decide : (0 : ℤ) ≠ 1) h1
  refine ⟨z2End, inferInstance, z2End_nontrivial, z2E12, S, S',
    hasReflexiveRprinLprinInverse_iff.mpr
      ⟨z2E21, isReflexiveRprinLprinInverse_iff.mpr ⟨z2E12_z2E21_semigroup, rfl, rfl⟩⟩,
    ?_, z2E12, hnot⟩
  intro hcompl
  obtain ⟨u, hu, t, ht, hut⟩ := (isCompl_addSubgroup_iff.mp hcompl).1 z2E12
  obtain ⟨s, hs, rfl⟩ := AddSubgroup.mem_map.mp hu
  exact hnot s hs t ht hut

end ErratumCounterexample

/-! ### Idempotent ideal generators from outer and reflexive prescribed existence -/

section IdempotentIdealGenerators

variable {R : Type*} [Ring R]

/-- Part (1) (`{2}`-inverse): existence of `outerRprinRannInverse` implies `S = pR` and
`T = rann(q)` for idempotents `p, q`. -/
theorem exists_isIdempotentElem_span_right_rightAnnihilator_of_hasOuterRprinRannInverse
    {a : R} {S T : Submodule Rᵐᵒᵖ R} (h : HasOuterRprinRannInverse a S T) :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span Rᵐᵒᵖ ({p} : Set R) = S ∧ Ring.elemRightAnnihilator q = T := by
  obtain ⟨x, hx⟩ := hasOuterRprinRannInverse_iff.mp h
  exact ⟨x * a, a * x,
    by rw [IsIdempotentElem, ← mul_assoc (x * a) x a, hx.mul_self],
    by rw [IsIdempotentElem, mul_assoc a x (a * x), ← mul_assoc x a x, hx.mul_self],
    hx.isOuterInverse.ideal_annihilator_eqs.2.1.trans hx.span_right_eq,
    hx.isOuterInverse.ideal_annihilator_eqs.1.trans hx.rightAnnihilator_eq⟩

/-- Part (1) (`{1,2}`-inverse): existence of `reflexiveRprinRannInverse` implies `S = pR` and
`T = rann(q)` for idempotents `p, q`. -/
theorem exists_isIdempotentElem_span_right_rightAnnihilator_of_hasReflexiveRprinRannInverse
    {a : R} {S T : Submodule Rᵐᵒᵖ R} (h : HasReflexiveRprinRannInverse a S T) :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span Rᵐᵒᵖ ({p} : Set R) = S ∧ Ring.elemRightAnnihilator q = T := by
  obtain ⟨x, hx⟩ := hasReflexiveRprinRannInverse_iff.mp h
  exact exists_isIdempotentElem_span_right_rightAnnihilator_of_hasOuterRprinRannInverse
    (hasOuterRprinRannInverse_iff.mpr ⟨x, ((isReflexiveRprinRannInverse_def a S T x).mp hx).1⟩)

/-- Part (1) via complementary right ideals `R = aS ⊕ T` and `rann(a) ∩ S = {0}`. -/
theorem exists_isIdempotentElem_span_right_rightAnnihilator_of_isCompl_leftMul
    {a : R} {S T : Submodule Rᵐᵒᵖ R} (hcompl : IsCompl (leftMulRightIdeal a S) T)
    (hdisj : Ring.elemRightAnnihilator a ⊓ S = ⊥) :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span Rᵐᵒᵖ ({p} : Set R) = S ∧ Ring.elemRightAnnihilator q = T :=
  exists_isIdempotentElem_span_right_rightAnnihilator_of_hasOuterRprinRannInverse
    (((hasOuterRprinRannInverse_tfae a S T).out 3 1).mp (And.intro hcompl hdisj))

/-- Part (1) via complementary right ideals `R = aR ⊕ T` and `R = S ⊕ rann(a)`. -/
theorem exists_isIdempotentElem_span_right_rightAnnihilator_of_isCompl
    {a : R} {S T : Submodule Rᵐᵒᵖ R} (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)) T)
    (hS : IsCompl S (Ring.elemRightAnnihilator a)) :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span Rᵐᵒᵖ ({p} : Set R) = S ∧ Ring.elemRightAnnihilator q = T :=
  exists_isIdempotentElem_span_right_rightAnnihilator_of_hasReflexiveRprinRannInverse
    (((hasReflexiveRprinRannInverse_tfae a S T).out 2 1).mp (And.intro hT hS))

/-- Part (2) (`{2}`-inverse): existence of `outerLprinLannInverse` implies `S' = Rp` and
`T' = lann(q)` for idempotents `p, q`. -/
theorem exists_isIdempotentElem_span_left_leftAnnihilator_of_hasOuterLprinLannInverse
    {a : R} {S' T' : Submodule R R} (h : HasOuterLprinLannInverse a S' T') :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span R ({p} : Set R) = S' ∧ Ring.elemLeftAnnihilator q = T' := by
  obtain ⟨x, hx⟩ := hasOuterLprinLannInverse_iff.mp h
  exact ⟨a * x, x * a,
    by rw [IsIdempotentElem, mul_assoc a x (a * x), ← mul_assoc x a x, hx.mul_self],
    by rw [IsIdempotentElem, ← mul_assoc (x * a) x a, hx.mul_self],
    hx.isOuterInverse.ideal_annihilator_eqs.2.2.1.trans hx.span_left_eq,
    hx.isOuterInverse.ideal_annihilator_eqs.2.2.2.trans hx.leftAnnihilator_eq⟩

/-- Part (2) (`{1,2}`-inverse): existence of `reflexiveLprinLannInverse` implies `S' = Rp` and
`T' = lann(q)` for idempotents `p, q`. -/
theorem exists_isIdempotentElem_span_left_leftAnnihilator_of_hasReflexiveLprinLannInverse
    {a : R} {S' T' : Submodule R R} (h : HasReflexiveLprinLannInverse a S' T') :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span R ({p} : Set R) = S' ∧ Ring.elemLeftAnnihilator q = T' := by
  obtain ⟨x, hx⟩ := hasReflexiveLprinLannInverse_iff.mp h
  exact exists_isIdempotentElem_span_left_leftAnnihilator_of_hasOuterLprinLannInverse
    (hasOuterLprinLannInverse_iff.mpr ⟨x, ((isReflexiveLprinLannInverse_def a S' T' x).mp hx).1⟩)

/-- Part (2) via complementary left ideals `R = S'a ⊕ T'` and `lann(a) ∩ S' = {0}`. -/
theorem exists_isIdempotentElem_span_left_leftAnnihilator_of_isCompl_rightMul
    {a : R} {S' T' : Submodule R R} (hcompl : IsCompl (rightMulLeftIdeal S' a) T')
    (hdisj : Ring.elemLeftAnnihilator a ⊓ S' = ⊥) :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span R ({p} : Set R) = S' ∧ Ring.elemLeftAnnihilator q = T' :=
  exists_isIdempotentElem_span_left_leftAnnihilator_of_hasOuterLprinLannInverse
    (((hasOuterLprinLannInverse_tfae a S' T').out 3 1).mp (And.intro hcompl hdisj))

/-- Part (2) via complementary left ideals `R = Ra ⊕ T'` and `R = S' ⊕ lann(a)`. -/
theorem exists_isIdempotentElem_span_left_leftAnnihilator_of_isCompl
    {a : R} {S' T' : Submodule R R} (hT' : IsCompl (Submodule.span R ({a} : Set R)) T')
    (hS' : IsCompl S' (Ring.elemLeftAnnihilator a)) :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span R ({p} : Set R) = S' ∧ Ring.elemLeftAnnihilator q = T' :=
  exists_isIdempotentElem_span_left_leftAnnihilator_of_hasReflexiveLprinLannInverse
    (((hasReflexiveLprinLannInverse_tfae a S' T').out 2 1).mp (And.intro hT' hS'))

/-- Part (3) (`{2}`-inverse): existence of `outerRprinLprinInverse` implies `S = pR` and
`S' = Rq` for idempotents `p, q`. -/
theorem exists_isIdempotentElem_span_right_span_left_of_hasOuterRprinLprinInverse
    {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R} (h : HasOuterRprinLprinInverse a S S') :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span Rᵐᵒᵖ ({p} : Set R) = S ∧ Submodule.span R ({q} : Set R) = S' := by
  obtain ⟨x, hx⟩ := hasOuterRprinLprinInverse_iff.mp h
  exact ⟨x * a, a * x,
    by rw [IsIdempotentElem, ← mul_assoc (x * a) x a, hx.mul_self],
    by rw [IsIdempotentElem, mul_assoc a x (a * x), ← mul_assoc x a x, hx.mul_self],
    hx.isOuterInverse.ideal_annihilator_eqs.2.1.trans hx.span_right_eq,
    hx.isOuterInverse.ideal_annihilator_eqs.2.2.1.trans hx.span_left_eq⟩

/-- Part (3) (`{1,2}`-inverse): existence of `reflexiveRprinLprinInverse` implies `S = pR` and
`S' = Rq` for idempotents `p, q`. -/
theorem exists_isIdempotentElem_span_right_span_left_of_hasReflexiveRprinLprinInverse
    {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    (h : HasReflexiveRprinLprinInverse a S S') :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span Rᵐᵒᵖ ({p} : Set R) = S ∧ Submodule.span R ({q} : Set R) = S' := by
  obtain ⟨x, hx⟩ := hasReflexiveRprinLprinInverse_iff.mp h
  exact exists_isIdempotentElem_span_right_span_left_of_hasOuterRprinLprinInverse
    (hasOuterRprinLprinInverse_iff.mpr ⟨x, ((isReflexiveRprinLprinInverse_def a S S' x).mp hx).1⟩)

/-- Part (3) via complementary ideals `R = aS ⊕ rann(S')` and `R = S'a ⊕ lann(S)`. -/
theorem exists_isIdempotentElem_span_right_span_left_of_isCompl_mul
    {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    (hR : IsCompl (leftMulRightIdeal a S) (Ring.rightAnnihilator (S' : Set R)))
    (hL : IsCompl (rightMulLeftIdeal S' a) (Ring.leftAnnihilator (S : Set R))) :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span Rᵐᵒᵖ ({p} : Set R) = S ∧ Submodule.span R ({q} : Set R) = S' :=
  exists_isIdempotentElem_span_right_span_left_of_hasOuterRprinLprinInverse
    (((hasOuterRprinLprinInverse_tfae a S S').out 2 1).mp (And.intro hR hL))

/-- Part (3) via the four direct-sum decompositions for prescribed principal ideals. -/
theorem exists_isIdempotentElem_span_right_span_left_of_isCompl
    {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    (hR1 : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)) (Ring.rightAnnihilator (S' : Set R)))
    (hR2 : IsCompl S (Ring.elemRightAnnihilator a))
    (hL1 : IsCompl (Submodule.span R ({a} : Set R)) (Ring.leftAnnihilator (S : Set R)))
    (hL2 : IsCompl S' (Ring.elemLeftAnnihilator a)) :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Submodule.span Rᵐᵒᵖ ({p} : Set R) = S ∧ Submodule.span R ({q} : Set R) = S' :=
  exists_isIdempotentElem_span_right_span_left_of_hasReflexiveRprinLprinInverse
    (((hasReflexiveRprinLprinInverse_tfae a S S').out 2 1).mp
      (And.intro hR1 (And.intro hR2 (And.intro hL1 hL2))))

/-- Part (4) (`{2}`-inverse): existence of `outerRannLannInverse` implies `T = rann(p)` and
`T' = lann(q)` for idempotents `p, q`. -/
theorem exists_isIdempotentElem_rightAnnihilator_leftAnnihilator_of_hasOuterRannLannInverse
    {a : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R} (h : HasOuterRannLannInverse a T T') :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Ring.elemRightAnnihilator p = T ∧ Ring.elemLeftAnnihilator q = T' := by
  obtain ⟨x, hx⟩ := hasOuterRannLannInverse_iff.mp h
  exact ⟨a * x, x * a,
    by rw [IsIdempotentElem, mul_assoc a x (a * x), ← mul_assoc x a x, hx.mul_self],
    by rw [IsIdempotentElem, ← mul_assoc (x * a) x a, hx.mul_self],
    hx.isOuterInverse.ideal_annihilator_eqs.1.trans hx.rightAnnihilator_eq,
    hx.isOuterInverse.ideal_annihilator_eqs.2.2.2.trans hx.leftAnnihilator_eq⟩

/-- Part (4) (`{1,2}`-inverse): existence of `reflexiveRannLannInverse` implies `T = rann(p)` and
`T' = lann(q)` for idempotents `p, q`. -/
theorem exists_isIdempotentElem_rightAnnihilator_leftAnnihilator_of_hasReflexiveRannLannInverse
    {a : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R}
    (h : HasReflexiveRannLannInverse a T T') :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Ring.elemRightAnnihilator p = T ∧ Ring.elemLeftAnnihilator q = T' := by
  obtain ⟨x, hx⟩ := hasReflexiveRannLannInverse_iff.mp h
  exact exists_isIdempotentElem_rightAnnihilator_leftAnnihilator_of_hasOuterRannLannInverse
    (hasOuterRannLannInverse_iff.mpr ⟨x, ((isReflexiveRannLannInverse_def a T T' x).mp hx).1⟩)

/-- Part (4) via the explicit annihilation witness `1 - ax ∈ T`, `xT = 0`, `1 - xa ∈ T'`,
`T'x = 0`. -/
theorem exists_isIdempotentElem_rightAnnihilator_leftAnnihilator_of_mem_one_sub
    {a x : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R}
    (h1ax : 1 - a * x ∈ T) (hT : ∀ t ∈ T, x * t = 0)
    (h1xa : 1 - x * a ∈ T') (hT' : ∀ t ∈ T', t * x = 0) :
    ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
      Ring.elemRightAnnihilator p = T ∧ Ring.elemLeftAnnihilator q = T' :=
  exists_isIdempotentElem_rightAnnihilator_leftAnnihilator_of_hasOuterRannLannInverse
    (hasOuterRannLannInverse_iff.mpr
      ⟨x, ((isOuterRannLannInverse_tfae a x T T').out 6 1).mp
        (And.intro h1ax (And.intro hT (And.intro h1xa hT')))⟩)

end IdempotentIdealGenerators

end Papers.arxiv_2304_06149
