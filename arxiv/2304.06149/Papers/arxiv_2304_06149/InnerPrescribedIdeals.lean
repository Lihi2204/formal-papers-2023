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

public import Papers.arxiv_2304_06149.Projectors

import Mathlib.Tactic.TFAE

/-!
# $\{1\}$-Inverses with Prescribed Principal and Annihilator Ideals

Section 4 of Morillas (*Generalized inverses, ideals, and projectors in rings*,
`arXiv:2304.06149v4`, `main.tex:912–1128`) under standard Lean axioms.

## Main declarations & source correspondence

- Observation (`921–928`): `isVonNeumannRegularElem_of_isCompl_span_{right,left}`.
- Eight theorems (`929–1051`): `isInnerInverse_{rprin_rann,lprin_lann,rprin_lprin,rann_lann,`
  `rprin,rann,lprin,lann}_tfae`.
- Idempotent-ideal corollaries (appeared as a 4-part corollary in `v1`, omitted in `v4` and
  subsumed by Section 6 ):
  `exists_isIdempotentElem_{span_right,rightAnnihilator,span_left,leftAnnihilator}_eq_of_isCompl`.
- Remark (`1052–1055`): `isVonNeumannRegularElem_of_projector_one_mem_span_{left,right}`.
- `P 1I sets` (`1059–1111`): `innerInverseParamSet`, `innerInverse{Right,Left}ParamSet`, (1)–(8).

## Formalization Notes

- `main.tex:1052–1055` swaps $a\mathcal{R}$ and $\mathcal{R}a$ (`exists_ring_projector_*`,
  `exists_ring_isInnerInverse_projector_rann_one_not_mem_span_right`).
- `P 1I sets` (5)–(8) (`1093–1109`) fail equality with `innerInverseParamSet`
  (`exists_ring_innerInverseParamSet_ne_{rprin_and_lann,lprin_and_rann}`).
-/

public section

namespace Papers.arxiv_2304_06149

section InnerPrescribedIdealsSection

variable {R : Type*} [Ring R]

/-! ### Private projector-inner-inverse and expression helpers -/

private lemma eqProjector_mulLeft_ax_iff {a x : R} {T : Submodule Rᵐᵒᵖ R} :
    EqProjector (AddMonoidHom.mulLeft (a * x))
      (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ↔
      IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T := by
  rw [eqProjector_mulLeft_iff, Submodule.toAddSubgroup_inj, Submodule.toAddSubgroup_inj]
  refine ⟨fun ⟨hid, hspan, hann⟩ ↦ ⟨?_, hann⟩, fun ⟨hx, hann⟩ ↦
    ⟨hx.isIdempotentElem_mul_right, hx.span_right_eq_span_mul_right.symm, hann⟩⟩
  obtain ⟨r, hr⟩ := mem_span_singleton_right_iff.mp (hspan.symm ▸ Submodule.subset_span rfl)
  rw [isInnerInverse_iff]; conv_lhs => arg 2; rw [← hr]
  rw [← mul_assoc (a * x), hid.eq, hr]
private lemma eqProjector_mulLeft_xa_iff {a x : R} {S : Submodule Rᵐᵒᵖ R} :
    EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
      (Ring.elemRightAnnihilator a).toAddSubgroup ↔
      IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S := by
  rw [eqProjector_mulLeft_iff, Submodule.toAddSubgroup_inj, Submodule.toAddSubgroup_inj]
  refine ⟨fun ⟨hid, hspan, hann⟩ ↦ ⟨?_, hspan⟩, fun ⟨hx, hspan⟩ ↦
    ⟨hx.isIdempotentElem_mul_left, hspan, Ring.rightAnnihilator_mul_of_isInnerInverse hx⟩⟩
  have hm : 1 - x * a ∈ Ring.elemRightAnnihilator (x * a) := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, hid.eq, sub_self]
  rw [hann, Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at hm
  exact isInnerInverse_iff.mpr hm.symm
private lemma eqProjector_mulRight_ax_iff {a x : R} {S : Submodule R R} :
    EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
      (Ring.elemLeftAnnihilator a).toAddSubgroup ↔
      IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S := by
  rw [eqProjector_mulRight_iff, Submodule.toAddSubgroup_inj, Submodule.toAddSubgroup_inj]
  refine ⟨fun ⟨hid, hspan, hann⟩ ↦ ⟨?_, hspan⟩, fun ⟨hx, hspan⟩ ↦
    ⟨hx.isIdempotentElem_mul_right, hspan, Ring.leftAnnihilator_mul_of_isInnerInverse hx⟩⟩
  have hm : 1 - a * x ∈ Ring.elemLeftAnnihilator (a * x) := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, hid.eq, sub_self]
  rw [hann, Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, sub_eq_zero] at hm
  exact isInnerInverse_iff.mpr hm.symm
private lemma eqProjector_mulRight_xa_iff {a x : R} {T : Submodule R R} :
    EqProjector (AddMonoidHom.mulRight (x * a))
      (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup ↔
      IsInnerInverse a x ∧ Ring.elemLeftAnnihilator (x * a) = T := by
  rw [eqProjector_mulRight_iff, Submodule.toAddSubgroup_inj, Submodule.toAddSubgroup_inj]
  refine ⟨fun ⟨hid, hspan, hann⟩ ↦ ⟨?_, hann⟩, fun ⟨hx, hann⟩ ↦
    ⟨hx.isIdempotentElem_mul_left, hx.span_left_eq_span_mul_left.symm, hann⟩⟩
  obtain ⟨r, hr⟩ := mem_span_singleton_left_iff.mp (hspan.symm ▸ Submodule.subset_span rfl)
  rw [isInnerInverse_iff]; conv_lhs => arg 1; arg 1; rw [← hr]
  rw [mul_assoc (r * (x * a)), mul_assoc r, hid.eq, hr]

private lemma mulLeft_one_eq_of_eqProjector {e : R} {S T : AddSubgroup R}
    (h : EqProjector (AddMonoidHom.mulLeft e) S T) : e = projector S T h.isCompl 1 := by
  simpa only [AddMonoidHom.coe_mulLeft, mul_one] using DFunLike.congr_fun (h.eq h.isCompl) 1
private lemma mulRight_one_eq_of_eqProjector {e : R} {S T : AddSubgroup R}
    (h : EqProjector (AddMonoidHom.mulRight e) S T) : e = projector S T h.isCompl 1 := by
  simpa only [AddMonoidHom.mulRight_apply, one_mul] using DFunLike.congr_fun (h.eq h.isCompl) 1
private lemma eq_of_eqProjector_mulLeft {e₁ e₂ : R} {S T : AddSubgroup R}
    (h₁ : EqProjector (AddMonoidHom.mulLeft e₁) S T)
    (h₂ : EqProjector (AddMonoidHom.mulLeft e₂) S T) : e₁ = e₂ :=
  (mulLeft_one_eq_of_eqProjector h₁).trans (mulLeft_one_eq_of_eqProjector h₂).symm
private lemma eq_of_eqProjector_mulRight {e₁ e₂ : R} {S T : AddSubgroup R}
    (h₁ : EqProjector (AddMonoidHom.mulRight e₁) S T)
    (h₂ : EqProjector (AddMonoidHom.mulRight e₂) S T) : e₁ = e₂ :=
  (mulRight_one_eq_of_eqProjector h₁).trans (mulRight_one_eq_of_eqProjector h₂).symm

private lemma mul_add_pert_eq {a a1 : R} (ha1 : IsInnerInverse a a1) (u y : R) :
    a * (u + (1 - a1 * a) * y * (1 - a * a1)) = a * u := by
  have hz : a * (1 - a1 * a) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ha1.eq, sub_self]
  rw [mul_add, ← mul_assoc a, ← mul_assoc a, hz, zero_mul, zero_mul, add_zero]
private lemma add_pert_mul_eq {a a1 : R} (ha1 : IsInnerInverse a a1) (u y : R) :
    (u + (1 - a1 * a) * y * (1 - a * a1)) * a = u * a := by
  have hz : (1 - a * a1) * a = 0 := by rw [sub_mul, one_mul, ha1.eq, sub_self]
  rw [add_mul, mul_assoc ((1 - a1 * a) * y), hz, mul_zero, add_zero]

private lemma innerInverse_self_param_eq {a x : R} (hx : IsInnerInverse a x) :
    x * a * x + (1 - x * a) * x * (1 - a * x) = x := by
  have hmul : (x * a * x) * (a * x) = x * (a * x) := by
    rw [mul_assoc x a x, ← mul_assoc (x * (a * x)) a x, mul_assoc x (a * x) a, hx.eq, mul_assoc]
  rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, hmul, sub_self, sub_zero, add_sub_cancel]
private lemma double_param_symm {a x p q : R} (hx : IsInnerInverse a x) (hp : x * a = p)
    (hq : a * x = q) : x = p * x * q + (1 - x * a) * x * (1 - a * x) := by
  rw [← hp, ← hq, show x * a * x * (a * x) = x * a * x from by
      rw [mul_assoc x a x, ← mul_assoc (x * (a * x)) a x, mul_assoc x (a * x) a, hx.eq,
        ← mul_assoc],
    innerInverse_self_param_eq hx]
private lemma left_param_symm {a x p : R} (hx : IsInnerInverse a x) (hp : x * a = p) :
    x = p * x + (1 - x * a) * x * (1 - a * x) := by rw [← hp, innerInverse_self_param_eq hx]
private lemma right_param_symm {a x q : R} (hx : IsInnerInverse a x) (hq : a * x = q) :
    x = x * q + (1 - x * a) * x * (1 - a * x) := by
  rw [← hq, ← mul_assoc, innerInverse_self_param_eq hx]

private lemma mul_left_right_of_pert {a a1 y L R' x : R} (ha1 : IsInnerInverse a a1)
    (hL : a * L = a) (hR : R' * a = a)
    (hx : x = L * a1 * R' + (1 - a1 * a) * y * (1 - a * a1)) :
    IsInnerInverse a x ∧ a * x = a * a1 * R' ∧ x * a = L * (a1 * a) := by
  have hax : a * x = a * a1 * R' := by
    rw [hx, mul_add_pert_eq ha1, ← mul_assoc a (L * a1) R', ← mul_assoc a L a1, hL, mul_assoc]
  exact ⟨isInnerInverse_iff.mpr (by rw [hax, mul_assoc (a * a1) R' a, hR, ha1.eq]), hax,
    by rw [hx, add_pert_mul_eq ha1, mul_assoc (L * a1) R' a, hR, mul_assoc]⟩

private lemma mul_projector_rann_one {a : R} {S : Submodule Rᵐᵒᵖ R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup) :
    a * projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 = a :=
  (rightIdeal_projector_one_mul_eq_iff hS a).2.mpr le_rfl
private lemma projector_rprin_one_mul {a : R} {T : Submodule Rᵐᵒᵖ R}
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 * a = a :=
  (rightIdeal_projector_one_mul_eq_iff hT a).1.mpr le_rfl
private lemma projector_lann_one_mul {a : R} {S : Submodule R R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup) :
    projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 * a = a :=
  (leftIdeal_mul_projector_one_eq_iff hS a).2.mpr le_rfl
private lemma mul_projector_lprin_one {a : R} {T : Submodule R R}
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    a * projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 = a :=
  (leftIdeal_mul_projector_one_eq_iff hT a).1.mpr le_rfl

private lemma rightAnnihilator_eq_of_mul_eq_mul_projector {a x a1 : R} {T : Submodule Rᵐᵒᵖ R}
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
    (ha1 : IsInnerInverse a a1) (hax : a * x = a * a1 *
      projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1) :
    Ring.elemRightAnnihilator (a * x) = T := by
  ext r; obtain ⟨s, hs⟩ := mem_span_singleton_right_iff.mp (projector_apply_mem hT r)
  rw [Ring.mem_rightAnnihilator_iff, hax, mul_assoc (a * a1), projector_one_mul_eq hT r,
    ← hs, ← mul_assoc, ha1.eq, hs, projector_apply_eq_zero_iff, Submodule.mem_toAddSubgroup]
private lemma span_right_eq_of_mul_eq_projector_mul {a x a1 : R} {S : Submodule Rᵐᵒᵖ R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (ha1 : IsInnerInverse a a1) (hxa : x * a = projector S.toAddSubgroup
      (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * (a1 * a)) :
    Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S := by
  refine le_antisymm ?_ fun s hs ↦ mem_span_singleton_right_iff.mpr ⟨s, ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem, hxa]
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      S.smul_mem (MulOpposite.op (a1 * a)) (projector_apply_mem hS 1)
  · have hp0 : projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 *
        ((1 - a1 * a) * s) = 0 := by
      rw [projector_one_mul_eq hS]; exact projector_apply_of_mem_right hS
        (by rw [Submodule.mem_toAddSubgroup, Ring.mem_rightAnnihilator_iff, ← mul_assoc, mul_sub,
          mul_one, ← mul_assoc, ha1.eq, sub_self, zero_mul])
    rw [hxa, mul_assoc _ (a1 * a), ← add_zero (_ * (a1 * a * s)), ← hp0, ← mul_add, ← add_mul,
      add_sub_cancel, one_mul, projector_one_mul_eq hS, projector_apply_of_mem_left hS hs]
private lemma span_left_eq_of_mul_eq_mul_projector {a x a1 : R} {S : Submodule R R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (ha1 : IsInnerInverse a a1) (hax : a * x = (a * a1) *
      projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1) :
    Submodule.span R ({a * x} : Set R) = S := by
  refine le_antisymm ?_ fun s hs ↦ mem_span_singleton_left_iff.mpr ⟨s, ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem, hax]
    simpa only [smul_eq_mul] using S.smul_mem (a * a1) (projector_apply_mem hS 1)
  · have hp0 : (s * (1 - a * a1)) *
        projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 = 0 := by
      rw [mul_projector_one_eq hS]; exact projector_apply_of_mem_right hS
        (by rw [Submodule.mem_toAddSubgroup, Ring.mem_leftAnnihilator_iff, mul_assoc, sub_mul,
          one_mul, ha1.eq, sub_self, mul_zero])
    rw [hax, ← mul_assoc s (a * a1), ← add_zero (s * (a * a1) * _), ← hp0, ← add_mul, ← mul_add,
      add_sub_cancel, mul_one, mul_projector_one_eq hS, projector_apply_of_mem_left hS hs]
private lemma leftAnnihilator_eq_of_mul_eq_projector_mul {a x a1 : R} {T : Submodule R R}
    (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
    (ha1 : IsInnerInverse a a1) (hxa : x * a =
      projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 * a1 * a) :
    Ring.elemLeftAnnihilator (x * a) = T := by
  ext r; obtain ⟨s, hs⟩ := mem_span_singleton_left_iff.mp (projector_apply_mem hT r)
  rw [Ring.mem_leftAnnihilator_iff, hxa, ← mul_assoc, ← mul_assoc r _ a1,
    mul_projector_one_eq hT r, ← hs, mul_assoc s a a1, mul_assoc s (a * a1) a, ha1.eq, hs,
    projector_apply_eq_zero_iff, Submodule.mem_toAddSubgroup]

/-! ### Regularity from ideal complements (`main.tex:921–928`) -/

/-- Observation (`main.tex:921–925`): $\mathcal{R} = a\mathcal{R} \oplus \mathcal{T}$ implies
$a\{1\} \neq \emptyset$. -/
theorem isVonNeumannRegularElem_of_isCompl_span_right {a : R} {T : Submodule Rᵐᵒᵖ R}
    (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    IsVonNeumannRegularElem a :=
  let ⟨z, hz⟩ := mem_span_singleton_right_iff.mp (projector_apply_mem hT 1)
  ⟨z, isInnerInverse_iff.mpr (by rw [hz, projector_one_mul_eq hT a,
    projector_apply_of_mem_left hT (Submodule.subset_span rfl)])⟩

/-- Observation (`main.tex:925–928`): $\mathcal{R} = \mathcal{R}a \oplus \mathcal{T}'$ implies
$a\{1\} \neq \emptyset$. -/
theorem isVonNeumannRegularElem_of_isCompl_span_left {a : R} {T' : Submodule R R}
    (hT' : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup) :
    IsVonNeumannRegularElem a :=
  let ⟨z, hz⟩ := mem_span_singleton_left_iff.mp (projector_apply_mem hT' 1)
  ⟨z, isInnerInverse_iff.mpr (by rw [mul_assoc, hz, mul_projector_one_eq hT' a,
    projector_apply_of_mem_left hT' (Submodule.subset_span rfl)])⟩

/-! ### Eight expression theorems (`main.tex:929–1051`) -/

/-- Theorem (, `main.tex:929–938`). -/
theorem isInnerInverse_rprin_rann_tfae (a x : R) (S T : Submodule Rᵐᵒᵖ R) :
    List.TFAE
      [IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
          Ring.elemRightAnnihilator (a * x) = T,
       EqProjector (AddMonoidHom.mulLeft (a * x))
          (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
          EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
            (Ring.elemRightAnnihilator a).toAddSubgroup,
       ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
          (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
          (a1 y : R), IsInnerInverse a a1 ∧
          x = projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * a1 *
            projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 +
            (1 - a1 * a) * y * (1 - a * a1)] := by
  tfae_have 1 → 2 := fun ⟨hx, hS, hT⟩ ↦
    ⟨eqProjector_mulLeft_ax_iff.mpr ⟨hx, hT⟩, eqProjector_mulLeft_xa_iff.mpr ⟨hx, hS⟩⟩
  tfae_have 2 → 3 := fun ⟨h1, h2⟩ ↦ ⟨h2.isCompl, h1.isCompl, x, x,
    (eqProjector_mulLeft_ax_iff.mp h1).1, double_param_symm (eqProjector_mulLeft_ax_iff.mp h1).1
      (mulLeft_one_eq_of_eqProjector h2) (mulLeft_one_eq_of_eqProjector h1)⟩
  tfae_have 3 → 1 := fun ⟨hS, hT, a1, y, ha1, hx⟩ ↦
    let ⟨hi, hax, hxa⟩ := mul_left_right_of_pert ha1 (mul_projector_rann_one hS)
      (projector_rprin_one_mul hT) hx
    ⟨hi, span_right_eq_of_mul_eq_projector_mul hS ha1 hxa,
      rightAnnihilator_eq_of_mul_eq_mul_projector hT ha1 hax⟩
  tfae_finish

/-- Theorem (, `main.tex:978–987`). -/
theorem isInnerInverse_lprin_lann_tfae (a x : R) (S T : Submodule R R) :
    List.TFAE
      [IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S ∧
          Ring.elemLeftAnnihilator (x * a) = T,
       EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
          (Ring.elemLeftAnnihilator a).toAddSubgroup ∧ EqProjector (AddMonoidHom.mulRight (x * a))
          (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup,
       ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
          (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
          (a1 y : R), IsInnerInverse a a1 ∧
          x = projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 * a1 *
            projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 +
            (1 - a1 * a) * y * (1 - a * a1)] := by
  tfae_have 1 → 2 := fun ⟨hx, hS, hT⟩ ↦
    ⟨eqProjector_mulRight_ax_iff.mpr ⟨hx, hS⟩, eqProjector_mulRight_xa_iff.mpr ⟨hx, hT⟩⟩
  tfae_have 2 → 3 := fun ⟨h1, h2⟩ ↦ ⟨h1.isCompl, h2.isCompl, x, x,
    (eqProjector_mulRight_ax_iff.mp h1).1, double_param_symm (eqProjector_mulRight_ax_iff.mp h1).1
      (mulRight_one_eq_of_eqProjector h2) (mulRight_one_eq_of_eqProjector h1)⟩
  tfae_have 3 → 1 := fun ⟨hS, hT, a1, y, ha1, hx⟩ ↦
    let ⟨hi, hax, hxa⟩ := mul_left_right_of_pert ha1 (mul_projector_lprin_one hT)
      (projector_lann_one_mul hS) hx
    ⟨hi, span_left_eq_of_mul_eq_mul_projector hS ha1 hax,
      leftAnnihilator_eq_of_mul_eq_projector_mul hT ha1 (by rw [hxa, mul_assoc])⟩
  tfae_finish

/-- Theorem (, `main.tex:990–999`). -/
theorem isInnerInverse_rprin_lprin_tfae (a x : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) :
    List.TFAE
      [IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
          Submodule.span R ({a * x} : Set R) = S',
       EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
          (Ring.elemRightAnnihilator a).toAddSubgroup ∧
          EqProjector (AddMonoidHom.mulRight (a * x)) S'.toAddSubgroup
            (Ring.elemLeftAnnihilator a).toAddSubgroup,
       IsVonNeumannRegularElem a ∧
          ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
            (hS' : IsCompl S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
            (a1 y : R), IsInnerInverse a a1 ∧
            x = projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * a1 *
              projector S'.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS' 1 +
              (1 - a1 * a) * y * (1 - a * a1)] := by
  tfae_have 1 → 2 := fun ⟨hx, hS, hS'⟩ ↦
    ⟨eqProjector_mulLeft_xa_iff.mpr ⟨hx, hS⟩, eqProjector_mulRight_ax_iff.mpr ⟨hx, hS'⟩⟩
  tfae_have 2 → 3 := fun ⟨h1, h2⟩ ↦ ⟨(eqProjector_mulLeft_xa_iff.mp h1).1.isVonNeumannRegularElem,
    h1.isCompl, h2.isCompl, x, x, (eqProjector_mulLeft_xa_iff.mp h1).1,
    double_param_symm (eqProjector_mulLeft_xa_iff.mp h1).1
      (mulLeft_one_eq_of_eqProjector h1) (mulRight_one_eq_of_eqProjector h2)⟩
  tfae_have 3 → 1 := fun ⟨_, hS, hS', a1, y, ha1, hx⟩ ↦
    let ⟨hi, hax, hxa⟩ := mul_left_right_of_pert ha1 (mul_projector_rann_one hS)
      (projector_lann_one_mul hS') hx
    ⟨hi, span_right_eq_of_mul_eq_projector_mul hS ha1 hxa,
      span_left_eq_of_mul_eq_mul_projector hS' ha1 hax⟩
  tfae_finish

/-- Theorem (, `main.tex:1002–1011`). -/
theorem isInnerInverse_rann_lann_tfae (a x : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) :
    List.TFAE
      [IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T ∧
          Ring.elemLeftAnnihilator (x * a) = T',
       EqProjector (AddMonoidHom.mulLeft (a * x))
          (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
          EqProjector (AddMonoidHom.mulRight (x * a))
            (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup,
       ∃ (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
          (hT' : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup)
          (a1 y : R), IsInnerInverse a a1 ∧
          x = projector (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup hT' 1 *
            a1 * projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
              T.toAddSubgroup hT 1 + (1 - a1 * a) * y * (1 - a * a1)] := by
  tfae_have 1 → 2 := fun ⟨hx, hT, hT'⟩ ↦
    ⟨eqProjector_mulLeft_ax_iff.mpr ⟨hx, hT⟩, eqProjector_mulRight_xa_iff.mpr ⟨hx, hT'⟩⟩
  tfae_have 2 → 3 := fun ⟨h1, h2⟩ ↦ ⟨h1.isCompl, h2.isCompl, x, x,
    (eqProjector_mulLeft_ax_iff.mp h1).1, double_param_symm (eqProjector_mulLeft_ax_iff.mp h1).1
      (mulRight_one_eq_of_eqProjector h2) (mulLeft_one_eq_of_eqProjector h1)⟩
  tfae_have 3 → 1 := fun ⟨hT, hT', a1, y, ha1, hx⟩ ↦
    let ⟨hi, hax, hxa⟩ := mul_left_right_of_pert ha1 (mul_projector_lprin_one hT')
      (projector_rprin_one_mul hT) hx
    ⟨hi, rightAnnihilator_eq_of_mul_eq_mul_projector hT ha1 hax,
      leftAnnihilator_eq_of_mul_eq_projector_mul hT' ha1 (by rw [hxa, mul_assoc])⟩
  tfae_finish

/-- Theorem (, `main.tex:1014–1022`). -/
theorem isInnerInverse_rprin_tfae (a x : R) (S : Submodule Rᵐᵒᵖ R) :
    List.TFAE
      [IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S,
       EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
          (Ring.elemRightAnnihilator a).toAddSubgroup,
       IsVonNeumannRegularElem a ∧
          ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
            (a1 y : R), IsInnerInverse a a1 ∧
            x = projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 * a1 +
              (1 - a1 * a) * y * (1 - a * a1)] := by
  tfae_have 1 → 2 := eqProjector_mulLeft_xa_iff.mpr
  tfae_have 2 → 3 := fun h1 ↦ ⟨(eqProjector_mulLeft_xa_iff.mp h1).1.isVonNeumannRegularElem,
    h1.isCompl, x, x, (eqProjector_mulLeft_xa_iff.mp h1).1,
    left_param_symm (eqProjector_mulLeft_xa_iff.mp h1).1 (mulLeft_one_eq_of_eqProjector h1)⟩
  tfae_have 3 → 1 := fun ⟨_, hS, a1, y, ha1, hx⟩ ↦
    let ⟨hi, _, hxa⟩ := mul_left_right_of_pert ha1 (mul_projector_rann_one hS) (one_mul a)
      (by simpa only [mul_one] using hx)
    ⟨hi, span_right_eq_of_mul_eq_projector_mul hS ha1 hxa⟩
  tfae_finish

/-- Theorem (, `main.tex:1023–1031`). -/
theorem isInnerInverse_rann_tfae (a x : R) (T : Submodule Rᵐᵒᵖ R) :
    List.TFAE
      [IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T,
       EqProjector (AddMonoidHom.mulLeft (a * x))
          (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup,
       ∃ (hT : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
          (a1 y : R), IsInnerInverse a a1 ∧ x = a1 *
            projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 +
            (1 - a1 * a) * y * (1 - a * a1)] := by
  tfae_have 1 → 2 := eqProjector_mulLeft_ax_iff.mpr
  tfae_have 2 → 3 := fun h1 ↦ ⟨h1.isCompl, x, x, (eqProjector_mulLeft_ax_iff.mp h1).1,
    right_param_symm (eqProjector_mulLeft_ax_iff.mp h1).1 (mulLeft_one_eq_of_eqProjector h1)⟩
  tfae_have 3 → 1 := fun ⟨hT, a1, y, ha1, hx⟩ ↦
    let ⟨hi, hax, _⟩ := mul_left_right_of_pert ha1 (mul_one a) (projector_rprin_one_mul hT)
      (by simpa only [one_mul] using hx)
    ⟨hi, rightAnnihilator_eq_of_mul_eq_mul_projector hT ha1 hax⟩
  tfae_finish

/-- Theorem (, `main.tex:1034–1042`). -/
theorem isInnerInverse_lprin_tfae (a x : R) (S : Submodule R R) :
    List.TFAE
      [IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S,
       EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
          (Ring.elemLeftAnnihilator a).toAddSubgroup,
       IsVonNeumannRegularElem a ∧
          ∃ (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
            (a1 y : R), IsInnerInverse a a1 ∧
            x = a1 * projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 +
              (1 - a1 * a) * y * (1 - a * a1)] := by
  tfae_have 1 → 2 := eqProjector_mulRight_ax_iff.mpr
  tfae_have 2 → 3 := fun h1 ↦ ⟨(eqProjector_mulRight_ax_iff.mp h1).1.isVonNeumannRegularElem,
    h1.isCompl, x, x, (eqProjector_mulRight_ax_iff.mp h1).1,
    right_param_symm (eqProjector_mulRight_ax_iff.mp h1).1 (mulRight_one_eq_of_eqProjector h1)⟩
  tfae_have 3 → 1 := fun ⟨_, hS, a1, y, ha1, hx⟩ ↦
    let ⟨hi, hax, _⟩ := mul_left_right_of_pert ha1 (mul_one a) (projector_lann_one_mul hS)
      (by simpa only [one_mul] using hx)
    ⟨hi, span_left_eq_of_mul_eq_mul_projector hS ha1 hax⟩
  tfae_finish

/-- Theorem (, `main.tex:1043–1051`). -/
theorem isInnerInverse_lann_tfae (a x : R) (T : Submodule R R) :
    List.TFAE
      [IsInnerInverse a x ∧ Ring.elemLeftAnnihilator (x * a) = T,
       EqProjector (AddMonoidHom.mulRight (x * a))
          (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup,
       ∃ (hT : IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup)
          (a1 y : R), IsInnerInverse a a1 ∧
          x = projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1 * a1 +
            (1 - a1 * a) * y * (1 - a * a1)] := by
  tfae_have 1 → 2 := eqProjector_mulRight_xa_iff.mpr
  tfae_have 2 → 3 := fun h1 ↦ ⟨h1.isCompl, x, x, (eqProjector_mulRight_xa_iff.mp h1).1,
    left_param_symm (eqProjector_mulRight_xa_iff.mp h1).1 (mulRight_one_eq_of_eqProjector h1)⟩
  tfae_have 3 → 1 := fun ⟨hT, a1, y, ha1, hx⟩ ↦
    let ⟨hi, _, hxa⟩ := mul_left_right_of_pert ha1 (mul_projector_lprin_one hT) (one_mul a)
      (by simpa only [mul_one] using hx)
    ⟨hi, leftAnnihilator_eq_of_mul_eq_projector_mul hT ha1 (by rw [hxa, mul_assoc])⟩
  tfae_finish

/-! ### Ideal/annihilator corollaries (in `v1`,
  omitted in `v4`; subsumed by `C 2I 12I ideales p q`) -/

/-- Consequence of  (part 1 of a 4-part corollary in `v1`, omitted in
`v4` and subsumed by Section 6 ). -/
theorem exists_isIdempotentElem_span_right_eq_of_isCompl {S : Submodule Rᵐᵒᵖ R}
    (h : ∃ a : R, IsVonNeumannRegularElem a ∧
      IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup) :
    ∃ p : R, IsIdempotentElem p ∧ Submodule.span Rᵐᵒᵖ ({p} : Set R) = S :=
  let ⟨a, ⟨a1, ha1⟩, hS⟩ := h
  let p := projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1
  let hx := ((isInnerInverse_rprin_tfae a (p * a1) S).out 3 1 rfl rfl).mp
    ⟨⟨a1, ha1⟩, hS, a1, 0, ha1, by simp only [p, zero_mul, mul_zero, add_zero]⟩
  ⟨p * a1 * a, hx.1.isIdempotentElem_mul_left, hx.2⟩

/-- Consequence of  (part 2 of a 4-part corollary in `v1`, omitted in
`v4` and subsumed by Section 6 ). -/
theorem exists_isIdempotentElem_rightAnnihilator_eq_of_isCompl {T : Submodule Rᵐᵒᵖ R}
    (h : ∃ a : R, IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    ∃ q : R, IsIdempotentElem q ∧ Ring.elemRightAnnihilator q = T :=
  let ⟨a, hT⟩ := h
  let ⟨a1, ha1⟩ := isVonNeumannRegularElem_of_isCompl_span_right hT
  let q := projector (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1
  let hx := ((isInnerInverse_rann_tfae a (a1 * q) T).out 3 1 rfl rfl).mp
    ⟨hT, a1, 0, ha1, by simp only [q, zero_mul, mul_zero, add_zero]⟩
  ⟨a * (a1 * q), hx.1.isIdempotentElem_mul_right, hx.2⟩

/-- Consequence of  (part 3 of a 4-part corollary in `v1`, omitted in
`v4` and subsumed by Section 6 ). -/
theorem exists_isIdempotentElem_span_left_eq_of_isCompl {S : Submodule R R}
    (h : ∃ a : R, IsVonNeumannRegularElem a ∧
      IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup) :
    ∃ q : R, IsIdempotentElem q ∧ Submodule.span R ({q} : Set R) = S :=
  let ⟨a, ⟨a1, ha1⟩, hS⟩ := h
  let p := projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1
  let hx := ((isInnerInverse_lprin_tfae a (a1 * p) S).out 3 1 rfl rfl).mp
    ⟨⟨a1, ha1⟩, hS, a1, 0, ha1, by simp only [p, zero_mul, mul_zero, add_zero]⟩
  ⟨a * (a1 * p), hx.1.isIdempotentElem_mul_right, hx.2⟩

/-- Consequence of  (part 4 of a 4-part corollary in `v1`, omitted in
`v4` and subsumed by Section 6 ). -/
theorem exists_isIdempotentElem_leftAnnihilator_eq_of_isCompl {T : Submodule R R}
    (h : ∃ a : R, IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup) :
    ∃ p : R, IsIdempotentElem p ∧ Ring.elemLeftAnnihilator p = T :=
  let ⟨a, hT⟩ := h
  let ⟨a1, ha1⟩ := isVonNeumannRegularElem_of_isCompl_span_left hT
  let q := projector (Submodule.span R ({a} : Set R)).toAddSubgroup T.toAddSubgroup hT 1
  let hx := ((isInnerInverse_lann_tfae a (q * a1) T).out 3 1 rfl rfl).mp
    ⟨hT, a1, 0, ha1, by simp only [q, zero_mul, mul_zero, add_zero]⟩
  ⟨q * a1 * a, hx.1.isIdempotentElem_mul_left, hx.2⟩

/-! ### Remark on replacing `a{1} ≠ ∅` (`main.tex:1052–1055`) and counterexamples -/

/-- Repaired remark (`main.tex:1052–1055`): $\rho_{\mathcal{S},\mathrm{rann}(a)}(1) \in
\mathcal{R} a$ implies `IsVonNeumannRegularElem a`. -/
theorem isVonNeumannRegularElem_of_projector_one_mem_span_left {a : R} {S : Submodule Rᵐᵒᵖ R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup)
    (hmem : projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 ∈
      Submodule.span R ({a} : Set R)) : IsVonNeumannRegularElem a :=
  let ⟨z, hz⟩ := mem_span_singleton_left_iff.mp hmem
  ⟨z, isInnerInverse_iff.mpr (by rw [mul_assoc, hz, mul_projector_rann_one hS])⟩

/-- Repaired remark (`main.tex:1052–1055`): $\rho_{\mathcal{S},\mathrm{lann}(a)}(1) \in
a \mathcal{R}$ implies `IsVonNeumannRegularElem a`. -/
theorem isVonNeumannRegularElem_of_projector_one_mem_span_right {a : R} {S : Submodule R R}
    (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup)
    (hmem : projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 ∈
      Submodule.span Rᵐᵒᵖ ({a} : Set R)) : IsVonNeumannRegularElem a :=
  let ⟨z, hz⟩ := mem_span_singleton_right_iff.mp hmem
  ⟨z, isInnerInverse_iff.mpr (by rw [hz, projector_lann_one_mul hS])⟩

private lemma end_add_apply {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (m : M) :
    (f + g) m = f m + g m := rfl
private lemma end_mul_apply {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (m : M) :
    (f * g) m = f (g m) := rfl
private def shiftE0 : ℕ → ℤ | 0 => 1 | _ + 1 => 0
private def shiftE1 : ℕ → ℤ | 1 => 1 | _ => 0
private def shiftSubring : Subring (AddMonoid.End (ℕ → ℤ)) where
  carrier := {B | ∃ c : ℤ, B shiftE0 = c • shiftE0}
  one_mem' := ⟨1, (one_smul _ _).symm⟩
  zero_mem' := ⟨0, (zero_smul _ _).symm⟩
  add_mem' := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by rw [end_add_apply, hc₁, hc₂, add_smul]⟩
  neg_mem' := fun ⟨c, hc⟩ ↦ ⟨-c, by rw [neg_smul, ← hc]; rfl⟩
  mul_mem' := fun {B₁ _} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
    ⟨c₂ * c₁, by rw [end_mul_apply, hc₂, map_zsmul, hc₁, mul_smul]⟩
private def shiftA : shiftSubring :=
  ⟨{ toFun := fun f n ↦ f (n + 1), map_zero' := rfl, map_add' := fun _ _ ↦ rfl },
    0, by rw [zero_smul]; ext n; rfl⟩
private def shiftP : shiftSubring :=
  ⟨{ toFun := fun f n ↦ match n with | 0 => 0 | m + 1 => f (m + 1)
     map_zero' := by ext n; cases n <;> rfl
     map_add' := fun _ _ ↦ by ext n; cases n <;> rfl },
    0, by rw [zero_smul]; ext n; cases n <;> rfl⟩
private def shiftZ : shiftSubring :=
  ⟨{ toFun := fun f n ↦ match n with | 0 => 0 | 1 => 0 | m + 2 => f (m + 1)
     map_zero' := by ext n; rcases n with _ | _ | n <;> rfl
     map_add' := fun _ _ ↦ by ext n; rcases n with _ | _ | n <;> rfl },
    0, by rw [zero_smul]; ext n; rcases n with _ | _ | m <;> rfl⟩
private lemma shiftA_mul_shiftZ : shiftA * shiftZ = shiftP := by ext f n; cases n <;> rfl
private lemma shiftP_idem : IsIdempotentElem shiftP := by
  rw [IsIdempotentElem]; ext f n; cases n <;> rfl
private lemma shift_rann_eq :
    Ring.elemRightAnnihilator shiftA = Ring.elemRightAnnihilator shiftP := by
  ext B; simp only [Ring.mem_rightAnnihilator_iff, Subtype.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext f n
  · cases n with | zero => rfl | succ m => exact congrArg (fun g : AddMonoid.End _ ↦ g f m) h
  · exact congrArg (fun g : AddMonoid.End _ ↦ g f (n + 1)) h
private lemma shiftA_not_regular : ¬ IsVonNeumannRegularElem shiftA := by
  rintro ⟨X, hX⟩; obtain ⟨c, hc⟩ := X.2
  have h1 : shiftA.1 shiftE1 = shiftE0 := by ext n; cases n <;> rfl
  have heval : (shiftA * X * shiftA).1 shiftE1 = 0 := by
    change shiftA.1 (X.1 (shiftA.1 shiftE1)) = 0
    rw [h1, hc, map_zsmul, show shiftA.1 shiftE0 = 0 from rfl, smul_zero]
  have hcongr := congrArg (fun B : shiftSubring ↦ (B.1 shiftE1) 0) hX.eq
  rw [heval] at hcongr; exact (by decide : (0 : ℤ) ≠ 1) hcongr
private lemma shiftSubring_nontrivial : Nontrivial shiftSubring := ⟨⟨1, 0, fun h ↦
  (by decide : (1 : ℤ) ≠ 0) (congrArg (fun B : shiftSubring ↦ (B.1 shiftE0) 0) h)⟩⟩

/-- Counterexample to `main.tex:1052–1055`: $\rho_{\mathcal{S},\mathrm{rann}(a)}(1) \in
a\mathcal{R}$ can hold in a nontrivial ring even when $a\{1\} = \emptyset$. -/
theorem exists_ring_projector_rann_one_mem_span_right_not_regular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a : R) (S : Submodule Rᵐᵒᵖ R)
      (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup),
      projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 ∈
        Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧ ¬ IsVonNeumannRegularElem a := by
  have hEq : EqProjector (AddMonoidHom.mulLeft shiftP)
      (Submodule.span shiftSubringᵐᵒᵖ ({shiftP} : Set shiftSubring)).toAddSubgroup
      (Ring.elemRightAnnihilator shiftA).toAddSubgroup := by
    rw [shift_rann_eq]; exact (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem shiftP_idem).1
  refine ⟨shiftSubring, inferInstance, shiftSubring_nontrivial, shiftA, _, hEq.isCompl, ?_,
    shiftA_not_regular⟩
  rw [← mulLeft_one_eq_of_eqProjector hEq, ← shiftA_mul_shiftZ]
  exact mul_right_mem_span_singleton_right shiftA shiftZ

/-- Opposite counterexample to `main.tex:1054–1055`: $\rho_{\mathcal{S},\mathrm{lann}(a)}(1) \in
\mathcal{R}a$ does not imply $a\{1\} \neq \emptyset$. -/
theorem exists_ring_projector_lann_one_mem_span_left_not_regular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a : R) (S : Submodule R R)
      (hS : IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup),
      projector S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup hS 1 ∈
        Submodule.span R ({a} : Set R) ∧ ¬ IsVonNeumannRegularElem a := by
  have := shiftSubring_nontrivial; let opA := MulOpposite.op shiftA
  let opP := MulOpposite.op shiftP
  have hlann : Ring.elemLeftAnnihilator opA = Ring.elemLeftAnnihilator opP := by
    ext x; rw [Ring.mem_leftAnnihilator_iff, Ring.mem_leftAnnihilator_iff,
      ← MulOpposite.op_unop x, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      MulOpposite.op_eq_zero_iff, MulOpposite.op_eq_zero_iff]
    exact SetLike.ext_iff.mp shift_rann_eq x.unop
  have hEq : EqProjector (AddMonoidHom.mulRight opP)
      (Submodule.span shiftSubringᵐᵒᵖ ({opP} : Set shiftSubringᵐᵒᵖ)).toAddSubgroup
      (Ring.elemLeftAnnihilator opA).toAddSubgroup := by
    rw [hlann]; exact (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem
      (by rw [IsIdempotentElem, ← MulOpposite.op_mul, shiftP_idem.eq])).2
  refine ⟨shiftSubringᵐᵒᵖ, inferInstance, inferInstance, opA, _, hEq.isCompl, ?_,
    isVonNeumannRegularElem_op_iff.not.mpr shiftA_not_regular⟩
  rw [← mulRight_one_eq_of_eqProjector hEq, ← show MulOpposite.op shiftZ * opA = opP from
    (MulOpposite.op_mul shiftA shiftZ).symm.trans (congrArg MulOpposite.op shiftA_mul_shiftZ)]
  exact mul_left_mem_span_singleton_left (MulOpposite.op shiftZ) opA

private abbrev r2End : Type := AddMonoid.End (ℤ × ℤ)
private lemma r2End_nontrivial : Nontrivial r2End :=
  ⟨⟨1, 0, fun h ↦ (by decide : (1 : ℤ) ≠ 0) (congrArg (fun f : r2End ↦ (f (1, 0)).1) h)⟩⟩
private def r2E11 : r2End :=
  { toFun := fun p ↦ (p.1, 0), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def r2E12 : r2End :=
  { toFun := fun p ↦ (p.2, 0), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private def r2E21 : r2End :=
  { toFun := fun p ↦ (0, p.1), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
private lemma r2E11_apply (p : ℤ × ℤ) : r2E11 p = (p.1, 0) := rfl
private lemma r2E12_apply (p : ℤ × ℤ) : r2E12 p = (p.2, 0) := rfl
private lemma r2E21_apply (p : ℤ × ℤ) : r2E21 p = (0, p.1) := rfl
private lemma r2E11_inner : IsInnerInverse r2E11 r2E11 := by rw [isInnerInverse_iff]; ext <;> rfl

/-- Counterexample showing `(1)` in `T 1I xaR expression` (`main.tex:1018`) does not imply
$\rho_{\mathcal{S},\mathrm{rann}(a)}(1) \in a\mathcal{R}$ (`main.tex:1052–1055`). -/
theorem exists_ring_isInnerInverse_projector_rann_one_not_mem_span_right :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a x : R) (S : Submodule Rᵐᵒᵖ R)
      (hS : IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup),
      IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
        projector S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup hS 1 ∉
          Submodule.span Rᵐᵒᵖ ({a} : Set R) := by
  have hx : IsInnerInverse r2E12 r2E21 := by rw [isInnerInverse_iff]; ext p <;> rfl
  have hEq := eqProjector_mulLeft_xa_iff.mpr ⟨hx, rfl⟩
  refine ⟨r2End, inferInstance, r2End_nontrivial, r2E12, r2E21, _, hEq.isCompl, hx, rfl, ?_⟩
  rw [← mulLeft_one_eq_of_eqProjector hEq, mem_span_singleton_right_iff]; rintro ⟨r, hr⟩
  exact absurd (congrArg (fun f : r2End ↦ (f (0, 1)).2) hr) (by change (0 : ℤ) ≠ 1; decide)

/-! ### Proposition `P 1I sets` (`main.tex:1059–1111`): parametric `{1}`-inverse sets -/

/-- Parametric set $\{a^{(1)} + (1 - a^{(1)} a) y (1 - a a^{(1)}) \mid y \in \mathcal{R}\}$
(`main.tex:1061–1062`). -/
def innerInverseParamSet (a a1 : R) : Set R :=
  {x : R | ∃ y : R, x = a1 + (1 - a1 * a) * y * (1 - a * a1)}
/-- Definitional unfolding of `innerInverseParamSet`. -/
theorem innerInverseParamSet_def (a a1 : R) :
    innerInverseParamSet a a1 = {x : R | ∃ y : R, x = a1 + (1 - a1 * a) * y * (1 - a * a1)} :=
  (rfl)
@[simp, grind =]
theorem mem_innerInverseParamSet_iff {a a1 x : R} :
    x ∈ innerInverseParamSet a a1 ↔ ∃ y : R, x = a1 + (1 - a1 * a) * y * (1 - a * a1) := Iff.rfl

private lemma mem_paramSet_iff_eq {a a1 x : R} (ha1 : IsInnerInverse a a1) :
    x ∈ innerInverseParamSet a a1 ↔ IsInnerInverse a x ∧ a * x = a * a1 ∧ x * a = a1 * a := by
  constructor
  · rintro ⟨y, rfl⟩; have hax := mul_add_pert_eq ha1 a1 y
    exact ⟨isInnerInverse_iff.mpr (by rw [hax, ha1.eq]), hax, add_pert_mul_eq ha1 a1 y⟩
  · rintro ⟨_, hax, hxa⟩; refine ⟨x - a1, ?_⟩
    rw [show (1 - a1 * a) * (x - a1) = x - a1 from by
        rw [sub_mul, one_mul, mul_assoc, mul_sub, hax, sub_self, mul_zero, sub_zero],
      show (x - a1) * (1 - a * a1) = x - a1 from by
        rw [mul_sub, mul_one, ← mul_assoc, sub_mul, hxa, sub_self, zero_mul, sub_zero],
      add_sub_cancel]
private lemma mul_ax_eq_of_rann {a x a1 : R} (hx : IsInnerInverse a x) (ha1 : IsInnerInverse a a1)
    (h : Ring.elemRightAnnihilator (a * x) = Ring.elemRightAnnihilator (a * a1)) :
    a * x = a * a1 :=
  eq_of_eqProjector_mulLeft (eqProjector_mulLeft_ax_iff.mpr ⟨hx, h⟩)
    (eqProjector_mulLeft_ax_iff.mpr ⟨ha1, rfl⟩)
private lemma mul_xa_eq_of_rprin {a x a1 : R} (hx : IsInnerInverse a x)
    (ha1 : IsInnerInverse a a1)
    (h : Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = Submodule.span Rᵐᵒᵖ ({a1 * a} : Set R)) :
    x * a = a1 * a :=
  eq_of_eqProjector_mulLeft (eqProjector_mulLeft_xa_iff.mpr ⟨hx, h⟩)
    (eqProjector_mulLeft_xa_iff.mpr ⟨ha1, rfl⟩)
private lemma mul_ax_eq_of_lprin {a x a1 : R} (hx : IsInnerInverse a x)
    (ha1 : IsInnerInverse a a1)
    (h : Submodule.span R ({a * x} : Set R) = Submodule.span R ({a * a1} : Set R)) :
    a * x = a * a1 :=
  eq_of_eqProjector_mulRight (eqProjector_mulRight_ax_iff.mpr ⟨hx, h⟩)
    (eqProjector_mulRight_ax_iff.mpr ⟨ha1, rfl⟩)
private lemma mul_xa_eq_of_lann {a x a1 : R} (hx : IsInnerInverse a x) (ha1 : IsInnerInverse a a1)
    (h : Ring.elemLeftAnnihilator (x * a) = Ring.elemLeftAnnihilator (a1 * a)) :
    x * a = a1 * a :=
  eq_of_eqProjector_mulRight (eqProjector_mulRight_xa_iff.mpr ⟨hx, h⟩)
    (eqProjector_mulRight_xa_iff.mpr ⟨ha1, rfl⟩)

/-- Proposition `P 1I sets`(1) (`main.tex:1064–1070`). -/
theorem innerInverseParamSet_eq_rprin_rann {a a1 : R} (ha1 : IsInnerInverse a a1)
    {S T : Submodule Rᵐᵒᵖ R} (hS : Submodule.span Rᵐᵒᵖ ({a1 * a} : Set R) = S)
    (hT : Ring.elemRightAnnihilator (a * a1) = T) :
    innerInverseParamSet a a1 =
      {x : R | IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
        Ring.elemRightAnnihilator (a * x) = T} :=
  Set.ext fun _ ↦ (mem_paramSet_iff_eq ha1).trans ⟨fun ⟨hi, hax, hxa⟩ ↦
      ⟨hi, by rw [hxa, hS], by rw [hax, hT]⟩,
    fun ⟨hx, hxS, hxT⟩ ↦ ⟨hx, mul_ax_eq_of_rann hx ha1 (hxT.trans hT.symm),
      mul_xa_eq_of_rprin hx ha1 (hxS.trans hS.symm)⟩⟩

/-- Proposition `P 1I sets`(2) (`main.tex:1071–1077`). -/
theorem innerInverseParamSet_eq_lprin_lann {a a1 : R} (ha1 : IsInnerInverse a a1)
    {S T : Submodule R R} (hS : Submodule.span R ({a * a1} : Set R) = S)
    (hT : Ring.elemLeftAnnihilator (a1 * a) = T) :
    innerInverseParamSet a a1 =
      {x : R | IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S ∧
        Ring.elemLeftAnnihilator (x * a) = T} :=
  Set.ext fun _ ↦ (mem_paramSet_iff_eq ha1).trans ⟨fun ⟨hi, hax, hxa⟩ ↦
      ⟨hi, by rw [hax, hS], by rw [hxa, hT]⟩,
    fun ⟨hx, hxS, hxT⟩ ↦ ⟨hx, mul_ax_eq_of_lprin hx ha1 (hxS.trans hS.symm),
      mul_xa_eq_of_lann hx ha1 (hxT.trans hT.symm)⟩⟩

/-- Proposition `P 1I sets`(3) (`main.tex:1078–1084`). -/
theorem innerInverseParamSet_eq_rprin_lprin {a a1 : R} (ha1 : IsInnerInverse a a1)
    {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    (hS : Submodule.span Rᵐᵒᵖ ({a1 * a} : Set R) = S)
    (hS' : Submodule.span R ({a * a1} : Set R) = S') :
    innerInverseParamSet a a1 =
      {x : R | IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S ∧
        Submodule.span R ({a * x} : Set R) = S'} :=
  Set.ext fun _ ↦ (mem_paramSet_iff_eq ha1).trans ⟨fun ⟨hi, hax, hxa⟩ ↦
      ⟨hi, by rw [hxa, hS], by rw [hax, hS']⟩,
    fun ⟨hx, hxS, hxS'⟩ ↦ ⟨hx, mul_ax_eq_of_lprin hx ha1 (hxS'.trans hS'.symm),
      mul_xa_eq_of_rprin hx ha1 (hxS.trans hS.symm)⟩⟩

/-- Proposition `P 1I sets`(4) (`main.tex:1085–1092`). -/
theorem innerInverseParamSet_eq_rann_lann {a a1 : R} (ha1 : IsInnerInverse a a1)
    {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R}
    (hT : Ring.elemRightAnnihilator (a * a1) = T)
    (hT' : Ring.elemLeftAnnihilator (a1 * a) = T') :
    innerInverseParamSet a a1 =
      {x : R | IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T ∧
        Ring.elemLeftAnnihilator (x * a) = T'} :=
  Set.ext fun _ ↦ (mem_paramSet_iff_eq ha1).trans ⟨fun ⟨hi, hax, hxa⟩ ↦
      ⟨hi, by rw [hax, hT], by rw [hxa, hT']⟩,
    fun ⟨hx, hxT, hxT'⟩ ↦ ⟨hx, mul_ax_eq_of_rann hx ha1 (hxT.trans hT.symm),
      mul_xa_eq_of_lann hx ha1 (hxT'.trans hT'.symm)⟩⟩

/-- Inclusion half of Proposition `P 1I sets`(5) (`main.tex:1093–1096`). -/
theorem innerInverseParamSet_subset_rprin {a a1 : R} (ha1 : IsInnerInverse a a1)
    {S : Submodule Rᵐᵒᵖ R} (hS : Submodule.span Rᵐᵒᵖ ({a1 * a} : Set R) = S) :
    innerInverseParamSet a a1 ⊆
      {x : R | IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S} :=
  fun _ hx ↦ let ⟨hi, _, hxa⟩ := (mem_paramSet_iff_eq ha1).mp hx; ⟨hi, by rw [hxa, hS]⟩

/-- Inclusion half of Proposition `P 1I sets`(6) (`main.tex:1097–1100`). -/
theorem innerInverseParamSet_subset_lprin {a a1 : R} (ha1 : IsInnerInverse a a1)
    {S : Submodule R R} (hS : Submodule.span R ({a * a1} : Set R) = S) :
    innerInverseParamSet a a1 ⊆
      {x : R | IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S} :=
  fun _ hx ↦ let ⟨hi, hax, _⟩ := (mem_paramSet_iff_eq ha1).mp hx; ⟨hi, by rw [hax, hS]⟩

/-- Inclusion half of Proposition `P 1I sets`(7) (`main.tex:1101–1104`). -/
theorem innerInverseParamSet_subset_rann {a a1 : R} (ha1 : IsInnerInverse a a1)
    {T : Submodule Rᵐᵒᵖ R} (hT : Ring.elemRightAnnihilator (a * a1) = T) :
    innerInverseParamSet a a1 ⊆
      {x : R | IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T} :=
  fun _ hx ↦ let ⟨hi, hax, _⟩ := (mem_paramSet_iff_eq ha1).mp hx; ⟨hi, by rw [hax, hT]⟩

/-- Inclusion half of Proposition `P 1I sets`(8) (`main.tex:1105–1109`). -/
theorem innerInverseParamSet_subset_lann {a a1 : R} (ha1 : IsInnerInverse a a1)
    {T' : Submodule R R} (hT' : Ring.elemLeftAnnihilator (a1 * a) = T') :
    innerInverseParamSet a a1 ⊆
      {x : R | IsInnerInverse a x ∧ Ring.elemLeftAnnihilator (x * a) = T'} :=
  fun _ hx ↦ let ⟨hi, _, hxa⟩ := (mem_paramSet_iff_eq ha1).mp hx; ⟨hi, by rw [hxa, hT']⟩

/-- One-sided right parametric set $\{a^{(1)} + y (1 - a a^{(1)}) \mid y \in \mathcal{R}\}$
for the sharp repaired Proposition `P 1I sets`(5), (8). -/
def innerInverseRightParamSet (a a1 : R) : Set R :=
  {x : R | ∃ y : R, x = a1 + y * (1 - a * a1)}
/-- Definitional unfolding of `innerInverseRightParamSet`. -/
theorem innerInverseRightParamSet_def (a a1 : R) :
    innerInverseRightParamSet a a1 = {x : R | ∃ y : R, x = a1 + y * (1 - a * a1)} := (rfl)
@[simp, grind =]
theorem mem_innerInverseRightParamSet_iff {a a1 x : R} :
    x ∈ innerInverseRightParamSet a a1 ↔ ∃ y : R, x = a1 + y * (1 - a * a1) := Iff.rfl

/-- One-sided left parametric set $\{a^{(1)} + (1 - a^{(1)} a) y \mid y \in \mathcal{R}\}$
for the sharp repaired Proposition `P 1I sets`(6), (7). -/
def innerInverseLeftParamSet (a a1 : R) : Set R :=
  {x : R | ∃ y : R, x = a1 + (1 - a1 * a) * y}
/-- Definitional unfolding of `innerInverseLeftParamSet`. -/
theorem innerInverseLeftParamSet_def (a a1 : R) :
    innerInverseLeftParamSet a a1 = {x : R | ∃ y : R, x = a1 + (1 - a1 * a) * y} := (rfl)
@[simp, grind =]
theorem mem_innerInverseLeftParamSet_iff {a a1 x : R} :
    x ∈ innerInverseLeftParamSet a a1 ↔ ∃ y : R, x = a1 + (1 - a1 * a) * y := Iff.rfl

private lemma mem_rightParamSet_iff_eq {a a1 x : R} (ha1 : IsInnerInverse a a1) :
    x ∈ innerInverseRightParamSet a a1 ↔ IsInnerInverse a x ∧ x * a = a1 * a := by
  constructor
  · rintro ⟨y, rfl⟩
    have hxa : (a1 + y * (1 - a * a1)) * a = a1 * a := by
      rw [add_mul, mul_assoc, sub_mul, one_mul, ha1.eq, sub_self, mul_zero, add_zero]
    exact ⟨isInnerInverse_iff.mpr (by rw [mul_assoc, hxa, ← mul_assoc, ha1.eq]), hxa⟩
  · rintro ⟨_, h⟩; refine ⟨x - a1, ?_⟩
    rw [mul_sub, mul_one, ← mul_assoc, sub_mul, h, sub_self, zero_mul, sub_zero, add_sub_cancel]
private lemma mem_leftParamSet_iff_eq {a a1 x : R} (ha1 : IsInnerInverse a a1) :
    x ∈ innerInverseLeftParamSet a a1 ↔ IsInnerInverse a x ∧ a * x = a * a1 := by
  constructor
  · rintro ⟨y, rfl⟩
    have hax : a * (a1 + (1 - a1 * a) * y) = a * a1 := by
      rw [mul_add, ← mul_assoc, mul_sub, mul_one, ← mul_assoc, ha1.eq, sub_self, zero_mul,
        add_zero]
    exact ⟨isInnerInverse_iff.mpr (by rw [hax, ha1.eq]), hax⟩
  · rintro ⟨_, h⟩; refine ⟨x - a1, ?_⟩
    rw [sub_mul, one_mul, mul_assoc, mul_sub, h, sub_self, mul_zero, sub_zero, add_sub_cancel]

/-- Sharp repaired Proposition `P 1I sets`(5). -/
theorem innerInverseRightParamSet_eq_rprin {a a1 : R} (ha1 : IsInnerInverse a a1)
    {S : Submodule Rᵐᵒᵖ R} (hS : Submodule.span Rᵐᵒᵖ ({a1 * a} : Set R) = S) :
    innerInverseRightParamSet a a1 =
      {x : R | IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S} :=
  Set.ext fun _ ↦ (mem_rightParamSet_iff_eq ha1).trans ⟨fun ⟨hi, hxa⟩ ↦ ⟨hi, by rw [hxa, hS]⟩,
    fun ⟨hx, hxS⟩ ↦ ⟨hx, mul_xa_eq_of_rprin hx ha1 (hxS.trans hS.symm)⟩⟩

/-- Sharp repaired Proposition `P 1I sets`(6). -/
theorem innerInverseLeftParamSet_eq_lprin {a a1 : R} (ha1 : IsInnerInverse a a1)
    {S : Submodule R R} (hS : Submodule.span R ({a * a1} : Set R) = S) :
    innerInverseLeftParamSet a a1 =
      {x : R | IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S} :=
  Set.ext fun _ ↦ (mem_leftParamSet_iff_eq ha1).trans ⟨fun ⟨hi, hax⟩ ↦ ⟨hi, by rw [hax, hS]⟩,
    fun ⟨hx, hxS⟩ ↦ ⟨hx, mul_ax_eq_of_lprin hx ha1 (hxS.trans hS.symm)⟩⟩

/-- Sharp repaired Proposition `P 1I sets`(7). -/
theorem innerInverseLeftParamSet_eq_rann {a a1 : R} (ha1 : IsInnerInverse a a1)
    {T : Submodule Rᵐᵒᵖ R} (hT : Ring.elemRightAnnihilator (a * a1) = T) :
    innerInverseLeftParamSet a a1 =
      {x : R | IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T} :=
  Set.ext fun _ ↦ (mem_leftParamSet_iff_eq ha1).trans ⟨fun ⟨hi, hax⟩ ↦ ⟨hi, by rw [hax, hT]⟩,
    fun ⟨hx, hxT⟩ ↦ ⟨hx, mul_ax_eq_of_rann hx ha1 (hxT.trans hT.symm)⟩⟩

/-- Sharp repaired Proposition `P 1I sets`(8). -/
theorem innerInverseRightParamSet_eq_lann {a a1 : R} (ha1 : IsInnerInverse a a1)
    {T' : Submodule R R} (hT' : Ring.elemLeftAnnihilator (a1 * a) = T') :
    innerInverseRightParamSet a a1 =
      {x : R | IsInnerInverse a x ∧ Ring.elemLeftAnnihilator (x * a) = T'} :=
  Set.ext fun _ ↦ (mem_rightParamSet_iff_eq ha1).trans ⟨fun ⟨hi, hxa⟩ ↦ ⟨hi, by rw [hxa, hT']⟩,
    fun ⟨hx, hxT'⟩ ↦ ⟨hx, mul_xa_eq_of_lann hx ha1 (hxT'.trans hT'.symm)⟩⟩

/-- Noncommutative counterexample falsifying equality with `innerInverseParamSet` in Proposition
`P 1I sets`(5) and (8) (`main.tex:1093–1096, 1105–1109`), satisfying all `IsCompl` assumptions. -/
theorem exists_ring_innerInverseParamSet_ne_rprin_and_lann :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a a1 : R)
      (S : Submodule Rᵐᵒᵖ R) (T' : Submodule R R),
      IsInnerInverse a a1 ∧
        IsCompl S.toAddSubgroup (Ring.elemRightAnnihilator a).toAddSubgroup ∧
        IsCompl (Submodule.span R ({a} : Set R)).toAddSubgroup T'.toAddSubgroup ∧
        Submodule.span Rᵐᵒᵖ ({a1 * a} : Set R) = S ∧
        Ring.elemLeftAnnihilator (a1 * a) = T' ∧
        innerInverseParamSet a a1 ≠
          {x : R | IsInnerInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = S} ∧
        innerInverseParamSet a a1 ≠
          {x : R | IsInnerInverse a x ∧ Ring.elemLeftAnnihilator (x * a) = T'} := by
  have hx : IsInnerInverse r2E11 (r2E11 + r2E12) := isInnerInverse_iff.mpr
    (by ext p <;> simp [end_mul_apply, end_add_apply, r2E11_apply, r2E12_apply])
  have hxa : (r2E11 + r2E12) * r2E11 = r2E11 * r2E11 := by
    ext p <;> simp [end_mul_apply, end_add_apply, r2E11_apply, r2E12_apply]
  have hx_not : r2E11 + r2E12 ∉ innerInverseParamSet r2E11 r2E11 := fun hm ↦ absurd
    (congrArg (fun f : r2End ↦ (f (0, 1)).1) ((mem_paramSet_iff_eq r2E11_inner).mp hm).2.1)
    (by change (1 : ℤ) ≠ 0; decide)
  refine ⟨r2End, inferInstance, r2End_nontrivial, r2E11, r2E11, _, _, r2E11_inner,
    (eqProjector_mulLeft_xa_iff.mpr ⟨r2E11_inner, rfl⟩).isCompl,
    (eqProjector_mulRight_xa_iff.mpr ⟨r2E11_inner, rfl⟩).isCompl, rfl, rfl,
    fun heq ↦ hx_not (heq ▸ ⟨hx, by rw [hxa]⟩), fun heq ↦ hx_not (heq ▸ ⟨hx, by rw [hxa]⟩)⟩

/-- Noncommutative counterexample falsifying equality with `innerInverseParamSet` in Proposition
`P 1I sets`(6) and (7) (`main.tex:1097–1104`), satisfying all `IsCompl` assumptions. -/
theorem exists_ring_innerInverseParamSet_ne_lprin_and_rann :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a a1 : R)
      (S : Submodule R R) (T : Submodule Rᵐᵒᵖ R),
      IsInnerInverse a a1 ∧
        IsCompl S.toAddSubgroup (Ring.elemLeftAnnihilator a).toAddSubgroup ∧
        IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup T.toAddSubgroup ∧
        Submodule.span R ({a * a1} : Set R) = S ∧
        Ring.elemRightAnnihilator (a * a1) = T ∧
        innerInverseParamSet a a1 ≠
          {x : R | IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = S} ∧
        innerInverseParamSet a a1 ≠
          {x : R | IsInnerInverse a x ∧ Ring.elemRightAnnihilator (a * x) = T} := by
  have hx : IsInnerInverse r2E11 (r2E11 + r2E21) := isInnerInverse_iff.mpr
    (by ext p <;> simp [end_mul_apply, end_add_apply, r2E11_apply, r2E21_apply])
  have hax : r2E11 * (r2E11 + r2E21) = r2E11 * r2E11 := by
    ext p <;> simp [end_mul_apply, end_add_apply, r2E11_apply, r2E21_apply]
  have hx_not : r2E11 + r2E21 ∉ innerInverseParamSet r2E11 r2E11 := fun hm ↦ absurd
    (congrArg (fun f : r2End ↦ (f (1, 0)).2) ((mem_paramSet_iff_eq r2E11_inner).mp hm).2.2)
    (by change (1 : ℤ) ≠ 0; decide)
  refine ⟨r2End, inferInstance, r2End_nontrivial, r2E11, r2E11, _, _, r2E11_inner,
    (eqProjector_mulRight_ax_iff.mpr ⟨r2E11_inner, rfl⟩).isCompl,
    (eqProjector_mulLeft_ax_iff.mpr ⟨r2E11_inner, rfl⟩).isCompl, rfl, rfl,
    fun heq ↦ hx_not (heq ▸ ⟨hx, by rw [hax]⟩), fun heq ↦ hx_not (heq ▸ ⟨hx, by rw [hax]⟩)⟩

end InnerPrescribedIdealsSection

end Papers.arxiv_2304_06149
