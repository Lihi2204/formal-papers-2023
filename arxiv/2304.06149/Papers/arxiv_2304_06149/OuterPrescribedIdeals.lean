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
# Outer (`{2}`-)Inverses with Prescribed Principal and Annihilator Ideals and Mitsch Order

This module formalizes Section 5 of Morillas (*Generalized inverses, ideals, and projectors in
rings*, `arXiv:2304.06149v4`, `main.tex:1131–1485`):

- **Ideal image and preimage maps**: `leftMulRightIdeal` ($\varphi_a(\mathcal{S})$),
  `rightMulLeftIdeal` (${}_a\varphi(\mathcal{S})$), `preimageMulLeftRightIdeal`
  ($\varphi_a^{-1}(\mathcal{T})$), and `preimageMulRightLeftIdeal`
  (${}_a\varphi^{-1}(\mathcal{T})$).
- **Prescribed `{2}`-inverses, uniqueness, projectors, and chosen witnesses**:
  `IsOuterRprinRannInverse`, `IsOuterLprinLannInverse`, `IsOuterRprinLprinInverse`,
  `IsOuterRannLannInverse`, with `Has*`, chosen `noncomputable def` witnesses, uniqueness,
  and projector identities.
- **Existence theorems**: `hasOuterRprinRannInverse_tfae`, `hasOuterLprinLannInverse_tfae`,
  `hasOuterRprinLprinInverse_tfae`, and `isOuterRannLannInverse_tfae`.
- **Mitsch partial order**: `MitschLE`, `mitschLE_refl`, `mitschLE_antisymm`, `mitschLE_trans`,
  `IsMaxMitsch`, `IsMinMitsch`, the eight `outerLower*`/`outerUpper*` sets, `L 2I M`, and
  the four Mitsch extremal `List.TFAE` characterizations.

## Main declarations

- `leftMulRightIdeal`, `rightMulLeftIdeal`, `preimageMulLeftRightIdeal`,
  `preimageMulRightLeftIdeal`.
- `IsOuterRprinRannInverse`, `HasOuterRprinRannInverse`, `outerRprinRannInverse`,
  `IsOuterLprinLannInverse`, `HasOuterLprinLannInverse`, `outerLprinLannInverse`,
  `IsOuterRprinLprinInverse`, `HasOuterRprinLprinInverse`, `outerRprinLprinInverse`,
  `IsOuterRannLannInverse`, `HasOuterRannLannInverse`, `outerRannLannInverse`.
- `hasOuterRprinRannInverse_tfae`, `hasOuterLprinLannInverse_tfae`,
  `hasOuterRprinLprinInverse_tfae`, `isOuterRannLannInverse_tfae`.
- `MitschLE`, `IsMaxMitsch`, `IsMinMitsch`, `outerLowerRprinLprin`, `outerUpperRprinLprin`,
  `outerLowerRprinRann`, `outerUpperRprinRann`, `outerLowerLprinLann`, `outerUpperLprinLann`,
  `outerLowerRannLann`, `outerUpperRannLann`.
- `mitschLE_of_mem_outerLowerRprinLprin`, `mitschLE_of_mem_outerLowerRprinRann`,
  `mitschLE_of_mem_outerLowerLprinLann`, `mitschLE_of_mem_outerLowerRannLann`,
  `isOuterRprinLprinInverse_tfae_mitsch`, `isOuterRprinRannInverse_tfae_mitsch`,
  `isOuterLprinLannInverse_tfae_mitsch`, `isOuterRannLannInverse_tfae_mitsch`.

## Source correspondence

- `main.tex` (`arXiv:2304.06149v4`, Section 5,
  `main.tex:1131–1485`):
  -  (`1141–1149`): `IsOuterRprinRannInverse.eqProjector_mulLeft`,
    `IsOuterRprinRannInverse.unique`.
  -  (`1167–1176`): `IsOuterLprinLannInverse.eqProjector_mulRight`,
    `IsOuterLprinLannInverse.unique`.
  -  (`1186–1200`): `hasOuterRprinRannInverse_tfae`.
  -  (`1251–1264`): `hasOuterLprinLannInverse_tfae`.
  -  (`1267–1285`): `hasOuterRprinLprinInverse_tfae`,
    `IsOuterRprinLprinInverse.unique`,
    `HasOuterRprinLprinInverse.outerRprinLprinInverse_eq_rprinRann`,
    `HasOuterRprinLprinInverse.outerRprinLprinInverse_eq_lprinLann`.
  -  (`1340–1358`): `isOuterRannLannInverse_tfae`,
    `IsOuterRannLannInverse.unique`.
  - Mitsch partial order (`main.tex:1388–1433`): `MitschLE`, `mitschLE_refl`, `mitschLE_antisymm`,
    `mitschLE_trans`, `IsMaxMitsch`, `IsMinMitsch`, `outerLower*`, `outerUpper*`.
  -  (`1435–1445`): `mitschLE_of_mem_outerLowerRprinLprin`,
    `mitschLE_of_mem_outerLowerRprinRann`, `mitschLE_of_mem_outerLowerLprinLann`,
    `mitschLE_of_mem_outerLowerRannLann`.
  - Unlabelled Mitsch `Theorem` (`main.tex:1459–1469`):
    `isOuterRprinLprinInverse_tfae_mitsch`, `isOuterRprinRannInverse_tfae_mitsch`,
    `isOuterLprinLannInverse_tfae_mitsch`, `isOuterRannLannInverse_tfae_mitsch`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_06149

/-! ### Ideal image and preimage helpers -/

section IdealMulHelpers

variable {R : Type*} [Semiring R]

/-- Image $\varphi_a(\mathcal{S}) = a \mathcal{S}$ of a right ideal under left multiplication. -/
def leftMulRightIdeal (a : R) (S : Submodule Rᵐᵒᵖ R) : Submodule Rᵐᵒᵖ R where
  carrier := {r : R | ∃ s ∈ S, a * s = r}
  zero_mem' := ⟨0, S.zero_mem, mul_zero a⟩
  add_mem' := by rintro _ _ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩; exact ⟨_, S.add_mem h₁ h₂, mul_add ..⟩
  smul_mem' := by
    rintro c _ ⟨s, h, rfl⟩
    exact ⟨s * c.unop, S.smul_mem c h, by rw [MulOpposite.smul_eq_mul_unop, mul_assoc]⟩

theorem leftMulRightIdeal_def (a : R) (S : Submodule Rᵐᵒᵖ R) :
    leftMulRightIdeal a S =
      { carrier := {r : R | ∃ s ∈ S, a * s = r}
        zero_mem' := ⟨0, S.zero_mem, mul_zero a⟩
        add_mem' := by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, S.add_mem a b, mul_add ..⟩
        smul_mem' := by rintro c _ ⟨s, h, rfl⟩; exact ⟨s * c.unop, S.smul_mem c h,
          by rw [MulOpposite.smul_eq_mul_unop, mul_assoc]⟩ } := (rfl)

@[simp, grind =]
theorem mem_leftMulRightIdeal_iff {a : R} {S : Submodule Rᵐᵒᵖ R} {r : R} :
    r ∈ leftMulRightIdeal a S ↔ ∃ s ∈ S, a * s = r := Iff.rfl

lemma mul_mem_leftMulRightIdeal {a : R} {S : Submodule Rᵐᵒᵖ R} {s : R} (hs : s ∈ S) :
    a * s ∈ leftMulRightIdeal a S := mem_leftMulRightIdeal_iff.mpr ⟨s, hs, rfl⟩

@[simp]
theorem leftMulRightIdeal_span_singleton (a x : R) :
    leftMulRightIdeal a (Submodule.span Rᵐᵒᵖ ({x} : Set R)) =
      Submodule.span Rᵐᵒᵖ ({a * x} : Set R) := by
  ext r; rw [mem_leftMulRightIdeal_iff, mem_span_singleton_right_iff]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun ⟨t, h⟩ ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := mem_span_singleton_right_iff.mp hs; exact ⟨t, by rw [← h, mul_assoc]⟩
  · exact ⟨x * t, mem_span_singleton_right_iff.mpr ⟨t, rfl⟩, by rw [← mul_assoc, h]⟩

/-- Image ${}_a\varphi(\mathcal{S}) = \mathcal{S} a$ of a left ideal under right
multiplication. -/
def rightMulLeftIdeal (S : Submodule R R) (a : R) : Submodule R R where
  carrier := {r : R | ∃ s ∈ S, s * a = r}
  zero_mem' := ⟨0, S.zero_mem, zero_mul a⟩
  add_mem' := by rintro _ _ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩; exact ⟨_, S.add_mem h₁ h₂, add_mul ..⟩
  smul_mem' := by
    rintro c _ ⟨s, h, rfl⟩; exact ⟨c * s, S.smul_mem c h, by rw [smul_eq_mul, mul_assoc]⟩

theorem rightMulLeftIdeal_def (S : Submodule R R) (a : R) :
    rightMulLeftIdeal S a =
      { carrier := {r : R | ∃ s ∈ S, s * a = r}
        zero_mem' := ⟨0, S.zero_mem, zero_mul a⟩
        add_mem' := by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact ⟨_, S.add_mem a b, add_mul ..⟩
        smul_mem' := by rintro c _ ⟨s, h, rfl⟩; exact ⟨c * s, S.smul_mem c h,
          by rw [smul_eq_mul, mul_assoc]⟩ } := (rfl)

@[simp, grind =]
theorem mem_rightMulLeftIdeal_iff {S : Submodule R R} {a r : R} :
    r ∈ rightMulLeftIdeal S a ↔ ∃ s ∈ S, s * a = r := Iff.rfl

lemma mul_mem_rightMulLeftIdeal {S : Submodule R R} {a s : R} (hs : s ∈ S) :
    s * a ∈ rightMulLeftIdeal S a := mem_rightMulLeftIdeal_iff.mpr ⟨s, hs, rfl⟩

@[simp]
theorem rightMulLeftIdeal_span_singleton (x a : R) :
    rightMulLeftIdeal (Submodule.span R ({x} : Set R)) a =
      Submodule.span R ({x * a} : Set R) := by
  ext r; rw [mem_rightMulLeftIdeal_iff, mem_span_singleton_left_iff]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun ⟨t, h⟩ ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := mem_span_singleton_left_iff.mp hs; exact ⟨t, by rw [← h, ← mul_assoc]⟩
  · exact ⟨t * x, mem_span_singleton_left_iff.mpr ⟨t, rfl⟩, by rw [mul_assoc, h]⟩

/-- Preimage $\varphi_a^{-1}(\mathcal{T}) = \{r \in R \mid a r \in \mathcal{T}\}$. -/
def preimageMulLeftRightIdeal (a : R) (T : Submodule Rᵐᵒᵖ R) : Submodule Rᵐᵒᵖ R where
  carrier := {r : R | a * r ∈ T}
  zero_mem' := show a * 0 ∈ T by rw [mul_zero]; exact T.zero_mem
  add_mem' := fun h₁ h₂ ↦ show a * (_ + _) ∈ T by rw [mul_add]; exact T.add_mem h₁ h₂
  smul_mem' := fun c r hr ↦ show a * (c • r) ∈ T by
    rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc]
    simpa only [MulOpposite.smul_eq_mul_unop] using T.smul_mem c hr

theorem preimageMulLeftRightIdeal_def (a : R) (T : Submodule Rᵐᵒᵖ R) :
    preimageMulLeftRightIdeal a T =
      { carrier := {r : R | a * r ∈ T}
        zero_mem' := show a * 0 ∈ T by rw [mul_zero]; exact T.zero_mem
        add_mem' := fun h₁ h₂ ↦ show a * (_ + _) ∈ T by rw [mul_add]; exact T.add_mem h₁ h₂
        smul_mem' := fun c r hr ↦ show a * (c • r) ∈ T by
          rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc]
          simpa only [MulOpposite.smul_eq_mul_unop] using T.smul_mem c hr } := (rfl)

@[simp, grind =]
theorem mem_preimageMulLeftRightIdeal_iff {a : R} {T : Submodule Rᵐᵒᵖ R} {r : R} :
    r ∈ preimageMulLeftRightIdeal a T ↔ a * r ∈ T := Iff.rfl

@[simp]
theorem preimageMulLeftRightIdeal_elemRightAnnihilator (a x : R) :
    preimageMulLeftRightIdeal a (Ring.elemRightAnnihilator x) =
      Ring.elemRightAnnihilator (x * a) := by
  ext r; simp [mem_preimageMulLeftRightIdeal_iff, Ring.mem_rightAnnihilator_iff, mul_assoc]

/-- Preimage ${}_a\varphi^{-1}(\mathcal{T}) = \{r \in R \mid r a \in \mathcal{T}\}$. -/
def preimageMulRightLeftIdeal (a : R) (T : Submodule R R) : Submodule R R where
  carrier := {r : R | r * a ∈ T}
  zero_mem' := show 0 * a ∈ T by rw [zero_mul]; exact T.zero_mem
  add_mem' := fun h₁ h₂ ↦ show (_ + _) * a ∈ T by rw [add_mul]; exact T.add_mem h₁ h₂
  smul_mem' := fun c r hr ↦ show (c • r) * a ∈ T by
    rw [smul_eq_mul, mul_assoc]; simpa only [smul_eq_mul] using T.smul_mem c hr

theorem preimageMulRightLeftIdeal_def (a : R) (T : Submodule R R) :
    preimageMulRightLeftIdeal a T =
      { carrier := {r : R | r * a ∈ T}
        zero_mem' := show 0 * a ∈ T by rw [zero_mul]; exact T.zero_mem
        add_mem' := fun h₁ h₂ ↦ show (_ + _) * a ∈ T by rw [add_mul]; exact T.add_mem h₁ h₂
        smul_mem' := fun c r hr ↦ show (c • r) * a ∈ T by
          rw [smul_eq_mul, mul_assoc]; simpa only [smul_eq_mul] using T.smul_mem c hr } := (rfl)

@[simp, grind =]
theorem mem_preimageMulRightLeftIdeal_iff {a : R} {T : Submodule R R} {r : R} :
    r ∈ preimageMulRightLeftIdeal a T ↔ r * a ∈ T := Iff.rfl

@[simp]
theorem preimageMulRightLeftIdeal_elemLeftAnnihilator (a x : R) :
    preimageMulRightLeftIdeal a (Ring.elemLeftAnnihilator x) =
      Ring.elemLeftAnnihilator (a * x) := by
  ext r; simp [mem_preimageMulRightLeftIdeal_iff, Ring.mem_leftAnnihilator_iff, mul_assoc]

end IdealMulHelpers

section IdealMulAddSubgroup

variable {R : Type*} [Ring R]

@[simp]
theorem leftMulRightIdeal_toAddSubgroup (a : R) (S : Submodule Rᵐᵒᵖ R) :
    (leftMulRightIdeal a S).toAddSubgroup = S.toAddSubgroup.map (AddMonoidHom.mulLeft a) := by
  ext r; simp [mem_leftMulRightIdeal_iff, AddSubgroup.mem_map]

@[simp]
theorem rightMulLeftIdeal_toAddSubgroup (S : Submodule R R) (a : R) :
    (rightMulLeftIdeal S a).toAddSubgroup = S.toAddSubgroup.map (AddMonoidHom.mulRight a) := by
  ext r; simp [mem_rightMulLeftIdeal_iff, AddSubgroup.mem_map]

@[simp]
theorem preimageMulLeftRightIdeal_toAddSubgroup (a : R) (T : Submodule Rᵐᵒᵖ R) :
    (preimageMulLeftRightIdeal a T).toAddSubgroup =
      T.toAddSubgroup.comap (AddMonoidHom.mulLeft a) := by
  ext r; simp [mem_preimageMulLeftRightIdeal_iff, AddSubgroup.mem_comap]

@[simp]
theorem preimageMulRightLeftIdeal_toAddSubgroup (a : R) (T : Submodule R R) :
    (preimageMulRightLeftIdeal a T).toAddSubgroup =
      T.toAddSubgroup.comap (AddMonoidHom.mulRight a) := by
  ext r; simp [mem_preimageMulRightLeftIdeal_iff, AddSubgroup.mem_comap]

end IdealMulAddSubgroup

/-! ### Private projector helpers for outer inverses (`T 2I projectors`) -/

section PrivateOuterProjectors

variable {R : Type*} [Ring R]

private lemma eqProjector_mulLeft_ax_of_isOuterInverse {a x : R} (hx : IsOuterInverse a x) :
    EqProjector (AddMonoidHom.mulLeft (a * x))
      (Submodule.span Rᵐᵒᵖ ({a * x} : Set R)).toAddSubgroup
      (Ring.elemRightAnnihilator x).toAddSubgroup := by
  have hid : IsIdempotentElem (a * x) := by
    rw [IsIdempotentElem, mul_assoc a x (a * x), ← mul_assoc x a x, hx.eq]
  simpa only [hx.ideal_annihilator_eqs.1] using
    (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hid).1

private lemma eqProjector_mulLeft_xa_of_isOuterInverse {a x : R} (hx : IsOuterInverse a x) :
    EqProjector (AddMonoidHom.mulLeft (x * a))
      (Submodule.span Rᵐᵒᵖ ({x} : Set R)).toAddSubgroup
      (Ring.elemRightAnnihilator (x * a)).toAddSubgroup := by
  have hid : IsIdempotentElem (x * a) := by
    rw [IsIdempotentElem, ← mul_assoc (x * a) x a, hx.eq]
  simpa only [hx.ideal_annihilator_eqs.2.1] using
    (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hid).1

private lemma eqProjector_mulRight_ax_of_isOuterInverse {a x : R} (hx : IsOuterInverse a x) :
    EqProjector (AddMonoidHom.mulRight (a * x))
      (Submodule.span R ({x} : Set R)).toAddSubgroup
      (Ring.elemLeftAnnihilator (a * x)).toAddSubgroup := by
  have hid : IsIdempotentElem (a * x) := by
    rw [IsIdempotentElem, mul_assoc a x (a * x), ← mul_assoc x a x, hx.eq]
  simpa only [hx.ideal_annihilator_eqs.2.2.1] using
    (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hid).2

private lemma eqProjector_mulRight_xa_of_isOuterInverse {a x : R} (hx : IsOuterInverse a x) :
    EqProjector (AddMonoidHom.mulRight (x * a))
      (Submodule.span R ({x * a} : Set R)).toAddSubgroup
      (Ring.elemLeftAnnihilator x).toAddSubgroup := by
  have hid : IsIdempotentElem (x * a) := by
    rw [IsIdempotentElem, ← mul_assoc (x * a) x a, hx.eq]
  simpa only [hx.ideal_annihilator_eqs.2.2.2] using
    (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hid).2

private lemma rightAnnihilator_eq_of_toAddSubgroup_eq {x : R} {T : Submodule Rᵐᵒᵖ R}
    (h : (Ring.elemRightAnnihilator x).toAddSubgroup = T.toAddSubgroup) :
    Ring.elemRightAnnihilator x = T := by
  ext r; simpa only [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp h r

private lemma leftAnnihilator_eq_of_toAddSubgroup_eq {x : R} {T : Submodule R R}
    (h : (Ring.elemLeftAnnihilator x).toAddSubgroup = T.toAddSubgroup) :
    Ring.elemLeftAnnihilator x = T := by
  ext r; simpa only [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp h r

end PrivateOuterProjectors

/-! ### Prescribed `{2}`-inverses: predicates, uniqueness, projectors, chosen witnesses -/

section PrescribedOuterPredicates

variable {R : Type*} [Ring R]

/-- Prescribed `{2}`-inverse with `x * R = S` and `rann(x) = T`. -/
def IsOuterRprinRannInverse (a : R) (S T : Submodule Rᵐᵒᵖ R) (x : R) : Prop :=
  IsOuterInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x} : Set R) = S ∧ Ring.elemRightAnnihilator x = T

theorem isOuterRprinRannInverse_def (a : R) (S T : Submodule Rᵐᵒᵖ R) (x : R) :
    IsOuterRprinRannInverse a S T x =
      (IsOuterInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x} : Set R) = S ∧
        Ring.elemRightAnnihilator x = T) := (rfl)

@[simp, grind =]
theorem isOuterRprinRannInverse_iff {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R} :
    IsOuterRprinRannInverse a S T x ↔
      x * a * x = x ∧ Submodule.span Rᵐᵒᵖ ({x} : Set R) = S ∧
        Ring.elemRightAnnihilator x = T := by
  rw [isOuterRprinRannInverse_def, isOuterInverse_iff]

lemma IsOuterRprinRannInverse.isOuterInverse {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R}
    (h : IsOuterRprinRannInverse a S T x) : IsOuterInverse a x := h.1
lemma IsOuterRprinRannInverse.mul_self {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R}
    (h : IsOuterRprinRannInverse a S T x) : x * a * x = x := h.1.eq
lemma IsOuterRprinRannInverse.span_right_eq {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R}
    (h : IsOuterRprinRannInverse a S T x) : Submodule.span Rᵐᵒᵖ ({x} : Set R) = S := h.2.1
lemma IsOuterRprinRannInverse.rightAnnihilator_eq {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R}
    (h : IsOuterRprinRannInverse a S T x) : Ring.elemRightAnnihilator x = T := h.2.2
lemma IsOuterRprinRannInverse.mem_left {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R}
    (h : IsOuterRprinRannInverse a S T x) : x ∈ S := by
  rw [← h.span_right_eq]; exact Submodule.subset_span rfl

/-- Existence of $a^{(2)}_{\mathrm{rprin}=\mathcal{S},\mathrm{rann}=\mathcal{T}}$. -/
def HasOuterRprinRannInverse (a : R) (S T : Submodule Rᵐᵒᵖ R) : Prop :=
  ∃ x : R, IsOuterRprinRannInverse a S T x

theorem hasOuterRprinRannInverse_def (a : R) (S T : Submodule Rᵐᵒᵖ R) :
    HasOuterRprinRannInverse a S T = ∃ x : R, IsOuterRprinRannInverse a S T x := (rfl)

@[grind =]
theorem hasOuterRprinRannInverse_iff {a : R} {S T : Submodule Rᵐᵒᵖ R} :
    HasOuterRprinRannInverse a S T ↔ ∃ x : R, IsOuterRprinRannInverse a S T x := Iff.rfl

lemma IsOuterRprinRannInverse.hasOuterRprinRannInverse {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R}
    (h : IsOuterRprinRannInverse a S T x) : HasOuterRprinRannInverse a S T := ⟨x, h⟩

/-- Chosen $a^{(2)}_{\mathrm{rprin}=\mathcal{S},\mathrm{rann}=\mathcal{T}}$, defaulting to $0$. -/
noncomputable def outerRprinRannInverse (a : R) (S T : Submodule Rᵐᵒᵖ R) : R := by
  classical exact if h : HasOuterRprinRannInverse a S T then
    Classical.choose (hasOuterRprinRannInverse_iff.mp h) else 0

theorem outerRprinRannInverse_def (a : R) (S T : Submodule Rᵐᵒᵖ R) :
    outerRprinRannInverse a S T =
      (by classical exact if h : HasOuterRprinRannInverse a S T then
        Classical.choose (hasOuterRprinRannInverse_iff.mp h) else 0) := (rfl)

theorem HasOuterRprinRannInverse.outerRprinRannInverse_spec {a : R} {S T : Submodule Rᵐᵒᵖ R}
    (h : HasOuterRprinRannInverse a S T) :
    IsOuterRprinRannInverse a S T (outerRprinRannInverse a S T) := by
  rw [outerRprinRannInverse_def]; split_ifs
  exact Classical.choose_spec (hasOuterRprinRannInverse_iff.mp h)

theorem outerRprinRannInverse_eq_zero_of_not {a : R} {S T : Submodule Rᵐᵒᵖ R}
    (h : ¬ HasOuterRprinRannInverse a S T) : outerRprinRannInverse a S T = 0 := by
  rw [outerRprinRannInverse_def]; split_ifs; rfl

/-- Section 5 (`T 2I xR x0 unique`): projector characterization for `IsOuterRprinRannInverse`. -/
theorem IsOuterRprinRannInverse.eqProjector_mulLeft {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R}
    (h : IsOuterRprinRannInverse a S T x) :
    EqProjector (AddMonoidHom.mulLeft (a * x)) (leftMulRightIdeal a S).toAddSubgroup
        T.toAddSubgroup ∧
      EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
        (preimageMulLeftRightIdeal a T).toAddSubgroup := by
  refine ⟨?_, ?_⟩
  · have hp := eqProjector_mulLeft_ax_of_isOuterInverse h.isOuterInverse
    rwa [← leftMulRightIdeal_span_singleton, h.span_right_eq, h.rightAnnihilator_eq] at hp
  · have hp := eqProjector_mulLeft_xa_of_isOuterInverse h.isOuterInverse
    rwa [h.span_right_eq, ← preimageMulLeftRightIdeal_elemRightAnnihilator,
      h.rightAnnihilator_eq] at hp

/-- Section 5 (`T 2I xR x0 unique`): uniqueness of `IsOuterRprinRannInverse`. -/
theorem IsOuterRprinRannInverse.unique {a : R} {S T : Submodule Rᵐᵒᵖ R} {x₁ x₂ : R}
    (h₁ : IsOuterRprinRannInverse a S T x₁) (h₂ : IsOuterRprinRannInverse a S T x₂) :
    x₁ = x₂ := by
  have hx₂xa := h₂.eqProjector_mulLeft.2; have hx₁ax := h₁.eqProjector_mulLeft.1
  have h1 : x₂ * a * x₁ = x₁ := by
    simpa only [AddMonoidHom.coe_mulLeft, ← mul_assoc] using
      hx₂xa.apply_of_mem_left ((Submodule.mem_toAddSubgroup S).mpr h₁.mem_left)
  have h2 : x₂ * (a * x₁) = x₂ := by
    have hax : a * x₁ =
        projector (leftMulRightIdeal a S).toAddSubgroup T.toAddSubgroup hx₁ax.isCompl 1 := by
      simpa only [AddMonoidHom.coe_mulLeft, mul_one] using
        DFunLike.congr_fun (hx₁ax.eq hx₁ax.isCompl) 1
    rw [hax]
    refine (rightIdeal_projector_one_mul_eq_iff hx₁ax.isCompl x₂).2.mpr ?_
    rw [← h₂.rightAnnihilator_eq]
  rw [← h1, mul_assoc, h2]

theorem IsOuterRprinRannInverse.eq_outerRprinRannInverse {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R}
    (h : IsOuterRprinRannInverse a S T x) : x = outerRprinRannInverse a S T :=
  h.unique h.hasOuterRprinRannInverse.outerRprinRannInverse_spec

theorem HasOuterRprinRannInverse.existsUnique {a : R} {S T : Submodule Rᵐᵒᵖ R}
    (h : HasOuterRprinRannInverse a S T) : ∃! x : R, IsOuterRprinRannInverse a S T x :=
  ⟨outerRprinRannInverse a S T, h.outerRprinRannInverse_spec,
    fun _ hy ↦ hy.eq_outerRprinRannInverse⟩

/-- Prescribed `{2}`-inverse with `R * x = S` and `lann(x) = T`. -/
def IsOuterLprinLannInverse (a : R) (S T : Submodule R R) (x : R) : Prop :=
  IsOuterInverse a x ∧ Submodule.span R ({x} : Set R) = S ∧ Ring.elemLeftAnnihilator x = T

theorem isOuterLprinLannInverse_def (a : R) (S T : Submodule R R) (x : R) :
    IsOuterLprinLannInverse a S T x =
      (IsOuterInverse a x ∧ Submodule.span R ({x} : Set R) = S ∧
        Ring.elemLeftAnnihilator x = T) := (rfl)

@[simp, grind =]
theorem isOuterLprinLannInverse_iff {a : R} {S T : Submodule R R} {x : R} :
    IsOuterLprinLannInverse a S T x ↔
      x * a * x = x ∧ Submodule.span R ({x} : Set R) = S ∧
        Ring.elemLeftAnnihilator x = T := by
  rw [isOuterLprinLannInverse_def, isOuterInverse_iff]

lemma IsOuterLprinLannInverse.isOuterInverse {a : R} {S T : Submodule R R} {x : R}
    (h : IsOuterLprinLannInverse a S T x) : IsOuterInverse a x := h.1
lemma IsOuterLprinLannInverse.mul_self {a : R} {S T : Submodule R R} {x : R}
    (h : IsOuterLprinLannInverse a S T x) : x * a * x = x := h.1.eq
lemma IsOuterLprinLannInverse.span_left_eq {a : R} {S T : Submodule R R} {x : R}
    (h : IsOuterLprinLannInverse a S T x) : Submodule.span R ({x} : Set R) = S := h.2.1
lemma IsOuterLprinLannInverse.leftAnnihilator_eq {a : R} {S T : Submodule R R} {x : R}
    (h : IsOuterLprinLannInverse a S T x) : Ring.elemLeftAnnihilator x = T := h.2.2
lemma IsOuterLprinLannInverse.mem_left {a : R} {S T : Submodule R R} {x : R}
    (h : IsOuterLprinLannInverse a S T x) : x ∈ S := by
  rw [← h.span_left_eq]; exact Submodule.subset_span rfl

/-- Existence of $a^{(2)}_{\mathrm{lprin}=\mathcal{S},\mathrm{lann}=\mathcal{T}}$. -/
def HasOuterLprinLannInverse (a : R) (S T : Submodule R R) : Prop :=
  ∃ x : R, IsOuterLprinLannInverse a S T x

theorem hasOuterLprinLannInverse_def (a : R) (S T : Submodule R R) :
    HasOuterLprinLannInverse a S T = ∃ x : R, IsOuterLprinLannInverse a S T x := (rfl)

@[grind =]
theorem hasOuterLprinLannInverse_iff {a : R} {S T : Submodule R R} :
    HasOuterLprinLannInverse a S T ↔ ∃ x : R, IsOuterLprinLannInverse a S T x := Iff.rfl

lemma IsOuterLprinLannInverse.hasOuterLprinLannInverse {a : R} {S T : Submodule R R} {x : R}
    (h : IsOuterLprinLannInverse a S T x) : HasOuterLprinLannInverse a S T := ⟨x, h⟩

/-- Chosen $a^{(2)}_{\mathrm{lprin}=\mathcal{S},\mathrm{lann}=\mathcal{T}}$, defaulting to $0$. -/
noncomputable def outerLprinLannInverse (a : R) (S T : Submodule R R) : R := by
  classical exact if h : HasOuterLprinLannInverse a S T then
    Classical.choose (hasOuterLprinLannInverse_iff.mp h) else 0

theorem outerLprinLannInverse_def (a : R) (S T : Submodule R R) :
    outerLprinLannInverse a S T =
      (by classical exact if h : HasOuterLprinLannInverse a S T then
        Classical.choose (hasOuterLprinLannInverse_iff.mp h) else 0) := (rfl)

theorem HasOuterLprinLannInverse.outerLprinLannInverse_spec {a : R} {S T : Submodule R R}
    (h : HasOuterLprinLannInverse a S T) :
    IsOuterLprinLannInverse a S T (outerLprinLannInverse a S T) := by
  rw [outerLprinLannInverse_def]; split_ifs
  exact Classical.choose_spec (hasOuterLprinLannInverse_iff.mp h)

theorem outerLprinLannInverse_eq_zero_of_not {a : R} {S T : Submodule R R}
    (h : ¬ HasOuterLprinLannInverse a S T) : outerLprinLannInverse a S T = 0 := by
  rw [outerLprinLannInverse_def]; split_ifs; rfl

/-- Section 5 (`T 2I Rx 0x unique`): projector characterization for `IsOuterLprinLannInverse`. -/
theorem IsOuterLprinLannInverse.eqProjector_mulRight {a : R} {S T : Submodule R R} {x : R}
    (h : IsOuterLprinLannInverse a S T x) :
    EqProjector (AddMonoidHom.mulRight (x * a)) (rightMulLeftIdeal S a).toAddSubgroup
        T.toAddSubgroup ∧
      EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
        (preimageMulRightLeftIdeal a T).toAddSubgroup := by
  refine ⟨?_, ?_⟩
  · have hp := eqProjector_mulRight_xa_of_isOuterInverse h.isOuterInverse
    rwa [← rightMulLeftIdeal_span_singleton, h.span_left_eq, h.leftAnnihilator_eq] at hp
  · have hp := eqProjector_mulRight_ax_of_isOuterInverse h.isOuterInverse
    rwa [h.span_left_eq, ← preimageMulRightLeftIdeal_elemLeftAnnihilator,
      h.leftAnnihilator_eq] at hp

/-- Section 5 (`T 2I Rx 0x unique`): uniqueness of `IsOuterLprinLannInverse`. -/
theorem IsOuterLprinLannInverse.unique {a : R} {S T : Submodule R R} {x₁ x₂ : R}
    (h₁ : IsOuterLprinLannInverse a S T x₁) (h₂ : IsOuterLprinLannInverse a S T x₂) :
    x₁ = x₂ := by
  have hx₂ax := h₂.eqProjector_mulRight.2; have hx₁xa := h₁.eqProjector_mulRight.1
  have h1 : x₁ * (a * x₂) = x₁ := by
    simpa only [AddMonoidHom.mulRight_apply] using
      hx₂ax.apply_of_mem_left ((Submodule.mem_toAddSubgroup S).mpr h₁.mem_left)
  have h2 : x₁ * a * x₂ = x₂ := by
    have hxa : x₁ * a =
        projector (rightMulLeftIdeal S a).toAddSubgroup T.toAddSubgroup hx₁xa.isCompl 1 := by
      simpa only [AddMonoidHom.mulRight_apply, one_mul] using
        DFunLike.congr_fun (hx₁xa.eq hx₁xa.isCompl) 1
    rw [hxa]
    refine (leftIdeal_mul_projector_one_eq_iff hx₁xa.isCompl x₂).2.mpr ?_
    rw [← h₂.leftAnnihilator_eq]
  rw [← h1, ← mul_assoc, h2]

theorem IsOuterLprinLannInverse.eq_outerLprinLannInverse {a : R} {S T : Submodule R R} {x : R}
    (h : IsOuterLprinLannInverse a S T x) : x = outerLprinLannInverse a S T :=
  h.unique h.hasOuterLprinLannInverse.outerLprinLannInverse_spec

theorem HasOuterLprinLannInverse.existsUnique {a : R} {S T : Submodule R R}
    (h : HasOuterLprinLannInverse a S T) : ∃! x : R, IsOuterLprinLannInverse a S T x :=
  ⟨outerLprinLannInverse a S T, h.outerLprinLannInverse_spec,
    fun _ hy ↦ hy.eq_outerLprinLannInverse⟩

/-- Prescribed `{2}`-inverse with `x * R = S` and `R * x = S'`. -/
def IsOuterRprinLprinInverse (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) (x : R) : Prop :=
  IsOuterInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x} : Set R) = S ∧ Submodule.span R ({x} : Set R) = S'

theorem isOuterRprinLprinInverse_def (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) (x : R) :
    IsOuterRprinLprinInverse a S S' x =
      (IsOuterInverse a x ∧ Submodule.span Rᵐᵒᵖ ({x} : Set R) = S ∧
        Submodule.span R ({x} : Set R) = S') := (rfl)

@[simp, grind =]
theorem isOuterRprinLprinInverse_iff {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    {x : R} :
    IsOuterRprinLprinInverse a S S' x ↔
      x * a * x = x ∧ Submodule.span Rᵐᵒᵖ ({x} : Set R) = S ∧
        Submodule.span R ({x} : Set R) = S' := by
  rw [isOuterRprinLprinInverse_def, isOuterInverse_iff]

lemma IsOuterRprinLprinInverse.isOuterInverse {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} {x : R} (h : IsOuterRprinLprinInverse a S S' x) :
    IsOuterInverse a x := h.1
lemma IsOuterRprinLprinInverse.mul_self {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    {x : R} (h : IsOuterRprinLprinInverse a S S' x) : x * a * x = x := h.1.eq
lemma IsOuterRprinLprinInverse.span_right_eq {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    {x : R} (h : IsOuterRprinLprinInverse a S S' x) :
    Submodule.span Rᵐᵒᵖ ({x} : Set R) = S := h.2.1
lemma IsOuterRprinLprinInverse.span_left_eq {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    {x : R} (h : IsOuterRprinLprinInverse a S S' x) :
    Submodule.span R ({x} : Set R) = S' := h.2.2
lemma IsOuterRprinLprinInverse.mem_right {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    {x : R} (h : IsOuterRprinLprinInverse a S S' x) : x ∈ S := by
  rw [← h.span_right_eq]; exact Submodule.subset_span rfl
lemma IsOuterRprinLprinInverse.mem_left {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    {x : R} (h : IsOuterRprinLprinInverse a S S' x) : x ∈ S' := by
  rw [← h.span_left_eq]; exact Submodule.subset_span rfl

theorem IsOuterRprinLprinInverse.isOuterRprinRannInverse {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} {x : R} (h : IsOuterRprinLprinInverse a S S' x) :
    IsOuterRprinRannInverse a S (Ring.rightAnnihilator (S' : Set R)) x := by
  refine ⟨h.isOuterInverse, h.span_right_eq, ?_⟩
  rw [← h.span_left_eq, rightAnnihilator_span_singleton_left]

theorem IsOuterRprinLprinInverse.isOuterLprinLannInverse {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} {x : R} (h : IsOuterRprinLprinInverse a S S' x) :
    IsOuterLprinLannInverse a S' (Ring.leftAnnihilator (S : Set R)) x := by
  refine ⟨h.isOuterInverse, h.span_left_eq, ?_⟩
  rw [← h.span_right_eq, leftAnnihilator_span_singleton_right]

/-- Existence of $a^{(2)}_{\mathrm{rprin}=\mathcal{S},\mathrm{lprin}=\mathcal{S}'}$. -/
def HasOuterRprinLprinInverse (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) : Prop :=
  ∃ x : R, IsOuterRprinLprinInverse a S S' x

theorem hasOuterRprinLprinInverse_def (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) :
    HasOuterRprinLprinInverse a S S' = ∃ x : R, IsOuterRprinLprinInverse a S S' x := (rfl)

@[grind =]
theorem hasOuterRprinLprinInverse_iff {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R} :
    HasOuterRprinLprinInverse a S S' ↔ ∃ x : R, IsOuterRprinLprinInverse a S S' x := Iff.rfl

lemma IsOuterRprinLprinInverse.hasOuterRprinLprinInverse {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} {x : R} (h : IsOuterRprinLprinInverse a S S' x) :
    HasOuterRprinLprinInverse a S S' := ⟨x, h⟩

/-- Chosen $a^{(2)}_{\mathrm{rprin}=\mathcal{S},\mathrm{lprin}=\mathcal{S}'}$, defaulting
to $0$. -/
noncomputable def outerRprinLprinInverse (a : R) (S : Submodule Rᵐᵒᵖ R)
    (S' : Submodule R R) : R := by
  classical exact if h : HasOuterRprinLprinInverse a S S' then
    Classical.choose (hasOuterRprinLprinInverse_iff.mp h) else 0

theorem outerRprinLprinInverse_def (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) :
    outerRprinLprinInverse a S S' =
      (by classical exact if h : HasOuterRprinLprinInverse a S S' then
        Classical.choose (hasOuterRprinLprinInverse_iff.mp h) else 0) := (rfl)

theorem HasOuterRprinLprinInverse.outerRprinLprinInverse_spec {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} (h : HasOuterRprinLprinInverse a S S') :
    IsOuterRprinLprinInverse a S S' (outerRprinLprinInverse a S S') := by
  rw [outerRprinLprinInverse_def]; split_ifs
  exact Classical.choose_spec (hasOuterRprinLprinInverse_iff.mp h)

theorem outerRprinLprinInverse_eq_zero_of_not {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} (h : ¬ HasOuterRprinLprinInverse a S S') :
    outerRprinLprinInverse a S S' = 0 := by
  rw [outerRprinLprinInverse_def]; split_ifs; rfl

theorem IsOuterRprinLprinInverse.unique {a : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R}
    {x₁ x₂ : R} (h₁ : IsOuterRprinLprinInverse a S S' x₁)
    (h₂ : IsOuterRprinLprinInverse a S S' x₂) : x₁ = x₂ :=
  h₁.isOuterRprinRannInverse.unique h₂.isOuterRprinRannInverse

theorem IsOuterRprinLprinInverse.eq_outerRprinLprinInverse {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} {x : R} (h : IsOuterRprinLprinInverse a S S' x) :
    x = outerRprinLprinInverse a S S' :=
  h.unique h.hasOuterRprinLprinInverse.outerRprinLprinInverse_spec

theorem HasOuterRprinLprinInverse.existsUnique {a : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} (h : HasOuterRprinLprinInverse a S S') :
    ∃! x : R, IsOuterRprinLprinInverse a S S' x :=
  ⟨outerRprinLprinInverse a S S', h.outerRprinLprinInverse_spec,
    fun _ hy ↦ hy.eq_outerRprinLprinInverse⟩

theorem HasOuterRprinLprinInverse.outerRprinLprinInverse_eq_rprinRann {a : R}
    {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R} (h : HasOuterRprinLprinInverse a S S') :
    outerRprinLprinInverse a S S' =
      outerRprinRannInverse a S (Ring.rightAnnihilator (S' : Set R)) :=
  h.outerRprinLprinInverse_spec.isOuterRprinRannInverse.eq_outerRprinRannInverse

theorem HasOuterRprinLprinInverse.outerRprinLprinInverse_eq_lprinLann {a : R}
    {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R} (h : HasOuterRprinLprinInverse a S S') :
    outerRprinLprinInverse a S S' =
      outerLprinLannInverse a S' (Ring.leftAnnihilator (S : Set R)) :=
  h.outerRprinLprinInverse_spec.isOuterLprinLannInverse.eq_outerLprinLannInverse

/-- Prescribed `{2}`-inverse with `rann(x) = T` and `lann(x) = T'`. -/
def IsOuterRannLannInverse (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) (x : R) : Prop :=
  IsOuterInverse a x ∧ Ring.elemRightAnnihilator x = T ∧ Ring.elemLeftAnnihilator x = T'

theorem isOuterRannLannInverse_def (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) (x : R) :
    IsOuterRannLannInverse a T T' x =
      (IsOuterInverse a x ∧ Ring.elemRightAnnihilator x = T ∧
        Ring.elemLeftAnnihilator x = T') := (rfl)

@[simp, grind =]
theorem isOuterRannLannInverse_iff {a : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R} {x : R} :
    IsOuterRannLannInverse a T T' x ↔
      x * a * x = x ∧ Ring.elemRightAnnihilator x = T ∧ Ring.elemLeftAnnihilator x = T' := by
  rw [isOuterRannLannInverse_def, isOuterInverse_iff]

lemma IsOuterRannLannInverse.isOuterInverse {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} {x : R} (h : IsOuterRannLannInverse a T T' x) :
    IsOuterInverse a x := h.1
lemma IsOuterRannLannInverse.mul_self {a : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R}
    {x : R} (h : IsOuterRannLannInverse a T T' x) : x * a * x = x := h.1.eq
lemma IsOuterRannLannInverse.rightAnnihilator_eq {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} {x : R} (h : IsOuterRannLannInverse a T T' x) :
    Ring.elemRightAnnihilator x = T := h.2.1
lemma IsOuterRannLannInverse.leftAnnihilator_eq {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} {x : R} (h : IsOuterRannLannInverse a T T' x) :
    Ring.elemLeftAnnihilator x = T' := h.2.2

/-- Existence of $a^{(2)}_{\mathrm{lann}=\mathcal{T}',\mathrm{rann}=\mathcal{T}}$. -/
def HasOuterRannLannInverse (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) : Prop :=
  ∃ x : R, IsOuterRannLannInverse a T T' x

theorem hasOuterRannLannInverse_def (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) :
    HasOuterRannLannInverse a T T' = ∃ x : R, IsOuterRannLannInverse a T T' x := (rfl)

@[grind =]
theorem hasOuterRannLannInverse_iff {a : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R} :
    HasOuterRannLannInverse a T T' ↔ ∃ x : R, IsOuterRannLannInverse a T T' x := Iff.rfl

lemma IsOuterRannLannInverse.hasOuterRannLannInverse {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} {x : R} (h : IsOuterRannLannInverse a T T' x) :
    HasOuterRannLannInverse a T T' := ⟨x, h⟩

/-- Chosen $a^{(2)}_{\mathrm{lann}=\mathcal{T}',\mathrm{rann}=\mathcal{T}}$, defaulting
to $0$. -/
noncomputable def outerRannLannInverse (a : R) (T : Submodule Rᵐᵒᵖ R)
    (T' : Submodule R R) : R := by
  classical exact if h : HasOuterRannLannInverse a T T' then
    Classical.choose (hasOuterRannLannInverse_iff.mp h) else 0

theorem outerRannLannInverse_def (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) :
    outerRannLannInverse a T T' =
      (by classical exact if h : HasOuterRannLannInverse a T T' then
        Classical.choose (hasOuterRannLannInverse_iff.mp h) else 0) := (rfl)

theorem HasOuterRannLannInverse.outerRannLannInverse_spec {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} (h : HasOuterRannLannInverse a T T') :
    IsOuterRannLannInverse a T T' (outerRannLannInverse a T T') := by
  rw [outerRannLannInverse_def]; split_ifs
  exact Classical.choose_spec (hasOuterRannLannInverse_iff.mp h)

theorem outerRannLannInverse_eq_zero_of_not {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} (h : ¬ HasOuterRannLannInverse a T T') :
    outerRannLannInverse a T T' = 0 := by
  rw [outerRannLannInverse_def]; split_ifs; rfl

/-- Section 5 (`T 2I 0x x0 existencia`, uniqueness): uniqueness of `IsOuterRannLannInverse`. -/
theorem IsOuterRannLannInverse.unique {a : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R}
    {x₁ x₂ : R} (h₁ : IsOuterRannLannInverse a T T' x₁)
    (h₂ : IsOuterRannLannInverse a T T' x₂) : x₁ = x₂ := by
  have hx₁_reg : IsVonNeumannRegularElem x₁ := ⟨a, isInnerInverse_iff.mpr h₁.mul_self⟩
  have hx₂_reg : IsVonNeumannRegularElem x₂ := ⟨a, isInnerInverse_iff.mpr h₂.mul_self⟩
  have hspan : Submodule.span Rᵐᵒᵖ ({x₁} : Set R) = Submodule.span Rᵐᵒᵖ ({x₂} : Set R) :=
    (hx₁_reg.span_right_eq_iff_leftAnnihilator_eq hx₂_reg).mpr
      (h₁.leftAnnihilator_eq.trans h₂.leftAnnihilator_eq.symm)
  exact IsOuterRprinRannInverse.unique ⟨h₁.isOuterInverse, rfl, h₁.rightAnnihilator_eq⟩
    ⟨h₂.isOuterInverse, hspan.symm, h₂.rightAnnihilator_eq⟩

theorem IsOuterRannLannInverse.eq_outerRannLannInverse {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} {x : R} (h : IsOuterRannLannInverse a T T' x) :
    x = outerRannLannInverse a T T' :=
  h.unique h.hasOuterRannLannInverse.outerRannLannInverse_spec

theorem HasOuterRannLannInverse.existsUnique {a : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} (h : HasOuterRannLannInverse a T T') :
    ∃! x : R, IsOuterRannLannInverse a T T' x :=
  ⟨outerRannLannInverse a T T', h.outerRannLannInverse_spec,
    fun _ hy ↦ hy.eq_outerRannLannInverse⟩

lemma IsOuterRprinRannInverse.eqProjector_mulLeft_ax {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R}
    (h : IsOuterRprinRannInverse a S T x) :
    EqProjector (AddMonoidHom.mulLeft (a * x)) (leftMulRightIdeal a S).toAddSubgroup
      T.toAddSubgroup := h.eqProjector_mulLeft.1

lemma IsOuterRprinRannInverse.eqProjector_mulLeft_xa {a : R} {S T : Submodule Rᵐᵒᵖ R} {x : R}
    (h : IsOuterRprinRannInverse a S T x) :
    EqProjector (AddMonoidHom.mulLeft (x * a)) S.toAddSubgroup
      (preimageMulLeftRightIdeal a T).toAddSubgroup := h.eqProjector_mulLeft.2

lemma IsOuterLprinLannInverse.eqProjector_mulRight_xa {a : R} {S T : Submodule R R} {x : R}
    (h : IsOuterLprinLannInverse a S T x) :
    EqProjector (AddMonoidHom.mulRight (x * a)) (rightMulLeftIdeal S a).toAddSubgroup
      T.toAddSubgroup := h.eqProjector_mulRight.1

lemma IsOuterLprinLannInverse.eqProjector_mulRight_ax {a : R} {S T : Submodule R R} {x : R}
    (h : IsOuterLprinLannInverse a S T x) :
    EqProjector (AddMonoidHom.mulRight (a * x)) S.toAddSubgroup
      (preimageMulRightLeftIdeal a T).toAddSubgroup := h.eqProjector_mulRight.2

end PrescribedOuterPredicates

/-! ### Existence theorems for prescribed `{2}`-inverses -/

section ExistenceTheorems

variable {R : Type*} [Ring R]

private lemma eq_zero_of_inf_right_bot {r : R} {A B : Submodule Rᵐᵒᵖ R}
    (h : A ⊓ B = ⊥) (hA : r ∈ A) (hB : r ∈ B) : r = 0 :=
  (Submodule.mem_bot _).mp (by rw [← h]; exact ⟨hA, hB⟩)

private lemma eq_zero_of_inf_left_bot {r : R} {A B : Submodule R R}
    (h : A ⊓ B = ⊥) (hA : r ∈ A) (hB : r ∈ B) : r = 0 :=
  (Submodule.mem_bot _).mp (by rw [← h]; exact ⟨hA, hB⟩)

/-- Section 5 (`T 2I xR x0 existencia`): existence of `outerRprinRannInverse`. -/
theorem hasOuterRprinRannInverse_tfae (a : R) (S T : Submodule Rᵐᵒᵖ R) :
    List.TFAE
      [HasOuterRprinRannInverse a S T,
       ∃ x ∈ S, EqProjector (AddMonoidHom.mulLeft (a * x)) (leftMulRightIdeal a S).toAddSubgroup
           T.toAddSubgroup ∧ Ring.elemRightAnnihilator a ⊓ S = ⊥,
       IsCompl (leftMulRightIdeal a S) T ∧ Ring.elemRightAnnihilator a ⊓ S = ⊥,
       ∃ x ∈ S, (∀ s ∈ S, x * a * s = s) ∧ 1 - a * x ∈ T ∧ ∀ t ∈ T, x * t = 0] := by
  tfae_have 1 → 2 := by
    rintro ⟨x, hx⟩
    refine ⟨x, hx.mem_left, hx.eqProjector_mulLeft_ax, eq_bot_iff.mpr fun s ⟨hsann, hsS⟩ ↦ ?_⟩
    have hxa : x * a * s = s := by
      simpa only [AddMonoidHom.coe_mulLeft] using
        hx.eqProjector_mulLeft_xa.apply_of_mem_left ((Submodule.mem_toAddSubgroup S).mpr hsS)
    exact (Submodule.mem_bot _).mpr
      (by rw [← hxa, mul_assoc, Ring.mem_rightAnnihilator_iff.mp hsann, mul_zero])
  tfae_have 2 → 3 := fun ⟨_, _, hp, hdisj⟩ ↦
    ⟨isCompl_rightIdeal_toAddSubgroup_iff.mpr hp.isCompl, hdisj⟩
  tfae_have 3 → 2 := by
    rintro ⟨hcompl, hdisj⟩
    have hcompl' := isCompl_rightIdeal_toAddSubgroup_iff.mp hcompl
    obtain ⟨x, hxS, hax⟩ := mem_leftMulRightIdeal_iff.mp (projector_apply_mem hcompl' 1)
    exact ⟨x, hxS, eqProjector_iff.mpr ⟨hcompl', mulLeft_eq_projector_of_rightIdeal hcompl' hax⟩,
      hdisj⟩
  tfae_have 2 → 1 := by
    rintro ⟨x, hxS, hp, hdisj⟩
    obtain ⟨hid, _, hrann⟩ := eqProjector_mulLeft_iff.mp hp
    have hx_out : IsOuterInverse a x := by
      rw [isOuterInverse_iff, ← sub_eq_zero]
      have hid' : a * (x * (a * x)) = a * x := by simpa only [mul_assoc] using hid.eq
      have hxax : x * a * x ∈ S := by
        rw [mul_assoc]
        simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
          S.smul_mem (MulOpposite.op (a * x)) hxS
      refine eq_zero_of_inf_right_bot hdisj ?_ (S.sub_mem hxax hxS)
      rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_assoc x a x, hid', sub_self]
    have hrann_x : Ring.elemRightAnnihilator x = T :=
      (hx_out.ideal_annihilator_eqs.1).symm.trans (rightAnnihilator_eq_of_toAddSubgroup_eq hrann)
    refine ⟨x, hx_out, le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS))
      fun s hs ↦ ?_, hrann_x⟩
    have hp_xa : EqProjector (AddMonoidHom.mulLeft (x * a))
        (Submodule.span Rᵐᵒᵖ ({x} : Set R)).toAddSubgroup
        (preimageMulLeftRightIdeal a T).toAddSubgroup := by
      have hp' := eqProjector_mulLeft_xa_of_isOuterInverse hx_out
      rwa [← preimageMulLeftRightIdeal_elemRightAnnihilator, hrann_x] at hp'
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp (codisjoint_iff_le_sup.mp
      (isCompl_rightIdeal_toAddSubgroup_iff.mpr hp_xa.isCompl).codisjoint
      (Submodule.mem_top : s ∈ (⊤ : Submodule Rᵐᵒᵖ R)))
    have huS : u ∈ S := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS)) hu
    have haus0 : a * (u - (u + y)) = 0 := by
      rw [← AddSubgroup.mem_bot, ← disjoint_iff.mp hp.isCompl.disjoint]
      refine ⟨mul_mem_leftMulRightIdeal (S.sub_mem huS hs), ?_⟩
      rw [show a * (u - (u + y)) = -(a * y) by rw [sub_add_cancel_left, mul_neg]]
      exact T.neg_mem (mem_preimageMulLeftRightIdeal_iff.mp hy)
    have hy0 : y = 0 := by
      simpa only [sub_add_cancel_left, neg_eq_zero] using eq_zero_of_inf_right_bot hdisj
        (Ring.mem_rightAnnihilator_iff.mpr haus0) (S.sub_mem huS hs)
    rw [hy0, add_zero]; exact hu
  tfae_have 1 → 4 := by
    rintro ⟨x, hx⟩
    refine ⟨x, hx.mem_left, fun s hs ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · simpa only [AddMonoidHom.coe_mulLeft] using
        hx.eqProjector_mulLeft_xa.apply_of_mem_left ((Submodule.mem_toAddSubgroup S).mpr hs)
    · rw [← hx.rightAnnihilator_eq, ← hx.isOuterInverse.ideal_annihilator_eqs.1,
        Ring.mem_rightAnnihilator_iff, mul_sub, mul_one]
      have hax : a * x * (a * x) = a * x := by
        rw [mul_assoc a x (a * x), ← mul_assoc x a x, hx.mul_self]
      rw [hax, sub_self]
    · exact Ring.mem_rightAnnihilator_iff.mp (hx.rightAnnihilator_eq ▸ ht)
  tfae_have 4 → 1 := by
    rintro ⟨x, hxS, hS, h1ax, hT⟩
    refine ⟨x, isOuterInverse_iff.mpr (hS x hxS), le_antisymm
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS)) fun s hs ↦
        mem_span_singleton_right_iff.mpr ⟨a * s, by rw [← mul_assoc, hS s hs]⟩,
      le_antisymm (fun r hr ↦ ?_) (fun t ht ↦ Ring.mem_rightAnnihilator_iff.mpr (hT t ht))⟩
    rw [show r = (1 - a * x) * r + a * (x * r) by rw [sub_mul, one_mul, mul_assoc, sub_add_cancel],
      Ring.mem_rightAnnihilator_iff.mp hr, mul_zero, add_zero]
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      T.smul_mem (MulOpposite.op r) h1ax
  tfae_finish

/-- Section 5 (`T 2I Rx 0x existencia`): existence of `outerLprinLannInverse`. -/
theorem hasOuterLprinLannInverse_tfae (a : R) (S T : Submodule R R) :
    List.TFAE
      [HasOuterLprinLannInverse a S T,
       ∃ x ∈ S, EqProjector (AddMonoidHom.mulRight (x * a)) (rightMulLeftIdeal S a).toAddSubgroup
           T.toAddSubgroup ∧ Ring.elemLeftAnnihilator a ⊓ S = ⊥,
       IsCompl (rightMulLeftIdeal S a) T ∧ Ring.elemLeftAnnihilator a ⊓ S = ⊥,
       ∃ x ∈ S, (∀ s ∈ S, s * a * x = s) ∧ 1 - x * a ∈ T ∧ ∀ t ∈ T, t * x = 0] := by
  tfae_have 1 → 2 := by
    rintro ⟨x, hx⟩
    refine ⟨x, hx.mem_left, hx.eqProjector_mulRight_xa, eq_bot_iff.mpr fun s ⟨hsann, hsS⟩ ↦ ?_⟩
    have hax : s * (a * x) = s := by
      simpa only [AddMonoidHom.mulRight_apply] using
        hx.eqProjector_mulRight_ax.apply_of_mem_left ((Submodule.mem_toAddSubgroup S).mpr hsS)
    exact (Submodule.mem_bot _).mpr
      (by rw [← hax, ← mul_assoc, Ring.mem_leftAnnihilator_iff.mp hsann, zero_mul])
  tfae_have 2 → 3 := fun ⟨_, _, hp, hdisj⟩ ↦
    ⟨isCompl_leftIdeal_toAddSubgroup_iff.mpr hp.isCompl, hdisj⟩
  tfae_have 3 → 2 := by
    rintro ⟨hcompl, hdisj⟩
    have hcompl' := isCompl_leftIdeal_toAddSubgroup_iff.mp hcompl
    obtain ⟨x, hxS, hxa⟩ := mem_rightMulLeftIdeal_iff.mp (projector_apply_mem hcompl' 1)
    exact ⟨x, hxS, eqProjector_iff.mpr ⟨hcompl', mulRight_eq_projector_of_leftIdeal hcompl' hxa⟩,
      hdisj⟩
  tfae_have 2 → 1 := by
    rintro ⟨x, hxS, hp, hdisj⟩
    obtain ⟨hid, _, hlann⟩ := eqProjector_mulRight_iff.mp hp
    have hx_out : IsOuterInverse a x := by
      rw [isOuterInverse_iff, ← sub_eq_zero]
      refine eq_zero_of_inf_left_bot hdisj ?_ ?_
      · rw [Ring.mem_leftAnnihilator_iff, sub_mul, mul_assoc (x * a) x a, hid.eq, sub_self]
      · exact S.sub_mem (by simpa only [smul_eq_mul] using S.smul_mem (x * a) hxS) hxS
    have hlann_x : Ring.elemLeftAnnihilator x = T :=
      (hx_out.ideal_annihilator_eqs.2.2.2).symm.trans
        (leftAnnihilator_eq_of_toAddSubgroup_eq hlann)
    refine ⟨x, hx_out, le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS))
      fun s hs ↦ ?_, hlann_x⟩
    have hp_ax : EqProjector (AddMonoidHom.mulRight (a * x))
        (Submodule.span R ({x} : Set R)).toAddSubgroup
        (preimageMulRightLeftIdeal a T).toAddSubgroup := by
      have hp' := eqProjector_mulRight_ax_of_isOuterInverse hx_out
      rwa [← preimageMulRightLeftIdeal_elemLeftAnnihilator, hlann_x] at hp'
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp (codisjoint_iff_le_sup.mp
      (isCompl_leftIdeal_toAddSubgroup_iff.mpr hp_ax.isCompl).codisjoint
      (Submodule.mem_top : s ∈ (⊤ : Submodule R R)))
    have huS : u ∈ S := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS)) hu
    have husa0 : (u - (u + y)) * a = 0 := by
      rw [← AddSubgroup.mem_bot, ← disjoint_iff.mp hp.isCompl.disjoint]
      refine ⟨mul_mem_rightMulLeftIdeal (S.sub_mem huS hs), ?_⟩
      rw [show (u - (u + y)) * a = -(y * a) by rw [sub_add_cancel_left, neg_mul]]
      exact T.neg_mem (mem_preimageMulRightLeftIdeal_iff.mp hy)
    have hy0 : y = 0 := by
      simpa only [sub_add_cancel_left, neg_eq_zero] using
        eq_zero_of_inf_left_bot hdisj (Ring.mem_leftAnnihilator_iff.mpr husa0) (S.sub_mem huS hs)
    rw [hy0, add_zero]; exact hu
  tfae_have 1 → 4 := by
    rintro ⟨x, hx⟩
    refine ⟨x, hx.mem_left, fun s hs ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · simpa only [AddMonoidHom.mulRight_apply, mul_assoc] using
        hx.eqProjector_mulRight_ax.apply_of_mem_left ((Submodule.mem_toAddSubgroup S).mpr hs)
    · rw [← hx.leftAnnihilator_eq, ← hx.isOuterInverse.ideal_annihilator_eqs.2.2.2,
        Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, ← mul_assoc (x * a) x a, hx.mul_self,
        sub_self]
    · exact Ring.mem_leftAnnihilator_iff.mp (hx.leftAnnihilator_eq ▸ ht)
  tfae_have 4 → 1 := by
    rintro ⟨x, hxS, hS, h1xa, hT⟩
    refine ⟨x, isOuterInverse_iff.mpr (hS x hxS), le_antisymm
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS)) fun s hs ↦
        mem_span_singleton_left_iff.mpr ⟨s * a, hS s hs⟩,
      le_antisymm (fun r hr ↦ ?_) (fun t ht ↦ Ring.mem_leftAnnihilator_iff.mpr (hT t ht))⟩
    rw [show r = r * (1 - x * a) + (r * x) * a by rw [mul_sub, mul_one, mul_assoc, sub_add_cancel],
      Ring.mem_leftAnnihilator_iff.mp hr, zero_mul, add_zero]
    simpa only [smul_eq_mul] using T.smul_mem r h1xa
  tfae_finish

/-- Section 5 (`T 2I xR Rx existencia`): existence of `outerRprinLprinInverse`. -/
theorem hasOuterRprinLprinInverse_tfae (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) :
    List.TFAE
      [HasOuterRprinLprinInverse a S S',
       IsCompl (leftMulRightIdeal a S) (Ring.rightAnnihilator (S' : Set R)) ∧
         IsCompl (rightMulLeftIdeal S' a) (Ring.leftAnnihilator (S : Set R)),
       ∃ x ∈ (S : Set R) ∩ S', (∀ s ∈ S, x * a * s = s) ∧ ∀ s' ∈ S', s' * a * x = s',
       ∃ x ∈ (S : Set R) ∩ S',
         EqProjector (AddMonoidHom.mulLeft (a * x)) (leftMulRightIdeal a S).toAddSubgroup
             (Ring.rightAnnihilator (S' : Set R)).toAddSubgroup ∧
           EqProjector (AddMonoidHom.mulRight (x * a)) (rightMulLeftIdeal S' a).toAddSubgroup
             (Ring.leftAnnihilator (S : Set R)).toAddSubgroup] := by
  tfae_have 1 → 2 := by
    rintro ⟨x, hx⟩
    have hR := (hasOuterRprinRannInverse_tfae a S (Ring.rightAnnihilator (S' : Set R))).out 1 3
    have hL := (hasOuterLprinLannInverse_tfae a S' (Ring.leftAnnihilator (S : Set R))).out 1 3
    exact ⟨(hR.mp hx.isOuterRprinRannInverse.hasOuterRprinRannInverse).1,
      (hL.mp hx.isOuterLprinLannInverse.hasOuterLprinLannInverse).1⟩
  tfae_have 1 → 4 := fun ⟨x, hx⟩ ↦
    ⟨x, ⟨hx.mem_right, hx.mem_left⟩, hx.isOuterRprinRannInverse.eqProjector_mulLeft_ax,
      hx.isOuterLprinLannInverse.eqProjector_mulRight_xa⟩
  tfae_have 2 → 1 := by
    rintro ⟨hR, hL⟩
    have hR' := isCompl_rightIdeal_toAddSubgroup_iff.mp hR
    have hL' := isCompl_leftIdeal_toAddSubgroup_iff.mp hL
    have hdisjR : Ring.elemRightAnnihilator a ⊓ S = ⊥ := by
      refine eq_bot_iff.mpr fun s ⟨hsann, hsS⟩ ↦ (Submodule.mem_bot _).mpr ?_
      have h1p : 1 - projector (rightMulLeftIdeal S' a).toAddSubgroup
          (Ring.leftAnnihilator (S : Set R)).toAddSubgroup hL' 1 ∈
            Ring.leftAnnihilator (S : Set R) := by
        rw [sub_eq_of_eq_add' (projector_apply_add_symm hL' 1).symm]
        exact projector_apply_mem hL'.symm 1
      obtain ⟨z, _, hz⟩ := mem_rightMulLeftIdeal_iff.mp (projector_apply_mem hL' 1)
      have h1ps := Ring.mem_leftAnnihilator.mp h1p s hsS
      rwa [← hz, sub_mul, one_mul, mul_assoc, Ring.mem_rightAnnihilator_iff.mp hsann, mul_zero,
        sub_zero] at h1ps
    have hdisjL : Ring.elemLeftAnnihilator a ⊓ S' = ⊥ := by
      refine eq_bot_iff.mpr fun s' ⟨hsann, hsS'⟩ ↦ (Submodule.mem_bot _).mpr ?_
      have h1q : 1 - projector (leftMulRightIdeal a S).toAddSubgroup
          (Ring.rightAnnihilator (S' : Set R)).toAddSubgroup hR' 1 ∈
            Ring.rightAnnihilator (S' : Set R) := by
        rw [sub_eq_of_eq_add' (projector_apply_add_symm hR' 1).symm]
        exact projector_apply_mem hR'.symm 1
      obtain ⟨w, _, hw⟩ := mem_leftMulRightIdeal_iff.mp (projector_apply_mem hR' 1)
      have hs'1q := Ring.mem_rightAnnihilator.mp h1q s' hsS'
      rwa [← hw, mul_sub, mul_one, ← mul_assoc, Ring.mem_leftAnnihilator_iff.mp hsann, zero_mul,
        sub_zero] at hs'1q
    have hR_ex := (hasOuterRprinRannInverse_tfae a S (Ring.rightAnnihilator (S' : Set R))).out 3 1
    have hL_ex := (hasOuterLprinLannInverse_tfae a S' (Ring.leftAnnihilator (S : Set R))).out 3 1
    obtain ⟨x, hx⟩ := hR_ex.mp ⟨hR, hdisjR⟩
    obtain ⟨y, hy⟩ := hL_ex.mp ⟨hL, hdisjL⟩
    have hxy : x = y := by
      have hax : a * x = projector (leftMulRightIdeal a S).toAddSubgroup
          (Ring.rightAnnihilator (S' : Set R)).toAddSubgroup hR' 1 := by
        simpa only [AddMonoidHom.coe_mulLeft, mul_one] using
          DFunLike.congr_fun (hx.eqProjector_mulLeft_ax.eq hR') 1
      have hya : y * a = projector (rightMulLeftIdeal S' a).toAddSubgroup
          (Ring.leftAnnihilator (S : Set R)).toAddSubgroup hL' 1 := by
        simpa only [AddMonoidHom.mulRight_apply, one_mul] using
          DFunLike.congr_fun (hy.eqProjector_mulRight_xa.eq hL') 1
      have h1 : y * (a * x) = y := by
        rw [hax, (rightIdeal_projector_one_mul_eq_iff hR' y).2,
          ← rightAnnihilator_span_singleton_left, hy.span_left_eq]
      have h2 : y * a * x = x := by
        rw [hya, (leftIdeal_mul_projector_one_eq_iff hL' x).2,
          ← leftAnnihilator_span_singleton_right, hx.span_right_eq]
      exact h2.symm.trans ((mul_assoc y a x).trans h1)
    exact ⟨x, hx.isOuterInverse, hx.span_right_eq, hxy ▸ hy.span_left_eq⟩
  tfae_have 1 → 3 := by
    rintro ⟨x, hx⟩
    refine ⟨x, ⟨hx.mem_right, hx.mem_left⟩, fun s hs ↦ ?_, fun s' hs' ↦ ?_⟩
    · simpa only [AddMonoidHom.coe_mulLeft] using
        hx.isOuterRprinRannInverse.eqProjector_mulLeft_xa.apply_of_mem_left
          ((Submodule.mem_toAddSubgroup S).mpr hs)
    · simpa only [AddMonoidHom.mulRight_apply, mul_assoc] using
        hx.isOuterLprinLannInverse.eqProjector_mulRight_ax.apply_of_mem_left
          ((Submodule.mem_toAddSubgroup S').mpr hs')
  tfae_have 3 → 1 := by
    rintro ⟨x, ⟨hxS, hxS'⟩, hS, hS'⟩
    refine ⟨x, isOuterInverse_iff.mpr (hS x hxS),
      le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS)) fun s hs ↦
        mem_span_singleton_right_iff.mpr ⟨a * s, by rw [← mul_assoc, hS s hs]⟩,
      le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS')) fun s' hs' ↦
        mem_span_singleton_left_iff.mpr ⟨s' * a, hS' s' hs'⟩⟩
  tfae_have 4 → 1 := by
    rintro ⟨x, ⟨hxS, hxS'⟩, hpR, hpL⟩
    have hrann_le :
        ∀ s' ∈ S', Ring.rightAnnihilator (S' : Set R) ≤ Ring.elemRightAnnihilator s' :=
      fun s' hs' _ hr ↦ Ring.mem_rightAnnihilator_iff.mpr (Ring.mem_rightAnnihilator.mp hr s' hs')
    have hlann_le : ∀ s ∈ S, Ring.leftAnnihilator (S : Set R) ≤ Ring.elemLeftAnnihilator s :=
      fun s hs _ hr ↦ Ring.mem_leftAnnihilator_iff.mpr (Ring.mem_leftAnnihilator.mp hr s hs)
    have hax : a * x = projector (leftMulRightIdeal a S).toAddSubgroup
        (Ring.rightAnnihilator (S' : Set R)).toAddSubgroup hpR.isCompl 1 := by
      simpa only [AddMonoidHom.coe_mulLeft, mul_one] using
        DFunLike.congr_fun (hpR.eq hpR.isCompl) 1
    have hxa : x * a = projector (rightMulLeftIdeal S' a).toAddSubgroup
        (Ring.leftAnnihilator (S : Set R)).toAddSubgroup hpL.isCompl 1 := by
      simpa only [AddMonoidHom.mulRight_apply, one_mul] using
        DFunLike.congr_fun (hpL.eq hpL.isCompl) 1
    have hx_out : IsOuterInverse a x := by
      rw [isOuterInverse_iff, mul_assoc, hax]
      exact (rightIdeal_projector_one_mul_eq_iff hpR.isCompl x).2.mpr (hrann_le x hxS')
    refine ⟨x, hx_out,
      le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS)) fun s hs ↦ ?_,
      le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS')) fun s' hs' ↦ ?_⟩
    · have hxs : x * a * s = s := by
        rw [hxa]; exact (leftIdeal_mul_projector_one_eq_iff hpL.isCompl s).2.mpr (hlann_le s hs)
      exact mem_span_singleton_right_iff.mpr ⟨a * s, by rw [← mul_assoc, hxs]⟩
    · have hs'x : s' * (a * x) = s' := by
        rw [hax]
        exact (rightIdeal_projector_one_mul_eq_iff hpR.isCompl s').2.mpr (hrann_le s' hs')
      exact mem_span_singleton_left_iff.mpr ⟨s' * a, by rw [mul_assoc, hs'x]⟩
  tfae_finish

/-- Section 5 (`T 2I 0x x0 existencia`): characterization of `IsOuterRannLannInverse`. -/
theorem isOuterRannLannInverse_tfae (a x : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) :
    List.TFAE
      [IsOuterRannLannInverse a T T' x,
       EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a * x} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (x * a))
           (Submodule.span R ({x * a} : Set R)).toAddSubgroup T'.toAddSubgroup ∧
         Ring.elemRightAnnihilator a ⊓ Submodule.span Rᵐᵒᵖ ({x} : Set R) = ⊥,
       EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a * x} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (x * a))
           (Submodule.span R ({x * a} : Set R)).toAddSubgroup T'.toAddSubgroup ∧
         Ring.elemLeftAnnihilator a ⊓ Submodule.span R ({x} : Set R) = ⊥,
       EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a * x} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (x * a))
           (Submodule.span R ({x * a} : Set R)).toAddSubgroup T'.toAddSubgroup ∧
         T ≤ Ring.elemRightAnnihilator x,
       EqProjector (AddMonoidHom.mulLeft (a * x))
           (Submodule.span Rᵐᵒᵖ ({a * x} : Set R)).toAddSubgroup T.toAddSubgroup ∧
         EqProjector (AddMonoidHom.mulRight (x * a))
           (Submodule.span R ({x * a} : Set R)).toAddSubgroup T'.toAddSubgroup ∧
         T' ≤ Ring.elemLeftAnnihilator x,
       1 - a * x ∈ T ∧ (∀ t ∈ T, x * t = 0) ∧ 1 - x * a ∈ T' ∧ ∀ t ∈ T', t * x = 0] := by
  have hp_of : IsOuterRannLannInverse a T T' x →
      EqProjector (AddMonoidHom.mulLeft (a * x))
          (Submodule.span Rᵐᵒᵖ ({a * x} : Set R)).toAddSubgroup T.toAddSubgroup ∧
        EqProjector (AddMonoidHom.mulRight (x * a))
          (Submodule.span R ({x * a} : Set R)).toAddSubgroup T'.toAddSubgroup := fun hx ↦
    ⟨hx.rightAnnihilator_eq ▸ eqProjector_mulLeft_ax_of_isOuterInverse hx.isOuterInverse,
      hx.leftAnnihilator_eq ▸ eqProjector_mulRight_xa_of_isOuterInverse hx.isOuterInverse⟩
  have of_out : IsOuterInverse a x →
      EqProjector (AddMonoidHom.mulLeft (a * x))
          (Submodule.span Rᵐᵒᵖ ({a * x} : Set R)).toAddSubgroup T.toAddSubgroup →
      EqProjector (AddMonoidHom.mulRight (x * a))
          (Submodule.span R ({x * a} : Set R)).toAddSubgroup T'.toAddSubgroup →
      IsOuterRannLannInverse a T T' x := fun hx hpL hpR ↦
    ⟨hx, (hx.ideal_annihilator_eqs.1).symm.trans
        (rightAnnihilator_eq_of_toAddSubgroup_eq (eqProjector_mulLeft_iff.mp hpL).2.2),
      (hx.ideal_annihilator_eqs.2.2.2).symm.trans
        (leftAnnihilator_eq_of_toAddSubgroup_eq (eqProjector_mulRight_iff.mp hpR).2.2)⟩
  tfae_have 1 → 2 := by
    intro hx; refine ⟨(hp_of hx).1, (hp_of hx).2, eq_bot_iff.mpr fun s ⟨hsann, hsx⟩ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := mem_span_singleton_right_iff.mp hsx
    rw [← hx.mul_self]; exact (Submodule.mem_bot _).mpr <| by
      simp only [mul_assoc, Ring.mem_rightAnnihilator_iff.mp hsann, mul_zero]
  tfae_have 2 → 1 := by
    rintro ⟨hpL, hpR, hdisj⟩
    refine of_out ?_ hpL hpR
    rw [isOuterInverse_iff, ← sub_eq_zero]
    have hid' : a * (x * (a * x)) = a * x := by
      simpa only [mul_assoc] using (eqProjector_mulLeft_iff.mp hpL).1.eq
    have hmem1 : x * a * x ∈ Submodule.span Rᵐᵒᵖ ({x} : Set R) := by
      rw [mul_assoc]; exact mul_right_mem_span_singleton_right x (a * x)
    refine eq_zero_of_inf_right_bot hdisj ?_
      (Submodule.sub_mem _ hmem1 (Submodule.subset_span rfl))
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_assoc x a x, hid', sub_self]
  tfae_have 1 → 3 := by
    intro hx; refine ⟨(hp_of hx).1, (hp_of hx).2, eq_bot_iff.mpr fun s ⟨hsann, hsx⟩ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := mem_span_singleton_left_iff.mp hsx
    rw [← hx.mul_self]; exact (Submodule.mem_bot _).mpr <| by
      simp only [← mul_assoc, Ring.mem_leftAnnihilator_iff.mp hsann, zero_mul]
  tfae_have 3 → 1 := by
    rintro ⟨hpL, hpR, hdisj⟩
    refine of_out ?_ hpL hpR
    rw [isOuterInverse_iff, ← sub_eq_zero]
    refine eq_zero_of_inf_left_bot hdisj ?_ ?_
    · rw [Ring.mem_leftAnnihilator_iff, sub_mul, mul_assoc (x * a) x a,
        (eqProjector_mulRight_iff.mp hpR).1.eq, sub_self]
    · exact Submodule.sub_mem _ (mul_left_mem_span_singleton_left (x * a) x)
        (Submodule.subset_span rfl)
  tfae_have 1 → 4 := fun hx ↦ ⟨(hp_of hx).1, (hp_of hx).2, hx.rightAnnihilator_eq.symm.le⟩
  tfae_have 4 → 1 := by
    rintro ⟨hpL, hpR, hT⟩
    have hax : a * x = projector (Submodule.span Rᵐᵒᵖ ({a * x} : Set R)).toAddSubgroup
        T.toAddSubgroup hpL.isCompl 1 := by
      simpa only [AddMonoidHom.coe_mulLeft, mul_one] using
        DFunLike.congr_fun (hpL.eq hpL.isCompl) 1
    refine of_out ?_ hpL hpR
    rw [isOuterInverse_iff, mul_assoc, hax]
    exact (rightIdeal_projector_one_mul_eq_iff hpL.isCompl x).2.mpr hT
  tfae_have 1 → 5 := fun hx ↦ ⟨(hp_of hx).1, (hp_of hx).2, hx.leftAnnihilator_eq.symm.le⟩
  tfae_have 5 → 1 := by
    rintro ⟨hpL, hpR, hT'⟩
    have hxa : x * a = projector (Submodule.span R ({x * a} : Set R)).toAddSubgroup
        T'.toAddSubgroup hpR.isCompl 1 := by
      simpa only [AddMonoidHom.mulRight_apply, one_mul] using
        DFunLike.congr_fun (hpR.eq hpR.isCompl) 1
    refine of_out ?_ hpL hpR
    rw [isOuterInverse_iff, hxa]
    exact (leftIdeal_mul_projector_one_eq_iff hpR.isCompl x).2.mpr hT'
  tfae_have 1 → 6 := by
    intro hx
    have hax_eq : a * x * (a * x) = a * x := by
      rw [mul_assoc a x (a * x), ← mul_assoc x a x, hx.mul_self]
    have hxa_eq : x * a * (x * a) = x * a := by rw [← mul_assoc (x * a) x a, hx.mul_self]
    refine ⟨?_, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · rw [← hx.rightAnnihilator_eq, ← hx.isOuterInverse.ideal_annihilator_eqs.1,
        Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, hax_eq, sub_self]
    · exact Ring.mem_rightAnnihilator_iff.mp (hx.rightAnnihilator_eq ▸ ht)
    · rw [← hx.leftAnnihilator_eq, ← hx.isOuterInverse.ideal_annihilator_eqs.2.2.2,
        Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, hxa_eq, sub_self]
    · exact Ring.mem_leftAnnihilator_iff.mp (hx.leftAnnihilator_eq ▸ ht)
  tfae_have 6 → 1 := by
    rintro ⟨h1ax, hT, h1xa, hT'⟩
    have hx_out : IsOuterInverse a x := by
      have h0 := hT _ h1ax
      rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at h0
      exact isOuterInverse_iff.mpr h0.symm
    refine ⟨hx_out,
      le_antisymm (fun r hr ↦ ?_) (fun t ht ↦ Ring.mem_rightAnnihilator_iff.mpr (hT t ht)),
      le_antisymm (fun r hr ↦ ?_) (fun t ht ↦ Ring.mem_leftAnnihilator_iff.mpr (hT' t ht))⟩
    · rw [show r = (1 - a * x) * r + a * (x * r) by
          rw [sub_mul, one_mul, mul_assoc, sub_add_cancel],
        Ring.mem_rightAnnihilator_iff.mp hr, mul_zero, add_zero]
      simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
        T.smul_mem (MulOpposite.op r) h1ax
    · rw [show r = r * (1 - x * a) + (r * x) * a by
          rw [mul_sub, mul_one, mul_assoc, sub_add_cancel],
        Ring.mem_leftAnnihilator_iff.mp hr, zero_mul, add_zero]
      simpa only [smul_eq_mul] using T'.smul_mem r h1xa
  tfae_finish

end ExistenceTheorems

/-! ### Mitsch partial order and extremal characterizations -/

section MitschOrder

/-- Mitsch partial order $y \mathrel{\mathcal{M}} z$: `∃ v w, v * z = v * y ∧ v * y = y ∧
y = y * w ∧ y * w = z * w`. -/
def MitschLE {R : Type*} [Mul R] (y z : R) : Prop :=
  ∃ v w : R, v * z = v * y ∧ v * y = y ∧ y = y * w ∧ y * w = z * w

theorem mitschLE_def {R : Type*} [Mul R] (y z : R) :
    MitschLE y z = (∃ v w : R, v * z = v * y ∧ v * y = y ∧ y = y * w ∧ y * w = z * w) := (rfl)

@[simp, grind =]
theorem mitschLE_iff {R : Type*} [Mul R] {y z : R} :
    MitschLE y z ↔ ∃ v w : R, v * z = v * y ∧ v * y = y ∧ y = y * w ∧ y * w = z * w := Iff.rfl

/-- Reflexivity of `MitschLE` in any monoid. -/
theorem mitschLE_refl {R : Type*} [Monoid R] (x : R) : MitschLE x x :=
  ⟨1, 1, rfl, one_mul x, (mul_one x).symm, rfl⟩

/-- Antisymmetry of `MitschLE` in any semigroup. -/
theorem mitschLE_antisymm {R : Type*} [Semigroup R] {y z : R}
    (hyz : MitschLE y z) (hzy : MitschLE z y) : y = z := by
  obtain ⟨v₁, _, h1a, h1b, _, _⟩ := hyz; obtain ⟨_, w₂, _, _, h2c, h2d⟩ := hzy
  calc y = v₁ * z := (h1a.trans h1b).symm
    _ = (v₁ * z) * w₂ := by conv_lhs => rw [h2c, ← mul_assoc]
    _ = z := by rw [h1a.trans h1b, ← h2d, ← h2c]

/-- Transitivity of `MitschLE` in any semigroup. -/
theorem mitschLE_trans {R : Type*} [Semigroup R] {x y z : R}
    (hxy : MitschLE x y) (hyz : MitschLE y z) : MitschLE x z := by
  obtain ⟨v₁, w₁, h1a, h1b, h1c, h1d⟩ := hxy
  obtain ⟨v₂, w₂, h2a, h2b, h2c, h2d⟩ := hyz
  have hv₂x : v₂ * x = x := by
    conv_lhs => rw [h1c, h1d, ← mul_assoc, h2b, ← h1d, ← h1c]
  have hxw₂ : x * w₂ = x := by
    conv_lhs => rw [← h1a.trans h1b, mul_assoc, ← h2c, h1a.trans h1b]
  refine ⟨v₁ * v₂, w₂ * w₁, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, h2a.trans h2b, h1a.trans h1b, mul_assoc, hv₂x, h1b]
  · rw [mul_assoc, hv₂x, h1b]
  · conv_lhs => rw [h1c, ← hxw₂, mul_assoc]
  · rw [← mul_assoc x w₂ w₁, hxw₂, h1d, h2c, h2d, mul_assoc]

/-- Maximum element of `S` under the Mitsch order `MitschLE`. -/
def IsMaxMitsch {R : Type*} [Mul R] (S : Set R) (x : R) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, MitschLE y x

theorem isMaxMitsch_def {R : Type*} [Mul R] (S : Set R) (x : R) :
    IsMaxMitsch S x = (x ∈ S ∧ ∀ y ∈ S, MitschLE y x) := (rfl)

@[grind =]
theorem isMaxMitsch_iff {R : Type*} [Mul R] {S : Set R} {x : R} :
    IsMaxMitsch S x ↔ x ∈ S ∧ ∀ y ∈ S, MitschLE y x := Iff.rfl

theorem IsMaxMitsch.unique {R : Type*} [Semigroup R] {S : Set R} {x₁ x₂ : R}
    (h₁ : IsMaxMitsch S x₁) (h₂ : IsMaxMitsch S x₂) : x₁ = x₂ :=
  mitschLE_antisymm (h₂.2 x₁ h₁.1) (h₁.2 x₂ h₂.1)

/-- Minimum element of `S` under the Mitsch order `MitschLE`. -/
def IsMinMitsch {R : Type*} [Mul R] (S : Set R) (x : R) : Prop :=
  x ∈ S ∧ ∀ z ∈ S, MitschLE x z

theorem isMinMitsch_def {R : Type*} [Mul R] (S : Set R) (x : R) :
    IsMinMitsch S x = (x ∈ S ∧ ∀ z ∈ S, MitschLE x z) := (rfl)

@[grind =]
theorem isMinMitsch_iff {R : Type*} [Mul R] {S : Set R} {x : R} :
    IsMinMitsch S x ↔ x ∈ S ∧ ∀ z ∈ S, MitschLE x z := Iff.rfl

theorem IsMinMitsch.unique {R : Type*} [Semigroup R] {S : Set R} {x₁ x₂ : R}
    (h₁ : IsMinMitsch S x₁) (h₂ : IsMinMitsch S x₂) : x₁ = x₂ :=
  mitschLE_antisymm (h₁.2 x₂ h₂.1) (h₂.2 x₁ h₁.1)

variable {R : Type*} [Ring R]

/-- Lower Mitsch set $Y_{a,\mathcal{S},\mathcal{S}'}$ (`a{2} ∩ S ∩ S'`). -/
def outerLowerRprinLprin (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) : Set R :=
  {y : R | IsOuterInverse a y ∧ y ∈ S ∧ y ∈ S'}
theorem outerLowerRprinLprin_def (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) :
    outerLowerRprinLprin a S S' = {y : R | IsOuterInverse a y ∧ y ∈ S ∧ y ∈ S'} := (rfl)
@[simp, grind =]
theorem mem_outerLowerRprinLprin_iff {a y : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R} :
    y ∈ outerLowerRprinLprin a S S' ↔ y * a * y = y ∧ y ∈ S ∧ y ∈ S' := by
  rw [outerLowerRprinLprin_def, Set.mem_ofPred_eq, isOuterInverse_iff]

/-- Upper Mitsch set $Z_{a,\mathcal{S},\mathcal{S}'}$ (`a{2}` with `S ≤ zR`, `S' ≤ Rz`). -/
def outerUpperRprinLprin (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) : Set R :=
  {z : R | IsOuterInverse a z ∧ S ≤ Submodule.span Rᵐᵒᵖ ({z} : Set R) ∧
    S' ≤ Submodule.span R ({z} : Set R)}
theorem outerUpperRprinLprin_def (a : R) (S : Submodule Rᵐᵒᵖ R) (S' : Submodule R R) :
    outerUpperRprinLprin a S S' = {z : R | IsOuterInverse a z ∧
      S ≤ Submodule.span Rᵐᵒᵖ ({z} : Set R) ∧ S' ≤ Submodule.span R ({z} : Set R)} := (rfl)
@[simp, grind =]
theorem mem_outerUpperRprinLprin_iff {a z : R} {S : Submodule Rᵐᵒᵖ R} {S' : Submodule R R} :
    z ∈ outerUpperRprinLprin a S S' ↔ z * a * z = z ∧
      S ≤ Submodule.span Rᵐᵒᵖ ({z} : Set R) ∧ S' ≤ Submodule.span R ({z} : Set R) := by
  rw [outerUpperRprinLprin_def, Set.mem_ofPred_eq, isOuterInverse_iff]

/-- Lower Mitsch set $Y_{a,\mathcal{S},\mathcal{T}}$ (`a{2}` with `y ∈ S`, `T ≤ rann y`). -/
def outerLowerRprinRann (a : R) (S T : Submodule Rᵐᵒᵖ R) : Set R :=
  {y : R | IsOuterInverse a y ∧ y ∈ S ∧ T ≤ Ring.elemRightAnnihilator y}
theorem outerLowerRprinRann_def (a : R) (S T : Submodule Rᵐᵒᵖ R) :
    outerLowerRprinRann a S T =
      {y : R | IsOuterInverse a y ∧ y ∈ S ∧ T ≤ Ring.elemRightAnnihilator y} := (rfl)
@[simp, grind =]
theorem mem_outerLowerRprinRann_iff {a y : R} {S T : Submodule Rᵐᵒᵖ R} :
    y ∈ outerLowerRprinRann a S T ↔ y * a * y = y ∧ y ∈ S ∧ T ≤ Ring.elemRightAnnihilator y := by
  rw [outerLowerRprinRann_def, Set.mem_ofPred_eq, isOuterInverse_iff]

/-- Upper Mitsch set $Z_{a,\mathcal{S},\mathcal{T}}$ (`a{2}` with `S ≤ zR`, `rann z ≤ T`). -/
def outerUpperRprinRann (a : R) (S T : Submodule Rᵐᵒᵖ R) : Set R :=
  {z : R | IsOuterInverse a z ∧ S ≤ Submodule.span Rᵐᵒᵖ ({z} : Set R) ∧
    Ring.elemRightAnnihilator z ≤ T}
theorem outerUpperRprinRann_def (a : R) (S T : Submodule Rᵐᵒᵖ R) :
    outerUpperRprinRann a S T = {z : R | IsOuterInverse a z ∧
      S ≤ Submodule.span Rᵐᵒᵖ ({z} : Set R) ∧ Ring.elemRightAnnihilator z ≤ T} := (rfl)
@[simp, grind =]
theorem mem_outerUpperRprinRann_iff {a z : R} {S T : Submodule Rᵐᵒᵖ R} :
    z ∈ outerUpperRprinRann a S T ↔ z * a * z = z ∧
      S ≤ Submodule.span Rᵐᵒᵖ ({z} : Set R) ∧ Ring.elemRightAnnihilator z ≤ T := by
  rw [outerUpperRprinRann_def, Set.mem_ofPred_eq, isOuterInverse_iff]

/-- Lower Mitsch set $Y_{a,\mathcal{S}',\mathcal{T}'}$ (`a{2}` with `y ∈ S'`, `T' ≤ lann y`). -/
def outerLowerLprinLann (a : R) (S' T' : Submodule R R) : Set R :=
  {y : R | IsOuterInverse a y ∧ y ∈ S' ∧ T' ≤ Ring.elemLeftAnnihilator y}
theorem outerLowerLprinLann_def (a : R) (S' T' : Submodule R R) :
    outerLowerLprinLann a S' T' =
      {y : R | IsOuterInverse a y ∧ y ∈ S' ∧ T' ≤ Ring.elemLeftAnnihilator y} := (rfl)
@[simp, grind =]
theorem mem_outerLowerLprinLann_iff {a y : R} {S' T' : Submodule R R} :
    y ∈ outerLowerLprinLann a S' T' ↔
      y * a * y = y ∧ y ∈ S' ∧ T' ≤ Ring.elemLeftAnnihilator y := by
  rw [outerLowerLprinLann_def, Set.mem_ofPred_eq, isOuterInverse_iff]

/-- Upper Mitsch set $Z_{a,\mathcal{S}',\mathcal{T}'}$ (`a{2}` with `S' ≤ Rz`, `lann z ≤ T'`). -/
def outerUpperLprinLann (a : R) (S' T' : Submodule R R) : Set R :=
  {z : R | IsOuterInverse a z ∧ S' ≤ Submodule.span R ({z} : Set R) ∧
    Ring.elemLeftAnnihilator z ≤ T'}
theorem outerUpperLprinLann_def (a : R) (S' T' : Submodule R R) :
    outerUpperLprinLann a S' T' = {z : R | IsOuterInverse a z ∧
      S' ≤ Submodule.span R ({z} : Set R) ∧ Ring.elemLeftAnnihilator z ≤ T'} := (rfl)
@[simp, grind =]
theorem mem_outerUpperLprinLann_iff {a z : R} {S' T' : Submodule R R} :
    z ∈ outerUpperLprinLann a S' T' ↔ z * a * z = z ∧
      S' ≤ Submodule.span R ({z} : Set R) ∧ Ring.elemLeftAnnihilator z ≤ T' := by
  rw [outerUpperLprinLann_def, Set.mem_ofPred_eq, isOuterInverse_iff]

/-- Lower Mitsch set $Y_{a,\mathcal{T},\mathcal{T}'}$ (`a{2}` with `T ≤ rann y`,
`T' ≤ lann y`). -/
def outerLowerRannLann (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) : Set R :=
  {y : R | IsOuterInverse a y ∧ T ≤ Ring.elemRightAnnihilator y ∧ T' ≤ Ring.elemLeftAnnihilator y}
theorem outerLowerRannLann_def (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) :
    outerLowerRannLann a T T' = {y : R | IsOuterInverse a y ∧
      T ≤ Ring.elemRightAnnihilator y ∧ T' ≤ Ring.elemLeftAnnihilator y} := (rfl)
@[simp, grind =]
theorem mem_outerLowerRannLann_iff {a y : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R} :
    y ∈ outerLowerRannLann a T T' ↔ y * a * y = y ∧
      T ≤ Ring.elemRightAnnihilator y ∧ T' ≤ Ring.elemLeftAnnihilator y := by
  rw [outerLowerRannLann_def, Set.mem_ofPred_eq, isOuterInverse_iff]

/-- Upper Mitsch set $Z_{a,\mathcal{T},\mathcal{T}'}$ (`a{2}` with `rann z ≤ T`,
`lann z ≤ T'`). -/
def outerUpperRannLann (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) : Set R :=
  {z : R | IsOuterInverse a z ∧ Ring.elemRightAnnihilator z ≤ T ∧ Ring.elemLeftAnnihilator z ≤ T'}
theorem outerUpperRannLann_def (a : R) (T : Submodule Rᵐᵒᵖ R) (T' : Submodule R R) :
    outerUpperRannLann a T T' = {z : R | IsOuterInverse a z ∧
      Ring.elemRightAnnihilator z ≤ T ∧ Ring.elemLeftAnnihilator z ≤ T'} := (rfl)
@[simp, grind =]
theorem mem_outerUpperRannLann_iff {a z : R} {T : Submodule Rᵐᵒᵖ R} {T' : Submodule R R} :
    z ∈ outerUpperRannLann a T T' ↔ z * a * z = z ∧
      Ring.elemRightAnnihilator z ≤ T ∧ Ring.elemLeftAnnihilator z ≤ T' := by
  rw [outerUpperRannLann_def, Set.mem_ofPred_eq, isOuterInverse_iff]

private lemma mitschLE_of_outer_absorptions {a y z : R} (hy : y * a * y = y)
    (hzay : z * a * y = y) (hyaz : y * a * z = y) : MitschLE y z :=
  ⟨y * a, a * y, hyaz.trans hy.symm, hy, by rw [← mul_assoc, hy],
    by rw [← mul_assoc, hy, ← mul_assoc, hzay]⟩

private lemma outer_mul_left_eq_of_mem_span {a y z : R} (hz : z * a * z = z)
    (hy : y ∈ Submodule.span Rᵐᵒᵖ ({z} : Set R)) : z * a * y = y := by
  obtain ⟨r, rfl⟩ := mem_span_singleton_right_iff.mp hy; rw [← mul_assoc (z * a) z r, hz]

private lemma outer_mul_left_eq_of_leftAnnihilator_le {a y z : R} (hz : z * a * z = z)
    (hle : Ring.elemLeftAnnihilator z ≤ Ring.elemLeftAnnihilator y) : z * a * y = y := by
  have h1za : 1 - z * a ∈ Ring.elemLeftAnnihilator z := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, hz, sub_self]
  have h0 := Ring.mem_leftAnnihilator_iff.mp (hle h1za)
  rw [sub_mul, one_mul, sub_eq_zero] at h0; exact h0.symm

private lemma outer_mul_right_eq_of_mem_span {a y z : R} (hz : z * a * z = z)
    (hy : y ∈ Submodule.span R ({z} : Set R)) : y * a * z = y := by
  obtain ⟨r, rfl⟩ := mem_span_singleton_left_iff.mp hy
  rw [mul_assoc r z a, mul_assoc r (z * a) z, hz]

private lemma outer_mul_right_eq_of_rightAnnihilator_le {a y z : R} (hz : z * a * z = z)
    (hle : Ring.elemRightAnnihilator z ≤ Ring.elemRightAnnihilator y) : y * a * z = y := by
  have h1az : 1 - a * z ∈ Ring.elemRightAnnihilator z := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, ← mul_assoc, hz, sub_self]
  have h0 := Ring.mem_rightAnnihilator_iff.mp (hle h1az)
  rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at h0; exact h0.symm

/-- Section 5 (`L 2I M` (1)): `MitschLE y z` on `outerLowerRprinLprin` /
`outerUpperRprinLprin`. -/
theorem mitschLE_of_mem_outerLowerRprinLprin {a y z : R} {S : Submodule Rᵐᵒᵖ R}
    {S' : Submodule R R} (hy : y ∈ outerLowerRprinLprin a S S')
    (hz : z ∈ outerUpperRprinLprin a S S') : MitschLE y z := by
  obtain ⟨hy2, hyS, hyS'⟩ := mem_outerLowerRprinLprin_iff.mp hy
  obtain ⟨hz2, hSz, hS'z⟩ := mem_outerUpperRprinLprin_iff.mp hz
  exact mitschLE_of_outer_absorptions hy2 (outer_mul_left_eq_of_mem_span hz2 (hSz hyS))
    (outer_mul_right_eq_of_mem_span hz2 (hS'z hyS'))

/-- Section 5 (`L 2I M` (2)): `MitschLE y z` on `outerLowerRprinRann` / `outerUpperRprinRann`. -/
theorem mitschLE_of_mem_outerLowerRprinRann {a y z : R} {S T : Submodule Rᵐᵒᵖ R}
    (hy : y ∈ outerLowerRprinRann a S T) (hz : z ∈ outerUpperRprinRann a S T) : MitschLE y z := by
  obtain ⟨hy2, hyS, hTy⟩ := mem_outerLowerRprinRann_iff.mp hy
  obtain ⟨hz2, hSz, hzT⟩ := mem_outerUpperRprinRann_iff.mp hz
  exact mitschLE_of_outer_absorptions hy2 (outer_mul_left_eq_of_mem_span hz2 (hSz hyS))
    (outer_mul_right_eq_of_rightAnnihilator_le hz2 (hzT.trans hTy))

/-- Section 5 (`L 2I M` (3)): `MitschLE y z` on `outerLowerLprinLann` / `outerUpperLprinLann`. -/
theorem mitschLE_of_mem_outerLowerLprinLann {a y z : R} {S' T' : Submodule R R}
    (hy : y ∈ outerLowerLprinLann a S' T') (hz : z ∈ outerUpperLprinLann a S' T') :
    MitschLE y z := by
  obtain ⟨hy2, hyS', hT'y⟩ := mem_outerLowerLprinLann_iff.mp hy
  obtain ⟨hz2, hS'z, hzT'⟩ := mem_outerUpperLprinLann_iff.mp hz
  exact mitschLE_of_outer_absorptions hy2
    (outer_mul_left_eq_of_leftAnnihilator_le hz2 (hzT'.trans hT'y))
    (outer_mul_right_eq_of_mem_span hz2 (hS'z hyS'))

/-- Section 5 (`L 2I M` (4)): `MitschLE y z` on `outerLowerRannLann` / `outerUpperRannLann`. -/
theorem mitschLE_of_mem_outerLowerRannLann {a y z : R} {T : Submodule Rᵐᵒᵖ R}
    {T' : Submodule R R} (hy : y ∈ outerLowerRannLann a T T')
    (hz : z ∈ outerUpperRannLann a T T') : MitschLE y z := by
  obtain ⟨hy2, hTy, hT'y⟩ := mem_outerLowerRannLann_iff.mp hy
  obtain ⟨hz2, hzT, hzT'⟩ := mem_outerUpperRannLann_iff.mp hz
  exact mitschLE_of_outer_absorptions hy2
    (outer_mul_left_eq_of_leftAnnihilator_le hz2 (hzT'.trans hT'y))
    (outer_mul_right_eq_of_rightAnnihilator_le hz2 (hzT.trans hTy))

private lemma isMaxMinMitsch_iff_mem_inter {Y Z : Set R} {x : R}
    (hYZ : ∀ y ∈ Y, ∀ z ∈ Z, MitschLE y z) :
    x ∈ Y ∩ Z ↔ IsMaxMitsch Y x ∧ IsMinMitsch Z x :=
  ⟨fun ⟨hxY, hxZ⟩ ↦ ⟨⟨hxY, fun _ hy ↦ hYZ _ hy _ hxZ⟩, ⟨hxZ, fun _ hz ↦ hYZ _ hxY _ hz⟩⟩,
    fun ⟨hmax, hmin⟩ ↦ ⟨hmax.1, hmin.1⟩⟩

/-- Section 5 (Mitsch Theorem, part (1)): extremal Mitsch characterization of
`IsOuterRprinLprinInverse`. -/
theorem isOuterRprinLprinInverse_tfae_mitsch (a x : R) (S : Submodule Rᵐᵒᵖ R)
    (S' : Submodule R R) :
    List.TFAE
      [IsOuterRprinLprinInverse a S S' x,
       x ∈ outerLowerRprinLprin a S S' ∩ outerUpperRprinLprin a S S',
       IsMaxMitsch (outerLowerRprinLprin a S S') x ∧
         IsMinMitsch (outerUpperRprinLprin a S S') x] := by
  tfae_have 1 ↔ 2 := by
    simp only [isOuterRprinLprinInverse_iff, Set.mem_inter_iff, mem_outerLowerRprinLprin_iff,
      mem_outerUpperRprinLprin_iff]
    refine ⟨fun ⟨hx, hS, hS'⟩ ↦ ⟨⟨hx, hS ▸ Submodule.subset_span rfl,
        hS' ▸ Submodule.subset_span rfl⟩, ⟨hx, hS.ge, hS'.ge⟩⟩,
      fun ⟨⟨hx, hxS, hxS'⟩, ⟨_, hSx, hS'x⟩⟩ ↦
        ⟨hx, le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS)) hSx,
          le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS')) hS'x⟩⟩
  tfae_have 2 ↔ 3 := isMaxMinMitsch_iff_mem_inter fun _ hy _ hz ↦
    mitschLE_of_mem_outerLowerRprinLprin hy hz
  tfae_finish

/-- Section 5 (Mitsch Theorem, part (2)): extremal Mitsch characterization of
`IsOuterRprinRannInverse`. -/
theorem isOuterRprinRannInverse_tfae_mitsch (a x : R) (S T : Submodule Rᵐᵒᵖ R) :
    List.TFAE
      [IsOuterRprinRannInverse a S T x,
       x ∈ outerLowerRprinRann a S T ∩ outerUpperRprinRann a S T,
       IsMaxMitsch (outerLowerRprinRann a S T) x ∧
         IsMinMitsch (outerUpperRprinRann a S T) x] := by
  tfae_have 1 ↔ 2 := by
    simp only [isOuterRprinRannInverse_iff, Set.mem_inter_iff, mem_outerLowerRprinRann_iff,
      mem_outerUpperRprinRann_iff]
    refine ⟨fun ⟨hx, hS, hT⟩ ↦ ⟨⟨hx, hS ▸ Submodule.subset_span rfl, hT.ge⟩, ⟨hx, hS.ge, hT.le⟩⟩,
      fun ⟨⟨hx, hxS, hTx⟩, ⟨_, hSx, hxT⟩⟩ ↦
        ⟨hx, le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS)) hSx,
          le_antisymm hxT hTx⟩⟩
  tfae_have 2 ↔ 3 := isMaxMinMitsch_iff_mem_inter fun _ hy _ hz ↦
    mitschLE_of_mem_outerLowerRprinRann hy hz
  tfae_finish

/-- Section 5 (Mitsch Theorem, part (3)): extremal Mitsch characterization of
`IsOuterLprinLannInverse`. -/
theorem isOuterLprinLannInverse_tfae_mitsch (a x : R) (S' T' : Submodule R R) :
    List.TFAE
      [IsOuterLprinLannInverse a S' T' x,
       x ∈ outerLowerLprinLann a S' T' ∩ outerUpperLprinLann a S' T',
       IsMaxMitsch (outerLowerLprinLann a S' T') x ∧
         IsMinMitsch (outerUpperLprinLann a S' T') x] := by
  tfae_have 1 ↔ 2 := by
    simp only [isOuterLprinLannInverse_iff, Set.mem_inter_iff, mem_outerLowerLprinLann_iff,
      mem_outerUpperLprinLann_iff]
    refine ⟨fun ⟨hx, hS', hT'⟩ ↦ ⟨⟨hx, hS' ▸ Submodule.subset_span rfl, hT'.ge⟩,
        ⟨hx, hS'.ge, hT'.le⟩⟩,
      fun ⟨⟨hx, hxS', hT'x⟩, ⟨_, hS'x, hxT'⟩⟩ ↦
        ⟨hx, le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS')) hS'x,
          le_antisymm hxT' hT'x⟩⟩
  tfae_have 2 ↔ 3 := isMaxMinMitsch_iff_mem_inter fun _ hy _ hz ↦
    mitschLE_of_mem_outerLowerLprinLann hy hz
  tfae_finish

/-- Section 5 (Mitsch Theorem, part (4)): extremal Mitsch characterization of
`IsOuterRannLannInverse`. -/
theorem isOuterRannLannInverse_tfae_mitsch (a x : R) (T : Submodule Rᵐᵒᵖ R)
    (T' : Submodule R R) :
    List.TFAE
      [IsOuterRannLannInverse a T T' x,
       x ∈ outerLowerRannLann a T T' ∩ outerUpperRannLann a T T',
       IsMaxMitsch (outerLowerRannLann a T T') x ∧
         IsMinMitsch (outerUpperRannLann a T T') x] := by
  tfae_have 1 ↔ 2 := by
    simp only [isOuterRannLannInverse_iff, Set.mem_inter_iff, mem_outerLowerRannLann_iff,
      mem_outerUpperRannLann_iff]
    refine ⟨fun ⟨hx, hT, hT'⟩ ↦ ⟨⟨hx, hT.ge, hT'.ge⟩, ⟨hx, hT.le, hT'.le⟩⟩,
      fun ⟨⟨hx, hTx, hT'x⟩, ⟨_, hxT, hxT'⟩⟩ ↦ ⟨hx, le_antisymm hxT hTx, le_antisymm hxT' hT'x⟩⟩
  tfae_have 2 ↔ 3 := isMaxMinMitsch_iff_mem_inter fun _ hy _ hz ↦
    mitschLE_of_mem_outerLowerRannLann hy hz
  tfae_finish

end MitschOrder

end Papers.arxiv_2304_06149
