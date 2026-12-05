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

public import Papers.arxiv_2304_06149.EquationsAndAnnihilators
public import Papers.arxiv_2304_06149.Projectors
public import Papers.arxiv_2304_06149.BasicProjectorRelations
public import Papers.arxiv_2304_06149.OuterPrescribedIdeals
public import Papers.arxiv_2304_06149.ReflexivePrescribedExistence
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.CoreInverse.StarPenrose
public import PaperLib.RingTheory.CoreInverse.Basic

import Mathlib.Tactic.TFAE

/-!
# The $(p, q)$ Inverse

This module formalizes Section 7.4 of Morillas (*Generalized inverses, ideals, and projectors in
rings*, `arXiv:2304.06149v4`, `main.tex:2675–2821`) under standard Lean axioms:

- **Image-kernel $(p, q)$ inverse and Bott–Duffin inverses**: `IsImageKernelPQInverse`,
  `HasImageKernelPQInverse`, `imageKernelPQInverse`, `IsBottDuffinInvertible`,
  `bottDuffinInverse`, `IsBottDuffinPQInverse`, the Bott–Duffin $(p, p)$ equivalence (Drazin
  Proposition 3.1), and the equivalence between the image-kernel $(p, q)$ inverse and the
  Bott–Duffin $(p, 1 - q)$ inverse (Kantún-Montiel Proposition 3.4).
- **Djordjević–Wei $(p, q)$ inverse and reflexive variant**: `IsDjordjevicWeiPQInverse`,
  `HasDjordjevicWeiPQInverse`, `djordjevicWeiPQInverse`, `IsDjordjevicWeiReflexivePQInverse`,
  the prescribed-ideal remark identities, Theorem
  (`isDjordjevicWeiPQInverse_tfae`), and the annihilator-preimage equalities.
- **Kantún-Montiel remark and prescribed-ideal characterization**:
  `IsImageKernelPQInverse.isDjordjevicWeiPQInverse` and `isDjordjevicWeiPQInverse_prescribed_tfae`.
- **Examples and `{1,2}`-inverse existence characterization**: Drazin, Moore–Penrose, core, and
  dual core inverses as Djordjević–Wei $(p, q)$ inverses, and `exists_isSemigroupInverse_tfae`.

## Main declarations

- `IsImageKernelPQInverse`, `HasImageKernelPQInverse`, `imageKernelPQInverse`,
  `IsBottDuffinInvertible`, `bottDuffinInverse`, `IsBottDuffinPQInverse`,
  `isBottDuffinPQInverse_self_iff`, `isImageKernelPQInverse_iff_isBottDuffinPQInverse`.
- `IsDjordjevicWeiPQInverse`, `HasDjordjevicWeiPQInverse`, `djordjevicWeiPQInverse`,
  `IsDjordjevicWeiReflexivePQInverse`, `IsDjordjevicWeiPQInverse.isOuterRprinRannInverse`,
  `IsDjordjevicWeiPQInverse.isOuterLprinLannInverse`, `one_sub_mul_eq_iff_mul_one_sub_eq`,
  `span_right_mul_one_sub_le_of_eq`, `IsDjordjevicWeiPQInverse.rightAnnihilator_eq_preimage`,
  `IsDjordjevicWeiPQInverse.span_left_eq_preimage`, `isDjordjevicWeiPQInverse_tfae`.
- `IsImageKernelPQInverse.isDjordjevicWeiPQInverse`, `isDjordjevicWeiPQInverse_prescribed_tfae`.
- `IsDrazinInverseOf.isDjordjevicWeiPQInverse`,
  `IsDrazinInvertible.isDjordjevicWeiPQInverse`,
  `StarRing.IsMoorePenroseInverse.isDjordjevicWeiReflexivePQInverse`,
  `StarRing.IsCoreInverseOf.isDjordjevicWeiReflexivePQInverse`,
  `StarRing.IsDualCoreInverseOf.isDjordjevicWeiReflexivePQInverse`,
  `exists_isSemigroupInverse_tfae`.

## Source correspondence

- `main.tex` (`arXiv:2304.06149v4`, Section 7.4,
  `main.tex:2675–2821`):
  - Image-kernel $(p, q)$ and Bott–Duffin inverses (`main.tex:2677–2696`):
    `IsImageKernelPQInverse`, `IsBottDuffinInvertible`, `bottDuffinInverse`,
    `IsBottDuffinPQInverse`, `isBottDuffinPQInverse_self_iff`,
    `isImageKernelPQInverse_iff_isBottDuffinPQInverse`.
  - Djordjević–Wei $(p, q)$ inverse and remark (`main.tex:2698–2714`):
    `IsDjordjevicWeiPQInverse`, `IsDjordjevicWeiPQInverse.isOuterRprinRannInverse`,
    `IsDjordjevicWeiPQInverse.isOuterLprinLannInverse`, `one_sub_mul_eq_iff_mul_one_sub_eq`,
    `span_right_mul_one_sub_le_of_eq`.
  -  (`main.tex:2715–2757`): `isDjordjevicWeiPQInverse_tfae`,
    `IsDjordjevicWeiPQInverse.rightAnnihilator_eq_preimage`,
    `IsDjordjevicWeiPQInverse.span_left_eq_preimage`.
  - Kantún-Montiel remark and unlabelled Proposition (`main.tex:2758–2771`):
    `IsImageKernelPQInverse.isDjordjevicWeiPQInverse`, `isDjordjevicWeiPQInverse_prescribed_tfae`.
  - Reflexive Djordjević–Wei $(p, q)$ inverse and Example (`main.tex:2772–2786`):
    `IsDjordjevicWeiReflexivePQInverse`, `IsDrazinInverseOf.isDjordjevicWeiPQInverse`,
    `IsDrazinInvertible.isDjordjevicWeiPQInverse`,
    `StarRing.IsMoorePenroseInverse.isDjordjevicWeiReflexivePQInverse`,
    `StarRing.IsCoreInverseOf.isDjordjevicWeiReflexivePQInverse`,
    `StarRing.IsDualCoreInverseOf.isDjordjevicWeiReflexivePQInverse`.
  - Unlabelled Proposition (`main.tex:2790–2821`): `exists_isSemigroupInverse_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_06149

/-! ### Private submodule-equality helpers -/

section PrivatePQHelpers

variable {R : Type*} [Ring R]

private lemma rightIdeal_eq_of_toAddSubgroup_eq {S T : Submodule Rᵐᵒᵖ R}
    (h : S.toAddSubgroup = T.toAddSubgroup) : S = T := by
  ext r; exact SetLike.ext_iff.mp h r

private lemma leftIdeal_eq_of_toAddSubgroup_eq {S T : Submodule R R}
    (h : S.toAddSubgroup = T.toAddSubgroup) : S = T := by
  ext r; exact SetLike.ext_iff.mp h r

end PrivatePQHelpers

/-! ### Image-kernel $(p, q)$ inverse and Bott–Duffin inverses -/

section ImageKernelAndBottDuffin

variable {R : Type*} [Ring R]

/-- Image-kernel $(p, q)$ inverse of `a`: the prescribed outer inverse
$a^{(2)}_{\mathrm{rprin}=p\mathcal{R},\,\mathrm{rann}=q\mathcal{R}}$. -/
def IsImageKernelPQInverse (a p q x : R) : Prop :=
  IsOuterRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({p} : Set R))
    (Submodule.span Rᵐᵒᵖ ({q} : Set R)) x

/-- Definitional unfolding of `IsImageKernelPQInverse`. -/
theorem isImageKernelPQInverse_def (a p q x : R) :
    IsImageKernelPQInverse a p q x =
      IsOuterRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({p} : Set R))
        (Submodule.span Rᵐᵒᵖ ({q} : Set R)) x := (rfl)

/-- Unfolding equivalence for `IsImageKernelPQInverse`. -/
@[simp, grind =]
theorem isImageKernelPQInverse_iff {a p q x : R} :
    IsImageKernelPQInverse a p q x ↔
      x * a * x = x ∧ Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({p} : Set R) ∧
        Ring.elemRightAnnihilator x = Submodule.span Rᵐᵒᵖ ({q} : Set R) := by
  rw [isImageKernelPQInverse_def, isOuterRprinRannInverse_iff]

lemma IsImageKernelPQInverse.isOuterRprinRannInverse {a p q x : R}
    (h : IsImageKernelPQInverse a p q x) :
    IsOuterRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({p} : Set R))
      (Submodule.span Rᵐᵒᵖ ({q} : Set R)) x := h

lemma IsImageKernelPQInverse.isOuterInverse {a p q x : R}
    (h : IsImageKernelPQInverse a p q x) : IsOuterInverse a x :=
  h.isOuterRprinRannInverse.isOuterInverse

lemma IsImageKernelPQInverse.mul_self {a p q x : R}
    (h : IsImageKernelPQInverse a p q x) : x * a * x = x :=
  h.isOuterRprinRannInverse.mul_self

lemma IsImageKernelPQInverse.span_right_eq {a p q x : R}
    (h : IsImageKernelPQInverse a p q x) :
    Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({p} : Set R) :=
  h.isOuterRprinRannInverse.span_right_eq

lemma IsImageKernelPQInverse.rightAnnihilator_eq {a p q x : R}
    (h : IsImageKernelPQInverse a p q x) :
    Ring.elemRightAnnihilator x = Submodule.span Rᵐᵒᵖ ({q} : Set R) :=
  h.isOuterRprinRannInverse.rightAnnihilator_eq

/-- Uniqueness of the image-kernel $(p, q)$ inverse. -/
theorem IsImageKernelPQInverse.unique {a p q x₁ x₂ : R}
    (h₁ : IsImageKernelPQInverse a p q x₁) (h₂ : IsImageKernelPQInverse a p q x₂) :
    x₁ = x₂ :=
  h₁.isOuterRprinRannInverse.unique h₂.isOuterRprinRannInverse

/-- Existence of an image-kernel $(p, q)$ inverse of `a`. -/
def HasImageKernelPQInverse (a p q : R) : Prop :=
  ∃ x : R, IsImageKernelPQInverse a p q x

/-- Definitional unfolding of `HasImageKernelPQInverse`. -/
theorem hasImageKernelPQInverse_def (a p q : R) :
    HasImageKernelPQInverse a p q = ∃ x : R, IsImageKernelPQInverse a p q x := (rfl)

/-- Unfolding equivalence for `HasImageKernelPQInverse`. -/
@[grind =]
theorem hasImageKernelPQInverse_iff {a p q : R} :
    HasImageKernelPQInverse a p q ↔ ∃ x : R, IsImageKernelPQInverse a p q x := Iff.rfl

lemma IsImageKernelPQInverse.hasImageKernelPQInverse {a p q x : R}
    (h : IsImageKernelPQInverse a p q x) : HasImageKernelPQInverse a p q := ⟨x, h⟩

/-- Chosen image-kernel $(p, q)$ inverse of `a`, defaulting to `0` when none exists. -/
noncomputable def imageKernelPQInverse (a p q : R) : R :=
  outerRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({p} : Set R))
    (Submodule.span Rᵐᵒᵖ ({q} : Set R))

/-- Definitional unfolding of `imageKernelPQInverse`. -/
theorem imageKernelPQInverse_def (a p q : R) :
    imageKernelPQInverse a p q =
      outerRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({p} : Set R))
        (Submodule.span Rᵐᵒᵖ ({q} : Set R)) := (rfl)

theorem HasImageKernelPQInverse.imageKernelPQInverse_spec {a p q : R}
    (h : HasImageKernelPQInverse a p q) :
    IsImageKernelPQInverse a p q (imageKernelPQInverse a p q) := by
  have h' : HasOuterRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({p} : Set R))
      (Submodule.span Rᵐᵒᵖ ({q} : Set R)) := by
    obtain ⟨x, hx⟩ := hasImageKernelPQInverse_iff.mp h
    exact hasOuterRprinRannInverse_iff.mpr ⟨x, hx.isOuterRprinRannInverse⟩
  exact h'.outerRprinRannInverse_spec

theorem imageKernelPQInverse_eq_zero_of_not {a p q : R}
    (h : ¬ HasImageKernelPQInverse a p q) : imageKernelPQInverse a p q = 0 := by
  refine outerRprinRannInverse_eq_zero_of_not fun h' ↦ h ?_
  obtain ⟨x, hx⟩ := hasOuterRprinRannInverse_iff.mp h'
  exact hasImageKernelPQInverse_iff.mpr ⟨x, hx⟩

theorem IsImageKernelPQInverse.eq_imageKernelPQInverse {a p q x : R}
    (h : IsImageKernelPQInverse a p q x) : x = imageKernelPQInverse a p q :=
  h.unique h.hasImageKernelPQInverse.imageKernelPQInverse_spec

theorem HasImageKernelPQInverse.existsUnique {a p q : R}
    (h : HasImageKernelPQInverse a p q) : ∃! x : R, IsImageKernelPQInverse a p q x :=
  ⟨imageKernelPQInverse a p q, h.imageKernelPQInverse_spec,
    fun _ hy ↦ hy.eq_imageKernelPQInverse⟩

/-- Bott–Duffin invertibility of `a` with respect to `p`: `1 - p + a * p` is a unit. -/
def IsBottDuffinInvertible (a p : R) : Prop :=
  IsUnit (1 - p + a * p)

/-- Definitional unfolding of `IsBottDuffinInvertible`. -/
theorem isBottDuffinInvertible_def (a p : R) :
    IsBottDuffinInvertible a p = IsUnit (1 - p + a * p) := (rfl)

/-- Unfolding equivalence for `IsBottDuffinInvertible`. -/
@[simp, grind =]
theorem isBottDuffinInvertible_iff {a p : R} :
    IsBottDuffinInvertible a p ↔ IsUnit (1 - p + a * p) := Iff.rfl

/-- Bott–Duffin $p$-inverse $p (1 - p + a p)^{-1}$, defaulting to `0` when not invertible. -/
noncomputable def bottDuffinInverse (a p : R) : R := by
  classical exact if h : IsBottDuffinInvertible a p then
    p * (↑(isBottDuffinInvertible_iff.mp h).unit⁻¹ : R) else 0

/-- Definitional unfolding of `bottDuffinInverse`. -/
theorem bottDuffinInverse_def (a p : R) :
    bottDuffinInverse a p =
      (by classical exact if h : IsBottDuffinInvertible a p then
        p * (↑(isBottDuffinInvertible_iff.mp h).unit⁻¹ : R) else 0) :=
  (rfl)

/-- Formula for `bottDuffinInverse` when `a` is Bott–Duffin invertible with respect to `p`. -/
theorem IsBottDuffinInvertible.bottDuffinInverse_eq {a p : R} (h : IsBottDuffinInvertible a p) :
    bottDuffinInverse a p = p * (↑(isBottDuffinInvertible_iff.mp h).unit⁻¹ : R) := by
  rw [bottDuffinInverse_def]; split_ifs; rfl

/-- Default value of `bottDuffinInverse` when `a` is not Bott–Duffin invertible. -/
theorem bottDuffinInverse_eq_zero_of_not {a p : R} (h : ¬ IsBottDuffinInvertible a p) :
    bottDuffinInverse a p = 0 := by
  rw [bottDuffinInverse_def]; split_ifs; rfl

/-- Evaluating `bottDuffinInverse` using any unit witnessing `1 - p + a * p`. -/
theorem bottDuffinInverse_eq_of_unit {a p : R} (u : Rˣ) (hu : (u : R) = 1 - p + a * p) :
    bottDuffinInverse a p = p * (↑u⁻¹ : R) := by
  have h : IsBottDuffinInvertible a p := isBottDuffinInvertible_iff.mpr ⟨u, hu⟩
  rw [h.bottDuffinInverse_eq]
  have heq : (isBottDuffinInvertible_iff.mp h).unit = u :=
    Units.ext ((isBottDuffinInvertible_iff.mp h).unit_spec.trans hu.symm)
  rw [heq]

/-- Bott–Duffin $(p, q)$ inverse predicate: `x = p * x`, `x = x * q`, `x * a * p = p`, and
`q * a * x = q`. -/
def IsBottDuffinPQInverse (a p q x : R) : Prop :=
  x = p * x ∧ x = x * q ∧ x * a * p = p ∧ q * a * x = q

/-- Definitional unfolding of `IsBottDuffinPQInverse`. -/
theorem isBottDuffinPQInverse_def (a p q x : R) :
    IsBottDuffinPQInverse a p q x =
      (x = p * x ∧ x = x * q ∧ x * a * p = p ∧ q * a * x = q) := (rfl)

/-- Unfolding equivalence for `IsBottDuffinPQInverse`. -/
@[simp, grind =]
theorem isBottDuffinPQInverse_iff {a p q x : R} :
    IsBottDuffinPQInverse a p q x ↔
      x = p * x ∧ x = x * q ∧ x * a * p = p ∧ q * a * x = q := Iff.rfl

lemma IsBottDuffinPQInverse.eq_mul_left {a p q x : R} (h : IsBottDuffinPQInverse a p q x) :
    x = p * x := h.1

lemma IsBottDuffinPQInverse.eq_mul_right {a p q x : R} (h : IsBottDuffinPQInverse a p q x) :
    x = x * q := h.2.1

lemma IsBottDuffinPQInverse.mul_mul_left {a p q x : R} (h : IsBottDuffinPQInverse a p q x) :
    x * a * p = p := h.2.2.1

lemma IsBottDuffinPQInverse.mul_mul_right {a p q x : R} (h : IsBottDuffinPQInverse a p q x) :
    q * a * x = q := h.2.2.2

/-- Every Bott–Duffin $(p, q)$ inverse is an outer inverse of `a`. -/
theorem IsBottDuffinPQInverse.isOuterInverse {a p q x : R} (h : IsBottDuffinPQInverse a p q x) :
    IsOuterInverse a x := by
  rw [isOuterInverse_iff]
  calc x * a * x = x * a * (p * x) := by rw [← h.eq_mul_left]
    _ = (x * a * p) * x := by simp only [mul_assoc]
    _ = p * x := by rw [h.mul_mul_left]
    _ = x := h.eq_mul_left.symm

/-- Uniqueness of the Bott–Duffin $(p, q)$ inverse. -/
theorem IsBottDuffinPQInverse.eq {a p q x₁ x₂ : R}
    (h₁ : IsBottDuffinPQInverse a p q x₁) (h₂ : IsBottDuffinPQInverse a p q x₂) :
    x₁ = x₂ := by
  calc x₁ = x₁ * q := h₁.eq_mul_right
    _ = x₁ * (q * a * x₂) := by rw [h₂.mul_mul_right]
    _ = (x₁ * q) * a * x₂ := by simp only [mul_assoc]
    _ = x₁ * a * x₂ := by rw [← h₁.eq_mul_right]
    _ = x₁ * a * (p * x₂) := by rw [← h₂.eq_mul_left]
    _ = (x₁ * a * p) * x₂ := by simp only [mul_assoc]
    _ = p * x₂ := by rw [h₁.mul_mul_left]
    _ = x₂ := h₂.eq_mul_left.symm

/-- For an idempotent `p`, the Bott–Duffin $(p, p)$ inverse coincides with the Bott–Duffin
$p$-inverse. -/
theorem isBottDuffinPQInverse_self_iff {a p x : R} (hp : IsIdempotentElem p) :
    IsBottDuffinPQInverse a p p x ↔
      IsBottDuffinInvertible a p ∧ x = bottDuffinInverse a p := by
  have hp1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.eq, sub_self]
  have hw_sub : (1 - p + a * p) * (1 - p) = 1 - p := by
    rw [add_mul, hp.one_sub.eq, mul_assoc, hp1, mul_zero, add_zero]
  constructor
  · intro h
    obtain ⟨hpx, hxp, hxap, hpax⟩ := isBottDuffinPQInverse_iff.mp h
    let w : R := 1 - p + a * p
    let v : R := 1 - p + x - (1 - p) * a * x
    have h1px : (1 - p) * x = 0 := by rw [sub_mul, one_mul, ← hpx, sub_self]
    have hx1p : x * (1 - p) = 0 := by rw [mul_sub, mul_one, ← hxp, sub_self]
    have hwx : w * x = a * x := by
      dsimp only [w]
      rw [add_mul, h1px, zero_add, mul_assoc, ← hpx]
    have hwv : w * v = 1 := by
      calc w * v = w * (1 - p) + w * x - w * ((1 - p) * a * x) := by
            dsimp only [v]; rw [mul_sub, mul_add]
        _ = (1 - p) + a * x - (1 - p) * a * x := by
            rw [hw_sub, hwx, ← mul_assoc w ((1 - p) * a) x, ← mul_assoc w (1 - p) a, hw_sub]
        _ = (1 - p) + (a * x - (a * x - p * a * x)) := by
            rw [sub_mul, one_mul, sub_mul, add_sub_assoc]
        _ = (1 - p) + p * a * x := by rw [sub_sub_cancel]
        _ = (1 - p) + p := by rw [hpax]
        _ = 1 := sub_add_cancel 1 p
    have hxw : x * w = p := by
      dsimp only [w]
      rw [mul_add, hx1p, zero_add, ← mul_assoc, hxap]
    have hvw : v * w = 1 := by
      calc v * w = (1 - p) * w + x * w - ((1 - p) * a * x) * w := by
            dsimp only [v]; rw [sub_mul, add_mul]
        _ = (1 - p) * (1 - p) + (1 - p) * (a * p) + p - (1 - p) * a * p := by
            rw [mul_add (1 - p), mul_assoc ((1 - p) * a) x w, hxw]
        _ = (1 - p) + (1 - p) * (a * p) + p - (1 - p) * (a * p) := by
            rw [hp.one_sub.eq, mul_assoc (1 - p) a p]
        _ = (1 - p) + p := by abel
        _ = 1 := sub_add_cancel 1 p
    let u : Rˣ := ⟨w, v, hwv, hvw⟩
    refine ⟨isBottDuffinInvertible_iff.mpr ⟨u, rfl⟩, ?_⟩
    rw [bottDuffinInverse_eq_of_unit u rfl]
    change x = p * v
    calc x = 0 + p * x - 0 := by rw [zero_add, sub_zero, ← hpx]
      _ = p * (1 - p) + p * x - (p * (1 - p)) * a * x := by rw [hp1, zero_mul, zero_mul]
      _ = p * (1 - p + x) - p * ((1 - p) * a * x) := by
          rw [mul_add, mul_assoc p (1 - p) a, mul_assoc p ((1 - p) * a) x]
      _ = p * v := by dsimp only [v]; rw [mul_sub]
  · rintro ⟨hu, rfl⟩
    let u : Rˣ := (isBottDuffinInvertible_iff.mp hu).unit
    have hu_eq : (u : R) = 1 - p + a * p := (isBottDuffinInvertible_iff.mp hu).unit_spec
    have hinv_sub : (↑u⁻¹ : R) * (1 - p) = 1 - p := by
      calc (↑u⁻¹ : R) * (1 - p) = (↑u⁻¹ : R) * ((u : R) * (1 - p)) := by rw [hu_eq, hw_sub]
        _ = ((↑u⁻¹ : R) * (u : R)) * (1 - p) := (mul_assoc _ _ _).symm
        _ = 1 - p := by rw [Units.inv_mul, one_mul]
    rw [hu.bottDuffinInverse_eq, isBottDuffinPQInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← mul_assoc, hp.eq]
    · have h0 : p * (↑u⁻¹ : R) * (1 - p) = 0 := by
        rw [mul_assoc, hinv_sub, hp1]
      rw [mul_sub, mul_one, sub_eq_zero] at h0
      exact h0
    · have hap : a * p = (u : R) - (1 - p) := eq_sub_of_add_eq' hu_eq.symm
      calc p * (↑u⁻¹ : R) * a * p = p * ((↑u⁻¹ : R) * (a * p)) := by simp only [mul_assoc]
        _ = p * ((↑u⁻¹ : R) * ((u : R) - (1 - p))) := by rw [hap]
        _ = p * ((↑u⁻¹ : R) * (u : R) - (↑u⁻¹ : R) * (1 - p)) := by rw [mul_sub]
        _ = p * (1 - (1 - p)) := by rw [Units.inv_mul, hinv_sub]
        _ = p * p := by rw [sub_sub_cancel]
        _ = p := hp.eq
    · have hpu : p * (u : R) = p * a * p := by
        rw [hu_eq, mul_add, hp1, zero_add, mul_assoc]
      calc p * a * (p * (↑u⁻¹ : R)) = (p * a * p) * (↑u⁻¹ : R) := by simp only [mul_assoc]
        _ = (p * (u : R)) * (↑u⁻¹ : R) := by rw [← hpu]
        _ = p * ((u : R) * (↑u⁻¹ : R)) := mul_assoc _ _ _
        _ = p := by rw [Units.mul_inv, mul_one]

/-- For idempotents `p, q`, `x` is the image-kernel $(p, q)$ inverse of `a` iff `x` is the
Bott–Duffin $(p, 1 - q)$ inverse of `a`. -/
theorem isImageKernelPQInverse_iff_isBottDuffinPQInverse {a p q x : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    IsImageKernelPQInverse a p q x ↔ IsBottDuffinPQInverse a p (1 - q) x := by
  constructor
  · intro h
    have hx_mem : x ∈ Submodule.span Rᵐᵒᵖ ({p} : Set R) := by
      rw [← h.span_right_eq]; exact Submodule.subset_span rfl
    obtain ⟨r, hr⟩ := mem_span_singleton_right_iff.mp hx_mem
    have hpx : x = p * x := by
      calc x = p * r := hr.symm
        _ = (p * p) * r := by rw [hp.eq]
        _ = p * (p * r) := mul_assoc p p r
        _ = p * x := by rw [hr]
    have hxq0 : x * q = 0 := Ring.mem_rightAnnihilator_iff.mp
      (by rw [h.rightAnnihilator_eq]; exact Submodule.subset_span rfl)
    have hxq : x = x * (1 - q) := by rw [mul_sub, mul_one, hxq0, sub_zero]
    have hp_mem : p ∈ Submodule.span Rᵐᵒᵖ ({x} : Set R) := by
      rw [h.span_right_eq]; exact Submodule.subset_span rfl
    obtain ⟨s, hs⟩ := mem_span_singleton_right_iff.mp hp_mem
    have hxap : x * a * p = p := by
      calc x * a * p = x * a * (x * s) := by rw [← hs]
        _ = (x * a * x) * s := by simp only [mul_assoc]
        _ = x * s := by rw [h.mul_self]
        _ = p := hs
    have h1ax_mem : 1 - a * x ∈ Submodule.span Rᵐᵒᵖ ({q} : Set R) := by
      rw [← h.rightAnnihilator_eq, Ring.mem_rightAnnihilator_iff, mul_sub, mul_one,
        ← mul_assoc, h.mul_self, sub_self]
    obtain ⟨t, ht⟩ := mem_span_singleton_right_iff.mp h1ax_mem
    have h1q_mul : (1 - q) * (1 - a * x) = 0 := by
      rw [← ht, ← mul_assoc, sub_mul, one_mul, hq.eq, sub_self, zero_mul]
    rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at h1q_mul
    exact isBottDuffinPQInverse_iff.mpr ⟨hpx, hxq, hxap, h1q_mul.symm⟩
  · intro h
    obtain ⟨hpx, hxq, hxap, hqax⟩ := isBottDuffinPQInverse_iff.mp h
    have hx_out : IsOuterInverse a x := h.isOuterInverse
    have hspan : Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({p} : Set R) :=
      le_antisymm (span_singleton_right_le_iff.mpr ⟨x, hpx⟩)
        (span_singleton_right_le_iff.mpr ⟨a * p, by rw [← mul_assoc, hxap]⟩)
    have hxq0 : x * q = 0 := by
      rw [mul_sub, mul_one] at hxq
      exact sub_eq_self.mp hxq.symm
    have hrann : Ring.elemRightAnnihilator x = Submodule.span Rᵐᵒᵖ ({q} : Set R) := by
      refine le_antisymm (fun r hr ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ring.mem_rightAnnihilator_iff.mpr hxq0)))
      have hxr : x * r = 0 := Ring.mem_rightAnnihilator_iff.mp hr
      have h1qr : (1 - q) * r = 0 := by
        calc (1 - q) * r = ((1 - q) * a * x) * r := by rw [hqax]
          _ = (1 - q) * a * (x * r) := by simp only [mul_assoc]
          _ = 0 := by rw [hxr, mul_zero]
      rw [sub_mul, one_mul, sub_eq_zero] at h1qr
      exact mem_span_singleton_right_iff.mpr ⟨r, h1qr.symm⟩
    exact isImageKernelPQInverse_iff.mpr ⟨hx_out.eq, hspan, hrann⟩

end ImageKernelAndBottDuffin

/-! ### Djordjević–Wei $(p, q)$ inverse and characterizations -/

section DjordjevicWeiPQInverse

variable {R : Type*} [Ring R]

/-- Djordjević–Wei $(p, q)$ inverse predicate: `x ∈ a{2}`, `x * a = p`, and `a * x = 1 - q`. -/
def IsDjordjevicWeiPQInverse (a p q x : R) : Prop :=
  IsOuterInverse a x ∧ x * a = p ∧ a * x = 1 - q

/-- Definitional unfolding of `IsDjordjevicWeiPQInverse`. -/
theorem isDjordjevicWeiPQInverse_def (a p q x : R) :
    IsDjordjevicWeiPQInverse a p q x = (IsOuterInverse a x ∧ x * a = p ∧ a * x = 1 - q) := (rfl)

/-- Unfolding equivalence for `IsDjordjevicWeiPQInverse`. -/
@[simp, grind =]
theorem isDjordjevicWeiPQInverse_iff {a p q x : R} :
    IsDjordjevicWeiPQInverse a p q x ↔ x * a * x = x ∧ x * a = p ∧ a * x = 1 - q := by
  rw [isDjordjevicWeiPQInverse_def, isOuterInverse_iff]

lemma IsDjordjevicWeiPQInverse.isOuterInverse {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) : IsOuterInverse a x := h.1

lemma IsDjordjevicWeiPQInverse.mul_self {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) : x * a * x = x := h.1.eq

lemma IsDjordjevicWeiPQInverse.mul_left_eq {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) : x * a = p := h.2.1

lemma IsDjordjevicWeiPQInverse.mul_right_eq {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) : a * x = 1 - q := h.2.2

/-- If `x` is a Djordjević–Wei $(p, q)$ inverse of `a`, then `p` is idempotent. -/
theorem IsDjordjevicWeiPQInverse.isIdempotentElem_left {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) : IsIdempotentElem p := by
  rw [← h.mul_left_eq, IsIdempotentElem, ← mul_assoc, h.mul_self]

/-- If `x` is a Djordjević–Wei $(p, q)$ inverse of `a`, then `q` is idempotent. -/
theorem IsDjordjevicWeiPQInverse.isIdempotentElem_right {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) : IsIdempotentElem q := by
  have h1q : IsIdempotentElem (1 - q) := by
    rw [← h.mul_right_eq, IsIdempotentElem, mul_assoc a x (a * x), ← mul_assoc x a x, h.mul_self]
  simpa only [sub_sub_cancel] using h1q.one_sub

/-- Uniqueness of the Djordjević–Wei $(p, q)$ inverse. -/
theorem IsDjordjevicWeiPQInverse.eq {a p q x₁ x₂ : R}
    (h₁ : IsDjordjevicWeiPQInverse a p q x₁) (h₂ : IsDjordjevicWeiPQInverse a p q x₂) :
    x₁ = x₂ := by
  calc x₁ = x₁ * a * x₁ := h₁.mul_self.symm
    _ = p * x₁ := by rw [h₁.mul_left_eq]
    _ = (x₂ * a) * x₁ := by rw [← h₂.mul_left_eq]
    _ = x₂ * (a * x₁) := mul_assoc x₂ a x₁
    _ = x₂ * (1 - q) := by rw [h₁.mul_right_eq]
    _ = x₂ * (a * x₂) := by rw [← h₂.mul_right_eq]
    _ = x₂ * a * x₂ := (mul_assoc x₂ a x₂).symm
    _ = x₂ := h₂.mul_self

/-- Existence of a Djordjević–Wei $(p, q)$ inverse of `a`. -/
def HasDjordjevicWeiPQInverse (a p q : R) : Prop :=
  ∃ x : R, IsDjordjevicWeiPQInverse a p q x

/-- Definitional unfolding of `HasDjordjevicWeiPQInverse`. -/
theorem hasDjordjevicWeiPQInverse_def (a p q : R) :
    HasDjordjevicWeiPQInverse a p q = ∃ x : R, IsDjordjevicWeiPQInverse a p q x := (rfl)

/-- Unfolding equivalence for `HasDjordjevicWeiPQInverse`. -/
@[grind =]
theorem hasDjordjevicWeiPQInverse_iff {a p q : R} :
    HasDjordjevicWeiPQInverse a p q ↔ ∃ x : R, IsDjordjevicWeiPQInverse a p q x := Iff.rfl

lemma IsDjordjevicWeiPQInverse.hasDjordjevicWeiPQInverse {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) : HasDjordjevicWeiPQInverse a p q := ⟨x, h⟩

/-- Chosen Djordjević–Wei $(p, q)$ inverse $a^{(2)}_{p,q}$, defaulting to `0`. -/
noncomputable def djordjevicWeiPQInverse (a p q : R) : R := by
  classical exact if h : HasDjordjevicWeiPQInverse a p q then
    Classical.choose (hasDjordjevicWeiPQInverse_iff.mp h) else 0

/-- Definitional unfolding of `djordjevicWeiPQInverse`. -/
theorem djordjevicWeiPQInverse_def (a p q : R) :
    djordjevicWeiPQInverse a p q =
      (by classical exact if h : HasDjordjevicWeiPQInverse a p q then
        Classical.choose (hasDjordjevicWeiPQInverse_iff.mp h) else 0) := (rfl)

theorem HasDjordjevicWeiPQInverse.djordjevicWeiPQInverse_spec {a p q : R}
    (h : HasDjordjevicWeiPQInverse a p q) :
    IsDjordjevicWeiPQInverse a p q (djordjevicWeiPQInverse a p q) := by
  rw [djordjevicWeiPQInverse_def]; split_ifs
  exact Classical.choose_spec (hasDjordjevicWeiPQInverse_iff.mp h)

theorem djordjevicWeiPQInverse_eq_zero_of_not {a p q : R}
    (h : ¬ HasDjordjevicWeiPQInverse a p q) : djordjevicWeiPQInverse a p q = 0 := by
  rw [djordjevicWeiPQInverse_def]; split_ifs; rfl

theorem IsDjordjevicWeiPQInverse.eq_djordjevicWeiPQInverse {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) : x = djordjevicWeiPQInverse a p q :=
  h.eq h.hasDjordjevicWeiPQInverse.djordjevicWeiPQInverse_spec

theorem HasDjordjevicWeiPQInverse.existsUnique {a p q : R}
    (h : HasDjordjevicWeiPQInverse a p q) : ∃! x : R, IsDjordjevicWeiPQInverse a p q x :=
  ⟨djordjevicWeiPQInverse a p q, h.djordjevicWeiPQInverse_spec,
    fun _ hy ↦ hy.eq_djordjevicWeiPQInverse⟩

/-- Reflexive Djordjević–Wei $(p, q)$ inverse $a^{(1,2)}_{p,q}$: a Djordjević–Wei $(p, q)$
inverse that is also an inner inverse of `a`. -/
def IsDjordjevicWeiReflexivePQInverse (a p q x : R) : Prop :=
  IsDjordjevicWeiPQInverse a p q x ∧ IsInnerInverse a x

/-- Definitional unfolding of `IsDjordjevicWeiReflexivePQInverse`. -/
theorem isDjordjevicWeiReflexivePQInverse_def (a p q x : R) :
    IsDjordjevicWeiReflexivePQInverse a p q x =
      (IsDjordjevicWeiPQInverse a p q x ∧ IsInnerInverse a x) := (rfl)

/-- Unfolding equivalence for `IsDjordjevicWeiReflexivePQInverse`. -/
@[simp, grind =]
theorem isDjordjevicWeiReflexivePQInverse_iff {a p q x : R} :
    IsDjordjevicWeiReflexivePQInverse a p q x ↔
      a * x * a = a ∧ x * a * x = x ∧ x * a = p ∧ a * x = 1 - q := by
  rw [isDjordjevicWeiReflexivePQInverse_def, isDjordjevicWeiPQInverse_iff, isInnerInverse_iff]
  tauto

lemma IsDjordjevicWeiReflexivePQInverse.isDjordjevicWeiPQInverse {a p q x : R}
    (h : IsDjordjevicWeiReflexivePQInverse a p q x) : IsDjordjevicWeiPQInverse a p q x := h.1

lemma IsDjordjevicWeiReflexivePQInverse.isInnerInverse {a p q x : R}
    (h : IsDjordjevicWeiReflexivePQInverse a p q x) : IsInnerInverse a x := h.2

lemma IsDjordjevicWeiReflexivePQInverse.isSemigroupInverse {a p q x : R}
    (h : IsDjordjevicWeiReflexivePQInverse a p q x) : IsSemigroupInverse a x :=
  isSemigroupInverse_iff_inner_outer.mpr ⟨h.isInnerInverse, h.isDjordjevicWeiPQInverse.1⟩

lemma IsDjordjevicWeiReflexivePQInverse.eq {a p q x₁ x₂ : R}
    (h₁ : IsDjordjevicWeiReflexivePQInverse a p q x₁)
    (h₂ : IsDjordjevicWeiReflexivePQInverse a p q x₂) : x₁ = x₂ :=
  h₁.isDjordjevicWeiPQInverse.eq h₂.isDjordjevicWeiPQInverse

/-- Every Djordjević–Wei $(p, q)$ inverse is the prescribed right-ideal outer inverse
$a^{(2)}_{\mathrm{rprin}=p\mathcal{R},\,\mathrm{rann}=q\mathcal{R}}$, with
$\mathrm{rann}(xa) = \mathrm{rann}(p)$ and $ax\mathcal{R} = \mathrm{rann}(q)$. -/
theorem IsDjordjevicWeiPQInverse.isOuterRprinRannInverse {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) :
    IsOuterRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({p} : Set R))
        (Submodule.span Rᵐᵒᵖ ({q} : Set R)) x ∧
      Ring.elemRightAnnihilator (x * a) = Ring.elemRightAnnihilator p ∧
      Submodule.span Rᵐᵒᵖ ({a * x} : Set R) = Ring.elemRightAnnihilator q := by
  have hq := h.isIdempotentElem_right
  obtain ⟨hrann, hspanR, _, _⟩ := h.isOuterInverse.ideal_annihilator_eqs
  refine ⟨isOuterRprinRannInverse_iff.mpr ⟨h.mul_self, ?_, ?_⟩, ?_, ?_⟩
  · rw [← hspanR, h.mul_left_eq]
  · rw [← hrann, h.mul_right_eq, hq.rightAnnihilator_one_sub_eq_span]
  · rw [h.mul_left_eq]
  · rw [h.mul_right_eq, hq.rightAnnihilator_eq_span_one_sub]

/-- Every Djordjević–Wei $(p, q)$ inverse is an image-kernel $(p, q)$ inverse. -/
theorem IsDjordjevicWeiPQInverse.isImageKernelPQInverse {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) : IsImageKernelPQInverse a p q x :=
  h.isOuterRprinRannInverse.1

/-- Every Djordjević–Wei $(p, q)$ inverse is the prescribed left-ideal outer inverse
$a^{(2)}_{\mathrm{lprin}=\mathrm{lann}(q),\,\mathrm{lann}=\mathrm{lann}(p)}$, with
$\mathcal{R}xa = \mathcal{R}p$ and $\mathrm{lann}(ax) = \mathcal{R}q$. -/
theorem IsDjordjevicWeiPQInverse.isOuterLprinLannInverse {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) :
    IsOuterLprinLannInverse a (Ring.elemLeftAnnihilator q) (Ring.elemLeftAnnihilator p) x ∧
      Submodule.span R ({x * a} : Set R) = Submodule.span R ({p} : Set R) ∧
      Ring.elemLeftAnnihilator (a * x) = Submodule.span R ({q} : Set R) := by
  have hq := h.isIdempotentElem_right
  obtain ⟨_, _, hspanL, hlann⟩ := h.isOuterInverse.ideal_annihilator_eqs
  refine ⟨isOuterLprinLannInverse_iff.mpr ⟨h.mul_self, ?_, ?_⟩, ?_, ?_⟩
  · rw [← hspanL, h.mul_right_eq, hq.leftAnnihilator_eq_span_one_sub]
  · rw [← hlann, h.mul_left_eq]
  · rw [h.mul_left_eq]
  · rw [h.mul_right_eq, hq.leftAnnihilator_one_sub_eq_span]

/-- Equivalence `(1 - q) * a = (1 - q) * a * p ↔ a * (1 - p) = q * a * (1 - p)`. -/
theorem one_sub_mul_eq_iff_mul_one_sub_eq (a p q : R) :
    (1 - q) * a = (1 - q) * a * p ↔ a * (1 - p) = q * a * (1 - p) := by
  rw [sub_mul, one_mul, sub_mul, mul_sub, mul_one, mul_sub, mul_one]
  constructor <;> intro h
  · rw [sub_eq_iff_eq_add] at h ⊢
    calc a = a * p - q * a * p + q * a := h
      _ = q * a - q * a * p + a * p := by abel
  · rw [sub_eq_iff_eq_add] at h ⊢
    calc a = q * a - q * a * p + a * p := h
      _ = a * p - q * a * p + q * a := by abel

/-- Implication from `a * (1 - p) = q * a * (1 - p)` to `a * (1 - p) * R ≤ q * R`. -/
theorem span_right_mul_one_sub_le_of_eq {a p q : R} (h : a * (1 - p) = q * a * (1 - p)) :
    Submodule.span Rᵐᵒᵖ ({a * (1 - p)} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({q} : Set R) :=
  span_singleton_right_le_iff.mpr ⟨a * (1 - p), by rw [← mul_assoc, ← h]⟩

/-- For a Djordjević–Wei $(p, q)$ inverse, $\mathrm{rann}(p) = \varphi_a^{-1}(q\mathcal{R})$. -/
theorem IsDjordjevicWeiPQInverse.rightAnnihilator_eq_preimage {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) :
    Ring.elemRightAnnihilator p =
      preimageMulLeftRightIdeal a (Submodule.span Rᵐᵒᵖ ({q} : Set R)) := by
  have hproj1 := h.isOuterRprinRannInverse.1.eqProjector_mulLeft.2
  rw [h.mul_left_eq] at hproj1
  have hproj2 := (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem h.isIdempotentElem_left).1
  exact rightIdeal_eq_of_toAddSubgroup_eq (hproj2.eq_range_ker hproj1).2

/-- For a Djordjević–Wei $(p, q)$ inverse,
$\mathcal{R}q = {}_a\varphi^{-1}(\mathrm{lann}(p))$. -/
theorem IsDjordjevicWeiPQInverse.span_left_eq_preimage {a p q x : R}
    (h : IsDjordjevicWeiPQInverse a p q x) :
    Submodule.span R ({q} : Set R) =
      preimageMulRightLeftIdeal a (Ring.elemLeftAnnihilator p) := by
  have hq := h.isIdempotentElem_right
  have hproj1 := h.isOuterLprinLannInverse.1.eqProjector_mulRight.2
  rw [h.mul_right_eq] at hproj1
  have hproj2 := (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hq.one_sub).2
  rw [hq.leftAnnihilator_one_sub_eq_span] at hproj2
  exact leftIdeal_eq_of_toAddSubgroup_eq (hproj2.eq_range_ker hproj1).2

/-- Four-way characterization of the Djordjević–Wei $(p, q)$ inverse for idempotents `p, q`. -/
theorem isDjordjevicWeiPQInverse_tfae (a x : R) {p q : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    List.TFAE
      [IsDjordjevicWeiPQInverse a p q x,
       Submodule.span Rᵐᵒᵖ ({a * (1 - p)} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({q} : Set R) ∧
         x * a * p = p ∧ 1 - q = a * x ∧ x * q = 0,
       Submodule.span R ({q * a} : Set R) ≤ Submodule.span R ({1 - p} : Set R) ∧
         p = x * a ∧ p * x = x ∧ (1 - q) * a * x = 1 - q,
       IsOuterInverse a x ∧
         ((Submodule.span Rᵐᵒᵖ ({x * a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({p} : Set R) ∧
             Ring.elemRightAnnihilator (x * a) ≤ Ring.elemRightAnnihilator p) ∨
           (Submodule.span Rᵐᵒᵖ ({p} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({x * a} : Set R) ∧
             Ring.elemRightAnnihilator p ≤ Ring.elemRightAnnihilator (x * a))) ∧
         ((Submodule.span Rᵐᵒᵖ ({a * x} : Set R) ≤ Ring.elemRightAnnihilator q ∧
             Ring.elemRightAnnihilator (a * x) ≤ Submodule.span Rᵐᵒᵖ ({q} : Set R)) ∨
           (Ring.elemRightAnnihilator q ≤ Submodule.span Rᵐᵒᵖ ({a * x} : Set R) ∧
             Submodule.span Rᵐᵒᵖ ({q} : Set R) ≤ Ring.elemRightAnnihilator (a * x)))] := by
  tfae_have 1 → 2 := by
    intro h
    have hrann_pre := h.rightAnnihilator_eq_preimage
    have h1p_mem : 1 - p ∈ preimageMulLeftRightIdeal a (Submodule.span Rᵐᵒᵖ ({q} : Set R)) := by
      rw [← hrann_pre, hp.rightAnnihilator_eq_span_one_sub]
      exact Submodule.subset_span rfl
    have hle : Submodule.span Rᵐᵒᵖ ({a * (1 - p)} : Set R) ≤
        Submodule.span Rᵐᵒᵖ ({q} : Set R) := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact mem_preimageMulLeftRightIdeal_iff.mp h1p_mem
    refine ⟨hle, by rw [h.mul_left_eq, hp.eq], h.mul_right_eq.symm, ?_⟩
    calc x * q = x * (1 - (1 - q)) := by rw [sub_sub_cancel]
      _ = x * (1 - a * x) := by rw [← h.mul_right_eq]
      _ = x - x * a * x := by rw [mul_sub, mul_one, mul_assoc]
      _ = 0 := by rw [h.mul_self, sub_self]
  tfae_have 1 → 3 := by
    intro h
    have hspan_pre := h.span_left_eq_preimage
    have hq_mem : q ∈ preimageMulRightLeftIdeal a (Ring.elemLeftAnnihilator p) := by
      rw [← hspan_pre]; exact Submodule.subset_span rfl
    have hle : Submodule.span R ({q * a} : Set R) ≤ Submodule.span R ({1 - p} : Set R) := by
      rw [← hp.leftAnnihilator_eq_span_one_sub, Submodule.span_singleton_le_iff_mem]
      exact mem_preimageMulRightLeftIdeal_iff.mp hq_mem
    refine ⟨hle, h.mul_left_eq.symm, by rw [← h.mul_left_eq, h.mul_self], ?_⟩
    rw [mul_assoc, h.mul_right_eq, hq.one_sub.eq]
  tfae_have 2 → 1 := by
    rintro ⟨hle, hxap, hax, hxq⟩
    have hxax : x * a * x = x := by
      rw [mul_assoc, ← hax, mul_sub, mul_one, hxq, sub_zero]
    obtain ⟨r, hr⟩ := span_singleton_right_le_iff.mp hle
    have hxa1p : x * a * (1 - p) = 0 := by
      rw [mul_assoc, hr, ← mul_assoc, hxq, zero_mul]
    rw [mul_sub, mul_one, sub_eq_zero] at hxa1p
    exact isDjordjevicWeiPQInverse_iff.mpr ⟨hxax, hxa1p.trans hxap, hax.symm⟩
  tfae_have 3 → 1 := by
    rintro ⟨hle, hxa, hpx, hqax⟩
    have hxax : x * a * x = x := by rw [← hxa, hpx]
    obtain ⟨r, hr⟩ := span_singleton_left_le_iff.mp hle
    have hqax0 : q * a * x = 0 := by
      rw [hr, mul_assoc, sub_mul, one_mul, hpx, sub_self, mul_zero]
    have hax : a * x = 1 - q := by
      rw [sub_mul, one_mul, sub_mul, hqax0, sub_zero] at hqax
      exact hqax
    exact isDjordjevicWeiPQInverse_iff.mpr ⟨hxax, hxa.symm, hax⟩
  tfae_have 1 → 4 := by
    intro h
    refine ⟨h.isOuterInverse, Or.inl ?_, Or.inl ?_⟩
    · rw [h.mul_left_eq]; exact ⟨le_rfl, le_rfl⟩
    · rw [h.mul_right_eq, hq.rightAnnihilator_eq_span_one_sub,
        hq.rightAnnihilator_one_sub_eq_span]
      exact ⟨le_rfl, le_rfl⟩
  tfae_have 4 → 1 := by
    rintro ⟨hx_out, hp_ord, hq_ord⟩
    have hxa_id : IsIdempotentElem (x * a) := by
      rw [IsIdempotentElem, ← mul_assoc (x * a) x a, hx_out.eq]
    have hax_id : IsIdempotentElem (a * x) := by
      rw [IsIdempotentElem, mul_assoc a x (a * x), ← mul_assoc x a x, hx_out.eq]
    have hxa : x * a = p := hp_ord.elim
      (fun h ↦ (isIdempotentElem_eq_iff hp hxa_id).mpr h)
      (fun h ↦ ((isIdempotentElem_eq_iff hxa_id hp).mpr h).symm)
    have hax : a * x = 1 - q := by
      rw [hq.rightAnnihilator_eq_span_one_sub, ← hq.rightAnnihilator_one_sub_eq_span] at hq_ord
      exact hq_ord.elim
        (fun h ↦ (isIdempotentElem_eq_iff hq.one_sub hax_id).mpr h)
        (fun h ↦ ((isIdempotentElem_eq_iff hax_id hq.one_sub).mpr h).symm)
    exact isDjordjevicWeiPQInverse_iff.mpr ⟨hx_out.eq, hxa, hax⟩
  tfae_finish

end DjordjevicWeiPQInverse

/-! ### Kantún-Montiel remark and prescribed-ideal characterization -/

section KantunMontielAndPrescribed

variable {R : Type*} [Ring R]

/-- If `x` is the image-kernel $(p, q)$ inverse of `a` for idempotents `p, q`, then `p * x * a`
and `q * (1 - a * x)` are idempotent and `x` is the Djordjević–Wei `(p * x * a, q * (1 - a * x))`
inverse of `a`. -/
theorem IsImageKernelPQInverse.isDjordjevicWeiPQInverse {a p q x : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h : IsImageKernelPQInverse a p q x) :
    IsIdempotentElem (p * x * a) ∧ IsIdempotentElem (q * (1 - a * x)) ∧
      IsDjordjevicWeiPQInverse a (p * x * a) (q * (1 - a * x)) x := by
  obtain ⟨hpx, _, _, hqax⟩ := (isImageKernelPQInverse_iff_isBottDuffinPQInverse hp hq).mp h
  have hpxa : p * x * a = x * a := by rw [← hpx]
  have hq1ax : q * (1 - a * x) = 1 - a * x := by
    have h0 : (1 - q) * (1 - a * x) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hqax, sub_self]
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm
  have hdw : IsDjordjevicWeiPQInverse a (p * x * a) (q * (1 - a * x)) x := by
    rw [isDjordjevicWeiPQInverse_iff, hpxa, hq1ax, sub_sub_cancel]
    exact ⟨h.mul_self, rfl, rfl⟩
  exact ⟨hdw.isIdempotentElem_left, hdw.isIdempotentElem_right, hdw⟩

/-- Three-way characterization of the Djordjević–Wei $(p, q)$ inverse via prescribed outer
inverses, ideal images, and ideal preimages. -/
theorem isDjordjevicWeiPQInverse_prescribed_tfae (a x : R) {p q : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    List.TFAE
      [IsDjordjevicWeiPQInverse a p q x,
       IsImageKernelPQInverse a p q x ∧
         leftMulRightIdeal a (Submodule.span Rᵐᵒᵖ ({p} : Set R)) =
           Submodule.span Rᵐᵒᵖ ({1 - q} : Set R) ∧
         preimageMulLeftRightIdeal a (Submodule.span Rᵐᵒᵖ ({q} : Set R)) =
           Submodule.span Rᵐᵒᵖ ({1 - p} : Set R),
       IsOuterLprinLannInverse a (Ring.elemLeftAnnihilator q) (Ring.elemLeftAnnihilator p) x ∧
         rightMulLeftIdeal (Submodule.span R ({1 - q} : Set R)) a =
           Submodule.span R ({p} : Set R) ∧
         preimageMulRightLeftIdeal a (Submodule.span R ({1 - p} : Set R)) =
           Submodule.span R ({q} : Set R)] := by
  tfae_have 1 → 2 := by
    intro h
    have hIK := h.isImageKernelPQInverse
    have hproj1 := hIK.isOuterRprinRannInverse.eqProjector_mulLeft.1
    rw [h.mul_right_eq] at hproj1
    have hproj2 := (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hq.one_sub).1
    have him : leftMulRightIdeal a (Submodule.span Rᵐᵒᵖ ({p} : Set R)) =
        Submodule.span Rᵐᵒᵖ ({1 - q} : Set R) :=
      rightIdeal_eq_of_toAddSubgroup_eq (hproj1.eq_range_ker hproj2).1
    have hpre : preimageMulLeftRightIdeal a (Submodule.span Rᵐᵒᵖ ({q} : Set R)) =
        Submodule.span Rᵐᵒᵖ ({1 - p} : Set R) :=
      h.rightAnnihilator_eq_preimage.symm.trans hp.rightAnnihilator_eq_span_one_sub
    exact ⟨hIK, him, hpre⟩
  tfae_have 2 → 1 := by
    rintro ⟨hIK, him, hpre⟩
    obtain ⟨haxP, hxaP⟩ := hIK.isOuterRprinRannInverse.eqProjector_mulLeft
    rw [him, ← hq.rightAnnihilator_one_sub_eq_span] at haxP
    have hqP := (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hq.one_sub).1
    have hax : a * x = 1 - q := by
      simpa only [AddMonoidHom.coe_mulLeft, mul_one] using
        DFunLike.congr_fun ((haxP.eq hqP.isCompl).trans (hqP.eq hqP.isCompl).symm) 1
    rw [hpre, ← hp.rightAnnihilator_eq_span_one_sub] at hxaP
    have hpP := (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hp).1
    have hxa : x * a = p := by
      simpa only [AddMonoidHom.coe_mulLeft, mul_one] using
        DFunLike.congr_fun ((hxaP.eq hpP.isCompl).trans (hpP.eq hpP.isCompl).symm) 1
    exact isDjordjevicWeiPQInverse_iff.mpr ⟨hIK.mul_self, hxa, hax⟩
  tfae_have 1 → 3 := by
    intro h
    have hOL := h.isOuterLprinLannInverse.1
    have hproj1 := hOL.eqProjector_mulRight.1
    rw [h.mul_left_eq, hq.leftAnnihilator_eq_span_one_sub] at hproj1
    have hproj2 := (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hp).2
    have him : rightMulLeftIdeal (Submodule.span R ({1 - q} : Set R)) a =
        Submodule.span R ({p} : Set R) :=
      leftIdeal_eq_of_toAddSubgroup_eq (hproj1.eq_range_ker hproj2).1
    have hpre : preimageMulRightLeftIdeal a (Submodule.span R ({1 - p} : Set R)) =
        Submodule.span R ({q} : Set R) := by
      rw [← hp.leftAnnihilator_eq_span_one_sub]
      exact h.span_left_eq_preimage.symm
    exact ⟨hOL, him, hpre⟩
  tfae_have 3 → 1 := by
    rintro ⟨hOL, him, hpre⟩
    obtain ⟨hxaP, haxP⟩ := hOL.eqProjector_mulRight
    rw [hq.leftAnnihilator_eq_span_one_sub, him] at hxaP
    have hpP := (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hp).2
    have hxa : x * a = p := by
      simpa only [AddMonoidHom.mulRight_apply, one_mul] using
        DFunLike.congr_fun ((hxaP.eq hpP.isCompl).trans (hpP.eq hpP.isCompl).symm) 1
    rw [hq.leftAnnihilator_eq_span_one_sub, hp.leftAnnihilator_eq_span_one_sub, hpre,
      ← hq.leftAnnihilator_one_sub_eq_span] at haxP
    have hqP := (mulLeft_and_mulRight_eqProjector_of_isIdempotentElem hq.one_sub).2
    have hax : a * x = 1 - q := by
      simpa only [AddMonoidHom.mulRight_apply, one_mul] using
        DFunLike.congr_fun ((haxP.eq hqP.isCompl).trans (hqP.eq hqP.isCompl).symm) 1
    exact isDjordjevicWeiPQInverse_iff.mpr ⟨hOL.mul_self, hxa, hax⟩
  tfae_finish

end KantunMontielAndPrescribed

/-! ### Classical generalized inverses as Djordjević–Wei $(p, q)$ inverses -/

section ExamplesAndExistence

variable {R : Type*} [Ring R]

/-- A Drazin inverse `d` of `a` (of index `≤ l`) is the Djordjević–Wei `(a * d, 1 - a * d)`
inverse of `a`, with both `a * d` and `1 - a * d` idempotent. -/
theorem IsDrazinInverseOf.isDjordjevicWeiPQInverse {a d : R} {l : ℕ}
    (h : IsDrazinInverseOf a d l) :
    IsIdempotentElem (a * d) ∧ IsIdempotentElem (1 - a * d) ∧
      IsDjordjevicWeiPQInverse a (a * d) (1 - a * d) d := by
  have hdw : IsDjordjevicWeiPQInverse a (a * d) (1 - a * d) d :=
    isDjordjevicWeiPQInverse_iff.mpr ⟨h.mul_self, h.commute.eq.symm, (sub_sub_cancel 1 _).symm⟩
  exact ⟨hdw.isIdempotentElem_left, hdw.isIdempotentElem_right, hdw⟩

/-- Canonical `drazinInverse` form of `IsDrazinInverseOf.isDjordjevicWeiPQInverse`
(`main.tex:2778–2779`): for any Drazin-invertible element `a`, `drazinInverse a` is the
Djordjević–Wei `(a * drazinInverse a, 1 - a * drazinInverse a)` inverse of `a`. -/
theorem IsDrazinInvertible.isDjordjevicWeiPQInverse {a : R} (ha : IsDrazinInvertible a) :
    IsIdempotentElem (a * drazinInverse a) ∧ IsIdempotentElem (1 - a * drazinInverse a) ∧
      IsDjordjevicWeiPQInverse a (a * drazinInverse a) (1 - a * drazinInverse a)
        (drazinInverse a) :=
  IsDrazinInverseOf.isDjordjevicWeiPQInverse ha.isDrazinInverseOf_posDrazinIndex

/-- In a $\ast$-ring, a Moore–Penrose inverse `x` of `a` is the reflexive Djordjević–Wei
`(x * a, 1 - a * x)` inverse of `a`. -/
theorem StarRing.IsMoorePenroseInverse.isDjordjevicWeiReflexivePQInverse [StarRing R] {a x : R}
    (h : StarRing.IsMoorePenroseInverse a x) :
    IsDjordjevicWeiReflexivePQInverse a (x * a) (1 - a * x) x := by
  obtain ⟨h1, h2, _, _⟩ := StarRing.isMoorePenroseInverse_iff.mp h
  exact isDjordjevicWeiReflexivePQInverse_iff.mpr ⟨h1, h2, rfl, (sub_sub_cancel 1 _).symm⟩

/-- In a $\ast$-ring, a core inverse `x` of `a` is the reflexive Djordjević–Wei
`(x * a, 1 - a * x)` inverse of `a`. -/
theorem StarRing.IsCoreInverseOf.isDjordjevicWeiReflexivePQInverse [StarRing R] {a x : R}
    (h : StarRing.IsCoreInverseOf a x) :
    IsDjordjevicWeiReflexivePQInverse a (x * a) (1 - a * x) x := by
  obtain ⟨h1, h2, _, _, _⟩ := StarRing.isCoreInverseOf_iff.mp h
  exact isDjordjevicWeiReflexivePQInverse_iff.mpr ⟨h1, h2, rfl, (sub_sub_cancel 1 _).symm⟩

/-- In a $\ast$-ring, a dual core inverse `x` of `a` is the reflexive Djordjević–Wei
`(x * a, 1 - a * x)` inverse of `a`. -/
theorem StarRing.IsDualCoreInverseOf.isDjordjevicWeiReflexivePQInverse [StarRing R] {a x : R}
    (h : StarRing.IsDualCoreInverseOf a x) :
    IsDjordjevicWeiReflexivePQInverse a (x * a) (1 - a * x) x := by
  obtain ⟨h1, h2, _, _, _⟩ := StarRing.isDualCoreInverseOf_iff.mp h
  exact isDjordjevicWeiReflexivePQInverse_iff.mpr ⟨h1, h2, rfl, (sub_sub_cancel 1 _).symm⟩

/-- Four-way characterization of the existence of a `{1,2}`-inverse via idempotent ideal and
annihilator representations. -/
theorem exists_isSemigroupInverse_tfae (a : R) :
    List.TFAE
      [∃ x : R, IsSemigroupInverse a x,
       ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
         Ring.elemRightAnnihilator a = Ring.elemRightAnnihilator p ∧
         Submodule.span Rᵐᵒᵖ ({a} : Set R) = Submodule.span Rᵐᵒᵖ ({q} : Set R),
       ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
         Submodule.span R ({a} : Set R) = Submodule.span R ({p} : Set R) ∧
         Ring.elemLeftAnnihilator a = Ring.elemLeftAnnihilator q,
       ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧
         Submodule.span R ({a} : Set R) = Submodule.span R ({p} : Set R) ∧
         Submodule.span Rᵐᵒᵖ ({a} : Set R) = Submodule.span Rᵐᵒᵖ ({q} : Set R)] := by
  tfae_have 1 → 2 := by
    rintro ⟨x, hx⟩
    have hxa := (eqProjector_mulLeft_iff.mp
      (isSemigroupInverse_iff_eqProjector_mulLeft_swap.mp hx))
    have hax := (eqProjector_mulLeft_iff.mp
      (isSemigroupInverse_iff_eqProjector_mulLeft_mul.mp hx))
    refine ⟨x * a, a * x, hxa.1, hax.1,
      (rightIdeal_eq_of_toAddSubgroup_eq hxa.2.2).symm,
      (rightIdeal_eq_of_toAddSubgroup_eq hax.2.1).symm⟩
  tfae_have 1 → 3 := by
    rintro ⟨x, hx⟩
    have hxa := (eqProjector_mulRight_iff.mp
      (isSemigroupInverse_iff_eqProjector_mulRight_swap.mp hx))
    have hax := (eqProjector_mulRight_iff.mp
      (isSemigroupInverse_iff_eqProjector_mulRight_mul.mp hx))
    refine ⟨x * a, a * x, hxa.1, hax.1,
      (leftIdeal_eq_of_toAddSubgroup_eq hxa.2.1).symm,
      (leftIdeal_eq_of_toAddSubgroup_eq hax.2.2).symm⟩
  tfae_have 1 → 4 := by
    rintro ⟨x, hx⟩
    have hxa := (eqProjector_mulRight_iff.mp
      (isSemigroupInverse_iff_eqProjector_mulRight_swap.mp hx))
    have hax := (eqProjector_mulLeft_iff.mp
      (isSemigroupInverse_iff_eqProjector_mulLeft_mul.mp hx))
    refine ⟨x * a, a * x, hxa.1, hax.1,
      (leftIdeal_eq_of_toAddSubgroup_eq hxa.2.1).symm,
      (rightIdeal_eq_of_toAddSubgroup_eq hax.2.1).symm⟩
  tfae_have 2 → 1 := by
    rintro ⟨p, q, hp, hq, hann, hspan⟩
    have hpCompl : IsCompl (Submodule.span Rᵐᵒᵖ ({p} : Set R)) (Ring.elemRightAnnihilator a) := by
      rw [hann]; exact hp.isCompl_span_right_rightAnnihilator
    have hqCompl : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)) (Ring.elemRightAnnihilator q) := by
      rw [hspan]; exact hq.isCompl_span_right_rightAnnihilator
    obtain ⟨x, hx⟩ := hasReflexiveRprinRannInverse_iff.mp
      (((hasReflexiveRprinRannInverse_tfae a (Submodule.span Rᵐᵒᵖ ({p} : Set R))
        (Ring.elemRightAnnihilator q)).out 2 1).mp (And.intro hqCompl hpCompl))
    exact ⟨x, (isReflexiveRprinRannInverse_iff.mp hx).1⟩
  tfae_have 3 → 1 := by
    rintro ⟨p, q, hp, hq, hspan, hann⟩
    have hpCompl : IsCompl (Submodule.span R ({a} : Set R)) (Ring.elemLeftAnnihilator p) := by
      rw [hspan]; exact hp.isCompl_span_left_leftAnnihilator
    have hqCompl : IsCompl (Submodule.span R ({q} : Set R)) (Ring.elemLeftAnnihilator a) := by
      rw [hann]; exact hq.isCompl_span_left_leftAnnihilator
    obtain ⟨x, hx⟩ := hasReflexiveLprinLannInverse_iff.mp
      (((hasReflexiveLprinLannInverse_tfae a (Submodule.span R ({q} : Set R))
        (Ring.elemLeftAnnihilator p)).out 2 1).mp (And.intro hpCompl hqCompl))
    exact ⟨x, (isReflexiveLprinLannInverse_iff.mp hx).1⟩
  tfae_have 4 → 1 := by
    rintro ⟨p, q, hp, hq, hspanL, hspanR⟩
    have hR1 : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R))
        (Ring.rightAnnihilator (Submodule.span R ({q} : Set R) : Set R)) := by
      rw [hspanR, rightAnnihilator_span_singleton_left]
      exact hq.isCompl_span_right_rightAnnihilator
    have hR2 : IsCompl (Submodule.span Rᵐᵒᵖ ({p} : Set R)) (Ring.elemRightAnnihilator a) := by
      rw [rightAnnihilator_eq_of_span_left_eq hspanL]
      exact hp.isCompl_span_right_rightAnnihilator
    have hL1 : IsCompl (Submodule.span R ({a} : Set R))
        (Ring.leftAnnihilator (Submodule.span Rᵐᵒᵖ ({p} : Set R) : Set R)) := by
      rw [hspanL, leftAnnihilator_span_singleton_right]
      exact hp.isCompl_span_left_leftAnnihilator
    have hL2 : IsCompl (Submodule.span R ({q} : Set R)) (Ring.elemLeftAnnihilator a) := by
      rw [leftAnnihilator_eq_of_span_right_eq hspanR]
      exact hq.isCompl_span_left_leftAnnihilator
    obtain ⟨x, hx⟩ := hasReflexiveRprinLprinInverse_iff.mp
      (((hasReflexiveRprinLprinInverse_tfae a (Submodule.span Rᵐᵒᵖ ({p} : Set R))
        (Submodule.span R ({q} : Set R))).out 2 1).mp
          (And.intro hR1 (And.intro hR2 (And.intro hL1 hL2))))
    exact ⟨x, (isReflexiveRprinLprinInverse_iff.mp hx).1⟩
  tfae_finish

end ExamplesAndExistence

end Papers.arxiv_2304_06149
