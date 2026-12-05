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

public import Papers.arxiv_2304_06149.OrthogonalAndCoreClasses
public import Papers.arxiv_2304_06149.ReflexivePrescribedExpressions

/-!
# Weighted $(e,f)$ Moore–Penrose, $e$-Core, and $f$-Dual Core Inverses

Sections 7.2.1–7.2.2 (`main.tex:2091–2247`) of Morillas (*Generalized inverses, ideals, and
projectors in rings*, `arXiv:2304.06149v4`) under standard Lean axioms.

## Main declarations & source correspondence (`arXiv:2304.06149v4`, `main.tex:2091–2247`)

- **Section 7.2.1 — The $(e,f)$ Moore–Penrose inverse (`2091–2153`)**:
  - `IsWeightedMPInverse`, `HasWeightedMPInverse`, `weightedMPInverse`, uniqueness, and
    `e = f = 1` specialization (`isWeightedMPInverse_one_one_iff_isMoorePenroseInverse`,
    `weightedMPInverse_one_one`).
  - Inner-inverse consequences (`2099–2100`): `IsWeightedMPInverse.isInnerInverse_mul_left_inv`,
    `IsWeightedMPInverse.isInnerInverse_mul_right_inv`.
  - Four prescribed `{1,2}`-inverse characterizations (`2102–2109`):
    `isWeightedMPInverse_iff_isReflexive{RprinRann,LprinLann,RprinLprin,RannLann}Inverse` and
    chosen-witness equalities `HasWeightedMPInverse.weightedMPInverse_eq_reflexive*Inverse`.
  - `4 × 4` projector and inclusion characterization (`2117–2143`, `(E efMPI 1p)–(4p)` and
    `(E efMPI 1a)–(4a)`): `isWeightedMPInverse_iff_projector_and_inclusion`, plus the `e = f = 1`
    specialization `isMoorePenroseInverse_iff_projector_and_inclusion` (`2143–2148`).
- **Section 7.2.2 — The $e$-core and $f$-dual core inverses (`2157–2247`)**:
  - `IsECoreInverse`, `HasECoreInverse`, `eCoreInverse`, `IsFDualCoreInverse`,
    `HasFDualCoreInverse`, `fDualCoreInverse`, uniqueness, and `e = 1` / `f = 1` specializations
    (`isECoreInverse_one_iff_isCoreInverseOf`, `eCoreInverse_one`,
    `isFDualCoreInverse_one_iff_isDualCoreInverseOf`, `fDualCoreInverse_one`).
  - `{1,2}`-inverse property (Mosić–Deng–Ma 2018 Theorems 2.1–2.2, `2171–2172`):
    `IsECoreInverse.isOuterInverse`, `IsECoreInverse.isSemigroupInverse`,
    `IsFDualCoreInverse.isOuterInverse`, `IsFDualCoreInverse.isSemigroupInverse`.
  - Prescribed `{1,2}`-inverse characterizations (`2174–2186`):
    `isECoreInverse_iff_isReflexive*Inverse`, `isFDualCoreInverse_iff_isReflexive*Inverse`, and
    chosen-witness equalities.
  - `4 × 4` projector and inclusion characterizations (`2186–2247`, `(E eCI 1p)–(4p)` ×
    `(E eCI 1a)–(4a)` and `(E fDCI 1p)–(4p)` × `(E fDCI 1a)–(4a)`):
    `isECoreInverse_iff_projector_and_inclusion`,
    `isFDualCoreInverse_iff_projector_and_inclusion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_06149

open AddMonoidHom (mulLeft mulRight)
open Ring (elemLeftAnnihilator elemRightAnnihilator)

/-! ### Private algebraic helpers for weighted star-inverses -/

section WeightedStarHelpers

variable {R : Type*} [Ring R] [StarRing R]

private lemma isSelfAdjoint_units_inv {e : Rˣ} (he : IsSelfAdjoint (e : R)) :
    IsSelfAdjoint ((e⁻¹ : Rˣ) : R) := by
  have h1 : star ((e⁻¹ : Rˣ) : R) * (e : R) = 1 := by
    rw [← he.star_eq, ← star_mul, e.mul_inv, star_one]
  calc star ((e⁻¹ : Rˣ) : R) = star ((e⁻¹ : Rˣ) : R) * ((e : R) * ((e⁻¹ : Rˣ) : R)) := by
        rw [e.mul_inv, mul_one]
    _ = (star ((e⁻¹ : Rˣ) : R) * (e : R)) * ((e⁻¹ : Rˣ) : R) := (mul_assoc _ _ _).symm
    _ = ((e⁻¹ : Rˣ) : R) := by rw [h1, one_mul]

omit [StarRing R] in
private lemma rightIdeal_eq_of_add {S T : Submodule Rᵐᵒᵖ R}
    (h : S.toAddSubgroup = T.toAddSubgroup) : S = T := by
  ext r; exact SetLike.ext_iff.mp h r

omit [StarRing R] in
private lemma leftIdeal_eq_of_add {S T : Submodule R R}
    (h : S.toAddSubgroup = T.toAddSubgroup) : S = T := by
  ext r; exact SetLike.ext_iff.mp h r

private lemma weighted_oneThree_rann {a x : R} {e : Rˣ} (he : IsSelfAdjoint (e : R))
    (hx : IsInnerInverse a x) (hs : IsSelfAdjoint ((e : R) * a * x)) :
    elemRightAnnihilator (a * x) = elemRightAnnihilator (star a * (e : R)) := by
  have hmul : (e : R) * (a * x) = star x * (star a * (e : R)) := by
    have hst : star ((e : R) * a * x) = (e : R) * a * x := hs.star_eq
    rw [star_mul, star_mul, he.star_eq] at hst
    simpa only [mul_assoc] using hst.symm
  ext r
  simp only [Ring.mem_rightAnnihilator_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : star x * (star a * (e : R)) * r = 0 := by
      rw [← hmul, mul_assoc, h, mul_zero]
    have h2 : star a * star x * star a = star a := by
      simpa only [star_mul, mul_assoc] using congrArg star hx.eq
    calc star a * (e : R) * r = (star a * star x * star a) * (e : R) * r := by rw [h2]
      _ = star a * (star x * (star a * (e : R)) * r) := by simp only [mul_assoc]
      _ = 0 := by rw [h1, mul_zero]
  · have h1 : (e : R) * (a * x * r) = 0 := by
      calc (e : R) * (a * x * r) = (e : R) * (a * x) * r := (mul_assoc _ _ _).symm
        _ = star x * (star a * (e : R) * r) := by rw [hmul]; simp only [mul_assoc]
        _ = 0 := by rw [h, mul_zero]
    calc a * x * r = ((e⁻¹ : Rˣ) : R) * ((e : R) * (a * x * r)) := by
          rw [← mul_assoc, e.inv_mul, one_mul]
      _ = 0 := by rw [h1, mul_zero]

private lemma weighted_oneThree_lprin {a x : R} {e : Rˣ} (he : IsSelfAdjoint (e : R))
    (hx : IsInnerInverse a x) (hs : IsSelfAdjoint ((e : R) * a * x)) :
    Submodule.span R ({a * x} : Set R) = Submodule.span R ({star a * (e : R)} : Set R) := by
  have hmul : (e : R) * (a * x) = star x * (star a * (e : R)) := by
    have hst : star ((e : R) * a * x) = (e : R) * a * x := hs.star_eq
    rw [star_mul, star_mul, he.star_eq] at hst
    simpa only [mul_assoc] using hst.symm
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_left_iff]
    refine ⟨((e⁻¹ : Rˣ) : R) * star x, ?_⟩
    calc ((e⁻¹ : Rˣ) : R) * star x * (star a * (e : R))
        = ((e⁻¹ : Rˣ) : R) * (star x * (star a * (e : R))) := by simp only [mul_assoc]
      _ = ((e⁻¹ : Rˣ) : R) * ((e : R) * (a * x)) := by rw [hmul]
      _ = a * x := by rw [← mul_assoc, e.inv_mul, one_mul]
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_left_iff]
    refine ⟨star a * (e : R), ?_⟩
    have h2 : star a * star x * star a = star a := by
      simpa only [star_mul, mul_assoc] using congrArg star hx.eq
    calc star a * (e : R) * (a * x) = star a * ((e : R) * (a * x)) := by simp only [mul_assoc]
      _ = star a * (star x * (star a * (e : R))) := by rw [hmul]
      _ = (star a * star x * star a) * (e : R) := by simp only [mul_assoc]
      _ = star a * (e : R) := by rw [h2]

private lemma isSelfAdjoint_mul_of_span_left_le {a x : R} {e : Rˣ} (he : IsSelfAdjoint (e : R))
    (hx : IsInnerInverse a x)
    (hle : Submodule.span R ({a * x} : Set R) ≤ Submodule.span R ({star a * (e : R)} : Set R)) :
    IsSelfAdjoint ((e : R) * a * x) := by
  obtain ⟨y, hy⟩ := mem_span_singleton_left_iff.mp (hle (Submodule.subset_span rfl))
  have hap : star a * star (a * x) = star a := by
    simpa only [star_mul, mul_assoc] using congrArg star hx.eq
  have hid : ((e : R) * a * x) * ((e⁻¹ : Rˣ) : R) * star ((e : R) * a * x) =
      (e : R) * a * x := by
    have hst : star ((e : R) * a * x) = star (a * x) * (e : R) := by
      rw [mul_assoc, star_mul, he.star_eq]
    rw [hst, mul_assoc (e : R) a x]
    calc (e : R) * (a * x) * ((e⁻¹ : Rˣ) : R) * (star (a * x) * (e : R))
        = (e : R) * (y * (star a * (e : R))) * ((e⁻¹ : Rˣ) : R) * (star (a * x) * (e : R)) := by
          rw [← hy]
      _ = (e : R) * y * star a * ((e : R) * ((e⁻¹ : Rˣ) : R)) * star (a * x) * (e : R) := by
          simp only [mul_assoc]
      _ = (e : R) * y * (star a * star (a * x)) * (e : R) := by
          rw [e.mul_inv, mul_one]; simp only [mul_assoc]
      _ = (e : R) * (y * (star a * (e : R))) := by rw [hap]; simp only [mul_assoc]
      _ = (e : R) * (a * x) := by rw [hy]
  rw [IsSelfAdjoint, ← hid]
  simp only [star_mul, star_star, (isSelfAdjoint_units_inv he).star_eq, mul_assoc]

private lemma isSelfAdjoint_mul_of_rann_le {a x : R} {e : Rˣ} (he : IsSelfAdjoint (e : R))
    (hx : IsInnerInverse a x)
    (hle : elemRightAnnihilator (star a * (e : R)) ≤ elemRightAnnihilator (a * x)) :
    IsSelfAdjoint ((e : R) * a * x) := by
  have hap : star a * star (a * x) = star a := by
    simpa only [star_mul, mul_assoc] using congrArg star hx.eq
  have hmem : 1 - ((e⁻¹ : Rˣ) : R) * star (a * x) * (e : R) ∈
      elemRightAnnihilator (star a * (e : R)) := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one]
    have h1 : star a * (e : R) * (((e⁻¹ : Rˣ) : R) * star (a * x) * (e : R)) =
        star a * (e : R) := by
      calc star a * (e : R) * (((e⁻¹ : Rˣ) : R) * star (a * x) * (e : R))
          = star a * ((e : R) * ((e⁻¹ : Rˣ) : R)) * star (a * x) * (e : R) := by
            simp only [mul_assoc]
        _ = (star a * star (a * x)) * (e : R) := by rw [e.mul_inv, mul_one]
        _ = star a * (e : R) := by rw [hap]
    rw [h1, sub_self]
  have hz := Ring.mem_rightAnnihilator_iff.mp (hle hmem)
  rw [mul_sub, mul_one, sub_eq_zero] at hz
  have hid : ((e : R) * a * x) * ((e⁻¹ : Rˣ) : R) * star ((e : R) * a * x) =
      (e : R) * a * x := by
    have hst : star ((e : R) * a * x) = star (a * x) * (e : R) := by
      rw [mul_assoc, star_mul, he.star_eq]
    rw [hst]
    simpa only [mul_assoc] using (congrArg ((e : R) * ·) hz).symm
  rw [IsSelfAdjoint, ← hid]
  simp only [star_mul, star_star, (isSelfAdjoint_units_inv he).star_eq, mul_assoc]

private lemma weighted_oneFour_rprin {a x : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R))
    (hx : IsInnerInverse a x) (hs : IsSelfAdjoint ((f : R) * x * a)) :
    Submodule.span Rᵐᵒᵖ ({x * a} : Set R) =
      Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R) := by
  have hmul : (f : R) * (x * a) = star a * star x * (f : R) := by
    have hst : star ((f : R) * x * a) = (f : R) * x * a := hs.star_eq
    rw [star_mul, star_mul, hf.star_eq] at hst
    simpa only [mul_assoc] using hst.symm
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_right_iff]
    refine ⟨star x * (f : R), ?_⟩
    calc ((f⁻¹ : Rˣ) : R) * star a * (star x * (f : R))
        = ((f⁻¹ : Rˣ) : R) * (star a * star x * (f : R)) := by simp only [mul_assoc]
      _ = ((f⁻¹ : Rˣ) : R) * ((f : R) * (x * a)) := by rw [hmul]
      _ = x * a := by rw [← mul_assoc, f.inv_mul, one_mul]
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_right_iff]
    refine ⟨((f⁻¹ : Rˣ) : R) * star a, ?_⟩
    have h2 : star a * star x * star a = star a := by
      simpa only [star_mul, mul_assoc] using congrArg star hx.eq
    calc x * a * (((f⁻¹ : Rˣ) : R) * star a)
        = ((f⁻¹ : Rˣ) : R) * ((f : R) * (x * a)) * (((f⁻¹ : Rˣ) : R) * star a) := by
          rw [← mul_assoc ((f⁻¹ : Rˣ) : R), f.inv_mul, one_mul]
      _ = ((f⁻¹ : Rˣ) : R) * (star a * star x * (f : R)) * (((f⁻¹ : Rˣ) : R) * star a) := by
          rw [hmul]
      _ = ((f⁻¹ : Rˣ) : R) * star a * star x * ((f : R) * ((f⁻¹ : Rˣ) : R)) * star a := by
          simp only [mul_assoc]
      _ = ((f⁻¹ : Rˣ) : R) * (star a * star x * star a) := by
          rw [f.mul_inv, mul_one]; simp only [mul_assoc]
      _ = ((f⁻¹ : Rˣ) : R) * star a := by rw [h2]

private lemma weighted_oneFour_lann {a x : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R))
    (hx : IsInnerInverse a x) (hs : IsSelfAdjoint ((f : R) * x * a)) :
    elemLeftAnnihilator (x * a) = elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a) := by
  have hmul : x * a = ((f⁻¹ : Rˣ) : R) * star a * (star x * (f : R)) := by
    have hst : star ((f : R) * x * a) = (f : R) * x * a := hs.star_eq
    rw [star_mul, star_mul, hf.star_eq] at hst
    calc x * a = ((f⁻¹ : Rˣ) : R) * ((f : R) * x * a) := by
          rw [mul_assoc (f : R) x a, ← mul_assoc, f.inv_mul, one_mul]
      _ = ((f⁻¹ : Rˣ) : R) * (star a * star x * (f : R)) := by rw [← hst, mul_assoc (star a)]
      _ = ((f⁻¹ : Rˣ) : R) * star a * (star x * (f : R)) := by simp only [mul_assoc]
  ext r
  simp only [Ring.mem_leftAnnihilator_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : star a * star x * star a = star a := by
      simpa only [star_mul, mul_assoc] using congrArg star hx.eq
    calc r * (((f⁻¹ : Rˣ) : R) * star a)
        = r * (((f⁻¹ : Rˣ) : R) * (star a * star x * star a)) := by rw [h2]
      _ = r * (((f⁻¹ : Rˣ) : R) * star a * (star x * ((f : R) * ((f⁻¹ : Rˣ) : R))) * star a) := by
          rw [f.mul_inv, mul_one]; simp only [mul_assoc]
      _ = (r * (x * a)) * (((f⁻¹ : Rˣ) : R) * star a) := by
          rw [hmul]; simp only [mul_assoc]
      _ = 0 := by rw [h, zero_mul]
  · rw [hmul, ← mul_assoc, h, zero_mul]

private lemma isSelfAdjoint_mul_of_span_right_le {a x : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R))
    (hx : IsInnerInverse a x)
    (hle : Submodule.span Rᵐᵒᵖ ({x * a} : Set R) ≤
      Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R)) :
    IsSelfAdjoint ((f : R) * x * a) := by
  obtain ⟨z, hz⟩ := mem_span_singleton_right_iff.mp (hle (Submodule.subset_span rfl))
  have haq : star (x * a) * star a = star a := by
    simpa only [star_mul, mul_assoc] using congrArg star hx.eq
  have hid : star ((f : R) * x * a) * ((f⁻¹ : Rˣ) : R) * ((f : R) * x * a) =
      (f : R) * x * a := by
    have hst : star ((f : R) * x * a) = star (x * a) * (f : R) := by
      rw [mul_assoc, star_mul, hf.star_eq]
    rw [hst, mul_assoc (f : R) x a]
    calc star (x * a) * (f : R) * ((f⁻¹ : Rˣ) : R) * ((f : R) * (x * a))
        = star (x * a) * (f : R) * ((f⁻¹ : Rˣ) : R) *
            ((f : R) * (((f⁻¹ : Rˣ) : R) * star a * z)) := by rw [← hz]
      _ = star (x * a) * ((f : R) * ((f⁻¹ : Rˣ) : R)) *
            ((f : R) * ((f⁻¹ : Rˣ) : R)) * star a * z := by simp only [mul_assoc]
      _ = (star (x * a) * star a) * z := by rw [f.mul_inv, mul_one, mul_one]
      _ = ((f : R) * ((f⁻¹ : Rˣ) : R)) * star a * z := by rw [haq, f.mul_inv, one_mul]
      _ = (f : R) * (((f⁻¹ : Rˣ) : R) * star a * z) := by simp only [mul_assoc]
      _ = (f : R) * (x * a) := by rw [hz]
  rw [IsSelfAdjoint, ← hid]
  simp only [star_mul, star_star, (isSelfAdjoint_units_inv hf).star_eq, mul_assoc]

private lemma isSelfAdjoint_mul_of_lann_le {a x : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R))
    (hx : IsInnerInverse a x)
    (hle : elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a) ≤ elemLeftAnnihilator (x * a)) :
    IsSelfAdjoint ((f : R) * x * a) := by
  have haq : star (x * a) * star a = star a := by
    simpa only [star_mul, mul_assoc] using congrArg star hx.eq
  have hmem : 1 - ((f⁻¹ : Rˣ) : R) * star (x * a) * (f : R) ∈
      elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a) := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul]
    have h1 : ((f⁻¹ : Rˣ) : R) * star (x * a) * (f : R) * (((f⁻¹ : Rˣ) : R) * star a) =
        ((f⁻¹ : Rˣ) : R) * star a := by
      calc ((f⁻¹ : Rˣ) : R) * star (x * a) * (f : R) * (((f⁻¹ : Rˣ) : R) * star a)
          = ((f⁻¹ : Rˣ) : R) * star (x * a) * ((f : R) * ((f⁻¹ : Rˣ) : R)) * star a := by
            simp only [mul_assoc]
        _ = ((f⁻¹ : Rˣ) : R) * (star (x * a) * star a) := by
            rw [f.mul_inv, mul_one]; simp only [mul_assoc]
        _ = ((f⁻¹ : Rˣ) : R) * star a := by rw [haq]
    rw [h1, sub_self]
  have hz := Ring.mem_leftAnnihilator_iff.mp (hle hmem)
  rw [sub_mul, one_mul, sub_eq_zero] at hz
  have hid : star ((f : R) * x * a) * ((f⁻¹ : Rˣ) : R) * ((f : R) * x * a) =
      (f : R) * x * a := by
    have hst : star ((f : R) * x * a) = star (x * a) * (f : R) := by
      rw [mul_assoc, star_mul, hf.star_eq]
    rw [hst]
    calc star (x * a) * (f : R) * ((f⁻¹ : Rˣ) : R) * ((f : R) * x * a)
        = (f : R) * (((f⁻¹ : Rˣ) : R) * star (x * a) * (f : R) * (x * a)) := by
          rw [mul_assoc (star (x * a)), f.mul_inv, mul_one]
          simp only [← mul_assoc]
          rw [f.mul_inv, one_mul]
      _ = (f : R) * (x * a) := by rw [← hz]
      _ = (f : R) * x * a := (mul_assoc _ _ _).symm
  rw [IsSelfAdjoint, ← hid]
  simp only [star_mul, star_star, (isSelfAdjoint_units_inv hf).star_eq, mul_assoc]

private lemma eqProj_mulLeft_ax_weighted_iff {a x : R} {e : Rˣ} (he : IsSelfAdjoint (e : R)) :
    EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
        (elemRightAnnihilator (star a * (e : R))).toAddSubgroup ↔
      IsInnerInverse a x ∧ IsSelfAdjoint ((e : R) * a * x) := by
  refine ⟨fun hP ↦ ?_, fun ⟨hx, hs⟩ ↦ weighted_oneThree_rann he hx hs ▸
    isInnerInverse_iff_eqProjector_mulLeft_mul.mp hx⟩
  have hann := rightIdeal_eq_of_add (eqProjector_mulLeft_iff.mp hP).2.2
  have hx := isInnerInverse_iff_eqProjector_mulLeft_mul.mpr (hann.symm ▸ hP)
  exact ⟨hx, isSelfAdjoint_mul_of_rann_le he hx hann.ge⟩

private lemma eqProj_mulRight_ax_weighted_iff {a x : R} {e : Rˣ} (he : IsSelfAdjoint (e : R)) :
    EqProjector (mulRight (a * x)) (Submodule.span R ({star a * (e : R)} : Set R)).toAddSubgroup
        (elemLeftAnnihilator a).toAddSubgroup ↔
      IsInnerInverse a x ∧ IsSelfAdjoint ((e : R) * a * x) := by
  refine ⟨fun hP ↦ ?_, fun ⟨hx, hs⟩ ↦ weighted_oneThree_lprin he hx hs ▸
    isInnerInverse_iff_eqProjector_mulRight_mul.mp hx⟩
  have hsp := leftIdeal_eq_of_add (eqProjector_mulRight_iff.mp hP).2.1
  have hx := isInnerInverse_iff_eqProjector_mulRight_mul.mpr (hsp.symm ▸ hP)
  exact ⟨hx, isSelfAdjoint_mul_of_span_left_le he hx hsp.le⟩

private lemma eqProj_mulLeft_xa_weighted_iff {a x : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R)) :
    EqProjector (mulLeft (x * a))
        (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R)).toAddSubgroup
        (elemRightAnnihilator a).toAddSubgroup ↔
      IsInnerInverse a x ∧ IsSelfAdjoint ((f : R) * x * a) := by
  refine ⟨fun hP ↦ ?_, fun ⟨hx, hs⟩ ↦ weighted_oneFour_rprin hf hx hs ▸
    isInnerInverse_iff_eqProjector_mulLeft_swap.mp hx⟩
  have hsp := rightIdeal_eq_of_add (eqProjector_mulLeft_iff.mp hP).2.1
  have hx := isInnerInverse_iff_eqProjector_mulLeft_swap.mpr (hsp.symm ▸ hP)
  exact ⟨hx, isSelfAdjoint_mul_of_span_right_le hf hx hsp.le⟩

private lemma eqProj_mulRight_xa_weighted_iff {a x : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R)) :
    EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
        (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)).toAddSubgroup ↔
      IsInnerInverse a x ∧ IsSelfAdjoint ((f : R) * x * a) := by
  refine ⟨fun hP ↦ ?_, fun ⟨hx, hs⟩ ↦ weighted_oneFour_lann hf hx hs ▸
    isInnerInverse_iff_eqProjector_mulRight_swap.mp hx⟩
  have hann := leftIdeal_eq_of_add (eqProjector_mulRight_iff.mp hP).2.2
  have hx := isInnerInverse_iff_eqProjector_mulRight_swap.mpr (hann.symm ▸ hP)
  exact ⟨hx, isSelfAdjoint_mul_of_lann_le hf hx hann.ge⟩

omit [StarRing R] in
private lemma span_right_xa_eq_iff_lann_eq {a x : R} (hx : IsInnerInverse a x) :
    Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) ↔
      elemLeftAnnihilator (x * a) = elemLeftAnnihilator a := by
  refine ⟨fun h ↦ by
    rw [← leftAnnihilator_span_singleton_right (x * a), h, leftAnnihilator_span_singleton_right],
    fun h ↦ le_antisymm ?_ ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_right_iff]
    have h1 : 1 - a * x ∈ elemLeftAnnihilator a := by
      rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, hx.eq, sub_self]
    have h2 := Ring.mem_leftAnnihilator_iff.mp (h.ge h1)
    rw [sub_mul, one_mul, sub_eq_zero] at h2
    exact ⟨x * (x * a), by simpa only [mul_assoc] using h2.symm⟩
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_right_iff]
    have h1 : 1 - x * a ∈ elemLeftAnnihilator (x * a) := by
      rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, hx.isIdempotentElem_mul_left.eq, sub_self]
    have h2 := Ring.mem_leftAnnihilator_iff.mp (h.le h1)
    rw [sub_mul, one_mul, sub_eq_zero] at h2
    exact ⟨a, h2.symm⟩

omit [StarRing R] in
private lemma span_left_ax_eq_iff_rann_eq {a x : R} (hx : IsInnerInverse a x) :
    Submodule.span R ({a * x} : Set R) = Submodule.span R ({a} : Set R) ↔
      elemRightAnnihilator (a * x) = elemRightAnnihilator a := by
  refine ⟨fun h ↦ by
    rw [← rightAnnihilator_span_singleton_left (a * x), h, rightAnnihilator_span_singleton_left],
    fun h ↦ le_antisymm ?_ ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_left_iff]
    have h1 : 1 - x * a ∈ elemRightAnnihilator a := by
      rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, ← mul_assoc, hx.eq, sub_self]
    have h2 := Ring.mem_rightAnnihilator_iff.mp (h.ge h1)
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    exact ⟨a * x * x, by simpa only [mul_assoc] using h2.symm⟩
  · rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_left_iff]
    have h1 : 1 - a * x ∈ elemRightAnnihilator (a * x) := by
      rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, hx.isIdempotentElem_mul_right.eq,
        sub_self]
    have h2 := Ring.mem_rightAnnihilator_iff.mp (h.le h1)
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    exact ⟨a, h2.symm⟩

omit [StarRing R] in
private lemma eqProj_mulLeft_xa_core_iff {a x : R} :
    EqProjector (mulLeft (x * a)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
        (elemRightAnnihilator a).toAddSubgroup ↔
      IsInnerInverse a x ∧
        Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) := by
  refine ⟨fun hP ↦ ?_, fun ⟨hx, hsp⟩ ↦ hsp ▸ isInnerInverse_iff_eqProjector_mulLeft_swap.mp hx⟩
  have hsp := rightIdeal_eq_of_add (eqProjector_mulLeft_iff.mp hP).2.1
  exact ⟨isInnerInverse_iff_eqProjector_mulLeft_swap.mpr (hsp.symm ▸ hP), hsp⟩

omit [StarRing R] in
private lemma eqProj_mulRight_xa_core_iff {a x : R} :
    EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
        (elemLeftAnnihilator a).toAddSubgroup ↔
      IsInnerInverse a x ∧
        Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) := by
  refine ⟨fun hP ↦ ?_, fun ⟨hx, hsp⟩ ↦
    ((span_right_xa_eq_iff_lann_eq hx).mp hsp) ▸
      isInnerInverse_iff_eqProjector_mulRight_swap.mp hx⟩
  have hann := leftIdeal_eq_of_add (eqProjector_mulRight_iff.mp hP).2.2
  have hx := isInnerInverse_iff_eqProjector_mulRight_swap.mpr (hann.symm ▸ hP)
  exact ⟨hx, (span_right_xa_eq_iff_lann_eq hx).mpr hann⟩

omit [StarRing R] in
private lemma eqProj_mulLeft_ax_dualCore_iff {a x : R} :
    EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
        (elemRightAnnihilator a).toAddSubgroup ↔
      IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = Submodule.span R ({a} : Set R) := by
  refine ⟨fun hP ↦ ?_, fun ⟨hx, hsp⟩ ↦
    ((span_left_ax_eq_iff_rann_eq hx).mp hsp) ▸
      isInnerInverse_iff_eqProjector_mulLeft_mul.mp hx⟩
  have hann := rightIdeal_eq_of_add (eqProjector_mulLeft_iff.mp hP).2.2
  have hx := isInnerInverse_iff_eqProjector_mulLeft_mul.mpr (hann.symm ▸ hP)
  exact ⟨hx, (span_left_ax_eq_iff_rann_eq hx).mpr hann⟩

omit [StarRing R] in
private lemma eqProj_mulRight_ax_dualCore_iff {a x : R} :
    EqProjector (mulRight (a * x)) (Submodule.span R ({a} : Set R)).toAddSubgroup
        (elemLeftAnnihilator a).toAddSubgroup ↔
      IsInnerInverse a x ∧ Submodule.span R ({a * x} : Set R) = Submodule.span R ({a} : Set R) := by
  refine ⟨fun hP ↦ ?_, fun ⟨hx, hsp⟩ ↦ hsp ▸ isInnerInverse_iff_eqProjector_mulRight_mul.mp hx⟩
  have hsp := leftIdeal_eq_of_add (eqProjector_mulRight_iff.mp hP).2.1
  exact ⟨isInnerInverse_iff_eqProjector_mulRight_mul.mpr (hsp.symm ▸ hP), hsp⟩

omit [StarRing R] in
private lemma isOuter_of_span_right_le {a x : R} (hx : IsInnerInverse a x)
    (hle : Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({x * a} : Set R)) :
    IsOuterInverse a x := by
  obtain ⟨u, hu⟩ := mem_span_singleton_right_iff.mp (hle (Submodule.subset_span rfl))
  rw [isOuterInverse_iff]
  calc x * a * x = (x * a) * ((x * a) * u) := by nth_rw 2 [← hu]
    _ = ((x * a) * (x * a)) * u := (mul_assoc _ _ _).symm
    _ = (x * a) * u := by rw [hx.isIdempotentElem_mul_left.eq]
    _ = x := hu

omit [StarRing R] in
private lemma isOuter_of_span_left_le {a x : R} (hx : IsInnerInverse a x)
    (hle : Submodule.span R ({x} : Set R) ≤ Submodule.span R ({a * x} : Set R)) :
    IsOuterInverse a x := by
  obtain ⟨u, hu⟩ := mem_span_singleton_left_iff.mp (hle (Submodule.subset_span rfl))
  rw [isOuterInverse_iff]
  calc x * a * x = (u * (a * x)) * (a * x) := by nth_rw 1 [← hu]; simp only [mul_assoc]
    _ = u * ((a * x) * (a * x)) := mul_assoc _ _ _
    _ = u * (a * x) := by rw [hx.isIdempotentElem_mul_right.eq]
    _ = x := hu

omit [StarRing R] in
private lemma isOuter_of_lann_le {a x : R} (hx : IsInnerInverse a x)
    (hle : elemLeftAnnihilator (x * a) ≤ elemLeftAnnihilator x) : IsOuterInverse a x := by
  have hm : 1 - x * a ∈ elemLeftAnnihilator (x * a) := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, hx.isIdempotentElem_mul_left.eq, sub_self]
  have hz := Ring.mem_leftAnnihilator_iff.mp (hle hm)
  rw [sub_mul, one_mul, sub_eq_zero] at hz
  exact isOuterInverse_iff.mpr hz.symm

omit [StarRing R] in
private lemma isOuter_of_rann_le {a x : R} (hx : IsInnerInverse a x)
    (hle : elemRightAnnihilator (a * x) ≤ elemRightAnnihilator x) : IsOuterInverse a x := by
  have hm : 1 - a * x ∈ elemRightAnnihilator (a * x) := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, hx.isIdempotentElem_mul_right.eq,
      sub_self]
  have hz := Ring.mem_rightAnnihilator_iff.mp (hle hm)
  rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at hz
  exact isOuterInverse_iff.mpr hz.symm

end WeightedStarHelpers

/-! ### Section 7.2.1: The $(e,f)$ Moore–Penrose inverse (`main.tex:2091–2153`) -/

section WeightedMoorePenrose

variable {R : Type*} [Ring R] [StarRing R]

/-- The weighted $(e,f)$ Moore–Penrose inverse predicate: `x ∈ a{1,2}`, `(e * a * x)* = e * a * x`,
and `(f * x * a)* = f * x * a`. -/
def IsWeightedMPInverse (a : R) (e f : Rˣ) (x : R) : Prop :=
  IsSemigroupInverse a x ∧ IsSelfAdjoint ((e : R) * a * x) ∧ IsSelfAdjoint ((f : R) * x * a)

theorem isWeightedMPInverse_def (a : R) (e f : Rˣ) (x : R) :
    IsWeightedMPInverse a e f x =
      (IsSemigroupInverse a x ∧ IsSelfAdjoint ((e : R) * a * x) ∧
        IsSelfAdjoint ((f : R) * x * a)) := (rfl)

@[simp, grind =]
theorem isWeightedMPInverse_iff {a : R} {e f : Rˣ} {x : R} :
    IsWeightedMPInverse a e f x ↔
      a * x * a = a ∧ x * a * x = x ∧
        star ((e : R) * a * x) = (e : R) * a * x ∧
        star ((f : R) * x * a) = (f : R) * x * a := by
  rw [isWeightedMPInverse_def, isSemigroupInverse_iff, IsSelfAdjoint, IsSelfAdjoint]; tauto

/-- Existence of the $(e,f)$ Moore–Penrose inverse $a^\dagger_{e,f}$. -/
def HasWeightedMPInverse (a : R) (e f : Rˣ) : Prop :=
  ∃ x : R, IsWeightedMPInverse a e f x

theorem hasWeightedMPInverse_def (a : R) (e f : Rˣ) :
    HasWeightedMPInverse a e f = ∃ x : R, IsWeightedMPInverse a e f x := (rfl)

@[grind =]
theorem hasWeightedMPInverse_iff {a : R} {e f : Rˣ} :
    HasWeightedMPInverse a e f ↔ ∃ x : R, IsWeightedMPInverse a e f x := Iff.rfl

/-- Chosen $(e,f)$ Moore–Penrose inverse $a^\dagger_{e,f}$, defaulting to `0` if none exists. -/
noncomputable def weightedMPInverse (a : R) (e f : Rˣ) : R := by
  classical exact if h : HasWeightedMPInverse a e f then
    Classical.choose (hasWeightedMPInverse_iff.mp h) else 0

theorem weightedMPInverse_def (a : R) (e f : Rˣ) :
    weightedMPInverse a e f = (by
      classical exact if h : HasWeightedMPInverse a e f then
        Classical.choose (hasWeightedMPInverse_iff.mp h) else 0) := (rfl)

lemma HasWeightedMPInverse.weightedMPInverse_spec {a : R} {e f : Rˣ}
    (h : HasWeightedMPInverse a e f) : IsWeightedMPInverse a e f (weightedMPInverse a e f) := by
  rw [weightedMPInverse_def]; split_ifs
  exact Classical.choose_spec (hasWeightedMPInverse_iff.mp h)

lemma weightedMPInverse_eq_zero_of_not {a : R} {e f : Rˣ} (h : ¬ HasWeightedMPInverse a e f) :
    weightedMPInverse a e f = 0 := by
  rw [weightedMPInverse_def]; split_ifs; rfl

/-- Specialization at $e = f = 1$: `IsWeightedMPInverse a 1 1 x` coincides with
`StarRing.IsMoorePenroseInverse a x`. -/
theorem isWeightedMPInverse_one_one_iff_isMoorePenroseInverse {a x : R} :
    IsWeightedMPInverse a 1 1 x ↔ StarRing.IsMoorePenroseInverse a x := by
  rw [isWeightedMPInverse_iff, StarRing.isMoorePenroseInverse_iff]
  simp only [Units.val_one, one_mul]

/-- Existence specialization $a^\dagger_{1,1} = a^\dagger$. -/
theorem hasWeightedMPInverse_one_one_iff {a : R} :
    HasWeightedMPInverse a 1 1 ↔ StarRing.IsMoorePenroseInvertible a := by
  simp only [hasWeightedMPInverse_iff, StarRing.isMoorePenroseInvertible_iff,
    isWeightedMPInverse_one_one_iff_isMoorePenroseInverse]

/-- Witness equality $a^\dagger_{1,1} = a^\dagger$. -/
theorem weightedMPInverse_one_one (a : R) :
    weightedMPInverse a 1 1 = StarRing.moorePenroseInverse a := by
  by_cases h : StarRing.IsMoorePenroseInvertible a
  · exact (isWeightedMPInverse_one_one_iff_isMoorePenroseInverse.mp
      ((hasWeightedMPInverse_one_one_iff.mpr h).weightedMPInverse_spec)).eq_moorePenroseInverse
  · rw [weightedMPInverse_eq_zero_of_not (mt hasWeightedMPInverse_one_one_iff.mp h),
      StarRing.moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible h]

/-- If $x = a^\dagger_{e,f}$, then $x e^{-1} \in (ea)\{1\}$. -/
theorem IsWeightedMPInverse.isInnerInverse_mul_left_inv {a x : R} {e f : Rˣ}
    (h : IsWeightedMPInverse a e f x) :
    IsInnerInverse ((e : R) * a) (x * ((e⁻¹ : Rˣ) : R)) := by
  rw [isInnerInverse_iff]
  calc (e : R) * a * (x * ((e⁻¹ : Rˣ) : R)) * ((e : R) * a)
      = (e : R) * a * x * (((e⁻¹ : Rˣ) : R) * (e : R)) * a := by simp only [mul_assoc]
    _ = (e : R) * (a * x * a) := by rw [e.inv_mul, mul_one]; simp only [mul_assoc]
    _ = (e : R) * a := by rw [(isWeightedMPInverse_iff.mp h).1]

/-- If $x = a^\dagger_{e,f}$, then $f x \in (a f^{-1})\{1\}$. -/
theorem IsWeightedMPInverse.isInnerInverse_mul_right_inv {a x : R} {e f : Rˣ}
    (h : IsWeightedMPInverse a e f x) :
    IsInnerInverse (a * ((f⁻¹ : Rˣ) : R)) ((f : R) * x) := by
  rw [isInnerInverse_iff]
  calc a * ((f⁻¹ : Rˣ) : R) * ((f : R) * x) * (a * ((f⁻¹ : Rˣ) : R))
      = a * (((f⁻¹ : Rˣ) : R) * (f : R)) * x * a * ((f⁻¹ : Rˣ) : R) := by simp only [mul_assoc]
    _ = (a * x * a) * ((f⁻¹ : Rˣ) : R) := by rw [f.inv_mul, mul_one]
    _ = a * ((f⁻¹ : Rˣ) : R) := by rw [(isWeightedMPInverse_iff.mp h).1]

/-- Characterization of $a^\dagger_{e,f}$ as
$a^{(1,2)}_{\mathrm{rprin}=f^{-1}a^*\mathcal{R},\mathrm{rann}=\mathrm{rann}(a^*e)}$. -/
theorem isWeightedMPInverse_iff_isReflexiveRprinRannInverse {a x : R} {e f : Rˣ}
    (he : IsSelfAdjoint (e : R)) (hf : IsSelfAdjoint (f : R)) :
    IsWeightedMPInverse a e f x ↔
      IsReflexiveRprinRannInverse a
        (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R))
        (elemRightAnnihilator (star a * (e : R))) x := by
  rw [isWeightedMPInverse_def, isReflexiveRprinRannInverse_iff]
  refine ⟨fun ⟨hs, heax, hfxa⟩ ↦ ?_, fun ⟨hs, hr, ht⟩ ↦ ?_⟩
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    exact ⟨hs, ho.ideal_annihilator_eqs.2.1.symm.trans (weighted_oneFour_rprin hf hx hfxa),
      ho.ideal_annihilator_eqs.1.symm.trans (weighted_oneThree_rann he hx heax)⟩
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    refine ⟨hs, isSelfAdjoint_mul_of_rann_le he hx
        ((ho.ideal_annihilator_eqs.1.trans ht).ge),
      isSelfAdjoint_mul_of_span_right_le hf hx
        ((ho.ideal_annihilator_eqs.2.1.trans hr).le)⟩

/-- Characterization of $a^\dagger_{e,f}$ as
$a^{(1,2)}_{\mathrm{lprin}=\mathcal{R}a^*e,\mathrm{lann}=\mathrm{lann}(f^{-1}a^*)}$. -/
theorem isWeightedMPInverse_iff_isReflexiveLprinLannInverse {a x : R} {e f : Rˣ}
    (he : IsSelfAdjoint (e : R)) (hf : IsSelfAdjoint (f : R)) :
    IsWeightedMPInverse a e f x ↔
      IsReflexiveLprinLannInverse a (Submodule.span R ({star a * (e : R)} : Set R))
        (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)) x := by
  rw [isWeightedMPInverse_def, isReflexiveLprinLannInverse_iff]
  refine ⟨fun ⟨hs, heax, hfxa⟩ ↦ ?_, fun ⟨hs, hl, ht⟩ ↦ ?_⟩
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    exact ⟨hs, ho.ideal_annihilator_eqs.2.2.1.symm.trans (weighted_oneThree_lprin he hx heax),
      ho.ideal_annihilator_eqs.2.2.2.symm.trans (weighted_oneFour_lann hf hx hfxa)⟩
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    refine ⟨hs, isSelfAdjoint_mul_of_span_left_le he hx
        ((ho.ideal_annihilator_eqs.2.2.1.trans hl).le),
      isSelfAdjoint_mul_of_lann_le hf hx
        ((ho.ideal_annihilator_eqs.2.2.2.trans ht).ge)⟩

/-- Characterization of $a^\dagger_{e,f}$ as
$a^{(1,2)}_{\mathrm{rprin}=f^{-1}a^*\mathcal{R},\mathrm{lprin}=\mathcal{R}a^*e}$. -/
theorem isWeightedMPInverse_iff_isReflexiveRprinLprinInverse {a x : R} {e f : Rˣ}
    (he : IsSelfAdjoint (e : R)) (hf : IsSelfAdjoint (f : R)) :
    IsWeightedMPInverse a e f x ↔
      IsReflexiveRprinLprinInverse a
        (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R))
        (Submodule.span R ({star a * (e : R)} : Set R)) x := by
  rw [isWeightedMPInverse_def, isReflexiveRprinLprinInverse_iff]
  refine ⟨fun ⟨hs, heax, hfxa⟩ ↦ ?_, fun ⟨hs, hr, hl⟩ ↦ ?_⟩
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    exact ⟨hs, ho.ideal_annihilator_eqs.2.1.symm.trans (weighted_oneFour_rprin hf hx hfxa),
      ho.ideal_annihilator_eqs.2.2.1.symm.trans (weighted_oneThree_lprin he hx heax)⟩
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    refine ⟨hs, isSelfAdjoint_mul_of_span_left_le he hx
        ((ho.ideal_annihilator_eqs.2.2.1.trans hl).le),
      isSelfAdjoint_mul_of_span_right_le hf hx
        ((ho.ideal_annihilator_eqs.2.1.trans hr).le)⟩

/-- Characterization of $a^\dagger_{e,f}$ as
$a^{(1,2)}_{\mathrm{lann}=\mathrm{lann}(f^{-1}a^*),\mathrm{rann}=\mathrm{rann}(a^*e)}$. -/
theorem isWeightedMPInverse_iff_isReflexiveRannLannInverse {a x : R} {e f : Rˣ}
    (he : IsSelfAdjoint (e : R)) (hf : IsSelfAdjoint (f : R)) :
    IsWeightedMPInverse a e f x ↔
      IsReflexiveRannLannInverse a (elemRightAnnihilator (star a * (e : R)))
        (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)) x := by
  rw [isWeightedMPInverse_def, isReflexiveRannLannInverse_iff]
  refine ⟨fun ⟨hs, heax, hfxa⟩ ↦ ?_, fun ⟨hs, ht, ht'⟩ ↦ ?_⟩
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    exact ⟨hs, ho.ideal_annihilator_eqs.1.symm.trans (weighted_oneThree_rann he hx heax),
      ho.ideal_annihilator_eqs.2.2.2.symm.trans (weighted_oneFour_lann hf hx hfxa)⟩
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    refine ⟨hs, isSelfAdjoint_mul_of_rann_le he hx
        ((ho.ideal_annihilator_eqs.1.trans ht).ge),
      isSelfAdjoint_mul_of_lann_le hf hx
        ((ho.ideal_annihilator_eqs.2.2.2.trans ht').ge)⟩

/-- Uniqueness of the $(e,f)$ Moore–Penrose inverse for self-adjoint units `e, f`. -/
theorem IsWeightedMPInverse.unique {a x₁ x₂ : R} {e f : Rˣ} (he : IsSelfAdjoint (e : R))
    (hf : IsSelfAdjoint (f : R)) (h₁ : IsWeightedMPInverse a e f x₁)
    (h₂ : IsWeightedMPInverse a e f x₂) : x₁ = x₂ :=
  ((isWeightedMPInverse_iff_isReflexiveRprinRannInverse he hf).mp h₁).unique
    ((isWeightedMPInverse_iff_isReflexiveRprinRannInverse he hf).mp h₂)

lemma IsWeightedMPInverse.eq_weightedMPInverse {a x : R} {e f : Rˣ} (he : IsSelfAdjoint (e : R))
    (hf : IsSelfAdjoint (f : R)) (h : IsWeightedMPInverse a e f x) :
    x = weightedMPInverse a e f :=
  h.unique he hf (HasWeightedMPInverse.weightedMPInverse_spec ⟨x, h⟩)

lemma HasWeightedMPInverse.existsUnique {a : R} {e f : Rˣ} (he : IsSelfAdjoint (e : R))
    (hf : IsSelfAdjoint (f : R)) (h : HasWeightedMPInverse a e f) :
    ∃! x : R, IsWeightedMPInverse a e f x :=
  ⟨_, h.weightedMPInverse_spec, fun _ hy ↦ hy.eq_weightedMPInverse he hf⟩

lemma HasWeightedMPInverse.weightedMPInverse_eq_reflexiveRprinRannInverse {a : R} {e f : Rˣ}
    (he : IsSelfAdjoint (e : R)) (hf : IsSelfAdjoint (f : R)) (h : HasWeightedMPInverse a e f) :
    weightedMPInverse a e f =
      reflexiveRprinRannInverse a
        (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R))
        (elemRightAnnihilator (star a * (e : R))) :=
  ((isWeightedMPInverse_iff_isReflexiveRprinRannInverse he hf).mp
    h.weightedMPInverse_spec).eq_reflexiveRprinRannInverse

lemma HasWeightedMPInverse.weightedMPInverse_eq_reflexiveLprinLannInverse {a : R} {e f : Rˣ}
    (he : IsSelfAdjoint (e : R)) (hf : IsSelfAdjoint (f : R)) (h : HasWeightedMPInverse a e f) :
    weightedMPInverse a e f =
      reflexiveLprinLannInverse a (Submodule.span R ({star a * (e : R)} : Set R))
        (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)) :=
  ((isWeightedMPInverse_iff_isReflexiveLprinLannInverse he hf).mp
    h.weightedMPInverse_spec).eq_reflexiveLprinLannInverse

lemma HasWeightedMPInverse.weightedMPInverse_eq_reflexiveRprinLprinInverse {a : R} {e f : Rˣ}
    (he : IsSelfAdjoint (e : R)) (hf : IsSelfAdjoint (f : R)) (h : HasWeightedMPInverse a e f) :
    weightedMPInverse a e f =
      reflexiveRprinLprinInverse a
        (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R))
        (Submodule.span R ({star a * (e : R)} : Set R)) :=
  ((isWeightedMPInverse_iff_isReflexiveRprinLprinInverse he hf).mp
    h.weightedMPInverse_spec).eq_reflexiveRprinLprinInverse

lemma HasWeightedMPInverse.weightedMPInverse_eq_reflexiveRannLannInverse {a : R} {e f : Rˣ}
    (he : IsSelfAdjoint (e : R)) (hf : IsSelfAdjoint (f : R)) (h : HasWeightedMPInverse a e f) :
    weightedMPInverse a e f =
      reflexiveRannLannInverse a (elemRightAnnihilator (star a * (e : R)))
        (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)) :=
  ((isWeightedMPInverse_iff_isReflexiveRannLannInverse he hf).mp
    h.weightedMPInverse_spec).eq_reflexiveRannLannInverse

/-- Section 7.2.1 `4 × 4` projector and inclusion characterization (`(E efMPI 1p)–(4p)` and
`(E efMPI 1a)–(4a)`): `x = a†_{e,f}` iff one of the four projector pairs holds and one of the
four ideal/annihilator inclusions holds. -/
theorem isWeightedMPInverse_iff_projector_and_inclusion {a x : R} {e f : Rˣ}
    (he : IsSelfAdjoint (e : R)) (hf : IsSelfAdjoint (f : R)) :
    IsWeightedMPInverse a e f x ↔
      ((EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star a * (e : R))).toAddSubgroup ∧
          EqProjector (mulLeft (x * a))
            (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x))
            (Submodule.span R ({star a * (e : R)} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)).toAddSubgroup) ∨
        (EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star a * (e : R))).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x))
            (Submodule.span R ({star a * (e : R)} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulLeft (x * a))
            (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup)) ∧
      (Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤
          Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R) ∨
        elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a) ≤ elemLeftAnnihilator x ∨
        Submodule.span R ({x} : Set R) ≤ Submodule.span R ({star a * (e : R)} : Set R) ∨
        elemRightAnnihilator (star a * (e : R)) ≤ elemRightAnnihilator x) := by
  simp only [eqProj_mulLeft_ax_weighted_iff he, eqProj_mulRight_ax_weighted_iff he,
    eqProj_mulLeft_xa_weighted_iff hf, eqProj_mulRight_xa_weighted_iff hf]
  refine ⟨fun h ↦ ?_, fun ⟨hP, hA⟩ ↦ ?_⟩
  · have hr := isReflexiveRprinRannInverse_iff.mp
      ((isWeightedMPInverse_iff_isReflexiveRprinRannInverse he hf).mp h)
    exact ⟨Or.inl ⟨⟨h.1.isInnerInverse_left, h.2.1⟩, ⟨h.1.isInnerInverse_left, h.2.2⟩⟩,
      Or.inl hr.2.1.le⟩
  · have h134 : IsInnerInverse a x ∧ IsSelfAdjoint ((e : R) * a * x) ∧
        IsSelfAdjoint ((f : R) * x * a) := by
      rcases hP with ⟨⟨hx, heax⟩, ⟨_, hfxa⟩⟩ | ⟨⟨hx, heax⟩, ⟨_, hfxa⟩⟩ |
        ⟨⟨hx, heax⟩, ⟨_, hfxa⟩⟩ | ⟨⟨hx, heax⟩, ⟨_, hfxa⟩⟩ <;> exact ⟨hx, heax, hfxa⟩
    rcases h134 with ⟨hx, heax, hfxa⟩
    have ho : IsOuterInverse a x := by
      rcases hA with h1 | h2 | h3 | h4
      · exact isOuter_of_span_right_le hx ((weighted_oneFour_rprin hf hx hfxa).symm ▸ h1)
      · exact isOuter_of_lann_le hx ((weighted_oneFour_lann hf hx hfxa).symm ▸ h2)
      · exact isOuter_of_span_left_le hx ((weighted_oneThree_lprin he hx heax).symm ▸ h3)
      · exact isOuter_of_rann_le hx ((weighted_oneThree_rann he hx heax).symm ▸ h4)
    exact ⟨isSemigroupInverse_iff_inner_outer.mpr ⟨hx, ho⟩, heax, hfxa⟩

/-- Unweighted (`e = f = 1`) specialization of the `4 × 4` projector and inclusion
characterization for the Moore–Penrose inverse (extending Petryshyn 1967 and Ben-Israel–Greville
Ex. 2.58 to arbitrary `*`-rings). -/
theorem isMoorePenroseInverse_iff_projector_and_inclusion {a x : R} :
    StarRing.IsMoorePenroseInverse a x ↔
      ((EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star a)).toAddSubgroup ∧
          EqProjector (mulLeft (x * a)) (Submodule.span Rᵐᵒᵖ ({star a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x)) (Submodule.span R ({star a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (star a)).toAddSubgroup) ∨
        (EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star a)).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (star a)).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x)) (Submodule.span R ({star a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulLeft (x * a)) (Submodule.span Rᵐᵒᵖ ({star a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup)) ∧
      (Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({star a} : Set R) ∨
        elemLeftAnnihilator (star a) ≤ elemLeftAnnihilator x ∨
        Submodule.span R ({x} : Set R) ≤ Submodule.span R ({star a} : Set R) ∨
        elemRightAnnihilator (star a) ≤ elemRightAnnihilator x) := by
  rw [← isWeightedMPInverse_one_one_iff_isMoorePenroseInverse]
  simpa only [inv_one, Units.val_one, one_mul, mul_one] using
    isWeightedMPInverse_iff_projector_and_inclusion (a := a) (x := x) (e := (1 : Rˣ))
      (f := (1 : Rˣ)) (IsSelfAdjoint.one R) (IsSelfAdjoint.one R)

end WeightedMoorePenrose

/-! ### Section 7.2.2: The $e$-core and $f$-dual core inverses (`main.tex:2157–2247`) -/

section WeightedCoreAndDualCore

variable {R : Type*} [Ring R] [StarRing R]

/-! #### The $e$-core inverse -/

/-- The $e$-core inverse predicate: `x ∈ a{1}`, `x * R = a * R`, and `R * x = R * (star a * e)`. -/
def IsECoreInverse (a : R) (e : Rˣ) (x : R) : Prop :=
  IsInnerInverse a x ∧
    Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
    Submodule.span R ({x} : Set R) = Submodule.span R ({star a * (e : R)} : Set R)

theorem isECoreInverse_def (a : R) (e : Rˣ) (x : R) :
    IsECoreInverse a e x =
      (IsInnerInverse a x ∧
        Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
        Submodule.span R ({x} : Set R) = Submodule.span R ({star a * (e : R)} : Set R)) := (rfl)

@[simp, grind =]
theorem isECoreInverse_iff {a : R} {e : Rˣ} {x : R} :
    IsECoreInverse a e x ↔
      a * x * a = a ∧
        Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧
        Submodule.span R ({x} : Set R) = Submodule.span R ({star a * (e : R)} : Set R) := by
  rw [isECoreInverse_def, isInnerInverse_iff]

/-- Existence of the $e$-core inverse $a^{\mathrm{core},e}$. -/
def HasECoreInverse (a : R) (e : Rˣ) : Prop :=
  ∃ x : R, IsECoreInverse a e x

theorem hasECoreInverse_def (a : R) (e : Rˣ) :
    HasECoreInverse a e = ∃ x : R, IsECoreInverse a e x := (rfl)

@[grind =]
theorem hasECoreInverse_iff {a : R} {e : Rˣ} :
    HasECoreInverse a e ↔ ∃ x : R, IsECoreInverse a e x := Iff.rfl

/-- Chosen $e$-core inverse $a^{\mathrm{core},e}$, defaulting to `0` if none exists. -/
noncomputable def eCoreInverse (a : R) (e : Rˣ) : R := by
  classical exact if h : HasECoreInverse a e then
    Classical.choose (hasECoreInverse_iff.mp h) else 0

theorem eCoreInverse_def (a : R) (e : Rˣ) :
    eCoreInverse a e = (by
      classical exact if h : HasECoreInverse a e then
        Classical.choose (hasECoreInverse_iff.mp h) else 0) := (rfl)

lemma HasECoreInverse.eCoreInverse_spec {a : R} {e : Rˣ} (h : HasECoreInverse a e) :
    IsECoreInverse a e (eCoreInverse a e) := by
  rw [eCoreInverse_def]; split_ifs
  exact Classical.choose_spec (hasECoreInverse_iff.mp h)

lemma eCoreInverse_eq_zero_of_not {a : R} {e : Rˣ} (h : ¬ HasECoreInverse a e) :
    eCoreInverse a e = 0 := by
  rw [eCoreInverse_def]; split_ifs; rfl

/-- Specialization at $e = 1$: `IsECoreInverse a 1 x` coincides with
`StarRing.IsCoreInverseOf a x`. -/
theorem isECoreInverse_one_iff_isCoreInverseOf {a x : R} :
    IsECoreInverse a 1 x ↔ StarRing.IsCoreInverseOf a x := by
  rw [isECoreInverse_iff, StarRing.isCoreInverseOf_iff_span, Units.val_one, mul_one]

/-- Existence specialization $a^{\mathrm{core},1} = a^{\mathrm{core}}$. -/
theorem hasECoreInverse_one_iff {a : R} :
    HasECoreInverse a 1 ↔ StarRing.IsCoreInvertible a := by
  simp only [hasECoreInverse_iff, StarRing.isCoreInvertible_iff,
    isECoreInverse_one_iff_isCoreInverseOf]

/-- Witness equality $a^{\mathrm{core},1} = a^{\mathrm{core}}$. -/
theorem eCoreInverse_one (a : R) : eCoreInverse a 1 = StarRing.coreInverse a := by
  by_cases h : StarRing.IsCoreInvertible a
  · exact (isECoreInverse_one_iff_isCoreInverseOf.mp
      ((hasECoreInverse_one_iff.mpr h).eCoreInverse_spec)).eq_coreInverse
  · rw [eCoreInverse_eq_zero_of_not (mt hasECoreInverse_one_iff.mp h),
      StarRing.coreInverse_eq_zero_of_not_isCoreInvertible h]

/-- Self-adjointness of `e * a * x` for any $e$-core inverse `x` of `a` (Mosić–Deng–Ma 2018). -/
theorem IsECoreInverse.isSelfAdjoint_mul {a x : R} {e : Rˣ} (he : IsSelfAdjoint (e : R))
    (h : IsECoreInverse a e x) : IsSelfAdjoint ((e : R) * a * x) := by
  have hle : Submodule.span R ({a * x} : Set R) ≤
      Submodule.span R ({star a * (e : R)} : Set R) := by
    rw [Submodule.span_singleton_le_iff_mem, ← h.2.2, mem_span_singleton_left_iff]
    exact ⟨a, rfl⟩
  exact isSelfAdjoint_mul_of_span_left_le he h.1 hle

/-- Every $e$-core inverse is an outer inverse (Mosić–Deng–Ma 2018, Theorem 2.1). -/
theorem IsECoreInverse.isOuterInverse {a x : R} {e : Rˣ} (he : IsSelfAdjoint (e : R))
    (h : IsECoreInverse a e x) : IsOuterInverse a x := by
  obtain ⟨s, hs⟩ := mem_span_singleton_left_iff.mp
    (h.2.2.le (Submodule.subset_span rfl) : x ∈ Submodule.span R ({star a * (e : R)} : Set R))
  have hst : (e : R) * a * x = star x * star a * (e : R) := by
    have h0 := (h.isSelfAdjoint_mul he).star_eq
    rw [star_mul, star_mul, he.star_eq] at h0
    simpa only [mul_assoc] using h0.symm
  have h2 : star a * star x * star a = star a := by
    simpa only [star_mul, mul_assoc] using congrArg star h.1.eq
  rw [isOuterInverse_iff]
  calc x * a * x = s * star a * ((e : R) * a * x) := by
        nth_rw 1 [← hs]; simp only [mul_assoc]
    _ = s * star a * (star x * star a * (e : R)) := by rw [hst]
    _ = s * (star a * star x * star a) * (e : R) := by simp only [mul_assoc]
    _ = s * (star a * (e : R)) := by rw [h2]; simp only [mul_assoc]
    _ = x := hs

/-- Every $e$-core inverse is a `{1,2}`-inverse (Mosić–Deng–Ma 2018, Theorem 2.1). -/
theorem IsECoreInverse.isSemigroupInverse {a x : R} {e : Rˣ} (he : IsSelfAdjoint (e : R))
    (h : IsECoreInverse a e x) : IsSemigroupInverse a x :=
  isSemigroupInverse_iff_inner_outer.mpr ⟨h.1, h.isOuterInverse he⟩

/-- Characterization of $a^{\mathrm{core},e}$ as
$a^{(1,2)}_{\mathrm{rprin}=a\mathcal{R},\mathrm{lprin}=\mathcal{R}a^*e}$. -/
theorem isECoreInverse_iff_isReflexiveRprinLprinInverse {a x : R} {e : Rˣ}
    (he : IsSelfAdjoint (e : R)) :
    IsECoreInverse a e x ↔
      IsReflexiveRprinLprinInverse a (Submodule.span Rᵐᵒᵖ ({a} : Set R))
        (Submodule.span R ({star a * (e : R)} : Set R)) x := by
  rw [isReflexiveRprinLprinInverse_iff]
  exact ⟨fun h ↦ ⟨h.isSemigroupInverse he, h.2.1, h.2.2⟩,
    fun ⟨hs, hr, hl⟩ ↦ ⟨hs.isInnerInverse_left, hr, hl⟩⟩

/-- Characterization of $a^{\mathrm{core},e}$ as
$a^{(1,2)}_{\mathrm{rprin}=a\mathcal{R},\mathrm{rann}=\mathrm{rann}(a^*e)}$. -/
theorem isECoreInverse_iff_isReflexiveRprinRannInverse {a x : R} {e : Rˣ}
    (he : IsSelfAdjoint (e : R)) :
    IsECoreInverse a e x ↔
      IsReflexiveRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({a} : Set R))
        (elemRightAnnihilator (star a * (e : R))) x := by
  rw [isReflexiveRprinRannInverse_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hs, hr, ht⟩ ↦ ?_⟩
  · refine ⟨h.isSemigroupInverse he, h.2.1, ?_⟩
    rw [← rightAnnihilator_span_singleton_left x, h.2.2, rightAnnihilator_span_singleton_left]
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    have heax := isSelfAdjoint_mul_of_rann_le he hx (ho.ideal_annihilator_eqs.1.trans ht).ge
    exact ⟨hx, hr, ho.ideal_annihilator_eqs.2.2.1.symm.trans (weighted_oneThree_lprin he hx heax)⟩

/-- Characterization of $a^{\mathrm{core},e}$ as
$a^{(1,2)}_{\mathrm{lprin}=\mathcal{R}a^*e,\mathrm{lann}=\mathrm{lann}(a)}$. -/
theorem isECoreInverse_iff_isReflexiveLprinLannInverse {a x : R} {e : Rˣ}
    (he : IsSelfAdjoint (e : R)) :
    IsECoreInverse a e x ↔
      IsReflexiveLprinLannInverse a (Submodule.span R ({star a * (e : R)} : Set R))
        (elemLeftAnnihilator a) x := by
  rw [isReflexiveLprinLannInverse_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hs, hl, ht⟩ ↦ ?_⟩
  · refine ⟨h.isSemigroupInverse he, h.2.2, ?_⟩
    rw [← leftAnnihilator_span_singleton_right x, h.2.1, leftAnnihilator_span_singleton_right]
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    have hxa : Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) :=
      (span_right_xa_eq_iff_lann_eq hx).mpr (ho.ideal_annihilator_eqs.2.2.2.trans ht)
    exact ⟨hx, ho.ideal_annihilator_eqs.2.1.symm.trans hxa, hl⟩

/-- Characterization of $a^{\mathrm{core},e}$ as
$a^{(1,2)}_{\mathrm{lann}=\mathrm{lann}(a),\mathrm{rann}=\mathrm{rann}(a^*e)}$. -/
theorem isECoreInverse_iff_isReflexiveRannLannInverse {a x : R} {e : Rˣ}
    (he : IsSelfAdjoint (e : R)) :
    IsECoreInverse a e x ↔
      IsReflexiveRannLannInverse a (elemRightAnnihilator (star a * (e : R)))
        (elemLeftAnnihilator a) x := by
  rw [isReflexiveRannLannInverse_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hs, ht, ht'⟩ ↦ ?_⟩
  · refine ⟨h.isSemigroupInverse he, ?_, ?_⟩
    · rw [← rightAnnihilator_span_singleton_left x, h.2.2, rightAnnihilator_span_singleton_left]
    · rw [← leftAnnihilator_span_singleton_right x, h.2.1, leftAnnihilator_span_singleton_right]
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    have heax := isSelfAdjoint_mul_of_rann_le he hx (ho.ideal_annihilator_eqs.1.trans ht).ge
    have hxa : Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) :=
      (span_right_xa_eq_iff_lann_eq hx).mpr (ho.ideal_annihilator_eqs.2.2.2.trans ht')
    exact ⟨hx, ho.ideal_annihilator_eqs.2.1.symm.trans hxa,
      ho.ideal_annihilator_eqs.2.2.1.symm.trans (weighted_oneThree_lprin he hx heax)⟩

/-- Uniqueness of the $e$-core inverse for a self-adjoint unit `e`. -/
theorem IsECoreInverse.unique {a x₁ x₂ : R} {e : Rˣ} (he : IsSelfAdjoint (e : R))
    (h₁ : IsECoreInverse a e x₁) (h₂ : IsECoreInverse a e x₂) : x₁ = x₂ :=
  ((isECoreInverse_iff_isReflexiveRprinLprinInverse he).mp h₁).unique
    ((isECoreInverse_iff_isReflexiveRprinLprinInverse he).mp h₂)

lemma IsECoreInverse.eq_eCoreInverse {a x : R} {e : Rˣ} (he : IsSelfAdjoint (e : R))
    (h : IsECoreInverse a e x) : x = eCoreInverse a e :=
  h.unique he (HasECoreInverse.eCoreInverse_spec ⟨x, h⟩)

lemma HasECoreInverse.existsUnique {a : R} {e : Rˣ} (he : IsSelfAdjoint (e : R))
    (h : HasECoreInverse a e) : ∃! x : R, IsECoreInverse a e x :=
  ⟨_, h.eCoreInverse_spec, fun _ hy ↦ hy.eq_eCoreInverse he⟩

lemma HasECoreInverse.eCoreInverse_eq_reflexiveRprinLprinInverse {a : R} {e : Rˣ}
    (he : IsSelfAdjoint (e : R)) (h : HasECoreInverse a e) :
    eCoreInverse a e =
      reflexiveRprinLprinInverse a (Submodule.span Rᵐᵒᵖ ({a} : Set R))
        (Submodule.span R ({star a * (e : R)} : Set R)) :=
  ((isECoreInverse_iff_isReflexiveRprinLprinInverse he).mp
    h.eCoreInverse_spec).eq_reflexiveRprinLprinInverse

lemma HasECoreInverse.eCoreInverse_eq_reflexiveRprinRannInverse {a : R} {e : Rˣ}
    (he : IsSelfAdjoint (e : R)) (h : HasECoreInverse a e) :
    eCoreInverse a e =
      reflexiveRprinRannInverse a (Submodule.span Rᵐᵒᵖ ({a} : Set R))
        (elemRightAnnihilator (star a * (e : R))) :=
  ((isECoreInverse_iff_isReflexiveRprinRannInverse he).mp
    h.eCoreInverse_spec).eq_reflexiveRprinRannInverse

lemma HasECoreInverse.eCoreInverse_eq_reflexiveLprinLannInverse {a : R} {e : Rˣ}
    (he : IsSelfAdjoint (e : R)) (h : HasECoreInverse a e) :
    eCoreInverse a e =
      reflexiveLprinLannInverse a (Submodule.span R ({star a * (e : R)} : Set R))
        (elemLeftAnnihilator a) :=
  ((isECoreInverse_iff_isReflexiveLprinLannInverse he).mp
    h.eCoreInverse_spec).eq_reflexiveLprinLannInverse

lemma HasECoreInverse.eCoreInverse_eq_reflexiveRannLannInverse {a : R} {e : Rˣ}
    (he : IsSelfAdjoint (e : R)) (h : HasECoreInverse a e) :
    eCoreInverse a e =
      reflexiveRannLannInverse a (elemRightAnnihilator (star a * (e : R)))
        (elemLeftAnnihilator a) :=
  ((isECoreInverse_iff_isReflexiveRannLannInverse he).mp
    h.eCoreInverse_spec).eq_reflexiveRannLannInverse

/-- Section 7.2.2 `4 × 4` projector and inclusion characterization for the $e$-core inverse
(`(E eCI 1p)–(4p)` and `(E eCI 1a)–(4a)`). -/
theorem isECoreInverse_iff_projector_and_inclusion {a x : R} {e : Rˣ}
    (he : IsSelfAdjoint (e : R)) :
    IsECoreInverse a e x ↔
      ((EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star a * (e : R))).toAddSubgroup ∧
          EqProjector (mulLeft (x * a)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x))
            (Submodule.span R ({star a * (e : R)} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup) ∨
        (EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator (star a * (e : R))).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x))
            (Submodule.span R ({star a * (e : R)} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulLeft (x * a)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup)) ∧
      (Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a} : Set R) ∨
        elemLeftAnnihilator a ≤ elemLeftAnnihilator x ∨
        Submodule.span R ({x} : Set R) ≤ Submodule.span R ({star a * (e : R)} : Set R) ∨
        elemRightAnnihilator (star a * (e : R)) ≤ elemRightAnnihilator x) := by
  simp only [eqProj_mulLeft_ax_weighted_iff he, eqProj_mulRight_ax_weighted_iff he,
    eqProj_mulLeft_xa_core_iff, eqProj_mulRight_xa_core_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hP, hA⟩ ↦ ?_⟩
  · have ho := h.isOuterInverse he
    exact ⟨Or.inl ⟨⟨h.1, h.isSelfAdjoint_mul he⟩,
      ⟨h.1, ho.ideal_annihilator_eqs.2.1.trans h.2.1⟩⟩, Or.inl h.2.1.le⟩
  · have hcore : IsInnerInverse a x ∧ IsSelfAdjoint ((e : R) * a * x) ∧
        Submodule.span Rᵐᵒᵖ ({x * a} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) := by
      rcases hP with ⟨⟨hx, heax⟩, ⟨_, hxa⟩⟩ | ⟨⟨hx, heax⟩, ⟨_, hxa⟩⟩ |
        ⟨⟨hx, heax⟩, ⟨_, hxa⟩⟩ | ⟨⟨hx, heax⟩, ⟨_, hxa⟩⟩ <;> exact ⟨hx, heax, hxa⟩
    rcases hcore with ⟨hx, heax, hxa⟩
    have ho : IsOuterInverse a x := by
      rcases hA with h1 | h2 | h3 | h4
      · exact isOuter_of_span_right_le hx (hxa.symm ▸ h1)
      · exact isOuter_of_lann_le hx (((span_right_xa_eq_iff_lann_eq hx).mp hxa).symm ▸ h2)
      · exact isOuter_of_span_left_le hx ((weighted_oneThree_lprin he hx heax).symm ▸ h3)
      · exact isOuter_of_rann_le hx ((weighted_oneThree_rann he hx heax).symm ▸ h4)
    exact ⟨hx, ho.ideal_annihilator_eqs.2.1.symm.trans hxa,
      ho.ideal_annihilator_eqs.2.2.1.symm.trans (weighted_oneThree_lprin he hx heax)⟩

/-! #### The $f$-dual core inverse -/

/-- The $f$-dual core inverse predicate: `x ∈ a{1}`, `x * R = f⁻¹ * star a * R`, and
`R * x = R * a`. -/
def IsFDualCoreInverse (a : R) (f : Rˣ) (x : R) : Prop :=
  IsInnerInverse a x ∧
    Submodule.span Rᵐᵒᵖ ({x} : Set R) =
      Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R) ∧
    Submodule.span R ({x} : Set R) = Submodule.span R ({a} : Set R)

theorem isFDualCoreInverse_def (a : R) (f : Rˣ) (x : R) :
    IsFDualCoreInverse a f x =
      (IsInnerInverse a x ∧
        Submodule.span Rᵐᵒᵖ ({x} : Set R) =
          Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R) ∧
        Submodule.span R ({x} : Set R) = Submodule.span R ({a} : Set R)) := (rfl)

@[simp, grind =]
theorem isFDualCoreInverse_iff {a : R} {f : Rˣ} {x : R} :
    IsFDualCoreInverse a f x ↔
      a * x * a = a ∧
        Submodule.span Rᵐᵒᵖ ({x} : Set R) =
          Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R) ∧
        Submodule.span R ({x} : Set R) = Submodule.span R ({a} : Set R) := by
  rw [isFDualCoreInverse_def, isInnerInverse_iff]

/-- Existence of the $f$-dual core inverse $a_{\mathrm{core},f}$. -/
def HasFDualCoreInverse (a : R) (f : Rˣ) : Prop :=
  ∃ x : R, IsFDualCoreInverse a f x

theorem hasFDualCoreInverse_def (a : R) (f : Rˣ) :
    HasFDualCoreInverse a f = ∃ x : R, IsFDualCoreInverse a f x := (rfl)

@[grind =]
theorem hasFDualCoreInverse_iff {a : R} {f : Rˣ} :
    HasFDualCoreInverse a f ↔ ∃ x : R, IsFDualCoreInverse a f x := Iff.rfl

/-- Chosen $f$-dual core inverse $a_{\mathrm{core},f}$, defaulting to `0` if none exists. -/
noncomputable def fDualCoreInverse (a : R) (f : Rˣ) : R := by
  classical exact if h : HasFDualCoreInverse a f then
    Classical.choose (hasFDualCoreInverse_iff.mp h) else 0

theorem fDualCoreInverse_def (a : R) (f : Rˣ) :
    fDualCoreInverse a f = (by
      classical exact if h : HasFDualCoreInverse a f then
        Classical.choose (hasFDualCoreInverse_iff.mp h) else 0) := (rfl)

lemma HasFDualCoreInverse.fDualCoreInverse_spec {a : R} {f : Rˣ} (h : HasFDualCoreInverse a f) :
    IsFDualCoreInverse a f (fDualCoreInverse a f) := by
  rw [fDualCoreInverse_def]; split_ifs
  exact Classical.choose_spec (hasFDualCoreInverse_iff.mp h)

lemma fDualCoreInverse_eq_zero_of_not {a : R} {f : Rˣ} (h : ¬ HasFDualCoreInverse a f) :
    fDualCoreInverse a f = 0 := by
  rw [fDualCoreInverse_def]; split_ifs; rfl

/-- Specialization at $f = 1$: `IsFDualCoreInverse a 1 x` coincides with
`StarRing.IsDualCoreInverseOf a x`. -/
theorem isFDualCoreInverse_one_iff_isDualCoreInverseOf {a x : R} :
    IsFDualCoreInverse a 1 x ↔ StarRing.IsDualCoreInverseOf a x := by
  rw [isFDualCoreInverse_iff, StarRing.isDualCoreInverseOf_iff_span, inv_one, Units.val_one,
    one_mul]

/-- Existence specialization $a_{\mathrm{core},1} = a_{\mathrm{core}}$. -/
theorem hasFDualCoreInverse_one_iff {a : R} :
    HasFDualCoreInverse a 1 ↔ StarRing.IsDualCoreInvertible a := by
  simp only [hasFDualCoreInverse_iff, StarRing.isDualCoreInvertible_iff,
    isFDualCoreInverse_one_iff_isDualCoreInverseOf]

/-- Witness equality $a_{\mathrm{core},1} = a_{\mathrm{core}}$. -/
theorem fDualCoreInverse_one (a : R) : fDualCoreInverse a 1 = StarRing.dualCoreInverse a := by
  by_cases h : StarRing.IsDualCoreInvertible a
  · exact (isFDualCoreInverse_one_iff_isDualCoreInverseOf.mp
      ((hasFDualCoreInverse_one_iff.mpr h).fDualCoreInverse_spec)).eq_dualCoreInverse
  · rw [fDualCoreInverse_eq_zero_of_not (mt hasFDualCoreInverse_one_iff.mp h),
      StarRing.dualCoreInverse_eq_zero_of_not_isDualCoreInvertible h]

/-- Self-adjointness of `f * x * a` for any $f$-dual core inverse `x` of `a`
(Mosić–Deng–Ma 2018). -/
theorem IsFDualCoreInverse.isSelfAdjoint_mul {a x : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R))
    (h : IsFDualCoreInverse a f x) : IsSelfAdjoint ((f : R) * x * a) := by
  have hle : Submodule.span Rᵐᵒᵖ ({x * a} : Set R) ≤
      Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R) := by
    rw [Submodule.span_singleton_le_iff_mem, ← h.2.1, mem_span_singleton_right_iff]
    exact ⟨a, rfl⟩
  exact isSelfAdjoint_mul_of_span_right_le hf h.1 hle

/-- Every $f$-dual core inverse is an outer inverse (Mosić–Deng–Ma 2018, Theorem 2.2). -/
theorem IsFDualCoreInverse.isOuterInverse {a x : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R))
    (h : IsFDualCoreInverse a f x) : IsOuterInverse a x := by
  obtain ⟨t, ht⟩ := mem_span_singleton_right_iff.mp
    (h.2.1.le (Submodule.subset_span rfl) :
      x ∈ Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R))
  have hst : (f : R) * x * a = star a * star x * (f : R) := by
    have h0 := (h.isSelfAdjoint_mul hf).star_eq
    rw [star_mul, star_mul, hf.star_eq] at h0
    simpa only [mul_assoc] using h0.symm
  have h2 : star a * star x * star a = star a := by
    simpa only [star_mul, mul_assoc] using congrArg star h.1.eq
  rw [isOuterInverse_iff]
  calc x * a * x
      = ((f⁻¹ : Rˣ) : R) * ((f : R) * x * a) * (((f⁻¹ : Rˣ) : R) * star a * t) := by
        nth_rw 2 [← ht]
        rw [← mul_assoc ((f⁻¹ : Rˣ) : R), ← mul_assoc ((f⁻¹ : Rˣ) : R), f.inv_mul, one_mul]
    _ = ((f⁻¹ : Rˣ) : R) * (star a * star x * (f : R)) * (((f⁻¹ : Rˣ) : R) * star a * t) := by
        rw [hst]
    _ = ((f⁻¹ : Rˣ) : R) * star a * star x * ((f : R) * ((f⁻¹ : Rˣ) : R)) * star a * t := by
        simp only [mul_assoc]
    _ = ((f⁻¹ : Rˣ) : R) * (star a * star x * star a) * t := by
        rw [f.mul_inv, mul_one]; simp only [mul_assoc]
    _ = ((f⁻¹ : Rˣ) : R) * star a * t := by rw [h2]
    _ = x := ht

/-- Every $f$-dual core inverse is a `{1,2}`-inverse (Mosić–Deng–Ma 2018, Theorem 2.2). -/
theorem IsFDualCoreInverse.isSemigroupInverse {a x : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R))
    (h : IsFDualCoreInverse a f x) : IsSemigroupInverse a x :=
  isSemigroupInverse_iff_inner_outer.mpr ⟨h.1, h.isOuterInverse hf⟩

/-- Characterization of $a_{\mathrm{core},f}$ as
$a^{(1,2)}_{\mathrm{rprin}=f^{-1}a^*\mathcal{R},\mathrm{lprin}=\mathcal{R}a}$. -/
theorem isFDualCoreInverse_iff_isReflexiveRprinLprinInverse {a x : R} {f : Rˣ}
    (hf : IsSelfAdjoint (f : R)) :
    IsFDualCoreInverse a f x ↔
      IsReflexiveRprinLprinInverse a
        (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R))
        (Submodule.span R ({a} : Set R)) x := by
  rw [isReflexiveRprinLprinInverse_iff]
  exact ⟨fun h ↦ ⟨h.isSemigroupInverse hf, h.2.1, h.2.2⟩,
    fun ⟨hs, hr, hl⟩ ↦ ⟨hs.isInnerInverse_left, hr, hl⟩⟩

/-- Characterization of $a_{\mathrm{core},f}$ as
$a^{(1,2)}_{\mathrm{rprin}=f^{-1}a^*\mathcal{R},\mathrm{rann}=\mathrm{rann}(a)}$. -/
theorem isFDualCoreInverse_iff_isReflexiveRprinRannInverse {a x : R} {f : Rˣ}
    (hf : IsSelfAdjoint (f : R)) :
    IsFDualCoreInverse a f x ↔
      IsReflexiveRprinRannInverse a
        (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R))
        (elemRightAnnihilator a) x := by
  rw [isReflexiveRprinRannInverse_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hs, hr, ht⟩ ↦ ?_⟩
  · refine ⟨h.isSemigroupInverse hf, h.2.1, ?_⟩
    rw [← rightAnnihilator_span_singleton_left x, h.2.2, rightAnnihilator_span_singleton_left]
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    have hax : Submodule.span R ({a * x} : Set R) = Submodule.span R ({a} : Set R) :=
      (span_left_ax_eq_iff_rann_eq hx).mpr (ho.ideal_annihilator_eqs.1.trans ht)
    exact ⟨hx, hr, ho.ideal_annihilator_eqs.2.2.1.symm.trans hax⟩

/-- Characterization of $a_{\mathrm{core},f}$ as
$a^{(1,2)}_{\mathrm{lprin}=\mathcal{R}a,\mathrm{lann}=\mathrm{lann}(f^{-1}a^*)}$. -/
theorem isFDualCoreInverse_iff_isReflexiveLprinLannInverse {a x : R} {f : Rˣ}
    (hf : IsSelfAdjoint (f : R)) :
    IsFDualCoreInverse a f x ↔
      IsReflexiveLprinLannInverse a (Submodule.span R ({a} : Set R))
        (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)) x := by
  rw [isReflexiveLprinLannInverse_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hs, hl, ht⟩ ↦ ?_⟩
  · refine ⟨h.isSemigroupInverse hf, h.2.2, ?_⟩
    rw [← leftAnnihilator_span_singleton_right x, h.2.1, leftAnnihilator_span_singleton_right]
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    have hfxa := isSelfAdjoint_mul_of_lann_le hf hx (ho.ideal_annihilator_eqs.2.2.2.trans ht).ge
    exact ⟨hx, ho.ideal_annihilator_eqs.2.1.symm.trans (weighted_oneFour_rprin hf hx hfxa), hl⟩

/-- Characterization of $a_{\mathrm{core},f}$ as
$a^{(1,2)}_{\mathrm{lann}=\mathrm{lann}(f^{-1}a^*),\mathrm{rann}=\mathrm{rann}(a)}$. -/
theorem isFDualCoreInverse_iff_isReflexiveRannLannInverse {a x : R} {f : Rˣ}
    (hf : IsSelfAdjoint (f : R)) :
    IsFDualCoreInverse a f x ↔
      IsReflexiveRannLannInverse a (elemRightAnnihilator a)
        (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)) x := by
  rw [isReflexiveRannLannInverse_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hs, ht, ht'⟩ ↦ ?_⟩
  · refine ⟨h.isSemigroupInverse hf, ?_, ?_⟩
    · rw [← rightAnnihilator_span_singleton_left x, h.2.2, rightAnnihilator_span_singleton_left]
    · rw [← leftAnnihilator_span_singleton_right x, h.2.1, leftAnnihilator_span_singleton_right]
  · have hx := hs.isInnerInverse_left
    have ho : IsOuterInverse a x := isOuterInverse_iff.mpr (isSemigroupInverse_iff.mp hs).2
    have hfxa := isSelfAdjoint_mul_of_lann_le hf hx (ho.ideal_annihilator_eqs.2.2.2.trans ht').ge
    have hax : Submodule.span R ({a * x} : Set R) = Submodule.span R ({a} : Set R) :=
      (span_left_ax_eq_iff_rann_eq hx).mpr (ho.ideal_annihilator_eqs.1.trans ht)
    exact ⟨hx, ho.ideal_annihilator_eqs.2.1.symm.trans (weighted_oneFour_rprin hf hx hfxa),
      ho.ideal_annihilator_eqs.2.2.1.symm.trans hax⟩

/-- Uniqueness of the $f$-dual core inverse for a self-adjoint unit `f`. -/
theorem IsFDualCoreInverse.unique {a x₁ x₂ : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R))
    (h₁ : IsFDualCoreInverse a f x₁) (h₂ : IsFDualCoreInverse a f x₂) : x₁ = x₂ :=
  ((isFDualCoreInverse_iff_isReflexiveRprinLprinInverse hf).mp h₁).unique
    ((isFDualCoreInverse_iff_isReflexiveRprinLprinInverse hf).mp h₂)

lemma IsFDualCoreInverse.eq_fDualCoreInverse {a x : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R))
    (h : IsFDualCoreInverse a f x) : x = fDualCoreInverse a f :=
  h.unique hf (HasFDualCoreInverse.fDualCoreInverse_spec ⟨x, h⟩)

lemma HasFDualCoreInverse.existsUnique {a : R} {f : Rˣ} (hf : IsSelfAdjoint (f : R))
    (h : HasFDualCoreInverse a f) : ∃! x : R, IsFDualCoreInverse a f x :=
  ⟨_, h.fDualCoreInverse_spec, fun _ hy ↦ hy.eq_fDualCoreInverse hf⟩

lemma HasFDualCoreInverse.fDualCoreInverse_eq_reflexiveRprinLprinInverse {a : R} {f : Rˣ}
    (hf : IsSelfAdjoint (f : R)) (h : HasFDualCoreInverse a f) :
    fDualCoreInverse a f =
      reflexiveRprinLprinInverse a
        (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R))
        (Submodule.span R ({a} : Set R)) :=
  ((isFDualCoreInverse_iff_isReflexiveRprinLprinInverse hf).mp
    h.fDualCoreInverse_spec).eq_reflexiveRprinLprinInverse

lemma HasFDualCoreInverse.fDualCoreInverse_eq_reflexiveRprinRannInverse {a : R} {f : Rˣ}
    (hf : IsSelfAdjoint (f : R)) (h : HasFDualCoreInverse a f) :
    fDualCoreInverse a f =
      reflexiveRprinRannInverse a
        (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R))
        (elemRightAnnihilator a) :=
  ((isFDualCoreInverse_iff_isReflexiveRprinRannInverse hf).mp
    h.fDualCoreInverse_spec).eq_reflexiveRprinRannInverse

lemma HasFDualCoreInverse.fDualCoreInverse_eq_reflexiveLprinLannInverse {a : R} {f : Rˣ}
    (hf : IsSelfAdjoint (f : R)) (h : HasFDualCoreInverse a f) :
    fDualCoreInverse a f =
      reflexiveLprinLannInverse a (Submodule.span R ({a} : Set R))
        (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)) :=
  ((isFDualCoreInverse_iff_isReflexiveLprinLannInverse hf).mp
    h.fDualCoreInverse_spec).eq_reflexiveLprinLannInverse

lemma HasFDualCoreInverse.fDualCoreInverse_eq_reflexiveRannLannInverse {a : R} {f : Rˣ}
    (hf : IsSelfAdjoint (f : R)) (h : HasFDualCoreInverse a f) :
    fDualCoreInverse a f =
      reflexiveRannLannInverse a (elemRightAnnihilator a)
        (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)) :=
  ((isFDualCoreInverse_iff_isReflexiveRannLannInverse hf).mp
    h.fDualCoreInverse_spec).eq_reflexiveRannLannInverse

/-- Section 7.2.2 `4 × 4` projector and inclusion characterization for the $f$-dual core inverse
(`(E fDCI 1p)–(4p)` and `(E fDCI 1a)–(4a)`). -/
theorem isFDualCoreInverse_iff_projector_and_inclusion {a x : R} {f : Rˣ}
    (hf : IsSelfAdjoint (f : R)) :
    IsFDualCoreInverse a f x ↔
      ((EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup ∧
          EqProjector (mulLeft (x * a))
            (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)).toAddSubgroup) ∨
        (EqProjector (mulLeft (a * x)) (Submodule.span Rᵐᵒᵖ ({a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup ∧
          EqProjector (mulRight (x * a)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a)).toAddSubgroup) ∨
        (EqProjector (mulRight (a * x)) (Submodule.span R ({a} : Set R)).toAddSubgroup
            (elemLeftAnnihilator a).toAddSubgroup ∧
          EqProjector (mulLeft (x * a))
            (Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R)).toAddSubgroup
            (elemRightAnnihilator a).toAddSubgroup)) ∧
      (Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤
          Submodule.span Rᵐᵒᵖ ({((f⁻¹ : Rˣ) : R) * star a} : Set R) ∨
        elemLeftAnnihilator (((f⁻¹ : Rˣ) : R) * star a) ≤ elemLeftAnnihilator x ∨
        Submodule.span R ({x} : Set R) ≤ Submodule.span R ({a} : Set R) ∨
        elemRightAnnihilator a ≤ elemRightAnnihilator x) := by
  simp only [eqProj_mulLeft_ax_dualCore_iff, eqProj_mulRight_ax_dualCore_iff,
    eqProj_mulLeft_xa_weighted_iff hf, eqProj_mulRight_xa_weighted_iff hf]
  refine ⟨fun h ↦ ?_, fun ⟨hP, hA⟩ ↦ ?_⟩
  · have ho := h.isOuterInverse hf
    exact ⟨Or.inl ⟨⟨h.1, ho.ideal_annihilator_eqs.2.2.1.trans h.2.2⟩,
      ⟨h.1, h.isSelfAdjoint_mul hf⟩⟩, Or.inl h.2.1.le⟩
  · have hdcore : IsInnerInverse a x ∧ IsSelfAdjoint ((f : R) * x * a) ∧
        Submodule.span R ({a * x} : Set R) = Submodule.span R ({a} : Set R) := by
      rcases hP with ⟨⟨hx, hax⟩, ⟨_, hfxa⟩⟩ | ⟨⟨hx, hax⟩, ⟨_, hfxa⟩⟩ |
        ⟨⟨hx, hax⟩, ⟨_, hfxa⟩⟩ | ⟨⟨hx, hax⟩, ⟨_, hfxa⟩⟩ <;> exact ⟨hx, hfxa, hax⟩
    rcases hdcore with ⟨hx, hfxa, hax⟩
    have ho : IsOuterInverse a x := by
      rcases hA with h1 | h2 | h3 | h4
      · exact isOuter_of_span_right_le hx ((weighted_oneFour_rprin hf hx hfxa).symm ▸ h1)
      · exact isOuter_of_lann_le hx ((weighted_oneFour_lann hf hx hfxa).symm ▸ h2)
      · exact isOuter_of_span_left_le hx (hax.symm ▸ h3)
      · exact isOuter_of_rann_le hx (((span_left_ax_eq_iff_rann_eq hx).mp hax).symm ▸ h4)
    exact ⟨hx, ho.ideal_annihilator_eqs.2.1.symm.trans (weighted_oneFour_rprin hf hx hfxa),
      ho.ideal_annihilator_eqs.2.2.1.symm.trans hax⟩

end WeightedCoreAndDualCore

end Papers.arxiv_2304_06149
