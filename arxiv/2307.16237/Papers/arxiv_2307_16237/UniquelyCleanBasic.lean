module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jian Cui, Peter Danchev, and Danya Jin, "Rings whose Nil-Clean and Clean Elements are Uniquely
Nil-Clean", arXiv:2307.16237 (v1), https://arxiv.org/abs/2307.16237. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Idempotents.UniquelyClean.Basic

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.TFAE
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Clean, Exchange, Semipotent, Boolean, and Uniquely (Nil-)Clean Rings

Local companion module inside `namespace Papers.arxiv_2307_16237` preserving the local API for
Boolean rings, semipotent rings, Nicholson exchange rings, clean / strongly clean / uniquely clean /
uniquely nil-clean elements and rings, and Diesl's abelian characterization of uniquely nil-clean
rings, backed by `PaperLib`.

## Main declarations

* `Ideal.exists_isIdempotentElem_mk_eq_of_isNil`: idempotent lifting modulo a nil two-sided ideal.
* `Ring.IsBoolean`, `Ring.isBoolean_iff`, `Ring.IsBoolean.eq_zero_of_isNilpotent`: Boolean
  semirings/rings and vanishing of nilpotents.
* `IsSemipotentRing`, `isSemipotentRing_iff_exists_mul_right`, `Ring.IsExchangeRing`: semipotent
  and exchange rings.
* `Ring.IsCleanElem`, `Ring.isCleanElem_iff`, `Ring.IsCleanElem.map`, `Ring.IsStronglyCleanElem`,
  `Ring.IsStronglyCleanElem.isCleanElem`, `Ring.isStronglyCleanElem_of_isUnit`, `Ring.IsCleanRing`,
  `Ring.IsUniquelyCleanElem`, `Ring.isUniquelyCleanElem_iff`, `Ring.IsUniquelyCleanRing`,
  `Ring.isUniquelyCleanRing_iff`, `IsIdempotentElem.isStronglyCleanElem`,
  `IsIdempotentElem.mem_center_of_isUniquelyCleanElem_add_one`: clean, strongly clean, and
  uniquely clean elements and rings.
* `Ring.IsUniquelyNilCleanElement`, `Ring.isUniquelyNilCleanElement_iff`,
  `Ring.IsUniquelyNilCleanElement.isNilCleanElement`, `Ring.IsUniquelyNilCleanRing`,
  `RingEquiv.isUniquelyNilCleanElement_iff`,
  `IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center`,
  `Ring.isUniquelyNilCleanRing_tfae_abelian`: uniquely nil-clean elements/rings, Corollary 2.4
  (`main.tex` lines 300–303), and Diesl's characterization.
-/

public section

open PaperLib

namespace Papers.arxiv_2307_16237

/-! ### 1. Idempotent Lifting Modulo Nil Two-Sided Ideals -/

namespace Ideal

/-- Lifting idempotents modulo a nil two-sided ideal `I`: every idempotent of `R ⧸ I` is the image
of an idempotent of `R`. -/
theorem exists_isIdempotentElem_mk_eq_of_isNil {R : Type*} [Ring R] (I : _root_.Ideal R)
    [I.IsTwoSided] (hI : ∀ x ∈ I, IsNilpotent x) {ebar : R ⧸ I}
    (hebar : IsIdempotentElem ebar) :
    ∃ e : R, IsIdempotentElem e ∧ _root_.Ideal.Quotient.mk I e = ebar :=
  PaperLib.Ideal.exists_isIdempotentElem_mk_eq_of_isNil I hI hebar

end Ideal

/-! ### 2. Boolean Rings (`Ring.IsBoolean`) -/

namespace Ring

/-- A semiring `R` is *Boolean* if every element of `R` is idempotent. -/
class IsBoolean (R : Type*) [Semiring R] : Prop where
  /-- Every element of a Boolean semiring is idempotent. -/
  isIdempotentElem : ∀ x : R, IsIdempotentElem x

section Boolean

variable {R : Type*} [Semiring R]

/-- Unfolding characterization of `Ring.IsBoolean`. -/
theorem isBoolean_iff : Ring.IsBoolean R ↔ ∀ x : R, IsIdempotentElem x :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- In a Boolean ring, the only nilpotent element is `0`. -/
theorem IsBoolean.eq_zero_of_isNilpotent {S : Type*} [Ring S] [Ring.IsBoolean S] {x : S}
    (hx : IsNilpotent x) : x = 0 := by
  let _ : PaperLib.Ring.IsBoolean S := ⟨Ring.IsBoolean.isIdempotentElem⟩
  exact PaperLib.Ring.IsBoolean.eq_zero_of_isNilpotent hx

/-- Every `BooleanRing` satisfies `Ring.IsBoolean`. -/
instance (priority := 100) instIsBooleanOfBooleanRing {B : Type*} [BooleanRing B] :
    Ring.IsBoolean B where
  isIdempotentElem := BooleanRing.isIdempotentElem

/-- `ZMod 2` is a Boolean ring (`Ring.IsBoolean (ZMod 2)`). -/
instance instIsBooleanZModTwo : Ring.IsBoolean (ZMod 2) where
  isIdempotentElem x := PaperLib.ZMod.instIsBooleanTwo.isIdempotentElem x

end Boolean

end Ring

/-! ### 3. Semipotent and Exchange Rings -/

/-- A ring `R` is *semipotent* (or *$I_0$-ring*) if every principal right ideal not contained in
the Jacobson radical `_root_.Ring.jacobson R` contains a nonzero idempotent. -/
class IsSemipotentRing (R : Type*) [Ring R] : Prop where
  /-- Every element outside `_root_.Ring.jacobson R` has a nonzero idempotent right multiple. -/
  exists_mul_right :
    ∀ a : R, a ∉ _root_.Ring.jacobson R → ∃ t : R, a * t ≠ 0 ∧ IsIdempotentElem (a * t)

/-- Unfolding characterization of `IsSemipotentRing`. -/
theorem isSemipotentRing_iff_exists_mul_right {R : Type*} [Ring R] :
    IsSemipotentRing R ↔
      ∀ a : R, a ∉ _root_.Ring.jacobson R → ∃ t : R, a * t ≠ 0 ∧ IsIdempotentElem (a * t) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

namespace Ring

/-- A ring `R` is an *exchange ring* (Nicholson) if for every `x : R` there exists an idempotent
`e ∈ x R` such that `1 - e ∈ (1 - x) R`. -/
class IsExchangeRing (R : Type*) [Ring R] : Prop where
  /-- Right exchange property for every element of `R`. -/
  exists_isIdempotentElem :
    ∀ x : R, ∃ e : R, IsIdempotentElem e ∧ (∃ r : R, e = x * r) ∧
      (∃ s : R, 1 - e = (1 - x) * s)

private lemma mem_jacobson_of_forall_exists_one_add_mul_right {R : Type*} [Ring R] {a : R}
    (h : ∀ y : R, ∃ s : R, (1 + a * y) * s = 1) : a ∈ _root_.Ring.jacobson R := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun y ↦ ?_
  obtain ⟨s, hs⟩ := h y
  have hs_eq : 1 + a * (-(y * s)) = s := by
    have hkey : 1 + a * (-(y * s)) - s = 1 - (1 + a * y) * s := by noncomm_ring
    rwa [hs, sub_self, sub_eq_zero] at hkey
  obtain ⟨w, hw⟩ := h (-(y * s))
  rw [hs_eq] at hw
  have hw_eq : w = 1 + a * y := by
    calc w = ((1 + a * y) * s) * w := by rw [hs, one_mul]
      _ = (1 + a * y) * (s * w) := mul_assoc _ _ _
      _ = 1 + a * y := by rw [hw, mul_one]
  exact ⟨⟨1 + a * y, s, hs, by rw [← hw_eq]; exact hw⟩, rfl⟩

end Ring

/-- Every exchange ring is semipotent. -/
instance (priority := 100) IsExchangeRing.toIsSemipotentRing {R : Type*} [Ring R]
    [Ring.IsExchangeRing R] : IsSemipotentRing R where
  exists_mul_right a ha := by
    have hex : ∃ y : R, ∀ s : R, (1 + a * y) * s ≠ 1 := by
      by_contra hall
      push Not at hall
      exact ha (Ring.mem_jacobson_of_forall_exists_one_add_mul_right hall)
    obtain ⟨y, hy⟩ := hex
    obtain ⟨e, he, ⟨r, hr⟩, ⟨s, hs⟩⟩ := Ring.IsExchangeRing.exists_isIdempotentElem (-(a * y))
    have he_ne : e ≠ 0 := by
      intro he0
      have h1 : (1 + a * y) * s = 1 := by
        calc (1 + a * y) * s = (1 - -(a * y)) * s := by rw [sub_neg_eq_add]
          _ = 1 - e := hs.symm
          _ = 1 := by rw [he0, sub_zero]
      exact hy s h1
    refine ⟨-(y * r), ?_, ?_⟩
    · have heq : a * -(y * r) = e := by rw [hr]; noncomm_ring
      rwa [heq]
    · have heq : a * -(y * r) = e := by rw [hr]; noncomm_ring
      rwa [heq]

/-! ### 4. Clean, Strongly Clean, and Uniquely Clean Elements and Rings -/

namespace Ring

section CleanDefs

variable {R S : Type*} [Ring R] [Ring S]

/-- An element `x` of a ring `R` is *clean* if `x = e + u` for an idempotent `e` and a unit `u`. -/
inductive IsCleanElem {T : Type*} [Ring T] (x : T) : Prop where
  /-- Witness that `x = e + u` for an idempotent `e` and a unit `u`. -/
  | intro : (∃ e u : T, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u) → IsCleanElem x

/-- Unfolding characterization of `Ring.IsCleanElem`. -/
theorem isCleanElem_iff {x : R} :
    IsCleanElem x ↔ ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Ring homomorphisms preserve clean elements. -/
theorem IsCleanElem.map (φ : R →+* S) {x : R} (hx : IsCleanElem x) : IsCleanElem (φ x) :=
  ⟨_root_.Ring.IsCleanElem.map φ (isCleanElem_iff.mp hx)⟩

/-- An element `x` of a ring `R` is *strongly clean* if `x = e + u` for a commuting idempotent `e`
and unit `u`. -/
inductive IsStronglyCleanElem {T : Type*} [Ring T] (x : T) : Prop where
  /-- Witness that `x = e + u` for a commuting idempotent `e` and unit `u`. -/
  | intro : (∃ e u : T, IsIdempotentElem e ∧ IsUnit u ∧ Commute e u ∧ x = e + u) →
      IsStronglyCleanElem x

/-- Every strongly clean element is clean. -/
theorem IsStronglyCleanElem.isCleanElem {x : R} (hx : IsStronglyCleanElem x) : IsCleanElem x :=
  ⟨_root_.Ring.IsStronglyCleanElem.isCleanElem hx.1⟩

/-- Every unit is strongly clean (`u = 0 + u`). -/
theorem isStronglyCleanElem_of_isUnit {u : R} (hu : IsUnit u) : IsStronglyCleanElem u :=
  ⟨_root_.Ring.isStronglyCleanElem_of_isUnit hu⟩

/-- A ring `R` is *clean* if every element of `R` is clean. -/
class IsCleanRing (T : Type*) [Ring T] : Prop where
  /-- Every element of a clean ring is clean. -/
  isCleanElem : ∀ x : T, IsCleanElem x

/-- Every nil-clean ring is clean. -/
instance (priority := 100) IsNilCleanRing.toIsCleanRing [PaperLib.Ring.IsNilCleanRing R] :
    IsCleanRing R where
  isCleanElem x := ⟨PaperLib.Ring.IsNilCleanRing.exists_isIdempotentElem_isUnit_add x⟩

/-- Every clean ring is an exchange ring (Nicholson). -/
instance (priority := 100) IsCleanRing.toIsExchangeRing [IsCleanRing R] : IsExchangeRing R where
  exists_isIdempotentElem x := by
    obtain ⟨f, u, hf, hu, hxu⟩ := isCleanElem_iff.mp (IsCleanRing.isCleanElem x)
    obtain ⟨w, rfl⟩ := hu
    let e : R := (w : R) * (1 - f) * (↑w⁻¹ : R)
    have he : IsIdempotentElem e := by
      change ((w : R) * (1 - f) * (↑w⁻¹ : R)) * ((w : R) * (1 - f) * (↑w⁻¹ : R)) = _
      calc (w : R) * (1 - f) * (↑w⁻¹ : R) * ((w : R) * (1 - f) * (↑w⁻¹ : R))
          = (w : R) * (1 - f) * ((↑w⁻¹ : R) * (w : R)) * (1 - f) * (↑w⁻¹ : R) := by noncomm_ring
        _ = (w : R) * ((1 - f) * (1 - f)) * (↑w⁻¹ : R) := by rw [Units.inv_mul]; noncomm_ring
        _ = (w : R) * (1 - f) * (↑w⁻¹ : R) := by rw [hf.one_sub.eq]
    have hr : e = x * ((1 - f) * (↑w⁻¹ : R)) := by
      calc e = (w : R) * (1 - f) * (↑w⁻¹ : R) := rfl
        _ = (f * (1 - f) + (w : R) * (1 - f)) * (↑w⁻¹ : R) := by
              rw [hf.mul_one_sub_self, zero_add]
        _ = (f + (w : R)) * ((1 - f) * (↑w⁻¹ : R)) := by noncomm_ring
        _ = x * ((1 - f) * (↑w⁻¹ : R)) := by rw [← hxu]
    have h1e : 1 - e = (w : R) * f * (↑w⁻¹ : R) := by
      calc 1 - e = (w : R) * (↑w⁻¹ : R) - (w : R) * (1 - f) * (↑w⁻¹ : R) := by
              rw [Units.mul_inv]
        _ = (w : R) * f * (↑w⁻¹ : R) := by noncomm_ring
    have hs : 1 - e = (1 - x) * (-(f * (↑w⁻¹ : R))) := by
      calc 1 - e = (w : R) * f * (↑w⁻¹ : R) := h1e
        _ = (x - f) * f * (↑w⁻¹ : R) := by rw [hxu, add_sub_cancel_left]
        _ = (x * f - f * f) * (↑w⁻¹ : R) := by noncomm_ring
        _ = (x * f - 1 * f) * (↑w⁻¹ : R) := by rw [hf.eq, one_mul]
        _ = (1 - x) * (-(f * (↑w⁻¹ : R))) := by noncomm_ring
    exact ⟨e, he, ⟨(1 - f) * (↑w⁻¹ : R), hr⟩, ⟨-(f * (↑w⁻¹ : R)), hs⟩⟩

/-- An element `x` of a ring `R` is *uniquely clean* if there is a unique idempotent `e` such that
`x - e` is a unit. -/
inductive IsUniquelyCleanElem {T : Type*} [Ring T] (x : T) : Prop where
  /-- Witness that there is a unique idempotent `e` with `x - e` a unit. -/
  | intro : (∃! e : T, IsIdempotentElem e ∧ IsUnit (x - e)) → IsUniquelyCleanElem x

/-- Unfolding characterization of `Ring.IsUniquelyCleanElem`. -/
theorem isUniquelyCleanElem_iff {x : R} :
    IsUniquelyCleanElem x ↔ ∃! e : R, IsIdempotentElem e ∧ IsUnit (x - e) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- A ring `R` is *uniquely clean* if every element of `R` is uniquely clean. -/
class IsUniquelyCleanRing (T : Type*) [Ring T] : Prop where
  /-- Every element of a uniquely clean ring is uniquely clean. -/
  isUniquelyCleanElem : ∀ x : T, IsUniquelyCleanElem x

/-- Unfolding characterization of `Ring.IsUniquelyCleanRing`. -/
theorem isUniquelyCleanRing_iff :
    IsUniquelyCleanRing R ↔ ∀ x : R, IsUniquelyCleanElem x :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end CleanDefs

end Ring

section IdempotentClean

variable {R : Type*} [Ring R]

/-- Every idempotent `e` is strongly clean (`e = (1 - e) + (2 * e - 1)`). -/
theorem IsIdempotentElem.isStronglyCleanElem {e : R} (he : IsIdempotentElem e) :
    Ring.IsStronglyCleanElem e :=
  ⟨_root_.IsIdempotentElem.isStronglyCleanElem he⟩

/-- If `e` is an idempotent such that `e + 1` is uniquely clean, then `e` is central. -/
theorem IsIdempotentElem.mem_center_of_isUniquelyCleanElem_add_one {e : R} (he : IsIdempotentElem e)
    (huc : Ring.IsUniquelyCleanElem (e + 1)) : e ∈ Subring.center R :=
  Subring.mem_center_iff.mpr <| Subsemiring.mem_center_iff.mp <|
    _root_.IsIdempotentElem.mem_center_of_isUniquelyCleanElem_add_one he
      (Ring.isUniquelyCleanElem_iff.mp huc)

end IdempotentClean

/-! ### 5. Uniquely Nil-Clean Elements and Rings -/

namespace Ring

section UniquelyNilCleanDefs

variable {R : Type*} [Ring R]

/-- An element `x` of a ring `R` is *uniquely nil-clean* if there is a unique idempotent `e` such
that `x - e` is nilpotent. -/
inductive IsUniquelyNilCleanElement {T : Type*} [Ring T] (x : T) : Prop where
  /-- Witness that there is a unique idempotent `e` with `x - e` nilpotent. -/
  | intro : (∃! e : T, IsIdempotentElem e ∧ IsNilpotent (x - e)) → IsUniquelyNilCleanElement x

/-- Unfolding characterization of `Ring.IsUniquelyNilCleanElement`. -/
theorem isUniquelyNilCleanElement_iff {x : R} :
    IsUniquelyNilCleanElement x ↔ ∃! e : R, IsIdempotentElem e ∧ IsNilpotent (x - e) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Every uniquely nil-clean element is nil-clean. -/
theorem IsUniquelyNilCleanElement.isNilCleanElement {x : R} (hx : IsUniquelyNilCleanElement x) :
    PaperLib.Ring.IsNilCleanElement x :=
  PaperLib.Ring.IsUniquelyNilCleanElement.isNilCleanElement (isUniquelyNilCleanElement_iff.mp hx)

/-- A ring `R` is *uniquely nil-clean* if every element of `R` is uniquely nil-clean. -/
class IsUniquelyNilCleanRing (T : Type*) [Ring T] : Prop where
  /-- Every element of a uniquely nil-clean ring is uniquely nil-clean. -/
  isUniquelyNilCleanElement : ∀ x : T, IsUniquelyNilCleanElement x

/-- Every subsingleton ring is uniquely nil-clean. -/
instance instIsUniquelyNilCleanRingOfSubsingleton [Subsingleton R] :
    IsUniquelyNilCleanRing R where
  isUniquelyNilCleanElement x :=
    ⟨PaperLib.Ring.IsUniquelyNilCleanRing.isUniquelyNilCleanElement x⟩

/-- Every uniquely nil-clean ring is nil-clean. -/
instance (priority := 100) IsUniquelyNilCleanRing.toIsNilCleanRing [IsUniquelyNilCleanRing R] :
    PaperLib.Ring.IsNilCleanRing R where
  isNilCleanElement x := (IsUniquelyNilCleanRing.isUniquelyNilCleanElement x).isNilCleanElement

end UniquelyNilCleanDefs

end Ring

namespace RingEquiv

/-- Ring isomorphisms preserve and reflect `Ring.IsUniquelyNilCleanElement`. -/
theorem isUniquelyNilCleanElement_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) {x : R} :
    Ring.IsUniquelyNilCleanElement (e x) ↔ Ring.IsUniquelyNilCleanElement x := by
  rw [Ring.isUniquelyNilCleanElement_iff, Ring.isUniquelyNilCleanElement_iff]
  exact PaperLib.RingEquiv.isUniquelyNilCleanElement_iff e

end RingEquiv

section IdempotentUniquelyNilClean

variable {R : Type*} [Ring R]

/-- Corollary 2.4 (`main.tex` lines 300–303): an idempotent `e` is uniquely nil-clean if and only
if `e` lies in `Subring.center R`. -/
theorem IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center {e : R}
    (he : IsIdempotentElem e) :
    Ring.IsUniquelyNilCleanElement e ↔ e ∈ Subring.center R :=
  Ring.isUniquelyNilCleanElement_iff.trans
    (PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center he)

end IdempotentUniquelyNilClean

/-! ### 6. Diesl's Characterization of Uniquely Nil-Clean Rings -/

namespace Ring

section UniquelyNilCleanTFAE

variable {R : Type*} [Ring R]

/-- **Diesl's Characterization of Uniquely Nil-Clean Rings**:
1. `R` is uniquely nil-clean (`Ring.IsUniquelyNilCleanRing R`);
2. `R` is abelian (`_root_.Ring.IsIdempotentCentral R`) and nil-clean
   (`PaperLib.Ring.IsNilCleanRing R`);
3. `R` is abelian, `_root_.Ring.jacobson R` is nil, and `R ⧸ _root_.Ring.jacobson R` is
   Boolean. -/
theorem isUniquelyNilCleanRing_tfae_abelian :
    List.TFAE
      [Ring.IsUniquelyNilCleanRing R,
       _root_.Ring.IsIdempotentCentral R ∧ PaperLib.Ring.IsNilCleanRing R,
       _root_.Ring.IsIdempotentCentral R ∧ (∀ x ∈ _root_.Ring.jacobson R, IsNilpotent x) ∧
         Ring.IsBoolean (R ⧸ _root_.Ring.jacobson R)] := by
  have hunc : Ring.IsUniquelyNilCleanRing R ↔ PaperLib.Ring.IsUniquelyNilCleanRing R :=
    ⟨fun h ↦ ⟨fun x ↦ isUniquelyNilCleanElement_iff.mp (h.1 x)⟩,
      fun h ↦ ⟨fun x ↦ isUniquelyNilCleanElement_iff.mpr (h.1 x)⟩⟩
  have hbool : Ring.IsBoolean (R ⧸ _root_.Ring.jacobson R) ↔
      PaperLib.Ring.IsBoolean (R ⧸ _root_.Ring.jacobson R) :=
    ⟨fun h ↦ ⟨h.1⟩, fun h ↦ ⟨h.1⟩⟩
  have h12 : Ring.IsUniquelyNilCleanRing R ↔
      _root_.Ring.IsIdempotentCentral R ∧ PaperLib.Ring.IsNilCleanRing R := by
    rw [hunc]
    refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hab, hnc⟩ ↦ ?_⟩
    have hsnc : PaperLib.Ring.IsStronglyNilCleanRing R := ⟨fun x ↦ by
      obtain ⟨e, b, he, hb, rfl⟩ := @PaperLib.Ring.IsNilCleanRing.isNilCleanElement R _ hnc x
      exact ⟨e, b, he, hb, _root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem he b, rfl⟩⟩
    have h21 : (_root_.Ring.IsIdempotentCentral R ∧ PaperLib.Ring.IsStronglyNilCleanRing R) ↔
        PaperLib.Ring.IsUniquelyNilCleanRing R :=
      (PaperLib.Ring.isUniquelyNilCleanRing_tfae_abelian (R := R)).out 2 1
    exact h21.mp ⟨hab, hsnc⟩
  have h13 : Ring.IsUniquelyNilCleanRing R ↔
      _root_.Ring.IsIdempotentCentral R ∧ (∀ x ∈ _root_.Ring.jacobson R, IsNilpotent x) ∧
        Ring.IsBoolean (R ⧸ _root_.Ring.jacobson R) := by
    rw [hunc, hbool]
    exact (PaperLib.Ring.isUniquelyNilCleanRing_tfae_abelian (R := R)).out 1 3
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- Every uniquely nil-clean ring is uniquely clean. -/
instance (priority := 100) IsUniquelyNilCleanRing.toIsUniquelyCleanRing
    [Ring.IsUniquelyNilCleanRing R] : Ring.IsUniquelyCleanRing R where
  isUniquelyCleanElem x := by
    let _ : PaperLib.Ring.IsUniquelyNilCleanRing R :=
      ⟨fun y ↦
        isUniquelyNilCleanElement_iff.mp (IsUniquelyNilCleanRing.isUniquelyNilCleanElement y)⟩
    exact ⟨_root_.Ring.IsUniquelyCleanRing.isUniquelyCleanElem x⟩

end UniquelyNilCleanTFAE

end Ring

end Papers.arxiv_2307_16237
