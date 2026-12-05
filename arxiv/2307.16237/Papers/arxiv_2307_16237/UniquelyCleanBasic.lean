module

public import PaperLib.LinearAlgebra.Matrix.NilClean.Ring
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.RingTheory.Jacobson.Ideal

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.TFAE
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Clean, Exchange, Semipotent, Boolean, and Uniquely (Nil-)Clean Rings

Local companion module providing the standard ring-theoretic definitions and results on Boolean
rings, semipotent rings, Nicholson exchange rings, clean / strongly clean / uniquely clean /
uniquely nil-clean elements and rings, and Diesl's abelian characterization of uniquely nil-clean
rings used across `Papers.arxiv_2307_16237`.
-/

@[expose] public section

open PaperLib

/-! ### 1. Idempotent Lifting Modulo Nil Two-Sided Ideals -/

namespace Ideal

/-- Lifting idempotents modulo a nil two-sided ideal `I`: every idempotent of `R ⧸ I` is the image
of an idempotent of `R`. -/
theorem exists_isIdempotentElem_mk_eq_of_isNil {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) {ebar : R ⧸ I} (hebar : IsIdempotentElem ebar) :
    ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk I e = ebar := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ebar
  have ha : a ^ 2 - a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq, hebar.eq, sub_self]
  obtain ⟨e, he, _, hsub⟩ := PaperLib.Ring.exists_isIdempotentElem_sub_mem_of_isNil I hI ha
  exact ⟨e, he, Ideal.Quotient.eq.mpr hsub⟩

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

/-- In a Boolean semiring, the only nilpotent element is `0`. -/
theorem IsBoolean.eq_zero_of_isNilpotent [Ring.IsBoolean R] {x : R} (hx : IsNilpotent x) :
    x = 0 := by
  obtain ⟨k, hk⟩ := hx
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [pow_zero] at hk
    have _ : Subsingleton R := subsingleton_of_zero_eq_one hk.symm
    exact Subsingleton.elim x 0
  · rwa [(Ring.IsBoolean.isIdempotentElem x).pow_eq hk_pos.ne'] at hk

/-- Every `BooleanRing` satisfies `Ring.IsBoolean`. -/
instance (priority := 100) instIsBooleanOfBooleanRing {B : Type*} [BooleanRing B] :
    Ring.IsBoolean B where
  isIdempotentElem := BooleanRing.isIdempotentElem

/-- `ZMod 2` is a Boolean ring (`Ring.IsBoolean (ZMod 2)`). -/
instance instIsBooleanZModTwo : Ring.IsBoolean (ZMod 2) where
  isIdempotentElem x := by fin_cases x <;> rfl

end Boolean

end Ring

/-! ### 3. Semipotent and Exchange Rings -/

/-- A ring `R` is *semipotent* (or *$I_0$-ring*) if every principal right ideal not contained in
the Jacobson radical `Ring.jacobson R` contains a nonzero idempotent. -/
class IsSemipotentRing (R : Type*) [Ring R] : Prop where
  /-- Every element outside `Ring.jacobson R` has a nonzero idempotent right multiple. -/
  exists_mul_right :
    ∀ a : R, a ∉ Ring.jacobson R → ∃ t : R, a * t ≠ 0 ∧ IsIdempotentElem (a * t)

/-- Unfolding characterization of `IsSemipotentRing`. -/
theorem isSemipotentRing_iff_exists_mul_right {R : Type*} [Ring R] :
    IsSemipotentRing R ↔
      ∀ a : R, a ∉ Ring.jacobson R → ∃ t : R, a * t ≠ 0 ∧ IsIdempotentElem (a * t) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

namespace Ring

/-- A ring `R` is an *exchange ring* (Nicholson) if for every `x : R` there exists an idempotent
`e ∈ x R` such that `1 - e ∈ (1 - x) R`. -/
class IsExchangeRing (R : Type*) [Ring R] : Prop where
  /-- Right exchange property for every element of `R`. -/
  exists_isIdempotentElem :
    ∀ x : R, ∃ e : R, IsIdempotentElem e ∧ (∃ r : R, e = x * r) ∧ (∃ s : R, 1 - e = (1 - x) * s)

private lemma mem_jacobson_of_forall_exists_one_add_mul_right {R : Type*} [Ring R] {a : R}
    (h : ∀ y : R, ∃ s : R, (1 + a * y) * s = 1) : a ∈ Ring.jacobson R := by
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

/-- Every exchange ring is semipotent. -/
instance (priority := 100) IsExchangeRing.toIsSemipotentRing {R : Type*} [Ring R]
    [Ring.IsExchangeRing R] : IsSemipotentRing R where
  exists_mul_right a ha := by
    have hex : ∃ y : R, ∀ s : R, (1 + a * y) * s ≠ 1 := by
      by_contra hall
      push Not at hall
      exact ha (mem_jacobson_of_forall_exists_one_add_mul_right hall)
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

section CleanDefs

variable {R S : Type*} [Ring R] [Ring S]

/-- An element `x` of a ring `R` is *clean* if `x = e + u` for an idempotent `e` and a unit `u`. -/
def IsCleanElem (x : R) : Prop :=
  ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u

/-- Unfolding characterization of `Ring.IsCleanElem`. -/
theorem isCleanElem_iff {x : R} :
    IsCleanElem x ↔ ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u := Iff.rfl

/-- Ring homomorphisms preserve clean elements. -/
theorem IsCleanElem.map (φ : R →+* S) {x : R} (hx : IsCleanElem x) : IsCleanElem (φ x) := by
  obtain ⟨e, u, he, hu, rfl⟩ := hx
  exact ⟨φ e, φ u, he.map φ, hu.map φ, map_add φ e u⟩

/-- An element `x` of a ring `R` is *strongly clean* if `x = e + u` for a commuting idempotent `e`
and unit `u`. -/
def IsStronglyCleanElem (x : R) : Prop :=
  ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ Commute e u ∧ x = e + u

/-- Every strongly clean element is clean. -/
theorem IsStronglyCleanElem.isCleanElem {x : R} (hx : IsStronglyCleanElem x) : IsCleanElem x := by
  obtain ⟨e, u, he, hu, _, rfl⟩ := hx
  exact ⟨e, u, he, hu, rfl⟩

/-- Every unit is strongly clean (`u = 0 + u`). -/
theorem isStronglyCleanElem_of_isUnit {u : R} (hu : IsUnit u) : IsStronglyCleanElem u :=
  ⟨0, u, IsIdempotentElem.zero, hu, Commute.zero_left u, (zero_add u).symm⟩

/-- A ring `R` is *clean* if every element of `R` is clean. -/
class IsCleanRing (R : Type*) [Ring R] : Prop where
  /-- Every element of a clean ring is clean. -/
  isCleanElem : ∀ x : R, IsCleanElem x

/-- Every nil-clean ring is clean. -/
instance (priority := 100) IsNilCleanRing.toIsCleanRing [PaperLib.Ring.IsNilCleanRing R] :
    IsCleanRing R where
  isCleanElem x := PaperLib.Ring.IsNilCleanRing.exists_isIdempotentElem_isUnit_add x

/-- Every clean ring is an exchange ring (Nicholson). -/
instance (priority := 100) IsCleanRing.toIsExchangeRing [IsCleanRing R] : IsExchangeRing R where
  exists_isIdempotentElem x := by
    obtain ⟨f, u, hf, hu, hxu⟩ := IsCleanRing.isCleanElem x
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
def IsUniquelyCleanElem (x : R) : Prop :=
  ∃! e : R, IsIdempotentElem e ∧ IsUnit (x - e)

/-- Unfolding characterization of `Ring.IsUniquelyCleanElem`. -/
theorem isUniquelyCleanElem_iff {x : R} :
    IsUniquelyCleanElem x ↔ ∃! e : R, IsIdempotentElem e ∧ IsUnit (x - e) := Iff.rfl

/-- A ring `R` is *uniquely clean* if every element of `R` is uniquely clean. -/
class IsUniquelyCleanRing (R : Type*) [Ring R] : Prop where
  /-- Every element of a uniquely clean ring is uniquely clean. -/
  isUniquelyCleanElem : ∀ x : R, IsUniquelyCleanElem x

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
    Ring.IsStronglyCleanElem e := by
  have hsq : (2 * e - 1) * (2 * e - 1) = 1 := by
    calc (2 * e - 1) * (2 * e - 1) = 4 * (e * e) - 4 * e + 1 := by noncomm_ring
      _ = 1 := by rw [he.eq]; abel
  have hu : IsUnit (2 * e - 1) := ⟨⟨2 * e - 1, 2 * e - 1, hsq, hsq⟩, rfl⟩
  have hcomm : Commute (1 - e) (2 * e - 1) := by
    change (1 - e) * (2 * e - 1) = (2 * e - 1) * (1 - e)
    calc (1 - e) * (2 * e - 1) = -1 + 3 * e - 2 * (e * e) := by noncomm_ring
      _ = (2 * e - 1) * (1 - e) := by noncomm_ring
  exact ⟨1 - e, 2 * e - 1, he.one_sub, hu, hcomm, by noncomm_ring⟩

/-- If `e` is an idempotent such that `e + 1` is uniquely clean, then `e` is central. -/
theorem IsIdempotentElem.mem_center_of_isUniquelyCleanElem_add_one {e : R} (he : IsIdempotentElem e)
    (huc : Ring.IsUniquelyCleanElem (e + 1)) : e ∈ Subring.center R := by
  obtain ⟨e₀, _, huniq⟩ := Ring.isUniquelyCleanElem_iff.mp huc
  have he_eq : e = e₀ := huniq e ⟨he, by simpa only [add_sub_cancel_left] using isUnit_one⟩
  refine Subring.mem_center_iff.mpr fun x ↦ ?_
  let f : R := IsIdempotentElem.leftShear e x
  have hf_idem : IsIdempotentElem f := he.isIdempotentElem_leftShear x
  have hnil_l : (e * x * (1 - e)) * (e * x * (1 - e)) = 0 := by
    calc e * x * (1 - e) * (e * x * (1 - e))
        = e * x * ((1 - e) * e) * x * (1 - e) := by noncomm_ring
      _ = 0 := by rw [he.one_sub_mul_self]; noncomm_ring
  have hf_sub : e + 1 - f = 1 - e * x * (1 - e) := by
    change e + 1 - (e + e * x * (1 - e)) = 1 - e * x * (1 - e); abel
  have hf_unit : IsUnit (e + 1 - f) := by
    rw [hf_sub]
    refine ⟨⟨1 - e * x * (1 - e), 1 + e * x * (1 - e), ?_, ?_⟩, rfl⟩
    · calc (1 - e * x * (1 - e)) * (1 + e * x * (1 - e))
          = 1 - (e * x * (1 - e)) * (e * x * (1 - e)) := by noncomm_ring
        _ = 1 := by rw [hnil_l, sub_zero]
    · calc (1 + e * x * (1 - e)) * (1 - e * x * (1 - e))
          = 1 - (e * x * (1 - e)) * (e * x * (1 - e)) := by noncomm_ring
        _ = 1 := by rw [hnil_l, sub_zero]
  have hf_eq : f = e := (huniq f ⟨hf_idem, hf_unit⟩).trans he_eq.symm
  have hl0 : e * x * (1 - e) = 0 := by
    have h1 : e + e * x * (1 - e) = e := hf_eq
    simpa only [add_sub_cancel_left, sub_self] using congrArg (· - e) h1
  let g : R := IsIdempotentElem.rightShear e x
  have hg_idem : IsIdempotentElem g := he.isIdempotentElem_rightShear x
  have hnil_r : ((1 - e) * x * e) * ((1 - e) * x * e) = 0 := by
    calc (1 - e) * x * e * ((1 - e) * x * e)
        = (1 - e) * x * (e * (1 - e)) * x * e := by noncomm_ring
      _ = 0 := by rw [he.mul_one_sub_self]; noncomm_ring
  have hg_sub : e + 1 - g = 1 - (1 - e) * x * e := by
    change e + 1 - (e + (1 - e) * x * e) = 1 - (1 - e) * x * e; abel
  have hg_unit : IsUnit (e + 1 - g) := by
    rw [hg_sub]
    refine ⟨⟨1 - (1 - e) * x * e, 1 + (1 - e) * x * e, ?_, ?_⟩, rfl⟩
    · calc (1 - (1 - e) * x * e) * (1 + (1 - e) * x * e)
          = 1 - ((1 - e) * x * e) * ((1 - e) * x * e) := by noncomm_ring
        _ = 1 := by rw [hnil_r, sub_zero]
    · calc (1 + (1 - e) * x * e) * (1 - (1 - e) * x * e)
          = 1 - ((1 - e) * x * e) * ((1 - e) * x * e) := by noncomm_ring
        _ = 1 := by rw [hnil_r, sub_zero]
  have hg_eq : g = e := (huniq g ⟨hg_idem, hg_unit⟩).trans he_eq.symm
  have hr0 : (1 - e) * x * e = 0 := by
    have h1 : e + (1 - e) * x * e = e := hg_eq
    simpa only [add_sub_cancel_left, sub_self] using congrArg (· - e) h1
  have hl : e * x = e * x * e := by
    have h1 : e * x - e * x * e = 0 := by
      calc e * x - e * x * e = e * x * (1 - e) := by noncomm_ring
        _ = 0 := hl0
    exact sub_eq_zero.mp h1
  have hr : x * e = e * x * e := by
    have h1 : x * e - e * x * e = 0 := by
      calc x * e - e * x * e = (1 - e) * x * e := by noncomm_ring
        _ = 0 := hr0
    exact sub_eq_zero.mp h1
  exact hr.trans hl.symm

end IdempotentClean

/-! ### 5. Uniquely Nil-Clean Elements and Rings -/

namespace Ring

section UniquelyNilCleanDefs

variable {R S : Type*} [Ring R] [Ring S]

/-- An element `x` of a ring `R` is *uniquely nil-clean* if there is a unique idempotent `e` such
that `x - e` is nilpotent. -/
def IsUniquelyNilCleanElement (x : R) : Prop :=
  ∃! e : R, IsIdempotentElem e ∧ IsNilpotent (x - e)

/-- Unfolding characterization of `Ring.IsUniquelyNilCleanElement`. -/
theorem isUniquelyNilCleanElement_iff {x : R} :
    IsUniquelyNilCleanElement x ↔ ∃! e : R, IsIdempotentElem e ∧ IsNilpotent (x - e) := Iff.rfl

/-- Every uniquely nil-clean element is nil-clean. -/
theorem IsUniquelyNilCleanElement.isNilCleanElement {x : R} (hx : IsUniquelyNilCleanElement x) :
    PaperLib.Ring.IsNilCleanElement x := by
  obtain ⟨e, ⟨he, hnil⟩, _⟩ := hx
  exact ⟨e, x - e, he, hnil, (add_sub_cancel e x).symm⟩

/-- A ring `R` is *uniquely nil-clean* if every element of `R` is uniquely nil-clean. -/
class IsUniquelyNilCleanRing (R : Type*) [Ring R] : Prop where
  /-- Every element of a uniquely nil-clean ring is uniquely nil-clean. -/
  isUniquelyNilCleanElement : ∀ x : R, IsUniquelyNilCleanElement x

/-- Every subsingleton ring is uniquely nil-clean. -/
instance instIsUniquelyNilCleanRingOfSubsingleton [Subsingleton R] :
    IsUniquelyNilCleanRing R where
  isUniquelyNilCleanElement x :=
    ⟨0, ⟨IsIdempotentElem.zero, by
        rw [Subsingleton.elim (x - 0) 0]; exact IsNilpotent.zero⟩,
      fun f _ ↦ Subsingleton.elim f 0⟩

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
  constructor
  · rintro ⟨f, ⟨hf, hnil⟩, huniq⟩
    refine ⟨e.symm f, ⟨hf.map e.symm.toRingHom, ?_⟩, fun g ⟨hg, hgnil⟩ ↦ ?_⟩
    · have hsub : x - e.symm f = e.symm (e x - f) := by
        rw [map_sub, e.symm_apply_apply]
      rw [hsub]
      exact hnil.map e.symm.toRingHom
    · have heg : e g = f := huniq (e g) ⟨hg.map e.toRingHom, by
        rw [← map_sub]; exact hgnil.map e.toRingHom⟩
      simpa only [e.symm_apply_apply] using congrArg e.symm heg
  · rintro ⟨f, ⟨hf, hnil⟩, huniq⟩
    refine ⟨e f, ⟨hf.map e.toRingHom, by rw [← map_sub]; exact hnil.map e.toRingHom⟩,
      fun g ⟨hg, hgnil⟩ ↦ ?_⟩
    have hsub : x - e.symm g = e.symm (e x - g) := by
      rw [map_sub, e.symm_apply_apply]
    have hfg : e.symm g = f := huniq (e.symm g) ⟨hg.map e.symm.toRingHom,
      hsub ▸ hgnil.map e.symm.toRingHom⟩
    simpa only [e.apply_symm_apply] using congrArg e hfg

end RingEquiv

section IdempotentUniquelyNilClean

variable {R : Type*} [Ring R]

private lemma eq_zero_of_isIdempotentElem_of_isNilpotent {x : R} (hx : IsIdempotentElem x)
    (hn : IsNilpotent x) : x = 0 := by
  obtain ⟨k, hk⟩ := hn
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [pow_zero] at hk
    have _ : Subsingleton R := subsingleton_of_zero_eq_one hk.symm
    exact Subsingleton.elim x 0
  · rwa [hx.pow_eq hk_pos.ne'] at hk

private lemma eq_of_isIdempotentElem_of_commute_of_isNilpotent_sub {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hcomm : e * f = f * e)
    (hnil : IsNilpotent (e - f)) : f = e := by
  let g : R := (e - f) * (e - f)
  have hcube : g * (e - f) = e - f := by
    dsimp only [g]
    calc (e - f) * (e - f) * (e - f)
        = (e * e - e * f - f * e + f * f) * (e - f) := by noncomm_ring
      _ = (e - 2 * (e * f) + f) * (e - f) := by rw [he.eq, hf.eq, ← hcomm]; noncomm_ring
      _ = e * e - e * f - 2 * (e * (f * e)) + 2 * (e * (f * f)) + f * e - f * f := by noncomm_ring
      _ = e - f := by rw [he.eq, hf.eq, ← hcomm, ← mul_assoc e e f, he.eq]; noncomm_ring
  have hg_idem : IsIdempotentElem g := by
    change g * ((e - f) * (e - f)) = g
    rw [← mul_assoc, hcube]
  have hg_nil : IsNilpotent g := (Commute.refl (e - f)).isNilpotent_mul_left hnil
  have hg0 : g = 0 := eq_zero_of_isIdempotentElem_of_isNilpotent hg_idem hg_nil
  exact (sub_eq_zero.mp (by rw [← hcube, hg0, zero_mul])).symm

/-- An idempotent `e` is uniquely nil-clean if and only if `e` lies in `Subring.center R`. -/
theorem IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center {e : R}
    (he : IsIdempotentElem e) :
    Ring.IsUniquelyNilCleanElement e ↔ e ∈ Subring.center R := by
  constructor
  · intro hunc
    obtain ⟨e₀, _, huniq⟩ := Ring.isUniquelyNilCleanElement_iff.mp hunc
    have he_eq : e = e₀ := huniq e ⟨he, by rw [sub_self]; exact IsNilpotent.zero⟩
    refine Subring.mem_center_iff.mpr fun x ↦ ?_
    let f : R := IsIdempotentElem.leftShear e x
    have hf_idem : IsIdempotentElem f := he.isIdempotentElem_leftShear x
    have hf_nil : IsNilpotent (e - f) := by
      refine ⟨2, ?_⟩
      have hsub : e - f = -(e * x * (1 - e)) := by
        change e - (e + e * x * (1 - e)) = -(e * x * (1 - e)); abel
      rw [hsub, sq]
      calc (-(e * x * (1 - e))) * (-(e * x * (1 - e)))
          = e * x * ((1 - e) * e) * x * (1 - e) := by noncomm_ring
        _ = 0 := by rw [he.one_sub_mul_self]; noncomm_ring
    have hf_eq : f = e := (huniq f ⟨hf_idem, hf_nil⟩).trans he_eq.symm
    have hl0 : e * x * (1 - e) = 0 := by
      have h1 : e + e * x * (1 - e) = e := hf_eq
      simpa only [add_sub_cancel_left, sub_self] using congrArg (· - e) h1
    let g : R := IsIdempotentElem.rightShear e x
    have hg_idem : IsIdempotentElem g := he.isIdempotentElem_rightShear x
    have hg_nil : IsNilpotent (e - g) := by
      refine ⟨2, ?_⟩
      have hsub : e - g = -((1 - e) * x * e) := by
        change e - (e + (1 - e) * x * e) = -((1 - e) * x * e); abel
      rw [hsub, sq]
      calc (-((1 - e) * x * e)) * (-((1 - e) * x * e))
          = (1 - e) * x * (e * (1 - e)) * x * e := by noncomm_ring
        _ = 0 := by rw [he.mul_one_sub_self]; noncomm_ring
    have hg_eq : g = e := (huniq g ⟨hg_idem, hg_nil⟩).trans he_eq.symm
    have hr0 : (1 - e) * x * e = 0 := by
      have h1 : e + (1 - e) * x * e = e := hg_eq
      simpa only [add_sub_cancel_left, sub_self] using congrArg (· - e) h1
    have hl : e * x = e * x * e := by
      have h1 : e * x - e * x * e = 0 := by
        calc e * x - e * x * e = e * x * (1 - e) := by noncomm_ring
          _ = 0 := hl0
      exact sub_eq_zero.mp h1
    have hr : x * e = e * x * e := by
      have h1 : x * e - e * x * e = 0 := by
        calc x * e - e * x * e = (1 - e) * x * e := by noncomm_ring
          _ = 0 := hr0
      exact sub_eq_zero.mp h1
    exact hr.trans hl.symm
  · intro he_cent
    refine Ring.isUniquelyNilCleanElement_iff.mpr
      ⟨e, ⟨he, by rw [sub_self]; exact IsNilpotent.zero⟩, fun f ⟨hf, hef⟩ ↦ ?_⟩
    have hcomm : e * f = f * e := (Subring.mem_center_iff.mp he_cent f).symm
    exact eq_of_isIdempotentElem_of_commute_of_isNilpotent_sub he hf hcomm hef

end IdempotentUniquelyNilClean

/-! ### 6. Diesl's Characterization of Uniquely Nil-Clean Rings -/

namespace Ring

section UniquelyNilCleanTFAE

variable {R : Type*} [Ring R]

private lemma eq_zero_of_isIdempotentCentral_of_eq_nilpotent_mul
    (hab : Ring.IsIdempotentCentral R) {e q v : R} (he : IsIdempotentElem e) (hq : IsNilpotent q)
    (heqv : e = q * v) : e = 0 := by
  let g : R := v * e * q
  have hg_idem : IsIdempotentElem g := by
    change (v * e * q) * (v * e * q) = v * e * q
    calc v * e * q * (v * e * q) = v * e * (q * v) * e * q := by noncomm_ring
      _ = v * (e * e * e) * q := by rw [← heqv]; noncomm_ring
      _ = v * e * q := by rw [he.eq, he.eq]
  have hce : ∀ z : R, z * e = e * z := fun z ↦
    Subring.mem_center_iff.mp (@Ring.IsIdempotentCentral.mem_subring_center R _ hab e he) z
  have hcg : ∀ z : R, z * g = g * z := fun z ↦
    Subring.mem_center_iff.mp (@Ring.IsIdempotentCentral.mem_subring_center R _ hab g hg_idem) z
  have hge : g * e = g := by
    calc g * e = v * e * (q * e) := by dsimp only [g]; noncomm_ring
      _ = v * (e * e) * q := by rw [hce q]; noncomm_ring
      _ = g := by rw [he.eq]
  have hgv : g * v = v * e := by
    calc g * v = v * e * (q * v) := by dsimp only [g]; noncomm_ring
      _ = v * (e * e) := by rw [← heqv]; noncomm_ring
      _ = v * e := by rw [he.eq]
  have heg : e = g := by
    calc e = e * e := he.eq.symm
      _ = q * (v * e) := by rw [heqv]; noncomm_ring
      _ = (q * g) * v := by rw [← hgv]; noncomm_ring
      _ = g * (q * v) := by rw [hcg q]; noncomm_ring
      _ = g * e := by rw [← heqv]
      _ = g := hge
  have hiter : ∀ n : ℕ, v ^ n * e * q ^ n = e := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc v ^ (n + 1) * e * q ^ (n + 1)
          = v ^ n * (v * e * q) * q ^ n := by rw [pow_succ, pow_succ']; noncomm_ring
        _ = v ^ n * e * q ^ n := by rw [show v * e * q = e from heg.symm]
        _ = e := ih
  obtain ⟨k, hk⟩ := hq
  have h0 := hiter k
  rw [hk, mul_zero] at h0
  exact h0.symm

private lemma mem_jacobson_of_isNilpotent_of_ab_nilClean (hab : Ring.IsIdempotentCentral R)
    (hnc : PaperLib.Ring.IsNilCleanRing R) {q : R} (hq : IsNilpotent q) :
    q ∈ Ring.jacobson R := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun y ↦ ?_
  obtain ⟨f, n, hf, hn, hsum⟩ := @PaperLib.Ring.IsNilCleanRing.isNilCleanElement R _ hnc (1 + q * y)
  have hf1_cent : 1 - f ∈ Subring.center R :=
    @Ring.IsIdempotentCentral.mem_subring_center R _ hab (1 - f) hf.one_sub
  have hu : IsUnit (1 - n) := by
    simpa only [sub_eq_add_neg] using hn.neg.isUnit_one_add
  obtain ⟨u, hu_eq⟩ := hu
  have h1f_prod : (1 - f) * (1 - n) = -((1 - f) * (q * y)) := by
    have h1 : (1 - f) * (1 + q * y) = (1 - f) * n := by
      rw [hsum, mul_add, hf.one_sub_mul_self, zero_add]
    calc (1 - f) * (1 - n) = (1 - f) - (1 - f) * n := by noncomm_ring
      _ = (1 - f) - (1 - f) * (1 + q * y) := by rw [← h1]
      _ = -((1 - f) * (q * y)) := by noncomm_ring
  have h1f_eq : 1 - f = q * (-(1 - f) * y * (↑u⁻¹ : R)) := by
    have hc : q * (1 - f) = (1 - f) * q := Subring.mem_center_iff.mp hf1_cent q
    calc 1 - f = ((1 - f) * (1 - n)) * (↑u⁻¹ : R) := by
            rw [mul_assoc, ← hu_eq, Units.mul_inv, mul_one]
      _ = (-((1 - f) * (q * y))) * (↑u⁻¹ : R) := by rw [h1f_prod]
      _ = (-(q * (1 - f) * y)) * (↑u⁻¹ : R) := by rw [← mul_assoc (1 - f) q y, ← hc]
      _ = q * (-(1 - f) * y * (↑u⁻¹ : R)) := by noncomm_ring
  have h1f0 : 1 - f = 0 :=
    eq_zero_of_isIdempotentCentral_of_eq_nilpotent_mul hab hf.one_sub hq h1f_eq
  have hf1 : f = 1 := (sub_eq_zero.mp h1f0).symm
  rw [hsum, hf1]
  exact hn.isUnit_one_add

private lemma isNilpotent_of_mem_jacobson_of_ab_nilClean (hab : Ring.IsIdempotentCentral R)
    (hnc : PaperLib.Ring.IsNilCleanRing R) {x : R} (hx : x ∈ Ring.jacobson R) :
    IsNilpotent x := by
  obtain ⟨e, q, he, ⟨k, hk⟩, rfl⟩ := @PaperLib.Ring.IsNilCleanRing.isNilCleanElement R _ hnc x
  have hce_q : Commute e q :=
    @Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab e he q
  have h1x_unit : IsUnit (1 - (e + q)) := by
    have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx (-1)
    simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h
  have hce_u : Commute e (1 - (e + q)) :=
    @Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab e he (1 - (e + q))
  have he_mul : e * (1 - (e + q)) = -(e * q) := by
    calc e * (1 - (e + q)) = e - e * e - e * q := by noncomm_ring
      _ = -(e * q) := by rw [he.eq, sub_self, zero_sub]
  have heq_pow : (-(e * q)) ^ k = 0 := by
    rw [neg_eq_neg_one_mul, (Commute.neg_one_left (e * q)).mul_pow, hce_q.mul_pow, hk, mul_zero,
      mul_zero]
  have hpow : e ^ k * (1 - (e + q)) ^ k = 0 := by
    rw [← hce_u.mul_pow, he_mul, heq_pow]
  have he_pow : e ^ k = 0 := (h1x_unit.pow k).mul_left_eq_zero.mp hpow
  have he0 : e = 0 := eq_zero_of_isIdempotentElem_of_isNilpotent he ⟨k, he_pow⟩
  rw [he0, zero_add]
  exact ⟨k, hk⟩

/-- **Diesl's Characterization of Uniquely Nil-Clean Rings**:
1. `R` is uniquely nil-clean (`Ring.IsUniquelyNilCleanRing R`);
2. `R` is abelian (`Ring.IsIdempotentCentral R`) and nil-clean (`PaperLib.Ring.IsNilCleanRing R`);
3. `R` is abelian, `Ring.jacobson R` is nil, and `R ⧸ Ring.jacobson R` is Boolean. -/
theorem isUniquelyNilCleanRing_tfae_abelian :
    List.TFAE
      [Ring.IsUniquelyNilCleanRing R,
       Ring.IsIdempotentCentral R ∧ PaperLib.Ring.IsNilCleanRing R,
       Ring.IsIdempotentCentral R ∧ (∀ x ∈ Ring.jacobson R, IsNilpotent x) ∧
         Ring.IsBoolean (R ⧸ Ring.jacobson R)] := by
  tfae_have 1 → 2 := fun hunc ↦ by
    refine ⟨Ring.isIdempotentCentral_iff.mpr fun e he ↦ ?_, inferInstance⟩
    exact Subsemiring.mem_center_iff.mpr <| Subring.mem_center_iff.mp <|
      he.isUniquelyNilCleanElement_iff_mem_center.mp
        (@Ring.IsUniquelyNilCleanRing.isUniquelyNilCleanElement R _ hunc e)
  tfae_have 2 → 3 := fun ⟨hab, hnc⟩ ↦ by
    refine ⟨hab, fun x hx ↦ isNilpotent_of_mem_jacobson_of_ab_nilClean hab hnc hx,
      Ring.isBoolean_iff.mpr fun xbar ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    obtain ⟨e, q, he, hq, rfl⟩ := @PaperLib.Ring.IsNilCleanRing.isNilCleanElement R _ hnc a
    have hqJ : q ∈ Ring.jacobson R := mem_jacobson_of_isNilpotent_of_ab_nilClean hab hnc hq
    have hq0 : Ideal.Quotient.mk (Ring.jacobson R) q = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hqJ
    rw [map_add, hq0, add_zero]
    exact he.map (Ideal.Quotient.mk (Ring.jacobson R))
  tfae_have 3 → 1 := fun ⟨hab, hJ, hbool⟩ ↦ ⟨fun a ↦ by
    have ha_idem : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) a) :=
      @Ring.IsBoolean.isIdempotentElem (R ⧸ Ring.jacobson R) _ hbool _
    obtain ⟨e, he, hmk_e⟩ :=
      Ideal.exists_isIdempotentElem_mk_eq_of_isNil (Ring.jacobson R) hJ ha_idem
    have hae_nil : IsNilpotent (a - e) :=
      hJ (a - e) (Ideal.Quotient.eq.mp hmk_e.symm)
    refine ⟨e, ⟨he, hae_nil⟩, fun f ⟨hf, haf_nil⟩ ↦ ?_⟩
    have he_cent : e ∈ Subring.center R :=
      @Ring.IsIdempotentCentral.mem_subring_center R _ hab e he
    have hf_cent : f ∈ Subring.center R :=
      @Ring.IsIdempotentCentral.mem_subring_center R _ hab f hf
    have hef_cent : f - e ∈ Subring.center R := Subring.sub_mem _ hf_cent he_cent
    have hdiff : (a - e) - (a - f) = f - e := by abel
    have hcomm : Commute (a - e) (a - f) := by
      have h1 : ((a - e) - (a - f)) * (a - f) = (a - f) * ((a - e) - (a - f)) :=
        (Subring.mem_center_iff.mp (hdiff.symm ▸ hef_cent) (a - f)).symm
      rw [sub_mul (a - e) (a - f) (a - f), mul_sub (a - f) (a - e) (a - f)] at h1
      exact sub_left_inj.mp h1
    have hfe_nil : IsNilpotent (f - e) := hdiff ▸ hcomm.isNilpotent_sub hae_nil haf_nil
    have hcef : e * f = f * e := Subring.mem_center_iff.mp hf_cent e
    exact eq_of_isIdempotentElem_of_commute_of_isNilpotent_sub he hf hcef
      (by simpa only [neg_sub] using hfe_nil.neg)⟩
  tfae_finish

/-- Every uniquely nil-clean ring is uniquely clean. -/
instance (priority := 100) IsUniquelyNilCleanRing.toIsUniquelyCleanRing
    [Ring.IsUniquelyNilCleanRing R] : Ring.IsUniquelyCleanRing R where
  isUniquelyCleanElem x := by
    obtain ⟨hab, hJ, hbool⟩ := ((isUniquelyNilCleanRing_tfae_abelian (R := R)).out 1 3).mp ‹_›
    obtain ⟨e, u, he, hu, hxu⟩ :=
      PaperLib.Ring.IsNilCleanRing.exists_isIdempotentElem_isUnit_add x
    have hxe : x - e = u := by rw [hxu]; abel
    refine ⟨e, ⟨he, hxe ▸ hu⟩, fun f ⟨hf, hxf⟩ ↦ ?_⟩
    let π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
    have hunit_one : ∀ w : R ⧸ Ring.jacobson R, IsUnit w → w = 1 := fun w ⟨uw, huw⟩ ↦ by
      have hsq : w * w = w := (@Ring.IsBoolean.isIdempotentElem _ _ hbool w).eq
      have hmul := congrArg (· * (↑uw⁻¹ : R ⧸ Ring.jacobson R)) hsq
      simpa only [mul_assoc, ← huw, Units.mul_inv, mul_one] using hmul
    have h1 : π (x - e) = 1 := hunit_one _ ((hxe ▸ hu).map π)
    have h2 : π (x - f) = 1 := hunit_one _ (hxf.map π)
    have hsub0 : π (e - f) = 0 := by
      have hrew : e - f = (x - f) - (x - e) := by abel
      rw [hrew, map_sub, h2, h1, sub_self]
    have hef_nil : IsNilpotent (e - f) := hJ (e - f) (Ideal.Quotient.eq_zero_iff_mem.mp hsub0)
    have hcef : e * f = f * e :=
      (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab e he f).eq
    exact eq_of_isIdempotentElem_of_commute_of_isNilpotent_sub he hf hcef hef_nil

end UniquelyNilCleanTFAE

end Ring
