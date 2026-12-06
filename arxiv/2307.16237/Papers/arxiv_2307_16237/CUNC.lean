module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jian Cui, Peter Danchev, and Danya Jin, "Rings whose Nil-Clean and Clean Elements are Uniquely
Nil-Clean", arXiv:2307.16237 (v1), https://arxiv.org/abs/2307.16237. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Idempotents.UniquelyClean.UnipotentUnits
public import Papers.arxiv_2307_16237.NCUNC

import Mathlib.Tactic.NoncommRing

/-!
# Clean Elements Are Uniquely Nil-Clean

This module formalizes Section 3 ("Clean elements are uniquely nil-clean") of Jian Cui, Peter
Danchev, and Danya Jin, *Rings whose Nil-Clean and Clean Elements are Uniquely Nil-Clean*,
`arXiv:2307.16237v1` (`main.tex`, lines 343–541).

Over an arbitrary associative unital ring `R`, we introduce the class `Ring.IsCUNCRing R` of
CUNC-rings (rings in which every clean element is uniquely nil-clean), prove that CUNC-rings
coincide with abelian $UU$-rings (`Ring.IsIdempotentCentral R ∧ PaperLib.Ring.IsUURing R`),
establish the clean-to-nil-clean and Jacobson-radical quotient characterizations, verify that full
matrix rings `Matrix (Fin n) (Fin n) R` and upper-triangular matrix rings
`Matrix.upperTriangularSubring (Fin n) R` are CUNC-rings for `2 ≤ n` if and only if `R` is a
subsingleton (and hence never CUNC when `R` is nontrivial, including the $UU$ separation witness
`T_2(ZMod 2)`), establish closure and non-closure properties for idempotent corners, (not
necessarily unital) subrings, direct products (with the infinite-product counterexample
`∀ n : ℕ, ZMod (2 ^ (n + 1))`), formal power series rings `R⟦X⟧`, and commutative polynomial
rings `R[X]`, and prove the semipotent characterization of uniquely nil-clean rings as well as the
semipotent comparison with CUC-rings (`Ring.IsCUCRing R`).

## Main declarations

* `Ring.IsCUNCRing`, `Ring.isCUNCRing_iff`, `Ring.instIsCUNCRingOfSubsingleton`,
  `RingEquiv.isCUNCRing_iff`, `Ring.IsUniquelyNilCleanRing.toIsCUNCRing`: the class of CUNC-rings
  and its basic API.
* `Ring.isCUNCRing_iff_isIdempotentCentral_and_isUURing`, `Ring.isCUNCRing_tfae`,
  `Ring.IsCUNCRing.toIsIdempotentCentral`, `Ring.IsCUNCRing.toIsUURing`,
  `Ring.IsCUNCRing.toIsNCUNCRing`, `Ring.isCUNCRing_of_isIdempotentCentral_of_isUURing`:
  characterization of CUNC-rings as abelian $UU$-rings and induced typeclass instances.
* `Ring.isCUNCRing_tfae_clean_nilClean`: three-way equivalence between `Ring.IsCUNCRing R`,
  abelianity with clean elements being nil-clean, and `Ring.IsNCUNCRing R` with units being
  nil-clean.
* `Ring.isCUNCRing_iff_jacobson_isNil_and_quotient`, `Ring.isCUNCRing_jacobson_tfae`:
  Jacobson-radical reduction characterizing `Ring.IsCUNCRing R` by `Ring.jacobson R` being nil,
  `R ⧸ Ring.jacobson R` being CUNC, and idempotents lifting uniquely modulo `Ring.jacobson R`.
* `Matrix.isUURing_and_not_isCUNCRing_upperTriangular_two_zmod_two`,
  `Matrix.not_isCUNCRing_upperTriangularSubring_of_two_le`, `Matrix.not_isCUNCRing_of_two_le`,
  `Matrix.isCUNCRing_upperTriangularSubring_iff_subsingleton`,
  `Matrix.isCUNCRing_iff_subsingleton`, `Matrix.isCUNCRing_punit_two`:
  `T_2(ZMod 2)` is a $UU$-ring that is not CUNC, and for `2 ≤ n`, `T_n(R)` and `M_n(R)` are CUNC
  iff `Subsingleton R` (hence never CUNC when `R` is nontrivial, with zero-ring witness `PUnit`).
* `IsIdempotentElem.instIsCUNCRingCorner`, `IsIdempotentElem.isCUNCRing_corner`: every idempotent
  corner `e R e` of a CUNC-ring is a CUNC-ring.
* `Ring.IsCUNCRing.of_nonUnitalRingHom_injective`, `Subring.instIsCUNCRing`,
  `Prod.instIsCUNCRing`, `Prod.isCUNCRing_iff`, `Pi.forall_isCUNCRing_of_isCUNCRing`,
  `Pi.instIsCUNCRing`, `Pi.isCUNCRing_iff`: descent along injective non-unital ring homomorphisms,
  inheritance by subrings, unconditional factor projection from arbitrary indexed products, and
  equivalence for binary and finite indexed direct products.
* `ZMod.instIsCUNCRingTwoPow`, `ZMod.isCleanElem_and_not_isNilCleanElement_neg_one_pi_two_pow_succ`,
  `ZMod.not_isCUNCRing_pi_two_pow_succ`, `Pi.not_forall_isCUNCRing_of_forall_isCUNCRing`:
  each `ZMod (2 ^ n)` is a CUNC-ring, whereas in `∀ n : ℕ, ZMod (2 ^ (n + 1))` the clean unit
  `-1` is not nil-clean and the infinite product is not a CUNC-ring (refuting arbitrary infinite
  products).
* `PowerSeries.isCUNCRing_iff_subsingleton`, `PowerSeries.not_isCUNCRing`,
  `PowerSeries.isCUNCRing_punit`, `Polynomial.instIsCUNCRing`, `Polynomial.isCUNCRing_iff`:
  formal power series and commutative polynomial extensions.
* `Ring.IsCUCRing`, `Ring.isCUCRing_iff`, `Ring.isUniquelyNilCleanRing_tfae_cunc`,
  `Ring.isUniquelyNilCleanRing_iff_isSemipotentRing_and_isCUNCRing`,
  `Ring.isUniquelyNilCleanRing_tfae_of_isCUNCRing`,
  `Ring.isCUNCRing_iff_isCUCRing_and_jacobson_isNil`: semipotent CUNC-rings, uniquely nil-clean
  rings, and comparison with CUC-rings.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2307.16237v1`, `lines 343–541`):
* Definition of CUNC-ring (`lines 348–349`): `Ring.IsCUNCRing`, `Ring.isCUNCRing_iff`,
  `Ring.instIsCUNCRingOfSubsingleton`, `RingEquiv.isCUNCRing_iff`,
  `Ring.IsUniquelyNilCleanRing.toIsCUNCRing`.
* Theorem 3.1 (`lines 356–360`):
  `Ring.isCUNCRing_iff_isIdempotentCentral_and_isUURing`, `Ring.isCUNCRing_tfae`,
  `Ring.IsCUNCRing.toIsIdempotentCentral`, `Ring.IsCUNCRing.toIsUURing`,
  `Ring.IsCUNCRing.toIsNCUNCRing`, `Ring.isCUNCRing_of_isIdempotentCentral_of_isUURing`.
* Corollary 3.2 (`lines 387–392`): `Ring.isCUNCRing_tfae_clean_nilClean`.
* Corollary 3.3 (`lines 396–401`):
  `Ring.isCUNCRing_iff_jacobson_isNil_and_quotient`, `Ring.isCUNCRing_jacobson_tfae`.
* Matrix and upper-triangular non-CUNC notes (`lines 418–423`):
  `Matrix.isUURing_and_not_isCUNCRing_upperTriangular_two_zmod_two`,
  `Matrix.not_isCUNCRing_upperTriangularSubring_of_two_le`, `Matrix.not_isCUNCRing_of_two_le`,
  `Matrix.isCUNCRing_upperTriangularSubring_iff_subsingleton`,
  `Matrix.isCUNCRing_iff_subsingleton`, `Matrix.isCUNCRing_punit_two`.
* Corollary 3.4 (`lines 424–427`): `IsIdempotentElem.instIsCUNCRingCorner`,
  `IsIdempotentElem.isCUNCRing_corner`.
* Proposition 3.5 (`lines 437–441`):
  `Ring.IsCUNCRing.of_nonUnitalRingHom_injective`, `Subring.instIsCUNCRing`,
  `Prod.instIsCUNCRing`, `Prod.isCUNCRing_iff`, `Pi.forall_isCUNCRing_of_isCUNCRing`,
  `Pi.instIsCUNCRing`, `Pi.isCUNCRing_iff`, `ZMod.instIsCUNCRingTwoPow`,
  `ZMod.isCleanElem_and_not_isNilCleanElement_neg_one_pi_two_pow_succ`,
  `ZMod.not_isCUNCRing_pi_two_pow_succ`, `Pi.not_forall_isCUNCRing_of_forall_isCUNCRing`.
* Proposition 3.6 (`lines 463–467`): `PowerSeries.isCUNCRing_iff_subsingleton`,
  `PowerSeries.not_isCUNCRing`, `PowerSeries.isCUNCRing_punit`, `Polynomial.instIsCUNCRing`,
  `Polynomial.isCUNCRing_iff`.
* Theorem 3.7 (`lines 493–498`): `Ring.isUniquelyNilCleanRing_tfae_cunc`,
  `Ring.isUniquelyNilCleanRing_iff_isSemipotentRing_and_isCUNCRing`.
* Corollary 3.8 (`lines 525–532`): `Ring.isUniquelyNilCleanRing_tfae_of_isCUNCRing`.
* Proposition 3.9 (`lines 536–537`): `Ring.IsCUCRing`,
  `Ring.isCUNCRing_iff_isCUCRing_and_jacobson_isNil`.

## Formalization Notes

1. **Proposition 3.5(2) (`main.tex` lines 439–440 and 452–458)**: The paper asserts that an
   arbitrary direct product `∏ R_i` is CUNC iff each `R_i` is CUNC, which fails over infinite
   index types because coordinatewise nilpotency indices need not be uniformly bounded
   (counterexample `ZMod.not_isCUNCRing_pi_two_pow_succ` and refutation
   `Pi.not_forall_isCUNCRing_of_forall_isCUNCRing`). Necessity holds unconditionally
   (`Pi.forall_isCUNCRing_of_isCUNCRing`), and the full equivalence holds under `[Finite ι]`
   (`Pi.isCUNCRing_iff`).
2. **Tacit `1 ≠ 0` (`[Nontrivial R]`, `main.tex` lines 174, 420–422, 464, 469–470)**: Over the zero
   ring (`Subsingleton R`), `T_n(R)`, `M_n(R)`, and `R⟦X⟧` are all zero rings and hence CUNC.
   Non-CUNC statements require `[Nontrivial R]` and are paired with unconditional
   `↔ Subsingleton R` characterizations and `PUnit` witnesses.
-/

public section

open PaperLib
open scoped Polynomial PowerSeries

namespace Papers.arxiv_2307_16237

namespace Ring

/-! ### 1. Definition and Basic API of CUNC-Rings -/

/-- An associative unital ring `R` is a *CUNC-ring* if every clean element of `R` is uniquely
nil-clean. -/
class IsCUNCRing (R : Type*) [Ring R] : Prop where
  /-- Every clean element of a CUNC-ring is uniquely nil-clean. -/
  isUniquelyNilCleanElement_of_isCleanElem :
    ∀ ⦃r : R⦄, _root_.Ring.IsCleanElem r → PaperLib.Ring.IsUniquelyNilCleanElement r

section CUNCDefs

variable {R S : Type*} [Ring R] [Ring S]

/-- Unfolding characterization of `Ring.IsCUNCRing`. -/
@[grind =]
theorem isCUNCRing_iff :
    Ring.IsCUNCRing R ↔
      ∀ ⦃r : R⦄, _root_.Ring.IsCleanElem r → PaperLib.Ring.IsUniquelyNilCleanElement r :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton ring is a CUNC-ring. -/
instance instIsCUNCRingOfSubsingleton [Subsingleton R] : Ring.IsCUNCRing R where
  isUniquelyNilCleanElement_of_isCleanElem {r} _ :=
    PaperLib.Ring.IsUniquelyNilCleanRing.isUniquelyNilCleanElement r

end CUNCDefs

end Ring

namespace RingEquiv

/-- Ring isomorphisms preserve and reflect `Ring.IsCUNCRing`. -/
theorem isCUNCRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsCUNCRing R ↔ Ring.IsCUNCRing S := by
  rw [Ring.isCUNCRing_iff, Ring.isCUNCRing_iff]
  refine ⟨fun h s hs ↦ ?_, fun h r hr ↦ ?_⟩
  · have hsymm : _root_.Ring.IsCleanElem (e.symm s) := hs.map e.symm.toRingHom
    simpa only [e.apply_symm_apply] using
      (PaperLib.RingEquiv.isUniquelyNilCleanElement_iff e (x := e.symm s)).mpr (h hsymm)
  · exact (PaperLib.RingEquiv.isUniquelyNilCleanElement_iff e (x := r)).mp (h (hr.map e.toRingHom))

end RingEquiv

namespace Ring

section CUNCDefs

variable {R : Type*} [Ring R]

/-- Every uniquely nil-clean ring is a CUNC-ring. -/
instance (priority := 100) IsUniquelyNilCleanRing.toIsCUNCRing
    [PaperLib.Ring.IsUniquelyNilCleanRing R] :
    Ring.IsCUNCRing R where
  isUniquelyNilCleanElement_of_isCleanElem {r} _ :=
    PaperLib.Ring.IsUniquelyNilCleanRing.isUniquelyNilCleanElement r

end CUNCDefs

/-! ### 2. Abelian $UU$-Ring and Jacobson-Radical Characterizations -/

section CUNCCharacterizations

variable {R : Type*} [Ring R]

private lemma eq_zero_of_isIdempotentElem_of_isNilpotent {x : R} (hx : IsIdempotentElem x)
    (hn : IsNilpotent x) : x = 0 := by
  obtain ⟨k, hk⟩ := hn
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [pow_zero] at hk
    have _ : Subsingleton R := subsingleton_of_zero_eq_one hk.symm
    exact Subsingleton.elim x 0
  · rwa [hx.pow_eq hk_pos.ne'] at hk

private lemma isNilpotent_sub_one_of_isUnit_of_isNilCleanElement
    (hab : Ring.IsIdempotentCentral R) {u : R} (hu : IsUnit u)
    (hnc : PaperLib.Ring.IsNilCleanElement u) :
    IsNilpotent (u - 1) := by
  obtain ⟨e, b, he, ⟨k, hk⟩, hu_eq⟩ := PaperLib.Ring.isNilCleanElement_iff.mp hnc
  have h1e_u : (1 - e) * u = (1 - e) * b := by
    rw [hu_eq, mul_add, he.one_sub_mul_self, zero_add]
  have hc_u : Commute (1 - e) u :=
    @Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab (1 - e) he.one_sub u
  have hc_b : Commute (1 - e) b :=
    @Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab (1 - e) he.one_sub b
  have hpow : (1 - e) ^ k * u ^ k = 0 := by
    rw [← hc_u.mul_pow, h1e_u, hc_b.mul_pow, hk, mul_zero]
  have h1e_pow : (1 - e) ^ k = 0 := (hu.pow k).mul_left_eq_zero.mp hpow
  have he1 : e = 1 :=
    (sub_eq_zero.mp (eq_zero_of_isIdempotentElem_of_isNilpotent he.one_sub ⟨k, h1e_pow⟩)).symm
  have hsub : u - 1 = b := by rw [hu_eq, he1]; abel
  exact hsub ▸ ⟨k, hk⟩

private lemma isNilCleanElement_of_isCleanElem_of_ab_uu (hab : Ring.IsIdempotentCentral R)
    (huu : PaperLib.Ring.IsUURing R) {a : R} (ha : _root_.Ring.IsCleanElem a) :
    PaperLib.Ring.IsNilCleanElement a := by
  obtain ⟨f, u, hf, hu, rfl⟩ := _root_.Ring.isCleanElem_iff.mp ha
  have hc2 : ∀ x : R, Commute (2 : R) x := fun x ↦ by
    simpa only [Nat.cast_ofNat] using Nat.cast_commute 2 x
  have h2_nil : IsNilpotent (2 : R) := @PaperLib.Ring.IsUURing.isNilpotent_two R _ huu
  have h2f_nil : IsNilpotent ((2 : R) * f) := (hc2 f).isNilpotent_mul_right h2_nil
  have hb_nil : IsNilpotent (u - 1) :=
    @PaperLib.Ring.IsUURing.isNilpotent_sub_one_of_isUnit R _ huu u hu
  have hcf : Commute f (u - 1) :=
    @Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab f hf (u - 1)
  have hc_sum : Commute ((2 : R) * f) (u - 1) := (hc2 (u - 1)).mul_left hcf
  exact PaperLib.Ring.isNilCleanElement_iff.mpr
    ⟨1 - f, (2 : R) * f + (u - 1), hf.one_sub, hc_sum.isNilpotent_add h2f_nil hb_nil,
      by noncomm_ring⟩

/-- An associative unital ring `R` is a CUNC-ring if and only if `R` is abelian
(`Ring.IsIdempotentCentral R`) and a $UU$-ring (`PaperLib.Ring.IsUURing R`). -/
theorem isCUNCRing_iff_isIdempotentCentral_and_isUURing :
    Ring.IsCUNCRing R ↔ Ring.IsIdempotentCentral R ∧ PaperLib.Ring.IsUURing R := by
  refine ⟨fun h ↦ ?_, fun ⟨hab, huu⟩ ↦ ?_⟩
  · have hab : Ring.IsIdempotentCentral R :=
      Ring.isIdempotentCentral_iff.mpr fun e he ↦
        Subsemiring.mem_center_iff.mpr <| Subring.mem_center_iff.mp <|
          (PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center he).mp
            ((isCUNCRing_iff.mp h) (_root_.IsIdempotentElem.isStronglyCleanElem he).isCleanElem)
    refine ⟨hab, PaperLib.Ring.isUURing_iff.mpr fun u hu ↦
      isNilpotent_sub_one_of_isUnit_of_isNilCleanElement hab hu
        (((isCUNCRing_iff.mp h)
          (_root_.Ring.isStronglyCleanElem_of_isUnit hu).isCleanElem).isNilCleanElement)⟩
  · have hnc : Ring.IsNCUNCRing R := Ring.isNCUNCRing_iff_isIdempotentCentral.mpr hab
    exact isCUNCRing_iff.mpr fun a ha ↦
      (Ring.isNCUNCRing_iff.mp hnc) (isNilCleanElement_of_isCleanElem_of_ab_uu hab huu ha)

/-- `List.TFAE` formulation of `Ring.isCUNCRing_iff_isIdempotentCentral_and_isUURing`. -/
theorem isCUNCRing_tfae :
    List.TFAE [Ring.IsCUNCRing R, Ring.IsIdempotentCentral R ∧ PaperLib.Ring.IsUURing R] := by
  tfae_have 1 ↔ 2 := isCUNCRing_iff_isIdempotentCentral_and_isUURing
  tfae_finish

/-- Every CUNC-ring is abelian (`Ring.IsIdempotentCentral`). -/
instance (priority := 100) IsCUNCRing.toIsIdempotentCentral [Ring.IsCUNCRing R] :
    Ring.IsIdempotentCentral R :=
  (isCUNCRing_iff_isIdempotentCentral_and_isUURing.mp ‹_›).1

/-- Every CUNC-ring is a $UU$-ring (`PaperLib.Ring.IsUURing`). -/
instance (priority := 100) IsCUNCRing.toIsUURing [Ring.IsCUNCRing R] :
    PaperLib.Ring.IsUURing R :=
  (isCUNCRing_iff_isIdempotentCentral_and_isUURing.mp ‹_›).2

/-- Every CUNC-ring is an NCUNC-ring (`Ring.IsNCUNCRing`). -/
instance (priority := 100) IsCUNCRing.toIsNCUNCRing [Ring.IsCUNCRing R] : Ring.IsNCUNCRing R :=
  Ring.IsIdempotentCentral.isNCUNCRing R

/-- Every abelian $UU$-ring is a CUNC-ring (kept as a `theorem` rather than an `instance` to avoid
typeclass cycles with `Ring.IsCUNCRing.toIsIdempotentCentral` and `Ring.IsCUNCRing.toIsUURing`). -/
theorem isCUNCRing_of_isIdempotentCentral_of_isUURing [Ring.IsIdempotentCentral R]
    [PaperLib.Ring.IsUURing R] : Ring.IsCUNCRing R :=
  isCUNCRing_iff_isIdempotentCentral_and_isUURing.mpr ⟨‹_›, ‹_›⟩

/-- For an associative unital ring `R`, the following three conditions are equivalent:
1. `R` is a CUNC-ring (`Ring.IsCUNCRing R`);
2. `R` is abelian (`Ring.IsIdempotentCentral R`) and every clean element of `R` is nil-clean;
3. `R` is an NCUNC-ring (`Ring.IsNCUNCRing R`) and every unit of `R` is nil-clean. -/
theorem isCUNCRing_tfae_clean_nilClean :
    List.TFAE
      [Ring.IsCUNCRing R,
       Ring.IsIdempotentCentral R ∧
         ∀ a : R, _root_.Ring.IsCleanElem a → PaperLib.Ring.IsNilCleanElement a,
       Ring.IsNCUNCRing R ∧ ∀ u : R, IsUnit u → PaperLib.Ring.IsNilCleanElement u] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨h.toIsIdempotentCentral,
      fun a ha ↦ ((isCUNCRing_iff.mp h) ha).isNilCleanElement⟩
  tfae_have 2 → 3 := fun ⟨hab, hclean⟩ ↦
    ⟨Ring.isNCUNCRing_iff_isIdempotentCentral.mpr hab,
      fun u hu ↦ hclean u (_root_.Ring.isStronglyCleanElem_of_isUnit hu).isCleanElem⟩
  tfae_have 3 → 1 := fun ⟨hnc, hunit⟩ ↦ by
    have hab : Ring.IsIdempotentCentral R := hnc.toIsIdempotentCentral
    have huu : PaperLib.Ring.IsUURing R := PaperLib.Ring.isUURing_iff.mpr fun u hu ↦
      isNilpotent_sub_one_of_isUnit_of_isNilCleanElement hab hu (hunit u hu)
    exact isCUNCRing_iff_isIdempotentCentral_and_isUURing.mpr ⟨hab, huu⟩
  tfae_finish

/-- **Jacobson-Radical Reduction for CUNC-Rings**: an associative unital ring `R` is a CUNC-ring if
and only if `Ring.jacobson R` is nil, `R ⧸ Ring.jacobson R` is a CUNC-ring, and idempotents lift
uniquely modulo `Ring.jacobson R`. -/
theorem isCUNCRing_iff_jacobson_isNil_and_quotient :
    Ring.IsCUNCRing R ↔
      (∀ x ∈ Ring.jacobson R, IsNilpotent x) ∧
        Ring.IsCUNCRing (R ⧸ Ring.jacobson R) ∧
        ∀ ebar : R ⧸ Ring.jacobson R, IsIdempotentElem ebar →
          ∃! e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson R) e = ebar := by
  refine ⟨fun hc ↦ ?_, fun ⟨hJ, hcq, hlift⟩ ↦ ?_⟩
  · obtain ⟨hab, huu⟩ := isCUNCRing_iff_isIdempotentCentral_and_isUURing.mp hc
    obtain ⟨hJ, huu_q⟩ := PaperLib.Ring.isUURing_iff_jacobson_isNil_and_quotient.mp huu
    obtain ⟨hab_q, hlift⟩ :=
      (Ring.isIdempotentCentral_iff_quotient_and_existsUnique_lift_of_isNil
        (Ring.jacobson R) hJ).mp hab
    exact ⟨hJ, isCUNCRing_iff_isIdempotentCentral_and_isUURing.mpr ⟨hab_q, huu_q⟩, hlift⟩
  · obtain ⟨hab_q, huu_q⟩ := isCUNCRing_iff_isIdempotentCentral_and_isUURing.mp hcq
    have hab : Ring.IsIdempotentCentral R :=
      (Ring.isIdempotentCentral_iff_quotient_and_existsUnique_lift_of_isNil
        (Ring.jacobson R) hJ).mpr ⟨hab_q, hlift⟩
    have huu : PaperLib.Ring.IsUURing R :=
      PaperLib.Ring.isUURing_iff_jacobson_isNil_and_quotient.mpr ⟨hJ, huu_q⟩
    exact isCUNCRing_iff_isIdempotentCentral_and_isUURing.mpr ⟨hab, huu⟩

/-- `List.TFAE` formulation of `Ring.isCUNCRing_iff_jacobson_isNil_and_quotient`. -/
theorem isCUNCRing_jacobson_tfae :
    List.TFAE
      [Ring.IsCUNCRing R,
       (∀ x ∈ Ring.jacobson R, IsNilpotent x) ∧
         Ring.IsCUNCRing (R ⧸ Ring.jacobson R) ∧
         ∀ ebar : R ⧸ Ring.jacobson R, IsIdempotentElem ebar →
           ∃! e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson R) e = ebar] := by
  tfae_have 1 ↔ 2 := isCUNCRing_iff_jacobson_isNil_and_quotient
  tfae_finish

end CUNCCharacterizations

/-! ### 3. Descent Along Injective Non-Unital Ring Homomorphisms -/

/-- The CUNC-property (`Ring.IsCUNCRing`) descends along any injective non-unital ring homomorphism
`f : S →ₙ+* R` between unital rings, even when `f 1` is a proper idempotent of `R`. -/
theorem IsCUNCRing.of_nonUnitalRingHom_injective {S R : Type*} [Ring S] [Ring R]
    [Ring.IsCUNCRing R] (f : S →ₙ+* R) (hf : Function.Injective f) : Ring.IsCUNCRing S :=
  isCUNCRing_iff_isIdempotentCentral_and_isUURing.mpr
    ⟨Ring.IsIdempotentCentral.of_nonUnitalRingHom_injective f hf,
      PaperLib.Ring.IsUURing.of_nonUnitalRingHom_injective f hf⟩

end Ring

/-! ### 4. Matrix and Upper-Triangular Non-CUNC Results -/

namespace Matrix

/-- The upper-triangular matrix ring `T_2(ZMod 2)` is a $UU$-ring, yet it is not a CUNC-ring
because it is not abelian. -/
theorem isUURing_and_not_isCUNCRing_upperTriangular_two_zmod_two :
    PaperLib.Ring.IsUURing (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) ∧
      ¬ Ring.IsCUNCRing (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) :=
  ⟨PaperLib.Matrix.isUURing_and_not_isIdempotentCentral_upperTriangular_two_zmod_two.2.1,
    fun hc ↦
      PaperLib.Matrix.isUURing_and_not_isIdempotentCentral_upperTriangular_two_zmod_two.2.2
        hc.toIsIdempotentCentral⟩

section TwoLe

variable {R : Type*} [Ring R] {n : ℕ}

private lemma not_isIdempotentCentral_upperTriangularSubring_of_two_le [Nontrivial R]
    (hn : 2 ≤ n) :
    ¬ Ring.IsIdempotentCentral (Matrix.upperTriangularSubring (Fin n) R) := by
  intro hab
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≤ i₁ := Fin.mk_le_mk.mpr (by decide)
  have hne₁₀ : i₁ ≠ i₀ := fun h ↦ by
    have hv : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  let E₀₀ : Matrix.upperTriangularSubring (Fin n) R :=
    ⟨Matrix.single i₀ i₀ 1, Matrix.single_mem_upperTriangularSubring le_rfl 1⟩
  let E₀₁ : Matrix.upperTriangularSubring (Fin n) R :=
    ⟨Matrix.single i₀ i₁ 1, Matrix.single_mem_upperTriangularSubring hi₀₁ 1⟩
  have he : IsIdempotentElem E₀₀ := Subtype.ext <| by
    change Matrix.single i₀ i₀ (1 : R) * Matrix.single i₀ i₀ 1 = Matrix.single i₀ i₀ 1
    rw [Matrix.single_mul_single_same, mul_one]
  have hcomm := @Ring.IsIdempotentCentral.commute_of_isIdempotentElem _ _ hab E₀₀ he E₀₁
  have hlhs : (E₀₀ * E₀₁).1 i₀ i₁ = 1 := by
    have hm : (E₀₀ * E₀₁).1 = Matrix.single i₀ i₁ (1 : R) := by
      change Matrix.single i₀ i₀ (1 : R) * Matrix.single i₀ i₁ 1 = Matrix.single i₀ i₁ 1
      rw [Matrix.single_mul_single_same, mul_one]
    rw [hm, Matrix.single_apply_same]
  have hrhs : (E₀₁ * E₀₀).1 i₀ i₁ = 0 := by
    have hm : (E₀₁ * E₀₀).1 = 0 := by
      change Matrix.single i₀ i₁ (1 : R) * Matrix.single i₀ i₀ 1 = 0
      exact Matrix.single_mul_single_of_ne _ _ _ _ hne₁₀ 1
    rw [hm, Matrix.zero_apply]
  exact one_ne_zero (hlhs.symm.trans ((congrFun (congrFun (congrArg Subtype.val hcomm.eq) i₀)
    i₁).trans hrhs))

/-- Over any nontrivial associative unital ring `R` and any `n ≥ 2`, the upper-triangular matrix
ring `Matrix.upperTriangularSubring (Fin n) R` is not a CUNC-ring. -/
theorem not_isCUNCRing_upperTriangularSubring_of_two_le [Nontrivial R] (hn : 2 ≤ n) :
    ¬ Ring.IsCUNCRing (Matrix.upperTriangularSubring (Fin n) R) :=
  fun hc ↦ not_isIdempotentCentral_upperTriangularSubring_of_two_le hn hc.toIsIdempotentCentral

/-- Over any nontrivial associative unital ring `R` and any `n ≥ 2`, the full matrix ring
`Matrix (Fin n) (Fin n) R` is not a CUNC-ring. -/
theorem not_isCUNCRing_of_two_le [Nontrivial R] (hn : 2 ≤ n) :
    ¬ Ring.IsCUNCRing (Matrix (Fin n) (Fin n) R) := fun hc ↦
  not_isIdempotentCentral_upperTriangularSubring_of_two_le (R := R) hn <|
    @Ring.IsIdempotentCentral.of_nonUnitalRingHom_injective
      (Matrix.upperTriangularSubring (Fin n) R) (Matrix (Fin n) (Fin n) R) _ _
      hc.toIsIdempotentCentral
      (Matrix.upperTriangularSubring (Fin n) R).subtype.toNonUnitalRingHom Subtype.val_injective

/-- Unconditional characterization for `n ≥ 2`: `Matrix.upperTriangularSubring (Fin n) R` is a
CUNC-ring if and only if `R` is a subsingleton. -/
theorem isCUNCRing_upperTriangularSubring_iff_subsingleton (hn : 2 ≤ n) :
    Ring.IsCUNCRing (Matrix.upperTriangularSubring (Fin n) R) ↔ Subsingleton R := by
  refine ⟨fun hc ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hnot
  have _ : Nontrivial R := not_subsingleton_iff_nontrivial.mp hnot
  exact not_isCUNCRing_upperTriangularSubring_of_two_le hn hc

/-- Unconditional characterization for `n ≥ 2`: `Matrix (Fin n) (Fin n) R` is a CUNC-ring if and
only if `R` is a subsingleton. -/
theorem isCUNCRing_iff_subsingleton (hn : 2 ≤ n) :
    Ring.IsCUNCRing (Matrix (Fin n) (Fin n) R) ↔ Subsingleton R := by
  refine ⟨fun hc ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hnot
  have _ : Nontrivial R := not_subsingleton_iff_nontrivial.mp hnot
  exact not_isCUNCRing_of_two_le hn hc

/-- Sharpness of `[Nontrivial R]` in matrix non-CUNC results: over the zero ring `PUnit`, both
`Matrix (Fin 2) (Fin 2) PUnit` and `Matrix.upperTriangularSubring (Fin 2) PUnit` are CUNC-rings. -/
theorem isCUNCRing_punit_two :
    Ring.IsCUNCRing (Matrix (Fin 2) (Fin 2) PUnit) ∧
      Ring.IsCUNCRing (Matrix.upperTriangularSubring (Fin 2) PUnit) :=
  ⟨inferInstance, inferInstance⟩

end TwoLe

end Matrix

/-! ### 5. Idempotent Corners, Subrings, and Direct Products -/

/-- Every idempotent corner `e R e` of a CUNC-ring `R` is a CUNC-ring. -/
instance IsIdempotentElem.instIsCUNCRingCorner {R : Type*} [Ring R] [Ring.IsCUNCRing R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsCUNCRing he.Corner :=
  Ring.isCUNCRing_of_isIdempotentCentral_of_isUURing

/-- For any idempotent `e` of a CUNC-ring `R`, the corner ring `he.Corner` (`e R e`) is a
CUNC-ring. -/
theorem IsIdempotentElem.isCUNCRing_corner {R : Type*} [Ring R] [Ring.IsCUNCRing R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsCUNCRing he.Corner :=
  inferInstance

/-- Every unital subring `S` of a CUNC-ring `R` is a CUNC-ring. -/
instance Subring.instIsCUNCRing {R : Type*} [Ring R] [Ring.IsCUNCRing R] (S : Subring R) :
    Ring.IsCUNCRing S :=
  Ring.IsCUNCRing.of_nonUnitalRingHom_injective S.subtype.toNonUnitalRingHom Subtype.val_injective

section Products

/-- Binary direct products of CUNC-rings are CUNC-rings. -/
instance Prod.instIsCUNCRing {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    [Ring.IsCUNCRing R₁] [Ring.IsCUNCRing R₂] : Ring.IsCUNCRing (R₁ × R₂) :=
  Ring.isCUNCRing_of_isIdempotentCentral_of_isUURing

/-- A binary direct product `R₁ × R₂` is a CUNC-ring if and only if both `R₁` and `R₂` are
CUNC-rings. -/
theorem Prod.isCUNCRing_iff {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] :
    Ring.IsCUNCRing (R₁ × R₂) ↔ Ring.IsCUNCRing R₁ ∧ Ring.IsCUNCRing R₂ := by
  rw [Ring.isCUNCRing_iff_isIdempotentCentral_and_isUURing,
    Ring.isCUNCRing_iff_isIdempotentCentral_and_isUURing,
    Ring.isCUNCRing_iff_isIdempotentCentral_and_isUURing,
    Prod.isIdempotentCentral_iff, PaperLib.Prod.isUURing_iff]
  tauto

/-- Over any (possibly infinite) index type `ι`, if `∀ i, A i` is a CUNC-ring, then every factor
`A i` is a CUNC-ring. -/
theorem Pi.forall_isCUNCRing_of_isCUNCRing {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    [Ring.IsCUNCRing (∀ i, A i)] (i : ι) : Ring.IsCUNCRing (A i) :=
  Ring.isCUNCRing_iff_isIdempotentCentral_and_isUURing.mpr
    ⟨(Pi.isIdempotentCentral_iff.mp Ring.IsCUNCRing.toIsIdempotentCentral) i,
      PaperLib.Pi.forall_isUURing_of_isUURing Ring.IsCUNCRing.toIsUURing i⟩

/-- Finite indexed direct products of CUNC-rings are CUNC-rings. -/
instance Pi.instIsCUNCRing {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, Ring.IsCUNCRing (A i)] : Ring.IsCUNCRing (∀ i, A i) :=
  Ring.isCUNCRing_of_isIdempotentCentral_of_isUURing

/-- Over a finite index type `ι`, `∀ i, A i` is a CUNC-ring if and only if every factor `A i` is a
CUNC-ring. -/
theorem Pi.isCUNCRing_iff {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Ring (A i)] :
    Ring.IsCUNCRing (∀ i, A i) ↔ ∀ i, Ring.IsCUNCRing (A i) :=
  ⟨fun h i ↦ @Pi.forall_isCUNCRing_of_isCUNCRing ι A _ h i, fun _ ↦ inferInstance⟩

end Products

/-! ### 6. Infinite Direct Product Counterexample -/

namespace ZMod

/-- For every `n : ℕ`, `ZMod (2 ^ n)` is a CUNC-ring. -/
instance instIsCUNCRingTwoPow (n : ℕ) : Ring.IsCUNCRing (ZMod (2 ^ n)) :=
  Ring.isCUNCRing_of_isIdempotentCentral_of_isUURing

/-- In the infinite direct product `∀ n : ℕ, ZMod (2 ^ (n + 1))`, the element `-1` is clean
(since it is a unit), yet `-1` is not nil-clean (because `-1 - 1 = -2` is not nilpotent). -/
theorem isCleanElem_and_not_isNilCleanElement_neg_one_pi_two_pow_succ :
    _root_.Ring.IsCleanElem (-1 : ∀ n : ℕ, ZMod (2 ^ (n + 1))) ∧
      ¬ PaperLib.Ring.IsNilCleanElement (-1 : ∀ n : ℕ, ZMod (2 ^ (n + 1))) := by
  refine ⟨(_root_.Ring.isStronglyCleanElem_of_isUnit isUnit_one.neg).isCleanElem, fun hnc ↦ ?_⟩
  have hnil_sub : IsNilpotent ((-1 : ∀ n : ℕ, ZMod (2 ^ (n + 1))) - 1) :=
    Ring.isNilpotent_sub_one_of_isUnit_of_isNilCleanElement inferInstance isUnit_one.neg hnc
  have heq : (2 : ∀ n : ℕ, ZMod (2 ^ (n + 1))) = -((-1 : ∀ n : ℕ, ZMod (2 ^ (n + 1))) - 1) := by
    rw [neg_sub, sub_neg_eq_add, one_add_one_eq_two]
  obtain ⟨k, hk⟩ := heq ▸ hnil_sub.neg
  have hk_eval : ((2 : ZMod (2 ^ (k + 1))) ^ k) = 0 := congrFun hk k
  have hk_cast : ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hk_eval
  have hdvd : 2 ^ (k + 1) ∣ 2 ^ k := (ZMod.natCast_eq_zero_iff (2 ^ k) (2 ^ (k + 1))).mp hk_cast
  have hle : 2 ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (Nat.two_pow_pos k) hdvd
  have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  omega

/-- Sharpness of `[Finite ι]` in `Pi.isCUNCRing_iff`: each factor `ZMod (2 ^ (n + 1))` is a
nontrivial CUNC-ring, yet the infinite direct product `∀ n : ℕ, ZMod (2 ^ (n + 1))` is not a
CUNC-ring. -/
theorem not_isCUNCRing_pi_two_pow_succ :
    (∀ n : ℕ, Nontrivial (ZMod (2 ^ (n + 1))) ∧ Ring.IsCUNCRing (ZMod (2 ^ (n + 1)))) ∧
      ¬ Ring.IsCUNCRing (∀ n : ℕ, ZMod (2 ^ (n + 1))) := by
  refine ⟨fun n ↦ ⟨(PaperLib.ZMod.not_isUURing_pi_two_pow_succ.1 n).1, inferInstance⟩,
    fun hc ↦ ?_⟩
  obtain ⟨hclean, hnot_nc⟩ := isCleanElem_and_not_isNilCleanElement_neg_one_pi_two_pow_succ
  exact hnot_nc (((Ring.isCUNCRing_iff.mp hc) hclean).isNilCleanElement)

end ZMod

/-- Direct refutation of the unguarded infinite-product sufficiency claim in Proposition 3.5(2)
(`main.tex` lines 439–440 and 452–458). -/
theorem Pi.not_forall_isCUNCRing_of_forall_isCUNCRing :
    ¬ (∀ {ι : Type} {A : ι → Type} [∀ i, Ring (A i)],
      (∀ i, Ring.IsCUNCRing (A i)) → Ring.IsCUNCRing (∀ i, A i)) :=
  fun h ↦ ZMod.not_isCUNCRing_pi_two_pow_succ.2
    (h fun n ↦ (ZMod.not_isCUNCRing_pi_two_pow_succ.1 n).2)

/-! ### 7. Formal Power Series and Commutative Polynomial Extensions -/

namespace PowerSeries

/-- Over any associative unital ring `R`, the formal power series ring `R⟦X⟧` is a CUNC-ring if and
only if `R` is a subsingleton. -/
theorem isCUNCRing_iff_subsingleton {R : Type*} [Ring R] :
    Ring.IsCUNCRing R⟦X⟧ ↔ Subsingleton R :=
  ⟨fun hc ↦ PaperLib.PowerSeries.isUURing_iff_subsingleton.mp hc.toIsUURing, fun _ ↦ inferInstance⟩

/-- Over any nontrivial associative unital ring `R`, the formal power series ring `R⟦X⟧` is never
a CUNC-ring. -/
theorem not_isCUNCRing {R : Type*} [Ring R] [Nontrivial R] : ¬ Ring.IsCUNCRing R⟦X⟧ := by
  rw [isCUNCRing_iff_subsingleton]
  exact not_subsingleton R

/-- Sharpness of `[Nontrivial R]` in `PowerSeries.not_isCUNCRing`: over `PUnit`, `PUnit⟦X⟧` is a
CUNC-ring. -/
theorem isCUNCRing_punit : Ring.IsCUNCRing PUnit⟦X⟧ :=
  inferInstance

end PowerSeries

namespace Polynomial

/-- Over a commutative CUNC-ring `R`, the polynomial ring `R[X]` is a CUNC-ring. -/
instance instIsCUNCRing {R : Type*} [CommRing R] [Ring.IsCUNCRing R] : Ring.IsCUNCRing R[X] :=
  Ring.isCUNCRing_of_isIdempotentCentral_of_isUURing

/-- Over a commutative ring `R`, the polynomial ring `R[X]` is a CUNC-ring if and only if `R` is a
CUNC-ring. -/
theorem isCUNCRing_iff {R : Type*} [CommRing R] :
    Ring.IsCUNCRing R[X] ↔ Ring.IsCUNCRing R :=
  ⟨fun hc ↦ @Ring.IsCUNCRing.of_nonUnitalRingHom_injective R R[X] _ _ hc
    Polynomial.C.toNonUnitalRingHom Polynomial.C_injective, fun _ ↦ inferInstance⟩

end Polynomial

/-! ### 8. Semipotent CUNC-Rings, Uniquely Nil-Clean Rings, and CUC Comparison -/

namespace Ring

/-- An associative unital ring `R` is a *CUC-ring* (Călugăreanu–Zhou) if every clean element of
`R` is uniquely clean. -/
class IsCUCRing (R : Type*) [Ring R] : Prop where
  /-- Every clean element of a CUC-ring is uniquely clean. -/
  isUniquelyCleanElem_of_isCleanElem :
    ∀ ⦃r : R⦄, _root_.Ring.IsCleanElem r → _root_.Ring.IsUniquelyCleanElem r

section SemipotentCUNC

variable {R : Type*} [Ring R]

/-- Unfolding characterization of `Ring.IsCUCRing`. -/
@[grind =]
theorem isCUCRing_iff :
    Ring.IsCUCRing R ↔ ∀ ⦃r : R⦄, _root_.Ring.IsCleanElem r → _root_.Ring.IsUniquelyCleanElem r :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every uniquely clean ring is a CUC-ring. -/
instance (priority := 100) IsUniquelyCleanRing.toIsCUCRing [_root_.Ring.IsUniquelyCleanRing R] :
    Ring.IsCUCRing R where
  isUniquelyCleanElem_of_isCleanElem {r} _ := _root_.Ring.IsUniquelyCleanRing.isUniquelyCleanElem r

/-- Over a clean ring, `Ring.IsCUCRing R` coincides with `_root_.Ring.IsUniquelyCleanRing R`. -/
theorem isCUCRing_iff_isUniquelyCleanRing_of_isCleanRing [_root_.Ring.IsCleanRing R] :
    Ring.IsCUCRing R ↔ _root_.Ring.IsUniquelyCleanRing R :=
  ⟨fun hc ↦ _root_.Ring.isUniquelyCleanRing_iff.mpr fun r ↦
      (isCUCRing_iff.mp hc) (_root_.Ring.IsCleanRing.isCleanElem r),
    fun _ ↦ inferInstance⟩

private lemma corner_add_one_sub_mul {e : R} (he : IsIdempotentElem e)
    (he_cent : e ∈ Subring.center R) (x y : R) :
    (e * x + (1 - e)) * (e * y + (1 - e)) = e * (x * y) + (1 - e) := by
  have hcx : x * e = e * x := Subring.mem_center_iff.mp he_cent x
  have h1 : (e * x) * (1 - e) = (e * (1 - e)) * x := by
    calc (e * x) * (1 - e) = e * x - e * (x * e) := by noncomm_ring
      _ = e * x - (e * e) * x := by rw [hcx, mul_assoc]
      _ = (e * (1 - e)) * x := by noncomm_ring
  have h2 : (1 - e) * (e * y) = ((1 - e) * e) * y := (mul_assoc (1 - e) e y).symm
  have h3 : (e * x) * (e * y) = e * (x * e) * y := by
    rw [← mul_assoc (e * x) e y, mul_assoc e x e]
  calc (e * x + (1 - e)) * (e * y + (1 - e))
      = (e * x) * (e * y) + (e * x) * (1 - e) + (1 - e) * (e * y) + (1 - e) * (1 - e) := by
          rw [mul_add, add_mul, add_mul]; abel
    _ = (e * e) * (x * y) + 0 * x + 0 * y + (1 - e) := by
          rw [h1, h2, h3, hcx, ← mul_assoc e e x, mul_assoc (e * e) x y,
            he.mul_one_sub_self, he.one_sub_mul_self, he.one_sub.eq]
    _ = e * (x * y) + (1 - e) := by rw [he.eq, zero_mul, zero_mul]; abel

private lemma mul_eq_idempotent_comm_of_isIdempotentCentral
    (hab : Ring.IsIdempotentCentral R) {e x y : R}
    (hx : e * x = x) (hxr : x * e = x) (hxy : x * y = e) : y * x = e := by
  have hyx_idem : IsIdempotentElem (y * x) := by
    change (y * x) * (y * x) = y * x
    calc (y * x) * (y * x) = y * ((x * y) * x) := by noncomm_ring
      _ = y * (e * x) := by rw [hxy]
      _ = y * x := by rw [hx]
  have hyx_cent : y * x ∈ Subring.center R :=
    @Ring.IsIdempotentCentral.mem_subring_center R _ hab (y * x) hyx_idem
  have hcomm : (y * x) * x = x * (y * x) := (Subring.mem_center_iff.mp hyx_cent x).symm
  have hxx : (y * x) * x = x := by
    calc (y * x) * x = x * (y * x) := hcomm
      _ = (x * y) * x := (mul_assoc x y x).symm
      _ = e * x := by rw [hxy]
      _ = x := hx
  calc y * x = y * (x * e) := by rw [hxr]
    _ = y * (x * (x * y)) := by rw [hxy]
    _ = ((y * x) * x) * y := by noncomm_ring
    _ = x * y := by rw [hxx]
    _ = e := hxy

private lemma exists_idempotent_clean_pair_of_not_isBoolean_quotient_jacobson
    (hsemi : PaperLib.IsSemipotentRing R) (hab : Ring.IsIdempotentCentral R)
    (hnotb : ¬ PaperLib.Ring.IsBoolean (R ⧸ Ring.jacobson R)) :
    ∃ e u w : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ∈ Subring.center R ∧
      IsUnit u ∧ IsUnit w ∧ u = e + w ∧ u - 1 = e * (u - 1) ∧ w - 1 = e * (w - 1) := by
  have hex : ∃ xbar : R ⧸ Ring.jacobson R, ¬ IsIdempotentElem xbar := by
    by_contra hall
    push Not at hall
    exact hnotb (PaperLib.Ring.isBoolean_iff.mpr hall)
  obtain ⟨xbar, hxbar⟩ := hex
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  have hnotJ : a - a * a ∉ Ring.jacobson R := by
    intro hmem
    apply hxbar
    change Ideal.Quotient.mk (Ring.jacobson R) (a * a) = Ideal.Quotient.mk (Ring.jacobson R) a
    rw [Ideal.Quotient.eq]
    simpa only [neg_sub] using (Ring.jacobson R).neg_mem hmem
  obtain ⟨t, he_ne, he⟩ :=
    (PaperLib.isSemipotentRing_iff_exists_mul_right.mp hsemi) (a - a * a) hnotJ
  let e : R := (a - a * a) * t
  have he_eq : e = (a - a * a) * t := rfl
  have he_cent : e ∈ Subring.center R :=
    @Ring.IsIdempotentCentral.mem_subring_center R _ hab e he
  have hce : ∀ z : R, z * e = e * z := fun z ↦ Subring.mem_center_iff.mp he_cent z
  have hproj_mul : ∀ y z : R, e * (y * z) = (e * y) * (e * z) := fun y z ↦ Eq.symm <| by
    calc (e * y) * (e * z) = ((e * y) * e) * z := by rw [← mul_assoc (e * y) e z]
      _ = (e * (y * e)) * z := by rw [mul_assoc e y e]
      _ = (e * (e * y)) * z := by rw [hce y]
      _ = ((e * e) * y) * z := by rw [← mul_assoc e e y]
      _ = (e * y) * z := by rw [he.eq]
      _ = e * (y * z) := mul_assoc e y z
  let u : R := e * a + (1 - e)
  let uinv : R := e * ((1 - a) * (e * t)) + (1 - e)
  let w : R := e * (a - 1) + (1 - e)
  let winv : R := e * (-(a * (e * t))) + (1 - e)
  have hu_prod : e * (a * ((1 - a) * (e * t))) = e := by
    calc e * (a * ((1 - a) * (e * t)))
        = e * (((a - a * a) * e) * t) := by noncomm_ring
      _ = (e * e) * ((a - a * a) * t) := by rw [hce (a - a * a)]; noncomm_ring
      _ = e := by rw [he.eq, ← he_eq, he.eq]
  have hu_mul : u * uinv = 1 := by
    rw [corner_add_one_sub_mul he he_cent, hu_prod]; abel
  have huinv_mul : uinv * u = 1 := by
    rw [corner_add_one_sub_mul he he_cent]
    have hleft_l : e * (e * a) = e * a := by rw [← mul_assoc, he.eq]
    have hleft_r : (e * a) * e = e * a := by rw [mul_assoc, hce a, ← mul_assoc, he.eq]
    have hright : (e * a) * (e * ((1 - a) * (e * t))) = e :=
      (hproj_mul a ((1 - a) * (e * t))).symm.trans hu_prod
    have hcomm_back :=
      mul_eq_idempotent_comm_of_isIdempotentCentral hab hleft_l hleft_r hright
    rw [hproj_mul, hcomm_back]; abel
  have hw_prod : e * ((a - 1) * (-(a * (e * t)))) = e := by
    calc e * ((a - 1) * (-(a * (e * t))))
        = e * (((a - a * a) * e) * t) := by noncomm_ring
      _ = (e * e) * ((a - a * a) * t) := by rw [hce (a - a * a)]; noncomm_ring
      _ = e := by rw [he.eq, ← he_eq, he.eq]
  have hw_mul : w * winv = 1 := by
    rw [corner_add_one_sub_mul he he_cent, hw_prod]; abel
  have hwinv_mul : winv * w = 1 := by
    rw [corner_add_one_sub_mul he he_cent]
    have hleft_l : e * (e * (a - 1)) = e * (a - 1) := by rw [← mul_assoc, he.eq]
    have hleft_r : (e * (a - 1)) * e = e * (a - 1) := by
      rw [mul_assoc, hce (a - 1), ← mul_assoc, he.eq]
    have hright : (e * (a - 1)) * (e * (-(a * (e * t)))) = e :=
      (hproj_mul (a - 1) (-(a * (e * t)))).symm.trans hw_prod
    have hcomm_back :=
      mul_eq_idempotent_comm_of_isIdempotentCentral hab hleft_l hleft_r hright
    rw [hproj_mul, hcomm_back]; abel
  have hsub_id : ∀ x : R, e * x + (1 - e) - 1 = e * (e * x + (1 - e) - 1) := fun x ↦ by
    have hrhs : e * (e * x + (1 - e) - 1) = e * x - e := by
      calc e * (e * x + (1 - e) - 1)
          = (e * e) * x + e * (1 - e) - e * 1 := by noncomm_ring
        _ = e * x - e := by rw [he.eq, he.mul_one_sub_self, mul_one, add_zero]
    rw [hrhs]; abel
  refine ⟨e, u, w, he, he_ne, he_cent, ⟨⟨u, uinv, hu_mul, huinv_mul⟩, rfl⟩,
    ⟨⟨w, winv, hw_mul, hwinv_mul⟩, rfl⟩, ?_, hsub_id a, hsub_id (a - 1)⟩
  dsimp only [u, w]; noncomm_ring

private lemma isBoolean_quotient_jacobson_of_semipotent_ab_uu
    (hsemi : PaperLib.IsSemipotentRing R) (hab : Ring.IsIdempotentCentral R)
    (huu : PaperLib.Ring.IsUURing R) : PaperLib.Ring.IsBoolean (R ⧸ Ring.jacobson R) := by
  by_contra hnotb
  obtain ⟨e, u, w, he, he_ne, he_cent, hu, hw, huw, _, _⟩ :=
    exists_idempotent_clean_pair_of_not_isBoolean_quotient_jacobson hsemi hab hnotb
  have hu_nil : IsNilpotent (u - 1) :=
    @PaperLib.Ring.IsUURing.isNilpotent_sub_one_of_isUnit R _ huu u hu
  have hw_nil : IsNilpotent (w - 1) :=
    @PaperLib.Ring.IsUURing.isNilpotent_sub_one_of_isUnit R _ huu w hw
  have hcomm_uw : Commute (u - 1) (w - 1) := by
    have hcw : Commute e (w - 1) := (Subring.mem_center_iff.mp he_cent (w - 1)).symm
    have huw' : u - 1 = e + (w - 1) := by rw [huw]; abel
    rw [huw']
    exact hcw.add_left (Commute.refl (w - 1))
  have he_eq_sub : e = (u - 1) - (w - 1) := by rw [huw]; abel
  have he_nil : IsNilpotent e := he_eq_sub ▸ hcomm_uw.isNilpotent_sub hu_nil hw_nil
  exact he_ne (eq_zero_of_isIdempotentElem_of_isNilpotent he he_nil)

/-- **Characterization of Uniquely Nil-Clean Rings**: for an associative unital ring `R`, the
following three conditions are equivalent:
1. `R` is a uniquely nil-clean ring (`PaperLib.Ring.IsUniquelyNilCleanRing R`);
2. `R` is a semipotent CUNC-ring (`PaperLib.IsSemipotentRing R ∧ Ring.IsCUNCRing R`);
3. `R` is abelian (`Ring.IsIdempotentCentral R`), `Ring.jacobson R` is nil, and
   `R ⧸ Ring.jacobson R` is Boolean (`PaperLib.Ring.IsBoolean`). -/
theorem isUniquelyNilCleanRing_tfae_cunc :
    List.TFAE
      [PaperLib.Ring.IsUniquelyNilCleanRing R,
       PaperLib.IsSemipotentRing R ∧ Ring.IsCUNCRing R,
       Ring.IsIdempotentCentral R ∧ (∀ x ∈ Ring.jacobson R, IsNilpotent x) ∧
         PaperLib.Ring.IsBoolean (R ⧸ Ring.jacobson R)] := by
  tfae_have 1 → 2 := fun hunc ↦ ⟨inferInstance, inferInstance⟩
  tfae_have 2 → 3 := fun ⟨hsemi, hc⟩ ↦ by
    obtain ⟨hab, huu⟩ := isCUNCRing_iff_isIdempotentCentral_and_isUURing.mp hc
    obtain ⟨hJ, _, _⟩ := isCUNCRing_iff_jacobson_isNil_and_quotient.mp hc
    exact ⟨hab, hJ, isBoolean_quotient_jacobson_of_semipotent_ab_uu hsemi hab huu⟩
  tfae_have 3 → 1 := ((PaperLib.Ring.isUniquelyNilCleanRing_tfae_abelian (R := R)).out 3 1).mp
  tfae_finish

/-- An associative unital ring `R` is uniquely nil-clean if and only if `R` is a semipotent
CUNC-ring. -/
theorem isUniquelyNilCleanRing_iff_isSemipotentRing_and_isCUNCRing :
    PaperLib.Ring.IsUniquelyNilCleanRing R ↔ PaperLib.IsSemipotentRing R ∧ Ring.IsCUNCRing R :=
  (isUniquelyNilCleanRing_tfae_cunc (R := R)).out 1 2

/-- Over any CUNC-ring `R`, the five properties of being uniquely nil-clean, nil-clean, clean,
exchange, and semipotent are equivalent. -/
theorem isUniquelyNilCleanRing_tfae_of_isCUNCRing [Ring.IsCUNCRing R] :
    List.TFAE
      [PaperLib.Ring.IsUniquelyNilCleanRing R,
       PaperLib.Ring.IsNilCleanRing R,
       _root_.Ring.IsCleanRing R,
       _root_.Ring.IsExchangeRing R,
       PaperLib.IsSemipotentRing R] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 5 := fun _ ↦ inferInstance
  tfae_have 5 → 1 := fun hsemi ↦
    isUniquelyNilCleanRing_iff_isSemipotentRing_and_isCUNCRing.mpr ⟨hsemi, ‹_›⟩
  tfae_finish

/-- Over a semipotent ring `R`, `R` is a CUNC-ring if and only if `R` is a CUC-ring and
`Ring.jacobson R` is nil. -/
theorem isCUNCRing_iff_isCUCRing_and_jacobson_isNil [PaperLib.IsSemipotentRing R] :
    Ring.IsCUNCRing R ↔ Ring.IsCUCRing R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
  refine ⟨fun hc ↦ ?_, fun ⟨hcuc, hJ⟩ ↦ ?_⟩
  · have hunc : PaperLib.Ring.IsUniquelyNilCleanRing R :=
      isUniquelyNilCleanRing_iff_isSemipotentRing_and_isCUNCRing.mpr ⟨‹_›, hc⟩
    obtain ⟨_, hJ, _⟩ :=
      ((PaperLib.Ring.isUniquelyNilCleanRing_tfae_abelian (R := R)).out 1 3).mp hunc
    exact ⟨inferInstance, hJ⟩
  · have hab : Ring.IsIdempotentCentral R := Ring.isIdempotentCentral_iff.mpr fun e he ↦ by
      have hclean : _root_.Ring.IsCleanElem (e + 1) :=
        _root_.Ring.isCleanElem_iff.mpr ⟨e, 1, he, isUnit_one, rfl⟩
      exact _root_.IsIdempotentElem.mem_center_of_isUniquelyCleanElem_add_one he
        ((isCUCRing_iff.mp hcuc) hclean)
    have hbool : PaperLib.Ring.IsBoolean (R ⧸ Ring.jacobson R) := by
      by_contra hnotb
      obtain ⟨e, u, w, he, he_ne, _, hu, hw, huw, _, _⟩ :=
        exists_idempotent_clean_pair_of_not_isBoolean_quotient_jacobson ‹_› hab hnotb
      have huc_u : _root_.Ring.IsUniquelyCleanElem u :=
        (isCUCRing_iff.mp hcuc) (_root_.Ring.isStronglyCleanElem_of_isUnit hu).isCleanElem
      obtain ⟨e₀, _, huniq⟩ := _root_.Ring.isUniquelyCleanElem_iff.mp huc_u
      have h0_eq : (0 : R) = e₀ :=
        huniq 0 ⟨IsIdempotentElem.zero, by simpa only [sub_zero] using hu⟩
      have he_sub : u - e = w := by rw [huw]; abel
      have he_eq : e = e₀ := huniq e ⟨he, he_sub ▸ hw⟩
      exact he_ne (he_eq.trans h0_eq.symm)
    have hunc : PaperLib.Ring.IsUniquelyNilCleanRing R :=
      ((PaperLib.Ring.isUniquelyNilCleanRing_tfae_abelian (R := R)).out 3 1).mp
        (⟨hab, hJ, hbool⟩ : Ring.IsIdempotentCentral R ∧
          (∀ x ∈ Ring.jacobson R, IsNilpotent x) ∧
            PaperLib.Ring.IsBoolean (R ⧸ Ring.jacobson R))
    infer_instance

end SemipotentCUNC

end Ring

end arxiv_2307_16237

end Papers
