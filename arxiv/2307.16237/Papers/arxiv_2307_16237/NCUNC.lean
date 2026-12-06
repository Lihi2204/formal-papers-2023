module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jian Cui, Peter Danchev, and Danya Jin, "Rings whose Nil-Clean and Clean Elements are Uniquely
Nil-Clean", arXiv:2307.16237 (v1), https://arxiv.org/abs/2307.16237. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Papers.arxiv_2307_16237.UniquelyCleanBasic
public import Mathlib.Algebra.Quaternion

import Mathlib.Tactic.NoncommRing
import PaperLib.RingTheory.Idempotents.UniquelyClean.UnipotentUnits

/-!
# Nil-Clean Elements Are Uniquely Nil-Clean

This module formalizes Section 2 ("Nil-clean elements are uniquely nil-clean") of Jian Cui,
Peter Danchev, and Danya Jin, *Rings whose Nil-Clean and Clean Elements are Uniquely Nil-Clean*,
`arXiv:2307.16237` (`v1`, `main.tex`, lines 197–335).

Over an arbitrary associative unital ring `R`, we characterize when every nilpotent element is
uniquely nil-clean, introduce the class `Ring.IsNCUNCRing R` of NCUNC-rings (rings in which every
nil-clean element is uniquely nil-clean), establish the six-way equivalence showing that
NCUNC-rings coincide with abelian (`Ring.IsIdempotentCentral`) rings, prove the `T_2(ZMod 2)`
separation showing that `(nil(R) + nil(R)) ∩ idem(R) = {0}` alone does not force abelianity,
prove the nil-ideal quotient lifting characterization of abelian rings, and exhibit the
noncommutative, non-reduced, nontrivial witness `ZMod 4 × Quaternion ℚ`.

## Main declarations

* `Ring.forall_isNilpotent_isUniquelyNilCleanElement_iff`,
  `Ring.forall_isNilpotent_isUniquelyNilCleanElement_tfae`: every nilpotent element of `R` is
  uniquely nil-clean if and only if `(nil(R) + nil(R)) ∩ idem(R) = {0}`.
* `Ring.IsNCUNCRing`, `Ring.isNCUNCRing_iff`, `Ring.instIsNCUNCRingOfSubsingleton`,
  `RingEquiv.isNCUNCRing_iff`: the class of NCUNC-rings and its basic API.
* `Ring.isNCUNCRing_tfae`, `Ring.isNCUNCRing_iff_isIdempotentCentral`,
  `Ring.IsNCUNCRing.toIsIdempotentCentral`, `Ring.IsIdempotentCentral.isNCUNCRing`: six-way
  characterization of NCUNC-rings and equivalence with abelian rings.
* `Ring.isNCUNCRing_of_commRing`, `Ring.instIsNCUNCRingOfCommRing`,
  `Ring.isNCUNCRing_of_isReduced`, `Ring.isNCUNCRing_of_idempotent_eq_zero_or_one`: commutative
  rings, reduced rings, and rings with only trivial idempotents are NCUNC-rings.
* `Matrix.nil_add_nil_inter_idem_eq_zero_and_not_isIdempotentCentral_upperTriangular_two_zmod_two`:
  `T_2(ZMod 2)` satisfies `(nil + nil) ∩ idem = {0}` yet is neither abelian nor NCUNC.
* `Ring.isIdempotentCentral_iff_quotient_and_existsUnique_lift_of_isNil`,
  `Ring.isIdempotentCentral_quotient_tfae_of_isNil`: modulo a nil two-sided ideal `I`, `R` is
  abelian if and only if `R ⧸ I` is abelian and idempotents lift uniquely modulo `I`.
* `Ring.isNCUNCRing_zmod_four_prod_quaternion_rat`: noncommutative, non-reduced, nontrivial
  NCUNC-ring witness `ZMod 4 × Quaternion ℚ` possessing nontrivial idempotents and nonzero
  nilpotent elements.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`lines 197–335`):
* Proposition 2.1 (`lines 201–204`):
  `Ring.forall_isNilpotent_isUniquelyNilCleanElement_iff`,
  `Ring.forall_isNilpotent_isUniquelyNilCleanElement_tfae`.
* Definition of NCUNC-ring (`lines 221–222`): `Ring.IsNCUNCRing`, `Ring.isNCUNCRing_iff`,
  `Ring.instIsNCUNCRingOfSubsingleton`, `RingEquiv.isNCUNCRing_iff`.
* Theorem 2.2 (`lines 231–238`): `Ring.isNCUNCRing_tfae`,
  `Ring.isNCUNCRing_iff_isIdempotentCentral`, `Ring.IsNCUNCRing.toIsIdempotentCentral`,
  `Ring.IsIdempotentCentral.isNCUNCRing`.
* Consequences of Theorem 2.2 (`lines 286–287`): `Ring.isNCUNCRing_of_commRing`,
  `Ring.instIsNCUNCRingOfCommRing`, `Ring.isNCUNCRing_of_isReduced`,
  `Ring.isNCUNCRing_of_idempotent_eq_zero_or_one`.
* Remark 2.3 (`lines 289–295`):
  `Matrix.nil_add_nil_inter_idem_eq_zero_and_not_isIdempotentCentral_upperTriangular_two_zmod_two`.
* Corollary 2.4 (`lines 300–303`):
  `IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center` (recalling
  `PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center`).
* Corollary 2.5 (`lines 307–312`):
  `Ring.isIdempotentCentral_iff_quotient_and_existsUnique_lift_of_isNil`,
  `Ring.isIdempotentCentral_quotient_tfae_of_isNil`.

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped Pointwise

namespace Papers.arxiv_2307_16237

namespace Ring

/-! ### 1. Uniquely Nil-Clean Nilpotent Elements -/

section NilpotentUniquelyNilClean

variable {R : Type*} [Ring R]

private lemma zero_mem_nil_add_nil_inter_idem :
    (0 : R) ∈ ({q : R | IsNilpotent q} + {q : R | IsNilpotent q}) ∩
      {e : R | IsIdempotentElem e} :=
  ⟨Set.mem_add.mpr ⟨0, IsNilpotent.zero, 0, IsNilpotent.zero, add_zero 0⟩, IsIdempotentElem.zero⟩

private lemma zero_mem_idem_sub_idem_inter_nil :
    (0 : R) ∈ ({e : R | IsIdempotentElem e} - {e : R | IsIdempotentElem e}) ∩
      {q : R | IsNilpotent q} :=
  ⟨Set.mem_sub.mpr ⟨0, IsIdempotentElem.zero, 0, IsIdempotentElem.zero, sub_zero 0⟩,
    IsNilpotent.zero⟩

private lemma eq_zero_of_isIdempotentElem_of_isNilpotent {x : R} (hx : IsIdempotentElem x)
    (hn : IsNilpotent x) : x = 0 := by
  obtain ⟨k, hk⟩ := hn
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [pow_zero] at hk
    have _ : Subsingleton R := subsingleton_of_zero_eq_one hk.symm
    exact Subsingleton.elim x 0
  · rwa [hx.pow_eq hk_pos.ne'] at hk

/-- Over any associative unital ring `R`, every nilpotent element of `R` is uniquely nil-clean if
and only if `({q : R | IsNilpotent q} + {q : R | IsNilpotent q}) ∩ {e : R | IsIdempotentElem e} =
{0}`. -/
theorem forall_isNilpotent_isUniquelyNilCleanElement_iff :
    (∀ q : R, IsNilpotent q → PaperLib.Ring.IsUniquelyNilCleanElement q) ↔
      ({q : R | IsNilpotent q} + {q : R | IsNilpotent q}) ∩ {e : R | IsIdempotentElem e} = {0} := by
  refine ⟨fun h ↦ Set.Subset.antisymm (fun e ⟨he_sum, he_idem⟩ ↦ ?_) ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_add.mp he_sum
    obtain ⟨f₀, _, huniq⟩ := PaperLib.Ring.isUniquelyNilCleanElement_iff.mp (h c hc)
    have h0 : (0 : R) = f₀ := huniq 0 ⟨IsIdempotentElem.zero, by rw [sub_zero]; exact hc⟩
    have hsub : c - (b + c) = -b := by abel
    have hbc : b + c = f₀ := huniq (b + c) ⟨he_idem, hsub ▸ hb.neg⟩
    exact Set.mem_singleton_iff.mpr (hbc.trans h0.symm)
  · exact Set.singleton_subset_iff.mpr zero_mem_nil_add_nil_inter_idem
  · refine PaperLib.Ring.isUniquelyNilCleanElement_iff.mpr
      ⟨0, ⟨IsIdempotentElem.zero, by simpa only [sub_zero] using hb⟩, fun f ⟨hf, hbf⟩ ↦ ?_⟩
    have hf_mem : f ∈ ({q : R | IsNilpotent q} + {q : R | IsNilpotent q}) ∩
        {e : R | IsIdempotentElem e} :=
      ⟨Set.mem_add.mpr ⟨b, hb, -(b - f), hbf.neg, by abel⟩, hf⟩
    exact Set.mem_singleton_iff.mp (h ▸ hf_mem)

/-- `List.TFAE` formulation of `Ring.forall_isNilpotent_isUniquelyNilCleanElement_iff`. -/
theorem forall_isNilpotent_isUniquelyNilCleanElement_tfae :
    List.TFAE
      [∀ q : R, IsNilpotent q → PaperLib.Ring.IsUniquelyNilCleanElement q,
       ({q : R | IsNilpotent q} + {q : R | IsNilpotent q}) ∩
         {e : R | IsIdempotentElem e} = {0}] := by
  tfae_have 1 ↔ 2 := forall_isNilpotent_isUniquelyNilCleanElement_iff
  tfae_finish

end NilpotentUniquelyNilClean

/-! ### 2. Definition and Basic API of NCUNC-Rings -/

/-- An associative unital ring `R` is an *NCUNC-ring* if every nil-clean element of `R` is uniquely
nil-clean. -/
class IsNCUNCRing (R : Type*) [Ring R] : Prop where
  /-- Every nil-clean element of an NCUNC-ring is uniquely nil-clean. -/
  isUniquelyNilCleanElement_of_isNilCleanElement :
    ∀ ⦃r : R⦄, PaperLib.Ring.IsNilCleanElement r → PaperLib.Ring.IsUniquelyNilCleanElement r

section NCUNCDefs

variable {R S : Type*} [Ring R] [Ring S]

/-- Unfolding characterization of `Ring.IsNCUNCRing`. -/
@[grind =]
theorem isNCUNCRing_iff :
    Ring.IsNCUNCRing R ↔
      ∀ ⦃r : R⦄, PaperLib.Ring.IsNilCleanElement r → PaperLib.Ring.IsUniquelyNilCleanElement r :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton ring is an NCUNC-ring. -/
instance instIsNCUNCRingOfSubsingleton [Subsingleton R] : Ring.IsNCUNCRing R where
  isUniquelyNilCleanElement_of_isNilCleanElement {r} _ :=
    PaperLib.Ring.IsUniquelyNilCleanRing.isUniquelyNilCleanElement r

end NCUNCDefs

end Ring

namespace RingEquiv

/-- Ring isomorphisms preserve and reflect `Ring.IsNCUNCRing`. -/
theorem isNCUNCRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsNCUNCRing R ↔ Ring.IsNCUNCRing S := by
  rw [Ring.isNCUNCRing_iff, Ring.isNCUNCRing_iff]
  refine ⟨fun h s hs ↦ ?_, fun h r hr ↦ ?_⟩
  · have hsymm : PaperLib.Ring.IsNilCleanElement (e.symm s) :=
      (PaperLib.Ring.isNilCleanElement_ringEquiv_iff e.symm).mpr hs
    simpa only [e.apply_symm_apply] using
      (PaperLib.RingEquiv.isUniquelyNilCleanElement_iff e (x := e.symm s)).mpr (h hsymm)
  · exact (PaperLib.RingEquiv.isUniquelyNilCleanElement_iff e (x := r)).mp
      (h ((PaperLib.Ring.isNilCleanElement_ringEquiv_iff e).mpr hr))

end RingEquiv

namespace Ring

/-! ### 3. Six-Way Characterization of NCUNC-Rings and Consequences -/

section NCUNCCharacterization

variable {R : Type*} [Ring R]

private lemma isNCUNCRing_of_isIdempotentCentral_aux (hab : Ring.IsIdempotentCentral R) :
    Ring.IsNCUNCRing R := by
  refine isNCUNCRing_iff.mpr fun r hr ↦ ?_
  obtain ⟨e, b, he, hb, rfl⟩ := PaperLib.Ring.isNilCleanElement_iff.mp hr
  refine PaperLib.Ring.isUniquelyNilCleanElement_iff.mpr
    ⟨e, ⟨he, by simpa only [add_sub_cancel_left] using hb⟩, fun f ⟨hf, hfb⟩ ↦ ?_⟩
  let c : R := e + b - f
  have hc : IsNilpotent c := hfb
  have hcb_eq : c - b = e - f := by dsimp only [c]; abel
  have he_cent : e ∈ Subring.center R :=
    @Ring.IsIdempotentCentral.mem_subring_center R _ hab e he
  have hf_cent : f ∈ Subring.center R :=
    @Ring.IsIdempotentCentral.mem_subring_center R _ hab f hf
  have hef_cent : e - f ∈ Subring.center R := Subring.sub_mem _ he_cent hf_cent
  have hcomm_cb : Commute c b := by
    have hcb_comm : (c - b) * b = b * (c - b) :=
      (Subring.mem_center_iff.mp (hcb_eq.symm ▸ hef_cent) b).symm
    rw [sub_mul, mul_sub] at hcb_comm
    exact sub_left_inj.mp hcb_comm
  have hnil_ef : IsNilpotent (e - f) := hcb_eq ▸ hcomm_cb.isNilpotent_sub hc hb
  have hcomm_ef : e * f = f * e := Subring.mem_center_iff.mp hf_cent e
  let g : R := (e - f) * (e - f)
  have hcube : g * (e - f) = e - f := by
    dsimp only [g]
    calc (e - f) * (e - f) * (e - f)
        = (e * e - e * f - f * e + f * f) * (e - f) := by noncomm_ring
      _ = (e - 2 * (e * f) + f) * (e - f) := by rw [he.eq, hf.eq, ← hcomm_ef]; noncomm_ring
      _ = e * e - e * f - 2 * (e * (f * e)) + 2 * (e * (f * f)) + f * e - f * f := by noncomm_ring
      _ = e - f := by rw [he.eq, hf.eq, ← hcomm_ef, ← mul_assoc e e f, he.eq]; noncomm_ring
  have hg_idem : IsIdempotentElem g := by
    change g * ((e - f) * (e - f)) = g
    rw [← mul_assoc, hcube]
  have hg_nil : IsNilpotent g := (Commute.refl (e - f)).isNilpotent_mul_left hnil_ef
  have hg0 : g = 0 := eq_zero_of_isIdempotentElem_of_isNilpotent hg_idem hg_nil
  exact (sub_eq_zero.mp (by rw [← hcube, hg0, zero_mul])).symm

/-- **Six-Way Characterization of NCUNC-Rings**: for an associative unital ring `R`, the following
six conditions are equivalent:
1. `R` is an NCUNC-ring (`Ring.IsNCUNCRing R`);
2. every strongly nil-clean element of `R` is uniquely nil-clean;
3. every idempotent element of `R` is uniquely nil-clean;
4. `R` is an abelian ring (`Ring.IsIdempotentCentral R`);
5. every idempotent of `R` commutes with every nilpotent of `R`, and
   `({q : R | IsNilpotent q} + {q : R | IsNilpotent q}) ∩ {e : R | IsIdempotentElem e} = {0}`;
6. `({e : R | IsIdempotentElem e} - {e : R | IsIdempotentElem e}) ∩ {q : R | IsNilpotent q} =
   {0}`. -/
theorem isNCUNCRing_tfae :
    List.TFAE
      [Ring.IsNCUNCRing R,
       ∀ r : R, PaperLib.Ring.IsStronglyNilCleanElement r →
         PaperLib.Ring.IsUniquelyNilCleanElement r,
       ∀ e : R, IsIdempotentElem e → PaperLib.Ring.IsUniquelyNilCleanElement e,
       Ring.IsIdempotentCentral R,
       (∀ e q : R, IsIdempotentElem e → IsNilpotent q → Commute e q) ∧
         ({q : R | IsNilpotent q} + {q : R | IsNilpotent q}) ∩
           {e : R | IsIdempotentElem e} = {0},
       ({e : R | IsIdempotentElem e} - {e : R | IsIdempotentElem e}) ∩
         {q : R | IsNilpotent q} = {0}] := by
  tfae_have 1 → 2 := fun h r hr ↦ (isNCUNCRing_iff.mp h) hr.isNilCleanElement
  tfae_have 2 → 3 := fun h e he ↦ h e he.isStronglyNilCleanElement
  tfae_have 3 → 4 := fun h ↦
    Ring.isIdempotentCentral_iff.mpr fun e he ↦
      Subsemiring.mem_center_iff.mpr <| Subring.mem_center_iff.mp <|
        (PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center he).mp (h e he)
  tfae_have 4 → 1 := isNCUNCRing_of_isIdempotentCentral_aux
  tfae_have 4 → 5 := fun hab ↦ by
    have hnc : Ring.IsNCUNCRing R := isNCUNCRing_of_isIdempotentCentral_aux hab
    refine ⟨fun e q he _ ↦ @Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab e he q,
      forall_isNilpotent_isUniquelyNilCleanElement_iff.mp fun q hq ↦
        (isNCUNCRing_iff.mp hnc) hq.isStronglyNilCleanElement.isNilCleanElement⟩
  tfae_have 5 → 6 := by
    rintro ⟨hcomm, hnil_inter⟩
    refine Set.Subset.antisymm (fun x ⟨hx_diff, hx_nil⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr zero_mem_idem_sub_idem_inter_nil)
    obtain ⟨e, he, f, hf, rfl⟩ := Set.mem_sub.mp hx_diff
    have hcef : Commute e f := by
      have hex : e * (e - f) = (e - f) * e := (hcomm e (e - f) he hx_nil).eq
      rw [mul_sub, sub_mul, he.eq] at hex
      exact sub_right_inj.mp hex
    have he1f_idem : IsIdempotentElem (e * (1 - f)) :=
      he.mul_of_commute ((Commute.one_right e).sub_right hcef) hf.one_sub
    have he1f_sum : e * (1 - f) = (e - f) + (-(e - f)) * f := by
      calc e * (1 - f) = (e - f) * (1 - f) := by rw [sub_mul, hf.mul_one_sub_self, sub_zero]
        _ = (e - f) + (-(e - f)) * f := by noncomm_ring
    have hnxf_nil : IsNilpotent ((-(e - f)) * f) :=
      ((hcomm f (e - f) hf hx_nil).symm.neg_left).isNilpotent_mul_right hx_nil.neg
    have he1f_mem : e * (1 - f) ∈
        ({q : R | IsNilpotent q} + {q : R | IsNilpotent q}) ∩ {g : R | IsIdempotentElem g} :=
      ⟨Set.mem_add.mpr ⟨e - f, hx_nil, (-(e - f)) * f, hnxf_nil, he1f_sum.symm⟩, he1f_idem⟩
    have he1f_zero : e * (1 - f) = 0 := Set.mem_singleton_iff.mp (hnil_inter ▸ he1f_mem)
    have hef_sub : e - e * f = 0 := by simpa only [mul_sub, mul_one] using he1f_zero
    have hef_eq : e * f = e := (sub_eq_zero.mp hef_sub).symm
    have h1ef_idem : IsIdempotentElem ((1 - e) * f) :=
      he.one_sub.mul_of_commute ((Commute.one_left f).sub_left hcef) hf
    have h1ef_eq : (1 - e) * f = -(e - f) := by rw [sub_mul, one_mul, hef_eq]; abel
    have hneg_zero : -(e - f) = 0 :=
      eq_zero_of_isIdempotentElem_of_isNilpotent (h1ef_eq ▸ h1ef_idem) hx_nil.neg
    exact Set.mem_singleton_iff.mpr (neg_eq_zero.mp hneg_zero)
  tfae_have 6 → 3 := fun h e he ↦
    PaperLib.Ring.isUniquelyNilCleanElement_iff.mpr
      ⟨e, ⟨he, by rw [sub_self]; exact IsNilpotent.zero⟩, fun f ⟨hf, hef⟩ ↦ by
        have hmem : e - f ∈ ({g : R | IsIdempotentElem g} - {g : R | IsIdempotentElem g}) ∩
            {q : R | IsNilpotent q} :=
          ⟨Set.mem_sub.mpr ⟨e, he, f, hf, rfl⟩, hef⟩
        exact (sub_eq_zero.mp (Set.mem_singleton_iff.mp (h ▸ hmem))).symm⟩
  tfae_finish

/-- An associative unital ring `R` is an NCUNC-ring if and only if `R` is abelian
(`Ring.IsIdempotentCentral R`). -/
theorem isNCUNCRing_iff_isIdempotentCentral :
    Ring.IsNCUNCRing R ↔ Ring.IsIdempotentCentral R :=
  (isNCUNCRing_tfae (R := R)).out 1 4

/-- Every NCUNC-ring is abelian (`Ring.IsIdempotentCentral`). -/
instance (priority := 100) IsNCUNCRing.toIsIdempotentCentral [Ring.IsNCUNCRing R] :
    Ring.IsIdempotentCentral R :=
  isNCUNCRing_iff_isIdempotentCentral.mp ‹_›

variable (R) in
/-- Every abelian ring is an NCUNC-ring (kept as a `theorem` rather than an `instance` to avoid a
typeclass cycle with `Ring.IsNCUNCRing.toIsIdempotentCentral`). -/
theorem IsIdempotentCentral.isNCUNCRing [Ring.IsIdempotentCentral R] : Ring.IsNCUNCRing R :=
  isNCUNCRing_iff_isIdempotentCentral.mpr ‹_›

/-- Every ring whose only idempotents are `0` and `1` is an NCUNC-ring. -/
theorem isNCUNCRing_of_idempotent_eq_zero_or_one
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : Ring.IsNCUNCRing R := by
  refine isNCUNCRing_iff_isIdempotentCentral.mpr (Ring.isIdempotentCentral_iff.mpr fun e he ↦ ?_)
  rcases h e he with rfl | rfl
  · exact Subsemiring.zero_mem _
  · exact Subsemiring.one_mem _

end NCUNCCharacterization

/-- Every commutative ring is an NCUNC-ring. -/
theorem isNCUNCRing_of_commRing (R : Type*) [CommRing R] : Ring.IsNCUNCRing R :=
  IsIdempotentCentral.isNCUNCRing R

/-- Typeclass instance witnessing that every commutative ring is an NCUNC-ring. -/
instance (priority := 100) instIsNCUNCRingOfCommRing {R : Type*} [CommRing R] :
    Ring.IsNCUNCRing R :=
  isNCUNCRing_of_commRing R

/-- Every reduced ring is an NCUNC-ring. -/
theorem isNCUNCRing_of_isReduced (R : Type*) [Ring R] [IsReduced R] : Ring.IsNCUNCRing R :=
  IsIdempotentCentral.isNCUNCRing R

end Ring

/-! ### 4. Separation Witness on `T_2(ZMod 2)` -/

namespace Matrix

/-- For `T₂ = Matrix.upperTriangularSubring (Fin 2) (ZMod 2)`, the intersection
`({q : T₂ | IsNilpotent q} + {q : T₂ | IsNilpotent q}) ∩ {e : T₂ | IsIdempotentElem e}` equals
`{0}`, yet `T₂` is neither abelian (`Ring.IsIdempotentCentral`) nor an NCUNC-ring
(`Ring.IsNCUNCRing`). -/
theorem
    nil_add_nil_inter_idem_eq_zero_and_not_isIdempotentCentral_upperTriangular_two_zmod_two :
    ({q : Matrix.upperTriangularSubring (Fin 2) (ZMod 2) | IsNilpotent q} +
        {q : Matrix.upperTriangularSubring (Fin 2) (ZMod 2) | IsNilpotent q}) ∩
      {e : Matrix.upperTriangularSubring (Fin 2) (ZMod 2) | IsIdempotentElem e} = {0} ∧
    ¬ Ring.IsIdempotentCentral (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) ∧
    ¬ Ring.IsNCUNCRing (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) := by
  have hnot_ab : ¬ Ring.IsIdempotentCentral (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) :=
    Matrix.isUURing_and_not_isIdempotentCentral_upperTriangular_two_zmod_two.2.2
  refine ⟨Set.Subset.antisymm (fun e ⟨he_sum, he_idem⟩ ↦ ?_) ?_, hnot_ab,
    fun h ↦ hnot_ab h.toIsIdempotentCentral⟩
  · obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_add.mp he_sum
    have hnil_val {q : Matrix.upperTriangularSubring (Fin 2) (ZMod 2)} (hq : IsNilpotent q) :
        ∀ i : Fin 2, q.1 i i = 0 := fun i ↦ by
      obtain ⟨k, hk⟩ := hq
      have hqk : q.1 ^ k = 0 := by
        simpa only [Subring.coe_pow, ZeroMemClass.coe_zero] using congrArg Subtype.val hk
      have hdiag_nil : IsNilpotent (q.1 i i) :=
        ((Matrix.mem_upperTriangularSubring.mp q.2).isNilpotent_iff_forall_diag.mp ⟨k, hqk⟩) i
      exact PaperLib.Ring.IsBoolean.eq_zero_of_isNilpotent hdiag_nil
    have hstrict : (b + c).1.IsStrictlyUpperTriangular :=
      Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag.mpr
        ⟨Matrix.mem_upperTriangularSubring.mp (b + c).2, fun i ↦ by
          rw [AddMemClass.coe_add, Matrix.add_apply, hnil_val hb i, hnil_val hc i, add_zero]⟩
    obtain ⟨m, hm⟩ := hstrict.isNilpotent
    have hbc_nil : IsNilpotent (b + c) :=
      ⟨m, Subtype.ext (by rwa [Subring.coe_pow, ZeroMemClass.coe_zero])⟩
    exact Set.mem_singleton_iff.mpr
      (Ring.eq_zero_of_isIdempotentElem_of_isNilpotent he_idem hbc_nil)
  · exact Set.singleton_subset_iff.mpr
      ⟨Set.mem_add.mpr ⟨0, IsNilpotent.zero, 0, IsNilpotent.zero, add_zero 0⟩,
        IsIdempotentElem.zero⟩

end Matrix

/-! ### 5. Nil-Ideal Quotient Lifting Characterization and Noncommutative Witness -/

namespace Ring

section QuotientNilIdeal

variable {R : Type*} [Ring R]

/-- Modulo any nil two-sided ideal `I` of an associative unital ring `R`, `R` is abelian
(`Ring.IsIdempotentCentral R`) if and only if `R ⧸ I` is abelian and every idempotent of `R ⧸ I`
lifts uniquely to an idempotent of `R`. -/
theorem isIdempotentCentral_iff_quotient_and_existsUnique_lift_of_isNil
    (I : Ideal R) [I.IsTwoSided] (hI : ∀ x ∈ I, IsNilpotent x) :
    Ring.IsIdempotentCentral R ↔
      Ring.IsIdempotentCentral (R ⧸ I) ∧
        ∀ ebar : R ⧸ I, IsIdempotentElem ebar →
          ∃! e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk I e = ebar := by
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  refine ⟨fun hab ↦ ⟨Ring.isIdempotentCentral_iff.mpr fun ebar hebar ↦ ?_, fun ebar hebar ↦ ?_⟩, ?_⟩
  · obtain ⟨e, he, rfl⟩ := PaperLib.Ideal.exists_isIdempotentElem_mk_eq_of_isNil I hI hebar
    refine Subsemiring.mem_center_iff.mpr fun xbar ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    simpa only [← map_mul] using
      congrArg π (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab e he x).symm.eq
  · obtain ⟨e, he, rfl⟩ := PaperLib.Ideal.exists_isIdempotentElem_mk_eq_of_isNil I hI hebar
    refine ⟨e, ⟨he, rfl⟩, fun f ⟨hf, hfe⟩ ↦ ?_⟩
    have he_unc : PaperLib.Ring.IsUniquelyNilCleanElement e :=
      (PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center he).mpr
        (@Ring.IsIdempotentCentral.mem_subring_center R _ hab e he)
    obtain ⟨e₀, _, huniq⟩ := PaperLib.Ring.isUniquelyNilCleanElement_iff.mp he_unc
    have he_eq : e = e₀ := huniq e ⟨he, by rw [sub_self]; exact IsNilpotent.zero⟩
    have hef_mem : e - f ∈ I := Ideal.Quotient.eq.mp hfe.symm
    have hf_eq : f = e₀ := huniq f ⟨hf, hI (e - f) hef_mem⟩
    exact hf_eq.trans he_eq.symm
  · rintro ⟨hab_q, hlift⟩
    refine ((isNCUNCRing_tfae (R := R)).out 3 4).mp fun e he ↦ ?_
    refine PaperLib.Ring.isUniquelyNilCleanElement_iff.mpr
      ⟨e, ⟨he, by rw [sub_self]; exact IsNilpotent.zero⟩, fun f ⟨hf, hef⟩ ↦ ?_⟩
    have hπe : IsIdempotentElem (π e) := he.map π
    have hπe_unc : PaperLib.Ring.IsUniquelyNilCleanElement (π e) :=
      (PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center hπe).mpr
        (@Ring.IsIdempotentCentral.mem_subring_center (R ⧸ I) _ hab_q (π e) hπe)
    obtain ⟨ebar₀, _, huniq_q⟩ := PaperLib.Ring.isUniquelyNilCleanElement_iff.mp hπe_unc
    have hπe_eq : π e = ebar₀ := huniq_q (π e) ⟨hπe, by rw [sub_self]; exact IsNilpotent.zero⟩
    have hπsub : π e - π f = π (e - f) := (map_sub π e f).symm
    have hπf_eq : π f = ebar₀ := huniq_q (π f) ⟨hf.map π, hπsub ▸ hef.map π⟩
    obtain ⟨g₀, _, huniq_lift⟩ := hlift (π e) hπe
    have he_g : e = g₀ := huniq_lift e ⟨he, rfl⟩
    have hf_g : f = g₀ := huniq_lift f ⟨hf, hπf_eq.trans hπe_eq.symm⟩
    exact hf_g.trans he_g.symm

/-- `List.TFAE` formulation of
`Ring.isIdempotentCentral_iff_quotient_and_existsUnique_lift_of_isNil`. -/
theorem isIdempotentCentral_quotient_tfae_of_isNil
    (I : Ideal R) [I.IsTwoSided] (hI : ∀ x ∈ I, IsNilpotent x) :
    List.TFAE
      [Ring.IsIdempotentCentral R,
       Ring.IsIdempotentCentral (R ⧸ I) ∧
         ∀ ebar : R ⧸ I, IsIdempotentElem ebar →
           ∃! e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk I e = ebar] := by
  tfae_have 1 ↔ 2 := isIdempotentCentral_iff_quotient_and_existsUnique_lift_of_isNil I hI
  tfae_finish

end QuotientNilIdeal

/-- Noncommutative, non-reduced, nontrivial witness of an NCUNC-ring: the direct product
`ZMod 4 × Quaternion ℚ` satisfies `Ring.IsNCUNCRing`, is noncommutative, is not reduced (since
`(2, 0)` is a nonzero nilpotent), and possesses a nontrivial idempotent (such as `(1, 0)` and
`(0, 1)`). -/
theorem isNCUNCRing_zmod_four_prod_quaternion_rat :
    Nontrivial (ZMod 4 × Quaternion ℚ) ∧
      Ring.IsNCUNCRing (ZMod 4 × Quaternion ℚ) ∧
      (∃ x y : ZMod 4 × Quaternion ℚ, x * y ≠ y * x) ∧
      (∃ e : ZMod 4 × Quaternion ℚ, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) ∧
      (∃ q : ZMod 4 × Quaternion ℚ, IsNilpotent q ∧ q ≠ 0) ∧
      ¬ IsReduced (ZMod 4 × Quaternion ℚ) := by
  have hnt4 : Nontrivial (ZMod 4) := Ring.isStronglyNilCleanRing_zmod_four.1
  have hnc : Ring.IsNCUNCRing (ZMod 4 × Quaternion ℚ) :=
    IsIdempotentCentral.isNCUNCRing (ZMod 4 × Quaternion ℚ)
  have hnoncomm : ∃ x y : ZMod 4 × Quaternion ℚ, x * y ≠ y * x := by
    let qi : Quaternion ℚ := ⟨0, 1, 0, 0⟩
    let qj : Quaternion ℚ := ⟨0, 0, 1, 0⟩
    refine ⟨(0, qi), (0, qj), fun h ↦ ?_⟩
    have hk : (qi * qj).imK = (qj * qi).imK := congrArg (fun p ↦ p.2.imK) h
    norm_num [qi, qj] at hk
  have hidem : ∃ e : ZMod 4 × Quaternion ℚ, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 :=
    ⟨(1, 0), Prod.ext (one_mul 1) (zero_mul 0),
      fun h ↦ one_ne_zero (congrArg Prod.fst h),
      fun h ↦ zero_ne_one (congrArg Prod.snd h)⟩
  have hq_nil : IsNilpotent ((2 : ZMod 4), (0 : Quaternion ℚ)) :=
    ⟨2, by rw [sq]; exact Prod.ext (by decide) (zero_mul 0)⟩
  have hq_ne : ((2 : ZMod 4), (0 : Quaternion ℚ)) ≠ 0 :=
    fun h ↦ absurd (congrArg Prod.fst h) (by decide)
  refine ⟨inferInstance, hnc, hnoncomm, hidem, ⟨(2, 0), hq_nil, hq_ne⟩, fun hred ↦ ?_⟩
  exact hq_ne (hred.eq_zero _ hq_nil)

end Ring

end arxiv_2307_16237

end Papers
