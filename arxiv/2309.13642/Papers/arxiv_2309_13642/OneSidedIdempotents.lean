module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua Yao, Junchao Wei, "One sided
   a_idempotent, one sided a_equivalent and SEP elements in a ring with involution",
   arXiv:2309.13642, https://arxiv.org/abs/2309.13642. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13642.Defs

import Mathlib.Tactic.NoncommRing

/-!
# One-Sided `a`-Idempotent Characterizations of SEP Elements (`arXiv:2309.13642`)

Formalizes Section 3 of Hua Yao and Junchao Wei, *"One sided $a$-idempotent, one sided
$a$-equivalent and $SEP$ elements in a ring with involution"* (`arXiv:2309.13642`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2309_13642.lemma_3_1`: duality between left `a`-idempotents `e` and right
  `a`-idempotents `a - e`.
* `Papers.arxiv_2309_13642.theorem_3_2`, `theorem_3_3`, `theorem_3_4`: characterizations of
  `IsSEPElem a` via one-sided idempotency relations between `a * (a#)* * a†`, `a† * a ^ 2`, and
  their differences.
* `Papers.arxiv_2309_13642.theorem_3_5` and `theorem_3_6`: characterizations via `a * (a#)* * a†`
  being a right `a`-idempotent and `a† * a ^ 2` being a left `(a†)*`-idempotent.

## Source correspondence

* `\label{lemma3.1}` (`main.tex` line 416): `lemma_3_1`.
* `\label{theorem3.2}` (`main.tex` line 421): `theorem_3_2`.
* `\label{theorem3.3}` (`main.tex` line 442): `theorem_3_3`.
* `\label{theorem3.4}` (`main.tex` line 457): `theorem_3_4`.
* `\label{theorem3.5}` (`main.tex` line 472): `theorem_3_5`.
* `\label{theorem3.6}` (`main.tex` line 488): `theorem_3_6`.

## Formalization Notes

* In `\label{theorem3.4}` (`main.tex` lines 467–469), items (4) and (5) are printed verbatim
  identically (`"right -a(a#)*a†-idempotent"`), whereas applying `\label{lemma3.1}` to item (4) of
  `\label{theorem3.3}` produces `"left -a(a#)*a†-idempotent"` for item (5). In `theorem_3_4`, item
  (5) is stated with `IsLeftMulIdempotent`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2309_13642

open StarRing

section RingIdentities

variable {R : Type*} [Ring R]

private theorem isLeftMulIdempotent_self (a : R) : IsLeftMulIdempotent a a :=
  pow_two a

private theorem isRightMulIdempotent_self (a : R) : IsRightMulIdempotent a a :=
  pow_two a

private theorem isLeftMulIdempotent_neg_iff (a e : R) :
    IsLeftMulIdempotent (-a) (-e) ↔ IsLeftMulIdempotent a e := by
  simp only [isLeftMulIdempotent_iff, neg_sq, neg_mul_neg]

private theorem isRightMulIdempotent_neg_iff (a e : R) :
    IsRightMulIdempotent (-a) (-e) ↔ IsRightMulIdempotent a e := by
  simp only [isRightMulIdempotent_iff, neg_sq, neg_mul_neg]

/-- An element `e` of a ring `R` is a left `a`-idempotent if and only if `a - e` is a right
`a`-idempotent. -/
theorem lemma_3_1 (a e : R) :
    IsLeftMulIdempotent a e ↔ IsRightMulIdempotent a (a - e) := by
  simp only [isLeftMulIdempotent_iff, isRightMulIdempotent_iff]
  constructor <;> intro h
  · calc (a - e) ^ 2 = a ^ 2 - a * e - e * a + e ^ 2 := by noncomm_ring
      _ = a ^ 2 - a * e - e * a + a * e := by rw [h]
      _ = (a - e) * a := by noncomm_ring
  · have hsub : (a - e) ^ 2 - (a - e) * a = 0 := sub_eq_zero.mpr h
    have hexp : (a - e) ^ 2 - (a - e) * a = e ^ 2 - a * e := by noncomm_ring
    rw [hexp] at hsub
    exact sub_eq_zero.mp hsub

private theorem isRightMulIdempotent_iff_isLeftMulIdempotent_sub (a e : R) :
    IsRightMulIdempotent a e ↔ IsLeftMulIdempotent a (a - e) := by
  simpa only [sub_sub_cancel] using (lemma_3_1 a (a - e)).symm

private theorem cube_mul_drazinInverse {a : R} (hg : IsGroupInvertible a) :
    a ^ 3 * drazinInverse a = a ^ 2 := by
  rw [pow_succ', mul_assoc, IsGroupInvertible.sq_mul_drazinInverse hg, sq]

end RingIdentities

section StarRingHelpers

variable {R : Type*} [Ring R] [StarRing R]

private theorem star_drazinInverse_mul_mul_moorePenroseInverse {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    star (drazinInverse a) * (a * moorePenroseInverse a) = star (drazinInverse a) := by
  have hmp := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  have hst := congrArg star (mul_moorePenroseInverse_mul_drazinInverse hg hm)
  rw [star_mul, hmp.2.2.1] at hst
  exact hst

private theorem moorePenroseInverse_mul_mul_star {a : R} (hm : IsMoorePenroseInvertible a) :
    moorePenroseInverse a * a * star a = star a := by
  have hmp := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  have hst : star (moorePenroseInverse a * a * star a) = a := by
    rw [star_mul, star_star, hmp.2.2.2, ← mul_assoc, hmp.1]
  simpa only [star_star] using congrArg star hst

private theorem star_mul_mul_moorePenroseInverse {a : R} (hm : IsMoorePenroseInvertible a) :
    star a * a * moorePenroseInverse a = star a := by
  have hmp := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  have hst : star (star a * a * moorePenroseInverse a) = a := by
    rw [mul_assoc, star_mul, star_star, hmp.2.2.1, hmp.1]
  simpa only [star_star] using congrArg star hst

private theorem star_drazinInverse_mul_star_mul_moorePenroseInverse {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    star (drazinInverse a) * star a * moorePenroseInverse a = moorePenroseInverse a := by
  simpa only [star_mul] using star_mul_drazinInverse_mul_moorePenroseInverse hg hm

private theorem star_mul_star_drazinInverse_mul_moorePenroseInverse {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    star a * star (drazinInverse a) * moorePenroseInverse a = moorePenroseInverse a := by
  have h := star_mul_drazinInverse_mul_moorePenroseInverse hg hm
  rw [IsGroupInvertible.mul_drazinInverse_eq hg, star_mul] at h
  exact h

private theorem star_mul_star_drazinInverse_mul_star_drazinInverse {a : R}
    (hg : IsGroupInvertible a) :
    star a * star (drazinInverse a) * star (drazinInverse a) = star (drazinInverse a) := by
  have hsq : drazinInverse a * drazinInverse a * a = drazinInverse a := by
    simpa only [sq] using (IsGroupInvertible.drazinInverse_eq_sq_mul hg).symm
  simpa only [star_mul, mul_assoc] using congrArg star hsq

private theorem mul_star_drazinInverse_mul_moorePenroseInverse_sq {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    (a * star (drazinInverse a) * moorePenroseInverse a) ^ 2 =
      a * star (drazinInverse a) * star (drazinInverse a) * moorePenroseInverse a := by
  rw [sq]
  calc a * star (drazinInverse a) * moorePenroseInverse a *
        (a * star (drazinInverse a) * moorePenroseInverse a)
      = a * star (drazinInverse a) *
          ((moorePenroseInverse a * a) * star (drazinInverse a)) * moorePenroseInverse a := by
        simp only [mul_assoc]
    _ = a * star (drazinInverse a) * star (drazinInverse a) * moorePenroseInverse a := by
        rw [moorePenroseInverse_mul_mul_star_drazinInverse hg hm]

private theorem moorePenroseInverse_mul_sq_sq {a : R} (hm : IsMoorePenroseInvertible a) :
    (moorePenroseInverse a * a ^ 2) ^ 2 = moorePenroseInverse a * a ^ 3 := by
  have hmp := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  rw [sq, sq, pow_succ, sq]
  calc moorePenroseInverse a * (a * a) * (moorePenroseInverse a * (a * a))
      = moorePenroseInverse a * a * (a * moorePenroseInverse a * a) * a := by
        simp only [mul_assoc]
    _ = moorePenroseInverse a * (a * a * a) := by
        rw [hmp.1]
        simp only [mul_assoc]

private theorem star_drazinInverse_mul_moorePenroseInverse_mul_triple {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    star (drazinInverse a) * moorePenroseInverse a * (a * star a * moorePenroseInverse a) =
      moorePenroseInverse a := by
  calc star (drazinInverse a) * moorePenroseInverse a * (a * star a * moorePenroseInverse a)
      = star (drazinInverse a) * (moorePenroseInverse a * a * star a) * moorePenroseInverse a := by
        simp only [mul_assoc]
    _ = star (drazinInverse a) * star a * moorePenroseInverse a := by
        rw [moorePenroseInverse_mul_mul_star hm]
    _ = moorePenroseInverse a :=
        star_drazinInverse_mul_star_mul_moorePenroseInverse hg hm

private theorem star_mul_moorePenroseInverse_mul_prod {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    star a * moorePenroseInverse a * (a * star (drazinInverse a) * moorePenroseInverse a) =
      moorePenroseInverse a := by
  calc star a * moorePenroseInverse a * (a * star (drazinInverse a) * moorePenroseInverse a)
      = star a * ((moorePenroseInverse a * a) * star (drazinInverse a)) *
          moorePenroseInverse a := by simp only [mul_assoc]
    _ = star a * star (drazinInverse a) * moorePenroseInverse a := by
        rw [moorePenroseInverse_mul_mul_star_drazinInverse hg hm]
    _ = moorePenroseInverse a :=
        star_mul_star_drazinInverse_mul_moorePenroseInverse hg hm

private theorem star_mul_moorePenroseInverse_mul_sq_prod {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    star a * moorePenroseInverse a *
        (a * star (drazinInverse a) * star (drazinInverse a) * moorePenroseInverse a) =
      star (drazinInverse a) * moorePenroseInverse a := by
  calc star a * moorePenroseInverse a *
        (a * star (drazinInverse a) * star (drazinInverse a) * moorePenroseInverse a)
      = star a * ((moorePenroseInverse a * a) * star (drazinInverse a)) *
          star (drazinInverse a) * moorePenroseInverse a := by simp only [mul_assoc]
    _ = (star a * star (drazinInverse a) * star (drazinInverse a)) * moorePenroseInverse a := by
        rw [moorePenroseInverse_mul_mul_star_drazinInverse hg hm]
    _ = star (drazinInverse a) * moorePenroseInverse a := by
        rw [star_mul_star_drazinInverse_mul_star_drazinInverse hg]

private theorem isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a)
    (h : star (drazinInverse a) * moorePenroseInverse a = moorePenroseInverse a * a) :
    IsSEPElem a := by
  refine (isSEPElem_iff_moorePenroseInverse_eq_star_mul_moorePenroseInverse_mul hg hm).mpr ?_
  calc moorePenroseInverse a
      = star a * star (drazinInverse a) * moorePenroseInverse a :=
        (star_mul_star_drazinInverse_mul_moorePenroseInverse hg hm).symm
    _ = star a * (star (drazinInverse a) * moorePenroseInverse a) := mul_assoc _ _ _
    _ = star a * (moorePenroseInverse a * a) := by rw [h]
    _ = star a * moorePenroseInverse a * a := (mul_assoc _ _ _).symm

private theorem isEPElem_of_proj_mul_eq {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a)
    (h : (a * moorePenroseInverse a) * (moorePenroseInverse a * a) =
      moorePenroseInverse a * a) :
    IsEPElem a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have hmp_eq := isMoorePenroseInverse_iff.mp hmp
  have hrev : (moorePenroseInverse a * a) * (a * moorePenroseInverse a) =
      moorePenroseInverse a * a := by
    have hst := congrArg star h
    rw [star_mul, hmp_eq.2.2.1, hmp_eq.2.2.2] at hst
    exact hst
  have ha_eq : a = a ^ 2 * moorePenroseInverse a := by
    calc a = a * (moorePenroseInverse a * a) := by rw [← mul_assoc, hmp_eq.1]
      _ = a * ((moorePenroseInverse a * a) * (a * moorePenroseInverse a)) := by rw [hrev]
      _ = (a * moorePenroseInverse a * a) * (a * moorePenroseInverse a) := by
          simp only [mul_assoc]
      _ = a ^ 2 * moorePenroseInverse a := by
          rw [hmp_eq.1, sq, mul_assoc]
  have hda : drazinInverse a * a = a * moorePenroseInverse a := by
    calc drazinInverse a * a = drazinInverse a * (a ^ 2 * moorePenroseInverse a) := by
          rw [← ha_eq]
      _ = (drazinInverse a * a ^ 2) * moorePenroseInverse a := (mul_assoc _ _ _).symm
      _ = a * moorePenroseInverse a := by rw [IsGroupInvertible.drazinInverse_mul_sq hg]
  exact (isEPElem_iff_isStarProjection_drazinInverse_mul hg hm).mpr
    (hda ▸ hmp.isOneThreeInverse.isStarProjection_mul)

private theorem star_moorePenroseInverse_mul_moorePenroseInverse_mul {a : R}
    (hm : IsMoorePenroseInvertible a) :
    star (moorePenroseInverse a) * moorePenroseInverse a * a = star (moorePenroseInverse a) := by
  have hmp := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  have hst := congrArg star hmp.2.1
  rw [star_mul, hmp.2.2.2] at hst
  simpa only [mul_assoc] using hst

end StarRingHelpers

section MainTheorems

variable {R : Type*} [Ring R] [StarRing R]

/-- A group- and Moore–Penrose-invertible element `a` is strongly EP if and only if
`a * (a#)* * a†` is a left `a† * a ^ 2`-idempotent. -/
theorem theorem_3_2 {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsLeftMulIdempotent (moorePenroseInverse a * a ^ 2)
        (a * star (drazinInverse a) * moorePenroseInverse a) := by
  have hmp := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  constructor
  · intro hsep
    rw [(isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep]
    exact isLeftMulIdempotent_self (moorePenroseInverse a * a ^ 2)
  · intro hidem
    rw [isLeftMulIdempotent_iff, mul_star_drazinInverse_mul_moorePenroseInverse_sq hg hm] at hidem
    have hmain : a * star (drazinInverse a) * star (drazinInverse a) * moorePenroseInverse a =
        moorePenroseInverse a * a ^ 3 * star (drazinInverse a) * moorePenroseInverse a := by
      simpa only [pow_succ a 2, mul_assoc] using hidem
    have htri := star_drazinInverse_mul_moorePenroseInverse_mul_triple hg hm
    have hmid : a * star (drazinInverse a) * moorePenroseInverse a =
        moorePenroseInverse a * a ^ 3 * moorePenroseInverse a := by
      calc a * star (drazinInverse a) * moorePenroseInverse a
          = a * star (drazinInverse a) * (star (drazinInverse a) * moorePenroseInverse a *
              (a * star a * moorePenroseInverse a)) := by rw [htri]
        _ = a * star (drazinInverse a) * star (drazinInverse a) * moorePenroseInverse a *
              (a * star a * moorePenroseInverse a) := by simp only [mul_assoc]
        _ = moorePenroseInverse a * a ^ 3 * star (drazinInverse a) * moorePenroseInverse a *
              (a * star a * moorePenroseInverse a) :=
            congrArg (· * (a * star a * moorePenroseInverse a)) hmain
        _ = moorePenroseInverse a * a ^ 3 * (star (drazinInverse a) * moorePenroseInverse a *
              (a * star a * moorePenroseInverse a)) := by simp only [mul_assoc]
        _ = moorePenroseInverse a * a ^ 3 * moorePenroseInverse a := by rw [htri]
    have hstep : a * star (drazinInverse a) * moorePenroseInverse a =
        moorePenroseInverse a * a ^ 2 * star (drazinInverse a) * moorePenroseInverse a := by
      calc a * star (drazinInverse a) * moorePenroseInverse a
          = moorePenroseInverse a * a ^ 3 * moorePenroseInverse a := hmid
        _ = moorePenroseInverse a * a *
              (moorePenroseInverse a * a ^ 3 * moorePenroseInverse a) := by
            simp only [← mul_assoc, hmp.2.1]
        _ = moorePenroseInverse a * a *
              (a * star (drazinInverse a) * moorePenroseInverse a) := by rw [← hmid]
        _ = moorePenroseInverse a * a ^ 2 * star (drazinInverse a) * moorePenroseInverse a := by
            rw [sq]; simp only [mul_assoc]
    have ha_ep_eq : a = moorePenroseInverse a * a ^ 2 := by
      calc a = a * moorePenroseInverse a * a := hmp.1.symm
        _ = a * (star (drazinInverse a) * moorePenroseInverse a *
              (a * star a * moorePenroseInverse a)) * a := by rw [htri]
        _ = a * star (drazinInverse a) * moorePenroseInverse a *
              (a * star a * moorePenroseInverse a * a) := by simp only [mul_assoc]
        _ = moorePenroseInverse a * a ^ 2 * star (drazinInverse a) * moorePenroseInverse a *
              (a * star a * moorePenroseInverse a * a) :=
            congrArg (· * (a * star a * moorePenroseInverse a * a)) hstep
        _ = moorePenroseInverse a * a ^ 2 * (star (drazinInverse a) * moorePenroseInverse a *
              (a * star a * moorePenroseInverse a)) * a := by simp only [mul_assoc]
        _ = moorePenroseInverse a * a ^ 2 * moorePenroseInverse a * a := by rw [htri]
        _ = moorePenroseInverse a * a * (a * moorePenroseInverse a * a) := by
            rw [sq]; simp only [mul_assoc]
        _ = moorePenroseInverse a * a ^ 2 := by rw [hmp.1, sq, mul_assoc]
    have hep : IsEPElem a := (isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mpr ha_ep_eq
    have hd_eq : drazinInverse a = moorePenroseInverse a := hep.drazinInverse_eq_moorePenroseInverse
    have ha_prod : a * star (drazinInverse a) * moorePenroseInverse a = a := by
      calc a * star (drazinInverse a) * moorePenroseInverse a
          = moorePenroseInverse a * a ^ 3 * moorePenroseInverse a := hmid
        _ = (moorePenroseInverse a * a ^ 2) * (a * moorePenroseInverse a) := by
            rw [pow_succ]; simp only [mul_assoc]
        _ = a * (a * drazinInverse a) := by rw [← ha_ep_eq, ← hd_eq]
        _ = a * (drazinInverse a * a) := by rw [IsGroupInvertible.mul_drazinInverse_eq hg]
        _ = a := by rw [← mul_assoc, IsGroupInvertible.mul_drazinInverse_mul hg]
    have hstar : star a = moorePenroseInverse a := by
      calc star a = star a * a * moorePenroseInverse a :=
            (star_mul_mul_moorePenroseInverse hm).symm
        _ = star a * (a * drazinInverse a) := by rw [mul_assoc, ← hd_eq]
        _ = star a * (drazinInverse a * a) := by rw [IsGroupInvertible.mul_drazinInverse_eq hg]
        _ = star a * moorePenroseInverse a * a := by rw [hd_eq, mul_assoc]
        _ = star a * moorePenroseInverse a *
              (a * star (drazinInverse a) * moorePenroseInverse a) := by rw [ha_prod]
        _ = moorePenroseInverse a := star_mul_moorePenroseInverse_mul_prod hg hm
    exact isSEPElem_iff.mpr ⟨hg, hm, hstar, hd_eq.symm⟩

/-- Four-way equivalence characterizing strongly EP elements via one-sided idempotency relations
between `a * (a#)* * a†` and `a† * a ^ 2`. -/
theorem theorem_3_3 {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    List.TFAE
      [ IsSEPElem a,
        IsRightMulIdempotent (moorePenroseInverse a * a ^ 2)
          (a * star (drazinInverse a) * moorePenroseInverse a),
        IsLeftMulIdempotent (a * star (drazinInverse a) * moorePenroseInverse a)
          (moorePenroseInverse a * a ^ 2),
        IsRightMulIdempotent (a * star (drazinInverse a) * moorePenroseInverse a)
          (moorePenroseInverse a * a ^ 2) ] := by
  have hmp := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  tfae_have 1 → 2 := fun hsep ↦ by
    rw [(isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep]
    exact isRightMulIdempotent_self (moorePenroseInverse a * a ^ 2)
  tfae_have 1 → 3 := fun hsep ↦ by
    rw [(isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep]
    exact isLeftMulIdempotent_self (moorePenroseInverse a * a ^ 2)
  tfae_have 1 → 4 := fun hsep ↦ by
    rw [(isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep]
    exact isRightMulIdempotent_self (moorePenroseInverse a * a ^ 2)
  tfae_have 2 → 1 := by
    intro hidem
    rw [isRightMulIdempotent_iff, mul_star_drazinInverse_mul_moorePenroseInverse_sq hg hm] at hidem
    have h1 : star (drazinInverse a) * moorePenroseInverse a =
        moorePenroseInverse a * moorePenroseInverse a * a ^ 2 := by
      calc star (drazinInverse a) * moorePenroseInverse a
          = star a * moorePenroseInverse a *
              (a * star (drazinInverse a) * star (drazinInverse a) * moorePenroseInverse a) :=
            (star_mul_moorePenroseInverse_mul_sq_prod hg hm).symm
        _ = star a * moorePenroseInverse a *
              (a * star (drazinInverse a) * moorePenroseInverse a *
                (moorePenroseInverse a * a ^ 2)) :=
            congrArg (star a * moorePenroseInverse a * ·) hidem
        _ = (star a * moorePenroseInverse a *
              (a * star (drazinInverse a) * moorePenroseInverse a)) *
              (moorePenroseInverse a * a ^ 2) := by simp only [mul_assoc]
        _ = moorePenroseInverse a * moorePenroseInverse a * a ^ 2 := by
            rw [star_mul_moorePenroseInverse_mul_prod hg hm, mul_assoc]
    have hsq_eq : moorePenroseInverse a * moorePenroseInverse a * a ^ 2 =
        moorePenroseInverse a * moorePenroseInverse a * (a ^ 2 * (a * moorePenroseInverse a)) := by
      calc moorePenroseInverse a * moorePenroseInverse a * a ^ 2
          = star (drazinInverse a) * moorePenroseInverse a := h1.symm
        _ = star (drazinInverse a) * (moorePenroseInverse a * a * moorePenroseInverse a) := by
            rw [hmp.2.1]
        _ = (star (drazinInverse a) * moorePenroseInverse a) * (a * moorePenroseInverse a) := by
            simp only [mul_assoc]
        _ = (moorePenroseInverse a * moorePenroseInverse a * a ^ 2) *
              (a * moorePenroseInverse a) := by rw [h1]
        _ = moorePenroseInverse a * moorePenroseInverse a *
              (a ^ 2 * (a * moorePenroseInverse a)) := by simp only [mul_assoc]
    have hcancel := moorePenroseInverse_mul_eq_of_sq_mul_eq hg hm hsq_eq
    have hda : drazinInverse a * a = a * moorePenroseInverse a := by
      calc drazinInverse a * a
          = (drazinInverse a * (moorePenroseInverse a * a)) * a := by
            rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]
        _ = drazinInverse a * (moorePenroseInverse a * a ^ 2) := by rw [sq]; simp only [mul_assoc]
        _ = drazinInverse a * (moorePenroseInverse a * (a ^ 2 * (a * moorePenroseInverse a))) :=
            congrArg (drazinInverse a * ·) hcancel
        _ = (drazinInverse a * (moorePenroseInverse a * a)) * a ^ 2 * moorePenroseInverse a := by
            rw [sq]; simp only [mul_assoc]
        _ = (drazinInverse a * a ^ 2) * moorePenroseInverse a := by
            rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]
        _ = a * moorePenroseInverse a := by rw [IsGroupInvertible.drazinInverse_mul_sq hg]
    have hep : IsEPElem a :=
      (isEPElem_iff_isStarProjection_drazinInverse_mul hg hm).mpr
        (hda ▸ (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse
          hm).isOneThreeInverse.isStarProjection_mul)
    have hd_eq : drazinInverse a = moorePenroseInverse a := hep.drazinInverse_eq_moorePenroseInverse
    apply isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq hg hm
    calc star (drazinInverse a) * moorePenroseInverse a
        = moorePenroseInverse a * moorePenroseInverse a * a ^ 2 := h1
      _ = moorePenroseInverse a * (drazinInverse a * a ^ 2) := by rw [← hd_eq, mul_assoc]
      _ = moorePenroseInverse a * a := by rw [IsGroupInvertible.drazinInverse_mul_sq hg]
  tfae_have 3 → 1 := by
    intro hidem
    rw [isLeftMulIdempotent_iff, moorePenroseInverse_mul_sq_sq hm] at hidem
    have hproj3 : (a * moorePenroseInverse a) * (moorePenroseInverse a * a ^ 3) =
        moorePenroseInverse a * a ^ 3 := by
      calc (a * moorePenroseInverse a) * (moorePenroseInverse a * a ^ 3)
          = (a * moorePenroseInverse a) * (a * star (drazinInverse a) * moorePenroseInverse a *
              (moorePenroseInverse a * a ^ 2)) := by rw [hidem]
        _ = (a * moorePenroseInverse a * a) * star (drazinInverse a) *
              moorePenroseInverse a * (moorePenroseInverse a * a ^ 2) := by simp only [mul_assoc]
        _ = a * star (drazinInverse a) * moorePenroseInverse a *
              (moorePenroseInverse a * a ^ 2) := by rw [hmp.1]
        _ = moorePenroseInverse a * a ^ 3 := hidem.symm
    have hproj2 : (a * moorePenroseInverse a) * (moorePenroseInverse a * a ^ 2) =
        moorePenroseInverse a * a ^ 2 := by
      simpa only [mul_assoc, cube_mul_drazinInverse hg] using congrArg (· * drazinInverse a) hproj3
    have hproj1 : (a * moorePenroseInverse a) * (moorePenroseInverse a * a) =
        moorePenroseInverse a * a := by
      simpa only [mul_assoc, IsGroupInvertible.sq_mul_drazinInverse hg] using
        congrArg (· * drazinInverse a) hproj2
    have hep : IsEPElem a := isEPElem_of_proj_mul_eq hg hm hproj1
    have hd_eq : drazinInverse a = moorePenroseInverse a := hep.drazinInverse_eq_moorePenroseInverse
    have hsq_eq : a ^ 2 = a * star (drazinInverse a) := by
      calc a ^ 2 = (drazinInverse a * a ^ 2) * a := by
            rw [IsGroupInvertible.drazinInverse_mul_sq hg, sq]
        _ = moorePenroseInverse a * a ^ 3 := by rw [hd_eq, mul_assoc, ← pow_succ]
        _ = a * star (drazinInverse a) * moorePenroseInverse a *
              (moorePenroseInverse a * a ^ 2) := hidem
        _ = a * star (drazinInverse a) * drazinInverse a * (drazinInverse a * a ^ 2) := by
            rw [← hd_eq]
        _ = a * star (drazinInverse a) * (drazinInverse a * a) := by
            rw [IsGroupInvertible.drazinInverse_mul_sq hg, mul_assoc]
        _ = a * (star (drazinInverse a) * (a * moorePenroseInverse a)) := by
            rw [← IsGroupInvertible.mul_drazinInverse_eq hg, hd_eq, mul_assoc]
        _ = a * star (drazinInverse a) := by
            rw [star_drazinInverse_mul_mul_moorePenroseInverse hg hm]
    have ha_eq : a = star (drazinInverse a) := by
      calc a = drazinInverse a * a ^ 2 := (IsGroupInvertible.drazinInverse_mul_sq hg).symm
        _ = drazinInverse a * (a * star (drazinInverse a)) := by rw [hsq_eq]
        _ = (moorePenroseInverse a * a) * star (drazinInverse a) := by rw [hd_eq, mul_assoc]
        _ = star (drazinInverse a) := moorePenroseInverse_mul_mul_star_drazinInverse hg hm
    have hstar : star a = moorePenroseInverse a := by
      simpa only [star_star, hd_eq] using congrArg star ha_eq
    exact isSEPElem_iff.mpr ⟨hg, hm, hstar, hd_eq.symm⟩
  tfae_have 4 → 1 := by
    intro hidem
    rw [isRightMulIdempotent_iff, moorePenroseInverse_mul_sq_sq hm] at hidem
    have h3 : moorePenroseInverse a * a ^ 3 =
        moorePenroseInverse a * a ^ 3 * star (drazinInverse a) * moorePenroseInverse a := by
      simpa only [pow_succ a 2, mul_assoc] using hidem
    have hda3 : drazinInverse a * (moorePenroseInverse a * a ^ 3) = a := by
      calc drazinInverse a * (moorePenroseInverse a * a ^ 3)
          = (drazinInverse a * (moorePenroseInverse a * a)) * a ^ 2 := by
            rw [pow_succ']; simp only [mul_assoc]
        _ = drazinInverse a * a ^ 2 := by rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]
        _ = a := IsGroupInvertible.drazinInverse_mul_sq hg
    have ha_eq : a = a * star (drazinInverse a) * moorePenroseInverse a := by
      calc a = drazinInverse a * (moorePenroseInverse a * a ^ 3) := hda3.symm
        _ = drazinInverse a * (moorePenroseInverse a * a ^ 3 *
              star (drazinInverse a) * moorePenroseInverse a) :=
            congrArg (drazinInverse a * ·) h3
        _ = (drazinInverse a * (moorePenroseInverse a * a ^ 3)) *
              star (drazinInverse a) * moorePenroseInverse a := by simp only [mul_assoc]
        _ = a * star (drazinInverse a) * moorePenroseInverse a := by rw [hda3]
    apply isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq hg hm
    calc star (drazinInverse a) * moorePenroseInverse a
        = ((moorePenroseInverse a * a) * star (drazinInverse a)) * moorePenroseInverse a := by
          rw [moorePenroseInverse_mul_mul_star_drazinInverse hg hm]
      _ = moorePenroseInverse a * (a * star (drazinInverse a) * moorePenroseInverse a) := by
          simp only [mul_assoc]
      _ = moorePenroseInverse a * a := by rw [← ha_eq]
  tfae_finish

/-- Five-way equivalence characterizing strongly EP elements via one-sided idempotency of the
difference elements `a * (a#)* * a† - a† * a ^ 2` and `a† * a ^ 2 - a * (a#)* * a†`. -/
theorem theorem_3_4 {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    List.TFAE
      [ IsSEPElem a,
        IsRightMulIdempotent (-(moorePenroseInverse a * a ^ 2))
          (a * star (drazinInverse a) * moorePenroseInverse a - moorePenroseInverse a * a ^ 2),
        IsLeftMulIdempotent (-(moorePenroseInverse a * a ^ 2))
          (a * star (drazinInverse a) * moorePenroseInverse a - moorePenroseInverse a * a ^ 2),
        IsRightMulIdempotent (-(a * star (drazinInverse a) * moorePenroseInverse a))
          (moorePenroseInverse a * a ^ 2 - a * star (drazinInverse a) * moorePenroseInverse a),
        IsLeftMulIdempotent (-(a * star (drazinInverse a) * moorePenroseInverse a))
          (moorePenroseInverse a * a ^ 2 - a * star (drazinInverse a) * moorePenroseInverse a)
      ] := by
  have ht3 := theorem_3_3 hg hm
  have h3_12 : IsSEPElem a ↔
      IsRightMulIdempotent (moorePenroseInverse a * a ^ 2)
        (a * star (drazinInverse a) * moorePenroseInverse a) := ht3.out 1 2
  have h3_13 : IsSEPElem a ↔
      IsLeftMulIdempotent (a * star (drazinInverse a) * moorePenroseInverse a)
        (moorePenroseInverse a * a ^ 2) := ht3.out 1 3
  have h3_14 : IsSEPElem a ↔
      IsRightMulIdempotent (a * star (drazinInverse a) * moorePenroseInverse a)
        (moorePenroseInverse a * a ^ 2) := ht3.out 1 4
  tfae_have 1 ↔ 2 := by
    rw [theorem_3_2 hg hm, lemma_3_1, ← isRightMulIdempotent_neg_iff, neg_sub]
  tfae_have 1 ↔ 3 := by
    rw [h3_12, isRightMulIdempotent_iff_isLeftMulIdempotent_sub,
      ← isLeftMulIdempotent_neg_iff, neg_sub]
  tfae_have 1 ↔ 4 := by
    rw [h3_13, lemma_3_1, ← isRightMulIdempotent_neg_iff, neg_sub]
  tfae_have 1 ↔ 5 := by
    rw [h3_14, isRightMulIdempotent_iff_isLeftMulIdempotent_sub,
      ← isLeftMulIdempotent_neg_iff, neg_sub]
  tfae_finish

/-- A group- and Moore–Penrose-invertible element `a` is strongly EP if and only if
`a * (a#)* * a†` is a right `a`-idempotent. -/
theorem theorem_3_5 {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsRightMulIdempotent a (a * star (drazinInverse a) * moorePenroseInverse a) := by
  constructor
  · intro hsep
    have heq := (isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep
    have ha_eq := (isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mp hsep.isEPElem
    rw [heq, ← ha_eq]
    exact isRightMulIdempotent_self a
  · intro hidem
    rw [isRightMulIdempotent_iff, mul_star_drazinInverse_mul_moorePenroseInverse_sq hg hm] at hidem
    apply isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq hg hm
    calc star (drazinInverse a) * moorePenroseInverse a
        = star a * moorePenroseInverse a *
            (a * star (drazinInverse a) * star (drazinInverse a) * moorePenroseInverse a) :=
          (star_mul_moorePenroseInverse_mul_sq_prod hg hm).symm
      _ = star a * moorePenroseInverse a *
            (a * star (drazinInverse a) * moorePenroseInverse a * a) :=
          congrArg (star a * moorePenroseInverse a * ·) hidem
      _ = (star a * moorePenroseInverse a *
            (a * star (drazinInverse a) * moorePenroseInverse a)) * a := by simp only [mul_assoc]
      _ = moorePenroseInverse a * a := by rw [star_mul_moorePenroseInverse_mul_prod hg hm]

/-- A group- and Moore–Penrose-invertible element `a` is strongly EP if and only if
`a† * a ^ 2` is a left `(a†)*`-idempotent. -/
theorem theorem_3_6 {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsLeftMulIdempotent (star (moorePenroseInverse a)) (moorePenroseInverse a * a ^ 2) := by
  have hmp := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  constructor
  · intro hsep
    have ha_eq := (isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mp hsep.isEPElem
    have hst : star (moorePenroseInverse a) = a := by
      simpa only [star_star] using congrArg star hsep.star_eq_moorePenroseInverse.symm
    rw [← ha_eq, hst]
    exact isLeftMulIdempotent_self a
  · intro hidem
    rw [isLeftMulIdempotent_iff, moorePenroseInverse_mul_sq_sq hm] at hidem
    have h1 : moorePenroseInverse a * a ^ 2 = star (moorePenroseInverse a) := by
      calc moorePenroseInverse a * a ^ 2
          = moorePenroseInverse a * a ^ 3 * drazinInverse a := by
            rw [mul_assoc, cube_mul_drazinInverse hg]
        _ = star (moorePenroseInverse a) * (moorePenroseInverse a * a ^ 2) * drazinInverse a :=
            congrArg (· * drazinInverse a) hidem
        _ = star (moorePenroseInverse a) * moorePenroseInverse a *
              (a ^ 2 * drazinInverse a) := by simp only [mul_assoc]
        _ = star (moorePenroseInverse a) * moorePenroseInverse a * a := by
            rw [IsGroupInvertible.sq_mul_drazinInverse hg]
        _ = star (moorePenroseInverse a) :=
            star_moorePenroseInverse_mul_moorePenroseInverse_mul hm
    refine (isSEPElem_iff_moorePenroseInverse_eq_star_mul_moorePenroseInverse_mul hg hm).mpr ?_
    have hst := congrArg star h1.symm
    rw [star_star, sq, ← mul_assoc, star_mul, hmp.2.2.2, ← mul_assoc] at hst
    exact hst

end MainTheorems

end Papers.arxiv_2309_13642
