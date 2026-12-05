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

/-!
# Power Characterizations and Left Equivalence for SEP Elements (`arXiv:2309.13642`)

Formalizes Sections 4 and 5 of Hua Yao and Junchao Wei, *"One sided $a$-idempotent, one sided
$a$-equivalent and $SEP$ elements in a ring with involution"* (`arXiv:2309.13642`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2309_13642.theorem_4_1`, `theorem_4_2`, and `theorem_4_3`: characterizations of
  `IsSEPElem a` via second and third powers of `a * (a#)* * a†`, `a† * a ^ 2`, and
  `a * a* * a† * a† * a ^ 2`.
* `Papers.arxiv_2309_13642.theorem_5_1`, `theorem_5_2`, `theorem_5_3`, and `theorem_5_4`:
  characterizations of `IsSEPElem a` via left `x`-equivalence of `a * (a#)* * a†` and `a† * a ^ 2`
  for `x = a`, `x ∈ ρ_a`, `x = a† * a ^ 2`, and `x = a† * a * a#`.
* `Papers.arxiv_2309_13642.sep_witness_satisfies_paper_conditions` and
  `non_sep_witness_refutes_paper_conditions`: concrete `[Nontrivial]` positive and negative matrix
  witnesses on `Matrix (Fin 2) (Fin 2) ℚ`.

## Source correspondence

* `\label{theorem4.1}` (`main.tex` line 496): `theorem_4_1`.
* `\label{theorem4.2}` (`main.tex` line 516): `theorem_4_2`.
* `\label{theorem4.3}` (`main.tex` line 541): `theorem_4_3`.
* `\label{theorem5.1}` (`main.tex` line 589): `theorem_5_1`.
* `\label{theorem5.2}` (`main.tex` line 602): `theorem_5_2`.
* `\label{theorem5.3}` (`main.tex` line 640): `theorem_5_3`.
* `\label{theorem5.4}` (`main.tex` line 656): `theorem_5_4`.

## Formalization Notes

* None in Sections 4 and 5.
-/

@[expose] public section

namespace Papers.arxiv_2309_13642

open StarRing

section Helpers

variable {R : Type*} [Ring R] [StarRing R]

private lemma moorePenroseInverse_mul_mul_star {a : R} (hm : IsMoorePenroseInvertible a) :
    moorePenroseInverse a * a * star a = star a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have hst := congrArg star hmp.1
  rw [mul_assoc, star_mul, hmp.2.2.2] at hst
  simpa only [mul_assoc] using hst

private lemma star_mul_mul_moorePenroseInverse {a : R} (hm : IsMoorePenroseInvertible a) :
    star a * a * moorePenroseInverse a = star a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have hst := congrArg star hmp.1
  rw [star_mul, hmp.2.2.1] at hst
  simpa only [mul_assoc] using hst

private lemma star_drazinInverse_mul_mul_moorePenroseInverse {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    star (drazinInverse a) * (a * moorePenroseInverse a) = star (drazinInverse a) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have hst := congrArg star (mul_moorePenroseInverse_mul_drazinInverse hg hm)
  rw [star_mul, hmp.2.2.1] at hst
  exact hst

private lemma star_mul_drazinInverse_mul_mul_moorePenroseInverse {a : R}
    (hm : IsMoorePenroseInvertible a) :
    star (a * drazinInverse a) * (a * moorePenroseInverse a) = star (a * drazinInverse a) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have h1 : (a * moorePenroseInverse a) * (a * drazinInverse a) = a * drazinInverse a := by
    rw [← mul_assoc, hmp.1]
  have hst := congrArg star h1
  rw [star_mul, hmp.2.2.1] at hst
  exact hst

private lemma moorePenroseInverse_mul_sq_pow {a : R}
    (hm : IsMoorePenroseInvertible a) (k : ℕ) :
    (moorePenroseInverse a * a ^ 2) ^ (k + 1) = moorePenroseInverse a * a ^ (k + 2) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  set m := moorePenroseInverse a
  induction k with
  | zero => exact pow_one _
  | succ k ih =>
    calc (m * a ^ 2) ^ (k + 2)
        = m * a ^ (k + 2) * (m * a ^ 2) := by rw [pow_succ, ih]
      _ = m * a ^ (k + 1) * (a * m * a) * a := by rw [pow_succ a (k + 1), sq]; simp only [mul_assoc]
      _ = m * (a ^ (k + 1) * a * a) := by rw [hmp.1]; simp only [mul_assoc]
      _ = m * a ^ (k + 3) := by rw [← pow_succ a (k + 1), ← pow_succ a (k + 2)]

private lemma mul_star_drazinInverse_mul_moorePenroseInverse_pow {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) (k : ℕ) :
    (a * star (drazinInverse a) * moorePenroseInverse a) ^ (k + 1) =
      a * star (drazinInverse a) ^ (k + 1) * moorePenroseInverse a := by
  set d := drazinInverse a
  set m := moorePenroseInverse a
  have hmas : m * a * star d = star d := moorePenroseInverse_mul_mul_star_drazinInverse hg hm
  induction k with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ k ih =>
    calc (a * star d * m) ^ (k + 2)
        = (a * star d ^ (k + 1) * m) * (a * star d * m) := by rw [pow_succ, ih]
      _ = a * star d ^ (k + 1) * (m * a * star d) * m := by simp only [mul_assoc]
      _ = a * (star d ^ (k + 1) * star d) * m := by rw [hmas]; simp only [mul_assoc]
      _ = a * star d ^ (k + 2) * m := by rw [← pow_succ]

private lemma isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a)
    (h : star (drazinInverse a) * moorePenroseInverse a = moorePenroseInverse a * a) :
    IsSEPElem a := by
  refine (isSEPElem_iff_moorePenroseInverse_eq_star_mul_moorePenroseInverse_mul hg hm).mpr ?_
  calc moorePenroseInverse a
      = star (a * drazinInverse a) * moorePenroseInverse a :=
        (star_mul_drazinInverse_mul_moorePenroseInverse hg hm).symm
    _ = star (drazinInverse a * a) * moorePenroseInverse a := by
        rw [IsGroupInvertible.mul_drazinInverse_eq hg]
    _ = star a * (star (drazinInverse a) * moorePenroseInverse a) := by rw [star_mul, mul_assoc]
    _ = star a * moorePenroseInverse a * a := by rw [h, ← mul_assoc]

private lemma isSEPElem_of_mul_star_drazinInverse_mul_moorePenroseInverse_eq_self {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a)
    (h : a * star (drazinInverse a) * moorePenroseInverse a = a) :
    IsSEPElem a := by
  refine isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq hg hm ?_
  calc star (drazinInverse a) * moorePenroseInverse a
      = (moorePenroseInverse a * a * star (drazinInverse a)) * moorePenroseInverse a := by
        rw [moorePenroseInverse_mul_mul_star_drazinInverse hg hm]
    _ = moorePenroseInverse a * (a * star (drazinInverse a) * moorePenroseInverse a) := by
        simp only [mul_assoc]
    _ = moorePenroseInverse a * a := by rw [h]

private lemma isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq_sq_mul {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a)
    (h : star (drazinInverse a) * moorePenroseInverse a =
      moorePenroseInverse a * moorePenroseInverse a * a ^ 2) :
    IsSEPElem a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  set d := drazinInverse a
  set m := moorePenroseInverse a
  have hmp_eq : m = star a * m * m * a ^ 2 := by
    calc m = star (a * d) * m := (star_mul_drazinInverse_mul_moorePenroseInverse hg hm).symm
      _ = star (d * a) * m := by rw [IsGroupInvertible.mul_drazinInverse_eq hg]
      _ = star a * (star d * m) := by rw [star_mul, mul_assoc]
      _ = star a * m * m * a ^ 2 := by rw [h]; simp only [mul_assoc]
  have hda : m = m * m * a := by
    calc m = star a * m * m * a ^ 2 := hmp_eq
      _ = star a * m * m * (a * (a * m * a)) := by rw [hmp.1, sq]
      _ = (star a * m * m * a ^ 2) * m * a := by rw [sq]; simp only [mul_assoc]
      _ = m * m * a := by rw [← hmp_eq]
  have hcomm : a * m = (m * a) * (a * m) := by
    have h1 : a * m = (a * m) * (m * a) := by
      calc a * m = a * (m * m * a) := congrArg (a * ·) hda
        _ = (a * m) * (m * a) := by simp only [mul_assoc]
    have hst := congrArg star h1
    rw [star_mul (a * m) (m * a), hmp.2.2.1, hmp.2.2.2] at hst
    exact hst
  have hep : IsEPElem a := by
    refine (isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mpr ?_
    calc a = (a * m) * a := hmp.1.symm
      _ = ((m * a) * (a * m)) * a := congrArg (· * a) hcomm
      _ = (m * a) * (a * m * a) := by simp only [mul_assoc]
      _ = m * a ^ 2 := by rw [hmp.1, sq, mul_assoc]
  have hsq_eq : m * a ^ 2 = a :=
    ((isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mp hep).symm
  refine isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq hg hm ?_
  calc star d * m = m * (m * a ^ 2) := by rw [h, mul_assoc]
    _ = m * a := by rw [hsq_eq]

end Helpers

section PowerCharacterizations

variable {R : Type*} [Ring R] [StarRing R]

/-- For `a ∈ R# ∩ R†`, `a` is an SEP element if and only if the second and third powers of
`a * (a#)* * a†` agree with those of `a† * a ^ 2`. -/
theorem theorem_4_1 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      (a * star (drazinInverse a) * moorePenroseInverse a) ^ 2 =
          (moorePenroseInverse a * a ^ 2) ^ 2 ∧
        (a * star (drazinInverse a) * moorePenroseInverse a) ^ 3 =
          (moorePenroseInverse a * a ^ 2) ^ 3 := by
  set d := drazinInverse a
  set m := moorePenroseInverse a
  have hdm : d * (m * a) = d := drazinInverse_mul_moorePenroseInverse_mul hg hm
  have hdsq : d * a ^ 2 = a := IsGroupInvertible.drazinInverse_mul_sq hg
  refine ⟨fun hsep ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
  · have heq := (isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep
    exact ⟨congrArg (· ^ 2) heq, congrArg (· ^ 3) heq⟩
  · have hp2 : (m * a ^ 2) ^ 2 = m * a ^ 3 := moorePenroseInverse_mul_sq_pow hm 1
    have hp3 : (m * a ^ 2) ^ 3 = m * a ^ 4 := moorePenroseInverse_mul_sq_pow hm 2
    have h4 : m * a ^ 4 = m * a ^ 4 * star d * m := by
      calc m * a ^ 4 = (a * star d * m) ^ 3 := hp3.symm.trans h3.symm
        _ = (m * a ^ 3) * (a * star d * m) := by rw [pow_succ _ 2, h2, hp2]
        _ = m * (a ^ 3 * a) * star d * m := by simp only [mul_assoc]
        _ = m * a ^ 4 * star d * m := by rw [← pow_succ a 3]
    have hda4 : d * d * (m * a ^ 4) = a := by
      calc d * d * (m * a ^ 4) = d * (d * (m * a)) * a ^ 3 := by
            rw [pow_succ' a 3]; simp only [mul_assoc]
        _ = d * ((d * a ^ 2) * a) := by rw [hdm, pow_succ a 2]; simp only [mul_assoc]
        _ = a := by rw [hdsq, ← sq, hdsq]
    have ha : a * star d * m = a := by
      calc a * star d * m = (d * d * (m * a ^ 4)) * star d * m := by rw [hda4]
        _ = d * d * (m * a ^ 4 * star d * m) := by simp only [mul_assoc]
        _ = d * d * (m * a ^ 4) := by rw [← h4]
        _ = a := hda4
    exact isSEPElem_of_mul_star_drazinInverse_mul_moorePenroseInverse_eq_self hg hm ha

/-- For `a ∈ R# ∩ R†`, `a` is an SEP element if and only if the second and third powers of
`a * a* * a† * a† * a ^ 2` are star projections. -/
theorem theorem_4_2 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsStarProjection ((a * star a * moorePenroseInverse a * moorePenroseInverse a * a ^ 2) ^ 2) ∧
        IsStarProjection
          ((a * star a * moorePenroseInverse a * moorePenroseInverse a * a ^ 2) ^ 3) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  set d := drazinInverse a
  set m := moorePenroseInverse a
  set u := a * star a * m * m * a ^ 2
  have hdm : d * (m * a) = d := drazinInverse_mul_moorePenroseInverse_mul hg hm
  have hdsq : d * a ^ 2 = a := IsGroupInvertible.drazinInverse_mul_sq hg
  have hcomm_d : a * d = d * a := IsGroupInvertible.mul_drazinInverse_eq hg
  have hst_m : star (a * d) * m = m := star_mul_drazinInverse_mul_moorePenroseInverse hg hm
  have hst_am : star (a * d) * (a * m) = star (a * d) :=
    star_mul_drazinInverse_mul_mul_moorePenroseInverse hm
  refine ⟨fun hsep ↦ ?_, fun ⟨hp2, hp3⟩ ↦ ?_⟩
  · have hu : u = a * m := by
      have hsa : star a = d := hsep.star_eq_drazinInverse
      have hmd : m = d := hsep.2.2.2
      have hdmd : d * a * d = d := IsGroupInvertible.drazinInverse_mul_drazinInverse hg
      calc u = a * d * d * (d * a ^ 2) := by simp only [u, hsa, hmd, mul_assoc]
        _ = a * d * (d * a) := by rw [hdsq]; simp only [mul_assoc]
        _ = a * d * (a * d) := by rw [hcomm_d]
        _ = a * (d * a * d) := by simp only [mul_assoc]
        _ = a * m := by rw [hdmd, ← hmd]
    have hproj : IsStarProjection (a * m) := hmp.isOneThreeInverse.isStarProjection_mul
    have hu2 : u ^ 2 = a * m := by rw [hu, sq, hproj.isIdempotentElem.eq]
    have hu3 : u ^ 3 = a * m := by rw [pow_succ, hu2, hu, hproj.isIdempotentElem.eq]
    exact ⟨hu2 ▸ hproj, hu3 ▸ hproj⟩
  · have hstar_u_mul : star u * (a * m) = star u := by
      have hst : star u = star (a ^ 2) * star m * star m * a * star a := by
        simp only [u, star_mul, star_star, mul_assoc]
      calc star u * (a * m)
          = star (a ^ 2) * star m * star m * a * (star a * a * m) := by
            rw [hst]; simp only [mul_assoc]
        _ = star (a ^ 2) * star m * star m * a * star a := by
            rw [star_mul_mul_moorePenroseInverse hm]
        _ = star u := hst.symm
    have hu2_mul : u ^ 2 = u ^ 2 * (a * m) := by
      calc u ^ 2 = star (u ^ 2) := hp2.isSelfAdjoint.star_eq.symm
        _ = star u * star u := by rw [star_pow, sq]
        _ = star u * (star u * (a * m)) := congrArg (star u * ·) hstar_u_mul.symm
        _ = star (u ^ 2) * (a * m) := by rw [← mul_assoc, ← sq, ← star_pow]
        _ = u ^ 2 * (a * m) := by rw [hp2.isSelfAdjoint.star_eq]
    have hdu : star d * m * u = m * m * a ^ 2 := by
      calc star d * m * u = star d * (m * a * star a) * m * m * a ^ 2 := by
            simp only [u, mul_assoc]
        _ = (star d * star a) * m * m * a ^ 2 := by rw [moorePenroseInverse_mul_mul_star hm]
        _ = (star (a * d) * m) * m * a ^ 2 := by rw [← star_mul]
        _ = m * m * a ^ 2 := by rw [hst_m]
    set L := star d * m * d * star (a * d) * a * star d * m
    have hLu2 : L * u ^ 2 = m * m * a ^ 2 := by
      have hstep_d : d * (m * a ^ 2) * u = u := by
        have h1 : d * (m * a ^ 2) = d * a := by rw [sq, ← mul_assoc m, ← mul_assoc, hdm]
        calc d * (m * a ^ 2) * u = d * (a * a) * star a * m * m * a ^ 2 := by
              rw [h1]; simp only [u, mul_assoc]
          _ = (d * a ^ 2) * star a * m * m * a ^ 2 := by rw [← sq]
          _ = u := by rw [hdsq]
      calc L * u ^ 2 = star d * m * d * star (a * d) * a * (star d * m * u) * u := by
            rw [sq]; simp only [L, mul_assoc]
        _ = star d * m * d * (star (a * d) * (a * m)) * m * a ^ 2 * u := by
            rw [hdu]; simp only [mul_assoc]
        _ = star d * m * d * (star (a * d) * m) * a ^ 2 * u := by rw [hst_am]; simp only [mul_assoc]
        _ = star d * m * (d * (m * a ^ 2) * u) := by rw [hst_m]; simp only [mul_assoc]
        _ = m * m * a ^ 2 := by rw [hstep_d, hdu]
    have hsq_eq : m * m * a ^ 2 = m * m * (a ^ 3 * m) := by
      calc m * m * a ^ 2 = (L * u ^ 2) * (a * m) := by rw [← hLu2, mul_assoc L, ← hu2_mul]
        _ = m * m * (a ^ 2 * a) * m := by rw [hLu2]; simp only [mul_assoc]
        _ = m * m * (a ^ 3 * m) := by rw [← pow_succ a 2]; simp only [mul_assoc]
    have hcancel : m * a ^ 2 = m * (a ^ 3 * m) :=
      moorePenroseInverse_mul_eq_of_sq_mul_eq hg hm hsq_eq
    have had_eq : a * d = a * m := by
      calc a * d = (d * (m * a)) * a := by rw [hcomm_d, hdm]
        _ = d * (m * (a ^ 3 * m)) := by rw [← hcancel, sq]; simp only [mul_assoc]
        _ = (d * (m * a)) * a ^ 2 * m := by rw [pow_succ' a 2]; simp only [mul_assoc]
        _ = a * m := by rw [hdm, hdsq]
    have hep : IsEPElem a := by
      refine (isEPElem_iff_isStarProjection_drazinInverse_mul hg hm).mpr ?_
      rw [← IsGroupInvertible.mul_drazinInverse_eq hg, had_eq]
      exact hmp.isOneThreeInverse.isStarProjection_mul
    have hdm_ep : d = m := hep.drazinInverse_eq_moorePenroseInverse
    have hu_aa : u = a * star a := by
      have hm_sq : m * a ^ 2 = a :=
        ((isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mp hep).symm
      have hm_comm : m * a = a * m := by rw [← hdm_ep, hcomm_d]
      calc u = a * star a * m * (m * a ^ 2) := by simp only [u, mul_assoc]
        _ = a * star a * (m * a) := by rw [hm_sq, mul_assoc]
        _ = a * (star a * a * m) := by rw [hm_comm]; simp only [mul_assoc]
        _ = a * star a := by rw [star_mul_mul_moorePenroseInverse hm]
    rw [hu_aa] at hp2 hp3
    have hp4 : (a * star a) ^ 4 = (a * star a) ^ 2 := by
      simpa only [← pow_add] using hp2.isIdempotentElem.eq
    have hp6 : (a * star a) ^ 6 = (a * star a) ^ 3 := by
      simpa only [← pow_add] using hp3.isIdempotentElem.eq
    have h23 : (a * star a) ^ 2 = (a * star a) ^ 3 := by
      calc (a * star a) ^ 2 = (a * star a) ^ 4 := hp4.symm
        _ = (a * star a) ^ 2 * (a * star a) ^ 2 := pow_add _ 2 2
        _ = (a * star a) ^ 4 * (a * star a) ^ 2 := by rw [hp4]
        _ = (a * star a) ^ 6 := (pow_add _ 4 2).symm
        _ = (a * star a) ^ 3 := hp6
    have hstep : (star m * m) * (a * star a) = a * m := by
      calc (star m * m) * (a * star a) = star m * (m * a * star a) := by simp only [mul_assoc]
        _ = star m * star a := by rw [moorePenroseInverse_mul_mul_star hm]
        _ = a * m := by rw [← star_mul, hmp.2.2.1]
    have hstep2 : (star m * m) ^ 2 * (a * star a) ^ 2 = a * m := by
      calc (star m * m) ^ 2 * (a * star a) ^ 2
          = (star m * m) * ((star m * m) * (a * star a)) * (a * star a) := by
            rw [sq, sq]; simp only [mul_assoc]
        _ = (star m * m) * ((a * m * a) * star a) := by rw [hstep]; simp only [mul_assoc]
        _ = a * m := by rw [hmp.1, hstep]
    have haa_eq : a * m = a * star a := by
      calc a * m = (star m * m) ^ 2 * (a * star a) ^ 3 := by rw [← h23, hstep2]
        _ = ((star m * m) ^ 2 * (a * star a) ^ 2) * (a * star a) := by rw [pow_succ _ 2, mul_assoc]
        _ = (a * m * a) * star a := by rw [hstep2]; simp only [mul_assoc]
        _ = a * star a := by rw [hmp.1]
    have hpi : TauCeti.IsPartialIsometry a :=
      (IsMoorePenroseInvertible.isPartialIsometry_iff_isStarProjection_mul_star hm).mpr
        (haa_eq ▸ hmp.isOneThreeInverse.isStarProjection_mul)
    exact isSEPElem_iff_isEPElem_and_isPartialIsometry.mpr ⟨hep, hpi⟩

/-- For `a ∈ R# ∩ R†`, `a` is an SEP element if and only if `(a * (a#)* * a†) ^ k` is a left
`(a† * a ^ 2) ^ k`-idempotent for `k = 2, 3`. -/
theorem theorem_4_3 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsLeftMulIdempotent ((moorePenroseInverse a * a ^ 2) ^ 2)
          ((a * star (drazinInverse a) * moorePenroseInverse a) ^ 2) ∧
        IsLeftMulIdempotent ((moorePenroseInverse a * a ^ 2) ^ 3)
          ((a * star (drazinInverse a) * moorePenroseInverse a) ^ 3) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  set d := drazinInverse a
  set m := moorePenroseInverse a
  have hcomm_d : a * d = d * a := IsGroupInvertible.mul_drazinInverse_eq hg
  have hmas : m * a * star d = star d := moorePenroseInverse_mul_mul_star_drazinInverse hg hm
  refine ⟨fun hsep ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
  · have heq : a * star d * m = m * a ^ 2 :=
      (isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep
    simp only [isLeftMulIdempotent_iff, heq, sq, and_self]
  · rw [isLeftMulIdempotent_iff] at h2 h3
    have heq4_1 : a * star d ^ 4 * m = m * a ^ 4 * star d ^ 2 * m := by
      calc a * star d ^ 4 * m = ((a * star d * m) ^ 2) ^ 2 := by
            rw [← pow_mul, mul_star_drazinInverse_mul_moorePenroseInverse_pow hg hm 3]
        _ = (m * a ^ 3) * (a * star d ^ 2 * m) := by
            rw [h2, moorePenroseInverse_mul_sq_pow hm 1,
              mul_star_drazinInverse_mul_moorePenroseInverse_pow hg hm 1]
        _ = m * (a ^ 3 * a) * star d ^ 2 * m := by simp only [mul_assoc]
        _ = m * a ^ 4 * star d ^ 2 * m := by rw [← pow_succ a 3]
    have heq4_2 : a * star d ^ 6 * m = m * a ^ 5 * star d ^ 3 * m := by
      calc a * star d ^ 6 * m = ((a * star d * m) ^ 3) ^ 2 := by
            rw [← pow_mul, mul_star_drazinInverse_mul_moorePenroseInverse_pow hg hm 5]
        _ = (m * a ^ 4) * (a * star d ^ 3 * m) := by
            rw [h3, moorePenroseInverse_mul_sq_pow hm 2,
              mul_star_drazinInverse_mul_moorePenroseInverse_pow hg hm 2]
        _ = m * (a ^ 4 * a) * star d ^ 3 * m := by simp only [mul_assoc]
        _ = m * a ^ 5 * star d ^ 3 * m := by rw [← pow_succ a 4]
    have heq4_3 : a * star d ^ 4 * m = m * a ^ 2 * star d ^ 4 * m := by
      calc a * star d ^ 4 * m = (m * a * m) * a ^ 4 * star d ^ 2 * m := by rw [hmp.2.1, heq4_1]
        _ = (m * a) * (m * a ^ 4 * star d ^ 2 * m) := by simp only [mul_assoc]
        _ = (m * a) * (a * star d ^ 4 * m) := by rw [← heq4_1]
        _ = m * a ^ 2 * star d ^ 4 * m := by rw [sq]; simp only [mul_assoc]
    have hkill : star d ^ 4 * m * (a * star a ^ 4 * m) = m := by
      have hpow4 : star a ^ 4 = star a * star a ^ 3 := pow_succ' (star a) 3
      calc star d ^ 4 * m * (a * star a ^ 4 * m)
          = star d ^ 4 * (m * a * star a) * star a ^ 3 * m := by rw [hpow4]; simp only [mul_assoc]
        _ = star d ^ 4 * (star a * star a ^ 3) * m := by
            rw [moorePenroseInverse_mul_mul_star hm]; simp only [mul_assoc]
        _ = (star d ^ 4 * star a ^ 4) * m := by rw [← hpow4, mul_assoc]
        _ = star (a * d) * m := by
            rw [IsGroupInvertible.star_drazinInverse_pow_mul_star_pow hg (by omega)]
        _ = m := star_mul_drazinInverse_mul_moorePenroseInverse hg hm
    have heq4_4 : a * m = m * a ^ 2 * m := by
      calc a * m = a * (star d ^ 4 * m * (a * star a ^ 4 * m)) := by rw [hkill]
        _ = (a * star d ^ 4 * m) * (a * star a ^ 4 * m) := by simp only [mul_assoc]
        _ = m * a ^ 2 * (star d ^ 4 * m * (a * star a ^ 4 * m)) := by
            rw [heq4_3]; simp only [mul_assoc]
        _ = m * a ^ 2 * m := by rw [hkill]
    have hep : IsEPElem a := by
      refine (isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mpr ?_
      calc a = (m * a ^ 2 * m) * a := by rw [← heq4_4, hmp.1]
        _ = m * a * (a * m * a) := by rw [sq]; simp only [mul_assoc]
        _ = m * a ^ 2 := by rw [hmp.1, sq, mul_assoc]
    have hdm_ep : d = m := hep.drazinInverse_eq_moorePenroseInverse
    have hm_sq : m * a ^ 2 = a :=
      ((isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mp hep).symm
    have hm_comm : m * a = a * m := by rw [← hdm_ep, hcomm_d]
    have hleft_sd : ∀ k : ℕ, (m * a) * star d ^ (k + 1) = star d ^ (k + 1) := fun k ↦ by
      rw [pow_succ', ← mul_assoc, hmas]
    have hright_sd : ∀ k : ℕ, star d ^ (k + 1) * (m * a) = star d ^ (k + 1) := fun k ↦ by
      rw [pow_succ, mul_assoc, hm_comm, star_drazinInverse_mul_mul_moorePenroseInverse hg hm]
    have heq4_5 : a * star d ^ 4 * m = a ^ 3 * star d ^ 2 * m := by
      calc a * star d ^ 4 * m = (m * a ^ 2) * a ^ 2 * star d ^ 2 * m := by
            rw [heq4_1, pow_add a 2 2]; simp only [mul_assoc]
        _ = a ^ 3 * star d ^ 2 * m := by rw [hm_sq, ← pow_succ' a 2]
    have heq4_6 : a * star d ^ 6 * m = a ^ 4 * star d ^ 3 * m := by
      calc a * star d ^ 6 * m = (m * a ^ 2) * a ^ 3 * star d ^ 3 * m := by
            rw [heq4_2, pow_add a 2 3]; simp only [mul_assoc]
        _ = a ^ 4 * star d ^ 3 * m := by rw [hm_sq, ← pow_succ' a 3]
    have h4 : star d ^ 4 = a ^ 2 * star d ^ 2 := by
      calc star d ^ 4 = (m * a) * star d ^ 4 * (m * a) := by rw [hleft_sd 3, hright_sd 3]
        _ = m * (a * star d ^ 4 * m) * a := by simp only [mul_assoc]
        _ = (m * a ^ 2) * a * (star d ^ 2 * (m * a)) := by
            rw [heq4_5, pow_succ a 2]; simp only [mul_assoc]
        _ = a ^ 2 * star d ^ 2 := by rw [hm_sq, hright_sd 1, ← sq]
    have h6 : star d ^ 6 = a ^ 3 * star d ^ 3 := by
      calc star d ^ 6 = (m * a) * star d ^ 6 * (m * a) := by rw [hleft_sd 5, hright_sd 5]
        _ = m * (a * star d ^ 6 * m) * a := by simp only [mul_assoc]
        _ = (m * a ^ 2) * a ^ 2 * (star d ^ 3 * (m * a)) := by
            rw [heq4_6, pow_add a 2 2]; simp only [mul_assoc]
        _ = a ^ 3 * star d ^ 3 := by rw [hm_sq, hright_sd 2, ← pow_succ' a 2]
    have h24 : a ^ 2 * star d ^ 4 = a ^ 3 * star d ^ 3 := by
      calc a ^ 2 * star d ^ 4 = (a ^ 2 * star d ^ 2) * star d ^ 2 := by
            rw [pow_add (star d) 2 2, mul_assoc]
        _ = star d ^ 6 := by rw [← h4, ← pow_add]
        _ = a ^ 3 * star d ^ 3 := h6
    have hsd_star : star d * star (a * d) = star d := by
      rw [← star_mul, hcomm_d, IsGroupInvertible.drazinInverse_mul_drazinInverse hg]
    have hstar_ad : star (a * d) = m * a := by rw [hcomm_d, hdm_ep, hmp.2.2.2]
    have hsd_eq_a : star d = a := by
      calc star d = (m * a) * star d * star (a * d) := by rw [hmas, hsd_star]
        _ = (a * d) * star d * star (a * d) := by rw [← hdm_ep, ← hcomm_d]
        _ = (d ^ 2 * a ^ 2) * star d * (star d ^ 3 * star a ^ 3) := by
            rw [IsGroupInvertible.drazinInverse_pow_mul_pow hg (by omega),
              IsGroupInvertible.star_drazinInverse_pow_mul_star_pow hg (by omega)]
        _ = d ^ 2 * (a ^ 2 * star d ^ 4) * star a ^ 3 := by
            rw [pow_succ' (star d) 3]; simp only [mul_assoc]
        _ = (d ^ 2 * a ^ 2) * a * (star d ^ 3 * star a ^ 3) := by
            rw [h24, pow_succ a 2]; simp only [mul_assoc]
        _ = (a * d * a) * star (a * d) := by
            rw [IsGroupInvertible.drazinInverse_pow_mul_pow hg (by omega),
              IsGroupInvertible.star_drazinInverse_pow_mul_star_pow hg (by omega)]
        _ = a * m * a := by rw [IsGroupInvertible.mul_drazinInverse_mul hg, hstar_ad, mul_assoc]
        _ = a := hmp.1
    have hsa_eq_d : star a = d := by
      simpa only [star_star] using (congrArg star hsd_eq_a).symm
    exact isSEPElem_iff.mpr ⟨hg, hm, hsa_eq_d.trans hdm_ep, hdm_ep.symm⟩

end PowerCharacterizations

section LeftEquivalenceCharacterizations

variable {R : Type*} [Ring R] [StarRing R]

/-- For `a ∈ R# ∩ R†`, `a` is an SEP element if and only if `a * (a#)* * a†` and `a† * a ^ 2` are
left `a`-equivalent. -/
theorem theorem_5_1 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsLeftMulEquiv a (a * star (drazinInverse a) * moorePenroseInverse a)
        (moorePenroseInverse a * a ^ 2) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  set d := drazinInverse a
  set m := moorePenroseInverse a
  have hdsq : d * a ^ 2 = a := IsGroupInvertible.drazinInverse_mul_sq hg
  refine ⟨fun hsep ↦ ?_, fun h ↦ ?_⟩
  · rw [isLeftMulEquiv_iff,
      (isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep]
  · rw [isLeftMulEquiv_iff] at h
    have hsq : a ^ 2 * star d * m = a ^ 2 := by
      calc a ^ 2 * star d * m = a * (m * a ^ 2) := by rw [← h, sq]; simp only [mul_assoc]
        _ = (a * m * a) * a := by rw [sq]; simp only [mul_assoc]
        _ = a ^ 2 := by rw [hmp.1, sq]
    refine (isSEPElem_iff_moorePenroseInverse_eq_star_mul_moorePenroseInverse_mul hg hm).mpr ?_
    calc m = star (a * d) * m := (star_mul_drazinInverse_mul_moorePenroseInverse hg hm).symm
      _ = star a * (m * a * star d) * m := by
          rw [IsGroupInvertible.mul_drazinInverse_eq hg, star_mul,
            moorePenroseInverse_mul_mul_star_drazinInverse hg hm]
      _ = star a * m * (d * a ^ 2) * star d * m := by rw [hdsq]; simp only [mul_assoc]
      _ = (star a * m * d) * (a ^ 2 * star d * m) := by simp only [mul_assoc]
      _ = star a * m * (d * a ^ 2) := by rw [hsq]; simp only [mul_assoc]
      _ = star a * m * a := by rw [hdsq]

/-- For `a ∈ R# ∩ R†`, `a` is an SEP element if and only if `a * (a#)* * a†` and `a† * a ^ 2` are
left `x`-equivalent for some `x ∈ ρ_a`. -/
theorem theorem_5_2 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      ∃ x ∈ rhoSet a,
        IsLeftMulEquiv x (a * star (drazinInverse a) * moorePenroseInverse a)
          (moorePenroseInverse a * a ^ 2) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  set d := drazinInverse a
  set m := moorePenroseInverse a
  have hdm : d * (m * a) = d := drazinInverse_mul_moorePenroseInverse_mul hg hm
  have hdsq : d * a ^ 2 = a := IsGroupInvertible.drazinInverse_mul_sq hg
  have hcomm_d : a * d = d * a := IsGroupInvertible.mul_drazinInverse_eq hg
  have hmas : m * a * star d = star d := moorePenroseInverse_mul_mul_star_drazinInverse hg hm
  have hst_m : star (a * d) * m = m := star_mul_drazinInverse_mul_moorePenroseInverse hg hm
  have hm_st : m * star (a * d) = m := moorePenroseInverse_mul_star_mul_drazinInverse hg hm
  refine ⟨fun hsep ↦ ⟨a, mem_rhoSet_iff.mpr (Or.inl (mem_chiSet_iff.mpr (Or.inl rfl))),
    (theorem_5_1 hg hm).mp hsep⟩, ?_⟩
  rintro ⟨x, hx, heq⟩
  rw [isLeftMulEquiv_iff] at heq
  rcases mem_rhoSet_iff.mp hx with hchi | rfl | rfl
  · rw [chiSet_eq_tauSet_union_gammaSet] at hchi
    rcases hchi with htau | hgamma
    · have hxx : moorePenroseInverse x * x = m * a :=
        moorePenroseInverse_mul_of_mem_tauSet hg hm htau
      refine isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq hg hm ?_
      calc star d * m = m * (d * a ^ 2) * star d * m := by rw [hdsq, hmas]
        _ = m * d * (a * m * a) * a * star d * m := by rw [hmp.1, sq]; simp only [mul_assoc]
        _ = m * d * a * (moorePenroseInverse x * x) * (a * star d * m) := by
            rw [hxx]; simp only [mul_assoc]
        _ = m * d * a * moorePenroseInverse x * (x * (a * star d * m)) := by simp only [mul_assoc]
        _ = m * d * a * (moorePenroseInverse x * x) * (m * a ^ 2) := by
            rw [heq]; simp only [mul_assoc]
        _ = m * d * (a * m * a) * (m * a ^ 2) := by rw [hxx]; simp only [mul_assoc]
        _ = m * d * a * (m * a ^ 2) := by rw [hmp.1]
        _ = m * d * (a * m * a) * a := by rw [sq]; simp only [mul_assoc]
        _ = m * (d * a ^ 2) := by rw [hmp.1, sq]; simp only [mul_assoc]
        _ = m * a := by rw [hdsq]
    · have hxx : moorePenroseInverse x * x = a * m :=
        moorePenroseInverse_mul_of_mem_gammaSet hg hm hgamma
      refine isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq_sq_mul hg hm ?_
      calc star d * m = (m * a * m) * a * star d * m := by rw [hmp.2.1, hmas]
        _ = m * moorePenroseInverse x * (x * (a * star d * m)) := by
            rw [mul_assoc m a m, ← hxx]; simp only [mul_assoc]
        _ = m * (moorePenroseInverse x * x) * (m * a ^ 2) := by rw [heq]; simp only [mul_assoc]
        _ = (m * a * m) * m * a ^ 2 := by rw [hxx]; simp only [mul_assoc]
        _ = m * m * a ^ 2 := by rw [hmp.2.1]
  · rw [moorePenroseInverse_drazinInverse hg hm] at heq
    change (m * a ^ 3 * m) * (a * star d * m) = (m * a ^ 3 * m) * (m * a ^ 2) at heq
    have h1 : m * a ^ 3 * star d * m = m * a ^ 3 * m * m * a ^ 2 := by
      calc m * a ^ 3 * star d * m = m * a ^ 3 * (m * a * star d) * m := by rw [hmas]
        _ = (m * a ^ 3 * m) * (a * star d * m) := by simp only [mul_assoc]
        _ = m * a ^ 3 * m * m * a ^ 2 := by rw [heq]; simp only [mul_assoc]
    have hmd : m * d * (m * a ^ 3) = m * a := by
      calc m * d * (m * a ^ 3) = m * (d * (m * a)) * a ^ 2 := by
            rw [pow_succ' a 2]; simp only [mul_assoc]
        _ = m * a := by rw [hdm, mul_assoc, hdsq]
    refine isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq_sq_mul hg hm ?_
    calc star d * m = (m * a) * star d * m := by rw [hmas]
      _ = (m * d * (m * a ^ 3)) * star d * m := by rw [hmd]
      _ = (m * d) * (m * a ^ 3 * star d * m) := by simp only [mul_assoc]
      _ = (m * d * (m * a ^ 3)) * m * m * a ^ 2 := by rw [h1]; simp only [mul_assoc]
      _ = (m * a * m) * m * a ^ 2 := by rw [hmd]
      _ = m * m * a ^ 2 := by rw [hmp.2.1]
  · rw [drazinInverse_moorePenroseInverse hg hm] at heq
    have hrhs : star (a * d) * a * star (a * d) * (m * a ^ 2) = star (a * d) * a ^ 2 := by
      calc star (a * d) * a * star (a * d) * (m * a ^ 2)
          = star (a * d) * a * (star (a * d) * m) * a ^ 2 := by simp only [mul_assoc]
        _ = star (a * d) * (a * m * a) * a := by rw [hst_m, sq]; simp only [mul_assoc]
        _ = star (a * d) * a ^ 2 := by rw [hmp.1, sq, mul_assoc]
    have hmid : m * (m * a * star (a * d)) = m := by
      calc m * (m * a * star (a * d)) = m * ((m * a * star a) * star d) := by
            rw [hcomm_d, star_mul]; simp only [mul_assoc]
        _ = m * (star a * star d) := by rw [moorePenroseInverse_mul_mul_star hm]
        _ = m * star (a * d) := by rw [← star_mul, ← hcomm_d]
        _ = m := hm_st
    refine isSEPElem_of_star_drazinInverse_mul_moorePenroseInverse_eq_sq_mul hg hm ?_
    calc star d * m = m * (m * a * star (a * d)) * a * star d * m := by rw [hmid, hmas]
      _ = m * (m * star (a * d)) * a * star (a * d) * a * star d * m := by
          rw [hm_st]; simp only [mul_assoc]
      _ = (m * m) * (star (a * d) * a * star (a * d) * (a * star d * m)) := by simp only [mul_assoc]
      _ = (m * m) * (star (a * d) * a * star (a * d) * (m * a ^ 2)) := by rw [heq]
      _ = m * (m * star (a * d)) * a ^ 2 := by rw [hrhs]; simp only [mul_assoc]
      _ = m * m * a ^ 2 := by rw [hm_st]

/-- For `a ∈ R# ∩ R†`, `a` is an SEP element if and only if `a * (a#)* * a†` and `a† * a ^ 2` are
left `(a† * a ^ 2)`-equivalent. -/
theorem theorem_5_3 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsLeftMulEquiv (moorePenroseInverse a * a ^ 2)
        (a * star (drazinInverse a) * moorePenroseInverse a) (moorePenroseInverse a * a ^ 2) := by
  set d := drazinInverse a
  set m := moorePenroseInverse a
  have hdm : d * (m * a) = d := drazinInverse_mul_moorePenroseInverse_mul hg hm
  have hdsq : d * a ^ 2 = a := IsGroupInvertible.drazinInverse_mul_sq hg
  refine ⟨fun hsep ↦ ?_, fun h ↦ ?_⟩
  · rw [isLeftMulEquiv_iff,
      (isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep]
  · rw [isLeftMulEquiv_iff] at h
    have h3 : m * a ^ 3 * star d * m = m * a ^ 3 := by
      calc m * a ^ 3 * star d * m = (m * a ^ 2) * (a * star d * m) := by
            rw [pow_succ a 2]; simp only [mul_assoc]
        _ = (m * a ^ 2) ^ 2 := by rw [h, ← sq]
        _ = m * a ^ 3 := moorePenroseInverse_mul_sq_pow hm 1
    have hda3 : d * (m * a ^ 3) = a := by
      calc d * (m * a ^ 3) = (d * (m * a)) * a ^ 2 := by rw [pow_succ' a 2]; simp only [mul_assoc]
        _ = a := by rw [hdm, hdsq]
    have ha : a * star d * m = a := by
      calc a * star d * m = (d * (m * a ^ 3)) * star d * m := by rw [hda3]
        _ = d * (m * a ^ 3 * star d * m) := by simp only [mul_assoc]
        _ = a := by rw [h3, hda3]
    exact isSEPElem_of_mul_star_drazinInverse_mul_moorePenroseInverse_eq_self hg hm ha

/-- For `a ∈ R# ∩ R†`, `a` is an SEP element if and only if `a * (a#)* * a†` and `a† * a ^ 2` are
left `(a† * a * a#)`-equivalent. -/
theorem theorem_5_4 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsLeftMulEquiv (moorePenroseInverse a * a * drazinInverse a)
        (a * star (drazinInverse a) * moorePenroseInverse a) (moorePenroseInverse a * a ^ 2) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  set d := drazinInverse a
  set m := moorePenroseInverse a
  have hdm : d * (m * a) = d := drazinInverse_mul_moorePenroseInverse_mul hg hm
  refine ⟨fun hsep ↦ ?_, fun h ↦ ?_⟩
  · rw [isLeftMulEquiv_iff,
      (isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep]
  · rw [isLeftMulEquiv_iff] at h
    have h1 : m * a * d * (a * star d * m) = m * a := by
      calc m * a * d * (a * star d * m) = m * a * (d * (m * a)) * a := by
            rw [h, sq]; simp only [mul_assoc]
        _ = m * (a * d * a) := by rw [hdm]; simp only [mul_assoc]
        _ = m * a := by rw [IsGroupInvertible.mul_drazinInverse_mul hg]
    have ha : a * star d * m = a := by
      calc a * star d * m = (a * d * a) * star d * m := by
            rw [IsGroupInvertible.mul_drazinInverse_mul hg]
        _ = (a * m * a) * d * a * star d * m := by rw [hmp.1]
        _ = a * (m * a * d * (a * star d * m)) := by simp only [mul_assoc]
        _ = a := by rw [h1, ← mul_assoc, hmp.1]
    exact isSEPElem_of_mul_star_drazinInverse_mul_moorePenroseInverse_eq_self hg hm ha

end LeftEquivalenceCharacterizations

section Witnesses

/-- Concrete `[Nontrivial]` positive witness on `Matrix (Fin 2) (Fin 2) ℚ`: the rank-`1`
orthogonal projection `projMatQ` lies in `R# ∩ R†`, is an SEP element, and satisfies the left
`a`-equivalence characterization. -/
theorem sep_witness_satisfies_paper_conditions :
    IsGroupInvertible projMatQ ∧ IsMoorePenroseInvertible projMatQ ∧ IsSEPElem projMatQ ∧
      IsLeftMulEquiv projMatQ
        (projMatQ * star (drazinInverse projMatQ) * moorePenroseInverse projMatQ)
        (moorePenroseInverse projMatQ * projMatQ ^ 2) := by
  have hsep : IsSEPElem projMatQ := isSEPElem_projMatQ.1
  have hg : IsGroupInvertible projMatQ := hsep.isGroupInvertible
  have hm : IsMoorePenroseInvertible projMatQ := hsep.isMoorePenroseInvertible
  exact ⟨hg, hm, hsep, (theorem_5_1 hg hm).mp hsep⟩

/-- Concrete `[Nontrivial]` negative witness on `Matrix (Fin 2) (Fin 2) ℚ`: the scaled diagonal
matrix `twoProjMatQ` lies in `R# ∩ R†` yet is not an SEP element and refutes the left
`a`-equivalence characterization. -/
theorem non_sep_witness_refutes_paper_conditions :
    IsGroupInvertible twoProjMatQ ∧ IsMoorePenroseInvertible twoProjMatQ ∧
      ¬ IsSEPElem twoProjMatQ ∧
      ¬ IsLeftMulEquiv twoProjMatQ
        (twoProjMatQ * star (drazinInverse twoProjMatQ) * moorePenroseInverse twoProjMatQ)
        (moorePenroseInverse twoProjMatQ * twoProjMatQ ^ 2) := by
  have h := isEPElem_not_isSEPElem_twoProjMatQ
  have hg : IsGroupInvertible twoProjMatQ := h.1.isGroupInvertible
  have hm : IsMoorePenroseInvertible twoProjMatQ := h.1.isMoorePenroseInvertible
  exact ⟨hg, hm, h.2.2, fun heq ↦ h.2.2 ((theorem_5_1 hg hm).mpr heq)⟩

end Witnesses

end Papers.arxiv_2309_13642
