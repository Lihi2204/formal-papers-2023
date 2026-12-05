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
# Projection Characterizations of Strongly EP Elements (`arXiv:2309.13642`)

Formalizes Section 2 of Hua Yao and Junchao Wei, *"One sided $a$-idempotent, one sided
$a$-equivalent and $SEP$ elements in a ring with involution"* (`arXiv:2309.13642`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2309_13642.theorem_2_1`, `theorem_2_2`, `theorem_2_3`, `theorem_2_5`:
  projection-based characterizations of `IsSEPElem a` for `a ∈ R# ∩ R†`.
* `Papers.arxiv_2309_13642.corollary_2_4` and `corollary_2_6`: existential and `List.TFAE`
  characterizations ranging over `chiSet a`, `gammaSet a`, and `tauSet a`.
* `Papers.arxiv_2309_13642.corollary_2_7`, `lemma_2_8`, `corollary_2_9`, and `corollary_2_10`:
  star-projection transport between `a * a†` and `a† * a` and the resulting characterizations
  via `a ^ 2 * a* * a#` and `a† * a ^ 3 * a* * a# * a * a†`.

## Source correspondence

* `\label{theorem2.1}` (`main.tex` line 242): `theorem_2_1`.
* `\label{theorem2.2}` (`main.tex` line 263): `theorem_2_2`.
* `\label{theorem2.3}` (`main.tex` line 286): `theorem_2_3`.
* `\label{corollary2.4}` (`main.tex` line 312): `corollary_2_4`.
* `\label{theorem2.5}` (`main.tex` line 331): `theorem_2_5`.
* `\label{corollary2.6}` (`main.tex` line 354): `corollary_2_6`.
* `\label{corollary2.7}` (`main.tex` line 365): `corollary_2_7`.
* `\label{lemma2.8}` (`main.tex` line 381): `lemma_2_8` (generalized to omit the unused
  `IsGroupInvertible a` assumption).
* `\label{corollary2.9}` (`main.tex` line 393): `corollary_2_9`.
* `\label{corollary2.10}` (`main.tex` line 400): `corollary_2_10`.

## Formalization Notes

* None in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2309_13642

open StarRing

section Helpers

variable {R : Type*} [Ring R] [StarRing R]

private theorem star_mul_star_mp {a : R} (hm : IsMoorePenroseInvertible a) :
    star a * star (moorePenroseInverse a) = moorePenroseInverse a * a := by
  rw [← star_mul, (isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)).2.2.2]

private theorem star_mp_mul_star {a : R} (hm : IsMoorePenroseInvertible a) :
    star (moorePenroseInverse a) * star a = a * moorePenroseInverse a := by
  rw [← star_mul, (isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)).2.2.1]

private theorem star_mul_mul_mp {a : R} (hm : IsMoorePenroseInvertible a) :
    star a * a * moorePenroseInverse a = star a := by
  have ⟨h1, _, h3, _⟩ := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  rw [mul_assoc, ← h3, ← star_mul, h1]

private theorem mp_mul_mul_star {a : R} (hm : IsMoorePenroseInvertible a) :
    moorePenroseInverse a * a * star a = star a := by
  have ⟨h1, _, _, h4⟩ := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  rw [← h4, ← star_mul, ← mul_assoc, h1]

private theorem mul_mp_mul_star_mp {a : R} (hm : IsMoorePenroseInvertible a) :
    a * moorePenroseInverse a * star (moorePenroseInverse a) = star (moorePenroseInverse a) := by
  have ⟨_, h2, h3, _⟩ := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  rw [← h3, ← star_mul, ← mul_assoc, h2]

private theorem star_mp_mul_mp_mul {a : R} (hm : IsMoorePenroseInvertible a) :
    star (moorePenroseInverse a) * moorePenroseInverse a * a = star (moorePenroseInverse a) := by
  have ⟨_, h2, _, h4⟩ := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  rw [mul_assoc, ← h4, ← star_mul, h2]

private theorem mul_dr_mul_star_mp {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    a * drazinInverse a * star (moorePenroseInverse a) = star (moorePenroseInverse a) := by
  simpa [star_mul, star_star] using
    congrArg star (moorePenroseInverse_mul_star_mul_drazinInverse hg hm)

private theorem star_dr_mul_star_mul_mp {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    star (drazinInverse a) * star a * moorePenroseInverse a = moorePenroseInverse a := by
  simpa [star_mul] using star_mul_drazinInverse_mul_moorePenroseInverse hg hm

private theorem star_dr_mul_mp_mul_star_mul_mp {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    star (drazinInverse a) * moorePenroseInverse a * a * star a * moorePenroseInverse a =
      moorePenroseInverse a := by
  calc star (drazinInverse a) * moorePenroseInverse a * a * star a * moorePenroseInverse a
      = star (drazinInverse a) * (moorePenroseInverse a * a * star a) *
          moorePenroseInverse a := by simp only [mul_assoc]
    _ = moorePenroseInverse a := by rw [mp_mul_mul_star hm, star_dr_mul_star_mul_mp hg hm]

private theorem isEPElem_of_mp_eq_sq_mul {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a)
    (h : moorePenroseInverse a = moorePenroseInverse a * moorePenroseInverse a * a) :
    IsEPElem a := by
  have ⟨h1, _, h3, h4⟩ := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  set p := moorePenroseInverse a
  have ha : a * p = (a * p) * (p * a) := by
    conv_lhs => rw [h]
    simp only [mul_assoc]
  have hs : a * p = (p * a) * (a * p) := by
    have hst := congrArg star ha; rwa [h3, star_mul, h4, h3] at hst
  refine (isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mpr ?_
  calc a = (a * p) * a := h1.symm
    _ = ((p * a) * (a * p)) * a := by rw [← hs]
    _ = p * a * (a * p * a) := by simp only [mul_assoc]
    _ = p * a ^ 2 := by rw [h1, sq, mul_assoc]

private theorem isEPElem_of_mp_eq_mul_sq {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a)
    (h : moorePenroseInverse a = a * moorePenroseInverse a * moorePenroseInverse a) :
    IsEPElem a := by
  have ⟨h1, _, h3, h4⟩ := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  set d := drazinInverse a; set p := moorePenroseInverse a
  have ha : p * a = (a * p) * (p * a) := by
    conv_lhs => rw [h]
    simp only [mul_assoc]
  have hs : p * a = (p * a) * (a * p) := by
    have hst := congrArg star ha; rwa [h4, star_mul, h4, h3] at hst
  have ha2 : a = a ^ 2 * p := by
    calc a = a * (p * a) := by rw [← mul_assoc, h1]
      _ = a * ((p * a) * (a * p)) := by rw [← hs]
      _ = (a * p * a) * a * p := by simp only [mul_assoc]
      _ = a ^ 2 * p := by rw [h1, sq]
  refine (isEPElem_iff_drazinInverse_eq_drazinInverse_mul_moorePenroseInverse hg hm).mpr ?_
  calc d = d ^ 2 * a := IsGroupInvertible.drazinInverse_eq_sq_mul hg
    _ = d ^ 2 * (a ^ 2 * p) := by rw [← ha2]
    _ = d * (d * a ^ 2) * p := by rw [sq]; simp only [mul_assoc]
    _ = d * a * p := by rw [IsGroupInvertible.drazinInverse_mul_sq hg]

private theorem sq_mul_star_mul_dr_fix {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    a ^ 2 * star a * drazinInverse a =
      a * moorePenroseInverse a * (a ^ 2 * star a * drazinInverse a) *
        moorePenroseInverse a * a := by
  have h1 := (isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)).1
  calc a ^ 2 * star a * drazinInverse a
      = (a * moorePenroseInverse a * a) * a * star a *
          (drazinInverse a * (moorePenroseInverse a * a)) := by
          rw [h1, drazinInverse_mul_moorePenroseInverse_mul hg hm, sq]
    _ = a * moorePenroseInverse a * (a ^ 2 * star a * drazinInverse a) *
          moorePenroseInverse a * a := by rw [sq]; simp only [mul_assoc]

private theorem isSEPElem_of_proj_mul_star_mp_mul {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a)
    (hp : IsStarProjection (a * star a * moorePenroseInverse a * a)) :
    IsSEPElem a := by
  set d := drazinInverse a; set p := moorePenroseInverse a
  have hidem : a * star a * p * a = (a * star a * p * a) * (a * star a * p * a) :=
    (isStarProjection_iff'.mp hp).1.symm
  have hl : star d * p * (a * star a * p * a) = p * a := by
    calc star d * p * (a * star a * p * a)
        = (star d * p * a * star a * p) * a := by simp only [mul_assoc]
      _ = p * a := by rw [star_dr_mul_mp_mul_star_mul_mp hg hm]
  have h1 : p * a = p * a * a * star a * p * a := by
    calc p * a = star d * p * (a * star a * p * a) := hl.symm
      _ = star d * p * ((a * star a * p * a) * (a * star a * p * a)) := congrArg _ hidem
      _ = (star d * p * (a * star a * p * a)) * (a * star a * p * a) := (mul_assoc _ _ _).symm
      _ = p * a * a * star a * p * a := by rw [hl]; simp only [mul_assoc]
  have h2 : d * a = a * star a * p * a := by
    calc d * a = a * d := (IsGroupInvertible.mul_drazinInverse_eq hg).symm
      _ = a * (d * (p * a)) := by rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]
      _ = a * d * (p * a * a * star a * p * a) := by rw [← mul_assoc]; exact congrArg _ h1
      _ = a * (d * (p * a)) * a * star a * p * a := by simp only [mul_assoc]
      _ = (a * d * a) * star a * p * a := by rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]
      _ = a * star a * p * a := by rw [IsGroupInvertible.mul_drazinInverse_mul hg]
  have hep : IsEPElem a := by rwa [isEPElem_iff_isStarProjection_drazinInverse_mul hg hm, h2]
  have hdmp : d = p := hep.drazinInverse_eq_moorePenroseInverse
  have heq : a * star a * p * a = a * star a := by
    calc a * star a * p * a = a * star a * (d * a) := by rw [← hdmp, mul_assoc]
      _ = a * star a * (a * d) := by rw [IsGroupInvertible.mul_drazinInverse_eq hg]
      _ = a * (star a * a * p) := by rw [hdmp]; simp only [mul_assoc]
      _ = a * star a := by rw [star_mul_mul_mp hm]
  refine isSEPElem_iff_isEPElem_and_isPartialIsometry.mpr ⟨hep, ?_⟩
  rwa [IsMoorePenroseInvertible.isPartialIsometry_iff_isStarProjection_mul_star hm, ← heq]

end Helpers

section MainTheorems

variable {R : Type*} [Ring R] [StarRing R]

/-- For `a ∈ R# ∩ R†`, `a` is strongly EP if and only if
`a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a` is a star projection. -/
theorem theorem_2_1 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsStarProjection
        (a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have ⟨h1, _, _, _⟩ := isMoorePenroseInverse_iff.mp hmp
  set d := drazinInverse a; set p := moorePenroseInverse a
  constructor
  · intro hsep
    have heq := (isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep
    rw [heq, mul_assoc, IsGroupInvertible.sq_mul_drazinInverse hg]
    exact hmp.isOneFourInverse.isStarProjection_mul
  · intro hp
    have hself := isStarProjection_iff_eq_star_mul_self.mp hp
    have hright : (a * star d * p * d) * (a ^ 2 * star a * p * a) = a := by
      calc (a * star d * p * d) * (a ^ 2 * star a * p * a)
          = a * star d * p * (d * a ^ 2) * star a * p * a := by simp only [mul_assoc]
        _ = a * star d * (p * a * star a) * p * a := by
              rw [IsGroupInvertible.drazinInverse_mul_sq hg]; simp only [mul_assoc]
        _ = a * (star d * star a * p) * a := by rw [mp_mul_mul_star hm]; simp only [mul_assoc]
        _ = a := by rw [star_dr_mul_star_mul_mp hg hm, h1]
    have ha_eq : a = star d * star p * d * star a * a := by
      have hmul := congrArg (fun t ↦ t * (a ^ 2 * star a * p * a)) hself
      rw [hright, mul_assoc, hright] at hmul
      simpa only [star_mul, star_star, mul_assoc] using hmul
    have ha_sq : a = p * a ^ 2 := by
      calc a = (p * a) * star d * star p * d * star a * a := by
            rw [moorePenroseInverse_mul_mul_star_drazinInverse hg hm]; exact ha_eq
        _ = p * a * (star d * star p * d * star a * a) := by simp only [mul_assoc]
        _ = p * a ^ 2 := by rw [← ha_eq, sq, mul_assoc]
    have hep : IsEPElem a := (isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mpr ha_sq
    have hdmp : d = p := hep.drazinInverse_eq_moorePenroseInverse
    have hstar_mp : star p = star d * star p * d := by
      calc star p = a * p * star p := (mul_mp_mul_star_mp hm).symm
        _ = (star d * star p * d * star a * a) * p * star p := by rw [← ha_eq]
        _ = star d * star p * d * ((star a * a * p) * star p) := by simp only [mul_assoc]
        _ = star d * star p * (d * (p * a)) := by
              rw [star_mul_mul_mp hm, star_mul_star_mp hm, mul_assoc]
        _ = star d * star p * d := by rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]
    have hstar_mp_mul : star p * a = star d * star p := by
      calc star p * a = (star d * star p * d) * a := by rw [← hstar_mp]
        _ = star d * (star p * p * a) := by rw [hdmp]; simp only [mul_assoc]
        _ = star d * star p := by rw [star_mp_mul_mp_mul hm]
    have hstar_a_mp : star a * p = p * p := by
      simpa [star_mul, star_star, hdmp] using congrArg star hstar_mp_mul
    exact isSEPElem_iff_isEPElem_and_isPartialIsometry.mpr
      ⟨hep, isPartialIsometry_of_star_mul_moorePenroseInverse_eq hg hm hstar_a_mp⟩

/-- For `a ∈ R# ∩ R†`, `a` is strongly EP if and only if
`moorePenroseInverse a * a * star (moorePenroseInverse a) * moorePenroseInverse a` is a star
projection. -/
theorem theorem_2_2 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsStarProjection
        (moorePenroseInverse a * a * star (moorePenroseInverse a) * moorePenroseInverse a) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have ⟨_, h2, _, h4⟩ := isMoorePenroseInverse_iff.mp hmp
  set d := drazinInverse a; set p := moorePenroseInverse a
  constructor
  · intro hsep
    have heq := (isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep
    have hdmp : d = p := hsep.isEPElem.drazinInverse_eq_moorePenroseInverse
    have hproj : p * a * star p * p = p * a := by
      calc p * a * star p * p
          = p * (a * d * a) * star d * p := by
              rw [IsGroupInvertible.mul_drazinInverse_mul hg, hdmp]
        _ = p * a * d * (a * star d * p) := by simp only [mul_assoc]
        _ = (p * a * p) * (d * a ^ 2) := by rw [heq]; simp only [d, p, ← hdmp, mul_assoc]
        _ = p * a := by rw [h2, IsGroupInvertible.drazinInverse_mul_sq hg]
    rw [hproj]
    exact hmp.isOneFourInverse.isStarProjection_mul
  · intro hp
    have hself := isStarProjection_iff_eq_mul_star_self.mp hp
    have hstar_prod : star (p * a * star p * p) = star p * p * p * a := by
      calc star (p * a * star p * p)
          = star p * star (star p) * star (p * a) := by simp only [star_mul, mul_assoc]
        _ = star p * p * p * a := by rw [star_star, h4]; simp only [mul_assoc]
    rw [hstar_prod] at hself
    have hleft : (star a * a * d) * (p * a * star p * p) = p := by
      calc (star a * a * d) * (p * a * star p * p)
          = star a * a * (d * (p * a)) * star p * p := by simp only [mul_assoc]
        _ = star a * (a * d * star p) * p := by
              rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]; simp only [d, p, mul_assoc]
        _ = p := by rw [mul_dr_mul_star_mp hg hm, star_mul_star_mp hm, h2]
    have hmp_eq : p = p * star p * p * p * a := by
      have hmul := congrArg (fun t ↦ (star a * a * d) * t) hself
      rw [hleft, ← mul_assoc, hleft] at hmul
      simpa only [mul_assoc] using hmul
    have hstar_a : star a = p * p * a := by
      calc star a = star a * a * p := (star_mul_mul_mp hm).symm
        _ = star a * a * (p * star p * p * p * a) := by rw [← hmp_eq]
        _ = ((star a * a * p) * star p) * p * p * a := by simp only [mul_assoc]
        _ = p * p * a := by rw [star_mul_mul_mp hm, star_mul_star_mp hm, h2]
    have hstar_a_mp : star a * p = p * p := by
      rw [hstar_a, mul_assoc, mul_assoc, ← mul_assoc p a p, h2]
    have hpi : TauCeti.IsPartialIsometry a :=
      isPartialIsometry_of_star_mul_moorePenroseInverse_eq hg hm hstar_a_mp
    have hstar_mp_eq : star p = a := by
      have hst : star a = p := (IsMoorePenroseInvertible.isPartialIsometry_iff_star_eq hm).mp hpi
      rw [← hst, star_star]
    rw [hstar_mp_eq, h2] at hmp_eq
    exact isSEPElem_iff_isEPElem_and_isPartialIsometry.mpr
      ⟨isEPElem_of_mp_eq_sq_mul hg hm hmp_eq, hpi⟩

/-- For `a ∈ R# ∩ R†`, `a` is strongly EP if and only if
`a * star a * moorePenroseInverse a * moorePenroseInverse a * a ^ 2` is a star projection. -/
theorem theorem_2_3 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsStarProjection
        (a * star a * moorePenroseInverse a * moorePenroseInverse a * a ^ 2) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  set d := drazinInverse a; set p := moorePenroseInverse a
  constructor
  · intro hsep
    have hst : star a = d := hsep.star_eq_drazinInverse
    have hdmp : d = p := hsep.isEPElem.drazinInverse_eq_moorePenroseInverse
    have hproj : a * star a * p * p * a ^ 2 = a * p := by
      calc a * star a * p * p * a ^ 2
          = a * d * d * (d * a ^ 2) := by rw [hst, ← hdmp]; simp only [mul_assoc]
        _ = (a * d * a) * d := by
              rw [IsGroupInvertible.drazinInverse_mul_sq hg, mul_assoc,
                ← IsGroupInvertible.mul_drazinInverse_eq hg]; simp only [d, mul_assoc]
        _ = a * p := by rw [IsGroupInvertible.mul_drazinInverse_mul hg, hdmp]
    rw [hproj]
    exact hmp.isOneThreeInverse.isStarProjection_mul
  · intro hp
    have hidem : a * star a * p * p * a ^ 2 =
        (a * star a * p * p * a ^ 2) * (a * star a * p * p * a ^ 2) :=
      (isStarProjection_iff'.mp hp).1.symm
    have hsq_eq : p * p * a ^ 2 = p * p * (a ^ 3 * star a * p * p * a ^ 2) := by
      have hl : star d * p * (a * star a * p * p * a ^ 2) = p * p * a ^ 2 := by
        calc star d * p * (a * star a * p * p * a ^ 2)
            = (star d * p * a * star a * p) * p * a ^ 2 := by simp only [mul_assoc]
          _ = p * p * a ^ 2 := by rw [star_dr_mul_mp_mul_star_mul_mp hg hm]
      have hmul := congrArg (fun t ↦ star d * p * t) hidem
      rw [hl, ← mul_assoc, hl] at hmul
      simpa only [pow_succ a 2, mul_assoc] using hmul
    have hmp_eq := moorePenroseInverse_mul_eq_of_sq_mul_eq hg hm hsq_eq
    have ha_eq : a = a ^ 2 * star a * p * p * a ^ 2 := by
      calc a = a * d * a := (IsGroupInvertible.mul_drazinInverse_mul hg).symm
        _ = a * (d * (p * a)) * a := by rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]
        _ = a * d * (p * a ^ 2) := by rw [sq]; simp only [mul_assoc]
        _ = a * d * (p * (a ^ 3 * star a * p * p * a ^ 2)) := congrArg _ hmp_eq
        _ = a * (d * (p * a)) * a ^ 2 * star a * p * p * a ^ 2 := by
              rw [pow_succ' a 2]; simp only [mul_assoc]
        _ = (a * d * a) * a * star a * p * p * a ^ 2 := by
              rw [drazinInverse_mul_moorePenroseInverse_mul hg hm, sq]; simp only [d, mul_assoc]
        _ = a ^ 2 * star a * p * p * a ^ 2 := by
              rw [IsGroupInvertible.mul_drazinInverse_mul hg, sq]
    have hdr_eq : d * a = a * star a * p * p * a ^ 2 := by
      calc d * a = (d * a ^ 2) * star a * p * p * a ^ 2 := by
            conv_lhs => rw [ha_eq]
            simp only [mul_assoc]
        _ = a * star a * p * p * a ^ 2 := by rw [IsGroupInvertible.drazinInverse_mul_sq hg]
    have hep : IsEPElem a := by rwa [isEPElem_iff_isStarProjection_drazinInverse_mul hg hm, hdr_eq]
    have hdmp : d = p := hep.drazinInverse_eq_moorePenroseInverse
    have hmul_star : a * star a = a * star a * p * p * a ^ 2 := by
      calc a * star a = a * (star a * a * p) := by rw [star_mul_mul_mp hm]
        _ = a * star a * (a * d) := by rw [← hdmp]; simp only [mul_assoc]
        _ = a * star a * (d * (d * a ^ 2)) := by
              rw [IsGroupInvertible.mul_drazinInverse_eq hg,
                IsGroupInvertible.drazinInverse_mul_sq hg]
        _ = a * star a * p * p * a ^ 2 := by rw [hdmp]; simp only [mul_assoc]
    refine isSEPElem_iff_isEPElem_and_isPartialIsometry.mpr ⟨hep, ?_⟩
    rwa [IsMoorePenroseInvertible.isPartialIsometry_iff_isStarProjection_mul_star hm, hmul_star]

/-- For `a ∈ R# ∩ R†`, `a` is strongly EP if and only if there exists `x ∈ chiSet a` such that
`a * star a * moorePenroseInverse a * x * moorePenroseInverse x * a` is a star projection. -/
theorem corollary_2_4 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      ∃ x ∈ chiSet a,
        IsStarProjection
          (a * star a * moorePenroseInverse a * x * moorePenroseInverse x * a) := by
  have ⟨_, h2, _, _⟩ := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  set p := moorePenroseInverse a
  constructor
  · intro hsep
    refine ⟨p, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    rw [show a * star a * p * p * moorePenroseInverse p * a = a * star a * p * p * a ^ 2 by
      rw [IsMoorePenroseInvertible.moorePenroseInverse_moorePenroseInverse hm, sq]
      simp only [mul_assoc]]
    exact (theorem_2_3 hg hm).mp hsep
  · rintro ⟨x, hx, hproj⟩
    rw [chiSet_eq_tauSet_union_gammaSet] at hx
    rcases hx with htau | hgamma
    · rw [show a * star a * p * x * moorePenroseInverse x * a = a * star a * p * a by
        rw [mul_assoc (a * star a * p), mul_moorePenroseInverse_of_mem_tauSet hg hm htau]
        calc a * star a * p * (a * p) * a = a * star a * (p * a * p) * a := by simp only [mul_assoc]
          _ = a * star a * p * a := by rw [h2]] at hproj
      exact isSEPElem_of_proj_mul_star_mp_mul hg hm hproj
    · rw [show a * star a * p * x * moorePenroseInverse x * a = a * star a * p * p * a ^ 2 by
        rw [mul_assoc (a * star a * p), mul_moorePenroseInverse_of_mem_gammaSet hg hm hgamma, sq]
        simp only [p, mul_assoc]] at hproj
      exact (theorem_2_3 hg hm).mpr hproj

/-- For `a ∈ R# ∩ R†`, `a` is strongly EP if and only if
`moorePenroseInverse a * a ^ 3 * star a * moorePenroseInverse a` is a star projection. -/
theorem theorem_2_5 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsStarProjection (moorePenroseInverse a * a ^ 3 * star a * moorePenroseInverse a) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have ⟨_, h2, _, h4⟩ := isMoorePenroseInverse_iff.mp hmp
  set d := drazinInverse a; set p := moorePenroseInverse a
  constructor
  · intro hsep
    have heq := (isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq hg hm).mp hsep
    have hproj : p * a ^ 3 * star a * p = a * p := by
      calc p * a ^ 3 * star a * p
          = (p * a ^ 2) * a * star a * p := by rw [pow_succ a 2]; simp only [mul_assoc]
        _ = a * star d * (p * a * star a) * p := by rw [← heq]; simp only [d, p, mul_assoc]
        _ = a * (star d * star a * p) := by rw [mp_mul_mul_star hm]; simp only [mul_assoc]
        _ = a * p := by rw [star_dr_mul_star_mul_mp hg hm]
    rw [hproj]
    exact hmp.isOneThreeInverse.isStarProjection_mul
  · intro hp
    have ⟨hidem, hsa⟩ := isStarProjection_iff'.mp hp
    have hstar_eq : p * a ^ 3 * star a * p = p * a ^ 3 * star a * p * p * a := by
      have ha3 : p * a ^ 3 * star a * p = (p * a) * (a ^ 2 * star a * p) := by
        rw [pow_succ' a 2]; simp only [mul_assoc]
      have hsr : star (p * a ^ 3 * star a * p) = star (p * a ^ 3 * star a * p) * (p * a) := by
        rw [ha3, star_mul, h4]
        calc star (a ^ 2 * star a * p) * (p * a)
            = star (a ^ 2 * star a * p) * ((p * a * p) * a) := by rw [h2]
          _ = star (a ^ 2 * star a * p) * (p * a) * (p * a) := by simp only [mul_assoc]
      calc p * a ^ 3 * star a * p = star (p * a ^ 3 * star a * p) * (p * a) := by rw [← hsr, hsa]
        _ = p * a ^ 3 * star a * p * p * a := by rw [hsa]; simp only [mul_assoc]
    have hleft : (star d * p * d) * (p * a ^ 3 * star a * p) = p := by
      calc (star d * p * d) * (p * a ^ 3 * star a * p)
          = star d * p * (d * (p * a)) * a ^ 2 * star a * p := by
              rw [pow_succ' a 2]; simp only [mul_assoc]
        _ = star d * p * (d * a ^ 2) * star a * p := by
              rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]; simp only [d, mul_assoc]
        _ = star d * p * a * star a * p := by rw [IsGroupInvertible.drazinInverse_mul_sq hg]
        _ = p := star_dr_mul_mp_mul_star_mul_mp hg hm
    have hmp_sq : p = p * p * a := by
      calc p = (star d * p * d) * (p * a ^ 3 * star a * p) := hleft.symm
        _ = (star d * p * d) * (p * a ^ 3 * star a * p * p * a) := congrArg _ hstar_eq
        _ = ((star d * p * d) * (p * a ^ 3 * star a * p)) * p * a := by simp only [mul_assoc]
        _ = p * p * a := by rw [hleft]
    have hep : IsEPElem a := isEPElem_of_mp_eq_sq_mul hg hm hmp_sq
    have ha_sq : a = p * a ^ 2 := (isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mp hep
    have hred : p * a ^ 3 * star a * p = a ^ 2 * star a * p := by
      calc p * a ^ 3 * star a * p
          = (p * a ^ 2) * a * star a * p := by rw [pow_succ a 2]; simp only [mul_assoc]
        _ = a ^ 2 * star a * p := by rw [← ha_sq, sq]
    rw [hred] at hidem
    have hidem2 : a ^ 2 * star a * p = a ^ 2 * star a * a * star a * p := by
      calc a ^ 2 * star a * p = (a ^ 2 * star a * p) * (a ^ 2 * star a * p) := hidem.symm
        _ = a ^ 2 * star a * (p * a ^ 2) * star a * p := by simp only [mul_assoc]
        _ = a ^ 2 * star a * a * star a * p := by rw [← ha_sq]
    have hdmp : d = p := hep.drazinInverse_eq_moorePenroseInverse
    have hcomm : p * a = a * p := by rw [← hdmp, ← IsGroupInvertible.mul_drazinInverse_eq hg]
    have hstar_idem : star a = star a * a * star a := by
      calc star a = star a * a * p := (star_mul_mul_mp hm).symm
        _ = (p * (d * a ^ 2) * star a) * (p * a) := by
              rw [IsGroupInvertible.drazinInverse_mul_sq hg, mp_mul_mul_star hm, hcomm, mul_assoc]
        _ = p * d * (a ^ 2 * star a * p) * a := by simp only [mul_assoc]
        _ = p * d * (a ^ 2 * star a * a * star a * p) * a :=
              congrArg (fun t ↦ p * d * t * a) hidem2
        _ = (p * (d * a ^ 2) * star a) * a * (star a * (p * a)) := by simp only [mul_assoc]
        _ = star a * a * (star a * a * p) := by
              rw [IsGroupInvertible.drazinInverse_mul_sq hg, mp_mul_mul_star hm, hcomm]
              simp only [mul_assoc]
        _ = star a * a * star a := by rw [star_mul_mul_mp hm]
    have hpi : TauCeti.IsPartialIsometry a := by
      apply TauCeti.isPartialIsometry_star_iff.mp
      rw [TauCeti.isPartialIsometry_iff, star_star]
      exact hstar_idem.symm
    exact isSEPElem_iff_isEPElem_and_isPartialIsometry.mpr ⟨hep, hpi⟩

/-- For `a ∈ R# ∩ R†`, `a` being strongly EP is equivalent to the existence of a projection witness
`x * x† * a ^ 2 * star a * a†` over `x ∈ gammaSet a` and to the existence of a projection witness
`x† * x * a ^ 2 * star a * a†` over `x ∈ tauSet a`. -/
theorem corollary_2_6 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    List.TFAE
      [IsSEPElem a,
       ∃ x ∈ gammaSet a,
         IsStarProjection (x * moorePenroseInverse x * a ^ 2 * star a * moorePenroseInverse a),
       ∃ x ∈ tauSet a,
         IsStarProjection
           (moorePenroseInverse x * x * a ^ 2 * star a * moorePenroseInverse a)] := by
  set P2 := ∃ x ∈ gammaSet a,
    IsStarProjection (x * moorePenroseInverse x * a ^ 2 * star a * moorePenroseInverse a)
  set P3 := ∃ x ∈ tauSet a,
    IsStarProjection (moorePenroseInverse x * x * a ^ 2 * star a * moorePenroseInverse a)
  have hp3 : moorePenroseInverse a * a * a ^ 2 * star a * moorePenroseInverse a =
      moorePenroseInverse a * a ^ 3 * star a * moorePenroseInverse a := by
    rw [pow_succ' a 2]; simp only [mul_assoc]
  have h12 : IsSEPElem a ↔ P2 := by
    rw [theorem_2_5 hg hm]
    refine ⟨fun hp ↦ ⟨moorePenroseInverse a, Or.inl rfl, ?_⟩, fun ⟨x, hx, hp⟩ ↦ ?_⟩
    · rwa [IsMoorePenroseInvertible.moorePenroseInverse_moorePenroseInverse hm, hp3]
    · rwa [mul_moorePenroseInverse_of_mem_gammaSet hg hm hx, hp3] at hp
  have h13 : IsSEPElem a ↔ P3 := by
    rw [theorem_2_5 hg hm]
    refine ⟨fun hp ↦ ⟨a, Or.inl rfl, by rwa [hp3]⟩, fun ⟨x, hx, hp⟩ ↦ ?_⟩
    rwa [moorePenroseInverse_mul_of_mem_tauSet hg hm hx, hp3] at hp
  have hmem : ∀ z ∈ [IsSEPElem a, P2, P3], z ↔ IsSEPElem a := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Iff.rfl
    · exact h12.symm
    · exact h13.symm
  exact fun x hx y hy ↦ (hmem x hx).trans (hmem y hy).symm

/-- For `a ∈ R# ∩ R†`, `a` is strongly EP if and only if `a ^ 2 * star a * drazinInverse a` is a
star projection. -/
theorem corollary_2_7 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔ IsStarProjection (a ^ 2 * star a * drazinInverse a) := by
  set d := drazinInverse a; set p := moorePenroseInverse a
  have hred (hep : IsEPElem a) : a ^ 2 * star a * d = p * a ^ 3 * star a * p := by
    have hdmp : d = p := hep.drazinInverse_eq_moorePenroseInverse
    have ha_sq : a = p * a ^ 2 := (isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mp hep
    calc a ^ 2 * star a * d = a * a * star a * p := by rw [sq, hdmp]
      _ = (p * a ^ 2) * a * star a * p := by rw [← ha_sq]
      _ = p * a ^ 3 * star a * p := by rw [pow_succ a 2]; simp only [mul_assoc]
  constructor
  · intro hsep
    rw [hred hsep.isEPElem]
    exact (theorem_2_5 hg hm).mp hsep
  · intro hp
    have hsa : star (a ^ 2 * star a * d) = a ^ 2 * star a * d := (isStarProjection_iff'.mp hp).2
    have hright : a ^ 2 * star a * d = a ^ 2 * star a * d * a * p := by
      have hsr : star (a ^ 2 * star a * d) = star (a ^ 2 * star a * d) * (a * p) := by
        calc star (a ^ 2 * star a * d)
            = star d * a * star a * star a := by
                rw [sq]; simp only [star_mul, star_star, mul_assoc]
          _ = star d * a * star a * (star a * a * p) := by rw [star_mul_mul_mp hm]
          _ = star (a ^ 2 * star a * d) * (a * p) := by
                rw [sq]; simp only [star_mul, star_star, mul_assoc]
      calc a ^ 2 * star a * d = star (a ^ 2 * star a * d) * (a * p) := by rw [← hsr, hsa]
        _ = a ^ 2 * star a * d * a * p := by rw [hsa]; simp only [mul_assoc]
    have hleft : (star p * p * d) * (a ^ 2 * star a * d) = d := by
      calc (star p * p * d) * (a ^ 2 * star a * d)
          = star p * (p * (d * a ^ 2) * star a) * d := by simp only [mul_assoc]
        _ = (a * p) * d := by
              rw [IsGroupInvertible.drazinInverse_mul_sq hg, mp_mul_mul_star hm,
                star_mp_mul_star hm]
        _ = d := mul_moorePenroseInverse_mul_drazinInverse hg hm
    have hdr : d = d * a * p := by
      calc d = (star p * p * d) * (a ^ 2 * star a * d) := hleft.symm
        _ = (star p * p * d) * (a ^ 2 * star a * d * a * p) := congrArg _ hright
        _ = ((star p * p * d) * (a ^ 2 * star a * d)) * a * p := by simp only [mul_assoc]
        _ = d * a * p := by rw [hleft]
    have hep : IsEPElem a :=
      (isEPElem_iff_drazinInverse_eq_drazinInverse_mul_moorePenroseInverse hg hm).mpr hdr
    rw [theorem_2_5 hg hm, ← hred hep]
    exact hp

/-- If `a` is Moore-Penrose invertible and `x` is a star projection satisfying
`x = a * a† * x * a† * a`, then `a† * a * x * a * a†` is also a star projection. -/
theorem lemma_2_8 {a x : R} (hm : IsMoorePenroseInvertible a) (hx : IsStarProjection x)
    (h : x = a * moorePenroseInverse a * x * moorePenroseInverse a * a) :
    IsStarProjection (moorePenroseInverse a * a * x * a * moorePenroseInverse a) := by
  have ⟨_, _, h3, h4⟩ := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  have hxstar : star x = x := (isStarProjection_iff'.mp hx).2
  have heq : moorePenroseInverse a * a * x * a * moorePenroseInverse a = x := by
    calc moorePenroseInverse a * a * x * a * moorePenroseInverse a
        = star (moorePenroseInverse a * a) * star x * star (a * moorePenroseInverse a) := by
            rw [h4, hxstar, h3]; simp only [mul_assoc]
      _ = star (a * moorePenroseInverse a * x * moorePenroseInverse a * a) := by
            simp only [star_mul, mul_assoc]
      _ = x := by rw [← h, hxstar]
  rwa [heq]

/-- For `a ∈ R# ∩ R†`, `a` is strongly EP if and only if
`moorePenroseInverse a * a ^ 3 * star a * drazinInverse a * a * moorePenroseInverse a` is a star
projection. -/
theorem corollary_2_9 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      IsStarProjection
        (moorePenroseInverse a * a ^ 3 * star a * drazinInverse a * a *
          moorePenroseInverse a) := by
  have ⟨h1, h2, h3, _⟩ := isMoorePenroseInverse_iff.mp
    (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm)
  set d := drazinInverse a; set p := moorePenroseInverse a
  constructor
  · intro hsep
    have hres := lemma_2_8 hm ((corollary_2_7 hg hm).mp hsep) (sq_mul_star_mul_dr_fix hg hm)
    rwa [show p * a * (a ^ 2 * star a * d) * a * p = p * a ^ 3 * star a * d * a * p by
      rw [pow_succ' a 2]; simp only [mul_assoc]] at hres
  · intro hy
    set y : R := p * a ^ 3 * star a * d * a * p
    have hy_sa : star y = y := (isStarProjection_iff'.mp hy).2
    have hy_right : y * (a * p) = y := by
      calc y * (a * p) = p * a ^ 3 * star a * d * ((a * p * a) * p) := by simp only [y, mul_assoc]
        _ = y := by rw [h1]; simp only [y, mul_assoc]
    have hy_left : y = a * p * y := by
      calc y = star (y * (a * p)) := by rw [hy_right, hy_sa]
        _ = a * p * y := by rw [star_mul, h3, hy_sa, mul_assoc]
    have hstep1 : y * (a ^ 2 * p) = p * a ^ 3 * star a := by
      calc y * (a ^ 2 * p)
          = p * a ^ 3 * star a * d * (a * p * a) * a * p := by rw [sq]; simp only [y, mul_assoc]
        _ = p * a ^ 3 * star a * (d * a ^ 2) * p := by rw [h1, sq]; simp only [mul_assoc]
        _ = p * a ^ 3 * (star a * a * p) := by
              rw [IsGroupInvertible.drazinInverse_mul_sq hg]; simp only [mul_assoc]
        _ = p * a ^ 3 * star a := by rw [star_mul_mul_mp hm]
    have hstep2 : y * (a ^ 2 * p * star p * d ^ 2 * p) = p := by
      calc y * (a ^ 2 * p * star p * d ^ 2 * p)
          = (y * (a ^ 2 * p)) * star p * d ^ 2 * p := by simp only [mul_assoc]
        _ = p * a ^ 3 * (star a * star p) * d ^ 2 * p := by rw [hstep1]; simp only [mul_assoc]
        _ = p * a ^ 2 * (a * p * a) * d ^ 2 * p := by
              rw [star_mul_star_mp hm, pow_succ a 2]; simp only [p, mul_assoc]
        _ = p * a * (a ^ 2 * d) * d * p := by rw [h1, sq, sq]; simp only [mul_assoc]
        _ = p * (a * a) * d * p := by
              rw [IsGroupInvertible.sq_mul_drazinInverse hg]; simp only [mul_assoc]
        _ = p * (a ^ 2 * d) * p := by rw [← sq]; simp only [mul_assoc]
        _ = p := by rw [IsGroupInvertible.sq_mul_drazinInverse hg, h2]
    have hmp_eq : p = a * p * p := by
      have hmul := congrArg (fun t ↦ t * (a ^ 2 * p * star p * d ^ 2 * p)) hy_left
      rw [hstep2, mul_assoc, hstep2] at hmul
      simpa only [mul_assoc] using hmul
    have hdmp : d = p :=
      (isEPElem_of_mp_eq_mul_sq hg hm hmp_eq).drazinInverse_eq_moorePenroseInverse
    have hy_eq : p * a ^ 3 * star a * p = y := by
      have hmid : p * a * p = d * a * p := by rw [hdmp]
      rw [show p * a ^ 3 * star a * p = p * a ^ 3 * star a * (p * a * p) by rw [h2], hmid]
      simp only [y, mul_assoc]
    rwa [theorem_2_5 hg hm, hy_eq]

/-- For `a ∈ R# ∩ R†`, `a` is strongly EP if and only if `a ^ 2 * star a * drazinInverse a` is a
star projection (derived via star-projection conjugation from the `a† * a ^ 3 * a* * a†`
characterization). -/
theorem corollary_2_10 {a : R} (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔ IsStarProjection (a ^ 2 * star a * drazinInverse a) := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have ⟨_, h2, _, _⟩ := isMoorePenroseInverse_iff.mp hmp
  set d := drazinInverse a; set p := moorePenroseInverse a
  constructor
  · intro hsep
    have hmp_mp : moorePenroseInverse p = a :=
      IsMoorePenroseInvertible.moorePenroseInverse_moorePenroseInverse hm
    have hfix : p * a ^ 3 * star a * p =
        p * moorePenroseInverse p * (p * a ^ 3 * star a * p) * moorePenroseInverse p * p := by
      rw [hmp_mp]
      calc p * a ^ 3 * star a * p
          = (p * a * p) * a ^ 3 * star a * (p * a * p) := by rw [h2]
        _ = p * a * (p * a ^ 3 * star a * p) * a * p := by simp only [mul_assoc]
    have hres := lemma_2_8 (isMoorePenroseInverse_symm.mp hmp).isMoorePenroseInvertible
      ((theorem_2_5 hg hm).mp hsep) hfix
    rw [hmp_mp] at hres
    have hdmp : d = p := hsep.isEPElem.drazinInverse_eq_moorePenroseInverse
    have ha_sq : a = p * a ^ 2 :=
      (isEPElem_iff_eq_moorePenroseInverse_mul_sq hg hm).mp hsep.isEPElem
    have hcomm : a * p = p * a := by rw [← hdmp, IsGroupInvertible.mul_drazinInverse_eq hg]
    have heq : a * p * (p * a ^ 3 * star a * p) * p * a = a ^ 2 * star a * d := by
      have hL : a * p * p = p := by rw [hcomm, h2]
      have hR : p * p * a = p := by rw [mul_assoc, ← hcomm, ← mul_assoc, h2]
      calc a * p * (p * a ^ 3 * star a * p) * p * a
          = (a * p * p) * a ^ 3 * star a * (p * p * a) := by simp only [mul_assoc]
        _ = (p * a ^ 2) * a * star a * p := by rw [hL, hR, pow_succ a 2]; simp only [mul_assoc]
        _ = a ^ 2 * star a * d := by rw [← ha_sq, sq, hdmp]
    rwa [heq] at hres
  · intro hx
    have hres := lemma_2_8 hm hx (sq_mul_star_mul_dr_fix hg hm)
    rw [show p * a * (a ^ 2 * star a * d) * a * p = p * a ^ 3 * star a * d * a * p by
      rw [pow_succ' a 2]; simp only [mul_assoc]] at hres
    exact (corollary_2_9 hg hm).mpr hres

end MainTheorems

end Papers.arxiv_2309_13642
