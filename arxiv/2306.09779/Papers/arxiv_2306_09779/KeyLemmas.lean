module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huanyin Chen, Marjan Sheibani Abdolyousefi, "The sum of EP elements in a ring with involution",
arXiv:2306.09779 (v1), https://arxiv.org/abs/2306.09779. Original paper copyright (c) 2023
Huanyin Chen, Marjan Sheibani Abdolyousefi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
the original authors have not reviewed this adaptation (no endorsement implied). -/

public import PaperLib.RingTheory.CoreInverse.EP

import Papers.arxiv_2306_09779.PeirceLemmas
import Mathlib.Tactic.NoncommRing

/-!
# Key Lemmas on Peirce Core Invertibility, Corner Transfers, and Commutation

This module formalizes the remaining Section 2 key lemmas (`Lemma 2.3`–`Lemma 2.4`) of Huanyin
Chen and Marjan Sheibani Abdolyousefi, *The sum of EP elements in a ring with involution*
(`arXiv:2306.09779v1`, `main.tex`), together with corner transfer
and double-commutant helpers used in Sections 3–4.

## Main declarations

- **Peirce core invertibility and corner transfers**:
  - `Papers.arxiv_2306_09779.isCoreInvertible_peirce`: core invertibility of a block
    lower-triangular Peirce matrix relative to a star projection `p` (`Lemma 2.3`).
  - `Papers.arxiv_2306_09779.isGroupInvertible_mul_one_sub_of_isStarProjection` and
    `Papers.arxiv_2306_09779.isCoreInvertible_mul_one_sub_of_isStarProjection`: corner transfer of
    group and core invertibility onto `(1 - p) R (1 - p)`.
  - `Papers.arxiv_2306_09779.isCoreInvertible_peirce_top`: top-left corner core-inverse
    formula `(p * a * p)^{#⃝} = p * a^{#⃝} * p`.
- **Additive corner equivalence and commutation helpers**:
  - `Papers.arxiv_2306_09779.isCoreInvertible_add_iff_of_isEP_isCoreInvertible`: equivalence
    between core invertibility of `a + b` (with `a * (a + b)^{#⃝} * a^π = 0`) and core
    invertibility of `a * (1 + a^# * b)` (with `b^π * a^π * b = 0`) (`Lemma 2.4`).
  - `Papers.arxiv_2306_09779.coreInverse_mul_one_add_eq`: formula
    `(a * (1 + a^# * b))^{#⃝} = a * a^# * (a + b)^{#⃝} * (a * a^#)`.
  - `Papers.arxiv_2306_09779.commute_coreInverse_of_commute`: double-commutant theorem for core
    inverses (`c * y = y * c` and `c^* * y = y * c^*` imply `c^{#⃝} * y = y * c^{#⃝}`).
  - `Papers.arxiv_2306_09779.isCoreInvertible_two_mul`: scaling `IsCoreInvertible` by `2` when
    `IsUnit (2 : R)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09779v1`), Section 2:

- `Lemma 2.3`: `Papers.arxiv_2306_09779.isCoreInvertible_peirce`.
- `Lemma 2.4`: `Papers.arxiv_2306_09779.isCoreInvertible_add_iff_of_isEP_isCoreInvertible`,
  `Papers.arxiv_2306_09779.coreInverse_mul_one_add_eq`.

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2306_09779

open StarRing

section StarRingHelpers

variable {R : Type*} [Ring R] [StarRing R]

omit [StarRing R] in
private lemma corner_mul_zero {e f u v : R} (hef : e * f = 0)
    (hu : u * e = u) (hv : f * v = v) : u * v = 0 := by
  rw [← hu, ← hv, mul_assoc u e (f * v), ← mul_assoc e f v, hef, zero_mul, mul_zero]

omit [StarRing R] in
private lemma peirce_diag_top {p a : R} (hpa : p * a = a) (hap : a * p = a) :
    Commute p a ∧ p * drazinInverse a = drazinInverse a ∧
      drazinInverse a * p = drazinInverse a := by
  have hcomm : Commute p a := hpa.trans hap.symm
  by_cases ha : IsDrazinInvertible a
  · have hcp : Commute (drazinInverse a) p := ha.commute_drazinInverse_of_commute hcomm.symm
    have hp_d : p * drazinInverse a = drazinInverse a := by
      calc p * drazinInverse a = p * (drazinInverse a * a * drazinInverse a) := by
            rw [drazinInverse_mul_self]
        _ = ((p * a) * drazinInverse a) * drazinInverse a := by
            rw [← (commute_drazinInverse a).eq]; simp only [mul_assoc]
        _ = drazinInverse a := by rw [hpa, (commute_drazinInverse a).eq, drazinInverse_mul_self]
    exact ⟨hcomm, hp_d, hcp.eq.trans hp_d⟩
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha]
    exact ⟨hcomm, mul_zero p, zero_mul p⟩

omit [StarRing R] in
private lemma peirce_lower_decomp' {p x : R} (hpx : p * x * (1 - p) = 0) :
    x = p * x * p + (1 - p) * x * p + (1 - p) * x * (1 - p) := by
  calc x = (p + (1 - p)) * x * (p + (1 - p)) := by rw [add_sub_cancel, one_mul, mul_one]
    _ = p * x * p + p * x * (1 - p) + (1 - p) * x * p + (1 - p) * x * (1 - p) := by noncomm_ring
    _ = p * x * p + (1 - p) * x * p + (1 - p) * x * (1 - p) := by rw [hpx, add_zero]

private lemma corner_coreInverse_eq {p c : R} (hp : IsStarProjection p)
    (hpc : p * c = c) (_hcp : c * p = c) (hc : IsCoreInvertible c) :
    p * coreInverse c = coreInverse c ∧ coreInverse c * p = coreInverse c := by
  obtain ⟨_, hycy, hcy_sa, _, hcy2⟩ := hc.coreInverse_eqs
  set y := coreInverse c
  have hpy : p * y = y := by
    calc p * y = p * (c * y ^ 2) := by rw [hcy2]
      _ = (p * c) * y ^ 2 := by rw [mul_assoc]
      _ = c * y ^ 2 := by rw [hpc]
      _ = y := hcy2
  have hcyp : c * y * p = c * y := by
    calc c * y * p = star (c * y) * star p := by
          rw [hcy_sa, hp.isSelfAdjoint.star_eq]
      _ = star (p * (c * y)) := (star_mul p (c * y)).symm
      _ = star ((p * c) * y) := by rw [mul_assoc]
      _ = star (c * y) := by rw [hpc]
      _ = c * y := hcy_sa
  have hyp : y * p = y := by
    calc y * p = (y * c * y) * p := by rw [hycy]
      _ = y * (c * y * p) := by simp only [mul_assoc]
      _ = y * c * y := by rw [hcyp, mul_assoc]
      _ = y := hycy
  exact ⟨hpy, hyp⟩

omit [StarRing R] in
private lemma peirce_mul_split {p : R} (hp : IsIdempotentElem p) (u v : R) :
    u * v = (u * p) * (p * v) + (u * (1 - p)) * ((1 - p) * v) := by
  calc u * v = u * (p * p + (1 - p) * (1 - p)) * v := by
        rw [hp.eq, hp.one_sub.eq, add_sub_cancel, mul_one]
    _ = (u * p) * (p * v) + (u * (1 - p)) * ((1 - p) * v) := by noncomm_ring

omit [StarRing R] in
private lemma peirce_drazinInverse_corner_zero {p a : R} (hp_idem : IsIdempotentElem p)
    (hpa : p * a * (1 - p) = 0) (hc1 : IsGroupInvertible (p * a * p))
    (hc2 : IsGroupInvertible (a * (1 - p)))
    (hzero : drazinSpectralIdempotent (a * (1 - p)) * ((1 - p) * a * p) = 0) :
    p * drazinInverse a * (1 - p) = 0 := by
  have hp1_idem : IsIdempotentElem (1 - p) := hp_idem.one_sub
  set a11 := p * a * p
  set a21 := (1 - p) * a * p
  set a22 := a * (1 - p)
  have ha22_eq : (1 - p) * a * (1 - p) = a22 := by
    calc (1 - p) * a * (1 - p) = a * (1 - p) - p * a * (1 - p) := by noncomm_ring
      _ = a22 := by rw [hpa, sub_zero]
  have ha11_p : p * a11 = a11 := by simp only [a11, ← mul_assoc, hp_idem.eq]
  have ha11_p' : a11 * p = a11 := by simp only [a11, mul_assoc, hp_idem.eq]
  have ha22_1p : (1 - p) * a22 = a22 := by rw [← ha22_eq]; simp only [← mul_assoc, hp1_idem.eq]
  have ha22_1p' : a22 * (1 - p) = a22 := by simp only [a22, mul_assoc, hp1_idem.eq]
  have hp1p0 : p * (1 - p) = 0 := hp_idem.mul_one_sub_self
  have hzero' : drazinSpectralIdempotent a22 * ((1 - p) * a * p) = 0 := hzero
  have hd_eq := drazinInverse_peirce_eq hp_idem hpa hc1
    (by rw [ha22_eq]; exact hc2) (by rw [ha22_eq, hzero', zero_mul])
  have hda_p : p * drazinInverse a11 * (1 - p) = 0 := by
    have h1 : drazinInverse a11 * p = drazinInverse a11 :=
      (peirce_diag_top ha11_p ha11_p').2.2
    rw [mul_assoc, ← h1, mul_assoc (drazinInverse a11) p, hp1p0, mul_zero, mul_zero]
  have hd2_1p : (1 - p) * drazinInverse a22 = drazinInverse a22 :=
    (peirce_diag_top ha22_1p ha22_1p').2.1
  have hp_gd : p * drazinInverse ((1 - p) * a * (1 - p)) = 0 := by
    rw [ha22_eq, ← hd2_1p, ← mul_assoc, hp1p0, zero_mul]
  have hp_dp : p * drazinSpectralIdempotent ((1 - p) * a * (1 - p)) = p := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc, ha22_eq,
      ← ha22_1p, ← mul_assoc p (1 - p), hp1p0, zero_mul, zero_mul, sub_zero]
  have hpa21 : p * ((1 - p) * a * p) = 0 := by simp only [← mul_assoc, hp1p0, zero_mul]
  have hz_part : p * ((drazinInverse ((1 - p) * a * (1 - p)) ^ 2 * a21 *
        drazinSpectralIdempotent a11 +
      drazinSpectralIdempotent ((1 - p) * a * (1 - p)) * a21 * drazinInverse a11 ^ 2 -
      drazinInverse ((1 - p) * a * (1 - p)) * a21 * drazinInverse a11) * (1 - p)) = 0 := by
    set gd22 := drazinInverse ((1 - p) * a * (1 - p))
    set dp22 := drazinSpectralIdempotent ((1 - p) * a * (1 - p))
    calc p * ((gd22 ^ 2 * a21 * drazinSpectralIdempotent a11 +
            dp22 * a21 * drazinInverse a11 ^ 2 - gd22 * a21 * drazinInverse a11) * (1 - p))
        = (p * gd22) * gd22 * a21 * drazinSpectralIdempotent a11 * (1 - p) +
            ((p * dp22) * a21 * drazinInverse a11 ^ 2 -
              (p * gd22) * a21 * drazinInverse a11) * (1 - p) := by
          rw [sq]; noncomm_ring
      _ = 0 := by
          dsimp only [a21]; rw [hp_gd, hp_dp, hpa21]; noncomm_ring
  have hp_d22 : p * drazinInverse ((1 - p) * a * (1 - p)) * (1 - p) = 0 := by
    rw [hp_gd, zero_mul]
  calc p * drazinInverse a * (1 - p)
      = p * drazinInverse a11 * (1 - p) +
          p * ((drazinInverse ((1 - p) * a * (1 - p)) ^ 2 * a21 *
              drazinSpectralIdempotent a11 +
            drazinSpectralIdempotent ((1 - p) * a * (1 - p)) * a21 * drazinInverse a11 ^ 2 -
            drazinInverse ((1 - p) * a * (1 - p)) * a21 * drazinInverse a11) * (1 - p)) +
          p * drazinInverse ((1 - p) * a * (1 - p)) * (1 - p) := by
        rw [hd_eq]; dsimp only [a11, a21]; noncomm_ring
    _ = 0 := by rw [hda_p, hz_part, hp_d22, zero_add, add_zero]

/-- Core invertibility of a block lower-triangular Peirce matrix relative to a star projection `p`.
If `p * a * (1 - p) = 0`, `p * a * p` and `a * (1 - p)` are core invertible, and
`(a * (1 - p))^π * ((1 - p) * a * p) = 0`, then `a` is core invertible and
`p * coreInverse a * (1 - p) = 0`. -/
theorem isCoreInvertible_peirce {p a : R} (hp : IsStarProjection p)
    (hpa : p * a * (1 - p) = 0) (hc1 : IsCoreInvertible (p * a * p))
    (hc2 : IsCoreInvertible (a * (1 - p)))
    (hzero : drazinSpectralIdempotent (a * (1 - p)) * ((1 - p) * a * p) = 0) :
    IsCoreInvertible a ∧ p * coreInverse a * (1 - p) = 0 := by
  have hp_idem : IsIdempotentElem p := hp.isIdempotentElem
  have hp1_idem : IsIdempotentElem (1 - p) := hp_idem.one_sub
  have hp1_star : IsStarProjection (1 - p) := hp.one_sub
  set a11 := p * a * p
  set a21 := (1 - p) * a * p
  set a22 := a * (1 - p)
  have ha22_eq : (1 - p) * a * (1 - p) = a22 := by
    calc (1 - p) * a * (1 - p) = a * (1 - p) - p * a * (1 - p) := by noncomm_ring
      _ = a22 := by rw [hpa, sub_zero]
  have ha11_p : p * a11 = a11 := by simp only [a11, ← mul_assoc, hp_idem.eq]
  have ha11_p' : a11 * p = a11 := by simp only [a11, mul_assoc, hp_idem.eq]
  have ha22_1p : (1 - p) * a22 = a22 := by rw [← ha22_eq]; simp only [← mul_assoc, hp1_idem.eq]
  have ha22_1p' : a22 * (1 - p) = a22 := by simp only [a22, mul_assoc, hp1_idem.eq]
  have ha21_1p : (1 - p) * a21 = a21 := by simp only [a21, ← mul_assoc, hp1_idem.eq]
  have ha21_p : a21 * p = a21 := by simp only [a21, mul_assoc, hp_idem.eq]
  have h1pp0 : (1 - p) * p = 0 := hp_idem.one_sub_mul_self
  have hp1p0 : p * (1 - p) = 0 := hp_idem.mul_one_sub_self
  have ha_dec : a = a11 + a21 + a22 := by rw [← ha22_eq]; exact peirce_lower_decomp' hpa
  have hgp : IsGroupInvertible a := by
    refine (isGroupInvertible_peirce_iff hp_idem hpa hc1.isGroupInvertible).mpr ⟨?_, ?_⟩
    · rw [ha22_eq]; exact hc2.isGroupInvertible
    · have hzero' : drazinSpectralIdempotent a22 * ((1 - p) * a * p) = 0 := hzero
      rw [ha22_eq, hzero', zero_mul]
  set y1 := coreInverse a11
  set y4 := coreInverse a22
  obtain ⟨hy1_p, hy1_p'⟩ := corner_coreInverse_eq hp ha11_p ha11_p' hc1
  obtain ⟨hy4_1p, hy4_1p'⟩ := corner_coreInverse_eq hp1_star ha22_1p ha22_1p' hc2
  set x := y1 - y4 * a21 * y1 + y4
  have ha11_y4 : a11 * y4 = 0 := corner_mul_zero hp1p0 ha11_p' hy4_1p
  have ha21_y4 : a21 * y4 = 0 := corner_mul_zero hp1p0 ha21_p hy4_1p
  have ha22_y1 : a22 * y1 = 0 := corner_mul_zero h1pp0 ha22_1p' hy1_p
  have h1_a22 : (1 - a22 * y4) * a22 = 0 := by
    rw [sub_mul, one_mul, hc2.coreInverse_eqs.1, sub_self]
  have h_proj_abs : (1 - a22 * y4) * drazinSpectralIdempotent a22 = 1 - a22 * y4 := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc, h1_a22, zero_mul, sub_zero]
  have h_kill_a21 : (1 - a22 * y4) * a21 = 0 := by
    rw [← h_proj_abs, mul_assoc, hzero, mul_zero]
  have hax_eq : a * x = a11 * y1 + a22 * y4 := by
    calc a * x = (a11 + a21 + a22) * (y1 - y4 * a21 * y1 + y4) := by rw [ha_dec]
      _ = a11 * y1 - (a11 * y4) * a21 * y1 + a11 * y4 +
            (a21 * y1 - (a21 * y4) * a21 * y1 + a21 * y4) +
            (a22 * y1 - a22 * y4 * a21 * y1 + a22 * y4) := by noncomm_ring
      _ = a11 * y1 + ((1 - a22 * y4) * a21) * y1 + a22 * y4 := by
          rw [ha11_y4, ha21_y4, ha22_y1]; noncomm_ring
      _ = a11 * y1 + a22 * y4 := by rw [h_kill_a21, zero_mul, add_zero]
  have hax_sa : star (a * x) = a * x := by
    rw [hax_eq, StarAddMonoid.star_add, hc1.coreInverse_eqs.2.2.1, hc2.coreInverse_eqs.2.2.1]
  have haxa : a * x * a = a := by
    have ha11y1_a21 : a11 * y1 * a21 = 0 := by
      rw [mul_assoc, corner_mul_zero hp1p0 hy1_p' ha21_1p, mul_zero]
    have ha11y1_a22 : a11 * y1 * a22 = 0 := by
      rw [mul_assoc, corner_mul_zero hp1p0 hy1_p' ha22_1p, mul_zero]
    have ha22y4_a11 : a22 * y4 * a11 = 0 := by
      rw [mul_assoc, corner_mul_zero h1pp0 hy4_1p' ha11_p, mul_zero]
    have h_a22y4_a21 : a22 * y4 * a21 = a21 := by
      have h : (1 - a22 * y4) * a21 = 0 := h_kill_a21
      rw [sub_mul, one_mul, sub_eq_zero] at h
      exact h.symm
    calc a * x * a = (a11 * y1 + a22 * y4) * (a11 + a21 + a22) := by rw [hax_eq, ← ha_dec]
      _ = a11 * y1 * a11 + a22 * y4 * a21 + a22 * y4 * a22 := by
          rw [add_mul, mul_add, mul_add, mul_add, mul_add, ha11y1_a21, ha11y1_a22, ha22y4_a11]
          abel
      _ = a11 + a21 + a22 := by
          rw [hc1.coreInverse_eqs.1, h_a22y4_a21, hc2.coreInverse_eqs.1]
      _ = a := ha_dec.symm
  have h13 : IsOneThreeInverse a x := isOneThreeInverse_iff.mpr ⟨haxa, hax_sa⟩
  have hcore : IsCoreInvertible a :=
    isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible.mpr ⟨hgp, ⟨x, h13⟩⟩
  refine ⟨hcore, ?_⟩
  rw [hcore.coreInverse_eq_drazinInverse_mul_of_isOneThreeInverse h13]
  have hp_d : p * drazinInverse a * (1 - p) = 0 :=
    peirce_drazinInverse_corner_zero hp_idem hpa hc1.isGroupInvertible hc2.isGroupInvertible hzero
  have hpx_eq : p * a * x * (1 - p) = 0 := by
    have h1 : (a11 * y1) * (1 - p) = 0 := by
      rw [mul_assoc, corner_mul_zero hp1p0 hy1_p' hp1_idem.eq, mul_zero]
    have h2 : p * (a22 * y4) = 0 := by
      rw [← mul_assoc, corner_mul_zero hp1p0 hp_idem.eq ha22_1p, zero_mul]
    calc p * a * x * (1 - p) = p * (a11 * y1 + a22 * y4) * (1 - p) := by
          rw [mul_assoc p a x, hax_eq]
      _ = p * ((a11 * y1) * (1 - p)) + (p * (a22 * y4)) * (1 - p) := by noncomm_ring
      _ = 0 := by rw [h1, h2, mul_zero, zero_mul, add_zero]
  calc p * (drazinInverse a * a * x) * (1 - p)
      = (p * drazinInverse a) * (a * x * (1 - p)) := by simp only [mul_assoc]
    _ = (p * drazinInverse a * p) * (p * a * x * (1 - p)) +
          (p * drazinInverse a * (1 - p)) * ((1 - p) * a * x * (1 - p)) := by
        rw [peirce_mul_split hp_idem (p * drazinInverse a) (a * x * (1 - p))]
        simp only [mul_assoc]
    _ = 0 := by rw [hpx_eq, hp_d, mul_zero, zero_mul, add_zero]

omit [StarRing R] in
/-- If `p` is an idempotent, `b` is group invertible, `p * b * (1 - p) = 0`, and `(1 - p) * b`
is Drazin invertible, then `b * (1 - p)` is group invertible with `(b * (1 - p)) *
(b * (1 - p))^# = b * b^# * (1 - p)` and `(b * (1 - p))^π * (1 - p) = b^π * (1 - p)`. -/
theorem isGroupInvertible_mul_one_sub_of_isStarProjection {p b : R} (hp : IsIdempotentElem p)
    (hb : IsGroupInvertible b) (hpb : p * b * (1 - p) = 0)
    (hD : IsDrazinInvertible ((1 - p) * b)) :
    IsGroupInvertible (b * (1 - p)) ∧
      (b * (1 - p)) * drazinInverse (b * (1 - p)) = b * drazinInverse b * (1 - p) ∧
      drazinSpectralIdempotent (b * (1 - p)) * (1 - p) = drazinSpectralIdempotent b * (1 - p) := by
  have hd_D : IsDrazinInvertible (b * (1 - p)) := isDrazinInvertible_mul_swap hD
  set d := b * (1 - p)
  set c := drazinInverse b * (1 - p)
  rcases isGroupInvertible_iff.mp hb with ⟨gb, hgb⟩
  have hgb_eq : gb = drazinInverse b := hgb.eq_drazinInverse
  have h1p_d : (1 - p) * (b * (1 - p)) = b * (1 - p) := by
    calc (1 - p) * (b * (1 - p)) = b * (1 - p) - p * b * (1 - p) := by noncomm_ring
      _ = b * (1 - p) := by rw [hpb, sub_zero]
  have hgb_b2 : gb * b ^ 2 = b := by
    rw [sq, ← mul_assoc, hgb.commute.symm.eq]
    simpa only [pow_one] using hgb.pow_mul_self
  have hcd2 : c * d ^ 2 = d := by
    calc c * d ^ 2 = gb * ((1 - p) * (b * (1 - p))) * (b * (1 - p)) := by
          dsimp only [c, d]; rw [← hgb_eq, sq]; simp only [mul_assoc]
      _ = gb * (b * (1 - p)) * (b * (1 - p)) := by conv_lhs => rw [h1p_d]
      _ = (gb * b) * ((1 - p) * (b * (1 - p))) := by simp only [mul_assoc]
      _ = (gb * b ^ 2) * (1 - p) := by rw [h1p_d, sq]; simp only [mul_assoc]
      _ = d := by rw [hgb_b2]
  have hpow_step : ∀ k : ℕ, c ^ k * d ^ (k + 1) = d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc c ^ (k + 1) * d ^ (k + 2)
          = c ^ k * (c * d ^ 2) * d ^ k := by
            rw [pow_succ c k, show k + 2 = 2 + k by omega, pow_add d 2 k]
            simp only [mul_assoc]
        _ = c ^ k * d ^ (k + 1) := by
            rw [hcd2, mul_assoc (c ^ k) d (d ^ k), ← pow_succ' d k]
        _ = d := ih
  rcases hd_D.exists_isDrazinInverseOf_drazinIndex with ⟨xd, hxd⟩
  set k := drazinIndex d
  have hxd_eq : xd = drazinInverse d := hxd.eq_drazinInverse
  have hdk1 : d ^ (k + 1) * drazinInverse d = d ^ k := by
    rw [← hxd_eq]; exact hxd.pow_succ_mul_eq_pow le_rfl
  have hddpi : d * (1 - d * drazinInverse d) = 0 := by
    calc d * (1 - d * drazinInverse d)
        = (c ^ k * d ^ (k + 1)) * (1 - d * drazinInverse d) := by rw [hpow_step k]
      _ = c ^ k * (d ^ (k + 1) - (d ^ (k + 1) * drazinInverse d) * d) := by
          rw [mul_assoc (c ^ k), mul_sub, mul_one, (commute_drazinInverse d).eq,
            ← mul_assoc (d ^ (k + 1))]
      _ = 0 := by rw [hdk1, ← pow_succ d k, sub_self, mul_zero]
  have hd_gp : IsGroupInvertible d := by
    refine ⟨drazinInverse d, isDrazinInverseOf_iff_pow_succ_mul.mpr
      ⟨commute_drazinInverse d, drazinInverse_mul_self d, ?_⟩⟩
    rw [pow_one, sq, mul_assoc]
    exact (sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hddpi)).symm
  have hmul : d * drazinInverse d = b * drazinInverse b * (1 - p) :=
    mul_one_sub_drazinInverse hb hpb hd_gp
  refine ⟨hd_gp, hmul, ?_⟩
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, sub_mul, sub_mul, one_mul,
    hmul, mul_assoc, hp.one_sub.eq]

/-- Under the same assumptions as `isGroupInvertible_mul_one_sub_of_isStarProjection`, if `p` is a
star projection, `b` is core invertible, and `(b * (1 - p))^π * ((1 - p) * b * p) = 0`, then
`b * (1 - p)` is core invertible. -/
theorem isCoreInvertible_mul_one_sub_of_isStarProjection {p b : R} (hp : IsStarProjection p)
    (hb : IsCoreInvertible b) (hpb : p * b * (1 - p) = 0)
    (hD : IsDrazinInvertible ((1 - p) * b))
    (hzero : drazinSpectralIdempotent (b * (1 - p)) * ((1 - p) * b * p) = 0) :
    IsCoreInvertible (b * (1 - p)) := by
  have hgp := isGroupInvertible_mul_one_sub_of_isStarProjection hp.isIdempotentElem
    hb.isGroupInvertible hpb hD
  refine isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible.mpr ⟨hgp.1, ?_⟩
  rw [isOneThreeInvertible_iff_span_left_eq_span_star_mul_self]
  refine le_antisymm ?_ (span_singleton_left_le_iff.mpr ⟨star (b * (1 - p)), rfl⟩)
  rw [span_singleton_left_le_iff]
  set d := b * (1 - p)
  set b3 := (1 - p) * b * p
  have hdgd : d * drazinInverse d * b3 = b3 := by
    have h := hzero
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul] at h
    exact (sub_eq_zero.mp h).symm
  set r := drazinInverse d * b3
  have hb3_eq : b3 = d * r := by
    calc b3 = d * drazinInverse d * b3 := hdgd.symm
      _ = d * r := by simp only [r, mul_assoc]
  have hb_span :=
    isOneThreeInvertible_iff_span_left_eq_span_star_mul_self.mp hb.isOneThreeInvertible
  obtain ⟨y, hy⟩ := span_singleton_left_le_iff.mp hb_span.le
  have h1p_d : (1 - p) * d = d := by
    calc (1 - p) * (b * (1 - p)) = b * (1 - p) - p * b * (1 - p) := by noncomm_ring
      _ = d := by rw [hpb, sub_zero]
  have hstar_1p : star (1 - p) = 1 - p := hp.one_sub.isSelfAdjoint.star_eq
  have hstar_p : star p = p := hp.isSelfAdjoint.star_eq
  have hstar_b3 : star b3 = p * star b * (1 - p) := by
    simp only [b3, star_mul, hstar_p, hstar_1p, mul_assoc]
  have hstar_d : star d = (1 - p) * star b := by simp only [d, star_mul, hstar_1p]
  have hstar_b_mul_d : star b * d = star b3 * d + star d * d := by
    calc star b * d = (p + (1 - p)) * star b * d := by rw [add_sub_cancel, one_mul]
      _ = p * star b * ((1 - p) * d) + (1 - p) * star b * d := by
          rw [add_mul, add_mul, h1p_d]
      _ = star b3 * d + star d * d := by rw [hstar_b3, hstar_d]; simp only [mul_assoc]
  have hd_eq : d = ((1 - p) * y * (star r + 1)) * (star d * d) := by
    have h_starr : star b3 * d = star r * (star d * d) := by rw [hb3_eq, star_mul, mul_assoc]
    calc d = (1 - p) * b * (1 - p) := by rw [mul_assoc]; exact h1p_d.symm
      _ = (1 - p) * (y * (star b * b)) * (1 - p) := by rw [← hy]
      _ = (1 - p) * y * (star b * d) := by simp only [d, mul_assoc]
      _ = (1 - p) * y * (star r * (star d * d) + star d * d) := by rw [hstar_b_mul_d, h_starr]
      _ = ((1 - p) * y * (star r + 1)) * (star d * d) := by noncomm_ring
  exact ⟨(1 - p) * y * (star r + 1), hd_eq⟩

/-- Corner core-inverse identity: if `p` is a star projection and `a` is core invertible with
`p * a * (1 - p) = 0` and `p * a^{#⃝} * (1 - p) = 0`, then `p * a * p` is core invertible with
`(p * a * p)^{#⃝} = p * a^{#⃝} * p`. -/
theorem isCoreInvertible_peirce_top {p a : R} (hp : IsStarProjection p)
    (hpa : p * a * (1 - p) = 0) (hc : IsCoreInvertible a)
    (hpa_c : p * coreInverse a * (1 - p) = 0) :
    IsCoreInvertible (p * a * p) ∧
      coreInverse (p * a * p) = p * coreInverse a * p := by
  set y := coreInverse a
  set w := p * a * p
  set x1 := p * y * p
  have hpa_eq : p * a * p = p * a := by
    calc p * a * p = p * a - p * a * (1 - p) := by noncomm_ring
      _ = p * a := by rw [hpa, sub_zero]
  have hpy_eq : p * y * p = p * y := by
    calc p * y * p = p * y - p * y * (1 - p) := by noncomm_ring
      _ = p * y := by rw [hpa_c, sub_zero]
  obtain ⟨_, _, hay_sa, hya2, hay2⟩ := hc.coreInverse_eqs
  have hwx1 : w * x1 = p * (a * y) * p := by
    calc w * x1 = (p * a) * (p * y * p) := by dsimp only [w, x1]; rw [hpa_eq]
      _ = (p * a * p) * y * p := by simp only [mul_assoc]
      _ = (p * a) * y * p := by rw [hpa_eq]
      _ = p * (a * y) * p := by simp only [mul_assoc]
  have hx1w : x1 * w = p * (y * a) * p := by
    calc x1 * w = (p * y) * (p * a * p) := by dsimp only [w, x1]; rw [hpy_eq]
      _ = (p * y * p) * a * p := by simp only [mul_assoc]
      _ = (p * y) * a * p := by rw [hpy_eq]
      _ = p * (y * a) * p := by simp only [mul_assoc]
  have h1 : star (w * x1) = w * x1 := by
    rw [hwx1, star_mul, star_mul, hp.isSelfAdjoint.star_eq, hay_sa, ← mul_assoc]
  have hpay_p : p * (a * y) * p = p * (a * y) := by
    have h0 : p * (a * y) * (1 - p) = 0 := by
      calc p * (a * y) * (1 - p) = (p * a * p) * (y * (1 - p)) := by
            rw [hpa_eq]; simp only [mul_assoc]
        _ = p * a * (p * y * (1 - p)) := by simp only [mul_assoc]
        _ = 0 := by rw [hpa_c, mul_zero]
    calc p * (a * y) * p = p * (a * y) - p * (a * y) * (1 - p) := by noncomm_ring
      _ = p * (a * y) := by rw [h0, sub_zero]
  have hpya_p : p * (y * a) * p = p * (y * a) := by
    have h0 : p * (y * a) * (1 - p) = 0 := by
      calc p * (y * a) * (1 - p) = (p * y * p) * (a * (1 - p)) := by
            rw [hpy_eq]; simp only [mul_assoc]
        _ = p * y * (p * a * (1 - p)) := by simp only [mul_assoc]
        _ = 0 := by rw [hpa, mul_zero]
    calc p * (y * a) * p = p * (y * a) - p * (y * a) * (1 - p) := by noncomm_ring
      _ = p * (y * a) := by rw [h0, sub_zero]
  have h2 : x1 * w ^ 2 = w := by
    calc x1 * w ^ 2 = (x1 * w) * w := by rw [sq, ← mul_assoc]
      _ = (p * (y * a)) * (p * a * p) := by rw [hx1w, hpya_p]
      _ = (p * (y * a) * p) * a * p := by simp only [mul_assoc]
      _ = (p * (y * a)) * a * p := by rw [hpya_p]
      _ = p * (y * a ^ 2) * p := by simp only [sq, mul_assoc]
      _ = w := by rw [hya2]
  have h3 : w * x1 ^ 2 = x1 := by
    calc w * x1 ^ 2 = (w * x1) * x1 := by rw [sq, ← mul_assoc]
      _ = (p * (a * y)) * (p * y * p) := by rw [hwx1, hpay_p]
      _ = (p * (a * y) * p) * y * p := by simp only [mul_assoc]
      _ = (p * (a * y)) * y * p := by rw [hpay_p]
      _ = p * (a * y ^ 2) * p := by simp only [sq, mul_assoc]
      _ = x1 := by rw [hay2]
  have hcore : IsCoreInverseOf w x1 := isCoreInverseOf_iff_three_eqs.mpr ⟨h1, h2, h3⟩
  exact ⟨hcore.isCoreInvertible, hcore.eq_coreInverse.symm⟩

private lemma spectral_mul_add_corner_zero {a b x : R}
    (ha : IsEP a) (hb : IsCoreInvertible b)
    (hD : IsDrazinInvertible (drazinSpectralIdempotent a * b))
    (h0 : a * b * drazinSpectralIdempotent a = 0)
    (hc : IsCoreInvertible (a + b)) (hca : a * x * drazinSpectralIdempotent a = 0)
    (hx : x = coreInverse (a + b)) :
    drazinSpectralIdempotent b * drazinSpectralIdempotent a * b = 0 := by
  set p := a * drazinInverse a
  have hp_star : IsStarProjection p := ha.isStarProjection_mul_drazinInverse
  have hp_idem : IsIdempotentElem p := hp_star.isIdempotentElem
  have h1mp : 1 - p = drazinSpectralIdempotent a := (drazinSpectralIdempotent_def a).symm
  have h1p_a : (1 - p) * a = 0 := by rw [h1mp]; exact ha.drazinSpectralIdempotent_mul_eq_zero
  have ha_1p : a * (1 - p) = 0 := by rw [h1mp]; exact ha.mul_drazinSpectralIdempotent
  have hpb1p : p * b * (1 - p) = 0 := by
    calc p * b * (1 - p) = drazinInverse a * (a * b * drazinSpectralIdempotent a) := by
          dsimp only [p]; rw [h1mp, (commute_drazinInverse a).eq]; simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  have hgp_b4 := isGroupInvertible_mul_one_sub_of_isStarProjection hp_idem
    hb.isGroupInvertible hpb1p (by rw [h1mp]; exact hD)
  have hp_ab_1p : p * (a + b) * (1 - p) = 0 := by
    rw [mul_add, add_mul, mul_assoc p a, ha_1p, mul_zero, zero_add, hpb1p]
  have hb4_eq : (a + b) * (1 - p) = b * (1 - p) := by rw [add_mul, ha_1p, zero_add]
  have hb4_eq' : (1 - p) * (a + b) * (1 - p) = b * (1 - p) := by
    calc (1 - p) * (a + b) * (1 - p) = (a + b) * (1 - p) - p * (a + b) * (1 - p) := by
          noncomm_ring
      _ = b * (1 - p) := by rw [hp_ab_1p, sub_zero, hb4_eq]
  have hb3_eq : (1 - p) * (a + b) * p = (1 - p) * b * p := by
    rw [mul_add, add_mul, h1p_a, zero_mul, zero_add]
  have hpx_c : p * x * (1 - p) = 0 := by
    calc p * x * (1 - p)
        = drazinInverse a * (a * x * drazinSpectralIdempotent a) := by
          dsimp only [p]; rw [h1mp, (commute_drazinInverse a).eq]; simp only [mul_assoc]
      _ = 0 := by rw [hca, mul_zero]
  set x3 := (1 - p) * x * p
  set x4 := (1 - p) * x * (1 - p)
  set b3 := (1 - p) * b * p
  set b4 := b * (1 - p)
  have h_ab_x_sa : star ((a + b) * x) = (a + b) * x := by rw [hx]; exact hc.coreInverse_eqs.2.2.1
  have h_ab_x_ab : (a + b) * x * (a + b) = a + b := by rw [hx]; exact hc.coreInverse_eqs.1
  have h1p_ax_p : (1 - p) * ((a + b) * x) * p = 0 := by
    have hp_ax_1p : p * ((a + b) * x) * (1 - p) = 0 := by
      calc p * ((a + b) * x) * (1 - p)
          = (p * (a + b)) * (x * (1 - p)) := by simp only [mul_assoc]
        _ = (p * (a + b) * p) * (p * x * (1 - p)) +
              (p * (a + b) * (1 - p)) * ((1 - p) * x * (1 - p)) := by
            rw [peirce_mul_split hp_idem (p * (a + b)) (x * (1 - p))]; simp only [mul_assoc]
        _ = 0 := by rw [hpx_c, hp_ab_1p, mul_zero, zero_mul, add_zero]
    have hstar := congrArg star hp_ax_1p
    rw [star_zero, star_mul, star_mul, hp_star.one_sub.isSelfAdjoint.star_eq,
      hp_star.isSelfAdjoint.star_eq, h_ab_x_sa, ← mul_assoc] at hstar
    exact hstar
  have hb3_eq_b4x4b3 : b3 = b4 * x4 * b3 := by
    have h_eq1 : (1 - p) * ((a + b) * x) * p = b3 * (p * x * p) + b4 * x3 := by
      calc (1 - p) * ((a + b) * x) * p
          = ((1 - p) * (a + b)) * (x * p) := by simp only [mul_assoc]
        _ = ((1 - p) * (a + b) * p) * (p * x * p) +
              ((1 - p) * (a + b) * (1 - p)) * ((1 - p) * x * p) := by
            rw [peirce_mul_split hp_idem ((1 - p) * (a + b)) (x * p)]; simp only [mul_assoc]
        _ = b3 * (p * x * p) + b4 * x3 := by rw [hb3_eq, hb4_eq']
    have h_zero1 : b3 * (p * x * p) + b4 * x3 = 0 := h_eq1.symm.trans h1p_ax_p
    have hx1p : (1 - p) * (x * (a + b)) * p = x3 * (p * (a + b) * p) + x4 * b3 := by
      calc (1 - p) * (x * (a + b)) * p
          = ((1 - p) * x) * ((a + b) * p) := by simp only [mul_assoc]
        _ = ((1 - p) * x * p) * (p * (a + b) * p) +
              ((1 - p) * x * (1 - p)) * ((1 - p) * (a + b) * p) := by
            rw [peirce_mul_split hp_idem ((1 - p) * x) ((a + b) * p)]; simp only [mul_assoc]
        _ = x3 * (p * (a + b) * p) + x4 * b3 := by rw [hb3_eq]
    have hpxab : p * (x * (a + b)) * p = (p * x * p) * (p * (a + b) * p) := by
      calc p * (x * (a + b)) * p = (p * x) * ((a + b) * p) := by simp only [mul_assoc]
        _ = (p * x * p) * (p * (a + b) * p) +
              (p * x * (1 - p)) * ((1 - p) * (a + b) * p) := by
            rw [peirce_mul_split hp_idem (p * x) ((a + b) * p)]; simp only [mul_assoc]
        _ = (p * x * p) * (p * (a + b) * p) := by rw [hpx_c, zero_mul, add_zero]
    have h_b3_eq : b3 = (b3 * (p * x * p) + b4 * x3) * (p * (a + b) * p) + b4 * x4 * b3 := by
      calc b3 = (1 - p) * (a + b) * p := hb3_eq.symm
        _ = (1 - p) * ((a + b) * x * (a + b)) * p := by rw [h_ab_x_ab]
        _ = ((1 - p) * (a + b)) * (x * (a + b) * p) := by simp only [mul_assoc]
        _ = ((1 - p) * (a + b) * p) * (p * (x * (a + b)) * p) +
              ((1 - p) * (a + b) * (1 - p)) * ((1 - p) * (x * (a + b)) * p) := by
            rw [peirce_mul_split hp_idem ((1 - p) * (a + b)) (x * (a + b) * p)]
            simp only [mul_assoc]
        _ = b3 * ((p * x * p) * (p * (a + b) * p)) +
              b4 * (x3 * (p * (a + b) * p) + x4 * b3) := by
            rw [hb3_eq, hb4_eq', hpxab, hx1p]
        _ = (b3 * (p * x * p) + b4 * x3) * (p * (a + b) * p) + b4 * x4 * b3 := by noncomm_ring
    rwa [h_zero1, zero_mul, zero_add] at h_b3_eq
  have hb4pi_b3 : drazinSpectralIdempotent b4 * b3 = 0 := by
    calc drazinSpectralIdempotent b4 * b3
        = drazinSpectralIdempotent b4 * (b4 * x4 * b3) := by rw [← hb3_eq_b4x4b3]
      _ = ((drazinSpectralIdempotent b4 * b4) * x4) * b3 := by simp only [mul_assoc]
      _ = 0 := by
          have h : drazinSpectralIdempotent b4 * b4 = 0 := by
            rcases isGroupInvertible_iff.mp hgp_b4.1 with ⟨g4, hg4⟩
            have hb4g4 : b4 * drazinInverse b4 * b4 = b4 := by
              rw [← hg4.eq_drazinInverse]; simpa only [pow_one] using hg4.pow_mul_self
            rw [drazinSpectralIdempotent_def, sub_mul, one_mul,
              (commute_drazinInverse b4).eq, ← (commute_drazinInverse b4).eq, hb4g4, sub_self]
          rw [h, zero_mul, zero_mul]
  have hbp_p : drazinSpectralIdempotent b * (1 - p) * b * p = 0 := by
    calc drazinSpectralIdempotent b * (1 - p) * b * p
        = drazinSpectralIdempotent b * ((1 - p) * (1 - p) * (b * p)) := by
          rw [hp_idem.one_sub.eq]; simp only [mul_assoc]
      _ = (drazinSpectralIdempotent b * (1 - p)) * b3 := by
          dsimp only [b3]; simp only [mul_assoc]
      _ = (drazinSpectralIdempotent b4 * (1 - p)) * b3 := by rw [hgp_b4.2.2]
      _ = drazinSpectralIdempotent b4 * ((1 - p) * (1 - p) * (b * p)) := by
          dsimp only [b3]; simp only [mul_assoc]
      _ = drazinSpectralIdempotent b4 * b3 := by
          rw [hp_idem.one_sub.eq]; dsimp only [b3]; simp only [mul_assoc]
      _ = 0 := hb4pi_b3
  have hbp_1p : drazinSpectralIdempotent b * (1 - p) * b * (1 - p) = 0 := by
    have h1 : (1 - p) * b * (1 - p) = b * (1 - p) - p * b * (1 - p) := by noncomm_ring
    calc drazinSpectralIdempotent b * (1 - p) * b * (1 - p)
        = drazinSpectralIdempotent b * ((1 - p) * b * (1 - p)) := by simp only [mul_assoc]
      _ = drazinSpectralIdempotent b * b * (1 - p) -
            drazinSpectralIdempotent b * (p * b * (1 - p)) := by
          rw [h1, mul_sub]; simp only [mul_assoc]
      _ = 0 := by
          have hbb : drazinSpectralIdempotent b * b = 0 := by
            rcases isGroupInvertible_iff.mp hb.isGroupInvertible with ⟨gb, hgb⟩
            have hbgb : b * drazinInverse b * b = b := by
              rw [← hgb.eq_drazinInverse]; simpa only [pow_one] using hgb.pow_mul_self
            rw [drazinSpectralIdempotent_def, sub_mul, one_mul,
              (commute_drazinInverse b).eq, ← (commute_drazinInverse b).eq, hbgb, sub_self]
          rw [hbb, zero_mul, hpb1p, mul_zero, sub_zero]
  calc drazinSpectralIdempotent b * drazinSpectralIdempotent a * b
      = drazinSpectralIdempotent b * (1 - p) * b * (p + (1 - p)) := by
        rw [← h1mp, add_sub_cancel, mul_one]
    _ = drazinSpectralIdempotent b * (1 - p) * b * p +
          drazinSpectralIdempotent b * (1 - p) * b * (1 - p) := by rw [mul_add]
    _ = 0 := by rw [hbp_p, hbp_1p, add_zero]

/-- Additive corner equivalence in a unital `StarRing`: if `a` is EP, `b` is core invertible,
`a^π * b` is Drazin invertible, and `a * b * a^π = 0`, then `(a + b ∈ R^{#⃝} ∧ a * (a + b)^{#⃝} *
a^π = 0)` is equivalent to `(a * (1 + a^# * b) ∈ R^{#⃝} ∧ b^π * a^π * b = 0)`. -/
theorem isCoreInvertible_add_iff_of_isEP_isCoreInvertible {a b : R}
    (ha : IsEP a) (hb : IsCoreInvertible b)
    (hD : IsDrazinInvertible (drazinSpectralIdempotent a * b))
    (h0 : a * b * drazinSpectralIdempotent a = 0) :
    (IsCoreInvertible (a + b) ∧
        a * coreInverse (a + b) * drazinSpectralIdempotent a = 0) ↔
      (IsCoreInvertible (a * (1 + drazinInverse a * b)) ∧
        drazinSpectralIdempotent b * drazinSpectralIdempotent a * b = 0) := by
  set p := a * drazinInverse a
  have hp_star : IsStarProjection p := ha.isStarProjection_mul_drazinInverse
  have hp_idem : IsIdempotentElem p := hp_star.isIdempotentElem
  have h1mp : 1 - p = drazinSpectralIdempotent a := (drazinSpectralIdempotent_def a).symm
  have hpa_eq : p * a = a := by
    have had := ha.isDrazinInverseOf_drazinInverse
    simpa only [p, pow_one] using had.pow_mul_self
  have hap_eq : a * p = a := by
    dsimp only [p]
    rw [(commute_drazinInverse a).eq, ← mul_assoc]
    exact hpa_eq
  have h1p_a : (1 - p) * a = 0 := by rw [h1mp]; exact ha.drazinSpectralIdempotent_mul_eq_zero
  have ha_1p : a * (1 - p) = 0 := by rw [h1mp]; exact ha.mul_drazinSpectralIdempotent
  have hpb1p : p * b * (1 - p) = 0 := by
    calc p * b * (1 - p) = drazinInverse a * (a * b * drazinSpectralIdempotent a) := by
          dsimp only [p]; rw [h1mp, (commute_drazinInverse a).eq]; simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  have hgp_b4 := isGroupInvertible_mul_one_sub_of_isStarProjection hp_idem
    hb.isGroupInvertible hpb1p (by rw [h1mp]; exact hD)
  have hp_ab_1p : p * (a + b) * (1 - p) = 0 := by
    rw [mul_add, add_mul, mul_assoc p a, ha_1p, mul_zero, zero_add, hpb1p]
  have hw_eq : p * (a + b) * p = a * (1 + drazinInverse a * b) := by
    calc p * (a + b) * p = p * a * p + p * b * p := by noncomm_ring
      _ = a + p * b := by
          have hpbp : p * b * p = p * b := by
            calc p * b * p = p * b - p * b * (1 - p) := by noncomm_ring
              _ = p * b := by rw [hpb1p, sub_zero]
          rw [hpa_eq, hap_eq, hpbp]
      _ = a * (1 + drazinInverse a * b) := by
          dsimp only [p]; rw [mul_add, mul_one, mul_assoc]
  have hb4_eq : (a + b) * (1 - p) = b * (1 - p) := by rw [add_mul, ha_1p, zero_add]
  have hb3_eq : (1 - p) * (a + b) * p = (1 - p) * b * p := by
    rw [mul_add, add_mul, h1p_a, zero_mul, zero_add]
  refine ⟨fun ⟨hc, hca⟩ ↦ ?_, fun ⟨hw_c, hbp⟩ ↦ ?_⟩
  · have hpx_c : p * coreInverse (a + b) * (1 - p) = 0 := by
      calc p * coreInverse (a + b) * (1 - p)
          = drazinInverse a * (a * coreInverse (a + b) * drazinSpectralIdempotent a) := by
            dsimp only [p]; rw [h1mp, (commute_drazinInverse a).eq]; simp only [mul_assoc]
        _ = 0 := by rw [hca, mul_zero]
    have hw_c : IsCoreInvertible (a * (1 + drazinInverse a * b)) := by
      rw [← hw_eq]
      exact (isCoreInvertible_peirce_top hp_star hp_ab_1p hc hpx_c).1
    exact ⟨hw_c, spectral_mul_add_corner_zero ha hb hD h0 hc hca rfl⟩
  · have hb4pi_b3 : drazinSpectralIdempotent ((a + b) * (1 - p)) * ((1 - p) * (a + b) * p) = 0 := by
      rw [hb4_eq, hb3_eq]
      calc drazinSpectralIdempotent (b * (1 - p)) * ((1 - p) * b * p)
          = (drazinSpectralIdempotent (b * (1 - p)) * (1 - p)) * b * p := by
            simp only [mul_assoc]
        _ = (drazinSpectralIdempotent b * (1 - p)) * b * p := by rw [hgp_b4.2.2]
        _ = (drazinSpectralIdempotent b * drazinSpectralIdempotent a * b) * p := by rw [h1mp]
        _ = 0 := by rw [hbp, zero_mul]
    have hb4_c : IsCoreInvertible ((a + b) * (1 - p)) := by
      rw [hb4_eq]
      refine isCoreInvertible_mul_one_sub_of_isStarProjection hp_star hb hpb1p
        (by rw [h1mp]; exact hD) ?_
      rw [← hb4_eq, ← hb3_eq]; exact hb4pi_b3
    have hres := isCoreInvertible_peirce hp_star hp_ab_1p (by rwa [hw_eq]) hb4_c hb4pi_b3
    refine ⟨hres.1, ?_⟩
    calc a * coreInverse (a + b) * drazinSpectralIdempotent a
        = (a * p) * coreInverse (a + b) * (1 - p) := by rw [hap_eq, h1mp]
      _ = a * (p * coreInverse (a + b) * (1 - p)) := by simp only [mul_assoc]
      _ = 0 := by rw [hres.2, mul_zero]

/-- Corner core-inverse formula: when `a` is EP, `a + b` is core invertible, and
`a * (a + b)^{#⃝} * a^π = 0`, we have `(a * (1 + a^# * b))^{#⃝} = a * a^# * (a + b)^{#⃝} *
(a * a^#)`. -/
theorem coreInverse_mul_one_add_eq {a b : R} (ha : IsEP a)
    (h0 : a * b * drazinSpectralIdempotent a = 0)
    (hc : IsCoreInvertible (a + b))
    (hca : a * coreInverse (a + b) * drazinSpectralIdempotent a = 0) :
    coreInverse (a * (1 + drazinInverse a * b)) =
      (a * drazinInverse a) * coreInverse (a + b) * (a * drazinInverse a) := by
  set p := a * drazinInverse a
  have hp_star : IsStarProjection p := ha.isStarProjection_mul_drazinInverse
  have h1mp : 1 - p = drazinSpectralIdempotent a := (drazinSpectralIdempotent_def a).symm
  have hpa_eq : p * a = a := by
    simpa only [p, pow_one] using ha.isDrazinInverseOf_drazinInverse.pow_mul_self
  have hap_eq : a * p = a := by
    dsimp only [p]; rw [(commute_drazinInverse a).eq, ← mul_assoc]; exact hpa_eq
  have hpb1p : p * b * (1 - p) = 0 := by
    calc p * b * (1 - p) = drazinInverse a * (a * b * drazinSpectralIdempotent a) := by
          dsimp only [p]; rw [h1mp, (commute_drazinInverse a).eq]; simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  have hw_eq : p * (a + b) * p = a * (1 + drazinInverse a * b) := by
    calc p * (a + b) * p = p * a * p + p * b * p := by noncomm_ring
      _ = a + p * b := by
          have hpbp : p * b * p = p * b := by
            calc p * b * p = p * b - p * b * (1 - p) := by noncomm_ring
              _ = p * b := by rw [hpb1p, sub_zero]
          rw [hpa_eq, hap_eq, hpbp]
      _ = a * (1 + drazinInverse a * b) := by dsimp only [p]; rw [mul_add, mul_one, mul_assoc]
  have hp_ab_1p : p * (a + b) * (1 - p) = 0 := by
    have ha_1p : a * (1 - p) = 0 := by rw [h1mp]; exact ha.mul_drazinSpectralIdempotent
    rw [mul_add, add_mul, mul_assoc p a, ha_1p, mul_zero, zero_add, hpb1p]
  have hpx_c : p * coreInverse (a + b) * (1 - p) = 0 := by
    calc p * coreInverse (a + b) * (1 - p)
        = drazinInverse a * (a * coreInverse (a + b) * drazinSpectralIdempotent a) := by
          dsimp only [p]; rw [h1mp, (commute_drazinInverse a).eq]; simp only [mul_assoc]
      _ = 0 := by rw [hca, mul_zero]
  rw [← hw_eq]
  exact (isCoreInvertible_peirce_top hp_star hp_ab_1p hc hpx_c).2

/-- Double-commutant theorem for core inverses: if `c` is core invertible and `y` commutes with
both `c` and `star c`, then `y` commutes with `coreInverse c`. -/
theorem commute_coreInverse_of_commute {c y : R} (hc : IsCoreInvertible c)
    (hcy : Commute c y) (hcsy : Commute (star c) y) :
    Commute (coreInverse c) y := by
  set x := coreInverse c
  obtain ⟨hcxc, hxcx, hcx_sa, hxc2, _⟩ := hc.coreInverse_eqs
  have hgp : IsGroupInvertible c := hc.isGroupInvertible
  have hcd_comm : Commute (drazinInverse c) y :=
    hgp.isDrazinInvertible.commute_drazinInverse_of_commute hcy
  have h1cx_y_cx : (1 - c * x) * y * (c * x) = 0 := by
    have h1cx_c : (1 - c * x) * c = 0 := by rw [sub_mul, one_mul, hcxc, sub_self]
    calc (1 - c * x) * y * (c * x) = (1 - c * x) * (y * c) * x := by simp only [mul_assoc]
      _ = (1 - c * x) * (c * y) * x := by rw [hcy.symm.eq]
      _ = ((1 - c * x) * c) * y * x := by simp only [mul_assoc]
      _ = 0 := by rw [h1cx_c, zero_mul, zero_mul]
  have hcx_y_1cx : (c * x) * y * (1 - c * x) = 0 := by
    have hc_sy : Commute c (star y) := by
      simpa only [Commute, SemiconjBy, star_mul, star_star] using (congrArg star hcsy.eq).symm
    have h1cx_c : (1 - c * x) * c = 0 := by rw [sub_mul, one_mul, hcxc, sub_self]
    have hst : (1 - c * x) * star y * (c * x) = 0 := by
      calc (1 - c * x) * star y * (c * x)
          = (1 - c * x) * (star y * c) * x := by simp only [mul_assoc]
        _ = ((1 - c * x) * c) * star y * x := by rw [hc_sy.symm.eq]; simp only [mul_assoc]
        _ = 0 := by rw [h1cx_c, zero_mul, zero_mul]
    have h1cx_sa : star (1 - c * x) = 1 - c * x := by rw [star_sub, star_one, hcx_sa]
    calc (c * x) * y * (1 - c * x)
        = star (c * x) * star (star y) * star (1 - c * x) := by rw [hcx_sa, star_star, h1cx_sa]
      _ = star ((1 - c * x) * star y * (c * x)) := by simp only [star_mul, mul_assoc]
      _ = 0 := by rw [hst, star_zero]
  have hcx_comm : Commute (c * x) y := by
    have hy_left : y * (c * x) = (c * x) * y * (c * x) := by
      calc y * (c * x) = ((c * x) + (1 - c * x)) * y * (c * x) := by rw [add_sub_cancel, one_mul]
        _ = (c * x) * y * (c * x) := by rw [add_mul, add_mul, h1cx_y_cx, add_zero]
    have hy_right : (c * x) * y = (c * x) * y * (c * x) := by
      calc (c * x) * y = (c * x) * y * ((c * x) + (1 - c * x)) := by rw [add_sub_cancel, mul_one]
        _ = (c * x) * y * (c * x) := by rw [mul_add, hcx_y_1cx, add_zero]
    exact hy_right.trans hy_left.symm
  have hx_fac : x = drazinInverse c * (c * x) := by
    have hxc : x * c = drazinInverse c * c := by
      rw [hc.drazinInverse_eq_coreInverse_sq_mul]
      calc x * c = x * (x * c ^ 2) := by rw [hxc2]
        _ = x ^ 2 * c * c := by simp only [sq, mul_assoc]
    calc x = (x * c) * x := hxcx.symm
      _ = drazinInverse c * (c * x) := by rw [hxc, mul_assoc]
  rw [hx_fac]
  exact hcd_comm.mul_left hcx_comm

/-- If `x` is core invertible and `IsUnit (2 : R)`, then `(2 : R) * x` is core invertible. -/
theorem isCoreInvertible_two_mul {x : R} (hx : IsCoreInvertible x) (h2 : IsUnit (2 : R)) :
    IsCoreInvertible ((2 : R) * x) := by
  rcases h2 with ⟨u, hu⟩
  set y := coreInverse x
  obtain ⟨_, _, hxy_sa, hyx2, hxy2⟩ := hx.coreInverse_eqs
  have h2_comm (z : R) : (2 : R) * z = z * (2 : R) := by rw [_root_.two_mul, _root_.mul_two]
  have huinv_comm (z : R) : (↑u⁻¹ : R) * z = z * (↑u⁻¹ : R) := by
    calc (↑u⁻¹ : R) * z
        = (↑u⁻¹ : R) * (z * ((u : R) * (↑u⁻¹ : R))) := by rw [Units.mul_inv, mul_one]
      _ = (↑u⁻¹ : R) * (((2 : R) * z) * (↑u⁻¹ : R)) := by rw [← mul_assoc z, hu, ← h2_comm z]
      _ = z * (↑u⁻¹ : R) := by rw [← mul_assoc, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
  have h2_inv : (2 : R) * (↑u⁻¹ : R) = 1 := by rw [← hu, Units.mul_inv]
  refine ⟨(↑u⁻¹ : R) * y, isCoreInverseOf_iff_three_eqs.mpr ⟨?_, ?_, ?_⟩⟩
  · have hprod : ((2 : R) * x) * ((↑u⁻¹ : R) * y) = x * y := by
      rw [mul_assoc (2 : R) x, ← mul_assoc x (↑u⁻¹ : R) y, ← huinv_comm x,
        ← mul_assoc (2 : R) (↑u⁻¹ * x) y, ← mul_assoc (2 : R) (↑u⁻¹ : R) x, h2_inv, one_mul]
    rw [hprod, hxy_sa]
  · have h2x_sq : ((2 : R) * x) ^ 2 = (2 : R) * (2 : R) * x ^ 2 := by
      rw [sq, mul_assoc (2 : R) x, ← mul_assoc x (2 : R) x, ← h2_comm x, sq]; simp only [mul_assoc]
    calc ((↑u⁻¹ : R) * y) * ((2 : R) * x) ^ 2
        = ((↑u⁻¹ : R) * (2 : R)) * (y * (2 : R)) * x ^ 2 := by
          rw [h2x_sq]; simp only [← mul_assoc]
          rw [mul_assoc (↑u⁻¹ : R) y 2, ← h2_comm y, ← mul_assoc (↑u⁻¹ : R) 2 y,
            mul_assoc ((↑u⁻¹ : R) * 2) y 2]
      _ = ((↑u⁻¹ : R) * (2 : R)) * (2 : R) * (y * x ^ 2) := by
          rw [← h2_comm y, ← mul_assoc ((↑u⁻¹ : R) * 2) 2 y, mul_assoc]
      _ = (2 : R) * x := by rw [← hu, Units.inv_mul, one_mul, hu, hyx2]
  · have huy_sq : ((↑u⁻¹ : R) * y) ^ 2 = (↑u⁻¹ : R) * (↑u⁻¹ : R) * y ^ 2 := by
      rw [sq, mul_assoc (↑u⁻¹ : R) y, ← mul_assoc y (↑u⁻¹ : R) y, ← huinv_comm y, sq]
      simp only [mul_assoc]
    calc ((2 : R) * x) * ((↑u⁻¹ : R) * y) ^ 2
        = ((2 : R) * (↑u⁻¹ : R)) * (x * (↑u⁻¹ : R)) * y ^ 2 := by
          rw [huy_sq]; simp only [← mul_assoc]
          rw [mul_assoc (2 : R) x (↑u⁻¹ : R), ← huinv_comm x, ← mul_assoc (2 : R) (↑u⁻¹ : R) x,
            mul_assoc ((2 : R) * (↑u⁻¹ : R)) x (↑u⁻¹ : R)]
      _ = ((2 : R) * (↑u⁻¹ : R)) * (↑u⁻¹ : R) * (x * y ^ 2) := by
          rw [← huinv_comm x, ← mul_assoc ((2 : R) * (↑u⁻¹ : R)) (↑u⁻¹ : R) x, mul_assoc]
      _ = (↑u⁻¹ : R) * y := by rw [h2_inv, one_mul, hxy2]

end StarRingHelpers

end Papers.arxiv_2306_09779
