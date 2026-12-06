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

import Papers.arxiv_2306_09779.KeyLemmas
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Additive Core Invertibility for Sums of EP Elements

This module formalizes Section 3 of Huanyin Chen and Marjan Sheibani Abdolyousefi, *The sum of EP
elements in a ring with involution* (`arXiv:2306.09779v1`,
`main.tex`), together with a non-degenerate noncommutative matrix
witness.

## Main declarations

- `Papers.arxiv_2306_09779.additive_ep_coreInvertible_iff`: necessary and sufficient condition
  for `a + b` to be core invertible with
  `a * (a + b)^{#⃝} * a^π = 0 = b * (a + b)^{#⃝} * b^π` when `a, b` are EP, `a^π * b, b^π * a`
  are Drazin invertible, and `a * b * a^π = 0 = b * a * b^π`: this holds if and only if
  `a * a^# * b + b * b^# * a` is core invertible and `a^π * b^π * a = 0 = b^π * a^π * b`.
- `Papers.arxiv_2306_09779.isCoreInvertible_add_of_mul_drazinInverse_eq`: specialization when
  `a * a^# * b = b * b^# * a` is core invertible and `2` is a unit.
- `Papers.arxiv_2306_09779.isCoreInvertible_add_iff_of_commute_ep`: generalized commuting EP
  specialization dropping the redundant `star a * b = b * star a` assumption (`(a * a^#)^* =
  a * a^#` already supplies commutation of `a^π` with `(a + b)^*`).
- `Papers.arxiv_2306_09779.witnessEPA`, `Papers.arxiv_2306_09779.witnessEPAInv`,
  `Papers.arxiv_2306_09779.witnessEPB`, `Papers.arxiv_2306_09779.witnessEPAddCoreInv`,
  `Papers.arxiv_2306_09779.witnessEPA_apply`, `Papers.arxiv_2306_09779.witnessEPAInv_apply`,
  `Papers.arxiv_2306_09779.witnessEPB_apply`,
  `Papers.arxiv_2306_09779.witnessEPAddCoreInv_apply`, and
  `Papers.arxiv_2306_09779.witnessEPA_add_witnessEPB_spec`: noncommutative `4 × 4` rational matrix
  witness satisfying all hypotheses of the main theorem with `a^π ≠ 0`, `b^π ≠ 0`, `a^π * b ≠ 0`,
  `b^π * a ≠ 0`, `a * b ≠ b * a`, and singular non-EP core invertible sum `a + b`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09779v1`), Section 3:

- `Theorem 3.1`: `Papers.arxiv_2306_09779.additive_ep_coreInvertible_iff`.
- `Corollary 3.2`: `Papers.arxiv_2306_09779.isCoreInvertible_add_of_mul_drazinInverse_eq`.
- `Corollary 3.3`: `Papers.arxiv_2306_09779.isCoreInvertible_add_iff_of_commute_ep` (generalizes
  the source statement by omitting the unused hypothesis `a^* * b = b * a^*`).
-/

public section

namespace Papers.arxiv_2306_09779

open StarRing

section RingCommHelpers

variable {R : Type*} [Ring R]

/-- For a group-invertible element `b` and an idempotent `p` with `p * b * (1 - p) = 0`, if
`(1 - p) * b` is Drazin invertible then `p * b^# * (1 - p) = 0`. -/
private lemma corner_drazinInverse_upper_zero {p b : R} (hp : IsIdempotentElem p)
    (hb : IsGroupInvertible b) (hpb : p * b * (1 - p) = 0)
    (hD : IsDrazinInvertible ((1 - p) * b)) :
    p * drazinInverse b * (1 - p) = 0 := by
  have hgp_b4 := isGroupInvertible_mul_one_sub_of_isStarProjection hp hb hpb hD
  set b4 := b * (1 - p)
  set g := drazinInverse b
  set h := drazinInverse b4
  set v := p * g * (1 - p)
  have h1p_b4 : (1 - p) * b4 = b4 := by
    calc (1 - p) * (b * (1 - p)) = b * (1 - p) - p * b * (1 - p) := by noncomm_ring
      _ = b4 := by rw [hpb, sub_zero]
  have hgb_b : g * b * g = g := drazinInverse_mul_self b
  have hbg : b * g = g * b := (commute_drazinInverse b).eq
  rcases isGroupInvertible_iff.mp hb with ⟨gb, hgb⟩
  have hg_eq : gb = g := hgb.eq_drazinInverse
  have hbgb : b * g * b = b := by
    rw [← hg_eq]; simpa only [pow_one] using hgb.pow_mul_self
  rcases isGroupInvertible_iff.mp hgp_b4.1 with ⟨hb4, hhb4⟩
  have hh_eq : hb4 = h := hhb4.eq_drazinInverse
  have hb4h_eq : b4 * h = h * b4 := (commute_drazinInverse b4).eq
  have hh_sq : b4 ^ 2 * h ^ 2 = b4 * h := by
    have hb4h_b4 : b4 * h * b4 = b4 := by
      rw [← hh_eq]; simpa only [pow_one] using hhb4.pow_mul_self
    calc b4 ^ 2 * h ^ 2 = (b4 * (b4 * h)) * h := by simp only [sq, mul_assoc]
      _ = (b4 * (h * b4)) * h := by rw [hb4h_eq]
      _ = (b4 * h * b4) * h := by simp only [mul_assoc]
      _ = b4 * h := by rw [hb4h_b4]
  have hv_abs : v * (b4 * h) = v := by
    calc v * (b4 * h) = p * g * ((1 - p) * b4 * h) := by dsimp only [v]; simp only [mul_assoc]
      _ = p * g * (b4 * h) := by rw [h1p_b4]
      _ = p * g * (b * g * (1 - p)) := by rw [hgp_b4.2.1]
      _ = p * (g * b * g) * (1 - p) := by simp only [mul_assoc]
      _ = v := by rw [hgb_b]
  have hv_b4sq : v * b4 ^ 2 = 0 := by
    calc v * b4 ^ 2 = (p * g * (1 - p)) * (b4 * b4) := by rw [sq]
      _ = p * g * ((1 - p) * b4) * b4 := by simp only [mul_assoc]
      _ = p * g * b4 * b4 := by rw [h1p_b4]
      _ = p * g * b * ((1 - p) * b4) := by simp only [b4, mul_assoc]
      _ = p * (g * b) * b4 := by rw [h1p_b4]; simp only [mul_assoc]
      _ = p * (b * g * b) * (1 - p) := by rw [← hbg]; simp only [b4, mul_assoc]
      _ = p * b * (1 - p) := by rw [hbgb]
      _ = 0 := hpb
  calc v = v * (b4 * h) := hv_abs.symm
    _ = v * (b4 ^ 2 * h ^ 2) := by rw [hh_sq]
    _ = (v * b4 ^ 2) * h ^ 2 := (mul_assoc _ _ _).symm
    _ = 0 := by rw [hv_b4sq, zero_mul]

/-- When an idempotent `e` commutes with a group-invertible element `b`, `e * b` is group
invertible with group inverse `e * b^#`. -/
private lemma isDrazinInverseOf_idempotent_mul_of_commute {e b : R}
    (he : IsIdempotentElem e) (hb : IsGroupInvertible b) (heb : Commute e b) :
    IsDrazinInverseOf (e * b) (e * drazinInverse b) 1 := by
  rcases isGroupInvertible_iff.mp hb with ⟨gb, hgb⟩
  simpa only [max_self, ← hgb.eq_drazinInverse] using
    he.isDrazinInverseOf_self.mul_of_commute hgb heb

end RingCommHelpers

section MainResults

variable {R : Type*} [Ring R] [StarRing R]

/-- When `a` and `b` are EP with `a^π * b` Drazin invertible and `a * b * a^π = 0`, the range
projections `a * a^#` and `b * b^#` commute, hence `(a * a^#) * (b * b^#)` is a star
projection. -/
private lemma starProjection_mul_comm_of_isEP {a b : R} (ha : IsEP a) (hb : IsEP b)
    (hDa : IsDrazinInvertible (drazinSpectralIdempotent a * b))
    (h0a : a * b * drazinSpectralIdempotent a = 0) :
    let p := a * drazinInverse a
    let r := b * drazinInverse b
    p * r = r * p ∧ IsStarProjection (p * r) := by
  intro p r
  have hp_star : IsStarProjection p := ha.isStarProjection_mul_drazinInverse
  have hr_star : IsStarProjection r := hb.isStarProjection_mul_drazinInverse
  have h1mp : 1 - p = drazinSpectralIdempotent a := (drazinSpectralIdempotent_def a).symm
  have hpb_1p : p * b * (1 - p) = 0 := by
    calc p * b * (1 - p) = drazinInverse a * (a * b * drazinSpectralIdempotent a) := by
          dsimp only [p]; rw [h1mp, (commute_drazinInverse a).eq]; simp only [mul_assoc]
      _ = 0 := by rw [h0a, mul_zero]
  have hpg_1p : p * drazinInverse b * (1 - p) = 0 :=
    corner_drazinInverse_upper_zero hp_star.isIdempotentElem hb.isGroupInvertible hpb_1p
      (by rw [h1mp]; exact hDa)
  have hpbp : p * b * p = p * b := by
    calc p * b * p = p * b - p * b * (1 - p) := by noncomm_ring
      _ = p * b := by rw [hpb_1p, sub_zero]
  have hpr_1p : p * r * (1 - p) = 0 := by
    calc p * r * (1 - p) = (p * b) * (drazinInverse b * (1 - p)) := by
          dsimp only [r]; simp only [mul_assoc]
      _ = (p * b * p) * (drazinInverse b * (1 - p)) := by rw [hpbp]
      _ = p * b * (p * drazinInverse b * (1 - p)) := by simp only [mul_assoc]
      _ = 0 := by rw [hpg_1p, mul_zero]
  have h1p_rp : (1 - p) * r * p = 0 := by
    have hst := congrArg star hpr_1p
    rw [star_zero, star_mul, star_mul, hp_star.one_sub.isSelfAdjoint.star_eq,
      hr_star.isSelfAdjoint.star_eq, hp_star.isSelfAdjoint.star_eq, ← mul_assoc] at hst
    exact hst
  have hpr : p * r = r * p := by
    have h1 : p * r - p * r * p = 0 := by
      calc p * r - p * r * p = p * r * (1 - p) := by noncomm_ring
        _ = 0 := hpr_1p
    have h2 : r * p - p * r * p = 0 := by
      calc r * p - p * r * p = (1 - p) * r * p := by noncomm_ring
        _ = 0 := h1p_rp
    exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm
  refine ⟨hpr, ?_⟩
  refine ⟨?_, ?_⟩
  · calc (p * r) * (p * r) = p * (r * p) * r := by simp only [mul_assoc]
      _ = (p * p) * (r * r) := by rw [← hpr]; simp only [mul_assoc]
      _ = p * r := by rw [hp_star.isIdempotentElem.eq, hr_star.isIdempotentElem.eq]
  · rw [isSelfAdjoint_iff, star_mul, hp_star.isSelfAdjoint.star_eq,
      hr_star.isSelfAdjoint.star_eq, hpr]

/-- Common Peirce corner identities for `z = a + a * a^# * b` relative to
`q = (a * a^#) * (b * b^#)`. -/
private lemma ep_corner_identities {a b : R} (ha : IsEP a) (hb : IsEP b)
    (hpr : (a * drazinInverse a) * (b * drazinInverse b) =
      (b * drazinInverse b) * (a * drazinInverse a))
    (h0a : a * b * drazinSpectralIdempotent a = 0)
    (h0b : b * a * drazinSpectralIdempotent b = 0) :
    let p := a * drazinInverse a
    let r := b * drazinInverse b
    let q := p * r
    let z := a + p * b
    z = a * (1 + drazinInverse a * b) ∧
      q * z * (1 - q) = 0 ∧
      q * z * q = p * b + r * a ∧
      z * (1 - q) = a * drazinSpectralIdempotent b ∧
      (1 - q) * z * q = drazinSpectralIdempotent b * a * r := by
  intro p r q z
  have hpr' : p * r = r * p := hpr
  have hp_idem : IsIdempotentElem p := ha.isStarProjection_mul_drazinInverse.isIdempotentElem
  have h1mp : 1 - p = drazinSpectralIdempotent a := (drazinSpectralIdempotent_def a).symm
  have h1mr : 1 - r = drazinSpectralIdempotent b := (drazinSpectralIdempotent_def b).symm
  have hpa : p * a = a := by
    simpa only [p, pow_one] using ha.isDrazinInverseOf_drazinInverse.pow_mul_self
  have hap : a * p = a := by
    dsimp only [p]; rw [(commute_drazinInverse a).eq, ← mul_assoc]; exact hpa
  have hrb : r * b = b := by
    simpa only [r, pow_one] using hb.isDrazinInverseOf_drazinInverse.pow_mul_self
  have hbr : b * r = b := by
    dsimp only [r]; rw [(commute_drazinInverse b).eq, ← mul_assoc]; exact hrb
  have hpb_1p : p * b * (1 - p) = 0 := by
    calc p * b * (1 - p) = drazinInverse a * (a * b * drazinSpectralIdempotent a) := by
          dsimp only [p]; rw [h1mp, (commute_drazinInverse a).eq]; simp only [mul_assoc]
      _ = 0 := by rw [h0a, mul_zero]
  have hra_1r : r * a * (1 - r) = 0 := by
    calc r * a * (1 - r) = drazinInverse b * (b * a * drazinSpectralIdempotent b) := by
          dsimp only [r]; rw [h1mr, (commute_drazinInverse b).eq]; simp only [mul_assoc]
      _ = 0 := by rw [h0b, mul_zero]
  have hrar : r * a * r = r * a := by
    calc r * a * r = r * a - r * a * (1 - r) := by noncomm_ring
      _ = r * a := by rw [hra_1r, sub_zero]
  have hpbp : p * b * p = p * b := by
    calc p * b * p = p * b - p * b * (1 - p) := by noncomm_ring
      _ = p * b := by rw [hpb_1p, sub_zero]
  have hqa : q * a = r * a := by
    calc q * a = (r * p) * a := by dsimp only [q]; rw [hpr']
      _ = r * a := by rw [mul_assoc, hpa]
  have haq : a * q = a * r := by
    calc a * q = (a * p) * r := by dsimp only [q]; simp only [mul_assoc]
      _ = a * r := by rw [hap]
  have hqpb : q * (p * b) = p * b := by
    calc q * (p * b) = p * ((r * p) * b) := by dsimp only [q]; simp only [mul_assoc]
      _ = p * ((p * r) * b) := by rw [← hpr']
      _ = (p * p) * (r * b) := by simp only [mul_assoc]
      _ = p * b := by rw [hp_idem.eq, hrb]
  have hpbq : (p * b) * q = p * b := by
    calc (p * b) * q = p * (b * r) * p := by dsimp only [q]; rw [hpr']; simp only [mul_assoc]
      _ = p * b * p := by rw [hbr]
      _ = p * b := hpbp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [z, p]; rw [mul_add, mul_one, mul_assoc]
  · have hqa1 : q * a * (1 - q) = 0 := by
      calc q * a * (1 - q) = q * a - q * (a * q) := by noncomm_ring
        _ = r * a - r * a * r := by rw [hqa, haq, ← mul_assoc q a r, hqa]
        _ = 0 := by rw [hrar, sub_self]
    have hqpb1 : q * (p * b) * (1 - q) = 0 := by
      calc q * (p * b) * (1 - q) = q * (p * b) - q * ((p * b) * q) := by noncomm_ring
        _ = 0 := by rw [hqpb, hpbq, hqpb, sub_self]
    calc q * z * (1 - q) = q * a * (1 - q) + q * (p * b) * (1 - q) := by
          dsimp only [z]; noncomm_ring
      _ = 0 := by rw [hqa1, hqpb1, add_zero]
  · calc q * z * q = q * a * q + q * (p * b) * q := by dsimp only [z]; noncomm_ring
      _ = r * (a * q) + (p * b) := by rw [hqa, hqpb, hpbq, mul_assoc r a q]
      _ = r * a * r + p * b := by rw [haq]; simp only [mul_assoc]
      _ = p * b + r * a := by rw [hrar, add_comm]
  · calc z * (1 - q) = (a - a * q) + (p * b - (p * b) * q) := by dsimp only [z]; noncomm_ring
      _ = a * (1 - r) := by rw [haq, hpbq, sub_self, add_zero, mul_sub, mul_one]
      _ = a * drazinSpectralIdempotent b := by rw [h1mr]
  · calc (1 - q) * z * q = (a * q - q * (a * q)) + ((p * b) * q - q * ((p * b) * q)) := by
          dsimp only [z]; noncomm_ring
      _ = a * r - q * (a * r) := by rw [haq, hpbq, hqpb, sub_self, add_zero]
      _ = (1 - r) * a * r := by
          have hqr : q * (a * r) = r * a * r := by rw [← mul_assoc q a r, hqa]
          rw [hqr]; noncomm_ring
      _ = drazinSpectralIdempotent b * a * r := by rw [h1mr]

/-- Forward direction of `additive_ep_coreInvertible_iff`. -/
private lemma additive_ep_coreInvertible_mp {a b : R} (ha : IsEP a) (hb : IsEP b)
    (hDa : IsDrazinInvertible (drazinSpectralIdempotent a * b))
    (hDb : IsDrazinInvertible (drazinSpectralIdempotent b * a))
    (h0a : a * b * drazinSpectralIdempotent a = 0)
    (h0b : b * a * drazinSpectralIdempotent b = 0)
    (hc : IsCoreInvertible (a + b))
    (hca : a * coreInverse (a + b) * drazinSpectralIdempotent a = 0)
    (hcb : b * coreInverse (a + b) * drazinSpectralIdempotent b = 0) :
    IsCoreInvertible (a * drazinInverse a * b + b * drazinInverse b * a) ∧
      drazinSpectralIdempotent a * drazinSpectralIdempotent b * a = 0 ∧
      drazinSpectralIdempotent b * drazinSpectralIdempotent a * b = 0 := by
  have h1 := (isCoreInvertible_add_iff_of_isEP_isCoreInvertible ha hb.isCoreInvertible hDa h0a).mp
    ⟨hc, hca⟩
  have h2 := (isCoreInvertible_add_iff_of_isEP_isCoreInvertible hb ha.isCoreInvertible hDb h0b).mp
    ⟨by rwa [add_comm], by rwa [add_comm]⟩
  set p := a * drazinInverse a
  set r := b * drazinInverse b
  set q := p * r
  set z := a + p * b
  obtain ⟨hpr0, hq_star⟩ := starProjection_mul_comm_of_isEP ha hb hDa h0a
  obtain ⟨hz_eq0, hqz1q0, hqzq0, _, _⟩ := ep_corner_identities ha hb hpr0 h0a h0b
  have hpr : p * r = r * p := hpr0
  have hz_eq : z = a * (1 + drazinInverse a * b) := hz_eq0
  have hqz1q : q * z * (1 - q) = 0 := hqz1q0
  have hqzq : q * z * q = p * b + r * a := hqzq0
  have hp_idem : IsIdempotentElem p := ha.isStarProjection_mul_drazinInverse.isIdempotentElem
  have h1mp : 1 - p = drazinSpectralIdempotent a := (drazinSpectralIdempotent_def a).symm
  have h1mr : 1 - r = drazinSpectralIdempotent b := (drazinSpectralIdempotent_def b).symm
  have hz_c : IsCoreInvertible z := by rw [hz_eq]; exact h1.1
  have hz_core : coreInverse z = p * coreInverse (a + b) * p := by
    rw [hz_eq]; exact coreInverse_mul_one_add_eq ha h0a hc hca
  have hq_inv : q * coreInverse z * (1 - q) = 0 := by
    set x := coreInverse (a + b)
    have hpx : p * x * (1 - p) = 0 := by
      calc p * x * (1 - p) = drazinInverse a * (a * x * drazinSpectralIdempotent a) := by
            dsimp only [p]; rw [h1mp, (commute_drazinInverse a).eq]; simp only [mul_assoc]
        _ = 0 := by rw [hca, mul_zero]
    have hrx : r * x * (1 - r) = 0 := by
      calc r * x * (1 - r) = drazinInverse b * (b * x * drazinSpectralIdempotent b) := by
            dsimp only [r]; rw [h1mr, (commute_drazinInverse b).eq]; simp only [mul_assoc]
        _ = 0 := by rw [hcb, mul_zero]
    have hqp : q * p = q := by
      calc q * p = r * (p * p) := by dsimp only [q]; rw [hpr]; simp only [mul_assoc]
        _ = q := by rw [hp_idem.eq, ← hpr]
    have hp1q : p * (1 - q) = p * (1 - r) := by
      calc p * (1 - q) = p - (p * p) * r := by dsimp only [q]; noncomm_ring
        _ = p * (1 - r) := by rw [hp_idem.eq]; noncomm_ring
    calc q * coreInverse z * (1 - q) = (q * p) * x * (p * (1 - q)) := by
          rw [hz_core]; simp only [mul_assoc]
      _ = q * x * (p * (1 - r)) := by rw [hqp, hp1q]
      _ = p * (r * x * (1 - r)) - r * (p * x * (1 - p)) * (1 - r) := by
          dsimp only [q]
          calc p * r * x * (p * (1 - r))
              = p * (r * x * ((1 - (1 - p)) * (1 - r))) := by noncomm_ring
            _ = p * (r * x * (1 - r)) - (p * r) * x * (1 - p) * (1 - r) := by noncomm_ring
            _ = p * (r * x * (1 - r)) - r * (p * x * (1 - p)) * (1 - r) := by
                rw [hpr]; simp only [mul_assoc]
      _ = 0 := by simp only [hrx, hpx, mul_zero, zero_mul, sub_zero]
  have hres := isCoreInvertible_peirce_top hq_star hqz1q hz_c hq_inv
  rw [hqzq] at hres
  exact ⟨hres.1, h2.2, h1.2⟩

/-- Half-conclusion in the `(2) ⇒ (1)` direction of `additive_ep_coreInvertible_iff`. -/
private lemma additive_ep_coreInvertible_mpr_half {a b : R} (ha : IsEP a) (hb : IsEP b)
    (hDa : IsDrazinInvertible (drazinSpectralIdempotent a * b))
    (hDb : IsDrazinInvertible (drazinSpectralIdempotent b * a))
    (h0a : a * b * drazinSpectralIdempotent a = 0)
    (h0b : b * a * drazinSpectralIdempotent b = 0)
    (hsum : IsCoreInvertible (a * drazinInverse a * b + b * drazinInverse b * a))
    (hapb : drazinSpectralIdempotent a * drazinSpectralIdempotent b * a = 0)
    (hbpa : drazinSpectralIdempotent b * drazinSpectralIdempotent a * b = 0) :
    IsCoreInvertible (a + b) ∧ a * coreInverse (a + b) * drazinSpectralIdempotent a = 0 := by
  set p := a * drazinInverse a
  set r := b * drazinInverse b
  set q := p * r
  set z := a + p * b
  obtain ⟨hpr, hq_star⟩ := starProjection_mul_comm_of_isEP ha hb hDa h0a
  obtain ⟨hz_eq, hqz1q, hqzq, hz1q, h1qzq⟩ := ep_corner_identities ha hb hpr h0a h0b
  have hr_star : IsStarProjection r := hb.isStarProjection_mul_drazinInverse
  have h1mr : 1 - r = drazinSpectralIdempotent b := (drazinSpectralIdempotent_def b).symm
  have hra_1r : r * a * (1 - r) = 0 := by
    calc r * a * (1 - r) = drazinInverse b * (b * a * drazinSpectralIdempotent b) := by
          dsimp only [r]; rw [h1mr, (commute_drazinInverse b).eq]; simp only [mul_assoc]
      _ = 0 := by rw [h0b, mul_zero]
  have hgp_a1r := isGroupInvertible_mul_one_sub_of_isStarProjection hr_star.isIdempotentElem
    ha.isGroupInvertible hra_1r (by rw [h1mr]; exact hDb)
  have hcorner : drazinSpectralIdempotent (a * (1 - r)) * ((1 - r) * a * r) = 0 := by
    calc drazinSpectralIdempotent (a * (1 - r)) * ((1 - r) * a * r)
        = (drazinSpectralIdempotent (a * (1 - r)) * (1 - r)) * a * r := by simp only [mul_assoc]
      _ = (drazinSpectralIdempotent a * drazinSpectralIdempotent b * a) * r := by
          rw [hgp_a1r.2.2, h1mr]
      _ = 0 := by rw [hapb, zero_mul]
  have ha1r_c : IsCoreInvertible (a * (1 - r)) :=
    isCoreInvertible_mul_one_sub_of_isStarProjection hr_star ha.isCoreInvertible hra_1r
      (by rw [h1mr]; exact hDb) hcorner
  have hz1q_c : IsCoreInvertible (z * (1 - q)) := by
    rw [hz1q, ← h1mr]; exact ha1r_c
  have hz_zero : drazinSpectralIdempotent (z * (1 - q)) * ((1 - q) * z * q) = 0 := by
    rw [hz1q, h1qzq, ← h1mr]; exact hcorner
  have hzq_c : IsCoreInvertible (q * z * q) := by rwa [hqzq]
  have hz_c : IsCoreInvertible (a * (1 + drazinInverse a * b)) := by
    rw [← hz_eq]
    exact (isCoreInvertible_peirce hq_star hqz1q hzq_c hz1q_c hz_zero).1
  exact (isCoreInvertible_add_iff_of_isEP_isCoreInvertible ha hb.isCoreInvertible hDa h0a).mpr
    ⟨hz_c, hbpa⟩

/-- Additive core-invertibility criterion for sums of two EP elements: if `a, b` are EP,
`a^π * b` and `b^π * a` are Drazin invertible, and `a * b * a^π = 0 = b * a * b^π`, then
`a + b` is core invertible with `a * (a + b)^{#⃝} * a^π = 0 = b * (a + b)^{#⃝} * b^π` if and only
if `a * a^# * b + b * b^# * a` is core invertible and `a^π * b^π * a = 0 = b^π * a^π * b`. -/
theorem additive_ep_coreInvertible_iff {a b : R} (ha : IsEP a) (hb : IsEP b)
    (hDa : IsDrazinInvertible (drazinSpectralIdempotent a * b))
    (hDb : IsDrazinInvertible (drazinSpectralIdempotent b * a))
    (h0a : a * b * drazinSpectralIdempotent a = 0)
    (h0b : b * a * drazinSpectralIdempotent b = 0) :
    (IsCoreInvertible (a + b) ∧
        a * coreInverse (a + b) * drazinSpectralIdempotent a = 0 ∧
        b * coreInverse (a + b) * drazinSpectralIdempotent b = 0) ↔
      (IsCoreInvertible (a * drazinInverse a * b + b * drazinInverse b * a) ∧
        drazinSpectralIdempotent a * drazinSpectralIdempotent b * a = 0 ∧
        drazinSpectralIdempotent b * drazinSpectralIdempotent a * b = 0) := by
  refine ⟨fun ⟨hc, hca, hcb⟩ ↦ additive_ep_coreInvertible_mp ha hb hDa hDb h0a h0b hc hca hcb,
    fun ⟨hsum, hapb, hbpa⟩ ↦ ?_⟩
  have h1 := additive_ep_coreInvertible_mpr_half ha hb hDa hDb h0a h0b hsum hapb hbpa
  have h2 := additive_ep_coreInvertible_mpr_half hb ha hDb hDa h0b h0a
    (by rwa [add_comm]) hbpa hapb
  exact ⟨h1.1, h1.2, by simpa only [add_comm] using h2.2⟩

/-- When `a, b` are EP with `a^π * b, b^π * a` Drazin invertible, `2` is a unit in `R`, and
`a * a^# * b = b * b^# * a` is core invertible, `a + b` is core invertible. -/
theorem isCoreInvertible_add_of_mul_drazinInverse_eq {a b : R} (ha : IsEP a) (hb : IsEP b)
    (hDa : IsDrazinInvertible (drazinSpectralIdempotent a * b))
    (hDb : IsDrazinInvertible (drazinSpectralIdempotent b * a))
    (heq : a * drazinInverse a * b = b * drazinInverse b * a)
    (hc : IsCoreInvertible (a * drazinInverse a * b)) (h2 : IsUnit (2 : R)) :
    IsCoreInvertible (a + b) := by
  have hsum : IsCoreInvertible (a * drazinInverse a * b + b * drazinInverse b * a) := by
    rw [← heq, ← _root_.two_mul]
    exact isCoreInvertible_two_mul hc h2
  have ha_mul_p : a * (a * drazinInverse a) = a := by
    have had := ha.isDrazinInverseOf_drazinInverse
    rw [(commute_drazinInverse a).eq, ← mul_assoc]
    simpa only [pow_one] using had.pow_mul_self
  have hb_mul_r : b * (b * drazinInverse b) = b := by
    have hbd := hb.isDrazinInverseOf_drazinInverse
    rw [(commute_drazinInverse b).eq, ← mul_assoc]
    simpa only [pow_one] using hbd.pow_mul_self
  have h0a : a * b * drazinSpectralIdempotent a = 0 := by
    calc a * b * drazinSpectralIdempotent a
        = a * (b * drazinInverse b * a) * drazinSpectralIdempotent a := by
          rw [← heq, ← mul_assoc a (a * drazinInverse a) b, ha_mul_p]
      _ = a * b * drazinInverse b * (a * drazinSpectralIdempotent a) := by simp only [mul_assoc]
      _ = 0 := by rw [ha.mul_drazinSpectralIdempotent, mul_zero]
  have h0b : b * a * drazinSpectralIdempotent b = 0 := by
    calc b * a * drazinSpectralIdempotent b
        = b * (a * drazinInverse a * b) * drazinSpectralIdempotent b := by
          rw [heq, ← mul_assoc b (b * drazinInverse b) a, hb_mul_r]
      _ = b * a * drazinInverse a * (b * drazinSpectralIdempotent b) := by simp only [mul_assoc]
      _ = 0 := by rw [hb.mul_drazinSpectralIdempotent, mul_zero]
  have hapb : drazinSpectralIdempotent a * drazinSpectralIdempotent b * a = 0 := by
    calc drazinSpectralIdempotent a * drazinSpectralIdempotent b * a
        = drazinSpectralIdempotent a * (1 - b * drazinInverse b) * a := by
          rw [drazinSpectralIdempotent_def b]
      _ = drazinSpectralIdempotent a * (a - b * drazinInverse b * a) := by noncomm_ring
      _ = drazinSpectralIdempotent a * a -
            (drazinSpectralIdempotent a * a) * (drazinInverse a * b) := by
          rw [← heq]; noncomm_ring
      _ = 0 := by rw [ha.drazinSpectralIdempotent_mul_eq_zero, zero_mul, sub_zero]
  have hbpa : drazinSpectralIdempotent b * drazinSpectralIdempotent a * b = 0 := by
    calc drazinSpectralIdempotent b * drazinSpectralIdempotent a * b
        = drazinSpectralIdempotent b * (1 - a * drazinInverse a) * b := by
          rw [drazinSpectralIdempotent_def a]
      _ = drazinSpectralIdempotent b * (b - a * drazinInverse a * b) := by noncomm_ring
      _ = drazinSpectralIdempotent b * b -
            (drazinSpectralIdempotent b * b) * (drazinInverse b * a) := by
          rw [heq]; noncomm_ring
      _ = 0 := by rw [hb.drazinSpectralIdempotent_mul_eq_zero, zero_mul, sub_zero]
  exact ((additive_ep_coreInvertible_iff ha hb hDa hDb h0a h0b).mpr ⟨hsum, hapb, hbpa⟩).1

/-- For commuting EP elements `a` and `b`, `a + b` is core invertible if and only if
`a * a^# * b + b * b^# * a` is core invertible. Notice that `star a * b = b * star a` is not
required: since `a` is EP, `a^π` is self-adjoint and commutes with `a + b`, so it automatically
commutes with `star (a + b)` and hence with `(a + b)^{#⃝}`. -/
theorem isCoreInvertible_add_iff_of_commute_ep {a b : R} (ha : IsEP a) (hb : IsEP b)
    (hab : Commute a b) :
    IsCoreInvertible (a + b) ↔
      IsCoreInvertible (a * drazinInverse a * b + b * drazinInverse b * a) := by
  have hpi_a_comm : Commute (drazinSpectralIdempotent a) b :=
    commute_drazinSpectralIdempotent_of_commute hab
  have hpi_b_comm : Commute (drazinSpectralIdempotent b) a :=
    commute_drazinSpectralIdempotent_of_commute hab.symm
  have hDa : IsDrazinInvertible (drazinSpectralIdempotent a * b) :=
    ⟨_, 1, isDrazinInverseOf_idempotent_mul_of_commute
      ha.isStarProjection_drazinSpectralIdempotent.isIdempotentElem
      hb.isGroupInvertible hpi_a_comm⟩
  have hDb : IsDrazinInvertible (drazinSpectralIdempotent b * a) :=
    ⟨_, 1, isDrazinInverseOf_idempotent_mul_of_commute
      hb.isStarProjection_drazinSpectralIdempotent.isIdempotentElem
      ha.isGroupInvertible hpi_b_comm⟩
  have h0a : a * b * drazinSpectralIdempotent a = 0 := by
    calc a * b * drazinSpectralIdempotent a
        = a * (drazinSpectralIdempotent a * b) := by rw [mul_assoc, hpi_a_comm.eq]
      _ = (a * drazinSpectralIdempotent a) * b := (mul_assoc _ _ _).symm
      _ = 0 := by rw [ha.mul_drazinSpectralIdempotent, zero_mul]
  have h0b : b * a * drazinSpectralIdempotent b = 0 := by
    calc b * a * drazinSpectralIdempotent b
        = b * (drazinSpectralIdempotent b * a) := by rw [mul_assoc, hpi_b_comm.eq]
      _ = (b * drazinSpectralIdempotent b) * a := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hb.mul_drazinSpectralIdempotent, zero_mul]
  have h_comm_core : ∀ u v : R, IsEP u → IsEP v → Commute u v → IsCoreInvertible (u + v) →
      u * coreInverse (u + v) * drazinSpectralIdempotent u = 0 := by
    intro u v hu hv huv hcore
    have hpi_v : Commute (drazinSpectralIdempotent u) v :=
      commute_drazinSpectralIdempotent_of_commute huv
    have hpi_u : Commute (drazinSpectralIdempotent u) u :=
      (commute_drazinSpectralIdempotent u).symm
    have hpi_sum : Commute (u + v) (drazinSpectralIdempotent u) :=
      (hpi_u.add_right hpi_v).symm
    have hpi_star : Commute (star (u + v)) (drazinSpectralIdempotent u) := by
      rw [Commute, SemiconjBy]
      have h := congrArg star hpi_sum.eq
      simpa only [star_mul, hu.isSelfAdjoint_drazinSpectralIdempotent.star_eq] using h.symm
    have hpi_c : Commute (coreInverse (u + v)) (drazinSpectralIdempotent u) :=
      commute_coreInverse_of_commute hcore hpi_sum hpi_star
    calc u * coreInverse (u + v) * drazinSpectralIdempotent u
        = u * (drazinSpectralIdempotent u * coreInverse (u + v)) := by rw [mul_assoc, hpi_c.eq]
      _ = (u * drazinSpectralIdempotent u) * coreInverse (u + v) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hu.mul_drazinSpectralIdempotent, zero_mul]
  have hapb : drazinSpectralIdempotent a * drazinSpectralIdempotent b * a = 0 := by
    calc drazinSpectralIdempotent a * drazinSpectralIdempotent b * a
        = drazinSpectralIdempotent a * (a * drazinSpectralIdempotent b) := by
          rw [mul_assoc, hpi_b_comm.eq]
      _ = 0 := by rw [← mul_assoc, ha.drazinSpectralIdempotent_mul_eq_zero, zero_mul]
  have hbpa : drazinSpectralIdempotent b * drazinSpectralIdempotent a * b = 0 := by
    calc drazinSpectralIdempotent b * drazinSpectralIdempotent a * b
        = drazinSpectralIdempotent b * (b * drazinSpectralIdempotent a) := by
          rw [mul_assoc, hpi_a_comm.eq]
      _ = 0 := by rw [← mul_assoc, hb.drazinSpectralIdempotent_mul_eq_zero, zero_mul]
  refine ⟨fun hc ↦ ?_, fun hsum ↦ ?_⟩
  · have hca := h_comm_core a b ha hb hab hc
    have hcb := h_comm_core b a hb ha hab.symm (by rwa [add_comm])
    exact ((additive_ep_coreInvertible_iff ha hb hDa hDb h0a h0b).mp
      ⟨hc, hca, by simpa only [add_comm] using hcb⟩).1
  · exact ((additive_ep_coreInvertible_iff ha hb hDa hDb h0a h0b).mpr ⟨hsum, hapb, hbpa⟩).1

end MainResults

section MatrixWitness

open scoped Matrix

/-- Non-invertible `4 × 4` EP matrix over `ℚ` with top-left unipotent block `[[1, 1], [0, 1]]`
and bottom-right diagonal `diag(1, 0)`. -/
def witnessEPA : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0

/-- Entry formula for `witnessEPA`. -/
@[simp]
theorem witnessEPA_apply (i j : Fin 4) :
    witnessEPA i j =
      if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1
      else 0 := by
  rw [witnessEPA, Matrix.of_apply]

/-- Group inverse of `witnessEPA`. -/
def witnessEPAInv : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1
    else if i = 0 ∧ j = 1 then -1 else 0

/-- Entry formula for `witnessEPAInv`. -/
@[simp]
theorem witnessEPAInv_apply (i j : Fin 4) :
    witnessEPAInv i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1
      else if i = 0 ∧ j = 1 then -1 else 0 := by
  rw [witnessEPAInv, Matrix.of_apply]

/-- Non-invertible `4 × 4` EP matrix over `ℚ` with top-left involution `[[-1, 1], [0, 1]]` and
bottom-right diagonal `diag(0, 1)`. -/
def witnessEPB : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1
    else if i = 0 ∧ j = 0 then -1 else 0

/-- Entry formula for `witnessEPB`. -/
@[simp]
theorem witnessEPB_apply (i j : Fin 4) :
    witnessEPB i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1
      else if i = 0 ∧ j = 0 then -1 else 0 := by
  rw [witnessEPB, Matrix.of_apply]

/-- Core inverse of `witnessEPA + witnessEPB`. -/
def witnessEPAddCoreInv : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then (1 / 4 : ℚ)
    else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 else 0

/-- Entry formula for `witnessEPAddCoreInv`. -/
@[simp]
theorem witnessEPAddCoreInv_apply (i j : Fin 4) :
    witnessEPAddCoreInv i j =
      if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then (1 / 4 : ℚ)
      else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 else 0 := by
  rw [witnessEPAddCoreInv, Matrix.of_apply]

private lemma isDrazinInverseOf_witnessEPA : IsDrazinInverseOf witnessEPA witnessEPAInv 1 := by
  rw [isDrazinInverseOf_iff, pow_one]
  refine ⟨?_, ?_, ?_⟩ <;> [rw [Commute, SemiconjBy]; skip; skip] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma isDrazinInverseOf_witnessEPB : IsDrazinInverseOf witnessEPB witnessEPB 1 := by
  rw [isDrazinInverseOf_iff, pow_one]
  refine ⟨Commute.refl witnessEPB, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma isEP_witnessEPA : IsEP witnessEPA := by
  rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
  refine ⟨⟨witnessEPAInv, isDrazinInverseOf_witnessEPA⟩, ?_⟩
  rw [← isDrazinInverseOf_witnessEPA.eq_drazinInverse, isSelfAdjoint_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma isEP_witnessEPB : IsEP witnessEPB := by
  rw [isEP_iff_isGroupInvertible_and_isSelfAdjoint]
  refine ⟨⟨witnessEPB, isDrazinInverseOf_witnessEPB⟩, ?_⟩
  rw [← isDrazinInverseOf_witnessEPB.eq_drazinInverse, isSelfAdjoint_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Non-degenerate noncommutative witness for `additive_ep_coreInvertible_iff`: `witnessEPA` and
`witnessEPB` are noncommuting `4 × 4` EP matrices over `ℚ` with nonzero spectral idempotents,
nonzero off-diagonal spectral products `a^π * b ≠ 0` and `b^π * a ≠ 0`, Drazin-invertible products
`a^π * b` and `b^π * a`, vanishing mixed products `a^π * b^π * a = 0` and `b^π * a^π * b = 0`,
core-invertible `a * a^# * b + b * b^# * a`, and a singular, non-EP, core-invertible sum
`witnessEPA + witnessEPB`. -/
theorem witnessEPA_add_witnessEPB_spec :
    IsEP witnessEPA ∧ IsEP witnessEPB ∧
      drazinSpectralIdempotent witnessEPA ≠ 0 ∧
      drazinSpectralIdempotent witnessEPB ≠ 0 ∧
      drazinSpectralIdempotent witnessEPA * witnessEPB ≠ 0 ∧
      drazinSpectralIdempotent witnessEPB * witnessEPA ≠ 0 ∧
      IsDrazinInvertible (drazinSpectralIdempotent witnessEPA * witnessEPB) ∧
      IsDrazinInvertible (drazinSpectralIdempotent witnessEPB * witnessEPA) ∧
      witnessEPA * witnessEPB ≠ witnessEPB * witnessEPA ∧
      witnessEPA * witnessEPB * drazinSpectralIdempotent witnessEPA = 0 ∧
      witnessEPB * witnessEPA * drazinSpectralIdempotent witnessEPB = 0 ∧
      drazinSpectralIdempotent witnessEPA * drazinSpectralIdempotent witnessEPB *
        witnessEPA = 0 ∧
      drazinSpectralIdempotent witnessEPB * drazinSpectralIdempotent witnessEPA *
        witnessEPB = 0 ∧
      IsCoreInvertible (witnessEPA * drazinInverse witnessEPA * witnessEPB +
        witnessEPB * drazinInverse witnessEPB * witnessEPA) ∧
      IsCoreInvertible (witnessEPA + witnessEPB) ∧
      ¬ IsUnit (witnessEPA + witnessEPB) ∧
      ¬ IsEP (witnessEPA + witnessEPB) := by
  have hpiA : drazinSpectralIdempotent witnessEPA =
      Matrix.of fun i j : Fin 4 ↦ if i = 3 ∧ j = 3 then 1 else 0 := by
    rw [drazinSpectralIdempotent_def, ← isDrazinInverseOf_witnessEPA.eq_drazinInverse]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hpiB : drazinSpectralIdempotent witnessEPB =
      Matrix.of fun i j : Fin 4 ↦ if i = 2 ∧ j = 2 then 1 else 0 := by
    rw [drazinSpectralIdempotent_def, ← isDrazinInverseOf_witnessEPB.eq_drazinInverse]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hpiA_B : drazinSpectralIdempotent witnessEPA * witnessEPB =
      Matrix.of fun i j : Fin 4 ↦ if i = 3 ∧ j = 3 then 1 else 0 := by
    rw [hpiA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hpiB_A : drazinSpectralIdempotent witnessEPB * witnessEPA =
      Matrix.of fun i j : Fin 4 ↦ if i = 2 ∧ j = 2 then 1 else 0 := by
    rw [hpiB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hDa : IsDrazinInvertible (drazinSpectralIdempotent witnessEPA * witnessEPB) := by
    have hId : IsIdempotentElem (drazinSpectralIdempotent witnessEPA * witnessEPB) := by
      rw [hpiA_B]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    exact ⟨_, 1, hId.isDrazinInverseOf_self⟩
  have hDb : IsDrazinInvertible (drazinSpectralIdempotent witnessEPB * witnessEPA) := by
    have hId : IsIdempotentElem (drazinSpectralIdempotent witnessEPB * witnessEPA) := by
      rw [hpiB_A]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    exact ⟨_, 1, hId.isDrazinInverseOf_self⟩
  have hcore_of : IsCoreInverseOf (witnessEPA + witnessEPB) witnessEPAddCoreInv := by
    rw [isCoreInverseOf_iff_three_eqs]
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have h0A : witnessEPA * witnessEPB * drazinSpectralIdempotent witnessEPA = 0 := by
    rw [hpiA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have h0B : witnessEPB * witnessEPA * drazinSpectralIdempotent witnessEPB = 0 := by
    rw [hpiB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hcoreA0 :
      witnessEPA * coreInverse (witnessEPA + witnessEPB) *
        drazinSpectralIdempotent witnessEPA = 0 := by
    rw [← hcore_of.eq_coreInverse, hpiA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hcoreB0 :
      witnessEPB * coreInverse (witnessEPA + witnessEPB) *
        drazinSpectralIdempotent witnessEPB = 0 := by
    rw [← hcore_of.eq_coreInverse, hpiB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have h_equiv :=
    (additive_ep_coreInvertible_iff isEP_witnessEPA isEP_witnessEPB hDa hDb h0A h0B).mp
      ⟨hcore_of.isCoreInvertible, hcoreA0, hcoreB0⟩
  have h_not_unit : ¬ IsUnit (witnessEPA + witnessEPB) := by
    rintro ⟨u, hu⟩
    let v : Fin 4 → ℚ := fun j ↦ if j = 0 then 1 else 0
    have hmul0 : (witnessEPA + witnessEPB) *ᵥ v = 0 := by
      ext i
      fin_cases i <;> simp [v, Matrix.mulVec, dotProduct]
    have h1 : ((↑u⁻¹ : Matrix (Fin 4) (Fin 4) ℚ) * (witnessEPA + witnessEPB)) *ᵥ v = v := by
      rw [← hu, Units.inv_mul, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero] at h1
    have h0 := congrFun h1 0
    simp [v] at h0
  have h_not_ep : ¬ IsEP (witnessEPA + witnessEPB) := by
    intro hep
    have hcomm := (hep.isDrazinInverseOf_drazinInverse.commute.eq).symm
    rw [← hep.coreInverse_eq_drazinInverse, ← hcore_of.eq_coreInverse] at hcomm
    have h00 := congrFun (congrFun hcomm 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h00
  refine ⟨isEP_witnessEPA, isEP_witnessEPB, ?_, ?_, ?_, ?_, hDa, hDb, ?_, h0A, h0B,
    h_equiv.2.1, h_equiv.2.2, h_equiv.1, hcore_of.isCoreInvertible, h_not_unit, h_not_ep⟩
  · intro h0; have := congrFun (congrFun (hpiA.symm.trans h0) 3) 3; simp at this
  · intro h0; have := congrFun (congrFun (hpiB.symm.trans h0) 2) 2; simp at this
  · intro h0; have := congrFun (congrFun (hpiA_B.symm.trans h0) 3) 3; simp at this
  · intro h0; have := congrFun (congrFun (hpiB_A.symm.trans h0) 2) 2; simp at this
  · intro h0
    have := congrFun (congrFun h0 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_four] at this

end MatrixWitness

end Papers.arxiv_2306_09779
