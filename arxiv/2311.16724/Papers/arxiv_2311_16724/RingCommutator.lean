module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, "On commutators of
   idempotents", arXiv:2311.16724v1, https://arxiv.org/abs/2311.16724v1, DOI:
   https://doi.org/10.1080/03081087.2024.2368734. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.TFAE

/-!
# Ring-theoretic characterization of commutators of idempotents

This module formalizes the ring-theoretic characterization of elements that arise as commutators
of pairs of idempotents in a unital ring where `2` is invertible.

## Main declarations

* `Papers.arxiv_2311_16724.commutator_idempotent_tfae`: equivalence between being a commutator
  of two idempotents, `4 * t` being a commutator of two involutions, and the existence of an
  anticommuting involution `u` together with a commuting element `s` satisfying
  `s ^ 2 = t ^ 2 + (2⁻¹) ^ 2`.
* `Papers.arxiv_2311_16724.commutator_idempotent_tfae_algebra`: specialization of the
  characterization to algebras over a field of characteristic not `2`, writing `1 / 4` as
  `(1 / 4 : 𝕜) • (1 : R)`.
* `Papers.arxiv_2311_16724.exists_commute_of_eq_commutator_idempotent` and
  `Papers.arxiv_2311_16724.eq_commutator_idempotent_of_commute`: explicit forms fixing the
  idempotent `p` and its associated involution `2 * p - 1`.

## Source correspondence

* `main.tex`, Section 2, lines 113–156 (Theorem 2.1), including
  the explicit converse `(ii) ⇒ (i)` omitted in the text.
-/

public section

namespace Papers.arxiv_2311_16724

section Helpers

private lemma commute_two {R : Type*} [Ring R] (x : R) : Commute (2 : R) x := by
  simpa using (Nat.cast_commute (2 : ℕ) x)

private lemma two_mul_inv_two {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) :
    (2 : R) * ((h2.unit⁻¹ : Rˣ) : R) = 1 := by
  simpa only [h2.unit_spec] using h2.unit.mul_inv

private lemma inv_two_mul_two {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) :
    ((h2.unit⁻¹ : Rˣ) : R) * (2 : R) = 1 := by
  simpa only [h2.unit_spec] using h2.unit.inv_mul

private lemma commute_inv_two {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) (x : R) :
    Commute ((h2.unit⁻¹ : Rˣ) : R) x := by
  have h2x : (2 : R) * x = x * 2 := (commute_two x).eq
  have hi2 : ((h2.unit⁻¹ : Rˣ) : R) * 2 = 1 := inv_two_mul_two h2
  have h2i : (2 : R) * ((h2.unit⁻¹ : Rˣ) : R) = 1 := two_mul_inv_two h2
  calc
    ((h2.unit⁻¹ : Rˣ) : R) * x
        = ((h2.unit⁻¹ : Rˣ) : R) * (x * 1) := by rw [mul_one]
    _ = ((h2.unit⁻¹ : Rˣ) : R) * (x * (2 * ((h2.unit⁻¹ : Rˣ) : R))) := by rw [h2i]
    _ = ((h2.unit⁻¹ : Rˣ) : R) * ((x * 2) * ((h2.unit⁻¹ : Rˣ) : R)) := by rw [mul_assoc]
    _ = ((h2.unit⁻¹ : Rˣ) : R) * ((2 * x) * ((h2.unit⁻¹ : Rˣ) : R)) := by rw [h2x]
    _ = (((h2.unit⁻¹ : Rˣ) : R) * 2) * x * ((h2.unit⁻¹ : Rˣ) : R) := by simp only [mul_assoc]
    _ = x * ((h2.unit⁻¹ : Rˣ) : R) := by rw [hi2, one_mul]

private lemma four_mul_inv_two_sq {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) :
    (4 : R) * ((h2.unit⁻¹ : Rˣ) : R) ^ 2 = 1 := by
  have h4 : (4 : R) = 2 * 2 := by norm_num
  have h2i : (2 : R) * ((h2.unit⁻¹ : Rˣ) : R) = 1 := two_mul_inv_two h2
  calc
    (4 : R) * ((h2.unit⁻¹ : Rˣ) : R) ^ 2
        = 2 * (2 * ((h2.unit⁻¹ : Rˣ) : R)) * ((h2.unit⁻¹ : Rˣ) : R) := by
            rw [h4, sq]; simp only [mul_assoc]
    _ = 1 := by rw [h2i, mul_one, h2i]

private lemma inv_two_sq_mul_four {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) :
    ((h2.unit⁻¹ : Rˣ) : R) ^ 2 * (4 : R) = 1 := by
  have h4 : (4 : R) = 2 * 2 := by norm_num
  have hi2 : ((h2.unit⁻¹ : Rˣ) : R) * 2 = 1 := inv_two_mul_two h2
  calc
    ((h2.unit⁻¹ : Rˣ) : R) ^ 2 * (4 : R)
        = ((h2.unit⁻¹ : Rˣ) : R) * (((h2.unit⁻¹ : Rˣ) : R) * 2) * 2 := by
            rw [h4, sq]; simp only [mul_assoc]
    _ = 1 := by rw [hi2, mul_one, hi2]

private lemma eq_of_four_mul_eq {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) {a b : R}
    (h : (4 : R) * a = (4 : R) * b) : a = b := by
  have hm := congrArg (((h2.unit⁻¹ : Rˣ) : R) ^ 2 * ·) h
  simpa only [← mul_assoc, inv_two_sq_mul_four h2, one_mul] using hm

private lemma eq_of_sixteen_mul_eq {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) {a b : R}
    (h : (16 : R) * a = (16 : R) * b) : a = b := by
  have h16 : (16 : R) = 4 * 4 := by norm_num
  apply eq_of_four_mul_eq h2
  apply eq_of_four_mul_eq h2
  simpa only [← mul_assoc, ← h16] using h

end Helpers

section AlgebraicIdentities

/-- Uniqueness of the inverse of `4` in terms of `2⁻¹ ^ 2`. -/
lemma eq_inv_two_sq_of_four_mul_eq_one {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) {q : R}
    (hq : (4 : R) * q = 1) :
    q = ((h2.unit⁻¹ : Rˣ) : R) ^ 2 := by
  apply eq_of_four_mul_eq h2
  rw [hq, four_mul_inv_two_sq h2]

/-- If `p` is idempotent, then `2 * p - 1` is an involution. -/
lemma isInvolution_two_mul_sub_one {R : Type*} [Ring R] {p : R} (hp : IsIdempotentElem p) :
    (2 * p - 1) ^ 2 = 1 := by
  have hp2 : p * p = p := hp
  calc
    (2 * p - 1) ^ 2 = (2 * p - 1) * (2 * p - 1) := sq _
    _ = 4 * (p * p) - 4 * p + 1 := by noncomm_ring
    _ = 1 := by rw [hp2]; noncomm_ring

/-- Four times the commutator of `p` and `q` equals the commutator of `2 * p - 1` and
`2 * q - 1`. -/
lemma four_mul_commutator_eq {R : Type*} [Ring R] (p q : R) :
    4 * (p * q - q * p) = (2 * p - 1) * (2 * q - 1) - (2 * q - 1) * (2 * p - 1) := by
  noncomm_ring

/-- If `u` is an involution in a ring where `2` is invertible, then `2⁻¹ * (u + 1)` is
idempotent. -/
lemma isIdempotentElem_inv_two_mul_add_one {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) {u : R}
    (hu : u ^ 2 = 1) :
    IsIdempotentElem (((h2.unit⁻¹ : Rˣ) : R) * (u + 1)) := by
  set i2 : R := ((h2.unit⁻¹ : Rˣ) : R)
  have hu2 : u * u = 1 := by simpa [sq] using hu
  have hcomm : i2 * (u + 1) = (u + 1) * i2 := (commute_inv_two h2 (u + 1)).eq
  have hi2sq : i2 ^ 2 * 2 = i2 := by
    rw [sq, mul_assoc, inv_two_mul_two h2, mul_one]
  rw [IsIdempotentElem]
  calc
    (i2 * (u + 1)) * (i2 * (u + 1))
        = i2 * ((u + 1) * i2) * (u + 1) := by simp only [mul_assoc]
    _ = i2 * (i2 * (u + 1)) * (u + 1) := by rw [← hcomm]
    _ = (i2 * i2) * ((u + 1) * (u + 1)) := by simp only [mul_assoc]
    _ = i2 ^ 2 * (u * u + 2 * u + 1) := by rw [sq]; noncomm_ring
    _ = i2 ^ 2 * (2 * (u + 1)) := by rw [hu2]; noncomm_ring
    _ = (i2 ^ 2 * 2) * (u + 1) := by simp only [mul_assoc]
    _ = i2 * (u + 1) := by rw [hi2sq]

/-- Applying `p ↦ 2 * p - 1` to `2⁻¹ * (u + 1)` recovers `u`. -/
private lemma two_mul_inv_two_mul_add_one_sub_one {R : Type*} [Ring R] (h2 : IsUnit (2 : R))
    (u : R) :
    2 * (((h2.unit⁻¹ : Rˣ) : R) * (u + 1)) - 1 = u := by
  rw [← mul_assoc, two_mul_inv_two h2, one_mul, add_sub_cancel_right]

end AlgebraicIdentities

section Implications

/-- If `4 * t = u * v - v * u` for involutions `u` and `v` in a ring where `2` is invertible,
then `u` anticommutes with `t` and `s = 2⁻¹ ^ 2 * (u * v + v * u)` commutes with `u` and `t` and
satisfies `s ^ 2 = t ^ 2 + (2⁻¹) ^ 2`. -/
theorem exists_commute_of_four_mul_eq_commutator_involution {R : Type*} [Ring R]
    (h2 : IsUnit (2 : R)) {u v t : R} (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (ht : 4 * t = u * v - v * u) :
    u * t + t * u = 0 ∧
      ∃ s : R, u * s = s * u ∧ s * t = t * s ∧ s ^ 2 = t ^ 2 + ((h2.unit⁻¹ : Rˣ) : R) ^ 2 := by
  have hu2 : u * u = 1 := by simpa [sq] using hu
  have hv2 : v * v = 1 := by simpa [sq] using hv
  have hut : u * t + t * u = 0 := by
    apply eq_of_four_mul_eq h2
    have h4u : (4 : R) * (u * t + t * u) = u * (4 * t) + (4 * t) * u := by
      have hcu : 4 * u = u * 4 := by simpa using (Nat.cast_commute (4 : ℕ) u).eq
      calc
        4 * (u * t + t * u) = (4 * u) * t + 4 * t * u := by noncomm_ring
        _ = (u * 4) * t + (4 * t) * u := by rw [hcu]
        _ = u * (4 * t) + (4 * t) * u := by simp only [mul_assoc]
    rw [h4u, ht]
    calc
      u * (u * v - v * u) + (u * v - v * u) * u
          = (u * u) * v - u * v * u + u * v * u - v * (u * u) := by noncomm_ring
      _ = v - u * v * u + u * v * u - v := by rw [hu2, one_mul, mul_one]
      _ = 0 := by noncomm_ring
    rw [mul_zero]
  refine ⟨hut, ((h2.unit⁻¹ : Rˣ) : R) ^ 2 * (u * v + v * u), ?_, ?_, ?_⟩
  · set i4 : R := ((h2.unit⁻¹ : Rˣ) : R) ^ 2
    have h4s : (4 : R) * (i4 * (u * v + v * u)) = u * v + v * u := by
      rw [← mul_assoc, four_mul_inv_two_sq h2, one_mul]
    have hcu : 4 * u = u * 4 := by simpa using (Nat.cast_commute (4 : ℕ) u).eq
    apply eq_of_four_mul_eq h2
    calc
      4 * (u * (i4 * (u * v + v * u)))
          = (4 * u) * (i4 * (u * v + v * u)) := by rw [mul_assoc]
      _ = u * (4 * (i4 * (u * v + v * u))) := by rw [hcu, mul_assoc]
      _ = u * (u * v + v * u) := by rw [h4s]
      _ = (u * u) * v + u * v * u := by noncomm_ring
      _ = v + u * v * u := by rw [hu2, one_mul]
      _ = u * v * u + v * (u * u) := by rw [hu2, mul_one]; noncomm_ring
      _ = (u * v + v * u) * u := by noncomm_ring
      _ = 4 * (i4 * (u * v + v * u)) * u := by rw [h4s]
      _ = 4 * (i4 * (u * v + v * u) * u) := by rw [mul_assoc]
  · set i4 : R := ((h2.unit⁻¹ : Rˣ) : R) ^ 2
    set s : R := i4 * (u * v + v * u)
    have h4s : 4 * s = u * v + v * u := by
      rw [← mul_assoc, four_mul_inv_two_sq h2, one_mul]
    have hc4s : 4 * s = s * 4 := by simpa using (Nat.cast_commute (4 : ℕ) s).eq
    have hc4t : 4 * t = t * 4 := by simpa using (Nat.cast_commute (4 : ℕ) t).eq
    have h16st : (16 : R) * (s * t) = (4 * s) * (4 * t) := by
      have h16 : (16 : R) = 4 * 4 := by norm_num
      calc
        16 * (s * t) = 4 * (4 * s * t) := by rw [h16]; simp only [mul_assoc]
        _ = 4 * (s * 4 * t) := by rw [hc4s]
        _ = (4 * s) * (4 * t) := by simp only [mul_assoc]
    have h16ts : (16 : R) * (t * s) = (4 * t) * (4 * s) := by
      have h16 : (16 : R) = 4 * 4 := by norm_num
      calc
        16 * (t * s) = 4 * (4 * t * s) := by rw [h16]; simp only [mul_assoc]
        _ = 4 * (t * 4 * s) := by rw [hc4t]
        _ = (4 * t) * (4 * s) := by simp only [mul_assoc]
    apply eq_of_sixteen_mul_eq h2
    rw [h16st, h16ts, h4s, ht]
    calc
      (u * v + v * u) * (u * v - v * u)
          = (u * v) * (u * v) - u * (v * v) * u + v * (u * u) * v - (v * u) * (v * u) := by
              noncomm_ring
      _ = (u * v) * (u * v) - 1 + 1 - (v * u) * (v * u) := by
            simp only [hu2, hv2, mul_one]
      _ = (u * v) * (u * v) + 1 - 1 - (v * u) * (v * u) := by noncomm_ring
      _ = (u * v) * (u * v) + u * (v * v) * u - v * (u * u) * v - (v * u) * (v * u) := by
            simp only [hu2, hv2, mul_one]
      _ = (u * v - v * u) * (u * v + v * u) := by noncomm_ring
  · set i4 : R := ((h2.unit⁻¹ : Rˣ) : R) ^ 2
    set s : R := i4 * (u * v + v * u)
    have h4s : 4 * s = u * v + v * u := by
      rw [← mul_assoc, four_mul_inv_two_sq h2, one_mul]
    have hc4s : 4 * s = s * 4 := by simpa using (Nat.cast_commute (4 : ℕ) s).eq
    have hc4t : 4 * t = t * 4 := by simpa using (Nat.cast_commute (4 : ℕ) t).eq
    have h16s2 : (16 : R) * s ^ 2 = (4 * s) ^ 2 := by
      have h16 : (16 : R) = 4 * 4 := by norm_num
      rw [sq, sq]
      calc
        16 * (s * s) = 4 * (4 * s * s) := by rw [h16]; simp only [mul_assoc]
        _ = 4 * (s * 4 * s) := by rw [hc4s]
        _ = (4 * s) * (4 * s) := by simp only [mul_assoc]
    have h16t2 : (16 : R) * t ^ 2 = (4 * t) ^ 2 := by
      have h16 : (16 : R) = 4 * 4 := by norm_num
      rw [sq, sq]
      calc
        16 * (t * t) = 4 * (4 * t * t) := by rw [h16]; simp only [mul_assoc]
        _ = 4 * (t * 4 * t) := by rw [hc4t]
        _ = (4 * t) * (4 * t) := by simp only [mul_assoc]
    have h16i4 : (16 : R) * i4 = 4 := by
      have h16 : (16 : R) = 4 * 4 := by norm_num
      rw [h16, mul_assoc, four_mul_inv_two_sq h2, mul_one]
    have h4sum : (4 : R) = 1 + 1 + 1 + 1 := by norm_num
    apply eq_of_sixteen_mul_eq h2
    rw [mul_add, h16s2, h16t2, h16i4, h4s, ht, sq, sq]
    calc
      (u * v + v * u) * (u * v + v * u)
          = (u * v) * (u * v) + u * (v * v) * u + v * (u * u) * v + (v * u) * (v * u) := by
              noncomm_ring
      _ = (u * v) * (u * v) + 1 + 1 + (v * u) * (v * u) := by
            simp only [hu2, hv2, mul_one]
      _ = ((u * v) * (u * v) - 1 - 1 + (v * u) * (v * u)) + 4 := by
            rw [h4sum]; noncomm_ring
      _ = ((u * v) * (u * v) - u * (v * v) * u - v * (u * u) * v + (v * u) * (v * u)) + 4 := by
            simp only [hu2, hv2, mul_one]
      _ = (u * v - v * u) * (u * v - v * u) + 4 := by noncomm_ring

/-- Given idempotents `p` and `q` with `t = p * q - q * p` in a ring where `2` is invertible,
there exists `s` commuting with both `2 * p - 1` and `t` such that
`s ^ 2 = t ^ 2 + (2⁻¹) ^ 2`. -/
theorem exists_commute_of_eq_commutator_idempotent {R : Type*} [Ring R] (h2 : IsUnit (2 : R))
    {p q t : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (ht : t = p * q - q * p) :
    ∃ s : R,
      (2 * p - 1) * s = s * (2 * p - 1) ∧
      s * t = t * s ∧
      s ^ 2 = t ^ 2 + ((h2.unit⁻¹ : Rˣ) : R) ^ 2 := by
  have hu : (2 * p - 1) ^ 2 = 1 := isInvolution_two_mul_sub_one hp
  have hv : (2 * q - 1) ^ 2 = 1 := isInvolution_two_mul_sub_one hq
  have h4t : 4 * t = (2 * p - 1) * (2 * q - 1) - (2 * q - 1) * (2 * p - 1) := by
    rw [ht, four_mul_commutator_eq]
  exact (exists_commute_of_four_mul_eq_commutator_involution h2 hu hv h4t).2

/-- If an involution `u` anticommutes with `t`, and `s` commutes with `u` and `t` with
`s ^ 2 = t ^ 2 + (2⁻¹) ^ 2`, then `v = 2 * u * (s + t)` is an involution satisfying
`4 * t = u * v - v * u`. -/
theorem exists_involution_commutator_of_commute {R : Type*} [Ring R] (h2 : IsUnit (2 : R))
    {u t s : R} (hu : u ^ 2 = 1) (hut : u * t + t * u = 0) (hus : u * s = s * u)
    (hst : s * t = t * s) (hs2 : s ^ 2 = t ^ 2 + ((h2.unit⁻¹ : Rˣ) : R) ^ 2) :
    ∃ v : R, v ^ 2 = 1 ∧ 4 * t = u * v - v * u := by
  have hu2 : u * u = 1 := by simpa [sq] using hu
  have htu : u * t = -(t * u) := eq_neg_of_add_eq_zero_left hut
  have hv_alt : 2 * u * (s + t) = 2 * (s - t) * u := by
    calc
      2 * u * (s + t) = 2 * (u * s + u * t) := by noncomm_ring
      _ = 2 * (s * u - t * u) := by rw [hus, htu, sub_eq_add_neg]
      _ = 2 * (s - t) * u := by noncomm_ring
  refine ⟨2 * u * (s + t), ?_, ?_⟩
  · calc
      (2 * u * (s + t)) ^ 2 = (2 * u * (s + t)) * (2 * u * (s + t)) := sq _
      _ = (2 * (s - t) * u) * (2 * u * (s + t)) := by rw [← hv_alt]
      _ = 4 * (s - t) * (u * u) * (s + t) := by noncomm_ring
      _ = 4 * ((s - t) * (s + t)) := by rw [hu2, mul_one]; noncomm_ring
      _ = 4 * (s ^ 2 + s * t - t * s - t ^ 2) := by rw [sq, sq]; noncomm_ring
      _ = 4 * (s ^ 2 - t ^ 2) := by rw [hst]; noncomm_ring
      _ = 4 * ((h2.unit⁻¹ : Rˣ) : R) ^ 2 := by rw [hs2, add_sub_cancel_left]
      _ = 1 := four_mul_inv_two_sq h2
  · have huv : u * (2 * u * (s + t)) = 2 * (s + t) := by
      calc
        u * (2 * u * (s + t)) = 2 * (u * u) * (s + t) := by noncomm_ring
        _ = 2 * (s + t) := by rw [hu2, mul_one]
    have hvu : (2 * u * (s + t)) * u = 2 * (s - t) := by
      calc
        (2 * u * (s + t)) * u = (2 * (s - t) * u) * u := by rw [hv_alt]
        _ = 2 * (s - t) * (u * u) := by simp only [mul_assoc]
        _ = 2 * (s - t) := by rw [hu2, mul_one]
    rw [huv, hvu]
    noncomm_ring

/-- Explicit fixed-idempotent converse: if `p` is idempotent, `u = 2 * p - 1` anticommutes with
`t`, and `s` commutes with `u` and `t` with `s ^ 2 = t ^ 2 + (2⁻¹) ^ 2`, then there exists an
idempotent `q` with `t = p * q - q * p`. -/
theorem eq_commutator_idempotent_of_commute {R : Type*} [Ring R] (h2 : IsUnit (2 : R))
    {p t s : R} (hp : IsIdempotentElem p)
    (hut : (2 * p - 1) * t + t * (2 * p - 1) = 0)
    (hus : (2 * p - 1) * s = s * (2 * p - 1))
    (hst : s * t = t * s)
    (hs2 : s ^ 2 = t ^ 2 + ((h2.unit⁻¹ : Rˣ) : R) ^ 2) :
    ∃ q : R, IsIdempotentElem q ∧ t = p * q - q * p := by
  have hu : (2 * p - 1) ^ 2 = 1 := isInvolution_two_mul_sub_one hp
  obtain ⟨v, hv, h4t⟩ := exists_involution_commutator_of_commute h2 hu hut hus hst hs2
  refine ⟨((h2.unit⁻¹ : Rˣ) : R) * (v + 1), isIdempotentElem_inv_two_mul_add_one h2 hv, ?_⟩
  apply eq_of_four_mul_eq h2
  rw [four_mul_commutator_eq, two_mul_inv_two_mul_add_one_sub_one h2 v, ← h4t]

end Implications

section MainTheorems

/-- Ring-theoretic characterization of commutators of idempotents: in a unital ring `R` where `2`
is invertible, `t` is a commutator of two idempotents if and only if `4 * t` is a commutator of
two involutions, if and only if there exist an involution `u` anticommuting with `t` and an
element `s` commuting with `u` and `t` with `s ^ 2 = t ^ 2 + (2⁻¹) ^ 2`. -/
theorem commutator_idempotent_tfae {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) (t : R) :
    List.TFAE [
      ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧ t = p * q - q * p,
      ∃ u v : R, u ^ 2 = 1 ∧ v ^ 2 = 1 ∧ (4 : R) * t = u * v - v * u,
      ∃ u s : R, u ^ 2 = 1 ∧ u * t + t * u = 0 ∧ u * s = s * u ∧ s * t = t * s ∧
        s ^ 2 = t ^ 2 + ((h2.unit⁻¹ : Rˣ) : R) ^ 2
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨p, q, hp, hq, rfl⟩
    refine ⟨2 * p - 1, 2 * q - 1, isInvolution_two_mul_sub_one hp,
      isInvolution_two_mul_sub_one hq, four_mul_commutator_eq p q⟩
  tfae_have 2 → 1 := by
    rintro ⟨u, v, hu, hv, h4t⟩
    refine ⟨((h2.unit⁻¹ : Rˣ) : R) * (u + 1), ((h2.unit⁻¹ : Rˣ) : R) * (v + 1),
      isIdempotentElem_inv_two_mul_add_one h2 hu, isIdempotentElem_inv_two_mul_add_one h2 hv, ?_⟩
    apply eq_of_four_mul_eq h2
    rw [four_mul_commutator_eq, two_mul_inv_two_mul_add_one_sub_one h2 u,
      two_mul_inv_two_mul_add_one_sub_one h2 v, ← h4t]
  tfae_have 2 → 3 := by
    rintro ⟨u, v, hu, hv, h4t⟩
    obtain ⟨hut, s, hus, hst, hs2⟩ :=
      exists_commute_of_four_mul_eq_commutator_involution h2 hu hv h4t
    exact ⟨u, s, hu, hut, hus, hst, hs2⟩
  tfae_have 3 → 2 := by
    rintro ⟨u, s, hu, hut, hus, hst, hs2⟩
    obtain ⟨v, hv, h4t⟩ := exists_involution_commutator_of_commute h2 hu hut hus hst hs2
    exact ⟨u, v, hu, hv, h4t⟩
  tfae_finish

/-- Equivalence between being a commutator of two idempotents and `4 * t` being a commutator of
two involutions. -/
theorem commutator_idempotent_iff_four_mul_commutator_involution {R : Type*} [Ring R]
    (h2 : IsUnit (2 : R)) (t : R) :
    (∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧ t = p * q - q * p) ↔
      (∃ u v : R, u ^ 2 = 1 ∧ v ^ 2 = 1 ∧ (4 : R) * t = u * v - v * u) :=
  (commutator_idempotent_tfae h2 t).out 1 2

/-- Equivalence between being a commutator of two idempotents and the existence of an
anticommuting involution `u` and a commuting element `s` with `s ^ 2 = t ^ 2 + (2⁻¹) ^ 2`. -/
theorem commutator_idempotent_iff_exists_involution_commute {R : Type*} [Ring R]
    (h2 : IsUnit (2 : R)) (t : R) :
    (∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧ t = p * q - q * p) ↔
      (∃ u s : R, u ^ 2 = 1 ∧ u * t + t * u = 0 ∧ u * s = s * u ∧ s * t = t * s ∧
        s ^ 2 = t ^ 2 + ((h2.unit⁻¹ : Rˣ) : R) ^ 2) :=
  (commutator_idempotent_tfae h2 t).out 1 3

section Algebra

/-- In any algebra over a field of characteristic not `2`, the element `2` is a unit. -/
lemma isUnit_two_of_algebra {𝕜 R : Type*} [Field 𝕜] [NeZero (2 : 𝕜)] [Ring R] [Algebra 𝕜 R] :
    IsUnit (2 : R) := by
  refine ⟨⟨2, (2 : 𝕜)⁻¹ • (1 : R), ?_, ?_⟩, rfl⟩
  · calc
      (2 : R) * ((2 : 𝕜)⁻¹ • (1 : R))
          = ((2 : ℕ) : R) * ((2 : 𝕜)⁻¹ • (1 : R)) := by norm_num
      _ = (2 : ℕ) • ((2 : 𝕜)⁻¹ • (1 : R)) := (nsmul_eq_mul 2 _).symm
      _ = ((2 : 𝕜) * (2 : 𝕜)⁻¹) • (1 : R) := by rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]; rfl
      _ = (1 : 𝕜) • (1 : R) := by rw [mul_inv_cancel₀ (NeZero.ne (2 : 𝕜))]
      _ = 1 := one_smul 𝕜 _
  · calc
      ((2 : 𝕜)⁻¹ • (1 : R)) * (2 : R)
          = ((2 : 𝕜)⁻¹ • (1 : R)) * ((2 : ℕ) : R) := by norm_num
      _ = ((2 : 𝕜)⁻¹ • (1 : R)) * (((2 : ℕ) : 𝕜) • (1 : R)) := by
            rw [Nat.cast_smul_eq_nsmul 𝕜, nsmul_one]
      _ = ((2 : 𝕜)⁻¹ * (2 : 𝕜)) • ((1 : R) * (1 : R)) := by
            rw [smul_mul_smul_comm]; norm_num
      _ = (1 : 𝕜) • (1 : R) := by rw [inv_mul_cancel₀ (NeZero.ne (2 : 𝕜)), mul_one]
      _ = 1 := one_smul 𝕜 _

/-- In an algebra over a field of characteristic not `2`, `(2⁻¹) ^ 2` equals
`(1 / 4 : 𝕜) • (1 : R)`. -/
lemma inv_two_sq_eq_quarter_smul {𝕜 R : Type*} [Field 𝕜] [NeZero (2 : 𝕜)] [Ring R] [Algebra 𝕜 R]
    (h2 : IsUnit (2 : R)) :
    ((h2.unit⁻¹ : Rˣ) : R) ^ 2 = (1 / 4 : 𝕜) • (1 : R) := by
  have h4ne : (4 : 𝕜) ≠ 0 := by
    have h4eq : (4 : 𝕜) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero (NeZero.ne (2 : 𝕜)) (NeZero.ne (2 : 𝕜))
  refine (eq_inv_two_sq_of_four_mul_eq_one h2 ?_).symm
  calc
    (4 : R) * ((1 / 4 : 𝕜) • (1 : R))
        = ((4 : ℕ) : R) * ((1 / 4 : 𝕜) • (1 : R)) := by norm_num
    _ = (4 : ℕ) • ((1 / 4 : 𝕜) • (1 : R)) := (nsmul_eq_mul 4 _).symm
    _ = ((4 : 𝕜) * (1 / 4 : 𝕜)) • (1 : R) := by rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]; norm_num
    _ = (1 : 𝕜) • (1 : R) := by rw [mul_one_div_cancel h4ne]
    _ = 1 := one_smul 𝕜 _

/-- Specialization of `commutator_idempotent_tfae` to an algebra over a field of characteristic
not `2`, expressing `1 / 4` as `(1 / 4 : 𝕜) • (1 : R)`. -/
theorem commutator_idempotent_tfae_algebra {𝕜 R : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    [Ring R] [Algebra 𝕜 R] (t : R) :
    List.TFAE [
      ∃ p q : R, IsIdempotentElem p ∧ IsIdempotentElem q ∧ t = p * q - q * p,
      ∃ u v : R, u ^ 2 = 1 ∧ v ^ 2 = 1 ∧ (4 : R) * t = u * v - v * u,
      ∃ u s : R, u ^ 2 = 1 ∧ u * t + t * u = 0 ∧ u * s = s * u ∧ s * t = t * s ∧
        s ^ 2 = t ^ 2 + (1 / 4 : 𝕜) • (1 : R)
    ] := by
  have h2 : IsUnit (2 : R) := isUnit_two_of_algebra (𝕜 := 𝕜)
  have h := commutator_idempotent_tfae h2 t
  rw [inv_two_sq_eq_quarter_smul (𝕜 := 𝕜) h2] at h
  exact h

end Algebra

end MainTheorems

end Papers.arxiv_2311_16724
