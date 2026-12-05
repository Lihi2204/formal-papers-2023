module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank, "Moment Generating Stirling
   Numbers of the first kind and Applications", arXiv:2310.12607,
   https://arxiv.org/abs/2310.12607. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12607.GeneratingFunctions

/-!
# Moment Generating Stirling Numbers: Matrix Inversion and Shifted Products

Parameter-shift recurrences, binomial shift-cancellation, falling-Pochhammer expansions, two-sided
matrix inversion, and shifted product identities between moment generating Stirling numbers of the
first kind (`msn1Nat`) and second kind (`msn2Nat`).

## Main declarations

- `Papers.arxiv_2310_12607.msn2Nat_add_one`, `Papers.arxiv_2310_12607.msn2Nat_add_natCast`,
  `Papers.arxiv_2310_12607.sum_choose_mul_neg_pow_mul_msn2Nat`,
  `Papers.arxiv_2310_12607.X_add_C_pow_eq_sum_msn2Nat_descPochhammer`,
  `Papers.arxiv_2310_12607.add_pow_eq_sum_msn2Nat_descPochhammer_eval`: shift identities,
  binomial cancellation, and falling-Pochhammer expansions for `msn2Nat`.
- `Papers.arxiv_2310_12607.sum_msn1Nat_mul_msn2Nat`,
  `Papers.arxiv_2310_12607.sum_msn2Nat_div_factorial_mul_msn1Nat_shift`,
  `Papers.arxiv_2310_12607.sum_msn2Nat_div_factorial_mul_msn1Nat`,
  `Papers.arxiv_2310_12607.sum_msn1Nat_mul_msn2Nat_le`,
  `Papers.arxiv_2310_12607.sum_msn1Nat_mul_msn2Nat_of_le`,
  `Papers.arxiv_2310_12607.sum_msn1Nat_mul_msn2Nat_general`: two-sided matrix inversion and
  shifted left- and right-product identities across commutative rings, characteristic-zero fields,
  and commutative binomial rings.
- `Papers.arxiv_2310_12607.exists_msn1_inversion_witness`: non-vacuity witness on `ℝ`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.12607`, Section 2.2,
lines 336–366, and Section 3, lines 452–458 and 481):
- `[Fra3]` prerequisites (lines 336, 353, 360, 452–458, 481): `msn2Nat_add_one`,
  `msn2Nat_add_natCast`, `sum_choose_mul_neg_pow_mul_msn2Nat`,
  `X_add_C_pow_eq_sum_msn2Nat_descPochhammer`, `add_pow_eq_sum_msn2Nat_descPochhammer_eval`,
  `sum_msn2Nat_div_factorial_mul_msn1Nat_shift`, `sum_msn2Nat_div_factorial_mul_msn1Nat`.
- Theorem 2.10 (`\label{inv1}`, lines 342–366): `sum_msn1Nat_mul_msn2Nat`,
  `sum_msn1Nat_mul_msn2Nat_le`, `sum_msn1Nat_mul_msn2Nat_of_le`,
  `sum_msn1Nat_mul_msn2Nat_general`, `exists_msn1_inversion_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_12607

open Finset Polynomial

/-! ### `msn2Nat` shift identities and falling-Pochhammer basis expansions -/

private lemma alternating_choose_sum_succ {R : Type*} [CommRing R] (f : R → R) (j : ℕ) (x : R) :
    ∑ t ∈ Finset.range (j + 2),
        ((j + 1).choose t : R) * (-1 : R) ^ (j + 1 - t) * f ((t : R) + x) =
      ∑ t ∈ Finset.range (j + 1),
        (j.choose t : R) * (-1 : R) ^ (j - t) * (f (((t : R) + x) + 1) - f ((t : R) + x)) := by
  rw [Finset.sum_range_succ' _ (j + 1)]
  have hsplit :
      ∑ t ∈ Finset.range (j + 1),
          ((j + 1).choose (t + 1) : R) * (-1 : R) ^ (j + 1 - (t + 1)) *
            f (((t + 1 : ℕ) : R) + x) =
        (∑ t ∈ Finset.range (j + 1),
          (j.choose t : R) * (-1 : R) ^ (j - t) * f (((t : R) + x) + 1)) +
        ∑ t ∈ Finset.range j,
          (j.choose (t + 1) : R) * (-1 : R) ^ (j - t) * f (((t + 1 : ℕ) : R) + x) := by
    have htail :
        ∑ t ∈ Finset.range (j + 1),
            (j.choose (t + 1) : R) * (-1 : R) ^ (j - t) * f (((t + 1 : ℕ) : R) + x) =
          ∑ t ∈ Finset.range j,
            (j.choose (t + 1) : R) * (-1 : R) ^ (j - t) * f (((t + 1 : ℕ) : R) + x) := by
      rw [Finset.sum_range_succ _ j, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
        add_zero]
    rw [← htail, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add]
    have harg : (((t + 1 : ℕ) : R) + x) = ((t : R) + x) + 1 := by push_cast; ring
    rw [harg]
    ring
  have hneg :
      (∑ t ∈ Finset.range j,
          (j.choose (t + 1) : R) * (-1 : R) ^ (j - t) * f (((t + 1 : ℕ) : R) + x)) +
        ((j + 1).choose 0 : R) * (-1 : R) ^ (j + 1 - 0) * f (((0 : ℕ) : R) + x) =
      -∑ t ∈ Finset.range (j + 1), (j.choose t : R) * (-1 : R) ^ (j - t) * f ((t : R) + x) := by
    rw [Finset.sum_range_succ' _ j, neg_add_rev, add_comm (-_), ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htj : t < j := Finset.mem_range.mp ht
      rw [show j - t = (j - (t + 1)) + 1 by omega, pow_succ]
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, pow_succ]
      ring
  rw [hsplit, add_assoc, hneg, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Unit parameter-shift recurrence $b_{i, j, k + 1} = b_{i, j, k} + b_{i, j + 1, k}$ for moment
generating Stirling numbers of the second kind over any commutative ring `R`. -/
theorem msn2Nat_add_one {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    msn2Nat i j (k + 1) = msn2Nat i j k + msn2Nat i (j + 1) k := by
  have h := alternating_choose_sum_succ (fun y : R ↦ y ^ i) j k
  simp_rw [mul_sub, Finset.sum_sub_distrib, add_assoc] at h
  rw [← msn2Nat_def i (j + 1) k, ← msn2Nat_def i j (k + 1), ← msn2Nat_def i j k] at h
  linear_combination -h

/-- Nonnegative integer parameter-shift expansion
$b_{i, j, k + d} = \sum_{s=0}^{d} \binom{d}{s} b_{i, j + s, k}$ over any commutative ring `R`. -/
theorem msn2Nat_add_natCast {R : Type*} [CommRing R] (i j d : ℕ) (k : R) :
    msn2Nat i j (k + (d : R)) =
      ∑ s ∈ Finset.range (d + 1), (d.choose s : R) * msn2Nat i (j + s) k := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    have hstep : k + ((d + 1 : ℕ) : R) = (k + (d : R)) + 1 := by push_cast; ring
    rw [hstep, msn2Nat_add_one, ih j, ih (j + 1)]
    have h1 :
        ∑ s ∈ Finset.range (d + 1), (d.choose s : R) * msn2Nat i (j + s) k =
          ∑ s ∈ Finset.range (d + 2), (d.choose s : R) * msn2Nat i (j + s) k := by
      rw [Finset.sum_range_succ _ (d + 1), Nat.choose_succ_self, Nat.cast_zero, zero_mul,
        add_zero]
    have h2 :
        ∑ s ∈ Finset.range (d + 1), (d.choose s : R) * msn2Nat i (j + 1 + s) k =
          ∑ s ∈ Finset.range (d + 2),
            (if s = 0 then (0 : R) else (d.choose (s - 1) : R)) * msn2Nat i (j + s) k := by
      rw [Finset.sum_range_succ' _ (d + 1)]
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show j + 1 + s = j + (s + 1) by omega]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases s with
    | zero => simp
    | succ s =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- Binomial shift-cancellation identity
$\sum_{r=j}^{s} \binom{s}{r} (-k)^{s - r} b_{r, j, k} = j!\, S(s, j)$ over any commutative ring
`R`. -/
theorem sum_choose_mul_neg_pow_mul_msn2Nat {R : Type*} [CommRing R] (s j : ℕ) (k : R) :
    ∑ r ∈ Finset.Icc j s, (s.choose r : R) * (-k) ^ (s - r) * msn2Nat r j k =
      (j.factorial * Nat.stirlingSecond s j : R) := by
  have hext :
      ∑ r ∈ Finset.Icc j s, (s.choose r : R) * (-k) ^ (s - r) * msn2Nat r j k =
        ∑ r ∈ Finset.range (s + 1), (s.choose r : R) * (-k) ^ (s - r) * msn2Nat r j k := by
    rcases lt_or_ge s j with hsj | hjs
    · rw [Finset.Icc_eq_empty (not_le.mpr hsj), Finset.sum_empty]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r < j := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hsj
      rw [msn2Nat_eq_zero_of_lt hrj, mul_zero]
    · refine Finset.sum_subset
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
        fun r hr hrIcc ↦ ?_
      have hrj : r < j := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hr hrIcc
        omega
      rw [msn2Nat_eq_zero_of_lt hrj, mul_zero]
  rw [hext, ← msn2Nat_zero_param (R := R) s j]
  calc
    ∑ r ∈ Finset.range (s + 1), (s.choose r : R) * (-k) ^ (s - r) * msn2Nat r j k
        = ∑ r ∈ Finset.range (s + 1),
            (s.choose r : R) * (-k) ^ (s - r) *
              ∑ t ∈ Finset.range (j + 1),
                (j.choose t : R) * (-1 : R) ^ (j - t) * ((t : R) + k) ^ r := by
          simp_rw [msn2Nat_def]
    _ = ∑ t ∈ Finset.range (j + 1),
          (j.choose t : R) * (-1 : R) ^ (j - t) *
            ∑ r ∈ Finset.range (s + 1),
              ((t : R) + k) ^ r * (-k) ^ (s - r) * (s.choose r : R) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = ∑ t ∈ Finset.range (j + 1),
          (j.choose t : R) * (-1 : R) ^ (j - t) * ((t : R) + 0) ^ s := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← add_pow, add_neg_cancel_right, add_zero]
    _ = msn2Nat s j (0 : R) := (msn2Nat_def s j (0 : R)).symm

private lemma msn2Nat_eq_factorial_mul_sum_choose_stirlingSecond {R : Type*} [CommRing R]
    (m j : ℕ) (k : R) :
    msn2Nat m j k =
      (j.factorial : R) *
        ∑ s ∈ Finset.range (m + 1),
          (m.choose s : R) * k ^ (m - s) * (Nat.stirlingSecond s j : R) :=
  calc
    msn2Nat m j k
        = ∑ t ∈ Finset.range (j + 1),
            (j.choose t : R) * (-1 : R) ^ (j - t) *
              ∑ s ∈ Finset.range (m + 1), (t : R) ^ s * k ^ (m - s) * (m.choose s : R) := by
          rw [msn2Nat_def]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [add_pow]
    _ = ∑ s ∈ Finset.range (m + 1),
          (m.choose s : R) * k ^ (m - s) *
            ∑ t ∈ Finset.range (j + 1),
              (j.choose t : R) * (-1 : R) ^ (j - t) * ((t : R) + 0) ^ s := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          ring
    _ = ∑ s ∈ Finset.range (m + 1), (m.choose s : R) * k ^ (m - s) * msn2Nat s j (0 : R) := by
          simp_rw [← msn2Nat_def]
    _ = (j.factorial : R) *
          ∑ s ∈ Finset.range (m + 1),
            (m.choose s : R) * k ^ (m - s) * (Nat.stirlingSecond s j : R) := by
          simp_rw [msn2Nat_zero_param]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring

/-- Shifted falling-Pochhammer basis expansion
$(X + k)^m = \sum_{j=0}^{m} \frac{b_{m, j, k}}{j!} X^{\underline{j}}$ in `R[X]` over any
commutative $\mathbb{Q}$-algebra `R`. -/
theorem X_add_C_pow_eq_sum_msn2Nat_descPochhammer {R : Type*} [CommRing R]
    [Algebra ℚ R] (m : ℕ) (k : R) :
    (Polynomial.X + Polynomial.C k) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (algebraMap ℚ R (1 / (j.factorial : ℚ)) * msn2Nat m j k) *
          descPochhammer R j := by
  have hcoeff : ∀ j : ℕ,
      algebraMap ℚ R (1 / (j.factorial : ℚ)) * msn2Nat m j k =
        ∑ s ∈ Finset.range (m + 1),
          (m.choose s : R) * k ^ (m - s) * (Nat.stirlingSecond s j : R) := by
    intro j
    rw [msn2Nat_eq_factorial_mul_sum_choose_stirlingSecond, ← mul_assoc,
      ← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), map_one, one_mul]
  calc
    (X + C k) ^ m
        = ∑ s ∈ Finset.range (m + 1),
            (X : R[X]) ^ s * (C k) ^ (m - s) * (m.choose s : R[X]) := by
          rw [add_pow]
    _ = ∑ s ∈ Finset.range (m + 1),
          (∑ j ∈ Finset.range (m + 1), C (Nat.stirlingSecond s j : R) * descPochhammer R j) *
            (C k) ^ (m - s) * (m.choose s : R[X]) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          congr 2
          rw [X_pow_eq_sum_stirlingSecond_descPochhammer R s]
          simp_rw [smul_eq_C_mul]
          refine Finset.sum_subset
            (Finset.range_mono (by have := Finset.mem_range.mp hs; omega))
            fun j _ hj ↦ ?_
          have hsj : s < j := by simp only [Finset.mem_range, not_lt] at hj; omega
          simp [Nat.stirlingSecond_eq_zero_of_lt hsj]
    _ = ∑ j ∈ Finset.range (m + 1),
          C (∑ s ∈ Finset.range (m + 1),
              (m.choose s : R) * k ^ (m - s) * (Nat.stirlingSecond s j : R)) *
            descPochhammer R j := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← C_eq_natCast, ← map_pow]
          simp only [map_mul]
          ring
    _ = ∑ j ∈ Finset.range (m + 1),
          C (algebraMap ℚ R (1 / (j.factorial : ℚ)) * msn2Nat m j k) * descPochhammer R j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hcoeff j]

/-- Pointwise shifted falling-Pochhammer expansion
$(x + k)^m = \sum_{j=0}^{m} \frac{b_{m, j, k}}{j!} x^{\underline{j}}$ over any
characteristic-zero field `R`. -/
theorem add_pow_eq_sum_msn2Nat_descPochhammer_eval {R : Type*} [Field R]
    [CharZero R] (m : ℕ) (k x : R) :
    (x + k) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        (msn2Nat m j k / (j.factorial : R)) * (descPochhammer R j).eval x := by
  have h := congrArg (Polynomial.eval x)
    (X_add_C_pow_eq_sum_msn2Nat_descPochhammer m k)
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  rw [one_div, map_inv₀, map_natCast, inv_mul_eq_div]

/-! ### Matrix inversion and shifted products -/

/-- Left-inverse orthogonality $\sum_{r=j}^{i} c_{i, r, k}\, b_{r, j, k} = j!\, \delta_{i, j}$
over any commutative ring `R`. -/
theorem sum_msn1Nat_mul_msn2Nat {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    ∑ r ∈ Finset.Icc j i, msn1Nat i r k * msn2Nat r j k =
      if i = j then (j.factorial : R) else 0 := by
  rcases lt_or_ge i j with hij | hji
  · rw [Finset.Icc_eq_empty (not_le.mpr hij), Finset.sum_empty, ite_eq_right hij.ne]
  · calc
      ∑ r ∈ Finset.Icc j i, msn1Nat i r k * msn2Nat r j k
          = ∑ r ∈ Finset.Icc j i,
              (∑ s ∈ Finset.Icc j i,
                (s.choose r : R) * (-k) ^ (s - r) * (Nat.signedStirlingFirst i s : R)) *
              msn2Nat r j k := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            congr 1
            rw [msn1Nat_def]
            refine Finset.sum_subset
              (fun s hs ↦ Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp hr).1.trans (Finset.mem_Icc.mp hs).1,
                  (Finset.mem_Icc.mp hs).2⟩)
              fun s hs hsr ↦ ?_
            simp only [Finset.mem_Icc, not_and_or] at hs hsr
            simp [Nat.choose_eq_zero_of_lt (by omega : s < r)]
      _ = ∑ s ∈ Finset.Icc j i,
            (Nat.signedStirlingFirst i s : R) *
              ∑ r ∈ Finset.Icc j s, (s.choose r : R) * (-k) ^ (s - r) * msn2Nat r j k := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [Finset.mul_sum]
            have hsub : Finset.Icc j s ⊆ Finset.Icc j i :=
              fun r hr ↦ Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp hr).1,
                  (Finset.mem_Icc.mp hr).2.trans (Finset.mem_Icc.mp hs).2⟩
            refine (Finset.sum_subset hsub fun r hr hrs ↦ ?_).symm.trans
              (Finset.sum_congr rfl fun r _ ↦ ?_)
            · simp only [Finset.mem_Icc, not_and_or] at hr hrs
              simp [Nat.choose_eq_zero_of_lt (by omega : s < r)]
            · ring
      _ = (j.factorial : R) *
            ∑ s ∈ Finset.range (i + 1),
              (Nat.signedStirlingFirst i s : R) * (Nat.stirlingSecond s j : R) := by
            simp_rw [sum_choose_mul_neg_pow_mul_msn2Nat]
            rw [Finset.mul_sum]
            refine (Finset.sum_subset
              (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
              fun s hs hsIcc ↦ ?_).trans (Finset.sum_congr rfl fun s _ ↦ ?_)
            · simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hs hsIcc
              simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : s < j)]
            · ring
      _ = if i = j then (j.factorial : R) else 0 := by
            have horth := congrArg (Int.castRingHom R)
              (Nat.sum_signedStirlingFirst_mul_stirlingSecond i j)
            simp only [map_sum, map_mul, eq_intCast, Int.cast_natCast] at horth
            rw [horth]
            split_ifs <;> simp

/-- Shifted right-inverse identity
$\sum_{r=j}^{i} \frac{b_{i, r, k_1}}{r!}\, c_{r, j, k_2} = \binom{i}{j} (k_1 - k_2)^{i - j}$
over any characteristic-zero field `R`. -/
theorem sum_msn2Nat_div_factorial_mul_msn1Nat_shift {R : Type*} [Field R] [CharZero R]
    (i j : ℕ) (k₁ k₂ : R) :
    ∑ r ∈ Finset.Icc j i, (msn2Nat i r k₁ / (r.factorial : R)) * msn1Nat r j k₂ =
      (i.choose j : R) * (k₁ - k₂) ^ (i - j) := by
  have hp := congrArg (fun p : R[X] ↦ p.comp (X - C k₂))
    (X_add_C_pow_eq_sum_msn2Nat_descPochhammer i k₁)
  have hlhs : ((X + C k₁ : R[X]) ^ i).comp (X - C k₂) = (X + C (k₁ - k₂)) ^ i := by
    rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_eq_add_sub, add_sub_assoc, ← map_sub]
  rw [hlhs, Polynomial.sum_comp] at hp
  have hc := congrArg (fun p : R[X] ↦ p.coeff j) hp
  rw [Polynomial.coeff_X_add_C_pow, Polynomial.finsetSum_coeff] at hc
  have hrhs :
      (∑ r ∈ Finset.range (i + 1),
          ((C (algebraMap ℚ R (1 / (r.factorial : ℚ)) * msn2Nat i r k₁) *
            descPochhammer R r).comp (X - C k₂)).coeff j) =
        ∑ r ∈ Finset.Icc j i, (msn2Nat i r k₁ / (r.factorial : R)) * msn1Nat r j k₂ := by
    have hterm : ∀ r : ℕ,
        ((C (algebraMap ℚ R (1 / (r.factorial : ℚ)) * msn2Nat i r k₁) *
          descPochhammer R r).comp (X - C k₂)).coeff j =
          (msn2Nat i r k₁ / (r.factorial : R)) * msn1Nat r j k₂ := by
      intro r
      rw [Polynomial.mul_comp, Polynomial.C_comp, ← msn1GenPoly_eq_comp_sub,
        Polynomial.coeff_C_mul, coeff_msn1GenPoly]
      congr 1
      rw [one_div, map_inv₀, map_natCast, inv_mul_eq_div]
    simp_rw [hterm]
    rcases lt_or_ge i j with hij | hji
    · rw [Finset.Icc_eq_empty (not_le.mpr hij), Finset.sum_empty]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r < j := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hij
      rw [msn1Nat_eq_zero_of_lt hrj, mul_zero]
    · symm
      refine Finset.sum_subset
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
        fun r hr hrIcc ↦ ?_
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hr hrIcc
      rw [msn1Nat_eq_zero_of_lt (by omega : r < j), mul_zero]
  rw [hrhs] at hc
  linear_combination -hc

/-- Right-inverse orthogonality
$\sum_{r=j}^{i} \frac{b_{i, r, k}}{r!}\, c_{r, j, k} = \delta_{i, j}$ over any
characteristic-zero field `R`. -/
theorem sum_msn2Nat_div_factorial_mul_msn1Nat {R : Type*} [Field R] [CharZero R]
    (i j : ℕ) (k : R) :
    ∑ r ∈ Finset.Icc j i, (msn2Nat i r k / (r.factorial : R)) * msn1Nat r j k =
      if i = j then 1 else 0 := by
  rw [sum_msn2Nat_div_factorial_mul_msn1Nat_shift, sub_self]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right hij.ne, Nat.choose_eq_zero_of_lt hij, Nat.cast_zero, zero_mul]
  · simp
  · rw [ite_eq_right hji.ne', zero_pow (by omega : i - j ≠ 0), mul_zero]

/-- Shifted left-product identity for ordered integer shift parameters $k_1 \le k_2$ and
$j \le i$: $\sum_{r=j}^{i} c_{i, r, k_1}\, b_{r, j, k_2} = i! \binom{k_2 - k_1}{i - j}$ over any
commutative ring `R`. -/
theorem sum_msn1Nat_mul_msn2Nat_le {R : Type*} [CommRing R] {i j : ℕ} (hij : j ≤ i)
    {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    ∑ r ∈ Finset.Icc j i, msn1Nat i r (k₁ : R) * msn2Nat r j (k₂ : R) =
      (i.factorial : R) * (((k₂ - k₁).toNat.choose (i - j) : ℕ) : R) := by
  set d : ℕ := (k₂ - k₁).toNat
  have hk₂ : (k₂ : R) = (k₁ : R) + (d : R) := by
    have hz : k₂ = k₁ + (d : ℤ) := by omega
    simpa only [Int.cast_add, Int.cast_natCast] using congrArg (Int.cast : ℤ → R) hz
  calc
    ∑ r ∈ Finset.Icc j i, msn1Nat i r (k₁ : R) * msn2Nat r j (k₂ : R)
        = ∑ r ∈ Finset.Icc j i,
            msn1Nat i r (k₁ : R) *
              ∑ s ∈ Finset.range (d + 1), (d.choose s : R) * msn2Nat r (j + s) (k₁ : R) := by
          rw [hk₂]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [msn2Nat_add_natCast]
    _ = ∑ s ∈ Finset.range (d + 1),
          (d.choose s : R) *
            ∑ r ∈ Finset.Icc (j + s) i, msn1Nat i r (k₁ : R) * msn2Nat r (j + s) (k₁ : R) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hsub : Finset.Icc (j + s) i ⊆ Finset.Icc j i :=
            fun r hr ↦ Finset.mem_Icc.mpr
              ⟨le_trans (Nat.le_add_right j s) (Finset.mem_Icc.mp hr).1,
                (Finset.mem_Icc.mp hr).2⟩
          refine (Finset.sum_subset hsub fun r hr hrs ↦ ?_).symm.trans
            (Finset.sum_congr rfl fun r _ ↦ ?_)
          · simp only [Finset.mem_Icc, not_and_or] at hr hrs
            rw [msn2Nat_eq_zero_of_lt (by omega : r < j + s), mul_zero, mul_zero]
          · ring
    _ = ∑ s ∈ Finset.range (d + 1),
          (d.choose s : R) * (if i = j + s then ((j + s).factorial : R) else 0) := by
          simp_rw [sum_msn1Nat_mul_msn2Nat]
    _ = (i.factorial : R) * ((d.choose (i - j) : ℕ) : R) := by
          rcases le_or_gt (i - j) d with hle | hgt
          · rw [Finset.sum_eq_single (i - j)]
            · rw [show j + (i - j) = i by omega, ite_eq_left rfl, mul_comm]
            · intro s _ hsne
              rw [ite_eq_right (by omega : ¬i = j + s), mul_zero]
            · intro hmem
              exact absurd (Finset.mem_range.mpr (by omega)) hmem
          · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            rw [ite_eq_right (by omega : ¬i = j + s), mul_zero]

/-- Guarded shifted left-product identity for ordered integer shift parameters $k_1 \le k_2$
across all $i, j \in \mathbb{N}$ over any commutative ring `R`. -/
theorem sum_msn1Nat_mul_msn2Nat_of_le {R : Type*} [CommRing R] (i j : ℕ)
    {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    ∑ r ∈ Finset.Icc j i, msn1Nat i r (k₁ : R) * msn2Nat r j (k₂ : R) =
      if j ≤ i then (i.factorial : R) * (((k₂ - k₁).toNat.choose (i - j) : ℕ) : R) else 0 := by
  split_ifs with hij
  · exact sum_msn1Nat_mul_msn2Nat_le hij hk
  · rw [Finset.Icc_eq_empty hij, Finset.sum_empty]

private lemma descPochhammer_eval_add_one_sub {R : Type*} [CommRing R] (i : ℕ) (x : R) :
    (descPochhammer R (i + 1)).eval (x + 1) - (descPochhammer R (i + 1)).eval x =
      ((i + 1 : ℕ) : R) * (descPochhammer R i).eval x := by
  have h1 : (descPochhammer R (i + 1)).eval (x + 1) = (x + 1) * (descPochhammer R i).eval x := by
    rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, add_sub_cancel_right]
  have h2 : (descPochhammer R (i + 1)).eval x = (descPochhammer R i).eval x * (x - i) := by
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
  rw [h1, h2]
  push_cast
  ring

private lemma alternating_choose_sum_descPochhammer {R : Type*} [CommRing R] :
    ∀ (j i : ℕ) (x : R),
      ∑ t ∈ Finset.range (j + 1),
          (j.choose t : R) * (-1 : R) ^ (j - t) * (descPochhammer R i).eval ((t : R) + x) =
        (i.choose j : R) * (j.factorial : R) * (descPochhammer R (i - j)).eval x
  | 0, i, x => by simp
  | j + 1, 0, x => by
    rw [alternating_choose_sum_succ (fun y : R ↦ (descPochhammer R 0).eval y) j x]
    simp
  | j + 1, i + 1, x => by
    rw [alternating_choose_sum_succ (fun y : R ↦ (descPochhammer R (i + 1)).eval y) j x]
    simp_rw [descPochhammer_eval_add_one_sub]
    have hpull :
        ∑ t ∈ Finset.range (j + 1),
            (j.choose t : R) * (-1 : R) ^ (j - t) *
              (((i + 1 : ℕ) : R) * (descPochhammer R i).eval ((t : R) + x)) =
          ((i + 1 : ℕ) : R) *
            ∑ t ∈ Finset.range (j + 1),
              (j.choose t : R) * (-1 : R) ^ (j - t) *
                (descPochhammer R i).eval ((t : R) + x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hpull, alternating_choose_sum_descPochhammer j i x, Nat.succ_sub_succ_eq_sub]
    have hfac : ((i + 1 : ℕ) : R) * ((i.choose j : R) * (j.factorial : R)) =
        ((i + 1).choose (j + 1) : R) * ((j + 1).factorial : R) := by
      have hn : (i + 1) * (i.choose j * j.factorial) =
          (i + 1).choose (j + 1) * (j + 1).factorial := by
        have h := Nat.succ_descFactorial_succ i j
        rw [Nat.descFactorial_eq_factorial_mul_choose,
          Nat.descFactorial_eq_factorial_mul_choose] at h
        linarith
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hn
    rw [← mul_assoc, hfac]

private lemma smeval_descPochhammer_int_eq_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (descPochhammer ℤ n).smeval x = (descPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
    simp

private lemma sum_msn1Nat_mul_pow_local {R : Type*} [CommRing R] (i : ℕ) (k₁ k₂ : R) :
    ∑ r ∈ Finset.range (i + 1), msn1Nat i r k₁ * k₂ ^ r =
      (descPochhammer R i).eval (k₂ - k₁) := by
  have heval := msn1GenPoly_eval i k₁ k₂
  rw [msn1GenPoly_def, Polynomial.eval_finsetSum] at heval
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    using heval

/-- General shifted left-product identity over any commutative binomial ring `R`:
$\sum_{r=j}^{i} c_{i, r, k_1}\, b_{r, j, k_2} = i! \binom{k_2 - k_1}{i - j}$ for $j \le i$
(and $0$ for $i < j$) for arbitrary shift parameters $k_1, k_2 \in R$. -/
theorem sum_msn1Nat_mul_msn2Nat_general {R : Type*} [CommRing R] [BinomialRing R]
    (i j : ℕ) (k₁ k₂ : R) :
    ∑ r ∈ Finset.Icc j i, msn1Nat i r k₁ * msn2Nat r j k₂ =
      if j ≤ i then (i.factorial : R) * Ring.choose (k₂ - k₁) (i - j) else 0 := by
  split_ifs with hij
  · have hext :
        ∑ r ∈ Finset.Icc j i, msn1Nat i r k₁ * msn2Nat r j k₂ =
          ∑ r ∈ Finset.range (i + 1), msn1Nat i r k₁ * msn2Nat r j k₂ := by
      refine Finset.sum_subset
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
        fun r hr hrIcc ↦ ?_
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or] at hr hrIcc
      rw [msn2Nat_eq_zero_of_lt (by omega : r < j), mul_zero]
    have hcalc :
        ∑ r ∈ Finset.range (i + 1), msn1Nat i r k₁ * msn2Nat r j k₂ =
          (i.choose j : R) * (j.factorial : R) * (descPochhammer R (i - j)).eval (k₂ - k₁) := by
      calc
        ∑ r ∈ Finset.range (i + 1), msn1Nat i r k₁ * msn2Nat r j k₂
            = ∑ r ∈ Finset.range (i + 1),
                msn1Nat i r k₁ *
                  ∑ t ∈ Finset.range (j + 1),
                    (j.choose t : R) * (-1 : R) ^ (j - t) * ((t : R) + k₂) ^ r := by
              simp_rw [msn2Nat_def]
        _ = ∑ t ∈ Finset.range (j + 1),
              (j.choose t : R) * (-1 : R) ^ (j - t) *
                ∑ r ∈ Finset.range (i + 1), msn1Nat i r k₁ * ((t : R) + k₂) ^ r := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
              ring
        _ = ∑ t ∈ Finset.range (j + 1),
              (j.choose t : R) * (-1 : R) ^ (j - t) *
                (descPochhammer R i).eval ((t : R) + (k₂ - k₁)) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [sum_msn1Nat_mul_pow_local, add_sub_assoc]
        _ = (i.choose j : R) * (j.factorial : R) * (descPochhammer R (i - j)).eval (k₂ - k₁) :=
              alternating_choose_sum_descPochhammer j i (k₂ - k₁)
    rw [hext, hcalc, ← smeval_descPochhammer_int_eq_eval,
      Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul, ← mul_assoc]
    congr 1
    simpa only [Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_factorial_mul_factorial hij)
  · rw [Finset.Icc_eq_empty hij, Finset.sum_empty]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness over `ℝ` for matrix inversion and shifted left-product identities:
verifies diagonal and off-diagonal left inversion at `k = 1 / 2`, shifted right inversion at
`(5 / 2, 1 / 2)`, binomial-ring shifted left multiplication at `(3 / 2, 1 / 2)`, and ordered
integer shifts `(-1, 2)`. -/
theorem exists_msn1_inversion_witness :
    ∑ r ∈ Finset.Icc 2 2, msn1Nat 2 r (1 / 2 : ℝ) * msn2Nat r 2 (1 / 2 : ℝ) = 2 ∧
      ∑ r ∈ Finset.Icc 1 3, msn1Nat 3 r (1 / 2 : ℝ) * msn2Nat r 1 (1 / 2 : ℝ) = 0 ∧
      ∑ r ∈ Finset.Icc 1 3,
          (msn2Nat 3 r (5 / 2 : ℝ) / (r.factorial : ℝ)) * msn1Nat r 1 (1 / 2 : ℝ) = 12 ∧
      ∑ r ∈ Finset.Icc 1 2, msn1Nat 2 r (3 / 2 : ℝ) * msn2Nat r 1 (1 / 2 : ℝ) = -2 ∧
      ∑ r ∈ Finset.Icc 1 3,
          msn1Nat 3 r ((-1 : ℤ) : ℝ) * msn2Nat r 1 ((2 : ℤ) : ℝ) = 18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_msn1Nat_mul_msn2Nat]; norm_num
  · rw [sum_msn1Nat_mul_msn2Nat]; norm_num
  · rw [sum_msn2Nat_div_factorial_mul_msn1Nat_shift]; norm_num
  · rw [sum_msn1Nat_mul_msn2Nat_general, ite_eq_left (by decide : 1 ≤ 2),
      show 2 - 1 = 1 from rfl, Ring.choose_one_right]
    norm_num
  · rw [sum_msn1Nat_mul_msn2Nat_le (by decide : 1 ≤ 3) (by decide : (-1 : ℤ) ≤ 2)]; norm_num

end Papers.arxiv_2310_12607
