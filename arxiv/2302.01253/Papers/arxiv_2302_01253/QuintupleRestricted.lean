module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2302_01253.Defs

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Watson's Quintuple Product Identity

This module establishes, in Lean with standard axioms, Watson's quintuple product identity in
general formal power series $R\llbracket X \rrbracket$, in monomial specializations, and as a
literal two-variable identity in $(R[T; T^{-1}])\llbracket X \rrbracket$, used in Sections 4, 6,
and 7 of Cristina Ballantine and Mircea Merca, "$6$-regular partitions: new combinatorial
properties, congruences, and linear inequalities" (`arXiv:2302.01253v1`).

## Main declarations

- **Watson's quintuple product identity**:
  - `watson_quintuple_product`: general formal power-series identity in $R\llbracket X \rrbracket$
    over any commutative ring $R$ equipped with a Hausdorff topology, parameterized by
    $(z, w)$ with vanishing constant terms ($q = z^2 w$).
  - `watson_quintuple_product_X`: monomial specialization $q = X^M$, $z = X^L$ for $1 \le L$ and
    $2 L < M$.
  - `watson_quintuple_product_laurent`: literal two-variable identity in
    $(R[T; T^{-1}])\llbracket X \rrbracket$ with $z = T$ and $q = X$.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 629–633 (`\label{eq:8}`): `watson_quintuple_product`, `watson_quintuple_product_X`,
  `watson_quintuple_product_laurent`.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2302_01253

/-! ### 1. Watson's Quintuple Product Identity -/

section QuintupleHelpers

private lemma nonneg_mul_three_mul_sub_two (n : ℤ) : 0 ≤ n * (3 * n - 2) := by
  rcases le_or_gt n 0 with hn | hn; · nlinarith
  · have hn1 : 1 ≤ n := by omega
    nlinarith

private lemma nonneg_three_mul_add_one_mul_add_one (n : ℤ) : 0 ≤ (3 * n + 1) * (n + 1) := by
  rcases le_or_gt n (-1) with hn | hn
  · rcases eq_or_lt_of_le hn with rfl | hlt; · decide
    · have hn2 : n ≤ -2 := by omega
      nlinarith
  · have hn0 : 0 ≤ n := by omega
    nlinarith

private lemma nonneg_two_mul_mul_add_one (m : ℤ) : 0 ≤ 2 * m * (m + 1) := by
  rcases le_or_gt m (-1) with hm | hm; · nlinarith
  · have hm0 : 0 ≤ m := by omega
    nlinarith

private lemma nonneg_ediv_two_mul_sub_one (r : ℤ) : 0 ≤ r * (r - 1) / 2 := by
  have h0 : 0 ≤ r * (r - 1) := by
    rcases le_or_gt r 0 with hr | hr; · nlinarith
    · have hr1 : 1 ≤ r := by omega
      nlinarith
  exact Int.ediv_nonneg h0 (by decide)

private lemma two_mul_ediv_two_mul_sub_one (r : ℤ) : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
  refine Int.two_mul_ediv_two_of_even ?_; obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' r
  · exact ⟨k * (2 * k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred_nat (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m; · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri_nat m

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {d : ℕ}
    (h : PowerSeries.X ^ (d + 1) ∣ f - g) : PowerSeries.coeff d f = PowerSeries.coeff d g := by
  have h0 : PowerSeries.coeff d (f - g) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma X_pow_dvd_tsum_sub_sum {R ι : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ι → R⟦X⟧} (F : ℕ → Finset ι) (hmono : Monotone F)
    (hF : ∀ d i, i ∉ F d → PowerSeries.X ^ (d + 1) ∣ f i) (d : ℕ) :
    PowerSeries.X ^ (d + 1) ∣ (∑' i, f i) - ∑ i ∈ F d, f i := by
  have hsum : HasSum f (PowerSeries.mk fun n ↦ PowerSeries.coeff n (∑ i ∈ F n, f i)) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
    rw [PowerSeries.coeff_mk, map_sum]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦
      PowerSeries.X_pow_dvd_iff.mp (hF n i hi) n (Nat.lt_succ_self n)
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk; have hkd : k ≤ d := Nat.lt_succ_iff.mp hk
  rw [map_sub, hsum.tsum_eq, PowerSeries.coeff_mk, map_sum, map_sum, sub_eq_zero]
  exact Finset.sum_subset (hmono hkd) fun i _ hi ↦
    PowerSeries.X_pow_dvd_iff.mp (hF k i hi) k (Nat.lt_succ_self k)

private lemma jacobiTerm_neg_z_neg_zw {R : Type*} [CommRing R] (z w : R⟦X⟧) (r : ℤ) :
    QAnalogue.jacobiTerm (-z) (-(z * w)) r =
      (r.negOnePow : R⟦X⟧) * z ^ (r ^ 2).toNat * w ^ (r * (r - 1) / 2).toNat := by
  rw [QAnalogue.jacobiTerm_neg_neg, ← Int.coe_negOnePow]; cases r with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, mul_pow]
    have h1 := two_mul_tri_nat n; have h2 := two_mul_tri_pred_nat n
    have hz_exp : n * (n + 1) / 2 + n * (n - 1) / 2 = ((n : ℤ) ^ 2).toNat := by
      have hsq : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
        rcases n with _ | m
        · rfl
        · simp only [Nat.add_sub_cancel] at h2 ⊢; nlinarith
      rw [hsq, show ((n : ℤ) ^ 2) = ((n ^ 2 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
    have hw_exp : n * (n - 1) / 2 = ((n : ℤ) * ((n : ℤ) - 1) / 2).toNat := by
      rcases n with _ | m
      · rfl
      · simp only [Nat.add_sub_cancel] at h2 ⊢
        have heq : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) =
            2 * (((m + 1) * m / 2 : ℕ) : ℤ) := by push_cast at h2 ⊢; linarith
        rw [heq, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]
    rw [← hz_exp, ← hw_exp, pow_add]; ring
  | negSucc n =>
    simp only [QAnalogue.jacobiTerm_negSucc, mul_pow]
    have h1 := two_mul_tri_nat n
    have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := two_mul_tri_nat (n + 1)
    have hz_exp : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = ((Int.negSucc n) ^ 2).toNat := by
      have hsq : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) ^ 2 := by nlinarith
      rw [hsq, Int.negSucc_eq, show (-(n + 1 : ℤ)) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
    have hw_exp : (n + 1) * (n + 2) / 2 = (Int.negSucc n * (Int.negSucc n - 1) / 2).toNat := by
      have heq : Int.negSucc n * (Int.negSucc n - 1) =
          2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; push_cast at h2 ⊢; nlinarith
      rw [heq, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]
    rw [← hz_exp, ← hw_exp, pow_add]; ring

private lemma jacobiTerm_neg_z4w_neg_w {R : Type*} [CommRing R] (z w : R⟦X⟧) (m : ℤ) :
    QAnalogue.jacobiTerm (-(z ^ 4 * w)) (-w) m =
      (m.negOnePow : R⟦X⟧) * z ^ (2 * m * (m + 1)).toNat * w ^ (m ^ 2).toNat := by
  rw [QAnalogue.jacobiTerm_neg_neg, ← Int.coe_negOnePow]; cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, mul_pow, ← pow_mul]
    have h1 := two_mul_tri_nat n; have h2 := two_mul_tri_pred_nat n
    have hz_exp : 4 * (n * (n + 1) / 2) = (2 * (n : ℤ) * ((n : ℤ) + 1)).toNat := by
      have heq : 4 * (n * (n + 1) / 2) = 2 * n * (n + 1) := by linarith
      rw [heq, show 2 * (n : ℤ) * ((n : ℤ) + 1) = ((2 * n * (n + 1) : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
    have hw_exp : n * (n + 1) / 2 + n * (n - 1) / 2 = ((n : ℤ) ^ 2).toNat := by
      have hsq : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
        rcases n with _ | k
        · rfl
        · simp only [Nat.add_sub_cancel] at h2 ⊢; nlinarith
      rw [hsq, show ((n : ℤ) ^ 2) = ((n ^ 2 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
    rw [hz_exp, ← hw_exp, pow_add]; ring
  | negSucc n =>
    simp only [QAnalogue.jacobiTerm_negSucc, mul_pow, ← pow_mul]
    have h1 := two_mul_tri_nat n
    have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := two_mul_tri_nat (n + 1)
    have hz_exp : 4 * (n * (n + 1) / 2) =
        (2 * Int.negSucc n * (Int.negSucc n + 1)).toNat := by
      have heq : 4 * (n * (n + 1) / 2) = 2 * n * (n + 1) := by linarith
      rw [heq, Int.negSucc_eq, show 2 * -(n + 1 : ℤ) * (-(n + 1 : ℤ) + 1) =
        ((2 * n * (n + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    have hw_exp : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = ((Int.negSucc n) ^ 2).toNat := by
      have hsq : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) ^ 2 := by nlinarith
      rw [hsq, Int.negSucc_eq, show (-(n + 1 : ℤ)) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
    rw [hz_exp, ← hw_exp, pow_add]; ring

private lemma jacobiTerm_neg_u_neg_u_sq {R : Type*} [CommRing R] (u : R⟦X⟧) (j : ℤ) :
    QAnalogue.jacobiTerm (-u) (-(u ^ 2)) j = (j.negOnePow : R⟦X⟧) * u ^ pentagonal j := by
  rw [QAnalogue.jacobiTerm_neg_neg, ← Int.coe_negOnePow]
  have hp := two_mul_natCast_pentagonal j
  cases j with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 2
    have h1 := two_mul_tri_nat n
    have h2 := two_mul_tri_pred_nat n
    rcases n with _ | m
    · simp [pentagonal_def]
    · simp only [Nat.add_sub_cancel] at h2 ⊢
      have hm1 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := h1
      have hm2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := h2
      have hmul : 2 * (pentagonal (m + 1) : ℤ) =
          ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 1) := by
        simpa [Int.ofNat_eq_natCast] using hp
      have hid_int : (2 : ℤ) * (pentagonal (m + 1) : ℤ) =
          (2 : ℤ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) +
            2 * ((2 : ℤ) * (((m + 1) * m / 2 : ℕ) : ℤ)) := by
        have hz1 : (2 : ℤ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) =
            ((m + 1 : ℕ) : ℤ) * ((m + 2 : ℕ) : ℤ) := by exact_mod_cast hm1
        have hz2 : (2 : ℤ) * (((m + 1) * m / 2 : ℕ) : ℤ) =
            ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast hm2
        rw [hmul, hz1, hz2]; push_cast; ring
      have hid : 2 * pentagonal (m + 1) =
          2 * ((m + 1) * (m + 2) / 2 + 2 * ((m + 1) * m / 2)) := by
        have h' : 2 * pentagonal (m + 1) =
            2 * ((m + 1) * (m + 2) / 2) + 2 * (2 * ((m + 1) * m / 2)) := by
          exact_mod_cast hid_int
        omega
      have hnat : pentagonal (m + 1) = (m + 1) * (m + 2) / 2 + 2 * ((m + 1) * m / 2) :=
        Nat.eq_of_mul_eq_mul_left (by decide) hid
      exact_mod_cast hnat.symm
  | negSucc n =>
    simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 2
    have h1 := two_mul_tri_nat n
    have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := two_mul_tri_nat (n + 1)
    have hmul : 2 * (pentagonal (Int.negSucc n) : ℤ) =
        (-(n + 1 : ℤ)) * (3 * -(n + 1 : ℤ) - 1) := by
      simpa [Int.negSucc_eq] using hp
    have hid_int : (2 : ℤ) * (pentagonal (Int.negSucc n) : ℤ) =
        (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) +
          2 * ((2 : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ)) := by
      have hz1 : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) =
          (n : ℤ) * ((n + 1 : ℕ) : ℤ) := by exact_mod_cast h1
      have hz2 : (2 : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) =
          ((n + 1 : ℕ) : ℤ) * ((n + 2 : ℕ) : ℤ) := by exact_mod_cast h2
      rw [hmul, hz1, hz2]; push_cast; ring
    have hid : 2 * pentagonal (Int.negSucc n) =
        2 * (n * (n + 1) / 2 + 2 * ((n + 1) * (n + 2) / 2)) := by
      have h' : 2 * pentagonal (Int.negSucc n) =
          2 * (n * (n + 1) / 2) + 2 * (2 * ((n + 1) * (n + 2) / 2)) := by
        exact_mod_cast hid_int
      omega
    have hnat : pentagonal (Int.negSucc n) = n * (n + 1) / 2 + 2 * ((n + 1) * (n + 2) / 2) :=
      Nat.eq_of_mul_eq_mul_left (by decide) hid
    exact_mod_cast hnat.symm

private lemma tprod_one_sub_pow_succ_eq_tsum_pentagonal {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {u : R⟦X⟧} (hu : PowerSeries.constantCoeff u = 0) :
    (∏' k : ℕ, (1 - u ^ (k + 1))) = ∑' j : ℤ, (j.negOnePow : R⟦X⟧) * u ^ pentagonal j := by
  have hXu : PowerSeries.X ∣ u := PowerSeries.X_dvd_iff.mpr hu
  have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
    (g := fun i : ℕ ↦ 1 - u ^ (i + 1)) fun d ↦ ⟨d, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr ((pow_dvd_pow PowerSeries.X (by omega : d + 1 ≤ i + 1)).trans
        (pow_dvd_pow_of_dvd hXu (i + 1)))⟩
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have hjtp := PowerSeries.jacobi_triple_product (a := -u) (b := -(u ^ 2))
    (by simp [hu]) (by simp [pow_succ, hu])
  have hab : (-u) * -(u ^ 2) = u ^ 3 := by ring
  rw [hab] at hjtp
  have hp0 : (∏' n : ℕ, (1 - (u ^ 3) ^ (n + 1))) = ∏' n : ℕ, (1 - u ^ (3 * n + 2 + 1)) := by
    congr 1; funext n; rw [← pow_mul]; rfl
  have hp1 : (∏' n : ℕ, (1 + (-u) * (u ^ 3) ^ n)) = ∏' n : ℕ, (1 - u ^ (3 * n + 0 + 1)) := by
    congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
  have hp2 : (∏' n : ℕ, (1 + -(u ^ 2) * (u ^ 3) ^ n)) = ∏' n : ℕ, (1 - u ^ (3 * n + 1 + 1)) := by
    congr 1; funext n; rw [← pow_mul, neg_mul, ← pow_add, ← sub_eq_add_neg]
    congr 2; ring_nf
  rw [hp0, hp1, hp2] at hjtp
  calc
    (∏' k : ℕ, (1 - u ^ (k + 1)))
      = (∏' n : ℕ, (1 - u ^ (3 * n + 2 + 1))) * (∏' n : ℕ, (1 - u ^ (3 * n + 0 + 1))) *
          (∏' n : ℕ, (1 - u ^ (3 * n + 1 + 1))) := by rw [hsplit]; ring
    _ = ∑' j : ℤ, QAnalogue.jacobiTerm (-u) (-(u ^ 2)) j := hjtp
    _ = ∑' j : ℤ, (j.negOnePow : R⟦X⟧) * u ^ pentagonal j := by
          congr 1; funext j; exact jacobiTerm_neg_u_neg_u_sq u j

private def quintPhi0 (p : ℤ × ℤ) : ℤ × ℤ := (2 * p.2 - p.1, -p.2 - p.1)
private def quintPhi1 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 1 - 2 * p.2, p.1 + p.2)
private def quintPhi2 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 2 + 2 * p.2, p.1 - p.2)

private lemma quintPhi0_injective : Function.Injective quintPhi0 := by
  rintro ⟨n₁, j₁⟩ ⟨n₂, j₂⟩ h
  simp only [quintPhi0, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

private lemma quintPhi1_injective : Function.Injective quintPhi1 := by
  rintro ⟨n₁, j₁⟩ ⟨n₂, j₂⟩ h
  simp only [quintPhi1, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

private lemma quintPhi2_injective : Function.Injective quintPhi2 := by
  rintro ⟨n₁, j₁⟩ ⟨n₂, j₂⟩ h
  simp only [quintPhi2, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

private lemma mod_three_quintPhi0 (p : ℤ × ℤ) :
    ((quintPhi0 p).1 + 2 * (quintPhi0 p).2) % 3 = 0 := by
  simp only [quintPhi0]; omega

private lemma mod_three_quintPhi1 (p : ℤ × ℤ) :
    ((quintPhi1 p).1 + 2 * (quintPhi1 p).2) % 3 = 1 := by
  simp only [quintPhi1]; omega

private lemma mod_three_quintPhi2 (p : ℤ × ℤ) :
    ((quintPhi2 p).1 + 2 * (quintPhi2 p).2) % 3 = 2 := by
  simp only [quintPhi2]; omega

private lemma quintTerm_prod {R : Type*} [CommRing R] (z w : R⟦X⟧) (r m : ℤ) :
    ((r.negOnePow : R⟦X⟧) * z ^ (r ^ 2).toNat * w ^ (r * (r - 1) / 2).toNat) *
        ((m.negOnePow : R⟦X⟧) * z ^ (2 * m * (m + 1)).toNat * w ^ (m ^ 2).toNat) =
      (((r + m).negOnePow : ℤ) : R⟦X⟧) *
        z ^ (r ^ 2 + 2 * m * (m + 1)).toNat *
        w ^ (r * (r - 1) / 2 + m ^ 2).toNat := by
  have hz1 : 0 ≤ r ^ 2 := sq_nonneg r
  have hz2 : 0 ≤ 2 * m * (m + 1) := nonneg_two_mul_mul_add_one m
  have hw1 : 0 ≤ r * (r - 1) / 2 := nonneg_ediv_two_mul_sub_one r
  have hw2 : 0 ≤ m ^ 2 := sq_nonneg m
  rw [Int.negOnePow_add, Units.val_mul, Int.cast_mul, Int.toNat_add hz1 hz2,
    Int.toNat_add hw1 hw2, pow_add, pow_add]
  ring

private lemma quintTerm_quintPhi0 {R : Type*} [CommRing R] (z w : R⟦X⟧) (n j : ℤ) :
    let p := quintPhi0 (n, j)
    (((p.1 + p.2).negOnePow : ℤ) : R⟦X⟧) *
        z ^ (p.1 ^ 2 + 2 * p.2 * (p.2 + 1)).toNat *
        w ^ (p.1 * (p.1 - 1) / 2 + p.2 ^ 2).toNat =
      (z ^ (n * (3 * n - 2)).toNat * w ^ pentagonal (-n)) *
        ((j.negOnePow : R⟦X⟧) * ((z ^ 2 * w) ^ 2) ^ pentagonal j) := by
  dsimp only [quintPhi0]
  have hsign : (2 * j - n + (-j - n)).negOnePow = j.negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨-n, by ring⟩
  have hpj := two_mul_natCast_pentagonal j
  have hpn := two_mul_natCast_pentagonal_neg n
  have hz_ring : (2 * j - n) ^ 2 + 2 * (-j - n) * (-j - n + 1) =
      n * (3 * n - 2) + 2 * (j * (3 * j - 1)) := by ring
  have hz_int : (2 * j - n) ^ 2 + 2 * (-j - n) * (-j - n + 1) =
      n * (3 * n - 2) + 4 * (pentagonal j : ℤ) := by linarith
  have hz_nat : ((2 * j - n) ^ 2 + 2 * (-j - n) * (-j - n + 1)).toNat =
      (n * (3 * n - 2)).toNat + 4 * pentagonal j := by
    rw [hz_int, Int.toNat_add (nonneg_mul_three_mul_sub_two n) (by positivity)]
    omega
  have hw_two := two_mul_ediv_two_mul_sub_one (2 * j - n)
  have hw_ring : (2 * j - n) * (2 * j - n - 1) + 2 * (-j - n) ^ 2 =
      n * (3 * n + 1) + 2 * (j * (3 * j - 1)) := by ring
  have hw_int : (2 * j - n) * (2 * j - n - 1) / 2 + (-j - n) ^ 2 =
      (pentagonal (-n) : ℤ) + 2 * (pentagonal j : ℤ) := by linarith
  have hw_nat : ((2 * j - n) * (2 * j - n - 1) / 2 + (-j - n) ^ 2).toNat =
      pentagonal (-n) + 2 * pentagonal j := by
    rw [hw_int]; omega
  rw [hsign, hz_nat, hw_nat, pow_add, pow_add]
  simp only [mul_pow, ← pow_mul]
  ring_nf

private lemma quintTerm_quintPhi1 {R : Type*} [CommRing R] (z w : R⟦X⟧) (n j : ℤ) :
    let p := quintPhi1 (n, j)
    (((p.1 + p.2).negOnePow : ℤ) : R⟦X⟧) *
        z ^ (p.1 ^ 2 + 2 * p.2 * (p.2 + 1)).toNat *
        w ^ (p.1 * (p.1 - 1) / 2 + p.2 ^ 2).toNat =
      -(z ^ ((3 * n + 1) * (n + 1)).toNat * w ^ pentagonal (-n)) *
        ((j.negOnePow : R⟦X⟧) * ((z ^ 2 * w) ^ 2) ^ pentagonal j) := by
  dsimp only [quintPhi1]
  have hsign : (n + 1 - 2 * j + (n + j)).negOnePow = -j.negOnePow := by
    have heq : n + 1 - 2 * j + (n + j) = 2 * (n - j) + 1 + j := by ring
    rw [heq, Int.negOnePow_add, Int.negOnePow_two_mul_add_one, neg_one_mul]
  have hpj := two_mul_natCast_pentagonal j
  have hpn := two_mul_natCast_pentagonal_neg n
  have hz_ring : (n + 1 - 2 * j) ^ 2 + 2 * (n + j) * (n + j + 1) =
      (3 * n + 1) * (n + 1) + 2 * (j * (3 * j - 1)) := by ring
  have hz_int : (n + 1 - 2 * j) ^ 2 + 2 * (n + j) * (n + j + 1) =
      (3 * n + 1) * (n + 1) + 4 * (pentagonal j : ℤ) := by linarith
  have hz_nat : ((n + 1 - 2 * j) ^ 2 + 2 * (n + j) * (n + j + 1)).toNat =
      ((3 * n + 1) * (n + 1)).toNat + 4 * pentagonal j := by
    rw [hz_int, Int.toNat_add (nonneg_three_mul_add_one_mul_add_one n) (by positivity)]
    omega
  have hw_two := two_mul_ediv_two_mul_sub_one (n + 1 - 2 * j)
  have hw_ring : (n + 1 - 2 * j) * (n + 1 - 2 * j - 1) + 2 * (n + j) ^ 2 =
      n * (3 * n + 1) + 2 * (j * (3 * j - 1)) := by ring
  have hw_int : (n + 1 - 2 * j) * (n + 1 - 2 * j - 1) / 2 + (n + j) ^ 2 =
      (pentagonal (-n) : ℤ) + 2 * (pentagonal j : ℤ) := by linarith
  have hw_nat : ((n + 1 - 2 * j) * (n + 1 - 2 * j - 1) / 2 + (n + j) ^ 2).toNat =
      pentagonal (-n) + 2 * pentagonal j := by
    rw [hw_int]; omega
  rw [hsign, Units.val_neg, Int.cast_neg, hz_nat, hw_nat, pow_add, pow_add]
  simp only [mul_pow, ← pow_mul]
  ring_nf

private lemma quintTerm_quintPhi2_cancel {R : Type*} [CommRing R] (z w : R⟦X⟧) (n j : ℤ) :
    let p := quintPhi2 (n, j)
    let q := quintPhi2 (n, -1 - j)
    (((p.1 + p.2).negOnePow : ℤ) : R⟦X⟧) *
        z ^ (p.1 ^ 2 + 2 * p.2 * (p.2 + 1)).toNat *
        w ^ (p.1 * (p.1 - 1) / 2 + p.2 ^ 2).toNat +
      (((q.1 + q.2).negOnePow : ℤ) : R⟦X⟧) *
        z ^ (q.1 ^ 2 + 2 * q.2 * (q.2 + 1)).toNat *
        w ^ (q.1 * (q.1 - 1) / 2 + q.2 ^ 2).toNat = 0 := by
  dsimp only [quintPhi2]
  have hz_eq : (n + 2 + 2 * j) ^ 2 + 2 * (n - j) * (n - j + 1) =
      (n + 2 + 2 * (-1 - j)) ^ 2 + 2 * (n - (-1 - j)) * (n - (-1 - j) + 1) := by ring
  have hw1 := two_mul_ediv_two_mul_sub_one (n + 2 + 2 * j)
  have hw2 := two_mul_ediv_two_mul_sub_one (n + 2 + 2 * (-1 - j))
  have hw_eq : (n + 2 + 2 * j) * (n + 2 + 2 * j - 1) / 2 + (n - j) ^ 2 =
      (n + 2 + 2 * (-1 - j)) * (n + 2 + 2 * (-1 - j) - 1) / 2 + (n - (-1 - j)) ^ 2 := by
    have h2 : (n + 2 + 2 * j) * (n + 2 + 2 * j - 1) + 2 * (n - j) ^ 2 =
        (n + 2 + 2 * (-1 - j)) * (n + 2 + 2 * (-1 - j) - 1) + 2 * (n - (-1 - j)) ^ 2 := by ring
    linarith
  have hsign : (n + 2 + 2 * (-1 - j) + (n - (-1 - j))).negOnePow =
      -(n + 2 + 2 * j + (n - j)).negOnePow := by
    have heq : n + 2 + 2 * (-1 - j) + (n - (-1 - j)) =
        (2 * (-j - 1) + 1) + (n + 2 + 2 * j + (n - j)) := by ring
    rw [heq, Int.negOnePow_add, Int.negOnePow_two_mul_add_one, neg_one_mul]
  rw [hz_eq, hw_eq, hsign, Units.val_neg, Int.cast_neg]
  ring

private lemma sum_quintPhi2_eq_zero {R : Type*} [CommRing R] (z w : R⟦X⟧) (N M : ℕ) :
    ∑ x ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(M : ℤ) - 1) M,
      (let p := quintPhi2 x
       (((p.1 + p.2).negOnePow : ℤ) : R⟦X⟧) *
         z ^ (p.1 ^ 2 + 2 * p.2 * (p.2 + 1)).toNat *
         w ^ (p.1 * (p.1 - 1) / 2 + p.2 ^ 2).toNat) = 0 := by
  rw [Finset.sum_product]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  set J := Finset.Icc (-(M : ℤ) - 1) M
  set g : ℤ → R⟦X⟧ := fun j ↦
    let p := quintPhi2 (n, j)
    (((p.1 + p.2).negOnePow : ℤ) : R⟦X⟧) *
      z ^ (p.1 ^ 2 + 2 * p.2 * (p.2 + 1)).toNat *
      w ^ (p.1 * (p.1 - 1) / 2 + p.2 ^ 2).toNat
  have hsplit : J = (J.filter fun j ↦ 0 ≤ j) ∪ (J.filter fun j ↦ j < 0) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter]; exact ⟨fun h ↦
      (le_or_gt 0 j).imp (fun h1 ↦ ⟨h, h1⟩) (fun h1 ↦ ⟨h, h1⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (J.filter fun j ↦ 0 ≤ j) (J.filter fun j ↦ j < 0) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
  rw [hsplit, Finset.sum_union hdisj]
  have hswap : ∑ j ∈ J.filter (fun j ↦ j < 0), g j =
      ∑ j ∈ J.filter (fun j ↦ 0 ≤ j), g (-1 - j) :=
    Finset.sum_nbij' (fun j ↦ -1 - j) (fun j ↦ -1 - j)
      (fun j hj ↦ by simp only [J, Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega)
      (fun j hj ↦ by simp only [J, Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega)
      (fun j _ ↦ by omega) (fun j _ ↦ by omega) (fun _ _ ↦ congrArg g (by omega))
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ quintTerm_quintPhi2_cancel z w n j

end QuintupleHelpers

/-- **Watson's Quintuple Product Identity** in $R\llbracket X \rrbracket$ over any commutative ring
$R$ equipped with a Hausdorff topology: for $z, w \in R\llbracket X \rrbracket$ with vanishing
constant coefficients and $q = z^2 w$,
$$(z, z w, q; q)_\infty \, (z^4 w, w; q^2)_\infty
  = \sum_{n = -\infty}^{\infty} \bigl(z^{n(3n - 2)} - z^{(3n + 1)(n + 1)}\bigr)
      w^{n(3n + 1)/2}.$$ -/
theorem watson_quintuple_product {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {z w : R⟦X⟧} (hz : PowerSeries.constantCoeff z = 0) (hw : PowerSeries.constantCoeff w = 0) :
    (∏' k : ℕ, (1 - z * (z ^ 2 * w) ^ k)) *
        (∏' k : ℕ, (1 - (z * w) * (z ^ 2 * w) ^ k)) *
        (∏' k : ℕ, (1 - (z ^ 2 * w) ^ (k + 1))) *
        (∏' k : ℕ, (1 - (z ^ 4 * w) * (z ^ 2 * w) ^ (2 * k))) *
        (∏' k : ℕ, (1 - w * (z ^ 2 * w) ^ (2 * k))) =
      ∑' n : ℤ,
        (z ^ (n * (3 * n - 2)).toNat - z ^ ((3 * n + 1) * (n + 1)).toNat) *
          w ^ pentagonal (-n) := by
  classical
  set q : R⟦X⟧ := z ^ 2 * w
  have hq0 : PowerSeries.constantCoeff q = 0 := by simp [q, hw]
  have hq2_0 : PowerSeries.constantCoeff (q ^ 2) = 0 := by simp [sq, hq0]
  have hXz : PowerSeries.X ∣ z := PowerSeries.X_dvd_iff.mpr hz
  have hXw : PowerSeries.X ∣ w := PowerSeries.X_dvd_iff.mpr hw
  have hXq2 : PowerSeries.X ∣ q ^ 2 := PowerSeries.X_dvd_iff.mpr hq2_0
  set P2 : R⟦X⟧ := ∏' k : ℕ, (1 - (q ^ 2) ^ (k + 1))
  have hP2_unit : IsUnit P2 := by
    have heq : P2 = ∏' k : ℕ, (1 - q ^ 2 * (q ^ 2) ^ k) := by
      dsimp only [P2]; congr 1; funext k; rw [pow_succ']
    rw [heq]
    exact PowerSeries.isUnit_tprod_one_sub_mul_pow hq2_0 hq2_0
  refine hP2_unit.mul_right_cancel ?_
  have hj1 := PowerSeries.jacobi_triple_product (a := -z) (b := -(z * w))
    (by simp [hz]) (by simp [hw])
  have hab1 : (-z) * -(z * w) = q := by simp only [q]; ring
  rw [hab1] at hj1
  have hj1_p1 : (∏' k : ℕ, (1 + (-z) * q ^ k)) = ∏' k : ℕ, (1 - z * q ^ k) := by
    congr 1; funext k; ring
  have hj1_p2 : (∏' k : ℕ, (1 + -(z * w) * q ^ k)) = ∏' k : ℕ, (1 - (z * w) * q ^ k) := by
    congr 1; funext k; ring
  rw [hj1_p1, hj1_p2] at hj1
  have hj2 := PowerSeries.jacobi_triple_product (a := -(z ^ 4 * w)) (b := -w)
    (by simp [hw]) (by simp [hw])
  have hab2 : -(z ^ 4 * w) * -w = q ^ 2 := by simp only [q]; ring
  rw [hab2] at hj2
  have hj2_p1 : (∏' k : ℕ, (1 + -(z ^ 4 * w) * (q ^ 2) ^ k)) =
      ∏' k : ℕ, (1 - (z ^ 4 * w) * q ^ (2 * k)) := by
    congr 1; funext k; rw [← pow_mul]; ring
  have hj2_p2 : (∏' k : ℕ, (1 + (-w) * (q ^ 2) ^ k)) =
      ∏' k : ℕ, (1 - w * q ^ (2 * k)) := by
    congr 1; funext k; rw [← pow_mul]; ring
  rw [hj2_p1, hj2_p2] at hj2
  have hlhs :
      (∏' k : ℕ, (1 - z * q ^ k)) * (∏' k : ℕ, (1 - (z * w) * q ^ k)) *
          (∏' k : ℕ, (1 - q ^ (k + 1))) * (∏' k : ℕ, (1 - (z ^ 4 * w) * q ^ (2 * k))) *
          (∏' k : ℕ, (1 - w * q ^ (2 * k))) * P2 =
        (∑' r : ℤ, QAnalogue.jacobiTerm (-z) (-(z * w)) r) *
          (∑' m : ℤ, QAnalogue.jacobiTerm (-(z ^ 4 * w)) (-w) m) := by
    calc
      _ = ((∏' k : ℕ, (1 - q ^ (k + 1))) * (∏' k : ℕ, (1 - z * q ^ k)) *
            (∏' k : ℕ, (1 - (z * w) * q ^ k))) *
          (P2 * (∏' k : ℕ, (1 - (z ^ 4 * w) * q ^ (2 * k))) *
            (∏' k : ℕ, (1 - w * q ^ (2 * k)))) := by ring
      _ = _ := by rw [hj1, hj2]
  rw [hlhs, show P2 = ∏' k : ℕ, (1 - (q ^ 2) ^ (k + 1)) from rfl,
    tprod_one_sub_pow_succ_eq_tsum_pentagonal hq2_0]
  set f1 : ℤ → R⟦X⟧ := fun r ↦ QAnalogue.jacobiTerm (-z) (-(z * w)) r
  set f2 : ℤ → R⟦X⟧ := fun m ↦ QAnalogue.jacobiTerm (-(z ^ 4 * w)) (-w) m
  set rhsTerm : ℤ → R⟦X⟧ := fun n ↦
    (z ^ (n * (3 * n - 2)).toNat - z ^ ((3 * n + 1) * (n + 1)).toNat) * w ^ pentagonal (-n)
  set p2Term : ℤ → R⟦X⟧ := fun j ↦ (j.negOnePow : R⟦X⟧) * (q ^ 2) ^ pentagonal j
  set I : ℕ → Finset ℤ := fun B ↦ Finset.Icc (-(B : ℤ)) B
  have hImono : Monotone I := fun a b hab ↦ Finset.Icc_subset_Icc (by omega) (by omega)
  have hgt_abs : ∀ B (x : ℤ), x ∉ I B → (B : ℤ) + 1 ≤ |x| := fun B x hx ↦ by
    dsimp only [I] at hx; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hlt
    · exact le_trans (by omega) (neg_le_abs x)
    · exact le_trans (by omega) (le_abs_self x)
  have hf1_dvd : ∀ B r, r ∉ I B → PowerSeries.X ^ (B + 1) ∣ f1 r := fun B r hr ↦ by
    rw [show f1 r = _ from jacobiTerm_neg_z_neg_zw z w r]
    have h1 := hgt_abs B r hr
    have h2 : ((B + 1 : ℕ) : ℤ) ≤ r ^ 2 := by rw [← sq_abs]; push_cast; nlinarith
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      ((pow_dvd_pow PowerSeries.X (by omega)).trans (pow_dvd_pow_of_dvd hXz _)) _) _
  have hf2_dvd : ∀ B m, m ∉ I B → PowerSeries.X ^ (B + 1) ∣ f2 m := fun B m hm ↦ by
    rw [show f2 m = _ from jacobiTerm_neg_z4w_neg_w z w m]
    have h1 := hgt_abs B m hm
    have h2 : ((B + 1 : ℕ) : ℤ) ≤ m ^ 2 := by rw [← sq_abs]; push_cast; nlinarith
    exact dvd_mul_of_dvd_right
      ((pow_dvd_pow PowerSeries.X (by omega)).trans (pow_dvd_pow_of_dvd hXw _)) _
  have hp_dvd : ∀ B j, j ∉ I B → B + 1 ≤ pentagonal j := fun B j hj ↦ by
    by_contra! hlt
    exact hj (Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le (Nat.le_of_lt_succ hlt)))
  have hrhs_dvd : ∀ B n, n ∉ I B → PowerSeries.X ^ (B + 1) ∣ rhsTerm n := fun B n hn ↦ by
    have hn' : -n ∉ I B := fun h ↦ hn (by simp only [I, Finset.mem_Icc] at h ⊢; omega)
    exact dvd_mul_of_dvd_right
      ((pow_dvd_pow PowerSeries.X (hp_dvd B (-n) hn')).trans (pow_dvd_pow_of_dvd hXw _)) _
  have hp2_dvd : ∀ B j, j ∉ I B → PowerSeries.X ^ (B + 1) ∣ p2Term j := fun B j hj ↦
    dvd_mul_of_dvd_right
      ((pow_dvd_pow PowerSeries.X (hp_dvd B j hj)).trans (pow_dvd_pow_of_dvd hXq2 _)) _
  ext d; set B : ℕ := 8 * d + 10
  have hd_j1 : PowerSeries.X ^ (d + 1) ∣ (∑' r, f1 r) - ∑ r ∈ I B, f1 r :=
    (pow_dvd_pow PowerSeries.X (by omega : d + 1 ≤ B + 1)).trans
      (X_pow_dvd_tsum_sub_sum I hImono hf1_dvd B)
  have hd_j2 : PowerSeries.X ^ (d + 1) ∣ (∑' m, f2 m) - ∑ m ∈ I B, f2 m :=
    (pow_dvd_pow PowerSeries.X (by omega : d + 1 ≤ B + 1)).trans
      (X_pow_dvd_tsum_sub_sum I hImono hf2_dvd B)
  have hd_lhs : PowerSeries.X ^ (d + 1) ∣
      (∑' r, f1 r) * (∑' m, f2 m) - (∑ r ∈ I B, f1 r) * (∑ m ∈ I B, f2 m) := by
    rw [show (∑' r, f1 r) * (∑' m, f2 m) - (∑ r ∈ I B, f1 r) * (∑ m ∈ I B, f2 m) =
      ((∑' r, f1 r) - ∑ r ∈ I B, f1 r) * (∑' m, f2 m) +
      (∑ r ∈ I B, f1 r) * ((∑' m, f2 m) - ∑ m ∈ I B, f2 m) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd_j1 _) (dvd_mul_of_dvd_right hd_j2 _)
  have hd_r1 := X_pow_dvd_tsum_sub_sum I hImono hrhs_dvd d
  have hd_r2 := X_pow_dvd_tsum_sub_sum I hImono hp2_dvd d
  have hd_rhs : PowerSeries.X ^ (d + 1) ∣
      (∑' n, rhsTerm n) * (∑' j, p2Term j) -
        (∑ n ∈ I d, rhsTerm n) * (∑ j ∈ I d, p2Term j) := by
    rw [show (∑' n, rhsTerm n) * (∑' j, p2Term j) -
        (∑ n ∈ I d, rhsTerm n) * (∑ j ∈ I d, p2Term j) =
      ((∑' n, rhsTerm n) - ∑ n ∈ I d, rhsTerm n) * (∑' j, p2Term j) +
      (∑ n ∈ I d, rhsTerm n) * ((∑' j, p2Term j) - ∑ j ∈ I d, p2Term j) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd_r1 _) (dvd_mul_of_dvd_right hd_r2 _)
  rw [coeff_eq_of_X_pow_dvd_sub hd_lhs, coeff_eq_of_X_pow_dvd_sub hd_rhs, Finset.sum_mul_sum,
    ← Finset.sum_product (f := fun x ↦ f1 x.1 * f2 x.2)]
  set S0 : Finset (ℤ × ℤ) := (I d ×ˢ I d).image quintPhi0
  set S1 : Finset (ℤ × ℤ) := (I d ×ˢ I d).image quintPhi1
  set B2 : Finset (ℤ × ℤ) := I (2 * d + 2) ×ˢ Finset.Icc (-(2 * d + 2 : ℤ) - 1) (2 * d + 2)
  set S2 : Finset (ℤ × ℤ) := B2.image quintPhi2
  set S : Finset (ℤ × ℤ) := (S0 ∪ S1) ∪ S2
  have hS_sub : S ⊆ I B ×ˢ I B := fun x hx ↦ by
    simp only [S, S0, S1, S2, B2, I, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_Icc] at hx ⊢
    rcases hx with (⟨⟨n, j⟩, hnj, rfl⟩ | ⟨⟨n, j⟩, hnj, rfl⟩) | ⟨⟨n, j⟩, hnj, rfl⟩
    · simp only [quintPhi0]; omega
    · simp only [quintPhi1]; omega
    · simp only [quintPhi2]; omega
  have hS_out : ∀ x ∈ I B ×ˢ I B, x ∉ S → PowerSeries.coeff d (f1 x.1 * f2 x.2) = 0 := by
    rintro ⟨r, m⟩ _ hnot
    suffices PowerSeries.X ^ (d + 1) ∣ f1 r * f2 m from
      PowerSeries.X_pow_dvd_iff.mp this d (Nat.lt_succ_self d)
    have hmod : (r + 2 * m) % 3 = 0 ∨ (r + 2 * m) % 3 = 1 ∨ (r + 2 * m) % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · set n : ℤ := -((r + 2 * m) / 3); set j : ℤ := -m - n
      have hphi : quintPhi0 (n, j) = (r, m) := by simp only [quintPhi0, Prod.mk.injEq]; omega
      have hnj_not : (n, j) ∉ I d ×ˢ I d := fun hmem ↦ hnot (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(n, j), hmem, hphi⟩)))
      have hterm : f1 r * f2 m =
          (z ^ (n * (3 * n - 2)).toNat * w ^ pentagonal (-n)) * p2Term j := by
        have hr_eq : r = (quintPhi0 (n, j)).1 := (congrArg Prod.fst hphi).symm
        have hm_eq : m = (quintPhi0 (n, j)).2 := (congrArg Prod.snd hphi).symm
        rw [hr_eq, hm_eq, show f1 (quintPhi0 (n, j)).1 = _ from jacobiTerm_neg_z_neg_zw z w _,
          show f2 (quintPhi0 (n, j)).2 = _ from jacobiTerm_neg_z4w_neg_w z w _,
          quintTerm_prod, quintTerm_quintPhi0]
      rw [hterm]; rw [Finset.mem_product, not_and_or] at hnj_not
      rcases hnj_not with hn | hj
      · have hn' : -n ∉ I d := fun h ↦ hn (by simp only [I, Finset.mem_Icc] at h ⊢; omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          ((pow_dvd_pow PowerSeries.X (hp_dvd d (-n) hn')).trans (pow_dvd_pow_of_dvd hXw _)) _) _
      · exact dvd_mul_of_dvd_right (hp2_dvd d j hj) _
    · set n : ℤ := (r + 2 * m) / 3; set j : ℤ := m - n
      have hphi : quintPhi1 (n, j) = (r, m) := by simp only [quintPhi1, Prod.mk.injEq]; omega
      have hnj_not : (n, j) ∉ I d ×ˢ I d := fun hmem ↦ hnot (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(n, j), hmem, hphi⟩)))
      have hterm : f1 r * f2 m =
          -(z ^ ((3 * n + 1) * (n + 1)).toNat * w ^ pentagonal (-n)) * p2Term j := by
        have hr_eq : r = (quintPhi1 (n, j)).1 := (congrArg Prod.fst hphi).symm
        have hm_eq : m = (quintPhi1 (n, j)).2 := (congrArg Prod.snd hphi).symm
        rw [hr_eq, hm_eq, show f1 (quintPhi1 (n, j)).1 = _ from jacobiTerm_neg_z_neg_zw z w _,
          show f2 (quintPhi1 (n, j)).2 = _ from jacobiTerm_neg_z4w_neg_w z w _,
          quintTerm_prod, quintTerm_quintPhi1]
      rw [hterm]; rw [Finset.mem_product, not_and_or] at hnj_not
      rcases hnj_not with hn | hj
      · have hn' : -n ∉ I d := fun h ↦ hn (by simp only [I, Finset.mem_Icc] at h ⊢; omega)
        exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_of_dvd_right
          ((pow_dvd_pow PowerSeries.X (hp_dvd d (-n) hn')).trans (pow_dvd_pow_of_dvd hXw _)) _)) _
      · exact dvd_mul_of_dvd_right (hp2_dvd d j hj) _
    · by_cases hr_in : r ∈ I d
      · by_cases hm_in : m ∈ I d
        · exfalso; set n : ℤ := (r + 2 * m) / 3; set j : ℤ := n - m
          have hphi : quintPhi2 (n, j) = (r, m) := by simp only [quintPhi2, Prod.mk.injEq]; omega
          have hmem : (n, j) ∈ B2 := by
            simp only [I, Finset.mem_Icc] at hr_in hm_in
            simp only [B2, I, Finset.mem_product, Finset.mem_Icc]; omega
          exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(n, j), hmem, hphi⟩))
        · exact dvd_mul_of_dvd_right (hf2_dvd d m hm_in) _
      · exact dvd_mul_of_dvd_left (hf1_dvd d r hr_in) _
  rw [map_sum, ← Finset.sum_subset hS_sub hS_out, ← map_sum]; congr 1
  have hdisj01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun x hx0 hx1 ↦ by
    obtain ⟨p0, _, rfl⟩ := Finset.mem_image.mp hx0; obtain ⟨p1, _, heq⟩ := Finset.mem_image.mp hx1
    have h0 := mod_three_quintPhi0 p0; have h1 := mod_three_quintPhi1 p1; rw [heq] at h1; omega
  have hdisj012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun x hx01 hx2 ↦ by
    obtain ⟨p2, _, rfl⟩ := Finset.mem_image.mp hx2; have h2 := mod_three_quintPhi2 p2
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    · obtain ⟨p0, _, heq⟩ := Finset.mem_image.mp hx0; have := mod_three_quintPhi0 p0
      rw [heq] at this; omega
    · obtain ⟨p1, _, heq⟩ := Finset.mem_image.mp hx1; have := mod_three_quintPhi1 p1
      rw [heq] at this; omega
  rw [Finset.sum_union hdisj012, Finset.sum_union hdisj01,
    Finset.sum_image (quintPhi0_injective.injOn), Finset.sum_image (quintPhi1_injective.injOn),
    Finset.sum_image (quintPhi2_injective.injOn)]
  have hsum2 : ∑ x ∈ B2, f1 (quintPhi2 x).1 * f2 (quintPhi2 x).2 = 0 := by
    have hcongr : ∑ x ∈ B2, f1 (quintPhi2 x).1 * f2 (quintPhi2 x).2 =
        ∑ x ∈ B2, (let p := quintPhi2 x; (((p.1 + p.2).negOnePow : ℤ) : R⟦X⟧) *
          z ^ (p.1 ^ 2 + 2 * p.2 * (p.2 + 1)).toNat *
          w ^ (p.1 * (p.1 - 1) / 2 + p.2 ^ 2).toNat) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [show f1 (quintPhi2 x).1 = _ from jacobiTerm_neg_z_neg_zw z w _,
          show f2 (quintPhi2 x).2 = _ from jacobiTerm_neg_z4w_neg_w z w _, quintTerm_prod]
    rw [hcongr]; exact sum_quintPhi2_eq_zero z w (2 * d + 2) (2 * d + 2)
  have hsum0 : ∑ x ∈ I d ×ˢ I d, f1 (quintPhi0 x).1 * f2 (quintPhi0 x).2 =
      (∑ n ∈ I d, z ^ (n * (3 * n - 2)).toNat * w ^ pentagonal (-n)) *
        (∑ j ∈ I d, p2Term j) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product (f := fun x ↦
      z ^ (x.1 * (3 * x.1 - 2)).toNat * w ^ pentagonal (-x.1) * p2Term x.2)]
    refine Finset.sum_congr rfl fun ⟨n, j⟩ _ ↦ ?_
    rw [show f1 (quintPhi0 (n, j)).1 = _ from jacobiTerm_neg_z_neg_zw z w _,
      show f2 (quintPhi0 (n, j)).2 = _ from jacobiTerm_neg_z4w_neg_w z w _,
      quintTerm_prod, quintTerm_quintPhi0]
  have hsum1 : ∑ x ∈ I d ×ˢ I d, f1 (quintPhi1 x).1 * f2 (quintPhi1 x).2 =
      -(∑ n ∈ I d, z ^ ((3 * n + 1) * (n + 1)).toNat * w ^ pentagonal (-n)) *
        (∑ j ∈ I d, p2Term j) := by
    rw [neg_mul, Finset.sum_mul_sum, ← Finset.sum_neg_distrib, Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show f1 (quintPhi1 (n, j)).1 = _ from jacobiTerm_neg_z_neg_zw z w _,
      show f2 (quintPhi1 (n, j)).2 = _ from jacobiTerm_neg_z4w_neg_w z w _,
      quintTerm_prod, quintTerm_quintPhi1]; ring
  rw [hsum0, hsum1, hsum2, add_zero, ← add_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; simp only [rhsTerm]; ring

/-- Monomial specialization of Watson's quintuple product identity in $R\llbracket X \rrbracket$:
for $1 \le L$ and $2 L < M$ (setting $q = X^M$ and $z = X^L$),
$$(X^L, X^{M - L}, X^M; X^M)_\infty \, (X^{M + 2 L}, X^{M - 2 L}; X^{2 M})_\infty
  = \sum_{n = -\infty}^{\infty} \bigl(X^{M n(3n + 1)/2 - 3 L n}
      - X^{M n(3n + 1)/2 + L(3n + 1)}\bigr).$$ -/
theorem watson_quintuple_product_X (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {M L : ℕ} (hL : 1 ≤ L) (hML : 2 * L < M) :
    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (M * k + L))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (M * k + (M - L)))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (M * (k + 1)))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * M * k + (M + 2 * L)))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * M * k + (M - 2 * L)))) =
      ∑' n : ℤ,
        ((PowerSeries.X : R⟦X⟧) ^ ((M : ℤ) * (pentagonal (-n) : ℤ) - 3 * (L : ℤ) * n).toNat -
          (PowerSeries.X : R⟦X⟧) ^
            ((M : ℤ) * (pentagonal (-n) : ℤ) + (L : ℤ) * (3 * n + 1)).toNat) := by
  have hz0 : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ L) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have hw0 : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ (M - 2 * L)) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have hwqp := watson_quintuple_product hz0 hw0
  have hq : ((PowerSeries.X : R⟦X⟧) ^ L) ^ 2 * (PowerSeries.X : R⟦X⟧) ^ (M - 2 * L) =
      (PowerSeries.X : R⟦X⟧) ^ M := by rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hq] at hwqp
  have hp1 : (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ L * ((PowerSeries.X : R⟦X⟧) ^ M) ^ k)) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (M * k + L)) :=
    tprod_congr fun k ↦ by rw [← pow_mul, ← pow_add, add_comm]
  have hp2 : (∏' k : ℕ, (1 - ((PowerSeries.X : R⟦X⟧) ^ L * (PowerSeries.X : R⟦X⟧) ^ (M - 2 * L)) *
        ((PowerSeries.X : R⟦X⟧) ^ M) ^ k)) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (M * k + (M - L))) :=
    tprod_congr fun k ↦ by rw [← pow_mul, ← pow_add, ← pow_add]; congr 2; omega
  have hp3 : (∏' k : ℕ, (1 - ((PowerSeries.X : R⟦X⟧) ^ M) ^ (k + 1))) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (M * (k + 1))) :=
    tprod_congr fun k ↦ by rw [← pow_mul]
  have hp4 : (∏' k : ℕ, (1 - (((PowerSeries.X : R⟦X⟧) ^ L) ^ 4 *
        (PowerSeries.X : R⟦X⟧) ^ (M - 2 * L)) * ((PowerSeries.X : R⟦X⟧) ^ M) ^ (2 * k))) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * M * k + (M + 2 * L))) :=
    tprod_congr fun k ↦ by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 2
      have hmk : M * (2 * k) = 2 * M * k := by ring
      omega
  have hp5 : (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (M - 2 * L) *
        ((PowerSeries.X : R⟦X⟧) ^ M) ^ (2 * k))) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * M * k + (M - 2 * L))) :=
    tprod_congr fun k ↦ by
      rw [← pow_mul, ← pow_add]; congr 2
      have hmk : M * (2 * k) = 2 * M * k := by ring
      omega
  rw [hp1, hp2, hp3, hp4, hp5] at hwqp; rw [hwqp]; congr 1; funext n
  rw [sub_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have hpn := two_mul_natCast_pentagonal_neg n
  have hdiff1 : n * (3 * n - 2) - 2 * (pentagonal (-n) : ℤ) = -3 * n := by linarith
  have hdiff2 : (3 * n + 1) * (n + 1) - 2 * (pentagonal (-n) : ℤ) = 3 * n + 1 := by linarith
  have he1 : L * (n * (3 * n - 2)).toNat + (M - 2 * L) * pentagonal (-n) =
      ((M : ℤ) * (pentagonal (-n) : ℤ) - 3 * (L : ℤ) * n).toNat := by
    have hn1 := nonneg_mul_three_mul_sub_two n
    have hz_eq : ((L * (n * (3 * n - 2)).toNat + (M - 2 * L) * pentagonal (-n) : ℕ) : ℤ) =
        (M : ℤ) * (pentagonal (-n) : ℤ) - 3 * (L : ℤ) * n := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hn1,
        Nat.cast_sub (by omega : 2 * L ≤ M), Nat.cast_mul, Nat.cast_ofNat]
      linear_combination (L : ℤ) * hdiff1
    rw [← hz_eq, Int.toNat_natCast]
  have he2 : L * ((3 * n + 1) * (n + 1)).toNat + (M - 2 * L) * pentagonal (-n) =
      ((M : ℤ) * (pentagonal (-n) : ℤ) + (L : ℤ) * (3 * n + 1)).toNat := by
    have hn2 := nonneg_three_mul_add_one_mul_add_one n
    have hz_eq : ((L * ((3 * n + 1) * (n + 1)).toNat + (M - 2 * L) * pentagonal (-n) : ℕ) : ℤ) =
        (M : ℤ) * (pentagonal (-n) : ℤ) + (L : ℤ) * (3 * n + 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hn2,
        Nat.cast_sub (by omega : 2 * L ≤ M), Nat.cast_mul, Nat.cast_ofNat]
      linear_combination (L : ℤ) * hdiff2
    rw [← hz_eq, Int.toNat_natCast]
  rw [he1, he2]

section LaurentQuintupleHelpers

private def IsGradeNonneg {R : Type*} [CommRing R] (P : Polynomial (LaurentPolynomial R)) : Prop :=
  ∀ (b : ℕ) (e : ℤ), (P.coeff b).coeff e ≠ 0 → 0 ≤ 3 * (b : ℤ) + e

private noncomputable def gradeShift {R : Type*} [CommRing R]
    (P : Polynomial (LaurentPolynomial R)) : (LaurentPolynomial R)⟦X⟧ :=
  PowerSeries.mk fun m ↦ ∑ b ∈ Finset.range (P.natDegree + 1),
    LaurentPolynomial.C ((P.coeff b).coeff ((m : ℤ) - 3 * (b : ℤ))) *
      LaurentPolynomial.T ((m : ℤ) - 3 * (b : ℤ))

private lemma coeff_C_mul_T {R : Type*} [CommRing R] (r : R) (n e : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T n).coeff e = if n = e then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]; exact Finsupp.single_apply

private lemma coeff_coeff_gradeShift {R : Type*} [CommRing R]
    (P : Polynomial (LaurentPolynomial R)) (m : ℕ) (e : ℤ) :
    ((gradeShift P).coeff m).coeff e =
      if 0 ≤ (m : ℤ) - e ∧ 3 ∣ (m : ℤ) - e then (P.coeff (((m : ℤ) - e).toNat / 3)).coeff e
      else 0 := by
  rw [gradeShift, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [coeff_C_mul_T]
  by_cases hcond : 0 ≤ (m : ℤ) - e ∧ 3 ∣ (m : ℤ) - e
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    set b0 : ℕ := ((m : ℤ) - e).toNat / 3
    have hb0_eq : (m : ℤ) - 3 * (b0 : ℤ) = e := by
      obtain ⟨k, hk⟩ := hcond.2; have hk0 : 0 ≤ k := by omega
      have htn : ((m : ℤ) - e).toNat = 3 * k.toNat := by omega
      have hb0_k : b0 = k.toNat := by simp [b0, htn]
      omega
    by_cases hle : b0 < P.natDegree + 1
    · rw [Finset.sum_eq_single b0]
      · simp [hb0_eq]
      · intro b _ hbne; have hne : (m : ℤ) - 3 * (b : ℤ) ≠ e := by omega
        simp [hne]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hle) hnot
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < b0)]
      change (∑ x ∈ Finset.range (P.natDegree + 1), _) = (0 : R)
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hb_lt := Finset.mem_range.mp hb; have hne : (m : ℤ) - 3 * (b : ℤ) ≠ e := by omega
      simp [hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : (m : ℤ) - 3 * (b : ℤ) ≠ e := fun heq ↦ hcond ⟨by omega, ⟨(b : ℤ), by omega⟩⟩
    simp [hne]

private lemma coeff_gradeShift_recover {R : Type*} [CommRing R]
    (P : Polynomial (LaurentPolynomial R)) (d : ℕ) {e : ℤ} (h : 0 ≤ 3 * (d : ℤ) + e) :
    ((gradeShift P).coeff (3 * (d : ℤ) + e).toNat).coeff e = (P.coeff d).coeff e := by
  rw [coeff_coeff_gradeShift]
  have hsub : (((3 * (d : ℤ) + e).toNat : ℤ) - e) = 3 * (d : ℤ) := by omega
  have hcond : 0 ≤ (((3 * (d : ℤ) + e).toNat : ℤ) - e) ∧
      3 ∣ (((3 * (d : ℤ) + e).toNat : ℤ) - e) := ⟨by omega, ⟨d, hsub⟩⟩
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc, hsub, show (3 * (d : ℤ)).toNat / 3 = d by omega]

private lemma gradeShift_zero {R : Type*} [CommRing R] :
    gradeShift (0 : Polynomial (LaurentPolynomial R)) = 0 := by
  ext m e; change ((gradeShift 0).coeff m).coeff e = 0
  rw [coeff_coeff_gradeShift]; split_ifs <;> rfl

private lemma gradeShift_add {R : Type*} [CommRing R] (P Q : Polynomial (LaurentPolynomial R)) :
    gradeShift (P + Q) = gradeShift P + gradeShift Q := by
  ext m e; change ((gradeShift (P + Q)).coeff m).coeff e =
    ((gradeShift P).coeff m).coeff e + ((gradeShift Q).coeff m).coeff e
  rw [coeff_coeff_gradeShift, coeff_coeff_gradeShift, coeff_coeff_gradeShift]
  split_ifs; · rw [Polynomial.coeff_add]; rfl
  simp

private lemma gradeShift_neg {R : Type*} [CommRing R] (P : Polynomial (LaurentPolynomial R)) :
    gradeShift (-P) = -gradeShift P := by
  ext m e; change ((gradeShift (-P)).coeff m).coeff e = -((gradeShift P).coeff m).coeff e
  rw [coeff_coeff_gradeShift, coeff_coeff_gradeShift]
  split_ifs; · rw [Polynomial.coeff_neg]; rfl
  simp

private lemma gradeShift_sub {R : Type*} [CommRing R] (P Q : Polynomial (LaurentPolynomial R)) :
    gradeShift (P - Q) = gradeShift P - gradeShift Q := by
  rw [sub_eq_add_neg, gradeShift_add, gradeShift_neg, ← sub_eq_add_neg]

private lemma gradeShift_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial (LaurentPolynomial R)) :
    gradeShift (∑ i ∈ s, f i) = ∑ i ∈ s, gradeShift (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact gradeShift_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, gradeShift_add, ih, Finset.sum_insert ha]

private lemma gradeShift_monomial {R : Type*} [CommRing R] (b : ℕ) (r : R) {e : ℤ}
    (he : 0 ≤ 3 * (b : ℤ) + e) :
    gradeShift (Polynomial.monomial b (LaurentPolynomial.C r * LaurentPolynomial.T e)) =
      PowerSeries.C (LaurentPolynomial.C r * LaurentPolynomial.T e) *
        (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * (b : ℤ) + e).toNat := by
  ext m e'; rw [coeff_coeff_gradeShift, PowerSeries.coeff_C_mul_X_pow]
  by_cases hm : m = (3 * (b : ℤ) + e).toNat
  · subst hm; rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, coeff_C_mul_T]
    by_cases hee : e = e'
    · subst hee
      have hsub : (((3 * (b : ℤ) + e).toNat : ℤ) - e) = 3 * (b : ℤ) := by omega
      have hcond : 0 ≤ (((3 * (b : ℤ) + e).toNat : ℤ) - e) ∧
          3 ∣ (((3 * (b : ℤ) + e).toNat : ℤ) - e) := ⟨by omega, ⟨b, hsub⟩⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, hsub,
        show (3 * (b : ℤ)).toNat / 3 = b by omega, Polynomial.coeff_monomial_same,
        coeff_C_mul_T, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hee]; split_ifs
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs
        · rw [coeff_C_mul_T, ite_eq_right_iff.mpr fun hc ↦ absurd hc hee]
        · rfl
      · rfl
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hm]; change _ = (0 : R)
    split_ifs with hcond
    · rw [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs with hb
      · subst hb; obtain ⟨k, hk⟩ := hcond.2; have hne : e ≠ e' := by omega
        rw [coeff_C_mul_T, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
      · rfl
    · rfl

private lemma gradeShift_one {R : Type*} [CommRing R] :
    gradeShift (1 : Polynomial (LaurentPolynomial R)) = 1 := by
  have h1 : (1 : Polynomial (LaurentPolynomial R)) =
      Polynomial.monomial 0 (LaurentPolynomial.C 1 * LaurentPolynomial.T 0) := by simp
  rw [h1, gradeShift_monomial 0 1 (by omega)]; simp

private lemma poly_coeff_sum {A ι : Type*} [Semiring A] (s : Finset ι) (f : ι → Polynomial A)
    (b : ℕ) : (∑ i ∈ s, f i).coeff b = ∑ i ∈ s, (f i).coeff b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma eq_sum_monomial_laurent {R : Type*} [CommRing R]
    (P : Polynomial (LaurentPolynomial R)) :
    P = ∑ b ∈ Finset.range (P.natDegree + 1),
      ∑ e ∈ (P.coeff b).coeff.support,
        Polynomial.monomial b (LaurentPolynomial.C ((P.coeff b).coeff e) *
          LaurentPolynomial.T e) := by
  ext b e; rw [poly_coeff_sum]
  simp_rw [poly_coeff_sum, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hb : b < P.natDegree + 1
  · rw [Finset.sum_eq_single b]
    · simp_rw [ite_true]; rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      simp_rw [coeff_C_mul_T]
      by_cases he : e ∈ (P.coeff b).coeff.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [hne]
        · exact fun hnot ↦ absurd he hnot
      · rw [Finsupp.notMem_support_iff.mp he]
        refine (Finset.sum_eq_zero fun e' he' ↦ ?_).symm
        have hne : e' ≠ e := fun h ↦ he (h ▸ he'); simp [hne]
    · intro b' _ hbne; rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hbne]]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr hb) hnot
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < b)]; symm
    have h0 : (∑ x ∈ Finset.range (P.natDegree + 1),
        ∑ x_1 ∈ (P.coeff x).coeff.support,
          if x = b then LaurentPolynomial.C ((P.coeff x).coeff x_1) * LaurentPolynomial.T x_1
          else 0) = 0 := Finset.sum_eq_zero fun b' hb' ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        have : b' ≠ b := by have := Finset.mem_range.mp hb'; omega
        simp [this]
    rw [h0]

private lemma isGradeNonneg_one {R : Type*} [CommRing R] :
    IsGradeNonneg (1 : Polynomial (LaurentPolynomial R)) := by
  intro b e hne; rw [Polynomial.coeff_one] at hne; split_ifs at hne with hb
  · subst hb; rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply] at hne
    by_cases he : (0 : ℤ) = e
    · subst he; decide
    · simp only [he, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  · exact absurd rfl hne

private lemma isGradeNonneg_mul {R : Type*} [CommRing R]
    {P Q : Polynomial (LaurentPolynomial R)} (hP : IsGradeNonneg P) (hQ : IsGradeNonneg Q) :
    IsGradeNonneg (P * Q) := by
  intro b e hne; rw [Polynomial.coeff_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hne
  obtain ⟨⟨b₁, b₂⟩, hb, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_antidiagonal] at hb; change ((P.coeff b₁ * Q.coeff b₂).coeff e) ≠ 0 at hne'
  rw [AddMonoidAlgebra.coeff_mul] at hne'
  obtain ⟨e₁, he₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  obtain ⟨e₂, he₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  dsimp only at hne2; split_ifs at hne2 with hsum
  · have := hP b₁ e₁ (left_ne_zero_of_mul hne2); have := hQ b₂ e₂ (right_ne_zero_of_mul hne2); omega
  · exact absurd rfl hne2

private lemma gradeShift_mul {R : Type*} [CommRing R]
    {P Q : Polynomial (LaurentPolynomial R)} (hP : IsGradeNonneg P) (hQ : IsGradeNonneg Q) :
    gradeShift (P * Q) = gradeShift P * gradeShift Q := by
  conv_lhs => rw [eq_sum_monomial_laurent P, eq_sum_monomial_laurent Q]
  conv_rhs => rw [eq_sum_monomial_laurent P, eq_sum_monomial_laurent Q]
  simp only [Finset.sum_mul, Finset.mul_sum, gradeShift_sum]
  refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun e₂ he₂ ↦
    Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
  rw [Finsupp.mem_support_iff] at he₁ he₂; have h1 := hP b₁ e₁ he₁; have h2 := hQ b₂ e₂ he₂
  have hm : Polynomial.monomial b₁
        (LaurentPolynomial.C ((P.coeff b₁).coeff e₁) * LaurentPolynomial.T e₁) *
      Polynomial.monomial b₂
        (LaurentPolynomial.C ((Q.coeff b₂).coeff e₂) * LaurentPolynomial.T e₂) =
    Polynomial.monomial (b₁ + b₂)
      (LaurentPolynomial.C (((P.coeff b₁).coeff e₁) * ((Q.coeff b₂).coeff e₂)) *
        LaurentPolynomial.T (e₁ + e₂)) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    have hcoef : (LaurentPolynomial.C ((P.coeff b₁).coeff e₁) * LaurentPolynomial.T e₁) *
          (LaurentPolynomial.C ((Q.coeff b₂).coeff e₂) * LaurentPolynomial.T e₂) =
        LaurentPolynomial.C (((P.coeff b₁).coeff e₁) * ((Q.coeff b₂).coeff e₂)) *
          LaurentPolynomial.T (e₁ + e₂) := by rw [map_mul, LaurentPolynomial.T_add]; ring
    calc
      (Polynomial.C (LaurentPolynomial.C ((P.coeff b₁).coeff e₁) * LaurentPolynomial.T e₁) *
            Polynomial.X ^ b₁) *
          (Polynomial.C (LaurentPolynomial.C ((Q.coeff b₂).coeff e₂) * LaurentPolynomial.T e₂) *
            Polynomial.X ^ b₂)
        = (Polynomial.C (LaurentPolynomial.C ((P.coeff b₁).coeff e₁) * LaurentPolynomial.T e₁) *
            Polynomial.C (LaurentPolynomial.C ((Q.coeff b₂).coeff e₂) * LaurentPolynomial.T e₂)) *
            (Polynomial.X ^ b₁ * Polynomial.X ^ b₂) := mul_mul_mul_comm _ _ _ _
      _ = _ := by rw [← Polynomial.C_mul, ← pow_add, hcoef]
  rw [hm, gradeShift_monomial _ _ (by omega), gradeShift_monomial _ _ h1,
    gradeShift_monomial _ _ h2]
  have htn : (3 * ((b₁ + b₂ : ℕ) : ℤ) + (e₁ + e₂)).toNat =
      (3 * (b₁ : ℤ) + e₁).toNat + (3 * (b₂ : ℤ) + e₂).toNat := by omega
  have hC : LaurentPolynomial.C (((P.coeff b₁).coeff e₁) * ((Q.coeff b₂).coeff e₂)) *
        LaurentPolynomial.T (e₁ + e₂) =
      (LaurentPolynomial.C ((P.coeff b₁).coeff e₁) * LaurentPolynomial.T e₁) *
        (LaurentPolynomial.C ((Q.coeff b₂).coeff e₂) * LaurentPolynomial.T e₂) := by
    rw [map_mul, LaurentPolynomial.T_add]; ring
  rw [htn, hC, map_mul, pow_add]; ring

private lemma isGradeNonneg_prod {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial (LaurentPolynomial R)) (hf : ∀ i ∈ s, IsGradeNonneg (f i)) :
    IsGradeNonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isGradeNonneg_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isGradeNonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma gradeShift_prod {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial (LaurentPolynomial R)) (hf : ∀ i ∈ s, IsGradeNonneg (f i)) :
    gradeShift (∏ i ∈ s, f i) = ∏ i ∈ s, gradeShift (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact gradeShift_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      gradeShift_mul (hf a (Finset.mem_insert_self a s))
        (isGradeNonneg_prod s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma isGradeNonneg_one_sub_monomial_T {R : Type*} [CommRing R] (k : ℕ) {a : ℤ}
    (ha : 0 ≤ 3 * (k : ℤ) + a) :
    IsGradeNonneg (1 - Polynomial.monomial k (LaurentPolynomial.T a : LaurentPolynomial R)) := by
  intro b e hne; rw [Polynomial.coeff_sub] at hne
  change ((1 : Polynomial (LaurentPolynomial R)).coeff b).coeff e -
    ((Polynomial.monomial k (LaurentPolynomial.T a : LaurentPolynomial R)).coeff b).coeff e ≠ 0
      at hne
  by_cases h1 : ((1 : Polynomial (LaurentPolynomial R)).coeff b).coeff e ≠ 0
  · exact isGradeNonneg_one b e h1
  · push Not at h1; rw [h1, zero_sub, neg_ne_zero, Polynomial.coeff_monomial] at hne
    rw [Finsupp.single_apply] at hne
    split_ifs at hne with hkb
    · subst hkb; rw [LaurentPolynomial.T_apply] at hne
      by_cases hae : a = e
      · subst hae; exact ha
      · simp [hae] at hne
    · exact absurd rfl hne

private lemma gradeShift_one_sub_monomial_T {R : Type*} [CommRing R] (k : ℕ) {a : ℤ}
    (ha : 0 ≤ 3 * (k : ℤ) + a) :
    gradeShift (1 - Polynomial.monomial k (LaurentPolynomial.T a : LaurentPolynomial R)) =
      1 - PowerSeries.C (LaurentPolynomial.T a) *
        (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * (k : ℤ) + a).toNat := by
  have hT : (LaurentPolynomial.T a : LaurentPolynomial R) =
      LaurentPolynomial.C 1 * LaurentPolynomial.T a := by simp
  rw [gradeShift_sub, gradeShift_one, hT, gradeShift_monomial k 1 ha, ← hT]

private lemma dvd_tprod_sub_prod_range {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S]
    {g : ℕ → S⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → PowerSeries.X ^ (d + 1) ∣ g i - 1)
    (d N : ℕ) (hN : ∀ i, N ≤ i → PowerSeries.X ^ (d + 1) ∣ g i - 1) :
    PowerSeries.X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun n ↦ Finset.range (B n)) fun n i hi ↦
      hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, hp.tprod_eq, PowerSeries.coeff_mk, sub_eq_zero]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (le_max_left (B k) N)) fun i hi ↦
      hB k i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (le_max_right (B k) N)) fun i hi ↦
        (pow_dvd_pow PowerSeries.X (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
          (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma dvd_prod_five_sub {S : Type*} [CommRing S] {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : S⟦X⟧}
    {d : ℕ} (h₁ : PowerSeries.X ^ (d + 1) ∣ a₁ - b₁) (h₂ : PowerSeries.X ^ (d + 1) ∣ a₂ - b₂)
    (h₃ : PowerSeries.X ^ (d + 1) ∣ a₃ - b₃) (h₄ : PowerSeries.X ^ (d + 1) ∣ a₄ - b₄)
    (h₅ : PowerSeries.X ^ (d + 1) ∣ a₅ - b₅) :
    PowerSeries.X ^ (d + 1) ∣ a₁ * a₂ * a₃ * a₄ * a₅ - b₁ * b₂ * b₃ * b₄ * b₅ := by
  rw [show a₁ * a₂ * a₃ * a₄ * a₅ - b₁ * b₂ * b₃ * b₄ * b₅ =
    (a₁ - b₁) * (a₂ * a₃ * a₄ * a₅) + b₁ * (a₂ - b₂) * (a₃ * a₄ * a₅) +
    (b₁ * b₂) * (a₃ - b₃) * (a₄ * a₅) + (b₁ * b₂ * b₃) * (a₄ - b₄) * a₅ +
    (b₁ * b₂ * b₃ * b₄) * (a₅ - b₅) by ring]
  refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h₁ _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₂ _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₃ _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₄ _) _))
    (dvd_mul_of_dvd_right h₅ _)

private lemma poly_coe_sum {A ι : Type*} [CommSemiring A] (s : Finset ι) (f : ι → Polynomial A) :
    ((∑ i ∈ s, f i : Polynomial A) : A⟦X⟧) = ∑ i ∈ s, (f i : A⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coe_add, ih, Finset.sum_insert ha]

private lemma poly_coe_prod {A ι : Type*} [CommSemiring A] (s : Finset ι) (f : ι → Polynomial A) :
    ((∏ i ∈ s, f i : Polynomial A) : A⟦X⟧) = ∏ i ∈ s, (f i : A⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Polynomial.coe_mul, ih, Finset.prod_insert ha]

private lemma dvd_tprod_one_sub_mul_pow_sub_prod {S : Type*} [CommRing S] [TopologicalSpace S]
    [T2Space S] (c : S⟦X⟧) {a b d N : ℕ} (ha : 1 ≤ a) (hdN : d + 1 ≤ a * N + b) :
    PowerSeries.X ^ (d + 1) ∣
      (∏' k : ℕ, (1 - c * (PowerSeries.X : S⟦X⟧) ^ (a * k + b))) -
        ∏ k ∈ Finset.range N, (1 - c * (PowerSeries.X : S⟦X⟧) ^ (a * k + b)) := by
  refine dvd_tprod_sub_prod_range (fun m ↦ ⟨m + 1, fun i hi ↦ ?_⟩) d N fun i hi ↦ ?_
  · rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _)
  · rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _)

private lemma coe_monomial_T {R : Type*} [CommRing R] (b : ℕ) (a : ℤ) :
    ((Polynomial.monomial b (LaurentPolynomial.T a : LaurentPolynomial R) :
      Polynomial (LaurentPolynomial R)) : (LaurentPolynomial R)⟦X⟧) =
      PowerSeries.C (LaurentPolynomial.T a) * (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ b := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X]

private lemma coe_prod_one_sub_monomial_T {R : Type*} [CommRing R] (N a b : ℕ) (e : ℤ) :
    ((∏ k ∈ Finset.range N, (1 - Polynomial.monomial (a * k + b)
        (LaurentPolynomial.T e : LaurentPolynomial R)) : Polynomial (LaurentPolynomial R)) :
        (LaurentPolynomial R)⟦X⟧) =
      ∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T e) *
        (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (a * k + b)) := by
  rw [poly_coe_prod]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_sub, Polynomial.coe_one, coe_monomial_T]

private lemma isGradeNonneg_prod_one_sub_monomial_T {R : Type*} [CommRing R] (N a b : ℕ) (e : ℤ)
    (he : 0 ≤ 3 * (b : ℤ) + e) :
    IsGradeNonneg (∏ k ∈ Finset.range N, (1 - Polynomial.monomial (a * k + b)
      (LaurentPolynomial.T e : LaurentPolynomial R))) :=
  isGradeNonneg_prod _ _ fun k _ ↦ isGradeNonneg_one_sub_monomial_T _ (by omega)

private lemma gradeShift_prod_one_sub_monomial_T {R : Type*} [CommRing R] (N a b : ℕ) (e : ℤ)
    (he : 0 ≤ 3 * (b : ℤ) + e) :
    gradeShift (∏ k ∈ Finset.range N, (1 - Polynomial.monomial (a * k + b)
        (LaurentPolynomial.T e : LaurentPolynomial R))) =
      ∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T e) *
        (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * a * k + (3 * (b : ℤ) + e).toNat)) := by
  rw [gradeShift_prod _ _ fun k _ ↦ isGradeNonneg_one_sub_monomial_T _ (by omega)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hexp : (3 * ((a * k + b : ℕ) : ℤ) + e).toNat = 3 * a * k + (3 * (b : ℤ) + e).toNat := by
    have hz : ((3 * (a * k + b : ℕ) + e : ℤ)) =
        (((3 * a * k : ℕ) : ℤ) + (3 * (b : ℤ) + e)) := by push_cast; ring
    rw [hz, Int.toNat_add (Nat.cast_nonneg _) he, Int.toNat_natCast]
  rw [gradeShift_one_sub_monomial_T (a * k + b) (by omega), hexp]

end LaurentQuintupleHelpers

/-- Two-variable **Watson Quintuple Product Identity** in $(R[T; T^{-1}])\llbracket X \rrbracket$:
$$\sum_{n = -\infty}^{\infty} X^{n(3n + 1)/2} \bigl(T^{-3n} - T^{3n + 1}\bigr)
  = (T, X T^{-1}, X; X)_\infty \, (X T^2, X T^{-2}; X^2)_\infty.$$ -/
theorem watson_quintuple_product_laurent (R : Type*) [CommRing R]
    [TopologicalSpace (LaurentPolynomial R)] [T2Space (LaurentPolynomial R)] :
    (∑' n : ℤ,
      (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ pentagonal (-n) *
        (PowerSeries.C (LaurentPolynomial.T (-3 * n)) -
          PowerSeries.C (LaurentPolynomial.T (3 * n + 1)))) =
      (∏' k : ℕ,
          (1 - PowerSeries.C (LaurentPolynomial.T 1) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ k)) *
        (∏' k : ℕ,
          (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (k + 1))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (k + 1))) *
        (∏' k : ℕ,
          (1 - PowerSeries.C (LaurentPolynomial.T 2) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (2 * k + 1))) *
        (∏' k : ℕ,
          (1 - PowerSeries.C (LaurentPolynomial.T (-2)) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (2 * k + 1))) := by
  classical
  set z : (LaurentPolynomial R)⟦X⟧ := PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X
  set w : (LaurentPolynomial R)⟦X⟧ := PowerSeries.C (LaurentPolynomial.T (-2)) * PowerSeries.X
  have hz0 : PowerSeries.constantCoeff z = 0 := by simp [z]
  have hw0 : PowerSeries.constantCoeff w = 0 := by simp [w]
  have hq_eq : z ^ 2 * w = (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3 := by
    have hT : (LaurentPolynomial.T 1 : LaurentPolynomial R) ^ 2 * LaurentPolynomial.T (-2) = 1 := by
      rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; simp
    calc
      z ^ 2 * w = PowerSeries.C ((LaurentPolynomial.T 1 : LaurentPolynomial R) ^ 2 *
          LaurentPolynomial.T (-2)) * PowerSeries.X ^ 3 := by
        simp only [z, w, map_mul, map_pow]; ring
      _ = PowerSeries.X ^ 3 := by rw [hT, map_one, one_mul]
  have hwqp := watson_quintuple_product hz0 hw0
  rw [hq_eq] at hwqp
  set qt : ℤ → Polynomial (LaurentPolynomial R) := fun n ↦
    Polynomial.monomial (pentagonal (-n)) (LaurentPolynomial.T (-3 * n)) -
      Polynomial.monomial (pentagonal (-n)) (LaurentPolynomial.T (3 * n + 1))
  have hqt_gn1 : ∀ n : ℤ, 0 ≤ 3 * (pentagonal (-n) : ℤ) + (-3 * n) := fun n ↦ by
    have := two_mul_natCast_pentagonal_neg n; have := two_mul_natCast_pentagonal n
    have : 0 ≤ (pentagonal n : ℤ) := Nat.cast_nonneg _; linarith
  have hqt_gn2 : ∀ n : ℤ, 0 ≤ 3 * (pentagonal (-n) : ℤ) + (3 * n + 1) := fun n ↦ by
    have := two_mul_natCast_pentagonal_neg n
    have : 0 ≤ (3 * n + 1) * (3 * n + 2) := by
      rcases le_or_gt n (-1) with hn | hn
      · have : 3 * n + 2 < 0 := by omega
        nlinarith
      · have hn0 : 0 ≤ n := by omega
        nlinarith
    linarith
  have hqt_gn : ∀ n : ℤ, IsGradeNonneg (qt n) := fun n b e hne ↦ by
    dsimp only [qt] at hne
    rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Polynomial.coeff_monomial] at hne
    rw [Finsupp.single_apply, Finsupp.single_apply] at hne
    split_ifs at hne with hb
    · subst hb
      have hsub_e : (LaurentPolynomial.T (-3 * n) -
          LaurentPolynomial.T (3 * n + 1) : LaurentPolynomial R).coeff e =
          (LaurentPolynomial.T (-3 * n) : LaurentPolynomial R).coeff e -
            (LaurentPolynomial.T (3 * n + 1) : LaurentPolynomial R).coeff e := rfl
      rw [hsub_e, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply] at hne
      have hg1 := hqt_gn1 n; have hg2 := hqt_gn2 n
      by_cases h1 : -3 * n = e
      · subst h1; exact hg1
      · by_cases h2 : 3 * n + 1 = e
        · subst h2; exact hg2
        · simp only [h1, h2, ↓reduceIte, sub_self] at hne; exact absurd rfl hne
    · simp only [sub_self] at hne; exact absurd rfl hne
  ext d e
  set I : ℕ → Finset ℤ := fun B ↦ Finset.Icc (-(B : ℤ)) B
  have hImono : Monotone I := fun a b hab ↦ Finset.Icc_subset_Icc (by omega) (by omega)
  have hp_dvd : ∀ B j, j ∉ I B → B + 1 ≤ pentagonal j := fun B j hj ↦ by
    by_contra! hlt
    exact hj (Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le (Nat.le_of_lt_succ hlt)))
  set lhsTerm : ℤ → (LaurentPolynomial R)⟦X⟧ := fun n ↦
    (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ pentagonal (-n) *
      (PowerSeries.C (LaurentPolynomial.T (-3 * n)) -
        PowerSeries.C (LaurentPolynomial.T (3 * n + 1)))
  have hlhs_dvd : ∀ B n, n ∉ I B → PowerSeries.X ^ (B + 1) ∣ lhsTerm n := fun B n hn ↦ by
    have hn' : -n ∉ I B := fun h ↦ hn (by simp only [I, Finset.mem_Icc] at h ⊢; omega)
    exact dvd_mul_of_dvd_left (pow_dvd_pow PowerSeries.X (hp_dvd B (-n) hn')) _
  set N : ℕ := 4 * d + e.natAbs + 2
  have hlhs_trunc : PowerSeries.X ^ (d + 1) ∣ (∑' n, lhsTerm n) - ∑ n ∈ I N, lhsTerm n :=
    (pow_dvd_pow PowerSeries.X (by omega : d + 1 ≤ N + 1)).trans
      (X_pow_dvd_tsum_sub_sum I hImono hlhs_dvd N)
  set QN : Polynomial (LaurentPolynomial R) := ∑ n ∈ I N, qt n
  have hQN_coe : (QN : (LaurentPolynomial R)⟦X⟧) = ∑ n ∈ I N, lhsTerm n := by
    rw [show QN = ∑ n ∈ I N, qt n from rfl, poly_coe_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [qt, lhsTerm]; rw [Polynomial.coe_sub, coe_monomial_T, coe_monomial_T]; ring
  set pf1 := ∏ k ∈ Finset.range N, (1 - Polynomial.monomial (1 * k + 0)
    (LaurentPolynomial.T 1 : LaurentPolynomial R))
  set pf2 := ∏ k ∈ Finset.range N, (1 - Polynomial.monomial (1 * k + 1)
    (LaurentPolynomial.T (-1) : LaurentPolynomial R))
  set pf3 := ∏ k ∈ Finset.range N, (1 - Polynomial.monomial (1 * k + 1)
    (LaurentPolynomial.T 0 : LaurentPolynomial R))
  set pf4 := ∏ k ∈ Finset.range N, (1 - Polynomial.monomial (2 * k + 1)
    (LaurentPolynomial.T 2 : LaurentPolynomial R))
  set pf5 := ∏ k ∈ Finset.range N, (1 - Polynomial.monomial (2 * k + 1)
    (LaurentPolynomial.T (-2) : LaurentPolynomial R))
  set PN : Polynomial (LaurentPolynomial R) := pf1 * pf2 * pf3 * pf4 * pf5
  have hPN_coe : (PN : (LaurentPolynomial R)⟦X⟧) =
      (∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (1 * k + 0))) *
        (∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (1 * k + 1))) *
        (∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T 0) *
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (1 * k + 1))) *
        (∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T 2) *
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (2 * k + 1))) *
        (∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T (-2)) *
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (2 * k + 1))) := by
    simp only [PN, pf1, pf2, pf3, pf4, pf5, Polynomial.coe_mul, coe_prod_one_sub_monomial_T]
  have hrhs_trunc : PowerSeries.X ^ (d + 1) ∣
      ((∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ k)) *
        (∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (k + 1))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (k + 1))) *
        (∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 2) *
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (2 * k + 1))) *
        (∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-2)) *
          (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (2 * k + 1)))) -
        (PN : (LaurentPolynomial R)⟦X⟧) := by
    rw [hPN_coe]
    have hd1 : PowerSeries.X ^ (d + 1) ∣
        (∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ k)) -
          ∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (1 * k + 0)) := by
      simpa only [one_mul, add_zero] using dvd_tprod_one_sub_mul_pow_sub_prod
        (PowerSeries.C (LaurentPolynomial.T 1 : LaurentPolynomial R))
        (a := 1) (b := 0) (d := d) (N := N) le_rfl (by omega)
    have hd2 : PowerSeries.X ^ (d + 1) ∣
        (∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (k + 1))) -
          ∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (1 * k + 1)) := by
      simpa only [one_mul] using dvd_tprod_one_sub_mul_pow_sub_prod
        (PowerSeries.C (LaurentPolynomial.T (-1) : LaurentPolynomial R))
        (a := 1) (b := 1) (d := d) (N := N) le_rfl (by omega)
    have hd3 : PowerSeries.X ^ (d + 1) ∣
        (∏' k : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (k + 1))) -
          ∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T 0) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (1 * k + 1)) := by
      simpa only [LaurentPolynomial.T_zero, map_one, one_mul] using
        dvd_tprod_one_sub_mul_pow_sub_prod (1 : (LaurentPolynomial R)⟦X⟧)
          (a := 1) (b := 1) (d := d) (N := N) le_rfl (by omega)
    exact dvd_prod_five_sub hd1 hd2 hd3
      (dvd_tprod_one_sub_mul_pow_sub_prod (PowerSeries.C (LaurentPolynomial.T 2))
        (a := 2) (b := 1) (d := d) (N := N) (by decide) (by omega))
      (dvd_tprod_one_sub_mul_pow_sub_prod (PowerSeries.C (LaurentPolynomial.T (-2)))
        (a := 2) (b := 1) (d := d) (N := N) (by decide) (by omega))
  rw [← hQN_coe] at hlhs_trunc
  rw [coeff_eq_of_X_pow_dvd_sub hlhs_trunc, coeff_eq_of_X_pow_dvd_sub hrhs_trunc,
    Polynomial.coeff_coe, Polynomial.coeff_coe]
  have hQN_gn : IsGradeNonneg QN := fun b e' hne ↦ by
    rw [poly_coeff_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hne
    obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne; exact hqt_gn n b e' hn
  have hPN_gn : IsGradeNonneg PN :=
    isGradeNonneg_mul (isGradeNonneg_mul (isGradeNonneg_mul (isGradeNonneg_mul
      (isGradeNonneg_prod_one_sub_monomial_T N 1 0 1 (by omega))
      (isGradeNonneg_prod_one_sub_monomial_T N 1 1 (-1) (by omega)))
      (isGradeNonneg_prod_one_sub_monomial_T N 1 1 0 (by omega)))
      (isGradeNonneg_prod_one_sub_monomial_T N 2 1 2 (by omega)))
      (isGradeNonneg_prod_one_sub_monomial_T N 2 1 (-2) (by omega))
  rcases lt_or_ge (3 * (d : ℤ) + e) 0 with hneg | hnonneg
  · have h1 : (QN.coeff d).coeff e = 0 := by by_contra hne; have := hQN_gn d e hne; omega
    have h2 : (PN.coeff d).coeff e = 0 := by by_contra hne; have := hPN_gn d e hne; omega
    rw [h1, h2]
  · set M : ℕ := (3 * (d : ℤ) + e).toNat
    have hrc1 : (QN.coeff d).coeff e = ((gradeShift QN).coeff M).coeff e :=
      (coeff_gradeShift_recover QN d hnonneg).symm
    have hrc2 : (PN.coeff d).coeff e = ((gradeShift PN).coeff M).coeff e :=
      (coeff_gradeShift_recover PN d hnonneg).symm
    have hMN : M + 1 ≤ N := by
      have : |e| = (e.natAbs : ℤ) := Int.abs_eq_natAbs e
      rcases abs_choice e with he_abs | he_abs <;> omega
    set wqpRhs : ℤ → (LaurentPolynomial R)⟦X⟧ := fun n ↦
      (z ^ (n * (3 * n - 2)).toNat - z ^ ((3 * n + 1) * (n + 1)).toNat) * w ^ pentagonal (-n)
    have hgs_qt : ∀ n : ℤ, gradeShift (qt n) = wqpRhs n := fun n ↦ by
      dsimp only [qt, wqpRhs]
      have hT1 : (LaurentPolynomial.T (-3 * n) : LaurentPolynomial R) =
          LaurentPolynomial.C 1 * LaurentPolynomial.T (-3 * n) := by simp
      have hT2 : (LaurentPolynomial.T (3 * n + 1) : LaurentPolynomial R) =
          LaurentPolynomial.C 1 * LaurentPolynomial.T (3 * n + 1) := by simp
      rw [gradeShift_sub, hT1, gradeShift_monomial _ 1 (hqt_gn1 n), ← hT1,
        hT2, gradeShift_monomial _ 1 (hqt_gn2 n), ← hT2, sub_mul]
      have hpn := two_mul_natCast_pentagonal_neg n
      have hn1 := nonneg_mul_three_mul_sub_two n; have hn2 := nonneg_three_mul_add_one_mul_add_one n
      have hexp1 : (3 * (pentagonal (-n) : ℤ) + (-3 * n)).toNat =
          (n * (3 * n - 2)).toNat + pentagonal (-n) := by
        have : 3 * (pentagonal (-n) : ℤ) + (-3 * n) =
            n * (3 * n - 2) + (pentagonal (-n) : ℤ) := by linarith
        rw [this, Int.toNat_add hn1 (Nat.cast_nonneg _), Int.toNat_natCast]
      have hexp2 : (3 * (pentagonal (-n) : ℤ) + (3 * n + 1)).toNat =
          ((3 * n + 1) * (n + 1)).toNat + pentagonal (-n) := by
        have : 3 * (pentagonal (-n) : ℤ) + (3 * n + 1) =
            (3 * n + 1) * (n + 1) + (pentagonal (-n) : ℤ) := by linarith
        rw [this, Int.toNat_add hn2 (Nat.cast_nonneg _), Int.toNat_natCast]
      have hc1 : (PowerSeries.C (LaurentPolynomial.T (-3 * n)) : (LaurentPolynomial R)⟦X⟧) =
          PowerSeries.C (LaurentPolynomial.T 1) ^ (n * (3 * n - 2)).toNat *
            PowerSeries.C (LaurentPolynomial.T (-2)) ^ pentagonal (-n) := by
        rw [← map_pow, ← map_pow, ← map_mul, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
          ← LaurentPolynomial.T_add]
        refine congrArg PowerSeries.C (congrArg LaurentPolynomial.T ?_)
        rw [Int.toNat_of_nonneg hn1]; linarith
      have hc2 : (PowerSeries.C (LaurentPolynomial.T (3 * n + 1)) : (LaurentPolynomial R)⟦X⟧) =
          PowerSeries.C (LaurentPolynomial.T 1) ^ ((3 * n + 1) * (n + 1)).toNat *
            PowerSeries.C (LaurentPolynomial.T (-2)) ^ pentagonal (-n) := by
        rw [← map_pow, ← map_pow, ← map_mul, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
          ← LaurentPolynomial.T_add]
        refine congrArg PowerSeries.C (congrArg LaurentPolynomial.T ?_)
        rw [Int.toNat_of_nonneg hn2]; linarith
      simp only [z, w, mul_pow]; rw [hexp1, hexp2, pow_add, pow_add, hc1, hc2]; ring
    have hgs_QN : gradeShift QN = ∑ n ∈ I N, wqpRhs n := by
      rw [show QN = ∑ n ∈ I N, qt n from rfl, gradeShift_sum]
      exact Finset.sum_congr rfl fun n _ ↦ hgs_qt n
    have hwqp_rhs_dvd : ∀ B n, n ∉ I B → PowerSeries.X ^ (B + 1) ∣ wqpRhs n := fun B n hn ↦ by
      have hn' : -n ∉ I B := fun h ↦ hn (by simp only [I, Finset.mem_Icc] at h ⊢; omega)
      have hXw : PowerSeries.X ∣ w := ⟨PowerSeries.C (LaurentPolynomial.T (-2)), mul_comm _ _⟩
      exact dvd_mul_of_dvd_right
        ((pow_dvd_pow PowerSeries.X (hp_dvd B (-n) hn')).trans (pow_dvd_pow_of_dvd hXw _)) _
    have hQN_M : PowerSeries.X ^ (M + 1) ∣ (∑' n, wqpRhs n) - gradeShift QN := by
      rw [hgs_QN]
      exact (pow_dvd_pow PowerSeries.X (by omega : M + 1 ≤ N + 1)).trans
        (X_pow_dvd_tsum_sub_sum I hImono hwqp_rhs_dvd N)
    have hgs_PN : gradeShift PN =
        (∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * k + 1))) *
          (∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * k + 2))) *
          (∏ k ∈ Finset.range N,
            (1 - 1 * (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * k + 3))) *
          (∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T 2) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (6 * k + 5))) *
          (∏ k ∈ Finset.range N, (1 - PowerSeries.C (LaurentPolynomial.T (-2)) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (6 * k + 1))) := by
      have hp1 := isGradeNonneg_prod_one_sub_monomial_T (R := R) N 1 0 1 (by omega)
      have hp2 := isGradeNonneg_prod_one_sub_monomial_T (R := R) N 1 1 (-1) (by omega)
      have hp3 := isGradeNonneg_prod_one_sub_monomial_T (R := R) N 1 1 0 (by omega)
      have hp4 := isGradeNonneg_prod_one_sub_monomial_T (R := R) N 2 1 2 (by omega)
      have hp5 := isGradeNonneg_prod_one_sub_monomial_T (R := R) N 2 1 (-2) (by omega)
      dsimp only [PN]
      rw [gradeShift_mul (isGradeNonneg_mul (isGradeNonneg_mul (isGradeNonneg_mul hp1 hp2) hp3) hp4)
          hp5, gradeShift_mul (isGradeNonneg_mul (isGradeNonneg_mul hp1 hp2) hp3) hp4,
        gradeShift_mul (isGradeNonneg_mul hp1 hp2) hp3, gradeShift_mul hp1 hp2,
        gradeShift_prod_one_sub_monomial_T N 1 0 1 (by omega),
        gradeShift_prod_one_sub_monomial_T N 1 1 (-1) (by omega),
        gradeShift_prod_one_sub_monomial_T N 1 1 0 (by omega),
        gradeShift_prod_one_sub_monomial_T N 2 1 2 (by omega),
        gradeShift_prod_one_sub_monomial_T N 2 1 (-2) (by omega)]
      have gp1 : ∀ k, 3 * 1 * k + (3 * ((0 : ℕ) : ℤ) + 1).toNat = 3 * k + 1 := fun _ ↦ by omega
      have gp2 : ∀ k, 3 * 1 * k + (3 * ((1 : ℕ) : ℤ) + (-1)).toNat = 3 * k + 2 := fun _ ↦ by omega
      have gp3 : ∀ k, 3 * 1 * k + (3 * ((1 : ℕ) : ℤ) + 0).toNat = 3 * k + 3 := fun _ ↦ by omega
      have gp4 : ∀ k, 3 * 2 * k + (3 * ((1 : ℕ) : ℤ) + 2).toNat = 6 * k + 5 := fun _ ↦ by omega
      have gp5 : ∀ k, 3 * 2 * k + (3 * ((1 : ℕ) : ℤ) + (-2)).toNat = 6 * k + 1 := fun _ ↦ by omega
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_)
        ?_) ?_
      · exact Finset.prod_congr rfl fun k _ ↦ by rw [gp1 k]
      · exact Finset.prod_congr rfl fun k _ ↦ by rw [gp2 k]
      · exact Finset.prod_congr rfl fun k _ ↦ by rw [gp3 k, LaurentPolynomial.T_zero, map_one]
      · exact Finset.prod_congr rfl fun k _ ↦ by rw [gp4 k]
      · exact Finset.prod_congr rfl fun k _ ↦ by rw [gp5 k]
    have hwqp_lhs_eq :
        (∏' k : ℕ, (1 - z * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ k)) *
          (∏' k : ℕ, (1 - (z * w) * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ k)) *
          (∏' k : ℕ, (1 - ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ (k + 1))) *
          (∏' k : ℕ, (1 - (z ^ 4 * w) *
            ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ (2 * k))) *
          (∏' k : ℕ, (1 - w * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ (2 * k))) =
        (∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * k + 1))) *
          (∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * k + 2))) *
          (∏' k : ℕ, (1 - 1 * (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * k + 3))) *
          (∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 2) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (6 * k + 5))) *
          (∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-2)) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (6 * k + 1))) := by
      have hT1 : (LaurentPolynomial.T (-1) : LaurentPolynomial R) =
          LaurentPolynomial.T 1 * LaurentPolynomial.T (-2) := by rw [← LaurentPolynomial.T_add]; rfl
      have hT2 : (LaurentPolynomial.T 2 : LaurentPolynomial R) =
          (LaurentPolynomial.T 1 : LaurentPolynomial R) ^ 4 * LaurentPolynomial.T (-2) := by
        rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; rfl
      have hp1 : (∏' k : ℕ, (1 - z * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ k)) =
          ∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 1) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * k + 1)) := tprod_congr fun k ↦ by
        simp only [z, ← pow_mul]; rw [show 3 * k + 1 = 1 + 3 * k by omega, pow_add, pow_one]; ring
      have hp2 :
          (∏' k : ℕ, (1 - (z * w) * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ k)) =
          ∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * k + 2)) := tprod_congr fun k ↦ by
        simp only [z, w, ← pow_mul]
        rw [hT1, map_mul, show 3 * k + 2 = 2 + 3 * k by omega, pow_add]; ring
      have hp3 : (∏' k : ℕ, (1 - ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ (k + 1))) =
          ∏' k : ℕ, (1 - 1 * (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (3 * k + 3)) :=
        tprod_congr fun k ↦ by rw [one_mul, ← pow_mul, mul_add, mul_one]
      have hp4 :
          (∏' k : ℕ, (1 - (z ^ 4 * w) *
            ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ (2 * k))) =
          ∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T 2) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (6 * k + 5)) := tprod_congr fun k ↦ by
        simp only [z, w, mul_pow, ← pow_mul]
        rw [hT2, map_mul, map_pow, show 6 * k + 5 = 5 + 3 * (2 * k) by omega, pow_add]; ring
      have hp5 : (∏' k : ℕ, (1 - w * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ (2 * k))) =
          ∏' k : ℕ, (1 - PowerSeries.C (LaurentPolynomial.T (-2)) *
            (PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ (6 * k + 1)) := tprod_congr fun k ↦ by
        simp only [w, ← pow_mul]
        rw [show 6 * k + 1 = 1 + 3 * (2 * k) by omega, pow_add, pow_one]; ring
      rw [hp1, hp2, hp3, hp4, hp5]
    have hPN_M : PowerSeries.X ^ (M + 1) ∣
        ((∏' k : ℕ, (1 - z * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ k)) *
          (∏' k : ℕ, (1 - (z * w) * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ k)) *
          (∏' k : ℕ, (1 - ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ (k + 1))) *
          (∏' k : ℕ, (1 - (z ^ 4 * w) *
            ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ (2 * k))) *
          (∏' k : ℕ, (1 - w * ((PowerSeries.X : (LaurentPolynomial R)⟦X⟧) ^ 3) ^ (2 * k)))) -
          gradeShift PN := by
      rw [hwqp_lhs_eq, hgs_PN]
      exact dvd_prod_five_sub
        (dvd_tprod_one_sub_mul_pow_sub_prod (PowerSeries.C (LaurentPolynomial.T 1))
          (a := 3) (b := 1) (d := M) (N := N) (by decide) (by omega))
        (dvd_tprod_one_sub_mul_pow_sub_prod (PowerSeries.C (LaurentPolynomial.T (-1)))
          (a := 3) (b := 2) (d := M) (N := N) (by decide) (by omega))
        (dvd_tprod_one_sub_mul_pow_sub_prod (1 : (LaurentPolynomial R)⟦X⟧)
          (a := 3) (b := 3) (d := M) (N := N) (by decide) (by omega))
        (dvd_tprod_one_sub_mul_pow_sub_prod (PowerSeries.C (LaurentPolynomial.T 2))
          (a := 6) (b := 5) (d := M) (N := N) (by decide) (by omega))
        (dvd_tprod_one_sub_mul_pow_sub_prod (PowerSeries.C (LaurentPolynomial.T (-2)))
          (a := 6) (b := 1) (d := M) (N := N) (by decide) (by omega))
    have hgs_eq : (PowerSeries.coeff M (gradeShift QN)).coeff e =
        (PowerSeries.coeff M (gradeShift PN)).coeff e := by
      rw [← coeff_eq_of_X_pow_dvd_sub hQN_M, ← coeff_eq_of_X_pow_dvd_sub hPN_M, hwqp]
    exact hrc1.trans (hgs_eq.trans hrc2.symm)

end Papers.arxiv_2302_01253
