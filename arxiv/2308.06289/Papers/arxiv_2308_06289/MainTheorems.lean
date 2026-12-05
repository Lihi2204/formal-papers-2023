module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qi-Yang Zheng, "Fibonacci-like property of partition function", arXiv:2308.06289 (2023-08-10),
https://arxiv.org/abs/2308.06289. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2308_06289/README.md. -/

public import Papers.arxiv_2308_06289.RestrictedPartitions

/-!
# Main Theorems: Modular Pentagonal Splitting and Fibonacci-like Partition Identities

Formalizes Section 1 (the Fibonacci-like mod-27 identity, the truncated mod-$3(2m+1)^2$
recurrence, its $m = 2$ and $m = 0$ specializations, and the corrected `n ∈ ℤ` extension) and
the Section 2 residue-class splitting proofs from Qi-Yang Zheng, *"Fibonacci-like property of
partition function"* (`arXiv:2308.06289`, `2023-08-10`):

1. **Formal `(2m + 1)`-residue splitting of Euler's pentagonal series
   (`PowerSeries.pentagonalSeries_eq_sum_tripleProd`)**:
   splitting `pentagonalSeries R` along residue classes modulo `2 * m + 1` in `R⟦X⟧`, applying
   `PowerSeries.tsum_negOnePow_mul_X_pow_sub_eq_tprod` and `PowerSeries.expand (2 * m + 1)`, and
   multiplying by `Nat.Partition.partitionSeries R` to obtain the generating-series identity
   `Nat.Partition.restrictedSeries_add_sum_pentagonal_eq_one`.
2. **Analytic Section 2 residue-class splitting on `‖w‖ < 1` and `‖q‖ < 1`
   (`QSeries.qPochhammerInf_eq_sum_tripleProd`, `QSeries.tprod_one_sub_pow_eq_sum_tripleProd`)**:
   formalizing the analytic `tprod` identities in Section 2 over any complete normed field `𝕜`
   (incorporating the corrected `n = 0` starting index in the `i = 0` product of the final
   substitution step).
3. **Main partition identities (`Nat.Partition`)**:
   * `Nat.Partition.sum_extendZero_restricted_pentagonal_eq_ite`: exact identity for all `m : ℕ` and
     `n : ℤ` (`if n = 0 then 1 else 0`, clarifying why `n = 0` yields `1` rather than `0`).
   * `Nat.Partition.sum_restricted_pentagonal_eq_zero`: truncated mod-$3(2m+1)^2$ recurrence for
     `1 ≤ m` and `m * (3 * m + 1) / 2 ≤ n`.
   * `Nat.Partition.card_restricted_fibonacci_like`: Fibonacci-like mod-`27` identity for `2 ≤ n`.
   * `Nat.Partition.card_restricted_seventyFive`: mod-`75` identity (`m = 2`) for `7 ≤ n`.
   * `Nat.Partition.card_restricted_mod_three_eq_zero`: trivial `m = 0` vanishing for `1 ≤ n`.

## Main declarations

* `PowerSeries.pentagonalSeries_eq_sum_tripleProd`
* `QSeries.qPochhammerInf_eq_sum_tripleProd`, `QSeries.tprod_one_sub_pow_eq_sum_tripleProd`
* `Nat.Partition.restrictedSeries_add_sum_pentagonal_eq_one`
* `Nat.Partition.sum_extendZero_restricted_pentagonal_eq_ite`
* `Nat.Partition.sum_restricted_pentagonal_eq_zero`
* `Nat.Partition.card_restricted_fibonacci_like`
* `Nat.Partition.card_restricted_seventyFive`
* `Nat.Partition.card_restricted_mod_three_eq_zero`

## Source correspondence

* Theorem 1.1 (Section 1): `Nat.Partition.card_restricted_fibonacci_like`.
* Theorem 1.2 (Section 1): `Nat.Partition.sum_restricted_pentagonal_eq_zero`.
* Extension to `n : ℤ` (Section 1, line 170) and `m = 0` remark (Section 1, line 172):
  `Nat.Partition.sum_extendZero_restricted_pentagonal_eq_ite`,
  `Nat.Partition.card_restricted_mod_three_eq_zero`.
* Corollary 1.3 (`m = 2`, Section 1): `Nat.Partition.card_restricted_seventyFive`.
* Section 2 proof equations: `PowerSeries.pentagonalSeries_eq_sum_tripleProd`,
  `QSeries.qPochhammerInf_eq_sum_tripleProd`, `QSeries.tprod_one_sub_pow_eq_sum_tripleProd`,
  `Nat.Partition.restrictedSeries_add_sum_pentagonal_eq_one`.
-/

@[expose] public section

open scoped PowerSeries PowerSeries.WithPiTopology Finset

namespace Papers.arxiv_2308_06289

section ResidueEquiv

private lemma pentagonal_zero : pentagonal 0 = 0 := by
  rw [pentagonal_def]
  simp

private def modIntEquiv (m : ℕ) : (Finset.Icc (-(m : ℤ)) m) × ℤ ≃ ℤ where
  toFun p := (2 * (m : ℤ) + 1) * p.2 + p.1.1
  invFun r :=
    (⟨(r + m) % (2 * (m : ℤ) + 1) - m, by
        simp only [Finset.mem_Icc]
        have hM : (0 : ℤ) < 2 * m + 1 := by omega
        have h0 : 0 ≤ (r + m) % (2 * (m : ℤ) + 1) := Int.emod_nonneg _ hM.ne'
        have h1 : (r + m) % (2 * (m : ℤ) + 1) < 2 * (m : ℤ) + 1 := Int.emod_lt_of_pos _ hM
        omega⟩,
      (r + m) / (2 * (m : ℤ) + 1))
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, n⟩
    simp only [Finset.mem_Icc] at hi
    have hM : (0 : ℤ) < 2 * m + 1 := by omega
    have hlo : 0 ≤ i + m := by omega
    have hhi : i + m < 2 * (m : ℤ) + 1 := by omega
    have hdiv : ((2 * (m : ℤ) + 1) * n + i + m) / (2 * (m : ℤ) + 1) = n := by
      rw [add_assoc, Int.mul_add_ediv_left _ _ hM.ne', Int.ediv_eq_zero_of_lt hlo hhi, add_zero]
    have hmod : ((2 * (m : ℤ) + 1) * n + i + m) % (2 * (m : ℤ) + 1) = i + m := by
      rw [add_assoc, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hlo hhi]
    ext <;> dsimp <;> omega
  right_inv r := by
    dsimp
    have h := Int.mul_ediv_add_emod (r + m) (2 * (m : ℤ) + 1)
    omega

private lemma mod_sub_exp_bounds (m : ℕ) {i : ℤ} (hi : i ∈ Finset.Icc (-(m : ℤ)) m) :
    0 < (3 * (m : ℤ) - 3 * i + 1).toNat ∧
      (3 * (m : ℤ) - 3 * i + 1).toNat < 3 * (2 * m + 1) := by
  rw [Finset.mem_Icc] at hi
  omega

private lemma mod_sub_exp_add (m : ℕ) {i : ℤ} (hi : i ∈ Finset.Icc (-(m : ℤ)) m) :
    (3 * (m : ℤ) - 3 * i + 1).toNat + (3 * (m : ℤ) + 3 * i + 2).toNat = 3 * (2 * m + 1) := by
  rw [Finset.mem_Icc] at hi
  refine Int.ofNat.inj ?_
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_add,
    Int.natCast_toNat_eq_self.mpr (by omega), Int.natCast_toNat_eq_self.mpr (by omega)]
  push_cast
  ring

private lemma pentagonal_neg_mod_eq (m : ℕ) {i : ℤ} (hi : i ∈ Finset.Icc (-(m : ℤ)) m) (n : ℤ) :
    pentagonal (-((2 * (m : ℤ) + 1) * n + i)) =
      pentagonal (-i) + (2 * m + 1) *
        (((2 * ((3 * m + 1 : ℕ) : ℤ) + 1) * n * (n + 1) / 2 -
          ((3 * (m : ℤ) - 3 * i + 1).toNat : ℤ) * n).toNat) := by
  rw [Finset.mem_Icc] at hi
  have hki_le : (3 * (m : ℤ) - 3 * i + 1).toNat ≤ 2 * (3 * m + 1) + 1 := by omega
  have hki_eq : ((3 * (m : ℤ) - 3 * i + 1).toNat : ℤ) = 3 * m - 3 * i + 1 := by omega
  have hnn := FormalSeries.nonneg_jacobi_mod_sub_exp hki_le n
  refine Int.ofNat.inj ?_
  refine Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0) ?_
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
  push_cast
  push_cast at hnn
  rw [Int.natCast_toNat_eq_self.mpr hnn, hki_eq, two_mul_natCast_pentagonal_neg,
    mul_add (2 : ℤ) (pentagonal (-i) : ℤ), two_mul_natCast_pentagonal_neg]
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Int.even_mul_succ_self n)
  have hdiv : ((2 * (3 * (m : ℤ) + 1) + 1) * n * (n + 1)) / 2 =
      (2 * (3 * (m : ℤ) + 1) + 1) * t := by
    rw [mul_assoc, ht, mul_left_comm _ 2 t, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv]
  linear_combination 3 * (2 * (m : ℤ) + 1) ^ 2 * ht

private lemma negOnePow_mod_add (m : ℕ) (i n : ℤ) :
    Int.negOnePow ((2 * (m : ℤ) + 1) * n + i) = Int.negOnePow i * Int.negOnePow n := by
  rw [Int.negOnePow_add, add_mul, one_mul, Int.negOnePow_add, mul_assoc (2 : ℤ),
    Int.negOnePow_two_mul, one_mul, mul_comm]

private lemma negOnePow_neg_mod_add (m : ℕ) (i n : ℤ) :
    Int.negOnePow (-((2 * (m : ℤ) + 1) * n + i)) = Int.negOnePow i * Int.negOnePow n := by
  rw [Int.negOnePow_neg, negOnePow_mod_add]

private lemma pentagonal_neg_natCast (i : ℕ) :
    pentagonal (-(i : ℤ)) = i * (3 * i + 1) / 2 := by
  rw [pentagonal_neg]
  have h : (i : ℤ) * (3 * (i : ℤ) + 1) / 2 = ((i * (3 * i + 1) / 2 : ℕ) : ℤ) := by
    norm_cast
  rw [h, Int.toNat_natCast]

private lemma pentagonal_natCast (i : ℕ) :
    pentagonal (i : ℤ) = i * (3 * i - 1) / 2 := by
  rw [pentagonal_def]
  rcases i with _ | i'
  · simp
  · have h : ((i' + 1 : ℕ) : ℤ) * (3 * ((i' + 1 : ℕ) : ℤ) - 1) / 2 =
        (((i' + 1) * (3 * (i' + 1) - 1) / 2 : ℕ) : ℤ) := by
      have hsub : ((3 * (i' + 1) - 1 : ℕ) : ℤ) = 3 * ((i' + 1 : ℕ) : ℤ) - 1 := by omega
      rw [← hsub]
      norm_cast
    rw [h, Int.toNat_natCast]

private lemma prod_triple_mod_sub_eq_expand {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) (a b : ℕ) (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : a + b = 3 * (2 * m + 1)) :
    PowerSeries.expand (2 * m + 1) (Nat.succ_ne_zero (2 * m))
        (∏' n : ℕ,
          (1 - (PowerSeries.X : R⟦X⟧) ^ ((2 * (3 * m + 1) + 1) * (n + 1))) *
          (1 - PowerSeries.X ^ ((2 * (3 * m + 1) + 1) * n + a)) *
          (1 - PowerSeries.X ^ ((2 * (3 * m + 1) + 1) * (n + 1) - a))) =
      ∏' n : ℕ,
        (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
        (1 - PowerSeries.X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * a)) *
        (1 - PowerSeries.X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * b)) := by
  have hmult : Multipliable fun n : ℕ ↦
      (1 - (PowerSeries.X : R⟦X⟧) ^ ((2 * (3 * m + 1) + 1) * (n + 1))) *
      (1 - PowerSeries.X ^ ((2 * (3 * m + 1) + 1) * n + a)) *
      (1 - PowerSeries.X ^ ((2 * (3 * m + 1) + 1) * (n + 1) - a)) := by
    have ha_lt : a < 2 * (3 * m + 1) + 1 := by omega
    exact (FormalSeries.hasProd_jacobi_mod_sub R ha0 ha_lt).multipliable
  rw [PowerSeries.expand_tprod hmult (2 * m + 1) (Nat.succ_ne_zero (2 * m))]
  refine tprod_congr fun n ↦ ?_
  have h1 : (2 * m + 1) * ((2 * (3 * m + 1) + 1) * (n + 1)) = 3 * (2 * m + 1) ^ 2 * (n + 1) := by
    ring
  have h2 : (2 * m + 1) * ((2 * (3 * m + 1) + 1) * n + a) =
      3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * a := by
    ring
  have h3 : (2 * m + 1) * ((2 * (3 * m + 1) + 1) * (n + 1) - a) =
      3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * b := by
    have hle : a ≤ 2 * (3 * m + 1) + 1 := by omega
    have heq : 2 * (3 * m + 1) + 1 - a = b := by
      refine Nat.sub_eq_of_eq_add ?_
      rw [add_comm b a, ha]
      ring
    rw [mul_add, mul_one, Nat.add_sub_assoc hle, heq]
    ring
  simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul, h3, h1, h2]

end ResidueEquiv

namespace FormalSeries

open PowerSeries
open scoped PowerSeries.WithPiTopology

private lemma hasSum_pentagonalSeries_mod_piece (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] (m : ℕ) {i : ℤ} (hi : i ∈ Finset.Icc (-(m : ℤ)) m) :
    HasSum
      (fun n : ℤ ↦
        (Int.negOnePow (-((2 * (m : ℤ) + 1) * n + i)) : R⟦X⟧) *
          (X : R⟦X⟧) ^ pentagonal (-((2 * (m : ℤ) + 1) * n + i)))
      ((Int.negOnePow i : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-i) *
        ∏' n : ℕ,
          (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
          (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * (m : ℤ) - 3 * i + 1).toNat)) *
          (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * (m : ℤ) + 3 * i + 2).toNat))) := by
  have ⟨hb0, hb1⟩ := mod_sub_exp_bounds m hi
  have hbp : 0 < (3 * (m : ℤ) + 3 * i + 2).toNat := by
    rw [Finset.mem_Icc] at hi
    omega
  have hsum : HasSum
      (fun n : ℤ ↦
        (Int.negOnePow n : R⟦X⟧) *
          (X : R⟦X⟧) ^ (((2 * (3 * m + 1) + 1 : ℤ) * n * (n + 1) / 2 -
            ((3 * (m : ℤ) - 3 * i + 1).toNat : ℤ) * n).toNat))
      (∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ ((2 * (3 * m + 1) + 1) * (n + 1))) *
        (1 - X ^ ((2 * (3 * m + 1) + 1) * n + (3 * (m : ℤ) - 3 * i + 1).toNat)) *
        (1 - X ^ ((2 * (3 * m + 1) + 1) * (n + 1) - (3 * (m : ℤ) - 3 * i + 1).toNat))) :=
    hasSum_negOnePow_mul_X_pow_sub R hb0
      (by rw [show 2 * (3 * m + 1) + 1 = 3 * (2 * m + 1) by ring]; exact hb1)
  have hexp_has := hasSum_expand hsum (2 * m + 1) (Nat.succ_ne_zero (2 * m))
  have ha := mod_sub_exp_add m hi
  rw [prod_triple_mod_sub_eq_expand m _ _ hb0 hbp ha] at hexp_has
  have hterm :
      (fun n : ℤ ↦
        (Int.negOnePow (-((2 * (m : ℤ) + 1) * n + i)) : R⟦X⟧) *
          (X : R⟦X⟧) ^ pentagonal (-((2 * (m : ℤ) + 1) * n + i))) =
      fun n : ℤ ↦
        ((Int.negOnePow i : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-i)) *
          expand (2 * m + 1) (Nat.succ_ne_zero (2 * m))
            ((Int.negOnePow n : R⟦X⟧) *
              (X : R⟦X⟧) ^ (((2 * ((3 * m + 1 : ℕ) : ℤ) + 1) * n * (n + 1) / 2 -
                ((3 * (m : ℤ) - 3 * i + 1).toNat : ℤ) * n).toNat)) := by
    ext1 n
    rw [negOnePow_neg_mod_add, pentagonal_neg_mod_eq m hi n, Units.val_mul, Int.cast_mul,
      map_mul, map_intCast, map_pow, expand_X, ← pow_mul, pow_add]
    ring
  rw [hterm]
  push_cast
  exact hexp_has.mul_left _

private lemma pentagonalSeries_mod_piece (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] (m : ℕ) {i : ℤ} (hi : i ∈ Finset.Icc (-(m : ℤ)) m) :
    (∑' n : ℤ,
        (Int.negOnePow (-((2 * (m : ℤ) + 1) * n + i)) : R⟦X⟧) *
          (X : R⟦X⟧) ^ pentagonal (-((2 * (m : ℤ) + 1) * n + i))) =
      (Int.negOnePow i : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-i) *
        ∏' n : ℕ,
          (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
          (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * (m : ℤ) - 3 * i + 1).toNat)) *
          (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * (m : ℤ) + 3 * i + 2).toNat)) :=
  (hasSum_pentagonalSeries_mod_piece R m hi).tsum_eq

private lemma tprod_triple_mod_eq_mk (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (M a b : ℕ) (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) :
    (∏' n : ℕ,
      (1 - (X : R⟦X⟧) ^ (M * (n + 1))) * (1 - X ^ (M * n + a)) * (1 - X ^ (M * n + b))) =
      mk fun d ↦ coeff d
        (∏ n ∈ Finset.range (d + 1),
          (1 - (X : R⟦X⟧) ^ (M * (n + 1))) * (1 - X ^ (M * n + a)) * (1 - X ^ (M * n + b))) := by
  have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (R := R) (fun d ↦ Finset.range (d + 1))
    (g := fun n : ℕ ↦
      (1 - (X : R⟦X⟧) ^ (M * (n + 1))) * (1 - X ^ (M * n + a)) * (1 - X ^ (M * n + b)))
    fun d n hn ↦ by
      have hle : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      have hnM : n ≤ M * n := Nat.le_mul_of_pos_left n hM
      have hd1 : (X : R⟦X⟧) ^ (d + 1) ∣ (X : R⟦X⟧) ^ (M * (n + 1)) :=
        pow_dvd_pow _ (by have := Nat.le_mul_of_pos_left (n + 1) hM; omega)
      have hd2 : (X : R⟦X⟧) ^ (d + 1) ∣ (X : R⟦X⟧) ^ (M * n + a) :=
        pow_dvd_pow _ (by omega)
      have hd3 : (X : R⟦X⟧) ^ (d + 1) ∣ (X : R⟦X⟧) ^ (M * n + b) :=
        pow_dvd_pow _ (by omega)
      rw [show (1 - (X : R⟦X⟧) ^ (M * (n + 1))) * (1 - X ^ (M * n + a)) * (1 - X ^ (M * n + b)) -
          1 =
        -(X ^ (M * (n + 1)) * ((1 - X ^ (M * n + a)) * (1 - X ^ (M * n + b)))) -
          X ^ (M * n + a) * (1 - X ^ (M * n + b)) - X ^ (M * n + b) by ring]
      exact dvd_sub (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left hd1 _))
        (dvd_mul_of_dvd_left hd2 _)) hd3
  exact hprod.tprod_eq

private lemma coeff_negOnePow_X_pow_pentagonal_eq_zero {R : Type*} [CommRing R] {d : ℕ} {r : ℤ}
    (hr : r ∉ Finset.Icc (-(d : ℤ)) d) :
    coeff d ((Int.negOnePow (-r) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-r)) = 0 := by
  have hne : pentagonal (-r) ≠ d := fun h ↦ by
    have hle := natAbs_le_of_pentagonal_le h.le
    rw [Int.natAbs_neg] at hle
    exact hr (Finset.mem_Icc.mpr (by omega))
  rw [show (Int.negOnePow (-r) : R⟦X⟧) = C ((Int.negOnePow (-r) : ℤ) : R) by simp, coeff_C_mul,
    coeff_X_pow]
  simp [hne.symm]

private lemma pentagonalSeries_eq_sum_Icc_mod (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] [IsTopologicalRing R] (m : ℕ) :
    pentagonalSeries R =
      ∑ i ∈ Finset.Icc (-(m : ℤ)) m,
        ∑' n : ℤ,
          (Int.negOnePow (-((2 * (m : ℤ) + 1) * n + i)) : R⟦X⟧) *
            (X : R⟦X⟧) ^ pentagonal (-((2 * (m : ℤ) + 1) * n + i)) := by
  have hs_orig : HasSum (fun r : ℤ ↦ (Int.negOnePow (-r) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-r))
      (pentagonalSeries R) := by
    have h := (Equiv.neg ℤ).hasSum_iff.mpr (WithPiTopology.hasSum_pentagonalSeries R)
    simpa [Function.comp_def, Equiv.neg_apply] using h
  ext d
  set B : ℤ := (d : ℤ) + m
  have hLHS_has := (WithPiTopology.hasSum_iff_hasSum_coeff R).mp hs_orig d
  have hLHS_fin :
      HasSum (fun r : ℤ ↦ coeff d ((Int.negOnePow (-r) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-r)))
        (∑ r ∈ Finset.Icc (-(d : ℤ)) d,
          coeff d ((Int.negOnePow (-r) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal (-r))) :=
    hasSum_sum_of_ne_finset_zero fun r hr ↦ coeff_negOnePow_X_pow_pentagonal_eq_zero hr
  have hLHS := hLHS_has.unique hLHS_fin
  have hpiece : ∀ i ∈ Finset.Icc (-(m : ℤ)) m,
      coeff d (∑' n : ℤ,
        (Int.negOnePow (-((2 * (m : ℤ) + 1) * n + i)) : R⟦X⟧) *
          (X : R⟦X⟧) ^ pentagonal (-((2 * (m : ℤ) + 1) * n + i))) =
        ∑ n ∈ Finset.Icc (-B) B,
          coeff d ((Int.negOnePow (-((2 * (m : ℤ) + 1) * n + i)) : R⟦X⟧) *
            (X : R⟦X⟧) ^ pentagonal (-((2 * (m : ℤ) + 1) * n + i))) := by
    intro i hi
    have hhas := hasSum_pentagonalSeries_mod_piece R m hi
    rw [← hhas.tsum_eq] at hhas
    have hc_has := (WithPiTopology.hasSum_iff_hasSum_coeff R).mp hhas d
    have hc_fin :
        HasSum
          (fun n : ℤ ↦ coeff d ((Int.negOnePow (-((2 * (m : ℤ) + 1) * n + i)) : R⟦X⟧) *
            (X : R⟦X⟧) ^ pentagonal (-((2 * (m : ℤ) + 1) * n + i))))
          (∑ n ∈ Finset.Icc (-B) B,
            coeff d ((Int.negOnePow (-((2 * (m : ℤ) + 1) * n + i)) : R⟦X⟧) *
              (X : R⟦X⟧) ^ pentagonal (-((2 * (m : ℤ) + 1) * n + i)))) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      refine coeff_negOnePow_X_pow_pentagonal_eq_zero fun hmem ↦ hn ?_
      rw [Finset.mem_Icc] at hi hmem ⊢
      have hn1 : -(d : ℤ) - m ≤ (2 * (m : ℤ) + 1) * n := by omega
      have hn2 : (2 * (m : ℤ) + 1) * n ≤ (d : ℤ) + m := by omega
      have hm1 : 1 ≤ 2 * (m : ℤ) + 1 := by omega
      constructor
      · nlinarith
      · nlinarith
    exact hc_has.unique hc_fin
  rw [hLHS, map_sum, Finset.sum_congr rfl hpiece, ← Finset.sum_product']
  symm
  rw [← Finset.sum_filter_of_ne (p := fun p : ℤ × ℤ ↦
      (2 * (m : ℤ) + 1) * p.2 + p.1 ∈ Finset.Icc (-(d : ℤ)) d)
    fun p _ hne ↦ by
      by_contra hnot
      exact hne (coeff_negOnePow_X_pow_pentagonal_eq_zero hnot)]
  refine Finset.sum_nbij' (fun p ↦ (2 * (m : ℤ) + 1) * p.2 + p.1)
    (fun r ↦ ((r + m) % (2 * (m : ℤ) + 1) - m, (r + m) / (2 * (m : ℤ) + 1))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp
    exact hp.2
  · intro r hr
    rw [Finset.mem_Icc] at hr
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hM : (0 : ℤ) < 2 * m + 1 := by omega
    have hdiv := Int.mul_ediv_add_emod (r + m) (2 * (m : ℤ) + 1)
    have h0 : 0 ≤ (r + m) % (2 * (m : ℤ) + 1) := Int.emod_nonneg _ hM.ne'
    have h1 : (r + m) % (2 * (m : ℤ) + 1) < 2 * (m : ℤ) + 1 := Int.emod_lt_of_pos _ hM
    have hq_lo : -B ≤ (r + m) / (2 * (m : ℤ) + 1) := by nlinarith
    have hq_hi : (r + m) / (2 * (m : ℤ) + 1) ≤ B := by nlinarith
    refine ⟨⟨⟨by omega, by omega⟩, ⟨hq_lo, hq_hi⟩⟩, by omega, by omega⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hM : (0 : ℤ) < 2 * m + 1 := by omega
    have hlo : 0 ≤ p.1 + m := by omega
    have hhi : p.1 + m < 2 * (m : ℤ) + 1 := by omega
    have hdiv : ((2 * (m : ℤ) + 1) * p.2 + p.1 + m) / (2 * (m : ℤ) + 1) = p.2 := by
      rw [add_assoc, Int.mul_add_ediv_left _ _ hM.ne', Int.ediv_eq_zero_of_lt hlo hhi, add_zero]
    have hmod : ((2 * (m : ℤ) + 1) * p.2 + p.1 + m) % (2 * (m : ℤ) + 1) = p.1 + m := by
      rw [add_assoc, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hlo hhi]
    ext <;> dsimp <;> omega
  · intro r _
    have hdiv := Int.mul_ediv_add_emod (r + m) (2 * (m : ℤ) + 1)
    dsimp only
    omega
  · intro _ _; rfl

private lemma pentagonalSeries_eq_sum_tripleProd_discrete (R : Type*) [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] [IsTopologicalRing R] (m : ℕ) :
    pentagonalSeries R =
      (∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
        (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 1))) *
        (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 2)))) +
      ∑ i ∈ Finset.Icc 1 m, (-1 : R⟦X⟧) ^ i *
        ((X : R⟦X⟧) ^ (i * (3 * i - 1) / 2) *
          (∏' n : ℕ,
            (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1)))) +
         (X : R⟦X⟧) ^ (i * (3 * i + 1) / 2) *
          (∏' n : ℕ,
            (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2))))) := by
  rw [pentagonalSeries_eq_sum_Icc_mod R m]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(m : ℤ)) m := by simp
  rw [← Finset.add_sum_erase _ _ h0mem]
  have h0_piece := pentagonalSeries_mod_piece R m h0mem
  simp only [add_zero, mul_zero, sub_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
    neg_zero, pentagonal_zero, pow_zero, one_mul] at h0_piece ⊢
  have hm0 : ((3 * (m : ℤ) + 1).toNat) = 3 * m + 1 := by omega
  have hm1 : ((3 * (m : ℤ) + 2).toNat) = 3 * m + 2 := by omega
  rw [hm0, hm1] at h0_piece
  rw [h0_piece]
  congr 1
  have herase : (Finset.Icc (-(m : ℤ)) m).erase 0 =
      Finset.Icc (-(m : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) m := by
    ext x
    simp only [Finset.mem_erase, ne_eq, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (-(m : ℤ)) (-1)) (Finset.Icc (1 : ℤ) m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  rw [herase, Finset.sum_union hdisj]
  have hneg_bij :
      (∑ x ∈ Finset.Icc (-(m : ℤ)) (-1),
          ∑' n : ℤ,
            (Int.negOnePow (-((2 * (m : ℤ) + 1) * n + x)) : R⟦X⟧) *
              (X : R⟦X⟧) ^ pentagonal (-((2 * (m : ℤ) + 1) * n + x))) =
        ∑ i ∈ Finset.Icc (1 : ℤ) m,
          ∑' n : ℤ,
            (Int.negOnePow (-((2 * (m : ℤ) + 1) * n + (-i))) : R⟦X⟧) *
              (X : R⟦X⟧) ^ pentagonal (-((2 * (m : ℤ) + 1) * n + (-i))) := by
    refine Finset.sum_nbij' (fun x ↦ -x) (fun i ↦ -i) ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro x _; simp
    · intro i _; simp
    · intro x _; simp only [neg_neg]
  rw [hneg_bij, ← Finset.sum_add_distrib]
  refine Finset.sum_nbij' Int.toNat (fun i : ℕ ↦ (i : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro x hx; rw [Finset.mem_Icc] at hx; omega
  · intro i _; exact Int.toNat_natCast i
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hi_nat : 1 ≤ i.toNat ∧ i.toNat ≤ m := by omega
    have hpos_mem : i ∈ Finset.Icc (-(m : ℤ)) m := by rw [Finset.mem_Icc]; omega
    have hneg_mem : -i ∈ Finset.Icc (-(m : ℤ)) m := by rw [Finset.mem_Icc]; omega
    rw [pentagonalSeries_mod_piece R m hneg_mem, pentagonalSeries_mod_piece R m hpos_mem]
    have hto : (i.toNat : ℤ) = i := by omega
    rw [← hto, Int.toNat_natCast]
    have hsign : (Int.negOnePow (i.toNat : ℤ) : R⟦X⟧) = (-1 : R⟦X⟧) ^ i.toNat := by
      rw [Int.coe_negOnePow, Int.natAbs_natCast]
    have hsign_neg : (Int.negOnePow (-(i.toNat : ℤ)) : R⟦X⟧) = (-1 : R⟦X⟧) ^ i.toNat := by
      rw [Int.negOnePow_neg, hsign]
    rw [hsign, hsign_neg, neg_neg, pentagonal_natCast, pentagonal_neg_natCast]
    have e1 : (3 * (m : ℤ) - 3 * -(i.toNat : ℤ) + 1).toNat = 3 * m + 3 * i.toNat + 1 := by omega
    have e2 : (3 * (m : ℤ) + 3 * -(i.toNat : ℤ) + 2).toNat = 3 * m - 3 * i.toNat + 2 := by omega
    have e3 : (3 * (m : ℤ) - 3 * (i.toNat : ℤ) + 1).toNat = 3 * m - 3 * i.toNat + 1 := by omega
    have e4 : (3 * (m : ℤ) + 3 * (i.toNat : ℤ) + 2).toNat = 3 * m + 3 * i.toNat + 2 := by omega
    rw [e1, e2, e3, e4]
    have hswap :
        (∏' n : ℕ,
          (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
          (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i.toNat + 1))) *
          (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i.toNat + 2)))) =
        ∏' n : ℕ,
          (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
          (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i.toNat + 2))) *
          (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i.toNat + 1))) := by
      refine tprod_congr fun n ↦ ?_
      ring
    rw [hswap]
    ring

/-- **Section 2 formal generating-series splitting**: for any Hausdorff commutative ring `R` and
every `m : ℕ`, Euler's pentagonal series `pentagonalSeries R` splits modulo `2 * m + 1` into the
sum of `2 * m + 1` triple infinite products (matching Section 2 after `q ↦ q^(2m+1)`, with the
`i = 0` product starting at `n = 0`). -/
theorem pentagonalSeries_eq_sum_tripleProd (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (m : ℕ) :
    pentagonalSeries R =
      (∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
        (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 1))) *
        (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 2)))) +
      ∑ i ∈ Finset.Icc 1 m, (-1 : R⟦X⟧) ^ i *
        ((X : R⟦X⟧) ^ (i * (3 * i - 1) / 2) *
          (∏' n : ℕ,
            (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1)))) +
         (X : R⟦X⟧) ^ (i * (3 * i + 1) / 2) *
          (∏' n : ℕ,
            (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2))))) := by
  have hM : 0 < 3 * (2 * m + 1) ^ 2 := by positivity
  rw [tprod_triple_mod_eq_mk R (3 * (2 * m + 1) ^ 2) ((2 * m + 1) * (3 * m + 1))
    ((2 * m + 1) * (3 * m + 2)) hM (by positivity) (by positivity)]
  have hsum :
      (∑ i ∈ Finset.Icc 1 m, (-1 : R⟦X⟧) ^ i *
        ((X : R⟦X⟧) ^ (i * (3 * i - 1) / 2) *
          (∏' n : ℕ,
            (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1)))) +
         (X : R⟦X⟧) ^ (i * (3 * i + 1) / 2) *
          (∏' n : ℕ,
            (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1))) *
            (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2)))))) =
      ∑ i ∈ Finset.Icc 1 m, (-1 : R⟦X⟧) ^ i *
        ((X : R⟦X⟧) ^ (i * (3 * i - 1) / 2) *
          (mk fun d ↦ coeff d
            (∏ n ∈ Finset.range (d + 1),
              (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
              (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2))) *
              (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1))))) +
         (X : R⟦X⟧) ^ (i * (3 * i + 1) / 2) *
          (mk fun d ↦ coeff d
            (∏ n ∈ Finset.range (d + 1),
              (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
              (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1))) *
              (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2)))))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [tprod_triple_mod_eq_mk R _ _ _ hM (Nat.mul_pos (by omega) (by omega))
        (Nat.mul_pos (by omega) (by omega)),
      tprod_triple_mod_eq_mk R _ _ _ hM (Nat.mul_pos (by omega) (by omega))
        (Nat.mul_pos (by omega) (by omega))]
  rw [hsum]
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have _ : IsTopologicalRing R :=
    { continuous_add := continuous_of_discreteTopology
      continuous_mul := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  have hd := pentagonalSeries_eq_sum_tripleProd_discrete R m
  rw [tprod_triple_mod_eq_mk R (3 * (2 * m + 1) ^ 2) ((2 * m + 1) * (3 * m + 1))
    ((2 * m + 1) * (3 * m + 2)) hM (by positivity) (by positivity)] at hd
  rw [hd]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [tprod_triple_mod_eq_mk R _ _ _ hM (Nat.mul_pos (by omega) (by omega))
      (Nat.mul_pos (by omega) (by omega)),
    tprod_triple_mod_eq_mk R _ _ _ hM (Nat.mul_pos (by omega) (by omega))
      (Nat.mul_pos (by omega) (by omega))]

end FormalSeries

namespace QSeries

section AnalyticSplitting

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_of_pos'' {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma summable_pentagonal_zpow {w : 𝕜} (hw : ‖w‖ < 1) :
    Summable fun r : ℤ ↦ (-1 : 𝕜) ^ (-r) * w ^ (pentagonal (-r)) := by
  by_cases hw0 : w = 0
  · subst hw0
    refine (hasSum_ite_eq (0 : ℤ) (1 : 𝕜)).summable.congr fun r ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr
    · simp [pentagonal_def]
    · simp only [hr, ↓reduceIte]
      have hpos : 0 < pentagonal (-r) := by
        have h2 := two_mul_natCast_pentagonal_neg r
        have : 2 ≤ r * (3 * r + 1) := by rcases lt_or_gt_of_ne hr with h | h <;> nlinarith
        omega
      rw [zero_pow hpos.ne', mul_zero]
  · have hw3 : ‖w ^ 3‖ < 1 := norm_pow_lt_one_of_pos'' hw (by omega)
    have hs := (Equiv.neg ℤ).summable_iff.mpr
      (QCalculus.summable_norm_jacobi_triple_product hw3 hw0).of_norm
    refine hs.congr fun r ↦ ?_
    dsimp only [Function.comp_def]
    rw [Equiv.neg_apply]
    have hneg1 : (-1 : 𝕜) ^ (-r) = (-1 : 𝕜) ^ r := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hexp : ((pentagonal (-r) : ℕ) : ℤ) =
        3 * ((-r) * ((-r) - 1) / 2) + (-r) := by
      obtain ⟨t, ht⟩ := (Int.even_mul_pred_self (-r)).two_dvd
      have h2 := two_mul_natCast_pentagonal_neg r
      have ht2 : (-r) * (-r - 1) / 2 = t := by omega
      rw [ht2]
      linarith
    rw [hneg1, mul_assoc, ← zpow_natCast w 3, ← zpow_mul, ← zpow_add₀ hw0, Nat.cast_ofNat, ← hexp,
      zpow_natCast]

private lemma analytic_mod_piece (m : ℕ) {i : ℤ} (hi : i ∈ Finset.Icc (-(m : ℤ)) m)
    {w : 𝕜} (hw : ‖w‖ < 1) :
    (∑' n : ℤ,
        (-1 : 𝕜) ^ (-((2 * (m : ℤ) + 1) * n + i)) *
          w ^ pentagonal (-((2 * (m : ℤ) + 1) * n + i))) =
      (-1 : 𝕜) ^ i * w ^ pentagonal (-i) *
        ∏' n : ℕ,
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * (n + 1))) *
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + (3 * (m : ℤ) - 3 * i + 1).toNat)) *
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + (3 * (m : ℤ) + 3 * i + 2).toNat)) := by
  have ⟨hb0, hb1⟩ := mod_sub_exp_bounds m hi
  have hQ : ‖w ^ (2 * m + 1)‖ < 1 := norm_pow_lt_one_of_pos'' hw (by omega)
  have hjtp := tsum_negOnePow_mul_pow_sub_eq_tprod (3 * m + 1) (3 * (m : ℤ) - 3 * i + 1).toNat
    hb0 (by omega) hQ
  have ha := mod_sub_exp_add m hi
  have hprod_eq :
      (∏' n : ℕ,
        (1 - (w ^ (2 * m + 1)) ^ ((2 * (3 * m + 1) + 1) * (n + 1))) *
        (1 - (w ^ (2 * m + 1)) ^ ((2 * (3 * m + 1) + 1) * n + (3 * (m : ℤ) - 3 * i + 1).toNat)) *
        (1 - (w ^ (2 * m + 1)) ^
          ((2 * (3 * m + 1) + 1) * (n + 1) - (3 * (m : ℤ) - 3 * i + 1).toNat))) =
      ∏' n : ℕ,
        (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * (n + 1))) *
        (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + (3 * (m : ℤ) - 3 * i + 1).toNat)) *
        (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + (3 * (m : ℤ) + 3 * i + 2).toNat)) := by
    refine tprod_congr fun n ↦ ?_
    have e1 : (2 * (3 * m + 1) + 1) * (n + 1) = 3 * (2 * m + 1) * (n + 1) := by ring
    have e2 : (2 * (3 * m + 1) + 1) * n + (3 * (m : ℤ) - 3 * i + 1).toNat =
        3 * (2 * m + 1) * n + (3 * (m : ℤ) - 3 * i + 1).toNat := by ring
    have e3 : (2 * (3 * m + 1) + 1) * (n + 1) - (3 * (m : ℤ) - 3 * i + 1).toNat =
        3 * (2 * m + 1) * n + (3 * (m : ℤ) + 3 * i + 2).toNat := by
      have hle : (3 * (m : ℤ) - 3 * i + 1).toNat ≤ 2 * (3 * m + 1) + 1 := by omega
      have heq : 2 * (3 * m + 1) + 1 - (3 * (m : ℤ) - 3 * i + 1).toNat =
          (3 * (m : ℤ) + 3 * i + 2).toNat := by omega
      rw [mul_add, mul_one, Nat.add_sub_assoc hle, heq,
        show 2 * (3 * m + 1) + 1 = 3 * (2 * m + 1) by ring]
    rw [e3, e1, e2]
  rw [hprod_eq] at hjtp
  rw [← hjtp, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h1 : (-1 : 𝕜) ^ (-((2 * (m : ℤ) + 1) * n + i)) =
      (-1 : 𝕜) ^ ((2 * (m : ℤ) + 1) * n + i) := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have h2 : (-1 : 𝕜) ^ ((2 * (m : ℤ) + 1) * n) = (-1 : 𝕜) ^ n := by
    rw [add_mul, one_mul, zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), mul_assoc, zpow_mul,
      show (-1 : 𝕜) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
  have hsign : (-1 : 𝕜) ^ (-((2 * (m : ℤ) + 1) * n + i)) = (-1 : 𝕜) ^ i * (-1 : 𝕜) ^ n := by
    rw [h1, zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), h2, mul_comm]
  rw [hsign, pentagonal_neg_mod_eq m hi n, pow_add, ← pow_mul, mul_mul_mul_comm]

/-- **Section 2 analytic splitting (intermediate `w = q^{1/(2m+1)}` form)**: for any `m : ℕ`,
`w, q : 𝕜` in a complete normed field `𝕜` with `‖w‖ < 1` and `w ^ (2 * m + 1) = q`,
$(w; w)_\infty = \prod_{n=0}^{\infty} \dots + \sum_{i=1}^m (-1)^i [\dots]$. -/
theorem qPochhammerInf_eq_sum_tripleProd (m : ℕ) {w q : 𝕜} (hw : ‖w‖ < 1)
    (hwq : w ^ (2 * m + 1) = q) :
    TauCeti.qPochhammerInf w w =
      (∏' n : ℕ,
        (1 - q ^ (3 * (2 * m + 1) * (n + 1))) *
        (1 - q ^ (3 * (2 * m + 1) * n + 3 * m + 1)) *
        (1 - q ^ (3 * (2 * m + 1) * n + 3 * m + 2))) +
      ∑ i ∈ Finset.Icc 1 m, (-1 : 𝕜) ^ i *
        (w ^ (i * (3 * i - 1) / 2) *
          (∏' n : ℕ,
            (1 - q ^ (3 * (2 * m + 1) * (n + 1))) *
            (1 - q ^ (3 * (2 * m + 1) * n + 3 * m - 3 * i + 2)) *
            (1 - q ^ (3 * (2 * m + 1) * n + 3 * m + 3 * i + 1))) +
         w ^ (i * (3 * i + 1) / 2) *
          (∏' n : ℕ,
            (1 - q ^ (3 * (2 * m + 1) * (n + 1))) *
            (1 - q ^ (3 * (2 * m + 1) * n + 3 * m - 3 * i + 1)) *
            (1 - q ^ (3 * (2 * m + 1) * n + 3 * m + 3 * i + 2)))) := by
  subst hwq
  have hpent : TauCeti.qPochhammerInf w w =
      ∑' r : ℤ, (-1 : 𝕜) ^ (-r) * w ^ pentagonal (-r) := by
    rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hw, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun r ↦ ?_
    rw [Equiv.neg_apply]
    congr 1
    rw [← zpow_natCast w, natCast_pentagonal]
  have hs_prod := (modIntEquiv m).summable_iff.mpr (summable_pentagonal_zpow hw)
  have hsplit : TauCeti.qPochhammerInf w w =
      ∑ i ∈ Finset.Icc (-(m : ℤ)) m,
        ∑' n : ℤ,
          (-1 : 𝕜) ^ (-((2 * (m : ℤ) + 1) * n + i)) *
            w ^ pentagonal (-((2 * (m : ℤ) + 1) * n + i)) := by
    rw [hpent, ← (modIntEquiv m).tsum_eq]
    have hpi := hs_prod.tsum_prod' fun i ↦ by
      simpa only [Function.comp_def] using
        hs_prod.comp_injective (show Function.Injective (Prod.mk i) from fun _ _ h ↦
          (Prod.mk.inj h).2)
    change (∑' c : ↥(Finset.Icc (-(m : ℤ)) m) × ℤ,
        ((fun r : ℤ ↦ (-1 : 𝕜) ^ (-r) * w ^ pentagonal (-r)) ∘ modIntEquiv m) c) = _
    rw [hpi]
    simp only [Function.comp_def, modIntEquiv, Equiv.coe_fn_mk]
    rw [tsum_fintype, ← Finset.sum_attach (Finset.Icc (-(m : ℤ)) m)]
    rfl
  rw [hsplit]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(m : ℤ)) m := by simp
  rw [← Finset.add_sum_erase _ _ h0mem]
  have h0_piece := analytic_mod_piece m h0mem hw
  simp only [add_zero, mul_zero, sub_zero, zpow_zero, neg_zero, pentagonal_zero, pow_zero,
    one_mul] at h0_piece ⊢
  have hm0 : ((3 * (m : ℤ) + 1).toNat) = 3 * m + 1 := by omega
  have hm1 : ((3 * (m : ℤ) + 2).toNat) = 3 * m + 2 := by omega
  rw [hm0, hm1] at h0_piece
  have h0_assoc :
      (∏' n : ℕ,
        (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * (n + 1))) *
        (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + (3 * m + 1))) *
        (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + (3 * m + 2)))) =
      ∏' n : ℕ,
        (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * (n + 1))) *
        (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + 3 * m + 1)) *
        (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + 3 * m + 2)) := by
    refine tprod_congr fun n ↦ ?_
    simp only [add_assoc]
  rw [h0_piece, h0_assoc]
  congr 1
  have herase : (Finset.Icc (-(m : ℤ)) m).erase 0 =
      Finset.Icc (-(m : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) m := by
    ext x
    simp only [Finset.mem_erase, ne_eq, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (-(m : ℤ)) (-1)) (Finset.Icc (1 : ℤ) m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  rw [herase, Finset.sum_union hdisj]
  have hneg_bij :
      (∑ x ∈ Finset.Icc (-(m : ℤ)) (-1),
          ∑' n : ℤ,
            (-1 : 𝕜) ^ (-((2 * (m : ℤ) + 1) * n + x)) *
              w ^ pentagonal (-((2 * (m : ℤ) + 1) * n + x))) =
        ∑ i ∈ Finset.Icc (1 : ℤ) m,
          ∑' n : ℤ,
            (-1 : 𝕜) ^ (-((2 * (m : ℤ) + 1) * n + (-i))) *
              w ^ pentagonal (-((2 * (m : ℤ) + 1) * n + (-i))) := by
    refine Finset.sum_nbij' (fun x ↦ -x) (fun i ↦ -i) ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro x _; simp
    · intro i _; simp
    · intro x _; simp only [neg_neg]
  rw [hneg_bij, ← Finset.sum_add_distrib]
  refine Finset.sum_nbij' Int.toNat (fun i : ℕ ↦ (i : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro x hx; rw [Finset.mem_Icc] at hx; omega
  · intro i _; exact Int.toNat_natCast i
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hi_nat : 1 ≤ i.toNat ∧ i.toNat ≤ m := by omega
    have hpos_mem : i ∈ Finset.Icc (-(m : ℤ)) m := by rw [Finset.mem_Icc]; omega
    have hneg_mem : -i ∈ Finset.Icc (-(m : ℤ)) m := by rw [Finset.mem_Icc]; omega
    rw [analytic_mod_piece m hneg_mem hw, analytic_mod_piece m hpos_mem hw]
    have hto : (i.toNat : ℤ) = i := by omega
    rw [← hto, Int.toNat_natCast, zpow_neg, ← inv_zpow, inv_neg, inv_one, zpow_natCast,
      neg_neg, pentagonal_natCast, pentagonal_neg_natCast]
    have e1 : (3 * (m : ℤ) - 3 * -(i.toNat : ℤ) + 1).toNat = 3 * m + 3 * i.toNat + 1 := by omega
    have e2 : (3 * (m : ℤ) + 3 * -(i.toNat : ℤ) + 2).toNat = 3 * m - 3 * i.toNat + 2 := by omega
    have e3 : (3 * (m : ℤ) - 3 * (i.toNat : ℤ) + 1).toNat = 3 * m - 3 * i.toNat + 1 := by omega
    have e4 : (3 * (m : ℤ) + 3 * (i.toNat : ℤ) + 2).toNat = 3 * m + 3 * i.toNat + 2 := by omega
    rw [e1, e2, e3, e4]
    have hswap :
        (∏' n : ℕ,
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * (n + 1))) *
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + (3 * m + 3 * i.toNat + 1))) *
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + (3 * m - 3 * i.toNat + 2)))) =
        ∏' n : ℕ,
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * (n + 1))) *
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + 3 * m - 3 * i.toNat + 2)) *
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + 3 * m + 3 * i.toNat + 1)) := by
      refine tprod_congr fun n ↦ ?_
      have hs1 : 3 * (2 * m + 1) * n + (3 * m - 3 * i.toNat + 2) =
          3 * (2 * m + 1) * n + 3 * m - 3 * i.toNat + 2 := by omega
      have hs2 : 3 * (2 * m + 1) * n + (3 * m + 3 * i.toNat + 1) =
          3 * (2 * m + 1) * n + 3 * m + 3 * i.toNat + 1 := by omega
      rw [hs1, hs2]
      ring
    have hplus :
        (∏' n : ℕ,
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * (n + 1))) *
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + (3 * m - 3 * i.toNat + 1))) *
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + (3 * m + 3 * i.toNat + 2)))) =
        ∏' n : ℕ,
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * (n + 1))) *
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + 3 * m - 3 * i.toNat + 1)) *
          (1 - (w ^ (2 * m + 1)) ^ (3 * (2 * m + 1) * n + 3 * m + 3 * i.toNat + 2)) := by
      refine tprod_congr fun n ↦ ?_
      have hs1 : 3 * (2 * m + 1) * n + (3 * m - 3 * i.toNat + 1) =
          3 * (2 * m + 1) * n + 3 * m - 3 * i.toNat + 1 := by omega
      have hs2 : 3 * (2 * m + 1) * n + (3 * m + 3 * i.toNat + 2) =
          3 * (2 * m + 1) * n + 3 * m + 3 * i.toNat + 2 := by omega
      rw [hs1, hs2]
    rw [hswap, hplus]
    ring

/-- **Section 2 analytic splitting (final `q ↦ q^(2m+1)` identity)**: for any `m : ℕ` and
`‖q‖ < 1` in a complete normed field `𝕜` (with the corrected `n = 0` lower bound on the `i = 0`
product),
$\prod_{n=1}^{\infty} (1 - q^n) = \prod_{n=0}^{\infty} (1 - q^{3(2m+1)^2(n+1)})
(1 - q^{3(2m+1)^2 n + (2m+1)(3m+1)})(1 - q^{3(2m+1)^2 n + (2m+1)(3m+2)}) + \cdots$. -/
theorem tprod_one_sub_pow_eq_sum_tripleProd (m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) =
      (∏' n : ℕ,
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 1))) *
        (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 2)))) +
      ∑ i ∈ Finset.Icc 1 m, (-1 : 𝕜) ^ i *
        (q ^ (i * (3 * i - 1) / 2) *
          (∏' n : ℕ,
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2))) *
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1)))) +
         q ^ (i * (3 * i + 1) / 2) *
          (∏' n : ℕ,
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1))) *
            (1 - q ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2))))) := by
  have h := qPochhammerInf_eq_sum_tripleProd m hq (q := q ^ (2 * m + 1)) rfl
  rw [_root_.QSeries.qPochhammerInf_self_eq_tprod hq] at h
  rw [h]
  congr 1
  · refine tprod_congr fun n ↦ ?_
    simp only [← pow_mul]
    congr 2 <;> congr 1 <;> congr 1 <;> ring
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    congr 1
    congr 1
    · congr 1
      refine tprod_congr fun n ↦ ?_
      simp only [← pow_mul]
      have h1 : (2 * m + 1) * (3 * (2 * m + 1) * (n + 1)) = 3 * (2 * m + 1) ^ 2 * (n + 1) := by
        ring
      have h2 : (2 * m + 1) * (3 * (2 * m + 1) * n + 3 * m - 3 * i + 2) =
          3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2) := by
        have hs : 3 * (2 * m + 1) * n + 3 * m - 3 * i + 2 =
            3 * (2 * m + 1) * n + (3 * m - 3 * i + 2) := by omega
        rw [hs, mul_add]
        ring
      have h3 : (2 * m + 1) * (3 * (2 * m + 1) * n + 3 * m + 3 * i + 1) =
          3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1) := by
        ring
      rw [h1, h2, h3]
    · congr 1
      refine tprod_congr fun n ↦ ?_
      simp only [← pow_mul]
      have h1 : (2 * m + 1) * (3 * (2 * m + 1) * (n + 1)) = 3 * (2 * m + 1) ^ 2 * (n + 1) := by
        ring
      have h2 : (2 * m + 1) * (3 * (2 * m + 1) * n + 3 * m - 3 * i + 1) =
          3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1) := by
        have hs : 3 * (2 * m + 1) * n + 3 * m - 3 * i + 1 =
            3 * (2 * m + 1) * n + (3 * m - 3 * i + 1) := by omega
        rw [hs, mul_add]
        ring
      have h3 : (2 * m + 1) * (3 * (2 * m + 1) * n + 3 * m + 3 * i + 2) =
          3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2) := by
        ring
      rw [h1, h2, h3]

end AnalyticSplitting

end QSeries

namespace Partition

open Nat.Partition
open PowerSeries
open FormalSeries

private lemma restrictedSeries_add_sum_pentagonal_eq_one_int (m : ℕ) :
    restrictedSeries ℤ (fun k ↦
        ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ k ≡ (2 * m + 1) * (3 * m + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ k ≡ (2 * m + 1) * (3 * m + 2) [MOD 3 * (2 * m + 1) ^ 2]) +
      ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ⟦X⟧) ^ i *
        ((X : ℤ⟦X⟧) ^ (i * (3 * i - 1) / 2) *
          restrictedSeries ℤ (fun k ↦
            ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m - 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m + 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2]) +
         (X : ℤ⟦X⟧) ^ (i * (3 * i + 1) / 2) *
          restrictedSeries ℤ (fun k ↦
            ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m - 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m + 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2])) = 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hsplit := congrArg (partitionSeries ℤ * ·) (pentagonalSeries_eq_sum_tripleProd ℤ m)
  rw [partitionSeries_mul_pentagonalSeries, mul_add, Finset.mul_sum] at hsplit
  have ha0 : 0 < (2 * m + 1) * (3 * m + 1) := Nat.mul_pos (by omega) (by omega)
  have hab0 : (2 * m + 1) * (3 * m + 1) < (2 * m + 1) * (3 * m + 2) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hbM0 : (2 * m + 1) * (3 * m + 2) < 3 * (2 * m + 1) ^ 2 := by
    rw [sq, show 3 * ((2 * m + 1) * (2 * m + 1)) = (2 * m + 1) * (6 * m + 3) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h0 := partitionSeries_mul_tprod_eq_restrictedSeries ℤ ha0 hab0 hbM0
    (P := fun k ↦
      ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
      ¬ k ≡ (2 * m + 1) * (3 * m + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
      ¬ k ≡ (2 * m + 1) * (3 * m + 2) [MOD 3 * (2 * m + 1) ^ 2])
    fun _ ↦ Iff.rfl
  rw [h0] at hsplit
  have hsum_eq :
      (∑ i ∈ Finset.Icc 1 m,
        partitionSeries ℤ * ((-1 : ℤ⟦X⟧) ^ i *
          ((X : ℤ⟦X⟧) ^ (i * (3 * i - 1) / 2) *
            (∏' n : ℕ,
              (1 - (X : ℤ⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
              (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 2))) *
              (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 1)))) +
           (X : ℤ⟦X⟧) ^ (i * (3 * i + 1) / 2) *
            (∏' n : ℕ,
              (1 - (X : ℤ⟦X⟧) ^ (3 * (2 * m + 1) ^ 2 * (n + 1))) *
              (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m - 3 * i + 1))) *
              (1 - X ^ (3 * (2 * m + 1) ^ 2 * n + (2 * m + 1) * (3 * m + 3 * i + 2))))))) =
      ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ⟦X⟧) ^ i *
        ((X : ℤ⟦X⟧) ^ (i * (3 * i - 1) / 2) *
          restrictedSeries ℤ (fun k ↦
            ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m - 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m + 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2]) +
         (X : ℤ⟦X⟧) ^ (i * (3 * i + 1) / 2) *
          restrictedSeries ℤ (fun k ↦
            ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m - 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m + 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2])) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have ha1 : 0 < (2 * m + 1) * (3 * m - 3 * i + 2) := Nat.mul_pos (by omega) (by omega)
    have hab1 : (2 * m + 1) * (3 * m - 3 * i + 2) < (2 * m + 1) * (3 * m + 3 * i + 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hbM1 : (2 * m + 1) * (3 * m + 3 * i + 1) < 3 * (2 * m + 1) ^ 2 := by
      rw [sq, show 3 * ((2 * m + 1) * (2 * m + 1)) = (2 * m + 1) * (6 * m + 3) by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h1 := partitionSeries_mul_tprod_eq_restrictedSeries ℤ ha1 hab1 hbM1
      (P := fun k ↦
        ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ k ≡ (2 * m + 1) * (3 * m - 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ k ≡ (2 * m + 1) * (3 * m + 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2])
      fun _ ↦ Iff.rfl
    have ha2 : 0 < (2 * m + 1) * (3 * m - 3 * i + 1) := Nat.mul_pos (by omega) (by omega)
    have hab2 : (2 * m + 1) * (3 * m - 3 * i + 1) < (2 * m + 1) * (3 * m + 3 * i + 2) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hbM2 : (2 * m + 1) * (3 * m + 3 * i + 2) < 3 * (2 * m + 1) ^ 2 := by
      rw [sq, show 3 * ((2 * m + 1) * (2 * m + 1)) = (2 * m + 1) * (6 * m + 3) by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 := partitionSeries_mul_tprod_eq_restrictedSeries ℤ ha2 hab2 hbM2
      (P := fun k ↦
        ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ k ≡ (2 * m + 1) * (3 * m - 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ k ≡ (2 * m + 1) * (3 * m + 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2])
      fun _ ↦ Iff.rfl
    rw [← h1, ← h2]
    ring
  rw [← hsum_eq, ← hsplit]

/-- **Generating-series form of the truncated mod-$3(2m+1)^2$ recurrence**: over any
commutative ring `R` and for every `m : ℕ`, the alternating finite sum of shifted restricted
partition generating series equals `1` in `R⟦X⟧`. -/
theorem restrictedSeries_add_sum_pentagonal_eq_one (R : Type*) [CommRing R] (m : ℕ) :
    restrictedSeries R (fun k ↦
        ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ k ≡ (2 * m + 1) * (3 * m + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ k ≡ (2 * m + 1) * (3 * m + 2) [MOD 3 * (2 * m + 1) ^ 2]) +
      ∑ i ∈ Finset.Icc 1 m, (-1 : R⟦X⟧) ^ i *
        ((X : R⟦X⟧) ^ (i * (3 * i - 1) / 2) *
          restrictedSeries R (fun k ↦
            ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m - 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m + 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2]) +
         (X : R⟦X⟧) ^ (i * (3 * i + 1) / 2) *
          restrictedSeries R (fun k ↦
            ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m - 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ k ≡ (2 * m + 1) * (3 * m + 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2])) = 1 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    (restrictedSeries_add_sum_pentagonal_eq_one_int m)
  simpa only [map_add, map_sum, map_mul, map_pow, map_neg, map_one, map_X, map_restrictedSeries]
    using h

private lemma coeff_X_pow_mul_restrictedSeries (n d : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    PowerSeries.coeff n ((X : ℤ⟦X⟧) ^ d * restrictedSeries ℤ P) =
      Int.extendZero (fun k ↦ (#(restricted k P) : ℤ)) ((n : ℤ) - (d : ℤ)) := by
  by_cases hdn : d ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdn
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [Nat.le_add_right d k, ↓reduceIte, Nat.add_sub_cancel_left, coeff_restrictedSeries]
    rw [show ((d + k : ℕ) : ℤ) - (d : ℤ) = (k : ℤ) by omega, Int.extendZero_natCast]
  · have hlt : n < d := Nat.lt_of_not_ge hdn
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [hdn, ↓reduceIte]
    rw [Int.extendZero_of_neg _ (by omega)]

/-- **Exact `n : ℤ` extension of the general identity**: with `p(k | ...) = 0` for `k < 0`
(`Int.extendZero`), the alternating sum equals `if n = 0 then 1 else 0` for every `m : ℕ` and
every `n : ℤ` (clarifying `main.tex` line 170, where the right-hand side is `1` rather than `0`
at `n = 0`). -/
theorem sum_extendZero_restricted_pentagonal_eq_ite (m : ℕ) (n : ℤ) :
    Int.extendZero (fun k : ℕ ↦ (#(restricted k fun p ↦
        ¬ p ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ p ≡ (2 * m + 1) * (3 * m + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
        ¬ p ≡ (2 * m + 1) * (3 * m + 2) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ)) n +
      ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ) ^ i *
        (Int.extendZero (fun k : ℕ ↦ (#(restricted k fun p ↦
            ¬ p ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m - 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m + 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ))
            (n - (i * (3 * i - 1) / 2 : ℕ)) +
         Int.extendZero (fun k : ℕ ↦ (#(restricted k fun p ↦
            ¬ p ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m - 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
            ¬ p ≡ (2 * m + 1) * (3 * m + 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ))
            (n - (i * (3 * i + 1) / 2 : ℕ))) =
      if n = 0 then 1 else 0 := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, Int.extendZero_natCast]
    have hcoeff := congrArg (PowerSeries.coeff k) (restrictedSeries_add_sum_pentagonal_eq_one ℤ m)
    rw [map_add, map_sum, coeff_restrictedSeries, PowerSeries.coeff_one] at hcoeff
    simp only [Nat.cast_eq_zero]
    rw [← hcoeff]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ((-1 : ℤ⟦X⟧) ^ i) = PowerSeries.C ((-1 : ℤ) ^ i) by simp,
      PowerSeries.coeff_C_mul, map_add, coeff_X_pow_mul_restrictedSeries,
      coeff_X_pow_mul_restrictedSeries]
  | negSucc r =>
    have hn_neg : Int.negSucc r < 0 := Int.negSucc_lt_zero r
    have hne : Int.negSucc r ≠ 0 := hn_neg.ne
    simp only [hne, ↓reduceIte, Int.extendZero_of_neg _ hn_neg, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : Int.negSucc r - ((i * (3 * i - 1) / 2 : ℕ) : ℤ) < 0 := by omega
    have h2 : Int.negSucc r - ((i * (3 * i + 1) / 2 : ℕ) : ℤ) < 0 := by omega
    rw [Int.extendZero_of_neg _ h1, Int.extendZero_of_neg _ h2, add_zero, mul_zero]

/-- **Truncated mod-$3(2m+1)^2$ restricted partition recurrence**: for every integer `m ≥ 1` and
`n ≥ m * (3 * m + 1) / 2`,
$0 = p(n \mid \mathrm{parts} \not\equiv 0, (2m+1)(3m+1), (2m+1)(3m+2)) +
\sum_{i=1}^m (-1)^i [ p(n - i(3i-1)/2 \mid \dots) + p(n - i(3i+1)/2 \mid \dots) ]$,
with all congruences modulo $3(2m+1)^2$. -/
theorem sum_restricted_pentagonal_eq_zero (m n : ℕ) (hm : 1 ≤ m)
    (hn : m * (3 * m + 1) / 2 ≤ n) :
    (0 : ℤ) =
      (#(restricted n fun k ↦
          ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
          ¬ k ≡ (2 * m + 1) * (3 * m + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
          ¬ k ≡ (2 * m + 1) * (3 * m + 2) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ) +
        ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ) ^ i *
          ((#(restricted (n - i * (3 * i - 1) / 2) fun k ↦
              ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
              ¬ k ≡ (2 * m + 1) * (3 * m - 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2] ∧
              ¬ k ≡ (2 * m + 1) * (3 * m + 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ) +
           (#(restricted (n - i * (3 * i + 1) / 2) fun k ↦
              ¬ k ≡ 0 [MOD 3 * (2 * m + 1) ^ 2] ∧
              ¬ k ≡ (2 * m + 1) * (3 * m - 3 * i + 1) [MOD 3 * (2 * m + 1) ^ 2] ∧
              ¬ k ≡ (2 * m + 1) * (3 * m + 3 * i + 2) [MOD 3 * (2 * m + 1) ^ 2]) : ℤ)) := by
  have hm_pos : 1 ≤ m * (3 * m + 1) / 2 := by
    have hmul : 4 ≤ m * (3 * m + 1) := by nlinarith
    omega
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have h := sum_extendZero_restricted_pentagonal_eq_ite m (n : ℤ)
  simp only [hn0, ↓reduceIte, Int.extendZero_natCast] at h
  symm
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hi_le1 : i * (3 * i - 1) / 2 ≤ i * (3 * i + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left i (by omega))
  have hi_le2 : i * (3 * i + 1) / 2 ≤ m * (3 * m + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hi.2 (by omega))
  have hle1 : i * (3 * i - 1) / 2 ≤ n := hi_le1.trans (hi_le2.trans hn)
  have hle2 : i * (3 * i + 1) / 2 ≤ n := hi_le2.trans hn
  rw [show (n : ℤ) - ((i * (3 * i - 1) / 2 : ℕ) : ℤ) = ((n - i * (3 * i - 1) / 2 : ℕ) : ℤ) by
      omega,
    show (n : ℤ) - ((i * (3 * i + 1) / 2 : ℕ) : ℤ) = ((n - i * (3 * i + 1) / 2 : ℕ) : ℤ) by
      omega,
    Int.extendZero_natCast, Int.extendZero_natCast]

private lemma card_restricted_modEq_self {M a b n : ℕ} :
    #(restricted n fun k ↦ ¬ k ≡ a [MOD M] ∧ ¬ k ≡ b [MOD M] ∧ ¬ k ≡ M [MOD M]) =
      #(restricted n fun k ↦ ¬ k ≡ 0 [MOD M] ∧ ¬ k ≡ a [MOD M] ∧ ¬ k ≡ b [MOD M]) := by
  congr 1
  ext p
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hp k hk ↦ ?_, fun hp k hk ↦ ?_⟩
  · have h := hp k hk
    have h0 : k ≡ 0 [MOD M] ↔ k ≡ M [MOD M] := by
      simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_self]
    tauto
  · have h := hp k hk
    have h0 : k ≡ 0 [MOD M] ↔ k ≡ M [MOD M] := by
      simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_self]
    tauto

/-- **Fibonacci-like restricted partition identity (mod 27)**: for `n ≥ 2`,
$p(n \mid \mathrm{parts} \not\equiv 12, 15, 27 \pmod{27})
= p(n - 1 \mid \mathrm{parts} \not\equiv 6, 21, 27 \pmod{27})
+ p(n - 2 \mid \mathrm{parts} \not\equiv 3, 24, 27 \pmod{27})$. -/
theorem card_restricted_fibonacci_like (n : ℕ) (hn : 2 ≤ n) :
    #(restricted n fun k ↦ ¬ k ≡ 12 [MOD 27] ∧ ¬ k ≡ 15 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) =
      #(restricted (n - 1) fun k ↦
          ¬ k ≡ 6 [MOD 27] ∧ ¬ k ≡ 21 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) +
      #(restricted (n - 2) fun k ↦
          ¬ k ≡ 3 [MOD 27] ∧ ¬ k ≡ 24 [MOD 27] ∧ ¬ k ≡ 27 [MOD 27]) := by
  have h := sum_restricted_pentagonal_eq_zero 1 n le_rfl (by simpa using hn)
  have h1 : 1 * (3 * 1 - 1) / 2 = 1 := rfl
  have h2 : 1 * (3 * 1 + 1) / 2 = 2 := rfl
  norm_num [Finset.Icc_self] at h
  rw [h1, h2] at h
  rw [card_restricted_modEq_self (M := 27), card_restricted_modEq_self (M := 27),
    card_restricted_modEq_self (M := 27)]
  omega

/-- **Mod-75 restricted partition identity (`m = 2`)**: for `n ≥ 7`,
$p(n \mid \mathrm{parts} \not\equiv 35, 40, 75 \pmod{75})
= p(n - 1 \mid \mathrm{parts} \not\equiv 25, 50, 75 \pmod{75})
+ p(n - 2 \mid \mathrm{parts} \not\equiv 20, 55, 75 \pmod{75})
- p(n - 5 \mid \mathrm{parts} \not\equiv 10, 65, 75 \pmod{75})
- p(n - 7 \mid \mathrm{parts} \not\equiv 5, 70, 75 \pmod{75})$. -/
theorem card_restricted_seventyFive (n : ℕ) (hn : 7 ≤ n) :
    (#(restricted n fun k ↦ ¬ k ≡ 35 [MOD 75] ∧ ¬ k ≡ 40 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) : ℤ) =
      (#(restricted (n - 1) fun k ↦
          ¬ k ≡ 25 [MOD 75] ∧ ¬ k ≡ 50 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) : ℤ) +
      (#(restricted (n - 2) fun k ↦
          ¬ k ≡ 20 [MOD 75] ∧ ¬ k ≡ 55 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) : ℤ) -
      (#(restricted (n - 5) fun k ↦
          ¬ k ≡ 10 [MOD 75] ∧ ¬ k ≡ 65 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) : ℤ) -
      (#(restricted (n - 7) fun k ↦
          ¬ k ≡ 5 [MOD 75] ∧ ¬ k ≡ 70 [MOD 75] ∧ ¬ k ≡ 75 [MOD 75]) : ℤ) := by
  have h := sum_restricted_pentagonal_eq_zero 2 n (by omega) (by simpa using hn)
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)] at h
  have h1 : 1 * (3 * 1 - 1) / 2 = 1 := rfl
  have h2 : 1 * (3 * 1 + 1) / 2 = 2 := rfl
  have h5 : 2 * (3 * 2 - 1) / 2 = 5 := rfl
  have h7 : 2 * (3 * 2 + 1) / 2 = 7 := rfl
  norm_num at h
  rw [h1, h2, h5, h7] at h
  rw [card_restricted_modEq_self (M := 75), card_restricted_modEq_self (M := 75),
    card_restricted_modEq_self (M := 75), card_restricted_modEq_self (M := 75),
    card_restricted_modEq_self (M := 75)]
  linarith

/-- **Trivial `m = 0` vanishing**: for `1 ≤ n`, no partition of `n` has all parts incongruent to
`0, 1, 2` modulo `3`, so the restricted count vanishes. -/
theorem card_restricted_mod_three_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    #(restricted n fun k ↦ ¬ k ≡ 0 [MOD 3] ∧ ¬ k ≡ 1 [MOD 3] ∧ ¬ k ≡ 2 [MOD 3]) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hne : p.parts ≠ 0 := by
    intro h0
    have hs := p.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
  have hnot := hp k hk
  simp only [Nat.ModEq] at hnot
  omega

end Partition

end Papers.arxiv_2308_06289
