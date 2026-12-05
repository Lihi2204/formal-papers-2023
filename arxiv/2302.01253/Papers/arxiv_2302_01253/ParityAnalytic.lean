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

public import Papers.arxiv_2302_01253.Defs

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Analytic Parity Generating Series, Partition Scaling, and Glaisher's Binary Bijection

This module formalizes, in Lean with standard axioms, the analytic generating-series proof of the
signed length-parity identity $(-1)^n Q_2(n) = b_{6,e}(n) - b_{6,o}(n)$, together with the reusable
part-scaling, part-division, and explicit Glaisher binary-bijection infrastructure required for the
combinatorial proof in Cristina Ballantine and Mircea Merca, "$6$-regular partitions: new
combinatorial properties, congruences, and linear inequalities" (`arXiv:2302.01253v1`).

## Main declarations

- **Analytic generating-series proof**: `b6LengthCount`, `sum_b6LengthCount`,
  `sum_neg_one_pow_card_parts_regularPartitions`, `sum_neg_one_pow_mul_b6LengthCount`,
  `b6LengthSeries`, `hasProd_b6LengthSeries`, `b6SignedSeries`,
  `b6LengthSeries_neg_one_eq_b6SignedSeries`, `hasProd_b6SignedSeries`,
  `b6SignedSeries_mul_tprod_one_add_X_pow`, `tprod_one_sub_odd_mul_tprod_one_add_X_pow`,
  `b6SignedSeries_eq_tprod_odd_mul_six`, `b6SignedSeries_eq_rescale_q2Series`,
  `neg_one_pow_mul_q2_eq_b6e_sub_b6o_analytic`.
- **Partition scaling and division**: `mul_multiset_sum_map_div`, `scalePartition`, `divPartition`,
  `divPartition_scalePartition_parts`, `scalePartition_divPartition_parts`.
- **Glaisher's explicit binary bijection**: `existsUnique_two_pow_mul_of_pos`,
  `glaisherBinaryEquiv`, `glaisherBinaryEquiv_parts_congr`, `glaisherBinaryEquiv_symm_parts_congr`,
  `count_glaisherBinaryEquiv_two_pow_mul`, `mem_glaisherBinaryEquiv_two_pow_mul_iff`,
  `count_glaisherBinaryEquiv_symm_of_odd`, `forall_even_count_iff_forall_even_glaisherBinaryEquiv`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 273–275 (`\label{Th:1}`): `neg_one_pow_mul_q2_eq_b6e_sub_b6o_analytic`.
- Lines 559–589 (`\label{S2}`, Section 3.1 analytic proof): `b6LengthCount`, `b6LengthCount_def`,
  `b6LengthCount_zero_zero`, `b6LengthCount_eq_zero_of_gt`, `sum_b6LengthCount`,
  `sum_neg_one_pow_card_parts_regularPartitions`, `sum_neg_one_pow_mul_b6LengthCount`,
  `b6LengthSeries`, `b6LengthSeries_def`, `coeff_b6LengthSeries`, `constantCoeff_b6LengthSeries`,
  `hasProd_b6LengthSeries`, `b6SignedSeries`, `b6SignedSeries_def`, `coeff_b6SignedSeries`,
  `constantCoeff_b6SignedSeries`, `map_b6SignedSeries`, `b6LengthSeries_neg_one_eq_b6SignedSeries`,
  `hasProd_b6SignedSeries`, `b6SignedSeries_mul_tprod_one_add_X_pow`,
  `tprod_one_sub_odd_mul_tprod_one_add_X_pow`, `b6SignedSeries_eq_tprod_odd_mul_six`,
  `b6SignedSeries_eq_rescale_q2Series`.
- Lines 611–616 (`\label{S2}`, Section 3.2 scaling, division, and Glaisher map $\varphi_{Gl}$):
  `mul_multiset_sum_map_div`, `scalePartition`, `scalePartition_parts`, `card_scalePartition_parts`,
  `mem_scalePartition_parts`, `dvd_of_mem_scalePartition_parts`, `count_scalePartition_parts_mul`,
  `count_scalePartition_parts_of_not_dvd`, `nodup_scalePartition_parts`, `divPartition`,
  `divPartition_parts`, `card_divPartition_parts`, `count_divPartition_parts`,
  `mem_divPartition_parts`, `nodup_divPartition_parts`, `divPartition_scalePartition_parts`,
  `scalePartition_divPartition_parts`, `existsUnique_two_pow_mul_of_pos`, `mem_odds_iff`,
  `mem_distincts_iff`, `glaisherBinaryEquiv`, `glaisherBinaryEquiv_zero`,
  `glaisherBinaryEquiv_parts_congr`, `glaisherBinaryEquiv_symm_parts_congr`,
  `count_glaisherBinaryEquiv_two_pow_mul`, `mem_glaisherBinaryEquiv_two_pow_mul_iff`,
  `count_glaisherBinaryEquiv_symm_of_odd`, `count_glaisherBinaryEquiv_symm_of_even`,
  `forall_even_count_iff_forall_even_glaisherBinaryEquiv`.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2302_01253

/-! ### 1. Analytic Generating-Series Proof -/

/-- The number $b_6(n, m)$ of $6$-regular partitions of $n$ into exactly $m$ parts. -/
def b6LengthCount (n m : ℕ) : ℕ :=
  #((regularPartitions 6 n).filter fun p ↦ p.parts.card = m)

/-- Definitional unfolding of `b6LengthCount`. -/
theorem b6LengthCount_def (n m : ℕ) :
    b6LengthCount n m = #((regularPartitions 6 n).filter fun p ↦ p.parts.card = m) := by rfl

/-- The unique empty partition of $0$ gives $b_6(0, 0) = 1$. -/
@[simp] theorem b6LengthCount_zero_zero : b6LengthCount 0 0 = 1 := by
  rw [b6LengthCount_def, Finset.filter_true_of_mem (fun p _ ↦ by simp), ← bRegular_def,
    bRegular_zero]

/-- No $6$-regular partition of $n$ has strictly more than $n$ parts. -/
theorem b6LengthCount_eq_zero_of_gt {n m : ℕ} (h : n < m) : b6LengthCount n m = 0 := by
  rw [b6LengthCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun p _ hp ↦ absurd (hp ▸ p.card_parts_le) (not_le_of_gt h)

/-- Summing $b_6(n, m)$ over $0 \le m \le n$ recovers $b_6(n)$. -/
theorem sum_b6LengthCount (n : ℕ) : ∑ m ∈ Finset.range (n + 1), b6LengthCount n m = b6 n := by
  rw [b6_def, bRegular_def]
  exact (Finset.card_eq_sum_card_fiberwise fun p _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le p.card_parts_le)).symm

/-- Summing $(-1)^{\ell(\lambda)}$ over all $6$-regular partitions $\lambda$ of $n$ yields
$b_{6,e}(n) - b_{6,o}(n)$. -/
theorem sum_neg_one_pow_card_parts_regularPartitions (n : ℕ) :
    ∑ p ∈ regularPartitions 6 n, (-1 : ℤ) ^ p.parts.card = (b6e n : ℤ) - (b6o n : ℤ) := by
  rw [← Finset.sum_filter_add_sum_filter_not (regularPartitions 6 n) (fun p ↦ Even p.parts.card)]
  have he : ∑ p ∈ (regularPartitions 6 n).filter (fun p ↦ Even p.parts.card),
      (-1 : ℤ) ^ p.parts.card = (b6e n : ℤ) := by
    rw [b6e_def, b6ePartitions_def,
      Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow]
    simp
  have ho : ∑ p ∈ (regularPartitions 6 n).filter (fun p ↦ ¬ Even p.parts.card),
      (-1 : ℤ) ^ p.parts.card = -(b6o n : ℤ) := by
    have hflt : (regularPartitions 6 n).filter (fun p ↦ ¬ Even p.parts.card) = b6oPartitions n := by
      rw [b6oPartitions_def]; exact Finset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd
    rw [hflt, b6o_def, Finset.sum_congr rfl fun p hp ↦ (mem_b6oPartitions.mp hp).2.neg_one_pow]
    simp
  rw [he, ho, sub_eq_add_neg]

/-- Alternating length-sum identity $\sum_{m=0}^{n} (-1)^m b_6(n, m) = b_{6,e}(n) - b_{6,o}(n)$. -/
theorem sum_neg_one_pow_mul_b6LengthCount (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ m * (b6LengthCount n m : ℤ) =
      (b6e n : ℤ) - (b6o n : ℤ) := by
  rw [← sum_neg_one_pow_card_parts_regularPartitions n,
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : n.Partition ↦ p.parts.card) fun p _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le p.card_parts_le)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcongr : ∀ p ∈ (regularPartitions 6 n).filter (fun p ↦ p.parts.card = m),
      (-1 : ℤ) ^ p.parts.card = (-1 : ℤ) ^ m :=
    fun p hp ↦ congrArg ((-1 : ℤ) ^ ·) (Finset.mem_filter.mp hp).2
  rw [b6LengthCount_def, Finset.sum_congr rfl hcongr]
  simp [mul_comm]

/-- Specialized length-weighted $6$-regular generating series
$F(z, X) = \sum_{n \ge 0} (\sum_{m=0}^n b_6(n, m) z^m) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def b6LengthSeries (R : Type*) [CommRing R] (z : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), z ^ m * (b6LengthCount n m : R)

/-- Definitional unfolding of `b6LengthSeries`. -/
theorem b6LengthSeries_def (R : Type*) [CommRing R] (z : R) :
    b6LengthSeries R z =
      PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), z ^ m * (b6LengthCount n m : R) := by rfl

/-- The $n$-th coefficient of `b6LengthSeries R z`. -/
@[simp] theorem coeff_b6LengthSeries (R : Type*) [CommRing R] (z : R) (n : ℕ) :
    (b6LengthSeries R z).coeff n =
      ∑ m ∈ Finset.range (n + 1), z ^ m * (b6LengthCount n m : R) := PowerSeries.coeff_mk n _

/-- The constant coefficient of `b6LengthSeries R z` is $1$. -/
@[simp] theorem constantCoeff_b6LengthSeries (R : Type*) [CommRing R] (z : R) :
    (b6LengthSeries R z).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_b6LengthSeries, Finset.sum_range_one,
    pow_zero, b6LengthCount_zero_zero, Nat.cast_one, mul_one]

/-- Signed length-parity generating series
$F(-1, X) = \sum_{n \ge 0} (b_{6,e}(n) - b_{6,o}(n)) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def b6SignedSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((b6e n : R) - (b6o n : R))

/-- Definitional unfolding of `b6SignedSeries`. -/
theorem b6SignedSeries_def (R : Type*) [CommRing R] :
    b6SignedSeries R = PowerSeries.mk fun n ↦ ((b6e n : R) - (b6o n : R)) := by rfl

/-- The $n$-th coefficient of `b6SignedSeries R` is $b_{6,e}(n) - b_{6,o}(n)$. -/
@[simp] theorem coeff_b6SignedSeries (R : Type*) [CommRing R] (n : ℕ) :
    (b6SignedSeries R).coeff n = (b6e n : R) - (b6o n : R) := PowerSeries.coeff_mk n _

/-- The constant coefficient of `b6SignedSeries R` is $1$. -/
@[simp] theorem constantCoeff_b6SignedSeries (R : Type*) [CommRing R] :
    (b6SignedSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_b6SignedSeries, b6e_zero, b6o_zero,
    Nat.cast_one, Nat.cast_zero, sub_zero]

/-- Ring homomorphisms commute with `b6SignedSeries`. -/
@[simp] theorem map_b6SignedSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (b6SignedSeries R) = b6SignedSeries S := by ext n; simp

/-- Evaluating $F(z, X)$ at $z = -1$ yields the signed generating series `b6SignedSeries R`. -/
theorem b6LengthSeries_neg_one_eq_b6SignedSeries (R : Type*) [CommRing R] :
    b6LengthSeries R (-1 : R) = b6SignedSeries R := by
  ext n; rw [coeff_b6LengthSeries, coeff_b6SignedSeries]
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_sub, map_natCast] using
    congrArg (Int.castRingHom R) (sum_neg_one_pow_mul_b6LengthCount n)

private lemma prod_pow_eq_pow_sum {R ι : Type*} [CommMonoid R] (s : Finset ι) (z : R)
    (g : ι → ℕ) : (∏ i ∈ s, z ^ g i) = z ^ (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.prod_cons, Finset.sum_cons, pow_add, ih]

private lemma b6LengthSeries_eq_genFun (R : Type*) [CommRing R] (z : R) :
    b6LengthSeries R z = Nat.Partition.genFun (fun i c ↦ if ¬ 6 ∣ i then z ^ c else (0 : R)) := by
  ext n; rw [coeff_b6LengthSeries, Nat.Partition.coeff_genFun]
  have hlhs : ∑ m ∈ Finset.range (n + 1), z ^ m * (b6LengthCount n m : R) =
      ∑ p ∈ regularPartitions 6 n, z ^ p.parts.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : n.Partition ↦ p.parts.card) fun p _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le p.card_parts_le)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcongr : ∀ p ∈ (regularPartitions 6 n).filter (fun p ↦ p.parts.card = m),
        z ^ p.parts.card = z ^ m :=
      fun p hp ↦ congrArg (z ^ ·) (Finset.mem_filter.mp hp).2
    rw [b6LengthCount_def, Finset.sum_congr rfl hcongr]
    simp [mul_comm]
  rw [hlhs, ← Finset.sum_subset (Finset.subset_univ (regularPartitions 6 n))]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_regularPartitions] at hp
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    have hprod : ∏ i ∈ p.parts.toFinset, (if ¬ 6 ∣ i then z ^ p.parts.count i else 0) =
        ∏ i ∈ p.parts.toFinset, z ^ p.parts.count i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [hp i (Multiset.mem_toFinset.mp hi)]
    rw [hprod, prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]
  · intro p _ hp
    rw [mem_regularPartitions] at hp; push Not at hp; obtain ⟨m, hm, hdvd⟩ := hp
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hm) (by simp [hdvd])

/-- Infinite-product expansion of the bivariate length generating series $F(z, X)$. -/
theorem hasProd_b6LengthSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (z : R) :
    HasProd
      (fun i : ℕ ↦
        if ¬ 6 ∣ (i + 1) then
          1 + ∑' j : ℕ, z ^ (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))
        else 1)
      (b6LengthSeries R z) := by
  rw [b6LengthSeries_eq_genFun]
  convert Nat.Partition.hasProd_genFun (fun i c ↦ if ¬ 6 ∣ i then z ^ c else (0 : R)) using 1
  ext1 i
  by_cases h6 : 6 ∣ (i + 1) <;> simp [h6]

/-- Infinite-product expansion of `b6SignedSeries R` obtained from `Nat.Partition.hasProd_genFun`
at the length-parity character `f i c := if ¬ 6 ∣ i then (-1) ^ c else 0`. -/
theorem hasProd_b6SignedSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    HasProd
      (fun i : ℕ ↦
        if ¬ 6 ∣ (i + 1) then
          1 + ∑' j : ℕ, (-1 : R) ^ (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))
        else 1)
      (b6SignedSeries R) := by
  rw [← b6LengthSeries_neg_one_eq_b6SignedSeries R]
  exact hasProd_b6LengthSeries R (-1 : R)

private noncomputable def altGeomSeries (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ if m ∣ k then (-1 : R) ^ (k / m) else 0

private lemma altGeomSeries_mul_one_add_X_pow {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) :
    altGeomSeries R m * (1 + (PowerSeries.X : R⟦X⟧) ^ m) = 1 := by
  ext k
  rw [mul_add, mul_one, map_add, mul_comm (altGeomSeries R m) ((PowerSeries.X : R⟦X⟧) ^ m)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [altGeomSeries, hm.ne']
  · rw [PowerSeries.coeff_one]
    simp only [hk.ne', ↓reduceIte]
    rcases lt_or_ge k m with hlt | hge
    · have hnd : ¬ m ∣ k := Nat.not_dvd_of_pos_of_lt hk hlt
      rw [PowerSeries.coeff_X_pow_mul']
      simp [altGeomSeries, hnd, not_le_of_gt hlt]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [add_comm m r, PowerSeries.coeff_X_pow_mul]
      by_cases hd : m ∣ r
      · obtain ⟨q, rfl⟩ := hd
        have hmul_eq : m * q + m = m * (q + 1) := by ring
        have hd' : m ∣ m * q + m := ⟨q + 1, hmul_eq⟩
        have hdiv1 : (m * q + m) / m = q + 1 := by rw [hmul_eq, Nat.mul_div_right _ hm]
        have hdiv2 : (m * q) / m = q := Nat.mul_div_right q hm
        simp only [altGeomSeries, PowerSeries.coeff_mk, hd', dvd_mul_right, ↓reduceIte, hdiv1,
          hdiv2]
        rw [pow_succ]; ring
      · have hd' : ¬ m ∣ (r + m) := fun ⟨q, hq⟩ ↦ hd ⟨q - 1, by
          rcases q with _ | q
          · omega
          · simp only [Nat.add_sub_cancel]; linarith⟩
        simp [altGeomSeries, hd, hd']

private lemma X_pow_dvd_altGeomSeries_sub_one {R : Type*} [CommRing R] {m d : ℕ} (hdm : d < m) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ altGeomSeries R m - 1 := by
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, altGeomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · have hnd : ¬ m ∣ k := Nat.not_dvd_of_pos_of_lt hk0 (by omega)
    simp [hnd, hk0.ne']

private lemma signedFactor_eq_altGeomSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (i : ℕ) :
    (1 : R⟦X⟧) + ∑' j : ℕ, (-1 : R) ^ (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1)) =
      altGeomSeries R (i + 1) := by
  let f : ℕ → ℕ → R := fun _ c ↦ (-1 : R) ^ c
  ext k
  rw [map_add,
    (Nat.Partition.summable_genFun_term f i).map_tsum _
      (PowerSeries.WithPiTopology.continuous_coeff R k),
    altGeomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [↓reduceIte, dvd_zero, Nat.zero_div, pow_zero]
    have h0 : ∀ j : ℕ,
        PowerSeries.coeff 0 (f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
        0 := fun j ↦ by
      rw [map_smul, PowerSeries.coeff_X_pow]
      have hne : (0 : ℕ) ≠ (i + 1) * (j + 1) := (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j)).ne
      simp [hne]
    simp [h0]
  · simp only [hk0.ne', ↓reduceIte, zero_add]
    by_cases hd : (i + 1) ∣ k
    · obtain ⟨q, rfl⟩ := hd
      have hq0 : 0 < q := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk0
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq0.ne'
      rw [tsum_eq_single b]
      · simp [f, PowerSeries.coeff_X_pow]
      · intro j hj
        have hne : (i + 1) * (b + 1) ≠ (i + 1) * (j + 1) := fun heq ↦
          hj (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) heq)).symm
        simp [PowerSeries.coeff_X_pow, hne]
    · have h0 : ∀ j : ℕ,
          PowerSeries.coeff k (f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
          0 := fun j ↦ by
        have hne : k ≠ (i + 1) * (j + 1) := fun heq ↦ hd ⟨j + 1, heq⟩
        simp [PowerSeries.coeff_X_pow, hne]
      simp [hd, h0]

/-- Product-quotient identity $F(-1, X) (-X; X)_\infty = (-X^6; X^6)_\infty$ in
$R\llbracket X \rrbracket$. -/
theorem b6SignedSeries_mul_tprod_one_add_X_pow (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    b6SignedSeries R * (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1))) =
      ∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * (k + 1))) := by
  rw [← (hasProd_b6SignedSeries R).tprod_eq]
  have hcongr :
      (fun i : ℕ ↦
        if ¬ 6 ∣ (i + 1) then
          (1 : R⟦X⟧) + ∑' j : ℕ, (-1 : R) ^ (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))
        else 1) =
      fun i : ℕ ↦ if ¬ 6 ∣ (i + 1) then altGeomSeries R (i + 1) else 1 := by
    ext1 i
    by_cases h6 : 6 ∣ (i + 1)
    · simp [h6]
    · simp only [h6, not_false_eq_true, ↓reduceIte]
      exact signedFactor_eq_altGeomSeries (R := R) i
  rw [hcongr, PowerSeries.tprod_mul_tprod]
  · have hmul : (fun i : ℕ ↦
        (if ¬ 6 ∣ (i + 1) then altGeomSeries R (i + 1) else 1) *
          (1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1))) =
        fun i : ℕ ↦ if 6 ∣ (i + 1) then 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1 := by
      ext1 i
      by_cases h6 : 6 ∣ (i + 1) <;> simp [h6, altGeomSeries_mul_one_add_X_pow (Nat.succ_pos i)]
    rw [hmul, PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 6)
      (fun d ↦ ⟨d, fun i hi ↦ by
        split_ifs
        · rw [add_sub_cancel_left]; exact pow_dvd_pow _ (Nat.succ_le_succ hi)
        · simp⟩)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have hr0 : ∀ k, ¬ 6 ∣ (6 * k + 0 + 1) := fun _ ↦ by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hr1 : ∀ k, ¬ 6 ∣ (6 * k + 1 + 1) := fun _ ↦ by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hr2 : ∀ k, ¬ 6 ∣ (6 * k + 2 + 1) := fun _ ↦ by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hr3 : ∀ k, ¬ 6 ∣ (6 * k + 3 + 1) := fun _ ↦ by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hr4 : ∀ k, ¬ 6 ∣ (6 * k + 4 + 1) := fun _ ↦ by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hr5 : ∀ k, 6 ∣ (6 * k + 5 + 1) := fun k ↦ ⟨k + 1, by omega⟩
    simp only [hr0, hr1, hr2, hr3, hr4, hr5, ↓reduceIte, tprod_one, one_mul, mul_one]
    exact tprod_congr fun _ ↦ rfl
  · refine fun d ↦ ⟨d, fun i hi ↦ ?_⟩
    by_cases h6 : 6 ∣ (i + 1)
    · simp [h6]
    · simp only [h6, not_false_eq_true, ↓reduceIte]
      exact X_pow_dvd_altGeomSeries_sub_one (R := R) (Nat.lt_succ_of_le hi)
  · exact fun d ↦ ⟨d, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow _ (Nat.succ_le_succ hi)⟩

/-- Euler's infinite-product reciprocity $(X; X^2)_\infty (-X; X)_\infty = 1$ in
$R\llbracket X \rrbracket$. -/
theorem tprod_one_sub_odd_mul_tprod_one_add_X_pow (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1))) *
      (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1))) = 1 := by
  rw [mul_comm]
  exact PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd

/-- Infinite-product factorization $F(-1, X) = (X; X^2)_\infty (-X^6; X^6)_\infty$ in
$R\llbracket X \rrbracket$. -/
theorem b6SignedSeries_eq_tprod_odd_mul_six (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    b6SignedSeries R =
      (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1))) *
        (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * (k + 1)))) := by
  calc
    b6SignedSeries R
      = b6SignedSeries R *
          ((∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1))) *
            (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1)))) := by
          rw [PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd, mul_one]
    _ = (b6SignedSeries R * (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1))) := (mul_assoc _ _ _).symm
    _ = _ := by rw [b6SignedSeries_mul_tprod_one_add_X_pow R, mul_comm]

private lemma X_pow_dvd_rescale_of_dvd {R : Type*} [CommRing R] (a : R) {f : R⟦X⟧} {n : ℕ}
    (h : (PowerSeries.X : R⟦X⟧) ^ n ∣ f) :
    (PowerSeries.X : R⟦X⟧) ^ n ∣ PowerSeries.rescale a f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro d hd; rw [PowerSeries.coeff_rescale, h d hd, mul_zero]

private lemma rescale_tprod_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : R) {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ g i - 1) :
    PowerSeries.rescale a (∏' i : ℕ, g i) = ∏' i : ℕ, PowerSeries.rescale a (g i) := by
  choose B hB using hg
  have hp1 := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun n ↦ Finset.range (B n)) fun n i hi ↦
      hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  have hp2 := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun i ↦ PowerSeries.rescale a (g i))
    (fun n ↦ Finset.range (B n)) fun n i hi ↦ by
      have hd := X_pow_dvd_rescale_of_dvd a (hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)))
      rwa [map_sub, map_one] at hd
  ext d
  rw [PowerSeries.coeff_rescale, hp1.tprod_eq, hp2.tprod_eq, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, ← PowerSeries.coeff_rescale, map_prod]

/-- Generating-series identity $F(-1, X) = \sum_{n \ge 0} (-1)^n Q_2(n) X^n$ in
$R\llbracket X \rrbracket$. -/
theorem b6SignedSeries_eq_rescale_q2Series (R : Type*) [CommRing R] :
    b6SignedSeries R = PowerSeries.rescale (-1 : R) (q2Series R) := by
  let topR : TopologicalSpace R := ⊥
  have discR : DiscreteTopology R := ⟨rfl⟩
  rw [b6SignedSeries_eq_tprod_odd_mul_six R, q2Series_eq_tprod_odd_mul_six R, map_mul,
    rescale_tprod_of_X_pow_dvd (-1 : R) (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩),
    rescale_tprod_of_X_pow_dvd (-1 : R) (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩)]
  congr 1
  · refine tprod_congr fun k ↦ ?_
    rw [map_add, map_one, map_pow, PowerSeries.rescale_X, map_neg, map_one, neg_one_mul,
      Odd.neg_pow ⟨k, rfl⟩, ← sub_eq_add_neg]
  · refine tprod_congr fun k ↦ ?_
    have h6 : 6 * k + 6 = 6 * (k + 1) := by omega
    rw [map_add, map_one, map_pow, PowerSeries.rescale_X, map_neg, map_one, neg_one_mul, h6,
      Even.neg_pow ⟨3 * (k + 1), by omega⟩]

/-- Analytic generating-function proof that $(-1)^n Q_2(n) = b_{6,e}(n) - b_{6,o}(n)$ for every
$n \in \mathbb{N}$. -/
theorem neg_one_pow_mul_q2_eq_b6e_sub_b6o_analytic (n : ℕ) :
    (-1 : ℤ) ^ n * (q2 n : ℤ) = (b6e n : ℤ) - (b6o n : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (b6SignedSeries_eq_rescale_q2Series ℤ)
  simpa [PowerSeries.coeff_rescale] using h.symm

/-! ### 2. Scaling and Division Operations on Partitions -/

private lemma multiset_sum_map_mul (k : ℕ) (s : Multiset ℕ) :
    (s.map (k * ·)).sum = k * s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih, mul_add]

/-- When every element of a multiset `s` is divisible by `k`, multiplying the sum of `s.map (· / k)`
by `k` recovers `s.sum`. -/
theorem mul_multiset_sum_map_div {k : ℕ} (s : Multiset ℕ) (hdvd : ∀ a ∈ s, k ∣ a) :
    k * (s.map (· / k)).sum = s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, mul_add,
      Nat.mul_div_cancel' (hdvd a (Multiset.mem_cons_self a s)),
      ih fun x hx ↦ hdvd x (Multiset.mem_cons_of_mem hx)]

/-- Scales every part of a partition `p : n.Partition` by a positive factor `k`, forming the
partition $k p$ of $k n$. -/
def scalePartition (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition) : (k * n).Partition where
  parts := p.parts.map (k * ·)
  parts_pos hi := by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hi
    exact Nat.mul_pos hk (p.parts_pos ha)
  parts_sum := by rw [multiset_sum_map_mul, p.parts_sum]

/-- Multiset of parts of `scalePartition k hk p`. -/
@[simp] theorem scalePartition_parts (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition) :
    (scalePartition k hk p).parts = p.parts.map (k * ·) := by rfl

/-- Scaling parts by `k > 0` preserves the number of parts. -/
theorem card_scalePartition_parts (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition) :
    (scalePartition k hk p).parts.card = p.parts.card := by simp

/-- Membership characterization for parts of `scalePartition k hk p`. -/
theorem mem_scalePartition_parts {k : ℕ} (hk : 0 < k) {n : ℕ} {p : n.Partition} {m : ℕ} :
    m ∈ (scalePartition k hk p).parts ↔ ∃ a ∈ p.parts, k * a = m := by
  rw [scalePartition_parts, Multiset.mem_map]

/-- Every part of `scalePartition k hk p` is divisible by `k`. -/
theorem dvd_of_mem_scalePartition_parts {k : ℕ} (hk : 0 < k) {n : ℕ} {p : n.Partition} {m : ℕ}
    (hm : m ∈ (scalePartition k hk p).parts) : k ∣ m := by
  obtain ⟨a, _, rfl⟩ := (mem_scalePartition_parts hk).mp hm
  exact dvd_mul_right k a

/-- Multiplicity of `k * a` in `scalePartition k hk p` equals the multiplicity of `a` in `p`. -/
theorem count_scalePartition_parts_mul (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition)
    (a : ℕ) : (scalePartition k hk p).parts.count (k * a) = p.parts.count a :=
  Multiset.count_map_eq_count' (k * ·) p.parts (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hk h) a

/-- Numbers not divisible by `k` have multiplicity `0` in `scalePartition k hk p`. -/
theorem count_scalePartition_parts_of_not_dvd {k : ℕ} (hk : 0 < k) {n : ℕ} (p : n.Partition)
    {m : ℕ} (hnd : ¬ k ∣ m) : (scalePartition k hk p).parts.count m = 0 :=
  Multiset.count_eq_zero.mpr fun hm ↦ hnd (dvd_of_mem_scalePartition_parts hk hm)

/-- Scaling by `k > 0` preserves distinctness of parts. -/
theorem nodup_scalePartition_parts (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition) :
    (scalePartition k hk p).parts.Nodup ↔ p.parts.Nodup :=
  Multiset.nodup_map_iff_of_injective fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hk h

/-- Divides every part of a partition `p : n.Partition` whose parts are all multiples of `k > 0` by
`k`, forming the partition $p_{/k}$ of $n / k$. -/
def divPartition (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition) (hdvd : ∀ a ∈ p.parts, k ∣ a) :
    (n / k).Partition where
  parts := p.parts.map (· / k)
  parts_pos hi := by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hi
    exact Nat.div_pos (Nat.le_of_dvd (p.parts_pos ha) (hdvd a ha)) hk
  parts_sum := by
    have hmul : k * (p.parts.map (· / k)).sum = n :=
      (mul_multiset_sum_map_div p.parts hdvd).trans p.parts_sum
    calc
      (p.parts.map (· / k)).sum = k * (p.parts.map (· / k)).sum / k :=
        (Nat.mul_div_right _ hk).symm
      _ = n / k := congrArg (· / k) hmul

/-- Multiset of parts of `divPartition k hk p hdvd`. -/
@[simp] theorem divPartition_parts (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition)
    (hdvd : ∀ a ∈ p.parts, k ∣ a) :
    (divPartition k hk p hdvd).parts = p.parts.map (· / k) := by rfl

/-- Dividing parts by `k > 0` preserves the number of parts. -/
theorem card_divPartition_parts (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition)
    (hdvd : ∀ a ∈ p.parts, k ∣ a) :
    (divPartition k hk p hdvd).parts.card = p.parts.card := by simp

/-- Multiplicity of `b` in `divPartition k hk p hdvd` equals the multiplicity of `k * b` in `p`. -/
theorem count_divPartition_parts (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition)
    (hdvd : ∀ a ∈ p.parts, k ∣ a) (b : ℕ) :
    (divPartition k hk p hdvd).parts.count b = p.parts.count (k * b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero, Nat.Partition.count_parts_zero, Nat.Partition.count_parts_zero]
  · rw [divPartition_parts, Multiset.count_map, Multiset.count_eq_card_filter_eq]
    congr 1; refine Multiset.filter_congr fun x hx ↦ ?_
    obtain ⟨q, rfl⟩ := hdvd x hx
    rw [Nat.mul_div_right q hk, mul_right_inj' hk.ne']

/-- Membership characterization for parts of `divPartition k hk p hdvd`. -/
theorem mem_divPartition_parts {k : ℕ} (hk : 0 < k) {n : ℕ} {p : n.Partition}
    (hdvd : ∀ a ∈ p.parts, k ∣ a) {b : ℕ} :
    b ∈ (divPartition k hk p hdvd).parts ↔ 0 < b ∧ k * b ∈ p.parts := by
  rw [← Multiset.count_pos, count_divPartition_parts, Multiset.count_pos]
  refine ⟨fun h ↦ ⟨Nat.pos_of_ne_zero fun hb0 ↦ ?_, h⟩, And.right⟩
  rw [hb0, mul_zero] at h
  exact (p.parts_pos h).ne' rfl

/-- Dividing divisible parts by `k > 0` preserves distinctness of parts. -/
theorem nodup_divPartition_parts (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition)
    (hdvd : ∀ a ∈ p.parts, k ∣ a) :
    (divPartition k hk p hdvd).parts.Nodup ↔ p.parts.Nodup := by
  simp only [Multiset.nodup_iff_count_le_one]
  refine ⟨fun h a ↦ ?_, fun h b ↦ (count_divPartition_parts k hk p hdvd b).trans_le (h (k * b))⟩
  by_cases ha : a ∈ p.parts
  · obtain ⟨b, rfl⟩ := hdvd a ha
    exact (count_divPartition_parts k hk p hdvd b).symm.trans_le (h b)
  · simp [Multiset.count_eq_zero.mpr ha]

/-- Dividing `scalePartition k hk p` by `k` recovers the multiset of parts of `p`. -/
theorem divPartition_scalePartition_parts (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition) :
    (divPartition k hk (scalePartition k hk p)
      (fun _ ha ↦ dvd_of_mem_scalePartition_parts hk ha)).parts = p.parts := by
  ext b; rw [count_divPartition_parts, count_scalePartition_parts_mul]

/-- Scaling `divPartition k hk p hdvd` by `k` recovers the multiset of parts of `p`. -/
theorem scalePartition_divPartition_parts (k : ℕ) (hk : 0 < k) {n : ℕ} (p : n.Partition)
    (hdvd : ∀ a ∈ p.parts, k ∣ a) :
    (scalePartition k hk (divPartition k hk p hdvd)).parts = p.parts := by
  ext m
  by_cases hm : k ∣ m
  · obtain ⟨b, rfl⟩ := hm
    rw [count_scalePartition_parts_mul, count_divPartition_parts]
  · rw [count_scalePartition_parts_of_not_dvd hk _ hm,
      Multiset.count_eq_zero.mpr fun hmem ↦ hm (hdvd m hmem)]

/-! ### 3. Glaisher's Explicit Binary Bijection $\varphi_{\mathrm{Gl}}$ -/

private def twoVal (m : ℕ) : ℕ :=
  if h : 0 < m ∧ 2 ∣ m then twoVal (m / 2) + 1 else 0
termination_by m
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private def oddPart (m : ℕ) : ℕ :=
  if h : 0 < m ∧ 2 ∣ m then oddPart (m / 2) else m
termination_by m
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private lemma twoPow_mul_oddPart (m : ℕ) : 2 ^ twoVal m * oddPart m = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [twoVal, oddPart]; split_ifs with h
    · rw [pow_succ', mul_assoc, ih (m / 2) (Nat.div_lt_self h.1 (by decide))]
      exact Nat.mul_div_cancel' h.2
    · simp

private lemma odd_oddPart_of_pos {m : ℕ} (hm : 0 < m) : Odd (oddPart m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [oddPart]; split_ifs with h
    · have hle : 2 ≤ m := Nat.le_of_dvd hm h.2
      exact ih (m / 2) (Nat.div_lt_self hm (by decide)) (by omega)
    · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; exact fun hd ↦ h ⟨hm, hd⟩

private lemma odd_pos {u : ℕ} (hu : Odd u) : 0 < u := by obtain ⟨_, rfl⟩ := hu; omega

private lemma twoVal_and_oddPart_two_pow_mul {u : ℕ} (hu : Odd u) (e : ℕ) :
    twoVal (2 ^ e * u) = e ∧ oddPart (2 ^ e * u) = u := by
  have hu0 : 0 < u := odd_pos hu
  have hu2 : ¬ 2 ∣ u := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  induction e with
  | zero =>
    simp only [pow_zero, one_mul]; rw [twoVal, oddPart]
    split_ifs with h <;> [exact absurd h.2 hu2; exact ⟨rfl, rfl⟩]
  | succ e ih =>
    rw [pow_succ', mul_assoc, twoVal, oddPart]
    have hpos : 0 < 2 * (2 ^ e * u) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) hu0)
    split_ifs with h
    · rw [Nat.mul_div_right _ (by decide), ih.1, ih.2]; exact ⟨rfl, rfl⟩
    · exact absurd ⟨hpos, dvd_mul_right 2 _⟩ h

/-- Every positive integer $m$ factors uniquely as $m = 2^e u$ with $e \in \mathbb{N}$ and $u$ odd.
-/
theorem existsUnique_two_pow_mul_of_pos {m : ℕ} (hm : 0 < m) :
    ∃! eu : ℕ × ℕ, Odd eu.2 ∧ m = 2 ^ eu.1 * eu.2 := by
  refine ⟨(twoVal m, oddPart m), ⟨odd_oddPart_of_pos hm, (twoPow_mul_oddPart m).symm⟩, ?_⟩
  rintro ⟨e, u⟩ ⟨hu, rfl⟩
  obtain ⟨h1, h2⟩ := twoVal_and_oddPart_two_pow_mul hu e
  ext <;> dsimp <;> [exact h1.symm; exact h2.symm]

private def binaryDigits (m : ℕ) : Multiset ℕ :=
  if h : m = 0 then 0
  else Multiset.replicate (m % 2) 1 + (binaryDigits (m / 2)).map (2 * ·)
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private lemma mem_binaryDigits_exists_pow {m x : ℕ} (hx : x ∈ binaryDigits m) :
    ∃ e : ℕ, x = 2 ^ e := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    rw [binaryDigits] at hx; split_ifs at hx with hm
    · simp at hx
    · rcases Multiset.mem_add.mp hx with hx | hx
      · exact ⟨0, (Multiset.mem_replicate.mp hx).2⟩
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨e, rfl⟩ := ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)) hy
        exact ⟨e + 1, by rw [pow_succ']⟩

private lemma sum_binaryDigits (m : ℕ) : (binaryDigits m).sum = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [binaryDigits]; split_ifs with hm
    · subst hm; simp
    · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        multiset_sum_map_mul, ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide))]
      omega

private lemma count_binaryDigits_pow (m e : ℕ) :
    (binaryDigits m).count (2 ^ e) = (m / 2 ^ e) % 2 := by
  induction m using Nat.strong_induction_on generalizing e with
  | ind m ih =>
    rw [binaryDigits]; split_ifs with hm
    · subst hm; simp
    · rw [Multiset.count_add]
      cases e with
      | zero =>
        simp only [pow_zero, Nat.div_one, Multiset.count_replicate_self]
        have h0 : ((binaryDigits (m / 2)).map (2 * ·)).count 1 = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ by
            obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hmem; omega
        omega
      | succ e =>
        rw [pow_succ']
        have hrep : (Multiset.replicate (m % 2) 1).count (2 * 2 ^ e) = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ by
            have hpow : 0 < 2 ^ e := Nat.pow_pos (by decide)
            have heq := (Multiset.mem_replicate.mp hmem).2; omega
        have hmap : ((binaryDigits (m / 2)).map (2 * ·)).count (2 * 2 ^ e) =
            (binaryDigits (m / 2)).count (2 ^ e) :=
          Multiset.count_map_eq_count' (2 * ·) _ (fun _ _ h ↦ by dsimp at h; omega) (2 ^ e)
        rw [hrep, zero_add, hmap,
          ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)) e,
          Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ e), mul_comm (2 ^ e) 2]

private lemma div_two_pow_mod_two_eq_ite_testBit (m e : ℕ) :
    (m / 2 ^ e) % 2 = if m.testBit e then 1 else 0 := by
  induction e generalizing m with
  | zero =>
    rw [pow_zero, Nat.div_one, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
  | succ e ih => rw [pow_succ', ← Nat.div_div_eq_div_mul, ih (m / 2), Nat.testBit_succ]

private lemma sum_binary_digits_eq_self :
    ∀ {K m : ℕ}, m < 2 ^ K → ∑ e ∈ Finset.range K, ((m / 2 ^ e) % 2) * 2 ^ e = m
  | 0, m, hm => by
    rw [pow_zero] at hm
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | K + 1, m, hm => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one, pow_succ']
    have hpull :
        ∑ k ∈ Finset.range K, (m / (2 * 2 ^ k) % 2) * (2 * 2 ^ k) =
          2 * ∑ k ∈ Finset.range K, ((m / 2 / 2 ^ k) % 2) * 2 ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ k), mul_comm (2 ^ k) 2, mul_left_comm]
    have hlt : m / 2 < 2 ^ K := by rw [pow_succ'] at hm; omega
    rw [hpull, sum_binary_digits_eq_self hlt]; omega

private lemma binary_digit_of_sum_lt_two :
    ∀ {K : ℕ} {d : ℕ → ℕ}, (∀ k < K, d k < 2) → ∀ {e : ℕ}, e < K →
      ((∑ k ∈ Finset.range K, d k * 2 ^ k) / 2 ^ e) % 2 = d e
  | 0, _, _, _, he => absurd he (Nat.not_lt_zero _)
  | K + 1, d, hd, e, he => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ']
    have hpull :
        ∑ k ∈ Finset.range K, d (k + 1) * (2 * 2 ^ k) =
          2 * ∑ k ∈ Finset.range K, d (k + 1) * 2 ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm (d (k + 1)) 2 (2 ^ k)
    rw [hpull]
    set S := ∑ k ∈ Finset.range K, d (k + 1) * 2 ^ k
    have hd0 : d 0 < 2 := hd 0 (Nat.zero_lt_succ K)
    cases e with
    | zero => simp only [pow_zero, Nat.div_one]; omega
    | succ e =>
      have hdivS : (2 * S + d 0) / 2 = S := by omega
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdivS]
      exact binary_digit_of_sum_lt_two (d := fun k ↦ d (k + 1))
        (fun k hk ↦ hd (k + 1) (Nat.succ_lt_succ hk)) (Nat.lt_of_succ_lt_succ he)

/-- Membership in `Nat.Partition.odds n` means every part is odd. -/
theorem mem_odds_iff {n : ℕ} {p : n.Partition} :
    p ∈ Nat.Partition.odds n ↔ ∀ u ∈ p.parts, Odd u := by
  change p ∈ Finset.univ.filter (fun x : n.Partition ↦ ∀ i ∈ x.parts, ¬ Even i) ↔ _
  simp [Nat.not_even_iff_odd]

/-- Membership in `Nat.Partition.distincts n` means the multiset of parts has no duplicates. -/
theorem mem_distincts_iff {n : ℕ} {p : n.Partition} :
    p ∈ Nat.Partition.distincts n ↔ p.parts.Nodup := by
  change p ∈ Finset.univ.filter (fun c : n.Partition ↦ c.parts.Nodup) ↔ _
  simp

private def glaisherBinForwardMultiset (s : Multiset ℕ) : Multiset ℕ :=
  s.toFinset.val.bind fun u ↦ (binaryDigits (s.count u)).map (· * u)

private lemma multiset_sum_map_mul_right (k : ℕ) (s : Multiset ℕ) :
    (s.map (· * k)).sum = s.sum * k := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih, add_mul]

private lemma sum_glaisherBinForwardMultiset (s : Multiset ℕ) :
    (glaisherBinForwardMultiset s).sum = s.sum := by
  dsimp [glaisherBinForwardMultiset]; rw [Multiset.sum_bind]
  change (∑ u ∈ s.toFinset, ((binaryDigits (s.count u)).map (· * u)).sum) = s.sum
  rw [Finset.sum_multiset_count s]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [multiset_sum_map_mul_right, sum_binaryDigits, smul_eq_mul]

private lemma pos_of_mem_glaisherBinForwardMultiset {s : Multiset ℕ}
    (hs : ∀ u ∈ s, 0 < u) {a : ℕ} (ha : a ∈ glaisherBinForwardMultiset s) : 0 < a := by
  dsimp [glaisherBinForwardMultiset] at ha
  obtain ⟨u, hu, hau⟩ := Multiset.mem_bind.mp ha
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hau
  obtain ⟨e, rfl⟩ := mem_binaryDigits_exists_pow hx
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (hs u (Multiset.mem_dedup.mp hu))

private lemma count_glaisherBinForwardMultiset_two_pow_mul {s : Multiset ℕ}
    (hs : ∀ x ∈ s, Odd x) {u : ℕ} (hu : Odd u) (e : ℕ) :
    (glaisherBinForwardMultiset s).count (2 ^ e * u) = (s.count u / 2 ^ e) % 2 := by
  have hu0 : 0 < u := odd_pos hu
  dsimp [glaisherBinForwardMultiset]; rw [Multiset.count_bind]
  change (∑ x ∈ s.toFinset, ((binaryDigits (s.count x)).map (· * x)).count (2 ^ e * u)) =
    (s.count u / 2 ^ e) % 2
  have hother : ∀ x ∈ s.toFinset, x ≠ u →
      ((binaryDigits (s.count x)).map (· * x)).count (2 ^ e * u) = 0 := by
    intro x hx hne; rw [Multiset.mem_toFinset] at hx
    refine Multiset.count_eq_zero.mpr fun hmem ↦ hne ?_
    obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hmem
    obtain ⟨e', rfl⟩ := mem_binaryDigits_exists_pow hy
    have hodd := congrArg oddPart hyx
    rwa [(twoVal_and_oddPart_two_pow_mul (hs x hx) e').2,
      (twoVal_and_oddPart_two_pow_mul hu e).2] at hodd
  by_cases hus : u ∈ s.toFinset
  · rw [Finset.sum_eq_single u hother (fun hnot ↦ absurd hus hnot),
      Multiset.count_map_eq_count' (· * u) _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hu0 h) (2 ^ e),
      count_binaryDigits_pow]
  · rw [Finset.sum_eq_zero fun x hx ↦ hother x hx (fun heq ↦ hus (heq ▸ hx)),
      Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hus)]; simp

private lemma nodup_glaisherBinForwardMultiset {s : Multiset ℕ} (hs : ∀ x ∈ s, Odd x) :
    (glaisherBinForwardMultiset s).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]; intro a
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Multiset.count_eq_zero.mpr fun h0 ↦
      (pos_of_mem_glaisherBinForwardMultiset (fun x hx ↦ odd_pos (hs x hx)) h0).ne' rfl]; decide
  · rw [← twoPow_mul_oddPart a,
      count_glaisherBinForwardMultiset_two_pow_mul hs (odd_oddPart_of_pos ha) (twoVal a)]; omega

private def glaisherBinInverseMultiset (t : Multiset ℕ) : Multiset ℕ :=
  t.bind fun a ↦ Multiset.replicate (2 ^ twoVal a) (oddPart a)

private lemma sum_glaisherBinInverseMultiset (t : Multiset ℕ) :
    (glaisherBinInverseMultiset t).sum = t.sum := by
  dsimp [glaisherBinInverseMultiset]
  induction t using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.cons_bind, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      twoPow_mul_oddPart, ih, Multiset.sum_cons]

private lemma odd_of_mem_glaisherBinInverseMultiset {t : Multiset ℕ}
    (ht : ∀ a ∈ t, 0 < a) {u : ℕ} (hu : u ∈ glaisherBinInverseMultiset t) : Odd u := by
  dsimp [glaisherBinInverseMultiset] at hu
  obtain ⟨a, ha, hua⟩ := Multiset.mem_bind.mp hu
  rw [(Multiset.mem_replicate.mp hua).2]; exact odd_oddPart_of_pos (ht a ha)

private lemma lt_two_pow_mul_of_le {n K e u : ℕ} (hnK : n < 2 ^ K) (hKe : K ≤ e) (hu0 : 0 < u) :
    n < 2 ^ e * u :=
  lt_of_lt_of_le hnK ((Nat.pow_le_pow_right (by decide) hKe).trans (Nat.le_mul_of_pos_right _ hu0))

private lemma count_glaisherBinInverseMultiset_of_odd {n : ℕ} {t : Multiset ℕ}
    (ht_le : ∀ a ∈ t, a ≤ n) {u : ℕ} (hu : Odd u) :
    (glaisherBinInverseMultiset t).count u =
      ∑ e ∈ Finset.range (n + 1), t.count (2 ^ e * u) * 2 ^ e := by
  have hu0 : 0 < u := odd_pos hu
  dsimp [glaisherBinInverseMultiset]
  induction t using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    have han : a ≤ n := ht_le a (Multiset.mem_cons_self a t)
    rw [Multiset.cons_bind, Multiset.count_add, ih fun x hx ↦ ht_le x (Multiset.mem_cons_of_mem hx)]
    have hsplit :
        ∑ e ∈ Finset.range (n + 1), (a ::ₘ t).count (2 ^ e * u) * 2 ^ e =
          (∑ e ∈ Finset.range (n + 1), (if 2 ^ e * u = a then 2 ^ e else 0)) +
            ∑ e ∈ Finset.range (n + 1), t.count (2 ^ e * u) * 2 ^ e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Multiset.count_cons]; split_ifs <;> [ring; simp]
    rw [hsplit]; congr 1
    by_cases hua : u = oddPart a
    · rw [Multiset.count_replicate]; simp only [hua.symm, ↓reduceIte]
      have hafac : a = 2 ^ twoVal a * u := by rw [hua, twoPow_mul_oddPart]
      have hval_lt : twoVal a < n + 1 := by
        by_contra hge
        have hgt := lt_two_pow_mul_of_le (n := n) (K := n + 1)
          ((Nat.lt_succ_self n).trans_le (Nat.lt_pow_self (by decide)).le)
          (Nat.not_lt.mp hge) hu0
        omega
      rw [Finset.sum_eq_single (twoVal a)]
      · simp [hafac.symm]
      · intro e _ hne; split_ifs with heq
        · exfalso; apply hne
          have hv := congrArg twoVal heq
          rwa [(twoVal_and_oddPart_two_pow_mul hu e).1] at hv
        · rfl
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hval_lt) hnot
    · rw [Multiset.count_replicate]; simp only [Ne.symm hua, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      split_ifs with heq
      · exfalso; apply hua
        have hcpl := congrArg oddPart heq
        rwa [(twoVal_and_oddPart_two_pow_mul hu e).2] at hcpl
      · rfl

private def glaisherBinForwardPartition {n : ℕ}
    (p : {p : n.Partition // p ∈ Nat.Partition.odds n}) :
    {q : n.Partition // q ∈ Nat.Partition.distincts n} :=
  ⟨⟨glaisherBinForwardMultiset p.1.parts,
    fun ha ↦ pos_of_mem_glaisherBinForwardMultiset (fun _ hu ↦ p.1.parts_pos hu) ha,
    (sum_glaisherBinForwardMultiset p.1.parts).trans p.1.parts_sum⟩,
    mem_distincts_iff.mpr (nodup_glaisherBinForwardMultiset (mem_odds_iff.mp p.2))⟩

private def glaisherBinInversePartition {n : ℕ}
    (q : {q : n.Partition // q ∈ Nat.Partition.distincts n}) :
    {p : n.Partition // p ∈ Nat.Partition.odds n} := by
  have hodd : ∀ u ∈ glaisherBinInverseMultiset q.1.parts, Odd u :=
    fun _ hu ↦ odd_of_mem_glaisherBinInverseMultiset (fun _ ha ↦ q.1.parts_pos ha) hu
  exact ⟨⟨glaisherBinInverseMultiset q.1.parts, fun hu ↦ odd_pos (hodd _ hu),
    (sum_glaisherBinInverseMultiset q.1.parts).trans q.1.parts_sum⟩, mem_odds_iff.mpr hodd⟩

/-- Glaisher's explicit binary bijection $\varphi_{\mathrm{Gl}}$ mapping partitions of $n$ into odd
parts onto partitions of $n$ into distinct parts via binary expansion of part multiplicities. -/
def glaisherBinaryEquiv (n : ℕ) :
    {p : n.Partition // p ∈ Nat.Partition.odds n} ≃
      {p : n.Partition // p ∈ Nat.Partition.distincts n} where
  toFun := glaisherBinForwardPartition
  invFun := glaisherBinInversePartition
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext; ext u
    have hp := mem_odds_iff.mp p.2
    let q := glaisherBinForwardPartition p
    change (glaisherBinInverseMultiset q.1.parts).count u = p.1.parts.count u
    by_cases hu : Odd u
    · have hsum_congr :
          ∑ e ∈ Finset.range (n + 1), q.1.parts.count (2 ^ e * u) * 2 ^ e =
            ∑ e ∈ Finset.range (n + 1), ((p.1.parts.count u / 2 ^ e) % 2) * 2 ^ e :=
        Finset.sum_congr rfl fun e _ ↦ by
          change (glaisherBinForwardMultiset p.1.parts).count (2 ^ e * u) * 2 ^ e = _
          rw [count_glaisherBinForwardMultiset_two_pow_mul hp hu e]
      rw [count_glaisherBinInverseMultiset_of_odd (fun _ ha ↦ q.1.le_of_mem_parts ha) hu,
        hsum_congr,
        sum_binary_digits_eq_self
          (lt_of_le_of_lt ((Multiset.count_le_card u p.1.parts).trans p.1.card_parts_le)
            ((Nat.lt_succ_self n).trans (Nat.lt_pow_self (by decide))))]
    · rw [Multiset.count_eq_zero.mpr fun hmem ↦
          hu (odd_of_mem_glaisherBinInverseMultiset (fun _ ha ↦ q.1.parts_pos ha) hmem),
        Multiset.count_eq_zero.mpr fun hmem ↦ hu (hp u hmem)]
  right_inv q := by
    apply Subtype.ext; apply Nat.Partition.ext; ext a
    have hq_nodup := mem_distincts_iff.mp q.2
    let p := glaisherBinInversePartition q
    have hp := mem_odds_iff.mp p.2
    change (glaisherBinForwardMultiset p.1.parts).count a = q.1.parts.count a
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [Multiset.count_eq_zero.mpr fun hmem ↦
          (pos_of_mem_glaisherBinForwardMultiset (fun _ hx ↦ p.1.parts_pos hx) hmem).ne' rfl,
        Nat.Partition.count_parts_zero]
    · have hu : Odd (oddPart a) := odd_oddPart_of_pos ha0
      have hafac : a = 2 ^ twoVal a * oddPart a := (twoPow_mul_oddPart a).symm
      by_cases hen : twoVal a < n + 1
      · have hp_cnt : p.1.parts.count (oddPart a) =
            ∑ k ∈ Finset.range (n + 1), q.1.parts.count (2 ^ k * oddPart a) * 2 ^ k :=
          count_glaisherBinInverseMultiset_of_odd (fun _ hx ↦ q.1.le_of_mem_parts hx) hu
        rw [hafac, count_glaisherBinForwardMultiset_two_pow_mul hp hu (twoVal a), hp_cnt]
        exact binary_digit_of_sum_lt_two
          (fun k _ ↦ Nat.lt_succ_of_le (Multiset.nodup_iff_count_le_one.mp hq_nodup _)) hen
      · have hgt : n < a := hafac ▸ lt_two_pow_mul_of_le (n := n) (K := n + 1)
          ((Nat.lt_succ_self n).trans_le (Nat.lt_pow_self (by decide)).le)
          (Nat.not_lt.mp hen) (odd_pos hu)
        rw [Multiset.count_eq_zero.mpr (fun (hmem : a ∈ glaisherBinForwardMultiset p.1.parts) ↦
            not_lt_of_ge ((glaisherBinForwardPartition p).1.le_of_mem_parts hmem) hgt),
          Multiset.count_eq_zero.mpr fun hmem ↦ not_lt_of_ge (q.1.le_of_mem_parts hmem) hgt]

/-- On $n = 0$, `glaisherBinaryEquiv 0` sends the empty partition to the empty partition. -/
@[simp] theorem glaisherBinaryEquiv_zero
    (p : {p : (0 : ℕ).Partition // p ∈ Nat.Partition.odds 0}) :
    (glaisherBinaryEquiv 0 p).1 = default := Subsingleton.elim _ _

/-- `glaisherBinaryEquiv` depends only on the underlying multiset of parts, even across
propositionally equal target sums. -/
theorem glaisherBinaryEquiv_parts_congr {n₁ n₂ : ℕ}
    (p₁ : {p : n₁.Partition // p ∈ Nat.Partition.odds n₁})
    (p₂ : {p : n₂.Partition // p ∈ Nat.Partition.odds n₂})
    (h : p₁.1.parts = p₂.1.parts) :
    (glaisherBinaryEquiv n₁ p₁).1.parts = (glaisherBinaryEquiv n₂ p₂).1.parts := by
  change glaisherBinForwardMultiset p₁.1.parts = glaisherBinForwardMultiset p₂.1.parts
  rw [h]

/-- `(glaisherBinaryEquiv n).symm` depends only on the underlying multiset of parts, even across
propositionally equal target sums. -/
theorem glaisherBinaryEquiv_symm_parts_congr {n₁ n₂ : ℕ}
    (q₁ : {p : n₁.Partition // p ∈ Nat.Partition.distincts n₁})
    (q₂ : {p : n₂.Partition // p ∈ Nat.Partition.distincts n₂})
    (h : q₁.1.parts = q₂.1.parts) :
    ((glaisherBinaryEquiv n₁).symm q₁).1.parts = ((glaisherBinaryEquiv n₂).symm q₂).1.parts := by
  change glaisherBinInverseMultiset q₁.1.parts = glaisherBinInverseMultiset q₂.1.parts
  rw [h]

/-- Forward multiplicity formula for `glaisherBinaryEquiv`: for odd `u`, `2 ^ e * u` occurs in
`glaisherBinaryEquiv n p` with multiplicity `1` if `Nat.testBit (p.1.parts.count u) e` is `true`,
and `0` otherwise. -/
@[simp] theorem count_glaisherBinaryEquiv_two_pow_mul {n : ℕ}
    (p : {p : n.Partition // p ∈ Nat.Partition.odds n}) {u : ℕ} (hu : Odd u) (e : ℕ) :
    (glaisherBinaryEquiv n p).1.parts.count (2 ^ e * u) =
      if (p.1.parts.count u).testBit e then 1 else 0 :=
  (count_glaisherBinForwardMultiset_two_pow_mul (mem_odds_iff.mp p.2) hu e).trans
    (div_two_pow_mod_two_eq_ite_testBit _ _)

/-- Binary-bit membership characterization of `glaisherBinaryEquiv`: for odd `u`, `2 ^ e * u`
belongs to `(glaisherBinaryEquiv n p).1.parts` iff `Nat.testBit (p.1.parts.count u) e = true`. -/
theorem mem_glaisherBinaryEquiv_two_pow_mul_iff {n : ℕ}
    (p : {p : n.Partition // p ∈ Nat.Partition.odds n}) {u : ℕ} (hu : Odd u) (e : ℕ) :
    2 ^ e * u ∈ (glaisherBinaryEquiv n p).1.parts ↔ (p.1.parts.count u).testBit e = true := by
  rw [← Multiset.count_pos, count_glaisherBinaryEquiv_two_pow_mul p hu e]
  cases (p.1.parts.count u).testBit e <;> simp

/-- Inverse multiplicity formula for `(glaisherBinaryEquiv n).symm` at odd parts. -/
@[simp] theorem count_glaisherBinaryEquiv_symm_of_odd {n : ℕ}
    (q : {p : n.Partition // p ∈ Nat.Partition.distincts n}) {u : ℕ} (hu : Odd u) :
    ((glaisherBinaryEquiv n).symm q).1.parts.count u =
      ∑ e ∈ Finset.range (n + 1), if 2 ^ e * u ∈ q.1.parts then 2 ^ e else 0 := by
  have hq_nodup := mem_distincts_iff.mp q.2
  have hparts : ((glaisherBinaryEquiv n).symm q).1.parts = glaisherBinInverseMultiset q.1.parts :=
    rfl
  rw [hparts, count_glaisherBinInverseMultiset_of_odd (fun _ ha ↦ q.1.le_of_mem_parts ha) hu]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hmem : 2 ^ e * u ∈ q.1.parts
  · have hc1 : q.1.parts.count (2 ^ e * u) = 1 :=
      le_antisymm (Multiset.nodup_iff_count_le_one.mp hq_nodup _)
        (Multiset.one_le_count_iff_mem.mpr hmem)
    simp [hmem, hc1]
  · simp [hmem]

/-- Even integers have multiplicity `0` in `(glaisherBinaryEquiv n).symm q`. -/
theorem count_glaisherBinaryEquiv_symm_of_even {n : ℕ}
    (q : {p : n.Partition // p ∈ Nat.Partition.distincts n}) {m : ℕ} (hm : Even m) :
    ((glaisherBinaryEquiv n).symm q).1.parts.count m = 0 := by
  have hodd := mem_odds_iff.mp ((glaisherBinaryEquiv n).symm q).2
  exact Multiset.count_eq_zero.mpr fun hmem ↦ (Nat.not_even_iff_odd.mpr (hodd m hmem)) hm

/-- Parity characterization of Glaisher's binary bijection: an odd-parts partition `p` has every
part occurring with even multiplicity if and only if every part of `glaisherBinaryEquiv n ⟨p, hp⟩`
is even. -/
theorem forall_even_count_iff_forall_even_glaisherBinaryEquiv {n : ℕ} {p : n.Partition}
    (hp : p ∈ Nat.Partition.odds n) :
    (∀ u ∈ p.parts, Even (p.parts.count u)) ↔
      ∀ a ∈ (glaisherBinaryEquiv n ⟨p, hp⟩).1.parts, Even a := by
  have hp_odd := mem_odds_iff.mp hp
  constructor
  · intro hev a ha
    have ha0 : 0 < a := (glaisherBinaryEquiv n ⟨p, hp⟩).1.parts_pos ha
    have hu : Odd (oddPart a) := odd_oddPart_of_pos ha0
    have hafac : a = 2 ^ twoVal a * oddPart a := (twoPow_mul_oddPart a).symm
    rw [hafac] at ha ⊢
    rcases Nat.eq_zero_or_pos (twoVal a) with he0 | he0
    · exfalso
      rw [he0, mem_glaisherBinaryEquiv_two_pow_mul_iff ⟨p, hp⟩ hu 0, Nat.testBit_zero,
        decide_eq_true_eq] at ha
      dsimp only at ha
      by_cases hup : oddPart a ∈ p.parts
      · obtain ⟨k, hk⟩ := hev _ hup; omega
      · rw [Multiset.count_eq_zero.mpr hup] at ha; omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero he0.ne'
      rw [hk, pow_succ', mul_assoc]; exact even_two_mul _
  · intro hev u hup
    have hu : Odd u := hp_odd u hup
    by_contra hnot
    have hbit : (p.parts.count u).testBit 0 = true :=
      Nat.testBit_zero _ ▸ decide_eq_true (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hnot))
    have hmem := (mem_glaisherBinaryEquiv_two_pow_mul_iff ⟨p, hp⟩ hu 0).mpr hbit
    rw [pow_zero, one_mul] at hmem
    exact (Nat.not_even_iff_odd.mpr hu) (hev u hmem)

end Papers.arxiv_2302_01253
