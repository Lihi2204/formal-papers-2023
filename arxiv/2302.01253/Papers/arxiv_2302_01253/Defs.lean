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

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Partition.TruncatedRegularConjectures
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Rat.Defs

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Definitions, Generating Series, and Partition Statistics for $6$-Regular Partitions

This module develops, in Lean with standard axioms, the partition families, integer-extended
counting sequences, formal power-series generating functions, and concrete combinatorial examples
for Cristina Ballantine and Mircea Merca, "$6$-regular partitions: new combinatorial properties,
congruences, and linear inequalities" (`arXiv:2302.01253v1`).

## Main declarations

- **Ordinary partition counts and extensions**: `partitionCount`, `pInt`, `pDivThree`,
  `coeff_partitionSeries_eq`, `pDivThree_rat_eq_iff`.
- **$\ell$-regular partitions and generating series**: `regularPartitions`, `bRegular`, `b6`, `b3`,
  `b6Int`, `b6_eq_card_countRestricted`, `bRegularSeries`, `bRegularSeries_mul_pentagonalSeries`,
  `bRegularSeries_eq_expand_mul_partitionSeries`, `bRegularSeries_mul_tprod_one_sub_X_pow`.
- **Parity splittings of $6$-regular partitions**: `b6ePartitions`, `b6oPartitions`, `b6e`, `b6o`,
  `b6_eq_b6e_add_b6o`, `b6eePartitions`, `b6eoPartitions`, `b6ee`, `b6eo`, `b6_eq_b6ee_add_b6eo`,
  `card_filter_odd_parts_mod_two`, `b6ee_eq_ite`, `b6eo_eq_ite`.
- **Distinct partitions avoiding $\pm 2 \pmod{6}$**: `IsQ2Part`, `isQ2Part_iff_odd_or_six_dvd`,
  `q2Partitions`, `q2`, `q2Int`, `q2Series`, `q2_fourteen`, `q2Series_eq_tprod`,
  `q2Series_eq_tprod_odd_mul_six`.
- **Mod-$48$ restricted partitions**: `IsAllowedC`, `IsAllowedD`, `cPartitions`, `cCount`,
  `cSeries`, `dPartitions`, `dCount`, `dInt`, `dSeries`.
- **Auxiliary statistics and sequences**: `alphaPrime`, `mkPartitions`, `mCount`, `mInt`,
  `mCount_three_eighteen`, `pTildePartitions`, `pTildeCount`, `pTildeInt`,
  `pTildeCount_two_seventeen`, `rho`, `IsGeneralizedOctagonal`, `isGeneralizedOctagonal_iff_nat`,
  `alphaSeq`, `betaSeq`, `gammaSeq`, `mexEven`, `pmEven`, `pmEvenGt`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 129–132, 453: `partitionCount`, `partitionCount_pos`, `coeff_partitionSeries_eq`, `pInt`,
  `pInt_of_nonneg`, `pDivThree`, `pDivThree_of_dvd`, `pDivThree_of_not_dvd`,
  `pDivThree_eq_partitionCount_of_rat`, `pDivThree_eq_zero_of_forall_rat_ne`,
  `pDivThree_rat_eq_iff`.
- Lines 149–170 (`\label{eq:1}`), 409 (Remark 1), 544: `regularPartitions`, `bRegular`,
  `bRegular_pos`, `b6`, `b6_pos`, `b3`, `b3_pos`, `b6Int`, `b6Int_of_nonneg`,
  `bRegular_eq_card_countRestricted`, `b6_eq_card_countRestricted`, `bRegularSeries`,
  `bRegularSeries_mul_pentagonalSeries`, `bRegularSeries_six_mul_pentagonalSeries`,
  `bRegularSeries_three_mul_pentagonalSeries`, `bRegularSeries_eq_expand_mul_partitionSeries`,
  `bRegularSeries_six_eq_expand_mul_partitionSeries`,
  `bRegularSeries_three_eq_expand_mul_partitionSeries`, `bRegularSeries_mul_tprod_one_sub_X_pow`.
- Lines 207–208: `alphaPrime`, `twenty_four_dvd_prime_sq_sub_one`, `alphaPrime_eq_floor_mod`,
  `twenty_four_mul_alphaPrime_add_five_mod`.
- Lines 232–245 (Definition 1): `b6ePartitions`, `b6oPartitions`, `b6e`, `b6o`,
  `b6_eq_b6e_add_b6o`, `b6_seven`, `b6e_seven`, `b6o_seven`.
- Lines 248–265 (Definition 2, `\label{eq:2}`): `IsQ2Part`, `isQ2Part_iff_odd_or_six_dvd`,
  `q2Partitions`, `q2`, `q2Int`, `q2Int_of_nonneg`, `q2Series`, `q2_map_range_fifteen`,
  `q2_fourteen`, `q2Series_eq_tprod`, `q2Series_eq_tprod_odd_mul_six`.
- Lines 285–293 (Definition 3): `IsAllowedC`, `IsAllowedD`, `cPartitions`, `cCount`, `cSeries`,
  `dPartitions`, `dCount`, `dInt`, `dInt_of_nonneg`, `dSeries`.
- Lines 328–348 (Definition 4): `b6eePartitions`, `b6eoPartitions`, `b6ee`, `b6eo`,
  `b6_eq_b6ee_add_b6eo`, `card_filter_odd_parts_mod_two`, `b6ee_eq_ite`, `b6eo_eq_ite`,
  `b6ee_seven`, `b6eo_seven`.
- Lines 366–375: `IsMkPartition`, `mkPartitions`, `mCount`, `mInt`, `mInt_of_nonneg`,
  `mCount_three_eighteen`, `IsPTildePartition`, `pTildePartitions`, `pTildeCount`, `pTildeInt`,
  `pTildeInt_of_nonneg`, `pTildeCount_two_seventeen`.
- Lines 416–459, 965–1066: `rho`, `rho_of_mod_three_eq_zero`, `rho_of_mod_three_eq_one`,
  `rho_of_mod_three_eq_two`, `rho_emod_three`, `IsGeneralizedOctagonal`,
  `isGeneralizedOctagonal_iff_nat`, `alphaArg_injective`, `alphaSeq`,
  `alphaSeq_eq_zero_of_forall_ne`, `betaArg_injective`, `betaSeq`, `betaSeq_eq_zero_of_forall_ne`,
  `gammaArg_injective`, `gammaSeq`, `gammaSeq_eq_zero_of_forall_ne`, `mexEven`, `mexEven_even`,
  `mexEven_pos`, `mexEven_notMem`, `mem_of_even_lt_mexEven`, `mexEven_eq_two_mul_iff`,
  `two_mul_lt_mexEven_iff`, `pmEven`, `pmEvenGt`, `pmEvenGt_eq_add_succ`.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2302_01253

/-! ### 1. Ordinary Partition Count and Integer/Rational Extensions -/

/-- The ordinary partition number $p(n)$, counting integer partitions of $n$. -/
def partitionCount (n : ℕ) : ℕ := Fintype.card n.Partition
theorem partitionCount_def (n : ℕ) : partitionCount n = Fintype.card n.Partition := rfl
@[simp] theorem partitionCount_zero : partitionCount 0 = 1 := by simp [partitionCount_def]
@[simp] theorem partitionCount_one : partitionCount 1 = 1 := by simp [partitionCount_def]
/-- Every natural number $n$ has at least one partition, so $0 < p(n)$. -/
theorem partitionCount_pos (n : ℕ) : 0 < partitionCount n := Fintype.card_pos

/-- The $n$-th coefficient of `Nat.Partition.partitionSeries R` equals `(partitionCount n : R)`. -/
theorem coeff_partitionSeries_eq (R : Type*) [CommRing R] (n : ℕ) :
    (Nat.Partition.partitionSeries R).coeff n = (partitionCount n : R) := by
  rw [Nat.Partition.coeff_partitionSeries, partitionCount_def]

/-- Zero-extension of $p$ to $\mathbb{Z}$ (`p(z)` for $z \ge 0$ and $0$ for $z < 0$). -/
def pInt (z : ℤ) : ℕ := Int.extendZero partitionCount z
theorem pInt_def (z : ℤ) : pInt z = Int.extendZero partitionCount z := rfl
@[simp] theorem pInt_natCast (n : ℕ) : pInt (n : ℤ) = partitionCount n :=
  Int.extendZero_natCast partitionCount n
@[simp] theorem pInt_zero : pInt 0 = 1 := by simpa using pInt_natCast 0
@[simp] theorem pInt_of_neg {z : ℤ} (hz : z < 0) : pInt z = 0 :=
  Int.extendZero_of_neg partitionCount hz
/-- For $0 \le z$, `pInt z = partitionCount z.toNat`. -/
theorem pInt_of_nonneg {z : ℤ} (hz : 0 ≤ z) : pInt z = partitionCount z.toNat :=
  Int.extendZero_of_nonneg partitionCount hz

/-- Fractional-argument partition count $p(z / 3)$, equal to `pInt (z / 3)` if $3 \mid z$ else $0$.
-/
def pDivThree (z : ℤ) : ℕ := if 3 ∣ z then pInt (z / 3) else 0
theorem pDivThree_def (z : ℤ) : pDivThree z = if 3 ∣ z then pInt (z / 3) else 0 := rfl
/-- When $3 \mid z$, `pDivThree z = pInt (z / 3)`. -/
theorem pDivThree_of_dvd {z : ℤ} (h : 3 ∣ z) : pDivThree z = pInt (z / 3) := by
  simp [pDivThree_def, h]
/-- When $3 \nmid z$, `pDivThree z = 0`. -/
theorem pDivThree_of_not_dvd {z : ℤ} (h : ¬ 3 ∣ z) : pDivThree z = 0 := by
  simp [pDivThree_def, h]
@[simp] theorem pDivThree_three_mul (z : ℤ) : pDivThree (3 * z) = pInt z := by
  rw [pDivThree_of_dvd ⟨z, rfl⟩, Int.mul_ediv_cancel_left _ (by decide)]

/-- If $q = z / 3 \in \mathbb{Q}$ equals $(n : \mathbb{Q})$, then `pDivThree z = partitionCount n`.
-/
theorem pDivThree_eq_partitionCount_of_rat {z : ℤ} {q : ℚ} (hq : q = (z : ℚ) / 3) {n : ℕ}
    (hn : q = (n : ℚ)) : pDivThree z = partitionCount n := by
  have hz_rat : (z : ℚ) = ((3 * (n : ℤ) : ℤ) : ℚ) := by rw [hn] at hq; push_cast; linarith
  rw [Int.cast_injective hz_rat, pDivThree_three_mul, pInt_natCast]

/-- If $q = z / 3 \in \mathbb{Q}$ is not in $\mathbb{N}$, then `pDivThree z = 0`. -/
theorem pDivThree_eq_zero_of_forall_rat_ne {z : ℤ} {q : ℚ} (hq : q = (z : ℚ) / 3)
    (h : ∀ n : ℕ, q ≠ (n : ℚ)) : pDivThree z = 0 := by
  by_cases hd : 3 ∣ z
  · obtain ⟨k, rfl⟩ := hd; rw [pDivThree_three_mul]
    rcases lt_or_ge k 0 with hk | hk
    · exact pInt_of_neg hk
    · exfalso; refine h k.toNat ?_
      have hcast : ((3 * k : ℤ) : ℚ) = 3 * ((k.toNat : ℕ) : ℚ) := by
        exact_mod_cast congrArg (3 * ·) (Int.toNat_of_nonneg hk).symm
      rw [hq, hcast]; ring
  · exact pDivThree_of_not_dvd hd

/-- Rational characterization of `pDivThree`: for $q = z / 3 \in \mathbb{Q}$, `pDivThree z` equals
`partitionCount n` if $q = n$ ($n \in \mathbb{N}$) and $0$ otherwise. -/
theorem pDivThree_rat_eq_iff (z : ℤ) (q : ℚ) (hq : q = (z : ℚ) / 3) :
    (∀ n : ℕ, q = (n : ℚ) → pDivThree z = partitionCount n) ∧
      ((¬ ∃ n : ℕ, q = (n : ℚ)) → pDivThree z = 0) :=
  ⟨fun _ hn ↦ pDivThree_eq_partitionCount_of_rat hq hn,
   fun hne ↦ pDivThree_eq_zero_of_forall_rat_ne hq (forall_not_of_not_exists hne)⟩

/-! ### 2. $\ell$-Regular Partitions, $b_6(n)$, $b_3(n)$, and Generating Series -/

/-- The finite set of $\ell$-regular partitions of $n$ (no part divisible by $\ell$). -/
def regularPartitions (ℓ n : ℕ) : Finset n.Partition := Nat.Partition.restricted n (¬ ℓ ∣ ·)
theorem regularPartitions_def (ℓ n : ℕ) :
    regularPartitions ℓ n = Nat.Partition.restricted n (¬ ℓ ∣ ·) := rfl
@[simp] theorem mem_regularPartitions {ℓ n : ℕ} {p : n.Partition} :
    p ∈ regularPartitions ℓ n ↔ ∀ m ∈ p.parts, ¬ ℓ ∣ m := by
  simp [regularPartitions_def, Nat.Partition.restricted]

/-- The number $b_\ell(n)$ of $\ell$-regular partitions of $n$. -/
def bRegular (ℓ n : ℕ) : ℕ := Nat.Partition.regularCount ℓ n
theorem bRegular_def (ℓ n : ℕ) : bRegular ℓ n = #(regularPartitions ℓ n) :=
  Nat.Partition.regularCount_def ℓ n
@[simp] theorem bRegular_zero (ℓ : ℕ) : bRegular ℓ 0 = 1 :=
  Nat.Partition.regularCount_zero_right ℓ

/-- For every $\ell > 1$ and $n \in \mathbb{N}$, `ones n` witnesses $0 < b_\ell(n)$. -/
theorem bRegular_pos {ℓ : ℕ} (hℓ : 1 < ℓ) (n : ℕ) : 0 < bRegular ℓ n :=
  Nat.Partition.one_le_regularCount_of_two_le hℓ n

/-- The number $b_6(n)$ of $6$-regular partitions of $n$. -/
def b6 (n : ℕ) : ℕ := bRegular 6 n
theorem b6_def (n : ℕ) : b6 n = bRegular 6 n := rfl
@[simp] theorem b6_zero : b6 0 = 1 := bRegular_zero 6
/-- $0 < b_6(n)$ for every $n \in \mathbb{N}$. -/
theorem b6_pos (n : ℕ) : 0 < b6 n := bRegular_pos (by decide) n

/-- The number $b_3(n)$ of $3$-regular partitions of $n$. -/
def b3 (n : ℕ) : ℕ := bRegular 3 n
theorem b3_def (n : ℕ) : b3 n = bRegular 3 n := rfl
@[simp] theorem b3_zero : b3 0 = 1 := bRegular_zero 3
/-- $0 < b_3(n)$ for every $n \in \mathbb{N}$. -/
theorem b3_pos (n : ℕ) : 0 < b3 n := bRegular_pos (by decide) n

/-- Zero-extension of $b_6$ from $\mathbb{N}$ to $\mathbb{Z}$. -/
def b6Int (z : ℤ) : ℕ := Int.extendZero b6 z
theorem b6Int_def (z : ℤ) : b6Int z = Int.extendZero b6 z := rfl
@[simp] theorem b6Int_natCast (n : ℕ) : b6Int (n : ℤ) = b6 n := Int.extendZero_natCast b6 n
@[simp] theorem b6Int_zero : b6Int 0 = 1 := by simpa using b6Int_natCast 0
@[simp] theorem b6Int_of_neg {z : ℤ} (hz : z < 0) : b6Int z = 0 := Int.extendZero_of_neg b6 hz
/-- For $0 \le z$, `b6Int z = b6 z.toNat`. -/
theorem b6Int_of_nonneg {z : ℤ} (hz : 0 ≤ z) : b6Int z = b6 z.toNat :=
  Int.extendZero_of_nonneg b6 hz

/-- Glaisher's theorem for $\ell$-regular partitions ($\ell > 0$). -/
theorem bRegular_eq_card_countRestricted {ℓ : ℕ} (hℓ : 0 < ℓ) (n : ℕ) :
    bRegular ℓ n = #(Nat.Partition.countRestricted n ℓ) :=
  Nat.Partition.regularCount_eq_card_countRestricted hℓ n

/-- Glaisher's identity $b_6(n) = p_{< 6}(n)$ for $6$-regular partitions. -/
theorem b6_eq_card_countRestricted (n : ℕ) : b6 n = #(Nat.Partition.countRestricted n 6) :=
  bRegular_eq_card_countRestricted (by decide) n

/-- Ordinary generating series $\sum_{n \ge 0} b_\ell(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def bRegularSeries (R : Type*) [CommRing R] (ℓ : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (bRegular ℓ n : R)
theorem bRegularSeries_def (R : Type*) [CommRing R] (ℓ : ℕ) :
    bRegularSeries R ℓ = PowerSeries.mk fun n ↦ (bRegular ℓ n : R) := rfl
@[simp] theorem coeff_bRegularSeries (R : Type*) [CommRing R] (ℓ n : ℕ) :
    (bRegularSeries R ℓ).coeff n = (bRegular ℓ n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_bRegularSeries (R : Type*) [CommRing R] (ℓ : ℕ) :
    (bRegularSeries R ℓ).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_bRegularSeries, bRegular_zero, Nat.cast_one]
@[simp] theorem map_bRegularSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ℓ : ℕ) :
    PowerSeries.map φ (bRegularSeries R ℓ) = bRegularSeries S ℓ := by ext n; simp

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.pentagonalSeries R) = PowerSeries.pentagonalSeries S := by
  ext n; rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma map_expand_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ)
    (hm : m ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (PowerSeries.expand m hm f) =
      PowerSeries.expand m hm (PowerSeries.map φ f) := by
  ext n; rw [PowerSeries.coeff_map]
  by_cases hd : m ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hd,
      PowerSeries.coeff_expand_of_not_dvd m hm _ hd, map_zero]

private lemma bRegularSeries_mul_pentagonalSeries_int {ℓ : ℕ} (hℓ : 0 < ℓ) :
    bRegularSeries ℤ ℓ * PowerSeries.pentagonalSeries ℤ =
      PowerSeries.expand ℓ hℓ.ne' (PowerSeries.pentagonalSeries ℤ) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have heq : bRegularSeries ℤ ℓ =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.countRestricted n ℓ) : ℤ) := by
    ext n; simp [bRegular_eq_card_countRestricted hℓ n]
  rw [heq, Nat.Partition.powerSeriesMk_card_countRestricted_eq_tprod ℤ hℓ]
  nth_rw 1 [← PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ]
  rw [← (Nat.Partition.multipliable_powerSeriesMk_card_countRestricted ℤ ℓ).tprod_mul
      (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ).multipliable,
    PowerSeries.expand_pentagonalSeries_eq_tprod hℓ.ne']
  refine tprod_congr fun i ↦ ?_
  simp_rw [pow_mul, geom_sum_mul_neg, ← pow_mul, mul_comm (i + 1) ℓ]

/-- Denominator-free generating-series identity for $\ell$-regular partitions ($0 < \ell$):
$(\sum_{n \ge 0} b_\ell(n) X^n) (X; X)_\infty = (X^\ell; X^\ell)_\infty$ in $R\llbracket X
\rrbracket$. -/
theorem bRegularSeries_mul_pentagonalSeries (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : 0 < ℓ) :
    bRegularSeries R ℓ * PowerSeries.pentagonalSeries R =
      PowerSeries.expand ℓ hℓ.ne' (PowerSeries.pentagonalSeries R) := by
  simpa only [map_mul, map_bRegularSeries, map_pentagonalSeries, map_expand_eq] using
    congrArg (PowerSeries.map (Int.castRingHom R)) (bRegularSeries_mul_pentagonalSeries_int hℓ)

/-- Specialization of `bRegularSeries_mul_pentagonalSeries` to $\ell = 6$. -/
theorem bRegularSeries_six_mul_pentagonalSeries (R : Type*) [CommRing R] :
    bRegularSeries R 6 * PowerSeries.pentagonalSeries R =
      PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R) :=
  bRegularSeries_mul_pentagonalSeries R (by decide)

/-- Specialization of `bRegularSeries_mul_pentagonalSeries` to $\ell = 3$. -/
theorem bRegularSeries_three_mul_pentagonalSeries (R : Type*) [CommRing R] :
    bRegularSeries R 3 * PowerSeries.pentagonalSeries R =
      PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R) :=
  bRegularSeries_mul_pentagonalSeries R (by decide)

/-- Quotient generating-series identity for $\ell$-regular partitions ($0 < \ell$):
$\sum_{n \ge 0} b_\ell(n) X^n = (X^\ell; X^\ell)_\infty \cdot \sum_{n \ge 0} p(n) X^n$. -/
theorem bRegularSeries_eq_expand_mul_partitionSeries (R : Type*) [CommRing R] {ℓ : ℕ}
    (hℓ : 0 < ℓ) :
    bRegularSeries R ℓ =
      PowerSeries.expand ℓ hℓ.ne' (PowerSeries.pentagonalSeries R) *
        Nat.Partition.partitionSeries R := by
  calc
    bRegularSeries R ℓ
      = bRegularSeries R ℓ *
          (PowerSeries.pentagonalSeries R * Nat.Partition.partitionSeries R) := by
          rw [Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one]
    _ = (bRegularSeries R ℓ * PowerSeries.pentagonalSeries R) *
          Nat.Partition.partitionSeries R := (mul_assoc _ _ _).symm
    _ = _ := by rw [bRegularSeries_mul_pentagonalSeries R hℓ]

/-- Specialization of `bRegularSeries_eq_expand_mul_partitionSeries` to $\ell = 6$. -/
theorem bRegularSeries_six_eq_expand_mul_partitionSeries (R : Type*) [CommRing R] :
    bRegularSeries R 6 =
      PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R) *
        Nat.Partition.partitionSeries R :=
  bRegularSeries_eq_expand_mul_partitionSeries R (by decide)

/-- Specialization of `bRegularSeries_eq_expand_mul_partitionSeries` to $\ell = 3$. -/
theorem bRegularSeries_three_eq_expand_mul_partitionSeries (R : Type*) [CommRing R] :
    bRegularSeries R 3 =
      PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R) *
        Nat.Partition.partitionSeries R :=
  bRegularSeries_eq_expand_mul_partitionSeries R (by decide)

/-- Infinite-product form of the $\ell$-regular partition generating function ($0 < \ell$). -/
theorem bRegularSeries_mul_tprod_one_sub_X_pow (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {ℓ : ℕ} (hℓ : 0 < ℓ) :
    bRegularSeries R ℓ * (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1))) =
      ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (ℓ * (k + 1))) := by
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow R,
    ← PowerSeries.expand_pentagonalSeries_eq_tprod hℓ.ne',
    bRegularSeries_mul_pentagonalSeries R hℓ]

/-! ### 3. Part-Count Parity Splittings $b_{6,e}(n)$ and $b_{6,o}(n)$ -/

/-- The finite set of $6$-regular partitions of $n$ into an even number of parts. -/
def b6ePartitions (n : ℕ) : Finset n.Partition :=
  (regularPartitions 6 n).filter fun p ↦ Even p.parts.card
theorem b6ePartitions_def (n : ℕ) :
    b6ePartitions n = (regularPartitions 6 n).filter fun p ↦ Even p.parts.card := rfl
@[simp] theorem mem_b6ePartitions {n : ℕ} {p : n.Partition} :
    p ∈ b6ePartitions n ↔ (∀ m ∈ p.parts, ¬ 6 ∣ m) ∧ Even p.parts.card := by
  simp [b6ePartitions_def]

/-- The finite set of $6$-regular partitions of $n$ into an odd number of parts. -/
def b6oPartitions (n : ℕ) : Finset n.Partition :=
  (regularPartitions 6 n).filter fun p ↦ Odd p.parts.card
theorem b6oPartitions_def (n : ℕ) :
    b6oPartitions n = (regularPartitions 6 n).filter fun p ↦ Odd p.parts.card := rfl
@[simp] theorem mem_b6oPartitions {n : ℕ} {p : n.Partition} :
    p ∈ b6oPartitions n ↔ (∀ m ∈ p.parts, ¬ 6 ∣ m) ∧ Odd p.parts.card := by
  simp [b6oPartitions_def]

/-- The number $b_{6,e}(n)$ of $6$-regular partitions of $n$ into an even number of parts. -/
def b6e (n : ℕ) : ℕ := #(b6ePartitions n)
theorem b6e_def (n : ℕ) : b6e n = #(b6ePartitions n) := rfl
@[simp] theorem b6e_zero : b6e 0 = 1 := by
  simp [b6e_def, b6ePartitions_def, regularPartitions_def, Nat.Partition.restricted,
    Finset.univ_unique]

/-- The number $b_{6,o}(n)$ of $6$-regular partitions of $n$ into an odd number of parts. -/
def b6o (n : ℕ) : ℕ := #(b6oPartitions n)
theorem b6o_def (n : ℕ) : b6o n = #(b6oPartitions n) := rfl
@[simp] theorem b6o_zero : b6o 0 = 0 := by simp [b6o_def, b6oPartitions_def]

/-- Partitioning $6$-regular partitions by length parity gives $b_6(n) = b_{6,e}(n) + b_{6,o}(n)$.
-/
theorem b6_eq_b6e_add_b6o (n : ℕ) : b6 n = b6e n + b6o n := by
  rw [b6_def, bRegular_def, b6e_def, b6o_def, b6ePartitions_def, b6oPartitions_def]
  have hflt : ((regularPartitions 6 n).filter fun p ↦ Odd p.parts.card) =
      (regularPartitions 6 n).filter fun p ↦ ¬ Even p.parts.card :=
    Finset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd.symm
  rw [hflt, Finset.card_filter_add_card_filter_not]

private def b6SevenTuples : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 3 ×ˢ Finset.range 4).filter
    fun t ↦ 7 * t.1 + 5 * t.2.1 + 4 * t.2.2.1 + 3 * t.2.2.2.1 + 2 * t.2.2.2.2 ≤ 7

private def b6SevenCard (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 +
    (7 - (7 * t.1 + 5 * t.2.1 + 4 * t.2.2.1 + 3 * t.2.2.2.1 + 2 * t.2.2.2.2))

private lemma b6_seven_parts_decomp {p : Nat.Partition 7} (hp : p ∈ regularPartitions 6 7) :
    p.parts = Multiset.replicate (p.parts.count 7) 7 + Multiset.replicate (p.parts.count 5) 5 +
      Multiset.replicate (p.parts.count 4) 4 + Multiset.replicate (p.parts.count 3) 3 +
      Multiset.replicate (p.parts.count 2) 2 + Multiset.replicate (p.parts.count 1) 1 := by
  rw [mem_regularPartitions] at hp; ext m
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases hm : m = 7 ∨ m = 5 ∨ m = 4 ∨ m = 3 ∨ m = 2 ∨ m = 1
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hnot : m ∉ p.parts := fun hmem ↦ hm (by
      have := p.parts_pos hmem; have := p.le_of_mem_parts hmem
      have : m ≠ 6 := fun h6 ↦ hp m hmem (h6 ▸ dvd_rfl); omega)
    have hne : 7 ≠ m ∧ 5 ≠ m ∧ 4 ≠ m ∧ 3 ≠ m ∧ 2 ≠ m ∧ 1 ≠ m := by omega
    simp [Multiset.count_eq_zero.mpr hnot, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1,
      hne.2.2.2.2.1, hne.2.2.2.2.2]

private lemma card_filter_regularPartitions_seven (P : ℕ → Prop) [DecidablePred P] :
    #((regularPartitions 6 7).filter fun p ↦ P p.parts.card) =
      #(b6SevenTuples.filter fun t ↦ P (b6SevenCard t)) := by
  refine Finset.card_bij
    (fun p _ ↦ (p.parts.count 7, p.parts.count 5, p.parts.count 4, p.parts.count 3,
      p.parts.count 2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hreg, hP⟩ := Finset.mem_filter.mp hp
    have hd := b6_seven_parts_decomp hreg
    have hsum : 7 * p.parts.count 7 + 5 * p.parts.count 5 + 4 * p.parts.count 4 +
        3 * p.parts.count 3 + 2 * p.parts.count 2 + p.parts.count 1 = 7 := by
      have hs := congrArg Multiset.sum hd
      simp only [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs; linarith
    have hcard : p.parts.card = b6SevenCard
        (p.parts.count 7, p.parts.count 5, p.parts.count 4, p.parts.count 3,
          p.parts.count 2) := by
      have hc := congrArg Multiset.card hd
      simp only [Multiset.card_add, Multiset.card_replicate] at hc
      dsimp only [b6SevenCard]; omega
    simp only [b6SevenTuples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega⟩, hcard ▸ hP⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hreg₁, _⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hreg₂, _⟩ := Finset.mem_filter.mp hp₂
    simp only [Prod.mk.injEq] at heq; obtain ⟨h7, h5, h4, h3, h2⟩ := heq
    have hs₁ := congrArg Multiset.sum (b6_seven_parts_decomp hreg₁)
    have hs₂ := congrArg Multiset.sum (b6_seven_parts_decomp hreg₂)
    simp only [p₁.parts_sum, p₂.parts_sum, Multiset.sum_add, Multiset.sum_replicate,
      smul_eq_mul] at hs₁ hs₂
    have h1 : p₁.parts.count 1 = p₂.parts.count 1 := by omega
    ext1; rw [b6_seven_parts_decomp hreg₁, b6_seven_parts_decomp hreg₂, h7, h5, h4, h3, h2, h1]
  · intro ⟨c7, c5, c4, c3, c2⟩ ht
    simp only [b6SevenTuples, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨⟨_, hle⟩, hP⟩ := ht
    let c1 := 7 - (7 * c7 + 5 * c5 + 4 * c4 + 3 * c3 + 2 * c2)
    let M : Multiset ℕ := Multiset.replicate c7 7 + Multiset.replicate c5 5 +
      Multiset.replicate c4 4 + Multiset.replicate c3 3 + Multiset.replicate c2 2 +
      Multiset.replicate c1 1
    have hMsum : M.sum = 7 := by
      simp only [M, c1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; omega
    let p : Nat.Partition 7 := Nat.Partition.ofSums 7 M hMsum
    have hpM : p.parts = M := by
      simp only [p, Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
      intro x hx; simp only [M, Multiset.mem_add, Multiset.mem_replicate] at hx
      rcases hx with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
        decide
    have hpcard : p.parts.card = b6SevenCard (c7, c5, c4, c3, c2) := by
      rw [hpM]; simp [M, c1, b6SevenCard]
    refine ⟨p, Finset.mem_filter.mpr ⟨?_, hpcard ▸ hP⟩, ?_⟩
    · rw [mem_regularPartitions, hpM]; intro m hm
      simp only [M, Multiset.mem_add, Multiset.mem_replicate] at hm
      rcases hm with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
        decide
    · simp [hpM, M, Multiset.count_replicate]

/-- Concrete check $b_6(7) = 14$. -/
theorem b6_seven : b6 7 = 14 := by
  have h := card_filter_regularPartitions_seven (fun _ ↦ True)
  rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial)] at h
  rw [b6_def, bRegular_def, h]; decide

/-- Concrete check $b_{6,e}(7) = 6$. -/
theorem b6e_seven : b6e 7 = 6 := by
  rw [b6e_def, b6ePartitions_def, card_filter_regularPartitions_seven]; decide

/-- Concrete check $b_{6,o}(7) = 8$. -/
theorem b6o_seven : b6o 7 = 8 := by
  rw [b6o_def, b6oPartitions_def, card_filter_regularPartitions_seven]; decide

/-! ### 4. Distinct Partitions Avoiding $\pm 2 \pmod{6}$ ($Q_2(n)$) -/

/-- Predicate `m % 6 ≠ 2 ∧ m % 6 ≠ 4` characterizing allowed part sizes in $Q_2(n)$. -/
def IsQ2Part (m : ℕ) : Prop := m % 6 ≠ 2 ∧ m % 6 ≠ 4
theorem isQ2Part_def (m : ℕ) : IsQ2Part m ↔ m % 6 ≠ 2 ∧ m % 6 ≠ 4 := Iff.rfl

/-- Decidability of `IsQ2Part`. -/
instance instDecidablePredIsQ2Part : DecidablePred IsQ2Part :=
  fun m ↦ inferInstanceAs (Decidable (m % 6 ≠ 2 ∧ m % 6 ≠ 4))

/-- A natural number avoids $\pm 2 \pmod{6}$ if and only if it is odd or divisible by $6$. -/
theorem isQ2Part_iff_odd_or_six_dvd (m : ℕ) : IsQ2Part m ↔ Odd m ∨ 6 ∣ m := by
  rw [isQ2Part_def, Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]; omega

/-- Finite set of partitions of $n$ into distinct parts not congruent to $\pm 2 \pmod{6}$. -/
def q2Partitions (n : ℕ) : Finset n.Partition := Nat.Partition.distinctAvoidingTwoModSix n
theorem q2Partitions_def (n : ℕ) :
    q2Partitions n = (Nat.Partition.distincts n).filter fun p ↦ ∀ m ∈ p.parts, IsQ2Part m :=
  Nat.Partition.distinctAvoidingTwoModSix_def n
@[simp] theorem mem_q2Partitions {n : ℕ} {p : n.Partition} :
    p ∈ q2Partitions n ↔ p.parts.Nodup ∧ ∀ m ∈ p.parts, IsQ2Part m := by
  simp [q2Partitions_def, Nat.Partition.distincts]

/-- The number $Q_2(n)$ of partitions of $n$ into distinct parts avoiding $\pm 2 \pmod{6}$. -/
def q2 (n : ℕ) : ℕ := Nat.Partition.distinctAvoidingTwoModSixCount n
theorem q2_def (n : ℕ) : q2 n = #(q2Partitions n) :=
  Nat.Partition.distinctAvoidingTwoModSixCount_def n
@[simp] theorem q2_zero : q2 0 = 1 := Nat.Partition.distinctAvoidingTwoModSixCount_zero

/-- Zero-extension of $Q_2$ from $\mathbb{N}$ to $\mathbb{Z}$. -/
def q2Int (z : ℤ) : ℕ := Int.extendZero q2 z
theorem q2Int_def (z : ℤ) : q2Int z = Int.extendZero q2 z := rfl
@[simp] theorem q2Int_natCast (n : ℕ) : q2Int (n : ℤ) = q2 n := Int.extendZero_natCast q2 n
@[simp] theorem q2Int_zero : q2Int 0 = 1 := by simpa using q2Int_natCast 0
@[simp] theorem q2Int_of_neg {z : ℤ} (hz : z < 0) : q2Int z = 0 := Int.extendZero_of_neg q2 hz
/-- For $0 \le z$, `q2Int z = q2 z.toNat`. -/
theorem q2Int_of_nonneg {z : ℤ} (hz : 0 ≤ z) : q2Int z = q2 z.toNat :=
  Int.extendZero_of_nonneg q2 hz

/-- Ordinary generating series $\sum_{n \ge 0} Q_2(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def q2Series (R : Type*) [CommRing R] : R⟦X⟧ := PowerSeries.mk fun n ↦ (q2 n : R)
theorem q2Series_def (R : Type*) [CommRing R] :
    q2Series R = PowerSeries.mk fun n ↦ (q2 n : R) := rfl
@[simp] theorem coeff_q2Series (R : Type*) [CommRing R] (n : ℕ) :
    (q2Series R).coeff n = (q2 n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_q2Series (R : Type*) [CommRing R] :
    (q2Series R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_q2Series, q2_zero, Nat.cast_one]
@[simp] theorem map_q2Series {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (q2Series R) = q2Series S := by ext n; simp

private def q2Rec : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, m =>
    q2Rec k m + if IsQ2Part (k + 1) ∧ k + 1 ≤ m then q2Rec k (m - (k + 1)) else 0

private lemma powerset_q2_card_eq_q2Rec (k : ℕ) :
    ∀ m : ℕ,
      #(((Finset.Icc 1 k).filter IsQ2Part).powerset.filter fun s ↦ ∑ x ∈ s, x = m) =
        q2Rec k m := by
  induction k with
  | zero =>
    intro m; rcases m with _ | m
    · decide
    · simp [q2Rec]
  | succ k ih =>
    intro m
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.filter_insert]; dsimp only [q2Rec]
    by_cases hq : IsQ2Part (k + 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h]
      have hnot : k + 1 ∉ (Finset.Icc 1 k).filter IsQ2Part := by simp
      rw [Finset.powerset_insert, Finset.filter_union, Finset.card_union_of_disjoint]
      · rw [ih m]; congr 1
        by_cases hk : k + 1 ≤ m
        · have hrhs : (if IsQ2Part (k + 1) ∧ k + 1 ≤ m then q2Rec k (m - (k + 1)) else 0) =
              q2Rec k (m - (k + 1)) := by simp [hq, hk]
          rw [hrhs, ← ih (m - (k + 1))]
          refine Finset.card_bij (fun (s : Finset ℕ) _ ↦ s.erase (k + 1)) ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hs ⊢
            obtain ⟨⟨t, ht, rfl⟩, hsum⟩ := hs
            have hnot' : k + 1 ∉ t := fun hm ↦ hnot (ht hm)
            rw [Finset.sum_insert hnot'] at hsum
            rw [Finset.erase_insert hnot']
            exact ⟨ht, by omega⟩
          · intro s₁ hs₁ s₂ hs₂ heq
            simp only [Finset.mem_filter, Finset.mem_image] at hs₁ hs₂
            obtain ⟨⟨t₁, _, rfl⟩, _⟩ := hs₁; obtain ⟨⟨t₂, _, rfl⟩, _⟩ := hs₂
            rw [← Finset.insert_erase (Finset.mem_insert_self (k + 1) t₁), heq,
              Finset.insert_erase (Finset.mem_insert_self (k + 1) t₂)]
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_powerset] at ht
            have hnot' : k + 1 ∉ t := fun hm ↦ hnot (ht.1 hm)
            refine ⟨insert (k + 1) t, ?_, Finset.erase_insert hnot'⟩
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
            exact ⟨⟨t, ht.1, rfl⟩, by rw [Finset.sum_insert hnot', ht.2]; omega⟩
        · have hrhs : (if IsQ2Part (k + 1) ∧ k + 1 ≤ m then q2Rec k (m - (k + 1)) else 0) = 0 := by
            simp [hq, hk]
          rw [hrhs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s hs; simp only [Finset.mem_image, Finset.mem_powerset] at hs
          obtain ⟨t, ht, rfl⟩ := hs
          rw [Finset.sum_insert fun hm ↦ hnot (ht hm)]; omega
      · rw [Finset.disjoint_left]; intro s hs₁ hs₂
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image] at hs₁ hs₂
        obtain ⟨⟨t, _, rfl⟩, _⟩ := hs₂
        exact hnot (hs₁.1 (Finset.mem_insert_self (k + 1) t))
    · have hrhs : (if IsQ2Part (k + 1) ∧ k + 1 ≤ m then q2Rec k (m - (k + 1)) else 0) = 0 := by
        simp [hq]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq, hrhs, add_zero, ih m]

private lemma q2_eq_q2Rec (n : ℕ) : q2 n = q2Rec n n := by
  have hsum_eq : ∀ t : Finset ℕ, (∑ x ∈ t, x) = t.val.sum := fun t ↦ by
    change (t.val.map id).sum = t.val.sum; rw [Multiset.map_id]
  rw [← powerset_q2_card_eq_q2Rec n n, q2_def]
  refine Finset.card_bij (fun p _ ↦ p.parts.toFinset) ?_ ?_ ?_
  · intro p hp; rw [mem_q2Partitions] at hp
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.parts_pos hx, p.le_of_mem_parts hx⟩,
        hp.2 x hx⟩
    · rw [hsum_eq, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp.1, p.parts_sum]
  · intro p₁ hp₁ p₂ hp₂ heq; rw [mem_q2Partitions] at hp₁ hp₂; ext1
    simpa [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp₁.1,
      Multiset.dedup_eq_self.mpr hp₂.1] using congrArg Finset.val heq
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_powerset] at hs
    have hsval : s.val.sum = n := (hsum_eq s).symm.trans hs.2
    let p : n.Partition := Nat.Partition.ofSums n s.val hsval
    have hparts : p.parts = s.val := by
      simp only [p, Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
      intro x hx; have hx' := hs.1 hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx'; omega
    refine ⟨p, ?_, by ext x; simp [hparts]⟩
    rw [mem_q2Partitions, hparts]
    exact ⟨s.nodup, fun m hm ↦ (Finset.mem_filter.mp (hs.1 hm)).2⟩

/-- Concrete values of $Q_2(n)$ for $0 \le n \le 14$:
$1, 1, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 5, 5, 5$. -/
theorem q2_map_range_fifteen :
    (List.range 15).map q2 = [1, 1, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 5, 5, 5] := by
  rw [List.map_congr_left fun n _ ↦ q2_eq_q2Rec n]; decide

/-- Concrete check $Q_2(14) = 5$. -/
theorem q2_fourteen : q2 14 = 5 := by rw [q2_eq_q2Rec]; decide

private lemma hasProd_q2Series (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    HasProd (fun i : ℕ ↦ if IsQ2Part (i + 1) then 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1)
      (q2Series R) := by
  let f : ℕ → ℕ → R := fun i c ↦ if c = 1 ∧ IsQ2Part i then 1 else 0
  convert Nat.Partition.hasProd_genFun f using 1
  · ext1 i
    have hsum : (∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
        f (i + 1) 1 • (PowerSeries.X : R⟦X⟧) ^ (i + 1) := by
      rw [tsum_eq_single 0 fun j hj ↦ by simp [f, hj]]
      simp
    rw [hsum]; split_ifs with h <;> simp [f, h]
  · ext n
    rw [coeff_q2Series, Nat.Partition.coeff_genFun, q2_def, q2Partitions_def,
      Nat.Partition.distincts, Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, f,
      Finset.prod_boole, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr 1
    exact propext ⟨fun ⟨hnodup, hq⟩ i hi ↦ by
        rw [Multiset.mem_toFinset] at hi
        exact ⟨le_antisymm (Multiset.nodup_iff_count_le_one.mp hnodup i)
          (Multiset.one_le_count_iff_mem.mpr hi), hq i hi⟩,
      fun h ↦ ⟨Multiset.nodup_iff_count_le_one.mpr fun i ↦ by
          by_cases hi : i ∈ p.parts
          · exact (h i (Multiset.mem_toFinset.mpr hi)).1.le
          · simp [Multiset.count_eq_zero.mpr hi],
        fun i hi ↦ (h i (Multiset.mem_toFinset.mpr hi)).2⟩⟩

/-- Infinite-product generating function for $Q_2(n)$:
$\sum_{n \ge 0} Q_2(n) X^n = (-X, -X^3, -X^5, -X^6; X^6)_\infty$ in $R\llbracket X \rrbracket$. -/
theorem q2Series_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    q2Series R =
      (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * k + 1))) *
        (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * k + 3))) *
        (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * k + 5))) *
        (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * k + 6))) := by
  rw [← (hasProd_q2Series R).tprod_eq]
  have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 6)
    (g := fun i : ℕ ↦ if IsQ2Part (i + 1) then 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1)
    fun d ↦ ⟨d, fun i hi ↦ by
      split_ifs
      · rw [add_sub_cancel_left]; exact pow_dvd_pow _ (Nat.succ_le_succ hi)
      · simp⟩
  rw [hsplit]; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hr0 : ∀ k, IsQ2Part (6 * k + 0 + 1) := fun _ ↦ by rw [isQ2Part_def]; omega
  have hr1 : ∀ k, ¬ IsQ2Part (6 * k + 1 + 1) := fun _ ↦ by rw [isQ2Part_def]; omega
  have hr2 : ∀ k, IsQ2Part (6 * k + 2 + 1) := fun _ ↦ by rw [isQ2Part_def]; omega
  have hr3 : ∀ k, ¬ IsQ2Part (6 * k + 3 + 1) := fun _ ↦ by rw [isQ2Part_def]; omega
  have hr4 : ∀ k, IsQ2Part (6 * k + 4 + 1) := fun _ ↦ by rw [isQ2Part_def]; omega
  have hr5 : ∀ k, IsQ2Part (6 * k + 5 + 1) := fun _ ↦ by rw [isQ2Part_def]; omega
  simp only [hr0, hr1, hr2, hr3, hr4, hr5, ↓reduceIte, tprod_one, mul_one, add_zero]

/-- Compact infinite-product representation
$\sum_{n \ge 0} Q_2(n) X^n = (-X; X^2)_\infty (-X^6; X^6)_\infty$ in $R\llbracket X \rrbracket$. -/
theorem q2Series_eq_tprod_odd_mul_six (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    q2Series R =
      (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1))) *
        (∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (6 * k + 6))) := by
  have hodd := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
    (g := fun j : ℕ ↦ 1 + (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1))
    fun d ↦ ⟨d, fun j hj ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hodd
  rw [q2Series_eq_tprod R, hodd]; congr 1; congr 1
  · congr 1
    · congr 1; funext k; congr 2; omega
    · congr 1; funext k; congr 2; omega
  · congr 1; funext k; congr 2; omega

/-! ### 5. Mod-$48$ Restricted Partition Functions $c(n)$ and $d(n)$ -/

/-- Allowed part predicate for $c(n)$: avoiding $0, \pm 2, \pm 20, \pm 22, 24 \pmod{48}$. -/
def IsAllowedC (m : ℕ) : Prop :=
  m % 48 ≠ 0 ∧ m % 48 ≠ 2 ∧ m % 48 ≠ 20 ∧ m % 48 ≠ 22 ∧ m % 48 ≠ 24 ∧ m % 48 ≠ 26 ∧
    m % 48 ≠ 28 ∧ m % 48 ≠ 46
theorem isAllowedC_def (m : ℕ) :
    IsAllowedC m ↔ m % 48 ≠ 0 ∧ m % 48 ≠ 2 ∧ m % 48 ≠ 20 ∧ m % 48 ≠ 22 ∧ m % 48 ≠ 24 ∧
      m % 48 ≠ 26 ∧ m % 48 ≠ 28 ∧ m % 48 ≠ 46 := Iff.rfl

/-- Decidability of `IsAllowedC`. -/
instance instDecidablePredIsAllowedC : DecidablePred IsAllowedC :=
  fun m ↦ inferInstanceAs (Decidable (m % 48 ≠ 0 ∧ m % 48 ≠ 2 ∧ m % 48 ≠ 20 ∧ m % 48 ≠ 22 ∧
    m % 48 ≠ 24 ∧ m % 48 ≠ 26 ∧ m % 48 ≠ 28 ∧ m % 48 ≠ 46))

/-- Allowed part predicate for $d(n)$: avoiding $0, \pm 4, \pm 10, \pm 14, 24 \pmod{48}$. -/
def IsAllowedD (m : ℕ) : Prop :=
  m % 48 ≠ 0 ∧ m % 48 ≠ 4 ∧ m % 48 ≠ 10 ∧ m % 48 ≠ 14 ∧ m % 48 ≠ 24 ∧ m % 48 ≠ 34 ∧
    m % 48 ≠ 38 ∧ m % 48 ≠ 44
theorem isAllowedD_def (m : ℕ) :
    IsAllowedD m ↔ m % 48 ≠ 0 ∧ m % 48 ≠ 4 ∧ m % 48 ≠ 10 ∧ m % 48 ≠ 14 ∧ m % 48 ≠ 24 ∧
      m % 48 ≠ 34 ∧ m % 48 ≠ 38 ∧ m % 48 ≠ 44 := Iff.rfl

/-- Decidability of `IsAllowedD`. -/
instance instDecidablePredIsAllowedD : DecidablePred IsAllowedD :=
  fun m ↦ inferInstanceAs (Decidable (m % 48 ≠ 0 ∧ m % 48 ≠ 4 ∧ m % 48 ≠ 10 ∧ m % 48 ≠ 14 ∧
    m % 48 ≠ 24 ∧ m % 48 ≠ 34 ∧ m % 48 ≠ 38 ∧ m % 48 ≠ 44))

/-- Finite set of partitions of $n$ counted by $c(n)$. -/
def cPartitions (n : ℕ) : Finset n.Partition := Nat.Partition.restricted n IsAllowedC
theorem cPartitions_def (n : ℕ) : cPartitions n = Nat.Partition.restricted n IsAllowedC := rfl
@[simp] theorem mem_cPartitions {n : ℕ} {p : n.Partition} :
    p ∈ cPartitions n ↔ ∀ m ∈ p.parts, IsAllowedC m := by
  simp [cPartitions_def, Nat.Partition.restricted]

/-- The restricted partition function $c(n)$. -/
def cCount (n : ℕ) : ℕ := #(cPartitions n)
theorem cCount_def (n : ℕ) : cCount n = #(cPartitions n) := rfl
@[simp] theorem cCount_zero : cCount 0 = 1 := by
  simp [cCount_def, cPartitions_def, Nat.Partition.restricted, Finset.univ_unique]

/-- Ordinary generating series $\sum_{n \ge 0} c(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def cSeries (R : Type*) [CommRing R] : R⟦X⟧ := PowerSeries.mk fun n ↦ (cCount n : R)
theorem cSeries_def (R : Type*) [CommRing R] :
    cSeries R = PowerSeries.mk fun n ↦ (cCount n : R) := rfl
@[simp] theorem coeff_cSeries (R : Type*) [CommRing R] (n : ℕ) :
    (cSeries R).coeff n = (cCount n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_cSeries (R : Type*) [CommRing R] :
    (cSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_cSeries, cCount_zero, Nat.cast_one]
@[simp] theorem map_cSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (cSeries R) = cSeries S := by ext n; simp

/-- Finite set of partitions of $n$ counted by $d(n)$. -/
def dPartitions (n : ℕ) : Finset n.Partition := Nat.Partition.restricted n IsAllowedD
theorem dPartitions_def (n : ℕ) : dPartitions n = Nat.Partition.restricted n IsAllowedD := rfl
@[simp] theorem mem_dPartitions {n : ℕ} {p : n.Partition} :
    p ∈ dPartitions n ↔ ∀ m ∈ p.parts, IsAllowedD m := by
  simp [dPartitions_def, Nat.Partition.restricted]

/-- The restricted partition function $d(n)$. -/
def dCount (n : ℕ) : ℕ := #(dPartitions n)
theorem dCount_def (n : ℕ) : dCount n = #(dPartitions n) := rfl
@[simp] theorem dCount_zero : dCount 0 = 1 := by
  simp [dCount_def, dPartitions_def, Nat.Partition.restricted, Finset.univ_unique]

/-- Zero-extension of $d$ from $\mathbb{N}$ to $\mathbb{Z}$. -/
def dInt (z : ℤ) : ℕ := Int.extendZero dCount z
theorem dInt_def (z : ℤ) : dInt z = Int.extendZero dCount z := rfl
@[simp] theorem dInt_natCast (n : ℕ) : dInt (n : ℤ) = dCount n := Int.extendZero_natCast dCount n
@[simp] theorem dInt_zero : dInt 0 = 1 := by simpa using dInt_natCast 0
@[simp] theorem dInt_of_neg {z : ℤ} (hz : z < 0) : dInt z = 0 := Int.extendZero_of_neg dCount hz
/-- For $0 \le z$, `dInt z = dCount z.toNat`. -/
theorem dInt_of_nonneg {z : ℤ} (hz : 0 ≤ z) : dInt z = dCount z.toNat :=
  Int.extendZero_of_nonneg dCount hz

/-- Ordinary generating series $\sum_{n \ge 0} d(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def dSeries (R : Type*) [CommRing R] : R⟦X⟧ := PowerSeries.mk fun n ↦ (dCount n : R)
theorem dSeries_def (R : Type*) [CommRing R] :
    dSeries R = PowerSeries.mk fun n ↦ (dCount n : R) := rfl
@[simp] theorem coeff_dSeries (R : Type*) [CommRing R] (n : ℕ) :
    (dSeries R).coeff n = (dCount n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_dSeries (R : Type*) [CommRing R] :
    (dSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_dSeries, dCount_zero, Nat.cast_one]
@[simp] theorem map_dSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (dSeries R) = dSeries S := by ext n; simp

/-! ### 6. Even-Part Parity Splittings $b_{6,ee}(n)$ and $b_{6,eo}(n)$ -/

/-- The finite set of $6$-regular partitions of $n$ having an even number of even parts. -/
def b6eePartitions (n : ℕ) : Finset n.Partition :=
  (regularPartitions 6 n).filter fun p ↦ Even (p.parts.filter Even).card
theorem b6eePartitions_def (n : ℕ) :
    b6eePartitions n = (regularPartitions 6 n).filter fun p ↦ Even (p.parts.filter Even).card := rfl
@[simp] theorem mem_b6eePartitions {n : ℕ} {p : n.Partition} :
    p ∈ b6eePartitions n ↔ (∀ m ∈ p.parts, ¬ 6 ∣ m) ∧ Even (p.parts.filter Even).card := by
  simp [b6eePartitions_def]

/-- The finite set of $6$-regular partitions of $n$ having an odd number of even parts. -/
def b6eoPartitions (n : ℕ) : Finset n.Partition :=
  (regularPartitions 6 n).filter fun p ↦ Odd (p.parts.filter Even).card
theorem b6eoPartitions_def (n : ℕ) :
    b6eoPartitions n = (regularPartitions 6 n).filter fun p ↦ Odd (p.parts.filter Even).card := rfl
@[simp] theorem mem_b6eoPartitions {n : ℕ} {p : n.Partition} :
    p ∈ b6eoPartitions n ↔ (∀ m ∈ p.parts, ¬ 6 ∣ m) ∧ Odd (p.parts.filter Even).card := by
  simp [b6eoPartitions_def]

/-- The number $b_{6,ee}(n)$ of $6$-regular partitions of $n$ with an even number of even parts. -/
def b6ee (n : ℕ) : ℕ := #(b6eePartitions n)
theorem b6ee_def (n : ℕ) : b6ee n = #(b6eePartitions n) := rfl
@[simp] theorem b6ee_zero : b6ee 0 = 1 := by
  simp [b6ee_def, b6eePartitions_def, regularPartitions_def, Nat.Partition.restricted,
    Finset.univ_unique]

/-- The number $b_{6,eo}(n)$ of $6$-regular partitions of $n$ with an odd number of even parts. -/
def b6eo (n : ℕ) : ℕ := #(b6eoPartitions n)
theorem b6eo_def (n : ℕ) : b6eo n = #(b6eoPartitions n) := rfl
@[simp] theorem b6eo_zero : b6eo 0 = 0 := by simp [b6eo_def, b6eoPartitions_def]

/-- $b_6(n) = b_{6,ee}(n) + b_{6,eo}(n)$. -/
theorem b6_eq_b6ee_add_b6eo (n : ℕ) : b6 n = b6ee n + b6eo n := by
  rw [b6_def, bRegular_def, b6ee_def, b6eo_def, b6eePartitions_def, b6eoPartitions_def]
  have hflt : ((regularPartitions 6 n).filter fun p ↦ Odd (p.parts.filter Even).card) =
      (regularPartitions 6 n).filter fun p ↦ ¬ Even (p.parts.filter Even).card :=
    Finset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd.symm
  rw [hflt, Finset.card_filter_add_card_filter_not]

private lemma sum_mod_two_of_forall_even {s : Multiset ℕ} (hs : ∀ x ∈ s, Even x) :
    s.sum % 2 = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    have ha := Nat.even_iff.mp (hs a (Multiset.mem_cons_self a s))
    have hs' := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons]; omega

private lemma sum_mod_two_of_forall_odd {s : Multiset ℕ} (hs : ∀ x ∈ s, Odd x) :
    s.sum % 2 = s.card % 2 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    have ha := Nat.odd_iff.mp (hs a (Multiset.mem_cons_self a s))
    have hs' := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, Multiset.card_cons]; omega

/-- In every partition $p$ of $n$, the number of odd parts has the same parity as $n$. -/
theorem card_filter_odd_parts_mod_two {n : ℕ} (p : n.Partition) :
    (p.parts.filter Odd).card % 2 = n % 2 := by
  have hsplit : p.parts = p.parts.filter Even + p.parts.filter Odd := by
    conv_lhs => rw [← Multiset.filter_add_not Even p.parts]
    congr 1; exact Multiset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd
  have hsum : (p.parts.filter Even).sum + (p.parts.filter Odd).sum = n := by
    rw [← Multiset.sum_add, ← hsplit, p.parts_sum]
  have he := sum_mod_two_of_forall_even (s := p.parts.filter Even)
    fun _ hx ↦ (Multiset.mem_filter.mp hx).2
  have ho := sum_mod_two_of_forall_odd (s := p.parts.filter Odd)
    fun _ hx ↦ (Multiset.mem_filter.mp hx).2
  omega

/-- Parity bridge relating $b_{6,ee}(n)$ to $b_{6,e}(n)$ and $b_{6,o}(n)$. -/
theorem b6ee_eq_ite (n : ℕ) : b6ee n = if Even n then b6e n else b6o n := by
  have hcard : ∀ p : n.Partition,
      p.parts.card = (p.parts.filter Even).card + (p.parts.filter Odd).card := fun p ↦ by
    conv_lhs => rw [← Multiset.filter_add_not Even p.parts]
    rw [Multiset.card_add]; congr 2; exact Multiset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd
  split_ifs with hn
  · rw [b6ee_def, b6e_def, b6eePartitions_def, b6ePartitions_def]
    congr 1; refine Finset.filter_congr fun p _ ↦ ?_
    have hn0 := Nat.even_iff.mp hn; have hodd := card_filter_odd_parts_mod_two p
    have hc := hcard p; rw [Nat.even_iff, Nat.even_iff]; omega
  · rw [b6ee_def, b6o_def, b6eePartitions_def, b6oPartitions_def]
    congr 1; refine Finset.filter_congr fun p _ ↦ ?_
    have hn1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn)
    have hodd := card_filter_odd_parts_mod_two p; have hc := hcard p
    rw [Nat.even_iff, Nat.odd_iff]; omega

/-- Parity bridge relating $b_{6,eo}(n)$ to $b_{6,o}(n)$ and $b_{6,e}(n)$. -/
theorem b6eo_eq_ite (n : ℕ) : b6eo n = if Even n then b6o n else b6e n := by
  have h1 := b6_eq_b6e_add_b6o n; have h2 := b6_eq_b6ee_add_b6eo n
  rw [b6ee_eq_ite] at h2; split_ifs at h2 ⊢ <;> omega

/-- Concrete check $b_{6,ee}(7) = 8$. -/
theorem b6ee_seven : b6ee 7 = 8 := by
  have h7 : ¬ Even 7 := by decide
  rw [b6ee_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h h7, b6o_seven]

/-- Concrete check $b_{6,eo}(7) = 6$. -/
theorem b6eo_seven : b6eo 7 = 6 := by
  have h7 : ¬ Even 7 := by decide
  rw [b6eo_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h h7, b6e_seven]

/-! ### 7. Auxiliary Sequences, Truncated-Pentagonal Statistics, and $\mathrm{mex}_{2,2}$ -/

/-- The modular residue $\alpha_p = (5 (p^2 - 1) / 24) \bmod p$. -/
def alphaPrime (p : ℕ) : ℕ := (5 * (p ^ 2 - 1) / 24) % p
theorem alphaPrime_def (p : ℕ) : alphaPrime p = (5 * (p ^ 2 - 1) / 24) % p := rfl

/-- For every prime $p \ge 5$, $24 \mid p^2 - 1$. -/
theorem twenty_four_dvd_prime_sq_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    24 ∣ p ^ 2 - 1 := by
  have h2 : ¬ 2 ∣ p := fun hd ↦ by rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := fun hd ↦ by rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3
  have hr : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
      p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hdiv : p = 24 * (p / 24) + p % 24 := (Nat.div_add_mod p 24).symm
  set q := p / 24
  rcases hr with h | h | h | h | h | h | h | h
  · exact ⟨24 * q ^ 2 + 2 * q, by zify [hp1]; rw [hdiv, h]; push_cast; ring⟩
  · exact ⟨24 * q ^ 2 + 10 * q + 1, by zify [hp1]; rw [hdiv, h]; push_cast; ring⟩
  · exact ⟨24 * q ^ 2 + 14 * q + 2, by zify [hp1]; rw [hdiv, h]; push_cast; ring⟩
  · exact ⟨24 * q ^ 2 + 22 * q + 5, by zify [hp1]; rw [hdiv, h]; push_cast; ring⟩
  · exact ⟨24 * q ^ 2 + 26 * q + 7, by zify [hp1]; rw [hdiv, h]; push_cast; ring⟩
  · exact ⟨24 * q ^ 2 + 34 * q + 12, by zify [hp1]; rw [hdiv, h]; push_cast; ring⟩
  · exact ⟨24 * q ^ 2 + 38 * q + 15, by zify [hp1]; rw [hdiv, h]; push_cast; ring⟩
  · exact ⟨24 * q ^ 2 + 46 * q + 22, by zify [hp1]; rw [hdiv, h]; push_cast; ring⟩

/-- Equivalent floor formulation $\alpha_p = \lfloor 5 p^2 / 24 \rfloor \bmod p$ for primes
$p \ge 5$. -/
theorem alphaPrime_eq_floor_mod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    alphaPrime p = (5 * p ^ 2 / 24) % p := by
  obtain ⟨m, hm⟩ := twenty_four_dvd_prime_sq_sub_one hp hp5
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hp2 : p ^ 2 = 24 * m + 1 := by omega
  rw [alphaPrime_def, hm, hp2]; congr 1; omega

/-- Congruence characterization $24 \alpha_p + 5 \equiv 0 \pmod{p}$ for primes $p \ge 5$. -/
theorem twenty_four_mul_alphaPrime_add_five_mod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (24 * alphaPrime p + 5) % p = 0 := by
  obtain ⟨m, hm⟩ := twenty_four_dvd_prime_sq_sub_one hp hp5
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hp2 : 24 * m + 1 = p ^ 2 := by omega
  have hdiv : 5 * (p ^ 2 - 1) / 24 = 5 * m := by rw [hm]; omega
  calc
    (24 * alphaPrime p + 5) % p
      = (24 * (5 * m) + 5) % p := by
          rw [alphaPrime_def, hdiv, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
    _ = 5 * p ^ 2 % p := by rw [show 24 * (5 * m) + 5 = 5 * (24 * m + 1) by ring, hp2]
    _ = 0 := by rw [sq, ← mul_assoc, Nat.mul_mod_left]

/-- Predicate characterizing partitions counted by the Andrews--Merca function $M_k(n)$. -/
def IsMkPartition (k : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  (∀ m, 1 ≤ m → m < k → m ∈ p.parts) ∧ k ∉ p.parts ∧
    (p.parts.filter (· < k)).card < (p.parts.filter (k < ·)).card

/-- Decidability of `IsMkPartition`. -/
instance instDecidablePredIsMkPartition (k n : ℕ) : DecidablePred (IsMkPartition k (n := n)) :=
  fun p ↦ decidable_of_iff
    (((List.range k).all fun m ↦ decide (1 ≤ m → m ∈ p.parts)) = true ∧ k ∉ p.parts ∧
      (p.parts.filter (· < k)).card < (p.parts.filter (k < ·)).card)
    (by
      simp only [IsMkPartition, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun m hm1 hmk ↦ h1 m hmk hm1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨fun m hmk hm1 ↦ h1 m hm1 hmk, h2, h3⟩⟩)

/-- Finite set of partitions of $n$ counted by $M_k(n)$. -/
def mkPartitions (k n : ℕ) : Finset n.Partition := Finset.univ.filter (IsMkPartition k)
theorem mkPartitions_def (k n : ℕ) : mkPartitions k n = Finset.univ.filter (IsMkPartition k) := rfl
@[simp] theorem mem_mkPartitions {k n : ℕ} {p : n.Partition} :
    p ∈ mkPartitions k n ↔
      (∀ m, 1 ≤ m → m < k → m ∈ p.parts) ∧ k ∉ p.parts ∧
        (p.parts.filter (· < k)).card < (p.parts.filter (k < ·)).card := by
  simp [mkPartitions_def, IsMkPartition]

/-- The Andrews--Merca partition statistic $M_k(n)$. -/
def mCount (k n : ℕ) : ℕ := #(mkPartitions k n)
theorem mCount_def (k n : ℕ) : mCount k n = #(mkPartitions k n) := rfl

/-- Zero-extension of $M_k$ from $\mathbb{N}$ to $\mathbb{Z}$. -/
def mInt (k : ℕ) (z : ℤ) : ℕ := Int.extendZero (mCount k) z
theorem mInt_def (k : ℕ) (z : ℤ) : mInt k z = Int.extendZero (mCount k) z := rfl
@[simp] theorem mInt_natCast (k n : ℕ) : mInt k (n : ℤ) = mCount k n :=
  Int.extendZero_natCast (mCount k) n
@[simp] theorem mInt_zero (k : ℕ) : mInt k 0 = mCount k 0 := by simpa using mInt_natCast k 0
@[simp] theorem mInt_of_neg (k : ℕ) {z : ℤ} (hz : z < 0) : mInt k z = 0 :=
  Int.extendZero_of_neg (mCount k) hz
/-- For $0 \le z$, `mInt k z = mCount k z.toNat`. -/
theorem mInt_of_nonneg (k : ℕ) {z : ℤ} (hz : 0 ≤ z) : mInt k z = mCount k z.toNat :=
  Int.extendZero_of_nonneg (mCount k) hz

/-- Predicate characterizing partitions counted by the Xia--Zhao function $\widetilde{P}_k(n)$. -/
def IsPTildePartition (k : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  (∀ m, 1 ≤ m → m ≤ k → m ∈ p.parts) ∧
    ∃ a ∈ p.parts, k < a ∧ (∀ b ∈ p.parts, k < b → a ≤ b) ∧ k + 1 ≤ p.parts.count a

/-- Decidability of `IsPTildePartition`. -/
instance instDecidablePredIsPTildePartition (k n : ℕ) :
    DecidablePred (IsPTildePartition k (n := n)) :=
  fun p ↦ decidable_of_iff
    (((List.range (k + 1)).all fun m ↦ decide (1 ≤ m → m ∈ p.parts)) = true ∧
      ((List.range (n + 1)).any fun a ↦
        decide (a ∈ p.parts ∧ k < a ∧
          ((List.range (n + 1)).all fun b ↦ decide (b ∈ p.parts → k < b → a ≤ b)) = true ∧
          k + 1 ≤ p.parts.count a)) = true)
    (by
      simp only [IsPTildePartition, List.all_eq_true, List.any_eq_true, List.mem_range,
        decide_eq_true_eq]
      refine and_congr
        ⟨fun h m hm1 hmk ↦ h m (Nat.lt_succ_of_le hmk) hm1,
         fun h m hmk hm1 ↦ h m hm1 (Nat.lt_succ_iff.mp hmk)⟩
        ⟨fun ⟨a, _, ha, hka, hmin, hcnt⟩ ↦
          ⟨a, ha, hka, fun b hb hkb ↦ hmin b (Nat.lt_succ_of_le (p.le_of_mem_parts hb)) hb hkb,
            hcnt⟩,
         fun ⟨a, ha, hka, hmin, hcnt⟩ ↦
          ⟨a, Nat.lt_succ_of_le (p.le_of_mem_parts ha), ha, hka,
            fun b _ hb hkb ↦ hmin b hb hkb, hcnt⟩⟩)

/-- Finite set of partitions of $n$ counted by $\widetilde{P}_k(n)$. -/
def pTildePartitions (k n : ℕ) : Finset n.Partition := Finset.univ.filter (IsPTildePartition k)
theorem pTildePartitions_def (k n : ℕ) :
    pTildePartitions k n = Finset.univ.filter (IsPTildePartition k) := rfl
@[simp] theorem mem_pTildePartitions {k n : ℕ} {p : n.Partition} :
    p ∈ pTildePartitions k n ↔
      (∀ m, 1 ≤ m → m ≤ k → m ∈ p.parts) ∧
        ∃ a ∈ p.parts, k < a ∧ (∀ b ∈ p.parts, k < b → a ≤ b) ∧ k + 1 ≤ p.parts.count a := by
  simp [pTildePartitions_def, IsPTildePartition]

/-- The Xia--Zhao partition statistic $\widetilde{P}_k(n)$. -/
def pTildeCount (k n : ℕ) : ℕ := #(pTildePartitions k n)
theorem pTildeCount_def (k n : ℕ) : pTildeCount k n = #(pTildePartitions k n) := rfl

/-- Zero-extension of $\widetilde{P}_k$ from $\mathbb{N}$ to $\mathbb{Z}$. -/
def pTildeInt (k : ℕ) (z : ℤ) : ℕ := Int.extendZero (pTildeCount k) z
theorem pTildeInt_def (k : ℕ) (z : ℤ) : pTildeInt k z = Int.extendZero (pTildeCount k) z := rfl
@[simp] theorem pTildeInt_natCast (k n : ℕ) : pTildeInt k (n : ℤ) = pTildeCount k n :=
  Int.extendZero_natCast (pTildeCount k) n
@[simp] theorem pTildeInt_zero (k : ℕ) : pTildeInt k 0 = pTildeCount k 0 := by
  simpa using pTildeInt_natCast k 0
@[simp] theorem pTildeInt_of_neg (k : ℕ) {z : ℤ} (hz : z < 0) : pTildeInt k z = 0 :=
  Int.extendZero_of_neg (pTildeCount k) hz
/-- For $0 \le z$, `pTildeInt k z = pTildeCount k z.toNat`. -/
theorem pTildeInt_of_nonneg (k : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    pTildeInt k z = pTildeCount k z.toNat :=
  Int.extendZero_of_nonneg (pTildeCount k) hz

private lemma multiset_eq_replicate_one_add_two {s : Multiset ℕ} (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ 2) :
    s = Multiset.replicate (s.count 1) 1 + Multiset.replicate (s.count 2) 2 := by
  ext m; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · by_cases hm2 : m = 2
    · subst hm2; simp
    · simp only [Ne.symm hm1, Ne.symm hm2, ↓reduceIte, add_zero]
      exact Multiset.count_eq_zero.mpr fun hm ↦ by have := hs m hm; omega

/-- Algebraic verification of $M_3(18) = 3$: $(5, 5, 5, 2, 1)$, $(6, 5, 4, 2, 1)$, and
$(7, 4, 4, 2, 1)$. -/
theorem mCount_three_eighteen : mCount 3 18 = 3 := by
  let p₁ : Nat.Partition 18 := Nat.Partition.ofSums 18 {5, 5, 5, 2, 1} (by decide)
  let p₂ : Nat.Partition 18 := Nat.Partition.ofSums 18 {6, 5, 4, 2, 1} (by decide)
  let p₃ : Nat.Partition 18 := Nat.Partition.ofSums 18 {7, 4, 4, 2, 1} (by decide)
  have hp₁ : p₁.parts = {5, 5, 5, 2, 1} := by simp [p₁, Multiset.filter_eq_self]
  have hp₂ : p₂.parts = {6, 5, 4, 2, 1} := by simp [p₂, Multiset.filter_eq_self]
  have hp₃ : p₃.parts = {7, 4, 4, 2, 1} := by simp [p₃, Multiset.filter_eq_self]
  have heq : mkPartitions 3 18 = {p₁, p₂, p₃} := by
    ext p; simp only [mem_mkPartitions, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlow, h3, hcard⟩
      set S := p.parts.filter (· < 3); set L := p.parts.filter (3 < ·)
      have hsplit : p.parts = S + L := by
        conv_lhs => rw [← Multiset.filter_add_not (· < 3) p.parts]
        congr 1; refine Multiset.filter_congr fun x hx ↦ ?_
        have : x ≠ 3 := fun h ↦ h3 (h ▸ hx); omega
      have hS_eq := multiset_eq_replicate_one_add_two (s := S) fun x hx ↦ by
        obtain ⟨hxp, hx3⟩ := Multiset.mem_filter.mp hx; exact ⟨p.parts_pos hxp, by omega⟩
      have hc1 : 1 ≤ S.count 1 := Multiset.one_le_count_iff_mem.mpr
        (Multiset.mem_filter.mpr ⟨hlow 1 le_rfl (by decide), by decide⟩)
      have hc2 : 1 ≤ S.count 2 := Multiset.one_le_count_iff_mem.mpr
        (Multiset.mem_filter.mpr ⟨hlow 2 (by decide) (by decide), by decide⟩)
      have hScard : S.card = S.count 1 + S.count 2 := by conv_lhs => rw [hS_eq]; simp
      have hSsum : S.sum = S.count 1 + 2 * S.count 2 := by
        conv_lhs => rw [hS_eq]; simp [mul_comm]
      have hLge : 4 * L.card ≤ L.sum := by
        simpa [mul_comm] using L.card_nsmul_le_sum (a := 4) fun x hx ↦ by
          have := (Multiset.mem_filter.mp hx).2; omega
      have htot : S.sum + L.sum = 18 := by rw [← Multiset.sum_add, ← hsplit, p.parts_sum]
      have hcounts : S.count 1 = 1 ∧ S.count 2 = 1 ∧ L.card = 3 ∧ L.sum = 15 := by omega
      have hS_val : S = {2, 1} := by rw [hS_eq, hcounts.1, hcounts.2.1]; decide
      set l := L.sort (· ≥ ·)
      have hlen : l.length = 3 := by rw [Multiset.length_sort, hcounts.2.2.1]
      obtain ⟨a, b, c, hl⟩ : ∃ a b c, l = [a, b, c] := by
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
        · simp only [List.length_nil] at hlen; omega
        · simp only [List.length_cons, List.length_nil] at hlen; omega
        · simp only [List.length_cons, List.length_nil] at hlen; omega
        · exact ⟨a, b, c, rfl⟩
        · simp only [List.length_cons] at hlen; omega
      have hsort : (↑l : Multiset ℕ) = L := Multiset.sort_eq (r := (· ≥ ·)) L
      have hlsum : a + b + c = 15 := by
        have hs := congrArg Multiset.sum hsort; rw [hl, hcounts.2.2.2] at hs
        simpa [add_assoc] using hs
      have hpair : List.Pairwise (· ≥ ·) l := Multiset.pairwise_sort L (· ≥ ·)
      rw [hl] at hpair
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, ge_iff_le] at hpair
      have hc4 : 4 ≤ c := by
        have hcmem : c ∈ L := by rw [← hsort, hl]; simp
        have := (Multiset.mem_filter.mp hcmem).2; omega
      have habc : (a = 5 ∧ b = 5 ∧ c = 5) ∨ (a = 6 ∧ b = 5 ∧ c = 4) ∨
          (a = 7 ∧ b = 4 ∧ c = 4) := by omega
      rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · left; ext1; rw [hsplit, hS_val, ← hsort, hl, hp₁]; decide
      · right; left; ext1; rw [hsplit, hS_val, ← hsort, hl, hp₂]; decide
      · right; right; ext1; rw [hsplit, hS_val, ← hsort, hl, hp₃]; decide
    · have check1 : ∀ m, 1 ≤ m → m < 3 → m = 1 ∨ m = 2 := by omega
      rintro (rfl | rfl | rfl) <;> [rw [hp₁]; rw [hp₂]; rw [hp₃]] <;>
        exact ⟨fun m h1 h2 ↦ by rcases check1 m h1 h2 with rfl | rfl <;> decide,
          by decide, by decide⟩
  rw [mCount_def, heq]
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun q : Nat.Partition 18 ↦ q.parts.count 6) h
    rw [hp₁, hp₂] at this; revert this; decide
  have h13 : p₁ ≠ p₃ := fun h ↦ by
    have := congrArg (fun q : Nat.Partition 18 ↦ q.parts.count 7) h
    rw [hp₁, hp₃] at this; revert this; decide
  have h23 : p₂ ≠ p₃ := fun h ↦ by
    have := congrArg (fun q : Nat.Partition 18 ↦ q.parts.count 7) h
    rw [hp₂, hp₃] at this; revert this; decide
  simp [h12, h13, h23]

/-- Algebraic verification of $\widetilde{P}_2(17) = 9$. -/
theorem pTildeCount_two_seventeen : pTildeCount 2 17 = 9 := by
  let q₁ : Nat.Partition 17 := Nat.Partition.ofSums 17 {5, 3, 3, 3, 2, 1} (by decide)
  let q₂ : Nat.Partition 17 := Nat.Partition.ofSums 17 {4, 4, 4, 2, 2, 1} (by decide)
  let q₃ : Nat.Partition 17 := Nat.Partition.ofSums 17 {4, 4, 4, 2, 1, 1, 1} (by decide)
  let q₄ : Nat.Partition 17 := Nat.Partition.ofSums 17 {4, 3, 3, 3, 2, 1, 1} (by decide)
  let q₅ : Nat.Partition 17 := Nat.Partition.ofSums 17 {3, 3, 3, 3, 2, 2, 1} (by decide)
  let q₆ : Nat.Partition 17 := Nat.Partition.ofSums 17 {3, 3, 3, 3, 2, 1, 1, 1} (by decide)
  let q₇ : Nat.Partition 17 := Nat.Partition.ofSums 17 {3, 3, 3, 2, 2, 2, 1, 1} (by decide)
  let q₈ : Nat.Partition 17 := Nat.Partition.ofSums 17 {3, 3, 3, 2, 2, 1, 1, 1, 1} (by decide)
  let q₉ : Nat.Partition 17 := Nat.Partition.ofSums 17 {3, 3, 3, 2, 1, 1, 1, 1, 1, 1} (by decide)
  have hq₁ : q₁.parts = {5, 3, 3, 3, 2, 1} := by simp [q₁, Multiset.filter_eq_self]
  have hq₂ : q₂.parts = {4, 4, 4, 2, 2, 1} := by simp [q₂, Multiset.filter_eq_self]
  have hq₃ : q₃.parts = {4, 4, 4, 2, 1, 1, 1} := by simp [q₃, Multiset.filter_eq_self]
  have hq₄ : q₄.parts = {4, 3, 3, 3, 2, 1, 1} := by simp [q₄, Multiset.filter_eq_self]
  have hq₅ : q₅.parts = {3, 3, 3, 3, 2, 2, 1} := by simp [q₅, Multiset.filter_eq_self]
  have hq₆ : q₆.parts = {3, 3, 3, 3, 2, 1, 1, 1} := by simp [q₆, Multiset.filter_eq_self]
  have hq₇ : q₇.parts = {3, 3, 3, 2, 2, 2, 1, 1} := by simp [q₇, Multiset.filter_eq_self]
  have hq₈ : q₈.parts = {3, 3, 3, 2, 2, 1, 1, 1, 1} := by simp [q₈, Multiset.filter_eq_self]
  have hq₉ : q₉.parts = {3, 3, 3, 2, 1, 1, 1, 1, 1, 1} := by simp [q₉, Multiset.filter_eq_self]
  let T : Finset (Nat.Partition 17) := {q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉}
  have heq : pTildePartitions 2 17 = T := by
    ext p; simp only [T, mem_pTildePartitions, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlow, a, _, ha2, hmin, hcnt⟩
      set S := p.parts.filter (· ≤ 2); set L := p.parts.filter (2 < ·)
      have hsplit : p.parts = S + L := by
        conv_lhs => rw [← Multiset.filter_add_not (· ≤ 2) p.parts]
        congr 1; exact Multiset.filter_congr fun _ _ ↦ not_le
      have hS_eq := multiset_eq_replicate_one_add_two (s := S) fun x hx ↦ by
        obtain ⟨hxp, hx2⟩ := Multiset.mem_filter.mp hx; exact ⟨p.parts_pos hxp, hx2⟩
      have hc1 : 1 ≤ S.count 1 := Multiset.one_le_count_iff_mem.mpr
        (Multiset.mem_filter.mpr ⟨hlow 1 le_rfl (by decide), by decide⟩)
      have hc2 : 1 ≤ S.count 2 := Multiset.one_le_count_iff_mem.mpr
        (Multiset.mem_filter.mpr ⟨hlow 2 (by decide) le_rfl, by decide⟩)
      have hSsum : S.sum = S.count 1 + 2 * S.count 2 := by
        conv_lhs => rw [hS_eq]; simp [mul_comm]
      have htot : S.sum + L.sum = 17 := by rw [← Multiset.sum_add, ← hsplit, p.parts_sum]
      have hLa : 3 ≤ L.count a := by rwa [Multiset.count_filter_of_pos ha2]
      obtain ⟨R, hLR⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hLa)
      have hLsum : L.sum = 3 * a + R.sum := by
        rw [hLR, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      have ha34 : a = 3 ∨ a = 4 := by omega
      rcases ha34 with rfl | rfl
      · have hRge : 3 * R.card ≤ R.sum := by
          simpa [mul_comm] using R.card_nsmul_le_sum (a := 3) fun x hx ↦ by
            have hxL : x ∈ L := by rw [hLR]; exact Multiset.mem_add.mpr (Or.inr hx)
            have := (Multiset.mem_filter.mp hxL).2; omega
        have hRcard : R.card = 0 ∨ R.card = 1 := by omega
        rcases hRcard with h0 | h1
        · rw [Multiset.card_eq_zero] at h0; subst h0
          rw [Multiset.sum_zero, add_zero] at hLsum
          have hc12 : (S.count 1 = 2 ∧ S.count 2 = 3) ∨ (S.count 1 = 4 ∧ S.count 2 = 2) ∨
              (S.count 1 = 6 ∧ S.count 2 = 1) := by omega
          rcases hc12 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · right; right; right; right; right; right; left
            ext1; rw [hsplit, hS_eq, h1', h2', hLR, hq₇]; decide
          · right; right; right; right; right; right; right; left
            ext1; rw [hsplit, hS_eq, h1', h2', hLR, hq₈]; decide
          · right; right; right; right; right; right; right; right
            ext1; rw [hsplit, hS_eq, h1', h2', hLR, hq₉]; decide
        · obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp h1; subst hr
          rw [Multiset.sum_singleton] at hLsum
          have hr3 : 3 ≤ r := by
            have hrL : r ∈ L := by rw [hLR]; simp
            have := (Multiset.mem_filter.mp hrL).2; omega
          have hrcases : (r = 5 ∧ S.count 1 = 1 ∧ S.count 2 = 1) ∨
              (r = 4 ∧ S.count 1 = 2 ∧ S.count 2 = 1) ∨
              (r = 3 ∧ S.count 1 = 1 ∧ S.count 2 = 2) ∨
              (r = 3 ∧ S.count 1 = 3 ∧ S.count 2 = 1) := by omega
          rcases hrcases with ⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩ |
              ⟨rfl, h1', h2'⟩
          · left; ext1; rw [hsplit, hS_eq, h1', h2', hLR, hq₁]; decide
          · right; right; right; left; ext1; rw [hsplit, hS_eq, h1', h2', hLR, hq₄]; decide
          · right; right; right; right; left; ext1; rw [hsplit, hS_eq, h1', h2', hLR, hq₅]; decide
          · right; right; right; right; right; left
            ext1; rw [hsplit, hS_eq, h1', h2', hLR, hq₆]; decide
      · have hR0 : R = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
          have hxL : x ∈ L := by rw [hLR]; exact Multiset.mem_add.mpr (Or.inr hx)
          obtain ⟨hxp, hx2⟩ := Multiset.mem_filter.mp hxL
          have := hmin x hxp hx2; have := Multiset.le_sum_of_mem hx; omega
        subst hR0; rw [Multiset.sum_zero, add_zero] at hLsum
        have hc12 : (S.count 1 = 1 ∧ S.count 2 = 2) ∨ (S.count 1 = 3 ∧ S.count 2 = 1) := by omega
        rcases hc12 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · right; left; ext1; rw [hsplit, hS_eq, h1', h2', hLR, hq₂]; decide
        · right; right; left; ext1; rw [hsplit, hS_eq, h1', h2', hLR, hq₃]; decide
    · have check12 : ∀ m, 1 ≤ m → m ≤ 2 → m = 1 ∨ m = 2 := by omega
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · rw [hq₁]; exact ⟨fun m h1 h2 ↦ by rcases check12 m h1 h2 with rfl | rfl <;> decide,
          3, by decide, by decide, by decide, by decide⟩
      · rw [hq₂]; exact ⟨fun m h1 h2 ↦ by rcases check12 m h1 h2 with rfl | rfl <;> decide,
          4, by decide, by decide, by decide, by decide⟩
      · rw [hq₃]; exact ⟨fun m h1 h2 ↦ by rcases check12 m h1 h2 with rfl | rfl <;> decide,
          4, by decide, by decide, by decide, by decide⟩
      · rw [hq₄]; exact ⟨fun m h1 h2 ↦ by rcases check12 m h1 h2 with rfl | rfl <;> decide,
          3, by decide, by decide, by decide, by decide⟩
      · rw [hq₅]; exact ⟨fun m h1 h2 ↦ by rcases check12 m h1 h2 with rfl | rfl <;> decide,
          3, by decide, by decide, by decide, by decide⟩
      · rw [hq₆]; exact ⟨fun m h1 h2 ↦ by rcases check12 m h1 h2 with rfl | rfl <;> decide,
          3, by decide, by decide, by decide, by decide⟩
      · rw [hq₇]; exact ⟨fun m h1 h2 ↦ by rcases check12 m h1 h2 with rfl | rfl <;> decide,
          3, by decide, by decide, by decide, by decide⟩
      · rw [hq₈]; exact ⟨fun m h1 h2 ↦ by rcases check12 m h1 h2 with rfl | rfl <;> decide,
          3, by decide, by decide, by decide, by decide⟩
      · rw [hq₉]; exact ⟨fun m h1 h2 ↦ by rcases check12 m h1 h2 with rfl | rfl <;> decide,
          3, by decide, by decide, by decide, by decide⟩
  rw [pTildeCount_def, heq]
  let sig (p : Nat.Partition 17) : ℕ × ℕ × ℕ × ℕ :=
    (p.parts.count 5, p.parts.count 4, p.parts.count 3, p.parts.count 2)
  have hle : #T ≤ 9 := by
    dsimp only [T]
    iterate 8 refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    simp
  have himg : T.image sig = {(1, 0, 3, 1), (0, 3, 0, 2), (0, 3, 0, 1), (0, 1, 3, 1),
      (0, 0, 4, 2), (0, 0, 4, 1), (0, 0, 3, 3), (0, 0, 3, 2), (0, 0, 3, 1)} := by
    simp only [T, Finset.image_insert, Finset.image_singleton, sig, hq₁, hq₂, hq₃, hq₄, hq₅,
      hq₆, hq₇, hq₈, hq₉]; decide
  have hge : 9 ≤ #T := by
    calc 9 = #(T.image sig) := by rw [himg]; decide
      _ ≤ #T := Finset.card_image_le
  omega

/-- The periodic coefficient sequence $\rho_k = -2$ if $k \equiv 1 \pmod{3}$, and $1$ otherwise. -/
def rho (k : ℤ) : ℤ := Nat.Partition.triangularRho k
theorem rho_def (k : ℤ) : rho k = if k % 3 = 1 then -2 else 1 := Nat.Partition.triangularRho_def k
/-- When $k \equiv 0 \pmod{3}$, $\rho_k = 1$. -/
theorem rho_of_mod_three_eq_zero {k : ℤ} (h : k % 3 = 0) : rho k = 1 := by
  rw [rho_def, h]; decide
/-- When $k \equiv 1 \pmod{3}$, $\rho_k = -2$. -/
theorem rho_of_mod_three_eq_one {k : ℤ} (h : k % 3 = 1) : rho k = -2 :=
  Nat.Partition.triangularRho_eq_neg_two_iff.mpr h
/-- When $k \equiv 2 \pmod{3}$, $\rho_k = 1$. -/
theorem rho_of_mod_three_eq_two {k : ℤ} (h : k % 3 = 2) : rho k = 1 := by
  rw [rho_def, h]; decide
@[simp] theorem rho_zero : rho 0 = 1 := Nat.Partition.triangularRho_zero
@[simp] theorem rho_one : rho 1 = -2 := Nat.Partition.triangularRho_one
@[simp] theorem rho_two : rho 2 = 1 := Nat.Partition.triangularRho_two
@[simp] theorem rho_three_mul (k : ℤ) : rho (3 * k) = 1 := Nat.Partition.triangularRho_three_mul k
@[simp] theorem rho_three_mul_add_one (k : ℤ) : rho (3 * k + 1) = -2 :=
  Nat.Partition.triangularRho_three_mul_add_one k
@[simp] theorem rho_three_mul_add_two (k : ℤ) : rho (3 * k + 2) = 1 :=
  Nat.Partition.triangularRho_three_mul_add_two k

/-- Every value $\rho_k$ is congruent to $1$ modulo $3$. -/
theorem rho_emod_three (k : ℤ) : rho k % 3 = 1 := by rw [rho_def]; split_ifs <;> decide

/-- Predicate stating that $n \in \mathbb{N}$ is a generalized octagonal number $k(3k - 2)$ for
some $k \in \mathbb{Z}$. -/
def IsGeneralizedOctagonal (n : ℕ) : Prop := ∃ k : ℤ, k * (3 * k - 2) = (n : ℤ)
theorem isGeneralizedOctagonal_def (n : ℕ) :
    IsGeneralizedOctagonal n ↔ ∃ k : ℤ, k * (3 * k - 2) = (n : ℤ) := Iff.rfl

/-- Decidability of `IsGeneralizedOctagonal`. -/
instance instDecidablePredIsGeneralizedOctagonal : DecidablePred IsGeneralizedOctagonal :=
  fun n ↦ decidable_of_iff (∃ k ∈ Finset.Icc (-(n : ℤ)) n, k * (3 * k - 2) = (n : ℤ))
    ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦
      ⟨k, Finset.mem_Icc.mpr ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith⟩, hk⟩⟩

/-- Natural-number characterization of generalized octagonal numbers as $m(3m - 2)$ with $m \ge 1$
or $m(3m + 2)$ with $m \in \mathbb{N}$. -/
theorem isGeneralizedOctagonal_iff_nat {n : ℕ} :
    IsGeneralizedOctagonal n ↔
      ∃ m : ℕ, m * (3 * m - 2) = n ∧ 1 ≤ m ∨ m * (3 * m + 2) = n := by
  rw [isGeneralizedOctagonal_def]
  constructor
  · rintro ⟨k, hk⟩
    rcases le_or_gt 1 k with hk1 | hk0
    · refine ⟨k.toNat, Or.inl ⟨?_, by omega⟩⟩
      have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have hsub : ((3 * k.toNat - 2 : ℕ) : ℤ) = 3 * k - 2 := by omega
      exact Nat.cast_injective (R := ℤ) (by rw [Nat.cast_mul, hcast, hsub, hk])
    · refine ⟨(-k).toNat, Or.inr ?_⟩
      have hcast : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      refine Nat.cast_injective (R := ℤ) ?_
      push_cast; rw [hcast]; linarith
  · rintro ⟨m, ⟨rfl, hm1⟩ | rfl⟩
    · refine ⟨(m : ℤ), ?_⟩
      have h2 : 2 ≤ 3 * m := by omega
      rw [Nat.cast_mul, Nat.cast_sub h2]; push_cast; rfl
    · refine ⟨-(m : ℤ), ?_⟩; push_cast; ring

/-- The quadratic map $m \mapsto 3m(3m - 1)$ is injective on $\mathbb{Z}$. -/
theorem alphaArg_injective : Function.Injective fun m : ℤ ↦ 3 * m * (3 * m - 1) := by
  intro a b h
  have hfac : 3 * (a - b) * (3 * (a + b) - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hab | hsum <;> omega

/-- The sequence $\alpha_n$, equal to $(-1)^m$ if $n = 3m(3m - 1)$ ($m \in \mathbb{Z}$) else $0$.
-/
def alphaSeq (n : ℤ) : ℤ := Nat.Partition.sixPentagonalIndicator n
theorem alphaSeq_def (n : ℤ) :
    alphaSeq n = ∑ m ∈ Finset.Icc (-|n|) |n|,
      if n = 3 * m * (3 * m - 1) then (m.negOnePow : ℤ) else 0 :=
  Nat.Partition.sixPentagonalIndicator_def n
@[simp] theorem alphaSeq_eval (m : ℤ) : alphaSeq (3 * m * (3 * m - 1)) = m.negOnePow :=
  Nat.Partition.sixPentagonalIndicator_three_mul m
/-- `alphaSeq n = 0` when $n$ is not of the form $3m(3m - 1)$. -/
theorem alphaSeq_eq_zero_of_forall_ne {n : ℤ} (h : ∀ m : ℤ, n ≠ 3 * m * (3 * m - 1)) :
    alphaSeq n = 0 :=
  Nat.Partition.sixPentagonalIndicator_eq_zero_of_forall_ne h

/-- The generalized octagonal map $m \mapsto m(3m - 2)$ is injective on $\mathbb{Z}$. -/
theorem betaArg_injective : Function.Injective fun m : ℤ ↦ m * (3 * m - 2) := by
  intro a b h
  have hfac : (a - b) * (3 * (a + b) - 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hab | hsum <;> omega

/-- The sequence $\beta_n$, equal to $(-1)^m$ if $n = m(3m - 2)$ ($m \in \mathbb{Z}$) else $0$. -/
def betaSeq (n : ℤ) : ℤ := Nat.Partition.octagonalSignedIndicator n
theorem betaSeq_def (n : ℤ) :
    betaSeq n = ∑ m ∈ Finset.Icc (-|n|) |n|,
      if n = m * (3 * m - 2) then (m.negOnePow : ℤ) else 0 :=
  Nat.Partition.octagonalSignedIndicator_def n
@[simp] theorem betaSeq_eval (m : ℤ) : betaSeq (m * (3 * m - 2)) = m.negOnePow :=
  Nat.Partition.octagonalSignedIndicator_mul_three_mul_sub_two m
/-- `betaSeq n = 0` when $n$ is not of the form $m(3m - 2)$. -/
theorem betaSeq_eq_zero_of_forall_ne {n : ℤ} (h : ∀ m : ℤ, n ≠ m * (3 * m - 2)) :
    betaSeq n = 0 :=
  Nat.Partition.octagonalSignedIndicator_eq_zero_of_forall_ne h

/-- The oblong-number map $m \mapsto m(m + 1)$ is injective on $\mathbb{N}$. -/
theorem gammaArg_injective : Function.Injective fun m : ℕ ↦ m * (m + 1) :=
  (strictMono_nat_of_lt_succ fun m ↦ by nlinarith).injective

/-- The sequence $\gamma_n$, equal to $\rho_m$ if $n = m(m + 1)$ ($m \in \mathbb{N}$) else $0$. -/
def gammaSeq (n : ℕ) : ℤ := Nat.Partition.oblongRhoIndicator n
theorem gammaSeq_def (n : ℕ) :
    gammaSeq n = ∑ m ∈ Finset.Iic n, if n = m * (m + 1) then rho m else 0 :=
  Nat.Partition.oblongRhoIndicator_def n
@[simp] theorem gammaSeq_eval (m : ℕ) : gammaSeq (m * (m + 1)) = rho m :=
  Nat.Partition.oblongRhoIndicator_mul_succ m
/-- `gammaSeq n = 0` when $n$ is not of the form $m(m + 1)$. -/
theorem gammaSeq_eq_zero_of_forall_ne {n : ℕ} (h : ∀ m : ℕ, n ≠ m * (m + 1)) :
    gammaSeq n = 0 :=
  Nat.Partition.oblongRhoIndicator_eq_zero_of_forall_ne h

/-- The Andrews--Newman even minimal excludant $\mathrm{mex}_{2,2}(p)$: the smallest positive even
integer that does not appear as a part of $p$. -/
def mexEven {n : ℕ} (p : n.Partition) : ℕ :=
  2 * Nat.find (⟨n + 1, Nat.succ_pos n, fun h ↦ by have := p.le_of_mem_parts h; omega⟩ :
    ∃ k, 0 < k ∧ 2 * k ∉ p.parts)
theorem mexEven_def {n : ℕ} (p : n.Partition) :
    mexEven p =
      2 * Nat.find (⟨n + 1, Nat.succ_pos n, fun h ↦ by have := p.le_of_mem_parts h; omega⟩ :
        ∃ k, 0 < k ∧ 2 * k ∉ p.parts) := rfl

/-- `mexEven p` is always even. -/
theorem mexEven_even {n : ℕ} (p : n.Partition) : Even (mexEven p) := by
  rw [mexEven_def]; exact even_two_mul _

/-- `mexEven p` is strictly positive. -/
theorem mexEven_pos {n : ℕ} (p : n.Partition) : 0 < mexEven p := by
  rw [mexEven_def]
  have hk := (Nat.find_spec
    (⟨n + 1, Nat.succ_pos n, fun h ↦ by have := p.le_of_mem_parts h; omega⟩ :
      ∃ k, 0 < k ∧ 2 * k ∉ p.parts)).1
  omega

/-- `mexEven p` does not belong to `p.parts`. -/
theorem mexEven_notMem {n : ℕ} (p : n.Partition) : mexEven p ∉ p.parts := by
  rw [mexEven_def]
  exact (Nat.find_spec
    (⟨n + 1, Nat.succ_pos n, fun h ↦ by have := p.le_of_mem_parts h; omega⟩ :
      ∃ k, 0 < k ∧ 2 * k ∉ p.parts)).2

/-- Every positive even integer strictly smaller than `mexEven p` occurs as a part of $p$. -/
theorem mem_of_even_lt_mexEven {n m : ℕ} {p : n.Partition} (he : Even m) (hm0 : 0 < m)
    (hlt : m < mexEven p) : m ∈ p.parts := by
  obtain ⟨k, rfl⟩ := he; rw [mexEven_def] at hlt
  have hmin := Nat.find_min
    (⟨n + 1, Nat.succ_pos n, fun h ↦ by have := p.le_of_mem_parts h; omega⟩ :
      ∃ j, 0 < j ∧ 2 * j ∉ p.parts) (m := k) (by omega)
  rw [show k + k = 2 * k by omega]
  by_contra hnot; exact hmin ⟨by omega, hnot⟩

/-- Exact characterization of `mexEven p = 2 * j`. -/
theorem mexEven_eq_two_mul_iff {n j : ℕ} {p : n.Partition} :
    mexEven p = 2 * j ↔
      0 < j ∧ 2 * j ∉ p.parts ∧ ∀ i, 0 < i → i < j → 2 * i ∈ p.parts := by
  rw [mexEven_def, mul_right_inj' (by decide : 2 ≠ 0), Nat.find_eq_iff]
  refine ⟨fun ⟨⟨hj0, hjnot⟩, hmin⟩ ↦ ⟨hj0, hjnot, fun i hi0 hij ↦ ?_⟩,
    fun ⟨hj0, hjnot, hall⟩ ↦ ⟨⟨hj0, hjnot⟩, fun i hij ⟨hi0, hinot⟩ ↦ hinot (hall i hi0 hij)⟩⟩
  by_contra hinot; exact hmin i hij ⟨hi0, hinot⟩

/-- Threshold characterization: `2 * j < mexEven p` holds iff $2, 4, \dots, 2j$ are parts of $p$.
-/
theorem two_mul_lt_mexEven_iff {n j : ℕ} {p : n.Partition} :
    2 * j < mexEven p ↔ ∀ i, 0 < i → i ≤ j → 2 * i ∈ p.parts := by
  rw [mexEven_def]
  set ex : ∃ k, 0 < k ∧ 2 * k ∉ p.parts :=
    ⟨n + 1, Nat.succ_pos n, fun h ↦ by have := p.le_of_mem_parts h; omega⟩
  rw [show (2 * j < 2 * Nat.find ex ↔ j < Nat.find ex) by omega, Nat.lt_find_iff]
  refine ⟨fun h i hi0 hij ↦ by by_contra hinot; exact h i hij ⟨hi0, hinot⟩,
    fun h i hij ⟨hi0, hinot⟩ ↦ hinot (h i hi0 hij)⟩

/-- The number $pm_{2j}(n)$ of partitions of $n$ with $\mathrm{mex}_{2,2}(p) = 2j$. -/
def pmEven (j n : ℕ) : ℕ := #(Finset.univ.filter fun p : n.Partition ↦ mexEven p = 2 * j)
theorem pmEven_def (j n : ℕ) :
    pmEven j n = #(Finset.univ.filter fun p : n.Partition ↦ mexEven p = 2 * j) := rfl
@[simp] theorem pmEven_zero_left (n : ℕ) : pmEven 0 n = 0 := by
  rw [pmEven_def, mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun p _ ↦ (mexEven_pos p).ne'

/-- The number $pm_{> 2j}(n)$ of partitions of $n$ with $\mathrm{mex}_{2,2}(p) > 2j$. -/
def pmEvenGt (j n : ℕ) : ℕ := #(Finset.univ.filter fun p : n.Partition ↦ 2 * j < mexEven p)
theorem pmEvenGt_def (j n : ℕ) :
    pmEvenGt j n = #(Finset.univ.filter fun p : n.Partition ↦ 2 * j < mexEven p) := rfl
@[simp] theorem pmEvenGt_zero_left (n : ℕ) : pmEvenGt 0 n = partitionCount n := by
  rw [pmEvenGt_def, mul_zero, partitionCount_def]
  have huniv : (Finset.univ.filter fun p : n.Partition ↦ 0 < mexEven p) = Finset.univ := by
    ext p; simp [mexEven_pos p]
  rw [huniv, Finset.card_univ]

/-- Step decomposition $pm_{> 2j}(n) = pm_{2(j + 1)}(n) + pm_{> 2(j + 1)}(n)$. -/
theorem pmEvenGt_eq_add_succ (j n : ℕ) :
    pmEvenGt j n = pmEven (j + 1) n + pmEvenGt (j + 1) n := by
  rw [pmEvenGt_def, pmEven_def, pmEvenGt_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    obtain ⟨k, hk⟩ := mexEven_even p; omega
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; omega

end Papers.arxiv_2302_01253
