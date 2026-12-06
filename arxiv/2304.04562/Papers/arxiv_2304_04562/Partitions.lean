module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Balestrieri, "Degrees of closed
   points on hypersurfaces", arXiv:2304.04562v2, https://arxiv.org/abs/2304.04562v2, DOI:
   https://doi.org/10.1002/mana.202300160. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Partition Combinatorics for Degrees of Closed Points

Formalization of the partition-theoretic definitions and results in Section 3.1 (`L536-582`,
`L616`) and Section 3.3 (`L647-659`) of Francesca Balestrieri, *Degrees of closed points on
hypersurfaces* (`arXiv:2304.04562`), under standard Lean axioms.

## Main declarations

- `nStar`, `existsUnique_nStar`: the unique residue `n* ∈ {1, ..., d - 1}` satisfying
  `n* + n ≡ 0 [MOD d]`.
- `degreeResidueSet`, `mem_degreeResidueSet_of_dvd_add`: the residue progression `S_{d,n}`.
- `IsSubpartition`: non-empty subpartition relation on `Nat.Partition`.
- `add_lt_mul_of_coprime`, `isGreatest_degreeResidueSet`, `max'_degreeResidueSet_eq`:
  characterization of `max S_{d,n} = n * d - n - d` (Lemma 3.3, `\label{eqB}`).
- `muGap`, `extendToMaxPartition`, `isSubpartition_extendToMaxPartition`: subpartition
  extension to the maximal degree `n * d - n - d` (Lemma 3.4, `\label{subpar}`).
- `IsBadPartition`, `IsGoodPartition`, `badPartitions`, `candidateDegrees`: bad and good
  partitions (Definition 3.5, `\label{bad}`) and the explicit candidate degree set `𝔇`.
- `badPartitions_three_two`, `candidateDegrees_three_two`, `badPartitions_three_four`,
  `candidateDegrees_three_four`: concrete partition computations for `(d, n) = (3, 2)` and
  `(3, 4)`.
- `exists_part_coprime_mul_of_prime`, `badPartitions_eq_empty_of_prime`: admissibility when
  `d ≥ 3` and `n` are distinct primes (Lemma 3.9, `\label{admiss}`).
-/

public section

namespace Papers.arxiv_2304_04562

section ResidueProgression

/-- Definition 3.1: for `d, n ≥ 2` with `d ∤ n`, `nStar d n` is the unique residue
`n* ∈ {1, ..., d - 1}` satisfying `n* ≡ -n (mod d)`. -/
def nStar (d n : ℕ) : ℕ :=
  (d - n % d) % d

theorem nStar_def (d n : ℕ) : nStar d n = (d - n % d) % d := by
  rw [nStar]

/-- `nStar d n` is strictly less than `d` whenever `2 ≤ d`. -/
@[simp]
theorem nStar_lt {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : nStar d n < d := by
  rw [nStar_def]
  exact Nat.mod_lt _ (by omega)

/-- `nStar d n ≤ d - 1` whenever `2 ≤ d`. -/
theorem nStar_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : nStar d n ≤ d - 1 := by
  have hlt := nStar_lt hd n
  omega

/-- If `2 ≤ d` and `d ∤ n`, then `1 ≤ nStar d n`. -/
theorem nStar_pos {d n : ℕ} (hd : 2 ≤ d) (hdvd : ¬ d ∣ n) : 1 ≤ nStar d n := by
  rw [nStar_def]
  have hmod_lt : n % d < d := Nat.mod_lt n (by omega)
  have hmod_ne : n % d ≠ 0 := by
    intro h0
    exact hdvd (Nat.dvd_of_mod_eq_zero h0)
  have hsub_pos : 1 ≤ d - n % d := by omega
  have hsub_lt : d - n % d < d := by omega
  rw [Nat.mod_eq_of_lt hsub_lt]
  exact hsub_pos

/-- `d` divides `nStar d n + n` whenever `2 ≤ d`. -/
theorem dvd_nStar_add {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : d ∣ nStar d n + n := by
  rw [nStar_def]
  have hd_pos : 0 < d := by omega
  have hmod_lt : n % d < d := Nat.mod_lt n hd_pos
  by_cases h0 : n % d = 0
  · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
    rw [h0, Nat.sub_zero, Nat.mod_self, zero_add]
    exact hdvd
  · have hsub_lt : d - n % d < d := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    refine ⟨n / d + 1, ?_⟩
    rw [Nat.mul_add, mul_one]
    omega

/-- Uniqueness of `nStar d n` in `Finset.Icc 1 (d - 1)` satisfying `m + n ≡ 0 [MOD d]` when
`2 ≤ d` and `d ∤ n`. -/
theorem existsUnique_nStar {d n : ℕ} (hd : 2 ≤ d) (hdvd : ¬ d ∣ n) :
    ∃! m : ℕ, m ∈ Finset.Icc 1 (d - 1) ∧ m + n ≡ 0 [MOD d] := by
  refine ⟨nStar d n, ?_, ?_⟩
  · refine ⟨Finset.mem_Icc.mpr ⟨nStar_pos hd hdvd, nStar_le hd n⟩, ?_⟩
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_nStar_add hd n)
  · rintro m ⟨hm, hmod⟩
    rw [Finset.mem_Icc] at hm
    have hdvd_m : d ∣ m + n := Nat.modEq_zero_iff_dvd.mp hmod
    have hdvd_diff : (d : ℤ) ∣ (m : ℤ) - (nStar d n : ℤ) := by
      have h1 : (d : ℤ) ∣ (m : ℤ) + (n : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_m
      have h2 : (d : ℤ) ∣ (nStar d n : ℤ) + (n : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_nStar_add hd n)
      have hsub : ((m : ℤ) + n) - ((nStar d n : ℤ) + n) = (m : ℤ) - (nStar d n : ℤ) := by
        omega
      rw [← hsub]
      exact dvd_sub h1 h2
    have h1 : 1 ≤ nStar d n := nStar_pos hd hdvd
    have h2 : nStar d n ≤ d - 1 := nStar_le hd n
    have habs : |(m : ℤ) - (nStar d n : ℤ)| < d := by
      rw [abs_lt]
      omega
    have hz : (m : ℤ) - (nStar d n : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd_diff habs
    omega

/-- The finite progression `S_{d,n} = {n* + j * d : j ≥ 0 and n* + j * d < n * (d - 1)}`. -/
def degreeResidueSet (d n : ℕ) : Finset ℕ :=
  (Finset.range (n * (d - 1))).filter fun u ↦
    u ∈ (Finset.range (u + 1)).image fun j ↦ nStar d n + j * d

theorem degreeResidueSet_def (d n : ℕ) :
    degreeResidueSet d n =
      (Finset.range (n * (d - 1))).filter fun u ↦
        u ∈ (Finset.range (u + 1)).image fun j ↦ nStar d n + j * d := by
  rw [degreeResidueSet]

@[simp]
theorem mem_degreeResidueSet_iff {d n u : ℕ} :
    u ∈ degreeResidueSet d n ↔ (∃ j : ℕ, u = nStar d n + j * d) ∧ u < n * (d - 1) := by
  rw [degreeResidueSet_def, Finset.mem_filter, Finset.mem_range, Finset.mem_image, and_comm]
  refine and_congr_left fun hlt ↦ ?_
  constructor
  · rintro ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hd0 : d = 0
    · subst hd0
      simp at hlt
    · refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      have hj : j ≤ j * d := Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero hd0)
      omega

/-- For `d, n ≥ 2` with `d ∤ n`, `degreeResidueSet d n` is nonempty (containing `nStar d n`). -/
theorem degreeResidueSet_nonempty {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (hdvd : ¬ d ∣ n) :
    (degreeResidueSet d n).Nonempty := by
  refine ⟨nStar d n, mem_degreeResidueSet_iff.mpr ⟨⟨0, by omega⟩, ?_⟩⟩
  have hpos := nStar_pos hd hdvd
  have hlt : nStar d n ≤ d - 1 := nStar_le hd n
  have hmul : d - 1 < n * (d - 1) := by
    have h1 : 0 < d - 1 := by omega
    nlinarith
  omega

/-- Every element of `degreeResidueSet d n` is positive when `2 ≤ d` and `d ∤ n`. -/
theorem pos_of_mem_degreeResidueSet {d n u : ℕ} (hd : 2 ≤ d) (hdvd : ¬ d ∣ n)
    (hu : u ∈ degreeResidueSet d n) : 0 < u := by
  rcases mem_degreeResidueSet_iff.mp hu with ⟨⟨j, rfl⟩, _⟩
  have hpos := nStar_pos hd hdvd
  omega

/-- Every element `u ∈ degreeResidueSet d n` satisfies `d ∣ u + n`. -/
theorem dvd_add_of_mem_degreeResidueSet {d n u : ℕ} (hd : 2 ≤ d)
    (hu : u ∈ degreeResidueSet d n) : d ∣ u + n := by
  rcases mem_degreeResidueSet_iff.mp hu with ⟨⟨j, rfl⟩, _⟩
  have h1 : d ∣ nStar d n + n := dvd_nStar_add hd n
  have h2 : nStar d n + j * d + n = (nStar d n + n) + j * d := by omega
  rw [h2]
  exact dvd_add h1 ⟨j, Nat.mul_comm j d⟩

/-- Characterization of membership in `degreeResidueSet d n` via `u < n * (d - 1)` and
`d ∣ u + n` (valid for `2 ≤ d`). -/
theorem mem_degreeResidueSet_of_dvd_add {d n u : ℕ} (hd : 2 ≤ d)
    (hu_lt : u < n * (d - 1)) (hdvd_add : d ∣ u + n) :
    u ∈ degreeResidueSet d n := by
  rw [mem_degreeResidueSet_iff]
  refine ⟨?_, hu_lt⟩
  have hge : nStar d n ≤ u := by
    by_contra hlt
    push Not at hlt
    have hdvd_diff : d ∣ nStar d n - u := by
      have h1 : (d : ℤ) ∣ (nStar d n : ℤ) + (n : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_nStar_add hd n)
      have h2 : (d : ℤ) ∣ (u : ℤ) + (n : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_add
      have hsub : ((nStar d n : ℤ) + n) - ((u : ℤ) + n) = ((nStar d n - u : ℕ) : ℤ) := by
        omega
      rw [← Int.natCast_dvd_natCast, ← hsub]
      exact dvd_sub h1 h2
    have hpos_diff : 0 < nStar d n - u := by omega
    have hlt_diff : nStar d n - u < d := by
      have hle := nStar_le hd n
      omega
    exact absurd (Nat.le_of_dvd hpos_diff hdvd_diff) (by omega)
  have hdvd_diff : d ∣ u - nStar d n := by
    have h1 : (d : ℤ) ∣ (u : ℤ) + (n : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_add
    have h2 : (d : ℤ) ∣ (nStar d n : ℤ) + (n : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_nStar_add hd n)
    have hsub : ((u : ℤ) + n) - ((nStar d n : ℤ) + n) = ((u - nStar d n : ℕ) : ℤ) := by
      omega
    rw [← Int.natCast_dvd_natCast, ← hsub]
    exact dvd_sub h1 h2
  obtain ⟨j, hj⟩ := hdvd_diff
  refine ⟨j, ?_⟩
  have hmul : d * j = j * d := Nat.mul_comm d j
  omega

end ResidueProgression

section Subpartitions

/-- Every partition of a positive natural number has a nonempty multiset of parts. -/
theorem parts_nonempty_of_pos {u : ℕ} (hu : 0 < u) (P : Nat.Partition u) : P.parts ≠ 0 := by
  intro h0
  have hs := P.parts_sum
  rw [h0, Multiset.sum_zero] at hs
  omega

/-- A partition `Q` of `u` is a subpartition of a partition `P` of `v` if `Q.parts` is a
non-empty submultiset of `P.parts`. -/
def IsSubpartition {u v : ℕ} (Q : Nat.Partition u) (P : Nat.Partition v) : Prop :=
  Q.parts ≠ 0 ∧ Q.parts ≤ P.parts

theorem isSubpartition_def {u v : ℕ} (Q : Nat.Partition u) (P : Nat.Partition v) :
    IsSubpartition Q P = (Q.parts ≠ 0 ∧ Q.parts ≤ P.parts) := by
  rw [IsSubpartition]

@[simp]
theorem isSubpartition_iff {u v : ℕ} (Q : Nat.Partition u) (P : Nat.Partition v) :
    IsSubpartition Q P ↔ Q.parts ≠ 0 ∧ Q.parts ≤ P.parts := by
  rw [isSubpartition_def]

end Subpartitions

section MaxAndExtension

/-- For coprime integers `d, n ≥ 2`, `n + d < n * d` (so `n * d - n - d > 0`). -/
theorem add_lt_mul_of_coprime {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (hcop : Nat.Coprime d n) :
    n + d < n * d := by
  have hle : n + d ≤ n * d := by nlinarith
  refine lt_of_le_of_ne hle ?_
  intro heq
  by_cases h2 : d = 2 ∧ n = 2
  · simp [h2.1, h2.2] at hcop
  · have hprod : (n - 1) * (d - 1) = 1 := by
      zify [show 1 ≤ n by omega, show 1 ≤ d by omega]
      have heqz : (n : ℤ) + d = n * d := by exact_mod_cast heq
      nlinarith
    have h1 : n - 1 = 1 := Nat.eq_one_of_mul_eq_one_right hprod
    have h2' : d - 1 = 1 := Nat.eq_one_of_mul_eq_one_left hprod
    exact h2 ⟨by omega, by omega⟩

/-- For coprime integers `d, n ≥ 2`, `0 < n * d - n - d`. -/
theorem max_bound_pos_of_coprime {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (hcop : Nat.Coprime d n) :
    0 < n * d - n - d := by
  have hlt := add_lt_mul_of_coprime hd hn hcop
  omega

/-- If `2 ≤ d` and `Nat.Coprime d n`, then `d ∤ n`. -/
theorem not_dvd_of_coprime_ge_two {d n : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d n) :
    ¬ d ∣ n := by
  intro hdvd
  have h1 : d ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd
  have := Nat.dvd_one.mp h1
  omega

/-- `n * d - n - d` belongs to `degreeResidueSet d n` when `d, n ≥ 2` are coprime. -/
theorem mem_degreeResidueSet_max {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (hcop : Nat.Coprime d n) :
    n * d - n - d ∈ degreeResidueSet d n := by
  refine mem_degreeResidueSet_of_dvd_add hd ?_ ?_
  · have hmul : n * (d - 1) = n * d - n := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hmul]
    have hlt := add_lt_mul_of_coprime hd hn hcop
    omega
  · have hlt := add_lt_mul_of_coprime hd hn hcop
    have hsum : n * d - n - d + n = (n - 1) * d := by
      rw [Nat.sub_mul, one_mul]
      omega
    rw [hsum]
    exact dvd_mul_left d (n - 1)

/-- Every element of `degreeResidueSet d n` is at most `n * d - n - d`. -/
theorem le_max_of_mem_degreeResidueSet {d n u : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hcop : Nat.Coprime d n) (hu : u ∈ degreeResidueSet d n) : u ≤ n * d - n - d := by
  have hlt_mul : u < n * (d - 1) := (mem_degreeResidueSet_iff.mp hu).2
  have hdvd_u : d ∣ u + n := dvd_add_of_mem_degreeResidueSet hd hu
  have hlt_cop := add_lt_mul_of_coprime hd hn hcop
  have hmul : n * (d - 1) = n * d - n := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hmul] at hlt_mul
  have hdiv_lt : u + n < n * d := by omega
  have hdvd_nd : d ∣ n * d := dvd_mul_left d n
  have hdiff : d ∣ n * d - (u + n) := Nat.dvd_sub hdvd_nd hdvd_u
  have hpos_diff : 0 < n * d - (u + n) := by omega
  have hd_le := Nat.le_of_dvd hpos_diff hdiff
  omega

/-- `n * d - n - d` is the greatest element of `degreeResidueSet d n` when `d, n ≥ 2` are
coprime. -/
theorem isGreatest_degreeResidueSet {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hcop : Nat.Coprime d n) :
    IsGreatest (↑(degreeResidueSet d n) : Set ℕ) (n * d - n - d) := by
  refine ⟨mem_degreeResidueSet_max hd hn hcop, fun u hu ↦ ?_⟩
  exact le_max_of_mem_degreeResidueSet hd hn hcop hu

/-- The `Finset.max'` of `degreeResidueSet d n` equals `n * d - n - d`. -/
theorem max'_degreeResidueSet_eq {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hcop : Nat.Coprime d n) :
    (degreeResidueSet d n).max' (degreeResidueSet_nonempty hd hn
      (not_dvd_of_coprime_ge_two hd hcop)) = n * d - n - d := by
  have h1 := Finset.isGreatest_max' (degreeResidueSet d n)
    (degreeResidueSet_nonempty hd hn (not_dvd_of_coprime_ge_two hd hcop))
  have h2 := isGreatest_degreeResidueSet hd hn hcop
  exact h1.unique h2

/-- Multiplicity `μ = (n * d - n - d - u) / d` of the additional part `d` in subpartition
extension. -/
def muGap (d n u : ℕ) : ℕ :=
  (n * d - n - d - u) / d

theorem muGap_def (d n u : ℕ) : muGap d n u = (n * d - n - d - u) / d := by
  rw [muGap]

/-- For `u ∈ degreeResidueSet d n`, `muGap d n u * d = n * d - n - d - u`. -/
theorem muGap_mul_eq {d n u : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (hcop : Nat.Coprime d n)
    (hu : u ∈ degreeResidueSet d n) : muGap d n u * d = n * d - n - d - u := by
  rw [muGap_def]
  have hdvd_u : d ∣ u + n := dvd_add_of_mem_degreeResidueSet hd hu
  have hle : u ≤ n * d - n - d := le_max_of_mem_degreeResidueSet hd hn hcop hu
  have hlt := add_lt_mul_of_coprime hd hn hcop
  have hdvd_diff : d ∣ n * d - n - d - u := by
    have h1 : (d : ℤ) ∣ (n : ℤ) * d - d := ⟨(n : ℤ) - 1, by
      have hmul : ((n : ℤ) * d - d) = d * ((n : ℤ) - 1) := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_comm]
      exact hmul⟩
    have h2 : (d : ℤ) ∣ (u : ℤ) + n := Int.natCast_dvd_natCast.mpr hdvd_u
    have heq : (((n * d - n - d - u : ℕ) : ℤ)) = ((n : ℤ) * d - d) - ((u : ℤ) + n) := by
      omega
    rw [← Int.natCast_dvd_natCast, heq]
    exact dvd_sub h1 h2
  exact Nat.div_mul_cancel hdvd_diff

/-- For `u ∈ degreeResidueSet d n` with `u ≠ n * d - n - d`, `0 < muGap d n u`. -/
theorem muGap_pos {d n u : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (hcop : Nat.Coprime d n)
    (hu : u ∈ degreeResidueSet d n) (hne : u ≠ n * d - n - d) : 0 < muGap d n u := by
  have hle : u ≤ n * d - n - d := le_max_of_mem_degreeResidueSet hd hn hcop hu
  have hmul : muGap d n u * d = n * d - n - d - u := muGap_mul_eq hd hn hcop hu
  by_contra h0
  have hmu0 : muGap d n u = 0 := Nat.eq_zero_of_not_pos h0
  rw [hmu0, zero_mul] at hmul
  omega

/-- Extension of a partition `P` of `u ∈ degreeResidueSet d n` (`u ≠ n * d - n - d`) to a
partition of `n * d - n - d` by adjoining the part `muGap d n u * d`. -/
def extendToMaxPartition {d n u : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (hcop : Nat.Coprime d n)
    (hu : u ∈ degreeResidueSet d n) (hne : u ≠ n * d - n - d) (P : Nat.Partition u) :
    Nat.Partition (n * d - n - d) where
  parts := (muGap d n u * d) ::ₘ P.parts
  parts_pos := by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | haP
    · have hmu := muGap_pos hd hn hcop hu hne
      exact Nat.mul_pos hmu (by omega)
    · exact P.parts_pos haP
  parts_sum := by
    rw [Multiset.sum_cons, P.parts_sum, muGap_mul_eq hd hn hcop hu]
    have hle := le_max_of_mem_degreeResidueSet hd hn hcop hu
    omega

@[simp]
theorem extendToMaxPartition_parts {d n u : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hcop : Nat.Coprime d n) (hu : u ∈ degreeResidueSet d n) (hne : u ≠ n * d - n - d)
    (P : Nat.Partition u) :
    (extendToMaxPartition hd hn hcop hu hne P).parts = (muGap d n u * d) ::ₘ P.parts := by
  rw [extendToMaxPartition]

/-- Any partition `P` of `u ∈ degreeResidueSet d n` (`u ≠ n * d - n - d`) is a subpartition of
`extendToMaxPartition hd hn hcop hu hne P`. -/
theorem isSubpartition_extendToMaxPartition {d n u : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hcop : Nat.Coprime d n) (hu : u ∈ degreeResidueSet d n) (hne : u ≠ n * d - n - d)
    (P : Nat.Partition u) :
    IsSubpartition P (extendToMaxPartition hd hn hcop hu hne P) := by
  have hdvd : ¬ d ∣ n := not_dvd_of_coprime_ge_two hd hcop
  have hu_pos : 0 < u := pos_of_mem_degreeResidueSet hd hdvd hu
  refine (isSubpartition_iff _ _).mpr ⟨parts_nonempty_of_pos hu_pos P, ?_⟩
  rw [extendToMaxPartition_parts]
  exact Multiset.le_cons_self _ _

end MaxAndExtension

section BadPartitionsAndCandidates

/-- A partition `P` of `u` is bad with respect to `(d, n)` if either every part shares a
nontrivial common factor with `d`, or every part coprime to `d` is divisible by `n`. -/
def IsBadPartition (d n : ℕ) {u : ℕ} (P : Nat.Partition u) : Prop :=
  (∀ a ∈ P.parts, 1 < Nat.gcd a d) ∨ (∀ a ∈ P.parts, Nat.Coprime a d → n ∣ a)

theorem isBadPartition_def (d n : ℕ) {u : ℕ} (P : Nat.Partition u) :
    IsBadPartition d n P =
      ((∀ a ∈ P.parts, 1 < Nat.gcd a d) ∨ (∀ a ∈ P.parts, Nat.Coprime a d → n ∣ a)) := by
  rw [IsBadPartition]

/-- Decidability of `IsBadPartition d n P`. -/
scoped instance instDecidableIsBadPartition (d n u : ℕ) (P : Nat.Partition u) :
    Decidable (IsBadPartition d n P) :=
  decidable_of_iff
    ((∀ a ∈ P.parts, 1 < Nat.gcd a d) ∨ (∀ a ∈ P.parts, Nat.Coprime a d → n ∣ a))
    (by rw [isBadPartition_def])

/-- A partition `P` is good with respect to `(d, n)` if it is not bad. -/
def IsGoodPartition (d n : ℕ) {u : ℕ} (P : Nat.Partition u) : Prop :=
  ¬ IsBadPartition d n P

theorem isGoodPartition_def (d n : ℕ) {u : ℕ} (P : Nat.Partition u) :
    IsGoodPartition d n P = ¬ IsBadPartition d n P := by
  rw [IsGoodPartition]

@[simp]
theorem isBadPartition_iff_forall_coprime_dvd (d n : ℕ) {u : ℕ} (P : Nat.Partition u) :
    IsBadPartition d n P ↔ ∀ a ∈ P.parts, Nat.Coprime a d → n ∣ a := by
  rw [isBadPartition_def]
  constructor
  · rintro (h | h) a ha hcop
    · have hgt := h a ha
      rw [hcop.gcd_eq_one] at hgt
      exact absurd hgt (by omega)
    · exact h a ha hcop
  · intro h
    exact Or.inr h

@[simp]
theorem isGoodPartition_iff (d n : ℕ) {u : ℕ} (P : Nat.Partition u) :
    IsGoodPartition d n P ↔ ∃ a ∈ P.parts, Nat.Coprime a d ∧ ¬ n ∣ a := by
  rw [isGoodPartition_def, isBadPartition_iff_forall_coprime_dvd]
  push Not
  rfl

/-- Finite set `𝔓_bad(u)` of bad partitions of `u` with respect to `(d, n)`. -/
def badPartitions (d n u : ℕ) : Finset (Nat.Partition u) :=
  Finset.univ.filter fun P ↦ IsBadPartition d n P

theorem badPartitions_def (d n u : ℕ) :
    badPartitions d n u = Finset.univ.filter fun P ↦ IsBadPartition d n P := by
  rw [badPartitions]

@[simp]
theorem mem_badPartitions_iff {d n u : ℕ} {P : Nat.Partition u} :
    P ∈ badPartitions d n u ↔ IsBadPartition d n P := by
  rw [badPartitions_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- If `badPartitions d n (n * d - n - d) = ∅` and `u ∈ degreeResidueSet d n`, then every
partition of `u` contains a part `a` coprime to `d` with `n ∤ a`. -/
theorem exists_good_part_of_mem_degreeResidueSet {d n u : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hcop : Nat.Coprime d n) (hempty : badPartitions d n (n * d - n - d) = ∅)
    (hu : u ∈ degreeResidueSet d n) (P : Nat.Partition u) :
    ∃ a ∈ P.parts, Nat.Coprime a d ∧ ¬ n ∣ a := by
  by_cases heq : u = n * d - n - d
  · subst heq
    have hnot : P ∉ badPartitions d n (n * d - n - d) := by
      rw [hempty]
      exact Finset.notMem_empty P
    rw [mem_badPartitions_iff] at hnot
    exact (isGoodPartition_iff d n P).mp hnot
  · let Q := extendToMaxPartition hd hn hcop hu heq P
    have hnot : Q ∉ badPartitions d n (n * d - n - d) := by
      rw [hempty]
      exact Finset.notMem_empty Q
    rw [mem_badPartitions_iff] at hnot
    obtain ⟨a, haQ, hacop, handvd⟩ := (isGoodPartition_iff d n Q).mp hnot
    rw [extendToMaxPartition_parts] at haQ
    rcases Multiset.mem_cons.mp haQ with rfl | haP
    · have hgcd : Nat.gcd (muGap d n u * d) d = d := by
        rw [Nat.gcd_comm, Nat.gcd_mul_left_right]
      have h1 : d = 1 := hgcd.symm.trans hacop.gcd_eq_one
      omega
    · exact ⟨a, haP, hacop, handvd⟩

/-- Explicit candidate degree set `𝔇_{d,n}` consisting of all positive divisors `δ` (with
`n ∤ δ`) of parts `a` coprime to `d` occurring in partitions of `n * d - n - d`. -/
def candidateDegrees (d n : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Nat.Partition (n * d - n - d))).biUnion fun P ↦
    P.parts.toFinset.biUnion fun a ↦
      if Nat.Coprime a d then (Nat.divisors a).filter fun δ ↦ ¬ n ∣ δ else ∅

theorem candidateDegrees_def (d n : ℕ) :
    candidateDegrees d n =
      (Finset.univ : Finset (Nat.Partition (n * d - n - d))).biUnion fun P ↦
        P.parts.toFinset.biUnion fun a ↦
          if Nat.Coprime a d then (Nat.divisors a).filter fun δ ↦ ¬ n ∣ δ else ∅ := by
  rw [candidateDegrees]

@[simp]
theorem mem_candidateDegrees_iff {d n δ : ℕ} :
    δ ∈ candidateDegrees d n ↔
      ∃ P : Nat.Partition (n * d - n - d), ∃ a ∈ P.parts,
        Nat.Coprime a d ∧ δ ∣ a ∧ ¬ n ∣ δ := by
  rw [candidateDegrees_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset]
  constructor
  · rintro ⟨P, a, haP, hmem⟩
    split_ifs at hmem with hcop
    · rw [Finset.mem_filter, Nat.mem_divisors] at hmem
      exact ⟨P, a, haP, hcop, hmem.1.1, hmem.2⟩
    · exact absurd hmem (Finset.notMem_empty δ)
  · rintro ⟨P, a, haP, hcop, hdvd, hndvd⟩
    refine ⟨P, a, haP, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcop h), Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hdvd, (P.parts_pos haP).ne'⟩, hndvd⟩

/-- `1` always belongs to `candidateDegrees d n` for coprime `d, n ≥ 2`. -/
theorem one_mem_candidateDegrees {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hcop : Nat.Coprime d n) : 1 ∈ candidateDegrees d n := by
  rw [mem_candidateDegrees_iff]
  let m := n * d - n - d
  have hm_pos : 0 < m := max_bound_pos_of_coprime hd hn hcop
  refine ⟨TauCeti.Nat.Partition.ones m, 1, ?_, Nat.coprime_one_left d, one_dvd 1, ?_⟩
  · rw [TauCeti.Nat.Partition.ones_parts, Multiset.mem_replicate]
    exact ⟨hm_pos.ne', rfl⟩
  · intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Every `δ ∈ candidateDegrees d n` satisfies `0 < δ ≤ n * d - n - d`, `Nat.Coprime δ d`, and
`n ∤ δ`. -/
theorem mem_candidateDegrees_props {d n δ : ℕ}
    (hδ : δ ∈ candidateDegrees d n) :
    0 < δ ∧ δ ≤ n * d - n - d ∧ Nat.Coprime δ d ∧ ¬ n ∣ δ := by
  obtain ⟨P, a, haP, hacop, hda, hndvd⟩ := mem_candidateDegrees_iff.mp hδ
  have ha_pos : 0 < a := P.parts_pos haP
  have ha_le : a ≤ n * d - n - d := Nat.Partition.le_of_mem_parts haP
  have hδ_pos : 0 < δ := Nat.pos_of_dvd_of_pos hda ha_pos
  have hδ_le_a : δ ≤ a := Nat.le_of_dvd ha_pos hda
  have hδ_cop : Nat.Coprime δ d := hacop.coprime_dvd_left hda
  exact ⟨hδ_pos, hδ_le_a.trans ha_le, hδ_cop, hndvd⟩

/-- Any divisor `δ` (with `n ∤ δ`) of a part `a` coprime to `d` in a partition of
`u ∈ degreeResidueSet d n` belongs to `candidateDegrees d n`. -/
theorem mem_candidateDegrees_of_dvd_part {d n u δ : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hcop : Nat.Coprime d n) (hu : u ∈ degreeResidueSet d n) (P : Nat.Partition u)
    {a : ℕ} (ha : a ∈ P.parts) (hacop : Nat.Coprime a d) (hδa : δ ∣ a) (hndvd : ¬ n ∣ δ) :
    δ ∈ candidateDegrees d n := by
  rw [mem_candidateDegrees_iff]
  by_cases heq : u = n * d - n - d
  · subst heq
    exact ⟨P, a, ha, hacop, hδa, hndvd⟩
  · refine ⟨extendToMaxPartition hd hn hcop hu heq P, a, ?_, hacop, hδa, hndvd⟩
    rw [extendToMaxPartition_parts]
    exact Multiset.mem_cons_of_mem ha

end BadPartitionsAndCandidates

section ConcreteCasesAndPrimeCase

/-- For `(d, n) = (3, 2)`, there are no bad partitions of `n * d - n - d = 1`. -/
theorem badPartitions_three_two : badPartitions 3 2 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_badPartitions_iff, isBadPartition_iff_forall_coprime_dvd] at hP
  have h1 : 1 ∈ P.parts := by
    rw [Nat.Partition.partition_one_parts]
    exact Multiset.mem_singleton_self 1
  have hdvd : 2 ∣ 1 := hP 1 h1 (Nat.coprime_one_left 3)
  exact absurd hdvd (by decide)

/-- For `(d, n) = (3, 2)`, `candidateDegrees 3 2 = {1}`. -/
theorem candidateDegrees_three_two : candidateDegrees 3 2 = {1} := by
  ext δ
  rw [Finset.mem_singleton, mem_candidateDegrees_iff]
  constructor
  · rintro ⟨P, a, haP, -, hda, -⟩
    have ha1 : a = 1 := by
      have hsub : 3 * 2 - 2 - 3 = 1 := by decide
      have ha' : a ∈ (Equiv.cast (congrArg Nat.Partition hsub) P).parts := by
        simpa [TauCeti.parts_equivCast] using haP
      rw [Nat.Partition.partition_one_parts, Multiset.mem_singleton] at ha'
      exact ha'
    subst ha1
    exact Nat.dvd_one.mp hda
  · rintro rfl
    exact mem_candidateDegrees_iff.mp
      (one_mem_candidateDegrees (by decide) (by decide) (by decide))

private theorem exists_good_part_three_four (P : Nat.Partition 5) :
    ∃ a ∈ P.parts, Nat.Coprime a 3 ∧ ¬ 4 ∣ a := by
  by_cases h1 : 1 ∈ P.parts
  · exact ⟨1, h1, Nat.coprime_one_left 3, by decide⟩
  · have hge2 : ∀ a ∈ P.parts, 2 ≤ a := by
      intro a ha
      have hpos := P.parts_pos ha
      have hne1 : a ≠ 1 := fun h ↦ h1 (h ▸ ha)
      omega
    have hcard_le : P.parts.card ≤ 2 := by
      have hsum : 2 * P.parts.card ≤ P.parts.sum := by
        simpa [smul_eq_mul, mul_comm] using
          P.parts.card_nsmul_le_sum (a := 2) (fun a ha ↦ hge2 a ha)
      rw [P.parts_sum] at hsum
      omega
    have hne0 : P.parts ≠ 0 := parts_nonempty_of_pos (by decide) P
    have hcard_pos : 1 ≤ P.parts.card := Multiset.card_pos.mpr hne0
    rcases Nat.lt_or_eq_of_le hcard_le with hcard1 | hcard2
    · have hc1 : P.parts.card = 1 := by omega
      obtain ⟨a, ha_eq⟩ := Multiset.card_eq_one.mp hc1
      have ha5 : a = 5 := by
        have hsum := P.parts_sum
        rw [ha_eq, Multiset.sum_singleton] at hsum
        exact hsum
      refine ⟨5, ?_, by decide, by decide⟩
      rw [ha_eq, ha5]
      exact Multiset.mem_singleton_self 5
    · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard2
      have hsum : a + b = 5 := by
        have hs := P.parts_sum
        rw [hab] at hs
        simpa using hs
      have ha_mem : a ∈ P.parts := by rw [hab]; simp
      have hb_mem : b ∈ P.parts := by rw [hab]; simp
      have ha2 : 2 ≤ a := hge2 a ha_mem
      have hb2 : 2 ≤ b := hge2 b hb_mem
      have htwo : a = 2 ∨ b = 2 := by omega
      rcases htwo with rfl | rfl
      · exact ⟨2, ha_mem, by decide, by decide⟩
      · exact ⟨2, hb_mem, by decide, by decide⟩

/-- For `(d, n) = (3, 4)`, there are no bad partitions of `n * d - n - d = 5`. -/
theorem badPartitions_three_four : badPartitions 3 4 5 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_badPartitions_iff] at hP
  exact (isGoodPartition_iff 3 4 P).mpr (exists_good_part_three_four P) hP

/-- For `(d, n) = (3, 4)`, `candidateDegrees 3 4 = {1, 2, 5}`. -/
theorem candidateDegrees_three_four : candidateDegrees 3 4 = {1, 2, 5} := by
  ext δ
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro hδ
    have hprops := mem_candidateDegrees_props hδ
    rcases hprops with ⟨-, hle, hcop, hndvd⟩
    have hle5 : δ ≤ 5 := by omega
    have hcases : δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4 ∨ δ = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have : ¬ Nat.Coprime 3 3 := by norm_num
      exact absurd hcop this
    · have : 4 ∣ 4 := dvd_rfl
      exact absurd this hndvd
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · rw [mem_candidateDegrees_iff]
      refine ⟨TauCeti.Nat.Partition.ones (4 * 3 - 4 - 3), 1, ?_,
        Nat.coprime_one_left 3, one_dvd 1, by decide⟩
      rw [TauCeti.Nat.Partition.ones_parts, Multiset.mem_replicate]
      exact ⟨by decide, rfl⟩
    · rw [mem_candidateDegrees_iff]
      have hsum : ({2, 3} : Multiset ℕ).sum = 4 * 3 - 4 - 3 := by
        rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      let P23 : Nat.Partition (4 * 3 - 4 - 3) :=
        Nat.Partition.ofSums (4 * 3 - 4 - 3) {2, 3} hsum
      have h2 : 2 ∈ P23.parts := by
        rw [Nat.Partition.ofSums_parts, Multiset.mem_filter]
        exact ⟨Multiset.mem_cons_self 2 {3}, by decide⟩
      exact ⟨P23, 2, h2, by decide, dvd_rfl, by decide⟩
    · rw [mem_candidateDegrees_iff]
      let P5 : Nat.Partition (4 * 3 - 4 - 3) := Nat.Partition.indiscrete (4 * 3 - 4 - 3)
      have h5 : 5 ∈ P5.parts := by
        have hne : (4 * 3 - 4 - 3) ≠ 0 := by norm_num
        rw [Nat.Partition.indiscrete_parts hne]
        have heq : 4 * 3 - 4 - 3 = 5 := by norm_num
        rw [heq]
        exact Multiset.mem_singleton_self 5
      exact ⟨P5, 5, h5, by decide, dvd_rfl, by decide⟩

/-- If `d` and `n` are distinct primes and `u ∈ degreeResidueSet d n`, then every partition of `u`
contains a part `a` coprime to `n * d`. -/
theorem exists_part_coprime_mul_of_prime {d n u : ℕ} (hd : d.Prime)
    (hn : n.Prime) (hcop : Nat.Coprime d n) (hu : u ∈ degreeResidueSet d n)
    (P : Nat.Partition u) :
    ∃ a ∈ P.parts, Nat.Coprime a (n * d) := by
  let partsI := P.parts.filter fun a ↦ ¬ n ∣ a ∧ ¬ d ∣ a
  by_cases hI : partsI ≠ 0
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hI
    rw [Multiset.mem_filter] at ha
    refine ⟨a, ha.1, ?_⟩
    rw [Nat.coprime_mul_iff_right]
    exact ⟨(hn.coprime_iff_not_dvd.mpr ha.2.1).symm, (hd.coprime_iff_not_dvd.mpr ha.2.2).symm⟩
  · exfalso
    rw [not_not] at hI
    let partsD := P.parts.filter fun a ↦ d ∣ a
    let partsN := P.parts.filter fun a ↦ n ∣ a ∧ ¬ d ∣ a
    have hsplit1 : partsD + P.parts.filter (fun a ↦ ¬ d ∣ a) = P.parts :=
      Multiset.filter_add_not (fun a ↦ d ∣ a) P.parts
    have hsplit2 :
        (P.parts.filter fun a ↦ ¬ d ∣ a).filter (fun a ↦ n ∣ a) +
          (P.parts.filter fun a ↦ ¬ d ∣ a).filter (fun a ↦ ¬ n ∣ a) =
            P.parts.filter (fun a ↦ ¬ d ∣ a) :=
      Multiset.filter_add_not (fun a ↦ n ∣ a) _
    have hpartsN_eq : partsN = (P.parts.filter fun a ↦ ¬ d ∣ a).filter (fun a ↦ n ∣ a) := by
      dsimp only [partsN]
      rw [Multiset.filter_filter]
    have hpartsI_eq : partsI = (P.parts.filter fun a ↦ ¬ d ∣ a).filter (fun a ↦ ¬ n ∣ a) := by
      dsimp only [partsI]
      rw [Multiset.filter_filter]
    have hsum_eq : u = partsN.sum + partsD.sum := by
      have hparts_eq : P.parts = partsD + (partsN + partsI) := by
        rw [hpartsN_eq, hpartsI_eq, hsplit2, hsplit1]
      have hs := P.parts_sum
      rw [hparts_eq, hI, add_zero, Multiset.sum_add, add_comm partsD.sum partsN.sum] at hs
      exact hs.symm
    have hdvd_N : n ∣ partsN.sum := by
      apply Multiset.dvd_sum
      intro a ha
      rw [Multiset.mem_filter] at ha
      exact ha.2.1
    have hdvd_D : d ∣ partsD.sum := by
      apply Multiset.dvd_sum
      intro a ha
      rw [Multiset.mem_filter] at ha
      exact ha.2
    obtain ⟨c, hc⟩ := hdvd_N
    have hnc_le : n * c ≤ u := by
      rw [hsum_eq, hc]
      exact Nat.le_add_right _ _
    have hu_lt : u < n * (d - 1) := (mem_degreeResidueSet_iff.mp hu).2
    have hc_lt : c < d - 1 := by
      have hmul_lt : n * c < n * (d - 1) := lt_of_le_of_lt hnc_le hu_lt
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have hdvd_u_add_n : d ∣ u + n := dvd_add_of_mem_degreeResidueSet hd.two_le hu
    have hdvd_mul : d ∣ n * (c + 1) := by
      have heq : n * (c + 1) + partsD.sum = u + n := by
        rw [hsum_eq, hc, Nat.mul_add, Nat.mul_one]
        omega
      rw [← heq] at hdvd_u_add_n
      exact (Nat.dvd_add_left hdvd_D).mp hdvd_u_add_n
    have hdvd_c1 : d ∣ c + 1 := hcop.dvd_of_dvd_mul_left hdvd_mul
    have hle_c1 : d ≤ c + 1 := Nat.le_of_dvd (Nat.succ_pos c) hdvd_c1
    omega

/-- When `d` and `n` are distinct primes, `badPartitions d n (n * d - n - d) = ∅`. -/
theorem badPartitions_eq_empty_of_prime {d n : ℕ} (hd : d.Prime) (hn : n.Prime)
    (hcop : Nat.Coprime d n) : badPartitions d n (n * d - n - d) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_badPartitions_iff] at hP
  have hmem := mem_degreeResidueSet_max hd.two_le hn.two_le hcop
  obtain ⟨a, haP, hacop⟩ := exists_part_coprime_mul_of_prime hd hn hcop hmem P
  rw [Nat.coprime_mul_iff_right] at hacop
  have hndvd : ¬ n ∣ a := by
    intro hdvd
    have h1 : n ∣ 1 := hacop.1.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl
    have hn1 := Nat.dvd_one.mp h1
    exact hn.ne_one hn1
  have hgood : IsGoodPartition d n P :=
    (isGoodPartition_iff d n P).mpr ⟨a, haP, hacop.2, hndvd⟩
  exact (isGoodPartition_def d n P ▸ hgood) hP

end ConcreteCasesAndPrimeCase

end Papers.arxiv_2304_04562
