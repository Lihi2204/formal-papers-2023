module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import PaperLib.Combinatorics.Enumerative.DesignatedPartition.Basic
public import PaperLib.Combinatorics.Enumerative.DesignatedPartition.HerdenConjecture
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Compatibility Layer for Designated Partitions and Generating Series

Restores the `Nat.Partition` carrier structure `DesignatedPartition`, restricted finsets,
counting aliases, generating series, Herden conjecture alias, and the fundamental generating-series
identity for `2`-regular / odd-part designated partitions on top of the refactored
`PaperLib.Combinatorics.Enumerative.DesignatedPartition` API.
-/

@[expose] public section

namespace Nat.Partition

open PowerSeries (X expand pentagonalSeries)
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Carrier Structure and Restricted Finsets -/

/-- A partition of `n` equipped with a valid designation of one occurrence of each distinct part. -/
@[ext]
structure DesignatedPartition (n : ℕ) where
  /-- The underlying integer partition of `n`. -/
  partition : Nat.Partition n
  /-- The designation index function `ℕ →₀ ℕ`. -/
  designation : ℕ →₀ ℕ
  /-- Proof that `designation` validly designates one occurrence of each part in `partition`. -/
  isDesignated : IsDesignatedPartition partition designation
deriving DecidableEq

/-- Equivalence between `DesignatedPartition n` and the canonical `PaperLib` subtype
`{ x // x ∈ designatedPartitions n }`. -/
noncomputable def designatedPartitionEquiv (n : ℕ) :
    DesignatedPartition n ≃ { x // x ∈ designatedPartitions n } where
  toFun d := ⟨(d.partition, d.designation), mem_designatedPartitions.mpr d.isDesignated⟩
  invFun x := ⟨x.1.1, x.1.2, mem_designatedPartitions.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeDesignatedPartition (n : ℕ) :
    Fintype (DesignatedPartition n) :=
  Fintype.ofEquiv { x // x ∈ designatedPartitions n } (designatedPartitionEquiv n).symm

/-- Count `PD(n)` of partitions of `n` with designated summands. -/
noncomputable abbrev designatedCount (n : ℕ) : ℕ :=
  designatedPartitionCount n

/-- Designated partitions of `n` whose underlying partition satisfies predicate `P` on all parts. -/
noncomputable def designatedRestricted (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Finset (DesignatedPartition n) :=
  Finset.univ.filter fun d ↦ d.partition ∈ restricted n P

/-- Count of restricted designated partitions of `n`. -/
noncomputable def designatedRestrictedCount (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  (designatedRestricted n P).card

/-- `k`-regular designated partitions of `n` (no part divisible by `k`). -/
noncomputable def kRegularDesignated (k n : ℕ) : Finset (DesignatedPartition n) :=
  designatedRestricted n (fun a ↦ ¬ k ∣ a)

/-- Count `PD_k(n)` of `k`-regular designated partitions of `n`. -/
noncomputable abbrev kRegularDesignatedCount (k n : ℕ) : ℕ :=
  regularDesignatedPartitionCount k n

/-- Odd-part designated partitions of `n`. -/
noncomputable def oddDesignated (n : ℕ) : Finset (DesignatedPartition n) :=
  designatedRestricted n (fun a ↦ ¬ Even a)

/-- Count `PDO(n)` of odd-part designated partitions of `n`. -/
noncomputable abbrev oddDesignatedCount (n : ℕ) : ℕ :=
  oddDesignatedPartitionCount n

/-- Generating series `∑_{n ≥ 0} PD(n) X^n`. -/
noncomputable def designatedSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (designatedCount n : R)

/-- Generating series `∑_{n ≥ 0} PD_k(n) X^n`. -/
noncomputable def kRegularDesignatedSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (kRegularDesignatedCount k n : R)

/-- Generating series `∑_{n ≥ 0} PDO(n) X^n`. -/
noncomputable def oddDesignatedSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddDesignatedCount n : R)

/-- Compatibility alias for `PaperLib.Nat.Partition.HerdenConjecture`. -/
abbrev HerdenConjecture : Prop :=
  PaperLib.Nat.Partition.HerdenConjecture

/-- Projection to the `25 * n + 5` modulo-4 congruence in `HerdenConjecture`. -/
theorem herdenConjecture_mod25 (h : HerdenConjecture) (n : ℕ) :
    kRegularDesignatedCount 2 (25 * n + 5) ≡ 0 [MOD 4] :=
  PaperLib.Nat.Partition.herdenConjecture_mod25 h n

/-- Constructor assembling `HerdenConjecture` from its five congruence families. -/
theorem herdenConjecture_of_parts
    (h16 : ∀ n : ℕ, kRegularDesignatedCount 2 (16 * n + 12) ≡ 0 [MOD 4])
    (h24 : ∀ n : ℕ, kRegularDesignatedCount 2 (24 * n + 20) ≡ 0 [MOD 4])
    (h25 : ∀ n : ℕ, kRegularDesignatedCount 2 (25 * n + 5) ≡ 0 [MOD 4])
    (h32 : ∀ n : ℕ, kRegularDesignatedCount 2 (32 * n + 24) ≡ 0 [MOD 4])
    (h48 : ∀ n : ℕ, kRegularDesignatedCount 2 (48 * n + 26) ≡ 0 [MOD 4]) :
    HerdenConjecture :=
  PaperLib.Nat.Partition.herdenConjecture_of_parts h16 h24 h25 h32 h48

/-! ### Small Evaluations and Non-Vacuity Witnesses -/

/-- `PDO(n) = PD_2(n)`. -/
theorem oddDesignatedCount_eq_kRegularDesignatedCount_two (n : ℕ) :
    oddDesignatedCount n = kRegularDesignatedCount 2 n :=
  (regularDesignatedPartitionCount_two n).symm

/-- Weight-`4` evaluation `PD(4) = 10`. -/
theorem designatedCount_four : designatedCount 4 = 10 :=
  designatedPartitionCount_four

/-- Base value `PDO(1) = 1`. -/
theorem oddDesignatedCount_one : oddDesignatedCount 1 = 1 :=
  oddDesignatedPartitionCount_one

/-- Weight-`4` evaluation `PDO(4) = 5`. -/
theorem oddDesignatedCount_four : oddDesignatedCount 4 = 5 :=
  oddDesignatedPartitionCount_four

/-- Weight-`4` evaluation `PD_2(4) = 5`. -/
theorem kRegularDesignatedCount_two_four : kRegularDesignatedCount 2 4 = 5 := by
  rw [kRegularDesignatedCount, regularDesignatedPartitionCount_two,
    oddDesignatedPartitionCount_four]

/-- Witness `PD(4) ≠ PDO(4)`. -/
theorem designatedCount_four_ne_oddDesignatedCount_four :
    designatedCount 4 ≠ oddDesignatedCount 4 := by
  rw [designatedCount_four, oddDesignatedCount_four]
  decide

private def onesPartition (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos ha := by
    rw [Multiset.mem_replicate] at ha
    omega
  parts_sum := by simp

private lemma isDesignatedPartition_onesPartition {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsDesignatedPartition (onesPartition n) (Finsupp.single 1 k) := by
  rw [isDesignatedPartition_iff_forall]
  intro a
  simp only [onesPartition, Multiset.mem_replicate, Multiset.count_replicate, ne_eq]
  constructor
  · rintro ⟨_, rfl⟩
    simp [hk1, hkn]
  · intro hna
    have ha1 : a ≠ 1 := fun h ↦ hna ⟨by omega, h⟩
    simp [ha1.symm]

/-- Distinct designations on the shared partition `1 + 1` of `2`. -/
theorem exists_designatedPartition_ne_of_same_partition :
    ∃ d₁ d₂ : DesignatedPartition 2, d₁.partition = d₂.partition ∧ d₁ ≠ d₂ := by
  refine ⟨⟨onesPartition 2, Finsupp.single 1 1,
      isDesignatedPartition_onesPartition le_rfl (by omega)⟩,
    ⟨onesPartition 2, Finsupp.single 1 2,
      isDesignatedPartition_onesPartition (by omega) le_rfl⟩,
    rfl, ?_⟩
  intro h
  have h1 := congrArg (fun d : DesignatedPartition 2 ↦ d.designation 1) h
  simp at h1

/-- Non-vacuity and non-tautology witness for `kRegularDesignated 2 4`. -/
theorem exists_mem_kRegularDesignated_and_not_four :
    (∃ d : DesignatedPartition 4, d ∈ kRegularDesignated 2 4) ∧
      (∃ d : DesignatedPartition 4, d ∉ kRegularDesignated 2 4) := by
  constructor
  · refine ⟨⟨onesPartition 4, Finsupp.single 1 1,
        isDesignatedPartition_onesPartition le_rfl (by omega)⟩, ?_⟩
    simp only [kRegularDesignated, designatedRestricted, Finset.mem_filter, Finset.mem_univ,
      true_and, restricted, onesPartition, Multiset.mem_replicate]
    rintro a ⟨_, rfl⟩
    decide
  · have his : IsDesignatedPartition (indiscrete 4) (Finsupp.single 4 1) := by
      rw [isDesignatedPartition_iff_forall]
      intro a
      rw [indiscrete_parts (by decide : (4 : ℕ) ≠ 0), Multiset.mem_singleton,
        Multiset.count_singleton]
      refine ⟨?_, fun hne ↦ by simp [Ne.symm hne]⟩
      rintro rfl
      simp
    refine ⟨⟨indiscrete 4, Finsupp.single 4 1, his⟩, ?_⟩
    simp only [kRegularDesignated, designatedRestricted, Finset.mem_filter, Finset.mem_univ,
      true_and, restricted]
    intro h
    exact h 4 (by simp) (by decide)

/-! ### Generating-Series Identities -/

/-- Coefficient formula for `kRegularDesignatedSeries`. -/
theorem coeff_kRegularDesignatedSeries (R : Type*) [Semiring R] (k n : ℕ) :
    (kRegularDesignatedSeries R k).coeff n = (kRegularDesignatedCount k n : R) :=
  PowerSeries.coeff_mk n _

/-- `oddDesignatedSeries R = kRegularDesignatedSeries R 2`. -/
theorem oddDesignatedSeries_eq_kRegularDesignatedSeries_two (R : Type*) [Semiring R] :
    oddDesignatedSeries R = kRegularDesignatedSeries R 2 := by
  ext n
  simp [oddDesignatedSeries, kRegularDesignatedSeries, regularDesignatedPartitionCount_two]

private noncomputable def designatedFactor (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ if m = 0 then (1 : R) else (m : R)

private lemma constantCoeff_designatedFactor (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (designatedFactor R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, designatedFactor, PowerSeries.coeff_mk]
  simp

private lemma designatedFactor_mul_one_sub_poly (R : Type*) [CommRing R] :
    designatedFactor R * (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * (1 - X ^ 3) = 1 - X ^ 6 := by
  have hpoly : (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * (1 - X ^ 3) =
      1 - X - X ^ 2 + X ^ 4 + X ^ 5 - X ^ 6 := by ring
  rw [mul_assoc, mul_assoc, ← mul_assoc (1 - (X : R⟦X⟧)), hpoly]
  have hdist : designatedFactor R * (1 - X - X ^ 2 + X ^ 4 + X ^ 5 - X ^ 6) =
      designatedFactor R - X ^ 1 * designatedFactor R - X ^ 2 * designatedFactor R +
        X ^ 4 * designatedFactor R + X ^ 5 * designatedFactor R -
        X ^ 6 * designatedFactor R := by ring
  rw [hdist]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow, designatedFactor, PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · simp
  · simp
  · simp; ring
  · simp; ring
  · simp; ring
  · simp; ring
  · simp; ring
  · have h1 : n + 7 ≠ 0 := by omega
    have h2 : n + 7 ≠ 6 := by omega
    have h3 : n + 7 - 1 ≠ 0 := by omega
    have h4 : n + 7 - 2 ≠ 0 := by omega
    have h5 : n + 7 - 4 ≠ 0 := by omega
    have h6 : n + 7 - 5 ≠ 0 := by omega
    have h7 : n + 7 - 6 ≠ 0 := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte,
      show 1 ≤ n + 7 by omega, show 2 ≤ n + 7 by omega, show 4 ≤ n + 7 by omega,
      show 5 ≤ n + 7 by omega, show 6 ≤ n + 7 by omega]
    have e1 : ((n + 7 - 1 : ℕ) : R) = (n : R) + 6 := by
      rw [show n + 7 - 1 = n + 6 by omega]; push_cast; ring
    have e2 : ((n + 7 - 2 : ℕ) : R) = (n : R) + 5 := by
      rw [show n + 7 - 2 = n + 5 by omega]; push_cast; ring
    have e4 : ((n + 7 - 4 : ℕ) : R) = (n : R) + 3 := by
      rw [show n + 7 - 4 = n + 3 by omega]; push_cast; ring
    have e5 : ((n + 7 - 5 : ℕ) : R) = (n : R) + 2 := by
      rw [show n + 7 - 5 = n + 2 by omega]; push_cast; ring
    have e6 : ((n + 7 - 6 : ℕ) : R) = (n : R) + 1 := by
      rw [show n + 7 - 6 = n + 1 by omega]; push_cast; ring
    rw [e1, e2, e4, e5, e6]
    push_cast
    ring

private lemma multiset_count_sum_replicate (n k : ℕ) (f : ℕ → ℕ) :
    Multiset.count (2 * k + 1)
      (∑ j ∈ Finset.range (n + 1), Multiset.replicate (f j) (2 * j + 1)) =
      if k < n + 1 then f k else 0 := by
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < n + 1 := Finset.mem_range.mp hj
    have hjk : j ≠ k := by omega
    simp [hjk]

private lemma oddDesignatedSeries_eq_tprod (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    oddDesignatedSeries R =
      ∏' k : ℕ, expand (2 * k + 1) (by omega) (designatedFactor R) := by
  let m : ℕ → ℕ+ := fun k ↦ ⟨2 * k + 1, by omega⟩
  have hm : ∀ n : ℕ, {k : ℕ | (m k : ℕ) ≤ n}.Finite := fun n ↦
    (Set.finite_Iio (n + 1)).subset fun k hk ↦ by
      have hk' : 2 * k + 1 ≤ n := hk
      exact Set.mem_Iio.mpr (by omega)
  have hf : ∀ _ : ℕ, PowerSeries.constantCoeff (designatedFactor R) = 1 :=
    fun _ ↦ constantCoeff_designatedFactor R
  ext n
  rw [oddDesignatedSeries, PowerSeries.coeff_mk]
  change (oddDesignatedCount n : R) =
    PowerSeries.coeff n (∏' k : ℕ, expand (m k) (m k).ne_zero (designatedFactor R))
  rw [PowerSeries.coeff_tprod_expand hm hf (s := Finset.range (n + 1))
      (fun k hk ↦ Finset.mem_range.mpr (by dsimp [m] at hk; omega)),
    PowerSeries.coeff_prod_expand, oddDesignatedCount,
    oddDesignatedPartitionCount_eq_sum_odds_prod_count, Nat.cast_sum]
  let toF : Nat.Partition n → (ℕ →₀ ℕ) := fun p ↦
    Finsupp.onFinset (Finset.range (n + 1)) (fun k ↦ p.parts.count (2 * k + 1)) fun k hk ↦ by
      have hmem : 2 * k + 1 ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hk)
      have hle : 2 * k + 1 ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
      rw [p.parts_sum] at hle
      exact Finset.mem_range.mpr (by omega)
  let invF : (ℕ →₀ ℕ) → Nat.Partition n := fun l ↦
    if hl : l ∈ (Finset.range (n + 1)).weightedFinsuppAntidiag m n then
      { parts := ∑ k ∈ Finset.range (n + 1), Multiset.replicate (l k) (2 * k + 1)
        parts_pos := fun {a} ha ↦ by
          rw [Multiset.mem_sum] at ha
          obtain ⟨k, _, hak⟩ := ha
          rw [Multiset.mem_replicate] at hak
          omega
        parts_sum := by
          rw [Multiset.sum_sum]
          have hsum := (Finset.mem_weightedFinsuppAntidiag.mp hl).2
          simpa [m, mul_comm] using hsum }
    else default
  refine Finset.sum_nbij' toF invF ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_weightedFinsuppAntidiag]
    refine ⟨Finsupp.support_onFinset_subset, ?_⟩
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * p.parts.count (2 * k + 1) =
        p.parts.sum := by
      have hsub : p.parts.toFinset ⊆ (Finset.range (n + 1)).image (fun k ↦ 2 * k + 1) := by
        intro a ha
        have ham : a ∈ p.parts := Multiset.mem_toFinset.mp ha
        have hodd : ¬ Even a := by
          simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp a ham
        have hle : a ≤ n := p.parts_sum ▸ Multiset.le_sum_of_mem ham
        obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hodd
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      calc
        ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * p.parts.count (2 * k + 1)
            = ∑ a ∈ (Finset.range (n + 1)).image (fun k ↦ 2 * k + 1), a * p.parts.count a := by
              rw [Finset.sum_image]
              intro i _ j _ hij; dsimp only at hij; omega
        _ = ∑ a ∈ p.parts.toFinset, a * p.parts.count a := by
              refine (Finset.sum_subset hsub fun a _ hna ↦ ?_).symm
              rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hna), mul_zero]
        _ = p.parts.sum := by
              rw [Finset.sum_multiset_count]
              exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_eq_mul, mul_comm]
    simpa [toF, m] using hsum_eq.trans p.parts_sum
  · intro l hl
    simp only [invF, hl, ↓reduceDIte, odds, restricted, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro a ha
    rw [Multiset.mem_sum] at ha
    obtain ⟨k, _, hak⟩ := ha
    rw [Multiset.mem_replicate] at hak
    rw [hak.2]
    exact Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  · intro p hp
    have hmem : toF p ∈ (Finset.range (n + 1)).weightedFinsuppAntidiag m n := by
      rw [Finset.mem_weightedFinsuppAntidiag]
      refine ⟨Finsupp.support_onFinset_subset, ?_⟩
      have hsub : p.parts.toFinset ⊆ (Finset.range (n + 1)).image (fun k ↦ 2 * k + 1) := by
        intro a ha
        have ham : a ∈ p.parts := Multiset.mem_toFinset.mp ha
        have hodd : ¬ Even a := by
          simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp a ham
        have hle : a ≤ n := p.parts_sum ▸ Multiset.le_sum_of_mem ham
        obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hodd
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      have hsum_eq : ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * p.parts.count (2 * k + 1) =
          p.parts.sum := by
        calc
          ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * p.parts.count (2 * k + 1)
              = ∑ a ∈ (Finset.range (n + 1)).image (fun k ↦ 2 * k + 1), a * p.parts.count a := by
                rw [Finset.sum_image]
                intro i _ j _ hij; dsimp only at hij; omega
          _ = ∑ a ∈ p.parts.toFinset, a * p.parts.count a := by
                refine (Finset.sum_subset hsub fun a _ hna ↦ ?_).symm
                rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hna), mul_zero]
          _ = p.parts.sum := by
                rw [Finset.sum_multiset_count]
                exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_eq_mul, mul_comm]
      simpa [toF, m] using hsum_eq.trans p.parts_sum
    ext a
    simp only [invF, hmem, ↓reduceDIte]
    by_cases ha : Even a
    · have hc1 : Multiset.count a
          (∑ k ∈ Finset.range (n + 1), Multiset.replicate (toF p k) (2 * k + 1)) = 0 := by
        rw [Multiset.count_eq_zero, Multiset.mem_sum]
        rintro ⟨k, _, hak⟩
        rw [Multiset.mem_replicate] at hak
        rw [hak.2] at ha
        exact Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ ha
      have hc2 : Multiset.count a p.parts = 0 := by
        rw [Multiset.count_eq_zero]
        intro ham
        simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp a ham ha
      rw [hc1, hc2]
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp ha
      rw [multiset_count_sum_replicate]
      split_ifs with hk
      · simp [toF]
      · rw [eq_comm, Multiset.count_eq_zero]
        intro ham
        have hle := Multiset.le_sum_of_mem ham
        rw [p.parts_sum] at hle
        omega
  · intro l hl
    ext k
    simp only [toF, Finsupp.onFinset_apply, invF, hl, ↓reduceDIte, multiset_count_sum_replicate]
    split_ifs with hk
    · rfl
    · rw [eq_comm]
      have hsupp := (Finset.mem_weightedFinsuppAntidiag.mp hl).1
      exact Finsupp.notMem_support_iff.mp fun h ↦ hk (Finset.mem_range.mp (hsupp h))
  · intro p hp
    rw [Nat.cast_prod]
    simp only [designatedFactor, PowerSeries.coeff_mk, toF, Finsupp.onFinset_apply]
    have hprod_filter :
        ∏ k ∈ Finset.range (n + 1),
            (if p.parts.count (2 * k + 1) = 0 then (1 : R) else (p.parts.count (2 * k + 1) : R)) =
          ∏ k ∈ (Finset.range (n + 1)).filter (fun k ↦ p.parts.count (2 * k + 1) ≠ 0),
            (p.parts.count (2 * k + 1) : R) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp_all
    rw [hprod_filter]
    refine Finset.prod_nbij (fun a ↦ a / 2) ?_ ?_ ?_ ?_
    · intro a ha
      have ham : a ∈ p.parts := Multiset.mem_toFinset.mp ha
      have hodd : ¬ Even a := by
        simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp a ham
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hodd
      have hle : 2 * k + 1 ≤ n := p.parts_sum ▸ Multiset.le_sum_of_mem ham
      simp only [Finset.mem_filter, Finset.mem_range,
        show (2 * k + 1) / 2 = k by omega]
      exact ⟨by omega, (Multiset.count_pos.mpr ham).ne'⟩
    · intro a ha b hb hab
      have ham : a ∈ p.parts := Multiset.mem_toFinset.mp ha
      have hbm : b ∈ p.parts := Multiset.mem_toFinset.mp hb
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨ka, rfl⟩ := Nat.not_even_iff_odd.mp (hp a ham)
      obtain ⟨kb, rfl⟩ := Nat.not_even_iff_odd.mp (hp b hbm)
      dsimp only at hab
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨2 * k + 1,
        Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hk.2)),
        by dsimp only; omega⟩
    · intro a ha
      have ham : a ∈ p.parts := Multiset.mem_toFinset.mp ha
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp (hp a ham)
      rw [show 2 * ((2 * k + 1) / 2) + 1 = 2 * k + 1 by omega]

private lemma dvd_one_sub_X_pow_mul_odd (R : Type*) [CommRing R] {c : ℕ} (hc : c ≠ 0) :
    ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ (1 - X ^ (c * (2 * k + 1))) - 1 := by
  intro d
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
  refine ⟨d + 1, fun k hk ↦ ?_⟩
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by nlinarith))

private lemma dvd_expand_designatedFactor_sub_one (R : Type*) [CommRing R] :
    ∀ d, ∃ B, ∀ k, B ≤ k →
      (X : R⟦X⟧) ^ (d + 1) ∣ expand (2 * k + 1) (by omega) (designatedFactor R) - 1 := by
  intro d
  refine ⟨d + 1, fun k hk ↦ ?_⟩
  have hdiv : (X : R⟦X⟧) ^ (2 * k + 1) ∣
      expand (2 * k + 1) (by omega) (designatedFactor R) - 1 := by
    simpa [constantCoeff_designatedFactor] using
      PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff (2 * k + 1) (by omega) (designatedFactor R)
  exact (pow_dvd_pow (X : R⟦X⟧) (by omega)).trans hdiv

private lemma expand_expand_mul {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) :
    expand p hp (expand q hq f) = expand (q * p) (mul_ne_zero hq hp) f := by
  rw [← PowerSeries.expand_mul p hp q hq f]
  ext n
  simp only [PowerSeries.coeff_expand, mul_comm p q]

private lemma tprod_one_sub_mul_odd_mul_expand (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {d : ℕ} (hd : d ≠ 0) :
    (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (d * (2 * k + 1)))) *
        expand (2 * d) (by omega) (pentagonalSeries R) =
      expand d hd (pentagonalSeries R) := by
  have hbase := congrArg (expand d hd) (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R))
  rw [map_mul, expand_expand_mul] at hbase
  have hmult : Multipliable (fun k : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * k + 1))) := by
    let m : ℕ → ℕ+ := fun k ↦ ⟨2 * k + 1, by omega⟩
    have hm : ∀ n : ℕ, {k : ℕ | (m k : ℕ) ≤ n}.Finite := fun n ↦
      (Set.finite_Iio (n + 1)).subset fun k hk ↦ by
        have hk' : 2 * k + 1 ≤ n := hk
        exact Set.mem_Iio.mpr (by omega)
    have h1 : Multipliable (fun k : ℕ ↦ expand (m k) (m k).ne_zero (1 - (X : R⟦X⟧))) :=
      PowerSeries.multipliable_expand hm (fun _ ↦ by simp)
    have heq : (fun k : ℕ ↦ expand (m k) (m k).ne_zero (1 - (X : R⟦X⟧))) =
        fun k : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * k + 1)) := by
      funext k
      simp [m]
    rwa [heq] at h1
  rw [PowerSeries.expand_tprod hmult d hd] at hbase
  have hexp : (fun k : ℕ ↦ expand d hd (1 - (X : R⟦X⟧) ^ (2 * k + 1))) =
      fun k : ℕ ↦ (1 - (X : R⟦X⟧) ^ (d * (2 * k + 1))) := by
    funext k
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [hexp] at hbase
  exact hbase

/-- Denominator-free generating-series identity for `2`-regular designated partitions:
`PD_2(X) * f_1 * f_3 * f_{12} = f_4 * f_6^2`. -/
theorem kRegularDesignatedSeries_two_mul_pentagonal (R : Type*) [CommRing R] :
    kRegularDesignatedSeries R 2 * pentagonalSeries R *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [← oddDesignatedSeries_eq_kRegularDesignatedSeries_two]
  have hf_prod :
      oddDesignatedSeries R *
          (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (1 * (2 * k + 1)))) *
          (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (2 * k + 1)))) *
          (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (3 * (2 * k + 1)))) =
        ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (2 * k + 1))) := by
    have hdvd0 := dvd_expand_designatedFactor_sub_one R
    have hdvd1 := dvd_one_sub_X_pow_mul_odd R (by decide : (1 : ℕ) ≠ 0)
    have hdvd2 := dvd_one_sub_X_pow_mul_odd R (by decide : (2 : ℕ) ≠ 0)
    have hdvd3 := dvd_one_sub_X_pow_mul_odd R (by decide : (3 : ℕ) ≠ 0)
    have hdvd01 : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣
        expand (2 * k + 1) (by omega) (designatedFactor R) *
          (1 - (X : R⟦X⟧) ^ (1 * (2 * k + 1))) - 1 := by
      intro d
      obtain ⟨B0, hB0⟩ := hdvd0 d
      obtain ⟨B1, hB1⟩ := hdvd1 d
      refine ⟨max B0 B1, fun k hk ↦ ?_⟩
      rw [show expand (2 * k + 1) (by omega) (designatedFactor R) *
            (1 - (X : R⟦X⟧) ^ (1 * (2 * k + 1))) - 1 =
          (expand (2 * k + 1) (by omega) (designatedFactor R) - 1) *
            (1 - (X : R⟦X⟧) ^ (1 * (2 * k + 1))) +
          ((1 - (X : R⟦X⟧) ^ (1 * (2 * k + 1))) - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left (hB0 k (le_of_max_le_left hk)) _)
        (hB1 k (le_of_max_le_right hk))
    have hdvd012 : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣
        expand (2 * k + 1) (by omega) (designatedFactor R) *
          (1 - (X : R⟦X⟧) ^ (1 * (2 * k + 1))) *
          (1 - (X : R⟦X⟧) ^ (2 * (2 * k + 1))) - 1 := by
      intro d
      obtain ⟨B01, hB01⟩ := hdvd01 d
      obtain ⟨B2, hB2⟩ := hdvd2 d
      refine ⟨max B01 B2, fun k hk ↦ ?_⟩
      rw [show expand (2 * k + 1) (by omega) (designatedFactor R) *
            (1 - (X : R⟦X⟧) ^ (1 * (2 * k + 1))) *
            (1 - (X : R⟦X⟧) ^ (2 * (2 * k + 1))) - 1 =
          (expand (2 * k + 1) (by omega) (designatedFactor R) *
            (1 - (X : R⟦X⟧) ^ (1 * (2 * k + 1))) - 1) *
            (1 - (X : R⟦X⟧) ^ (2 * (2 * k + 1))) +
          ((1 - (X : R⟦X⟧) ^ (2 * (2 * k + 1))) - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left (hB01 k (le_of_max_le_left hk)) _)
        (hB2 k (le_of_max_le_right hk))
    rw [oddDesignatedSeries_eq_tprod R,
      PowerSeries.tprod_mul_tprod hdvd0 hdvd1,
      PowerSeries.tprod_mul_tprod hdvd01 hdvd2,
      PowerSeries.tprod_mul_tprod hdvd012 hdvd3]
    congr 1
    funext k
    have hstep := congrArg (expand (2 * k + 1) (by omega)) (designatedFactor_mul_one_sub_poly R)
    simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul] at hstep
    simpa only [one_mul, mul_comm (2 * k + 1)] using hstep
  have hp1 : (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (1 * (2 * k + 1)))) *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) = pentagonalSeries R := by
    simpa using tprod_one_sub_mul_odd_mul_expand R (by decide : (1 : ℕ) ≠ 0)
  have hp2 : (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (2 * k + 1)))) *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
    simpa using tprod_one_sub_mul_odd_mul_expand R (by decide : (2 : ℕ) ≠ 0)
  have hp3 : (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (3 * (2 * k + 1)))) *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
    simpa using tprod_one_sub_mul_odd_mul_expand R (by decide : (3 : ℕ) ≠ 0)
  have hp6 : (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (2 * k + 1)))) *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
    simpa using tprod_one_sub_mul_odd_mul_expand R (by decide : (6 : ℕ) ≠ 0)
  set P1 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (1 * (2 * k + 1)))
  set P2 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (2 * k + 1)))
  set P3 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (3 * (2 * k + 1)))
  set P6 := ∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (2 * k + 1)))
  set f1 := pentagonalSeries R
  set f2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set f3 := expand 3 (NeZero.ne 3) (pentagonalSeries R)
  set f4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  set f6 := expand 6 (NeZero.ne 6) (pentagonalSeries R)
  set f12 := expand 12 (NeZero.ne 12) (pentagonalSeries R)
  have hmul : oddDesignatedSeries R * f1 * f3 * f12 * f2 = f4 * f6 ^ 2 * f2 := by
    calc
      oddDesignatedSeries R * f1 * f3 * f12 * f2
          = oddDesignatedSeries R * (P1 * f2) * (P3 * f6) * f12 * (P2 * f4) := by
              rw [hp1, hp2, hp3]
      _ = (oddDesignatedSeries R * P1 * P2 * P3) * (f2 * f4 * f6 * f12) := by ring
      _ = P6 * (f2 * f4 * f6 * f12) := by rw [hf_prod]
      _ = (P6 * f12) * f4 * f6 * f2 := by ring
      _ = f4 * f6 ^ 2 * f2 := by rw [hp6]; ring
  exact (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel hmul

/-- Generating function for `PD_2(n)`:
`∑ PD_2(n) X^n = f_4 * f_6^2 * (f_1 * f_3 * f_{12})⁻¹`. -/
theorem kRegularDesignatedSeries_two_eq_mul_ringInverse (R : Type*) [CommRing R] :
    kRegularDesignatedSeries R 2 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by
  have hu : IsUnit (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
      expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
    ((PowerSeries.isUnit_pentagonalSeries R).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 3))).mul
      (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 12))
  have h := congrArg (· * Ring.inverse (pentagonalSeries R *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
      expand 12 (NeZero.ne 12) (pentagonalSeries R)))
    (kRegularDesignatedSeries_two_mul_pentagonal R)
  have hl : kRegularDesignatedSeries R 2 * pentagonalSeries R *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) *
      Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R)) =
      kRegularDesignatedSeries R 2 := by
    rw [show kRegularDesignatedSeries R 2 * pentagonalSeries R *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) =
        kRegularDesignatedSeries R 2 *
          (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) by ring,
      mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  exact hl.symm.trans h

/-- Generating function for `PDO(n)`:
`∑ PDO(n) X^n = f_4 * f_6^2 * (f_1 * f_3 * f_{12})⁻¹`. -/
theorem oddDesignatedSeries_eq_mul_ringInverse (R : Type*) [CommRing R] :
    oddDesignatedSeries R =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by
  rw [oddDesignatedSeries_eq_kRegularDesignatedSeries_two]
  exact kRegularDesignatedSeries_two_eq_mul_ringInverse R

end Nat.Partition
