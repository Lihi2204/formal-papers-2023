module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer J. Franks, Pamela E. Harris,
   Kimberly Harry, Jan Kretschmann, Megan Vance, "Counting Parking Sequences and Parking
   Assortments Through Permutations", arXiv:2301.10830, https://arxiv.org/abs/2301.10830.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10830.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting Parking Sequences Through Permutations

This module formalizes Sections 1 and 2 of *Counting Parking Sequences and Parking Assortments
Through Permutations* (`arXiv:2301.10830`), proved under standard Lean axioms.

Given positive car lengths `y : Fin n → ℕ` and a spatial parking order `σ : Equiv.Perm (Fin n)`
from left to right along a one-way street of total length `∑ k, y k`, we define the contiguous
left-run starting index `seqLeftStart σ i` and car set `seqLeftCars σ i`. We prove the exact
interval characterization of `prefSetPS y hy σ i`, the single-car preference-set cardinality
formula, the parking-sequence outcome-fiber product formula, its unit-length specialization
recovering Spiro's formula (`Combinatorics.spiroSpan`), the total parking-sequence sum formula,
and concrete worked witnesses.

## Source correspondence

* Section 1 (`main.tex` lines 125–166, 191–215):
  - Figure 1: `parkingSeqOutcome_fig1`, `isParkingSequence_fig1`,
    `mem_parkingSequences_fig1`, `parkingSeqOrderPerm_fig1`, `not_isParkingSequence_fig1`,
    `notMem_parkingSequences_fig1`, `parkingSeqOutcome_fig1_collision`.
  - Theorem 1: `card_fiberPS`.
  - Unit-length specialization (`[knaple]` Proposition 3.1): `one_add_sum_seqLeftCars_constOne`,
    `card_fiberPS_constOne_eq_spiro`, `card_fiberPS_constOne_eq_card_parkingFunctions_outcome`.
  - Corollary 1: `card_parkingSequences_eq_sum_prod`.
* Section 2 (`main.tex` lines 294–425):
  - Definition 1 (`prefSetPS` from `Basic.lean`) and Example 1: `yEx1`, `σEx1`,
    `prefSetPS_ex1_0`–`6`, `card_fiberPS_ex1`.
  - Definition 2 (`L(y, \sigma_i)`): `seqLeftStart`, `seqLeftCars`, `seqLeftCars_eq_cases`.
  - Lemma 1: `mem_prefSetPS_iff_interval`, `prefSetPS_eq_Icc`,
    `lemma_prefSetPS_card`.
  - Example 2: `seqLeftCars_ex1_0`–`6`, `one_add_sum_seqLeftCars_ex1_vec`.
-/

public section

namespace Papers.arxiv_2301_10830

open Combinatorics

/-! ### Contiguous left-run index and car set -/

section LeftRunCars

/-- Smallest spatial index `t ≤ i.1` such that every car `σ k` with `t ≤ k.1 < i.1` arrived
strictly before car `σ i` (`σ k < σ i`). -/
def seqLeftStart {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ((Finset.range (i.1 + 1)).filter fun t ↦
    ∀ k : Fin n, t ≤ k.1 → k < i → σ k < σ i).min'
    ⟨i.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self i.1),
        fun _ hle hlt ↦ absurd hlt (not_lt_of_ge hle)⟩⟩

/-- Definitional unfolding of `seqLeftStart`. -/
theorem seqLeftStart_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    seqLeftStart σ i =
      ((Finset.range (i.1 + 1)).filter fun t ↦
        ∀ k : Fin n, t ≤ k.1 → k < i → σ k < σ i).min'
        ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self i.1),
          fun _ hle hlt ↦ absurd hlt (not_lt_of_ge hle)⟩⟩ := by rfl

private lemma seqLeftStart_mem_filter {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    seqLeftStart σ i ∈ (Finset.range (i.1 + 1)).filter fun t ↦
      ∀ k : Fin n, t ≤ k.1 → k < i → σ k < σ i := by
  rw [seqLeftStart_def]
  exact Finset.min'_mem _ _

/-- `seqLeftStart σ i` is bounded above by `i.1`. -/
theorem seqLeftStart_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    seqLeftStart σ i ≤ i.1 :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (seqLeftStart_mem_filter σ i)).1)

/-- `seqLeftStart σ i` is strictly less than `n`. -/
theorem seqLeftStart_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    seqLeftStart σ i < n :=
  lt_of_le_of_lt (seqLeftStart_le σ i) i.2

/-- At spatial index `0`, `seqLeftStart σ ⟨0, hn⟩ = 0`. -/
@[simp, grind =]
theorem seqLeftStart_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    seqLeftStart σ ⟨0, hn⟩ = 0 :=
  Nat.eq_zero_of_le_zero (seqLeftStart_le σ ⟨0, hn⟩)

/-- Every car `σ k` in `[seqLeftStart σ i, i)` arrived strictly before car `σ i`. -/
theorem lt_of_seqLeftStart_le {n : ℕ} {σ : Equiv.Perm (Fin n)} {i k : Fin n}
    (hle : seqLeftStart σ i ≤ k.1) (hlt : k < i) :
    σ k < σ i :=
  (Finset.mem_filter.mp (seqLeftStart_mem_filter σ i)).2 k hle hlt

/-- `seqLeftStart σ i ≤ t` holds if and only if every car `σ k` with `t ≤ k.1` and `k < i`
arrived strictly before car `σ i`. -/
theorem seqLeftStart_le_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} {t : ℕ} :
    seqLeftStart σ i ≤ t ↔ ∀ k : Fin n, t ≤ k.1 → k < i → σ k < σ i := by
  constructor
  · intro hle k hk hki
    exact lt_of_seqLeftStart_le (hle.trans hk) hki
  · intro hcond
    by_cases hti : i.1 ≤ t
    · exact (seqLeftStart_le σ i).trans hti
    · have hmem : t ∈ (Finset.range (i.1 + 1)).filter fun s ↦
          ∀ k : Fin n, s ≤ k.1 → k < i → σ k < σ i :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcond⟩
      rw [seqLeftStart_def]
      exact Finset.min'_le _ t hmem

/-- Whenever `0 < seqLeftStart σ i`, the car immediately preceding `seqLeftStart σ i` arrived
strictly after car `σ i`. -/
theorem gt_pred_seqLeftStart {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : 0 < seqLeftStart σ i) :
    σ i < σ ⟨seqLeftStart σ i - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (seqLeftStart_lt σ i)⟩ := by
  have hnot : ¬ seqLeftStart σ i ≤ seqLeftStart σ i - 1 := by omega
  rw [seqLeftStart_le_iff] at hnot
  push Not at hnot
  obtain ⟨k, hk1, hki, hkge⟩ := hnot
  have hk_lt : k.1 < seqLeftStart σ i := by
    by_contra hle
    exact absurd (lt_of_seqLeftStart_le (le_of_not_gt hle) hki) (not_lt_of_ge hkge)
  have hkeq : k = ⟨seqLeftStart σ i - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (seqLeftStart_lt σ i)⟩ := by
    rw [Fin.ext_iff]
    change k.1 = seqLeftStart σ i - 1
    omega
  have hne : σ k ≠ σ i := fun h ↦ absurd (σ.injective h) (ne_of_lt hki)
  rw [← hkeq]
  exact lt_of_le_of_ne hkge hne.symm

/-- If the car immediately to the left of `σ i` arrived after `σ i`, then
`seqLeftStart σ i = i.1`. -/
theorem seqLeftStart_eq_self_of_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : 0 < i.1)
    (hgt : σ i < σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.2⟩) :
    seqLeftStart σ i = i.1 := by
  refine le_antisymm (seqLeftStart_le σ i) ?_
  by_contra hlt
  have hle : seqLeftStart σ i ≤ i.1 - 1 := by omega
  have hklt : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.2⟩ : Fin n) < i := by
    rw [Fin.lt_def]
    change i.1 - 1 < i.1
    omega
  exact absurd (lt_of_seqLeftStart_le hle hklt) (not_lt_of_gt hgt)

/-- The set `L(y, σ_i)` of cars parked contiguously to the left of car `σ i` that arrived
strictly before car `σ i`. -/
def seqLeftCars {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ seqLeftStart σ i ≤ j.1 ∧ j < i).image σ

/-- Definitional unfolding of `seqLeftCars`. -/
theorem seqLeftCars_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    seqLeftCars σ i =
      (Finset.univ.filter fun j : Fin n ↦ seqLeftStart σ i ≤ j.1 ∧ j < i).image σ := by rfl

private lemma filter_seqLeftStart_eq_Ico {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ seqLeftStart σ i ≤ j.1 ∧ j < i) =
      Finset.Ico ⟨seqLeftStart σ i, seqLeftStart_lt σ i⟩ i := by
  ext j; simp [Finset.mem_Ico, Fin.le_def]

/-- At spatial index `0`, `seqLeftCars σ ⟨0, hn⟩ = ∅`. -/
@[simp, grind =]
theorem seqLeftCars_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    seqLeftCars σ ⟨0, hn⟩ = ∅ := by
  rw [seqLeftCars_def]; simp [Fin.lt_def]

/-- If car `σ_{i-1}` immediately to the left arrived after car `σ_i`, then
`seqLeftCars σ i = ∅`. -/
theorem seqLeftCars_eq_empty_of_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n} (hi : 0 < i.1)
    (hgt : σ i < σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.2⟩) :
    seqLeftCars σ i = ∅ := by
  rw [seqLeftCars_def, seqLeftStart_eq_self_of_gt σ hi hgt]
  ext k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro j hj1 hj2
  omega

/-- Membership characterization for `seqLeftCars σ i` via `seqLeftStart`. -/
theorem mem_seqLeftCars_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i k : Fin n} :
    k ∈ seqLeftCars σ i ↔ seqLeftStart σ i ≤ (σ.symm k).1 ∧ σ.symm k < i := by
  rw [seqLeftCars_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hj).2
  · intro hk
    exact ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, σ.apply_symm_apply k⟩

/-- Intrinsic characterization of `seqLeftCars σ i`: `k ∈ seqLeftCars σ i` if and only if
car `k` parks to the left of car `σ i` and every car parked from `k` up to `σ i` arrived strictly
before `σ i`. -/
theorem mem_seqLeftCars_iff_forall {n : ℕ} {σ : Equiv.Perm (Fin n)} {i k : Fin n} :
    k ∈ seqLeftCars σ i ↔ σ.symm k < i ∧ ∀ r : Fin n, σ.symm k ≤ r → r < i → σ r < σ i := by
  rw [mem_seqLeftCars_iff, seqLeftStart_le_iff, and_comm]
  exact and_congr_right fun _ ↦
    forall_congr' fun r ↦ by rw [Fin.le_def]

/-- Explicit three-case unfolding of `seqLeftCars σ i` into the left-boundary case `i.1 = 0`,
the descending-arrival case `σ i < σ_{i-1}`, and the contiguous left-run image. -/
theorem seqLeftCars_eq_cases {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    seqLeftCars σ i =
      if i.1 = 0 then ∅
      else if σ i < σ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.2⟩ then ∅
      else (Finset.Ico ⟨seqLeftStart σ i, seqLeftStart_lt σ i⟩ i).image σ := by
  split_ifs with h0 hgt
  · have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.2
    have hi0 : i = ⟨0, hn⟩ := Fin.ext h0
    rw [hi0, seqLeftCars_zero]
  · exact seqLeftCars_eq_empty_of_gt σ (Nat.pos_of_ne_zero h0) hgt
  · rw [seqLeftCars_def, filter_seqLeftStart_eq_Ico]

end LeftRunCars

/-! ### Preference intervals, fiber product formula, Spiro specialization, and sum formula -/

section FiberFormula

private lemma insert_Iio_pred_eq_Iio {n : ℕ} {p t : Fin n} (hp : p.1 + 1 = t.1) :
    Finset.Iio t = insert p (Finset.Iio p) := by
  ext j
  simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
  omega

private lemma partialSpotSum_succ_eq_add {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    {p t : Fin n} (hp : p.1 + 1 = t.1) :
    partialSpotSum y σ t = partialSpotSum y σ p + y (σ p) := by
  rw [partialSpotSum_def, partialSpotSum_def, insert_Iio_pred_eq_Iio hp,
    Finset.sum_insert (f := fun j ↦ y (σ j)) (by simp), add_comm]

private lemma partialSpotSum_add_le_of_lt_fin {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    {a b : Fin n} (hab : a < b) :
    partialSpotSum y σ a + y (σ a) ≤ partialSpotSum y σ b := by
  rw [partialSpotSum_def, partialSpotSum_def]
  have hsub : insert a (Finset.Iio a) ⊆ Finset.Iio b := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_Iio.mpr hab
    · exact Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp hk') hab)
  rw [add_comm, ← Finset.sum_insert (f := fun j ↦ y (σ j)) (by simp)]
  exact Finset.sum_le_sum_of_subset hsub

/-- Exact spot-interval characterization of `prefSetPS y hy σ i`: `a ∈ prefSetPS y hy σ i` if
and only if `∑ j ∈ Finset.Iio ⟨seqLeftStart σ i, ...⟩, y (σ j) ≤ a.1` and
`a ≤ partialSpotFin hy σ i`. -/
theorem mem_prefSetPS_iff_interval {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k}
    {σ : Equiv.Perm (Fin n)} {i : Fin n} {a : Fin (∑ k, y k)} :
    a ∈ prefSetPS y hy σ i ↔
      ∑ j ∈ Finset.Iio ⟨seqLeftStart σ i, seqLeftStart_lt σ i⟩, y (σ j) ≤ a.1 ∧
        a ≤ partialSpotFin hy σ i := by
  let tFin : Fin n := ⟨seqLeftStart σ i, seqLeftStart_lt σ i⟩
  have ht_le : tFin ≤ i := seqLeftStart_le σ i
  rw [mem_prefSetPS_iff_forall_mem, ← partialSpotSum_def y σ tFin]
  constructor
  · rintro ⟨ha_le, hocc⟩
    refine ⟨?_, ha_le⟩
    by_cases ht0 : seqLeftStart σ i = 0
    · have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.2
      have htFin0 : tFin = ⟨0, hn⟩ := Fin.ext ht0
      rw [htFin0, partialSpotSum_zero]
      exact Nat.zero_le a.1
    · have htpos : 0 < seqLeftStart σ i := Nat.pos_of_ne_zero ht0
      let p : Fin n :=
        ⟨seqLeftStart σ i - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (seqLeftStart_lt σ i)⟩
      have hp_succ : p.1 + 1 = tFin.1 := by
        change seqLeftStart σ i - 1 + 1 = seqLeftStart σ i
        omega
      have hsum_t : partialSpotSum y σ tFin = partialSpotSum y σ p + y (σ p) :=
        partialSpotSum_succ_eq_add y σ hp_succ
      by_contra hlt_a
      have hlt_a' : a.1 < partialSpotSum y σ p + y (σ p) := by
        rw [← hsum_t]
        exact lt_of_not_ge hlt_a
      have hy_pos : 0 < y (σ p) := hy (σ p)
      have hsum_ti : partialSpotSum y σ tFin ≤ partialSpotSum y σ i :=
        (partialSpotSum_strictMono hy σ).monotone ht_le
      let sVal : ℕ := partialSpotSum y σ p + y (σ p) - 1
      have hs_lt_sum : sVal < ∑ k, y k := by
        have hi_lt := partialSpotSum_lt_sum hy σ i
        omega
      let s : Fin (∑ k, y k) := ⟨sVal, hs_lt_sum⟩
      have has : a ≤ s := by
        rw [Fin.le_def]
        change a.1 ≤ sVal
        omega
      have hsi : s < partialSpotFin hy σ i := by
        rw [Fin.lt_def, val_partialSpotFin]
        change sVal < partialSpotSum y σ i
        omega
      have hs_block : s ∈ carSpots (partialSpotFin hy σ p) (y (σ p)) := by
        rw [mem_carSpots, val_partialSpotFin]
        change partialSpotSum y σ p ≤ sVal ∧ sVal < partialSpotSum y σ p + y (σ p)
        omega
      have hs_occ : s ∈ occupiedBeforeOrder hy σ i := hocc s has hsi
      have hσ_lt : σ p < σ i := (mem_occupiedBeforeOrder_iff_of_carSpots hs_block).mp hs_occ
      exact absurd (gt_pred_seqLeftStart σ htpos) (not_lt_of_gt hσ_lt)
  · rintro ⟨hlo, ha_le⟩
    refine ⟨ha_le, fun s has hsi ↦ ?_⟩
    have hs_lt : s.1 < partialSpotSum y σ i := by
      rwa [Fin.lt_def, val_partialSpotFin] at hsi
    obtain ⟨j, hji, hsj⟩ := exists_carSpots_of_lt_partialSpotSum hy σ hs_lt
    have hs_ub : s.1 < partialSpotSum y σ j + y (σ j) := by
      have hmem := (mem_carSpots.mp hsj).2
      rwa [val_partialSpotFin] at hmem
    have htj : tFin ≤ j := by
      by_contra hnot
      have hj_lt : j < tFin := lt_of_not_ge hnot
      have hle_t := partialSpotSum_add_le_of_lt_fin y σ hj_lt
      have ha_le_s : a.1 ≤ s.1 := has
      omega
    have hσ_lt : σ j < σ i := lt_of_seqLeftStart_le htj hji
    exact (mem_occupiedBeforeOrder_iff_of_carSpots hsj).mpr hσ_lt

/-- Exact closed interval description of `prefSetPS y hy σ i` inside `Fin (∑ k, y k)`. -/
theorem prefSetPS_eq_Icc {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    prefSetPS y hy σ i =
      Finset.Icc (partialSpotFin hy σ ⟨seqLeftStart σ i, seqLeftStart_lt σ i⟩)
        (partialSpotFin hy σ i) := by
  ext a
  rw [mem_prefSetPS_iff_interval, Finset.mem_Icc, Fin.le_def (a := partialSpotFin _ _ _),
    val_partialSpotFin, partialSpotSum_def]

private lemma card_fin_Icc {m : ℕ} {a b : Fin m} : (Finset.Icc a b).card = b.1 + 1 - a.1 := by
  have hbij : (Finset.Icc a b).card = (Finset.Icc a.1 b.1).card := Finset.card_bij (fun s _ ↦ s.1)
    (fun _ hs ↦ Finset.mem_Icc.mpr ⟨Fin.le_def.mp (Finset.mem_Icc.mp hs).1,
      Fin.le_def.mp (Finset.mem_Icc.mp hs).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 b.2⟩,
      Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (Finset.mem_Icc.mp hk).1,
        Fin.le_def.mpr (Finset.mem_Icc.mp hk).2⟩, rfl⟩)
  rw [hbij, Nat.card_Icc]

/-- For every spatial index `i : Fin n`, the cardinality of the single-car parking-sequence
preference set `prefSetPS y hy σ i` equals `1 + ∑ k ∈ seqLeftCars σ i, y k`. -/
theorem lemma_prefSetPS_card {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (prefSetPS y hy σ i).card = 1 + ∑ k ∈ seqLeftCars σ i, y k := by
  let tFin : Fin n := ⟨seqLeftStart σ i, seqLeftStart_lt σ i⟩
  have ht_le : tFin ≤ i := seqLeftStart_le σ i
  rw [prefSetPS_eq_Icc, card_fin_Icc, val_partialSpotFin, val_partialSpotFin]
  have hsub : Finset.Iio tFin ⊆ Finset.Iio i := fun _ hj ↦
    Finset.mem_Iio.mpr (lt_of_lt_of_le (Finset.mem_Iio.mp hj) ht_le)
  have hsdiff : Finset.Iio i \ Finset.Iio tFin = Finset.Ico tFin i := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_not_gt h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, not_lt_of_ge h1⟩⟩
  have hsum_split :
      ∑ j ∈ Finset.Ico tFin i, y (σ j) + ∑ j ∈ Finset.Iio tFin, y (σ j) =
        ∑ j ∈ Finset.Iio i, y (σ j) := by
    rw [← hsdiff]; exact Finset.sum_sdiff hsub
  have hsum_cars : ∑ k ∈ seqLeftCars σ i, y k = ∑ j ∈ Finset.Ico tFin i, y (σ j) := by
    rw [seqLeftCars_def, filter_seqLeftStart_eq_Ico]
    exact Finset.sum_image fun _ _ _ _ h ↦ σ.injective h
  dsimp only [tFin] at hsum_split hsum_cars
  rw [partialSpotSum_def, partialSpotSum_def, ← hsum_split, ← hsum_cars]
  omega

/-- For positive car lengths `y` and any spatial order permutation `σ`, the cardinality of the
parking-sequence outcome fiber `fiberPS y σ` equals
`∏ i : Fin n, (1 + ∑ k ∈ seqLeftCars σ i, y k)`. -/
theorem card_fiberPS {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k) (σ : Equiv.Perm (Fin n)) :
    (fiberPS y σ).card = ∏ i : Fin n, (1 + ∑ k ∈ seqLeftCars σ i, y k) := by
  rw [card_fiberPS_eq_prod_card_prefSetPS y hy σ]
  exact Finset.prod_congr rfl fun i _ ↦ lemma_prefSetPS_card y hy σ i

private lemma card_fin_Ico {n : ℕ} {a b : Fin n} : (Finset.Ico a b).card = b.1 - a.1 := by
  have hbij : (Finset.Ico a b).card = (Finset.Ico a.1 b.1).card := Finset.card_bij (fun s _ ↦ s.1)
    (fun _ hs ↦ Finset.mem_Ico.mpr ⟨Fin.le_def.mp (Finset.mem_Ico.mp hs).1,
      Fin.lt_def.mp (Finset.mem_Ico.mp hs).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_Ico.mp hk).2 b.2⟩,
      Finset.mem_Ico.mpr ⟨Fin.le_def.mpr (Finset.mem_Ico.mp hk).1,
        Fin.lt_def.mpr (Finset.mem_Ico.mp hk).2⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

/-- For unit car lengths, `1 + ∑ _ ∈ seqLeftCars σ i, 1` equals Spiro's left-weak-record span
`Combinatorics.spiroSpan σ i`. -/
theorem one_add_sum_seqLeftCars_constOne {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    1 + ∑ _ ∈ seqLeftCars σ i, (1 : ℕ) = spiroSpan σ i := by
  have hsum : 1 + ∑ _ ∈ seqLeftCars σ i, (1 : ℕ) = i.1 + 1 - seqLeftStart σ i := by
    rw [seqLeftCars_def, filter_seqLeftStart_eq_Ico,
      Finset.sum_image fun _ _ _ _ h ↦ σ.injective h, Finset.sum_const, smul_eq_mul,
      mul_one, card_fin_Ico]
    change 1 + (i.1 - seqLeftStart σ i) = i.1 + 1 - seqLeftStart σ i
    have hle : seqLeftStart σ i ≤ i.1 := seqLeftStart_le σ i
    omega
  rw [hsum]
  refine le_antisymm ?_ ?_
  · refine le_spiroSpan_iff.mpr ⟨Nat.sub_le _ _, fun r hr1 hr2 ↦ ?_⟩
    have hle_t : seqLeftStart σ i ≤ r.1 := by
      have hle : seqLeftStart σ i ≤ i.1 := seqLeftStart_le σ i
      omega
    rcases lt_or_eq_of_le hr2 with hr_lt | hr_eq
    · exact le_of_lt (lt_of_seqLeftStart_le hle_t hr_lt)
    · rw [Fin.ext hr_eq]
  · have hsp_le : spiroSpan σ i ≤ i.1 + 1 := spiroSpan_le σ i
    have hsp_ge : 1 ≤ spiroSpan σ i := one_le_spiroSpan σ i
    have hcond := (le_spiroSpan_iff.mp (le_refl (spiroSpan σ i))).2
    have hstart : seqLeftStart σ i ≤ i.1 + 1 - spiroSpan σ i := by
      refine seqLeftStart_le_iff.mpr fun k hk hki ↦ ?_
      have hle_k : σ k ≤ σ i := hcond k hk (le_of_lt hki)
      have hne_k : σ k ≠ σ i := fun h ↦ absurd (σ.injective h) (ne_of_lt hki)
      exact lt_of_le_of_ne hle_k hne_k
    have hle_i : seqLeftStart σ i ≤ i.1 := seqLeftStart_le σ i
    omega

/-- Specialization of `card_fiberPS` to unit car lengths `y = fun _ ↦ 1`, recovering Spiro's
outcome-fiber product formula `∏ i : Fin n, spiroSpan σ i`. -/
theorem card_fiberPS_constOne_eq_spiro {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (fiberPS (fun _ : Fin n ↦ 1) σ).card = ∏ i : Fin n, spiroSpan σ i := by
  rw [card_fiberPS _ (fun _ ↦ Nat.zero_lt_one) σ]
  exact Finset.prod_congr rfl fun i _ ↦ one_add_sum_seqLeftCars_constOne σ i

/-- Direct bijection between the unit-length parking-sequence outcome fiber
`fiberPS (fun _ ↦ 1) σ` and the classical parking-function fiber for `parkingOutcomePerm` over
`σ.symm`, matching `Combinatorics.card_parkingFunctions_outcome_eq σ.symm`. -/
theorem card_fiberPS_constOne_eq_card_parkingFunctions_outcome {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (fiberPS (fun _ : Fin n ↦ 1) σ).card =
      ((parkingFunctions n).attach.filter fun x ↦
        parkingOutcomePerm x.1 (mem_parkingFunctions.mp x.2) = σ.symm).card := by
  refine Finset.card_bij
    (fun x hx ↦ ⟨castUnitPref x, mem_parkingFunctions.mpr
      ((isParkingSequence_constOne_iff x).mp (mem_fiberPS.mp hx).1)⟩)
    (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ by
      have h' : castUnitPref _ = castUnitPref _ := congrArg Subtype.val h
      simpa only [uncastUnitPref_castUnitPref] using congrArg uncastUnitPref h')
    (fun x hx ↦ ?_)
  · obtain ⟨hx_ps, hσ⟩ := mem_fiberPS.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    rw [← parkingSeqOrderPerm_constOne_symm hx_ps, hσ]
  · obtain ⟨_, hperm⟩ := Finset.mem_filter.mp hx
    let x' : Fin n → Fin (∑ _ : Fin n, 1) := uncastUnitPref x.1
    have hx'_pf : IsParkingFunction (castUnitPref x') := by
      simpa only [x', castUnitPref_uncastUnitPref] using mem_parkingFunctions.mp x.2
    have hx'_ps : IsParkingSequence (fun _ : Fin n ↦ 1) x' :=
      (isParkingSequence_constOne_iff x').mpr hx'_pf
    have hperm' : parkingSeqOrderPerm hx'_ps = σ := by
      apply Equiv.symm_bijective.injective
      rw [parkingSeqOrderPerm_constOne_symm hx'_ps]
      simpa only [x', castUnitPref_uncastUnitPref] using hperm
    refine ⟨x', mem_fiberPS.mpr ⟨hx'_ps, hperm'⟩, Subtype.ext ?_⟩
    simp [x']

/-- Total enumeration of parking sequences: for positive car lengths `y : Fin n → ℕ`,
`(parkingSequences y).card` equals
`∑ σ : Equiv.Perm (Fin n), ∏ i, (1 + ∑ k ∈ seqLeftCars σ i, y k)`. -/
theorem card_parkingSequences_eq_sum_prod {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k) :
    (parkingSequences y).card =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (1 + ∑ k ∈ seqLeftCars σ i, y k) := by
  rw [← sum_card_fiberPS_eq_card_parkingSequences y]
  exact Finset.sum_congr rfl fun σ _ ↦ card_fiberPS y hy σ

end FiberFormula

/-! ### Concrete witnesses -/

section Examples

private lemma parkingSeqOutcome_fig1_0 :
    parkingSeqOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩] ⟨0, by decide⟩ =
      some ⟨2, by decide⟩ := by
  rw [parkingSeqOutcome_eq_some_iff]
  refine ⟨by decide, fun h ↦ ?_, fun _ h1 h2 ↦ ?_, by decide, ?_⟩
  · obtain ⟨k, hk, _⟩ := mem_parkingSeqOccupiedBefore.mp h
    exact absurd hk (not_lt_of_ge (Fin.zero_le k))
  · exfalso; change 2 ≤ _ at h1; change _ < 2 at h2; omega
  · refine Finset.disjoint_right.mpr fun _ h _ ↦ ?_
    obtain ⟨k, hk, _⟩ := mem_parkingSeqOccupiedBefore.mp h
    exact absurd hk (not_lt_of_ge (Fin.zero_le k))

private lemma fig1_occ1 {s : Fin (∑ i : Fin 3, ![1, 2, 1] i)}
    (h : s ∈ parkingSeqOccupiedBefore (![1, 2, 1] : Fin 3 → ℕ)
      ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩] ⟨1, by decide⟩) : 2 ≤ s.1 := by
  obtain ⟨k, hk, p, hkp, hsp⟩ := mem_parkingSeqOccupiedBefore.mp h
  have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp hk))
  subst hk0; rw [parkingSeqOutcome_fig1_0, Option.some.injEq] at hkp; subst hkp
  rw [mem_carSpots] at hsp; change 2 ≤ s.1 ∧ _ at hsp; exact hsp.1

private lemma parkingSeqOutcome_fig1_1 :
    parkingSeqOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩] ⟨1, by decide⟩ =
      some ⟨0, by decide⟩ := by
  rw [parkingSeqOutcome_eq_some_iff]
  refine ⟨by decide, fun h ↦ ?_, fun _ _ h2 ↦ ?_, by decide, ?_⟩
  · have := fig1_occ1 h; change 2 ≤ 0 at this; omega
  · exfalso; change _ < 0 at h2; omega
  · refine Finset.disjoint_left.mpr fun s hs h ↦ ?_
    rw [mem_carSpots] at hs; have := fig1_occ1 h; change 0 ≤ s.1 ∧ s.1 < 2 at hs; omega

private lemma fig1_occ2 {s : Fin (∑ i : Fin 3, ![1, 2, 1] i)}
    (h : s ∈ parkingSeqOccupiedBefore (![1, 2, 1] : Fin 3 → ℕ)
      ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩] ⟨2, by decide⟩) : s.1 < 3 := by
  obtain ⟨k, hk, p, hkp, hsp⟩ := mem_parkingSeqOccupiedBefore.mp h
  have hk' : k.1 < 2 := Fin.lt_def.mp hk
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk') with hk0 | hk1
  · have hk0' : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hk0)
    subst hk0'; rw [parkingSeqOutcome_fig1_0, Option.some.injEq] at hkp; subst hkp
    rw [mem_carSpots] at hsp; change 2 ≤ s.1 ∧ s.1 < 3 at hsp; exact hsp.2
  · have hk1' : k = ⟨1, by decide⟩ := Fin.ext hk1
    subst hk1'; rw [parkingSeqOutcome_fig1_1, Option.some.injEq] at hkp; subst hkp
    rw [mem_carSpots] at hsp; change 0 ≤ s.1 ∧ s.1 < 2 at hsp; omega

private lemma parkingSeqOutcome_fig1_2 :
    parkingSeqOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩] ⟨2, by decide⟩ =
      some ⟨3, by decide⟩ := by
  rw [parkingSeqOutcome_eq_some_iff]
  refine ⟨by decide, fun h ↦ ?_, fun _ h1 h2 ↦ ?_, by decide, ?_⟩
  · have := fig1_occ2 h; change 3 < 3 at this; omega
  · exfalso; change 3 ≤ _ at h1; change _ < 3 at h2; omega
  · refine Finset.disjoint_left.mpr fun s hs h ↦ ?_
    rw [mem_carSpots] at hs; have := fig1_occ2 h; change 3 ≤ s.1 ∧ s.1 < 4 at hs; omega

/-- Exact parked spots for the positive witness `(2, 0, 3)` with `y = ![1, 2, 1]`:
`![some 2, some 0, some 3]` (spots `3, 1, 4` in 1-indexing). -/
theorem parkingSeqOutcome_fig1 :
    parkingSeqOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩] =
      ![some ⟨2, by decide⟩, some ⟨0, by decide⟩, some ⟨3, by decide⟩] := by
  funext i; fin_cases i
  · exact parkingSeqOutcome_fig1_0
  · exact parkingSeqOutcome_fig1_1
  · exact parkingSeqOutcome_fig1_2

/-- For `y = (1, 2, 1)`, the preference tuple `(2, 0, 3)` (`(3, 1, 4)` in 1-indexing) is a valid
parking sequence. -/
theorem isParkingSequence_fig1 :
    IsParkingSequence (![1, 2, 1] : Fin 3 → ℕ)
      ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩] := by
  refine isParkingSequence_iff.mpr ⟨fun i ↦ by fin_cases i <;> decide, fun i ↦ ?_⟩
  rw [parkingSeqOutcome_fig1]; fin_cases i <;> decide

/-- Membership of the positive witness `(2, 0, 3)` in `parkingSequences ![1, 2, 1]`. -/
theorem mem_parkingSequences_fig1 :
    (![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩] :
        Fin 3 → Fin (∑ i : Fin 3, ![1, 2, 1] i)) ∈
      parkingSequences (![1, 2, 1] : Fin 3 → ℕ) :=
  mem_parkingSequences.mpr isParkingSequence_fig1

/-- Spatial parking order for the positive witness `(2, 0, 3)` with `y = ![1, 2, 1]`:
`![1, 0, 2]` (cars `2, 1, 3` in 1-indexing). -/
theorem parkingSeqOrderPerm_fig1 :
    (fun j : Fin 3 ↦ parkingSeqOrderPerm isParkingSequence_fig1 j) = ![1, 0, 2] := by
  have hperm : parkingSeqOrderPerm isParkingSequence_fig1 = Equiv.swap 0 1 := by
    refine (parkingSeqOrderPerm_eq_iff isParkingSequence_fig1 (Equiv.swap 0 1)).mpr fun j ↦ ?_
    rw [parkingSeqOutcome_fig1]; fin_cases j <;> decide
  funext j; rw [hperm]; fin_cases j <;> decide

/-- For `y = (1, 2, 1)`, the preference tuple `(1, 0, 0)` (`(2, 1, 1)` in 1-indexing) is not a
parking sequence due to a collision. -/
theorem not_isParkingSequence_fig1 :
    ¬ IsParkingSequence (![1, 2, 1] : Fin 3 → ℕ)
      ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] :=
  not_isParkingSequence_collision_fin3

/-- Non-membership of the collision witness `(1, 0, 0)` in `parkingSequences ![1, 2, 1]`. -/
theorem notMem_parkingSequences_fig1 :
    (![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] :
        Fin 3 → Fin (∑ i : Fin 3, ![1, 2, 1] i)) ∉
      parkingSequences (![1, 2, 1] : Fin 3 → ℕ) :=
  notMem_parkingSequences_collision_fin3

/-- Exact outcome vector for the collision witness `(1, 0, 0)` with `y = ![1, 2, 1]`:
car `0` parks at `1`, car `1` fails (`none`), and car `2` parks at `0`. -/
theorem parkingSeqOutcome_fig1_collision :
    parkingSeqOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] =
      ![some ⟨1, by decide⟩, none, some ⟨0, by decide⟩] :=
  parkingSeqOutcome_collision_fin3

/-- Worked car-length vector `y = (1, 6, 5, 5, 3, 2, 2)`. -/
def yEx1 : Fin 7 → ℕ := ![1, 6, 5, 5, 3, 2, 2]

/-- Definitional unfolding of `yEx1`. -/
theorem yEx1_def : yEx1 = ![1, 6, 5, 5, 3, 2, 2] := by rfl

/-- Positivity of every car length in `yEx1`. -/
theorem hyEx1 : ∀ k : Fin 7, 0 < yEx1 k := fun k ↦ by fin_cases k <;> decide

/-- Total street length `∑ k, yEx1 k = 24`. -/
theorem sum_yEx1 : ∑ k : Fin 7, yEx1 k = 24 := by decide

/-- Worked spatial order permutation `σ = ![1, 3, 4, 6, 2, 5, 0]` (`2457361` in 1-indexing). -/
def σEx1 : Equiv.Perm (Fin 7) where
  toFun := ![1, 3, 4, 6, 2, 5, 0]
  invFun := ![6, 0, 4, 1, 2, 5, 3]
  left_inv := by decide
  right_inv := by decide

/-- One-line values of `σEx1`: `![1, 3, 4, 6, 2, 5, 0]`. -/
theorem σEx1_apply_vec : (fun i : Fin 7 ↦ σEx1 i) = ![1, 3, 4, 6, 2, 5, 0] := by
  funext i; fin_cases i <;> rfl

/-- One-line values of `σEx1.symm`: `![6, 0, 4, 1, 2, 5, 3]`. -/
theorem σEx1_symm_apply_vec : (fun k : Fin 7 ↦ σEx1.symm k) = ![6, 0, 4, 1, 2, 5, 3] := by
  funext k; fin_cases k <;> rfl

private lemma prefSetPS_ex1_eq_Icc_nat (i : Fin 7) (lo hi : ℕ)
    (hstart : ∑ j ∈ Finset.Iio ⟨seqLeftStart σEx1 i, seqLeftStart_lt σEx1 i⟩,
      yEx1 (σEx1 j) = lo)
    (hspot : partialSpotSum yEx1 σEx1 i = hi)
    (hlo : lo < ∑ k : Fin 7, yEx1 k) (hhi : hi < ∑ k : Fin 7, yEx1 k) :
    prefSetPS yEx1 hyEx1 σEx1 i = Finset.Icc ⟨lo, hlo⟩ ⟨hi, hhi⟩ := by
  ext a
  rw [mem_prefSetPS_iff_interval, hstart, Finset.mem_Icc, Fin.le_def, Fin.le_def,
    val_partialSpotFin, hspot]
  rfl

private lemma prefSetPS_ex1_eq_singleton_nat (i : Fin 7) (p : ℕ)
    (hstart : ∑ j ∈ Finset.Iio ⟨seqLeftStart σEx1 i, seqLeftStart_lt σEx1 i⟩,
      yEx1 (σEx1 j) = p)
    (hspot : partialSpotSum yEx1 σEx1 i = p) (hp : p < ∑ k : Fin 7, yEx1 k) :
    prefSetPS yEx1 hyEx1 σEx1 i = {⟨p, hp⟩} := by
  rw [prefSetPS_ex1_eq_Icc_nat i p p hstart hspot hp hp, Finset.Icc_self]

/-- Preference set at spatial index `0`: `{0}` (`{1}` in 1-indexing). -/
theorem prefSetPS_ex1_0 : prefSetPS yEx1 hyEx1 σEx1 0 = {⟨0, by decide⟩} :=
  prefSetPS_ex1_eq_singleton_nat 0 0 (by decide) (by rw [partialSpotSum_def]; decide) _

/-- Preference set at spatial index `1`: `Icc 0 6` (`{1,…,7}` in 1-indexing). -/
theorem prefSetPS_ex1_1 :
    prefSetPS yEx1 hyEx1 σEx1 1 = Finset.Icc ⟨0, by decide⟩ ⟨6, by decide⟩ :=
  prefSetPS_ex1_eq_Icc_nat 1 0 6 (by decide) (by rw [partialSpotSum_def]; decide) _ _

/-- Preference set at spatial index `2`: `Icc 0 11` (`{1,…,12}` in 1-indexing). -/
theorem prefSetPS_ex1_2 :
    prefSetPS yEx1 hyEx1 σEx1 2 = Finset.Icc ⟨0, by decide⟩ ⟨11, by decide⟩ :=
  prefSetPS_ex1_eq_Icc_nat 2 0 11 (by decide) (by rw [partialSpotSum_def]; decide) _ _

/-- Preference set at spatial index `3`: `Icc 0 14` (`{1,…,15}` in 1-indexing). -/
theorem prefSetPS_ex1_3 :
    prefSetPS yEx1 hyEx1 σEx1 3 = Finset.Icc ⟨0, by decide⟩ ⟨14, by decide⟩ :=
  prefSetPS_ex1_eq_Icc_nat 3 0 14 (by decide) (by rw [partialSpotSum_def]; decide) _ _

/-- Preference set at spatial index `4`: `{16}` (`{17}` in 1-indexing). -/
theorem prefSetPS_ex1_4 : prefSetPS yEx1 hyEx1 σEx1 4 = {⟨16, by decide⟩} :=
  prefSetPS_ex1_eq_singleton_nat 4 16 (by decide) (by rw [partialSpotSum_def]; decide) _

/-- Preference set at spatial index `5`: `Icc 16 21` (`{17,…,22}` in 1-indexing). -/
theorem prefSetPS_ex1_5 :
    prefSetPS yEx1 hyEx1 σEx1 5 = Finset.Icc ⟨16, by decide⟩ ⟨21, by decide⟩ :=
  prefSetPS_ex1_eq_Icc_nat 5 16 21 (by decide) (by rw [partialSpotSum_def]; decide) _ _

/-- Preference set at spatial index `6`: `{23}` (`{24}` in 1-indexing). -/
theorem prefSetPS_ex1_6 : prefSetPS yEx1 hyEx1 σEx1 6 = {⟨23, by decide⟩} :=
  prefSetPS_ex1_eq_singleton_nat 6 23 (by decide) (by rw [partialSpotSum_def]; decide) _

/-- Left-run car set at spatial index `0`: `∅`. -/
theorem seqLeftCars_ex1_0 : seqLeftCars σEx1 0 = ∅ := by decide

/-- Left-run car set at spatial index `1`: `{1}` (`{2}` in 1-indexing). -/
theorem seqLeftCars_ex1_1 : seqLeftCars σEx1 1 = {1} := by decide

/-- Left-run car set at spatial index `2`: `{1, 3}` (`{2, 4}` in 1-indexing). -/
theorem seqLeftCars_ex1_2 : seqLeftCars σEx1 2 = {1, 3} := by decide

/-- Left-run car set at spatial index `3`: `{1, 3, 4}` (`{2, 4, 5}` in 1-indexing). -/
theorem seqLeftCars_ex1_3 : seqLeftCars σEx1 3 = {1, 3, 4} := by decide

/-- Left-run car set at spatial index `4`: `∅`. -/
theorem seqLeftCars_ex1_4 : seqLeftCars σEx1 4 = ∅ := by decide

/-- Left-run car set at spatial index `5`: `{2}` (`{3}` in 1-indexing). -/
theorem seqLeftCars_ex1_5 : seqLeftCars σEx1 5 = {2} := by decide

/-- Left-run car set at spatial index `6`: `∅`. -/
theorem seqLeftCars_ex1_6 : seqLeftCars σEx1 6 = ∅ := by decide

/-- Preference-set cardinalities for `(yEx1, σEx1)`: `1, 7, 12, 15, 1, 6, 1`. -/
theorem one_add_sum_seqLeftCars_ex1_vec :
    (fun i : Fin 7 ↦ 1 + ∑ k ∈ seqLeftCars σEx1 i, yEx1 k) = ![1, 7, 12, 15, 1, 6, 1] := by
  funext i; fin_cases i <;> decide

/-- Exact cardinality of the worked parking-sequence fiber: `(fiberPS yEx1 σEx1).card = 7560`. -/
theorem card_fiberPS_ex1 : (fiberPS yEx1 σEx1).card = 7560 := by
  rw [card_fiberPS yEx1 hyEx1 σEx1]; decide

end Examples

end Papers.arxiv_2301_10830
