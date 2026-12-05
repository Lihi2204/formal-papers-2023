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

public import PaperLib.Combinatorics.ParkingFunction.ParkingAssortment

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Outcome Fibers and Single-Car Preference Sets for Parking Sequences and Assortments

This module sets up the core combinatorial infrastructure for *Counting Parking Sequences and
Parking Assortments Through Permutations* (`arXiv:2301.10830`), proved under standard Lean
axioms.

Given positive car lengths `y : Fin n → ℕ` and a spatial parking order `σ : Equiv.Perm (Fin n)`
along a one-way street of total length `∑ k, y k`, each car `σ i` parks at the zero-indexed
cumulative spot `partialSpotSum y σ i = ∑ j ∈ Finset.Iio i, y (σ j)` (corresponding to `P(i)`
in 1-indexed notation). We formalize:

* **Partial spot sums (`partialSpotSum`, `partialSpotFin`)** and pairwise disjointness of the
  placed blocks `carSpots (partialSpotFin hy σ j) (y (σ j))`.
* **Outcome fibers (`fiberPS`, `fiberPA`)** of the spatial order maps `outcomePS` and
  `outcomePA`, together with the fiberwise partitions summing to `(parkingSequences y).card` and
  `(parkingAssortments y).card`.
* **Prior occupied spots (`occupiedBeforeOrder`)** at spatial position `i`, matching
  `parkingSeqOccupiedBefore` and `parkingAssortOccupiedBefore`, together with street-partition
  bridge lemmas.
* **Single-car preference sets (`prefSetPS`, `prefSetPA`)** (Definitions 1 and 3), the Cartesian
  product decomposition of `fiberPS y σ` and `fiberPA y σ`, and the upper bound
  `1 + partialSpotSum y σ i` from the closing Remark.

## Source correspondence

* Section 1 (`\Out_{\PS_n(\y)}^{-1}(\sigma)` and `\Out_{\PA_n(\y)}^{-1}(\sigma)`),
  Definitions 1 and 3 (`\Pref{\PS_n}(\sigma_i)` and `\Pref{\PA_n}(\sigma_i)`), and the closing
  Remark (`main.tex` lines 655–657).
-/

public section

namespace Papers.arxiv_2301_10830

open Combinatorics

/-! ### Partial spot sums -/

section PartialSpotSums

/-- Zero-indexed cumulative spot at which the `i`-th car `σ i` from left to right parks under
spatial order `σ : Equiv.Perm (Fin n)` and car lengths `y : Fin n → ℕ`. -/
def partialSpotSum {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.Iio i, y (σ j)

/-- Definitional unfolding of `partialSpotSum`. -/
theorem partialSpotSum_def {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    partialSpotSum y σ i = ∑ j ∈ Finset.Iio i, y (σ j) := by rfl

/-- At spatial index `0`, the partial spot sum is `0`. -/
@[simp, grind =]
theorem partialSpotSum_zero {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    partialSpotSum y σ ⟨0, hn⟩ = 0 := by
  rw [partialSpotSum_def]
  have hempty : Finset.Iio (⟨0, hn⟩ : Fin n) = ∅ := by ext j; simp [Fin.lt_def]
  rw [hempty, Finset.sum_empty]

/-- For positive car lengths, every partial spot sum is strictly less than `∑ k, y k`. -/
theorem partialSpotSum_lt_sum {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    partialSpotSum y σ i < ∑ k, y k :=
  sum_Iio_lt_sum hy σ i

private lemma partialSpotSum_add_le_of_lt {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    {a b : Fin n} (hab : a < b) :
    partialSpotSum y σ a + y (σ a) ≤ partialSpotSum y σ b := by
  rw [partialSpotSum_def, partialSpotSum_def]
  have hsub : insert a (Finset.Iio a) ⊆ Finset.Iio b := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_Iio.mpr hab
    · exact Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp hk') hab)
  rw [add_comm, ← Finset.sum_insert (f := fun j ↦ y (σ j)) (by simp)]
  exact Finset.sum_le_sum_of_subset hsub

/-- For positive car lengths, `partialSpotSum y σ` is strictly increasing in the index. -/
theorem partialSpotSum_strictMono {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) :
    StrictMono (partialSpotSum y σ) := fun i₁ _ hlt ↦ by
  have hle := partialSpotSum_add_le_of_lt y σ hlt
  have hpos : 0 < y (σ i₁) := hy (σ i₁)
  omega

/-- Adding the length of car `σ i` to `partialSpotSum y σ i` does not exceed `∑ k, y k`. -/
theorem partialSpotSum_add_le_sum {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    partialSpotSum y σ i + y (σ i) ≤ ∑ k, y k := by
  rw [partialSpotSum_def]
  have hle : ∑ j ∈ Finset.Iio i, y (σ j) + y (σ i) ≤ ∑ j : Fin n, y (σ j) := by
    rw [add_comm, ← Finset.sum_insert (f := fun j ↦ y (σ j)) (by simp)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rwa [Equiv.sum_comp σ y] at hle

/-- The starting spot of car `σ i` bundled as an element of `Fin (∑ k, y k)`. -/
def partialSpotFin {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : Fin (∑ k, y k) :=
  ⟨partialSpotSum y σ i, partialSpotSum_lt_sum hy σ i⟩

/-- Definitional unfolding of `partialSpotFin`. -/
theorem partialSpotFin_def {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    partialSpotFin hy σ i = ⟨partialSpotSum y σ i, partialSpotSum_lt_sum hy σ i⟩ := by rfl

/-- Underlying natural-number value of `partialSpotFin`. -/
@[simp, grind =]
theorem val_partialSpotFin {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (partialSpotFin hy σ i).1 = partialSpotSum y σ i := by rfl

/-- For positive car lengths, `partialSpotFin hy σ` is strictly increasing. -/
theorem partialSpotFin_strictMono {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) :
    StrictMono (partialSpotFin hy σ) :=
  fun _ _ h ↦ Fin.lt_def.mpr (partialSpotSum_strictMono hy σ h)

/-- Blocks `carSpots (partialSpotFin hy σ j) (y (σ j))` for distinct spatial indices `j₁ ≠ j₂`
are pairwise disjoint. -/
theorem disjoint_carSpots_partialSpotFin {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    Disjoint (carSpots (partialSpotFin hy σ j₁) (y (σ j₁)))
      (carSpots (partialSpotFin hy σ j₂) (y (σ j₂))) := by
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact disjoint_carSpots_of_le (partialSpotSum_add_le_of_lt y σ hlt)
  · exact (disjoint_carSpots_of_le (partialSpotSum_add_le_of_lt y σ hgt)).symm

end PartialSpotSums

/-! ### Outcome fibers -/

section OutcomeFibers

/-- Scoped decidability instance for belonging to a parking-sequence outcome fiber. -/
scoped instance instDecidableExistsParkingSeqOrderPerm {n : ℕ} (y : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin (∑ k, y k)) :
    Decidable (∃ hx : IsParkingSequence y x, parkingSeqOrderPerm hx = σ) :=
  decidable_of_iff
    (if hx : IsParkingSequence y x then parkingSeqOrderPerm hx = σ else False)
    (by split_ifs with hx <;> simp [hx])

/-- Scoped decidability instance for belonging to a parking-assortment outcome fiber. -/
scoped instance instDecidableExistsParkingAssortOrderPerm {n : ℕ} (y : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin (∑ k, y k)) :
    Decidable (∃ hx : IsParkingAssortment y x, parkingAssortOrderPerm hx = σ) :=
  decidable_of_iff
    (if hx : IsParkingAssortment y x then parkingAssortOrderPerm hx = σ else False)
    (by split_ifs with hx <;> simp [hx])

/-- Outcome fiber `\Out_{\PS_n(\y)}^{-1}(\sigma)`: all parking sequences for `y` whose
spatial parking order is `σ`. -/
def fiberPS {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n → Fin (∑ k, y k)) :=
  Finset.univ.filter fun x ↦ ∃ hx : IsParkingSequence y x, parkingSeqOrderPerm hx = σ

/-- Definitional unfolding of `fiberPS`. -/
theorem fiberPS_def {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    fiberPS y σ = Finset.univ.filter fun x ↦
      ∃ hx : IsParkingSequence y x, parkingSeqOrderPerm hx = σ := by rfl

/-- Membership characterization of `fiberPS`. -/
@[simp, grind =]
theorem mem_fiberPS {n : ℕ} {y : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    {x : Fin n → Fin (∑ k, y k)} :
    x ∈ fiberPS y σ ↔ ∃ hx : IsParkingSequence y x, parkingSeqOrderPerm hx = σ := by
  simp [fiberPS_def]

/-- Outcome fiber `\Out_{\PA_n(\y)}^{-1}(\sigma)`: all parking assortments for `y` whose
spatial parking order is `σ`. -/
def fiberPA {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n → Fin (∑ k, y k)) :=
  Finset.univ.filter fun x ↦ ∃ hx : IsParkingAssortment y x, parkingAssortOrderPerm hx = σ

/-- Definitional unfolding of `fiberPA`. -/
theorem fiberPA_def {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    fiberPA y σ = Finset.univ.filter fun x ↦
      ∃ hx : IsParkingAssortment y x, parkingAssortOrderPerm hx = σ := by rfl

/-- Membership characterization of `fiberPA`. -/
@[simp, grind =]
theorem mem_fiberPA {n : ℕ} {y : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    {x : Fin n → Fin (∑ k, y k)} :
    x ∈ fiberPA y σ ↔ ∃ hx : IsParkingAssortment y x, parkingAssortOrderPerm hx = σ := by
  simp [fiberPA_def]

/-- Every parking-sequence fiber is contained in the corresponding parking-assortment fiber. -/
theorem fiberPS_subset_fiberPA {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    fiberPS y σ ⊆ fiberPA y σ := by
  intro x hxmem
  obtain ⟨hx, hσ⟩ := mem_fiberPS.mp hxmem
  exact mem_fiberPA.mpr
    ⟨hx.isParkingAssortment, (parkingAssortOrderPerm_of_isParkingSequence hx).trans hσ⟩

/-- The outcome map `\Out_{\PS_n(\y)} : \PS_n(\y) → \mathfrak{S}_n` sending each parking
sequence to its spatial parking order permutation. -/
def outcomePS {n : ℕ} (y : Fin n → ℕ) : {x // x ∈ parkingSequences y} → Equiv.Perm (Fin n) :=
  fun x ↦ parkingSeqOrderPerm (mem_parkingSequences.mp x.2)

/-- Definitional unfolding of `outcomePS`. -/
theorem outcomePS_def {n : ℕ} (y : Fin n → ℕ) :
    outcomePS y = fun x ↦ parkingSeqOrderPerm (mem_parkingSequences.mp x.2) := by rfl

/-- Pointwise evaluation of `outcomePS`. -/
@[simp, grind =]
theorem outcomePS_apply {n : ℕ} (y : Fin n → ℕ) (x : {x // x ∈ parkingSequences y}) :
    outcomePS y x = parkingSeqOrderPerm (mem_parkingSequences.mp x.2) := by rfl

/-- The outcome map `\Out_{\PA_n(\y)} : \PA_n(\y) → \mathfrak{S}_n` sending each parking
assortment to its spatial parking order permutation. -/
def outcomePA {n : ℕ} (y : Fin n → ℕ) : {x // x ∈ parkingAssortments y} → Equiv.Perm (Fin n) :=
  fun x ↦ parkingAssortOrderPerm (mem_parkingAssortments.mp x.2)

/-- Definitional unfolding of `outcomePA`. -/
theorem outcomePA_def {n : ℕ} (y : Fin n → ℕ) :
    outcomePA y = fun x ↦ parkingAssortOrderPerm (mem_parkingAssortments.mp x.2) := by rfl

/-- Pointwise evaluation of `outcomePA`. -/
@[simp, grind =]
theorem outcomePA_apply {n : ℕ} (y : Fin n → ℕ) (x : {x // x ∈ parkingAssortments y}) :
    outcomePA y x = parkingAssortOrderPerm (mem_parkingAssortments.mp x.2) := by rfl

/-- The cardinality of `fiberPS y σ` equals the cardinality of the `outcomePS y`-fiber over `σ`
inside `(parkingSequences y).attach`. -/
theorem card_fiberPS_eq_card_attach_filter {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (fiberPS y σ).card =
      ((parkingSequences y).attach.filter fun x ↦ outcomePS y x = σ).card := by
  refine Finset.card_bij (fun x hx ↦ ⟨x, mem_parkingSequences.mpr (mem_fiberPS.mp hx).1⟩)
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _, by rw [outcomePS_apply]; exact (mem_fiberPS.mp hx).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x hx ↦ ?_)
  obtain ⟨_, hσ⟩ := Finset.mem_filter.mp hx
  rw [outcomePS_apply] at hσ
  exact ⟨x.1, mem_fiberPS.mpr ⟨mem_parkingSequences.mp x.2, hσ⟩, Subtype.eta x x.2⟩

/-- The cardinality of `fiberPA y σ` equals the cardinality of the `outcomePA y`-fiber over `σ`
inside `(parkingAssortments y).attach`. -/
theorem card_fiberPA_eq_card_attach_filter {n : ℕ} (y : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (fiberPA y σ).card =
      ((parkingAssortments y).attach.filter fun x ↦ outcomePA y x = σ).card := by
  refine Finset.card_bij (fun x hx ↦ ⟨x, mem_parkingAssortments.mpr (mem_fiberPA.mp hx).1⟩)
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _, by rw [outcomePA_apply]; exact (mem_fiberPA.mp hx).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x hx ↦ ?_)
  obtain ⟨_, hσ⟩ := Finset.mem_filter.mp hx
  rw [outcomePA_apply] at hσ
  exact ⟨x.1, mem_fiberPA.mpr ⟨mem_parkingAssortments.mp x.2, hσ⟩, Subtype.eta x x.2⟩

/-- Summing the cardinalities of `fiberPS y σ` over all `σ : Equiv.Perm (Fin n)` equals
`(parkingSequences y).card`. -/
theorem sum_card_fiberPS_eq_card_parkingSequences {n : ℕ} (y : Fin n → ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (fiberPS y σ).card = (parkingSequences y).card := by
  simp only [card_fiberPS_eq_card_attach_filter]
  have h := Finset.card_eq_sum_card_fiberwise (f := outcomePS y)
    (s := (parkingSequences y).attach) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_attach] at h
  exact h.symm

/-- Summing the cardinalities of `fiberPA y σ` over all `σ : Equiv.Perm (Fin n)` equals
`(parkingAssortments y).card`. -/
theorem sum_card_fiberPA_eq_card_parkingAssortments {n : ℕ} (y : Fin n → ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (fiberPA y σ).card = (parkingAssortments y).card := by
  simp only [card_fiberPA_eq_card_attach_filter]
  have h := Finset.card_eq_sum_card_fiberwise (f := outcomePA y)
    (s := (parkingAssortments y).attach) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_attach] at h
  exact h.symm

end OutcomeFibers

/-! ### Prior occupied spots at spatial position `i` -/

section OccupiedBeforeOrder

/-- Spots occupied by cars arriving strictly before car `σ i` (`σ j < σ i`) under spatial order
`σ` and positive car lengths `y`. -/
def occupiedBeforeOrder {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin (∑ k, y k)) :=
  (Finset.univ.filter fun j : Fin n ↦ σ j < σ i).biUnion fun j ↦
    carSpots (partialSpotFin hy σ j) (y (σ j))

/-- Definitional unfolding of `occupiedBeforeOrder`. -/
theorem occupiedBeforeOrder_def {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    occupiedBeforeOrder hy σ i =
      (Finset.univ.filter fun j : Fin n ↦ σ j < σ i).biUnion fun j ↦
        carSpots (partialSpotFin hy σ j) (y (σ j)) := by rfl

/-- Membership characterization for `occupiedBeforeOrder`. -/
theorem mem_occupiedBeforeOrder_iff {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k}
    {σ : Equiv.Perm (Fin n)} {i : Fin n} {s : Fin (∑ k, y k)} :
    s ∈ occupiedBeforeOrder hy σ i ↔
      ∃ j : Fin n, σ j < σ i ∧ s ∈ carSpots (partialSpotFin hy σ j) (y (σ j)) := by
  simp [occupiedBeforeOrder_def]

/-- The block occupied by car `σ i` is disjoint from `occupiedBeforeOrder hy σ i`. -/
theorem disjoint_carSpots_partialSpotFin_occupiedBeforeOrder {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ k, 0 < y k) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Disjoint (carSpots (partialSpotFin hy σ i) (y (σ i))) (occupiedBeforeOrder hy σ i) := by
  rw [Finset.disjoint_right]
  intro s hs_occ hs_self
  obtain ⟨j, hjlt, hsj⟩ := mem_occupiedBeforeOrder_iff.mp hs_occ
  have hne : i ≠ j := fun h ↦ absurd (congrArg σ h) (ne_of_gt hjlt)
  exact Finset.disjoint_left.mp (disjoint_carSpots_partialSpotFin hy σ hne) hs_self hsj

/-- For any parking sequence `x` with spatial order `σ`, the spots occupied before car `σ i`
arrive equal `occupiedBeforeOrder hy σ i`. -/
theorem occupiedBeforeOrder_eq_parkingSeqOccupiedBefore {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ k, 0 < y k) {x : Fin n → Fin (∑ k, y k)} (hx : IsParkingSequence y x)
    {σ : Equiv.Perm (Fin n)} (hσ : parkingSeqOrderPerm hx = σ) (i : Fin n) :
    parkingSeqOccupiedBefore y x (σ i) = occupiedBeforeOrder hy σ i := by
  subst hσ
  rw [parkingSeqOccupiedBefore_eq_biUnion_orderPerm hx]
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_occupiedBeforeOrder_iff]
  rfl

/-- For any parking assortment `x` with spatial order `σ`, the spots occupied before car `σ i`
arrive equal `occupiedBeforeOrder hy σ i`. -/
theorem occupiedBeforeOrder_eq_parkingAssortOccupiedBefore {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ k, 0 < y k) {x : Fin n → Fin (∑ k, y k)} (hx : IsParkingAssortment y x)
    {σ : Equiv.Perm (Fin n)} (hσ : parkingAssortOrderPerm hx = σ) (i : Fin n) :
    parkingAssortOccupiedBefore y x (σ i) = occupiedBeforeOrder hy σ i := by
  subst hσ
  rw [parkingAssortOccupiedBefore_eq_biUnion_orderPerm hx]
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_occupiedBeforeOrder_iff]
  rfl

/-- Every spot `s` strictly to the left of `partialSpotSum y σ i` belongs to the block
`carSpots (partialSpotFin hy σ j) (y (σ j))` of some spatial position `j < i`. -/
theorem exists_carSpots_of_lt_partialSpotSum {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) {i : Fin n} {s : Fin (∑ k, y k)}
    (hs : s.1 < partialSpotSum y σ i) :
    ∃ j : Fin n, j < i ∧ s ∈ carSpots (partialSpotFin hy σ j) (y (σ j)) := by
  have huniv :
      Finset.univ.biUnion (fun j : Fin n ↦ carSpots (partialSpotFin hy σ j) (y (σ j))) =
        Finset.univ :=
    biUnion_carSpots_eq_univ (Equiv.sum_comp σ y).symm
      (fun j ↦ by rw [val_partialSpotFin]; exact partialSpotSum_add_le_sum y σ j)
      (fun _ _ hj ↦ disjoint_carSpots_partialSpotFin hy σ hj)
  have hs_univ :
      s ∈ Finset.univ.biUnion
        (fun j : Fin n ↦ carSpots (partialSpotFin hy σ j) (y (σ j))) := by
    rw [huniv]; exact Finset.mem_univ s
  obtain ⟨j, _, hsj⟩ := Finset.mem_biUnion.mp hs_univ
  refine ⟨j, ?_, hsj⟩
  by_contra hnot
  have hle_sum : partialSpotSum y σ i ≤ partialSpotSum y σ j :=
    (partialSpotSum_strictMono hy σ).monotone (le_of_not_gt hnot)
  have hle_s : (partialSpotFin hy σ j).1 ≤ s.1 := (mem_carSpots.mp hsj).1
  rw [val_partialSpotFin] at hle_s
  omega

/-- For any spot `s` in the block of spatial position `j`, `s ∈ occupiedBeforeOrder hy σ i`
holds if and only if car `σ j` arrived strictly before car `σ i`. -/
theorem mem_occupiedBeforeOrder_iff_of_carSpots {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k}
    {σ : Equiv.Perm (Fin n)} {i j : Fin n} {s : Fin (∑ k, y k)}
    (hs : s ∈ carSpots (partialSpotFin hy σ j) (y (σ j))) :
    s ∈ occupiedBeforeOrder hy σ i ↔ σ j < σ i := by
  constructor
  · intro hocc
    obtain ⟨k, hklt, hsk⟩ := mem_occupiedBeforeOrder_iff.mp hocc
    by_cases hkj : k = j
    · exact hkj ▸ hklt
    · exact absurd hsk
        (Finset.disjoint_right.mp (disjoint_carSpots_partialSpotFin hy σ hkj) hs)
  · intro hjlt
    exact mem_occupiedBeforeOrder_iff.mpr ⟨j, hjlt, hs⟩

/-- Any spot `s` inside the block `[partialSpotSum y σ i, partialSpotSum y σ i + y (σ i))`
placed by car `σ i` is not in `occupiedBeforeOrder hy σ i`. -/
theorem notMem_occupiedBeforeOrder_of_partialSpotSum_le_of_lt {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ k, 0 < y k) (σ : Equiv.Perm (Fin n)) {i : Fin n} {s : Fin (∑ k, y k)}
    (hlo : partialSpotSum y σ i ≤ s.1) (hhi : s.1 < partialSpotSum y σ i + y (σ i)) :
    s ∉ occupiedBeforeOrder hy σ i := by
  have hs_mem : s ∈ carSpots (partialSpotFin hy σ i) (y (σ i)) := by
    rw [mem_carSpots, val_partialSpotFin]
    exact ⟨hlo, hhi⟩
  exact Finset.disjoint_left.mp
    (disjoint_carSpots_partialSpotFin_occupiedBeforeOrder hy σ i) hs_mem

/-- If `q < partialSpotFin hy σ i` and a spot `s ∈ carSpots q (y (σ i))` belongs to
`occupiedBeforeOrder hy σ i`, then `s < partialSpotFin hy σ i`. -/
theorem lt_partialSpotFin_of_mem_carSpots_of_mem_occupiedBeforeOrder {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ k, 0 < y k) (σ : Equiv.Perm (Fin n)) {i : Fin n} {q s : Fin (∑ k, y k)}
    (hq : q < partialSpotFin hy σ i) (hs : s ∈ carSpots q (y (σ i)))
    (hocc : s ∈ occupiedBeforeOrder hy σ i) :
    s < partialSpotFin hy σ i := by
  by_contra hnot
  have hle : partialSpotSum y σ i ≤ s.1 := by
    have hle' := le_of_not_gt hnot
    rwa [Fin.le_def, val_partialSpotFin] at hle'
  have hlt_q : q.1 < partialSpotSum y σ i := by
    have hlt' := hq
    rwa [Fin.lt_def, val_partialSpotFin] at hlt'
  have hs_lt : s.1 < q.1 + y (σ i) := (mem_carSpots.mp hs).2
  exact notMem_occupiedBeforeOrder_of_partialSpotSum_le_of_lt hy σ hle (by omega) hocc

end OccupiedBeforeOrder

/-! ### Single-car preference sets and product decomposition -/

section PreferenceSets

/-- Single-car preference set `\Pref{\PS_n}(\sigma_i)` (Definition 1): the set of preferred
spots `a` from which car `σ i` parks at `partialSpotFin hy σ i` under the parking-sequence rule
against `occupiedBeforeOrder hy σ i`. -/
def prefSetPS {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : Finset (Fin (∑ k, y k)) :=
  Finset.univ.filter fun a ↦
    parkingSeqSpot? (occupiedBeforeOrder hy σ i) (y (σ i)) a = some (partialSpotFin hy σ i)

/-- Definitional unfolding of `prefSetPS`. -/
theorem prefSetPS_def {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    prefSetPS y hy σ i = Finset.univ.filter fun a ↦
      parkingSeqSpot? (occupiedBeforeOrder hy σ i) (y (σ i)) a =
        some (partialSpotFin hy σ i) := by rfl

/-- Membership characterization for `prefSetPS`. -/
@[simp, grind =]
theorem mem_prefSetPS {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k} {σ : Equiv.Perm (Fin n)}
    {i : Fin n} {a : Fin (∑ k, y k)} :
    a ∈ prefSetPS y hy σ i ↔
      parkingSeqSpot? (occupiedBeforeOrder hy σ i) (y (σ i)) a =
        some (partialSpotFin hy σ i) := by
  simp [prefSetPS_def]

/-- Single-car preference set `\Pref{\PA_n}(\sigma_i)` (Definition 3): the set of preferred
spots `a` from which car `σ i` parks at `partialSpotFin hy σ i` under the parking-assortment
rule against `occupiedBeforeOrder hy σ i`. -/
def prefSetPA {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : Finset (Fin (∑ k, y k)) :=
  Finset.univ.filter fun a ↦
    firstFittingSpot (occupiedBeforeOrder hy σ i) (y (σ i)) a = some (partialSpotFin hy σ i)

/-- Definitional unfolding of `prefSetPA`. -/
theorem prefSetPA_def {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    prefSetPA y hy σ i = Finset.univ.filter fun a ↦
      firstFittingSpot (occupiedBeforeOrder hy σ i) (y (σ i)) a =
        some (partialSpotFin hy σ i) := by rfl

/-- Membership characterization for `prefSetPA`. -/
@[simp, grind =]
theorem mem_prefSetPA {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k} {σ : Equiv.Perm (Fin n)}
    {i : Fin n} {a : Fin (∑ k, y k)} :
    a ∈ prefSetPA y hy σ i ↔
      firstFittingSpot (occupiedBeforeOrder hy σ i) (y (σ i)) a =
        some (partialSpotFin hy σ i) := by
  simp [prefSetPA_def]

/-- Every parking-sequence preference for car `σ i` is also a parking-assortment preference. -/
theorem prefSetPS_subset_prefSetPA {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    prefSetPS y hy σ i ⊆ prefSetPA y hy σ i := fun _ ha ↦
  mem_prefSetPA.mpr
    (firstFittingSpot_eq_some_of_parkingSeqSpot?_eq_some (hy (σ i)) (mem_prefSetPS.mp ha))

/-- Car `σ i` can always prefer the exact spot `partialSpotFin hy σ i` where it parks under the
parking-sequence rule. -/
theorem partialSpotFin_mem_prefSetPS {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    partialSpotFin hy σ i ∈ prefSetPS y hy σ i := by
  rw [mem_prefSetPS, parkingSeqSpot?_eq_some_iff]
  have hdisj := disjoint_carSpots_partialSpotFin_occupiedBeforeOrder hy σ i
  have hnot : partialSpotFin hy σ i ∉ occupiedBeforeOrder hy σ i :=
    Finset.disjoint_left.mp hdisj (mem_carSpots_self (hy (σ i)))
  exact ⟨firstAvailableSpot_of_notMem hnot, partialSpotSum_add_le_sum y σ i, hdisj⟩

/-- Car `σ i` can always prefer the exact spot `partialSpotFin hy σ i` where it parks under the
parking-assortment rule. -/
theorem partialSpotFin_mem_prefSetPA {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    partialSpotFin hy σ i ∈ prefSetPA y hy σ i :=
  prefSetPS_subset_prefSetPA y hy σ i (partialSpotFin_mem_prefSetPS y hy σ i)

/-- Spot-interval characterization of `prefSetPS`: `a ∈ prefSetPS y hy σ i` if and only if
`a ≤ partialSpotFin hy σ i` and every spot in `[a, partialSpotFin hy σ i)` belongs to
`occupiedBeforeOrder hy σ i`. -/
theorem mem_prefSetPS_iff_forall_mem {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k}
    {σ : Equiv.Perm (Fin n)} {i : Fin n} {a : Fin (∑ k, y k)} :
    a ∈ prefSetPS y hy σ i ↔
      a ≤ partialSpotFin hy σ i ∧
        ∀ s : Fin (∑ k, y k), a ≤ s → s < partialSpotFin hy σ i →
          s ∈ occupiedBeforeOrder hy σ i := by
  have hdisj := disjoint_carSpots_partialSpotFin_occupiedBeforeOrder hy σ i
  have hnot : partialSpotFin hy σ i ∉ occupiedBeforeOrder hy σ i :=
    Finset.disjoint_left.mp hdisj (mem_carSpots_self (hy (σ i)))
  have hbd : (partialSpotFin hy σ i).1 + y (σ i) ≤ ∑ k, y k :=
    partialSpotSum_add_le_sum y σ i
  rw [mem_prefSetPS, parkingSeqSpot?_eq_some_iff_full]
  exact ⟨fun ⟨hale, _, hprev, _, _⟩ ↦ ⟨hale, hprev⟩,
    fun ⟨hale, hprev⟩ ↦ ⟨hale, hnot, hprev, hbd, hdisj⟩⟩

/-- Block-collision characterization of `prefSetPA`: `a ∈ prefSetPA y hy σ i` if and only if
`a ≤ partialSpotFin hy σ i` and every candidate start `q ∈ [a, partialSpotFin hy σ i)` has
a spot in `carSpots q (y (σ i))` already occupied in `occupiedBeforeOrder hy σ i`. -/
theorem mem_prefSetPA_iff_forall_exists_mem {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k}
    {σ : Equiv.Perm (Fin n)} {i : Fin n} {a : Fin (∑ k, y k)} :
    a ∈ prefSetPA y hy σ i ↔
      a ≤ partialSpotFin hy σ i ∧
        ∀ q : Fin (∑ k, y k), a ≤ q → q < partialSpotFin hy σ i →
          ∃ s ∈ carSpots q (y (σ i)), s ∈ occupiedBeforeOrder hy σ i := by
  have hdisj := disjoint_carSpots_partialSpotFin_occupiedBeforeOrder hy σ i
  have hbd : (partialSpotFin hy σ i).1 + y (σ i) ≤ ∑ k, y k :=
    partialSpotSum_add_le_sum y σ i
  rw [mem_prefSetPA, firstFittingSpot_eq_some_iff]
  constructor
  · rintro ⟨hale, _, _, hprev⟩
    refine ⟨hale, fun q haq hqlt ↦ ?_⟩
    have hqbd : q.1 + y (σ i) ≤ ∑ k, y k := by
      have hqlt' : q.1 < (partialSpotFin hy σ i).1 := hqlt; omega
    exact Finset.not_disjoint_iff.mp fun hqd ↦ hprev q haq hqlt ⟨hqbd, hqd⟩
  · rintro ⟨hale, hprev⟩
    refine ⟨hale, hbd, hdisj, fun q haq hqlt ⟨_, hqd⟩ ↦ ?_⟩
    obtain ⟨s, hs₁, hs₂⟩ := hprev q haq hqlt
    exact Finset.disjoint_left.mp hqd hs₁ hs₂

/-- Cartesian product decomposition of `fiberPS y σ`: `x ∈ fiberPS y σ` if and only if
`x (σ i) ∈ prefSetPS y hy σ i` for every spatial index `i : Fin n`. -/
theorem mem_fiberPS_iff_forall_mem_prefSetPS {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    {σ : Equiv.Perm (Fin n)} {x : Fin n → Fin (∑ k, y k)} :
    x ∈ fiberPS y σ ↔ ∀ i : Fin n, x (σ i) ∈ prefSetPS y hy σ i := by
  constructor
  · intro hxmem i
    obtain ⟨hx, hσ⟩ := mem_fiberPS.mp hxmem
    have hocc := occupiedBeforeOrder_eq_parkingSeqOccupiedBefore hy hx hσ i
    have hout : parkingSeqOutcome y x (σ i) = some (partialSpotFin hy σ i) := by
      have hval := parkingSeqOutcome_apply_parkingSeqOrderPerm hx i
      rw [hσ] at hval
      cases hco : parkingSeqOutcome y x (σ i) with
      | none => simp [hco] at hval
      | some p =>
        rw [hco, Option.map_some, Option.some.injEq] at hval
        exact congrArg some (Fin.ext hval)
    rw [mem_prefSetPS, ← hocc, ← parkingSeqOutcome_def]
    exact hout
  · intro hall
    have hout : ∀ k : Fin n,
        parkingSeqOutcome y x k = some (partialSpotFin hy σ (σ.symm k)) := fun k ↦ by
      induction hd : k.1 using Nat.strong_induction_on generalizing k with
      | _ d ih =>
        subst hd
        have hocc : parkingSeqOccupiedBefore y x k = occupiedBeforeOrder hy σ (σ.symm k) := by
          ext s
          simp only [mem_parkingSeqOccupiedBefore, mem_occupiedBeforeOrder_iff]
          constructor
          · rintro ⟨r, hrk, p, hrp, hsr⟩
            have hih := ih r.1 hrk r rfl
            rw [hih, Option.some.injEq] at hrp; subst hrp
            exact ⟨σ.symm r, by simpa only [Equiv.apply_symm_apply] using hrk,
              by simpa only [Equiv.apply_symm_apply] using hsr⟩
          · rintro ⟨j, hjlt, hsj⟩
            have hjk : σ j < k := by simpa only [Equiv.apply_symm_apply] using hjlt
            have hih := ih (σ j).1 hjk (σ j) rfl
            rw [Equiv.symm_apply_apply] at hih
            exact ⟨σ j, hjk, partialSpotFin hy σ j, hih, hsj⟩
        have hpref := mem_prefSetPS.mp (hall (σ.symm k))
        rw [parkingSeqOutcome_def, hocc]
        simpa only [Equiv.apply_symm_apply] using hpref
    have hx := isParkingSequence_iff.mpr ⟨hy, fun k ↦ by rw [hout k]; rfl⟩
    refine mem_fiberPS.mpr ⟨hx, (parkingSeqOrderPerm_eq_iff hx σ).mpr fun j ↦ ?_⟩
    have hj := hout (σ j)
    rw [Equiv.symm_apply_apply] at hj
    rw [hj, Option.map_some, val_partialSpotFin, partialSpotSum_def]

/-- Cartesian product decomposition of `fiberPA y σ`: `x ∈ fiberPA y σ` if and only if
`x (σ i) ∈ prefSetPA y hy σ i` for every spatial index `i : Fin n`. -/
theorem mem_fiberPA_iff_forall_mem_prefSetPA {n : ℕ} {y : Fin n → ℕ} (hy : ∀ k, 0 < y k)
    {σ : Equiv.Perm (Fin n)} {x : Fin n → Fin (∑ k, y k)} :
    x ∈ fiberPA y σ ↔ ∀ i : Fin n, x (σ i) ∈ prefSetPA y hy σ i := by
  constructor
  · intro hxmem i
    obtain ⟨hx, hσ⟩ := mem_fiberPA.mp hxmem
    have hocc := occupiedBeforeOrder_eq_parkingAssortOccupiedBefore hy hx hσ i
    have hout : parkingAssortOutcome y x (σ i) = some (partialSpotFin hy σ i) := by
      have hval := parkingAssortOutcome_apply_parkingAssortOrderPerm hx i
      rw [hσ] at hval
      cases hco : parkingAssortOutcome y x (σ i) with
      | none => simp [hco] at hval
      | some p =>
        rw [hco, Option.map_some, Option.some.injEq] at hval
        exact congrArg some (Fin.ext hval)
    rw [mem_prefSetPA, ← hocc, ← parkingAssortOutcome_def]
    exact hout
  · intro hall
    have hout : ∀ k : Fin n,
        parkingAssortOutcome y x k = some (partialSpotFin hy σ (σ.symm k)) := fun k ↦ by
      induction hd : k.1 using Nat.strong_induction_on generalizing k with
      | _ d ih =>
        subst hd
        have hocc :
            parkingAssortOccupiedBefore y x k = occupiedBeforeOrder hy σ (σ.symm k) := by
          ext s
          simp only [mem_parkingAssortOccupiedBefore, mem_occupiedBeforeOrder_iff]
          constructor
          · rintro ⟨r, hrk, p, hrp, hsr⟩
            have hih := ih r.1 hrk r rfl
            rw [hih, Option.some.injEq] at hrp; subst hrp
            exact ⟨σ.symm r, by simpa only [Equiv.apply_symm_apply] using hrk,
              by simpa only [Equiv.apply_symm_apply] using hsr⟩
          · rintro ⟨j, hjlt, hsj⟩
            have hjk : σ j < k := by simpa only [Equiv.apply_symm_apply] using hjlt
            have hih := ih (σ j).1 hjk (σ j) rfl
            rw [Equiv.symm_apply_apply] at hih
            exact ⟨σ j, hjk, partialSpotFin hy σ j, hih, hsj⟩
        have hpref := mem_prefSetPA.mp (hall (σ.symm k))
        rw [parkingAssortOutcome_def, hocc]
        simpa only [Equiv.apply_symm_apply] using hpref
    have hx := isParkingAssortment_iff.mpr ⟨hy, fun k ↦ by rw [hout k]; rfl⟩
    refine mem_fiberPA.mpr ⟨hx, (parkingAssortOrderPerm_eq_iff hx σ).mpr fun j ↦ ?_⟩
    have hj := hout (σ j)
    rw [Equiv.symm_apply_apply] at hj
    rw [hj, Option.map_some, val_partialSpotFin, partialSpotSum_def]

/-- `a ∈ prefSetPS y hy σ i` if and only if `a` occurs as the `σ i`-coordinate of some
preference list in `fiberPS y σ` (matching Definition 1). -/
theorem mem_prefSetPS_iff_exists {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k}
    {σ : Equiv.Perm (Fin n)} {i : Fin n} {a : Fin (∑ k, y k)} :
    a ∈ prefSetPS y hy σ i ↔ ∃ x ∈ fiberPS y σ, x (σ i) = a := by
  classical
  constructor
  · intro ha
    let x : Fin n → Fin (∑ k, y k) :=
      fun k ↦ if σ.symm k = i then a else partialSpotFin hy σ (σ.symm k)
    refine ⟨x, (mem_fiberPS_iff_forall_mem_prefSetPS hy).mpr fun j ↦ ?_, by simp [x]⟩
    simp only [x, Equiv.symm_apply_apply]
    split_ifs with hji
    · exact hji ▸ ha
    · exact partialSpotFin_mem_prefSetPS y hy σ j
  · rintro ⟨x, hx, rfl⟩
    exact (mem_fiberPS_iff_forall_mem_prefSetPS hy).mp hx i

/-- `a ∈ prefSetPA y hy σ i` if and only if `a` occurs as the `σ i`-coordinate of some
preference list in `fiberPA y σ` (matching Definition 3). -/
theorem mem_prefSetPA_iff_exists {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k}
    {σ : Equiv.Perm (Fin n)} {i : Fin n} {a : Fin (∑ k, y k)} :
    a ∈ prefSetPA y hy σ i ↔ ∃ x ∈ fiberPA y σ, x (σ i) = a := by
  classical
  constructor
  · intro ha
    let x : Fin n → Fin (∑ k, y k) :=
      fun k ↦ if σ.symm k = i then a else partialSpotFin hy σ (σ.symm k)
    refine ⟨x, (mem_fiberPA_iff_forall_mem_prefSetPA hy).mpr fun j ↦ ?_, by simp [x]⟩
    simp only [x, Equiv.symm_apply_apply]
    split_ifs with hji
    · exact hji ▸ ha
    · exact partialSpotFin_mem_prefSetPA y hy σ j
  · rintro ⟨x, hx, rfl⟩
    exact (mem_fiberPA_iff_forall_mem_prefSetPA hy).mp hx i

private lemma card_eq_prod_of_mem_iff_forall {n m : ℕ} (S : Finset (Fin n → Fin m))
    (P : Fin n → Finset (Fin m)) (σ : Equiv.Perm (Fin n))
    (hiff : ∀ x, x ∈ S ↔ ∀ i : Fin n, x (σ i) ∈ P i) :
    S.card = ∏ i : Fin n, (P i).card := by
  have hbij : S.card = (Fintype.piFinset P).card := by
    refine Finset.card_bij (fun x _ i ↦ x (σ i))
      (fun x hx ↦ Fintype.mem_piFinset.mpr ((hiff x).mp hx))
      (fun _ _ _ _ h ↦ by
        ext k
        simpa only [Equiv.apply_symm_apply] using congrArg Fin.val (congrFun h (σ.symm k)))
      (fun f hf ↦ ⟨fun k ↦ f (σ.symm k), (hiff _).mpr fun i ↦ by
          simpa only [Equiv.symm_apply_apply] using Fintype.mem_piFinset.mp hf i,
        by funext i; simp⟩)
  rw [hbij, Fintype.card_piFinset]

/-- Product decomposition of the cardinality of a parking-sequence outcome fiber:
`(fiberPS y σ).card = ∏ i : Fin n, (prefSetPS y hy σ i).card`. -/
theorem card_fiberPS_eq_prod_card_prefSetPS {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) :
    (fiberPS y σ).card = ∏ i : Fin n, (prefSetPS y hy σ i).card :=
  card_eq_prod_of_mem_iff_forall (fiberPS y σ) (prefSetPS y hy σ) σ
    (fun _ ↦ mem_fiberPS_iff_forall_mem_prefSetPS hy)

/-- Product decomposition of the cardinality of a parking-assortment outcome fiber:
`(fiberPA y σ).card = ∏ i : Fin n, (prefSetPA y hy σ i).card`. -/
theorem card_fiberPA_eq_prod_card_prefSetPA {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) :
    (fiberPA y σ).card = ∏ i : Fin n, (prefSetPA y hy σ i).card :=
  card_eq_prod_of_mem_iff_forall (fiberPA y σ) (prefSetPA y hy σ) σ
    (fun _ ↦ mem_fiberPA_iff_forall_mem_prefSetPA hy)

/-- Every preference in `prefSetPA y hy σ i` is bounded above by `partialSpotFin hy σ i`
(closing Remark). -/
theorem le_partialSpotFin_of_mem_prefSetPA {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k}
    {σ : Equiv.Perm (Fin n)} {i : Fin n} {a : Fin (∑ k, y k)}
    (ha : a ∈ prefSetPA y hy σ i) :
    a ≤ partialSpotFin hy σ i :=
  (mem_prefSetPA_iff_forall_exists_mem.mp ha).1

/-- Upper bound on the cardinality of `prefSetPA y hy σ i` (closing Remark):
`(prefSetPA y hy σ i).card ≤ 1 + partialSpotSum y σ i`. -/
theorem card_prefSetPA_le {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (prefSetPA y hy σ i).card ≤ 1 + partialSpotSum y σ i := by
  have hsub :
      (prefSetPA y hy σ i).image Fin.val ⊆ Finset.range (1 + partialSpotSum y σ i) := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    have hle := le_partialSpotFin_of_mem_prefSetPA ha
    rw [Fin.le_def, val_partialSpotFin] at hle
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.card_image_of_injective (prefSetPA y hy σ i) Fin.val_injective]
  exact (Finset.card_le_card hsub).trans (Finset.card_range _).le

/-- Every preference in `prefSetPS y hy σ i` is bounded above by `partialSpotFin hy σ i`. -/
theorem le_partialSpotFin_of_mem_prefSetPS {n : ℕ} {y : Fin n → ℕ} {hy : ∀ k, 0 < y k}
    {σ : Equiv.Perm (Fin n)} {i : Fin n} {a : Fin (∑ k, y k)}
    (ha : a ∈ prefSetPS y hy σ i) :
    a ≤ partialSpotFin hy σ i :=
  (mem_prefSetPS_iff_forall_mem.mp ha).1

/-- Upper bound on the cardinality of `prefSetPS y hy σ i`:
`(prefSetPS y hy σ i).card ≤ 1 + partialSpotSum y σ i`. -/
theorem card_prefSetPS_le {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (prefSetPS y hy σ i).card ≤ 1 + partialSpotSum y σ i :=
  (Finset.card_le_card (prefSetPS_subset_prefSetPA y hy σ i)).trans
    (card_prefSetPA_le y hy σ i)

end PreferenceSets

end Papers.arxiv_2301_10830
