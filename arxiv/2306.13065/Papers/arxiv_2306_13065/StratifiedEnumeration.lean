module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Jan Kretschmann, J.
   Carlos Martínez Mori, "Lucky Cars and the Quicksort Algorithm", arXiv:2306.13065 (v1),
   https://arxiv.org/abs/2306.13065v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13065.ParkingLucky

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Ring

/-!
# Stratified Combinatorial Enumeration of Nearly-Lucky Preference Lists

This module formalizes the partition of the set `\mathcal{L}_n` (`nearlyLuckyPrefs n`) of
preference lists of length `n` with `n - 1` lucky cars into non-parking (`nearlyLuckyNonParking n`)
and parking (`nearlyLuckyParking n`) subsets, together with their direct combinatorial enumeration
stratified by the unique unlucky car and the maximal contiguous block of occupied spots at the end
of the street. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `nearlyLuckyNonParking`, `nearlyLuckyParking`, `nearlyLuckyNonParking_def`,
  `nearlyLuckyParking_def`, `mem_nearlyLuckyNonParking`, `mem_nearlyLuckyParking`,
  `nearlyLuckyNonParking_zero`, `nearlyLuckyNonParking_one`, `nearlyLuckyParking_zero`,
  `nearlyLuckyParking_one`, `disjoint_nearlyLuckyNonParking_nearlyLuckyParking`,
  `nearlyLuckyPrefs_eq_nonParking_union_parking`, `nearlyLuckyCount_eq_nonParking_add_parking`,
  `one_le_val_of_not_isLuckyPrefCar`, `mem_nearlyLuckyNonParking_iff_parkPrefCar?_eq_none`,
  `mem_nearlyLuckyParking_iff_parkPrefCar?_isSome`:
  partition of `\mathcal{L}_n` into non-parking and parking preference lists and characterization
  via the unique unlucky car.
* `card_nearlyLuckyNonParking_sum`, `card_nearlyLuckyParking_sum`:
  stratified combinatorial enumeration by the unique unlucky car and the maximal contiguous block
  of occupied spots at the end of the street (Equations (11) and (12)).

## Source correspondence

* `arxivVersion.tex` (`arXiv:2306.13065v1`, Section 3, lines
  405–443):
  - Equation (11) (`\label{eq:count1}`, lines 408–423): `card_nearlyLuckyNonParking_sum`.
  - Equation (12) (`\label{eq:count2}`, lines 426–443): `card_nearlyLuckyParking_sum`.

## Formalization notes

None for the stratified enumeration in Section 3 of `arXiv:2306.13065v1`.
-/

public section

namespace Papers.arxiv_2306_13065

/-! ### Partition of `\mathcal{L}_n` into non-parking and parking subsets -/

section Partition

/-- The finset of preference lists of length `n` with `n - 1` lucky cars that are not parking
functions. -/
def nearlyLuckyNonParking (n : ℕ) : Finset (Fin n → Fin n) :=
  (nearlyLuckyPrefs n).filter fun α ↦ α ∉ Combinatorics.parkingFunctions n

/-- The finset of parking functions of length `n` with `n - 1` lucky cars. -/
def nearlyLuckyParking (n : ℕ) : Finset (Fin n → Fin n) :=
  (nearlyLuckyPrefs n).filter fun α ↦ α ∈ Combinatorics.parkingFunctions n

/-- Definitional unfolding of `nearlyLuckyNonParking`. -/
theorem nearlyLuckyNonParking_def (n : ℕ) :
    nearlyLuckyNonParking n =
      (nearlyLuckyPrefs n).filter fun α ↦ α ∉ Combinatorics.parkingFunctions n := by rfl

/-- Definitional unfolding of `nearlyLuckyParking`. -/
theorem nearlyLuckyParking_def (n : ℕ) :
    nearlyLuckyParking n =
      (nearlyLuckyPrefs n).filter fun α ↦ α ∈ Combinatorics.parkingFunctions n := by rfl

/-- Membership characterization for `nearlyLuckyNonParking`. -/
@[simp, grind =]
theorem mem_nearlyLuckyNonParking {n : ℕ} {α : Fin n → Fin n} :
    α ∈ nearlyLuckyNonParking n ↔
      α ∈ nearlyLuckyPrefs n ∧ ¬ Combinatorics.IsParkingFunction α := by
  simp [nearlyLuckyNonParking_def]

/-- Membership characterization for `nearlyLuckyParking`. -/
@[simp, grind =]
theorem mem_nearlyLuckyParking {n : ℕ} {α : Fin n → Fin n} :
    α ∈ nearlyLuckyParking n ↔
      α ∈ nearlyLuckyPrefs n ∧ Combinatorics.IsParkingFunction α := by
  simp [nearlyLuckyParking_def]

/-- There are no non-parking preference lists in `nearlyLuckyNonParking 0`. -/
@[simp]
theorem nearlyLuckyNonParking_zero : nearlyLuckyNonParking 0 = ∅ := by ext α; simp

/-- There are no non-parking preference lists in `nearlyLuckyNonParking 1`. -/
@[simp]
theorem nearlyLuckyNonParking_one : nearlyLuckyNonParking 1 = ∅ := by ext α; simp

/-- There are no parking preference lists in `nearlyLuckyParking 0`. -/
@[simp]
theorem nearlyLuckyParking_zero : nearlyLuckyParking 0 = ∅ := by ext α; simp

/-- There are no parking preference lists in `nearlyLuckyParking 1`. -/
@[simp]
theorem nearlyLuckyParking_one : nearlyLuckyParking 1 = ∅ := by ext α; simp

/-- The non-parking and parking parts of `nearlyLuckyPrefs n` are disjoint. -/
theorem disjoint_nearlyLuckyNonParking_nearlyLuckyParking (n : ℕ) :
    Disjoint (nearlyLuckyNonParking n) (nearlyLuckyParking n) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (mem_nearlyLuckyNonParking.mp h1).2 (mem_nearlyLuckyParking.mp h2).2

/-- `nearlyLuckyPrefs n` is the union of `nearlyLuckyNonParking n` and `nearlyLuckyParking n`. -/
theorem nearlyLuckyPrefs_eq_nonParking_union_parking (n : ℕ) :
    nearlyLuckyPrefs n = nearlyLuckyNonParking n ∪ nearlyLuckyParking n := by
  ext α; simp only [Finset.mem_union, mem_nearlyLuckyNonParking, mem_nearlyLuckyParking]
  constructor
  · intro h; by_cases hp : Combinatorics.IsParkingFunction α
    · exact Or.inr ⟨h, hp⟩
    · exact Or.inl ⟨h, hp⟩
  · exact fun h ↦ h.elim And.left And.left

/-- The total count `nearlyLuckyCount n` splits as the sum of the non-parking and parking
counts. -/
theorem nearlyLuckyCount_eq_nonParking_add_parking (n : ℕ) :
    nearlyLuckyCount n = (nearlyLuckyNonParking n).card + (nearlyLuckyParking n).card := by
  rw [nearlyLuckyCount_def, nearlyLuckyPrefs_eq_nonParking_union_parking,
    Finset.card_union_of_disjoint (disjoint_nearlyLuckyNonParking_nearlyLuckyParking n)]

/-- Any unlucky car `i` satisfies `1 ≤ i.1` since car `0` is always lucky. -/
theorem one_le_val_of_not_isLuckyPrefCar {n : ℕ} {α : Fin n → Fin n} {i : Fin n}
    (hi : ¬ IsLuckyPrefCar α i) : 1 ≤ i.1 := by
  by_contra hlt
  have hi0 : i = ⟨0, i.pos⟩ := Fin.ext (by dsimp; omega)
  exact hi (hi0 ▸ isLuckyPrefCar_zero α i.pos)

private theorem isParkingFunction_iff_parkPrefCar?_isSome_of_mem {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) {i : Fin n} (hi : ¬ IsLuckyPrefCar α i) :
    Combinatorics.IsParkingFunction α ↔ (parkPrefCar? α i).isSome := by
  obtain ⟨k, _, huniq⟩ := (mem_nearlyLuckyPrefs_iff_existsUnique_not_lucky i.pos).mp hα
  have hki : i = k := huniq i hi
  rw [← forall_parkPrefCar?_isSome_iff_isParkingFunction α]
  refine ⟨fun hall ↦ hall i, fun his j ↦ ?_⟩
  by_cases hji : j = i
  · exact hji ▸ his
  · have hj : IsLuckyPrefCar α j := by
      by_contra hnot; exact hji ((huniq j hnot).trans hki.symm)
    rw [(isLuckyPrefCar_def α j).mp hj]; simp

/-- For a preference list in `nearlyLuckyPrefs n` with unlucky car `i`, membership in
`nearlyLuckyNonParking n` is equivalent to `parkPrefCar? α i = none`. -/
theorem mem_nearlyLuckyNonParking_iff_parkPrefCar?_eq_none {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) {i : Fin n} (hi : ¬ IsLuckyPrefCar α i) :
    α ∈ nearlyLuckyNonParking n ↔ parkPrefCar? α i = none := by
  rw [mem_nearlyLuckyNonParking, isParkingFunction_iff_parkPrefCar?_isSome_of_mem hα hi,
    Option.not_isSome_iff_eq_none]
  exact ⟨And.right, fun h ↦ ⟨hα, h⟩⟩

/-- For a preference list in `nearlyLuckyPrefs n` with unlucky car `i`, membership in
`nearlyLuckyParking n` is equivalent to `(parkPrefCar? α i).isSome`. -/
theorem mem_nearlyLuckyParking_iff_parkPrefCar?_isSome {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) {i : Fin n} (hi : ¬ IsLuckyPrefCar α i) :
    α ∈ nearlyLuckyParking n ↔ (parkPrefCar? α i).isSome := by
  rw [mem_nearlyLuckyParking, isParkingFunction_iff_parkPrefCar?_isSome_of_mem hα hi]
  exact ⟨And.right, fun h ↦ ⟨hα, h⟩⟩

end Partition

/-! ### Direct combinatorial enumeration of the non-parking and parking halves -/

section CombinatorialEnumeration

private theorem occupiedPrefix_fin_succ_eq_none {n : ℕ} {α : Fin n → Fin n} {i : Fin n}
    (h : parkPrefCar? α i = none) :
    occupiedPrefix α (i.1 + 1) = occupiedPrefix α i.1 :=
  occupiedPrefix_succ_eq_none (k := i.1) (hk := i.isLt) (by simpa [Fin.eta] using h)

private theorem occupiedPrefix_fin_succ_eq_some {n : ℕ} {α : Fin n → Fin n} {i s : Fin n}
    (h : parkPrefCar? α i = some s) :
    occupiedPrefix α (i.1 + 1) = insert s (occupiedPrefix α i.1) :=
  occupiedPrefix_succ_eq_some (k := i.1) (hk := i.isLt) (by simpa [Fin.eta] using h)

private theorem forall_lt_isLuckyPrefCar_iff_injOn {n : ℕ} (α : Fin n → Fin n) (k : ℕ) :
    (∀ j : Fin n, j.1 < k → IsLuckyPrefCar α j) ↔
      Set.InjOn α (Finset.univ.filter fun j : Fin n ↦ j.1 < k) := by
  constructor
  · intro hall j₁ hj₁ j₂ hj₂ heq
    exact injOn_luckyCars α (mem_luckyCars.mpr (hall j₁ (Finset.mem_filter.mp hj₁).2))
      (mem_luckyCars.mpr (hall j₂ (Finset.mem_filter.mp hj₂).2)) heq
  · intro hinj j hj
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rw [isLuckyPrefCar_iff_notMem]; intro hmem
      obtain ⟨r, hrlt, hr⟩ := (mem_occupiedPrefix_iff α j.isLt.le (α j)).mp hmem
      have hrk : r.1 < k := hrlt.trans hj
      rw [(isLuckyPrefCar_def α r).mp (ih r hrlt hrk), Option.some.injEq] at hr
      have hreq : r = j :=
        hinj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrk⟩))
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) hr
      exact Nat.ne_of_lt hrlt (congrArg Fin.val hreq)

private theorem forall_gt_isLuckyPrefCar_iff {n : ℕ} (α : Fin n → Fin n) (i : Fin n) :
    (∀ j : Fin n, i.1 < j.1 → IsLuckyPrefCar α j) ↔
      (∀ j : Fin n, i.1 < j.1 → α j ∉ occupiedPrefix α (i.1 + 1)) ∧
        Set.InjOn α (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1) := by
  constructor
  · intro hall
    refine ⟨fun j hj hmem ↦ ?_, fun j₁ hj₁ j₂ hj₂ heq ↦ ?_⟩
    · exact (isLuckyPrefCar_iff_notMem α j).mp (hall j hj)
        (occupiedPrefix_mono α (Nat.succ_le_of_lt hj) hmem)
    · exact injOn_luckyCars α (mem_luckyCars.mpr (hall j₁ (Finset.mem_filter.mp hj₁).2))
        (mem_luckyCars.mpr (hall j₂ (Finset.mem_filter.mp hj₂).2)) heq
  · rintro ⟨hnot, hinj⟩ j hj
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rw [isLuckyPrefCar_iff_notMem]; intro hmem
      obtain ⟨r, hrlt, hr⟩ := (mem_occupiedPrefix_iff α j.isLt.le (α j)).mp hmem
      by_cases hri : r.1 < i.1 + 1
      · exact hnot j hj ((mem_occupiedPrefix_iff α i.isLt (α j)).mpr ⟨r, hri, hr⟩)
      · have hir : i.1 < r.1 := by omega
        rw [(isLuckyPrefCar_def α r).mp (ih r hrlt hir), Option.some.injEq] at hr
        have hreq : r = j :=
          hinj (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hir⟩))
            (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) hr
        exact Nat.ne_of_lt hrlt (congrArg Fin.val hreq)

private def ltCarsFinset (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.1 < i - 1

private def gtCarsFinset (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ i - 1 < j.1

private def tailSpots (n l : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun s : Fin n ↦ n - l ≤ s.1

private def headSpots (n l : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun s : Fin n ↦ s.1 < n - 1 - l

private def gapSpot {n l : ℕ} (hl : l < n) : Fin n := ⟨n - 1 - l, by omega⟩

private theorem mem_ltCarsFinset {n i : ℕ} {j : Fin n} :
    j ∈ ltCarsFinset n i ↔ j.1 < i - 1 := by simp [ltCarsFinset]

private theorem mem_gtCarsFinset {n i : ℕ} {j : Fin n} :
    j ∈ gtCarsFinset n i ↔ i - 1 < j.1 := by simp [gtCarsFinset]

private theorem mem_tailSpots {n l : ℕ} {s : Fin n} :
    s ∈ tailSpots n l ↔ n - l ≤ s.1 := by simp [tailSpots]

private theorem mem_headSpots {n l : ℕ} {s : Fin n} :
    s ∈ headSpots n l ↔ s.1 < n - 1 - l := by simp [headSpots]

private theorem card_ltCarsFinset {n i : ℕ} (hi : i - 1 ≤ n) :
    (ltCarsFinset n i).card = i - 1 := by
  trans (Finset.range (i - 1)).card
  · refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (mem_ltCarsFinset.mp hj))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
        mem_ltCarsFinset.mpr (Finset.mem_range.mp hk), rfl⟩)
  · exact Finset.card_range (i - 1)

private theorem card_gtCarsFinset {n i : ℕ} (hi : 1 ≤ i) :
    (gtCarsFinset n i).card = n - i := by
  trans (Finset.Ico i n).card
  · refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := mem_gtCarsFinset.mp hj; omega, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        mem_gtCarsFinset.mpr (by have := (Finset.mem_Ico.mp hk).1; dsimp; omega), rfl⟩)
  · rw [Nat.card_Ico]

private theorem card_tailSpots {n l : ℕ} (hl : l ≤ n) :
    (tailSpots n l).card = l := by
  trans (Finset.Ico (n - l) n).card
  · refine Finset.card_bij (fun s _ ↦ s.1)
      (fun s hs ↦ Finset.mem_Ico.mpr ⟨mem_tailSpots.mp hs, s.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        mem_tailSpots.mpr (Finset.mem_Ico.mp hk).1, rfl⟩)
  · rw [Nat.card_Ico]; omega

private theorem card_headSpots {n l : ℕ} (hl : l < n) :
    (headSpots n l).card = n - l - 1 := by
  trans (Finset.range (n - 1 - l)).card
  · refine Finset.card_bij (fun s _ ↦ s.1)
      (fun s hs ↦ Finset.mem_range.mpr (mem_headSpots.mp hs))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
        mem_headSpots.mpr (Finset.mem_range.mp hk), rfl⟩)
  · rw [Finset.card_range]; omega

private theorem disjoint_tailSpots_headSpots {n l : ℕ} (hl : l < n) :
    Disjoint (tailSpots n l) (headSpots n l) := by
  rw [Finset.disjoint_left]
  intro s ht hh; rw [mem_tailSpots] at ht; rw [mem_headSpots] at hh; omega

private theorem gapSpot_notMem_tailSpots {n l : ℕ} (hl : l < n) :
    gapSpot hl ∉ tailSpots n l := by rw [mem_tailSpots]; dsimp [gapSpot]; omega

private theorem gapSpot_notMem_headSpots {n l : ℕ} (hl : l < n) :
    gapSpot hl ∉ headSpots n l := by rw [mem_headSpots]; dsimp [gapSpot]; omega

private theorem gapSpot_lt_iff_mem_tailSpots {n l : ℕ} (hl : l < n) (s : Fin n) :
    gapSpot hl < s ↔ s ∈ tailSpots n l := by
  rw [mem_tailSpots, Fin.lt_def]; dsimp [gapSpot]; omega

private theorem lt_gapSpot_iff_mem_headSpots {n l : ℕ} (hl : l < n) (s : Fin n) :
    s < gapSpot hl ↔ s ∈ headSpots n l := by
  rw [mem_headSpots, Fin.lt_def]; dsimp [gapSpot]; omega

private def parkSpotD {n : ℕ} (occ : Finset (Fin n)) (y : Fin n) : Fin n :=
  (Combinatorics.firstAvailableSpot occ y).getD y

private theorem firstAvailableSpot_eq_some_parkSpotD {n : ℕ} {occ : Finset (Fin n)} {y s : Fin n}
    (hs : s ∉ occ) (hys : y ≤ s) :
    Combinatorics.firstAvailableSpot occ y = some (parkSpotD occ y) ∧ parkSpotD occ y ∉ occ := by
  have hsome : (Combinatorics.firstAvailableSpot occ y).isSome :=
    Combinatorics.firstAvailableSpot_isSome_iff.mpr ⟨s, hys, hs⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  have htd : parkSpotD occ y = t := by simp [parkSpotD, ht]
  rw [htd, ht]
  exact ⟨rfl, Combinatorics.notMem_of_firstAvailableSpot_eq_some ht⟩

private noncomputable def unluckyCarIdx {n : ℕ} (α : Fin n → Fin n) : ℕ :=
  if h : ∃ i : Fin n, ¬ IsLuckyPrefCar α i then (Classical.choose h).1 + 1 else 0

private theorem unluckyCarIdx_mem_and_iff {n : ℕ} {α : Fin n → Fin n}
    (hL : α ∈ nearlyLuckyPrefs n) (hn : 2 ≤ n) :
    unluckyCarIdx α ∈ Finset.Icc 2 n ∧
      ∀ i : Fin n, unluckyCarIdx α = i.1 + 1 ↔ ¬ IsLuckyPrefCar α i := by
  obtain ⟨k, hk_not, huniq⟩ := (mem_nearlyLuckyPrefs_iff_existsUnique_not_lucky (by omega)).mp hL
  have hex : ∃ i : Fin n, ¬ IsLuckyPrefCar α i := ⟨k, hk_not⟩
  have hch : Classical.choose hex = k := huniq _ (Classical.choose_spec hex)
  have hval : unluckyCarIdx α = k.1 + 1 := by
    dsimp only [unluckyCarIdx]; rw [dite_eq_left hex, hch]
  have hk1 : 1 ≤ k.1 := one_le_val_of_not_isLuckyPrefCar hk_not
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by have := k.2; omega⟩, fun i ↦ ?_⟩
  rw [hval]
  exact ⟨fun h ↦ by have : i = k := Fin.ext (by omega); rwa [this], fun hi ↦ by rw [huniq i hi]⟩

private noncomputable def tailBlockLen {n : ℕ} (α : Fin n → Fin n) (i : ℕ) : ℕ :=
  let occ := (ltCarsFinset n i).image α
  if hne : (Finset.univ \ occ).Nonempty then n - 1 - ((Finset.univ \ occ).max' hne).1 else 0

private theorem tailBlockLen_lt_and_iff {n : ℕ} {α : Fin n → Fin n} {i : ℕ}
    (hi : i ∈ Finset.Icc 2 n) (hinj : Set.InjOn α (ltCarsFinset n i)) :
    tailBlockLen α i < i ∧
      ∀ {l : ℕ} (hl : l < n),
        tailBlockLen α i = l ↔
          gapSpot hl ∉ (ltCarsFinset n i).image α ∧ tailSpots n l ⊆ (ltCarsFinset n i).image α := by
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  let occ := (ltCarsFinset n i).image α
  have hcard : occ.card = i - 1 := by
    rw [Finset.card_image_of_injOn hinj, card_ltCarsFinset (by omega)]
  have hne : (Finset.univ \ occ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcard]
    omega
  let s₀ := (Finset.univ \ occ).max' hne
  have hs₀_not : s₀ ∉ occ := (Finset.mem_sdiff.mp (Finset.max'_mem _ hne)).2
  have htbl : tailBlockLen α i = n - 1 - s₀.1 := by dsimp only [tailBlockLen]; rw [dite_eq_left hne]
  have hln0 : tailBlockLen α i < n := by rw [htbl]; omega
  have hs₀_eq : gapSpot hln0 = s₀ := Fin.ext (by dsimp [gapSpot]; rw [htbl]; have := s₀.2; omega)
  have htail_sub0 : tailSpots n (tailBlockLen α i) ⊆ occ := by
    intro s hs; rw [← gapSpot_lt_iff_mem_tailSpots hln0, hs₀_eq] at hs
    by_contra hnot
    exact not_lt_of_ge (Finset.le_max' _ s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hnot⟩)) hs
  have hlt_i : tailBlockLen α i < i := by
    have hc := Finset.card_le_card htail_sub0
    rw [card_tailSpots hln0.le, hcard] at hc; omega
  refine ⟨hlt_i, fun {l} hl ↦ ⟨fun heq ↦ ?_, fun ⟨hgap, hsub⟩ ↦ ?_⟩⟩
  · subst heq; exact ⟨hs₀_eq.symm ▸ hs₀_not, htail_sub0⟩
  · have hmax : s₀ = gapSpot hl := by
      refine le_antisymm ?_ (Finset.le_max' _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgap⟩))
      refine Finset.max'_le _ _ _ fun s hs ↦ ?_
      have hnot : s ∉ tailSpots n l := fun h ↦ (Finset.mem_sdiff.mp hs).2 (hsub h)
      rw [← gapSpot_lt_iff_mem_tailSpots hl] at hnot; exact not_lt.mp hnot
    rw [htbl, hmax]; dsimp [gapSpot]; omega

private def fiberTailCars {n : ℕ} (α : Fin n → Fin n) (i l : ℕ) : Finset (Fin n) :=
  (ltCarsFinset n i).filter fun j ↦ α j ∈ tailSpots n l

private def fiberHeadSpots {n : ℕ} (α : Fin n → Fin n) (i l : ℕ) : Finset (Fin n) :=
  (ltCarsFinset n i \ fiberTailCars α i l).image α

private theorem fiberHeadSpots_subset_and_card {n l : ℕ} (hl : l < n) {A S : Finset (Fin n)}
    {α : Fin n → Fin n} {i : ℕ} (hi : i ∈ Finset.Icc 2 n)
    (hinj : Set.InjOn α (ltCarsFinset n i))
    (hgap : gapSpot hl ∉ (ltCarsFinset n i).image α)
    (hsub : tailSpots n l ⊆ (ltCarsFinset n i).image α)
    (hA : fiberTailCars α i l = A) (hS : fiberHeadSpots α i l = S) :
    A ∈ (ltCarsFinset n i).powersetCard l ∧ S ∈ (headSpots n l).powersetCard (i - 1 - l) := by
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hA_sub : A ⊆ ltCarsFinset n i := by rw [← hA]; exact Finset.filter_subset _ _
  have hA_card : A.card = l := by
    have hbij : A.card = (tailSpots n l).card := by
      refine Finset.card_bij (fun j _ ↦ α j)
        (fun j hj ↦ by rw [← hA, fiberTailCars, Finset.mem_filter] at hj; exact hj.2)
        (fun j₁ hj₁ j₂ hj₂ h ↦ hinj (hA_sub hj₁) (hA_sub hj₂) h)
        (fun t ht ↦ ?_)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hsub ht)
      exact ⟨j, by rw [← hA]; exact Finset.mem_filter.mpr ⟨hj, ht⟩, rfl⟩
    exact hbij.trans (card_tailSpots hl.le)
  have hS_sub : S ⊆ headSpots n l := by
    rw [← hS, fiberHeadSpots, hA]
    intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    have hj_lt := (Finset.mem_sdiff.mp hj).1
    have hj_not : j ∉ fiberTailCars α i l := by rw [hA]; exact (Finset.mem_sdiff.mp hj).2
    have hnot_tail : α j ∉ tailSpots n l := fun ht ↦
      hj_not (Finset.mem_filter.mpr ⟨hj_lt, ht⟩)
    have hne_gap : α j ≠ gapSpot hl := fun heq ↦
      hgap (heq ▸ Finset.mem_image_of_mem α hj_lt)
    rw [← lt_gapSpot_iff_mem_headSpots hl]
    rw [← gapSpot_lt_iff_mem_tailSpots hl] at hnot_tail
    exact lt_of_le_of_ne (not_lt.mp hnot_tail) hne_gap
  have hS_card : S.card = i - 1 - l := by
    rw [← hS, fiberHeadSpots, hA, Finset.card_image_of_injOn (hinj.mono Finset.sdiff_subset),
      Finset.card_sdiff_of_subset hA_sub, card_ltCarsFinset (by omega), hA_card]
  exact ⟨Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩,
    Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩⟩

private theorem fiber_lt_lucky {n i : ℕ} (hn : 2 ≤ n) {α : Fin n → Fin n}
    (hL : α ∈ nearlyLuckyPrefs n) (hidx : unluckyCarIdx α = i) :
    (∀ j : Fin n, j.1 < i - 1 → IsLuckyPrefCar α j) ∧ Set.InjOn α (ltCarsFinset n i) := by
  have hlt : ∀ j : Fin n, j.1 < i - 1 → IsLuckyPrefCar α j := fun j hj ↦ by
    by_contra hnot; have := ((unluckyCarIdx_mem_and_iff hL hn).2 j).mpr hnot; omega
  exact ⟨hlt, (forall_lt_isLuckyPrefCar_iff_injOn α (i - 1)).mp hlt⟩

private theorem fiber_prefix_data {n l : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi : i ∈ Finset.Icc 2 n)
    (hl : l < n) {S : Finset (Fin n)} {α : Fin n → Fin n} (hL : α ∈ nearlyLuckyPrefs n)
    (hidx : unluckyCarIdx α = i) (htbl : tailBlockLen α i = l)
    (hSeq : fiberHeadSpots α i l = S) :
    let i₀ : Fin n := ⟨i - 1, by have := (Finset.mem_Icc.mp hi).2; omega⟩
    ¬ IsLuckyPrefCar α i₀ ∧
      (∀ j : Fin n, j.1 < i - 1 → IsLuckyPrefCar α j) ∧
      (∀ j : Fin n, i - 1 < j.1 → IsLuckyPrefCar α j) ∧
      Set.InjOn α (ltCarsFinset n i) ∧
      gapSpot hl ∉ (ltCarsFinset n i).image α ∧
      tailSpots n l ⊆ (ltCarsFinset n i).image α ∧
      occupiedPrefix α (i - 1) = tailSpots n l ∪ S := by
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  let i₀ : Fin n := ⟨i - 1, by omega⟩
  have hi_not : ¬ IsLuckyPrefCar α i₀ :=
    ((unluckyCarIdx_mem_and_iff hL hn).2 i₀).mp (by rwa [show i₀.1 + 1 = i by dsimp [i₀]; omega])
  have ⟨hlt_luck, hinj⟩ := fiber_lt_lucky hn hL hidx
  have hgt_luck : ∀ j : Fin n, i - 1 < j.1 → IsLuckyPrefCar α j := fun j hj ↦ by
    by_contra hnot; have := ((unluckyCarIdx_mem_and_iff hL hn).2 j).mpr hnot; omega
  have ⟨hgap, hsub⟩ := ((tailBlockLen_lt_and_iff hi hinj).2 hl).mp htbl
  have hocc_eq : occupiedPrefix α (i - 1) = tailSpots n l ∪ S := by
    rw [occupiedPrefix_eq_image_of_forall_lt_lucky α (by omega) hlt_luck]
    ext s; simp only [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases ht : α j ∈ tailSpots n l
      · exact Or.inl ht
      · refine Or.inr ?_; rw [← hSeq, fiberHeadSpots]
        exact Finset.mem_image_of_mem α (Finset.mem_sdiff.mpr
          ⟨hj, by rw [fiberTailCars, Finset.mem_filter]; exact fun h ↦ ht h.2⟩)
    · rintro (ht | hs)
      · exact Finset.mem_image.mp (hsub ht)
      · rw [← hSeq, fiberHeadSpots] at hs
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨j, (Finset.mem_sdiff.mp hj).1, rfl⟩
  exact ⟨hi_not, hlt_luck, hgt_luck, hinj, hgap, hsub, hocc_eq⟩

private def assemblePref {n : ℕ} (i l : ℕ) (A S : Finset (Fin n))
    (f1 : ↥A ↪ ↥(tailSpots n l)) (f2 : ↥(ltCarsFinset n i \ A) ↪ ↥S)
    (y : Fin n) (g : ↥(gtCarsFinset n i) ↪ Fin n) (k : Fin n) : Fin n :=
  if hlt : k.1 < i - 1 then
    if hk : k ∈ A then (f1 ⟨k, hk⟩).1
    else (f2 ⟨k, Finset.mem_sdiff.mpr ⟨mem_ltCarsFinset.mpr hlt, hk⟩⟩).1
  else if hgt : i - 1 < k.1 then
    g ⟨k, mem_gtCarsFinset.mpr hgt⟩
  else y

private theorem assemblePref_lt_mem {n i l : ℕ} {A S : Finset (Fin n)}
    (f1 : ↥A ↪ ↥(tailSpots n l)) (f2 : ↥(ltCarsFinset n i \ A) ↪ ↥S) (y : Fin n)
    (g : ↥(gtCarsFinset n i) ↪ Fin n) {k : Fin n} (hk : k ∈ A) (hA : A ⊆ ltCarsFinset n i) :
    assemblePref i l A S f1 f2 y g k = (f1 ⟨k, hk⟩).1 := by
  have hlt : k.1 < i - 1 := mem_ltCarsFinset.mp (hA hk)
  dsimp only [assemblePref]; rw [dite_eq_left hlt, dite_eq_left hk]

private theorem assemblePref_lt_notMem {n i l : ℕ} {A S : Finset (Fin n)}
    (f1 : ↥A ↪ ↥(tailSpots n l)) (f2 : ↥(ltCarsFinset n i \ A) ↪ ↥S) (y : Fin n)
    (g : ↥(gtCarsFinset n i) ↪ Fin n) {k : Fin n} (hk : k ∈ ltCarsFinset n i \ A) :
    assemblePref i l A S f1 f2 y g k = (f2 ⟨k, hk⟩).1 := by
  have hlt : k.1 < i - 1 := mem_ltCarsFinset.mp (Finset.mem_sdiff.mp hk).1
  have hnot : k ∉ A := (Finset.mem_sdiff.mp hk).2
  dsimp only [assemblePref]; rw [dite_eq_left hlt, dite_eq_right hnot]

private theorem assemblePref_self {n i l : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (A S : Finset (Fin n))
    (f1 : ↥A ↪ ↥(tailSpots n l)) (f2 : ↥(ltCarsFinset n i \ A) ↪ ↥S) (y : Fin n)
    (g : ↥(gtCarsFinset n i) ↪ Fin n) :
    assemblePref i l A S f1 f2 y g ⟨i - 1, by omega⟩ = y := by
  have h1 : ¬ (⟨i - 1, by omega⟩ : Fin n).1 < i - 1 := by dsimp; omega
  have h2 : ¬ i - 1 < (⟨i - 1, by omega⟩ : Fin n).1 := by dsimp; omega
  dsimp only [assemblePref]; rw [dite_eq_right h1, dite_eq_right h2]

private theorem assemblePref_gt {n i l : ℕ} {A S : Finset (Fin n)}
    (f1 : ↥A ↪ ↥(tailSpots n l)) (f2 : ↥(ltCarsFinset n i \ A) ↪ ↥S) (y : Fin n)
    (g : ↥(gtCarsFinset n i) ↪ Fin n) {k : Fin n} (hk : k ∈ gtCarsFinset n i) :
    assemblePref i l A S f1 f2 y g k = g ⟨k, hk⟩ := by
  have hgt : i - 1 < k.1 := mem_gtCarsFinset.mp hk
  have hnot : ¬ k.1 < i - 1 := by omega
  dsimp only [assemblePref]; rw [dite_eq_right hnot, dite_eq_left hgt]

private theorem assemblePref_prefix_props {n : ℕ} {i l : ℕ} (hi : i ∈ Finset.Icc 2 n)
    (hl : l < n) {A S : Finset (Fin n)} (hA : A ∈ (ltCarsFinset n i).powersetCard l)
    (hS : S ∈ (headSpots n l).powersetCard (i - 1 - l))
    (f1 : ↥A ↪ ↥(tailSpots n l)) (f2 : ↥(ltCarsFinset n i \ A) ↪ ↥S)
    (y : Fin n) (g : ↥(gtCarsFinset n i) ↪ Fin n) :
    let α := assemblePref i l A S f1 f2 y g
    (∀ j : Fin n, j.1 < i - 1 → IsLuckyPrefCar α j) ∧
      occupiedPrefix α (i - 1) = tailSpots n l ∪ S ∧
      fiberTailCars α i l = A ∧ fiberHeadSpots α i l = S ∧ tailBlockLen α i = l := by
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hA_sub : A ⊆ ltCarsFinset n i := (Finset.mem_powersetCard.mp hA).1
  have hA_card : A.card = l := (Finset.mem_powersetCard.mp hA).2
  have hS_sub : S ⊆ headSpots n l := (Finset.mem_powersetCard.mp hS).1
  have hS_card : S.card = i - 1 - l := (Finset.mem_powersetCard.mp hS).2
  have hdisj : Disjoint (tailSpots n l) S := (disjoint_tailSpots_headSpots hl).mono_right hS_sub
  let α := assemblePref i l A S f1 f2 y g
  have hinj : Set.InjOn α (ltCarsFinset n i) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only [α] at heq
    by_cases h1 : j₁ ∈ A <;> by_cases h2 : j₂ ∈ A
    · rw [assemblePref_lt_mem f1 f2 y g h1 hA_sub, assemblePref_lt_mem f1 f2 y g h2 hA_sub] at heq
      exact congrArg Subtype.val (f1.injective (Subtype.ext heq))
    · have h2c := Finset.mem_sdiff.mpr ⟨hj₂, h2⟩
      rw [assemblePref_lt_mem f1 f2 y g h1 hA_sub, assemblePref_lt_notMem f1 f2 y g h2c] at heq
      exact absurd (heq ▸ (f1 ⟨j₁, h1⟩).2)
        (Finset.disjoint_left.mp hdisj |>.mt (not_not.mpr (f2 ⟨j₂, h2c⟩).2))
    · have h1c := Finset.mem_sdiff.mpr ⟨hj₁, h1⟩
      rw [assemblePref_lt_notMem f1 f2 y g h1c, assemblePref_lt_mem f1 f2 y g h2 hA_sub] at heq
      exact absurd (heq.symm ▸ (f1 ⟨j₂, h2⟩).2)
        (Finset.disjoint_left.mp hdisj |>.mt (not_not.mpr (f2 ⟨j₁, h1c⟩).2))
    · have h1c := Finset.mem_sdiff.mpr ⟨hj₁, h1⟩
      have h2c := Finset.mem_sdiff.mpr ⟨hj₂, h2⟩
      rw [assemblePref_lt_notMem f1 f2 y g h1c, assemblePref_lt_notMem f1 f2 y g h2c] at heq
      exact congrArg Subtype.val (f2.injective (Subtype.ext heq))
  have hlt_luck : ∀ j : Fin n, j.1 < i - 1 → IsLuckyPrefCar α j := by
    rw [forall_lt_isLuckyPrefCar_iff_injOn]; exact hinj
  have hbij1 : Function.Bijective f1 := (Fintype.bijective_iff_injective_and_card f1).mpr
    ⟨f1.injective, by rw [Fintype.card_coe, hA_card, Fintype.card_coe, card_tailSpots hl.le]⟩
  have hbij2 : Function.Bijective f2 := (Fintype.bijective_iff_injective_and_card f2).mpr
    ⟨f2.injective, by rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hA_sub,
      card_ltCarsFinset (by omega), hA_card, hS_card]⟩
  have him : (ltCarsFinset n i).image α = tailSpots n l ∪ S := by
    ext s; simp only [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨j, hj, rfl⟩; dsimp only [α]
      by_cases hjA : j ∈ A
      · rw [assemblePref_lt_mem f1 f2 y g hjA hA_sub]; exact Or.inl (f1 ⟨j, hjA⟩).2
      · rw [assemblePref_lt_notMem f1 f2 y g (Finset.mem_sdiff.mpr ⟨hj, hjA⟩)]
        exact Or.inr (f2 ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjA⟩⟩).2
    · rintro (ht | hs)
      · obtain ⟨j, hj⟩ := hbij1.2 ⟨s, ht⟩; refine ⟨j.1, hA_sub j.2, ?_⟩
        dsimp only [α]; rw [assemblePref_lt_mem f1 f2 y g j.2 hA_sub]; exact congrArg Subtype.val hj
      · obtain ⟨j, hj⟩ := hbij2.2 ⟨s, hs⟩; refine ⟨j.1, (Finset.mem_sdiff.mp j.2).1, ?_⟩
        dsimp only [α]; rw [assemblePref_lt_notMem f1 f2 y g j.2]; exact congrArg Subtype.val hj
  have hocc : occupiedPrefix α (i - 1) = tailSpots n l ∪ S := by
    rw [occupiedPrefix_eq_image_of_forall_lt_lucky α (by omega) hlt_luck]; exact him
  have hA_eq : fiberTailCars α i l = A := by
    ext j; simp only [fiberTailCars, Finset.mem_filter]; dsimp only [α]
    by_cases hjA : j ∈ A
    · refine ⟨fun _ ↦ hjA, fun _ ↦ ⟨hA_sub hjA, ?_⟩⟩
      rw [assemblePref_lt_mem f1 f2 y g hjA hA_sub]; exact (f1 ⟨j, hjA⟩).2
    · refine ⟨fun ⟨hj, ht⟩ ↦ False.elim ?_, fun h ↦ absurd h hjA⟩
      rw [assemblePref_lt_notMem f1 f2 y g (Finset.mem_sdiff.mpr ⟨hj, hjA⟩)] at ht
      exact Finset.disjoint_left.mp hdisj ht (f2 ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjA⟩⟩).2
  have hS_eq : fiberHeadSpots α i l = S := by
    rw [fiberHeadSpots, hA_eq]; ext s; rw [Finset.mem_image]; dsimp only [α]
    constructor
    · rintro ⟨j, hj, rfl⟩; rw [assemblePref_lt_notMem f1 f2 y g hj]; exact (f2 ⟨j, hj⟩).2
    · intro hs; obtain ⟨j, hj⟩ := hbij2.2 ⟨s, hs⟩
      refine ⟨j.1, j.2, ?_⟩
      rw [assemblePref_lt_notMem f1 f2 y g j.2]; exact congrArg Subtype.val hj
  have htbl : tailBlockLen α i = l := ((tailBlockLen_lt_and_iff hi hinj).2 hl).mpr
    ⟨by rw [him, Finset.mem_union, not_or]
        exact ⟨gapSpot_notMem_tailSpots hl, fun h ↦ gapSpot_notMem_headSpots hl (hS_sub h)⟩,
      by rw [him]; exact Finset.subset_union_left⟩
  exact ⟨hlt_luck, hocc, hA_eq, hS_eq, htbl⟩

private theorem assemblePref_mem_nearlyLuckyPrefs {n : ℕ} (hn : 2 ≤ n) {i l : ℕ}
    (hi : i ∈ Finset.Icc 2 n) (hl : l < n) {A S : Finset (Fin n)}
    (hA : A ∈ (ltCarsFinset n i).powersetCard l)
    (hS : S ∈ (headSpots n l).powersetCard (i - 1 - l))
    (f1 : ↥A ↪ ↥(tailSpots n l)) (f2 : ↥(ltCarsFinset n i \ A) ↪ ↥S)
    (y : Fin n) (g : ↥(gtCarsFinset n i) ↪ Fin n)
    (hy_occ : y ∈ tailSpots n l ∪ S)
    (hg_not : ∀ j : ↥(gtCarsFinset n i),
      g j ∉ occupiedPrefix (assemblePref i l A S f1 f2 y g) ((i - 1) + 1)) :
    let α := assemblePref i l A S f1 f2 y g
    let i₀ : Fin n := ⟨i - 1, by have := (Finset.mem_Icc.mp hi).2; omega⟩
    α ∈ nearlyLuckyPrefs n ∧ ¬ IsLuckyPrefCar α i₀ ∧ unluckyCarIdx α = i := by
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  let i₀ : Fin n := ⟨i - 1, by omega⟩
  have hprops := assemblePref_prefix_props hi hl hA hS f1 f2 y g
  let α := assemblePref i l A S f1 f2 y g
  have hi_not : ¬ IsLuckyPrefCar α i₀ := by
    rw [isLuckyPrefCar_iff_notMem, not_not]; exact hprops.2.1 ▸
      (by rw [show α i₀ = y from assemblePref_self (by omega) hin A S f1 f2 y g]; exact hy_occ)
  have hgt_luck : ∀ j : Fin n, i₀.1 < j.1 → IsLuckyPrefCar α j := by
    rw [forall_gt_isLuckyPrefCar_iff]
    refine ⟨fun j hj ↦ ?_, fun j₁ hj₁ j₂ hj₂ heq ↦ ?_⟩
    · have hj' : j ∈ gtCarsFinset n i := mem_gtCarsFinset.mpr hj
      dsimp only [α]; rw [assemblePref_gt f1 f2 y g hj']; exact hg_not ⟨j, hj'⟩
    · have hj₁' : j₁ ∈ gtCarsFinset n i := mem_gtCarsFinset.mpr (Finset.mem_filter.mp hj₁).2
      have hj₂' : j₂ ∈ gtCarsFinset n i := mem_gtCarsFinset.mpr (Finset.mem_filter.mp hj₂).2
      dsimp only [α] at heq
      rw [assemblePref_gt f1 f2 y g hj₁', assemblePref_gt f1 f2 y g hj₂'] at heq
      exact congrArg Subtype.val (g.injective heq)
  have hL : α ∈ nearlyLuckyPrefs n := by
    rw [mem_nearlyLuckyPrefs_iff_existsUnique_not_lucky (by omega : 1 ≤ n)]
    refine ⟨i₀, hi_not, fun j hj ↦ ?_⟩
    rcases lt_trichotomy j.1 i₀.1 with hlt | heq | hgt
    · exact absurd (hprops.1 j hlt) hj
    · exact Fin.ext heq
    · exact absurd (hgt_luck j hgt) hj
  have hidx : unluckyCarIdx α = i := by
    rw [show i = i₀.1 + 1 by dsimp [i₀]; omega]
    exact ((unluckyCarIdx_mem_and_iff hL hn).2 i₀).mpr hi_not
  exact ⟨hL, hi_not, hidx⟩

private theorem assemblePref_left_inv {n i l : ℕ} {A S : Finset (Fin n)}
    (hi : i ∈ Finset.Icc 2 n) (hA : A ⊆ ltCarsFinset n i) {α : Fin n → Fin n}
    (f1 : ↥A ↪ ↥(tailSpots n l)) (hf1 : ∀ j : ↥A, (f1 j).1 = α j.1)
    (f2 : ↥(ltCarsFinset n i \ A) ↪ ↥S) (hf2 : ∀ j : ↥(ltCarsFinset n i \ A), (f2 j).1 = α j.1)
    (y : Fin n) (hy : α ⟨i - 1, by have h := Finset.mem_Icc.mp hi; omega⟩ = y)
    (g : ↥(gtCarsFinset n i) ↪ Fin n) (hg : ∀ j : ↥(gtCarsFinset n i), g j = α j.1) :
    assemblePref i l A S f1 f2 y g = α := by
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  funext k
  rcases lt_trichotomy k.1 (i - 1) with hlt | heq | hgt
  · by_cases hk : k ∈ A
    · rw [assemblePref_lt_mem f1 f2 _ g hk hA]; exact hf1 ⟨k, hk⟩
    · have hk' := Finset.mem_sdiff.mpr ⟨mem_ltCarsFinset.mpr hlt, hk⟩
      rw [assemblePref_lt_notMem f1 f2 _ g hk']; exact hf2 ⟨k, hk'⟩
  · have hk : k = ⟨i - 1, by omega⟩ := Fin.ext heq
    rw [hk, assemblePref_self (by omega) hin, hy]
  · have hk' := mem_gtCarsFinset.mpr hgt
    rw [assemblePref_gt f1 f2 _ g hk']; exact hg ⟨k, hk'⟩

private def fiberF1 {n i l : ℕ} {A : Finset (Fin n)} (α : Fin n → Fin n)
    (hA : A ⊆ ltCarsFinset n i) (hinj : Set.InjOn α (ltCarsFinset n i))
    (hAeq : fiberTailCars α i l = A) : ↥A ↪ ↥(tailSpots n l) :=
  ⟨fun j ↦ ⟨α j.1, (Finset.mem_filter.mp
      (show j.1 ∈ fiberTailCars α i l by rw [hAeq]; exact j.2)).2⟩,
    fun j₁ j₂ heq ↦ Subtype.ext (hinj (hA j₁.2) (hA j₂.2) (congrArg Subtype.val heq))⟩

private def fiberF2 {n i l : ℕ} {A S : Finset (Fin n)} (α : Fin n → Fin n)
    (hinj : Set.InjOn α (ltCarsFinset n i)) (hAeq : fiberTailCars α i l = A)
    (hSeq : fiberHeadSpots α i l = S) : ↥(ltCarsFinset n i \ A) ↪ ↥S :=
  ⟨fun j ↦ ⟨α j.1, by rw [← hSeq, fiberHeadSpots, hAeq]; exact Finset.mem_image_of_mem α j.2⟩,
    fun j₁ j₂ heq ↦ Subtype.ext (hinj (Finset.sdiff_subset j₁.2)
      (Finset.sdiff_subset j₂.2) (congrArg Subtype.val heq))⟩

private def fiberG {n i : ℕ} {T : Finset (Fin n)} (α : Fin n → Fin n)
    (hgt : (∀ j : Fin n, i - 1 < j.1 → α j ∉ T) ∧
      Set.InjOn α (Finset.univ.filter fun j : Fin n ↦ i - 1 < j.1)) :
    ↥(gtCarsFinset n i) ↪ ↥(Finset.univ \ T) :=
  ⟨fun j ↦ ⟨α j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgt.1 j.1 (mem_gtCarsFinset.mp j.2)⟩⟩,
    fun j₁ j₂ heq ↦ Subtype.ext (hgt.2
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_gtCarsFinset.mp j₁.2⟩))
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_gtCarsFinset.mp j₂.2⟩))
      (congrArg Subtype.val heq))⟩

private noncomputable def nonParkingLeafEquiv {n : ℕ} (hn : 2 ≤ n) {i l : ℕ}
    (hi : i ∈ Finset.Icc 2 n) (hl : l ∈ Finset.Icc 1 (i - 1))
    {A S : Finset (Fin n)} (hA : A ∈ (ltCarsFinset n i).powersetCard l)
    (hS : S ∈ (headSpots n l).powersetCard (i - 1 - l)) :
    { α : Fin n → Fin n //
        α ∈ nearlyLuckyNonParking n ∧ unluckyCarIdx α = i ∧
          tailBlockLen α i = l ∧ fiberTailCars α i l = A ∧ fiberHeadSpots α i l = S } ≃
      (↥A ↪ ↥(tailSpots n l)) × (↥(ltCarsFinset n i \ A) ↪ ↥S) ×
        ↥(tailSpots n l) × (↥(gtCarsFinset n i) ↪ ↥(Finset.univ \ (tailSpots n l ∪ S))) :=
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hli : l ≤ i - 1 := (Finset.mem_Icc.mp hl).2
  have hln : l < n := by omega
  let i₀ : Fin n := ⟨i - 1, by omega⟩
  { toFun := fun ⟨α, hαNP, hidx, htbl, hAeq, hSeq⟩ ↦
      have hL := (mem_nearlyLuckyNonParking.mp hαNP).1
      have hd := fiber_prefix_data hn hi hln hL hidx htbl hSeq
      have hnone := (mem_nearlyLuckyNonParking_iff_parkPrefCar?_eq_none hL hd.1).mp hαNP
      have hocc_succ : occupiedPrefix α (i₀.1 + 1) = tailSpots n l ∪ S := by
        rw [occupiedPrefix_fin_succ_eq_none hnone]; exact hd.2.2.2.2.2.2
      have hgt_cond := (forall_gt_isLuckyPrefCar_iff α i₀).mp hd.2.2.1
      have hy_tail : α i₀ ∈ tailSpots n l := by
        rw [← gapSpot_lt_iff_mem_tailSpots hln]; by_contra hle
        have hmem := (parkPrefCar?_eq_none_iff α i₀).mp hnone (gapSpot hln) (not_lt.mp hle)
        rw [occupiedPrefix_eq_image_of_forall_lt_lucky α (by omega) hd.2.1] at hmem
        exact hd.2.2.2.2.1 hmem
      (fiberF1 α (Finset.mem_powersetCard.mp hA).1 hd.2.2.2.1 hAeq,
       fiberF2 α hd.2.2.2.1 hAeq hSeq, ⟨α i₀, hy_tail⟩,
       fiberG α ⟨fun j hj ↦ hocc_succ ▸ hgt_cond.1 j hj, hgt_cond.2⟩)
    invFun := fun (f1, f2, ⟨y, hy⟩, g) ↦
      let g' : ↥(gtCarsFinset n i) ↪ Fin n :=
        ⟨fun j ↦ (g j).1, fun _ _ h ↦ g.injective (Subtype.ext h)⟩
      let α := assemblePref i l A S f1 f2 y g'
      have hprops := assemblePref_prefix_props hi hln hA hS f1 f2 y g'
      have hαi : α i₀ = y := assemblePref_self (by omega) hin A S f1 f2 y g'
      have hnone : parkPrefCar? α i₀ = none := by
        rw [parkPrefCar?_eq_none_iff, hprops.2.1, hαi]; intro s hys
        exact Finset.mem_union_left S
          (mem_tailSpots.mpr (le_trans (mem_tailSpots.mp hy) (Fin.le_def.mp hys)))
      have hocc_succ : occupiedPrefix α (i₀.1 + 1) = tailSpots n l ∪ S := by
        rw [occupiedPrefix_fin_succ_eq_none hnone, hprops.2.1]
      have hmem := assemblePref_mem_nearlyLuckyPrefs hn hi hln hA hS f1 f2 y g'
        (Finset.mem_union_left S hy) fun j ↦ by
          dsimp only [g']; rw [hocc_succ]; exact (Finset.mem_sdiff.mp (g j).2).2
      ⟨α, (mem_nearlyLuckyNonParking_iff_parkPrefCar?_eq_none hmem.1 hmem.2.1).mpr hnone,
        hmem.2.2, hprops.2.2.2.2, hprops.2.2.1, hprops.2.2.2.1⟩
    left_inv := fun ⟨α, _⟩ ↦ Subtype.ext (assemblePref_left_inv hi
      (Finset.mem_powersetCard.mp hA).1 _ (fun _ ↦ rfl) _ (fun _ ↦ rfl) _ rfl _ (fun _ ↦ rfl))
    right_inv := fun (f1, f2, ⟨y, hy⟩, g) ↦ by
      refine Prod.ext (DFunLike.ext _ _ fun j ↦ Subtype.ext ?_)
        (Prod.ext (DFunLike.ext _ _ fun j ↦ Subtype.ext ?_)
          (Prod.ext (Subtype.ext ?_) (DFunLike.ext _ _ fun j ↦ Subtype.ext ?_)))
      · exact assemblePref_lt_mem _ _ _ _ j.2 (Finset.mem_powersetCard.mp hA).1
      · exact assemblePref_lt_notMem _ _ _ _ j.2
      · exact assemblePref_self (by omega) hin _ _ _ _ _ _
      · exact assemblePref_gt _ _ _ _ j.2 }

private noncomputable def parkingLeafEquiv {n : ℕ} (hn : 2 ≤ n) {i l : ℕ}
    (hi : i ∈ Finset.Icc 2 n) (hl : l ∈ Finset.range i)
    {A S : Finset (Fin n)} (hA : A ∈ (ltCarsFinset n i).powersetCard l)
    (hS : S ∈ (headSpots n l).powersetCard (i - 1 - l))
    {y : Fin n} (hy : y ∈ S) :
    { α : Fin n → Fin n //
        α ∈ nearlyLuckyParking n ∧ unluckyCarIdx α = i ∧
          tailBlockLen α i = l ∧ fiberTailCars α i l = A ∧ fiberHeadSpots α i l = S ∧
          α ⟨i - 1, by have := (Finset.mem_Icc.mp hi).2; omega⟩ = y } ≃
      (↥A ↪ ↥(tailSpots n l)) × (↥(ltCarsFinset n i \ A) ↪ ↥S) ×
        (↥(gtCarsFinset n i) ↪ ↥(Finset.univ \ insert (parkSpotD (tailSpots n l ∪ S) y)
          (tailSpots n l ∪ S))) :=
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hli : l < i := Finset.mem_range.mp hl
  have hln : l < n := by omega
  let i₀ : Fin n := ⟨i - 1, by omega⟩
  have hy_le : y ≤ gapSpot hln :=
    le_of_lt ((lt_gapSpot_iff_mem_headSpots hln y).mpr ((Finset.mem_powersetCard.mp hS).1 hy))
  have hgap_not : gapSpot hln ∉ tailSpots n l ∪ S := by
    rw [Finset.mem_union, not_or]
    exact ⟨gapSpot_notMem_tailSpots hln, fun h ↦ gapSpot_notMem_headSpots hln
      ((Finset.mem_powersetCard.mp hS).1 h)⟩
  { toFun := fun ⟨α, hαP, hidx, htbl, hAeq, hSeq, hαy⟩ ↦
      have hL := (mem_nearlyLuckyParking.mp hαP).1
      have hd := fiber_prefix_data hn hi hln hL hidx htbl hSeq
      have hspot := (firstAvailableSpot_eq_some_parkSpotD hgap_not hy_le).1
      have hcar_eq : parkPrefCar? α i₀ = some (parkSpotD (tailSpots n l ∪ S) y) := by
        rw [parkPrefCar?_def, hd.2.2.2.2.2.2, hαy, hspot]
      have hocc_succ : occupiedPrefix α (i₀.1 + 1) =
          insert (parkSpotD (tailSpots n l ∪ S) y) (tailSpots n l ∪ S) := by
        rw [occupiedPrefix_fin_succ_eq_some hcar_eq, hd.2.2.2.2.2.2]
      have hgt_cond := (forall_gt_isLuckyPrefCar_iff α i₀).mp hd.2.2.1
      (fiberF1 α (Finset.mem_powersetCard.mp hA).1 hd.2.2.2.1 hAeq,
       fiberF2 α hd.2.2.2.1 hAeq hSeq,
       fiberG α ⟨fun j hj ↦ hocc_succ ▸ hgt_cond.1 j hj, hgt_cond.2⟩)
    invFun := fun (f1, f2, g) ↦
      let g' : ↥(gtCarsFinset n i) ↪ Fin n :=
        ⟨fun j ↦ (g j).1, fun _ _ h ↦ g.injective (Subtype.ext h)⟩
      let α := assemblePref i l A S f1 f2 y g'
      have hprops := assemblePref_prefix_props hi hln hA hS f1 f2 y g'
      have hαi : α i₀ = y := assemblePref_self (by omega) hin A S f1 f2 y g'
      have hspot := (firstAvailableSpot_eq_some_parkSpotD hgap_not hy_le).1
      have hcar_eq : parkPrefCar? α i₀ = some (parkSpotD (tailSpots n l ∪ S) y) := by
        rw [parkPrefCar?_def, hprops.2.1, hαi, hspot]
      have hsome : (parkPrefCar? α i₀).isSome := by rw [hcar_eq]; simp
      have hocc_succ : occupiedPrefix α (i₀.1 + 1) =
          insert (parkSpotD (tailSpots n l ∪ S) y) (tailSpots n l ∪ S) := by
        rw [occupiedPrefix_fin_succ_eq_some hcar_eq, hprops.2.1]
      have hmem := assemblePref_mem_nearlyLuckyPrefs hn hi hln hA hS f1 f2 y g'
        (Finset.mem_union_right _ hy) fun j ↦ by
          dsimp only [g']; rw [hocc_succ]; exact (Finset.mem_sdiff.mp (g j).2).2
      ⟨α, (mem_nearlyLuckyParking_iff_parkPrefCar?_isSome hmem.1 hmem.2.1).mpr hsome,
        hmem.2.2, hprops.2.2.2.2, hprops.2.2.1, hprops.2.2.2.1, hαi⟩
    left_inv := fun ⟨α, _, _, _, _, _, hαy⟩ ↦ Subtype.ext (assemblePref_left_inv hi
      (Finset.mem_powersetCard.mp hA).1 _ (fun _ ↦ rfl) _ (fun _ ↦ rfl) y hαy _ (fun _ ↦ rfl))
    right_inv := fun (f1, f2, g) ↦ by
      refine Prod.ext (DFunLike.ext _ _ fun j ↦ Subtype.ext ?_)
        (Prod.ext (DFunLike.ext _ _ fun j ↦ Subtype.ext ?_)
          (DFunLike.ext _ _ fun j ↦ Subtype.ext ?_))
      · exact assemblePref_lt_mem _ _ _ _ j.2 (Finset.mem_powersetCard.mp hA).1
      · exact assemblePref_lt_notMem _ _ _ _ j.2
      · exact assemblePref_gt _ _ _ _ j.2 }

private theorem fiberHeadSpots_mem_product {n l i : ℕ} (hn : 2 ≤ n)
    (hi : i ∈ Finset.Icc 2 n) (hl : l < n) {α : Fin n → Fin n} (hL : α ∈ nearlyLuckyPrefs n)
    (hidx : unluckyCarIdx α = i) (htbl : tailBlockLen α i = l) :
    (fiberTailCars α i l, fiberHeadSpots α i l) ∈
      (ltCarsFinset n i).powersetCard l ×ˢ (headSpots n l).powersetCard (i - 1 - l) := by
  have hinj := (fiber_lt_lucky hn hL hidx).2
  have ⟨hgap, hsub⟩ := ((tailBlockLen_lt_and_iff hi hinj).2 hl).mp htbl
  exact Finset.mem_product.mpr (fiberHeadSpots_subset_and_card hl hi hinj hgap hsub rfl rfl)

/-- Direct combinatorial enumeration of the non-parking preference lists with `n - 1` lucky
cars, stratified by the unique unlucky car `i` and the contiguous block length `l` at the end
of the street. -/
theorem card_nearlyLuckyNonParking_sum {n : ℕ} (hn : 2 ≤ n) :
    (nearlyLuckyNonParking n).card =
      ∑ i ∈ Finset.Icc 2 n, ∑ l ∈ Finset.Icc 1 (i - 1),
        l * (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
          (i - 1 - l).factorial * (n - i + 1).choose (n - i) * (n - i).factorial := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := unluckyCarIdx) (t := Finset.Icc 2 n)
    (fun α hα ↦ (unluckyCarIdx_mem_and_iff (mem_nearlyLuckyNonParking.mp hα).1 hn).1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  let i₀ : Fin n := ⟨i - 1, by omega⟩
  have hmaps_l : ∀ α ∈ (nearlyLuckyNonParking n).filter (fun α ↦ unluckyCarIdx α = i),
      tailBlockLen α i ∈ Finset.Icc 1 (i - 1) := fun α hα ↦ by
    obtain ⟨hαNP, hidx⟩ := Finset.mem_filter.mp hα
    have hL := (mem_nearlyLuckyNonParking.mp hαNP).1
    have hi_not := ((unluckyCarIdx_mem_and_iff hL hn).2 i₀).mp
      (by rwa [show i₀.1 + 1 = i by dsimp [i₀]; omega])
    have hnone := (mem_nearlyLuckyNonParking_iff_parkPrefCar?_eq_none hL hi_not).mp hαNP
    have ⟨hlt_luck, hinj⟩ := fiber_lt_lucky hn hL hidx
    have ⟨hlt_i, hiff⟩ := tailBlockLen_lt_and_iff hi hinj
    have htbl_n : tailBlockLen α i < n := by omega
    have ⟨hgap, _⟩ := (hiff htbl_n).mp rfl
    have hocc_eq : occupiedPrefix α (i - 1) = (ltCarsFinset n i).image α :=
      occupiedPrefix_eq_image_of_forall_lt_lucky α (by omega) hlt_luck
    have hgt : gapSpot htbl_n < α i₀ := by
      by_contra hle
      have hmem := (parkPrefCar?_eq_none_iff α i₀).mp hnone (gapSpot htbl_n) (not_lt.mp hle)
      rw [hocc_eq] at hmem; exact hgap hmem
    rw [gapSpot_lt_iff_mem_tailSpots, mem_tailSpots] at hgt
    have hl1 : 1 ≤ tailBlockLen α i := by have := (α i₀).2; omega
    exact Finset.mem_Icc.mpr ⟨hl1, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps_l]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hli : l ≤ i - 1 := (Finset.mem_Icc.mp hl).2
  have hln : l < n := by omega
  let S₁ := ((nearlyLuckyNonParking n).filter fun α ↦ unluckyCarIdx α = i).filter
    fun α ↦ tailBlockLen α i = l
  have hmaps_AS : ∀ α ∈ S₁, (fiberTailCars α i l, fiberHeadSpots α i l) ∈
      (ltCarsFinset n i).powersetCard l ×ˢ (headSpots n l).powersetCard (i - 1 - l) := fun α hα ↦ by
    obtain ⟨hα1, htbl⟩ := Finset.mem_filter.mp hα
    obtain ⟨hαNP, hidx⟩ := Finset.mem_filter.mp hα1
    exact fiberHeadSpots_mem_product hn hi hln (mem_nearlyLuckyNonParking.mp hαNP).1 hidx htbl
  rw [Finset.card_eq_sum_card_fiberwise hmaps_AS]
  have hleaf :
      ∀ p ∈ (ltCarsFinset n i).powersetCard l ×ˢ (headSpots n l).powersetCard (i - 1 - l),
        (S₁.filter fun α ↦ (fiberTailCars α i l, fiberHeadSpots α i l) = p).card =
          l * l.factorial * (i - 1 - l).factorial *
            (n - i + 1).choose (n - i) * (n - i).factorial := fun ⟨A, S⟩ hp ↦ by
    obtain ⟨hA, hS⟩ := Finset.mem_product.mp hp
    have hA_sub : A ⊆ ltCarsFinset n i := (Finset.mem_powersetCard.mp hA).1
    have hA_card : A.card = l := (Finset.mem_powersetCard.mp hA).2
    have hS_sub : S ⊆ headSpots n l := (Finset.mem_powersetCard.mp hS).1
    have hS_card : S.card = i - 1 - l := (Finset.mem_powersetCard.mp hS).2
    have hdisj : Disjoint (tailSpots n l) S := (disjoint_tailSpots_headSpots hln).mono_right hS_sub
    have hfilt :
        (S₁.filter fun α ↦ (fiberTailCars α i l, fiberHeadSpots α i l) = (A, S)).card =
          Fintype.card { α : Fin n → Fin n //
            α ∈ nearlyLuckyNonParking n ∧ unluckyCarIdx α = i ∧
              tailBlockLen α i = l ∧ fiberTailCars α i l = A ∧ fiberHeadSpots α i l = S } := by
      rw [Fintype.card_subtype]; congr 1; ext α
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, and_assoc]
    rw [hfilt, Fintype.card_congr (nonParkingLeafEquiv hn hi hl hA hS), Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
      Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hA_card, card_tailSpots hln.le,
      Finset.card_sdiff_of_subset hA_sub, card_ltCarsFinset (by omega), hA_card, hS_card,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, card_tailSpots hln.le, hS_card,
      card_gtCarsFinset (by omega), Nat.descFactorial_self, Nat.descFactorial_self,
      Nat.descFactorial_eq_factorial_mul_choose, show l + (i - 1 - l) = i - 1 by omega,
      show n - (i - 1) = n - i + 1 by omega]
    ring
  rw [Finset.sum_congr rfl hleaf, Finset.sum_const, Finset.card_product,
    Finset.card_powersetCard, Finset.card_powersetCard,
    card_ltCarsFinset (by omega), card_headSpots hln, smul_eq_mul]
  ring

/-- Direct combinatorial enumeration of the parking preference lists with `n - 1` lucky cars,
stratified by the unique unlucky car `i` and the contiguous block length `l` at the end of the
street. -/
theorem card_nearlyLuckyParking_sum {n : ℕ} (hn : 2 ≤ n) :
    (nearlyLuckyParking n).card =
      ∑ i ∈ Finset.Icc 2 n, ∑ l ∈ Finset.range i,
        (i - 1 - l) * (i - 1).choose l * l.factorial * (n - l - 1).choose (i - 1 - l) *
          (i - 1 - l).factorial * (n - i).factorial := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := unluckyCarIdx) (t := Finset.Icc 2 n)
    (fun α hα ↦ (unluckyCarIdx_mem_and_iff (mem_nearlyLuckyParking.mp hα).1 hn).1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  let i₀ : Fin n := ⟨i - 1, by omega⟩
  have hmaps_l : ∀ α ∈ (nearlyLuckyParking n).filter (fun α ↦ unluckyCarIdx α = i),
      tailBlockLen α i ∈ Finset.range i := fun α hα ↦ by
    obtain ⟨hαP, hidx⟩ := Finset.mem_filter.mp hα
    exact Finset.mem_range.mpr
      (tailBlockLen_lt_and_iff hi (fiber_lt_lucky hn (mem_nearlyLuckyParking.mp hαP).1 hidx).2).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps_l]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hli : l < i := Finset.mem_range.mp hl
  have hln : l < n := by omega
  let S₁ := ((nearlyLuckyParking n).filter fun α ↦ unluckyCarIdx α = i).filter
    fun α ↦ tailBlockLen α i = l
  have hmaps_AS : ∀ α ∈ S₁, (fiberTailCars α i l, fiberHeadSpots α i l) ∈
      (ltCarsFinset n i).powersetCard l ×ˢ (headSpots n l).powersetCard (i - 1 - l) := fun α hα ↦ by
    obtain ⟨hα1, htbl⟩ := Finset.mem_filter.mp hα
    obtain ⟨hαP, hidx⟩ := Finset.mem_filter.mp hα1
    exact fiberHeadSpots_mem_product hn hi hln (mem_nearlyLuckyParking.mp hαP).1 hidx htbl
  rw [Finset.card_eq_sum_card_fiberwise hmaps_AS]
  have hleaf :
      ∀ p ∈ (ltCarsFinset n i).powersetCard l ×ˢ (headSpots n l).powersetCard (i - 1 - l),
        (S₁.filter fun α ↦ (fiberTailCars α i l, fiberHeadSpots α i l) = p).card =
          (i - 1 - l) * l.factorial * (i - 1 - l).factorial * (n - i).factorial :=
    fun ⟨A, S⟩ hp ↦ by
    obtain ⟨hA, hS⟩ := Finset.mem_product.mp hp
    have hA_sub : A ⊆ ltCarsFinset n i := (Finset.mem_powersetCard.mp hA).1
    have hA_card : A.card = l := (Finset.mem_powersetCard.mp hA).2
    have hS_sub : S ⊆ headSpots n l := (Finset.mem_powersetCard.mp hS).1
    have hS_card : S.card = i - 1 - l := (Finset.mem_powersetCard.mp hS).2
    have hdisj : Disjoint (tailSpots n l) S := (disjoint_tailSpots_headSpots hln).mono_right hS_sub
    have hmaps_y : ∀ α ∈ S₁.filter (fun α ↦ (fiberTailCars α i l, fiberHeadSpots α i l) = (A, S)),
        α i₀ ∈ S := fun α hα ↦ by
      obtain ⟨hαS₁, hAS⟩ := Finset.mem_filter.mp hα
      obtain ⟨hα1, htbl⟩ := Finset.mem_filter.mp hαS₁
      obtain ⟨hαP, hidx⟩ := Finset.mem_filter.mp hα1
      obtain ⟨_, hSeq⟩ := Prod.mk.inj hAS
      have hL := (mem_nearlyLuckyParking.mp hαP).1
      have hi_not := ((unluckyCarIdx_mem_and_iff hL hn).2 i₀).mp
        (by rwa [show i₀.1 + 1 = i by dsimp [i₀]; omega])
      have hsome := (mem_nearlyLuckyParking_iff_parkPrefCar?_isSome hL hi_not).mp hαP
      have ⟨hlt_luck, hinj⟩ := fiber_lt_lucky hn hL hidx
      have hocc_eq : occupiedPrefix α (i - 1) = (ltCarsFinset n i).image α :=
        occupiedPrefix_eq_image_of_forall_lt_lucky α (by omega) hlt_luck
      have hαi_occ : α i₀ ∈ (ltCarsFinset n i).image α := by
        rw [← hocc_eq]; exact not_not.mp ((isLuckyPrefCar_iff_notMem α i₀).not.mp hi_not)
      have hαi_not_tail : α i₀ ∉ tailSpots n l := fun ht ↦ by
        obtain ⟨s, hys, hsnot⟩ := (parkPrefCar?_isSome_iff α i₀).mp hsome
        rw [hocc_eq] at hsnot
        have hle_gap : s ≤ gapSpot hln := by
          by_contra hgt
          have hlt := not_le.mp hgt
          rw [gapSpot_lt_iff_mem_tailSpots] at hlt
          exact hsnot (((tailBlockLen_lt_and_iff hi hinj).2 hln).mp htbl |>.2 hlt)
        exact not_lt_of_ge (le_trans hys hle_gap) ((gapSpot_lt_iff_mem_tailSpots hln _).mpr ht)
      rw [← hSeq, fiberHeadSpots]
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hαi_occ
      refine Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hj, ?_⟩, hj_eq⟩
      rw [fiberTailCars, Finset.mem_filter, hj_eq]; exact fun h ↦ hαi_not_tail h.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps_y]
    have hleaf_y :
        ∀ y ∈ S,
          ((S₁.filter fun α ↦ (fiberTailCars α i l, fiberHeadSpots α i l) = (A, S)).filter
            fun α ↦ α i₀ = y).card =
            l.factorial * (i - 1 - l).factorial * (n - i).factorial := fun y hy ↦ by
      have hy_le : y ≤ gapSpot hln :=
        le_of_lt ((lt_gapSpot_iff_mem_headSpots hln y).mpr (hS_sub hy))
      have hgap_not : gapSpot hln ∉ tailSpots n l ∪ S := by
        rw [Finset.mem_union, not_or]
        exact ⟨gapSpot_notMem_tailSpots hln, fun h ↦ gapSpot_notMem_headSpots hln (hS_sub h)⟩
      have hspot_not := (firstAvailableSpot_eq_some_parkSpotD hgap_not hy_le).2
      have hfilt :
          ((S₁.filter fun α ↦ (fiberTailCars α i l, fiberHeadSpots α i l) = (A, S)).filter
              fun α ↦ α i₀ = y).card =
            Fintype.card { α : Fin n → Fin n //
              α ∈ nearlyLuckyParking n ∧ unluckyCarIdx α = i ∧
                tailBlockLen α i = l ∧ fiberTailCars α i l = A ∧ fiberHeadSpots α i l = S ∧
                α i₀ = y } := by
        rw [Fintype.card_subtype]; congr 1; ext α
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, and_assoc]
      rw [hfilt, Fintype.card_congr (parkingLeafEquiv hn hi hl hA hS hy), Fintype.card_prod,
        Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
        Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
        Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hA_card, card_tailSpots hln.le,
        Finset.card_sdiff_of_subset hA_sub, card_ltCarsFinset (by omega), hA_card, hS_card,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hspot_not, Finset.card_union_of_disjoint hdisj,
        card_tailSpots hln.le, hS_card, card_gtCarsFinset (by omega),
        Nat.descFactorial_self, Nat.descFactorial_self,
        show l + (i - 1 - l) + 1 = i by omega, Nat.descFactorial_self]
      ring
    rw [Finset.sum_congr rfl hleaf_y, Finset.sum_const, hS_card, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hleaf, Finset.sum_const, Finset.card_product,
    Finset.card_powersetCard, Finset.card_powersetCard,
    card_ltCarsFinset (by omega), card_headSpots hln, smul_eq_mul]
  ring

end CombinatorialEnumeration

end Papers.arxiv_2306_13065
