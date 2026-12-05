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

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2306_13065.ParkingLucky

import Mathlib.Data.Fintype.Card

/-!
# Competing-Car Structure of `\mathcal{L}_n` and Enumeration of `N_n`

This module formalizes the structural characterization of preference lists in
`nearlyLuckyPrefs n` (`\mathcal{L}_n`, having `n - 1` lucky cars), the competing-car partition
`\mathcal{L}_n = N_n \sqcup M_n` according to whether car `0` competes, and the bijective
enumeration `|N_n| = n * L_{n - 1}` via order-preserving preference shifts.

The enumeration of `M_n` and the main recurrence proof of `L_n = A_n` live in
`Papers.arxiv_2306_13065.RecurrenceProof`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsCompetingCar`, `IsUndesiredSpot`, `two_le_of_mem_nearlyLuckyPrefs`,
  `card_image_of_mem_nearlyLuckyPrefs`, `existsUnique_undesiredSpot_of_mem_nearlyLuckyPrefs`,
  `existsUnique_card_fiber_eq_two_of_mem_nearlyLuckyPrefs`,
  `card_fiber_le_one_of_ne_of_mem_nearlyLuckyPrefs`,
  `card_competingCars_of_mem_nearlyLuckyPrefs`,
  `not_isCompetingCar_of_ne_of_mem_nearlyLuckyPrefs`, `injective_on_ne_of_competing_pair`:
  duplicate-entry, competing-car, and undesired-spot structure of `\mathcal{L}_n`.
* `nonFirstCompetingPrefs`, `firstCompetingPrefs`, `disjoint_nonFirst_firstCompetingPrefs`,
  `union_nonFirst_firstCompetingPrefs`, `nearlyLuckyCount_eq_add_competing`:
  partition `\mathcal{L}_n = N_n \sqcup M_n` according to whether car `0` competes.
* `nonFirstCompetingEquiv`, `val_nonFirstCompetingEquiv_symm_snd`,
  `nonFirstCompetingEquiv_symm_fst`, `nonFirstCompetingEquiv_symm_snd_eq_predAbove`,
  `card_nonFirstCompetingPrefs`:
  enumeration `|N_n| = n * L_{n - 1}` via order-preserving preference shifts.

## Source correspondence

* `arxivVersion.tex` (`arXiv:2306.13065v1`, Section 2, lines
  324–345):
  - Lines 324–326: duplicate preference, competing cars, and undesired spot structure of
    `\mathcal{L}_n`.
  - Lines 328–335, Equation (6): `nonFirstCompetingPrefs` ($N_n$),
    `firstCompetingPrefs` ($M_n$), and `nearlyLuckyCount_eq_add_competing`.
  - Lines 337–345, Equation (7): `nonFirstCompetingEquiv` and
    `card_nonFirstCompetingPrefs`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2306_13065

/-! ### Duplicate-entry, competing-cars, and undesired-spot structure of `\mathcal{L}_n` -/

section StructureNearlyLucky

/-- Car `i` is a *competing car* for preference list `α` if another car `j ≠ i` shares its
preferred spot `α j = α i`. -/
def IsCompetingCar {n : ℕ} (α : Fin n → Fin n) (i : Fin n) : Prop :=
  ∃ j : Fin n, j ≠ i ∧ α j = α i

/-- Definitional unfolding of `IsCompetingCar`. -/
theorem isCompetingCar_def {n : ℕ} (α : Fin n → Fin n) (i : Fin n) :
    IsCompetingCar α i = (∃ j : Fin n, j ≠ i ∧ α j = α i) := by
  rfl

/-- Characterization of `IsCompetingCar`. -/
@[simp, grind =]
theorem isCompetingCar_iff {n : ℕ} (α : Fin n → Fin n) (i : Fin n) :
    IsCompetingCar α i ↔ ∃ j : Fin n, j ≠ i ∧ α j = α i := by
  rfl

/-- Decidability instance for `IsCompetingCar`. -/
instance instDecidableIsCompetingCar {n : ℕ} (α : Fin n → Fin n) (i : Fin n) :
    Decidable (IsCompetingCar α i) :=
  inferInstanceAs (Decidable (∃ j : Fin n, j ≠ i ∧ α j = α i))

/-- Spot `s` is an *undesired spot* for preference list `α` if no car prefers `s`. -/
def IsUndesiredSpot {n : ℕ} (α : Fin n → Fin n) (s : Fin n) : Prop :=
  ∀ i : Fin n, α i ≠ s

/-- Definitional unfolding of `IsUndesiredSpot`. -/
theorem isUndesiredSpot_def {n : ℕ} (α : Fin n → Fin n) (s : Fin n) :
    IsUndesiredSpot α s = ∀ i : Fin n, α i ≠ s := by
  rfl

/-- Characterization of `IsUndesiredSpot`. -/
@[simp, grind =]
theorem isUndesiredSpot_iff {n : ℕ} (α : Fin n → Fin n) (s : Fin n) :
    IsUndesiredSpot α s ↔ ∀ i : Fin n, α i ≠ s := by
  rfl

/-- Decidability instance for `IsUndesiredSpot`. -/
instance instDecidableIsUndesiredSpot {n : ℕ} (α : Fin n → Fin n) (s : Fin n) :
    Decidable (IsUndesiredSpot α s) :=
  inferInstanceAs (Decidable (∀ i : Fin n, α i ≠ s))

private theorem isUndesiredSpot_iff_notMem_image {n : ℕ} (α : Fin n → Fin n) (s : Fin n) :
    IsUndesiredSpot α s ↔ s ∉ Finset.univ.image α := by
  rw [isUndesiredSpot_iff, Finset.mem_image]
  exact ⟨fun h ⟨i, _, hi⟩ ↦ h i hi, fun h i hi ↦ h ⟨i, Finset.mem_univ i, hi⟩⟩

/-- Any preference list in `nearlyLuckyPrefs n` has length at least `2`. -/
theorem two_le_of_mem_nearlyLuckyPrefs {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) : 2 ≤ n := by
  by_contra hlt
  have hn : n = 0 ∨ n = 1 := by omega
  rcases hn with rfl | rfl
  · simp at hα
  · simp at hα

/-- Every preference list in `nearlyLuckyPrefs n` takes exactly `n - 1` distinct preferred spots.
-/
theorem card_image_of_mem_nearlyLuckyPrefs {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) :
    (Finset.univ.image α).card = n - 1 := by
  have hn2 := two_le_of_mem_nearlyLuckyPrefs hα
  have hnl := (mem_nearlyLuckyPrefs_iff_of_one_le (by omega) (α := α)).mp hα
  have hle_img : n - 1 ≤ (Finset.univ.image α).card := by
    rw [← hnl]
    exact luckyCount_le_card_image α
  have himg_le : (Finset.univ.image α).card ≤ n := by
    simpa [Fintype.card_fin] using (Finset.card_image_le (f := α) (s := Finset.univ))
  have hne : (Finset.univ.image α).card ≠ n := by
    intro heq
    have hinj : Function.Injective α := by
      have hcard : (Finset.univ.image α).card = (Finset.univ : Finset (Fin n)).card := by
        simpa [Fintype.card_fin] using heq
      have hinjOn := Finset.card_image_iff.mp hcard
      intro i j hij
      exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
    have hfull := (luckyCount_eq_iff_injective α).mpr hinj
    omega
  omega

/-- Every preference list in `nearlyLuckyPrefs n` has a unique undesired spot. -/
theorem existsUnique_undesiredSpot_of_mem_nearlyLuckyPrefs {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) :
    ∃! s : Fin n, IsUndesiredSpot α s := by
  have hn2 := two_le_of_mem_nearlyLuckyPrefs hα
  have himg := card_image_of_mem_nearlyLuckyPrefs hα
  have hcompl : (Finset.univ.image α)ᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, himg]
    omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨s, ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [isUndesiredSpot_iff_notMem_image, ← Finset.mem_compl, hs]
    exact Finset.mem_singleton_self s
  · dsimp only at ht
    rw [isUndesiredSpot_iff_notMem_image, ← Finset.mem_compl, hs, Finset.mem_singleton] at ht
    exact ht

private theorem existsUnique_of_sum_nat_eq_one {n : ℕ} {S : Finset (Fin n)} {g : Fin n → ℕ}
    (hsum : ∑ v ∈ S, g v = 1) :
    ∃! v : Fin n, v ∈ S ∧ g v = 1 := by
  have hne : ∃ v₀ ∈ S, g v₀ ≠ 0 := by
    by_contra h
    have h0 : ∑ v ∈ S, g v = 0 := Finset.sum_eq_zero fun v hv ↦ by
      by_contra hgv
      exact h ⟨v, hv, hgv⟩
    omega
  obtain ⟨v₀, hv₀S, hv₀ne⟩ := hne
  have hv₀le : g v₀ ≤ 1 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv₀S
  have hv₀ : g v₀ = 1 := by omega
  refine ⟨v₀, ⟨hv₀S, hv₀⟩, fun v ⟨hvS, hgv⟩ ↦ ?_⟩
  by_contra hvv₀
  have herase : g v₀ + ∑ x ∈ S.erase v₀, g x = 1 := by
    rwa [Finset.add_sum_erase S g hv₀S]
  have hv_mem : v ∈ S.erase v₀ := Finset.mem_erase.mpr ⟨hvv₀, hvS⟩
  have hle : g v ≤ ∑ x ∈ S.erase v₀, g x :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv_mem
  omega

/-- Every preference list in `nearlyLuckyPrefs n` has a unique spot preferred by `2` cars. -/
theorem existsUnique_card_fiber_eq_two_of_mem_nearlyLuckyPrefs {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) :
    ∃! v : Fin n, (Finset.univ.filter fun i : Fin n ↦ α i = v).card = 2 := by
  have hn2 := two_le_of_mem_nearlyLuckyPrefs hα
  have himg := card_image_of_mem_nearlyLuckyPrefs hα
  let S := Finset.univ.image α
  have hScard : S.card = n - 1 := himg
  let fib : Fin n → Finset (Fin n) := fun v ↦ Finset.univ.filter fun i : Fin n ↦ α i = v
  have hpos : ∀ v ∈ S, 1 ≤ (fib v).card := fun v hv ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hfib_sum : ∑ v ∈ S, (fib v).card = n := by
    simpa [fib, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (f := α) (s := (Finset.univ : Finset (Fin n)))
        (t := S) fun a _ ↦ Finset.mem_image_of_mem α (Finset.mem_univ a)).symm
  have hsplit : ∑ v ∈ S, ((fib v).card - 1) + S.card = n := by
    have hcongr : ∑ v ∈ S, ((fib v).card - 1 + 1) = ∑ v ∈ S, (fib v).card :=
      Finset.sum_congr rfl fun v hv ↦ Nat.sub_add_cancel (hpos v hv)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hcongr
    omega
  have hdiff : ∑ v ∈ S, ((fib v).card - 1) = 1 := by omega
  obtain ⟨v₀, ⟨hv₀S, hv₀diff⟩, hv₀uniq⟩ := existsUnique_of_sum_nat_eq_one hdiff
  have hv₀2 : (fib v₀).card = 2 := by have := hpos v₀ hv₀S; omega
  refine ⟨v₀, hv₀2, fun v hv2 ↦ ?_⟩
  have hfv2 : (fib v).card = 2 := hv2
  have hvS : v ∈ S := by
    have hne0 : (fib v).card ≠ 0 := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  exact hv₀uniq v ⟨hvS, by omega⟩

/-- For `α ∈ nearlyLuckyPrefs n`, every preferred spot fiber other than the unique repeated spot
has size `0` or `1`. -/
theorem card_fiber_le_one_of_ne_of_mem_nearlyLuckyPrefs {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) {v₀ v : Fin n}
    (hv₀ : (Finset.univ.filter fun i : Fin n ↦ α i = v₀).card = 2) (hne : v ≠ v₀) :
    (Finset.univ.filter fun i : Fin n ↦ α i = v).card ≤ 1 := by
  let S := Finset.univ.image α
  let fib : Fin n → Finset (Fin n) := fun w ↦ Finset.univ.filter fun i : Fin n ↦ α i = w
  have hn2 := two_le_of_mem_nearlyLuckyPrefs hα
  have himg := card_image_of_mem_nearlyLuckyPrefs hα
  have hScard : S.card = n - 1 := himg
  have hfv₀ : (fib v₀).card = 2 := hv₀
  have hpos : ∀ w ∈ S, 1 ≤ (fib w).card := fun w hw ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hfib_sum : ∑ w ∈ S, (fib w).card = n := by
    simpa [fib, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (f := α) (s := (Finset.univ : Finset (Fin n)))
        (t := S) fun a _ ↦ Finset.mem_image_of_mem α (Finset.mem_univ a)).symm
  have hsplit : ∑ w ∈ S, ((fib w).card - 1) + S.card = n := by
    have hcongr : ∑ w ∈ S, ((fib w).card - 1 + 1) = ∑ w ∈ S, (fib w).card :=
      Finset.sum_congr rfl fun w hw ↦ Nat.sub_add_cancel (hpos w hw)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hcongr
    omega
  have hdiff : ∑ w ∈ S, ((fib w).card - 1) = 1 := by omega
  by_cases hvS : v ∈ S
  · have hv₀S : v₀ ∈ S := by
      have hne0 : (fib v₀).card ≠ 0 := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    have herase : ((fib v₀).card - 1) + ∑ w ∈ S.erase v₀, ((fib w).card - 1) = 1 := by
      rwa [Finset.add_sum_erase S (fun w ↦ (fib w).card - 1) hv₀S]
    have hle : (fib v).card - 1 ≤ ∑ w ∈ S.erase v₀, ((fib w).card - 1) :=
      Finset.single_le_sum (f := fun w ↦ (fib w).card - 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne, hvS⟩)
    change (fib v).card ≤ 1
    omega
  · have h0 : fib v = ∅ := by
      ext i
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hi
      exact hvS (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    change (fib v).card ≤ 1
    rw [h0]
    simp

private theorem isCompetingCar_iff_eq_of_fiber_eq_two {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) {v₀ : Fin n}
    (hv₀ : (Finset.univ.filter fun i : Fin n ↦ α i = v₀).card = 2) (i : Fin n) :
    IsCompetingCar α i ↔ α i = v₀ := by
  constructor
  · rintro ⟨j, hji, hj⟩
    by_contra hne
    have hle := card_fiber_le_one_of_ne_of_mem_nearlyLuckyPrefs hα hv₀ hne
    have hi : i ∈ Finset.univ.filter fun k : Fin n ↦ α k = α i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hj' : j ∈ Finset.univ.filter fun k : Fin n ↦ α k = α i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter fun k : Fin n ↦ α k = α i := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hi
      · rw [Finset.mem_singleton.mp hk']; exact hj'
    have h2 : 2 ≤ (Finset.univ.filter fun k : Fin n ↦ α k = α i).card := by
      simpa [Finset.card_pair hji.symm] using Finset.card_le_card hsub
    omega
  · intro hi
    let fib := Finset.univ.filter fun k : Fin n ↦ α k = v₀
    have himem : i ∈ fib := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have herase : (fib.erase i).card = 1 := by rw [Finset.card_erase_of_mem himem, hv₀]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (fib.erase i).card)
    obtain ⟨hji, hjmem⟩ := Finset.mem_erase.mp hj
    exact (isCompetingCar_iff α i).mpr ⟨j, hji, (Finset.mem_filter.mp hjmem).2.trans hi.symm⟩

/-- Every preference list in `nearlyLuckyPrefs n` has exactly `2` competing cars. -/
theorem card_competingCars_of_mem_nearlyLuckyPrefs {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) :
    (Finset.univ.filter (IsCompetingCar α)).card = 2 := by
  obtain ⟨v₀, hv₀, _⟩ := existsUnique_card_fiber_eq_two_of_mem_nearlyLuckyPrefs hα
  have hfilt :
      Finset.univ.filter (IsCompetingCar α) = Finset.univ.filter fun i : Fin n ↦ α i = v₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isCompetingCar_iff_eq_of_fiber_eq_two hα hv₀ i
  rw [hfilt, hv₀]

/-- For `α ∈ nearlyLuckyPrefs n`, if car `i` is a competing car and `α j ≠ α i`, then car `j`
is not a competing car. -/
theorem not_isCompetingCar_of_ne_of_mem_nearlyLuckyPrefs {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) {i j : Fin n} (hi : IsCompetingCar α i) (hne : α j ≠ α i) :
    ¬ IsCompetingCar α j := by
  obtain ⟨v₀, hv₀, _⟩ := existsUnique_card_fiber_eq_two_of_mem_nearlyLuckyPrefs hα
  have hiv := (isCompetingCar_iff_eq_of_fiber_eq_two hα hv₀ i).mp hi
  intro hj
  have hjv := (isCompetingCar_iff_eq_of_fiber_eq_two hα hv₀ j).mp hj
  exact hne (hjv.trans hiv.symm)

/-- For `α ∈ nearlyLuckyPrefs n`, if distinct cars `i₀ ≠ i₁` share the same preference
`α i₀ = α i₁`, then no other car prefers `α i₀` and `α` is injective outside `{i₀, i₁}`. -/
theorem injective_on_ne_of_competing_pair {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ nearlyLuckyPrefs n) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (heq : α i₀ = α i₁) :
    (∀ k : Fin n, k ≠ i₀ → k ≠ i₁ → α k ≠ α i₀) ∧
      (∀ k₁ k₂ : Fin n, k₁ ≠ i₀ → k₁ ≠ i₁ → k₂ ≠ i₀ → k₂ ≠ i₁ → α k₁ = α k₂ → k₁ = k₂) := by
  obtain ⟨v₀, hv₀, _⟩ := existsUnique_card_fiber_eq_two_of_mem_nearlyLuckyPrefs hα
  have hi₀ : IsCompetingCar α i₀ := (isCompetingCar_iff α i₀).mpr ⟨i₁, hne.symm, heq.symm⟩
  have hiv₀ : α i₀ = v₀ := (isCompetingCar_iff_eq_of_fiber_eq_two hα hv₀ i₀).mp hi₀
  have hsub : {i₀, i₁} = Finset.univ.filter fun k : Fin n ↦ α k = v₀ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv₀⟩
      · rw [Finset.mem_singleton.mp hk']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hiv₀⟩
    · rw [Finset.card_pair hne, hv₀]
  refine ⟨fun k hk0 hk1 hkeq ↦ ?_, fun k₁ k₂ hk10 hk11 hk20 hk21 hkeq ↦ ?_⟩
  · have hkmem : k ∈ Finset.univ.filter fun t : Fin n ↦ α t = v₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkeq.trans hiv₀⟩
    rw [← hsub, Finset.mem_insert, Finset.mem_singleton] at hkmem
    rcases hkmem with rfl | rfl <;> contradiction
  · by_contra hk12
    have hk1_comp : IsCompetingCar α k₁ :=
      (isCompetingCar_iff α k₁).mpr ⟨k₂, Ne.symm hk12, hkeq.symm⟩
    have hk1v : α k₁ = v₀ := (isCompetingCar_iff_eq_of_fiber_eq_two hα hv₀ k₁).mp hk1_comp
    have hk1mem : k₁ ∈ Finset.univ.filter fun t : Fin n ↦ α t = v₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hk1v⟩
    rw [← hsub, Finset.mem_insert, Finset.mem_singleton] at hk1mem
    rcases hk1mem with rfl | rfl <;> contradiction

end StructureNearlyLucky

/-! ### Decomposition `\mathcal{L}_n = N_n \sqcup M_n` -/

section PartitionCompeting

/-- The finset `N_n` of preference lists in `nearlyLuckyPrefs n` for which car `0` is not a
competing car. -/
def nonFirstCompetingPrefs (n : ℕ) : Finset (Fin n → Fin n) :=
  (nearlyLuckyPrefs n).filter fun α ↦ ∀ h : 0 < n, ¬ IsCompetingCar α ⟨0, h⟩

/-- The finset `M_n` of preference lists in `nearlyLuckyPrefs n` for which car `0` is a
competing car. -/
def firstCompetingPrefs (n : ℕ) : Finset (Fin n → Fin n) :=
  (nearlyLuckyPrefs n).filter fun α ↦ ∃ h : 0 < n, IsCompetingCar α ⟨0, h⟩

/-- Definitional unfolding of `nonFirstCompetingPrefs`. -/
theorem nonFirstCompetingPrefs_def (n : ℕ) :
    nonFirstCompetingPrefs n =
      (nearlyLuckyPrefs n).filter fun α ↦ ∀ h : 0 < n, ¬ IsCompetingCar α ⟨0, h⟩ := by
  rfl

/-- Definitional unfolding of `firstCompetingPrefs`. -/
theorem firstCompetingPrefs_def (n : ℕ) :
    firstCompetingPrefs n =
      (nearlyLuckyPrefs n).filter fun α ↦ ∃ h : 0 < n, IsCompetingCar α ⟨0, h⟩ := by
  rfl

/-- Membership characterization for `nonFirstCompetingPrefs`. -/
theorem mem_nonFirstCompetingPrefs {n : ℕ} {α : Fin n → Fin n} :
    α ∈ nonFirstCompetingPrefs n ↔
      α ∈ nearlyLuckyPrefs n ∧ ∀ h : 0 < n, ¬ IsCompetingCar α ⟨0, h⟩ := by
  rw [nonFirstCompetingPrefs_def, Finset.mem_filter]

/-- Membership characterization for `firstCompetingPrefs`. -/
theorem mem_firstCompetingPrefs {n : ℕ} {α : Fin n → Fin n} :
    α ∈ firstCompetingPrefs n ↔
      α ∈ nearlyLuckyPrefs n ∧ ∃ h : 0 < n, IsCompetingCar α ⟨0, h⟩ := by
  rw [firstCompetingPrefs_def, Finset.mem_filter]

/-- For `1 ≤ n`, membership in `nonFirstCompetingPrefs n` simplifies to not competing at car `0`.
-/
theorem mem_nonFirstCompetingPrefs_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) {α : Fin n → Fin n} :
    α ∈ nonFirstCompetingPrefs n ↔ α ∈ nearlyLuckyPrefs n ∧ ¬ IsCompetingCar α ⟨0, hn⟩ := by
  rw [mem_nonFirstCompetingPrefs]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hn⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- For `1 ≤ n`, membership in `firstCompetingPrefs n` simplifies to competing at car `0`. -/
theorem mem_firstCompetingPrefs_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) {α : Fin n → Fin n} :
    α ∈ firstCompetingPrefs n ↔ α ∈ nearlyLuckyPrefs n ∧ IsCompetingCar α ⟨0, hn⟩ := by
  rw [mem_firstCompetingPrefs]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hn, h2⟩⟩

/-- For successor length `m + 1`, membership in `nonFirstCompetingPrefs (m + 1)`. -/
theorem mem_nonFirstCompetingPrefs_succ {m : ℕ} {α : Fin (m + 1) → Fin (m + 1)} :
    α ∈ nonFirstCompetingPrefs (m + 1) ↔ α ∈ nearlyLuckyPrefs (m + 1) ∧ ¬ IsCompetingCar α 0 :=
  mem_nonFirstCompetingPrefs_iff_of_one_le (Nat.succ_pos m)

/-- For successor length `m + 1`, membership in `firstCompetingPrefs (m + 1)`. -/
theorem mem_firstCompetingPrefs_succ {m : ℕ} {α : Fin (m + 1) → Fin (m + 1)} :
    α ∈ firstCompetingPrefs (m + 1) ↔ α ∈ nearlyLuckyPrefs (m + 1) ∧ IsCompetingCar α 0 :=
  mem_firstCompetingPrefs_iff_of_one_le (Nat.succ_pos m)

/-- `nonFirstCompetingPrefs 0 = ∅`. -/
@[simp]
theorem nonFirstCompetingPrefs_zero : nonFirstCompetingPrefs 0 = ∅ := by
  rw [nonFirstCompetingPrefs_def, nearlyLuckyPrefs_zero, Finset.filter_empty]

/-- `nonFirstCompetingPrefs 1 = ∅`. -/
@[simp]
theorem nonFirstCompetingPrefs_one : nonFirstCompetingPrefs 1 = ∅ := by
  rw [nonFirstCompetingPrefs_def, nearlyLuckyPrefs_one, Finset.filter_empty]

/-- `firstCompetingPrefs 0 = ∅`. -/
@[simp]
theorem firstCompetingPrefs_zero : firstCompetingPrefs 0 = ∅ := by
  rw [firstCompetingPrefs_def, nearlyLuckyPrefs_zero, Finset.filter_empty]

/-- `firstCompetingPrefs 1 = ∅`. -/
@[simp]
theorem firstCompetingPrefs_one : firstCompetingPrefs 1 = ∅ := by
  rw [firstCompetingPrefs_def, nearlyLuckyPrefs_one, Finset.filter_empty]

/-- `nonFirstCompetingPrefs n` and `firstCompetingPrefs n` are disjoint. -/
theorem disjoint_nonFirst_firstCompetingPrefs (n : ℕ) :
    Disjoint (nonFirstCompetingPrefs n) (firstCompetingPrefs n) := by
  rw [Finset.disjoint_left]
  intro α hN hM
  obtain ⟨_, hno⟩ := mem_nonFirstCompetingPrefs.mp hN
  obtain ⟨_, h0, hyes⟩ := mem_firstCompetingPrefs.mp hM
  exact hno h0 hyes

/-- The union of `nonFirstCompetingPrefs n` and `firstCompetingPrefs n` is `nearlyLuckyPrefs n`.
-/
theorem union_nonFirst_firstCompetingPrefs (n : ℕ) :
    nonFirstCompetingPrefs n ∪ firstCompetingPrefs n = nearlyLuckyPrefs n := by
  ext α
  rw [Finset.mem_union, mem_nonFirstCompetingPrefs, mem_firstCompetingPrefs]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hcomp : ∃ h0 : 0 < n, IsCompetingCar α ⟨0, h0⟩
    · exact Or.inr ⟨h, hcomp⟩
    · exact Or.inl ⟨h, fun h0 hbad ↦ hcomp ⟨h0, hbad⟩⟩

/-- Partition identity: `nearlyLuckyCount n = (nonFirstCompetingPrefs n).card +
(firstCompetingPrefs n).card`. -/
theorem nearlyLuckyCount_eq_add_competing (n : ℕ) :
    nearlyLuckyCount n = (nonFirstCompetingPrefs n).card + (firstCompetingPrefs n).card := by
  rw [nearlyLuckyCount_def, ← union_nonFirst_firstCompetingPrefs n,
    Finset.card_union_of_disjoint (disjoint_nonFirst_firstCompetingPrefs n)]

end PartitionCompeting

/-! ### Enumeration of `N_n` -/

section EnumerateNonFirst

/-- Numeric value of `(finSuccAboveEquiv a).symm ⟨y, hy⟩` as `(y : ℕ) - if a < y then 1 else 0`.
-/
theorem val_finSuccAboveEquiv_symm {m : ℕ} (a : Fin (m + 1)) {y : Fin (m + 1)}
    (hy : y ≠ a) :
    (((finSuccAboveEquiv a).symm ⟨y, hy⟩ : Fin m) : ℕ) = (y : ℕ) - if a < y then 1 else 0 := by
  set j : Fin m := (finSuccAboveEquiv a).symm ⟨y, hy⟩
  have hj : a.succAbove j = y := by
    have h := congrArg Subtype.val ((finSuccAboveEquiv a).apply_symm_apply ⟨y, hy⟩)
    rwa [finSuccAboveEquiv_apply] at h
  by_cases hlt : j.castSucc < a
  · have hy_eq : y = j.castSucc := by rw [← hj, Fin.succAbove_of_castSucc_lt a j hlt]
    have hnot : ¬ a < y := not_lt_of_gt (hy_eq ▸ hlt)
    have hite : (if a < y then 1 else 0) = 0 := ite_eq_right fun h ↦ absurd h hnot
    rw [hite, Nat.sub_zero, hy_eq, Fin.val_castSucc]
  · have hle : a ≤ j.castSucc := not_lt.mp hlt
    have hy_eq : y = j.succ := by rw [← hj, Fin.succAbove_of_le_castSucc a j hle]
    have halt : a < y := by
      rw [hy_eq]
      exact lt_of_le_of_lt hle Fin.castSucc_lt_succ
    have hite : (if a < y then 1 else 0) = 1 := by simp [halt]
    rw [hite, hy_eq, Fin.val_succ, Nat.add_sub_cancel]

/-- Cancellation lemma for `(finSuccAboveEquiv b).symm` applied to `a.succAbove i` when `b = a`.
-/
theorem finSuccAboveEquiv_symm_eq_of_eq {n : ℕ} {a b : Fin (n + 1)} (hab : b = a)
    {y : Fin (n + 1)} (hy : y ≠ b) (i : Fin n) (hyi : y = a.succAbove i) :
    (finSuccAboveEquiv b).symm ⟨y, hy⟩ = i := by
  subst hab
  apply (finSuccAboveEquiv b).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext hyi

private def nonFirstCompetingTo (m : ℕ)
    (p : Fin (m + 1) × { β : Fin m → Fin m // β ∈ nearlyLuckyPrefs m }) :
    { α : Fin (m + 1) → Fin (m + 1) // α ∈ nonFirstCompetingPrefs (m + 1) } :=
  ⟨Fin.cases p.1 (p.1.succAbove ∘ p.2.1), mem_nonFirstCompetingPrefs_succ.mpr
    ⟨by
      rw [mem_nearlyLuckyPrefs, luckyCount_cases_succAbove]
      have hβ' := mem_nearlyLuckyPrefs.mp p.2.2
      push_cast
      omega,
    by
      rintro ⟨j, hj0, hjeq⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
      exact Fin.succAbove_ne p.1 (p.2.1 k) hjeq⟩⟩

private theorem nonFirstCompeting_ne_zero {m : ℕ}
    (p : { α : Fin (m + 1) → Fin (m + 1) // α ∈ nonFirstCompetingPrefs (m + 1) })
    (i : Fin m) : p.1 i.succ ≠ p.1 0 := by
  have hα := mem_nonFirstCompetingPrefs_succ.mp p.2
  intro heq
  exact hα.2 ⟨i.succ, Fin.succ_ne_zero i, heq⟩

private def nonFirstCompetingInv (m : ℕ)
    (p : { α : Fin (m + 1) → Fin (m + 1) // α ∈ nonFirstCompetingPrefs (m + 1) }) :
    Fin (m + 1) × { β : Fin m → Fin m // β ∈ nearlyLuckyPrefs m } :=
  let β : Fin m → Fin m :=
    fun i ↦ (finSuccAboveEquiv (p.1 0)).symm ⟨p.1 i.succ, nonFirstCompeting_ne_zero p i⟩
  have hrec : Fin.cases (p.1 0) ((p.1 0).succAbove ∘ β) = p.1 := by
    funext x
    refine Fin.cases rfl (fun i ↦ ?_) x
    have h := congrArg Subtype.val
      ((finSuccAboveEquiv (p.1 0)).apply_symm_apply ⟨p.1 i.succ, nonFirstCompeting_ne_zero p i⟩)
    rw [finSuccAboveEquiv_apply] at h
    exact h
  have hβ : β ∈ nearlyLuckyPrefs m := by
    have hα := mem_nonFirstCompetingPrefs_succ.mp p.2
    rw [mem_nearlyLuckyPrefs]
    have hluc := luckyCount_cases_succAbove (p.1 0) β
    rw [hrec] at hluc
    have hα_luc := mem_nearlyLuckyPrefs.mp hα.1
    push_cast at hα_luc ⊢
    omega
  (p.1 0, ⟨β, hβ⟩)

private theorem nonFirstCompeting_left_inv (m : ℕ)
    (p : Fin (m + 1) × { β : Fin m → Fin m // β ∈ nearlyLuckyPrefs m }) :
    nonFirstCompetingInv m (nonFirstCompetingTo m p) = p := by
  rcases p with ⟨a, ⟨β, hβ⟩⟩
  refine Prod.ext rfl (Subtype.ext (funext fun i ↦ ?_))
  dsimp only [nonFirstCompetingInv, nonFirstCompetingTo]
  exact finSuccAboveEquiv_symm_eq_of_eq rfl _ (β i) rfl

private theorem nonFirstCompeting_right_inv (m : ℕ)
    (p : { α : Fin (m + 1) → Fin (m + 1) // α ∈ nonFirstCompetingPrefs (m + 1) }) :
    nonFirstCompetingTo m (nonFirstCompetingInv m p) = p := by
  rcases p with ⟨α, hα⟩
  apply Subtype.ext
  funext x
  refine Fin.cases rfl (fun i ↦ ?_) x
  have h := congrArg Subtype.val
    ((finSuccAboveEquiv (α 0)).apply_symm_apply ⟨α i.succ, nonFirstCompeting_ne_zero ⟨α, hα⟩ i⟩)
  rw [finSuccAboveEquiv_apply] at h
  exact h

/-- Bijection between `Fin (m + 1) × nearlyLuckyPrefs m` and `nonFirstCompetingPrefs (m + 1)`,
inserting car `0`'s preference `a` and shifting all remaining preferences by `a.succAbove`. -/
def nonFirstCompetingEquiv (m : ℕ) :
    Fin (m + 1) × { β : Fin m → Fin m // β ∈ nearlyLuckyPrefs m } ≃
      { α : Fin (m + 1) → Fin (m + 1) // α ∈ nonFirstCompetingPrefs (m + 1) } where
  toFun := nonFirstCompetingTo m
  invFun := nonFirstCompetingInv m
  left_inv := nonFirstCompeting_left_inv m
  right_inv := nonFirstCompeting_right_inv m

/-- The inverse of `nonFirstCompetingEquiv m` shifts the preference of car `i.succ` via the
indicator subtraction `(α i.succ : ℕ) - if α 0 < α i.succ then 1 else 0`. -/
theorem val_nonFirstCompetingEquiv_symm_snd (m : ℕ)
    (α : { α : Fin (m + 1) → Fin (m + 1) // α ∈ nonFirstCompetingPrefs (m + 1) }) (i : Fin m) :
    (((nonFirstCompetingEquiv m).symm α).2.1 i : ℕ) =
      (α.1 i.succ : ℕ) - if α.1 0 < α.1 i.succ then 1 else 0 := by
  change (((finSuccAboveEquiv (α.1 0)).symm ⟨α.1 i.succ, _⟩ : Fin m) : ℕ) = _
  exact val_finSuccAboveEquiv_symm (α.1 0) _

/-- When car `0` is not a competing car, `(nonFirstCompetingEquiv m).symm` preserves car `0`'s
preference in its first component. -/
theorem nonFirstCompetingEquiv_symm_fst (m : ℕ)
    (α : { α : Fin (m + 1) → Fin (m + 1) // α ∈ nonFirstCompetingPrefs (m + 1) }) :
    ((nonFirstCompetingEquiv m).symm α).1 = α.1 0 := by
  rfl

/-- When `α 0 ≠ Fin.last m`, the shifted preference in `nonFirstCompetingEquiv` equals
`Fin.predAbove`. -/
theorem nonFirstCompetingEquiv_symm_snd_eq_predAbove (m : ℕ)
    (α : { α : Fin (m + 1) → Fin (m + 1) // α ∈ nonFirstCompetingPrefs (m + 1) })
    (hlast : α.1 0 ≠ Fin.last m) (i : Fin m) :
    ((nonFirstCompetingEquiv m).symm α).2.1 i =
      ((α.1 0).castLT (Fin.val_lt_last hlast)).predAbove (α.1 i.succ) := by
  change (finSuccAboveEquiv (α.1 0)).symm ⟨α.1 i.succ, _⟩ = _
  exact finSuccAboveEquiv_symm_apply_ne_last hlast _

/-- Enumeration of `N_n`: `(nonFirstCompetingPrefs n).card = n * nearlyLuckyCount (n - 1)`. -/
theorem card_nonFirstCompetingPrefs (n : ℕ) :
    (nonFirstCompetingPrefs n).card = n * nearlyLuckyCount (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, nearlyLuckyCount_def]
    have hc := Fintype.card_congr (nonFirstCompetingEquiv m)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hc
    exact hc.symm

end EnumerateNonFirst

end Papers.arxiv_2306_13065
