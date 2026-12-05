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

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.Combinatorics.ParkingFunction.SequentialOutcome
public import PaperLib.Combinatorics.ParkingFunction.UnitInterval
public import PaperLib.Combinatorics.ParkingFunction.LuckyCar
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Sequential Parking of Preference Lists, Lucky Cars, and the Gessel–Seo Polynomial

This module formalizes the sequential greedy parking process on arbitrary preference lists
`α : Fin n → Fin n` (`[n]^n`, zero-indexed), the lucky car statistic `luckyCount`, the set
`nearlyLuckyPrefs n` (`\mathcal{L}_n`) of preference lists with `n - 1` lucky cars,
order-embedding `Fin.succAbove` lifting lemmas for removing car 1 or car 2, the Figure 2 examples,
and the Gessel–Seo lucky generating function for parking functions.

The core sequential parking simulation and lucky-car generating function are delegated to
`PaperLib.Combinatorics.ParkingFunction.{SequentialOutcome,LuckyCar}` via transparent aliases
`occupiedPrefix`, `parkPrefCar?`, `IsLuckyPrefCar`, `luckyCars`, and `luckyCount`.

## Main declarations

* `occupiedPrefix`, `parkPrefCar?`, `occupiedPrefix_zero`, `occupiedPrefix_succ`,
  `occupiedPrefix_succ_eq_some`, `occupiedPrefix_succ_eq_none`, `parkPrefCar?_def`,
  `parkPrefCar?_eq_some_iff`, `parkPrefCar?_eq_none_iff`, `parkPrefCar?_isSome_iff`,
  `occupiedPrefix_mono`, `card_occupiedPrefix_le`, `mem_occupiedPrefix_iff`, `parkPrefCar?_injOn`,
  `card_occupiedPrefix_eq`:
  sequential greedy parking simulation on arbitrary preference lists `Fin n → Fin n`.
* `occupiedPrefix_eq_of_parkPrefix_eq_some`, `forall_parkPrefCar?_isSome_iff_isParkingFunction`,
  `occupiedPrefix_full_eq_univ_iff_isParkingFunction`, `parkPrefCar?_eq_some_parkingOutcome`:
  exact bridges to `PaperLib.Combinatorics.ParkingFunction`.
* `IsLuckyPrefCar`, `isLuckyPrefCar_def`, `isLuckyPrefCar_iff_notMem`,
  `isLuckyPrefCar_iff_isLuckyCar`, `luckyCars`, `luckyCars_def`, `mem_luckyCars`, `luckyCount`,
  `luckyCount_def`, `isLuckyPrefCar_zero`, `one_le_luckyCount`,
  `occupiedPrefix_eq_image_of_forall_lt_lucky`, `injOn_luckyCars`, `luckyCount_le_card_image`,
  `luckyCount_eq_iff_injective`, `luckyCount_perm`:
  lucky cars on general preference lists and permutation characterization.
* `nearlyLuckyPrefs`, `nearlyLuckyCount`, `nearlyLuckyPrefs_def`, `nearlyLuckyCount_def`,
  `mem_nearlyLuckyPrefs`, `mem_nearlyLuckyPrefs_iff_of_one_le`,
  `mem_nearlyLuckyPrefs_iff_existsUnique_not_lucky`, `nearlyLuckyPrefs_zero`,
  `nearlyLuckyPrefs_one`, `nearlyLuckyCount_zero`, `nearlyLuckyCount_one`:
  the set `\mathcal{L}_n` and count `L_n` of preference lists with `n - 1` lucky cars.
* `parkSpot?_insert_succAbove`, `occupiedPrefix_cases_succAbove`,
  `parkPrefCar?_cases_succAbove_succ`, `isLuckyPrefCar_cases_succAbove_succ`,
  `luckyCount_cases_succAbove`, `occupiedPrefix_insertNth_one_succAbove`,
  `parkPrefCar?_insertNth_one_succAbove_succ_succ`,
  `isLuckyPrefCar_insertNth_one_succAbove_zero`, `isLuckyPrefCar_insertNth_one_succAbove_one`,
  `isLuckyPrefCar_insertNth_one_succAbove_succ_succ`, `luckyCount_insertNth_one_succAbove`:
  `Fin.succAbove` simulation lifting lemmas for deleting car 1 or car 2.
* `fig2Left`, `isParkingFunction_fig2Left`, `luckyCount_fig2Left`, `fig2Right`,
  `not_isParkingFunction_fig2Right`, `luckyCount_fig2Right`, `fig2Right_mem_nearlyLuckyPrefs`,
  `not_nearlyLuckyPrefs_subset_parkingFunctions`:
  Figure 2 examples `(3, 1, 1, 2)` and `(2, 1, 4, 4)`.
* `gesselSeo_printed_upper_limit_false`, `gesselSeo_printed_upper_limit_false_two`,
  `gesselSeo_lucky_generating_function`, `sum_pow_luckyCount`:
  counterexample to the printed upper product limit `n` in Equation (4), and recalls of the
  repaired Gessel–Seo generating function and `q`-evaluation from
  `PaperLib.Combinatorics.ParkingFunction.LuckyCar`.

## Source correspondence

* `arxivVersion.tex` (`arXiv:2306.13065v1`, Section 2, lines
  204–293):
  - Lines 205–213: preference lists `[n]^n`, parking rule with exiting cars, `\PF_n`.
  - Lines 212, 222–270, 279: Figure 2 examples `fig2Left`, `fig2Right`.
  - Lines 272–281: lucky cars, `\Lucky(\alpha)`, `\Lucky(\alpha) \geq 1`, `\Lucky(\alpha) = n`
    for permutations.
  - Lines 283–288: Gessel–Seo generating function (repaired upper index
    `n - 1` in `gesselSeo_lucky_generating_function` and `sum_pow_luckyCount`).
  - Lines 289–293: `\mathcal{L}_n` (`nearlyLuckyPrefs n`), `L_n` (`nearlyLuckyCount n`), and
    `\mathcal{L}_n \not\subseteq \PF_n` (`not_nearlyLuckyPrefs_subset_parkingFunctions`).

## Formalization notes

* Equation (4) (`\label{gessel seo poly}`, `arXiv:2306.13065v1`, lines 284–288) prints the upper
  product limit as `\prod_{i=1}^n (i + (n - i + 1) q)` rather than `\prod_{i=1}^{n-1} (i + (n - i
  + 1) q)` (Gessel–Seo 2006, Theorem 10.1). Evaluating at `q = 1` gives `(n + 1)^n` instead of
  `|\mathrm{PF}_n| = (n + 1)^{n-1}` for every `n \ge 1` (`gesselSeo_printed_upper_limit_false`,
  and concretely at `n = 2` in `gesselSeo_printed_upper_limit_false_two`); the repaired identity
  with upper limit `n - 1` is proved in `gesselSeo_lucky_generating_function` and
  `sum_pow_luckyCount`.
-/

public section

namespace Papers.arxiv_2306_13065

/-! ### Sequential greedy parking on arbitrary preference lists -/

section SequentialPreferenceParking

/-- Occupied parking spots after `k` cars attempt to park under preference list
`α : Fin n → Fin n`. If a car cannot find an unoccupied spot `≥ α i`, it exits without occupying
any spot while subsequent cars continue parking. -/
abbrev occupiedPrefix {n : ℕ} (α : Fin n → Fin n) (k : ℕ) : Finset (Fin n) :=
  Combinatorics.classicalOccupiedPrefix α k

/-- The parking spot assigned to car `i` under preference list `α`, or `none` if every spot
`≥ α i` is already occupied when car `i` arrives. -/
abbrev parkPrefCar? {n : ℕ} (α : Fin n → Fin n) (i : Fin n) : Option (Fin n) :=
  Combinatorics.classicalOutcome α i

/-- No spots are occupied before the first car arrives. -/
@[simp, grind =]
theorem occupiedPrefix_zero {n : ℕ} (α : Fin n → Fin n) :
    occupiedPrefix α 0 = ∅ :=
  rfl

/-- One-step recursion for `occupiedPrefix`. -/
theorem occupiedPrefix_succ {n : ℕ} (α : Fin n → Fin n) {k : ℕ} (hk : k + 1 ≤ n) :
    occupiedPrefix α (k + 1) =
      match parkPrefCar? α ⟨k, hk⟩ with
      | some s => insert s (occupiedPrefix α k)
      | none => occupiedPrefix α k := by
  have h :
      occupiedPrefix α (k + 1) =
        occupiedPrefix α k ∪ (parkPrefCar? α ⟨k, hk⟩).elim ∅ singleton :=
    dite_eq_left_of_eq_true (eq_true hk)
  rw [h]
  cases parkPrefCar? α ⟨k, hk⟩ <;> simp

/-- Definitional unfolding of `parkPrefCar?`. -/
theorem parkPrefCar?_def {n : ℕ} (α : Fin n → Fin n) (i : Fin n) :
    parkPrefCar? α i = Combinatorics.firstAvailableSpot (occupiedPrefix α i.1) (α i) :=
  Combinatorics.classicalOutcome_def α i

/-- One-step update of `occupiedPrefix` when car `k` parks at `s`. -/
theorem occupiedPrefix_succ_eq_some {n : ℕ} {α : Fin n → Fin n} {k : ℕ} {hk : k + 1 ≤ n}
    {s : Fin n} (hs : parkPrefCar? α ⟨k, hk⟩ = some s) :
    occupiedPrefix α (k + 1) = insert s (occupiedPrefix α k) := by
  rw [occupiedPrefix_succ α hk, hs]

/-- One-step update of `occupiedPrefix` when car `k` is unable to park. -/
theorem occupiedPrefix_succ_eq_none {n : ℕ} {α : Fin n → Fin n} {k : ℕ} {hk : k + 1 ≤ n}
    (hn : parkPrefCar? α ⟨k, hk⟩ = none) :
    occupiedPrefix α (k + 1) = occupiedPrefix α k := by
  rw [occupiedPrefix_succ α hk, hn]

/-- `parkPrefCar? α i = some s` if and only if `s` is unoccupied before car `i`, `α i ≤ s`, and
every spot strictly between `α i` and `s` (inclusive of `α i`) is occupied before car `i`. -/
theorem parkPrefCar?_eq_some_iff {n : ℕ} (α : Fin n → Fin n) (i s : Fin n) :
    parkPrefCar? α i = some s ↔
      α i ≤ s ∧ s ∉ occupiedPrefix α i.1 ∧
        ∀ t : Fin n, α i ≤ t → t < s → t ∈ occupiedPrefix α i.1 :=
  Combinatorics.classicalOutcome_eq_some_iff

/-- `parkPrefCar? α i = none` if and only if every spot `s ≥ α i` is already occupied before car
`i` arrives. -/
theorem parkPrefCar?_eq_none_iff {n : ℕ} (α : Fin n → Fin n) (i : Fin n) :
    parkPrefCar? α i = none ↔ ∀ s : Fin n, α i ≤ s → s ∈ occupiedPrefix α i.1 :=
  Combinatorics.classicalOutcome_eq_none_iff

/-- `parkPrefCar? α i` succeeds if and only if some unoccupied spot `s ≥ α i` remains before car
`i` arrives. -/
theorem parkPrefCar?_isSome_iff {n : ℕ} (α : Fin n → Fin n) (i : Fin n) :
    (parkPrefCar? α i).isSome ↔ ∃ s : Fin n, α i ≤ s ∧ s ∉ occupiedPrefix α i.1 :=
  Combinatorics.classicalOutcome_isSome_iff

/-- Occupied spot sets grow monotonically in the prefix length `k`. -/
theorem occupiedPrefix_mono {n : ℕ} (α : Fin n → Fin n) {j k : ℕ} (hjk : j ≤ k) :
    occupiedPrefix α j ⊆ occupiedPrefix α k := by
  induction hjk with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih =>
    by_cases hk : k < n
    · refine ih.trans ?_
      rw [occupiedPrefix_succ α hk]
      cases parkPrefCar? α ⟨k, hk⟩ <;> simp
    · refine ih.trans ?_
      change occupiedPrefix α k ⊆
        if ht : k < n then
          occupiedPrefix α k ∪ (parkPrefCar? α ⟨k, ht⟩).elim ∅ singleton
        else occupiedPrefix α k
      simp [hk]

/-- At most `k` spots are occupied after `k` cars attempt to park. -/
theorem card_occupiedPrefix_le {n : ℕ} (α : Fin n → Fin n) {k : ℕ} (hk : k ≤ n) :
    (occupiedPrefix α k).card ≤ k := by
  rcases Nat.lt_or_eq_of_le hk with hk_lt | rfl
  · exact Combinatorics.card_classicalOccupiedBefore_le α ⟨k, hk_lt⟩
  · cases k with
    | zero => simp
    | succ m =>
      rw [occupiedPrefix_succ α (Nat.lt_succ_self m)]
      have hm := Combinatorics.card_classicalOccupiedBefore_le α ⟨m, Nat.lt_succ_self m⟩
      cases parkPrefCar? α ⟨m, Nat.lt_succ_self m⟩ with
      | none => exact hm.trans (Nat.le_succ m)
      | some s => exact (Finset.card_insert_le s _).trans (Nat.succ_le_succ hm)

/-- A spot `s` belongs to `occupiedPrefix α k` if and only if some car `i < k` parked in `s`. -/
theorem mem_occupiedPrefix_iff {n : ℕ} (α : Fin n → Fin n) {k : ℕ} (hk : k ≤ n) (s : Fin n) :
    s ∈ occupiedPrefix α k ↔ ∃ i : Fin n, i.1 < k ∧ parkPrefCar? α i = some s := by
  cases k with
  | zero => simp
  | succ k =>
    have hk' : k < n := hk
    have hmem : s ∈ occupiedPrefix α k ↔ ∃ i : Fin n, i.1 < k ∧ parkPrefCar? α i = some s :=
      Combinatorics.mem_classicalOccupiedBefore (x := α) (i := ⟨k, hk'⟩) (p := s)
    rw [occupiedPrefix_succ α hk']
    cases hcar : parkPrefCar? α ⟨k, hk'⟩ with
    | none =>
      dsimp only
      rw [hmem]
      refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, h⟩, fun ⟨i, hi, h⟩ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ⟨i, hlt, h⟩
      · have hieq : i = ⟨k, hk'⟩ := Fin.ext heq
        rw [hieq, hcar] at h; cases h
    | some s₀ =>
      dsimp only
      rw [Finset.mem_insert, hmem]
      refine ⟨?_, fun ⟨i, hi, h⟩ ↦ ?_⟩
      · rintro (rfl | ⟨i, hi, h⟩)
        · exact ⟨⟨k, hk'⟩, Nat.lt_succ_self k, hcar⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inr ⟨i, hlt, h⟩
        · have hieq : i = ⟨k, hk'⟩ := Fin.ext heq
          rw [hieq, hcar, Option.some.injEq] at h
          exact Or.inl h.symm

/-- Distinct cars that successfully park cannot occupy the same spot. -/
theorem parkPrefCar?_injOn {n : ℕ} (α : Fin n → Fin n) {i j s : Fin n}
    (hi : parkPrefCar? α i = some s) (hj : parkPrefCar? α j = some s) :
    i = j :=
  Combinatorics.classicalOutcome_injective_of_eq_some hi hj

/-- The number of occupied spots after `k` cars equals the number of cars `< k` that parked. -/
theorem card_occupiedPrefix_eq {n : ℕ} (α : Fin n → Fin n) {k : ℕ} (hk : k ≤ n) :
    (occupiedPrefix α k).card =
      (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ (parkPrefCar? α i).isSome).card := by
  refine (Finset.card_bij
    (fun i hi ↦ (parkPrefCar? α i).get (Finset.mem_filter.mp hi).2.2)
    (fun i hi ↦ (mem_occupiedPrefix_iff α hk _).mpr
      ⟨i, (Finset.mem_filter.mp hi).2.1, (Option.some_get _).symm⟩)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    (fun s hs ↦ ?_)).symm
  · have h₁ : parkPrefCar? α i₁ = some ((parkPrefCar? α i₁).get (Finset.mem_filter.mp hi₁).2.2) :=
      (Option.some_get _).symm
    have h₂ : parkPrefCar? α i₂ = some ((parkPrefCar? α i₂).get (Finset.mem_filter.mp hi₂).2.2) :=
      (Option.some_get _).symm
    exact parkPrefCar?_injOn α h₁ (heq ▸ h₂)
  · obtain ⟨i, hi, his⟩ := (mem_occupiedPrefix_iff α hk s).mp hs
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, his ▸ rfl⟩, by simp [his]⟩

/-! ### Compatibility bridges to `PaperLib.Combinatorics.ParkingFunction` -/

private theorem firstAvailableSpot_eq_parkSpot? {n : ℕ} (occ : Finset (Fin n)) (pref : Fin n) :
    Combinatorics.firstAvailableSpot occ pref = Combinatorics.parkSpot? occ pref := by
  cases h : Combinatorics.parkSpot? occ pref with
  | none =>
    rw [Combinatorics.firstAvailableSpot_eq_none_iff]
    exact (Combinatorics.parkSpot?_eq_none_iff occ pref).mp h
  | some s =>
    rw [Combinatorics.firstAvailableSpot_eq_some_iff]
    exact (Combinatorics.parkSpot?_eq_some_iff occ pref s).mp h

/-- Whenever `Combinatorics.parkPrefix α k hk = some occ`, `occupiedPrefix α k` agrees with
`occ`. -/
theorem occupiedPrefix_eq_of_parkPrefix_eq_some {n : ℕ} {α : Fin n → Fin n}
    {k : ℕ} {hk : k ≤ n} {occ : Finset (Fin n)}
    (h : Combinatorics.parkPrefix α k hk = some occ) :
    occupiedPrefix α k = occ := by
  induction k generalizing occ with
  | zero =>
    rw [Combinatorics.parkPrefix_zero, Option.some.injEq] at h
    rw [occupiedPrefix_zero, h]
  | succ k ih =>
    rw [Combinatorics.parkPrefix_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨occ₀, hocc₀, hmap⟩
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨s₀, hs₀, rfl⟩
    have hspot : parkPrefCar? α ⟨k, hk⟩ = some s₀ := by
      rw [parkPrefCar?_def, firstAvailableSpot_eq_parkSpot?, ih hocc₀, hs₀]
    rw [occupiedPrefix_succ_eq_some hspot, ih hocc₀]

/-- Every car finds a spot under `parkPrefCar?` if and only if `α` is a parking function. -/
theorem forall_parkPrefCar?_isSome_iff_isParkingFunction {n : ℕ} (α : Fin n → Fin n) :
    (∀ i : Fin n, (parkPrefCar? α i).isSome) ↔ Combinatorics.IsParkingFunction α :=
  Combinatorics.forall_classicalOutcome_isSome_iff_isParkingFunction α

/-- All `n` spots are occupied after `n` cars attempt to park if and only if `α` is a parking
function. -/
theorem occupiedPrefix_full_eq_univ_iff_isParkingFunction {n : ℕ} (α : Fin n → Fin n) :
    occupiedPrefix α n = Finset.univ ↔ Combinatorics.IsParkingFunction α := by
  constructor
  · intro huniv
    rw [← forall_parkPrefCar?_isSome_iff_isParkingFunction]
    have hcard :
        (Finset.univ.filter fun i : Fin n ↦ i.1 < n ∧ (parkPrefCar? α i).isSome).card = n := by
      rw [← card_occupiedPrefix_eq α le_rfl, huniv, Finset.card_univ, Fintype.card_fin]
    have hfilt :
        (Finset.univ.filter fun i : Fin n ↦ i.1 < n ∧ (parkPrefCar? α i).isSome) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
    intro i
    have hi : i ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < n ∧ (parkPrefCar? α i).isSome := by
      rw [hfilt]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2.2
  · intro hx
    rcases Option.isSome_iff_exists.mp
      ((Combinatorics.parkPrefix_isSome_iff_isParkingFunction α).mpr hx) with ⟨occ, hocc⟩
    rw [occupiedPrefix_eq_of_parkPrefix_eq_some hocc]
    exact Finset.eq_univ_of_card occ
      (by rw [Combinatorics.card_parkPrefix_eq hocc, Fintype.card_fin])

/-- On a parking function `α`, `parkPrefCar? α i` returns
`some (Combinatorics.parkingOutcome hx i)`. -/
theorem parkPrefCar?_eq_some_parkingOutcome {n : ℕ} {α : Fin n → Fin n}
    (hx : Combinatorics.IsParkingFunction α) (i : Fin n) :
    parkPrefCar? α i = some (Combinatorics.parkingOutcome hx i) :=
  Combinatorics.classicalOutcome_eq_some_parkingOutcome hx i

end SequentialPreferenceParking

/-! ### Lucky cars, `luckyCount`, and nearly-lucky preference lists -/

section LuckyCars

/-- Car `i` is *lucky* for preference list `α` if it parks in its preferred spot `α i`. -/
abbrev IsLuckyPrefCar {n : ℕ} (α : Fin n → Fin n) (i : Fin n) : Prop :=
  Combinatorics.IsClassicalLuckyCar α i

/-- Definitional unfolding of `IsLuckyPrefCar`. -/
theorem isLuckyPrefCar_def {n : ℕ} (α : Fin n → Fin n) (i : Fin n) :
    IsLuckyPrefCar α i = (parkPrefCar? α i = some (α i)) :=
  propext (Combinatorics.isClassicalLuckyCar_def α i)

/-- Car `i` is lucky for `α` if and only if its preferred spot `α i` is unoccupied when car `i`
arrives. -/
theorem isLuckyPrefCar_iff_notMem {n : ℕ} (α : Fin n → Fin n) (i : Fin n) :
    IsLuckyPrefCar α i ↔ α i ∉ occupiedPrefix α i.1 :=
  Combinatorics.isClassicalLuckyCar_iff_notMem α i

/-- On a parking function `α`, `IsLuckyPrefCar α i` coincides with
`Combinatorics.IsLuckyCar hx i`. -/
theorem isLuckyPrefCar_iff_isLuckyCar {n : ℕ} {α : Fin n → Fin n}
    (hx : Combinatorics.IsParkingFunction α) (i : Fin n) :
    IsLuckyPrefCar α i ↔ Combinatorics.IsLuckyCar hx i :=
  Combinatorics.isClassicalLuckyCar_iff_isLuckyCar hx i

/-- The finset of lucky cars for preference list `α`. -/
abbrev luckyCars {n : ℕ} (α : Fin n → Fin n) : Finset (Fin n) :=
  Combinatorics.classicalLuckyCars α

/-- Definitional unfolding of `luckyCars`. -/
theorem luckyCars_def {n : ℕ} (α : Fin n → Fin n) :
    luckyCars α = Finset.univ.filter (IsLuckyPrefCar α) :=
  Combinatorics.classicalLuckyCars_def α

/-- Membership characterization for `luckyCars`. -/
theorem mem_luckyCars {n : ℕ} {α : Fin n → Fin n} {i : Fin n} :
    i ∈ luckyCars α ↔ IsLuckyPrefCar α i :=
  Combinatorics.mem_classicalLuckyCars

/-- The number of lucky cars in preference list `α`. -/
abbrev luckyCount {n : ℕ} (α : Fin n → Fin n) : ℕ :=
  Combinatorics.classicalLuckyCount α

/-- Definitional unfolding of `luckyCount`. -/
theorem luckyCount_def {n : ℕ} (α : Fin n → Fin n) :
    luckyCount α = (luckyCars α).card :=
  Combinatorics.classicalLuckyCount_def α

/-- When `0 < n`, car `0` always parks in its preferred spot and is therefore lucky. -/
theorem isLuckyPrefCar_zero {n : ℕ} (α : Fin n → Fin n) (hn : 0 < n) :
    IsLuckyPrefCar α ⟨0, hn⟩ :=
  Combinatorics.isClassicalLuckyCar_zero α hn

/-- Every preference list of positive length has at least one lucky car. -/
theorem one_le_luckyCount {n : ℕ} (α : Fin n → Fin n) (hn : 0 < n) :
    1 ≤ luckyCount α :=
  Combinatorics.one_le_classicalLuckyCount α hn

/-- If every car `< k` is lucky for `α`, then the occupied spots after `k` cars are precisely the
preferences of cars `< k`. -/
theorem occupiedPrefix_eq_image_of_forall_lt_lucky {n : ℕ} (α : Fin n → Fin n) {k : ℕ}
    (hk : k ≤ n) (hl : ∀ i : Fin n, i.1 < k → IsLuckyPrefCar α i) :
    occupiedPrefix α k = (Finset.univ.filter fun i : Fin n ↦ i.1 < k).image α :=
  Combinatorics.classicalOccupiedPrefix_eq_image_of_forall_lt_lucky α hk hl

/-- Distinct lucky cars must prefer distinct spots. -/
theorem injOn_luckyCars {n : ℕ} (α : Fin n → Fin n) :
    Set.InjOn α (luckyCars α : Set (Fin n)) :=
  Combinatorics.injOn_classicalLuckyCars α

/-- The number of lucky cars is at most the number of distinct preferred spots. -/
theorem luckyCount_le_card_image {n : ℕ} (α : Fin n → Fin n) :
    luckyCount α ≤ (Finset.univ.image α).card :=
  Combinatorics.classicalLuckyCount_le_card_image α

/-- All `n` cars are lucky if and only if `α` is injective (a permutation of `Fin n`). -/
theorem luckyCount_eq_iff_injective {n : ℕ} (α : Fin n → Fin n) :
    luckyCount α = n ↔ Function.Injective α :=
  Combinatorics.classicalLuckyCount_eq_iff_injective α

/-- Every permutation `σ : Equiv.Perm (Fin n)` has `n` lucky cars. -/
theorem luckyCount_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    luckyCount σ = n :=
  Combinatorics.classicalLuckyCount_perm σ

/-- The finset `\mathcal{L}_n` of preference lists of length `n` with `n - 1` lucky cars
(defined via integer equality so that `nearlyLuckyPrefs 0 = ∅`). -/
def nearlyLuckyPrefs (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun α ↦ (luckyCount α : ℤ) = (n : ℤ) - 1

/-- The number `L_n` of preference lists of length `n` with `n - 1` lucky cars. -/
def nearlyLuckyCount (n : ℕ) : ℕ :=
  (nearlyLuckyPrefs n).card

/-- Definitional unfolding of `nearlyLuckyPrefs`. -/
theorem nearlyLuckyPrefs_def (n : ℕ) :
    nearlyLuckyPrefs n = Finset.univ.filter fun α ↦ (luckyCount α : ℤ) = (n : ℤ) - 1 := by
  rfl

/-- Definitional unfolding of `nearlyLuckyCount`. -/
theorem nearlyLuckyCount_def (n : ℕ) :
    nearlyLuckyCount n = (nearlyLuckyPrefs n).card := by
  rfl

/-- Membership characterization for `nearlyLuckyPrefs`. -/
@[simp, grind =]
theorem mem_nearlyLuckyPrefs {n : ℕ} {α : Fin n → Fin n} :
    α ∈ nearlyLuckyPrefs n ↔ (luckyCount α : ℤ) = (n : ℤ) - 1 := by
  simp [nearlyLuckyPrefs_def]

/-- For `1 ≤ n`, a preference list belongs to `nearlyLuckyPrefs n` if and only if
`luckyCount α = n - 1`. -/
theorem mem_nearlyLuckyPrefs_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) {α : Fin n → Fin n} :
    α ∈ nearlyLuckyPrefs n ↔ luckyCount α = n - 1 := by
  rw [mem_nearlyLuckyPrefs]; omega

/-- For `1 ≤ n`, a preference list belongs to `nearlyLuckyPrefs n` if and only if it has a
unique unlucky car. -/
theorem mem_nearlyLuckyPrefs_iff_existsUnique_not_lucky {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → Fin n} :
    α ∈ nearlyLuckyPrefs n ↔ ∃! i : Fin n, ¬ IsLuckyPrefCar α i := by
  rw [mem_nearlyLuckyPrefs_iff_of_one_le hn]
  have hpart :
      luckyCount α + (Finset.univ.filter fun i : Fin n ↦ ¬ IsLuckyPrefCar α i).card = n := by
    rw [luckyCount_def, luckyCars_def, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  have hcard1 : (Finset.univ.filter fun i : Fin n ↦ ¬ IsLuckyPrefCar α i).card = 1 ↔
      ∃! i : Fin n, ¬ IsLuckyPrefCar α i := by
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨i, hi⟩
      have hmem : ∀ j, (¬ IsLuckyPrefCar α j) ↔ j = i := fun j ↦ by
        simpa using Finset.ext_iff.mp hi j
      exact ⟨i, (hmem i).mpr rfl, fun j hj ↦ (hmem j).mp hj⟩
    · rintro ⟨i, hi, huniq⟩
      refine ⟨i, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ hi⟩
  rw [← hcard1]; omega

/-- There are no preference lists of length `0` in `nearlyLuckyPrefs 0`. -/
@[simp]
theorem nearlyLuckyPrefs_zero : nearlyLuckyPrefs 0 = ∅ := by
  ext α
  simp only [mem_nearlyLuckyPrefs, Finset.notMem_empty, iff_false]
  have h0 : luckyCount α = 0 := by simp [luckyCount_def, luckyCars_def]
  omega

/-- There are no preference lists of length `1` in `nearlyLuckyPrefs 1`. -/
@[simp]
theorem nearlyLuckyPrefs_one : nearlyLuckyPrefs 1 = ∅ := by
  ext α
  simp only [mem_nearlyLuckyPrefs, Finset.notMem_empty, iff_false]
  have h1 := one_le_luckyCount α Nat.one_pos
  omega

/-- `nearlyLuckyCount 0 = 0`. -/
@[simp]
theorem nearlyLuckyCount_zero : nearlyLuckyCount 0 = 0 := by
  simp [nearlyLuckyCount_def]

/-- `nearlyLuckyCount 1 = 0`. -/
@[simp]
theorem nearlyLuckyCount_one : nearlyLuckyCount 1 = 0 := by
  simp [nearlyLuckyCount_def]

end LuckyCars

/-! ### Order-embedding `Fin.succAbove` simulation lifting lemmas -/

section SuccAboveLifting

/-- Inserting spot `a` and shifting an occupied set `occ : Finset (Fin m)` via `a.succAboveEmb`
commutes with `Combinatorics.parkSpot?`. -/
theorem parkSpot?_insert_succAbove {m : ℕ} (a : Fin (m + 1)) (occ : Finset (Fin m))
    (p : Fin m) :
    Combinatorics.parkSpot? (insert a (occ.map a.succAboveEmb)) (a.succAbove p) =
      (Combinatorics.parkSpot? occ p).map a.succAbove := by
  cases hspot : Combinatorics.parkSpot? occ p with
  | none =>
    simp only [Option.map_none]
    rw [Combinatorics.parkSpot?_eq_none_iff] at hspot ⊢
    intro t hpt
    by_cases hta : t = a
    · rw [hta]; exact Finset.mem_insert_self a _
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hta
      exact Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨q, hspot q (a.succAbove_le_succAbove_iff.mp hpt), rfl⟩)
  | some s =>
    simp only [Option.map_some]
    obtain ⟨hps, hsnot, hprev⟩ := (Combinatorics.parkSpot?_eq_some_iff occ p s).mp hspot
    rw [Combinatorics.parkSpot?_eq_some_iff]
    refine ⟨a.succAbove_le_succAbove_iff.mpr hps, ?_, fun t hpt hts ↦ ?_⟩
    · rw [Finset.mem_insert, Finset.mem_map]
      rintro (heq | ⟨q, hq, heq⟩)
      · exact Fin.succAbove_ne a s heq
      · exact hsnot ((Fin.succAbove_right_injective heq) ▸ hq)
    · by_cases hta : t = a
      · rw [hta]; exact Finset.mem_insert_self a _
      · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hta
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨q, hprev q (a.succAbove_le_succAbove_iff.mp hpt) (a.succAbove_lt_succAbove_iff.mp hts),
            rfl⟩)

private theorem firstAvailableSpot_insert_succAbove {m : ℕ} (a : Fin (m + 1))
    (occ : Finset (Fin m)) (p : Fin m) :
    Combinatorics.firstAvailableSpot (insert a (occ.map a.succAboveEmb)) (a.succAbove p) =
      (Combinatorics.firstAvailableSpot occ p).map a.succAbove := by
  rw [firstAvailableSpot_eq_parkSpot?, firstAvailableSpot_eq_parkSpot?]
  exact parkSpot?_insert_succAbove a occ p

/-- If car `0` prefers `a` and cars `1, ..., m` prefer `a.succAbove ∘ β`, then after `k + 1` cars
the occupied spots are `insert a ((occupiedPrefix β k).map a.succAboveEmb)`. -/
theorem occupiedPrefix_cases_succAbove {m : ℕ} (a : Fin (m + 1)) (β : Fin m → Fin m)
    {k : ℕ} (hk : k ≤ m) :
    occupiedPrefix (Fin.cases a (a.succAbove ∘ β)) (k + 1) =
      insert a ((occupiedPrefix β k).map a.succAboveEmb) := by
  induction k with
  | zero =>
    have h0 : parkPrefCar? (Fin.cases a (a.succAbove ∘ β)) ⟨0, Nat.succ_le_succ hk⟩ = some a := by
      rw [parkPrefCar?_def, occupiedPrefix_zero]
      exact Combinatorics.firstAvailableSpot_empty a
    rw [occupiedPrefix_succ_eq_some h0, occupiedPrefix_zero, occupiedPrefix_zero, Finset.map_empty]
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    rw [occupiedPrefix_succ _ (Nat.succ_le_succ hk), ih hk']
    have hcar :
        parkPrefCar? (Fin.cases a (a.succAbove ∘ β)) ⟨k + 1, Nat.succ_le_succ hk⟩ =
          (parkPrefCar? β ⟨k, hk⟩).map a.succAbove := by
      rw [parkPrefCar?_def, parkPrefCar?_def]
      change Combinatorics.firstAvailableSpot
          (occupiedPrefix (Fin.cases a (a.succAbove ∘ β)) (k + 1)) (a.succAbove (β ⟨k, hk⟩)) = _
      rw [ih hk', firstAvailableSpot_insert_succAbove]
    rw [hcar, occupiedPrefix_succ β hk]
    cases parkPrefCar? β ⟨k, hk⟩ with
    | none => simp
    | some s =>
      simp only [Option.map_some, Finset.map_insert, Fin.succAboveEmb_apply]
      rw [Finset.insert_comm]

/-- For `Fin.cases a (a.succAbove ∘ β)`, car `i.succ` parks at
`(parkPrefCar? β i).map a.succAbove`. -/
theorem parkPrefCar?_cases_succAbove_succ {m : ℕ} (a : Fin (m + 1)) (β : Fin m → Fin m)
    (i : Fin m) :
    parkPrefCar? (Fin.cases a (a.succAbove ∘ β)) i.succ = (parkPrefCar? β i).map a.succAbove := by
  rw [parkPrefCar?_def, parkPrefCar?_def]
  change Combinatorics.firstAvailableSpot
      (occupiedPrefix (Fin.cases a (a.succAbove ∘ β)) (i.1 + 1)) (a.succAbove (β i)) = _
  rw [occupiedPrefix_cases_succAbove a β i.isLt.le, firstAvailableSpot_insert_succAbove]

/-- For `Fin.cases a (a.succAbove ∘ β)`, car `i.succ` is lucky if and only if car `i` is lucky
for `β`. -/
theorem isLuckyPrefCar_cases_succAbove_succ {m : ℕ} (a : Fin (m + 1)) (β : Fin m → Fin m)
    (i : Fin m) :
    IsLuckyPrefCar (Fin.cases a (a.succAbove ∘ β)) i.succ ↔ IsLuckyPrefCar β i := by
  rw [isLuckyPrefCar_def, isLuckyPrefCar_def, parkPrefCar?_cases_succAbove_succ]
  change (parkPrefCar? β i).map a.succAbove = some (a.succAbove (β i)) ↔ _
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨_, hs, heq⟩ ↦ (Fin.succAbove_right_injective heq) ▸ hs, fun h ↦ ⟨β i, h, rfl⟩⟩

/-- Lifting `β : Fin m → Fin m` by inserting `a` at car `0` increases `luckyCount` by `1`. -/
theorem luckyCount_cases_succAbove {m : ℕ} (a : Fin (m + 1)) (β : Fin m → Fin m) :
    luckyCount (Fin.cases a (a.succAbove ∘ β)) = luckyCount β + 1 := by
  let α : Fin (m + 1) → Fin (m + 1) := Fin.cases a (a.succAbove ∘ β)
  have h0 : (0 : Fin (m + 1)) ∈ luckyCars α :=
    mem_luckyCars.mpr (isLuckyPrefCar_zero α (Nat.succ_pos m))
  have herase : ((luckyCars α).erase 0).card = (luckyCars β).card := by
    refine (Finset.card_bij (fun i _ ↦ i.succ) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun j hj ↦ ?_)).symm
    · rw [Finset.mem_erase, mem_luckyCars, isLuckyPrefCar_cases_succAbove_succ]
      exact ⟨Fin.succ_ne_zero i, mem_luckyCars.mp hi⟩
    · obtain ⟨hj0, hjl⟩ := Finset.mem_erase.mp hj
      refine ⟨j.pred hj0, mem_luckyCars.mpr ?_, Fin.succ_pred j hj0⟩
      rw [← isLuckyPrefCar_cases_succAbove_succ a β (j.pred hj0), Fin.succ_pred]
      exact mem_luckyCars.mp hjl
  rw [luckyCount_def, luckyCount_def, ← Finset.card_erase_add_one h0, herase]

private theorem insertNth_one_zero {m : ℕ} (a : Fin (m + 2)) (β : Fin (m + 1) → Fin (m + 1)) :
    (Fin.insertNth 1 a (a.succAbove ∘ β) : Fin (m + 2) → Fin (m + 2))
      ⟨0, Nat.succ_pos (m + 1)⟩ = a.succAbove (β 0) := by
  change Fin.insertNth (α := fun _ ↦ Fin (m + 2)) 1 a (a.succAbove ∘ β)
    ((1 : Fin (m + 2)).succAbove 0) = _
  rw [Fin.insertNth_apply_succAbove]; rfl

private theorem insertNth_one_one {m : ℕ} (a : Fin (m + 2)) (β : Fin (m + 1) → Fin (m + 1)) :
    (Fin.insertNth 1 a (a.succAbove ∘ β) : Fin (m + 2) → Fin (m + 2)) 1 = a :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin (m + 2)) 1 a (a.succAbove ∘ β)

private theorem insertNth_one_succ_succ {m : ℕ} (a : Fin (m + 2))
    (β : Fin (m + 1) → Fin (m + 1)) (j : Fin m) :
    (Fin.insertNth 1 a (a.succAbove ∘ β) : Fin (m + 2) → Fin (m + 2)) j.succ.succ =
      a.succAbove (β j.succ) := by
  have hidx : j.succ.succ = (1 : Fin (m + 2)).succAbove j.succ := by
    ext
    dsimp [Fin.succAbove]
    split_ifs with hlt <;> simp [Fin.lt_def] at hlt ⊢
  rw [hidx]
  change Fin.insertNth (α := fun _ ↦ Fin (m + 2)) 1 a (a.succAbove ∘ β)
    ((1 : Fin (m + 2)).succAbove j.succ) = _
  rw [Fin.insertNth_apply_succAbove]; rfl

private theorem occupiedPrefix_insertNth_one_one {m : ℕ} (a : Fin (m + 2))
    (β : Fin (m + 1) → Fin (m + 1)) :
    occupiedPrefix (Fin.insertNth 1 a (a.succAbove ∘ β)) 1 = {a.succAbove (β 0)} := by
  have h0 :
      parkPrefCar? (Fin.insertNth 1 a (a.succAbove ∘ β)) ⟨0, Nat.succ_pos (m + 1)⟩ =
        some (a.succAbove (β 0)) := by
    rw [parkPrefCar?_def, occupiedPrefix_zero, insertNth_one_zero]
    exact Combinatorics.firstAvailableSpot_empty _
  rw [occupiedPrefix_succ_eq_some h0, occupiedPrefix_zero]
  rfl

/-- If car `0` prefers `a.succAbove (β 0)`, car `1` prefers `a`, and cars `i + 2` prefer
`a.succAbove (β (i + 1))`, then for `1 ≤ k ≤ m + 1` the occupied spots after `k + 1` cars equal
`insert a ((occupiedPrefix β k).map a.succAboveEmb)`. -/
theorem occupiedPrefix_insertNth_one_succAbove {m : ℕ} (a : Fin (m + 2))
    (β : Fin (m + 1) → Fin (m + 1)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m + 1) :
    occupiedPrefix (Fin.insertNth 1 a (a.succAbove ∘ β)) (k + 1) =
      insert a ((occupiedPrefix β k).map a.succAboveEmb) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  clear hk1
  induction r with
  | zero =>
    have hocc1 := occupiedPrefix_insertNth_one_one a β
    have hβ0 : parkPrefCar? β ⟨0, hk⟩ = some (β 0) := by
      rw [parkPrefCar?_def, occupiedPrefix_zero]
      exact Combinatorics.firstAvailableSpot_empty (β 0)
    have hoccβ1 : occupiedPrefix β 1 = {β 0} := by
      rw [occupiedPrefix_succ_eq_some hβ0, occupiedPrefix_zero]
      rfl
    have h1 :
        parkPrefCar? (Fin.insertNth 1 a (a.succAbove ∘ β)) ⟨1, Nat.succ_le_succ hk⟩ = some a := by
      rw [parkPrefCar?_def]
      change Combinatorics.firstAvailableSpot
          (occupiedPrefix (Fin.insertNth 1 a (a.succAbove ∘ β)) 1)
          ((Fin.insertNth 1 a (a.succAbove ∘ β) : Fin (m + 2) → Fin (m + 2)) 1) = some a
      rw [hocc1, insertNth_one_one, Combinatorics.firstAvailableSpot_of_notMem]
      simp
    rw [occupiedPrefix_succ_eq_some h1, hocc1, hoccβ1]
    simp
  | succ r ih =>
    have hk' : r + 1 ≤ m + 1 := Nat.le_of_succ_le hk
    rw [occupiedPrefix_succ _ (Nat.succ_le_succ hk), ih hk']
    have hcar :
        parkPrefCar? (Fin.insertNth 1 a (a.succAbove ∘ β)) ⟨r + 1 + 1, Nat.succ_le_succ hk⟩ =
          (parkPrefCar? β ⟨r + 1, hk⟩).map a.succAbove := by
      rw [parkPrefCar?_def, parkPrefCar?_def]
      have hfin : (⟨r, by omega⟩ : Fin m).succ = ⟨r + 1, hk⟩ := rfl
      rw [← hfin]
      change Combinatorics.firstAvailableSpot
          (occupiedPrefix (Fin.insertNth 1 a (a.succAbove ∘ β)) (r + 1 + 1))
          ((Fin.insertNth 1 a (a.succAbove ∘ β) : Fin (m + 2) → Fin (m + 2))
            (⟨r, by omega⟩ : Fin m).succ.succ) = _
      rw [ih hk', insertNth_one_succ_succ, firstAvailableSpot_insert_succAbove]
      rfl
    rw [hcar, occupiedPrefix_succ β hk]
    cases parkPrefCar? β ⟨r + 1, hk⟩ with
    | none => simp
    | some s =>
      simp only [Option.map_some, Finset.map_insert, Fin.succAboveEmb_apply]
      rw [Finset.insert_comm]

/-- For `Fin.insertNth 1 a (a.succAbove ∘ β)`, car `0` is always lucky. -/
theorem isLuckyPrefCar_insertNth_one_succAbove_zero {m : ℕ} (a : Fin (m + 2))
    (β : Fin (m + 1) → Fin (m + 1)) :
    IsLuckyPrefCar (Fin.insertNth 1 a (a.succAbove ∘ β)) 0 :=
  isLuckyPrefCar_zero _ (Nat.succ_pos (m + 1))

/-- For `Fin.insertNth 1 a (a.succAbove ∘ β)`, car `1` is always lucky. -/
theorem isLuckyPrefCar_insertNth_one_succAbove_one {m : ℕ} (a : Fin (m + 2))
    (β : Fin (m + 1) → Fin (m + 1)) :
    IsLuckyPrefCar (Fin.insertNth 1 a (a.succAbove ∘ β)) 1 := by
  rw [isLuckyPrefCar_iff_notMem]
  change (Fin.insertNth 1 a (a.succAbove ∘ β) : Fin (m + 2) → Fin (m + 2)) 1 ∉
    occupiedPrefix (Fin.insertNth 1 a (a.succAbove ∘ β)) 1
  rw [occupiedPrefix_insertNth_one_one, insertNth_one_one, Finset.mem_singleton]
  exact (Fin.succAbove_ne a (β 0)).symm

/-- For `Fin.insertNth 1 a (a.succAbove ∘ β)` and `i : Fin m`, car `i.succ.succ` parks at
`(parkPrefCar? β i.succ).map a.succAbove`. -/
theorem parkPrefCar?_insertNth_one_succAbove_succ_succ {m : ℕ} (a : Fin (m + 2))
    (β : Fin (m + 1) → Fin (m + 1)) (i : Fin m) :
    parkPrefCar? (Fin.insertNth 1 a (a.succAbove ∘ β)) i.succ.succ =
      (parkPrefCar? β i.succ).map a.succAbove := by
  rw [parkPrefCar?_def, parkPrefCar?_def]
  have hocc := occupiedPrefix_insertNth_one_succAbove a β (k := i.succ.1)
    (Nat.succ_le_succ (Nat.zero_le i.1)) i.succ.isLt.le
  change Combinatorics.firstAvailableSpot
      (occupiedPrefix (Fin.insertNth 1 a (a.succAbove ∘ β)) (i.succ.1 + 1))
      ((Fin.insertNth 1 a (a.succAbove ∘ β) : Fin (m + 2) → Fin (m + 2)) i.succ.succ) = _
  rw [hocc, insertNth_one_succ_succ, firstAvailableSpot_insert_succAbove]

/-- For `Fin.insertNth 1 a (a.succAbove ∘ β)` and `i : Fin m`, car `i.succ.succ` is lucky if and
only if car `i.succ` is lucky for `β`. -/
theorem isLuckyPrefCar_insertNth_one_succAbove_succ_succ {m : ℕ} (a : Fin (m + 2))
    (β : Fin (m + 1) → Fin (m + 1)) (i : Fin m) :
    IsLuckyPrefCar (Fin.insertNth 1 a (a.succAbove ∘ β)) i.succ.succ ↔
      IsLuckyPrefCar β i.succ := by
  rw [isLuckyPrefCar_def, isLuckyPrefCar_def, parkPrefCar?_insertNth_one_succAbove_succ_succ]
  change (parkPrefCar? β i.succ).map a.succAbove = some
      ((Fin.insertNth 1 a (a.succAbove ∘ β) : Fin (m + 2) → Fin (m + 2)) i.succ.succ) ↔ _
  rw [insertNth_one_succ_succ, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, hs, heq⟩ ↦ (Fin.succAbove_right_injective heq) ▸ hs, fun h ↦ ⟨β i.succ, h, rfl⟩⟩

/-- Lifting `β : Fin (m + 1) → Fin (m + 1)` by inserting `a` at car `1` increases `luckyCount` by
`1`. -/
theorem luckyCount_insertNth_one_succAbove {m : ℕ} (a : Fin (m + 2))
    (β : Fin (m + 1) → Fin (m + 1)) :
    luckyCount (Fin.insertNth 1 a (a.succAbove ∘ β)) = luckyCount β + 1 := by
  let γ : Fin (m + 2) → Fin (m + 2) := Fin.insertNth 1 a (a.succAbove ∘ β)
  have h0 : (0 : Fin (m + 2)) ∈ luckyCars γ :=
    mem_luckyCars.mpr (isLuckyPrefCar_insertNth_one_succAbove_zero a β)
  have h1 : (1 : Fin (m + 2)) ∈ luckyCars γ :=
    mem_luckyCars.mpr (isLuckyPrefCar_insertNth_one_succAbove_one a β)
  have hβ0 : (0 : Fin (m + 1)) ∈ luckyCars β :=
    mem_luckyCars.mpr (isLuckyPrefCar_zero β (Nat.succ_pos m))
  have herase : ((luckyCars γ).erase 0).card = (luckyCars β).card := by
    refine (Finset.card_bij (fun j _ ↦ if j = 0 then (1 : Fin (m + 2)) else j.succ)
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun k hk ↦ ?_)).symm
    · split_ifs with hj0
      · exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero (0 : Fin (m + 1)), h1⟩
      · have hj' : j = (j.pred hj0).succ := (Fin.succ_pred j hj0).symm
        rw [hj'] at hj ⊢
        rw [Finset.mem_erase, mem_luckyCars, isLuckyPrefCar_insertNth_one_succAbove_succ_succ]
        exact ⟨Fin.succ_ne_zero _, mem_luckyCars.mp hj⟩
    · split_ifs at h with h10 h20
      · exact h10.trans h20.symm
      · have hj2' : j₂ = (j₂.pred h20).succ := (Fin.succ_pred j₂ h20).symm
        rw [hj2'] at h; have hv : j₂ = 0 := by simpa using congrArg Fin.val h
        exact absurd hv h20
      · have hj1' : j₁ = (j₁.pred h10).succ := (Fin.succ_pred j₁ h10).symm
        rw [hj1'] at h; have hv : j₁ = 0 := by simpa using congrArg Fin.val h
        exact absurd hv h10
      · exact Fin.succ_injective _ h
    · obtain ⟨hk0, hkl⟩ := Finset.mem_erase.mp hk
      by_cases hk1 : k = 1
      · refine ⟨0, hβ0, by simp [hk1]⟩
      · have hk' : k = (k.pred hk0).succ := (Fin.succ_pred k hk0).symm
        have hpred0 : k.pred hk0 ≠ 0 := fun h0' ↦ hk1 (by rw [h0'] at hk'; exact hk')
        let i : Fin m := (k.pred hk0).pred hpred0
        have hk_eq : k = i.succ.succ := by
          dsimp only [i]; rw [Fin.succ_pred, ← hk']
        refine ⟨i.succ, mem_luckyCars.mpr ?_, by simp [Fin.succ_ne_zero, hk_eq]⟩
        rw [← isLuckyPrefCar_insertNth_one_succAbove_succ_succ a β i, ← hk_eq]
        exact mem_luckyCars.mp hkl
  rw [luckyCount_def, luckyCount_def, ← Finset.card_erase_add_one h0, herase]

end SuccAboveLifting

/-! ### Figure 2 examples -/

section FigureTwoExamples

/-- Zero-indexed representation `![2, 0, 0, 1]` of the preference list `(3, 1, 1, 2)`. -/
def fig2Left : Fin 4 → Fin 4 := ![2, 0, 0, 1]

/-- Zero-indexed representation `![1, 0, 3, 3]` of the preference list `(2, 1, 4, 4)`. -/
def fig2Right : Fin 4 → Fin 4 := ![1, 0, 3, 3]

/-- `fig2Left` (`(3, 1, 1, 2)`) is a parking function of length `4`. -/
theorem isParkingFunction_fig2Left : Combinatorics.IsParkingFunction fig2Left := by
  decide

/-- Under `fig2Left`, car `0` parks at spot `2`. -/
theorem parkPrefCar?_fig2Left_zero : parkPrefCar? fig2Left 0 = some 2 := by
  decide

/-- Under `fig2Left`, car `1` parks at spot `0`. -/
theorem parkPrefCar?_fig2Left_one : parkPrefCar? fig2Left 1 = some 0 := by
  decide

/-- Under `fig2Left`, car `2` parks at spot `1`. -/
theorem parkPrefCar?_fig2Left_two : parkPrefCar? fig2Left 2 = some 1 := by
  decide

/-- Under `fig2Left`, car `3` parks at spot `3`. -/
theorem parkPrefCar?_fig2Left_three : parkPrefCar? fig2Left 3 = some 3 := by
  decide

/-- `fig2Left` (`(3, 1, 1, 2)`) has `2` lucky cars. -/
theorem luckyCount_fig2Left : luckyCount fig2Left = 2 := by
  rw [luckyCount_def, luckyCars_def, Finset.card_filter]
  simp only [isLuckyPrefCar_def]
  decide

/-- `fig2Right` (`(2, 1, 4, 4)`) is not a parking function of length `4`. -/
theorem not_isParkingFunction_fig2Right : ¬ Combinatorics.IsParkingFunction fig2Right := by
  decide

/-- Under `fig2Right`, car `0` parks at spot `1`. -/
theorem parkPrefCar?_fig2Right_zero : parkPrefCar? fig2Right 0 = some 1 := by
  decide

/-- Under `fig2Right`, car `1` parks at spot `0`. -/
theorem parkPrefCar?_fig2Right_one : parkPrefCar? fig2Right 1 = some 0 := by
  decide

/-- Under `fig2Right`, car `2` parks at spot `3`. -/
theorem parkPrefCar?_fig2Right_two : parkPrefCar? fig2Right 2 = some 3 := by
  decide

/-- Under `fig2Right`, car `3` is unable to park (`none`). -/
theorem parkPrefCar?_fig2Right_three : parkPrefCar? fig2Right 3 = none := by
  decide

/-- `fig2Right` (`(2, 1, 4, 4)`) has `3` lucky cars. -/
theorem luckyCount_fig2Right : luckyCount fig2Right = 3 := by
  rw [luckyCount_def, luckyCars_def, Finset.card_filter]
  simp only [isLuckyPrefCar_def]
  decide

/-- `fig2Right` belongs to `nearlyLuckyPrefs 4` (`\mathcal{L}_4`). -/
theorem fig2Right_mem_nearlyLuckyPrefs : fig2Right ∈ nearlyLuckyPrefs 4 := by
  rw [mem_nearlyLuckyPrefs, luckyCount_fig2Right]
  decide

/-- `nearlyLuckyPrefs 4` is not a subset of `Combinatorics.parkingFunctions 4`. -/
theorem not_nearlyLuckyPrefs_subset_parkingFunctions :
    ¬ nearlyLuckyPrefs 4 ⊆ Combinatorics.parkingFunctions 4 := by
  intro hsub
  exact not_isParkingFunction_fig2Right
    (Combinatorics.mem_parkingFunctions.mp (hsub fig2Right_mem_nearlyLuckyPrefs))

end FigureTwoExamples

/-! ### Gessel–Seo generating function and Equation (4) index note -/

section GesselSeo

/-- At `n = 2`, the naive product up to `n` disagrees with the lucky generating function over
`ℤ[X]`. -/
theorem gesselSeo_printed_upper_limit_false_two :
    (∑ α ∈ Combinatorics.parkingFunctions 2, (Polynomial.X : Polynomial ℤ) ^ luckyCount α) ≠
      Polynomial.X * ∏ i ∈ Finset.Icc (1 : ℕ) 2,
        (Polynomial.C (i : ℤ) + Polynomial.C ((2 - i + 1 : ℕ) : ℤ) * Polynomial.X) := by
  intro heq
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have hev := congrArg ev heq
  simp only [ev, Polynomial.coe_evalRingHom, map_sum, map_prod, map_mul, map_add, map_pow,
    Polynomial.eval_X, Polynomial.eval_C, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    one_mul] at hev
  rw [Combinatorics.card_parkingFunctions] at hev
  norm_num [Finset.prod_Icc_succ_top] at hev

/-- For every `n ≥ 1`, using the upper product limit `n` makes the RHS evaluate to `(n + 1) ^ n`
at `1`, whereas the LHS evaluates to `|(parkingFunctions n)| = (n + 1) ^ (n - 1)`. -/
theorem gesselSeo_printed_upper_limit_false {n : ℕ} (hn : 1 ≤ n) :
    (∑ α ∈ Combinatorics.parkingFunctions n, (Polynomial.X : Polynomial ℤ) ^ luckyCount α) ≠
      Polynomial.X * ∏ i ∈ Finset.Icc 1 n,
        (Polynomial.C (i : ℤ) + Polynomial.C ((n - i + 1 : ℕ) : ℤ) * Polynomial.X) := by
  intro heq
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have hev := congrArg ev heq
  have hlhs :
      ev (∑ α ∈ Combinatorics.parkingFunctions n, (Polynomial.X : Polynomial ℤ) ^ luckyCount α) =
        (((n + 1) ^ (n - 1) : ℕ) : ℤ) := by
    simp only [ev, Polynomial.coe_evalRingHom, map_sum, map_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_one, Combinatorics.card_parkingFunctions]
  have hrhs :
      ev (Polynomial.X * ∏ i ∈ Finset.Icc 1 n,
            (Polynomial.C (i : ℤ) + Polynomial.C ((n - i + 1 : ℕ) : ℤ) * Polynomial.X)) =
        (((n + 1) ^ n : ℕ) : ℤ) := by
    simp only [ev, Polynomial.coe_evalRingHom, map_mul, map_prod, map_add, Polynomial.eval_X,
      Polynomial.eval_C, one_mul, mul_one]
    have hterm : ∀ i ∈ Finset.Icc 1 n, (i : ℤ) + ((n - i + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) :=
      fun i hi ↦ by have hle : i ≤ n := (Finset.mem_Icc.mp hi).2; omega
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc,
      show n + 1 - 1 = n by omega]
    push_cast; rfl
  rw [hlhs, hrhs] at hev
  exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)) (Int.ofNat.inj hev)

/-- **Gessel–Seo lucky generating function**: for every `n ≥ 1` and every commutative semiring
`R`,
`∑ α ∈ parkingFunctions n, X ^ luckyCount α = X * ∏ i ∈ Icc 1 (n - 1), (i + (n - i + 1) * X)`. -/
theorem gesselSeo_lucky_generating_function {R : Type*} [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) :
    (∑ α ∈ Combinatorics.parkingFunctions n, (Polynomial.X : Polynomial R) ^ luckyCount α) =
      Polynomial.X * ∏ i ∈ Finset.Icc 1 (n - 1),
        (Polynomial.C (i : R) + Polynomial.C ((n - i + 1 : ℕ) : R) * Polynomial.X) :=
  Combinatorics.gesselSeo_lucky_generating_function hn

/-- **Gessel–Seo lucky-car polynomial evaluation (Equation (4))**: for every `n ≥ 1` and every
element `q` of a commutative semiring `R`,
`∑ α ∈ parkingFunctions n, q ^ luckyCount α = q * ∏ i ∈ Icc 1 (n - 1), (i + (n - i + 1) * q)`. -/
theorem sum_pow_luckyCount {R : Type*} [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) (q : R) :
    (∑ α ∈ Combinatorics.parkingFunctions n, q ^ luckyCount α) =
      q * ∏ i ∈ Finset.Icc 1 (n - 1), ((i : R) + ((n - i + 1 : ℕ) : R) * q) :=
  Combinatorics.sum_pow_classicalLuckyCount hn q

end GesselSeo

end Papers.arxiv_2306_13065
