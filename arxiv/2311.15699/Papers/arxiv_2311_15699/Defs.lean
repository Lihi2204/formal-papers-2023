module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas M. Chen,
"On the Structure of Permutation Invariant Parking", arXiv:2311.15699,
https://arxiv.org/abs/2311.15699. Original paper copyright (c) 2023 Douglas M. Chen,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Parking Assortments, Permutation Invariance, and Structural Lemmas

Foundational definitions, sequential parking experiment engine, unit-length bridge to classical
parking functions, structural lemmas, and explicit benchmark examples from Douglas M. Chen,
*"On the Structure of Permutation Invariant Parking"* (`arXiv:2311.15699`).

Given `n` cars with positive integer lengths `y : Fin n → ℕ` on a one-way street of total length
`m = ∑ i, y i`, a preference tuple `x : Fin n → ℕ` with entries in `{1, …, m}` is a *parking
assortment* (`Papers.arxiv_2311_15699.IsParkingAssortment`) if every car sequentially parks in the
earliest available contiguous block of `y i` spots starting at or after `x i`. It is *(permutation)
invariant* (`Papers.arxiv_2311_15699.IsInvariantParkingAssortment`) if every coordinate permutation
`x ∘ σ` is also a parking assortment for `y`.

## Main declarations

* `Papers.arxiv_2311_15699.parkingCandidates`, `Papers.arxiv_2311_15699.parkingStep`,
  `Papers.arxiv_2311_15699.parkingRun`, `Papers.arxiv_2311_15699.parkingOutcome`,
  `Papers.arxiv_2311_15699.parkingStep_eq_some_iff`,
  `Papers.arxiv_2311_15699.parkingStep_isSome_iff`,
  `Papers.arxiv_2311_15699.parkingStep_Icc_eq_some`,
  `Papers.arxiv_2311_15699.parkingRun_subset_Icc`,
  `Papers.arxiv_2311_15699.card_of_parkingRun_eq_some`,
  `Papers.arxiv_2311_15699.parkingOutcome_eq_some_iff`: sequential parking experiment and full
  occupation.
* `Papers.arxiv_2311_15699.IsParkingAssortment`, `Papers.arxiv_2311_15699.parkingAssortments`,
  `Papers.arxiv_2311_15699.exists_parkedPositions_of_isParkingAssortment`,
  `Papers.arxiv_2311_15699.isParkingAssortment_ones_iff`,
  `Papers.arxiv_2311_15699.parkingAssortmentsOnesEquiv`:
  parking assortments, parked-interval witnesses, and classical parking-function equivalence.
* `Papers.arxiv_2311_15699.IsInvariantParkingAssortment`,
  `Papers.arxiv_2311_15699.invariantParkingAssortments`,
  `Papers.arxiv_2311_15699.nondecInvariantParkingAssortments`,
  `Papers.arxiv_2311_15699.parkingDegree`, `Papers.arxiv_2311_15699.parkingChar`,
  `Papers.arxiv_2311_15699.IsMinimallyInvariant`, `Papers.arxiv_2311_15699.singleNonOnePref`,
  `Papers.arxiv_2311_15699.invariantSolutions`, `Papers.arxiv_2311_15699.tupleRemove`,
  `Papers.arxiv_2311_15699.tuplePrefix`, `Papers.arxiv_2311_15699.onesAppend`: invariance invariants
  and list maps.
* `Papers.arxiv_2311_15699.isParkingAssortment_of_monotone_iff`,
  `Papers.arxiv_2311_15699.parkingRun_eq_some_of_isParkingAssortment_tuplePrefix`,
  `Papers.arxiv_2311_15699.isParkingAssortment_snoc_iff`,
  `Papers.arxiv_2311_15699.isParkingAssortment_update_of_le_suffix`,
  `Papers.arxiv_2311_15699.isParkingAssortment_snoc_init_one`,
  `Papers.arxiv_2311_15699.isParkingAssortment_of_snoc_of_max`,
  `Papers.arxiv_2311_15699.isInvariantParkingAssortment_tupleRemove_of_max`,
  `Papers.arxiv_2311_15699.parkingChar_sub_one_le_parkingChar_init`,
  `Papers.arxiv_2311_15699.isParkingAssortment_example_342`,
  `Papers.arxiv_2311_15699.example_122_parkingAssortment_not_invariant`,
  `Papers.arxiv_2311_15699.nondecInvariantParkingAssortments_example_746`: structural lemmas and
  examples.

## Source correspondence

* Section 1 (`\label{section: introduction}`): `\label{defn: pfexperiment}`,
  `\label{defn: pforderstat}`, `\label{figure: parkingexample}`, `\label{defn: degandchar}`.
* Section 2 (`\label{section: almostconstant}`): `\label{lemma: removal}`.
* Section 3 (`\label{section: deg and char}`): `\label{lemma: nondecreasing}`,
  `\label{lemma: extendPA}`, `\label{lemma: replacement}`.
* Section 4 (`\label{section: sdlengths}`): invariant solution set `\mathcal{W}(\mathbf{y})`.
-/

set_option linter.style.longFile 1700

public section

namespace Papers.arxiv_2311_15699

open Combinatorics

private lemma eq_last_or_eq_castSucc {k : ℕ} (i : Fin (k + 1)) :
    i = Fin.last k ∨ ∃ i₀ : Fin k, i = i₀.castSucc :=
  Fin.lastCases (Or.inl rfl) (fun i₀ ↦ Or.inr ⟨i₀, rfl⟩) i

private lemma filter_lt_succ {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1) =
      insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter fun i : Fin n ↦ i.1 < k) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-! ### Sequential parking experiment -/

/-- Candidate starting spots in `[pref, m]` where a car of length `len` can park without
overlapping already occupied spots `s` or exceeding spot `m`. -/
@[expose]
def parkingCandidates (m len pref : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Finset.Icc pref m).filter fun p ↦ p + len - 1 ≤ m ∧ Disjoint (Finset.Icc p (p + len - 1)) s

theorem parkingCandidates_def (m len pref : ℕ) (s : Finset ℕ) :
    parkingCandidates m len pref s =
      (Finset.Icc pref m).filter fun p ↦
        p + len - 1 ≤ m ∧ Disjoint (Finset.Icc p (p + len - 1)) s := by rfl

@[simp, grind =]
theorem mem_parkingCandidates {m len pref p : ℕ} {s : Finset ℕ} :
    p ∈ parkingCandidates m len pref s ↔
      (pref ≤ p ∧ p ≤ m) ∧ p + len - 1 ≤ m ∧ Disjoint (Finset.Icc p (p + len - 1)) s := by
  simp [parkingCandidates_def]

/-- For positive `len`, membership in `Combinatorics.parkingCandidates` drops `p ≤ m`. -/
theorem mem_parkingCandidates_of_pos {m len pref p : ℕ} {s : Finset ℕ} (hlen : 0 < len) :
    p ∈ parkingCandidates m len pref s ↔
      pref ≤ p ∧ p + len - 1 ≤ m ∧ Disjoint (Finset.Icc p (p + len - 1)) s := by
  rw [mem_parkingCandidates]
  exact ⟨fun ⟨⟨h1, _⟩, h3, h4⟩ ↦ ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ ↦ ⟨⟨h1, by omega⟩, h3, h4⟩⟩

/-- One step of the sequential parking experiment on a street of `m` spots: given occupied spots
`occ`, a car of length `len` and preference `pref` occupies the earliest valid contiguous interval
`[p₀, p₀ + len - 1]`, or fails (`none`) if no such interval exists. -/
@[expose]
def parkingStep (m len pref : ℕ) (occ : Option (Finset ℕ)) : Option (Finset ℕ) :=
  match occ with
  | none => none
  | some s =>
    if h : (parkingCandidates m len pref s).Nonempty then
      let p₀ := (parkingCandidates m len pref s).min' h
      some (s ∪ Finset.Icc p₀ (p₀ + len - 1))
    else none

theorem parkingStep_def (m len pref : ℕ) (occ : Option (Finset ℕ)) :
    parkingStep m len pref occ =
      match occ with
      | none => none
      | some s =>
        if h : (parkingCandidates m len pref s).Nonempty then
          let p₀ := (parkingCandidates m len pref s).min' h
          some (s ∪ Finset.Icc p₀ (p₀ + len - 1))
        else none := by rfl

@[simp, grind =]
theorem parkingStep_none (m len pref : ℕ) : parkingStep m len pref none = none := by rfl

theorem parkingStep_some (m len pref : ℕ) (s : Finset ℕ) :
    parkingStep m len pref (some s) =
      if h : (parkingCandidates m len pref s).Nonempty then
        some (s ∪ Finset.Icc ((parkingCandidates m len pref s).min' h)
          ((parkingCandidates m len pref s).min' h + len - 1))
      else none := by rfl

/-- Exact characterization of a successful `Combinatorics.parkingStep` for `0 < len`: the car
parks at the smallest `p ≥ pref` with `p + len - 1 ≤ m` and `[p, p + len - 1]` disjoint from
`s`. -/
theorem parkingStep_eq_some_iff {m len pref : ℕ} {s s' : Finset ℕ} (hlen : 0 < len) :
    parkingStep m len pref (some s) = some s' ↔
      ∃ p, pref ≤ p ∧ p + len - 1 ≤ m ∧ Disjoint (Finset.Icc p (p + len - 1)) s ∧
        (∀ q, pref ≤ q → q < p →
          ¬ (q + len - 1 ≤ m ∧ Disjoint (Finset.Icc q (q + len - 1)) s)) ∧
        s' = s ∪ Finset.Icc p (p + len - 1) := by
  rw [parkingStep_some]
  constructor
  · intro hstep; split_ifs at hstep with hne; injection hstep with hs'
    set p := (parkingCandidates m len pref s).min' hne
    have hp := (mem_parkingCandidates_of_pos hlen).mp (Finset.min'_mem _ hne)
    refine ⟨p, hp.1, hp.2.1, hp.2.2, fun q hq1 hqp ⟨hq2, hq3⟩ ↦ not_le_of_gt hqp
      (Finset.min'_le _ q ((mem_parkingCandidates_of_pos hlen).mpr ⟨hq1, hq2, hq3⟩)), hs'.symm⟩
  · rintro ⟨p, hp1, hp2, hp3, hmin, rfl⟩
    have hpmem := (mem_parkingCandidates_of_pos hlen).mpr ⟨hp1, hp2, hp3⟩
    have hne : (parkingCandidates m len pref s).Nonempty := ⟨p, hpmem⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    set p₀ := (parkingCandidates m len pref s).min' hne
    have hp₀_mem := (mem_parkingCandidates_of_pos hlen).mp (Finset.min'_mem _ hne)
    have hp₀_eq : p₀ = p := by
      by_contra hne_p
      exact hmin p₀ hp₀_mem.1 (lt_of_le_of_ne (Finset.min'_le _ p hpmem) hne_p)
        ⟨hp₀_mem.2.1, hp₀_mem.2.2⟩
    rw [hp₀_eq]

/-- `Combinatorics.parkingStep` on `some s` succeeds for `0 < len` iff some valid disjoint
interval `[p, p + len - 1]` with `pref ≤ p` fits inside `[1, m]`. -/
theorem parkingStep_isSome_iff {m len pref : ℕ} {s : Finset ℕ} (hlen : 0 < len) :
    (parkingStep m len pref (some s)).isSome ↔
      ∃ p, pref ≤ p ∧ p + len - 1 ≤ m ∧ Disjoint (Finset.Icc p (p + len - 1)) s := by
  rw [parkingStep_some]; split_ifs with hne
  · simp only [Option.isSome_some, true_iff]
    rcases hne with ⟨p, hp⟩; exact ⟨p, (mem_parkingCandidates_of_pos hlen).mp hp⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    exact fun p hp ↦ hne ⟨p, (mem_parkingCandidates_of_pos hlen).mpr hp⟩

/-- When `[pref, pref + len - 1]` fits in `[1, m]` and is disjoint from `s`, the car parks at
`pref`. -/
theorem parkingStep_eq_some_of_disjoint {m len pref : ℕ} {s : Finset ℕ}
    (hlen : 0 < len) (hbnd : pref + len - 1 ≤ m)
    (hdisj : Disjoint (Finset.Icc pref (pref + len - 1)) s) :
    parkingStep m len pref (some s) = some (s ∪ Finset.Icc pref (pref + len - 1)) := by
  rw [parkingStep_eq_some_iff hlen]
  exact ⟨pref, le_rfl, hbnd, hdisj, fun _ h1 h2 ↦ absurd h1 (not_le_of_gt h2), rfl⟩

/-- When the occupied set is `Finset.Icc 1 sEnd` and `1 ≤ pref ≤ sEnd + 1` with `sEnd + len ≤ m`,
the car parks in `[sEnd + 1, sEnd + len]`. -/
theorem parkingStep_Icc_eq_some {m len pref sEnd : ℕ}
    (hlen : 0 < len) (hpref1 : 1 ≤ pref) (hpref2 : pref ≤ sEnd + 1) (hbnd : sEnd + len ≤ m) :
    parkingStep m len pref (some (Finset.Icc 1 sEnd)) = some (Finset.Icc 1 (sEnd + len)) := by
  rw [parkingStep_eq_some_iff hlen]
  refine ⟨sEnd + 1, hpref2, by omega, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  · intro q hq1 hq2 ⟨_, hdisj⟩
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega

/-- Enlarging the street capacity from `m₁` to `m₂ ≥ m₁` preserves any successful
`Combinatorics.parkingStep` outcome identically. -/
theorem parkingStep_eq_some_of_le {m₁ m₂ len pref : ℕ} {occ : Option (Finset ℕ)} {s' : Finset ℕ}
    (hm : m₁ ≤ m₂) (hstep : parkingStep m₁ len pref occ = some s') :
    parkingStep m₂ len pref occ = some s' := by
  cases occ with
  | none => simp at hstep
  | some s =>
    rw [parkingStep_some] at hstep ⊢; split_ifs at hstep with hne₁; injection hstep with hs'
    set p₁ := (parkingCandidates m₁ len pref s).min' hne₁
    have hp₁_mem := mem_parkingCandidates.mp (Finset.min'_mem _ hne₁)
    have hp₁_mem₂ : p₁ ∈ parkingCandidates m₂ len pref s := mem_parkingCandidates.mpr
      ⟨⟨hp₁_mem.1.1, hp₁_mem.1.2.trans hm⟩, hp₁_mem.2.1.trans hm, hp₁_mem.2.2⟩
    have hne₂ : (parkingCandidates m₂ len pref s).Nonempty := ⟨p₁, hp₁_mem₂⟩
    simp only [hne₂, ↓reduceDIte, Option.some.injEq]
    set p₂ := (parkingCandidates m₂ len pref s).min' hne₂
    have hp₂_le : p₂ ≤ p₁ := Finset.min'_le _ p₁ hp₁_mem₂
    have hp₂_mem₂ := mem_parkingCandidates.mp (Finset.min'_mem _ hne₂)
    have hp₂_mem₁ : p₂ ∈ parkingCandidates m₁ len pref s := mem_parkingCandidates.mpr
      ⟨⟨hp₂_mem₂.1.1, hp₂_le.trans hp₁_mem.1.2⟩, by omega, hp₂_mem₂.2.2⟩
    rw [le_antisymm hp₂_le (Finset.min'_le _ p₂ hp₂_mem₁), hs']

/-- Sequential run of the first `k` cars (`0, …, k - 1`) on a street of length `m` with car
lengths `y : Fin n → ℕ` and preferences `x : Fin n → ℕ`, stabilizing once `n ≤ k`. -/
@[expose]
def parkingRun {n : ℕ} (m : ℕ) (y x : Fin n → ℕ) : ℕ → Option (Finset ℕ)
  | 0 => some ∅
  | k + 1 =>
    if hk : k < n then parkingStep m (y ⟨k, hk⟩) (x ⟨k, hk⟩) (parkingRun m y x k)
    else parkingRun m y x k

@[simp, grind =]
theorem parkingRun_zero {n : ℕ} (m : ℕ) (y x : Fin n → ℕ) :
    parkingRun m y x 0 = some ∅ := by rfl

/-- Stepping `Combinatorics.parkingRun` across car `⟨k, hk⟩` for `k < n`. -/
theorem parkingRun_succ_of_lt {n : ℕ} (m : ℕ) (y x : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    parkingRun m y x (k + 1) = parkingStep m (y ⟨k, hk⟩) (x ⟨k, hk⟩) (parkingRun m y x k) := by
  simp [parkingRun, hk]

/-- Once `n ≤ k`, `Combinatorics.parkingRun` does not change from `k` to `k + 1`. -/
theorem parkingRun_succ_of_ge {n : ℕ} (m : ℕ) (y x : Fin n → ℕ) {k : ℕ} (hk : n ≤ k) :
    parkingRun m y x (k + 1) = parkingRun m y x k := by simp [parkingRun, not_lt.mpr hk]

/-- Once `n ≤ k`, `Combinatorics.parkingRun` equals its value at `n`. -/
theorem parkingRun_eq_of_ge {n : ℕ} (m : ℕ) (y x : Fin n → ℕ) {k : ℕ} (hk : n ≤ k) :
    parkingRun m y x k = parkingRun m y x n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hnk ih => rw [parkingRun_succ_of_ge m y x hnk, ih]

/-- `Combinatorics.parkingRun` up to step `k` depends only on car lengths and preferences `< k`. -/
theorem parkingRun_congr_prefix {n : ℕ} (m : ℕ) {y₁ y₂ x₁ x₂ : Fin n → ℕ} {k : ℕ}
    (h : ∀ i : Fin n, i.1 < k → y₁ i = y₂ i ∧ x₁ i = x₂ i) :
    parkingRun m y₁ x₁ k = parkingRun m y₂ x₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    by_cases hk : k < n
    · obtain ⟨hyk, hxk⟩ := h ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [parkingRun_succ_of_lt m y₁ x₁ hk, parkingRun_succ_of_lt m y₂ x₂ hk, hyk, hxk, ih']
    · rw [parkingRun_succ_of_ge m y₁ x₁ (not_lt.mp hk),
        parkingRun_succ_of_ge m y₂ x₂ (not_lt.mp hk), ih']

/-- If `Combinatorics.parkingRun` is `some s₂` at `k₂`, it was `some s₁ ⊆ s₂` at `k₁ ≤ k₂`. -/
theorem exists_parkingRun_eq_some_of_le {n m k₁ k₂ : ℕ} {y x : Fin n → ℕ} {s₂ : Finset ℕ}
    (hk : k₁ ≤ k₂) (hrun : parkingRun m y x k₂ = some s₂) :
    ∃ s₁, parkingRun m y x k₁ = some s₁ ∧ s₁ ⊆ s₂ := by
  induction k₂, hk using Nat.le_induction generalizing s₂ with
  | base => exact ⟨s₂, hrun, Finset.Subset.refl _⟩
  | succ k _ ih =>
    by_cases hkn : k < n
    · rw [parkingRun_succ_of_lt m y x hkn] at hrun
      cases hprev : parkingRun m y x k with
      | none => simp [hprev] at hrun
      | some s =>
        rw [hprev, parkingStep_some] at hrun; split_ifs at hrun with hne; injection hrun with hs₂
        obtain ⟨s₁, hs₁, hsub⟩ := ih hprev
        exact ⟨s₁, hs₁, hsub.trans (hs₂ ▸ Finset.subset_union_left)⟩
    · rw [parkingRun_succ_of_ge m y x (not_lt.mp hkn)] at hrun; exact ih hrun

/-- All spots occupied during `Combinatorics.parkingRun` lie inside `Finset.Icc 1 m` whenever
`∀ i, 1 ≤ x i`. -/
theorem parkingRun_subset_Icc {n m k : ℕ} {y x : Fin n → ℕ} {s : Finset ℕ}
    (hx : ∀ i, 1 ≤ x i) (hrun : parkingRun m y x k = some s) :
    s ⊆ Finset.Icc 1 m := by
  induction k generalizing s with
  | zero => injection hrun with hs; subst hs; exact Finset.empty_subset _
  | succ k ih =>
    by_cases hk : k < n
    · rw [parkingRun_succ_of_lt m y x hk] at hrun
      cases hprev : parkingRun m y x k with
      | none => simp [hprev] at hrun
      | some s₀ =>
        rw [hprev, parkingStep_some] at hrun; split_ifs at hrun with hne
        injection hrun with hs; subst hs
        refine Finset.union_subset (ih hprev) fun q hq ↦ ?_
        have hp := mem_parkingCandidates.mp (Finset.min'_mem _ hne); have hxk := hx ⟨k, hk⟩
        simp only [Finset.mem_Icc] at hq ⊢; omega
    · rw [parkingRun_succ_of_ge m y x (not_lt.mp hk)] at hrun; exact ih hrun

/-- At step `k`, any successful `Combinatorics.parkingRun` for positive car lengths occupies
exactly `∑_{i.1 < k} y i` spots. -/
theorem card_of_parkingRun_eq_some {n m k : ℕ} {y x : Fin n → ℕ} {s : Finset ℕ}
    (hy : ∀ i, 0 < y i) (hrun : parkingRun m y x k = some s) :
    s.card = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), y i := by
  induction k generalizing s with
  | zero => injection hrun with hs; subst hs; simp
  | succ k ih =>
    by_cases hk : k < n
    · rw [parkingRun_succ_of_lt m y x hk] at hrun
      cases hprev : parkingRun m y x k with
      | none => simp [hprev] at hrun
      | some s₀ =>
        rw [hprev] at hrun; have hyk := hy ⟨k, hk⟩
        obtain ⟨p, _, _, hdisj, _, rfl⟩ := (parkingStep_eq_some_iff hyk).mp hrun
        rw [Finset.card_union_of_disjoint hdisj.symm, ih hprev, Nat.card_Icc,
          show p + y ⟨k, hk⟩ - 1 + 1 - p = y ⟨k, hk⟩ by omega,
          filter_lt_succ hk, Finset.sum_insert (by simp), add_comm]
    · rw [parkingRun_succ_of_ge m y x (not_lt.mp hk)] at hrun; rw [ih hrun]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := i.2; have := not_lt.mp hk; omega

/-- Whenever the first `k` cars have positive lengths, `1 ≤ x i ≤ 1 + ∑_{j < i} y j`, and prefix
sum at most `m`, they park contiguously to fill `Finset.Icc 1 (∑_{i.1 < k} y i)`. -/
theorem parkingRun_eq_some_Icc_of_le_prefix_sum {n m k : ℕ} {y x : Fin n → ℕ} (hk : k ≤ n)
    (hcars : ∀ i : Fin n, i.1 < k →
      0 < y i ∧ 1 ≤ x i ∧ x i ≤ 1 + ∑ j ∈ Finset.univ.filter (· < i), y j)
    (hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), y i ≤ m) :
    parkingRun m y x k =
      some (Finset.Icc 1 (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), y i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < n := Nat.lt_of_succ_le hk
    have hsum_succ : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1), y i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), y i) + y ⟨k, hlt⟩ := by
      rw [filter_lt_succ hlt, Finset.sum_insert (by simp), add_comm]
    obtain ⟨hyk, hxk1, hxk2⟩ := hcars ⟨k, hlt⟩ (Nat.lt_succ_self k)
    change x ⟨k, hlt⟩ ≤ 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), y j at hxk2
    rw [hsum_succ] at hsum ⊢
    rw [parkingRun_succ_of_lt m y x hlt,
      ih (Nat.le_of_succ_le hk) (fun i hi ↦ hcars i (Nat.lt_succ_of_lt hi))
        ((Nat.le_add_right _ _).trans hsum)]
    exact parkingStep_Icc_eq_some hyk hxk1 (by omega) hsum

/-- Final outcome of running all `n` cars sequentially on a street of total length `∑ i, y i`. -/
@[expose]
def parkingOutcome {n : ℕ} (y x : Fin n → ℕ) : Option (Finset ℕ) := parkingRun (∑ i, y i) y x n

theorem parkingOutcome_def {n : ℕ} (y x : Fin n → ℕ) :
    parkingOutcome y x = parkingRun (∑ i, y i) y x n := by rfl

/-- Full-occupation theorem: for positive car lengths and preferences at least `1`, the parking
experiment succeeds iff the final occupied set is `Finset.Icc 1 (∑ i, y i)`. -/
theorem parkingOutcome_eq_some_iff {n : ℕ} {y x : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hx : ∀ i, 1 ≤ x i) :
    (parkingOutcome y x).isSome ↔ parkingOutcome y x = some (Finset.Icc 1 (∑ i, y i)) := by
  refine ⟨fun his ↦ ?_, fun heq ↦ by rw [heq]; rfl⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp his
  rw [hs, Option.some.injEq]; rw [parkingOutcome_def] at hs
  have hcard : s.card = ∑ i, y i := by
    rw [card_of_parkingRun_eq_some hy hs]
    exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  exact Finset.eq_of_subset_of_card_le (parkingRun_subset_Icc hx hs) (by simp [hcard])

/-! ### Parking assortments and classical parking function bridge -/

/-- A preference tuple `x : Fin n → ℕ` is a *parking assortment* for car length vector
`y : Fin n → ℕ` if every entry lies in `{1, …, ∑ j, y j}` and all `n` cars park sequentially. -/
def IsParkingAssortment {n : ℕ} (y x : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ x i ∧ x i ≤ ∑ j : Fin n, y j) ∧ (parkingOutcome y x).isSome

theorem isParkingAssortment_def {n : ℕ} (y x : Fin n → ℕ) :
    IsParkingAssortment y x =
      ((∀ i : Fin n, 1 ≤ x i ∧ x i ≤ ∑ j : Fin n, y j) ∧ (parkingOutcome y x).isSome) := by rfl
theorem isParkingAssortment_iff {n : ℕ} {y x : Fin n → ℕ} :
    IsParkingAssortment y x ↔
      (∀ i : Fin n, 1 ≤ x i ∧ x i ≤ ∑ j : Fin n, y j) ∧ (parkingOutcome y x).isSome := by rfl

/-- Computable decidability instance for `Combinatorics.IsParkingAssortment`. -/
instance instDecidableIsParkingAssortment {n : ℕ} (y x : Fin n → ℕ) :
    Decidable (IsParkingAssortment y x) :=
  decidable_of_iff
    ((∀ i : Fin n, 1 ≤ x i ∧ x i ≤ ∑ j : Fin n, y j) ∧ (parkingOutcome y x).isSome)
    isParkingAssortment_iff.symm

theorem IsParkingAssortment.one_le {n : ℕ} {y x : Fin n → ℕ}
    (hx : IsParkingAssortment y x) (i : Fin n) : 1 ≤ x i := (hx.1 i).1
theorem IsParkingAssortment.le_sum {n : ℕ} {y x : Fin n → ℕ}
    (hx : IsParkingAssortment y x) (i : Fin n) : x i ≤ ∑ j, y j := (hx.1 i).2
theorem IsParkingAssortment.parkingOutcome_eq_some {n : ℕ} {y x : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hx : IsParkingAssortment y x) :
    parkingOutcome y x = some (Finset.Icc 1 (∑ i, y i)) :=
  (parkingOutcome_eq_some_iff hy hx.one_le).mp hx.2

private theorem exists_parkedPositions_of_parkingRun_eq_some {n m k : ℕ} {y x : Fin n → ℕ}
    {s : Finset ℕ} (hy : ∀ i, 0 < y i) (hk : k ≤ n) (hrun : parkingRun m y x k = some s) :
    ∃ pos : Fin k → ℕ,
      (∀ l ≤ k, parkingRun m y x l = some ((Finset.univ.filter fun i : Fin k ↦ i.1 < l).biUnion
        fun i ↦ Finset.Icc (pos i) (pos i + y (Fin.castLE hk i) - 1))) ∧
      (∀ i : Fin k, x (Fin.castLE hk i) ≤ pos i) ∧
      (∀ i : Fin k, pos i + y (Fin.castLE hk i) - 1 ≤ m) ∧
      Pairwise (fun i j : Fin k ↦
        Disjoint (Finset.Icc (pos i) (pos i + y (Fin.castLE hk i) - 1))
          (Finset.Icc (pos j) (pos j + y (Fin.castLE hk j) - 1))) ∧
      ∀ (i : Fin k) (q : ℕ), x (Fin.castLE hk i) ≤ q → q < pos i →
        ¬ (q + y (Fin.castLE hk i) - 1 ≤ m ∧
          Disjoint (Finset.Icc q (q + y (Fin.castLE hk i) - 1))
            ((Finset.univ.filter (· < i)).biUnion fun j ↦
              Finset.Icc (pos j) (pos j + y (Fin.castLE hk j) - 1))) := by
  induction k generalizing s with
  | zero =>
    refine ⟨Fin.elim0, fun l hl ↦ ?_, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    obtain rfl := Nat.eq_zero_of_le_zero hl; simp
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    have hkle : k ≤ n := Nat.le_of_succ_le hk
    have hcast_last : Fin.castLE hk (Fin.last k) = ⟨k, hkn⟩ := Fin.ext (by simp)
    rw [parkingRun_succ_of_lt m y x hkn] at hrun
    cases hprev : parkingRun m y x k with
    | none => simp [hprev] at hrun
    | some s₀ =>
      rw [hprev] at hrun
      obtain ⟨pLast, hp1, hp2, hdisj, hmin, rfl⟩ :=
        (parkingStep_eq_some_iff (hy ⟨k, hkn⟩)).mp hrun
      obtain ⟨pos₀, hrun₀, hpos1, hpos2, hpair₀, hmin₀⟩ := ih hkle hprev
      have hs₀_eq : s₀ = Finset.univ.biUnion fun i : Fin k ↦
          Finset.Icc (pos₀ i) (pos₀ i + y (Fin.castLE hkle i) - 1) := by
        have h := hrun₀ k le_rfl; rw [hprev, Option.some.injEq] at h; simpa using h
      let pos' : Fin (k + 1) → ℕ := @Fin.snoc k (fun _ ↦ ℕ) pos₀ pLast
      have hpos'_last : pos' (Fin.last k) = pLast := Fin.snoc_last _ _
      have hpos'_cast : ∀ i : Fin k, pos' i.castSucc = pos₀ i := Fin.snoc_castSucc _ _
      have hbi_lt : ∀ r ≤ k,
          ((Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < r).biUnion fun j ↦
            Finset.Icc (pos' j) (pos' j + y (Fin.castLE hk j) - 1)) =
          ((Finset.univ.filter fun j : Fin k ↦ j.1 < r).biUnion fun j ↦
            Finset.Icc (pos₀ j) (pos₀ j + y (Fin.castLE hkle j) - 1)) := fun r hr ↦ by
        ext x'; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun ⟨j', hj', hx'⟩ ↦
          ⟨j'.castSucc, hj', by simpa [hpos'_cast, Fin.castLE_castSucc] using hx'⟩⟩
        rintro ⟨j, hjlt, hx'⟩; rcases eq_last_or_eq_castSucc j with rfl | ⟨j', rfl⟩
        · simp only [Fin.val_last] at hjlt; omega
        · exact ⟨j', hjlt, by simpa [hpos'_cast, Fin.castLE_castSucc] using hx'⟩
      refine ⟨pos', ?_, ?_, ?_, ?_, ?_⟩
      · intro l hl; rcases eq_or_lt_of_le hl with rfl | hlt
        · rw [parkingRun_succ_of_lt m y x hkn, hprev,
            (parkingStep_eq_some_iff (hy ⟨k, hkn⟩)).mpr ⟨pLast, hp1, hp2, hdisj, hmin, rfl⟩,
            Option.some.injEq, hs₀_eq]
          ext q; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rintro (⟨i, hq⟩ | hq)
            · exact ⟨i.castSucc, i.is_lt.trans (Nat.lt_succ_self k),
                by simpa [hpos'_cast, Fin.castLE_castSucc] using hq⟩
            · exact ⟨Fin.last k, Nat.lt_succ_self k, by simpa [hpos'_last, hcast_last] using hq⟩
          · rintro ⟨i, _, hq⟩; rcases eq_last_or_eq_castSucc i with rfl | ⟨i₀, rfl⟩
            · exact Or.inr (by simpa [hpos'_last, hcast_last] using hq)
            · exact Or.inl ⟨i₀, by simpa [hpos'_cast, Fin.castLE_castSucc] using hq⟩
        · have hle : l ≤ k := Nat.lt_succ_iff.mp hlt
          rw [hrun₀ l hle, Option.some.injEq, hbi_lt l hle]
      · intro i; rcases eq_last_or_eq_castSucc i with rfl | ⟨i₀, rfl⟩
        · simpa [hpos'_last, hcast_last] using hp1
        · simpa [hpos'_cast, Fin.castLE_castSucc] using hpos1 i₀
      · intro i; rcases eq_last_or_eq_castSucc i with rfl | ⟨i₀, rfl⟩
        · simpa [hpos'_last, hcast_last] using hp2
        · simpa [hpos'_cast, Fin.castLE_castSucc] using hpos2 i₀
      · intro i j hij; rcases eq_last_or_eq_castSucc i with rfl | ⟨i₀, rfl⟩
        · rcases eq_last_or_eq_castSucc j with rfl | ⟨j₀, rfl⟩
          · exact absurd rfl hij
          · rw [hs₀_eq, Finset.disjoint_biUnion_right] at hdisj
            simpa [hpos'_last, hpos'_cast, hcast_last, Fin.castLE_castSucc] using
              hdisj j₀ (Finset.mem_univ _)
        · rcases eq_last_or_eq_castSucc j with rfl | ⟨j₀, rfl⟩
          · rw [hs₀_eq, Finset.disjoint_biUnion_right] at hdisj
            simpa [hpos'_last, hpos'_cast, hcast_last, Fin.castLE_castSucc] using
              (hdisj i₀ (Finset.mem_univ _)).symm
          · simpa [hpos'_cast, Fin.castLE_castSucc] using
              hpair₀ (fun h ↦ hij (congrArg Fin.castSucc h))
      · intro i q hq1 hq2; rcases eq_last_or_eq_castSucc i with rfl | ⟨i₀, rfl⟩
        · rw [hcast_last] at hq1 ⊢; rw [hpos'_last] at hq2
          have hbi : ((Finset.univ.filter (· < Fin.last k)).biUnion fun j : Fin (k + 1) ↦
              Finset.Icc (pos' j) (pos' j + y (Fin.castLE hk j) - 1)) = s₀ := by
            change ((Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < k).biUnion _) = s₀
            rw [hbi_lt k le_rfl, hs₀_eq]; simp
          rw [hbi]; exact hmin q hq1 hq2
        · rw [Fin.castLE_castSucc] at hq1 ⊢; rw [hpos'_cast] at hq2
          change ¬ (_ ∧ Disjoint _
            ((Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < i₀.1).biUnion _))
          rw [hbi_lt i₀.1 (Nat.le_of_lt i₀.2)]; exact hmin₀ i₀ q hq1 hq2

/-- Per-car parked-position witness for a parking assortment: every car `i : Fin n` parks at a
spot `pos i ≥ x i` such that the intervals `[pos i, pos i + y i - 1]` are pairwise disjoint,
partition `Finset.Icc 1 (∑ j, y j)`, represent `Combinatorics.parkingRun` at every prefix `k ≤ n`,
and satisfy greedy minimality among valid disjoint intervals starting at or after `x i`. -/
theorem exists_parkedPositions_of_isParkingAssortment {n : ℕ} {y x : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hx : IsParkingAssortment y x) :
    ∃ pos : Fin n → ℕ,
      (∀ k ≤ n, parkingRun (∑ j, y j) y x k =
        some ((Finset.univ.filter fun i : Fin n ↦ i.1 < k).biUnion fun i ↦
          Finset.Icc (pos i) (pos i + y i - 1))) ∧
      (∀ i, x i ≤ pos i) ∧ (∀ i, pos i + y i - 1 ≤ ∑ j, y j) ∧
      Pairwise (fun i j ↦ Disjoint (Finset.Icc (pos i) (pos i + y i - 1))
        (Finset.Icc (pos j) (pos j + y j - 1))) ∧
      (Finset.univ.biUnion fun i ↦ Finset.Icc (pos i) (pos i + y i - 1)) =
        Finset.Icc 1 (∑ j, y j) ∧
      ∀ (i : Fin n) (q : ℕ), x i ≤ q → q < pos i →
        ¬ (q + y i - 1 ≤ ∑ j, y j ∧ Disjoint (Finset.Icc q (q + y i - 1))
          ((Finset.univ.filter (· < i)).biUnion fun j ↦
            Finset.Icc (pos j) (pos j + y j - 1))) := by
  have hout := hx.parkingOutcome_eq_some hy; rw [parkingOutcome_def] at hout
  obtain ⟨pos, hrun, hpos1, hpos2, hpair, hmin⟩ :=
    exists_parkedPositions_of_parkingRun_eq_some hy le_rfl hout
  have hcast : ∀ i : Fin n, Fin.castLE le_rfl i = i := fun _ ↦ rfl
  simp only [hcast] at hrun hpos1 hpos2 hpair hmin
  have hunion : (Finset.univ.biUnion fun i ↦ Finset.Icc (pos i) (pos i + y i - 1)) =
      Finset.Icc 1 (∑ j, y j) := by
    have hn := hrun n le_rfl; rw [hout, Option.some.injEq] at hn; simpa using hn.symm
  exact ⟨pos, hrun, hpos1, hpos2, hpair, hunion, hmin⟩

/-- The finset `\mathrm{PA}_n(y)` of all parking assortments for car length vector `y`. -/
@[expose]
def parkingAssortments {n : ℕ} (y : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 (∑ j : Fin n, y j)).filter (IsParkingAssortment y)

theorem parkingAssortments_def {n : ℕ} (y : Fin n → ℕ) :
    parkingAssortments y =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 (∑ j : Fin n, y j)).filter
        (IsParkingAssortment y) := by rfl

@[simp, grind =]
theorem mem_parkingAssortments {n : ℕ} {y x : Fin n → ℕ} :
    x ∈ parkingAssortments y ↔ IsParkingAssortment y x := by
  simp only [parkingAssortments_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  exact fun hx ↦ hx.1

/-- One-indexed shift of `z : Fin n → Fin n` is a unit-length parking assortment iff `z` is a
classical parking function (`Combinatorics.IsParkingFunction`). -/
theorem isParkingAssortment_ones_add_one_iff {n : ℕ} (z : Fin n → Fin n) :
    IsParkingAssortment (fun _ : Fin n ↦ 1) (fun i ↦ (z i).1 + 1) ↔ IsParkingFunction z := by
  let x : Fin n → ℕ := fun i ↦ (z i).1 + 1
  have hy1 : ∀ i : Fin n, 0 < (fun _ : Fin n ↦ 1) i := fun _ ↦ Nat.one_pos
  have hsum1 : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
  have hx_bnd : ∀ i : Fin n, 1 ≤ x i ∧ x i ≤ ∑ _ : Fin n, 1 := fun i ↦ by
    rw [hsum1]; exact ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt (z i).2⟩
  constructor
  · intro hx
    obtain ⟨pos, _, hle, _, _, hunion, _⟩ :=
      exists_parkedPositions_of_isParkingAssortment hy1 hx
    rw [hsum1] at hunion; rw [isParkingFunction_iff]; intro j
    have hcard_Icc : (Finset.Icc 1 (j.1 + 1)).card = j.1 + 1 := by simp
    rw [← hcard_Icc]
    have hsub : Finset.Icc 1 (j.1 + 1) ⊆
        (Finset.univ.filter fun i : Fin n ↦ z i ≤ j).image pos := by
      intro s hs
      have hs_all : s ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans (Nat.succ_le_of_lt j.2)⟩
      rw [← hunion, Finset.mem_biUnion] at hs_all
      obtain ⟨i, _, hi_mem⟩ := hs_all
      simp only [Nat.add_sub_cancel, Finset.Icc_self, Finset.mem_singleton] at hi_mem
      refine Finset.mem_image.mpr ⟨i, ?_, hi_mem.symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      have := hle i; have := (Finset.mem_Icc.mp hs).2; omega
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · intro hz; refine ⟨hx_bnd, ?_⟩; rw [parkingOutcome_def, hsum1]; by_contra hnot
    have hfail : ∃ k < n, ∃ s : Finset ℕ, parkingRun n (fun _ : Fin n ↦ 1) x k = some s ∧
        parkingRun n (fun _ : Fin n ↦ 1) x (k + 1) = none := by
      have haux : ∀ m ≤ n, ¬ (parkingRun n (fun _ : Fin n ↦ 1) x m).isSome →
          ∃ k < m, ∃ s, parkingRun n (fun _ : Fin n ↦ 1) x k = some s ∧
            parkingRun n (fun _ : Fin n ↦ 1) x (k + 1) = none := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          intro hm hnone
          by_cases hprev : (parkingRun n (fun _ : Fin n ↦ 1) x m).isSome
          · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hprev
            exact ⟨m, Nat.lt_succ_self m, s, hs, Option.not_isSome_iff_eq_none.mp hnone⟩
          · obtain ⟨k, hkm, s, hs, hks⟩ := ihm (Nat.le_of_succ_le hm) hprev
            exact ⟨k, Nat.lt_succ_of_lt hkm, s, hs, hks⟩
      exact haux n le_rfl hnot
    obtain ⟨k, hkn, s, hs, hnone⟩ := hfail
    rw [parkingRun_succ_of_lt n _ x hkn, hs] at hnone
    have hs_card : s.card = k := by
      rw [card_of_parkingRun_eq_some hy1 hs]
      have hfilt_card : (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card =
          (Finset.range k).card :=
        Finset.card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ⟨⟨r, (Finset.mem_range.mp hr).trans hkn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      simpa using hfilt_card
    have hrem_ne : (Finset.Icc 1 n \ s).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hcard_le := Finset.card_le_card hempty
      simp only [Nat.card_Icc, Nat.add_sub_cancel, hs_card] at hcard_le; omega
    set q := (Finset.Icc 1 n \ s).max' hrem_ne
    have hq_mem : q ∈ Finset.Icc 1 n \ s := Finset.max'_mem _ hrem_ne
    obtain ⟨hq_Icc, hq_not_s⟩ := Finset.mem_sdiff.mp hq_mem
    obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hq_Icc
    have hstep_not : ¬ (parkingStep n 1 (x ⟨k, hkn⟩) (some s)).isSome := by simp [hnone]
    rw [parkingStep_isSome_iff Nat.one_pos] at hstep_not; push Not at hstep_not
    have hq_lt_xk : q < x ⟨k, hkn⟩ := by
      by_contra hle; exact hstep_not q (not_lt.mp hle) (by omega) (by simpa using hq_not_s)
    have hq_lt_n : q < n := lt_of_lt_of_le hq_lt_xk ((hx_bnd ⟨k, hkn⟩).2.trans_eq hsum1)
    obtain ⟨pos, hrun_pos, _, _, _, hmin_pos⟩ :=
      exists_parkedPositions_of_parkingRun_eq_some hy1 (Nat.le_of_lt hkn) hs
    have hs_eq : s = Finset.univ.image pos := by
      have h := hrun_pos k le_rfl; rw [hs, Option.some.injEq] at h; rw [h]; ext r; simp [eq_comm]
    have hgt_of_pos : ∀ i : Fin k, q < pos i → q < x (Fin.castLE (Nat.le_of_lt hkn) i) := by
      intro i hq_pos; by_contra hle
      refine hmin_pos i q (not_lt.mp hle) hq_pos ⟨by omega, ?_⟩
      simp only [Nat.add_sub_cancel, Finset.Icc_self, Finset.disjoint_singleton_left,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rintro ⟨j, _, hqj⟩
      exact hq_not_s (hqj ▸ hs_eq ▸ Finset.mem_image_of_mem pos (Finset.mem_univ j))
    have htail_sub : Finset.Icc (q + 1) n ⊆
        (Finset.univ.filter fun i : Fin k ↦ q < pos i).image pos := by
      intro r hr; obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
      have hr_s : r ∈ s := by
        by_contra hr_not
        exact not_le_of_gt hr1 (Finset.le_max' _ r
          (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hrn⟩, hr_not⟩))
      rw [hs_eq, Finset.mem_image] at hr_s; obtain ⟨i, _, rfl⟩ := hr_s
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩, rfl⟩
    have hcard_tail : n - q ≤ (Finset.univ.filter fun i : Fin k ↦ q < pos i).card := by
      have hc1 : (Finset.Icc (q + 1) n).card = n - q := by rw [Nat.card_Icc]; omega
      exact hc1 ▸ (Finset.card_le_card htail_sub).trans Finset.card_image_le
    have hcard_gt : n - q + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ q < x i).card := by
      let emb : Fin k ↪ Fin n := ⟨Fin.castLE (Nat.le_of_lt hkn), Fin.castLE_injective _⟩
      have hsub_gt : insert (⟨k, hkn⟩ : Fin n)
          ((Finset.univ.filter fun i : Fin k ↦ q < pos i).map emb) ⊆
          Finset.univ.filter fun i : Fin n ↦ q < x i := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi ⊢
        rcases hi with rfl | ⟨i₀, hi₀, rfl⟩
        · exact hq_lt_xk
        · exact hgt_of_pos i₀ hi₀
      have hnot_in : (⟨k, hkn⟩ : Fin n) ∉
          (Finset.univ.filter fun i : Fin k ↦ q < pos i).map emb := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and, emb, Fin.ext_iff]
        exact fun i₀ _ ↦ ne_of_lt i₀.2
      have hc_ins := Finset.card_le_card hsub_gt
      rw [Finset.card_insert_of_notMem hnot_in, Finset.card_map] at hc_ins; omega
    let jq : Fin n := ⟨q - 1, by omega⟩
    rw [isParkingFunction_iff] at hz; have hjq := hz jq
    have hpart : (Finset.univ.filter fun i : Fin n ↦ z i ≤ jq).card +
        (Finset.univ.filter fun i : Fin n ↦ q < x i).card = n := by
      have heq_not : (Finset.univ.filter fun i : Fin n ↦ q < x i) =
          Finset.univ.filter fun i : Fin n ↦ ¬ z i ≤ jq := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, jq, x]; omega
      rw [heq_not, Finset.card_filter_add_card_filter_not]; simp
    have hjq_val : jq.1 + 1 = q := by dsimp [jq]; omega
    omega

/-- Unit-length bridge: a tuple `x : Fin n → ℕ` is a parking assortment for `(1, …, 1)` iff it is
the `+ 1` shift of a zero-indexed parking function `z : Fin n → Fin n`. -/
theorem isParkingAssortment_ones_iff {n : ℕ} {x : Fin n → ℕ} :
    IsParkingAssortment (fun _ : Fin n ↦ 1) x ↔
      ∃ z : Fin n → Fin n, (∀ i, x i = (z i).1 + 1) ∧ IsParkingFunction z := by
  constructor
  · intro hx
    have hsum1 : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
    let z : Fin n → Fin n := fun i ↦ ⟨x i - 1, by have h := hx.1 i; rw [hsum1] at h; omega⟩
    have hxz : x = fun i ↦ (z i).1 + 1 := by ext i; have := (hx.1 i).1; dsimp [z]; omega
    exact ⟨z, fun i ↦ congrFun hxz i, (isParkingAssortment_ones_add_one_iff z).mp (hxz ▸ hx)⟩
  · rintro ⟨z, hxz, hz⟩; rwa [funext hxz, isParkingAssortment_ones_add_one_iff]

/-- Canonical equivalence between unit-length parking assortments
`parkingAssortments (fun _ : Fin n ↦ 1)` (`1`-indexed) and classical parking functions
`parkingFunctions n` (`0`-indexed). -/
@[expose]
def parkingAssortmentsOnesEquiv (n : ℕ) :
    parkingAssortments (fun _ : Fin n ↦ 1) ≃ parkingFunctions n where
  toFun x :=
    ⟨fun i ↦ ⟨x.1 i - 1, by
        have h := (mem_parkingAssortments.mp x.2).1 i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at h; omega⟩,
      by
        rw [mem_parkingFunctions, ← isParkingAssortment_ones_add_one_iff]
        have hx := mem_parkingAssortments.mp x.2
        have heq : (fun i : Fin n ↦ x.1 i - 1 + 1) = x.1 := by ext i; have := (hx.1 i).1; omega
        simpa [heq] using hx⟩
  invFun z := ⟨fun i ↦ (z.1 i).1 + 1, mem_parkingAssortments.mpr
    ((isParkingAssortment_ones_add_one_iff z.1).mpr (mem_parkingFunctions.mp z.2))⟩
  left_inv x := by ext i; have := ((mem_parkingAssortments.mp x.2).1 i).1; dsimp; omega
  right_inv z := by ext i; simp

@[simp, grind =]
theorem parkingAssortmentsOnesEquiv_apply_coe {n : ℕ}
    (x : parkingAssortments (fun _ : Fin n ↦ 1)) (i : Fin n) :
    ((parkingAssortmentsOnesEquiv n x : Fin n → Fin n) i).1 = x.1 i - 1 := by rfl

@[simp, grind =]
theorem parkingAssortmentsOnesEquiv_symm_apply_coe {n : ℕ}
    (z : parkingFunctions n) (i : Fin n) :
    ((parkingAssortmentsOnesEquiv n).symm z : Fin n → ℕ) i = (z.1 i).1 + 1 := by rfl

/-- Konheim–Weiss count transferred to unit-length parking assortments:
`#(parkingAssortments (fun _ : Fin n ↦ 1)) = (n + 1) ^ (n - 1)`. -/
theorem card_parkingAssortments_ones (n : ℕ) :
    (parkingAssortments (fun _ : Fin n ↦ 1)).card = (n + 1) ^ (n - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (parkingAssortmentsOnesEquiv n), Fintype.card_coe,
    card_parkingFunctions]

/-! ### Permutation invariance, degree, characteristic, minimal invariance, and solution sets -/

/-- A preference tuple `x : Fin n → ℕ` is a *(permutation) invariant parking assortment* for `y`
if every coordinate permutation `x ∘ σ` (`σ : Equiv.Perm (Fin n)`) is a parking assortment for
`y`. -/
def IsInvariantParkingAssortment {n : ℕ} (y x : Fin n → ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), IsParkingAssortment y (x ∘ σ)

theorem isInvariantParkingAssortment_def {n : ℕ} (y x : Fin n → ℕ) :
    IsInvariantParkingAssortment y x =
      ∀ σ : Equiv.Perm (Fin n), IsParkingAssortment y (x ∘ σ) := by rfl
theorem isInvariantParkingAssortment_iff {n : ℕ} {y x : Fin n → ℕ} :
    IsInvariantParkingAssortment y x ↔
      ∀ σ : Equiv.Perm (Fin n), IsParkingAssortment y (x ∘ σ) := by rfl

/-- Computable decidability instance for `Combinatorics.IsInvariantParkingAssortment`. -/
instance instDecidableIsInvariantParkingAssortment {n : ℕ} (y x : Fin n → ℕ) :
    Decidable (IsInvariantParkingAssortment y x) :=
  decidable_of_iff (∀ σ : Equiv.Perm (Fin n), IsParkingAssortment y (x ∘ σ))
    isInvariantParkingAssortment_iff.symm

@[simp, grind =]
theorem isInvariantParkingAssortment_comp_equiv {n : ℕ} (y x : Fin n → ℕ)
    (τ : Equiv.Perm (Fin n)) :
    IsInvariantParkingAssortment y (x ∘ τ) ↔ IsInvariantParkingAssortment y x := by
  simp only [isInvariantParkingAssortment_iff, Function.comp_assoc]
  exact ⟨fun h σ ↦ by simpa [← Function.comp_assoc] using h (τ.symm * σ), fun h σ ↦ h (τ * σ)⟩

/-- Every invariant parking assortment for `y` is in particular a parking assortment for `y`. -/
theorem IsInvariantParkingAssortment.isParkingAssortment {n : ℕ} {y x : Fin n → ℕ}
    (hx : IsInvariantParkingAssortment y x) : IsParkingAssortment y x := by simpa using hx 1

/-- `(1, …, 1)` is a parking assortment for every positive car length vector `y`. -/
theorem isParkingAssortment_const_one {n : ℕ} {y : Fin n → ℕ} (hy : ∀ i, 0 < y i) :
    IsParkingAssortment y (fun _ ↦ 1) := by
  refine ⟨fun i ↦ ⟨le_rfl, Nat.succ_le_of_lt (lt_of_lt_of_le (hy i)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))⟩, ?_⟩
  rw [parkingOutcome_def, parkingRun_eq_some_Icc_of_le_prefix_sum le_rfl
    (fun i _ ↦ ⟨hy i, le_rfl, Nat.le_add_right 1 _⟩)
    (Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _)]
  rfl

/-- `(1, …, 1)` is an invariant parking assortment for every positive car length vector `y`. -/
theorem isInvariantParkingAssortment_const_one {n : ℕ} {y : Fin n → ℕ} (hy : ∀ i, 0 < y i) :
    IsInvariantParkingAssortment y (fun _ ↦ 1) := fun _ ↦ isParkingAssortment_const_one hy

/-- The finset `\mathrm{PA}^{\mathrm{inv}}_n(y)` of permutation-invariant parking assortments for
`y`. -/
@[expose]
def invariantParkingAssortments {n : ℕ} (y : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (parkingAssortments y).filter (IsInvariantParkingAssortment y)

theorem invariantParkingAssortments_def {n : ℕ} (y : Fin n → ℕ) :
    invariantParkingAssortments y =
      (parkingAssortments y).filter (IsInvariantParkingAssortment y) := by rfl

@[simp, grind =]
theorem mem_invariantParkingAssortments {n : ℕ} {y x : Fin n → ℕ} :
    x ∈ invariantParkingAssortments y ↔ IsInvariantParkingAssortment y x := by
  simp only [invariantParkingAssortments_def, Finset.mem_filter, mem_parkingAssortments,
    and_iff_right_iff_imp]
  exact IsInvariantParkingAssortment.isParkingAssortment

/-- `\mathrm{PA}^{\mathrm{inv}}_n(y)` is nonempty whenever all car lengths are positive. -/
theorem invariantParkingAssortments_nonempty {n : ℕ} {y : Fin n → ℕ} (hy : ∀ i, 0 < y i) :
    (invariantParkingAssortments y).Nonempty :=
  ⟨fun _ ↦ 1, mem_invariantParkingAssortments.mpr (isInvariantParkingAssortment_const_one hy)⟩

/-- The finset `\mathrm{PA}^{\mathrm{inv},\uparrow}_n(y)` of nondecreasing permutation-invariant
parking assortments for `y`. -/
@[expose]
def nondecInvariantParkingAssortments {n : ℕ} (y : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (invariantParkingAssortments y).filter Monotone

theorem nondecInvariantParkingAssortments_def {n : ℕ} (y : Fin n → ℕ) :
    nondecInvariantParkingAssortments y = (invariantParkingAssortments y).filter Monotone := by rfl

@[simp, grind =]
theorem mem_nondecInvariantParkingAssortments {n : ℕ} {y x : Fin n → ℕ} :
    x ∈ nondecInvariantParkingAssortments y ↔ IsInvariantParkingAssortment y x ∧ Monotone x := by
  simp [nondecInvariantParkingAssortments_def]

/-- `\mathrm{PA}^{\mathrm{inv},\uparrow}_n(y)` is nonempty whenever all car lengths are positive. -/
theorem nondecInvariantParkingAssortments_nonempty {n : ℕ} {y : Fin n → ℕ} (hy : ∀ i, 0 < y i) :
    (nondecInvariantParkingAssortments y).Nonempty :=
  ⟨fun _ ↦ 1, mem_nondecInvariantParkingAssortments.mpr
    ⟨isInvariantParkingAssortment_const_one hy, monotone_const⟩⟩

/-- Sorting any invariant parking assortment yields a nondecreasing invariant parking assortment. -/
theorem comp_sort_mem_nondecInvariantParkingAssortments {n : ℕ} {y x : Fin n → ℕ}
    (hx : IsInvariantParkingAssortment y x) :
    x ∘ Tuple.sort x ∈ nondecInvariantParkingAssortments y :=
  mem_nondecInvariantParkingAssortments.mpr
    ⟨(isInvariantParkingAssortment_comp_equiv y x (Tuple.sort x)).mpr hx, Tuple.monotone_sort x⟩

/-- The *degree* `\deg(x)` of `x : Fin n → ℕ`, counting entries not equal to `1`. -/
@[expose]
def parkingDegree {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i ≠ 1).card

theorem parkingDegree_def {n : ℕ} (x : Fin n → ℕ) :
    parkingDegree x = (Finset.univ.filter fun i : Fin n ↦ x i ≠ 1).card := by rfl

@[simp, grind =]
theorem parkingDegree_comp_equiv {n : ℕ} (x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    parkingDegree (x ∘ σ) = parkingDegree x := by
  simp only [parkingDegree_def, Function.comp_apply]
  exact Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ σ.injective h) (fun i hi ↦ ⟨σ.symm i, by simpa using hi, by simp⟩)

@[simp]
theorem parkingDegree_const_one (n : ℕ) : parkingDegree (fun _ : Fin n ↦ 1) = 0 := by
  simp [parkingDegree_def]

/-- `Combinatorics.parkingDegree x = 0` iff `x` is the all-ones vector. -/
theorem parkingDegree_eq_zero_iff {n : ℕ} {x : Fin n → ℕ} :
    parkingDegree x = 0 ↔ x = fun _ ↦ 1 := by
  simp [parkingDegree_def, Finset.filter_eq_empty_iff, funext_iff]

/-- Every parking assortment for `0 < n` cars of positive lengths has at least one `1` entry. -/
theorem exists_eq_one_of_isParkingAssortment {n : ℕ} {y x : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) (hx : IsParkingAssortment y x) :
    ∃ i, x i = 1 := by
  obtain ⟨pos, _, hle, _, _, hunion, _⟩ := exists_parkedPositions_of_isParkingAssortment hy hx
  let i₀ : Fin n := ⟨0, hn⟩
  have h1_mem : 1 ∈ Finset.Icc 1 (∑ j, y j) := Finset.mem_Icc.mpr
    ⟨le_rfl, Nat.succ_le_of_lt (lt_of_lt_of_le (hy i₀)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)))⟩
  rw [← hunion, Finset.mem_biUnion] at h1_mem
  obtain ⟨i, _, hi⟩ := h1_mem
  have := (Finset.mem_Icc.mp hi).1; have := hx.one_le i; have := hle i; exact ⟨i, by omega⟩

/-- Every parking assortment for positive car lengths has degree at most `n - 1`. -/
theorem parkingDegree_le_pred {n : ℕ} {y x : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hx : IsParkingAssortment y x) : parkingDegree x ≤ n - 1 := by
  by_cases hn : 0 < n
  · obtain ⟨i₀, hi₀⟩ := exists_eq_one_of_isParkingAssortment hn hy hx
    rw [parkingDegree_def]
    have hsub : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 1) ⊆ Finset.univ.erase i₀ := fun i hi ↦
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hi).2 (h ▸ hi₀), Finset.mem_univ i⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  · obtain rfl := Nat.eq_zero_of_not_pos hn; simp [parkingDegree_def]

/-- The *characteristic* `\chi(y)` of `y : Fin n → ℕ`, the maximum degree across
`\mathrm{PA}^{\mathrm{inv}}_n(y)`. -/
@[expose]
def parkingChar {n : ℕ} (y : Fin n → ℕ) : ℕ := (invariantParkingAssortments y).sup parkingDegree

theorem parkingChar_def {n : ℕ} (y : Fin n → ℕ) :
    parkingChar y = (invariantParkingAssortments y).sup parkingDegree := by rfl

/-- Every invariant parking assortment for `y` has degree at most `Combinatorics.parkingChar y`. -/
theorem parkingDegree_le_parkingChar {n : ℕ} {y x : Fin n → ℕ}
    (hx : IsInvariantParkingAssortment y x) : parkingDegree x ≤ parkingChar y :=
  Finset.le_sup (f := parkingDegree) (mem_invariantParkingAssortments.mpr hx)

/-- For positive car lengths `y`, some `z ∈ invariantParkingAssortments y` attains
`Combinatorics.parkingChar y`. -/
theorem exists_mem_invariantParkingAssortments_parkingDegree_eq {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) : ∃ z ∈ invariantParkingAssortments y, parkingDegree z = parkingChar y := by
  obtain ⟨z, hz, heq⟩ :=
    Finset.exists_mem_eq_sup _ (invariantParkingAssortments_nonempty hy) parkingDegree
  exact ⟨z, hz, heq.symm⟩

/-- The characteristic of any positive car length vector `y : Fin n → ℕ` is at most `n - 1`. -/
theorem parkingChar_le_pred {n : ℕ} {y : Fin n → ℕ} (hy : ∀ i, 0 < y i) :
    parkingChar y ≤ n - 1 :=
  Finset.sup_le fun _ hx ↦
    parkingDegree_le_pred hy (mem_invariantParkingAssortments.mp hx).isParkingAssortment

/-- A car length vector `y : Fin n → ℕ` is *minimally invariant* if `(1, …, 1)` is its unique
permutation-invariant parking assortment. -/
def IsMinimallyInvariant {n : ℕ} (y : Fin n → ℕ) : Prop :=
  invariantParkingAssortments y = {fun _ ↦ 1}

theorem isMinimallyInvariant_def {n : ℕ} (y : Fin n → ℕ) :
    IsMinimallyInvariant y = (invariantParkingAssortments y = {fun _ ↦ 1}) := by rfl
theorem isMinimallyInvariant_iff {n : ℕ} {y : Fin n → ℕ} :
    IsMinimallyInvariant y ↔ invariantParkingAssortments y = {fun _ ↦ 1} := by rfl

/-- For positive car lengths `y`, `Combinatorics.parkingChar y = 0` iff `y` is minimally
invariant. -/
theorem parkingChar_eq_zero_iff_isMinimallyInvariant {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) : parkingChar y = 0 ↔ IsMinimallyInvariant y := by
  rw [isMinimallyInvariant_iff]
  refine ⟨fun h0 ↦ ?_, fun hmin ↦ by
    rw [parkingChar_def, hmin, Finset.sup_singleton, parkingDegree_const_one]⟩
  ext x; simp only [mem_invariantParkingAssortments, Finset.mem_singleton]
  exact ⟨fun hx ↦ parkingDegree_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero ((parkingDegree_le_parkingChar hx).trans_eq h0)),
    fun h ↦ h ▸ isInvariantParkingAssortment_const_one hy⟩

/-- The preference tuple `(1, …, 1, w)` on `Fin n` with `w` in its last position. -/
@[expose]
def singleNonOnePref (n w : ℕ) : Fin n → ℕ := fun i ↦ if i.1 + 1 = n then w else 1

theorem singleNonOnePref_def (n w : ℕ) :
    singleNonOnePref n w = fun i ↦ if i.1 + 1 = n then w else 1 := by rfl
@[grind =]
theorem singleNonOnePref_apply (n w : ℕ) (i : Fin n) :
    singleNonOnePref n w i = if i.1 + 1 = n then w else 1 := by rfl
@[simp]
theorem singleNonOnePref_one (n : ℕ) : singleNonOnePref n 1 = fun _ ↦ 1 := by
  ext i; simp [singleNonOnePref_apply]
@[simp]
theorem singleNonOnePref_last (n w : ℕ) : singleNonOnePref (n + 1) w (Fin.last n) = w := by
  simp [singleNonOnePref_apply]
@[simp]
theorem singleNonOnePref_castSucc (n w : ℕ) (i : Fin n) :
    singleNonOnePref (n + 1) w i.castSucc = 1 := by
  simp only [singleNonOnePref_apply, Fin.val_castSucc, ite_eq_right_iff]; omega

/-- `Combinatorics.singleNonOnePref n w` is nondecreasing whenever `1 ≤ w`. -/
theorem monotone_singleNonOnePref {n w : ℕ} (hw : 1 ≤ w) : Monotone (singleNonOnePref n w) := by
  intro i j hij; simp only [singleNonOnePref_apply]; split_ifs with hi hj
  · exact le_rfl
  · have := j.2; have : i.1 ≤ j.1 := hij; omega
  · exact hw
  · exact le_rfl

/-- The *invariant solution set* `\mathcal{W}(y)` of preferences `w` with `(1^{n-1}, w)`
permutation invariant for `y`. -/
@[expose]
def invariantSolutions {n : ℕ} (y : Fin n → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (∑ i, y i)).filter fun w ↦ IsInvariantParkingAssortment y (singleNonOnePref n w)

theorem invariantSolutions_def {n : ℕ} (y : Fin n → ℕ) :
    invariantSolutions y =
      (Finset.Icc 1 (∑ i, y i)).filter fun w ↦
        IsInvariantParkingAssortment y (singleNonOnePref n w) := by rfl

@[simp, grind =]
theorem mem_invariantSolutions {n w : ℕ} {y : Fin n → ℕ} (hn : 0 < n) :
    w ∈ invariantSolutions y ↔ IsInvariantParkingAssortment y (singleNonOnePref n w) := by
  simp only [invariantSolutions_def, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hinv; let iLast : Fin n := ⟨n - 1, by omega⟩
  have heq : iLast.1 + 1 = n := by dsimp [iLast]; omega
  have hval : singleNonOnePref n w iLast = w := by simp [singleNonOnePref_apply, heq]
  have hbnd := hinv.isParkingAssortment.1 iLast; rwa [hval] at hbnd

/-- Spot `1` belongs to `Combinatorics.invariantSolutions y` for `0 < n` and positive `y`. -/
theorem one_mem_invariantSolutions {n : ℕ} {y : Fin n → ℕ} (hn : 0 < n) (hy : ∀ i, 0 < y i) :
    1 ∈ invariantSolutions y := by
  rw [mem_invariantSolutions hn, singleNonOnePref_one]
  exact isInvariantParkingAssortment_const_one hy

/-! ### Tuple list operations -/

/-- Deletion `v_{\widehat{i}}` of coordinate `i` from `v : Fin (n + 1) → ℕ`. -/
@[expose]
def tupleRemove {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → ℕ) : Fin n → ℕ := v ∘ i.succAbove

theorem tupleRemove_def {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → ℕ) :
    tupleRemove i v = v ∘ i.succAbove := by rfl
@[simp, grind =]
theorem tupleRemove_apply {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → ℕ) (j : Fin n) :
    tupleRemove i v j = v (i.succAbove j) := by rfl
@[simp]
theorem tupleRemove_last {n : ℕ} (v : Fin (n + 1) → ℕ) :
    tupleRemove (Fin.last n) v = Fin.init v := by ext j; simp [Fin.init]

/-- Prefix restriction `v_{\vert_k}` of `v : Fin n → ℕ` to its first `k` coordinates (`k ≤ n`). -/
@[expose]
def tuplePrefix {k n : ℕ} (h : k ≤ n) (v : Fin n → ℕ) : Fin k → ℕ := fun i ↦ v (Fin.castLE h i)

theorem tuplePrefix_def {k n : ℕ} (h : k ≤ n) (v : Fin n → ℕ) :
    tuplePrefix h v = fun i ↦ v (Fin.castLE h i) := by rfl
@[simp, grind =]
theorem tuplePrefix_apply {k n : ℕ} (h : k ≤ n) (v : Fin n → ℕ) (i : Fin k) :
    tuplePrefix h v i = v (Fin.castLE h i) := by rfl
@[simp]
theorem tuplePrefix_rfl {n : ℕ} (v : Fin n → ℕ) : tuplePrefix le_rfl v = v := by rfl

/-- Concatenation `(1^m, w) : Fin (m + d) → ℕ` prepending `m` ones to `w : Fin d → ℕ`. -/
@[expose]
def onesAppend {d : ℕ} (m : ℕ) (w : Fin d → ℕ) : Fin (m + d) → ℕ :=
  Fin.append (fun _ : Fin m ↦ 1) w

theorem onesAppend_def {d : ℕ} (m : ℕ) (w : Fin d → ℕ) :
    onesAppend m w = Fin.append (fun _ : Fin m ↦ 1) w := by rfl
@[simp, grind =]
theorem onesAppend_left {d : ℕ} (m : ℕ) (w : Fin d → ℕ) (i : Fin m) :
    onesAppend m w (Fin.castAdd d i) = 1 := by simp [onesAppend_def]
@[simp, grind =]
theorem onesAppend_right {d : ℕ} (m : ℕ) (w : Fin d → ℕ) (i : Fin d) :
    onesAppend m w (Fin.natAdd m i) = w i := by simp [onesAppend_def]

/-- Evaluating `Combinatorics.onesAppend m w` at `i.1 < m` yields `1`. -/
theorem onesAppend_apply_lt {d : ℕ} (m : ℕ) (w : Fin d → ℕ) {i : Fin (m + d)} (hi : i.1 < m) :
    onesAppend m w i = 1 := by
  rw [show i = Fin.castAdd d ⟨i.1, hi⟩ from Fin.ext rfl, onesAppend_left]

/-- Evaluating `Combinatorics.onesAppend m w` at `m ≤ i.1` yields `w ⟨i.1 - m, _⟩`. -/
theorem onesAppend_apply_ge {d : ℕ} (m : ℕ) (w : Fin d → ℕ) {i : Fin (m + d)} (hi : m ≤ i.1) :
    onesAppend m w i = w ⟨i.1 - m, by omega⟩ := by
  let j : Fin d := ⟨i.1 - m, by omega⟩
  change onesAppend m w i = w j
  rw [show i = Fin.natAdd m j from Fin.ext (by dsimp [j]; omega), onesAppend_right]

/-- Prepending `m` ones leaves `Combinatorics.parkingDegree` unchanged. -/
@[simp, grind =]
theorem parkingDegree_onesAppend {d : ℕ} (m : ℕ) (w : Fin d → ℕ) :
    parkingDegree (onesAppend m w) = parkingDegree w := by
  simp only [parkingDegree_def]
  have hge_of_ne : ∀ i : Fin (m + d), onesAppend m w i ≠ 1 → m ≤ i.1 := fun i hi ↦ by
    by_contra hlt; exact hi (onesAppend_apply_lt m w (not_le.mp hlt))
  refine Finset.card_bij
    (fun i hi ↦ ⟨i.1 - m, by have := hge_of_ne i (Finset.mem_filter.mp hi).2; omega⟩)
    (fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      rw [onesAppend_apply_ge m w (hge_of_ne i hi')] at hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have := hge_of_ne i₁ (Finset.mem_filter.mp hi₁).2
      have := hge_of_ne i₂ (Finset.mem_filter.mp hi₂).2
      have hval := congrArg Fin.val h; dsimp at hval; exact Fin.ext (by omega))
    (fun j hj ↦ ⟨Fin.natAdd m j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
      Fin.ext (by simp)⟩)

/-! ### Fundamental structural lemmas -/

/-- Characterization of nondecreasing parking assortments: a monotone preference tuple
`x : Fin n → ℕ` with entries in `{1, …, ∑ j, y j}` is a parking assortment for positive car
lengths `y` iff `x i ≤ 1 + ∑_{j < i} y j` for every `i : Fin n`. -/
theorem isParkingAssortment_of_monotone_iff {n : ℕ} {y x : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hx_bnd : ∀ i, 1 ≤ x i ∧ x i ≤ ∑ j, y j) (hx_mono : Monotone x) :
    IsParkingAssortment y x ↔ ∀ i : Fin n, x i ≤ 1 + ∑ j ∈ Finset.univ.filter (· < i), y j := by
  constructor
  · intro hx i; set S := ∑ j ∈ Finset.univ.filter (· < i), y j; by_contra hgt
    obtain ⟨pos, _, hle, _, _, hunion, _⟩ := exists_parkedPositions_of_isParkingAssortment hy hx
    let T : Finset ℕ := Finset.Icc 1 (x i - 1)
    have hT_sub : T ⊆ (Finset.univ.filter (· < i)).biUnion fun j ↦
        Finset.Icc (pos j) (pos j + y j - 1) := by
      intro q hq; obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
      have hq_all : q ∈ Finset.Icc 1 (∑ j, y j) :=
        Finset.mem_Icc.mpr ⟨hq1, hq2.trans ((Nat.sub_le _ _).trans (hx_bnd i).2)⟩
      rw [← hunion, Finset.mem_biUnion] at hq_all; obtain ⟨j, _, hj⟩ := hq_all
      have hji : j < i := by
        by_contra hge
        have := (hx_mono (not_lt.mp hge)).trans (hle j); have := (Finset.mem_Icc.mp hj).1; omega
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hj⟩
    have hcard_T : T.card = x i - 1 := by simp [T]
    have hcard_bi : ((Finset.univ.filter (· < i)).biUnion fun j ↦
        Finset.Icc (pos j) (pos j + y j - 1)).card ≤ S :=
      Finset.card_biUnion_le.trans
        (Finset.sum_congr rfl fun j _ ↦ by have := hy j; rw [Nat.card_Icc]; omega).le
    have := Finset.card_le_card hT_sub; omega
  · intro hle; refine ⟨hx_bnd, ?_⟩
    rw [parkingOutcome_def, parkingRun_eq_some_Icc_of_le_prefix_sum le_rfl
      (fun i _ ↦ ⟨hy i, (hx_bnd i).1, hle i⟩)
      (Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _)]
    rfl

/-- Prefix simulation: if `(tuplePrefix hk y, tuplePrefix hk x)` is a parking assortment
(`k ≤ n`, positive car lengths), then after `k` steps of the full parking experiment on street
`∑ i, y i`, the first `k` cars occupy `Finset.Icc 1 (∑_{i.1 < k} y i)`. -/
theorem parkingRun_eq_some_of_isParkingAssortment_tuplePrefix {n k : ℕ} {y x : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hk : k ≤ n)
    (hpref : IsParkingAssortment (tuplePrefix hk y) (tuplePrefix hk x)) :
    parkingRun (∑ i, y i) y x k =
      some (Finset.Icc 1 (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), y i)) := by
  let y' := tuplePrefix hk y; let x' := tuplePrefix hk x
  have hy' : ∀ i : Fin k, 0 < y' i := fun i ↦ hy (Fin.castLE hk i)
  have hsum_eq : (∑ i : Fin k, y' i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), y i :=
    Finset.sum_bij (fun i _ ↦ Fin.castLE hk i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hm_le : (∑ i : Fin k, y' i) ≤ ∑ i : Fin n, y i :=
    hsum_eq ▸ Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
  have hout : parkingRun (∑ i : Fin k, y' i) y' x' k = some (Finset.Icc 1 (∑ i : Fin k, y' i)) :=
    parkingOutcome_def y' x' ▸ hpref.parkingOutcome_eq_some hy'
  have hsim : ∀ j ≤ k, ∀ s, parkingRun (∑ i : Fin k, y' i) y' x' j = some s →
      parkingRun (∑ i : Fin n, y i) y x j = some s := by
    intro j; induction j with
    | zero => intro _ s hs; simpa using hs
    | succ j ihj =>
      intro hjk s hs; have hj_lt_k : j < k := Nat.lt_of_succ_le hjk
      rw [parkingRun_succ_of_lt _ y' x' hj_lt_k] at hs
      cases hprev : parkingRun (∑ i : Fin k, y' i) y' x' j with
      | none => simp [hprev] at hs
      | some s₀ =>
        rw [hprev] at hs
        rw [parkingRun_succ_of_lt _ y x (lt_of_lt_of_le hj_lt_k hk),
          ihj (Nat.le_of_succ_le hjk) s₀ hprev]
        exact parkingStep_eq_some_of_le hm_le hs
  exact hsum_eq ▸ hsim k le_rfl _ hout

/-- Extension characterization: given a parking assortment `x` for positive car lengths `y`,
appending a car of positive length `yLast` with preference `xLast ≥ 1` yields a parking
assortment for `Fin.snoc y yLast` iff `xLast ≤ 1 + ∑ j, y j`. -/
theorem isParkingAssortment_snoc_iff {n : ℕ} {y x : Fin n → ℕ} {yLast xLast : ℕ}
    (hy : ∀ i, 0 < y i) (hyLast : 0 < yLast) (hx : IsParkingAssortment y x)
    (hxLast : 1 ≤ xLast) :
    IsParkingAssortment (Fin.snoc y yLast) (Fin.snoc x xLast) ↔ xLast ≤ 1 + ∑ j, y j := by
  let yP : Fin (n + 1) → ℕ := @Fin.snoc n (fun _ ↦ ℕ) y yLast
  let xP : Fin (n + 1) → ℕ := @Fin.snoc n (fun _ ↦ ℕ) x xLast
  have hyP : ∀ i : Fin (n + 1), 0 < yP i := by
    intro i; rcases eq_last_or_eq_castSucc i with rfl | ⟨i₀, rfl⟩
    · simpa [yP] using hyLast
    · simpa [yP] using hy i₀
  have hsumP : (∑ i : Fin (n + 1), yP i) = (∑ j : Fin n, y j) + yLast := by
    rw [Fin.sum_univ_castSucc]; simp [yP]
  have hpref : IsParkingAssortment (tuplePrefix (Nat.le_succ n) yP)
      (tuplePrefix (Nat.le_succ n) xP) := by
    have hy_eq : tuplePrefix (Nat.le_succ n) yP = y := by
      ext i; change yP i.castSucc = y i; simp [yP]
    have hx_eq : tuplePrefix (Nat.le_succ n) xP = x := by
      ext i; change xP i.castSucc = x i; simp [xP]
    rwa [hy_eq, hx_eq]
  have hrun_n : parkingRun (∑ i, yP i) yP xP n = some (Finset.Icc 1 (∑ j, y j)) := by
    rw [parkingRun_eq_some_of_isParkingAssortment_tuplePrefix hyP (Nat.le_succ n) hpref,
      Option.some.injEq]
    congr 1
    have hfilt_map : (Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < n) =
        Finset.univ.map Fin.castSuccEmb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      rcases eq_last_or_eq_castSucc i with rfl | ⟨j, rfl⟩
      · simp [Fin.castSucc_ne_last]
      · exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ j.2⟩
    rw [hfilt_map, Finset.sum_map]; simp [yP]
  have houtP : parkingOutcome yP xP =
      parkingStep ((∑ j, y j) + yLast) yLast xLast (some (Finset.Icc 1 (∑ j, y j))) := by
    rw [parkingOutcome_def, parkingRun_succ_of_lt _ yP xP (Nat.lt_succ_self n), hrun_n, hsumP]
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from Fin.ext rfl]; simp [yP, xP]
  change IsParkingAssortment yP xP ↔ xLast ≤ 1 + ∑ j, y j
  constructor
  · intro hxP
    obtain ⟨p, hxp, hp_ub, _⟩ := (parkingStep_isSome_iff hyLast).mp (houtP ▸ hxP.2); omega
  · intro hx_ub; refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hsumP]; rcases eq_last_or_eq_castSucc i with rfl | ⟨i₀, rfl⟩
      · simp only [xP, Fin.snoc_last]; exact ⟨hxLast, by omega⟩
      · simp only [xP, Fin.snoc_castSucc]
        exact ⟨hx.one_le i₀, (hx.le_sum i₀).trans (Nat.le_add_right _ _)⟩
    · rw [houtP, parkingStep_Icc_eq_some hyLast hxLast (by omega) le_rfl]; rfl

/-- Suffix-minimum replacement: if `x` is a parking assortment for positive car lengths `y` and
`x i` is minimal among `{x j | i ≤ j}`, then lowering `x i` to any `r ∈ [1, x i]` preserves
`Combinatorics.IsParkingAssortment`. -/
theorem isParkingAssortment_update_of_le_suffix {n : ℕ} {y x : Fin n → ℕ} {i : Fin n} {r : ℕ}
    (hy : ∀ j, 0 < y j) (hx : IsParkingAssortment y x) (hmin : ∀ j : Fin n, i ≤ j → x i ≤ x j)
    (hr1 : 1 ≤ r) (hr2 : r ≤ x i) :
    IsParkingAssortment y (Function.update x i r) := by
  set x' := Function.update x i r
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji; simp only [x', Function.update_self]; exact ⟨hr1, hr2.trans (hx.le_sum j)⟩
    · simp only [x', Function.update_of_ne hji]; exact hx.1 j
  · obtain ⟨pos, hrun, hle, hub, hpair, hunion, hpos_min⟩ :=
      exists_parkedPositions_of_isParkingAssortment hy hx
    let m := ∑ j, y j
    have hocc_before : Finset.Icc 1 (x i - 1) ⊆
        (Finset.univ.filter (· < i)).biUnion fun j ↦ Finset.Icc (pos j) (pos j + y j - 1) := by
      intro q hq; obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
      have hq_all : q ∈ Finset.Icc 1 m :=
        Finset.mem_Icc.mpr ⟨hq1, hq2.trans ((Nat.sub_le _ _).trans (hx.le_sum i))⟩
      rw [← hunion, Finset.mem_biUnion] at hq_all; obtain ⟨j, _, hj⟩ := hq_all
      have hji : j < i := by
        by_contra hge
        have := (hmin j (not_lt.mp hge)).trans (hle j); have := (Finset.mem_Icc.mp hj).1; omega
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hj⟩
    have hrun_eq : ∀ k : ℕ, k ≤ n → parkingRun m y x' k = parkingRun m y x k := by
      intro k; rcases le_or_gt k i.1 with hki | hik
      · intro _
        exact parkingRun_congr_prefix m fun j hj ↦
          ⟨rfl, Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le hj hki))) r x⟩
      · change i.1 + 1 ≤ k at hik
        induction k, hik using Nat.le_induction with
        | base =>
          intro _
          have hprev_eq : parkingRun m y x' i.1 = parkingRun m y x i.1 :=
            parkingRun_congr_prefix m fun j hj ↦
              ⟨rfl, Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr hj)) r x⟩
          have hi_eq : (⟨i.1, i.2⟩ : Fin n) = i := Fin.ext rfl
          have hfilt_eq : (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1) =
              Finset.univ.filter (· < i) := rfl
          rw [parkingRun_succ_of_lt m y x' i.2, parkingRun_succ_of_lt m y x i.2,
            hi_eq, hprev_eq, hrun i.1 (Nat.le_of_lt i.2), hfilt_eq]
          set s₀ := (Finset.univ.filter (· < i)).biUnion fun j ↦
            Finset.Icc (pos j) (pos j + y j - 1)
          have hstep_x : parkingStep m (y i) (x i) (some s₀) =
              some (s₀ ∪ Finset.Icc (pos i) (pos i + y i - 1)) := by
            have hsucc := hrun (i.1 + 1) (Nat.succ_le_of_lt i.2)
            rw [parkingRun_succ_of_lt m y x i.2, hi_eq, hrun i.1 (Nat.le_of_lt i.2),
              filter_lt_succ i.2, hi_eq, hfilt_eq] at hsucc
            rw [hsucc, Option.some.injEq, Finset.biUnion_insert, Finset.union_comm]
          have hp_disj : Disjoint (Finset.Icc (pos i) (pos i + y i - 1)) s₀ := by
            rw [Finset.disjoint_biUnion_right]
            exact fun j hj ↦ hpair (ne_of_gt (Finset.mem_filter.mp hj).2)
          simp only [x', Function.update_self]; rw [hstep_x, parkingStep_eq_some_iff (hy i)]
          refine ⟨pos i, hr2.trans (hle i), hub i, hp_disj,
            fun q hq1 hq2 ⟨hq_ub, hq_disj⟩ ↦ ?_, rfl⟩
          by_cases hq_xi : q < x i
          · exact Finset.disjoint_left.mp hq_disj
              (Finset.mem_Icc.mpr ⟨le_rfl, by have := hy i; omega⟩)
              (hocc_before (Finset.mem_Icc.mpr ⟨hr1.trans hq1, by omega⟩))
          · exact hpos_min i q (not_lt.mp hq_xi) hq2 ⟨hq_ub, hq_disj⟩
        | succ l hli ihl =>
          intro hln; have hl_lt : l < n := Nat.lt_of_succ_le hln
          have hne_i : (⟨l, hl_lt⟩ : Fin n) ≠ i := Fin.ne_of_gt (Fin.lt_def.mpr hli)
          rw [parkingRun_succ_of_lt m y x' hl_lt, parkingRun_succ_of_lt m y x hl_lt,
            ihl (Nat.le_of_succ_le hln)]
          simp [x', Function.update_of_ne hne_i]
    rw [parkingOutcome_def, hrun_eq n le_rfl, ← parkingOutcome_def]; exact hx.2

/-- Replacing the last entry of any parking assortment `x : Fin (n + 1) → ℕ` (for positive car
lengths `y`) with `1` yields a parking assortment `Fin.snoc (Fin.init x) 1` for `y`. -/
theorem isParkingAssortment_snoc_init_one {n : ℕ} {y x : Fin (n + 1) → ℕ}
    (hy : ∀ j, 0 < y j) (hx : IsParkingAssortment y x) :
    IsParkingAssortment y (Fin.snoc (Fin.init x) 1) := by
  have heq : (@Fin.snoc n (fun _ ↦ ℕ) (Fin.init x) 1) = Function.update x (Fin.last n) 1 := by
    ext j; rcases eq_last_or_eq_castSucc j with rfl | ⟨j₀, rfl⟩
    · simp
    · simp [Fin.init, Fin.castSucc_ne_last]
  rw [heq]
  refine isParkingAssortment_update_of_le_suffix hy hx (fun j hj ↦ ?_) le_rfl (hx.one_le _)
  rw [le_antisymm (Fin.le_last j) hj]

/-- If `(Fin.snoc z xLast)` is a parking assortment for `(Fin.snoc y' yLast)` (positive lengths)
and `xLast` dominates `z`, then `z` is a parking assortment for `y'`. -/
theorem isParkingAssortment_of_snoc_of_max {n : ℕ} {y' z : Fin n → ℕ} {yLast xLast : ℕ}
    (hy' : ∀ j, 0 < y' j) (hyLast : 0 < yLast)
    (hx' : IsParkingAssortment (Fin.snoc y' yLast) (Fin.snoc z xLast))
    (hmax : ∀ j : Fin n, z j ≤ xLast) :
    IsParkingAssortment y' z := by
  let yP : Fin (n + 1) → ℕ := @Fin.snoc n (fun _ ↦ ℕ) y' yLast
  let xP : Fin (n + 1) → ℕ := @Fin.snoc n (fun _ ↦ ℕ) z xLast
  have hyP : ∀ i : Fin (n + 1), 0 < yP i := by
    intro i; rcases eq_last_or_eq_castSucc i with rfl | ⟨j, rfl⟩
    · simpa [yP] using hyLast
    · simpa [yP] using hy' j
  let S := ∑ j : Fin n, y' j
  have hsumP : (∑ i : Fin (n + 1), yP i) = S + yLast := by
    rw [Fin.sum_univ_castSucc]; simp [yP, S]
  obtain ⟨pos, _, hleP, hubP, hpairP, hunionP, hminP⟩ :=
    exists_parkedPositions_of_isParkingAssortment hyP hx'
  rw [hsumP] at hubP hunionP hminP
  have hpLast_le : pos (Fin.last n) ≤ S + 1 := by
    have h := hubP (Fin.last n); simp only [yP, Fin.snoc_last] at h; omega
  have hpLast_eq : pos (Fin.last n) = S + 1 := by
    set pLast := pos (Fin.last n); by_contra hne
    have hpLast_le_S : pLast ≤ S := by omega
    have h1_xLast : 1 ≤ xLast := by simpa [xP] using hx'.one_le (Fin.last n)
    have h1_pLast : 1 ≤ pLast := h1_xLast.trans (by simpa [xP] using hleP (Fin.last n))
    have hq_mem : pLast + yLast ∈ Finset.Icc 1 (S + yLast) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← hunionP, Finset.mem_biUnion] at hq_mem; obtain ⟨i, _, hi_q⟩ := hq_mem
    have hi_ne_last : i ≠ Fin.last n := by
      rintro rfl; simp only [yP, Fin.snoc_last, Finset.mem_Icc] at hi_q; omega
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi_ne_last
    simp only [yP, Fin.snoc_castSucc] at hi_q
    have hdisj_jl : Disjoint (Finset.Icc (pos j.castSucc) (pos j.castSucc + y' j - 1))
        (Finset.Icc pLast (pLast + yLast - 1)) := by
      simpa [yP, pLast] using hpairP (Fin.castSucc_ne_last j)
    have hpos_j_eq : pos j.castSucc = pLast + yLast := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi_q; by_contra hne_j
      rcases lt_or_ge (pos j.castSucc) pLast with hlt_p | hge_p
      · exact Finset.disjoint_left.mp hdisj_jl
          (Finset.mem_Icc.mpr ⟨Nat.le_of_lt hlt_p, by omega⟩)
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      · exact Finset.disjoint_left.mp hdisj_jl
          (Finset.mem_Icc.mpr ⟨le_rfl, by have := hy' j; omega⟩)
          (Finset.mem_Icc.mpr ⟨hge_p, by omega⟩)
    have hzj_le_pLast : xP j.castSucc ≤ pLast := by
      simp only [xP, Fin.snoc_castSucc]
      exact (hmax j).trans (by simpa [xP, pLast] using hleP (Fin.last n))
    refine hminP j.castSucc pLast hzj_le_pLast (by omega) ⟨?_, ?_⟩
    · have hj_ub := hubP j.castSucc; simp only [yP, Fin.snoc_castSucc] at hj_ub ⊢; omega
    · rw [Finset.disjoint_biUnion_right]; intro l hl
      have hl_lt : l < j.castSucc := (Finset.mem_filter.mp hl).2
      have hd1 : Disjoint (Finset.Icc pLast (pLast + yLast - 1))
          (Finset.Icc (pos l) (pos l + yP l - 1)) := by
        simpa [yP, pLast] using hpairP (ne_of_lt (lt_of_lt_of_le hl_lt (Fin.le_last _))).symm
      have hd2 : Disjoint (Finset.Icc (pos j.castSucc) (pos j.castSucc + y' j - 1))
          (Finset.Icc (pos l) (pos l + yP l - 1)) := by
        simpa [yP] using hpairP (ne_of_lt hl_lt).symm
      rw [Finset.disjoint_left]; intro r hr hr_l
      simp only [yP, Fin.snoc_castSucc, Finset.mem_Icc] at hr
      rcases le_or_gt r (pLast + yLast - 1) with hr_left | hr_right
      · exact Finset.disjoint_left.mp hd1 (Finset.mem_Icc.mpr ⟨hr.1, hr_left⟩) hr_l
      · exact Finset.disjoint_left.mp hd2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hr_l
  have hj_ub_S : ∀ j : Fin n, pos j.castSucc + y' j - 1 ≤ S := by
    intro j; have hd := hpairP (Fin.castSucc_ne_last j); dsimp only at hd; rw [hpLast_eq] at hd
    have hdisj_jl : Disjoint (Finset.Icc (pos j.castSucc) (pos j.castSucc + y' j - 1))
        (Finset.Icc (S + 1) (S + yLast)) := by
      simpa [yP, show S + 1 + yLast - 1 = S + yLast by omega] using hd
    have hj_ub := hubP j.castSucc; simp only [yP, Fin.snoc_castSucc] at hj_ub; by_contra hgt
    exact Finset.disjoint_left.mp hdisj_jl
      (Finset.mem_Icc.mpr ⟨by have := hy' j; omega, le_rfl⟩)
      (Finset.mem_Icc.mpr ⟨by omega, hj_ub⟩)
  refine ⟨fun j ↦ ⟨by simpa [xP] using hx'.one_le j.castSucc, ?_⟩, ?_⟩
  · have h1 : z j ≤ pos j.castSucc := by simpa [xP] using hleP j.castSucc
    have := hj_ub_S j; have := hy' j; omega
  · have hrun_sim : ∀ l ≤ n, parkingRun S y' z l =
        some ((Finset.univ.filter fun j : Fin n ↦ j.1 < l).biUnion fun j ↦
          Finset.Icc (pos j.castSucc) (pos j.castSucc + y' j - 1)) := by
      intro l; induction l with
      | zero => simp
      | succ l ihl =>
        intro hln; have hl_lt : l < n := Nat.lt_of_succ_le hln; let jl : Fin n := ⟨l, hl_lt⟩
        rw [parkingRun_succ_of_lt S y' z hl_lt, ihl (Nat.le_of_succ_le hln)]
        have hstep_eq : parkingStep S (y' jl) (z jl)
            (some ((Finset.univ.filter fun j : Fin n ↦ j.1 < l).biUnion fun j ↦
              Finset.Icc (pos j.castSucc) (pos j.castSucc + y' j - 1))) =
            some (((Finset.univ.filter fun j : Fin n ↦ j.1 < l).biUnion fun j ↦
              Finset.Icc (pos j.castSucc) (pos j.castSucc + y' j - 1)) ∪
              Finset.Icc (pos jl.castSucc) (pos jl.castSucc + y' jl - 1)) := by
          rw [parkingStep_eq_some_iff (hy' jl)]
          refine ⟨pos jl.castSucc, by simpa [xP] using hleP jl.castSucc, hj_ub_S jl, ?_, ?_, rfl⟩
          · rw [Finset.disjoint_biUnion_right]; intro j hj
            have hj_lt : j.castSucc < jl.castSucc :=
              Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr (Finset.mem_filter.mp hj).2)
            simpa [yP] using hpairP (ne_of_gt hj_lt)
          · intro q hq1 hq2 ⟨hq_ub, hq_disj⟩
            refine hminP jl.castSucc q (by simpa [xP] using hq1) hq2
              ⟨by simp only [yP, Fin.snoc_castSucc]; omega, ?_⟩
            rw [Finset.disjoint_biUnion_right] at hq_disj ⊢; intro i hi
            have hi_lt : i.1 < l := (Finset.mem_filter.mp hi).2
            rcases eq_last_or_eq_castSucc i with rfl | ⟨j₀, rfl⟩
            · simp only [Fin.val_last] at hi_lt; omega
            · simpa [yP] using hq_disj j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩)
        rw [hstep_eq, Option.some.injEq, filter_lt_succ hl_lt,
          Finset.biUnion_insert, Finset.union_comm]
    rw [parkingOutcome_def, hrun_sim n le_rfl]; rfl

/-- Maximum-entry removal: if `x : Fin (n + 1) → ℕ` is an invariant parking assortment for
positive car lengths `y` and `x k` is a maximum entry of `x`, then `tupleRemove k x` is an
invariant parking assortment for `Fin.init y`. -/
theorem isInvariantParkingAssortment_tupleRemove_of_max {n : ℕ} {y x : Fin (n + 1) → ℕ}
    (hy : ∀ i, 0 < y i) (hx : IsInvariantParkingAssortment y x) {k : Fin (n + 1)}
    (hk : ∀ i, x i ≤ x k) :
    IsInvariantParkingAssortment (Fin.init y) (tupleRemove k x) := by
  intro σ
  let f : Fin (n + 1) → Fin (n + 1) :=
    @Fin.lastCases n (fun _ ↦ Fin (n + 1)) k (fun j ↦ k.succAbove (σ j))
  have hf_inj : Function.Injective f := by
    intro a b hab; rcases eq_last_or_eq_castSucc a with rfl | ⟨a₀, rfl⟩ <;>
      rcases eq_last_or_eq_castSucc b with rfl | ⟨b₀, rfl⟩
    · rfl
    · simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exact absurd hab.symm (Fin.succAbove_ne k (σ b₀))
    · simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exact absurd hab (Fin.succAbove_ne k (σ a₀))
    · simp only [f, Fin.lastCases_castSucc] at hab
      exact congrArg Fin.castSucc (σ.injective (Fin.succAbove_right_injective hab))
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hy_snoc : y = @Fin.snoc n (fun _ ↦ ℕ) (Fin.init y) (y (Fin.last n)) :=
    (Fin.snoc_init_self y).symm
  have hx_τ : x ∘ τ = @Fin.snoc n (fun _ ↦ ℕ) (tupleRemove k x ∘ σ) (x k) := by
    ext i; rcases eq_last_or_eq_castSucc i with rfl | ⟨j, rfl⟩ <;> simp [τ, f, tupleRemove_apply]
  have hx_pa : IsParkingAssortment
      (@Fin.snoc n (fun _ ↦ ℕ) (Fin.init y) (y (Fin.last n)))
      (@Fin.snoc n (fun _ ↦ ℕ) (tupleRemove k x ∘ σ) (x k)) := by
    rw [← hy_snoc, ← hx_τ]; exact hx τ
  exact isParkingAssortment_of_snoc_of_max
    (fun j ↦ hy j.castSucc) (hy (Fin.last n)) hx_pa (fun j ↦ hk (k.succAbove (σ j)))

/-- Removing the last car decreases `Combinatorics.parkingChar` by at most `1`:
`parkingChar y - 1 ≤ parkingChar (Fin.init y)` for any positive `y : Fin (n + 1) → ℕ`. -/
theorem parkingChar_sub_one_le_parkingChar_init {n : ℕ} {y : Fin (n + 1) → ℕ}
    (hy : ∀ i, 0 < y i) : parkingChar y - 1 ≤ parkingChar (Fin.init y) := by
  obtain ⟨x, hx_mem, hx_deg⟩ := exists_mem_invariantParkingAssortments_parkingDegree_eq hy
  have hx := mem_invariantParkingAssortments.mp hx_mem
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hdeg_le : parkingDegree (tupleRemove k x) ≤ parkingChar (Fin.init y) :=
    parkingDegree_le_parkingChar
      (isInvariantParkingAssortment_tupleRemove_of_max hy hx fun i ↦ hk i (Finset.mem_univ i))
  have hdeg_bound : parkingDegree x ≤ parkingDegree (tupleRemove k x) + 1 := by
    rw [parkingDegree_def, parkingDegree_def]
    have hsub : (Finset.univ.filter fun i : Fin (n + 1) ↦ x i ≠ 1) ⊆
        insert k
          ((Finset.univ.filter fun j : Fin n ↦ tupleRemove k x j ≠ 1).map k.succAboveEmb) := by
      intro i hi; have hxi : x i ≠ 1 := (Finset.mem_filter.mp hi).2
      by_cases hik : i = k
      · subst hik; exact Finset.mem_insert_self _ _
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, Fin.succAboveEmb_apply k j⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_map] at hcard; exact hcard
  omega

/-! ### Benchmark examples -/

/-- Benchmark example (`y = (3, 4, 2)`, `x = (5, 1, 6)`): `![5, 1, 6]` is a parking assortment
for `![3, 4, 2]`. -/
theorem isParkingAssortment_example_342 :
    IsParkingAssortment ![3, 4, 2] ![5, 1, 6] := by decide

/-- Non-invariance witness (`y = (1, 2, 2)`): `![1, 1, 2]` is a parking assortment for
`![1, 2, 2]`, whereas `![2, 1, 1]` is not, so `![1, 1, 2]` is not permutation invariant. -/
theorem example_122_parkingAssortment_not_invariant :
    IsParkingAssortment ![1, 2, 2] ![1, 1, 2] ∧
      ¬ IsParkingAssortment ![1, 2, 2] ![2, 1, 1] ∧
      ¬ IsInvariantParkingAssortment ![1, 2, 2] ![1, 1, 2] := by
  refine ⟨by decide, by decide, fun hinv ↦ ?_⟩
  have hperm : ((![1, 1, 2] : Fin 3 → ℕ) ∘ Equiv.swap 0 2) = ![2, 1, 1] := by
    ext i; fin_cases i <;> rfl
  have hpa := hinv (Equiv.swap 0 2); rw [hperm] at hpa; exact absurd hpa (by decide)

/-- Benchmark computation for `y = (7, 4, 6)`: the nondecreasing permutation-invariant parking
assortments of `![7, 4, 6]` are precisely `![1, 1, 1]` and `![1, 1, 5]`. -/
theorem nondecInvariantParkingAssortments_example_746 :
    nondecInvariantParkingAssortments ![7, 4, 6] = {![1, 1, 1], ![1, 1, 5]} := by
  have hy : ∀ i : Fin 3, 0 < (![7, 4, 6] : Fin 3 → ℕ) i := by decide
  ext x
  simp only [mem_nondecInvariantParkingAssortments, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx_inv, hx_mono⟩
    have hx_pa : IsParkingAssortment ![7, 4, 6] x := hx_inv.isParkingAssortment
    obtain ⟨i₀, hi₀⟩ := exists_eq_one_of_isParkingAssortment (by decide) hy hx_pa
    have := hx_mono (Fin.zero_le i₀); have := hx_pa.one_le 0
    have hx0 : x 0 = 1 := by omega
    set b := x 1; set c := x 2
    have hx_vec : x = ![1, b, c] := by ext i; fin_cases i <;> simp [hx0, b, c]
    have hbnds := (isParkingAssortment_of_monotone_iff hy hx_pa.1 hx_mono).mp hx_pa
    have hsum1 : (1 + ∑ j ∈ Finset.univ.filter (· < (1 : Fin 3)), (![7, 4, 6] : Fin 3 → ℕ) j) =
        8 := by decide
    have hsum2 : (1 + ∑ j ∈ Finset.univ.filter (· < (2 : Fin 3)), (![7, 4, 6] : Fin 3 → ℕ) j) =
        12 := by decide
    have hb_ge : 1 ≤ b := hx0 ▸ hx_mono (by decide : (0 : Fin 3) ≤ 1)
    have hb_le : b ≤ 8 := (hbnds 1).trans_eq hsum1
    have hbc : b ≤ c := hx_mono (by decide : (1 : Fin 3) ≤ 2)
    have hc_le : c ≤ 12 := (hbnds 2).trans_eq hsum2
    have hrem2 : IsInvariantParkingAssortment ![7, 4] ![1, b] := by
      have hr := isInvariantParkingAssortment_tupleRemove_of_max hy hx_inv
        (k := (2 : Fin 3)) (fun i ↦ hx_mono (Fin.le_last i))
      have hy_init : Fin.init (![7, 4, 6] : Fin 3 → ℕ) = ![7, 4] := by ext j; fin_cases j <;> rfl
      have hx_rem : tupleRemove (2 : Fin 3) x = ![1, b] := by
        rw [hx_vec]; ext j; fin_cases j <;> rfl
      rwa [hy_init, hx_rem] at hr
    have hpa_b1 : IsParkingAssortment ![7, 4] ![b, 1] := by
      have h := hrem2 (Equiv.swap (0 : Fin 2) 1)
      have heq : ((![1, b] : Fin 2 → ℕ) ∘ Equiv.swap (0 : Fin 2) 1) = ![b, 1] := by
        ext j; fin_cases j <;> rfl
      rwa [heq] at h
    have hb_cases : b = 1 ∨ b = 5 := by
      interval_cases b <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hpa_b1 (by decide)
    rcases hb_cases with hb | hb
    · have hpa_c11 : IsParkingAssortment ![7, 4, 6] ![c, 1, 1] := by
        have h := hx_inv (Equiv.swap (0 : Fin 3) 2)
        have heq : (x ∘ Equiv.swap (0 : Fin 3) 2) = ![c, 1, 1] := by
          rw [hx_vec, hb]; ext i; fin_cases i <;> rfl
        rwa [heq] at h
      have hpa_1c1 : IsParkingAssortment ![7, 4, 6] ![1, c, 1] := by
        have h := hx_inv (Equiv.swap (1 : Fin 3) 2)
        have heq : (x ∘ Equiv.swap (1 : Fin 3) 2) = ![1, c, 1] := by
          rw [hx_vec, hb]; ext i; fin_cases i <;> rfl
        rwa [heq] at h
      have hc_ge : 1 ≤ c := by omega
      interval_cases c <;>
        first
        | exact Or.inl (hx_vec.trans (hb ▸ rfl))
        | exact Or.inr (hx_vec.trans (hb ▸ rfl))
        | exact absurd hpa_c11 (by decide)
        | exact absurd hpa_1c1 (by decide)
    · have hpa_5c1 : IsParkingAssortment ![7, 4, 6] ![5, c, 1] := by
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
        have h := hx_inv σ
        have heq : (x ∘ σ) = ![5, c, 1] := by rw [hx_vec, hb]; ext i; fin_cases i <;> rfl
        rwa [heq] at h
      have hc_ge : 5 ≤ c := by omega
      interval_cases c <;> exact absurd hpa_5c1 (by decide)
  · rintro (rfl | rfl)
    · have h1 : (![1, 1, 1] : Fin 3 → ℕ) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
      rw [h1]; exact ⟨isInvariantParkingAssortment_const_one hy, monotone_const⟩
    · exact ⟨by decide, by decide⟩

end Papers.arxiv_2311_15699
