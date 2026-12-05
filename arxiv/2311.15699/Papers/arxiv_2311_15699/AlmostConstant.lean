module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas M. Chen,
"On the Structure of Permutation Invariant Parking", arXiv:2311.15699,
https://arxiv.org/abs/2311.15699. Original paper copyright (c) 2023 Douglas M. Chen,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2311_15699.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Minimal Characteristic and Almost-Constant Invariant Parking

This module formalizes the minimal-characteristic necessity theorem and the constant and
almost-constant invariant parking characterizations from Section 2 of Douglas M. Chen,
*"On the Structure of Permutation Invariant Parking"* (`arXiv:2311.15699`).

We establish direct necessary conditions for minimal characteristic (`parkingChar y = 0`)
and explicit order-statistic characterizations of permutation-invariant parking assortments for
constant length vectors `(a, …, a)` and almost-constant length vectors `(b, a, …, a)` across all
three regimes (`a ∣ b`, `(n - 1) * a < b`, and `¬ a ∣ b ∧ b < (n - 1) * a`).

## Main declarations

* `Papers.arxiv_2311_15699.necc_of_isMinimallyInvariant`,
  `Papers.arxiv_2311_15699.necc_of_isMinimallyInvariant_forall`,
  `Papers.arxiv_2311_15699.isMinimallyInvariant_example_146`:
  necessary conditions for minimal invariance and a nontrivial `Fin 3` witness.
* `Papers.arxiv_2311_15699.almostConstant`, `Papers.arxiv_2311_15699.almostConstant_def`,
  `Papers.arxiv_2311_15699.almostConstant_apply`, `Papers.arxiv_2311_15699.almostConstant_zero`,
  `Papers.arxiv_2311_15699.almostConstant_succ`, `Papers.arxiv_2311_15699.almostConstant_pos`,
  `Papers.arxiv_2311_15699.sum_almostConstant`, `Papers.arxiv_2311_15699.almostConstant_self`:
  almost-constant length vectors `(b, a^{n-1})` and basic API.
* `Papers.arxiv_2311_15699.modEq_one_of_isInvariantParkingAssortment_almostConstant`,
  `Papers.arxiv_2311_15699.sort_le_of_isInvariantParkingAssortment_almostConstant`:
  congruence modulo `a` and order-statistic upper bounds for almost-constant invariant parking
  assortments.
* `Papers.arxiv_2311_15699.isInvariantParkingAssortment_almostConstant_iff_of_dvd`,
  `Papers.arxiv_2311_15699.isInvariantParkingAssortment_const_iff`,
  `Papers.arxiv_2311_15699.isInvariantParkingAssortment_almostConstant_iff_of_gt`,
  `Papers.arxiv_2311_15699.invariantParkingAssortments_almostConstant_eq_const`,
  `Papers.arxiv_2311_15699.isInvariantParkingAssortment_almostConstant_iff_of_not_dvd`,
  `Papers.arxiv_2311_15699.isInvariantParkingAssortment_almostConstant_iff_of_not_dvd_min`:
  closed-form order-statistic characterizations for constant and almost-constant car length
  vectors.

## Source correspondence

* Section 1 (`\label{section: introduction}`): `\label{mainthm: neccminchar}`.
* Section 2 (`\label{section: almostconstant}`): `\label{theorem: constant}`,
  `\label{lemma: AC1moda}`, `\label{lemma: orderstatbound}`, `\label{theorem: ACmultiple}`,
  `\label{theorem: AClarge}`, `\label{theorem: ACsmall}`.
* The maximal-characteristic results (`\label{lemma: twocarschar}`,
  `\label{lemma: charmaximpliesACbasecase}`, `\label{theorem: charmaximpliesAC}`,
  `\label{mainthm: maxchar}`) are formalized in `Papers.arxiv_2311_15699.MaximalChar`.
-/

public section

namespace Papers.arxiv_2311_15699

private lemma filter_lt_succ {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1) =
      insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter fun i : Fin n ↦ i.1 < k) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma parkingRun_Icc_tail {n : ℕ} {y p : Fin n → ℕ} (hy : ∀ i, 0 < y i)
    {r₀ : ℕ} (hr₀ : r₀ ≤ n)
    (hstart : parkingRun (∑ j, y j) y p r₀ =
      some (Finset.Icc 1 (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r₀), y j)))
    (hones : ∀ j : Fin n, r₀ ≤ j.1 → p j = 1) :
    parkingOutcome y p = some (Finset.Icc 1 (∑ j, y j)) := by
  let m := ∑ j : Fin n, y j
  have hrun : ∀ r : ℕ, r₀ ≤ r → r ≤ n →
      parkingRun m y p r =
        some (Finset.Icc 1 (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), y j)) := by
    intro r hr_ge hr_le; induction r, hr_ge using Nat.le_induction with
    | base => exact hstart
    | succ r hr_ge ihr =>
      have hr_lt : r < n := hr_le; let jr : Fin n := ⟨r, hr_lt⟩
      rw [parkingRun_succ_of_lt m y p hr_lt, ihr (Nat.le_of_lt hr_lt)]
      change parkingStep m (y jr) (p jr) _ = _
      rw [hones jr hr_ge, filter_lt_succ hr_lt, Finset.sum_insert (by simp), add_comm]
      exact parkingStep_Icc_eq_some (hy jr) le_rfl (by omega) (by
        rw [add_comm, ← Finset.sum_insert (by simp [jr]), ← filter_lt_succ hr_lt]
        exact Finset.sum_le_sum_of_subset (f := y) fun _ _ ↦ Finset.mem_univ _)
  rw [parkingOutcome_def, hrun n hr₀ le_rfl,
    show (Finset.univ.filter fun j : Fin n ↦ j.1 < n) = Finset.univ from
      Finset.filter_true_of_mem fun j _ ↦ j.2]

private lemma singleNonOnePref_comp_equiv {n : ℕ} (hn : 0 < n) (w : ℕ) (σ : Equiv.Perm (Fin n)) :
    singleNonOnePref n w ∘ σ =
      fun i ↦ if i = σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then w else 1 := by
  ext i; simp only [Function.comp_apply, singleNonOnePref_apply]
  have hiff : (σ i).1 + 1 = n ↔ i = σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    rw [Equiv.eq_symm_apply, Fin.ext_iff]; dsimp; have := (σ i).2; omega
  split_ifs <;> simp_all

private lemma isInvariantParkingAssortment_singleNonOnePref_iff {n : ℕ} (hn : 0 < n)
    {y : Fin n → ℕ} {w : ℕ} :
    IsInvariantParkingAssortment y (singleNonOnePref n w) ↔
      ∀ k : Fin n, IsParkingAssortment y (fun i ↦ if i = k then w else 1) := by
  rw [isInvariantParkingAssortment_iff]; constructor
  · intro h k; let σ := Equiv.swap ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ k
    have hcomp := singleNonOnePref_comp_equiv hn w σ
    have hsymm : σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = k := by simp [σ]
    rw [hsymm] at hcomp; rw [← hcomp]; exact h σ
  · intro h σ; rw [singleNonOnePref_comp_equiv hn w σ]
    exact h (σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)

private lemma not_isMinimallyInvariant_of_singleNonOnePref {n : ℕ} (hn : 0 < n)
    {y : Fin n → ℕ} {w : ℕ} (hw : w ≠ 1)
    (hinv : IsInvariantParkingAssortment y (singleNonOnePref n w)) : ¬ IsMinimallyInvariant y := by
  rw [isMinimallyInvariant_iff]; intro hmin
  have hmem := mem_invariantParkingAssortments.mpr hinv; rw [hmin, Finset.mem_singleton] at hmem
  have hval := congrFun hmem ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [singleNonOnePref_apply] at hval; simp only [Nat.sub_add_cancel hn, ↓reduceIte] at hval
  exact hw hval

/-! ### Necessary conditions for minimal invariance -/

private lemma necc_min_of_exists_le {n : ℕ} {y : Fin n → ℕ} (hn : 2 ≤ n) (hy : ∀ i, 0 < y i)
    (hmin : IsMinimallyInvariant y) : ∀ j : Fin n, 0 < j.1 → y ⟨0, by omega⟩ < y j := by
  by_contra hnot; push Not at hnot; obtain ⟨j₀, hj₀_pos, hj₀_le⟩ := hnot
  set vals := Finset.univ.image y
  have hvals_ne : vals.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).image y
  set mMin := vals.min' hvals_ne; have hmMin_mem := Finset.min'_mem vals hvals_ne
  have hmMin_le : ∀ i : Fin n, mMin ≤ y i := fun i ↦
    Finset.min'_le vals (y i) (Finset.mem_image_of_mem y (Finset.mem_univ i))
  have hmMin_pos : 0 < mMin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hmMin_mem
    change y i₀ = mMin at hi₀; rw [← hi₀]; exact hy i₀
  set cand := Finset.univ.filter fun j : Fin n ↦ 0 < j.1 ∧ y j = mMin
  have hcand_ne : cand.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hmMin_mem
    rcases Nat.eq_zero_or_pos i₀.1 with h0 | hpos
    · have hi0 : i₀ = ⟨0, by omega⟩ := Fin.ext h0; rw [hi0] at hi₀
      exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_pos,
        le_antisymm (hj₀_le.trans hi₀.le) (hmMin_le j₀)⟩⟩
    · exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hi₀⟩⟩
  set j₁ := cand.min' hcand_ne; have hj₁_mem := Finset.mem_filter.mp (Finset.min'_mem cand hcand_ne)
  have hj₁_pos : 0 < j₁.1 := hj₁_mem.2.1; have hj₁_eq : y j₁ = mMin := hj₁_mem.2.2
  have hj₁_lt : ∀ j : Fin n, 0 < j.1 → j < j₁ → mMin < y j := fun j hjpos hjlt ↦
    lt_of_le_of_ne (hmMin_le j) fun heq ↦ not_lt_of_ge
      (Finset.min'_le cand j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjpos, heq.symm⟩)) hjlt
  let m := ∑ j : Fin n, y j
  have hmMin_add_le : ∀ i : Fin n, mMin + y i ≤ m := fun i ↦ by
    let l : Fin n := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hli : l ≠ i := by
      dsimp [l]; split_ifs with h
      · rw [h]; simp [Fin.ext_iff]
      · exact Ne.symm h
    have hsum2 : y l + y i ≤ m := by
      simpa [m, Finset.sum_pair hli] using Finset.sum_le_sum_of_subset
        (f := y) (Finset.subset_univ ({l, i} : Finset (Fin n)))
    exact (Nat.add_le_add_right (hmMin_le l) (y i)).trans hsum2
  refine not_isMinimallyInvariant_of_singleNonOnePref (by omega) (w := 1 + mMin) (by omega) ?_ hmin
  rw [isInvariantParkingAssortment_singleNonOnePref_iff (by omega)]; intro k
  let p : Fin n → ℕ := fun i ↦ if i = k then 1 + mMin else 1
  have hp_bnd : ∀ i : Fin n, 1 ≤ p i ∧ p i ≤ m := fun i ↦ by
    dsimp [p]; split_ifs
    · have := hmMin_add_le ⟨1, by omega⟩; have := hy ⟨1, by omega⟩; omega
    · have := Finset.single_le_sum (f := y) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n)); have := hy ⟨0, by omega⟩; omega
  rw [isParkingAssortment_iff]; refine ⟨hp_bnd, ?_⟩
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    have hrun_mid : ∀ r : ℕ, 1 ≤ r → r ≤ j₁.1 →
        parkingRun m y p r = some (Finset.Icc (1 + mMin)
          (mMin + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), y j)) := by
      intro r hr1 hrj₁; induction r, hr1 using Nat.le_induction with
      | base =>
        rw [parkingRun_succ_of_lt m y p (by omega), parkingRun_zero,
          show p ⟨0, by omega⟩ = 1 + mMin by simp [p, hk_eq], parkingStep_eq_some_of_disjoint
            (hy ⟨0, by omega⟩) (by have := hmMin_add_le ⟨0, by omega⟩; omega)
            (Finset.disjoint_empty_right _)]
        have hfilt1 : (Finset.univ.filter fun j : Fin n ↦ j.1 < 1) = {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hfilt1, Finset.sum_singleton, Finset.empty_union,
          show 1 + mMin + y ⟨0, by omega⟩ - 1 = mMin + y ⟨0, by omega⟩ by omega]
      | succ r hr1 ihr =>
        have hr_lt_n : r < n := lt_of_lt_of_le hrj₁ (Nat.le_of_lt j₁.2)
        let jr : Fin n := ⟨r, hr_lt_n⟩
        have hpr : p jr = 1 := by
          simp only [p, hk_eq, Fin.ext_iff, ite_eq_right_iff]; dsimp [jr]; omega
        have hjm : mMin < y jr := hj₁_lt jr (by dsimp [jr]; omega) (Fin.lt_def.mpr hrj₁)
        set S := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), y j
        have hS_pos : 0 < S := lt_of_lt_of_le (hy ⟨0, by omega⟩) (Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
        have hS_le : mMin + S + y jr ≤ m := by
          have hj₁_not : j₁ ∉ insert jr (Finset.univ.filter fun j : Fin n ↦ j.1 < r) := by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff, jr]; omega
          have hsub := Finset.sum_le_sum_of_subset (f := y) (Finset.subset_univ
            (insert j₁ (insert jr (Finset.univ.filter fun j : Fin n ↦ j.1 < r))))
          rw [Finset.sum_insert hj₁_not, Finset.sum_insert (by simp [jr]), hj₁_eq] at hsub
          change mMin + (y jr + S) ≤ m at hsub; omega
        rw [parkingRun_succ_of_lt m y p hr_lt_n, ihr (Nat.le_of_lt hrj₁)]
        change parkingStep m (y jr) (p jr) (some (Finset.Icc (1 + mMin) (mMin + S))) = _
        rw [hpr, parkingStep_eq_some_iff (hy jr)]
        refine ⟨mMin + S + 1, by omega, by omega,
          Finset.disjoint_left.mpr (fun z hz1 hz2 ↦ by
            simp only [Finset.mem_Icc] at hz1 hz2; omega),
          fun q hq1 hq2 ⟨_, hq_disj⟩ ↦ ?_, ?_⟩
        · rcases le_or_gt q mMin with hqm | hqm
          · exact Finset.disjoint_left.mp hq_disj
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          · exact Finset.disjoint_left.mp hq_disj
              (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · have hsum_succ : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r + 1), y j) =
              S + y jr := by rw [filter_lt_succ hr_lt_n, Finset.sum_insert (by simp), add_comm]
          rw [hsum_succ]; ext z; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hrun_j₁ : parkingRun m y p (j₁.1 + 1) =
        some (Finset.Icc 1 (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < j₁.1 + 1), y j)) := by
      have hj₁_lt_n : j₁.1 < n := j₁.2
      have hpj₁ : p j₁ = 1 := by simp [p, hk_eq, Fin.ext_iff, hj₁_pos.ne']
      rw [parkingRun_succ_of_lt m y p hj₁_lt_n, hrun_mid j₁.1 hj₁_pos le_rfl]
      change parkingStep m (y ⟨j₁.1, hj₁_lt_n⟩) (p ⟨j₁.1, hj₁_lt_n⟩) _ = _
      rw [show (⟨j₁.1, hj₁_lt_n⟩ : Fin n) = j₁ from rfl, hpj₁, hj₁_eq,
        parkingStep_eq_some_of_disjoint hmMin_pos (by
          have := Finset.single_le_sum (f := y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₁)
          rw [hj₁_eq] at this; change mMin ≤ m at this; omega)
          (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
            simp only [Finset.mem_Icc] at hz1 hz2; omega),
        Option.some.injEq, filter_lt_succ hj₁_lt_n, Finset.sum_insert (by simp), hj₁_eq]
      have hS_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < j₁.1), y j :=
        lt_of_lt_of_le (hy ⟨0, by omega⟩) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_pos⟩))
      ext z; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [parkingRun_Icc_tail hy j₁.2 hrun_j₁ fun j hj ↦ by
      simp only [p, hk_eq, Fin.ext_iff, ite_eq_right_iff]; omega]; rfl
  · change (parkingOutcome y p).isSome = true
    rw [parkingOutcome_def, parkingRun_eq_some_Icc_of_le_prefix_sum le_rfl (fun i _ ↦ ?_)
      (Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _)]
    · rfl
    · refine ⟨hy i, (hp_bnd i).1, ?_⟩
      change (if i = k then 1 + mMin else 1) ≤ _; split_ifs with hik
      · subst hik
        have h0_le : y ⟨0, by omega⟩ ≤ ∑ j ∈ Finset.univ.filter (· < i), y j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hkpos⟩)
        have := hmMin_le ⟨0, by omega⟩; omega
      · exact Nat.le_add_right 1 _

private lemma necc_min_of_eq_sum_erase {n : ℕ} {y : Fin n → ℕ} (hn : 2 ≤ n) (hy : ∀ i, 0 < y i)
    (hmin : IsMinimallyInvariant y) :
    y ⟨1, by omega⟩ ≠ ∑ j ∈ Finset.univ.erase ⟨1, by omega⟩, y j := by
  intro heq; let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  change y i₁ = ∑ j ∈ Finset.univ.erase i₁, y j at heq; let m := ∑ j : Fin n, y j
  have hm_eq : m = 2 * y i₁ := by
    have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i₁); dsimp [m]; omega
  have hy0_le : y i₀ ≤ y i₁ := by
    rw [heq]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨by simp [i₀, i₁, Fin.ext_iff], Finset.mem_univ _⟩)
  refine not_isMinimallyInvariant_of_singleNonOnePref (by omega) (w := 1 + y i₁)
    (by have := hy i₁; omega) ?_ hmin
  rw [isInvariantParkingAssortment_singleNonOnePref_iff (by omega)]; intro k
  let p : Fin n → ℕ := fun i ↦ if i = k then 1 + y i₁ else 1
  have hp_bnd : ∀ i : Fin n, 1 ≤ p i ∧ p i ≤ m := fun i ↦ by
    dsimp [p]; split_ifs <;> have := hy i₁ <;> omega
  rw [isParkingAssortment_iff]; refine ⟨hp_bnd, ?_⟩
  rcases lt_or_ge k.1 2 with hk2 | hk2
  · rcases Nat.eq_zero_or_pos k.1 with hk0 | hk1
    · have hk_eq : k = i₀ := Fin.ext hk0
      have hrun1 : parkingRun m y p 1 = some (Finset.Icc (1 + y i₁) (y i₀ + y i₁)) := by
        rw [parkingRun_succ_of_lt m y p (by omega), parkingRun_zero]
        change parkingStep m (y i₀) (p i₀) (some ∅) = _
        rw [show p i₀ = 1 + y i₁ by simp [p, hk_eq], parkingStep_eq_some_of_disjoint
          (hy i₀) (by omega) (Finset.disjoint_empty_right _), Finset.empty_union,
          show 1 + y i₁ + y i₀ - 1 = y i₀ + y i₁ by omega]
      have hrun2 : parkingRun m y p 2 =
          some (Finset.Icc 1 (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < 2), y j)) := by
        rw [parkingRun_succ_of_lt m y p (by omega), hrun1]
        change parkingStep m (y i₁) (p i₁) _ = _
        rw [show p i₁ = 1 by simp [p, hk_eq, i₀, i₁, Fin.ext_iff], parkingStep_eq_some_of_disjoint
          (hy i₁) (by omega) (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
            simp only [Finset.mem_Icc] at hz1 hz2; omega), Option.some.injEq]
        have hfilt2 : (Finset.univ.filter fun j : Fin n ↦ j.1 < 2) = {i₀, i₁} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, i₀, i₁]; omega
        rw [hfilt2, Finset.sum_pair (by simp [i₀, i₁, Fin.ext_iff])]
        ext z; simp only [Finset.mem_union, Finset.mem_Icc]; have := hy i₁; omega
      rw [parkingRun_Icc_tail hy hn hrun2 fun j hj ↦ by
        simp only [p, hk_eq, Fin.ext_iff, ite_eq_right_iff]; dsimp [i₀]; omega]; rfl
    · have hk_eq : k = i₁ := Fin.ext (by dsimp [i₁]; omega)
      have hrun_mid : ∀ r : ℕ, 2 ≤ r → r ≤ n →
          parkingRun m y p r = some
            (Finset.Icc 1 (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r ∧ j ≠ i₁), y j) ∪
              Finset.Icc (1 + y i₁) (2 * y i₁)) := by
        intro r hr2 hrn; induction r, hr2 using Nat.le_induction with
        | base =>
          have hrun1 : parkingRun m y p 1 = some (Finset.Icc 1 (y i₀)) := by
            rw [parkingRun_succ_of_lt m y p (by omega), parkingRun_zero]
            change parkingStep m (y i₀) (p i₀) (some ∅) = _
            rw [show p i₀ = 1 by simp [p, hk_eq, i₀, i₁, Fin.ext_iff],
              parkingStep_eq_some_of_disjoint (hy i₀) (by omega) (Finset.disjoint_empty_right _),
              Finset.empty_union, show 1 + y i₀ - 1 = y i₀ by omega]
          rw [parkingRun_succ_of_lt m y p (by omega), hrun1]
          change parkingStep m (y i₁) (p i₁) _ = _
          rw [show p i₁ = 1 + y i₁ by simp [p, hk_eq], parkingStep_eq_some_of_disjoint (hy i₁)
            (by omega) (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
              simp only [Finset.mem_Icc] at hz1 hz2; omega), Option.some.injEq]
          have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < 2 ∧ j ≠ i₁) = {i₀} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, i₀, i₁]; omega
          rw [hfilt, Finset.sum_singleton]; congr 2; omega
        | succ r hr2 ihr =>
          have hr_lt_n : r < n := hrn; let jr : Fin n := ⟨r, hr_lt_n⟩
          have hpr : p jr = 1 := by
            simp only [p, hk_eq, Fin.ext_iff, ite_eq_right_iff]; dsimp [jr, i₁]; omega
          have hjr_ne1 : jr ≠ i₁ := by simp [jr, i₁, Fin.ext_iff]; omega
          set S := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r ∧ j ≠ i₁), y j
          have hS_add_le : S + y jr ≤ y i₁ := by
            rw [heq]
            have hsub : insert jr (Finset.univ.filter fun j : Fin n ↦ j.1 < r ∧ j ≠ i₁) ⊆
                Finset.univ.erase i₁ := fun j hj ↦ by
              rcases Finset.mem_insert.mp hj with rfl | hjf
              · exact Finset.mem_erase.mpr ⟨hjr_ne1, Finset.mem_univ _⟩
              · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hjf).2.2, Finset.mem_univ _⟩
            have hle := Finset.sum_le_sum_of_subset (f := y) hsub
            rw [Finset.sum_insert (by simp [jr])] at hle; omega
          have hS_pos : 0 < S := lt_of_lt_of_le (hy i₀)
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₀]; omega,
                by simp [i₀, i₁, Fin.ext_iff]⟩))
          rw [parkingRun_succ_of_lt m y p hr_lt_n, ihr (Nat.le_of_lt hr_lt_n)]
          change parkingStep m (y jr) (p jr) _ = _
          rw [hpr, parkingStep_eq_some_iff (hy jr)]
          refine ⟨S + 1, by omega, by omega, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_union_right]
            refine ⟨?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro z hz1 hz2 <;>
              simp only [Finset.mem_Icc] at hz1 hz2 <;> omega
          · intro q hq1 hq2 ⟨_, hq_disj⟩
            exact Finset.disjoint_left.mp hq_disj
              (Finset.mem_Icc.mpr ⟨le_rfl, by have := hy jr; omega⟩)
              (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hq1, by omega⟩))
          · have hfilt_succ :
                (Finset.univ.filter fun j : Fin n ↦ j.1 < r + 1 ∧ j ≠ i₁) =
                  insert jr (Finset.univ.filter fun j : Fin n ↦ j.1 < r ∧ j ≠ i₁) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, jr, i₁]; omega
            have hsum_succ :
                (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r + 1 ∧ j ≠ i₁), y j) =
                  S + y jr := by rw [hfilt_succ, Finset.sum_insert (by simp [jr]), add_comm]
            rw [hsum_succ]; ext z; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [parkingOutcome_def, hrun_mid n hn le_rfl]
      have hfilt_n : (Finset.univ.filter fun j : Fin n ↦ j.1 < n ∧ j ≠ i₁) =
          Finset.univ.erase i₁ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Fin.is_lt, ne_eq, and_true]
      rw [hfilt_n, ← heq]; rfl
  · change (parkingOutcome y p).isSome = true
    rw [parkingOutcome_def, parkingRun_eq_some_Icc_of_le_prefix_sum le_rfl (fun i _ ↦ ?_)
      (Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _)]
    · rfl
    · refine ⟨hy i, (hp_bnd i).1, ?_⟩
      change (if i = k then 1 + y i₁ else 1) ≤ _; split_ifs with hik
      · subst hik
        have h1_le : y i₁ ≤ ∑ j ∈ Finset.univ.filter (· < i), y j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [i₁]; omega)⟩)
        omega
      · exact Nat.le_add_right 1 _

/-- Direct necessary condition for any nonempty positive car length vector `y : Fin n → ℕ`
(`0 < n`) to be minimally invariant: every subsequent car length strictly exceeds `y 0`, and any
second coordinate `y 1` cannot equal the sum of all other car lengths. -/
theorem necc_of_isMinimallyInvariant_forall {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) (hmin : IsMinimallyInvariant y) :
    (∀ j : Fin n, 0 < j.1 → y ⟨0, hn⟩ < y j) ∧
      ∀ i : Fin n, i.1 = 1 → y i ≠ ∑ j ∈ Finset.univ.erase i, y j := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · obtain rfl : n = 1 := h1.symm
    exact ⟨fun j hj ↦ absurd hj (by have := j.2; omega),
      fun i hi ↦ absurd hi (by have := i.2; omega)⟩
  · refine ⟨necc_min_of_exists_le hn2 hy hmin, fun i hi ↦ ?_⟩
    have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi
    rw [hi_eq]; exact necc_min_of_eq_sum_erase hn2 hy hmin

/-- Direct necessary condition for minimal invariance in `Finset.min'` form: for `2 ≤ n` and
positive car lengths `y : Fin n → ℕ`, minimal invariance implies `y 0 < min_{j ≠ 0} y j` and
`y 1 ≠ ∑_{j ≠ 1} y j`. -/
theorem necc_of_isMinimallyInvariant {n : ℕ} {y : Fin n → ℕ}
    (hn : 2 ≤ n) (hy : ∀ i, 0 < y i) (hmin : IsMinimallyInvariant y) :
    y ⟨0, by omega⟩ < ((Finset.univ.erase ⟨0, by omega⟩).image y).min'
      ⟨y ⟨1, by omega⟩, Finset.mem_image_of_mem y
        (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)⟩ ∧
      y ⟨1, by omega⟩ ≠ ∑ j ∈ Finset.univ.erase ⟨1, by omega⟩, y j := by
  obtain ⟨h1, h2⟩ := necc_of_isMinimallyInvariant_forall (by omega) hy hmin
  refine ⟨(Finset.lt_min'_iff _ _).mpr ?_, h2 ⟨1, by omega⟩ rfl⟩
  intro b hb; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  exact h1 j (Nat.pos_of_ne_zero fun hz ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hz))

/-- Non-vacuity witness for minimal invariance on `Fin 3`: `![1, 4, 6]` is minimally invariant. -/
theorem isMinimallyInvariant_example_146 : IsMinimallyInvariant ![1, 4, 6] := by
  have hy : ∀ i : Fin 3, 0 < (![1, 4, 6] : Fin 3 → ℕ) i := by decide
  rw [isMinimallyInvariant_iff]; ext x
  simp only [mem_invariantParkingAssortments, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ isInvariantParkingAssortment_const_one hy⟩
  let xs := x ∘ Tuple.sort x
  have hxs_inv : IsInvariantParkingAssortment ![1, 4, 6] xs :=
    (isInvariantParkingAssortment_comp_equiv ![1, 4, 6] x (Tuple.sort x)).mpr hx
  have hxs_pa := hxs_inv.isParkingAssortment; have hxs_mono := Tuple.monotone_sort x
  obtain ⟨i₀, hi₀⟩ := exists_eq_one_of_isParkingAssortment (by decide) hy hxs_pa
  have hxs0 : xs 0 = 1 := by
    have h1 : (x ∘ Tuple.sort x) 0 ≤ (x ∘ Tuple.sort x) i₀ := hxs_mono (Fin.zero_le i₀)
    have h2 : 1 ≤ (x ∘ Tuple.sort x) 0 := hxs_pa.one_le 0
    have hi₀' : (x ∘ Tuple.sort x) i₀ = 1 := hi₀
    change (x ∘ Tuple.sort x) 0 = 1; omega
  let b := xs 1; let c := xs 2
  have hxs_vec : xs = ![1, b, c] := by ext i; fin_cases i <;> simp [hxs0, b, c]
  have hrem2 : IsInvariantParkingAssortment ![1, 4] ![1, b] := by
    have hr := isInvariantParkingAssortment_tupleRemove_of_max hy hxs_inv
      (k := (2 : Fin 3)) (fun i ↦ hxs_mono (Fin.le_last i))
    have h1 : Fin.init (![1, 4, 6] : Fin 3 → ℕ) = ![1, 4] := by ext j; fin_cases j <;> rfl
    have h2 : tupleRemove (2 : Fin 3) xs = ![1, b] := by rw [hxs_vec]; ext j; fin_cases j <;> rfl
    rwa [h1, h2] at hr
  have hb_ge : 1 ≤ b := hrem2.isParkingAssortment.one_le 1
  have hb_le : b ≤ 2 := by
    have hpa := hrem2.isParkingAssortment
    have hbnd := (isParkingAssortment_of_monotone_iff (by decide : ∀ j : Fin 2, 0 < ![1, 4] j)
      (isParkingAssortment_iff.mp hpa).1 (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all)).mp hpa 1
    simpa [show (1 + ∑ j ∈ Finset.univ.filter (· < (1 : Fin 2)), (![1, 4] : Fin 2 → ℕ) j) = 2 by
      decide] using hbnd
  have hb_eq : b = 1 := by
    interval_cases b; · rfl
    · have hswap := isInvariantParkingAssortment_iff.mp hrem2 (Equiv.swap (0 : Fin 2) 1)
      rw [show ((![1, 2] : Fin 2 → ℕ) ∘ Equiv.swap (0 : Fin 2) 1) = ![2, 1] by
        ext j; fin_cases j <;> rfl] at hswap
      exact absurd hswap (by decide)
  have hc_ge : 1 ≤ c := hxs_pa.one_le 2
  have hc_le : c ≤ 6 := by
    have hbnd := (isParkingAssortment_of_monotone_iff hy
      (isParkingAssortment_iff.mp hxs_pa).1 hxs_mono).mp hxs_pa 2
    simpa [c, show (1 + ∑ j ∈ Finset.univ.filter (· < (2 : Fin 3)), (![1, 4, 6] : Fin 3 → ℕ) j) =
      6 by decide] using hbnd
  have hc11 : IsParkingAssortment ![1, 4, 6] ![c, 1, 1] := by
    have h := isInvariantParkingAssortment_iff.mp hxs_inv (Equiv.swap (0 : Fin 3) 2)
    rwa [show (xs ∘ Equiv.swap (0 : Fin 3) 2) = ![c, 1, 1] by
      rw [hxs_vec, hb_eq]; ext i; fin_cases i <;> rfl] at h
  have h1c1 : IsParkingAssortment ![1, 4, 6] ![1, c, 1] := by
    have h := isInvariantParkingAssortment_iff.mp hxs_inv (Equiv.swap (1 : Fin 3) 2)
    rwa [show (xs ∘ Equiv.swap (1 : Fin 3) 2) = ![1, c, 1] by
      rw [hxs_vec, hb_eq]; ext i; fin_cases i <;> rfl] at h
  have hc_eq : c = 1 := by
    interval_cases c; · rfl
    all_goals first | exact absurd hc11 (by decide) | exact absurd h1c1 (by decide)
  have hxs_one : xs = fun _ ↦ 1 := by rw [hxs_vec, hb_eq, hc_eq]; ext i; fin_cases i <;> rfl
  ext i; rw [show x i = xs ((Tuple.sort x).symm i) by simp [xs], hxs_one]

/-! ### Almost-constant car length vectors `(b, a^{n-1})` -/

/-- The almost-constant car length vector `(b, a^{n-1}) : Fin n → ℕ`, equal to `b` at index `0`
and `a` at all later indices. -/
@[expose]
def almostConstant (n b a : ℕ) : Fin n → ℕ := fun i ↦ if i.1 = 0 then b else a

theorem almostConstant_def (n b a : ℕ) :
    almostConstant n b a = fun i ↦ if i.1 = 0 then b else a := by rfl

@[grind =]
theorem almostConstant_apply (n b a : ℕ) (i : Fin n) :
    almostConstant n b a i = if i.1 = 0 then b else a := by rfl

@[simp]
theorem almostConstant_zero (n b a : ℕ) : almostConstant (n + 1) b a 0 = b := by rfl

@[simp]
theorem almostConstant_succ (n b a : ℕ) (i : Fin n) :
    almostConstant (n + 1) b a i.succ = a := by simp [almostConstant_apply]

/-- Every entry of `Combinatorics.almostConstant n b a` is positive whenever `0 < b` and
`0 < a`. -/
theorem almostConstant_pos {n b a : ℕ} (hb : 0 < b) (ha : 0 < a) (i : Fin n) :
    0 < almostConstant n b a i := by
  rw [almostConstant_apply]; split_ifs <;> assumption

/-- Total street length `∑ i, almostConstant n b a i = b + (n - 1) * a` for `0 < n`. -/
theorem sum_almostConstant {n b a : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, almostConstant n b a i = b + (n - 1) * a := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨k, rfl⟩
  rw [Fin.sum_univ_succ]; simp

@[simp]
theorem almostConstant_self (n a : ℕ) : almostConstant n a a = fun _ ↦ a := by
  ext i; simp [almostConstant_apply]

/-! ### Congruence and order-statistic bounds for almost-constant car lengths -/

/-- Any permutation-invariant parking assortment `x` for `almostConstant n b a` (`2 ≤ n`,
`0 < b`, `0 < a`) satisfies `x i ≡ 1 [MOD a]` for every `i : Fin n`. -/
theorem modEq_one_of_isInvariantParkingAssortment_almostConstant
    {n b a : ℕ} {x : Fin n → ℕ} (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a)
    (hx : IsInvariantParkingAssortment (almostConstant n b a) x) (i : Fin n) :
    x i ≡ 1 [MOD a] := by
  let σ := Equiv.swap ⟨0, by omega⟩ i
  have hpa := isInvariantParkingAssortment_iff.mp hx σ
  have hy : ∀ j : Fin n, 0 < almostConstant n b a j := almostConstant_pos hb ha
  obtain ⟨pos, _, hle, hub, hpair, hunion, hmin⟩ :=
    exists_parkedPositions_of_isParkingAssortment hy hpa
  let i₀ : Fin n := ⟨0, by omega⟩
  have hpref0 : (x ∘ σ) i₀ = x i := by simp [σ, i₀]
  have h1_le_xi : 1 ≤ x i := hpref0 ▸ hpa.one_le i₀
  have hpos0_eq : pos i₀ = x i := by
    refine le_antisymm ?_ (hpref0 ▸ hle i₀)
    by_contra hlt; refine hmin i₀ (x i) (hpref0 ▸ le_rfl) (not_le.mp hlt) ⟨?_, ?_⟩
    · have hub0 := hub i₀
      rw [show almostConstant n b a i₀ = b by simp [almostConstant_apply, i₀]] at hub0 ⊢; omega
    · have hfilt0 : (Finset.univ.filter (· < i₀)) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; exact Fin.le_def.mpr (Nat.zero_le j.1)
      simp [hfilt0]
  have hxi_le_m : x i ≤ ∑ j, almostConstant n b a j := hpref0 ▸ hpa.le_sum i₀
  let pre := Finset.univ.filter fun j : Fin n ↦ j ≠ i₀ ∧ pos j < x i
  have hpart : Finset.Icc 1 (x i - 1) =
      pre.biUnion fun j ↦ Finset.Icc (pos j) (pos j + almostConstant n b a j - 1) := by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, pre]
    constructor
    · intro hq; obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
      have hq_all : q ∈ Finset.Icc 1 (∑ j, almostConstant n b a j) :=
        Finset.mem_Icc.mpr ⟨hq1, hq2.trans ((Nat.sub_le _ _).trans hxi_le_m)⟩
      rw [← hunion, Finset.mem_biUnion] at hq_all; obtain ⟨j, _, hqj⟩ := hq_all
      have hj_ne : j ≠ i₀ := by rintro rfl; have := (Finset.mem_Icc.mp hqj).1; omega
      exact ⟨j, ⟨hj_ne, by have := (Finset.mem_Icc.mp hqj).1; omega⟩, hqj⟩
    · rintro ⟨j, ⟨hj_ne, hj_lt⟩, hqj⟩
      have hdisj := hpair hj_ne; have hqj_mem := Finset.mem_Icc.mp hqj
      have hleft : 1 ≤ pos j := (hpa.one_le j).trans (hle j)
      have hright : pos j + almostConstant n b a j - 1 < x i := by
        by_contra hge
        have hmem1 : x i ≤ pos j + almostConstant n b a j - 1 := not_lt.mp hge
        have hyj : almostConstant n b a j = a := by
          rw [almostConstant_apply]; split_ifs with h0
          · exact absurd (Fin.ext h0) hj_ne
          · rfl
        have hyi0 : almostConstant n b a i₀ = b := by simp [almostConstant_apply, i₀]
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_Icc.mpr ⟨Nat.le_of_lt hj_lt, hmem1⟩)
          (Finset.mem_Icc.mpr ⟨hpos0_eq.le, by rw [hpos0_eq, hyi0]; omega⟩)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard := congrArg Finset.card hpart
  rw [Nat.card_Icc, show x i - 1 + 1 - 1 = x i - 1 by omega,
    Finset.card_biUnion (fun _ _ _ _ hne ↦ hpair hne)] at hcard
  have hsum_pre : (∑ j ∈ pre, (Finset.Icc (pos j) (pos j + almostConstant n b a j - 1)).card) =
      pre.card * a := by
    calc _ = ∑ _ ∈ pre, a := Finset.sum_congr rfl fun j hj ↦ by
            have hj_ne : j ≠ i₀ := (Finset.mem_filter.mp hj).2.1
            have hyj : almostConstant n b a j = a := by
              rw [almostConstant_apply]; split_ifs with h0
              · exact absurd (Fin.ext h0) hj_ne
              · rfl
            rw [Nat.card_Icc, hyj]; omega
      _ = pre.card * a := by rw [Finset.sum_const, smul_eq_mul]
  rw [hsum_pre] at hcard
  exact ((Nat.modEq_iff_dvd' h1_le_xi).mpr ⟨pre.card, by linarith⟩).symm

/-- Any permutation-invariant parking assortment `x` for `almostConstant n b a` (`2 ≤ n`,
`0 < b`, `0 < a`) satisfies the order-statistic bound `(x ∘ Tuple.sort x) i ≤ 1 + i.1 * a`. -/
theorem sort_le_of_isInvariantParkingAssortment_almostConstant
    {n b a : ℕ} {x : Fin n → ℕ} (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a)
    (hx : IsInvariantParkingAssortment (almostConstant n b a) x) (i : Fin n) :
    (x ∘ Tuple.sort x) i ≤ 1 + i.1 * a := by
  let xs := x ∘ Tuple.sort x
  have hxs_inv :=
    (isInvariantParkingAssortment_comp_equiv (almostConstant n b a) x (Tuple.sort x)).mpr hx
  have hxs_mono := Tuple.monotone_sort x
  let i₀ : Fin n := ⟨0, by omega⟩; let σ := Equiv.swap i₀ i
  have hpa := isInvariantParkingAssortment_iff.mp hxs_inv σ
  have hy : ∀ j : Fin n, 0 < almostConstant n b a j := almostConstant_pos hb ha
  obtain ⟨pos, _, hle, hub, hpair, _, _⟩ := exists_parkedPositions_of_isParkingAssortment hy hpa
  let S : Finset (Fin n) := insert i₀ (Finset.univ.filter fun k : Fin n ↦ i < k)
  have hi₀_not : i₀ ∉ Finset.univ.filter (fun k : Fin n ↦ i < k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, i₀]
    exact Fin.le_def.mpr (Nat.zero_le i.1)
  have hS_sub : S.biUnion (fun k ↦ Finset.Icc (pos k) (pos k + almostConstant n b a k - 1)) ⊆
      Finset.Icc (xs i) (∑ j, almostConstant n b a j) := by
    intro q hq; rw [Finset.mem_biUnion] at hq; obtain ⟨k, hk, hqk⟩ := hq
    have hk_ge : xs i ≤ (xs ∘ σ) k := by
      rcases Finset.mem_insert.mp hk with rfl | hk_gt
      · simp [σ]
      · have hik : i < k := (Finset.mem_filter.mp hk_gt).2
        have hkne0 : k ≠ i₀ := fun h ↦ by
          have : k.1 = 0 := congrArg Fin.val h; have : i.1 < k.1 := Fin.lt_def.mp hik; omega
        have hle_ik : xs i ≤ xs k := hxs_mono (le_of_lt hik)
        rwa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hkne0 (ne_of_gt hik)]
    have hqk_mem := Finset.mem_Icc.mp hqk
    exact Finset.mem_Icc.mpr ⟨(hk_ge.trans (hle k)).trans hqk_mem.1, hqk_mem.2.trans (hub k)⟩
  have hcard_le := Finset.card_le_card hS_sub
  rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ hpair hne),
    Finset.sum_insert hi₀_not] at hcard_le
  have hyi₀ : almostConstant n b a i₀ = b := by simp [almostConstant_apply, i₀]
  have hsum_gt : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), almostConstant n b a k) =
      (n - 1 - i.1) * a := by
    have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
        almostConstant n b a k = a := fun k hk ↦ by
      have hkpos : 0 < k.1 :=
        lt_of_le_of_lt (Nat.zero_le i.1) (Fin.lt_def.mp (Finset.mem_filter.mp hk).2)
      rw [almostConstant_apply]; split_ifs with h0
      · exact absurd h0 hkpos.ne'
      · rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]; congr 1
    rw [← Finset.card_range (n - 1 - i.1)]
    refine Finset.card_bij (fun k _ ↦ k.1 - (i.1 + 1))
      (fun k hk ↦ Finset.mem_range.mpr
        (by have hlt : i.1 < k.1 := Fin.lt_def.mp (Finset.mem_filter.mp hk).2
            have := k.2; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 : i.1 < k₁.1 := Fin.lt_def.mp (Finset.mem_filter.mp hk₁).2
        have h2 : i.1 < k₂.1 := Fin.lt_def.mp (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega))
      (fun r hr ↦ ⟨⟨i.1 + 1 + r, by have := Finset.mem_range.mp hr; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩,
        by simp⟩)
  have hsum_bi : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
        (Finset.Icc (pos k) (pos k + almostConstant n b a k - 1)).card) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), almostConstant n b a k :=
    Finset.sum_congr rfl fun k _ ↦ by have := hy k; rw [Nat.card_Icc]; omega
  rw [hsum_bi, hsum_gt] at hcard_le; simp only [Nat.card_Icc] at hcard_le
  rw [hyi₀, show pos i₀ + b - 1 + 1 - pos i₀ = b by omega,
    sum_almostConstant (by omega)] at hcard_le
  have hmul : (n - 1) * a = (n - 1 - i.1) * a + i.1 * a := by
    rw [← add_mul, Nat.sub_add_cancel (Nat.le_sub_one_of_lt i.2)]
  have hσ_eq : (xs ∘ σ) i₀ = xs i := by simp [σ]
  have hxi_le_m : xs i ≤ b + (n - 1) * a := by
    have hle0 : (xs ∘ σ) i₀ ≤ ∑ j, almostConstant n b a j := hpa.le_sum i₀
    rw [hσ_eq, sum_almostConstant (by omega)] at hle0; exact hle0
  rw [hmul] at hcard_le; change xs i ≤ 1 + i.1 * a; omega

/-! ### Shared order-statistic & unified block-decomposition engine -/

private lemma mem_image_one_add_mul_iff {v M a : ℕ} (ha : 0 < a) :
    v ∈ (Finset.Icc 1 (M + 1)).image (fun k ↦ 1 + (k - 1) * a) ↔
      1 ≤ v ∧ v ≡ 1 [MOD a] ∧ v ≤ 1 + M * a := by
  constructor
  · rintro hv; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    refine ⟨by omega, ?_, Nat.add_le_add_left (Nat.mul_le_mul_right a (by omega)) 1⟩
    change (1 + (k - 1) * a) % a = 1 % a; rw [Nat.add_mul_mod_self_right]
  · rintro ⟨hv1, hmod, hv2⟩
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hv1).mp hmod.symm; rw [ht] at hv2
    have hta : t ≤ M := by
      have hmul : a * t ≤ M * a := by omega
      rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul ha
    exact Finset.mem_image.mpr
      ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [ht, mul_comm]⟩

private lemma almostConstant_forward {n b a : ℕ} {x : Fin n → ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a)
    (hx : IsInvariantParkingAssortment (almostConstant n b a) x) (i : Fin n) :
    (x ∘ Tuple.sort x) i ∈ (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a) := by
  rw [mem_image_one_add_mul_iff ha]
  exact ⟨hx.isParkingAssortment.one_le (Tuple.sort x i),
    modEq_one_of_isInvariantParkingAssortment_almostConstant hn hb ha hx (Tuple.sort x i),
    sort_le_of_isInvariantParkingAssortment_almostConstant hn hb ha hx i⟩

private lemma exists_shift_params_of_sort_mem {n a : ℕ} {x : Fin n → ℕ} {M : Fin n → ℕ}
    (ha : 0 < a)
    (hmem : ∀ i : Fin n, (x ∘ Tuple.sort x) i ∈
      (Finset.Icc 1 (M i + 1)).image (fun k ↦ 1 + (k - 1) * a)) :
    ∃ t : Fin n → ℕ, (∀ j : Fin n, x j = 1 + t j * a) ∧
      ∀ i : Fin n, t (Tuple.sort x i) ≤ M i := by
  refine ⟨fun j ↦ (x j - 1) / a, fun j ↦ ?_, fun i ↦ ?_⟩
  · have h := (mem_image_one_add_mul_iff ha).mp (hmem ((Tuple.sort x).symm j))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add h.1).mp h.2.1.symm
    have hdiv : (x j - 1) / a = t := by rw [ht, Nat.add_sub_cancel_left, Nat.mul_div_right _ ha]
    change x j = 1 + ((x j - 1) / a) * a; rw [hdiv]; linarith
  · have h := (mem_image_one_add_mul_iff ha).mp (hmem i)
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add h.1).mp h.2.1.symm
    have hdiv : (x (Tuple.sort x i) - 1) / a = t := by
      change ((x ∘ Tuple.sort x) i - 1) / a = t
      rw [ht, Nat.add_sub_cancel_left, Nat.mul_div_right _ ha]
    change (x (Tuple.sort x i) - 1) / a ≤ M i; rw [hdiv]
    have hmul : a * t ≤ M i * a := by linarith [h.2.2]
    rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul ha

private lemma card_filter_ge_le_sub {n a : ℕ} {x t : Fin n → ℕ} (ha : 0 < a)
    (ht_eq : ∀ j : Fin n, x j = 1 + t j * a)
    (hsort : ∀ i : Fin n, (x ∘ Tuple.sort x) i ≤ 1 + i.1 * a) {q : ℕ} (hq : q < n) :
    (Finset.univ.filter fun j : Fin n ↦ q + 1 ≤ t j).card ≤ n - (q + 1) := by
  let leq := Finset.univ.filter fun j : Fin n ↦ t j ≤ q
  let geq := Finset.univ.filter fun j : Fin n ↦ q + 1 ≤ t j
  have hpart : leq.card + geq.card = n := by
    have heq : geq = Finset.univ.filter fun j : Fin n ↦ ¬ t j ≤ q := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, geq]; omega
    rw [heq, Finset.card_filter_add_card_filter_not]; simp
  have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ q).map
      (Tuple.sort x).toEmbedding ⊆ leq := by
    intro j hj; rw [Finset.mem_map] at hj; obtain ⟨i, hi, rfl⟩ := hj
    have hxs := hsort i; change x (Tuple.sort x i) ≤ 1 + i.1 * a at hxs
    rw [ht_eq (Tuple.sort x i)] at hxs
    have hle_i : i.1 ≤ q := (Finset.mem_filter.mp hi).2
    have htmul : t (Tuple.sort x i) * a ≤ q * a := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_mul_le_mul_right htmul ha⟩
  have hcard_range : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ q).card = q + 1 := by
    rw [← Finset.card_range (q + 1)]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩,
        rfl⟩)
  have hleq_ge : q + 1 ≤ leq.card := by
    have hc := Finset.card_le_card hsub; rwa [Finset.card_map, hcard_range] at hc
  change geq.card ≤ n - (q + 1); omega

private lemma card_pre_ge_of_tail {n qu : ℕ} {F : Finset (Fin n)} {qOf : Fin n → ℕ}
    (htail : ∀ q, qu < q → q < n - 1 → ∃ j ∈ F, qOf j = q) :
    n - 2 - qu ≤ (Finset.univ.filter fun j : Fin n ↦ j ∈ F ∧ qu < qOf j).card := by
  have hsub : Finset.Ico (qu + 1) (n - 1) ⊆
      (Finset.univ.filter fun j : Fin n ↦ j ∈ F ∧ qu < qOf j).image qOf := fun q hq ↦ by
    obtain ⟨j, hjF, hjq⟩ := htail q (Finset.mem_Ico.mp hq).1 (Finset.mem_Ico.mp hq).2
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hjF, hjq.symm ▸ (Finset.mem_Ico.mp hq).1⟩, hjq⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Ico] at hc; omega

private noncomputable def acBlock (b a t₀ q : ℕ) : Finset ℕ :=
  if q < t₀ then Finset.Icc (1 + q * a) ((q + 1) * a)
  else Finset.Icc (1 + b + q * a) (b + (q + 1) * a)

private lemma acBlock_disjoint_center (b a t₀ q : ℕ) :
    Disjoint (acBlock b a t₀ q) (Finset.Icc (1 + t₀ * a) (t₀ * a + b)) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2; simp only [acBlock] at hp1
  split_ifs at hp1 <;> simp only [Finset.mem_Icc] at hp1 hp2 <;> nlinarith

private lemma acBlock_pairwise_disjoint {b a t₀ q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
    Disjoint (acBlock b a t₀ q₁) (acBlock b a t₀ q₂) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2; simp only [acBlock] at hp1 hp2
  rcases lt_or_gt_of_ne hne with hlt | hgt <;>
    split_ifs at hp1 hp2 <;> simp only [Finset.mem_Icc] at hp1 hp2 <;> nlinarith

private lemma mem_center_or_acBlock {n b a t₀ p : ℕ} (ha : 0 < a)
    (ht₀ : t₀ ≤ n - 1) (hp1 : 1 ≤ p) (hp2 : p ≤ b + (n - 1) * a) :
    p ∈ Finset.Icc (1 + t₀ * a) (t₀ * a + b) ∨ ∃ q < n - 1, p ∈ acBlock b a t₀ q := by
  rcases le_or_gt p (t₀ * a) with hleft | hmid
  · have hq_lt : (p - 1) / a < t₀ := (Nat.div_lt_iff_lt_mul ha).mpr (by omega)
    refine Or.inr ⟨(p - 1) / a, hq_lt.trans_le ht₀, ?_⟩
    simp only [acBlock, hq_lt, ↓reduceIte, Finset.mem_Icc]
    have h1 := Nat.div_mul_le_self (p - 1) a; have h2 := Nat.lt_div_mul_add ha (a := p - 1)
    rw [add_mul, one_mul]; omega
  · rcases le_or_gt p (t₀ * a + b) with hcent | hright
    · exact Or.inl (Finset.mem_Icc.mpr ⟨by omega, hcent⟩)
    · have hq_ge : t₀ ≤ (p - b - 1) / a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
      refine Or.inr ⟨(p - b - 1) / a, (Nat.div_lt_iff_lt_mul ha).mpr (by omega), ?_⟩
      simp only [acBlock, not_lt.mpr hq_ge, ↓reduceIte, Finset.mem_Icc]
      have h1 := Nat.div_mul_le_self (p - b - 1) a
      have h2 := Nat.lt_div_mul_add ha (a := p - b - 1)
      rw [add_mul, one_mul]; omega

private lemma isParkingAssortment_almostConstant_of_startQ {n b a : ℕ} {x t : Fin n → ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a)
    (ht_eq : ∀ j : Fin n, x j = 1 + t j * a) (ht_ub : ∀ j : Fin n, t j ≤ n - 1)
    (hx_ub : ∀ j : Fin n, x j ≤ b + (n - 1) * a) (startQ : Fin n → ℕ)
    (hx_le_start : ∀ j : Fin n, 1 ≤ j.1 →
      x j ≤ if startQ j < t ⟨0, by omega⟩ then 1 + startQ j * a else 1 + b + startQ j * a)
    (hstart_of_mem : ∀ (j : Fin n) (q p : ℕ), 1 ≤ j.1 →
      p ∈ acBlock b a (t ⟨0, by omega⟩) q → x j ≤ p → startQ j ≤ q)
    (hstart_pig : ∀ (qu : ℕ) (jk : Fin n) (F : Finset (Fin n)) (qOf : Fin n → ℕ),
      1 ≤ jk.1 → F = (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < jk.1) →
      qu < n - 1 → qu < startQ jk →
      (∀ q, qu < q → q < n - 1 → ∃ j ∈ F, qOf j = q) →
      (∀ j ∈ F, qu < qOf j → qu < startQ j) → False) :
    IsParkingAssortment (almostConstant n b a) x := by
  let m := ∑ j : Fin n, almostConstant n b a j
  have hm_eq : m = b + (n - 1) * a := sum_almostConstant (by omega)
  rw [isParkingAssortment_iff]
  refine ⟨fun i ↦ ⟨by rw [ht_eq i]; omega, (hx_ub i).trans_eq hm_eq.symm⟩, ?_⟩
  let t₀ := t ⟨0, by omega⟩; let C := Finset.Icc (1 + t₀ * a) (t₀ * a + b)
  let leftEnd : ℕ → ℕ := fun q ↦ if q < t₀ then 1 + q * a else 1 + b + q * a
  have hstep_ind : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ (Q : Finset ℕ) (qOf : Fin n → ℕ),
        let F := Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < k
        Q = F.image qOf ∧ Set.InjOn qOf F ∧ (∀ j ∈ F, qOf j < n - 1) ∧
        parkingRun m (almostConstant n b a) x k = some (C ∪ Q.biUnion (acBlock b a t₀)) ∧
        (∀ j ∈ F, ∀ q, q < qOf j → q ∉ Q → q < startQ j) := by
    intro k hk1 hkn; induction k, hk1 using Nat.le_induction with
    | base =>
      refine ⟨∅, fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_⟩
      · ext q; simp only [Finset.notMem_empty, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, false_iff, not_exists]
        intro j hj; omega
      · intro j₁ hj₁ j₂ _ _; simp only [Finset.mem_coe, Finset.mem_filter] at hj₁; omega
      · intro j hj; simp only [Finset.mem_filter] at hj; omega
      · have ht0_mul : t₀ * a ≤ (n - 1) * a := Nat.mul_le_mul_right a (ht_ub ⟨0, by omega⟩)
        rw [parkingRun_succ_of_lt m _ x (by omega), parkingRun_zero,
          show almostConstant n b a ⟨0, by omega⟩ = b by simp [almostConstant_apply],
          ht_eq ⟨0, by omega⟩, parkingStep_eq_some_of_disjoint hb
            (by rw [hm_eq]; change 1 + t₀ * a + b - 1 ≤ _; omega) (Finset.disjoint_empty_right _),
          Finset.empty_union, Option.some.injEq, Finset.biUnion_empty, Finset.union_empty]
        change Finset.Icc (1 + t₀ * a) (1 + t₀ * a + b - 1) = Finset.Icc (1 + t₀ * a) (t₀ * a + b)
        congr 1; omega
      · intro j hj; simp only [Finset.mem_filter] at hj; omega
    | succ k hk1 ih =>
      have hkn_lt : k < n := hkn; let jk : Fin n := ⟨k, hkn_lt⟩
      obtain ⟨Q, qOf, hQ_eq, hqOf_inj, hqOf_lt, hrun_k, hqOf_min⟩ := ih (Nat.le_of_lt hkn_lt)
      let F := Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < k
      have hF_card : F.card = k - 1 := by
        rw [← Finset.card_range (k - 1)]
        refine Finset.card_bij (fun j _ ↦ j.1 - 1)
          (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
          (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
            have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega))
          (fun r hr ↦ ⟨⟨r + 1, by have := Finset.mem_range.mp hr; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by have hr' := Finset.mem_range.mp hr; dsimp; omega⟩, by simp⟩)
      have hQ_card : Q.card = k - 1 := by rw [hQ_eq, Finset.card_image_of_injOn hqOf_inj, hF_card]
      let cand := Finset.Ico (startQ jk) (n - 1) \ Q
      have hcand_ne : cand.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hrem_ne : (Finset.range (n - 1) \ Q).Nonempty := by
          by_contra hrem
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
          have hc := Finset.card_le_card hrem; rw [Finset.card_range, hQ_card] at hc; omega
        set qu := (Finset.range (n - 1) \ Q).max' hrem_ne
        have hqu_mem := Finset.mem_sdiff.mp (Finset.max'_mem _ hrem_ne)
        have hqu_lt : qu < n - 1 := Finset.mem_range.mp hqu_mem.1
        have hqu_not_Q : qu ∉ Q := hqu_mem.2
        have hqu_lt_s : qu < startQ jk := by
          by_contra hge; exact hqu_not_Q (hempty (Finset.mem_Ico.mpr ⟨not_lt.mp hge, hqu_lt⟩))
        have htail : ∀ q, qu < q → q < n - 1 → ∃ j ∈ F, qOf j = q := fun q hq1 hq2 ↦ by
          have hqQ : q ∈ Q := by
            by_contra hq_not
            exact not_le_of_gt hq1 (Finset.le_max' _ q
              (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hq2, hq_not⟩))
          rw [hQ_eq, Finset.mem_image] at hqQ; exact hqQ
        exact hstart_pig qu jk F qOf (by dsimp [jk]; omega) rfl hqu_lt hqu_lt_s htail
          (fun j hj hqj ↦ hqOf_min j hj qu hqj hqu_not_Q)
      set q₀ := cand.min' hcand_ne; have hq₀_mem := Finset.min'_mem cand hcand_ne
      have hq₀_Ico := (Finset.mem_sdiff.mp hq₀_mem).1
      have hq₀_ge : startQ jk ≤ q₀ := (Finset.mem_Ico.mp hq₀_Ico).1
      have hq₀_lt : q₀ < n - 1 := (Finset.mem_Ico.mp hq₀_Ico).2
      have hq₀_not_Q : q₀ ∉ Q := (Finset.mem_sdiff.mp hq₀_mem).2
      have hx_le_leftEnd : x jk ≤ leftEnd q₀ := by
        have h1 := hx_le_start jk (by dsimp [jk]; omega)
        dsimp [leftEnd]; split_ifs at h1 ⊢ with hq₀ hjk_t0
        · exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right a hq₀_ge) 1)
        · omega
        · nlinarith
        · exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right a hq₀_ge) _)
      have hstep_k : parkingStep m (almostConstant n b a jk) (x jk)
          (some (C ∪ Q.biUnion (acBlock b a t₀))) =
          some (C ∪ (insert q₀ Q).biUnion (acBlock b a t₀)) := by
        have hyk : almostConstant n b a jk = a := by
          rw [almostConstant_apply]; split_ifs with h0
          · exfalso; dsimp [jk] at h0; omega
          · rfl
        rw [hyk, parkingStep_eq_some_iff ha]
        have hblock_eq : Finset.Icc (leftEnd q₀) (leftEnd q₀ + a - 1) = acBlock b a t₀ q₀ := by
          dsimp [leftEnd, acBlock]; split_ifs <;> (congr 1; rw [add_mul, one_mul]; omega)
        refine ⟨leftEnd q₀, hx_le_leftEnd, ?_, ?_, ?_, ?_⟩
        · rw [hm_eq]; have hmul : (q₀ + 1) * a ≤ (n - 1) * a := Nat.mul_le_mul_right a (by omega)
          rw [add_mul, one_mul] at hmul; dsimp [leftEnd]; split_ifs <;> omega
        · rw [hblock_eq, Finset.disjoint_union_right]
          refine ⟨acBlock_disjoint_center b a t₀ q₀, ?_⟩
          rw [Finset.disjoint_biUnion_right]; intro q hq
          exact acBlock_pairwise_disjoint (fun hEq ↦ hq₀_not_Q (hEq ▸ hq))
        · intro p hp1 hp2 ⟨_, hp_disj⟩
          have hp_ub : p ≤ b + (n - 1) * a := by
            have : leftEnd q₀ ≤ b + (n - 1) * a := by dsimp [leftEnd]; split_ifs <;> nlinarith
            omega
          have hp_ge1 : 1 ≤ p := by have := ht_eq jk; omega
          rcases mem_center_or_acBlock ha (ht_ub ⟨0, by omega⟩) hp_ge1 hp_ub with
            hpC | ⟨q, _, hp_blk⟩
          · exact Finset.disjoint_left.mp hp_disj (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
              (Finset.mem_union_left _ hpC)
          · have hq_ge : startQ jk ≤ q := hstart_of_mem jk q p (by dsimp [jk]; omega) hp_blk hp1
            have hq_lt_q₀ : q < q₀ := by
              rw [acBlock] at hp_blk; dsimp [leftEnd] at hp2
              split_ifs at hp_blk hp2 with hqt hq₀t hq₀t <;> simp only [Finset.mem_Icc] at hp_blk
              · by_contra hge; have := Nat.mul_le_mul_right a (not_lt.mp hge); omega
              · exact lt_of_lt_of_le hqt (not_lt.mp hq₀t)
              · have h1 := Nat.mul_le_mul_right a hq₀t.le
                have h2 := Nat.mul_le_mul_right a (not_lt.mp hqt)
                dsimp [t₀] at h1 h2; omega
              · by_contra hge; have := Nat.mul_le_mul_right a (not_lt.mp hge); omega
            have hq_in_Q : q ∈ Q := by
              by_contra hnotQ
              exact not_lt_of_ge (Finset.min'_le cand q
                (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ge, hq_lt_q₀.trans hq₀_lt⟩, hnotQ⟩))
                hq_lt_q₀
            exact Finset.disjoint_left.mp hp_disj (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq_in_Q, hp_blk⟩))
        · rw [hblock_eq, Finset.biUnion_insert, Finset.union_assoc]
          congr 1; exact Finset.union_comm _ _
      let F' := Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < k + 1
      have hF'_eq : F' = insert jk F := by
        ext j; simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff, jk]; omega
      have hjk_not_F : jk ∉ F := by simp [F, jk]
      let qOf' := Function.update qOf jk q₀
      have himg_eq : F'.image qOf' = insert q₀ (F.image qOf) := by
        rw [hF'_eq, Finset.image_insert]
        have hcongr : F.image qOf' = F.image qOf := Finset.image_congr fun j hj ↦ by
          have hj_ne : j ≠ jk := fun h ↦ by rw [h] at hj; exact hjk_not_F hj
          simp [qOf', Function.update_of_ne hj_ne]
        rw [show qOf' jk = q₀ from Function.update_self jk q₀ qOf, hcongr]
      refine ⟨insert q₀ Q, qOf', ?_, ?_, ?_, ?_, ?_⟩
      · rw [himg_eq, hQ_eq]
      · intro j₁ hj₁ j₂ hj₂ hEq
        have hj₁' : j₁ = jk ∨ j₁ ∈ F := by
          have hmem : j₁ ∈ F' := hj₁; rwa [hF'_eq, Finset.mem_insert] at hmem
        have hj₂' : j₂ = jk ∨ j₂ ∈ F := by
          have hmem : j₂ ∈ F' := hj₂; rwa [hF'_eq, Finset.mem_insert] at hmem
        rcases hj₁' with rfl | hj₁F <;> rcases hj₂' with rfl | hj₂F
        · rfl
        · have hj₂_ne : j₂ ≠ jk := fun h ↦ by rw [h] at hj₂F; exact hjk_not_F hj₂F
          simp only [qOf', Function.update_self, Function.update_of_ne hj₂_ne] at hEq
          have hmem : q₀ ∈ Finset.image qOf {j : Fin n | 1 ≤ j.1 ∧ j.1 < k} :=
            hEq ▸ Finset.mem_image_of_mem qOf hj₂F
          rw [← hQ_eq] at hmem; exact absurd hmem hq₀_not_Q
        · have hj₁_ne : j₁ ≠ jk := fun h ↦ by rw [h] at hj₁F; exact hjk_not_F hj₁F
          simp only [qOf', Function.update_self, Function.update_of_ne hj₁_ne] at hEq
          have hmem : q₀ ∈ Finset.image qOf {j : Fin n | 1 ≤ j.1 ∧ j.1 < k} :=
            hEq.symm ▸ Finset.mem_image_of_mem qOf hj₁F
          rw [← hQ_eq] at hmem; exact absurd hmem hq₀_not_Q
        · have hj₁_ne : j₁ ≠ jk := fun h ↦ by rw [h] at hj₁F; exact hjk_not_F hj₁F
          have hj₂_ne : j₂ ≠ jk := fun h ↦ by rw [h] at hj₂F; exact hjk_not_F hj₂F
          simp only [qOf', Function.update_of_ne hj₁_ne, Function.update_of_ne hj₂_ne] at hEq
          exact hqOf_inj hj₁F hj₂F hEq
      · intro j hj
        have hj' : j = jk ∨ j ∈ F := by
          have hmem : j ∈ F' := hj; rwa [hF'_eq, Finset.mem_insert] at hmem
        rcases hj' with rfl | hjF
        · simpa [qOf'] using hq₀_lt
        · have hj_ne : j ≠ jk := fun h ↦ by rw [h] at hjF; exact hjk_not_F hjF
          dsimp [qOf']; rw [Function.update_of_ne hj_ne]; exact hqOf_lt j hjF
      · rw [parkingRun_succ_of_lt m _ x hkn_lt, hrun_k]; exact hstep_k
      · intro j hj q hq_lt hq_not
        have hq_not_Q : q ∉ Q := fun h' ↦ hq_not (Finset.mem_insert_of_mem h')
        have hj' : j = jk ∨ j ∈ F := by
          have hmem : j ∈ F' := hj; rwa [hF'_eq, Finset.mem_insert] at hmem
        rcases hj' with rfl | hjF
        · simp only [qOf', Function.update_self] at hq_lt; by_contra hle
          exact not_lt_of_ge (Finset.min'_le cand q
            (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨not_lt.mp hle, hq_lt.trans hq₀_lt⟩,
              hq_not_Q⟩)) hq_lt
        · have hj_ne : j ≠ jk := fun h ↦ by rw [h] at hjF; exact hjk_not_F hjF
          dsimp [qOf'] at hq_lt; rw [Function.update_of_ne hj_ne] at hq_lt
          exact hqOf_min j hjF q hq_lt hq_not_Q
  obtain ⟨_, _, _, _, _, hrun_n, _⟩ := hstep_ind n (by omega) le_rfl
  rw [parkingOutcome_def, hrun_n]; rfl

private lemma pigeonhole_lt_t0 {n a qu : ℕ} {x t : Fin n → ℕ} (ha : 0 < a)
    (ht_eq : ∀ j : Fin n, x j = 1 + t j * a)
    (hsort_le : ∀ i : Fin n, (x ∘ Tuple.sort x) i ≤ 1 + i.1 * a)
    {jk : Fin n} (hjk_pos : 1 ≤ jk.1)
    {F : Finset (Fin n)} (hF : F = Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 < jk.1)
    {qOf : Fin n → ℕ} (hqu_lt : qu < n - 1)
    (hqu_t0 : qu < t ⟨0, by omega⟩) (hqu_tk : qu < t jk)
    (htail : ∀ q, qu < q → q < n - 1 → ∃ j ∈ F, qOf j = q)
    (hmin_t : ∀ j ∈ F, qu < qOf j → qu + 1 ≤ t j) : False := by
  let pre := Finset.univ.filter fun j : Fin n ↦ j ∈ F ∧ qu < qOf j
  have hcard_pre : n - 2 - qu ≤ pre.card := card_pre_ge_of_tail htail
  have hins : insert (⟨0, by omega⟩ : Fin n) (insert jk pre) ⊆
      Finset.univ.filter fun j : Fin n ↦ qu + 1 ≤ t j := fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hj1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqu_t0⟩
    · rcases Finset.mem_insert.mp hj1 with rfl | hj2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqu_tk⟩
      · obtain ⟨hjF, hqj⟩ := (Finset.mem_filter.mp hj2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin_t j hjF hqj⟩
  have hjk_not_pre : jk ∉ pre := by subst hF; simp [pre]
  have h0_not : (⟨0, by omega⟩ : Fin n) ∉ insert jk pre := by
    subst hF; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, pre]; omega
  have hc := Finset.card_le_card hins
  rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem hjk_not_pre] at hc
  have := card_filter_ge_le_sub ha ht_eq hsort_le (by omega : qu < n); omega

private lemma isParkingAssortment_almostConstant_of_le_b {n b a : ℕ} {x : Fin n → ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a)
    (hmem : ∀ i : Fin n, (x ∘ Tuple.sort x) i ∈
      (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a))
    (hle_b : ∀ i : Fin n, x i ≤ b) : IsParkingAssortment (almostConstant n b a) x := by
  obtain ⟨t, ht_eq, ht_ub⟩ := exists_shift_params_of_sort_mem ha hmem
  have hsort_le : ∀ i : Fin n, (x ∘ Tuple.sort x) i ≤ 1 + i.1 * a := fun i ↦
    ((mem_image_one_add_mul_iff ha).mp (hmem i)).2.2
  have ht_le_pred : ∀ j : Fin n, t j ≤ n - 1 := fun j ↦ by
    have h1 := ht_ub ((Tuple.sort x).symm j); simp only [Equiv.apply_symm_apply] at h1
    exact h1.trans (Nat.le_sub_one_of_lt ((Tuple.sort x).symm j).2)
  let t₀ := t ⟨0, by omega⟩
  refine isParkingAssortment_almostConstant_of_startQ hn hb ha ht_eq ht_le_pred
    (fun j ↦ (hle_b j).trans (Nat.le_add_right b _)) (fun j ↦ min (t j) t₀) ?_ ?_ ?_
  · intro j _; rw [ht_eq j]; split_ifs with hlt
    · have hle : t j ≤ min (t j) t₀ := by
        rcases le_or_gt (t j) t₀ with h | h
        · simp [h]
        · rw [min_eq_right h.le] at hlt; exact absurd hlt (lt_irrefl _)
      exact Nat.add_le_add_left (Nat.mul_le_mul_right a hle) 1
    · exact (ht_eq j ▸ hle_b j).trans (by omega)
  · intro j q p _ hp_blk hp_ge
    rw [acBlock] at hp_blk; split_ifs at hp_blk with hqt
    · rw [Finset.mem_Icc] at hp_blk; rw [ht_eq j] at hp_ge; by_contra hlt
      have h1 : q + 1 ≤ t j := (by omega : q + 1 ≤ min (t j) t₀).trans (min_le_left _ _)
      have : (q + 1) * a ≤ t j * a := Nat.mul_le_mul_right a h1; omega
    · exact min_le_of_right_le (not_lt.mp hqt)
  · intro qu jk F qOf hjk_pos hF hqu_lt hqu_s htail hmin_q
    exact pigeonhole_lt_t0 ha ht_eq hsort_le hjk_pos hF hqu_lt
      (lt_of_lt_of_le hqu_s (min_le_right _ _)) (lt_of_lt_of_le hqu_s (min_le_left _ _))
      htail (fun j hj hqj ↦ lt_of_lt_of_le (hmin_q j hj hqj) (min_le_left _ _))

private lemma isParkingAssortment_almostConstant_of_dvd {n b a : ℕ} {x : Fin n → ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hdvd : a ∣ b)
    (hmem : ∀ i : Fin n, (x ∘ Tuple.sort x) i ∈
      (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a)) :
    IsParkingAssortment (almostConstant n b a) x := by
  obtain ⟨h, rfl⟩ := hdvd
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hb; omega
  obtain ⟨t, ht_eq, ht_ub⟩ := exists_shift_params_of_sort_mem ha hmem
  have hsort_le : ∀ i : Fin n, (x ∘ Tuple.sort x) i ≤ 1 + i.1 * a := fun i ↦
    ((mem_image_one_add_mul_iff ha).mp (hmem i)).2.2
  have ht_le_pred : ∀ j : Fin n, t j ≤ n - 1 := fun j ↦ by
    have h1 := ht_ub ((Tuple.sort x).symm j); simp only [Equiv.apply_symm_apply] at h1
    exact h1.trans (Nat.le_sub_one_of_lt ((Tuple.sort x).symm j).2)
  let t₀ := t ⟨0, by omega⟩
  let startQ : Fin n → ℕ := fun j ↦ if t j < t₀ then t j else if t j < t₀ + h then t₀ else t j - h
  have hstart_le : ∀ j : Fin n, startQ j ≤ t j := fun j ↦ by dsimp [startQ]; split_ifs <;> omega
  refine isParkingAssortment_almostConstant_of_startQ hn hb ha ht_eq ht_le_pred
    (fun j ↦ by
      rw [ht_eq j]; have := ht_le_pred j
      calc 1 + t j * a ≤ (t j + 1) * a := by nlinarith
        _ ≤ (h + (n - 1)) * a := Nat.mul_le_mul_right a (by omega)
        _ = a * h + (n - 1) * a := by rw [add_mul, mul_comm h a])
    startQ ?_ ?_ ?_
  · intro j _; rw [ht_eq j]; change _ ≤ if startQ j < t₀ then _ else _
    by_cases h1 : t j < t₀
    · simp only [startQ, h1, ↓reduceIte]; exact le_rfl
    · by_cases h2 : t j < t₀ + h
      · have hnot : ¬ t₀ < t₀ := lt_irrefl _
        simp only [startQ, h1, h2, hnot, ↓reduceIte]
        have : t j * a ≤ (t₀ + h) * a := Nat.mul_le_mul_right a (by omega)
        rw [add_mul, mul_comm h a] at this; omega
      · have hge_t0 : ¬ t j - h < t₀ := by omega
        simp only [startQ, h1, h2, hge_t0, ↓reduceIte]
        have hadd : (t j - h) * a + a * h = t j * a := by
          rw [mul_comm a h, ← add_mul, Nat.sub_add_cancel (by omega)]
        omega
  · intro j q p _ hp_blk hp_ge
    rw [acBlock] at hp_blk; split_ifs at hp_blk with hqt
    · rw [Finset.mem_Icc] at hp_blk; rw [ht_eq j] at hp_ge; have : t j ≤ q := by
        by_contra hlt; have : (q + 1) * a ≤ t j * a := Nat.mul_le_mul_right a (by omega); omega
      exact (hstart_le j).trans this
    · rw [Finset.mem_Icc] at hp_blk; rw [ht_eq j] at hp_ge; dsimp [startQ]; split_ifs with h1 h2
      · omega
      · exact not_lt.mp hqt
      · have hp2 : p ≤ a * h + (q + 1) * a := hp_blk.2
        have hmul : a * h + (q + 1) * a = (q + h + 1) * a := by
          rw [add_mul, add_mul, add_mul, one_mul, mul_comm a h]; omega
        rw [hmul] at hp2
        have hlt_mul : t j * a < (q + h + 1) * a := by omega
        have hlt_nat : t j < q + h + 1 :=
          lt_of_not_ge fun hge ↦ not_lt_of_ge (Nat.mul_le_mul_right a hge) hlt_mul
        omega
  · intro qu jk F qOf hjk_pos hF hqu_lt hqu_s htail hmin_q
    rcases lt_or_ge qu t₀ with hqu_t0 | hqu_t0
    · exact pigeonhole_lt_t0 ha ht_eq hsort_le hjk_pos hF hqu_lt hqu_t0
        (lt_of_lt_of_le hqu_s (hstart_le jk)) htail
        (fun j hj hqj ↦ lt_of_lt_of_le (hmin_q j hj hqj) (hstart_le j))
    · have hge_of_gt : ∀ j : Fin n, qu < startQ j → qu + h + 1 ≤ t j := fun j hj ↦ by
        dsimp [startQ] at hj; split_ifs at hj <;> omega
      let pre := Finset.univ.filter fun j : Fin n ↦ j ∈ F ∧ qu < qOf j
      have hcard_pre : n - 2 - qu ≤ pre.card := card_pre_ge_of_tail htail
      have hins : insert jk pre ⊆ Finset.univ.filter fun j : Fin n ↦ qu + h + 1 ≤ t j :=
        fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with hjjk | hj1
          · rw [hjjk]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge_of_gt jk hqu_s⟩
          · obtain ⟨hjF, hqj⟩ := (Finset.mem_filter.mp hj1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge_of_gt j (hmin_q j hjF hqj)⟩
      have hjk_not_pre : jk ∉ pre := by subst hF; simp [pre]
      have hc := Finset.card_le_card hins; rw [Finset.card_insert_of_notMem hjk_not_pre] at hc
      have hquh_n : qu + h < n := by have := hge_of_gt jk hqu_s; have := ht_le_pred jk; omega
      have := card_filter_ge_le_sub ha ht_eq hsort_le hquh_n; omega

/-- Closed-form characterization of permutation-invariant parking assortments for
`almostConstant n b a` when `a ∣ b` (`2 ≤ n`, `0 < b`, `0 < a`): `x` is invariant iff its
`i`-th order statistic lies in `{1, 1 + a, …, 1 + i * a}` for all `i : Fin n`. -/
theorem isInvariantParkingAssortment_almostConstant_iff_of_dvd
    {n b a : ℕ} {x : Fin n → ℕ} (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hdvd : a ∣ b) :
    IsInvariantParkingAssortment (almostConstant n b a) x ↔
      ∀ i : Fin n, (x ∘ Tuple.sort x) i ∈
        (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a) := by
  rw [isInvariantParkingAssortment_iff]
  exact ⟨fun hx i ↦ almostConstant_forward hn hb ha (isInvariantParkingAssortment_iff.mpr hx) i,
    fun hmem σ ↦ isParkingAssortment_almostConstant_of_dvd hn hb ha hdvd
      (fun i ↦ by rw [Tuple.comp_perm_comp_sort_eq_comp_sort]; exact hmem i)⟩

/-- Closed-form characterization of permutation-invariant parking assortments for constant car
length vectors `(a, …, a)` (`0 < n`, `0 < a`): `x` is invariant iff its `i`-th order statistic
lies in `{1, 1 + a, …, 1 + i * a}` for all `i : Fin n`. -/
theorem isInvariantParkingAssortment_const_iff
    {n a : ℕ} {x : Fin n → ℕ} (hn : 0 < n) (ha : 0 < a) :
    IsInvariantParkingAssortment (fun _ : Fin n ↦ a) x ↔
      ∀ i : Fin n, (x ∘ Tuple.sort x) i ∈
        (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · obtain rfl : n = 1 := h1.symm
    have hx0 : ∀ σ : Equiv.Perm (Fin 1), x ∘ σ = x := fun σ ↦ by
      ext i; simp [Subsingleton.elim (σ i) i]
    have hsort0 : (x ∘ Tuple.sort x) 0 = x 0 := by simp [Subsingleton.elim (Tuple.sort x 0) 0]
    constructor
    · intro hx i; obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain ⟨j, hj⟩ := exists_eq_one_of_isParkingAssortment Nat.one_pos (fun _ ↦ ha)
        hx.isParkingAssortment
      rw [Subsingleton.elim j 0] at hj; rw [hsort0, hj]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp⟩
    · intro hmem; rw [isInvariantParkingAssortment_iff]; intro σ
      have h0 := hmem 0
      simp only [Fin.val_zero, zero_add, Finset.Icc_self, Finset.image_singleton,
        Nat.sub_self, zero_mul, add_zero, Finset.mem_singleton, hsort0] at h0
      rw [hx0 σ, show x = fun _ ↦ 1 from by ext i; rw [Subsingleton.elim i 0]; exact h0]
      exact isParkingAssortment_const_one (fun _ ↦ ha)
  · rw [← almostConstant_self n a]
    exact isInvariantParkingAssortment_almostConstant_iff_of_dvd hn2 ha ha (dvd_refl a)

/-- Closed-form characterization of permutation-invariant parking assortments for
`almostConstant n b a` when `(n - 1) * a < b` (`2 ≤ n`, `0 < b`, `0 < a`): `x` is invariant iff
its `i`-th order statistic lies in `{1, 1 + a, …, 1 + i * a}` for all `i : Fin n`. -/
theorem isInvariantParkingAssortment_almostConstant_iff_of_gt
    {n b a : ℕ} {x : Fin n → ℕ} (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hgt : (n - 1) * a < b) :
    IsInvariantParkingAssortment (almostConstant n b a) x ↔
      ∀ i : Fin n, (x ∘ Tuple.sort x) i ∈
        (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a) := by
  rw [isInvariantParkingAssortment_iff]
  refine ⟨fun hx i ↦ almostConstant_forward hn hb ha (isInvariantParkingAssortment_iff.mpr hx) i,
    fun hmem σ ↦ ?_⟩
  have hmemσ : ∀ i : Fin n, ((x ∘ σ) ∘ Tuple.sort (x ∘ σ)) i ∈
      (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a) := fun i ↦ by
    rw [Tuple.comp_perm_comp_sort_eq_comp_sort]; exact hmem i
  refine isParkingAssortment_almostConstant_of_le_b hn hb ha hmemσ fun i ↦ ?_
  have h := (mem_image_one_add_mul_iff ha).mp (hmemσ ((Tuple.sort (x ∘ σ)).symm i))
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  have hle : ((Tuple.sort (x ∘ σ)).symm i).1 * a ≤ (n - 1) * a :=
    Nat.mul_le_mul_right a (Nat.le_sub_one_of_lt ((Tuple.sort (x ∘ σ)).symm i).2)
  have h22 := h.2.2; dsimp only [Function.comp_apply] at h22 ⊢; omega

/-- Whenever `a ∣ b` or `(n - 1) * a < b` (`2 ≤ n`, `0 < b`, `0 < a`),
`almostConstant n b a` has the exact same set of invariant parking assortments as the constant
length vector `(a, …, a)`. -/
theorem invariantParkingAssortments_almostConstant_eq_const
    {n b a : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hcond : a ∣ b ∨ (n - 1) * a < b) :
    invariantParkingAssortments (almostConstant n b a) =
      invariantParkingAssortments (fun _ : Fin n ↦ a) := by
  ext x; simp only [mem_invariantParkingAssortments]
  rw [isInvariantParkingAssortment_const_iff (by omega) ha]
  rcases hcond with hdvd | hgt
  · exact isInvariantParkingAssortment_almostConstant_iff_of_dvd hn hb ha hdvd
  · exact isInvariantParkingAssortment_almostConstant_iff_of_gt hn hb ha hgt

private lemma almostConstant_not_dvd_forward_aux {n b a : ℕ} {xs : Fin n → ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a) (hndvd : ¬ a ∣ b)
    (hxs_inv : IsInvariantParkingAssortment (almostConstant n b a) xs)
    (hxs0 : xs ⟨0, by omega⟩ = 1) {i : Fin n} (hi : b / a < i.1)
    (hxi_pos : 1 ≤ xs i) (hxi_mod : xs i ≡ 1 [MOD a]) : xs i ≤ 1 + (b / a) * a := by
  by_contra hgt; push Not at hgt
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let σ := Equiv.swap i₁ i
  have hpa := isInvariantParkingAssortment_iff.mp hxs_inv σ
  have hy : ∀ j : Fin n, 0 < almostConstant n b a j := almostConstant_pos hb ha
  obtain ⟨pos, _, hle, hub, hpair, hunion, hmin⟩ :=
    exists_parkedPositions_of_isParkingAssortment hy hpa
  have hi_ne0 : i₀ ≠ i := fun h ↦ by
    have h0 : (0 : ℕ) = i.1 := congrArg Fin.val h
    rw [← h0] at hi; exact absurd hi (Nat.not_lt_zero _)
  have hσ0 : (xs ∘ σ) i₀ = 1 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp [i₀, i₁, Fin.ext_iff]) hi_ne0]
    exact hxs0
  have hσ1 : (xs ∘ σ) i₁ = xs i := by simp [σ]
  have hyi₀ : almostConstant n b a i₀ = b := by simp [almostConstant_apply, i₀]
  have hyi₁ : almostConstant n b a i₁ = a := by simp [almostConstant_apply, i₁]
  have hpos0_eq : pos i₀ = 1 := by
    have h1 : 1 ≤ pos i₀ := by have := hpa.one_le i₀; have := hle i₀; omega
    refine le_antisymm ?_ h1
    by_contra hlt_p
    refine hmin i₀ 1 (by rw [hσ0]) (not_le.mp hlt_p) ⟨?_, ?_⟩
    · rw [hyi₀]; have := Finset.single_le_sum (f := almostConstant n b a)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀); rw [hyi₀] at this; omega
    · have hfilt0 : Finset.univ.filter (· < i₀) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; exact Fin.le_def.mpr (Nat.zero_le j.1)
      simp [hfilt0]
  obtain ⟨q, hq_eq⟩ := (Nat.modEq_iff_exists_eq_add hxi_pos).mp hxi_mod.symm
  have hq_ge : b / a + 1 ≤ q := by
    rw [hq_eq] at hgt; have hmul : (b / a) * a < q * a := by linarith
    exact Nat.succ_le_of_lt (lt_of_not_ge fun h ↦ not_lt_of_ge (Nat.mul_le_mul_right a h) hmul)
  have hb_lt_qa : b < q * a := by
    have hlt1 : b < (b / a + 1) * a := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add ha
    exact lt_of_lt_of_le hlt1 (Nat.mul_le_mul_right a hq_ge)
  have hpos1_eq : pos i₁ = 1 + q * a := by
    have hxs_eq : xs i = 1 + q * a := by rw [hq_eq, mul_comm]
    refine le_antisymm ?_ (by rw [← hxs_eq, ← hσ1]; exact hle i₁)
    by_contra hlt'
    refine hmin i₁ (1 + q * a) (by rw [hσ1, hxs_eq]) (not_le.mp hlt') ⟨?_, ?_⟩
    · have hub1 := hub i₁; rw [hyi₁] at hub1 ⊢; omega
    · have hfilt1 : Finset.univ.filter (· < i₁) = {i₀} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.lt_def]; dsimp [i₀, i₁]; omega
      simp only [hfilt1, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_singleton,
        Finset.mem_Icc]
      rintro p ⟨hp1, hp2⟩ ⟨j, rfl, hpj1, hpj2⟩
      rw [hpos0_eq, hyi₀] at hpj2; rw [hyi₁] at hp2; omega
  let rem := Finset.univ.filter fun j : Fin n ↦ j ≠ i₀ ∧ j ≠ i₁ ∧ b < pos j ∧ pos j < 1 + q * a
  have hgap : Finset.Icc (b + 1) (q * a) =
      rem.biUnion fun j ↦ Finset.Icc (pos j) (pos j + almostConstant n b a j - 1) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, rem]
    constructor
    · intro hp; obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
      have hp_all : p ∈ Finset.Icc 1 (∑ j, almostConstant n b a j) :=
        Finset.mem_Icc.mpr ⟨by omega, by have := hub i₁; rw [hpos1_eq, hyi₁] at this; omega⟩
      rw [← hunion, Finset.mem_biUnion] at hp_all; obtain ⟨j, _, hpj⟩ := hp_all
      have hj_ne0 : j ≠ i₀ := by rintro rfl; rw [hpos0_eq, hyi₀, Finset.mem_Icc] at hpj; omega
      have hj_ne1 : j ≠ i₁ := by rintro rfl; rw [hpos1_eq, hyi₁, Finset.mem_Icc] at hpj; omega
      have hpj_mem := Finset.mem_Icc.mp hpj
      have hpos_gt : b < pos j := by
        by_contra hle_b
        exact Finset.disjoint_left.mp (hpair hj_ne0)
          (Finset.mem_Icc.mpr ⟨le_rfl, by have := hy j; omega⟩)
          (Finset.mem_Icc.mpr ⟨by rw [hpos0_eq]; exact (hpa.one_le j).trans (hle j),
            by rw [hpos0_eq, hyi₀]; omega⟩)
      exact ⟨j, ⟨hj_ne0, hj_ne1, hpos_gt, by omega⟩, hpj⟩
    · rintro ⟨j, ⟨hj_ne0, hj_ne1, hpos_gt, hpos_lt⟩, hpj⟩
      have hyj : almostConstant n b a j = a := by
        rw [almostConstant_apply]; split_ifs with h0
        · exact absurd (Fin.ext h0) hj_ne0
        · rfl
      have hpj_mem := Finset.mem_Icc.mp hpj; rw [hyj] at hpj_mem
      have hend_le : pos j + a - 1 ≤ q * a := by
        by_contra hgt_q
        exact Finset.disjoint_left.mp (hpair hj_ne1)
          (Finset.mem_Icc.mpr ⟨hpos_lt.le, by rw [hyj]; omega⟩)
          (Finset.mem_Icc.mpr ⟨hpos1_eq.le, by rw [hpos1_eq, hyi₁]; omega⟩)
      exact Finset.mem_Icc.mpr ⟨by omega, hpj_mem.2.trans hend_le⟩
  have hcard := congrArg Finset.card hgap
  rw [Nat.card_Icc, Finset.card_biUnion (fun _ _ _ _ hne ↦ hpair hne)] at hcard
  have hsum_rem : (∑ j ∈ rem, (Finset.Icc (pos j) (pos j + almostConstant n b a j - 1)).card) =
      rem.card * a := by
    calc _ = ∑ _ ∈ rem, a := Finset.sum_congr rfl fun j hj ↦ by
            have hyj : almostConstant n b a j = a := by
              rw [almostConstant_apply]; split_ifs with h0
              · exact absurd (Fin.ext h0) (Finset.mem_filter.mp hj).2.1
              · rfl
            rw [Nat.card_Icc, hyj]; omega
      _ = rem.card * a := by rw [Finset.sum_const, smul_eq_mul]
  rw [hsum_rem] at hcard
  have hsub_eq : q * a - b = a * rem.card := by rw [mul_comm a rem.card]; omega
  obtain ⟨k, hk⟩ := (⟨rem.card, hsub_eq⟩ : a ∣ q * a - b)
  have hka_le : a * k ≤ q * a := by rw [← hk]; exact Nat.sub_le (q * a) b
  have hk_le : k ≤ q := Nat.le_of_mul_le_mul_right (by rwa [mul_comm a k] at hka_le) ha
  have hb_eq : b = (q - k) * a := by
    rw [Nat.sub_mul, mul_comm k a, ← hk]
    exact (Nat.sub_sub_self hb_lt_qa.le).symm
  exact hndvd ⟨q - k, by rw [mul_comm]; exact hb_eq⟩

/-- Closed-form characterization of permutation-invariant parking assortments for
`almostConstant n b a` when `¬ a ∣ b` (`2 ≤ n`, `0 < b`, `0 < a`), using the
`min (i.1 + 1) (b / a + 1)` form. -/
theorem isInvariantParkingAssortment_almostConstant_iff_of_not_dvd_min
    {n b a : ℕ} {x : Fin n → ℕ} (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a)
    (hndvd : ¬ a ∣ b) :
    IsInvariantParkingAssortment (almostConstant n b a) x ↔
      ∀ i : Fin n, (x ∘ Tuple.sort x) i ∈
        (Finset.Icc 1 (min (i.1 + 1) (b / a + 1))).image (fun k ↦ 1 + (k - 1) * a) := by
  have hmul_lt_b : (b / a) * a < b := lt_of_le_of_ne (Nat.div_mul_le_self b a)
    fun heq ↦ hndvd ⟨b / a, heq.symm.trans (mul_comm _ _)⟩
  constructor
  · intro hx i
    have hbase := (mem_image_one_add_mul_iff ha).mp (almostConstant_forward hn hb ha hx i)
    rw [show min (i.1 + 1) (b / a + 1) = min i.1 (b / a) + 1 by omega, mem_image_one_add_mul_iff ha]
    refine ⟨hbase.1, hbase.2.1, ?_⟩
    rcases le_or_gt i.1 (b / a) with hi | hi
    · rw [min_eq_left hi]; exact hbase.2.2
    · rw [min_eq_right hi.le]
      have hxs_inv :=
        (isInvariantParkingAssortment_comp_equiv (almostConstant n b a) x (Tuple.sort x)).mpr hx
      have hxs0 : (x ∘ Tuple.sort x) ⟨0, by omega⟩ = 1 := by
        have h0 := sort_le_of_isInvariantParkingAssortment_almostConstant hn hb ha hx ⟨0, by omega⟩
        rw [Fin.val_mk, zero_mul, add_zero] at h0
        have h1 := hxs_inv.isParkingAssortment.one_le ⟨0, by omega⟩; omega
      exact almostConstant_not_dvd_forward_aux hn hb ha hndvd hxs_inv hxs0 hi hbase.1 hbase.2.1
  · rw [isInvariantParkingAssortment_iff]; intro hmem σ
    have hmemσ : ∀ i : Fin n, ((x ∘ σ) ∘ Tuple.sort (x ∘ σ)) i ∈
        (Finset.Icc 1 (min (i.1 + 1) (b / a + 1))).image (fun k ↦ 1 + (k - 1) * a) := fun i ↦ by
      rw [Tuple.comp_perm_comp_sort_eq_comp_sort]; exact hmem i
    have hmem_base : ∀ i : Fin n, ((x ∘ σ) ∘ Tuple.sort (x ∘ σ)) i ∈
        (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a) := fun i ↦ by
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (hmemσ i)
      exact Finset.mem_image.mpr
        ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (min_le_left _ _)⟩, heq⟩
    refine isParkingAssortment_almostConstant_of_le_b hn hb ha hmem_base fun i ↦ ?_
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (hmemσ ((Tuple.sort (x ∘ σ)).symm i))
    have hk2 : k ≤ b / a + 1 := (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)
    have heq' : 1 + (k - 1) * a = (x ∘ σ) i := by
      simpa [Function.comp_apply, Equiv.apply_symm_apply] using heq
    have hle2 : 1 + (k - 1) * a ≤ 1 + (b / a) * a :=
      Nat.add_le_add_left (Nat.mul_le_mul_right a (Nat.sub_le_iff_le_add.mpr hk2)) 1
    exact heq'.symm.le.trans (hle2.trans (by omega : 1 + (b / a) * a ≤ b))

/-- Closed-form characterization of permutation-invariant parking assortments for
`almostConstant n b a` when `¬ a ∣ b` (`2 ≤ n`, `0 < b`, `0 < a`). -/
theorem isInvariantParkingAssortment_almostConstant_iff_of_not_dvd
    {n b a : ℕ} {x : Fin n → ℕ} (hn : 2 ≤ n) (hb : 0 < b) (ha : 0 < a)
    (hndvd : ¬ a ∣ b) :
    IsInvariantParkingAssortment (almostConstant n b a) x ↔
      ∀ i : Fin n, (x ∘ Tuple.sort x) i ∈
        if i.1 + 1 ≤ b / a + 1 then
          (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a)
        else
          (Finset.Icc 1 (b / a + 1)).image (fun k ↦ 1 + (k - 1) * a) := by
  rw [isInvariantParkingAssortment_almostConstant_iff_of_not_dvd_min hn hb ha hndvd]
  refine forall_congr' fun i ↦ ?_; rw [Nat.min_def]; split_ifs <;> rfl

end Papers.arxiv_2311_15699
