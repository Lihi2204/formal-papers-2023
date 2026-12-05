module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, David McCune, Jennifer M.
   Wilson, "Proportional Consistency of Apportionment Methods", arXiv:2311.06969 (v1),
   https://arxiv.org/abs/2311.06969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06969.NearestInteger

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nearest-Integer Sequential Method and Small-State Regimes

This module formalizes the proportional consistency analysis of the Nearest-Integer Sequential
(NIS) apportionment method from Jones, McCune, and Wilson, *Proportional Consistency of
Apportionment Methods* (`arXiv:2311.06969v1`), working under standard Lean axioms.

## Main declarations

- `not_isPropConsistent_nisMethod`: general failure of proportional consistency for NIS (`n = 8`,
  `H = 70`, `lam = 2 / 5`).
- `nisMethod_isPropConsistent_of_le_four`: proportional consistency of NIS whenever `n ≤ 4`.
- `nisMethod_isPropConsistent_five_lt_half`: repaired proportional consistency of NIS at `n = 5`
  under strict inequality `lam < 1 / 2`.
- `not_isPropConsistent_nis_five_eq_half`: boundary disproof at `n = 5`, `lam = 1 / 2`.
- `nis_five_gt_half_example`, `line312_weights_sum_ne_one`: counterexample at `n = 5`,
  `lam = 4 / 5`, together with verification of the unnormalized weights in the source.

## Source correspondence

- Proposition 8 (`\label{NISnot}`), Proposition 9 (`\label{prop9}`), and the `n = 5, lam = 4 / 5`
  counterexample: Section `Divisor and Quota Methods and Proportional Consistency`.

## Formalization notes

- In Proposition 9(ii) of `arXiv:2311.06969v1`, proportional consistency of NIS at `n = 5` is stated
  for `lam ≤ 1 / 2`, although the proof requires strict inequality `lam < 1 / 2`; the boundary
  `lam = 1 / 2` fails on `v = (15, 11, 7, 6, 5)` at `H = 22`
  (`not_isPropConsistent_nis_five_eq_half`).
- In the `n = 5, lam = 4 / 5` example of `arXiv:2311.06969v1`, the population vector is written
  with factor `1 / 75` in front of `(14.375, 9.35, 5.425, 5.425, 5.425)`, whose entries sum to `40`
  rather than `75` (`line312_weights_sum_ne_one`).
-/

@[expose] public section

namespace Papers.arxiv_2311_06969

/-! ### Non-Consistency of NIS and Small-State Regimes -/

private theorem cast_sum_eq {n : ℕ} (f : Fin n → ℕ) :
    ((∑ i, f i : ℕ) : ℝ) = ∑ i, (f i : ℝ) := by
  push_cast
  rfl

private theorem sum_cast_rat_eq_mul {n : ℕ} {h hScaled : Fin n → ℕ} {lam : ℚ} {H HScaled : ℕ}
    (hsum : ∑ i, h i = H) (hH : (HScaled : ℚ) = lam * (H : ℚ))
    (hh : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    ∑ i, hScaled i = HScaled := by
  have hQ : ((∑ i, hScaled i : ℕ) : ℚ) = (HScaled : ℚ) := by
    calc
      ((∑ i, hScaled i : ℕ) : ℚ) = ∑ i, (hScaled i : ℚ) := by push_cast; rfl
      _ = ∑ i, lam * (h i : ℚ) := Finset.sum_congr rfl fun i _ ↦ hh i
      _ = lam * ∑ i, (h i : ℚ) := (Finset.mul_sum _ _ _).symm
      _ = lam * (H : ℚ) := by rw [← Nat.cast_sum, hsum]
      _ = (HScaled : ℚ) := hH.symm
  exact_mod_cast hQ

private theorem antitone_of_fin_succ {n : ℕ} {v : Fin n → ℝ}
    (hstep : ∀ i : Fin n, ∀ hi : (i : ℕ) + 1 < n, v ⟨i + 1, hi⟩ ≤ v i) : Antitone v := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hk_eq : (j : ℕ) = (i : ℕ) + 1 + k := by omega
    clear hij hlt hk
    induction k generalizing i j with
    | zero =>
        have hj : j = ⟨(i : ℕ) + 1, hk_eq ▸ j.isLt⟩ := Fin.ext (by omega)
        rw [hj]
        exact hstep i (hk_eq ▸ j.isLt)
    | succ k ih =>
        have hmid_lt : (i : ℕ) + 1 + k < n := by omega
        let mid : Fin n := ⟨(i : ℕ) + 1 + k, hmid_lt⟩
        have h1 : v j ≤ v mid := by
          have hj : j = ⟨(mid : ℕ) + 1, by dsimp [mid]; omega⟩ := by
            ext; dsimp [mid]; omega
          rw [hj]
          exact hstep mid (by dsimp [mid]; omega)
        exact h1.trans (ih (i := i) (j := mid) rfl)

private theorem nearestSeat_eq_of_bounds {x : ℝ} {k : ℕ}
    (hlo : (k : ℝ) - 1 / 2 ≤ x) (hhi : x < (k : ℝ) + 1 / 2) :
    nearestSeat x = k := by
  rw [nearestSeat_def, Nat.floor_eq_iff (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- The Nearest-Integer Sequential (NIS) method is not proportionally consistent, witnessed by
`v = (1000, 965, 965, 965, 965, 965, 625, 550)`, `H = 70`, and `lam = 2 / 5`. -/
theorem not_isPropConsistent_nisMethod : ¬ IsPropConsistent nisMethod := by
  intro hpc
  rw [isPropConsistent_def] at hpc
  let v : Fin 8 → ℝ := ![1000, 965, 965, 965, 965, 965, 625, 550]
  let h : Fin 8 → ℕ := ![10, 10, 10, 10, 10, 10, 5, 5]
  let hScaled : Fin 8 → ℕ := ![4, 4, 4, 4, 4, 4, 2, 2]
  have hv : ∀ i : Fin 8, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hanti : Antitone v := antitone_of_fin_succ fun i hi ↦ by
    fin_cases i <;> simp at hi <;> norm_num [v]
  have htot : totalPop v = 7000 := by
    rw [totalPop_def, Fin.sum_univ_eight]
    norm_num [v]
  have hr70 : ∀ i : Fin 8,
      nearestSeat (quota v 70 i) = (![10, 10, 10, 10, 10, 10, 6, 6] : Fin 8 → ℕ) i := by
    intro i
    fin_cases i <;>
      (rw [quota_def, popProp_def, htot];
       exact nearestSeat_eq_of_bounds (by norm_num [v]) (by norm_num [v]))
  have hS70 : ∑ j, nearestSeat (quota v 70 j) = 72 := by
    rw [Fin.sum_univ_eight, hr70 0, hr70 1, hr70 2, hr70 3, hr70 4, hr70 5, hr70 6, hr70 7]
    norm_num
  have hr70_pos : ∀ j : Fin 8, 0 < nearestSeat (quota v 70 j) := by
    intro j
    rw [hr70 j]
    fin_cases j <;> decide
  have hh_mem : h ∈ nisMethod v 70 := by
    rw [mem_nisMethod_iff]
    ext i
    rw [nisAlloc_def]
    dsimp only
    rw [ite_eq_right (by omega : ¬ ∑ j, nearestSeat (quota v 70 j) ≤ 70), hS70]
    have hcard :
        (Finset.univ.filter (fun k : Fin 8 ↦ i < k ∧ 0 < nearestSeat (quota v 70 k))).card =
        (Finset.univ.filter (fun k : Fin 8 ↦ i < k)).card := by
      congr 1
      ext j
      simp [hr70_pos j]
    simp only [hcard, hr70 i]
    fin_cases i <;> norm_num [h] <;> decide
  have hscaled_mem : hScaled ∈ nisMethod v 28 := by
    refine hpc v 70 h (by decide) hv hanti (by decide) hh_mem (2 / 5) 28 hScaled
      (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
    fin_cases i <;> norm_num [h, hScaled]
  rw [mem_nisMethod_iff] at hscaled_mem
  have hr28 : ∀ i : Fin 8,
      nearestSeat (quota v 28 i) = (![4, 4, 4, 4, 4, 4, 3, 2] : Fin 8 → ℕ) i := by
    intro i
    fin_cases i <;>
      (rw [quota_def, popProp_def, htot];
       exact nearestSeat_eq_of_bounds (by norm_num [v]) (by norm_num [v]))
  have hS28 : ∑ j, nearestSeat (quota v 28 j) = 29 := by
    rw [Fin.sum_univ_eight, hr28 0, hr28 1, hr28 2, hr28 3, hr28 4, hr28 5, hr28 6, hr28 7]
    norm_num
  have hr28_pos : ∀ j : Fin 8, 0 < nearestSeat (quota v 28 j) := by
    intro j
    rw [hr28 j]
    fin_cases j <;> decide
  have h6 := congrFun hscaled_mem 6
  rw [nisAlloc_def] at h6
  dsimp only at h6
  rw [ite_eq_right (by omega : ¬ ∑ j, nearestSeat (quota v 28 j) ≤ 28), hS28] at h6
  have hcard6 : (Finset.univ.filter (fun k : Fin 8 ↦ (6 : Fin 8) < k ∧
      0 < nearestSeat (quota v 28 k))).card = 1 := by
    have hfilt : Finset.univ.filter (fun k : Fin 8 ↦ (6 : Fin 8) < k ∧
        0 < nearestSeat (quota v 28 k)) = {(7 : Fin 8)} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨hk, _⟩
        fin_cases k <;> simp at hk ⊢
      · rintro rfl
        exact ⟨by decide, hr28_pos 7⟩
    rw [hfilt, Finset.card_singleton]
  simp only [hr28 6, hcard6] at h6
  norm_num [hScaled] at h6

private theorem nisAlloc_eq_nieAlloc_of_abs_le_one {n : ℕ} (v : Fin n → ℝ) (H : ℕ)
    (habs : |(∑ j, (nearestSeat (quota v H j) : ℤ)) - (H : ℤ)| ≤ 1) :
    nisAlloc v H = nieAlloc v H := by
  let r := fun j ↦ nearestSeat (quota v H j)
  let S := ∑ j, r j
  have habs' : |(S : ℤ) - (H : ℤ)| ≤ 1 := by
    dsimp only [S, r]
    rw [Nat.cast_sum]
    exact habs
  ext i
  rw [nisAlloc_def, nieAlloc_def]
  dsimp only [r, S]
  by_cases hS : S ≤ H
  · rw [ite_eq_left hS, ite_eq_left hS]
    have hdiff : H - S ≤ 1 := by
      have := (abs_le.mp habs').1
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiff with hz | ho
    · rw [hz, add_zero, ite_eq_right (Nat.not_lt_zero _)]
      split_ifs <;> rfl
    · rw [ho]
      by_cases hi0 : (i : ℕ) = 0
      · rw [ite_eq_left (by omega : (i : ℕ) < 1), ite_eq_left hi0]
      · rw [ite_eq_right (by omega : ¬ (i : ℕ) < 1), ite_eq_right hi0]
  · have hlt : H < S := Nat.lt_of_not_ge hS
    rw [ite_eq_right hS, ite_eq_right hS]
    have hS_eq : S = H + 1 := by
      have := (abs_le.mp habs').2
      omega
    have hdiff : S - H = 1 := by omega
    rw [hdiff]
    let P := Finset.univ.filter (fun j : Fin n ↦ i < j ∧ 0 < r j)
    by_cases hri : 0 < r i
    · by_cases hP : P.Nonempty
      · have hcard : ¬ P.card < 1 := by
          have := Finset.card_pos.mpr hP
          omega
        rw [ite_eq_right (fun h ↦ hcard h.2)]
        obtain ⟨k, hk⟩ := hP
        rw [Finset.mem_filter] at hk
        have hsum_le : ∑ j ∈ Finset.univ.filter (· < i), r j + r i + r k ≤ S := by
          have hs_sub : insert k (insert i (Finset.univ.filter (· < i))) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hi_not : i ∉ Finset.univ.filter (· < i) := by simp
          have hk_not : k ∉ insert i (Finset.univ.filter (· < i)) := by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            rintro (rfl | hlt_i)
            · exact lt_irrefl _ hk.2.1
            · exact lt_asymm hk.2.1 hlt_i
          calc
            ∑ j ∈ Finset.univ.filter (· < i), r j + r i + r k
                = ∑ j ∈ insert k (insert i (Finset.univ.filter (· < i))), r j := by
                rw [Finset.sum_insert hk_not, Finset.sum_insert hi_not]
                ring
            _ ≤ ∑ j : Fin n, r j := Finset.sum_le_sum_of_subset hs_sub
        have hmin : r i ≤ H - ∑ j ∈ Finset.univ.filter (· < i), r j := by
          have hk_pos : 1 ≤ r k := hk.2.2
          omega
        exact (min_eq_left hmin).symm
      · rw [Finset.not_nonempty_iff_eq_empty] at hP
        have hcard : P.card < 1 := by rw [hP]; simp
        rw [ite_eq_left ⟨hri, hcard⟩]
        have htail0 : ∑ j ∈ Finset.univ.filter (i < ·), r j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hgt : i < j := (Finset.mem_filter.mp hj).2
          by_contra hne
          have hj_pos : 0 < r j := Nat.pos_of_ne_zero hne
          have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hj_pos⟩
          rw [hP] at hjP
          exact Finset.notMem_empty _ hjP
        have hpart : S = ∑ j ∈ Finset.univ.filter (· < i), r j + r i +
            ∑ j ∈ Finset.univ.filter (i < ·), r j := by
          have h1 : Finset.univ =
              insert i (Finset.univ.filter (· < i)) ∪ Finset.univ.filter (i < ·) := by
            ext j
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
              true_and, true_iff]
            rcases lt_trichotomy j i with hlt | rfl | hgt
            · exact Or.inl (Or.inr hlt)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hgt
          have hdisj : Disjoint (insert i (Finset.univ.filter (· < i)))
              (Finset.univ.filter (i < ·)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rw [Finset.mem_insert, Finset.mem_filter] at hx1
            rw [Finset.mem_filter] at hx2
            rcases hx1 with rfl | hx1
            · exact lt_irrefl _ hx2.2
            · exact lt_asymm hx1.2 hx2.2
          have hi_not : i ∉ Finset.univ.filter (· < i) := by simp
          have hS_eq' : S = ∑ j ∈ Finset.univ, r j := rfl
          have hsum_eq : ∑ j ∈ Finset.univ, r j =
              ∑ j ∈ insert i (Finset.univ.filter (· < i)) ∪ Finset.univ.filter (i < ·), r j := by
            congr 1
          rw [hS_eq', hsum_eq, Finset.sum_union hdisj, Finset.sum_insert hi_not, add_comm (r i)]
        rw [htail0, add_zero] at hpart
        have hmin : H - ∑ j ∈ Finset.univ.filter (· < i), r j = r i - 1 := by omega
        rw [hmin]
        exact (min_eq_right (Nat.sub_le _ _)).symm
    · have hri0 : r i = 0 := Nat.eq_zero_of_not_pos hri
      dsimp only [r] at hri0
      rw [ite_eq_right (fun hp ↦ absurd hp.1 hri), hri0, min_eq_left (Nat.zero_le _)]

private theorem nisMethod_scaled_of_abs_le_one {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hanti : Antitone v) (hH_pos : 0 < H)
    (habs : |(∑ j, (nearestSeat (quota v H j) : ℤ)) - (H : ℤ)| ≤ 1)
    (hh_mem : h ∈ nisMethod v H)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ))
    (hh : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    hScaled ∈ nisMethod v HScaled := by
  have hh_eq : h = nisAlloc v H := (mem_nisMethod_iff v H h).mp hh_mem
  have hsum : ∑ i, h i = H := by rw [hh_eq]; exact sum_nisAlloc hn hv H
  have hnie_mem : h ∈ nieMethod v H := by
    rw [mem_nieMethod_iff, hh_eq, nisAlloc_eq_nieAlloc_of_abs_le_one v H habs]
  have hnieScaled : hScaled ∈ nieMethod v HScaled :=
    (isPropConsistent_def nieMethod).mp nieMethod_isPropConsistent v H h hn hv hanti hH_pos
      hnie_mem lam HScaled hScaled hlam0 hlam1 hH hh
  have hhScaled_eq : hScaled = nieAlloc v HScaled :=
    (mem_nieMethod_iff v HScaled hScaled).mp hnieScaled
  let r := fun j ↦ nearestSeat (quota v H j)
  let S := ∑ j, r j
  have habs' : |(∑ j, (nearestSeat (quota v HScaled j) : ℤ)) - (HScaled : ℤ)| ≤ 1 := by
    by_cases hS : S ≤ H
    · have hle_r : ∀ i, r i ≤ h i := fun i ↦ by
        rw [hh_eq]
        exact nearestSeat_le_nisAlloc_of_le hS i
      have hc : S + (H - S) = H := by omega
      have hb := sum_nearestSeat_scaled_bounds_of_ge hv hsum hc hle_r hlam0 hlam1 hH hh
      have hdiff : H - S ≤ 1 := by
        have := (abs_le.mp habs).1
        rw [← Nat.cast_sum] at this
        dsimp only [S, r]
        omega
      rw [abs_le]
      constructor
      · have := hb.1
        omega
      · have : (∑ i, (nearestSeat (quota v HScaled i) : ℤ)) ≤ (HScaled : ℤ) := by
          exact_mod_cast hb.2
        omega
    · have hlt : H < S := Nat.lt_of_not_ge hS
      have hle_r : ∀ i, h i ≤ r i := fun i ↦ by
        rw [hh_eq]
        exact nisAlloc_le_nearestSeat_of_lt hlt i
      have hc : S = H + (S - H) := by omega
      have hb := sum_nearestSeat_scaled_bounds_of_le hv hsum hc hle_r hlam0 hlam1 hH hh
      have hdiff : S - H ≤ 1 := by
        have := (abs_le.mp habs).2
        rw [← Nat.cast_sum] at this
        dsimp only [S, r]
        omega
      rw [abs_le]
      constructor
      · have : (HScaled : ℤ) ≤ ∑ i, (nearestSeat (quota v HScaled i) : ℤ) := by
          exact_mod_cast hb.1
        omega
      · have : ∑ i, (nearestSeat (quota v HScaled i) : ℤ) ≤ ((HScaled + (S - H) : ℕ) : ℤ) := by
          exact_mod_cast hb.2
        omega
  rw [mem_nisMethod_iff, hhScaled_eq, nisAlloc_eq_nieAlloc_of_abs_le_one v HScaled habs']

private lemma floor_add_one_of_eq_floor_add_half {q : ℝ} {k : ℕ} (hq : q = (k : ℝ) + 1 / 2) :
    ⌊q + 1 / 2⌋₊ = k + 1 := by
  have hadd : q + 1 / 2 = ((k + 1 : ℕ) : ℝ) := by rw [hq]; push_cast; ring
  rw [hadd, Nat.floor_natCast]

/-- The NIS method is proportionally consistent whenever `n ≤ 4`. -/
theorem nisMethod_isPropConsistent_of_le_four {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ)
    (hn : 0 < n) (hn4 : n ≤ 4) (hv : ∀ i, 0 < v i) (hanti : Antitone v) (hH : 0 < H)
    (hh : h ∈ nisMethod v H) (lam : ℚ) (HScaled : ℕ) (hScaled : Fin n → ℕ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hH_eq : (HScaled : ℚ) = lam * (H : ℚ))
    (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    hScaled ∈ nisMethod v HScaled := by
  by_cases heven : Even n ∧ ∀ i, Int.fract (quota v H i) = 1 / 2
  · have hn_cases : n = 2 ∨ n = 4 := by
      rcases heven.1 with ⟨m, hm⟩
      omega
    rcases hn_cases with rfl | rfl
    · have hhalf : ∀ i : Fin 2, nearestSeat (quota v H i) = ⌊quota v H i⌋₊ + 1 := by
        intro i
        have hfr := heven.2 i
        have hq_eq : quota v H i = (⌊quota v H i⌋₊ : ℝ) + 1 / 2 := by
          have hfl : (⌊quota v H i⌋ : ℝ) = (⌊quota v H i⌋₊ : ℝ) := by
            rw [← Int.natCast_floor_eq_floor (quota_nonneg hv H i), Int.cast_natCast]
          linarith [Int.floor_add_fract (quota v H i)]
        rw [nearestSeat_def, floor_add_one_of_eq_floor_add_half hq_eq]
      have hS_eq : ∑ i : Fin 2, nearestSeat (quota v H i) = H + 1 := by
        have hsum_q : ((∑ i : Fin 2, ⌊quota v H i⌋₊ : ℕ) : ℝ) + 1 = (H : ℝ) := by
          have h1 : ∑ i : Fin 2, quota v H i =
              ∑ i : Fin 2, ((⌊quota v H i⌋₊ : ℝ) + 1 / 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hfl : (⌊quota v H i⌋ : ℝ) = (⌊quota v H i⌋₊ : ℝ) := by
              rw [← Int.natCast_floor_eq_floor (quota_nonneg hv H i), Int.cast_natCast]
            linarith [Int.floor_add_fract (quota v H i), heven.2 i]
          rw [Finset.sum_add_distrib, sum_quota hn hv H, ← cast_sum_eq] at h1
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
          push_cast at h1
          norm_num at h1
          rw [Fin.sum_univ_two, Nat.cast_add] at *
          linarith
        have hsum_fl : ∑ i : Fin 2, ⌊quota v H i⌋₊ + 1 = H := by exact_mod_cast hsum_q
        rw [Finset.sum_congr rfl fun i _ ↦ hhalf i, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, mul_one]
        omega
      have habs : |(∑ j : Fin 2, (nearestSeat (quota v H j) : ℤ)) - (H : ℤ)| ≤ 1 := by
        have hZ : (∑ j : Fin 2, (nearestSeat (quota v H j) : ℤ)) = (H : ℤ) + 1 := by
          exact_mod_cast hS_eq
        rw [hZ]
        norm_num
      exact nisMethod_scaled_of_abs_le_one hn hv hanti hH habs hh hlam0 hlam1 hH_eq hh_eq
    · have hhalf : ∀ i : Fin 4, (nearestSeat (quota v H i) : ℝ) = quota v H i + 1 / 2 := by
        intro i
        have hfl : (⌊quota v H i⌋ : ℝ) = (⌊quota v H i⌋₊ : ℝ) := by
          rw [← Int.natCast_floor_eq_floor (quota_nonneg hv H i), Int.cast_natCast]
        have hq_eq : quota v H i = (⌊quota v H i⌋₊ : ℝ) + 1 / 2 := by
          linarith [Int.floor_add_fract (quota v H i), heven.2 i]
        have hns : nearestSeat (quota v H i) = ⌊quota v H i⌋₊ + 1 := by
          rw [nearestSeat_def, floor_add_one_of_eq_floor_add_half hq_eq]
        rw [hns]
        push_cast
        linarith
      have hr_pos : ∀ i : Fin 4, 0 < nearestSeat (quota v H i) := by
        intro i
        have hR : (0 : ℝ) < (nearestSeat (quota v H i) : ℝ) := by
          rw [hhalf i]
          linarith [quota_nonneg hv H i]
        exact_mod_cast hR
      have hS_eq : ∑ i : Fin 4, nearestSeat (quota v H i) = H + 2 := by
        have hR : ((∑ i : Fin 4, nearestSeat (quota v H i) : ℕ) : ℝ) = (H : ℝ) + 2 := by
          rw [cast_sum_eq, Finset.sum_congr rfl fun i _ ↦ hhalf i, Finset.sum_add_distrib,
            sum_quota hn hv H, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
        exact_mod_cast hR
      have hh_val := (mem_nisMethod_iff v H h).mp hh
      have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
      have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
      have hr' : ∀ i : Fin 4, nearestSeat (quota v HScaled i) = hScaled i := by
        intro i
        have hi_eq : h i = nisAlloc v H i := congrFun hh_val i
        rw [nisAlloc_def] at hi_eq
        dsimp only at hi_eq
        rw [ite_eq_right (by omega : ¬ ∑ j, nearestSeat (quota v H j) ≤ H), hS_eq] at hi_eq
        have hfilt : (Finset.univ.filter (fun j : Fin 4 ↦ i < j ∧
            0 < nearestSeat (quota v H j))).card =
            (Finset.univ.filter (fun j : Fin 4 ↦ i < j)).card := by
          congr 1
          ext j
          simp [hr_pos j]
        rw [hfilt] at hi_eq
        rw [quota_scaled_eq_mul v H HScaled lam hH_eq i]
        have hi_rat : (hScaled i : ℝ) = (lam : ℝ) * (h i : ℝ) := by exact_mod_cast hh_eq i
        fin_cases i <;> dsimp only <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi_eq hi_rat ⊢
        · have h0 : h 0 = nearestSeat (quota v H 0) := by
            rw [hi_eq, ite_eq_right (fun hp ↦ absurd hp.2 (by
              rw [show (Finset.univ.filter (fun x : Fin 4 ↦ (0 : Fin 4) < x)).card = 3 by decide]
              omega))]
          exact nearestSeat_mul_eq_of_nearestSeat_eq (quota_nonneg hv H 0) hlam0R hlam1R
            hi_rat h0.symm
        · have h1 : h 1 = nearestSeat (quota v H 1) := by
            rw [hi_eq, ite_eq_right (fun hp ↦ absurd hp.2 (by
              rw [show (Finset.univ.filter (fun x : Fin 4 ↦ (1 : Fin 4) < x)).card = 2 by decide]
              omega))]
          exact nearestSeat_mul_eq_of_nearestSeat_eq (quota_nonneg hv H 1) hlam0R hlam1R
            hi_rat h1.symm
        · have h2 : h 2 = nearestSeat (quota v H 2) - 1 := by
            rw [hi_eq, ite_eq_left ⟨hr_pos 2, by
              rw [show (Finset.univ.filter (fun x : Fin 4 ↦ (2 : Fin 4) < x)).card = 1 by decide]
              omega⟩]
          have hq2 : quota v H 2 = (h 2 : ℝ) + 1 / 2 := by
            have hns2 : (nearestSeat (quota v H 2) : ℝ) = (h 2 : ℝ) + 1 := by
              have := hr_pos 2
              have : h 2 + 1 = nearestSeat (quota v H 2) := by omega
              exact_mod_cast this.symm
            linarith [hhalf 2]
          rw [hq2, mul_add, ← hi_rat]
          exact nearestSeat_eq_of_bounds (by linarith) (by linarith)
        · have h3 : h 3 = nearestSeat (quota v H 3) - 1 := by
            rw [hi_eq, ite_eq_left ⟨hr_pos 3, by
              rw [show (Finset.univ.filter (fun x : Fin 4 ↦ (3 : Fin 4) < x)).card = 0 by decide]
              omega⟩]
          have hq3 : quota v H 3 = (h 3 : ℝ) + 1 / 2 := by
            have hns3 : (nearestSeat (quota v H 3) : ℝ) = (h 3 : ℝ) + 1 := by
              have := hr_pos 3
              have : h 3 + 1 = nearestSeat (quota v H 3) := by omega
              exact_mod_cast this.symm
            linarith [hhalf 3]
          rw [hq3, mul_add, ← hi_rat]
          exact nearestSeat_eq_of_bounds (by linarith) (by linarith)
      have hsum : ∑ i, h i = H := by rw [hh_val]; exact sum_nisAlloc hn hv H
      have hsumScaled : ∑ i, hScaled i = HScaled := sum_cast_rat_eq_mul hsum hH_eq hh_eq
      have hS' : ∑ i, nearestSeat (quota v HScaled i) = HScaled := by
        rw [Finset.sum_congr rfl fun i _ ↦ hr' i, hsumScaled]
      rw [mem_nisMethod_iff]
      ext i
      rw [nisAlloc_def]
      dsimp only
      rw [ite_eq_left hS'.le]
      have hnot : ¬ (i : ℕ) < HScaled - ∑ j, nearestSeat (quota v HScaled j) := by
        rw [hS']; omega
      rw [ite_eq_right hnot, hr' i]
  · have habs := abs_sum_nearestSeat_sub_le hn hv H heven
    have hdiv : (n - 1) / 2 ≤ 1 := by omega
    have habs1 : |(∑ j, (nearestSeat (quota v H j) : ℤ)) - (H : ℤ)| ≤ 1 :=
      habs.trans (by exact_mod_cast hdiv)
    exact nisMethod_scaled_of_abs_le_one hn hv hanti hH habs1 hh hlam0 hlam1 hH_eq hh_eq

private theorem fract_sum_five_gt_contradiction {q : Fin 5 → ℝ} {d : Fin 5 → ℕ}
    (hq_nonneg : ∀ i, 0 ≤ q i)
    (hr_eq : ∀ i, nearestSeat (q i) = ⌊q i⌋₊ + d i)
    (hd_le : ∀ i, d i ≤ 1)
    (hsum_eq : ∑ i, (d i : ℝ) = ∑ i, Int.fract (q i) + 2)
    (hd3 : d 3 = 0) (hx3 : 0 < Int.fract (q 3)) : False := by
  have hd_val : ∀ i, d i = 0 ∨ d i = 1 := fun i ↦ by have := hd_le i; omega
  have hx_ge : ∀ i, d i = 1 → (1 / 2 : ℝ) ≤ Int.fract (q i) := by
    intro i hdi
    have hfl : (⌊q i⌋ : ℝ) = (⌊q i⌋₊ : ℝ) := by
      rw [← Int.natCast_floor_eq_floor (hq_nonneg i), Int.cast_natCast]
    have hle := nearestSeat_sub_half_le (hq_nonneg i)
    rw [hr_eq i, hdi] at hle
    have hfr : Int.fract (q i) = q i - (⌊q i⌋₊ : ℝ) := by
      linarith [Int.floor_add_fract (q i)]
    push_cast at hle
    linarith
  have hd_sum_lt : 2 < ∑ i, d i := by
    have hpos : 0 < ∑ i, Int.fract (q i) :=
      Finset.sum_pos' (fun i _ ↦ Int.fract_nonneg (q i)) ⟨3, Finset.mem_univ 3, hx3⟩
    have hR : (2 : ℝ) < ((∑ i, d i : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  have hd_sum_le : ∑ i, d i ≤ 4 := by
    have hsplit : ∑ i : Fin 5, d i = d 3 + ∑ i ∈ Finset.univ.filter (· ≠ 3), d i := by
      rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ 3)]
      congr 1
    have hle4 : ∑ i ∈ Finset.univ.filter (· ≠ 3), d i ≤
        ∑ _i ∈ Finset.univ.filter (· ≠ (3 : Fin 5)), 1 :=
      Finset.sum_le_sum fun i _ ↦ hd_le i
    have hcard4 : (Finset.univ.filter (· ≠ (3 : Fin 5))).card = 4 := by decide
    rw [hsplit, hd3, zero_add]
    exact hle4.trans (by simp [hcard4])
  interval_cases hds : ∑ i : Fin 5, d i
  · have hones : (Finset.univ.filter (fun i : Fin 5 ↦ d i = 1)).card = 3 := by
      have hsum1 : ∑ i : Fin 5, d i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ d i = 1), 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 5 ↦ d i = 1) d]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ d i ≠ 1), d i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : d i ≠ 1 := (Finset.mem_filter.mp hi).2
          exact (hd_val i).resolve_right hne
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      simpa using hsum1.symm.trans hds
    have hsum_half : (3 / 2 : ℝ) ≤ ∑ i, Int.fract (q i) := by
      calc
        (3 / 2 : ℝ) = ∑ _i ∈ Finset.univ.filter (fun i : Fin 5 ↦ d i = 1), (1 / 2 : ℝ) := by
            rw [Finset.sum_const, hones, nsmul_eq_mul]; norm_num
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ d i = 1), Int.fract (q i) :=
            Finset.sum_le_sum fun i hi ↦ hx_ge i (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin 5, Int.fract (q i) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ Int.fract_nonneg (q i)
    have hdsR : ((∑ i : Fin 5, d i : ℕ) : ℝ) = 3 := by rw [hds]; norm_num
    rw [cast_sum_eq] at hdsR
    linarith
  · have hones : ∀ i : Fin 5, i ≠ 3 → d i = 1 := by
      intro i hi
      by_contra hne
      have hi0 : d i = 0 := (hd_val i).resolve_right hne
      have hle_rem : ∑ j ∈ (Finset.univ.erase 3).erase i, d j ≤ 3 := by
        have h1 : ∑ j ∈ (Finset.univ.erase 3).erase i, d j ≤
            ∑ _j ∈ (Finset.univ.erase (3 : Fin 5)).erase i, 1 :=
          Finset.sum_le_sum fun j _ ↦ hd_le j
        have hcard3 : ((Finset.univ.erase (3 : Fin 5)).erase i).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        simpa [hcard3] using h1
      have hsplit : ∑ j : Fin 5, d j =
          d 3 + d i + ∑ j ∈ (Finset.univ.erase 3).erase i, d j := by
        rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ 3),
          ← Finset.add_sum_erase (Finset.univ.erase 3) d
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)]
        ring
      omega
    have hsum_half : (2 : ℝ) < ∑ i, Int.fract (q i) := by
      have hsplit : ∑ i : Fin 5, Int.fract (q i) =
          Int.fract (q 3) + ∑ i ∈ Finset.univ.erase 3, Int.fract (q i) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Int.fract (q i)) (Finset.mem_univ 3)]
      have hrem : (2 : ℝ) ≤ ∑ i ∈ Finset.univ.erase 3, Int.fract (q i) := by
        have h4 : (Finset.univ.erase (3 : Fin 5)).card = 4 := by decide
        calc
          (2 : ℝ) = ∑ _i ∈ Finset.univ.erase (3 : Fin 5), (1 / 2 : ℝ) := by
              rw [Finset.sum_const, h4, nsmul_eq_mul]; norm_num
          _ ≤ ∑ i ∈ Finset.univ.erase 3, Int.fract (q i) :=
              Finset.sum_le_sum fun i hi ↦ hx_ge i (hones i (Finset.mem_erase.mp hi).1)
      linarith
    have hdsR : ((∑ i : Fin 5, d i : ℕ) : ℝ) = 4 := by rw [hds]; norm_num
    rw [cast_sum_eq] at hdsR
    linarith

private theorem fract_sum_five_lt_contradiction {q : Fin 5 → ℝ} {d : Fin 5 → ℕ}
    (hq_nonneg : ∀ i, 0 ≤ q i)
    (hr_eq : ∀ i, nearestSeat (q i) = ⌊q i⌋₊ + d i)
    (hd_le : ∀ i, d i ≤ 1)
    (hsum_eq : ∑ i, Int.fract (q i) = ∑ i, (d i : ℝ) + 2)
    (hd1 : d 1 = 1) : False := by
  have hd_val : ∀ i, d i = 0 ∨ d i = 1 := fun i ↦ by have := hd_le i; omega
  have hx_lt : ∀ i, d i = 0 → Int.fract (q i) < (1 / 2 : ℝ) := by
    intro i hdi
    have hfl : (⌊q i⌋ : ℝ) = (⌊q i⌋₊ : ℝ) := by
      rw [← Int.natCast_floor_eq_floor (hq_nonneg i), Int.cast_natCast]
    have hlt := lt_nearestSeat_add_half (q i)
    rw [hr_eq i, hdi, add_zero] at hlt
    have hfr : Int.fract (q i) = q i - (⌊q i⌋₊ : ℝ) := by
      linarith [Int.floor_add_fract (q i)]
    linarith
  have hd_sum_lt : ∑ i, d i < 3 := by
    have hsum_fr : ∑ i, Int.fract (q i) < 5 := by
      calc
        ∑ i, Int.fract (q i) < ∑ _i : Fin 5, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩
              fun i _ ↦ Int.fract_lt_one (q i)
        _ = 5 := by simp
    have hR : ((∑ i, d i : ℕ) : ℝ) < (3 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  have hd_sum_ge : 1 ≤ ∑ i, d i := by
    have hle : d 1 ≤ ∑ i, d i := Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ 1)
    omega
  interval_cases hds : ∑ i : Fin 5, d i
  · have hzeros : ∀ i : Fin 5, i ≠ 1 → d i = 0 := by
      intro i hi
      by_contra hne
      have hi1 : d i = 1 := (hd_val i).resolve_left hne
      have hle2 : d 1 + d i ≤ ∑ j, d j := by
        have hsub : ({1, i} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
        have hne' : (1 : Fin 5) ≠ i := hi.symm
        calc
          d 1 + d i = ∑ j ∈ ({1, i} : Finset (Fin 5)), d j := by
              rw [Finset.sum_pair hne']
          _ ≤ ∑ j, d j := Finset.sum_le_sum_of_subset hsub
      omega
    have hsum_ub : ∑ i, Int.fract (q i) < 3 := by
      have hsplit : ∑ i : Fin 5, Int.fract (q i) =
          Int.fract (q 1) + ∑ i ∈ Finset.univ.erase 1, Int.fract (q i) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Int.fract (q i)) (Finset.mem_univ 1)]
      have hrem : ∑ i ∈ Finset.univ.erase 1, Int.fract (q i) < 2 := by
        have h4 : (Finset.univ.erase (1 : Fin 5)).card = 4 := by decide
        have hne : (Finset.univ.erase (1 : Fin 5)).Nonempty := ⟨0, by decide⟩
        calc
          ∑ i ∈ Finset.univ.erase 1, Int.fract (q i)
              < ∑ _i ∈ (Finset.univ.erase (1 : Fin 5)), (1 / 2 : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hne fun i hi ↦
                hx_lt i (hzeros i (Finset.mem_erase.mp hi).1)
          _ = 2 := by rw [Finset.sum_const, h4, nsmul_eq_mul]; norm_num
      have hx1 : Int.fract (q 1) < 1 := Int.fract_lt_one (q 1)
      linarith
    have hdsR : ((∑ i : Fin 5, d i : ℕ) : ℝ) = 1 := by rw [hds]; norm_num
    rw [cast_sum_eq] at hdsR
    linarith
  · have hex : ∃ k : Fin 5, k ≠ 1 ∧ d k = 1 ∧ ∀ i : Fin 5, i ≠ 1 → i ≠ k → d i = 0 := by
      by_contra hno
      push Not at hno
      have hle_rem : ∑ i ∈ Finset.univ.erase 1, d i = 1 := by
        have hsplit : ∑ i : Fin 5, d i = d 1 + ∑ i ∈ Finset.univ.erase 1, d i := by
          rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ 1)]
        omega
      have hex1 : ∃ k ∈ Finset.univ.erase 1, d k = 1 := by
        by_contra hnone
        push Not at hnone
        have hz : ∑ i ∈ Finset.univ.erase 1, d i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          exact (hd_val i).resolve_right (hnone i hi)
        omega
      obtain ⟨k, hk_mem, hk1⟩ := hex1
      have hk_ne : k ≠ 1 := (Finset.mem_erase.mp hk_mem).1
      obtain ⟨i, hi1, hik, hi_ne0⟩ := hno k hk_ne hk1
      have hi1' : d i = 1 := (hd_val i).resolve_left hi_ne0
      have hge2 : d k + d i ≤ ∑ j ∈ Finset.univ.erase 1, d j := by
        have hsub : ({k, i} : Finset (Fin 5)) ⊆ Finset.univ.erase 1 := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hk_mem
          · exact Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩
        calc
          d k + d i = ∑ j ∈ ({k, i} : Finset (Fin 5)), d j := (Finset.sum_pair hik.symm).symm
          _ ≤ ∑ j ∈ Finset.univ.erase 1, d j := Finset.sum_le_sum_of_subset hsub
      omega
    obtain ⟨k, hk1, _, hzeros⟩ := hex
    have hsplit : ∑ i : Fin 5, Int.fract (q i) =
        Int.fract (q 1) + Int.fract (q k) +
          ∑ i ∈ (Finset.univ.erase 1).erase k, Int.fract (q i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Int.fract (q i)) (Finset.mem_univ 1),
        ← Finset.add_sum_erase (Finset.univ.erase 1) (fun i ↦ Int.fract (q i))
          (Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ _⟩)]
      ring
    have hrem : ∑ i ∈ (Finset.univ.erase 1).erase k, Int.fract (q i) < 3 / 2 := by
      have hcard3 : ((Finset.univ.erase (1 : Fin 5)).erase k).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have hne : ((Finset.univ.erase (1 : Fin 5)).erase k).Nonempty := by
        rw [← Finset.card_pos, hcard3]
        decide
      calc
        ∑ i ∈ (Finset.univ.erase 1).erase k, Int.fract (q i)
            < ∑ _i ∈ (Finset.univ.erase (1 : Fin 5)).erase k, (1 / 2 : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ ?_
            have hi' := Finset.mem_erase.mp hi
            have hi1 := Finset.mem_erase.mp hi'.2
            exact hx_lt i (hzeros i hi1.1 hi'.1)
        _ = 3 / 2 := by rw [Finset.sum_const, hcard3, nsmul_eq_mul]; norm_num
    have hx1 : Int.fract (q 1) < 1 := Int.fract_lt_one (q 1)
    have hxk : Int.fract (q k) < 1 := Int.fract_lt_one (q k)
    have hdsR : ((∑ i : Fin 5, d i : ℕ) : ℝ) = 2 := by rw [hds]; norm_num
    rw [cast_sum_eq] at hdsR
    linarith

private theorem nis_five_lt_half_under {v : Fin 5 → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin 5 → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = H)
    (hS : ∑ j, nearestSeat (quota v H j) + 2 = H)
    (hh_val : h = nisAlloc v H)
    (hlam0 : 0 < lam) (hlam_half : lam < 1 / 2)
    (hH_eq : (HScaled : ℚ) = lam * (H : ℚ))
    (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    hScaled ∈ nisMethod v HScaled := by
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam_halfR : (lam : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hlam_half
  norm_num at hlam_halfR
  have hlam1R : (lam : ℝ) < 1 := by linarith
  let r := fun j ↦ nearestSeat (quota v H j)
  let r' := fun j ↦ nearestSeat (quota v HScaled j)
  have hsumScaled : ∑ i, hScaled i = HScaled := sum_cast_rat_eq_mul hsum hH_eq hh_eq
  have hh_form : ∀ i : Fin 5, h i = if (i : ℕ) < 2 then r i + 1 else r i := by
    intro i
    rw [hh_val, nisAlloc_def]
    dsimp only [r]
    rw [ite_eq_left (by omega : ∑ j, nearestSeat (quota v H j) ≤ H)]
    have hdiff : H - ∑ j, nearestSeat (quota v H j) = 2 := by omega
    rw [hdiff]
  have hr'_tail : ∀ i : Fin 5, 2 ≤ (i : ℕ) → r' i = hScaled i := by
    intro i hi
    have hi_eq : r i = h i := by rw [hh_form i, ite_eq_right (by omega)]
    dsimp only [r']
    rw [quota_scaled_eq_mul v H HScaled lam hH_eq i]
    exact nearestSeat_mul_eq_of_nearestSeat_eq (quota_nonneg hv H i) hlam0R hlam1R
      (by exact_mod_cast hh_eq i) hi_eq
  have hr'_head : ∀ i : Fin 5, (i : ℕ) < 2 →
      hScaled i - 1 ≤ r' i ∧ r' i ≤ hScaled i := by
    intro i hi
    have hi_eq : r i = h i - 1 := by rw [hh_form i, ite_eq_left hi]; omega
    dsimp only [r']
    rw [quota_scaled_eq_mul v H HScaled lam hH_eq i]
    exact nearestSeat_mul_bounds_sub (quota_nonneg hv H i) hlam0R hlam1R
      (by exact_mod_cast hh_eq i) hi_eq
  have hr'1 : r' 1 = hScaled 1 := by
    by_contra hne
    have hbound1 := hr'_head 1 (by decide)
    have hlt1 : r' 1 < hScaled 1 := lt_of_le_of_ne hbound1.2 hne
    have hltR : quota v H 1 < (r 1 : ℝ) := by
      have hns_lt : (lam : ℝ) * quota v H 1 + 1 / 2 < (hScaled 1 : ℝ) := by
        have hfl_lt : ⌊(lam : ℝ) * quota v H 1 + 1 / 2⌋₊ < hScaled 1 := by
          dsimp only [r'] at hlt1
          rw [quota_scaled_eq_mul v H HScaled lam hH_eq 1, nearestSeat_def] at hlt1
          exact hlt1
        exact (Nat.floor_lt (by linarith [mul_nonneg hlam0R.le (quota_nonneg hv H 1)])).mp hfl_lt
      have hs1 : (hScaled 1 : ℝ) = (lam : ℝ) * (h 1 : ℝ) := by exact_mod_cast hh_eq 1
      have hr1_eq : (h 1 : ℝ) = (r 1 : ℝ) + 1 := by
        have := hh_form 1
        rw [ite_eq_left (by decide)] at this
        exact_mod_cast this
      rw [hs1, hr1_eq, mul_add, mul_one] at hns_lt
      have hmul : (lam : ℝ) * quota v H 1 < (lam : ℝ) * (r 1 : ℝ) := by linarith
      exact lt_of_mul_lt_mul_left hmul hlam0R.le
    let d : Fin 5 → ℕ := fun i ↦ r i - ⌊quota v H i⌋₊
    have hd_spec : ∀ i, r i = ⌊quota v H i⌋₊ + d i ∧ d i ≤ 1 := by
      intro i
      have h1 : ⌊quota v H i⌋₊ ≤ r i := floor_le_nearestSeat _
      have h2 : r i ≤ ⌈quota v H i⌉₊ := nearestSeat_le_ceil _
      have h3 : ⌈quota v H i⌉₊ ≤ ⌊quota v H i⌋₊ + 1 := Nat.ceil_le_floor_add_one _
      dsimp only [d]
      constructor <;> omega
    have hd1 : d 1 = 1 := by
      have hle_fl : ⌊quota v H 1⌋₊ ≤ r 1 := (hd_spec 1).1 ▸ Nat.le_add_right _ _
      have hne_fl : ⌊quota v H 1⌋₊ ≠ r 1 := by
        intro heq
        have hfl_le := Nat.floor_le (quota_nonneg hv H 1)
        rw [heq] at hfl_le
        linarith
      have := (hd_spec 1).2
      dsimp only [d] at this ⊢
      omega
    have hsum_eq : ∑ i, Int.fract (quota v H i) = ∑ i, (d i : ℝ) + 2 := by
      have hq_sum : ∑ i, quota v H i = (H : ℝ) := sum_quota (by decide) hv H
      have hsplit : ∑ i : Fin 5, quota v H i =
          ∑ i : Fin 5, (⌊quota v H i⌋₊ : ℝ) + ∑ i : Fin 5, Int.fract (quota v H i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfl : (⌊quota v H i⌋ : ℝ) = (⌊quota v H i⌋₊ : ℝ) := by
          rw [← Int.natCast_floor_eq_floor (quota_nonneg hv H i), Int.cast_natCast]
        linarith [Int.floor_add_fract (quota v H i)]
      have hS_split : (H : ℝ) = ∑ i : Fin 5, (⌊quota v H i⌋₊ : ℝ) + ∑ i : Fin 5, (d i : ℝ) + 2 := by
        have hS_R : ((∑ i, r i : ℕ) : ℝ) + 2 = (H : ℝ) := by exact_mod_cast hS
        have hr_sum : ∑ i : Fin 5, (r i : ℝ) =
            ∑ i : Fin 5, (⌊quota v H i⌋₊ : ℝ) + ∑ i : Fin 5, (d i : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact_mod_cast (hd_spec i).1
        rw [cast_sum_eq] at hS_R
        linarith
      linarith
    exact fract_sum_five_lt_contradiction (quota_nonneg hv H) (fun i ↦ (hd_spec i).1)
      (fun i ↦ (hd_spec i).2) hsum_eq hd1
  have hS'_eq : ∑ i, r' i = r' 0 + ∑ i ∈ Finset.univ.erase 0, hScaled i := by
    rw [← Finset.add_sum_erase Finset.univ r' (Finset.mem_univ 0)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hi_val : (i : ℕ) = 1 ∨ 2 ≤ (i : ℕ) := by fin_cases i <;> simp at hi0 ⊢
    rcases hi_val with hi1 | hi2
    · have hi1' : i = 1 := Fin.ext hi1
      rw [hi1', hr'1]
    · exact hr'_tail i hi2
  have hbound0 := hr'_head 0 (by decide)
  have hHScaled_split : HScaled = hScaled 0 + ∑ i ∈ Finset.univ.erase 0, hScaled i := by
    rw [← hsumScaled, ← Finset.add_sum_erase Finset.univ hScaled (Finset.mem_univ 0)]
  have hS'_le : ∑ i, r' i ≤ HScaled := by omega
  rw [mem_nisMethod_iff]
  ext i
  rw [nisAlloc_def]
  dsimp only
  rw [ite_eq_left hS'_le]
  have hdiff : HScaled - ∑ j, r' j = hScaled 0 - r' 0 := by omega
  rcases hbound0 with ⟨h0_lo, h0_hi⟩
  dsimp only [r'] at h0_lo h0_hi hr'1 hr'_tail hdiff
  rw [hdiff]
  fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · by_cases hlt0 : (0 : ℕ) < hScaled 0 - nearestSeat (quota v HScaled 0)
    · rw [ite_eq_left hlt0]
      omega
    · rw [ite_eq_right hlt0]
      omega
  · rw [ite_eq_right (by omega), hr'1]
  · rw [ite_eq_right (by omega), hr'_tail 2 (by decide)]
  · rw [ite_eq_right (by omega), hr'_tail 3 (by decide)]
  · rw [ite_eq_right (by omega), hr'_tail 4 (by decide)]

private theorem nis_five_lt_half_over {v : Fin 5 → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin 5 → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hH : 0 < H) (hsum : ∑ i, h i = H)
    (hS : ∑ j, nearestSeat (quota v H j) = H + 2)
    (hh_val : h = nisAlloc v H)
    (hlam0 : 0 < lam) (hlam_half : lam < 1 / 2)
    (hH_eq : (HScaled : ℚ) = lam * (H : ℚ))
    (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    hScaled ∈ nisMethod v HScaled := by
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam_halfR : (lam : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hlam_half
  norm_num at hlam_halfR
  have hlam1R : (lam : ℝ) < 1 := by linarith
  let r := fun j ↦ nearestSeat (quota v H j)
  let r' := fun j ↦ nearestSeat (quota v HScaled j)
  have hsumScaled : ∑ i, hScaled i = HScaled := sum_cast_rat_eq_mul hsum hH_eq hh_eq
  have hr_pos : ∀ j : Fin 5, 0 < r j := by
    intro j
    by_contra hj
    have hj0 : r j = 0 := Nat.eq_zero_of_not_pos hj
    have hsum_rem : (∑ i, r i : ℝ) ≤ (H : ℝ) - quota v H j + 2 := by
      have hsum_erase : (∑ i, r i : ℝ) = ∑ i ∈ Finset.univ.erase j, (r i : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (r i : ℝ)) (Finset.mem_univ j),
          hj0, Nat.cast_zero, zero_add]
      have hcard4 : (Finset.univ.erase j).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      calc
        (∑ i, r i : ℝ) = ∑ i ∈ Finset.univ.erase j, (r i : ℝ) := hsum_erase
        _ ≤ ∑ i ∈ Finset.univ.erase j, (quota v H i + 1 / 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            linarith [nearestSeat_sub_half_le (quota_nonneg hv H i)]
        _ = ∑ i ∈ Finset.univ.erase j, quota v H i +
              ∑ _i ∈ Finset.univ.erase j, (1 / 2 : ℝ) := Finset.sum_add_distrib
        _ = (H : ℝ) - quota v H j + 2 := by
            have hq_split : ∑ i : Fin 5, quota v H i =
                quota v H j + ∑ i ∈ Finset.univ.erase j, quota v H i := by
              rw [← Finset.add_sum_erase Finset.univ (quota v H) (Finset.mem_univ j)]
            rw [sum_quota (by decide) hv H] at hq_split
            rw [Finset.sum_const, hcard4, nsmul_eq_mul]
            linarith
    have hq_pos : 0 < quota v H j := quota_pos hv hH j
    have hSR : (∑ i, r i : ℝ) = (H : ℝ) + 2 := by exact_mod_cast hS
    linarith
  have hh_form : ∀ i : Fin 5, h i = if (i : ℕ) < 3 then r i else r i - 1 := by
    intro i
    rw [hh_val, nisAlloc_def]
    dsimp only [r]
    rw [ite_eq_right (by omega : ¬ ∑ j, nearestSeat (quota v H j) ≤ H), hS]
    have hdiff : H + 2 - H = 2 := by omega
    rw [hdiff]
    have hfilt : (Finset.univ.filter (fun j : Fin 5 ↦ i < j ∧ 0 < r j)).card =
        (Finset.univ.filter (fun j : Fin 5 ↦ i < j)).card := by
      congr 1
      ext j
      simp [hr_pos j]
    rw [hfilt]
    fin_cases i <;> dsimp only
    · rw [ite_eq_right (fun hp ↦ absurd hp.2 (by
        rw [show (Finset.univ.filter (fun x : Fin 5 ↦ ⟨0, by decide⟩ < x)).card = 4 by decide]
        omega))]
      rfl
    · rw [ite_eq_right (fun hp ↦ absurd hp.2 (by
        rw [show (Finset.univ.filter (fun x : Fin 5 ↦ ⟨1, by decide⟩ < x)).card = 3 by decide]
        omega))]
      rfl
    · rw [ite_eq_right (fun hp ↦ absurd hp.2 (by
        rw [show (Finset.univ.filter (fun x : Fin 5 ↦ ⟨2, by decide⟩ < x)).card = 2 by decide]
        omega))]
      rfl
    · rw [ite_eq_left ⟨hr_pos 3, by
        rw [show (Finset.univ.filter (fun x : Fin 5 ↦ ⟨3, by decide⟩ < x)).card = 1 by decide]
        omega⟩]
      rfl
    · rw [ite_eq_left ⟨hr_pos 4, by
        rw [show (Finset.univ.filter (fun x : Fin 5 ↦ ⟨4, by decide⟩ < x)).card = 0 by decide]
        omega⟩]
      rfl
  have hr'_head : ∀ i : Fin 5, (i : ℕ) < 3 → r' i = hScaled i := by
    intro i hi
    have hi_eq : r i = h i := by rw [hh_form i, ite_eq_left hi]
    dsimp only [r']
    rw [quota_scaled_eq_mul v H HScaled lam hH_eq i]
    exact nearestSeat_mul_eq_of_nearestSeat_eq (quota_nonneg hv H i) hlam0R hlam1R
      (by exact_mod_cast hh_eq i) hi_eq
  have hr'_tail : ∀ i : Fin 5, 3 ≤ (i : ℕ) →
      hScaled i ≤ r' i ∧ r' i ≤ hScaled i + 1 := by
    intro i hi
    have hi_eq : r i = h i + 1 := by
      have := hh_form i
      rw [ite_eq_right (by omega : ¬ (i : ℕ) < 3)] at this
      have := hr_pos i
      omega
    dsimp only [r']
    rw [quota_scaled_eq_mul v H HScaled lam hH_eq i]
    exact nearestSeat_mul_bounds_add (quota_nonneg hv H i) hlam0R hlam1R
      (by exact_mod_cast hh_eq i) hi_eq
  have hr'3 : r' 3 = hScaled 3 := by
    by_contra hne
    have hbound3 := hr'_tail 3 (by decide)
    have hgt3 : hScaled 3 + 1 ≤ r' 3 := by omega
    have hltR : (r 3 : ℝ) < quota v H 3 := by
      have hns_le : (hScaled 3 : ℝ) + 1 ≤ (lam : ℝ) * quota v H 3 + 1 / 2 := by
        have hfl_le : hScaled 3 + 1 ≤ ⌊(lam : ℝ) * quota v H 3 + 1 / 2⌋₊ := by
          dsimp only [r'] at hgt3
          rw [quota_scaled_eq_mul v H HScaled lam hH_eq 3, nearestSeat_def] at hgt3
          exact hgt3
        have h1 : ((hScaled 3 + 1 : ℕ) : ℝ) ≤ (⌊(lam : ℝ) * quota v H 3 + 1 / 2⌋₊ : ℝ) := by
          exact_mod_cast hfl_le
        have h2 : (⌊(lam : ℝ) * quota v H 3 + 1 / 2⌋₊ : ℝ) ≤ (lam : ℝ) * quota v H 3 + 1 / 2 :=
          Nat.floor_le (by linarith [mul_nonneg hlam0R.le (quota_nonneg hv H 3)])
        push_cast at h1
        linarith
      have hs3 : (hScaled 3 : ℝ) = (lam : ℝ) * (h 3 : ℝ) := by exact_mod_cast hh_eq 3
      have hr3_eq : (r 3 : ℝ) = (h 3 : ℝ) + 1 := by
        have := hh_form 3
        rw [ite_eq_right (by decide)] at this
        have := hr_pos 3
        have : r 3 = h 3 + 1 := by omega
        exact_mod_cast this
      rw [hs3] at hns_le
      have hmul : (lam : ℝ) * (r 3 : ℝ) < (lam : ℝ) * quota v H 3 := by
        rw [hr3_eq, mul_add, mul_one]
        linarith
      exact lt_of_mul_lt_mul_left hmul hlam0R.le
    let d : Fin 5 → ℕ := fun i ↦ r i - ⌊quota v H i⌋₊
    have hd_spec : ∀ i, r i = ⌊quota v H i⌋₊ + d i ∧ d i ≤ 1 := by
      intro i
      have h1 : ⌊quota v H i⌋₊ ≤ r i := floor_le_nearestSeat _
      have h2 : r i ≤ ⌈quota v H i⌉₊ := nearestSeat_le_ceil _
      have h3 : ⌈quota v H i⌉₊ ≤ ⌊quota v H i⌋₊ + 1 := Nat.ceil_le_floor_add_one _
      dsimp only [d]
      constructor <;> omega
    have hd3 : d 3 = 0 := by
      have h1 : ⌊quota v H 3⌋₊ ≤ r 3 := (hd_spec 3).1 ▸ Nat.le_add_right _ _
      have h2 : r 3 ≤ ⌊quota v H 3⌋₊ := by
        have hR : (r 3 : ℝ) < (⌊quota v H 3⌋₊ : ℝ) + 1 := by
          linarith [Nat.lt_floor_add_one (quota v H 3)]
        have hN : r 3 < ⌊quota v H 3⌋₊ + 1 := by exact_mod_cast hR
        omega
      dsimp only [d]
      omega
    have hx3 : 0 < Int.fract (quota v H 3) := by
      have hfl : (⌊quota v H 3⌋ : ℝ) = (⌊quota v H 3⌋₊ : ℝ) := by
        rw [← Int.natCast_floor_eq_floor (quota_nonneg hv H 3), Int.cast_natCast]
      have hle : (⌊quota v H 3⌋₊ : ℝ) ≤ (r 3 : ℝ) := by
        exact_mod_cast ((hd_spec 3).1 ▸ Nat.le_add_right _ _)
      linarith [Int.floor_add_fract (quota v H 3)]
    have hsum_eq : ∑ i, (d i : ℝ) = ∑ i, Int.fract (quota v H i) + 2 := by
      have hsplit : ∑ i : Fin 5, quota v H i =
          ∑ i : Fin 5, (⌊quota v H i⌋₊ : ℝ) + ∑ i : Fin 5, Int.fract (quota v H i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfl : (⌊quota v H i⌋ : ℝ) = (⌊quota v H i⌋₊ : ℝ) := by
          rw [← Int.natCast_floor_eq_floor (quota_nonneg hv H i), Int.cast_natCast]
        linarith [Int.floor_add_fract (quota v H i)]
      have hq_sum : ∑ i, quota v H i = (H : ℝ) := sum_quota (by decide) hv H
      have hS_R : ((∑ i, r i : ℕ) : ℝ) = (H : ℝ) + 2 := by exact_mod_cast hS
      have hr_sum : ∑ i : Fin 5, (r i : ℝ) =
          ∑ i : Fin 5, (⌊quota v H i⌋₊ : ℝ) + ∑ i : Fin 5, (d i : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact_mod_cast (hd_spec i).1
      rw [cast_sum_eq] at hS_R
      linarith
    exact fract_sum_five_gt_contradiction (quota_nonneg hv H) (fun i ↦ (hd_spec i).1)
      (fun i ↦ (hd_spec i).2) hsum_eq hd3 hx3
  have hS'_eq : ∑ i, r' i = r' 4 + ∑ i ∈ Finset.univ.erase 4, hScaled i := by
    rw [← Finset.add_sum_erase Finset.univ r' (Finset.mem_univ 4)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi4 : i ≠ 4 := (Finset.mem_erase.mp hi).1
    have hi_val : (i : ℕ) < 3 ∨ i = 3 := by fin_cases i <;> simp at hi4 ⊢
    rcases hi_val with hi3 | rfl
    · exact hr'_head i hi3
    · exact hr'3
  have hbound4 := hr'_tail 4 (by decide)
  have hHScaled_split : HScaled = hScaled 4 + ∑ i ∈ Finset.univ.erase 4, hScaled i := by
    rw [← hsumScaled, ← Finset.add_sum_erase Finset.univ hScaled (Finset.mem_univ 4)]
  rw [mem_nisMethod_iff]
  rcases le_or_gt (∑ i, r' i) HScaled with hle' | hlt'
  · have hr'4 : r' 4 = hScaled 4 := by omega
    have hS'_eq_H : ∑ i, r' i = HScaled := by omega
    ext i
    rw [nisAlloc_def]
    dsimp only
    rw [ite_eq_left hS'_eq_H.le]
    have hnot : ¬ (i : ℕ) < HScaled - ∑ j, r' j := by rw [hS'_eq_H]; omega
    rw [ite_eq_right hnot]
    fin_cases i
    · exact (hr'_head 0 (by decide)).symm
    · exact (hr'_head 1 (by decide)).symm
    · exact (hr'_head 2 (by decide)).symm
    · exact hr'3.symm
    · exact hr'4.symm
  · have hr'4 : r' 4 = hScaled 4 + 1 := by omega
    have hS'_eq_H : ∑ i, r' i = HScaled + 1 := by omega
    have hr'4_pos : 0 < r' 4 := by omega
    ext i
    rw [nisAlloc_def]
    dsimp only
    rw [ite_eq_right (Nat.not_le_of_gt hlt'), hS'_eq_H]
    have hdiff : HScaled + 1 - HScaled = 1 := by omega
    rw [hdiff]
    dsimp only [r'] at hr'_head hr'3 hr'4
    fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hc : 1 ≤ (Finset.univ.filter (fun j : Fin 5 ↦ (0 : Fin 5) < j ∧
          0 < nearestSeat (quota v HScaled j))).card :=
        Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hr'4_pos⟩⟩
      rw [ite_eq_right (fun hp ↦ absurd hp.2 (by omega)), hr'_head 0 (by decide)]
    · have hc : 1 ≤ (Finset.univ.filter (fun j : Fin 5 ↦ (1 : Fin 5) < j ∧
          0 < nearestSeat (quota v HScaled j))).card :=
        Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hr'4_pos⟩⟩
      rw [ite_eq_right (fun hp ↦ absurd hp.2 (by omega)), hr'_head 1 (by decide)]
    · have hc : 1 ≤ (Finset.univ.filter (fun j : Fin 5 ↦ (2 : Fin 5) < j ∧
          0 < nearestSeat (quota v HScaled j))).card :=
        Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hr'4_pos⟩⟩
      rw [ite_eq_right (fun hp ↦ absurd hp.2 (by omega)), hr'_head 2 (by decide)]
    · have hc : 1 ≤ (Finset.univ.filter (fun j : Fin 5 ↦ (3 : Fin 5) < j ∧
          0 < nearestSeat (quota v HScaled j))).card :=
        Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hr'4_pos⟩⟩
      rw [ite_eq_right (fun hp ↦ absurd hp.2 (by omega)), hr'3]
    · have hfilt : Finset.univ.filter (fun j : Fin 5 ↦ (4 : Fin 5) < j ∧
          0 < nearestSeat (quota v HScaled j)) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hj, _⟩
        fin_cases j <;> simp at hj
      rw [ite_eq_left ⟨hr'4_pos, by rw [hfilt]; simp⟩, hr'4]
      omega

/-- Repaired proportional consistency for NIS at `n = 5` under strict `lam < 1 / 2`. -/
theorem nisMethod_isPropConsistent_five_lt_half (v : Fin 5 → ℝ) (H : ℕ) (h : Fin 5 → ℕ)
    (hv : ∀ i, 0 < v i) (hanti : Antitone v) (hH : 0 < H) (hh : h ∈ nisMethod v H)
    (lam : ℚ) (HScaled : ℕ) (hScaled : Fin 5 → ℕ)
    (hlam0 : 0 < lam) (hlam_half : lam < 1 / 2)
    (hH_eq : (HScaled : ℚ) = lam * (H : ℚ))
    (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    hScaled ∈ nisMethod v HScaled := by
  have hlam1 : lam < 1 := lt_trans hlam_half (by norm_num)
  have hnot : ¬ (Even 5 ∧ ∀ i : Fin 5, Int.fract (quota v H i) = 1 / 2) := by
    rintro ⟨heven, _⟩
    exact absurd heven (by decide)
  have habs := abs_sum_nearestSeat_sub_le (by decide) hv H hnot
  have hbound : |(∑ j : Fin 5, (nearestSeat (quota v H j) : ℤ)) - (H : ℤ)| ≤ 2 := habs
  have hh_val := (mem_nisMethod_iff v H h).mp hh
  have hsum : ∑ i, h i = H := by rw [hh_val]; exact sum_nisAlloc (by decide) hv H
  let S := ∑ j : Fin 5, nearestSeat (quota v H j)
  by_cases habs1 : |(S : ℤ) - (H : ℤ)| ≤ 1
  · exact nisMethod_scaled_of_abs_le_one (by decide) hv hanti hH habs1 hh hlam0 hlam1 hH_eq hh_eq
  · have hcases : S + 2 = H ∨ S = H + 2 := by
      have h1 := abs_le.mp hbound
      rw [abs_le] at habs1
      rw [← Nat.cast_sum] at h1
      dsimp only [S] at habs1 ⊢
      omega
    rcases hcases with hS_under | hS_over
    · exact nis_five_lt_half_under hv hsum hS_under hh_val hlam0 hlam_half hH_eq hh_eq
    · exact nis_five_lt_half_over hv hH hsum hS_over hh_val hlam0 hlam_half hH_eq hh_eq

/-- Disproof of proportional consistency for NIS at the `n = 5, lam = 1 / 2` boundary: on
`v = (15, 11, 7, 6, 5)` and `H = 22`, NIS returns `(8, 6, 4, 2, 2)`, whose half `(4, 3, 2, 1, 1)`
is not in `nisMethod v 11` (where NIS returns `(4, 3, 2, 2, 0)`). -/
theorem not_isPropConsistent_nis_five_eq_half :
    ¬ ∀ (v : Fin 5 → ℝ) (H : ℕ) (h : Fin 5 → ℕ),
      (∀ i, 0 < v i) → Antitone v → 0 < H → h ∈ nisMethod v H →
      ∀ (lam : ℚ) (HScaled : ℕ) (hScaled : Fin 5 → ℕ),
        0 < lam → lam ≤ 1 / 2 →
        (HScaled : ℚ) = lam * (H : ℚ) →
        (∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) →
        hScaled ∈ nisMethod v HScaled := by
  intro hpc
  let v : Fin 5 → ℝ := ![15, 11, 7, 6, 5]
  let h : Fin 5 → ℕ := ![8, 6, 4, 2, 2]
  let hScaled : Fin 5 → ℕ := ![4, 3, 2, 1, 1]
  have hv : ∀ i : Fin 5, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hanti : Antitone v := antitone_of_fin_succ fun i hi ↦ by
    fin_cases i <;> simp at hi <;> norm_num [v]
  have htot : totalPop v = 44 := by rw [totalPop_def, Fin.sum_univ_five]; norm_num [v]
  have hr22 : ∀ i : Fin 5,
      nearestSeat (quota v 22 i) = (![8, 6, 4, 3, 3] : Fin 5 → ℕ) i := by
    intro i
    fin_cases i <;>
      (rw [quota_def, popProp_def, htot];
       exact nearestSeat_eq_of_bounds (by norm_num [v]) (by norm_num [v]))
  have hS22 : ∑ j, nearestSeat (quota v 22 j) = 24 := by
    rw [Fin.sum_univ_five, hr22 0, hr22 1, hr22 2, hr22 3, hr22 4]; norm_num
  have hr22_pos : ∀ j : Fin 5, 0 < nearestSeat (quota v 22 j) := fun j ↦ by
    rw [hr22 j]; fin_cases j <;> decide
  have hh_mem : h ∈ nisMethod v 22 := by
    rw [mem_nisMethod_iff]
    ext i
    rw [nisAlloc_def]
    dsimp only
    rw [ite_eq_right (by omega : ¬ ∑ j, nearestSeat (quota v 22 j) ≤ 22), hS22]
    have hcard :
        (Finset.univ.filter (fun k : Fin 5 ↦ i < k ∧ 0 < nearestSeat (quota v 22 k))).card =
        (Finset.univ.filter (fun k : Fin 5 ↦ i < k)).card := by
      congr 1; ext j; simp [hr22_pos j]
    simp only [hcard, hr22 i]
    fin_cases i <;> norm_num [h] <;> decide
  have hscaled_mem : hScaled ∈ nisMethod v 11 := by
    refine hpc v 22 h hv hanti (by decide) hh_mem (1 / 2) 11 hScaled
      (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
    fin_cases i <;> norm_num [h, hScaled]
  rw [mem_nisMethod_iff] at hscaled_mem
  have hr11 : ∀ i : Fin 5,
      nearestSeat (quota v 11 i) = (![4, 3, 2, 2, 1] : Fin 5 → ℕ) i := by
    intro i
    fin_cases i <;>
      (rw [quota_def, popProp_def, htot];
       exact nearestSeat_eq_of_bounds (by norm_num [v]) (by norm_num [v]))
  have hS11 : ∑ j, nearestSeat (quota v 11 j) = 12 := by
    rw [Fin.sum_univ_five, hr11 0, hr11 1, hr11 2, hr11 3, hr11 4]; norm_num
  have h3 := congrFun hscaled_mem 3
  rw [nisAlloc_def] at h3
  dsimp only at h3
  rw [ite_eq_right (by omega : ¬ ∑ j, nearestSeat (quota v 11 j) ≤ 11), hS11] at h3
  have hr11_4 : 0 < nearestSeat (quota v 11 4) := by rw [hr11 4]; decide
  have hcard3 : (Finset.univ.filter (fun k : Fin 5 ↦ (3 : Fin 5) < k ∧
      0 < nearestSeat (quota v 11 k))).card = 1 := by
    have hfilt : Finset.univ.filter (fun k : Fin 5 ↦ (3 : Fin 5) < k ∧
        0 < nearestSeat (quota v 11 k)) = {(4 : Fin 5)} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨hk, _⟩; fin_cases k <;> simp at hk ⊢
      · rintro rfl; exact ⟨by decide, hr11_4⟩
    rw [hfilt, Finset.card_singleton]
  simp only [hr11 3, hcard3] at h3
  norm_num [hScaled] at h3

/-- For `n = 5` and `lam = 4 / 5 > 1 / 2`, NIS fails proportional consistency on
`v = (14.375, 9.35, 5.425, 5.425, 5.425)` at `H = 40`: `nisAlloc v 40 = (15, 10, 5, 5, 5)`, while
`nisAlloc v 32 = (13, 7, 4, 4, 4) ≠ (12, 8, 4, 4, 4)`. -/
theorem nis_five_gt_half_example :
    ∃ (v : Fin 5 → ℝ) (h hScaled h' : Fin 5 → ℕ),
      v 0 = 14.375 ∧ v 1 = 9.35 ∧ v 2 = 5.425 ∧ v 3 = 5.425 ∧ v 4 = 5.425 ∧
      (∀ i, 0 < v i) ∧ Antitone v ∧
      h ∈ nisMethod v 40 ∧ h 0 = 15 ∧ h 1 = 10 ∧ h 2 = 5 ∧ h 3 = 5 ∧ h 4 = 5 ∧
      (∀ i, (hScaled i : ℚ) = (4 / 5 : ℚ) * (h i : ℚ)) ∧
      h' ∈ nisMethod v 32 ∧ h' 0 = 13 ∧ h' 1 = 7 ∧ h' 2 = 4 ∧ h' 3 = 4 ∧ h' 4 = 4 ∧
      hScaled ∉ nisMethod v 32 := by
  let v : Fin 5 → ℝ := ![14.375, 9.35, 5.425, 5.425, 5.425]
  let h : Fin 5 → ℕ := ![15, 10, 5, 5, 5]
  let hScaled : Fin 5 → ℕ := ![12, 8, 4, 4, 4]
  let h' : Fin 5 → ℕ := ![13, 7, 4, 4, 4]
  refine ⟨v, h, hScaled, h', rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro i; fin_cases i <;> norm_num [v]
  · exact antitone_of_fin_succ fun i hi ↦ by fin_cases i <;> simp at hi <;> norm_num [v]
  · have htot : totalPop v = 40 := by rw [totalPop_def, Fin.sum_univ_five]; norm_num [v]
    have hr40 : ∀ i : Fin 5,
        nearestSeat (quota v 40 i) = (![14, 9, 5, 5, 5] : Fin 5 → ℕ) i := by
      intro i
      fin_cases i <;>
        (rw [quota_def, popProp_def, htot];
         exact nearestSeat_eq_of_bounds (by norm_num [v]) (by norm_num [v]))
    have hS40 : ∑ j, nearestSeat (quota v 40 j) = 38 := by
      rw [Fin.sum_univ_five, hr40 0, hr40 1, hr40 2, hr40 3, hr40 4]; norm_num
    rw [mem_nisMethod_iff]
    ext i
    rw [nisAlloc_def]
    dsimp only
    rw [ite_eq_left (by omega : ∑ j, nearestSeat (quota v 40 j) ≤ 40), hS40, hr40 i]
    fin_cases i <;> norm_num [h]
  · intro i; fin_cases i <;> norm_num [h, hScaled]
  · have htot : totalPop v = 40 := by rw [totalPop_def, Fin.sum_univ_five]; norm_num [v]
    have hr32 : ∀ i : Fin 5,
        nearestSeat (quota v 32 i) = (![12, 7, 4, 4, 4] : Fin 5 → ℕ) i := by
      intro i
      fin_cases i <;>
        (rw [quota_def, popProp_def, htot];
         exact nearestSeat_eq_of_bounds (by norm_num [v]) (by norm_num [v]))
    have hS32 : ∑ j, nearestSeat (quota v 32 j) = 31 := by
      rw [Fin.sum_univ_five, hr32 0, hr32 1, hr32 2, hr32 3, hr32 4]; norm_num
    rw [mem_nisMethod_iff]
    ext i
    rw [nisAlloc_def]
    dsimp only
    rw [ite_eq_left (by omega : ∑ j, nearestSeat (quota v 32 j) ≤ 32), hS32, hr32 i]
    fin_cases i <;> norm_num [h']
  · have htot : totalPop v = 40 := by rw [totalPop_def, Fin.sum_univ_five]; norm_num [v]
    have hr32 : ∀ i : Fin 5,
        nearestSeat (quota v 32 i) = (![12, 7, 4, 4, 4] : Fin 5 → ℕ) i := by
      intro i
      fin_cases i <;>
        (rw [quota_def, popProp_def, htot];
         exact nearestSeat_eq_of_bounds (by norm_num [v]) (by norm_num [v]))
    have hS32 : ∑ j, nearestSeat (quota v 32 j) = 31 := by
      rw [Fin.sum_univ_five, hr32 0, hr32 1, hr32 2, hr32 3, hr32 4]; norm_num
    rw [mem_nisMethod_iff]
    intro heq
    have h0 := congrFun heq 0
    rw [nisAlloc_def] at h0
    dsimp only at h0
    rw [ite_eq_left (by omega : ∑ j, nearestSeat (quota v 32 j) ≤ 32), hS32, hr32 0] at h0
    norm_num [hScaled] at h0

/-- In the `n = 5, lam = 4 / 5` counterexample, the raw weight vector `(14.375, 9.35, 5.425,
5.425, 5.425)` sums to `40`, so dividing by `75` gives `40 / 75 ≠ 1`. -/
theorem line312_weights_sum_ne_one :
    ∀ v : Fin 5 → ℝ,
      v 0 = 14.375 → v 1 = 9.35 → v 2 = 5.425 → v 3 = 5.425 → v 4 = 5.425 →
      (1 / 75 : ℝ) * (∑ i, v i) = 40 / 75 ∧ (1 / 75 : ℝ) * (∑ i, v i) ≠ 1 := by
  intro v h0 h1 h2 h3 h4
  have hsum : ∑ i, v i = 40 := by
    rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
    norm_num
  rw [hsum]
  constructor <;> norm_num

end Papers.arxiv_2311_06969
