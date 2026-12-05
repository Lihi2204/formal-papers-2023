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

public import Papers.arxiv_2311_06969.Rounding

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nearest-Integer Extremes Method and Scaled Rounding Bounds

This module formalizes the nearest-integer sum bounds, scaled rounding criteria, and full
Balinski–Young proportionality of the Nearest-Integer Extremes (NIE) apportionment method from
Jones, McCune, and Wilson, *Proportional Consistency of Apportionment Methods*
(`arXiv:2311.06969v1`), working under standard Lean axioms.

## Main declarations

- `sum_nearestSeat_bounds`, `sum_nearestSeat_lt_add_half_div_two`, `abs_sum_nearestSeat_sub_le`,
  `sum_nisAlloc`: nearest-integer quota sum bounds and proof that `nisAlloc` sums to `H`.
- `sum_nearestSeat_scaled_eq_of_eq`, `sum_nearestSeat_scaled_bounds_of_le`,
  `sum_nearestSeat_scaled_bounds_of_ge`, `sum_nearestSeat_scaled_eq_of_le_inv`: scaled
  nearest-integer sum bounds and exactness thresholds under monotone adjustment.
- `nieAlloc_le_nearestSeat_of_lt`, `nearestSeat_le_nieAlloc_of_le`,
  `nisAlloc_le_nearestSeat_of_lt`, `nearestSeat_le_nisAlloc_of_le`, `nisMethod_scaled_of_le_third`,
  `nieMethod_scaled_of_le_inv`, `lemma3ii_non_monotone_counterexample`: monotone-adjustment bounds
  for NIE/NIS, scaling corollaries, and a counterexample showing monotone adjustment is necessary.
- `nieMethod_isPropConsistent`, `nieMethod_isHomogeneous`, `nieMethod_isWeaklyProportional`,
  `nieMethod_isProportional`: full Balinski–Young proportionality of the NIE method.

## Source correspondence

- Nearest-integer quota sum bounds, NIE and NIS definitions, Lemma 3 (`\label{rounding}` /
  `\label{NISbounds2}`), and scaling corollaries: Section `Divisor and Quota Methods and
  Proportional Consistency`.
- Proposition 7 (`\label{prop7}`): Section `Divisor and Quota Methods and Proportional
  Consistency`.
-/

@[expose] public section

namespace Papers.arxiv_2311_06969

/-! ### Nearest-Integer Sum Bounds and NIS Seat Sum -/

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

/-- Sum bounds for nearest-integer rounded quotas: for `0 < n` and positive populations,
`H - n / 2 < ∑ i, nearestSeat (quota v H i) ≤ H + n / 2`. -/
theorem sum_nearestSeat_bounds {n : ℕ} {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (H : ℕ) :
    (H : ℝ) - (n : ℝ) / 2 < ∑ i, (nearestSeat (quota v H i) : ℝ) ∧
      ∑ i, (nearestSeat (quota v H i) : ℝ) ≤ (H : ℝ) + (n : ℝ) / 2 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hhalf : ∑ _i : Fin n, (1 / 2 : ℝ) = (n : ℝ) / 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hlo : (H : ℝ) - (n : ℝ) / 2 < ∑ i, (nearestSeat (quota v H i) : ℝ) := by
    have hlt : ∑ i : Fin n, (quota v H i - 1 / 2) <
        ∑ i : Fin n, (nearestSeat (quota v H i) : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
      linarith [lt_nearestSeat_add_half (quota v H i)]
    rw [Finset.sum_sub_distrib, sum_quota hn hv H, hhalf] at hlt
    exact hlt
  have hhi : ∑ i, (nearestSeat (quota v H i) : ℝ) ≤ (H : ℝ) + (n : ℝ) / 2 := by
    have hle : ∑ i : Fin n, (nearestSeat (quota v H i) : ℝ) ≤
        ∑ i : Fin n, (quota v H i + 1 / 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      linarith [nearestSeat_sub_half_le (quota_nonneg hv H i)]
    rw [Finset.sum_add_distrib, sum_quota hn hv H, hhalf] at hle
    exact hle
  exact ⟨hlo, hhi⟩

private theorem fract_eq_half_of_nearestSeat_eq_add_half {x : ℝ}
    (hx : (nearestSeat x : ℝ) = x + 1 / 2) : Int.fract x = 1 / 2 := by
  have hx_eq : x = (((nearestSeat x : ℤ) - 1 : ℤ) : ℝ) + 1 / 2 := by
    push_cast
    linarith
  rw [hx_eq, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩

/-- The upper bound `∑ i, nearestSeat (quota v H i) ≤ H + n / 2` is strict unless `n` is even and
every state's quota has fractional part `1 / 2`. -/
theorem sum_nearestSeat_lt_add_half_div_two {n : ℕ} {v : Fin n → ℝ} (hn : 0 < n)
    (hv : ∀ i, 0 < v i) (H : ℕ)
    (hnot : ¬ (Even n ∧ ∀ i, Int.fract (quota v H i) = 1 / 2)) :
    ∑ i, (nearestSeat (quota v H i) : ℝ) < (H : ℝ) + (n : ℝ) / 2 := by
  have hle := (sum_nearestSeat_bounds hn hv H).2
  refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
  have heven : Even n := by
    have hR : ((2 * ∑ i, nearestSeat (quota v H i) : ℕ) : ℝ) = ((2 * H + n : ℕ) : ℝ) := by
      push_cast
      linarith
    have hN : 2 * ∑ i, nearestSeat (quota v H i) = 2 * H + n := by exact_mod_cast hR
    exact ⟨∑ i, nearestSeat (quota v H i) - H, by omega⟩
  have hhalf : ∑ _i : Fin n, (1 / 2 : ℝ) = (n : ℝ) / 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hpt : ∀ i : Fin n, (nearestSeat (quota v H i) : ℝ) = quota v H i + 1 / 2 := by
    intro i
    by_contra hne
    have hlt_i : (nearestSeat (quota v H i) : ℝ) < quota v H i + 1 / 2 :=
      lt_of_le_of_ne (by linarith [nearestSeat_sub_half_le (quota_nonneg hv H i)]) hne
    have hsum_lt : ∑ j : Fin n, (nearestSeat (quota v H j) : ℝ) <
        ∑ j : Fin n, (quota v H j + 1 / 2) := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, hlt_i⟩
      linarith [nearestSeat_sub_half_le (quota_nonneg hv H j)]
    rw [Finset.sum_add_distrib, sum_quota hn hv H, hhalf] at hsum_lt
    linarith
  exact ⟨heven, fun i ↦ fract_eq_half_of_nearestSeat_eq_add_half (hpt i)⟩

/-- Outside the all-half even-`n` boundary case, the sum of nearest-integer rounded quotas differs
from `H` by at most `(n - 1) / 2`. -/
theorem abs_sum_nearestSeat_sub_le {n : ℕ} {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i)
    (H : ℕ) (hnot : ¬ (Even n ∧ ∀ i, Int.fract (quota v H i) = 1 / 2)) :
    |(∑ i, (nearestSeat (quota v H i) : ℤ)) - (H : ℤ)| ≤ (((n - 1) / 2 : ℕ) : ℤ) := by
  have hloR : (H : ℝ) - (n : ℝ) / 2 < ∑ i, (nearestSeat (quota v H i) : ℝ) :=
    (sum_nearestSeat_bounds hn hv H).1
  have hhiR : ∑ i, (nearestSeat (quota v H i) : ℝ) < (H : ℝ) + (n : ℝ) / 2 :=
    sum_nearestSeat_lt_add_half_div_two hn hv H hnot
  have hloZ : -(n : ℤ) < 2 * ((∑ i, (nearestSeat (quota v H i) : ℤ)) - (H : ℤ)) := by
    have hR : (-(n : ℤ) : ℝ) <
        ((2 * ((∑ i, (nearestSeat (quota v H i) : ℤ)) - (H : ℤ)) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  have hhiZ : 2 * ((∑ i, (nearestSeat (quota v H i) : ℤ)) - (H : ℤ)) < (n : ℤ) := by
    have hR : ((2 * ((∑ i, (nearestSeat (quota v H i) : ℤ)) - (H : ℤ)) : ℤ) : ℝ) < (n : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = k := by
  have hbij : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) =
      Finset.univ.image (Fin.castLE hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.val_castLE]
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, hj⟩
      rw [← hj]
      exact j.isLt
  rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

private theorem card_filter_lt_card_lt {α : Type*} [LinearOrder α] (s : Finset α) (m : ℕ) :
    (s.filter (fun i ↦ (s.filter (fun j ↦ i < j)).card < m)).card = min s.card m := by
  induction hs : s.card using Nat.strong_induction_on generalizing s m with
  | ind k ih =>
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp at hs
        simp [← hs]
      · obtain ⟨a, ha, ha_max⟩ := s.exists_max_image id hne
        have ha_zero : (s.filter (fun j ↦ a < j)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hlt
          exact (not_lt_of_ge (ha_max j hj)) hlt
        cases m with
        | zero =>
            simp
        | succ m =>
            let s' := s.erase a
            have hs'_card : s'.card = k - 1 := by
              rw [Finset.card_erase_of_mem ha, hs]
            have hlt_k : s'.card < k := by
              rw [hs'_card]
              have hpos : 0 < k := by rw [← hs]; exact Finset.card_pos.mpr hne
              omega
            have hstep : ∀ i ∈ s',
                (s.filter (fun j ↦ i < j)).card = (s'.filter (fun j ↦ i < j)).card + 1 := by
              intro i hi
              have hne_ia : i ≠ a := (Finset.mem_erase.mp hi).1
              have hi_s : i ∈ s := (Finset.mem_erase.mp hi).2
              have hia : i < a := lt_of_le_of_ne (ha_max i hi_s) hne_ia
              have hset : s.filter (fun j ↦ i < j) = insert a (s'.filter (fun j ↦ i < j)) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, s']
                constructor
                · intro ⟨hj, hij⟩
                  rcases eq_or_ne j a with rfl | hja
                  · exact Or.inl rfl
                  · exact Or.inr ⟨⟨hja, hj⟩, hij⟩
                · rintro (rfl | ⟨⟨_, hj⟩, hij⟩)
                  · exact ⟨ha, hia⟩
                  · exact ⟨hj, hij⟩
              have ha_not : a ∉ s'.filter (fun j ↦ i < j) := by
                simp [s']
              rw [hset, Finset.card_insert_of_notMem ha_not]
            have hsplit : s.filter (fun i ↦ (s.filter (fun j ↦ i < j)).card < m + 1) =
                insert a (s'.filter (fun i ↦ (s'.filter (fun j ↦ i < j)).card < m)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, s']
              constructor
              · intro ⟨hi, hc⟩
                rcases eq_or_ne i a with rfl | hia
                · exact Or.inl rfl
                · right
                  have hi' : i ∈ s' := Finset.mem_erase.mpr ⟨hia, hi⟩
                  refine ⟨⟨hia, hi⟩, ?_⟩
                  have hs1 := hstep i hi'
                  dsimp only [s'] at hs1
                  omega
              · rintro (rfl | ⟨⟨hia, hi⟩, hc⟩)
                · exact ⟨ha, by rw [ha_zero]; omega⟩
                · refine ⟨hi, ?_⟩
                  have hi' : i ∈ s' := Finset.mem_erase.mpr ⟨hia, hi⟩
                  have hs1 := hstep i hi'
                  dsimp only [s'] at hs1
                  omega
            have ha_not_s' : a ∉ s'.filter (fun i ↦ (s'.filter (fun j ↦ i < j)).card < m) := by
              simp [s']
            rw [hsplit, Finset.card_insert_of_notMem ha_not_s', ih s'.card hlt_k s' m rfl,
              hs'_card, ← hs]
            have hpos : 1 ≤ s.card := Finset.card_pos.mpr hne
            omega

/-- For `0 < n` and positive populations, `nisAlloc v H` sums to `H`. -/
theorem sum_nisAlloc {n : ℕ} {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (H : ℕ) :
    ∑ i, nisAlloc v H i = H := by
  let r : Fin n → ℕ := fun j ↦ nearestSeat (quota v H j)
  let S : ℕ := ∑ j, r j
  by_cases hS : S ≤ H
  · have hbound : H - S ≤ n := by
      have hlo := (sum_nearestSeat_bounds hn hv H).1
      have hR : ((H - S : ℕ) : ℝ) < (n : ℝ) := by
        rw [Nat.cast_sub hS]
        have hS_cast : (S : ℝ) = ∑ i, (r i : ℝ) := cast_sum_eq r
        linarith
      exact (by exact_mod_cast hR : H - S < n).le
    have hsplit : ∀ i : Fin n,
        nisAlloc v H i = r i + if (i : ℕ) < H - S then 1 else 0 := by
      intro i
      rw [nisAlloc_def]
      dsimp only [r, S]
      rw [ite_eq_left hS]
      split_ifs <;> rfl
    calc
      ∑ i, nisAlloc v H i
          = ∑ i, (r i + if (i : ℕ) < H - S then 1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hsplit i
      _ = S + ∑ i : Fin n, (if (i : ℕ) < H - S then 1 else 0) := by
          rw [Finset.sum_add_distrib]
      _ = S + (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < H - S)).card := by
          rw [Finset.sum_boole, Nat.cast_id]
      _ = S + (H - S) := by rw [card_filter_lt_eq hbound]
      _ = H := by omega
  · have hlt : H < S := Nat.lt_of_not_ge hS
    let P : Finset (Fin n) := Finset.univ.filter (fun j ↦ 0 < r j)
    have hS_eq_P : S = ∑ j ∈ P, r j := by
      dsimp only [S]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ 0 < r j) r]
      have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ 0 < r j), r j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : ¬ 0 < r j := (Finset.mem_filter.mp hj).2
        omega
      rw [hz, add_zero]
    have hcard_bound : S - H ≤ P.card := by
      have hsum_P : (S : ℝ) ≤ (H : ℝ) + (P.card : ℝ) / 2 := by
        have h1 : (S : ℝ) = ∑ j ∈ P, (r j : ℝ) := by
          rw [hS_eq_P]
          push_cast
          rfl
        have h2 : ∑ j ∈ P, (r j : ℝ) ≤ ∑ j ∈ P, (quota v H j + 1 / 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          linarith [nearestSeat_sub_half_le (quota_nonneg hv H j)]
        have h3 : ∑ j ∈ P, (quota v H j + 1 / 2) =
            (∑ j ∈ P, quota v H j) + (P.card : ℝ) / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
        have h4 : ∑ j ∈ P, quota v H j ≤ (H : ℝ) := by
          calc
            ∑ j ∈ P, quota v H j ≤ ∑ j : Fin n, quota v H j :=
                Finset.sum_le_univ_sum_of_nonneg fun j ↦ quota_nonneg hv H j
            _ = (H : ℝ) := sum_quota hn hv H
        linarith
      have hN : 2 * S ≤ 2 * H + P.card := by
        have hR : ((2 * S : ℕ) : ℝ) ≤ ((2 * H + P.card : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast hR
      omega
    let D : Finset (Fin n) :=
      P.filter (fun i ↦ (P.filter (fun j ↦ i < j)).card < S - H)
    have hD_card : D.card = S - H := by
      dsimp only [D]
      rw [card_filter_lt_card_lt P (S - H), min_eq_right hcard_bound]
    have hstep : ∀ i : Fin n,
        nisAlloc v H i + (if i ∈ D then 1 else 0) = r i := by
      intro i
      rw [nisAlloc_def]
      dsimp only [r, S]
      rw [ite_eq_right hS]
      have hmem : i ∈ D ↔
          0 < r i ∧ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ 0 < r j)).card < S - H := by
        simp only [D, P, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfeq : Finset.univ.filter (fun j : Fin n ↦ i < j ∧ 0 < r j) =
            (Finset.univ.filter (fun j : Fin n ↦ 0 < r j)).filter (fun j ↦ i < j) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_comm
        rw [hfeq]
      dsimp only [r, S] at hmem
      by_cases hi : i ∈ D
      · have hi' := hmem.mp hi
        rw [ite_eq_left hi', ite_eq_left hi]
        omega
      · have hi' := mt hmem.mpr hi
        rw [ite_eq_right hi', ite_eq_right hi, add_zero]
    have hsum_add : ∑ i, nisAlloc v H i + D.card = S := by
      calc
        ∑ i, nisAlloc v H i + D.card
            = ∑ i, nisAlloc v H i + ∑ i : Fin n, (if i ∈ D then 1 else 0) := by
            congr 1
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            simp
        _ = ∑ i, (nisAlloc v H i + if i ∈ D then 1 else 0) := Finset.sum_add_distrib.symm
        _ = ∑ i, r i := Finset.sum_congr rfl fun i _ ↦ hstep i
    rw [hD_card] at hsum_add
    omega

/-! ### Scaled Rounding Bounds and Monotone-Adjustment Instantiations -/

/-- If every state's nearest-integer rounded quota matches `h i`, then after scaling by
`0 < lam < 1` the nearest-integer rounded quotas match `hScaled` and sum to `HScaled`. -/
theorem sum_nearestSeat_scaled_eq_of_eq {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = H)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ))
    (hh : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ))
    (hr : ∀ i, nearestSeat (quota v H i) = h i) :
    (∀ i, nearestSeat (quota v HScaled i) = hScaled i) ∧
      ∑ i, nearestSeat (quota v HScaled i) = HScaled := by
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hr' : ∀ i, nearestSeat (quota v HScaled i) = hScaled i := by
    intro i
    rw [quota_scaled_eq_mul v H HScaled lam hH i]
    exact nearestSeat_mul_eq_of_nearestSeat_eq (quota_nonneg hv H i) hlam0R hlam1R
      (by exact_mod_cast hh i) (hr i)
  refine ⟨hr', ?_⟩
  rw [Finset.sum_congr rfl fun i _ ↦ hr' i]
  exact sum_cast_rat_eq_mul hsum hH hh

/-- Upward monotone-adjustment bound under scaling: if `h i ≤ nearestSeat (quota v H i)` for all
`i` and `∑ i, nearestSeat (quota v H i) = H + c`, then after scaling by `0 < lam < 1`,
`HScaled ≤ ∑ i, nearestSeat (quota v HScaled i) ≤ HScaled + c`. -/
theorem sum_nearestSeat_scaled_bounds_of_le {n : ℕ} {v : Fin n → ℝ} {H HScaled c : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = H)
    (hr_sum : ∑ i, nearestSeat (quota v H i) = H + c)
    (hle : ∀ i, h i ≤ nearestSeat (quota v H i))
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ))
    (hh : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    HScaled ≤ ∑ i, nearestSeat (quota v HScaled i) ∧
      ∑ i, nearestSeat (quota v HScaled i) ≤ HScaled + c := by
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  let t : Fin n → ℕ := fun i ↦ nearestSeat (quota v H i) - h i
  have hpt : ∀ i, hScaled i ≤ nearestSeat (quota v HScaled i) ∧
      nearestSeat (quota v HScaled i) ≤ hScaled i + t i := by
    intro i
    rw [quota_scaled_eq_mul v H HScaled lam hH i]
    refine nearestSeat_mul_bounds_add (quota_nonneg hv H i) hlam0R hlam1R
      (by exact_mod_cast hh i) ?_
    dsimp only [t]
    have := hle i
    omega
  have hsumScaled : ∑ i, hScaled i = HScaled := sum_cast_rat_eq_mul hsum hH hh
  have hsum_t : ∑ i, t i = c := by
    have hadd : ∑ i, (h i + t i) = ∑ i, nearestSeat (quota v H i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [t]
      have := hle i
      omega
    rw [Finset.sum_add_distrib, hsum, hr_sum] at hadd
    omega
  have hlo : HScaled ≤ ∑ i, nearestSeat (quota v HScaled i) := by
    calc
      HScaled = ∑ i, hScaled i := hsumScaled.symm
      _ ≤ ∑ i, nearestSeat (quota v HScaled i) := Finset.sum_le_sum fun i _ ↦ (hpt i).1
  have hhi : ∑ i, nearestSeat (quota v HScaled i) ≤ HScaled + c := by
    calc
      ∑ i, nearestSeat (quota v HScaled i)
          ≤ ∑ i, (hScaled i + t i) := Finset.sum_le_sum fun i _ ↦ (hpt i).2
      _ = ∑ i, hScaled i + ∑ i, t i := Finset.sum_add_distrib
      _ = HScaled + c := by rw [hsumScaled, hsum_t]
  exact ⟨hlo, hhi⟩

/-- Downward monotone-adjustment bound under scaling: if `nearestSeat (quota v H i) ≤ h i` for
all `i` and `∑ i, nearestSeat (quota v H i) + c = H`, then after scaling by `0 < lam < 1`,
`HScaled - c ≤ ∑ i, nearestSeat (quota v HScaled i) ≤ HScaled` (as integers). -/
theorem sum_nearestSeat_scaled_bounds_of_ge {n : ℕ} {v : Fin n → ℝ} {H HScaled c : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = H)
    (hr_sum : ∑ i, nearestSeat (quota v H i) + c = H)
    (hle : ∀ i, nearestSeat (quota v H i) ≤ h i)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ))
    (hh : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    (HScaled : ℤ) - (c : ℤ) ≤ ∑ i, (nearestSeat (quota v HScaled i) : ℤ) ∧
      ∑ i, nearestSeat (quota v HScaled i) ≤ HScaled := by
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  let t : Fin n → ℕ := fun i ↦ h i - nearestSeat (quota v H i)
  have hpt : ∀ i, hScaled i - t i ≤ nearestSeat (quota v HScaled i) ∧
      nearestSeat (quota v HScaled i) ≤ hScaled i := by
    intro i
    rw [quota_scaled_eq_mul v H HScaled lam hH i]
    refine nearestSeat_mul_bounds_sub (quota_nonneg hv H i) hlam0R hlam1R
      (by exact_mod_cast hh i) ?_
    dsimp only [t]
    have := hle i
    omega
  have hsumScaled : ∑ i, hScaled i = HScaled := sum_cast_rat_eq_mul hsum hH hh
  have hsum_t : ∑ i, t i = c := by
    have hadd : ∑ i, (nearestSeat (quota v H i) + t i) = ∑ i, h i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [t]
      have := hle i
      omega
    rw [Finset.sum_add_distrib, hsum] at hadd
    omega
  have hloZ : (HScaled : ℤ) - (c : ℤ) ≤ ∑ i, (nearestSeat (quota v HScaled i) : ℤ) := by
    have hptZ : ∀ i, (hScaled i : ℤ) - (t i : ℤ) ≤ (nearestSeat (quota v HScaled i) : ℤ) := by
      intro i
      have h1 : ((hScaled i - t i : ℕ) : ℤ) ≤ (nearestSeat (quota v HScaled i) : ℤ) := by
        exact_mod_cast (hpt i).1
      omega
    calc
      (HScaled : ℤ) - (c : ℤ)
          = (∑ i, (hScaled i : ℤ)) - (∑ i, (t i : ℤ)) := by
          rw [← Nat.cast_sum, hsumScaled, ← Nat.cast_sum, hsum_t]
      _ = ∑ i, ((hScaled i : ℤ) - (t i : ℤ)) := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i, (nearestSeat (quota v HScaled i) : ℤ) := Finset.sum_le_sum fun i _ ↦ hptZ i
  have hhi : ∑ i, nearestSeat (quota v HScaled i) ≤ HScaled := by
    calc
      ∑ i, nearestSeat (quota v HScaled i)
          ≤ ∑ i, hScaled i := Finset.sum_le_sum fun i _ ↦ (hpt i).2
      _ = HScaled := hsumScaled
  exact ⟨hloZ, hhi⟩

/-- Under `|nearestSeat (quota v H i) - h i| ≤ k` for all `i`, scaling by `0 < lam < 1` with
`lam ≤ 1 / (2 * k + 1)` preserves `nearestSeat` exactly and yields
`∑ i, nearestSeat (quota v HScaled i) = HScaled`. -/
theorem sum_nearestSeat_scaled_eq_of_le_inv {n : ℕ} {v : Fin n → ℝ} {H HScaled k : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = H)
    (hbound : ∀ i, Int.natAbs ((nearestSeat (quota v H i) : ℤ) - (h i : ℤ)) ≤ k)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hle_inv : (lam : ℝ) ≤ 1 / (2 * (k : ℝ) + 1))
    (hH : (HScaled : ℚ) = lam * (H : ℚ))
    (hh : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    (∀ i, nearestSeat (quota v HScaled i) = hScaled i) ∧
      ∑ i, nearestSeat (quota v HScaled i) = HScaled := by
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hr' : ∀ i, nearestSeat (quota v HScaled i) = hScaled i := by
    intro i
    rw [quota_scaled_eq_mul v H HScaled lam hH i]
    have hbi := hbound i
    by_cases hle : h i ≤ nearestSeat (quota v H i)
    · let t : ℕ := nearestSeat (quota v H i) - h i
      have ht_le : t ≤ k := by dsimp only [t]; omega
      have ht_inv : (lam : ℝ) ≤ 1 / (2 * (t : ℝ) + 1) := by
        have htR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht_le
        have hden : (0 : ℝ) < 2 * (t : ℝ) + 1 := by positivity
        have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 / (2 * (t : ℝ) + 1) :=
          one_div_le_one_div_of_le hden (by linarith)
        exact hle_inv.trans h1
      exact nearestSeat_mul_eq_of_le_inv_add (quota_nonneg hv H i) hlam0R hlam1R
        (by exact_mod_cast hh i) (by dsimp only [t]; omega) ht_inv
    · let t : ℕ := h i - nearestSeat (quota v H i)
      have ht_le : t ≤ k := by dsimp only [t]; omega
      have ht_inv : (lam : ℝ) ≤ 1 / (2 * (t : ℝ) + 1) := by
        have htR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht_le
        have hden : (0 : ℝ) < 2 * (t : ℝ) + 1 := by positivity
        have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 / (2 * (t : ℝ) + 1) :=
          one_div_le_one_div_of_le hden (by linarith)
        exact hle_inv.trans h1
      exact nearestSeat_mul_eq_of_le_inv_sub (quota_nonneg hv H i) hlam0R hlam1R
        (by exact_mod_cast hh i) (by dsimp only [t]; omega) ht_inv
  refine ⟨hr', ?_⟩
  rw [Finset.sum_congr rfl fun i _ ↦ hr' i]
  exact sum_cast_rat_eq_mul hsum hH hh

/-- When nearest-integer quotas over-allocate (`H < ∑ j, nearestSeat (quota v H j)`), NIE
assigns at most `nearestSeat (quota v H i)` seats to every state. -/
theorem nieAlloc_le_nearestSeat_of_lt {n : ℕ} {v : Fin n → ℝ} {H : ℕ}
    (hlt : H < ∑ j, nearestSeat (quota v H j)) (i : Fin n) :
    nieAlloc v H i ≤ nearestSeat (quota v H i) := by
  rw [nieAlloc_def]
  rw [ite_eq_right (Nat.not_le_of_gt hlt)]
  exact min_le_left _ _

/-- When nearest-integer quotas do not over-allocate (`∑ j, nearestSeat (quota v H j) ≤ H`), NIE
assigns at least `nearestSeat (quota v H i)` seats to every state. -/
theorem nearestSeat_le_nieAlloc_of_le {n : ℕ} {v : Fin n → ℝ} {H : ℕ}
    (hle : ∑ j, nearestSeat (quota v H j) ≤ H) (i : Fin n) :
    nearestSeat (quota v H i) ≤ nieAlloc v H i := by
  rw [nieAlloc_def]
  dsimp only
  rw [ite_eq_left hle]
  split_ifs <;> omega

/-- When nearest-integer quotas over-allocate (`H < ∑ j, nearestSeat (quota v H j)`), NIS
assigns at most `nearestSeat (quota v H i)` seats to every state. -/
theorem nisAlloc_le_nearestSeat_of_lt {n : ℕ} {v : Fin n → ℝ} {H : ℕ}
    (hlt : H < ∑ j, nearestSeat (quota v H j)) (i : Fin n) :
    nisAlloc v H i ≤ nearestSeat (quota v H i) := by
  rw [nisAlloc_def]
  dsimp only
  rw [ite_eq_right (Nat.not_le_of_gt hlt)]
  split_ifs <;> omega

/-- When nearest-integer quotas do not over-allocate (`∑ j, nearestSeat (quota v H j) ≤ H`), NIS
assigns at least `nearestSeat (quota v H i)` seats to every state. -/
theorem nearestSeat_le_nisAlloc_of_le {n : ℕ} {v : Fin n → ℝ} {H : ℕ}
    (hle : ∑ j, nearestSeat (quota v H j) ≤ H) (i : Fin n) :
    nearestSeat (quota v H i) ≤ nisAlloc v H i := by
  rw [nisAlloc_def]
  dsimp only
  rw [ite_eq_left hle]
  split_ifs <;> omega

/-- Every NIS allocation scales proportionally for rational `0 < lam ≤ 1 / 3`. -/
theorem nisMethod_scaled_of_le_third {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hh_mem : h ∈ nisMethod v H)
    (hlam0 : 0 < lam) (hle : lam ≤ 1 / 3)
    (hH : (HScaled : ℚ) = lam * (H : ℚ))
    (hh : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    hScaled ∈ nisMethod v HScaled := by
  have hh_eq : h = nisAlloc v H := (mem_nisMethod_iff v H h).mp hh_mem
  have hsum : ∑ i, h i = H := by rw [hh_eq]; exact sum_nisAlloc hn hv H
  have hbound : ∀ i, Int.natAbs ((nearestSeat (quota v H i) : ℤ) - (h i : ℤ)) ≤ 1 := by
    intro i
    rw [hh_eq, nisAlloc_def]
    dsimp only
    split_ifs <;> omega
  have hlam1 : lam < 1 := lt_of_le_of_lt hle (by norm_num)
  have hle_inv : (lam : ℝ) ≤ 1 / (2 * ((1 : ℕ) : ℝ) + 1) := by
    have hR : (lam : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast hle
    norm_num at hR
    linarith
  obtain ⟨hr', hsum'⟩ :=
    sum_nearestSeat_scaled_eq_of_le_inv hv hsum hbound hlam0 hlam1 hle_inv hH hh
  rw [mem_nisMethod_iff]
  ext i
  rw [nisAlloc_def]
  dsimp only
  rw [ite_eq_left hsum'.le]
  have hnot_lt : ¬ (i : ℕ) < HScaled - ∑ j, nearestSeat (quota v HScaled j) := by
    rw [hsum']
    omega
  rw [ite_eq_right hnot_lt, hr' i]

/-- Outside the all-half even-`n` boundary case, every NIE allocation scales proportionally for
rational `0 < lam < 1` satisfying `lam ≤ 1 / (2 * ((n - 1) / 2) + 1)`. -/
theorem nieMethod_scaled_of_le_inv {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i)
    (hnot : ¬ (Even n ∧ ∀ i, Int.fract (quota v H i) = 1 / 2))
    (hh_mem : h ∈ nieMethod v H)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hle : (lam : ℝ) ≤ 1 / (2 * (((n - 1) / 2 : ℕ) : ℝ) + 1))
    (hH : (HScaled : ℚ) = lam * (H : ℚ))
    (hh : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    hScaled ∈ nieMethod v HScaled := by
  have hh_eq : h = nieAlloc v H := (mem_nieMethod_iff v H h).mp hh_mem
  have hsum : ∑ i, h i = H := by rw [hh_eq]; exact sum_nieAlloc v hn H
  have habs := abs_sum_nearestSeat_sub_le hn hv H hnot
  let r := fun j ↦ nearestSeat (quota v H j)
  let S := ∑ j, r j
  have hbound : ∀ i, Int.natAbs ((r i : ℤ) - (h i : ℤ)) ≤ (n - 1) / 2 := by
    intro i
    by_cases hS : S ≤ H
    · have hdiff : H - S ≤ (n - 1) / 2 := by
        have hleZ : (H : ℤ) - (S : ℤ) ≤ (((n - 1) / 2 : ℕ) : ℤ) := by
          have := (abs_le.mp habs).1
          rw [Nat.cast_sum]
          dsimp only [S, r] at this ⊢
          omega
        omega
      have hi_eq : h i = if (i : ℕ) = 0 then r i + (H - S) else r i := by
        rw [hh_eq, nieAlloc_def]
        exact ite_eq_left hS
      rw [hi_eq]
      split_ifs <;> omega
    · have hlt : H < S := Nat.lt_of_not_ge hS
      have hdiff : S - H ≤ (n - 1) / 2 := by
        have hleZ : (S : ℤ) - (H : ℤ) ≤ (((n - 1) / 2 : ℕ) : ℤ) := by
          have := (abs_le.mp habs).2
          rw [Nat.cast_sum]
          dsimp only [S, r] at this ⊢
          omega
        omega
      have hle_i : h i ≤ r i := by rw [hh_eq]; exact nieAlloc_le_nearestSeat_of_lt hlt i
      have hi_le_sum : r i - h i ≤ ∑ j, (r j - h j) :=
        Finset.single_le_sum (f := fun j ↦ r j - h j) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hsum_diff : ∑ j, (r j - h j) = S - H := by
        have hadd : ∑ j, (h j + (r j - h j)) = S := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : h j ≤ r j := by rw [hh_eq]; exact nieAlloc_le_nearestSeat_of_lt hlt j
          omega
        rw [Finset.sum_add_distrib, hsum] at hadd
        omega
      omega
  obtain ⟨hr', hsum'⟩ :=
    sum_nearestSeat_scaled_eq_of_le_inv hv hsum hbound hlam0 hlam1 hle hH hh
  rw [mem_nieMethod_iff]
  ext i
  rw [nieAlloc_def]
  dsimp only
  rw [ite_eq_left hsum'.le]
  split_ifs with h0
  · rw [hsum', Nat.sub_self, add_zero, hr' i]
  · exact (hr' i).symm

/-- Counterexample showing that the monotone-adjustment assumption `h i ≤ nearestSeat (quota v H i)`
cannot be omitted from the scaled nearest-integer sum bounds: for `v = (247, 51, 51, 51)`, `H = 4`,
`h = (2, 2, 0, 0)`, and `lam = 1 / 2`, we have `∑ i, nearestSeat (quota v 4 i) = 5 = 4 + 1` and
`∑ i, h i = 4`, yet `∑ i, nearestSeat (quota v 2 i) = 1 < 2`. -/
theorem lemma3ii_non_monotone_counterexample :
    ∃ (v : Fin 4 → ℝ) (H c HScaled : ℕ) (h hScaled : Fin 4 → ℕ) (lam : ℚ),
      (∀ i, 0 < v i) ∧ Antitone v ∧ 0 < H ∧
      ∑ i, h i = H ∧ ∑ i, nearestSeat (quota v H i) = H + c ∧ 0 < c ∧
      0 < lam ∧ lam < 1 ∧ (HScaled : ℚ) = lam * (H : ℚ) ∧
      (∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) ∧
      ∑ i, nearestSeat (quota v HScaled i) < HScaled := by
  let v : Fin 4 → ℝ := ![247, 51, 51, 51]
  let h : Fin 4 → ℕ := ![2, 2, 0, 0]
  let hScaled : Fin 4 → ℕ := ![1, 1, 0, 0]
  refine ⟨v, 4, 1, 2, h, hScaled, 1 / 2, ?_, ?_, by decide, ?_, ?_, by decide,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [v]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [v]
  · rw [Fin.sum_univ_four]; norm_num [h]
  · have htot : totalPop v = 400 := by rw [totalPop_def, Fin.sum_univ_four]; norm_num [v]
    have hr : ∀ i : Fin 4,
        nearestSeat (quota v 4 i) = (![2, 1, 1, 1] : Fin 4 → ℕ) i := by
      intro i
      fin_cases i <;>
        (rw [quota_def, popProp_def, htot, nearestSeat_def, Nat.floor_eq_iff (by norm_num [v])];
         constructor <;> norm_num [v])
    rw [Fin.sum_univ_four, hr 0, hr 1, hr 2, hr 3]
    norm_num
  · intro i; fin_cases i <;> norm_num [h, hScaled]
  · have htot : totalPop v = 400 := by rw [totalPop_def, Fin.sum_univ_four]; norm_num [v]
    have hr' : ∀ i : Fin 4,
        nearestSeat (quota v 2 i) = (![1, 0, 0, 0] : Fin 4 → ℕ) i := by
      intro i
      fin_cases i <;>
        (rw [quota_def, popProp_def, htot, nearestSeat_def, Nat.floor_eq_iff (by norm_num [v])];
         constructor <;> norm_num [v])
    rw [Fin.sum_univ_four, hr' 0, hr' 1, hr' 2, hr' 3]
    norm_num

/-! ### Proportionality of the Nearest-Integer Extremes Method -/

private theorem nieMethod_isPropConsistent_of_lt {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = H)
    (hS : H < ∑ j, nearestSeat (quota v H j))
    (hh_eq : h = nieAlloc v H)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ))
    (hh : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    hScaled = nieAlloc v HScaled := by
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  let r := fun j ↦ nearestSeat (quota v H j)
  let r' := fun j ↦ nearestSeat (quota v HScaled j)
  let S := ∑ j, r j
  let S' := ∑ j, r' j
  have hsumScaled : ∑ i, hScaled i = HScaled := sum_cast_rat_eq_mul hsum hH hh
  have hh_min : ∀ i, h i = min (r i) (H - ∑ j ∈ Finset.univ.filter (· < i), r j) := by
    intro i
    rw [hh_eq, nieAlloc_def]
    exact ite_eq_right (Nat.not_le_of_gt hS)
  have hh_le_r : ∀ i, h i ≤ r i := fun i ↦ by rw [hh_min i]; exact min_le_left _ _
  have hhScaled_le_r' : ∀ i, hScaled i ≤ r' i := by
    intro i
    rw [show r' i = nearestSeat ((lam : ℝ) * quota v H i) by
      dsimp only [r']; rw [quota_scaled_eq_mul v H HScaled lam hH i]]
    refine (nearestSeat_mul_bounds_add (quota_nonneg hv H i) hlam0R hlam1R
      (by exact_mod_cast hh i) (t := r i - h i) ?_).1
    have := hh_le_r i
    dsimp only [r] at this ⊢
    omega
  have hHScaled_le_S' : HScaled ≤ S' := by
    calc
      HScaled = ∑ i, hScaled i := hsumScaled.symm
      _ ≤ ∑ i, r' i := Finset.sum_le_sum fun i _ ↦ hhScaled_le_r' i
  by_cases hS'_eq : S' = HScaled
  · have h_eq_r' : ∀ i, hScaled i = r' i := by
      intro i
      by_contra hne
      have hlt_i : hScaled i < r' i := lt_of_le_of_ne (hhScaled_le_r' i) hne
      have hlt_sum : ∑ j, hScaled j < ∑ j, r' j :=
        Finset.sum_lt_sum (fun j _ ↦ hhScaled_le_r' j) ⟨i, Finset.mem_univ i, hlt_i⟩
      omega
    ext i
    rw [nieAlloc_def]
    dsimp only
    rw [ite_eq_left hS'_eq.le]
    split_ifs with h0
    · change hScaled i = r' i + (HScaled - S')
      rw [hS'_eq, Nat.sub_self, add_zero, h_eq_r' i]
    · change hScaled i = r' i
      exact h_eq_r' i
  · have hS'_gt : HScaled < S' := lt_of_le_of_ne hHScaled_le_S' (Ne.symm hS'_eq)
    have hprefix_eq : ∀ k : Fin n,
        ∑ j ∈ Finset.univ.filter (· < k), r j ≤ H →
          (∀ j < k, h j = r j) ∧
            ∑ j ∈ Finset.univ.filter (· < k), r' j =
              ∑ j ∈ Finset.univ.filter (· < k), hScaled j := by
      intro k hk
      have hj_eq : ∀ j < k, h j = r j := by
        intro j hjk
        have hsub : Finset.univ.filter (· < j) ⊆ Finset.univ.filter (· < k) := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ x, lt_trans hx.2 hjk⟩
        have hsum_j : ∑ x ∈ Finset.univ.filter (· < j), r x + r j ≤
            ∑ x ∈ Finset.univ.filter (· < k), r x := by
          have hdisj : j ∉ Finset.univ.filter (· < j) := by simp
          have hsub_ins : insert j (Finset.univ.filter (· < j)) ⊆
              Finset.univ.filter (· < k) := by
            intro x hx
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
            · exact hsub hx
          calc
            ∑ x ∈ Finset.univ.filter (· < j), r x + r j
                = ∑ x ∈ insert j (Finset.univ.filter (· < j)), r x := by
                rw [Finset.sum_insert hdisj, add_comm]
            _ ≤ ∑ x ∈ Finset.univ.filter (· < k), r x :=
                Finset.sum_le_sum_of_subset hsub_ins
        rw [hh_min j]
        have : r j ≤ H - ∑ x ∈ Finset.univ.filter (· < j), r x := by omega
        exact min_eq_left this
      refine ⟨hj_eq, ?_⟩
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := (Finset.mem_filter.mp hj).2
      dsimp only [r']
      rw [quota_scaled_eq_mul v H HScaled lam hH j]
      exact nearestSeat_mul_eq_of_nearestSeat_eq (quota_nonneg hv H j) hlam0R hlam1R
        (by exact_mod_cast hh j) (hj_eq j hjk).symm
    ext i
    rw [nieAlloc_def]
    dsimp only
    rw [ite_eq_right (Nat.not_le_of_gt hS'_gt)]
    change hScaled i = min (r' i) (HScaled - ∑ j ∈ Finset.univ.filter (· < i), r' j)
    let P := ∑ j ∈ Finset.univ.filter (· < i), r j
    let P' := ∑ j ∈ Finset.univ.filter (· < i), r' j
    let Ph := ∑ j ∈ Finset.univ.filter (· < i), hScaled j
    by_cases hP_add : P + r i ≤ H
    · have hP : P ≤ H := by omega
      obtain ⟨_, hP'_eq⟩ := hprefix_eq i hP
      have hri_eq : r' i = hScaled i := by
        have hi_eq : r i = h i := by
          rw [hh_min i]
          exact (min_eq_left (by omega : r i ≤ H - P)).symm
        dsimp only [r']
        rw [quota_scaled_eq_mul v H HScaled lam hH i]
        exact nearestSeat_mul_eq_of_nearestSeat_eq (quota_nonneg hv H i) hlam0R hlam1R
          (by exact_mod_cast hh i) hi_eq
      have hPh_add : Ph + hScaled i ≤ HScaled := by
        have hPhQ : ((∑ j ∈ Finset.univ.filter (· < i), h j : ℕ) : ℚ) ≤ (P : ℚ) := by
          have : ∑ j ∈ Finset.univ.filter (· < i), h j ≤ P :=
            Finset.sum_le_sum fun j _ ↦ hh_le_r j
          exact_mod_cast this
        have hQ : ((Ph + hScaled i : ℕ) : ℚ) ≤ (HScaled : ℚ) := by
          have hP_sum : ∑ j ∈ Finset.univ.filter (· < i), h j + h i ≤ H := by
            have hle_j : ∑ j ∈ Finset.univ.filter (· < i), h j ≤ P :=
              Finset.sum_le_sum fun j _ ↦ hh_le_r j
            have hle_i : h i ≤ r i := hh_le_r i
            omega
          calc
            ((Ph + hScaled i : ℕ) : ℚ)
                = ∑ j ∈ Finset.univ.filter (· < i), (hScaled j : ℚ) + (hScaled i : ℚ) := by
                dsimp only [Ph]; push_cast; rfl
            _ = ∑ j ∈ Finset.univ.filter (· < i), lam * (h j : ℚ) + lam * (h i : ℚ) := by
                rw [Finset.sum_congr rfl fun j _ ↦ hh j, hh i]
            _ = lam * (((∑ j ∈ Finset.univ.filter (· < i), h j + h i : ℕ) : ℚ)) := by
                rw [← Finset.mul_sum]; push_cast; ring
            _ ≤ lam * (H : ℚ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hP_sum) hlam0.le
            _ = (HScaled : ℚ) := hH.symm
        exact_mod_cast hQ
      have hP'_eq' : P' = Ph := hP'_eq
      change hScaled i = min (r' i) (HScaled - P')
      rw [hP'_eq', hri_eq]
      omega
    · by_cases hP_lt : P < H
      · obtain ⟨hj_eq, hP'_eq⟩ := hprefix_eq i hP_lt.le
        have hj_tail : ∀ j : Fin n, i < j → h j = 0 := by
          intro j hij
          have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
            intro x hx
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx).2 hij⟩
          have hi_not : i ∉ Finset.univ.filter (· < i) := by simp
          have hle_j : P + r i ≤ ∑ x ∈ Finset.univ.filter (· < j), r x := by
            calc
              P + r i = ∑ x ∈ insert i (Finset.univ.filter (· < i)), r x := by
                  rw [Finset.sum_insert hi_not, add_comm]
              _ ≤ ∑ x ∈ Finset.univ.filter (· < j), r x := Finset.sum_le_sum_of_subset hsub
          rw [hh_min j]
          have : H - ∑ x ∈ Finset.univ.filter (· < j), r x = 0 := by omega
          rw [this, min_zero]
        have hhi_eq : h i = H - P := by
          rw [hh_min i]
          exact min_eq_right (by omega)
        have hsum_split : ∑ j ∈ Finset.univ.filter (· < i), h j + h i = H := by
          have hpart : ∑ j : Fin n, h j =
              (∑ j ∈ Finset.univ.filter (· < i), h j + h i) +
                ∑ j ∈ Finset.univ.filter (i < ·), h j := by
            have h1 : Finset.univ =
                insert i (Finset.univ.filter (· < i)) ∪ Finset.univ.filter (i < ·) := by
              ext j
              simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
                true_and]
              constructor
              · intro _
                rcases lt_trichotomy j i with hlt | rfl | hgt
                · exact Or.inl (Or.inr hlt)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr hgt
              · intro _
                trivial
            have hdisj1 : Disjoint (insert i (Finset.univ.filter (· < i)))
                (Finset.univ.filter (i < ·)) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              rw [Finset.mem_insert, Finset.mem_filter] at hx1
              rw [Finset.mem_filter] at hx2
              rcases hx1 with rfl | hx1
              · exact lt_irrefl _ hx2.2
              · exact lt_asymm hx1.2 hx2.2
            have hi_not : i ∉ Finset.univ.filter (· < i) := by simp
            conv_lhs => rw [h1]
            rw [Finset.sum_union hdisj1, Finset.sum_insert hi_not, add_comm (h i)]
          have htail0 : ∑ j ∈ Finset.univ.filter (i < ·), h j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ hj_tail j (Finset.mem_filter.mp hj).2
          rw [hsum, htail0, add_zero] at hpart
          exact hpart.symm
        have hPh_eq : Ph + hScaled i = HScaled := by
          have hQ : ((Ph + hScaled i : ℕ) : ℚ) = (HScaled : ℚ) := by
            calc
              ((Ph + hScaled i : ℕ) : ℚ)
                  = ∑ j ∈ Finset.univ.filter (· < i), (hScaled j : ℚ) + (hScaled i : ℚ) := by
                  dsimp only [Ph]; push_cast; rfl
              _ = ∑ j ∈ Finset.univ.filter (· < i), lam * (h j : ℚ) + lam * (h i : ℚ) := by
                  rw [Finset.sum_congr rfl fun j _ ↦ hh j, hh i]
              _ = lam * ((∑ j ∈ Finset.univ.filter (· < i), h j + h i : ℕ) : ℚ) := by
                  rw [← Finset.mul_sum]; push_cast; ring
              _ = lam * (H : ℚ) := by rw [hsum_split]
              _ = (HScaled : ℚ) := hH.symm
          exact_mod_cast hQ
        have hP'_eq' : P' = Ph := hP'_eq
        change hScaled i = min (r' i) (HScaled - P')
        rw [hP'_eq']
        have := hhScaled_le_r' i
        omega
      · have hP_ge : H ≤ P := Nat.le_of_not_lt hP_lt
        have hj_tail : ∀ j : Fin n, i ≤ j → h j = 0 := by
          intro j hij
          have hsub : Finset.univ.filter (· < i) ⊆ Finset.univ.filter (· < j) := by
            intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨Finset.mem_univ _, lt_of_lt_of_le hx.2 hij⟩
          have hle_j : P ≤ ∑ x ∈ Finset.univ.filter (· < j), r x :=
            Finset.sum_le_sum_of_subset hsub
          rw [hh_min j]
          have : H - ∑ x ∈ Finset.univ.filter (· < j), r x = 0 := by omega
          rw [this, min_zero]
        have hhi0 : h i = 0 := hj_tail i le_rfl
        have hhScaled0 : hScaled i = 0 := by
          have hQ : (hScaled i : ℚ) = 0 := by rw [hh i, hhi0]; simp
          exact_mod_cast hQ
        have hsum_pref : ∑ j ∈ Finset.univ.filter (· < i), h j = H := by
          have hpart : ∑ j : Fin n, h j =
              ∑ j ∈ Finset.univ.filter (· < i), h j + ∑ j ∈ Finset.univ.filter (i ≤ ·), h j := by
            have h1 : Finset.univ =
                Finset.univ.filter (· < i) ∪ Finset.univ.filter (i ≤ ·) := by
              ext j
              simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
              exact ⟨fun _ ↦ lt_or_ge j i, fun _ ↦ trivial⟩
            have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i ≤ ·)) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact not_lt_of_ge (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
            conv_lhs => rw [h1]
            rw [Finset.sum_union hdisj]
          have htail0 : ∑ j ∈ Finset.univ.filter (i ≤ ·), h j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ hj_tail j (Finset.mem_filter.mp hj).2
          rw [hsum, htail0, add_zero] at hpart
          exact hpart.symm
        have hPh_eq : Ph = HScaled := by
          have hQ : (Ph : ℚ) = (HScaled : ℚ) := by
            calc
              (Ph : ℚ) = ∑ j ∈ Finset.univ.filter (· < i), (hScaled j : ℚ) := by
                  dsimp only [Ph]; push_cast; rfl
              _ = ∑ j ∈ Finset.univ.filter (· < i), lam * (h j : ℚ) :=
                  Finset.sum_congr rfl fun j _ ↦ hh j
              _ = lam * (∑ j ∈ Finset.univ.filter (· < i), (h j : ℚ)) :=
                  (Finset.mul_sum _ _ _).symm
              _ = lam * (H : ℚ) := by rw [← Nat.cast_sum, hsum_pref]
              _ = (HScaled : ℚ) := hH.symm
          exact_mod_cast hQ
        have hPh_le_P' : Ph ≤ P' := Finset.sum_le_sum fun j _ ↦ hhScaled_le_r' j
        change hScaled i = min (r' i) (HScaled - P')
        rw [hhScaled0]
        have : HScaled - P' = 0 := by omega
        rw [this, min_zero]

/-- The Nearest-Integer Extremes (NIE) method is proportionally consistent. -/
theorem nieMethod_isPropConsistent : IsPropConsistent nieMethod := by
  rw [isPropConsistent_def]
  intro n v H h hn hv _ _ hh_mem lam HScaled hScaled hlam0 hlam1 hH_eq hh_eq
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hh_val : h = nieAlloc v H := (mem_nieMethod_iff v H h).mp hh_mem
  have hsum : ∑ i, h i = H := by rw [hh_val]; exact sum_nieAlloc v hn H
  have hsumScaled : ∑ i, hScaled i = HScaled := sum_cast_rat_eq_mul hsum hH_eq hh_eq
  rw [mem_nieMethod_iff]
  let r := fun j ↦ nearestSeat (quota v H j)
  let S := ∑ j, r j
  by_cases hS : S ≤ H
  · let r' := fun j ↦ nearestSeat (quota v HScaled j)
    let S' := ∑ j, r' j
    have hr'_le : ∀ i : Fin n, r' i ≤ hScaled i := by
      intro i
      dsimp only [r']
      rw [quota_scaled_eq_mul v H HScaled lam hH_eq i]
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : r i = h i - (H - S) := by
          rw [hh_val, nieAlloc_def]
          dsimp only [r, S]
          rw [ite_eq_left hS, ite_eq_left hi0]
          omega
        exact (nearestSeat_mul_bounds_sub (quota_nonneg hv H i) hlam0R hlam1R
          (by exact_mod_cast hh_eq i) hi_eq).2
      · have hi_eq : r i = h i := by
          rw [hh_val, nieAlloc_def]
          dsimp only [r, S]
          rw [ite_eq_left hS, ite_eq_right hi0]
        exact (nearestSeat_mul_eq_of_nearestSeat_eq (quota_nonneg hv H i) hlam0R hlam1R
          (by exact_mod_cast hh_eq i) hi_eq).le
    have hr'_ne : ∀ i : Fin n, (i : ℕ) ≠ 0 → r' i = hScaled i := by
      intro i hi0
      have hi_eq : r i = h i := by
        rw [hh_val, nieAlloc_def]
        dsimp only [r, S]
        rw [ite_eq_left hS, ite_eq_right hi0]
      dsimp only [r']
      rw [quota_scaled_eq_mul v H HScaled lam hH_eq i]
      exact nearestSeat_mul_eq_of_nearestSeat_eq (quota_nonneg hv H i) hlam0R hlam1R
        (by exact_mod_cast hh_eq i) hi_eq
    have hS'_le : S' ≤ HScaled := by
      calc
        S' = ∑ i, r' i := rfl
        _ ≤ ∑ i, hScaled i := Finset.sum_le_sum fun i _ ↦ hr'_le i
        _ = HScaled := hsumScaled
    ext i
    rw [nieAlloc_def]
    dsimp only
    change hScaled i = if S' ≤ HScaled then
      if (i : ℕ) = 0 then r' i + (HScaled - S') else r' i
    else min (r' i) (HScaled - ∑ j ∈ Finset.univ.filter (· < i), r' j)
    rw [ite_eq_left hS'_le]
    by_cases hi0 : (i : ℕ) = 0
    · rw [ite_eq_left hi0]
      have hdiff : ∑ j, (hScaled j - r' j) = HScaled - S' := by
        have hadd : ∑ j, (r' j + (hScaled j - r' j)) = HScaled := by
          calc
            ∑ j, (r' j + (hScaled j - r' j)) = ∑ j, hScaled j := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have := hr'_le j
                omega
            _ = HScaled := hsumScaled
        rw [Finset.sum_add_distrib] at hadd
        omega
      have hother : ∑ j ∈ Finset.univ.filter (· ≠ i), (hScaled j - r' j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne_ji : j ≠ i := (Finset.mem_filter.mp hj).2
        have hj0 : (j : ℕ) ≠ 0 := fun hjz ↦ hne_ji (Fin.ext (hjz.trans hi0.symm))
        rw [hr'_ne j hj0, Nat.sub_self]
      have hsplit : ∑ j, (hScaled j - r' j) =
          (hScaled i - r' i) + ∑ j ∈ Finset.univ.filter (· ≠ i), (hScaled j - r' j) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ hScaled j - r' j) (Finset.mem_univ i)]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp [Finset.mem_erase, ne_comm]
      rw [hsplit, hother, add_zero] at hdiff
      have := hr'_le i
      omega
    · rw [ite_eq_right hi0, hr'_ne i hi0]
  · exact nieMethod_isPropConsistent_of_lt hv hsum (Nat.lt_of_not_ge hS) hh_val hlam0 hlam1
      hH_eq hh_eq

/-- The Nearest-Integer Extremes (NIE) method is homogeneous. -/
theorem nieMethod_isHomogeneous : IsHomogeneous nieMethod := by
  rw [isHomogeneous_def]
  intro n v H lam _ _ _ _ hlam
  ext h
  simp only [mem_nieMethod_iff]
  have hfn : nieAlloc (fun i ↦ lam * v i) H = nieAlloc v H := by
    ext i
    simp only [nieAlloc_def, quota_smul hlam]
  rw [hfn]

/-- The Nearest-Integer Extremes (NIE) method is weakly proportional. -/
theorem nieMethod_isWeaklyProportional : IsWeaklyProportional nieMethod := by
  rw [isWeaklyProportional_def]
  intro n v H qNat hn hv _ _ hq
  have hr : ∀ i, nearestSeat (quota v H i) = qNat i := fun i ↦ by
    rw [hq i, nearestSeat_natCast]
  have hsum : ∑ i, qNat i = H := by
    have hR : ((∑ i, qNat i : ℕ) : ℝ) = (H : ℝ) := by
      calc
        ((∑ i, qNat i : ℕ) : ℝ) = ∑ i, (qNat i : ℝ) := cast_sum_eq qNat
        _ = ∑ i, quota v H i := Finset.sum_congr rfl fun i _ ↦ (hq i).symm
        _ = (H : ℝ) := sum_quota hn hv H
    exact_mod_cast hR
  have halloc : nieAlloc v H = qNat := by
    ext i
    rw [nieAlloc_def]
    dsimp only
    have hS : ∑ j, nearestSeat (quota v H j) = H := by
      rw [Finset.sum_congr rfl fun j _ ↦ hr j, hsum]
    rw [ite_eq_left hS.le]
    split_ifs
    · rw [hr i, hS, Nat.sub_self, add_zero]
    · exact hr i
  rw [nieMethod_def, halloc]

/-- The Nearest-Integer Extremes (NIE) method is proportional in the Balinski–Young sense. -/
theorem nieMethod_isProportional : IsProportional nieMethod := by
  rw [isProportional_def]
  exact ⟨nieMethod_isHomogeneous, nieMethod_isWeaklyProportional, nieMethod_isPropConsistent⟩

end Papers.arxiv_2311_06969
