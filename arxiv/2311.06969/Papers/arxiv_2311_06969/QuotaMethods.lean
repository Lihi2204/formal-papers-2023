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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proportional Consistency of Quota-Based Apportionment Methods

This module formalizes the proportional consistency and Balinski–Young proportionality results for
quota-based apportionment methods from Jones, McCune, and Wilson, *Proportional Consistency of
Apportionment Methods* (`arXiv:2311.06969v1`), working under standard Lean axioms.

## Main declarations

- `shiftQuotaMethod_nonempty`, `shiftQuotaMethod_isHomogeneous`,
  `shiftQuotaMethod_isWeaklyProportional`, `shiftQuotaMethod_isPropConsistent`,
  `shiftQuotaMethod_isProportional`: nonemptiness and full Balinski–Young proportionality of the
  shift-quota methods for `0 ≤ s < 1`, proved directly without invoking shifted-quota upper-set
  invariance.
- `shiftQuota_ceil_not_invariant`: concrete witness (`s = 1 / 2`, `v = ![3, 3, 1]`, `H = 4`,
  `lam = 1 / 2`) disproving the shifted-quota ceiling and upper-quota set invariance claim in the
  source discussion.
- `larMethod_satisfiesQuota`, `smlMethod_satisfiesQuota`, `larMethod_nonempty`,
  `smlMethod_nonempty`, `larMethod_isHomogeneous`, `larMethod_isWeaklyProportional`,
  `larMethod_isPropConsistent`, `larMethod_isProportional`, `smlMethod_isHomogeneous`,
  `smlMethod_isWeaklyProportional`, `smlMethod_isPropConsistent`, `smlMethod_isProportional`:
  quota satisfaction, nonemptiness, and full proportionality of the Large (LAR) and Small (SML)
  methods.
- `lqeMethod_isHomogeneous`, `lqeMethod_isWeaklyProportional`, `lqeMethod_isPropConsistent`,
  `lqeMethod_isProportional`: homogeneity, weak proportionality, and proportional consistency of
  the Lower Quota Extremes (LQE) method.
- `suqMethod_isHomogeneous`, `suqMethod_isWeaklyProportional`, `suqMethod_isPropConsistent`,
  `suqMethod_isProportional`: homogeneity, weak proportionality, and proportional consistency of
  the Sequential Upper Quota (SUQ) method.

## Source correspondence

- Shift-quota methods proportional consistency, LAR/SML proportionality, LQE proportional
  consistency, and SUQ proportional consistency: Divisor and Quota Methods and Proportional
  Consistency section.

## Formalization notes

- In `arXiv:2311.06969v1` (Divisor and Quota Methods and Proportional Consistency section), the
  discussion preceding the shift-quota proportional consistency proposition asserts that the
  rounding scaling lemmas and upper/lower quota set invariance extend directly from standard quotas
  to shifted quotas `q^s`. For `s = 1 / 2`, `v = (3, 3, 1)`, `H = 4`, `h = (2, 2, 0)`, and
  `lam = 1 / 2`, state `0` receives its shifted ceiling `2 = ⌈27 / 14⌉` at `H = 4` yet receives its
  shifted floor `1 = ⌊15 / 14⌋ ≠ ⌈15 / 14⌉` at `HScaled = 2`, disproved by
  `shiftQuota_ceil_not_invariant`. The theorem itself remains true for all `0 ≤ s < 1` via a
  direct remainder comparison (`shiftQuotaMethod_isPropConsistent`).
-/

@[expose] public section

namespace Papers.arxiv_2311_06969

/-! ### Shared Remainder and Subset Selection Helpers -/

private theorem fract_eq_sub_natFloor {x : ℝ} (hx : 0 ≤ x) :
    Int.fract x = x - (⌊x⌋₊ : ℝ) := by
  have hfl : (⌊x⌋₊ : ℝ) = (⌊x⌋ : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hx, Int.cast_natCast]
  linarith [Int.floor_add_fract x]

private theorem exists_subset_card_top {n : ℕ} (A : Finset (Fin n)) (score : Fin n → ℝ)
    (k : ℕ) (hk : k ≤ A.card) :
    ∃ S ⊆ A, S.card = k ∧ ∀ i ∈ A, i ∉ S → ∀ j ∈ S, score i ≤ score j := by
  induction k with
  | zero =>
      refine ⟨∅, Finset.empty_subset A, Finset.card_empty, fun _ _ _ _ hj ↦ ?_⟩
      simp at hj
  | succ k ih =>
      obtain ⟨S, hSA, hScard, hStop⟩ := ih (Nat.le_of_succ_le hk)
      have hne : (A \ S).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (A \ S) score hne
      rw [Finset.mem_sdiff] at hm_mem
      refine ⟨insert m S, Finset.insert_subset_iff.mpr ⟨hm_mem.1, hSA⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hm_mem.2, hScard]
      · intro i hiA hiS j hj
        rw [Finset.mem_insert] at hj
        have hi_not_S : i ∉ S := fun hin ↦ hiS (Finset.mem_insert_of_mem hin)
        rcases hj with rfl | hjS
        · exact hm_max i (Finset.mem_sdiff.mpr ⟨hiA, hi_not_S⟩)
        · exact hStop i hiA hi_not_S j hjS

private theorem card_filter_fract_pos_ge_rem {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {n : ℕ}
    {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (H : ℕ) :
    H - ∑ i, ⌊shiftQuota s v H i⌋₊ ≤
      (Finset.univ.filter fun i ↦ 0 < Int.fract (shiftQuota s v H i)).card := by
  let q := shiftQuota s v H
  let A := Finset.univ.filter fun i ↦ 0 < Int.fract (q i)
  let r := H - ∑ i, ⌊q i⌋₊
  by_cases hr : r = 0
  · rw [show H - ∑ i, ⌊shiftQuota s v H i⌋₊ = r from rfl, hr]
    exact Nat.zero_le _
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    have hsum_le : ∑ i, ⌊q i⌋₊ ≤ H := (shiftQuotaMethod_rem_bounds hs0 hs1 hn hv H).2
    have hsum_fract : ∑ i, Int.fract (q i) = (r : ℝ) + s := by
      have hq_eq : ∀ i, q i = (⌊q i⌋₊ : ℝ) + Int.fract (q i) := fun i ↦ by
        linarith [fract_eq_sub_natFloor (shiftQuota_nonneg hs0 hv H i)]
      have htot : ∑ i, q i = (H : ℝ) + s := sum_shiftQuota s hn hv H
      have hsplit : ∑ i, q i = ∑ i, (⌊q i⌋₊ : ℝ) + ∑ i, Int.fract (q i) := by
        calc
          ∑ i, q i
              = ∑ i, ((⌊q i⌋₊ : ℝ) + Int.fract (q i)) := Finset.sum_congr rfl fun i _ ↦ hq_eq i
          _ = ∑ i, (⌊q i⌋₊ : ℝ) + ∑ i, Int.fract (q i) := Finset.sum_add_distrib
      have hrR : (r : ℝ) = (H : ℝ) - ∑ i, (⌊q i⌋₊ : ℝ) := by
        dsimp only [r]
        rw [Nat.cast_sub hsum_le]
        push_cast
        rfl
      linarith
    have hsum_A : ∑ i ∈ A, Int.fract (q i) = ∑ i, Int.fract (q i) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiA ↦ ?_
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiA
      exact le_antisymm hiA (Int.fract_nonneg _)
    have hAne : A.Nonempty := by
      by_contra hAe
      rw [Finset.not_nonempty_iff_eq_empty] at hAe
      rw [hAe, Finset.sum_empty] at hsum_A
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
      linarith
    have hlt : ∑ i ∈ A, Int.fract (q i) < ∑ _i ∈ A, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hAne fun i _ ↦ Int.fract_lt_one _
    rw [hsum_A, hsum_fract, Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
    have hltR : (r : ℝ) < (A.card : ℝ) := by linarith
    have hlt_nat : r < A.card := by exact_mod_cast hltR
    exact hlt_nat.le

private theorem sum_eq_of_le_of_sum_eq {n : ℕ} {a b : Fin n → ℕ}
    (hle : ∀ i, a i ≤ b i) (hsum : ∑ i, a i = ∑ i, b i) : a = b := by
  ext i
  by_contra hne
  have hlt : ∑ j, a j < ∑ j, b j :=
    Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
  omega

private theorem sum_eq_of_quota_eq_natCast {n : ℕ} {v : Fin n → ℝ} {H : ℕ} {qNat : Fin n → ℕ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hq : ∀ i, quota v H i = (qNat i : ℝ)) :
    ∑ i, qNat i = H := by
  have hR : ((∑ i, qNat i : ℕ) : ℝ) = (H : ℝ) := by
    calc
      ((∑ i, qNat i : ℕ) : ℝ) = ∑ i, (qNat i : ℝ) := by push_cast; rfl
      _ = ∑ i, quota v H i := Finset.sum_congr rfl fun i _ ↦ (hq i).symm
      _ = (H : ℝ) := sum_quota hn hv H
  exact_mod_cast hR

private theorem sum_scaled_eq_of_sum_eq {n : ℕ} {h hScaled : Fin n → ℕ} {H HScaled : ℕ}
    {lam : ℚ} (hsum : ∑ i, h i = H) (hH : (HScaled : ℚ) = lam * (H : ℚ))
    (hh : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) : ∑ i, hScaled i = HScaled := by
  have hQ : ((∑ i, hScaled i : ℕ) : ℚ) = (HScaled : ℚ) := by
    calc
      ((∑ i, hScaled i : ℕ) : ℚ) = ∑ i, (hScaled i : ℚ) := by push_cast; rfl
      _ = ∑ i, lam * (h i : ℚ) := Finset.sum_congr rfl fun i _ ↦ hh i
      _ = lam * ∑ i, (h i : ℚ) := (Finset.mul_sum _ _ _).symm
      _ = lam * (H : ℚ) := by rw [← Nat.cast_sum, hsum]
      _ = (HScaled : ℚ) := hH.symm
  exact_mod_cast hQ

/-! ### Shift-Quota Methods -/

/-- For `0 ≤ s < 1`, `0 < n`, and positive state populations, `shiftQuotaMethod s v H` is
nonempty. -/
theorem shiftQuotaMethod_nonempty {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {n : ℕ}
    (v : Fin n → ℝ) (hn : 0 < n) (hv : ∀ i, 0 < v i) (H : ℕ) :
    (shiftQuotaMethod s v H).Nonempty := by
  let q := shiftQuota s v H
  let A := Finset.univ.filter fun i ↦ 0 < Int.fract (q i)
  let r := H - ∑ i, ⌊q i⌋₊
  have hr_le : r ≤ A.card := card_filter_fract_pos_ge_rem hs0 hs1 hn hv H
  obtain ⟨S, hSA, hScard, hStop⟩ := exists_subset_card_top A (fun i ↦ Int.fract (q i)) r hr_le
  let h : Fin n → ℕ := fun i ↦ ⌊q i⌋₊ + if i ∈ S then 1 else 0
  refine ⟨h, (mem_shiftQuotaMethod_iff s v H h).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · have hsum_le : ∑ i, ⌊q i⌋₊ ≤ H := (shiftQuotaMethod_rem_bounds hs0 hs1 hn hv H).2
    have hite : ∑ i, (if i ∈ S then 1 else 0) = S.card := by
      simp [Finset.sum_ite_mem]
    calc
      ∑ i, h i = ∑ i, ⌊q i⌋₊ + ∑ i, (if i ∈ S then 1 else 0) := Finset.sum_add_distrib
      _ = ∑ i, ⌊q i⌋₊ + r := by rw [hite, hScard]
      _ = H := by dsimp only [r]; omega
  · intro i
    dsimp only [h, q]
    split_ifs <;> simp
  · intro i hi
    have hiS : i ∈ S := by
      dsimp only [h, q] at hi
      by_contra hnot
      rw [ite_eq_right hnot, add_zero] at hi
      omega
    have hiA : i ∈ A := hSA hiS
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
    exact hiA
  · intro i j hi hj
    have hi_not_S : i ∉ S := by
      dsimp only [h, q] at hi
      intro hin
      rw [ite_eq_left hin] at hi
      omega
    have hjS : j ∈ S := by
      dsimp only [h, q] at hj
      by_contra hnot
      rw [ite_eq_right hnot, add_zero] at hj
      omega
    by_cases hiA : i ∈ A
    · exact hStop i hiA hi_not_S j hjS
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiA
      exact hiA.trans (Int.fract_nonneg _)

/-- Every shift-quota method is homogeneous. -/
theorem shiftQuotaMethod_isHomogeneous (s : ℝ) : IsHomogeneous (shiftQuotaMethod s) := by
  rw [isHomogeneous_def]
  intro n v H lam _ _ _ _ hlam
  ext h
  simp only [mem_shiftQuotaMethod_iff, shiftQuota_smul s hlam H]

/-- Every shift-quota method with `0 ≤ s < 1` is weakly proportional. -/
theorem shiftQuotaMethod_isWeaklyProportional {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IsWeaklyProportional (shiftQuotaMethod s) := by
  rw [isWeaklyProportional_def]
  intro n v H qNat hn hv _ _ hq
  have hsum_qNat : ∑ i, qNat i = H := sum_eq_of_quota_eq_natCast hn hv hq
  have hfloor : ∀ i, ⌊shiftQuota s v H i⌋₊ = qNat i := by
    intro i
    have hq_eq : shiftQuota s v H i = (qNat i : ℝ) + s * popProp v i := by
      have hqi := hq i
      rw [quota_def] at hqi
      rw [shiftQuota_def, add_mul, hqi]
    have hsp0 : 0 ≤ s * popProp v i := mul_nonneg hs0 (popProp_pos hv i).le
    have hsp1 : s * popProp v i < 1 := by
      have hle : s * popProp v i ≤ s := mul_le_of_le_one_right hs0 (popProp_le_one hv i)
      linarith
    rw [hq_eq, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  ext h
  rw [mem_shiftQuotaMethod_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hsum, hchoice, _, _⟩
    have hle : ∀ i, qNat i ≤ h i := by
      intro i
      rcases hchoice i with h0 | h1
      · rw [h0, hfloor i]
      · rw [h1, hfloor i]
        omega
    exact (sum_eq_of_le_of_sum_eq hle (hsum_qNat.trans hsum.symm)).symm
  · rintro rfl
    refine ⟨hsum_qNat, fun i ↦ Or.inl (hfloor i).symm, ?_, ?_⟩
    · intro i hi
      rw [hfloor i] at hi
      omega
    · intro i j _ hj
      rw [hfloor j] at hj
      omega

/-- Every shift-quota method with `0 ≤ s < 1` is proportionally consistent. -/
theorem shiftQuotaMethod_isPropConsistent {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IsPropConsistent (shiftQuotaMethod s) := by
  rw [isPropConsistent_def]
  intro n v H h _ hv _ _ hh lam HScaled hScaled hlam0 hlam1 hHScaled hhScaled
  rw [mem_shiftQuotaMethod_iff] at hh ⊢
  rcases hh with ⟨hsum, hchoice, hfract_pos, htie⟩
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hHR : (HScaled : ℝ) = (lam : ℝ) * (H : ℝ) := by exact_mod_cast hHScaled
  have hhR : ∀ i, (hScaled i : ℝ) = (lam : ℝ) * (h i : ℝ) := fun i ↦ by
    exact_mod_cast hhScaled i
  let q := shiftQuota s v H
  let q' := shiftQuota s v HScaled
  let d : Fin n → ℝ := fun i ↦ (1 - (lam : ℝ)) * s * popProp v i
  have hq'_eq : ∀ i, q' i = (lam : ℝ) * q i + d i := by
    intro i
    dsimp only [q', q, d]
    rw [shiftQuota_def, shiftQuota_def, hHR]
    ring
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by
    dsimp only [d]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam1R.le) hs0) (popProp_pos hv i).le
  have hd_lt : ∀ i, d i < 1 - (lam : ℝ) := fun i ↦ by
    dsimp only [d]
    have hsp : s * popProp v i < 1 := by
      have hle : s * popProp v i ≤ s := mul_le_of_le_one_right hs0 (popProp_le_one hv i)
      linarith
    have h1m : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam1R
    calc
      (1 - (lam : ℝ)) * s * popProp v i
          = (1 - (lam : ℝ)) * (s * popProp v i) := by ring
      _ < (1 - (lam : ℝ)) * 1 := mul_lt_mul_of_pos_left hsp h1m
      _ = 1 - (lam : ℝ) := mul_one _
  have hfloor_of_eq : ∀ i, h i = ⌊q i⌋₊ → ⌊q' i⌋₊ = hScaled i := by
    intro i hi
    have hlo : (h i : ℝ) ≤ q i := by
      rw [hi]
      exact Nat.floor_le (shiftQuota_nonneg hs0 hv H i)
    have hhi : q i < (h i : ℝ) + 1 := by
      rw [hi]
      exact Nat.lt_floor_add_one (q i)
    have hlo' : (hScaled i : ℝ) ≤ q' i := by
      rw [hq'_eq i, hhR i]
      have hmul : (lam : ℝ) * (h i : ℝ) ≤ (lam : ℝ) * q i :=
        mul_le_mul_of_nonneg_left hlo hlam0R.le
      linarith [hd_nonneg i]
    have hhi' : q' i < (hScaled i : ℝ) + 1 := by
      rw [hq'_eq i]
      have hmul : (lam : ℝ) * q i < (lam : ℝ) * ((h i : ℝ) + 1) :=
        mul_lt_mul_of_pos_left hhi hlam0R
      linarith [hd_lt i, hhR i]
    exact (Nat.floor_eq_iff (shiftQuota_nonneg hs0 hv HScaled i)).mpr ⟨hlo', hhi'⟩
  have hbounds_of_succ : ∀ i, h i = ⌊q i⌋₊ + 1 →
      1 ≤ hScaled i ∧ (hScaled i : ℝ) - 1 < q' i ∧ q' i < (hScaled i : ℝ) + 1 := by
    intro i hi
    have hpos_q : (0 : ℚ) < (hScaled i : ℚ) := by
      rw [hhScaled i, hi]
      positivity
    have hpos_nat : 1 ≤ hScaled i := by exact_mod_cast hpos_q
    have hfr_pos : 0 < Int.fract (q i) := hfract_pos i hi
    have hfl_eq : (⌊q i⌋₊ : ℝ) = (h i : ℝ) - 1 := by
      rw [hi, Nat.cast_add, Nat.cast_one]
      ring
    have hlo : (h i : ℝ) - 1 < q i := by
      have hfe := fract_eq_sub_natFloor (shiftQuota_nonneg hs0 hv H i)
      linarith
    have hhi : q i < (h i : ℝ) := by
      have hlt1 : q i < (⌊q i⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (q i)
      linarith
    have hlo' : (hScaled i : ℝ) - 1 < q' i := by
      rw [hq'_eq i]
      have hmul : (lam : ℝ) * ((h i : ℝ) - 1) < (lam : ℝ) * q i :=
        mul_lt_mul_of_pos_left hlo hlam0R
      linarith [hd_nonneg i, hhR i]
    have hhi' : q' i < (hScaled i : ℝ) + 1 := by
      rw [hq'_eq i]
      have hmul : (lam : ℝ) * q i < (lam : ℝ) * (h i : ℝ) := mul_lt_mul_of_pos_left hhi hlam0R
      linarith [hd_lt i, hhR i]
    exact ⟨hpos_nat, hlo', hhi'⟩
  have hsum_scaled : ∑ i, hScaled i = HScaled :=
    sum_scaled_eq_of_sum_eq hsum hHScaled hhScaled
  have hchoice_scaled : ∀ i, hScaled i = ⌊q' i⌋₊ ∨ hScaled i = ⌊q' i⌋₊ + 1 := by
    intro i
    rcases hchoice i with hi | hi
    · exact Or.inl (hfloor_of_eq i hi).symm
    · obtain ⟨hpos_nat, hlo', hhi'⟩ := hbounds_of_succ i hi
      by_cases hle : (hScaled i : ℝ) ≤ q' i
      · exact Or.inl ((Nat.floor_eq_iff (shiftQuota_nonneg hs0 hv HScaled i)).mpr ⟨hle, hhi'⟩).symm
      · have hlt : q' i < (hScaled i : ℝ) := lt_of_not_ge hle
        have hfl : ⌊q' i⌋₊ = hScaled i - 1 := by
          refine (Nat.floor_eq_iff (shiftQuota_nonneg hs0 hv HScaled i)).mpr ⟨?_, ?_⟩
          · rw [Nat.cast_sub hpos_nat, Nat.cast_one]
            exact hlo'.le
          · rw [Nat.cast_sub hpos_nat, Nat.cast_one]
            linarith
        exact Or.inr (by omega)
  refine ⟨hsum_scaled, hchoice_scaled, ?_, ?_⟩
  · intro i hi
    change hScaled i = ⌊q' i⌋₊ + 1 at hi
    rcases hchoice i with h0 | h1
    · exfalso
      have hfl := hfloor_of_eq i h0
      omega
    · obtain ⟨hpos_nat, hlo', _⟩ := hbounds_of_succ i h1
      have hfl_eq : (⌊q' i⌋₊ : ℝ) = (hScaled i : ℝ) - 1 := by
        have hsub : ⌊q' i⌋₊ = hScaled i - 1 := by omega
        rw [hsub, Nat.cast_sub hpos_nat, Nat.cast_one]
      have hfr : Int.fract (q' i) = q' i - (⌊q' i⌋₊ : ℝ) :=
        fract_eq_sub_natFloor (shiftQuota_nonneg hs0 hv HScaled i)
      linarith
  · intro i j hi hj
    change hScaled i = ⌊q' i⌋₊ at hi
    change hScaled j = ⌊q' j⌋₊ + 1 at hj
    have hj_succ : h j = ⌊q j⌋₊ + 1 := by
      rcases hchoice j with h0 | h1
      · exfalso
        have hfl := hfloor_of_eq j h0
        omega
      · exact h1
    obtain ⟨hj_pos, _, _⟩ := hbounds_of_succ j hj_succ
    have hj_fl : (⌊q' j⌋₊ : ℝ) = (hScaled j : ℝ) - 1 := by
      have hsub : ⌊q' j⌋₊ = hScaled j - 1 := by omega
      rw [hsub, Nat.cast_sub hj_pos, Nat.cast_one]
    have hj_q_fl : (⌊q j⌋₊ : ℝ) = (h j : ℝ) - 1 := by
      rw [hj_succ, Nat.cast_add, Nat.cast_one]
      ring
    have hj_fr : Int.fract (q' j) =
        (lam : ℝ) * Int.fract (q j) + (1 - (lam : ℝ)) + d j := by
      have h1 : Int.fract (q' j) = q' j - (⌊q' j⌋₊ : ℝ) :=
        fract_eq_sub_natFloor (shiftQuota_nonneg hs0 hv HScaled j)
      have h2 : Int.fract (q j) = q j - (⌊q j⌋₊ : ℝ) :=
        fract_eq_sub_natFloor (shiftQuota_nonneg hs0 hv H j)
      have h3 := hq'_eq j
      have h4 := hhR j
      rw [h1, h2, hj_fl, hj_q_fl, h3, h4]
      ring
    rcases hchoice i with hi_fl | hi_succ
    · have hi_fr : Int.fract (q' i) = (lam : ℝ) * Int.fract (q i) + d i := by
        have h1 : Int.fract (q' i) = q' i - (⌊q' i⌋₊ : ℝ) :=
          fract_eq_sub_natFloor (shiftQuota_nonneg hs0 hv HScaled i)
        have h2 : Int.fract (q i) = q i - (⌊q i⌋₊ : ℝ) :=
          fract_eq_sub_natFloor (shiftQuota_nonneg hs0 hv H i)
        have h3 := hq'_eq i
        have h4 := hhR i
        have h5 : (⌊q' i⌋₊ : ℝ) = (hScaled i : ℝ) := by rw [hi]
        have h6 : (⌊q i⌋₊ : ℝ) = (h i : ℝ) := by rw [← hi_fl]
        rw [h1, h2, h5, h6, h3, h4]
        ring
      have hle_fr : Int.fract (q i) ≤ Int.fract (q j) := htie i j hi_fl hj_succ
      have hmul_le : (lam : ℝ) * Int.fract (q i) ≤ (lam : ℝ) * Int.fract (q j) :=
        mul_le_mul_of_nonneg_left hle_fr hlam0R.le
      have hd_diff : 0 < (1 - (lam : ℝ)) + (d j - d i) := by
        linarith [hd_nonneg j, hd_lt i]
      linarith
    · have hi_fr : Int.fract (q' i) = (lam : ℝ) * Int.fract (q i) - (lam : ℝ) + d i := by
        have h1 : Int.fract (q' i) = q' i - (⌊q' i⌋₊ : ℝ) :=
          fract_eq_sub_natFloor (shiftQuota_nonneg hs0 hv HScaled i)
        have h2 : Int.fract (q i) = q i - (⌊q i⌋₊ : ℝ) :=
          fract_eq_sub_natFloor (shiftQuota_nonneg hs0 hv H i)
        have h3 := hq'_eq i
        have h4 := hhR i
        have h5 : (⌊q' i⌋₊ : ℝ) = (hScaled i : ℝ) := by rw [hi]
        have h6 : (⌊q i⌋₊ : ℝ) = (h i : ℝ) - 1 := by
          rw [hi_succ, Nat.cast_add, Nat.cast_one]
          ring
        rw [h1, h2, h5, h6, h3, h4]
        ring
      have hfr_i_lt : Int.fract (q i) < 1 := Int.fract_lt_one (q i)
      have hfr_j_nonneg : 0 ≤ Int.fract (q j) := Int.fract_nonneg (q j)
      have hmul_lt : (lam : ℝ) * Int.fract (q i) < (lam : ℝ) := by
        simpa using mul_lt_mul_of_pos_left hfr_i_lt hlam0R
      have hmul_j_nonneg : 0 ≤ (lam : ℝ) * Int.fract (q j) :=
        mul_nonneg hlam0R.le hfr_j_nonneg
      linarith [hd_nonneg j, hd_lt i]

/-- Every shift-quota method with `0 ≤ s < 1` is proportional. -/
theorem shiftQuotaMethod_isProportional {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IsProportional (shiftQuotaMethod s) := by
  rw [isProportional_def]
  exact ⟨shiftQuotaMethod_isHomogeneous s,
    shiftQuotaMethod_isWeaklyProportional hs0 hs1,
    shiftQuotaMethod_isPropConsistent hs0 hs1⟩

/-- Counterexample disproving shifted-quota ceiling and upper-quota set invariance under scaling,
witnessed by `s = 1 / 2`, `v = ![3, 3, 1]`, `H = 4`, `h = ![2, 2, 0]`, `lam = 1 / 2`,
`HScaled = 2`, `hScaled = ![1, 1, 0]`, and `i = 0`. -/
theorem shiftQuota_ceil_not_invariant :
    ∃ (s : ℝ) (n : ℕ) (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ)
      (lam : ℚ) (HScaled : ℕ) (hScaled : Fin n → ℕ) (i : Fin n),
      0 ≤ s ∧ s < 1 ∧ 0 < n ∧ (∀ j, 0 < v j) ∧ Antitone v ∧ 0 < H ∧
      0 < lam ∧ lam < 1 ∧ (HScaled : ℚ) = lam * (H : ℚ) ∧
      (∀ j, (hScaled j : ℚ) = lam * (h j : ℚ)) ∧
      h ∈ shiftQuotaMethod s v H ∧ hScaled ∈ shiftQuotaMethod s v HScaled ∧
      h i = ⌈shiftQuota s v H i⌉₊ ∧ h i ≠ ⌊shiftQuota s v H i⌋₊ ∧
      hScaled i = ⌊shiftQuota s v HScaled i⌋₊ ∧ hScaled i ≠ ⌈shiftQuota s v HScaled i⌉₊ := by
  let v : Fin 3 → ℝ := ![3, 3, 1]
  let h : Fin 3 → ℕ := ![2, 2, 0]
  let hScaled : Fin 3 → ℕ := ![1, 1, 0]
  have hv_pos : ∀ j : Fin 3, 0 < v j := by
    intro j
    fin_cases j <;> norm_num [v]
  have hv_anti : Antitone v := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [v] at hab ⊢
  have htot : totalPop v = 7 := by
    rw [totalPop_def, Fin.sum_univ_three]
    norm_num [v]
  have hq4_0 : shiftQuota (1 / 2) v 4 0 = 27 / 14 := by
    rw [shiftQuota_def, popProp_def, htot]; norm_num [v]
  have hq4_1 : shiftQuota (1 / 2) v 4 1 = 27 / 14 := by
    rw [shiftQuota_def, popProp_def, htot]; norm_num [v]
  have hq4_2 : shiftQuota (1 / 2) v 4 2 = 9 / 14 := by
    rw [shiftQuota_def, popProp_def, htot]; norm_num [v]
  have hfl4_0 : ⌊shiftQuota (1 / 2) v 4 0⌋₊ = 1 := by
    rw [hq4_0, Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfl4_1 : ⌊shiftQuota (1 / 2) v 4 1⌋₊ = 1 := by
    rw [hq4_1, Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfl4_2 : ⌊shiftQuota (1 / 2) v 4 2⌋₊ = 0 := by
    rw [hq4_2, Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hce4_0 : ⌈shiftQuota (1 / 2) v 4 0⌉₊ = 2 := by
    rw [hq4_0, Nat.ceil_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfr4_0 : Int.fract (shiftQuota (1 / 2) v 4 0) = 13 / 14 := by
    rw [fract_eq_sub_natFloor (shiftQuota_nonneg (by norm_num) hv_pos 4 0), hfl4_0, hq4_0]
    norm_num
  have hfr4_1 : Int.fract (shiftQuota (1 / 2) v 4 1) = 13 / 14 := by
    rw [fract_eq_sub_natFloor (shiftQuota_nonneg (by norm_num) hv_pos 4 1), hfl4_1, hq4_1]
    norm_num
  have hfr4_2 : Int.fract (shiftQuota (1 / 2) v 4 2) = 9 / 14 := by
    rw [fract_eq_sub_natFloor (shiftQuota_nonneg (by norm_num) hv_pos 4 2), hfl4_2, hq4_2]
    norm_num
  have hq2_0 : shiftQuota (1 / 2) v 2 0 = 15 / 14 := by
    rw [shiftQuota_def, popProp_def, htot]; norm_num [v]
  have hq2_1 : shiftQuota (1 / 2) v 2 1 = 15 / 14 := by
    rw [shiftQuota_def, popProp_def, htot]; norm_num [v]
  have hq2_2 : shiftQuota (1 / 2) v 2 2 = 5 / 14 := by
    rw [shiftQuota_def, popProp_def, htot]; norm_num [v]
  have hfl2_0 : ⌊shiftQuota (1 / 2) v 2 0⌋₊ = 1 := by
    rw [hq2_0, Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfl2_1 : ⌊shiftQuota (1 / 2) v 2 1⌋₊ = 1 := by
    rw [hq2_1, Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfl2_2 : ⌊shiftQuota (1 / 2) v 2 2⌋₊ = 0 := by
    rw [hq2_2, Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hce2_0 : ⌈shiftQuota (1 / 2) v 2 0⌉₊ = 2 := by
    rw [hq2_0, Nat.ceil_eq_iff (by norm_num)]; constructor <;> norm_num
  have hh_mem : h ∈ shiftQuotaMethod (1 / 2) v 4 := by
    rw [mem_shiftQuotaMethod_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]; norm_num [h]
    · intro j
      fin_cases j
      · right; change h 0 = ⌊shiftQuota (1 / 2) v 4 0⌋₊ + 1; rw [hfl4_0]; norm_num [h]
      · right; change h 1 = ⌊shiftQuota (1 / 2) v 4 1⌋₊ + 1; rw [hfl4_1]; norm_num [h]
      · left; change h 2 = ⌊shiftQuota (1 / 2) v 4 2⌋₊; rw [hfl4_2]; norm_num [h]
    · intro j hj
      fin_cases j
      · change 0 < Int.fract (shiftQuota (1 / 2) v 4 0); rw [hfr4_0]; norm_num
      · change 0 < Int.fract (shiftQuota (1 / 2) v 4 1); rw [hfr4_1]; norm_num
      · exfalso; change h 2 = ⌊shiftQuota (1 / 2) v 4 2⌋₊ + 1 at hj
        rw [hfl4_2] at hj; norm_num [h] at hj
    · intro a b ha hb
      fin_cases a
      · exfalso; change h 0 = ⌊shiftQuota (1 / 2) v 4 0⌋₊ at ha
        rw [hfl4_0] at ha; norm_num [h] at ha
      · exfalso; change h 1 = ⌊shiftQuota (1 / 2) v 4 1⌋₊ at ha
        rw [hfl4_1] at ha; norm_num [h] at ha
      · fin_cases b
        · change Int.fract (shiftQuota (1 / 2) v 4 2) ≤ Int.fract (shiftQuota (1 / 2) v 4 0)
          rw [hfr4_2, hfr4_0]; norm_num
        · change Int.fract (shiftQuota (1 / 2) v 4 2) ≤ Int.fract (shiftQuota (1 / 2) v 4 1)
          rw [hfr4_2, hfr4_1]; norm_num
        · exfalso; change h 2 = ⌊shiftQuota (1 / 2) v 4 2⌋₊ + 1 at hb
          rw [hfl4_2] at hb; norm_num [h] at hb
  have hfl2_all : ∀ j : Fin 3, hScaled j = ⌊shiftQuota (1 / 2) v 2 j⌋₊ := by
    intro j
    fin_cases j
    · change hScaled 0 = ⌊shiftQuota (1 / 2) v 2 0⌋₊; rw [hfl2_0]; norm_num [hScaled]
    · change hScaled 1 = ⌊shiftQuota (1 / 2) v 2 1⌋₊; rw [hfl2_1]; norm_num [hScaled]
    · change hScaled 2 = ⌊shiftQuota (1 / 2) v 2 2⌋₊; rw [hfl2_2]; norm_num [hScaled]
  have hhScaled_mem : hScaled ∈ shiftQuotaMethod (1 / 2) v 2 := by
    rw [mem_shiftQuotaMethod_iff]
    refine ⟨by rw [Fin.sum_univ_three]; norm_num [hScaled],
      fun j ↦ Or.inl (hfl2_all j),
      fun j hj ↦ absurd (hj.symm.trans (hfl2_all j)) (by omega),
      fun _ b _ hb ↦ absurd (hb.symm.trans (hfl2_all b)) (by omega)⟩
  refine ⟨1 / 2, 3, v, 4, h, 1 / 2, 2, hScaled, 0, by norm_num, by norm_num, by norm_num, hv_pos,
    hv_anti, by norm_num, by norm_num, by norm_num, by norm_num, ?_, hh_mem, hhScaled_mem, ?_, ?_,
    ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [h, hScaled]
  · rw [hce4_0]; norm_num [h]
  · rw [hfl4_0]; norm_num [h]
  · rw [hfl2_0]; norm_num [hScaled]
  · rw [hce2_0]; norm_num [hScaled]

/-! ### Large (LAR) and Small (SML) Methods -/

private theorem nonempty_lar_or_sml {n : ℕ} (v : Fin n → ℝ) (hn : 0 < n) (hv : ∀ i, 0 < v i)
    (H : ℕ) (score : Fin n → ℝ) :
    ∃ h : Fin n → ℕ,
      ∑ i, h i = H ∧ SatisfiesQuotaAlloc v H h ∧
        ∀ i j, h i = ⌊quota v H i⌋₊ → Int.fract (quota v H i) ≠ 0 →
          h j ≠ ⌊quota v H j⌋₊ → score i ≤ score j := by
  let A := Finset.univ.filter fun i ↦ Int.fract (quota v H i) ≠ 0
  let r := H - ∑ i, ⌊quota v H i⌋₊
  have hr_le : r ≤ A.card := by
    have hcard := card_filter_fract_pos_ge_rem (s := 0) le_rfl zero_lt_one hn hv H
    have hA_eq : A = Finset.univ.filter fun i ↦ 0 < Int.fract (shiftQuota 0 v H i) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, shiftQuota_zero]
      exact ⟨fun hne ↦ lt_of_le_of_ne (Int.fract_nonneg _) hne.symm, ne_of_gt⟩
    simpa only [shiftQuota_zero, hA_eq] using hcard
  obtain ⟨S, hSA, hScard, hStop⟩ := exists_subset_card_top A score r hr_le
  let h : Fin n → ℕ := fun i ↦ ⌊quota v H i⌋₊ + if i ∈ S then 1 else 0
  have hsum_le : ∑ i, ⌊quota v H i⌋₊ ≤ H := by
    have hb := (shiftQuotaMethod_rem_bounds (s := 0) le_rfl zero_lt_one hn hv H).2
    simpa [shiftQuota_zero] using hb
  refine ⟨h, ?_, ?_, ?_⟩
  · have hite : ∑ i, (if i ∈ S then 1 else 0) = S.card := by
      simp [Finset.sum_ite_mem]
    calc
      ∑ i, h i = ∑ i, ⌊quota v H i⌋₊ + ∑ i, (if i ∈ S then 1 else 0) := Finset.sum_add_distrib
      _ = ∑ i, ⌊quota v H i⌋₊ + r := by rw [hite, hScard]
      _ = H := by dsimp only [r]; omega
  · rw [satisfiesQuotaAlloc_def]
    intro i
    dsimp only [h]
    by_cases hiS : i ∈ S
    · right
      rw [ite_eq_left hiS]
      have hiA : i ∈ A := hSA hiS
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
      have hne : ⌈quota v H i⌉₊ ≠ ⌊quota v H i⌋₊ := by
        intro heq
        apply hiA
        have h1 : (⌊quota v H i⌋₊ : ℝ) ≤ quota v H i := Nat.floor_le (quota_nonneg hv H i)
        have h2 : quota v H i ≤ (⌈quota v H i⌉₊ : ℝ) := Nat.le_ceil _
        have hq_eq : quota v H i = (⌊quota v H i⌋₊ : ℝ) := by
          rw [heq] at h2
          exact le_antisymm h2 h1
        rw [hq_eq, Int.fract_natCast]
      exact (ceil_eq_floor_add_one_of_ne hne).symm
    · left
      rw [ite_eq_right hiS, add_zero]
  · intro i j hi hfr hj
    have hi_not_S : i ∉ S := by
      dsimp only [h] at hi
      intro hin
      rw [ite_eq_left hin] at hi
      omega
    have hjS : j ∈ S := by
      dsimp only [h] at hj
      by_contra hnot
      rw [ite_eq_right hnot, add_zero] at hj
      exact hj rfl
    have hiA : i ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hfr
    exact hStop i hiA hi_not_S j hjS

/-- The Large (LAR) apportionment method satisfies quota. -/
theorem larMethod_satisfiesQuota : SatisfiesQuota larMethod := by
  rw [satisfiesQuota_def]
  intro n v H _ _ _ _ h hh
  exact ((mem_larMethod_iff v H h).mp hh).2.1

/-- The Small (SML) apportionment method satisfies quota. -/
theorem smlMethod_satisfiesQuota : SatisfiesQuota smlMethod := by
  rw [satisfiesQuota_def]
  intro n v H _ _ _ _ h hh
  exact ((mem_smlMethod_iff v H h).mp hh).2.1

/-- For `0 < n` and positive populations, `larMethod v H` is nonempty. -/
theorem larMethod_nonempty {n : ℕ} (v : Fin n → ℝ) (hn : 0 < n) (hv : ∀ i, 0 < v i)
    (H : ℕ) : (larMethod v H).Nonempty := by
  obtain ⟨h, hsum, hsat, htie⟩ := nonempty_lar_or_sml v hn hv H v
  exact ⟨h, (mem_larMethod_iff v H h).mpr ⟨hsum, hsat, htie⟩⟩

/-- For `0 < n` and positive populations, `smlMethod v H` is nonempty. -/
theorem smlMethod_nonempty {n : ℕ} (v : Fin n → ℝ) (hn : 0 < n) (hv : ∀ i, 0 < v i)
    (H : ℕ) : (smlMethod v H).Nonempty := by
  obtain ⟨h, hsum, hsat, htie⟩ := nonempty_lar_or_sml v hn hv H (fun i ↦ -v i)
  refine ⟨h, (mem_smlMethod_iff v H h).mpr ⟨hsum, hsat, fun i j hi hfr hj ↦ ?_⟩⟩
  have hneg : -v i ≤ -v j := htie i j hi hfr hj
  linarith

/-- The Large (LAR) method is homogeneous. -/
theorem larMethod_isHomogeneous : IsHomogeneous larMethod := by
  rw [isHomogeneous_def]
  intro n v H lam _ _ _ _ hlam
  ext h
  simp only [mem_larMethod_iff, satisfiesQuotaAlloc_def, quota_smul hlam H,
    mul_le_mul_iff_right₀ hlam]

/-- The Small (SML) method is homogeneous. -/
theorem smlMethod_isHomogeneous : IsHomogeneous smlMethod := by
  rw [isHomogeneous_def]
  intro n v H lam _ _ _ _ hlam
  ext h
  simp only [mem_smlMethod_iff, satisfiesQuotaAlloc_def, quota_smul hlam H,
    mul_le_mul_iff_right₀ hlam]

private theorem eq_of_satisfiesQuotaAlloc_of_quota_eq_natCast {n : ℕ} {v : Fin n → ℝ}
    {H : ℕ} {qNat h : Fin n → ℕ} (hq : ∀ i, quota v H i = (qNat i : ℝ))
    (hsat : SatisfiesQuotaAlloc v H h) : h = qNat := by
  ext i
  rcases (satisfiesQuotaAlloc_def v H h).mp hsat i with hfl | hce
  · rw [hfl, hq i, Nat.floor_natCast]
  · rw [hce, hq i, Nat.ceil_natCast]

private theorem satisfiesQuotaAlloc_of_quota_eq_natCast {n : ℕ} {v : Fin n → ℝ}
    {H : ℕ} {qNat : Fin n → ℕ} (hq : ∀ i, quota v H i = (qNat i : ℝ)) :
    SatisfiesQuotaAlloc v H qNat := by
  rw [satisfiesQuotaAlloc_def]
  intro i
  left
  rw [hq i, Nat.floor_natCast]

/-- The Large (LAR) method is weakly proportional. -/
theorem larMethod_isWeaklyProportional : IsWeaklyProportional larMethod := by
  rw [isWeaklyProportional_def]
  intro n v H qNat hn hv _ _ hq
  ext h
  rw [mem_larMethod_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hsat, _⟩ ↦ eq_of_satisfiesQuotaAlloc_of_quota_eq_natCast hq hsat, ?_⟩
  rintro rfl
  refine ⟨sum_eq_of_quota_eq_natCast hn hv hq,
    satisfiesQuotaAlloc_of_quota_eq_natCast hq, fun i _ _ hfr _ ↦ ?_⟩
  exact absurd (by rw [hq i, Int.fract_natCast]) hfr

/-- The Small (SML) method is weakly proportional. -/
theorem smlMethod_isWeaklyProportional : IsWeaklyProportional smlMethod := by
  rw [isWeaklyProportional_def]
  intro n v H qNat hn hv _ _ hq
  ext h
  rw [mem_smlMethod_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hsat, _⟩ ↦ eq_of_satisfiesQuotaAlloc_of_quota_eq_natCast hq hsat, ?_⟩
  rintro rfl
  refine ⟨sum_eq_of_quota_eq_natCast hn hv hq,
    satisfiesQuotaAlloc_of_quota_eq_natCast hq, fun i _ _ hfr _ ↦ ?_⟩
  exact absurd (by rw [hq i, Int.fract_natCast]) hfr

private theorem lowerQuotaSet_eq_of_upperQuotaSet_eq {n : ℕ} {v : Fin n → ℝ}
    {H HScaled : ℕ} {h h' : Fin n → ℕ}
    (hsat : SatisfiesQuotaAlloc v H h) (hsat' : SatisfiesQuotaAlloc v HScaled h')
    (hU : upperQuotaSet v HScaled h' = upperQuotaSet v H h) :
    lowerQuotaSet v HScaled h' = lowerQuotaSet v H h := by
  have huniv := union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hsat
  have huniv' := union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hsat'
  have hdisj := disjoint_lowerQuotaSet_upperQuotaSet v H h
  have hdisj' := disjoint_lowerQuotaSet_upperQuotaSet v HScaled h'
  ext i
  have hi : i ∈ lowerQuotaSet v H h ∪ upperQuotaSet v H h := by rw [huniv]; simp
  have hi' : i ∈ lowerQuotaSet v HScaled h' ∪ upperQuotaSet v HScaled h' := by
    rw [huniv']; simp
  rw [hU] at hi' hdisj'
  constructor
  · intro hiL'
    rcases Finset.mem_union.mp hi with hiL | hiU
    · exact hiL
    · exfalso; exact Finset.disjoint_left.mp hdisj' hiL' hiU
  · intro hiL
    rcases Finset.mem_union.mp hi' with hiL' | hiU
    · exact hiL'
    · exfalso; exact Finset.disjoint_left.mp hdisj hiL hiU

private theorem fract_ne_zero_of_mem_upperQuotaSet {n : ℕ} {v : Fin n → ℝ} {H : ℕ}
    {h : Fin n → ℕ} {i : Fin n} (hv : ∀ j, 0 < v j) (hiU : i ∈ upperQuotaSet v H h) :
    Int.fract (quota v H i) ≠ 0 := by
  obtain ⟨hne, hce⟩ := (mem_upperQuotaSet_iff v H h i).mp hiU
  intro hfr
  have hq0 : 0 ≤ quota v H i := quota_nonneg hv H i
  have hq_eq : quota v H i = (⌊quota v H i⌋₊ : ℝ) := by
    linarith [fract_eq_sub_natFloor hq0]
  apply hne
  rw [hce, hq_eq, Nat.ceil_natCast, Nat.floor_natCast]

private theorem quotaSet_eq_of_cross_pop_eq {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled h' : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hsum : ∑ i, h i = H) (hsat : SatisfiesQuotaAlloc v H h)
    (hsat' : SatisfiesQuotaAlloc v HScaled h') (hsum' : ∑ i, h' i = HScaled)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH_eq : (HScaled : ℚ) = lam * (H : ℚ))
    (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ))
    (hcross : ∀ i j,
      i ∈ upperQuotaSet v HScaled h' → i ∉ upperQuotaSet v H h →
      j ∈ upperQuotaSet v H h → j ∉ upperQuotaSet v HScaled h' →
      Int.fract (quota v H i) ≠ 0 → Int.fract (quota v HScaled j) ≠ 0 →
      v i = v j) :
    lowerQuotaSet v HScaled h' = lowerQuotaSet v H h ∧
      upperQuotaSet v HScaled h' = upperQuotaSet v H h := by
  have hcard : (upperQuotaSet v HScaled h').card = (upperQuotaSet v H h).card :=
    card_upperQuotaSet_scaled_eq hv hsum hsat hsat' hsum' hlam0 hlam1 hH_eq hh_eq
  have hU_eq : upperQuotaSet v HScaled h' = upperQuotaSet v H h := by
    by_contra hne
    have hnot_sub : ¬ upperQuotaSet v HScaled h' ⊆ upperQuotaSet v H h := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    have hnot_sup : ¬ upperQuotaSet v H h ⊆ upperQuotaSet v HScaled h' := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
    obtain ⟨i, hiU', hi_not_U⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨j, hjU, hj_not_U'⟩ := Finset.not_subset.mp hnot_sup
    have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
    have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
    have hHR : (HScaled : ℝ) = (lam : ℝ) * (H : ℝ) := by exact_mod_cast hH_eq
    have hfr'_i : Int.fract (quota v HScaled i) ≠ 0 :=
      fract_ne_zero_of_mem_upperQuotaSet hv hiU'
    have hfr_i : Int.fract (quota v H i) ≠ 0 := by
      have hiR : (hScaled i : ℝ) = (lam : ℝ) * (h i : ℝ) := by exact_mod_cast hh_eq i
      exact mt (fract_quota_eq_zero_iff_scaled (quota_nonneg hv H i) hsat
        hlam0R hlam1R hHR hiR).mp hfr'_i
    have hfr_j : Int.fract (quota v H j) ≠ 0 :=
      fract_ne_zero_of_mem_upperQuotaSet hv hjU
    have hfr'_j : Int.fract (quota v HScaled j) ≠ 0 := by
      have hjR : (hScaled j : ℝ) = (lam : ℝ) * (h j : ℝ) := by exact_mod_cast hh_eq j
      exact mt (fract_quota_eq_zero_iff_scaled (quota_nonneg hv H j) hsat
        hlam0R hlam1R hHR hjR).mpr hfr_j
    have hv_eq : v i = v j := hcross i j hiU' hi_not_U hjU hj_not_U' hfr_i hfr'_j
    have hq_eq : quota v H i = quota v H j := by
      rw [quota_def, quota_def, popProp_def, popProp_def, hv_eq]
    have hiL : i ∈ lowerQuotaSet v H h := by
      have hu : i ∈ lowerQuotaSet v H h ∪ upperQuotaSet v H h := by
        rw [union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hsat]; simp
      exact (Finset.mem_union.mp hu).resolve_right hi_not_U
    have hi_fl : h i = ⌊quota v H i⌋₊ := (mem_lowerQuotaSet_iff v H h i).mp hiL
    obtain ⟨hj_ne, hj_ce⟩ := (mem_upperQuotaSet_iff v H h j).mp hjU
    have hj_succ : h j = h i + 1 := by
      rw [hi_fl, hq_eq, hj_ce]
      refine ceil_eq_floor_add_one_of_ne ?_
      rw [← hj_ce]
      exact hj_ne
    have hdiff : (hScaled j : ℚ) - (hScaled i : ℚ) = lam := by
      rw [hh_eq j, hh_eq i, hj_succ]
      push_cast
      ring
    have hlt1 : hScaled i < hScaled j := by
      have hQ : (hScaled i : ℚ) < (hScaled j : ℚ) := by linarith
      exact_mod_cast hQ
    have hlt2 : hScaled j < hScaled i + 1 := by
      have hQ : (hScaled j : ℚ) < (hScaled i : ℚ) + 1 := by linarith
      exact_mod_cast hQ
    omega
  exact ⟨lowerQuotaSet_eq_of_upperQuotaSet_eq hsat hsat' hU_eq, hU_eq⟩

private theorem floor_mem_of_not_mem_upperQuotaSet {n : ℕ} {v : Fin n → ℝ} {H : ℕ}
    {h : Fin n → ℕ} {i : Fin n} (hsat : SatisfiesQuotaAlloc v H h)
    (hi : i ∉ upperQuotaSet v H h) : h i = ⌊quota v H i⌋₊ := by
  have hu : i ∈ lowerQuotaSet v H h ∪ upperQuotaSet v H h := by
    rw [union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hsat]; simp
  exact (mem_lowerQuotaSet_iff v H h i).mp ((Finset.mem_union.mp hu).resolve_right hi)

/-- The Large (LAR) method is proportionally consistent. -/
theorem larMethod_isPropConsistent : IsPropConsistent larMethod := by
  refine isPropConsistent_of_quotaSet_eq larMethod larMethod_satisfiesQuota ?_
  intro n v H h hn hv _ _ hh lam HScaled hScaled hlam0 hlam1 hH_eq hh_eq
  refine ⟨larMethod_nonempty v hn hv HScaled, fun h' hh' ↦ ?_⟩
  obtain ⟨hsum, hsat, htie⟩ := (mem_larMethod_iff v H h).mp hh
  obtain ⟨hsum', hsat', htie'⟩ := (mem_larMethod_iff v HScaled h').mp hh'
  refine quotaSet_eq_of_cross_pop_eq hv hsum hsat hsat' hsum' hlam0 hlam1 hH_eq hh_eq
    fun i j hiU' hi_not_U hjU hj_not_U' hfr_i hfr'_j ↦ ?_
  have hi_fl : h i = ⌊quota v H i⌋₊ := floor_mem_of_not_mem_upperQuotaSet hsat hi_not_U
  have hj_ne : h j ≠ ⌊quota v H j⌋₊ := ((mem_upperQuotaSet_iff v H h j).mp hjU).1
  have hj'_fl : h' j = ⌊quota v HScaled j⌋₊ := floor_mem_of_not_mem_upperQuotaSet hsat' hj_not_U'
  have hi'_ne : h' i ≠ ⌊quota v HScaled i⌋₊ := ((mem_upperQuotaSet_iff v HScaled h' i).mp hiU').1
  exact le_antisymm (htie i j hi_fl hfr_i hj_ne) (htie' j i hj'_fl hfr'_j hi'_ne)

/-- The Small (SML) method is proportionally consistent. -/
theorem smlMethod_isPropConsistent : IsPropConsistent smlMethod := by
  refine isPropConsistent_of_quotaSet_eq smlMethod smlMethod_satisfiesQuota ?_
  intro n v H h hn hv _ _ hh lam HScaled hScaled hlam0 hlam1 hH_eq hh_eq
  refine ⟨smlMethod_nonempty v hn hv HScaled, fun h' hh' ↦ ?_⟩
  obtain ⟨hsum, hsat, htie⟩ := (mem_smlMethod_iff v H h).mp hh
  obtain ⟨hsum', hsat', htie'⟩ := (mem_smlMethod_iff v HScaled h').mp hh'
  refine quotaSet_eq_of_cross_pop_eq hv hsum hsat hsat' hsum' hlam0 hlam1 hH_eq hh_eq
    fun i j hiU' hi_not_U hjU hj_not_U' hfr_i hfr'_j ↦ ?_
  have hi_fl : h i = ⌊quota v H i⌋₊ := floor_mem_of_not_mem_upperQuotaSet hsat hi_not_U
  have hj_ne : h j ≠ ⌊quota v H j⌋₊ := ((mem_upperQuotaSet_iff v H h j).mp hjU).1
  have hj'_fl : h' j = ⌊quota v HScaled j⌋₊ := floor_mem_of_not_mem_upperQuotaSet hsat' hj_not_U'
  have hi'_ne : h' i ≠ ⌊quota v HScaled i⌋₊ := ((mem_upperQuotaSet_iff v HScaled h' i).mp hiU').1
  exact le_antisymm (htie' j i hj'_fl hfr'_j hi'_ne) (htie i j hi_fl hfr_i hj_ne)

/-- The Large (LAR) method is proportional. -/
theorem larMethod_isProportional : IsProportional larMethod := by
  rw [isProportional_def]
  exact ⟨larMethod_isHomogeneous, larMethod_isWeaklyProportional, larMethod_isPropConsistent⟩

/-- The Small (SML) method is proportional. -/
theorem smlMethod_isProportional : IsProportional smlMethod := by
  rw [isProportional_def]
  exact ⟨smlMethod_isHomogeneous, smlMethod_isWeaklyProportional, smlMethod_isPropConsistent⟩

/-! ### Lower Quota Extremes (LQE) Method -/

/-- The Lower Quota Extremes (LQE) method is homogeneous. -/
theorem lqeMethod_isHomogeneous : IsHomogeneous lqeMethod := by
  rw [isHomogeneous_def]
  intro n v H lam _ _ _ _ hlam
  rw [lqeMethod_def, lqeMethod_def]
  congr 1
  ext i
  rw [lqeAlloc_def, lqeAlloc_def, quota_smul hlam H]

/-- The Lower Quota Extremes (LQE) method is weakly proportional. -/
theorem lqeMethod_isWeaklyProportional : IsWeaklyProportional lqeMethod := by
  rw [isWeaklyProportional_def]
  intro n v H qNat hn hv _ _ hq
  have hsum_qNat : ∑ i, qNat i = H := sum_eq_of_quota_eq_natCast hn hv hq
  have hfl : ∀ i, ⌊quota v H i⌋₊ = qNat i := fun i ↦ by rw [hq i, Nat.floor_natCast]
  have hrem : H - ∑ j, ⌊quota v H j⌋₊ = 0 := by
    have heq : ∑ j, ⌊quota v H j⌋₊ = ∑ j, qNat j := Finset.sum_congr rfl fun j _ ↦ hfl j
    rw [heq, hsum_qNat, Nat.sub_self]
  rw [lqeMethod_def]
  congr 1
  ext i
  rw [lqeAlloc_def, hfl i, hrem, add_zero, ite_self]

/-- The Lower Quota Extremes (LQE) method is proportionally consistent. -/
theorem lqeMethod_isPropConsistent : IsPropConsistent lqeMethod := by
  rw [isPropConsistent_def]
  intro n v H h hn hv _ _ hh lam HScaled hScaled hlam0 hlam1 hHScaled hhScaled
  rw [mem_lqeMethod_iff] at hh ⊢
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have htail : ∀ j : Fin n, (j : ℕ) ≠ 0 → hScaled j = lqeAlloc v HScaled j := by
    intro j hj
    have hj_fl : h j = ⌊quota v H j⌋₊ := by
      have h0 := congrFun hh j
      rw [lqeAlloc_def, ite_eq_right hj] at h0
      exact h0
    have hq_eq : quota v HScaled j = (lam : ℝ) * quota v H j :=
      quota_scaled_eq_mul v H HScaled lam hHScaled j
    have hjR : (hScaled j : ℝ) = (lam : ℝ) * (h j : ℝ) := by exact_mod_cast hhScaled j
    rw [lqeAlloc_def, ite_eq_right hj, hq_eq]
    exact (natFloor_mul_eq_of_natFloor_eq (quota_nonneg hv H j) hlam0R hlam1R hjR hj_fl.symm).symm
  ext i
  by_cases hi : (i : ℕ) = 0
  · have hsum_h : ∑ j, h j = H := by
      rw [hh]
      exact sum_lqeAlloc hn hv H
    have hsum_scaled : ∑ j, hScaled j = HScaled :=
      sum_scaled_eq_of_sum_eq hsum_h hHScaled hhScaled
    have hsum_lqe : ∑ j, lqeAlloc v HScaled j = HScaled := sum_lqeAlloc hn hv HScaled
    have hsplit1 : hScaled i + ∑ j ∈ Finset.univ.erase i, hScaled j = HScaled := by
      rw [Finset.add_sum_erase Finset.univ hScaled (Finset.mem_univ i), hsum_scaled]
    have hsplit2 :
        lqeAlloc v HScaled i + ∑ j ∈ Finset.univ.erase i, lqeAlloc v HScaled j = HScaled := by
      rw [Finset.add_sum_erase Finset.univ (lqeAlloc v HScaled) (Finset.mem_univ i), hsum_lqe]
    have herase :
        ∑ j ∈ Finset.univ.erase i, hScaled j = ∑ j ∈ Finset.univ.erase i, lqeAlloc v HScaled j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hj0 : (j : ℕ) ≠ 0 := fun hjz ↦ hne (Fin.ext (hjz.trans hi.symm))
      exact htail j hj0
    omega
  · exact htail i hi

/-- The Lower Quota Extremes (LQE) method is proportional. -/
theorem lqeMethod_isProportional : IsProportional lqeMethod := by
  rw [isProportional_def]
  exact ⟨lqeMethod_isHomogeneous, lqeMethod_isWeaklyProportional, lqeMethod_isPropConsistent⟩

/-! ### Sequential Upper Quota (SUQ) Method -/

private theorem sum_min_sub_filter_lt_take' {n : ℕ} (c : Fin n → ℕ) (H : ℕ) :
    ∀ k : ℕ, k ≤ n →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
          min (c i) (H - ∑ j ∈ Finset.univ.filter (· < i), c j) =
        min H (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), c i) := by
  intro k hk
  induction k with
  | zero =>
      have hempty : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < 0) = ∅ := by
        ext i; simp
      rw [hempty]
      simp
  | succ k ih =>
      have hkn : k ≤ n := Nat.le_of_succ_le hk
      let i0 : Fin n := ⟨k, hk⟩
      have hset : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) =
          insert i0 (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        change (i : ℕ) < k + 1 ↔ (i : ℕ) = k ∨ (i : ℕ) < k
        omega
      have hi0_not : i0 ∉ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) := by
        simp [i0]
      have hlt_eq : Finset.univ.filter (· < i0) =
          Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k) := by
        ext j
        simp [Fin.lt_def, i0]
      rw [hset, Finset.sum_insert hi0_not, Finset.sum_insert hi0_not, ih hkn, hlt_eq]
      omega

private theorem sum_suqAlloc_filter_lt {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (· < i), suqAlloc v H j =
      min H (∑ j ∈ Finset.univ.filter (· < i), ⌈quota v H j⌉₊) := by
  have hfilter : Finset.univ.filter (· < i) =
      Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  have hcongr :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)), suqAlloc v H j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)),
          min ⌈quota v H j⌉₊ (H - ∑ m ∈ Finset.univ.filter (· < j), ⌈quota v H m⌉₊) :=
    Finset.sum_congr rfl fun j _ ↦ suqAlloc_def v H j
  rw [hfilter, hcongr]
  exact sum_min_sub_filter_lt_take' (fun j ↦ ⌈quota v H j⌉₊) H (i : ℕ) i.isLt.le

/-- The Sequential Upper Quota (SUQ) method is homogeneous. -/
theorem suqMethod_isHomogeneous : IsHomogeneous suqMethod := by
  rw [isHomogeneous_def]
  intro n v H lam _ _ _ _ hlam
  rw [suqMethod_def, suqMethod_def]
  congr 1
  ext i
  rw [suqAlloc_def, suqAlloc_def, quota_smul hlam H]

/-- The Sequential Upper Quota (SUQ) method is weakly proportional. -/
theorem suqMethod_isWeaklyProportional : IsWeaklyProportional suqMethod := by
  rw [isWeaklyProportional_def]
  intro n v H qNat hn hv _ _ hq
  have hsum_qNat : ∑ i, qNat i = H := sum_eq_of_quota_eq_natCast hn hv hq
  have hce : ∀ i, ⌈quota v H i⌉₊ = qNat i := fun i ↦ by rw [hq i, Nat.ceil_natCast]
  rw [suqMethod_def]
  congr 1
  ext i
  rw [suqAlloc_def, hce i]
  have hsum_pref :
      ∑ j ∈ Finset.univ.filter (· < i), ⌈quota v H j⌉₊ =
        ∑ j ∈ Finset.univ.filter (· < i), qNat j :=
    Finset.sum_congr rfl fun j _ ↦ hce j
  have hi_not : i ∉ Finset.univ.filter (· < i) := by simp
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
  have hle_sum :
      qNat i + ∑ j ∈ Finset.univ.filter (· < i), qNat j ≤ ∑ j, qNat j := by
    have heq := Finset.sum_insert (f := qNat) hi_not
    have hsub_sum := Finset.sum_le_sum_of_subset (f := qNat) hsub
    linarith
  rw [hsum_pref]
  have hle : qNat i ≤ H - ∑ j ∈ Finset.univ.filter (· < i), qNat j := by omega
  exact min_eq_left hle

/-- The Sequential Upper Quota (SUQ) method is proportionally consistent. -/
theorem suqMethod_isPropConsistent : IsPropConsistent suqMethod := by
  rw [isPropConsistent_def]
  intro n v H h hn hv _ _ hh lam HScaled hScaled hlam0 hlam1 hHScaled hhScaled
  rw [mem_suqMethod_iff] at hh ⊢
  have hlam0R : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hceil_mul : ∀ j, h j = ⌈quota v H j⌉₊ → ⌈quota v HScaled j⌉₊ = hScaled j := by
    intro j hj
    have hq_eq : quota v HScaled j = (lam : ℝ) * quota v H j :=
      quota_scaled_eq_mul v H HScaled lam hHScaled j
    have hjR : (hScaled j : ℝ) = (lam : ℝ) * (h j : ℝ) := by exact_mod_cast hhScaled j
    rw [hq_eq]
    exact natCeil_mul_eq_of_natCeil_eq (quota_nonneg hv H j) hlam0R hlam1R hjR hj.symm
  have hle_ceil : ∀ j, hScaled j ≤ ⌈quota v HScaled j⌉₊ := by
    intro j
    have hle : h j ≤ ⌈quota v H j⌉₊ := by
      rw [hh]
      exact suqAlloc_le_ceil v H j
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [hceil_mul j heq]
    · have hj_lt_q : (h j : ℝ) < quota v H j := Nat.lt_ceil.mp hlt
      have hq_eq : quota v HScaled j = (lam : ℝ) * quota v H j :=
        quota_scaled_eq_mul v H HScaled lam hHScaled j
      have hjR : (hScaled j : ℝ) = (lam : ℝ) * (h j : ℝ) := by exact_mod_cast hhScaled j
      have hlt_ce : (hScaled j : ℝ) < (⌈quota v HScaled j⌉₊ : ℝ) := by
        calc
          (hScaled j : ℝ) = (lam : ℝ) * (h j : ℝ) := hjR
          _ < (lam : ℝ) * quota v H j := mul_lt_mul_of_pos_left hj_lt_q hlam0R
          _ = quota v HScaled j := hq_eq.symm
          _ ≤ (⌈quota v HScaled j⌉₊ : ℝ) := Nat.le_ceil _
      exact ((show hScaled j < ⌈quota v HScaled j⌉₊ by exact_mod_cast hlt_ce)).le
  ext i
  let P := ∑ j ∈ Finset.univ.filter (· < i), h j
  let C := ∑ j ∈ Finset.univ.filter (· < i), ⌈quota v H j⌉₊
  let P' := ∑ j ∈ Finset.univ.filter (· < i), hScaled j
  let C' := ∑ j ∈ Finset.univ.filter (· < i), ⌈quota v HScaled j⌉₊
  have hP_eq : P = min H C := by
    dsimp only [P, C]
    rw [hh]
    exact sum_suqAlloc_filter_lt v H i
  have hP'_Q : (P' : ℚ) = lam * (P : ℚ) := by
    calc
      (P' : ℚ) = ∑ j ∈ Finset.univ.filter (· < i), (hScaled j : ℚ) := by
          dsimp only [P']; push_cast; rfl
      _ = ∑ j ∈ Finset.univ.filter (· < i), lam * (h j : ℚ) :=
          Finset.sum_congr rfl fun j _ ↦ hhScaled j
      _ = lam * ∑ j ∈ Finset.univ.filter (· < i), (h j : ℚ) := (Finset.mul_sum _ _ _).symm
      _ = lam * (P : ℚ) := by dsimp only [P]; push_cast; rfl
  rw [suqAlloc_def]
  change hScaled i = min ⌈quota v HScaled i⌉₊ (HScaled - C')
  by_cases hCH : C ≤ H
  · have hP_eq_C : P = C := hP_eq.trans (min_eq_right hCH)
    have hpref_eq : ∀ j ∈ Finset.univ.filter (· < i), h j = ⌈quota v H j⌉₊ := by
      intro j hj
      have hj_lt : j < i := (Finset.mem_filter.mp hj).2
      have hsub : insert j (Finset.univ.filter (· < j)) ⊆ Finset.univ.filter (· < i) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.mem_insert] at hm
        rcases hm with rfl | hm_lt
        · exact hj_lt
        · exact lt_trans (Finset.mem_filter.mp hm_lt).2 hj_lt
      have hj_not : j ∉ Finset.univ.filter (· < j) := by simp
      have hle_C :
          ⌈quota v H j⌉₊ + ∑ m ∈ Finset.univ.filter (· < j), ⌈quota v H m⌉₊ ≤ C := by
        have heq := Finset.sum_insert (f := fun m ↦ ⌈quota v H m⌉₊) hj_not
        have hsub_sum := Finset.sum_le_sum_of_subset (f := fun m ↦ ⌈quota v H m⌉₊) hsub
        dsimp only [C]
        linarith
      have hle_rem : ⌈quota v H j⌉₊ ≤ H - ∑ m ∈ Finset.univ.filter (· < j), ⌈quota v H m⌉₊ := by
        omega
      rw [hh, suqAlloc_def]
      exact min_eq_left hle_rem
    have hC'_eq_P' : C' = P' := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact hceil_mul j (hpref_eq j hj)
    have hi_def : h i = min ⌈quota v H i⌉₊ (H - C) := by
      rw [hh, suqAlloc_def]
    by_cases hi_le : ⌈quota v H i⌉₊ ≤ H - C
    · have hi_eq : h i = ⌈quota v H i⌉₊ := hi_def.trans (min_eq_left hi_le)
      have hce_i : ⌈quota v HScaled i⌉₊ = hScaled i := hceil_mul i hi_eq
      have hsum_le_Q : (P' : ℚ) + (hScaled i : ℚ) ≤ (HScaled : ℚ) := by
        rw [hP'_Q, hhScaled i, hHScaled, hP_eq_C]
        have hle_Q : (C : ℚ) + (h i : ℚ) ≤ (H : ℚ) := by
          exact_mod_cast (show C + h i ≤ H by omega)
        nlinarith
      have hsum_le : P' + hScaled i ≤ HScaled := by exact_mod_cast hsum_le_Q
      rw [hce_i, hC'_eq_P']
      exact (min_eq_left (by omega)).symm
    · have hi_lt : H - C < ⌈quota v H i⌉₊ := lt_of_not_ge hi_le
      have hi_eq : h i = H - C := hi_def.trans (min_eq_right hi_lt.le)
      have hrem_Q : (HScaled : ℚ) - (C' : ℚ) = (hScaled i : ℚ) := by
        rw [hC'_eq_P', hP'_Q, hhScaled i, hHScaled, hP_eq_C, hi_eq]
        have hcast : ((H - C : ℕ) : ℚ) = (H : ℚ) - (C : ℚ) := by
          rw [Nat.cast_sub hCH]
        rw [hcast]
        ring
      have hrem : HScaled - C' = hScaled i := by
        have hle_rem : C' ≤ HScaled := by
          have hC_le_H_Q : (C' : ℚ) ≤ (HScaled : ℚ) := by
            rw [hC'_eq_P', hP'_Q, hHScaled, hP_eq_C]
            have hleQ : (C : ℚ) ≤ (H : ℚ) := by exact_mod_cast hCH
            nlinarith
          exact_mod_cast hC_le_H_Q
        have hQ : ((HScaled - C' : ℕ) : ℚ) = (hScaled i : ℚ) := by
          rw [Nat.cast_sub hle_rem]
          exact hrem_Q
        exact_mod_cast hQ
      have hi_lt_q : (h i : ℝ) < quota v H i := Nat.lt_ceil.mp (hi_eq ▸ hi_lt)
      have hi_lt_ce : hScaled i < ⌈quota v HScaled i⌉₊ := by
        have hq_eq : quota v HScaled i = (lam : ℝ) * quota v H i :=
          quota_scaled_eq_mul v H HScaled lam hHScaled i
        have hiR : (hScaled i : ℝ) = (lam : ℝ) * (h i : ℝ) := by exact_mod_cast hhScaled i
        have hltR : (hScaled i : ℝ) < (⌈quota v HScaled i⌉₊ : ℝ) := by
          calc
            (hScaled i : ℝ) = (lam : ℝ) * (h i : ℝ) := hiR
            _ < (lam : ℝ) * quota v H i := mul_lt_mul_of_pos_left hi_lt_q hlam0R
            _ = quota v HScaled i := hq_eq.symm
            _ ≤ (⌈quota v HScaled i⌉₊ : ℝ) := Nat.le_ceil _
        exact_mod_cast hltR
      rw [hrem]
      exact (min_eq_right hi_lt_ce.le).symm
  · have hHC : H < C := lt_of_not_ge hCH
    have hP_eq_H : P = H := hP_eq.trans (min_eq_left hHC.le)
    have hsum_h : ∑ j, h j = H := by
      rw [hh]
      exact sum_suqAlloc hn hv H
    have hi_not : i ∉ Finset.univ.filter (· < i) := by simp
    have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
    have hle_sum : h i + P ≤ ∑ j, h j := by
      dsimp only [P]
      rw [← Finset.sum_insert hi_not]
      exact Finset.sum_le_sum_of_subset hsub
    have hi_zero : h i = 0 := by omega
    have hi'_zero : hScaled i = 0 := by
      have hQ : (hScaled i : ℚ) = 0 := by rw [hhScaled i, hi_zero]; simp
      exact_mod_cast hQ
    have hP'_eq_H : P' = HScaled := by
      have hQ : (P' : ℚ) = (HScaled : ℚ) := by rw [hP'_Q, hP_eq_H, hHScaled]
      exact_mod_cast hQ
    have hP'_le_C' : P' ≤ C' := Finset.sum_le_sum fun j _ ↦ hle_ceil j
    have hrem_zero : HScaled - C' = 0 := by omega
    rw [hi'_zero, hrem_zero, min_zero]

/-- The Sequential Upper Quota (SUQ) method is proportional. -/
theorem suqMethod_isProportional : IsProportional suqMethod := by
  rw [isProportional_def]
  exact ⟨suqMethod_isHomogeneous, suqMethod_isWeaklyProportional, suqMethod_isPropConsistent⟩

end Papers.arxiv_2311_06969
