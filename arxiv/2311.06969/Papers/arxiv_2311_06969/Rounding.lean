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

public import Papers.arxiv_2311_06969.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding Scaling and Quota-Method Consistency Criteria

This module formalizes the scaling lemmas for floor, ceiling, and nearest-integer rounding,
the quota-integrality equivalence under house-size scaling, the cardinality invariance of lower
and upper quota sets, and the characterization of proportional consistency for quota-satisfying
apportionment methods from Jones, McCune, and Wilson, *Proportional Consistency of Apportionment
Methods* (`arXiv:2311.06969v1`), working under standard Lean axioms.

## Main declarations

- `intFloor_mul_eq_of_intFloor_eq`, `intCeil_mul_eq_of_intCeil_eq`,
  `natFloor_mul_eq_of_natFloor_eq`, `natCeil_mul_eq_of_natCeil_eq`:
  floor and ceiling preservation under scaling by `0 < lam < 1`.
- `round_mul_bounds_add`, `round_mul_bounds_sub`, `round_mul_eq_of_le_inv_add`,
  `round_mul_eq_of_le_inv_sub`, `round_mul_eq_of_round_eq`, and their `nearestSeat` counterparts:
  nearest-integer bounds and exact scaling under the repaired threshold `lam ≤ 1 / (2 * t + 1)`.
- `lemma1_literal_bound_counterexample`: counterexample disproving the uninverted literal
  threshold `lam ≤ 2 * t + 1`.
- `quota_scaled_eq_mul`, `isInt_quota_iff_isInt_scaled`, `fract_quota_eq_zero_iff_scaled`:
  scaling formula for standard quotas and integrality preservation under quota satisfaction.
- `card_upperQuotaSet_scaled_eq`, `card_lowerQuotaSet_scaled_eq`:
  cardinality preservation for upper and lower quota index sets under scaling.
- `lowerQuotaSet_scaled_eq_of_isPropConsistent`, `upperQuotaSet_scaled_eq_of_isPropConsistent`,
  `scaled_eq_singleton_of_quotaSet_eq`, `isPropConsistent_of_quotaSet_eq`:
  necessary and repaired sufficient quota-set criteria for proportional consistency.
- `parityQuotaMethod`, `satisfiesQuota_parityQuotaMethod`,
  `parityQuotaMethod_quotaSet_scaled_eq_of_mem`, `not_isPropConsistent_parityQuotaMethod`:
  counterexample showing the necessity of nonemptiness and universal quota-set invariance over
  `F v HScaled` in the sufficient criterion.

## Source correspondence

- Lemma 1 (`\label{quotarounding}`), items (i)–(iii): Section `Divisor and Quota Methods and
  Proportional Consistency`.
- Lemma 2 (`\label{sqrounding}`) and quota-set cardinality identity: Section `Divisor and Quota
  Methods and Proportional Consistency`.
- Proposition 2 (`\label{quotamethod}`), items (i)–(ii): Section `Divisor and Quota Methods and
  Proportional Consistency`.

## Formalization notes

- In Lemma 1(ii) of `arXiv:2311.06969v1`, the condition `λ ≤ 2t + 1` is a typo for
  `λ ≤ 1 / (2t + 1)` (disproved by `lemma1_literal_bound_counterexample`).
- In Proposition 2(ii) of `arXiv:2311.06969v1`, assuming quota-set invariance only on scaled
  outputs where `F(v, λ H) = λ h` already holds is insufficient for proportional consistency; the
  repaired statement assumes `(F v HScaled).Nonempty` and quota-set equality for every
  `h' ∈ F v HScaled` (disproved in literal form by `parityQuotaMethod`).
-/

@[expose] public section

namespace Papers.arxiv_2311_06969

/-! ### Floor, Ceiling, and Nearest-Integer Scaling -/

/-- Scaling a real number `q` with `⌊q⌋ = k` by `0 < lam < 1` gives `⌊lam * q⌋ = m` whenever
`(m : ℝ) = lam * (k : ℝ)`. -/
theorem intFloor_mul_eq_of_intFloor_eq {lam q : ℝ} {k m : ℤ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hm : (m : ℝ) = lam * (k : ℝ)) (hq : ⌊q⌋ = k) :
    ⌊lam * q⌋ = m := by
  obtain ⟨hk_le, hq_lt⟩ := Int.floor_eq_iff.mp hq
  rw [Int.floor_eq_iff]
  have h1 : (m : ℝ) ≤ lam * q := by
    rw [hm]
    exact mul_le_mul_of_nonneg_left hk_le hlam0.le
  have h2 : lam * q < (m : ℝ) + 1 := by
    have hmul : lam * q < lam * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hq_lt hlam0
    linarith
  exact ⟨h1, h2⟩

/-- Scaling a real number `q` with `⌈q⌉ = k` by `0 < lam < 1` gives `⌈lam * q⌉ = m` whenever
`(m : ℝ) = lam * (k : ℝ)`. -/
theorem intCeil_mul_eq_of_intCeil_eq {lam q : ℝ} {k m : ℤ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hm : (m : ℝ) = lam * (k : ℝ)) (hq : ⌈q⌉ = k) :
    ⌈lam * q⌉ = m := by
  obtain ⟨hk_lt, hq_le⟩ := Int.ceil_eq_iff.mp hq
  rw [Int.ceil_eq_iff]
  have h1 : (m : ℝ) - 1 < lam * q := by
    have hmul : lam * ((k : ℝ) - 1) < lam * q := mul_lt_mul_of_pos_left hk_lt hlam0
    linarith
  have h2 : lam * q ≤ (m : ℝ) := by
    rw [hm]
    exact mul_le_mul_of_nonneg_left hq_le hlam0.le
  exact ⟨h1, h2⟩

/-- Scaling a nonnegative real number `q` with `⌊q⌋₊ = k` by `0 < lam < 1` gives `⌊lam * q⌋₊ = m`
whenever `(m : ℝ) = lam * (k : ℝ)`. -/
theorem natFloor_mul_eq_of_natFloor_eq {lam q : ℝ} {k m : ℕ}
    (hq0 : 0 ≤ q) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hm : (m : ℝ) = lam * (k : ℝ)) (hq : ⌊q⌋₊ = k) :
    ⌊lam * q⌋₊ = m := by
  have hqZ : ⌊q⌋ = (k : ℤ) := by
    rw [← Int.natCast_floor_eq_floor hq0, hq]
  have hmZ : ((m : ℤ) : ℝ) = lam * ((k : ℤ) : ℝ) := by exact_mod_cast hm
  have hres : ⌊lam * q⌋ = (m : ℤ) := intFloor_mul_eq_of_intFloor_eq hlam0 hlam1 hmZ hqZ
  have hmul0 : 0 ≤ lam * q := mul_nonneg hlam0.le hq0
  have hcast : (⌊lam * q⌋₊ : ℤ) = (m : ℤ) := by
    rw [Int.natCast_floor_eq_floor hmul0, hres]
  exact_mod_cast hcast

/-- Scaling a nonnegative real number `q` with `⌈q⌉₊ = k` by `0 < lam < 1` gives `⌈lam * q⌉₊ = m`
whenever `(m : ℝ) = lam * (k : ℝ)`. -/
theorem natCeil_mul_eq_of_natCeil_eq {lam q : ℝ} {k m : ℕ}
    (hq0 : 0 ≤ q) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hm : (m : ℝ) = lam * (k : ℝ)) (hq : ⌈q⌉₊ = k) :
    ⌈lam * q⌉₊ = m := by
  have hqZ : ⌈q⌉ = (k : ℤ) := by
    rw [← Int.natCast_ceil_eq_ceil hq0, hq]
  have hmZ : ((m : ℤ) : ℝ) = lam * ((k : ℤ) : ℝ) := by exact_mod_cast hm
  have hres : ⌈lam * q⌉ = (m : ℤ) := intCeil_mul_eq_of_intCeil_eq hlam0 hlam1 hmZ hqZ
  have hmul0 : 0 ≤ lam * q := mul_nonneg hlam0.le hq0
  have hcast : (⌈lam * q⌉₊ : ℤ) = (m : ℤ) := by
    rw [Int.natCast_ceil_eq_ceil hmul0, hres]
  exact_mod_cast hcast

private theorem le_round_of_sub_half_le {x : ℝ} {z : ℤ} (hx : (z : ℝ) - 1 / 2 ≤ x) :
    z ≤ round x := by
  rw [round_eq, Int.le_floor]
  linarith

private theorem round_le_of_lt_add_half {x : ℝ} {z : ℤ} (hx : x < (z : ℝ) + 1 / 2) :
    round x ≤ z := by
  rw [round_eq, ← Int.lt_add_one_iff, Int.floor_lt]
  push_cast
  linarith

/-- If `round q = k + t` (`t : ℕ`) and `0 < lam < 1` with `(m : ℝ) = lam * (k : ℝ)`, then
`m ≤ round (lam * q) ≤ m + t`. -/
theorem round_mul_bounds_add {lam q : ℝ} {k m : ℤ} {t : ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hm : (m : ℝ) = lam * (k : ℝ))
    (hq : round q = k + (t : ℤ)) :
    m ≤ round (lam * q) ∧ round (lam * q) ≤ m + (t : ℤ) := by
  have hbounds := round_eq_iff.mp hq
  have hlo_q : (k : ℝ) + (t : ℝ) - 1 / 2 ≤ q := by exact_mod_cast hbounds.1
  have hhi_q : q < (k : ℝ) + (t : ℝ) + 1 / 2 := by exact_mod_cast hbounds.2
  have hlo_mul : lam * ((k : ℝ) + (t : ℝ) - 1 / 2) ≤ lam * q :=
    mul_le_mul_of_nonneg_left hlo_q hlam0.le
  have hhi_mul : lam * q < lam * ((k : ℝ) + (t : ℝ) + 1 / 2) :=
    mul_lt_mul_of_pos_left hhi_q hlam0
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hlamt_nonneg : 0 ≤ lam * (t : ℝ) := mul_nonneg hlam0.le ht0
  have hlamt_le : lam * (t : ℝ) ≤ (t : ℝ) := mul_le_of_le_one_left ht0 hlam1.le
  have hlo : (m : ℝ) - 1 / 2 ≤ lam * q := by nlinarith
  have hhi : lam * q < ((m + (t : ℤ) : ℤ) : ℝ) + 1 / 2 := by
    push_cast
    nlinarith
  exact ⟨le_round_of_sub_half_le hlo, round_le_of_lt_add_half hhi⟩

/-- If `round q = k - t` (`t : ℕ`) and `0 < lam < 1` with `(m : ℝ) = lam * (k : ℝ)`, then
`m - t ≤ round (lam * q) ≤ m`. -/
theorem round_mul_bounds_sub {lam q : ℝ} {k m : ℤ} {t : ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hm : (m : ℝ) = lam * (k : ℝ))
    (hq : round q = k - (t : ℤ)) :
    m - (t : ℤ) ≤ round (lam * q) ∧ round (lam * q) ≤ m := by
  have hbounds := round_eq_iff.mp hq
  have hlo_q : (k : ℝ) - (t : ℝ) - 1 / 2 ≤ q := by exact_mod_cast hbounds.1
  have hhi_q : q < (k : ℝ) - (t : ℝ) + 1 / 2 := by exact_mod_cast hbounds.2
  have hlo_mul : lam * ((k : ℝ) - (t : ℝ) - 1 / 2) ≤ lam * q :=
    mul_le_mul_of_nonneg_left hlo_q hlam0.le
  have hhi_mul : lam * q < lam * ((k : ℝ) - (t : ℝ) + 1 / 2) :=
    mul_lt_mul_of_pos_left hhi_q hlam0
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hlamt_nonneg : 0 ≤ lam * (t : ℝ) := mul_nonneg hlam0.le ht0
  have hlamt_le : lam * (t : ℝ) ≤ (t : ℝ) := mul_le_of_le_one_left ht0 hlam1.le
  have hlo : ((m - (t : ℤ) : ℤ) : ℝ) - 1 / 2 ≤ lam * q := by
    push_cast
    nlinarith
  have hhi : lam * q < (m : ℝ) + 1 / 2 := by nlinarith
  exact ⟨le_round_of_sub_half_le hlo, round_le_of_lt_add_half hhi⟩

/-- Under `round q = k + t` (`t : ℕ`), `0 < lam < 1`, `(m : ℝ) = lam * (k : ℝ)`, and
`lam ≤ 1 / (2 * t + 1)`, we have `round (lam * q) = m`. -/
theorem round_mul_eq_of_le_inv_add {lam q : ℝ} {k m : ℤ} {t : ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hm : (m : ℝ) = lam * (k : ℝ))
    (hq : round q = k + (t : ℤ)) (ht : lam ≤ 1 / (2 * (t : ℝ) + 1)) :
    round (lam * q) = m := by
  have hlo := (round_mul_bounds_add hlam0 hlam1 hm hq).1
  have hbounds := round_eq_iff.mp hq
  have hhi_q : q < (k : ℝ) + (t : ℝ) + 1 / 2 := by exact_mod_cast hbounds.2
  have hhi_mul : lam * q < lam * ((k : ℝ) + (t : ℝ) + 1 / 2) :=
    mul_lt_mul_of_pos_left hhi_q hlam0
  have hden : (0 : ℝ) < 2 * (t : ℝ) + 1 := by positivity
  have hmul_le : lam * (2 * (t : ℝ) + 1) ≤ 1 := (le_div_iff₀ hden).mp ht
  have hhalf : lam * ((t : ℝ) + 1 / 2) ≤ 1 / 2 := by linarith
  have hhi : lam * q < (m : ℝ) + 1 / 2 := by linarith
  exact le_antisymm (round_le_of_lt_add_half hhi) hlo

/-- Under `round q = k - t` (`t : ℕ`), `0 < lam < 1`, `(m : ℝ) = lam * (k : ℝ)`, and
`lam ≤ 1 / (2 * t + 1)`, we have `round (lam * q) = m`. -/
theorem round_mul_eq_of_le_inv_sub {lam q : ℝ} {k m : ℤ} {t : ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hm : (m : ℝ) = lam * (k : ℝ))
    (hq : round q = k - (t : ℤ)) (ht : lam ≤ 1 / (2 * (t : ℝ) + 1)) :
    round (lam * q) = m := by
  have hhi := (round_mul_bounds_sub hlam0 hlam1 hm hq).2
  have hbounds := round_eq_iff.mp hq
  have hlo_q : (k : ℝ) - (t : ℝ) - 1 / 2 ≤ q := by exact_mod_cast hbounds.1
  have hlo_mul : lam * ((k : ℝ) - (t : ℝ) - 1 / 2) ≤ lam * q :=
    mul_le_mul_of_nonneg_left hlo_q hlam0.le
  have hden : (0 : ℝ) < 2 * (t : ℝ) + 1 := by positivity
  have hmul_le : lam * (2 * (t : ℝ) + 1) ≤ 1 := (le_div_iff₀ hden).mp ht
  have hhalf : lam * ((t : ℝ) + 1 / 2) ≤ 1 / 2 := by linarith
  have hlo : (m : ℝ) - 1 / 2 ≤ lam * q := by linarith
  exact le_antisymm hhi (le_round_of_sub_half_le hlo)

/-- Exact nearest-integer scaling: if `round q = k`, `0 < lam < 1`, and `(m : ℝ) = lam * (k : ℝ)`,
then `round (lam * q) = m`. -/
theorem round_mul_eq_of_round_eq {lam q : ℝ} {k m : ℤ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hm : (m : ℝ) = lam * (k : ℝ)) (hq : round q = k) :
    round (lam * q) = m := by
  have hq0 : round q = k + ((0 : ℕ) : ℤ) := by simpa using hq
  have ht0 : lam ≤ 1 / (2 * ((0 : ℕ) : ℝ) + 1) := by norm_num; exact hlam1.le
  exact round_mul_eq_of_le_inv_add hlam0 hlam1 hm hq0 ht0

/-- Natural-number nearest-integer bounds for upward perturbations: if `0 ≤ q`,
`nearestSeat q = k + t`, `0 < lam < 1`, and `(m : ℝ) = lam * (k : ℝ)`, then
`m ≤ nearestSeat (lam * q) ≤ m + t`. -/
theorem nearestSeat_mul_bounds_add {lam q : ℝ} {k m t : ℕ}
    (hq0 : 0 ≤ q) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hm : (m : ℝ) = lam * (k : ℝ)) (hq : nearestSeat q = k + t) :
    m ≤ nearestSeat (lam * q) ∧ nearestSeat (lam * q) ≤ m + t := by
  have hqZ : round q = (k : ℤ) + (t : ℤ) := by
    rw [← natCast_nearestSeat_eq_round hq0, hq]
    push_cast
    rfl
  have hmZ : ((m : ℤ) : ℝ) = lam * ((k : ℤ) : ℝ) := by exact_mod_cast hm
  have hres := round_mul_bounds_add hlam0 hlam1 hmZ hqZ
  have hmul0 : 0 ≤ lam * q := mul_nonneg hlam0.le hq0
  rw [← natCast_nearestSeat_eq_round hmul0] at hres
  exact ⟨by exact_mod_cast hres.1, by exact_mod_cast hres.2⟩

/-- Natural-number nearest-integer bounds for downward perturbations: if `0 ≤ q`,
`nearestSeat q = k - t`, `0 < lam < 1`, and `(m : ℝ) = lam * (k : ℝ)`, then
`m - t ≤ nearestSeat (lam * q) ≤ m`. -/
theorem nearestSeat_mul_bounds_sub {lam q : ℝ} {k m t : ℕ}
    (hq0 : 0 ≤ q) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hm : (m : ℝ) = lam * (k : ℝ)) (hq : nearestSeat q = k - t) :
    m - t ≤ nearestSeat (lam * q) ∧ nearestSeat (lam * q) ≤ m := by
  have hmul0 : 0 ≤ lam * q := mul_nonneg hlam0.le hq0
  by_cases htk : t ≤ k
  · have hqZ : round q = (k : ℤ) - (t : ℤ) := by
      rw [← natCast_nearestSeat_eq_round hq0, hq, Int.ofNat_sub htk]
    have hmZ : ((m : ℤ) : ℝ) = lam * ((k : ℤ) : ℝ) := by exact_mod_cast hm
    have hres := round_mul_bounds_sub hlam0 hlam1 hmZ hqZ
    rw [← natCast_nearestSeat_eq_round hmul0] at hres
    refine ⟨?_, by exact_mod_cast hres.2⟩
    by_cases htm : t ≤ m
    · have hle : ((m - t : ℕ) : ℤ) ≤ (nearestSeat (lam * q) : ℤ) := by
        rw [Int.ofNat_sub htm]
        exact hres.1
      exact_mod_cast hle
    · have hzero : m - t = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge htm)
      rw [hzero]
      exact Nat.zero_le _
  · have hzero_kt : k - t = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge htk)
    have hq_lt : q < 1 / 2 := nearestSeat_eq_zero.mp (hq.trans hzero_kt)
    have hmul_lt : lam * q < 1 / 2 := by nlinarith
    have hns0 : nearestSeat (lam * q) = 0 := nearestSeat_eq_zero.mpr hmul_lt
    have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by
      rw [hm]
      exact mul_le_of_le_one_left (Nat.cast_nonneg k) hlam1.le
    have hm_lt_t : m < t := by
      have hm_le_nat : m ≤ k := by exact_mod_cast hm_le_k
      omega
    rw [hns0, Nat.sub_eq_zero_of_le hm_lt_t.le]
    exact ⟨le_rfl, Nat.zero_le m⟩

/-- Under `0 ≤ q`, `nearestSeat q = k + t`, `0 < lam < 1`, `(m : ℝ) = lam * (k : ℝ)`, and
`lam ≤ 1 / (2 * t + 1)`, we have `nearestSeat (lam * q) = m`. -/
theorem nearestSeat_mul_eq_of_le_inv_add {lam q : ℝ} {k m t : ℕ}
    (hq0 : 0 ≤ q) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hm : (m : ℝ) = lam * (k : ℝ)) (hq : nearestSeat q = k + t)
    (ht : lam ≤ 1 / (2 * (t : ℝ) + 1)) :
    nearestSeat (lam * q) = m := by
  have hqZ : round q = (k : ℤ) + (t : ℤ) := by
    rw [← natCast_nearestSeat_eq_round hq0, hq]
    push_cast
    rfl
  have hmZ : ((m : ℤ) : ℝ) = lam * ((k : ℤ) : ℝ) := by exact_mod_cast hm
  have hres := round_mul_eq_of_le_inv_add hlam0 hlam1 hmZ hqZ ht
  have hmul0 : 0 ≤ lam * q := mul_nonneg hlam0.le hq0
  have hcast : (nearestSeat (lam * q) : ℤ) = (m : ℤ) := by
    rw [natCast_nearestSeat_eq_round hmul0, hres]
  exact_mod_cast hcast

/-- Under `0 ≤ q`, `nearestSeat q = k - t`, `0 < lam < 1`, `(m : ℝ) = lam * (k : ℝ)`, and
`lam ≤ 1 / (2 * t + 1)`, we have `nearestSeat (lam * q) = m`. -/
theorem nearestSeat_mul_eq_of_le_inv_sub {lam q : ℝ} {k m t : ℕ}
    (hq0 : 0 ≤ q) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hm : (m : ℝ) = lam * (k : ℝ)) (hq : nearestSeat q = k - t)
    (ht : lam ≤ 1 / (2 * (t : ℝ) + 1)) :
    nearestSeat (lam * q) = m := by
  have hmul0 : 0 ≤ lam * q := mul_nonneg hlam0.le hq0
  by_cases htk : t ≤ k
  · have hqZ : round q = (k : ℤ) - (t : ℤ) := by
      rw [← natCast_nearestSeat_eq_round hq0, hq, Int.ofNat_sub htk]
    have hmZ : ((m : ℤ) : ℝ) = lam * ((k : ℤ) : ℝ) := by exact_mod_cast hm
    have hres := round_mul_eq_of_le_inv_sub hlam0 hlam1 hmZ hqZ ht
    have hcast : (nearestSeat (lam * q) : ℤ) = (m : ℤ) := by
      rw [natCast_nearestSeat_eq_round hmul0, hres]
    exact_mod_cast hcast
  · have hzero_kt : k - t = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge htk)
    have hq_lt : q < 1 / 2 := nearestSeat_eq_zero.mp (hq.trans hzero_kt)
    have hmul_lt : lam * q < 1 / 2 := by nlinarith
    have hns0 : nearestSeat (lam * q) = 0 := nearestSeat_eq_zero.mpr hmul_lt
    have hm_zero : m = 0 := by
      by_contra hm0
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        exact_mod_cast hm_pos
      have hk_pos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hden : (0 : ℝ) < 2 * (t : ℝ) + 1 := by positivity
      have hle_div : (m : ℝ) ≤ (k : ℝ) / (2 * (t : ℝ) + 1) := by
        rw [hm]
        calc
          lam * (k : ℝ) ≤ (1 / (2 * (t : ℝ) + 1)) * (k : ℝ) := mul_le_mul_of_nonneg_right ht hk_pos
          _ = (k : ℝ) / (2 * (t : ℝ) + 1) := by ring
      have h2t : 2 * (t : ℝ) + 1 ≤ (k : ℝ) := by
        have h1 : 1 ≤ (k : ℝ) / (2 * (t : ℝ) + 1) := hm1.trans hle_div
        rwa [one_le_div hden] at h1
      have htk_nat : t ≤ k := by
        have ht_le_k : (t : ℝ) ≤ (k : ℝ) := by linarith
        exact_mod_cast ht_le_k
      exact htk htk_nat
    rw [hns0, hm_zero]

/-- Exact `nearestSeat` scaling: if `0 ≤ q`, `nearestSeat q = k`, `0 < lam < 1`, and
`(m : ℝ) = lam * (k : ℝ)`, then `nearestSeat (lam * q) = m`. -/
theorem nearestSeat_mul_eq_of_nearestSeat_eq {lam q : ℝ} {k m : ℕ}
    (hq0 : 0 ≤ q) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hm : (m : ℝ) = lam * (k : ℝ)) (hq : nearestSeat q = k) :
    nearestSeat (lam * q) = m := by
  have hq0' : nearestSeat q = k + 0 := by simpa using hq
  have ht0 : lam ≤ 1 / (2 * ((0 : ℕ) : ℝ) + 1) := by norm_num; exact hlam1.le
  exact nearestSeat_mul_eq_of_le_inv_add hq0 hlam0 hlam1 hm hq0' ht0

/-- Disproof of the literal upper bound `lam ≤ 2 * t + 1` in the upward nearest-integer scaling
criterion, witnessed by `q = 3`, `k = 2`, `m = 1`, `t = 1`, `lam = 1 / 2`. -/
theorem lemma1_literal_bound_counterexample :
    ∃ (q : ℝ) (k m : ℤ) (t : ℕ) (lam : ℚ),
      0 < lam ∧ lam < 1 ∧ 0 < k ∧ 0 < m ∧ 0 < t ∧
      (lam : ℝ) * (k : ℝ) = (m : ℝ) ∧ round q = k + (t : ℤ) ∧
      (lam : ℝ) ≤ 2 * (t : ℝ) + 1 ∧ round ((lam : ℝ) * q) ≠ m := by
  refine ⟨3, 2, 1, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, by norm_num, ?_⟩
  · have h3 : (3 : ℝ) = ((2 + ((1 : ℕ) : ℤ) : ℤ) : ℝ) := by norm_num
    rw [h3, round_intCast]
  · have hmul : ((1 / 2 : ℚ) : ℝ) * (3 : ℝ) = (3 / 2 : ℝ) := by norm_num
    rw [hmul, round_eq]
    have hfl : ⌊(3 / 2 : ℝ) + 1 / 2⌋ = 2 := by
      have h2 : (3 / 2 : ℝ) + 1 / 2 = ((2 : ℤ) : ℝ) := by norm_num
      rw [h2, Int.floor_intCast]
    rw [hfl]
    norm_num

/-! ### Quota Scaling, Integrality Preservation, and Quota-Set Cardinality -/

/-- Scaling the house size by a rational factor `lam` scales every state's standard quota by
`(lam : ℝ)`. -/
theorem quota_scaled_eq_mul {n : ℕ} (v : Fin n → ℝ) (H HScaled : ℕ) (lam : ℚ)
    (hH : (HScaled : ℚ) = lam * (H : ℚ)) (i : Fin n) :
    quota v HScaled i = (lam : ℝ) * quota v H i := by
  have hHR : (HScaled : ℝ) = (lam : ℝ) * (H : ℝ) := by exact_mod_cast hH
  rw [quota_def, quota_def, hHR, mul_assoc]

private theorem quota_scaled_eq_mul_real {n : ℕ} (v : Fin n → ℝ) (H HScaled : ℕ) (lam : ℝ)
    (hH : (HScaled : ℝ) = lam * (H : ℝ)) (i : Fin n) :
    quota v HScaled i = lam * quota v H i := by
  rw [quota_def, quota_def, hH, mul_assoc]

private theorem fract_eq_zero_iff_exists_nat {x : ℝ} (hx : 0 ≤ x) :
    Int.fract x = 0 ↔ ∃ m : ℕ, x = (m : ℝ) := by
  constructor
  · intro hfr
    refine ⟨⌊x⌋₊, ?_⟩
    have hx_eq : x = (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
    have hfl : (⌊x⌋₊ : ℝ) = (⌊x⌋ : ℝ) := by
      rw [← Int.natCast_floor_eq_floor hx, Int.cast_natCast]
    linarith
  · rintro ⟨m, rfl⟩
    exact Int.fract_natCast m

/-- Under quota satisfaction for `h`, a state's quota is a natural number before scaling if and
only if it is a natural number after scaling by `0 < lam < 1`. -/
theorem isInt_quota_iff_isInt_scaled {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℝ} {i : Fin n}
    (hh : SatisfiesQuotaAlloc v H h) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℝ) = lam * (H : ℝ)) (hh_i : (hScaled i : ℝ) = lam * (h i : ℝ)) :
    (∃ m : ℕ, quota v H i = (m : ℝ)) ↔ (∃ m' : ℕ, quota v HScaled i = (m' : ℝ)) := by
  have hq_scaled : quota v HScaled i = lam * quota v H i :=
    quota_scaled_eq_mul_real v H HScaled lam hH i
  by_cases hneg : quota v H i < 0
  · have hneg' : quota v HScaled i < 0 := by
      rw [hq_scaled]
      exact mul_neg_of_pos_of_neg hlam0 hneg
    constructor
    · rintro ⟨m, hm⟩
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · rintro ⟨m', hm'⟩
      linarith [Nat.cast_nonneg (α := ℝ) m']
  · have hq0 : 0 ≤ quota v H i := le_of_not_gt hneg
    have hq0' : 0 ≤ quota v HScaled i := by
      rw [hq_scaled]
      exact mul_nonneg hlam0.le hq0
    constructor
    · rintro ⟨m, hm⟩
      have hm_eq : h i = m := by
        rcases (satisfiesQuotaAlloc_def v H h).mp hh i with hfl | hce
        · rw [hfl, hm, Nat.floor_natCast]
        · rw [hce, hm, Nat.ceil_natCast]
      refine ⟨hScaled i, ?_⟩
      rw [hq_scaled, hm, ← hm_eq, hh_i]
    · rintro ⟨m', hm'⟩
      by_contra hnot
      have hnot_floor : quota v H i ≠ (⌊quota v H i⌋₊ : ℝ) := fun heq ↦ hnot ⟨⌊quota v H i⌋₊, heq⟩
      have hnot_ceil : quota v H i ≠ (⌈quota v H i⌉₊ : ℝ) := fun heq ↦ hnot ⟨⌈quota v H i⌉₊, heq⟩
      rcases (satisfiesQuotaAlloc_def v H h).mp hh i with hfl | hce
      · have hlo : (h i : ℝ) < quota v H i := by
          have hle : (⌊quota v H i⌋₊ : ℝ) ≤ quota v H i := Nat.floor_le hq0
          rw [← hfl] at hle
          exact lt_of_le_of_ne hle (by rw [hfl]; exact hnot_floor.symm)
        have hhi : quota v H i < (h i : ℝ) + 1 := by
          rw [hfl]
          exact Nat.lt_floor_add_one (quota v H i)
        have hlo' : (hScaled i : ℝ) < quota v HScaled i := by
          rw [hq_scaled, hh_i]
          exact mul_lt_mul_of_pos_left hlo hlam0
        have hhi' : quota v HScaled i < (hScaled i : ℝ) + 1 := by
          rw [hq_scaled]
          have hmul : lam * quota v H i < lam * ((h i : ℝ) + 1) := mul_lt_mul_of_pos_left hhi hlam0
          linarith
        have hlt1 : hScaled i < m' := by
          have hR : (hScaled i : ℝ) < (m' : ℝ) := hlo'.trans_eq hm'
          exact_mod_cast hR
        have hlt2 : m' < hScaled i + 1 := by
          have hR : (m' : ℝ) < ((hScaled i + 1 : ℕ) : ℝ) := by
            push_cast
            exact hm'.symm.trans_lt hhi'
          exact_mod_cast hR
        omega
      · have hhi : quota v H i < (h i : ℝ) := by
          have hle : quota v H i ≤ (⌈quota v H i⌉₊ : ℝ) := Nat.le_ceil (quota v H i)
          rw [← hce] at hle
          exact lt_of_le_of_ne hle (by rw [hce]; exact hnot_ceil)
        have hlo : (h i : ℝ) - 1 < quota v H i := by
          have hgt : ⌈quota v H i⌉₊ < quota v H i + 1 := Nat.ceil_lt_add_one hq0
          rw [← hce] at hgt
          linarith
        have hhi' : quota v HScaled i < (hScaled i : ℝ) := by
          rw [hq_scaled, hh_i]
          exact mul_lt_mul_of_pos_left hhi hlam0
        have hlo' : (hScaled i : ℝ) - 1 < quota v HScaled i := by
          rw [hq_scaled]
          have hmul : lam * ((h i : ℝ) - 1) < lam * quota v H i := mul_lt_mul_of_pos_left hlo hlam0
          linarith
        have hlt1 : m' < hScaled i := by
          have hR : (m' : ℝ) < (hScaled i : ℝ) := hm'.symm.trans_lt hhi'
          exact_mod_cast hR
        have hlt2 : hScaled i - 1 < m' := by
          have hhi_pos : (0 : ℝ) < (hScaled i : ℝ) := by
            have h1 : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
            linarith [hm'.symm.trans_lt hhi', hlo']
          have hScaled_pos : 1 ≤ hScaled i := by
            have hn0 : hScaled i ≠ 0 := by
              intro hz
              rw [hz, Nat.cast_zero] at hhi_pos
              exact lt_irrefl _ hhi_pos
            omega
          have hR : ((hScaled i - 1 : ℕ) : ℝ) < (m' : ℝ) := by
            have hsub : ((hScaled i - 1 : ℕ) : ℝ) = (hScaled i : ℝ) - 1 := by
              rw [Nat.cast_sub hScaled_pos, Nat.cast_one]
            rw [hsub]
            exact hlo'.trans_eq hm'
          exact_mod_cast hR
        omega

/-- For nonnegative quotas under quota satisfaction for `h`, `Int.fract (quota v H i) = 0` holds
if and only if `Int.fract (quota v HScaled i) = 0`. -/
theorem fract_quota_eq_zero_iff_scaled {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℝ} {i : Fin n}
    (hq0 : 0 ≤ quota v H i) (hh : SatisfiesQuotaAlloc v H h)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℝ) = lam * (H : ℝ)) (hh_i : (hScaled i : ℝ) = lam * (h i : ℝ)) :
    Int.fract (quota v H i) = 0 ↔ Int.fract (quota v HScaled i) = 0 := by
  have hq0' : 0 ≤ quota v HScaled i := by
    rw [quota_scaled_eq_mul_real v H HScaled lam hH i]
    exact mul_nonneg hlam0.le hq0
  rw [fract_eq_zero_iff_exists_nat hq0, fract_eq_zero_iff_exists_nat hq0']
  exact isInt_quota_iff_isInt_scaled hh hlam0 hlam1 hH hh_i

private theorem lowerQuotaSet_subset_scaled {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ)) (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    lowerQuotaSet v H h ⊆ lowerQuotaSet v HScaled hScaled := by
  intro i hi
  rw [mem_lowerQuotaSet_iff] at hi ⊢
  have hlam0R : 0 < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hqi_eq : quota v HScaled i = (lam : ℝ) * quota v H i :=
    quota_scaled_eq_mul v H HScaled lam hH i
  have hhi_eq : (hScaled i : ℝ) = (lam : ℝ) * (h i : ℝ) := by exact_mod_cast hh_eq i
  rw [hqi_eq]
  exact (natFloor_mul_eq_of_natFloor_eq (quota_nonneg hv H i) hlam0R hlam1R hhi_eq hi.symm).symm

private theorem upperQuotaSet_subset_scaled {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hh : SatisfiesQuotaAlloc v H h) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ)) (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    upperQuotaSet v H h ⊆ upperQuotaSet v HScaled hScaled := by
  intro i hi
  obtain ⟨hne, hceil⟩ := (mem_upperQuotaSet_iff v H h i).mp hi
  have hlam0R : 0 < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hHR : (HScaled : ℝ) = (lam : ℝ) * (H : ℝ) := by exact_mod_cast hH
  have hqi_eq : quota v HScaled i = (lam : ℝ) * quota v H i :=
    quota_scaled_eq_mul v H HScaled lam hH i
  have hhi_eq : (hScaled i : ℝ) = (lam : ℝ) * (h i : ℝ) := by exact_mod_cast hh_eq i
  have hceil' : hScaled i = ⌈quota v HScaled i⌉₊ := by
    rw [hqi_eq]
    exact (natCeil_mul_eq_of_natCeil_eq (quota_nonneg hv H i) hlam0R hlam1R hhi_eq hceil.symm).symm
  have hnot_int : ¬ ∃ m : ℕ, quota v H i = (m : ℝ) := by
    rintro ⟨m, hm⟩
    apply hne
    rw [hceil, hm, Nat.ceil_natCast, Nat.floor_natCast]
  have hnot_int' : ¬ ∃ m' : ℕ, quota v HScaled i = (m' : ℝ) :=
    fun hex ↦ hnot_int ((isInt_quota_iff_isInt_scaled hh hlam0R hlam1R hHR hhi_eq).mpr hex)
  have hne' : hScaled i ≠ ⌊quota v HScaled i⌋₊ := by
    intro hfl
    have hq_nonneg : 0 ≤ quota v HScaled i := quota_nonneg hv HScaled i
    have hfl_le : (⌊quota v HScaled i⌋₊ : ℝ) ≤ quota v HScaled i := Nat.floor_le hq_nonneg
    have hle_ce : quota v HScaled i ≤ (⌈quota v HScaled i⌉₊ : ℝ) := Nat.le_ceil _
    rw [← hfl] at hfl_le
    rw [← hceil'] at hle_ce
    exact hnot_int' ⟨hScaled i, le_antisymm hle_ce hfl_le⟩
  exact (mem_upperQuotaSet_iff v HScaled hScaled i).mpr ⟨hne', hceil'⟩

private theorem satisfiesQuotaAlloc_scaled {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hh : SatisfiesQuotaAlloc v H h) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ)) (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    SatisfiesQuotaAlloc v HScaled hScaled := by
  rw [satisfiesQuotaAlloc_def]
  intro i
  have hlam0R : 0 < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hqi_eq : quota v HScaled i = (lam : ℝ) * quota v H i :=
    quota_scaled_eq_mul v H HScaled lam hH i
  have hhi_eq : (hScaled i : ℝ) = (lam : ℝ) * (h i : ℝ) := by exact_mod_cast hh_eq i
  rcases (satisfiesQuotaAlloc_def v H h).mp hh i with hfl | hce
  · left
    rw [hqi_eq]
    exact (natFloor_mul_eq_of_natFloor_eq (quota_nonneg hv H i) hlam0R hlam1R hhi_eq hfl.symm).symm
  · right
    rw [hqi_eq]
    exact (natCeil_mul_eq_of_natCeil_eq (quota_nonneg hv H i) hlam0R hlam1R hhi_eq hce.symm).symm

private theorem upperQuotaSet_scaled_self_eq {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i) (hh : SatisfiesQuotaAlloc v H h) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ)) (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    upperQuotaSet v HScaled hScaled = upperQuotaSet v H h := by
  have hU_sub : upperQuotaSet v H h ⊆ upperQuotaSet v HScaled hScaled :=
    upperQuotaSet_subset_scaled hv hh hlam0 hlam1 hH hh_eq
  have hL_sub : lowerQuotaSet v H h ⊆ lowerQuotaSet v HScaled hScaled :=
    lowerQuotaSet_subset_scaled hv hlam0 hlam1 hH hh_eq
  have huniv : lowerQuotaSet v H h ∪ upperQuotaSet v H h = Finset.univ :=
    union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hh
  have hdisj : Disjoint (lowerQuotaSet v HScaled hScaled) (upperQuotaSet v HScaled hScaled) :=
    disjoint_lowerQuotaSet_upperQuotaSet v HScaled hScaled
  ext i
  constructor
  · intro hiU'
    have hi_univ : i ∈ lowerQuotaSet v H h ∪ upperQuotaSet v H h := by rw [huniv]; simp
    rcases Finset.mem_union.mp hi_univ with hiL | hiU
    · exfalso
      exact Finset.disjoint_left.mp hdisj (hL_sub hiL) hiU'
    · exact hiU
  · intro hiU
    exact hU_sub hiU

/-- Scaling a quota-satisfying allocation `h` (with total `H`) by `0 < lam < 1` preserves the
number of states strictly receiving their upper quota for any quota-satisfying allocation `h'` of
`HScaled`. -/
theorem card_upperQuotaSet_scaled_eq {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled h' : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i)
    (hsum : ∑ i, h i = H)
    (hh : SatisfiesQuotaAlloc v H h) (hh' : SatisfiesQuotaAlloc v HScaled h')
    (hsum' : ∑ i, h' i = HScaled)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ)) (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    (upperQuotaSet v HScaled h').card = (upperQuotaSet v H h).card := by
  have hSatScaled : SatisfiesQuotaAlloc v HScaled hScaled :=
    satisfiesQuotaAlloc_scaled hv hh hlam0 hlam1 hH hh_eq
  have hsumScaled : ∑ i, hScaled i = HScaled := by
    have hQ : ((∑ i, hScaled i : ℕ) : ℚ) = (HScaled : ℚ) := by
      calc
        ((∑ i, hScaled i : ℕ) : ℚ) = ∑ i, (hScaled i : ℚ) := by push_cast; rfl
        _ = ∑ i, lam * (h i : ℚ) := Finset.sum_congr rfl fun i _ ↦ hh_eq i
        _ = lam * ∑ i, (h i : ℚ) := (Finset.mul_sum Finset.univ _ lam).symm
        _ = lam * (H : ℚ) := by rw [← Nat.cast_sum, hsum]
        _ = (HScaled : ℚ) := hH.symm
    exact_mod_cast hQ
  have hcard1 := sum_add_card_upperQuotaSet_of_satisfiesQuota hSatScaled
  have hcard2 := sum_add_card_upperQuotaSet_of_satisfiesQuota hh'
  rw [hsumScaled] at hcard1
  rw [hsum'] at hcard2
  have hcard_eq : (upperQuotaSet v HScaled h').card = (upperQuotaSet v HScaled hScaled).card := by
    omega
  rw [hcard_eq, upperQuotaSet_scaled_self_eq hv hh hlam0 hlam1 hH hh_eq]

/-- Scaling a quota-satisfying allocation `h` (with total `H`) by `0 < lam < 1` preserves the
number of states receiving their lower quota for any quota-satisfying allocation `h'` of
`HScaled`. -/
theorem card_lowerQuotaSet_scaled_eq {n : ℕ} {v : Fin n → ℝ} {H HScaled : ℕ}
    {h hScaled h' : Fin n → ℕ} {lam : ℚ}
    (hv : ∀ i, 0 < v i)
    (hsum : ∑ i, h i = H)
    (hh : SatisfiesQuotaAlloc v H h) (hh' : SatisfiesQuotaAlloc v HScaled h')
    (hsum' : ∑ i, h' i = HScaled)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH : (HScaled : ℚ) = lam * (H : ℚ)) (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    (lowerQuotaSet v HScaled h').card = (lowerQuotaSet v H h).card := by
  have huniv1 := union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hh
  have huniv2 := union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hh'
  have hdisj1 := disjoint_lowerQuotaSet_upperQuotaSet v H h
  have hdisj2 := disjoint_lowerQuotaSet_upperQuotaSet v HScaled h'
  have hsum_card1 : (lowerQuotaSet v H h).card + (upperQuotaSet v H h).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj1, huniv1, Finset.card_fin]
  have hsum_card2 :
      (lowerQuotaSet v HScaled h').card + (upperQuotaSet v HScaled h').card = n := by
    rw [← Finset.card_union_of_disjoint hdisj2, huniv2, Finset.card_fin]
  have hupper := card_upperQuotaSet_scaled_eq hv hsum hh hh' hsum' hlam0 hlam1 hH hh_eq
  omega

/-! ### Proportional Consistency Criteria for Quota Methods -/

private theorem scaled_house_pos {H HScaled : ℕ} {lam : ℚ}
    (hH : 0 < H) (hlam0 : 0 < lam) (hH_eq : (HScaled : ℚ) = lam * (H : ℚ)) :
    0 < HScaled := by
  have hq : (0 : ℚ) < (HScaled : ℚ) := by
    rw [hH_eq]
    exact mul_pos hlam0 (Nat.cast_pos.mpr hH)
  exact_mod_cast hq

/-- For any quota-satisfying, proportionally consistent method `F`, scaling an allocation preserves
the lower quota index set. -/
theorem lowerQuotaSet_scaled_eq_of_isPropConsistent (F : ApportionmentMethod)
    (hF : SatisfiesQuota F) (hProp : IsPropConsistent F)
    {n : ℕ} {v : Fin n → ℝ} {H : ℕ} {h : Fin n → ℕ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hanti : Antitone v) (hH : 0 < H) (hh : h ∈ F v H)
    {lam : ℚ} {HScaled : ℕ} {hScaled : Fin n → ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH_eq : (HScaled : ℚ) = lam * (H : ℚ))
    (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    lowerQuotaSet v HScaled hScaled = lowerQuotaSet v H h := by
  have hSat : SatisfiesQuotaAlloc v H h :=
    (satisfiesQuota_def F).mp hF v H hn hv hanti hH h hh
  have hhScaled : hScaled ∈ F v HScaled :=
    (isPropConsistent_def F).mp hProp v H h hn hv hanti hH hh lam HScaled hScaled hlam0 hlam1
      hH_eq hh_eq
  have hHScaled_pos : 0 < HScaled := scaled_house_pos hH hlam0 hH_eq
  have hSatScaled : SatisfiesQuotaAlloc v HScaled hScaled :=
    (satisfiesQuota_def F).mp hF v HScaled hn hv hanti hHScaled_pos hScaled hhScaled
  have hL_sub : lowerQuotaSet v H h ⊆ lowerQuotaSet v HScaled hScaled :=
    lowerQuotaSet_subset_scaled hv hlam0 hlam1 hH_eq hh_eq
  have hU_sub : upperQuotaSet v H h ⊆ upperQuotaSet v HScaled hScaled :=
    upperQuotaSet_subset_scaled hv hSat hlam0 hlam1 hH_eq hh_eq
  have huniv' : lowerQuotaSet v HScaled hScaled ∪ upperQuotaSet v HScaled hScaled = Finset.univ :=
    union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hSatScaled
  have hdisj : Disjoint (lowerQuotaSet v H h) (upperQuotaSet v H h) :=
    disjoint_lowerQuotaSet_upperQuotaSet v H h
  have hdisj' : Disjoint (lowerQuotaSet v HScaled hScaled) (upperQuotaSet v HScaled hScaled) :=
    disjoint_lowerQuotaSet_upperQuotaSet v HScaled hScaled
  have hcard_le : (lowerQuotaSet v HScaled hScaled).card ≤ (lowerQuotaSet v H h).card := by
    have huniv : lowerQuotaSet v H h ∪ upperQuotaSet v H h = Finset.univ :=
      union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hSat
    have hc1 : (lowerQuotaSet v H h).card + (upperQuotaSet v H h).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_fin]
    have hc2 : (lowerQuotaSet v HScaled hScaled).card +
        (upperQuotaSet v HScaled hScaled).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj', huniv', Finset.card_fin]
    have hU_le : (upperQuotaSet v H h).card ≤ (upperQuotaSet v HScaled hScaled).card :=
      Finset.card_le_card hU_sub
    omega
  exact (Finset.eq_of_subset_of_card_le hL_sub hcard_le).symm

/-- For any quota-satisfying, proportionally consistent method `F`, scaling an allocation preserves
the upper quota index set. -/
theorem upperQuotaSet_scaled_eq_of_isPropConsistent (F : ApportionmentMethod)
    (hF : SatisfiesQuota F) (hProp : IsPropConsistent F)
    {n : ℕ} {v : Fin n → ℝ} {H : ℕ} {h : Fin n → ℕ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hanti : Antitone v) (hH : 0 < H) (hh : h ∈ F v H)
    {lam : ℚ} {HScaled : ℕ} {hScaled : Fin n → ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH_eq : (HScaled : ℚ) = lam * (H : ℚ))
    (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) :
    upperQuotaSet v HScaled hScaled = upperQuotaSet v H h := by
  have hSat : SatisfiesQuotaAlloc v H h :=
    (satisfiesQuota_def F).mp hF v H hn hv hanti hH h hh
  have hhScaled : hScaled ∈ F v HScaled :=
    (isPropConsistent_def F).mp hProp v H h hn hv hanti hH hh lam HScaled hScaled hlam0 hlam1
      hH_eq hh_eq
  have hHScaled_pos : 0 < HScaled := scaled_house_pos hH hlam0 hH_eq
  have hSatScaled : SatisfiesQuotaAlloc v HScaled hScaled :=
    (satisfiesQuota_def F).mp hF v HScaled hn hv hanti hHScaled_pos hScaled hhScaled
  have hL_eq : lowerQuotaSet v HScaled hScaled = lowerQuotaSet v H h :=
    lowerQuotaSet_scaled_eq_of_isPropConsistent F hF hProp hn hv hanti hH hh hlam0 hlam1
      hH_eq hh_eq
  have huniv : lowerQuotaSet v H h ∪ upperQuotaSet v H h = Finset.univ :=
    union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hSat
  have huniv' : lowerQuotaSet v HScaled hScaled ∪ upperQuotaSet v HScaled hScaled = Finset.univ :=
    union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hSatScaled
  have hdisj : Disjoint (lowerQuotaSet v H h) (upperQuotaSet v H h) :=
    disjoint_lowerQuotaSet_upperQuotaSet v H h
  have hdisj' : Disjoint (lowerQuotaSet v HScaled hScaled) (upperQuotaSet v HScaled hScaled) :=
    disjoint_lowerQuotaSet_upperQuotaSet v HScaled hScaled
  ext i
  have hi_u : i ∈ lowerQuotaSet v H h ∪ upperQuotaSet v H h := by rw [huniv]; simp
  have hi_u' : i ∈ lowerQuotaSet v HScaled hScaled ∪ upperQuotaSet v HScaled hScaled := by
    rw [huniv']; simp
  rw [hL_eq] at hi_u' hdisj'
  constructor
  · intro hiU'
    rcases Finset.mem_union.mp hi_u with hiL | hiU
    · exfalso; exact Finset.disjoint_left.mp hdisj' hiL hiU'
    · exact hiU
  · intro hiU
    rcases Finset.mem_union.mp hi_u' with hiL | hiU'
    · exfalso; exact Finset.disjoint_left.mp hdisj hiL hiU
    · exact hiU'

/-- Under quota satisfaction, if `F v HScaled` is nonempty and every `h' ∈ F v HScaled` shares
the lower and upper quota sets of `h ∈ F v H`, then `F v HScaled = {hScaled}`. -/
theorem scaled_eq_singleton_of_quotaSet_eq (F : ApportionmentMethod)
    (hF : SatisfiesQuota F)
    {n : ℕ} {v : Fin n → ℝ} {H : ℕ} {h : Fin n → ℕ}
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hanti : Antitone v) (hH : 0 < H) (hh : h ∈ F v H)
    {lam : ℚ} {HScaled : ℕ} {hScaled : Fin n → ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hH_eq : (HScaled : ℚ) = lam * (H : ℚ))
    (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ))
    (hne : (F v HScaled).Nonempty)
    (hsets : ∀ h' ∈ F v HScaled,
      lowerQuotaSet v HScaled h' = lowerQuotaSet v H h ∧
        upperQuotaSet v HScaled h' = upperQuotaSet v H h) :
    F v HScaled = {hScaled} := by
  have hSat : SatisfiesQuotaAlloc v H h :=
    (satisfiesQuota_def F).mp hF v H hn hv hanti hH h hh
  have hlam0R : 0 < (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have huniq : ∀ h' ∈ F v HScaled, h' = hScaled := by
    intro h' hh'
    obtain ⟨hL_eq, hU_eq⟩ := hsets h' hh'
    ext i
    have hqi_eq : quota v HScaled i = (lam : ℝ) * quota v H i :=
      quota_scaled_eq_mul v H HScaled lam hH_eq i
    have hhi_eq : (hScaled i : ℝ) = (lam : ℝ) * (h i : ℝ) := by exact_mod_cast hh_eq i
    rcases (satisfiesQuotaAlloc_def v H h).mp hSat i with hfl | hce
    · have hiL : i ∈ lowerQuotaSet v H h := (mem_lowerQuotaSet_iff v H h i).mpr hfl
      have hiL' : i ∈ lowerQuotaSet v HScaled h' := hL_eq ▸ hiL
      have h'fl : h' i = ⌊quota v HScaled i⌋₊ := (mem_lowerQuotaSet_iff v HScaled h' i).mp hiL'
      rw [h'fl, hqi_eq]
      exact natFloor_mul_eq_of_natFloor_eq (quota_nonneg hv H i) hlam0R hlam1R hhi_eq hfl.symm
    · by_cases heq_fl : h i = ⌊quota v H i⌋₊
      · have hiL : i ∈ lowerQuotaSet v H h := (mem_lowerQuotaSet_iff v H h i).mpr heq_fl
        have hiL' : i ∈ lowerQuotaSet v HScaled h' := hL_eq ▸ hiL
        have h'fl : h' i = ⌊quota v HScaled i⌋₊ := (mem_lowerQuotaSet_iff v HScaled h' i).mp hiL'
        rw [h'fl, hqi_eq]
        exact natFloor_mul_eq_of_natFloor_eq (quota_nonneg hv H i) hlam0R hlam1R hhi_eq heq_fl.symm
      · have hiU : i ∈ upperQuotaSet v H h := (mem_upperQuotaSet_iff v H h i).mpr ⟨heq_fl, hce⟩
        have hiU' : i ∈ upperQuotaSet v HScaled h' := hU_eq ▸ hiU
        have h'ce : h' i = ⌈quota v HScaled i⌉₊ :=
          ((mem_upperQuotaSet_iff v HScaled h' i).mp hiU').2
        rw [h'ce, hqi_eq]
        exact natCeil_mul_eq_of_natCeil_eq (quota_nonneg hv H i) hlam0R hlam1R hhi_eq hce.symm
  ext h'
  constructor
  · intro hh'
    exact Set.mem_singleton_iff.mpr (huniq h' hh')
  · intro hh'
    rw [Set.mem_singleton_iff.mp hh']
    obtain ⟨h0, hh0⟩ := hne
    rwa [← huniq h0 hh0]

/-- Repaired sufficient condition for proportional consistency of a quota-satisfying method `F`:
if `F v HScaled` is nonempty and every `h' ∈ F v HScaled` matches the lower and upper quota sets
of `h ∈ F v H`, then `F` is proportionally consistent. -/
theorem isPropConsistent_of_quotaSet_eq (F : ApportionmentMethod)
    (hF : SatisfiesQuota F)
    (hcond :
      ∀ {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ),
        0 < n → (∀ i, 0 < v i) → Antitone v → 0 < H → h ∈ F v H →
        ∀ (lam : ℚ) (HScaled : ℕ) (hScaled : Fin n → ℕ),
          0 < lam → lam < 1 →
          (HScaled : ℚ) = lam * (H : ℚ) →
          (∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) →
          (F v HScaled).Nonempty ∧
            ∀ h' ∈ F v HScaled,
              lowerQuotaSet v HScaled h' = lowerQuotaSet v H h ∧
                upperQuotaSet v HScaled h' = upperQuotaSet v H h) :
    IsPropConsistent F := by
  rw [isPropConsistent_def]
  intro n v H h hn hv hanti hH hh lam HScaled hScaled hlam0 hlam1 hH_eq hh_eq
  obtain ⟨hne, hsets⟩ :=
    hcond v H h hn hv hanti hH hh lam HScaled hScaled hlam0 hlam1 hH_eq hh_eq
  have heq : F v HScaled = {hScaled} :=
    scaled_eq_singleton_of_quotaSet_eq F hF hn hv hanti hH hh hlam0 hlam1 hH_eq hh_eq hne hsets
  rw [heq]
  exact Set.mem_singleton hScaled

/-! ### Counterexample to the Unrepaired Sufficient Criterion -/

/-- Apportionment method choosing `larMethod` when `H` is divisible by `3` and `smlMethod`
otherwise, used to test the sufficient quota-set criterion for proportional consistency. -/
noncomputable def parityQuotaMethod : ApportionmentMethod :=
  fun v H ↦ if H % 3 = 0 then larMethod v H else smlMethod v H

theorem parityQuotaMethod_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) :
    parityQuotaMethod v H = if H % 3 = 0 then larMethod v H else smlMethod v H :=
  rfl

@[simp, grind =]
theorem mem_parityQuotaMethod_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    h ∈ parityQuotaMethod v H ↔
      if H % 3 = 0 then h ∈ larMethod v H else h ∈ smlMethod v H := by
  rw [parityQuotaMethod_def]
  split_ifs <;> rfl

/-- `parityQuotaMethod` satisfies quota on all valid inputs. -/
theorem satisfiesQuota_parityQuotaMethod : SatisfiesQuota parityQuotaMethod := by
  rw [satisfiesQuota_def]
  intro n v H _ _ _ _ h hh
  rw [mem_parityQuotaMethod_iff] at hh
  split_ifs at hh
  · exact ((mem_larMethod_iff v H h).mp hh).2.1
  · exact ((mem_smlMethod_iff v H h).mp hh).2.1

private theorem parityQuotaMethod_sum_eq {n : ℕ} {v : Fin n → ℝ} {H : ℕ} {h : Fin n → ℕ}
    (hh : h ∈ parityQuotaMethod v H) : ∑ i, h i = H := by
  rw [mem_parityQuotaMethod_iff] at hh
  split_ifs at hh
  · exact ((mem_larMethod_iff v H h).mp hh).1
  · exact ((mem_smlMethod_iff v H h).mp hh).1

/-- Whenever a scaled allocation `hScaled` belongs to `parityQuotaMethod v HScaled`, its lower
and upper quota sets agree with those of `h ∈ parityQuotaMethod v H`. -/
theorem parityQuotaMethod_quotaSet_scaled_eq_of_mem {n : ℕ} (v : Fin n → ℝ) (H : ℕ)
    (h : Fin n → ℕ) (hn : 0 < n) (hv : ∀ i, 0 < v i) (hanti : Antitone v) (hH : 0 < H)
    (hh : h ∈ parityQuotaMethod v H) (lam : ℚ) (HScaled : ℕ) (hScaled : Fin n → ℕ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hH_eq : (HScaled : ℚ) = lam * (H : ℚ))
    (hh_eq : ∀ i, (hScaled i : ℚ) = lam * (h i : ℚ))
    (hhScaled : hScaled ∈ parityQuotaMethod v HScaled) :
    lowerQuotaSet v HScaled hScaled = lowerQuotaSet v H h ∧
      upperQuotaSet v HScaled hScaled = upperQuotaSet v H h := by
  have hSat : SatisfiesQuotaAlloc v H h :=
    (satisfiesQuota_def parityQuotaMethod).mp satisfiesQuota_parityQuotaMethod
      v H hn hv hanti hH h hh
  have hHScaled_pos : 0 < HScaled := scaled_house_pos hH hlam0 hH_eq
  have hSatScaled : SatisfiesQuotaAlloc v HScaled hScaled :=
    (satisfiesQuota_def parityQuotaMethod).mp satisfiesQuota_parityQuotaMethod
      v HScaled hn hv hanti hHScaled_pos hScaled hhScaled
  have hsum : ∑ i, h i = H := parityQuotaMethod_sum_eq hh
  have hsumScaled : ∑ i, hScaled i = HScaled := parityQuotaMethod_sum_eq hhScaled
  have hL_sub : lowerQuotaSet v H h ⊆ lowerQuotaSet v HScaled hScaled :=
    lowerQuotaSet_subset_scaled hv hlam0 hlam1 hH_eq hh_eq
  have hcardL : (lowerQuotaSet v HScaled hScaled).card = (lowerQuotaSet v H h).card :=
    card_lowerQuotaSet_scaled_eq hv hsum hSat hSatScaled hsumScaled hlam0 hlam1 hH_eq hh_eq
  exact ⟨(Finset.eq_of_subset_of_card_le hL_sub hcardL.le).symm,
    upperQuotaSet_scaled_self_eq hv hSat hlam0 hlam1 hH_eq hh_eq⟩

/-- `parityQuotaMethod` is not proportionally consistent, witnessed by `v = ![10, 7, 3]`,
`H = 6`, `h = ![3, 3, 0]`, `lam = 1 / 3`, `HScaled = 2`, `hScaled = ![1, 1, 0]`. -/
theorem not_isPropConsistent_parityQuotaMethod : ¬ IsPropConsistent parityQuotaMethod := by
  intro hProp
  let v : Fin 3 → ℝ := ![10, 7, 3]
  let h : Fin 3 → ℕ := ![3, 3, 0]
  let hScaled : Fin 3 → ℕ := ![1, 1, 0]
  have hn : 0 < (3 : ℕ) := by norm_num
  have hv : ∀ i : Fin 3, 0 < v i := by
    intro i
    fin_cases i <;> norm_num [v]
  have hanti : Antitone v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;> norm_num at hij ⊢
  have htot : totalPop v = 20 := by
    rw [totalPop_def, Fin.sum_univ_three]
    norm_num [v]
  have hq6_0 : quota v 6 0 = 3 := by rw [quota_def, popProp_def, htot]; norm_num [v]
  have hq6_1 : quota v 6 1 = 21 / 10 := by rw [quota_def, popProp_def, htot]; norm_num [v]
  have hq6_2 : quota v 6 2 = 9 / 10 := by rw [quota_def, popProp_def, htot]; norm_num [v]
  have hfl6_0 : ⌊quota v 6 0⌋₊ = 3 := by rw [hq6_0]; norm_num
  have hfl6_1 : ⌊quota v 6 1⌋₊ = 2 := by
    rw [hq6_1, Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfl6_2 : ⌊quota v 6 2⌋₊ = 0 := by
    rw [hq6_2, Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hce6_1 : ⌈quota v 6 1⌉₊ = 3 := by
    rw [hq6_1, Nat.ceil_eq_iff (by norm_num)]; constructor <;> norm_num
  have hh_mem : h ∈ parityQuotaMethod v 6 := by
    rw [mem_parityQuotaMethod_iff, ite_eq_left (by decide), mem_larMethod_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]; norm_num [h]
    · rw [satisfiesQuotaAlloc_def]
      intro i
      fin_cases i
      · left; change h 0 = ⌊quota v 6 0⌋₊; rw [hfl6_0]; norm_num [h]
      · right; change h 1 = ⌈quota v 6 1⌉₊; rw [hce6_1]; norm_num [h]
      · left; change h 2 = ⌊quota v 6 2⌋₊; rw [hfl6_2]; norm_num [h]
    · intro i j hi hfr hj
      fin_cases j
      · exfalso; change h 0 ≠ ⌊quota v 6 0⌋₊ at hj; apply hj; rw [hfl6_0]; norm_num [h]
      · fin_cases i
        · exfalso; change Int.fract (quota v 6 0) ≠ 0 at hfr; apply hfr; rw [hq6_0]; norm_num
        · exfalso
          change h 1 = ⌊quota v 6 1⌋₊ at hi
          have h1 : h 1 = 3 := by norm_num [h]
          rw [h1, hfl6_1] at hi; norm_num at hi
        · change v 2 ≤ v 1; norm_num [v]
      · exfalso; change h 2 ≠ ⌊quota v 6 2⌋₊ at hj; apply hj; rw [hfl6_2]; norm_num [h]
  have hmem_scaled : hScaled ∈ parityQuotaMethod v 2 :=
    (isPropConsistent_def parityQuotaMethod).mp hProp v 6 h hn hv hanti (by norm_num) hh_mem
      (1 / 3) 2 hScaled (by norm_num) (by norm_num) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num [h, hScaled])
  rw [mem_parityQuotaMethod_iff, ite_eq_right (by decide), mem_smlMethod_iff] at hmem_scaled
  have hq2_1 : quota v 2 1 = 7 / 10 := by rw [quota_def, popProp_def, htot]; norm_num [v]
  have hq2_2 : quota v 2 2 = 3 / 10 := by rw [quota_def, popProp_def, htot]; norm_num [v]
  have hfl2_1 : ⌊quota v 2 1⌋₊ = 0 := by
    rw [hq2_1, Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfl2_2 : ⌊quota v 2 2⌋₊ = 0 := by
    rw [hq2_2, Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num
  have hfr2_2 : Int.fract (quota v 2 2) ≠ 0 := by
    rw [hq2_2, Int.fract_eq_self.mpr (by constructor <;> norm_num)]
    norm_num
  have hle_v : v 1 ≤ v 2 :=
    hmem_scaled.2.2 2 1 (by rw [hfl2_2]; norm_num [hScaled]) hfr2_2
      (by rw [hfl2_1]; norm_num [hScaled])
  norm_num [v] at hle_v

end Papers.arxiv_2311_06969
