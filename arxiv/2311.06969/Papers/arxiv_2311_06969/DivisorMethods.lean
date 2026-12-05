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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2311_06969.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Proportional Consistency of Divisor Methods

This module formalizes the proportional consistency analysis of divisor apportionment methods from
Jones, McCune, and Wilson, *Proportional Consistency of Apportionment Methods*
(`arXiv:2311.06969v1`), working under standard Lean axioms.

## Main declarations

- `divisorMethod_isPropConsistent_of_ineqs`: general scaling-inequality criterion ensuring a
  divisor method is proportionally consistent.
- `stationaryRule_isPropConsistent`, `hillHuntingtonRule_isPropConsistent`,
  `deanRule_isPropConsistent`: proportional consistency of stationary (`s ∈ [0, 1]`),
  Hill–Huntington, and Dean divisor methods.
- `stationaryRule_isProportional`, `hillHuntingtonRule_isProportional`, `deanRule_isProportional`:
  full Balinski–Young proportionality of stationary, Hill–Huntington, and Dean divisor methods.
- `repairedDivisorCounterRule`, `isRoundingRule_repairedDivisorCounterRule`,
  `not_isPropConsistent_repairedDivisorCounterRule`, `exists_divisorMethod_not_isPropConsistent`:
  explicit valid rounding rule whose divisor method fails proportional consistency.
- `paperDivisorCounterRule`, `isRoundingRule_paperDivisorCounterRule`,
  `paperDivisorCounterRule_not_mem_27`, `paperDivisorCounterRule_mem_27`: disproof of the
  fencepost-shifted variant appearing in the compiled source proof.

## Source correspondence

- Proportional consistency of stationary, Hill–Huntington, and Dean divisor methods: Divisor and
  Quota Methods and Proportional Consistency section.
- Counterexample showing not all divisor methods are proportionally consistent: Divisor and Quota
  Methods and Proportional Consistency section.

## Formalization notes

- In `arXiv:2311.06969v1`, the counterexample rounding rule is defined with `f k = k + 1 / 2` at
  `k ∈ {15, 9, 3}` (`paperDivisorCounterRule`). With those threshold locations, `(15, 9, 3)` is
  not apportioned at `H = 27` for `v = (46 / 3, 25 / 3, 10 / 3)` (`(16, 8, 3)` is apportioned
  instead). Shifting the thresholds by `-1` to `k ∈ {14, 8, 2}` (`repairedDivisorCounterRule`)
  yields the intended allocation `(15, 9, 3)` at `H = 27` and `(11, 5, 2)` at `H = 18`,
  establishing the non-consistency claim.
-/

@[expose] public section

namespace Papers.arxiv_2311_06969

/-! ### General Sufficiency Criterion and Classical Divisor Methods -/

private theorem pos_of_eq_rat_mul {lam : ℚ} (hlam : 0 < lam) {h m : ℕ} (hh : 0 < h)
    (hm : (m : ℚ) = lam * (h : ℚ)) : 0 < m := by
  have hmQ : (0 : ℚ) < (m : ℚ) := by
    rw [hm]
    exact mul_pos hlam (Nat.cast_pos.mpr hh)
  exact_mod_cast hmQ

/-- A divisor method associated with `f : ℕ → ℝ` is proportionally consistent whenever
`f (m - 1) ≤ lam * f (h - 1)` (for `h > 0`) and `lam * f h ≤ f m` hold for all rational
`lam ∈ (0, 1)` and `h, m : ℕ` with `m = lam * h`. -/
theorem divisorMethod_isPropConsistent_of_ineqs {f : ℕ → ℝ}
    (hlo : ∀ lam : ℚ, 0 < lam → lam < 1 →
      ∀ h m : ℕ, 0 < h → (m : ℚ) = lam * (h : ℚ) → f (m - 1) ≤ (lam : ℝ) * f (h - 1))
    (hhi : ∀ lam : ℚ, 0 < lam → lam < 1 →
      ∀ h m : ℕ, (m : ℚ) = lam * (h : ℚ) → (lam : ℝ) * f h ≤ f m) :
    IsPropConsistent (divisorMethod f) := by
  rw [isPropConsistent_def]
  intro n v H h _ _ _ _ hh lam HScaled hScaled hlam0 hlam1 hHScaled hhScaled
  rw [mem_divisorMethod_iff] at hh ⊢
  rcases hh with ⟨hsum, x, hx, hx_lo, hx_hi⟩
  have hlamR_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam0
  refine ⟨?_, x / (lam : ℝ), div_pos hx hlamR_pos, ?_, ?_⟩
  · have hQ : ((∑ i, hScaled i : ℕ) : ℚ) = (HScaled : ℚ) := by
      calc
        ((∑ i, hScaled i : ℕ) : ℚ) = ∑ i, (hScaled i : ℚ) := by push_cast; rfl
        _ = ∑ i, lam * (h i : ℚ) := Finset.sum_congr rfl fun i _ ↦ hhScaled i
        _ = lam * ∑ i, (h i : ℚ) := (Finset.mul_sum _ _ _).symm
        _ = lam * (H : ℚ) := by rw [← hsum]; push_cast; rfl
        _ = (HScaled : ℚ) := hHScaled.symm
    exact_mod_cast hQ
  · intro i hi
    have hi_pos : 0 < h i := by
      by_contra hzero
      have h0 : h i = 0 := Nat.eq_zero_of_not_pos hzero
      have hS0 : (hScaled i : ℚ) = 0 := by rw [hhScaled i, h0]; simp
      have hS0_nat : hScaled i = 0 := by exact_mod_cast hS0
      omega
    have hineq : f (hScaled i - 1) ≤ (lam : ℝ) * f (h i - 1) :=
      hlo lam hlam0 hlam1 (h i) (hScaled i) hi_pos (hhScaled i)
    calc
      x / (lam : ℝ) * f (hScaled i - 1)
          ≤ x / (lam : ℝ) * ((lam : ℝ) * f (h i - 1)) :=
          mul_le_mul_of_nonneg_left hineq (div_pos hx hlamR_pos).le
      _ = x * f (h i - 1) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hlamR_pos.ne']
      _ ≤ v i := hx_lo i hi_pos
  · intro j
    have hineq : (lam : ℝ) * f (h j) ≤ f (hScaled j) :=
      hhi lam hlam0 hlam1 (h j) (hScaled j) (hhScaled j)
    calc
      v j ≤ x * f (h j) := hx_hi j
      _ = x / (lam : ℝ) * ((lam : ℝ) * f (h j)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hlamR_pos.ne']
      _ ≤ x / (lam : ℝ) * f (hScaled j) :=
          mul_le_mul_of_nonneg_left hineq (div_pos hx hlamR_pos).le

private theorem divisorMethod_isPropConsistent_of_real_ineqs {f : ℕ → ℝ}
    (hlo : ∀ lam : ℝ, 0 < lam → lam < 1 →
      ∀ h m : ℕ, 0 < h → 0 < m → (m : ℝ) = lam * (h : ℝ) →
        ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 → ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 →
        f (m - 1) ≤ lam * f (h - 1))
    (hhi : ∀ lam : ℝ, 0 < lam → lam < 1 →
      ∀ h m : ℕ, (m : ℝ) = lam * (h : ℝ) → lam * f h ≤ f m) :
    IsPropConsistent (divisorMethod f) := by
  refine divisorMethod_isPropConsistent_of_ineqs ?_ ?_
  · intro lam hlam0 hlam1 h m hh hm
    have hm_pos : 0 < m := pos_of_eq_rat_mul hlam0 hh hm
    exact hlo (lam : ℝ) (by exact_mod_cast hlam0) (by exact_mod_cast hlam1) h m hh hm_pos
      (by exact_mod_cast hm) (by rw [Nat.cast_sub hm_pos, Nat.cast_one])
      (by rw [Nat.cast_sub hh, Nat.cast_one])
  · intro lam hlam0 hlam1 h m hm
    exact hhi (lam : ℝ) (by exact_mod_cast hlam0) (by exact_mod_cast hlam1) h m
      (by exact_mod_cast hm)

/-- Stationary divisor methods with parameter `s ∈ [0, 1]` are proportionally consistent. -/
theorem stationaryRule_isPropConsistent {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsPropConsistent (divisorMethod (stationaryRule s)) := by
  refine divisorMethod_isPropConsistent_of_real_ineqs ?_ ?_
  · intro lam _ hlam1 h m _ _ hm hcm hch
    rw [stationaryRule_def, stationaryRule_def, hcm, hch, hm]
    nlinarith [hs.2]
  · intro lam _ hlam1 h m hm
    rw [stationaryRule_def, stationaryRule_def, hm]
    nlinarith [hs.1]

/-- The Hill–Huntington divisor method is proportionally consistent. -/
theorem hillHuntingtonRule_isPropConsistent :
    IsPropConsistent (divisorMethod hillHuntingtonRule) := by
  refine divisorMethod_isPropConsistent_of_real_ineqs ?_ ?_
  · intro lam hlam0 hlam1 h m hh _ hm hcm hch
    rw [hillHuntingtonRule_def, hillHuntingtonRule_def, hcm, hch,
      sub_add_cancel, sub_add_cancel, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hnonneg : (0 : ℝ) ≤ ((h : ℝ) - 1) * (h : ℝ) := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      nlinarith
    rw [mul_pow, Real.sq_sqrt hnonneg, hm]
    have hprod : 0 ≤ lam * (1 - lam) * (h : ℝ) :=
      mul_nonneg (mul_nonneg hlam0.le (sub_nonneg.mpr hlam1.le)) (Nat.cast_nonneg h)
    linarith
  · intro lam hlam0 hlam1 h m hm
    rw [hillHuntingtonRule_def, hillHuntingtonRule_def]
    refine Real.le_sqrt_of_sq_le ?_
    have hnonneg : (0 : ℝ) ≤ (h : ℝ) * ((h : ℝ) + 1) := by positivity
    rw [mul_pow, Real.sq_sqrt hnonneg, hm]
    have hprod : 0 ≤ lam * (1 - lam) * (h : ℝ) :=
      mul_nonneg (mul_nonneg hlam0.le (sub_nonneg.mpr hlam1.le)) (Nat.cast_nonneg h)
    linarith

/-- The Dean divisor method is proportionally consistent. -/
theorem deanRule_isPropConsistent : IsPropConsistent (divisorMethod deanRule) := by
  refine divisorMethod_isPropConsistent_of_real_ineqs ?_ ?_
  · intro lam hlam0 hlam1 h m hh hm_pos hm hcm hch
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hden_m : (0 : ℝ) < ((m : ℝ) - 1) + 1 / 2 := by linarith
    have hden_h : (0 : ℝ) < ((h : ℝ) - 1) + 1 / 2 := by linarith
    rw [deanRule_def, deanRule_def, hcm, hch, mul_div_assoc',
      div_le_div_iff₀ hden_m hden_h, hm]
    have h1m : (0 : ℝ) ≤ 1 - lam := by linarith
    have hsq : 0 ≤ (1 / 2 : ℝ) * lam * (1 - lam) * (h : ℝ) ^ 2 := by positivity
    linarith
  · intro lam hlam0 hlam1 h m hm
    have hden_h : (0 : ℝ) < (h : ℝ) + 1 / 2 := by positivity
    have hden_m : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
    rw [deanRule_def, deanRule_def, mul_div_assoc', div_le_div_iff₀ hden_h hden_m, hm]
    have h1m : (0 : ℝ) ≤ 1 - lam := by linarith
    have hsq : 0 ≤ (1 / 2 : ℝ) * lam * (1 - lam) * (h : ℝ) ^ 2 := by positivity
    linarith

/-- Stationary divisor methods with `s ∈ [0, 1]` are proportional. -/
theorem stationaryRule_isProportional {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsProportional (divisorMethod (stationaryRule s)) := by
  rw [isProportional_def]
  exact ⟨divisorMethod_isHomogeneous (stationaryRule s),
    divisorMethod_isWeaklyProportional (isRoundingRule_stationaryRule hs),
    stationaryRule_isPropConsistent hs⟩

/-- The Hill–Huntington divisor method is proportional. -/
theorem hillHuntingtonRule_isProportional :
    IsProportional (divisorMethod hillHuntingtonRule) := by
  rw [isProportional_def]
  exact ⟨divisorMethod_isHomogeneous hillHuntingtonRule,
    divisorMethod_isWeaklyProportional isRoundingRule_hillHuntingtonRule,
    hillHuntingtonRule_isPropConsistent⟩

/-- The Dean divisor method is proportional. -/
theorem deanRule_isProportional : IsProportional (divisorMethod deanRule) := by
  rw [isProportional_def]
  exact ⟨divisorMethod_isHomogeneous deanRule,
    divisorMethod_isWeaklyProportional isRoundingRule_deanRule,
    deanRule_isPropConsistent⟩

/-! ### Counterexample Divisor Rules and Fencepost Disproof -/

private theorem isRoundingRule_of_half_or_one {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, f k = (k : ℝ) + 1 / 2 ∨ f k = (k : ℝ) + 1) : IsRoundingRule f := by
  rw [isRoundingRule_def]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rcases hf k with h | h <;> rw [h] <;> constructor <;> linarith
  · rintro ⟨a, _, _, ha, _⟩
    rcases hf a with h | h <;> rw [h] at ha <;> linarith

private theorem monotone_of_isRoundingRule {f : ℕ → ℝ} (hf : IsRoundingRule f) :
    Monotone f := by
  rw [isRoundingRule_def] at hf
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    exact (hf.1 a).2.trans (h1.trans (hf.1 b).1)

private theorem divisorMethod_eq_singleton_of_bounds {n : ℕ} {f : ℕ → ℝ}
    (hf : IsRoundingRule f) {v : Fin n → ℝ} {H : ℕ} {h₀ : Fin n → ℕ}
    (hh₀ : h₀ ∈ divisorMethod f v H)
    (hcontra : ∀ i j : Fin n, 0 < h₀ j →
      ¬∃ x : ℝ, 0 < x ∧ x * f (h₀ i) ≤ v i ∧ v j ≤ x * f (h₀ j - 1)) :
    divisorMethod f v H = {h₀} := by
  ext h'
  rw [Set.mem_singleton_iff]
  constructor
  · intro hh'
    by_contra hne
    have hsum0 : ∑ i, h₀ i = H := (mem_divisorMethod_iff f v H h₀).mp hh₀ |>.1
    rcases (mem_divisorMethod_iff f v H h').mp hh' with ⟨hsum', x, hx, hx_lo, hx_hi⟩
    have hgt : ∃ i, h₀ i < h' i := by
      by_contra hno
      push Not at hno
      obtain ⟨i, hi⟩ : ∃ i, h' i ≠ h₀ i := Function.ne_iff.mp hne
      have hlt : ∑ k, h' k < ∑ k, h₀ k :=
        Finset.sum_lt_sum (fun k _ ↦ hno k) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hno i) hi⟩
      omega
    have hlt : ∃ j, h' j < h₀ j := by
      by_contra hno
      push Not at hno
      obtain ⟨j, hj⟩ : ∃ j, h' j ≠ h₀ j := Function.ne_iff.mp hne
      have hgt' : ∑ k, h₀ k < ∑ k, h' k :=
        Finset.sum_lt_sum (fun k _ ↦ hno k) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hno j) hj.symm⟩
      omega
    obtain ⟨i, hi⟩ := hgt
    obtain ⟨j, hj⟩ := hlt
    have hf_mono : Monotone f := monotone_of_isRoundingRule hf
    have hi_le : h₀ i ≤ h' i - 1 := by omega
    have hj_le : h' j ≤ h₀ j - 1 := by omega
    have hxi : x * f (h₀ i) ≤ v i := by
      calc
        x * f (h₀ i) ≤ x * f (h' i - 1) := mul_le_mul_of_nonneg_left (hf_mono hi_le) hx.le
        _ ≤ v i := hx_lo i (by omega)
    have hxj : v j ≤ x * f (h₀ j - 1) := by
      calc
        v j ≤ x * f (h' j) := hx_hi j
        _ ≤ x * f (h₀ j - 1) := mul_le_mul_of_nonneg_left (hf_mono hj_le) hx.le
    exact hcontra i j (by omega) ⟨x, hx, hxi, hxj⟩
  · rintro rfl
    exact hh₀

/-- Repaired counterexample rounding rule with `f k = k + 1 / 2` for `k ∈ {14, 8, 2}` and
`f k = k + 1` otherwise. -/
noncomputable def repairedDivisorCounterRule (k : ℕ) : ℝ :=
  if k = 14 ∨ k = 8 ∨ k = 2 then (k : ℝ) + 1 / 2 else (k : ℝ) + 1

theorem repairedDivisorCounterRule_def (k : ℕ) :
    repairedDivisorCounterRule k =
      if k = 14 ∨ k = 8 ∨ k = 2 then (k : ℝ) + 1 / 2 else (k : ℝ) + 1 :=
  rfl

/-- `repairedDivisorCounterRule` is a valid rounding rule. -/
theorem isRoundingRule_repairedDivisorCounterRule :
    IsRoundingRule repairedDivisorCounterRule := by
  refine isRoundingRule_of_half_or_one fun k ↦ ?_
  rw [repairedDivisorCounterRule_def]
  split_ifs <;> simp

/-- For `v = ![46 / 3, 25 / 3, 10 / 3]` and house size `27`, `![15, 9, 3]` lies in the divisor
method of `repairedDivisorCounterRule` (witnessed by divisor `x = 24 / 25`). -/
theorem repairedDivisorCounterRule_mem_27 :
    ![15, 9, 3] ∈ divisorMethod repairedDivisorCounterRule ![46 / 3, 25 / 3, 10 / 3] 27 := by
  rw [mem_divisorMethod_iff]
  refine ⟨by norm_num [Fin.sum_univ_three], 24 / 25, by norm_num, ?_, ?_⟩
  · intro i _
    fin_cases i <;> norm_num [repairedDivisorCounterRule_def]
  · intro j
    fin_cases j <;> norm_num [repairedDivisorCounterRule_def]

/-- For `v = ![46 / 3, 25 / 3, 10 / 3]` and house size `27`, `![15, 9, 3]` is the unique
apportionment under `repairedDivisorCounterRule`. -/
theorem divisorMethod_repairedDivisorCounterRule_27 :
    divisorMethod repairedDivisorCounterRule ![46 / 3, 25 / 3, 10 / 3] 27 = {![15, 9, 3]} := by
  refine divisorMethod_eq_singleton_of_bounds isRoundingRule_repairedDivisorCounterRule
    repairedDivisorCounterRule_mem_27 ?_
  intro i j _ ⟨x, hx, hxi, hxj⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [repairedDivisorCounterRule_def] at hxi hxj <;> linarith

/-- For `v = ![46 / 3, 25 / 3, 10 / 3]` and scaled house size `18`, `![10, 6, 2]` is not
apportioned by `repairedDivisorCounterRule`. -/
theorem repairedDivisorCounterRule_not_mem_18 :
    ![10, 6, 2] ∉ divisorMethod repairedDivisorCounterRule ![46 / 3, 25 / 3, 10 / 3] 18 := by
  rw [mem_divisorMethod_iff]
  rintro ⟨_, x, _, hx_lo, hx_hi⟩
  have h1 : x * repairedDivisorCounterRule 5 ≤ 25 / 3 := by
    simpa using hx_lo 1 (by decide)
  have h0 : 46 / 3 ≤ x * repairedDivisorCounterRule 10 := by
    simpa using hx_hi 0
  norm_num [repairedDivisorCounterRule_def] at h1 h0
  linarith

/-- For `v = ![46 / 3, 25 / 3, 10 / 3]` and house size `18`, `![11, 5, 2]` lies in the divisor
method of `repairedDivisorCounterRule` (witnessed by `x = 139 / 100`). -/
theorem repairedDivisorCounterRule_mem_18 :
    ![11, 5, 2] ∈ divisorMethod repairedDivisorCounterRule ![46 / 3, 25 / 3, 10 / 3] 18 := by
  rw [mem_divisorMethod_iff]
  refine ⟨by norm_num [Fin.sum_univ_three], 139 / 100, by norm_num, ?_, ?_⟩
  · intro i _
    fin_cases i <;> norm_num [repairedDivisorCounterRule_def]
  · intro j
    fin_cases j <;> norm_num [repairedDivisorCounterRule_def]

/-- For `v = ![46 / 3, 25 / 3, 10 / 3]` and house size `18`, `![11, 5, 2]` is the unique
apportionment under `repairedDivisorCounterRule`. -/
theorem divisorMethod_repairedDivisorCounterRule_18 :
    divisorMethod repairedDivisorCounterRule ![46 / 3, 25 / 3, 10 / 3] 18 = {![11, 5, 2]} := by
  refine divisorMethod_eq_singleton_of_bounds isRoundingRule_repairedDivisorCounterRule
    repairedDivisorCounterRule_mem_18 ?_
  intro i j _ ⟨x, hx, hxi, hxj⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [repairedDivisorCounterRule_def] at hxi hxj <;> linarith

/-- The divisor method of `repairedDivisorCounterRule` is not proportionally consistent. -/
theorem not_isPropConsistent_repairedDivisorCounterRule :
    ¬IsPropConsistent (divisorMethod repairedDivisorCounterRule) := by
  intro hpc
  rw [isPropConsistent_def] at hpc
  let v : Fin 3 → ℝ := ![46 / 3, 25 / 3, 10 / 3]
  have hv_pos : ∀ i : Fin 3, 0 < v i := by
    intro i
    fin_cases i <;> norm_num [v]
  have hv_anti : Antitone v := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · norm_num [v]
    · norm_num [v]
    · exact absurd hij (by decide)
    · exact le_rfl
    · norm_num [v]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hscaled_mem :
      ![10, 6, 2] ∈ divisorMethod repairedDivisorCounterRule v 18 := by
    refine hpc v 27 ![15, 9, 3] (by decide) hv_pos hv_anti (by decide)
      repairedDivisorCounterRule_mem_27 (2 / 3) 18 ![10, 6, 2] (by norm_num) (by norm_num)
      (by norm_num) fun i ↦ ?_
    fin_cases i <;> norm_num
  exact repairedDivisorCounterRule_not_mem_18 hscaled_mem

/-- There exists a valid rounding rule whose divisor method is not proportionally consistent. -/
theorem exists_divisorMethod_not_isPropConsistent :
    ∃ f : ℕ → ℝ, IsRoundingRule f ∧ ¬IsPropConsistent (divisorMethod f) :=
  ⟨repairedDivisorCounterRule, isRoundingRule_repairedDivisorCounterRule,
    not_isPropConsistent_repairedDivisorCounterRule⟩

/-- Source-text counterexample rounding rule with `f k = k + 1 / 2` for `k ∈ {15, 9, 3}` and
`f k = k + 1` otherwise. -/
noncomputable def paperDivisorCounterRule (k : ℕ) : ℝ :=
  if k = 15 ∨ k = 9 ∨ k = 3 then (k : ℝ) + 1 / 2 else (k : ℝ) + 1

theorem paperDivisorCounterRule_def (k : ℕ) :
    paperDivisorCounterRule k =
      if k = 15 ∨ k = 9 ∨ k = 3 then (k : ℝ) + 1 / 2 else (k : ℝ) + 1 :=
  rfl

/-- `paperDivisorCounterRule` is a valid rounding rule. -/
theorem isRoundingRule_paperDivisorCounterRule :
    IsRoundingRule paperDivisorCounterRule := by
  refine isRoundingRule_of_half_or_one fun k ↦ ?_
  rw [paperDivisorCounterRule_def]
  split_ifs <;> simp

/-- Under `paperDivisorCounterRule` with `v = ![46 / 3, 25 / 3, 10 / 3]` and `H = 27`, the
allocation `![15, 9, 3]` is not apportioned because `25 / 27 < 92 / 93`. -/
theorem paperDivisorCounterRule_not_mem_27 :
    ![15, 9, 3] ∉ divisorMethod paperDivisorCounterRule ![46 / 3, 25 / 3, 10 / 3] 27 := by
  rw [mem_divisorMethod_iff]
  rintro ⟨_, x, _, hx_lo, hx_hi⟩
  have h1 : x * paperDivisorCounterRule 8 ≤ 25 / 3 := by
    simpa using hx_lo 1 (by decide)
  have h0 : 46 / 3 ≤ x * paperDivisorCounterRule 15 := by
    simpa using hx_hi 0
  norm_num [paperDivisorCounterRule_def] at h1 h0
  linarith

/-- Under `paperDivisorCounterRule` with `v = ![46 / 3, 25 / 3, 10 / 3]` and `H = 27`, the
allocation `![16, 8, 3]` is apportioned instead (witnessed by `x = 97 / 100`). -/
theorem paperDivisorCounterRule_mem_27 :
    ![16, 8, 3] ∈ divisorMethod paperDivisorCounterRule ![46 / 3, 25 / 3, 10 / 3] 27 := by
  rw [mem_divisorMethod_iff]
  refine ⟨by norm_num [Fin.sum_univ_three], 97 / 100, by norm_num, ?_, ?_⟩
  · intro i _
    fin_cases i <;> norm_num [paperDivisorCounterRule_def]
  · intro j
    fin_cases j <;> norm_num [paperDivisorCounterRule_def]

end Papers.arxiv_2311_06969
