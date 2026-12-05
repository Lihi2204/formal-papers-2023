module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjiao Li, Guanghui Lan, "A simple
   uniformly optimal method without line search for convex optimization", arXiv:2310.10082,
   https://arxiv.org/abs/2310.10082, DOI: https://doi.org/10.1007/s10107-025-02250-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# AC-FGM Stepsize Schedules and Lower Bounds

Domain-agnostic stepsize schedules, admissibility verifications, and lower bounds for AC-FGM
with an arbitrary nonnegative local smoothness sequence `L : ℕ → ℝ` (`∀ t, 1 ≤ t → 0 ≤ L t`).

## Main declarations

* `minDiv`, `runningMaxLip`, `one_sub_sqrt_six_div_three_pos`,
  `one_sub_sqrt_six_div_three_lt_one`, `four_thirds_le_two_mul_one_sub_sq`.
* Fixed-`τ`: `acfgmFixedTau`, `acfgmFixedEta`, `eq_acfgmFixedEta_of_rec`, `acfgmFixedEta_pos`,
  `acfgmFixedEta_cond1`, `acfgmFixedEta_cond4`, `acfgmFixedEta_lower_bound`,
  `acfgmFixed_prod_lower_bound`, `acfgmFixed_sum_lower_bound`,
  `acfgmFixed_sum_uniform_lower_bound`.
* Adaptive-`τ`: `acfgmAdaptivePair`, `acfgmAdaptiveEta`, `acfgmAdaptiveTau`,
  `eq_acfgmAdaptive_of_rec`, `acfgmAdaptiveEta_pos`, `acfgmAdaptiveTau_pos`,
  `acfgmAdaptiveEta_cond1`, `acfgmAdaptiveEta_cond4`, `acfgmAdaptiveTau_step_le_half`,
  `acfgmAdaptiveTau_le_half`, `acfgmAdaptiveTau_ratio_ge`, `acfgmAdaptiveTau_ge`,
  `acfgmAdaptiveEta_lower_bound`, `acfgmAdaptive_prod_lower_bound`,
  `acfgmAdaptive_prod_one_eq`, `acfgmAdaptive_sum_lower_bound`,
  `acfgmAdaptive_sum_uniform_lower_bound`, `acfgmAdaptive_quad_denom_ge`,
  `acfgmAdaptiveTau_one_alpha_eq_fixed`, `acfgmAdaptiveEta_one_alpha_eq_fixed`.

## Source correspondence

* `arxiv_20240816.tex` (`arXiv:2310.10082`):
  - Convention `a / 0 = +∞` for `a > 0` (`line 381`) — `minDiv`.
  - Corollary 1 (`\label{main_corollary_1}`, `lines 727-770`) —
    `acfgmFixedTau`, `acfgmFixedEta`, `acfgmFixedEta_lower_bound`,
    `acfgmFixed_prod_lower_bound`, `acfgmFixed_sum_lower_bound`.
  - Corollary 2 (`\label{main_corollary_2}`, `lines 855-998`) —
    `acfgmAdaptivePair`, `acfgmAdaptiveEta`, `acfgmAdaptiveTau`,
    `acfgmAdaptiveTau_le_half`, `acfgmAdaptiveTau_ratio_ge`,
    `acfgmAdaptiveEta_lower_bound`, `acfgmAdaptive_prod_lower_bound`,
    `acfgmAdaptive_sum_lower_bound`, `acfgmAdaptive_sum_uniform_lower_bound`,
    `acfgmAdaptiveTau_one_alpha_eq_fixed`, `acfgmAdaptiveEta_one_alpha_eq_fixed`.

## Formalization Notes

In Corollary 2, the lower bound
`(α k + 4 - 2 α)(α k + 3 - 2 α) / (24 \hat L_k) ≤ (τ_k + 1) η_{k+1}` uses `τ_k ≥ 1 + α (k - 2) / 2`
and therefore holds for `k ≥ 2` (`acfgmAdaptive_prod_lower_bound`); at `k = 1`, `τ₁ = 0` gives
`(τ₁ + 1) η₂ = 1 / (4 \hat L₁)` (`acfgmAdaptive_prod_one_eq`), which is strictly smaller than
`(4 - α)(3 - α) / (24 \hat L₁)` whenever `α ∈ [0, 1)`.
-/

@[expose] public section
noncomputable section
open Finset
namespace Papers.arxiv_2310_10082

/-! ### Safe positive-infinity-aware `minDiv` -/

/-- Minimum of `a` and `b / c` under the convention `b / 0 = +∞` (equals `a` when `c = 0`). -/
def minDiv (a b c : ℝ) : ℝ := if c = 0 then a else min a (b / c)
/-- Definitional unfolding lemma for `minDiv`. -/
theorem minDiv_def (a b c : ℝ) : minDiv a b c = if c = 0 then a else min a (b / c) := rfl
@[simp, grind =] theorem minDiv_zero (a b : ℝ) : minDiv a b 0 = a := by simp [minDiv_def]
/-- When `c ≠ 0`, `minDiv a b c` equals `min a (b / c)`. -/
theorem minDiv_of_ne_zero {a b c : ℝ} (hc : c ≠ 0) : minDiv a b c = min a (b / c) := by
  simp [minDiv_def, hc]
/-- `minDiv a b c` is always at most its left argument `a`. -/
theorem minDiv_le_left (a b c : ℝ) : minDiv a b c ≤ a := by
  by_cases hc : c = 0 <;> simp [minDiv_def, hc]
/-- When `c > 0`, `minDiv a b c` is at most `b / c`. -/
theorem minDiv_le_div_of_pos (a b : ℝ) {c : ℝ} (hc : 0 < c) : minDiv a b c ≤ b / c := by
  rw [minDiv_of_ne_zero hc.ne']; exact min_le_right _ _

/-- For nonnegative `b` and `c`, multiplying `minDiv a b c` by `c` is at most `b`. -/
theorem mul_minDiv_le (a : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) : c * minDiv a b c ≤ b := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa using hb
  · exact (mul_le_mul_of_nonneg_left (minDiv_le_div_of_pos a b hcpos) hc).trans_eq
      (mul_div_cancel₀ b hcpos.ne')

/-- Positivity of `minDiv a b c` when `a > 0`, `b > 0`, and `c ≥ 0`. -/
theorem minDiv_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) : 0 < minDiv a b c := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simpa using ha
  · rw [minDiv_of_ne_zero hcpos.ne']; exact lt_min ha (div_pos hb hcpos)

/-- Lower bound characterization of `minDiv a b c` for `b ≥ 0`, `c ≥ 0`. -/
theorem le_minDiv_iff {x a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    x ≤ minDiv a b c ↔ x ≤ a ∧ c * x ≤ b := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [hb]
  · rw [minDiv_of_ne_zero hcpos.ne', le_min_iff, le_div_iff₀' hcpos]

/-- Monotonicity of `minDiv`: increasing in `a` and `b` and decreasing in `c ≥ 0`. -/
theorem minDiv_mono {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂)
    (hc₂ : 0 ≤ c₂) (hc : c₂ ≤ c₁) : minDiv a₁ b₁ c₁ ≤ minDiv a₂ b₂ c₂ := by
  rw [le_minDiv_iff (hb₁.trans hb) hc₂]
  refine ⟨(minDiv_le_left a₁ b₁ c₁).trans ha, ?_⟩
  rcases eq_or_lt_of_le hc₂ with rfl | hc₂pos
  · simpa using hb₁.trans hb
  · have hc₁pos : 0 < c₁ := lt_of_lt_of_le hc₂pos hc
    exact ((mul_le_mul_of_nonneg_left (minDiv_le_div_of_pos a₁ b₁ hc₁pos) hc₂).trans
      (mul_le_mul_of_nonneg_right hc (div_nonneg hb₁ hc₁pos.le))).trans
      ((mul_div_cancel₀ b₁ hc₁pos.ne').le.trans hb)

private lemma minDiv_inv_four_eq {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    minDiv (1 / (4 * u)) 1 (4 * v) = 1 / (4 * max u v) := by
  rcases eq_or_lt_of_le hv with rfl | hvpos
  · rw [mul_zero, minDiv_zero, max_eq_left hu.le]
  · rw [minDiv_of_ne_zero (by positivity : 4 * v ≠ 0)]
    rcases le_total u v with hle | hle
    · rw [max_eq_right hle]
      exact min_eq_right (one_div_le_one_div_of_le (by positivity) (by linarith))
    · rw [max_eq_left hle]
      exact min_eq_left (one_div_le_one_div_of_le (by positivity) (by linarith))

/-- Closed-form rewrite of `min {(1 - β) η₁, 1 / (4 L₁)}`. -/
theorem minDiv_eq_inv_four_max {η₁ β L₁ : ℝ} (hη₁ : 0 < η₁) (hβ : β < 1) (hL₁ : 0 ≤ L₁) :
    minDiv ((1 - β) * η₁) 1 (4 * L₁) = 1 / (4 * max (1 / (4 * (1 - β) * η₁)) L₁) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  rw [show (1 - β) * η₁ = 1 / (4 * (1 / (4 * (1 - β) * η₁))) by field_simp,
    minDiv_inv_four_eq (by positivity) hL₁]

/-! ### Running maximum Lipschitz estimate -/

/-- Running maximum smoothness estimate `\hat L_t = max {1 / (4 (1 - β) η₁), L₁, ..., L_t}`. -/
def runningMaxLip (β η₁ : ℝ) (L : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 / (4 * (1 - β) * η₁)
  | t + 1 => max (runningMaxLip β η₁ L t) (L (t + 1))
/-- Definitional unfolding lemma for `runningMaxLip`. -/
theorem runningMaxLip_def (β η₁ : ℝ) (L : ℕ → ℝ) (t : ℕ) :
    runningMaxLip β η₁ L t = match t with
      | 0 => 1 / (4 * (1 - β) * η₁)
      | n + 1 => max (runningMaxLip β η₁ L n) (L (n + 1)) := by cases t <;> rfl
@[simp, grind =] theorem runningMaxLip_zero (β η₁ : ℝ) (L : ℕ → ℝ) :
    runningMaxLip β η₁ L 0 = 1 / (4 * (1 - β) * η₁) := rfl
@[simp, grind =] theorem runningMaxLip_succ (β η₁ : ℝ) (L : ℕ → ℝ) (t : ℕ) :
    runningMaxLip β η₁ L (t + 1) = max (runningMaxLip β η₁ L t) (L (t + 1)) := rfl
/-- `runningMaxLip β η₁ L` is monotone in the iteration index. -/
theorem runningMaxLip_mono (β η₁ : ℝ) (L : ℕ → ℝ) : Monotone (runningMaxLip β η₁ L) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
/-- The base value `1 / (4 (1 - β) η₁)` is at most `runningMaxLip β η₁ L t` for all `t`. -/
theorem base_le_runningMaxLip (β η₁ : ℝ) (L : ℕ → ℝ) (t : ℕ) :
    1 / (4 * (1 - β) * η₁) ≤ runningMaxLip β η₁ L t := runningMaxLip_mono β η₁ L (Nat.zero_le t)
/-- `runningMaxLip β η₁ L t` is strictly positive whenever `β < 1` and `η₁ > 0`. -/
theorem runningMaxLip_pos {β η₁ : ℝ} (hβ : β < 1) (hη₁ : 0 < η₁) (L : ℕ → ℝ) (t : ℕ) :
    0 < runningMaxLip β η₁ L t := by
  have : 0 < 1 - β := sub_pos.mpr hβ
  exact lt_of_lt_of_le (by positivity) (base_le_runningMaxLip β η₁ L t)
/-- Every local smoothness value `L s` with `1 ≤ s ≤ t` is at most `runningMaxLip β η₁ L t`. -/
theorem le_runningMaxLip_of_le (β η₁ : ℝ) (L : ℕ → ℝ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    L s ≤ runningMaxLip β η₁ L t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hs)
  exact (le_max_right _ _).trans (runningMaxLip_mono β η₁ L hst)
/-- Upper bound on `runningMaxLip β η₁ L t` from bounds on the base term and `L 1, ..., L t`. -/
theorem runningMaxLip_le_of_forall_le {β η₁ M : ℝ} {L : ℕ → ℝ} {t : ℕ}
    (hbase : 1 / (4 * (1 - β) * η₁) ≤ M) (hL : ∀ s, 1 ≤ s → s ≤ t → L s ≤ M) :
    runningMaxLip β η₁ L t ≤ M := by
  induction t with
  | zero => simpa using hbase
  | succ n ih =>
    exact max_le (ih fun s hs hsn ↦ hL s hs (Nat.le_succ_of_le hsn))
      (hL (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) le_rfl)

/-! ### Momentum parameter threshold -/

/-- The upper threshold `1 - √6 / 3` for the momentum parameter `β` is strictly positive. -/
theorem one_sub_sqrt_six_div_three_pos : 0 < 1 - Real.sqrt 6 / 3 := by
  have : Real.sqrt 6 < 3 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]; norm_num
  linarith
/-- The upper threshold `1 - √6 / 3` for the momentum parameter `β` is strictly less than `1`. -/
theorem one_sub_sqrt_six_div_three_lt_one : 1 - Real.sqrt 6 / 3 < 1 := by
  have : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num); linarith
/-- For `β ≤ 1 - √6 / 3`, the growth factor `2 (1 - β)²` is at least `4 / 3`. -/
theorem four_thirds_le_two_mul_one_sub_sq {β : ℝ} (hβ : β ≤ 1 - Real.sqrt 6 / 3) :
    (4 : ℝ) / 3 ≤ 2 * (1 - β) ^ 2 := by
  have hsq : (Real.sqrt 6 / 3) ^ 2 ≤ (1 - β) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hval : (Real.sqrt 6 / 3) ^ 2 = (2 : ℝ) / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  linarith

/-! ### Fixed-`τ` stepsize schedule -/

/-- Fixed-`τ` extrapolation parameter sequence: `τ₁ = 0` and `τ_t = t / 2` for `t ≥ 2`. -/
def acfgmFixedTau (t : ℕ) : ℝ := if t ≤ 1 then 0 else (t : ℝ) / 2
/-- Definitional unfolding lemma for `acfgmFixedTau`. -/
theorem acfgmFixedTau_def (t : ℕ) : acfgmFixedTau t = if t ≤ 1 then 0 else (t : ℝ) / 2 := rfl
@[simp] theorem acfgmFixedTau_one : acfgmFixedTau 1 = 0 := by simp [acfgmFixedTau_def]
/-- For `t ≥ 2`, `acfgmFixedTau t = t / 2`. -/
theorem acfgmFixedTau_of_two_le {t : ℕ} (ht : 2 ≤ t) : acfgmFixedTau t = (t : ℝ) / 2 := by
  rw [acfgmFixedTau_def, ite_eq_right_iff.mpr fun h ↦ by omega]
/-- `acfgmFixedTau t` is nonnegative for all `t`. -/
theorem acfgmFixedTau_nonneg (t : ℕ) : 0 ≤ acfgmFixedTau t := by
  by_cases ht : t ≤ 1
  · simp [acfgmFixedTau_def, ht]
  · simp only [acfgmFixedTau_def, ht, ↓reduceIte]; positivity
/-- For `t ≥ 2`, `acfgmFixedTau t` is strictly positive. -/
theorem acfgmFixedTau_pos_of_two_le {t : ℕ} (ht : 2 ≤ t) : 0 < acfgmFixedTau t := by
  rw [acfgmFixedTau_of_two_le ht]
  have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  positivity

/-- Fixed-`τ` stepsize sequence `η_t` (`η₂ = min {(1 - β) η₁, 1 / (4 L₁)}`,
`η₃ = min {η₂, 1 / (4 L₂)}`, `η_t = min {(t / (t - 1)) η_{t-1}, (t - 1) / (8 L_{t-1})}`). -/
def acfgmFixedEta (β η₁ : ℝ) (L : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => η₁ | 2 => minDiv ((1 - β) * η₁) 1 (4 * L 1)
  | 3 => minDiv (acfgmFixedEta β η₁ L 2) 1 (4 * L 2)
  | t + 4 => minDiv (((t + 4 : ℝ) / (t + 3 : ℝ)) * acfgmFixedEta β η₁ L (t + 3))
      (t + 3 : ℝ) (8 * L (t + 3))
/-- Definitional unfolding lemma for `acfgmFixedEta`. -/
theorem acfgmFixedEta_def (β η₁ : ℝ) (L : ℕ → ℝ) (t : ℕ) :
    acfgmFixedEta β η₁ L t = match t with
      | 0 => 0 | 1 => η₁ | 2 => minDiv ((1 - β) * η₁) 1 (4 * L 1)
      | 3 => minDiv (acfgmFixedEta β η₁ L 2) 1 (4 * L 2)
      | n + 4 => minDiv (((n + 4 : ℝ) / (n + 3 : ℝ)) * acfgmFixedEta β η₁ L (n + 3))
          (n + 3 : ℝ) (8 * L (n + 3)) := by match t with | 0 | 1 | 2 | 3 | _ + 4 => rfl
@[simp] theorem acfgmFixedEta_one (β η₁ : ℝ) (L : ℕ → ℝ) : acfgmFixedEta β η₁ L 1 = η₁ := rfl
/-- Evaluation of `acfgmFixedEta` at `t = 2`. -/
theorem acfgmFixedEta_two (β η₁ : ℝ) (L : ℕ → ℝ) :
    acfgmFixedEta β η₁ L 2 = minDiv ((1 - β) * η₁) 1 (4 * L 1) := rfl
/-- Evaluation of `acfgmFixedEta` at `t = 3`. -/
theorem acfgmFixedEta_three (β η₁ : ℝ) (L : ℕ → ℝ) :
    acfgmFixedEta β η₁ L 3 = minDiv (acfgmFixedEta β η₁ L 2) 1 (4 * L 2) := rfl
/-- Recurrence equation for `acfgmFixedEta` at `t ≥ 4`. -/
theorem acfgmFixedEta_of_four_le (β η₁ : ℝ) (L : ℕ → ℝ) {t : ℕ} (ht : 4 ≤ t) :
    acfgmFixedEta β η₁ L t =
      minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * acfgmFixedEta β η₁ L (t - 1))
        ((t - 1 : ℕ) : ℝ) (8 * L (t - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [acfgmFixedEta_def, show n + 4 - 1 = n + 3 by omega]; push_cast; rfl

section FixedSchedule
variable {β η₁ : ℝ} {L : ℕ → ℝ}

/-- Uniqueness of the fixed-`τ` stepsize schedule for all `t ≥ 1`. -/
theorem eq_acfgmFixedEta_of_rec {η : ℕ → ℝ} (h1 : η 1 = η₁)
    (h2 : η 2 = minDiv ((1 - β) * η 1) 1 (4 * L 1)) (h3 : η 3 = minDiv (η 2) 1 (4 * L 2))
    (h4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * L (t - 1))) : ∀ t, 1 ≤ t → η t = acfgmFixedEta β η₁ L t := by
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => omega | 1 => exact h1 | 2 => rw [h2, h1, acfgmFixedEta_two]
    | 3 => rw [h3, ih 2 (by omega) (by omega), acfgmFixedEta_three]
    | m + 4 =>
      rw [h4 (m + 4) (by omega), acfgmFixedEta_of_four_le β η₁ L (by omega),
        show m + 4 - 1 = m + 3 by omega, ih (m + 3) (by omega) (by omega)]

/-- The fixed-`τ` stepsize `η₂` satisfies `η₂ ≤ (1 - β) η₁` and `4 L₁ η₂ ≤ 1`. -/
theorem acfgmFixedEta_cond1 (hL : ∀ t, 1 ≤ t → 0 ≤ L t) :
    acfgmFixedEta β η₁ L 2 ≤ (1 - β) * η₁ ∧ 4 * L 1 * acfgmFixedEta β η₁ L 2 ≤ 1 :=
  ⟨minDiv_le_left _ _ _, mul_minDiv_le _ zero_le_one (by linarith [hL 1 le_rfl])⟩

private lemma sum_Icc_two_succ_eq (k : ℕ) :
    ∑ t ∈ Icc 2 (k + 1), (t : ℝ) = (k : ℝ) * ((k : ℝ) + 3) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show Icc 2 (n + 1 + 1) = insert (n + 2) (Icc 2 (n + 1)) by
      ext; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp only [mem_Icc]; omega), ih]; push_cast; ring

section FixedPos
variable (hη₁ : 0 < η₁) (hβlt : β < 1) (hL : ∀ t, 1 ≤ t → 0 ≤ L t)
include hη₁ hβlt hL

/-- Positivity of the fixed-`τ` stepsize schedule `acfgmFixedEta` for all `t ≥ 1`. -/
theorem acfgmFixedEta_pos : ∀ t, 1 ≤ t → 0 < acfgmFixedEta β η₁ L t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβlt
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => omega | 1 => exact hη₁
    | 2 => exact minDiv_pos (mul_pos h1β hη₁) zero_lt_one (by linarith [hL 1 le_rfl])
    | 3 => exact minDiv_pos (ih 2 (by omega) (by omega)) zero_lt_one (by linarith [hL 2 (by omega)])
    | m + 4 =>
      rw [acfgmFixedEta_of_four_le β η₁ L (by omega), show m + 4 - 1 = m + 3 by omega]
      have hprev := ih (m + 3) (by omega) (by omega)
      exact minDiv_pos (by positivity) (by positivity) (by linarith [hL (m + 3) (by omega)])

/-- Closed form of `acfgmFixedEta` at `t = 2`: `η₂ = 1 / (4 \hat L₁)`. -/
theorem acfgmFixedEta_two_eq : acfgmFixedEta β η₁ L 2 = 1 / (4 * runningMaxLip β η₁ L 1) := by
  rw [acfgmFixedEta_two, minDiv_eq_inv_four_max hη₁ hβlt (hL 1 le_rfl)]; rfl
/-- Closed form of `acfgmFixedEta` at `t = 3`: `η₃ = 1 / (4 \hat L₂)`. -/
theorem acfgmFixedEta_three_eq : acfgmFixedEta β η₁ L 3 = 1 / (4 * runningMaxLip β η₁ L 2) := by
  rw [acfgmFixedEta_three, acfgmFixedEta_two_eq hη₁ hβlt hL,
    minDiv_inv_four_eq (runningMaxLip_pos hβlt hη₁ L 1) (hL 2 (by omega))]; rfl

/-- Lower bound for the fixed-`τ` stepsize schedule: `t / (12 \hat L_{t-1}) ≤ η_t` for `t ≥ 2`. -/
theorem acfgmFixedEta_lower_bound :
    ∀ t : ℕ, 2 ≤ t → (t : ℝ) / (12 * runningMaxLip β η₁ L (t - 1)) ≤ acfgmFixedEta β η₁ L t := by
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 | 1 => omega
    | 2 =>
      rw [acfgmFixedEta_two_eq hη₁ hβlt hL]; have hhat := runningMaxLip_pos hβlt hη₁ L 1
      simpa using (div_le_div_iff₀ (by positivity : (0 : ℝ) < 12 * runningMaxLip β η₁ L 1)
        (by positivity : (0 : ℝ) < 4 * runningMaxLip β η₁ L 1)).mpr (by linarith :
        (2 : ℝ) * (4 * runningMaxLip β η₁ L 1) ≤ 1 * (12 * runningMaxLip β η₁ L 1))
    | 3 =>
      rw [acfgmFixedEta_three_eq hη₁ hβlt hL]; have hhat := runningMaxLip_pos hβlt hη₁ L 2
      simpa using (show (3 : ℝ) / (12 * runningMaxLip β η₁ L 2) =
        1 / (4 * runningMaxLip β η₁ L 2) by field_simp; ring).le
    | m + 4 =>
      have hih : ((m + 3 : ℕ) : ℝ) / (12 * runningMaxLip β η₁ L (m + 2)) ≤
          acfgmFixedEta β η₁ L (m + 3) := ih (m + 3) (by omega) (by omega)
      rw [acfgmFixedEta_of_four_le β η₁ L (by omega), show m + 4 - 1 = m + 3 by omega]
      have hhat := runningMaxLip_pos hβlt hη₁ L (m + 3)
      have hhatp := runningMaxLip_pos hβlt hη₁ L (m + 2)
      have hhat_le := runningMaxLip_mono β η₁ L (Nat.le_succ (m + 2))
      have hL_le := le_runningMaxLip_of_le β η₁ L (s := m + 3) (t := m + 3) (by omega) le_rfl
      have hLm3_nn := hL (m + 3) (by omega)
      rw [le_minDiv_iff (by positivity) (by linarith)]
      refine ⟨?_, ?_⟩
      · have h1 : ((m + 4 : ℕ) : ℝ) / (12 * runningMaxLip β η₁ L (m + 3)) ≤
            ((m + 4 : ℕ) : ℝ) / (12 * runningMaxLip β η₁ L (m + 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        exact (h1.trans_eq (by field_simp)).trans (mul_le_mul_of_nonneg_left hih (by positivity))
      · have hstep : 8 * ((m + 4 : ℕ) : ℝ) ≤ 12 * ((m + 3 : ℕ) : ℝ) := by push_cast; linarith
        have h1 : 8 * L (m + 3) * (((m + 4 : ℕ) : ℝ) / (12 * runningMaxLip β η₁ L (m + 3))) ≤
            8 * runningMaxLip β η₁ L (m + 3) *
              (((m + 4 : ℕ) : ℝ) / (12 * runningMaxLip β η₁ L (m + 3))) := by gcongr
        have h2 : 8 * runningMaxLip β η₁ L (m + 3) *
            (((m + 4 : ℕ) : ℝ) / (12 * runningMaxLip β η₁ L (m + 3))) =
            (8 * ((m + 4 : ℕ) : ℝ)) / 12 := by field_simp
        linarith

/-- Lower bound on `(τ_k + 1) η_{k+1}` for the fixed-`τ` schedule (`k ≥ 1`). -/
theorem acfgmFixed_prod_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * ((k : ℝ) + 1) / (24 * runningMaxLip β η₁ L k) ≤
      (acfgmFixedTau k + 1) * acfgmFixedEta β η₁ L (k + 1) := by
  have hhat := runningMaxLip_pos hβlt hη₁ L k
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [acfgmFixedTau_one, acfgmFixedEta_two_eq hη₁ hβlt hL]
    simpa [show (1 : ℝ) * (1 + 1) = 2 by norm_num] using
      (div_le_div_iff₀ (by positivity : (0 : ℝ) < 24 * runningMaxLip β η₁ L 1)
        (by positivity : (0 : ℝ) < 4 * runningMaxLip β η₁ L 1)).mpr (by linarith :
        (2 : ℝ) * (4 * runningMaxLip β η₁ L 1) ≤ 1 * (24 * runningMaxLip β η₁ L 1))
  · rw [acfgmFixedTau_of_two_le hk2]
    have heta : ((k + 1 : ℕ) : ℝ) / (12 * runningMaxLip β η₁ L k) ≤
        acfgmFixedEta β η₁ L (k + 1) := by
      simpa using acfgmFixedEta_lower_bound hη₁ hβlt hL (k + 1) (by omega)
    exact ((show (k : ℝ) * ((k : ℝ) + 1) / (24 * runningMaxLip β η₁ L k) =
      ((k : ℝ) / 2) * (((k + 1 : ℕ) : ℝ) / (12 * runningMaxLip β η₁ L k)) by push_cast; ring)
      ▸ mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) / 2 ≤ (k : ℝ) / 2 + 1)
        (by positivity)).trans (mul_le_mul_of_nonneg_left heta (by positivity))

/-- Lower bound on `∑_{t=2}^{k+1} η_t` for the fixed-`τ` schedule. -/
theorem acfgmFixed_sum_lower_bound (k : ℕ) :
    ∑ t ∈ Icc 2 (k + 1), (t : ℝ) / (12 * runningMaxLip β η₁ L (t - 1)) ≤
      ∑ t ∈ Icc 2 (k + 1), acfgmFixedEta β η₁ L t :=
  sum_le_sum fun t ht ↦ acfgmFixedEta_lower_bound hη₁ hβlt hL t (mem_Icc.mp ht).1

/-- Uniform lower bound `k (k + 3) / (24 \hat L_k) ≤ ∑_{t=2}^{k+1} η_t` for the fixed-`τ`
schedule. -/
theorem acfgmFixed_sum_uniform_lower_bound (k : ℕ) :
    (k : ℝ) * ((k : ℝ) + 3) / (24 * runningMaxLip β η₁ L k) ≤
      ∑ t ∈ Icc 2 (k + 1), acfgmFixedEta β η₁ L t := by
  have hhat_pos := runningMaxLip_pos hβlt hη₁ L k
  rw [show (k : ℝ) * ((k : ℝ) + 3) / (24 * runningMaxLip β η₁ L k) =
      ∑ t ∈ Icc 2 (k + 1), (t : ℝ) / (12 * runningMaxLip β η₁ L k) by
    rw [← sum_div, sum_Icc_two_succ_eq]; ring]
  refine (sum_le_sum fun t ht ↦ ?_).trans (acfgmFixed_sum_lower_bound hη₁ hβlt hL k)
  have htk : t - 1 ≤ k := by have := (mem_Icc.mp ht).2; omega
  have hpos := runningMaxLip_pos hβlt hη₁ L (t - 1)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith [runningMaxLip_mono β η₁ L htk])

end FixedPos

/-- For `t ≥ 3`, the fixed-`τ` schedule satisfies the three step-ratio inequalities. -/
theorem acfgmFixedEta_cond4 (hη₁ : 0 < η₁) (hβ : β ≤ 1 - Real.sqrt 6 / 3)
    (hL : ∀ t, 1 ≤ t → 0 ≤ L t) {t : ℕ} (ht : 3 ≤ t) :
    acfgmFixedEta β η₁ L t ≤ 2 * (1 - β) ^ 2 * acfgmFixedEta β η₁ L (t - 1) ∧
      4 * L (t - 1) * acfgmFixedEta β η₁ L t ≤ acfgmFixedTau (t - 1) ∧
      acfgmFixedTau (t - 1) * acfgmFixedEta β η₁ L t ≤
        (acfgmFixedTau (t - 2) + 1) * acfgmFixedEta β η₁ L (t - 1) := by
  have hβlt := lt_of_le_of_lt hβ one_sub_sqrt_six_div_three_lt_one
  have h43 := four_thirds_le_two_mul_one_sub_sq hβ
  have hprev := acfgmFixedEta_pos hη₁ hβlt hL (t - 1) (by omega)
  rcases eq_or_lt_of_le ht with rfl | ht4
  · have htau2 : acfgmFixedTau 2 = 1 := by rw [acfgmFixedTau_of_two_le le_rfl]; norm_num
    have hle : acfgmFixedEta β η₁ L 3 ≤ acfgmFixedEta β η₁ L 2 := minDiv_le_left _ _ _
    have hL2 : 4 * L 2 * acfgmFixedEta β η₁ L 3 ≤ 1 :=
      mul_minDiv_le _ zero_le_one (by linarith [hL 2 (by omega)])
    exact ⟨(by simpa using hle : acfgmFixedEta β η₁ L 3 ≤ 1 * acfgmFixedEta β η₁ L 2).trans
      (mul_le_mul_of_nonneg_right (by linarith) hprev.le),
      by simpa [htau2] using hL2, by simpa [acfgmFixedTau_one, htau2] using hle⟩
  · have htp := acfgmFixedTau_of_two_le (t := t - 1) (by omega)
    have htp2 := acfgmFixedTau_of_two_le (t := t - 2) (by omega)
    have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
    have ht_eq : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : t = t - 1 + 1)
    have htm1_eq : ((t - 1 : ℕ) : ℝ) = ((t - 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : t - 1 = t - 2 + 1)
    have hle_left : acfgmFixedEta β η₁ L t ≤
        ((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * acfgmFixedEta β η₁ L (t - 1) := by
      rw [acfgmFixedEta_of_four_le β η₁ L ht4]; exact minDiv_le_left _ _ _
    have hLmul : 8 * L (t - 1) * acfgmFixedEta β η₁ L t ≤ ((t - 1 : ℕ) : ℝ) := by
      rw [acfgmFixedEta_of_four_le β η₁ L ht4]
      exact mul_minDiv_le _ htm1_pos.le (by linarith [hL (t - 1) (by omega)])
    have hratio : (t : ℝ) / ((t - 1 : ℕ) : ℝ) ≤ 4 / 3 := by
      rw [div_le_iff₀ htm1_pos]
      have : (3 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ t - 1)
      linarith
    refine ⟨hle_left.trans (mul_le_mul_of_nonneg_right (hratio.trans h43) hprev.le),
      by rw [htp]; linarith, ?_⟩
    rw [htp, htp2]
    have hnn : (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle_left hnn
    have : ((t - 1 : ℕ) : ℝ) ≠ 0 := htm1_pos.ne'
    exact hmul.trans_eq (by field_simp; linarith)

end FixedSchedule

/-! ### Adaptive-`τ` stepsize schedule -/

/-- Coupled adaptive stepsize and extrapolation sequence `(η_t, τ_t)` for AC-FGM. -/
def acfgmAdaptivePair (α β η₁ : ℝ) (L : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0) | 1 => (η₁, 0) | 2 => (minDiv ((1 - β) * η₁) 1 (4 * L 1), 1)
  | n + 3 =>
      let p := acfgmAdaptivePair α β η₁ L (n + 2)
      let q := acfgmAdaptivePair α β η₁ L (n + 1)
      let ηNew := minDiv (min ((4 / 3 : ℝ) * p.1) (((q.2 + 1) / p.2) * p.1)) p.2 (4 * L (n + 2))
      (ηNew, p.2 + α / 2 + 2 * (1 - α) * ηNew * L (n + 2) / p.2)
/-- Definitional unfolding lemma for `acfgmAdaptivePair`. -/
theorem acfgmAdaptivePair_def (α β η₁ : ℝ) (L : ℕ → ℝ) (t : ℕ) :
    acfgmAdaptivePair α β η₁ L t = match t with
      | 0 => (0, 0) | 1 => (η₁, 0) | 2 => (minDiv ((1 - β) * η₁) 1 (4 * L 1), 1)
      | n + 3 =>
          let p := acfgmAdaptivePair α β η₁ L (n + 2)
          let q := acfgmAdaptivePair α β η₁ L (n + 1)
          let ηNew := minDiv (min ((4 / 3 : ℝ) * p.1) (((q.2 + 1) / p.2) * p.1)) p.2 (4 * L (n + 2))
          (ηNew, p.2 + α / 2 + 2 * (1 - α) * ηNew * L (n + 2) / p.2) := by
  match t with | 0 | 1 | 2 | _ + 3 => rfl
/-- Adaptive stepsize component `η_t` of `acfgmAdaptivePair`. -/
def acfgmAdaptiveEta (α β η₁ : ℝ) (L : ℕ → ℝ) (t : ℕ) : ℝ := (acfgmAdaptivePair α β η₁ L t).1
/-- Adaptive extrapolation parameter component `τ_t` of `acfgmAdaptivePair`. -/
def acfgmAdaptiveTau (α β η₁ : ℝ) (L : ℕ → ℝ) (t : ℕ) : ℝ := (acfgmAdaptivePair α β η₁ L t).2
/-- Definitional unfolding lemma for `acfgmAdaptiveEta`. -/
theorem acfgmAdaptiveEta_def (α β η₁ : ℝ) (L : ℕ → ℝ) (t : ℕ) :
    acfgmAdaptiveEta α β η₁ L t = (acfgmAdaptivePair α β η₁ L t).1 := rfl
/-- Definitional unfolding lemma for `acfgmAdaptiveTau`. -/
theorem acfgmAdaptiveTau_def (α β η₁ : ℝ) (L : ℕ → ℝ) (t : ℕ) :
    acfgmAdaptiveTau α β η₁ L t = (acfgmAdaptivePair α β η₁ L t).2 := rfl
@[simp] theorem acfgmAdaptiveEta_one (α β η₁ : ℝ) (L : ℕ → ℝ) :
    acfgmAdaptiveEta α β η₁ L 1 = η₁ := rfl
@[simp] theorem acfgmAdaptiveEta_two (α β η₁ : ℝ) (L : ℕ → ℝ) :
    acfgmAdaptiveEta α β η₁ L 2 = minDiv ((1 - β) * η₁) 1 (4 * L 1) := rfl
@[simp] theorem acfgmAdaptiveTau_one (α β η₁ : ℝ) (L : ℕ → ℝ) :
    acfgmAdaptiveTau α β η₁ L 1 = 0 := rfl
@[simp] theorem acfgmAdaptiveTau_two (α β η₁ : ℝ) (L : ℕ → ℝ) :
    acfgmAdaptiveTau α β η₁ L 2 = 1 := rfl
/-- Recurrence equation for `acfgmAdaptiveEta` at `t ≥ 3`. -/
theorem acfgmAdaptiveEta_of_three_le (α β η₁ : ℝ) (L : ℕ → ℝ) {t : ℕ} (ht : 3 ≤ t) :
    acfgmAdaptiveEta α β η₁ L t =
      minDiv (min ((4 / 3 : ℝ) * acfgmAdaptiveEta α β η₁ L (t - 1))
        (((acfgmAdaptiveTau α β η₁ L (t - 2) + 1) / acfgmAdaptiveTau α β η₁ L (t - 1)) *
          acfgmAdaptiveEta α β η₁ L (t - 1)))
        (acfgmAdaptiveTau α β η₁ L (t - 1)) (4 * L (t - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega]; rfl
/-- Recurrence equation for `acfgmAdaptiveTau` at `t ≥ 3`. -/
theorem acfgmAdaptiveTau_of_three_le (α β η₁ : ℝ) (L : ℕ → ℝ) {t : ℕ} (ht : 3 ≤ t) :
    acfgmAdaptiveTau α β η₁ L t = acfgmAdaptiveTau α β η₁ L (t - 1) + α / 2 +
      2 * (1 - α) * acfgmAdaptiveEta α β η₁ L t * L (t - 1) /
        acfgmAdaptiveTau α β η₁ L (t - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht; rw [show n + 3 - 1 = n + 2 by omega]; rfl

private lemma sum_Icc_one_linear_eq (α : ℝ) (k : ℕ) :
    ∑ t ∈ Icc 1 k, (3 + α * ((t : ℝ) - 2)) = (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
      ext; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp only [mem_Icc]; omega), ih]; push_cast; ring

section AdaptiveBounds
variable {α β η₁ : ℝ} {L : ℕ → ℝ}

/-- Uniqueness of the adaptive-`τ` stepsize schedule for all `t ≥ 1`. -/
theorem eq_acfgmAdaptive_of_rec {η τ : ℕ → ℝ} (hη1 : η 1 = η₁) (hτ1 : τ 1 = 0)
    (hη2 : η 2 = minDiv ((1 - β) * η 1) 1 (4 * L 1)) (hτ2 : τ 2 = 1)
    (hη3 : ∀ t, 3 ≤ t → η t = minDiv
      (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
      (τ (t - 1)) (4 * L (t - 1)))
    (hτ3 : ∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 + 2 * (1 - α) * η t * L (t - 1) / τ (t - 1)) :
    ∀ t, 1 ≤ t → η t = acfgmAdaptiveEta α β η₁ L t ∧ τ t = acfgmAdaptiveTau α β η₁ L t := by
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => omega | 1 => exact ⟨hη1, hτ1⟩
    | 2 => exact ⟨by rw [hη2, hη1, acfgmAdaptiveEta_two], hτ2⟩
    | n + 3 =>
      have hp := ih (n + 2) (by omega) (by omega); have hp2 := ih (n + 1) (by omega) (by omega)
      have hη_eq : η (n + 3) = acfgmAdaptiveEta α β η₁ L (n + 3) := by
        rw [hη3 (n + 3) (by omega), acfgmAdaptiveEta_of_three_le α β η₁ L (by omega),
          show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega, hp.1, hp.2, hp2.2]
      exact ⟨hη_eq, by rw [hτ3 (n + 3) (by omega), acfgmAdaptiveTau_of_three_le α β η₁ L (by omega),
        show n + 3 - 1 = n + 2 by omega, hp.2, hη_eq]⟩

/-- The adaptive stepsize `η₂` satisfies `η₂ ≤ (1 - β) η₁` and `4 L₁ η₂ ≤ 1`. -/
theorem acfgmAdaptiveEta_cond1 (hL : ∀ t, 1 ≤ t → 0 ≤ L t) :
    acfgmAdaptiveEta α β η₁ L 2 ≤ (1 - β) * η₁ ∧ 4 * L 1 * acfgmAdaptiveEta α β η₁ L 2 ≤ 1 :=
  ⟨minDiv_le_left _ _ _, mul_minDiv_le _ zero_le_one (by linarith [hL 1 le_rfl])⟩
/-- Closed form of `acfgmAdaptiveEta` at `t = 2`: `η₂ = 1 / (4 \hat L₁)`. -/
theorem acfgmAdaptiveEta_two_eq (hη₁ : 0 < η₁) (hβlt : β < 1) (hL : ∀ t, 1 ≤ t → 0 ≤ L t) :
    acfgmAdaptiveEta α β η₁ L 2 = 1 / (4 * runningMaxLip β η₁ L 1) := by
  rw [acfgmAdaptiveEta_two, minDiv_eq_inv_four_max hη₁ hβlt (hL 1 le_rfl)]; rfl
/-- Closed form of `acfgmAdaptiveEta` at `t = 3`: `η₃ = 1 / (4 \hat L₂)`. -/
theorem acfgmAdaptiveEta_three_eq (hη₁ : 0 < η₁) (hβlt : β < 1) (hL : ∀ t, 1 ≤ t → 0 ≤ L t) :
    acfgmAdaptiveEta α β η₁ L 3 = 1 / (4 * runningMaxLip β η₁ L 2) := by
  have hη2_pos : 0 < acfgmAdaptiveEta α β η₁ L 2 := by
    rw [acfgmAdaptiveEta_two_eq hη₁ hβlt hL]; have := runningMaxLip_pos hβlt hη₁ L 1; positivity
  rw [acfgmAdaptiveEta_of_three_le α β η₁ L le_rfl]
  simp only [show (3 : ℕ) - 1 = 2 by omega, show (3 : ℕ) - 2 = 1 by omega,
    acfgmAdaptiveTau_one, acfgmAdaptiveTau_two, zero_add, div_one, one_mul]
  rw [min_eq_right (by linarith : acfgmAdaptiveEta α β η₁ L 2 ≤
    (4 / 3 : ℝ) * acfgmAdaptiveEta α β η₁ L 2), acfgmAdaptiveEta_two_eq hη₁ hβlt hL,
    minDiv_inv_four_eq (runningMaxLip_pos hβlt hη₁ L 1) (hL 2 (by omega))]; rfl
/-- Exact value of `(τ₁ + 1) η₂` for the adaptive-`τ` schedule at `k = 1`. -/
theorem acfgmAdaptive_prod_one_eq (hη₁ : 0 < η₁) (hβlt : β < 1) (hL : ∀ t, 1 ≤ t → 0 ≤ L t) :
    (acfgmAdaptiveTau α β η₁ L 1 + 1) * acfgmAdaptiveEta α β η₁ L 2 =
      1 / (4 * runningMaxLip β η₁ L 1) := by
  rw [acfgmAdaptiveTau_one, zero_add, one_mul, acfgmAdaptiveEta_two_eq hη₁ hβlt hL]

section AdaptivePos
variable (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁) (hβlt : β < 1) (hL : ∀ t, 1 ≤ t → 0 ≤ L t)
include hα0 hα1 hη₁ hβlt hL

private lemma acfgmAdaptive_pos_aux :
    ∀ t, 1 ≤ t → 0 < acfgmAdaptiveEta α β η₁ L t ∧ 0 ≤ acfgmAdaptiveTau α β η₁ L t ∧
      (2 ≤ t → 1 ≤ acfgmAdaptiveTau α β η₁ L t) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβlt; have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => omega | 1 => exact ⟨hη₁, le_rfl, fun h ↦ by omega⟩
    | 2 => exact ⟨minDiv_pos (mul_pos h1β hη₁) zero_lt_one (by linarith [hL 1 le_rfl]),
        by simp, fun _ ↦ by simp⟩
    | n + 3 =>
      have hp := ih (n + 2) (by omega) (by omega); have hp2 := ih (n + 1) (by omega) (by omega)
      have hτp : 0 < acfgmAdaptiveTau α β η₁ L (n + 2) := by linarith [hp.2.2 (by omega)]
      have hη_pos : 0 < acfgmAdaptiveEta α β η₁ L (n + 3) := by
        rw [acfgmAdaptiveEta_of_three_le α β η₁ L (by omega),
          show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega]
        exact minDiv_pos (lt_min (by linarith [hp.1])
          (mul_pos (div_pos (by linarith [hp2.2.1]) hτp) hp.1))
          hτp (by linarith [hL (n + 2) (by omega)])
      have hτ_ge : 1 ≤ acfgmAdaptiveTau α β η₁ L (n + 3) := by
        rw [acfgmAdaptiveTau_of_three_le α β η₁ L (by omega), show n + 3 - 1 = n + 2 by omega]
        have hLn := hL (n + 2) (by omega); have hηnn := hη_pos.le; have hτg := hp.2.2 (by omega)
        have : 0 ≤ 2 * (1 - α) * acfgmAdaptiveEta α β η₁ L (n + 3) * L (n + 2) /
            acfgmAdaptiveTau α β η₁ L (n + 2) := by positivity
        linarith
      exact ⟨hη_pos, by linarith, fun _ ↦ hτ_ge⟩

/-- Positivity of the adaptive stepsize `acfgmAdaptiveEta` for all `t ≥ 1`. -/
theorem acfgmAdaptiveEta_pos {t : ℕ} (ht : 1 ≤ t) : 0 < acfgmAdaptiveEta α β η₁ L t :=
  (acfgmAdaptive_pos_aux hα0 hα1 hη₁ hβlt hL t ht).1
/-- Strict positivity of `acfgmAdaptiveTau` for `t ≥ 2`. -/
theorem acfgmAdaptiveTau_pos {t : ℕ} (ht : 2 ≤ t) : 0 < acfgmAdaptiveTau α β η₁ L t := by
  linarith [(acfgmAdaptive_pos_aux hα0 hα1 hη₁ hβlt hL t (by omega)).2.2 ht]
/-- Nonnegativity of `acfgmAdaptiveTau` for all `t ≥ 1`. -/
theorem acfgmAdaptiveTau_nonneg {t : ℕ} (ht : 1 ≤ t) : 0 ≤ acfgmAdaptiveTau α β η₁ L t :=
  (acfgmAdaptive_pos_aux hα0 hα1 hη₁ hβlt hL t ht).2.1
/-- Linear lower bound `1 + α (t - 2) / 2 ≤ τ_t` for all `t ≥ 2`. -/
theorem acfgmAdaptiveTau_ge :
    ∀ t : ℕ, 2 ≤ t → 1 + α * ((t : ℝ) - 2) / 2 ≤ acfgmAdaptiveTau α β η₁ L t := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 | 1 => omega | 2 => simp
    | m + 3 =>
      rw [acfgmAdaptiveTau_of_three_le α β η₁ L (by omega), show m + 3 - 1 = m + 2 by omega]
      have hih := ih (m + 2) (by omega) (by omega); have hLnn := hL (m + 2) (by omega)
      have hηnn := (acfgmAdaptiveEta_pos hα0 hα1 hη₁ hβlt hL (t := m + 3) (by omega)).le
      have hτpos := acfgmAdaptiveTau_pos hα0 hα1 hη₁ hβlt hL (t := m + 2) (by omega)
      have : 0 ≤ 2 * (1 - α) * acfgmAdaptiveEta α β η₁ L (m + 3) * L (m + 2) /
          acfgmAdaptiveTau α β η₁ L (m + 2) := by positivity
      push_cast at hih ⊢; linarith

end AdaptivePos

section AdaptiveMain
variable (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη₁ : 0 < η₁) (hβ : β ≤ 1 - Real.sqrt 6 / 3)
  (hL : ∀ t, 1 ≤ t → 0 ≤ L t)
include hα0 hα1 hη₁ hβ hL

/-- For `t ≥ 3`, the adaptive-`τ` schedule satisfies the three step-ratio inequalities. -/
theorem acfgmAdaptiveEta_cond4 {t : ℕ} (ht : 3 ≤ t) :
    acfgmAdaptiveEta α β η₁ L t ≤ 2 * (1 - β) ^ 2 * acfgmAdaptiveEta α β η₁ L (t - 1) ∧
      4 * L (t - 1) * acfgmAdaptiveEta α β η₁ L t ≤ acfgmAdaptiveTau α β η₁ L (t - 1) ∧
      acfgmAdaptiveTau α β η₁ L (t - 1) * acfgmAdaptiveEta α β η₁ L t ≤
        (acfgmAdaptiveTau α β η₁ L (t - 2) + 1) * acfgmAdaptiveEta α β η₁ L (t - 1) := by
  have hβlt := lt_of_le_of_lt hβ one_sub_sqrt_six_div_three_lt_one
  have h43 := four_thirds_le_two_mul_one_sub_sq hβ
  have hηp := acfgmAdaptiveEta_pos hα0 hα1 hη₁ hβlt hL (t := t - 1) (by omega)
  have hτp := acfgmAdaptiveTau_pos hα0 hα1 hη₁ hβlt hL (t := t - 1) (by omega)
  have hmin : acfgmAdaptiveEta α β η₁ L t ≤
      min ((4 / 3 : ℝ) * acfgmAdaptiveEta α β η₁ L (t - 1))
        (((acfgmAdaptiveTau α β η₁ L (t - 2) + 1) / acfgmAdaptiveTau α β η₁ L (t - 1)) *
          acfgmAdaptiveEta α β η₁ L (t - 1)) := by
    rw [acfgmAdaptiveEta_of_three_le α β η₁ L ht]; exact minDiv_le_left _ _ _
  have hLmul : 4 * L (t - 1) * acfgmAdaptiveEta α β η₁ L t ≤ acfgmAdaptiveTau α β η₁ L (t - 1) := by
    rw [acfgmAdaptiveEta_of_three_le α β η₁ L ht]
    exact mul_minDiv_le _ hτp.le (by linarith [hL (t - 1) (by omega)])
  exact ⟨(hmin.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_right h43 hηp.le), hLmul,
    (mul_le_mul_of_nonneg_left (hmin.trans (min_le_right _ _)) hτp.le).trans_eq
      (by field_simp [hτp.ne'])⟩

/-- One-step growth bound for `acfgmAdaptiveTau`: `τ_t ≤ τ_{t-1} + 1 / 2` for `t ≥ 3`. -/
theorem acfgmAdaptiveTau_step_le_half {t : ℕ} (ht : 3 ≤ t) :
    acfgmAdaptiveTau α β η₁ L t ≤ acfgmAdaptiveTau α β η₁ L (t - 1) + 1 / 2 := by
  have hβlt := lt_of_le_of_lt hβ one_sub_sqrt_six_div_three_lt_one
  have hτp := acfgmAdaptiveTau_pos hα0 hα1 hη₁ hβlt hL (t := t - 1) (by omega)
  have hLmul := (acfgmAdaptiveEta_cond4 hα0 hα1 hη₁ hβ hL ht).2.1
  have hfrac : 2 * (1 - α) * acfgmAdaptiveEta α β η₁ L t * L (t - 1) /
      acfgmAdaptiveTau α β η₁ L (t - 1) ≤ (1 - α) / 2 := by
    rw [div_le_iff₀ hτp]; have : 0 ≤ 1 - α := sub_nonneg.mpr hα1; nlinarith
  rw [acfgmAdaptiveTau_of_three_le α β η₁ L ht]; linarith

/-- Upper bound `τ_t ≤ t / 2` for the adaptive extrapolation parameter (`t ≥ 2`). -/
theorem acfgmAdaptiveTau_le_half : ∀ t : ℕ, 2 ≤ t → acfgmAdaptiveTau α β η₁ L t ≤ (t : ℝ) / 2 := by
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 | 1 => omega | 2 => simp
    | m + 3 =>
      have hstep := acfgmAdaptiveTau_step_le_half hα0 hα1 hη₁ hβ hL (t := m + 3) (by omega)
      have hih := ih (m + 2) (by omega) (by omega)
      rw [show m + 3 - 1 = m + 2 by omega] at hstep; push_cast at hih ⊢; linarith

/-- Ratio lower bound `(t + 1) / t ≤ (τ_{t-1} + 1) / τ_t` for all `t ≥ 3`. -/
theorem acfgmAdaptiveTau_ratio_ge {t : ℕ} (ht : 3 ≤ t) :
    ((t : ℝ) + 1) / (t : ℝ) ≤
      (acfgmAdaptiveTau α β η₁ L (t - 1) + 1) / acfgmAdaptiveTau α β η₁ L t := by
  have hβlt := lt_of_le_of_lt hβ one_sub_sqrt_six_div_three_lt_one
  have hτpos := acfgmAdaptiveTau_pos hα0 hα1 hη₁ hβlt hL (t := t) (by omega)
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hstep := acfgmAdaptiveTau_step_le_half hα0 hα1 hη₁ hβ hL ht
  have hhalf := acfgmAdaptiveTau_le_half hα0 hα1 hη₁ hβ hL t (by omega)
  rw [div_le_div_iff₀ htpos hτpos]; nlinarith

/-- Lower bound on the adaptive stepsize: `(3 + α (t - 3)) / (12 \hat L_{t-1}) ≤ η_t` (`t ≥ 2`). -/
theorem acfgmAdaptiveEta_lower_bound :
    ∀ t : ℕ, 2 ≤ t → (3 + α * ((t : ℝ) - 3)) / (12 * runningMaxLip β η₁ L (t - 1)) ≤
      acfgmAdaptiveEta α β η₁ L t := by
  have hβlt := lt_of_le_of_lt hβ one_sub_sqrt_six_div_three_lt_one
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 | 1 => omega
    | 2 =>
      rw [acfgmAdaptiveEta_two_eq hη₁ hβlt hL]; have hhat := runningMaxLip_pos hβlt hη₁ L 1
      simpa using (div_le_div_iff₀ (by positivity : (0 : ℝ) < 12 * runningMaxLip β η₁ L 1)
        (by positivity : (0 : ℝ) < 4 * runningMaxLip β η₁ L 1)).mpr (by nlinarith :
        (3 + α * ((2 : ℝ) - 3)) * (4 * runningMaxLip β η₁ L 1) ≤
        1 * (12 * runningMaxLip β η₁ L 1))
    | 3 =>
      rw [acfgmAdaptiveEta_three_eq hη₁ hβlt hL]; have hhat := runningMaxLip_pos hβlt hη₁ L 2
      simpa using (show (3 + α * ((3 : ℝ) - 3)) / (12 * runningMaxLip β η₁ L 2) =
        1 / (4 * runningMaxLip β η₁ L 2) by field_simp; ring).le
    | m + 4 =>
      have hih := ih (m + 3) (by omega) (by omega)
      rw [acfgmAdaptiveEta_of_three_le α β η₁ L (by omega),
        show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
      have hhat := runningMaxLip_pos hβlt hη₁ L (m + 3)
      have hhatp := runningMaxLip_pos hβlt hη₁ L (m + 2)
      have hhat_le := runningMaxLip_mono β η₁ L (Nat.le_succ (m + 2))
      have hL_le := le_runningMaxLip_of_le β η₁ L (s := m + 3) (t := m + 3) (by omega) le_rfl
      have hLm3_nn := hL (m + 3) (by omega)
      have hτpos := acfgmAdaptiveTau_pos hα0 hα1 hη₁ hβlt hL (t := m + 3) (by omega)
      have hηpos := acfgmAdaptiveEta_pos hα0 hα1 hη₁ hβlt hL (t := m + 3) (by omega)
      have hratio := acfgmAdaptiveTau_ratio_ge hα0 hα1 hη₁ hβ hL (t := m + 3) (by omega)
      rw [show m + 3 - 1 = m + 2 by omega] at hratio
      have hτge := acfgmAdaptiveTau_ge hα0 hα1 hη₁ hβlt hL (m + 3) (by omega)
      have hm_nn : (0 : ℝ) ≤ m := by positivity
      have hm3_pos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have hstep : 3 + α * (((m + 4 : ℕ) : ℝ) - 3) ≤
          ((((m + 3 : ℕ) : ℝ) + 1) / ((m + 3 : ℕ) : ℝ)) * (3 + α * (((m + 3 : ℕ) : ℝ) - 3)) := by
        push_cast; rw [div_mul_eq_mul_div, le_div_iff₀ hm3_pos]; nlinarith
      have h43 : (((m + 3 : ℕ) : ℝ) + 1) / ((m + 3 : ℕ) : ℝ) ≤ 4 / 3 := by
        push_cast; rw [div_le_iff₀ hm3_pos]; linarith
      have h1 : (3 + α * (((m + 4 : ℕ) : ℝ) - 3)) / (12 * runningMaxLip β η₁ L (m + 3)) ≤
          ((((m + 3 : ℕ) : ℝ) + 1) / ((m + 3 : ℕ) : ℝ)) *
            ((3 + α * (((m + 3 : ℕ) : ℝ) - 3)) / (12 * runningMaxLip β η₁ L (m + 3))) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hstep (by positivity)
      have h2 : (3 + α * (((m + 3 : ℕ) : ℝ) - 3)) / (12 * runningMaxLip β η₁ L (m + 3)) ≤
          (3 + α * (((m + 3 : ℕ) : ℝ) - 3)) / (12 * runningMaxLip β η₁ L (m + 2)) :=
        div_le_div_of_nonneg_left (by push_cast; nlinarith) (by positivity) (by linarith)
      have hcore := h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by simpa using hih))
        (by positivity))
      rw [le_minDiv_iff hτpos.le (by linarith)]
      refine ⟨le_min (hcore.trans (mul_le_mul_of_nonneg_right h43 hηpos.le))
        (hcore.trans (mul_le_mul_of_nonneg_right hratio hηpos.le)), ?_⟩
      have hnum_nn : 0 ≤ 3 + α * (((m + 4 : ℕ) : ℝ) - 3) := by push_cast; nlinarith
      have h3le : 3 + α * (((m + 4 : ℕ) : ℝ) - 3) ≤
          3 * (1 + α * (((m + 3 : ℕ) : ℝ) - 2) / 2) := by push_cast; nlinarith
      have hb1 := mul_le_mul_of_nonneg_right (by linarith : 4 * L (m + 3) ≤
        4 * runningMaxLip β η₁ L (m + 3)) (div_nonneg hnum_nn
          (by positivity : 0 ≤ 12 * runningMaxLip β η₁ L (m + 3)))
      have hb2 : 4 * runningMaxLip β η₁ L (m + 3) *
          ((3 + α * (((m + 4 : ℕ) : ℝ) - 3)) / (12 * runningMaxLip β η₁ L (m + 3))) =
          (3 + α * (((m + 4 : ℕ) : ℝ) - 3)) / 3 := by field_simp; ring
      linarith

/-- Lower bound on `(τ_k + 1) η_{k+1}` for the adaptive-`τ` schedule when `k ≥ 2`. -/
theorem acfgmAdaptive_prod_lower_bound {k : ℕ} (hk : 2 ≤ k) :
    (α * (k : ℝ) + 4 - 2 * α) * (α * (k : ℝ) + 3 - 2 * α) / (24 * runningMaxLip β η₁ L k) ≤
      (acfgmAdaptiveTau α β η₁ L k + 1) * acfgmAdaptiveEta α β η₁ L (k + 1) := by
  have hβlt := lt_of_le_of_lt hβ one_sub_sqrt_six_div_three_lt_one
  have hhat := runningMaxLip_pos hβlt hη₁ L k
  have hτge := acfgmAdaptiveTau_ge hα0 hα1 hη₁ hβlt hL k hk
  have hηge : (3 + α * (((k + 1 : ℕ) : ℝ) - 3)) / (12 * runningMaxLip β η₁ L k) ≤
      acfgmAdaptiveEta α β η₁ L (k + 1) := by
    simpa using acfgmAdaptiveEta_lower_bound hα0 hα1 hη₁ hβ hL (k + 1) (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (α * (k : ℝ) + 4 - 2 * α) / 2 ≤ acfgmAdaptiveTau α β η₁ L k + 1 := by linarith
  have h2 : (α * (k : ℝ) + 3 - 2 * α) / (12 * runningMaxLip β η₁ L k) ≤
      acfgmAdaptiveEta α β η₁ L (k + 1) := by convert hηge using 2; push_cast; ring
  exact (show (α * (k : ℝ) + 4 - 2 * α) * (α * (k : ℝ) + 3 - 2 * α) /
      (24 * runningMaxLip β η₁ L k) = ((α * (k : ℝ) + 4 - 2 * α) / 2) *
      ((α * (k : ℝ) + 3 - 2 * α) / (12 * runningMaxLip β η₁ L k)) by ring).le.trans
    (mul_le_mul h1 h2 (div_nonneg (by nlinarith) (by positivity))
      ((by nlinarith : (0 : ℝ) ≤ _).trans h1))

/-- Lower bound on `∑_{t=2}^{k+1} η_t` for the adaptive-`τ` schedule. -/
theorem acfgmAdaptive_sum_lower_bound (k : ℕ) :
    ∑ t ∈ Icc 1 k, (3 + α * ((t : ℝ) - 2)) / (12 * runningMaxLip β η₁ L t) ≤
      ∑ t ∈ Icc 2 (k + 1), acfgmAdaptiveEta α β η₁ L t := by
  rw [show ∑ t ∈ Icc 2 (k + 1), acfgmAdaptiveEta α β η₁ L t =
      ∑ t ∈ Icc 1 k, acfgmAdaptiveEta α β η₁ L (t + 1) from
    sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ by simp only [mem_Icc] at ht ⊢; omega)
      (fun t₁ ht₁ t₂ ht₂ h ↦ by simp only [mem_Icc] at ht₁ ht₂; omega)
      (fun t ht ↦ ⟨t + 1, by simp only [mem_Icc] at ht ⊢; omega, by omega⟩)
      (fun t ht ↦ by have := (mem_Icc.mp ht).1; rw [Nat.sub_add_cancel (by omega : 1 ≤ t)])]
  refine sum_le_sum fun t ht ↦ ?_
  have ht1 := (mem_Icc.mp ht).1
  convert acfgmAdaptiveEta_lower_bound hα0 hα1 hη₁ hβ hL (t + 1) (by omega) using 2
  · push_cast; ring
  · simp

/-- Uniform lower bound `(6 k + α k (k - 3)) / (24 \hat L_k) ≤ ∑_{t=2}^{k+1} η_t` for the
adaptive-`τ` schedule. -/
theorem acfgmAdaptive_sum_uniform_lower_bound (k : ℕ) :
    (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) / (24 * runningMaxLip β η₁ L k) ≤
      ∑ t ∈ Icc 2 (k + 1), acfgmAdaptiveEta α β η₁ L t := by
  have hβlt := lt_of_le_of_lt hβ one_sub_sqrt_six_div_three_lt_one
  have hhat_pos := runningMaxLip_pos hβlt hη₁ L k
  rw [show (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) / (24 * runningMaxLip β η₁ L k) =
      ∑ t ∈ Icc 1 k, (3 + α * ((t : ℝ) - 2)) / (12 * runningMaxLip β η₁ L k) by
    rw [← sum_div, sum_Icc_one_linear_eq]; ring]
  refine (sum_le_sum fun t ht ↦ ?_).trans (acfgmAdaptive_sum_lower_bound hα0 hα1 hη₁ hβ hL k)
  have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (mem_Icc.mp ht).1
  have hpos := runningMaxLip_pos hβlt hη₁ L t
  exact div_le_div_of_nonneg_left (by nlinarith) (by positivity)
    (by linarith [runningMaxLip_mono β η₁ L (mem_Icc.mp ht).2])

end AdaptiveMain
end AdaptiveBounds

/-- Elementary quadratic denominator comparison for `α ≤ 1` and `k ≥ 1`:
`α k² ≤ 6 k + α k (k - 3)`. -/
theorem acfgmAdaptive_quad_denom_ge {α : ℝ} (hα1 : α ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    α * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  nlinarith

/-- When `α = 1`, the adaptive extrapolation sequence `acfgmAdaptiveTau 1 β η₁ L` coincides
pointwise with the fixed extrapolation sequence `acfgmFixedTau`. -/
theorem acfgmAdaptiveTau_one_alpha_eq_fixed (β η₁ : ℝ) (L : ℕ → ℝ) (t : ℕ) :
    acfgmAdaptiveTau 1 β η₁ L t = acfgmFixedTau t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => simp [acfgmAdaptiveTau_def, acfgmAdaptivePair_def, acfgmFixedTau_def]
    | 1 => simp
    | 2 => simp [acfgmFixedTau_def]
    | n + 3 =>
      rw [acfgmAdaptiveTau_of_three_le 1 β η₁ L (by omega), show n + 3 - 1 = n + 2 by omega,
        ih (n + 2) (by omega), acfgmFixedTau_of_two_le (by omega : 2 ≤ n + 2),
        acfgmFixedTau_of_two_le (by omega : 2 ≤ n + 3)]
      push_cast; ring

private lemma minDiv_half_four_eq_eight (a b x : ℝ) :
    minDiv a (b / 2) (4 * x) = minDiv a b (8 * x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [minDiv_of_ne_zero (mul_ne_zero (by norm_num) hx),
      minDiv_of_ne_zero (mul_ne_zero (by norm_num) hx),
      show (b / 2) / (4 * x) = b / (8 * x) by ring]

/-- When `α = 1`, `0 < η₁`, `β < 1`, and `L` is nonnegative on `t ≥ 1`, the adaptive stepsize
sequence `acfgmAdaptiveEta 1 β η₁ L` coincides pointwise with the fixed-`τ` stepsize sequence
`acfgmFixedEta β η₁ L`. -/
theorem acfgmAdaptiveEta_one_alpha_eq_fixed {β η₁ : ℝ} {L : ℕ → ℝ}
    (hη₁ : 0 < η₁) (hβlt : β < 1) (hL : ∀ t, 1 ≤ t → 0 ≤ L t) (t : ℕ) :
    acfgmAdaptiveEta 1 β η₁ L t = acfgmFixedEta β η₁ L t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 | 1 | 2 => rfl
    | 3 =>
      have hη2_pos : 0 < acfgmAdaptiveEta 1 β η₁ L 2 :=
        acfgmAdaptiveEta_pos zero_le_one le_rfl hη₁ hβlt hL (t := 2) (by omega)
      rw [acfgmAdaptiveEta_of_three_le 1 β η₁ L le_rfl, show (3 : ℕ) - 1 = 2 by omega,
        show (3 : ℕ) - 2 = 1 by omega, acfgmAdaptiveTau_one, acfgmAdaptiveTau_two, zero_add,
        div_one, one_mul, min_eq_right (by linarith), ih 2 (by omega), acfgmFixedEta_three]
    | n + 4 =>
      have hη_pos : 0 < acfgmAdaptiveEta 1 β η₁ L (n + 3) :=
        acfgmAdaptiveEta_pos zero_le_one le_rfl hη₁ hβlt hL (t := n + 3) (by omega)
      rw [acfgmAdaptiveEta_of_three_le 1 β η₁ L (by omega), show n + 4 - 1 = n + 3 by omega,
        show n + 4 - 2 = n + 2 by omega, acfgmAdaptiveTau_one_alpha_eq_fixed,
        acfgmAdaptiveTau_one_alpha_eq_fixed, acfgmFixedTau_of_two_le (by omega : 2 ≤ n + 2),
        acfgmFixedTau_of_two_le (by omega : 2 ≤ n + 3)]
      have hfrac : (((n + 2 : ℕ) : ℝ) / 2 + 1) / (((n + 3 : ℕ) : ℝ) / 2) =
          ((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) := by
        have hn3 : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp; push_cast; ring
      have h43 : ((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ 4 / 3 := by
        have hn3 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hn3]; push_cast; linarith
      rw [hfrac, min_eq_right (mul_le_mul_of_nonneg_right h43 hη_pos.le),
        minDiv_half_four_eq_eight, ih (n + 3) (by omega),
        acfgmFixedEta_of_four_le β η₁ L (t := n + 4) (by omega), show n + 4 - 1 = n + 3 by omega]

end Papers.arxiv_2310_10082
