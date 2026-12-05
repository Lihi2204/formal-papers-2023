module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06826.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2310_06826.AlternatingPaths
import Papers.arxiv_2310_06826.CriticalEdges

/-!
# Finite-Label Critical-Edge Upper Bounds (`γ(2) ≤ 1 / 4` and `γ(ℓ)` for `ℓ ≥ 3`)

Formalization under standard Lean axioms of the finite-label upper bounds on `γ(ℓ)`
(`\label{thm:l-labels}`, lines 448–465 and 628–692 of
`ECs_AP_cliques.tex`) in Endre Csóka and András Pongrácz,
*Finding cliques and dense subgraphs using edge queries* (`arXiv:2310.06826`).

## Main declarations

- `Papers.arxiv_2310_06826.cVect`, `sum_cVect_two`, `sum_cVect_of_three_le`, `labelWeight`:
  combinatorial path thresholds `c_ℓ`, sums `S_ℓ`, and exponential weights.
- `Papers.arxiv_2310_06826.gammaAt_two_le`, `gamma_two_le`, `gammaAt_le_of_three_le`,
  `gamma_le_of_three_le`, `gamma_three_le`, `gamma_four_le`: upper bounds for `ℓ ≥ 2`.
-/

public section

namespace Papers.arxiv_2310_06826

open SimpleGraph Filter

/-! ### Combinatorial Weight Vector `cVect ℓ` -/

/-- Combinatorial alternating-path threshold vector `c_ℓ` (0-indexed over `t : Fin ℓ`):
`c_2 = ![1, 1]`, and for `ℓ ≥ 3`, `c_ℓ 0 = c_ℓ (ℓ - 1) = 1`, `c_ℓ 1 = 2 ^ (ℓ - 2)`, and
`c_ℓ t = 2 ^ (ℓ - t) - 2` for `2 ≤ t ≤ ℓ - 2`. -/
def cVect (ℓ : ℕ) (t : Fin ℓ) : ℕ :=
  if ℓ = 2 then 1
  else if t.val = 0 then 1
  else if t.val = ℓ - 1 then 1
  else if t.val = 1 then 2 ^ (ℓ - 2)
  else 2 ^ (ℓ - t.val) - 2

theorem cVect_def (ℓ : ℕ) :
    cVect ℓ = fun t : Fin ℓ ↦
      if ℓ = 2 then 1
      else if t.val = 0 then 1
      else if t.val = ℓ - 1 then 1
      else if t.val = 1 then 2 ^ (ℓ - 2)
      else 2 ^ (ℓ - t.val) - 2 := by
  rfl

@[simp]
theorem cVect_two (t : Fin 2) : cVect 2 t = 1 := by simp [cVect]

theorem cVect_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : cVect ℓ ⟨0, by omega⟩ = 1 := by
  dsimp [cVect]; split_ifs <;> rfl

theorem cVect_last {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : cVect ℓ ⟨ℓ - 1, by omega⟩ = 1 := by
  dsimp [cVect]; split_ifs <;> first | rfl | omega

theorem cVect_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : cVect ℓ ⟨1, by omega⟩ = 2 ^ (ℓ - 2) := by
  dsimp [cVect]; split_ifs <;> first | rfl | omega

theorem cVect_mid {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {t : Fin ℓ} (ht2 : 2 ≤ t.val) (htL : t.val ≤ ℓ - 2) :
    cVect ℓ t = 2 ^ (ℓ - t.val) - 2 := by
  dsimp [cVect]; split_ifs <;> first | rfl | omega

/-- Every entry of `cVect ℓ` is at least `1` for `2 ≤ ℓ`. -/
theorem cVect_ge_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (t : Fin ℓ) : 1 ≤ cVect ℓ t := by
  dsimp [cVect]; split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact Nat.one_le_pow _ _ (by omega)
  · have := t.isLt
    have h4 : 4 ≤ 2 ^ (ℓ - t.val) :=
      (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Sum of `cVect 2` is `2`. -/
theorem sum_cVect_two : ∑ t : Fin 2, cVect 2 t = 2 := by simp

private theorem two_mul_add_four_le_pow (k : ℕ) : 2 * k + 4 ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; omega

private theorem two_mul_le_three_pow {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : 2 * ℓ ≤ 3 * 2 ^ (ℓ - 2) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]; omega

private theorem sum_pow_add_two_sub_two (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 ^ (j + 2) - 2) = 2 ^ (k + 2) - 2 * k - 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.exists_eq_add_of_le (two_mul_add_four_le_pow k) with ⟨m, hm⟩
    rw [Finset.sum_range_succ, ih, show k + 1 + 2 = (k + 2) + 1 by omega,
      pow_succ' 2 (k + 2), hm]
    omega

/-- Sum of `cVect ℓ` for `3 ≤ ℓ` equals `3 * 2 ^ (ℓ - 2) - 2 * ℓ + 4`. -/
theorem sum_cVect_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∑ t : Fin ℓ, cVect ℓ t = 3 * 2 ^ (ℓ - 2) - 2 * ℓ + 4 := by
  have hpowGe := two_mul_le_three_pow hℓ
  let f : ℕ → ℕ := fun i ↦
    if i = 0 then 1
    else if i = ℓ - 1 then 1
    else if i = 1 then 2 ^ (ℓ - 2)
    else 2 ^ (ℓ - i) - 2
  have hsumF : ∑ t : Fin ℓ, cVect ℓ t = ∑ i ∈ Finset.range ℓ, f i := by
    let g : ℕ → ℕ := fun i ↦ if hi : i < ℓ then cVect ℓ ⟨i, hi⟩ else 0
    rw [show ∑ t : Fin ℓ, cVect ℓ t = ∑ t : Fin ℓ, g t.val from
        Finset.sum_congr rfl fun t _ ↦ by dsimp only [g]; simp [t.isLt],
      Fin.sum_univ_eq_sum_range g ℓ]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi; dsimp only [g, cVect, f]; split_ifs <;> first | rfl | omega
  rw [hsumF]
  rcases eq_or_lt_of_le hℓ with rfl | h4
  · simp [Finset.sum_range_succ, f]
  · have hfLast : f (ℓ - 1) = 1 := by dsimp [f]; split_ifs <;> first | rfl | omega
    have hf1 : f 1 = 2 ^ (ℓ - 2) := by dsimp [f]; split_ifs <;> first | rfl | omega
    have hico : ∑ i ∈ Finset.Ico 2 (ℓ - 1), f i =
        ∑ j ∈ Finset.range (ℓ - 3), (2 ^ (j + 2) - 2) := by
      rw [Finset.sum_Ico_eq_sum_range, show ℓ - 1 - 2 = ℓ - 3 by omega,
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjLt := Finset.mem_range.mp hj
      dsimp only [f]; split_ifs <;> [omega; omega; omega; skip]
      rw [show ℓ - (2 + (ℓ - 3 - 1 - j)) = j + 2 by omega]
    conv_lhs =>
      rw [show ℓ = (ℓ - 1) + 1 by omega, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < ℓ - 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < ℓ - 1)]
    rw [show f 0 = 1 from rfl, hf1, hfLast, hico, sum_pow_add_two_sub_two]
    have hpowSub := two_mul_add_four_le_pow (ℓ - 3)
    rw [show ℓ - 3 + 2 = (ℓ - 2) + 1 by omega, pow_succ'] at hpowSub ⊢
    generalize 2 ^ (ℓ - 2) = p at hpowGe hpowSub ⊢; omega

/-! ### Exponential Edge Weights and Alternating-Path Exclusion -/

/-- Exponential label weight `0 ↦ 0` and `t + 1 ↦ ∑ s ≤ t, 2 ^ (t - s) * ε ^ s`. -/
noncomputable def labelWeight (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => ∑ s ∈ Finset.range (t + 1), (2 : ℝ) ^ (t - s) * ε ^ s

@[simp]
theorem labelWeight_zero (ε : ℝ) : labelWeight ε 0 = 0 := by rfl

theorem labelWeight_succ (ε : ℝ) (t : ℕ) :
    labelWeight ε (t + 1) = 2 * labelWeight ε t + ε ^ t := by
  cases t with
  | zero => simp [labelWeight]
  | succ t =>
    dsimp only [labelWeight]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have := Finset.mem_range.mp hs; rw [show t + 1 - s = (t - s) + 1 by omega, pow_succ']; ring

theorem labelWeight_nonneg {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) : 0 ≤ labelWeight ε t := by
  cases t with
  | zero => simp
  | succ t => exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (by positivity) (pow_nonneg hε s)

theorem labelWeight_strictMono {ε : ℝ} (hε : 0 < ε) : StrictMono (labelWeight ε) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  rw [labelWeight_succ]; have := labelWeight_nonneg hε.le t; have := pow_pos hε t; linarith

private theorem labelWeight_pair_lt {ε : ℝ} (hε : 0 < ε) {i j m₁ m₂ : ℕ}
    (hi : i < max m₁ m₂) (hj : j < max m₁ m₂) :
    labelWeight ε i + labelWeight ε j < labelWeight ε m₁ + labelWeight ε m₂ := by
  set m := max m₁ m₂; have hmono := (labelWeight_strictMono hε).monotone
  have hiLe := hmono (show i ≤ m - 1 by omega); have hjLe := hmono (show j ≤ m - 1 by omega)
  have hstep : 2 * labelWeight ε (m - 1) < labelWeight ε m := by
    have h := labelWeight_succ ε (m - 1); rw [show m - 1 + 1 = m by omega] at h
    have := pow_pos hε (m - 1); linarith
  have hmaxLe : labelWeight ε m ≤ labelWeight ε m₁ + labelWeight ε m₂ := by
    have := labelWeight_nonneg hε.le m₁; have := labelWeight_nonneg hε.le m₂
    rcases max_choice m₁ m₂ with h | h <;> simp only [m, h] <;> linarith
  linarith

private theorem sum_half_pow_one_add (n : ℕ) :
    ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ (1 + s) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, add_comm 1 n, pow_succ']; ring

private theorem sum_tail_pow_lt_one {ℓ k : ℕ} (hℓ : 3 ≤ ℓ) (hk : k ≤ ℓ - 2) :
    ∑ r ∈ Finset.Ico 1 (k + 1), (2 : ℝ) ^ (k - r) * (1 / (2 : ℝ) ^ ℓ) ^ r < 1 := by
  have hterm : ∀ r ∈ Finset.Ico 1 (k + 1),
      (2 : ℝ) ^ (k - r) * (1 / (2 : ℝ) ^ ℓ) ^ r ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ r := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    rw [one_div_pow, ← pow_mul, mul_one_div,
      show (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ r = 1 / (2 : ℝ) ^ (r + 2) by
        rw [one_div_pow, pow_add]; ring,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact_mod_cast Nat.pow_le_pow_right (by omega)
      (by have : ℓ ≤ ℓ * r := Nat.le_mul_of_pos_right ℓ (by omega); omega)
  refine (Finset.sum_le_sum hterm).trans_lt ?_
  rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range, show k + 1 - 1 = k by omega,
    sum_half_pow_one_add]
  linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]

private theorem labelWeight_one_ineq {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    labelWeight (1 / (2 : ℝ) ^ ℓ) (ℓ - 1) < (2 ^ (ℓ - 2) : ℝ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [show m + 3 - 1 = (m + 1) + 1 by omega, show m + 3 - 2 = m + 1 by omega]
  dsimp only [labelWeight]
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 2),
    Nat.sub_zero, pow_zero, mul_one]
  linarith [sum_tail_pow_lt_one (ℓ := m + 3) (k := m + 1) (by omega) (by omega)]

private theorem labelWeight_mid_ineq {ℓ t : ℕ} (hℓ : 3 ≤ ℓ) (ht2 : 2 ≤ t) (htL : t ≤ ℓ - 2) :
    ((2 ^ (ℓ - t) - 2 : ℕ) : ℝ) * labelWeight (1 / (2 : ℝ) ^ ℓ) (t - 1) +
      labelWeight (1 / (2 : ℝ) ^ ℓ) (ℓ - 1) <
      ((2 ^ (ℓ - t) - 1 : ℕ) : ℝ) * labelWeight (1 / (2 : ℝ) ^ ℓ) t := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht2; let ε : ℝ := 1 / (2 : ℝ) ^ ℓ
  have h2lt : 4 ≤ 2 ^ (ℓ - (t' + 2)) :=
    (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), show t' + 2 - 1 = t' + 1 by omega]
  push_cast
  have hl1 : labelWeight ε (ℓ - 1) =
      (∑ s ∈ Finset.range (t' + 1), (2 : ℝ) ^ (ℓ - 2 - s) * ε ^ s) +
        ∑ s ∈ Finset.Ico (t' + 1) (ℓ - 1), (2 : ℝ) ^ (ℓ - 2 - s) * ε ^ s := by
    rw [show ℓ - 1 = (ℓ - 2) + 1 by omega]; dsimp only [labelWeight]
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : t' + 1 ≤ ℓ - 2 + 1),
      show ℓ - 2 + 1 = ℓ - 1 by omega]
  have hlT1 : labelWeight ε (t' + 1) =
      ∑ s ∈ Finset.range (t' + 1), (2 : ℝ) ^ (t' - s) * ε ^ s := rfl
  have hlT : labelWeight ε (t' + 2) =
      (∑ s ∈ Finset.range (t' + 1), (2 : ℝ) ^ (t' + 1 - s) * ε ^ s) + ε ^ (t' + 1) := by
    dsimp only [labelWeight]; rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  have hprefix :
      ((2 : ℝ) ^ (ℓ - (t' + 2)) - 2) *
          (∑ s ∈ Finset.range (t' + 1), (2 : ℝ) ^ (t' - s) * ε ^ s) +
        (∑ s ∈ Finset.range (t' + 1), (2 : ℝ) ^ (ℓ - 2 - s) * ε ^ s) =
      ((2 : ℝ) ^ (ℓ - (t' + 2)) - 1) *
        (∑ s ∈ Finset.range (t' + 1), (2 : ℝ) ^ (t' + 1 - s) * ε ^ s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; have hsLt := Finset.mem_range.mp hs
    have hA : (2 : ℝ) ^ (ℓ - (t' + 2)) * (2 : ℝ) ^ (t' - s) = (2 : ℝ) ^ (ℓ - 2 - s) := by
      rw [← pow_add, show ℓ - (t' + 2) + (t' - s) = ℓ - 2 - s by omega]
    have hC : (2 : ℝ) ^ (t' + 1 - s) = 2 * (2 : ℝ) ^ (t' - s) := by
      rw [← pow_succ', show t' - s + 1 = t' + 1 - s by omega]
    rw [hC, ← hA]; ring
  set d := ℓ - t' - 3; have hdPos : 1 ≤ d := by omega
  have htailSplit : ∑ s ∈ Finset.Ico (t' + 1) (ℓ - 1), (2 : ℝ) ^ (ℓ - 2 - s) * ε ^ s =
      ε ^ (t' + 1) * ((2 : ℝ) ^ d +
        ∑ r ∈ Finset.Ico 1 (d + 1), (2 : ℝ) ^ (d - r) * ε ^ r) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : t' + 1 < ℓ - 1),
      show ℓ - 2 - (t' + 1) = d by omega, mul_add]
    congr 1; · ring
    · rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        show ℓ - 1 - (t' + 1 + 1) = d by omega, show d + 1 - 1 = d by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have := Finset.mem_range.mp hj
      rw [show ℓ - 2 - (t' + 1 + 1 + j) = d - (1 + j) by omega,
        show t' + 1 + 1 + j = (t' + 1) + (1 + j) by omega, pow_add]; ring
  have hsumLt := sum_tail_pow_lt_one hℓ (k := d) (by omega)
  have h2d : (2 : ℝ) ^ (ℓ - (t' + 2)) - 1 - (2 : ℝ) ^ d = (2 : ℝ) ^ d - 1 := by
    rw [show ℓ - (t' + 2) = d + 1 by omega, pow_succ']; ring
  have h1le2d : (1 : ℝ) ≤ (2 : ℝ) ^ d - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by omega) hdPos
    linarith
  have hpowPos : 0 < ε ^ (t' + 1) := by positivity
  have htailLt : ε ^ (t' + 1) * ((2 : ℝ) ^ d +
      ∑ r ∈ Finset.Ico 1 (d + 1), (2 : ℝ) ^ (d - r) * ε ^ r) <
      ((2 : ℝ) ^ (ℓ - (t' + 2)) - 1) * ε ^ (t' + 1) := by nlinarith
  rw [hl1, hlT1, hlT, mul_add, htailSplit]; linarith

private theorem cVect_weight_ineq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (t : Fin ℓ) (ht : 1 ≤ t.val) :
    ((cVect ℓ t : ℕ) : ℝ) * labelWeight (1 / (2 : ℝ) ^ ℓ) (t.val - 1) +
      labelWeight (1 / (2 : ℝ) ^ ℓ) (ℓ - 1) <
      ((cVect ℓ t + 1 : ℕ) : ℝ) * labelWeight (1 / (2 : ℝ) ^ ℓ) t.val := by
  let ε : ℝ := 1 / (2 : ℝ) ^ ℓ; have hεPos : 0 < ε := by positivity
  by_cases h2 : ℓ = 2
  · subst h2; obtain rfl : t = 1 := Fin.ext (by omega); simp [cVect_two, labelWeight_succ]
  · have h3 : 3 ≤ ℓ := by omega
    by_cases hlast : t.val = ℓ - 1
    · rw [show t = ⟨ℓ - 1, by omega⟩ from Fin.ext hlast, cVect_last hℓ]
      have := labelWeight_strictMono hεPos (show ℓ - 2 < ℓ - 1 by omega)
      push_cast; rw [show ℓ - 1 - 1 = ℓ - 2 by omega]; linarith
    · by_cases ht1 : t.val = 1
      · rw [show t = ⟨1, by omega⟩ from Fin.ext ht1, cVect_one h3]
        simp only [Nat.sub_self, labelWeight_zero, mul_zero, zero_add]
        have h1 : labelWeight ε 1 = 1 := by simp [labelWeight]
        have := labelWeight_one_ineq h3; rw [h1]; push_cast; dsimp [ε] at h1 ⊢; linarith
      · have ht2 : 2 ≤ t.val := by omega
        have htL : t.val ≤ ℓ - 2 := by have := t.isLt; omega
        have : 4 ≤ 2 ^ (ℓ - t.val) :=
          (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by omega) (by omega)
        rw [cVect_mid h3 ht2 htL, show 2 ^ (ℓ - t.val) - 2 + 1 = 2 ^ (ℓ - t.val) - 1 by omega]
        exact labelWeight_mid_ineq h3 ht2 htL

private noncomputable def pairWeightSum {N : ℕ} (w : VertexPair N → ℝ)
    (E : Set (Sym2 (Fin N))) : ℝ := by
  classical exact ∑ d : VertexPair N, if (d : Sym2 (Fin N)) ∈ E then w d else 0

private theorem pairWeightSum_sdiff_add {N : ℕ} (w : VertexPair N → ℝ)
    {E S : Set (Sym2 (Fin N))} (hSE : S ⊆ E) :
    pairWeightSum w (E \ S) + pairWeightSum w S = pairWeightSum w E := by
  classical dsimp only [pairWeightSum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hS : (d : Sym2 (Fin N)) ∈ S; · simp [hS, hSE hS]
  · by_cases hE : (d : Sym2 (Fin N)) ∈ E <;> simp [hS, hE]

private theorem pairWeightSum_union {N : ℕ} (w : VertexPair N → ℝ)
    {E S : Set (Sym2 (Fin N))} (hdisj : Disjoint E S) :
    pairWeightSum w (E ∪ S) = pairWeightSum w E + pairWeightSum w S := by
  classical dsimp only [pairWeightSum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hE : (d : Sym2 (Fin N)) ∈ E; · simp [hE, Set.disjoint_left.mp hdisj hE]
  · by_cases hS : (d : Sym2 (Fin N)) ∈ S <;> simp [hE, hS]

private theorem pairWeightSum_singleton {N : ℕ} (w : VertexPair N → ℝ) (e : VertexPair N) :
    pairWeightSum w {(e : Sym2 (Fin N))} = w e := by
  classical dsimp only [pairWeightSum]; simp [Subtype.coe_inj]

private theorem pairWeightSum_range {N k : ℕ} (w : VertexPair N → ℝ)
    (f : Fin k → VertexPair N) (hf : Function.Injective f) :
    pairWeightSum w (Set.range fun i ↦ (f i : Sym2 (Fin N))) = ∑ i : Fin k, w (f i) := by
  classical dsimp only [pairWeightSum]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  · intro d _ hd; split_ifs with h
    · rcases h with ⟨i, hi⟩
      exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Subtype.ext hi⟩) hd
    · rfl

private theorem matchingWeight_outward_switch {N : ℕ} (w : VertexPair N → ℝ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching)
    {m : Sym2 (Fin N)} (hm : m ∈ μ.edgeSet) {u v : Fin N} (hu : u ∈ m) (hv : v ∉ μ.verts)
    (hndm : ¬ m.IsDiag) (hnduv : ¬ s(u, v).IsDiag) :
    ∃ μ' : (⊤ : SimpleGraph (Fin N)).Subgraph,
      μ'.IsMatching ∧ μ'.edgeSet.ncard = μ.edgeSet.ncard ∧
      pairWeightSum w μ'.edgeSet + w ⟨m, hndm⟩ =
        pairWeightSum w μ.edgeSet + w ⟨s(u, v), hnduv⟩ := by
  obtain ⟨μ', hμ'M, hμ'E, hμ'C⟩ := exists_matching_outward_switch hμ hm hu hv
  have h1 := pairWeightSum_sdiff_add w (Set.singleton_subset_iff.mpr hm)
  have h2 := pairWeightSum_union w (Set.disjoint_singleton_right.mpr
    fun h ↦ hv (μ.mem_verts_of_mem_edge h.1 (Sym2.mem_mk_right u v)) :
    Disjoint (μ.edgeSet \ {m}) {s(u, v)})
  rw [← hμ'E, pairWeightSum_singleton w ⟨s(u, v), hnduv⟩] at h2
  rw [pairWeightSum_singleton w ⟨m, hndm⟩] at h1
  exact ⟨μ', hμ'M, hμ'C, by linarith⟩

private theorem matchingWeight_cycle_switch {N k : ℕ} (hk : 1 ≤ k) (w : VertexPair N → ℝ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching)
    (u v : Fin k → Fin N) (hinj : Function.Injective (Sum.elim u v))
    (hmem : ∀ i : Fin k, s(u i, v i) ∈ μ.edgeSet) :
    ∃ μ' : (⊤ : SimpleGraph (Fin N)).Subgraph,
      μ'.IsMatching ∧ μ'.edgeSet.ncard = μ.edgeSet.ncard ∧
      ∀ (huv : ∀ i, u i ≠ v i)
        (hvu : ∀ i : Fin k, v i ≠ u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩),
        pairWeightSum w μ'.edgeSet + ∑ i : Fin k, w (mkVertexPair (u i) (v i) (huv i)) =
          pairWeightSum w μ.edgeSet + ∑ i : Fin k,
            w (mkVertexPair (v i) (u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (hvu i)) := by
  obtain ⟨μ', hμ'M, _, hμ'E, hμ'C⟩ := exists_matching_cycle_switch hk hμ u v hinj hmem
  refine ⟨μ', hμ'M, hμ'C, fun huv hvu ↦ ?_⟩
  let nxt : Fin k → Fin k := fun i ↦ ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have huInj : Function.Injective u := fun _ _ h ↦ Sum.inl.inj (hinj (by simpa using h))
  have hvInj : Function.Injective v := fun _ _ h ↦ Sum.inr.inj (hinj (by simpa using h))
  have huvNe : ∀ i j : Fin k, u i ≠ v j := fun i j h ↦ by
    cases hinj (by simpa using h : Sum.elim u v (.inl i) = Sum.elim u v (.inr j))
  let oldEdge : Fin k → VertexPair N := fun i ↦ mkVertexPair (u i) (v i) (huv i)
  let newEdge : Fin k → VertexPair N := fun i ↦ mkVertexPair (v i) (u (nxt i)) (hvu i)
  have holdInj : Function.Injective oldEdge := fun i j hij ↦
    (Sym2.eq_iff.mp ((coe_mkVertexPair _ _ _).symm.trans
      ((congrArg Subtype.val hij).trans (coe_mkVertexPair _ _ _)))).elim
      (fun ⟨h1, _⟩ ↦ huInj h1) (fun ⟨h1, _⟩ ↦ (huvNe i j h1).elim)
  have hnewInj : Function.Injective newEdge := fun i j hij ↦
    (Sym2.eq_iff.mp ((coe_mkVertexPair _ _ _).symm.trans
      ((congrArg Subtype.val hij).trans (coe_mkVertexPair _ _ _)))).elim
      (fun ⟨h1, _⟩ ↦ hvInj h1) (fun ⟨h1, _⟩ ↦ (huvNe (nxt j) i h1.symm).elim)
  let oldSet := Set.range fun i : Fin k ↦ (oldEdge i : Sym2 (Fin N))
  let newSet := Set.range fun i : Fin k ↦ (newEdge i : Sym2 (Fin N))
  have holdEq : oldSet = Set.range fun i : Fin k ↦ s(u i, v i) := by ext s; simp [oldSet, oldEdge]
  have hnewEq : newSet = Set.range fun i : Fin k ↦ s(v i, u (nxt i)) := by
    ext s; simp [newSet, newEdge]
  have holdSub : oldSet ⊆ μ.edgeSet := by rw [holdEq]; rintro _ ⟨i, rfl⟩; exact hmem i
  have hdisjNew : Disjoint (μ.edgeSet \ oldSet) newSet := by
    rw [Set.disjoint_left]; rintro e ⟨he, hnot⟩ ⟨i, rfl⟩; apply hnot; rw [holdEq]; refine ⟨i, ?_⟩
    have hvi1 : v i ∈ (newEdge i : Sym2 (Fin N)) := by simp [newEdge]
    have huM := μ.mem_verts_of_mem_edge he hvi1
    have h1 := eq_matchedPairEdge_of_mem hμ huM he hvi1
    have h2 := eq_matchedPairEdge_of_mem hμ huM (m := oldEdge i)
      (by rw [coe_mkVertexPair]; exact hmem i) (by simp [oldEdge])
    exact (coe_mkVertexPair (u i) (v i) (huv i)).symm.trans
      (congrArg Subtype.val (h2.trans h1.symm))
  have h1 := pairWeightSum_sdiff_add w holdSub; have h2 := pairWeightSum_union w hdisjNew
  rw [pairWeightSum_range w oldEdge holdInj, holdEq] at h1
  rw [pairWeightSum_range w newEdge hnewInj, holdEq, hnewEq, ← hμ'E] at h2
  dsimp only [oldEdge, newEdge, nxt] at h1 h2; linarith

private theorem exists_min_weight_matching {ℓ M N : ℕ} (hMN : 2 * M ≤ N)
    (lam : VertexPair N → ℕ) :
    let w : VertexPair N → ℝ := fun e ↦ labelWeight (1 / (2 : ℝ) ^ ℓ) (lam e)
    ∃ μ : (⊤ : SimpleGraph (Fin N)).Subgraph, μ.IsMatching ∧ μ.edgeSet.ncard = M ∧
      (∀ μ' : (⊤ : SimpleGraph (Fin N)).Subgraph, μ'.IsMatching → μ'.edgeSet.ncard = M →
        pairWeightSum w μ.edgeSet ≤ pairWeightSum w μ'.edgeSet) := by
  classical
  let w : VertexPair N → ℝ := fun e ↦ labelWeight (1 / (2 : ℝ) ^ ℓ) (lam e)
  obtain ⟨μ₀, hμ₀M, hμ₀C⟩ := exists_isMatching_card_eq hMN
  obtain ⟨μ, hμMem, hμMin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun μ : (⊤ : SimpleGraph (Fin N)).Subgraph ↦
      μ.IsMatching ∧ μ.edgeSet.ncard = M)
    (fun μ ↦ pairWeightSum w μ.edgeSet)
    ⟨μ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ₀M, hμ₀C⟩⟩
  rw [Finset.mem_filter] at hμMem
  exact ⟨μ, hμMem.2.1, hμMem.2.2,
    fun μ' h1 h2 ↦ hμMin μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)⟩

private theorem minWeight_no_outward {ℓ N : ℕ} (lam : VertexPair N → ℕ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching)
    (hmin : ∀ μ' : (⊤ : SimpleGraph (Fin N)).Subgraph,
      μ'.IsMatching → μ'.edgeSet.ncard = μ.edgeSet.ncard →
      pairWeightSum (fun e ↦ labelWeight (1 / (2 : ℝ) ^ ℓ) (lam e)) μ.edgeSet ≤
        pairWeightSum (fun e ↦ labelWeight (1 / (2 : ℝ) ^ ℓ) (lam e)) μ'.edgeSet) :
    ∀ e : VertexPair N, ¬ IsOutwardCriticalEdge lam μ e := by
  let ε : ℝ := 1 / (2 : ℝ) ^ ℓ; have hεPos : 0 < ε := by positivity
  let w : VertexPair N → ℝ := fun e ↦ labelWeight ε (lam e)
  rintro ⟨s, hs⟩ hout
  induction s using Sym2.ind with | _ a b =>
    let e : VertexPair N := ⟨s(a, b), hs⟩
    rcases (isOutwardCriticalEdge_iff lam μ e).mp hout with ⟨hcrit, hnotAll⟩
    rcases (isCriticalEdge_iff lam μ e).mp hcrit with ⟨m, hm, ⟨u, hue, hum⟩, hlt⟩
    obtain ⟨v, heval⟩ : ∃ v : Fin N, s(a, b) = s(u, v) :=
      (Sym2.mem_iff.mp hue).elim (fun h ↦ ⟨b, h ▸ rfl⟩) (fun h ↦ ⟨a, h ▸ Sym2.eq_swap⟩)
    have hvNot : v ∉ μ.verts := fun hvV ↦ hnotAll fun z hz ↦ by
      change z ∈ s(a, b) at hz; rw [heval] at hz
      exact (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ μ.mem_verts_of_mem_edge hm hum) (· ▸ hvV)
    have hnduv : ¬ s(u, v).IsDiag := by rw [← heval]; exact hs
    obtain ⟨μ', hμ'M, hμ'C, hwtEq⟩ := matchingWeight_outward_switch w hμ hm hum hvNot m.2 hnduv
    have hle := hmin μ' hμ'M hμ'C; have hltW : w e < w m := labelWeight_strictMono hεPos hlt
    rw [show (⟨s(u, v), hnduv⟩ : VertexPair N) = e from Subtype.ext heval.symm] at hwtEq; linarith

private theorem minWeight_between_le {ℓ N : ℕ} (lam : VertexPair N → ℕ)
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching)
    (hmin : ∀ μ' : (⊤ : SimpleGraph (Fin N)).Subgraph,
      μ'.IsMatching → μ'.edgeSet.ncard = μ.edgeSet.ncard →
      pairWeightSum (fun e ↦ labelWeight (1 / (2 : ℝ) ^ ℓ) (lam e)) μ.edgeSet ≤
        pairWeightSum (fun e ↦ labelWeight (1 / (2 : ℝ) ^ ℓ) (lam e)) μ'.edgeSet)
    {i j : Fin ℓ} (hij : i < j) :
    (criticalEdgesBetween lam μ (labelVerts lam μ i.val) (labelVerts lam μ j.val)).ncard ≤
      2 * labelEdgeCount lam μ i.val * labelEdgeCount lam μ j.val := by
  let ε : ℝ := 1 / (2 : ℝ) ^ ℓ; have hεPos : 0 < ε := by positivity
  let w : VertexPair N → ℝ := fun e ↦ labelWeight ε (lam e)
  refine ncard_criticalEdgesBetween_le_of_no_critical_pair lam hμ (Fin.val_ne_of_ne hij.ne)
    fun e ⟨u, hu, v, hv, he⟩ ⟨hc1, hc2⟩ ↦ ?_
  have huM := ((mem_labelVerts_iff lam hμ).mp hu).1
  have hvM := ((mem_labelVerts_iff lam hμ).mp hv).1
  let u₀ := matchedNeighbor hμ huM; let v₁ := matchedNeighbor hμ hvM
  have hu₀v₀ : μ.Adj u₀ u := (matchedNeighbor_adj hμ huM).symm
  have hvv₁ : μ.Adj v v₁ := matchedNeighbor_adj hμ hvM
  have hdisj := disjoint_labelVerts lam hμ (Fin.val_ne_of_ne hij.ne)
  have hu₀Mem : u₀ ∈ labelVerts lam μ i.val := (mem_labelVerts_iff lam hμ).mpr
    ⟨matchedNeighbor_mem_verts hμ huM, by simpa [u₀] using ((mem_labelVerts_iff lam hμ).mp hu).2⟩
  have hv₁Mem : v₁ ∈ labelVerts lam μ j.val := (mem_labelVerts_iff lam hμ).mpr
    ⟨matchedNeighbor_mem_verts hμ hvM, by simpa [v₁] using ((mem_labelVerts_iff lam hμ).mp hv).2⟩
  have huvNe := hdisj.ne_of_mem hu hv; have hu₀v₁Ne := hdisj.ne_of_mem hu₀Mem hv₁Mem
  have hu₀vNe := hdisj.ne_of_mem hu₀Mem hv; have huv₁Ne := hdisj.ne_of_mem hu hv₁Mem
  let uFn : Fin 2 → Fin N := fun a ↦ if a = 0 then u₀ else v
  let vFn : Fin 2 → Fin N := fun a ↦ if a = 0 then u else v₁
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hinj : Function.Injective (Sum.elim uFn vFn) := by
    rintro (a | a) (b | b) <;> revert a b <;>
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      simp only [Fin.isValue, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, zero_ne_one, one_ne_zero, imp_false, imp_self]
    exacts [hu₀vNe, hu₀vNe.symm, μ.adj_sub hu₀v₀, hu₀v₁Ne, huvNe.symm, μ.adj_sub hvv₁,
      (μ.adj_sub hu₀v₀).symm, huvNe, hu₀v₁Ne.symm, (μ.adj_sub hvv₁).symm, huv₁Ne, huv₁Ne.symm]
  obtain ⟨μ', hμ'M, hμ'C, hwtEq⟩ := matchingWeight_cycle_switch (by omega) w hμ uFn vFn hinj
    (Fin.forall_fin_two.mpr ⟨hu₀v₀, by simp [uFn, vFn, h10, hvv₁]⟩)
  have h1 : ∀ a : Fin 2, uFn a ≠ vFn a :=
    Fin.forall_fin_two.mpr ⟨μ.adj_sub hu₀v₀, by dsimp [uFn, vFn]; exact μ.adj_sub hvv₁⟩
  have h2 : ∀ a : Fin 2, vFn a ≠ uFn ⟨(a.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ :=
    Fin.forall_fin_two.mpr ⟨huvNe, by simp [uFn, vFn, h10, hu₀v₁Ne.symm]⟩
  have hwtSpec := hwtEq h1 h2
  let m₀ := matchedPairEdge hμ huM; let m₁ := matchedPairEdge hμ hvM
  have hm₀Eq : mkVertexPair (uFn 0) (vFn 0) (h1 0) = m₀ :=
    Subtype.ext ((coe_mkVertexPair _ _ _).trans (coe_matchedPairEdge hμ huM ▸ Sym2.eq_swap))
  have hm₁Eq : mkVertexPair (uFn 1) (vFn 1) (h1 1) = m₁ :=
    Subtype.ext (by simp [uFn, vFn, h10, m₁, v₁])
  have heEq : mkVertexPair (vFn 0) (uFn ⟨((0 : Fin 2).val + 1) % 2, by omega⟩) (h2 0) = e :=
    Subtype.ext (by simpa [uFn, vFn, h10] using he.symm)
  have he'S : (matchingPair hμ e : Sym2 (Fin N)) = s(u₀, v₁) := by
    rw [coe_matchingPair, he, Sym2.map_mk, matchedInvolution_of_mem hμ huM,
      matchedInvolution_of_mem hμ hvM]
  have he'Eq : mkVertexPair (vFn 1) (uFn ⟨((1 : Fin 2).val + 1) % 2, by omega⟩) (h2 1) =
      matchingPair hμ e := Subtype.ext (by
    rw [coe_mkVertexPair, he'S]; simp [uFn, vFn, h10, u₀, v₁, Sym2.eq_swap])
  have hltM : ∀ d : VertexPair N, (d : Sym2 (Fin N)) = s(u, v) ∨
      (d : Sym2 (Fin N)) = s(u₀, v₁) → IsCriticalEdge lam μ d →
      lam d < max (lam m₀) (lam m₁) := fun d hd hc ↦ by
    rcases (isCriticalEdge_iff lam μ d).mp hc with ⟨m, hm, ⟨z, hzd, hzm⟩, hlt⟩
    have hmEq : m = m₀ ∨ m = m₁ := by
      rcases hd with h | h <;> rw [h] at hzd <;> rcases Sym2.mem_iff.mp hzd with rfl | rfl
      · exact .inl (eq_matchedPairEdge_of_mem hμ huM hm hzm)
      · exact .inr (eq_matchedPairEdge_of_mem hμ hvM hm hzm)
      · exact .inl ((eq_matchedPairEdge_of_mem hμ (matchedNeighbor_mem_verts hμ huM) hm hzm).trans
          (matchedPairEdge_matchedNeighbor hμ huM))
      · exact .inr ((eq_matchedPairEdge_of_mem hμ (matchedNeighbor_mem_verts hμ hvM) hm hzm).trans
          (matchedPairEdge_matchedNeighbor hμ hvM))
    exact hmEq.elim (· ▸ lt_of_lt_of_le hlt (le_max_left _ _))
      (· ▸ lt_of_lt_of_le hlt (le_max_right _ _))
  have hpairLt := labelWeight_pair_lt hεPos (hltM e (.inl he) hc1) (hltM _ (.inr he'S) hc2)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hm₀Eq, hm₁Eq, heEq, he'Eq] at hwtSpec
  have hle := hmin μ' hμ'M hμ'C; linarith

private theorem elim_val_inj {N m : ℕ} {S : Set (Fin N)} {u v : Fin m → S}
    (hinj : Function.Injective (Sum.elim u v)) :
    Function.Injective (Sum.elim (Subtype.val ∘ u) (Subtype.val ∘ v)) := fun a b hab ↦
  hinj (by cases a <;> cases b <;> exact Subtype.ext hab)

private theorem label_matched_eq_of_mem_labelVerts {N t : ℕ} {lam : VertexPair N → ℕ}
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching)
    {u v : Fin N} (hu : u ∈ labelVerts lam μ t) (huv : u ≠ v)
    (hed : s(u, v) ∈ μ.edgeSet) : lam (mkVertexPair u v huv) = t := by
  rcases (mem_labelVerts_iff lam hμ).mp hu with ⟨huM, huLab⟩
  rw [eq_matchedPairEdge_of_mem hμ huM (m := mkVertexPair u v huv)
    (by rw [coe_mkVertexPair]; exact hed) (by simp), huLab]

private theorem minWeight_within_le {ℓ N : ℕ} (hℓ : 2 ≤ ℓ) (lam : VertexPair N → ℕ)
    (hlam : ∀ e, lam e < ℓ) {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching)
    (hmin : ∀ μ' : (⊤ : SimpleGraph (Fin N)).Subgraph,
      μ'.IsMatching → μ'.edgeSet.ncard = μ.edgeSet.ncard →
      pairWeightSum (fun e ↦ labelWeight (1 / (2 : ℝ) ^ ℓ) (lam e)) μ.edgeSet ≤
        pairWeightSum (fun e ↦ labelWeight (1 / (2 : ℝ) ^ ℓ) (lam e)) μ'.edgeSet)
    (t : Fin ℓ) :
    (criticalEdgesWithin lam μ (labelVerts lam μ t.val)).ncard ≤
      betaAlt (cVect ℓ t) (labelEdgeCount lam μ t.val) := by
  classical
  let ε : ℝ := 1 / (2 : ℝ) ^ ℓ; have hεPos : 0 < ε := by positivity
  let w : VertexPair N → ℝ := fun e ↦ labelWeight ε (lam e)
  let Xt := labelVerts lam μ t.val; let V := {v : Fin N // v ∈ Xt}
  let R : SimpleGraph V := {
    Adj := fun a b ↦ (s(a.val, b.val) : Sym2 (Fin N)) ∈ μ.edgeSet
    symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
    loopless := ⟨fun a h ↦ μ.adj_sub (Subgraph.mem_edgeSet.mp h) rfl⟩ }
  let B : SimpleGraph V := {
    Adj := fun a b ↦ ∃ h : a.val ≠ b.val, lam (mkVertexPair a.val b.val h) < t.val
    symm := ⟨fun a b ⟨h, hlt⟩ ↦ ⟨h.symm, by rwa [← mkVertexPair_symm a.val b.val h]⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hcardV : Fintype.card V = 2 * labelEdgeCount lam μ t.val := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_labelVerts lam hμ t.val]
  have hRpm : (⊤ : R.Subgraph).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]; intro ⟨a, ha⟩
    rcases (mem_labelVerts_iff lam hμ).mp ha with ⟨haM, haLab⟩
    let b : Fin N := matchedNeighbor hμ haM
    refine ⟨⟨b, (mem_labelVerts_iff lam hμ).mpr
        ⟨matchedNeighbor_mem_verts hμ haM, by simpa [b] using haLab⟩⟩,
      by simpa [R, b] using matchedNeighbor_adj hμ haM, fun ⟨z, _⟩ hz ↦ ?_⟩
    simp only [Subgraph.top_adj, R] at hz
    exact Subtype.ext (eq_matchedNeighbor_of_adj hμ haM (Subgraph.mem_edgeSet.mp hz))
  have hdisj : Disjoint R B := by
    rw [disjoint_iff_inf_le]; rintro ⟨a, ha⟩ ⟨b, _⟩ ⟨hr, hne, hlt⟩
    rcases (mem_labelVerts_iff lam hμ).mp ha with ⟨haM, haLab⟩
    rw [eq_matchedPairEdge_of_mem hμ haM (m := mkVertexPair a b hne)
      (by simpa [R] using hr) (by simp), haLab] at hlt; omega
  have hBcard : B.edgeSet.ncard = (criticalEdgesWithin lam μ Xt).ncard := by
    refine Set.ncard_congr
      (fun s hs ↦ ⟨Sym2.map Subtype.val s, by
        induction s using Sym2.ind with | _ a b =>
          rcases hs with ⟨hne, _⟩; simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using hne⟩)
      (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
      (fun ⟨s, hs⟩ he ↦ ?_)
    · induction s using Sym2.ind with | _ a b =>
        rcases hs with ⟨hne, hlt⟩; rw [mem_criticalEdgesWithin_labelVerts_iff lam hμ]
        have heq : (⟨s(a.val, b.val), Sym2.mk_isDiag_iff.not.mpr hne⟩ : VertexPair N) =
            mkVertexPair a.val b.val hne := Subtype.ext (coe_mkVertexPair _ _ _).symm
        refine ⟨by simpa [heq] using hlt, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp (by simpa using hz) with rfl | rfl <;> exact Subtype.prop _
    · induction s using Sym2.ind with | _ u v =>
        rw [mem_criticalEdgesWithin_labelVerts_iff lam hμ] at he
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs
        have heq : (⟨s(u, v), hs⟩ : VertexPair N) = mkVertexPair u v huv :=
          Subtype.ext (coe_mkVertexPair _ _ _).symm
        exact ⟨s(⟨u, he.2 u (Sym2.mem_mk_left _ _)⟩, ⟨v, he.2 v (Sym2.mem_mk_right _ _)⟩),
          ⟨huv, heq ▸ he.1⟩, Subtype.ext (by simp)⟩
  by_cases ht0 : t.val = 0
  · have hBe : B.edgeSet = ∅ := by
      ext s; induction s using Sym2.ind with | _ a b =>
        simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨_, hlt⟩; omega
    rw [← hBcard, hBe, Set.ncard_empty]; exact Nat.zero_le _
  · have htPos : 1 ≤ t.val := by omega
    have hcyc : ¬ HasAltCycle R B := by
      rw [hasAltCycle_iff]; rintro ⟨m, hm, u, v, hinj, hred, hblue⟩
      let u' := Subtype.val ∘ u; let v' := Subtype.val ∘ v
      obtain ⟨μ', hμ'M, hμ'C, hwtEq⟩ :=
        matchingWeight_cycle_switch hm w hμ u' v' (elim_val_inj hinj) hred
      have huv : ∀ i, u' i ≠ v' i := fun i ↦ μ.adj_sub (Subgraph.mem_edgeSet.mp (hred i))
      have hvu : ∀ i : Fin m, v' i ≠ u' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
        fun i ↦ (hblue i).1
      have hwtSpec := hwtEq huv hvu
      have hltEdge : ∀ i : Fin m,
          w (mkVertexPair (v' i) (u' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (hvu i)) <
            w (mkVertexPair (u' i) (v' i) (huv i)) := fun i ↦
        labelWeight_strictMono hεPos ((hblue i).2.trans_eq
          (label_matched_eq_of_mem_labelVerts hμ (u i).property (huv i) (hred i)).symm)
      have hltSum := Finset.sum_lt_sum (fun i _ ↦ (hltEdge i).le)
        ⟨⟨0, hm⟩, Finset.mem_univ _, hltEdge _⟩
      have hle := hmin μ' hμ'M hμ'C; linarith
    have hpath : ¬ HasAltPathBlueGe R B (cVect ℓ t) := by
      rw [hasAltPathBlueGe_iff_exists_red_ended hRpm hcyc]
      rintro ⟨u, v, hinj, hred, hblue⟩
      let k := cVect ℓ t; let u' := Subtype.val ∘ u; let v' := Subtype.val ∘ v
      have hinj' := elim_val_inj hinj
      obtain ⟨μ', hμ'M, hμ'C, hwtEq⟩ :=
        matchingWeight_cycle_switch (by omega) w hμ u' v' hinj' hred
      have huv : ∀ i, u' i ≠ v' i := fun i ↦ μ.adj_sub (Subgraph.mem_edgeSet.mp (hred i))
      have hvu : ∀ i : Fin (k + 1),
          v' i ≠ u' ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ := fun i ↦ by
        by_cases hi : i.val < k
        · have hb := hblue ⟨i.val, hi⟩
          rw [show (⟨i.val, hi⟩ : Fin k).castSucc = i from Fin.ext rfl,
            show (⟨i.val, hi⟩ : Fin k).succ = ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
              from Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])] at hb
          exact hb.1
        · obtain rfl : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
          exact fun h ↦ absurd (hinj' (show Sum.elim u' v' (.inr (Fin.last k)) =
            Sum.elim u' v' (.inl ⟨(k + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) from h))
            Sum.inr_ne_inl
      have hwtSpec := hwtEq huv hvu
      have holdSum : ∑ i : Fin (k + 1), w (mkVertexPair (u' i) (v' i) (huv i)) =
          ((k + 1 : ℕ) : ℝ) * labelWeight ε t.val := by
        have hterm : ∀ i : Fin (k + 1),
            w (mkVertexPair (u' i) (v' i) (huv i)) = labelWeight ε t.val := fun i ↦ by
          dsimp [w, u', v']; rw [label_matched_eq_of_mem_labelVerts hμ (u i).property _ (hred i)]
        simp [hterm]
      have hnewSum : (∑ i : Fin (k + 1), w (mkVertexPair (v' i)
          (u' ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) (hvu i))) ≤
          ((k : ℕ) : ℝ) * labelWeight ε (t.val - 1) + labelWeight ε (ℓ - 1) := by
        rw [Fin.sum_univ_castSucc]; refine add_le_add ?_ ?_
        · refine (Finset.sum_le_sum (g := fun _ ↦ labelWeight ε (t.val - 1))
              fun i _ ↦ ?_).trans_eq (by simp)
          obtain ⟨hvuB, hltB⟩ := hblue i
          have hmod : (⟨(i.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
              i.succ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])
          have heqPair : mkVertexPair (v' i.castSucc)
              (u' ⟨(i.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) (hvu i.castSucc) =
              mkVertexPair (v i.castSucc).val (u i.succ).val hvuB :=
            Subtype.ext (by rw [coe_mkVertexPair, coe_mkVertexPair, hmod]; rfl)
          exact (labelWeight_strictMono hεPos).monotone
            (Nat.le_pred_of_lt ((congrArg lam heqPair).trans_lt hltB))
        · exact (labelWeight_strictMono hεPos).monotone (Nat.le_pred_of_lt (hlam _))
      have hstrict := cVect_weight_ineq hℓ t htPos; have hle := hmin μ' hμ'M hμ'C; linarith
    rw [← hBcard]; exact card_edgeSet_le_betaAlt hcardV hRpm hdisj hcyc hpath

private theorem cast_two_mul_choose_two_prod {M : ℕ} (hM : 1 ≤ M) :
    (((2 * M).choose 2 : ℕ) : ℝ) = (M : ℝ) * (2 * (M : ℝ) - 1) := by
  rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * M)]; push_cast; rfl

private theorem tendsto_add_div_two_mul_sub_one (B C : ℝ) :
    Tendsto (fun M : ℕ ↦ B + C / (2 * (M : ℝ) - 1)) atTop (nhds B) := by
  have hlin : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ) - 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
  simpa [div_eq_mul_inv, sub_eq_add_neg] using
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlin))

private theorem gammaAt_le_of_cVect {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      gammaAt (ℓ : ℕ∞) M ≤
        1 / 2 - 1 / (2 * ((∑ t : Fin ℓ, cVect ℓ t : ℕ) : ℝ)) + (C + 1) / (2 * (M : ℝ) - 1) := by
  have hCex : ∀ t : Fin ℓ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ,
      (betaAlt (cVect ℓ t) x : ℝ) ≤
        (1 - 1 / (cVect ℓ t : ℝ)) * (x : ℝ) ^ 2 + C * (x : ℝ) := fun t ↦
    let ⟨C, hCnn, hC⟩ := lem_alter_bounds (cVect_ge_one hℓ t)
    ⟨C, hCnn, fun x ↦ by have := (abs_le.mp (hC x)).2; linarith⟩
  choose Ct hCtnn hCt using hCex
  let C : ℝ := ∑ t : Fin ℓ, Ct t
  refine ⟨C, Finset.sum_nonneg fun t _ ↦ hCtnn t, fun M hM1 ↦ ?_⟩
  refine gammaAt_le_of_forall_matching (by exact_mod_cast (by omega : 1 ≤ ℓ))
    fun N hN lam hlam ↦ ?_
  have hlamNat : ∀ e : VertexPair N, lam e < ℓ := fun e ↦ ENat.natCast_lt_natCast.mp (hlam e)
  obtain ⟨μ, hμ, hcard, hmin⟩ := exists_min_weight_matching (ℓ := ℓ) hN lam
  refine ⟨μ, hμ, hcard, ?_⟩
  have hwithinR : ∀ t : Fin ℓ,
      ((criticalEdgesWithin lam μ (labelVerts lam μ t.val)).ncard : ℝ) ≤
        (1 - 1 / (cVect ℓ t : ℝ)) * (labelEdgeCount lam μ t.val : ℝ) ^ 2 +
          C * (labelEdgeCount lam μ t.val : ℝ) := fun t ↦ by
    have h1 : ((criticalEdgesWithin lam μ (labelVerts lam μ t.val)).ncard : ℝ) ≤
        (betaAlt (cVect ℓ t) (labelEdgeCount lam μ t.val) : ℝ) := by
      exact_mod_cast minWeight_within_le hℓ lam hlamNat hμ
        (fun μ' h1 h2 ↦ hmin μ' h1 (h2.trans hcard)) t
    have h2 := hCt t (labelEdgeCount lam μ t.val)
    have hleC : Ct t ≤ C := Finset.single_le_sum (fun s _ ↦ hCtnn s) (Finset.mem_univ t)
    have hxnn : (0 : ℝ) ≤ (labelEdgeCount lam μ t.val : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hw := lem_weights (by omega : 1 ≤ ℓ) hlamNat hμ hcard (cVect ℓ) (cVect_ge_one hℓ) C
    (minWeight_no_outward lam hμ (fun μ' h1 h2 ↦ hmin μ' h1 (h2.trans hcard)))
    (fun i j hij ↦ minWeight_between_le lam hμ (fun μ' h1 h2 ↦ hmin μ' h1 (h2.trans hcard)) hij)
    hwithinR
  have hchooseEq := cast_two_mul_choose_two_prod hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have h2Mpos : (0 : ℝ) < 2 * (M : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1]
  rw [criticalRatio_apply]
  refine (div_le_div_of_nonneg_right hw (by rw [hchooseEq]; positivity)).trans_eq ?_
  rw [hchooseEq, div_eq_iff (mul_ne_zero hMpos.ne' h2Mpos.ne')]
  have hne : 2 * (M : ℝ) - 1 ≠ 0 := h2Mpos.ne'; field_simp

/-- Finite-`M` upper bound `gammaAt 2 M ≤ 1 / 4 + C / (2 * M - 1)`. -/
theorem gammaAt_two_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → gammaAt 2 M ≤ 1 / 4 + C / (2 * (M : ℝ) - 1) := by
  obtain ⟨C, _, hC⟩ := gammaAt_le_of_cVect (ℓ := 2) le_rfl
  refine ⟨C + 1, by linarith, fun M hM ↦ ?_⟩
  have h := hC M hM; rw [sum_cVect_two] at h; norm_num at h ⊢; exact h

/-- Upper bound `γ(2) ≤ 1 / 4`. -/
theorem gamma_two_le : gamma 2 ≤ 1 / 4 := by
  obtain ⟨C, _, hC⟩ := gammaAt_two_le; have htend := tendsto_add_div_two_mul_sub_one (1 / 4) C
  rw [gamma_of_one_le (by norm_num)]
  exact (limsup_le_limsup (eventually_atTop.mpr ⟨1, hC⟩) (isCoboundedUnder_le_gammaAt 2)
    htend.isBoundedUnder_le).trans htend.limsup_eq.le

/-- Finite-`M` upper bound for `3 ≤ ℓ` matching `sum_cVect_of_three_le`. -/
theorem gammaAt_le_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      gammaAt (ℓ : ℕ∞) M ≤
        1 / 2 - 1 / (3 * (2 : ℝ) ^ (ℓ - 1) - 4 * (ℓ : ℝ) + 8) + C / (2 * (M : ℝ) - 1) := by
  obtain ⟨C, _, hC⟩ := gammaAt_le_of_cVect (ℓ := ℓ) (by omega)
  refine ⟨C + 1, by linarith, fun M hM ↦ ?_⟩
  have h := hC M hM; rw [sum_cVect_of_three_le hℓ] at h
  have hcast : (((3 * 2 ^ (ℓ - 2) - 2 * ℓ + 4 : ℕ) : ℝ)) =
      3 * (2 : ℝ) ^ (ℓ - 2) - 2 * (ℓ : ℝ) + 4 := by
    rw [Nat.cast_add, Nat.cast_sub (two_mul_le_three_pow hℓ)]; push_cast; rfl
  have hmul : 2 * (3 * (2 : ℝ) ^ (ℓ - 2) - 2 * (ℓ : ℝ) + 4) =
      3 * (2 : ℝ) ^ (ℓ - 1) - 4 * (ℓ : ℝ) + 8 := by
    rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ']; ring
  rwa [hcast, hmul] at h

/-- Upper bound `γ(ℓ) ≤ 1 / 2 - 1 / (3 * 2 ^ (ℓ - 1) - 4 * ℓ + 8)` for `3 ≤ ℓ`. -/
theorem gamma_le_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    gamma (ℓ : ℕ∞) ≤ 1 / 2 - 1 / (3 * (2 : ℝ) ^ (ℓ - 1) - 4 * (ℓ : ℝ) + 8) := by
  obtain ⟨C, _, hC⟩ := gammaAt_le_of_three_le hℓ
  have htend := tendsto_add_div_two_mul_sub_one
    (1 / 2 - 1 / (3 * (2 : ℝ) ^ (ℓ - 1) - 4 * (ℓ : ℝ) + 8)) C
  rw [gamma_of_one_le (by exact_mod_cast (by omega : 1 ≤ ℓ))]
  exact (limsup_le_limsup (eventually_atTop.mpr ⟨1, hC⟩) (isCoboundedUnder_le_gammaAt _)
    htend.isBoundedUnder_le).trans htend.limsup_eq.le

/-- Upper bound `γ(3) ≤ 3 / 8`. -/
theorem gamma_three_le : gamma 3 ≤ 3 / 8 := by
  simpa using (gamma_le_of_three_le (ℓ := 3) le_rfl).trans_eq (by norm_num)

/-- Upper bound `γ(4) ≤ 7 / 16`. -/
theorem gamma_four_le : gamma 4 ≤ 7 / 16 := by
  simpa using (gamma_le_of_three_le (ℓ := 4) (by omega)).trans_eq (by norm_num)

end Papers.arxiv_2310_06826
