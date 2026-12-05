module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11446.AsymptoticLowerBound
public import Papers.arxiv_2312_11446.BadChoiceReduction
public import Papers.arxiv_2312_11446.OptimalSplitsCases

import Mathlib.Data.Nat.Log
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# Exact Optimal Splits, Asymptotics of `H_2(m, α)`, and Optimality Conjectures

This module completes the proof that `optimalSplitPart m α` achieves `H_2(m, α)` for every `m ≥ 3`
and `α ≥ 2`, establishes the dyadic-sum upper bound `h_2(m, α) ≤ g(⌊log_2 m⌋, α)` for `m ∉ {3,6,7}`
with exact equality characterization `(m = 5 ∧ α = 2) ∨ ∃ k, m = 2^k`, proves the asymptotic limit
`lim_{m → ∞} 2 H_2(m, α) / (m α^m) = λ(α)` for `α ≥ 2`, and formalizes the 2-recursive optimality
conjectures and their consequences for `H(m, α)` and `forb(m, 3, M)` from Wallace Peaslee, Attila
Sali, and Jun Yan, *An intermediate case of exponential multivalued forbidden matrix configuration*
(`arXiv:2312.11446v1`), under standard Lean axioms.

## Main declarations

- `maxTwoRecWeight_eq_dyadic_split_of_ne_six`, `maxTwoRecWeight_eq_optimal_split`,
  `normTwoRecWeight_eq_dyadic_split_of_ne_six`, `normTwoRecWeight_eq_optimal_split`,
  `normTwoRecWeight_pow_two`: exact optimal splits for all `m ≥ 3` and `α ≥ 2`.
- `dyadicExpTwo`, `dyadicExpTwo_spec`, `dyadicExpTwo_unique`,
  `normTwoRecWeight_two_eq_optimal_split`, `normTwoRecWeight_two_two_split`,
  `maxTwoRecWeight_two_recurrence_exact`, `maxTwoRecWeight_two_eq_optimal_split`: exact `α = 2`
  dyadic exponent for `m ≥ 2` and recurrences for `h_2(m, 2)` (`m ≥ 2`, `m ≠ 6`) and `H_2(m, 2)`.
- `normTwoRecWeight_le_dyadicSum_log`, `normTwoRecWeight_eq_dyadicSum_log_iff`,
  `normTwoRecWeight_two_le_dyadicSum_log`, `normTwoRecWeight_two_eq_dyadicSum_log_iff`,
  `limsup_normTwoRecWeight`, `limsup_normTwoRecWeight_two`: dyadic partial-sum upper bound,
  equality characterization, and `limsup` evaluation.
- `tendsto_normTwoRecWeight`, `tendsto_maxTwoRecWeight_div`, `tendsto_maxTwoRecWeight_two_div`:
  exact asymptotic limits `lim_{m → ∞} 2 H_2(m, α) / (m α^m) = λ(α)` (`α ≥ 2`) and
  `lim_{m → ∞} H_2(m, 2) / (m 2^(m - 1)) = λ(2)`.
- `TwoRecOptimalityAtTwo`, `forb_three_targetM_eq_of_twoRecOptimalityAtTwo`,
  `tendsto_maxTCMWeight_two_div_of_twoRecOptimalityAtTwo`,
  `tendsto_forb_three_targetM_of_twoRecOptimalityAtTwo`, `TwoRecOptimalityGeTwo`,
  `tendsto_maxTCMWeight_div_of_twoRecOptimalityGeTwo`: 2-recursive optimality conjectures and their
  consequences.

## Source correspondence

- Theorem 1.9 (`thm:lowerbds`, `mainr_3.tex`): `maxTwoRecWeight_two_recurrence_exact`,
  `maxTwoRecWeight_two_eq_optimal_split`, `tendsto_maxTwoRecWeight_two_div`.
- Conjecture 1.10 (`conj`, `mainr_3.tex`): `TwoRecOptimalityAtTwo`,
  `forb_three_targetM_eq_of_twoRecOptimalityAtTwo`,
  `tendsto_maxTCMWeight_two_div_of_twoRecOptimalityAtTwo`,
  `tendsto_forb_three_targetM_of_twoRecOptimalityAtTwo`.
- Theorem 5.4 (`optimalsplit`, `mainr_3.tex`): `dyadicExpTwo`, `dyadicExpTwo_spec`,
  `dyadicExpTwo_unique`, `normTwoRecWeight_two_eq_optimal_split`, `normTwoRecWeight_two_two_split`.
- Lemma 5.5 (`fleqg`, `mainr_3.tex`): `normTwoRecWeight_two_le_dyadicSum_log`,
  `normTwoRecWeight_two_eq_dyadicSum_log_iff`, `limsup_normTwoRecWeight_two`,
  `normTwoRecWeight_le_dyadicSum_log`, `normTwoRecWeight_eq_dyadicSum_log_iff`.
- Theorem 6.2 (`generallower`, `mainr_3.tex`): `maxTwoRecWeight_eq_optimal_split`,
  `maxTwoRecWeight_eq_dyadic_split_of_ne_six`, `tendsto_maxTwoRecWeight_div`.
- Conjecture 6.3 (`mainr_3.tex`, p. 25): `TwoRecOptimalityGeTwo`,
  `tendsto_maxTCMWeight_div_of_twoRecOptimalityGeTwo`.

## Formalization Notes

- For `m = 6` in Theorem 1.9 (`arXiv:2312.11446v1`, p. 3, l. 135) and Theorem 6.2 (p. 25, l. 1246),
  `k(6) = 3` (`2 ≤ α < √2 + 1`) and `k(6) = 4` (`α ≥ √2 + 1`) denote the optimal part sizes `s`
  rather than exponents `2 ^ k` (see `OptimalSplitsBase.lean` for `optimalSplitPart` and explicit
  counterexamples `thm_lowerbds_six_exp_counterexample` and
  `thm_generallower_six_exp_counterexample`).
-/

public section

open Filter Set Finset
open scoped Topology

namespace Papers.arxiv_2312_11446

/-! ### Exact optimal splits for `H_2(m, α)` and `h_2(m, α)` (`α ≥ 2`) -/

section OptimalSplitTheorems

private lemma maxTwoRecWeight_eq_of_majorTerm_eq {n x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : x + y = n) {α : ℝ} (hα : α ≠ 0)
    (hEq : majorTerm n α = majorTerm x α + majorTerm y α + minorTerm x y α) :
    maxTwoRecWeight n α =
      maxTwoRecWeight x α * α ^ y + maxTwoRecWeight y α * α ^ x + (x : ℝ) * (y : ℝ) := by
  have hx_ne : (x : ℝ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
  have hy_ne : (y : ℝ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow_ne : α ^ n ≠ 0 := pow_ne_zero n hα
  rw [majorTerm_def, majorTerm_def, majorTerm_def, minorTerm_def,
    normTwoRecWeight_def, normTwoRecWeight_def, normTwoRecWeight_def, hxy] at hEq
  have hcancel {z : ℕ} (hz : (z : ℝ) ≠ 0) (A B : ℝ) :
      (z : ℝ) * (A / ((z : ℝ) * B)) = A / B := by
    by_cases hB : B = 0
    · simp [hB]
    · field_simp [hz, hB]
  have h1 : 2 * maxTwoRecWeight n α / α ^ n =
      2 * maxTwoRecWeight x α / α ^ x + 2 * maxTwoRecWeight y α / α ^ y +
        2 * (x : ℝ) * (y : ℝ) / α ^ n := by
    rwa [hcancel hn_ne, hcancel hx_ne, hcancel hy_ne] at hEq
  have hmul := congrArg (fun z ↦ z * (α ^ n / 2)) h1
  have hpx : α ^ n = α ^ x * α ^ y := by rw [← hxy, pow_add]
  have hp_x_ne : α ^ x ≠ 0 := pow_ne_zero x hα
  have hp_y_ne : α ^ y ≠ 0 := pow_ne_zero y hα
  have hLHS : (2 * maxTwoRecWeight n α / α ^ n) * (α ^ n / 2) = maxTwoRecWeight n α := by
    field_simp [hpow_ne]
  have hRHS : (2 * maxTwoRecWeight x α / α ^ x + 2 * maxTwoRecWeight y α / α ^ y +
      2 * (x : ℝ) * (y : ℝ) / α ^ n) * (α ^ n / 2) =
      maxTwoRecWeight x α * α ^ y + maxTwoRecWeight y α * α ^ x + (x : ℝ) * (y : ℝ) := by
    rw [hpx]
    field_simp [hp_x_ne, hp_y_ne]
  rwa [hLHS, hRHS] at hmul

private lemma majorTerm_eq_dyadic_of_ne_six {m : ℕ} (hm : 3 ≤ m) (hm6 : m ≠ 6)
    {α : ℝ} (hα : 2 ≤ α) :
    majorTerm m α =
      majorTerm (2 ^ dyadicExp m) α + majorTerm (m - 2 ^ dyadicExp m) α +
        minorTerm (2 ^ dyadicExp m) (m - 2 ^ dyadicExp m) α := by
  have hpos : 0 < α := by linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm48 : m ≤ 48
    · have hEq := maxTwoRecWeight_eq_optimal_split_le_48 hm hm48 hα
      rw [optimalSplitPart_of_ne_six hm6] at hEq
      have hlt : 2 ^ dyadicExp m < m := two_pow_dyadicExp_lt hm
      exact majorTerm_eq_split_of_maxTwoRecWeight (Nat.one_le_pow _ 2 (by decide))
        (by omega) (by omega) hpos.ne' hEq
    · set k := dyadicExp m with hk_def
      have hk5 : 5 ≤ k := by
        rw [hk_def, dyadicExp_def]
        have h16 : 2 ^ 4 ≤ m / 3 := by omega
        have hlog : 4 ≤ Nat.log 2 (m / 3) := Nat.le_log_of_pow_le (by decide) h16
        omega
      have hspec := dyadicExp_spec hm
      rw [← hk_def] at hspec
      have hlo : 3 * 2 ^ (k - 1) ≤ m := by
        obtain ⟨d, hd⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
        rw [hd] at hspec ⊢
        have hp : 2 ^ (d + 1) + 2 ^ d = 3 * 2 ^ d := by ring
        simp only [Nat.add_sub_cancel] at hspec ⊢
        omega
      have hhi : m < 3 * 2 ^ k := by
        have hp : 2 ^ k + 2 ^ (k + 1) = 3 * 2 ^ k := by ring
        omega
      have hlt : 2 ^ k < m := two_pow_dyadicExp_lt hm
      refine le_antisymm ?_ ?_
      · obtain ⟨b, a, ha1, hab_le, hba, hmax⟩ := exists_split_maxTwoRecWeight hm hpos.le
        have hab : a + b = m := by omega
        have hm_eq : majorTerm m α = majorTerm a α + majorTerm b α + minorTerm a b α := by
          refine majorTerm_eq_split_of_maxTwoRecWeight ha1 (by omega) hab hpos.ne' ?_
          linarith
        rw [hm_eq]
        exact majorTerm_split_le_dyadic_of_ge_five hk5 hα hlo hhi ha1 hab_le hab
          (fun n hn3 hn_lt hn6 ↦ ih n hn_lt hn3 hn6)
      · exact majorTerm_ge_split (Nat.one_le_pow _ 2 (by decide)) (by omega) (by omega) hpos

/-- For every `m ≥ 3` with `m ≠ 6` and every `α ≥ 2`, `H_2(m, α)` is achieved by the dyadic split
`(2 ^ dyadicExp m, m - 2 ^ dyadicExp m)`. -/
theorem maxTwoRecWeight_eq_dyadic_split_of_ne_six {m : ℕ} (hm : 3 ≤ m) (hm6 : m ≠ 6)
    {α : ℝ} (hα : 2 ≤ α) :
    maxTwoRecWeight m α =
      maxTwoRecWeight (2 ^ dyadicExp m) α * α ^ (m - 2 ^ dyadicExp m) +
        maxTwoRecWeight (m - 2 ^ dyadicExp m) α * α ^ (2 ^ dyadicExp m) +
        ((2 ^ dyadicExp m : ℕ) : ℝ) * ((m - 2 ^ dyadicExp m : ℕ) : ℝ) := by
  have hpos : 0 < α := by linarith
  have hlt : 2 ^ dyadicExp m < m := two_pow_dyadicExp_lt hm
  exact maxTwoRecWeight_eq_of_majorTerm_eq (Nat.one_le_pow _ 2 (by decide)) (by omega)
    (by omega) hpos.ne' (majorTerm_eq_dyadic_of_ne_six hm hm6 hα)

/-- For every `m ≥ 3` and `α ≥ 2`, `H_2(m, α)` is achieved by splitting `m` into
`optimalSplitPart m α` and `m - optimalSplitPart m α`. -/
theorem maxTwoRecWeight_eq_optimal_split {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα : 2 ≤ α) :
    maxTwoRecWeight m α =
      maxTwoRecWeight (optimalSplitPart m α) α * α ^ (m - optimalSplitPart m α) +
        maxTwoRecWeight (m - optimalSplitPart m α) α * α ^ optimalSplitPart m α +
        (optimalSplitPart m α : ℝ) * ((m - optimalSplitPart m α : ℕ) : ℝ) := by
  by_cases hm6 : m = 6
  · subst hm6
    exact maxTwoRecWeight_eq_optimal_split_le_48 (by decide) (by decide) hα
  · rw [optimalSplitPart_of_ne_six hm6]
    exact maxTwoRecWeight_eq_dyadic_split_of_ne_six hm hm6 hα

/-- Normalized optimal split formula for `h_2(m, α)` when `m ≥ 3`, `m ≠ 6`, and `α ≥ 2`. -/
theorem normTwoRecWeight_eq_dyadic_split_of_ne_six {m : ℕ} (hm : 3 ≤ m) (hm6 : m ≠ 6)
    {α : ℝ} (hα : 2 ≤ α) :
    normTwoRecWeight m α =
      ((2 ^ dyadicExp m : ℕ) : ℝ) * normTwoRecWeight (2 ^ dyadicExp m) α / m +
        ((m - 2 ^ dyadicExp m : ℕ) : ℝ) * normTwoRecWeight (m - 2 ^ dyadicExp m) α / m +
        2 * ((2 ^ dyadicExp m : ℕ) : ℝ) * ((m - 2 ^ dyadicExp m : ℕ) : ℝ) /
          ((m : ℝ) * α ^ m) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hmaj := majorTerm_eq_dyadic_of_ne_six hm hm6 hα
  rw [majorTerm_def, majorTerm_def, majorTerm_def, minorTerm_def,
    show 2 ^ dyadicExp m + (m - 2 ^ dyadicExp m) = m by
      have := two_pow_dyadicExp_lt hm; omega] at hmaj
  have hdiv := congrArg (fun z ↦ z / (m : ℝ)) hmaj
  rw [mul_div_cancel_left₀ _ hm_ne] at hdiv
  rw [hdiv]
  field_simp [hm_ne]

/-- Normalized optimal split formula for `h_2(m, α)` for all `m ≥ 3` and `α ≥ 2` using
`optimalSplitPart m α`. -/
theorem normTwoRecWeight_eq_optimal_split {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα : 2 ≤ α) :
    normTwoRecWeight m α =
      (optimalSplitPart m α : ℝ) * normTwoRecWeight (optimalSplitPart m α) α / m +
        ((m - optimalSplitPart m α : ℕ) : ℝ) *
          normTwoRecWeight (m - optimalSplitPart m α) α / m +
        2 * (optimalSplitPart m α : ℝ) * ((m - optimalSplitPart m α : ℕ) : ℝ) /
          ((m : ℝ) * α ^ m) := by
  have hpos : 0 < α := by linarith
  set s := optimalSplitPart m α
  have hs1 : 1 ≤ s := one_le_optimalSplitPart m α
  have hslt : s < m := optimalSplitPart_lt hm α
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hmaj := majorTerm_eq_split_of_maxTwoRecWeight hs1 (by omega) (show s + (m - s) = m by omega)
    hpos.ne' (maxTwoRecWeight_eq_optimal_split hm hα)
  rw [majorTerm_def, majorTerm_def, majorTerm_def, minorTerm_def,
    show s + (m - s) = m by omega] at hmaj
  have hdiv := congrArg (fun z ↦ z / (m : ℝ)) hmaj
  rw [mul_div_cancel_left₀ _ hm_ne] at hdiv
  rw [hdiv]
  field_simp [hm_ne]

/-- Exact normalized weight on powers of two: for every `k : ℕ` and `α ≥ 2`,
`h_2(2^k, α) = g(k, α) = ∑_{j=1}^k 2^(j-1) / α^(2^j)`. -/
theorem normTwoRecWeight_pow_two (k : ℕ) {α : ℝ} (hα : 2 ≤ α) :
    normTwoRecWeight (2 ^ k) α = dyadicSum k α := by
  have hpos : 0 < α := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | r
    · simp [dyadicSum_succ, normTwoRecWeight_two hpos.ne']
    · have hk2 : 2 ≤ r + 2 := by omega
      have hm3 : 3 ≤ 2 ^ (r + 2) := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        have hp : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
        omega
      have hm6 : 2 ^ (r + 2) ≠ 6 := by
        rcases r with _ | r'
        · decide
        · have h1 : 1 ≤ 2 ^ r' := Nat.one_le_pow r' 2 (by decide)
          have hp : 2 ^ (r' + 1 + 2) = 8 * 2 ^ r' := by ring
          omega
      have hexp : dyadicExp (2 ^ (r + 2)) = r + 1 := by
        simpa using dyadicExp_pow_two hk2
      have hsub : 2 ^ (r + 2) - 2 ^ (r + 1) = 2 ^ (r + 1) := by
        have hp : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by ring
        omega
      rw [normTwoRecWeight_eq_dyadic_split_of_ne_six hm3 hm6 hα, hexp, hsub, ih,
        dyadicSum_succ (r + 1) α]
      have hp1 : ((2 ^ (r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1) := by push_cast; rfl
      have hp2 : ((2 ^ (r + 2) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (r + 1) := by push_cast; ring
      rw [hp1, hp2]
      have h2r_ne : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
      have hαp_ne : α ^ (2 ^ (r + 2)) ≠ 0 := pow_ne_zero _ hpos.ne'
      field_simp [h2r_ne, hαp_ne]
      ring

/-- For `2 ≤ m`, `dyadicExpTwo m` (`k` in Theorem 5.4, `mainr_3.tex:1018`) is the unique integer
satisfying `2 ^ k + 2 ^ (k - 1) ≤ m < 2 ^ k + 2 ^ (k + 1)` in `ℝ`, extending `dyadicExp` (`3 ≤ m`)
with `dyadicExpTwo 2 = 0`. -/
def dyadicExpTwo (m : ℕ) : ℕ :=
  Nat.log 2 (2 * m / 3)

theorem dyadicExpTwo_def (m : ℕ) : dyadicExpTwo m = Nat.log 2 (2 * m / 3) := by rfl

theorem dyadicExpTwo_two : dyadicExpTwo 2 = 0 := by decide

theorem dyadicExpTwo_eq_dyadicExp {m : ℕ} (hm : 3 ≤ m) : dyadicExpTwo m = dyadicExp m := by
  set l := Nat.log 2 (m / 3)
  have hm3 : m / 3 ≠ 0 := by omega
  have hlo : 2 ^ l ≤ m / 3 := Nat.pow_log_le_self 2 hm3
  have hhi : m / 3 < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide) (m / 3)
  have hp1 : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
  have hp2 : 2 ^ (l + 1 + 1) = 4 * 2 ^ l := by ring
  rw [dyadicExpTwo_def, dyadicExp_def]
  change Nat.log 2 (2 * m / 3) = l + 1
  exact Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨by omega, by omega⟩

theorem dyadicExpTwo_spec {m : ℕ} (hm : 2 ≤ m) :
    (2 : ℝ) ^ (dyadicExpTwo m : ℤ) + (2 : ℝ) ^ ((dyadicExpTwo m : ℤ) - 1) ≤ (m : ℝ) ∧
      (m : ℝ) < (2 : ℝ) ^ (dyadicExpTwo m : ℤ) + (2 : ℝ) ^ ((dyadicExpTwo m : ℤ) + 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · rw [dyadicExpTwo_two]
    norm_num
  · rw [dyadicExpTwo_eq_dyadicExp hm3]
    set k := dyadicExp m
    have hk1 : 1 ≤ k := one_le_dyadicExp m
    have hspec := dyadicExp_spec hm3
    have h1 : (2 : ℝ) ^ (k : ℤ) = ((2 ^ k : ℕ) : ℝ) := by rw [zpow_natCast]; push_cast; rfl
    have h2 : (2 : ℝ) ^ ((k : ℤ) - 1) = ((2 ^ (k - 1) : ℕ) : ℝ) := by
      rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]; push_cast; rfl
    have h3 : (2 : ℝ) ^ ((k : ℤ) + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast]; push_cast; rfl
    rw [h1, h2, h3]
    exact_mod_cast hspec

theorem dyadicExpTwo_unique {m : ℕ} (hm : 2 ≤ m) {k : ℤ}
    (hlo : (2 : ℝ) ^ k + (2 : ℝ) ^ (k - 1) ≤ (m : ℝ))
    (hhi : (m : ℝ) < (2 : ℝ) ^ k + (2 : ℝ) ^ (k + 1)) :
    k = (dyadicExpTwo m : ℤ) := by
  set k₀ : ℤ := (dyadicExpTwo m : ℤ)
  obtain ⟨hlo₀, hhi₀⟩ := dyadicExpTwo_spec hm
  have hmono {i j : ℤ} (hij : i ≤ j) :
      (2 : ℝ) ^ i + (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ j + (2 : ℝ) ^ (j - 1) :=
    add_le_add (zpow_le_zpow_right₀ (by norm_num) hij)
      (zpow_le_zpow_right₀ (by norm_num) (by omega))
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep := hmono (show k + 1 ≤ k₀ by omega)
    rw [add_sub_cancel_right, add_comm] at hstep
    linarith
  · have hstep := hmono (show k₀ + 1 ≤ k by omega)
    rw [add_sub_cancel_right, add_comm] at hstep
    linarith

/-- Explicit `m = 2` (`k = 0`, `2^0 = 1`) instance of the normalized `α = 2` optimal split
formula. -/
theorem normTwoRecWeight_two_two_split :
    ((2 : ℝ) ^ (0 : ℤ) + (2 : ℝ) ^ ((0 : ℤ) - 1) ≤ (2 : ℝ) ∧
        (2 : ℝ) < (2 : ℝ) ^ (0 : ℤ) + (2 : ℝ) ^ ((0 : ℤ) + 1)) ∧
      normTwoRecWeight 2 2 =
        (2 : ℝ) ^ 0 * normTwoRecWeight (2 ^ 0) 2 / 2 +
          ((2 - 2 ^ 0 : ℕ) : ℝ) * normTwoRecWeight (2 - 2 ^ 0) 2 / 2 +
          (2 : ℝ) ^ 0 * ((2 - 2 ^ 0 : ℕ) : ℝ) / ((2 : ℝ) * (2 : ℝ) ^ (2 - 1)) := by
  refine ⟨by norm_num, ?_⟩
  rw [normTwoRecWeight_two_val_two]
  simp only [pow_zero, Nat.reduceSub, normTwoRecWeight_one]
  norm_num

/-- **Theorem 5.4 (`optimalsplit`, `mainr_3.tex:1017`)**: normalized optimal split formula at
`α = 2` for every `m ≥ 2` with `m ≠ 6`, where `k = dyadicExpTwo m` is the unique integer satisfying
`2^k + 2^(k-1) ≤ m < 2^k + 2^(k+1)`. -/
theorem normTwoRecWeight_two_eq_optimal_split {m : ℕ} (hm : 2 ≤ m) (hm6 : m ≠ 6) :
    let k := dyadicExpTwo m
    normTwoRecWeight m 2 =
      (2 : ℝ) ^ k * normTwoRecWeight (2 ^ k) 2 / (m : ℝ) +
        ((m - 2 ^ k : ℕ) : ℝ) * normTwoRecWeight (m - 2 ^ k) 2 / (m : ℝ) +
        (2 : ℝ) ^ k * ((m - 2 ^ k : ℕ) : ℝ) / ((m : ℝ) * (2 : ℝ) ^ (m - 1)) := by
  dsimp only
  rcases eq_or_lt_of_le hm with rfl | hm3
  · rw [dyadicExpTwo_two]
    simpa using normTwoRecWeight_two_two_split.2
  · rw [dyadicExpTwo_eq_dyadicExp hm3,
      normTwoRecWeight_eq_dyadic_split_of_ne_six hm3 hm6 (le_refl 2)]
    have hp2 : ((2 ^ dyadicExp m : ℕ) : ℝ) = (2 : ℝ) ^ dyadicExp m := by push_cast; rfl
    have hpm : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hp_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    rw [hp2, hpm]
    field_simp [hm_ne, hp_ne]

/-- Exact unnormalized recurrence for `H_2(m, 2)` when `m ≥ 3` and `m ≠ 6`. -/
theorem maxTwoRecWeight_two_recurrence_exact {m : ℕ} (hm : 3 ≤ m) (hm6 : m ≠ 6) :
    maxTwoRecWeight m 2 =
      maxTwoRecWeight (2 ^ dyadicExp m) 2 * (2 : ℝ) ^ (m - 2 ^ dyadicExp m) +
        maxTwoRecWeight (m - 2 ^ dyadicExp m) 2 * (2 : ℝ) ^ (2 ^ dyadicExp m) +
        (2 : ℝ) ^ dyadicExp m * ((m - 2 ^ dyadicExp m : ℕ) : ℝ) := by
  rw [maxTwoRecWeight_eq_dyadic_split_of_ne_six hm hm6 (le_refl 2)]
  push_cast
  rfl

/-- Unified unnormalized recurrence for `H_2(m, 2)` for all `m ≥ 3` (with `optimalSplitPart 6 2 = 3`
and `optimalSplitPart m 2 = 2 ^ dyadicExp m` for `m ≠ 6`). -/
theorem maxTwoRecWeight_two_eq_optimal_split {m : ℕ} (hm : 3 ≤ m) :
    maxTwoRecWeight m 2 =
      maxTwoRecWeight (optimalSplitPart m 2) 2 * (2 : ℝ) ^ (m - optimalSplitPart m 2) +
        maxTwoRecWeight (m - optimalSplitPart m 2) 2 * (2 : ℝ) ^ optimalSplitPart m 2 +
        (optimalSplitPart m 2 : ℝ) * ((m - optimalSplitPart m 2 : ℕ) : ℝ) :=
  maxTwoRecWeight_eq_optimal_split hm (le_refl 2)

end OptimalSplitTheorems

/-! ### Dyadic partial-sum bound, equality characterization, and asymptotic limits -/

section DyadicBoundAndAsymptotics

private lemma normTwoRecWeight_dyadicSum_log_combined {m : ℕ} (hm1 : 1 ≤ m)
    (hm3 : m ≠ 3) (hm6 : m ≠ 6) (hm7 : m ≠ 7) {α : ℝ} (hα : 2 ≤ α) :
    normTwoRecWeight m α ≤ dyadicSum (Nat.log 2 m) α ∧
      (normTwoRecWeight m α = dyadicSum (Nat.log 2 m) α ↔
        (m = 5 ∧ α = 2) ∨ ∃ k : ℕ, m = 2 ^ k) := by
  have hpos : 0 < α := by linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm_lt8 : m < 8
    · have hcases : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have hlog : Nat.log 2 1 = 0 := by decide
        rw [hlog, normTwoRecWeight_one, dyadicSum_zero]
        exact ⟨le_rfl, iff_of_true rfl (Or.inr ⟨0, rfl⟩)⟩
      · have hlog : Nat.log 2 2 = 1 := by decide
        rw [hlog, show (2 : ℕ) = 2 ^ 1 by rfl, normTwoRecWeight_pow_two 1 hα]
        exact ⟨le_rfl, iff_of_true rfl (Or.inr ⟨1, rfl⟩)⟩
      · have hlog : Nat.log 2 4 = 2 := by decide
        rw [hlog, show (4 : ℕ) = 2 ^ 2 by rfl, normTwoRecWeight_pow_two 2 hα]
        exact ⟨le_rfl, iff_of_true rfl (Or.inr ⟨2, rfl⟩)⟩
      · have hlog : Nat.log 2 5 = 2 := by decide
        rw [hlog]
        refine ⟨normTwoRecWeight_five_le_dyadicSum hα, ?_⟩
        rw [normTwoRecWeight_five_eq_dyadicSum_iff hα]
        refine ⟨fun h2 ↦ Or.inl ⟨rfl, h2⟩, fun h ↦ ?_⟩
        rcases h with ⟨_, h2⟩ | ⟨k, hk⟩
        · exact h2
        · exfalso
          rcases k with _ | _ | _ | k'
          · omega
          · omega
          · omega
          · have h1 : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by decide)
            have hp : 2 ^ (k' + 3) = 8 * 2 ^ k' := by ring
            omega
    · push Not at hm_lt8
      by_cases hspec_mem : m = 10 ∨ m = 11 ∨ m = 14 ∨ m = 15
      · have hlog : Nat.log 2 m = 3 := by
          rcases hspec_mem with rfl | rfl | rfl | rfl <;> decide
        rw [hlog]
        have hlt := normTwoRecWeight_lt_dyadicSum_three_of_mem hspec_mem hα
        refine ⟨hlt.le, iff_of_false hlt.ne ?_⟩
        rintro (⟨rfl, _⟩ | ⟨k, hk⟩)
        · omega
        · rcases k with _ | _ | _ | _ | k'
          · omega
          · omega
          · omega
          · omega
          · have h1 : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by decide)
            have hp : 2 ^ (k' + 4) = 16 * 2 ^ k' := by ring
            omega
      · set k := dyadicExp m with hk_def
        have hk2 : 2 ≤ k := by
          rw [hk_def, dyadicExp_def]
          have h2 : 2 ^ 1 ≤ m / 3 := by omega
          have hlog : 1 ≤ Nat.log 2 (m / 3) := Nat.le_log_of_pow_le (by decide) h2
          omega
        have hspec := dyadicExp_spec (show 3 ≤ m by omega)
        rw [← hk_def] at hspec
        have hlo : 3 * 2 ^ (k - 1) ≤ m := by
          obtain ⟨d, hd⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
          rw [hd] at hspec ⊢
          have hp : 2 ^ (d + 1) + 2 ^ d = 3 * 2 ^ d := by ring
          simp only [Nat.add_sub_cancel] at hspec ⊢
          omega
        have hhi : m < 3 * 2 ^ k := by
          have hp : 2 ^ k + 2 ^ (k + 1) = 3 * 2 ^ k := by ring
          omega
        set c := m - 2 ^ k
        have hc_lt : c < m := sub_two_pow_dyadicExp_lt (by omega)
        have hc4 : 4 ≤ c := by
          by_cases hk_eq2 : k = 2
          · have h2k4 : 2 ^ k = 4 := by rw [hk_eq2]; decide
            omega
          · obtain ⟨d, hd⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
            have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
            have hp : 3 * 2 ^ (k - 1) = 12 * 2 ^ d := by
              rw [show k - 1 = d + 2 by omega]; ring
            have hp2 : 2 ^ k = 8 * 2 ^ d := by rw [hd]; ring
            omega
        have hc_not_bad : c ≠ 3 ∧ c ≠ 6 ∧ c ≠ 7 := by
          refine ⟨by omega, ?_, ?_⟩
          · intro hc6
            apply hspec_mem
            by_cases hk_eq2 : k = 2
            · have : 2 ^ k = 4 := by rw [hk_eq2]; decide
              exact Or.inl (by omega)
            · by_cases hk_eq3 : k = 3
              · have : 2 ^ k = 8 := by rw [hk_eq3]; decide
                exact Or.inr (Or.inr (Or.inl (by omega)))
              · obtain ⟨d, hd⟩ : ∃ d, k = d + 4 := ⟨k - 4, by omega⟩
                have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
                have hp : 3 * 2 ^ (k - 1) = 24 * 2 ^ d := by
                  rw [show k - 1 = d + 3 by omega]; ring
                have hp2 : 2 ^ k = 16 * 2 ^ d := by rw [hd]; ring
                omega
          · intro hc7
            apply hspec_mem
            by_cases hk_eq2 : k = 2
            · have : 2 ^ k = 4 := by rw [hk_eq2]; decide
              exact Or.inr (Or.inl (by omega))
            · by_cases hk_eq3 : k = 3
              · have : 2 ^ k = 8 := by rw [hk_eq3]; decide
                exact Or.inr (Or.inr (Or.inr (by omega)))
              · obtain ⟨d, hd⟩ : ∃ d, k = d + 4 := ⟨k - 4, by omega⟩
                have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
                have hp : 3 * 2 ^ (k - 1) = 24 * 2 ^ d := by
                  rw [show k - 1 = d + 3 by omega]; ring
                have hp2 : 2 ^ k = 16 * 2 ^ d := by rw [hd]; ring
                omega
        have hc_ih := (ih c hc_lt (by omega) hc_not_bad.1 hc_not_bad.2.1 hc_not_bad.2.2).1
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hrec := normTwoRecWeight_eq_dyadic_split_of_ne_six (by omega) hm6 hα
        rw [← hk_def, show m - 2 ^ k = c from rfl, normTwoRecWeight_pow_two k hα] at hrec
        have h2k_le : 2 ^ k ≤ m := (two_pow_dyadicExp_lt (by omega)).le
        have hm_sum : ((2 ^ k : ℕ) : ℝ) + (c : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le h2k_le
        by_cases hcase1 : m < 2 ^ (k + 1)
        · have hlog_m : Nat.log 2 m = k :=
            Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨h2k_le, hcase1⟩
          have hlog_c : Nat.log 2 c = k - 1 := by
            refine Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨?_, ?_⟩
            · have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
              omega
            · have hp : 2 ^ (k - 1 + 1) = 2 ^ k := by rw [show k - 1 + 1 = k by omega]
              have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
              omega
          rw [hlog_c] at hc_ih
          have hgk : dyadicSum k α =
              dyadicSum (k - 1) α + (2 : ℝ) ^ (k - 1) / α ^ (2 ^ k) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, dyadicSum_succ]
            rw [show k - 1 + 1 = k by omega]
          have hstrict_min :
              2 * ((2 ^ k : ℕ) : ℝ) * (c : ℝ) / ((m : ℝ) * α ^ m) <
                (c : ℝ) * ((2 : ℝ) ^ (k - 1) / α ^ (2 ^ k)) / (m : ℝ) := by
            have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
            have hpow_gt : (4 : ℝ) < α ^ c := by
              calc (4 : ℝ) < 16 := by norm_num
                _ = (2 : ℝ) ^ 4 := by norm_num
                _ ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hc4
                _ ≤ α ^ c := pow_le_pow_left₀ (by positivity) hα c
            have hp_m : α ^ m = α ^ (2 ^ k) * α ^ c := by
              rw [← pow_add, Nat.add_sub_of_le h2k_le]
            have h2k_eq : 2 * ((2 ^ k : ℕ) : ℝ) = 4 * (2 : ℝ) ^ (k - 1) := by
              obtain ⟨d, hd⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
              rw [hd, Nat.add_sub_cancel]; push_cast; ring
            rw [h2k_eq, hp_m]
            have hden1 : 0 < (m : ℝ) * (α ^ (2 ^ k) * α ^ c) := by positivity
            have hden2 : 0 < (m : ℝ) * α ^ (2 ^ k) := by positivity
            have hrw : (c : ℝ) * ((2 : ℝ) ^ (k - 1) / α ^ (2 ^ k)) / (m : ℝ) =
                (c : ℝ) * (2 : ℝ) ^ (k - 1) / ((m : ℝ) * α ^ (2 ^ k)) := by
              field_simp [hm_pos.ne', (pow_pos hpos (2 ^ k)).ne']
            rw [hrw, div_lt_div_iff₀ hden1 hden2]
            have hfac : 0 < (c : ℝ) * (2 : ℝ) ^ (k - 1) * (m : ℝ) * α ^ (2 ^ k) := by positivity
            nlinarith
          have hlt_total : normTwoRecWeight m α < dyadicSum k α := by
            rw [hrec]
            have hc_mul : (c : ℝ) * normTwoRecWeight c α / (m : ℝ) ≤
                (c : ℝ) * dyadicSum (k - 1) α / (m : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ih (Nat.cast_nonneg c))
                hm_pos.le
            have hId_rhs : ((2 ^ k : ℕ) : ℝ) * dyadicSum k α / (m : ℝ) +
                (c : ℝ) * dyadicSum (k - 1) α / (m : ℝ) +
                (c : ℝ) * ((2 : ℝ) ^ (k - 1) / α ^ (2 ^ k)) / (m : ℝ) = dyadicSum k α := by
              calc ((2 ^ k : ℕ) : ℝ) * dyadicSum k α / (m : ℝ) +
                    (c : ℝ) * dyadicSum (k - 1) α / (m : ℝ) +
                    (c : ℝ) * ((2 : ℝ) ^ (k - 1) / α ^ (2 ^ k)) / (m : ℝ)
                  = ((2 ^ k : ℕ) : ℝ) * dyadicSum k α / (m : ℝ) +
                      (c : ℝ) * (dyadicSum (k - 1) α + (2 : ℝ) ^ (k - 1) / α ^ (2 ^ k)) /
                        (m : ℝ) := by ring
                _ = (((2 ^ k : ℕ) : ℝ) + (c : ℝ)) * dyadicSum k α / (m : ℝ) := by
                    rw [← hgk]; ring
                _ = dyadicSum k α := by
                    rw [hm_sum, mul_div_cancel_left₀ _ hm_pos.ne']
            linarith
          rw [hlog_m]
          refine ⟨hlt_total.le, iff_of_false hlt_total.ne ?_⟩
          rintro (⟨rfl, _⟩ | ⟨j, hj⟩)
          · omega
          · have hgt : 2 ^ k < m := by
              have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
              have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
              omega
            rw [hj] at hgt hcase1
            have hjk : k < j := (Nat.pow_lt_pow_iff_right (by decide)).mp hgt
            have hjk1 : j < k + 1 := (Nat.pow_lt_pow_iff_right (by decide)).mp hcase1
            omega
        · push Not at hcase1
          have hhi2 : m < 2 ^ (k + 2) := by
            have hp : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
            omega
          have hlog_m : Nat.log 2 m = k + 1 :=
            Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨hcase1, hhi2⟩
          have hlog_c : Nat.log 2 c = k := by
            refine Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨?_, ?_⟩
            · have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
              omega
            · have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
              omega
          rw [hlog_c] at hc_ih
          by_cases hm_pow : m = 2 ^ (k + 1)
          · rw [hlog_m, hm_pow, normTwoRecWeight_pow_two (k + 1) hα]
            exact ⟨le_rfl, iff_of_true rfl (Or.inr ⟨k + 1, rfl⟩)⟩
          · have hm_gt : 2 ^ (k + 1) < m := by omega
            set d := m - 2 ^ (k + 1)
            have hd1 : 1 ≤ d := by omega
            have hstrict_min :
                2 * ((2 ^ k : ℕ) : ℝ) * (c : ℝ) / ((m : ℝ) * α ^ m) <
                  (2 : ℝ) ^ k / α ^ (2 ^ (k + 1)) := by
              have hp_m : α ^ m = α ^ (2 ^ (k + 1)) * α ^ d := by
                rw [← pow_add, Nat.add_sub_of_le hcase1]
              have hp_d : (2 : ℝ) ≤ α ^ d := by
                calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
                  _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
                  _ ≤ α ^ d := pow_le_pow_left₀ (by positivity) hα d
              have h2k_cast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
              have hc_eq : 2 * (c : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) + 2 * (d : ℝ) := by
                have hnat : 2 * c = 2 ^ (k + 1) + 2 * d := by
                  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
                  omega
                exact_mod_cast hnat
              have hm_eq : (m : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) + (d : ℝ) := by
                exact_mod_cast (Nat.add_sub_of_le hcase1).symm
              rw [h2k_cast, hp_m]
              have hden1 : 0 < (m : ℝ) * (α ^ (2 ^ (k + 1)) * α ^ d) := by positivity
              have hden2 : 0 < α ^ (2 ^ (k + 1)) := by positivity
              rw [div_lt_div_iff₀ hden1 hden2]
              have h2kp_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
              have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              have hlin : 2 * (c : ℝ) < (m : ℝ) * α ^ d := by
                rw [hc_eq, hm_eq]
                nlinarith
              have hfac : 0 < (2 : ℝ) ^ k * α ^ (2 ^ (k + 1)) := by positivity
              nlinarith
            have hlt_total : normTwoRecWeight m α < dyadicSum (k + 1) α := by
              rw [hrec, dyadicSum_succ k α]
              have hc_mul : (c : ℝ) * normTwoRecWeight c α / (m : ℝ) ≤
                  (c : ℝ) * dyadicSum k α / (m : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ih (Nat.cast_nonneg c))
                  hm_pos.le
              have hsum_gk : ((2 ^ k : ℕ) : ℝ) * dyadicSum k α / (m : ℝ) +
                  (c : ℝ) * dyadicSum k α / (m : ℝ) = dyadicSum k α := by
                rw [← add_div, ← add_mul, hm_sum, mul_div_cancel_left₀ _ hm_pos.ne']
              linarith
            rw [hlog_m]
            refine ⟨hlt_total.le, iff_of_false hlt_total.ne ?_⟩
            rintro (⟨rfl, _⟩ | ⟨j, hj⟩)
            · omega
            · rw [hj] at hm_gt hhi2
              have hjk1 : k + 1 < j := (Nat.pow_lt_pow_iff_right (by decide)).mp hm_gt
              have hjk2 : j < k + 2 := (Nat.pow_lt_pow_iff_right (by decide)).mp hhi2
              omega

/-- For every `α ≥ 2` and positive integer `m ∉ {3, 6, 7}`,
`h_2(m, α) ≤ g(⌊log_2 m⌋, α)`. -/
theorem normTwoRecWeight_le_dyadicSum_log {m : ℕ} (hm1 : 1 ≤ m)
    (hm3 : m ≠ 3) (hm6 : m ≠ 6) (hm7 : m ≠ 7) {α : ℝ} (hα : 2 ≤ α) :
    normTwoRecWeight m α ≤ dyadicSum (Nat.log 2 m) α :=
  (normTwoRecWeight_dyadicSum_log_combined hm1 hm3 hm6 hm7 hα).1

/-- Equality characterization for `h_2(m, α) ≤ g(⌊log_2 m⌋, α)` across all `α ≥ 2` and positive
`m ∉ {3, 6, 7}`: equality holds iff `(m = 5 ∧ α = 2)` or `m` is a power of `2`. -/
theorem normTwoRecWeight_eq_dyadicSum_log_iff {m : ℕ} (hm1 : 1 ≤ m)
    (hm3 : m ≠ 3) (hm6 : m ≠ 6) (hm7 : m ≠ 7) {α : ℝ} (hα : 2 ≤ α) :
    normTwoRecWeight m α = dyadicSum (Nat.log 2 m) α ↔
      (m = 5 ∧ α = 2) ∨ ∃ k : ℕ, m = 2 ^ k :=
  (normTwoRecWeight_dyadicSum_log_combined hm1 hm3 hm6 hm7 hα).2

/-- For every positive integer `m ∉ {3, 6, 7}`, `h_2(m, 2) ≤ g(⌊log_2 m⌋, 2)`. -/
theorem normTwoRecWeight_two_le_dyadicSum_log {m : ℕ} (hm1 : 1 ≤ m)
    (hm3 : m ≠ 3) (hm6 : m ≠ 6) (hm7 : m ≠ 7) :
    normTwoRecWeight m 2 ≤ dyadicSum (Nat.log 2 m) 2 :=
  normTwoRecWeight_le_dyadicSum_log hm1 hm3 hm6 hm7 (le_refl 2)

/-- For every positive integer `m ∉ {3, 6, 7}`, `h_2(m, 2) = g(⌊log_2 m⌋, 2)` holds if and only if
`m = 5` or `m` is a power of `2`. -/
theorem normTwoRecWeight_two_eq_dyadicSum_log_iff {m : ℕ} (hm1 : 1 ≤ m)
    (hm3 : m ≠ 3) (hm6 : m ≠ 6) (hm7 : m ≠ 7) :
    normTwoRecWeight m 2 = dyadicSum (Nat.log 2 m) 2 ↔
      m = 5 ∨ ∃ k : ℕ, m = 2 ^ k := by
  rw [normTwoRecWeight_eq_dyadicSum_log_iff hm1 hm3 hm6 hm7 (le_refl 2)]
  simp

/-- For all `m ≥ 8` and `α ≥ 2`, `h_2(m, α) ≤ λ(α)`. -/
theorem normTwoRecWeight_le_lambdaConst {m : ℕ} (hm : 8 ≤ m) {α : ℝ} (hα : 2 ≤ α) :
    normTwoRecWeight m α ≤ lambdaConst α :=
  (normTwoRecWeight_le_dyadicSum_log (by omega) (by omega) (by omega) (by omega) hα).trans
    (dyadicSum_le_lambdaConst (Nat.log 2 m) (by linarith))

/-- For every `α ≥ 2`, `lim_{m → ∞} h_2(m, α) = λ(α)`. -/
theorem tendsto_normTwoRecWeight {α : ℝ} (hα : 2 ≤ α) :
    Filter.Tendsto (fun m : ℕ ↦ normTwoRecWeight m α) Filter.atTop (𝓝 (lambdaConst α)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hε : 0 < lambdaConst α - b := sub_pos.mpr hb
    filter_upwards [eventually_normTwoRecWeight_gt (show 1 < α by linarith) hε] with m hm
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 8] with m hm
    exact (normTwoRecWeight_le_lambdaConst hm hα).trans_lt hb

/-- For every `α ≥ 2`, `limsup_{m → ∞} h_2(m, α) = λ(α)`. -/
theorem limsup_normTwoRecWeight {α : ℝ} (hα : 2 ≤ α) :
    Filter.limsup (fun m : ℕ ↦ normTwoRecWeight m α) Filter.atTop = lambdaConst α :=
  (tendsto_normTwoRecWeight hα).limsup_eq

/-- At `α = 2`, `limsup_{m → ∞} h_2(m, 2) = λ(2)`. -/
theorem limsup_normTwoRecWeight_two :
    Filter.limsup (fun m : ℕ ↦ normTwoRecWeight m 2) Filter.atTop = lambdaConst 2 :=
  limsup_normTwoRecWeight (le_refl 2)

/-- For every `α ≥ 2`, `lim_{m → ∞} 2 H_2(m, α) / (m α^m) = λ(α)`. -/
theorem tendsto_maxTwoRecWeight_div {α : ℝ} (hα : 2 ≤ α) :
    Filter.Tendsto (fun m : ℕ ↦ 2 * maxTwoRecWeight m α / ((m : ℝ) * α ^ m))
      Filter.atTop (𝓝 (lambdaConst α)) := by
  simp_rw [← normTwoRecWeight_def]
  exact tendsto_normTwoRecWeight hα

/-- Exact asymptotic limit at `α = 2`: `lim_{m → ∞} H_2(m, 2) / (m 2^(m - 1)) = λ(2)`. -/
theorem tendsto_maxTwoRecWeight_two_div :
    Filter.Tendsto (fun m : ℕ ↦ maxTwoRecWeight m 2 / ((m : ℝ) * (2 : ℝ) ^ (m - 1)))
      Filter.atTop (𝓝 (lambdaConst 2)) := by
  refine (tendsto_maxTwoRecWeight_div (le_refl 2)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
  have hpm : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hp_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  rw [hpm]
  field_simp [hm_ne, hp_ne]

end DyadicBoundAndAsymptotics

/-! ### 2-recursive optimality conjectures and consequences for `H(m, α)` and `forb(m, 3, M)` -/

section OptimalityConjectures

/-- Conjecture that `H(m, 2) = H_2(m, 2)` for every `m ≥ 3`, asserting that 2-recursive TCMs
achieve the global maximum weight at `α = 2`. -/
def TwoRecOptimalityAtTwo : Prop :=
  ∀ m : ℕ, 3 ≤ m → maxTCMWeight m 2 = maxTwoRecWeight m 2

theorem twoRecOptimalityAtTwo_def :
    TwoRecOptimalityAtTwo = (∀ m : ℕ, 3 ≤ m → maxTCMWeight m 2 = maxTwoRecWeight m 2) := by rfl

@[simp, grind =]
theorem twoRecOptimalityAtTwo_iff :
    TwoRecOptimalityAtTwo ↔ ∀ m : ℕ, 3 ≤ m → maxTCMWeight m 2 = maxTwoRecWeight m 2 := by rfl

/-- Under `TwoRecOptimalityAtTwo`, `forb(m, 3, M) = 2^m + m 2^(m - 1) + H(m, 2)` for every
`m ≥ 3`. -/
theorem forb_three_targetM_eq_of_twoRecOptimalityAtTwo (hconj : TwoRecOptimalityAtTwo)
    {m : ℕ} (hm : 3 ≤ m) :
    (forb m 3 (targetMR 3 (by decide)) : ℝ) =
      (2 : ℝ) ^ m + (m : ℝ) * (2 : ℝ) ^ (m - 1) + maxTCMWeight m 2 := by
  obtain ⟨hlo, hhi⟩ := forb_targetM_bounds (m := m) (r := 3) (by decide)
  have hr2 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
  have hr1 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have hdiv : (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 2) = 2 := by norm_num
  rw [hdiv, hr2, hr1, one_pow, mul_one] at hlo hhi
  have heq := hconj m hm
  linarith

/-- Under `TwoRecOptimalityAtTwo`, `lim_{m → ∞} H(m, 2) / (m 2^(m - 1)) = λ(2)`. -/
theorem tendsto_maxTCMWeight_two_div_of_twoRecOptimalityAtTwo
    (hconj : TwoRecOptimalityAtTwo) :
    Filter.Tendsto (fun m : ℕ ↦ maxTCMWeight m 2 / ((m : ℝ) * (2 : ℝ) ^ (m - 1)))
      Filter.atTop (𝓝 (lambdaConst 2)) := by
  refine tendsto_maxTwoRecWeight_two_div.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with m hm
  rw [hconj m hm]

/-- Under `TwoRecOptimalityAtTwo`,
`lim_{m → ∞} (forb(m, 3, M) / (m 2^(m - 1)) - 1) = λ(2)`. -/
theorem tendsto_forb_three_targetM_of_twoRecOptimalityAtTwo
    (hconj : TwoRecOptimalityAtTwo) :
    Filter.Tendsto
      (fun m : ℕ ↦ (forb m 3 (targetMR 3 (by decide)) : ℝ) / ((m : ℝ) * (2 : ℝ) ^ (m - 1)) - 1)
      Filter.atTop (𝓝 (lambdaConst 2)) := by
  have hzero : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Filter.Tendsto
      (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ) + maxTCMWeight m 2 / ((m : ℝ) * (2 : ℝ) ^ (m - 1)))
      Filter.atTop (𝓝 (0 + lambdaConst 2)) :=
    hzero.add (tendsto_maxTCMWeight_two_div_of_twoRecOptimalityAtTwo hconj)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with m hm
  rw [forb_three_targetM_eq_of_twoRecOptimalityAtTwo hconj hm]
  have hpm : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hp_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  rw [hpm]
  field_simp [hm_ne, hp_ne]
  ring

/-- Generalized conjecture that `H(m, α) = H_2(m, α)` for all `m ≥ 3` and `α ≥ 2`. -/
def TwoRecOptimalityGeTwo : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ α : ℝ, 2 ≤ α → maxTCMWeight m α = maxTwoRecWeight m α

theorem twoRecOptimalityGeTwo_def :
    TwoRecOptimalityGeTwo =
      (∀ m : ℕ, 3 ≤ m → ∀ α : ℝ, 2 ≤ α → maxTCMWeight m α = maxTwoRecWeight m α) := by rfl

@[simp, grind =]
theorem twoRecOptimalityGeTwo_iff :
    TwoRecOptimalityGeTwo ↔
      ∀ m : ℕ, 3 ≤ m → ∀ α : ℝ, 2 ≤ α → maxTCMWeight m α = maxTwoRecWeight m α := by rfl

/-- `TwoRecOptimalityGeTwo` implies `TwoRecOptimalityAtTwo`. -/
theorem TwoRecOptimalityGeTwo.twoRecOptimalityAtTwo (hconj : TwoRecOptimalityGeTwo) :
    TwoRecOptimalityAtTwo :=
  fun m hm ↦ hconj m hm 2 (le_refl 2)

/-- Under `TwoRecOptimalityGeTwo`, `lim_{m → ∞} 2 H(m, α) / (m α^m) = λ(α)` for every `α ≥ 2`. -/
theorem tendsto_maxTCMWeight_div_of_twoRecOptimalityGeTwo
    (hconj : TwoRecOptimalityGeTwo) {α : ℝ} (hα : 2 ≤ α) :
    Filter.Tendsto (fun m : ℕ ↦ 2 * maxTCMWeight m α / ((m : ℝ) * α ^ m))
      Filter.atTop (𝓝 (lambdaConst α)) := by
  refine (tendsto_maxTwoRecWeight_div hα).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with m hm
  rw [hconj m hm α hα]

end OptimalityConjectures

end Papers.arxiv_2312_11446
