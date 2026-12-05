module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proof of a conjecture of
   Krawchuk and Rampersad", arXiv:2301.11473v1, https://arxiv.org/abs/2301.11473v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_11473.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup

import «Papers».arxiv_2301_11473.ClosedForms
import «Papers».arxiv_2301_11473.ThueMorseCyclic
import «Papers».arxiv_2301_11473.UpperBoundRec
import Mathlib.Tactic

/-!
# Upper Bound on the Cyclic Complexity of Thue–Morse (Section 3)

This module transfers the upper-bound results from `UpperBoundRec` onto the cyclic complexity `c`
of the Thue–Morse word via `c_eq_cRec` and deduces the limit superior of `c n / n`:

* `c_le_two_mul_sub_seven`: strengthened inductive bound `c n ≤ 2 * n - 7` for `n ≥ 12` and
  `n ∉ powTwoSet` (`induc1`);
* `theorem_three`: upper bound `c n ≤ 2 * n - 4` for all `n ≥ 3`;
* `corollary_four`: `Filter.limsup (fun n : ℕ ↦ (c n : ℝ) / (n : ℝ)) Filter.atTop = 2`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.11473».c_le_two_mul_sub_seven`
* `Papers.«arxiv-2301.11473».theorem_three`
* `Papers.«arxiv-2301.11473».corollary_four`

## Source correspondence

Corresponds to Section 3 (`kraw4.tex:341-464`) of `kraw4.tex`
(`arXiv:2301.11473`):
* Assertion `(induc1)` (`kraw4.tex:354`): `c_le_two_mul_sub_seven`
* Theorem 3 (`kraw4.tex:344-346`): `theorem_three`
* Corollary 4 (`kraw4.tex:461-463`): `corollary_four`
-/

public section

namespace Papers.arxiv_2301_11473

/-- Strengthened upper bound `c n ≤ 2 * n - 7` for all `n ≥ 12` with `n ∉ powTwoSet`. -/
theorem c_le_two_mul_sub_seven {n : ℕ} (hn : 12 ≤ n) (hnp : n ∉ powTwoSet) :
    c n ≤ 2 * n - 7 := by
  rw [c_eq_cRec]
  exact cRec_le_two_mul_sub_seven hn hnp

/-- Upper bound `c n ≤ 2 * n - 4` on the cyclic complexity of Thue–Morse for all `n ≥ 3`. -/
theorem theorem_three {n : ℕ} (hn : 3 ≤ n) : c n ≤ 2 * n - 4 := by
  rw [c_eq_cRec]
  exact cRec_le_two_mul_sub_four hn

/-- The limit superior of `(c n : ℝ) / (n : ℝ)` as `n → ∞` equals `2`. -/
theorem corollary_four : Filter.limsup (fun n : ℕ ↦ (c n : ℝ) / (n : ℝ)) Filter.atTop = 2 := by
  let u : ℕ → ℝ := fun n ↦ (c n : ℝ) / (n : ℝ)
  have h_ev_le : ∀ᶠ n in Filter.atTop, u n ≤ 2 := by
    refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hcn : (c n : ℝ) ≤ 2 * (n : ℝ) := by
      have h3 := theorem_three hn
      have h2n : c n ≤ 2 * n := le_trans h3 (Nat.sub_le (2 * n) 4)
      exact_mod_cast h2n
    exact (div_le_iff₀ hn_pos).mpr hcn
  have hbdd : Filter.atTop.IsBoundedUnder (· ≤ ·) u :=
    Filter.isBoundedUnder_of_eventually_le h_ev_le
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·) u :=
    Filter.IsCoboundedUnder.of_frequently_ge
      (Filter.Frequently.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine le_antisymm (Filter.limsup_le_of_le hcobdd h_ev_le) ?_
  refine (Filter.le_limsup_iff' hcobdd hbdd).mpr fun y hy ↦
    Filter.frequently_atTop.mpr fun N ↦ ?_
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 / (2 - y))
  set k := max 2 k₀
  set m := max k N
  have hk2 : 2 ≤ k := le_max_left 2 k₀
  have hm2 : 2 ≤ m := le_trans hk2 (le_max_left k N)
  have hmN : N ≤ 2 ^ m := le_trans (le_max_right k N) (le_of_lt Nat.lt_two_pow_self)
  refine ⟨2 ^ m, hmN, ?_⟩
  have hc_pow : c (2 ^ m) = 2 ^ (m + 1) - 4 := by
    rw [c_eq_cRec]
    exact cRec_two_pow hm2
  have hpow4 : 4 ≤ 2 ^ (m + 1) := by
    have : 2 ^ 3 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  have hu_pow : u (2 ^ m) = 2 - 4 / (2 : ℝ) ^ m := by
    dsimp [u]
    rw [hc_pow, Nat.cast_sub hpow4, pow_succ']
    push_cast
    field_simp
  have h_div_le : 4 / (2 : ℝ) ^ m ≤ 4 / (2 : ℝ) ^ k := by
    have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_left k N)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have h_four_div_lt : 4 / (2 : ℝ) ^ k < 2 - y := by
    have h2y : 0 < 2 - y := sub_pos.mpr hy
    have h_lt : 4 / (2 - y) < (2 : ℝ) ^ k :=
      lt_of_lt_of_le hk₀ (le_trans (Nat.cast_le.mpr (le_max_right 2 k₀)) (le_of_lt hk_lt_pow))
    exact (div_lt_comm₀ h2y (by positivity)).mp h_lt
  linarith

end Papers.arxiv_2301_11473
