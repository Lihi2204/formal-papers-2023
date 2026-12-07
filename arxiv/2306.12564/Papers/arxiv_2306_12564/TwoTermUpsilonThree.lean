module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hùng Việt Chu, "A Threshold for the Best Two-term Underapproximation by Egyptian Fractions",
arXiv:2306.12564 (v2), https://arxiv.org/abs/2306.12564v2. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2306_12564.TwoTermUpsilonTwo

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Best Two-Term Underapproximations for $\Upsilon(p, q) = 3$ and $10 / 17$ (`arXiv:2306.12564v2`)

This module formalizes Section 2.3, Appendix 6.1, and the exceptional $10 / 17$ boundary case of
Hùng Việt Chu, *"A Threshold for the Best Two-term Underapproximation by Egyptian Fractions"*
(`arXiv:2306.12564v2`), proving that for every rational $p / q \in (0, 1)$ with
$\Upsilon(p, q) \le 3$ and $p / q \ne 10 / 17$ the greedy algorithm $\mathcal{G}$ produces the
unique best two-term Egyptian underapproximation, whereas at $p / q = 10 / 17$ it produces a best
two-term underapproximation tied solely with $1 / 3 + 1 / 4$.
Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- Diophantine floor inequalities for $\Upsilon(p, q) = 3$:
  `Papers.arxiv_2306_12564.lp50`, `Papers.arxiv_2306_12564.lp11`,
  `Papers.arxiv_2306_12564.lp12`, `Papers.arxiv_2306_12564.lp12_eq_at_155`.
- Optimality for $\Upsilon(p, q) = 3$ and combined $\Upsilon(p, q) \le 3$ uniqueness:
  `Papers.arxiv_2306_12564.lc`,
  `Papers.arxiv_2306_12564.isUniqueBest_two_of_upsilon_le_three`,
  `Papers.arxiv_2306_12564.example_four_ninths_unique_best_two`,
  `Papers.arxiv_2306_12564.example_eight_sixtyfirsts_unique_best_two`.
- Complete classification at the exceptional rational $10 / 17$:
  `Papers.arxiv_2306_12564.egyptianGreedy_ten_seventeenths_zero`,
  `Papers.arxiv_2306_12564.egyptianGreedy_ten_seventeenths_one`,
  `Papers.arxiv_2306_12564.ten_seventeenths_two_term_lt_iff`,
  `Papers.arxiv_2306_12564.ten_seventeenths_two_term_eq_iff`,
  `Papers.arxiv_2306_12564.isBest_ten_seventeenths_two`,
  `Papers.arxiv_2306_12564.not_isUniqueBest_ten_seventeenths_two`.

## Source correspondence

- `Egyptian_v3.tex` (`arXiv:2306.12564v2`):
  - Appendix 6.1, Lemma `\ref{lp50}`: `Papers.arxiv_2306_12564.lp50`.
  - Section 2.3 / Appendix 6.1, Lemma `\ref{lp11}`: `Papers.arxiv_2306_12564.lp11`.
  - Section 2.3, Lemma `\ref{lp12}` and boundary $s = 155$:
    `Papers.arxiv_2306_12564.lp12`, `Papers.arxiv_2306_12564.lp12_eq_at_155`.
  - Section 2.3, Theorem `\ref{lc}` and Theorem `\ref{mk0}`(1):
    `Papers.arxiv_2306_12564.lc`,
    `Papers.arxiv_2306_12564.isUniqueBest_two_of_upsilon_le_three`,
    `Papers.arxiv_2306_12564.example_four_ninths_unique_best_two`,
    `Papers.arxiv_2306_12564.example_eight_sixtyfirsts_unique_best_two`.
  - Section 1, Theorem `\ref{mk0}`(2) ($p / q = 10 / 17$):
    `Papers.arxiv_2306_12564.egyptianGreedy_ten_seventeenths_zero`,
    `Papers.arxiv_2306_12564.egyptianGreedy_ten_seventeenths_one`,
    `Papers.arxiv_2306_12564.ten_seventeenths_two_term_lt_iff`,
    `Papers.arxiv_2306_12564.ten_seventeenths_two_term_eq_iff`,
    `Papers.arxiv_2306_12564.isBest_ten_seventeenths_two`,
    `Papers.arxiv_2306_12564.not_isUniqueBest_ten_seventeenths_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12564

/-! ### 1. Floor Helpers and Boundary Shift Inequality for $(s, v) = (1, 3)$ -/

private lemma nat_floor_div_nat (A B : ℕ) (hB : 0 < B) :
    Nat.floor ((A : ℝ) / (B : ℝ)) = A / B := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hB_pos, div_lt_iff₀ hB_pos]
  refine ⟨by exact_mod_cast Nat.div_mul_le_self A B, ?_⟩
  exact_mod_cast (show A < (A / B + 1) * B by
    have := Nat.div_add_mod A B; have := Nat.mod_lt A hB; nlinarith)

private lemma floor_div_gt_div_sub_one {A B C D : ℕ} (hB : 0 < B) (hD : 0 < D)
    (hlt : C < (A / B + 1) * D) :
    (C : ℝ) / (D : ℝ) - 1 < ((Nat.floor ((A : ℝ) / (B : ℝ)) : ℕ) : ℝ) := by
  rw [nat_floor_div_nat A B hB, sub_lt_iff_lt_add, div_lt_iff₀ (Nat.cast_pos.mpr hD)]
  have hcast : (C : ℝ) < (((A / B + 1) * D : ℕ) : ℝ) := by exact_mod_cast hlt
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  linarith

private def allRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range (hi + 1 - lo)).all fun i ↦ p (lo + i)

private lemma allRange_spec {lo hi : ℕ} {p : ℕ → Bool} (h : allRange lo hi p = true)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) : p n = true := by
  simp only [allRange, List.all_eq_true, List.mem_range] at h
  simpa only [show lo + (n - lo) = n by omega] using h (n - lo) (by omega)

private def lp50ModCheck : Bool :=
  allRange 1 2 fun j ↦
    allRange 4 17 fun k ↦
      if !(j * (k + 3) ≤ 20) || k == 7 || k == 8 || k == 10 then true
      else allRange 0 (k + 2) fun n ↦ (3 * n ^ 2) % (k + 3) != j

private lemma lp50ModCheck_eq_true : lp50ModCheck = true := by decide

private def lp50SmallCheck : Bool :=
  allRange 1 2 fun j ↦
    ([7, 8, 10] : List ℕ).all fun k ↦
      allRange 2 18 fun u ↦
        if (u == 8 && k == 8) || (u == 2 && k == 10) then true
        else
          let lhs := 3 * (u + 1) ^ 2
          let d := k + 3
          !(lhs % d == j && j * u ^ 2 ≤ 3 * (lhs / d))

private lemma lp50SmallCheck_eq_true : lp50SmallCheck = true := by decide

private lemma lp50_alg_id0 (k u ℓ : ℤ) (hM : (k + 3) * ℓ = 3 * (u + 1) ^ 2) :
    (u * (u + 1) - ℓ + 1) * ((k * u - 3) * u + 3 + 3 * u * (u + 1)) -
      ((k * u - 3) * u + 3) * u * (u + 1) =
    (k + 3) * u ^ 2 + 3 - 3 * ℓ := by
  linear_combination -u ^ 2 * hM

private lemma lp50_alg_id1 (k u j ℓ : ℤ) (hM : (k + 3) * ℓ + j = 3 * (u + 1) ^ 2) :
    (u * (u + 1) - ℓ) * ((k * u - 3) * u + 3 + 3 * u * (u + 1)) -
      ((k * u - 3) * u + 3) * u * (u + 1) =
    j * u ^ 2 - 3 * ℓ := by
  linear_combination -u ^ 2 * hM

private lemma lp50_bounds_aux {k u j ℓ : ℕ} (hk : 4 ≤ k) (hu : 2 ≤ u) (hj_pos : 1 ≤ j)
    (hM : (k + 3) * ℓ + j = 3 * (u + 1) ^ 2) (hle_3l : j * u ^ 2 ≤ 3 * ℓ) :
    j ≤ 2 ∧ k ≤ 17 ∧ j * (k + 3) ≤ 20 := by
  have h4M : 4 * ((k + 3) * ℓ + j) ≤ 27 * u ^ 2 := by rw [hM]; nlinarith
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra! hℓ0; rw [show ℓ = 0 by omega] at hle_3l; nlinarith
  have h1 : 4 * j * ((k + 3) * ℓ + j) ≤ 27 * (j * u ^ 2) := by
    have hm := Nat.mul_le_mul_left j h4M
    linarith
  have hjd₀ : j * (k + 3) ≤ 20 := by nlinarith
  exact ⟨by nlinarith, by nlinarith, hjd₀⟩

private lemma lp50_u_bound {k u j ℓ : ℕ} (hk : k = 7 ∨ k = 8 ∨ k = 10) (hj_pos : 1 ≤ j)
    (hM : (k + 3) * ℓ + j = 3 * (u + 1) ^ 2) (hle_3l : j * u ^ 2 ≤ 3 * ℓ) : u ≤ 18 := by
  have hkj : 10 ≤ (k + 3) * j := by rcases hk with rfl | rfl | rfl <;> omega
  have h1 : 10 * u ^ 2 ≤ (k + 3) * (j * u ^ 2) := by nlinarith
  have h2 : (k + 3) * ℓ ≤ 3 * (u + 1) ^ 2 := by omega
  nlinarith

/-- For integers `q ≥ 5` and `u ≥ 2` such that `u ∣ q + 3`, `4 ≤ (q + 3) / u`,
`(q, u) ≠ (17, 2)`, and `(q, u) ≠ (61, 8)`, the floor of `q u (u + 1) / (q + 3 (u + 1))`
strictly exceeds `(q u + 3) u (u + 1) / (q u + 3 + 3 u (u + 1)) - 1`. -/
theorem lp50 {q u : ℕ} (hq : 5 ≤ q) (hu : 2 ≤ u) (hdvd : u ∣ q + 3) (hk : 4 ≤ (q + 3) / u)
    (hne1 : ¬ (q = 17 ∧ u = 2)) (hne2 : ¬ (q = 61 ∧ u = 8)) :
    (((q * u + 3) * u * (u + 1) : ℕ) : ℝ) /
        ((q * u + 3 + 3 * u * (u + 1) : ℕ) : ℝ) - 1 <
      ((Nat.floor (((q * u * (u + 1) : ℕ) : ℝ) / ((q + 3 * (u + 1) : ℕ) : ℝ)) : ℕ) : ℝ) := by
  obtain ⟨k, hk_def⟩ : ∃ k, (q + 3) / u = k := ⟨(q + 3) / u, rfl⟩
  rw [hk_def] at hk
  have hku : k * u = q + 3 := by rw [← hk_def]; exact Nat.div_mul_cancel hdvd
  have hku_ge : 8 ≤ k * u := by rw [hku]; exact Nat.add_le_add_right hq 3
  have hq_pos : 0 < q := lt_of_lt_of_le (by decide : 0 < 5) hq
  have hq_eq : q = k * u - 3 := by omega
  have hu_pos : 0 < u := by omega
  refine floor_div_gt_div_sub_one (Nat.add_pos_left hq_pos _)
    (Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos hq_pos hu_pos) _) _) ?_
  have hdiv1 : (q * u * (u + 1)) / (q + 3 * (u + 1)) = ((k * u - 3) * (u + 1)) / (k + 3) := by
    have hA_eq : q * u * (u + 1) = u * ((k * u - 3) * (u + 1)) := by rw [hq_eq]; ring
    have hB_eq : q + 3 * (u + 1) = u * (k + 3) := by
      rw [show q + 3 * (u + 1) = (q + 3) + 3 * u by ring, ← hku]; ring
    rw [hA_eq, hB_eq, Nat.mul_div_mul_left _ _ hu_pos]
  rw [hdiv1]
  let M := 3 * (u + 1) ^ 2
  let d₀ := k + 3
  have hd₀_pos : 0 < d₀ := by positivity
  obtain ⟨ℓ, j, hM_div, hj_lt, hdiv_M, hmod_M⟩ :
      ∃ ℓ j, d₀ * ℓ + j = M ∧ j < d₀ ∧ M / d₀ = ℓ ∧ M % d₀ = j :=
    ⟨M / d₀, M % d₀, Nat.div_add_mod M d₀, Nat.mod_lt M hd₀_pos, rfl, rfl⟩
  have hℓ_lt : ℓ < u * (u + 1) := by
    have h1 : d₀ * ℓ ≤ 3 * (u + 1) ^ 2 := by dsimp [M] at hM_div; omega
    have h2 : 7 * (u * (u + 1)) ≤ d₀ * (u * (u + 1)) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hq_z : (q : ℤ) = (k : ℤ) * u - 3 := by
    zify [show 3 ≤ k * u by omega] at hq_eq; exact hq_eq
  by_cases hj0 : j = 0
  · have hM_z : ((k : ℤ) + 3) * ℓ = 3 * ((u : ℤ) + 1) ^ 2 := by
      dsimp [d₀, M] at hM_div; rw [hj0, Nat.add_zero] at hM_div; exact_mod_cast hM_div
    have hnum_eq : (k * u - 3) * (u + 1) = (u * (u + 1) - ℓ) * d₀ := by
      dsimp [d₀]; zify [show 3 ≤ k * u by omega, show ℓ ≤ u * (u + 1) by omega]
      linear_combination hM_z
    rw [hnum_eq, Nat.mul_div_cancel _ hd₀_pos]
    suffices hdiff : (0 : ℤ) <
        (((u * (u + 1) - ℓ + 1) * (q * u + 3 + 3 * u * (u + 1)) : ℕ) : ℤ) -
          (((q * u + 3) * u * (u + 1) : ℕ) : ℤ) by omega
    have hid : (((u * (u + 1) - ℓ + 1) * (q * u + 3 + 3 * u * (u + 1)) : ℕ) : ℤ) -
        (((q * u + 3) * u * (u + 1) : ℕ) : ℤ) =
        ((k : ℤ) + 3) * (u : ℤ) ^ 2 + 3 - 3 * (ℓ : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (show ℓ ≤ u * (u + 1) by omega)]
      push_cast; rw [hq_z]
      exact lp50_alg_id0 k u ℓ hM_z
    rw [hid]
    have hmul_pos : 0 < ((k : ℤ) + 3) * (((k : ℤ) + 3) * (u : ℤ) ^ 2 + 3 - 3 * (ℓ : ℤ)) := by
      have hm_eq : ((k : ℤ) + 3) * (((k : ℤ) + 3) * (u : ℤ) ^ 2 + 3 - 3 * (ℓ : ℤ)) =
          3 * k + (k : ℤ) ^ 2 * (u : ℤ) ^ 2 + 6 * u * ((k : ℤ) * u - 3) := by
        linear_combination -3 * hM_z
      rw [hm_eq]
      have hk_z : (4 : ℤ) ≤ k := by exact_mod_cast hk
      have hu_z : (2 : ℤ) ≤ u := by exact_mod_cast hu
      nlinarith
    have hk3_pos : (0 : ℤ) < (k : ℤ) + 3 := by positivity
    exact pos_of_mul_pos_right hmul_pos hk3_pos.le
  · have hj_pos : 1 ≤ j := by omega
    have hM_z : ((k : ℤ) + 3) * ℓ + j = 3 * ((u : ℤ) + 1) ^ 2 := by
      dsimp [d₀, M] at hM_div; exact_mod_cast hM_div
    have hnum_eq : (k * u - 3) * (u + 1) = d₀ * (u * (u + 1) - ℓ - 1) + (d₀ - j) := by
      dsimp [d₀]
      zify [show 3 ≤ k * u by omega, show 1 ≤ u * (u + 1) - ℓ by omega,
        show ℓ ≤ u * (u + 1) by omega, show j ≤ k + 3 by omega]
      linear_combination hM_z
    have hdiv2 : ((k * u - 3) * (u + 1)) / d₀ = u * (u + 1) - ℓ - 1 := by
      rw [hnum_eq, Nat.mul_add_div hd₀_pos, Nat.div_eq_of_lt (by omega : d₀ - j < d₀), add_zero]
    rw [hdiv2]
    suffices hdiff : (0 : ℤ) <
        (((u * (u + 1) - ℓ - 1 + 1) * (q * u + 3 + 3 * u * (u + 1)) : ℕ) : ℤ) -
          (((q * u + 3) * u * (u + 1) : ℕ) : ℤ) by omega
    have hid : (((u * (u + 1) - ℓ - 1 + 1) * (q * u + 3 + 3 * u * (u + 1)) : ℕ) : ℤ) -
        (((q * u + 3) * u * (u + 1) : ℕ) : ℤ) = (j : ℤ) * (u : ℤ) ^ 2 - 3 * (ℓ : ℤ) := by
      rw [show u * (u + 1) - ℓ - 1 + 1 = u * (u + 1) - ℓ by omega,
        Nat.cast_mul, Nat.cast_sub (show ℓ ≤ u * (u + 1) by omega)]
      push_cast; rw [hq_z]
      exact lp50_alg_id1 k u j ℓ hM_z
    rw [hid]
    suffices hju2 : 3 * ℓ < j * u ^ 2 by
      have hju2_z : 3 * (ℓ : ℤ) < (j : ℤ) * (u : ℤ) ^ 2 := by exact_mod_cast hju2
      linarith
    by_contra! hle_3l
    obtain ⟨hj_le2, hk_le17, hjd₀⟩ := lp50_bounds_aux hk hu hj_pos hM_div hle_3l
    have hmod_n : (3 * ((u + 1) % d₀) ^ 2) % d₀ = j := by
      have h1 : (3 * (u + 1) ^ 2) % d₀ = j := hmod_M
      simpa [Nat.mul_mod, Nat.pow_mod] using h1
    have hk_cases : k = 7 ∨ k = 8 ∨ k = 10 := by
      by_contra! hnot_k
      have hstep := allRange_spec (allRange_spec lp50ModCheck_eq_true hj_pos hj_le2) hk hk_le17
      have hcond : (!(j * (k + 3) ≤ 20) || k == 7 || k == 8 || k == 10) = false := by
        simp [hjd₀, hnot_k.1, hnot_k.2.1, hnot_k.2.2]
      rw [hcond] at hstep
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hstep2 := allRange_spec (n := (u + 1) % d₀) hstep (Nat.zero_le _)
        (by have hm := Nat.mod_lt (u + 1) hd₀_pos; dsimp [d₀] at hm ⊢; omega)
      exact (bne_iff_ne.mp hstep2) hmod_n
    have hu_le18 : u ≤ 18 := lp50_u_bound hk_cases hj_pos hM_div hle_3l
    have hj_step := allRange_spec lp50SmallCheck_eq_true hj_pos hj_le2
    simp only [List.all_eq_true] at hj_step
    have hstep := allRange_spec (hj_step k (by simp [hk_cases])) hu hu_le18
    have hc2 : ((u == 8 && k == 8) || (u == 2 && k == 10)) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨?_, ?_⟩
      · by_cases hu8 : u = 8
        · right; intro hk8; subst hu8 hk8; exact hne2 ⟨by omega, rfl⟩
        · left; exact hu8
      · by_cases hu2 : u = 2
        · right; intro hk10; subst hu2 hk10; exact hne1 ⟨by omega, rfl⟩
        · left; exact hu2
    rw [hc2] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, decide_eq_false_iff_not] at hstep
    exact hstep.elim (fun h1 ↦ h1 hmod_M) (fun h2 ↦ h2 (hdiv_M.symm ▸ hle_3l))

/-! ### 2. General Diophantine Floor Inequality for $\Upsilon(p, q) = 3$ -/

private lemma six_u_add_three_s_le {k u s : ℕ} (hk : 4 ≤ k) (hu : 2 ≤ u) (hsu : s ≤ u - 1) :
    6 * u + 3 * s ≤ k * u ^ 2 := by
  by_cases hu2 : u = 2
  · subst hu2; omega
  · have hu3 : 3 ≤ u := by omega
    have h1 : 4 * u ^ 2 ≤ k * u ^ 2 := Nat.mul_le_mul_right _ hk
    have h2 : 12 * u ≤ 4 * u ^ 2 := by nlinarith
    omega

private lemma lp11_alg_id (k u v s ℓ j : ℤ)
    (hM : (k * s + 3) * ℓ + j = k * u ^ 2 - (6 * u + 3 * s)) :
    (u + ℓ + 1) * (s * (k * u - 3) * u + v * s + 3 * u * (u + s)) -
      ((k * u - 3) * u + v) * u * (u + s) =
    (k * s - j) * u ^ 2 + (3 - v) * u ^ 2 + v * s + v * s * ℓ := by
  linear_combination u ^ 2 * hM

private lemma lp11_case2_bounds {k u s ℓ : ℕ} (hk : 4 ≤ k) (hu : 2 ≤ u) (hs1 : 1 ≤ s)
    (hsu : s ≤ u - 1) (hM : (k * s + 3) * ℓ + (k * s + 1) = k * u ^ 2 - (6 * u + 3 * s))
    (hle : 3 * s * (ℓ + 1) ≤ u ^ 2) : u ≤ 4 ∧ k ≤ 6 := by
  have hM_z : ((k : ℤ) * s + 3) * ℓ + ((k : ℤ) * s + 1) =
      (k : ℤ) * (u : ℤ) ^ 2 - (6 * u + 3 * s) := by
    zify [six_u_add_three_s_le hk hu hsu] at hM; exact hM
  have h3sl_z : 3 * (s : ℤ) * ((ℓ : ℤ) + 1) ≤ (u : ℤ) ^ 2 := by exact_mod_cast hle
  have hs_pos : (1 : ℤ) ≤ s := by exact_mod_cast hs1
  have hℓ_nonneg : (0 : ℤ) ≤ ℓ := Int.natCast_nonneg ℓ
  have h9l : 9 * ((ℓ : ℤ) + 1) ≤ 3 * (u : ℤ) ^ 2 := by nlinarith
  have hsu_z : (s : ℤ) ≤ (u : ℤ) - 1 := by omega
  have hbnd : (2 * (k : ℤ) - 3) * (u : ℤ) ^ 2 ≤ 27 * (u : ℤ) - 15 := by nlinarith
  have hk4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hu2 : (2 : ℤ) ≤ u := by exact_mod_cast hu
  refine ⟨?_, ?_⟩
  · by_contra! hu5; have h5 : (5 : ℤ) ≤ u := (by omega); nlinarith
  · by_contra! hk7; have h7 : (7 : ℤ) ≤ k := (by omega); nlinarith

private lemma lp11_case31_bounds {k u s ℓ : ℕ} (hk : 4 ≤ k) (hu : 2 ≤ u) (hs1 : 1 ≤ s)
    (hsu : s ≤ u - 1) (hM : (k * s + 3) * ℓ + (k * s + 2) = k * u ^ 2 - (6 * u + 3 * s))
    (hle : 2 * s * (ℓ + 1) ≤ u ^ 2) : u ≤ 17 ∧ k ≤ 3 + 17 / u := by
  have hM_z : ((k : ℤ) * s + 3) * ℓ + ((k : ℤ) * s + 2) =
      (k : ℤ) * (u : ℤ) ^ 2 - (6 * u + 3 * s) := by
    zify [six_u_add_three_s_le hk hu hsu] at hM; exact hM
  have h2sl_z : 2 * (s : ℤ) * ((ℓ : ℤ) + 1) ≤ (u : ℤ) ^ 2 := by exact_mod_cast hle
  have hs_pos : (1 : ℤ) ≤ s := by exact_mod_cast hs1
  have hℓ_nonneg : (0 : ℤ) ≤ ℓ := Int.natCast_nonneg ℓ
  have h6l : 6 * ((ℓ : ℤ) + 1) ≤ 3 * (u : ℤ) ^ 2 := by nlinarith
  have hsu_z : (s : ℤ) ≤ (u : ℤ) - 1 := by omega
  have hbnd : ((k : ℤ) - 3) * (u : ℤ) ^ 2 ≤ 18 * (u : ℤ) - 8 := by nlinarith
  have hk4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hu2 : (2 : ℤ) ≤ u := by exact_mod_cast hu
  refine ⟨?_, ?_⟩
  · by_contra! hu18; have h18 : (18 : ℤ) ≤ u := (by omega); nlinarith
  · have hku_le : (k - 3) * u ≤ 17 := by
      have hku_z : ((k : ℤ) - 3) * u < 18 := by nlinarith
      zify [show 3 ≤ k by omega]; linarith
    have hdiv : k - 3 ≤ 17 / u := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr hku_le
    omega

private def lp11Case32SMax (u : ℕ) : ℕ :=
  if u ≤ 6 then u - 1 else min (u - 1) ((6 * u ^ 2) / (4 * u ^ 2 + 12 - 27 * u))

private lemma lp11_case32_bounds {k u s ℓ : ℕ} (hk : 4 ≤ k) (hu : 3 ≤ u) (hs2 : 2 ≤ s)
    (hsu : s ≤ u - 1) (hM : (k * s + 3) * ℓ + (k * s + 2) = k * u ^ 2 - (6 * u + 3 * s))
    (hle : 3 * s * (ℓ + 1) ≤ 2 * u ^ 2) :
    u ≤ 26 ∧ s ≤ lp11Case32SMax u ∧ k ≤ (6 * u ^ 2 + 27 * s * u - 12 * s) / (s * u ^ 2) := by
  have hM_z : ((k : ℤ) * s + 3) * ℓ + ((k : ℤ) * s + 2) =
      (k : ℤ) * (u : ℤ) ^ 2 - (6 * u + 3 * s) := by
    zify [six_u_add_three_s_le hk (by omega) hsu] at hM; exact hM
  have h3sl_z : 3 * (s : ℤ) * ((ℓ : ℤ) + 1) ≤ 2 * (u : ℤ) ^ 2 := by exact_mod_cast hle
  have hs_pos : (2 : ℤ) ≤ s := by exact_mod_cast hs2
  have hℓ_nonneg : (0 : ℤ) ≤ ℓ := Int.natCast_nonneg ℓ
  have hsu_z : (s : ℤ) ≤ (u : ℤ) - 1 := by omega
  have hsku2_z : (s : ℤ) * k * (u : ℤ) ^ 2 ≤ 6 * (u : ℤ) ^ 2 + 27 * s * u - 12 * s := by
    have hmul : 3 * (s : ℤ) * (((k : ℤ) * s + 3) * ℓ + ((k : ℤ) * s + 2)) =
        (k : ℤ) * s * (3 * s * (ℓ + 1)) + 3 * (3 * s * (ℓ + 1)) - 3 * s := by ring
    have hmul2 : 3 * (s : ℤ) * ((k : ℤ) * (u : ℤ) ^ 2 - (6 * u + 3 * s)) =
        3 * s * k * (u : ℤ) ^ 2 - 18 * s * u - 9 * s ^ 2 := by ring
    have h9s2 : 9 * (s : ℤ) ^ 2 - 3 * s ≤ 9 * s * u - 12 * s := by nlinarith
    nlinarith
  have hk4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hu3 : (3 : ℤ) ≤ u := by exact_mod_cast hu
  have h4sk : 4 * (s : ℤ) * (u : ℤ) ^ 2 ≤ (s : ℤ) * k * (u : ℤ) ^ 2 := by
    calc 4 * (s : ℤ) * (u : ℤ) ^ 2 = (s : ℤ) * (u : ℤ) ^ 2 * 4 := by ring
      _ ≤ (s : ℤ) * (u : ℤ) ^ 2 * k := mul_le_mul_of_nonneg_left hk4 (by positivity)
      _ = (s : ℤ) * k * (u : ℤ) ^ 2 := by ring
  have hu_le26 : u ≤ 26 := by
    by_contra! hu27
    have h27 : (27 : ℤ) ≤ u := by omega
    nlinarith
  have hsku2_nat : s * u ^ 2 * k ≤ 6 * u ^ 2 + 27 * s * u - 12 * s := by
    zify [show 12 * s ≤ 6 * u ^ 2 + 27 * s * u by nlinarith]; linarith
  have hs_le : s ≤ lp11Case32SMax u := by
    dsimp [lp11Case32SMax]
    split_ifs with hu6
    · exact hsu
    · have hu7 : 7 ≤ u := by omega
      have hlt_sub : 27 * u < 4 * u ^ 2 + 12 := by nlinarith
      refine le_min hsu ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)
      zify [hlt_sub.le]
      linarith
  refine ⟨hu_le26, hs_le, (Nat.le_div_iff_mul_le (by positivity : 0 < s * u ^ 2)).mpr ?_⟩
  simpa [mul_comm, mul_left_comm, mul_assoc] using hsku2_nat

private def lp11Case2Check : Bool :=
  allRange 2 4 fun u ↦
    allRange 1 (u - 1) fun s ↦
      allRange 4 6 fun k ↦
        let lhs := k * u ^ 2 - (6 * u + 3 * s)
        let d := k * s + 3
        !(lhs % d == k * s + 1 && 3 * s * (lhs / d + 1) ≤ u ^ 2)

private lemma lp11Case2Check_eq_true : lp11Case2Check = true := by decide

private def lp11Case31Check : Bool :=
  allRange 2 17 fun u ↦
    allRange 1 (u - 1) fun s ↦
      allRange 4 (3 + 17 / u) fun k ↦
        if u == 2 && s == 1 && k == 10 then true
        else
          let lhs := k * u ^ 2 - (6 * u + 3 * s)
          let d := k * s + 3
          !(lhs % d == k * s + 2 && 2 * s * (lhs / d + 1) ≤ u ^ 2)

private lemma lp11Case31Check_eq_true : lp11Case31Check = true := by decide

private def lp11Case32Check : Bool :=
  allRange 3 26 fun u ↦
    allRange 2 (lp11Case32SMax u) fun s ↦
      allRange 4 ((6 * u ^ 2 + 27 * s * u - 12 * s) / (s * u ^ 2)) fun k ↦
        let lhs := k * u ^ 2 - (6 * u + 3 * s)
        let d := k * s + 3
        !(lhs % d == k * s + 2 && 3 * s * (lhs / d + 1) ≤ 2 * u ^ 2)

private lemma lp11Case32Check_eq_true : lp11Case32Check = true := by decide

/-- For integers `q ≥ 5`, `u ≥ 2`, `v ∈ {1, 2, 3}`, and `1 ≤ s ≤ u - 1` such that `u ∣ q + 3`,
`4 ≤ (q + 3) / u`, `(q, u) ≠ (17, 2)`, and `(q, u) ≠ (61, 8)`, the floor of
`q u (u + s) / (s (q + 3) + 3 u)` strictly exceeds
`(q u + v) u (u + s) / (s q u + v s + 3 u (u + s)) - 1`. -/
theorem lp11 {q u v s : ℕ} (hq : 5 ≤ q) (hu : 2 ≤ u) (hv : v = 1 ∨ v = 2 ∨ v = 3)
    (hs1 : 1 ≤ s) (hsu : s ≤ u - 1) (hdvd : u ∣ q + 3) (hk : 4 ≤ (q + 3) / u)
    (hne1 : ¬ (q = 17 ∧ u = 2)) (hne2 : ¬ (q = 61 ∧ u = 8)) :
    (((q * u + v) * u * (u + s) : ℕ) : ℝ) /
        ((s * q * u + v * s + 3 * u * (u + s) : ℕ) : ℝ) - 1 <
      ((Nat.floor (((q * u * (u + s) : ℕ) : ℝ) / ((s * (q + 3) + 3 * u : ℕ) : ℝ)) : ℕ) : ℝ) := by
  by_cases hsv : s = 1 ∧ v = 3
  · rcases hsv with ⟨rfl, rfl⟩
    rw [show 1 * q * u + 3 * 1 + 3 * u * (u + 1) = q * u + 3 + 3 * u * (u + 1) by ring,
      show 1 * (q + 3) + 3 * u = q + 3 * (u + 1) by ring]
    exact lp50 hq hu hdvd hk hne1 hne2
  obtain ⟨k, hk_def⟩ : ∃ k, (q + 3) / u = k := ⟨(q + 3) / u, rfl⟩
  rw [hk_def] at hk
  have hku : k * u = q + 3 := by rw [← hk_def]; exact Nat.div_mul_cancel hdvd
  have hku_ge : 8 ≤ k * u := by rw [hku]; exact Nat.add_le_add_right hq 3
  have hq_pos : 0 < q := lt_of_lt_of_le (by decide : 0 < 5) hq
  have hq_eq : q = k * u - 3 := by omega
  have hu_pos : 0 < u := by omega
  refine floor_div_gt_div_sub_one (by positivity)
    (Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos hs1 hq_pos) hu_pos) _) _) ?_
  have hdiv1 : (q * u * (u + s)) / (s * (q + 3) + 3 * u) =
      ((k * u - 3) * (u + s)) / (k * s + 3) := by
    rw [show q * u * (u + s) = u * ((k * u - 3) * (u + s)) by rw [hq_eq]; ring,
      show s * (q + 3) + 3 * u = u * (k * s + 3) by rw [← hku]; ring,
      Nat.mul_div_mul_left _ _ hu_pos]
  have hM_le : 6 * u + 3 * s ≤ k * u ^ 2 := six_u_add_three_s_le hk hu hsu
  let M := k * u ^ 2 - (6 * u + 3 * s)
  let d₀ := k * s + 3
  have hd₀_pos : 0 < d₀ := by positivity
  have hnum_split : (k * u - 3) * (u + s) = d₀ * u + M := by
    dsimp [d₀, M]; zify [show 3 ≤ k * u by omega, hM_le]; ring
  obtain ⟨ℓ, j, hM_div, hj_lt, hdiv_M, hmod_M⟩ :
      ∃ ℓ j, d₀ * ℓ + j = M ∧ j < d₀ ∧ M / d₀ = ℓ ∧ M % d₀ = j :=
    ⟨M / d₀, M % d₀, Nat.div_add_mod M d₀, Nat.mod_lt M hd₀_pos, rfl, rfl⟩
  rw [hdiv1, hnum_split, Nat.mul_add_div hd₀_pos, hdiv_M]
  suffices hdiff : (0 : ℤ) <
      (((u + ℓ + 1) * (s * q * u + v * s + 3 * u * (u + s)) : ℕ) : ℤ) -
        (((q * u + v) * u * (u + s) : ℕ) : ℤ) by omega
  have hq_z : (q : ℤ) = (k : ℤ) * u - 3 := by
    zify [show 3 ≤ k * u by omega] at hq_eq; exact hq_eq
  have hM_z : ((k : ℤ) * s + 3) * ℓ + j = (k : ℤ) * (u : ℤ) ^ 2 - (6 * u + 3 * s) := by
    dsimp [d₀, M] at hM_div; zify [hM_le] at hM_div; exact hM_div
  have hid : (((u + ℓ + 1) * (s * q * u + v * s + 3 * u * (u + s)) : ℕ) : ℤ) -
      (((q * u + v) * u * (u + s) : ℕ) : ℤ) =
      ((k : ℤ) * s - j) * (u : ℤ) ^ 2 + (3 - (v : ℤ)) * (u : ℤ) ^ 2 +
        (v : ℤ) * s + (v : ℤ) * s * ℓ := by
    push_cast; rw [hq_z]; exact lp11_alg_id k u v s ℓ j hM_z
  rw [hid]
  have hv_le : (v : ℤ) ≤ 3 := by rcases hv with rfl | rfl | rfl <;> norm_num
  have hv_pos : (1 : ℤ) ≤ v := by rcases hv with rfl | rfl | rfl <;> norm_num
  have hs_pos : (1 : ℤ) ≤ s := by exact_mod_cast hs1
  have hℓ_nonneg : (0 : ℤ) ≤ ℓ := Int.natCast_nonneg ℓ
  have hu2_nonneg : (0 : ℤ) ≤ (u : ℤ) ^ 2 := sq_nonneg _
  by_cases hj_le : j ≤ k * s
  · have hks_j : (0 : ℤ) ≤ (k : ℤ) * s - j := by
      have : (j : ℤ) ≤ (k : ℤ) * s := by exact_mod_cast hj_le
      linarith
    have h1 : (0 : ℤ) ≤ ((k : ℤ) * s - j) * (u : ℤ) ^ 2 := by positivity
    have h2 : (0 : ℤ) ≤ (3 - (v : ℤ)) * (u : ℤ) ^ 2 := mul_nonneg (by linarith) hu2_nonneg
    have h3 : (1 : ℤ) ≤ (v : ℤ) * s := by nlinarith
    have h4 : (0 : ℤ) ≤ (v : ℤ) * s * ℓ := by positivity
    linarith
  · by_cases hj1 : j = k * s + 1
    · have hj_z : (j : ℤ) = (k : ℤ) * s + 1 := by exact_mod_cast hj1
      rw [hj_z]
      rcases hv with rfl | rfl | rfl
      · rw [show ((k : ℤ) * s - ((k : ℤ) * s + 1)) * (u : ℤ) ^ 2 +
            (3 - ((1 : ℕ) : ℤ)) * (u : ℤ) ^ 2 + ((1 : ℕ) : ℤ) * s + ((1 : ℕ) : ℤ) * s * ℓ =
            (u : ℤ) ^ 2 + s + s * ℓ by push_cast; ring]
        have hsℓ : (0 : ℤ) ≤ (s : ℤ) * ℓ := by positivity
        linarith
      · rw [show ((k : ℤ) * s - ((k : ℤ) * s + 1)) * (u : ℤ) ^ 2 +
            (3 - ((2 : ℕ) : ℤ)) * (u : ℤ) ^ 2 + ((2 : ℕ) : ℤ) * s + ((2 : ℕ) : ℤ) * s * ℓ =
            2 * (s : ℤ) + 2 * (s : ℤ) * ℓ by push_cast; ring]
        have hsℓ : (0 : ℤ) ≤ (s : ℤ) * ℓ := by positivity
        linarith
      · rw [show ((k : ℤ) * s - ((k : ℤ) * s + 1)) * (u : ℤ) ^ 2 +
            (3 - ((3 : ℕ) : ℤ)) * (u : ℤ) ^ 2 + ((3 : ℕ) : ℤ) * s + ((3 : ℕ) : ℤ) * s * ℓ =
            3 * (s : ℤ) * ((ℓ : ℤ) + 1) - (u : ℤ) ^ 2 by push_cast; ring]
        suffices h3sl : u ^ 2 < 3 * s * (ℓ + 1) by
          have : ((u : ℤ) ^ 2) < 3 * (s : ℤ) * ((ℓ : ℤ) + 1) := by exact_mod_cast h3sl
          linarith
        by_contra! hle
        have hM_eq : (k * s + 3) * ℓ + (k * s + 1) = k * u ^ 2 - (6 * u + 3 * s) := by
          dsimp [d₀, M] at hM_div; rwa [hj1] at hM_div
        obtain ⟨hu_le4, hk_le6⟩ := lp11_case2_bounds hk hu hs1 hsu hM_eq hle
        have hstep := allRange_spec (allRange_spec (allRange_spec lp11Case2Check_eq_true
          hu hu_le4) hs1 hsu) hk hk_le6
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
          decide_eq_false_iff_not] at hstep
        exact hstep.elim (fun h1 ↦ h1 (hmod_M.trans hj1)) (fun h2 ↦ h2 (hdiv_M.symm ▸ hle))
    · have hj2 : j = k * s + 2 := by dsimp [d₀] at hj_lt; omega
      have hj_z : (j : ℤ) = (k : ℤ) * s + 2 := by exact_mod_cast hj2
      rw [hj_z]
      rcases hv with rfl | rfl | rfl
      · rw [show ((k : ℤ) * s - ((k : ℤ) * s + 2)) * (u : ℤ) ^ 2 +
            (3 - ((1 : ℕ) : ℤ)) * (u : ℤ) ^ 2 + ((1 : ℕ) : ℤ) * s + ((1 : ℕ) : ℤ) * s * ℓ =
            (s : ℤ) + (s : ℤ) * ℓ by push_cast; ring]
        have hsℓ : (0 : ℤ) ≤ (s : ℤ) * ℓ := by positivity
        linarith
      · rw [show ((k : ℤ) * s - ((k : ℤ) * s + 2)) * (u : ℤ) ^ 2 +
            (3 - ((2 : ℕ) : ℤ)) * (u : ℤ) ^ 2 + ((2 : ℕ) : ℤ) * s + ((2 : ℕ) : ℤ) * s * ℓ =
            2 * (s : ℤ) * ((ℓ : ℤ) + 1) - (u : ℤ) ^ 2 by push_cast; ring]
        suffices h2sl : u ^ 2 < 2 * s * (ℓ + 1) by
          have : ((u : ℤ) ^ 2) < 2 * (s : ℤ) * ((ℓ : ℤ) + 1) := by exact_mod_cast h2sl
          linarith
        by_contra! hle
        have hM_eq : (k * s + 3) * ℓ + (k * s + 2) = k * u ^ 2 - (6 * u + 3 * s) := by
          dsimp [d₀, M] at hM_div; rwa [hj2] at hM_div
        obtain ⟨hu_le17, hk_le⟩ := lp11_case31_bounds hk hu hs1 hsu hM_eq hle
        have hstep := allRange_spec (allRange_spec (allRange_spec lp11Case31Check_eq_true
          hu hu_le17) hs1 hsu) hk hk_le
        have hcond : (u == 2 && s == 1 && k == 10) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases hu2 : u = 2
          · right; intro hk10; subst hu2 hk10; exact hne1 ⟨by omega, rfl⟩
          · left; left; exact hu2
        rw [hcond] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne, decide_eq_false_iff_not] at hstep
        exact hstep.elim (fun h1 ↦ h1 (hmod_M.trans hj2)) (fun h2 ↦ h2 (hdiv_M.symm ▸ hle))
      · rw [show ((k : ℤ) * s - ((k : ℤ) * s + 2)) * (u : ℤ) ^ 2 +
            (3 - ((3 : ℕ) : ℤ)) * (u : ℤ) ^ 2 + ((3 : ℕ) : ℤ) * s + ((3 : ℕ) : ℤ) * s * ℓ =
            3 * (s : ℤ) * ((ℓ : ℤ) + 1) - 2 * (u : ℤ) ^ 2 by push_cast; ring]
        have hs2 : 2 ≤ s := by by_contra! hs_lt2; exact hsv ⟨by omega, rfl⟩
        have hu3 : 3 ≤ u := by omega
        suffices h3sl : 2 * u ^ 2 < 3 * s * (ℓ + 1) by
          have : 2 * ((u : ℤ) ^ 2) < 3 * (s : ℤ) * ((ℓ : ℤ) + 1) := by exact_mod_cast h3sl
          linarith
        by_contra! hle
        have hM_eq : (k * s + 3) * ℓ + (k * s + 2) = k * u ^ 2 - (6 * u + 3 * s) := by
          dsimp [d₀, M] at hM_div; rwa [hj2] at hM_div
        obtain ⟨hu_le26, hs_le, hk_le⟩ := lp11_case32_bounds hk hu3 hs2 hsu hM_eq hle
        have hstep := allRange_spec (allRange_spec (allRange_spec lp11Case32Check_eq_true
          hu3 hu_le26) hs2 hs_le) hk hk_le
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
          decide_eq_false_iff_not] at hstep
        exact hstep.elim (fun h1 ↦ h1 (hmod_M.trans hj2)) (fun h2 ↦ h2 (hdiv_M.symm ▸ hle))

/-! ### 3. Exceptional Pair $(8, 61)$ and Optimality for $\Upsilon(p, q) \le 3$ -/

private def lp12SmallCheck : Bool :=
  allRange 1 154 fun s ↦
    3912 * (8 + s) < ((61 * (8 + s)) / (8 * s + 3) + 1) * (513 * s + 192)

private lemma lp12SmallCheck_eq_true : lp12SmallCheck = true := by decide

/-- For every positive integer `s ≠ 155`, the floor of `61 * (8 + s) / (8 * s + 3)` strictly
exceeds `3912 * (8 + s) / (513 * s + 192) - 1`. -/
theorem lp12 {s : ℕ} (hs1 : 1 ≤ s) (hs155 : s ≠ 155) :
    ((3912 * (8 + s) : ℕ) : ℝ) / ((513 * s + 192 : ℕ) : ℝ) - 1 <
      ((Nat.floor (((61 * (8 + s) : ℕ) : ℝ) / ((8 * s + 3 : ℕ) : ℝ)) : ℕ) : ℝ) := by
  refine floor_div_gt_div_sub_one (by positivity) (by positivity) ?_
  by_cases hs154 : s ≤ 154
  · simpa only [decide_eq_true_eq] using allRange_spec lp12SmallCheck_eq_true hs1 hs154
  · have hdiv7 : 7 ≤ (61 * (8 + s)) / (8 * s + 3) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have hmul8 : 3912 * (8 + s) < 8 * (513 * s + 192) := by omega
    nlinarith

/-- At the excluded shift `s = 155`, both sides of the floor inequality for `(8, 61)`
equal `7`. -/
theorem lp12_eq_at_155 :
    ((3912 * (8 + 155) : ℕ) : ℝ) / ((513 * 155 + 192 : ℕ) : ℝ) - 1 =
      ((Nat.floor (((61 * (8 + 155) : ℕ) : ℝ) / ((8 * 155 + 3 : ℕ) : ℝ)) : ℕ) : ℝ) := by
  rw [nat_floor_div_nat (61 * (8 + 155)) (8 * 155 + 3) (by decide)]
  norm_num

/-- For positive integers `p < q` with `upsilon p q = 3` and `p / q ≠ 10 / 17`, the greedy
algorithm produces the unique best two-term Egyptian underapproximation of `p / q`. -/
theorem lc {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hu : upsilon p q = 3)
    (hne_10_17 : (p : ℝ) / q ≠ 10 / 17) :
    Real.IsUniqueBestEgyptianUnderapprox ((p : ℝ) / q) 2 := by
  have hp_ge3 : 3 ≤ p := by have := upsilon_le p q; omega
  by_cases hp3 : p = 3
  · subst hp3
    have hq_div3 : 3 ∣ q := by
      have hd := dvd_add_upsilon (by omega : 0 < 3) q; rw [hu] at hd; omega
    obtain ⟨n, hq_eq⟩ := hq_div3
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((3 : ℕ) : ℝ) / (q : ℝ) = ((1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [hq_eq]; push_cast; field_simp
    rw [hcast]
    exact Real.isUniqueBestEgyptianUnderapprox_of_dvd_add_one Nat.one_pos (by omega) (one_dvd _) 2
  have hp_ge4 : 4 ≤ p := by omega
  have hq_ge5 : 5 ≤ q := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h0 : 0 < (p : ℝ) / q := div_pos (Nat.cast_pos.mpr hp) hq_pos
  have h1 : (p : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hpq.le)
  have hdvd_p : p ∣ q + 3 := by have := dvd_add_upsilon hp q; rwa [hu] at this
  have ha₀ : Real.egyptianGreedy ((p : ℝ) / q) 0 = (q + 3) / p := by
    rw [egyptianGreedy_zero_of_upsilon hp hpq.le, hu]
  set u := Real.egyptianGreedy ((p : ℝ) / q) 0
  have hpu : p * u = q + 3 := by rw [ha₀]; exact Nat.mul_div_cancel' hdvd_p
  have hu_ge2 : 2 ≤ u := Real.two_le_egyptianGreedy h0 h1 0
  have hrem1 : Real.egyptianGreedyRem ((p : ℝ) / q) 1 = (3 : ℝ) / ((q : ℝ) * (u : ℝ)) := by
    rw [Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero]
    have hpu_r : (p : ℝ) * (u : ℝ) = (q : ℝ) + 3 := by exact_mod_cast hpu
    have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    calc (p : ℝ) / q - 1 / (u : ℝ) = ((p : ℝ) * u - q) / ((q : ℝ) * u) := by field_simp
      _ = 3 / ((q : ℝ) * u) := by rw [hpu_r]; ring
  set v := 3 - q * u % 3
  have hv_cases : v = 1 ∨ v = 2 ∨ v = 3 := by
    have : q * u % 3 < 3 := Nat.mod_lt _ (by omega); dsimp [v]; omega
  have ha₁_eq : 3 * Real.egyptianGreedy ((p : ℝ) / q) 1 = q * u + v := by
    rw [Real.egyptianGreedy_def, hrem1, Real.egyptianGreedyStep_def,
      show 1 / ((3 : ℝ) / ((q : ℝ) * (u : ℝ))) = ((q * u : ℕ) : ℝ) / ((3 : ℕ) : ℝ) by
        push_cast; rw [one_div_div],
      nat_floor_div_nat (q * u) 3 (by omega)]
    have := Nat.div_add_mod (q * u) 3; have := Nat.mod_lt (q * u) (by omega : 0 < 3)
    change 3 * (q * u / 3 + 1) = q * u + (3 - q * u % 3); omega
  refine two_term_contradiction_of_floor_bound hp hpq (by omega) hpu ha₁_eq fun s hs1 hsu ↦ ?_
  by_cases h61 : q = 61 ∧ u = 8
  · rcases h61 with ⟨rfl, hu8⟩
    have hv1 : v = 1 := by dsimp [v]; rw [hu8]
    rw [hv1]
    change (((61 * u + 1) * u * (u + s) : ℕ) : ℝ) /
        ((s * 61 * u + 1 * s + 3 * u * (u + s) : ℕ) : ℝ) - 1 <
      ((Nat.floor (((61 * u * (u + s) : ℕ) : ℝ) / ((s * (61 + 3) + 3 * u : ℕ) : ℝ)) : ℕ) : ℝ)
    rw [hu8, show ((61 * 8 + 1) * 8 * (8 + s) : ℕ) = 3912 * (8 + s) by ring,
      show (s * 61 * 8 + 1 * s + 3 * 8 * (8 + s) : ℕ) = 513 * s + 192 by ring,
      show (((61 * 8 * (8 + s) : ℕ) : ℝ) / ((s * (61 + 3) + 3 * 8 : ℕ) : ℝ)) =
        ((61 * (8 + s) : ℕ) : ℝ) / ((8 * s + 3 : ℕ) : ℝ) by
        rw [show 61 * 8 * (8 + s) = 8 * (61 * (8 + s)) by ring,
          show s * (61 + 3) + 3 * 8 = 8 * (8 * s + 3) by ring]
        push_cast; field_simp]
    exact lp12 hs1 (by omega : s ≠ 155)
  · have hdvd_u : u ∣ q + 3 := ⟨p, by linarith⟩
    have hk_ge4 : 4 ≤ (q + 3) / u := by
      rw [← hpu, Nat.mul_div_cancel p (by omega : 0 < u)]; omega
    have hne1 : ¬ (q = 17 ∧ u = 2) := by
      rintro ⟨rfl, hu2⟩
      have hp10 : p = 10 := by rw [hu2] at hpu; linarith
      subst hp10; exact hne_10_17 (by norm_num)
    exact lp11 hq_ge5 hu_ge2 hv_cases hs1 hsu hdvd_u hk_ge4 hne1 h61

/-- For positive integers `p < q` with `upsilon p q ≤ 3` and `p / q ≠ 10 / 17`, the greedy
algorithm produces the unique best two-term Egyptian underapproximation of `p / q`. -/
theorem isUniqueBest_two_of_upsilon_le_three {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hu : upsilon p q ≤ 3) (hne : (p : ℝ) / q ≠ 10 / 17) :
    Real.IsUniqueBestEgyptianUnderapprox ((p : ℝ) / q) 2 := by
  have hu_pos : 0 < upsilon p q := upsilon_pos hp q
  rcases (show upsilon p q = 1 ∨ upsilon p q = 2 ∨ upsilon p q = 3 by omega) with hu1 | hu2 | hu3
  · exact isUniqueBest_of_upsilon_eq_one hp hpq hu1 2
  · exact mk01 hp hpq hu2
  · exact lc hp hpq hu3 hne

/-- For `(p, q) = (4, 9)`, one has `upsilon 4 9 = 3` and the greedy algorithm produces the unique
best two-term Egyptian underapproximation of `4 / 9`. -/
theorem example_four_ninths_unique_best_two :
    upsilon 4 9 = 3 ∧ Real.IsUniqueBestEgyptianUnderapprox (4 / 9) 2 := by
  have hu : upsilon 4 9 = 3 := by rw [upsilon_def]
  refine ⟨hu, ?_⟩
  rw [show (4 : ℝ) / 9 = ((4 : ℕ) : ℝ) / (9 : ℕ) by norm_num]
  exact lc (p := 4) (q := 9) (by decide) (by decide) hu (by norm_num)

/-- For the exceptional pair `(p, q) = (8, 61)`, one has `upsilon 8 61 = 3` and the greedy
algorithm produces the unique best two-term Egyptian underapproximation of `8 / 61`. -/
theorem example_eight_sixtyfirsts_unique_best_two :
    upsilon 8 61 = 3 ∧ Real.IsUniqueBestEgyptianUnderapprox (8 / 61) 2 := by
  have hu : upsilon 8 61 = 3 := by rw [upsilon_def]
  refine ⟨hu, ?_⟩
  rw [show (8 : ℝ) / 61 = ((8 : ℕ) : ℝ) / (61 : ℕ) by norm_num]
  exact lc (p := 8) (q := 61) (by decide) (by decide) hu (by norm_num)

/-! ### 4. Classification of Two-Term Underapproximations at $10 / 17$ -/

/-- The initial greedy denominator of `10 / 17` is `2`. -/
theorem egyptianGreedy_ten_seventeenths_zero : Real.egyptianGreedy (10 / 17) 0 = 2 := by
  rw [Real.egyptianGreedy_zero]
  exact (Real.egyptianGreedyStep_eq_iff (by norm_num) (by omega)).mpr ⟨by norm_num, by norm_num⟩

/-- The second greedy denominator of `10 / 17` is `12`. -/
theorem egyptianGreedy_ten_seventeenths_one : Real.egyptianGreedy (10 / 17) 1 = 12 := by
  rw [Real.egyptianGreedy_def, Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero,
    egyptianGreedy_ten_seventeenths_zero, show (10 : ℝ) / 17 - 1 / (2 : ℕ) = 3 / 34 by norm_num]
  exact (Real.egyptianGreedyStep_eq_iff (by norm_num) (by omega)).mpr ⟨by norm_num, by norm_num⟩

/-- Among ordered positive integer pairs `0 < x₀ ≤ x₁`, the two-term Egyptian fractions satisfying
`7 / 12 ≤ 1 / x₀ + 1 / x₁ < 10 / 17` are precisely `(2, 12)` and `(3, 4)`. -/
theorem ten_seventeenths_two_term_lt_iff {x₀ x₁ : ℕ} (hx₀ : 0 < x₀) (hx₀₁ : x₀ ≤ x₁) :
    ((7 : ℝ) / 12 ≤ 1 / (x₀ : ℝ) + 1 / (x₁ : ℝ) ∧
        1 / (x₀ : ℝ) + 1 / (x₁ : ℝ) < 10 / 17) ↔
      (x₀ = 2 ∧ x₁ = 12) ∨ (x₀ = 3 ∧ x₁ = 4) := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, ?_⟩
  · have hx₀_r : (0 : ℝ) < x₀ := Nat.cast_pos.mpr hx₀
    have hx₁_pos : 0 < x₁ := lt_of_lt_of_le hx₀ hx₀₁
    have hx₁_r : (0 : ℝ) < x₁ := Nat.cast_pos.mpr hx₁_pos
    have hx₀_ne : (x₀ : ℝ) ≠ 0 := hx₀_r.ne'
    have hx₁_ne : (x₁ : ℝ) ≠ 0 := hx₁_r.ne'
    have hlo_r : 7 * (x₀ : ℝ) * x₁ ≤ 12 * ((x₁ : ℝ) + x₀) := by
      have hmul := mul_le_mul_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ 12 * x₀ * x₁)
      have h2 : (1 / (x₀ : ℝ) + 1 / (x₁ : ℝ)) * (12 * x₀ * x₁) = 12 * (x₁ + x₀) := by
        field_simp
      linarith
    have hhi_r : 17 * ((x₁ : ℝ) + x₀) < 10 * (x₀ : ℝ) * x₁ := by
      have hmul := mul_lt_mul_of_pos_right hhi (by positivity : (0 : ℝ) < 17 * x₀ * x₁)
      have h1 : (1 / (x₀ : ℝ) + 1 / (x₁ : ℝ)) * (17 * x₀ * x₁) = 17 * (x₁ + x₀) := by
        field_simp
      linarith
    have hlo_nat : 7 * x₀ * x₁ ≤ 12 * (x₁ + x₀) := by exact_mod_cast hlo_r
    have hhi_nat : 17 * (x₁ + x₀) < 10 * x₀ * x₁ := by exact_mod_cast hhi_r
    have hx₀_ge2 : 2 ≤ x₀ := by
      by_contra! hlt2
      have hx₀1 : x₀ = 1 := by omega
      subst hx₀1
      omega
    have hx₀_le3 : x₀ ≤ 3 := by nlinarith
    rcases (show x₀ = 2 ∨ x₀ = 3 by omega) with rfl | rfl
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Among ordered positive integer pairs `0 < x₀ ≤ x₁`, the two-term Egyptian fractions equal to
the greedy two-term sum `1 / 2 + 1 / 12` for `10 / 17` are precisely `(2, 12)` and `(3, 4)`. -/
theorem ten_seventeenths_two_term_eq_iff {x₀ x₁ : ℕ} (hx₀ : 0 < x₀) (hx₀₁ : x₀ ≤ x₁) :
    1 / (x₀ : ℝ) + 1 / (x₁ : ℝ) =
        1 / (Real.egyptianGreedy (10 / 17) 0 : ℝ) +
          1 / (Real.egyptianGreedy (10 / 17) 1 : ℝ) ↔
      (x₀ = 2 ∧ x₁ = 12) ∨ (x₀ = 3 ∧ x₁ = 4) := by
  rw [egyptianGreedy_ten_seventeenths_zero, egyptianGreedy_ten_seventeenths_one,
    show (1 : ℝ) / (2 : ℕ) + 1 / (12 : ℕ) = 7 / 12 by norm_num]
  refine ⟨fun heq ↦ (ten_seventeenths_two_term_lt_iff hx₀ hx₀₁).mp ⟨heq.ge, ?_⟩, ?_⟩
  · rw [heq]; norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- At `θ = 10 / 17`, the greedy algorithm produces a best two-term Egyptian
underapproximation. -/
theorem isBest_ten_seventeenths_two : Real.IsBestEgyptianUnderapprox (10 / 17) 2 := by
  rw [Real.isBestEgyptianUnderapprox_iff]
  have hg_sum : ∑ i : Fin 2, 1 / (Real.egyptianGreedy (10 / 17) i : ℝ) = 7 / 12 := by
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      egyptianGreedy_ten_seventeenths_zero, egyptianGreedy_ten_seventeenths_one]
    norm_num
  rw [hg_sum]
  refine ⟨by norm_num, fun y hy_pos hy_lt ↦ ?_⟩
  rw [Fin.sum_univ_two] at hy_lt ⊢
  by_contra! hgt
  rcases le_total (y 0) (y 1) with hle | hle
  · rcases (ten_seventeenths_two_term_lt_iff (hy_pos 0) hle).mp ⟨hgt.le, hy_lt⟩ with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> (rw [h0, h1] at hgt; norm_num at hgt)
  · rw [add_comm] at hgt hy_lt
    rcases (ten_seventeenths_two_term_lt_iff (hy_pos 1) hle).mp ⟨hgt.le, hy_lt⟩ with
      ⟨h1, h0⟩ | ⟨h1, h0⟩ <;> (rw [h1, h0] at hgt; norm_num at hgt)

/-- At `θ = 10 / 17`, the greedy two-term Egyptian underapproximation `1 / 2 + 1 / 12` is not the
unique best two-term underapproximation, since `1 / 3 + 1 / 4 = 1 / 2 + 1 / 12 < 10 / 17`. -/
theorem not_isUniqueBest_ten_seventeenths_two :
    ¬ Real.IsUniqueBestEgyptianUnderapprox (10 / 17) 2 := by
  intro huniq
  have huniq_fn := (Real.isUniqueBestEgyptianUnderapprox_iff (10 / 17) 2).mp huniq |>.2
  let x : Fin 2 → ℕ := ![3, 4]
  have hx_pos : ∀ i : Fin 2, 0 < x i := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hx_mono : Monotone x := Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num [x]⟩,
      Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h (by decide), fun _ ↦ le_rfl⟩⟩
  have hx_eq_sum : (∑ i : Fin 2, 1 / (x i : ℝ)) =
      ∑ i : Fin 2, 1 / (Real.egyptianGreedy (10 / 17) i : ℝ) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      egyptianGreedy_ten_seventeenths_zero, egyptianGreedy_ten_seventeenths_one]
    norm_num [x]
  have h0_eq : x 0 = Real.egyptianGreedy (10 / 17) 0 :=
    congrFun (huniq_fn x hx_pos hx_mono hx_eq_sum) 0
  rw [egyptianGreedy_ten_seventeenths_zero] at h0_eq
  dsimp [x] at h0_eq
  omega

end Papers.arxiv_2306_12564
