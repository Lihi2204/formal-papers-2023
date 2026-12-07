module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hùng Việt Chu, "A Threshold for the Best Two-term Underapproximation by Egyptian Fractions",
arXiv:2306.12564 (v2), https://arxiv.org/abs/2306.12564v2. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2306_12564.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Best Two-Term Egyptian Underapproximations for $\Upsilon(p, q) \le 2$ (`arXiv:2306.12564v2`)

This module formalizes Remark 1.4 and Sections 2.1–2.2 of Hùng Việt Chu,
*"A Threshold for the Best Two-term Underapproximation by Egyptian Fractions"*
(`arXiv:2306.12564v2`), establishing the general two-term greedy reduction lemmas and proving
that for every rational number $p / q \in (0, 1)$ with $\Upsilon(p, q) = 2$, the greedy algorithm
$\mathcal{G}$ produces the unique best two-term Egyptian underapproximation.
Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- Unique best $m$-term greedy underapproximation when $\Upsilon(p, q) = 1$:
  `Papers.arxiv_2306_12564.isUniqueBest_of_upsilon_eq_one`.
- Two-term greedy denominator window and reciprocal comparison:
  `Papers.arxiv_2306_12564.lp2`, `Papers.arxiv_2306_12564.lp3`,
  `Papers.arxiv_2306_12564.two_term_contradiction_of_floor_bound`.
- Diophantine floor inequality and $\Upsilon(p, q) = 2$ optimality:
  `Papers.arxiv_2306_12564.lp1`, `Papers.arxiv_2306_12564.mk01`,
  `Papers.arxiv_2306_12564.example_three_tenths_unique_best_two`.

## Source correspondence

- `Egyptian_v3.tex` (`arXiv:2306.12564v2`):
  - Section 1, Remark following Theorem `\ref{mk0}` ($\Upsilon(p, q) = 1$):
    `Papers.arxiv_2306_12564.isUniqueBest_of_upsilon_eq_one`.
  - Section 2.1, Lemma `\ref{lp2}`: `Papers.arxiv_2306_12564.lp2`.
  - Section 2.1, Lemma `\ref{lp3}`: `Papers.arxiv_2306_12564.lp3`.
  - Section 2.1–2.3, Shared contradiction reduction via `\eqref{ep9}`:
    `Papers.arxiv_2306_12564.two_term_contradiction_of_floor_bound`.
  - Section 2.2, Lemma `\ref{lp1}`: `Papers.arxiv_2306_12564.lp1`.
  - Section 2.2, Theorem `\ref{mk01}`: `Papers.arxiv_2306_12564.mk01`,
    `Papers.arxiv_2306_12564.example_three_tenths_unique_best_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12564

/-! ### 1. Case $\Upsilon(p, q) = 1$ and Two-Term Greedy Reduction Lemmas -/

/-- For positive integers `p < q` satisfying `upsilon p q = 1`, the greedy algorithm produces
the unique best `m`-term Egyptian underapproximation of `p / q` for every `m : ℕ`. -/
theorem isUniqueBest_of_upsilon_eq_one {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hu : upsilon p q = 1) (m : ℕ) :
    Real.IsUniqueBestEgyptianUnderapprox ((p : ℝ) / q) m :=
  Real.isUniqueBestEgyptianUnderapprox_of_dvd_add_one hp hpq
    ((upsilon_eq_one_iff hp).mp hu) m

/-- For `θ ∈ (0, 1]` with initial greedy denominators `a₀` and `a₁`, any distinct ordered pair
`(x₁, x₂) ≠ (a₀, a₁)` with `2 ≤ x₁ ≤ x₂` and `1 / a₀ + 1 / a₁ ≤ 1 / x₁ + 1 / x₂ < θ`
satisfies `a₀ + 1 ≤ x₁ ≤ 2 * a₀ - 1`. -/
theorem lp2 {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {x₁ x₂ : ℕ}
    (hx₁ : 2 ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (hne : (x₁, x₂) ≠ (Real.egyptianGreedy θ 0, Real.egyptianGreedy θ 1))
    (hlow : 1 / (Real.egyptianGreedy θ 0 : ℝ) + 1 / (Real.egyptianGreedy θ 1 : ℝ) ≤
      1 / (x₁ : ℝ) + 1 / (x₂ : ℝ))
    (hhigh : 1 / (x₁ : ℝ) + 1 / (x₂ : ℝ) < θ) :
    Real.egyptianGreedy θ 0 + 1 ≤ x₁ ∧ x₁ ≤ 2 * Real.egyptianGreedy θ 0 - 1 := by
  have hb := Real.two_term_egyptianGreedy_bounds h0 h1 hx₁ hx₁₂ hne hlow hhigh
  exact ⟨hb.1, hb.2.1⟩

/-- For `θ ∈ (0, 1]` with initial greedy denominators `a₀` and `a₁`, if `(x₁, x₂) ≠ (a₀, a₁)`
satisfies `2 ≤ x₁ ≤ x₂` and `1 / a₀ + 1 / a₁ ≤ 1 / x₁ + 1 / x₂ < θ`, then the greedy step
denominator `G(θ - 1 / x₁)` satisfies `G(θ - 1 / x₁) ≤ (1 / a₀ + 1 / a₁ - 1 / x₁)⁻¹`. -/
theorem lp3 {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {x₁ x₂ : ℕ}
    (hx₁ : 2 ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (hne : (x₁, x₂) ≠ (Real.egyptianGreedy θ 0, Real.egyptianGreedy θ 1))
    (hlow : 1 / (Real.egyptianGreedy θ 0 : ℝ) + 1 / (Real.egyptianGreedy θ 1 : ℝ) ≤
      1 / (x₁ : ℝ) + 1 / (x₂ : ℝ))
    (hhigh : 1 / (x₁ : ℝ) + 1 / (x₂ : ℝ) < θ) :
    (Real.egyptianGreedyStep (θ - 1 / (x₁ : ℝ)) : ℝ) ≤
      (1 / (Real.egyptianGreedy θ 0 : ℝ) + 1 / (Real.egyptianGreedy θ 1 : ℝ) -
        1 / (x₁ : ℝ))⁻¹ := by
  have hx₂_pos : 0 < x₂ := by omega
  have hx₂_real : (0 : ℝ) < x₂ := Nat.cast_pos.mpr hx₂_pos
  have hrem_pos : 0 < θ - 1 / (x₁ : ℝ) := by
    have : 0 < 1 / (x₂ : ℝ) := one_div_pos.mpr hx₂_real
    linarith
  have hlt_x₂ : 1 / (x₂ : ℝ) < θ - 1 / (x₁ : ℝ) := by linarith
  have hle_step : Real.egyptianGreedyStep (θ - 1 / (x₁ : ℝ)) ≤ x₂ :=
    (Real.one_div_lt_iff_egyptianGreedyStep_le hrem_pos hx₂_pos).mp hlt_x₂
  have hstep_pos : (0 : ℝ) < Real.egyptianGreedyStep (θ - 1 / (x₁ : ℝ)) :=
    Nat.cast_pos.mpr (Real.egyptianGreedyStep_pos _)
  have hinv_le : 1 / (x₂ : ℝ) ≤ 1 / (Real.egyptianGreedyStep (θ - 1 / (x₁ : ℝ)) : ℝ) :=
    one_div_le_one_div_of_le hstep_pos (by exact_mod_cast hle_step)
  have hdiff_le : 1 / (Real.egyptianGreedy θ 0 : ℝ) + 1 / (Real.egyptianGreedy θ 1 : ℝ) -
      1 / (x₁ : ℝ) ≤ 1 / (Real.egyptianGreedyStep (θ - 1 / (x₁ : ℝ)) : ℝ) := by
    linarith
  have hx₁_ge : Real.egyptianGreedy θ 0 + 1 ≤ x₁ :=
    (lp2 h0 h1 hx₁ hx₁₂ hne hlow hhigh).1
  have ha₀_pos : (0 : ℝ) < Real.egyptianGreedy θ 0 :=
    Nat.cast_pos.mpr (Real.egyptianGreedy_pos θ 0)
  have ha₁_pos : (0 : ℝ) < Real.egyptianGreedy θ 1 :=
    Nat.cast_pos.mpr (Real.egyptianGreedy_pos θ 1)
  have hinv_x₁_lt : 1 / (x₁ : ℝ) < 1 / (Real.egyptianGreedy θ 0 : ℝ) :=
    one_div_lt_one_div_of_lt ha₀_pos
      (by exact_mod_cast (by omega : Real.egyptianGreedy θ 0 < x₁))
  have hdiff_pos : 0 < 1 / (Real.egyptianGreedy θ 0 : ℝ) + 1 / (Real.egyptianGreedy θ 1 : ℝ) -
      1 / (x₁ : ℝ) := by
    have : 0 < 1 / (Real.egyptianGreedy θ 1 : ℝ) := one_div_pos.mpr ha₁_pos
    linarith
  have hinv_swap := one_div_le_one_div_of_le hdiff_pos hdiff_le
  rw [inv_eq_one_div]
  rwa [one_div_one_div] at hinv_swap

/-- If `0 < p < q`, `0 < r`, `p * a₀ = q + r`, and `r * a₁ = q * a₀ + v` for the first two
greedy denominators `a₀, a₁` of `p / q`, and the associated strict floor lower bound holds for
every shift `1 ≤ s ≤ a₀ - 1`, then the greedy algorithm produces the unique best two-term
Egyptian underapproximation of `p / q`. -/
theorem two_term_contradiction_of_floor_bound {p q r v : ℕ}
    (hp : 0 < p) (hpq : p < q) (hr : 0 < r)
    (hpu : p * Real.egyptianGreedy ((p : ℝ) / q) 0 = q + r)
    (ha₁_eq : r * Real.egyptianGreedy ((p : ℝ) / q) 1 =
      q * Real.egyptianGreedy ((p : ℝ) / q) 0 + v)
    (hfloor : ∀ s, 1 ≤ s → s ≤ Real.egyptianGreedy ((p : ℝ) / q) 0 - 1 →
      (((q * Real.egyptianGreedy ((p : ℝ) / q) 0 + v) *
        Real.egyptianGreedy ((p : ℝ) / q) 0 *
        (Real.egyptianGreedy ((p : ℝ) / q) 0 + s) : ℕ) : ℝ) /
        ((s * q * Real.egyptianGreedy ((p : ℝ) / q) 0 + v * s +
          r * Real.egyptianGreedy ((p : ℝ) / q) 0 *
          (Real.egyptianGreedy ((p : ℝ) / q) 0 + s) : ℕ) : ℝ) - 1 <
      ((Nat.floor (((q * Real.egyptianGreedy ((p : ℝ) / q) 0 *
        (Real.egyptianGreedy ((p : ℝ) / q) 0 + s) : ℕ) : ℝ) /
        ((s * (q + r) + r * Real.egyptianGreedy ((p : ℝ) / q) 0 : ℕ) : ℝ)) : ℕ) : ℝ)) :
    Real.IsUniqueBestEgyptianUnderapprox ((p : ℝ) / q) 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h0 : 0 < (p : ℝ) / q := div_pos hp_pos hq_pos
  have h1 : (p : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hpq.le)
  set u := Real.egyptianGreedy ((p : ℝ) / q) 0
  have hu_ge2 : 2 ≤ u := Real.two_le_egyptianGreedy h0 h1 0
  have hpu_r : (p : ℝ) * (u : ℝ) = (q : ℝ) + (r : ℝ) := by exact_mod_cast hpu
  refine Real.isUniqueBestEgyptianUnderapprox_of_monotone h0 h1 fun x hx_pos hx_mono hlow hlt ↦ ?_
  by_contra! hne_fn
  have hne_pair : (x 0, x 1) ≠ (u, Real.egyptianGreedy ((p : ℝ) / q) 1) := by
    intro heq
    apply hne_fn
    funext i
    match i with
    | ⟨0, _⟩ => exact congrArg Prod.fst heq
    | ⟨1, _⟩ => exact congrArg Prod.snd heq
  have hsum_low : 1 / (u : ℝ) + 1 / (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) ≤
      1 / (x 0 : ℝ) + 1 / (x 1 : ℝ) := by
    simpa only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] using hlow
  have hsum_high : 1 / (x 0 : ℝ) + 1 / (x 1 : ℝ) < (p : ℝ) / q := by
    simpa only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] using hlt
  have hx₀_ge2 : 2 ≤ x 0 := by
    have hlt_x0 : (1 : ℝ) / (x 0 : ℝ) < (p : ℝ) / q := by
      have hpos_x1 : 0 < 1 / (x 1 : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (hx_pos 1))
      linarith
    have hstep_le := (Real.one_div_lt_iff_egyptianGreedyStep_le h0 (hx_pos 0)).mp hlt_x0
    rw [← Real.egyptianGreedy_zero] at hstep_le
    omega
  have hx₀_bounds := lp2 h0 h1 hx₀_ge2 (hx_mono (by decide : (0 : Fin 2) ≤ 1))
    hne_pair hsum_low hsum_high
  obtain ⟨s, hs_eq⟩ : ∃ s, x 0 = u + s := ⟨x 0 - u, by omega⟩
  have hs1 : 1 ≤ s := by omega
  have hsu : s ≤ u - 1 := by omega
  have hlp3 := lp3 h0 h1 hx₀_ge2 (hx_mono (by decide : (0 : Fin 2) ≤ 1))
    hne_pair hsum_low hsum_high
  rw [hs_eq] at hlp3
  have hrem_us : (p : ℝ) / q - 1 / ((u + s : ℕ) : ℝ) =
      ((s * (q + r) + r * u : ℕ) : ℝ) / ((q * u * (u + s) : ℕ) : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hus_ne : (u : ℝ) + (s : ℝ) ≠ 0 := by positivity
    push_cast
    calc (p : ℝ) / q - 1 / ((u : ℝ) + s)
        = ((p : ℝ) * u * (u + s) - q * u) / (q * u * (u + s)) := by field_simp
      _ = ((q + r) * (u + s) - q * u) / (q * u * (u + s)) := by rw [hpu_r]
      _ = ((s : ℝ) * (q + r) + r * u) / (q * u * (u + s)) := by ring
  have hstep_eq : Real.egyptianGreedyStep ((p : ℝ) / q - 1 / ((u + s : ℕ) : ℝ)) =
      Nat.floor (((q * u * (u + s) : ℕ) : ℝ) / ((s * (q + r) + r * u : ℕ) : ℝ)) + 1 := by
    rw [Real.egyptianGreedyStep_def, hrem_us, one_div_div]
  have hrhs_eq : (1 / (u : ℝ) + 1 / (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) -
      1 / ((u + s : ℕ) : ℝ))⁻¹ =
      (((q * u + v) * u * (u + s) : ℕ) : ℝ) /
        ((s * q * u + v * s + r * u * (u + s) : ℕ) : ℝ) := by
    have ha₁_r : (r : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) =
        (q : ℝ) * (u : ℝ) + (v : ℝ) := by exact_mod_cast ha₁_eq
    have ha₁_pos : (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Real.egyptianGreedy_pos _ 1).ne'
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hus_ne : (u : ℝ) + (s : ℝ) ≠ 0 := by positivity
    have hden_ne : (s : ℝ) * (q : ℝ) * (u : ℝ) + (v : ℝ) * (s : ℝ) +
        (r : ℝ) * (u : ℝ) * ((u : ℝ) + (s : ℝ)) ≠ 0 := by positivity
    push_cast
    rw [inv_eq_iff_eq_inv]
    calc 1 / (u : ℝ) + 1 / (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) - 1 / ((u : ℝ) + s)
        = 1 / (u : ℝ) + (r : ℝ) / ((r : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ)) -
            1 / ((u : ℝ) + s) := by field_simp
      _ = 1 / (u : ℝ) + (r : ℝ) / ((q : ℝ) * u + v) - 1 / ((u : ℝ) + s) := by rw [ha₁_r]
      _ = ((s : ℝ) * q * u + v * s + r * u * (u + s)) /
            (((q : ℝ) * u + v) * u * (u + s)) := by field_simp; ring
      _ = (((((q : ℝ) * u + v) * u * (u + s)) /
            ((s : ℝ) * q * u + v * s + r * u * (u + s))))⁻¹ := by rw [inv_div]
  rw [hstep_eq, hrhs_eq, Nat.cast_add, Nat.cast_one] at hlp3
  have hf := hfloor s hs1 hsu
  linarith

/-! ### 2. Diophantine Floor Bound and Optimality for $\Upsilon(p, q) = 2$ -/

private lemma nat_floor_div_nat (A B : ℕ) (hB : 0 < B) :
    Nat.floor ((A : ℝ) / (B : ℝ)) = A / B := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hB_pos]
    exact_mod_cast Nat.div_mul_le_self A B
  · rw [div_lt_iff₀ hB_pos]
    have hlt : A < (A / B + 1) * B := by
      have hdm := Nat.div_add_mod A B
      have hml := Nat.mod_lt A hB
      nlinarith
    exact_mod_cast hlt

private lemma floor_div_gt_div_sub_one {A B C D : ℕ} (hB : 0 < B) (hD : 0 < D)
    (hlt : C < (A / B + 1) * D) :
    (C : ℝ) / (D : ℝ) - 1 < ((Nat.floor ((A : ℝ) / (B : ℝ)) : ℕ) : ℝ) := by
  rw [nat_floor_div_nat A B hB]
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hD_pos]
  have hcast : (C : ℝ) < (((A / B + 1) * D : ℕ) : ℝ) := by exact_mod_cast hlt
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  linarith

private def allRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range (hi + 1 - lo)).all fun i ↦ p (lo + i)

private lemma allRange_spec {lo hi : ℕ} {p : ℕ → Bool} (h : allRange lo hi p = true)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) : p n = true := by
  simp only [allRange, List.all_eq_true, List.mem_range] at h
  have := h (n - lo) (by omega)
  rwa [show lo + (n - lo) = n by omega] at this

private lemma lp1_alg_id (k u v s ℓ j : ℤ)
    (hM : (k * s + 2) * ℓ + j = k * u ^ 2 - (4 * u + 2 * s)) :
    (u + ℓ + 1) * (s * (k * u - 2) * u + v * s + 2 * u * (u + s)) -
      ((k * u - 2) * u + v) * u * (u + s) =
    (k * s - j) * u ^ 2 + (2 - v) * u ^ 2 + v * s + v * s * ℓ := by
  have h1 : k * u ^ 2 = (k * s + 2) * ℓ + j + 4 * u + 2 * s := by linarith
  calc (u + ℓ + 1) * (s * (k * u - 2) * u + v * s + 2 * u * (u + s)) -
        ((k * u - 2) * u + v) * u * (u + s)
      = (u + ℓ + 1) * (u ^ 2 * (k * s + 2) + v * s) -
          u ^ 2 * (u * (k * s + 2) + (k * u ^ 2) - 4 * u - 2 * s) -
          v * u * (u + s) := by ring
    _ = (u + ℓ + 1) * (u ^ 2 * (k * s + 2) + v * s) -
          u ^ 2 * (u * (k * s + 2) + ((k * s + 2) * ℓ + j)) -
          v * u * (u + s) := by rw [h1]; ring
    _ = (k * s - j) * u ^ 2 + (2 - v) * u ^ 2 + v * s + v * s * ℓ := by ring

private lemma lp1_bounds_aux {k u s ℓ : ℕ} (hk : 3 ≤ k) (hu : 2 ≤ u) (hs1 : 1 ≤ s)
    (hsu : s ≤ u - 1)
    (hM : (k * s + 2) * ℓ + (k * s + 1) = k * u ^ 2 - (4 * u + 2 * s))
    (hle_u2 : 2 * s * (ℓ + 1) ≤ u ^ 2) :
    u ≤ 11 ∧ k ≤ 2 + 11 / u := by
  have hM_le : 4 * u + 2 * s ≤ k * u ^ 2 := by
    have h1 : 3 * u ^ 2 ≤ k * u ^ 2 := Nat.mul_le_mul_right _ hk
    have h2 : 6 * u ≤ 3 * u ^ 2 := by nlinarith
    omega
  have hM_z : ((k : ℤ) * s + 2) * ℓ + ((k : ℤ) * s + 1) =
      (k : ℤ) * (u : ℤ) ^ 2 - (4 * u + 2 * s) := by
    zify [hM_le] at hM; exact hM
  have h2sl : 2 * (s : ℤ) * ((ℓ : ℤ) + 1) ≤ (u : ℤ) ^ 2 := by exact_mod_cast hle_u2
  have hs_pos : (1 : ℤ) ≤ s := by exact_mod_cast hs1
  have hℓ_nonneg : (0 : ℤ) ≤ ℓ := Int.natCast_nonneg ℓ
  have h4l : 4 * ((ℓ : ℤ) + 1) ≤ 2 * (u : ℤ) ^ 2 := by nlinarith
  have hsu_z : (s : ℤ) ≤ (u : ℤ) - 1 := by omega
  have hk_u2_bound : ((k : ℤ) - 2) * (u : ℤ) ^ 2 ≤ 12 * (u : ℤ) - 6 := by nlinarith
  have hk3 : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hu2 : (2 : ℤ) ≤ u := by exact_mod_cast hu
  refine ⟨?_, ?_⟩
  · by_contra! hu12
    have h12 : (12 : ℤ) ≤ u := by omega
    nlinarith
  · have hku_lt : (k - 2) * u ≤ 11 := by
      have hku_z : ((k : ℤ) - 2) * u < 12 := by nlinarith
      zify [show 2 ≤ k by omega]
      linarith
    have hdiv : k - 2 ≤ 11 / u :=
      (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr hku_lt
    omega

private def lp1Check : Bool :=
  allRange 2 11 fun u ↦
    allRange 1 (u - 1) fun s ↦
      allRange 3 (2 + 11 / u) fun k ↦
        let lhs := k * u ^ 2 - (4 * u + 2 * s)
        let d := k * s + 2
        !(lhs % d == k * s + 1 && 2 * s * (lhs / d + 1) ≤ u ^ 2)

private lemma lp1Check_eq_true : lp1Check = true := by
  decide

/-- For integers `q ≥ 4`, `u ≥ 2`, `v ∈ {1, 2}`, and `1 ≤ s ≤ u - 1` such that `u ∣ q + 2` and
`3 ≤ (q + 2) / u`, the floor of `q u (u + s) / (s (q + 2) + 2 u)` strictly exceeds
`(q u + v) u (u + s) / (s q u + v s + 2 u (u + s)) - 1`. -/
theorem lp1 {q u v s : ℕ} (hq : 4 ≤ q) (hu : 2 ≤ u) (hv : v = 1 ∨ v = 2)
    (hs1 : 1 ≤ s) (hsu : s ≤ u - 1) (hdvd : u ∣ q + 2) (hk : 3 ≤ (q + 2) / u) :
    (((q * u + v) * u * (u + s) : ℕ) : ℝ) /
        ((s * q * u + v * s + 2 * u * (u + s) : ℕ) : ℝ) - 1 <
      ((Nat.floor (((q * u * (u + s) : ℕ) : ℝ) / ((s * (q + 2) + 2 * u : ℕ) : ℝ)) : ℕ) : ℝ) := by
  obtain ⟨k, hk_def⟩ : ∃ k, (q + 2) / u = k := ⟨(q + 2) / u, rfl⟩
  rw [hk_def] at hk
  have hku : k * u = q + 2 := by rw [← hk_def]; exact Nat.div_mul_cancel hdvd
  have hku_ge : 6 ≤ k * u := by rw [hku]; exact Nat.add_le_add_right hq 2
  have hq_pos : 0 < q := lt_of_lt_of_le (by decide : 0 < 4) hq
  have hq_eq : q = k * u - 2 := by omega
  have hu_pos : 0 < u := by omega
  have hB_pos : 0 < s * (q + 2) + 2 * u := by positivity
  have hD_pos : 0 < s * q * u + v * s + 2 * u * (u + s) :=
    Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos hs1 hq_pos) hu_pos) _) _
  refine floor_div_gt_div_sub_one hB_pos hD_pos ?_
  have hA_eq : q * u * (u + s) = u * ((k * u - 2) * (u + s)) := by rw [hq_eq]; ring
  have hB_eq : s * (q + 2) + 2 * u = u * (k * s + 2) := by rw [← hku]; ring
  have hdiv1 : (q * u * (u + s)) / (s * (q + 2) + 2 * u) =
      ((k * u - 2) * (u + s)) / (k * s + 2) := by
    rw [hA_eq, hB_eq, Nat.mul_div_mul_left _ _ hu_pos]
  have hM_le : 4 * u + 2 * s ≤ k * u ^ 2 := by
    have h1 : 3 * u ^ 2 ≤ k * u ^ 2 := Nat.mul_le_mul_right (u ^ 2) hk
    have h2 : 6 * u ≤ 3 * u ^ 2 := by nlinarith
    omega
  let M := k * u ^ 2 - (4 * u + 2 * s)
  let d₀ := k * s + 2
  have hd₀_pos : 0 < d₀ := by positivity
  have hnum_split : (k * u - 2) * (u + s) = d₀ * u + M := by
    dsimp [d₀, M]
    zify [show 2 ≤ k * u by omega, hM_le]
    ring
  obtain ⟨ℓ, j, hM_div, hj_lt, hdiv_M, hmod_M⟩ :
      ∃ ℓ j, d₀ * ℓ + j = M ∧ j < d₀ ∧ M / d₀ = ℓ ∧ M % d₀ = j :=
    ⟨M / d₀, M % d₀, Nat.div_add_mod M d₀, Nat.mod_lt M hd₀_pos, rfl, rfl⟩
  have hdiv2 : ((k * u - 2) * (u + s)) / d₀ = u + ℓ := by
    rw [hnum_split, Nat.mul_add_div hd₀_pos, hdiv_M]
  rw [hdiv1, hdiv2]
  suffices hdiff : (0 : ℤ) <
      (((u + ℓ + 1) * (s * q * u + v * s + 2 * u * (u + s)) : ℕ) : ℤ) -
        (((q * u + v) * u * (u + s) : ℕ) : ℤ) by
    omega
  have hq_z : (q : ℤ) = (k : ℤ) * u - 2 := by
    zify [show 2 ≤ k * u by omega] at hq_eq; exact hq_eq
  have hM_z : ((k : ℤ) * s + 2) * ℓ + j = (k : ℤ) * (u : ℤ) ^ 2 - (4 * u + 2 * s) := by
    dsimp [d₀, M] at hM_div; zify [hM_le] at hM_div; exact hM_div
  have hid : (((u + ℓ + 1) * (s * q * u + v * s + 2 * u * (u + s)) : ℕ) : ℤ) -
      (((q * u + v) * u * (u + s) : ℕ) : ℤ) =
      ((k : ℤ) * s - j) * (u : ℤ) ^ 2 + (2 - (v : ℤ)) * (u : ℤ) ^ 2 +
        (v : ℤ) * s + (v : ℤ) * s * ℓ := by
    push_cast
    rw [hq_z]
    exact lp1_alg_id k u v s ℓ j hM_z
  rw [hid]
  have hv_le : (v : ℤ) ≤ 2 := by rcases hv with rfl | rfl <;> norm_num
  have hv_pos : (1 : ℤ) ≤ v := by rcases hv with rfl | rfl <;> norm_num
  have hs_pos : (1 : ℤ) ≤ s := by exact_mod_cast hs1
  have hℓ_nonneg : (0 : ℤ) ≤ ℓ := Int.natCast_nonneg ℓ
  by_cases hj_le : j ≤ k * s
  · have hks_j : (0 : ℤ) ≤ (k : ℤ) * s - j := by
      have : (j : ℤ) ≤ (k : ℤ) * s := by exact_mod_cast hj_le
      linarith
    have h1 : (0 : ℤ) ≤ ((k : ℤ) * s - j) * (u : ℤ) ^ 2 := by positivity
    have h2 : (0 : ℤ) ≤ (2 - (v : ℤ)) * (u : ℤ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : (1 : ℤ) ≤ (v : ℤ) * s := by nlinarith
    have h4 : (0 : ℤ) ≤ (v : ℤ) * s * ℓ := by positivity
    linarith
  · have hj_eq : j = k * s + 1 := by dsimp [d₀] at hj_lt; omega
    have hj_z : (j : ℤ) = (k : ℤ) * s + 1 := by exact_mod_cast hj_eq
    rw [hj_z]
    rcases hv with rfl | rfl
    · have hring : ((k : ℤ) * s - ((k : ℤ) * s + 1)) * (u : ℤ) ^ 2 +
          (2 - ((1 : ℕ) : ℤ)) * (u : ℤ) ^ 2 + ((1 : ℕ) : ℤ) * s + ((1 : ℕ) : ℤ) * s * ℓ =
          (s : ℤ) + (s : ℤ) * ℓ := by
        push_cast; ring
      rw [hring]
      have hsℓ_nonneg : (0 : ℤ) ≤ (s : ℤ) * ℓ := by positivity
      linarith
    · have hring : ((k : ℤ) * s - ((k : ℤ) * s + 1)) * (u : ℤ) ^ 2 +
          (2 - ((2 : ℕ) : ℤ)) * (u : ℤ) ^ 2 + ((2 : ℕ) : ℤ) * s + ((2 : ℕ) : ℤ) * s * ℓ =
          2 * (s : ℤ) * ((ℓ : ℤ) + 1) - (u : ℤ) ^ 2 := by
        push_cast; ring
      rw [hring]
      suffices hsu2 : u ^ 2 < 2 * s * (ℓ + 1) by
        have hsu2_z : ((u : ℤ) ^ 2) < 2 * (s : ℤ) * ((ℓ : ℤ) + 1) := by exact_mod_cast hsu2
        linarith
      by_contra! hle_u2
      have hM_eq : (k * s + 2) * ℓ + (k * s + 1) = k * u ^ 2 - (4 * u + 2 * s) := by
        dsimp [d₀, M] at hM_div; rw [hj_eq] at hM_div; exact hM_div
      obtain ⟨hu_le_11, hk_le⟩ := lp1_bounds_aux hk hu hs1 hsu hM_eq hle_u2
      have hstep := allRange_spec (allRange_spec (allRange_spec lp1Check_eq_true hu hu_le_11)
        hs1 hsu) hk hk_le
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        decide_eq_false_iff_not] at hstep
      rcases hstep with h1 | h2
      · exact h1 (hmod_M.trans hj_eq)
      · exact h2 (hdiv_M.symm ▸ hle_u2)

/-- For positive integers `p < q` satisfying `upsilon p q = 2`, the greedy algorithm produces
the unique best two-term Egyptian underapproximation of `p / q`. -/
theorem mk01 {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hu : upsilon p q = 2) :
    Real.IsUniqueBestEgyptianUnderapprox ((p : ℝ) / q) 2 := by
  have hp_ge2 : 2 ≤ p := by have := upsilon_le p q; omega
  by_cases hp2 : p = 2
  · subst hp2
    have hq_even : 2 ∣ q := by
      have hd := dvd_add_upsilon (by omega : 0 < 2) q; rw [hu] at hd; omega
    obtain ⟨n, hq_eq⟩ := hq_even
    have hn1 : 1 < n := by omega
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((2 : ℕ) : ℝ) / (q : ℝ) = ((1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [hq_eq]; push_cast; field_simp
    rw [hcast]
    exact Real.isUniqueBestEgyptianUnderapprox_of_dvd_add_one Nat.one_pos hn1 (one_dvd _) 2
  have hp_ge3 : 3 ≤ p := by omega
  have hq_ge4 : 4 ≤ q := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h0 : 0 < (p : ℝ) / q := div_pos hp_pos hq_pos
  have h1 : (p : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hpq.le)
  have hdvd_p : p ∣ q + 2 := by have := dvd_add_upsilon hp q; rwa [hu] at this
  have ha₀ : Real.egyptianGreedy ((p : ℝ) / q) 0 = (q + 2) / p := by
    rw [egyptianGreedy_zero_of_upsilon hp hpq.le, hu]
  set u := Real.egyptianGreedy ((p : ℝ) / q) 0
  have hpu : p * u = q + 2 := by rw [ha₀]; exact Nat.mul_div_cancel' hdvd_p
  have hu_ge2 : 2 ≤ u := Real.two_le_egyptianGreedy h0 h1 0
  have hrem1 : Real.egyptianGreedyRem ((p : ℝ) / q) 1 = (2 : ℝ) / ((q : ℝ) * (u : ℝ)) := by
    rw [Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero]
    have hpu_r : (p : ℝ) * (u : ℝ) = (q : ℝ) + 2 := by exact_mod_cast hpu
    have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    calc (p : ℝ) / q - 1 / (u : ℝ) = ((p : ℝ) * u - q) / ((q : ℝ) * u) := by field_simp
      _ = 2 / ((q : ℝ) * u) := by rw [hpu_r]; ring
  set v := 2 - q * u % 2
  have hv_cases : v = 1 ∨ v = 2 := by
    have : q * u % 2 < 2 := Nat.mod_lt _ (by omega); dsimp [v]; omega
  have ha₁_eq : 2 * Real.egyptianGreedy ((p : ℝ) / q) 1 = q * u + v := by
    rw [Real.egyptianGreedy_def, hrem1, Real.egyptianGreedyStep_def]
    have hinv : 1 / ((2 : ℝ) / ((q : ℝ) * (u : ℝ))) = ((q * u : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
      push_cast; rw [one_div_div]
    rw [hinv, nat_floor_div_nat (q * u) 2 (by omega)]
    have hdiv2 : 2 * (q * u / 2) + q * u % 2 = q * u := Nat.div_add_mod (q * u) 2
    have hmod2 : q * u % 2 < 2 := Nat.mod_lt _ (by omega)
    change 2 * (q * u / 2 + 1) = q * u + (2 - q * u % 2)
    omega
  have hdvd_u : u ∣ q + 2 := ⟨p, by linarith⟩
  have hk_ge3 : 3 ≤ (q + 2) / u := by
    have hdiv : (q + 2) / u = p := by rw [← hpu, Nat.mul_div_cancel p (by omega : 0 < u)]
    omega
  exact two_term_contradiction_of_floor_bound hp hpq (by omega) hpu ha₁_eq
    fun s hs1 hsu ↦ lp1 hq_ge4 hu_ge2 hv_cases hs1 hsu hdvd_u hk_ge3

/-- For `(p, q) = (3, 10)`, one has `upsilon 3 10 = 2` and the greedy algorithm gives the unique
best two-term Egyptian underapproximation of `3 / 10`. -/
theorem example_three_tenths_unique_best_two :
    upsilon 3 10 = 2 ∧ Real.IsUniqueBestEgyptianUnderapprox (3 / 10) 2 := by
  have hu : upsilon 3 10 = 2 := by rw [upsilon_def]
  refine ⟨hu, ?_⟩
  have hcast : (3 : ℝ) / 10 = ((3 : ℕ) : ℝ) / (10 : ℕ) := by norm_num
  rw [hcast]
  exact mk01 (p := 3) (q := 10) (by decide) (by decide) hu

end Papers.arxiv_2306_12564
