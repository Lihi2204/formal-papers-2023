module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hùng Việt Chu, "A Threshold for the Best Two-term Underapproximation by Egyptian Fractions",
arXiv:2306.12564 (v2), https://arxiv.org/abs/2306.12564v2. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumberTheory.DiophantineApproximation.EgyptianGreedy.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.EgyptianGreedy.Underapprox
public import PaperLib.NumberTheory.DiophantineApproximation.EgyptianGreedy.RationalOptimality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.Real

/-!
# Core Definitions, Stepwise Operators, and Introductory Examples (`arXiv:2306.12564v2`)

This module introduces the paper-specific definitions from Hùng Việt Chu,
*"A Threshold for the Best Two-term Underapproximation by Egyptian Fractions"*
(`arXiv:2306.12564v2`), along with their foundational APIs and introductory examples from Section 1.
Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- Modular divisibility shift $\Upsilon(p, q)$ and nonnegative companion $\Upsilon_0(p, q)$:
  `Papers.arxiv_2306_12564.upsilon`, `Papers.arxiv_2306_12564.upsilon_def`,
  `Papers.arxiv_2306_12564.upsilon_pos`, `Papers.arxiv_2306_12564.upsilon_le`,
  `Papers.arxiv_2306_12564.dvd_add_upsilon`, `Papers.arxiv_2306_12564.upsilon_le_of_dvd`,
  `Papers.arxiv_2306_12564.upsilon_eq_iff`, `Papers.arxiv_2306_12564.upsilon_eq_of_dvd`,
  `Papers.arxiv_2306_12564.upsilon_eq_one_iff`, `Papers.arxiv_2306_12564.upsilon_eq_self_iff`,
  `Papers.arxiv_2306_12564.dvd_upsilon_of_dvd`,
  `Papers.arxiv_2306_12564.egyptianGreedy_zero_of_upsilon`,
  `Papers.arxiv_2306_12564.upsilonNonneg`, `Papers.arxiv_2306_12564.upsilonNonneg_eq_iff`.
- Superior numerator-$N$ underapproximation denominator $b_m = \lfloor N / x \rfloor + 1$:
  `Papers.arxiv_2306_12564.bestNumDenom`, `Papers.arxiv_2306_12564.bestNumDenom_def`,
  `Papers.arxiv_2306_12564.bestNumDenom_pos`, `Papers.arxiv_2306_12564.two_le_bestNumDenom`,
  `Papers.arxiv_2306_12564.bestNumDenom_one`, `Papers.arxiv_2306_12564.div_bestNumDenom_lt`,
  `Papers.arxiv_2306_12564.le_div_bestNumDenom_sub_one`,
  `Papers.arxiv_2306_12564.div_lt_iff_bestNumDenom_le`,
  `Papers.arxiv_2306_12564.le_div_bestNumDenom`, `Papers.arxiv_2306_12564.bestNumDenom_eq_iff`.
- Stepwise excess reciprocal $\Phi(\theta) = 1 / (G(\theta) - 1 / \theta)$, continuity on $(0, 1]$,
  and one-sided boundary limits:
  `Papers.arxiv_2306_12564.phi`, `Papers.arxiv_2306_12564.phi_def`,
  `Papers.arxiv_2306_12564.phi_eq_one_div_one_sub_fract`, `Papers.arxiv_2306_12564.one_le_phi`,
  `Papers.arxiv_2306_12564.phi_pos`, `Papers.arxiv_2306_12564.phi_inv_nat`,
  `Papers.arxiv_2306_12564.tendsto_phi_nhdsGT_inv_nat`,
  `Papers.arxiv_2306_12564.tendsto_phi_nhdsLT_inv_nat`,
  `Papers.arxiv_2306_12564.continuousWithinAt_phi_Ioc_iff`.
- First unit-fraction remainder index $\Delta(\theta)$ and full-agreement set $\Gamma_N$:
  `Papers.arxiv_2306_12564.minIntInvStep`, `Papers.arxiv_2306_12564.minIntInvStep_spec`,
  `Papers.arxiv_2306_12564.minIntInvStep_le`, `Papers.arxiv_2306_12564.minIntInvStep_eq_iff`,
  `Papers.arxiv_2306_12564.minIntInvStep_succ_of_not`, `Papers.arxiv_2306_12564.gammaSet`,
  `Papers.arxiv_2306_12564.mem_gammaSet_iff`.
- Introductory examples from Section 1:
  `Papers.arxiv_2306_12564.example_one_seventh`,
  `Papers.arxiv_2306_12564.example_five_sixteenths`,
  `Papers.arxiv_2306_12564.example_one_step_two`.

## Source correspondence

- `Egyptian_v3.tex` (`arXiv:2306.12564v2`):
  - Section 1, Prose example at `1/7`: `Papers.arxiv_2306_12564.example_one_seventh`.
  - Section 1, Example at `5/16`: `Papers.arxiv_2306_12564.example_five_sixteenths`.
  - Section 1, Definition of $\Upsilon(p, q)$: `Papers.arxiv_2306_12564.upsilon`.
  - Section 1, Definition of $b_m$ and Example at $\theta = 1, N = 2$:
    `Papers.arxiv_2306_12564.bestNumDenom`, `Papers.arxiv_2306_12564.example_one_step_two`.
  - Section 1, Definition and Figure 1 caption for $\Phi(\theta)$:
    `Papers.arxiv_2306_12564.phi`, `Papers.arxiv_2306_12564.tendsto_phi_nhdsGT_inv_nat`,
    `Papers.arxiv_2306_12564.tendsto_phi_nhdsLT_inv_nat`,
    `Papers.arxiv_2306_12564.continuousWithinAt_phi_Ioc_iff`.
  - Section 1, Definition of $\Gamma$: `Papers.arxiv_2306_12564.gammaSet`.
  - Section 4, Definition of $\Delta(\theta)$: `Papers.arxiv_2306_12564.minIntInvStep`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2306_12564

/-! ### 1. The Divisibility Shift $\Upsilon(p, q)$ and Nonnegative Companion -/

/-- For positive integers `p, q`, `upsilon p q = p - q % p` is the smallest positive integer `m`
such that `p ∣ q + m`. -/
def upsilon (p q : ℕ) : ℕ :=
  p - q % p

/-- Definitional equality for `Papers.arxiv_2306_12564.upsilon`. -/
theorem upsilon_def (p q : ℕ) : upsilon p q = p - q % p := by
  rfl

/-- Positivity of `upsilon p q` whenever `0 < p`. -/
@[simp, grind .]
theorem upsilon_pos {p : ℕ} (hp : 0 < p) (q : ℕ) : 0 < upsilon p q := by
  rw [upsilon_def]
  have hmod : q % p < p := Nat.mod_lt q hp
  omega

/-- Upper bound `upsilon p q ≤ p`. -/
theorem upsilon_le (p q : ℕ) : upsilon p q ≤ p :=
  Nat.sub_le p (q % p)

/-- Divisibility property `p ∣ q + upsilon p q` whenever `0 < p`. -/
theorem dvd_add_upsilon {p : ℕ} (hp : 0 < p) (q : ℕ) : p ∣ q + upsilon p q := by
  refine ⟨q / p + 1, ?_⟩
  rw [upsilon_def]
  have hdiv := Nat.div_add_mod q p
  have hmod : q % p < p := Nat.mod_lt q hp
  rw [Nat.mul_add_one]
  omega

/-- Minimality of `upsilon p q`: any positive `m` satisfying `p ∣ q + m` satisfies
`upsilon p q ≤ m`. -/
theorem upsilon_le_of_dvd {p q m : ℕ} (hm : 0 < m) (hdvd : p ∣ q + m) : upsilon p q ≤ m := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [upsilon_def]
  · obtain ⟨k, hk⟩ := hdvd
    have hdiv := Nat.div_add_mod q p
    have hmod : q % p < p := Nat.mod_lt q hp
    have hk_ge : q / p + 1 ≤ k := by
      by_contra! hk_lt
      have hk_le : k ≤ q / p := by omega
      have hmul : p * k ≤ p * (q / p) := Nat.mul_le_mul_left p hk_le
      omega
    have hmul : p * (q / p + 1) ≤ p * k := Nat.mul_le_mul_left p hk_ge
    rw [Nat.mul_add_one] at hmul
    rw [upsilon_def]
    omega

/-- Exact specification of `upsilon p q` for `0 < p` as the least positive `m` with `p ∣ q + m`. -/
theorem upsilon_eq_iff {p q m : ℕ} (hp : 0 < p) :
    upsilon p q = m ↔ 0 < m ∧ p ∣ q + m ∧ ∀ k, 0 < k → p ∣ q + k → m ≤ k := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨upsilon_pos hp q, dvd_add_upsilon hp q, fun _ hk hdvd ↦ upsilon_le_of_dvd hk hdvd⟩
  · rintro ⟨hm, hdvd, hmin⟩
    exact le_antisymm (upsilon_le_of_dvd hm hdvd) (hmin _ (upsilon_pos hp q) (dvd_add_upsilon hp q))

/-- Uniqueness criterion: if `0 < m ≤ p` and `p ∣ q + m`, then `upsilon p q = m`. -/
theorem upsilon_eq_of_dvd {p q m : ℕ} (hm : 0 < m) (hmp : m ≤ p) (hdvd : p ∣ q + m) :
    upsilon p q = m := by
  have hp : 0 < p := lt_of_lt_of_le hm hmp
  have hle : upsilon p q ≤ m := upsilon_le_of_dvd hm hdvd
  have hu_pos : 0 < upsilon p q := upsilon_pos hp q
  have hdvd_diff : p ∣ m - upsilon p q := by
    have hadd : q + upsilon p q + (m - upsilon p q) = q + m := by omega
    rw [← hadd] at hdvd
    exact (Nat.dvd_add_right (dvd_add_upsilon hp q)).mp hdvd
  have hlt : m - upsilon p q < p := by omega
  have hzero : m - upsilon p q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt
  omega

/-- Equivalence `upsilon p q = 1 ↔ p ∣ q + 1` for `0 < p`. -/
theorem upsilon_eq_one_iff {p q : ℕ} (hp : 0 < p) : upsilon p q = 1 ↔ p ∣ q + 1 :=
  ⟨fun h ↦ h ▸ dvd_add_upsilon hp q, fun h ↦ upsilon_eq_of_dvd Nat.one_pos hp h⟩

/-- Equivalence `upsilon p q = p ↔ p ∣ q` for `0 < p`. -/
theorem upsilon_eq_self_iff {p q : ℕ} (hp : 0 < p) : upsilon p q = p ↔ p ∣ q := by
  rw [upsilon_def, Nat.dvd_iff_mod_eq_zero]
  have hmod : q % p < p := Nat.mod_lt q hp
  omega

/-- Any common divisor of `p` and `q` divides `upsilon p q`. -/
theorem dvd_upsilon_of_dvd {p q d : ℕ} (hdp : d ∣ p) (hdq : d ∣ q) : d ∣ upsilon p q := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [upsilon_def]
  · exact (Nat.dvd_add_right hdq).mp (hdp.trans (dvd_add_upsilon hp q))

/-- Explicit formula for the initial greedy denominator of `p / q` (`0 < p ≤ q`):
`Real.egyptianGreedy ((p : ℝ) / q) 0 = (q + upsilon p q) / p`. -/
theorem egyptianGreedy_zero_of_upsilon {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    Real.egyptianGreedy ((p : ℝ) / q) 0 = (q + upsilon p q) / p := by
  set u : ℕ := (q + upsilon p q) / p
  have hpu : p * u = q + upsilon p q := Nat.mul_div_cancel' (dvd_add_upsilon hp q)
  have hu_pos : upsilon p q > 0 := upsilon_pos hp q
  have hu_le : upsilon p q ≤ p := upsilon_le p q
  have hu2 : 2 ≤ u := by
    have : p < p * u := by omega
    nlinarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hu_real_pos : (0 : ℝ) < u := by positivity
  have hu_sub_pos : (0 : ℝ) < (u : ℝ) - 1 := by
    have : (2 : ℝ) ≤ u := by exact_mod_cast hu2
    linarith
  have hpu_real : (p : ℝ) * u = (q : ℝ) + upsilon p q := by exact_mod_cast hpu
  have hlow : 1 / (u : ℝ) < (p : ℝ) / q := by
    rw [div_lt_div_iff₀ hu_real_pos hq_pos]
    have hu_pos_r : (0 : ℝ) < upsilon p q := Nat.cast_pos.mpr hu_pos
    linarith
  have hhigh : (p : ℝ) / q ≤ 1 / ((u : ℝ) - 1) := by
    rw [div_le_div_iff₀ hq_pos hu_sub_pos]
    have hu_le_r : (upsilon p q : ℝ) ≤ p := by exact_mod_cast hu_le
    linarith
  rw [Real.egyptianGreedy_zero]
  exact (Real.egyptianGreedyStep_eq_iff (div_pos hp_pos hq_pos) hu2).mpr ⟨hlow, hhigh⟩

/-- The smallest nonnegative integer `ℓ` such that `p ∣ q + ℓ`, equal to `upsilon p q % p`
(`0` when `p ∣ q`, and `upsilon p q` otherwise). -/
def upsilonNonneg (p q : ℕ) : ℕ :=
  upsilon p q % p

/-- Definitional equality for `Papers.arxiv_2306_12564.upsilonNonneg`. -/
theorem upsilonNonneg_def (p q : ℕ) : upsilonNonneg p q = upsilon p q % p := by
  rfl

/-- Upper bound `upsilonNonneg p q < p` whenever `0 < p`. -/
theorem upsilonNonneg_lt {p : ℕ} (hp : 0 < p) (q : ℕ) : upsilonNonneg p q < p :=
  Nat.mod_lt _ hp

/-- Divisibility property `p ∣ q + upsilonNonneg p q` whenever `0 < p`. -/
theorem dvd_add_upsilonNonneg {p : ℕ} (hp : 0 < p) (q : ℕ) : p ∣ q + upsilonNonneg p q := by
  by_cases hd : p ∣ q
  · have hu : upsilon p q = p := (upsilon_eq_self_iff hp).mpr hd
    rw [upsilonNonneg_def, hu, Nat.mod_self, Nat.add_zero]
    exact hd
  · have hlt : upsilon p q < p :=
      lt_of_le_of_ne (upsilon_le p q) fun h ↦ hd ((upsilon_eq_self_iff hp).mp h)
    rw [upsilonNonneg_def, Nat.mod_eq_of_lt hlt]
    exact dvd_add_upsilon hp q

/-- Exact specification of `upsilonNonneg p q` as the smallest nonnegative `ℓ` with `p ∣ q + ℓ`. -/
theorem upsilonNonneg_eq_iff {p q ℓ : ℕ} (hp : 0 < p) :
    upsilonNonneg p q = ℓ ↔ p ∣ q + ℓ ∧ ∀ k, p ∣ q + k → ℓ ≤ k := by
  by_cases hd : p ∣ q
  · have hu : upsilon p q = p := (upsilon_eq_self_iff hp).mpr hd
    rw [upsilonNonneg_def, hu, Nat.mod_self]
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨hd, fun k _ ↦ Nat.zero_le k⟩
    · rintro ⟨_, hmin⟩
      exact (Nat.le_zero.mp (hmin 0 (by simpa using hd))).symm
  · have hlt : upsilon p q < p :=
      lt_of_le_of_ne (upsilon_le p q) fun h ↦ hd ((upsilon_eq_self_iff hp).mp h)
    rw [upsilonNonneg_def, Nat.mod_eq_of_lt hlt]
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine ⟨dvd_add_upsilon hp q, fun k hk ↦ ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact False.elim (hd (by simpa using hk))
      · exact upsilon_le_of_dvd hk_pos hk
    · rintro ⟨hℓ, hmin⟩
      have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun hz ↦ hd (by simpa [hz] using hℓ)
      exact le_antisymm (upsilon_le_of_dvd hℓ_pos hℓ) (hmin _ (dvd_add_upsilon hp q))

/-! ### 2. Superior Numerator-$N$ Underapproximation Denominator $b_m$ -/

/-- For a positive integer numerator `N` and real remainder `x`, `bestNumDenom N x = ⌊N / x⌋₊ + 1`
is the smallest positive integer denominator `b` such that `N / b < x`. -/
noncomputable def bestNumDenom (N : ℕ) (x : ℝ) : ℕ :=
  ⌊(N : ℝ) / x⌋₊ + 1

/-- Definitional equality for `Papers.arxiv_2306_12564.bestNumDenom`. -/
theorem bestNumDenom_def (N : ℕ) (x : ℝ) : bestNumDenom N x = ⌊(N : ℝ) / x⌋₊ + 1 := by
  rfl

/-- Positivity of `bestNumDenom N x` for all `N` and `x`. -/
@[simp, grind .]
theorem bestNumDenom_pos (N : ℕ) (x : ℝ) : 0 < bestNumDenom N x :=
  Nat.succ_pos _

/-- When `N = 1`, `bestNumDenom 1 x` coincides with `Real.egyptianGreedyStep x`. -/
theorem bestNumDenom_one (x : ℝ) : bestNumDenom 1 x = Real.egyptianGreedyStep x := by
  rw [bestNumDenom_def, Real.egyptianGreedyStep_def, Nat.cast_one]

/-- When `0 < N` and `0 < x ≤ 1`, one has `2 ≤ bestNumDenom N x`. -/
theorem two_le_bestNumDenom {N : ℕ} (hN : 0 < N) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    2 ≤ bestNumDenom N x := by
  rw [bestNumDenom_def]
  have hx_le_N : x ≤ N := hx1.trans (by exact_mod_cast hN)
  have h1 : (1 : ℝ) ≤ (N : ℝ) / x := (one_le_div hx0).mpr hx_le_N
  have hfl : 1 ≤ ⌊(N : ℝ) / x⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using h1)
  omega

/-- Strict underapproximation `(N : ℝ) / bestNumDenom N x < x` whenever `0 < x`. -/
theorem div_bestNumDenom_lt (N : ℕ) {x : ℝ} (hx : 0 < x) :
    (N : ℝ) / (bestNumDenom N x : ℝ) < x := by
  have hb_pos : (0 : ℝ) < bestNumDenom N x := Nat.cast_pos.mpr (bestNumDenom_pos N x)
  rw [div_lt_iff₀ hb_pos, bestNumDenom_def, Nat.cast_add, Nat.cast_one, mul_comm x,
    ← div_lt_iff₀ hx]
  exact Nat.lt_floor_add_one ((N : ℝ) / x)

/-- Upper sandwich bound `x ≤ N / (bestNumDenom N x - 1)` when `0 < N` and `0 < x ≤ N`. -/
theorem le_div_bestNumDenom_sub_one {N : ℕ} (hN : 0 < N) {x : ℝ} (hx0 : 0 < x) (hxN : x ≤ N) :
    x ≤ (N : ℝ) / ((bestNumDenom N x : ℝ) - 1) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) / x := (one_le_div hx0).mpr hxN
  have hsub : (bestNumDenom N x : ℝ) - 1 = (⌊(N : ℝ) / x⌋₊ : ℝ) := by
    rw [bestNumDenom_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hfl_pos : (0 : ℝ) < ⌊(N : ℝ) / x⌋₊ := by
    exact_mod_cast (show 1 ≤ ⌊(N : ℝ) / x⌋₊ by exact Nat.le_floor (by simpa using h1))
  rw [hsub, le_div_iff₀ hfl_pos, mul_comm x, ← le_div_iff₀ hx0]
  exact Nat.floor_le (by positivity)

/-- Minimality characterization: for `0 < N`, `0 < x`, and `0 < b`,
`(N : ℝ) / b < x ↔ bestNumDenom N x ≤ b`. -/
theorem div_lt_iff_bestNumDenom_le {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 < x) {b : ℕ}
    (hb : 0 < b) : (N : ℝ) / (b : ℝ) < x ↔ bestNumDenom N x ≤ b := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) / x := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  rw [div_lt_iff₀ hb_pos, mul_comm x, ← div_lt_iff₀ hx, ← Nat.floor_lt hN_nonneg, bestNumDenom_def]
  omega

/-- Superiority inequality `1 / G(x) ≤ N / bestNumDenom N x` for all `0 < N` and `0 < x`. -/
theorem le_div_bestNumDenom {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    1 / (Real.egyptianGreedyStep x : ℝ) ≤ (N : ℝ) / (bestNumDenom N x : ℝ) := by
  have hlt : (N : ℝ) / ((N * Real.egyptianGreedyStep x : ℕ) : ℝ) < x := by
    rw [Nat.cast_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc (N : ℝ) / ((N : ℝ) * (Real.egyptianGreedyStep x : ℝ))
        = 1 / (Real.egyptianGreedyStep x : ℝ) := by field_simp
      _ < x := Real.one_div_egyptianGreedyStep_lt hx
  have hmul_pos : 0 < N * Real.egyptianGreedyStep x :=
    Nat.mul_pos hN (Real.egyptianGreedyStep_pos x)
  have hle : bestNumDenom N x ≤ N * Real.egyptianGreedyStep x :=
    (div_lt_iff_bestNumDenom_le hN hx hmul_pos).mp hlt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hb_pos : (0 : ℝ) < bestNumDenom N x := Nat.cast_pos.mpr (bestNumDenom_pos N x)
  have hmul_real_pos : (0 : ℝ) < (N : ℝ) * (Real.egyptianGreedyStep x : ℝ) :=
    mul_pos hN_pos (Nat.cast_pos.mpr (Real.egyptianGreedyStep_pos x))
  have hstep1 : 1 / (Real.egyptianGreedyStep x : ℝ) =
      (N : ℝ) / ((N : ℝ) * (Real.egyptianGreedyStep x : ℝ)) := by
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp
  have hle_real : (bestNumDenom N x : ℝ) ≤ (N : ℝ) * (Real.egyptianGreedyStep x : ℝ) := by
    exact_mod_cast hle
  rw [hstep1]
  exact div_le_div_of_nonneg_left hN_pos.le hb_pos hle_real

/-- Sandwich characterization of `bestNumDenom N x`: for `0 < N`, `0 < x`, and `2 ≤ b`,
`bestNumDenom N x = b ↔ (N : ℝ) / b < x ∧ x ≤ (N : ℝ) / (b - 1)`. -/
theorem bestNumDenom_eq_iff {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 < x) {b : ℕ} (hb : 2 ≤ b) :
    bestNumDenom N x = b ↔ (N : ℝ) / (b : ℝ) < x ∧ x ≤ (N : ℝ) / ((b : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = m + 1 := ⟨b - 1, by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hcast1 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) / x := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  rw [bestNumDenom_def, Nat.add_right_cancel_iff, Nat.floor_eq_iff hN_nonneg, hsub,
    div_lt_iff₀ hm1_pos, mul_comm x, ← div_lt_iff₀ hx, hcast1, le_div_iff₀ hm_pos, mul_comm x,
    ← le_div_iff₀ hx, and_comm]

/-! ### 3. The Function $\Phi(\theta) = 1 / (G(\theta) - 1 / \theta)$ and Figure 1 Properties -/

/-- The function `phi θ = 1 / (G(θ) - 1 / θ)` defined on `(0, 1]`, measuring how close `1 / θ`
lies to the next integer above it (`1 - {1 / θ} = G(θ) - 1 / θ`). -/
noncomputable def phi (θ : ℝ) : ℝ :=
  1 / ((Real.egyptianGreedyStep θ : ℝ) - 1 / θ)

/-- Definitional equality for `Papers.arxiv_2306_12564.phi`. -/
theorem phi_def (θ : ℝ) : phi θ = 1 / ((Real.egyptianGreedyStep θ : ℝ) - 1 / θ) := by
  rfl

/-- Agreement with the fractional-part formula `1 / (1 - {θ⁻¹})` for every `θ > 0`. -/
theorem phi_eq_one_div_one_sub_fract {θ : ℝ} (h0 : 0 < θ) :
    phi θ = 1 / (1 - Int.fract θ⁻¹) := by
  rw [phi_def, Real.egyptianGreedyStep_def, Nat.cast_add, Nat.cast_one,
    show 1 / θ = θ⁻¹ from one_div θ]
  have hnonneg : 0 ≤ θ⁻¹ := (inv_pos.mpr h0).le
  have hfl : (⌊θ⁻¹⌋₊ : ℝ) = (⌊θ⁻¹⌋ : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hnonneg]
    rfl
  rw [hfl, show (⌊θ⁻¹⌋ : ℝ) + 1 - θ⁻¹ = 1 - Int.fract θ⁻¹ by rw [Int.fract]; ring]

/-- Lower bound `1 ≤ phi θ` for every `θ > 0`. -/
theorem one_le_phi {θ : ℝ} (h0 : 0 < θ) : 1 ≤ phi θ := by
  have hinv_nonneg : 0 ≤ 1 / θ := (one_div_pos.mpr h0).le
  have hfl_le : (⌊1 / θ⌋₊ : ℝ) ≤ 1 / θ := Nat.floor_le hinv_nonneg
  have hlt_fl : 1 / θ < (⌊1 / θ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / θ)
  have hdenom_pos : 0 < (Real.egyptianGreedyStep θ : ℝ) - 1 / θ := by
    rw [Real.egyptianGreedyStep_def, Nat.cast_add, Nat.cast_one]
    linarith
  have hdenom_le : (Real.egyptianGreedyStep θ : ℝ) - 1 / θ ≤ 1 := by
    rw [Real.egyptianGreedyStep_def, Nat.cast_add, Nat.cast_one]
    linarith
  rw [phi_def, one_le_div hdenom_pos]
  exact hdenom_le

/-- Positivity `0 < phi θ` for every `θ > 0`. -/
theorem phi_pos {θ : ℝ} (h0 : 0 < θ) : 0 < phi θ :=
  lt_of_lt_of_le zero_lt_one (one_le_phi h0)

/-- Evaluation `phi (n : ℝ)⁻¹ = 1` for every positive natural number `n`. -/
@[simp, grind =]
theorem phi_inv_nat {n : ℕ} (hn : 0 < n) : phi (n : ℝ)⁻¹ = 1 := by
  rw [phi_def, Real.egyptianGreedyStep_inv_nat hn, Nat.cast_add, Nat.cast_one]
  simp only [one_div, inv_inv, add_sub_cancel_left, inv_one]

/-- Evaluation `phi (1 / n) = 1` for every positive natural number `n`. -/
@[grind =]
theorem phi_one_div_nat {n : ℕ} (hn : 0 < n) : phi (1 / (n : ℝ)) = 1 := by
  rw [one_div, phi_inv_nat hn]

private lemma phi_eq_on_Ioc {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht1 : 1 / ((n : ℝ) + 1) < t) (ht2 : t ≤ 1 / (n : ℝ)) :
    phi t = 1 / (((n + 1 : ℕ) : ℝ) - 1 / t) := by
  have ht_pos : 0 < t := lt_trans (one_div_pos.mpr (by positivity)) ht1
  have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  have hsub : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by rw [hcast1]; ring
  have hg : Real.egyptianGreedyStep t = n + 1 :=
    (Real.egyptianGreedyStep_eq_iff ht_pos (by omega)).mpr ⟨by rwa [hcast1], by rwa [hsub]⟩
  rw [phi_def, hg]

/-- Right-hand limit at `1 / n` (`n ≥ 2`): `phi θ → +∞` as `θ → (1 / n)⁺`. -/
theorem tendsto_phi_nhdsGT_inv_nat {n : ℕ} (hn : 2 ≤ n) :
    Tendsto phi (𝓝[>] (1 / (n : ℝ))) atTop := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm1_real : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem : Set.Ioc (1 / ((m + 1 : ℕ) : ℝ)) (1 / (m : ℝ)) ∈ 𝓝[>] (1 / ((m + 1 : ℕ) : ℝ)) := by
    have hlt : 1 / ((m + 1 : ℕ) : ℝ) < 1 / (m : ℝ) := by
      rw [one_div_lt_one_div hm1_real hm_real]
      exact_mod_cast Nat.lt_succ_self m
    have hle : Set.Iic (1 / (m : ℝ)) ∈ 𝓝 (1 / ((m + 1 : ℕ) : ℝ)) :=
      Iic_mem_nhds hlt
    have heq : Set.Ioi (1 / ((m + 1 : ℕ) : ℝ)) ∩ Set.Iic (1 / (m : ℝ)) =
        Set.Ioc (1 / ((m + 1 : ℕ) : ℝ)) (1 / (m : ℝ)) := by
      ext t
      simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    rw [← heq]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hle)
  have hcongr : phi =ᶠ[𝓝[>] (1 / ((m + 1 : ℕ) : ℝ))]
      fun t ↦ (((m + 1 : ℕ) : ℝ) - 1 / t)⁻¹ := by
    filter_upwards [hmem] with t ht
    have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    have ht1 : 1 / ((m : ℝ) + 1) < t := by rw [← hm1_cast]; exact ht.1
    rw [phi_eq_on_Ioc hm_pos ht1 ht.2, one_div]
  rw [tendsto_congr' hcongr]
  refine Tendsto.inv_tendsto_nhdsGT_zero ?_
  have hsub_tend : Tendsto (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) - 1 / t)
      (𝓝[>] (1 / ((m + 1 : ℕ) : ℝ))) (𝓝 0) := by
    have htend1 : Tendsto (fun t : ℝ ↦ 1 / t)
        (𝓝[>] (1 / ((m + 1 : ℕ) : ℝ))) (𝓝 (1 / (1 / ((m + 1 : ℕ) : ℝ)))) :=
      (continuousAt_const.div continuousAt_id (one_div_pos.mpr hm1_real).ne').continuousWithinAt
    rw [one_div_one_div] at htend1
    simpa only [sub_self] using (tendsto_const_nhds (x := ((m + 1 : ℕ) : ℝ))).sub htend1
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_tend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := lt_trans (one_div_pos.mpr hm1_real) ht
  have hlt_inv : 1 / t < ((m + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ ht_pos, mul_comm _ t, ← div_lt_iff₀ hm1_real]
    exact ht
  change 0 < ((m + 1 : ℕ) : ℝ) - 1 / t
  linarith

/-- Left-hand limit at `1 / n` (`n ≥ 2`): `phi θ → 1⁺` as `θ → (1 / n)⁻`. -/
theorem tendsto_phi_nhdsLT_inv_nat {n : ℕ} (hn : 2 ≤ n) :
    Tendsto phi (𝓝[<] (1 / (n : ℝ))) (𝓝[>] 1) := by
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1_real : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmem : Set.Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) ∈ 𝓝[<] (1 / (n : ℝ)) := by
    have hlt : 1 / ((n : ℝ) + 1) < 1 / (n : ℝ) := by
      rw [one_div_lt_one_div hn1_real hn_real]
      linarith
    have hIoi : Set.Ioi (1 / ((n : ℝ) + 1)) ∈ 𝓝 (1 / (n : ℝ)) := Ioi_mem_nhds hlt
    have heq : Set.Iio (1 / (n : ℝ)) ∩ Set.Ioi (1 / ((n : ℝ) + 1)) =
        Set.Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_Ioo]
      tauto
    rw [← heq]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hIoi)
  have hcongr : phi =ᶠ[𝓝[<] (1 / (n : ℝ))] fun t ↦ 1 / (((n + 1 : ℕ) : ℝ) - 1 / t) := by
    filter_upwards [hmem] with t ht
    exact phi_eq_on_Ioc hn_pos ht.1 ht.2.le
  rw [tendsto_congr' hcongr]
  have hsub_tend : Tendsto (fun t : ℝ ↦ 1 / (((n + 1 : ℕ) : ℝ) - 1 / t))
      (𝓝[<] (1 / (n : ℝ))) (𝓝 1) := by
    have htend1 : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝[<] (1 / (n : ℝ))) (𝓝 (1 / (1 / (n : ℝ)))) :=
      (continuousAt_const.div continuousAt_id (one_div_pos.mpr hn_real).ne').continuousWithinAt
    rw [one_div_one_div] at htend1
    have htend_denom : Tendsto (fun t : ℝ ↦ ((n + 1 : ℕ) : ℝ) - 1 / t)
        (𝓝[<] (1 / (n : ℝ))) (𝓝 (((n + 1 : ℕ) : ℝ) - n)) :=
      (tendsto_const_nhds (x := ((n + 1 : ℕ) : ℝ))).sub htend1
    have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub1] at htend_denom
    simpa only [one_div, inv_one] using htend_denom.inv₀ one_ne_zero
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_tend ?_
  filter_upwards [hmem] with t ht
  have ht_pos : 0 < t := lt_trans (one_div_pos.mpr hn1_real) ht.1
  have hlt1 : (n : ℝ) < 1 / t := by
    rw [lt_div_iff₀ ht_pos, mul_comm (n : ℝ) t, ← lt_div_iff₀ hn_real]
    exact ht.2
  have hlt2 : 1 / t < (n : ℝ) + 1 := by
    rw [div_lt_iff₀ ht_pos, mul_comm _ t, ← div_lt_iff₀ hn1_real]
    exact ht.1
  have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  have hdenom_pos : 0 < ((n + 1 : ℕ) : ℝ) - 1 / t := by rw [hcast1]; linarith
  have hdenom_lt : ((n + 1 : ℕ) : ℝ) - 1 / t < 1 := by rw [hcast1]; linarith
  change 1 < 1 / (((n + 1 : ℕ) : ℝ) - 1 / t)
  exact (one_lt_div hdenom_pos).mpr hdenom_lt

/-- Classification of continuity of `phi` on `(0, 1]`: `phi` is continuous within `(0, 1]` at
`θ ∈ (0, 1]` if and only if `θ ∉ {1 / n : n ≥ 2}`. -/
theorem continuousWithinAt_phi_Ioc_iff {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ContinuousWithinAt phi (Set.Ioc 0 1) θ ↔ ∀ n : ℕ, 2 ≤ n → θ ≠ 1 / (n : ℝ) := by
  refine ⟨fun hcont n hn heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq
    have hlt_le : Set.Ioc (1 / (n : ℝ)) 1 ∈ 𝓝[>] (1 / (n : ℝ)) := by
      have h1_gt : 1 / (n : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (by omega : 1 < n)
      have hIic : Set.Iic (1 : ℝ) ∈ 𝓝 (1 / (n : ℝ)) := Iic_mem_nhds h1_gt
      have heq_set : Set.Ioi (1 / (n : ℝ)) ∩ Set.Iic (1 : ℝ) = Set.Ioc (1 / (n : ℝ)) 1 := by
        ext t
        simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
      rw [← heq_set]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hIic)
    have hsub : 𝓝[>] (1 / (n : ℝ)) ≤ 𝓝[Set.Ioc 0 1] (1 / (n : ℝ)) := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
      filter_upwards [hlt_le] with t ht
      exact ⟨lt_trans (one_div_pos.mpr (by positivity)) ht.1, ht.2⟩
    have htend_c : Tendsto phi (𝓝[>] (1 / (n : ℝ))) (𝓝 (phi (1 / (n : ℝ)))) :=
      hcont.tendsto.mono_left hsub
    have htend_top : Tendsto phi (𝓝[>] (1 / (n : ℝ))) atTop :=
      tendsto_phi_nhdsGT_inv_nat hn
    exact not_tendsto_atTop_of_tendsto_nhds htend_c htend_top
  · have hg2 : 2 ≤ Real.egyptianGreedyStep θ := Real.two_le_egyptianGreedyStep h0 h1
    obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, Real.egyptianGreedyStep θ = n + 1 :=
      ⟨Real.egyptianGreedyStep θ - 1, by omega⟩
    have hn_pos : 0 < n := by omega
    have hsand := (Real.egyptianGreedyStep_eq_iff h0 (by omega)).mp hn_eq
    have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hcast1, add_sub_cancel_right] at hsand
    by_cases hθ_eq1 : θ = 1
    · subst hθ_eq1
      have hIoc_mem : Set.Ioc ((1 : ℝ) / 2) 1 ∈ 𝓝[Set.Ioc (0 : ℝ) 1] 1 := by
        have hIoi : Set.Ioi ((1 : ℝ) / 2) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds (by norm_num)
        have heq_set : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi ((1 : ℝ) / 2) = Set.Ioc ((1 : ℝ) / 2) 1 := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
          constructor
          · rintro ⟨⟨_, ht1⟩, hthalf⟩; exact ⟨hthalf, ht1⟩
          · rintro ⟨hthalf, ht1⟩; exact ⟨⟨by linarith, ht1⟩, hthalf⟩
        rw [← heq_set]
        exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hIoi)
      have hcongr : Set.EqOn phi (fun t ↦ 1 / (((1 + 1 : ℕ) : ℝ) - 1 / t))
          (Set.Ioc ((1 : ℝ) / 2) 1) := fun t ht ↦ by
        exact phi_eq_on_Ioc Nat.one_pos
          (by rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num]; exact ht.1)
          (by simpa using ht.2)
      have hcont_f : ContinuousAt (fun t : ℝ ↦ 1 / (((1 + 1 : ℕ) : ℝ) - 1 / t)) 1 := by
        have hdiv : ContinuousAt (fun t : ℝ ↦ 1 / t) 1 :=
          continuousAt_const.div continuousAt_id one_ne_zero
        have hdenom : ContinuousAt (fun t : ℝ ↦ ((1 + 1 : ℕ) : ℝ) - 1 / t) 1 :=
          continuousAt_const.sub hdiv
        refine continuousAt_const.div hdenom ?_
        norm_num
      exact (hcont_f.continuousWithinAt).congr_of_eventuallyEq
        (Eventually.mono hIoc_mem fun _ ht ↦ hcongr ht) (hcongr ⟨by norm_num, le_rfl⟩)
    · have hθ_lt : θ < 1 / (n : ℝ) := by
        rcases eq_or_lt_of_le hsand.2 with heq | hlt
        · by_cases hn1 : n = 1
          · subst hn1
            simp only [Nat.cast_one, div_one] at heq
            exact False.elim (hθ_eq1 heq)
          · exact False.elim (hne n (by omega) heq)
        · exact hlt
      have hIoo_mem : Set.Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) ∈ 𝓝 θ :=
        Ioo_mem_nhds hsand.1 hθ_lt
      have hcongr : phi =ᶠ[𝓝 θ] fun t ↦ 1 / (((n + 1 : ℕ) : ℝ) - 1 / t) := by
        filter_upwards [hIoo_mem] with t ht
        exact phi_eq_on_Ioc hn_pos ht.1 ht.2.le
      have hcont_f : ContinuousAt (fun t : ℝ ↦ 1 / (((n + 1 : ℕ) : ℝ) - 1 / t)) θ := by
        have hdiv : ContinuousAt (fun t : ℝ ↦ 1 / t) θ :=
          continuousAt_const.div continuousAt_id h0.ne'
        have hdenom : ContinuousAt (fun t : ℝ ↦ ((n + 1 : ℕ) : ℝ) - 1 / t) θ :=
          continuousAt_const.sub hdiv
        refine continuousAt_const.div hdenom ?_
        have hlt_inv : 1 / θ < ((n + 1 : ℕ) : ℝ) := by
          rw [hcast1, div_lt_iff₀ h0, mul_comm _ θ, ← div_lt_iff₀ (by positivity)]
          exact hsand.1
        linarith
      exact (hcont_f.congr hcongr.symm).continuousWithinAt

/-! ### 4. First Unit-Fraction Remainder Index $\Delta(\theta)$ and Set $\Gamma$ -/

/-- The smallest nonnegative integer `m` such that `Real.egyptianGreedyRem θ m` is a unit fraction
`1 / K` with `K : ℕ` (`0 < K`), defaulting to `0` when no such `m` exists. -/
noncomputable def minIntInvStep (θ : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ K : ℕ, 0 < K ∧ Real.egyptianGreedyRem θ m = 1 / (K : ℝ)}

/-- Definitional equality for `Papers.arxiv_2306_12564.minIntInvStep`. -/
theorem minIntInvStep_def (θ : ℝ) :
    minIntInvStep θ =
      sInf {m : ℕ | ∃ K : ℕ, 0 < K ∧ Real.egyptianGreedyRem θ m = 1 / (K : ℝ)} := by
  rfl

/-- Witness property of `minIntInvStep θ` whenever some greedy remainder of `θ` is a unit
fraction. -/
theorem minIntInvStep_spec {θ : ℝ}
    (hex : ∃ m K : ℕ, 0 < K ∧ Real.egyptianGreedyRem θ m = 1 / (K : ℝ)) :
    ∃ K : ℕ, 0 < K ∧ Real.egyptianGreedyRem θ (minIntInvStep θ) = 1 / (K : ℝ) := by
  let S : Set ℕ := {m : ℕ | ∃ K : ℕ, 0 < K ∧ Real.egyptianGreedyRem θ m = 1 / (K : ℝ)}
  obtain ⟨m, hm⟩ := hex
  exact Nat.sInf_mem (s := S) ⟨m, hm⟩

/-- Minimality of `minIntInvStep θ`: any `m` whose greedy remainder is a unit fraction satisfies
`minIntInvStep θ ≤ m`. -/
theorem minIntInvStep_le {θ : ℝ} {m K : ℕ} (hK : 0 < K)
    (hm : Real.egyptianGreedyRem θ m = 1 / (K : ℝ)) : minIntInvStep θ ≤ m :=
  Nat.sInf_le ⟨K, hK, hm⟩

/-- Exact characterization of `minIntInvStep θ = m` when `θ` admits a unit-fraction remainder. -/
theorem minIntInvStep_eq_iff {θ : ℝ}
    (hex : ∃ n K : ℕ, 0 < K ∧ Real.egyptianGreedyRem θ n = 1 / (K : ℝ)) {m : ℕ} :
    minIntInvStep θ = m ↔
      (∃ K : ℕ, 0 < K ∧ Real.egyptianGreedyRem θ m = 1 / (K : ℝ)) ∧
        ∀ j < m, ¬ ∃ K : ℕ, 0 < K ∧ Real.egyptianGreedyRem θ j = 1 / (K : ℝ) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨minIntInvStep_spec hex, fun j hj ⟨K, hK, hrem⟩ ↦ ?_⟩
    exact absurd (minIntInvStep_le hK hrem) (not_le_of_gt hj)
  · rintro ⟨⟨K, hK, hm⟩, hlt⟩
    refine le_antisymm (minIntInvStep_le hK hm) ?_
    by_contra! hlt'
    exact hlt (minIntInvStep θ) hlt' (minIntInvStep_spec hex)

/-- Shifting property: if `θ` itself is not a unit fraction `1 / K` and admits some unit-fraction
remainder, then `minIntInvStep θ = minIntInvStep (Real.egyptianGreedyRem θ 1) + 1`. -/
theorem minIntInvStep_succ_of_not {θ : ℝ}
    (hnot : ¬ ∃ K : ℕ, 0 < K ∧ θ = 1 / (K : ℝ))
    (hex : ∃ m K : ℕ, 0 < K ∧ Real.egyptianGreedyRem θ m = 1 / (K : ℝ)) :
    minIntInvStep θ = minIntInvStep (Real.egyptianGreedyRem θ 1) + 1 := by
  obtain ⟨m, K, hK, hm⟩ := hex
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [Real.egyptianGreedyRem_zero] at hm
      exact False.elim (hnot ⟨K, hK, hm⟩)
    · exact hpos
  have hex1 : ∃ m₁ K₁ : ℕ, 0 < K₁ ∧
      Real.egyptianGreedyRem (Real.egyptianGreedyRem θ 1) m₁ = 1 / (K₁ : ℝ) := by
    refine ⟨m - 1, K, hK, ?_⟩
    rw [← Real.egyptianGreedyRem_add, show 1 + (m - 1) = m by omega, hm]
  obtain ⟨K₁, hK₁, hrem₁⟩ := minIntInvStep_spec hex1
  set m₁ := minIntInvStep (Real.egyptianGreedyRem θ 1)
  refine (minIntInvStep_eq_iff ⟨m, K, hK, hm⟩).mpr ⟨⟨K₁, hK₁, ?_⟩, fun j hj ↦ ?_⟩
  · rw [show m₁ + 1 = 1 + m₁ by omega, Real.egyptianGreedyRem_add]
    exact hrem₁
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simpa [Real.egyptianGreedyRem_zero] using hnot
    · rintro ⟨Kj, hKj, hremj⟩
      have hj_le : m₁ ≤ j - 1 := by
        refine minIntInvStep_le hKj ?_
        rw [← Real.egyptianGreedyRem_add, show 1 + (j - 1) = j by omega]
        exact hremj
      omega

/-- The set `gammaSet N` of all real numbers `∑' n, 1 / c_n` generated by sequences `c : ℕ → ℕ`
with `2 ≤ c 0` and `N * (c n) ^ 2 - c n + 1 ≤ c (n + 1)` for all `n`. -/
def gammaSet (N : ℕ) : Set ℝ :=
  {θ : ℝ | ∃ c : ℕ → ℕ, 2 ≤ c 0 ∧ (∀ n, N * (c n) ^ 2 - c n + 1 ≤ c (n + 1)) ∧
    θ = ∑' n : ℕ, 1 / (c n : ℝ)}

/-- Membership characterization for `Papers.arxiv_2306_12564.gammaSet`. -/
@[simp, grind =]
theorem mem_gammaSet_iff (N : ℕ) (θ : ℝ) :
    θ ∈ gammaSet N ↔
      ∃ c : ℕ → ℕ, 2 ≤ c 0 ∧ (∀ n, N * (c n) ^ 2 - c n + 1 ≤ c (n + 1)) ∧
        θ = ∑' n : ℕ, 1 / (c n : ℝ) := by
  rfl

/-! ### 5. Introductory Concrete Examples -/

/-- For `θ = 1 / 7`, the greedy Egyptian fraction denominators begin
`8, 57, 3193, 10192057, 103878015699193`, with reciprocal series converging to `1 / 7`. -/
theorem example_one_seventh :
    Real.egyptianGreedy (1 / 7) 0 = 8 ∧
      Real.egyptianGreedy (1 / 7) 1 = 57 ∧
      Real.egyptianGreedy (1 / 7) 2 = 3193 ∧
      Real.egyptianGreedy (1 / 7) 3 = 10192057 ∧
      Real.egyptianGreedy (1 / 7) 4 = 103878015699193 ∧
      (∑' n : ℕ, 1 / (Real.egyptianGreedy (1 / 7) n : ℝ)) = 1 / 7 := by
  have h17 : (1 : ℝ) / 7 = 1 / ((7 : ℕ) : ℝ) := by norm_num
  have hsucc : ∀ n : ℕ, Real.egyptianGreedy (1 / 7) (n + 1) =
      (Real.egyptianGreedy (1 / 7) n) ^ 2 - Real.egyptianGreedy (1 / 7) n + 1 := fun n ↦ by
    rw [h17]
    exact Real.egyptianGreedy_one_div_nat_succ (by omega) n
  have ha0 : Real.egyptianGreedy (1 / 7) 0 = 8 := by
    rw [h17, Real.egyptianGreedy_zero]
    exact Real.egyptianGreedyStep_one_div_nat (by omega)
  have ha1 : Real.egyptianGreedy (1 / 7) 1 = 57 := by rw [hsucc 0, ha0]; norm_num
  have ha2 : Real.egyptianGreedy (1 / 7) 2 = 3193 := by rw [hsucc 1, ha1]; norm_num
  have ha3 : Real.egyptianGreedy (1 / 7) 3 = 10192057 := by rw [hsucc 2, ha2]; norm_num
  have ha4 : Real.egyptianGreedy (1 / 7) 4 = 103878015699193 := by rw [hsucc 3, ha3]; norm_num
  refine ⟨ha0, ha1, ha2, ha3, ha4, ?_⟩
  exact Real.tsum_one_div_egyptianGreedy (by norm_num) (by norm_num)

/-- For `θ = 5 / 16`, the greedy two-term sum is `1 / 4 + 1 / 17`, which is strictly smaller than
`1 / 5 + 1 / 9 < 5 / 16`, so `5 / 16` does not admit a best two-term greedy underapproximation. -/
theorem example_five_sixteenths :
    Real.egyptianGreedy (5 / 16) 0 = 4 ∧
      Real.egyptianGreedy (5 / 16) 1 = 17 ∧
      (1 : ℝ) / 4 + 1 / 17 < 1 / 5 + 1 / 9 ∧
      (1 : ℝ) / 5 + 1 / 9 < 5 / 16 ∧
      ¬ Real.IsBestEgyptianUnderapprox (5 / 16) 2 := by
  have ha0 : Real.egyptianGreedy (5 / 16) 0 = 4 := by
    rw [Real.egyptianGreedy_zero]
    exact (Real.egyptianGreedyStep_eq_iff (by norm_num) (by omega)).mpr ⟨by norm_num, by norm_num⟩
  have hrem1 : Real.egyptianGreedyRem (5 / 16) 1 = 1 / 16 := by
    rw [Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero, ha0]
    norm_num
  have ha1 : Real.egyptianGreedy (5 / 16) 1 = 17 := by
    rw [Real.egyptianGreedy_def, hrem1, show (1 : ℝ) / 16 = 1 / ((16 : ℕ) : ℝ) by norm_num]
    exact Real.egyptianGreedyStep_one_div_nat (q := 16) (by omega)
  refine ⟨ha0, ha1, by norm_num, by norm_num, fun hbest ↦ ?_⟩
  let x : Fin 2 → ℕ := ![5, 9]
  have hx_pos : ∀ i, 0 < x i := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hx_sum : ∑ i : Fin 2, 1 / (x i : ℝ) = (1 : ℝ) / 5 + 1 / 9 := by
    rw [Fin.sum_univ_two]
    norm_num [x]
  have hg_sum : ∑ i : Fin 2, 1 / (Real.egyptianGreedy (5 / 16) i : ℝ) = (1 : ℝ) / 4 + 1 / 17 := by
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ha0, ha1]
    norm_num
  have hle := ((Real.isBestEgyptianUnderapprox_iff _ _).mp hbest).2 x hx_pos
    (by rw [hx_sum]; norm_num)
  rw [hx_sum, hg_sum] at hle
  norm_num at hle

/-- At `θ = 1` and `N = 2`, the initial greedy fraction `1 / a₀ = 1 / 2` is strictly smaller than
the optimal numerator-`2` underapproximation `2 / b₀ = 2 / 3 < 1`. -/
theorem example_one_step_two :
    Real.egyptianGreedy 1 0 = 2 ∧
      bestNumDenom 2 (Real.egyptianGreedyRem 1 0) = 3 ∧
      1 / (Real.egyptianGreedy 1 0 : ℝ) <
        (2 : ℝ) / (bestNumDenom 2 (Real.egyptianGreedyRem 1 0) : ℝ) ∧
      (2 : ℝ) / (bestNumDenom 2 (Real.egyptianGreedyRem 1 0) : ℝ) <
        Real.egyptianGreedyRem 1 0 := by
  have ha0 : Real.egyptianGreedy 1 0 = 2 := Real.egyptianGreedy_one_zero
  have hb0 : bestNumDenom 2 (Real.egyptianGreedyRem 1 0) = 3 := by
    rw [Real.egyptianGreedyRem_zero]
    exact (bestNumDenom_eq_iff (N := 2) (by omega) zero_lt_one (by omega)).mpr
      ⟨by norm_num, by norm_num⟩
  refine ⟨ha0, hb0, ?_, ?_⟩
  · rw [ha0, hb0]
    norm_num
  · rw [hb0, Real.egyptianGreedyRem_zero]
    norm_num

end Papers.arxiv_2306_12564
