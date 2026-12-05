module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeraoulia Rafik, "Amazing behavior and
   transition to chaos of some sequences using Collatz like problems and Quibic duffing",
   arXiv:2302.01904 (v1), https://arxiv.org/abs/2302.01904v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_01904.CollatzLike
public import «Papers».arxiv_2302_01904.CubicQuinticDuffing
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Positivity

/-!
# Parity Markov Model, Limit Proof, and Collatz-Forced Duffing IVP

This module formalizes Section 4 (lines 381–407), Section 5 (equation `(CHAOS)` and Figures 8–9),
and the Appendix (Sage function `sq2(n)` and exact $\mathbb{Q}(\sqrt{2})$ table) of Zeraoulia
Rafik, *"Amazing behavior and transition to chaos of some sequences using Collatz like problems and
Quibic duffing"* (`arXiv:2302.01904v1`), under standard Lean axioms:

1. **Equidistribution two-step parity analysis**: exact deterministic reduction of two iterates
   `sqrtTwoCollatzMap (sqrtTwoCollatzMap n)` via the fractional remainder $\theta \in (0, 1)$,
   showing `n` odd and `f(n)` even always forces `f(f(n)) = n - 1` even, together with exact
   threshold characterizations and Lebesgue measures on `(0, 1)` for all four parity transitions.
2. **Second-order Markov chain, `sq2(n)` equivalence, and limit theorem**: `parityMarkovWeight`,
   `parityMarkovDist`, `parityModelOddProb`, exact word-sum equivalence with
   `parityMarkovWordWeight` matching Sage `sq2(n)` for all $n \ge 2$, the second-order linear
   recurrence, exact $\mathbb{Q}(\sqrt{2})$ verification for all $2 \le r \le 24$, and an
   unconditional proof of $\lim_{r \to \infty} p_r = (8 + 3\sqrt{2})/23$ together with the limiting
   constants $\alpha$ and $\delta = \sqrt{2} / 2^\alpha > 1$.
3. **Collatz-forced cubic-quintic Duffing IVP and sensitivity**: `collatzForcingStep`,
   `IsCollatzForcedDuffingIVP`, `IsCollatzPiecewiseDuffingIVP`, non-triviality and constructive
   piecewise-$C^2$ existence, discrete adjacent-seed divergence (`1000` vs `1001` and linear growth
   for arbitrary odd $n$ vs $n - 1$), and immediate analytic divergence of forced IVP trajectories.

## Main declarations

- **Two-step parity cases**: `sqrtTwoCollatzMap_twoStep_even_even_eq`,
  `sqrtTwoCollatzMap_twoStep_even_odd_eq`, `sqrtTwoCollatzMap_twoStep_odd_even_eq`,
  `even_sqrtTwoCollatzMap_two_of_odd_of_even`, `sqrtTwoCollatzMap_twoStep_odd_odd_eq`,
  `odd_intFloor_sub_sqrt_two_mul_iff`, `volume_Ioo_odd_natFloor_sub_sqrt_two_mul`,
  `volume_Ioo_even_sub_div_sqrt_two`.
- **Parity Markov model & limit**: `parityMarkovWeight`, `parityMarkovStep`, `parityMarkovDist`,
  `parityModelOddProb`, `parityMarkovWordWeight`, `sum_parityMarkovWordWeight_odd_eq`,
  `parityModelOddProb_recurrence`, `parityOddProbZ_table_exact`, `parityModelOddProb_24`,
  `parityModelOddLimit`, `stationaryParityDist`, `tendsto_parityModelOddProb`,
  `tendsto_parityMarkovDist`, `heuristicGrowthRate`, `one_lt_heuristicGrowthRate`.
- **Collatz-forced Duffing IVP**: `collatzForcingStep`, `IsCollatzForcedDuffingIVP`,
  `IsCollatzPiecewiseDuffingIVP`, `exists_isCollatzPiecewiseDuffingIVP_zero_params`,
  `sqrtTwoCollatzMap_1000`, `sqrtTwoCollatzMap_1001`, `sqrtTwoCollatzMap_adjacent_divergence`,
  `exists_ne_on_Ioo_of_isCollatzPiecewiseDuffingIVP`,
  `exists_quad_sep_of_isCollatzPiecewiseDuffingIVP_of_lt`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.01904v1`):
  - Section 4 (lines 381–407) & Appendix (lines 581–642): four-case heuristic parity analysis,
    Sage function `sq2(n)` (`parityMarkovWordWeight`, `sum_parityMarkovWordWeight_odd_eq`), exact
    table (`parityOddProbZ_table_exact`, `parityModelOddProb_24`), recurrence
    (`parityModelOddProb_recurrence`), limit theorem (`tendsto_parityModelOddProb`), and limiting
    constants (`parityModelEvenLimit`, `heuristicGrowthRate`).
  - Section 5 (lines 524–561), eq. `(CHAOS)` and Figures 8–9 (`ziJBj.png`, `pluxu.png`):
    `collatzForcingStep`, `IsCollatzForcedDuffingIVP`, `IsCollatzPiecewiseDuffingIVP`,
    `sqrtTwoCollatzMap_1000`, `sqrtTwoCollatzMap_1001`, `sqrtTwoCollatzMap_iterate_four_1000`,
    `sqrtTwoCollatzMap_iterate_four_1001`, `sqrtTwoCollatzMap_adjacent_divergence`,
    `exists_ne_on_Ioo_of_isCollatzPiecewiseDuffingIVP`,
    `exists_quad_sep_of_isCollatzPiecewiseDuffingIVP_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01904

open Filter Function MeasureTheory Set
open scoped Topology BigOperators

/-! ### 1. Equidistribution Two-Step Parity Cases and Lebesgue Measure Thresholds -/

section TwoStepParity

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_lt_two : Real.sqrt 2 < (2 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)

private lemma sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
  Real.mul_self_sqrt (by norm_num)

private lemma div_sqrt_two_mem_Ioo_frac {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / Real.sqrt 2 - (⌊(n : ℝ) / Real.sqrt 2⌋₊ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hnn : 0 ≤ (n : ℝ) / Real.sqrt 2 := div_nonneg (Nat.cast_nonneg n) sqrt_two_pos.le
  refine ⟨sub_pos.mpr ?_, sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  refine lt_of_le_of_ne (Nat.floor_le hnn) fun heq ↦ ?_
  have hfl0 : (⌊(n : ℝ) / Real.sqrt 2⌋₊ : ℝ) ≠ 0 := fun h0 ↦ by
    rcases div_eq_zero_iff.mp (by rw [← heq, h0] : (n : ℝ) / Real.sqrt 2 = 0) with h | h
    · exact (by omega : n ≠ 0) (Nat.cast_eq_zero.mp h)
    · exact sqrt_two_pos.ne' h
  have hrat : (((n : ℚ) / (⌊(n : ℝ) / Real.sqrt 2⌋₊ : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast; rw [div_eq_iff hfl0, mul_comm]
    exact (div_eq_iff sqrt_two_pos.ne').mp heq.symm
  exact irrational_sqrt_two ⟨_, hrat⟩

private lemma mul_sqrt_two_mem_Ioo_frac {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.sqrt 2 - (⌊(n : ℝ) * Real.sqrt 2⌋₊ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hnn : 0 ≤ (n : ℝ) * Real.sqrt 2 := mul_nonneg (Nat.cast_nonneg n) sqrt_two_pos.le
  refine ⟨sub_pos.mpr ?_, sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  refine lt_of_le_of_ne (Nat.floor_le hnn) fun heq ↦ ?_
  have hrat : (((⌊(n : ℝ) * Real.sqrt 2⌋₊ : ℚ) / (n : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr (by omega))]; linarith [heq]
  exact irrational_sqrt_two ⟨_, hrat⟩

/-- Floor formula for Case 1 (even-even): for even `n ≥ 2` and `θ ∈ (0, 1)`,
`⌊n / 2 - θ / √2⌋ = n / 2 - 1` in `ℤ`. -/
theorem intFloor_div_two_sub_div_sqrt_two_eq {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ⌊(n : ℝ) / 2 - θ / Real.sqrt 2⌋ = ((n / 2 : ℕ) : ℤ) - 1 := by
  rcases hn_even with ⟨k, rfl⟩
  have hhalf : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
  have hlo : 0 < θ / Real.sqrt 2 := div_pos hθ.1 sqrt_two_pos
  have hhi : θ / Real.sqrt 2 < 1 := (div_lt_one sqrt_two_pos).mpr (hθ.2.trans one_lt_sqrt_two)
  rw [hhalf, show (k + k) / 2 = k by omega, Int.floor_eq_iff]; push_cast; constructor <;> linarith

/-- Natural-number floor formula for Case 1 (even-even): for even `n ≥ 2` and `θ ∈ (0, 1)`,
`⌊n / 2 - θ / √2⌋₊ = n / 2 - 1`, so its parity is opposite that of `n / 2`. -/
theorem natFloor_div_two_sub_div_sqrt_two_eq {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ⌊(n : ℝ) / 2 - θ / Real.sqrt 2⌋₊ = n / 2 - 1 := by
  have hint := intFloor_div_two_sub_div_sqrt_two_eq hn_even hn2 hθ
  have hhi : θ / Real.sqrt 2 < 1 := (div_lt_one sqrt_two_pos).mpr (hθ.2.trans one_lt_sqrt_two)
  have h1 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hcast : ((⌊(n : ℝ) / 2 - θ / Real.sqrt 2⌋₊ : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) - 1 := by
    rw [Int.natCast_floor_eq_floor (by linarith), hint]
  omega

/-- Parity criterion for Case 1 (even-even): `⌊n / 2 - θ / √2⌋₊` is odd iff `n / 2` is even. -/
theorem odd_natFloor_div_two_sub_div_sqrt_two_iff {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Odd ⌊(n : ℝ) / 2 - θ / Real.sqrt 2⌋₊ ↔ Even (n / 2) := by
  rw [natFloor_div_two_sub_div_sqrt_two_eq hn_even hn2 hθ]
  rcases Nat.even_or_odd (n / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨fun _ ↦ ⟨k, hk⟩, fun _ ↦ ⟨k - 1, by omega⟩⟩
  · refine ⟨fun hodd ↦ False.elim ?_, fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr ⟨k, hk⟩)⟩
    rw [show n / 2 - 1 = 2 * k by omega] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two_mul k)

/-- Exact Case 1 two-step formula: if `n ≥ 2` is even and `m = sqrtTwoCollatzMap n` is even, then
with `θ = n / √2 - m ∈ (0, 1)` we have `sqrtTwoCollatzMap m = ⌊n / 2 - θ / √2⌋₊ = n / 2 - 1`. -/
theorem sqrtTwoCollatzMap_twoStep_even_even_eq {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n)
    (hm_even : Even (sqrtTwoCollatzMap n)) :
    let θ := (n : ℝ) / Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      sqrtTwoCollatzMap (sqrtTwoCollatzMap n) = ⌊(n : ℝ) / 2 - θ / Real.sqrt 2⌋₊ ∧
      sqrtTwoCollatzMap (sqrtTwoCollatzMap n) = n / 2 - 1 := by
  have hθ : (n : ℝ) / Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [sqrtTwoCollatzMap_of_even hn_even]; exact div_sqrt_two_mem_Ioo_frac (by omega)
  have halg : (sqrtTwoCollatzMap n : ℝ) / Real.sqrt 2 =
      (n : ℝ) / 2 - ((n : ℝ) / Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)) / Real.sqrt 2 := by
    field_simp [sqrt_two_pos.ne']; rw [sqrt_two_sq]; ring
  have hf2 : sqrtTwoCollatzMap (sqrtTwoCollatzMap n) =
      ⌊(n : ℝ) / 2 - ((n : ℝ) / Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)) / Real.sqrt 2⌋₊ := by
    rw [sqrtTwoCollatzMap_of_even hm_even, halg]
  exact ⟨hθ, hf2, hf2.trans (natFloor_div_two_sub_div_sqrt_two_eq hn_even hn2 hθ)⟩

/-- Exact Case 2/4 integer-floor threshold: for even `n` and `θ ∈ (0, 1)`,
`Odd ⌊n - √2 θ⌋ ↔ θ ≤ √2 / 2`. (At `θ = √2 / 2`, `√2 θ = 1` so `n - 1` is odd.) -/
theorem odd_intFloor_sub_sqrt_two_mul_iff {n : ℕ} (hn_even : Even n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Odd ⌊(n : ℝ) - Real.sqrt 2 * θ⌋ ↔ θ ≤ Real.sqrt 2 / 2 := by
  rcases hn_even with ⟨k, rfl⟩
  have hmul : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by linarith [sqrt_two_mul_self]
  rcases le_or_gt θ (Real.sqrt 2 / 2) with hle | hgt
  · have h0 : 0 < Real.sqrt 2 * θ := mul_pos sqrt_two_pos hθ.1
    have h1 : Real.sqrt 2 * θ ≤ 1 := (mul_le_mul_of_nonneg_left hle sqrt_two_pos.le).trans_eq hmul
    have hfl : ⌊((k + k : ℕ) : ℝ) - Real.sqrt 2 * θ⌋ = ((k + k : ℕ) : ℤ) - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    exact ⟨fun _ ↦ hle, fun _ ↦ by rw [hfl]; exact ⟨(k : ℤ) - 1, by push_cast; ring⟩⟩
  · have h1 : 1 < Real.sqrt 2 * θ := hmul.symm.trans_lt (mul_lt_mul_of_pos_left hgt sqrt_two_pos)
    have h2 : Real.sqrt 2 * θ < 2 :=
      (mul_lt_mul_of_pos_left hθ.2 sqrt_two_pos).trans (by linarith [sqrt_two_lt_two])
    have hfl : ⌊((k + k : ℕ) : ℝ) - Real.sqrt 2 * θ⌋ = ((k + k : ℕ) : ℤ) - 2 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    refine ⟨fun hodd ↦ False.elim ?_, fun hle ↦ absurd hle (not_le_of_gt hgt)⟩
    rw [hfl] at hodd; exact (Int.not_even_iff_odd.mpr hodd) ⟨(k : ℤ) - 1, by push_cast; ring⟩

/-- Exact Case 2/4 natural-number-floor threshold: for even `n ≥ 2` and `θ ∈ (0, 1)`,
`Odd ⌊n - √2 θ⌋₊ ↔ θ ≤ √2 / 2`. -/
theorem odd_natFloor_sub_sqrt_two_mul_iff {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Odd ⌊(n : ℝ) - Real.sqrt 2 * θ⌋₊ ↔ θ ≤ Real.sqrt 2 / 2 := by
  have h2 : Real.sqrt 2 * θ < 2 :=
    (mul_lt_mul_of_pos_left hθ.2 sqrt_two_pos).trans (by linarith [sqrt_two_lt_two])
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  rw [← Int.odd_natCast, Int.natCast_floor_eq_floor (by linarith)]
  exact odd_intFloor_sub_sqrt_two_mul_iff hn_even hθ

/-- Away from `θ = √2 / 2`, the Case 2/4 threshold is strict: `Odd ⌊n - √2 θ⌋₊ ↔ θ < √2 / 2`. -/
theorem odd_natFloor_sub_sqrt_two_mul_iff_lt_of_ne {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hne : θ ≠ Real.sqrt 2 / 2) :
    Odd ⌊(n : ℝ) - Real.sqrt 2 * θ⌋₊ ↔ θ < Real.sqrt 2 / 2 := by
  rw [odd_natFloor_sub_sqrt_two_mul_iff hn_even hn2 hθ]
  exact ⟨fun hle ↦ lt_of_le_of_ne hle hne, le_of_lt⟩

/-- Exact Case 2 two-step formula: if `n ≥ 2` is even and `m = sqrtTwoCollatzMap n` is odd, then
with `θ = n / √2 - m ∈ (0, 1)` we have `θ ≠ √2 / 2`, `sqrtTwoCollatzMap m = ⌊n - √2 θ⌋₊`,
and `Odd (sqrtTwoCollatzMap m) ↔ θ < √2 / 2`. -/
theorem sqrtTwoCollatzMap_twoStep_even_odd_eq {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n)
    (hm_odd : Odd (sqrtTwoCollatzMap n)) :
    let θ := (n : ℝ) / Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧ θ ≠ Real.sqrt 2 / 2 ∧
      sqrtTwoCollatzMap (sqrtTwoCollatzMap n) = ⌊(n : ℝ) - Real.sqrt 2 * θ⌋₊ ∧
      (Odd (sqrtTwoCollatzMap (sqrtTwoCollatzMap n)) ↔ θ < Real.sqrt 2 / 2) := by
  have hθ : (n : ℝ) / Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [sqrtTwoCollatzMap_of_even hn_even]; exact div_sqrt_two_mem_Ioo_frac (by omega)
  have hne : (n : ℝ) / Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ) ≠ Real.sqrt 2 / 2 := fun heq ↦ by
    have hdiv : (n : ℝ) / Real.sqrt 2 * Real.sqrt 2 = (n : ℝ) := div_mul_cancel₀ _ sqrt_two_pos.ne'
    have hmul : (sqrtTwoCollatzMap n : ℝ) * Real.sqrt 2 = (n : ℝ) - 1 := by
      nlinarith [congrArg (· * Real.sqrt 2) heq, hdiv, sqrt_two_mul_self]
    have hm0 : (sqrtTwoCollatzMap n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_odd.pos.ne'
    have hrat : ((((n : ℚ) - 1) / (sqrtTwoCollatzMap n : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast; rw [div_eq_iff hm0, mul_comm]; exact hmul.symm
    exact irrational_sqrt_two ⟨_, hrat⟩
  have halg : (sqrtTwoCollatzMap n : ℝ) * Real.sqrt 2 =
      (n : ℝ) - Real.sqrt 2 * ((n : ℝ) / Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)) := by
    field_simp [sqrt_two_pos.ne']; ring
  have hf2 : sqrtTwoCollatzMap (sqrtTwoCollatzMap n) =
      ⌊(n : ℝ) - Real.sqrt 2 * ((n : ℝ) / Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ))⌋₊ := by
    rw [sqrtTwoCollatzMap_of_odd hm_odd, halg]
  refine ⟨hθ, hne, hf2, ?_⟩
  rw [hf2]; exact odd_natFloor_sub_sqrt_two_mul_iff_lt_of_ne hn_even hn2 hθ hne

/-- Lebesgue measure of `{θ ∈ (0, 1) | Odd ⌊n - √2 θ⌋}` for even `n`: `√2 / 2`. -/
theorem volume_Ioo_odd_intFloor_sub_sqrt_two_mul {n : ℕ} (hn_even : Even n) :
    MeasureTheory.volume {θ ∈ Set.Ioo (0 : ℝ) 1 | Odd ⌊(n : ℝ) - Real.sqrt 2 * θ⌋} =
      ENNReal.ofReal (Real.sqrt 2 / 2) := by
  have hhalf_lt : Real.sqrt 2 / 2 < 1 := by linarith [sqrt_two_lt_two]
  have hset : {θ ∈ Set.Ioo (0 : ℝ) 1 | Odd ⌊(n : ℝ) - Real.sqrt 2 * θ⌋} =
      Set.Ioc (0 : ℝ) (Real.sqrt 2 / 2) := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioc]
    refine ⟨fun ⟨hθ, hodd⟩ ↦ ⟨hθ.1, (odd_intFloor_sub_sqrt_two_mul_iff hn_even hθ).mp hodd⟩,
      fun ⟨h0, hle⟩ ↦ ⟨⟨h0, hle.trans_lt hhalf_lt⟩,
        (odd_intFloor_sub_sqrt_two_mul_iff hn_even ⟨h0, hle.trans_lt hhalf_lt⟩).mpr hle⟩⟩
  rw [hset, Real.volume_Ioc, sub_zero]

/-- Lebesgue measure of `{θ ∈ (0, 1) | Odd ⌊n - √2 θ⌋₊}` for even `n ≥ 2`: `√2 / 2`. -/
theorem volume_Ioo_odd_natFloor_sub_sqrt_two_mul {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n) :
    MeasureTheory.volume {θ ∈ Set.Ioo (0 : ℝ) 1 | Odd ⌊(n : ℝ) - Real.sqrt 2 * θ⌋₊} =
      ENNReal.ofReal (Real.sqrt 2 / 2) := by
  have hset : {θ ∈ Set.Ioo (0 : ℝ) 1 | Odd ⌊(n : ℝ) - Real.sqrt 2 * θ⌋₊} =
      {θ ∈ Set.Ioo (0 : ℝ) 1 | Odd ⌊(n : ℝ) - Real.sqrt 2 * θ⌋} := by
    ext θ; simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hθ ↦ by
      rw [odd_natFloor_sub_sqrt_two_mul_iff hn_even hn2 hθ,
        odd_intFloor_sub_sqrt_two_mul_iff hn_even hθ]
  rw [hset, volume_Ioo_odd_intFloor_sub_sqrt_two_mul hn_even]

/-- Lebesgue measure of `{θ ∈ (0, 1) | Even ⌊n - √2 θ⌋₊}` for even `n ≥ 2`: `1 - √2 / 2`. -/
theorem volume_Ioo_even_natFloor_sub_sqrt_two_mul {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n) :
    MeasureTheory.volume {θ ∈ Set.Ioo (0 : ℝ) 1 | Even ⌊(n : ℝ) - Real.sqrt 2 * θ⌋₊} =
      ENNReal.ofReal (1 - Real.sqrt 2 / 2) := by
  have hhalf_pos : (0 : ℝ) < Real.sqrt 2 / 2 := div_pos sqrt_two_pos (by norm_num)
  have hset : {θ ∈ Set.Ioo (0 : ℝ) 1 | Even ⌊(n : ℝ) - Real.sqrt 2 * θ⌋₊} =
      Set.Ioo (Real.sqrt 2 / 2) 1 := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, ← Nat.not_odd_iff_even]
    refine ⟨fun ⟨hθ, hne⟩ ↦
        ⟨lt_of_not_ge (mt (odd_natFloor_sub_sqrt_two_mul_iff hn_even hn2 hθ).mpr hne), hθ.2⟩,
      fun ⟨hgt, hlt⟩ ↦ ⟨⟨hhalf_pos.trans hgt, hlt⟩, fun hodd ↦
        (not_le_of_gt hgt)
          ((odd_natFloor_sub_sqrt_two_mul_iff hn_even hn2 ⟨hhalf_pos.trans hgt, hlt⟩).mp hodd)⟩⟩
  rw [hset, Real.volume_Ioo]

/-- Exact Case 3 floor formula: for odd `n` and `θ ∈ (0, 1)`, `⌊n - θ / √2⌋ = n - 1` (even). -/
theorem intFloor_sub_div_sqrt_two_eq {n : ℕ} (hn_odd : Odd n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ⌊(n : ℝ) - θ / Real.sqrt 2⌋ = (n : ℤ) - 1 ∧ Even ⌊(n : ℝ) - θ / Real.sqrt 2⌋ := by
  have hlo : 0 < θ / Real.sqrt 2 := div_pos hθ.1 sqrt_two_pos
  have hhi : θ / Real.sqrt 2 < 1 := (div_lt_one sqrt_two_pos).mpr (hθ.2.trans one_lt_sqrt_two)
  have hfl : ⌊(n : ℝ) - θ / Real.sqrt 2⌋ = (n : ℤ) - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rcases hn_odd with ⟨k, rfl⟩; exact ⟨hfl, by rw [hfl]; exact ⟨k, by push_cast; ring⟩⟩

/-- Exact Case 3 natural-number floor formula: for odd `n` and `θ ∈ (0, 1)`,
`⌊n - θ / √2⌋₊ = n - 1` is always even (probability `1` even, `0` odd). -/
theorem even_natFloor_sub_div_sqrt_two {n : ℕ} (hn_odd : Odd n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ⌊(n : ℝ) - θ / Real.sqrt 2⌋₊ = n - 1 ∧ Even ⌊(n : ℝ) - θ / Real.sqrt 2⌋₊ := by
  have hn1 : 1 ≤ n := hn_odd.pos
  have hlo : 0 < θ / Real.sqrt 2 := div_pos hθ.1 sqrt_two_pos
  have hhi : θ / Real.sqrt 2 < 1 := (div_lt_one sqrt_two_pos).mpr (hθ.2.trans one_lt_sqrt_two)
  have hnn : 0 ≤ (n : ℝ) - θ / Real.sqrt 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hfl : ⌊(n : ℝ) - θ / Real.sqrt 2⌋₊ = n - 1 := by
    rw [Nat.floor_eq_iff hnn, Nat.cast_sub hn1, Nat.cast_one]; constructor <;> linarith
  rcases hn_odd with ⟨k, rfl⟩; exact ⟨hfl, by rw [hfl]; exact ⟨k, by omega⟩⟩

/-- Case 3 Lebesgue measures on `(0, 1)`: the odd event is empty (`volume = 0`). -/
theorem volume_Ioo_odd_sub_div_sqrt_two_eq_zero {n : ℕ} (hn_odd : Odd n) :
    MeasureTheory.volume {θ ∈ Set.Ioo (0 : ℝ) 1 | Odd ⌊(n : ℝ) - θ / Real.sqrt 2⌋₊} = 0 := by
  have hempty : {θ ∈ Set.Ioo (0 : ℝ) 1 | Odd ⌊(n : ℝ) - θ / Real.sqrt 2⌋₊} = ∅ := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hθ hodd ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_natFloor_sub_div_sqrt_two hn_odd hθ).2
  rw [hempty, measure_empty]

/-- Case 3 even event equals `Set.Ioo 0 1` of unit Lebesgue measure. -/
theorem volume_Ioo_even_sub_div_sqrt_two {n : ℕ} (hn_odd : Odd n) :
    MeasureTheory.volume {θ ∈ Set.Ioo (0 : ℝ) 1 | Even ⌊(n : ℝ) - θ / Real.sqrt 2⌋₊} = 1 := by
  have hset : {θ ∈ Set.Ioo (0 : ℝ) 1 | Even ⌊(n : ℝ) - θ / Real.sqrt 2⌋₊} = Set.Ioo (0 : ℝ) 1 := by
    ext θ; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun hθ ↦ (even_natFloor_sub_div_sqrt_two hn_odd hθ).2
  rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- Exact Case 3 two-step formula: if `n` is odd and `m = sqrtTwoCollatzMap n` is even, then
with `θ = n √2 - m ∈ (0, 1)` we have `sqrtTwoCollatzMap m = ⌊n - θ / √2⌋₊ = n - 1`. -/
theorem sqrtTwoCollatzMap_twoStep_odd_even_eq {n : ℕ} (hn_odd : Odd n)
    (hm_even : Even (sqrtTwoCollatzMap n)) :
    let θ := (n : ℝ) * Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      sqrtTwoCollatzMap (sqrtTwoCollatzMap n) = ⌊(n : ℝ) - θ / Real.sqrt 2⌋₊ ∧
      sqrtTwoCollatzMap (sqrtTwoCollatzMap n) = n - 1 := by
  have hθ : (n : ℝ) * Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [sqrtTwoCollatzMap_of_odd hn_odd]; exact mul_sqrt_two_mem_Ioo_frac hn_odd.pos
  have halg : (sqrtTwoCollatzMap n : ℝ) / Real.sqrt 2 =
      (n : ℝ) - ((n : ℝ) * Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)) / Real.sqrt 2 := by
    field_simp [sqrt_two_pos.ne']; ring
  have hf2 : sqrtTwoCollatzMap (sqrtTwoCollatzMap n) =
      ⌊(n : ℝ) - ((n : ℝ) * Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)) / Real.sqrt 2⌋₊ := by
    rw [sqrtTwoCollatzMap_of_even hm_even, halg]
  exact ⟨hθ, hf2, hf2.trans (even_natFloor_sub_div_sqrt_two hn_odd hθ).1⟩

/-- Deterministic parity consequence of Case 3: whenever `n` is odd and `f(n)` is even, `f(f(n))`
is unconditionally even (explaining why `[1, 0, 1]` has zero weight in the Markov chain). -/
theorem even_sqrtTwoCollatzMap_two_of_odd_of_even {n : ℕ} (hn_odd : Odd n)
    (hm_even : Even (sqrtTwoCollatzMap n)) :
    Even (sqrtTwoCollatzMap (sqrtTwoCollatzMap n)) := by
  rw [(sqrtTwoCollatzMap_twoStep_odd_even_eq hn_odd hm_even).2.2]
  rcases hn_odd with ⟨k, rfl⟩; exact ⟨k, by omega⟩

/-- Exact Case 4 two-step formula: if `n` is odd and `m = sqrtTwoCollatzMap n` is odd, then
with `θ = n √2 - m ∈ (0, 1)` we have `θ ≠ √2 / 2`, `sqrtTwoCollatzMap m = ⌊2n - √2 θ⌋₊`,
and `Odd (sqrtTwoCollatzMap m) ↔ θ < √2 / 2`. -/
theorem sqrtTwoCollatzMap_twoStep_odd_odd_eq {n : ℕ} (hn_odd : Odd n)
    (hm_odd : Odd (sqrtTwoCollatzMap n)) :
    let θ := (n : ℝ) * Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧ θ ≠ Real.sqrt 2 / 2 ∧
      sqrtTwoCollatzMap (sqrtTwoCollatzMap n) = ⌊((2 * n : ℕ) : ℝ) - Real.sqrt 2 * θ⌋₊ ∧
      (Odd (sqrtTwoCollatzMap (sqrtTwoCollatzMap n)) ↔ θ < Real.sqrt 2 / 2) := by
  have hθ : (n : ℝ) * Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [sqrtTwoCollatzMap_of_odd hn_odd]; exact mul_sqrt_two_mem_Ioo_frac hn_odd.pos
  have hne : (n : ℝ) * Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ) ≠ Real.sqrt 2 / 2 := fun heq ↦ by
    have hmul : (sqrtTwoCollatzMap n : ℝ) * Real.sqrt 2 = 2 * (n : ℝ) - 1 := by
      nlinarith [congrArg (· * Real.sqrt 2) heq, sqrt_two_mul_self]
    have hm0 : (sqrtTwoCollatzMap n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_odd.pos.ne'
    have hrat : (((2 * (n : ℚ) - 1) / (sqrtTwoCollatzMap n : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast; rw [div_eq_iff hm0, mul_comm]; linarith [hmul]
    exact irrational_sqrt_two ⟨_, hrat⟩
  have halg : (sqrtTwoCollatzMap n : ℝ) * Real.sqrt 2 =
      ((2 * n : ℕ) : ℝ) - Real.sqrt 2 * ((n : ℝ) * Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)) := by
    push_cast; nlinarith [sqrt_two_sq]
  have hf2 : sqrtTwoCollatzMap (sqrtTwoCollatzMap n) =
      ⌊((2 * n : ℕ) : ℝ) - Real.sqrt 2 *
        ((n : ℝ) * Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ))⌋₊ := by
    rw [sqrtTwoCollatzMap_of_odd hm_odd, halg]
  refine ⟨hθ, hne, hf2, ?_⟩
  rw [hf2]
  exact odd_natFloor_sub_sqrt_two_mul_iff_lt_of_ne (even_two_mul n)
    (by have := hn_odd.pos; omega) hθ hne

/-- Case 4 Lebesgue measure of `{θ ∈ (0, 1) | Odd ⌊2n - √2 θ⌋₊}` for odd `n`: `√2 / 2`. -/
theorem volume_Ioo_odd_two_mul_sub_sqrt_two_mul {n : ℕ} (hn_odd : Odd n) :
    MeasureTheory.volume
        {θ ∈ Set.Ioo (0 : ℝ) 1 | Odd ⌊((2 * n : ℕ) : ℝ) - Real.sqrt 2 * θ⌋₊} =
      ENNReal.ofReal (Real.sqrt 2 / 2) :=
  volume_Ioo_odd_natFloor_sub_sqrt_two_mul (even_two_mul n) (by have := hn_odd.pos; omega)

end TwoStepParity

/-! ### 2. Second-Order Markov Chain, `sq2(n)` Equivalence, Exact Table, and Limit Proof -/

section ParityMarkovModel

/-- Second-order Markov transition weight `parityMarkovWeight a b c` from consecutive parity state
`(a, b)` to next parity bit `c` (`false` = even, `true` = odd), matching Sage `sq2(n)`. -/
noncomputable def parityMarkovWeight (a b c : Bool) : ℝ :=
  match a, b, c with
  | false, false, false => 1 / 2
  | false, false, true => 1 / 2
  | false, true, false => 1 - Real.sqrt 2 / 2
  | false, true, true => Real.sqrt 2 / 2
  | true, false, false => 1
  | true, false, true => 0
  | true, true, false => 1 - Real.sqrt 2 / 2
  | true, true, true => Real.sqrt 2 / 2

lemma parityMarkovWeight_def (a b c : Bool) :
    parityMarkovWeight a b c =
      match a, b, c with
      | false, false, false => 1 / 2
      | false, false, true => 1 / 2
      | false, true, false => 1 - Real.sqrt 2 / 2
      | false, true, true => Real.sqrt 2 / 2
      | true, false, false => 1
      | true, false, true => 0
      | true, true, false => 1 - Real.sqrt 2 / 2
      | true, true, true => Real.sqrt 2 / 2 := rfl

@[simp, grind =] theorem parityMarkovWeight_fff :
    parityMarkovWeight false false false = 1 / 2 := rfl
@[simp, grind =] theorem parityMarkovWeight_fft :
    parityMarkovWeight false false true = 1 / 2 := rfl
@[simp, grind =] theorem parityMarkovWeight_ftf :
    parityMarkovWeight false true false = 1 - Real.sqrt 2 / 2 := rfl
@[simp, grind =] theorem parityMarkovWeight_ftt :
    parityMarkovWeight false true true = Real.sqrt 2 / 2 := rfl
@[simp, grind =] theorem parityMarkovWeight_tff :
    parityMarkovWeight true false false = 1 := rfl
@[simp, grind =] theorem parityMarkovWeight_tft :
    parityMarkovWeight true false true = 0 := rfl
@[simp, grind =] theorem parityMarkovWeight_ttf :
    parityMarkovWeight true true false = 1 - Real.sqrt 2 / 2 := rfl
@[simp, grind =] theorem parityMarkovWeight_ttt :
    parityMarkovWeight true true true = Real.sqrt 2 / 2 := rfl

/-- When the second state bit is `true` (odd), the transition weight is independent of `a`. -/
theorem parityMarkovWeight_true_right (a c : Bool) :
    parityMarkovWeight a true c = if c then Real.sqrt 2 / 2 else 1 - Real.sqrt 2 / 2 := by
  cases a <;> cases c <;> simp

/-- Every transition weight `parityMarkovWeight a b c` is nonnegative. -/
theorem parityMarkovWeight_nonneg (a b c : Bool) : 0 ≤ parityMarkovWeight a b c := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 2 / 2 := div_nonneg sqrt_two_pos.le (by norm_num)
  have h1 : Real.sqrt 2 / 2 ≤ 1 := by linarith [sqrt_two_lt_two]
  cases a <;> cases b <;> cases c <;> simp <;> linarith

/-- Every transition weight `parityMarkovWeight a b c` is at most `1`. -/
theorem parityMarkovWeight_le_one (a b c : Bool) : parityMarkovWeight a b c ≤ 1 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 2 / 2 := div_nonneg sqrt_two_pos.le (by norm_num)
  have h1 : Real.sqrt 2 / 2 ≤ 1 := by linarith [sqrt_two_lt_two]
  cases a <;> cases b <;> cases c <;> simp <;> linarith

/-- Stochasticity of the transition kernel: for every `(a, b)`, the outgoing weights sum to `1`. -/
theorem parityMarkovWeight_sum_eq_one (a b : Bool) :
    parityMarkovWeight a b false + parityMarkovWeight a b true = 1 := by
  cases a <;> cases b <;>
    simp only [parityMarkovWeight_fff, parityMarkovWeight_fft, parityMarkovWeight_ftf,
      parityMarkovWeight_ftt, parityMarkovWeight_tff, parityMarkovWeight_tft,
      parityMarkovWeight_ttf, parityMarkovWeight_ttt] <;> ring

/-- One-step pushforward of a distribution `μ : Bool × Bool → ℝ` along `(a, b) ↦ (b, c)`. -/
noncomputable def parityMarkovStep (μ : Bool × Bool → ℝ) (p : Bool × Bool) : ℝ :=
  ∑ a : Bool, μ (a, p.1) * parityMarkovWeight a p.1 p.2

lemma parityMarkovStep_def (μ : Bool × Bool → ℝ) (p : Bool × Bool) :
    parityMarkovStep μ p = ∑ a : Bool, μ (a, p.1) * parityMarkovWeight a p.1 p.2 := rfl

@[simp, grind =]
theorem parityMarkovStep_apply (μ : Bool × Bool → ℝ) (b c : Bool) :
    parityMarkovStep μ (b, c) =
      μ (false, b) * parityMarkovWeight false b c + μ (true, b) * parityMarkovWeight true b c := by
  simp [parityMarkovStep_def, add_comm]

/-- `parityMarkovStep` preserves nonnegativity. -/
theorem parityMarkovStep_nonneg {μ : Bool × Bool → ℝ} (hμ : ∀ p, 0 ≤ μ p) (p : Bool × Bool) :
    0 ≤ parityMarkovStep μ p :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hμ _) (parityMarkovWeight_nonneg _ _ _)

/-- `parityMarkovStep` preserves total mass. -/
theorem parityMarkovStep_sum_eq {μ : Bool × Bool → ℝ} :
    (∑ p : Bool × Bool, parityMarkovStep μ p) = ∑ p : Bool × Bool, μ p := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, parityMarkovStep_apply,
    parityMarkovWeight_fff, parityMarkovWeight_fft, parityMarkovWeight_ftf, parityMarkovWeight_ftt,
    parityMarkovWeight_tff, parityMarkovWeight_tft, parityMarkovWeight_ttf, parityMarkovWeight_ttt]
  ring

/-- Markov distribution `parityMarkovDist k` on `Bool × Bool` at step `k` (representing
`(b_k, b_{k+1})` from uniform initial distribution `1 / 4` at `k = 0`). -/
noncomputable def parityMarkovDist : ℕ → Bool × Bool → ℝ
  | 0 => fun _ ↦ 1 / 4
  | k + 1 => parityMarkovStep (parityMarkovDist k)

@[simp, grind =]
theorem parityMarkovDist_zero (p : Bool × Bool) : parityMarkovDist 0 p = 1 / 4 := rfl

@[simp, grind =]
theorem parityMarkovDist_succ (k : ℕ) (p : Bool × Bool) :
    parityMarkovDist (k + 1) p = parityMarkovStep (parityMarkovDist k) p := rfl

/-- Every entry of `parityMarkovDist k` is nonnegative. -/
theorem parityMarkovDist_nonneg (k : ℕ) (p : Bool × Bool) : 0 ≤ parityMarkovDist k p := by
  induction k generalizing p with
  | zero => norm_num
  | succ k ih => exact parityMarkovStep_nonneg ih p

/-- `parityMarkovDist k` is a probability distribution on `Bool × Bool` for every `k : ℕ`. -/
theorem parityMarkovDist_sum_eq_one (k : ℕ) : ∑ p : Bool × Bool, parityMarkovDist k p = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [← ih]; exact parityMarkovStep_sum_eq

/-- Markov model odd probability `p_r` at iteration index `r : ℕ`, with `p_0 = p_1 = 1 / 2` and
`p_r = parityMarkovDist (r - 1) (false, true) + parityMarkovDist (r - 1) (true, true)` for
`r ≥ 1` (matching `sq2(r + 1)`). -/
noncomputable def parityModelOddProb (r : ℕ) : ℝ :=
  if r = 0 then 1 / 2
  else parityMarkovDist (r - 1) (false, true) + parityMarkovDist (r - 1) (true, true)

lemma parityModelOddProb_def (r : ℕ) :
    parityModelOddProb r =
      if r = 0 then 1 / 2
      else parityMarkovDist (r - 1) (false, true) + parityMarkovDist (r - 1) (true, true) := rfl

@[simp, grind =]
theorem parityModelOddProb_zero : parityModelOddProb 0 = 1 / 2 := rfl

@[simp, grind =]
theorem parityModelOddProb_succ (k : ℕ) :
    parityModelOddProb (k + 1) =
      parityMarkovDist k (false, true) + parityMarkovDist k (true, true) := rfl

/-- `parityModelOddProb r ∈ [0, 1]` for all `r : ℕ`. -/
theorem parityModelOddProb_nonneg (r : ℕ) : 0 ≤ parityModelOddProb r := by
  rcases r with _ | k
  · norm_num
  · exact add_nonneg (parityMarkovDist_nonneg k _) (parityMarkovDist_nonneg k _)

/-- `parityModelOddProb r ≤ 1` for all `r : ℕ`. -/
theorem parityModelOddProb_le_one (r : ℕ) : parityModelOddProb r ≤ 1 := by
  rcases r with _ | k
  · norm_num
  · have hsum := parityMarkovDist_sum_eq_one k
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
    rw [parityModelOddProb_succ]
    linarith [parityMarkovDist_nonneg k (false, false), parityMarkovDist_nonneg k (true, false)]

/-- Exact path weight of a length-`n` parity word `w : Fin n → Bool` matching Sage `sq2(n)`. -/
noncomputable def parityMarkovWordWeight {n : ℕ} (w : Fin n → Bool) : ℝ :=
  if h : 2 ≤ n then
    (1 / 4 : ℝ) * ∏ j : Fin (n - 2),
      parityMarkovWeight (w ⟨j.1, by omega⟩) (w ⟨j.1 + 1, by omega⟩) (w ⟨j.1 + 2, by omega⟩)
  else if n = 1 then 1 / 2 else 1

lemma parityMarkovWordWeight_def {n : ℕ} (w : Fin n → Bool) :
    parityMarkovWordWeight w =
      if h : 2 ≤ n then
        (1 / 4 : ℝ) * ∏ j : Fin (n - 2),
          parityMarkovWeight (w ⟨j.1, by omega⟩) (w ⟨j.1 + 1, by omega⟩) (w ⟨j.1 + 2, by omega⟩)
      else if n = 1 then 1 / 2 else 1 := rfl

theorem parityMarkovWordWeight_of_two_le {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Bool) :
    parityMarkovWordWeight w =
      (1 / 4 : ℝ) * ∏ j : Fin (n - 2),
        parityMarkovWeight (w ⟨j.1, by omega⟩) (w ⟨j.1 + 1, by omega⟩) (w ⟨j.1 + 2, by omega⟩) := by
  simp [parityMarkovWordWeight_def, hn]

private def snocBoolEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p i := if h : i.1 < n then p.1 ⟨i.1, h⟩ else p.2
  invFun w := (fun i ↦ w i.castSucc, w ⟨n, Nat.lt_succ_self n⟩)
  left_inv p := by ext i <;> simp [Fin.castSucc]
  right_inv w := by
    ext i; dsimp only
    split_ifs with hlt
    · exact congrArg w (Fin.ext rfl)
    · have hi : i.1 = n := by omega
      exact congrArg w (Fin.ext hi.symm)

@[simp]
private lemma snocBoolEquiv_lt {n : ℕ} (w' : Fin n → Bool) (c : Bool) {m : ℕ} (hm : m < n) :
    snocBoolEquiv n (w', c) ⟨m, by omega⟩ = w' ⟨m, hm⟩ := by
  simp only [snocBoolEquiv, Equiv.coe_fn_mk, hm, ↓reduceDIte]

@[simp]
private lemma snocBoolEquiv_last {n : ℕ} (w' : Fin n → Bool) (c : Bool) :
    snocBoolEquiv n (w', c) ⟨n, Nat.lt_succ_self n⟩ = c := by
  simp only [snocBoolEquiv, Equiv.coe_fn_mk]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl n)

private lemma prod_fin_succ_cast {n : ℕ} (hn : 2 ≤ n) (f : Fin (n + 1 - 2) → ℝ) :
    (∏ j : Fin (n + 1 - 2), f j) =
      (∏ j : Fin (n - 2), f ⟨j.1, by omega⟩) * f ⟨n - 2, by omega⟩ := by
  let e : Fin ((n - 2) + 1) ≃ Fin (n + 1 - 2) := finCongr (by omega)
  rw [← Fintype.prod_equiv e (fun j ↦ f (e j)) f (fun _ ↦ rfl), Fin.prod_univ_castSucc]
  congr 1

private lemma parityMarkovWordWeight_snoc {n : ℕ} (hn : 2 ≤ n) (w' : Fin n → Bool) (c : Bool) :
    parityMarkovWordWeight (snocBoolEquiv n (w', c)) =
      parityMarkovWordWeight w' *
        parityMarkovWeight (w' ⟨n - 2, by omega⟩) (w' ⟨n - 1, by omega⟩) c := by
  rw [parityMarkovWordWeight_of_two_le (by omega), parityMarkovWordWeight_of_two_le hn,
    prod_fin_succ_cast hn]
  have hsub :
      (∏ j : Fin (n - 2),
        parityMarkovWeight (snocBoolEquiv n (w', c) ⟨j.1, by omega⟩)
          (snocBoolEquiv n (w', c) ⟨j.1 + 1, by omega⟩)
          (snocBoolEquiv n (w', c) ⟨j.1 + 2, by omega⟩)) =
      (∏ j : Fin (n - 2),
        parityMarkovWeight (w' ⟨j.1, by omega⟩) (w' ⟨j.1 + 1, by omega⟩)
          (w' ⟨j.1 + 2, by omega⟩)) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [snocBoolEquiv_lt w' c (by omega), snocBoolEquiv_lt w' c (by omega),
        snocBoolEquiv_lt w' c (by omega)]
  have h1 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have h2 : (⟨n - 2 + 2, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hsub, snocBoolEquiv_lt w' c (by omega), snocBoolEquiv_lt w' c (by omega), h1, h2,
    snocBoolEquiv_last]
  ring

private lemma sum_wordWeight_pair_eq_dist :
    ∀ k : ℕ, ∀ a b : Bool,
      (∑ w : Fin (k + 2) → Bool,
        if w ⟨k, by omega⟩ = a ∧ w ⟨k + 1, by omega⟩ = b
        then parityMarkovWordWeight w else 0) = parityMarkovDist k (a, b)
  | 0, a, b => by
    let w₀ : Fin 2 → Bool := fun i ↦ if i.1 = 0 then a else b
    have huniq :
        (∑ w : Fin 2 → Bool,
          if w ⟨0, by omega⟩ = a ∧ w ⟨1, by omega⟩ = b
          then parityMarkovWordWeight w else 0) = (1 / 4 : ℝ) := by
      rw [Finset.sum_eq_single w₀]
      · simp [w₀, parityMarkovWordWeight_of_two_le le_rfl]
      · intro w _ hne; rw [ite_eq_right_iff]
        intro ⟨h0, h1⟩; exfalso; apply hne; ext i; fin_cases i <;> assumption
      · intro hmem; exact absurd (Finset.mem_univ w₀) hmem
    simpa [parityMarkovDist_zero] using huniq
  | k + 1, b, c => by
    rw [← Fintype.sum_equiv (snocBoolEquiv (k + 2)) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hrewrite :
        (∑ w' : Fin (k + 2) → Bool, ∑ c' : Bool,
          if snocBoolEquiv (k + 2) (w', c') ⟨k + 1, by omega⟩ = b ∧
              snocBoolEquiv (k + 2) (w', c') ⟨k + 1 + 1, by omega⟩ = c
          then parityMarkovWordWeight (snocBoolEquiv (k + 2) (w', c')) else 0) =
        ∑ w' : Fin (k + 2) → Bool, if w' ⟨k + 1, by omega⟩ = b then parityMarkovWordWeight w' *
          parityMarkovWeight (w' ⟨k, by omega⟩) (w' ⟨k + 1, by omega⟩) c else 0 := by
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [Fintype.sum_bool]
      have hl1 : ∀ c' : Bool,
          snocBoolEquiv (k + 2) (w', c') ⟨k + 1, by omega⟩ = w' ⟨k + 1, by omega⟩ := fun c' ↦
        snocBoolEquiv_lt w' c' (by omega)
      have hl2 : ∀ c' : Bool,
          snocBoolEquiv (k + 2) (w', c') ⟨k + 1 + 1, by omega⟩ = c' := fun c' ↦
        snocBoolEquiv_last w' c'
      simp only [hl1, hl2]
      cases c <;> by_cases hb : w' ⟨k + 1, by omega⟩ = b <;>
        simp [hb, parityMarkovWordWeight_snoc (n := k + 2) (by omega)]
    have hsplit :
        (∑ w' : Fin (k + 2) → Bool, if w' ⟨k + 1, by omega⟩ = b then parityMarkovWordWeight w' *
          parityMarkovWeight (w' ⟨k, by omega⟩) (w' ⟨k + 1, by omega⟩) c else 0) =
        ∑ a₀ : Bool, (∑ w' : Fin (k + 2) → Bool,
          if w' ⟨k, by omega⟩ = a₀ ∧ w' ⟨k + 1, by omega⟩ = b
          then parityMarkovWordWeight w' else 0) * parityMarkovWeight a₀ b c := by
      rw [Fintype.sum_bool]
      simp only [Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w' _ ↦ by
        cases h0 : w' ⟨k, by omega⟩ <;> by_cases h1 : w' ⟨k + 1, by omega⟩ = b <;> simp [h1]
    rw [hrewrite, hsplit, Fintype.sum_bool, sum_wordWeight_pair_eq_dist k false b,
      sum_wordWeight_pair_eq_dist k true b, parityMarkovDist_succ, parityMarkovStep_apply, add_comm]

/-- **Exact Equivalence with Sage `sq2(n)`**: for every word length `n ≥ 2`, the sum of
`parityMarkovWordWeight w` over words `w : Fin n → Bool` ending in `true` (odd) equals
`parityModelOddProb (n - 1)`. -/
theorem sum_parityMarkovWordWeight_odd_eq {n : ℕ} (hn : 2 ≤ n) :
    (∑ w : Fin n → Bool,
      if w ⟨n - 1, by omega⟩ = true then parityMarkovWordWeight w else 0) =
      parityModelOddProb (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [show k + 2 - 1 = k + 1 by omega, parityModelOddProb_succ]
  rw [← sum_wordWeight_pair_eq_dist k false true, ← sum_wordWeight_pair_eq_dist k true true,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by
    cases h0 : w ⟨k, by omega⟩ <;> by_cases h1 : w ⟨k + 1, by omega⟩ = true <;> simp [h1]

/-- Total weight of all `2 ^ n` parity words equals `1`. -/
theorem sum_parityMarkovWordWeight_eq_one (n : ℕ) :
    ∑ w : Fin n → Bool, parityMarkovWordWeight w = 1 := by
  rcases lt_or_ge n 2 with hlt | hn
  · interval_cases n <;> simp [parityMarkovWordWeight_def]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hsum : (∑ w : Fin (k + 2) → Bool, parityMarkovWordWeight w) =
        ∑ p : Bool × Bool, ∑ w : Fin (k + 2) → Bool,
          if w ⟨k, by omega⟩ = p.1 ∧ w ⟨k + 1, by omega⟩ = p.2
          then parityMarkovWordWeight w else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦ by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        cases h0 : w ⟨k, by omega⟩ <;> cases h1 : w ⟨k + 1, by omega⟩ <;> simp
    simp_rw [hsum, sum_wordWeight_pair_eq_dist]
    exact parityMarkovDist_sum_eq_one k

/-- **Exact Second-Order Recurrence** for `parityModelOddProb r` (`r ≥ 2`):
`p_{r+1} = 1/2 + ((√2 - 1)/2) p_r - ((2 - √2)/4) p_{r-1}`. -/
theorem parityModelOddProb_recurrence {r : ℕ} (hr : 2 ≤ r) :
    parityModelOddProb (r + 1) =
      1 / 2 + ((Real.sqrt 2 - 1) / 2) * parityModelOddProb r -
        ((2 - Real.sqrt 2) / 4) * parityModelOddProb (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega]
  have hsum := parityMarkovDist_sum_eq_one (k + 1)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
  simp only [parityModelOddProb_succ, parityMarkovDist_succ, parityMarkovStep_apply,
    parityMarkovWeight_fff, parityMarkovWeight_fft, parityMarkovWeight_ftf, parityMarkovWeight_ftt,
    parityMarkovWeight_tff, parityMarkovWeight_tft, parityMarkovWeight_ttf,
    parityMarkovWeight_ttt] at hsum ⊢
  nlinarith [sqrt_two_mul_self]

/-- Evaluation map from `ℤ × ℤ` scaled by `2 ^ m` into `ℝ`: `(a + b √2) / 2 ^ m`. -/
noncomputable def sqrtTwoEvalZ (m : ℕ) (x : ℤ × ℤ) : ℝ :=
  ((x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ m

lemma sqrtTwoEvalZ_def (m : ℕ) (x : ℤ × ℤ) :
    sqrtTwoEvalZ m x = ((x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ m := rfl

/-- Exact dyadic integer representation `(p₀₀, p₀₁, p₁₀, p₁₁)` of `2^(k+2) * parityMarkovDist k`. -/
def parityDistZ : ℕ → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (1, 0), (1, 0), (1, 0))
  | k + 1 =>
    let d := parityDistZ k
    let p00 := d.1; let p01 := d.2.1; let p10 := d.2.2.1; let p11 := d.2.2.2
    let pOdd : ℤ × ℤ := (p01.1 + p11.1, p01.2 + p11.2)
    ((p00.1 + 2 * p10.1, p00.2 + 2 * p10.2), p00,
      (2 * pOdd.1 - 2 * pOdd.2, 2 * pOdd.2 - pOdd.1), (2 * pOdd.2, pOdd.1))

/-- Exact dyadic integer representation `(a, b)` of `2^(r+1) * parityModelOddProb r` (`r ≥ 1`),
and `(1, 0)` (over `2^1`) at `r = 0`. -/
def parityOddProbZ : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => let d := parityDistZ k; (d.2.1.1 + d.2.2.2.1, d.2.1.2 + d.2.2.2.2)

private lemma parityMarkovDist_eq_sqrtTwoEvalZ (k : ℕ) :
    let d := parityDistZ k
    parityMarkovDist k (false, false) = sqrtTwoEvalZ (k + 2) d.1 ∧
      parityMarkovDist k (false, true) = sqrtTwoEvalZ (k + 2) d.2.1 ∧
      parityMarkovDist k (true, false) = sqrtTwoEvalZ (k + 2) d.2.2.1 ∧
      parityMarkovDist k (true, true) = sqrtTwoEvalZ (k + 2) d.2.2.2 := by
  induction k with
  | zero => simp [parityDistZ, sqrtTwoEvalZ_def]; norm_num
  | succ k ih =>
    rcases ih with ⟨h00, h01, h10, h11⟩
    simp only [parityDistZ, parityMarkovDist_succ, parityMarkovStep_apply,
      parityMarkovWeight_fff, parityMarkovWeight_fft, parityMarkovWeight_ftf,
      parityMarkovWeight_ftt, parityMarkovWeight_tff, parityMarkovWeight_tft,
      parityMarkovWeight_ttf, parityMarkovWeight_ttt]
    rw [h00, h01, h10, h11]
    simp only [sqrtTwoEvalZ_def, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    have hpow : (2 : ℝ) ^ (k + 1 + 2) = 2 * (2 : ℝ) ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    have hne : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
    let b1 : ℝ := ((parityDistZ k).2.1.2 : ℝ)
    let b2 : ℝ := ((parityDistZ k).2.2.2.2 : ℝ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpow]; field_simp [hne]; ring
    · rw [hpow]; field_simp [hne]; ring
    · rw [hpow]; field_simp [hne]; linear_combination -(b1 + b2) * sqrt_two_mul_self
    · rw [hpow]; field_simp [hne]; linear_combination (b1 + b2) * sqrt_two_mul_self

/-- Exact identification of `parityModelOddProb r` with `sqrtTwoEvalZ (r + 1) (parityOddProbZ r)`.
-/
theorem parityModelOddProb_eq_sqrtTwoEvalZ (r : ℕ) :
    parityModelOddProb r = sqrtTwoEvalZ (r + 1) (parityOddProbZ r) := by
  rcases r with _ | k
  · simp [parityOddProbZ, sqrtTwoEvalZ_def]
  · have h := parityMarkovDist_eq_sqrtTwoEvalZ k
    simp only [parityModelOddProb_succ, parityOddProbZ]
    rw [h.2.1, h.2.2.2]
    simp only [sqrtTwoEvalZ_def, Int.cast_add]; ring

/-- Exact 23-entry `ℤ × ℤ` numerator table (over `2^(j+3)`) matching Sage `sq2(3)..sq2(25)`. -/
def appendixParityTableZ : List (ℤ × ℤ) :=
  [ (1, 2), (7, 1), (13, 3), (13, 15), (61, 5), (81, 39), (141, 93), (473, 51), (557, 377),
    (1401, 551), (3437, 653), (4361, 3083), (12621, 3409), (24409, 7407), (37517, 22805),
    (105161, 24307), (176173, 72761), (331929, 159959), (829741, 202621), (1328713, 639131),
    (2889613, 1114081), (6347993, 1825983), (10530125, 5183461) ]

private lemma parityOddProbZ_table_check :
    ∀ j : Fin 23, parityOddProbZ (j.1 + 2) = appendixParityTableZ[j.1] := by
  decide

/-- Verification of all 23 Appendix entries `sq2(3)..sq2(25)` (`r = 2..24`) in `ℚ(√2)`. -/
theorem parityOddProbZ_table_exact (j : Fin 23) :
    parityModelOddProb (j.1 + 2) = sqrtTwoEvalZ (j.1 + 3) (appendixParityTableZ[j.1]) := by
  rw [parityModelOddProb_eq_sqrtTwoEvalZ, parityOddProbZ_table_check j]

/-- Exact value at `r = 1`: `parityModelOddProb 1 = 1 / 2`. -/
theorem parityModelOddProb_one : parityModelOddProb 1 = 1 / 2 := by
  rw [parityModelOddProb_eq_sqrtTwoEvalZ, show parityOddProbZ 1 = (2, 0) by decide,
    sqrtTwoEvalZ_def]
  norm_num

/-- Exact value at `r = 2` (`sq2(3)`): `parityModelOddProb 2 = (2 √2 + 1) / 8`. -/
theorem parityModelOddProb_two : parityModelOddProb 2 = (2 * Real.sqrt 2 + 1) / 8 :=
  (parityOddProbZ_table_exact 0).trans (by simp [appendixParityTableZ, sqrtTwoEvalZ_def]; ring)

/-- Exact value at `r = 3` (`sq2(4)`): `parityModelOddProb 3 = (√2 + 7) / 16`. -/
theorem parityModelOddProb_three : parityModelOddProb 3 = (Real.sqrt 2 + 7) / 16 :=
  (parityOddProbZ_table_exact 1).trans (by simp [appendixParityTableZ, sqrtTwoEvalZ_def]; ring)

/-- Exact value at `r = 4` (`sq2(5)`): `parityModelOddProb 4 = 3 / 32 * √2 + 13 / 32`. -/
theorem parityModelOddProb_four : parityModelOddProb 4 = 3 / 32 * Real.sqrt 2 + 13 / 32 :=
  (parityOddProbZ_table_exact 2).trans (by simp [appendixParityTableZ, sqrtTwoEvalZ_def]; ring)

/-- Exact value at `r = 5` (`sq2(6)`): `parityModelOddProb 5 = 15 / 64 * √2 + 13 / 64`. -/
theorem parityModelOddProb_five : parityModelOddProb 5 = 15 / 64 * Real.sqrt 2 + 13 / 64 :=
  (parityOddProbZ_table_exact 3).trans (by simp [appendixParityTableZ, sqrtTwoEvalZ_def]; ring)

/-- Exact value at `r = 24` (`sq2(25)`):
`parityModelOddProb 24 = (5183461 / 33554432) * √2 + 10530125 / 33554432`. -/
theorem parityModelOddProb_24 :
    parityModelOddProb 24 =
      (5183461 / 33554432 : ℝ) * Real.sqrt 2 + (10530125 / 33554432 : ℝ) :=
  (parityOddProbZ_table_exact 22).trans (by simp [appendixParityTableZ, sqrtTwoEvalZ_def]; ring)

/-- Limiting odd parity probability `(8 + 3 √2) / 23` conjectured in Section 4. -/
noncomputable def parityModelOddLimit : ℝ := (8 + 3 * Real.sqrt 2) / 23

lemma parityModelOddLimit_def : parityModelOddLimit = (8 + 3 * Real.sqrt 2) / 23 := rfl

/-- Exact stationary 4-state distribution of `parityMarkovStep` on `Bool × Bool`. -/
noncomputable def stationaryParityDist (p : Bool × Bool) : ℝ :=
  match p with
  | (false, false) => (10 - 2 * Real.sqrt 2) / 23
  | (false, true) => (5 - Real.sqrt 2) / 23
  | (true, false) => (5 - Real.sqrt 2) / 23
  | (true, true) => (3 + 4 * Real.sqrt 2) / 23

lemma stationaryParityDist_def (p : Bool × Bool) :
    stationaryParityDist p =
      match p with
      | (false, false) => (10 - 2 * Real.sqrt 2) / 23
      | (false, true) => (5 - Real.sqrt 2) / 23
      | (true, false) => (5 - Real.sqrt 2) / 23
      | (true, true) => (3 + 4 * Real.sqrt 2) / 23 := rfl

/-- Every entry of `stationaryParityDist` is strictly positive (hence nonnegative). -/
theorem stationaryParityDist_pos (p : Bool × Bool) : 0 < stationaryParityDist p := by
  have hlo := sqrt_two_pos; have hhi := sqrt_two_lt_two
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> simp [stationaryParityDist_def] <;> linarith

/-- Nonnegativity of `stationaryParityDist`. -/
theorem stationaryParityDist_nonneg (p : Bool × Bool) : 0 ≤ stationaryParityDist p :=
  (stationaryParityDist_pos p).le

/-- Total mass of `stationaryParityDist` is `1`. -/
theorem stationaryParityDist_sum_eq_one : ∑ p : Bool × Bool, stationaryParityDist p = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, stationaryParityDist_def]; ring

/-- The odd-bit marginal of `stationaryParityDist` equals `parityModelOddLimit = (8 + 3 √2) / 23`.
-/
theorem stationaryParityDist_odd_sum_eq :
    stationaryParityDist (false, true) + stationaryParityDist (true, true) =
      parityModelOddLimit := by
  simp only [stationaryParityDist_def, parityModelOddLimit_def]; ring

/-- `stationaryParityDist` is stationary under `parityMarkovStep`. -/
theorem parityMarkovStep_stationaryParityDist (p : Bool × Bool) :
    parityMarkovStep stationaryParityDist p = stationaryParityDist p := by
  rcases p with ⟨b, c⟩
  cases b <;> cases c <;>
    simp only [parityMarkovStep_apply, stationaryParityDist_def, parityMarkovWeight_fff,
      parityMarkovWeight_fft, parityMarkovWeight_ftf, parityMarkovWeight_ftt,
      parityMarkovWeight_tff, parityMarkovWeight_tft, parityMarkovWeight_ttf,
      parityMarkovWeight_ttt] <;> nlinarith [sqrt_two_sq]

/-- Uniqueness of the stationary probability distribution of `parityMarkovStep`. -/
theorem eq_stationaryParityDist_of_fixed {μ : Bool × Bool → ℝ}
    (hstep : ∀ p, parityMarkovStep μ p = μ p) (hsum : ∑ p : Bool × Bool, μ p = 1) :
    μ = stationaryParityDist := by
  have h00 := hstep (false, false); have h01 := hstep (false, true)
  have h10 := hstep (true, false); have h11 := hstep (true, true)
  simp only [parityMarkovStep_apply, parityMarkovWeight_fff, parityMarkovWeight_fft,
    parityMarkovWeight_ftf, parityMarkovWeight_ftt, parityMarkovWeight_tff,
    parityMarkovWeight_tft, parityMarkovWeight_ttf, parityMarkovWeight_ttt] at h00 h01 h10 h11
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
  have hne : (8 - 3 * Real.sqrt 2) ≠ 0 := by linarith [sqrt_two_lt_two]
  have hp_val : μ (false, true) + μ (true, true) = (8 + 3 * Real.sqrt 2) / 23 := by
    have hp_eq : (μ (false, true) + μ (true, true)) * (8 - 3 * Real.sqrt 2) = 2 := by linarith
    have hmul : (8 + 3 * Real.sqrt 2) * (8 - 3 * Real.sqrt 2) = 46 := by nlinarith [sqrt_two_sq]
    exact mul_right_cancel₀ hne (by linarith)
  have h10' : μ (true, false) = (μ (false, true) + μ (true, true)) * (1 - Real.sqrt 2 / 2) := by
    linarith
  have h11' : μ (true, true) = (μ (false, true) + μ (true, true)) * (Real.sqrt 2 / 2) := by
    linarith
  rw [hp_val] at h10' h11'
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp only [stationaryParityDist_def] <;> nlinarith [sqrt_two_sq]

private lemma parityModelOddProb_err_step {r : ℕ} (hr : 2 ≤ r) :
    |parityModelOddProb (r + 1) - parityModelOddLimit| ≤
      (1 / 2 : ℝ) *
        max |parityModelOddProb r - parityModelOddLimit|
            |parityModelOddProb (r - 1) - parityModelOddLimit| := by
  let L := parityModelOddLimit
  have hc1 : 0 ≤ (Real.sqrt 2 - 1) / 2 := by linarith [one_lt_sqrt_two]
  have hc2 : 0 ≤ (2 - Real.sqrt 2) / 4 := by linarith [sqrt_two_lt_two]
  have hfix : L = 1 / 2 + ((Real.sqrt 2 - 1) / 2) * L - ((2 - Real.sqrt 2) / 4) * L := by
    dsimp only [L]; rw [parityModelOddLimit_def]; nlinarith [sqrt_two_sq]
  have hdiff : parityModelOddProb (r + 1) - L =
      ((Real.sqrt 2 - 1) / 2) * (parityModelOddProb r - L) -
        ((2 - Real.sqrt 2) / 4) * (parityModelOddProb (r - 1) - L) := by
    linarith [parityModelOddProb_recurrence hr, hfix]
  have htri : |parityModelOddProb (r + 1) - L| ≤
      ((Real.sqrt 2 - 1) / 2) * |parityModelOddProb r - L| +
        ((2 - Real.sqrt 2) / 4) * |parityModelOddProb (r - 1) - L| := by
    rw [hdiff]; refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2]
  have h1 := mul_le_mul_of_nonneg_left
    (le_max_left |parityModelOddProb r - L| |parityModelOddProb (r - 1) - L|) hc1
  have h2 := mul_le_mul_of_nonneg_left
    (le_max_right |parityModelOddProb r - L| |parityModelOddProb (r - 1) - L|) hc2
  have hcsum : (Real.sqrt 2 - 1) / 2 + (2 - Real.sqrt 2) / 4 ≤ 1 / 2 := by
    linarith [sqrt_two_lt_two]
  have hnn : 0 ≤ max |parityModelOddProb r - L| |parityModelOddProb (r - 1) - L| :=
    le_max_of_le_left (abs_nonneg _)
  exact htri.trans (by nlinarith)

/-- **Unconditional Markov Limit Convergence**: under standard Lean axioms,
`parityModelOddProb r → (8 + 3 √2) / 23` as `r → ∞`. -/
theorem tendsto_parityModelOddProb :
    Filter.Tendsto parityModelOddProb Filter.atTop (nhds parityModelOddLimit) := by
  let L := parityModelOddLimit
  let e : ℕ → ℝ := fun r ↦ |parityModelOddProb r - L|
  let M : ℕ → ℝ := fun k ↦ max (e (2 * k + 1)) (e (2 * k + 2))
  have hM_step : ∀ k : ℕ, M (k + 1) ≤ (1 / 2 : ℝ) * M k := fun k ↦ by
    have h3 : e (2 * (k + 1) + 1) ≤ (1 / 2 : ℝ) * M k := by
      simpa [e, M, max_comm, Nat.mul_add, Nat.add_assoc] using
        parityModelOddProb_err_step (r := 2 * k + 2) (by omega)
    have hM_nn : 0 ≤ M k := le_max_of_le_left (abs_nonneg _)
    have hmax_le : max (e (2 * k + 3)) (e (2 * k + 2)) ≤ M k :=
      max_le (h3.trans (by linarith)) (le_max_right _ _)
    have hstep : e (2 * (k + 1) + 2) ≤ (1 / 2 : ℝ) * max (e (2 * k + 3)) (e (2 * k + 2)) := by
      simpa [e, Nat.mul_add, Nat.add_assoc] using
        parityModelOddProb_err_step (r := 2 * k + 3) (by omega)
    exact max_le h3 (hstep.trans (mul_le_mul_of_nonneg_left hmax_le (by norm_num)))
  have hM_bound : ∀ k : ℕ, M k ≤ (1 / 2 : ℝ) ^ k * M 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc M (k + 1) ≤ (1 / 2 : ℝ) * M k := hM_step k
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * M 0) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * M 0 := by rw [pow_succ']; ring
  have he_bound : ∀ r : ℕ, 1 ≤ r → e r ≤ (1 / 2 : ℝ) ^ ((r - 1) / 2) * M 0 := fun r hr ↦ by
    set k := (r - 1) / 2
    have hrem : r = 2 * k + 1 ∨ r = 2 * k + 2 := by omega
    have hle : e r ≤ M k := by
      rcases hrem with hr1 | hr2
      · rw [hr1]; exact le_max_left _ _
      · rw [hr2]; exact le_max_right _ _
    exact hle.trans (hM_bound k)
  have htend_pow : Filter.Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) ^ ((r - 1) / 2) * M 0)
      Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun r : ℕ ↦ (r - 1) / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B + 1, fun r hr ↦ by omega⟩
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp hdiv).mul_const (M 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_pow
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  simpa [Real.norm_eq_abs, e, L] using he_bound r hr

/-- Full 4-state Markov distribution convergence: `parityMarkovDist k p → stationaryParityDist p`
for every `(a, b) : Bool × Bool`. -/
theorem tendsto_parityMarkovDist (p : Bool × Bool) :
    Filter.Tendsto (fun k ↦ parityMarkovDist k p) Filter.atTop
      (nhds (stationaryParityDist p)) := by
  have hodd := tendsto_parityModelOddProb.comp (tendsto_add_atTop_nat 1)
  have h10 : Filter.Tendsto (fun k ↦ parityMarkovDist k (true, false)) Filter.atTop
      (nhds (stationaryParityDist (true, false))) := (tendsto_add_atTop_iff_nat 1).mp <| by
    have heq : (fun k ↦ parityMarkovDist (k + 1) (true, false)) =
        fun k ↦ parityModelOddProb (k + 1) * (1 - Real.sqrt 2 / 2) := by
      ext k; simp [parityMarkovWeight_ftf, parityMarkovWeight_ttf]; ring
    rw [heq, show stationaryParityDist (true, false) = parityModelOddLimit * (1 - Real.sqrt 2 / 2)
      by simp only [parityModelOddLimit_def, stationaryParityDist_def]; nlinarith [sqrt_two_sq]]
    exact hodd.mul_const _
  have h11 : Filter.Tendsto (fun k ↦ parityMarkovDist k (true, true)) Filter.atTop
      (nhds (stationaryParityDist (true, true))) := (tendsto_add_atTop_iff_nat 1).mp <| by
    have heq : (fun k ↦ parityMarkovDist (k + 1) (true, true)) =
        fun k ↦ parityModelOddProb (k + 1) * (Real.sqrt 2 / 2) := by
      ext k; simp [parityMarkovWeight_ftt, parityMarkovWeight_ttt]; ring
    rw [heq, show stationaryParityDist (true, true) = parityModelOddLimit * (Real.sqrt 2 / 2) by
      simp only [parityModelOddLimit_def, stationaryParityDist_def]; nlinarith [sqrt_two_sq]]
    exact hodd.mul_const _
  have h00 : Filter.Tendsto (fun k ↦ parityMarkovDist k (false, false)) Filter.atTop
      (nhds (stationaryParityDist (false, false))) := by
    have heq : (fun k ↦ parityMarkovDist k (false, false)) =
        fun k ↦ 1 - parityModelOddProb (k + 1) - parityMarkovDist k (true, false) := by
      ext k; have hsum := parityMarkovDist_sum_eq_one k
      simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
      simp only [parityModelOddProb_succ]; linarith
    rw [heq, show stationaryParityDist (false, false) =
        1 - parityModelOddLimit - stationaryParityDist (true, false) by
      simp only [parityModelOddLimit_def, stationaryParityDist_def]; ring]
    exact (tendsto_const_nhds.sub hodd).sub h10
  have h01 : Filter.Tendsto (fun k ↦ parityMarkovDist k (false, true)) Filter.atTop
      (nhds (stationaryParityDist (false, true))) := (tendsto_add_atTop_iff_nat 1).mp <| by
    have heq : (fun k ↦ parityMarkovDist (k + 1) (false, true)) =
        fun k ↦ parityMarkovDist k (false, false) * (1 / 2) := by
      ext k; simp [parityMarkovWeight_fft, parityMarkovWeight_tft]
    rw [heq, show stationaryParityDist (false, true) = stationaryParityDist (false, false) * (1 / 2)
      by simp only [stationaryParityDist_def]; ring]
    exact h00.mul_const _
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> assumption

/-- Limiting even parity probability `α = 1 - (8 + 3 √2) / 23`. -/
noncomputable def parityModelEvenLimit : ℝ := 1 - parityModelOddLimit

lemma parityModelEvenLimit_def : parityModelEvenLimit = 1 - parityModelOddLimit := rfl

/-- Closed form `α = (15 - 3 √2) / 23`. -/
theorem parityModelEvenLimit_eq : parityModelEvenLimit = (15 - 3 * Real.sqrt 2) / 23 := by
  rw [parityModelEvenLimit_def, parityModelOddLimit_def]; ring

/-- `parityModelEvenLimit < 1 / 2`, placing the Markov heuristic in the exponential growth
regime (`6 √2 > 7`). -/
theorem parityModelEvenLimit_lt_one_half : parityModelEvenLimit < 1 / 2 := by
  rw [parityModelEvenLimit_eq]
  have h7 : (7 : ℝ) < 6 * Real.sqrt 2 := by
    have hsq : (7 : ℝ) ^ 2 < (6 * Real.sqrt 2) ^ 2 := by rw [mul_pow, sqrt_two_sq]; norm_num
    nlinarith [sqrt_two_pos]
  linarith

/-- Concrete decimal brackets for `parityModelOddLimit` (`≈ 0.5322887`) and
`parityModelEvenLimit` (`≈ 0.4677113`). -/
theorem parityModelLimits_bounds :
    (53228 / 100000 : ℝ) < parityModelOddLimit ∧ parityModelOddLimit < 53229 / 100000 ∧
      (46771 / 100000 : ℝ) < parityModelEvenLimit ∧ parityModelEvenLimit < 46772 / 100000 := by
  have hlo : (141421 : ℝ) / 100000 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < (141422 : ℝ) / 100000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [parityModelOddLimit_def, parityModelEvenLimit_eq]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Heuristic exponential growth factor `δ = √2 / 2 ^ α` with `α = parityModelEvenLimit`. -/
noncomputable def heuristicGrowthRate : ℝ :=
  Real.sqrt 2 / (2 : ℝ) ^ parityModelEvenLimit

lemma heuristicGrowthRate_def :
    heuristicGrowthRate = Real.sqrt 2 / (2 : ℝ) ^ parityModelEvenLimit := rfl

/-- Exact algebraic equivalences `δ = √2 ^ (1 - 2α) = 2 ^ (1/2 - α) = 2 ^ ((6 √2 - 7) / 46)`. -/
theorem heuristicGrowthRate_eq :
    heuristicGrowthRate = Real.sqrt 2 ^ (1 - 2 * parityModelEvenLimit) ∧
      heuristicGrowthRate = (2 : ℝ) ^ (1 / 2 - parityModelEvenLimit) ∧
      heuristicGrowthRate = (2 : ℝ) ^ ((6 * Real.sqrt 2 - 7) / 46) := by
  have h1 : heuristicGrowthRate = (2 : ℝ) ^ (1 / 2 - parityModelEvenLimit) := by
    rw [heuristicGrowthRate_def, Real.sqrt_eq_rpow 2, Real.rpow_sub (by norm_num)]
  have h2 : heuristicGrowthRate = Real.sqrt 2 ^ (1 - 2 * parityModelEvenLimit) :=
    h1.trans (sqrt_two_rpow_growth_identity parityModelEvenLimit).1.symm
  have h3 : heuristicGrowthRate = (2 : ℝ) ^ ((6 * Real.sqrt 2 - 7) / 46) := by
    rw [h1, parityModelEvenLimit_eq]; congr 1; ring
  exact ⟨h2, h1, h3⟩

/-- `1 < heuristicGrowthRate` unconditionally, matching `δ ≈ 1.022633`. -/
theorem one_lt_heuristicGrowthRate : 1 < heuristicGrowthRate := by
  rw [heuristicGrowthRate_eq.1, one_lt_sqrt_two_rpow_iff]
  exact parityModelEvenLimit_lt_one_half

end ParityMarkovModel

/-! ### 3. Perturbed Cubic-Quintic Duffing IVP Driven by `sqrtTwoCollatzMap` -/

section CollatzForcedDuffing

/-- Piecewise-constant continuous-time forcing signal induced by iterates of `sqrtTwoCollatzMap`:
`collatzForcingStep n₀ t = sqrtTwoCollatzMap^[⌊t⌋₊] n₀`. -/
noncomputable def collatzForcingStep (n₀ : ℕ) (t : ℝ) : ℝ :=
  (sqrtTwoCollatzMap^[⌊t⌋₊] n₀ : ℝ)

lemma collatzForcingStep_def (n₀ : ℕ) (t : ℝ) :
    collatzForcingStep n₀ t = (sqrtTwoCollatzMap^[⌊t⌋₊] n₀ : ℝ) := rfl

@[simp, grind =]
theorem collatzForcingStep_apply (n₀ : ℕ) (t : ℝ) :
    collatzForcingStep n₀ t = (sqrtTwoCollatzMap^[⌊t⌋₊] n₀ : ℝ) := rfl

/-- On `[r, r + 1)`, `collatzForcingStep n₀` equals `(sqrtTwoCollatzMap^[r] n₀ : ℝ)`. -/
theorem collatzForcingStep_of_mem_Ico {n₀ r : ℕ} {t : ℝ} (hlo : (r : ℝ) ≤ t)
    (hhi : t < ((r + 1 : ℕ) : ℝ)) :
    collatzForcingStep n₀ t = (sqrtTwoCollatzMap^[r] n₀ : ℝ) := by
  have hfl : ⌊t⌋₊ = r :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg r).trans hlo)).mpr ⟨hlo, by simpa using hhi⟩
  rw [collatzForcingStep_apply, hfl]

/-- `collatzForcingStep n₀ t ≥ 0` for all `n₀ : ℕ` and `t : ℝ`. -/
theorem collatzForcingStep_nonneg (n₀ : ℕ) (t : ℝ) : 0 ≤ collatzForcingStep n₀ t :=
  Nat.cast_nonneg _

/-- Classical $C^1$ solution predicate for the forced cubic-quintic Duffing IVP
$\ddot{x} - a x + b x^3 + c x^5 = g(t)$ with $x(0) = 0$, $\dot{x}(0) = 0$. -/
def IsCollatzForcedDuffingIVP (a b c : ℝ) (g : ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 x ∧ x 0 = 0 ∧ deriv x 0 = 0 ∧
    ∀ t : ℝ, HasDerivAt (deriv x) (a * x t - b * (x t) ^ 3 - c * (x t) ^ 5 + g t) t

lemma isCollatzForcedDuffingIVP_def (a b c : ℝ) (g : ℝ → ℝ) (x : ℝ → ℝ) :
    IsCollatzForcedDuffingIVP a b c g x =
      (ContDiff ℝ 1 x ∧ x 0 = 0 ∧ deriv x 0 = 0 ∧
        ∀ t : ℝ, HasDerivAt (deriv x) (a * x t - b * (x t) ^ 3 - c * (x t) ^ 5 + g t) t) := rfl

@[simp, grind =]
theorem isCollatzForcedDuffingIVP_iff {a b c : ℝ} {g x : ℝ → ℝ} :
    IsCollatzForcedDuffingIVP a b c g x ↔
      ContDiff ℝ 1 x ∧ x 0 = 0 ∧ deriv x 0 = 0 ∧
        ∀ t : ℝ, HasDerivAt (deriv x) (a * x t - b * (x t) ^ 3 - c * (x t) ^ 5 + g t) t :=
  Iff.rfl

/-- Consistency with `IsCubicQuinticDuffingSol` when `g = 0`. -/
theorem isCollatzForcedDuffingIVP_zero_iff {a b c : ℝ} {x : ℝ → ℝ} :
    IsCollatzForcedDuffingIVP a b c 0 x ↔
      IsCubicQuinticDuffingSol a b c x ∧ x 0 = 0 ∧ deriv x 0 = 0 := by
  rw [isCollatzForcedDuffingIVP_iff, isCubicQuinticDuffingSol_iff]
  constructor
  · rintro ⟨hc1, hx0, hdx0, hder⟩
    have hc2 : ContDiff ℝ 2 x := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
      refine ⟨hc1.differentiable_one, fun h ↦ by simp at h, ?_⟩
      refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hder t).differentiableAt, ?_⟩
      have hdeq : deriv (deriv x) = fun t ↦ a * x t - b * x t ^ 3 - c * x t ^ 5 :=
        funext fun t ↦ by simpa using (hder t).deriv
      rw [hdeq]
      exact ((continuous_const.mul hc1.continuous).sub
        (continuous_const.mul (hc1.continuous.pow 3))).sub
        (continuous_const.mul (hc1.continuous.pow 5))
    refine ⟨⟨hc2, fun t ↦ ?_⟩, hx0, hdx0⟩
    have ht := (hder t).deriv; simp only [Pi.zero_apply, add_zero] at ht; linarith
  · rintro ⟨⟨hc2, hode⟩, hx0, hdx0⟩
    have hdiff_dx : Differentiable ℝ (deriv x) :=
      (((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2).differentiable_one
    refine ⟨hc2.of_le (by norm_num), hx0, hdx0, fun t ↦ ?_⟩
    have heq : deriv (deriv x) t = a * x t - b * x t ^ 3 - c * x t ^ 5 + 0 := by linarith [hode t]
    simpa [heq] using (hdiff_dx t).hasDerivAt

/-- Piecewise-$C^2$ Carathéodory solution predicate for the cubic-quintic Duffing IVP driven by
`collatzForcingStep n₀`: `x` is globally $C^1$ with `x(0) = 0, \dot{x}(0) = 0`, and satisfies the
forced cubic-quintic Duffing ODE classically on every open unit interval `(r, r + 1)`. -/
def IsCollatzPiecewiseDuffingIVP (a b c : ℝ) (n₀ : ℕ) (x : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 x ∧ x 0 = 0 ∧ deriv x 0 = 0 ∧
    ∀ r : ℕ, ∀ t ∈ Set.Ioo (r : ℝ) ((r + 1 : ℕ) : ℝ),
      HasDerivAt (deriv x)
        (a * x t - b * (x t) ^ 3 - c * (x t) ^ 5 + (sqrtTwoCollatzMap^[r] n₀ : ℝ)) t

lemma isCollatzPiecewiseDuffingIVP_def (a b c : ℝ) (n₀ : ℕ) (x : ℝ → ℝ) :
    IsCollatzPiecewiseDuffingIVP a b c n₀ x =
      (ContDiff ℝ 1 x ∧ x 0 = 0 ∧ deriv x 0 = 0 ∧
        ∀ r : ℕ, ∀ t ∈ Set.Ioo (r : ℝ) ((r + 1 : ℕ) : ℝ),
          HasDerivAt (deriv x)
            (a * x t - b * (x t) ^ 3 - c * (x t) ^ 5 + (sqrtTwoCollatzMap^[r] n₀ : ℝ)) t) :=
  rfl

@[simp, grind =]
theorem isCollatzPiecewiseDuffingIVP_iff {a b c : ℝ} {n₀ : ℕ} {x : ℝ → ℝ} :
    IsCollatzPiecewiseDuffingIVP a b c n₀ x ↔
      ContDiff ℝ 1 x ∧ x 0 = 0 ∧ deriv x 0 = 0 ∧
        ∀ r : ℕ, ∀ t ∈ Set.Ioo (r : ℝ) ((r + 1 : ℕ) : ℝ),
          HasDerivAt (deriv x)
            (a * x t - b * (x t) ^ 3 - c * (x t) ^ 5 + (sqrtTwoCollatzMap^[r] n₀ : ℝ)) t :=
  Iff.rfl

/-- Non-triviality of `IsCollatzPiecewiseDuffingIVP`: the zero trajectory `x = 0` is a solution
if and only if `n₀ = 0`; for every `n₀ > 0`, `x = 0` is not a solution. -/
theorem isCollatzPiecewiseDuffingIVP_zero_fun_iff {a b c : ℝ} {n₀ : ℕ} :
    IsCollatzPiecewiseDuffingIVP a b c n₀ (fun _ ↦ 0) ↔ n₀ = 0 := by
  rw [isCollatzPiecewiseDuffingIVP_iff]
  constructor
  · rintro ⟨-, -, -, h⟩
    have ht := (h 0 (1 / 2) (by norm_num)).deriv
    simp only [deriv_const', Function.iterate_zero_apply] at ht
    have h0 : a * 0 - b * (0 : ℝ) ^ 3 - c * (0 : ℝ) ^ 5 + (n₀ : ℝ) = (n₀ : ℝ) := by ring
    rw [h0] at ht
    exact Nat.cast_eq_zero.mp ht.symm
  · rintro rfl
    have hz : ∀ m : ℕ, sqrtTwoCollatzMap^[m] 0 = 0 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, sqrtTwoCollatzMap_zero]
    refine ⟨contDiff_const, rfl, by simp, fun r t _ ↦ ?_⟩
    simp only [deriv_const', mul_zero, sub_zero, zero_pow (by omega : 3 ≠ 0),
      zero_pow (by omega : 5 ≠ 0), hz, Nat.cast_zero, add_zero]
    exact hasDerivAt_const t (0 : ℝ)

/-- On `(r, r + 1)`, the forcing term of `IsCollatzPiecewiseDuffingIVP a b c 73` for `r < 18`
equals the exact orbit entry `(orbit73Prefix[r] : ℝ)`. -/
theorem isCollatzPiecewiseDuffingIVP_73_forcing_prefix {a b c : ℝ} {x : ℝ → ℝ}
    (hx : IsCollatzPiecewiseDuffingIVP a b c 73 x) {r : ℕ} (hr : r < orbit73Prefix.length)
    {t : ℝ} (ht : t ∈ Set.Ioo (r : ℝ) ((r + 1 : ℕ) : ℝ)) :
    HasDerivAt (deriv x)
      (a * x t - b * (x t) ^ 3 - c * (x t) ^ 5 + (orbit73Prefix[r] : ℝ)) t := by
  rw [← sqrtTwoCollatzMap_iterate_73_eq_prefix r hr]
  exact hx.2.2.2 r t ht

private noncomputable def forcingVelAt (n₀ : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => forcingVelAt n₀ r + (sqrtTwoCollatzMap^[r] n₀ : ℝ)

private noncomputable def forcingVel (n₀ : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else forcingVelAt n₀ ⌊t⌋₊ + (sqrtTwoCollatzMap^[⌊t⌋₊] n₀ : ℝ) * (t - (⌊t⌋₊ : ℝ))

private lemma forcingVel_of_le_zero {n₀ : ℕ} {t : ℝ} (ht : t ≤ 0) : forcingVel n₀ t = 0 := by
  simp [forcingVel, ht]

private lemma forcingVel_of_mem_Ico {n₀ r : ℕ} {t : ℝ} (hlo : (r : ℝ) ≤ t)
    (hhi : t < ((r + 1 : ℕ) : ℝ)) :
    forcingVel n₀ t =
      forcingVelAt n₀ r + (sqrtTwoCollatzMap^[r] n₀ : ℝ) * (t - (r : ℝ)) := by
  have hnn : 0 ≤ t := (Nat.cast_nonneg r).trans hlo
  have hfl : ⌊t⌋₊ = r := (Nat.floor_eq_iff hnn).mpr ⟨hlo, by simpa using hhi⟩
  by_cases ht0 : t ≤ 0
  · have hr_eq : r = 0 := by exact_mod_cast le_antisymm (hlo.trans ht0) (Nat.cast_nonneg r)
    subst hr_eq; simp [forcingVel, forcingVelAt, le_antisymm ht0 hnn]
  · simp [forcingVel, ht0, hfl]

private lemma forcingVel_of_mem_Ioc {n₀ r : ℕ} {t : ℝ} (hlo : (r : ℝ) < t)
    (hhi : t ≤ ((r + 1 : ℕ) : ℝ)) :
    forcingVel n₀ t =
      forcingVelAt n₀ r + (sqrtTwoCollatzMap^[r] n₀ : ℝ) * (t - (r : ℝ)) := by
  rcases eq_or_lt_of_le hhi with hrt | hlt
  · have hpos : ¬ t ≤ 0 := not_le.mpr (lt_of_le_of_lt (Nat.cast_nonneg r) hlo)
    have hfl : ⌊t⌋₊ = r + 1 := by rw [hrt, Nat.floor_natCast]
    dsimp only [forcingVel]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos, hfl, hrt]
    simp only [forcingVelAt, sub_self, mul_zero, add_zero]; push_cast; ring
  · exact forcingVel_of_mem_Ico hlo.le hlt

private lemma continuous_affine (a b c : ℝ) : Continuous (fun s ↦ a + b * (s - c)) :=
  continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))

private lemma continuous_forcingVel (n₀ : ℕ) : Continuous (forcingVel n₀) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · exact continuousAt_const.congr
      (EventuallyEq.symm (by filter_upwards [Iio_mem_nhds hneg] with s hs
                             exact forcingVel_of_le_zero hs.le))
  · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
    · exact continuousWithinAt_const.congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact forcingVel_of_le_zero hs)
        (by simp [forcingVel])
    · refine ((continuous_const.mul continuous_id :
          Continuous fun s : ℝ ↦ (n₀ : ℝ) * s).continuousWithinAt).congr_of_eventuallyEq ?_
        (by simp [forcingVel])
      filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)] with s hs
      simpa [forcingVelAt] using
        forcingVel_of_mem_Ico (r := 0) (by simpa using hs.1) (by simpa using hs.2)
  · rcases eq_or_lt_of_le (Nat.floor_le hpos.le) with hrt | hlt
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌊t⌋₊ = m + 1 := by
        rcases eq_or_ne ⌊t⌋₊ 0 with h0 | hne
        · exfalso; rw [h0, Nat.cast_zero] at hrt; linarith
        · exact ⟨⌊t⌋₊ - 1, by omega⟩
      have hm1 : t = ((m + 1 : ℕ) : ℝ) := by rw [← hrt, hm]
      subst hm1
      refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
      · refine (continuous_affine _ _ _).continuousWithinAt.congr_of_eventuallyEq ?_
          (forcingVel_of_mem_Ioc (n₀ := n₀) (r := m) (by push_cast; linarith) le_rfl)
        filter_upwards [Ioc_mem_nhdsLE (by push_cast; linarith : (m : ℝ) < (m + 1 : ℕ))]
          with s hs; exact forcingVel_of_mem_Ioc hs.1 hs.2
      · refine (continuous_affine _ _ _).continuousWithinAt.congr_of_eventuallyEq ?_
          (forcingVel_of_mem_Ico (n₀ := n₀) (r := m + 1) le_rfl (by push_cast; linarith))
        filter_upwards [Ico_mem_nhdsGE (by push_cast; linarith :
            ((m + 1 : ℕ) : ℝ) < (m + 2 : ℕ))] with s hs; exact forcingVel_of_mem_Ico hs.1 hs.2
    · exact (continuous_affine _ _ _).continuousAt.congr (EventuallyEq.symm (by
        filter_upwards [Ioo_mem_nhds hlt (by simpa using Nat.lt_floor_add_one t)] with s hs
        exact forcingVel_of_mem_Ico hs.1.le (by simpa using hs.2)))

/-- Global existence witness: for every `n₀ : ℕ`, there exists a global $C^1$ piecewise-$C^2$
trajectory solving `IsCollatzPiecewiseDuffingIVP 0 0 0 n₀`. -/
theorem exists_isCollatzPiecewiseDuffingIVP_zero_params (n₀ : ℕ) :
    ∃ x : ℝ → ℝ, IsCollatzPiecewiseDuffingIVP 0 0 0 n₀ x := by
  let x : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, forcingVel n₀ s
  have hv := continuous_forcingVel n₀
  have hder : ∀ t : ℝ, HasDerivAt x (forcingVel n₀ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      (hv.stronglyMeasurableAtFilter volume (𝓝 t)) hv.continuousAt
  have hdx : deriv x = forcingVel n₀ := funext fun t ↦ (hder t).deriv
  have hc1 : ContDiff ℝ 1 x :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hder t).differentiableAt, by simpa [hdx] using hv⟩
  refine ⟨x, hc1, intervalIntegral.integral_same, by simp [hdx, forcingVel], fun r t ht ↦ ?_⟩
  have hlin : HasDerivAt
      (fun s ↦ forcingVelAt n₀ r + (sqrtTwoCollatzMap^[r] n₀ : ℝ) * (s - (r : ℝ)))
      (sqrtTwoCollatzMap^[r] n₀ : ℝ) t := by
    simpa using ((hasDerivAt_id t).sub_const (r : ℝ)).const_mul
      (sqrtTwoCollatzMap^[r] n₀ : ℝ) |>.const_add (forcingVelAt n₀ r)
  have hev : deriv x =ᶠ[𝓝 t]
      fun s ↦ forcingVelAt n₀ r + (sqrtTwoCollatzMap^[r] n₀ : ℝ) * (s - (r : ℝ)) := by
    rw [hdx]; filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact forcingVel_of_mem_Ico hs.1.le hs.2
  simpa using hlin.congr_of_eventuallyEq hev

/-- Exact evaluation at seed `1000`, step `1`: `sqrtTwoCollatzMap 1000 = 707`. -/
theorem sqrtTwoCollatzMap_1000 : sqrtTwoCollatzMap 1000 = 707 := by
  rw [sqrtTwoCollatzMap_eq_step]; decide

/-- Exact evaluation at seed `1001`, step `1`: `sqrtTwoCollatzMap 1001 = 1415`. -/
theorem sqrtTwoCollatzMap_1001 : sqrtTwoCollatzMap 1001 = 1415 := by
  rw [sqrtTwoCollatzMap_eq_step]; decide

/-- Exact evaluation at seed `1000`, step `4`: `sqrtTwoCollatzMap^[4] 1000 = 998`. -/
theorem sqrtTwoCollatzMap_iterate_four_1000 : sqrtTwoCollatzMap^[4] 1000 = 998 := by
  rw [sqrtTwoCollatzMap_iterate_eq_step]; decide

/-- Exact evaluation at seed `1001`, step `4`: `sqrtTwoCollatzMap^[4] 1001 = 4000`. -/
theorem sqrtTwoCollatzMap_iterate_four_1001 : sqrtTwoCollatzMap^[4] 1001 = 4000 := by
  rw [sqrtTwoCollatzMap_iterate_eq_step]; decide

/-- For every odd `n ≥ 1`, `sqrtTwoCollatzMap (n - 1) ≤ sqrtTwoCollatzMap n`. -/
theorem sqrtTwoCollatzMap_adjacent_le {n : ℕ} (hn : Odd n) :
    sqrtTwoCollatzMap (n - 1) ≤ sqrtTwoCollatzMap n := by
  have hn1 : 1 ≤ n := hn.pos
  have hev : Even (n - 1) := by rcases hn with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  rw [sqrtTwoCollatzMap_of_even hev, sqrtTwoCollatzMap_of_odd hn]
  apply Nat.floor_mono
  have h1 : (n - 1 : ℝ) / Real.sqrt 2 ≤ (n : ℝ) / Real.sqrt 2 :=
    div_le_div_of_nonneg_right (by linarith) sqrt_two_pos.le
  have h2 : (n : ℝ) / Real.sqrt 2 ≤ (n : ℝ) * Real.sqrt 2 := by
    rw [div_le_iff₀ sqrt_two_pos, mul_assoc, sqrt_two_mul_self]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  exact le_trans (by rw [Nat.cast_sub hn1, Nat.cast_one]) (h1.trans h2)

/-- **Unconditional Single-Step Divergence** for adjacent integers: for every odd `n ≥ 1`, an
initial separation of `1` (`n` vs `n - 1`) jumps in one step by more than
`n / √2 + √2 / 2 - 1 > n / √2 - 1`. -/
theorem sqrtTwoCollatzMap_adjacent_divergence {n : ℕ} (hn : Odd n) :
    (n : ℝ) / Real.sqrt 2 + Real.sqrt 2 / 2 - 1 <
        (sqrtTwoCollatzMap n : ℝ) - (sqrtTwoCollatzMap (n - 1) : ℝ) ∧
      (n : ℝ) / Real.sqrt 2 - 1 <
        (sqrtTwoCollatzMap n : ℝ) - (sqrtTwoCollatzMap (n - 1) : ℝ) := by
  have hn1 : 1 ≤ n := hn.pos
  have hev : Even (n - 1) := by rcases hn with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  rw [sqrtTwoCollatzMap_of_odd hn, sqrtTwoCollatzMap_of_even hev]
  have hup : (n : ℝ) * Real.sqrt 2 - 1 < (⌊(n : ℝ) * Real.sqrt 2⌋₊ : ℝ) :=
    sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hlo : (⌊((n - 1 : ℕ) : ℝ) / Real.sqrt 2⌋₊ : ℝ) ≤ ((n : ℝ) - 1) / Real.sqrt 2 :=
    (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) sqrt_two_pos.le)).trans_eq (by rw [hcast])
  have hid : (n : ℝ) * Real.sqrt 2 - 1 - ((n : ℝ) - 1) / Real.sqrt 2 =
      (n : ℝ) / Real.sqrt 2 + Real.sqrt 2 / 2 - 1 := by
    have hsq := sqrt_two_mul_self
    apply mul_right_cancel₀ (by positivity : Real.sqrt 2 * 2 ≠ 0)
    have h1 : ((n : ℝ) - 1) / Real.sqrt 2 * (Real.sqrt 2 * 2) = 2 * ((n : ℝ) - 1) := by
      rw [← mul_assoc, div_mul_cancel₀ _ sqrt_two_pos.ne']; ring
    have h2 : (n : ℝ) / Real.sqrt 2 * (Real.sqrt 2 * 2) = 2 * (n : ℝ) := by
      rw [← mul_assoc, div_mul_cancel₀ _ sqrt_two_pos.ne']; ring
    nlinarith
  have h1 : (n : ℝ) / Real.sqrt 2 + Real.sqrt 2 / 2 - 1 <
      (⌊(n : ℝ) * Real.sqrt 2⌋₊ : ℝ) - (⌊((n - 1 : ℕ) : ℝ) / Real.sqrt 2⌋₊ : ℝ) := by linarith
  have hhalf : (0 : ℝ) < Real.sqrt 2 / 2 := div_pos sqrt_two_pos (by norm_num)
  exact ⟨h1, by linarith⟩

/-- Unbounded growth of single-step separation along `(2k + 1, 2k)`. -/
theorem tendsto_sqrtTwoCollatzMap_adjacent_divergence :
    Filter.Tendsto
      (fun k : ℕ ↦ (sqrtTwoCollatzMap (2 * k + 1) : ℝ) - (sqrtTwoCollatzMap (2 * k) : ℝ))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono
    (f := fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) / Real.sqrt 2 - 1) (fun k ↦ ?_) ?_
  · have hk := (sqrtTwoCollatzMap_adjacent_divergence (n := 2 * k + 1) ⟨k, rfl⟩).2
    rw [show 2 * k + 1 - 1 = 2 * k by omega] at hk; exact hk.le
  · have htend : Filter.Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (B / 2), fun k hk ↦ by
        have : B / 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
        push_cast; linarith⟩
    exact (htend.atTop_div_const sqrt_two_pos).atTop_add tendsto_const_nhds

/-- **Immediate Divergence of Forced Duffing Trajectories**: if `x₁` and `x₂` solve
`IsCollatzPiecewiseDuffingIVP` for distinct integer seeds `n₁ ≠ n₂`, then for every `ε > 0`,
`x₁` and `x₂` already differ at some `t ∈ (0, ε)`. -/
theorem exists_ne_on_Ioo_of_isCollatzPiecewiseDuffingIVP {a b c : ℝ} {n₁ n₂ : ℕ}
    {x₁ x₂ : ℝ → ℝ} (hx₁ : IsCollatzPiecewiseDuffingIVP a b c n₁ x₁)
    (hx₂ : IsCollatzPiecewiseDuffingIVP a b c n₂ x₂) (hne : n₁ ≠ n₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Set.Ioo (0 : ℝ) ε, x₁ t ≠ x₂ t := by
  by_contra h; push Not at h
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  let t₀ : ℝ := δ / 2
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have ht₀_Ioo1 : t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht₀_Ioo.1, ht₀_Ioo.2.trans_le (min_le_right _ _)⟩
  have ht₀_Iooε : t₀ ∈ Set.Ioo (0 : ℝ) ε := ⟨ht₀_Ioo.1, ht₀_Ioo.2.trans_le (min_le_left _ _)⟩
  have heq_nhds : x₁ =ᶠ[𝓝 t₀] x₂ := by
    filter_upwards [Ioo_mem_nhds ht₀_Iooε.1 ht₀_Iooε.2] with t ht; exact h t ht
  have hd2_eq : deriv (deriv x₁) t₀ = deriv (deriv x₂) t₀ := heq_nhds.deriv.deriv_eq
  have h1 := (hx₁.2.2.2 0 t₀ (by simpa using ht₀_Ioo1)).deriv
  have h2 := (hx₂.2.2.2 0 t₀ (by simpa using ht₀_Ioo1)).deriv
  simp only [Function.iterate_zero_apply] at h1 h2
  rw [h t₀ ht₀_Iooε, hd2_eq] at h1
  exact hne (Nat.cast_injective (by linarith [h1, h2] : (n₁ : ℝ) = (n₂ : ℝ)))

private lemma nonneg_on_Ioo_of_deriv_nonneg {f f' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : Continuous f) (hf0 : f 0 = 0)
    (hder : ∀ t ∈ Set.Ioo (0 : ℝ) δ, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Ioo (0 : ℝ) δ, 0 ≤ f' t) :
    ∀ t ∈ Set.Ioo (0 : ℝ) δ, 0 ≤ f t := fun t ht ↦ by
  have hmono : MonotoneOn f (Set.Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) hf.continuousOn
    · rw [interior_Icc]; exact fun s hs ↦ (hder s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs; rw [(hder s hs).deriv]; exact hnn s hs
  simpa [hf0] using hmono ⟨le_rfl, hδ.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le

/-- **Quantitative Separation on `(0, δ)`**: if `n₁ < n₂`, any two solutions `x₁, x₂` of
`IsCollatzPiecewiseDuffingIVP` satisfy `((n₂ - n₁) / 4) * t^2 ≤ x₂ t - x₁ t` and `x₁ t < x₂ t`
for all `t` in a nonempty initial interval `(0, δ) ⊆ (0, 1)`. -/
theorem exists_quad_sep_of_isCollatzPiecewiseDuffingIVP_of_lt {a b c : ℝ} {n₁ n₂ : ℕ}
    {x₁ x₂ : ℝ → ℝ} (hx₁ : IsCollatzPiecewiseDuffingIVP a b c n₁ x₁)
    (hx₂ : IsCollatzPiecewiseDuffingIVP a b c n₂ x₂) (hlt : n₁ < n₂) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      (((n₂ : ℝ) - (n₁ : ℝ)) / 4) * t ^ 2 ≤ x₂ t - x₁ t ∧ x₁ t < x₂ t := by
  let d : ℝ := (n₂ : ℝ) - (n₁ : ℝ)
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hlt)
  let R : ℝ → ℝ := fun t ↦
    (a * x₂ t - b * x₂ t ^ 3 - c * x₂ t ^ 5) - (a * x₁ t - b * x₁ t ^ 3 - c * x₁ t ^ 5)
  have hx1c := hx₁.1.continuous; have hx2c := hx₂.1.continuous
  have hR_cont : Continuous R :=
    ((continuous_const.mul hx2c).sub (continuous_const.mul (hx2c.pow 3))).sub
      (continuous_const.mul (hx2c.pow 5)) |>.sub
      (((continuous_const.mul hx1c).sub (continuous_const.mul (hx1c.pow 3))).sub
        (continuous_const.mul (hx1c.pow 5)))
  have hR0 : R 0 = 0 := by
    simp only [R, hx₁.2.1, hx₂.2.1, mul_zero, zero_pow (by omega : 3 ≠ 0),
      zero_pow (by omega : 5 ≠ 0), sub_zero]
  have h0_mem : (0 : ℝ) ∈ R ⁻¹' Set.Ioo (-(d / 2)) (d / 2) := by
    rw [Set.mem_preimage, hR0]; exact ⟨by linarith, by linarith⟩
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.preimage hR_cont) 0 h0_mem
  let δ := min (1 / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hR_bound : ∀ t ∈ Set.Ioo (0 : ℝ) δ, -(d / 2) < R t := fun t ht ↦ by
    have hdist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_right _ _).trans (by linarith))
    exact (hball hdist).1
  let g : ℝ → ℝ := fun t ↦ deriv x₂ t - deriv x₁ t
  let q : ℝ → ℝ := fun t ↦ g t - (d / 2) * t
  have hq_cont : Continuous q :=
    ((contDiff_one_iff_deriv.mp hx₂.1).2.sub (contDiff_one_iff_deriv.mp hx₁.1).2).sub
      (continuous_const.mul continuous_id)
  have hg_ge : ∀ t ∈ Set.Ioo (0 : ℝ) δ, (d / 2) * t ≤ g t := fun t ht ↦ by
    have hnn := nonneg_on_Ioo_of_deriv_nonneg (f := q) (f' := fun s ↦ R s + d / 2)
      hδ_pos hq_cont (by simp [q, g, hx₁.2.2.1, hx₂.2.2.1])
      (fun s hs ↦ by
        have hs1 : s ∈ Set.Ioo ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) := by
          simpa using ⟨hs.1, hs.2.trans hδ_lt1⟩
        have hd1 := hx₁.2.2.2 0 s hs1; have hd2 := hx₂.2.2.2 0 s hs1
        simp only [Function.iterate_zero_apply] at hd1 hd2
        have hlin : HasDerivAt (fun u ↦ (d / 2) * u) (d / 2) s := by
          simpa using (hasDerivAt_id s).const_mul (d / 2)
        refine (((hd2.sub hd1).sub hlin).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        dsimp only [R, d]; ring)
      (fun s hs ↦ by linarith [hR_bound s hs]) t ht
    dsimp only [q] at hnn; linarith
  let p : ℝ → ℝ := fun t ↦ (x₂ t - x₁ t) - (d / 4) * t ^ 2
  have hp_cont : Continuous p := (hx2c.sub hx1c).sub (continuous_const.mul (continuous_pow 2))
  refine ⟨δ, ⟨hδ_pos, hδ_lt1⟩, fun t ht ↦ ?_⟩
  have hnn := nonneg_on_Ioo_of_deriv_nonneg (f := p) (f' := fun s ↦ g s - (d / 2) * s)
    hδ_pos hp_cont (by simp [p, hx₁.2.1, hx₂.2.1])
    (fun s _ ↦ by
      have hpow : HasDerivAt (fun u : ℝ ↦ (d / 4) * u ^ 2) ((d / 2) * s) s := by
        convert (hasDerivAt_pow 2 s).const_mul (d / 4) using 1; ring
      exact (((hx₂.1.differentiable_one s).hasDerivAt.sub
        (hx₁.1.differentiable_one s).hasDerivAt).sub hpow).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
    (fun s hs ↦ by linarith [hg_ge s hs]) t ht
  have hquad : (d / 4) * t ^ 2 ≤ x₂ t - x₁ t := by dsimp only [p] at hnn; linarith
  have ht_pos : 0 < t := ht.1
  have hpos : 0 < (d / 4) * t ^ 2 := by positivity
  exact ⟨hquad, by linarith⟩

end CollatzForcedDuffing

end Papers.arxiv_2302_01904
