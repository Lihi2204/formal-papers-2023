module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Bourn, William Q. Erickson,
   "Palindromicity of the numerator of a statistical generating function", arXiv:2307.02652v3,
   https://arxiv.org/abs/2307.02652v3, DOI: https://doi.org/10.1016/j.disc.2024.114336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CompositionEMD
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Generating Functions and Rational Numerator Recursions for the One-Dimensional EMD

This module formalizes the formal generating series and rational-function identities from Sections 1
and 2.1 of Bourn and Erickson (*"Palindromicity of the numerator of a statistical generating
function"*, `main.tex`, `arXiv:2307.02652v3`), establishing Bourn
and Willenbring's Proposition 6 unconditionally under standard Lean axioms:

1. **Bivariate and specialized EMD generating series (`HpqSeries`, `HpqEvalOne`, `HpqDeriv`,
   `HDeriv`)**:
   The generating series `HpqSeries p q : PowerSeries (Polynomial ℤ)` whose `s`-th coefficient sums
   `Polynomial.X ^ compositionEMD α β` over `weakCompositionsFin s p × weakCompositionsFin s q`,
   its `z = 1` specialization `HpqEvalOne p q : PowerSeries ℤ`, its `z`-derivative at `z = 1`
   `HpqDeriv p q : PowerSeries ℤ`, and the diagonal specialization `HDeriv n := HpqDeriv n n`.
2. **Rational form of `H_{pq}(1, t)` and North-to-East turn enumeration (`WpqPoly`,
   `one_sub_X_pow_mul_HpqEvalOne`, `neTurnCount`, `rectLatticePaths`,
   `coeff_WpqPoly_eq_card_neTurnCount`)**:
   The numerator polynomial `WpqPoly p q : Polynomial ℤ` with coefficients
   `(p - 1).choose k * (q - 1).choose k` for `1 ≤ p` and `1 ≤ q` (and `0` otherwise), the
   double-Vandermonde binomial proof that
   `(1 - PowerSeries.X) ^ (p + q - 1) * HpqEvalOne p q = (WpqPoly p q).toPowerSeries`, and the
   combinatorial identification of `[t^k] W_{pq}(t)` as the number of Northeast lattice paths from
   `(1, 1)` to `(p, q)` containing `k` North-to-East turns (`card_rectLatticePaths_neTurnCount`,
   `coeff_WpqPoly_eq_card_neTurnCount`).
3. **Recursive numerator polynomials `N_{pq}(t)` (`NpqPoly`, `NPoly`) and `[BW, Prop. 6]`**:
   The bivariate recursion `NpqPoly` with boundary vanishing at `p = 0`, `q = 0`, and `(1, 1)`, its
   diagonal specialization `NPoly n := NpqPoly n n`, the inclusion–exclusion generating-series
   recurrence `HpqDeriv_rec` proved via `compositionEMD_snoc_zero_left`,
   `compositionEMD_snoc_zero_right`, and `compositionEMD_decLast`, and the rational identity
   `(1 - PowerSeries.X) ^ (p + q) * HpqDeriv p q = (NpqPoly p q).toPowerSeries` (hence
   `(1 - PowerSeries.X) ^ (2 * n) * HDeriv n = (NPoly n).toPowerSeries`).
4. **Small-`n` evaluations and non-vacuity**:
   Explicit formulas for `NPoly 1`, `NPoly 2`, `NPoly 3`, `NPoly 4`, the closed expansion of
   `HDeriv 2`, and direct combinatorial coefficient checks at small `s`.

## Main declarations

- `HpqSeries`, `HpqSeries_def`, `coeff_HpqSeries`, `HpqEvalOne`, `HpqEvalOne_def`,
  `coeff_HpqEvalOne`, `HpqEvalOne_comm`, `HpqEvalOne_zero_left`, `HpqEvalOne_zero_right`.
- `HpqDeriv`, `HpqDeriv_def`, `coeff_HpqDeriv`, `coeff_zero_HpqDeriv`, `HpqDeriv_zero_left`,
  `HpqDeriv_zero_right`, `HpqDeriv_comm`, `HDeriv`, `HDeriv_def`, `coeff_HDeriv`.
- `WpqPoly`, `WpqPoly_def`, `WpqPoly_of_pos`, `WpqPoly_zero_left`, `WpqPoly_zero_right`,
  `WpqPoly_comm`, `coeff_WpqPoly`, `WpqPoly_one_left`, `WpqPoly_one_right`,
  `HpqEvalOne_eq_WpqPoly_mul_invOneSubPow`, `one_sub_X_pow_mul_HpqEvalOne`.
- `neTurnCount`, `neTurnCount_def`, `rectLatticePaths`, `rectLatticePaths_def`,
  `mem_rectLatticePaths_iff`, `card_rectLatticePaths`, `card_rectLatticePaths_neTurnCount`,
  `coeff_WpqPoly_eq_card_neTurnCount`.
- `NpqPoly`, `NpqPoly_zero_left`, `NpqPoly_zero_right`, `NpqPoly_one_one`, `NpqPoly_rec`,
  `NpqPoly_comm`, `NPoly`, `NPoly_def`, `NPoly_zero`, `NPoly_one`, `HpqDeriv_rec`,
  `one_sub_X_pow_mul_HpqDeriv`, `one_sub_X_pow_mul_HDeriv`.
- `NPoly_two`, `NPoly_three`, `NPoly_four`, `HDeriv_two_eq`, `coeff_HDeriv_two`,
  `generatingSeries_small_witness` (all in `namespace Papers.arxiv_2307_02652`).

## Source correspondence

Anchored to `main.tex` (Sections 1.1–1.2 and 2.1):

- `\eqref{Hpq}` (lines 87–90): `HpqSeries`, `HpqSeries_def`, `coeff_HpqSeries`.
- `\eqref{H prime}` (lines 93–96) and diagonal specialization (line 105): `HpqDeriv`,
  `HpqDeriv_def`, `coeff_HpqDeriv`, `HDeriv`, `HDeriv_def`, `coeff_HDeriv`.
- `\eqref{Hpq(1)}` (lines 151–154) and line 157: `HpqEvalOne`, `HpqEvalOne_def`,
  `coeff_HpqEvalOne`, `one_sub_X_pow_mul_HpqEvalOne`.
- `\eqref{Wpq}` (lines 160–163): `WpqPoly`, `WpqPoly_def`, `WpqPoly_of_pos`, `coeff_WpqPoly`,
  `WpqPoly_one_left`, `WpqPoly_one_right`.
- Remark 2.1 (lines 183–189, North-to-East turn enumeration): `neTurnCount`, `neTurnCount_def`,
  `rectLatticePaths`, `rectLatticePaths_def`, `mem_rectLatticePaths_iff`, `card_rectLatticePaths`,
  `card_rectLatticePaths_neTurnCount`, `coeff_WpqPoly_eq_card_neTurnCount`.
- `\eqref{Npq recursion}` (lines 165–169) and `[BW, Prop. 6]` (lines 97–100): `NpqPoly`,
  `NpqPoly_zero_left`, `NpqPoly_zero_right`, `NpqPoly_one_one`, `NpqPoly_rec`, `NPoly`, `NPoly_def`,
  `NPoly_zero`, `NPoly_one`, `HpqDeriv_zero_left`, `HpqDeriv_zero_right`, `HpqDeriv_rec`,
  `one_sub_X_pow_mul_HpqDeriv`, `one_sub_X_pow_mul_HDeriv`.
- Small-`n` table (lines 172–175): `NPoly_one`, `NPoly_two`, `NPoly_three`, `NPoly_four`,
  `HDeriv_two_eq`, `coeff_HDeriv_two`, `generatingSeries_small_witness`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2307_02652

open Combinatorics

/-! ### Generating functions for weak-composition EMD -/

/-- Bivariate generating series tracking the one-dimensional Earth Mover's Distance over all
ordered pairs of weak compositions `(α, β)` of `s` into `p` and `q` parts, respectively. -/
noncomputable def HpqSeries (p q : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun s ↦
    ∑ α ∈ weakCompositionsFin s p, ∑ β ∈ weakCompositionsFin s q,
      Polynomial.X ^ compositionEMD α β

/-- Definitional unfolding of `HpqSeries`. -/
theorem HpqSeries_def (p q : ℕ) :
    HpqSeries p q =
      PowerSeries.mk fun s ↦
        ∑ α ∈ weakCompositionsFin s p, ∑ β ∈ weakCompositionsFin s q,
          Polynomial.X ^ compositionEMD α β :=
  rfl

/-- The `s`-th coefficient polynomial of `HpqSeries p q`. -/
@[simp, grind =]
theorem coeff_HpqSeries (p q s : ℕ) :
    PowerSeries.coeff s (HpqSeries p q) =
      ∑ α ∈ weakCompositionsFin s p, ∑ β ∈ weakCompositionsFin s q,
        Polynomial.X ^ compositionEMD α β :=
  PowerSeries.coeff_mk s _

/-- Specialization of `HpqSeries p q` at `z = 1`, counting ordered pairs of weak compositions
`(α, β)` of `s` into `p` and `q` parts. -/
noncomputable def HpqEvalOne (p q : ℕ) : PowerSeries ℤ :=
  (HpqSeries p q).map (Polynomial.evalRingHom 1)

/-- Definitional unfolding of `HpqEvalOne`. -/
theorem HpqEvalOne_def (p q : ℕ) :
    HpqEvalOne p q = (HpqSeries p q).map (Polynomial.evalRingHom 1) :=
  rfl

/-- The `s`-th coefficient of `HpqEvalOne p q` equals `#(weakCompositionsFin s p) *
#(weakCompositionsFin s q)`. -/
@[simp, grind =]
theorem coeff_HpqEvalOne (p q s : ℕ) :
    PowerSeries.coeff s (HpqEvalOne p q) =
      (#(weakCompositionsFin s p) * #(weakCompositionsFin s q) : ℤ) := by
  rw [HpqEvalOne_def, PowerSeries.coeff_map, coeff_HpqSeries]
  simp only [map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Symmetry of `HpqEvalOne p q` in `p` and `q`. -/
theorem HpqEvalOne_comm (p q : ℕ) : HpqEvalOne p q = HpqEvalOne q p := by
  ext s
  simp only [coeff_HpqEvalOne, mul_comm]

/-- When `p = 0`, `HpqEvalOne 0 q = 1`. -/
@[simp]
theorem HpqEvalOne_zero_left (q : ℕ) : HpqEvalOne 0 q = 1 := by
  ext s
  rw [coeff_HpqEvalOne, PowerSeries.coeff_one]
  cases s with
  | zero => simp
  | succ s => simp [Nat.succ_pos s]

/-- When `q = 0`, `HpqEvalOne p 0 = 1`. -/
@[simp]
theorem HpqEvalOne_zero_right (p : ℕ) : HpqEvalOne p 0 = 1 := by
  rw [HpqEvalOne_comm, HpqEvalOne_zero_left]

/-- Formal derivative of `HpqSeries p q` with respect to `z`, evaluated at `z = 1`. -/
noncomputable def HpqDeriv (p q : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun s ↦ ((PowerSeries.coeff s (HpqSeries p q)).derivative).eval 1

/-- Definitional unfolding of `HpqDeriv`. -/
theorem HpqDeriv_def (p q : ℕ) :
    HpqDeriv p q =
      PowerSeries.mk fun s ↦ ((PowerSeries.coeff s (HpqSeries p q)).derivative).eval 1 :=
  rfl

/-- The `s`-th coefficient of `HpqDeriv p q` equals the total Earth Mover's Distance summed over
`weakCompositionsFin s p × weakCompositionsFin s q`. -/
@[simp, grind =]
theorem coeff_HpqDeriv (p q s : ℕ) :
    PowerSeries.coeff s (HpqDeriv p q) =
      ∑ α ∈ weakCompositionsFin s p, ∑ β ∈ weakCompositionsFin s q, (compositionEMD α β : ℤ) := by
  rw [HpqDeriv_def, PowerSeries.coeff_mk, coeff_HpqSeries, Polynomial.derivative_sum,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Polynomial.derivative_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Polynomial.derivative_X_pow, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]

private lemma compositionEMD_zero_zero (p q : ℕ) :
    compositionEMD (0 : Fin p → ℕ) (0 : Fin q → ℕ) = 0 := by
  rw [compositionEMD_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp [compositionPref_def]

/-- The constant coefficient of `HpqDeriv p q` vanishes for all `p, q : ℕ`. -/
theorem coeff_zero_HpqDeriv (p q : ℕ) : PowerSeries.coeff 0 (HpqDeriv p q) = 0 := by
  rw [coeff_HpqDeriv, weakCompositionsFin_zero_left, weakCompositionsFin_zero_left,
    Finset.sum_singleton, Finset.sum_singleton, compositionEMD_zero_zero, Int.ofNat_zero]

/-- When `p = 0`, `HpqDeriv 0 q = 0`. -/
@[simp]
theorem HpqDeriv_zero_left (q : ℕ) : HpqDeriv 0 q = 0 := by
  ext s
  rw [map_zero]
  cases s with
  | zero => exact coeff_zero_HpqDeriv 0 q
  | succ s =>
    rw [coeff_HpqDeriv, weakCompositionsFin_zero_right_of_pos (Nat.succ_pos s),
      Finset.sum_empty]

/-- When `q = 0`, `HpqDeriv p 0 = 0`. -/
@[simp]
theorem HpqDeriv_zero_right (p : ℕ) : HpqDeriv p 0 = 0 := by
  ext s
  rw [map_zero]
  cases s with
  | zero => exact coeff_zero_HpqDeriv p 0
  | succ s =>
    rw [coeff_HpqDeriv]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [weakCompositionsFin_zero_right_of_pos (Nat.succ_pos s), Finset.sum_empty]

/-- Symmetry of `HpqDeriv p q` in `p` and `q`. -/
theorem HpqDeriv_comm (p q : ℕ) : HpqDeriv p q = HpqDeriv q p := by
  ext s
  rw [coeff_HpqDeriv, coeff_HpqDeriv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [compositionEMD_comm]

/-- Diagonal specialization of `HpqDeriv` at `p = q = n`. -/
noncomputable def HDeriv (n : ℕ) : PowerSeries ℤ :=
  HpqDeriv n n

/-- Definitional unfolding of `HDeriv`. -/
theorem HDeriv_def (n : ℕ) : HDeriv n = HpqDeriv n n :=
  rfl

/-- The `s`-th coefficient of `HDeriv n` equals the total Earth Mover's Distance summed over
`weakCompositionsFin s n × weakCompositionsFin s n`. -/
@[simp, grind =]
theorem coeff_HDeriv (n s : ℕ) :
    PowerSeries.coeff s (HDeriv n) =
      ∑ α ∈ weakCompositionsFin s n, ∑ β ∈ weakCompositionsFin s n, (compositionEMD α β : ℤ) :=
  coeff_HpqDeriv n n s

/-! ### Numerator polynomials `W_{pq}(t)` and rational form of `H_{pq}(1, t)` -/

/-- Numerator polynomial of the rational generating series `HpqEvalOne p q` for `1 ≤ p` and
`1 ≤ q` (set to `0` when `p = 0` or `q = 0`). -/
noncomputable def WpqPoly (p q : ℕ) : Polynomial ℤ :=
  if 1 ≤ p ∧ 1 ≤ q then
    ∑ k ∈ Finset.range (min p q),
      Polynomial.C (((p - 1).choose k * (q - 1).choose k : ℕ) : ℤ) * Polynomial.X ^ k
  else 0

/-- Definitional unfolding of `WpqPoly`. -/
theorem WpqPoly_def (p q : ℕ) :
    WpqPoly p q =
      if 1 ≤ p ∧ 1 ≤ q then
        ∑ k ∈ Finset.range (min p q),
          Polynomial.C (((p - 1).choose k * (q - 1).choose k : ℕ) : ℤ) * Polynomial.X ^ k
      else 0 :=
  rfl

/-- Explicit sum representation of `WpqPoly p q` when `1 ≤ p` and `1 ≤ q`. -/
theorem WpqPoly_of_pos {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    WpqPoly p q =
      ∑ k ∈ Finset.range (min p q),
        Polynomial.C (((p - 1).choose k * (q - 1).choose k : ℕ) : ℤ) * Polynomial.X ^ k := by
  simp [WpqPoly_def, hp, hq]

/-- When `p = 0`, `WpqPoly 0 q = 0`. -/
@[simp]
theorem WpqPoly_zero_left (q : ℕ) : WpqPoly 0 q = 0 := by
  simp [WpqPoly_def]

/-- When `q = 0`, `WpqPoly p 0 = 0`. -/
@[simp]
theorem WpqPoly_zero_right (p : ℕ) : WpqPoly p 0 = 0 := by
  simp [WpqPoly_def]

/-- Symmetry of `WpqPoly p q` in `p` and `q`. -/
theorem WpqPoly_comm (p q : ℕ) : WpqPoly p q = WpqPoly q p := by
  by_cases hp : 1 ≤ p <;> by_cases hq : 1 ≤ q
  · rw [WpqPoly_of_pos hp hq, WpqPoly_of_pos hq hp, min_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm ((p - 1).choose k)]
  · simp [WpqPoly_def, hp, hq]
  · simp [WpqPoly_def, hp, hq]
  · simp [WpqPoly_def, hp, hq]

/-- Coefficient of `Polynomial.X ^ k` in `WpqPoly p q` for all `p, q, k : ℕ`. -/
@[simp, grind =]
theorem coeff_WpqPoly (p q k : ℕ) :
    (WpqPoly p q).coeff k =
      if 1 ≤ p ∧ 1 ≤ q then ((p - 1).choose k : ℤ) * ((q - 1).choose k : ℤ) else 0 := by
  rw [WpqPoly_def]
  split_ifs with h
  · rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < min p q
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · have hzero :
          ∑ x ∈ Finset.range (min p q),
              (if k = x then (((p - 1).choose x * (q - 1).choose x : ℕ) : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        have hne : k ≠ x := by omega
        simp [hne]
      rw [hzero]
      rcases lt_or_ge k p with hkp | hpk
      · have hqk : q - 1 < k := by omega
        simp [Nat.choose_eq_zero_of_lt hqk]
      · have hpk' : p - 1 < k := by omega
        simp [Nat.choose_eq_zero_of_lt hpk']
  · simp

/-- When `1 ≤ q`, `WpqPoly 1 q = 1`. -/
@[simp]
theorem WpqPoly_one_left {q : ℕ} (hq : 1 ≤ q) : WpqPoly 1 q = 1 := by
  rw [WpqPoly_of_pos le_rfl hq, show min 1 q = 1 by omega]
  simp

/-- When `1 ≤ p`, `WpqPoly p 1 = 1`. -/
@[simp]
theorem WpqPoly_one_right {p : ℕ} (hp : 1 ≤ p) : WpqPoly p 1 = 1 := by
  rw [WpqPoly_comm, WpqPoly_one_left hp]

private lemma choose_mul_choose_sub_swap {P k a : ℕ} (hk : k ≤ P) (ha : a ≤ P) :
    P.choose k * (P - k).choose a = P.choose a * (P - a).choose k := by
  by_cases hka : k + a ≤ P
  · rw [← Nat.choose_symm hk, Nat.choose_mul (by omega : a ≤ P - k),
      show P - k - a = P - a - k by omega, Nat.choose_symm (by omega : k ≤ P - a)]
  · rw [Nat.choose_eq_zero_of_lt (by omega : P - k < a),
      Nat.choose_eq_zero_of_lt (by omega : P - a < k), mul_zero, mul_zero]

private lemma choose_add_mul_choose_add_eq_sum_choose (s P Q : ℕ) :
    (s + P).choose P * (s + Q).choose Q =
      ∑ k ∈ Finset.range (min P Q + 1),
        P.choose k * Q.choose k * (s + P + Q - k).choose (P + Q) := by
  have hsub : Finset.range (min P Q + 1) ⊆ Finset.range (P + 1) :=
    Finset.range_mono (Nat.add_le_add_right (min_le_left P Q) 1)
  have hsum_P :
      (∑ k ∈ Finset.range (min P Q + 1),
          P.choose k * Q.choose k * (s + P + Q - k).choose (P + Q)) =
        ∑ k ∈ Finset.range (P + 1),
          P.choose k * Q.choose k * ((P - k) + (s + Q)).choose (P + Q) := by
    have hext :
        (∑ k ∈ Finset.range (min P Q + 1),
            P.choose k * Q.choose k * (s + P + Q - k).choose (P + Q)) =
          ∑ k ∈ Finset.range (P + 1),
            P.choose k * Q.choose k * (s + P + Q - k).choose (P + Q) := by
      refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : Q < k), mul_zero, zero_mul]
    rw [hext]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show s + P + Q - k = (P - k) + (s + Q) by omega]
  have hvan :
      (∑ k ∈ Finset.range (P + 1),
          P.choose k * Q.choose k * ((P - k) + (s + Q)).choose (P + Q)) =
        ∑ ab ∈ Finset.antidiagonal (P + Q),
          (s + Q).choose ab.2 *
            ∑ k ∈ Finset.range (P + 1), P.choose k * (P - k).choose ab.1 * Q.choose k := by
    simp_rw [Nat.add_choose_eq (P - _) (s + Q) (P + Q), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hcut :
      (∑ ab ∈ Finset.antidiagonal (P + Q),
          (s + Q).choose ab.2 *
            ∑ k ∈ Finset.range (P + 1), P.choose k * (P - k).choose ab.1 * Q.choose k) =
        ∑ a ∈ Finset.range (P + 1),
          (s + Q).choose (P + Q - a) *
            ∑ k ∈ Finset.range (P + 1), P.choose k * (P - k).choose a * Q.choose k := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (s + Q).choose b *
        ∑ k ∈ Finset.range (P + 1), P.choose k * (P - k).choose a * Q.choose k)]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : P + 1 ≤ P + Q + 1)) fun a ha hnot ↦ ?_
    rw [Finset.mem_range] at ha hnot
    have hzero : ∀ k ∈ Finset.range (P + 1), P.choose k * (P - k).choose a * Q.choose k = 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega : P - k < a), mul_zero, zero_mul]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  have hinner : ∀ a ∈ Finset.range (P + 1),
      ∑ k ∈ Finset.range (P + 1), P.choose k * (P - k).choose a * Q.choose k =
        P.choose a * (P + Q - a).choose Q := by
    intro a ha
    rw [Finset.mem_range] at ha
    have hswap :
        ∑ k ∈ Finset.range (P + 1), P.choose k * (P - k).choose a * Q.choose k =
          P.choose a * ∑ k ∈ Finset.range (P + 1), (P - a).choose k * Q.choose k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [choose_mul_choose_sub_swap (by omega : k ≤ P) (by omega : a ≤ P), mul_assoc]
    rw [hswap]
    congr 1
    have hvanQ : ((P - a) + Q).choose Q =
        ∑ k ∈ Finset.range (Q + 1), (P - a).choose k * Q.choose k := by
      rw [Nat.add_choose_eq (P - a) Q Q, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k r ↦ (P - a).choose k * Q.choose r)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Nat.choose_symm (by omega : k ≤ Q)]
    have hmin_P :
        ∑ k ∈ Finset.range (P + 1), (P - a).choose k * Q.choose k =
          ∑ k ∈ Finset.range (min P Q + 1), (P - a).choose k * Q.choose k := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : min P Q + 1 ≤ P + 1))
        fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : Q < k), mul_zero]
    have hmin_Q :
        ∑ k ∈ Finset.range (Q + 1), (P - a).choose k * Q.choose k =
          ∑ k ∈ Finset.range (min P Q + 1), (P - a).choose k * Q.choose k := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : min P Q + 1 ≤ Q + 1))
        fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : P - a < k), zero_mul]
    rw [hmin_P, ← hmin_Q, ← hvanQ, show (P - a) + Q = P + Q - a by omega]
  rw [hsum_P, hvan, hcut]
  symm
  calc
    ∑ a ∈ Finset.range (P + 1), (s + Q).choose (P + Q - a) *
        ∑ k ∈ Finset.range (P + 1), P.choose k * (P - k).choose a * Q.choose k
      = ∑ a ∈ Finset.range (P + 1),
          P.choose a * ((s + Q).choose (P + Q - a) * (P + Q - a).choose Q) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [hinner a ha]
          ring
    _ = ∑ a ∈ Finset.range (P + 1), P.choose a * ((s + Q).choose Q * s.choose (P - a)) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.mem_range] at ha
          rw [Nat.choose_mul (by omega : Q ≤ P + Q - a),
            show s + Q - Q = s by omega, show P + Q - a - Q = P - a by omega]
    _ = (s + Q).choose Q * ∑ a ∈ Finset.range (P + 1), P.choose a * s.choose (P - a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
    _ = (s + Q).choose Q * (P + s).choose P := by
          rw [Nat.add_choose_eq P s P, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ P.choose a * s.choose b)]
    _ = (s + P).choose P * (s + Q).choose Q := by
          rw [add_comm P s, mul_comm]

/-- Inverse-power generating-series form of `HpqEvalOne p q` for `1 ≤ p` and `1 ≤ q`. -/
theorem HpqEvalOne_eq_WpqPoly_mul_invOneSubPow {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    HpqEvalOne p q =
      (WpqPoly p q).toPowerSeries * (PowerSeries.invOneSubPow ℤ (p + q - 1)).val := by
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hpq_eq : (P + 1) + (Q + 1) - 1 = (P + Q) + 1 := by omega
  rw [hpq_eq, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  ext s
  rw [coeff_HpqEvalOne, card_weakCompositionsFin s hp, card_weakCompositionsFin s hq]
  have hL :
      ((s + (P + 1) - 1).choose s * (s + (Q + 1) - 1).choose s : ℤ) =
        (((s + P).choose P * (s + Q).choose Q : ℕ) : ℤ) := by
    rw [show s + (P + 1) - 1 = s + P by omega, show s + (Q + 1) - 1 = s + Q by omega,
      Nat.choose_symm_add, Nat.choose_symm_add, ← Nat.cast_mul]
  rw [hL, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k r ↦ PowerSeries.coeff k (WpqPoly (P + 1) (Q + 1)).toPowerSeries *
      PowerSeries.coeff r (PowerSeries.mk fun n ↦ ((P + Q + n).choose (P + Q) : ℤ)))]
  simp_rw [Polynomial.coeff_coe, coeff_WpqPoly, PowerSeries.coeff_mk]
  have hcast :
      (∑ k ∈ Finset.range (s + 1),
          (if 1 ≤ P + 1 ∧ 1 ≤ Q + 1 then ((P + 1 - 1).choose k : ℤ) * ((Q + 1 - 1).choose k : ℤ)
            else 0) * ((P + Q + (s - k)).choose (P + Q) : ℤ)) =
        ((∑ k ∈ Finset.range (min P Q + 1),
            P.choose k * Q.choose k * (s + P + Q - k).choose (P + Q) : ℕ) : ℤ) := by
    simp only [hp, hq, and_self, ite_true, Nat.add_sub_cancel]
    push_cast
    have hr1 :
        ∑ k ∈ Finset.range (s + 1),
            (P.choose k : ℤ) * (Q.choose k : ℤ) * ((P + Q + (s - k)).choose (P + Q) : ℤ) =
          ∑ k ∈ Finset.range (min s (min P Q) + 1),
            (P.choose k : ℤ) * (Q.choose k : ℤ) * ((P + Q + (s - k)).choose (P + Q) : ℤ) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : min s (min P Q) + 1 ≤ s + 1))
        fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      have hgt : P < k ∨ Q < k := by omega
      rcases hgt with hPk | hQk
      · simp [Nat.choose_eq_zero_of_lt hPk]
      · simp [Nat.choose_eq_zero_of_lt hQk]
    have hr2 :
        ∑ k ∈ Finset.range (min P Q + 1),
            (P.choose k : ℤ) * (Q.choose k : ℤ) * ((s + P + Q - k).choose (P + Q) : ℤ) =
          ∑ k ∈ Finset.range (min s (min P Q) + 1),
            (P.choose k : ℤ) * (Q.choose k : ℤ) * ((s + P + Q - k).choose (P + Q) : ℤ) := by
      symm
      refine Finset.sum_subset
        (Finset.range_mono (by omega : min s (min P Q) + 1 ≤ min P Q + 1))
        fun k hk hnot ↦ ?_
      rw [Finset.mem_range] at hk hnot
      have hlt : s + P + Q - k < P + Q := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [hr1, hr2]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show P + Q + (s - k) = s + P + Q - k by omega]
  rw [hcast, ← choose_add_mul_choose_add_eq_sum_choose s P Q]

/-- Rational generating-series identity for `HpqEvalOne p q` when `1 ≤ p` and `1 ≤ q`. -/
theorem one_sub_X_pow_mul_HpqEvalOne {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (1 - PowerSeries.X) ^ (p + q - 1) * HpqEvalOne p q = (WpqPoly p q).toPowerSeries := by
  rw [HpqEvalOne_eq_WpqPoly_mul_invOneSubPow hp hq, ← mul_assoc,
    mul_comm ((1 - PowerSeries.X) ^ (p + q - 1)), mul_assoc,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    (PowerSeries.invOneSubPow ℤ (p + q - 1)).inv_val, mul_one]

/-! ### North-to-East turn enumeration for `W_{pq}(t)` -/

/-- Number of North-to-East (`true`-to-`false`) turns along a lattice path `γ : Fin L → Bool`,
counted as indices `i` with `i + 1 < L`, `γ ⟨i, _⟩ = true`, and `γ ⟨i + 1, _⟩ = false`. -/
def neTurnCount {L : ℕ} (γ : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin (L - 1) ↦
    γ ⟨i.1, by omega⟩ = true ∧ γ ⟨i.1 + 1, by omega⟩ = false).card

/-- Definitional unfolding of `neTurnCount`. -/
theorem neTurnCount_def {L : ℕ} (γ : Fin L → Bool) :
    neTurnCount γ =
      (Finset.univ.filter fun i : Fin (L - 1) ↦
        γ ⟨i.1, by omega⟩ = true ∧ γ ⟨i.1 + 1, by omega⟩ = false).card :=
  rfl

/-- Finite set of Northeast lattice paths with `e` East (`false`) steps and `n` North (`true`)
steps, encoded as functions `Fin (e + n) → Bool` (representing lattice paths from `(1, 1)` to
`(p, q)` when `e = p - 1` and `n = q - 1`). -/
def rectLatticePaths (e n : ℕ) : Finset (Fin (e + n) → Bool) :=
  Finset.univ.filter fun γ ↦ (Finset.univ.filter fun i ↦ γ i = false).card = e

/-- Definitional unfolding of `rectLatticePaths`. -/
theorem rectLatticePaths_def (e n : ℕ) :
    rectLatticePaths e n =
      Finset.univ.filter fun γ ↦ (Finset.univ.filter fun i ↦ γ i = false).card = e :=
  rfl

/-- Membership in `rectLatticePaths e n` holds if and only if the path takes `e` East (`false`)
steps. -/
@[simp, grind =]
theorem mem_rectLatticePaths_iff {e n : ℕ} {γ : Fin (e + n) → Bool} :
    γ ∈ rectLatticePaths e n ↔ (Finset.univ.filter fun i ↦ γ i = false).card = e := by
  simp [rectLatticePaths_def]

/-- Total number of Northeast lattice paths with `e` East steps and `n` North steps equals
`(e + n).choose e`. -/
@[simp]
theorem card_rectLatticePaths (e n : ℕ) : #(rectLatticePaths e n) = (e + n).choose e := by
  have hpow : #((Finset.univ : Finset (Fin (e + n))).powersetCard e) = (e + n).choose e := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_nbij (fun γ ↦ Finset.univ.filter fun i ↦ γ i = false) ?_ ?_ ?_
  · intro γ hγ
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, mem_rectLatticePaths_iff.mp (Finset.mem_coe.mp hγ)⟩)
  · intro γ₁ _ γ₂ _ heq
    funext i
    have hi := Finset.ext_iff.mp heq i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h1 : γ₁ i <;> cases h2 : γ₂ i <;> simp_all
  · intro S hS
    have hScard : #S = e := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)).2
    refine ⟨fun i ↦ !decide (i ∈ S), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_rectLatticePaths_iff]
      convert hScard using 2
      ext i
      simp
    · ext i
      simp

private def eastStepCount {L : ℕ} (γ : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ γ i = false).card

private def consBoolEquiv (L : ℕ) : Bool × (Fin L → Bool) ≃ (Fin (L + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun γ := (γ 0, Fin.tail γ)
  left_inv p := by
    ext
    · simp
    · simp [Fin.tail]
  right_inv γ := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Fin.tail]

private lemma eastStepCount_zero (γ : Fin 0 → Bool) : eastStepCount γ = 0 := by
  simp [eastStepCount]

private lemma eastStepCount_le {L : ℕ} (γ : Fin L → Bool) : eastStepCount γ ≤ L := by
  calc eastStepCount γ ≤ #(Finset.univ : Finset (Fin L)) := Finset.card_filter_le _ _
    _ = L := by rw [Finset.card_univ, Fintype.card_fin]

private lemma eastStepCount_cons (b : Bool) {L : ℕ} (δ : Fin L → Bool) :
    eastStepCount (Fin.cons b δ) = (if b = false then 1 else 0) + eastStepCount δ := by
  rw [eastStepCount, eastStepCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
  simp_rw [Fin.cons_succ]
  rw [← Finset.card_filter]

private lemma neTurnCount_of_le_one {L : ℕ} (hL : L ≤ 1) (γ : Fin L → Bool) :
    neTurnCount γ = 0 := by
  rw [neTurnCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact absurd i.isLt (by omega)

private lemma neTurnCount_cons_succ (b : Bool) {m : ℕ} (δ : Fin (m + 1) → Bool) :
    neTurnCount (Fin.cons b δ) =
      (if b = true ∧ δ 0 = false then 1 else 0) + neTurnCount δ := by
  let γ : Fin (m + 2) → Bool := Fin.cons b δ
  let f : Fin (m + 1) → ℕ := fun i ↦
    if γ ⟨i.1, by omega⟩ = true ∧ γ ⟨i.1 + 1, by omega⟩ = false then 1 else 0
  rw [neTurnCount_def γ, neTurnCount_def δ, Finset.card_filter, Finset.card_filter]
  change (∑ i : Fin (m + 1), f i) = _
  rw [Fin.sum_univ_succ]
  dsimp only [f]
  have h0a : (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (m + 2)) = 0 := rfl
  have h0b : (⟨(0 : Fin (m + 1)).1 + 1, by omega⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
  rw [h0a, h0b]
  simp only [γ, Fin.cons_zero, Fin.cons_succ]
  congr 1

private lemma neTurnCount_cons_false {L : ℕ} (δ : Fin L → Bool) :
    neTurnCount (Fin.cons false δ) = neTurnCount δ := by
  cases L with
  | zero =>
    rw [neTurnCount_of_le_one (by omega), neTurnCount_of_le_one (by omega)]
  | succ m =>
    rw [neTurnCount_cons_succ]
    simp

private def countPaths (L e k : ℕ) : ℕ :=
  #(Finset.univ.filter fun γ : Fin L → Bool ↦ eastStepCount γ = e ∧ neTurnCount γ = k)

private def countPathsHead (b : Bool) (L e k : ℕ) : ℕ :=
  #(Finset.univ.filter fun γ : Fin (L + 1) → Bool ↦
    γ 0 = b ∧ eastStepCount γ = e ∧ neTurnCount γ = k)

private def trueCountFormula (L e k : ℕ) : ℕ :=
  if e = 0 then
    if k = 0 then 1 else 0
  else if k = 0 then
    0
  else
    (e - 1).choose (k - 1) * (L + 1 - e).choose k

private lemma countPaths_zero (k : ℕ) :
    countPaths 0 0 k = (0 : ℕ).choose k * (0 : ℕ).choose k := by
  rw [countPaths, Finset.card_filter, Finset.univ_unique, Finset.sum_singleton,
    eastStepCount_zero, neTurnCount_of_le_one (by omega)]
  cases k <;> simp

private lemma countPaths_succ (L e k : ℕ) :
    countPaths (L + 1) e k = countPathsHead true L e k + countPathsHead false L e k := by
  rw [countPaths, countPathsHead, countPathsHead]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun γ : Fin (L + 1) → Bool ↦
      eastStepCount γ = e ∧ neTurnCount γ = k)
    (p := fun γ ↦ γ 0 = true)
  rw [Finset.filter_filter, Finset.filter_filter] at hpart
  rw [← hpart]
  congr 2
  · ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  · ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
    tauto

private lemma countPathsHead_false_zero (L k : ℕ) : countPathsHead false L 0 k = 0 := by
  rw [countPathsHead, Finset.card_filter, ← Equiv.sum_comp (consBoolEquiv L),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp [consBoolEquiv, eastStepCount_cons]

private lemma countPathsHead_false_succ (L e k : ℕ) :
    countPathsHead false L (e + 1) k = countPaths L e k := by
  rw [countPathsHead, countPaths, Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp (consBoolEquiv L), Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, reduceCtorEq, false_and, ↓reduceIte,
    Finset.sum_const_zero, zero_add, true_and, eastStepCount_cons, neTurnCount_cons_false]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have heq : (1 + eastStepCount δ = e + 1) ↔ (eastStepCount δ = e) := by omega
  simp [heq]

private lemma countPathsHead_true_zero (e k : ℕ) :
    countPathsHead true 0 e k = if e = 0 ∧ k = 0 then 1 else 0 := by
  rw [countPathsHead, Finset.card_filter, ← Equiv.sum_comp (consBoolEquiv 0),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, true_and, reduceCtorEq, false_and,
    ↓reduceIte, Finset.sum_const_zero, add_zero, eastStepCount_cons,
    neTurnCount_of_le_one (le_rfl : 1 ≤ 1)]
  rw [Finset.univ_unique, Finset.sum_singleton, eastStepCount_zero]
  simp [eq_comm]

private lemma countPathsHead_true_of_gt {L e : ℕ} (he : L + 1 ≤ e) (k : ℕ) :
    countPathsHead true L e k = 0 := by
  rw [countPathsHead, Finset.card_filter, ← Equiv.sum_comp (consBoolEquiv L),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, true_and, reduceCtorEq, false_and,
    ↓reduceIte, Finset.sum_const_zero, add_zero, eastStepCount_cons, zero_add]
  refine Finset.sum_eq_zero fun δ _ ↦ ?_
  have hlt : eastStepCount δ < e :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (eastStepCount_le δ)) he
  simp [hlt.ne]

private lemma countPathsHead_true_succ_zero (m e : ℕ) :
    countPathsHead true (m + 1) e 0 = countPathsHead true m e 0 := by
  rw [countPathsHead, countPathsHead, Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp (consBoolEquiv (m + 1)), Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, true_and, reduceCtorEq, false_and,
    ↓reduceIte, Finset.sum_const_zero, add_zero, eastStepCount_cons, zero_add,
    neTurnCount_cons_succ]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  cases δ 0 <;> simp

private lemma countPathsHead_true_succ_succ (m e k : ℕ) :
    countPathsHead true (m + 1) e (k + 1) =
      countPathsHead true m e (k + 1) + countPathsHead false m e k := by
  rw [countPathsHead, countPathsHead, countPathsHead, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Equiv.sum_comp (consBoolEquiv (m + 1)), Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [consBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero, true_and, reduceCtorEq, false_and,
    ↓reduceIte, Finset.sum_const_zero, add_zero, eastStepCount_cons, zero_add,
    neTurnCount_cons_succ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  cases hδ : δ 0
  · have hk : (1 + neTurnCount δ = k + 1) ↔ (neTurnCount δ = k) := by omega
    simp [hk]
  · simp

private lemma countPaths_and_head (L : ℕ) :
    (∀ e k, e ≤ L → countPaths L e k = e.choose k * (L - e).choose k) ∧
      (∀ e k, e ≤ L + 1 → countPathsHead true L e k = trueCountFormula L e k) := by
  induction L with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro e k he
      obtain rfl : e = 0 := by omega
      exact countPaths_zero k
    · intro e k he
      rw [countPathsHead_true_zero, trueCountFormula]
      rcases eq_or_ne e 0 with rfl | he0
      · cases k <;> simp
      · obtain rfl : e = 1 := by omega
        cases k <;> simp
  | succ m ih =>
    rcases ih with ⟨ihPaths, ihTrue⟩
    have hStepPaths :
        ∀ e k, e ≤ m + 1 → countPaths (m + 1) e k = e.choose k * (m + 1 - e).choose k := by
      intro e k he
      rw [countPaths_succ, ihTrue e k he]
      cases e with
      | zero =>
        rw [countPathsHead_false_zero, add_zero, trueCountFormula]
        cases k <;> simp
      | succ e' =>
        rw [countPathsHead_false_succ, ihPaths e' k (by omega), trueCountFormula]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, show m + 1 - (e' + 1) = m - e' by omega]
        cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [← add_mul, ← Nat.choose_succ_succ]
    refine ⟨hStepPaths, ?_⟩
    intro e k he
    rcases eq_or_lt_of_le he with rfl | hlt
    · rw [countPathsHead_true_of_gt le_rfl, trueCountFormula]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.sub_self]
      cases k <;> simp
    · have he_le : e ≤ m + 1 := by omega
      cases k with
      | zero =>
        rw [countPathsHead_true_succ_zero, ihTrue e 0 he_le, trueCountFormula, trueCountFormula]
        rcases eq_or_ne e 0 with rfl | he0
        · simp
        · simp [he0]
      | succ k' =>
        rw [countPathsHead_true_succ_succ, ihTrue e (k' + 1) he_le]
        cases e with
        | zero =>
          rw [countPathsHead_false_zero, trueCountFormula, trueCountFormula]
          simp
        | succ e' =>
          rw [countPathsHead_false_succ, ihPaths e' k' (by omega), trueCountFormula,
            trueCountFormula]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, show m + 1 - (e' + 1) = m - e' by omega,
            show m + 1 + 1 - (e' + 1) = m - e' + 1 by omega]
          rw [← mul_add, add_comm ((m - e').choose (k' + 1)), ← Nat.choose_succ_succ]

/-- Number of Northeast lattice paths with `e` East steps and `n` North steps containing
exactly `k` North-to-East turns equals `e.choose k * n.choose k`. -/
theorem card_rectLatticePaths_neTurnCount (e n k : ℕ) :
    #((rectLatticePaths e n).filter fun γ ↦ neTurnCount γ = k) = e.choose k * n.choose k := by
  have hfilter :
      ((rectLatticePaths e n).filter fun γ ↦ neTurnCount γ = k) =
        Finset.univ.filter fun γ : Fin (e + n) → Bool ↦
          eastStepCount γ = e ∧ neTurnCount γ = k := by
    rw [rectLatticePaths_def, Finset.filter_filter]
    rfl
  rw [hfilter, ← countPaths, (countPaths_and_head (e + n)).1 e k (Nat.le_add_right e n),
    Nat.add_sub_cancel_left]

/-- For `1 ≤ p` and `1 ≤ q`, the `k`-th coefficient of `WpqPoly p q` equals the number of
lattice paths from `(1, 1)` to `(p, q)` (encoded in `rectLatticePaths (p - 1) (q - 1)`)
containing exactly `k` North-to-East turns. -/
theorem coeff_WpqPoly_eq_card_neTurnCount {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : ℕ) :
    (WpqPoly p q).coeff k =
      (#((rectLatticePaths (p - 1) (q - 1)).filter fun γ ↦ neTurnCount γ = k) : ℤ) := by
  rw [coeff_WpqPoly, ite_eq_left (by simp [hp, hq]), card_rectLatticePaths_neTurnCount,
    Nat.cast_mul]

/-! ### Recursive numerator polynomials `N_{pq}(t)` and rational form of `H'_{pq}(t)` -/

/-- Bivariate numerator polynomials `N_{pq}(t)` defined recursively from `W_{pq}(t)`. -/
noncomputable def NpqPoly : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 0
  | _, 0 => 0
  | p + 1, q + 1 =>
      NpqPoly p (q + 1) + NpqPoly (p + 1) q - (1 - Polynomial.X) * NpqPoly p q +
        (Int.natAbs (((p + 1 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ)) : ℤ) •
          (Polynomial.X * WpqPoly (p + 1) (q + 1))

/-- Left boundary value `NpqPoly 0 q = 0`. -/
@[simp]
theorem NpqPoly_zero_left (q : ℕ) : NpqPoly 0 q = 0 := by
  cases q <;> simp [NpqPoly]

/-- Right boundary value `NpqPoly p 0 = 0`. -/
@[simp]
theorem NpqPoly_zero_right (p : ℕ) : NpqPoly p 0 = 0 := by
  cases p <;> simp [NpqPoly]

/-- Initial interior value `NpqPoly 1 1 = 0`. -/
@[simp]
theorem NpqPoly_one_one : NpqPoly 1 1 = 0 := by
  simp [NpqPoly]

/-- Recursive relation for `NpqPoly p q` when `1 ≤ p` and `1 ≤ q`. -/
theorem NpqPoly_rec {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    NpqPoly p q =
      NpqPoly (p - 1) q + NpqPoly p (q - 1) - (1 - Polynomial.X) * NpqPoly (p - 1) (q - 1) +
        (Int.natAbs ((p : ℤ) - q) : ℤ) • (Polynomial.X * WpqPoly p q) := by
  cases p with
  | zero => omega
  | succ p' =>
    cases q with
    | zero => omega
    | succ q' =>
      simp only [Nat.add_sub_cancel]
      exact NpqPoly.eq_3 p' q'

/-- Symmetry of `NpqPoly p q` in `p` and `q`. -/
theorem NpqPoly_comm (p q : ℕ) : NpqPoly p q = NpqPoly q p := by
  induction p generalizing q with
  | zero => simp
  | succ p ihp =>
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [NpqPoly_rec (by omega : 1 ≤ p + 1) (by omega : 1 ≤ q + 1),
        NpqPoly_rec (by omega : 1 ≤ q + 1) (by omega : 1 ≤ p + 1)]
      simp only [Nat.add_sub_cancel]
      rw [ihp (q + 1), ihq, ihp q, WpqPoly_comm (p + 1) (q + 1)]
      have habs : Int.natAbs (((p + 1 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ)) =
          Int.natAbs (((q + 1 : ℕ) : ℤ) - ((p + 1 : ℕ) : ℤ)) := by
        omega
      rw [habs]
      ring

/-- Diagonal specialization `N_n(t) := N_{nn}(t)`. -/
noncomputable def NPoly (n : ℕ) : Polynomial ℤ :=
  NpqPoly n n

/-- Definitional unfolding of `NPoly`. -/
theorem NPoly_def (n : ℕ) : NPoly n = NpqPoly n n :=
  rfl

/-- Boundary value `NPoly 0 = 0`. -/
@[simp]
theorem NPoly_zero : NPoly 0 = 0 := by
  rw [NPoly_def, NpqPoly_zero_left]

/-- Initial positive value `NPoly 1 = 0`. -/
@[simp]
theorem NPoly_one : NPoly 1 = 0 := by
  rw [NPoly_def, NpqPoly_one_one]

private noncomputable def lastZeroComps (s m : ℕ) : Finset (Fin (m + 1) → ℕ) :=
  (weakCompositionsFin s (m + 1)).filter fun α ↦ α (Fin.last m) = 0

private noncomputable def lastPosComps (s m : ℕ) : Finset (Fin (m + 1) → ℕ) :=
  (weakCompositionsFin s (m + 1)).filter fun α ↦ 1 ≤ α (Fin.last m)

private lemma disjoint_lastZeroComps_lastPosComps (s m : ℕ) :
    Disjoint (lastZeroComps s m) (lastPosComps s m) := by
  rw [lastZeroComps, lastPosComps, Finset.disjoint_filter]
  intro α _ h0 h1
  omega

private lemma lastZeroComps_union_lastPosComps (s m : ℕ) :
    lastZeroComps s m ∪ lastPosComps s m = weakCompositionsFin s (m + 1) := by
  ext α
  simp only [lastZeroComps, lastPosComps, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases hlast : α (Fin.last m) = 0
    · exact Or.inl ⟨h, hlast⟩
    · exact Or.inr ⟨h, Nat.pos_of_ne_zero hlast⟩

private lemma sum_lastZeroComps {M : Type*} [AddCommMonoid M] (s m : ℕ)
    (f : (Fin (m + 1) → ℕ) → M) :
    ∑ α ∈ lastZeroComps s m, f α = ∑ α ∈ weakCompositionsFin s m, f (Fin.snoc α 0) := by
  symm
  refine Finset.sum_bij (fun α _ ↦ Fin.snoc α 0) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro α hα
    rw [mem_weakCompositionsFin_iff] at hα
    rw [lastZeroComps, Finset.mem_filter, mem_weakCompositionsFin_iff]
    refine ⟨?_, by simp⟩
    rw [Fin.sum_univ_castSucc]
    simpa [Fin.snoc_castSucc, Fin.snoc_last] using hα
  · intro α₁ _ α₂ _ heq
    funext i
    have h1 := congrFun heq i.castSucc
    simpa [Fin.snoc_castSucc] using h1
  · intro γ hγ
    rw [lastZeroComps, Finset.mem_filter, mem_weakCompositionsFin_iff] at hγ
    rcases hγ with ⟨hsum, hlast⟩
    refine ⟨fun i : Fin m ↦ γ i.castSucc, mem_weakCompositionsFin_iff.mpr ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc, hlast, add_zero] at hsum
      exact hsum
    · funext i
      induction i using Fin.lastCases with
      | last => simp [Fin.snoc_last, hlast]
      | cast j => simp [Fin.snoc_castSucc]

private def decLast (m : ℕ) (α : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ :=
  fun i ↦ if i.1 = m then α i - 1 else α i

private def incLast (m : ℕ) (α : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ :=
  fun i ↦ if i.1 = m then α i + 1 else α i

private lemma decLast_incLast (m : ℕ) (α : Fin (m + 1) → ℕ) :
    decLast m (incLast m α) = α := by
  funext i
  simp only [decLast, incLast]
  split_ifs <;> omega

private lemma sum_incLast {s m : ℕ} {α : Fin (m + 1) → ℕ}
    (hα : α ∈ weakCompositionsFin s (m + 1)) :
    ∑ i, incLast m α i = s + 1 := by
  have hsum := mem_weakCompositionsFin_iff.mp hα
  rw [Fin.sum_univ_castSucc] at hsum ⊢
  have hcast : ∑ i : Fin m, incLast m α i.castSucc = ∑ i : Fin m, α i.castSucc := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : i.1 ≠ m := i.isLt.ne
    simp [incLast, hne]
  have hlast : incLast m α (Fin.last m) = α (Fin.last m) + 1 := by
    simp [incLast]
  rw [hcast, hlast]
  omega

private lemma sum_lastPosComps {M : Type*} [AddCommMonoid M] (s m : ℕ)
    (f : (Fin (m + 1) → ℕ) → M) :
    ∑ α ∈ lastPosComps (s + 1) m, f α =
      ∑ α ∈ weakCompositionsFin s (m + 1), f (incLast m α) := by
  symm
  refine Finset.sum_bij (fun α _ ↦ incLast m α) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro α hα
    rw [lastPosComps, Finset.mem_filter, mem_weakCompositionsFin_iff]
    exact ⟨sum_incLast hα, by simp [incLast]⟩
  · intro α₁ _ α₂ _ heq
    have hdec := congrArg (decLast m) heq
    simpa [decLast_incLast] using hdec
  · intro γ hγ
    rw [lastPosComps, Finset.mem_filter, mem_weakCompositionsFin_iff] at hγ
    rcases hγ with ⟨hsum, hlast⟩
    refine ⟨decLast m γ, mem_weakCompositionsFin_iff.mpr ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc] at hsum ⊢
      have hcast : ∑ i : Fin m, decLast m γ i.castSucc = ∑ i : Fin m, γ i.castSucc := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : i.1 ≠ m := i.isLt.ne
        simp [decLast, hne]
      have hd : decLast m γ (Fin.last m) = γ (Fin.last m) - 1 := by
        simp [decLast]
      rw [hcast, hd]
      omega
    · funext i
      simp only [incLast, decLast]
      split_ifs with hi
      · have hieq : i = Fin.last m := Fin.ext hi
        subst hieq
        omega
      · rfl

private lemma sum_split_last {M : Type*} [AddCommMonoid M] (s m : ℕ)
    (f : (Fin (m + 1) → ℕ) → M) :
    ∑ α ∈ weakCompositionsFin s (m + 1), f α =
      (∑ α ∈ lastZeroComps s m, f α) + ∑ α ∈ lastPosComps s m, f α := by
  rw [← lastZeroComps_union_lastPosComps s m,
    Finset.sum_union (disjoint_lastZeroComps_lastPosComps s m)]

private lemma sum_split_last_pair (s p' q' : ℕ)
    (g : (Fin (p' + 1) → ℕ) → (Fin (q' + 1) → ℕ) → ℤ) :
    ∑ α ∈ weakCompositionsFin s (p' + 1), ∑ β ∈ weakCompositionsFin s (q' + 1), g α β =
      (∑ α ∈ lastZeroComps s p', ∑ β ∈ weakCompositionsFin s (q' + 1), g α β) +
        (∑ α ∈ weakCompositionsFin s (p' + 1), ∑ β ∈ lastZeroComps s q', g α β) -
        (∑ α ∈ lastZeroComps s p', ∑ β ∈ lastZeroComps s q', g α β) +
        (∑ α ∈ lastPosComps s p', ∑ β ∈ lastPosComps s q', g α β) := by
  have h1 :
      ∑ α ∈ weakCompositionsFin s (p' + 1), ∑ β ∈ weakCompositionsFin s (q' + 1), g α β =
        (∑ α ∈ lastZeroComps s p', ∑ β ∈ weakCompositionsFin s (q' + 1), g α β) +
          ∑ α ∈ lastPosComps s p', ∑ β ∈ weakCompositionsFin s (q' + 1), g α β :=
    sum_split_last s p' (fun α ↦ ∑ β ∈ weakCompositionsFin s (q' + 1), g α β)
  have h2 :
      ∑ α ∈ lastPosComps s p', ∑ β ∈ weakCompositionsFin s (q' + 1), g α β =
        (∑ α ∈ lastPosComps s p', ∑ β ∈ lastZeroComps s q', g α β) +
          ∑ α ∈ lastPosComps s p', ∑ β ∈ lastPosComps s q', g α β := by
    simp_rw [sum_split_last s q' (fun β ↦ g _ β), Finset.sum_add_distrib]
  have h3 :
      ∑ α ∈ weakCompositionsFin s (p' + 1), ∑ β ∈ lastZeroComps s q', g α β =
        (∑ α ∈ lastZeroComps s p', ∑ β ∈ lastZeroComps s q', g α β) +
          ∑ α ∈ lastPosComps s p', ∑ β ∈ lastZeroComps s q', g α β :=
    sum_split_last s p' (fun α ↦ ∑ β ∈ lastZeroComps s q', g α β)
  linarith

/-- Generating-series recurrence for `HpqDeriv p q` when `1 ≤ p` and `1 ≤ q`. -/
theorem HpqDeriv_rec {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (1 - PowerSeries.X) * HpqDeriv p q =
      HpqDeriv (p - 1) q + HpqDeriv p (q - 1) - HpqDeriv (p - 1) (q - 1) +
        (Int.natAbs ((p : ℤ) - q) : ℤ) • (PowerSeries.X * HpqEvalOne p q) := by
  cases p with
  | zero => omega
  | succ p' =>
    cases q with
    | zero => omega
    | succ q' =>
      simp only [Nat.add_sub_cancel]
      ext s
      cases s with
      | zero =>
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, coeff_zero_HpqDeriv]
        simp only [map_add, map_sub, coeff_zero_HpqDeriv, add_zero, sub_zero, natCast_zsmul,
          nsmul_eq_mul, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
      | succ s =>
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
        simp only [map_add, map_sub, natCast_zsmul, nsmul_eq_mul, PowerSeries.coeff_natCast_mul,
          PowerSeries.coeff_succ_X_mul]
        rw [coeff_HpqDeriv (p' + 1) (q' + 1) (s + 1),
          sum_split_last_pair (s + 1) p' q' (fun α β ↦ (compositionEMD α β : ℤ))]
        have hA :
            (∑ α ∈ lastZeroComps (s + 1) p',
                ∑ β ∈ weakCompositionsFin (s + 1) (q' + 1), (compositionEMD α β : ℤ)) =
              PowerSeries.coeff (s + 1) (HpqDeriv p' (q' + 1)) := by
          rw [sum_lastZeroComps, coeff_HpqDeriv]
          refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
          have hsum : ∑ i, α i = ∑ j, β j :=
            (mem_weakCompositionsFin_iff.mp hα).trans (mem_weakCompositionsFin_iff.mp hβ).symm
          rw [compositionEMD_snoc_zero_left hsum]
        have hB :
            (∑ α ∈ weakCompositionsFin (s + 1) (p' + 1),
                ∑ β ∈ lastZeroComps (s + 1) q', (compositionEMD α β : ℤ)) =
              PowerSeries.coeff (s + 1) (HpqDeriv (p' + 1) q') := by
          rw [coeff_HpqDeriv]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [sum_lastZeroComps]
          refine Finset.sum_congr rfl fun β hβ ↦ ?_
          have hsum : ∑ i, α i = ∑ j, β j :=
            (mem_weakCompositionsFin_iff.mp hα).trans (mem_weakCompositionsFin_iff.mp hβ).symm
          rw [compositionEMD_snoc_zero_right hsum]
        have hC :
            (∑ α ∈ lastZeroComps (s + 1) p',
                ∑ β ∈ lastZeroComps (s + 1) q', (compositionEMD α β : ℤ)) =
              PowerSeries.coeff (s + 1) (HpqDeriv p' q') := by
          rw [sum_lastZeroComps, coeff_HpqDeriv]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [sum_lastZeroComps]
          refine Finset.sum_congr rfl fun β hβ ↦ ?_
          have hsum_α : ∑ i, α i = s + 1 := mem_weakCompositionsFin_iff.mp hα
          have hsum_β : ∑ j, β j = s + 1 := mem_weakCompositionsFin_iff.mp hβ
          have hsum_snoc : ∑ j, Fin.snoc β 0 j = s + 1 := by
            rw [Fin.sum_univ_castSucc]
            simpa [Fin.snoc_castSucc, Fin.snoc_last] using hsum_β
          rw [compositionEMD_snoc_zero_left (hsum_α.trans hsum_snoc.symm),
            compositionEMD_snoc_zero_right (hsum_α.trans hsum_β.symm)]
        have hD :
            (∑ α ∈ lastPosComps (s + 1) p',
                ∑ β ∈ lastPosComps (s + 1) q', (compositionEMD α β : ℤ)) =
              PowerSeries.coeff s (HpqDeriv (p' + 1) (q' + 1)) +
                (Int.natAbs (((p' + 1 : ℕ) : ℤ) - ((q' + 1 : ℕ) : ℤ)) : ℤ) *
                  PowerSeries.coeff s (HpqEvalOne (p' + 1) (q' + 1)) := by
          rw [sum_lastPosComps]
          have hinner :
              ∑ α ∈ weakCompositionsFin s (p' + 1),
                  ∑ β ∈ lastPosComps (s + 1) q', (compositionEMD (incLast p' α) β : ℤ) =
                ∑ α ∈ weakCompositionsFin s (p' + 1),
                  ∑ β ∈ weakCompositionsFin s (q' + 1),
                    (compositionEMD (incLast p' α) (incLast q' β) : ℤ) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            exact sum_lastPosComps s q' (fun β ↦ (compositionEMD (incLast p' α) β : ℤ))
          rw [hinner]
          have hterm :
              ∑ α ∈ weakCompositionsFin s (p' + 1),
                  ∑ β ∈ weakCompositionsFin s (q' + 1),
                    (compositionEMD (incLast p' α) (incLast q' β) : ℤ) =
                ∑ α ∈ weakCompositionsFin s (p' + 1),
                  ∑ β ∈ weakCompositionsFin s (q' + 1),
                    ((compositionEMD α β : ℤ) +
                      (Int.natAbs (((p' + 1 : ℕ) : ℤ) - ((q' + 1 : ℕ) : ℤ)) : ℤ)) := by
            refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
            have hdec := compositionEMD_decLast (Nat.succ_pos p') (Nat.succ_pos q')
              (sum_incLast hα) (sum_incLast hβ) (by simp [incLast]) (by simp [incLast])
            have hdec_α :
                (fun i : Fin (p' + 1) ↦
                  if i.1 = p' + 1 - 1 then incLast p' α i - 1 else incLast p' α i) = α := by
              funext i
              simp only [Nat.add_sub_cancel, incLast]
              split_ifs <;> omega
            have hdec_β :
                (fun j : Fin (q' + 1) ↦
                  if j.1 = q' + 1 - 1 then incLast q' β j - 1 else incLast q' β j) = β := by
              funext j
              simp only [Nat.add_sub_cancel, incLast]
              split_ifs <;> omega
            rw [hdec_α, hdec_β] at hdec
            exact_mod_cast hdec
          rw [hterm]
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [← coeff_HpqDeriv (p' + 1) (q' + 1) s, coeff_HpqEvalOne]
          push_cast
          ring
        rw [hA, hB, hC, hD]
        ring

private lemma one_sub_X_pow_mul_HpqDeriv_step {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h1 : (1 - PowerSeries.X) ^ ((p - 1) + q) * HpqDeriv (p - 1) q =
      (NpqPoly (p - 1) q).toPowerSeries)
    (h2 : (1 - PowerSeries.X) ^ (p + (q - 1)) * HpqDeriv p (q - 1) =
      (NpqPoly p (q - 1)).toPowerSeries)
    (h3 : (1 - PowerSeries.X) ^ ((p - 1) + (q - 1)) * HpqDeriv (p - 1) (q - 1) =
      (NpqPoly (p - 1) (q - 1)).toPowerSeries) :
    (1 - PowerSeries.X) ^ (p + q) * HpqDeriv p q = (NpqPoly p q).toPowerSeries := by
  have hpq1 : p + q = (p + q - 1) + 1 := by omega
  have he1 : p + q - 1 = (p - 1) + q := by omega
  have he2 : p + q - 1 = p + (q - 1) := by omega
  have he3 : p + q - 1 = 1 + ((p - 1) + (q - 1)) := by omega
  rw [hpq1, pow_succ, mul_assoc, HpqDeriv_rec hp hq, mul_add, mul_sub, mul_add]
  have t1 : (1 - PowerSeries.X) ^ (p + q - 1) * HpqDeriv (p - 1) q =
      (NpqPoly (p - 1) q).toPowerSeries := by
    rwa [he1]
  have t2 : (1 - PowerSeries.X) ^ (p + q - 1) * HpqDeriv p (q - 1) =
      (NpqPoly p (q - 1)).toPowerSeries := by
    rwa [he2]
  have t3 : (1 - PowerSeries.X) ^ (p + q - 1) * HpqDeriv (p - 1) (q - 1) =
      ((1 - Polynomial.X) * NpqPoly (p - 1) (q - 1)).toPowerSeries := by
    rw [he3, pow_add, pow_one, mul_assoc, h3, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X]
  have t4 :
      (1 - PowerSeries.X) ^ (p + q - 1) *
          ((Int.natAbs ((p : ℤ) - q) : ℤ) • (PowerSeries.X * HpqEvalOne p q)) =
        ((Int.natAbs ((p : ℤ) - q) : ℤ) • (Polynomial.X * WpqPoly p q)).toPowerSeries := by
    rw [mul_smul_comm, mul_left_comm, one_sub_X_pow_mul_HpqEvalOne hp hq, natCast_zsmul,
      natCast_zsmul, nsmul_eq_mul, nsmul_eq_mul, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_X]
    congr 1
    exact (map_natCast Polynomial.coeToPowerSeries.ringHom (Int.natAbs ((p : ℤ) - q))).symm
  rw [t1, t2, t3, t4, NpqPoly_rec hp hq]
  simp only [Polynomial.coe_add, Polynomial.coe_sub]

/-- Rational generating-series identity for `HpqDeriv p q` when `1 ≤ p` and `1 ≤ q`. -/
theorem one_sub_X_pow_mul_HpqDeriv {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (1 - PowerSeries.X) ^ (p + q) * HpqDeriv p q = (NpqPoly p q).toPowerSeries := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  induction p' generalizing q' with
  | zero =>
    induction q' with
    | zero =>
      exact one_sub_X_pow_mul_HpqDeriv_step le_rfl le_rfl (by simp) (by simp) (by simp)
    | succ q' ihq =>
      exact one_sub_X_pow_mul_HpqDeriv_step le_rfl (by omega)
        (by simp) (ihq (by omega)) (by simp)
  | succ p' ihp =>
    induction q' with
    | zero =>
      exact one_sub_X_pow_mul_HpqDeriv_step (by omega) le_rfl
        (ihp (by omega) 0 le_rfl) (by simp) (by simp)
    | succ q' ihq =>
      exact one_sub_X_pow_mul_HpqDeriv_step (by omega) (by omega)
        (ihp (by omega) (q' + 1) (by omega)) (ihq (by omega)) (ihp (by omega) q' (by omega))

/-- Rational generating-series identity for the diagonal series `HDeriv n` when `1 ≤ n`. -/
theorem one_sub_X_pow_mul_HDeriv {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X) ^ (2 * n) * HDeriv n = (NPoly n).toPowerSeries := by
  rw [two_mul, HDeriv_def, NPoly_def]
  exact one_sub_X_pow_mul_HpqDeriv hn hn

/-! ### Small-`n` evaluations and non-vacuity witnesses -/

private lemma WpqPoly_two_two : WpqPoly 2 2 = 1 + Polynomial.X := by
  rw [WpqPoly_of_pos (by decide) (by decide)]
  simp [Finset.sum_range_succ]

private lemma WpqPoly_two_three : WpqPoly 2 3 = 1 + 2 * Polynomial.X := by
  rw [WpqPoly_of_pos (by decide) (by decide)]
  simp [Finset.sum_range_succ]

private lemma WpqPoly_two_four : WpqPoly 2 4 = 1 + 3 * Polynomial.X := by
  rw [WpqPoly_of_pos (by decide) (by decide)]
  simp [Finset.sum_range_succ]

private lemma WpqPoly_three_four :
    WpqPoly 3 4 = 1 + 6 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  rw [WpqPoly_of_pos (by decide) (by decide)]
  simp [Finset.sum_range_succ]
  ring

private lemma NpqPoly_one_two : NpqPoly 1 2 = Polynomial.X := by
  rw [NpqPoly_rec (by decide) (by decide)]
  simp

private lemma NpqPoly_one_three : NpqPoly 1 3 = 3 * Polynomial.X := by
  rw [NpqPoly_rec (by decide) (by decide)]
  simp [NpqPoly_one_two]
  ring

private lemma NpqPoly_one_four : NpqPoly 1 4 = 6 * Polynomial.X := by
  rw [NpqPoly_rec (by decide) (by decide)]
  simp [NpqPoly_one_three]
  ring

/-- Explicit evaluation `N_2(t) = 2t`. -/
theorem NPoly_two : NPoly 2 = 2 * Polynomial.X := by
  rw [NPoly_def, NpqPoly_rec (by decide) (by decide)]
  simp only [sub_self, Int.natAbs_zero, Nat.cast_zero, zero_smul, add_zero]
  rw [NpqPoly_comm 2 1, NpqPoly_one_two, NpqPoly_one_one]
  ring

private lemma NpqPoly_two_three :
    NpqPoly 2 3 = 5 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  rw [NpqPoly_rec (by decide) (by decide)]
  rw [NpqPoly_one_three, show NpqPoly 2 (3 - 1) = NPoly 2 from rfl, NPoly_two,
    show NpqPoly (2 - 1) (3 - 1) = NpqPoly 1 2 from rfl, NpqPoly_one_two, WpqPoly_two_three]
  norm_num
  ring

private lemma NpqPoly_two_four :
    NpqPoly 2 4 = 10 * Polynomial.X + 12 * Polynomial.X ^ 2 := by
  rw [NpqPoly_rec (by decide) (by decide)]
  rw [NpqPoly_one_four, NpqPoly_two_three, NpqPoly_one_three, WpqPoly_two_four]
  norm_num
  ring

/-- Explicit evaluation `N_3(t) = 8t + 8t^2`. -/
theorem NPoly_three : NPoly 3 = 8 * Polynomial.X + 8 * Polynomial.X ^ 2 := by
  rw [NPoly_def, NpqPoly_rec (by decide) (by decide)]
  simp only [sub_self, Int.natAbs_zero, Nat.cast_zero, zero_smul, add_zero]
  rw [NpqPoly_comm 3 2, NpqPoly_two_three, show NpqPoly (3 - 1) (3 - 1) = NPoly 2 from rfl,
    NPoly_two]
  ring

private lemma NpqPoly_three_four :
    NpqPoly 3 4 = 14 * Polynomial.X + 28 * Polynomial.X ^ 2 + 6 * Polynomial.X ^ 3 := by
  rw [NpqPoly_rec (by decide) (by decide)]
  rw [NpqPoly_two_four, show NpqPoly 3 (4 - 1) = NPoly 3 from rfl, NPoly_three,
    show NpqPoly (3 - 1) (4 - 1) = NpqPoly 2 3 from rfl, NpqPoly_two_three, WpqPoly_three_four]
  norm_num
  ring

/-- Explicit evaluation `N_4(t) = 20t + 56t^2 + 20t^3`. -/
theorem NPoly_four :
    NPoly 4 = 20 * Polynomial.X + 56 * Polynomial.X ^ 2 + 20 * Polynomial.X ^ 3 := by
  rw [NPoly_def, NpqPoly_rec (by decide) (by decide)]
  simp only [sub_self, Int.natAbs_zero, Nat.cast_zero, zero_smul, add_zero]
  rw [NpqPoly_comm 4 3, NpqPoly_three_four, show NpqPoly (4 - 1) (4 - 1) = NPoly 3 from rfl,
    NPoly_three]
  ring

/-- Rational generating-series expansion `H'_2(t) = 2t (1 - t)^{-4}`. -/
theorem HDeriv_two_eq :
    HDeriv 2 = 2 * PowerSeries.X * (PowerSeries.invOneSubPow ℤ 4).val := by
  have h := one_sub_X_pow_mul_HDeriv (by decide : 1 ≤ 2)
  rw [NPoly_two, show 2 * 2 = 4 by decide, Polynomial.coe_mul, Polynomial.coe_X] at h
  have h2 : ((2 : Polynomial ℤ).toPowerSeries) = (2 : PowerSeries ℤ) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_ofNat]
  rw [h2] at h
  calc
    HDeriv 2 = 1 * HDeriv 2 := (one_mul _).symm
    _ = ((PowerSeries.invOneSubPow ℤ 4).val * (1 - PowerSeries.X) ^ 4) * HDeriv 2 := by
        rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
          (PowerSeries.invOneSubPow ℤ 4).val_inv]
    _ = (PowerSeries.invOneSubPow ℤ 4).val * ((1 - PowerSeries.X) ^ 4 * HDeriv 2) := mul_assoc _ _ _
    _ = (PowerSeries.invOneSubPow ℤ 4).val * (2 * PowerSeries.X) := by rw [h]
    _ = 2 * PowerSeries.X * (PowerSeries.invOneSubPow ℤ 4).val := mul_comm _ _

/-- Closed coefficient formula `[t^s] H'_2(t) = 2 * choose (s + 2) 3` for `s ≥ 1` (and `0` at
`s = 0`). -/
theorem coeff_HDeriv_two (s : ℕ) :
    PowerSeries.coeff s (HDeriv 2) = if s = 0 then 0 else (2 * (s + 2).choose 3 : ℤ) := by
  cases s with
  | zero =>
    rw [HDeriv_def, coeff_zero_HpqDeriv]
    rfl
  | succ s =>
    rw [HDeriv_two_eq, mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show 3 + s = s + 1 + 2 by omega]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

private lemma weakCompositionsFin_one_two :
    weakCompositionsFin 1 2 = {![1, 0], ![0, 1]} := by
  ext α
  simp only [mem_weakCompositionsFin_iff, Fin.sum_univ_two, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hsum
    have h0 : α 0 = 1 ∨ α 0 = 0 := by omega
    rcases h0 with h0 | h0
    · left; funext i; fin_cases i <;> simp [h0]; omega
    · right; funext i; fin_cases i <;> simp [h0]; omega
  · rintro (rfl | rfl) <;> rfl

private lemma weakCompositionsFin_two_two :
    weakCompositionsFin 2 2 = {![2, 0], ![1, 1], ![0, 2]} := by
  ext α
  simp only [mem_weakCompositionsFin_iff, Fin.sum_univ_two, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hsum
    have h0 : α 0 = 2 ∨ α 0 = 1 ∨ α 0 = 0 := by omega
    rcases h0 with h0 | h0 | h0
    · left; funext i; fin_cases i <;> simp [h0]; omega
    · right; left; funext i; fin_cases i <;> simp [h0]; omega
    · right; right; funext i; fin_cases i <;> simp [h0]; omega
  · rintro (rfl | rfl | rfl) <;> rfl

/-- Non-vacuity witness matching direct combinatorial EMD sums at `p = q = 2` (`s = 0, 1, 2`)
against `WpqPoly 2 2`, `NPoly 2`, and `coeff_HDeriv_two`. -/
theorem generatingSeries_small_witness :
    WpqPoly 2 2 = 1 + Polynomial.X ∧
      PowerSeries.coeff 1 (HpqSeries 2 2) = 2 + 2 * Polynomial.X ∧
      PowerSeries.coeff 1 (HpqEvalOne 2 2) = 4 ∧
      PowerSeries.coeff 2 (HpqEvalOne 2 2) = 9 ∧
      PowerSeries.coeff 0 (HDeriv 2) = 0 ∧
      PowerSeries.coeff 1 (HDeriv 2) = 2 ∧
      PowerSeries.coeff 2 (HDeriv 2) = 8 ∧
      PowerSeries.coeff 3 (HDeriv 2) = 20 ∧
      (∑ α ∈ weakCompositionsFin 1 2, ∑ β ∈ weakCompositionsFin 1 2,
        (compositionEMD α β : ℤ)) = 2 ∧
      (∑ α ∈ weakCompositionsFin 2 2, ∑ β ∈ weakCompositionsFin 2 2,
        (compositionEMD α β : ℤ)) = 8 := by
  have hemd10_01 : compositionEMD (![1, 0] : Fin 2 → ℕ) ![0, 1] = 1 := by
    rw [compositionEMD_def]
    simp [compositionPref_def]
  have hemd01_10 : compositionEMD (![0, 1] : Fin 2 → ℕ) ![1, 0] = 1 := by
    rw [compositionEMD_comm, hemd10_01]
  have hemd20_11 : compositionEMD (![2, 0] : Fin 2 → ℕ) ![1, 1] = 1 := by
    rw [compositionEMD_def]
    simp [compositionPref_def]
  have hemd20_02 : compositionEMD (![2, 0] : Fin 2 → ℕ) ![0, 2] = 2 := by
    rw [compositionEMD_def]
    simp [compositionPref_def]
  have hemd11_02 : compositionEMD (![1, 1] : Fin 2 → ℕ) ![0, 2] = 1 := by
    rw [compositionEMD_def]
    simp [compositionPref_def]
  have hne10_01 : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by simpa using congrFun h 0
  have hseries1 : PowerSeries.coeff 1 (HpqSeries 2 2) = 2 + 2 * Polynomial.X := by
    rw [coeff_HpqSeries, weakCompositionsFin_one_two]
    rw [Finset.sum_insert (Finset.notMem_singleton.mpr hne10_01), Finset.sum_singleton,
      Finset.sum_insert (Finset.notMem_singleton.mpr hne10_01), Finset.sum_singleton,
      Finset.sum_insert (Finset.notMem_singleton.mpr hne10_01), Finset.sum_singleton,
      compositionEMD_self, compositionEMD_self, hemd10_01, hemd01_10]
    ring
  have heval1 : PowerSeries.coeff 1 (HpqEvalOne 2 2) = 4 := by
    rw [coeff_HpqEvalOne, card_weakCompositionsFin 1 (by decide)]
    decide
  have heval2 : PowerSeries.coeff 2 (HpqEvalOne 2 2) = 9 := by
    rw [coeff_HpqEvalOne, card_weakCompositionsFin 2 (by decide)]
    decide
  have hsum1 :
      (∑ α ∈ weakCompositionsFin 1 2, ∑ β ∈ weakCompositionsFin 1 2,
        (compositionEMD α β : ℤ)) = 2 := by
    rw [weakCompositionsFin_one_two,
      Finset.sum_insert (Finset.notMem_singleton.mpr hne10_01), Finset.sum_singleton,
      Finset.sum_insert (Finset.notMem_singleton.mpr hne10_01), Finset.sum_singleton,
      Finset.sum_insert (Finset.notMem_singleton.mpr hne10_01), Finset.sum_singleton,
      compositionEMD_self, compositionEMD_self, hemd10_01, hemd01_10]
    norm_num
  have hsum2 :
      (∑ α ∈ weakCompositionsFin 2 2, ∑ β ∈ weakCompositionsFin 2 2,
        (compositionEMD α β : ℤ)) = 8 := by
    rw [weakCompositionsFin_two_two]
    have hne20_11 : (![2, 0] : Fin 2 → ℕ) ≠ ![1, 1] := fun h ↦ by simpa using congrFun h 0
    have hne20_02 : (![2, 0] : Fin 2 → ℕ) ≠ ![0, 2] := fun h ↦ by simpa using congrFun h 0
    have hne11_02 : (![1, 1] : Fin 2 → ℕ) ≠ ![0, 2] := fun h ↦ by simpa using congrFun h 0
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne20_11, hne20_02,
      hne11_02, or_self, not_false_eq_true, Finset.sum_singleton, compositionEMD_self,
      hemd20_11, hemd20_02, hemd11_02, compositionEMD_comm ![1, 1] ![2, 0],
      compositionEMD_comm ![0, 2] ![2, 0], compositionEMD_comm ![0, 2] ![1, 1]]
    norm_num
  refine ⟨WpqPoly_two_two, hseries1, heval1, heval2, ?_, ?_, ?_, ?_, hsum1, hsum2⟩
  · rw [coeff_HDeriv_two]; decide
  · rw [coeff_HDeriv_two]; decide
  · rw [coeff_HDeriv_two]; decide
  · rw [coeff_HDeriv_two]; decide

end Papers.arxiv_2307_02652
