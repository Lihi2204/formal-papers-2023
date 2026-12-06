module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armengol Gasull, Florian Luca, Juan L.
   Varona, "Three essays on Machin's type formulas", arXiv:2302.00154 (v2),
   https://arxiv.org/abs/2302.00154, DOI: https://doi.org/10.1016/j.indag.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MachinFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Fibonacci

/-!
# Classical Machin-Type Identities and Lehmer Measure

This module formalizes Section 1 (Introduction) of Gasull, Luca, and Varona,
*Three essays on Machin's type formulas* (`arXiv:2302.00154v2`), under standard Lean axioms:
Gregory's alternating power series for `Real.arctan`, the four classical two-term unit-fraction
Machin formulas (Machin, Euler, Hermann, and Hutton), the Fibonacci arctangent identity and its
golden-ratio limit, the rational Machin-like formula predicate `IsRationalMachinFormula`, and
D. H. Lehmer's computational efficiency measure together with its strict ordering across the four
classical two-term formulas.

## Main declarations

* `hasSum_gregory_arctan`, `tsum_gregory_arctan`: Gregory's alternating power series expansion of
  `Real.arctan x` for `|x| < 1`.
* `machin_two_term_formula`, `euler_two_term_formula`, `hermann_two_term_formula`,
  `hutton_two_term_formula`: the four classical two-term unit-fraction Machin-like formulas for
  `π / 4`.
* `arctan_fib_div_add_arctan_fib_div`, `tendsto_fib_div_fib_sub_one`,
  `tendsto_arctan_fib_div_add_arctan_fib_div`,
  `arctan_goldenRatio_inv_add_zpow_neg_three`: the Fibonacci arctangent identity, convergence of
  consecutive Fibonacci ratios `F_n / F_{n-1}` to `Real.goldenRatio`, and the limiting
  golden-ratio identity `arctan φ⁻¹ + arctan φ⁻³ = π / 4`.
* `IsRationalMachinFormula`, `isRationalMachinFormula_def`, `isRationalMachinFormula_iff`,
  `IsRationalMachinFormula.denom_pos`, `IsRationalMachinFormula.abs_div_lt_one`,
  `IsRationalMachinFormula.sum_eq_pi_div_four`, `isRationalMachinFormula_of_isMachinRelation`:
  predicate for rational Machin-like formulas `∑ k, x_k * arctan (a_k / b_k) = π / 4` with
  `0 < b_k` and `|a_k / b_k| < 1`, and its bridge from unit-fraction `Real.IsMachinRelation`.
* `isRationalMachinFormula_machin`, `isRationalMachinFormula_euler`,
  `isRationalMachinFormula_hermann`, `isRationalMachinFormula_hutton`,
  `isRationalMachinFormula_fib_three`, `not_isRationalMachinFormula_two_halves`,
  `not_isRationalMachinFormula_unit_one`: positive classical and non-unit-fraction witnesses and
  negative witnesses establishing non-vacuity and sharpness of `IsRationalMachinFormula`.
* `lehmerMeasure`, `lehmerMeasure_def`, `lehmerMeasure_zero`, `lehmerMeasure_two`,
  `lehmerMeasure_pos`, `lehmerMeasureRat`, `lehmerMeasureRat_def`, `lehmerMeasureRat_zero`,
  `lehmerMeasureRat_two`, `lehmerMeasure_eq_lehmerMeasureRat`,
  `lehmerMeasure_num_den_eq_lehmerMeasureRat`: Lehmer's efficiency measure in integer-pair and
  rational-argument forms, together with strict positivity on nonzero proper fractions.
* `lehmerMeasure_le_of_denom_le`, `lehmerMeasure_lt_of_denom_lt`,
  `lehmerMeasure_machin_lt_hutton`, `lehmerMeasure_hutton_lt_hermann`,
  `lehmerMeasure_hermann_lt_euler`: denominator monotonicity of Lehmer's measure and the strict
  efficiency chain comparing Machin's, Hutton's, Hermann's, and Euler's formulas.

## Source correspondence

`Machin-three-issues-final.tex` (`arXiv:2302.00154v2`, Section 1):
* `\label{eq:Machin-intro}`: `machin_two_term_formula`, `isRationalMachinFormula_machin`.
* `\label{eq:Gregory}`: `hasSum_gregory_arctan`, `tsum_gregory_arctan`.
* `\label{eq:Euler}`: `euler_two_term_formula`, `isRationalMachinFormula_euler`.
* `\label{eq:Hermann}`: `hermann_two_term_formula`, `isRationalMachinFormula_hermann`.
* `\label{eq:Hutton}`: `hutton_two_term_formula`, `isRationalMachinFormula_hutton`.
* `\label{eq:Fib}` and consecutive-ratio limit: `arctan_fib_div_add_arctan_fib_div`,
  `tendsto_fib_div_fib_sub_one`, `isRationalMachinFormula_fib_three`.
* `\label{eq:phi}`: `arctan_goldenRatio_inv_add_zpow_neg_three`.
* `\label{eq:Machin-like}`: `IsRationalMachinFormula`, `isRationalMachinFormula_def`,
  `isRationalMachinFormula_iff`, `IsRationalMachinFormula.denom_pos`,
  `IsRationalMachinFormula.abs_div_lt_one`, `IsRationalMachinFormula.sum_eq_pi_div_four`,
  `isRationalMachinFormula_of_isMachinRelation`, `not_isRationalMachinFormula_two_halves`,
  `not_isRationalMachinFormula_unit_one`.
* `\label{eq:Lehmer-orig}` and classical efficiency comparison: `lehmerMeasure`,
  `lehmerMeasure_def`, `lehmerMeasure_zero`, `lehmerMeasure_two`, `lehmerMeasure_pos`,
  `lehmerMeasureRat`, `lehmerMeasureRat_def`, `lehmerMeasureRat_zero`, `lehmerMeasureRat_two`,
  `lehmerMeasure_eq_lehmerMeasureRat`, `lehmerMeasure_num_den_eq_lehmerMeasureRat`,
  `lehmerMeasure_le_of_denom_le`, `lehmerMeasure_lt_of_denom_lt`,
  `lehmerMeasure_machin_lt_hutton`, `lehmerMeasure_hutton_lt_hermann`,
  `lehmerMeasure_hermann_lt_euler`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00154

open Real

/-! ### Gregory's arctangent series -/

/-- Gregory's alternating power series expansion of `Real.arctan x` for `|x| < 1`:
`∑_{m=0}^∞ ((-1)^m / (2m + 1)) x^{2m + 1} = arctan x`. -/
theorem hasSum_gregory_arctan {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1)) (arctan x) := by
  convert Real.hasSum_arctan (by rwa [Real.norm_eq_abs]) using 2 with m
  push_cast
  ring

/-- Series-sum form of Gregory's expansion of `Real.arctan x` for `|x| < 1`. -/
theorem tsum_gregory_arctan {x : ℝ} (hx : |x| < 1) :
    (∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1)) = arctan x :=
  (hasSum_gregory_arctan hx).tsum_eq

/-! ### Classical two-term unit-fraction Machin formulas -/

/-- John Machin's 1706 two-term formula: `4 * arctan (1 / 5) - arctan (1 / 239) = π / 4`. -/
theorem machin_two_term_formula : 4 * arctan (1 / 5) - arctan (1 / 239) = π / 4 := by
  simpa only [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239

/-- Euler's two-term Machin-like formula: `arctan (1 / 2) + arctan (1 / 3) = π / 4`. -/
theorem euler_two_term_formula : arctan (1 / 2) + arctan (1 / 3) = π / 4 := by
  simpa only [one_div] using Real.arctan_inv_2_add_arctan_inv_3

/-- Hermann's two-term Machin-like formula: `2 * arctan (1 / 2) - arctan (1 / 7) = π / 4`. -/
theorem hermann_two_term_formula : 2 * arctan (1 / 2) - arctan (1 / 7) = π / 4 := by
  simpa only [one_div] using Real.two_mul_arctan_inv_2_sub_arctan_inv_7

/-- Hutton's two-term Machin-like formula: `2 * arctan (1 / 3) + arctan (1 / 7) = π / 4`. -/
theorem hutton_two_term_formula : 2 * arctan (1 / 3) + arctan (1 / 7) = π / 4 := by
  simpa only [one_div] using Real.two_mul_arctan_inv_3_add_arctan_inv_7

/-! ### Fibonacci and golden-section arctangent identities -/

/-- For every `n ≥ 1`, the Fibonacci numbers satisfy
`arctan (F_n / F_{n + 1}) + arctan (F_{n - 1} / F_{n + 2}) = π / 4`. -/
theorem arctan_fib_div_add_arctan_fib_div {n : ℕ} (hn : 1 ≤ n) :
    arctan ((Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) +
      arctan ((Nat.fib (n - 1) : ℝ) / (Nat.fib (n + 2) : ℝ)) = π / 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hfk1_pos : (0 : ℝ) < (Nat.fib (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hfk_nonneg : (0 : ℝ) ≤ (Nat.fib k : ℝ) := Nat.cast_nonneg _
  have hfib2 : (Nat.fib (k + 1 + 1) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
    exact_mod_cast Nat.fib_add_two
  have hfib3 : (Nat.fib (k + 1 + 2) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 1 + 1) : ℝ) := by
    exact_mod_cast Nat.fib_add_two
  have hd1 : (0 : ℝ) < (Nat.fib (k + 1 + 1) : ℝ) := by linarith
  have hd2 : (0 : ℝ) < (Nat.fib (k + 1 + 2) : ℝ) := by linarith
  have hmul_lt :
      ((Nat.fib (k + 1) : ℝ) / (Nat.fib (k + 1 + 1) : ℝ)) *
        ((Nat.fib k : ℝ) / (Nat.fib (k + 1 + 2) : ℝ)) < 1 := by
    rw [div_mul_div_comm, div_lt_one (mul_pos hd1 hd2)]
    nlinarith
  rw [arctan_add hmul_lt]
  have hden_ne :
      1 - ((Nat.fib (k + 1) : ℝ) / (Nat.fib (k + 1 + 1) : ℝ)) *
        ((Nat.fib k : ℝ) / (Nat.fib (k + 1 + 2) : ℝ)) ≠ 0 := by
    linarith
  have harg_one :
      ((Nat.fib (k + 1) : ℝ) / (Nat.fib (k + 1 + 1) : ℝ) +
          (Nat.fib k : ℝ) / (Nat.fib (k + 1 + 2) : ℝ)) /
        (1 - ((Nat.fib (k + 1) : ℝ) / (Nat.fib (k + 1 + 1) : ℝ)) *
          ((Nat.fib k : ℝ) / (Nat.fib (k + 1 + 2) : ℝ))) = 1 := by
    rw [div_eq_one_iff_eq hden_ne]
    field_simp [hd1.ne', hd2.ne']
    rw [hfib3, hfib2]
    ring
  rw [harg_one, arctan_one]

/-- The ratio `F_n / F_{n - 1}` of consecutive Fibonacci numbers converges to the golden ratio
`φ = (1 + √5) / 2` as `n → ∞`. -/
theorem tendsto_fib_div_fib_sub_one :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib n : ℝ) / (Nat.fib (n - 1) : ℝ))
      Filter.atTop (nhds goldenRatio) :=
  (Filter.tendsto_add_atTop_iff_nat 1).mp tendsto_fib_succ_div_fib_atTop

/-- Golden-section Machin-type identity:
`arctan (goldenRatio⁻¹) + arctan (goldenRatio ^ (-3 : ℤ)) = π / 4`. -/
theorem arctan_goldenRatio_inv_add_zpow_neg_three :
    arctan goldenRatio⁻¹ + arctan (goldenRatio ^ (-3 : ℤ)) = π / 4 := by
  have hpos : 0 < goldenRatio := goldenRatio_pos
  have h1 : 1 < goldenRatio := one_lt_goldenRatio
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have hzpow : goldenRatio ^ (-3 : ℤ) = (goldenRatio ^ 3)⁻¹ := by
    change (goldenRatio ^ (3 : ℕ))⁻¹ = (goldenRatio ^ 3)⁻¹
    rfl
  rw [hzpow]
  have hinv1 : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hinv3 : (goldenRatio ^ 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 (by decide))
  have hinv3_pos : 0 < (goldenRatio ^ 3)⁻¹ := inv_pos.mpr (pow_pos hpos 3)
  have hmul_lt : goldenRatio⁻¹ * (goldenRatio ^ 3)⁻¹ < 1 := by nlinarith
  rw [arctan_add hmul_lt]
  have hden_ne : 1 - goldenRatio⁻¹ * (goldenRatio ^ 3)⁻¹ ≠ 0 := by linarith
  have harg_one :
      (goldenRatio⁻¹ + (goldenRatio ^ 3)⁻¹) / (1 - goldenRatio⁻¹ * (goldenRatio ^ 3)⁻¹) = 1 := by
    rw [div_eq_one_iff_eq hden_ne]
    have hne : goldenRatio ≠ 0 := hpos.ne'
    field_simp [hne]
    grind
  rw [harg_one, arctan_one]

/-- Taking `n → ∞` in `arctan (F_n / F_{n + 1}) + arctan (F_{n - 1} / F_{n + 2})` yields
`arctan φ⁻¹ + arctan φ⁻³` (`\label{eq:Fib}` → `\label{eq:phi}`). -/
theorem tendsto_arctan_fib_div_add_arctan_fib_div :
    Filter.Tendsto
      (fun n : ℕ ↦
        arctan ((Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ)) +
          arctan ((Nat.fib (n - 1) : ℝ) / (Nat.fib (n + 2) : ℝ)))
      Filter.atTop (nhds (arctan goldenRatio⁻¹ + arctan (goldenRatio ^ (-3 : ℤ)))) := by
  have hphi_ne : goldenRatio ≠ 0 := goldenRatio_ne_zero
  have h1 :
      Filter.Tendsto (fun n : ℕ ↦ (Nat.fib n : ℝ) / (Nat.fib (n + 1) : ℝ))
        Filter.atTop (nhds goldenRatio⁻¹) := by
    have hinv := (tendsto_fib_div_fib_sub_one.comp (Filter.tendsto_add_atTop_nat 1)).inv₀ hphi_ne
    refine hinv.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    simp only [Function.comp_apply, Nat.add_sub_cancel, inv_div]
  have h2 :
      Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n - 1) : ℝ) / (Nat.fib (n + 2) : ℝ))
        Filter.atTop (nhds (goldenRatio ^ (-3 : ℤ))) := by
    have hprod :
        Filter.Tendsto
          (fun n : ℕ ↦
            (((Nat.fib n : ℝ) / (Nat.fib (n - 1) : ℝ)) *
              ((Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ)) *
              ((Nat.fib (n + 2) : ℝ) / (Nat.fib (n + 1) : ℝ)))⁻¹)
          Filter.atTop (nhds ((goldenRatio * goldenRatio * goldenRatio)⁻¹)) :=
      ((tendsto_fib_div_fib_sub_one.mul
          (tendsto_fib_div_fib_sub_one.comp (Filter.tendsto_add_atTop_nat 1))).mul
        (tendsto_fib_div_fib_sub_one.comp (Filter.tendsto_add_atTop_nat 2))).inv₀
        (mul_ne_zero (mul_ne_zero hphi_ne hphi_ne) hphi_ne)
    have hlim : (goldenRatio * goldenRatio * goldenRatio)⁻¹ = goldenRatio ^ (-3 : ℤ) := by
      rw [show goldenRatio * goldenRatio * goldenRatio = goldenRatio ^ (3 : ℕ) by ring,
        ← zpow_natCast, ← zpow_neg]
      rfl
    rw [hlim] at hprod
    refine hprod.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hf0 : (Nat.fib (n - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
    have hf1 : (Nat.fib n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
    have hf2 : (Nat.fib (n + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
    field_simp [hf0, hf1, hf2]
  exact (Real.continuous_arctan.continuousAt.tendsto.comp h1).add
    (Real.continuous_arctan.continuousAt.tendsto.comp h2)

/-! ### General rational Machin-like formulas -/

/-- A tuple of rational weights `x : Fin N → ℚ`, integer numerators `a : Fin N → ℤ`, and
positive natural denominators `b : Fin N → ℕ` forms a rational Machin-like formula if every node
satisfies `0 < b k` and `|a k / b k| < 1` (ensuring convergence of Gregory's series) and
`∑ k, x k * arctan (a k / b k) = π / 4`. -/
def IsRationalMachinFormula {N : ℕ} (x : Fin N → ℚ) (a : Fin N → ℤ) (b : Fin N → ℕ) : Prop :=
  (∀ k, 0 < b k ∧ |(a k : ℝ) / (b k : ℝ)| < 1) ∧
    ∑ k : Fin N, (x k : ℝ) * arctan ((a k : ℝ) / (b k : ℝ)) = π / 4

/-- Definitional unfolding of `IsRationalMachinFormula`. -/
theorem isRationalMachinFormula_def {N : ℕ} (x : Fin N → ℚ) (a : Fin N → ℤ) (b : Fin N → ℕ) :
    IsRationalMachinFormula x a b ↔
      (∀ k, 0 < b k ∧ |(a k : ℝ) / (b k : ℝ)| < 1) ∧
        ∑ k : Fin N, (x k : ℝ) * arctan ((a k : ℝ) / (b k : ℝ)) = π / 4 :=
  Iff.rfl

@[simp, grind =]
theorem isRationalMachinFormula_iff {N : ℕ} {x : Fin N → ℚ} {a : Fin N → ℤ} {b : Fin N → ℕ} :
    IsRationalMachinFormula x a b ↔
      (∀ k, 0 < b k ∧ |(a k : ℝ) / (b k : ℝ)| < 1) ∧
        ∑ k : Fin N, (x k : ℝ) * arctan ((a k : ℝ) / (b k : ℝ)) = π / 4 :=
  Iff.rfl

/-- Every denominator in a rational Machin-like formula is strictly positive. -/
theorem IsRationalMachinFormula.denom_pos {N : ℕ} {x : Fin N → ℚ} {a : Fin N → ℤ}
    {b : Fin N → ℕ} (h : IsRationalMachinFormula x a b) (k : Fin N) : 0 < b k :=
  (h.1 k).1

/-- Every argument `a k / b k` in a rational Machin-like formula lies strictly inside `(-1, 1)`. -/
theorem IsRationalMachinFormula.abs_div_lt_one {N : ℕ} {x : Fin N → ℚ} {a : Fin N → ℤ}
    {b : Fin N → ℕ} (h : IsRationalMachinFormula x a b) (k : Fin N) :
    |(a k : ℝ) / (b k : ℝ)| < 1 :=
  (h.1 k).2

/-- The weighted arctangent sum of a rational Machin-like formula equals `π / 4`. -/
theorem IsRationalMachinFormula.sum_eq_pi_div_four {N : ℕ} {x : Fin N → ℚ} {a : Fin N → ℤ}
    {b : Fin N → ℕ} (h : IsRationalMachinFormula x a b) :
    ∑ k : Fin N, (x k : ℝ) * arctan ((a k : ℝ) / (b k : ℝ)) = π / 4 :=
  h.2

/-- Any integer-weighted unit-fraction `Real.IsMachinRelation` with denominators `b k ≥ 2`
defines an `IsRationalMachinFormula`. -/
theorem isRationalMachinFormula_of_isMachinRelation {N : ℕ} {w : Fin N → ℤ} {b : Fin N → ℕ}
    (h : IsMachinRelation w b) (hb : ∀ k, 2 ≤ b k) :
    IsRationalMachinFormula (fun k ↦ (w k : ℚ)) (fun _ ↦ 1) b := by
  refine ⟨fun k ↦ ⟨h.pos k, ?_⟩, ?_⟩
  · have hbk : (2 : ℝ) ≤ (b k : ℝ) := by exact_mod_cast hb k
    rw [Int.cast_one, abs_of_pos (by positivity)]
    exact div_lt_one (by positivity) |>.mpr (by linarith)
  · simpa only [Rat.cast_intCast, Int.cast_one] using h.sum_eq_pi_div_four

/-- Machin's formula `4 * arctan (1 / 5) - arctan (1 / 239) = π / 4` satisfies
`IsRationalMachinFormula`. -/
theorem isRationalMachinFormula_machin :
    IsRationalMachinFormula ![4, -1] ![1, 1] ![5, 239] := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linarith [machin_two_term_formula]

/-- Euler's formula `arctan (1 / 2) + arctan (1 / 3) = π / 4` satisfies
`IsRationalMachinFormula`. -/
theorem isRationalMachinFormula_euler :
    IsRationalMachinFormula ![1, 1] ![1, 1] ![2, 3] := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linarith [euler_two_term_formula]

/-- Hermann's formula `2 * arctan (1 / 2) - arctan (1 / 7) = π / 4` satisfies
`IsRationalMachinFormula`. -/
theorem isRationalMachinFormula_hermann :
    IsRationalMachinFormula ![2, -1] ![1, 1] ![2, 7] := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linarith [hermann_two_term_formula]

/-- Hutton's formula `2 * arctan (1 / 3) + arctan (1 / 7) = π / 4` satisfies
`IsRationalMachinFormula`. -/
theorem isRationalMachinFormula_hutton :
    IsRationalMachinFormula ![2, 1] ![1, 1] ![3, 7] := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linarith [hutton_two_term_formula]

/-- Non-unit-fraction Fibonacci witness (`n = 3`):
`arctan (2 / 3) + arctan (1 / 5) = π / 4` satisfies `IsRationalMachinFormula`. -/
theorem isRationalMachinFormula_fib_three :
    IsRationalMachinFormula ![1, 1] ![2, 1] ![3, 5] := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  have hfib := arctan_fib_div_add_arctan_fib_div (n := 3) (by decide)
  norm_num [Nat.fib_one, Nat.fib_two] at hfib
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linarith [hfib]

/-- Negative witness on `Fin 2`: `arctan (1 / 2) + arctan (1 / 2)` satisfies the convergence domain
bounds `0 < b k` and `|a k / b k| < 1` yet fails `IsRationalMachinFormula` because its sum
exceeds `π / 4`. -/
theorem not_isRationalMachinFormula_two_halves :
    ¬ IsRationalMachinFormula ![1, 1] ![1, 1] ![2, 2] := by
  rintro ⟨_, hsum⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Rat.cast_one, Int.cast_one, Nat.cast_ofNat, one_mul] at hsum
  have hgt : (1 / 2 : ℝ) / (1 + (1 / 2 : ℝ) ^ 2) < arctan (1 / 2) :=
    div_one_add_sq_lt_arctan (by norm_num)
  have hpi := pi_lt_d2
  linarith

/-- Negative witness for the Gregory-series convergence guard: `1 * arctan (1 / 1) = π / 4`,
yet `(![1], ![1], ![1])` fails `IsRationalMachinFormula` since `|1 / 1| = 1`. -/
theorem not_isRationalMachinFormula_unit_one :
    ¬ IsRationalMachinFormula ![1] ![1] ![1] := by
  rintro ⟨hdom, _⟩
  have h0 := (hdom 0).2
  norm_num at h0

/-! ### Lehmer's computational efficiency measure -/

/-- D. H. Lehmer's 1938 efficiency measure `∑ k, 1 / log₁₀ (|b_k / a_k|)` associated to the
rational arguments `a_k / b_k` of a Machin-like formula. -/
noncomputable def lehmerMeasure {N : ℕ} (a : Fin N → ℤ) (b : Fin N → ℕ) : ℝ :=
  ∑ k : Fin N, 1 / logb 10 (|(b k : ℝ) / (a k : ℝ)|)

/-- Definitional unfolding of `lehmerMeasure`. -/
theorem lehmerMeasure_def {N : ℕ} (a : Fin N → ℤ) (b : Fin N → ℕ) :
    lehmerMeasure a b = ∑ k : Fin N, 1 / logb 10 (|(b k : ℝ) / (a k : ℝ)|) :=
  rfl

@[simp, grind =]
theorem lehmerMeasure_zero (a : Fin 0 → ℤ) (b : Fin 0 → ℕ) :
    lehmerMeasure a b = 0 := by
  simp [lehmerMeasure]

/-- Explicit two-term expansion of `lehmerMeasure` on `Fin 2`. -/
theorem lehmerMeasure_two (a : Fin 2 → ℤ) (b : Fin 2 → ℕ) :
    lehmerMeasure a b =
      1 / logb 10 (|(b 0 : ℝ) / (a 0 : ℝ)|) +
        1 / logb 10 (|(b 1 : ℝ) / (a 1 : ℝ)|) :=
  Fin.sum_univ_two _

/-- When `N > 0` and every node is a nonzero proper fraction (`0 < |a k| < b k`),
`lehmerMeasure a b` is strictly positive. -/
theorem lehmerMeasure_pos {N : ℕ} {a : Fin N → ℤ} {b : Fin N → ℕ}
    (hN : 0 < N) (hab : ∀ k, 0 < |a k| ∧ |a k| < (b k : ℤ)) :
    0 < lehmerMeasure a b := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    Finset.univ_nonempty
  refine Finset.sum_pos (fun k _ ↦ ?_) hne
  have ha_pos : (0 : ℝ) < |(a k : ℝ)| := by exact_mod_cast (hab k).1
  have hab_lt : |(a k : ℝ)| < (b k : ℝ) := by exact_mod_cast (hab k).2
  have hb_nonneg : (0 : ℝ) ≤ (b k : ℝ) := Nat.cast_nonneg _
  have hquot : 1 < |(b k : ℝ) / (a k : ℝ)| := by
    rw [abs_div, abs_of_nonneg hb_nonneg]
    exact (one_lt_div ha_pos).mpr hab_lt
  exact one_div_pos.mpr (logb_pos (by norm_num) hquot)

/-- Lehmer's efficiency measure `∑ k, 1 / log₁₀ (|1 / z_k|)` expressed directly in terms of a
family of rational arctangent arguments `z : Fin N → ℚ`. -/
noncomputable def lehmerMeasureRat {N : ℕ} (z : Fin N → ℚ) : ℝ :=
  ∑ k : Fin N, 1 / logb 10 (|1 / (z k : ℝ)|)

/-- Definitional unfolding of `lehmerMeasureRat`. -/
theorem lehmerMeasureRat_def {N : ℕ} (z : Fin N → ℚ) :
    lehmerMeasureRat z = ∑ k : Fin N, 1 / logb 10 (|1 / (z k : ℝ)|) :=
  rfl

@[simp, grind =]
theorem lehmerMeasureRat_zero (z : Fin 0 → ℚ) :
    lehmerMeasureRat z = 0 := by
  simp [lehmerMeasureRat]

/-- Explicit two-term expansion of `lehmerMeasureRat` on `Fin 2`. -/
theorem lehmerMeasureRat_two (z : Fin 2 → ℚ) :
    lehmerMeasureRat z =
      1 / logb 10 (|1 / (z 0 : ℝ)|) + 1 / logb 10 (|1 / (z 1 : ℝ)|) :=
  Fin.sum_univ_two _

/-- `lehmerMeasure a b` agrees with `lehmerMeasureRat` evaluated on the rational quotients
`fun k ↦ (a k : ℚ) / (b k : ℚ)`. -/
theorem lehmerMeasure_eq_lehmerMeasureRat {N : ℕ} (a : Fin N → ℤ) (b : Fin N → ℕ) :
    lehmerMeasure a b = lehmerMeasureRat (fun k ↦ (a k : ℚ) / (b k : ℚ)) := by
  simp only [lehmerMeasure, lehmerMeasureRat, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    one_div_div]

/-- Evaluating `lehmerMeasure` on reduced numerators and denominators of `z : Fin N → ℚ`
recovers `lehmerMeasureRat z`. -/
theorem lehmerMeasure_num_den_eq_lehmerMeasureRat {N : ℕ} (z : Fin N → ℚ) :
    lehmerMeasure (fun k ↦ (z k).num) (fun k ↦ (z k).den) = lehmerMeasureRat z := by
  simp only [lehmerMeasure_eq_lehmerMeasureRat, Rat.num_div_den]

private lemma one_div_logb_ten_le_of_denom_le {a : ℤ} {b₁ b₂ : ℕ}
    (ha : 0 < |a|) (hab : |a| < (b₁ : ℤ)) (hb : b₁ ≤ b₂) :
    1 / logb 10 (|(b₂ : ℝ) / (a : ℝ)|) ≤ 1 / logb 10 (|(b₁ : ℝ) / (a : ℝ)|) := by
  have ha_pos : (0 : ℝ) < |(a : ℝ)| := by exact_mod_cast ha
  have hab_lt : |(a : ℝ)| < (b₁ : ℝ) := by exact_mod_cast hab
  have hb_le : (b₁ : ℝ) ≤ (b₂ : ℝ) := Nat.cast_le.mpr hb
  have hb1_abs : |(b₁ : ℝ)| = (b₁ : ℝ) := abs_of_nonneg (Nat.cast_nonneg b₁)
  have hb2_abs : |(b₂ : ℝ)| = (b₂ : ℝ) := abs_of_nonneg (Nat.cast_nonneg b₂)
  have hq1 : 1 < |(b₁ : ℝ) / (a : ℝ)| := by
    rw [abs_div, hb1_abs]
    exact (one_lt_div ha_pos).mpr hab_lt
  have hle_abs : |(b₁ : ℝ) / (a : ℝ)| ≤ |(b₂ : ℝ) / (a : ℝ)| := by
    rw [abs_div, abs_div, hb1_abs, hb2_abs]
    exact div_le_div_of_nonneg_right hb_le ha_pos.le
  exact one_div_le_one_div_of_le (logb_pos (by norm_num) hq1)
    (logb_le_logb_of_le (by norm_num) (zero_lt_one.trans hq1) hle_abs)

private lemma one_div_logb_ten_lt_of_denom_lt {a : ℤ} {b₁ b₂ : ℕ}
    (ha : 0 < |a|) (hab : |a| < (b₁ : ℤ)) (hb : b₁ < b₂) :
    1 / logb 10 (|(b₂ : ℝ) / (a : ℝ)|) < 1 / logb 10 (|(b₁ : ℝ) / (a : ℝ)|) := by
  have ha_pos : (0 : ℝ) < |(a : ℝ)| := by exact_mod_cast ha
  have hab_lt : |(a : ℝ)| < (b₁ : ℝ) := by exact_mod_cast hab
  have hb_lt : (b₁ : ℝ) < (b₂ : ℝ) := Nat.cast_lt.mpr hb
  have hb1_abs : |(b₁ : ℝ)| = (b₁ : ℝ) := abs_of_nonneg (Nat.cast_nonneg b₁)
  have hb2_abs : |(b₂ : ℝ)| = (b₂ : ℝ) := abs_of_nonneg (Nat.cast_nonneg b₂)
  have hq1 : 1 < |(b₁ : ℝ) / (a : ℝ)| := by
    rw [abs_div, hb1_abs]
    exact (one_lt_div ha_pos).mpr hab_lt
  have hlt_abs : |(b₁ : ℝ) / (a : ℝ)| < |(b₂ : ℝ) / (a : ℝ)| := by
    rw [abs_div, abs_div, hb1_abs, hb2_abs]
    exact div_lt_div_of_pos_right hb_lt ha_pos
  exact one_div_lt_one_div_of_lt (logb_pos (by norm_num) hq1)
    (logb_lt_logb (by norm_num) (zero_lt_one.trans hq1) hlt_abs)

/-- Increasing the denominators `b k` with fixed numerators `0 < |a k| < b₁ k` weakly decreases
`lehmerMeasure`. -/
theorem lehmerMeasure_le_of_denom_le {N : ℕ} {a : Fin N → ℤ} {b₁ b₂ : Fin N → ℕ}
    (hab : ∀ k, 0 < |a k| ∧ |a k| < (b₁ k : ℤ)) (hle : ∀ k, b₁ k ≤ b₂ k) :
    lehmerMeasure a b₂ ≤ lehmerMeasure a b₁ :=
  Finset.sum_le_sum fun k _ ↦
    one_div_logb_ten_le_of_denom_le (hab k).1 (hab k).2 (hle k)

/-- Increasing every denominator `b k` weakly and at least one denominator strictly (with fixed
numerators `0 < |a k| < b₁ k`) strictly decreases `lehmerMeasure`. -/
theorem lehmerMeasure_lt_of_denom_lt {N : ℕ} {a : Fin N → ℤ} {b₁ b₂ : Fin N → ℕ}
    (hab : ∀ k, 0 < |a k| ∧ |a k| < (b₁ k : ℤ))
    (hle : ∀ k, b₁ k ≤ b₂ k) (hlt : ∃ k, b₁ k < b₂ k) :
    lehmerMeasure a b₂ < lehmerMeasure a b₁ := by
  obtain ⟨k₀, hk₀⟩ := hlt
  exact Finset.sum_lt_sum
    (fun k _ ↦ one_div_logb_ten_le_of_denom_le (hab k).1 (hab k).2 (hle k))
    ⟨k₀, Finset.mem_univ k₀, one_div_logb_ten_lt_of_denom_lt (hab k₀).1 (hab k₀).2 hk₀⟩

/-- Machin's formula `[5, 239]` has strictly smaller Lehmer measure than Hutton's formula
`[3, 7]`. -/
theorem lehmerMeasure_machin_lt_hutton :
    lehmerMeasure ![1, 1] ![5, 239] < lehmerMeasure ![1, 1] ![3, 7] :=
  lehmerMeasure_lt_of_denom_lt (by decide) (by decide) ⟨0, by decide⟩

/-- Hutton's formula `[3, 7]` has strictly smaller Lehmer measure than Hermann's formula
`[2, 7]`. -/
theorem lehmerMeasure_hutton_lt_hermann :
    lehmerMeasure ![1, 1] ![3, 7] < lehmerMeasure ![1, 1] ![2, 7] :=
  lehmerMeasure_lt_of_denom_lt (by decide) (by decide) ⟨0, by decide⟩

/-- Hermann's formula `[2, 7]` has strictly smaller Lehmer measure than Euler's formula
`[2, 3]`. -/
theorem lehmerMeasure_hermann_lt_euler :
    lehmerMeasure ![1, 1] ![2, 7] < lehmerMeasure ![1, 1] ![2, 3] :=
  lehmerMeasure_lt_of_denom_lt (by decide) (by decide) ⟨1, by decide⟩

end Papers.arxiv_2302_00154
