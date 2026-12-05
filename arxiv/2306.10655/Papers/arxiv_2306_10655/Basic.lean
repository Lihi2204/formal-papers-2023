module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v4, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Analytic.SingularityTransfer
import PaperLib.Combinatorics.Enumerative.Stirling
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Hypergeometric Factors, `tCoeff` Expansion, and Strict-Partition Sums (`arXiv:2306.10655v4`)

Foundational hypergeometric factors $F_j(\alpha, \gamma)$, partial-fraction representation,
Stirling power-sum identity, large-$j$ asymptotic `tCoeff` expansion, and strict-partition sums
from N. S. Witte, *An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function
and its Probabilistic Origins* (`2f1_products_v-4.tex`,
`arXiv:2306.10655v4`).

## Main declarations

- `hypergeomFactor`, `hypergeomFactor_def`, `hypergeomFactor_zero`,
  `hypergeomFactor_alpha_zero`, `hasSum_ascPochhammer_div_factorial_mul_pow`,
  `hasSum_hypergeomFactor`, `hypergeomFactor_eq_tsum_parFrac`,
  `hypergeomFactor_pos`, `strictMono_hypergeomFactor`,
  `hypergeomFactor_lt_one_sub_rpow_neg`, `hypergeomFactor_le_one_sub_rpow_neg`:
  hypergeometric factors $F_j$, partial-fraction representation, positivity, strict monotonicity,
  and upper bound.
- `hasSum_power_mul_ascPochhammer`, `tsum_power_mul_ascPochhammer`:
  Stirling second-kind evaluation of power-weighted rising-factorial series.
- `tCoeff`, `tCoeff_def`, `tCoeff_zero`,
  `tCoeff_alpha_zero_succ`, `tCoeff_alpha_zero`,
  `hasSum_tCoeff_series`, `tCoeff_eq_tsum`,
  `neg_one_pow_mul_tCoeff_pos`, `tCoeff_ne_zero`, `abs_tCoeff_eq`,
  `tCoeff_even_pos`, `tCoeff_odd_neg`,
  `tCoeff_one`--`tCoeff_six`,
  `hasSum_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff`,
  `one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff_eq`,
  `abs_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff_le`,
  `isBigO_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff`: asymptotic expansion
  coefficients $t_n(\alpha, \gamma)$, sign alternation, low-order formulas, and remainder bounds.
- `strictPartSum`, `strictPartSum_def`, `strictPartSum_zero_right`,
  `strictPartSum_zero_left`, `strictPartSum_succ`,
  `strictPartSum_succ_of_le`, `strictPartSum_succ_of_succ_le`,
  `strictPartSum_succ_self`, `strictPartSum_eq_of_le`,
  `strictPartSum_eq_zero_of_lt`, `strictPartSum_congr`,
  `prod_one_add_mul_pow_eq_sum_strictPartSum`: strict-partition sums and finite product
  expansion.

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v4`):
- `\label{F-defn}`, `\label{F-ParFrac}`: `hypergeomFactor`,
  `hasSum_hypergeomFactor`, `hypergeomFactor_eq_tsum_parFrac`,
  `hypergeomFactor_pos`, `strictMono_hypergeomFactor`,
  `hypergeomFactor_lt_one_sub_rpow_neg`.
- `\label{PowerSum2StirlingSum}`, `\label{PowerSum}`: `hasSum_power_mul_ascPochhammer`,
  `tsum_power_mul_ascPochhammer`.
- `\label{tDefn}`, `\label{t1}`--`\label{t6}`, `\label{AsypmtoticFj}`:
  `tCoeff`, `hasSum_tCoeff_series`, `tCoeff_eq_tsum`,
  `neg_one_pow_mul_tCoeff_pos`, `tCoeff_one`--`tCoeff_six`,
  `isBigO_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_10655

open Filter Asymptotics
open scoped Topology

/-! ### Hypergeometric factors and partial-fraction expansion -/

/-- The Gauss hypergeometric factor
$F_j(\alpha, \gamma) := {}_2\mathrm{F}_1(\gamma, j\gamma; 1 + j\gamma; \alpha)$. -/
noncomputable def hypergeomFactor (α γ : ℝ) (j : ℕ) : ℝ :=
  ordinaryHypergeometric γ ((j : ℝ) * γ) (1 + (j : ℝ) * γ) α

/-- Unfolding identity for `hypergeomFactor`. -/
theorem hypergeomFactor_def (α γ : ℝ) (j : ℕ) :
    hypergeomFactor α γ j = ordinaryHypergeometric γ ((j : ℝ) * γ) (1 + (j : ℝ) * γ) α := rfl

private lemma ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    (ascPochhammer R n).eval r = ∏ j ∈ Finset.range n, (r + (j : R)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma ascPochhammer_eval_add {R : Type*} [CommSemiring R] (l i : ℕ) (r : R) :
    (ascPochhammer R (l + i)).eval r =
      (ascPochhammer R l).eval r * (ascPochhammer R i).eval (r + l) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]; push_cast; ring

private lemma ascPochhammer_eval_nonneg {γ : ℝ} (hγ : 0 < γ) (l : ℕ) :
    0 ≤ (ascPochhammer ℝ l).eval γ := by
  rw [ascPochhammer_eval_eq_prod_range]; exact Finset.prod_nonneg fun k _ ↦ by positivity

@[simp, grind =]
theorem hypergeomFactor_zero (α γ : ℝ) : hypergeomFactor α γ 0 = 1 := by
  rw [hypergeomFactor_def, Nat.cast_zero, zero_mul, add_zero, ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single (L := .unconditional ℕ) 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hz : (ascPochhammer ℝ (m + 1)).eval (0 : ℝ) = 0 :=
      (ascPochhammer_eval_eq_zero_iff (m + 1) (0 : ℝ)).2 ⟨0, Nat.succ_pos m, by simp⟩
    simp [hz]

@[simp, grind =]
theorem hypergeomFactor_alpha_zero (γ : ℝ) (j : ℕ) : hypergeomFactor 0 γ j = 1 := by
  rw [hypergeomFactor_def, ordinaryHypergeometric_zero]

/-- For `|α| < 1` and any `γ : ℝ`, `∑' k, α ^ k * ((ascPochhammer ℝ k).eval γ / k!)`
converges to `(1 - α) ^ (-γ)`. -/
theorem hasSum_ascPochhammer_div_factorial_mul_pow {α γ : ℝ} (hα : |α| < 1) :
    HasSum (fun k : ℕ ↦ α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)))
      ((1 - α) ^ (-γ)) := by
  have hmem : α ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
    exact hα
  have hfps := (Real.hasFPowerSeriesOnBall_one_div_one_sub_rpow_multichoose γ).hasSum hmem
  rw [zero_add, one_div, ← Real.rpow_neg (sub_pos.mpr (abs_lt.mp hα).2).le] at hfps
  refine hfps.congr_fun fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    Ring.multichoose_eq_prod_range_div_factorial, ← ascPochhammer_eval_eq_prod_range]
  ring

private lemma ascPochhammer_eval_div_succ {x : ℝ} (hx : 0 < x) (l : ℕ) :
    (ascPochhammer ℝ l).eval x / (ascPochhammer ℝ l).eval (1 + x) = x / (x + l) := by
  have hstep : x * (ascPochhammer ℝ l).eval (1 + x) = (ascPochhammer ℝ l).eval x * (x + l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← mul_assoc, ih]; push_cast; ring
  have hden : (ascPochhammer ℝ l).eval (1 + x) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  rw [div_eq_div_iff hden (by positivity)]; linarith

private lemma parFrac_le_one {γ : ℝ} (hγ : 0 < γ) {j : ℕ} (hj : j ≠ 0) (l : ℕ) :
    0 ≤ (j : ℝ) / ((j : ℝ) + (l : ℝ) * γ⁻¹) ∧ (j : ℝ) / ((j : ℝ) + (l : ℝ) * γ⁻¹) ≤ 1 := by
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  have hl : 0 ≤ (l : ℝ) * γ⁻¹ := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hγ.le)
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private lemma hypergeomFactor_term_eq_parFrac {α γ : ℝ} (hγ : 0 < γ) {j : ℕ} (hj : j ≠ 0)
    (l : ℕ) :
    ((l.factorial : ℝ)⁻¹ * (ascPochhammer ℝ l).eval γ * (ascPochhammer ℝ l).eval ((j : ℝ) * γ) *
        ((ascPochhammer ℝ l).eval (1 + (j : ℝ) * γ))⁻¹) • α ^ l =
      α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        ((j : ℝ) / ((j : ℝ) + (l : ℝ) * γ⁻¹)) := by
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  have hdiv := ascPochhammer_eval_div_succ (mul_pos hjpos hγ) l
  have hfrac : ((j : ℝ) * γ) / ((j : ℝ) * γ + l) = (j : ℝ) / ((j : ℝ) + (l : ℝ) * γ⁻¹) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; field_simp
  rw [smul_eq_mul]
  calc
    _ = α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
          ((ascPochhammer ℝ l).eval ((j : ℝ) * γ) /
            (ascPochhammer ℝ l).eval (1 + (j : ℝ) * γ)) := by ring
    _ = _ := by rw [hdiv, hfrac]

/-- Partial-fraction expansion (`HasSum` form) of `hypergeomFactor α γ j` for `|α| < 1`, `0 < γ`,
and `j ≠ 0`. -/
theorem hasSum_hypergeomFactor {α γ : ℝ} (hα : |α| < 1) (hγ : 0 < γ) {j : ℕ} (hj : j ≠ 0) :
    HasSum (fun l : ℕ ↦ α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        ((j : ℝ) / ((j : ℝ) + (l : ℝ) * γ⁻¹))) (hypergeomFactor α γ j) := by
  have hdom :=
    (hasSum_ascPochhammer_div_factorial_mul_pow (α := |α|) (γ := γ) (by simpa using hα)).summable
  have hsum : Summable (fun l : ℕ ↦ α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
      ((j : ℝ) / ((j : ℝ) + (l : ℝ) * γ⁻¹))) := by
    refine hdom.of_norm_bounded fun l ↦ ?_
    have hfac_nn := div_nonneg (ascPochhammer_eval_nonneg hγ l) (Nat.cast_nonneg l.factorial)
    obtain ⟨hpf0, hpf1⟩ := parFrac_le_one hγ hj l
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hfac_nn, abs_of_nonneg hpf0]
    exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (abs_nonneg α) l) hfac_nn) hpf1
  have heq : hypergeomFactor α γ j = ∑' l : ℕ, α ^ l *
      ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * ((j : ℝ) / ((j : ℝ) + (l : ℝ) * γ⁻¹)) := by
    rw [hypergeomFactor_def, ordinaryHypergeometric_eq_tsum]
    exact tsum_congr (hypergeomFactor_term_eq_parFrac hγ hj)
  rw [heq]; exact hsum.hasSum

/-- Partial-fraction representation of `hypergeomFactor α γ j` for `|α| < 1`, `0 < γ`,
and `j ≠ 0`. -/
theorem hypergeomFactor_eq_tsum_parFrac {α γ : ℝ} (hα : |α| < 1) (hγ : 0 < γ) {j : ℕ}
    (hj : j ≠ 0) :
    hypergeomFactor α γ j = ∑' l : ℕ, α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        ((j : ℝ) / ((j : ℝ) + (l : ℝ) * γ⁻¹)) :=
  (hasSum_hypergeomFactor hα hγ hj).tsum_eq.symm

private lemma hypergeomFactor_parFrac_term_nonneg {α γ : ℝ} (hα0 : 0 ≤ α) (hγ : 0 < γ)
    {j : ℕ} (hj : j ≠ 0) (l : ℕ) :
    0 ≤ α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
      ((j : ℝ) / ((j : ℝ) + (l : ℝ) * γ⁻¹)) :=
  mul_nonneg (mul_nonneg (pow_nonneg hα0 l)
    (div_nonneg (ascPochhammer_eval_nonneg hγ l) (Nat.cast_nonneg _))) (parFrac_le_one hγ hj l).1

/-- For `0 ≤ α < 1` and `0 < γ`, every `hypergeomFactor α γ j` is strictly positive. -/
theorem hypergeomFactor_pos {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) (j : ℕ) :
    0 < hypergeomFactor α γ j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hsum := hasSum_hypergeomFactor (abs_lt.mpr ⟨by linarith, hα1⟩) hγ hj
    have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have h0 : 0 < α ^ 0 * ((ascPochhammer ℝ 0).eval γ / ((0 : ℕ).factorial : ℝ)) *
        ((j : ℝ) / ((j : ℝ) + (0 : ℕ) * γ⁻¹)) := by simp [hjpos.ne']
    exact h0.trans_le ((hsum.summable.le_tsum 0
      (fun l _ ↦ hypergeomFactor_parFrac_term_nonneg hα0 hγ hj l)).trans_eq hsum.tsum_eq)

/-- For `0 < α < 1` and `0 < γ`, `j ↦ hypergeomFactor α γ j` is strictly increasing. -/
theorem strictMono_hypergeomFactor {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    StrictMono (hypergeomFactor α γ) := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hs1 := hasSum_hypergeomFactor hαabs hγ (Nat.succ_ne_zero j)
  rcases eq_or_ne j 0 with rfl | hj
  · rw [hypergeomFactor_zero, ← hs1.tsum_eq]
    have h1 : 1 < ∑ l ∈ Finset.range 2, α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + (l : ℝ) * γ⁻¹)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hterm1 : 0 < α * γ * (1 / (1 + γ⁻¹)) := by positivity
      simpa using hterm1
    exact h1.trans_le (hs1.summable.sum_le_tsum (Finset.range 2)
      (fun l _ ↦ hypergeomFactor_parFrac_term_nonneg hα0.le hγ one_ne_zero l))
  · have hs0 := hasSum_hypergeomFactor hαabs hγ hj
    have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    rw [← hs0.tsum_eq, ← hs1.tsum_eq]
    refine hs0.summable.tsum_lt_tsum (fun l ↦ ?_) (i := 1) ?_ hs1.summable
    · have hfac := mul_nonneg (pow_nonneg hα0.le l)
        (div_nonneg (ascPochhammer_eval_nonneg hγ l) (Nat.cast_nonneg l.factorial))
      have hpf : (j : ℝ) / ((j : ℝ) + (l : ℝ) * γ⁻¹) ≤
          ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) + (l : ℝ) * γ⁻¹) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
        have hl : 0 ≤ (l : ℝ) * γ⁻¹ := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hγ.le)
        nlinarith
      exact mul_le_mul_of_nonneg_left hpf hfac
    · have hfac : 0 < α ^ 1 * ((ascPochhammer ℝ 1).eval γ / ((1 : ℕ).factorial : ℝ)) := by
        simpa using mul_pos hα0 hγ
      have hpf_lt : (j : ℝ) / ((j : ℝ) + (1 : ℕ) * γ⁻¹) <
          ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) + (1 : ℕ) * γ⁻¹) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith [inv_pos.mpr hγ]
      exact mul_lt_mul_of_pos_left hpf_lt hfac

/-- For `0 < α < 1` and `0 < γ`, `hypergeomFactor α γ j < (1 - α) ^ (-γ)`. -/
theorem hypergeomFactor_lt_one_sub_rpow_neg {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (j : ℕ) : hypergeomFactor α γ j < (1 - α) ^ (-γ) := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  rcases eq_or_ne j 0 with rfl | hj
  · rw [hypergeomFactor_zero, Real.rpow_neg (sub_pos.mpr hα1).le, ← one_div]
    exact one_lt_one_div (Real.rpow_pos_of_pos (sub_pos.mpr hα1) γ)
      (Real.rpow_lt_one (sub_pos.mpr hα1).le (by linarith) hγ)
  · have hsF := hasSum_hypergeomFactor hαabs hγ hj
    have hsB := hasSum_ascPochhammer_div_factorial_mul_pow (γ := γ) hαabs
    have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    rw [← hsF.tsum_eq, ← hsB.tsum_eq]
    refine hsF.summable.tsum_lt_tsum (fun l ↦ ?_) (i := 1) ?_ hsB.summable
    · exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hα0.le l)
        (div_nonneg (ascPochhammer_eval_nonneg hγ l) (Nat.cast_nonneg l.factorial)))
        (parFrac_le_one hγ hj l).2
    · have hfac : 0 < α ^ 1 * ((ascPochhammer ℝ 1).eval γ / ((1 : ℕ).factorial : ℝ)) := by
        simpa using mul_pos hα0 hγ
      have hpf_lt : (j : ℝ) / ((j : ℝ) + (1 : ℕ) * γ⁻¹) < 1 := by
        rw [div_lt_one (by positivity)]; push_cast; linarith [inv_pos.mpr hγ]
      exact mul_lt_of_lt_one_right hfac hpf_lt

/-- For `0 ≤ α < 1` and `0 < γ`, `hypergeomFactor α γ j ≤ (1 - α) ^ (-γ)`. -/
theorem hypergeomFactor_le_one_sub_rpow_neg {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (j : ℕ) : hypergeomFactor α γ j ≤ (1 - α) ^ (-γ) := by
  rcases hα0.eq_or_lt with rfl | hαpos
  · simp
  · exact (hypergeomFactor_lt_one_sub_rpow_neg hαpos hα1 hγ j).le

/-! ### Stirling power-sum identity -/

private lemma hasSum_stirling_shift {α γ : ℝ} (hα : |α| < 1) (l : ℕ) :
    HasSum (fun k : ℕ ↦ if k < l then 0
        else α ^ k * ((ascPochhammer ℝ k).eval γ / ((k - l).factorial : ℝ)))
      ((1 - α) ^ (-γ) * ((ascPochhammer ℝ l).eval γ * (α / (1 - α)) ^ l)) := by
  let g : ℕ → ℝ := fun k ↦
    if k < l then 0 else α ^ k * ((ascPochhammer ℝ k).eval γ / ((k - l).factorial : ℝ))
  have hsum_zero : ∑ k ∈ Finset.range l, g k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [g, Finset.mem_range.mp hk]
  rw [← hasSum_nat_add_iff' l, hsum_zero, sub_zero]
  have hshift : (fun i : ℕ ↦ g (i + l)) = fun i : ℕ ↦ (α ^ l * (ascPochhammer ℝ l).eval γ) *
      (α ^ i * ((ascPochhammer ℝ i).eval (γ + l) / (i.factorial : ℝ))) := by
    funext i; simp only [g, show ¬ i + l < l by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [add_comm i l, ascPochhammer_eval_add, pow_add]; ring
  rw [hshift]
  have hinner := (hasSum_ascPochhammer_div_factorial_mul_pow (γ := γ + l) hα).mul_left
    (α ^ l * (ascPochhammer ℝ l).eval γ)
  have hpos : 0 < 1 - α := sub_pos.mpr (abs_lt.mp hα).2
  have hlim : (α ^ l * (ascPochhammer ℝ l).eval γ) * (1 - α) ^ (-(γ + (l : ℝ))) =
      (1 - α) ^ (-γ) * ((ascPochhammer ℝ l).eval γ * (α / (1 - α)) ^ l) := by
    rw [show -(γ + (l : ℝ)) = -γ + (-(l : ℝ)) by ring, Real.rpow_add hpos,
      Real.rpow_neg hpos.le, Real.rpow_neg hpos.le, Real.rpow_natCast, div_pow]; ring
  rwa [hlim] at hinner

/-- For `|α| < 1`, any `γ : ℝ`, and `m : ℕ`,
`∑' k, α ^ k * ((ascPochhammer ℝ k).eval γ / k!) * k ^ m` evaluates to a finite Stirling sum. -/
theorem hasSum_power_mul_ascPochhammer {α γ : ℝ} (hα : |α| < 1) (m : ℕ) :
    HasSum (fun k : ℕ ↦ α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)) * (k : ℝ) ^ m)
      ((1 - α) ^ (-γ) * ∑ l ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m l : ℝ) * (ascPochhammer ℝ l).eval γ * (α / (1 - α)) ^ l) := by
  have htot := hasSum_sum fun l (_ : l ∈ Finset.range (m + 1)) ↦
    (hasSum_stirling_shift (γ := γ) hα l).mul_left (Nat.stirlingSecond m l : ℝ)
  have hfun : (fun k : ℕ ↦ ∑ l ∈ Finset.range (m + 1), (Nat.stirlingSecond m l : ℝ) *
        (if k < l then 0 else α ^ k * ((ascPochhammer ℝ k).eval γ / ((k - l).factorial : ℝ)))) =
      fun k : ℕ ↦ α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)) * (k : ℝ) ^ m := by
    funext k
    rw [TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval m (k : ℝ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [descPochhammer_eval_eq_descFactorial]
    by_cases hkl : k < l
    · simp [hkl, Nat.descFactorial_eq_zero_iff_lt.mpr hkl]
    · have hfac : ((k - l).factorial : ℝ) * (k.descFactorial l : ℝ) = (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial (Nat.le_of_not_lt hkl)
      have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hklfac : ((k - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - l).factorial_ne_zero
      simp only [hkl, ↓reduceIte]
      have hdiv : ((k - l).factorial : ℝ)⁻¹ = (k.descFactorial l : ℝ) / (k.factorial : ℝ) := by
        field_simp; exact hfac.symm
      rw [div_eq_mul_inv, hdiv]; ring
  have hsum_eq : (∑ l ∈ Finset.range (m + 1), (Nat.stirlingSecond m l : ℝ) *
        ((1 - α) ^ (-γ) * ((ascPochhammer ℝ l).eval γ * (α / (1 - α)) ^ l))) =
      (1 - α) ^ (-γ) * ∑ l ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m l : ℝ) * (ascPochhammer ℝ l).eval γ * (α / (1 - α)) ^ l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfun, hsum_eq] at htot; exact htot

/-- Evaluation of `∑' k, α ^ k * ((ascPochhammer ℝ k).eval γ / k!) * k ^ m` for `|α| < 1`. -/
theorem tsum_power_mul_ascPochhammer {α γ : ℝ} (hα : |α| < 1) (m : ℕ) :
    ∑' k : ℕ, α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)) * (k : ℝ) ^ m =
      (1 - α) ^ (-γ) * ∑ l ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m l : ℝ) * (ascPochhammer ℝ l).eval γ * (α / (1 - α)) ^ l :=
  (hasSum_power_mul_ascPochhammer hα m).tsum_eq

/-! ### Asymptotic expansion coefficients `tCoeff` and `AsypmtoticFj` -/

/-- The `n`-th large-$j$ asymptotic expansion coefficient $t_n(\alpha, \gamma)$ of
$(1 - \alpha)^{\gamma} F_j(\alpha, \gamma)$. -/
noncomputable def tCoeff (α γ : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * ∑ i ∈ Finset.range (n + 1),
    (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i

/-- Unfolding identity for `tCoeff`. -/
theorem tCoeff_def (α γ : ℝ) (n : ℕ) :
    tCoeff α γ n = (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * ∑ i ∈ Finset.range (n + 1),
      (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i := rfl

@[simp, grind =]
theorem tCoeff_zero (α γ : ℝ) : tCoeff α γ 0 = 1 := by simp [tCoeff_def]

@[simp, grind =]
theorem tCoeff_alpha_zero_succ (γ : ℝ) (n : ℕ) : tCoeff 0 γ (n + 1) = 0 := by
  rw [tCoeff_def]
  have hsum : ∑ i ∈ Finset.range (n + 2), (Nat.stirlingSecond (n + 1) i : ℝ) *
      (ascPochhammer ℝ i).eval γ * ((0 : ℝ) / (1 - 0)) ^ i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      cases i with | zero => simp | succ i => simp [zero_pow (Nat.succ_ne_zero i)]
  rw [hsum, mul_zero]

/-- For `n ≠ 0`, `tCoeff 0 γ n = 0`. -/
theorem tCoeff_alpha_zero (γ : ℝ) {n : ℕ} (hn : n ≠ 0) : tCoeff 0 γ n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact tCoeff_alpha_zero_succ γ m

/-- Series representation (`HasSum` form) of `tCoeff α γ n` for `|α| < 1`. -/
theorem hasSum_tCoeff_series {α γ : ℝ} (hα : |α| < 1) (n : ℕ) :
    HasSum (fun l : ℕ ↦ (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (1 - α) ^ γ *
        ((l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l))
      (tCoeff α γ n) := by
  have hpos : 0 < 1 - α := sub_pos.mpr (abs_lt.mp hα).2
  have hbase := (hasSum_power_mul_ascPochhammer (γ := γ) hα n).mul_left
    ((-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (1 - α) ^ γ)
  have hrpow : (1 - α) ^ γ * (1 - α) ^ (-γ) = 1 := by
    rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
  have h_eq : (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (1 - α) ^ γ * ((1 - α) ^ (-γ) *
        ∑ i ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i) =
      tCoeff α γ n := by
    rw [tCoeff_def]
    calc
      _ = (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * ((1 - α) ^ γ * (1 - α) ^ (-γ)) *
            ∑ i ∈ Finset.range (n + 1),
              (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i := by
          ring
      _ = _ := by rw [hrpow, mul_one]
  rw [h_eq] at hbase; exact hbase.congr_fun fun l ↦ by ring

/-- Convergent series identity for `tCoeff α γ n` when `|α| < 1`. -/
theorem tCoeff_eq_tsum {α γ : ℝ} (hα : |α| < 1) (n : ℕ) :
    tCoeff α γ n = (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (1 - α) ^ γ *
      ∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l := by
  rw [← (hasSum_tCoeff_series hα n).tsum_eq, tsum_mul_left]

/-- For `0 < α < 1` and `0 < γ`, `(-1) ^ n * tCoeff α γ n` is strictly positive. -/
theorem neg_one_pow_mul_tCoeff_pos {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * tCoeff α γ n := by
  rw [tCoeff_def, ← mul_assoc,
    show (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (γ ^ n)⁻¹) = (γ ^ n)⁻¹ by
      rw [← mul_assoc, ← mul_pow]; simp]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have htop : 0 < (Nat.stirlingSecond n n : ℝ) * (ascPochhammer ℝ n).eval γ *
      (α / (1 - α)) ^ n := by
    have hpoch : 0 < (ascPochhammer ℝ n).eval γ := by
      rw [ascPochhammer_eval_eq_prod_range]; exact Finset.prod_pos fun k _ ↦ by positivity
    rw [Nat.stirlingSecond_self, Nat.cast_one, one_mul]
    exact mul_pos hpoch (pow_pos (div_pos hα0 h1α) n)
  have hsum_pos : 0 < ∑ i ∈ Finset.range (n + 1),
      (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i :=
    htop.trans_le (Finset.single_le_sum (fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (ascPochhammer_eval_nonneg hγ i)) (pow_nonneg (div_nonneg hα0.le h1α.le) i))
      (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  exact mul_pos (inv_pos.mpr (pow_pos hγ n)) hsum_pos

/-- For `0 < α < 1` and `0 < γ`, every `tCoeff α γ n` is nonzero. -/
theorem tCoeff_ne_zero {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (n : ℕ) :
    tCoeff α γ n ≠ 0 :=
  right_ne_zero_of_mul (neg_one_pow_mul_tCoeff_pos hα0 hα1 hγ n).ne'

/-- For `0 < α < 1` and `0 < γ`, `|tCoeff α γ n| = (-1) ^ n * tCoeff α γ n`. -/
theorem abs_tCoeff_eq {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (n : ℕ) :
    |tCoeff α γ n| = (-1 : ℝ) ^ n * tCoeff α γ n := by
  have hpos := neg_one_pow_mul_tCoeff_pos hα0 hα1 hγ n
  have hsign : tCoeff α γ n = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * tCoeff α γ n) := by
    rw [← mul_assoc, ← mul_pow]; simp
  conv_lhs => rw [hsign]
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]

/-- For `0 < α < 1` and `0 < γ`, even-indexed coefficients `tCoeff α γ (2 * k)` are positive. -/
theorem tCoeff_even_pos {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (k : ℕ) :
    0 < tCoeff α γ (2 * k) := by
  simpa [pow_mul] using neg_one_pow_mul_tCoeff_pos hα0 hα1 hγ (2 * k)

/-- For `0 < α < 1` and `0 < γ`, odd-indexed coefficients `tCoeff α γ (2 * k + 1)` are
negative. -/
theorem tCoeff_odd_neg {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (k : ℕ) :
    tCoeff α γ (2 * k + 1) < 0 := by
  have h := neg_one_pow_mul_tCoeff_pos hα0 hα1 hγ (2 * k + 1)
  have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hneg, neg_one_mul] at h; linarith

private lemma tCoeff_one_sub_pow_mul {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) (n : ℕ) :
    (1 - α) ^ (n + 1) * γ ^ n * tCoeff α γ (n + 1) =
      (-1 : ℝ) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond (n + 1) (k + 1) : ℝ) *
        (ascPochhammer ℝ k).eval (γ + 1) * α ^ (k + 1) * (1 - α) ^ (n - k) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [tCoeff_def]
  have hpow : (1 - α) ^ (n + 1) * γ ^ n * ((-1 : ℝ) ^ (n + 1) * (γ ^ (n + 1))⁻¹) =
      (-1 : ℝ) ^ (n + 1) * ((1 - α) ^ (n + 1) * γ⁻¹) := by rw [pow_succ γ n]; field_simp
  rw [← mul_assoc, hpow, mul_assoc]
  refine congrArg ((-1 : ℝ) ^ (n + 1) * ·) ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1α_split : (1 - α) ^ (n + 1) = (1 - α) ^ (n - k) * (1 - α) ^ (k + 1) := by
    rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
  have hpoch : (ascPochhammer ℝ (k + 1)).eval γ = γ * (ascPochhammer ℝ k).eval (γ + 1) := by
    rw [add_comm k 1, ascPochhammer_eval_add 1 k γ]; simp
  rw [div_pow, h1α_split, hpoch]
  have h1αk : (1 - α) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) h1α
  field_simp

/-- Explicit formula for `tCoeff α γ 1` when `α ≠ 1` and `γ ≠ 0`. -/
theorem tCoeff_one {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) : (1 - α) * tCoeff α γ 1 = -α := by
  have h := tCoeff_one_sub_pow_mul hα hγ 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond,
    ascPochhammer_zero, Polynomial.eval_one] at h
  norm_num at h; linarith

/-- Explicit formula for `tCoeff α γ 2` when `α ≠ 1` and `γ ≠ 0`. -/
theorem tCoeff_two {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) :
    (1 - α) ^ 2 * γ * tCoeff α γ 2 = α ^ 2 * γ + α := by
  have h := tCoeff_one_sub_pow_mul hα hγ 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond,
    ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one] at h
  norm_num at h; linarith

/-- Explicit formula for `tCoeff α γ 3` when `α ≠ 1` and `γ ≠ 0`. -/
theorem tCoeff_three {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) :
    (1 - α) ^ 3 * γ ^ 2 * tCoeff α γ 3 = -(α ^ 3 * γ ^ 2 + α ^ 2 * (3 * γ + 1) + α) := by
  have h := tCoeff_one_sub_pow_mul hα hγ 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond,
    ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one] at h
  norm_num at h; linarith

/-- Explicit formula for `tCoeff α γ 4` when `α ≠ 1` and `γ ≠ 0`. -/
theorem tCoeff_four {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) :
    (1 - α) ^ 4 * γ ^ 3 * tCoeff α γ 4 =
      α ^ 4 * γ ^ 3 + α ^ 3 * (6 * γ ^ 2 + 4 * γ + 1) + α ^ 2 * (7 * γ + 4) + α := by
  have h := tCoeff_one_sub_pow_mul hα hγ 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond,
    ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one] at h
  norm_num at h; linarith

/-- Explicit formula for `tCoeff α γ 5` when `α ≠ 1` and `γ ≠ 0`. -/
theorem tCoeff_five {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) :
    (1 - α) ^ 5 * γ ^ 4 * tCoeff α γ 5 =
      -(α ^ 5 * γ ^ 4 + α ^ 4 * (10 * γ ^ 3 + 10 * γ ^ 2 + 5 * γ + 1) +
        α ^ 3 * (25 * γ ^ 2 + 30 * γ + 11) + α ^ 2 * (15 * γ + 11) + α) := by
  have h := tCoeff_one_sub_pow_mul hα hγ 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond,
    ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one] at h
  norm_num at h; linarith

/-- Explicit formula for `tCoeff α γ 6` when `α ≠ 1` and `γ ≠ 0`. -/
theorem tCoeff_six {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) :
    (1 - α) ^ 6 * γ ^ 5 * tCoeff α γ 6 =
      α ^ 6 * γ ^ 5 + α ^ 5 * (15 * γ ^ 4 + 20 * γ ^ 3 + 15 * γ ^ 2 + 6 * γ + 1) +
        α ^ 4 * (65 * γ ^ 3 + 120 * γ ^ 2 + 91 * γ + 26) +
        α ^ 3 * (90 * γ ^ 2 + 146 * γ + 66) + α ^ 2 * (31 * γ + 26) + α := by
  have h := tCoeff_one_sub_pow_mul hα hγ 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.stirlingSecond,
    ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one] at h
  norm_num at h; linarith

private lemma parFrac_geom_trunc {γ : ℝ} (hγ : 0 < γ) {j : ℕ} (hj : j ≠ 0) (k M : ℕ) :
    (j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹) -
        ∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n * ((k : ℝ) / ((j : ℝ) * γ)) ^ n =
      (-1 : ℝ) ^ (M + 1) * ((k : ℝ) / ((j : ℝ) * γ)) ^ (M + 1) *
        ((j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹)) := by
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  let r : ℝ := -(k : ℝ) / ((j : ℝ) * γ)
  have h1r : 1 - r = ((j : ℝ) + (k : ℝ) * γ⁻¹) / (j : ℝ) := by dsimp [r]; field_simp; ring
  have h1r_ne : 1 - r ≠ 0 := by rw [h1r]; positivity
  have hpow : ∀ n : ℕ, r ^ n = (-1 : ℝ) ^ n * ((k : ℝ) / ((j : ℝ) * γ)) ^ n := fun n ↦ by
    dsimp [r]; rw [neg_div, neg_eq_neg_one_mul, mul_pow]
  simp_rw [← hpow]
  have hinv : (j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹) = (1 - r)⁻¹ := by rw [h1r, inv_div]
  rw [hinv]; apply mul_left_cancel₀ h1r_ne
  rw [mul_sub, mul_inv_cancel₀ h1r_ne, mul_comm (1 - r) (∑ n ∈ Finset.range (M + 1), r ^ n),
    geom_sum_mul_neg]
  field_simp; ring

/-- Exact `HasSum` remainder expansion for `(1 - α) ^ γ * hypergeomFactor α γ j` truncated at
order `M`, valid for `|α| < 1`, `0 < γ`, and `j ≠ 0`. -/
theorem hasSum_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff {α γ : ℝ} (hα : |α| < 1)
    (hγ : 0 < γ) (M : ℕ) {j : ℕ} (hj : j ≠ 0) :
    HasSum (fun k : ℕ ↦ (1 - α) ^ γ * (α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)) *
          ((-1 : ℝ) ^ (M + 1) * ((k : ℝ) / ((j : ℝ) * γ)) ^ (M + 1) *
            ((j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹)))))
      ((1 - α) ^ γ * hypergeomFactor α γ j -
        ∑ n ∈ Finset.range (M + 1), tCoeff α γ n * (j : ℝ)⁻¹ ^ n) := by
  have hpos : 0 < 1 - α := sub_pos.mpr (abs_lt.mp hα).2
  have hrpow : (1 - α) ^ γ * (1 - α) ^ (-γ) = 1 := by
    rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
  have hF := (hasSum_hypergeomFactor hα hγ hj).mul_left ((1 - α) ^ γ)
  have hT := hasSum_sum fun n (_ : n ∈ Finset.range (M + 1)) ↦ by
    have hs := (hasSum_power_mul_ascPochhammer (γ := γ) hα n).mul_left
      ((1 - α) ^ γ * (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (j : ℝ)⁻¹ ^ n)
    have hfun : (fun k : ℕ ↦ (1 - α) ^ γ * (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (j : ℝ)⁻¹ ^ n *
          (α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)) * (k : ℝ) ^ n)) =
        fun k : ℕ ↦ (1 - α) ^ γ * (α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)) *
          ((-1 : ℝ) ^ n * ((k : ℝ) / ((j : ℝ) * γ)) ^ n)) := by funext k; rw [div_pow]; ring
    have h1 : (1 - α) ^ γ * (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (j : ℝ)⁻¹ ^ n * (1 - α) ^ (-γ) =
        (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (j : ℝ)⁻¹ ^ n := by
      calc
        _ = ((1 - α) ^ γ * (1 - α) ^ (-γ)) * ((-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (j : ℝ)⁻¹ ^ n) := by ring
        _ = _ := by rw [hrpow, one_mul]
    have hlim : (1 - α) ^ γ * (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (j : ℝ)⁻¹ ^ n * ((1 - α) ^ (-γ) *
          ∑ l ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n l : ℝ) * (ascPochhammer ℝ l).eval γ * (α / (1 - α)) ^ l) =
        tCoeff α γ n * (j : ℝ)⁻¹ ^ n := by rw [← mul_assoc, h1, tCoeff_def]; ring
    rw [hfun, hlim] at hs; exact hs
  refine (hF.sub hT).congr_fun fun k ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← mul_sub, parFrac_geom_trunc hγ hj k M]

/-- Exact truncated expansion with remainder for `(1 - α) ^ γ * hypergeomFactor α γ j`. -/
theorem one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff_eq {α γ : ℝ} (hα : |α| < 1)
    (hγ : 0 < γ) (M : ℕ) {j : ℕ} (hj : j ≠ 0) :
    (1 - α) ^ γ * hypergeomFactor α γ j -
        ∑ n ∈ Finset.range (M + 1), tCoeff α γ n * (j : ℝ)⁻¹ ^ n =
      (-1 : ℝ) ^ (M + 1) * (γ ^ (M + 1))⁻¹ * (1 - α) ^ γ * (j : ℝ)⁻¹ ^ (M + 1) *
        ∑' k : ℕ, α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)) * (k : ℝ) ^ (M + 1) *
          ((j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹)) := by
  rw [← (hasSum_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff hα hγ M hj).tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_; rw [div_pow, mul_pow]; ring

/-- Sharp remainder bound for the truncated `tCoeff` expansion of
`(1 - α) ^ γ * hypergeomFactor α γ j` when `0 ≤ α < 1`, `0 < γ`, and `j ≠ 0`. -/
theorem abs_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff_le {α γ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hγ : 0 < γ) (M : ℕ) {j : ℕ} (hj : j ≠ 0) :
    |(1 - α) ^ γ * hypergeomFactor α γ j -
        ∑ n ∈ Finset.range (M + 1), tCoeff α γ n * (j : ℝ)⁻¹ ^ n| ≤
      ((-1 : ℝ) ^ (M + 1) * tCoeff α γ (M + 1)) * (j : ℝ)⁻¹ ^ (M + 1) := by
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hrem := hasSum_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff hα hγ M hj
  have hmaj : HasSum (fun k : ℕ ↦ (1 - α) ^ γ * (γ ^ (M + 1))⁻¹ * (j : ℝ)⁻¹ ^ (M + 1) *
        (α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)) * (k : ℝ) ^ (M + 1)))
      (((-1 : ℝ) ^ (M + 1) * tCoeff α γ (M + 1)) * (j : ℝ)⁻¹ ^ (M + 1)) := by
    have hs := (hasSum_power_mul_ascPochhammer (γ := γ) hα (M + 1)).mul_left
      ((1 - α) ^ γ * (γ ^ (M + 1))⁻¹ * (j : ℝ)⁻¹ ^ (M + 1))
    have hrpow : (1 - α) ^ γ * (1 - α) ^ (-γ) = 1 := by
      rw [← Real.rpow_add h1α, add_neg_cancel, Real.rpow_zero]
    have hsign : (-1 : ℝ) ^ (M + 1) * (-1 : ℝ) ^ (M + 1) = 1 := by rw [← mul_pow]; simp
    have h1 : (1 - α) ^ γ * (γ ^ (M + 1))⁻¹ * (j : ℝ)⁻¹ ^ (M + 1) * (1 - α) ^ (-γ) =
        (γ ^ (M + 1))⁻¹ * (j : ℝ)⁻¹ ^ (M + 1) := by
      calc
        _ = ((1 - α) ^ γ * (1 - α) ^ (-γ)) * ((γ ^ (M + 1))⁻¹ * (j : ℝ)⁻¹ ^ (M + 1)) := by ring
        _ = _ := by rw [hrpow, one_mul]
    have hsum_eq : (1 - α) ^ γ * (γ ^ (M + 1))⁻¹ * (j : ℝ)⁻¹ ^ (M + 1) * ((1 - α) ^ (-γ) *
          ∑ l ∈ Finset.range (M + 2),
            (Nat.stirlingSecond (M + 1) l : ℝ) * (ascPochhammer ℝ l).eval γ * (α / (1 - α)) ^ l) =
        ((-1 : ℝ) ^ (M + 1) * tCoeff α γ (M + 1)) * (j : ℝ)⁻¹ ^ (M + 1) := by
      rw [← mul_assoc, h1, tCoeff_def]
      simp only [← mul_assoc]
      rw [hsign, one_mul]; ring
    rw [hsum_eq] at hs; exact hs
  rw [← hrem.tsum_eq, ← hmaj.tsum_eq]
  refine (norm_tsum_le_tsum_norm hrem.summable.norm).trans
    (hrem.summable.norm.tsum_le_tsum (fun k ↦ ?_) hmaj.summable)
  obtain ⟨hpf0, hpf1⟩ := parFrac_le_one hγ hj k
  have hcoeff_nn : 0 ≤ (1 - α) ^ γ * (α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ))) :=
    mul_nonneg (Real.rpow_nonneg h1α.le γ) (mul_nonneg (pow_nonneg hα0 k)
      (div_nonneg (ascPochhammer_eval_nonneg hγ k) (Nat.cast_nonneg _)))
  have hbase : 0 ≤ (1 - α) ^ γ * (α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)) *
      (((k : ℝ) / ((j : ℝ) * γ)) ^ (M + 1) * ((j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹)))) := by
    rw [← mul_assoc]; exact mul_nonneg hcoeff_nn (mul_nonneg (by positivity) hpf0)
  rw [Real.norm_eq_abs, show (1 - α) ^ γ * (α ^ k * ((ascPochhammer ℝ k).eval γ /
        (k.factorial : ℝ)) * ((-1 : ℝ) ^ (M + 1) * ((k : ℝ) / ((j : ℝ) * γ)) ^ (M + 1) *
          ((j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹)))) =
      (-1 : ℝ) ^ (M + 1) * ((1 - α) ^ γ * (α ^ k * ((ascPochhammer ℝ k).eval γ /
        (k.factorial : ℝ)) * (((k : ℝ) / ((j : ℝ) * γ)) ^ (M + 1) *
          ((j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹))))) by ring,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hbase]
  have hterm : ((k : ℝ) / ((j : ℝ) * γ)) ^ (M + 1) * ((j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹)) ≤
      ((k : ℝ) / ((j : ℝ) * γ)) ^ (M + 1) * 1 := mul_le_mul_of_nonneg_left hpf1 (by positivity)
  calc
    (1 - α) ^ γ * (α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)) *
        (((k : ℝ) / ((j : ℝ) * γ)) ^ (M + 1) * ((j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹))))
        = ((1 - α) ^ γ * (α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)))) *
            (((k : ℝ) / ((j : ℝ) * γ)) ^ (M + 1) * ((j : ℝ) / ((j : ℝ) + (k : ℝ) * γ⁻¹))) := by
          ring
    _ ≤ ((1 - α) ^ γ * (α ^ k * ((ascPochhammer ℝ k).eval γ / (k.factorial : ℝ)))) *
          (((k : ℝ) / ((j : ℝ) * γ)) ^ (M + 1) * 1) := mul_le_mul_of_nonneg_left hterm hcoeff_nn
    _ = _ := by rw [mul_one, div_pow, mul_pow]; ring

/-- Asymptotic expansion of `(1 - α) ^ γ * hypergeomFactor α γ j` in powers of `j⁻¹` to order
`M` as `j → ∞`, for `0 ≤ α < 1` and `0 < γ`. -/
theorem isBigO_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff {α γ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hγ : 0 < γ) (M : ℕ) :
    (fun j : ℕ ↦ (1 - α) ^ γ * hypergeomFactor α γ j -
        ∑ n ∈ Finset.range (M + 1), tCoeff α γ n * (j : ℝ)⁻¹ ^ n) =O[atTop]
      (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (M + 1)) := by
  refine IsBigO.of_bound ((-1 : ℝ) ^ (M + 1) * tCoeff α γ (M + 1)) ?_
  filter_upwards [eventually_ne_atTop 0] with j hj
  rw [Real.norm_eq_abs]
  conv_rhs =>
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg j)) (M + 1))]
  exact abs_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff_le hα0 hα1 hγ M hj

/-! ### Strict-partition sums -/

/-- Sum over strict partitions of `r` with parts in `{1, ..., m}` of the products `∏ l ∈ S, f l`. -/
def strictPartSum {R : Type*} [CommSemiring R] (f : ℕ → R) (m r : ℕ) : R :=
  ∑ S ∈ (Finset.Icc 1 m).powerset.filter (fun S ↦ S.sum id = r), ∏ l ∈ S, f l

/-- Unfolding identity for `strictPartSum`. -/
theorem strictPartSum_def {R : Type*} [CommSemiring R] (f : ℕ → R) (m r : ℕ) :
    strictPartSum f m r =
      ∑ S ∈ (Finset.Icc 1 m).powerset.filter (fun S ↦ S.sum id = r), ∏ l ∈ S, f l := rfl

@[simp, grind =]
theorem strictPartSum_zero_right {R : Type*} [CommSemiring R] (f : ℕ → R) (m : ℕ) :
    strictPartSum f m 0 = 1 := by
  rw [strictPartSum_def]
  have hfilt : (Finset.Icc 1 m).powerset.filter (fun S ↦ S.sum id = 0) = {∅} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hS, hsum⟩; by_contra hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have ha1 := (Finset.mem_Icc.mp (hS ha)).1
      have hle : a ≤ ∑ x ∈ S, x :=
        Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) ha
      have hsum' : (∑ x ∈ S, x) = 0 := hsum
      omega
    · rintro rfl; simp
  rw [hfilt, Finset.sum_singleton, Finset.prod_empty]

@[simp, grind =]
theorem strictPartSum_zero_left {R : Type*} [CommSemiring R] (f : ℕ → R) (r : ℕ) :
    strictPartSum f 0 (r + 1) = 0 := by
  rw [strictPartSum_def, show Finset.Icc 1 0 = ∅ by simp, Finset.powerset_empty, Finset.sum_filter]
  simp

/-- Recursive splitting of `strictPartSum f (m + 1) r` on whether the largest part `m + 1` is
used. -/
theorem strictPartSum_succ {R : Type*} [CommSemiring R] (f : ℕ → R) (m r : ℕ) :
    strictPartSum f (m + 1) r =
      strictPartSum f m r +
        if m + 1 ≤ r then f (m + 1) * strictPartSum f m (r - (m + 1)) else 0 := by
  rw [strictPartSum_def, strictPartSum_def, strictPartSum_def]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hIcc]; simp_rw [Finset.sum_filter]; rw [Finset.sum_powerset_insert hnot]; congr 1
  split_ifs with hr
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hmt : m + 1 ∉ t := fun hm ↦ hnot (Finset.mem_powerset.mp ht hm)
    rw [Finset.sum_insert hmt, id_eq, Finset.prod_insert hmt]
    have hiff : m + 1 + t.sum id = r ↔ t.sum id = r - (m + 1) := by omega
    simp only [hiff]; split_ifs <;> simp
  · refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hmt : m + 1 ∉ t := fun hm ↦ hnot (Finset.mem_powerset.mp ht hm)
    rw [Finset.sum_insert hmt, id_eq]
    have hne : ¬ m + 1 + t.sum id = r := by omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Stabilization of `strictPartSum f m r` once `r ≤ m`. -/
theorem strictPartSum_succ_of_le {R : Type*} [CommSemiring R] (f : ℕ → R) {m r : ℕ}
    (h : r ≤ m) : strictPartSum f (m + 1) r = strictPartSum f m r := by
  rw [strictPartSum_succ, ite_eq_right_iff.mpr (by omega), add_zero]

/-- Specialization of `strictPartSum_succ` when `m + 1 ≤ r`. -/
theorem strictPartSum_succ_of_succ_le {R : Type*} [CommSemiring R] (f : ℕ → R) {m r : ℕ}
    (h : m + 1 ≤ r) :
    strictPartSum f (m + 1) r =
      strictPartSum f m r + f (m + 1) * strictPartSum f m (r - (m + 1)) := by
  rw [strictPartSum_succ, ite_eq_left_iff.mpr (by omega)]

/-- Self-step identity `strictPartSum f (m + 1) (m + 1) = strictPartSum f m (m + 1) + f (m + 1)`. -/
theorem strictPartSum_succ_self {R : Type*} [CommSemiring R] (f : ℕ → R) (m : ℕ) :
    strictPartSum f (m + 1) (m + 1) = strictPartSum f m (m + 1) + f (m + 1) := by
  rw [strictPartSum_succ_of_succ_le f le_rfl, Nat.sub_self, strictPartSum_zero_right, mul_one]

/-- Stabilization of `strictPartSum f m r` to `strictPartSum f r r` for all `r ≤ m`. -/
theorem strictPartSum_eq_of_le {R : Type*} [CommSemiring R] (f : ℕ → R) {r m : ℕ}
    (h : r ≤ m) : strictPartSum f m r = strictPartSum f r r := by
  induction m with
  | zero =>
    have hr : r = 0 := by omega
    rw [hr]
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | _
    · rfl
    · rw [strictPartSum_succ_of_le f (by omega), ih (by omega)]

private lemma sum_Icc_one_eq_mul_div_two (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.mul_comm (m + 1) (m + 2),
      show (m + 2) * (m + 1) = m * (m + 1) + 2 * (m + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide)]
    ring

/-- Vanishing of `strictPartSum f m r` when `r` exceeds `m * (m + 1) / 2`. -/
theorem strictPartSum_eq_zero_of_lt {R : Type*} [CommSemiring R] (f : ℕ → R) {m r : ℕ}
    (h : m * (m + 1) / 2 < r) : strictPartSum f m r = 0 := by
  rw [strictPartSum_def]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  exfalso
  obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hS
  have hle : (∑ x ∈ S, x) ≤ ∑ x ∈ Finset.Icc 1 m, x :=
    Finset.sum_le_sum_of_subset (f := fun x : ℕ ↦ x) (Finset.mem_powerset.mp hsub)
  have hsum' : (∑ x ∈ S, x) = r := hsum
  rw [sum_Icc_one_eq_mul_div_two, hsum'] at hle; omega

/-- Congruence of `strictPartSum` when two sequences agree on `{1, ..., m}`. -/
theorem strictPartSum_congr {R : Type*} [CommSemiring R] {f g : ℕ → R} {m r : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 m, f k = g k) : strictPartSum f m r = strictPartSum g m r := by
  rw [strictPartSum_def, strictPartSum_def]
  refine Finset.sum_congr rfl fun S hS ↦ Finset.prod_congr rfl fun l hl ↦
    h l (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hl)

/-- Finite product expansion `∏_{k=1}^m (1 + f k * x ^ k)` in terms of `strictPartSum`. -/
theorem prod_one_add_mul_pow_eq_sum_strictPartSum {R : Type*} [CommSemiring R] (f : ℕ → R)
    (x : R) (m : ℕ) :
    ∏ k ∈ Finset.Icc 1 m, (1 + f k * x ^ k) =
      ∑ r ∈ Finset.range (m * (m + 1) / 2 + 1), strictPartSum f m r * x ^ r := by
  rw [Finset.prod_one_add]
  have hprod : ∀ S ∈ (Finset.Icc 1 m).powerset,
      ∏ k ∈ S, (f k * x ^ k) = (∏ k ∈ S, f k) * x ^ (S.sum id) := fun S _ ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  rw [Finset.sum_congr rfl hprod]
  have hmaps : ∀ S ∈ (Finset.Icc 1 m).powerset,
      S.sum id ∈ Finset.range (m * (m + 1) / 2 + 1) := fun S hS ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff, ← sum_Icc_one_eq_mul_div_two]
    exact Finset.sum_le_sum_of_subset (f := fun x : ℕ ↦ x) (Finset.mem_powerset.mp hS)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [strictPartSum_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S hS ↦ by
    have hSr : S.sum id = r := (Finset.mem_filter.mp hS).2; rw [hSr]

end Papers.arxiv_2306_10655
