module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v2, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2306_10655.Basic

import PaperLib.Analysis.SpecialFunctions.GammaRatio
import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Bounds, Generating Functions, and Recurrences for `tCoeff` (`arXiv:2306.10655v2`)

Formalization of the Section 4 generating functions, recurrence relations, and polylogarithm upper
and lower bounds (`Proposition 4.3`) from N. S. Witte, *An Infinite Product of
the Incomplete Beta Function-type Hypergeometric Function and its Probabilistic Origins*
(`2f1_products_v-4.tex`, `arXiv:2306.10655v2`):

1. Rising/falling Stirling identity and exact `α → ∞` limits of `tCoeff α γ n` and
   `tCoeff α (-γ) n`, plus counterexample to the Section 4 remark sign `(-1)^n` at `n = 1`.
2. Exponential generating function, iterated derivative,
   circular Cauchy integral, and formal geometric generating function for `tCoeff`.
3. Mixed recurrence relations for `tCoeff` and `tTilde`.
4. Real polylogarithm `realPolylog`, strict Gautschi-type polylogarithm upper and lower bounds for
   `|tCoeff α γ n|` (`0 < α, γ < 1`, `1 ≤ n`),
   DLMF 25.12.12 singular expansion (Remark 4.2), large-`n` asymptotic equivalence of the
   polylogarithm bounds, and eventual strict inequalities.

## Main declarations

- `sum_stirlingSecond_mul_neg_one_pow_ascPochhammer`,
  `tendsto_tCoeff_atTop`, `tendsto_tCoeff_neg_atTop`,
  `not_tendsto_tCoeff_neg_one_atTop`:
  Stirling rising-factorial identity, `α → ∞` limit `1` for all `n` and `γ ≠ 0`, and `n = 1`
  counterexample to `(-1)^n`.
- `tExpGenFunVal`, `tAuxGenFun`, `hasSum_tCoeff_expGenFun`,
  `tCoeff_eq_iteratedDeriv`, `tCoeff_eq_circleIntegral`,
  `tGeomPowerSeries`, `coeff_tGeomPowerSeries_eq_tsum`:
  generating functions, iterated derivative, and loop integral formulas.
- `tCoeff_recur`, `tTilde`, `tTilde_recur`:
  mixed recurrence relations for `tCoeff` and `tTilde`.
- `realPolylog`, `realPolylog_def`, `hasSum_realPolylog`,
  `abs_tCoeff_lt_polylog`, `polylog_lt_abs_tCoeff`,
  `realPolylog_eq_Gamma_add_tsum`, `realPolylog_isEquivalent_Gamma_mul_rpow`,
  `polylog_upperBound_isEquivalent`, `polylog_lowerBound_isEquivalent`,
  `eventually_abs_tCoeff_lt_upperEst`, `eventually_lowerEst_lt_abs_tCoeff`:
  strict polylogarithm bounds, DLMF 25.12.12 expansion, and large-`n` reductions.

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v2`):
- Section 4 Remark (lines 1054--1062):
  `sum_stirlingSecond_mul_neg_one_pow_ascPochhammer`,
  `tendsto_tCoeff_atTop`, `tendsto_tCoeff_neg_atTop`, `not_tendsto_tCoeff_neg_one_atTop`.
- `\label{tExpGenFun}`,
  `\label{tSeries}`: `hasSum_tCoeff_expGenFun`, `tCoeff_eq_iteratedDeriv`,
  `tCoeff_eq_circleIntegral`, `coeff_tGeomPowerSeries_eq_tsum`.
- `\label{tRecur}`, `\label{tAltRecur}`: `tCoeff_recur`, `tTilde_recur`.
- `\label{tLUBounds}`, Remark 4.2 (lines 1139--1190):
  `abs_tCoeff_lt_polylog`, `polylog_lt_abs_tCoeff`, `realPolylog_eq_Gamma_add_tsum`,
  `polylog_upperBound_isEquivalent`, `polylog_lowerBound_isEquivalent`,
  `eventually_abs_tCoeff_lt_upperEst`, `eventually_lowerEst_lt_abs_tCoeff`.

## Formalization Notes

- Section 4 Remark (line 1060) states `t_n(α, -γ) → (-1)^n` as `α → ∞`; the actual limit is `1`
  for all `n : ℕ` and `γ ≠ 0` (`tendsto_tCoeff_neg_atTop`), refuted at `n = 1` by
  `not_tendsto_tCoeff_neg_one_atTop`.
-/

@[expose] public section

namespace Papers.arxiv_2306_10655

open Filter Asymptotics MeasureTheory Set
open scoped Topology

/-! ### 1. Stirling rising-factorial identity and large-`α` limits -/

private lemma neg_one_pow_mul_ascPochhammer_neg (i : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ i * (ascPochhammer ℝ i).eval (-x) = (descPochhammer ℝ i).eval x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, descPochhammer_succ_eval, pow_succ]
    calc
      (-1 : ℝ) ^ i * (-1) * ((ascPochhammer ℝ i).eval (-x) * (-x + (i : ℝ)))
          = ((-1 : ℝ) ^ i * (ascPochhammer ℝ i).eval (-x)) * (x - (i : ℝ)) := by ring
      _ = (descPochhammer ℝ i).eval x * (x - (i : ℝ)) := by rw [ih]

/-- Stirling second-kind rising-factorial expansion of monomials: for every `n ≥ 1` and `x : ℝ`,
`∑ i ∈ Finset.Icc 1 n, S(n, i) * (-1)^i * (-x)_i = x^n`. -/
theorem sum_stirlingSecond_mul_neg_one_pow_ascPochhammer {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ i ∈ Finset.Icc 1 n,
      (Nat.stirlingSecond n i : ℝ) * (-1 : ℝ) ^ i * (ascPochhammer ℝ i).eval (-x) = x ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval (m + 1) x, Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
  have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).map
      ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hIcc, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, mul_assoc, neg_one_pow_mul_ascPochhammer_neg]

/-- Exact limit of `tCoeff α γ n` as `α → ∞`: for every `γ ≠ 0` and `n : ℕ`,
`tCoeff α γ n → 1`. -/
theorem tendsto_tCoeff_atTop {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ tCoeff α γ n) atTop (𝓝 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hfrac : Tendsto (fun α : ℝ ↦ α / (1 - α)) atTop (𝓝 (-1)) := by
    have hinv : Tendsto (fun α : ℝ ↦ α⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hden : Tendsto (fun α : ℝ ↦ α⁻¹ - 1) atTop (𝓝 (-1)) := by
      simpa using hinv.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hlim : Tendsto (fun α : ℝ ↦ (α⁻¹ - 1)⁻¹) atTop (𝓝 (-1)) := by
      simpa using hden.inv₀ (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hα0 : α ≠ 0 := by linarith
    have h1α : 1 - α ≠ 0 := by linarith
    field_simp
  have hpoly : Continuous (fun u : ℝ ↦ ∑ i ∈ Finset.range (n + 1),
      (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * u ^ i) := by
    fun_prop
  have hsum : Tendsto (fun α : ℝ ↦ ∑ i ∈ Finset.range (n + 1),
      (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i)
      atTop (𝓝 (∑ i ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (-1 : ℝ) ^ i)) :=
    (hpoly.tendsto (-1)).comp hfrac
  have hval : ∑ i ∈ Finset.range (n + 1),
      (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (-1 : ℝ) ^ i = (-γ) ^ n := by
    rw [TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval n (-γ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := neg_one_pow_mul_ascPochhammer_neg i (-γ)
    rw [neg_neg] at h
    rw [← h]; ring
  have htot := hsum.const_mul ((-1 : ℝ) ^ n * (γ ^ n)⁻¹)
  rw [hval] at htot
  have h1 : (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (-γ) ^ n = 1 := by
    rw [neg_eq_neg_one_mul γ, mul_pow]
    calc
      (-1 : ℝ) ^ n * (γ ^ n)⁻¹ * ((-1 : ℝ) ^ n * γ ^ n)
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((γ ^ n)⁻¹ * γ ^ n) := by ring
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero n hγ)]; simp
  rw [h1] at htot
  exact htot.congr fun α ↦ (tCoeff_def α γ n).symm

/-- Exact limit of `tCoeff α (-γ) n` as `α → ∞`: for every `γ ≠ 0` and `n : ℕ`,
`tCoeff α (-γ) n → 1`. -/
theorem tendsto_tCoeff_neg_atTop {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ tCoeff α (-γ) n) atTop (𝓝 1) :=
  tendsto_tCoeff_atTop (neg_ne_zero.mpr hγ) n

/-- Counterexample at `n = 1` showing `tCoeff α (-γ) 1` does not tend to `(-1 : ℝ) ^ 1` as
`α → ∞` when `γ ≠ 0`. -/
theorem not_tendsto_tCoeff_neg_one_atTop {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ Tendsto (fun α : ℝ ↦ tCoeff α (-γ) 1) atTop (𝓝 ((-1 : ℝ) ^ 1)) := by
  intro h
  have h1 := tendsto_tCoeff_neg_atTop hγ 1
  have heq : (1 : ℝ) = (-1 : ℝ) ^ 1 := tendsto_nhds_unique h1 h
  norm_num at heq

/-! ### 2. Generating functions, iterated derivative, and loop integral -/

/-- The exponential generating function `(1 - α)^γ * (1 - α * exp (-z / γ))^(-γ)` of `tCoeff`. -/
noncomputable def tExpGenFunVal (α γ : ℝ) (z : ℂ) : ℂ :=
  ((1 - α : ℝ) : ℂ) ^ (γ : ℂ) * (1 - (α : ℂ) * Complex.exp (-z / (γ : ℂ))) ^ (-(γ : ℂ))

/-- Unfolding identity for `tExpGenFunVal`. -/
theorem tExpGenFunVal_def (α γ : ℝ) (z : ℂ) :
    tExpGenFunVal α γ z =
      ((1 - α : ℝ) : ℂ) ^ (γ : ℂ) * (1 - (α : ℂ) * Complex.exp (-z / (γ : ℂ))) ^ (-(γ : ℂ)) :=
  rfl

/-- Auxiliary generating function `z ↦ (1 - α * exp z)^(-γ)` appearing in the iterated derivative
and circular loop integral formulas. -/
noncomputable def tAuxGenFun (α γ : ℝ) (z : ℂ) : ℂ :=
  (1 - (α : ℂ) * Complex.exp z) ^ (-(γ : ℂ))

/-- Unfolding identity for `tAuxGenFun`. -/
theorem tAuxGenFun_def (α γ : ℝ) (z : ℂ) :
    tAuxGenFun α γ z = (1 - (α : ℂ) * Complex.exp z) ^ (-(γ : ℂ)) := rfl

private lemma norm_mul_exp_lt_one {α : ℝ} (hα0 : 0 < α) {z : ℂ}
    (hz : ‖z‖ < Real.log α⁻¹) : ‖(α : ℂ) * Complex.exp z‖ < 1 := by
  have hre : z.re < Real.log α⁻¹ := (Complex.re_le_norm z).trans_lt hz
  rw [norm_mul, Complex.norm_of_nonneg hα0.le, Complex.norm_exp]
  calc
    α * Real.exp z.re < α * Real.exp (Real.log α⁻¹) :=
      mul_lt_mul_of_pos_left (Real.exp_strictMono hre) hα0
    _ = 1 := by rw [Real.exp_log (inv_pos.mpr hα0), mul_inv_cancel₀ hα0.ne']

private lemma ascPochhammer_eval_real_eq_prod (l : ℕ) (γ : ℝ) :
    (ascPochhammer ℝ l).eval γ = ∏ j ∈ Finset.range l, (γ + (j : ℝ)) := by
  induction l with
  | zero => simp
  | succ l ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma ascPochhammer_eval_pos_of_pos {γ : ℝ} (hγ : 0 < γ) (l : ℕ) :
    0 < (ascPochhammer ℝ l).eval γ := by
  rw [ascPochhammer_eval_real_eq_prod]
  exact Finset.prod_pos fun j _ ↦ by positivity

private lemma multichoose_ofReal_eq (γ : ℝ) (l : ℕ) :
    Ring.multichoose (γ : ℂ) l = (((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) : ℝ) : ℂ) := by
  rw [Ring.multichoose_eq_prod_range_div_factorial, ascPochhammer_eval_real_eq_prod]
  push_cast; rfl

private lemma hasSum_one_sub_cpow_neg {γ : ℝ} {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun l : ℕ ↦ (((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) : ℝ) : ℂ) * w ^ l)
      ((1 - w) ^ (-(γ : ℂ))) := by
  have hmem : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact hw
  have hfps := (Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose (γ : ℂ)).hasSum hmem
  rw [zero_add, one_div, ← Complex.cpow_neg] at hfps
  refine hfps.congr_fun fun l ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, multichoose_ofReal_eq, mul_comm]

private noncomputable def tAuxGenTerm (α γ : ℝ) (z : ℂ) (n l : ℕ) : ℂ :=
  (((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) : ℝ) : ℂ) * (α : ℂ) ^ l *
    (((l : ℂ) * z) ^ n / (n.factorial : ℂ))

private lemma hasSum_norm_tAuxGenTerm {α γ : ℝ} (hα0 : 0 < α) (hγ : 0 < γ) (z : ℂ) (l : ℕ) :
    HasSum (fun n : ℕ ↦ ‖tAuxGenTerm α γ z n l‖)
      ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) * (α * Real.exp ‖z‖) ^ l) := by
  have hexp0 : HasSum (fun n : ℕ ↦ ((l : ℝ) * ‖z‖) ^ n / (n.factorial : ℝ))
      (Real.exp ((l : ℝ) * ‖z‖)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((l : ℝ) * ‖z‖)
  have hexp := hexp0.mul_left ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) * α ^ l)
  have hlim : (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) * α ^ l *
      Real.exp ((l : ℝ) * ‖z‖) =
      (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) * (α * Real.exp ‖z‖) ^ l := by
    rw [Real.exp_nat_mul, mul_pow]; ring
  rw [hlim] at hexp
  refine hexp.congr_fun fun n ↦ ?_
  have hpoch_nn : 0 ≤ (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) :=
    div_nonneg (ascPochhammer_eval_pos_of_pos hγ l).le (Nat.cast_nonneg _)
  rw [tAuxGenTerm, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_natCast, Complex.norm_natCast,
    Real.norm_of_nonneg hpoch_nn, Real.norm_of_nonneg hα0.le]

private lemma hasSum_col_tAuxGenTerm (α γ : ℝ) (z : ℂ) (l : ℕ) :
    HasSum (fun n : ℕ ↦ tAuxGenTerm α γ z n l)
      ((((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) : ℝ) : ℂ) *
        ((α : ℂ) * Complex.exp z) ^ l) := by
  have hexp : HasSum (fun n : ℕ ↦ ((l : ℂ) * z) ^ n / (n.factorial : ℂ))
      (Complex.exp ((l : ℂ) * z)) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp ((l : ℂ) * z)
  have hmul := hexp.mul_left
    ((((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) : ℝ) : ℂ) * (α : ℂ) ^ l)
  have hlim : (((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) : ℝ) : ℂ) * (α : ℂ) ^ l *
      Complex.exp ((l : ℂ) * z) =
      (((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) : ℝ) : ℂ) *
        ((α : ℂ) * Complex.exp z) ^ l := by
    rw [Complex.exp_nat_mul, mul_pow]; ring
  rw [hlim] at hmul
  exact hmul

private lemma summable_swap_tAuxGenTerm {α γ : ℝ} (hα0 : 0 < α) (hγ : 0 < γ)
    {z : ℂ} (hz : ‖z‖ < Real.log α⁻¹) :
    Summable (fun p : ℕ × ℕ ↦ tAuxGenTerm α γ z p.2 p.1) := by
  have hαr : α * Real.exp ‖z‖ < 1 := by
    calc
      α * Real.exp ‖z‖ < α * Real.exp (Real.log α⁻¹) :=
        mul_lt_mul_of_pos_left (Real.exp_strictMono hz) hα0
      _ = 1 := by rw [Real.exp_log (inv_pos.mpr hα0), mul_inv_cancel₀ hα0.ne']
  have hαr_abs : |α * Real.exp ‖z‖| < 1 := by
    rw [abs_of_pos (by positivity)]; exact hαr
  have houter : HasSum (fun l : ℕ ↦ (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) *
        (α * Real.exp ‖z‖) ^ l) ((1 - α * Real.exp ‖z‖) ^ (-γ)) :=
    (hasSum_ascPochhammer_div_factorial_mul_pow (γ := γ) hαr_abs).congr_fun fun l ↦ mul_comm _ _
  have hnorm : Summable (fun p : ℕ × ℕ ↦ ‖tAuxGenTerm α γ z p.2 p.1‖) := by
    refine summable_of_sum_le (c := (1 - α * Real.exp ‖z‖) ^ (-γ)) (fun _ ↦ norm_nonneg _)
      fun u ↦ ?_
    have hsub : u ⊆ u.image Prod.fst ×ˢ u.image Prod.snd := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc
      ∑ p ∈ u, ‖tAuxGenTerm α γ z p.2 p.1‖
          ≤ ∑ p ∈ u.image Prod.fst ×ˢ u.image Prod.snd, ‖tAuxGenTerm α γ z p.2 p.1‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ norm_nonneg _)
      _ = ∑ l ∈ u.image Prod.fst, ∑ n ∈ u.image Prod.snd, ‖tAuxGenTerm α γ z n l‖ := by
            rw [Finset.sum_product]
      _ ≤ ∑ l ∈ u.image Prod.fst,
            (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) * (α * Real.exp ‖z‖) ^ l :=
            Finset.sum_le_sum fun l _ ↦
              ((hasSum_norm_tAuxGenTerm hα0 hγ z l).summable.sum_le_tsum _
                (fun _ _ ↦ norm_nonneg _)).trans_eq (hasSum_norm_tAuxGenTerm hα0 hγ z l).tsum_eq
      _ ≤ (1 - α * Real.exp ‖z‖) ^ (-γ) :=
            (houter.summable.sum_le_tsum _ fun l _ ↦
              mul_nonneg (div_nonneg (ascPochhammer_eval_pos_of_pos hγ l).le (Nat.cast_nonneg _))
                (pow_nonneg (by positivity) l)).trans_eq houter.tsum_eq
  exact hnorm.of_norm

private lemma hasSum_row_tAuxGenTerm {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) (z : ℂ) :
    HasSum (fun l : ℕ ↦ tAuxGenTerm α γ z n l)
      (((∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        α ^ l : ℝ) : ℂ) / (n.factorial : ℂ) * z ^ n) := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have hreal : HasSum (fun l : ℕ ↦
      (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l)
      ((1 - α) ^ (-γ) * ∑ i ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i) :=
    (hasSum_power_mul_ascPochhammer (γ := γ) hαabs n).congr_fun fun l ↦ by ring
  have hc := (Complex.hasSum_ofReal.mpr hreal.summable.hasSum).mul_right
    (z ^ n / (n.factorial : ℂ))
  have hlim : (((∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        α ^ l : ℝ) : ℂ) * (z ^ n / (n.factorial : ℂ))) =
      ((∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        α ^ l : ℝ) : ℂ) / (n.factorial : ℂ) * z ^ n := by ring
  rw [hlim] at hc
  refine hc.congr_fun fun l ↦ ?_
  simp only [tAuxGenTerm]; rw [mul_pow]; push_cast; ring

private lemma hasSum_tAuxGenFun_pow {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {z : ℂ} (hz : ‖z‖ < Real.log α⁻¹) :
    HasSum (fun n : ℕ ↦ (∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        α ^ l : ℝ) / (n.factorial : ℂ) * z ^ n)
      (tAuxGenFun α γ z) := by
  have hswap := (summable_swap_tAuxGenTerm hα0 hγ hz).hasSum
  have hcol_tot := HasSum.prod_fiberwise hswap (hasSum_col_tAuxGenTerm α γ z)
  have htsum_l : HasSum (fun l : ℕ ↦
      (((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) : ℝ) : ℂ) *
        ((α : ℂ) * Complex.exp z) ^ l) (tAuxGenFun α γ z) := by
    rw [tAuxGenFun_def]
    exact hasSum_one_sub_cpow_neg (norm_mul_exp_lt_one hα0 hz)
  have hprod_swap : HasSum (fun p : ℕ × ℕ ↦ tAuxGenTerm α γ z p.2 p.1) (tAuxGenFun α γ z) := by
    rwa [hcol_tot.unique htsum_l] at hswap
  have hprod : HasSum (Function.uncurry (tAuxGenTerm α γ z)) (tAuxGenFun α γ z) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mp hprod_swap
  exact HasSum.prod_fiberwise hprod (fun n ↦ hasSum_row_tAuxGenTerm hα0 hα1 n z)

/-- Exponential generating function of `tCoeff α γ`: for `0 < α < 1`, `0 < γ`, and
`‖z‖ < γ * log α⁻¹`,
`∑' n, (tCoeff α γ n : ℂ) / n! * z ^ n = (1 - α)^γ * (1 - α * exp (-z / γ))^(-γ)`. -/
theorem hasSum_tCoeff_expGenFun {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {z : ℂ} (hz : ‖z‖ < γ * Real.log α⁻¹) :
    HasSum (fun n : ℕ ↦ (tCoeff α γ n : ℂ) / (n.factorial : ℂ) * z ^ n)
      (tExpGenFunVal α γ z) := by
  have hw : ‖-z / (γ : ℂ)‖ < Real.log α⁻¹ := by
    rw [norm_div, norm_neg, Complex.norm_of_nonneg hγ.le, div_lt_iff₀ hγ]
    linarith
  have haux := (hasSum_tAuxGenFun_pow hα0 hα1 hγ hw).mul_left (((1 - α : ℝ) : ℂ) ^ (γ : ℂ))
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [tAuxGenFun_def, ← tExpGenFunVal_def] at haux
  refine haux.congr_fun fun n ↦ ?_
  rw [tCoeff_eq_tsum hαabs n, ← Complex.ofReal_cpow h1α.le]
  push_cast
  rw [div_pow, neg_eq_neg_one_mul z, mul_pow]
  ring

private lemma differentiableOn_tAuxGenFun {α γ : ℝ} (hα0 : 0 < α) :
    DifferentiableOn ℂ (tAuxGenFun α γ) (Metric.ball 0 (Real.log α⁻¹)) := by
  intro z hz
  have hz' : ‖z‖ < Real.log α⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hw : ‖(α : ℂ) * Complex.exp z‖ < 1 := norm_mul_exp_lt_one hα0 hz'
  have hre : 0 < (1 - (α : ℂ) * Complex.exp z).re := by
    have hle : ((α : ℂ) * Complex.exp z).re ≤ ‖(α : ℂ) * Complex.exp z‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (α : ℂ) * Complex.exp w) z :=
    (differentiableAt_const 1).sub
      ((differentiableAt_const (α : ℂ)).mul Complex.differentiableAt_exp)
  have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - (α : ℂ) * Complex.exp w) ^ (-(γ : ℂ))) z :=
    hsub.cpow_const (Or.inl hre)
  exact hcpow.differentiableWithinAt

/-- Iterated derivative formula for `tCoeff α γ n`: for `0 < α < 1`, `0 < γ`, and `n : ℕ`,
`(tCoeff α γ n : ℂ) = (-1)^n * (1 - α)^γ * γ^(-n) * (d^n / dz^n) [(1 - α e^z)^(-γ)]|_{z=0}`. -/
theorem tCoeff_eq_iteratedDeriv {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (n : ℕ) :
    (tCoeff α γ n : ℂ) = (-1 : ℂ) ^ n * ((1 - α : ℝ) : ℂ) ^ (γ : ℂ) *
      ((γ : ℂ) ^ n)⁻¹ * iteratedDeriv n (tAuxGenFun α γ) 0 := by
  have hlog_pos : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv₀ hα0 |>.mpr hα1)
  have hdiff : DifferentiableOn ℂ (tAuxGenFun α γ) (Metric.ball 0 (Real.log α⁻¹)) :=
    differentiableOn_tAuxGenFun hα0
  have hfps_taylor : HasFPowerSeriesAt (tAuxGenFun α γ)
      (.ofScalars ℂ fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k (tAuxGenFun α γ) 0) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hlog_pos] with z hz
    rw [zero_add]
    refine (Complex.hasSum_taylorSeries_on_ball hdiff hz).congr_fun fun k ↦ ?_
    simp only [sub_zero, smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars]; ring
  have hfps_series : HasFPowerSeriesAt (tAuxGenFun α γ)
      (.ofScalars ℂ fun k ↦
        ((∑' l : ℕ, (l : ℝ) ^ k * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
          α ^ l : ℝ) : ℂ) / (k.factorial : ℂ)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hlog_pos] with z hz
    have hz' : ‖z‖ < Real.log α⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [zero_add]
    refine (hasSum_tAuxGenFun_pow hα0 hα1 hγ hz').congr_fun fun k ↦ ?_
    simp only [smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars]; ring
  have heq_fps := hfps_taylor.eq_formalMultilinearSeries hfps_series
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) heq_fps
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hiter : iteratedDeriv n (tAuxGenFun α γ) 0 =
      ((∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        α ^ l : ℝ) : ℂ) := by
    calc
      iteratedDeriv n (tAuxGenFun α γ) 0
          = (n.factorial : ℂ) * ((n.factorial : ℂ)⁻¹ * iteratedDeriv n (tAuxGenFun α γ) 0) := by
            rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
      _ = (n.factorial : ℂ) *
            (((∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
              α ^ l : ℝ) : ℂ) / (n.factorial : ℂ)) := by rw [hcoeff]
      _ = _ := mul_div_cancel₀ _ hfac
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [tCoeff_eq_tsum hαabs n, hiter, ← Complex.ofReal_cpow h1α.le]
  push_cast; ring

/-- Circular Cauchy integral representation of `tCoeff α γ n`: for `0 < α < 1`, `0 < γ`,
`0 < r < log α⁻¹`, and `n : ℕ`,
`(tCoeff α γ n : ℂ) = (-1)^n * (1 - α)^γ * γ^(-n) * (n! / (2πi)) *
  ∮ z in C(0, r), (1 / z^(n+1)) * (1 - α e^z)^(-γ)`. -/
theorem tCoeff_eq_circleIntegral {α γ r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (hr0 : 0 < r) (hr : r < Real.log α⁻¹) (n : ℕ) :
    (tCoeff α γ n : ℂ) = (-1 : ℂ) ^ n * ((1 - α : ℝ) : ℂ) ^ (γ : ℂ) * ((γ : ℂ) ^ n)⁻¹ *
      ((n.factorial : ℂ) / (2 * Real.pi * Complex.I)) *
      ∮ z in C(0, r), (1 / z ^ (n + 1)) • tAuxGenFun α γ z := by
  have hdiff : DifferentiableOn ℂ (tAuxGenFun α γ) (Metric.closedBall 0 r) :=
    (differentiableOn_tAuxGenFun hα0).mono (Metric.closedBall_subset_ball hr)
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr0 n
  simp only [sub_zero] at hcauchy
  rw [hcauchy, tCoeff_eq_iteratedDeriv hα0 hα1 hγ n, smul_eq_mul]
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [h2piI, hfac]

/-- Formal geometric generating function of `tCoeff α γ` as a formal power series in
`PowerSeries ℝ`. -/
noncomputable def tGeomPowerSeries (α γ : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ tCoeff α γ n

/-- Unfolding identity for `tGeomPowerSeries`. -/
theorem tGeomPowerSeries_def (α γ : ℝ) :
    tGeomPowerSeries α γ = PowerSeries.mk (fun n ↦ tCoeff α γ n) := rfl

@[simp, grind =]
theorem coeff_tGeomPowerSeries (α γ : ℝ) (n : ℕ) :
    (PowerSeries.coeff n) (tGeomPowerSeries α γ) = tCoeff α γ n := by
  rw [tGeomPowerSeries_def, PowerSeries.coeff_mk]

/-- Formal geometric generating-function coefficient identity: for `|α| < 1`, the
`n`-th coefficient of `tGeomPowerSeries α γ` matches the termwise expansion
`(1 - α)^γ * ∑' l, α^l * ((γ)_l / l!) * (-l / γ)^n`. -/
theorem coeff_tGeomPowerSeries_eq_tsum {α γ : ℝ} (hα : |α| < 1) (n : ℕ) :
    (PowerSeries.coeff n) (tGeomPowerSeries α γ) =
      (1 - α) ^ γ * ∑' l : ℕ, α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
        (-(l : ℝ) / γ) ^ n := by
  rw [coeff_tGeomPowerSeries, tCoeff_eq_tsum hα n, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  rw [div_pow, neg_eq_neg_one_mul (l : ℝ), mul_pow, div_eq_mul_inv]
  ring

/-! ### 3. Mixed recurrence relations -/

/-- Rescaled coefficient `tTilde α γ n = γ ^ n * tCoeff α γ n`. -/
noncomputable def tTilde (α γ : ℝ) (n : ℕ) : ℝ :=
  γ ^ n * tCoeff α γ n

/-- Unfolding identity for `tTilde`. -/
theorem tTilde_def (α γ : ℝ) (n : ℕ) : tTilde α γ n = γ ^ n * tCoeff α γ n := rfl

@[simp, grind =]
theorem tTilde_zero (α γ : ℝ) : tTilde α γ 0 = 1 := by simp [tTilde_def]

private lemma ascPochhammer_succ_eval_eq_mul (k : ℕ) (γ : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval γ = γ * (ascPochhammer ℝ k).eval (γ + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval (k + 1), ih, ascPochhammer_succ_eval k]
    push_cast; ring

/-- Mixed difference equation for `tTilde α γ n`: for `n ≥ 1`, `α ≠ 1`, `γ ≠ 0`, and `γ + 1 ≠ 0`,
`tTilde α γ n = γ * tTilde α γ (n - 1) - (γ / (1 - α)) * tTilde α (γ + 1) (n - 1)`. -/
theorem tTilde_recur {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) (hγ1 : γ + 1 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    tTilde α γ n = γ * tTilde α γ (n - 1) - (γ / (1 - α)) * tTilde α (γ + 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have htTilde_eq : ∀ (x : ℝ) (k : ℕ), x ≠ 0 →
      tTilde α x k = (-1 : ℝ) ^ k * ∑ i ∈ Finset.range (k + 1),
        (Nat.stirlingSecond k i : ℝ) * (ascPochhammer ℝ i).eval x * (α / (1 - α)) ^ i := by
    intro x k hx
    rw [tTilde_def, tCoeff_def]
    set S := ∑ i ∈ Finset.range (k + 1),
      (Nat.stirlingSecond k i : ℝ) * (ascPochhammer ℝ i).eval x * (α / (1 - α)) ^ i
    calc
      x ^ k * ((-1 : ℝ) ^ k * (x ^ k)⁻¹ * S)
          = (-1 : ℝ) ^ k * (x ^ k * (x ^ k)⁻¹) * S := by ring
      _ = (-1 : ℝ) ^ k * S := by rw [mul_inv_cancel₀ (pow_ne_zero k hx), mul_one]
  have hrecur_sum :
      ∑ i ∈ Finset.range (m + 2),
          (Nat.stirlingSecond (m + 1) i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i =
        -γ * ∑ i ∈ Finset.range (m + 1),
            (Nat.stirlingSecond m i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i +
          (γ / (1 - α)) * ∑ i ∈ Finset.range (m + 1),
            (Nat.stirlingSecond m i : ℝ) * (ascPochhammer ℝ i).eval (γ + 1) *
              (α / (1 - α)) ^ i := by
    rw [Finset.sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
    have hsplit : ∀ k : ℕ,
        (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * (ascPochhammer ℝ (k + 1)).eval γ *
            (α / (1 - α)) ^ (k + 1) =
          (Nat.stirlingSecond m (k + 1) : ℝ) *
              (γ * (ascPochhammer ℝ (k + 1)).eval (γ + 1) - γ * (ascPochhammer ℝ (k + 1)).eval γ) *
              (α / (1 - α)) ^ (k + 1) +
            (Nat.stirlingSecond m k : ℝ) * (γ * (ascPochhammer ℝ k).eval (γ + 1)) *
              (α / (1 - α)) ^ (k + 1) := fun k ↦ by
      have hst : (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) =
          (k + 1 : ℝ) * (Nat.stirlingSecond m (k + 1) : ℝ) + (Nat.stirlingSecond m k : ℝ) := by
        exact_mod_cast Nat.stirlingSecond_succ_succ m k
      have hp1 := ascPochhammer_succ_eval_eq_mul k γ
      have hp2 : ((k + 1 : ℝ)) * (ascPochhammer ℝ (k + 1)).eval γ =
          γ * (ascPochhammer ℝ (k + 1)).eval (γ + 1) - γ * (ascPochhammer ℝ (k + 1)).eval γ := by
        have hstep := ascPochhammer_succ_eval_eq_mul (k + 1) γ
        rw [← hstep, ascPochhammer_succ_eval (k + 1)]; push_cast; ring
      rw [hst]
      calc
        (((k + 1 : ℝ) * (Nat.stirlingSecond m (k + 1) : ℝ) + (Nat.stirlingSecond m k : ℝ)) *
            (ascPochhammer ℝ (k + 1)).eval γ) * (α / (1 - α)) ^ (k + 1)
            = (Nat.stirlingSecond m (k + 1) : ℝ) *
                ((k + 1 : ℝ) * (ascPochhammer ℝ (k + 1)).eval γ) * (α / (1 - α)) ^ (k + 1) +
              (Nat.stirlingSecond m k : ℝ) * (ascPochhammer ℝ (k + 1)).eval γ *
                (α / (1 - α)) ^ (k + 1) := by ring
        _ = _ := by rw [hp2, hp1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hshift1 : ∑ k ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m (k + 1) : ℝ) *
          (γ * (ascPochhammer ℝ (k + 1)).eval (γ + 1) - γ * (ascPochhammer ℝ (k + 1)).eval γ) *
          (α / (1 - α)) ^ (k + 1) =
        γ * ∑ i ∈ Finset.range (m + 1),
            (Nat.stirlingSecond m i : ℝ) * (ascPochhammer ℝ i).eval (γ + 1) * (α / (1 - α)) ^ i -
          γ * ∑ i ∈ Finset.range (m + 1),
            (Nat.stirlingSecond m i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i := by
      rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m),
        Nat.cast_zero, zero_mul, zero_mul, add_zero]
      have h0 : (Nat.stirlingSecond m 0 : ℝ) * (ascPochhammer ℝ 0).eval (γ + 1) *
            (α / (1 - α)) ^ 0 -
          (Nat.stirlingSecond m 0 : ℝ) * (ascPochhammer ℝ 0).eval γ * (α / (1 - α)) ^ 0 = 0 := by
        simp
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_succ', h0, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hshift2 : ∑ k ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m k : ℝ) * (γ * (ascPochhammer ℝ k).eval (γ + 1)) *
          (α / (1 - α)) ^ (k + 1) =
        (γ * (α / (1 - α))) * ∑ k ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m k : ℝ) * (ascPochhammer ℝ k).eval (γ + 1) * (α / (1 - α)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    rw [hshift1, hshift2]
    have hcoeff : γ + γ * (α / (1 - α)) = γ / (1 - α) := by field_simp [h1α]; ring
    linear_combination
      hcoeff * ∑ k ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m k : ℝ) * (ascPochhammer ℝ k).eval (γ + 1) * (α / (1 - α)) ^ k
  rw [htTilde_eq γ (m + 1) hγ, htTilde_eq γ m hγ, htTilde_eq (γ + 1) m hγ1, hrecur_sum,
    pow_succ (-1 : ℝ) m]
  ring

/-- Mixed difference equation for `tCoeff α γ n`: for `n ≥ 1`, `α ≠ 1`, `γ ≠ 0`, and `γ + 1 ≠ 0`,
`tCoeff α γ n = tCoeff α γ (n - 1) - (1 - α)⁻¹ * (1 + γ⁻¹)^(n - 1) * tCoeff α (γ + 1) (n - 1)`. -/
theorem tCoeff_recur {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) (hγ1 : γ + 1 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    tCoeff α γ n = tCoeff α γ (n - 1) -
      (1 - α)⁻¹ * (1 + γ⁻¹) ^ (n - 1) * tCoeff α (γ + 1) (n - 1) := by
  have ht := tTilde_recur hα hγ hγ1 hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, tTilde_def, tTilde_def, tTilde_def] at ht
  rw [Nat.succ_sub_one]
  have hγpow : γ ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hγ
  apply mul_left_cancel₀ hγpow
  rw [ht]
  have h1 : γ ^ (m + 1) * ((1 + γ⁻¹) ^ m) = γ * (γ + 1) ^ m := by
    rw [pow_succ', mul_assoc, ← mul_pow, show γ * (1 + γ⁻¹) = γ + 1 by field_simp [hγ]]
  calc
    γ * (γ ^ m * tCoeff α γ m) - γ / (1 - α) * ((γ + 1) ^ m * tCoeff α (γ + 1) m)
        = γ ^ (m + 1) * tCoeff α γ m - (1 - α)⁻¹ * (γ * (γ + 1) ^ m) * tCoeff α (γ + 1) m := by
          rw [pow_succ', div_eq_mul_inv]; ring
    _ = γ ^ (m + 1) * tCoeff α γ m -
          (1 - α)⁻¹ * (γ ^ (m + 1) * (1 + γ⁻¹) ^ m) * tCoeff α (γ + 1) m := by rw [← h1]
    _ = γ ^ (m + 1) * (tCoeff α γ m - (1 - α)⁻¹ * (1 + γ⁻¹) ^ m * tCoeff α (γ + 1) m) := by ring

/-! ### 4. Real polylogarithm and strict Gautschi-type bounds -/

/-- Real-valued polylogarithm `Li_s(α) = Re(Complex.polylog s α)` for `s, α : ℝ`. -/
noncomputable def realPolylog (s α : ℝ) : ℝ :=
  (Complex.polylog (s : ℂ) (α : ℂ)).re

/-- Unfolding identity for `realPolylog`. -/
theorem realPolylog_def (s α : ℝ) :
    realPolylog s α = (Complex.polylog (s : ℂ) (α : ℂ)).re := rfl

/-- Convergent series expansion `∑' n, α ^ (n + 1) / (n + 1)^s = realPolylog s α` for `|α| < 1`. -/
theorem hasSum_realPolylog (s : ℝ) {α : ℝ} (hα : |α| < 1) :
    HasSum (fun n : ℕ ↦ α ^ (n + 1) / ((n + 1 : ℝ) ^ s)) (realPolylog s α) := by
  have hw : ‖(α : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hα
  have hc := Complex.reCLM.hasSum (Complex.hasSum_polylog (s : ℂ) hw)
  rw [Complex.reCLM_apply, ← realPolylog_def] at hc
  refine hc.congr_fun fun n ↦ ?_
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hterm : ((α ^ (n + 1) / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) =
      (α : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (s : ℂ)) := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_cpow hn0]
    push_cast; rfl
  rw [Complex.reCLM_apply, ← hterm, Complex.ofReal_re]

private lemma strictConvexOn_log_Gamma_Ioi :
    StrictConvexOn ℝ (Set.Ioi 0) (Real.log ∘ Real.Gamma) := by
  have hcont : ContinuousOn (Real.log ∘ Real.Gamma) (Set.Ioi 0) := fun x hx ↦
    (Real.differentiableAt_log_Gamma fun m ↦ by linarith [Set.mem_Ioi.mp hx]).continuousAt
      |>.continuousWithinAt
  have hderiv : Set.EqOn (deriv (Real.log ∘ Real.Gamma)) Real.digamma (Set.Ioi 0) := fun x hx ↦
    (Real.digamma_eq_deriv_log_Gamma fun m ↦ by linarith [Set.mem_Ioi.mp hx]).symm
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]
  exact Real.strictMonoOn_digamma_Ioi.congr (fun x hx ↦ (hderiv hx).symm)

private lemma Gamma_one_add_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Real.Gamma (1 + γ) < 1 := by
  have hconv := strictConvexOn_log_Gamma_Ioi.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num) (sub_pos.mpr hγ1) hγ0
    (by ring : 1 - γ + γ = 1)
  simp only [smul_eq_mul, Function.comp_apply,
    show (1 - γ) * 1 + γ * 2 = 1 + γ by ring,
    Real.Gamma_one, Real.Gamma_two, Real.log_one, mul_zero, add_zero] at hconv
  have h1 := (Real.log_lt_iff_lt_exp (Real.Gamma_pos_of_pos (by positivity))).mp hconv
  rwa [Real.exp_zero] at h1

private lemma one_lt_Gamma_of_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 < Real.Gamma γ := by
  have hconv := strictConvexOn_log_Gamma_Ioi.2 (Set.mem_Ioi.mpr hγ0)
    (Set.mem_Ioi.mpr (by linarith : 0 < γ + 1)) (by linarith) hγ0 (sub_pos.mpr hγ1)
    (by ring : γ + (1 - γ) = 1)
  simp only [smul_eq_mul, Function.comp_apply,
    show γ * γ + (1 - γ) * (γ + 1) = 1 by ring,
    Real.Gamma_one, Real.log_one] at hconv
  have h1 : Real.Gamma (γ + 1) = Real.Gamma (1 + γ) := by ring_nf
  have hlog_neg : Real.log (Real.Gamma (γ + 1)) < 0 := by
    rw [h1]
    exact Real.log_neg (Real.Gamma_pos_of_pos (by positivity)) (Gamma_one_add_lt_one hγ0 hγ1)
  have hmul_neg : (1 - γ) * Real.log (Real.Gamma (γ + 1)) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hγ1) hlog_neg
  have hlog_pos : 0 < Real.log (Real.Gamma γ) := by
    have : 0 < γ * Real.log (Real.Gamma γ) := by linarith
    exact (mul_pos_iff_of_pos_left hγ0).mp this
  have hexp := (Real.lt_log_iff_exp_lt (Real.Gamma_pos_of_pos hγ0)).mp hlog_pos
  rwa [Real.exp_zero] at hexp

private lemma ascPochhammer_mul_Gamma_eq {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    (ascPochhammer ℝ n).eval γ * Real.Gamma γ = Real.Gamma ((n : ℝ) + γ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.cast_succ,
      show (n : ℝ) + 1 + γ = ((n : ℝ) + γ) + 1 by ring,
      Real.Gamma_add_one (by positivity), ← ih]; ring

private lemma ascPochhammer_div_factorial_eq_Gamma_div {γ : ℝ} (hγ : 0 < γ) (l : ℕ) :
    (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) =
      (Real.Gamma γ)⁻¹ * (Real.Gamma ((l : ℝ) + γ) / Real.Gamma ((l : ℝ) + 1)) := by
  have hGγ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  rw [← Real.Gamma_nat_eq_factorial l, ← ascPochhammer_mul_Gamma_eq (γ := γ) hγ l]
  field_simp

private lemma Gamma_add_div_Gamma_succ_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (k : ℕ) :
    Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1) ≤ (k + 1 : ℝ) ^ (γ - 1) := by
  have hx : 0 < (k + 1 : ℝ) := by positivity
  have h := Real.Gamma_add_div_Gamma_le_rpow hx ⟨hγ0.le, hγ1.le⟩
  rw [Real.Gamma_add_one hx.ne']
  calc
    Real.Gamma ((k + 1 : ℝ) + γ) / ((k + 1 : ℝ) * Real.Gamma (k + 1 : ℝ))
        = (Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma (k + 1 : ℝ)) / (k + 1 : ℝ) := by
            rw [div_div, mul_comm]
    _ ≤ (k + 1 : ℝ) ^ γ / (k + 1 : ℝ) := div_le_div_of_nonneg_right h hx.le
    _ = (k + 1 : ℝ) ^ (γ - 1) := by rw [← Real.rpow_sub_one hx.ne']

private lemma Gamma_add_div_Gamma_succ_ge {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (k : ℕ) :
    ((k + 1 : ℝ) + γ - 1) * (k + 1 : ℝ) ^ (γ - 2) ≤
      Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one,
      show (1 : ℝ) + γ = γ + 1 by ring, Real.Gamma_add_one hγ0.ne']
    nlinarith [one_lt_Gamma_of_lt_one hγ0 hγ1]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    push_cast
    have hx : 0 < (m : ℝ) + 1 := by positivity
    have h := Real.mul_rpow_le_Gamma_add_div_Gamma hx ⟨hγ0.le, hγ1.le⟩
    have h1 : (m : ℝ) + 1 + 1 + γ = ((m : ℝ) + 1 + γ) + 1 := by ring
    have h2 : (m : ℝ) + 1 + 1 + 1 = ((m : ℝ) + 1 + 1) + 1 := by ring
    rw [h1, h2, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one hx.ne']
    have hG_ne : (m : ℝ) + 1 ≠ 0 := hx.ne'
    have hG2_ne : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hGm_ne : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    have hmul1 : (((m : ℝ) + 1 + γ) * Real.Gamma ((m : ℝ) + 1 + γ)) /
        (((m : ℝ) + 1 + 1) * (((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1))) =
        (((m : ℝ) + 1 + γ) / (((m : ℝ) + 1 + 1) * ((m : ℝ) + 1))) *
          (Real.Gamma ((m : ℝ) + 1 + γ) / Real.Gamma ((m : ℝ) + 1)) := by
      field_simp [hG_ne, hG2_ne, hGm_ne]
    rw [hmul1]
    have hstep1 : (((m : ℝ) + 1 + γ) / (((m : ℝ) + 1 + 1) * ((m : ℝ) + 1))) *
          (((m : ℝ) + 1) * ((m : ℝ) + 1 + γ) ^ (γ - 1)) ≤
        (((m : ℝ) + 1 + γ) / (((m : ℝ) + 1 + 1) * ((m : ℝ) + 1))) *
          (Real.Gamma ((m : ℝ) + 1 + γ) / Real.Gamma ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    refine le_trans ?_ hstep1
    have hrpow : ((m : ℝ) + 1 + 1) ^ (γ - 1) ≤ ((m : ℝ) + 1 + γ) ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have halg : (((m : ℝ) + 1 + γ) + 1 - 1) * ((m : ℝ) + 1 + 1) ^ (γ - 2) =
        (((m : ℝ) + 1 + γ) / ((m : ℝ) + 1 + 1)) * ((m : ℝ) + 1 + 1) ^ (γ - 1) := by
      have hp : ((m : ℝ) + 1 + 1) ^ (γ - 2) = ((m : ℝ) + 1 + 1) ^ (γ - 1) / ((m : ℝ) + 1 + 1) := by
        rw [← Real.rpow_sub_one (by positivity)]; congr 1; ring
      rw [hp]; ring
    have hrhs : (((m : ℝ) + 1 + γ) / (((m : ℝ) + 1 + 1) * ((m : ℝ) + 1))) *
        (((m : ℝ) + 1) * ((m : ℝ) + 1 + γ) ^ (γ - 1)) =
        (((m : ℝ) + 1 + γ) / ((m : ℝ) + 1 + 1)) * ((m : ℝ) + 1 + γ) ^ (γ - 1) := by
      field_simp [hG_ne]
    rw [halg, hrhs]
    exact mul_le_mul_of_nonneg_left hrpow (by positivity)

private lemma abs_tCoeff_eq_tsum_succ {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n) :
    |tCoeff α γ n| = (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) *
      ∑' k : ℕ, ((k + 1 : ℝ) ^ n * (Real.Gamma ((k + 1 : ℝ) + γ) /
        Real.Gamma ((k + 1 : ℝ) + 1)) * α ^ (k + 1)) := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  rw [abs_tCoeff_eq hα0 hα1 hγ n, tCoeff_eq_tsum hαabs n]
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (1 - α) ^ γ *
      ∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l) =
      (1 - α) ^ γ * (γ ^ n)⁻¹ *
        ∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l := by
    have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; simp
    calc
      _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((1 - α) ^ γ * (γ ^ n)⁻¹ *
          ∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l) := by
            ring
      _ = _ := by rw [h1, one_mul]
  rw [hsign]
  have hsum := (hasSum_power_mul_ascPochhammer (γ := γ) hαabs n).summable.congr fun l ↦
    show α ^ l * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * (l : ℝ) ^ n =
      (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l by ring
  rw [hsum.tsum_eq_zero_add, Nat.cast_zero, zero_pow (by omega : n ≠ 0), zero_mul, zero_mul,
    zero_add]
  have hcongr : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ n *
        ((ascPochhammer ℝ (k + 1)).eval γ / ((k + 1).factorial : ℝ)) * α ^ (k + 1)) =
      (Real.Gamma γ)⁻¹ * ∑' k : ℕ, ((k + 1 : ℝ) ^ n *
        (Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1)) * α ^ (k + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [ascPochhammer_div_factorial_eq_Gamma_div hγ (k + 1), Nat.cast_succ]
    ring
  rw [hcongr, div_eq_mul_inv]; ring

private lemma polylog_term_eq (n : ℕ) (a α : ℝ) (k : ℕ) :
    α ^ (k + 1) / ((k + 1 : ℝ) ^ (-(n : ℝ) - a)) =
      (k + 1 : ℝ) ^ n * (k + 1 : ℝ) ^ a * α ^ (k + 1) := by
  have hk : 0 < (k + 1 : ℝ) := by positivity
  rw [div_eq_mul_inv, ← Real.rpow_neg hk.le, show -(-(n : ℝ) - a) = (n : ℝ) + a by ring,
    Real.rpow_add hk, Real.rpow_natCast]; ring

private lemma summable_gammaSuccRatio_series {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) :
    Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ n *
      (Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1)) * α ^ (k + 1) := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  refine (hasSum_realPolylog (-(n : ℝ) - γ + 1) hαabs).summable.of_norm_bounded fun k ↦ ?_
  have hnn : 0 ≤ (k + 1 : ℝ) ^ n *
      (Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1)) * α ^ (k + 1) := by positivity
  rw [Real.norm_of_nonneg hnn, show -(n : ℝ) - γ + 1 = -(n : ℝ) - (γ - 1) by ring,
    polylog_term_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Gamma_add_div_Gamma_succ_le hγ0 hγ1 k) (by positivity))
    (pow_nonneg hα0.le _)

/-- Strict polylogarithm upper bound on `|tCoeff α γ n|` for `0 < α < 1`, `0 < γ < 1`, and
`1 ≤ n`. -/
theorem abs_tCoeff_lt_polylog {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n) :
    |tCoeff α γ n| <
      (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) * realPolylog (-(n : ℝ) - γ + 1) α := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpref : 0 < (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) :=
    mul_pos (Real.rpow_pos_of_pos h1α γ)
      (div_pos (inv_pos.mpr (pow_pos hγ0 n)) (Real.Gamma_pos_of_pos hγ0))
  have hpoly := hasSum_realPolylog (-(n : ℝ) - γ + 1) hαabs
  rw [abs_tCoeff_eq_tsum_succ hα0 hα1 hγ0 hn, ← hpoly.tsum_eq]
  refine mul_lt_mul_of_pos_left ?_ hpref
  refine (summable_gammaSuccRatio_series hα0 hα1 hγ0 hγ1 n).tsum_lt_tsum (fun k ↦ ?_) (i := 0)
    ?_ hpoly.summable
  · rw [show -(n : ℝ) - γ + 1 = -(n : ℝ) - (γ - 1) by ring, polylog_term_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Gamma_add_div_Gamma_succ_le hγ0 hγ1 k) (by positivity))
      (pow_nonneg hα0.le _)
  · rw [show -(n : ℝ) - γ + 1 = -(n : ℝ) - (γ - 1) by ring, polylog_term_eq]
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul, Real.one_rpow,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one, pow_one]
    simpa using mul_lt_mul_of_pos_right (Gamma_one_add_lt_one hγ0 hγ1) hα0

/-- Strict polylogarithm lower bound on `|tCoeff α γ n|` for `0 < α < 1`, `0 < γ < 1`, and
`1 ≤ n`. -/
theorem polylog_lt_abs_tCoeff {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) *
        (realPolylog (-(n : ℝ) - γ + 1) α - (1 - γ) * realPolylog (-(n : ℝ) - γ + 2) α) <
      |tCoeff α γ n| := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpref : 0 < (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) :=
    mul_pos (Real.rpow_pos_of_pos h1α γ)
      (div_pos (inv_pos.mpr (pow_pos hγ0 n)) (Real.Gamma_pos_of_pos hγ0))
  have hsub := (hasSum_realPolylog (-(n : ℝ) - γ + 1) hαabs).sub
    ((hasSum_realPolylog (-(n : ℝ) - γ + 2) hαabs).mul_left (1 - γ))
  rw [abs_tCoeff_eq_tsum_succ hα0 hα1 hγ0 hn, ← hsub.tsum_eq]
  refine mul_lt_mul_of_pos_left ?_ hpref
  have hlow_eq : ∀ k : ℕ,
      α ^ (k + 1) / ((k + 1 : ℝ) ^ (-(n : ℝ) - γ + 1)) -
          (1 - γ) * (α ^ (k + 1) / ((k + 1 : ℝ) ^ (-(n : ℝ) - γ + 2))) =
        (k + 1 : ℝ) ^ n * (((k + 1 : ℝ) + γ - 1) * (k + 1 : ℝ) ^ (γ - 2)) * α ^ (k + 1) :=
    fun k ↦ by
      have hk : 0 < (k + 1 : ℝ) := by positivity
      rw [show -(n : ℝ) - γ + 1 = -(n : ℝ) - (γ - 1) by ring,
        show -(n : ℝ) - γ + 2 = -(n : ℝ) - (γ - 2) by ring, polylog_term_eq, polylog_term_eq,
        show (k + 1 : ℝ) ^ (γ - 1) = (k + 1 : ℝ) * (k + 1 : ℝ) ^ (γ - 2) by
          rw [← Real.rpow_one_add' hk.le (by linarith)]; congr 1; ring]
      ring
  refine hsub.summable.tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_
    (summable_gammaSuccRatio_series hα0 hα1 hγ0 hγ1 n)
  · rw [hlow_eq k]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Gamma_add_div_Gamma_succ_ge hγ0 hγ1 k) (by positivity))
      (pow_nonneg hα0.le _)
  · rw [hlow_eq 0]
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul, Real.one_rpow,
      mul_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one, pow_one,
      show (1 : ℝ) + γ = γ + 1 by ring, Real.Gamma_add_one hγ0.ne', add_sub_cancel_right]
    exact mul_lt_mul_of_pos_right
      (by simpa using mul_lt_mul_of_pos_left (one_lt_Gamma_of_lt_one hγ0 hγ1) hγ0) hα0

/-! ### 5. Singular zeta expansion and large-`n` asymptotics of the polylogarithm bounds -/

/-- Real singular expansion of `realPolylog (-(n : ℝ) - γ + 1) α` for `0 < α < 1`, `0 < γ`,
`1 ≤ n`, and `log α⁻¹ < 2π`. -/
theorem realPolylog_eq_Gamma_add_tsum {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n) (hlog : Real.log α⁻¹ < 2 * Real.pi) :
    realPolylog (-(n : ℝ) - γ + 1) α =
      Real.Gamma ((n : ℝ) + γ) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ) +
        ∑' k : ℕ, (riemannZeta (1 - ((n : ℝ) + γ) - (k : ℂ))).re / (k.factorial : ℝ) *
          (Real.log α) ^ k := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 < (n : ℝ) + γ := by linarith
  have hlog_pos : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv₀ hα0 |>.mpr hα1)
  let μ : ℂ := (Real.log α : ℂ)
  have hlog_eq : Real.log α = -Real.log α⁻¹ := by rw [Real.log_inv, neg_neg]
  have hμ_re : μ.re < 0 := by
    rw [Complex.ofReal_re, hlog_eq]; linarith
  have hμ_norm : ‖μ‖ < 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, hlog_eq, abs_neg, abs_of_pos hlog_pos]; exact hlog
  have hexp_μ : Complex.exp μ = (α : ℂ) := by
    simp only [μ, ← Complex.ofReal_exp, Real.exp_log hα0]
  have hs_eq : (1 : ℂ) - (((n : ℝ) + γ : ℝ) : ℂ) = ((-(n : ℝ) - γ + 1 : ℝ) : ℂ) := by
    push_cast; ring
  have hmain := Complex.polylog_one_sub_exp_eq_Gamma_add_tsum hp hμ_re hμ_norm
  rw [hexp_μ] at hmain
  have hre := congrArg Complex.re hmain
  rw [Complex.add_re] at hre
  have hpoly_lhs : (Complex.polylog (1 - (((n : ℝ) + γ : ℝ) : ℂ)) (α : ℂ)).re =
      realPolylog (-(n : ℝ) - γ + 1) α := by rw [hs_eq, ← realPolylog_def]
  have hlead : (Complex.Gamma (((n : ℝ) + γ : ℝ) : ℂ) * (-μ) ^ (-(((n : ℝ) + γ : ℝ) : ℂ))).re =
      Real.Gamma ((n : ℝ) + γ) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ) := by
    have hneg_μ : -μ = ((Real.log α⁻¹ : ℝ) : ℂ) := by
      simp only [μ, hlog_eq, ← Complex.ofReal_neg, neg_neg]
    have hexp_c : -(((n : ℝ) + γ : ℝ) : ℂ) = ((-(n : ℝ) - γ : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.Gamma_ofReal, hneg_μ, hexp_c, ← Complex.ofReal_cpow hlog_pos.le,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsum_c := Complex.summable_zeta_div_factorial_mul_pow hp hμ_norm
  have htail : (∑' k : ℕ, riemannZeta (1 - (((n : ℝ) + γ : ℝ) : ℂ) - (k : ℂ)) /
        (k.factorial : ℂ) * μ ^ k).re =
      ∑' k : ℕ, (riemannZeta (1 - ((n : ℝ) + γ) - (k : ℂ))).re / (k.factorial : ℝ) *
        (Real.log α) ^ k := by
    have hre_tsum := Complex.reCLM.map_tsum hsum_c
    rw [Complex.reCLM_apply] at hre_tsum
    rw [hre_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [Complex.reCLM_apply, μ]
    have hcast : (1 : ℂ) - (((n : ℝ) + γ : ℝ) : ℂ) - (k : ℂ) =
        1 - ((n : ℝ) + γ) - (k : ℂ) := by push_cast; rfl
    have hfac : ((k.factorial : ℂ))⁻¹ * (Real.log α : ℂ) ^ k =
        (((k.factorial : ℝ)⁻¹ * (Real.log α) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, div_eq_mul_inv, mul_assoc, hfac, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hpoly_lhs, hlead, htail] at hre
  exact hre

private lemma summable_int_rpow_two (p : ℝ) (hp : 1 < p) :
    Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else |(m : ℝ)| ^ (-p) :=
  (Real.summable_abs_int_rpow hp).congr fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [Real.zero_rpow (by linarith : -p ≠ 0)]
    · simp [hm]

private lemma exists_realPolylog_sub_Gamma_mul_rpow_le {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) :
    ∃ C₀ : ℝ, ∃ q : ℝ, 0 ≤ C₀ ∧ 0 ≤ q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop,
      |realPolylog (-(n : ℝ) - s + 1) α -
          Real.Gamma ((n : ℝ) + s) * (Real.log α⁻¹) ^ (-(n : ℝ) - s)| ≤
        C₀ * q ^ n * (Real.Gamma ((n : ℝ) + s) * (Real.log α⁻¹) ^ (-(n : ℝ) - s)) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv₀ hα0 |>.mpr hα1)
  set L : ℝ := Real.log α⁻¹
  set R : ℝ := Real.sqrt (L ^ 2 + 4 * Real.pi ^ 2)
  have hLR : L < R := by
    rw [← Real.sqrt_sq hL.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg L) (by linarith [sq_pos_of_pos Real.pi_pos])
  have hR_pos : 0 < R := hL.trans hLR
  have hq0 : 0 < L / R := div_pos hL hR_pos
  have hq1 : L / R < 1 := (div_lt_one hR_pos).mpr hLR
  set S₂ : ℝ := ∑' m : ℤ, if m = 0 then (0 : ℝ) else |(m : ℝ)| ^ (-(2 : ℝ))
  have hS₂_sum := summable_int_rpow_two 2 one_lt_two
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun m ↦ by split_ifs <;> positivity
  set C₀ : ℝ := S₂ * (R / (2 * Real.pi)) ^ 2 * (L / R) ^ s
  refine ⟨C₀, L / R, by positivity, hq0.le, hq1, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : 1 < (n : ℝ) + s := by linarith
  let μ : ℂ := (-L : ℝ)
  have hμ_re : μ.re < 0 := by simp [μ, hL]
  have hexp_μ : Complex.exp μ = (α : ℂ) := by
    simp only [μ, L, Real.log_inv, neg_neg, ← Complex.ofReal_exp, Real.exp_log hα0]
  have hs_eq : (1 : ℂ) - (((n : ℝ) + s : ℝ) : ℂ) = ((-(n : ℝ) - s + 1 : ℝ) : ℂ) := by
    push_cast; ring
  have hpois := Complex.polylog_one_sub_exp_eq_tsum_int hp1 hμ_re
  rw [hexp_μ, hs_eq] at hpois
  let T : ℤ → ℂ := fun m ↦
    Complex.Gamma (((n : ℝ) + s : ℝ) : ℂ) *
      (-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ (-(((n : ℝ) + s : ℝ) : ℂ))
  have hT0 : T 0 = ((Real.Gamma ((n : ℝ) + s) * L ^ (-(n : ℝ) - s) : ℝ) : ℂ) := by
    dsimp [T, μ]
    have hneg : -((-L : ℝ) : ℂ) = (L : ℂ) := by simp
    have hexp_c : -(((n : ℝ) + s : ℝ) : ℂ) = ((-(n : ℝ) - s : ℝ) : ℂ) := by push_cast; ring
    rw [Int.cast_zero, mul_zero, add_zero, hneg, hexp_c, Complex.Gamma_ofReal,
      ← Complex.ofReal_cpow hL.le, Complex.ofReal_mul]
  have hT_norm : ∀ m : ℤ, m ≠ 0 →
      ‖T m‖ ≤ Real.Gamma ((n : ℝ) + s) * (R / (2 * Real.pi)) ^ 2 *
        R ^ (-(n : ℝ) - s) * |(m : ℝ)| ^ (-(2 : ℝ)) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hm_pos : 0 < |(m : ℝ)| := zero_lt_one.trans_le hm1
    have hw_eq : -μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
        ⟨L, 2 * Real.pi * (m : ℝ)⟩ := by apply Complex.ext <;> simp [μ]
    set W : ℝ := ‖-μ + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖
    have hnsq : Complex.normSq ⟨L, 2 * Real.pi * (m : ℝ)⟩ =
        L ^ 2 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by
      simp only [Complex.normSq_mk]; ring
    have hW_ge_R : R ≤ W := by
      rw [show W = Real.sqrt (Complex.normSq ⟨L, 2 * Real.pi * (m : ℝ)⟩) by
        simp [W, hw_eq, Complex.norm_def]]
      refine Real.sqrt_le_sqrt ?_
      have hm_sq : 1 ≤ (m : ℝ) ^ 2 := by nlinarith [sq_abs (m : ℝ), hm1]
      rw [hnsq]; nlinarith [sq_pos_of_pos Real.pi_pos]
    have hW_ge_im : 2 * Real.pi * |(m : ℝ)| ≤ W := by
      rw [show W = Real.sqrt (Complex.normSq ⟨L, 2 * Real.pi * (m : ℝ)⟩) by
        simp [W, hw_eq, Complex.norm_def]]
      refine Real.le_sqrt_of_sq_le ?_
      rw [hnsq, mul_pow, sq_abs]; nlinarith [sq_nonneg L]
    have hW_pos : 0 < W := hR_pos.trans_le hW_ge_R
    have hexp_c : -(((n : ℝ) + s : ℝ) : ℂ) = ((-(n : ℝ) - s : ℝ) : ℂ) := by push_cast; ring
    have hW_split : W ^ (-(n : ℝ) - s) = W ^ (-(2 : ℝ)) * W ^ (2 - (n : ℝ) - s) := by
      rw [← Real.rpow_add hW_pos]; congr 1; ring
    have hW1 : W ^ (-(2 : ℝ)) ≤ (2 * Real.pi * |(m : ℝ)|) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hW_ge_im (by norm_num)
    have hW2 : W ^ (2 - (n : ℝ) - s) ≤ R ^ (2 - (n : ℝ) - s) :=
      Real.rpow_le_rpow_of_nonpos hR_pos hW_ge_R (by linarith)
    have hR_split : (2 * Real.pi * |(m : ℝ)|) ^ (-(2 : ℝ)) * R ^ (2 - (n : ℝ) - s) =
        (R / (2 * Real.pi)) ^ 2 * R ^ (-(n : ℝ) - s) * |(m : ℝ)| ^ (-(2 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hm_pos.le,
        show (2 : ℝ) - (n : ℝ) - s = 2 + (-(n : ℝ) - s) by ring,
        Real.rpow_add hR_pos, Real.rpow_neg (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, div_pow]
      ring
    dsimp [T]
    rw [norm_mul, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le,
      hexp_c, Complex.norm_cpow_real]
    change Real.Gamma ((n : ℝ) + s) * W ^ (-(n : ℝ) - s) ≤ _
    rw [hW_split]
    calc
      Real.Gamma ((n : ℝ) + s) * (W ^ (-(2 : ℝ)) * W ^ (2 - (n : ℝ) - s))
          ≤ Real.Gamma ((n : ℝ) + s) *
              ((2 * Real.pi * |(m : ℝ)|) ^ (-(2 : ℝ)) * R ^ (2 - (n : ℝ) - s)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hW1 hW2 (by positivity) (by positivity))
              (Real.Gamma_pos_of_pos (by positivity)).le
      _ = _ := by rw [hR_split]; ring
  have hT_rest_norm : Summable fun m : ℤ ↦ ‖if m = 0 then (0 : ℂ) else T m‖ := by
    refine (hS₂_sum.mul_left
      (Real.Gamma ((n : ℝ) + s) * (R / (2 * Real.pi)) ^ 2 *
        R ^ (-(n : ℝ) - s))).of_norm_bounded fun m ↦ ?_
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, norm_norm]; exact (hT_norm m hm).trans_eq (by ring)
  have htsum_sub : ∑' m : ℤ, T m - T 0 = ∑' m : ℤ, if m = 0 then 0 else T m := by
    have htot := (hasSum_ite_eq (0 : ℤ) (T 0)).add hT_rest_norm.of_norm.hasSum
    have hcongr : (fun m : ℤ ↦ (if m = 0 then T 0 else 0) + (if m = 0 then 0 else T m)) = T := by
      funext m; by_cases hm : m = 0 <;> simp [hm]
    rw [hcongr] at htot; rw [htot.tsum_eq]; ring
  have hre_diff : realPolylog (-(n : ℝ) - s + 1) α -
      Real.Gamma ((n : ℝ) + s) * L ^ (-(n : ℝ) - s) =
      (Complex.polylog ((-(n : ℝ) - s + 1 : ℝ) : ℂ) (α : ℂ) - T 0).re := by
    rw [realPolylog_def, hT0, Complex.sub_re, Complex.ofReal_re]
  rw [hre_diff, hpois]
  change |(∑' m : ℤ, T m - T 0).re| ≤ _
  rw [htsum_sub]
  have hle : |(∑' m : ℤ, if m = 0 then 0 else T m).re| ≤
      (Real.Gamma ((n : ℝ) + s) * (R / (2 * Real.pi)) ^ 2 * R ^ (-(n : ℝ) - s)) * S₂ := by
    refine ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm hT_rest_norm)).trans ?_
    rw [← tsum_mul_left]
    refine hT_rest_norm.tsum_le_tsum (fun m ↦ ?_) (hS₂_sum.mul_left _)
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]; exact hT_norm m hm
  have hratio : R ^ (-(n : ℝ) - s) = (L / R) ^ s * (L / R) ^ n * L ^ (-(n : ℝ) - s) := by
    have h1 : (L / R) ^ s * (L / R) ^ n = (L / R) ^ ((n : ℝ) + s) := by
      rw [mul_comm, ← Real.rpow_natCast, ← Real.rpow_add hq0]
    rw [h1, Real.div_rpow hL.le hR_pos.le, show -(n : ℝ) - s = -((n : ℝ) + s) by ring,
      Real.rpow_neg hR_pos.le, Real.rpow_neg hL.le]
    field_simp [(Real.rpow_pos_of_pos hL ((n : ℝ) + s)).ne']
  exact hle.trans_eq (by rw [hratio]; dsimp [C₀]; ring)

/-- Unconditional large-`n` asymptotic equivalence of `realPolylog (-(n : ℝ) - s + 1) α` with
`Real.Gamma (n + s) * (log α⁻¹)^(-n - s)` for all `0 < α < 1` and `0 < s`. -/
theorem realPolylog_isEquivalent_Gamma_mul_rpow {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) :
    (fun n : ℕ ↦ realPolylog (-(n : ℝ) - s + 1) α) ~[atTop]
      (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + s) * (Real.log α⁻¹) ^ (-(n : ℝ) - s)) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv₀ hα0 |>.mpr hα1)
  obtain ⟨C₀, q, _, hq0, hq1, hbound⟩ := exists_realPolylog_sub_Gamma_mul_rpow_le hα0 hα1 hs
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim0 : Tendsto (fun n : ℕ ↦ C₀ * q ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C₀
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0)
    filter_upwards [hbound] with n hn
    have hden_pos : 0 < Real.Gamma ((n : ℝ) + s) * (Real.log α⁻¹) ^ (-(n : ℝ) - s) :=
      mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hL _)
    rw [Pi.div_apply, Real.norm_eq_abs, div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos,
      div_le_iff₀ hden_pos]
    exact hn
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hL _)).ne'

/-- Large-`n` asymptotic equivalence of the polylogarithm upper-bound expression with
`(1 - α)^γ * ((γ)_n / γ^n) * (log α⁻¹)^(-n - γ)` for all `0 < α < 1` and `0 < γ`. -/
theorem polylog_upperBound_isEquivalent {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    (fun n : ℕ ↦ (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) *
        realPolylog (-(n : ℝ) - γ + 1) α) ~[atTop]
      (fun n : ℕ ↦ (1 - α) ^ γ * ((ascPochhammer ℝ n).eval γ / γ ^ n) *
        (Real.log α⁻¹) ^ (-(n : ℝ) - γ)) := by
  have hG_ne : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  refine ((IsEquivalent.refl (u := fun n : ℕ ↦ (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ))).mul
    (realPolylog_isEquivalent_Gamma_mul_rpow hα0 hα1 hγ)).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.mul_apply]; rw [← ascPochhammer_mul_Gamma_eq (γ := γ) hγ n]
  field_simp [hG_ne, pow_ne_zero n hγ.ne']

/-- Large-`n` asymptotic equivalence of the polylogarithm lower-bound expression with
`(1 - α)^γ * ((γ)_n / γ^n) * (log α⁻¹)^(-n - γ)` for all `0 < α < 1` and `0 < γ`. -/
theorem polylog_lowerBound_isEquivalent {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) :
    (fun n : ℕ ↦ (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) *
        (realPolylog (-(n : ℝ) - γ + 1) α - (1 - γ) * realPolylog (-(n : ℝ) - γ + 2) α)) ~[atTop]
      (fun n : ℕ ↦ (1 - α) ^ γ * ((ascPochhammer ℝ n).eval γ / γ ^ n) *
        (Real.log α⁻¹) ^ (-(n : ℝ) - γ)) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv₀ hα0 |>.mpr hα1)
  set L : ℝ := Real.log α⁻¹
  have h1 := realPolylog_isEquivalent_Gamma_mul_rpow hα0 hα1 hγ0
  have h2 : (fun k : ℕ ↦ realPolylog (-(k : ℝ) - γ + 2) α) =o[atTop]
      (fun k : ℕ ↦ Real.Gamma ((k : ℝ) + γ) * L ^ (-(k : ℝ) - γ)) := by
    have hsmall : (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + γ) * L ^ (-(m : ℝ) - γ)) =o[atTop]
        (fun m : ℕ ↦ Real.Gamma (((m + 1 : ℕ) : ℝ) + γ) *
          L ^ (-((m + 1 : ℕ) : ℝ) - γ)) := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have hlim : Tendsto (fun m : ℕ ↦ L / ((m : ℝ) + γ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m _
        have hmγ : (0 : ℝ) < (m : ℝ) + γ := by positivity
        have hG : Real.Gamma (((m + 1 : ℕ) : ℝ) + γ) =
            ((m : ℝ) + γ) * Real.Gamma ((m : ℝ) + γ) := by
          rw [Nat.cast_succ, show (m : ℝ) + 1 + γ = ((m : ℝ) + γ) + 1 by ring,
            Real.Gamma_add_one hmγ.ne']
        have hr : L ^ (-((m + 1 : ℕ) : ℝ) - γ) = L ^ (-(m : ℝ) - γ) * L⁻¹ := by
          rw [Nat.cast_succ, show -((m : ℝ) + 1) - γ = (-(m : ℝ) - γ) + (-1 : ℝ) by ring,
            Real.rpow_add hL, Real.rpow_neg_one]
        rw [hG, hr]
        field_simp [(Real.Gamma_pos_of_pos hmγ).ne', (Real.rpow_pos_of_pos hL _).ne',
          hmγ.ne', hL.ne']
      · filter_upwards [eventually_ge_atTop 1] with m _ h0
        exact absurd h0
          (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hL _)).ne'
    have h_m : (fun m : ℕ ↦ realPolylog (-((m + 1 : ℕ) : ℝ) - γ + 2) α) =o[atTop]
        (fun m : ℕ ↦ Real.Gamma (((m + 1 : ℕ) : ℝ) + γ) *
          L ^ (-((m + 1 : ℕ) : ℝ) - γ)) := by
      refine (h1.trans_isLittleO hsmall).congr' ?_ EventuallyEq.rfl
      filter_upwards with m; congr 1; push_cast; ring
    rw [Asymptotics.isLittleO_iff] at h_m ⊢
    intro c hc
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_m hc)
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hN m (by omega)
  have hdiff_eqv : (fun n : ℕ ↦ realPolylog (-(n : ℝ) - γ + 1) α -
        (1 - γ) * realPolylog (-(n : ℝ) - γ + 2) α) ~[atTop]
      (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + γ) * L ^ (-(n : ℝ) - γ)) :=
    (IsEquivalent.sub_isLittleO IsEquivalent.refl
      ((h2.const_mul_left (1 - γ)).trans_isEquivalent h1.symm)).trans h1
  have hmul := (IsEquivalent.refl (u := fun n : ℕ ↦
    (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ))).mul hdiff_eqv
  exact hmul.trans (((IsEquivalent.refl (u := fun n : ℕ ↦
    (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ))).mul h1).symm.trans
      (polylog_upperBound_isEquivalent hα0 hα1 hγ0))

private lemma exists_Gamma_add_div_Gamma_succ_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      (k + 1 : ℝ) ^ (γ - 1) - (3 / 4 * (1 - γ)) * (k + 1 : ℝ) ^ (γ - 2) ≤
        Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1) ∧
      Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1) ≤
        (k + 1 : ℝ) ^ (γ - 1) - (γ * (1 - γ) / 4) * (k + 1 : ℝ) ^ (γ - 2) := by
  obtain ⟨R, _, C, hC, hRC⟩ := Complex.exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_sub_le
    (δ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) (γ : ℂ)
  refine ⟨Nat.ceil (max R (4 * C / (γ * (1 - γ)))), fun k hk ↦ ?_⟩
  have hceil : max R (4 * C / (γ * (1 - γ))) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hk_pos : 0 < (k + 1 : ℝ) := by positivity
  have hkR : R ≤ (k + 1 : ℝ) := by linarith [le_max_left R (4 * C / (γ * (1 - γ)))]
  have hC1 : C / (k + 1 : ℝ) ^ 2 ≤ (γ * (1 - γ) / 4) / (k + 1 : ℝ) := by
    have hc : 4 * C ≤ (k + 1 : ℝ) * (γ * (1 - γ)) :=
      (div_le_iff₀ (by positivity)).mp (by linarith [le_max_right R (4 * C / (γ * (1 - γ)))])
    rw [div_le_div_iff₀ (pow_pos hk_pos 2) hk_pos]; nlinarith
  have hC2 : C / (k + 1 : ℝ) ^ 2 ≤ ((1 - γ) / 4) / (k + 1 : ℝ) :=
    hC1.trans (div_le_div_of_nonneg_right (by nlinarith) hk_pos.le)
  let s : ℂ := ((k + 1 : ℝ) : ℂ)
  have hs_arg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show s = ((k + 1 : ℝ) : ℂ) from rfl, Complex.arg_ofReal_of_nonneg hk_pos.le]
    simp [Real.pi_nonneg]
  have hnorm_s : ‖s‖ = (k + 1 : ℝ) := by
    rw [show s = ((k + 1 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
  have hbound := hRC s hs_arg (hnorm_s ▸ hkR)
  let q : ℝ := Real.Gamma ((k + 1 : ℝ) + γ) / (Real.Gamma (k + 1 : ℝ) * (k + 1 : ℝ) ^ γ)
  have hc_lhs : Complex.Gamma (s + (γ : ℂ)) / (Complex.Gamma s * s ^ (γ : ℂ)) = (q : ℂ) := by
    rw [show s = ((k + 1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow hk_pos.le, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    dsimp [q]; push_cast; rfl
  have hc_rhs : (1 : ℂ) + (γ : ℂ) * ((γ : ℂ) - 1) / (2 * s) =
      ((1 + γ * (γ - 1) / (2 * (k + 1 : ℝ)) : ℝ) : ℂ) := by
    rw [show s = ((k + 1 : ℝ) : ℂ) from rfl]; push_cast; ring
  rw [hc_lhs, hc_rhs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hnorm_s] at hbound
  obtain ⟨hq_lo, hq_hi⟩ := abs_sub_le_iff.mp hbound
  have hlin : γ * (γ - 1) / (2 * (k + 1 : ℝ)) = -(γ * (1 - γ) / 2) / (k + 1 : ℝ) := by
    field_simp; ring
  have hq_upper : q ≤ 1 - (γ * (1 - γ) / 4) / (k + 1 : ℝ) := by
    have : 1 + -(γ * (1 - γ) / 2) / (k + 1 : ℝ) + (γ * (1 - γ) / 4) / (k + 1 : ℝ) =
        1 - (γ * (1 - γ) / 4) / (k + 1 : ℝ) := by ring
    linarith [hq_hi, hC1, hlin]
  have hq_lower : 1 - (3 / 4 * (1 - γ)) / (k + 1 : ℝ) ≤ q := by
    have h1 : (γ * (1 - γ) / 2 + (1 - γ) / 4) / (k + 1 : ℝ) ≤
        (3 / 4 * (1 - γ)) / (k + 1 : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hk_pos.le
    have h2 : 1 + -(γ * (1 - γ) / 2) / (k + 1 : ℝ) - ((1 - γ) / 4) / (k + 1 : ℝ) =
        1 - (γ * (1 - γ) / 2 + (1 - γ) / 4) / (k + 1 : ℝ) := by ring
    linarith [hq_lo, hC2, hlin, h1, h2]
  have hr_eq : Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1) =
      q * (k + 1 : ℝ) ^ (γ - 1) := by
    have hrp : (k + 1 : ℝ) ^ γ = (k + 1 : ℝ) * (k + 1 : ℝ) ^ (γ - 1) := by
      have := Real.rpow_sub_one hk_pos.ne' γ; field_simp [hk_pos.ne'] at this ⊢; linarith
    rw [Real.Gamma_add_one hk_pos.ne']; dsimp [q]; rw [hrp]
    field_simp [hk_pos.ne', (Real.Gamma_pos_of_pos hk_pos).ne', (Real.rpow_pos_of_pos hk_pos _).ne']
  have hmul : ∀ c : ℝ, (1 - c / (k + 1 : ℝ)) * (k + 1 : ℝ) ^ (γ - 1) =
      (k + 1 : ℝ) ^ (γ - 1) - c * (k + 1 : ℝ) ^ (γ - 2) := fun c ↦ by
    have hr2 : (k + 1 : ℝ) ^ (γ - 1) / (k + 1 : ℝ) = (k + 1 : ℝ) ^ (γ - 2) := by
      rw [← Real.rpow_sub_one hk_pos.ne']; congr 1; ring
    rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, hr2]
  have hnn : 0 ≤ (k + 1 : ℝ) ^ (γ - 1) := (Real.rpow_pos_of_pos hk_pos _).le
  rw [hr_eq]
  exact ⟨(hmul _).symm.trans_le (mul_le_mul_of_nonneg_right hq_lower hnn),
    (mul_le_mul_of_nonneg_right hq_upper hnn).trans_eq (hmul _)⟩

private lemma ascPochhammer_succ_ge_factorial_mul (γ : ℝ) (hγ : 0 < γ) (m : ℕ) :
    γ * (m.factorial : ℝ) ≤ (ascPochhammer ℝ (m + 1)).eval γ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_comm _ (γ + _)]
    calc γ * (((m : ℝ) + 1) * (m.factorial : ℝ))
        = ((m : ℝ) + 1) * (γ * (m.factorial : ℝ)) := by ring
      _ ≤ (γ + ((m : ℝ) + 1)) * (ascPochhammer ℝ (m + 1)).eval γ :=
          mul_le_mul (by linarith) ih (by positivity) (by positivity)

private lemma tendsto_mul_pow_div_Gamma_rpow {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (K₀ : ℕ) (M : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ - 1) *
        (M * (K₀ : ℝ) ^ n / (Real.Gamma ((n : ℝ) + γ) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ))))
      atTop (𝓝 0) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv₀ hα0 |>.mpr hα1)
  set L : ℝ := Real.log α⁻¹
  let C₁ : ℝ := (2 + γ) * |M| * L ^ γ * ((K₀ : ℝ) * L) ^ 2 / (γ * Real.Gamma γ)
  have hlim_shift : Tendsto (fun n : ℕ ↦
      C₁ * (((K₀ : ℝ) * L) ^ (n - 2) / ((n - 2).factorial : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.summable_pow_div_factorial ((K₀ : ℝ) * L)).tendsto_atTop_zero.const_mul C₁).comp
        (tendsto_sub_atTop_nat 2)
  refine squeeze_zero_norm' ?_ hlim_shift
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hG_ge : γ * Real.Gamma γ * ((m + 1).factorial : ℝ) ≤
      Real.Gamma (((m + 2 : ℕ) : ℝ) + γ) := by
    rw [← ascPochhammer_mul_Gamma_eq (γ := γ) hγ (m + 2)]
    nlinarith [ascPochhammer_succ_ge_factorial_mul γ hγ (m + 1), Real.Gamma_pos_of_pos hγ]
  have hL_pow : L ^ (-((m + 2 : ℕ) : ℝ) - γ) = (L ^ (m + 2) * L ^ γ)⁻¹ := by
    rw [show -((m + 2 : ℕ) : ℝ) - γ = -(((m + 2 : ℕ) : ℝ) + γ) by ring,
      Real.rpow_neg hL.le, Real.rpow_add hL, Real.rpow_natCast]
  have hG_pos : 0 < Real.Gamma (((m + 2 : ℕ) : ℝ) + γ) := Real.Gamma_pos_of_pos (by positivity)
  have hL_pos : 0 < L ^ (-((m + 2 : ℕ) : ℝ) - γ) := Real.rpow_pos_of_pos hL _
  have habsK : |(K₀ : ℝ)| = K₀ := abs_of_nonneg (Nat.cast_nonneg K₀)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by push_cast; linarith), abs_mul,
    abs_pow, habsK, abs_of_pos (mul_pos hG_pos hL_pos), hL_pow, add_tsub_cancel_right]
  calc (((m + 2 : ℕ) : ℝ) + γ - 1) * (|M| * (K₀ : ℝ) ^ (m + 2) /
          (Real.Gamma (((m + 2 : ℕ) : ℝ) + γ) * (L ^ (m + 2) * L ^ γ)⁻¹))
      = (((m + 2 : ℕ) : ℝ) + γ - 1) * (|M| * (K₀ : ℝ) ^ (m + 2) * (L ^ (m + 2) * L ^ γ) /
          Real.Gamma (((m + 2 : ℕ) : ℝ) + γ)) := by rw [div_mul_eq_div_div, div_inv_eq_mul]; ring
    _ ≤ ((2 + γ) * ((m : ℝ) + 1)) * (|M| * (K₀ : ℝ) ^ (m + 2) * (L ^ (m + 2) * L ^ γ) /
          (γ * Real.Gamma γ * (((m : ℝ) + 1) * (m.factorial : ℝ)))) := by
          refine mul_le_mul (by push_cast; nlinarith)
            (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
            (by positivity) (by positivity)
          simpa [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] using hG_ge
    _ = C₁ * (((K₀ : ℝ) * L) ^ m / (m.factorial : ℝ)) := by
          dsimp [C₁]; rw [mul_pow, pow_add, pow_add]
          field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), hγ.ne',
            (Real.Gamma_pos_of_pos hγ).ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
          ring

private lemma tendsto_add_sub_one_mul_polylog_sub_div {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (c : ℝ) (K₀ : ℕ) (M : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ - 1) *
        ((realPolylog (-(n : ℝ) - γ + 1) α - c * realPolylog (-(n : ℝ) - γ + 2) α +
          M * (K₀ : ℝ) ^ n) /
          (Real.Gamma ((n : ℝ) + γ) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ)) - 1))
      atTop (𝓝 (-c * Real.log α⁻¹)) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv₀ hα0 |>.mpr hα1)
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ - 1) *
      (realPolylog (-(n : ℝ) - γ + 1) α /
        (Real.Gamma ((n : ℝ) + γ) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ)) - 1)) atTop (𝓝 0) := by
    obtain ⟨C₀, q, _, hq0, hq1, hbound⟩ := exists_realPolylog_sub_Gamma_mul_rpow_le hα0 hα1 hγ
    have hq_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) * q ^ n) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le hq0 with rfl | hq_pos
      · exact tendsto_const_nhds.congr'
          (by filter_upwards [eventually_ge_atTop 1] with n hn; simp [Nat.ne_zero_of_lt hn])
      · refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log q)
            (neg_pos.mpr (Real.log_neg hq_pos hq1))).comp
          tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n _
        dsimp [Function.comp_apply]
        rw [Real.rpow_one, neg_neg, mul_comm (Real.log q) (n : ℝ), Real.exp_nat_mul,
          Real.exp_log hq_pos]
    have hlim : Tendsto (fun n : ℕ ↦ C₀ * ((n : ℝ) + γ - 1) * q ^ n) atTop (𝓝 0) := by
      have h0 := (hq_pow.const_mul C₀).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (C₀ * (γ - 1)))
      simp only [mul_zero, add_zero] at h0
      exact h0.congr' (Eventually.of_forall fun n ↦ by ring)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1, hbound] with n hn hbn
    have hden_pos : 0 < Real.Gamma ((n : ℝ) + γ) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ) :=
      mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hL _)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : 0 ≤ (n : ℝ) + γ - 1 := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn_pos, div_sub_one hden_pos.ne', abs_div,
      abs_of_pos hden_pos, mul_div_assoc', div_le_iff₀ hden_pos]
    exact (mul_le_mul_of_nonneg_left hbn hn_pos).trans_eq (by ring)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ - 1) *
      (realPolylog (-(n : ℝ) - γ + 2) α /
        (Real.Gamma ((n : ℝ) + γ) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ))))
      atTop (𝓝 (Real.log α⁻¹)) := by
    have heqv := (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun m ↦
      (mul_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.rpow_pos_of_pos hL _)).ne')).mp (realPolylog_isEquivalent_Gamma_mul_rpow hα0 hα1 hγ)
    have hshift := (heqv.comp (tendsto_sub_atTop_nat 1)).const_mul (Real.log α⁻¹)
    rw [mul_one] at hshift
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Function.comp_apply, Pi.div_apply, add_tsub_cancel_right]
    have hG : Real.Gamma (((m + 1 : ℕ) : ℝ) + γ) = ((m : ℝ) + γ) * Real.Gamma ((m : ℝ) + γ) := by
      rw [Nat.cast_succ, show (m : ℝ) + 1 + γ = ((m : ℝ) + γ) + 1 by ring,
        Real.Gamma_add_one (by positivity)]
    have hr : (Real.log α⁻¹) ^ (-((m + 1 : ℕ) : ℝ) - γ) =
        (Real.log α⁻¹) ^ (-(m : ℝ) - γ) * (Real.log α⁻¹)⁻¹ := by
      rw [Nat.cast_succ, show -((m + 1 : ℝ)) - γ = (-(m : ℝ) - γ) + (-1 : ℝ) by ring,
        Real.rpow_add hL, Real.rpow_neg_one]
    have hpol : realPolylog (-((m + 1 : ℕ) : ℝ) - γ + 2) α = realPolylog (-(m : ℝ) - γ + 1) α := by
      congr 1; push_cast; ring
    rw [hG, hr, hpol]; push_cast
    field_simp [(by positivity : (m : ℝ) + γ ≠ 0),
      (Real.Gamma_pos_of_pos (by positivity)).ne', (Real.rpow_pos_of_pos hL _).ne', hL.ne']
    ring
  have htot := (h1.sub (h2.const_mul c)).add (tendsto_mul_pow_div_Gamma_rpow hα0 hα1 hγ K₀ M)
  rw [zero_sub, add_zero, ← neg_mul] at htot
  exact htot.congr (fun n ↦ by ring)

private lemma hasSum_polylog_sub {α γ : ℝ} (hα : |α| < 1) (c : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦
        (k + 1 : ℝ) ^ n * ((k + 1 : ℝ) ^ (γ - 1) - c * (k + 1 : ℝ) ^ (γ - 2)) * α ^ (k + 1))
      (realPolylog (-(n : ℝ) - γ + 1) α - c * realPolylog (-(n : ℝ) - γ + 2) α) := by
  refine ((hasSum_realPolylog (-(n : ℝ) - γ + 1) hα).sub
    ((hasSum_realPolylog (-(n : ℝ) - γ + 2) hα).mul_left c)).congr_fun fun k ↦ ?_
  rw [show -(n : ℝ) - γ + 1 = -(n : ℝ) - (γ - 1) by ring,
    show -(n : ℝ) - γ + 2 = -(n : ℝ) - (γ - 2) by ring, polylog_term_eq, polylog_term_eq]
  ring

private lemma tsum_weighted_le_add_finite {α : ℝ} (hα0 : 0 < α) (K₀ : ℕ) {u v : ℕ → ℝ}
    (huv : ∀ k, K₀ ≤ k → u k ≤ v k) (n : ℕ)
    (hu : Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ n * u k * α ^ (k + 1))
    (hv : Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ n * v k * α ^ (k + 1)) :
    ∑' k : ℕ, (k + 1 : ℝ) ^ n * u k * α ^ (k + 1) ≤
      (∑' k : ℕ, (k + 1 : ℝ) ^ n * v k * α ^ (k + 1)) +
        (∑ k ∈ Finset.range K₀, |u k - v k| * α ^ (k + 1)) * (K₀ : ℝ) ^ n := by
  let E : ℕ → ℝ := fun k ↦ if k < K₀ then (k + 1 : ℝ) ^ n * |u k - v k| * α ^ (k + 1) else 0
  have hE : HasSum E (∑ k ∈ Finset.range K₀, (k + 1 : ℝ) ^ n * |u k - v k| * α ^ (k + 1)) := by
    have hsumE : (∑ k ∈ Finset.range K₀, E k) =
        ∑ k ∈ Finset.range K₀, (k + 1 : ℝ) ^ n * |u k - v k| * α ^ (k + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by simp [E, Finset.mem_range.mp hk]
    rw [← hsumE]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by simp [E, Finset.mem_range.not.mp hk]
  have hsum := hv.hasSum.add hE
  have htsum_le := hu.tsum_le_tsum (fun k ↦ ?_) hsum.summable
  · rw [hsum.tsum_eq] at htsum_le
    refine htsum_le.trans ?_
    gcongr; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkn : (k + 1 : ℝ) ^ n ≤ (K₀ : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Finset.mem_range.mp hk) n
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkn (abs_nonneg _))
      (pow_nonneg hα0.le _)).trans_eq (by ring)
  · by_cases hklt : k < K₀
    · simp only [E, hklt, ↓reduceIte]
      have hle : u k ≤ v k + |u k - v k| := by linarith [le_abs_self (u k - v k)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
        (pow_nonneg hα0.le _)).trans_eq (by ring)
    · simp only [E, hklt, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (huv k (not_lt.mp hklt)) (by positivity)) (pow_nonneg hα0.le _)

private lemma tCoeff_upperEst_factor_eq {α γ : ℝ} (hγ0 : 0 < γ) (n : ℕ) :
    (1 - α) ^ γ * ((ascPochhammer ℝ n).eval γ / γ ^ n) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ) =
      (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) *
        (Real.Gamma ((n : ℝ) + γ) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ)) := by
  rw [← ascPochhammer_mul_Gamma_eq (γ := γ) hγ0 n]
  field_simp [(Real.Gamma_pos_of_pos hγ0).ne', pow_ne_zero n hγ0.ne']

/-- Eventual strict upper bound of Remark 4.2 (`\eqref{tUpperEst}`) for `0 < α < 1` and
`0 < γ < 1`: for all sufficiently large `n`,
`|tCoeff α γ n| < (1 - α)^γ * ((γ)_n / γ^n) * (Real.log α⁻¹)^(-n - γ)`. -/
theorem eventually_abs_tCoeff_lt_upperEst {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop,
      |tCoeff α γ n| <
        (1 - α) ^ γ * ((ascPochhammer ℝ n).eval γ / γ ^ n) *
          (Real.log α⁻¹) ^ (-(n : ℝ) - γ) := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv₀ hα0 |>.mpr hα1)
  obtain ⟨K₀, hK₀⟩ := exists_Gamma_add_div_Gamma_succ_bounds hγ0 hγ1
  let c_hi : ℝ := γ * (1 - γ) / 4
  let u : ℕ → ℝ := fun k ↦ Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1)
  let v : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) ^ (γ - 1) - c_hi * (k + 1 : ℝ) ^ (γ - 2)
  let M_hi : ℝ := ∑ k ∈ Finset.range K₀, |u k - v k| * α ^ (k + 1)
  let D : ℕ → ℝ := fun n ↦ Real.Gamma ((n : ℝ) + γ) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ)
  have hlim := tendsto_add_sub_one_mul_polylog_sub_div hα0 hα1 hγ0 c_hi K₀ M_hi
  have hc_hi : 0 < c_hi := div_pos (mul_pos hγ0 (sub_pos.mpr hγ1)) (by norm_num)
  have hneg : -c_hi * Real.log α⁻¹ < 0 := by
    rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hc_hi hL)
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (Iio_mem_nhds hneg)] with n hn hlt
  have hpref : 0 < (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hα1) γ)
      (div_pos (inv_pos.mpr (pow_pos hγ0 n)) (Real.Gamma_pos_of_pos hγ0))
  have hD_pos : 0 < D n :=
    mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hL _)
  have hp := hasSum_polylog_sub (γ := γ) hαabs c_hi n
  have hS_le : ∑' k : ℕ, (k + 1 : ℝ) ^ n * u k * α ^ (k + 1) ≤
      realPolylog (-(n : ℝ) - γ + 1) α - c_hi * realPolylog (-(n : ℝ) - γ + 2) α +
        M_hi * (K₀ : ℝ) ^ n := by
    have hle := tsum_weighted_le_add_finite hα0 K₀ (fun k hk ↦ (hK₀ k hk).2) n
      (summable_gammaSuccRatio_series hα0 hα1 hγ0 hγ1 n) hp.summable
    rwa [hp.tsum_eq] at hle
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnγ : 0 < (n : ℝ) + γ - 1 := by linarith
  have hmul_lt : ((n : ℝ) + γ - 1) *
      ((∑' k : ℕ, (k + 1 : ℝ) ^ n * u k * α ^ (k + 1)) / D n - 1) < 0 :=
    lt_of_le_of_lt (by gcongr) hlt
  have hS_lt_D : ∑' k : ℕ, (k + 1 : ℝ) ^ n * u k * α ^ (k + 1) < D n :=
    (div_lt_one hD_pos).mp (sub_lt_zero.mp
      ((mul_neg_iff.mp hmul_lt).elim (fun h ↦ h.2) fun h ↦ absurd h.1 hnγ.not_gt))
  rw [abs_tCoeff_eq_tsum_succ hα0 hα1 hγ0 (by omega), tCoeff_upperEst_factor_eq hγ0 n]
  exact mul_lt_mul_of_pos_left hS_lt_D hpref

/-- Eventual strict lower bound of Remark 4.2 (`\eqref{tLowerEst}`) for `0 < α < 1` and
`0 < γ < 1`: for all sufficiently large `n`,
`(1 - α)^γ * ((γ)_n / γ^n) * (Real.log α⁻¹)^(-n - γ) * (1 - (1 - γ)/(n + γ - 1) * log α⁻¹) <
|tCoeff α γ n|`. -/
theorem eventually_lowerEst_lt_abs_tCoeff {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop,
      (1 - α) ^ γ * ((ascPochhammer ℝ n).eval γ / γ ^ n) *
          (Real.log α⁻¹) ^ (-(n : ℝ) - γ) *
          (1 - (1 - γ) / ((n : ℝ) + γ - 1) * Real.log α⁻¹) <
        |tCoeff α γ n| := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv₀ hα0 |>.mpr hα1)
  obtain ⟨K₀, hK₀⟩ := exists_Gamma_add_div_Gamma_succ_bounds hγ0 hγ1
  let c_lo : ℝ := 3 / 4 * (1 - γ)
  let v : ℕ → ℝ := fun k ↦ Real.Gamma ((k + 1 : ℝ) + γ) / Real.Gamma ((k + 1 : ℝ) + 1)
  let u : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) ^ (γ - 1) - c_lo * (k + 1 : ℝ) ^ (γ - 2)
  let M_lo : ℝ := ∑ k ∈ Finset.range K₀, |u k - v k| * α ^ (k + 1)
  let D : ℕ → ℝ := fun n ↦ Real.Gamma ((n : ℝ) + γ) * (Real.log α⁻¹) ^ (-(n : ℝ) - γ)
  have hlim := (tendsto_add_sub_one_mul_polylog_sub_div hα0 hα1 hγ0 c_lo K₀ (-M_lo)).add
    (tendsto_const_nhds (x := (1 - γ) * Real.log α⁻¹))
  have hpos : 0 < -c_lo * Real.log α⁻¹ + (1 - γ) * Real.log α⁻¹ := by
    have : 0 < (1 / 4 * (1 - γ)) * Real.log α⁻¹ := mul_pos (by linarith) hL
    dsimp [c_lo]; linarith
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (Ioi_mem_nhds hpos)] with n hn hgt
  have hpref : 0 < (1 - α) ^ γ * ((γ ^ n)⁻¹ / Real.Gamma γ) :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hα1) γ)
      (div_pos (inv_pos.mpr (pow_pos hγ0 n)) (Real.Gamma_pos_of_pos hγ0))
  have hD_pos : 0 < D n :=
    mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hL _)
  have hp := hasSum_polylog_sub (γ := γ) hαabs c_lo n
  have hS_ge : realPolylog (-(n : ℝ) - γ + 1) α - c_lo * realPolylog (-(n : ℝ) - γ + 2) α -
        M_lo * (K₀ : ℝ) ^ n ≤
      ∑' k : ℕ, (k + 1 : ℝ) ^ n * v k * α ^ (k + 1) := by
    have hle := tsum_weighted_le_add_finite hα0 K₀ (fun k hk ↦ (hK₀ k hk).1) n
      hp.summable (summable_gammaSuccRatio_series hα0 hα1 hγ0 hγ1 n)
    rw [hp.tsum_eq] at hle; exact sub_le_iff_le_add.mpr hle
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnγ : 0 < (n : ℝ) + γ - 1 := by linarith
  have hmul_pos : 0 < ((n : ℝ) + γ - 1) *
      ((∑' k : ℕ, (k + 1 : ℝ) ^ n * v k * α ^ (k + 1)) / D n -
        (1 - (1 - γ) / ((n : ℝ) + γ - 1) * Real.log α⁻¹)) := by
    rw [neg_mul, ← sub_eq_add_neg] at hgt
    refine (hgt.trans_le (add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (div_le_div_of_nonneg_right hS_ge hD_pos.le) 1) hnγ.le)
      le_rfl)).trans_eq ?_
    field_simp [hnγ.ne']; ring
  have hD_lt_S : D n * (1 - (1 - γ) / ((n : ℝ) + γ - 1) * Real.log α⁻¹) <
      ∑' k : ℕ, (k + 1 : ℝ) ^ n * v k * α ^ (k + 1) := by
    have hdiv : 1 - (1 - γ) / ((n : ℝ) + γ - 1) * Real.log α⁻¹ <
        (∑' k : ℕ, (k + 1 : ℝ) ^ n * v k * α ^ (k + 1)) / D n :=
      sub_pos.mp ((mul_pos_iff.mp hmul_pos).elim (fun h ↦ h.2) fun h ↦ absurd h.1 hnγ.not_gt)
    exact ((lt_div_iff₀ hD_pos).mp hdiv).trans_eq' (mul_comm _ _)
  rw [abs_tCoeff_eq_tsum_succ hα0 hα1 hγ0 (by omega), tCoeff_upperEst_factor_eq hγ0 n, mul_assoc]
  exact mul_lt_mul_of_pos_left hD_lt_S hpref

end Papers.arxiv_2306_10655
