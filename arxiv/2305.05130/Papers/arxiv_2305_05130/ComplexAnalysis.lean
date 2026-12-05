module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juhoon Chung, "Zero Distribution of
   Generated Taylor Polynomials", arXiv:2305.05130 (v1), https://arxiv.org/abs/2305.05130v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import TauCeti.RingTheory.PowerSeries.Radius

import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.RingTheory.PowerSeries.Geometric
import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

/-!
# Complex Analysis Prerequisites (Section 2 of `arXiv:2305.05130v1`)

This module formalizes Section 2 of Juhoon Chung's *Zero Distribution of Generated Taylor
Polynomials* (`arXiv:2305.05130v1`), establishing the complex-analytic tools used throughout the
paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `cauchy_hadamard_radius_dichotomy`, `radius_unique_of_dichotomy`: Cauchy–Hadamard formula,
  convergence vs. divergence dichotomy, and uniqueness of the radius (`\ref{t5.1}`).
* `analyticOnNhd_iff_differentiableOn`, `analyticOnNhd_iff_contDiffOn_one`: equivalence between
  analyticity and continuous complex differentiability on open sets.
* `taylor_expansion_on_ball`: Taylor series expansion and radius bound on an open disc
  (`\ref{t5.0}`).
* `generatedSeq`, `generatedSeq_def`, `IsGeneratedBy`, `isGeneratedBy_def`,
  `isGeneratedBy_generatedSeq`, `isGeneratedBy_iff_eq_generatedSeq`,
  `isGeneratedBy_of_forall_exists_hasSum`, `IsGeneratedBy.eq_generatedSeq`,
  `IsGeneratedBy.eq_of_isGeneratedBy`, `IsGeneratedBy.coeff_eq_div_factorial`,
  `IsGeneratedBy.hasSum_on_ball`, `IsGeneratedBy.tsum_eq_on_ball`:
  generated sequences of functions and uniqueness of generating coefficients.
* `powerSeries_add_and_cauchyProduct`: sum and Cauchy product of power series (`\ref{p5.0}`).
* `powerSeries_termwise_deriv_radius`, `powerSeries_descFactorial_radius`,
  `powerSeries_contDiffOn`, `powerSeries_iteratedDeriv`, `powerSeries_iteratedDeriv_hasSum`,
  `powerSeries_coeff_eq_iteratedDeriv`: termwise differentiation and smoothness (`\ref{p5.1}`).
* `analyticOnNhd_of_absConv_ball`: analyticity from absolute convergence on an open disc
  (`\ref{p5.2}`).
* `taylorPoly`, `taylorPoly_def`, `taylorPoly_eval`, `natDegree_taylorPoly_le`,
  `coeff_taylorPoly_zero`, `eval_reverse_of_ne_zero_eq`, `eval_reflect_of_ne_zero_eq`:
  Taylor polynomials and reciprocal/reflected polynomials.
* `tsum_rearrangement`, `isGeneratedBy_div_one_sub_reflect_taylorPoly`,
  `isGeneratedBy_div_one_sub_reverse_taylorPoly`: rearrangement (`\ref{t5.3}`) and the theorem that
  `f(t) / (1 - t * z)` generates the reciprocal Taylor polynomials of `f` centered at `0`.
* `rouche_disk_eq_zero_count`, `rouche_disk_exists_eq_zero_iff`, `rouche_piecewiseC1_cycle`,
  `rouche_example_one`, `rouche_example_two`: Rouché's theorem (`\ref{rouche}`) and examples.
* `t5_1_verbatim_counterexample`: counterexample to the unshifted disc `{z; |z| ≤ r}` in
  bullet 3 of `\ref{t5.1}`.

## Source correspondence

* `Dr.Tran.tex`, lines 588–943 (`arXiv:2305.05130v1`):
  `\ref{t5.1}` (`cauchy_hadamard_radius_dichotomy`, `radius_unique_of_dichotomy`,
  `t5_1_verbatim_counterexample`), Def. 2.3 (`analyticOnNhd_iff_differentiableOn`,
  `analyticOnNhd_iff_contDiffOn_one`), `\ref{t5.0}` (`taylor_expansion_on_ball`),
  generated sequences (`generatedSeq`, `IsGeneratedBy`), `\ref{p5.0}`
  (`powerSeries_add_and_cauchyProduct`), `\ref{p5.1}` (`powerSeries_termwise_deriv_radius`,
  `powerSeries_descFactorial_radius`, `powerSeries_contDiffOn`, `powerSeries_iteratedDeriv`,
  `powerSeries_iteratedDeriv_hasSum`, `powerSeries_coeff_eq_iteratedDeriv`), `\ref{p5.2}`
  (`analyticOnNhd_of_absConv_ball`), Taylor and reciprocal polynomials (`taylorPoly`,
  `eval_reverse_of_ne_zero_eq`, `eval_reflect_of_ne_zero_eq`), `\ref{t5.3}`
  (`tsum_rearrangement`), generating theorem (`isGeneratedBy_div_one_sub_reflect_taylorPoly`,
  `isGeneratedBy_div_one_sub_reverse_taylorPoly`), and `\ref{rouche}` + examples
  (`rouche_disk_eq_zero_count`, `rouche_disk_exists_eq_zero_iff`, `rouche_piecewiseC1_cycle`,
  `rouche_example_one`, `rouche_example_two`).

## Formalization Notes

* In `\ref{t5.1}` (lines 601 and 603 of `Dr.Tran.tex`, `arXiv:2305.05130v1`), bullet 3 writes
  `\{z; |z| \le r\}` instead of `\{z; |z - a| \le r\}` (and line 603 writes `"properties 1 and
  1"` instead of `"1 and 2"`). When `a_n = 1`, `c₀ = 2`, `R = 1`, and `r = 1 / 2`, the origin
  `0` lies in `{z | ‖z‖ ≤ 1 / 2}`, yet `‖0 - c₀‖ = 2 > 1` so the series fails to converge on
  `Metric.closedBall 0 (1 / 2)` (`t5_1_verbatim_counterexample`).
-/

public section

namespace Papers.arxiv_2305_05130

open Filter Finset
open scoped ENNReal NNReal Polynomial PowerSeries Topology

/-! ### 1. Radius of Convergence and Analytic Equivalence (`\ref{t5.1}`, `\ref{t5.0}`) -/

private lemma hasFPowerSeriesOnBall_ofScalars_shift (a : ℕ → ℂ) (c₀ : ℂ)
    (hR : 0 < (PowerSeries.mk a).radius) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, a n * (z - c₀) ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) c₀ (PowerSeries.mk a).radius := by
  have hrad : (FormalMultilinearSeries.ofScalars ℂ a).radius = (PowerSeries.mk a).radius := by
    simpa using (PowerSeries.radius_eq_radius_ofScalars ℂ (PowerSeries.mk a)).symm
  refine ⟨le_of_eq hrad.symm, hR, fun {y} hy ↦ ?_⟩
  rw [add_sub_cancel_left]
  have hy' : y ∈ Metric.eball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    rwa [hrad]
  have hsum := ((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
    (hrad ▸ hR)).hasSum hy'
  have hts : (∑' n : ℕ, a n * y ^ n) = (FormalMultilinearSeries.ofScalars ℂ a).sum y :=
    tsum_congr fun n ↦ by simp [smul_eq_mul, mul_comm]
  rw [hts]
  simpa [zero_add] using hsum

/-- **Theorem (`\ref{t5.1}`, Conway Prop. 1.3)**: Cauchy–Hadamard formula and convergence
dichotomy for a complex power series `∑ aₙ (z - c₀)ⁿ`. -/
theorem cauchy_hadamard_radius_dichotomy (a : ℕ → ℂ) (c₀ : ℂ) :
    let R := (PowerSeries.mk a).radius
    R⁻¹ = Filter.limsup (fun n ↦ (‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0∞)) Filter.atTop ∧
      (∀ z : ℂ, ‖z - c₀‖ₑ < R → Summable fun n ↦ ‖a n * (z - c₀) ^ n‖) ∧
      (∀ z : ℂ, R < ‖z - c₀‖ₑ →
        (¬ BddAbove (Set.range fun n ↦ ‖a n * (z - c₀) ^ n‖) ∧
          ¬ Summable fun n ↦ a n * (z - c₀) ^ n)) ∧
      (∀ r : ℝ≥0, 0 < r → (r : ℝ≥0∞) < R →
        TendstoUniformlyOn (fun N z ↦ ∑ n ∈ Finset.range N, a n * (z - c₀) ^ n)
          (fun z ↦ ∑' n, a n * (z - c₀) ^ n) Filter.atTop (Metric.closedBall c₀ r)) := by
  dsimp only
  set R := (PowerSeries.mk a).radius
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlim := (PowerSeries.mk a).radius_inv_eq_limsup
    have hfun : (fun n : ℕ ↦ ((‖(PowerSeries.mk a).coeff n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) =
        (fun n : ℕ ↦ (‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0∞)) := by
      ext n
      rw [PowerSeries.coeff_mk, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
    rwa [hfun] at hlim
  · intro z hz
    obtain ⟨s, hzs, hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hz
    have hrestr : (PowerSeries.mk a).IsRestricted (s : ℝ) :=
      PowerSeries.isRestricted_of_lt_radius (by simpa using hsR)
    have hz_lt : ‖z - c₀‖ < (s : ℝ) := by
      simpa [eNorm_eq_nnNorm, ← NNReal.coe_lt_coe] using hzs
    have hsum : Summable fun n : ℕ ↦ ‖a n‖ * ‖z - c₀‖ ^ n := by
      simpa [PowerSeries.coeff_mk] using hrestr.summable_norm_coeff_mul_pow (by simpa using hz_lt)
    exact hsum.congr fun n ↦ by rw [norm_mul, norm_pow]
  · intro z hz
    have hnbdd : ¬ BddAbove (Set.range fun n ↦ ‖a n * (z - c₀) ^ n‖) := by
      rintro ⟨C, hC⟩
      have hbound : ∀ n : ℕ, ‖(PowerSeries.mk a).coeff n‖ * (‖z - c₀‖₊ : ℝ) ^ n ≤ C := by
        intro n
        rw [PowerSeries.coeff_mk, coe_nnNorm, ← norm_pow, ← norm_mul]
        exact hC ⟨n, rfl⟩
      have hle : (‖z - c₀‖₊ : ℝ≥0∞) ≤ R := PowerSeries.le_radius_of_bound C hbound
      exact hz.not_ge (by simpa [eNorm_eq_nnNorm] using hle)
    refine ⟨hnbdd, fun hsum ↦ hnbdd ?_⟩
    exact (hsum.tendsto_atTop_zero.norm).bddAbove_range
  · intro r _ hrR
    obtain ⟨r', hrr', hr'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrR
    have hRpos : 0 < R := pos_of_gt hrR
    have hfps := hasFPowerSeriesOnBall_ofScalars_shift a c₀ hRpos
    have hu := hfps.tendstoUniformlyOn' hr'R
    have hsub : Metric.closedBall c₀ (r : ℝ) ⊆ Metric.ball c₀ (r' : ℝ) := by
      refine Metric.closedBall_subset_ball ?_
      exact_mod_cast (ENNReal.coe_lt_coe.mp hrr')
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu.mono hsub) ε hε] with N hN z hz
    convert hN z hz using 2
    simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]

/-- **Uniqueness of the radius of convergence (`\ref{t5.1}`)**: any extended nonnegative real `R'`
satisfying the interior absolute convergence and exterior divergence dichotomy equals
`(PowerSeries.mk a).radius`. -/
theorem radius_unique_of_dichotomy {a : ℕ → ℂ} {c₀ : ℂ} {R' : ℝ≥0∞}
    (h1 : ∀ z : ℂ, ‖z - c₀‖ₑ < R' → Summable fun n ↦ ‖a n * (z - c₀) ^ n‖)
    (h2 : ∀ z : ℂ, R' < ‖z - c₀‖ₑ → ¬ Summable fun n ↦ a n * (z - c₀) ^ n) :
    R' = (PowerSeries.mk a).radius := by
  have h := cauchy_hadamard_radius_dichotomy a c₀
  refine le_antisymm ?_ ?_
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨r, hRr, hrR'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hnorm : ‖(c₀ + (r : ℂ)) - c₀‖ₑ = (r : ℝ≥0∞) := by simp [eNorm_eq_nnNorm]
    have hsum : Summable fun n ↦ ‖a n * ((c₀ + (r : ℂ)) - c₀) ^ n‖ := h1 _ (hnorm ▸ hrR')
    exact (h.2.2.1 (c₀ + (r : ℂ)) (hnorm ▸ hRr)).2 hsum.of_norm
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨r, hR'r, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hnorm : ‖(c₀ + (r : ℂ)) - c₀‖ₑ = (r : ℝ≥0∞) := by simp [eNorm_eq_nnNorm]
    have hsum : Summable fun n ↦ ‖a n * ((c₀ + (r : ℂ)) - c₀) ^ n‖ := h.2.1 _ (hnorm ▸ hrR)
    exact h2 (c₀ + (r : ℂ)) (hnorm ▸ hR'r) hsum.of_norm

/-- Counterexample to bullet 3 of `\ref{t5.1}` (Dr.Tran.tex:601), which writes `{z; |z| ≤ r}`
instead of `{z; |z - a| ≤ r}`: for `a_n = 1` and `c₀ = 2`, the radius of convergence is `R = 1`
and `r = 1 / 2` satisfies `0 < r < R`, yet `0 ∈ Metric.closedBall 0 (1 / 2)` where `∑ (0 - 2)^n`
diverges with unbounded terms, so the partial sums cannot converge uniformly to any function on
`Metric.closedBall 0 (1 / 2)`. -/
theorem t5_1_verbatim_counterexample :
    let a : ℕ → ℂ := fun _ ↦ 1
    let c₀ : ℂ := 2
    let r : ℝ≥0 := 1 / 2
    (PowerSeries.mk a).radius = 1 ∧
      (0 : ℝ≥0) < r ∧ (r : ℝ≥0∞) < (PowerSeries.mk a).radius ∧
      (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (r : ℝ) ∧
      ¬ BddAbove (Set.range fun n : ℕ ↦ ‖a n * ((0 : ℂ) - c₀) ^ n‖) ∧
      ¬ Summable (fun n : ℕ ↦ a n * ((0 : ℂ) - c₀) ^ n) ∧
      ∀ g : ℂ → ℂ, ¬ TendstoUniformlyOn
        (fun N z ↦ ∑ n ∈ Finset.range N, a n * (z - c₀) ^ n)
        g Filter.atTop (Metric.closedBall (0 : ℂ) (r : ℝ)) := by
  intro a c₀ r
  have hrad : (PowerSeries.mk a).radius = 1 := by
    refine (radius_unique_of_dichotomy (a := a) (c₀ := 0) (R' := 1) ?_ ?_).symm
    · intro z hz
      have hzn : ‖z‖ < 1 := by
        simpa [sub_zero, eNorm_eq_nnNorm, ← NNReal.coe_lt_coe] using hz
      simpa [a, sub_zero] using summable_norm_iff.mpr (summable_geometric_of_norm_lt_one hzn)
    · intro z hz hsum
      have hzn : (1 : ℝ) < ‖z‖ := by
        simpa [sub_zero, eNorm_eq_nnNorm, ← NNReal.coe_lt_coe] using hz
      have htend := hsum.tendsto_atTop_zero.norm
      obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htend 1 zero_lt_one).exists
      have h1 : 1 ≤ ‖a N * (z - 0) ^ N‖ := by
        simpa [a, sub_zero, norm_pow] using one_le_pow₀ hzn.le (n := N)
      have h2 : ‖a N * (z - 0) ^ N‖ < 1 := by simpa [Real.dist_eq] using hN
      linarith
  have hr_pos : (0 : ℝ≥0) < r := by norm_num [r]
  have hr_lt : (r : ℝ≥0∞) < (PowerSeries.mk a).radius := by
    rw [hrad]
    exact_mod_cast (by norm_num [r] : (1 / 2 : ℝ≥0) < 1)
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (r : ℝ) :=
    Metric.mem_closedBall_self (NNReal.coe_nonneg r)
  have hterm : ∀ n : ℕ, ‖a n * ((0 : ℂ) - c₀) ^ n‖ = (2 : ℝ) ^ n := fun n ↦ by
    simp [a, c₀, norm_pow]
  have hnbdd : ¬ BddAbove (Set.range fun n : ℕ ↦ ‖a n * ((0 : ℂ) - c₀) ^ n‖) := by
    rintro ⟨C, hC⟩
    have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hpow (C + 1)).exists
    have hle : (2 : ℝ) ^ N ≤ C := hterm N ▸ hC ⟨N, rfl⟩
    linarith
  have hnsum : ¬ Summable (fun n : ℕ ↦ a n * ((0 : ℂ) - c₀) ^ n) := fun hsum ↦
    hnbdd (hsum.tendsto_atTop_zero.norm.bddAbove_range)
  refine ⟨hrad, hr_pos, hr_lt, h0_mem, hnbdd, hnsum, fun g hg ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hg 1 zero_lt_one)
  let N : ℕ := max N₀ 1
  have h1 : dist (g 0) (∑ n ∈ Finset.range N, a n * ((0 : ℂ) - c₀) ^ n) < 1 :=
    hN₀ N (le_max_left _ _) 0 h0_mem
  have h2 : dist (g 0) (∑ n ∈ Finset.range (N + 1), a n * ((0 : ℂ) - c₀) ^ n) < 1 :=
    hN₀ (N + 1) ((le_max_left N₀ 1).trans (Nat.le_succ N)) 0 h0_mem
  have hdist : dist (∑ n ∈ Finset.range (N + 1), a n * ((0 : ℂ) - c₀) ^ n)
      (∑ n ∈ Finset.range N, a n * ((0 : ℂ) - c₀) ^ n) < 2 := by
    calc dist (∑ n ∈ Finset.range (N + 1), a n * ((0 : ℂ) - c₀) ^ n)
          (∑ n ∈ Finset.range N, a n * ((0 : ℂ) - c₀) ^ n)
        ≤ dist (∑ n ∈ Finset.range (N + 1), a n * ((0 : ℂ) - c₀) ^ n) (g 0) +
            dist (g 0) (∑ n ∈ Finset.range N, a n * ((0 : ℂ) - c₀) ^ n) :=
          dist_triangle _ _ _
      _ < 1 + 1 := by rw [dist_comm _ (g 0)]; linarith
      _ = 2 := by norm_num
  have hstep : dist (∑ n ∈ Finset.range (N + 1), a n * ((0 : ℂ) - c₀) ^ n)
      (∑ n ∈ Finset.range N, a n * ((0 : ℂ) - c₀) ^ n) = (2 : ℝ) ^ N := by
    rw [dist_eq_norm, Finset.sum_range_succ, add_sub_cancel_left, hterm N]
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) (le_max_right N₀ 1)
  linarith

/-- **Analytic equivalence (Def. 2.3, Conway)**: on an open set `G ⊆ ℂ`, analyticity is equivalent
to complex differentiability. -/
theorem analyticOnNhd_iff_differentiableOn {f : ℂ → ℂ} {G : Set ℂ} (hG : IsOpen G) :
    AnalyticOnNhd ℂ f G ↔ DifferentiableOn ℂ f G :=
  Complex.analyticOnNhd_iff_differentiableOn hG

/-- **Analytic equivalence (Def. 2.3, Conway)**: on an open set `G ⊆ ℂ`, analyticity is equivalent
to continuous complex differentiability (`ContDiffOn ℂ 1 f G`). -/
theorem analyticOnNhd_iff_contDiffOn_one {f : ℂ → ℂ} {G : Set ℂ} (hG : IsOpen G) :
    AnalyticOnNhd ℂ f G ↔ ContDiffOn ℂ 1 f G := by
  rw [Complex.analyticOnNhd_iff_differentiableOn hG]
  exact ⟨fun hd ↦ hd.contDiffOn hG, fun hc ↦ hc.differentiableOn one_ne_zero⟩

/-- **Theorem (`\ref{t5.0}`, Taylor expansion on a ball)**: if `f` is analytic on `Metric.ball a R`
(`0 < R`), then the Taylor series centered at `a` has convergence radius at least `R` and sums to
`f z` on `Metric.ball a R`. -/
theorem taylor_expansion_on_ball {f : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball a R)) :
    ENNReal.ofReal R ≤ (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f a).radius ∧
      ∀ z ∈ Metric.ball a R,
        HasSum (fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f a * (z - a) ^ n) (f z) := by
  have hsum : ∀ z ∈ Metric.ball a R,
      HasSum (fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f a * (z - a) ^ n) (f z) := by
    intro z hz
    have h := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz
    refine h.congr_fun fun n ↦ ?_
    simp only [smul_eq_mul]
    ring
  refine ⟨?_, hsum⟩
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hrR : (r : ℝ) < R := by
    have : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal R := by simpa using hr
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mp this
  have hmem : a + (r : ℂ) ∈ Metric.ball a R := by
    simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real] using hrR
  have hsr := (hsum (a + (r : ℂ)) hmem).summable
  have hlim : Tendsto (fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n f a * (r : ℂ) ^ n‖)
      atTop (𝓝 0) := by
    simpa [add_sub_cancel_left] using hsr.tendsto_atTop_zero.norm
  have hrestr :
      (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f a).IsRestricted (r : ℝ) := by
    rw [PowerSeries.isRestricted_iff']
    refine hlim.congr fun n ↦ ?_
    rw [PowerSeries.coeff_mk, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (NNReal.coe_nonneg r)]
  simpa [eNorm_eq_nnNorm] using PowerSeries.le_radius_of_isRestricted hrestr

/-! ### 2. Generated Sequences of Functions (Section 2 Definition & API) -/

/-- The `m`-th function in the sequence generated by a bivariate function `f t z` at `t = 0`:
`PowerSeries.coeff m (TauCeti.taylorSeries (fun t ↦ f t z) 0)`. -/
@[expose] noncomputable def generatedSeq (f : ℂ → ℂ → ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  PowerSeries.coeff m (TauCeti.taylorSeries (fun t ↦ f t z) 0)

/-- Definitional unfolding of `generatedSeq`. -/
theorem generatedSeq_def (f : ℂ → ℂ → ℂ) (m : ℕ) (z : ℂ) :
    generatedSeq f m z = PowerSeries.coeff m (TauCeti.taylorSeries (fun t ↦ f t z) 0) :=
  rfl

/-- Predicate expressing that `{P m z}_{m ≥ 0}` is the sequence generated by `f(t, z)` around
`t = 0`. -/
@[expose] def IsGeneratedBy (P : ℕ → ℂ → ℂ) (f : ℂ → ℂ → ℂ) : Prop :=
  ∀ z : ℂ, AnalyticAt ℂ (fun t ↦ f t z) 0 ∧
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball (0 : ℂ) r, HasSum (fun m ↦ P m z * t ^ m) (f t z)

/-- Definitional unfolding of `IsGeneratedBy`. -/
theorem isGeneratedBy_def (P : ℕ → ℂ → ℂ) (f : ℂ → ℂ → ℂ) :
    IsGeneratedBy P f ↔ ∀ z : ℂ, AnalyticAt ℂ (fun t ↦ f t z) 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball (0 : ℂ) r, HasSum (fun m ↦ P m z * t ^ m) (f t z) :=
  Iff.rfl

/-- Any function `f(t, z)` analytic in `t` at `0` for all `z : ℂ` generates `generatedSeq f`. -/
theorem isGeneratedBy_generatedSeq {f : ℂ → ℂ → ℂ}
    (hf : ∀ z : ℂ, AnalyticAt ℂ (fun t ↦ f t z) 0) :
    IsGeneratedBy (generatedSeq f) f := by
  intro z
  refine ⟨hf z, ?_⟩
  obtain ⟨p, r, hp⟩ := hf z
  obtain ⟨r', hr'pos, hr'lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  refine ⟨r', NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr'pos), fun t ht ↦ ?_⟩
  have hte : t ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact lt_trans (by exact_mod_cast ht) hr'lt
  have hsum := hp.hasSum hte
  rw [zero_add] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [generatedSeq_def, hp.hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

/-- A local power series expansion `∑ P m z * t^m = f t z` on a positive disc around `0` for
every `z : ℂ` suffices for `IsGeneratedBy P f`. -/
theorem isGeneratedBy_of_forall_exists_hasSum {P : ℕ → ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (h : ∀ z : ℂ, ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r, HasSum (fun m ↦ P m z * t ^ m) (f t z)) :
    IsGeneratedBy P f := by
  intro z
  obtain ⟨r, hr, hsum⟩ := h z
  have hfps : HasFPowerSeriesAt (fun t ↦ f t z)
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ P m z)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, zero_add] using hsum t ht
  exact ⟨hfps.analyticAt, r, hr, hsum⟩

/-- Extracting the formal power series of `t ↦ f t z` at `0` from `IsGeneratedBy P f`. -/
private lemma IsGeneratedBy.hasFPowerSeriesAt {P : ℕ → ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (hP : IsGeneratedBy P f) (z : ℂ) :
    HasFPowerSeriesAt (fun t ↦ f t z)
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ P m z)) 0 := by
  obtain ⟨_, r, hr, hsum⟩ := (isGeneratedBy_def P f).mp hP z
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
  simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, zero_add] using hsum t ht

/-- If `IsGeneratedBy P f`, then `P m z = generatedSeq f m z` for all `m` and `z`. -/
theorem IsGeneratedBy.eq_generatedSeq {P : ℕ → ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (hP : IsGeneratedBy P f) (m : ℕ) (z : ℂ) :
    P m z = generatedSeq f m z := by
  rw [generatedSeq_def, (hP.hasFPowerSeriesAt z).coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars]

/-- Characterization of `IsGeneratedBy P f` via `generatedSeq f`. -/
theorem isGeneratedBy_iff_eq_generatedSeq {P : ℕ → ℂ → ℂ} {f : ℂ → ℂ → ℂ} :
    IsGeneratedBy P f ↔
      (∀ z : ℂ, AnalyticAt ℂ (fun t ↦ f t z) 0) ∧ ∀ m z, P m z = generatedSeq f m z := by
  refine ⟨fun hP ↦ ⟨fun z ↦ ((isGeneratedBy_def P f).mp hP z).1, hP.eq_generatedSeq⟩, ?_⟩
  rintro ⟨hf, hP⟩
  have heq : P = generatedSeq f := funext fun m ↦ funext fun z ↦ hP m z
  rw [heq]
  exact isGeneratedBy_generatedSeq hf

/-- Uniqueness of the sequence generated by `f`. -/
theorem IsGeneratedBy.eq_of_isGeneratedBy {P Q : ℕ → ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (hP : IsGeneratedBy P f) (hQ : IsGeneratedBy Q f) (m : ℕ) (z : ℂ) :
    P m z = Q m z :=
  (hP.eq_generatedSeq m z).trans (hQ.eq_generatedSeq m z).symm

/-- Derivative formula for generated coefficients: `P m z = (m !)⁻¹ * (∂^m / ∂t^m) f(0, z)`. -/
theorem IsGeneratedBy.coeff_eq_div_factorial {P : ℕ → ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (hP : IsGeneratedBy P f) (m : ℕ) (z : ℂ) :
    P m z = (m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun t ↦ f t z) 0 := by
  obtain ⟨r, hr⟩ := hP.hasFPowerSeriesAt z
  have hfac := hr.factorial_smul 1 m
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  rw [← hfac, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    one_mul]

/-- Global-on-disc expansion for generated sequences: whenever `t ↦ f t z` is analytic on
`Metric.ball 0 R` (`0 < R`), the series `∑ P m z * t^m` converges to `f t z` on all of
`Metric.ball 0 R`. -/
theorem IsGeneratedBy.hasSum_on_ball {P : ℕ → ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (hP : IsGeneratedBy P f) {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ (fun t ↦ f t z) (Metric.ball 0 R)) :
    ∀ t ∈ Metric.ball (0 : ℂ) R, HasSum (fun m ↦ P m z * t ^ m) (f t z) := by
  intro t ht
  have h := (taylor_expansion_on_ball hR hf).2 t ht
  refine h.congr_fun fun m ↦ ?_
  rw [sub_zero, hP.coeff_eq_div_factorial m z]

/-- `tsum` form of `IsGeneratedBy.hasSum_on_ball`. -/
theorem IsGeneratedBy.tsum_eq_on_ball {P : ℕ → ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (hP : IsGeneratedBy P f) {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ (fun t ↦ f t z) (Metric.ball 0 R))
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) R) :
    ∑' m : ℕ, P m z * t ^ m = f t z :=
  (hP.hasSum_on_ball hR hf t ht).tsum_eq

/-! ### 3. Power Series Operations & Termwise Differentiation (`\ref{p5.0}`–`\ref{p5.2}`) -/

/-- **Proposition (`\ref{p5.0}`, Conway Prop. 1.6)**: sum and Cauchy product of power series with
convergence radius at least `r > 0`. -/
theorem powerSeries_add_and_cauchyProduct {a b : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ENNReal.ofReal r ≤ (PowerSeries.mk a).radius)
    (hb : ENNReal.ofReal r ≤ (PowerSeries.mk b).radius) (c₀ : ℂ) :
    let c : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)
    ENNReal.ofReal r ≤ (PowerSeries.mk (a + b)).radius ∧
      ENNReal.ofReal r ≤ (PowerSeries.mk c).radius ∧
      ∀ z : ℂ, ‖z - c₀‖ < r →
        HasSum (fun n ↦ (a n + b n) * (z - c₀) ^ n)
          ((∑' n, a n * (z - c₀) ^ n) + ∑' n, b n * (z - c₀) ^ n) ∧
        HasSum (fun n ↦ c n * (z - c₀) ^ n)
          ((∑' n, a n * (z - c₀) ^ n) * ∑' n, b n * (z - c₀) ^ n) := by
  dsimp only
  set c : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)
  have hadd_eq : PowerSeries.mk (a + b) = PowerSeries.mk a + PowerSeries.mk b := by
    ext n; simp
  have hmul_eq : PowerSeries.mk c = PowerSeries.mk a * PowerSeries.mk b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [c]
  refine ⟨?_, ?_, ?_⟩
  · rw [hadd_eq]
    exact (le_min ha hb).trans (PowerSeries.min_radius_le_radius_add _ _)
  · rw [hmul_eq]
    exact (le_min ha hb).trans (PowerSeries.min_radius_le_radius_mul _ _)
  · intro z hz
    have hzen : ‖z - c₀‖ₑ < ENNReal.ofReal r := by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz
    have ha_abs := (cauchy_hadamard_radius_dichotomy a c₀).2.1 z (lt_of_lt_of_le hzen ha)
    have hb_abs := (cauchy_hadamard_radius_dichotomy b c₀).2.1 z (lt_of_lt_of_le hzen hb)
    refine ⟨?_, ?_⟩
    · refine (ha_abs.of_norm.hasSum.add hb_abs.of_norm.hasSum).congr_fun fun n ↦ ?_
      ring
    · have hcp := hasSum_sum_range_mul_of_summable_norm ha_abs hb_abs
      refine hcp.congr_fun fun n ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc a k * b (n - k) * (z - c₀) ^ n
          = a k * b (n - k) * (z - c₀) ^ (k + (n - k)) := by rw [Nat.add_sub_of_le hk_le]
        _ = (a k * (z - c₀) ^ k) * (b (n - k) * (z - c₀) ^ (n - k)) := by rw [pow_add]; ring

private lemma radius_derivative_eq (g : ℂ⟦X⟧) :
    (PowerSeries.derivative g).radius = g.radius := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hrestr : (PowerSeries.derivative g).IsRestricted (r : ℝ) :=
      PowerSeries.isRestricted_of_lt_radius (by simpa using hr)
    obtain ⟨A, hA0, hA⟩ := hrestr.exists_nonneg_norm_coeff_mul_pow_le
    refine PowerSeries.le_radius_of_bound (max ‖g.coeff 0‖ (A * (r : ℝ))) fun m ↦ ?_
    rcases m with _ | n
    · simp
    · have hn : ‖g.coeff (n + 1)‖ ≤ ‖(PowerSeries.derivative g).coeff n‖ := by
        rw [PowerSeries.coeff_derivative, norm_mul,
          show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        exact le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)
      calc ‖g.coeff (n + 1)‖ * (r : ℝ) ^ (n + 1)
          = ‖g.coeff (n + 1)‖ * (r : ℝ) ^ n * (r : ℝ) := by rw [pow_succ]; ring
        _ ≤ ‖(PowerSeries.derivative g).coeff n‖ * (r : ℝ) ^ n * (r : ℝ) := by gcongr
        _ ≤ A * (r : ℝ) := by gcongr; simpa [abs_of_nonneg r.2] using hA n
        _ ≤ max ‖g.coeff 0‖ (A * (r : ℝ)) := le_max_right _ _
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hrpos : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
    obtain ⟨s, hrs, hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    have hs_real : (r : ℝ) < s := ENNReal.coe_lt_coe.mp hrs
    have hg_disc : g.OnOpenDisc (s : ℝ) := by
      rw [PowerSeries.onOpenDisc_iff]
      intro u hu hus
      have huR : ‖u‖ₑ < g.radius := by
        have h1 : (ENNReal.ofReal u : ℝ≥0∞) < (s : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (hrpos.trans hs_real)).mpr hus
        rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hu.le]
        exact h1.trans hsR
      exact PowerSeries.isRestricted_of_lt_radius huR
    have hder_restr := PowerSeries.onOpenDisc_iff.mp
      (PowerSeries.OnOpenDisc.derivative hg_disc) (r : ℝ) hrpos hs_real
    simpa [eNorm_eq_nnNorm] using PowerSeries.le_radius_of_isRestricted hder_restr

private lemma ascFactorial_succ_eq_descFactorial (m k : ℕ) :
    (m + 1).ascFactorial k = (m + k).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, ih, show m + (k + 1) = (m + k) + 1 by omega,
      Nat.succ_descFactorial_succ]
    ring

/-- **Proposition (`\ref{p5.1}` (1))**: termwise differentiation preserves the radius of
convergence. -/
theorem powerSeries_termwise_deriv_radius (a : ℕ → ℂ) (k : ℕ) :
    ((PowerSeries.derivative)^[k] (PowerSeries.mk a)).radius = (PowerSeries.mk a).radius := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', radius_derivative_eq, ih]

/-- **Proposition (`\ref{p5.1}` (1), explicit coefficient form)**: the shifted `k`-th formal
derivative series `∑ (n+k)⋯(n+1) a_{n+k} X^n` has the same radius of convergence as `∑ aₙ X^n`. -/
theorem powerSeries_descFactorial_radius (a : ℕ → ℂ) (k : ℕ) :
    (PowerSeries.mk fun n ↦ ((n + k).descFactorial k : ℂ) * a (n + k)).radius =
      (PowerSeries.mk a).radius := by
  have heq : PowerSeries.mk (fun n ↦ ((n + k).descFactorial k : ℂ) * a (n + k)) =
      (PowerSeries.derivative)^[k] (PowerSeries.mk a) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mk,
      ascFactorial_succ_eq_descFactorial]
  rw [heq, powerSeries_termwise_deriv_radius]

/-- **Proposition (`\ref{p5.1}` (2), smoothness)**: a power series with positive radius `R` is
`ContDiffOn ℂ ⊤` on its open disc of convergence `Metric.eball c₀ R`. -/
theorem powerSeries_contDiffOn {a : ℕ → ℂ} {c₀ : ℂ} (hR : 0 < (PowerSeries.mk a).radius) :
    ContDiffOn ℂ ⊤ (fun z ↦ ∑' n : ℕ, a n * (z - c₀) ^ n)
      (Metric.eball c₀ (PowerSeries.mk a).radius) :=
  (hasFPowerSeriesOnBall_ofScalars_shift a c₀ hR).analyticOnNhd.differentiableOn.contDiffOn
    Metric.isOpen_eball

private lemma iteratedDeriv_comp_sub_const (g : ℂ → ℂ) (c₀ : ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w ↦ g (w - c₀)) z = iteratedDeriv k g (z - c₀) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun w ↦ g (w - c₀)) = fun w ↦ iteratedDeriv k g (w - c₀) :=
      funext ih
    rw [hfun]
    simpa using deriv_comp_sub_const (iteratedDeriv k g) c₀ z

/-- **Proposition (`\ref{p5.1}` (2), termwise derivative series)**: for
`z ∈ Metric.eball c₀ R`, `iteratedDeriv k (fun w ↦ ∑' n, a n * (w - c₀)^n) z` equals the
`k`-th termwise derivative series. -/
theorem powerSeries_iteratedDeriv {a : ℕ → ℂ} {c₀ : ℂ} (hR : 0 < (PowerSeries.mk a).radius)
    {z : ℂ} (hz : z ∈ Metric.eball c₀ (PowerSeries.mk a).radius) (k : ℕ) :
    iteratedDeriv k (fun w ↦ ∑' n : ℕ, a n * (w - c₀) ^ n) z =
      ∑' n : ℕ, (n.descFactorial k : ℂ) * a n * (z - c₀) ^ (n - k) := by
  have hfps0 := hasFPowerSeriesOnBall_ofScalars_shift a 0 hR
  have hsub : (fun w ↦ ∑' n : ℕ, a n * (w - c₀) ^ n) =
      fun w ↦ (fun y ↦ ∑' n : ℕ, a n * (y - 0) ^ n) (w - c₀) := by
    ext w; simp
  have hzy : ‖z - c₀‖ₑ < (PowerSeries.mk a).radius := by
    simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hz
  rw [hsub, iteratedDeriv_comp_sub_const (fun y ↦ ∑' n : ℕ, a n * (y - 0) ^ n) c₀ k z]
  exact hfps0.iteratedDeriv_eq_tsum_descFactorial_mul_pow hzy k

/-- **Proposition (`\ref{p5.1}` (2), shifted `HasSum` form)**: `HasSum` representation of the
`k`-th derivative on `Metric.eball c₀ R`. -/
theorem powerSeries_iteratedDeriv_hasSum {a : ℕ → ℂ} {c₀ : ℂ} (hR : 0 < (PowerSeries.mk a).radius)
    {z : ℂ} (hz : z ∈ Metric.eball c₀ (PowerSeries.mk a).radius) (k : ℕ) :
    HasSum (fun m : ℕ ↦ ((m + k).descFactorial k : ℂ) * a (m + k) * (z - c₀) ^ m)
      (iteratedDeriv k (fun w ↦ ∑' n : ℕ, a n * (w - c₀) ^ n) z) := by
  have hrad : (PowerSeries.mk fun m ↦ ((m + k).descFactorial k : ℂ) * a (m + k)).radius =
      (PowerSeries.mk a).radius := powerSeries_descFactorial_radius a k
  have hzen : ‖z - c₀‖ₑ < (PowerSeries.mk fun m ↦
      ((m + k).descFactorial k : ℂ) * a (m + k)).radius := by
    rw [hrad]
    simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hz
  have hs := ((cauchy_hadamard_radius_dichotomy
    (fun m ↦ ((m + k).descFactorial k : ℂ) * a (m + k)) c₀).2.1 z hzen).of_norm.hasSum
  have hinj : Function.Injective (· + k) := fun _ _ h ↦ Nat.add_right_cancel h
  have hs_n : HasSum (fun n : ℕ ↦ (n.descFactorial k : ℂ) * a n * (z - c₀) ^ (n - k))
      (∑' m : ℕ, ((m + k).descFactorial k : ℂ) * a (m + k) * (z - c₀) ^ m) := by
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mp
      (by simpa [Function.comp_def] using hs.summable.hasSum)
    have hnlt : n < k := by
      by_contra hge
      exact hn ⟨n - k, Nat.sub_add_cancel (not_lt.mp hge)⟩
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hnlt]
  rw [powerSeries_iteratedDeriv hR hz k, hs_n.tsum_eq]
  exact hs

/-- **Proposition (`\ref{p5.1}` (3))**: coefficients of a convergent power series satisfy
`a n = (n !)⁻¹ * f^(n)(c₀)`. -/
theorem powerSeries_coeff_eq_iteratedDeriv {a : ℕ → ℂ} {c₀ : ℂ}
    (hR : 0 < (PowerSeries.mk a).radius) (n : ℕ) :
    a n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z ↦ ∑' k : ℕ, a k * (z - c₀) ^ k) c₀ := by
  have hmem : c₀ ∈ Metric.eball c₀ (PowerSeries.mk a).radius := by simpa using hR
  have h := powerSeries_iteratedDeriv hR hmem n
  have htsum : (∑' k : ℕ, (k.descFactorial n : ℂ) * a k * (c₀ - c₀) ^ (k - n)) =
      (n.factorial : ℂ) * a n := by
    rw [tsum_eq_single n]
    · simp [Nat.descFactorial_self]
    · intro k hk
      rcases hk.lt_or_gt with hklt | hkgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hklt]
      · simp [sub_self, zero_pow (Nat.sub_ne_zero_of_lt hkgt)]
  rw [h, htsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    one_mul]

/-- **Proposition (`\ref{p5.2}`, Conway Cor. 2.9)**: if `∑ aₙ zⁿ` converges absolutely on
`Metric.ball 0 R` (`0 < R`), then its sum is analytic on `Metric.ball 0 R`. -/
theorem analyticOnNhd_of_absConv_ball {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hconv : ∀ z ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖a n * z ^ n‖) :
    AnalyticOnNhd ℂ (fun z ↦ ∑' n : ℕ, a n * z ^ n) (Metric.ball (0 : ℂ) R) := by
  have hle : ENNReal.ofReal R ≤ (PowerSeries.mk a).radius := by
    by_contra! hlt
    obtain ⟨s, hsr, hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hs_real : (s : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal] at hsR
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hsR
    have hmem : (s : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hs_real
    have hnorm_gt : (PowerSeries.mk a).radius < ‖(s : ℂ) - 0‖ₑ := by
      simpa [eNorm_eq_nnNorm] using hsr
    have hdiv := ((cauchy_hadamard_radius_dichotomy a 0).2.2.1 (s : ℂ) hnorm_gt).2
    exact hdiv (by simpa using (hconv (s : ℂ) hmem).of_norm)
  have hRpos : 0 < (PowerSeries.mk a).radius := (ENNReal.ofReal_pos.mpr hR).trans_le hle
  have hsub : Metric.ball (0 : ℂ) R ⊆ Metric.eball (0 : ℂ) (PowerSeries.mk a).radius := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hz).trans_le hle
  have han := (hasFPowerSeriesOnBall_ofScalars_shift a 0 hRpos).analyticOnNhd.mono hsub
  simpa only [sub_zero] using han

/-! ### 4. Taylor Polynomials, Reciprocal Polynomials, and Rearrangement (`\ref{t5.3}`) -/

/-- The Taylor polynomial of order `n` of `f : ℂ → ℂ` centered at `a : ℂ`. -/
@[expose] noncomputable def taylorPoly (f : ℂ → ℂ) (a : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f a) * (Polynomial.X - Polynomial.C a) ^ k

/-- Definitional unfolding of `taylorPoly`. -/
theorem taylorPoly_def (f : ℂ → ℂ) (a : ℂ) (n : ℕ) :
    taylorPoly f a n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f a) *
        (Polynomial.X - Polynomial.C a) ^ k :=
  rfl

/-- Evaluation of the Taylor polynomial `taylorPoly f a n` at `z`. -/
theorem taylorPoly_eval (f : ℂ → ℂ) (a : ℂ) (n : ℕ) (z : ℂ) :
    (taylorPoly f a n).eval z =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℂ)⁻¹ * iteratedDeriv k f a * (z - a) ^ k := by
  rw [taylorPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- The degree of `taylorPoly f a n` is at most `n`. -/
theorem natDegree_taylorPoly_le (f : ℂ → ℂ) (a : ℂ) (n : ℕ) :
    (taylorPoly f a n).natDegree ≤ n := by
  rw [taylorPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact ((Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_pow_le.trans (by simp))).trans hk_le

/-- Coefficients of `taylorPoly f 0 n` in degrees `k ≤ n`. -/
theorem coeff_taylorPoly_zero (f : ℂ → ℂ) (n k : ℕ) (hk : k ≤ n) :
    (taylorPoly f 0 n).coeff k = (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 := by
  rw [taylorPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, map_zero, sub_zero, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- Reciprocal polynomial evaluation identity (`Polynomial.reverse`) for `t ≠ 0`. -/
theorem eval_reverse_of_ne_zero_eq (p : ℂ[X]) {t : ℂ} (ht : t ≠ 0) :
    p.reverse.eval t = t ^ p.natDegree * p.eval t⁻¹ :=
  Polynomial.eval_reverse_of_ne_zero p ht

/-- Reflected polynomial evaluation identity (`Polynomial.reflect n`) for `t ≠ 0` when
`p.natDegree ≤ n`. -/
theorem eval_reflect_of_ne_zero_eq (p : ℂ[X]) {n : ℕ} (hn : p.natDegree ≤ n) {t : ℂ} (ht : t ≠ 0) :
    (p.reflect n).eval t = t ^ n * p.eval t⁻¹ := by
  have h := p.eval₂_inv_reflect_mul_pow (RingHom.id ℂ) (inv_ne_zero ht) hn
  rw [inv_inv, Polynomial.eval₂_id, Polynomial.eval₂_id] at h
  calc (p.reflect n).eval t
      = (p.reflect n).eval t * (t⁻¹ * t) ^ n := by rw [inv_mul_cancel₀ ht, one_pow, mul_one]
    _ = ((p.reflect n).eval t * (t⁻¹) ^ n) * t ^ n := by rw [mul_pow, mul_assoc]
    _ = t ^ n * p.eval t⁻¹ := by rw [h, mul_comm]

/-- **Theorem (`\ref{t5.3}`, Rudin Thm. 6.27)**: unconditional rearrangement of an absolutely
convergent series. -/
theorem tsum_rearrangement {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖) (σ : ℕ ≃ ℕ) :
    Summable (a ∘ σ) ∧ ∑' k, a (σ k) = ∑' k, a k :=
  ⟨(σ.summable_iff).mpr ha.of_norm, σ.tsum_eq a⟩

/-- **Theorem (Section 2)**: for `f` analytic at `0`, the generating function
`f(t) / (1 - t * z)` generates the `m`-th reflected Taylor polynomial
`((taylorPoly f 0 m).reflect m).eval z`. -/
theorem isGeneratedBy_div_one_sub_reflect_taylorPoly {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    IsGeneratedBy (fun m z ↦ ((taylorPoly f 0 m).reflect m).eval z)
      (fun t z ↦ f t / (1 - t * z)) := by
  have hinv_an (z : ℂ) : AnalyticAt ℂ (fun t ↦ (1 - t * z)⁻¹) 0 :=
    (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).inv (by simp)
  have hinv_ts (z : ℂ) : TauCeti.taylorSeries (fun t ↦ (1 - t * z)⁻¹) 0 =
      PowerSeries.mk fun k ↦ z ^ k := by
    have hmul : (fun t ↦ (1 - t * z)⁻¹) * (fun t ↦ 1 - t * z) =ᶠ[𝓝 0] (fun _ ↦ (1 : ℂ)) := by
      have hne : ∀ᶠ t : ℂ in 𝓝 0, 1 - t * z ≠ 0 :=
        ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt).eventually_ne
          (by simp)
      filter_upwards [hne] with t ht
      exact inv_mul_cancel₀ ht
    have hlin_at : AnalyticAt ℂ (fun t : ℂ ↦ 1 - t * z) 0 :=
      analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
    have hts := TauCeti.taylorSeries_mul (hinv_an z) hlin_at
    rw [TauCeti.taylorSeries_congr hmul, TauCeti.taylorSeries_const] at hts
    have hlin : TauCeti.taylorSeries (fun t ↦ 1 - t * z) 0 =
        1 - PowerSeries.C z * PowerSeries.X := by
      have hlin_fun : (fun t : ℂ ↦ 1 - t * z) =
          (fun _ ↦ (1 : ℂ)) + (fun _ ↦ -z) * (fun t ↦ t - 0) := by
        ext t; simp; ring
      rw [hlin_fun, TauCeti.taylorSeries_add analyticAt_const
        (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)), TauCeti.taylorSeries_const,
        TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.sub analyticAt_const),
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const]
      simp [sub_eq_add_neg]
    calc TauCeti.taylorSeries (fun t ↦ (1 - t * z)⁻¹) 0
        = TauCeti.taylorSeries (fun t ↦ (1 - t * z)⁻¹) 0 *
            ((1 - PowerSeries.C z * PowerSeries.X) * PowerSeries.mk fun k ↦ z ^ k) := by
          rw [mul_comm (1 - PowerSeries.C z * PowerSeries.X),
            TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one, mul_one]
      _ = PowerSeries.mk fun k ↦ z ^ k := by
          rw [← mul_assoc, ← hlin, ← hts, map_one, one_mul]
  refine isGeneratedBy_iff_eq_generatedSeq.mpr ⟨fun z ↦ hf.div (by fun_prop) (by simp), ?_⟩
  intro m z
  have hdiv : (fun t ↦ f t / (1 - t * z)) = f * fun t ↦ (1 - t * z)⁻¹ := by
    ext t; exact div_eq_mul_inv _ _
  have hmul : TauCeti.taylorSeries (fun t ↦ f t / (1 - t * z)) 0 =
      TauCeti.taylorSeries f 0 * PowerSeries.mk (fun k ↦ z ^ k) := by
    rw [hdiv, TauCeti.taylorSeries_mul hf (hinv_an z), hinv_ts z]
  have hf_coeff (k : ℕ) :
      PowerSeries.coeff k (TauCeti.taylorSeries f 0) =
        (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 := by
    obtain ⟨r, hr, hball⟩ := hf.exists_ball_analyticOnNhd
    have hfps : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
        fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) 0 := by
      rw [hasFPowerSeriesAt_iff]
      filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
      simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, zero_add] using
        (taylor_expansion_on_ball hr hball).2 t ht
    rw [hfps.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  rw [generatedSeq_def, hmul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrefl : ((taylorPoly f 0 m).reflect m).eval z =
      ∑ k ∈ Finset.range (m + 1), (taylorPoly f 0 m).coeff (m - k) * z ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_reflect_le.trans
      (max_le le_rfl (natDegree_taylorPoly_le f 0 m))))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [hrefl, ← Finset.sum_range_reflect (fun k ↦ (taylorPoly f 0 m).coeff (m - k) * z ^ k) (m + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show m + 1 - 1 - k = m - k by omega, show m - (m - k) = k by omega,
    coeff_taylorPoly_zero f m k hk_le, PowerSeries.coeff_mk, hf_coeff k]

/-- When `iteratedDeriv m f 0 ≠ 0`, the reflected Taylor polynomial `(taylorPoly f 0 m).reflect m`
coincides with the reciprocal polynomial `(taylorPoly f 0 m).reverse`. -/
theorem isGeneratedBy_div_one_sub_reverse_taylorPoly {f : ℂ → ℂ} {m : ℕ}
    (hm : iteratedDeriv m f 0 ≠ 0) (z : ℂ) :
    ((taylorPoly f 0 m).reflect m).eval z = (taylorPoly f 0 m).reverse.eval z := by
  have hdeg : (taylorPoly f 0 m).natDegree = m := by
    refine le_antisymm (natDegree_taylorPoly_le f 0 m) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_taylorPoly_zero f m m le_rfl]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) hm
  rw [Polynomial.reverse, hdeg]

/-! ### 5. Rouché's Theorem (`\ref{rouche}`) and Worked Examples -/

/-- **Rouché's theorem (`\ref{rouche}`) on a closed disc**: if `f` and `g` are analytic on
`Metric.closedBall c R` and `‖f z + g z‖ < ‖f z‖` on `Metric.sphere c R`, then `f` and `g` have the
same number of zeros in `Metric.ball c R` counted with multiplicity. -/
theorem rouche_disk_eq_zero_count {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c R))
    (hs : ∀ z ∈ Metric.sphere c R, ‖f z + g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ Metric.ball c R, analyticOrderNatAt f z) =
      ∑ᶠ z ∈ Metric.ball c R, analyticOrderNatAt g z := by
  have h := TauCeti.rouche hf hg.neg fun z hz ↦ by simpa [sub_neg_eq_add] using hs z hz
  refine h.trans (finsum_mem_congr rfl fun z _ ↦ ?_)
  simp [analyticOrderNatAt, analyticOrderAt_neg]

/-- Zero-detection form of `rouche_disk_eq_zero_count`. -/
theorem rouche_disk_exists_eq_zero_iff {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c R))
    (hs : ∀ z ∈ Metric.sphere c R, ‖f z + g z‖ < ‖f z‖) :
    (∃ z ∈ Metric.ball c R, f z = 0) ↔ ∃ z ∈ Metric.ball c R, g z = 0 := by
  have h := TauCeti.rouche_exists_eq_zero_iff hf hg.neg fun z hz ↦ by
    simpa [sub_neg_eq_add] using hs z hz
  simpa using h

/-- **Rouché's theorem (`\ref{rouche}`) for a null-homologous piecewise-`C¹` cycle**. -/
theorem rouche_piecewiseC1_cycle {f g : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    {γ : ℝ → ℂ} {a b : ℝ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hfS : ∀ z ∈ U, f z = 0 → z ∈ S) (hgS : ∀ z ∈ U, g z = 0 → z ∈ S)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    (hs : ∀ t ∈ Set.uIcc a b, ‖f (γ t) + g (γ t)‖ < ‖f (γ t)‖) :
    (∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt f z : ℂ)) =
      ∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt g z : ℂ) := by
  have h := TauCeti.rouche_nullHomologous hU hf hg.neg hfS
    (fun z hz hgz ↦ hgS z hz (by simpa using hgz))
    hγ hγU hclosed hnull fun t ht ↦ by simpa [sub_neg_eq_add] using hs t ht
  refine h.trans (Finset.sum_congr rfl fun z _ ↦ ?_)
  simp [analyticOrderNatAt, analyticOrderAt_neg]

/-- **Section 2, Example 1**: all roots of `3z³ - 2z² + 2iz - 8 = 0` lie in the annulus
`1 < ‖z‖ < 2`. -/
theorem rouche_example_one :
    let p : ℂ[X] := 3 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 +
      Polynomial.C (2 * Complex.I) * Polynomial.X - 8
    ∀ z : ℂ, p.eval z = 0 → 1 < ‖z‖ ∧ ‖z‖ < 2 := by
  intro p z hz
  let fp : ℂ[X] := -3 * Polynomial.X ^ 3 + 8
  let f : ℂ → ℂ := fun w ↦ fp.eval w
  let g : ℂ → ℂ := fun w ↦ p.eval w
  have hpan (q : ℂ[X]) (S : Set ℂ) : AnalyticOnNhd ℂ (fun w ↦ q.eval w) S :=
    fun w _ ↦ (Polynomial.differentiable q).analyticAt w
  have hsum_bound (w : ℂ) : ‖f w + g w‖ ≤ 2 * ‖w‖ ^ 2 + 2 * ‖w‖ := by
    have heq : f w + g w = -2 * w ^ 2 + 2 * Complex.I * w := by
      simp only [f, g, fp, p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat]; ring
    rw [heq]
    calc ‖-2 * w ^ 2 + 2 * Complex.I * w‖
        ≤ ‖-2 * w ^ 2‖ + ‖2 * Complex.I * w‖ := norm_add_le _ _
      _ = 2 * ‖w‖ ^ 2 + 2 * ‖w‖ := by simp [norm_pow, Complex.norm_I]
  have hf_eq (w : ℂ) : f w = 8 - 3 * w ^ 3 := by
    simp only [f, fp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; ring
  have hf_norms (w : ℂ) : ‖(8 : ℂ)‖ = 8 ∧ ‖3 * w ^ 3‖ = 3 * ‖w‖ ^ 3 :=
    ⟨by norm_num, by rw [norm_mul, norm_pow]; norm_num⟩
  have hf_low1 (w : ℂ) : 8 - 3 * ‖w‖ ^ 3 ≤ ‖f w‖ := by
    rw [hf_eq w]
    linarith [norm_sub_norm_le (8 : ℂ) (3 * w ^ 3), (hf_norms w).1, (hf_norms w).2]
  have hf_low2 (w : ℂ) : 3 * ‖w‖ ^ 3 - 8 ≤ ‖f w‖ := by
    rw [hf_eq w]
    conv_rhs => rw [← norm_neg, neg_sub]
    linarith [norm_sub_norm_le (3 * w ^ 3) (8 : ℂ), (hf_norms w).1, (hf_norms w).2]
  have hg_no_ball1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0 := by
    have hiff := rouche_disk_exists_eq_zero_iff (c := 0) (R := 1) (hpan fp _) (hpan p _)
      fun w hw ↦ by
        have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        calc ‖f w + g w‖ ≤ 2 * ‖w‖ ^ 2 + 2 * ‖w‖ := hsum_bound w
          _ < 8 - 3 * ‖w‖ ^ 3 := by rw [hw1]; norm_num
          _ ≤ ‖f w‖ := hf_low1 w
    intro w hw hgw
    rcases hiff.mpr ⟨w, hw, hgw⟩ with ⟨u, hu, hfu⟩
    have hu_lt : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hlow := hf_low1 u
    change 8 - 3 * ‖u‖ ^ 3 ≤ ‖fp.eval u‖ at hlow
    rw [hfu, norm_zero] at hlow
    have hpu : ‖u‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu_lt.le
    linarith
  have hg_no_sphere1 : ∀ w ∈ Metric.sphere (0 : ℂ) 1, g w ≠ 0 := by
    intro w hw hgw
    have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have heq : (8 : ℂ) = 3 * w ^ 3 - 2 * w ^ 2 + 2 * Complex.I * w - g w := by
      simp only [g, p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]; ring
    have h8 : (8 : ℝ) ≤ 3 * ‖w‖ ^ 3 + 2 * ‖w‖ ^ 2 + 2 * ‖w‖ := by
      calc (8 : ℝ) = ‖(8 : ℂ)‖ := by norm_num
        _ = ‖3 * w ^ 3 - 2 * w ^ 2 + 2 * Complex.I * w‖ := by rw [heq, hgw, sub_zero]
        _ ≤ ‖3 * w ^ 3 - 2 * w ^ 2‖ + ‖2 * Complex.I * w‖ := norm_add_le _ _
        _ ≤ (‖3 * w ^ 3‖ + ‖2 * w ^ 2‖) + ‖2 * Complex.I * w‖ := by
            gcongr; exact norm_sub_le _ _
        _ = 3 * ‖w‖ ^ 3 + 2 * ‖w‖ ^ 2 + 2 * ‖w‖ := by simp [norm_pow, Complex.norm_I]
    rw [hw1] at h8; linarith
  have h1_lt : 1 < ‖z‖ := by
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | heq1
    · exact hg_no_ball1 z (by simpa [Metric.mem_ball, dist_zero_right] using hlt) hz
    · exact hg_no_sphere1 z (by simpa [Metric.mem_sphere, dist_zero_right] using heq1) hz
  have hcnt : (∑ᶠ w ∈ Metric.ball (0 : ℂ) 2, analyticOrderNatAt f w) =
      ∑ᶠ w ∈ Metric.ball (0 : ℂ) 2, analyticOrderNatAt g w :=
    rouche_disk_eq_zero_count (c := 0) (R := 2) (hpan fp _) (hpan p _) fun w hw ↦ by
      have hw2 : ‖w‖ = 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      calc ‖f w + g w‖ ≤ 2 * ‖w‖ ^ 2 + 2 * ‖w‖ := hsum_bound w
        _ < 3 * ‖w‖ ^ 3 - 8 := by rw [hw2]; norm_num
        _ ≤ ‖f w‖ := hf_low2 w
  have hfp_ne : fp ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : ℂ[X] ↦ q.eval 0) h0; simp [fp] at hc
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : ℂ[X] ↦ q.eval 0) h0; simp [p] at hc
  have hfp_deg : fp.natDegree = 3 := by
    have hfp_eq : fp = Polynomial.C (-3) * Polynomial.X ^ 3 + Polynomial.C 8 := by
      simp only [fp, map_neg, map_ofNat]
    rw [hfp_eq]
    refine le_antisymm ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 3))
      (by simp))) (Polynomial.le_natDegree_of_ne_zero (by simp))
  have hp_deg : p.natDegree = 3 := by
    have hp_eq : p = Polynomial.C 3 * Polynomial.X ^ 3 - Polynomial.C 2 * Polynomial.X ^ 2 +
        Polynomial.C (2 * Complex.I) * Polynomial.X - Polynomial.C 8 := by
      dsimp [p]; simp only [map_ofNat, map_mul]
    have hp_above : ∀ k > 3, p.coeff k = 0 := fun k hk ↦ by
      rw [hp_eq, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      simp [show k ≠ 3 by omega, show k ≠ 2 by omega, show 1 ≠ k by omega, show k ≠ 0 by omega]
    have hp_c3 : p.coeff 3 = 3 := by
      rw [hp_eq, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp_above) (by rw [hp_c3]; norm_num)
  have hfp_roots : fp.roots.filter (fun w : ℂ ↦ dist w 0 < 2) = fp.roots := by
    rw [Multiset.filter_eq_self]
    intro w hw
    rw [Polynomial.mem_roots hfp_ne, Polynomial.IsRoot.def] at hw
    have hlow := hf_low2 w; change f w = 0 at hw; rw [hw, norm_zero] at hlow
    have hlt2 : ‖w‖ < 2 := by
      by_contra! hge; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 3]
    simpa [dist_zero_right] using hlt2
  have hcard_p : (p.roots.filter (fun w : ℂ ↦ dist w 0 < 2)).card = p.roots.card := by
    have hf_cnt := Polynomial.finsum_analyticOrderNatAt_eval_ball hfp_ne 0 2
    have hg_cnt := Polynomial.finsum_analyticOrderNatAt_eval_ball hp_ne 0 2
    have hfp_card : fp.roots.card = 3 :=
      (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits fp)).trans hfp_deg
    have hp_card : p.roots.card = 3 :=
      (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)).trans hp_deg
    rw [hfp_roots] at hf_cnt
    exact hg_cnt.symm.trans (hcnt.symm.trans (hf_cnt.trans (hfp_card.trans hp_card.symm)))
  have hflt : p.roots.filter (fun w : ℂ ↦ dist w 0 < 2) = p.roots :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hcard_p.ge
  have hzmem : z ∈ p.roots := (Polynomial.mem_roots hp_ne).mpr hz
  rw [← hflt] at hzmem
  exact ⟨h1_lt, by simpa [dist_zero_right] using (Multiset.mem_filter.mp hzmem).2⟩

/-- **Section 2, Example 2**: `(z² - 4) / (z² + 4) + (2z² - 1) / (z² + 6) = 0` has no roots in the
closed unit disc `Metric.closedBall 0 1` (in particular none in `Metric.ball 0 1`). -/
theorem rouche_example_two :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (z ^ 2 - 4) / (z ^ 2 + 4) + (2 * z ^ 2 - 1) / (z ^ 2 + 6) ≠ 0 := by
  let f : ℂ → ℂ := fun z ↦ 28 / ((z ^ 2 + 4) * (z ^ 2 + 6))
  let g : ℂ → ℂ := fun z ↦ (z ^ 2 - 4) / (z ^ 2 + 4) + (2 * z ^ 2 - 1) / (z ^ 2 + 6)
  have hdenoms : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 2), z ^ 2 + 4 ≠ 0 ∧ z ^ 2 + 6 ≠ 0 := by
    intro z hz
    have hz' : ‖z‖ < 3 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hn : ‖z‖ ^ 2 = 4 := by rw [← norm_pow, eq_neg_of_add_eq_zero_left h0]; norm_num
      nlinarith [norm_nonneg z]
    · have hn : ‖z‖ ^ 2 = 6 := by rw [← norm_pow, eq_neg_of_add_eq_zero_left h0]; norm_num
      nlinarith [norm_nonneg z]
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) (3 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1) := by
    refine (DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball).mono hsub
    obtain ⟨hd1, hd2⟩ := hdenoms z hz
    have hmul : DifferentiableAt ℂ (fun w : ℂ ↦ (w ^ 2 + 4) * (w ^ 2 + 6)) z :=
      (((differentiable_pow 2).add_const 4).mul
        ((differentiable_pow 2).add_const 6)).differentiableAt
    exact ((differentiableAt_const (28 : ℂ)).div hmul (mul_ne_zero hd1 hd2)).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) := by
    refine (DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball).mono hsub
    obtain ⟨hd1, hd2⟩ := hdenoms z hz
    have h₁ : DifferentiableAt ℂ (fun w : ℂ ↦ (w ^ 2 - 4) / (w ^ 2 + 4)) z :=
      ((differentiable_pow (𝕜 := ℂ) 2).sub_const 4).differentiableAt.div
        ((differentiable_pow (𝕜 := ℂ) 2).add_const 4).differentiableAt hd1
    have h₂ : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * w ^ 2 - 1) / (w ^ 2 + 6)) z :=
      (((differentiable_pow (𝕜 := ℂ) 2).const_mul 2).sub_const 1).differentiableAt.div
        ((differentiable_pow (𝕜 := ℂ) 2).add_const 6).differentiableAt hd2
    exact (h₁.add h₂).differentiableWithinAt
  have hg_eq {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
      g z = (3 * z ^ 4 + 9 * z ^ 2 - 28) / ((z ^ 2 + 4) * (z ^ 2 + 6)) := by
    obtain ⟨hd1, hd2⟩ := hdenoms z (hsub hz)
    simp only [g]; field_simp [hd1, hd2]; ring
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0 := by
    have hiff := rouche_disk_exists_eq_zero_iff (c := 0) (R := 1) hf_an hg_an fun z hz ↦ by
      have hzc : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz
      have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      obtain ⟨hd1, hd2⟩ := hdenoms z (hsub hzc)
      have hsum : f z + g z = (3 * z ^ 4 + 9 * z ^ 2) / ((z ^ 2 + 4) * (z ^ 2 + 6)) := by
        rw [hg_eq hzc]; simp only [f]; field_simp [hd1, hd2]; ring
      rw [hsum, norm_div]
      simp only [f, norm_div]
      refine div_lt_div_of_pos_right ?_ (norm_pos_iff.mpr (mul_ne_zero hd1 hd2))
      calc ‖3 * z ^ 4 + 9 * z ^ 2‖ ≤ ‖3 * z ^ 4‖ + ‖9 * z ^ 2‖ := norm_add_le _ _
        _ = 3 * ‖z‖ ^ 4 + 9 * ‖z‖ ^ 2 := by simp [norm_pow]
        _ < ‖(28 : ℂ)‖ := by rw [hz1]; norm_num
    intro z hz hgz
    rcases hiff.mpr ⟨z, hz, hgz⟩ with ⟨u, hu, hfu⟩
    obtain ⟨hd1, hd2⟩ := hdenoms u (hsub (Metric.ball_subset_closedBall hu))
    exact div_ne_zero (by norm_num) (mul_ne_zero hd1 hd2) hfu
  intro z hz hgz
  change g z = 0 at hgz
  rcases eq_or_lt_of_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ 1)
      with hz1 | hzlt
  · rw [hg_eq hz, div_eq_zero_iff] at hgz
    rcases hgz with hnum | hden
    · have h28 : (28 : ℂ) = 3 * z ^ 4 + 9 * z ^ 2 := (sub_eq_zero.mp hnum).symm
      have hn : (28 : ℝ) ≤ 3 * ‖z‖ ^ 4 + 9 * ‖z‖ ^ 2 := by
        calc (28 : ℝ) = ‖(28 : ℂ)‖ := by norm_num
          _ = ‖3 * z ^ 4 + 9 * z ^ 2‖ := by rw [h28]
          _ ≤ ‖3 * z ^ 4‖ + ‖9 * z ^ 2‖ := norm_add_le _ _
          _ = 3 * ‖z‖ ^ 4 + 9 * ‖z‖ ^ 2 := by simp [norm_pow]
      rw [hz1] at hn; linarith
    · obtain ⟨hd1, hd2⟩ := hdenoms z (hsub hz)
      exact mul_ne_zero hd1 hd2 hden
  · exact hball z (by simpa [Metric.mem_ball, dist_zero_right] using hzlt) hgz

end Papers.arxiv_2305_05130
