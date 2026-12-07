module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Pandis, "Some results of topological
   genericity", arXiv:2309.15042v2, https://arxiv.org/abs/2309.15042v2, DOI:
   https://doi.org/10.1007/s00025-024-02200-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.SubOneDensity

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Smirnov's Witness in $\bigcap_{p < 1} H^p(\mathbb{D})$ and Primitive Boundedness

This module establishes, under standard Lean axioms, the two explicit function-theoretic witnesses
underlying the Taylor coefficient dichotomy around $H^1(\mathbb{D})$ in C. Pandis's paper *Some
results of topological genericity* (`arXiv:2309.15042v2`):

1. **Smirnov's witness** (`main.tex`, line 517, citing Smirnov):
   the holomorphic function
   $$f(z) = \frac{1}{1 - z}\left(-\log(1 - z)\right) = \sum_{n=0}^{\infty} H_n z^n$$
   on `Metric.ball (0 : ℂ) 1` (`smirnovFun`, `differentiableOn_smirnovFun`, `hasSum_smirnovFun`),
   whose radial $L^p$ means are uniformly bounded for every $0 < p < 1$
   (`smirnovFun_satisfiesHardyBound`, bundled as `smirnovHardy`), while its Taylor coefficients
   $H_n = \sum_{k=0}^{n-1} (k + 1)^{-1}$ are unbounded (`not_bddAbove_taylorCoeff_smirnovFun`,
   `not_bddAbove_taylorCoeffCLM_smirnovHardy`).
2. **Primitive Taylor-coefficient boundedness** (`main.tex`,
   lines 574–579): for any `f : DiskHardyFSpace p` ($0 < p < \infty$), its normalized primitive
   $$F(f)(z) = \sum_{n=0}^{\infty} \frac{\beta_n(f)}{n + 1} z^{n+1}$$
   (`hardyPrimitiveFun`) vanishes at `0` (`hardyPrimitiveFun_zero`), is holomorphic on
   `Metric.ball (0 : ℂ) 1` (`differentiableOn_hardyPrimitiveFun`) with derivative `f`
   (`deriv_hardyPrimitiveFun_eq`), and has Taylor coefficients `0` at `0` and
   `taylorCoeffCLM p k f / (k + 1)` at `k + 1` (`taylorCoeff_hardyPrimitiveFun`). Combined with
   the $H^1$ boundary-value coefficient bound `norm_taylorCoeff_le_norm_of_one` and Riesz
   square-root factorization $H^{1/2} = H^1 \cdot H^1$ (`norm_taylorCoeff_le_succ_mul_of_half`),
   every `f : DiskHardyFSpace (1 / 2)` (and hence every $f \in \bigcap_{p < 1} H^p$) has a
   primitive whose Taylor coefficients are bounded by `‖f‖`
   (`norm_taylorCoeff_hardyPrimitiveFun_le_of_half`,
   `bddAbove_taylorCoeff_hardyPrimitiveFun_of_half`).

## Main declarations

- `smirnovFun`, `smirnovFun_def`, `differentiableOn_smirnovFun`, `hasSum_smirnovFun`,
  `smirnovFun_satisfiesHardyBound`, `smirnovHardy`, `smirnovHardy_def`,
  `smirnovHardy_apply_of_mem`, `smirnovHardy_apply_of_notMem`, `taylorCoeffCLM_smirnovHardy`,
  `not_bddAbove_taylorCoeff_smirnovFun`, `not_bddAbove_taylorCoeffCLM_smirnovHardy`
- `hardyPrimitiveFun`, `hardyPrimitiveFun_def`, `hardyPrimitiveFun_zero`,
  `differentiableOn_hardyPrimitiveFun`, `deriv_hardyPrimitiveFun_eq`,
  `taylorCoeff_hardyPrimitiveFun`, `taylorCoeff_hardyPrimitiveFun_zero`,
  `taylorCoeff_hardyPrimitiveFun_succ`, `norm_taylorCoeff_le_norm_of_one`,
  `norm_taylorCoeff_le_succ_mul_of_half`, `norm_taylorCoeff_hardyPrimitiveFun_le_of_half`,
  `bddAbove_taylorCoeff_hardyPrimitiveFun_of_half`

## Source correspondence

In `main.tex` (`arXiv:2309.15042v2`):
- Section 3, proof of Theorem 3.1, line 517 (Smirnov's example):
  `smirnovFun`, `differentiableOn_smirnovFun`, `hasSum_smirnovFun`,
  `smirnovFun_satisfiesHardyBound`, `smirnovHardy`, `taylorCoeffCLM_smirnovHardy`,
  `not_bddAbove_taylorCoeff_smirnovFun`, `not_bddAbove_taylorCoeffCLM_smirnovHardy`.
- Section 3, Remark on the primitive $F(f)$, lines 574–579:
  `hardyPrimitiveFun`, `hardyPrimitiveFun_zero`, `differentiableOn_hardyPrimitiveFun`,
  `deriv_hardyPrimitiveFun_eq`, `taylorCoeff_hardyPrimitiveFun`,
  `norm_taylorCoeff_le_norm_of_one`, `norm_taylorCoeff_le_succ_mul_of_half`,
  `norm_taylorCoeff_hardyPrimitiveFun_le_of_half`,
  `bddAbove_taylorCoeff_hardyPrimitiveFun_of_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_15042

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal Real

/-- Local `Fact (1 ≤ (1 : ℝ))` instance for $H^1(\mathbb{D})$ Taylor coefficients. -/
local instance instFactOneLeOneReal : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

/-- Local `Fact (0 < (1 / 2 : ℝ))` instance for $H^{1/2}(\mathbb{D})$ operators. -/
local instance instFactZeroLtHalfReal : Fact (0 < (1 / 2 : ℝ)) := ⟨by norm_num⟩

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  left
  have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simp [hre]

private lemma taylorCoeffCLM_eq_of_hasSum_ball {p : ℝ} [Fact (0 < p)]
    (f : DiskHardyFSpace p) {c : ℕ → ℂ}
    (hc : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) (n : ℕ) :
    DiskHardyFSpace.taylorCoeffCLM p n f = c n := by
  let F : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ F.radius := by
    by_contra! hlt
    obtain ⟨r, hFr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hr1' : (r : ℝ) < 1 := by exact_mod_cast (ENNReal.coe_lt_one_iff.mp hr1)
    have hzr : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
      exact hr1'
    have htend : Tendsto (fun k : ℕ ↦ ‖F k‖ * (r : ℝ) ^ k) atTop (𝓝 0) := by
      have h0 := (hc _ hzr).summable.tendsto_atTop_zero.norm
      simp only [_root_.norm_zero] at h0
      refine h0.congr fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg r.coe_nonneg]
    exact (F.le_radius_of_tendsto htend).not_gt hFr
  have hfp : HasFPowerSeriesOnBall f F 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        have hy' : y ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hy
          exact mem_ball_zero_iff.mpr hy
        dsimp only [F]
        simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
          hc y hy' }
  have h1 : HasFPowerSeriesAt f F 0 := hfp.hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℂ)) 0 :=
    h1.analyticAt.hasFPowerSeriesAt
  have heq := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (h2.eq_formalMultilinearSeries h1)
  rw [DiskHardyFSpace.taylorCoeffCLM_eq_iteratedDeriv, ← congrFun heq n, div_eq_inv_mul]

/-! ### Section 1: Smirnov's Witness -/

section SmirnovWitness

/-- Smirnov's function $z \mapsto (1 - z)^{-1} (-\log(1 - z))$ on $\mathbb{C}$. -/
noncomputable def smirnovFun (z : ℂ) : ℂ :=
  (1 - z)⁻¹ * (-Complex.log (1 - z))

/-- Definitional formula for `smirnovFun`. -/
theorem smirnovFun_def (z : ℂ) :
    smirnovFun z = (1 - z)⁻¹ * (-Complex.log (1 - z)) := Eq.refl _

/-- `smirnovFun` is holomorphic on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_smirnovFun :
    DifferentiableOn ℂ smirnovFun (Metric.ball (0 : ℂ) 1) := by
  have hsub : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - z) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const 1).sub differentiableOn_id
  have hinv : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (Metric.ball (0 : ℂ) 1) :=
    hsub.inv fun z hz ↦ Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
  have hlog : DifferentiableOn ℂ (fun z : ℂ ↦ -Complex.log (1 - z)) (Metric.ball (0 : ℂ) 1) :=
    (hsub.clog fun z hz ↦ one_sub_mem_slitPlane_of_mem_ball hz).neg
  exact hinv.mul hlog

/-- Power-series expansion of `smirnovFun` on `Metric.ball (0 : ℂ) 1`:
`smirnovFun z = ∑' n, (∑ k ∈ Finset.range n, (k + 1)⁻¹) * z ^ n`. -/
theorem hasSum_smirnovFun {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹) * z ^ n)
      (smirnovFun z) := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let f : ℕ → ℂ := fun k ↦ z ^ k
  let g : ℕ → ℂ := fun k ↦ z ^ k / (k : ℂ)
  have hf_has : HasSum f (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz_norm
  have hf_norm : Summable (fun k ↦ ‖f k‖) := by
    simpa only [f, norm_pow] using summable_geometric_of_lt_one (_root_.norm_nonneg z) hz_norm
  have hg_has : HasSum g (-Complex.log (1 - z)) := by
    have hlog : HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * (-z) ^ n / (n : ℂ))
        (Complex.log (1 + -z)) :=
      Complex.hasSum_taylorSeries_log (z := -z) (by simpa only [norm_neg] using hz_norm)
    have hneg := hlog.neg
    rw [show 1 + -z = 1 - z from by ring] at hneg
    refine hneg.congr_fun fun k ↦ ?_
    rcases k with _ | k
    · simp [g]
    · dsimp only [g]
      rw [neg_eq_neg_one_mul z, mul_pow, pow_succ (-1 : ℂ) (k + 1), Nat.cast_add, Nat.cast_one]
      calc z ^ (k + 1) / ((k : ℂ) + 1)
          = ((-1 : ℂ) ^ 2) ^ (k + 1) * (z ^ (k + 1) / ((k : ℂ) + 1)) := by
            rw [neg_one_sq, one_pow, one_mul]
        _ = -((-1 : ℂ) ^ (k + 1) * (-1) * ((-1) ^ (k + 1) * z ^ (k + 1)) / ((k : ℂ) + 1)) := by
            rw [← pow_mul, mul_comm 2 (k + 1), pow_mul]; ring
  have hg_norm : Summable (fun k ↦ ‖g k‖) := by
    refine hf_norm.of_nonneg_of_le (fun _ ↦ _root_.norm_nonneg _) fun k ↦ ?_
    rcases k with _ | k
    · simp [f, g]
    · dsimp only [f, g]
      rw [norm_div, Complex.norm_natCast]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact div_le_self (_root_.norm_nonneg _) hk1
  have hprod := hasSum_sum_range_mul_of_summable_norm hg_norm hf_norm
  rw [hg_has.tsum_eq, hf_has.tsum_eq, mul_comm, ← smirnovFun_def] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [Finset.sum_range_succ', Finset.sum_mul]
  have hzero : g 0 * f (n - 0) = 0 := by simp [g]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hpow : z ^ (k + 1) * z ^ (n - (k + 1)) = z ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk_lt]
  dsimp only [f, g]
  calc ((k + 1 : ℕ) : ℂ)⁻¹ * z ^ n
      = ((k + 1 : ℕ) : ℂ)⁻¹ * (z ^ (k + 1) * z ^ (n - (k + 1))) := by rw [hpow]
    _ = (z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) * z ^ (n - (k + 1)) := by ring

private lemma norm_log_one_sub_le_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ‖Complex.log (1 - z)‖ ≤
      max ((Real.log 2 + Real.pi) * (2 : ℝ) ^ ε) (ε⁻¹ + Real.pi) * ‖1 - z‖ ^ (-ε) := by
  set w : ℂ := 1 - z
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero
    (one_sub_mem_slitPlane_of_mem_ball hz))
  have hw_lt2 : ‖w‖ < 2 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
      _ = 1 + ‖z‖ := by rw [norm_one]
      _ < 2 := by linarith
  have hlog_bd : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
    calc ‖Complex.log w‖
        = ‖((Complex.log w).re : ℂ) + ((Complex.log w).im : ℂ) * Complex.I‖ := by
          rw [Complex.re_add_im]
      _ ≤ ‖((Complex.log w).re : ℂ)‖ + ‖((Complex.log w).im : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |Real.log ‖w‖| + |w.arg| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, Complex.log_re, Complex.log_im]
      _ ≤ |Real.log ‖w‖| + Real.pi := by linarith [Complex.abs_arg_le_pi w]
  refine hlog_bd.trans ?_
  rcases le_or_gt 1 ‖w‖ with hw1 | hw1
  · have hlog_le : Real.log ‖w‖ ≤ Real.log 2 := Real.log_le_log hw_pos hw_lt2.le
    have hrpow_ge : (2 : ℝ) ^ (-ε) ≤ ‖w‖ ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos hw_pos hw_lt2.le (neg_nonpos.mpr hε.le)
    have hmul_ge : 1 ≤ (2 : ℝ) ^ ε * ‖w‖ ^ (-ε) := by
      calc (1 : ℝ) = (2 : ℝ) ^ ε * (2 : ℝ) ^ (-ε) := by
            rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ ε * ‖w‖ ^ (-ε) :=
            mul_le_mul_of_nonneg_left hrpow_ge (Real.rpow_nonneg zero_le_two ε)
    have hconst_nn : 0 ≤ Real.log 2 + Real.pi :=
      add_nonneg (Real.log_nonneg one_le_two) Real.pi_pos.le
    calc |Real.log ‖w‖| + Real.pi
        = Real.log ‖w‖ + Real.pi := by rw [abs_of_nonneg (Real.log_nonneg hw1)]
      _ ≤ Real.log 2 + Real.pi := by linarith
      _ = (Real.log 2 + Real.pi) * 1 := (mul_one _).symm
      _ ≤ (Real.log 2 + Real.pi) * ((2 : ℝ) ^ ε * ‖w‖ ^ (-ε)) :=
          mul_le_mul_of_nonneg_left hmul_ge hconst_nn
      _ = ((Real.log 2 + Real.pi) * (2 : ℝ) ^ ε) * ‖w‖ ^ (-ε) := by ring
      _ ≤ max ((Real.log 2 + Real.pi) * (2 : ℝ) ^ ε) (ε⁻¹ + Real.pi) * ‖w‖ ^ (-ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hw_pos.le _)
  · have hinv_gt : 1 < ‖w‖⁻¹ := (one_lt_inv₀ hw_pos).mpr hw1
    have hinv_rpow : (‖w‖⁻¹) ^ ε = ‖w‖ ^ (-ε) := by
      rw [Real.inv_rpow hw_pos.le, Real.rpow_neg hw_pos.le]
    have hlog_inv_le : Real.log ‖w‖⁻¹ ≤ ε⁻¹ * ‖w‖ ^ (-ε) := by
      have h1 : ε * Real.log ‖w‖⁻¹ ≤ ‖w‖ ^ (-ε) := by
        rw [← Real.log_rpow (inv_pos.mpr hw_pos), hinv_rpow]
        exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hw_pos (-ε))).trans (by linarith)
      calc Real.log ‖w‖⁻¹ = ε⁻¹ * (ε * Real.log ‖w‖⁻¹) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * ‖w‖ ^ (-ε) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
    have hge1 : 1 ≤ ‖w‖ ^ (-ε) := by
      rw [← hinv_rpow]; exact Real.one_le_rpow hinv_gt.le hε.le
    calc |Real.log ‖w‖| + Real.pi
        = -Real.log ‖w‖ + Real.pi := by rw [abs_of_neg (Real.log_neg hw_pos hw1)]
      _ = Real.log ‖w‖⁻¹ + Real.pi := by rw [Real.log_inv]
      _ ≤ ε⁻¹ * ‖w‖ ^ (-ε) + Real.pi * ‖w‖ ^ (-ε) :=
          add_le_add hlog_inv_le (by linarith [mul_le_mul_of_nonneg_left hge1 Real.pi_pos.le])
      _ = (ε⁻¹ + Real.pi) * ‖w‖ ^ (-ε) := by ring
      _ ≤ max ((Real.log 2 + Real.pi) * (2 : ℝ) ^ ε) (ε⁻¹ + Real.pi) * ‖w‖ ^ (-ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hw_pos.le _)

/-- For every `0 < p < 1`, `smirnovFun` satisfies `DiskHardySpace.SatisfiesHardyBound p`. -/
theorem smirnovFun_satisfiesHardyBound (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    DiskHardySpace.SatisfiesHardyBound p smirnovFun := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  set ε : ℝ := (1 / p - 1) / 2
  have h1p : 1 < 1 / p := one_lt_one_div hp0 hp1
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hs_re : (((1 + ε : ℝ) : ℂ)).re < 1 / p := by
    rw [Complex.ofReal_re]; dsimp [ε]; linarith
  let g : DiskHardyFSpace p := DiskHardyFSpace.powerSubOne p ((1 + ε : ℝ) : ℂ) hs_re
  set C : ℝ := max ((Real.log 2 + Real.pi) * (2 : ℝ) ^ ε) (ε⁻¹ + Real.pi)
  have hC_nn : 0 ≤ C := le_max_of_le_right (by positivity)
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖smirnovFun z‖ ≤ C * ‖g z‖ := fun z hz ↦ by
    have hw_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr
      (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz))
    have hg_norm : ‖g z‖ = ‖1 - z‖ ^ (-(1 + ε)) := by
      rw [DiskHardyFSpace.powerSubOne_apply_of_mem _ hs_re hz, ← Complex.ofReal_neg,
        Complex.norm_cpow_real]
    rw [smirnovFun_def, norm_mul, norm_inv, norm_neg, hg_norm]
    calc ‖1 - z‖⁻¹ * ‖Complex.log (1 - z)‖
        ≤ ‖1 - z‖⁻¹ * (C * ‖1 - z‖ ^ (-ε)) :=
          mul_le_mul_of_nonneg_left (norm_log_one_sub_le_of_mem_ball hz hε)
            (inv_nonneg.mpr hw_pos.le)
      _ = C * (‖1 - z‖ ^ (-1 : ℝ) * ‖1 - z‖ ^ (-ε)) := by
          rw [← Real.rpow_neg_one ‖1 - z‖]; ring
      _ = C * ‖1 - z‖ ^ (-(1 + ε)) := by
          rw [← Real.rpow_add hw_pos, show (-1 : ℝ) + -ε = -(1 + ε) by ring]
  rw [DiskHardySpace.satisfiesHardyBound_iff]
  refine ⟨C ^ p * ‖g‖ ^ p, fun r hr ↦ ?_⟩
  have hcirc : ∀ θ : AddCircle (1 : ℝ),
      (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact hr.2
  have hcont_lhs : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖smirnovFun ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p) :=
    ((differentiableOn_smirnovFun.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hcirc).norm).rpow_const
      fun _ ↦ Or.inr hp0.le
  have hcont_g : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p) :=
    ((g.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hcirc).norm).rpow_const
      fun _ ↦ Or.inr hp0.le
  have hint_lhs : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖smirnovFun ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p)
      PolydiscHardyCore.unitCircleMeasure :=
    hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      C ^ p * ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p)
      PolydiscHardyCore.unitCircleMeasure :=
    (hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [DiskHardySpace.radialMean_def]
  calc ∫ θ, ‖smirnovFun ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫ θ, C ^ p * ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure := by
        refine integral_mono hint_lhs hint_rhs fun θ ↦ ?_
        calc ‖smirnovFun ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
            ≤ (C * ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖) ^ p :=
              Real.rpow_le_rpow (_root_.norm_nonneg _) (hpt _ (hcirc θ)) hp0.le
          _ = C ^ p * ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p :=
              Real.mul_rpow hC_nn (_root_.norm_nonneg _)
    _ = C ^ p * DiskHardySpace.radialMean p g r := by
        rw [integral_const_mul, ← DiskHardySpace.radialMean_def]
    _ ≤ C ^ p * ‖g‖ ^ p :=
        mul_le_mul_of_nonneg_left (g.radialMean_le_norm_rpow hr) (Real.rpow_nonneg hC_nn p)

/-- Smirnov's witness bundled in `DiskHardyFSpace p` for any `0 < p < 1`. -/
noncomputable def smirnovHardy (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) : DiskHardyFSpace p :=
  DiskHardyFSpace.mkOfDifferentiableOn smirnovFun differentiableOn_smirnovFun
    (smirnovFun_satisfiesHardyBound p Fact.out hp1)

/-- Definitional formula for `smirnovHardy`. -/
theorem smirnovHardy_def (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) :
    smirnovHardy p hp1 =
      DiskHardyFSpace.mkOfDifferentiableOn smirnovFun differentiableOn_smirnovFun
        (smirnovFun_satisfiesHardyBound p Fact.out hp1) := Eq.refl _

/-- Pointwise evaluation of `smirnovHardy p hp1` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem smirnovHardy_apply_of_mem (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    smirnovHardy p hp1 z = smirnovFun z :=
  DiskHardyFSpace.mkOfDifferentiableOn_apply_of_mem differentiableOn_smirnovFun
    (smirnovFun_satisfiesHardyBound p Fact.out hp1) hz

/-- `smirnovHardy p hp1` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem smirnovHardy_apply_of_notMem (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    smirnovHardy p hp1 z = 0 :=
  DiskHardyFSpace.mkOfDifferentiableOn_apply_of_notMem differentiableOn_smirnovFun
    (smirnovFun_satisfiesHardyBound p Fact.out hp1) hz

/-- The `n`-th Taylor coefficient of `smirnovHardy p hp1` is the `n`-th harmonic number
`∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹`. -/
theorem taylorCoeffCLM_smirnovHardy (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) (n : ℕ) :
    DiskHardyFSpace.taylorCoeffCLM p n (smirnovHardy p hp1) =
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹ := by
  refine taylorCoeffCLM_eq_of_hasSum_ball (smirnovHardy p hp1)
    (c := fun n ↦ ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹) (fun z hz ↦ ?_) n
  rw [smirnovHardy_apply_of_mem p hp1 hz]
  exact hasSum_smirnovFun hz

/-- The sequence of Taylor coefficients of `smirnovFun` is unbounded. -/
theorem not_bddAbove_taylorCoeff_smirnovFun :
    ¬ BddAbove (Set.range fun n : ℕ ↦ ‖∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹‖) := by
  have heq : (fun n : ℕ ↦ ‖∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹‖) =
      fun n : ℕ ↦ ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)) := funext fun n ↦ by
    have hcast : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹ =
        (((∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1))) : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [one_div]
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  rw [heq]
  exact not_bddAbove_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- The Taylor coefficients of `smirnovHardy p hp1` are unbounded for every `0 < p < 1`. -/
theorem not_bddAbove_taylorCoeffCLM_smirnovHardy (p : ℝ) [Fact (0 < p)] (hp1 : p < 1) :
    ¬ BddAbove (Set.range fun n : ℕ ↦
      ‖DiskHardyFSpace.taylorCoeffCLM p n (smirnovHardy p hp1)‖) := by
  simpa only [taylorCoeffCLM_smirnovHardy] using not_bddAbove_taylorCoeff_smirnovFun

end SmirnovWitness

/-! ### Section 2: Primitive Taylor-Coefficient Boundedness -/

section PrimitiveBoundedness

/-- The normalized primitive $F(f)(z) = \sum_{n=0}^{\infty} \frac{\beta_n(f)}{n + 1} z^{n + 1}$
of `f : DiskHardyFSpace p` ($0 < p < \infty$). -/
noncomputable def hardyPrimitiveFun (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p)
    (z : ℂ) : ℂ :=
  ∑' n : ℕ, (DiskHardyFSpace.taylorCoeffCLM p n f / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)

/-- Definitional formula for `hardyPrimitiveFun`. -/
theorem hardyPrimitiveFun_def (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p) (z : ℂ) :
    hardyPrimitiveFun p f z =
      ∑' n : ℕ, (DiskHardyFSpace.taylorCoeffCLM p n f / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) :=
  Eq.refl _

/-- `hardyPrimitiveFun p f` vanishes at `0`. -/
@[simp]
theorem hardyPrimitiveFun_zero (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p) :
    hardyPrimitiveFun p f 0 = 0 := by
  simp [hardyPrimitiveFun_def]

private lemma hasDerivAt_hardyPrimitiveFun (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (hardyPrimitiveFun p f) (f z) z := by
  set r : ℝ := (‖z‖ + 1) / 2
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := (_root_.norm_nonneg z).trans_lt hzr
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hu : Summable (fun n : ℕ ↦ ‖DiskHardyFSpace.taylorCoeffCLM p n f‖ * r ^ n) :=
    f.summable_norm_taylorCoeff_mul_pow hr_pos.le hr1
  have hg : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt (fun t : ℂ ↦ (DiskHardyFSpace.taylorCoeffCLM p n f / ((n + 1 : ℕ) : ℂ)) *
          t ^ (n + 1))
        (DiskHardyFSpace.taylorCoeffCLM p n f * w ^ n) w := fun n w _ ↦ by
    have hpow := (hasDerivAt_pow (n + 1) w).const_mul
      (DiskHardyFSpace.taylorCoeffCLM p n f / ((n + 1 : ℕ) : ℂ))
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    refine hpow.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    field_simp [hne]
  have hg' : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖DiskHardyFSpace.taylorCoeffCLM p n f * w ^ n‖ ≤
        ‖DiskHardyFSpace.taylorCoeffCLM p n f‖ * r ^ n := fun n w hw ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (_root_.norm_nonneg w) (mem_ball_zero_iff.mp hw).le n)
      (_root_.norm_nonneg _)
  have hg0 : Summable (fun n : ℕ ↦
      (DiskHardyFSpace.taylorCoeffCLM p n f / ((n + 1 : ℕ) : ℂ)) * (0 : ℂ) ^ (n + 1)) := by
    simp [summable_zero]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' (mem_ball_self hr_pos) hg0
    (mem_ball_zero_iff.mpr hzr)
  simpa only [← hardyPrimitiveFun_def, (f.hasSum_taylorCoeffCLM_mul_pow hz).tsum_eq] using hd

/-- `hardyPrimitiveFun p f` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_hardyPrimitiveFun (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p) :
    DifferentiableOn ℂ (hardyPrimitiveFun p f) (Metric.ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_hardyPrimitiveFun p f hz).differentiableAt.differentiableWithinAt

/-- Termwise differentiation: `deriv (hardyPrimitiveFun p f) z = f z` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_hardyPrimitiveFun_eq (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (hardyPrimitiveFun p f) z = f z :=
  (hasDerivAt_hardyPrimitiveFun p f hz).deriv

/-- The `0`-th Taylor coefficient of `hardyPrimitiveFun p f` at `0` vanishes. -/
theorem taylorCoeff_hardyPrimitiveFun_zero (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p) :
    ((Nat.factorial 0 : ℂ)⁻¹) * iteratedDeriv 0 (hardyPrimitiveFun p f) 0 = 0 := by
  simp

/-- The `(k + 1)`-st Taylor coefficient of `hardyPrimitiveFun p f` at `0` equals
`taylorCoeffCLM p k f / (k + 1)`. -/
theorem taylorCoeff_hardyPrimitiveFun_succ (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p)
    (k : ℕ) :
    (((k + 1).factorial : ℂ)⁻¹) * iteratedDeriv (k + 1) (hardyPrimitiveFun p f) 0 =
      DiskHardyFSpace.taylorCoeffCLM p k f / ((k + 1 : ℕ) : ℂ) := by
  have hev : deriv (hardyPrimitiveFun p f) =ᶠ[𝓝 (0 : ℂ)] f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact deriv_hardyPrimitiveFun_eq p f hz
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k, Nat.factorial_succ, Nat.cast_mul, mul_inv,
    mul_assoc, ← DiskHardyFSpace.taylorCoeffCLM_eq_iteratedDeriv, div_eq_mul_inv, mul_comm]

/-- Taylor coefficients of `hardyPrimitiveFun p f` at `0` for all `k : ℕ`. -/
theorem taylorCoeff_hardyPrimitiveFun (p : ℝ) [Fact (0 < p)] (f : DiskHardyFSpace p) (k : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (hardyPrimitiveFun p f) 0 =
      if k = 0 then 0 else DiskHardyFSpace.taylorCoeffCLM p (k - 1) f / (k : ℂ) := by
  cases k with
  | zero => exact taylorCoeff_hardyPrimitiveFun_zero p f
  | succ k => exact taylorCoeff_hardyPrimitiveFun_succ p f k

/-- Every `f : DiskHardySpace 1` has Taylor coefficients bounded by `‖f‖`. -/
theorem norm_taylorCoeff_le_norm_of_one (f : DiskHardySpace 1) (n : ℕ) :
    ‖DiskHardySpace.taylorCoeffCLM 1 n f‖ ≤ ‖f‖ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ := PolydiscHardyCore.unitCircleMeasure
  let g : Lp ℂ (ENNReal.ofReal 1) μ := DiskHardySpace.boundaryLp 1 f
  have hfourier : ∀ θ : AddCircle (1 : ℝ),
      ‖star ((fourier (T := 1) (n : ℤ) θ : ℂ))‖ = 1 := fun θ ↦ by
    rw [norm_star, fourier_apply, Circle.norm_coe]
  have hint_le : ‖DiskHardySpace.taylorCoeffCLM 1 n f‖ ≤
      ∫ θ, ‖(g : AddCircle (1 : ℝ) → ℂ) θ‖ ∂μ := by
    rw [← DiskHardySpace.integral_boundaryLp_mul_star_fourier 1 n f]
    calc ‖∫ θ, (g : AddCircle (1 : ℝ) → ℂ) θ *
            star ((fourier (T := 1) (n : ℤ) θ : ℂ)) ∂μ‖
        ≤ ∫ θ, ‖(g : AddCircle (1 : ℝ) → ℂ) θ *
            star ((fourier (T := 1) (n : ℤ) θ : ℂ))‖ ∂μ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ θ, ‖(g : AddCircle (1 : ℝ) → ℂ) θ‖ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
          dsimp only
          rw [norm_mul, hfourier θ, mul_one]
  have hnorm_eq : ∫ θ, ‖(g : AddCircle (1 : ℝ) → ℂ) θ‖ ∂μ = ‖g‖ := by
    let fn : AddCircle (1 : ℝ) → ℂ := g
    have hg1 : Integrable fn μ :=
      (Lp.memLp g).integrable (by rw [ENNReal.ofReal_one])
    have h_eLp : eLpNorm fn (ENNReal.ofReal 1) μ = ∫⁻ θ, ‖fn θ‖ₑ ∂μ := by
      rw [ENNReal.ofReal_one]
      exact eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)
    rw [Lp.norm_def]
    change ∫ θ, ‖fn θ‖ ∂μ = (eLpNorm fn (ENNReal.ofReal 1) μ).toReal
    rw [h_eLp, ← ofReal_integral_norm_eq_lintegral_eNorm hg1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ _root_.norm_nonneg _)]
  calc ‖DiskHardySpace.taylorCoeffCLM 1 n f‖
      ≤ ∫ θ, ‖(g : AddCircle (1 : ℝ) → ℂ) θ‖ ∂μ := hint_le
    _ = ‖g‖ := hnorm_eq
    _ = ‖f‖ := (DiskHardySpace.boundaryLp 1).norm_map f

/-- Linear Taylor-coefficient growth bound in $H^{1/2}(\mathbb{D})$ via Riesz square-root
factorization: `‖taylorCoeffCLM (1 / 2) k f‖ ≤ (k + 1) * ‖f‖`. -/
theorem norm_taylorCoeff_le_succ_mul_of_half (f : DiskHardyFSpace (1 / 2)) (k : ℕ) :
    ‖DiskHardyFSpace.taylorCoeffCLM (1 / 2) k f‖ ≤ ((k + 1 : ℝ)) * ‖f‖ := by
  let _ : Fact (0 < 2 * (1 / 2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨u₁, u₂, hu₁, hu₂, hprod⟩ := DiskHardyFSpace.exists_riesz_sqrt_factorization f
  let v₁ : DiskHardyFSpace 1 := DiskHardyFSpace.toSmaller 1 (2 * (1 / 2)) (by norm_num) u₁
  let v₂ : DiskHardyFSpace 1 := DiskHardyFSpace.toSmaller 1 (2 * (1 / 2)) (by norm_num) u₂
  let w₁ : DiskHardySpace 1 := DiskHardyFSpace.diskHardyEquiv 1 v₁
  let w₂ : DiskHardySpace 1 := DiskHardyFSpace.diskHardyEquiv 1 v₂
  have hw₁_norm : ‖w₁‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) := by
    dsimp [w₁, v₁]
    rw [(DiskHardyFSpace.diskHardyEquiv 1).norm_map]
    exact (DiskHardyFSpace.norm_toSmaller_le 1 (2 * (1 / 2)) (by norm_num) u₁).trans hu₁
  have hw₂_norm : ‖w₂‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) := by
    dsimp [w₂, v₂]
    rw [(DiskHardyFSpace.diskHardyEquiv 1).norm_map]
    exact (DiskHardyFSpace.norm_toSmaller_le 1 (2 * (1 / 2)) (by norm_num) u₂).trans hu₂
  let a₁ : ℕ → ℂ := fun j ↦ DiskHardySpace.taylorCoeffCLM 1 j w₁
  let a₂ : ℕ → ℂ := fun j ↦ DiskHardySpace.taylorCoeffCLM 1 j w₂
  have hhas : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), a₁ j * a₂ (n - j)) * z ^ n) (f z) :=
    fun z hz ↦ by
      have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hs₁ := DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow w₁ hz
      have hs₂ := DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow w₂ hz
      have hsn₁ : Summable (fun j : ℕ ↦ ‖a₁ j * z ^ j‖) := by
        simpa only [norm_mul, norm_pow] using
          DiskHardySpace.summable_norm_taylorCoeff_mul_pow w₁ (_root_.norm_nonneg z) hz_norm
      have hsn₂ : Summable (fun j : ℕ ↦ ‖a₂ j * z ^ j‖) := by
        simpa only [norm_mul, norm_pow] using
          DiskHardySpace.summable_norm_taylorCoeff_mul_pow w₂ (_root_.norm_nonneg z) hz_norm
      have hmul := hasSum_sum_range_mul_of_summable_norm hsn₁ hsn₂
      have hprod_w : w₁ z * w₂ z = f z := by
        rw [DiskHardyFSpace.diskHardyEquiv_apply, DiskHardyFSpace.diskHardyEquiv_apply,
          DiskHardyFSpace.toSmaller_apply, DiskHardyFSpace.toSmaller_apply, hprod z hz]
      rw [hs₁.tsum_eq, hs₂.tsum_eq, hprod_w] at hmul
      refine hmul.congr_fun fun n ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc (a₁ j * a₂ (n - j)) * z ^ n
          = (a₁ j * a₂ (n - j)) * (z ^ j * z ^ (n - j)) := by
            rw [← pow_add, Nat.add_sub_of_le hj_le]
        _ = a₁ j * z ^ j * (a₂ (n - j) * z ^ (n - j)) := by ring
  rw [taylorCoeffCLM_eq_of_hasSum_ball f hhas k]
  calc ‖∑ j ∈ Finset.range (k + 1), a₁ j * a₂ (k - j)‖
      ≤ ∑ j ∈ Finset.range (k + 1), ‖a₁ j * a₂ (k - j)‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (k + 1), ‖a₁ j‖ * ‖a₂ (k - j)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    _ ≤ ∑ _ ∈ Finset.range (k + 1), ‖w₁‖ * ‖w₂‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul (norm_taylorCoeff_le_norm_of_one w₁ j)
          (norm_taylorCoeff_le_norm_of_one w₂ (k - j)) (_root_.norm_nonneg _) (_root_.norm_nonneg _)
    _ = ((k + 1 : ℝ)) * (‖w₁‖ * ‖w₂‖) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ((k + 1 : ℝ)) * (‖f‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hw₁_norm hw₂_norm (_root_.norm_nonneg _)
          (Real.rpow_nonneg (DiskHardyFSpace.norm_nonneg f) _)) (by positivity)
    _ = ((k + 1 : ℝ)) * ‖f‖ := by
        rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (DiskHardyFSpace.norm_nonneg f)]

/-- Every Taylor coefficient of the primitive `hardyPrimitiveFun (1 / 2) f` is bounded in norm
by `‖f‖`. -/
theorem norm_taylorCoeff_hardyPrimitiveFun_le_of_half (f : DiskHardyFSpace (1 / 2)) (k : ℕ) :
    ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (hardyPrimitiveFun (1 / 2) f) 0‖ ≤ ‖f‖ := by
  cases k with
  | zero =>
    rw [taylorCoeff_hardyPrimitiveFun_zero, _root_.norm_zero]
    exact DiskHardyFSpace.norm_nonneg f
  | succ m =>
    rw [taylorCoeff_hardyPrimitiveFun_succ, norm_div, Complex.norm_natCast]
    have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    calc ‖DiskHardyFSpace.taylorCoeffCLM (1 / 2) m f‖ / ((m + 1 : ℕ) : ℝ)
        ≤ (((m + 1 : ℝ)) * ‖f‖) / ((m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (norm_taylorCoeff_le_succ_mul_of_half f m) (by positivity)
      _ = ‖f‖ := by
          rw [Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hm1.ne']

/-- For every `f : DiskHardyFSpace (1 / 2)`, the Taylor-coefficient sequence of its primitive
`hardyPrimitiveFun (1 / 2) f` is bounded. -/
theorem bddAbove_taylorCoeff_hardyPrimitiveFun_of_half (f : DiskHardyFSpace (1 / 2)) :
    BddAbove (Set.range fun k : ℕ ↦
      ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (hardyPrimitiveFun (1 / 2) f) 0‖) :=
  ⟨‖f‖, Set.forall_mem_range.mpr (norm_taylorCoeff_hardyPrimitiveFun_le_of_half f)⟩

end PrimitiveBoundedness

end Papers.arxiv_2309_15042
