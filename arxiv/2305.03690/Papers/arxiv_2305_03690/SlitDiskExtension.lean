module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Counting subtrees of the
   branching process tree by the number of leaves", arXiv:2305.03690v1,
   https://arxiv.org/abs/2305.03690. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03690.AnalyticExtension
public import Papers.arxiv_2305_03690.GeneratingIdentities

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Slit-Disk Analytic Continuation and Puiseux Expansion `(9)`

This module constructs the global analytic continuation `F` of `complexLeafGenFun μ` to a slit
disk `slitDisk ρ` (`ρ > 1`) and establishes its Puiseux series expansion and local `O(|1 - z|)`
remainder bound near `z = 1`, together with the boundary limit of `(1 - z)^{1/2}` above the cut
`[1, ρ)`, for Boris Pittel, "Counting subtrees of the branching process tree by the number of
leaves" (`arXiv:2305.03690v1`, Section 4, equation `\eqref{9}`):

1. **Closed-unit-disk boundary properties**: `norm_complexLeafGenFun_le_one`,
   `complexLeafGenFun_one`, `continuousOn_complexLeafGenFun_closedBall`,
   `invBranchFn_complexLeafGenFun`, and `complexLeafGenFun_ne_one_of_mem_closedBall_ne_one`.
2. **Slit square-root identities and boundary limit**: `slitSqrt_pow_nat` and
   `tendsto_slitSqrt_above_cut`.
3. **Slit-disk analytic continuation and `\eqref{9}`**: `eq_9_slitDiskExtension`, gluing the
   quadratic normal-form inverse near `z = 1` with local analytic inverses away from `z = 1` via
   Hilbert radial projection on ball overlaps, and extracting the Puiseux expansion from the Taylor
   series of `GInv` at `0`.

## Main declarations

- `Papers.arxiv_2305_03690.norm_complexLeafGenFun_le_one`,
  `Papers.arxiv_2305_03690.complexLeafGenFun_one`,
  `Papers.arxiv_2305_03690.continuousOn_complexLeafGenFun_closedBall`,
  `Papers.arxiv_2305_03690.invBranchFn_complexLeafGenFun`,
  `Papers.arxiv_2305_03690.complexLeafGenFun_ne_one_of_mem_closedBall_ne_one`.
- `Papers.arxiv_2305_03690.slitSqrt_pow_nat`,
  `Papers.arxiv_2305_03690.tendsto_slitSqrt_above_cut`.
- `Papers.arxiv_2305_03690.eq_9_slitDiskExtension`.

## Source correspondence

- `main.tex`:
  - Section 4, equation `\eqref{9}` (lines 280–285): analytic continuation `F` to `D(0, ρ) \ [1,
    ρ)`, functional equation `invBranchFn μ (F z) = z`, Puiseux expansion at `z = 1`, and upper
    cut limit `(1 - (x + i y))^{1/2} → -i √(x - 1)` as `y → 0⁺` for `x ≥ 1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_03690

open Asymptotics Complex Combinatorics.Analytic Filter MeasureTheory ProbabilityTheory
open scoped Nat NNReal ENNReal Topology

/-! ### Closed-Unit-Disk Boundary Properties of `complexLeafGenFun` -/

/-- On the closed unit disk `‖z‖ ≤ 1`, `‖complexLeafGenFun μ z‖ ≤ 1`. -/
theorem norm_complexLeafGenFun_le_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexLeafGenFun μ z‖ ≤ 1 := by
  have hsum_leaf := (hasSum_leafProb_eq_one μ).summable
  have hle (ℓ : ℕ) : ‖((leafProb μ ℓ : ℝ) : ℂ) * z ^ ℓ‖ ≤ leafProb μ ℓ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (leafProb_nonneg μ ℓ), norm_pow]
    exact mul_le_of_le_one_right (leafProb_nonneg μ ℓ) (pow_le_one₀ (norm_nonneg z) hz)
  have hsum_norm : Summable (fun ℓ : ℕ ↦ ‖((leafProb μ ℓ : ℝ) : ℂ) * z ^ ℓ‖) :=
    hsum_leaf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  rw [complexLeafGenFun_def]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hle hsum_leaf).trans_eq (hasSum_leafProb_eq_one μ).tsum_eq)

/-- Evaluation `complexLeafGenFun μ 1 = 1` for a critical offspring law. -/
@[simp]
theorem complexLeafGenFun_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] :
    complexLeafGenFun μ 1 = 1 := by
  rw [complexLeafGenFun_def]
  simpa only [one_pow, mul_one, Complex.ofRealCLM_apply, Complex.ofReal_one] using
    (Complex.ofRealCLM.hasSum (hasSum_leafProb_eq_one μ)).tsum_eq

/-- Continuity of `complexLeafGenFun μ` on the closed unit disk `Metric.closedBall 0 1`. -/
theorem continuousOn_complexLeafGenFun_closedBall (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] :
    ContinuousOn (complexLeafGenFun μ) (Metric.closedBall (0 : ℂ) 1) := by
  rw [show complexLeafGenFun μ = fun z ↦ ∑' ℓ : ℕ, ((leafProb μ ℓ : ℝ) : ℂ) * z ^ ℓ from
    funext (complexLeafGenFun_def μ)]
  refine continuousOn_tsum (u := leafProb μ)
    (fun ℓ ↦ (continuous_const.mul (continuous_pow ℓ)).continuousOn)
    (hasSum_leafProb_eq_one μ).summable fun ℓ z hz ↦ ?_
  have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (leafProb_nonneg μ ℓ), norm_pow]
  exact mul_le_of_le_one_right (leafProb_nonneg μ ℓ) (pow_le_one₀ (norm_nonneg z) hz_norm)

/-- On the closed unit disk `Metric.closedBall 0 1`, `invBranchFn μ (complexLeafGenFun μ z) = z`. -/
theorem invBranchFn_complexLeafGenFun (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    invBranchFn μ (complexLeafGenFun μ z) = z := by
  have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hfz_norm := norm_complexLeafGenFun_le_one μ hz_norm
  have hsum_pgf : Summable (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * complexLeafGenFun μ z ^ k) :=
    (hasSum_complexPgf_of_summable_norm (summable_norm_pow_of_norm_le_one μ hfz_norm)).summable
  have hpgf_eq : complexPgf μ (complexLeafGenFun μ z) =
      ((offspringProb μ 0 : ℝ) : ℂ) +
        ∑' j : ℕ, ((offspringProb μ (j + 1) : ℝ) : ℂ) * complexLeafGenFun μ z ^ (j + 1) := by
    rw [complexPgf_def, hsum_pgf.tsum_eq_zero_add]; simp [offspringProb_def]
  have hfeq := complexLeafGenFun_eq μ hp0 hz_norm
  have hp0' : (μ.real {0} : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simpa [offspringProb_def] using hp0.ne')
  rw [invBranchFn_def, hpgf_eq]
  have hnum : complexLeafGenFun μ z - (((offspringProb μ 0 : ℝ) : ℂ) +
      ∑' j : ℕ, ((offspringProb μ (j + 1) : ℝ) : ℂ) * complexLeafGenFun μ z ^ (j + 1)) +
      (μ.real {0} : ℂ) = (μ.real {0} : ℂ) * z := by
    rw [← offspringProb_def]; linear_combination hfeq
  rw [hnum, mul_div_cancel_left₀ z hp0']

/-- On the punctured closed unit disk `Metric.closedBall 0 1 \ {1}`, `complexLeafGenFun μ z ≠ 1`. -/
theorem complexLeafGenFun_ne_one_of_mem_closedBall_ne_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hz1 : z ≠ 1) :
    complexLeafGenFun μ z ≠ 1 := by
  intro hfz1
  have hp0' : 0 < μ.real {0} := by simpa [offspringProb_def] using hp0
  apply hz1
  calc z = invBranchFn μ (complexLeafGenFun μ z) := (invBranchFn_complexLeafGenFun μ hp0 hz).symm
    _ = invBranchFn μ 1 := by rw [hfz1]
    _ = 1 := invBranchFn_one hp0'

/-! ### Principal Square-Root Powers and Upper Cut Boundary Limit -/

/-- For `1 - z ∈ Complex.slitPlane` and `n : ℕ`, `slitSqrt z ^ n = (1 - z) ^ ((n : ℂ) / 2)`. -/
theorem slitSqrt_pow_nat (z : ℂ) (hz : 1 - z ∈ Complex.slitPlane) (n : ℕ) :
    slitSqrt z ^ n = (1 - z) ^ ((n : ℂ) / 2) := by
  have h0 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz
  rw [slitSqrt_def, Complex.cpow_def_of_ne_zero h0, Complex.cpow_def_of_ne_zero h0,
    ← Complex.exp_nat_mul]
  congr 1; ring

/-- Boundary limit of `slitSqrt` approaching `[1, ∞)` from the upper half-plane: for `1 ≤ x`,
`(1 - (x + i y))^{1/2} → -i √(x - 1)` as `y → 0⁺`. -/
theorem tendsto_slitSqrt_above_cut {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (fun y : ℝ ↦ slitSqrt ((x : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (-Complex.I * (Real.sqrt (x - 1) : ℂ))) := by
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · have hnorm_lim : Tendsto (fun y : ℝ ↦ Real.sqrt |y|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_abs.sqrt.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
    have hnorm_eq : (fun y : ℝ ↦ ‖slitSqrt ((1 : ℂ) + (y : ℂ) * Complex.I)‖) =
        fun y : ℝ ↦ Real.sqrt |y| := funext fun y ↦ by
      rw [norm_slitSqrt, show (1 : ℂ) - ((1 : ℂ) + (y : ℂ) * Complex.I) =
          -((y : ℂ) * Complex.I) by ring, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_eq_abs]
    simpa using tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm_eq ▸ hnorm_lim)
  · let ξ : ℝ → ℂ := fun y ↦ 1 - ((x : ℂ) + (y : ℂ) * Complex.I)
    have hξ_re (y : ℝ) : (ξ y).re = 1 - x := by simp [ξ]
    have hξ_im (y : ℝ) : (ξ y).im = -y := by simp [ξ]
    have hξ_ne (y : ℝ) : ξ y ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; rw [hξ_re, Complex.zero_re] at hre; linarith
    have hξ_tend : Tendsto ξ (𝓝[>] 0) (𝓝 ((1 - x : ℝ) : ℂ)) := by
      have hc : Continuous ξ :=
        continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      simpa [ξ] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hnorm_lim : Tendsto (fun y : ℝ ↦ ‖ξ y‖) (𝓝[>] 0) (𝓝 (x - 1)) := by
      have h1 : ‖((1 - x : ℝ) : ℂ)‖ = x - 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
      exact h1 ▸ hξ_tend.norm
    have harg_ev : (fun y : ℝ ↦ Complex.arg (ξ y)) =ᶠ[𝓝[>] 0]
        fun y : ℝ ↦ Real.arcsin (y / ‖ξ y‖) - Real.pi :=
      eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ by
        simpa [hξ_im] using Complex.arg_of_re_neg_of_im_neg (x := ξ y)
          (by rw [hξ_re]; linarith) (by rw [hξ_im]; linarith)
    have harg_tend : Tendsto (fun y : ℝ ↦ Complex.arg (ξ y)) (𝓝[>] 0) (𝓝 (-Real.pi)) := by
      refine Tendsto.congr' harg_ev.symm ?_
      have hid : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) :=
        continuousAt_id.mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun y : ℝ ↦ y / ‖ξ y‖) (𝓝[>] 0) (𝓝 0) := by
        have h := hid.div hnorm_lim (by linarith)
        rw [zero_div] at h
        exact h
      simpa [Real.arcsin_zero] using
        (Real.continuous_arcsin.continuousAt.tendsto.comp hdiv).sub tendsto_const_nhds
    have hlog_tend : Tendsto (fun y : ℝ ↦ Real.log ‖ξ y‖) (𝓝[>] 0) (𝓝 (Real.log (x - 1))) :=
      (Real.continuousAt_log (by linarith)).tendsto.comp hnorm_lim
    have hpow_eq (y : ℝ) : slitSqrt ((x : ℂ) + (y : ℂ) * Complex.I) =
        Complex.exp (((Real.log ‖ξ y‖ : ℂ) + (Complex.arg (ξ y) : ℂ) * Complex.I) *
          (1 / 2 : ℂ)) := by
      rw [slitSqrt_def]; change (ξ y) ^ (1 / 2 : ℂ) = _
      rw [Complex.cpow_def_of_ne_zero (hξ_ne y), Complex.log]
    have hlim_eq : Complex.exp
        (((Real.log (x - 1) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) * (1 / 2 : ℂ)) =
        -Complex.I * (Real.sqrt (x - 1) : ℂ) := by
      have hsplit : (((Real.log (x - 1) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) *
          (1 / 2 : ℂ)) =
          ((Real.log (x - 1) / 2 : ℝ) : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hsqrt : Real.exp (Real.log (x - 1) / 2) = Real.sqrt (x - 1) := by
        rw [div_eq_mul_inv, ← one_div, ← Real.rpow_def_of_pos (by linarith), ← Real.sqrt_eq_rpow]
      rw [hsplit, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, hsqrt]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
    simpa only [← hpow_eq, hlim_eq, Function.comp_def] using
      Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_tend).add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp harg_tend).mul
            (tendsto_const_nhds (x := Complex.I)))).mul
          (tendsto_const_nhds (x := (1 / 2 : ℂ))))

/-! ### Geometric and Analytic Gluing Helpers -/

private lemma norm_mul_slitSqrt_lt {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) {z : ℂ}
    (hz : dist z 1 < (δ / γ) ^ 2) :
    ‖(γ : ℂ) * slitSqrt z‖ < δ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le, norm_slitSqrt]
  have hlt : ‖1 - z‖ < (δ / γ) ^ 2 := by rw [norm_sub_rev, ← dist_eq_norm]; exact hz
  calc γ * Real.sqrt ‖1 - z‖ < γ * Real.sqrt ((δ / γ) ^ 2) :=
        mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (norm_nonneg _) hlt) hγ
    _ = δ := by rw [Real.sqrt_sq (div_pos hδ hγ).le, mul_div_cancel₀ _ hγ.ne']

private lemma exists_ball_gt_one_subset_open {O : Set ℂ} (hO : IsOpen O)
    (hsub : Metric.closedBall (0 : ℂ) 1 ⊆ O) :
    ∃ ρ : ℝ, 1 < ρ ∧ Metric.ball (0 : ℂ) ρ ⊆ O := by
  let S : Set ℂ := Metric.closedBall (0 : ℂ) 2 \ O
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · refine ⟨2, by norm_num, fun z hz ↦ ?_⟩; by_contra hzO
    have hz_S : z ∈ S := ⟨Metric.closedBall_subset_closedBall (le_refl 2)
      (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le), hzO⟩
    rw [hS_emp] at hz_S; exact hz_S
  · obtain ⟨w₀, hw₀_S, hw₀_min⟩ :=
      ((isCompact_closedBall (0 : ℂ) 2).diff hO).exists_isMinOn hS_ne continuous_norm.continuousOn
    have hw₀_gt : 1 < ‖w₀‖ := by
      by_contra hle; push Not at hle
      exact hw₀_S.2 (hsub (by simpa [Metric.mem_closedBall, dist_zero_right] using hle))
    refine ⟨min 2 ‖w₀‖, lt_min (by norm_num) hw₀_gt, fun z hz ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hz; by_contra hzO
    exact (hw₀_min ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1.le,
      hzO⟩).not_gt hz.2

private lemma exists_inter_ball_zero_one_nonempty {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) 1)
    (hne : (Metric.ball z₁ r₁ ∩ Metric.ball z₂ r₂).Nonempty) :
    (Metric.ball z₁ r₁ ∩ Metric.ball z₂ r₂ ∩ Metric.ball (0 : ℂ) 1).Nonempty := by
  obtain ⟨u, hu₁, hu₂⟩ := hne
  rcases lt_or_ge ‖u‖ 1 with hu_lt | hu_ge
  · exact ⟨u, ⟨hu₁, hu₂⟩, by simpa [Metric.mem_ball, dist_zero_right] using hu_lt⟩
  · have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu_ge
    let p : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ) * u
    have hp_norm : ‖p‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']
    have hp_le (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : dist p z ≤ dist u z := by
      have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hup : u = ((‖u‖ : ℝ) : ℂ) * p := by
        dsimp [p]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hu_pos.ne',
          Complex.ofReal_one, one_mul]
      have hp_sq : p.re ^ 2 + p.im ^ 2 = 1 := by
        have h := Complex.normSq_apply p; rw [← Complex.sq_norm, hp_norm, one_pow] at h; nlinarith
      have hz_sq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have h := Complex.normSq_apply z; rw [← Complex.sq_norm] at h; nlinarith [norm_nonneg z]
      have hre_sq (w : ℂ) : dist w z ^ 2 = (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 := by
        rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hdu := hre_sq u
      conv_rhs at hdu => rw [hup]; simp
      have hprod : 0 ≤ (‖u‖ - 1) * ((‖u‖ + 1) * (p.re ^ 2 + p.im ^ 2) -
          2 * (p.re * z.re + p.im * z.im)) :=
        mul_nonneg (sub_nonneg.mpr hu_ge)
          (by nlinarith [sq_nonneg (p.re - z.re), sq_nonneg (p.im - z.im)])
      have hfact : ((‖u‖ * p.re - z.re) ^ 2 + (‖u‖ * p.im - z.im) ^ 2) -
          ((p.re - z.re) ^ 2 + (p.im - z.im) ^ 2) =
          (‖u‖ - 1) * ((‖u‖ + 1) * (p.re ^ 2 + p.im ^ 2) -
            2 * (p.re * z.re + p.im * z.im)) := by ring
      exact le_of_sq_le_sq (by rw [hre_sq p, hdu]; linarith) dist_nonneg
    have hp₁ : dist p z₁ < r₁ := (hp_le z₁ hz₁).trans_lt (Metric.mem_ball.mp hu₁)
    have hp₂ : dist p z₂ < r₂ := (hp_le z₂ hz₂).trans_lt (Metric.mem_ball.mp hu₂)
    let ε : ℝ := min (1 / 2) (min (r₁ - dist p z₁) (r₂ - dist p z₂) / 2)
    have hε_pos : 0 < ε :=
      lt_min (by norm_num) (half_pos (lt_min (sub_pos.mpr hp₁) (sub_pos.mpr hp₂)))
    have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let q : ℂ := ((1 - ε : ℝ) : ℂ) * p
    have hqp : dist q p = ε := by
      rw [dist_eq_norm, show q - p = ((-ε : ℝ) : ℂ) * p by simp [q]; ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos, hp_norm, mul_one]
    have hq_norm : ‖q‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hp_norm, mul_one]
      linarith
    have hq_ball (z : ℂ) (r : ℝ) (hε : ε ≤ (r - dist p z) / 2) (hpz : dist p z < r) :
        q ∈ Metric.ball z r := by
      rw [Metric.mem_ball]; linarith [dist_triangle q p z, hqp]
    exact ⟨q, ⟨hq_ball z₁ r₁ ((min_le_right _ _).trans
        (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))) hp₁,
      hq_ball z₂ r₂ ((min_le_right _ _).trans
        (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))) hp₂⟩,
      by simpa [Metric.mem_ball, dist_zero_right] using hq_norm⟩

private lemma eqOn_normalForm_near_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] {β : ℝ} (hp0 : 0 < offspringProb μ 0)
    {r_w δ₁ γ : ℝ} (hr_w : 1 < r_w) (hδ₁ : 0 < δ₁) (hγ_pos : 0 < γ)
    {g GInv : ℂ → ℂ} {V_u : Set ℂ}
    (hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) r_w))
    (hg_sq : ∀ w ∈ Metric.ball (0 : ℂ) r_w, g w ^ 2 = (γ : ℂ) ^ 2 * (1 - invBranchFn μ w))
    (hg1 : g 1 = 0) (hg_d1 : deriv g 1 = -1)
    (hGInv_an : AnalyticOnNhd ℂ GInv V_u)
    (hGInv_left : ∀ w ∈ Metric.ball (0 : ℂ) r_w, GInv (g w) = w)
    (hGInv_mem : ∀ u ∈ V_u, GInv u ∈ Metric.ball (0 : ℂ) r_w ∧ g (GInv u) = u)
    (hV_sub : Metric.ball (0 : ℂ) δ₁ ⊆ V_u)
    (hGInv_ball : ∀ u ∈ Metric.ball (0 : ℂ) δ₁, GInv u ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹)) :
    let r₁ : ℝ := min (1 / 2) ((δ₁ / γ) ^ 2)
    let U₀ : Set ℂ := Metric.ball (1 : ℂ) r₁ \ {z : ℂ | 1 ≤ z.re ∧ z.im = 0}
    let F_near : ℂ → ℂ := fun z ↦ GInv ((γ : ℂ) * slitSqrt z)
    0 < r₁ ∧ AnalyticOnNhd ℂ F_near U₀ ∧
      (∀ z ∈ U₀, F_near z ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹) ∧ invBranchFn μ (F_near z) = z) ∧
      (∀ z ∈ Metric.ball (1 : ℂ) r₁ ∩ Metric.ball (0 : ℂ) 1,
        F_near z = complexLeafGenFun μ z) := by
  intro r₁ U₀ F_near
  have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (sq_pos_of_pos (div_pos hδ₁ hγ_pos))
  have hball_u (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) r₁) :
      (γ : ℂ) * slitSqrt z ∈ Metric.ball (0 : ℂ) δ₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_mul_slitSqrt_lt hγ_pos hδ₁ (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hF_an : AnalyticOnNhd ℂ F_near U₀ := fun z hz ↦
    (hGInv_an _ (hV_sub (hball_u z hz.1))).comp_of_eq
      (analyticAt_const.mul (analyticOnNhd_slitSqrt z (one_sub_mem_slitPlane_iff.mpr hz.2))) rfl
  have hF_inv : ∀ z ∈ U₀,
      F_near z ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹) ∧ invBranchFn μ (F_near z) = z := by
    intro z hz
    obtain ⟨hmem_rw, hginv⟩ := hGInv_mem _ (hV_sub (hball_u z hz.1))
    refine ⟨hGInv_ball _ (hball_u z hz.1), ?_⟩
    have hsq := hg_sq (F_near z) hmem_rw
    rw [hginv, mul_pow, slitSqrt_sq] at hsq
    have h1eq := mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hγ_pos.ne')) hsq.symm
    linear_combination -h1eq
  have hW_eq : ∀ z ∈ Metric.ball (1 : ℂ) r₁ ∩ Metric.ball (0 : ℂ) 1,
      F_near z = complexLeafGenFun μ z := by
    let W : Set ℂ := Metric.ball (1 : ℂ) r₁ ∩ Metric.ball (0 : ℂ) 1
    have hW_sub : W ⊆ U₀ := fun z hz ↦ ⟨hz.1, fun ⟨hre, _⟩ ↦ by
      have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      linarith [Complex.re_le_norm z]⟩
    have hfz_rw (z : ℂ) (hz : z ∈ W) : complexLeafGenFun μ z ∈ Metric.ball (0 : ℂ) r_w := by
      have hnorm := norm_complexLeafGenFun_le_one μ
        (by simpa [Metric.mem_ball, dist_zero_right] using hz.2 : ‖z‖ < 1).le
      rw [Metric.mem_ball, dist_zero_right]; exact hnorm.trans_lt hr_w
    have hgf_an : AnalyticOnNhd ℂ (fun z ↦ g (complexLeafGenFun μ z)) W := fun z hz ↦
      (hg_an _ (hfz_rw z hz)).comp (analyticAt_complexLeafGenFun μ
        (by simpa [Metric.mem_ball, dist_zero_right] using hz.2))
    have hγs_an : AnalyticOnNhd ℂ (fun z ↦ (γ : ℂ) * slitSqrt z) W := fun z hz ↦
      analyticAt_const.mul
        (analyticOnNhd_slitSqrt z (one_sub_mem_slitPlane_iff.mpr (hW_sub hz).2))
    let x : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ)
    have hx_mem (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) r₁) : x t ∈ W := by
      have : r₁ ≤ 1 / 2 := min_le_left _ _
      have ht1 : ‖x t‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
      have hx1 : dist (x t) 1 < r₁ := by
        rw [dist_eq_norm, show x t - 1 = ((-t : ℝ) : ℂ) by simp [x], Complex.norm_real,
          Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]
        exact ht.2
      exact ⟨hx1, by simpa [Metric.mem_ball, dist_zero_right] using ht1⟩
    have hx_Ioo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) r₁ := Ioo_mem_nhdsGT hr₁_pos
    have hx_tend : Tendsto x (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous x := Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
      simpa [x] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hfx_tend : Tendsto (fun t ↦ complexLeafGenFun μ (x t)) (𝓝[>] 0) (𝓝 1) := by
      have hcont := continuousOn_complexLeafGenFun_closedBall μ (1 : ℂ)
        (by simp [Metric.mem_closedBall])
      rw [← complexLeafGenFun_one μ]
      exact hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hx_tend, hx_Ioo.mono fun t ht ↦ Metric.ball_subset_closedBall (hx_mem t ht).2⟩)
    have hfx_ne1 (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) r₁) : complexLeafGenFun μ (x t) ≠ 1 :=
      complexLeafGenFun_ne_one_of_mem_closedBall_ne_one μ hp0
        (Metric.ball_subset_closedBall (hx_mem t ht).2) fun hxt1 ↦ by
          have hre := congrArg Complex.re hxt1
          simp only [x, Complex.ofReal_re, Complex.one_re] at hre; linarith [ht.1]
    have hfx_im (t : ℝ) : (complexLeafGenFun μ (x t)).im = 0 := by
      rw [complexLeafGenFun_def, show (∑' ℓ : ℕ, ((leafProb μ ℓ : ℝ) : ℂ) * x t ^ ℓ) =
        ((∑' ℓ : ℕ, leafProb μ ℓ * (1 - t) ^ ℓ : ℝ) : ℂ) from by
          rw [Complex.ofReal_tsum]; exact tsum_congr fun ℓ ↦ by simp [x]]
      exact Complex.ofReal_im _
    have hfx_re_lt (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) r₁) : (complexLeafGenFun μ (x t)).re < 1 :=
      lt_of_le_of_ne ((Complex.re_le_norm _).trans (norm_complexLeafGenFun_le_one μ
        (by simpa [Metric.mem_ball, dist_zero_right] using (hx_mem t ht).2 : ‖x t‖ < 1).le))
        fun hre1 ↦ hfx_ne1 t ht (Complex.ext hre1 (hfx_im t))
    have hg_has : HasDerivAt g (-1) 1 := by
      have h1_rw : (1 : ℂ) ∈ Metric.ball (0 : ℂ) r_w := by
        rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hr_w
      simpa [hg_d1] using (hg_an 1 h1_rw).differentiableAt.hasDerivAt
    have hquot_tend : Tendsto
        (fun t ↦ g (complexLeafGenFun μ (x t)) / (1 - complexLeafGenFun μ (x t)))
        (𝓝[>] 0) (𝓝 1) := by
      have hfx_ne : Tendsto (fun t ↦ complexLeafGenFun μ (x t)) (𝓝[>] 0) (𝓝[{1}ᶜ] 1) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hfx_tend, hx_Ioo.mono fun t ht ↦ Set.mem_compl_singleton_iff.mpr (hfx_ne1 t ht)⟩
      have hneg := ((hasDerivAt_iff_tendsto_slope.mp hg_has).comp hfx_ne).neg
      rw [neg_neg] at hneg
      exact hneg.congr fun t ↦ by
        simp only [Function.comp_apply, slope_def_field, hg1, sub_zero, ← div_neg, neg_sub]
    obtain ⟨t₀, ht₀_pos, ht₀_mem⟩ :=
      (((Complex.continuous_re.continuousAt.tendsto.comp hquot_tend).eventually
        (Ioi_mem_nhds zero_lt_one)).and hx_Ioo).exists
    have hgf_re_pos : 0 < (g (complexLeafGenFun μ (x t₀))).re := by
      have h1m_eq : 1 - complexLeafGenFun μ (x t₀) =
          ((1 - (complexLeafGenFun μ (x t₀)).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [hfx_im t₀])
      have hmul : g (complexLeafGenFun μ (x t₀)) =
          ((1 - (complexLeafGenFun μ (x t₀)).re : ℝ) : ℂ) *
            (g (complexLeafGenFun μ (x t₀)) / (1 - complexLeafGenFun μ (x t₀))) := by
        rw [← h1m_eq, mul_div_cancel₀ _ (sub_ne_zero.mpr (hfx_ne1 t₀ ht₀_mem).symm)]
      rw [hmul, Complex.re_ofReal_mul]
      exact mul_pos (sub_pos.mpr (hfx_re_lt t₀ ht₀_mem)) ht₀_pos
    have hslit_re_pos : 0 < ((γ : ℂ) * slitSqrt (x t₀)).re := by
      rw [Complex.re_ofReal_mul, slitSqrt_def, show 1 - x t₀ = ((t₀ : ℝ) : ℂ) by simp [x],
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow ht₀_mem.1.le, Complex.ofReal_re]
      exact mul_pos hγ_pos (Real.rpow_pos_of_pos ht₀_mem.1 _)
    have hsum_ne0 : g (complexLeafGenFun μ (x t₀)) + (γ : ℂ) * slitSqrt (x t₀) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; rw [Complex.add_re, Complex.zero_re] at hre; linarith
    have hev_eq : (fun z ↦ g (complexLeafGenFun μ z)) =ᶠ[𝓝 (x t₀)]
        fun z ↦ (γ : ℂ) * slitSqrt z := by
      have hsum_cont := ((hgf_an (x t₀) (hx_mem t₀ ht₀_mem)).add
        (hγs_an (x t₀) (hx_mem t₀ ht₀_mem))).continuousAt
      filter_upwards [(Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds (hx_mem t₀ ht₀_mem),
        hsum_cont.eventually_ne hsum_ne0] with z hzW hzne
      have hsq : g (complexLeafGenFun μ z) ^ 2 = ((γ : ℂ) * slitSqrt z) ^ 2 := by
        rw [hg_sq _ (hfz_rw z hzW), invBranchFn_complexLeafGenFun μ hp0
          (Metric.ball_subset_closedBall hzW.2), mul_pow, slitSqrt_sq]
      have hmul0 : (g (complexLeafGenFun μ z) - (γ : ℂ) * slitSqrt z) *
          (g (complexLeafGenFun μ z) + (γ : ℂ) * slitSqrt z) = 0 := by linear_combination hsq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hzne)
    have hgf_eqOn := hgf_an.eqOn_of_preconnected_of_eventuallyEq hγs_an
      ((convex_ball (1 : ℂ) r₁).inter (convex_ball 0 1)).isPreconnected
      (hx_mem t₀ ht₀_mem) hev_eq
    intro z hzW
    calc F_near z = GInv ((γ : ℂ) * slitSqrt z) := rfl
      _ = GInv (g (complexLeafGenFun μ z)) := congrArg GInv (hgf_eqOn hzW).symm
      _ = complexLeafGenFun μ z := hGInv_left _ (hfz_rw z hzW)
  exact ⟨hr₁_pos, hF_an, hF_inv, hW_eq⟩

private lemma exists_localInverse_away_from_one (μ : Measure ℕ)
    [hμ : ProbabilityTheory.IsCriticalOffspring μ] {K β : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) (hp0 : 0 < offspringProb μ 0)
    (haper : IsAperiodicBranching μ)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1 \ {1}) :
    ∃ δ' > 0, ∃ inv : ℂ → ℂ,
      Metric.ball z δ' ⊆ {u : ℂ | 1 - u ∈ Complex.slitPlane} ∧
      AnalyticOnNhd ℂ inv (Metric.ball z δ') ∧
      (∀ u ∈ Metric.ball z δ',
        inv u ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹) ∧ invBranchFn μ (inv u) = u) ∧
      (∀ u ∈ Metric.ball z δ' ∩ Metric.closedBall (0 : ℂ) 1, inv u = complexLeafGenFun μ u) := by
  have hmean : ∫ k : ℕ, (k : ℝ) ∂μ = 1 := by
    rw [← ProbabilityTheory.offspringMean_def, hμ.offspringMean_eq_one]
  have hp0' : 0 < μ.real {0} := by simpa [offspringProb_def] using hp0
  have hfz_closed : complexLeafGenFun μ z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_complexLeafGenFun_le_one μ
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1)
  have hfz_ball : complexLeafGenFun μ z ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹) :=
    Metric.closedBall_subset_ball (Real.one_lt_exp_iff.mpr (inv_pos.mpr hTail.pos_scale))
      hfz_closed
  have hd_ne : deriv (invBranchFn μ) (complexLeafGenFun μ z) ≠ 0 :=
    deriv_invBranchFn_ne_zero_of_closedBall_ne_one hTail hmean hp0' haper hfz_closed
      (complexLeafGenFun_ne_one_of_mem_closedBall_ne_one μ hp0 hz.1 hz.2)
  obtain ⟨ρ_z, hρ_z, δ_z, hδ_z, inv_z, hball_sub, hinv_an, hinv_prop⟩ :=
    Complex.exists_localInverse_analyticOnNhd Metric.isOpen_ball hfz_ball
      (analyticOnNhd_invBranchFn hTail) hd_ne
  rw [invBranchFn_complexLeafGenFun μ hp0 hz.1] at hinv_an hinv_prop
  obtain ⟨δ₁, hδ₁, hball_slit⟩ := Metric.isOpen_iff.mp
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)) z
    (one_sub_mem_slitPlane_of_norm_le_one_ne_one hz.1 hz.2)
  obtain ⟨δ₂, hδ₂, hball_f⟩ := Metric.mem_nhdsWithin_iff.mp
    (continuousOn_complexLeafGenFun_closedBall μ z hz.1
      (Metric.ball_mem_nhds (complexLeafGenFun μ z) hρ_z))
  refine ⟨min δ_z (min δ₁ δ₂), lt_min hδ_z (lt_min hδ₁ hδ₂), inv_z,
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hball_slit,
    hinv_an.mono (Metric.ball_subset_ball (min_le_left _ _)), fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hu' := Metric.ball_subset_ball (min_le_left _ _) hu
    exact ⟨hball_sub (hinv_prop u hu').1, (hinv_prop u hu').2.1⟩
  · have hu_z := Metric.ball_subset_ball (min_le_left _ _) hu.1
    have hu_2 := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu.1
    exact ((hinv_prop u hu_z).2.2 (complexLeafGenFun μ u) (hball_f ⟨hu_2, hu.2⟩)
      (invBranchFn_complexLeafGenFun μ hp0 hu.2)).symm

private lemma exists_glued_slitDiskExtension (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] {K β r₁ : ℝ}
    (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ) (hp0 : 0 < offspringProb μ 0)
    (haper : IsAperiodicBranching μ) (hr₁ : 0 < r₁) (F_near : ℂ → ℂ)
    (hFnear_an : AnalyticOnNhd ℂ F_near (Metric.ball (1 : ℂ) r₁ \ {z | 1 ≤ z.re ∧ z.im = 0}))
    (hFnear_inv : ∀ z ∈ Metric.ball (1 : ℂ) r₁ \ {z | 1 ≤ z.re ∧ z.im = 0},
      F_near z ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹) ∧ invBranchFn μ (F_near z) = z)
    (hFnear_eq : ∀ z ∈ Metric.ball (1 : ℂ) r₁ ∩ Metric.ball (0 : ℂ) 1,
      F_near z = complexLeafGenFun μ z) :
    ∃ (ρ : ℝ) (F : ℂ → ℂ),
      1 < ρ ∧
      AnalyticOnNhd ℂ F (slitDisk ρ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, F z = complexLeafGenFun μ z) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1 \ {1}, F z = complexLeafGenFun μ z) ∧
      (∀ z ∈ slitDisk ρ,
        F z ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹) ∧ invBranchFn μ (F z) = z) ∧
      (∀ z ∈ Metric.ball (1 : ℂ) r₁ ∩ slitDisk ρ, F z = F_near z) := by
  classical
  let U₀ : Set ℂ := Metric.ball (1 : ℂ) r₁ \ {z : ℂ | 1 ≤ z.re ∧ z.im = 0}
  let K_set : Set ℂ := Metric.closedBall (0 : ℂ) 1 \ Metric.ball (1 : ℂ) (r₁ / 2)
  have hK_sub : K_set ⊆ Metric.closedBall (0 : ℂ) 1 \ {1} := fun z hz ↦
    ⟨hz.1, fun hz1 ↦ by subst hz1; exact hz.2 (Metric.mem_ball_self (half_pos hr₁))⟩
  choose δ' hδ'_pos inv hinv_slit hinv_an hinv_prop hinv_eq using
    fun z : ↥K_set ↦ exists_localInverse_away_from_one μ hTail hp0 haper (hK_sub z.2)
  obtain ⟨s, hs_cov⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).diff Metric.isOpen_ball).elim_finite_subcover
      (fun z : ↥K_set ↦ Metric.ball z.1 (δ' z)) (fun _ ↦ Metric.isOpen_ball)
      fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hδ'_pos ⟨z, hz⟩)⟩
  let O : Set ℂ := Metric.ball (1 : ℂ) r₁ ∪ ⋃ z ∈ s, Metric.ball z.1 (δ' z)
  have hO_open : IsOpen O := Metric.isOpen_ball.union (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hO_sub : Metric.closedBall (0 : ℂ) 1 ⊆ O := fun z hz ↦ by
    by_cases hz_ball : z ∈ Metric.ball (1 : ℂ) (r₁ / 2)
    · exact Or.inl (Metric.ball_subset_ball (half_le_self hr₁.le) hz_ball)
    · exact Or.inr (hs_cov ⟨hz, hz_ball⟩)
  obtain ⟨ρ, hρ_gt, hρ_sub⟩ := exists_ball_gt_one_subset_open hO_open hO_sub
  have hU₀_open : IsOpen U₀ := Metric.isOpen_ball.sdiff
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const))
  have h1_closed : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp [Metric.mem_closedBall]
  have hoverlap_near (z : ↥K_set) (w : ℂ) (hw : w ∈ U₀ ∩ Metric.ball z.1 (δ' z)) :
      F_near w = inv z w := by
    obtain ⟨u₀, ⟨hu₀_1, hu₀_z⟩, hu₀_ball⟩ := exists_inter_ball_zero_one_nonempty
      h1_closed (hK_sub z.2).1 ⟨w, hw.1.1, hw.2⟩
    let D : Set ℂ := Metric.ball (1 : ℂ) r₁ ∩ Metric.ball z.1 (δ' z)
    have hD_sub : D ⊆ U₀ := fun u hu ↦ ⟨hu.1, one_sub_mem_slitPlane_iff.mp (hinv_slit z hu.2)⟩
    have hev : F_near =ᶠ[𝓝 u₀] inv z := by
      filter_upwards [((Metric.isOpen_ball.inter Metric.isOpen_ball).inter
        Metric.isOpen_ball).mem_nhds ⟨⟨hu₀_1, hu₀_z⟩, hu₀_ball⟩] with u hu
      rw [hFnear_eq u ⟨hu.1.1, hu.2⟩, hinv_eq z u ⟨hu.1.2, Metric.ball_subset_closedBall hu.2⟩]
    exact (hFnear_an.mono hD_sub).eqOn_of_preconnected_of_eventuallyEq
      ((hinv_an z).mono Set.inter_subset_right)
      ((convex_ball (1 : ℂ) r₁).inter (convex_ball z.1 (δ' z))).isPreconnected
      ⟨hu₀_1, hu₀_z⟩ hev ⟨hw.1.1, hw.2⟩
  have hoverlap_away (z₁ z₂ : ↥K_set) (w : ℂ)
      (hw : w ∈ Metric.ball z₁.1 (δ' z₁) ∩ Metric.ball z₂.1 (δ' z₂)) : inv z₁ w = inv z₂ w := by
    obtain ⟨u₀, ⟨hu₀_1, hu₀_2⟩, hu₀_ball⟩ := exists_inter_ball_zero_one_nonempty
      (hK_sub z₁.2).1 (hK_sub z₂.2).1 ⟨w, hw.1, hw.2⟩
    have hev : inv z₁ =ᶠ[𝓝 u₀] inv z₂ := by
      filter_upwards [((Metric.isOpen_ball.inter Metric.isOpen_ball).inter
        Metric.isOpen_ball).mem_nhds ⟨⟨hu₀_1, hu₀_2⟩, hu₀_ball⟩] with u hu
      rw [hinv_eq z₁ u ⟨hu.1.1, Metric.ball_subset_closedBall hu.2⟩,
        hinv_eq z₂ u ⟨hu.1.2, Metric.ball_subset_closedBall hu.2⟩]
    exact ((hinv_an z₁).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hinv_an z₂).mono Set.inter_subset_right)
      ((convex_ball z₁.1 (δ' z₁)).inter (convex_ball z₂.1 (δ' z₂))).isPreconnected
      ⟨hu₀_1, hu₀_2⟩ hev hw
  let F : ℂ → ℂ := fun w ↦
    if w ∈ U₀ then F_near w
    else if hmem : ∃ z ∈ s, w ∈ Metric.ball z.1 (δ' z) then inv hmem.choose w else 0
  have hF_on_U₀ (w : ℂ) (hw : w ∈ U₀) : F w = F_near w := by simp [F, hw]
  have hF_on_ball (z : ↥K_set) (hz : z ∈ s) (w : ℂ) (hw : w ∈ Metric.ball z.1 (δ' z)) :
      F w = inv z w := by
    by_cases hwU₀ : w ∈ U₀
    · rw [hF_on_U₀ w hwU₀, hoverlap_near z w ⟨hwU₀, hw⟩]
    · have hmem : ∃ z' ∈ s, w ∈ Metric.ball z'.1 (δ' z') := ⟨z, hz, hw⟩
      dsimp only [F]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwU₀]
      split_ifs
      exact hoverlap_away hmem.choose z w ⟨hmem.choose_spec.2, hw⟩
  have hslit_cov (w : ℂ) (hw : w ∈ slitDisk ρ) :
      w ∈ U₀ ∨ ∃ z ∈ s, w ∈ Metric.ball z.1 (δ' z) := by
    have hw_ball : w ∈ Metric.ball (0 : ℂ) ρ := by
      simpa [Metric.mem_ball, dist_zero_right] using (mem_slitDisk_iff.mp hw).1
    rcases hρ_sub hw_ball with hw1 | hwu
    · exact Or.inl ⟨hw1, (mem_slitDisk_iff.mp hw).2⟩
    · rcases Set.mem_iUnion₂.mp hwu with ⟨z, hz, hwz⟩
      exact Or.inr ⟨z, hz, hwz⟩
  have hF_an : AnalyticOnNhd ℂ F (slitDisk ρ) := fun w hw ↦ by
    rcases hslit_cov w hw with hwU₀ | ⟨z, hz, hwz⟩
    · exact (hFnear_an w hwU₀).congr (eventually_of_mem (hU₀_open.mem_nhds hwU₀)
        fun x hx ↦ (hF_on_U₀ x hx).symm)
    · exact (hinv_an z w hwz).congr (eventually_of_mem (Metric.isOpen_ball.mem_nhds hwz)
        fun x hx ↦ (hF_on_ball z hz x hx).symm)
  have hF_ball01 (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) : F w = complexLeafGenFun μ w := by
    rcases hslit_cov w (ball_subset_slitDisk hρ_gt.le hw) with hwU₀ | ⟨z, hz, hwz⟩
    · rw [hF_on_U₀ w hwU₀, hFnear_eq w ⟨hwU₀.1, hw⟩]
    · rw [hF_on_ball z hz w hwz, hinv_eq z w ⟨hwz, Metric.ball_subset_closedBall hw⟩]
  have hF_closed (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1 \ {1}) :
      F w = complexLeafGenFun μ w := by
    have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw.1
    have hw_slit : w ∈ slitDisk ρ := by
      rw [mem_slitDisk_iff]
      exact ⟨hw_norm.trans_lt hρ_gt,
        one_sub_mem_slitPlane_iff.mp (one_sub_mem_slitPlane_of_norm_le_one_ne_one hw.1 hw.2)⟩
    have : (𝓝[Metric.ball (0 : ℂ) 1] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hw.1)
    have hF_lim : Tendsto F (𝓝[Metric.ball (0 : ℂ) 1] w) (𝓝 (F w)) :=
      (hF_an w hw_slit).continuousAt.continuousWithinAt.tendsto
    have hf_lim : Tendsto (complexLeafGenFun μ) (𝓝[Metric.ball (0 : ℂ) 1] w)
        (𝓝 (complexLeafGenFun μ w)) :=
      (continuousOn_complexLeafGenFun_closedBall μ w hw.1).mono_left
        (nhdsWithin_mono w Metric.ball_subset_closedBall)
    exact tendsto_nhds_unique (hF_lim.congr' (eventually_nhdsWithin_of_forall hF_ball01)) hf_lim
  have hF_prop (w : ℂ) (hw : w ∈ slitDisk ρ) :
      F w ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹) ∧ invBranchFn μ (F w) = w := by
    rcases hslit_cov w hw with hwU₀ | ⟨z, hz, hwz⟩
    · rw [hF_on_U₀ w hwU₀]; exact hFnear_inv w hwU₀
    · rw [hF_on_ball z hz w hwz]; exact hinv_prop z w hwz
  exact ⟨ρ, F, hρ_gt, hF_an, hF_ball01, hF_closed, hF_prop,
    fun w hw ↦ hF_on_U₀ w ⟨hw.1, (mem_slitDisk_iff.mp hw.2).2⟩⟩

/-! ### Section 4 Equation `(9)`: Slit-Disk Analytic Extension and Puiseux Expansion -/

/-- Slit-disk analytic continuation and Puiseux expansion of the branching leaf generating
function: under critical offspring mean, `0 < p₀`, exponential tail, and aperiodicity,
`complexLeafGenFun μ` admits an analytic continuation `F` to a slit disk `slitDisk ρ` (`ρ > 1`)
satisfying the inverse-branch equation `invBranchFn μ (F z) = z`, the local Puiseux expansion
`F z = 1 - γ (1 - z)^{1/2} + ∑' s, c s * (1 - z)^{(s + 2) / 2}` near `z = 1`, and the remainder
bound `F z - (1 - γ (1 - z)^{1/2}) = O(|1 - z|)` as `z → 1` within `slitDisk ρ`. -/
theorem eq_9_slitDiskExtension (μ : Measure ℕ) [hμ : ProbabilityTheory.IsCriticalOffspring μ]
    {K β : ℝ} (hTail : HasExpTail (Nat.cast : ℕ → ℝ) K β μ)
    (hp0 : 0 < offspringProb μ 0) (haper : IsAperiodicBranching μ) :
    let γ : ℝ := Real.sqrt (2 * offspringProb μ 0 / offspringVariance μ)
    ∃ (ρ : ℝ) (F : ℂ → ℂ) (r_puiseux : ℝ) (c : ℕ → ℂ),
      1 < ρ ∧
      AnalyticOnNhd ℂ F (slitDisk ρ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, F z = complexLeafGenFun μ z) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1 \ {1}, F z = complexLeafGenFun μ z) ∧
      (∀ z ∈ slitDisk ρ,
        F z ∈ Metric.ball (0 : ℂ) (Real.exp β⁻¹) ∧ invBranchFn μ (F z) = z) ∧
      0 < r_puiseux ∧
      1 + r_puiseux ≤ ρ ∧
      (∀ z ∈ Metric.ball (1 : ℂ) r_puiseux ∩ slitDisk ρ,
        F z = 1 - (γ : ℂ) * slitSqrt z +
          ∑' s : ℕ, c s * (1 - z) ^ (((s + 2 : ℕ) : ℂ) / 2)) ∧
      (∀ z ∈ Metric.ball (1 : ℂ) r_puiseux ∩ slitDisk ρ,
        F z = 1 - (γ : ℂ) * slitSqrt z + ∑' s : ℕ, c s * slitSqrt z ^ (s + 2)) ∧
      (∀ z ∈ Metric.ball (1 : ℂ) r_puiseux ∩ slitDisk ρ,
        Summable (fun s : ℕ ↦ c s * (1 - z) ^ (((s + 2 : ℕ) : ℂ) / 2))) ∧
      (fun z ↦ F z - (1 - (γ : ℂ) * slitSqrt z)) =O[𝓝[slitDisk ρ] 1] (fun z ↦ 1 - z) := by
  intro γ
  have hmean : ∫ k : ℕ, (k : ℝ) ∂μ = 1 := by
    rw [← ProbabilityTheory.offspringMean_def, hμ.offspringMean_eq_one]
  have hp0' : 0 < μ.real {0} := by simpa [offspringProb_def] using hp0
  obtain ⟨r_w, g, GInv, V_u, hr_w, hg_an, hg_sq, hg1, hg_d1, hV_open, hV_eq, hGInv_an,
      hGInv_left, hGInv_mem, hGInv0, hGInv_d0⟩ :=
    exists_normalForm_disk hTail hmean hp0' haper
  have hg_sq' (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r_w) :
      g w ^ 2 = (γ : ℂ) ^ 2 * (1 - invBranchFn μ w) := by
    simpa [γ, offspringProb_def, offspringVariance_def] using hg_sq w hw
  have hσ_pos : 0 < offspringVariance μ := by
    rw [offspringVariance_def]; exact branchingVariance_pos_of_expTail hTail hp0'
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hp0) hσ_pos)
  have h0_Vu : (0 : ℂ) ∈ V_u := by
    rw [hV_eq]; exact ⟨1, by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hr_w, hg1⟩
  have hR_exp : (1 : ℝ) < Real.exp β⁻¹ :=
    Real.one_lt_exp_iff.mpr (inv_pos.mpr hTail.pos_scale)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp
    (hGInv_an.continuousOn.isOpen_inter_preimage hV_open Metric.isOpen_ball) 0 ⟨h0_Vu, by
      rw [Set.mem_preimage, hGInv0, Metric.mem_ball, dist_zero_right, norm_one]; exact hR_exp⟩
  obtain ⟨p, r_p, hp⟩ := hGInv_an 0 h0_Vu
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < r_p := by
    rcases eq_or_ne r_p ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, by simp⟩
    · refine ⟨r_p.toReal / 2, half_pos (ENNReal.toReal_pos hp.r_pos.ne' htop), ?_⟩
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal htop, ENNReal.ofReal_ofNat]
      exact ENNReal.half_lt_self hp.r_pos.ne' htop
  let δ₁ : ℝ := min δ₀ r₀
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos hr₀_pos
  have hδ₁_rp : ENNReal.ofReal δ₁ < r_p :=
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt hr₀_lt
  obtain ⟨hr₁_pos, hFnear_an, hFnear_inv, hFnear_eq⟩ := eqOn_normalForm_near_one μ hp0 hr_w hδ₁_pos
    hγ_pos hg_an hg_sq' hg1 hg_d1 hGInv_an hGInv_left hGInv_mem
    ((Metric.ball_subset_ball (min_le_left _ _)).trans (hδ₀_sub.trans Set.inter_subset_left))
    fun u hu ↦ (hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hu)).2
  let r₁ : ℝ := min (1 / 2) ((δ₁ / γ) ^ 2)
  obtain ⟨ρ, F, hρ_gt, hF_an, hF_ball, hF_closed, hF_prop, hF_near⟩ :=
    exists_glued_slitDiskExtension μ hTail hp0 haper hr₁_pos _ hFnear_an hFnear_inv hFnear_eq
  let r_puiseux : ℝ := min r₁ ((ρ - 1) / 2)
  have hr_p_pos : 0 < r_puiseux := lt_min hr₁_pos (half_pos (sub_pos.mpr hρ_gt))
  have hr_p_add : 1 + r_puiseux ≤ ρ := by linarith [min_le_right r₁ ((ρ - 1) / 2)]
  let a : ℕ → ℂ := fun n ↦ p n (fun _ ↦ 1)
  let c : ℕ → ℂ := fun s ↦ a (s + 2) * (γ : ℂ) ^ (s + 2)
  have ha_fac (n : ℕ) : (n ! : ℂ) * a n = iteratedDeriv n GInv 0 := by
    have h1 := hp.factorial_smul 1 n
    rw [← iteratedDeriv_eq_iteratedFDeriv] at h1; simpa [a, nsmul_eq_mul] using h1
  have ha0 : a 0 = 1 := by simpa [hGInv0] using ha_fac 0
  have ha1 : a 1 = -1 := by simpa [iteratedDeriv_one, hGInv_d0] using ha_fac 1
  have hp_term (y : ℂ) (n : ℕ) : p n (fun _ ↦ y) = a n * y ^ n := by simp [a]; ring
  have hpuiseux_slitSqrt (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) r_puiseux ∩ slitDisk ρ) :
      Summable (fun s : ℕ ↦ c s * slitSqrt z ^ (s + 2)) ∧
      F z = 1 - (γ : ℂ) * slitSqrt z + ∑' s : ℕ, c s * slitSqrt z ^ (s + 2) := by
    have hz_r1 : z ∈ Metric.ball (1 : ℂ) r₁ := Metric.ball_subset_ball (min_le_left _ _) hz.1
    let u : ℂ := (γ : ℂ) * slitSqrt z
    have hu_eb : u ∈ Metric.eball (0 : ℂ) r_p := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ((ENNReal.ofReal_lt_ofReal_iff hδ₁_pos).mpr
        (norm_mul_slitSqrt_lt hγ_pos hδ₁_pos (Metric.ball_subset_ball
          (min_le_right _ _) hz_r1))).trans hδ₁_rp
    have hsum_p := hp.hasSum hu_eb
    rw [zero_add] at hsum_p
    have hsum_a : HasSum (fun n : ℕ ↦ a n * u ^ n) (GInv u) :=
      hsum_p.congr_fun fun n ↦ (hp_term u n).symm
    have hterm_c (s : ℕ) : a (s + 2) * u ^ (s + 2) = c s * slitSqrt z ^ (s + 2) := by
      dsimp [c, u]; rw [mul_pow]; ring
    have hsplit := hsum_a.summable.sum_add_tsum_nat_add 2
    rw [hsum_a.tsum_eq] at hsplit
    have hhead : ∑ i ∈ Finset.range 2, a i * u ^ i = 1 - u := by
      simp [Finset.sum_range_succ, ha0, ha1]; ring
    refine ⟨((summable_nat_add_iff 2).mpr hsum_a.summable).congr hterm_c, ?_⟩
    rw [hF_near z ⟨hz_r1, hz.2⟩, ← hsplit, hhead]; simp_rw [hterm_c]; rfl
  have hpuiseux_cpow (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) r_puiseux ∩ slitDisk ρ) :
      Summable (fun s : ℕ ↦ c s * (1 - z) ^ (((s + 2 : ℕ) : ℂ) / 2)) ∧
      F z = 1 - (γ : ℂ) * slitSqrt z +
        ∑' s : ℕ, c s * (1 - z) ^ (((s + 2 : ℕ) : ℂ) / 2) := by
    obtain ⟨hsum_s, heq_s⟩ := hpuiseux_slitSqrt z hz
    have hcongr : (fun s : ℕ ↦ c s * slitSqrt z ^ (s + 2)) =
        fun s : ℕ ↦ c s * (1 - z) ^ (((s + 2 : ℕ) : ℂ) / 2) := funext fun s ↦
      congrArg (c s * ·) (slitSqrt_pow_nat z (one_sub_mem_slitPlane_of_mem_slitDisk hz.2) (s + 2))
    exact ⟨hcongr ▸ hsum_s, hcongr ▸ heq_s⟩
  have hbigO : (fun z ↦ F z - (1 - (γ : ℂ) * slitSqrt z)) =O[𝓝[slitDisk ρ] 1] (fun z ↦ 1 - z) := by
    let r₂ : ℝ := δ₁ / 2
    have hr₂_pos : 0 < r₂ := half_pos hδ₁_pos
    have hr₂_eb : ((r₂ : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hr₂_pos.le]
      exact ((ENNReal.ofReal_lt_ofReal_iff hδ₁_pos).mpr (half_lt_self hδ₁_pos)).trans
        (hδ₁_rp.trans_le hp.r_le)
    have hsum_r2 : Summable (fun n : ℕ ↦ ‖a n‖ * r₂ ^ n) :=
      (p.summable_norm_apply hr₂_eb).congr fun n ↦ by
        rw [hp_term, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le]
    have hsum_tail : Summable (fun s : ℕ ↦ ‖a (s + 2)‖ * r₂ ^ s) :=
      (((summable_nat_add_iff 2).mpr hsum_r2).div_const (r₂ ^ 2)).congr fun s ↦ by
        rw [pow_add]; field_simp
    let M : ℝ := ∑' s : ℕ, ‖a (s + 2)‖ * r₂ ^ s
    have hM_nn : 0 ≤ M := tsum_nonneg fun s ↦ by positivity
    refine Asymptotics.IsBigO.of_bound (γ ^ 2 * M) (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ)
      (lt_min hr_p_pos (sq_pos_of_pos (div_pos hr₂_pos hγ_pos)))] with z hz_ball hz_slit
    let u : ℂ := (γ : ℂ) * slitSqrt z
    have hu_le : ‖u‖ ≤ r₂ :=
      (norm_mul_slitSqrt_lt hγ_pos hr₂_pos (Metric.ball_subset_ball (min_le_right _ _) hz_ball)).le
    have hterm_le (s : ℕ) : ‖a (s + 2) * u ^ s‖ ≤ ‖a (s + 2)‖ * r₂ ^ s := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu_le s) (norm_nonneg _)
    have hsum_u_norm : Summable (fun s : ℕ ↦ ‖a (s + 2) * u ^ s‖) :=
      hsum_tail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    have hdiff_eq : F z - (1 - (γ : ℂ) * slitSqrt z) =
        u ^ 2 * ∑' s : ℕ, a (s + 2) * u ^ s := by
      have hts := (hpuiseux_slitSqrt z ⟨Metric.ball_subset_ball (min_le_left _ _) hz_ball,
        hz_slit⟩).2
      have hsub : F z - (1 - (γ : ℂ) * slitSqrt z) = ∑' s : ℕ, c s * slitSqrt z ^ (s + 2) := by
        linear_combination hts
      rw [hsub, ← hsum_u_norm.of_norm.tsum_mul_left]
      exact tsum_congr fun s ↦ by dsimp [c, u]; rw [pow_add, mul_pow]; ring
    have htail_le : ‖∑' s : ℕ, a (s + 2) * u ^ s‖ ≤ M :=
      (norm_tsum_le_tsum_norm hsum_u_norm).trans (hsum_u_norm.tsum_le_tsum hterm_le hsum_tail)
    have hu2_norm : ‖u ^ 2‖ = γ ^ 2 * ‖1 - z‖ := by
      dsimp [u]; rw [mul_pow, slitSqrt_sq, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hγ_pos.le]
    rw [hdiff_eq, norm_mul, hu2_norm]
    calc γ ^ 2 * ‖1 - z‖ * ‖∑' s : ℕ, a (s + 2) * u ^ s‖
        ≤ γ ^ 2 * ‖1 - z‖ * M := mul_le_mul_of_nonneg_left htail_le (by positivity)
      _ = γ ^ 2 * M * ‖1 - z‖ := by ring
  exact ⟨ρ, F, r_puiseux, c, hρ_gt, hF_an, hF_ball, hF_closed, hF_prop, hr_p_pos, hr_p_add,
    fun z hz ↦ (hpuiseux_cpow z hz).2, fun z hz ↦ (hpuiseux_slitSqrt z hz).2,
    fun z hz ↦ (hpuiseux_cpow z hz).1, hbigO⟩

end Papers.arxiv_2305_03690
