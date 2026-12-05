module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.AiryShearODE

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Airy–Shear Fast Projective Adjoint ODE Solutions

Constructs smooth bounded solutions to the perturbed fast projective adjoint ODE
`$\mathcal{M}_0 G(w) + \alpha w G'(w) = \Phi(w) - \alpha / (1 + w^2) - c$` gluing smoothly across
`$w = \pm \infty$` via the inverse-chart profile `adjointAuxH` (`$u = -1/w$`), establishes uniform
`$C^2$` bounds as `$\alpha \to 0$`, and proves Lemma 6.5 (`shearAdjointG`,
`exists_smooth_bounded_shearM0_eq`) together with non-constant sharpness (`not_shearM0_const_eq`).

## Main declarations
- `Papers.«arxiv-2312.03962».adjointAuxH`, `Papers.«arxiv-2312.03962».adjointSolG`,
  `Papers.«arxiv-2312.03962».shearM0_adjointSolG_add`, `Papers.«arxiv-2312.03962».adjointLift`,
  `Papers.«arxiv-2312.03962».exists_uniform_bound_adjointSolG`.
- `Papers.«arxiv-2312.03962».shearAdjointG`, `Papers.«arxiv-2312.03962».shearM0_shearAdjointG`,
  `Papers.«arxiv-2312.03962».exists_smooth_bounded_shearM0_eq`,
  `Papers.«arxiv-2312.03962».not_shearM0_const_eq`.

## Source correspondence
- `StocHopf_Bax.tex`, Section 6.3, Lemma `\ref{lem G}` (Lemma 6.5).

-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

noncomputable section

namespace Papers.arxiv_2312_03962
private lemma integrableOn_pow_mul_exp_neg_mul_cube_Ioi (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-r * t ^ 3)) (Ioi 0) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (integrableOn_rpow_mul_exp_neg_mul_cube_Ioi hk hr).congr_fun
    (fun t _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
private def kernelU (α u t : ℝ) : ℝ :=
  -2 * t * u ^ 2 + 2 * t * (t + α) * u - (2 / 3) * t ^ 3 - α * t ^ 2
private lemma kernelU_eq_sq (α u t : ℝ) :
    kernelU α u t = -2 * t * (u - (t + α) / 2) ^ 2 - t ^ 3 / 6 + α ^ 2 * t / 2 := by
  unfold kernelU; ring
private lemma kernelU_le_cubic (α u t : ℝ) (ht : 0 ≤ t) :
    kernelU α u t ≤ -(1 / 12) * t ^ 3 + (3 / 2) * α ^ 2 * (|α| + 1) := by
  rw [kernelU_eq_sq]
  have hsq : -2 * t * (u - (t + α) / 2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u - (t + α) / 2)]
  rcases le_or_gt t (3 * (|α| + 1)) with hle | hgt
  · have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
    have hα : α ^ 2 * t / 2 ≤ (3 / 2) * α ^ 2 * (|α| + 1) := (by nlinarith [sq_nonneg α]); linarith
  · have ht2 : 6 * α ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs α, abs_nonneg α]
    have ht3 : 6 * α ^ 2 * t ≤ t ^ 3 := by linarith [mul_le_mul_of_nonneg_right ht2 ht]
    have hpos : 0 ≤ (3 / 2) * α ^ 2 * (|α| + 1) := (by positivity); linarith
private lemma exp_kernelU_le (α u t : ℝ) (ht : 0 ≤ t) : Real.exp (kernelU α u t) ≤
      Real.exp ((3 / 2) * α ^ 2 * (|α| + 1)) * Real.exp (-(1 / 12) * t ^ 3) := by
  rw [← Real.exp_add, add_comm]; exact Real.exp_le_exp.mpr (kernelU_le_cubic α u t ht)
private lemma exp_cubic_tail_le (α t : ℝ) (ht : 0 ≤ t) : Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2) ≤
      Real.exp ((3 / 2) * α ^ 2 * (|α| + 1)) * Real.exp (-(1 / 12) * t ^ 3) := by
  rw [← Real.exp_add, add_comm]; refine Real.exp_le_exp.mpr ?_
  have hc := kernelU_le_cubic α ((t + α) / 2) t ht; rw [kernelU_eq_sq] at hc; linarith
private lemma abs_sub_add_le_of_nonneg (u c t : ℝ) (ht : 0 ≤ t) :
    |u - t + c| ≤ (|u| + |c|) + t := by
  have hs := abs_sub (u + c) t; rw [abs_of_nonneg ht] at hs; have ha := abs_add_le u c
  simpa [sub_add_eq_add_sub] using (by linarith : |u + c - t| ≤ |u| + |c| + t)
private def solQ (α c u : ℝ) : ℝ := 2 * ∫ t in Ioi (0 : ℝ), (u - t + c) * Real.exp (kernelU α u t)
private lemma integrableOn_solQ_integrand (α c u : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (u - t + c) * Real.exp (kernelU α u t)) (Ioi 0) := by
  set M : ℝ := Real.exp ((3 / 2) * α ^ 2 * (|α| + 1))
  have hdom : IntegrableOn (fun t ↦ M * ((|u| + |c|) * (t ^ 0 * Real.exp (-(1 / 12) * t ^ 3)) +
        t ^ 1 * Real.exp (-(1 / 12) * t ^ 3))) (Ioi 0) :=
    (((integrableOn_pow_mul_exp_neg_mul_cube_Ioi 0 (r := 1 / 12) (by norm_num)).const_mul
      (|u| + |c|)).add
      (integrableOn_pow_mul_exp_neg_mul_cube_Ioi 1 (r := 1 / 12) (by norm_num))).const_mul M
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold kernelU; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |u - t + c| * Real.exp (kernelU α u t)
      ≤ ((|u| + |c|) + t) * (M * Real.exp (-(1 / 12) * t ^ 3)) :=
        mul_le_mul (abs_sub_add_le_of_nonneg u c t ht0) (exp_kernelU_le α u t ht0)
          (Real.exp_pos _).le (by positivity)
    _ = M * ((|u| + |c|) * (t ^ 0 * Real.exp (-(1 / 12) * t ^ 3)) +
          t ^ 1 * Real.exp (-(1 / 12) * t ^ 3)) := by ring
private lemma hasDerivAt_kernelU_left (α u t : ℝ) :
    HasDerivAt (fun x ↦ kernelU α x t) (-4 * t * u + 2 * t * (t + α)) u := by
  unfold kernelU
  convert (((hasDerivAt_pow 2 u).const_mul (-2 * t)).add
    ((hasDerivAt_id' u).const_mul (2 * t * (t + α)))
    |>.sub_const ((2 / 3) * t ^ 3) |>.sub_const (α * t ^ 2)) using 1
  ring
private lemma hasDerivAt_kernelU_right (α u t : ℝ) :
    HasDerivAt (kernelU α u) (-2 * u ^ 2 + 2 * (2 * t + α) * u - 2 * t ^ 2 - 2 * α * t) t := by
  rw [show kernelU α u = fun x : ℝ ↦
    (-2 * u ^ 2 + 2 * α * u) * x + (2 * u - α) * x ^ 2 - (2 / 3) * x ^ 3 by
      ext x; unfold kernelU; ring]
  convert (((hasDerivAt_id' t).const_mul (-2 * u ^ 2 + 2 * α * u)).add
    ((hasDerivAt_pow 2 t).const_mul (2 * u - α)) |>.sub
    ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))) using 1
  ring
private lemma hasDerivAt_solQ (α c u₀ : ℝ) :
    HasDerivAt (solQ α c) (2 * (u₀ + c) - 2 * (u₀ ^ 2 - α * u₀) * solQ α c u₀) u₀ := by
  let F : ℝ → ℝ → ℝ := fun u t ↦ (u - t + c) * Real.exp (kernelU α u t)
  let F' : ℝ → ℝ → ℝ := fun u t ↦
    (1 + (u - t + c) * (-4 * t * u + 2 * t * (t + α))) * Real.exp (kernelU α u t)
  set U : ℝ := |u₀| + 1; set M : ℝ := Real.exp ((3 / 2) * α ^ 2 * (|α| + 1))
  let K : ℝ := 1 + 2 * (U + |c| + 1) * (4 * U + 2 * |α| + 2)
  let bound : ℝ → ℝ := fun t ↦
    M * K * (t ^ 0 * Real.exp (-(1 / 12) * t ^ 3) + t ^ 1 * Real.exp (-(1 / 12) * t ^ 3) +
      t ^ 2 * Real.exp (-(1 / 12) * t ^ 3) + t ^ 3 * Real.exp (-(1 / 12) * t ^ 3))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    ((((integrableOn_pow_mul_exp_neg_mul_cube_Ioi 0 (r := 1 / 12) (by norm_num)).add
      (integrableOn_pow_mul_exp_neg_mul_cube_Ioi 1 (r := 1 / 12) (by norm_num))).add
      (integrableOn_pow_mul_exp_neg_mul_cube_Ioi 2 (r := 1 / 12) (by norm_num))).add
      (integrableOn_pow_mul_exp_neg_mul_cube_Ioi 3 (r := 1 / 12) (by norm_num))).const_mul (M * K)
  rcases hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball u₀ 1) (Metric.ball_mem_nhds u₀ zero_lt_one)
    (F := F) (F' := F') (bound := bound) (μ := volume.restrict (Ioi (0 : ℝ)))
    (Eventually.of_forall fun u ↦ Continuous.aestronglyMeasurable (by unfold F kernelU; fun_prop))
    (integrableOn_solQ_integrand α c u₀)
    (Continuous.aestronglyMeasurable (by unfold F' kernelU; fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
      have ht0 : 0 ≤ t := le_of_lt ht
      have hu_le : |u| ≤ U := by
        rw [Metric.mem_ball, Real.dist_eq] at hu; linarith [abs_sub_abs_le_abs_sub u u₀]
      rw [Real.norm_eq_abs]; dsimp only [F']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |u - t + c| ≤ (U + |c|) + t := by linarith [abs_sub_add_le_of_nonneg u c t ht0]
      have h2 : |-4 * t * u + 2 * t * (t + α)| ≤ (4 * U + 2 * |α|) * t + 2 * t ^ 2 := by
        have ha := abs_add_le (-4 * t * u) (2 * t * (t + α))
        have hb : |-4 * t * u| = 4 * t * |u| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht0]; norm_num
        have hc : |2 * t * (t + α)| ≤ 2 * t * (t + |α|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht0]; norm_num
          have hta := abs_add_le t α; rw [abs_of_nonneg ht0] at hta; nlinarith
        nlinarith
      have hpoly : |1 + (u - t + c) * (-4 * t * u + 2 * t * (t + α))| ≤
          K * (1 + t + t ^ 2 + t ^ 3) := by
        have ha : |1 + (u - t + c) * (-4 * t * u + 2 * t * (t + α))| ≤
            1 + |u - t + c| * |-4 * t * u + 2 * t * (t + α)| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_one, abs_mul]
        have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        have f1 : (U + |c|) + t ≤ (U + |c| + 1) * (1 + t) := by
          have : 0 ≤ U + |c| := (by positivity); nlinarith
        have f2 : (4 * U + 2 * |α|) * t + 2 * t ^ 2 ≤ (4 * U + 2 * |α| + 2) * (t + t ^ 2) := by
          have : 0 ≤ 4 * U + 2 * |α| := (by positivity); nlinarith [sq_nonneg t]
        have f12 := mul_le_mul f1 f2 (by positivity) (by positivity)
        have f3 : (1 + t) * (t + t ^ 2) ≤ 2 * (1 + t + t ^ 2 + t ^ 3) := by
          nlinarith [sq_nonneg t, pow_nonneg ht0 3]
        have f123 := mul_le_mul_of_nonneg_left f3
          (by positivity : 0 ≤ (U + |c| + 1) * (4 * U + 2 * |α| + 2))
        dsimp only [K]; nlinarith [sq_nonneg t, pow_nonneg ht0 3]
      calc |1 + (u - t + c) * (-4 * t * u + 2 * t * (t + α))| * Real.exp (kernelU α u t)
          ≤ (K * (1 + t + t ^ 2 + t ^ 3)) * (M * Real.exp (-(1 / 12) * t ^ 3)) :=
            mul_le_mul hpoly (exp_kernelU_le α u t ht0) (Real.exp_pos _).le (by positivity)
        _ = bound t := by dsimp [bound]; ring)
    hb_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ u _
      exact ((((hasDerivAt_id' u).sub_const t).add_const c).mul
        (hasDerivAt_kernelU_left α u t).exp).congr_deriv (by dsimp only [F']; ring))
    with ⟨hF'_int, hF_deriv⟩
  let G_t : ℝ → ℝ := fun t ↦ -(u₀ - t + c) * Real.exp (kernelU α u₀ t)
  let G_t' : ℝ → ℝ := fun t ↦ F' u₀ t + 2 * (u₀ ^ 2 - α * u₀) * F u₀ t
  have hGt_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G_t (G_t' t) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ ↦ -(u₀ - x + c)) 1 t := by
      rw [show (fun x : ℝ ↦ -(u₀ - x + c)) = fun x ↦ x - (u₀ + c) by ext x; ring]
      exact (hasDerivAt_id' t).sub_const (u₀ + c)
    exact (hlin.mul (hasDerivAt_kernelU_right α u₀ t).exp).congr_deriv
      (by dsimp only [G_t', F', F]; ring)
  have hGt_top : Tendsto G_t atTop (𝓝 0) := by
    have h_comb : Tendsto (fun s : ℝ ↦
        M * ((|u₀| + |c|) * (s ^ 0 * Real.exp (-s)) + 12 * (s ^ 1 * Real.exp (-s))))
        atTop (𝓝 0) := by
      simpa using ((((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (|u₀| + |c|)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 12)).const_mul M)
    refine squeeze_zero_norm' ?_
      (h_comb.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 12) tendsto_id))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht0 : 0 ≤ t := (by linarith); rw [Real.norm_eq_abs]; dsimp [G_t, Function.comp_def]
    rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (kernelU α u₀ t) ≤ M * Real.exp (-(1 / 12 : ℝ) * t) := by
      have h1 := kernelU_le_cubic α u₀ t ht0
      have ht3 : t ≤ t ^ 3 := by nlinarith [sq_nonneg (t - 1)]
      rw [← Real.exp_add, add_comm]; exact Real.exp_le_exp.mpr (by linarith)
    calc |u₀ - t + c| * Real.exp (kernelU α u₀ t)
        ≤ ((|u₀| + |c|) + t) * (M * Real.exp (-(1 / 12 : ℝ) * t)) :=
          mul_le_mul (abs_sub_add_le_of_nonneg u₀ c t ht0) hexp (Real.exp_pos _).le (by positivity)
      _ = M * ((|u₀| + |c|) * ((1 / 12 * t) ^ 0 * Real.exp (-(1 / 12 * t))) +
            12 * ((1 / 12 * t) ^ 1 * Real.exp (-(1 / 12 * t)))) := by
          simp only [pow_zero, pow_one, neg_mul]; ring
  have hGt'_int : IntegrableOn G_t' (Ioi 0) :=
    hF'_int.add ((integrableOn_solQ_integrand α c u₀).const_mul _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (Continuous.continuousWithinAt (by unfold G_t kernelU; fun_prop)) hGt_deriv hGt'_int hGt_top
  have hG0 : G_t 0 = -(u₀ + c) := by simp [G_t, kernelU]
  rw [hG0, zero_sub, neg_neg, show (∫ t in Ioi (0 : ℝ), G_t' t) =
      (∫ t in Ioi (0 : ℝ), F' u₀ t) + 2 * (u₀ ^ 2 - α * u₀) * (∫ t in Ioi (0 : ℝ), F u₀ t) by
    dsimp [G_t']
    rw [MeasureTheory.integral_add hF'_int ((integrableOn_solQ_integrand α c u₀).const_mul _),
      integral_const_mul]] at hftc
  refine (hF_deriv.const_mul 2).congr_deriv ?_; unfold solQ; dsimp only [F] at hftc; linarith
private lemma contDiff_solQ (α c : ℝ) : ContDiff ℝ ∞ (solQ α c) := by
  rw [contDiff_infty]; intro n; induction n with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_solQ α c u).continuousAt
  | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun u ↦ (hasDerivAt_solQ α c u).differentiableAt, by simp, ?_⟩
      rw [show deriv (solQ α c) = fun u ↦ 2 * (u + c) - 2 * (u ^ 2 - α * u) * solQ α c u from
        funext fun u ↦ (hasDerivAt_solQ α c u).deriv]
      exact (by fun_prop : ContDiff ℝ (n : ℕ∞ω) fun u : ℝ ↦ 2 * (u + c)).sub
        ((by fun_prop : ContDiff ℝ (n : ℕ∞ω) fun u : ℝ ↦ 2 * (u ^ 2 - α * u)).mul ih)
/-- Auxiliary inverse-chart profile $H_{\alpha, c}(u) = \frac{1}{2} \log(1 + u^2) - \int_0^u
q_{\alpha, c}(y)\,dy$ satisfying $H_{\alpha, c}(0) = 0$. -/
def adjointAuxH (α c u : ℝ) : ℝ := (1 / 2) * Real.log (1 + u ^ 2) - ∫ y in (0 : ℝ)..u, solQ α c y
lemma adjointAuxH_zero (α c : ℝ) : adjointAuxH α c 0 = 0 := by simp [adjointAuxH]
private lemma hasDerivAt_adjointAuxH (α c u : ℝ) :
    HasDerivAt (adjointAuxH α c) (u / (1 + u ^ 2) - solQ α c u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
    convert (hasDerivAt_pow 2 u).const_add 1 using 1; ring
  exact (((h1.log (by positivity)).const_mul (1 / 2)).congr_deriv (by ring)).sub
    (intervalIntegral.integral_hasDerivAt_right
      ((contDiff_solQ α c).continuous.intervalIntegrable 0 u)
      ((contDiff_solQ α c).continuous.stronglyMeasurableAtFilter volume (𝓝 u))
      (contDiff_solQ α c).continuous.continuousAt)
private lemma deriv_adjointAuxH (α c u : ℝ) :
    deriv (adjointAuxH α c) u = u / (1 + u ^ 2) - solQ α c u :=
  (hasDerivAt_adjointAuxH α c u).deriv
theorem contDiff_adjointAuxH (α c : ℝ) : ContDiff ℝ ∞ (adjointAuxH α c) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_adjointAuxH α c u).differentiableAt, ?_⟩
  rw [show deriv (adjointAuxH α c) = fun u ↦ u / (1 + u ^ 2) - solQ α c u from
    funext (deriv_adjointAuxH α c)]
  exact (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun u ↦ by positivity).sub
    (contDiff_solQ α c)
private lemma hasDerivAt_deriv_adjointAuxH (α c u : ℝ) : HasDerivAt (deriv (adjointAuxH α c))
      ((1 - u ^ 2) / (1 + u ^ 2) ^ 2 - (2 * (u + c) - 2 * (u ^ 2 - α * u) * solQ α c u)) u := by
  rw [show deriv (adjointAuxH α c) = fun x ↦ x / (1 + x ^ 2) - solQ α c x from
    funext (deriv_adjointAuxH α c)]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
    convert (hasDerivAt_pow 2 u).const_add 1 using 1; ring
  exact (((hasDerivAt_id' u).div h1 (by positivity)).congr_deriv (by ring)).sub
    (hasDerivAt_solQ α c u)
private lemma adjointAuxH_ode (α c u : ℝ) :
    (1 / 2) * deriv (deriv (adjointAuxH α c)) u + (u ^ 2 - α * u) * deriv (adjointAuxH α c) u =
      -u / (1 + u ^ 2) + (1 - u ^ 2) / (2 * (1 + u ^ 2) ^ 2) - α * u ^ 2 / (1 + u ^ 2) - c := by
  rw [(hasDerivAt_deriv_adjointAuxH α c u).deriv, deriv_adjointAuxH]
  have hpos : 1 + u ^ 2 ≠ 0 := (by positivity); field_simp [hpos]; ring
private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ k * Real.exp (-r * τ)) (Ioi 0) := by
  have hk : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have heq : (∫ τ in Ioi (0 : ℝ), τ ^ k * Real.exp (-r * τ)) =
      (1 / r) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  have hG := Real.Gamma_pos_of_pos hk
  have hpos : 0 < (1 / r) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) := by positivity
  by_contra hnot; linarith [integral_undef hnot]
private def kernelW (α w τ : ℝ) : ℝ :=
  -2 * (1 + α * w) * τ - (2 * w ^ 3 + α * w ^ 4) * τ ^ 2 - (2 / 3) * w ^ 6 * τ ^ 3
private lemma kernelW_eq_kernelU {α w τ : ℝ} (hw : w ≠ 0) :
    kernelW α w τ = kernelU α (-1 / w) (w ^ 2 * τ) := by
  unfold kernelW kernelU; field_simp [hw]; ring
private lemma kernelW_le_linear {α w τ : ℝ} (hw : |α * w| ≤ 1 / 2) (hτ : 0 ≤ τ) :
    kernelW α w τ ≤ -(5 / 32) * τ := by
  rw [show kernelW α w τ = -(2 / 3) * τ * (w ^ 3 * τ + 3 * (2 + α * w) / 4) ^ 2 +
        τ * (3 * (α * w) ^ 2 - 4 * (α * w) - 4) / 8 by unfold kernelW; ring]
  have h1 : -(2 / 3) * τ * (w ^ 3 * τ + 3 * (2 + α * w) / 4) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (w ^ 3 * τ + 3 * (2 + α * w) / 4)]
  rcases abs_le.mp hw with ⟨hl, hu⟩
  have h2 : 3 * (α * w) ^ 2 - 4 * (α * w) - 4 ≤ -(5 / 4) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h2 hτ]
private def momentJ (α : ℝ) (k : ℕ) (w : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), τ ^ k * Real.exp (kernelW α w τ)
private lemma integrableOn_momentJ (α : ℝ) (k : ℕ) (w : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ k * Real.exp (kernelW α w τ)) (Ioi 0) := by
  by_cases hw : w = 0
  · subst hw
    refine (integrableOn_pow_mul_exp_neg_mul_Ioi k (r := 5 / 32) (by norm_num)).mono'
      (Continuous.aestronglyMeasurable (by unfold kernelW; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 ≤ τ := le_of_lt hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hτ0 k), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (kernelW_le_linear (by simp) hτ0)) (pow_nonneg hτ0 k)
  · have hw6 : 0 < (1 / 12 : ℝ) * w ^ 6 := by positivity
    set M : ℝ := Real.exp ((3 / 2) * α ^ 2 * (|α| + 1))
    refine ((integrableOn_pow_mul_exp_neg_mul_cube_Ioi k hw6).const_mul M).mono'
      (Continuous.aestronglyMeasurable (by unfold kernelW; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 ≤ τ := le_of_lt hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hτ0 k), abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (kernelW α w τ) ≤ M * Real.exp (-((1 / 12 : ℝ) * w ^ 6) * τ ^ 3) := by
      rw [kernelW_eq_kernelU hw,
        show -((1 / 12 : ℝ) * w ^ 6) * τ ^ 3 = -(1 / 12) * (w ^ 2 * τ) ^ 3 by ring]
      exact exp_kernelU_le α (-1 / w) (w ^ 2 * τ) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hexp (pow_nonneg hτ0 k)]
private lemma hasDerivAt_kernelW_left (α w τ : ℝ) : HasDerivAt (fun x ↦ kernelW α x τ)
      (-2 * α * τ - (6 * w ^ 2 + 4 * α * w ^ 3) * τ ^ 2 - 4 * w ^ 5 * τ ^ 3) w := by
  rw [show (fun x ↦ kernelW α x τ) = fun x ↦ (-2 * τ) + (-2 * α * τ) * x + (-2 * τ ^ 2) * x ^ 3 +
        (-α * τ ^ 2) * x ^ 4 + (-(2 / 3) * τ ^ 3) * x ^ 6 by ext x; unfold kernelW; ring]
  exact (((((hasDerivAt_id' w).const_mul (-2 * α * τ)).const_add (-2 * τ)).add
    ((hasDerivAt_pow 3 w).const_mul (-2 * τ ^ 2))).add
    ((hasDerivAt_pow 4 w).const_mul (-α * τ ^ 2)) |>.add
    ((hasDerivAt_pow 6 w).const_mul (-(2 / 3) * τ ^ 3))).congr_deriv (by ring)
private lemma hasDerivAt_momentJ (α : ℝ) (k : ℕ) {w₀ : ℝ} (hw₀ : |α * w₀| < 1 / 2) :
    HasDerivAt (momentJ α k) (-2 * α * momentJ α (k + 1) w₀ -
        (6 * w₀ ^ 2 + 4 * α * w₀ ^ 3) * momentJ α (k + 2) w₀ -
        4 * w₀ ^ 5 * momentJ α (k + 3) w₀) w₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (by fun_prop : Continuous fun w : ℝ ↦ |α * w|) continuous_const) w₀ hw₀
  set r : ℝ := min ε 1; set W : ℝ := |w₀| + 1
  let F : ℝ → ℝ → ℝ := fun w τ ↦ τ ^ k * Real.exp (kernelW α w τ)
  let F' : ℝ → ℝ → ℝ := fun w τ ↦
    τ ^ k * (-2 * α * τ - (6 * w ^ 2 + 4 * α * w ^ 3) * τ ^ 2 - 4 * w ^ 5 * τ ^ 3) *
      Real.exp (kernelW α w τ)
  let bound : ℝ → ℝ := fun τ ↦ 2 * |α| * (τ ^ (k + 1) * Real.exp (-(5 / 32) * τ)) +
      (6 * W ^ 2 + 4 * |α| * W ^ 3) * (τ ^ (k + 2) * Real.exp (-(5 / 32) * τ)) +
      4 * W ^ 5 * (τ ^ (k + 3) * Real.exp (-(5 / 32) * τ))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (((integrableOn_pow_mul_exp_neg_mul_Ioi (k + 1) (r := 5 / 32) (by norm_num)).const_mul
      (2 * |α|)).add
      ((integrableOn_pow_mul_exp_neg_mul_Ioi (k + 2) (r := 5 / 32) (by norm_num)).const_mul
        (6 * W ^ 2 + 4 * |α| * W ^ 3))).add
      ((integrableOn_pow_mul_exp_neg_mul_Ioi (k + 3) (r := 5 / 32) (by norm_num)).const_mul
        (4 * W ^ 5))
  have h_diff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball w₀ r) (Metric.ball_mem_nhds w₀ (lt_min hε zero_lt_one))
    (F := F) (F' := F') (bound := bound) (μ := volume.restrict (Ioi (0 : ℝ)))
    (Eventually.of_forall fun w ↦ Continuous.aestronglyMeasurable (by unfold F kernelW; fun_prop))
    (integrableOn_momentJ α k w₀)
    (Continuous.aestronglyMeasurable (by unfold F' kernelW; fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ w hw
      have hτ0 : 0 ≤ τ := le_of_lt hτ
      have hw_α : |α * w| ≤ 1 / 2 := (hball (Metric.ball_subset_ball (min_le_left ε 1) hw)).le
      have hw_W : |w| ≤ W := by
        have hlt : |w - w₀| < 1 := lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right ε 1)
        linarith [abs_sub_abs_le_abs_sub w w₀]
      rw [Real.norm_eq_abs]; dsimp only [F']
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hτ0 k), abs_of_pos (Real.exp_pos _)]
      have hpoly : |-2 * α * τ - (6 * w ^ 2 + 4 * α * w ^ 3) * τ ^ 2 - 4 * w ^ 5 * τ ^ 3| ≤
          2 * |α| * τ + (6 * W ^ 2 + 4 * |α| * W ^ 3) * τ ^ 2 + 4 * W ^ 5 * τ ^ 3 := by
        have w2 : w ^ 2 ≤ W ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) hw_W 2
        have w3 : |w| ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ (abs_nonneg w) hw_W 3
        have w5 : |w| ^ 5 ≤ W ^ 5 := pow_le_pow_left₀ (abs_nonneg w) hw_W 5
        have t1 : |-2 * α * τ| = 2 * |α| * τ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hτ0]; norm_num
        have t2 : |(6 * w ^ 2 + 4 * α * w ^ 3) * τ ^ 2| ≤
            (6 * W ^ 2 + 4 * |α| * W ^ 3) * τ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg τ)]
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (sq_nonneg τ)
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w), abs_pow]; norm_num
          linarith [mul_le_mul_of_nonneg_left w3 (abs_nonneg α)]
        have t3 : |4 * w ^ 5 * τ ^ 3| ≤ 4 * W ^ 5 * τ ^ 3 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (pow_nonneg hτ0 3)]; norm_num
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hτ0 3)
        linarith [abs_sub (-2 * α * τ) ((6 * w ^ 2 + 4 * α * w ^ 3) * τ ^ 2),
          abs_sub (-2 * α * τ - (6 * w ^ 2 + 4 * α * w ^ 3) * τ ^ 2) (4 * w ^ 5 * τ ^ 3)]
      calc τ ^ k * |-2 * α * τ - (6 * w ^ 2 + 4 * α * w ^ 3) * τ ^ 2 - 4 * w ^ 5 * τ ^ 3| *
            Real.exp (kernelW α w τ)
          ≤ τ ^ k * (2 * |α| * τ + (6 * W ^ 2 + 4 * |α| * W ^ 3) * τ ^ 2 + 4 * W ^ 5 * τ ^ 3) *
              Real.exp (-(5 / 32) * τ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpoly (pow_nonneg hτ0 k))
              (Real.exp_le_exp.mpr (kernelW_le_linear hw_α hτ0)) (Real.exp_pos _).le (by positivity)
        _ = bound τ := by dsimp [bound]; ring)
    hb_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _ w _
      exact ((hasDerivAt_kernelW_left α w τ).exp.const_mul (τ ^ k)).congr_deriv
        (by dsimp only [F']; ring))).2
  refine h_diff.congr_deriv ?_
  let f1 : ℝ → ℝ := fun τ ↦ (-2 * α) * (τ ^ (k + 1) * Real.exp (kernelW α w₀ τ))
  let f2 : ℝ → ℝ := fun τ ↦
    (-(6 * w₀ ^ 2 + 4 * α * w₀ ^ 3)) * (τ ^ (k + 2) * Real.exp (kernelW α w₀ τ))
  let f3 : ℝ → ℝ := fun τ ↦ (-4 * w₀ ^ 5) * (τ ^ (k + 3) * Real.exp (kernelW α w₀ τ))
  have i1 : IntegrableOn f1 (Ioi 0) := (integrableOn_momentJ α (k + 1) w₀).const_mul _
  have i2 : IntegrableOn f2 (Ioi 0) := (integrableOn_momentJ α (k + 2) w₀).const_mul _
  have i3 : IntegrableOn f3 (Ioi 0) := (integrableOn_momentJ α (k + 3) w₀).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun τ _ ↦ show F' w₀ τ = (f1 τ + f2 τ) + f3 τ by dsimp only [F', f1, f2, f3]; ring),
    MeasureTheory.integral_add (f := fun τ ↦ f1 τ + f2 τ) (i1.add i2) i3,
    MeasureTheory.integral_add i1 i2]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]; unfold momentJ; ring
private lemma contDiffOn_momentJ (α : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (momentJ α k) {w : ℝ | |α * w| < 1 / 2} := by
  have h_open : IsOpen {w : ℝ | |α * w| < 1 / 2} := isOpen_lt (by fun_prop) continuous_const
  rw [contDiffOn_infty]; intro n; induction n generalizing k with
  | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun w hw ↦ (hasDerivAt_momentJ α k hw).continuousAt.continuousWithinAt
  | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen h_open]
      refine ⟨fun w hw ↦ (hasDerivAt_momentJ α k hw).differentiableAt.differentiableWithinAt,
        by simp, ContDiffOn.congr ?_ (fun w hw ↦ (hasDerivAt_momentJ α k hw).deriv)⟩
      exact (((contDiffOn_const (c := -2 * α)).mul (ih (k + 1))).sub
        ((by fun_prop : ContDiffOn ℝ (n : ℕ∞ω) (fun w : ℝ ↦ 6 * w ^ 2 + 4 * α * w ^ 3) _).mul
          (ih (k + 2)))).sub
        ((by fun_prop : ContDiffOn ℝ (n : ℕ∞ω) (fun w : ℝ ↦ 4 * w ^ 5) _).mul (ih (k + 3)))
private def solGwDeriv (α c w : ℝ) : ℝ := w / (1 + w ^ 2) -
    2 * ((α + c) * momentJ α 0 w + (w ^ 2 + α * w ^ 3) * momentJ α 1 w + w ^ 5 * momentJ α 2 w)
private lemma solGwDeriv_eq_deriv_comp_inv {α c w : ℝ} (hw : w ≠ 0) :
    solGwDeriv α c w = (1 / w ^ 2) * deriv (adjointAuxH α c) (-1 / w) := by
  rw [deriv_adjointAuxH]; have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  have hsub : solQ α c (-1 / w) =
      2 * w ^ 2 * ∫ τ in Ioi (0 : ℝ), (-1 / w - w ^ 2 * τ + c) * Real.exp (kernelW α w τ) := by
    unfold solQ
    have himg : (fun τ : ℝ ↦ w ^ 2 * τ) '' Ioi 0 = Ioi (0 : ℝ) := by
      ext t; simp only [mem_image, mem_Ioi]; constructor
      · rintro ⟨τ, hτ, rfl⟩; positivity
      · intro ht; exact ⟨t / w ^ 2, by positivity, by field_simp [hw]⟩
    have hjac := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (f := fun τ : ℝ ↦ w ^ 2 * τ) (f' := fun _ ↦ w ^ 2)
      (fun τ _ ↦ by simpa using ((hasDerivAt_id' τ).const_mul (w ^ 2)).hasDerivWithinAt)
      (fun τ₁ _ τ₂ _ h ↦ mul_left_cancel₀ hw2.ne' h)
      (fun t ↦ (-1 / w - t + c) * Real.exp (kernelU α (-1 / w) t))
    rw [himg] at hjac; rw [hjac]; simp only [abs_of_pos hw2, smul_eq_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [kernelW_eq_kernelU hw]; ring
  let Φ : ℝ → ℝ := fun τ ↦ -(1 / w) * Real.exp (kernelW α w τ)
  let Φ' : ℝ → ℝ := fun τ ↦
    2 * (1 / w + α + (2 * w ^ 2 + α * w ^ 3) * τ + w ^ 5 * τ ^ 2) * Real.exp (kernelW α w τ)
  have hΦ_deriv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt Φ (Φ' τ) τ := by
    intro τ _
    have hk : HasDerivAt (kernelW α w)
        (-2 * (1 + α * w) - 2 * (2 * w ^ 3 + α * w ^ 4) * τ - 2 * w ^ 6 * τ ^ 2) τ := by
      rw [show kernelW α w = fun x : ℝ ↦ (-2 * (1 + α * w)) * x +
          (-(2 * w ^ 3 + α * w ^ 4)) * x ^ 2 + (-(2 / 3) * w ^ 6) * x ^ 3 by
        ext x; unfold kernelW; ring]
      exact ((((hasDerivAt_id' τ).const_mul (-2 * (1 + α * w))).add
        ((hasDerivAt_pow 2 τ).const_mul (-(2 * w ^ 3 + α * w ^ 4)))).add
        ((hasDerivAt_pow 3 τ).const_mul (-(2 / 3) * w ^ 6))).congr_deriv (by ring)
    exact (hk.exp.const_mul (-(1 / w))).congr_deriv (by dsimp only [Φ']; field_simp [hw]; ring)
  have hΦ_top : Tendsto Φ atTop (𝓝 0) := by
    set M : ℝ := Real.exp ((3 / 2) * α ^ 2 * (|α| + 1))
    have hc : 0 < (1 / 12 : ℝ) * w ^ 6 := by positivity
    have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
      (Tendsto.const_mul_atTop hc tendsto_id)).const_mul (|1 / w| * M)
    simp only [pow_zero, one_mul, mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with τ hτ1
    rw [Real.norm_eq_abs]; dsimp only [Φ, Function.comp_def]
    rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (1 / w))
    rw [kernelW_eq_kernelU hw, ← Real.exp_add, add_comm]; refine Real.exp_le_exp.mpr ?_
    have hcub := kernelU_le_cubic α (-1 / w) (w ^ 2 * τ) (by positivity)
    have hτ3 : τ ≤ τ ^ 3 := by nlinarith [sq_nonneg (τ - 1)]
    have hw6τ : w ^ 6 * τ ≤ (w ^ 2 * τ) ^ 3 := by
      have hw6_pos : 0 ≤ w ^ 6 := by positivity
      calc w ^ 6 * τ ≤ w ^ 6 * τ ^ 3 := mul_le_mul_of_nonneg_left hτ3 hw6_pos
        _ = (w ^ 2 * τ) ^ 3 := by ring
    dsimp only [id_eq]; linarith
  let g0 : ℝ → ℝ := fun τ ↦ (2 * (1 / w + α)) * (τ ^ 0 * Real.exp (kernelW α w τ))
  let g1 : ℝ → ℝ := fun τ ↦ (2 * (2 * w ^ 2 + α * w ^ 3)) * (τ ^ 1 * Real.exp (kernelW α w τ))
  let g2 : ℝ → ℝ := fun τ ↦ (2 * w ^ 5) * (τ ^ 2 * Real.exp (kernelW α w τ))
  have ig0 : IntegrableOn g0 (Ioi 0) := (integrableOn_momentJ α 0 w).const_mul _
  have ig1 : IntegrableOn g1 (Ioi 0) := (integrableOn_momentJ α 1 w).const_mul _
  have ig2 : IntegrableOn g2 (Ioi 0) := (integrableOn_momentJ α 2 w).const_mul _
  have hΦ'_eq : ∀ τ, Φ' τ = (g0 τ + g1 τ) + g2 τ := fun τ ↦ by dsimp only [Φ', g0, g1, g2]; ring
  have hΦ'_int : IntegrableOn Φ' (Ioi 0) := by
    rw [show Φ' = fun τ ↦ (g0 τ + g1 τ) + g2 τ from funext hΦ'_eq]; exact (ig0.add ig1).add ig2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (Continuous.continuousWithinAt (by unfold Φ kernelW; fun_prop)) hΦ_deriv hΦ'_int hΦ_top
  have hΦ0 : Φ 0 = -(1 / w) := by simp [Φ, kernelW]
  have hftc_eval : (∫ τ in Ioi (0 : ℝ), Φ' τ) =
      2 * (1 / w + α) * momentJ α 0 w + 2 * (2 * w ^ 2 + α * w ^ 3) * momentJ α 1 w +
        2 * w ^ 5 * momentJ α 2 w := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun τ _ ↦ hΦ'_eq τ),
      MeasureTheory.integral_add (f := fun τ ↦ g0 τ + g1 τ) (ig0.add ig1) ig2,
      MeasureTheory.integral_add ig0 ig1]
    dsimp only [g0, g1, g2]; rw [integral_const_mul, integral_const_mul, integral_const_mul]; rfl
  rw [hΦ0, zero_sub, neg_neg, hftc_eval] at hftc
  have hsub' : ∫ τ in Ioi (0 : ℝ), (-1 / w - w ^ 2 * τ + c) * Real.exp (kernelW α w τ) =
      (-1 / w + c) * momentJ α 0 w - w ^ 2 * momentJ α 1 w := by
    let s0 : ℝ → ℝ := fun τ ↦ (-1 / w + c) * (τ ^ 0 * Real.exp (kernelW α w τ))
    let s1 : ℝ → ℝ := fun τ ↦ (-w ^ 2) * (τ ^ 1 * Real.exp (kernelW α w τ))
    have is0 : IntegrableOn s0 (Ioi 0) := (integrableOn_momentJ α 0 w).const_mul _
    have is1 : IntegrableOn s1 (Ioi 0) := (integrableOn_momentJ α 1 w).const_mul _
    rw [show (fun τ ↦ (-1 / w - w ^ 2 * τ + c) * Real.exp (kernelW α w τ)) =
        fun τ ↦ s0 τ + s1 τ by ext τ; dsimp only [s0, s1]; ring, MeasureTheory.integral_add is0 is1]
    dsimp only [s0, s1]; rw [integral_const_mul, integral_const_mul]; unfold momentJ; ring
  rw [hsub, hsub']; unfold solGwDeriv; have h1w2 : 1 + (-1 / w) ^ 2 ≠ 0 := by positivity
  have h1w2' : 1 + w ^ 2 ≠ 0 := by positivity
  rw [mul_sub, show (1 / w ^ 2) * ((-1 / w) / (1 + (-1 / w) ^ 2)) = -1 / w + w / (1 + w ^ 2) by
      field_simp [hw, h1w2, h1w2']; ring,
    show (1 / w ^ 2) * (2 * w ^ 2 * ((-1 / w + c) * momentJ α 0 w - w ^ 2 * momentJ α 1 w)) =
      2 * ((-1 / w + c) * momentJ α 0 w - w ^ 2 * momentJ α 1 w) by field_simp [hw]]
  linear_combination -hftc
private lemma contDiff_solGwDeriv (α c : ℝ) : ContDiff ℝ ∞ (solGwDeriv α c) := by
  rw [contDiff_iff_contDiffAt]; intro w₀
  by_cases hw₀ : w₀ = 0
  · subst hw₀
    have h_open : IsOpen {w : ℝ | |α * w| < 1 / 2} := isOpen_lt (by fun_prop) continuous_const
    refine ContDiffOn.contDiffAt ?_ (h_open.mem_nhds (by simp : (0 : ℝ) ∈ {w | |α * w| < 1 / 2}))
    unfold solGwDeriv
    have hrat : ContDiffOn ℝ ∞ (fun w : ℝ ↦ w / (1 + w ^ 2)) {w | |α * w| < 1 / 2} :=
      (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun w ↦ by positivity).contDiffOn
    exact hrat.sub (contDiffOn_const.mul
      ((((contDiffOn_const (c := α + c)).mul (contDiffOn_momentJ α 0)).add
        ((by fun_prop : ContDiffOn ℝ ∞ (fun w : ℝ ↦ w ^ 2 + α * w ^ 3) _).mul
          (contDiffOn_momentJ α 1))).add
        ((by fun_prop : ContDiffOn ℝ ∞ (fun w : ℝ ↦ w ^ 5) _).mul (contDiffOn_momentJ α 2))))
  · have hdH : ContDiff ℝ ∞ (deriv (adjointAuxH α c)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_adjointAuxH α c)).2
    have h_inv : ContDiffAt ℝ ∞ (fun w : ℝ ↦ -1 / w) w₀ := contDiffAt_const.div contDiffAt_id hw₀
    have h_pre : ContDiffAt ℝ ∞ (fun w : ℝ ↦ 1 / w ^ 2) w₀ :=
      contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 hw₀)
    have h_comp : ContDiffAt ℝ ∞ (fun w : ℝ ↦ (1 / w ^ 2) * deriv (adjointAuxH α c) (-1 / w)) w₀ :=
      h_pre.mul (hdH.contDiffAt.comp w₀ h_inv)
    refine h_comp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw₀] with w hw using solGwDeriv_eq_deriv_comp_inv hw
/-- Parametric smooth adjoint ODE solution $G_{\alpha, c}(w) = H_{\alpha, c}(-1) + \int_1^w
g_{\alpha, c}(s)\,ds$. -/
def adjointSolG (α c w : ℝ) : ℝ := adjointAuxH α c (-1) + ∫ s in (1 : ℝ)..w, solGwDeriv α c s
private lemma hasDerivAt_adjointSolG (α c w : ℝ) :
    HasDerivAt (adjointSolG α c) (solGwDeriv α c w) w :=
  (intervalIntegral.integral_hasDerivAt_right
    ((contDiff_solGwDeriv α c).continuous.intervalIntegrable 1 w)
    ((contDiff_solGwDeriv α c).continuous.stronglyMeasurableAtFilter volume (𝓝 w))
    (contDiff_solGwDeriv α c).continuous.continuousAt).const_add (adjointAuxH α c (-1))
theorem contDiff_adjointSolG (α c : ℝ) : ContDiff ℝ ∞ (adjointSolG α c) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun w ↦ (hasDerivAt_adjointSolG α c w).differentiableAt, ?_⟩
  rw [show deriv (adjointSolG α c) = solGwDeriv α c from
    funext fun w ↦ (hasDerivAt_adjointSolG α c w).deriv]
  exact contDiff_solGwDeriv α c
private lemma deriv2_adjointSolG_of_ne_zero {α c w : ℝ} (hw : w ≠ 0) :
    deriv (deriv (adjointSolG α c)) w = (1 / w ^ 4) * deriv (deriv (adjointAuxH α c)) (-1 / w) -
        (2 / w ^ 3) * deriv (adjointAuxH α c) (-1 / w) := by
  have heq : deriv (adjointSolG α c) =ᶠ[𝓝 w]
      fun s ↦ (1 / s ^ 2) * deriv (adjointAuxH α c) (-1 / s) := by
    filter_upwards [isOpen_ne.mem_nhds hw] with s hs
    rw [(hasDerivAt_adjointSolG α c s).deriv, solGwDeriv_eq_deriv_comp_inv hs]
  rw [heq.deriv_eq]
  have hdH : DifferentiableAt ℝ (deriv (adjointAuxH α c)) (-1 / w) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_adjointAuxH α c)).2.differentiable
      (by simp)).differentiableAt
  have h_inv : HasDerivAt (fun s : ℝ ↦ -1 / s) (1 / w ^ 2) w :=
    (((hasDerivAt_const w (-1 : ℝ)).div (hasDerivAt_id' w) hw)).congr_deriv (by ring)
  have h_pre : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-2 / w ^ 3) w :=
    (((hasDerivAt_const w (1 : ℝ)).div (hasDerivAt_pow 2 w) (pow_ne_zero 2 hw))).congr_deriv
      (by field_simp [hw]; ring)
  have h_prod := h_pre.mul (HasDerivAt.comp w hdH.hasDerivAt h_inv)
  have h_eq : ((fun s ↦ 1 / s ^ 2) * ((deriv (adjointAuxH α c)) ∘ fun s ↦ -1 / s)) =
      fun s ↦ (1 / s ^ 2) * deriv (adjointAuxH α c) (-1 / s) := rfl
  rw [← h_eq, h_prod.deriv]; dsimp only [Function.comp_def]; field_simp [hw]; ring
/-- The parametric function `adjointSolG α c` satisfies the perturbed fast projective ODE
$\mathcal{M}_0 G(w) + \alpha w G'(w) = \Phi(w) - \frac{\alpha}{1 + w^2} - c$ everywhere on
$\mathbb{R}$. -/
theorem shearM0_adjointSolG_add (α c w : ℝ) :
    shearM0 (adjointSolG α c) w + α * w * deriv (adjointSolG α c) w =
      shearPhi w - α / (1 + w ^ 2) - c := by
  have h_ne : ∀ s : ℝ, s ≠ 0 → shearM0 (adjointSolG α c) s + α * s * deriv (adjointSolG α c) s =
        shearPhi s - α / (1 + s ^ 2) - c := by
    intro s hs
    rw [shearM0_apply, deriv2_adjointSolG_of_ne_zero hs,
      (hasDerivAt_adjointSolG α c s).deriv, solGwDeriv_eq_deriv_comp_inv hs, shearPhi_apply]
    have hode := adjointAuxH_ode α c (-1 / s); have h1 : 1 + s ^ 2 ≠ 0 := by positivity
    have h2 : 1 + (-1 / s) ^ 2 ≠ 0 := by positivity
    rw [show (1 + s ^ 3) * (1 / s ^ 2 * deriv (adjointAuxH α c) (-1 / s)) +
        s ^ 4 / 2 * (1 / s ^ 4 * deriv (deriv (adjointAuxH α c)) (-1 / s) -
          2 / s ^ 3 * deriv (adjointAuxH α c) (-1 / s)) +
        α * s * (1 / s ^ 2 * deriv (adjointAuxH α c) (-1 / s)) =
        (1 / 2) * deriv (deriv (adjointAuxH α c)) (-1 / s) +
          ((-1 / s) ^ 2 - α * (-1 / s)) * deriv (adjointAuxH α c) (-1 / s) by
      field_simp [hs]; ring, hode]
    field_simp [hs, h1, h2]; ring
  by_cases hw : w = 0
  · subst hw
    have hG := contDiff_adjointSolG α c
    have hd1 : Continuous (deriv (adjointSolG α c)) := hG.continuous_deriv (by simp)
    have hd2 : Continuous (deriv (deriv (adjointSolG α c))) :=
      ((contDiff_infty_iff_deriv.mp hG).2).continuous_deriv (by simp)
    have hcont_lhs : Continuous
        (fun s ↦ shearM0 (adjointSolG α c) s + α * s * deriv (adjointSolG α c) s) := by
      simp only [shearM0_apply]; fun_prop
    have hcont_rhs : Continuous (fun s ↦ shearPhi s - α / (1 + s ^ 2) - c) := by
      simp only [shearPhi_apply]
      exact (((continuous_id.div (by fun_prop) fun s ↦ by positivity).sub
        ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 * (1 - s ^ 2)).div
          (by fun_prop) fun s ↦ by positivity)).sub
        (continuous_const.div (by fun_prop) fun s ↦ by positivity)).sub continuous_const
    have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hl := hcont_lhs.continuousAt.tendsto.comp hseq
    have hr := hcont_rhs.continuousAt.tendsto.comp hseq; rw [Function.comp_def] at hl hr
    rw [show (fun n : ℕ ↦ shearM0 (adjointSolG α c) ((1 : ℝ) / ((n : ℝ) + 1)) +
        α * ((1 : ℝ) / ((n : ℝ) + 1)) * deriv (adjointSolG α c) ((1 : ℝ) / ((n : ℝ) + 1))) =
      fun n : ℕ ↦ shearPhi ((1 : ℝ) / ((n : ℝ) + 1)) -
        α / (1 + ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) - c from funext fun _ ↦ h_ne _ (by positivity)]
      at hl
    exact tendsto_nhds_unique hl hr
  · exact h_ne w hw
private lemma abs_exp_neg_sub_exp_neg_le (a b : ℝ) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * Real.exp (-min a b) := by
  have h_ord : ∀ x y : ℝ, x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ (y - x) * Real.exp (-x) := by
    intro x y hxy; rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy)))]
    have h3 := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-(y - x))] : 1 - Real.exp (-(y - x)) ≤ y - x)
      (Real.exp_pos (-x)).le
    have hexp : Real.exp (-(y - x)) * Real.exp (-x) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h_ord a b hab
  · rw [min_eq_right hba, abs_sub_comm (Real.exp (-a)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h_ord b a hba
private lemma integrable_cubic_tail (α : ℝ) (p : ℝ) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)) (Ioi 0) := by
  set M : ℝ := Real.exp ((3 / 2) * α ^ 2 * (|α| + 1))
  refine ((integrableOn_rpow_mul_exp_neg_mul_cube_Ioi hp (r := 1 / 12) (by norm_num)).const_mul
    M).mono' ((measurable_id.pow_const p).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 p),
    abs_of_pos (Real.exp_pos _)]
  have hm :=
    mul_le_mul_of_nonneg_left (exp_cubic_tail_le α t ht0.le) (Real.rpow_pos_of_pos ht0 p).le
  linarith
private lemma tendsto_intervalIntegral_solQ_zero {α c : ℝ} (hcompat : (∫ t in Ioi (0 : ℝ),
      ((α - t) / 2 + c) * t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)) = 0) :
    Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, solQ α c u) atTop (𝓝 0) := by
  set M : ℝ := Real.exp ((3 / 2) * α ^ 2 * (|α| + 1))
  let P1 : ℝ → ℝ → ℝ := fun R t ↦
    (∫ u in (-R)..R, (u - (t + α) / 2) * Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)) *
      Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)
  let P2 : ℝ → ℝ → ℝ := fun R t ↦
    ((α - t) / 2 + c) * (∫ u in (-R)..R, Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)) *
      Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)
  let bound2 : ℝ → ℝ := fun t ↦ Real.sqrt (Real.pi / 2) *
    (((|α| / 2 + |c|) * t ^ (-(1 : ℝ) / 2) + (1 / 2) * t ^ ((1 : ℝ) / 2)) *
      Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2))
  have hb2_int : IntegrableOn bound2 (Ioi 0) := by
    rw [show bound2 = fun t ↦ Real.sqrt (Real.pi / 2) *
        ((|α| / 2 + |c|) * (t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)) +
          (1 / 2) * (t ^ ((1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2))) by
      ext t; dsimp only [bound2]; ring]
    exact (((integrable_cubic_tail α (-(1 : ℝ) / 2) (by norm_num)).const_mul (|α| / 2 + |c|)).add
      ((integrable_cubic_tail α ((1 : ℝ) / 2) (by norm_num)).const_mul (1 / 2))).const_mul _
  have hgauss : ∀ t > (0 : ℝ), (∫ u : ℝ, Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)) =
      Real.sqrt (Real.pi / 2) * t ^ (-(1 : ℝ) / 2) := by
    intro t ht
    rw [MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun u : ℝ ↦ Real.exp (-2 * t * u ^ 2)) ((t + α) / 2),
      show (fun u : ℝ ↦ Real.exp (-2 * t * u ^ 2)) =
        fun u ↦ Real.exp (-(2 * t) * u ^ 2) by ext u; congr 1; ring, integral_gaussian (2 * t),
      show Real.pi / (2 * t) = (Real.pi / 2) * t⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow t, ← Real.rpow_neg ht.le]
    congr 2; ring
  have hP2_meas : ∀ R : ℝ, AEStronglyMeasurable (P2 R) (volume.restrict (Ioi (0 : ℝ))) := fun R ↦
    (AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by unfold Function.uncurry; fun_prop : Continuous (Function.uncurry fun (t u : ℝ) ↦
          Real.exp (-2 * t * (u - (t + α) / 2) ^ 2))) (-R) R).aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  have hP2_le : ∀ R ≥ (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), ‖P2 R t‖ ≤ bound2 t := by
    intro R hR t ht; have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs]; dsimp only [P2]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hint_le : |∫ u in (-R)..R, Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)| ≤
        Real.sqrt (Real.pi / 2) * t ^ (-(1 : ℝ) / 2) := by
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le),
        ← hgauss t ht0]
      have hg_int : Integrable (fun u : ℝ ↦ Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)) := by
        simpa [neg_mul] using
          (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * t)).comp_sub_right ((t + α) / 2)
      exact MeasureTheory.setIntegral_le_integral hg_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hlin : |(α - t) / 2 + c| * t ^ (-(1 : ℝ) / 2) ≤
        (|α| / 2 + |c|) * t ^ (-(1 : ℝ) / 2) + (1 / 2) * t ^ ((1 : ℝ) / 2) := by
      have s1 := abs_add_le ((α - t) / 2) c; have s2 := abs_sub α t
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at s1; rw [abs_of_pos ht0] at s2
      have hp := mul_le_mul_of_nonneg_right
        (by linarith : |(α - t) / 2 + c| ≤ |α| / 2 + |c| + t / 2)
        (Real.rpow_pos_of_pos ht0 (-(1 : ℝ) / 2)).le
      have hpow : t * t ^ (-(1 : ℝ) / 2) = t ^ ((1 : ℝ) / 2) := by
        have h1 : t ^ (1 : ℝ) * t ^ (-(1 : ℝ) / 2) = t ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add ht0]; norm_num
        simpa [Real.rpow_one] using h1
      linarith
    have hm := mul_le_mul_of_nonneg_left hint_le (abs_nonneg ((α - t) / 2 + c))
    have hexp_pos : 0 ≤ Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2) := (Real.exp_pos _).le
    dsimp only [bound2]
    calc |(α - t) / 2 + c| * |∫ u in (-R)..R, Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)| *
          Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)
        ≤ (|(α - t) / 2 + c| * (Real.sqrt (Real.pi / 2) * t ^ (-(1 : ℝ) / 2))) *
            Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2) := mul_le_mul_of_nonneg_right hm hexp_pos
      _ = Real.sqrt (Real.pi / 2) * ((|(α - t) / 2 + c| * t ^ (-(1 : ℝ) / 2)) *
            Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)) := by ring
      _ ≤ Real.sqrt (Real.pi / 2) *
            (((|α| / 2 + |c|) * t ^ (-(1 : ℝ) / 2) + (1 / 2) * t ^ ((1 : ℝ) / 2)) *
              Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlin hexp_pos) (Real.sqrt_nonneg _)
  have hP1_lim : Tendsto (fun R : ℝ ↦ ∫ t in Ioi (0 : ℝ), P1 R t) atTop (𝓝 0) := by
    set I0 : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (0 : ℕ) * Real.exp (-(1 / 12) * t ^ 3)
    have h_upper : Tendsto (fun R : ℝ ↦
        M * (64 / R ^ 3 + 8 * |α| / R + I0 / (2 * R))) atTop (𝓝 0) := by
      have hr1 : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h1 : Tendsto (fun R : ℝ ↦ 64 / R ^ 3) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (hr1.comp (tendsto_pow_atTop (by norm_num))).const_mul 64
      have h2 : Tendsto (fun R : ℝ ↦ 8 * |α| / R) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hr1.const_mul (8 * |α|)
      have h3 : Tendsto (fun R : ℝ ↦ I0 / (2 * R)) atTop (𝓝 0) := by
        rw [show (fun R : ℝ ↦ I0 / (2 * R)) = fun R ↦ (I0 / 2) * R⁻¹ by ext R; ring]
        simpa using hr1.const_mul (I0 / 2)
      simpa using ((h1.add h2).add h3).const_mul M
    refine squeeze_zero_norm' ?_ h_upper
    filter_upwards [Filter.eventually_ge_atTop (2 * |α| + 1)] with R hR
    have hR_pos : 0 < R := by linarith [abs_nonneg α]
    have h_ftc : ∀ t > (0 : ℝ),
        (∫ u in (-R)..R, (u - (t + α) / 2) * Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)) =
          (Real.exp (-2 * t * (-R - (t + α) / 2) ^ 2) -
            Real.exp (-2 * t * (R - (t + α) / 2) ^ 2)) / (4 * t) := by
      intro t ht; set m : ℝ := (t + α) / 2
      let ant : ℝ → ℝ := fun u ↦ -(1 / (4 * t)) * Real.exp (-2 * t * (u - m) ^ 2)
      have hd : ∀ u ∈ Set.uIcc (-R) R,
          HasDerivAt ant ((u - m) * Real.exp (-2 * t * (u - m) ^ 2)) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ ↦ (x - m) ^ 2) (2 * (u - m)) u :=
          (((hasDerivAt_id' u).sub_const m).pow 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x ↦ -2 * t * (x - m) ^ 2) (-4 * t * (u - m)) u := by
          convert h1.const_mul (-2 * t) using 1; ring
        refine (h2.exp.const_mul (-(1 / (4 * t)))).congr_deriv ?_
        have ht_ne : t ≠ 0 := ht.ne'; field_simp [ht_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) (-R) R)]
      dsimp only [ant]; ring
    let d1 : ℝ → ℝ := fun t ↦ R * (t ^ (1 : ℕ) * Real.exp (-(R ^ 2 / 8) * t))
    let d2 : ℝ → ℝ := fun t ↦ (R * |α|) * (t ^ (0 : ℕ) * Real.exp (-(R ^ 2 / 8) * t))
    let d3 : ℝ → ℝ := fun t ↦ (1 / (2 * R)) * (t ^ (0 : ℕ) * Real.exp (-(1 / 12) * t ^ 3))
    let domR : ℝ → ℝ := fun t ↦ M * ((d1 t + d2 t) + d3 t)
    have hR2_pos : 0 < R ^ 2 / 8 := by positivity
    have j1 : IntegrableOn d1 (Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_mul_Ioi 1 hR2_pos).const_mul R
    have j2 : IntegrableOn d2 (Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_mul_Ioi 0 hR2_pos).const_mul (R * |α|)
    have j3 : IntegrableOn d3 (Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_mul_cube_Ioi 0 (r := 1 / 12) (by norm_num)).const_mul _
    have hdom_int : IntegrableOn domR (Ioi 0) := ((j1.add j2).add j3).const_mul M
    have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖P1 R t‖ ≤ domR t := by
      intro t ht; have ht0 : 0 < t := ht; rw [Real.norm_eq_abs]; dsimp only [P1]
      rw [h_ftc t ht0, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * t),
        abs_of_pos (Real.exp_pos _)]
      have hexp_tail := exp_cubic_tail_le α t ht0.le
      by_cases htR : t ≤ R
      · set m : ℝ := (t + α) / 2
        have hm : 2 * |m| ≤ t + |α| := by
          have ha := abs_add_le t α; have hm2 : t + α = 2 * m := by dsimp [m]; ring
          rw [abs_of_pos ht0, hm2, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at ha; exact ha
        rcases abs_le.mp (by linarith : |m| ≤ (3 / 4) * R) with ⟨hml, hmu⟩
        have hsq1 : R ^ 2 / 16 ≤ (-R - m) ^ 2 := by nlinarith
        have hsq2 : R ^ 2 / 16 ≤ (R - m) ^ 2 := by nlinarith
        have hmin : (R ^ 2 / 8) * t ≤ min (2 * t * (-R - m) ^ 2) (2 * t * (R - m) ^ 2) :=
          le_min (by linarith [mul_le_mul_of_nonneg_left hsq1 ht0.le])
            (by linarith [mul_le_mul_of_nonneg_left hsq2 ht0.le])
        have hexp_diff : |Real.exp (-2 * t * (-R - m) ^ 2) - Real.exp (-2 * t * (R - m) ^ 2)| ≤
            4 * t * R * (t + |α|) * Real.exp (-(R ^ 2 / 8) * t) := by
          have hdiff := abs_exp_neg_sub_exp_neg_le (2 * t * (-R - m) ^ 2) (2 * t * (R - m) ^ 2)
          have h_alg : |2 * t * (-R - m) ^ 2 - 2 * t * (R - m) ^ 2| = 8 * t * R * |m| := by
            rw [show 2 * t * (-R - m) ^ 2 - 2 * t * (R - m) ^ 2 = (8 * t * R) * m by ring,
              abs_mul, abs_of_pos (by positivity : 0 < 8 * t * R)]
          have hm1 : 8 * t * R * |m| ≤ 4 * t * R * (t + |α|) := by
            linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * t * R)]
          rw [show -2 * t * (-R - m) ^ 2 = -(2 * t * (-R - m) ^ 2) by ring,
            show -2 * t * (R - m) ^ 2 = -(2 * t * (R - m) ^ 2) by ring]
          exact hdiff.trans (by
            rw [h_alg]; exact mul_le_mul hm1 (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_pos _).le (by positivity))
        have hdiv : |Real.exp (-2 * t * (-R - m) ^ 2) - Real.exp (-2 * t * (R - m) ^ 2)| /
            (4 * t) ≤ R * (t + |α|) * Real.exp (-(R ^ 2 / 8) * t) := by
          rw [div_le_iff₀ (by positivity : 0 < 4 * t)]; linarith
        have hexp_M : Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2) ≤ M := by
          have hle : Real.exp (-(1 / 12) * t ^ 3) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg ht0.le 3])
          nlinarith [hexp_tail, Real.exp_pos ((3 / 2) * α ^ 2 * (|α| + 1))]
        have hprod := mul_le_mul hdiv hexp_M (Real.exp_pos _).le (by positivity)
        have hextra : 0 ≤ M * d3 t := by dsimp [d3]; positivity
        dsimp only [domR, d1, d2]; nlinarith [pow_one t, pow_zero t]
      · rw [not_le] at htR
        have hdiff_le : |Real.exp (-2 * t * (-R - (t + α) / 2) ^ 2) -
            Real.exp (-2 * t * (R - (t + α) / 2) ^ 2)| ≤ 2 := by
          refine (abs_sub _ _).trans ?_
          have e1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (-R - (t + α) / 2)] :
            -2 * t * (-R - (t + α) / 2) ^ 2 ≤ 0)
          have e2 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (R - (t + α) / 2)] :
            -2 * t * (R - (t + α) / 2) ^ 2 ≤ 0)
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith
        have hdiv : |Real.exp (-2 * t * (-R - (t + α) / 2) ^ 2) -
            Real.exp (-2 * t * (R - (t + α) / 2) ^ 2)| / (4 * t) ≤ 1 / (2 * R) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [mul_le_mul_of_nonneg_right hdiff_le (by positivity : 0 ≤ 2 * R)]
        have hprod := mul_le_mul hdiv hexp_tail (Real.exp_pos _).le (by positivity)
        have hextra : 0 ≤ M * (d1 t + d2 t) := by dsimp [d1, d2]; positivity
        dsimp only [domR, d3]; nlinarith [pow_zero t]
    have hint_domR : (∫ t in Ioi (0 : ℝ), domR t) =
        M * (64 / R ^ 3 + 8 * |α| / R + I0 / (2 * R)) := by
      dsimp only [domR]
      rw [integral_const_mul, MeasureTheory.integral_add (f := fun t ↦ d1 t + d2 t) (j1.add j2) j3,
        MeasureTheory.integral_add j1 j2]
      dsimp only [d1, d2, d3]; rw [integral_const_mul, integral_const_mul, integral_const_mul]
      have v1 : (∫ t in Ioi (0 : ℝ), t ^ (1 : ℕ) * Real.exp (-(R ^ 2 / 8) * t)) =
          (1 / (R ^ 2 / 8)) ^ (2 : ℝ) * Real.Gamma 2 := by
        rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hR2_pos]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by norm_num [neg_mul]
      have v0 : (∫ t in Ioi (0 : ℝ), t ^ (0 : ℕ) * Real.exp (-(R ^ 2 / 8) * t)) =
          (1 / (R ^ 2 / 8)) ^ (1 : ℝ) * Real.Gamma 1 := by
        rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1) hR2_pos]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by norm_num [neg_mul]
      have hG2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
        norm_num
      rw [v1, v0, hG2, Real.Gamma_one, Real.rpow_two, Real.rpow_one]
      dsimp only [I0]; field_simp [hR_pos.ne']; ring
    rw [← hint_domR]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hdom_int ?_)
    · refine Integrable.norm (hdom_int.mono' ?_ ?_)
      · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (by unfold Function.uncurry; fun_prop : Continuous (Function.uncurry fun (t u : ℝ) ↦
            (u - (t + α) / 2) * Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)))
          (-R) R).aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hpt t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hpt t ht
  have hP2_lim : Tendsto (fun R : ℝ ↦ ∫ t in Ioi (0 : ℝ), P2 R t) atTop (𝓝 0) := by
    let limF : ℝ → ℝ := fun t ↦ Real.sqrt (Real.pi / 2) *
      (((α - t) / 2 + c) * t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2))
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioi (0 : ℝ))) (F := P2) (f := limF) bound2
      (Eventually.of_forall hP2_meas)
      (by
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hP2_le R hR t ht)
      hb2_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hg_int : Integrable (fun u : ℝ ↦ Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)) := by
          simpa [neg_mul] using
            (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * t)).comp_sub_right ((t + α) / 2)
        have hlim := intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
        rw [hgauss t ht0] at hlim
        have hlim2 := (hlim.const_mul ((α - t) / 2 + c)).mul_const
          (Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2))
        have heq_fn : (fun R : ℝ ↦
            (((α - t) / 2 + c) * ∫ x in (-R)..(id R), Real.exp (-2 * t * (x - (t + α) / 2) ^ 2)) *
              Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)) = fun R ↦ P2 R t := rfl
        rwa [heq_fn, show (((α - t) / 2 + c) * (Real.sqrt (Real.pi / 2) * t ^ (-(1 : ℝ) / 2))) *
          Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2) = limF t by dsimp [limF]; ring] at hlim2)
    rwa [show (∫ t in Ioi (0 : ℝ), limF t) = 0 by
      dsimp only [limF]; rw [integral_const_mul, hcompat, mul_zero]] at hdct
  have hcomb := (hP1_lim.add hP2_lim).const_mul 2
  simp only [add_zero, mul_zero] at hcomb; refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
  have hle_R : -R ≤ R := (by linarith); have hR0 : 0 ≤ R := by linarith
  unfold solQ; rw [intervalIntegral.integral_const_mul]; congr 1
  have hprod_int : Integrable
      (Function.uncurry fun u t : ℝ ↦ (u - t + c) * Real.exp (kernelU α u t))
      ((volume.restrict (Set.uIoc (-R) R)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hfin : volume (Set.uIoc (-R) R) < ⊤ := by
      rw [Set.uIoc_of_le hle_R, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    let domU : ℝ → ℝ := fun t ↦ M * ((R + |c|) * (t ^ (0 : ℕ) * Real.exp (-(1 / 12) * t ^ 3)) +
      t ^ (1 : ℕ) * Real.exp (-(1 / 12) * t ^ 3))
    have hdomU : Integrable domU (volume.restrict (Ioi (0 : ℝ))) :=
      (((integrableOn_pow_mul_exp_neg_mul_cube_Ioi 0 (r := 1 / 12) (by norm_num)).const_mul
        (R + |c|)).add
        (integrableOn_pow_mul_exp_neg_mul_cube_Ioi 1 (r := 1 / 12) (by norm_num))).const_mul M
    refine ((integrableOn_const hfin.ne : Integrable (fun _ : ℝ ↦ (1 : ℝ)) _).mul_prod hdomU).mono'
      (Continuous.aestronglyMeasurable (by unfold Function.uncurry kernelU; fun_prop)) ?_
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume).restrict
        (Set.uIoc (-R) R ×ˢ Ioi (0 : ℝ)), p ∈ Set.uIoc (-R) R ×ˢ Ioi (0 : ℝ) :=
      MeasureTheory.ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Ioi)
    rw [← MeasureTheory.Measure.prod_restrict] at hae_prod
    filter_upwards [hae_prod] with ⟨u, t⟩ ⟨hu, ht⟩
    rw [Set.uIoc_of_le hle_R] at hu; have hu_abs : |u| ≤ R := abs_le.mpr ⟨hu.1.le, hu.2⟩
    have ht0 : 0 ≤ t := le_of_lt ht; dsimp only [Function.uncurry]
    rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs : |u - t + c| ≤ (R + |c|) + t := by linarith [abs_sub_add_le_of_nonneg u c t ht0]
    calc |u - t + c| * Real.exp (kernelU α u t)
        ≤ ((R + |c|) + t) * (M * Real.exp (-(1 / 12) * t ^ 3)) :=
          mul_le_mul habs (exp_kernelU_le α u t ht0) (Real.exp_pos _).le (by positivity)
      _ = domU t := by dsimp [domU]; ring
  have hP12_eq : ∀ t ∈ Ioi (0 : ℝ),
      (∫ u in (-R)..R, (u - t + c) * Real.exp (kernelU α u t)) = P1 R t + P2 R t := by
    intro t _
    have hsplit : (fun u ↦ (u - t + c) * Real.exp (kernelU α u t)) =
        fun u ↦ ((u - (t + α) / 2) * Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)) *
          Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2) +
          (((α - t) / 2 + c) * Real.exp (-2 * t * (u - (t + α) / 2) ^ 2)) *
          Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2) := by
      ext u
      rw [kernelU_eq_sq, show -2 * t * (u - (t + α) / 2) ^ 2 - t ^ 3 / 6 + α ^ 2 * t / 2 =
        (-2 * t * (u - (t + α) / 2) ^ 2) + (-t ^ 3 / 6 + α ^ 2 * t / 2) by ring, Real.exp_add]
      ring
    rw [hsplit, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) (-R) R)
      (Continuous.intervalIntegrable (by fun_prop) (-R) R),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
  have hP2_int : IntegrableOn (P2 R) (Ioi 0) := hb2_int.mono' (hP2_meas R)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hP2_le R hR0 t ht)
  have hsum_int : IntegrableOn (fun t ↦ ∫ u in (-R)..R, (u - t + c) * Real.exp (kernelU α u t))
      (Ioi 0) := by
    rw [show (fun t ↦ ∫ u in (-R)..R, (u - t + c) * Real.exp (kernelU α u t)) =
      fun t ↦ ∫ u in Set.Ioc (-R) R, (u - t + c) * Real.exp (kernelU α u t) from
        funext fun _ ↦ intervalIntegral.integral_of_le hle_R, IntegrableOn]
    have hp := hprod_int; rw [Set.uIoc_of_le hle_R] at hp; exact hp.swap.integral_prod_left
  have hP1_int : IntegrableOn (P1 R) (Ioi 0) := (hsum_int.sub hP2_int).congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Pi.sub_apply]; linarith [hP12_eq t ht])
  have hswap := MeasureTheory.intervalIntegral_integral_swap hprod_int
  rw [setIntegral_congr_fun measurableSet_Ioi hP12_eq,
    MeasureTheory.integral_add hP1_int hP2_int] at hswap
  exact hswap.symm
/-- When the Gaussian-moment compatibility condition holds, `adjointSolG α c w` coincides with
the inverse-chart profile `adjointAuxH α c (-1 / w)` for all $w \neq 0$. -/
theorem adjointSolG_eq_adjointAuxH {α c : ℝ} (hcompat : (∫ t in Ioi (0 : ℝ),
      ((α - t) / 2 + c) * t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)) = 0)
    {w : ℝ} (hw : w ≠ 0) :
    adjointSolG α c w = adjointAuxH α c (-1 / w) := by
  let D : ℝ → ℝ := fun s ↦ adjointSolG α c s - adjointAuxH α c (-1 / s)
  have hD_deriv : ∀ s : ℝ, s ≠ 0 → HasDerivAt D 0 s := by
    intro s hs
    have h_inv : HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / s ^ 2) s :=
      (((hasDerivAt_const s (-1 : ℝ)).div (hasDerivAt_id' s) hs)).congr_deriv (by ring)
    refine ((hasDerivAt_adjointSolG α c s).sub
      ((hasDerivAt_adjointAuxH α c (-1 / s)).comp s h_inv)).congr_deriv ?_
    rw [solGwDeriv_eq_deriv_comp_inv hs, deriv_adjointAuxH]; ring
  have hD_const : ∀ a b : ℝ, (∀ x ∈ Set.uIcc a b, x ≠ 0) → D b = D a := by
    intro a b hne
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hD_deriv x (hne x hx))
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) (volume : Measure ℝ) a b)
    simp only [intervalIntegral.integral_zero] at hftc; linarith
  have hpos : ∀ s : ℝ, 0 < s → D s = 0 := by
    intro s hs; have h1 : D 1 = 0 := by simp [D, adjointSolG]
    rw [← h1]; refine hD_const 1 s fun x hx ↦ ?_; have hmin : 0 < min 1 s := lt_min zero_lt_one hs
    rw [Set.uIcc] at hx; linarith [hx.1]
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · have h_eq_m1 : D w = D (-1) := hD_const (-1) w fun x hx ↦ by
      have hmax : max (-1) w < 0 := max_lt (by norm_num) hlt; rw [Set.uIcc] at hx; linarith [hx.2]
    suffices hDm1 : D (-1) = 0 by dsimp only [D] at h_eq_m1 hDm1; linarith
    let ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1); let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
    have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hR_lim : Tendsto R atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hconst_seq : ∀ n : ℕ, D (-1) =
        (adjointSolG α c (-ε n) - adjointSolG α c (ε n)) + ∫ u in (-R n)..(R n), solQ α c u := by
      intro n
      have h_neg : D (-ε n) = D (-1) := hD_const (-1) (-ε n) fun x hx ↦ by
        have hm : max (-1) (-ε n) < 0 := max_lt (by norm_num) (neg_lt_zero.mpr (hε_pos n))
        rw [Set.uIcc] at hx; linarith [hx.2]
      have h_pos_n : D (ε n) = 0 := hpos (ε n) (hε_pos n)
      have hinv1 : -1 / (-ε n) = R n := by dsimp [ε, R]; field_simp
      have hinv2 : -1 / (ε n) = -R n := by dsimp [ε, R]; field_simp
      have hH_diff : adjointAuxH α c (-R n) - adjointAuxH α c (R n) =
          ∫ u in (-R n)..(R n), solQ α c u := by
        unfold adjointAuxH
        have hlog : Real.log (1 + (-R n) ^ 2) = Real.log (1 + (R n) ^ 2) := by rw [neg_sq]
        have hint := intervalIntegral.integral_add_adjacent_intervals
          ((contDiff_solQ α c).continuous.intervalIntegrable (μ := volume) (-R n) 0)
          ((contDiff_solQ α c).continuous.intervalIntegrable (μ := volume) 0 (R n))
        rw [intervalIntegral.integral_symm 0 (-R n)] at *; linarith
      dsimp only [D] at h_neg h_pos_n ⊢; rw [hinv1] at h_neg; rw [hinv2] at h_pos_n; linarith
    have hG_cont := (contDiff_adjointSolG α c).continuous
    have hG_diff_lim : Tendsto (fun n ↦ adjointSolG α c (-ε n) - adjointSolG α c (ε n))
        atTop (𝓝 0) := by
      have l1 : Tendsto ((adjointSolG α c) ∘ fun n ↦ -ε n) atTop (𝓝 (adjointSolG α c 0)) :=
        hG_cont.continuousAt.tendsto.comp (by simpa using hε_lim.neg)
      have l2 : Tendsto ((adjointSolG α c) ∘ ε) atTop (𝓝 (adjointSolG α c 0)) :=
        hG_cont.continuousAt.tendsto.comp hε_lim
      simpa [Function.comp_def] using l1.sub l2
    have h_zero := hG_diff_lim.add ((tendsto_intervalIntegral_solQ_zero hcompat).comp hR_lim)
    simp only [add_zero] at h_zero
    exact tendsto_nhds_unique tendsto_const_nhds (h_zero.congr fun n ↦ (hconst_seq n).symm)
  · have hDw := hpos w hgt; dsimp only [D] at hDw; linarith
/-- Projective lift $\widetilde{G}_{\alpha, c}(\vartheta)$ of `adjointSolG α c` across $\cos
\vartheta = 0$ via $w = \tan \vartheta$. -/
def adjointLift (α c θ : ℝ) : ℝ := if Real.cos θ = 0 then 0 else adjointSolG α c (Real.tan θ)
lemma adjointLift_of_cos_ne_zero {α c θ : ℝ} (h : Real.cos θ ≠ 0) :
    adjointLift α c θ = adjointSolG α c (Real.tan θ) := by
  unfold adjointLift; split_ifs with h0
  · exact absurd h0 h
  · rfl
@[simp]
lemma adjointLift_of_cos_eq_zero {α c θ : ℝ} (h : Real.cos θ = 0) : adjointLift α c θ = 0 := by
  unfold adjointLift; split_ifs; rfl
/-- Under the Gaussian-moment compatibility condition, `adjointLift α c` is smooth ($C^\infty$)
and $\pi$-periodic on $\mathbb{R}$. -/
theorem contDiff_adjointLift {α c : ℝ} (hcompat : (∫ t in Ioi (0 : ℝ),
      ((α - t) / 2 + c) * t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)) = 0) :
    ContDiff ℝ ∞ (adjointLift α c) ∧ Function.Periodic (adjointLift α c) Real.pi := by
  refine ⟨?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro θ₀
    by_cases hcos : Real.cos θ₀ = 0
    · have hsin : Real.sin θ₀ ≠ 0 := by
        intro hs; have h1 := Real.sin_sq_add_cos_sq θ₀; rw [hs, hcos] at h1; norm_num at h1
      have h_smooth : ContDiffAt ℝ ∞ (fun θ : ℝ ↦ adjointAuxH α c (-Real.cos θ / Real.sin θ)) θ₀ :=
        (contDiff_adjointAuxH α c).contDiffAt.comp θ₀
          ((Real.contDiff_cos.neg.contDiffAt).div Real.contDiff_sin.contDiffAt hsin)
      refine h_smooth.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ne.preimage Real.continuous_sin).mem_nhds hsin] with θ hθ_sin
      dsimp only [adjointLift]; split_ifs with hθ_cos
      · simp [hθ_cos, adjointAuxH_zero]
      · have htan_ne : Real.tan θ ≠ 0 := by
          rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hθ_sin hθ_cos
        rw [adjointSolG_eq_adjointAuxH hcompat htan_ne]
        congr 1; rw [Real.tan_eq_sin_div_cos]; field_simp [hθ_sin, hθ_cos]
    · have h_smooth : ContDiffAt ℝ ∞ (fun θ : ℝ ↦ adjointSolG α c (Real.sin θ / Real.cos θ)) θ₀ :=
        (contDiff_adjointSolG α c).contDiffAt.comp θ₀
          (Real.contDiff_sin.contDiffAt.div Real.contDiff_cos.contDiffAt hcos)
      refine h_smooth.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ne.preimage Real.continuous_cos).mem_nhds hcos] with θ hθ_cos
      rw [adjointLift_of_cos_ne_zero hθ_cos, Real.tan_eq_sin_div_cos]
  · intro θ
    by_cases hcos : Real.cos θ = 0
    · have hcos2 : Real.cos (θ + Real.pi) = 0 := by rw [Real.cos_add_pi, hcos, neg_zero]
      rw [adjointLift_of_cos_eq_zero hcos2, adjointLift_of_cos_eq_zero hcos]
    · have hcos2 : Real.cos (θ + Real.pi) ≠ 0 := by rw [Real.cos_add_pi]; exact neg_ne_zero.mpr hcos
      rw [adjointLift_of_cos_ne_zero hcos2, adjointLift_of_cos_ne_zero hcos, Real.tan_add_pi]
private lemma abs_le_of_mem_uIoc {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) {x : ℝ}
    (hx : x ∈ Set.uIoc a b) : |x| ≤ M := by
  rw [Set.uIoc] at hx; rcases abs_le.mp ha with ⟨hal, hau⟩; rcases abs_le.mp hb with ⟨hbl, hbu⟩
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at hx
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [min_eq_right hba, max_eq_left hba] at hx
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
private lemma continuousOn_solQ_box (A B U : ℝ) (hB : 0 ≤ B) (hU : 0 ≤ U) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ solQ p.1 p.2.1 p.2.2)
      (Icc (-A) A ×ˢ (Icc (-B) B ×ˢ Icc (-U) U)) := by
  set M_A : ℝ := Real.exp ((3 / 2) * A ^ 2 * (A + 1))
  let dom : ℝ → ℝ := fun t ↦ M_A * ((U + B) * (t ^ (0 : ℕ) * Real.exp (-(1 / 12) * t ^ 3)) +
    t ^ (1 : ℕ) * Real.exp (-(1 / 12) * t ^ 3))
  have hdom : IntegrableOn dom (Ioi 0) :=
    (((integrableOn_pow_mul_exp_neg_mul_cube_Ioi 0 (r := 1 / 12) (by norm_num)).const_mul
      (U + B)).add
      (integrableOn_pow_mul_exp_neg_mul_cube_Ioi 1 (r := 1 / 12) (by norm_num))).const_mul M_A
  refine continuousOn_const.mul (MeasureTheory.continuousOn_of_dominated
    (fun p _ ↦ Continuous.aestronglyMeasurable (by unfold kernelU; fun_prop))
    (fun p hp ↦ ?_) hdom
    (Eventually.of_forall fun t ↦ Continuous.continuousOn (by unfold kernelU; fun_prop)))
  rcases hp with ⟨hα_m, hc_m, hu_m⟩
  have hα : |p.1| ≤ A := abs_le.mpr hα_m; have hc : |p.2.1| ≤ B := abs_le.mpr hc_m
  have hu : |p.2.2| ≤ U := abs_le.mpr hu_m
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hM_le : Real.exp ((3 / 2) * p.1 ^ 2 * (|p.1| + 1)) ≤ M_A := by
    refine Real.exp_le_exp.mpr ?_
    have hα2 : p.1 ^ 2 ≤ A ^ 2 := by rw [← sq_abs p.1]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hexp := (exp_kernelU_le p.1 p.2.2 t ht0).trans
    (mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le)
  have habs : |p.2.2 - t + p.2.1| ≤ (U + B) + t := by
    linarith [abs_sub_add_le_of_nonneg p.2.2 p.2.1 t ht0]
  calc |p.2.2 - t + p.2.1| * Real.exp (kernelU p.1 p.2.2 t)
      ≤ ((U + B) + t) * (M_A * Real.exp (-(1 / 12) * t ^ 3)) :=
        mul_le_mul habs hexp (Real.exp_pos _).le (by positivity)
    _ = dom t := by dsimp [dom]; ring
private lemma continuousOn_momentJ_box (A B δ : ℝ) (hA : 0 ≤ A) (hAδ : A * δ ≤ 1 / 2) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ momentJ p.1 k p.2.2)
      (Icc (-A) A ×ˢ (Icc (-B) B ×ˢ Icc (-δ) δ)) := by
  refine MeasureTheory.continuousOn_of_dominated
    (fun p _ ↦ Continuous.aestronglyMeasurable (by unfold kernelW; fun_prop))
    (fun p hp ↦ ?_) (integrableOn_pow_mul_exp_neg_mul_Ioi k (r := 5 / 32) (by norm_num))
    (Eventually.of_forall fun τ ↦ Continuous.continuousOn (by unfold kernelW; fun_prop))
  rcases hp with ⟨hα_m, _, hw_m⟩
  have hαw : |p.1 * p.2.2| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul (abs_le.mpr hα_m) (abs_le.mpr hw_m) (abs_nonneg _) hA).trans hAδ
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hτ0 : 0 ≤ τ := le_of_lt hτ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hτ0 k), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (kernelW_le_linear hαw hτ0)) (pow_nonneg hτ0 k)
/-- Uniform quantitative bounds on `|adjointSolG α c w|`, `|(1 + w^2) deriv (adjointSolG α c)
w|`, and `|(1 + w^2) deriv (deriv (adjointSolG α c)) w|` over compact parameter ranges $|\alpha|
\le A$, $|c| \le B$ whenever the Gaussian-moment compatibility condition holds. -/
theorem exists_uniform_bound_adjointSolG (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ α c : ℝ, |α| ≤ A → |c| ≤ B → (∫ t in Ioi (0 : ℝ),
        ((α - t) / 2 + c) * t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6 + α ^ 2 * t / 2)) = 0 →
      ∀ w : ℝ, |adjointSolG α c w| ≤ C ∧ |(1 + w ^ 2) * deriv (adjointSolG α c) w| ≤ C ∧
        |(1 + w ^ 2) * deriv (deriv (adjointSolG α c)) w| ≤ C := by
  set δ : ℝ := 1 / (3 * (A + 1)); have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hAδ_lt : A * δ < 1 / 2 := by
    dsimp [δ]; rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set U : ℝ := 3 * (A + 1); have hU_pos : 0 < U := by dsimp [U]; positivity
  set K_out : Set (ℝ × ℝ × ℝ) := Icc (-A) A ×ˢ (Icc (-B) B ×ˢ Icc (-U) U)
  set K_loc : Set (ℝ × ℝ × ℝ) := Icc (-A) A ×ˢ (Icc (-B) B ×ˢ Icc (-δ) δ)
  have hK_out_comp : IsCompact K_out := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_loc_comp : IsCompact K_loc := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hQ_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ solQ p.1 p.2.1 p.2.2) K_out :=
    continuousOn_solQ_box A B U hB hU_pos.le
  obtain ⟨CQ, hCQ⟩ := hK_out_comp.exists_bound_of_continuousOn hQ_cont
  have hdH_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ deriv (adjointAuxH p.1 p.2.1) p.2.2) K_out := by
    intro p hp
    rw [show (fun q : ℝ × ℝ × ℝ ↦ deriv (adjointAuxH q.1 q.2.1) q.2.2) =
      fun q ↦ q.2.2 / (1 + q.2.2 ^ 2) - solQ q.1 q.2.1 q.2.2 from
        funext fun _ ↦ deriv_adjointAuxH _ _ _]
    exact (continuous_snd.snd.div (continuous_const.add (continuous_snd.snd.pow 2))
      fun q ↦ ne_of_gt (by dsimp; positivity)).continuousWithinAt.sub (hQ_cont p hp)
  have hd2H_cont : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ deriv (deriv (adjointAuxH p.1 p.2.1)) p.2.2) K_out := by
    intro p hp
    rw [show (fun q : ℝ × ℝ × ℝ ↦ deriv (deriv (adjointAuxH q.1 q.2.1)) q.2.2) =
      fun q ↦ (1 - q.2.2 ^ 2) / (1 + q.2.2 ^ 2) ^ 2 -
        (2 * (q.2.2 + q.2.1) - 2 * (q.2.2 ^ 2 - q.1 * q.2.2) * solQ q.1 q.2.1 q.2.2) from
        funext fun _ ↦ (hasDerivAt_deriv_adjointAuxH _ _ _).deriv]
    have c1 : Continuous (fun q : ℝ × ℝ × ℝ ↦ (1 - q.2.2 ^ 2) / (1 + q.2.2 ^ 2) ^ 2) :=
      (continuous_const.sub (continuous_snd.snd.pow 2)).div
        ((continuous_const.add (continuous_snd.snd.pow 2)).pow 2) fun q ↦ by positivity
    have c2 : Continuous (fun q : ℝ × ℝ × ℝ ↦ 2 * (q.2.2 + q.2.1)) := by fun_prop
    have c3 : Continuous (fun q : ℝ × ℝ × ℝ ↦ 2 * (q.2.2 ^ 2 - q.1 * q.2.2)) := by fun_prop
    exact c1.continuousWithinAt.sub
      (c2.continuousWithinAt.sub (c3.continuousWithinAt.mul (hQ_cont p hp)))
  have h1u2_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ 1 + p.2.2 ^ 2) := by fun_prop
  have hu2_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2) := by fun_prop
  have h2u_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ 2 * p.2.2) := by fun_prop
  obtain ⟨CH1, hCH1⟩ := hK_out_comp.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ × ℝ ↦ (1 + p.2.2 ^ 2) * deriv (adjointAuxH p.1 p.2.1) p.2.2)
    (fun p hp ↦ h1u2_cont.continuousWithinAt.mul (hdH_cont p hp))
  obtain ⟨CH2, hCH2⟩ := hK_out_comp.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ × ℝ ↦ (1 + p.2.2 ^ 2) *
      (p.2.2 ^ 2 * deriv (deriv (adjointAuxH p.1 p.2.1)) p.2.2 +
        2 * p.2.2 * deriv (adjointAuxH p.1 p.2.1) p.2.2))
    (fun p hp ↦ h1u2_cont.continuousWithinAt.mul
      ((hu2_cont.continuousWithinAt.mul (hd2H_cont p hp)).add
        (h2u_cont.continuousWithinAt.mul (hdH_cont p hp))))
  have hK_loc_sub : ∀ p ∈ K_loc, |p.1 * p.2.2| < 1 / 2 := by
    rintro ⟨α, c, w⟩ ⟨hα_m, _, hw_m⟩; dsimp only; rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul (abs_le.mpr hα_m) (abs_le.mpr hw_m) (abs_nonneg _) hA) hAδ_lt
  have hJ_loc : ∀ k : ℕ, ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ momentJ p.1 k p.2.2) K_loc :=
    fun k ↦ continuousOn_momentJ_box A B δ hA hAδ_lt.le k
  have hdJ_loc : ∀ k : ℕ, ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ deriv (momentJ p.1 k) p.2.2) K_loc := by
    intro k
    refine ContinuousOn.congr ?_ (fun p hp ↦ (hasDerivAt_momentJ p.1 k (hK_loc_sub p hp)).deriv)
    have c1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ -2 * p.1) := by fun_prop
    have c2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ 6 * p.2.2 ^ 2 + 4 * p.1 * p.2.2 ^ 3) := by fun_prop
    have c3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ 4 * p.2.2 ^ 5) := by fun_prop
    exact fun p hp ↦ ((c1.continuousWithinAt.mul (hJ_loc (k + 1) p hp)).sub
        (c2.continuousWithinAt.mul (hJ_loc (k + 2) p hp))).sub
      (c3.continuousWithinAt.mul (hJ_loc (k + 3) p hp))
  have hsolG1_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ solGwDeriv p.1 p.2.1 p.2.2) K_loc := by
    have crat : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2 / (1 + p.2.2 ^ 2)) :=
      continuous_snd.snd.div (continuous_const.add (continuous_snd.snd.pow 2)) fun p ↦ by positivity
    have p0 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1 + p.2.1) := by fun_prop
    have p1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2 + p.1 * p.2.2 ^ 3) := by fun_prop
    have p2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 5) := by fun_prop
    intro p hp; unfold solGwDeriv
    exact crat.continuousWithinAt.sub (continuousWithinAt_const.mul
      (((p0.continuousWithinAt.mul (hJ_loc 0 p hp)).add
        (p1.continuousWithinAt.mul (hJ_loc 1 p hp))).add
        (p2.continuousWithinAt.mul (hJ_loc 2 p hp))))
  have hsolG2_cont : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ deriv (solGwDeriv p.1 p.2.1) p.2.2) K_loc := by
    have hform : ∀ p ∈ K_loc, deriv (solGwDeriv p.1 p.2.1) p.2.2 =
        (1 - p.2.2 ^ 2) / (1 + p.2.2 ^ 2) ^ 2 - 2 * ((p.1 + p.2.1) * deriv (momentJ p.1 0) p.2.2 +
            ((2 * p.2.2 + 3 * p.1 * p.2.2 ^ 2) * momentJ p.1 1 p.2.2 +
              (p.2.2 ^ 2 + p.1 * p.2.2 ^ 3) * deriv (momentJ p.1 1) p.2.2) +
            (5 * p.2.2 ^ 4 * momentJ p.1 2 p.2.2 + p.2.2 ^ 5 * deriv (momentJ p.1 2) p.2.2)) := by
      intro p hp; set w := p.2.2; have hαw := hK_loc_sub p hp
      have h_den : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * w) w := by
        convert (hasDerivAt_pow 2 w).const_add 1 using 1; ring
      have hrat : HasDerivAt (fun x : ℝ ↦ x / (1 + x ^ 2)) ((1 - w ^ 2) / (1 + w ^ 2) ^ 2) w :=
        ((hasDerivAt_id' w).div h_den (by positivity)).congr_deriv (by ring)
      have dj0 := hasDerivAt_momentJ p.1 0 hαw; have dj1 := hasDerivAt_momentJ p.1 1 hαw
      have dj2 := hasDerivAt_momentJ p.1 2 hαw
      have dp1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + p.1 * x ^ 3) (2 * w + 3 * p.1 * w ^ 2) w := by
        convert (hasDerivAt_pow 2 w).add ((hasDerivAt_pow 3 w).const_mul p.1) using 1; ring
      have dp2 : HasDerivAt (fun x : ℝ ↦ x ^ 5) (5 * w ^ 4) w := by simpa using hasDerivAt_pow 5 w
      refine HasDerivAt.deriv ?_; unfold solGwDeriv; rw [dj0.deriv, dj1.deriv, dj2.deriv]
      exact hrat.sub
        (((dj0.const_mul (p.1 + p.2.1)).add (dp1.mul dj1) |>.add (dp2.mul dj2)).const_mul 2)
    refine ContinuousOn.congr ?_ hform
    have cr : Continuous (fun p : ℝ × ℝ × ℝ ↦ (1 - p.2.2 ^ 2) / (1 + p.2.2 ^ 2) ^ 2) :=
      (continuous_const.sub (continuous_snd.snd.pow 2)).div
        ((continuous_const.add (continuous_snd.snd.pow 2)).pow 2) fun p ↦ by positivity
    have q0 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1 + p.2.1) := by fun_prop
    have q1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ 2 * p.2.2 + 3 * p.1 * p.2.2 ^ 2) := by fun_prop
    have q2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2 + p.1 * p.2.2 ^ 3) := by fun_prop
    have q3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ 5 * p.2.2 ^ 4) := by fun_prop
    have q4 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 5) := by fun_prop
    exact fun p hp ↦ cr.continuousWithinAt.sub (continuousWithinAt_const.mul
      (((q0.continuousWithinAt.mul (hdJ_loc 0 p hp)).add
        ((q1.continuousWithinAt.mul (hJ_loc 1 p hp)).add
          (q2.continuousWithinAt.mul (hdJ_loc 1 p hp)))).add
        ((q3.continuousWithinAt.mul (hJ_loc 2 p hp)).add
          (q4.continuousWithinAt.mul (hdJ_loc 2 p hp)))))
  obtain ⟨CG1, hCG1⟩ := hK_loc_comp.exists_bound_of_continuousOn hsolG1_cont
  obtain ⟨CG1w, hCG1w⟩ := hK_loc_comp.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ × ℝ ↦ (1 + p.2.2 ^ 2) * solGwDeriv p.1 p.2.1 p.2.2)
    (fun p hp ↦ h1u2_cont.continuousWithinAt.mul (hsolG1_cont p hp))
  obtain ⟨CG2w, hCG2w⟩ := hK_loc_comp.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ × ℝ ↦ (1 + p.2.2 ^ 2) * deriv (solGwDeriv p.1 p.2.1) p.2.2)
    (fun p hp ↦ h1u2_cont.continuousWithinAt.mul (hsolG2_cont p hp))
  set CQ_nn : ℝ := max 0 CQ; set CG1_nn : ℝ := max 0 CG1
  set H_max : ℝ := (1 / 2) * U ^ 2 + U * CQ_nn
  set C : ℝ := 1 + H_max + max 0 CH1 + max 0 CH2 + 2 * δ * CG1_nn + max 0 CG1w + max 0 CG2w
  have hHm : 0 ≤ H_max := by dsimp [H_max]; positivity
  have h2δ : 0 ≤ 2 * δ * CG1_nn := by positivity
  have hnn1 := le_max_left 0 CH1; have hnn2 := le_max_left 0 CH2
  have hnn3 := le_max_left 0 CG1w; have hnn4 := le_max_left 0 CG2w
  have hC_pos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC_pos, fun α c hα hc hcompat w ↦ ?_⟩
  have hH_le : ∀ u : ℝ, |u| ≤ U → |adjointAuxH α c u| ≤ H_max := by
    intro u hu; unfold adjointAuxH
    have hlog : |(1 / 2) * Real.log (1 + u ^ 2)| ≤ (1 / 2) * U ^ 2 := by
      have hl_nn : 0 ≤ Real.log (1 + u ^ 2) := Real.log_nonneg (by linarith [sq_nonneg u])
      have hl_le : Real.log (1 + u ^ 2) ≤ u ^ 2 := by
        rw [Real.log_le_iff_le_exp (by positivity)]; linarith [Real.add_one_le_exp (u ^ 2)]
      have hu2 : u ^ 2 ≤ U ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
      rw [abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hl_nn]; linarith
    have hint : |∫ y in (0 : ℝ)..u, solQ α c y| ≤ U * CQ_nn := by
      have hb1 : ∀ y ∈ Set.uIoc 0 u, ‖solQ α c y‖ ≤ CQ_nn := fun y hy ↦
        (hCQ (α, c, y) ⟨abs_le.mp hα, abs_le.mp hc,
          abs_le.mp (abs_le_of_mem_uIoc (by simpa using hU_pos.le) hu hy)⟩).trans
          (le_max_right 0 CQ)
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hb1
      rw [Real.norm_eq_abs, sub_zero] at hb
      exact hb.trans (by linarith [mul_le_mul_of_nonneg_left hu (le_max_left 0 CQ)])
    refine (abs_sub _ _).trans ?_; dsimp [H_max]; linarith
  by_cases hw : |w| ≤ δ
  · have hp_loc : (α, c, w) ∈ K_loc := ⟨abs_le.mp hα, abs_le.mp hc, abs_le.mp hw⟩
    have hG_abs : |adjointSolG α c w| ≤ C := by
      have hGδ : adjointSolG α c δ = adjointAuxH α c (-U) := by
        rw [adjointSolG_eq_adjointAuxH hcompat hδ_pos.ne']; congr 1; dsimp [δ, U]; field_simp
      have hGw_eq : adjointSolG α c w = adjointAuxH α c (-U) + ∫ s in δ..w, solGwDeriv α c s := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((contDiff_solGwDeriv α c).continuous.intervalIntegrable (μ := volume) 1 δ)
          ((contDiff_solGwDeriv α c).continuous.intervalIntegrable (μ := volume) δ w)
        unfold adjointSolG at hGδ ⊢; linarith
      have hint_le : |∫ s in δ..w, solGwDeriv α c s| ≤ 2 * δ * CG1_nn := by
        have hb1 : ∀ s ∈ Set.uIoc δ w, ‖solGwDeriv α c s‖ ≤ CG1_nn := fun s hs_mem ↦
          (hCG1 (α, c, s) ⟨abs_le.mp hα, abs_le.mp hc,
            abs_le.mp (abs_le_of_mem_uIoc (abs_of_pos hδ_pos).le hw hs_mem)⟩).trans
            (le_max_right 0 CG1)
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const hb1
        rw [Real.norm_eq_abs] at hb
        have hwδ : |w - δ| ≤ 2 * δ := by
          refine (abs_sub w δ).trans ?_; rw [abs_of_pos hδ_pos]; linarith
        exact hb.trans (by linarith [mul_le_mul_of_nonneg_left hwδ (le_max_left 0 CG1)])
      have hHU := hH_le (-U) (by rw [abs_neg, abs_of_pos hU_pos]); rw [hGw_eq]
      have htri := abs_add_le (adjointAuxH α c (-U)) (∫ s in δ..w, solGwDeriv α c s)
      dsimp [C]; linarith
    have hG1_abs : |(1 + w ^ 2) * deriv (adjointSolG α c) w| ≤ C := by
      rw [(hasDerivAt_adjointSolG α c w).deriv, ← Real.norm_eq_abs]
      have hb := (hCG1w (α, c, w) hp_loc).trans (le_max_right 0 CG1w); dsimp [C] at *; linarith
    have hG2_abs : |(1 + w ^ 2) * deriv (deriv (adjointSolG α c)) w| ≤ C := by
      rw [show deriv (adjointSolG α c) = solGwDeriv α c from
        funext fun s ↦ (hasDerivAt_adjointSolG α c s).deriv, ← Real.norm_eq_abs]
      have hb := (hCG2w (α, c, w) hp_loc).trans (le_max_right 0 CG2w); dsimp [C] at *; linarith
    exact ⟨hG_abs, hG1_abs, hG2_abs⟩
  · rw [not_le] at hw
    have hw_ne : w ≠ 0 := (by intro h0; subst h0; simp at hw; linarith); set u : ℝ := -1 / w
    have hu_le : |u| ≤ U := by
      dsimp [u, U]; rw [abs_div, abs_neg, abs_one]
      have h1 : 1 / |w| ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos hw.le
      have h2 : 1 / δ = 3 * (A + 1) := (by dsimp [δ]; field_simp); linarith
    have hp_out : (α, c, u) ∈ K_out := ⟨abs_le.mp hα, abs_le.mp hc, abs_le.mp hu_le⟩
    have hG_abs : |adjointSolG α c w| ≤ C := by
      rw [adjointSolG_eq_adjointAuxH hcompat hw_ne]; have hb := hH_le u hu_le; dsimp [C]; linarith
    have hG1_abs : |(1 + w ^ 2) * deriv (adjointSolG α c) w| ≤ C := by
      rw [(hasDerivAt_adjointSolG α c w).deriv, solGwDeriv_eq_deriv_comp_inv hw_ne,
        show (1 + w ^ 2) * (1 / w ^ 2 * deriv (adjointAuxH α c) u) =
          (1 + u ^ 2) * deriv (adjointAuxH α c) u by dsimp [u]; field_simp [hw_ne]; ring,
        ← Real.norm_eq_abs]
      have hb := (hCH1 (α, c, u) hp_out).trans (le_max_right 0 CH1); dsimp [C] at *; linarith
    have hG2_abs : |(1 + w ^ 2) * deriv (deriv (adjointSolG α c)) w| ≤ C := by
      rw [deriv2_adjointSolG_of_ne_zero hw_ne,
        show (1 + w ^ 2) * (1 / w ^ 4 * deriv (deriv (adjointAuxH α c)) u -
            2 / w ^ 3 * deriv (adjointAuxH α c) u) =
          (1 + u ^ 2) * (u ^ 2 * deriv (deriv (adjointAuxH α c)) u +
            2 * u * deriv (adjointAuxH α c) u) by dsimp [u]; field_simp [hw_ne]; ring,
        ← Real.norm_eq_abs]
      have hb := (hCH2 (α, c, u) hp_out).trans (le_max_right 0 CH2); dsimp [C] at *; linarith
    exact ⟨hG_abs, hG1_abs, hG2_abs⟩
/-- Baxendale's explicit smooth Airy–shear adjoint solution $G = G_{0, \gamma_0}$ to
$\mathcal{M}_0 G(w) = \Phi(w) - \gamma_0$. -/
def shearAdjointG (w : ℝ) : ℝ := adjointSolG 0 airyGamma0 w
lemma shearAdjointG_def (w : ℝ) : shearAdjointG w = adjointSolG 0 airyGamma0 w := by rfl
/-- Existence of a smooth ($C^\infty$) bounded function $G : \mathbb{R} \to \mathbb{R}$ solving
$\mathcal{M}_0 G(w) = \Phi(w) - \gamma_0$ on $\mathbb{R}$ whose lift via $w = \tan \vartheta$
extends to a smooth $\pi$-periodic function on $\mathbb{R}$, with uniform bounds on $|G(w)|$,
$|(1 + w^2) G'(w)|$, and $|(1 + w^2) G''(w)|$. -/
theorem exists_smooth_bounded_shearM0_eq : ∃ (G G_tilde : ℝ → ℝ) (C : ℝ),
      0 < C ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ G_tilde ∧ Function.Periodic G_tilde Real.pi ∧
      (∀ θ : ℝ, Real.cos θ ≠ 0 → G_tilde θ = G (Real.tan θ)) ∧
      (∀ w : ℝ, shearM0 G w = shearPhi w - airyGamma0) ∧
      (∀ w : ℝ, |G w| ≤ C ∧ |(1 + w ^ 2) * deriv G w| ≤ C ∧
        |(1 + w ^ 2) * deriv (deriv G) w| ≤ C) := by
  have hcompat : (∫ t in Ioi (0 : ℝ), ((0 - t) / 2 + airyGamma0) * t ^ (-(1 : ℝ) / 2) *
        Real.exp (-t ^ 3 / 6 + 0 ^ 2 * t / 2)) = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans
      integral_airyGamma0_gaussian_moment
    ring_nf
  obtain ⟨C, hC_pos, hC_bd⟩ :=
    exists_uniform_bound_adjointSolG 0 airyGamma0 (le_refl (0 : ℝ)) airyGamma0_pos.le
  have hbd := hC_bd 0 airyGamma0 (by simp) (abs_of_pos airyGamma0_pos).le hcompat
  obtain ⟨hlift_smooth, hlift_per⟩ := contDiff_adjointLift hcompat
  have hG_eq : shearAdjointG = adjointSolG 0 airyGamma0 := rfl
  refine ⟨shearAdjointG, adjointLift 0 airyGamma0, C, hC_pos,
    contDiff_adjointSolG 0 airyGamma0, hlift_smooth, hlift_per, ?_, ?_, ?_⟩
  · intro θ hcos; rw [shearAdjointG_def, adjointLift_of_cos_ne_zero hcos]
  · intro w
    have hode := shearM0_adjointSolG_add 0 airyGamma0 w
    simp only [zero_mul, add_zero, zero_div, sub_zero] at hode; rwa [hG_eq]
  · intro w; rw [hG_eq]; exact hbd w
/-- Non-tautology witness: no constant function solves $\mathcal{M}_0 G(w) = \Phi(w) - \gamma_0$
on $\mathbb{R}$, since $\gamma_0 > 0$ forces a nonzero right-hand side at $w = 0$. -/
theorem not_shearM0_const_eq (k : ℝ) :
    ¬ ∀ w : ℝ, shearM0 (fun _ : ℝ ↦ k) w = shearPhi w - airyGamma0 := by
  intro hall; have h0 := hall 0
  simp only [shearM0_apply, deriv_const', mul_zero, add_zero, shearPhi_zero, zero_sub] at h0
  linarith [airyGamma0_pos]

end Papers.arxiv_2312_03962
