module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Hilbert–Haar Existence Infrastructure on Euclidean Balls

Bounded slope condition on Euclidean balls, Lipschitz-to-Sobolev lifts and zero-trace membership
for Lipschitz functions vanishing on a sphere, uniqueness from zero weak gradient, and
direct-method existence and uniqueness of Lipschitz minimizers for strictly convex $C^2$
functionals.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

/-! ### Bounded slope condition on Euclidean balls -/

section BoundedSlope

private lemma two_mul_inner_eq_norm_sq_on_sphere {n : ℕ}
    {x₀ x y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : x ∈ Metric.sphere x₀ R) (hy : y ∈ Metric.sphere x₀ R) :
    2 * ⟪y - x₀, y - x⟫_ℝ = ‖x - y‖ ^ 2 := by
  have hxR : ‖x - x₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  have hyR : ‖y - x₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
  have hxy : x - y = (x - x₀) - (y - x₀) := by abel
  have hyx : y - x = (y - x₀) - (x - x₀) := by abel
  rw [hxy, hyx, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm (y - x₀) (x - x₀), hxR, hyR]
  ring

private lemma contDiff2_taylor_bound_closedBall {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) {M₂ : ℝ}
    (hM₂ : ∀ z ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall x₀ R) (hy : y ∈ Metric.closedBall x₀ R) :
    |φ x - φ y - ⟪gradient φ y, x - y⟫_ℝ| ≤ (M₂ / 2) * ‖x - y‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • (x - y)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x₀ R := fun t ht ↦ by
    have hconv := (convex_closedBall x₀ R) hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hEq : (1 - t) • y + t • x = γ t := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    rwa [← hEq]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (0 + (1 : ℝ) • (x - y)) t :=
      (hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const (x - y))
    simpa [γ] using h1
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hDφ_c1 : ContDiff ℝ 1 (fderiv ℝ φ) := (contDiff_succ_iff_fderiv.mp hφ).2.2
  let g : ℝ → ℝ := fun t ↦ φ (γ t)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (γ t) (x - y)
  let g'' : ℝ → ℝ := fun t ↦ (fderiv ℝ (fderiv ℝ φ) (γ t) (x - y)) (x - y)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
    ((hφ_c1.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ fderiv ℝ φ (γ s))
        (fderiv ℝ (fderiv ℝ φ) (γ t) (x - y)) t :=
      ((hDφ_c1.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
    simpa [g', g''] using h1.clm_apply (hasDerivAt_const t (x - y))
  have hg''_cont : Continuous g'' := by
    have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ φ)) := hDφ_c1.continuous_fderiv one_ne_zero
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact ((hD2_cont.comp hγ_cont).clm_apply continuous_const).clm_apply continuous_const
  have hg'_cont : Continuous g' := by
    have hD1_cont : Continuous (fderiv ℝ φ) := hφ_c1.continuous_fderiv one_ne_zero
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact (hD1_cont.comp hγ_cont).clm_apply continuous_const
  have hg'_diff : ∀ t ∈ Icc (0 : ℝ) 1, |g' t - g' 0| ≤ M₂ * ‖x - y‖ ^ 2 * t := fun t ht ↦ by
    have hint : ∫ s in (0 : ℝ)..t, g'' s = g' t - g' 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg'_deriv s)
        (hg''_cont.intervalIntegrable 0 t)
    rw [← hint, ← Real.norm_eq_abs]
    calc
      ‖∫ s in (0 : ℝ)..t, g'' s‖
        ≤ ∫ s in (0 : ℝ)..t, M₂ * ‖x - y‖ ^ 2 := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht.1
            (Eventually.of_forall fun s hs ↦ ?_) intervalIntegrable_const
          have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
          calc
            ‖g'' s‖ ≤ ‖fderiv ℝ (fderiv ℝ φ) (γ s) (x - y)‖ * ‖x - y‖ :=
              ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ φ) (γ s)‖ * ‖x - y‖) * ‖x - y‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ (M₂ * ‖x - y‖) * ‖x - y‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hM₂ (γ s) (hγ_mem s hsI)) (norm_nonneg _))
                (norm_nonneg _)
            _ = M₂ * ‖x - y‖ ^ 2 := by ring
      _ = M₂ * ‖x - y‖ ^ 2 * t := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hg1 : g 1 = φ x := by simp [g, γ]
  have hg0 : g 0 = φ y := by simp [g, γ]
  have hg'0 : g' 0 = ⟪gradient φ y, x - y⟫_ℝ := by
    simp only [g', γ, zero_smul, add_zero, gradient, InnerProductSpace.toDual_symm_apply]
  have hmain : ∫ t in (0 : ℝ)..1, (g' t - g' 0) = g 1 - g 0 - g' 0 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
      (hg'_cont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 1) intervalIntegrable_const,
      h1, intervalIntegral.integral_const, sub_zero, one_smul]
  have hint_id : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t : ℝ ↦ t)
      (fun t _ ↦ by
        have hd := (hasDerivAt_pow 2 t).div_const 2
        convert hd using 1
        ring)
      (continuous_id.intervalIntegrable 0 1)
    simpa using h
  rw [← hg1, ← hg0, ← hg'0, ← hmain, ← Real.norm_eq_abs]
  calc
    ‖∫ t in (0 : ℝ)..1, (g' t - g' 0)‖
      ≤ ∫ t in (0 : ℝ)..1, M₂ * ‖x - y‖ ^ 2 * t := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun t ht ↦ ?_)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
        rw [Real.norm_eq_abs]
        exact hg'_diff t ⟨ht.1.le, ht.2⟩
    _ = (M₂ / 2) * ‖x - y‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, hint_id]
        ring

/-- Strong bounded slope condition on a Euclidean ball: returns a single constant `K ≥ 0`
simultaneously bounding the Lipschitz constant of `φ` on `closedBall x₀ R` and the slopes of
upper and lower supporting affine hyperplanes at every boundary point `y ∈ sphere x₀ R`. -/
theorem bounded_slope_condition_ball_and_lipschitz {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∃ K : ℝ, 0 ≤ K ∧
      LipschitzOnWith K.toNNReal φ (Metric.closedBall x₀ R) ∧
      ∀ y ∈ Metric.sphere x₀ R,
        ∃ p_lo p_hi : EuclideanSpace ℝ (Fin n),
          ‖p_lo‖ ≤ K ∧ ‖p_hi‖ ≤ K ∧
          ∀ x ∈ Metric.sphere x₀ R,
            φ y + ⟪p_lo, x - y⟫_ℝ ≤ φ x ∧ φ x ≤ φ y + ⟪p_hi, x - y⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hDφ_c1 : ContDiff ℝ 1 (fderiv ℝ φ) := (contDiff_succ_iff_fderiv.mp hφ).2.2
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hφ_c1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hDφ_c1.continuous_fderiv one_ne_zero).continuousOn
  let M₁ : ℝ := max C₁ 0
  let M₂ : ℝ := max C₂ 0
  have hM₁0 : 0 ≤ M₁ := le_max_right _ _
  have hM₂0 : 0 ≤ M₂ := le_max_right _ _
  have hM₁ : ∀ z ∈ Metric.closedBall x₀ R, ‖fderiv ℝ φ z‖ ≤ M₁ := fun z hz ↦
    (hC₁ z hz).trans (le_max_left _ _)
  have hM₂ : ∀ z ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂ := fun z hz ↦
    (hC₂ z hz).trans (le_max_left _ _)
  let K : ℝ := M₁ + M₂ * R
  have hK0 : 0 ≤ K := add_nonneg hM₁0 (mul_nonneg hM₂0 hR.le)
  have hM₁_le_K : M₁ ≤ K := le_add_of_nonneg_right (mul_nonneg hM₂0 hR.le)
  have hφ_lip : LipschitzOnWith K.toNNReal φ (Metric.closedBall x₀ R) := by
    have h1 : LipschitzOnWith M₁.toNNReal φ (Metric.closedBall x₀ R) := by
      refine (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z _ ↦ hφ_c1.differentiable one_ne_zero z) fun z hz ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM₁0]
      exact hM₁ z hz
    exact h1.weaken (Real.toNNReal_le_toNNReal hM₁_le_K)
  refine ⟨K, hK0, hφ_lip, fun y hy ↦ ?_⟩
  let p_lo : E := gradient φ y + M₂ • (y - x₀)
  let p_hi : E := gradient φ y - M₂ • (y - x₀)
  have hy_cb : y ∈ Metric.closedBall x₀ R := Metric.sphere_subset_closedBall hy
  have hy_norm : ‖y - x₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
  have hgrad_y : ‖gradient φ y‖ ≤ M₁ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact hM₁ y hy_cb
  have hp_lo : ‖p_lo‖ ≤ K := by
    calc
      ‖p_lo‖ ≤ ‖gradient φ y‖ + ‖M₂ • (y - x₀)‖ := norm_add_le _ _
      _ = ‖gradient φ y‖ + M₂ * R := by rw [norm_smul, Real.norm_of_nonneg hM₂0, hy_norm]
      _ ≤ M₁ + M₂ * R := by gcongr
  have hp_hi : ‖p_hi‖ ≤ K := by
    calc
      ‖p_hi‖ ≤ ‖gradient φ y‖ + ‖M₂ • (y - x₀)‖ := norm_sub_le _ _
      _ = ‖gradient φ y‖ + M₂ * R := by rw [norm_smul, Real.norm_of_nonneg hM₂0, hy_norm]
      _ ≤ M₁ + M₂ * R := by gcongr
  refine ⟨p_lo, p_hi, hp_lo, hp_hi, fun x hx ↦ ?_⟩
  have hx_cb : x ∈ Metric.closedBall x₀ R := Metric.sphere_subset_closedBall hx
  have htay := contDiff2_taylor_bound_closedBall hφ hM₂ hx_cb hy_cb
  have hsph := two_mul_inner_eq_norm_sq_on_sphere hx hy
  have hinner_neg : ⟪y - x₀, x - y⟫_ℝ = -⟪y - x₀, y - x⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hquad : (M₂ / 2) * ‖x - y‖ ^ 2 = M₂ * ⟪y - x₀, y - x⟫_ℝ := by
    rw [← hsph]
    ring
  rw [hquad, abs_le] at htay
  constructor
  · have hlo : ⟪p_lo, x - y⟫_ℝ = ⟪gradient φ y, x - y⟫_ℝ - M₂ * ⟪y - x₀, y - x⟫_ℝ := by
      simp only [p_lo, inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner_neg]
      ring
    linarith [htay.1]
  · have hhi : ⟪p_hi, x - y⟫_ℝ = ⟪gradient φ y, x - y⟫_ℝ + M₂ * ⟪y - x₀, y - x⟫_ℝ := by
      simp only [p_hi, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hinner_neg]
      ring
    linarith [htay.2]

/-- **Bounded slope condition on a Euclidean ball.** Every `C²` boundary datum `φ : ℝⁿ → ℝ`
satisfies the bounded slope condition on `Metric.sphere x₀ R` for any radius `R > 0`. -/
theorem bounded_slope_condition_ball {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Metric.sphere x₀ R,
      ∃ p_lo p_hi : EuclideanSpace ℝ (Fin n),
        ‖p_lo‖ ≤ K ∧ ‖p_hi‖ ≤ K ∧
        ∀ x ∈ Metric.sphere x₀ R,
          φ y + ⟪p_lo, x - y⟫_ℝ ≤ φ x ∧ φ x ≤ φ y + ⟪p_hi, x - y⟫_ℝ := by
  obtain ⟨K, hK0, _, hslope⟩ := bounded_slope_condition_ball_and_lipschitz hR hφ
  exact ⟨K, hK0, hslope⟩

end BoundedSlope

/-! ### Lipschitz functions on balls: Sobolev lift, zero trace, and uniqueness -/

section LipschitzSobolevBall

private lemma norm_gradient_le_of_lipschitzOn_open {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {L : ℝ} (hL : 0 ≤ L)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : LipschitzOnWith L.toNNReal v U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ‖gradient v x‖ ≤ L := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  by_cases hd : DifferentiableAt ℝ v x
  · have hlip : ∀ᶠ y in 𝓝 x, ‖v y - v x‖ ≤ L * ‖y - x‖ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have h := hv.dist_le_mul y hy x hx
      simpa only [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL] using h
    exact ContinuousLinearMap.opNorm_le_bound _ hL fun w ↦ by
      by_cases hw : w = 0
      · simp [hw]
      · have hderiv : HasDerivAt (fun t : ℝ ↦ v (x + t • w)) (fderiv ℝ v x w) 0 := by
          have hγ : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
            have h1 : HasDerivAt (fun t : ℝ ↦ x + t • w) (0 + (1 : ℝ) • w) 0 :=
              (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
            simpa using h1
          have hf : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • w) := by
            simpa using hd.hasFDerivAt
          exact hf.comp_hasDerivAt 0 hγ
        have htend : Tendsto (fun t : ℝ ↦ ‖(t⁻¹ : ℝ) • (v (x + t • w) - v x)‖)
            (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ v x w‖) := by
          have h1 := hderiv.tendsto_slope_zero_right.norm
          simpa only [slope_def_module, zero_add, zero_smul, add_zero, sub_zero] using h1
        have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            ‖(t⁻¹ : ℝ) • (v (x + t • w) - v x)‖ ≤ L * ‖w‖ := by
          have hcont : ContinuousAt (fun t : ℝ ↦ x + t • w) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ),
              ‖v (x + t • w) - v x‖ ≤ L * ‖(x + t • w) - x‖ := by
            have ht : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
              have h0 : x + (0 : ℝ) • w = x := by simp
              exact (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
            exact ht.eventually hlip
          filter_upwards [self_mem_nhdsWithin, hmem] with t ht hlt
          have ht0 : 0 < t := ht
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at hlt
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
          calc
            t⁻¹ * ‖v (x + t • w) - v x‖ ≤ t⁻¹ * (L * (t * ‖w‖)) :=
              mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr ht0.le)
            _ = L * ‖w‖ := by field_simp [ht0.ne']
        exact le_of_tendsto htend hbound
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact hL

/-- Lift a function that is `L`-Lipschitz on `closedBall x₀ R` to `W1p volume (ball x₀ R) p`
with weak gradient equal a.e. to `gradient v` and bounded a.e. by `L`. -/
theorem exists_w1p_of_lipschitzOn_closedBall {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (_hR : 0 < R)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {L : ℝ} (hL : 0 ≤ L)
    {v : EuclideanSpace ℝ (Fin n) →
      ℝ} (hv : LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R)) :
    let D : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    ∃ u : W1p volume D p,
      W1p.value u =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] v ∧
      W1p.gradient u =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] gradient v ∧
      ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient u x‖ ≤ L := by
  let E := EuclideanSpace ℝ (Fin n)
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  have hfin : IsFiniteMeasure (volume.restrict Ds) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hv_cont : ContinuousOn v (Metric.closedBall x₀ R) := hv.continuousOn
  obtain ⟨Mv, hMv⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hv_cont
  have hv_aesm : AEStronglyMeasurable v (volume.restrict Ds) :=
    (hv_cont.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet
  have hv_mem : MemLp v p (volume.restrict Ds) := by
    refine MemLp.of_bound hv_aesm (max Mv 0) ?_
    change ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), ‖v x‖ ≤ max Mv 0
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    exact Eventually.of_forall fun x hx ↦
      (hMv x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)
  have hg_meas : Measurable (gradient v) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ v)
  have hg_mem : MemLp (gradient v) p (volume.restrict Ds) := by
    refine MemLp.of_bound hg_meas.aestronglyMeasurable L ?_
    change ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), ‖gradient v x‖ ≤ L
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    exact Eventually.of_forall fun x hx ↦
      norm_gradient_le_of_lipschitzOn_open Metric.isOpen_ball hL
        (hv.mono Metric.ball_subset_closedBall) hx
  have hloc : LocallyLipschitzOn (D : Set E) v := fun x hx ↦
    ⟨L.toNNReal, Metric.ball x₀ R, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hx),
      hv.mono Metric.ball_subset_closedBall⟩
  have hweak0 : HasWeakFDerivOn volume D v (fderiv ℝ v) := hloc.hasWeakFDerivOn_fderiv
  have hweak_grad : HasWeakFDerivOn volume D v (fun x ↦ innerSL ℝ (gradient v x)) := by
    refine hweak0.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    ext w
    simp [gradient, innerSL_apply_apply]
  have hweak : HasWeakFDerivOn volume D (hv_mem.toLp v)
      (fun x ↦ innerSL ℝ ((hg_mem.toLp (gradient v)) x)) :=
    (hweak_grad.congr_ae (hv_mem.coeFn_toLp.symm)).congr_ae_deriv (by
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      rw [hx])
  let u : W1p volume D p := W1p.mk (hv_mem.toLp v) (hg_mem.toLp (gradient v)) hweak
  refine ⟨u, ?_, ?_, ?_⟩
  · simpa only [u, W1p.value_mk] using hv_mem.coeFn_toLp
  · simpa only [u, W1p.gradient_mk] using hg_mem.coeFn_toLp
  · have h1 : W1p.gradient u =ᵐ[volume.restrict Ds] gradient v := by
      simpa only [u, W1p.gradient_mk] using hg_mem.coeFn_toLp
    have h2 : ∀ᵐ x ∂volume.restrict Ds, ‖gradient v x‖ ≤ L := by
      change ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), ‖gradient v x‖ ≤ L
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      exact Eventually.of_forall fun x hx ↦
        norm_gradient_le_of_lipschitzOn_open Metric.isOpen_ball hL
          (hv.mono Metric.ball_subset_closedBall) hx
    filter_upwards [h1, h2] with x hx1 hx2
    rwa [hx1]

private lemma lipschitzWith_one_truncation (ε : ℝ) (hε : 0 ≤ ε) :
    LipschitzWith 1 (fun t : ℝ ↦ max (t - ε) 0 - max (-t - ε) 0) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have h1 : ∀ t : ℝ, max (t - ε) 0 - max (-t - ε) 0 =
      if ε ≤ t then t - ε else if t ≤ -ε then t + ε else 0 := fun t ↦ by
    split_ifs with h1 h2
    · rw [max_eq_left (sub_nonneg.mpr h1), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  rw [h1 a, h1 b]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-- Any `W^{1,p}(B_R(x₀))` function (`1 ≤ p < ∞`) whose representative is Lipschitz on
`closedBall x₀ R` and vanishes on `sphere x₀ R` belongs to `W^{1,p}_0(B_R(x₀))`. -/
theorem mem_w1p0Submodule_of_lipschitzOn_sphere_eq_zero {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    {L : ℝ} (hL : 0 ≤ L) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R))
    (hbdry : ∀ x ∈ Metric.sphere x₀ R, v x = 0)
    {u : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ p}
    (hu : W1p.value u =ᵐ[volume.restrict (Metric.ball x₀ R)] v) :
    u ∈ w1p0Submodule volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ p := by
  let E := EuclideanSpace ℝ (Fin n)
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  have hfin : IsFiniteMeasure (volume.restrict Ds) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_real_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  let trunc : ℕ → E → ℝ := fun k x ↦ max (v x - ε k) 0 - max (-v x - ε k) 0
  have htrunc_lip : ∀ k, LipschitzOnWith L.toNNReal (trunc k) (Metric.closedBall x₀ R) := fun k ↦ by
    have h1 := (lipschitzWith_one_truncation (ε k) (hε_pos k).le).comp_lipschitzOnWith hv
    simpa only [one_mul, Function.comp_def] using h1
  have htrunc_w1p : ∀ k, ∃ uk : W1p volume D p,
      W1p.value uk =ᵐ[volume.restrict Ds] trunc k ∧
      W1p.gradient uk =ᵐ[volume.restrict Ds] gradient (trunc k) ∧
      ∀ᵐ x ∂volume.restrict Ds, ‖W1p.gradient uk x‖ ≤ L := fun k ↦
    exists_w1p_of_lipschitzOn_closedBall hR p hL (htrunc_lip k)
  choose uSeq huSeq_val huSeq_grad huSeq_norm using htrunc_w1p
  have huSeq_mem : ∀ k, uSeq k ∈ w1p0Submodule volume D p := fun k ↦ by
    let Kk : Set E := {x ∈ Metric.closedBall x₀ R | ε k ≤ |v x|}
    have hKk_closed : IsClosed Kk := by
      have h1 : IsClosed (Metric.closedBall x₀ R ∩ (fun x ↦ |v x|) ⁻¹' Ici (ε k)) :=
        hv.continuousOn.abs.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Ici
      exact h1
    have hKk_cpt : IsCompact Kk :=
      (isCompact_closedBall x₀ R).of_isClosed_subset hKk_closed (fun _ hx ↦ hx.1)
    have hKk_sub : Kk ⊆ Ds := fun x hx ↦ by
      have hne : dist x x₀ ≠ R := fun hEq ↦ by
        have hxs : x ∈ Metric.sphere x₀ R := Metric.mem_sphere.mpr hEq
        have hv0 : v x = 0 := hbdry x hxs
        have := hx.2
        rw [hv0, abs_zero] at this
        linarith [hε_pos k]
      exact lt_of_le_of_ne hx.1 hne
    refine W1p.mem_w1p0Submodule_of_isCompact hp hKk_cpt hKk_sub ?_
    filter_upwards [huSeq_val k,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxval hxD hxK
    rw [hxval]
    have hlt : |v x| < ε k := by
      by_contra hge
      push Not at hge
      exact hxK ⟨Metric.ball_subset_closedBall hxD, hge⟩
    have h1 : v x - ε k ≤ 0 := by linarith [(abs_lt.mp hlt).2]
    have h2 : -v x - ε k ≤ 0 := by linarith [(abs_lt.mp hlt).1]
    simp [trunc, max_eq_right h1, max_eq_right h2]
  have hconst_w1p : ∀ c : ℝ, ∃ uc : W1p volume D p,
      W1p.value uc =ᵐ[volume.restrict Ds] (fun _ ↦ c) ∧
      W1p.gradient uc =ᵐ[volume.restrict Ds] (fun _ ↦ (0 : E)) := fun c ↦ by
    have hc_lip : LipschitzOnWith (0 : ℝ).toNNReal (fun _ : E ↦ c) (Metric.closedBall x₀ R) :=
      LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp
    obtain ⟨uc, huc_v, huc_g, _⟩ := exists_w1p_of_lipschitzOn_closedBall hR p le_rfl hc_lip
    refine ⟨uc, huc_v, ?_⟩
    filter_upwards [huc_g] with x hx
    rw [hx, gradient, (hasFDerivAt_const c x).fderiv, map_zero]
  have hgrad_ae_char : ∀ k, ∀ᵐ x ∂volume.restrict Ds,
      (v x > ε k → W1p.gradient (uSeq k) x = W1p.gradient u x) ∧
      (v x < -ε k → W1p.gradient (uSeq k) x = W1p.gradient u x) ∧
      (|v x| ≤ ε k → W1p.gradient (uSeq k) x = 0) := fun k ↦ by
    obtain ⟨u_pos, hup_v, hup_g⟩ := hconst_w1p (ε k)
    obtain ⟨u_neg, hun_v, hun_g⟩ := hconst_w1p (-ε k)
    have heq_pos := W1p.gradient_ae_eq_on_eq hp (uSeq k) (u - u_pos)
    have heq_neg := W1p.gradient_ae_eq_on_eq hp (uSeq k) (u - u_neg)
    have hzero := W1p.gradient_ae_eq_zero_on_level_set hp (uSeq k) 0
    have hval_sub_pos : W1p.value (u - u_pos) =ᵐ[volume.restrict Ds] fun x ↦ v x - ε k := by
      have hlin : W1p.value (u - u_pos) = W1p.value u - W1p.value u_pos := by
        simp only [← W1p.valueL_apply, map_sub]
      rw [hlin]
      filter_upwards [Lp.coeFn_sub (W1p.value u) (W1p.value u_pos), hu, hup_v] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hval_sub_neg : W1p.value (u - u_neg) =ᵐ[volume.restrict Ds] fun x ↦ v x + ε k := by
      have hlin : W1p.value (u - u_neg) = W1p.value u - W1p.value u_neg := by
        simp only [← W1p.valueL_apply, map_sub]
      rw [hlin]
      filter_upwards [Lp.coeFn_sub (W1p.value u) (W1p.value u_neg), hu, hun_v] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, sub_neg_eq_add]
    have hgrad_sub_pos : W1p.gradient (u - u_pos) =ᵐ[volume.restrict Ds] W1p.gradient u := by
      have hlin : W1p.gradient (u - u_pos) = W1p.gradient u - W1p.gradient u_pos := by
        simp only [← W1p.gradientL_apply, map_sub]
      rw [hlin]
      filter_upwards [Lp.coeFn_sub (W1p.gradient u) (W1p.gradient u_pos), hup_g] with x h1 h2
      rw [h1, Pi.sub_apply, h2, sub_zero]
    have hgrad_sub_neg : W1p.gradient (u - u_neg) =ᵐ[volume.restrict Ds] W1p.gradient u := by
      have hlin : W1p.gradient (u - u_neg) = W1p.gradient u - W1p.gradient u_neg := by
        simp only [← W1p.gradientL_apply, map_sub]
      rw [hlin]
      filter_upwards [Lp.coeFn_sub (W1p.gradient u) (W1p.gradient u_neg), hun_g] with x h1 h2
      rw [h1, Pi.sub_apply, h2, sub_zero]
    filter_upwards [huSeq_val k, heq_pos, heq_neg, hzero, hval_sub_pos, hval_sub_neg,
      hgrad_sub_pos, hgrad_sub_neg] with x hxv hp_eq hn_eq hz hvp hvn hgp hgn
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun hle ↦ ?_⟩
    · have htr : trunc k x = v x - ε k := by
        simp only [trunc, max_eq_left (sub_nonneg.mpr hgt.le),
          max_eq_right (by linarith [hε_pos k] : -v x - ε k ≤ 0), sub_zero]
      rw [hp_eq (by rw [hxv, htr, hvp]), hgp]
    · have htr : trunc k x = v x + ε k := by
        simp only [trunc, max_eq_right (by linarith [hε_pos k] : v x - ε k ≤ 0),
          max_eq_left (by linarith : 0 ≤ -v x - ε k)]
        ring
      rw [hn_eq (by rw [hxv, htr, hvn]), hgn]
    · have h1 : v x - ε k ≤ 0 := by linarith [(abs_le.mp hle).2]
      have h2 : -v x - ε k ≤ 0 := by linarith [(abs_le.mp hle).1]
      have htr : trunc k x = 0 := by simp [trunc, max_eq_right h1, max_eq_right h2]
      exact hz (by rw [hxv, htr])
  have hval_tendsto : Tendsto (fun k ↦ W1p.value (uSeq k)) atTop (𝓝 (W1p.value u)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hle : ∀ k, eLpNorm (⇑(W1p.value (uSeq k)) - ⇑(W1p.value u)) p (volume.restrict Ds) ≤
        ENNReal.ofReal (ε k) * (volume.restrict Ds univ) ^ (1 / p.toReal) := fun k ↦ by
      have hdiff : ∀ᵐ x ∂volume.restrict Ds, ‖W1p.value (uSeq k) x - W1p.value u x‖ ≤ ε k := by
        filter_upwards [huSeq_val k, hu] with x h1 h2
        rw [h1, h2, Real.norm_eq_abs]
        have hpos := hε_pos k
        by_cases hgt : ε k ≤ v x
        · have : trunc k x = v x - ε k := by
            simp [trunc, max_eq_left (sub_nonneg.mpr hgt),
              max_eq_right (by linarith : -v x - ε k ≤ 0)]
          rw [this, abs_le]; constructor <;> linarith
        · by_cases hlt : v x ≤ -ε k
          · have : trunc k x = v x + ε k := by
              simp only [trunc, max_eq_right (by linarith : v x - ε k ≤ 0),
                max_eq_left (by linarith : 0 ≤ -v x - ε k)]
              ring
            rw [this, abs_le]; constructor <;> linarith
          · have : trunc k x = 0 := by
              simp [trunc, max_eq_right (by linarith : v x - ε k ≤ 0),
                max_eq_right (by linarith : -v x - ε k ≤ 0)]
            rw [this, zero_sub, abs_neg, abs_le]; constructor <;> linarith
      have hmeas : AEStronglyMeasurable (⇑(W1p.value (uSeq k)) - ⇑(W1p.value u))
          (volume.restrict Ds) :=
        (Lp.aestronglyMeasurable (W1p.value (uSeq k))).sub (Lp.aestronglyMeasurable (W1p.value u))
      have hbd := eLpNorm_le_of_ae_bound (p := p) hmeas hdiff
      simpa only [one_div, mul_comm] using hbd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
    have hε0 : Tendsto (fun k ↦ ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
      have h1 : (fun k : ℕ ↦ ENNReal.ofReal (ε k)) =
          ENNReal.ofReal ∘ (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
        ext k; simp [ε, one_div]
      rw [h1]
      simpa using (ENNReal.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hfin_pow : (volume.restrict Ds univ) ^ (1 / p.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hε0 (Or.inr hfin_pow)
  have hgrad_tendsto : Tendsto (fun k ↦ W1p.gradient (uSeq k)) atTop (𝓝 (W1p.gradient u)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hzero_u := W1p.gradient_ae_eq_zero_on_level_set hp u 0
    have hpt : ∀ᵐ x ∂volume.restrict Ds,
        Tendsto (fun k ↦ ‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ₑ ^ p.toReal)
          atTop (𝓝 0) := by
      filter_upwards [ae_all_iff.mpr hgrad_ae_char, hu, hzero_u] with x hchar hxu hzu
      by_cases hv0 : v x = 0
      · have hgu0 : W1p.gradient u x = 0 := hzu (by rw [hxu, hv0])
        have hconst : ∀ k, ‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ₑ ^ p.toReal = 0 :=
          fun k ↦ by
          have hguk0 : W1p.gradient (uSeq k) x = 0 :=
            (hchar k).2.2 (by rw [hv0, abs_zero]; exact (hε_pos k).le)
          rw [hguk0, hgu0, sub_zero, eNorm_zero, ENNReal.zero_rpow_of_pos hp_real_pos]
        simp [hconst]
      · have hpos : 0 < |v x| := abs_pos.mpr hv0
        have hev : ∀ᶠ k in atTop, ε k < |v x| :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        have heq : W1p.gradient (uSeq k) x = W1p.gradient u x := by
          rcases lt_or_gt_of_ne hv0 with hneg | hpos'
          · exact (hchar k).2.1 (by rw [abs_of_neg hneg] at hk; linarith)
          · exact (hchar k).1 (by rw [abs_of_pos hpos'] at hk; linarith)
        rw [heq, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp_real_pos]
    have hdom : ∀ k, ∀ᵐ x ∂volume.restrict Ds,
        ‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ₑ ^ p.toReal ≤
          ‖W1p.gradient u x‖ₑ ^ p.toReal := fun k ↦ by
      filter_upwards [hgrad_ae_char k] with x hchar
      refine ENNReal.rpow_le_rpow ?_ hp_real_pos.le
      by_cases h1 : v x > ε k
      · rw [hchar.1 h1, sub_self, eNorm_zero]; exact zero_le
      · by_cases h2 : v x < -ε k
        · rw [hchar.2.1 h2, sub_self, eNorm_zero]; exact zero_le
        · have hle : |v x| ≤ ε k := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [hchar.2.2 hle, zero_sub, eNorm_neg]
    have hbound_int : (∫⁻ x, ‖W1p.gradient u x‖ₑ ^ p.toReal ∂volume.restrict Ds) ≠ (∞ : ℝ≥0∞) := by
      have hlp := (Lp.memLp (W1p.gradient u)).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable _)] at hlp
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_real_pos)] at hlp
      exact lt_irrefl _ hlp
    have hof_rpow : ∀ z : E, ENNReal.ofReal (‖z‖ ^ p.toReal) = ‖z‖ₑ ^ p.toReal := fun z ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_real_pos.le,
        ← toReal_eNorm, ENNReal.ofReal_toReal eNorm_ne_top]
    have hbound_real : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ p.toReal) (volume.restrict Ds) := by
      have hmeas : AEStronglyMeasurable (fun x ↦ ‖W1p.gradient u x‖ ^ p.toReal)
          (volume.restrict Ds) :=
        ((Lp.aestronglyMeasurable (W1p.gradient u)).norm.aemeasurable.pow_const
          p.toReal).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ x, ‖‖W1p.gradient u x‖ ^ p.toReal‖ₑ ∂volume.restrict Ds) =
          ∫⁻ x, ‖W1p.gradient u x‖ₑ ^ p.toReal ∂volume.restrict Ds := by
        refine lintegral_congr fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _), hof_rpow]
      rw [heq]
      exact hbound_int.lt_top
    have hlint : Tendsto (fun k ↦ ∫⁻ x, ‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ₑ ^ p.toReal
        ∂volume.restrict Ds) atTop (𝓝 0) := by
      have hreal : Tendsto (fun k ↦ ∫ x in Ds, ‖W1p.gradient (uSeq k) x -
          W1p.gradient u x‖ ^ p.toReal) atTop (𝓝 0) := by
        have h := tendsto_integral_of_dominated_convergence
          (fun x ↦ ‖W1p.gradient u x‖ ^ p.toReal)
          (F := fun k x ↦ ‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ ^ p.toReal)
          (f := fun _ ↦ (0 : ℝ))
          (fun k ↦ (((Lp.aestronglyMeasurable (W1p.gradient (uSeq k))).sub
            (Lp.aestronglyMeasurable (W1p.gradient u))).norm.aemeasurable.pow_const
            p.toReal).aestronglyMeasurable)
          hbound_real
          (fun k ↦ by
            filter_upwards [hdom k] with x hx
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            have hx' : ENNReal.ofReal (‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ ^ p.toReal) ≤
                ENNReal.ofReal (‖W1p.gradient u x‖ ^ p.toReal) := by
              rw [hof_rpow, hof_rpow]
              exact hx
            exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)).mp hx')
          (by
            filter_upwards [hpt] with x hx
            have h1 : Tendsto (fun k ↦ (‖W1p.gradient (uSeq k) x -
                W1p.gradient u x‖ₑ ^ p.toReal).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
              (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hx
            refine h1.congr fun k ↦ ?_
            rw [← ENNReal.toReal_rpow, toReal_eNorm])
        simpa using h
      have hof : Tendsto (fun k ↦ ENNReal.ofReal
          (∫ x in Ds, ‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ ^ p.toReal)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      refine hof.congr fun k ↦ ?_
      have hint_k : Integrable (fun x ↦ ‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ ^ p.toReal)
          (volume.restrict Ds) := by
        refine hbound_real.mono'
          ((((Lp.aestronglyMeasurable (W1p.gradient (uSeq k))).sub
            (Lp.aestronglyMeasurable (W1p.gradient u))).norm.aemeasurable.pow_const
            p.toReal).aestronglyMeasurable) ?_
        filter_upwards [hdom k] with x hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hx' : ENNReal.ofReal (‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ ^ p.toReal) ≤
            ENNReal.ofReal (‖W1p.gradient u x‖ ^ p.toReal) := by
          rw [hof_rpow, hof_rpow]
          exact hx
        exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)).mp hx'
      rw [ofReal_integral_eq_lintegral_ofReal hint_k
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      exact hof_rpow _
    have heq_norm : ∀ k, eLpNorm (⇑(W1p.gradient (uSeq k)) - ⇑(W1p.gradient u)) p
        (volume.restrict Ds) =
        (∫⁻ x, ‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ₑ ^ p.toReal
          ∂volume.restrict Ds) ^ (1 / p.toReal) := fun k ↦
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
        ((Lp.aestronglyMeasurable (W1p.gradient (uSeq k))).sub
          (Lp.aestronglyMeasurable (W1p.gradient u)))
    have hfun : (fun k ↦ eLpNorm (⇑(W1p.gradient (uSeq k)) - ⇑(W1p.gradient u)) p
        (volume.restrict Ds)) =
        fun k ↦ (∫⁻ x, ‖W1p.gradient (uSeq k) x - W1p.gradient u x‖ₑ ^ p.toReal
          ∂volume.restrict Ds) ^ (1 / p.toReal) := funext heq_norm
    rw [hfun]
    have hcont : ContinuousAt (fun t : ℝ≥0∞ ↦ t ^ (1 / p.toReal)) 0 :=
      (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt
    have h0 : (0 : ℝ≥0∞) ^ (1 / p.toReal) = 0 :=
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_real_pos)
    rw [← h0]
    exact hcont.tendsto.comp hlint
  have hu_tendsto : Tendsto uSeq atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ k, ‖uSeq k - u‖ ≤
        ‖W1p.value (uSeq k) - W1p.value u‖ +
          ‖W1p.gradient (uSeq k) - W1p.gradient u‖ := fun k ↦ by
      have h := W1p.norm_le_norm_value_add_norm_gradient (uSeq k - u)
      simpa only [← W1p.valueL_apply, ← W1p.gradientL_apply, map_sub] using h
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hval_tendsto).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hgrad_tendsto)
  exact (w1p0Submodule volume D p).isClosed.mem_of_tendsto hu_tendsto
    (Eventually.of_forall huSeq_mem)

/-- Uniqueness from equal weak gradients and equal boundary values on a Euclidean ball (`n > 0`). -/
theorem eqOn_closedBall_of_gradient_ae_eq {n : ℕ} (hn : 0 < n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₁ : LipschitzOnWith L.toNNReal v₁ (Metric.closedBall x₀ R))
    (hv₂ : LipschitzOnWith L.toNNReal v₂ (Metric.closedBall x₀ R))
    (hbdry : ∀ x ∈ Metric.sphere x₀ R, v₁ x = v₂ x)
    {u₁ u₂ : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 1}
    (hu₁ : W1p.value u₁ =ᵐ[volume.restrict (Metric.ball x₀ R)] v₁)
    (hu₂ : W1p.value u₂ =ᵐ[volume.restrict (Metric.ball x₀ R)] v₂)
    (hgrad : W1p.gradient u₁ =ᵐ[volume.restrict (Metric.ball x₀ R)] W1p.gradient u₂) :
    ∀ x ∈ Metric.closedBall x₀ R, v₁ x = v₂ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  have hsub_lip : LipschitzOnWith (2 * L).toNNReal (fun x ↦ v₁ x - v₂ x)
      (Metric.closedBall x₀ R) := by
    have h1 := hv₁.sub hv₂
    refine h1.weaken ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hL,
      Real.coe_toNNReal _ (by linarith)]
    linarith
  have hval_sub : W1p.value (u₁ - u₂) =ᵐ[volume.restrict Ds] fun x ↦ v₁ x - v₂ x := by
    have hlin : W1p.value (u₁ - u₂) = W1p.value u₁ - W1p.value u₂ := by
      simp only [← W1p.valueL_apply, map_sub]
    rw [hlin]
    filter_upwards [Lp.coeFn_sub (W1p.value u₁) (W1p.value u₂), hu₁, hu₂] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hmem0 : u₁ - u₂ ∈ w1p0Submodule volume D 1 :=
    mem_w1p0Submodule_of_lipschitzOn_sphere_eq_zero hR ENNReal.one_ne_top (by linarith) hsub_lip
      (fun x hx ↦ sub_eq_zero.mpr (hbdry x hx)) hval_sub
  have hgrad0 : W1p.gradient (u₁ - u₂) = 0 := by
    have hlin : W1p.gradient (u₁ - u₂) = W1p.gradient u₁ - W1p.gradient u₂ := by
      simp only [← W1p.gradientL_apply, map_sub]
    rw [hlin, sub_eq_zero]
    exact Lp.ext hgrad
  have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball (c := x₀) (R := R)
    (Subset.rfl : Ds ⊆ Metric.ball x₀ R) hmem0
  rw [hgrad0, norm_zero, mul_zero] at hpoinc
  have hval0 : W1p.value (u₁ - u₂) = 0 := norm_le_zero_iff.mp hpoinc
  have hae_eq : ∀ᵐ x ∂volume.restrict Ds, v₁ x = v₂ x := by
    have hz : W1p.value (u₁ - u₂) =ᵐ[volume.restrict Ds] (0 : E → ℝ) := by
      rw [hval0]; exact Lp.coeFn_zero ℝ 1 _
    filter_upwards [hval_sub, hz] with x h1 h2
    exact sub_eq_zero.mp (h1.symm.trans h2)
  have heq_ball : EqOn v₁ v₂ (Metric.ball x₀ R) := by
    have hopen : IsOpen {x ∈ Metric.ball x₀ R | v₁ x ≠ v₂ x} := by
      have hc : ContinuousOn (fun x ↦ v₁ x - v₂ x) (Metric.ball x₀ R) :=
        (hv₁.continuousOn.sub hv₂.continuousOn).mono Metric.ball_subset_closedBall
      have hpre := hc.isOpen_inter_preimage Metric.isOpen_ball (isOpen_ne (x := (0 : ℝ)))
      have hEq : {x ∈ Metric.ball x₀ R | v₁ x ≠ v₂ x} =
          Metric.ball x₀ R ∩ (fun x ↦ v₁ x - v₂ x) ⁻¹' {y : ℝ | y ≠ 0} := by
        ext x; simp [sub_ne_zero]
      rwa [hEq]
    have hmeas0 : volume {x ∈ Metric.ball x₀ R | v₁ x ≠ v₂ x} = 0 := by
      have h1 : ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ R → v₁ x = v₂ x := by
        rwa [← ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      have hsub : {x ∈ Metric.ball x₀ R | v₁ x ≠ v₂ x} ⊆
          {x : E | ¬(x ∈ Metric.ball x₀ R → v₁ x = v₂ x)} := fun x hx h ↦ hx.2 (h hx.1)
      exact measure_mono_null hsub h1
    intro x hx
    by_contra hne
    have hpos : 0 < volume {y ∈ Metric.ball x₀ R | v₁ y ≠ v₂ y} :=
      hopen.measure_pos volume ⟨x, hx, hne⟩
    exact hpos.ne' hmeas0
  have hcl : closure (Metric.ball x₀ R) = Metric.closedBall x₀ R := closure_ball x₀ hR.ne'
  have hclosed_eq : IsClosed {x ∈ Metric.closedBall x₀ R | v₁ x = v₂ x} := by
    have hc : ContinuousOn (fun x ↦ v₁ x - v₂ x) (Metric.closedBall x₀ R) :=
      hv₁.continuousOn.sub hv₂.continuousOn
    have h1 := hc.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (isClosed_singleton (x := (0 : ℝ)))
    have hEq : {x ∈ Metric.closedBall x₀ R | v₁ x = v₂ x} =
        Metric.closedBall x₀ R ∩ (fun x ↦ v₁ x - v₂ x) ⁻¹' {0} := by
      ext x; simp [sub_eq_zero]
    rwa [hEq]
  have hsub_cl : closure (Metric.ball x₀ R) ⊆ {x ∈ Metric.closedBall x₀ R | v₁ x = v₂ x} :=
    closure_minimal (fun x hx ↦ ⟨Metric.ball_subset_closedBall hx, heq_ball hx⟩) hclosed_eq
  intro x hx
  rw [← hcl] at hx
  exact (hsub_cl hx).2

end LipschitzSobolevBall

/-! ### Direct-method existence and uniqueness of `L`-Lipschitz minimizers -/

section DirectMethodBall

/-- Supporting hyperplane inequality for a `C¹` convex function on `ℝⁿ`. -/
theorem convex_subgradient_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_c1 : ContDiff ℝ 1 g) (hg_conv : ConvexOn ℝ univ g)
    (p Z : EuclideanSpace ℝ (Fin n)) :
    g p + ⟪gradient g p, Z - p⟫_ℝ ≤ g Z := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ g (p + t • (Z - p))) ⟪gradient g p, Z - p⟫_ℝ 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ p + t • (Z - p)) (Z - p) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ p + t • (Z - p)) (0 + (1 : ℝ) • (Z - p)) 0 :=
        (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const (Z - p))
      simpa using h1
    have hf : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • (Z - p)) := by
      simpa using (hg_c1.differentiable one_ne_zero p).hasFDerivAt
    have hEq : fderiv ℝ g p (Z - p) = ⟪gradient g p, Z - p⟫_ℝ := by
      simp only [gradient, InnerProductSpace.toDual_symm_apply]
    rw [← hEq]
    exact hf.comp_hasDerivAt 0 hγ
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (p + t • (Z - p)) - g p))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient g p, Z - p⟫_ℝ) := by
    simpa [slope_def_field, zero_add, zero_smul, add_zero, sub_zero, div_eq_inv_mul] using
      hderiv.tendsto_slope_zero_right
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (g (p + t • (Z - p)) - g p) ≤ g Z - g p := by
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with t ht
    have hEq : p + t • (Z - p) = (1 - t) • p + t • Z := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have hconv := hg_conv.2 (mem_univ p) (mem_univ Z)
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [hEq]
    have hdiff : g ((1 - t) • p + t • Z) - g p ≤ t * (g Z - g p) := by
      simp only [smul_eq_mul] at hconv
      linarith
    calc
      t⁻¹ * (g ((1 - t) • p + t • Z) - g p) ≤ t⁻¹ * (t * (g Z - g p)) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.1.le)
      _ = g Z - g p := by field_simp [ht.1.ne']
  linarith [le_of_tendsto htend hle]

private lemma exists_unif_subseq_lipschitz_closedBall {n : ℕ} (hn : 0 < n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_lip : ∀ k, LipschitzOnWith L.toNNReal (v k) (Metric.closedBall x₀ R))
    (hv_bdry : ∀ k, ∀ x ∈ Metric.sphere x₀ R, v k x = φ x) :
    ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧
      LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R) ∧
      (∀ x ∈ Metric.sphere x₀ R, w x = φ x) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ x ∈ Metric.closedBall x₀ R, |v (ψ k) x - w x| < ε := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := Metric.closedBall x₀ R
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  let e₀ : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  let y₀ : E := x₀ + R • e₀
  have hy₀_sph : y₀ ∈ Metric.sphere x₀ R := by
    rw [Metric.mem_sphere, dist_eq_norm]
    simp [y₀, norm_smul, Real.norm_of_nonneg hR.le, he₀_norm]
  have hy₀_cb : y₀ ∈ K := Metric.sphere_subset_closedBall hy₀_sph
  let F : ℕ → BoundedContinuousFunction K ℝ := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ v k x.1, continuousOn_iff_continuous_domRestrict.mp (hv_lip k).continuousOn⟩
  let s : Set ℝ := Icc (φ y₀ - 2 * L * R) (φ y₀ + 2 * L * R)
  have hs_cpt : IsCompact s := isCompact_Icc
  have hF_in_s : ∀ (f : BoundedContinuousFunction K ℝ) (x : K), f ∈ range F → f x ∈ s := by
    rintro f x ⟨k, rfl⟩
    have hdist : dist x.1 y₀ ≤ 2 * R := by
      calc
        dist x.1 y₀ ≤ dist x.1 x₀ + dist x₀ y₀ := dist_triangle _ _ _
        _ = dist x.1 x₀ + dist y₀ x₀ := by rw [dist_comm x₀ y₀]
        _ ≤ R + R := add_le_add x.2 (Metric.mem_closedBall.mp hy₀_cb)
        _ = 2 * R := by ring
    have hlip := (hv_lip k).dist_le_mul x.1 x.2 y₀ hy₀_cb
    rw [Real.dist_eq, hv_bdry k y₀ hy₀_sph, Real.coe_toNNReal _ hL] at hlip
    have habs : |v k x.1 - φ y₀| ≤ 2 * L * R := by
      calc
        |v k x.1 - φ y₀| ≤ L * dist x.1 y₀ := hlip
        _ ≤ L * (2 * R) := mul_le_mul_of_nonneg_left hdist hL
        _ = 2 * L * R := by ring
    rw [abs_le] at habs
    change v k x.1 ∈ s
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hF_equi : Equicontinuous (fun f : range F ↦ (f.1 : K → ℝ)) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun y x hy f ↦ ?_⟩
    rcases f.2 with ⟨k, hk⟩
    have hlip := (hv_lip k).dist_le_mul y.1 y.2 x.1 x.2
    rw [Real.coe_toNNReal _ hL] at hlip
    have hdist_xy : dist y.1 x.1 < ε / (L + 1) := hy
    have hL1 : 0 < L + 1 := by linarith
    have hcalc : L * dist y.1 x.1 < ε := by
      calc
        L * dist y.1 x.1 ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist_xy.le hL
        _ < (L + 1) * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε hL1)
        _ = ε := by field_simp [hL1.ne']
    have hval : dist (f.1 y) (f.1 x) = dist (v k y.1) (v k x.1) := by
      rw [← hk]; rfl
    rw [hval]
    exact hlip.trans_lt hcalc
  have hcpt : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli s hs_cpt (range F) hF_in_s hF_equi
  obtain ⟨w_bc, _, ψ, hψ_mono, hψ_lim⟩ :=
    hcpt.isSeqCompact (fun k ↦ subset_closure (mem_range_self k))
  let w : E → ℝ := fun x ↦ if hx : x ∈ K then w_bc ⟨x, hx⟩ else φ x
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K, |v (ψ k) x - w x| < ε := fun ε hε ↦ by
    have hd : ∀ᶠ k in atTop, dist (F (ψ k)) w_bc < ε :=
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp hψ_lim) ε hε)
    filter_upwards [hd] with k hk x hx
    have hpt : dist ((F (ψ k)) ⟨x, hx⟩) (w_bc ⟨x, hx⟩) ≤ dist (F (ψ k)) w_bc :=
      BoundedContinuousFunction.dist_coe_le_dist (f := F (ψ k)) (g := w_bc) (⟨x, hx⟩ : K)
    have h1 : dist ((F (ψ k)) ⟨x, hx⟩) (w_bc ⟨x, hx⟩) = |v (ψ k) x - w x| := by
      simp [F, w, hx, Real.dist_eq]
      rfl
    rw [← h1]
    exact hpt.trans_lt hk
  have hpt_lim : ∀ x ∈ K, Tendsto (fun k ↦ v (ψ k) x) atTop (𝓝 (w x)) := fun x hx ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif ε hε)
    exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk x hx⟩
  have hw_lip : LipschitzOnWith L.toNNReal w K := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have ht1 : Tendsto (fun k ↦ dist (v (ψ k) x) (v (ψ k) y)) atTop (𝓝 (dist (w x) (w y))) :=
      (hpt_lim x hx).dist (hpt_lim y hy)
    refine le_of_tendsto ht1 (Eventually.of_forall fun k ↦ ?_)
    exact (hv_lip (ψ k)).dist_le_mul x hx y hy
  have hw_bdry : ∀ x ∈ Metric.sphere x₀ R, w x = φ x := fun x hx ↦ by
    have h1 := hpt_lim x (Metric.sphere_subset_closedBall hx)
    have hconst : (fun k ↦ v (ψ k) x) = fun _ ↦ φ x := funext fun k ↦ hv_bdry (ψ k) x hx
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  exact ⟨w, ψ, hψ_mono, hw_lip, hw_bdry, hunif⟩

private lemma integrable_comp_gradient_of_lipschitz {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R)) :
    Integrable (fun x ↦ g (gradient v x)) (volume.restrict (Metric.ball x₀ R)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := Metric.ball x₀ R
  have : IsFiniteMeasure (volume.restrict Ds) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨u, _, hu_g, hu_n⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hL hv
  obtain ⟨Mg0, hMg0⟩ := (isCompact_closedBall (0 : E) L).exists_bound_of_continuousOn
    hg_cont.continuousOn
  refine (integrable_const (max Mg0 0)).mono'
    (hg_cont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (W1p.gradient u)).congr hu_g)) ?_
  filter_upwards [hu_g, hu_n] with x hxg hxn
  rw [← hxg]
  exact (hMg0 _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hxn)).trans
    (le_max_left _ _)

private lemma weak_limit_eq_gradient_ball {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (_hR : 0 < R)
    {L : ℝ} (_hL : 0 ≤ L)
    {vSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_lip : ∀ k, LipschitzOnWith L.toNNReal (vSeq k) (Metric.closedBall x₀ R))
    (hw_lip : LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R))
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ Metric.closedBall x₀ R, |vSeq k x - w x| < ε)
    {uSeq : ℕ → W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2}
    (huSeq_val : ∀ k, W1p.value (uSeq k) =ᵐ[volume.restrict (Metric.ball x₀ R)] vSeq k)
    {uw : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2}
    (huw_val : W1p.value uw =ᵐ[volume.restrict (Metric.ball x₀ R)] w)
    {G_star : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Metric.ball x₀ R))}
    (hG_weak_inner : ∀ H : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Metric.ball x₀ R)),
      Tendsto (fun k ↦ ⟪H, W1p.gradient (uSeq k)⟫_ℝ) atTop (𝓝 ⟪H, G_star⟫_ℝ)) :
    G_star = W1p.gradient uw := by
  let E := EuclideanSpace ℝ (Fin n)
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  have : IsFiniteMeasure (volume.restrict Ds) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hweak_star : HasWeakFDerivOn volume D w (fun x ↦ innerSL ℝ (G_star x)) := by
    rw [hasWeakFDerivOn_iff]
    intro e
    rw [hasWeakLineDerivOn_iff_testFunction]
    have hw_loc : LocallyIntegrableOn w Ds volume :=
      (hw_lip.continuousOn.mono Metric.ball_subset_closedBall).locallyIntegrableOn
        Metric.isOpen_ball.measurableSet
    have hG_loc : LocallyIntegrableOn (fun x ↦ innerSL ℝ (G_star x) e) Ds volume := by
      have hint : IntegrableOn (fun x ↦ ⟪G_star x, e⟫_ℝ) Ds volume :=
        ((Lp.memLp G_star).integrable one_le_two).inner_const e
      simpa [innerSL_apply_apply] using hint.locallyIntegrableOn
    refine ⟨inferInstance, hw_loc, hG_loc, fun η ↦ ?_⟩
    have hη_c1 : ContDiff ℝ 1 (η : E → ℝ) := η.contDiff.of_le (by norm_num)
    have hld_eq : (fun x ↦ lineDeriv ℝ (η : E → ℝ) x e) =
        fun x ↦ fderiv ℝ (η : E → ℝ) x e :=
      funext fun x ↦ (hη_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    have hld_cont : Continuous (fun x ↦ lineDeriv ℝ (η : E → ℝ) x e) := by
      rw [hld_eq]
      exact (hη_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hη_zero_out : ∀ x ∉ Ds, (η : E → ℝ) x = 0 := fun x hx ↦
      (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (η.tsupport_subset h))).self_of_nhds
    have hld_zero_out : ∀ x ∉ Ds, lineDeriv ℝ (η : E → ℝ) x e = 0 := fun x hx ↦ by
      have hev : (η : E → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (η.tsupport_subset h))
      rw [congrFun hld_eq x, hev.fderiv_eq]
      simp
    have hld_int : IntegrableOn (fun x ↦ lineDeriv ℝ (η : E → ℝ) x e) Ds volume :=
      (hld_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
        Metric.ball_subset_closedBall
    have hmul_int : ∀ f : E → ℝ, ContinuousOn f (Metric.closedBall x₀ R) →
        IntegrableOn (fun x ↦ lineDeriv ℝ (η : E → ℝ) x e * f x) Ds volume := fun f hf ↦
      ((hld_cont.continuousOn.mul hf).integrableOn_compact
        (isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
    have hLHS_lim : Tendsto (fun k ↦ ∫ x in Ds, lineDeriv ℝ (η : E → ℝ) x e • vSeq k x)
        atTop (𝓝 (∫ x in Ds, lineDeriv ℝ (η : E → ℝ) x e • w x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let Iη : ℝ := ∫ x in Ds, |lineDeriv ℝ (η : E → ℝ) x e|
      have hIη0 : 0 ≤ Iη := integral_nonneg fun _ ↦ abs_nonneg _
      have hδ : 0 < ε / (Iη + 1) := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (ε / (Iη + 1)) hδ)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hint1 := hmul_int (vSeq k) (hv_lip k).continuousOn
      have hint2 := hmul_int w hw_lip.continuousOn
      have hsub_int := hmul_int (fun x ↦ vSeq k x - w x)
        ((hv_lip k).continuousOn.sub hw_lip.continuousOn)
      rw [Real.dist_eq]
      simp only [smul_eq_mul]
      rw [← integral_sub hint1 hint2]
      calc
        |∫ x in Ds, (lineDeriv ℝ (η : E → ℝ) x e * vSeq k x -
            lineDeriv ℝ (η : E → ℝ) x e * w x)|
          ≤ ∫ x in Ds, |lineDeriv ℝ (η : E → ℝ) x e * (vSeq k x - w x)| := by
            simpa only [mul_sub] using abs_integral_le_integral_abs
        _ ≤ ∫ x in Ds, |lineDeriv ℝ (η : E → ℝ) x e| * (ε / (Iη + 1)) := by
            refine setIntegral_mono_on hsub_int.abs (hld_int.abs.mul_const _)
              Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (hN k hk x (Metric.ball_subset_closedBall hx)).le (abs_nonneg _)
        _ = Iη * (ε / (Iη + 1)) := integral_mul_const _ _
        _ < (Iη + 1) * (ε / (Iη + 1)) := mul_lt_mul_of_pos_right (by linarith) hδ
        _ = ε := by field_simp [(by linarith : Iη + 1 ≠ 0)]
    have hT_mem : MemLp (fun x : E ↦ (η : E → ℝ) x • e) 2 (volume.restrict Ds) := by
      have hcont : Continuous (fun x : E ↦ (η : E → ℝ) x • e) :=
        η.continuous.smul continuous_const
      obtain ⟨Mη, hMη⟩ :=
        (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont.continuousOn
      refine MemLp.of_bound hcont.aestronglyMeasurable (max Mη 0) ?_
      change ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), _
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      exact Eventually.of_forall fun x hx ↦
        (hMη x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)
    let Tη : Lp E 2 (volume.restrict Ds) := hT_mem.toLp _
    have hinner_eq : ∀ G : Lp E 2 (volume.restrict Ds),
        ⟪Tη, G⟫_ℝ = ∫ x in Ds, (η : E → ℝ) x • (innerSL ℝ (G x) e) := fun G ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hT_mem.coeFn_toLp] with x hx
      rw [hx, inner_smul_left, RCLike.conj_to_real, innerSL_apply_apply, real_inner_comm,
        smul_eq_mul]
    have hRHS_lim : Tendsto (fun k ↦ -(∫ x in Ds, (η : E → ℝ) x •
          (innerSL ℝ (W1p.gradient (uSeq k) x) e)))
        atTop (𝓝 (-(∫ x in Ds, (η : E → ℝ) x • (innerSL ℝ (G_star x) e)))) := by
      simp_rw [← hinner_eq]
      exact (hG_weak_inner Tη).neg
    have hIBP : ∀ k, (∫ x in Ds, lineDeriv ℝ (η : E → ℝ) x e • vSeq k x) =
        -(∫ x in Ds, (η : E → ℝ) x • (innerSL ℝ (W1p.gradient (uSeq k) x) e)) := fun k ↦ by
      have hw1 := (hasWeakLineDerivOn_iff_testFunction.mp
        ((hasWeakFDerivOn_iff.mp (W1p.hasWeakFDerivOn (uSeq k))) e)).2.2.2 η
      have hL_all : (∫ x in Ds, lineDeriv ℝ (η : E → ℝ) x e • W1p.value (uSeq k) x) =
          ∫ x : E, lineDeriv ℝ (η : E → ℝ) x e • W1p.value (uSeq k) x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hld_zero_out x hx, zero_smul]
      have hR_all : (∫ x in Ds, (η : E → ℝ) x • (innerSL ℝ (W1p.gradient (uSeq k) x) e)) =
          ∫ x : E, (η : E → ℝ) x • (innerSL ℝ (W1p.gradient (uSeq k) x) e) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [hη_zero_out x hx, zero_smul]
      have hcongr : (∫ x in Ds, lineDeriv ℝ (η : E → ℝ) x e • W1p.value (uSeq k) x) =
          ∫ x in Ds, lineDeriv ℝ (η : E → ℝ) x e • vSeq k x := by
        refine integral_congr_ae ?_
        filter_upwards [huSeq_val k] with x hx
        rw [hx]
      rw [← hcongr, hL_all, hR_all]
      exact hw1
    have hRHS_lim' : Tendsto (fun k ↦ ∫ x in Ds, lineDeriv ℝ (η : E → ℝ) x e • vSeq k x)
        atTop (𝓝 (-(∫ x in Ds, (η : E → ℝ) x • (innerSL ℝ (G_star x) e)))) := by
      simpa only [← hIBP] using hRHS_lim
    have hset_eq : (∫ x in Ds, lineDeriv ℝ (η : E → ℝ) x e • w x) =
        -(∫ x in Ds, (η : E → ℝ) x • (innerSL ℝ (G_star x) e)) :=
      tendsto_nhds_unique hLHS_lim hRHS_lim'
    have hL_w : (∫ x in Ds, lineDeriv ℝ (η : E → ℝ) x e • w x) =
        ∫ x : E, lineDeriv ℝ (η : E → ℝ) x e • w x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hld_zero_out x hx, zero_smul]
    have hR_star : (∫ x in Ds, (η : E → ℝ) x • (innerSL ℝ (G_star x) e)) =
        ∫ x : E, (η : E → ℝ) x • (innerSL ℝ (G_star x) e) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hη_zero_out x hx, zero_smul]
    rwa [hL_w, hR_star] at hset_eq
  have hweak_uw : HasWeakFDerivOn volume D w (fun x ↦ innerSL ℝ (W1p.gradient uw x)) :=
    (W1p.hasWeakFDerivOn uw).congr_ae huw_val
  have hae := hweak_star.ae_eq hweak_uw
  refine Lp.ext ?_
  filter_upwards [hae] with x hx
  exact (InnerProductSpace.toDual ℝ E).injective (by
    ext y
    simpa only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
      congrArg (fun l : E →L[ℝ] ℝ ↦ l y) hx)

private lemma integral_le_of_weak_gradient_tendsto {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c1 : ContDiff ℝ 1 g) (hg_conv : ConvexOn ℝ univ g)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {m : ℝ}
    {vSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_lip : ∀ k, LipschitzOnWith L.toNNReal (vSeq k) (Metric.closedBall x₀ R))
    (hw_lip : LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R))
    {uSeq : ℕ → W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2}
    (huSeq_grad : ∀ k,
      W1p.gradient (uSeq k) =ᵐ[volume.restrict (Metric.ball x₀ R)] gradient (vSeq k))
    {uw : W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2}
    (huw_grad : W1p.gradient uw =ᵐ[volume.restrict (Metric.ball x₀ R)] gradient w)
    (huw_norm : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), ‖W1p.gradient uw x‖ ≤ L)
    (hG_weak_inner : ∀ H : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Metric.ball x₀ R)),
      Tendsto (fun k ↦ ⟪H, W1p.gradient (uSeq k)⟫_ℝ) atTop (𝓝 ⟪H, W1p.gradient uw⟫_ℝ))
    {bSeq : ℕ → ℝ} (hb_lim : Tendsto bSeq atTop (𝓝 m))
    (hJ_le : ∀ k, (∫ x in Metric.ball x₀ R, g (gradient (vSeq k) x)) ≤ bSeq k) :
    (∫ x in Metric.ball x₀ R, g (gradient w x)) ≤ m := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := Metric.ball x₀ R
  have : IsFiniteMeasure (volume.restrict Ds) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hgrad_g_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_c1.continuous_fderiv one_ne_zero)
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E) L).exists_bound_of_continuousOn
    hgrad_g_cont.continuousOn
  have hH_mem : MemLp (fun x ↦ gradient g (W1p.gradient uw x)) 2 (volume.restrict Ds) := by
    refine MemLp.of_bound
      (hgrad_g_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient uw)))
      (max Mg 0) ?_
    filter_upwards [huw_norm] with x hx
    exact (hMg _ (by simpa [Metric.mem_closedBall,
      dist_zero_right] using hx)).trans (le_max_left _ _)
  let H : Lp E 2 (volume.restrict Ds) := hH_mem.toLp _
  have hint_w : Integrable (fun x ↦ g (W1p.gradient uw x)) (volume.restrict Ds) :=
    (integrable_comp_gradient_of_lipschitz hg_c1.continuous hR hL hw_lip).congr
      (by filter_upwards [huw_grad] with x hx; rw [hx])
  have hJw_eq : (∫ x in Ds, g (gradient w x)) = ∫ x in Ds, g (W1p.gradient uw x) :=
    integral_congr_ae (by filter_upwards [huw_grad] with x hx; rw [hx])
  have hstep : ∀ k, (∫ x in Ds, g (gradient w x)) +
      ⟪H, W1p.gradient (uSeq k) - W1p.gradient uw⟫_ℝ ≤ bSeq k := fun k ↦ by
    have hinner : ⟪H, W1p.gradient (uSeq k) - W1p.gradient uw⟫_ℝ =
        ∫ x in Ds, ⟪gradient g (W1p.gradient uw x),
          W1p.gradient (uSeq k) x - W1p.gradient uw x⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hH_mem.coeFn_toLp,
        Lp.coeFn_sub (W1p.gradient (uSeq k)) (W1p.gradient uw)] with x h1 h2
      rw [h1, h2, Pi.sub_apply, real_inner_comm]
    have hJk_eq : (∫ x in Ds, g (gradient (vSeq k) x)) =
        ∫ x in Ds, g (W1p.gradient (uSeq k) x) :=
      integral_congr_ae (by filter_upwards [huSeq_grad k] with x hx; rw [hx])
    have hint_k : Integrable (fun x ↦ g (W1p.gradient (uSeq k) x)) (volume.restrict Ds) :=
      (integrable_comp_gradient_of_lipschitz hg_c1.continuous hR hL (hv_lip k)).congr
        (by filter_upwards [huSeq_grad k] with x hx; rw [hx])
    have hint_in : Integrable (fun x ↦ ⟪gradient g (W1p.gradient uw x),
        W1p.gradient (uSeq k) x - W1p.gradient uw x⟫_ℝ) (volume.restrict Ds) := by
      refine (L2.integrable_inner H (W1p.gradient (uSeq k) - W1p.gradient uw)).congr ?_
      filter_upwards [hH_mem.coeFn_toLp,
        Lp.coeFn_sub (W1p.gradient (uSeq k)) (W1p.gradient uw)] with x h1 h2
      rw [h1, h2, Pi.sub_apply, real_inner_comm]
    calc
      (∫ x in Ds, g (gradient w x)) + ⟪H, W1p.gradient (uSeq k) - W1p.gradient uw⟫_ℝ
        = ∫ x in Ds, (g (W1p.gradient uw x) +
            ⟪gradient g (W1p.gradient uw x),
              W1p.gradient (uSeq k) x - W1p.gradient uw x⟫_ℝ) := by
          rw [hJw_eq, hinner, integral_add hint_w hint_in]
      _ ≤ ∫ x in Ds, g (W1p.gradient (uSeq k) x) :=
          integral_mono_ae (hint_w.add hint_in) hint_k
            (Eventually.of_forall fun x ↦ convex_subgradient_le hg_c1 hg_conv _ _)
      _ = ∫ x in Ds, g (gradient (vSeq k) x) := hJk_eq.symm
      _ ≤ bSeq k := hJ_le k
  have hLHS_lim : Tendsto (fun k ↦ (∫ x in Ds, g (gradient w x)) +
      ⟪H, W1p.gradient (uSeq k) - W1p.gradient uw⟫_ℝ)
      atTop (𝓝 (∫ x in Ds, g (gradient w x))) := by
    have hsub : ∀ k, ⟪H, W1p.gradient (uSeq k) - W1p.gradient uw⟫_ℝ =
        ⟪H, W1p.gradient (uSeq k)⟫_ℝ - ⟪H, W1p.gradient uw⟫_ℝ := fun k ↦ inner_sub_right _ _ _
    simp_rw [hsub]
    have ht := (hG_weak_inner H).sub (tendsto_const_nhds (x := ⟪H, W1p.gradient uw⟫_ℝ))
    rw [sub_self] at ht
    simpa using tendsto_const_nhds.add ht
  exact le_of_tendsto_of_tendsto hLHS_lim hb_lim (Eventually.of_forall hstep)

private lemma eqOn_closedBall_of_strictConvex_min {n : ℕ} (hn : 0 < n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    (hg_strict : StrictConvexOn ℝ univ g)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {φ w v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R))
    (hw_bdry : ∀ x ∈ Metric.sphere x₀ R, w x = φ x)
    (hv_lip : LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R))
    (hv_bdry : ∀ x ∈ Metric.sphere x₀ R, v x = φ x)
    (hmin_mid : ∀ z : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzOnWith L.toNNReal z (Metric.closedBall x₀ R) →
      (∀ x ∈ Metric.sphere x₀ R, z x = φ x) →
      (∫ x in Metric.ball x₀ R, g (gradient w x)) ≤
        ∫ x in Metric.ball x₀ R, g (gradient z x))
    (hJv_le : (∫ x in Metric.ball x₀ R, g (gradient v x)) ≤
      ∫ x in Metric.ball x₀ R, g (gradient w x)) :
    ∀ x ∈ Metric.closedBall x₀ R, v x = w x := by
  let E := EuclideanSpace ℝ (Fin n)
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  let v_mid : E → ℝ := fun x ↦ (1 / 2 : ℝ) * v x + (1 / 2 : ℝ) * w x
  have hv_mid_lip : LipschitzOnWith L.toNNReal v_mid (Metric.closedBall x₀ R) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ hL]
    have h1 := hv_lip.dist_le_mul x hx y hy
    have h2 := hw_lip.dist_le_mul x hx y hy
    rw [Real.dist_eq, Real.coe_toNNReal _ hL] at h1 h2
    have hEq : v_mid x - v_mid y = (1 / 2 : ℝ) * (v x - v y) + (1 / 2 : ℝ) * (w x - w y) := by
      simp only [v_mid]; ring
    rw [hEq]
    calc
      |(1 / 2 : ℝ) * (v x - v y) + (1 / 2 : ℝ) * (w x - w y)|
        ≤ |(1 / 2 : ℝ) * (v x - v y)| + |(1 / 2 : ℝ) * (w x - w y)| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |v x - v y| + (1 / 2 : ℝ) * |w x - w y| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (L * dist x y) + (1 / 2 : ℝ) * (L * dist x y) := by gcongr
      _ = L * dist x y := by ring
  have hv_mid_bdry : ∀ x ∈ Metric.sphere x₀ R, v_mid x = φ x := fun x hx ↦ by
    simp only [v_mid, hv_bdry x hx, hw_bdry x hx]; ring
  obtain ⟨uv1, huv1_val, huv1_grad, _⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hL hv_lip
  obtain ⟨uw1, huw1_val, huw1_grad, _⟩ := exists_w1p_of_lipschitzOn_closedBall hR 1 hL hw_lip
  obtain ⟨umid1, humid1_val, humid1_grad, _⟩ :=
    exists_w1p_of_lipschitzOn_closedBall hR 1 hL hv_mid_lip
  have hgrad_mid : gradient v_mid =ᵐ[volume.restrict Ds]
      fun x ↦ (1 / 2 : ℝ) • gradient v x + (1 / 2 : ℝ) • gradient w x := by
    let ucomb : W1p volume D 1 := (1 / 2 : ℝ) • uv1 + (1 / 2 : ℝ) • uw1
    have hval_comb : W1p.value ucomb =ᵐ[volume.restrict Ds] v_mid := by
      have hlin : W1p.value ucomb = (1 / 2 : ℝ) • W1p.value uv1 + (1 / 2 : ℝ) • W1p.value uw1 := by
        simp only [ucomb, ← W1p.valueL_apply, map_add, map_smul]
      rw [hlin]
      filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • W1p.value uv1) ((1 / 2 : ℝ) • W1p.value uw1),
        Lp.coeFn_smul (1 / 2 : ℝ) (W1p.value uv1), Lp.coeFn_smul (1 / 2 : ℝ) (W1p.value uw1),
        huv1_val, huw1_val] with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5]
      rfl
    have hgrad_comb : W1p.gradient ucomb =ᵐ[volume.restrict Ds]
        fun x ↦ (1 / 2 : ℝ) • gradient v x + (1 / 2 : ℝ) • gradient w x := by
      have hlin : W1p.gradient ucomb =
          (1 / 2 : ℝ) • W1p.gradient uv1 + (1 / 2 : ℝ) • W1p.gradient uw1 := by
        simp only [ucomb, ← W1p.gradientL_apply, map_add, map_smul]
      rw [hlin]
      filter_upwards
        [Lp.coeFn_add ((1 / 2 : ℝ) • W1p.gradient uv1) ((1 / 2 : ℝ) • W1p.gradient uw1),
        Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient uv1),
        Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient uw1),
        huv1_grad, huw1_grad] with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5]
    have hae := ((W1p.hasWeakFDerivOn umid1).congr_ae humid1_val).ae_eq
      ((W1p.hasWeakFDerivOn ucomb).congr_ae hval_comb)
    filter_upwards [humid1_grad, hgrad_comb, hae] with x h1 h2 h3
    rw [← h1, ← h2]
    exact (InnerProductSpace.toDual ℝ E).injective (by
      ext y
      simpa only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
        congrArg (fun l : E →L[ℝ] ℝ ↦ l y) h3)
  let δ : E → ℝ := fun x ↦
    (1 / 2 : ℝ) * g (gradient v x) + (1 / 2 : ℝ) * g (gradient w x) -
      g ((1 / 2 : ℝ) • gradient v x + (1 / 2 : ℝ) • gradient w x)
  have hδ_nonneg : ∀ x, 0 ≤ δ x := fun x ↦ by
    have hconv := hg_strict.convexOn.2 (mem_univ (gradient v x)) (mem_univ (gradient w x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    dsimp only [δ]
    linarith
  have hint_v : Integrable (fun x ↦ g (gradient v x)) (volume.restrict Ds) :=
    integrable_comp_gradient_of_lipschitz hg_cont hR hL hv_lip
  have hint_w : Integrable (fun x ↦ g (gradient w x)) (volume.restrict Ds) :=
    integrable_comp_gradient_of_lipschitz hg_cont hR hL hw_lip
  have hint_mid : Integrable (fun x ↦ g ((1 / 2 : ℝ) • gradient v x + (1 / 2 : ℝ) • gradient w x))
      (volume.restrict Ds) :=
    (integrable_comp_gradient_of_lipschitz hg_cont hR hL hv_mid_lip).congr
      (by filter_upwards [hgrad_mid] with x hx; rw [hx])
  have hδ_int : Integrable δ (volume.restrict Ds) :=
    ((hint_v.const_mul (1 / 2)).add (hint_w.const_mul (1 / 2))).sub hint_mid
  have hδ_integral : ∫ x in Ds, δ x = 0 := by
    have hmid_eq : (∫ x in Ds, g ((1 / 2 : ℝ) • gradient v x + (1 / 2 : ℝ) • gradient w x)) =
        ∫ x in Ds, g (gradient v_mid x) :=
      integral_congr_ae (by filter_upwards [hgrad_mid] with x hx; rw [hx])
    have hcalc : ∫ x in Ds, δ x =
        (1 / 2 : ℝ) * (∫ x in Ds, g (gradient v x)) +
          (1 / 2 : ℝ) * (∫ x in Ds, g (gradient w x)) -
          ∫ x in Ds, g (gradient v_mid x) := by
      dsimp only [δ]
      have hadd : Integrable (fun x ↦ (1 / 2 : ℝ) * g (gradient v x) +
          (1 / 2 : ℝ) * g (gradient w x)) (volume.restrict Ds) :=
        (hint_v.const_mul (1 / 2)).add (hint_w.const_mul (1 / 2))
      rw [integral_sub hadd hint_mid,
        integral_add (hint_v.const_mul (1 / 2)) (hint_w.const_mul (1 / 2)),
        integral_const_mul, integral_const_mul, hmid_eq]
    have hle0 : ∫ x in Ds, δ x ≤ 0 := by
      have hJw_le_mid : (∫ x in Ds, g (gradient w x)) ≤ ∫ x in Ds, g (gradient v_mid x) :=
        hmin_mid v_mid hv_mid_lip hv_mid_bdry
      have hJv_le' : (∫ x in Ds, g (gradient v x)) ≤ ∫ x in Ds, g (gradient w x) := hJv_le
      linarith
    exact le_antisymm hle0 (integral_nonneg hδ_nonneg)
  have hδ_zero : δ =ᵐ[volume.restrict Ds] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hδ_nonneg) hδ_int).mp hδ_integral
  have hgrad_ae_eq : W1p.gradient uv1 =ᵐ[volume.restrict Ds] W1p.gradient uw1 := by
    filter_upwards [hδ_zero, huv1_grad, huw1_grad] with x hx hgv hgw
    rw [hgv, hgw]
    by_contra hne
    have hlt := hg_strict.2 trivial trivial hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have hx0 : δ x = 0 := hx
    dsimp only [δ] at hx0
    linarith
  exact eqOn_closedBall_of_gradient_ae_eq hn hR hL hv_lip hw_lip
    (fun x hx ↦ (hv_bdry x hx).trans (hw_bdry x hx).symm) huv1_val huw1_val hgrad_ae_eq

/-- Direct-method existence and uniqueness of the minimizer of `v ↦ ∫_{B_R(x₀)} g(∇ v)` over
`L`-Lipschitz functions on `closedBall x₀ R` agreeing with `φ` on `sphere x₀ R`. -/
theorem existsUnique_lipschitz_minimizer_ball {n : ℕ} (hn : 0 < n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg0 : ∀ Z, 0 ≤ g Z) (hg_c2 : ContDiff ℝ 2 g) (hg_strict : StrictConvexOn ℝ univ g)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_lip : LipschitzOnWith L.toNNReal φ (Metric.closedBall x₀ R)) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzOnWith L.toNNReal w (Metric.closedBall x₀ R) ∧
      (∀ x ∈ Metric.sphere x₀ R, w x = φ x) ∧
      (∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) →
        (∀ x ∈ Metric.sphere x₀ R, v x = φ x) →
        (∫ x in Metric.ball x₀ R, g (gradient w x)) ≤
          ∫ x in Metric.ball x₀ R, g (gradient v x)) ∧
      (∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) →
        (∀ x ∈ Metric.sphere x₀ R, v x = φ x) →
        (∫ x in Metric.ball x₀ R, g (gradient v x)) ≤
          (∫ x in Metric.ball x₀ R, g (gradient w x)) →
        ∀ x ∈ Metric.closedBall x₀ R, v x = w x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let D : Opens E := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let Ds : Set E := D
  have : IsFiniteMeasure (volume.restrict Ds) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let 𝒜 : Set (E → ℝ) :=
    {v | LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) ∧
      ∀ x ∈ Metric.sphere x₀ R, v x = φ x}
  let J : (E → ℝ) → ℝ := fun v ↦ ∫ x in Ds, g (gradient v x)
  have hne : (J '' 𝒜).Nonempty := ⟨J φ, φ, ⟨hφ_lip, fun _ _ ↦ rfl⟩, rfl⟩
  have hbdd : BddBelow (J '' 𝒜) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact integral_nonneg fun x ↦ hg0 (gradient v x)⟩
  let m : ℝ := sInf (J '' 𝒜)
  have hmin_seq : ∀ k : ℕ, ∃ vk ∈ 𝒜, J vk ≤ m + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hlt : m < m + 1 / ((k : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨vk, hvk, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨vk, hvk, hy.le⟩
  choose vSeq hvSeq_mem hvSeq_J using hmin_seq
  obtain ⟨w, ψ, hψ_mono, hw_lip, hw_bdry, hunif⟩ :=
    exists_unif_subseq_lipschitz_closedBall hn hR hL
      (fun k ↦ (hvSeq_mem k).1) (fun k ↦ (hvSeq_mem k).2)
  have hu_ex : ∀ k, ∃ uk : W1p volume D 2,
      W1p.value uk =ᵐ[volume.restrict Ds] vSeq (ψ k) ∧
      W1p.gradient uk =ᵐ[volume.restrict Ds] gradient (vSeq (ψ k)) ∧
      ∀ᵐ x ∂volume.restrict Ds, ‖W1p.gradient uk x‖ ≤ L := fun k ↦
    exists_w1p_of_lipschitzOn_closedBall hR 2 hL (hvSeq_mem (ψ k)).1
  choose uSeq huSeq_val huSeq_grad huSeq_norm using hu_ex
  let M_g : ℝ := L * (volume.real Ds) ^ ((1 : ℝ) / 2)
  have hG_bound : ∀ k, ‖W1p.gradient (uSeq k)‖ ≤ M_g := fun k ↦ by
    have h1 : eLpNorm (W1p.gradient (uSeq k)) 2 (volume.restrict Ds) ≤
        ENNReal.ofReal L * (volume.restrict Ds univ) ^ ((1 : ℝ) / 2) := by
      have hbd := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable (W1p.gradient (uSeq k)))
        (huSeq_norm k)
      simpa only [ENNReal.toReal_ofNat, one_div, mul_comm] using hbd
    rw [Lp.norm_def]
    have h2 : (ENNReal.ofReal L * (volume.restrict Ds univ) ^ ((1 : ℝ) / 2)).toReal = M_g := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL, ← ENNReal.toReal_rpow,
        Measure.restrict_apply_univ]
      rfl
    rw [← h2]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))) h1
  have hcpt_ball : IsCompact (closure (toWeakSpace ℝ (Lp E 2 (volume.restrict Ds)) ''
      Metric.closedBall (0 : Lp E 2 (volume.restrict Ds)) M_g)) := by
    have hsurj := MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := E) (p := 2)
      (μ := volume.restrict Ds) (by norm_num) (by norm_num)
    have hc := TauCeti.isCompact_toWeakSpace_closedBall (𝕜 := ℝ) hsurj 0 M_g
    rwa [hc.isClosed.closure_eq]
  obtain ⟨G_star, χ, hχ_mono, hG_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcpt_ball
      (u := fun k ↦ W1p.gradient (uSeq k))
      (fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hG_bound k)
  obtain ⟨uw, huw_val, huw_grad, huw_norm⟩ := exists_w1p_of_lipschitzOn_closedBall hR 2 hL hw_lip
  have hG_weak_inner : ∀ H : Lp E 2 (volume.restrict Ds),
      Tendsto (fun k ↦ ⟪H, W1p.gradient (uSeq (χ k))⟫_ℝ) atTop (𝓝 ⟪H, G_star⟫_ℝ) := fun H ↦ by
    let ℓ : StrongDual ℝ (Lp E 2 (volume.restrict Ds)) := InnerProductSpace.toDual ℝ _ H
    have hc : Continuous (fun z : WeakSpace ℝ (Lp E 2 (volume.restrict Ds)) ↦ ℓ z) :=
      WeakBilin.eval_continuous (B := (topDualPairing ℝ (Lp E 2 (volume.restrict Ds))).flip) ℓ
    exact (hc.tendsto _).comp hG_weak
  have hunif_sub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ Metric.closedBall x₀ R, |vSeq (ψ (χ k)) x - w x| < ε := fun ε hε ↦
    hχ_mono.tendsto_atTop.eventually (hunif ε hε)
  have hG_star_eq : G_star = W1p.gradient uw :=
    weak_limit_eq_gradient_ball hR hL (fun k ↦ (hvSeq_mem (ψ (χ k))).1) hw_lip hunif_sub
      (fun k ↦ huSeq_val (χ k)) huw_val hG_weak_inner
  have hG_weak_uw : ∀ H : Lp E 2 (volume.restrict Ds),
      Tendsto (fun k ↦ ⟪H, W1p.gradient (uSeq (χ k))⟫_ℝ) atTop (𝓝 ⟪H, W1p.gradient uw⟫_ℝ) := by
    simpa only [hG_star_eq] using hG_weak_inner
  have hb_lim : Tendsto (fun k : ℕ ↦ m + 1 / ((ψ (χ k) : ℝ) + 1)) atTop (𝓝 m) := by
    have hcomp : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((ψ (χ k) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (hψ_mono.comp hχ_mono).tendsto_atTop
    simpa using tendsto_const_nhds.add hcomp
  have hJw_le_m : J w ≤ m :=
    integral_le_of_weak_gradient_tendsto (hg_c2.of_le (by norm_num)) hg_strict.convexOn hR hL
      (fun k ↦ (hvSeq_mem (ψ (χ k))).1) hw_lip (fun k ↦ huSeq_grad (χ k)) huw_grad huw_norm
      hG_weak_uw hb_lim (fun k ↦ hvSeq_J (ψ (χ k)))
  have hmin : ∀ v : E → ℝ, LipschitzOnWith L.toNNReal v (Metric.closedBall x₀ R) →
      (∀ x ∈ Metric.sphere x₀ R, v x = φ x) → J w ≤ J v := fun v hv_lip hv_bdry ↦
    hJw_le_m.trans (csInf_le hbdd ⟨v, ⟨hv_lip, hv_bdry⟩, rfl⟩)
  refine ⟨w, hw_lip, hw_bdry, hmin, fun v hv_lip hv_bdry hJv_le ↦ ?_⟩
  exact eqOn_closedBall_of_strictConvex_min hn hg_c2.continuous hg_strict hR hL
    hw_lip hw_bdry hv_lip hv_bdry hmin hJv_le

end DirectMethodBall

end Papers.arxiv_2301_01072
