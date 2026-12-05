module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.CalderonCommutatorDist
public import Papers.arxiv_2308_10887.HilbertOfDerivBMO

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Tail Ray Integration by Parts for $H(A')$ and Calderón Commutator $T(1)$ Identities

This module establishes the improper-ray and exterior-ball integration-by-parts identities
relating the subtracted tail of $H(A')$ (`hilbertOfDeriv`) to the Calderón commutator kernel
$K_A(x, y)$, together with the truncated-interval integration-by-parts identities for
`hilbertSmoothApply` needed in the David–Journé $T(1) \in \mathrm{BMO}$ proof.

## Main declarations

* `Papers.arxiv_2308_10887.integral_hilbertOfDeriv_tail_ray`: right-ray IBP identity on
  $(M, \infty)$ for the subtracted Hilbert kernel against $A'$.
* `Papers.arxiv_2308_10887.integral_hilbertOfDeriv_tail_left_ray`: left-ray IBP identity on
  $(-\infty, -M)$ by reflection symmetry.
* `Papers.arxiv_2308_10887.ae_compl_ball_eq_Iio_union_Ioi`: almost-everywhere decomposition of
  $B(0, M)^c$ as $(-\infty, -M) \cup (M, \infty)$.
* `Papers.arxiv_2308_10887.integral_compl_ball_eq_tail_rays`: full exterior identity matching the
  $H(A')$ tail integral with the off-support Calderón commutator pairing plus boundary terms.
* `Papers.arxiv_2308_10887.ibp_hilbertSmoothApply_mul_deriv`: interval IBP on $[-M, M]$ for
  `hilbertSmoothApply ψ` against $A'$.
* `Papers.arxiv_2308_10887.integral_lineDeriv_div_sub_Ioc`: smooth cutoff integration identity on
  $(-M, M]$ cancelling the boundary terms against the cutoff derivative.

## Source correspondence

* `main.tex`: §1.4 and §4.1 (integration-by-parts reductions for
  the David–Journé $T(1) = H(A')$ step of the first Calderón commutator).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_10887

/-! ### 1. Exterior Kernel Integrability and Tail Ray Integration by Parts -/

private lemma integrableOn_hilbertKernel_sub_mul_deriv_real {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {M x : ℝ} (hM : 0 < M) (hx : |x| < M) {s : Set ℝ}
    (hs : s ⊆ (Metric.ball (0 : ℝ) M)ᶜ) :
    IntegrableOn (fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y)
      s volume := by
  refine (((integrableOn_hilbertKernel_sub_compl_ball hM hx).mono_set hs).norm.const_mul
    (L : ℝ)).mono'
    (((continuous_const.mul (continuous_const.sub continuous_id)).measurable.inv.sub
      (continuous_const.mul (continuous_const.sub continuous_id)).measurable.inv).mul
      (measurable_deriv A)).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hA (x₀ := y))
    (abs_nonneg _)

private lemma integrableOn_calderonKernel_sub_compl_ball {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {M x : ℝ} (hM : 0 < M) (hx : |x| < M / 2) :
    IntegrableOn
      (fun y : ℝ ↦ Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2))
      (Metric.ball (0 : ℝ) M)ᶜ volume := by
  have h1 := isStandardCZKernel_calderonCommutatorKernel hA
  have hint_c : IntegrableOn
      (fun y : ℝ ↦ calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y)
      (Metric.ball (0 : ℝ) M)ᶜ volume := by
    refine ((integrableOn_abs_rpow_neg_two_compl_ball hM).const_mul
      (Real.pi⁻¹ * (14 * (L : ℝ)) * |x|)).mono'
      ((h1.2.1.comp_measurable (measurable_const.prodMk measurable_id)).sub
        (h1.2.1.comp_measurable (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at hy
    have hdist : 2 * dist x 0 < dist 0 y := by
      rw [Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg]; linarith
    have hsm := h1.2.2.2.2.2 x 0 y hdist
    rw [Module.finrank_self, Nat.cast_one, show -((1 : ℝ) + 1) = -(2 : ℝ) by ring,
      NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (inv_nonneg.mpr Real.pi_pos.le),
      Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg, Real.rpow_one] at hsm
    calc ‖calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y‖
        ≤ Real.pi⁻¹ * (14 * (L : ℝ)) * (|x| * |y| ^ (-(2 : ℝ))) := hsm
      _ = (Real.pi⁻¹ * (14 * (L : ℝ)) * |x|) * |y| ^ (-(2 : ℝ)) := by ring
  have heq : (fun y : ℝ ↦ Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2)) =
      fun y : ℝ ↦ (calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y).re :=
    funext fun y ↦ by
      simp only [Complex.sub_re, calderonCommutatorKernel_apply, Complex.ofReal_re]
      ring
  rw [heq]
  exact Complex.reCLM.integrable_comp hint_c

/-- Integration by parts on the right tail ray $(M, \infty)$ converting the subtracted Hilbert
kernel against $A'$ into the Calderón commutator kernel difference minus the boundary term at
$M$. -/
theorem integral_hilbertOfDeriv_tail_ray {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {M x : ℝ} (hM : 0 < M) (hx : |x| < M / 2) :
    ∫ y in Set.Ioi M, ((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y =
      (∫ y in Set.Ioi M, Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2)) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)) := by
  let f : ℝ → ℝ := fun y ↦ (Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹
  let f' : ℝ → ℝ := fun y ↦ (Real.pi * (x - y) ^ 2)⁻¹ - (Real.pi * (0 - y) ^ 2)⁻¹
  have hf_deriv : ∀ y : ℝ, M ≤ y → HasDerivAt f (f' y) y := fun y hy ↦ by
    have hy_pos : 0 < y := hM.trans_le hy
    have hxy_ne : x - y ≠ 0 := fun h ↦ by
      have : |x| < M / 2 := hx; linarith [abs_lt.mp this, sub_eq_zero.mp h]
    have h0y_ne : 0 - y ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun z : ℝ ↦ (Real.pi * (x - z))⁻¹)
        ((Real.pi * (x - y) ^ 2)⁻¹) y := by
      have hsub : HasDerivAt (fun z : ℝ ↦ Real.pi * (x - z)) (-Real.pi) y := by
        simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
          ((hasDerivAt_const y x).sub (hasDerivAt_id' y)).const_mul Real.pi
      have hinv := hsub.inv (mul_ne_zero Real.pi_ne_zero hxy_ne)
      have heq : -(-Real.pi) / (Real.pi * (x - y)) ^ 2 = (Real.pi * (x - y) ^ 2)⁻¹ := by
        field_simp [Real.pi_ne_zero, hxy_ne]
      rwa [heq] at hinv
    have hd2 : HasDerivAt (fun z : ℝ ↦ (Real.pi * (0 - z))⁻¹)
        ((Real.pi * (0 - y) ^ 2)⁻¹) y := by
      have hsub : HasDerivAt (fun z : ℝ ↦ Real.pi * (0 - z)) (-Real.pi) y := by
        simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
          ((hasDerivAt_const y (0 : ℝ)).sub (hasDerivAt_id' y)).const_mul Real.pi
      have hinv := hsub.inv (mul_ne_zero Real.pi_ne_zero h0y_ne)
      have heq : -(-Real.pi) / (Real.pi * (0 - y)) ^ 2 = (Real.pi * (0 - y) ^ 2)⁻¹ := by
        field_simp [Real.pi_ne_zero, h0y_ne]
      rwa [heq] at hinv
    exact hd1.sub hd2
  have hf_ac : ∀ K : ℝ, M ≤ K → AbsolutelyContinuousOnInterval f M K := fun K hK ↦ by
    have hlip : LipschitzOnWith
        ((Real.pi * (M / 2) ^ 2)⁻¹.toNNReal + (Real.pi * M ^ 2)⁻¹.toNNReal) f (Set.Icc M K) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (f := f)
        (fun y hy ↦ (hf_deriv y hy.1).differentiableAt) (fun y hy ↦ ?_) (convex_Icc M K)
      rw [(hf_deriv y hy.1).deriv]
      have hy_ge : M ≤ y := hy.1
      have hxy_ge : M / 2 ≤ |x - y| := by
        have : |x| < M / 2 := hx; linarith [abs_lt.mp this, le_abs_self (y - x), abs_sub_comm x y]
      have h1 : |f' y| ≤ (Real.pi * (M / 2) ^ 2)⁻¹ + (Real.pi * M ^ 2)⁻¹ := by
        dsimp [f']
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_inv, abs_mul, abs_pow, abs_of_pos Real.pi_pos]
          exact inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxy_ge 2) Real.pi_pos.le)
        · rw [abs_inv, abs_mul, abs_pow, abs_of_pos Real.pi_pos, zero_sub, abs_neg,
            abs_of_pos (hM.trans_le hy_ge)]
          exact inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hy_ge 2) Real.pi_pos.le)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_add,
        Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
      exact h1
    exact (hlip.mono (by rw [Set.uIcc_of_le hK])).absolutelyContinuousOnInterval
  have hg_ac : ∀ K : ℝ, M ≤ K → AbsolutelyContinuousOnInterval (fun y : ℝ ↦ A y - A x) M K :=
    fun K _ ↦ ((LipschitzWith.of_dist_le_mul (f := fun y : ℝ ↦ A y - A x) fun u v ↦ by
      simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using
        hA.dist_le_mul u v).lipschitzOnWith (s := Set.uIcc M K)).absolutelyContinuousOnInterval
  have hibp_K : ∀ K : ℝ, M ≤ K →
      ∫ y in M..K, f y * deriv A y =
        (∫ y in M..K, Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2)) +
          (f K * (A K - A x) + (Real.pi * (0 - K))⁻¹ * (A 0 - A x)) -
          Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)) := by
    intro K hK
    have hibp := (hf_ac K hK).integral_mul_deriv_eq_deriv_mul (hg_ac K hK)
    have hd_g : ∀ y : ℝ, deriv (fun z : ℝ ↦ A z - A x) y = deriv A y :=
      fun _ ↦ deriv_sub_const (A x)
    have hd_f : ∀ y ∈ Set.Icc M K, deriv f y = f' y := fun y hy ↦ (hf_deriv y hy.1).deriv
    have hcongr1 : ∫ y in M..K, f y * deriv (fun z : ℝ ↦ A z - A x) y =
        ∫ y in M..K, f y * deriv A y :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [hd_g y]
    have hcongr2 : ∫ y in M..K, deriv f y * (A y - A x) =
        ∫ y in M..K, f' y * (A y - A x) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hK] at hy; rw [hd_f y hy]
    rw [hcongr1, hcongr2] at hibp
    have h0_int : ∫ y in M..K, (Real.pi * (0 - y) ^ 2)⁻¹ =
        (Real.pi * (0 - K))⁻¹ - (Real.pi * (0 - M))⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := M) (b := K)
        (f := fun y : ℝ ↦ (Real.pi * (0 - y))⁻¹)
        (f' := fun y : ℝ ↦ (Real.pi * (0 - y) ^ 2)⁻¹)
        (fun y hy ↦ ?_) (ContinuousOn.intervalIntegrable ?_)
      · rw [Set.uIcc_of_le hK] at hy
        have hy0 : 0 - y ≠ 0 := by linarith [hy.1]
        have hsub : HasDerivAt (fun z : ℝ ↦ Real.pi * (0 - z)) (-Real.pi) y := by
          simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
            ((hasDerivAt_const y (0 : ℝ)).sub (hasDerivAt_id' y)).const_mul Real.pi
        have hinv := hsub.inv (mul_ne_zero Real.pi_ne_zero hy0)
        have heq : -(-Real.pi) / (Real.pi * (0 - y)) ^ 2 = (Real.pi * (0 - y) ^ 2)⁻¹ := by
          field_simp [Real.pi_ne_zero, hy0]
        rwa [heq] at hinv
      · rw [Set.uIcc_of_le hK]
        exact ContinuousOn.inv₀
          (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
          fun y hy ↦ mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (by linarith [hy.1]))
    have hker_split : ∫ y in M..K,
        Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2) =
        -(∫ y in M..K, f' y * (A y - A x)) -
          (A 0 - A x) * ((Real.pi * (0 - K))⁻¹ - (Real.pi * (0 - M))⁻¹) := by
      have hi1 : IntervalIntegrable (fun y : ℝ ↦ f' y * (A y - A x)) volume M K := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hK]
        refine ContinuousOn.mul ?_ (hA.continuous.sub continuous_const).continuousOn
        refine ContinuousOn.sub
          (ContinuousOn.inv₀
            (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
            fun y hy ↦ mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 fun h ↦ by
              have : |x| < M / 2 := hx; linarith [abs_lt.mp this, sub_eq_zero.mp h, hy.1]))
          (ContinuousOn.inv₀
            (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
            fun y hy ↦ mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (by linarith [hy.1])))
      have hi2 : IntervalIntegrable
          (fun y : ℝ ↦ (A 0 - A x) * (Real.pi * (0 - y) ^ 2)⁻¹) volume M K := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hK]
        exact continuousOn_const.mul (ContinuousOn.inv₀
          (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
          fun y hy ↦ mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (by linarith [hy.1])))
      rw [← h0_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_sub (f := fun y : ℝ ↦ -(f' y * (A y - A x))) hi1.neg hi2]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hK] at hy
      have hxy0 : x - y ≠ 0 := fun h ↦ by
        have : |x| < M / 2 := hx; linarith [abs_lt.mp this, sub_eq_zero.mp h, hy.1]
      have h0y0 : 0 - y ≠ 0 := by linarith [hy.1]
      dsimp [f']; field_simp [Real.pi_ne_zero, hxy0, h0y0]; ring
    have hM_alg : -f M * (A M - A x) - (Real.pi * (0 - M))⁻¹ * (A 0 - A x) =
        -Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)) := by
      have hxM : x - M ≠ 0 := fun h ↦ by
        have : |x| < M / 2 := hx; linarith [abs_lt.mp this, sub_eq_zero.mp h]
      dsimp [f]; field_simp [Real.pi_ne_zero, hxM, hM.ne']; ring
    rw [hibp, hker_split]
    linear_combination hM_alg
  have hint_lhs : IntegrableOn (fun y : ℝ ↦ f y * deriv A y) (Set.Ioi M) volume :=
    integrableOn_hilbertKernel_sub_mul_deriv_real hA hM (hx.trans (half_lt_self hM))
      (s := Set.Ioi M) fun y (hy : M < y) ↦ by
        rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt]
        exact (le_abs_self y).trans' hy.le
  have hint_rhs : IntegrableOn
      (fun y : ℝ ↦ Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2))
      (Set.Ioi M) volume :=
    (integrableOn_calderonKernel_sub_compl_ball hA hM hx).mono_set fun y (hy : M < y) ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt]
      exact (le_abs_self y).trans' hy.le
  have htend_lhs : Tendsto (fun K : ℝ ↦ ∫ y in M..K, f y * deriv A y) atTop
      (𝓝 (∫ y in Set.Ioi M, f y * deriv A y)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi M hint_lhs tendsto_id
  have htend_rhs_int : Tendsto
      (fun K : ℝ ↦ ∫ y in M..K, Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2))
      atTop
      (𝓝 (∫ y in Set.Ioi M, Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi M hint_rhs tendsto_id
  have htend_bdry : Tendsto (fun K : ℝ ↦ f K * (A K - A x) + (Real.pi * (0 - K))⁻¹ * (A 0 - A x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun K : ℝ ↦ (4 * Real.pi⁻¹ * |x| * (L : ℝ) + Real.pi⁻¹ * |A 0 - A x|) * K⁻¹)
      (eventually_atTop.mpr ⟨2 * M, fun K hK ↦ ?_⟩) ?_
    · have hK_pos : 0 < K := by linarith
      have hxK_ge : K / 2 ≤ |x - K| := by
        have : |x| < M / 2 := hx; linarith [abs_lt.mp this, le_abs_self (K - x), abs_sub_comm x K]
      have hfK : |f K| ≤ 2 * Real.pi⁻¹ * |x| / K ^ 2 := by
        dsimp [f]
        have hdiff : (Real.pi * (x - K))⁻¹ - (Real.pi * (0 - K))⁻¹ =
            Real.pi⁻¹ * x / ((x - K) * K) := by
          have hxK0 : x - K ≠ 0 := by
            have : |x| < M / 2 := hx; linarith [abs_lt.mp this]
          field_simp [Real.pi_ne_zero, hxK0, hK_pos.ne']; ring
        have hxK_pos : 0 < |x - K| := lt_of_lt_of_le (half_pos hK_pos) hxK_ge
        rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
          abs_of_pos hK_pos, div_le_div_iff₀ (mul_pos hxK_pos hK_pos) (sq_pos_of_pos hK_pos)]
        calc Real.pi⁻¹ * |x| * K ^ 2 = (2 * Real.pi⁻¹ * |x|) * (K / 2 * K) := by ring
          _ ≤ (2 * Real.pi⁻¹ * |x|) * (|x - K| * K) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hxK_ge hK_pos.le) (by positivity)
      have hAK : |A K - A x| ≤ (L : ℝ) * (2 * K) := by
        have hd := hA.dist_le_mul K x
        rw [Real.dist_eq, Real.dist_eq] at hd
        have : |x| < M / 2 := hx
        have hKx : |K - x| ≤ 2 * K := by
          rw [abs_of_pos (by linarith [abs_lt.mp this])]; linarith [abs_lt.mp this]
        exact hd.trans (mul_le_mul_of_nonneg_left hKx L.coe_nonneg)
      rw [Real.norm_eq_abs]
      calc |f K * (A K - A x) + (Real.pi * (0 - K))⁻¹ * (A 0 - A x)|
          ≤ |f K| * |A K - A x| + |(Real.pi * (0 - K))⁻¹| * |A 0 - A x| := by
            simpa [abs_mul] using
              abs_add_le (f K * (A K - A x)) ((Real.pi * (0 - K))⁻¹ * (A 0 - A x))
        _ ≤ (2 * Real.pi⁻¹ * |x| / K ^ 2) * ((L : ℝ) * (2 * K)) +
              (Real.pi⁻¹ * |A 0 - A x|) * K⁻¹ := by
            refine add_le_add (mul_le_mul hfK hAK (abs_nonneg _) (by positivity)) ?_
            rw [abs_inv, abs_mul, abs_of_pos Real.pi_pos, zero_sub, abs_neg, abs_of_pos hK_pos,
              mul_inv]
            exact le_of_eq (by ring)
        _ = (4 * Real.pi⁻¹ * |x| * (L : ℝ) + Real.pi⁻¹ * |A 0 - A x|) * K⁻¹ := by
            field_simp [hK_pos.ne']; ring
    · simpa using (tendsto_inv_atTop_zero.const_mul
        (4 * Real.pi⁻¹ * |x| * (L : ℝ) + Real.pi⁻¹ * |A 0 - A x|))
  have htend_full : Tendsto (fun K : ℝ ↦ ∫ y in M..K, f y * deriv A y) atTop
      (𝓝 ((∫ y in Set.Ioi M, Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2)) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)))) := by
    simpa only [add_zero] using ((htend_rhs_int.add htend_bdry).sub tendsto_const_nhds).congr'
      (by filter_upwards [eventually_atTop.mpr ⟨M, fun K hK ↦ hK⟩] with K hK
          exact (hibp_K K hK).symm)
  exact tendsto_nhds_unique htend_lhs htend_full

private lemma deriv_comp_neg_all (f : ℝ → ℝ) (u : ℝ) :
    deriv (fun z : ℝ ↦ f (-z)) u = -deriv f (-u) := by
  by_cases hd : DifferentiableAt ℝ f (-u)
  · simpa [Function.comp_def] using (hd.hasDerivAt.comp u (hasDerivAt_neg u)).deriv
  · have hnd : ¬DifferentiableAt ℝ (fun z : ℝ ↦ f (-z)) u := fun h ↦ by
      have h2 : DifferentiableAt ℝ ((fun z : ℝ ↦ f (-z)) ∘ Neg.neg) (-u) :=
        (by simpa using h : DifferentiableAt ℝ (fun z : ℝ ↦ f (-z)) (-(-u))).comp
          (-u) differentiableAt_id.neg
      have heq : (fun z : ℝ ↦ f (-z)) ∘ Neg.neg = f := funext fun z ↦ by simp
      rw [heq] at h2; exact hd h2
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, neg_zero]

/-- Integration by parts on the left tail ray $(-\infty, -M)$ converting the subtracted Hilbert
kernel against $A'$ into the Calderón commutator kernel difference plus the boundary term at
$-M$. -/
theorem integral_hilbertOfDeriv_tail_left_ray {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {M x : ℝ} (hM : 0 < M) (hx : |x| < M / 2) :
    ∫ y in Set.Iio (-M), ((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y =
      (∫ y in Set.Iio (-M),
        Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2)) +
        Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) := by
  let A_neg : ℝ → ℝ := fun z ↦ A (-z)
  have hA_neg : LipschitzWith L A_neg :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      dsimp [A_neg]; simpa [Real.dist_eq] using hA.dist_le_mul (-u) (-v)
  have hray := integral_hilbertOfDeriv_tail_ray hA_neg (x := -x) hM (by rwa [abs_neg])
  have hlhs : ∫ y in Set.Iio (-M), ((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y =
      ∫ u in Set.Ioi M, ((Real.pi * (-x - u))⁻¹ - (Real.pi * (0 - u))⁻¹) * deriv A_neg u := by
    have hcomp := integral_comp_neg_Ioi M
      (fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y)
    rw [← integral_Iic_eq_integral_Iio, ← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp [A_neg]; rw [deriv_comp_neg_all A u]
    have h1 : (Real.pi * (-x - u))⁻¹ = -(Real.pi * (x - -u))⁻¹ := by
      rw [← inv_neg]; congr 1; ring
    have h2 : (Real.pi * (0 - u))⁻¹ = -(Real.pi * (0 - -u))⁻¹ := by
      rw [← inv_neg]; congr 1; ring
    rw [h1, h2]; ring
  have hrhs : ∫ y in Set.Iio (-M),
      Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2) =
      ∫ u in Set.Ioi M,
        Real.pi⁻¹ *
          ((A_neg (-x) - A_neg u) / (-x - u) ^ 2 - (A_neg 0 - A_neg u) / (0 - u) ^ 2) := by
    have hcomp := integral_comp_neg_Ioi M
      (fun y : ℝ ↦ Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2))
    rw [← integral_Iic_eq_integral_Iio, ← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp [A_neg]; simp only [neg_neg, neg_zero]
    have h1 : (x - -u) ^ 2 = (-x - u) ^ 2 := by ring
    have h2 : (0 - -u) ^ 2 = (0 - u) ^ 2 := by ring
    rw [h1, h2]
  rw [hlhs, hray, ← hrhs]
  dsimp [A_neg]; simp only [neg_neg, neg_zero]
  have hxM : x - (-M) ≠ 0 := fun h ↦ by
    have : |x| < M / 2 := hx; linarith [abs_lt.mp this, sub_eq_zero.mp h]
  have hxmM : -x - M ≠ 0 := fun h ↦ by
    have : |x| < M / 2 := hx; linarith [abs_lt.mp this, sub_eq_zero.mp h]
  field_simp [Real.pi_ne_zero, hxM, hxmM, hM.ne']; ring

/-- Almost-everywhere decomposition of the exterior $(B(0, M))^c$ into the union of the open rays
$(-\infty, -M) \cup (M, \infty)$. -/
theorem ae_compl_ball_eq_Iio_union_Ioi (M : ℝ) :
    (Metric.ball (0 : ℝ) M)ᶜ =ᵐ[volume] Set.Iio (-M) ∪ Set.Ioi M := by
  have hdiff : ((Metric.ball (0 : ℝ) M)ᶜ \ (Set.Iio (-M) ∪ Set.Ioi M)) ∪
      ((Set.Iio (-M) ∪ Set.Ioi M) \ (Metric.ball (0 : ℝ) M)ᶜ) ⊆ ({-M, M} : Set ℝ) := by
    intro y hy
    simp only [mem_union, Set.mem_sdiff, mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs,
      not_lt, Set.mem_Iio, Set.mem_Ioi, not_or, not_le, mem_insert_iff, mem_singleton_iff]
      at hy ⊢
    rcases hy with ⟨h1, h2, h3⟩ | ⟨h1 | h1, h2⟩
    · rcases le_abs.mp h1 with hge | hle
      · exact Or.inr (le_antisymm h3 hge)
      · exact Or.inl (by linarith)
    · linarith [neg_le_abs y]
    · linarith [le_abs_self y]
  have hnull : volume ({-M, M} : Set ℝ) = 0 :=
    ((Set.finite_singleton M).insert (-M)).measure_zero volume
  exact ae_eq_set.mpr ⟨measure_mono_null (subset_union_left.trans hdiff) hnull,
    measure_mono_null (subset_union_right.trans hdiff) hnull⟩

/-- Exterior-ball identity equating the complex tail integral of $H(A')$ with the off-support
Calderón commutator difference paired against $(1 - \eta)$ plus explicit boundary terms at
$\pm M$. -/
theorem integral_compl_ball_eq_tail_rays {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {M x : ℝ} (hM : 0 < M) (hx : |x| < M / 2) {η : ℝ → ℝ} (hη_van : ∀ y : ℝ, M ≤ |y| → η y = 0) :
    ∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ) =
      (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        (calderonCommutatorKernel A x y - calderonCommutatorKernel A 0 y) * (1 - (η y : ℂ))) +
      ((Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M)) : ℝ) : ℂ) := by
  have hint_l := integrableOn_hilbertKernel_sub_mul_deriv_real hA hM (hx.trans (half_lt_self hM))
    (s := Set.Iio (-M)) fun y (hy : y < -M) ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt]
      exact (neg_le_abs y).trans' (by linarith)
  have hint_r := integrableOn_hilbertKernel_sub_mul_deriv_real hA hM (hx.trans (half_lt_self hM))
    (s := Set.Ioi M) fun y (hy : M < y) ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt]
      exact (le_abs_self y).trans' hy.le
  have hint_re := integrableOn_calderonKernel_sub_compl_ball hA hM hx
  have hreal_lhs : ∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
      ((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y =
      (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2 - (A 0 - A y) / (0 - y) ^ 2)) +
      (Real.pi⁻¹ * ((A (-M) - A x) / (x - (-M)) - (A (-M) - A 0) / (0 - (-M))) -
        Real.pi⁻¹ * ((A M - A x) / (x - M) - (A M - A 0) / (0 - M))) := by
    have hdisj : Disjoint (Set.Iio (-M)) (Set.Ioi M) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [show _ < _ from h1, show _ < _ from h2]
    have hsplit_r := setIntegral_union hdisj measurableSet_Ioi
      (hint_re.mono_set fun y (hy : y < -M) ↦ by
        rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt]
        exact (neg_le_abs y).trans' (by linarith))
      (hint_re.mono_set fun y (hy : M < y) ↦ by
        rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt]
        exact (le_abs_self y).trans' hy.le)
    rw [setIntegral_congr_set (ae_compl_ball_eq_Iio_union_Ioi M),
      setIntegral_union hdisj measurableSet_Ioi hint_l hint_r,
      integral_hilbertOfDeriv_tail_left_ray hA hM hx,
      integral_hilbertOfDeriv_tail_ray hA hM hx,
      setIntegral_congr_set (ae_compl_ball_eq_Iio_union_Ioi M), hsplit_r]
    ring
  have hint_lhs_c := integrableOn_hilbertKernel_sub_mul_deriv_real hA hM
    (hx.trans (half_lt_self hM)) Subset.rfl
  have hclm := Complex.ofRealCLM.integral_comp_comm hint_lhs_c
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul] at hclm
  rw [hclm, hreal_lhs, Complex.ofReal_add]
  congr 1
  have hclm_re := Complex.ofRealCLM.integral_comp_comm hint_re
  simp only [Complex.ofRealCLM_apply] at hclm_re
  rw [← hclm_re, ← integral_indicator measurableSet_ball.compl,
    ← integral_indicator measurableSet_ball.compl]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ (Metric.ball (0 : ℝ) M)ᶜ
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    have hM_le : M ≤ |y| := by
      simpa [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt] using hy
    rw [hη_van y hM_le, Complex.ofReal_zero, sub_zero, mul_one, calderonCommutatorKernel_apply,
      calderonCommutatorKernel_apply]
    push_cast; ring
  · simp [hy]

/-! ### 2. Interval Integration by Parts for `hilbertSmoothApply` and Smooth Cutoffs -/

/-- Integration by parts on $[-M, M]$ pairing `hilbertSmoothApply ψ` against $A'$ for a
mean-zero test function $\psi \in \mathcal{D}(\top, \mathbb{R})$ supported in $B(0, M/2)$. -/
theorem ibp_hilbertSmoothApply_mul_deriv {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {M : ℝ} (hM : 0 < M) (hmean : ∫ x : ℝ, ψ x = 0)
    (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) (M / 2)) :
    -∫ y in (-M)..M, hilbertSmoothApply ψ y * deriv A y =
      (∫ y in Set.Ioc (-M) M,
        hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ) y * (A y - A 0)) +
      ∫ x : ℝ, (Real.pi⁻¹ *
        ((A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹) -
         (A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹))) * ψ x := by
  let dψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ
  obtain ⟨B_dψ, hB_dψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-M) M) (continuous_hilbertSmoothApply dψ).continuousOn
  have hf_ac : AbsolutelyContinuousOnInterval (hilbertSmoothApply ψ) (-M) M := by
    have hlip : LipschitzOnWith (max B_dψ 0).toNNReal (hilbertSmoothApply ψ) (Set.Icc (-M) M) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (f := hilbertSmoothApply ψ)
        (fun y _ ↦ (hasDerivAt_hilbertSmoothApply ψ y).differentiableAt)
        (fun y hy ↦ ?_) (convex_Icc (-M) M)
      rw [(hasDerivAt_hilbertSmoothApply ψ y).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.coe_toNNReal _ (le_max_right B_dψ 0)]
      exact (hB_dψ y hy).trans (le_max_left B_dψ 0)
    exact (hlip.mono (by rw [Set.uIcc_of_le (by linarith)])).absolutelyContinuousOnInterval
  have hg_ac : AbsolutelyContinuousOnInterval (fun y : ℝ ↦ A y - A 0) (-M) M :=
    ((LipschitzWith.of_dist_le_mul (f := fun y : ℝ ↦ A y - A 0) fun u v ↦ by
      simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using
        hA.dist_le_mul u v).lipschitzOnWith (s := Set.uIcc (-M) M)).absolutelyContinuousOnInterval
  have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul hg_ac
  have hcongr1 : ∫ y in (-M)..M, hilbertSmoothApply ψ y * deriv (fun z : ℝ ↦ A z - A 0) y =
      ∫ y in (-M)..M, hilbertSmoothApply ψ y * deriv A y :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [deriv_sub_const]
  have hcongr2 : ∫ y in (-M)..M, deriv (hilbertSmoothApply ψ) y * (A y - A 0) =
      ∫ y in (-M)..M, hilbertSmoothApply dψ y * (A y - A 0) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [(hasDerivAt_hilbertSmoothApply ψ y).deriv]
  rw [hcongr1, hcongr2] at hibp
  have hnotM : M ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦ by
    have : |M| < M / 2 := by simpa [mem_ball_zero_iff] using hsupp hm
    rw [abs_of_pos hM] at this; linarith
  have hnotmM : -M ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦ by
    have : |-M| < M / 2 := by simpa [mem_ball_zero_iff] using hsupp hm
    rw [abs_neg, abs_of_pos hM] at this; linarith
  have hint_ψ : Integrable (ψ : ℝ → ℝ) volume :=
    ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hint_p : Integrable (fun x : ℝ ↦ ψ x / (M - x)) volume := by
    refine (hint_ψ.norm.mul_const (M / 2)⁻¹).mono' ((ψ.continuous.measurable.div
      (measurable_const.sub measurable_id)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
    · have hx_lt : |x| < M / 2 := by simpa [mem_ball_zero_iff] using hsupp hx
      have hMx : M / 2 ≤ |M - x| := by
        have := abs_sub_abs_le_abs_sub M x; rw [abs_of_pos hM] at this; linarith
      rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hM) hMx) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_m : Integrable (fun x : ℝ ↦ ψ x / (-M - x)) volume := by
    refine (hint_ψ.norm.mul_const (M / 2)⁻¹).mono' ((ψ.continuous.measurable.div
      (measurable_const.sub measurable_id)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
    · have hx_lt : |x| < M / 2 := by simpa [mem_ball_zero_iff] using hsupp hx
      have hmMx : M / 2 ≤ |-M - x| := by
        have := abs_sub_abs_le_abs_sub (-M) x; rw [abs_neg, abs_of_pos hM] at this; linarith
      rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hM) hmMx) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hsub_p : ∫ x : ℝ, ψ x / (M - x) = ∫ x : ℝ, ((M - x)⁻¹ - (M - 0)⁻¹) * ψ x := by
    have h0 : ∫ x : ℝ, (M - 0)⁻¹ * ψ x = 0 := by rw [integral_const_mul, hmean, mul_zero]
    rw [← sub_zero (∫ x : ℝ, ψ x / (M - x))]
    conv_lhs => rw [← h0, ← integral_sub hint_p (hint_ψ.const_mul _)]
    refine integral_congr_ae (.of_forall fun x ↦ by ring)
  have hsub_m : ∫ x : ℝ, ψ x / (-M - x) = ∫ x : ℝ, ((-M - x)⁻¹ - (-M - 0)⁻¹) * ψ x := by
    have h0 : ∫ x : ℝ, (-M - 0)⁻¹ * ψ x = 0 := by rw [integral_const_mul, hmean, mul_zero]
    rw [← sub_zero (∫ x : ℝ, ψ x / (-M - x))]
    conv_lhs => rw [← h0, ← integral_sub hint_m (hint_ψ.const_mul _)]
    refine integral_congr_ae (.of_forall fun x ↦ by ring)
  have hint_p' : Integrable (fun x : ℝ ↦ ((M - x)⁻¹ - (M - 0)⁻¹) * ψ x) volume :=
    (hint_p.sub (hint_ψ.const_mul (M - 0)⁻¹)).congr (.of_forall fun x ↦ by dsimp; ring)
  have hint_m' : Integrable (fun x : ℝ ↦ ((-M - x)⁻¹ - (-M - 0)⁻¹) * ψ x) volume :=
    (hint_m.sub (hint_ψ.const_mul (-M - 0)⁻¹)).congr (.of_forall fun x ↦ by dsimp; ring)
  have hbdry_eq : -(hilbertSmoothApply ψ M * (A M - A 0) -
      hilbertSmoothApply ψ (-M) * (A (-M) - A 0)) =
      ∫ x : ℝ, (Real.pi⁻¹ *
        ((A M - A 0) * ((x - M)⁻¹ - (0 - M)⁻¹) -
         (A (-M) - A 0) * ((x - (-M))⁻¹ - (0 - (-M))⁻¹))) * ψ x := by
    rw [hilbertSmoothApply_eq_integral_of_notMem_tsupport ψ hnotM,
      hilbertSmoothApply_eq_integral_of_notMem_tsupport ψ hnotmM, hsub_p, hsub_m,
      ← integral_const_mul Real.pi⁻¹, ← integral_mul_const (A M - A 0),
      ← integral_const_mul Real.pi⁻¹, ← integral_mul_const (A (-M) - A 0),
      ← integral_sub ((hint_p'.const_mul Real.pi⁻¹).mul_const (A M - A 0))
        ((hint_m'.const_mul Real.pi⁻¹).mul_const (A (-M) - A 0)),
      ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have h1 : (M - x)⁻¹ - (M - 0)⁻¹ = -((x - M)⁻¹ - (0 - M)⁻¹) := by
      rw [← neg_sub x M, inv_neg, ← neg_sub 0 M, inv_neg]; ring
    have h2 : (-M - x)⁻¹ - (-M - 0)⁻¹ = -((x - (-M))⁻¹ - (0 - (-M))⁻¹) := by
      rw [← neg_sub x (-M), inv_neg, ← neg_sub 0 (-M), inv_neg]; ring
    dsimp only; rw [h1, h2]; ring
  rw [hibp, neg_sub, intervalIntegral.integral_of_le (by linarith), sub_eq_add_neg, hbdry_eq,
    add_comm]

/-- Fundamental theorem of calculus identity on $(-M, M]$ relating the cutoff derivative
$\partial_1 \eta$ against $(x - y)^{-1}$ to the integral of $(1 - \eta(y)) (x - y)^{-2}$ plus
endpoint boundary terms at $\pm M$. -/
theorem integral_lineDeriv_div_sub_Ioc {A : ℝ → ℝ} (η : 𝓓((⊤ : Opens ℝ), ℝ))
    {x₀ R M x : ℝ} (hR : 0 < R) (hM : |x₀| + 2 * R < M) (hx : x ∈ Metric.ball x₀ R)
    (hη : ∀ y ∈ Metric.ball x₀ (2 * R), η y = 1)
    (hη_supp : tsupport (η : ℝ → ℝ) ⊆ Metric.ball (0 : ℝ) M) :
    Real.pi⁻¹ * (A x - A 0) * ((x - M)⁻¹ - (x - (-M))⁻¹) +
      (A x - A 0) * hilbertSmoothApply (TestFunction.lineDerivCLM ℝ (1 : ℝ) η) x =
    ∫ y in Set.Ioc (-M) M, Real.pi⁻¹ * ((A x - A 0) / (x - y) ^ 2) * (1 - η y) := by
  classical
  let dη : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) η
  have hM_pos : 0 < M := by linarith [abs_nonneg x₀]
  have hx_lt : |x - x₀| < R := by simpa [Real.dist_eq] using hx
  have hdη_eq : ∀ z : ℝ, dη z = deriv (η : ℝ → ℝ) z := fun z ↦ by
    simpa [dη] using TestFunction.lineDerivOp_one_apply_eq_deriv η z
  have hne_out : ∀ y : ℝ, y ∉ Metric.ball x₀ (2 * R) → x - y ≠ 0 := fun y hy heq ↦ by
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at hy
    have htri : |y - x₀| ≤ |y - x| + |x - x₀| := by
      simpa only [Real.dist_eq] using dist_triangle y x x₀
    rw [abs_sub_comm y x, heq, abs_zero] at htri
    linarith
  have hdη_ball : ∀ y ∈ Metric.ball x₀ (2 * R), dη y = 0 := fun y hy ↦ by
    have hev : (η : ℝ → ℝ) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy) hη
    rw [hdη_eq y, hev.deriv_eq, deriv_const]
  have hx_not_dη : x ∉ tsupport (dη : ℝ → ℝ) := fun hm ↦ by
    have hdisj : Disjoint (Metric.ball x₀ (2 * R)) (Function.support (dη : ℝ → ℝ)) :=
      Set.disjoint_left.mpr fun y hy hne ↦ hne (hdη_ball y hy)
    exact Set.disjoint_left.mp (hdisj.closure_right Metric.isOpen_ball)
      (Metric.ball_subset_ball (by linarith) hx) hm
  have hη_van_M : ∀ y : ℝ, M ≤ |y| → η y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have : |y| < M := by simpa [mem_ball_zero_iff] using hη_supp hm
      linarith
  have hdη_van_M : ∀ y : ℝ, M ≤ |y| → dη y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have : |y| < M := by
        simpa [mem_ball_zero_iff] using hη_supp (lineDeriv_tsupport_subset η hm)
      linarith
  let w : ℝ → ℝ := fun y ↦ if y ∈ Metric.ball x₀ (2 * R) then 0 else (1 - η y) / (x - y)
  have hw_deriv : ∀ y : ℝ, HasDerivAt w (-dη y / (x - y) + (1 - η y) / (x - y) ^ 2) y := fun y ↦ by
    by_cases hy : y ∈ Metric.ball x₀ (2 * R)
    · have hw_ev : w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy) fun _ _ ↦ by
          dsimp [w]; split_ifs; rfl
      rw [hdη_ball y hy, hη y hy, neg_zero, zero_div, sub_self, zero_div, add_zero]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hw_ev
    · have hne : x - y ≠ 0 := hne_out y hy
      have hw_ev : w =ᶠ[𝓝 y] fun z : ℝ ↦ (1 - η z) / (x - z) := by
        have hopen : IsOpen (Metric.closedBall x₀ R)ᶜ := Metric.isClosed_closedBall.isOpen_compl
        have hym : y ∈ (Metric.closedBall x₀ R)ᶜ := by
          rw [Metric.mem_ball, Real.dist_eq, not_lt] at hy
          rw [mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le]; linarith
        refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hym) fun z _ ↦ ?_
        dsimp [w]; split_ifs with hz
        · rw [hη z hz, sub_self, zero_div]
        · rfl
      have hd1 : HasDerivAt (fun z : ℝ ↦ 1 - η z) (-dη y) y := by
        rw [hdη_eq y]
        simpa using ((η.contDiff.differentiable (by simp) y).hasDerivAt).const_sub 1
      have hd2 : HasDerivAt (fun z : ℝ ↦ x - z) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub x
      refine (hd1.div hd2 hne).congr_of_eventuallyEq hw_ev |>.congr_deriv ?_
      field_simp [hne]; ring
  have hcont1 : Continuous fun y : ℝ ↦ -dη y / (x - y) := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ Metric.ball x₀ (2 * R)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ ?_
      simp [hdη_ball z hz]
    · exact (dη.continuous.neg).continuousAt.div (continuousAt_const.sub continuousAt_id)
        (hne_out y hy)
  have hcont2 : Continuous fun y : ℝ ↦ (1 - η y) / (x - y) ^ 2 := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ Metric.ball x₀ (2 * R)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ ?_
      simp [hη z hz]
    · exact (continuousAt_const.sub η.continuous.continuousAt).div
        ((continuousAt_const.sub continuousAt_id).pow 2) (pow_ne_zero 2 (hne_out y hy))
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hw_deriv y) ((hcont1.add hcont2).intervalIntegrable (-M) M)
  have hM_out : M ∉ Metric.ball x₀ (2 * R) := fun hm ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hm
    have := abs_sub_abs_le_abs_sub M x₀; rw [abs_of_pos hM_pos] at this; linarith
  have hmM_out : -M ∉ Metric.ball x₀ (2 * R) := fun hm ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hm
    have := abs_sub_abs_le_abs_sub (-M) x₀; rw [abs_neg, abs_of_pos hM_pos] at this; linarith
  have hwM : w M = (x - M)⁻¹ := by
    dsimp [w]; simp [hM_out, hη_van_M M (le_abs_self M)]
  have hwmM : w (-M) = (x - (-M))⁻¹ := by
    dsimp [w]; simp [hmM_out, hη_van_M (-M) (by rw [abs_neg]; exact le_abs_self M)]
  rw [hwM, hwmM, intervalIntegral.integral_of_le (by linarith)] at hibp
  have hi1 : IntegrableOn (fun y : ℝ ↦ -dη y / (x - y)) (Set.Ioc (-M) M) volume :=
    hcont1.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun y : ℝ ↦ (1 - η y) / (x - y) ^ 2) (Set.Ioc (-M) M) volume :=
    hcont2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [integral_add hi1 hi2] at hibp
  have hdη_full : ∫ y : ℝ, dη y / (x - y) = ∫ y in Set.Ioc (-M) M, dη y / (x - y) := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Ioc (-M) M
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have habs : M ≤ |y| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      dsimp only; rw [hdη_van_M y habs, zero_div]
  have hneg_eq : ∫ y in Set.Ioc (-M) M, -dη y / (x - y) =
      -∫ y in Set.Ioc (-M) M, dη y / (x - y) := by
    rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by ring
  rw [hneg_eq] at hibp
  rw [hilbertSmoothApply_eq_integral_of_notMem_tsupport dη hx_not_dη, hdη_full,
    show ∫ y in Set.Ioc (-M) M, Real.pi⁻¹ * ((A x - A 0) / (x - y) ^ 2) * (1 - η y) =
      (Real.pi⁻¹ * (A x - A 0)) * ∫ y in Set.Ioc (-M) M, (1 - η y) / (x - y) ^ 2 by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by ring]
  linear_combination -(Real.pi⁻¹ * (A x - A 0)) * hibp

end Papers.arxiv_2308_10887

end
