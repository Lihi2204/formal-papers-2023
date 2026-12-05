module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2305_07264.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2305_07264.BubbleModeZeroODE
import Papers.arxiv_2305_07264.PlanarPoissonRegularity
import Papers.arxiv_2305_07264.PolarCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.MetricSpace.Holder

/-!
# Distributional Bubble PDE and Planar Newtonian Potential Holder Estimates

Support estimates for $C^\beta_{\mathrm{loc}}$ convergence of non-quantized rescaled singular
Liouville solutions to the standard bubble $U_\alpha$, proved under standard Lean axioms.

## Main declarations

* `distributional_pde_standardBubble`: distributional Liouville PDE for `standardBubble α` across
  the origin for all `-1 < α`.
* `planarNewtonianKernel_convolution_holder_of_rpow_bound`: uniform $L^\infty$ and $C^\beta$
  regularity together with the distributional Poisson identity for Newtonian potentials of
  compactly supported functions bounded by $M \|y\|^s$ (`-1 < s ≤ 0`).
* `lipschitzOnWith_of_harmonicOnNhd`: interior Lipschitz bound on `closedBall 0 R` for harmonic
  functions bounded on `ball 0 (3 * R)`.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §2: `C^\beta_{loc}` convergence
in `\eqref{euq-v-k}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07264

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Convolution Distributions Gradient NNReal Topology

/-- Distributional Liouville equation for the standard bubble `standardBubble α` on
`openBall 0 R` for every `-1 < α`. -/
theorem distributional_pde_standardBubble {α R : ℝ} (hα : -1 < α)
    (φ : 𝓓(openBall (0 : ℂ) R, ℝ)) :
    ∫ y : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) y * standardBubble α y =
      ∫ y : ℂ, (φ : ℂ → ℝ) y *
        (-(8 * (1 + α) ^ 2 * ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y))) := by
  let U : Opens ℂ := openBall (0 : ℂ) R
  let U₀ : Opens ℂ := ⟨(U : Set ℂ) \ {0}, U.isOpen.sdiff isClosed_singleton⟩
  let F : ℂ → ℝ := fun y ↦ -(8 * (1 + α) ^ 2 * ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y))
  have hu_cont : ContinuousOn (standardBubble α) U := (continuous_standardBubble hα).continuousOn
  have hu_c2 : ContDiffOn ℝ 2 (standardBubble α) U₀ := fun y hy ↦
    ((standardBubble_pde_ne_zero hy.2).1).contDiffWithinAt
  have hF_int : IntegrableOn F (ball 0 R) := by
    have h1 := (integrableOn_singular_liouville_rhs (R := R) (g := fun _ ↦ (1 : ℝ))
      (w := standardBubble α) hα continuousOn_const
      (continuous_standardBubble hα).continuousOn).const_mul (-8 * (1 + α) ^ 2)
    exact IntegrableOn.congr_fun h1 (fun y _ ↦ by simp only [F, mul_one]; ring)
      isOpen_ball.measurableSet
  refine distributional_laplacian_punctured_to_full U hu_cont
    (hF_int.locallyIntegrableOn) (fun ψ ↦ ?_) φ
  rw [integral_laplacian_mul_eq_integral_mul_laplacian U₀ hu_c2 ψ]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ (U₀ : Set ℂ)
  · dsimp only [F]
    linear_combination (ψ : ℂ → ℝ) y * (standardBubble_pde_ne_zero (α := α) hy.2).2
  · simp [ψ.zero_on_compl hy]

private lemma abs_log_sub_log_le_rpow {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    |Real.log a - Real.log b| ≤ δ⁻¹ * |a - b| ^ δ * (a ^ (-δ) + b ^ (-δ)) := by
  wlog hab : a ≤ b generalizing a b
  · have h := this hb ha (not_le.mp hab).le
    rwa [abs_sub_comm (Real.log b), abs_sub_comm b a, add_comm (b ^ (-δ))] at h
  have hu : 0 ≤ (b - a) / a := div_nonneg (sub_nonneg.mpr hab) ha.le
  have hsub_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hba : b / a = 1 + (b - a) / a := by field_simp [ha.ne']; ring
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha hab)), neg_sub,
    ← Real.log_div hb.ne' ha.ne', hba, abs_sub_comm a b, abs_of_nonneg hsub_nn]
  let u : ℝ := (b - a) / a
  have hftc : Real.log (1 + u) = ∫ t in (0 : ℝ)..u, (1 + t)⁻¹ := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := fun t ht ↦ by
      rw [uIcc_of_le hu] at ht
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      exact (hlin.log (by linarith [ht.1])).congr_deriv (by simp)
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (uIcc 0 u) :=
      (continuous_const.add continuous_id).continuousOn.inv₀ fun t ht ↦ by
        rw [uIcc_of_le hu] at ht; dsimp at *; linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      add_zero, Real.log_one, sub_zero]
  have hint1 : IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹) (Ioc 0 u) volume :=
    ((continuous_const.add continuous_id).continuousOn.inv₀ fun t ht ↦ by
      rw [uIcc_of_le hu] at ht; dsimp at *; linarith [ht.1]).intervalIntegrable.1
  have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (δ - 1)) (Ioc 0 u) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u)
      (by linarith : -1 < δ - 1)).1
  have hle_int : ∫ t in (0 : ℝ)..u, (1 + t)⁻¹ ≤ ∫ t in (0 : ℝ)..u, t ^ (δ - 1) := by
    rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hu]
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have h1 : t ^ (1 - δ) ≤ 1 + t := by
      by_cases ht1 : t ≤ 1
      · exact (Real.rpow_le_one ht0.le ht1 (by linarith)).trans (by linarith)
      · exact ((Real.rpow_le_rpow_of_exponent_le (not_le.mp ht1).le (by linarith)).trans_eq
          (Real.rpow_one t)).trans (by linarith)
    rw [show δ - 1 = -(1 - δ) by ring, Real.rpow_neg ht0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht0 _) h1
  have hrpow_val : ∫ t in (0 : ℝ)..u, t ^ (δ - 1) = δ⁻¹ * u ^ δ := by
    rw [integral_rpow (Or.inl (by linarith : -1 < δ - 1)),
      Real.zero_rpow (by linarith : δ - 1 + 1 ≠ 0), sub_zero,
      show δ - 1 + 1 = δ by ring, div_eq_inv_mul]
  have hu_rpow : u ^ δ = (b - a) ^ δ * a ^ (-δ) := by
    dsimp only [u]; rw [div_eq_mul_inv, Real.mul_rpow hsub_nn (inv_nonneg.mpr ha.le),
      Real.inv_rpow ha.le, Real.rpow_neg ha.le]
  calc Real.log (1 + u) ≤ δ⁻¹ * u ^ δ := hftc ▸ hle_int.trans_eq hrpow_val
    _ = δ⁻¹ * (b - a) ^ δ * a ^ (-δ) := by rw [hu_rpow]; ring
    _ ≤ δ⁻¹ * (b - a) ^ δ * (a ^ (-δ) + b ^ (-δ)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb.le _))
          (by positivity)

private lemma abs_log_le_one_add_rpow_neg {t M δ : ℝ} (ht0 : 0 < t) (htM : t ≤ M)
    (hM1 : 1 ≤ M) (hδ0 : 0 < δ) : |Real.log t| ≤ Real.log M + δ⁻¹ * t ^ (-δ) := by
  by_cases ht1 : 1 ≤ t
  · rw [abs_of_nonneg (Real.log_nonneg ht1)]
    exact (Real.log_le_log ht0 htM).trans
      (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hδ0.le) (Real.rpow_nonneg ht0.le _)))
  · have hlt : t < 1 := not_le.mp ht1
    rw [abs_of_neg (Real.log_neg ht0 hlt), ← Real.log_inv]
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr ht0) δ)
    rw [Real.log_rpow (inv_pos.mpr ht0)] at hlog
    have h1 := (mul_le_mul_of_nonneg_left (by linarith : δ * Real.log t⁻¹ ≤ (t⁻¹) ^ δ)
      (inv_nonneg.mpr hδ0.le)).trans_eq (by rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le])
    rw [← mul_assoc, inv_mul_cancel₀ hδ0.ne', one_mul] at h1
    exact h1.trans (le_add_of_nonneg_left (Real.log_nonneg hM1))

private lemma integrableOn_ball_norm_rpow_mul_norm_sub_rpow {s t : ℝ} (_hs : -2 < s) (_ht : -2 < t)
    (hst : -2 < s + t) (hs0 : s ≤ 0) (ht0 : t ≤ 0) {r : ℝ} (_hr : 0 < r) (x : ℂ) :
    IntegrableOn (fun y : ℂ ↦ ‖x - y‖ ^ t * ‖y‖ ^ s) (closedBall 0 r) volume := by
  have hint1 : IntegrableOn (fun y : ℂ ↦ ‖x - y‖ ^ (s + t)) (closedBall 0 r) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume)
      (by rw [Complex.finrank_real_complex]; norm_num; exact hst) x
      (R := ‖x‖ + r + 1)).mono_set fun y hy ↦ by
      rw [mem_ball, dist_eq_norm]
      exact (norm_sub_le y x).trans_lt
        (by linarith [mem_closedBall_zero_iff.mp hy, norm_nonneg x])
  have hint2 : IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ (s + t)) (closedBall 0 r) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume)
      (by rw [Complex.finrank_real_complex]; norm_num; exact hst) (R := r + 1)).mono_set
      (closedBall_subset_ball (by linarith))
  refine (hint1.add hint2).mono'
    (((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const t).mul
      (continuous_norm.measurable.pow_const s)).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))),
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y _ hy0 hyx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hnx : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hnx.le _) (Real.rpow_nonneg hny.le _))]
  by_cases hcmp : ‖x - y‖ ≤ ‖y‖
  · have h1 := Real.rpow_le_rpow_of_nonpos hnx hcmp hs0
    have h2 : ‖x - y‖ ^ t * ‖y‖ ^ s ≤ ‖x - y‖ ^ (s + t) :=
      (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hnx.le _)).trans_eq
        (by rw [← Real.rpow_add hnx]; congr 1; ring)
    exact h2.trans (le_add_of_nonneg_right (Real.rpow_nonneg hny.le _))
  · have h1 := Real.rpow_le_rpow_of_nonpos hny (not_le.mp hcmp).le ht0
    have h2 : ‖x - y‖ ^ t * ‖y‖ ^ s ≤ ‖y‖ ^ (s + t) :=
      (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hny.le _)).trans_eq
        (by rw [← Real.rpow_add hny]; congr 1; ring)
    exact h2.trans (le_add_of_nonneg_left (Real.rpow_nonneg hnx.le _))

private lemma setIntegral_norm_sub_rpow_mul_norm_rpow_le {s t r R : ℝ}
    (hs : -2 < s) (ht : -2 < t) (hst : -2 < s + t) (hs0 : s ≤ 0) (ht0 : t ≤ 0)
    (hr : 0 < r) (hR : 0 < R) {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) R) :
    ∫ y in closedBall (0 : ℂ) r, ‖x - y‖ ^ t * ‖y‖ ^ s ≤
      (∫ w in ball (0 : ℂ) (R + r + 1), ‖w‖ ^ (s + t)) +
      (∫ y in ball (0 : ℂ) (r + 1), ‖y‖ ^ (s + t)) := by
  have hint_x : IntegrableOn (fun y : ℂ ↦ ‖x - y‖ ^ (s + t)) (ball x (R + r + 1)) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume)
      (by rw [Complex.finrank_real_complex]; norm_num; exact hst) x
  have hint_0 : IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ (s + t)) (ball 0 (r + 1)) volume :=
    TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume)
      (by rw [Complex.finrank_real_complex]; norm_num; exact hst)
  have hint_lhs := integrableOn_ball_norm_rpow_mul_norm_sub_rpow hs ht hst hs0 ht0 hr x
  have hsub_x : closedBall (0 : ℂ) r ⊆ ball x (R + r + 1) := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm]
    exact (norm_sub_le y x).trans_lt (by
      linarith [mem_closedBall_zero_iff.mp hy, mem_closedBall_zero_iff.mp hx])
  have hsub_0 : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) (r + 1) :=
    closedBall_subset_ball (by linarith)
  have hle1 : ∫ y in closedBall (0 : ℂ) r, ‖x - y‖ ^ t * ‖y‖ ^ s ≤
      ∫ y in closedBall (0 : ℂ) r, (‖x - y‖ ^ (s + t) + ‖y‖ ^ (s + t)) := by
    refine setIntegral_mono_ae_restrict hint_lhs
      ((hint_x.mono_set hsub_x).add (hint_0.mono_set hsub_0)) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y _ hy0 hyx
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hnx : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
    by_cases hcmp : ‖x - y‖ ≤ ‖y‖
    · exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hnx hcmp hs0)
        (Real.rpow_nonneg hnx.le _)).trans_eq (by rw [← Real.rpow_add hnx]; congr 1; ring)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hny.le _))
    · exact ((mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hny (not_le.mp hcmp).le ht0)
        (Real.rpow_nonneg hny.le _)).trans_eq (by rw [← Real.rpow_add hny]; congr 1; ring)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hnx.le _))
  have hadd : ∫ y in closedBall (0 : ℂ) r, (‖x - y‖ ^ (s + t) + ‖y‖ ^ (s + t)) =
      (∫ y in closedBall (0 : ℂ) r, ‖x - y‖ ^ (s + t)) +
      (∫ y in closedBall (0 : ℂ) r, ‖y‖ ^ (s + t)) :=
    integral_add (hint_x.mono_set hsub_x) (hint_0.mono_set hsub_0)
  have hmx1 : ∫ y in closedBall (0 : ℂ) r, ‖x - y‖ ^ (s + t) ≤
      ∫ w in ball (0 : ℂ) (R + r + 1), ‖w‖ ^ (s + t) := by
    have h1 : ∫ y in closedBall (0 : ℂ) r, ‖x - y‖ ^ (s + t) ≤
        ∫ y in ball x (R + r + 1), ‖x - y‖ ^ (s + t) :=
      setIntegral_mono_set hint_x (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (ae_of_all _ fun _ hx ↦ hsub_x hx)
    have h2 : ∫ y in ball x (R + r + 1), ‖x - y‖ ^ (s + t) =
        ∫ w in ball (0 : ℂ) (R + r + 1), ‖w‖ ^ (s + t) := by
      have hst2 : -(Module.finrank ℝ ℂ : ℝ) < s + t := by
        rw [Complex.finrank_real_complex]; norm_num; exact hst
      rw [TauCeti.integral_norm_sub_rpow_ball hst2 (by positivity) x,
        TauCeti.integral_norm_rpow_ball hst2 (by positivity)]
    exact h1.trans_eq h2
  have hmx2 : ∫ y in closedBall (0 : ℂ) r, ‖y‖ ^ (s + t) ≤
      ∫ y in ball (0 : ℂ) (r + 1), ‖y‖ ^ (s + t) :=
    setIntegral_mono_set hint_0 (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (ae_of_all _ fun _ hx ↦ hsub_0 hx)
  linarith

/-- Uniform `L^∞`, `C^β` Hölder, and distributional Poisson estimates for planar Newtonian
convolution `planarNewtonianKernel ⋆ g` of a function `g` supported in `closedBall 0 r` with
`|g y| ≤ M * ‖y‖ ^ s` (`-1 < s ≤ 0`). -/
theorem planarNewtonianKernel_convolution_holder_of_rpow_bound
    {r R s : ℝ} (hr : 0 < r) (hR : 0 < R) (hs1 : -1 < s) (hs0 : s ≤ 0)
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C_sup > 0, ∃ C_hol > 0, ∀ {M : ℝ}, 0 ≤ M → ∀ {g : ℂ → ℝ},
      AEStronglyMeasurable g volume → Function.support g ⊆ closedBall 0 r →
      (∀ y ∈ closedBall (0 : ℂ) r \ {0}, |g y| ≤ M * ‖y‖ ^ s) →
      Integrable g volume ∧
      (∀ x ∈ closedBall (0 : ℂ) R, |(TauCeti.planarNewtonianKernel ⋆ g) x| ≤ C_sup * M) ∧
      HolderOnWith (C_hol * M).toNNReal β (TauCeti.planarNewtonianKernel ⋆ g) (closedBall 0 R) ∧
      (∀ φ : 𝓓(openBall (0 : ℂ) r, ℝ),
        ∫ z : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) z * (TauCeti.planarNewtonianKernel ⋆ g) z =
          -∫ a : ℂ, (φ : ℂ → ℝ) a * g a) := by
  let δ : ℝ := (1 + s) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hsδ : -2 < s - δ := by dsimp [δ]; linarith
  have hsβ : -2 < s - (β : ℝ) := by
    have : (β : ℝ) < 1 := NNReal.coe_lt_coe.mpr hβ1; linarith
  let B_norm : ℝ := max 1 (R + r)
  have hB1 : 1 ≤ B_norm := le_max_left _ _
  let I_s : ℝ := ∫ y in ball (0 : ℂ) (r + 1), ‖y‖ ^ s
  let I_δ : ℝ := (∫ w in ball (0 : ℂ) (R + r + 1), ‖w‖ ^ (s - δ)) +
    (∫ y in ball (0 : ℂ) (r + 1), ‖y‖ ^ (s - δ))
  let I_β : ℝ := (∫ w in ball (0 : ℂ) (R + r + 1), ‖w‖ ^ (s - (β : ℝ))) +
    (∫ y in ball (0 : ℂ) (r + 1), ‖y‖ ^ (s - (β : ℝ)))
  have hIs0 : 0 ≤ I_s := setIntegral_nonneg measurableSet_ball fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  have hIδ0 : 0 ≤ I_δ := add_nonneg
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hIβ0 : 0 ≤ I_β := add_nonneg
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  let C_sup : ℝ := (2 * Real.pi)⁻¹ * (Real.log B_norm * I_s + δ⁻¹ * I_δ) + 1
  let C_hol : ℝ := (2 * Real.pi * (β : ℝ))⁻¹ * (2 * I_β) + 1
  refine ⟨C_sup, by dsimp [C_sup]; have := Real.log_nonneg hB1; positivity,
    C_hol, by dsimp [C_hol]; positivity, fun {M} hM {g} hg_meas hg_supp hg_bd ↦ ?_⟩
  have hrpow_s_int : IntegrableOn (fun y : ℂ ↦ M * ‖y‖ ^ s) (closedBall 0 r) volume :=
    ((TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume)
      (by rw [Complex.finrank_real_complex]; norm_num; linarith) (R := r + 1)).mono_set
      (closedBall_subset_ball (by linarith))).const_mul M
  have hg_int_cb : IntegrableOn g (closedBall 0 r) volume := by
    refine hrpow_s_int.mono' hg_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ)))] with y hy hy0
    rw [Real.norm_eq_abs]; exact hg_bd y ⟨hy, hy0⟩
  have hg_int : Integrable g volume :=
    (integrableOn_iff_integrable_of_support_subset hg_supp).mp hg_int_cb
  have hconv_int : ∀ x ∈ closedBall (0 : ℂ) R,
      Integrable (fun y : ℂ ↦ TauCeti.planarNewtonianKernel (x - y) * g y) volume := by
    intro x hx
    rw [← integrableOn_iff_integrable_of_support_subset
      (fun y hy ↦ hg_supp (right_ne_zero_of_mul hy))]
    have hK_meas0 : Measurable TauCeti.planarNewtonianKernel := by
      rw [show TauCeti.planarNewtonianKernel = fun z : ℂ ↦ -(2 * Real.pi)⁻¹ * Real.log ‖z‖ from
        funext TauCeti.planarNewtonianKernel_def]
      exact (Real.measurable_log.comp continuous_norm.measurable).const_mul _
    have hdom_int : IntegrableOn (fun y : ℂ ↦ (2 * Real.pi)⁻¹ * (Real.log B_norm * (M * ‖y‖ ^ s) +
        δ⁻¹ * M * (‖x - y‖ ^ (-δ) * ‖y‖ ^ s))) (closedBall 0 r) volume :=
      ((hrpow_s_int.const_mul _).add ((integrableOn_ball_norm_rpow_mul_norm_sub_rpow
        (by linarith : -2 < s) (by dsimp [δ]; linarith : -2 < -δ) hsδ hs0 (by linarith)
        hr x).const_mul _)).const_mul _
    refine hdom_int.mono'
      (((hK_meas0.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hg_meas).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy hy0 hyx
    have hnx : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
    have hnx_le : ‖x - y‖ ≤ B_norm := (norm_sub_le x y).trans ((add_le_add
      (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)).trans (le_max_right _ _))
    have hk := abs_log_le_one_add_rpow_neg hnx hnx_le hB1 hδ0
    rw [norm_mul, TauCeti.planarNewtonianKernel_def, Real.norm_eq_abs, Real.norm_eq_abs, neg_mul,
      abs_neg, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos), mul_assoc]
    have hg_le := hg_bd y ⟨hy, hy0⟩
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hk hg_le (abs_nonneg _)
      (by have := Real.log_nonneg hB1; positivity))
      (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by ring)
  have hconv_eq : ∀ x ∈ closedBall (0 : ℂ) R,
      (TauCeti.planarNewtonianKernel ⋆ g) x =
        ∫ y in closedBall (0 : ℂ) r, TauCeti.planarNewtonianKernel (x - y) * g y := fun x _ ↦ by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun y ↦ TauCeti.planarNewtonianKernel y * g (x - y)) volume x]
    have hcongr : ∀ y, TauCeti.planarNewtonianKernel (x - y) * g (x - (x - y)) =
        TauCeti.planarNewtonianKernel (x - y) * g y := fun y ↦ by simp
    simp_rw [hcongr]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [Function.notMem_support.mp fun h ↦ hy (hg_supp h)]).symm
  have hsup_bd : ∀ x ∈ closedBall (0 : ℂ) R,
      |(TauCeti.planarNewtonianKernel ⋆ g) x| ≤ C_sup * M := fun x hx ↦ by
    rw [hconv_eq x hx, ← Real.norm_eq_abs]
    have h_s : IntegrableOn (fun y : ℂ ↦ ‖y‖ ^ s) (closedBall 0 r) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume)
        (by rw [Complex.finrank_real_complex]; norm_num; linarith) (R := r + 1)).mono_set
        (closedBall_subset_ball (by linarith))
    have h_xδ := integrableOn_ball_norm_rpow_mul_norm_sub_rpow (by linarith : -2 < s)
      (by dsimp [δ]; linarith : -2 < -δ) hsδ hs0 (by linarith) hr x
    let dom : ℂ → ℝ := fun y ↦ (2 * Real.pi)⁻¹ * (Real.log B_norm * (M * ‖y‖ ^ s) +
      δ⁻¹ * M * (‖x - y‖ ^ (-δ) * ‖y‖ ^ s))
    have hdom_int : IntegrableOn dom (closedBall 0 r) volume :=
      (((h_s.const_mul (Real.log B_norm * M)).add (h_xδ.const_mul (δ⁻¹ * M))).const_mul
        (2 * Real.pi)⁻¹).congr (ae_of_all _ fun y ↦ by
        dsimp only [dom]; simp only [Pi.add_apply]; ring)
    refine (norm_integral_le_of_norm_le hdom_int ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy hy0 hyx
      have hnx : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
      have hnx_le : ‖x - y‖ ≤ B_norm := (norm_sub_le x y).trans ((add_le_add
        (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)).trans (le_max_right _ _))
      rw [norm_mul, TauCeti.planarNewtonianKernel_def, Real.norm_eq_abs, Real.norm_eq_abs, neg_mul,
        abs_neg, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_log_le_one_add_rpow_neg hnx hnx_le hB1 hδ0)
        (hg_bd y ⟨hy, hy0⟩) (abs_nonneg _) (by have := Real.log_nonneg hB1; positivity))
        (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by dsimp [dom]; ring)
    · have hsub_r : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) (r + 1) :=
        closedBall_subset_ball (lt_add_one r)
      have hint_s_le : ∫ y in closedBall (0 : ℂ) r, ‖y‖ ^ s ≤ I_s :=
        setIntegral_mono_set (TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume)
          (by rw [Complex.finrank_real_complex]; norm_num; linarith) (R := r + 1))
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (ae_of_all _ fun _ hx ↦ hsub_r hx)
      have hint_xδ_le := setIntegral_norm_sub_rpow_mul_norm_rpow_le (by linarith : -2 < s)
        (by dsimp [δ]; linarith : -2 < -δ) hsδ hs0 (by linarith) hr hR hx
      have heq : ∫ y in closedBall (0 : ℂ) r, dom y =
          (2 * Real.pi)⁻¹ * (Real.log B_norm * M * (∫ y in closedBall (0 : ℂ) r, ‖y‖ ^ s) +
          δ⁻¹ * M * (∫ y in closedBall (0 : ℂ) r, ‖x - y‖ ^ (-δ) * ‖y‖ ^ s)) := by
        dsimp only [dom]
        rw [integral_const_mul]
        simp_rw [← mul_assoc (Real.log B_norm) M]
        rw [integral_add (h_s.const_mul (Real.log B_norm * M)) (h_xδ.const_mul (δ⁻¹ * M)),
          integral_const_mul, integral_const_mul]
      rw [heq]
      have hbd1 : Real.log B_norm * M * (∫ y in closedBall (0 : ℂ) r, ‖y‖ ^ s) ≤
          Real.log B_norm * M * I_s :=
        mul_le_mul_of_nonneg_left hint_s_le (mul_nonneg (Real.log_nonneg hB1) hM)
      have hbd2 : δ⁻¹ * M * (∫ y in closedBall (0 : ℂ) r, ‖x - y‖ ^ (-δ) * ‖y‖ ^ s) ≤
          δ⁻¹ * M * I_δ := mul_le_mul_of_nonneg_left hint_xδ_le (by positivity)
      calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (Real.log B_norm * M * I_s + δ⁻¹ * M * I_δ) :=
            mul_le_mul_of_nonneg_left (add_le_add hbd1 hbd2) (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = ((2 * Real.pi)⁻¹ * (Real.log B_norm * I_s + δ⁻¹ * I_δ)) * M := by ring
        _ ≤ C_sup * M := mul_le_mul_of_nonneg_right (by dsimp [C_sup]; linarith) hM
  have hhol : HolderOnWith (C_hol * M).toNNReal β
      (TauCeti.planarNewtonianKernel ⋆ g) (closedBall 0 R) := by
    refine HolderOnWith.of_dist_le fun x hx z hz ↦ ?_
    rw [Real.dist_eq, hconv_eq x hx, hconv_eq z hz,
      ← integral_sub (hconv_int x hx).integrableOn (hconv_int z hz).integrableOn,
      ← Real.norm_eq_abs]
    have h_xβ := integrableOn_ball_norm_rpow_mul_norm_sub_rpow (by linarith : -2 < s)
      (by have : (β : ℝ) < 1 := hβ1; linarith : -2 < -(β : ℝ)) hsβ hs0
      (neg_nonpos.mpr β.coe_nonneg) hr x
    have h_zβ := integrableOn_ball_norm_rpow_mul_norm_sub_rpow (by linarith : -2 < s)
      (by have : (β : ℝ) < 1 := hβ1; linarith : -2 < -(β : ℝ)) hsβ hs0
      (neg_nonpos.mpr β.coe_nonneg) hr z
    let c₀ : ℝ := (2 * Real.pi * (β : ℝ))⁻¹ * dist x z ^ (β : ℝ) * M
    have hc₀_nn : 0 ≤ c₀ := by have : (0 : ℝ) < β := hβ0; positivity
    let dom : ℂ → ℝ := fun y ↦ c₀ * (‖x - y‖ ^ (-(β : ℝ)) * ‖y‖ ^ s +
      ‖z - y‖ ^ (-(β : ℝ)) * ‖y‖ ^ s)
    have hdom_int : IntegrableOn dom (closedBall 0 r) volume := (h_xβ.add h_zβ).const_mul c₀
    refine (norm_integral_le_of_norm_le hdom_int ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x)),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton z))] with y hy hy0 hyx hyz
      have hnx : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
      have hnz : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyz))
      have hdiff_le : |‖x - y‖ - ‖z - y‖| ≤ dist x z := by
        simpa [sub_sub_sub_cancel_right, dist_eq_norm] using abs_norm_sub_norm_le (x - y) (z - y)
      have hk := abs_log_sub_log_le_rpow hnx hnz hβ0 hβ1.le
      have hpow_le : |‖x - y‖ - ‖z - y‖| ^ (β : ℝ) ≤ dist x z ^ (β : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hdiff_le β.coe_nonneg
      rw [← sub_mul, norm_mul, TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def,
        Real.norm_eq_abs, Real.norm_eq_abs,
        show -(2 * Real.pi)⁻¹ * Real.log ‖x - y‖ - -(2 * Real.pi)⁻¹ * Real.log ‖z - y‖ =
          -((2 * Real.pi)⁻¹ * (Real.log ‖x - y‖ - Real.log ‖z - y‖)) by ring,
        abs_neg, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
      have hK_le : (2 * Real.pi)⁻¹ * |Real.log ‖x - y‖ - Real.log ‖z - y‖| ≤
          (2 * Real.pi * (β : ℝ))⁻¹ * dist x z ^ (β : ℝ) *
            (‖x - y‖ ^ (-(β : ℝ)) + ‖z - y‖ ^ (-(β : ℝ))) := by
        calc (2 * Real.pi)⁻¹ * |Real.log ‖x - y‖ - Real.log ‖z - y‖|
            ≤ (2 * Real.pi)⁻¹ * ((β : ℝ)⁻¹ * |‖x - y‖ - ‖z - y‖| ^ (β : ℝ) *
                (‖x - y‖ ^ (-(β : ℝ)) + ‖z - y‖ ^ (-(β : ℝ)))) :=
              mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr Real.two_pi_pos.le)
          _ ≤ (2 * Real.pi)⁻¹ * ((β : ℝ)⁻¹ * dist x z ^ (β : ℝ) *
                (‖x - y‖ ^ (-(β : ℝ)) + ‖z - y‖ ^ (-(β : ℝ)))) := by
              gcongr
          _ = _ := by rw [mul_inv]; ring
      exact (mul_le_mul hK_le (hg_bd y ⟨hy, hy0⟩) (abs_nonneg _) (by
        have := Real.rpow_nonneg hnx.le (-(β : ℝ))
        have := Real.rpow_nonneg hnz.le (-(β : ℝ)); positivity)).trans_eq
        (by dsimp [dom, c₀]; ring)
    · have hle_x := setIntegral_norm_sub_rpow_mul_norm_rpow_le (by linarith : -2 < s)
        (by have : (β : ℝ) < 1 := hβ1; linarith : -2 < -(β : ℝ)) hsβ hs0
        (neg_nonpos.mpr β.coe_nonneg) hr hR hx
      have hle_z := setIntegral_norm_sub_rpow_mul_norm_rpow_le (by linarith : -2 < s)
        (by have : (β : ℝ) < 1 := hβ1; linarith : -2 < -(β : ℝ)) hsβ hs0
        (neg_nonpos.mpr β.coe_nonneg) hr hR hz
      have heq : ∫ y in closedBall (0 : ℂ) r, dom y =
          c₀ * ((∫ y in closedBall (0 : ℂ) r, ‖x - y‖ ^ (-(β : ℝ)) * ‖y‖ ^ s) +
          (∫ y in closedBall (0 : ℂ) r, ‖z - y‖ ^ (-(β : ℝ)) * ‖y‖ ^ s)) := by
        dsimp only [dom]; rw [integral_const_mul, integral_add h_xβ h_zβ]
      have hIβ_eq : I_β = (∫ w in ball (0 : ℂ) (R + r + 1), ‖w‖ ^ (s + -(β : ℝ))) +
          ∫ y in ball (0 : ℂ) (r + 1), ‖y‖ ^ (s + -(β : ℝ)) := by
        simp_rw [← sub_eq_add_neg]; rfl
      rw [heq]
      calc c₀ * _ ≤ c₀ * (2 * I_β) := mul_le_mul_of_nonneg_left (by rw [hIβ_eq]; linarith) hc₀_nn
        _ = ((2 * Real.pi * (β : ℝ))⁻¹ * (2 * I_β)) * M * dist x z ^ (β : ℝ) := by
            dsimp [c₀]; ring
        _ ≤ C_hol * M * dist x z ^ (β : ℝ) := by
            gcongr; dsimp [C_hol]; linarith
        _ ≤ ((C_hol * M).toNNReal : ℝ) * dist x z ^ (β : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (Real.rpow_nonneg dist_nonneg _)
  refine ⟨hg_int, hsup_bd, hhol, fun φ ↦ ?_⟩
  let K_tr : ℂ → ℝ := (closedBall (0 : ℂ) (2 * r)).indicator TauCeti.planarNewtonianKernel
  have hK_int : Integrable K_tr volume :=
    (TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) (2 * r))).integrable_indicator measurableSet_closedBall
  have hK_meas0 : Measurable TauCeti.planarNewtonianKernel := by
    rw [show TauCeti.planarNewtonianKernel = fun z : ℂ ↦ -(2 * Real.pi)⁻¹ * Real.log ‖z‖ from
      funext TauCeti.planarNewtonianKernel_def]
    exact (Real.measurable_log.comp continuous_norm.measurable).const_mul _
  have hK_meas : Measurable K_tr := hK_meas0.indicator measurableSet_closedBall
  have hφ2 : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hsupp_φΔ : tsupport (Laplacian.laplacian (φ : ℂ → ℝ)) ⊆ closedBall (0 : ℂ) r :=
    (TauCeti.tsupport_laplacian_subset _).trans (φ.tsupport_subset.trans ball_subset_closedBall)
  obtain ⟨M_φ, hMφ⟩ := φ.hasCompactSupport.laplacian.isCompact.exists_bound_of_continuousOn
    hφ2.continuous_laplacian.continuousOn
  have hMφ_bd : ∀ z : ℂ, |Laplacian.laplacian (φ : ℂ → ℝ) z| ≤ max M_φ 0 := fun z ↦ by
    by_cases hz : z ∈ tsupport (Laplacian.laplacian (φ : ℂ → ℝ))
    · exact (hMφ z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact le_max_right _ _
  let H : ℂ → ℂ → ℝ := fun z a ↦ Laplacian.laplacian (φ : ℂ → ℝ) z * K_tr (z - a) * g a
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ Laplacian.laplacian (φ : ℂ → ℝ) p.1)
        (volume.prod volume) :=
      hφ2.continuous_laplacian.measurable.aestronglyMeasurable.comp_fst
    have h2 : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ K_tr (p.1 - p.2)) (volume.prod volume) :=
      (hK_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    exact (h1.mul h2).mul hg_meas.comp_snd
  have hHa : ∀ a : ℂ, Integrable (fun z : ℂ ↦ H z a) volume := fun a ↦ by
    refine ((hK_int.comp_sub_right a).norm.const_mul (max M_φ 0 * |g a|)).mono'
      (((hφ2.continuous_laplacian.measurable.aestronglyMeasurable).mul
        (hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume a).quasiMeasurePreserving)).mul_const (g a))
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [H]; rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |Laplacian.laplacian (φ : ℂ → ℝ) z| * ‖K_tr (z - a)‖ * |g a|
        ≤ max M_φ 0 * ‖K_tr (z - a)‖ * |g a| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hMφ_bd z) (norm_nonneg _))
            (abs_nonneg _)
      _ = max M_φ 0 * |g a| * ‖K_tr (z - a)‖ := by ring
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨ae_of_all _ hHa, ?_⟩
    · have hker_sm : StronglyMeasurable
          (fun p : ℂ × ℂ ↦ ‖Laplacian.laplacian (φ : ℂ → ℝ) p.1 * K_tr (p.1 - p.2)‖) :=
        (((hφ2.continuous_laplacian.measurable.comp measurable_fst).mul
          (hK_meas.comp (measurable_fst.sub measurable_snd))).norm).stronglyMeasurable
      have hint_a_meas : AEStronglyMeasurable
          (fun a : ℂ ↦ ∫ z : ℂ, ‖H z a‖) volume := by
        have heq : (fun a : ℂ ↦ ∫ z : ℂ, ‖H z a‖) =
            fun a ↦ (∫ z : ℂ, ‖Laplacian.laplacian (φ : ℂ → ℝ) z * K_tr (z - a)‖) * ‖g a‖ :=
          funext fun a ↦ by
            simp only [H, norm_mul, integral_mul_const]
        rw [heq]
        exact (hker_sm.integral_prod_left'.aestronglyMeasurable).mul hg_meas.norm
      refine (hg_int.norm.const_mul (max M_φ 0 * ∫ w : ℂ, ‖K_tr w‖)).mono' hint_a_meas
        (ae_of_all _ fun a ↦ ?_)
      dsimp only [Function.uncurry, H]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hK_a : Integrable (fun z : ℂ ↦ max M_φ 0 * |g a| * ‖K_tr (z - a)‖) volume :=
        (hK_int.comp_sub_right a).norm.const_mul _
      calc ∫ z : ℂ, ‖Laplacian.laplacian (φ : ℂ → ℝ) z * K_tr (z - a) * g a‖
          ≤ ∫ z : ℂ, max M_φ 0 * |g a| * ‖K_tr (z - a)‖ :=
            integral_mono (hHa a).norm hK_a fun z ↦ by
              rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
              exact (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hMφ_bd z) (abs_nonneg _)) (abs_nonneg _)).trans_eq
                (by ring)
        _ = (max M_φ 0 * ∫ w : ℂ, ‖K_tr w‖) * ‖g a‖ := by
            rw [integral_const_mul,
              integral_sub_right_eq_self (μ := volume) (fun w : ℂ ↦ ‖K_tr w‖) a]
            simp only [Real.norm_eq_abs]; ring
  have hcongr_z : ∀ z : ℂ,
      Laplacian.laplacian (φ : ℂ → ℝ) z * (TauCeti.planarNewtonianKernel ⋆ g) z =
        ∫ a : ℂ, H z a := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) r
    · rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub_left_eq_self
        (fun y ↦ TauCeti.planarNewtonianKernel y * g (z - y)) volume z]
      have heq1 : (fun y : ℂ ↦ TauCeti.planarNewtonianKernel (z - y) * g (z - (z - y))) =
          fun y ↦ K_tr (z - y) * g y := funext fun y ↦ by
        simp only [sub_sub_cancel]
        by_cases hy : y ∈ closedBall (0 : ℂ) r
        · have hzy : z - y ∈ closedBall (0 : ℂ) (2 * r) := by
            rw [mem_closedBall_zero_iff]
            exact (norm_sub_le z y).trans (by
              linarith [mem_closedBall_zero_iff.mp hz, mem_closedBall_zero_iff.mp hy])
          simp [K_tr, Set.indicator_of_mem hzy]
        · simp [Function.notMem_support.mp fun h ↦ hy (hg_supp h)]
      rw [heq1, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun a ↦ by dsimp [H]; ring)
    · have hΔ0 : Laplacian.laplacian (φ : ℂ → ℝ) z = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hz (hsupp_φΔ h)
      simp [H, hΔ0]
  have hcongr_a : ∀ a : ℂ, (∫ z : ℂ, H z a) = -((φ : ℂ → ℝ) a * g a) := fun a ↦ by
    by_cases ha : a ∈ closedBall (0 : ℂ) r
    · have heq : (fun z : ℂ ↦ H z a) =
          fun z ↦ (Laplacian.laplacian (φ : ℂ → ℝ) z *
            TauCeti.planarNewtonianKernel (z - a)) * g a := funext fun z ↦ by
        dsimp only [H]
        by_cases hz : z ∈ closedBall (0 : ℂ) r
        · have hza : z - a ∈ closedBall (0 : ℂ) (2 * r) := by
            rw [mem_closedBall_zero_iff]
            exact (norm_sub_le z a).trans (by
              linarith [mem_closedBall_zero_iff.mp hz, mem_closedBall_zero_iff.mp ha])
          simp [K_tr, Set.indicator_of_mem hza]
        · have hΔ0 : Laplacian.laplacian (φ : ℂ → ℝ) z = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hz (hsupp_φΔ h)
          simp [hΔ0]
      rw [heq, integral_mul_const, TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hφ2
        φ.hasCompactSupport a]
      ring
    · have hg0 : g a = 0 := Function.notMem_support.mp fun h ↦ ha (hg_supp h)
      simp [H, hg0]
  calc ∫ z : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) z * (TauCeti.planarNewtonianKernel ⋆ g) z
      = ∫ z : ℂ, ∫ a : ℂ, H z a := integral_congr_ae (ae_of_all _ hcongr_z)
    _ = ∫ a : ℂ, ∫ z : ℂ, H z a := integral_integral_swap hH_int
    _ = ∫ a : ℂ, -((φ : ℂ → ℝ) a * g a) := integral_congr_ae (ae_of_all _ hcongr_a)
    _ = -∫ a : ℂ, (φ : ℂ → ℝ) a * g a := integral_neg _

/-- Interior Lipschitz bound on `closedBall 0 R` for a harmonic function bounded by `M` on
`ball 0 (3 * R)`. -/
theorem lipschitzOnWith_of_harmonicOnNhd {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) {H : ℂ → ℝ}
    (hH_harm : HarmonicOnNhd H (ball 0 (3 * R))) (hH_bd : ∀ x ∈ ball (0 : ℂ) (3 * R), |H x| ≤ M) :
    LipschitzOnWith ((2 / R * M).toNNReal) H (closedBall 0 R) := by
  refine (convex_closedBall (0 : ℂ) R).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ ((hH_harm x (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt
      (by linarith)))).1.differentiableAt (by norm_num)))
    (fun x hx ↦ ?_)
  let h : ℂ → ℝ := fun z ↦ H (x + R • z)
  have hmaps : MapsTo (fun z : ℂ ↦ x + R • z) (closedBall 0 1) (ball 0 (3 * R)) := fun z hz ↦ by
    rw [mem_ball, dist_zero_right]
    calc ‖x + R • z‖ ≤ ‖x‖ + ‖R • z‖ := norm_add_le _ _
      _ = ‖x‖ + R * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
      _ ≤ R + R * 1 := add_le_add (mem_closedBall_zero_iff.mp hx)
          (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hR.le)
      _ < 3 * R := by linarith
  have haff_c : Continuous (fun w : ℂ ↦ x + R • w) := continuous_const.add (continuous_const_smul R)
  have hh_harm : HarmonicOnNhd h (ball 0 1) := fun z hz ↦ by
    have hmap : x + R • z ∈ ball (0 : ℂ) (3 * R) := hmaps (ball_subset_closedBall hz)
    have hlin : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ x + R • w) z :=
      contDiffAt_const.add (contDiffAt_id.const_smul R)
    have hh_c2 : ContDiffAt ℝ 2 h z := ((hH_harm _ hmap).1).comp z (hlin.of_le le_top)
    have hlap_ev : ∀ᶠ w in 𝓝 z, Laplacian.laplacian h w = 0 := by
      filter_upwards [haff_c.continuousAt.tendsto.eventually (hH_harm _ hmap).2] with w hw
      simp only [Pi.zero_apply] at hw
      have hlap_scale : Laplacian.laplacian h w =
          R ^ 2 * Laplacian.laplacian H (x + R • w) := by
        have hcomp := congr_fun (TauCeti.laplacian_comp_smul_right R (fun y ↦ H (y + x))) w
        rw [smul_eq_mul] at hcomp
        have heq : h = fun u : ℂ ↦ (fun y : ℂ ↦ H (y + x)) (R • u) := funext fun u ↦ by
          dsimp only [h]; rw [add_comm]
        have hadd : Laplacian.laplacian (fun y : ℂ ↦ H (y + x)) (R • w) =
            Laplacian.laplacian H (x + R • w) := by
          simpa only [add_comm] using congr_fun (TauCeti.laplacian_comp_add_right H x) (R • w)
        rw [heq, hcomp, hadd]
      rw [hlap_scale, hw, mul_zero]
    exact ⟨hh_c2, hlap_ev⟩
  have hh_cont : ContinuousOn h (closedBall 0 1) := fun z hz ↦
    (ContinuousAt.comp (g := H) (f := fun w : ℂ ↦ x + R • w) (x := z)
      (hH_harm _ (hmaps hz)).1.continuousAt haff_c.continuousAt).continuousWithinAt
  have hgrad := norm_gradient_zero_le_of_harmonicOnNhd hh_harm hh_cont hM
    fun z hz ↦ hH_bd _ (hmaps (sphere_subset_closedBall hz))
  have hfd_h : fderiv ℝ h 0 = R • fderiv ℝ H x := by
    have hH_at :=
      (hH_harm x (by simpa using hmaps (mem_closedBall_self zero_le_one))).1.differentiableAt
        (by norm_num)
    have hL : HasFDerivAt (fun z : ℂ ↦ x + R • z) (R • ContinuousLinearMap.id ℝ ℂ) 0 :=
      ((hasFDerivAt_id (0 : ℂ)).const_smul R).const_add x
    have hc := (by simpa using hH_at.hasFDerivAt :
      HasFDerivAt H (fderiv ℝ H x) (x + R • (0 : ℂ))).comp 0 hL
    change fderiv ℝ (H ∘ fun z : ℂ ↦ x + R • z) 0 = R • fderiv ℝ H x
    rw [hc.fderiv]; ext v; simp
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd_h, norm_smul, Real.norm_of_nonneg hR.le] at hgrad
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact ((mul_le_mul_of_nonneg_left hgrad (inv_nonneg.mpr hR.le)).trans_eq' (by
    rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul])).trans (by
    rw [show R⁻¹ * (2 * M) = 2 / R * M by ring]; exact Real.le_coe_toNNReal _)

end Papers.arxiv_2305_07264
