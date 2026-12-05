module

/- Source paper attribution (adapted work):
Title: Analysis Accelerated Mirror Descent via High-resolution ODEs
Authors: Ya-xiang Yuan and Yi Zhang
Source: arXiv:2308.03242 (v1), https://arxiv.org/abs/2308.03242
Copyright: Copyright (c) 2023 Ya-xiang Yuan and Yi Zhang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2308_03242.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Continuous-Time and Discrete-Time Mirror Descent Convergence

This module formalizes Section 2 and Appendix A.1 of Ya-xiang Yuan and Yi Zhang, *Analysis
Accelerated Mirror Descent via High-resolution ODEs* (`arXiv:2308.03242v1`), establishing
conjugate Bregman divergence symmetry, the continuous-time Lyapunov dissipation bound and
$O(1/t)$ / $o(1/t^2)$ convergence rates for mirror flow, the discrete-time Lyapunov difference
bound and $O(1/(ks))$ / $o(1/k^2)$ convergence rates for mirror descent, and an explicit
counterexample showing that the $O(1/(ks))$ function-value bound requires $s \le 1/L$ rather than
the wider step-size range $s < 2/L$.

## Main declarations

- Conjugate Bregman divergence identities: `bregmanDivergence_conjugateReal_eq`,
  `bregmanDivergence_constrainedConjugateReal_eq`.
- Continuous-time mirror flow analysis: `mirrorFlowLyapunov_deriv_le`,
  `mirrorFlow_sub_le_dual`, `mirrorFlow_tendsto_deriv_norm_sq`, `mirrorFlow_sub_le`.
- Discrete-time mirror descent analysis and step-size sharpness:
  `mirrorSeqLyapunov_sub_le`, `mirrorSeq_sub_le`, `mirrorSeq_min_step_norm_sq_isLittleO`,
  `mirrorSeq_sub_le_counterexample_of_gt_inv_L`.

## Source correspondence

Anchored to `mirror.tex` (`arXiv:2308.03242v1`):

- Section 2, Lemma 1: `bregmanDivergence_conjugateReal_eq`,
  `bregmanDivergence_constrainedConjugateReal_eq`.
- Section 2, Theorem 1: `mirrorFlowLyapunov_deriv_le`.
- Section 2, Corollary 1: `mirrorFlow_sub_le_dual`,
  `mirrorFlow_tendsto_deriv_norm_sq`.
- Section 2, Corollary 2: `mirrorFlow_sub_le`.
- Section 2 & Appendix A.1, Theorem 2:
  `mirrorSeqLyapunov_sub_le`, `mirrorSeq_sub_le`, `mirrorSeq_min_step_norm_sq_isLittleO`,
  `mirrorSeq_sub_le_counterexample_of_gt_inv_L`.

## Formalization Notes

- In Theorem 2, the $O(1/(k \sigma s))$ function-value bound is stated for
  all $s \in [0, 2/L)$, whereas Step 2 of Appendix A.1 uses $s \in [0, 1/L]$
  so that the one-step Lyapunov coefficient $-k - \frac{1}{2} + \frac{(k+1)Ls}{2}$ is nonpositive
  at $k = 0$. `mirrorSeq_sub_le` formalizes the bound for $0 < s \le 1/L$,
  `mirrorSeq_min_step_norm_sq_isLittleO` establishes $\min_{0 \le i \le k} \|x_{i+1}-x_i\|^2 =
  o(1/k^2)$ across the full range $0 < s < 2/L$, and
  `mirrorSeq_sub_le_counterexample_of_gt_inv_L` exhibits an explicit scalar quadratic trajectory
  with $s = 19/10 \in (1/L, 2/L)$ violating the $O(1/(k \sigma s))$ bound at $k = 1$.
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2308_03242

section HilbertMirrorDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_eq_innerSL (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma strongMono_gradient_of_strongConvexOn {σ : ℝ} {φ : H → ℝ}
    (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ) (x y : H) :
    σ * ‖x - y‖ ^ 2 ≤ ⟪gradient φ x - gradient φ y, x - y⟫_ℝ := by
  have hfdx : HasFDerivAt φ (innerSL ℝ (gradient φ x)) x :=
    toDual_eq_innerSL (gradient φ x) ▸ hasGradientAt_iff_hasFDerivAt.mp (hdiff x).hasGradientAt
  have hfdy : HasFDerivAt φ (innerSL ℝ (gradient φ y)) y :=
    toDual_eq_innerSL (gradient φ y) ▸ hasGradientAt_iff_hasFDerivAt.mp (hdiff y).hasGradientAt
  have h1 := hstr.add_inner_add_half_le_of_hasFDerivAt hfdx y
  have h2 := hstr.add_inner_add_half_le_of_hasFDerivAt hfdy x
  have hyx : y - x = -(x - y) := by abel
  rw [hyx, inner_neg_right, norm_neg] at h1
  rw [inner_sub_left]
  linarith

private lemma fderiv_gradient_strongMono {σ : ℝ} {φ : H → ℝ}
    (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ)
    {x : H} {A : H →L[ℝ] H} (hA : HasFDerivAt (gradient φ) A x) (v : H) :
    σ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ := by
  have hline : HasDerivAt (fun r : ℝ ↦ gradient φ (x + r • v)) (A v) 0 := by
    have hpath : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hA0 : HasFDerivAt (gradient φ) A (x + (0 : ℝ) • v) := by simpa using hA
    simpa [Function.comp_def] using hA0.comp_hasDerivAt (0 : ℝ) hpath
  have htend : Tendsto (fun r : ℝ ↦ r⁻¹ • (gradient φ (x + r • v) - gradient φ x))
      (𝓝[>] (0 : ℝ)) (𝓝 (A v)) := by
    have ht0 := hasDerivAt_iff_tendsto_slope_zero.mp hline
    simpa [slope_def_field] using ht0.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hinner_tend : Tendsto
      (fun r : ℝ ↦ ⟪r⁻¹ • (gradient φ (x + r • v) - gradient φ x), v⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪A v, v⟫_ℝ) :=
    htend.inner tendsto_const_nhds
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hinner_tend ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hm := strongMono_gradient_of_strongConvexOn hstr hdiff (x + r • v) x
  have hsub : (x + r • v) - x = r • v := by abel
  rw [hsub, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, inner_smul_right] at hm
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hdiv : σ * ‖v‖ ^ 2 ≤ r⁻¹ * ⟪gradient φ (x + r • v) - gradient φ x, v⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hr2.le)
    rw [← inv_pow] at hmul
    have h1 : r⁻¹ ^ 2 * (σ * (r ^ 2 * ‖v‖ ^ 2)) = σ * ‖v‖ ^ 2 := by field_simp [hr.ne']
    have h2 : r⁻¹ ^ 2 * (r * ⟪gradient φ (x + r • v) - gradient φ x, v⟫_ℝ) =
        r⁻¹ * ⟪gradient φ (x + r • v) - gradient φ x, v⟫_ℝ := by field_simp [hr.ne']
    linarith
  rwa [inner_smul_left, RCLike.conj_to_real]

private noncomputable def continuousLinearEquivOfStrongMono {σ : ℝ} (hσ : 0 < σ)
    (A : H →L[ℝ] H) (hmono : ∀ v : H, σ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) : H ≃L[ℝ] H := by
  have hbound : ∀ v : H, σ * ‖v‖ ≤ ‖A v‖ := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 := (hmono v).trans (real_inner_le_norm (A v) v)
      nlinarith
  have hanti : AntilipschitzWith (Real.toNNReal σ⁻¹) A := by
    refine AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hσ.le)]
    have hb := hbound (u - v)
    have hmul := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hσ.le)
    rwa [inv_mul_cancel_left₀ hσ.ne'] at hmul
  have hcl : IsClosed (Set.range A) := hanti.isClosed_range A.uniformContinuous
  let R : Submodule ℝ H := LinearMap.range A.toLinearMap
  have hR_cl : IsClosed (R : Set H) := hcl
  have horth : Rᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have h0 : ⟪A w, w⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range.mpr ⟨w, rfl⟩) hw
    have hle : σ * ‖w‖ ^ 2 ≤ 0 := h0 ▸ hmono w
    have hnsq : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hσ
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg w]) (norm_nonneg w))
  have hR_complete : CompleteSpace R := hR_cl.completeSpace_coe
  have hR_top : R = ⊤ := by
    have := congrArg Submodule.orthogonal horth
    rwa [Submodule.orthogonal_orthogonal, Submodule.bot_orthogonal_eq_top] at this
  have hsurj : Function.Surjective A := fun y ↦ by
    have hy : y ∈ R := hR_top ▸ Submodule.mem_top
    exact hy
  let e : H ≃ₗ[ℝ] H := LinearEquiv.ofBijective A.toLinearMap ⟨hanti.injective, hsurj⟩
  refine e.toContinuousLinearEquivOfBounds ‖A‖ σ⁻¹ A.le_opNorm fun v ↦ ?_
  have hb := hbound (e.symm v)
  have hAe : A (e.symm v) = v := e.apply_symm_apply v
  rw [hAe] at hb
  have hmul := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hσ.le)
  rwa [inv_mul_cancel_left₀ hσ.ne'] at hmul

private lemma coe_continuousLinearEquivOfStrongMono {σ : ℝ} (hσ : 0 < σ)
    (A : H →L[ℝ] H) (hmono : ∀ v : H, σ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) :
    (continuousLinearEquivOfStrongMono hσ A hmono : H →L[ℝ] H) = A := by
  ext v; rfl

private lemma differentiable_gradient_conjugateReal_of_contDiff {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hφ_c2 : ContDiff ℝ 2 φ) :
    Differentiable ℝ (gradient (conjugateReal φ)) := by
  have hφ_diff : Differentiable ℝ φ := hφ_c2.differentiable (by norm_num)
  have hg_c1 : ContDiff ℝ 1 (gradient φ) := by
    have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_c2.fderiv_right (by norm_num)
    exact (InnerProductSpace.toDual ℝ H).symm.contDiff.comp hfd_c1
  intro z₀
  set x₀ : H := gradient (conjugateReal φ) z₀
  have hgx₀ : gradient φ x₀ = z₀ := gradient_gradient_conjugateReal hσ hstr hφ_diff z₀
  have hg_diff : Differentiable ℝ (gradient φ) := hg_c1.differentiable (by norm_num)
  let eA := continuousLinearEquivOfStrongMono hσ (fderiv ℝ (gradient φ) x₀)
    (fderiv_gradient_strongMono hstr hφ_diff (hg_diff x₀).hasFDerivAt)
  have hfd_eA : HasFDerivAt (gradient φ) (eA : H →L[ℝ] H) x₀ := by
    rw [coe_continuousLinearEquivOfStrongMono]; exact (hg_diff x₀).hasFDerivAt
  have hg_c1_at : ContDiffAt ℝ 1 (gradient φ) x₀ := hg_c1.contDiffAt
  let φH := ContDiffAt.toOpenPartialHomeomorph (gradient φ) hg_c1_at (f' := eA) hfd_eA (by norm_num)
  have hz₀_mem : z₀ ∈ φH.target := by
    rw [← hgx₀]
    exact φH.map_source (hg_c1_at.mem_toOpenPartialHomeomorph_source hfd_eA (by norm_num))
  have hev : gradient (conjugateReal φ) =ᶠ[𝓝 z₀] φH.symm := by
    filter_upwards [φH.open_target.mem_nhds hz₀_mem] with z hz
    have hinv : gradient φ (φH.symm z) = z := φH.right_inv hz
    rw [← hinv, gradient_conjugateReal_gradient hσ hstr hφ_diff, hinv]
  have hinv_diff : DifferentiableAt ℝ φH.symm z₀ := by
    rw [← hgx₀]
    exact (hg_c1_at.to_localInverse (f' := eA) hfd_eA (by norm_num)).differentiableAt (by norm_num)
  exact hinv_diff.congr_of_eventuallyEq hev

/-! ### Conjugate Bregman divergence symmetry -/

/-- Conjugate Bregman divergence symmetry (Lemma 1): on a real Hilbert space $H$, for differentiable
$\sigma$-strongly convex $\varphi$ ($\sigma > 0$), if $\nabla \varphi^*(z_0) = x_0$ and
$\nabla \varphi^*(z^*) = x^*$, then $D_{\varphi^*}(z_0, z^*) = D_\varphi(x^*, x_0)$. -/
theorem bregmanDivergence_conjugateReal_eq {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ) {z₀ zStar x₀ xStar : H}
    (hz₀ : gradient (conjugateReal φ) z₀ = x₀) (hzStar : gradient (conjugateReal φ) zStar = xStar) :
    bregmanDivergence (conjugateReal φ) z₀ zStar = bregmanDivergence φ xStar x₀ := by
  have hconv : ConvexOn ℝ Set.univ φ := (hstr.strictConvexOn hσ).convexOn
  have hgz₀ : z₀ = gradient φ x₀ := (gradient_conjugateReal_eq_iff hσ hstr hdiff).mp hz₀
  have hgzStar : zStar = gradient φ xStar :=
    (gradient_conjugateReal_eq_iff hσ hstr hdiff).mp hzStar
  have hfy₀ : conjugateReal φ z₀ = ⟪x₀, z₀⟫_ℝ - φ x₀ := by
    rw [hgz₀]; exact conjugateReal_gradient_eq hconv hdiff x₀
  have hfyStar : conjugateReal φ zStar = ⟪xStar, zStar⟫_ℝ - φ xStar := by
    rw [hgzStar]; exact conjugateReal_gradient_eq hconv hdiff xStar
  have hfd_conj : HasFDerivAt (conjugateReal φ) (innerSL ℝ xStar) zStar := by
    have hga := hasGradientAt_conjugateReal_of_differentiable hσ hstr hdiff zStar
    rw [hzStar] at hga
    exact toDual_eq_innerSL xStar ▸ hasGradientAt_iff_hasFDerivAt.mp hga
  have hfd_prim : HasFDerivAt φ (innerSL ℝ z₀) x₀ := by
    have hga := (hdiff x₀).hasGradientAt
    rw [← hgz₀] at hga
    exact toDual_eq_innerSL z₀ ▸ hasGradientAt_iff_hasFDerivAt.mp hga
  rw [hfd_conj.bregmanDivergence_eq z₀, hfd_prim.bregmanDivergence_eq xStar, hfy₀, hfyStar]
  simp only [innerSL_apply_apply, inner_sub_right]
  rw [real_inner_comm x₀ z₀, real_inner_comm xStar z₀]
  ring

/-- Constrained conjugate Bregman divergence symmetry: on a closed convex set $C \subseteq H$ with
continuous $\sigma$-strongly convex $\varphi$ on $C$ ($\sigma > 0$), if $x_0, x^* \in C$,
$\nabla \varphi(x_0) = z_0$, and $z^* \in \partial(\varphi + \iota_C)(x^*)$, then
$D_{\varphi_C^*}(z_0, z^*) = D_\varphi(x^*, x_0)$. -/
theorem bregmanDivergence_constrainedConjugateReal_eq {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ)
    {z₀ zStar x₀ xStar : H} (hx₀ : x₀ ∈ C) (hxStar : xStar ∈ C) (hga₀ : HasGradientAt φ z₀ x₀)
    (hsub : ∀ y ∈ C, φ xStar + ⟪zStar, y - xStar⟫_ℝ ≤ φ y) :
    bregmanDivergence (constrainedConjugateReal C φ) z₀ zStar = bregmanDivergence φ xStar x₀ := by
  have h0 := gradient_constrainedConjugateReal_of_hasGradientAt hC_cl hstr hcont hσ hx₀ hga₀
  have hStar := gradient_constrainedConjugateReal_of_forall_le hC_cl hstr hcont hσ hxStar hsub
  have hfd_prim : HasFDerivAt φ (innerSL ℝ z₀) x₀ :=
    toDual_eq_innerSL z₀ ▸ hasGradientAt_iff_hasFDerivAt.mp hga₀
  rw [hStar.2.2 z₀, h0.2.1, hfd_prim.bregmanDivergence_eq xStar]
  simp only [innerSL_apply_apply, inner_sub_right]
  rw [real_inner_comm x₀ z₀, real_inner_comm xStar z₀]
  ring

/-! ### Continuous-time mirror flow analysis -/

private lemma mirrorFlow_inner_deriv_ge {σ : ℝ} {f φ : H → ℝ} {x0 z0 : H} {X Z : ℝ → H}
    (hσ : 0 < σ) (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ)
    (hsol : IsMirrorFlowSol σ f φ x0 z0 X Z) {t : ℝ} (ht : 0 < t)
    {X' Z' : H} (hX' : HasDerivAt X X' t) (hZ' : HasDerivAt Z Z' t) :
    σ * ‖X'‖ ^ 2 ≤ ⟪Z', X'⟫_ℝ := by
  have htendX : Tendsto (fun r : ℝ ↦ r⁻¹ • (X (t + r) - X t)) (𝓝[>] (0 : ℝ)) (𝓝 X') := by
    simpa [slope_def_field] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hX').mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have htendZ : Tendsto (fun r : ℝ ↦ r⁻¹ • (Z (t + r) - Z t)) (𝓝[>] (0 : ℝ)) (𝓝 Z') := by
    simpa [slope_def_field] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hZ').mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hlhs : Tendsto (fun r : ℝ ↦ σ * ‖r⁻¹ • (X (t + r) - X t)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (σ * ‖X'‖ ^ 2)) :=
    tendsto_const_nhds.mul ((htendX.norm).pow 2)
  have hrhs : Tendsto (fun r : ℝ ↦ ⟪r⁻¹ • (Z (t + r) - Z t), r⁻¹ • (X (t + r) - X t)⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪Z', X'⟫_ℝ) :=
    htendZ.inner htendX
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have htr : 0 ≤ t + r := by linarith
  have hZt : Z t = gradient φ (X t) := by
    rw [(hsol.2.2.2 t ht.le).1]; exact (gradient_gradient_conjugateReal hσ hstr hdiff (Z t)).symm
  have hZtr : Z (t + r) = gradient φ (X (t + r)) := by
    rw [(hsol.2.2.2 (t + r) htr).1]
    exact (gradient_gradient_conjugateReal hσ hstr hdiff (Z (t + r))).symm
  have hm := strongMono_gradient_of_strongConvexOn hstr hdiff (X (t + r)) (X t)
  rw [← hZtr, ← hZt] at hm
  have hmul := mul_le_mul_of_nonneg_left hm (sq_nonneg r⁻¹)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have h1 : r⁻¹ ^ 2 * (σ * ‖X (t + r) - X t‖ ^ 2) = σ * (r⁻¹ * ‖X (t + r) - X t‖) ^ 2 := by
    ring
  have h2 : r⁻¹ ^ 2 * ⟪Z (t + r) - Z t, X (t + r) - X t⟫_ℝ =
      r⁻¹ * (r⁻¹ * ⟪Z (t + r) - Z t, X (t + r) - X t⟫_ℝ) := by ring
  linarith

/-- Continuous-time Lyapunov dissipation bound (Theorem 1): along a solution $(X, Z)$ of the
mirror-descent ODE on a real Hilbert space $H$ with $f$ convex and Fréchet differentiable and
$\varphi$ twice continuously differentiable and $\sigma$-strongly convex ($\sigma > 0$), $X$ is
differentiable at every $t > 0$ and $\frac{d}{dt}\mathcal{E}(t) \le -t \sigma \|\dot{X}(t)\|^2$. -/
theorem mirrorFlowLyapunov_deriv_le {σ : ℝ} {f φ : H → ℝ} {x0 z0 xStar zStar : H}
    {X Z : ℝ → H} (hσ : 0 < σ) (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_c2 : ContDiff ℝ 2 φ)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hsol : IsMirrorFlowSol σ f φ x0 z0 X Z) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ X t ∧
      ∃ E' : ℝ, HasDerivAt (mirrorFlowLyapunov σ f φ xStar zStar X Z) E' t ∧
        E' ≤ -t * σ * ‖deriv X t‖ ^ 2 := by
  have hφ_diff : Differentiable ℝ φ := hφ_c2.differentiable (by norm_num)
  have hgInv_diff : Differentiable ℝ (gradient (conjugateReal φ)) :=
    differentiable_gradient_conjugateReal_of_contDiff hσ hφ_str hφ_c2
  have hZ_deriv : HasDerivAt Z (-(σ • gradient f (X t))) t := (hsol.2.2.2 t ht.le).2
  have hX_ev : X =ᶠ[𝓝 t] fun u ↦ gradient (conjugateReal φ) (Z u) := by
    filter_upwards [Ici_mem_nhds ht] with u (hu : 0 ≤ u)
    exact (hsol.2.2.2 u hu).1
  have hX_diff : DifferentiableAt ℝ X t :=
    ((hgInv_diff (Z t)).comp t hZ_deriv.differentiableAt).congr_of_eventuallyEq hX_ev
  refine ⟨hX_diff, ?_⟩
  have hX_deriv : HasDerivAt X (deriv X t) t := hX_diff.hasDerivAt
  have hfX_deriv : HasDerivAt (fun u ↦ f (X u) - f xStar) ⟪gradient f (X t), deriv X t⟫_ℝ t := by
    have hfd : HasFDerivAt f (innerSL ℝ (gradient f (X t))) (X t) :=
      toDual_eq_innerSL (gradient f (X t)) ▸
        hasGradientAt_iff_hasFDerivAt.mp (hf_diff (X t)).hasGradientAt
    simpa [innerSL_apply_apply] using (hfd.comp_hasDerivAt t hX_deriv).sub_const (f xStar)
  have hterm1 : HasDerivAt (fun u ↦ u * σ * (f (X u) - f xStar))
      ((1 * σ) * (f (X t) - f xStar) + t * σ * ⟪gradient f (X t), deriv X t⟫_ℝ) t := by
    have huσ : HasDerivAt (fun u : ℝ ↦ u * σ) (1 * σ) t := (hasDerivAt_id t).mul_const σ
    exact huσ.mul hfX_deriv
  set ψ := conjugateReal φ
  have hψ_ga : ∀ z : H, HasFDerivAt ψ (innerSL ℝ (gradient ψ z)) z := fun z ↦
    toDual_eq_innerSL (gradient ψ z) ▸
      hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff z)
  have hfd_zStar : HasFDerivAt ψ (innerSL ℝ xStar) zStar := by
    have h := hψ_ga zStar; rwa [hzStar] at h
  have hbreg_eq : ∀ u : ℝ, bregmanDivergence ψ (Z u) zStar =
      ψ (Z u) - ψ zStar - ⟪xStar, Z u - zStar⟫_ℝ := fun u ↦ by
    rw [hfd_zStar.bregmanDivergence_eq (Z u), innerSL_apply_apply]
  have hψZ_deriv : HasDerivAt (fun u ↦ ψ (Z u)) ⟪X t, -(σ • gradient f (X t))⟫_ℝ t := by
    have h := (hψ_ga (Z t)).comp_hasDerivAt t hZ_deriv
    rw [innerSL_apply_apply, ← (hsol.2.2.2 t ht.le).1] at h
    exact h
  have hlin_deriv : HasDerivAt (fun u ↦ ⟪xStar, Z u - zStar⟫_ℝ)
      ⟪xStar, -(σ • gradient f (X t))⟫_ℝ t := by
    have h := (innerSL ℝ xStar).hasFDerivAt.comp_hasDerivAt t (hZ_deriv.sub_const zStar)
    simpa [Function.comp_def, innerSL_apply_apply] using h
  have hbreg_deriv : HasDerivAt (fun u ↦ bregmanDivergence ψ (Z u) zStar)
      (⟪X t, -(σ • gradient f (X t))⟫_ℝ - ⟪xStar, -(σ • gradient f (X t))⟫_ℝ) t := by
    have heq : (fun u ↦ bregmanDivergence ψ (Z u) zStar) =
        fun u ↦ ψ (Z u) - ψ zStar - ⟪xStar, Z u - zStar⟫_ℝ := funext hbreg_eq
    rw [heq]
    exact (hψZ_deriv.sub_const (ψ zStar)).sub hlin_deriv
  refine ⟨_, hterm1.add hbreg_deriv, ?_⟩
  have htan : f xStar ≥ f (X t) + ⟪gradient f (X t), xStar - X t⟫_ℝ :=
    hf_conv.add_inner_le_of_hasFDerivAt
      (toDual_eq_innerSL (gradient f (X t)) ▸
        hasGradientAt_iff_hasFDerivAt.mp (hf_diff (X t)).hasGradientAt) xStar
  have hf_le : f (X t) - f xStar ≤ ⟪gradient f (X t), X t - xStar⟫_ℝ := by
    have hneg : xStar - X t = -(X t - xStar) := by abel
    rw [hneg, inner_neg_right] at htan
    linarith
  have hmono := mirrorFlow_inner_deriv_ge hσ hφ_str hφ_diff hsol ht hX_deriv hZ_deriv
  rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real] at hmono
  have h1 : (1 * σ) * (f (X t) - f xStar) ≤ σ * ⟪gradient f (X t), X t - xStar⟫_ℝ := by
    have := mul_le_mul_of_nonneg_left hf_le hσ.le
    linarith
  have h2 : ⟪X t, -(σ • gradient f (X t))⟫_ℝ - ⟪xStar, -(σ • gradient f (X t))⟫_ℝ =
      -(σ * ⟪gradient f (X t), X t - xStar⟫_ℝ) := by
    rw [← inner_sub_left, inner_neg_right, inner_smul_right, real_inner_comm]
  have h3 : t * σ * ⟪gradient f (X t), deriv X t⟫_ℝ ≤ -t * σ * ‖deriv X t‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hmono ht.le
    linarith
  linarith

private lemma mirrorFlowLyapunov_continuousOn {σ : ℝ} {f φ : H → ℝ} {x0 z0 xStar zStar : H}
    {X Z : ℝ → H} (hσ : 0 < σ) (hf_diff : Differentiable ℝ f)
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hsol : IsMirrorFlowSol σ f φ x0 z0 X Z) :
    ContinuousOn (mirrorFlowLyapunov σ f φ xStar zStar X Z) (Set.Ici 0) := by
  have hZ_cont : ContinuousOn Z (Set.Ici 0) := fun t ht ↦
    (hsol.2.2.2 t ht).2.continuousAt.continuousWithinAt
  have hLip := hasLipschitzGrad_conjugateReal_of_differentiable hσ hφ_str hφ_diff
  have hX_cont : ContinuousOn X (Set.Ici 0) :=
    (hLip.continuous_grad.comp_continuousOn hZ_cont).congr fun t ht ↦ (hsol.2.2.2 t ht).1
  set ψ := conjugateReal φ
  have hfd_zStar : HasFDerivAt ψ (innerSL ℝ xStar) zStar := by
    have hga := hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff zStar
    rw [hzStar] at hga
    exact toDual_eq_innerSL xStar ▸ hasGradientAt_iff_hasFDerivAt.mp hga
  have heq : mirrorFlowLyapunov σ f φ xStar zStar X Z = fun t ↦
      t * σ * (f (X t) - f xStar) + (ψ (Z t) - ψ zStar - ⟪xStar, Z t - zStar⟫_ℝ) := by
    ext t
    rw [mirrorFlowLyapunov_apply, hfd_zStar.bregmanDivergence_eq (Z t), innerSL_apply_apply]
  rw [heq]
  refine ((continuousOn_id.mul continuousOn_const).mul
    ((hf_diff.continuous.comp_continuousOn hX_cont).sub continuousOn_const)).add ?_
  refine ((hLip.continuous.comp_continuousOn hZ_cont).sub continuousOn_const).sub ?_
  exact (innerSL ℝ xStar).continuous.comp_continuousOn (hZ_cont.sub continuousOn_const)

/-- Dual-potential $O(1/(t \sigma))$ function-value convergence rate for continuous-time mirror
flow (Corollary 1, Part 1). -/
theorem mirrorFlow_sub_le_dual {σ : ℝ} {f φ : H → ℝ} {x0 z0 xStar zStar : H}
    {X Z : ℝ → H} (hσ : 0 < σ) (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_c2 : ContDiff ℝ 2 φ)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hsol : IsMirrorFlowSol σ f φ x0 z0 X Z) {t : ℝ} (ht : 0 < t) :
    f (X t) - f xStar ≤ bregmanDivergence (conjugateReal φ) z0 zStar / (t * σ) := by
  have hφ_diff : Differentiable ℝ φ := hφ_c2.differentiable (by norm_num)
  set E := mirrorFlowLyapunov σ f φ xStar zStar X Z
  have hE_anti : AntitoneOn E (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun u ↦ if hu : 0 < u then
        Classical.choose (mirrorFlowLyapunov_deriv_le hσ hf_conv hf_diff hφ_str hφ_c2
          hzStar hsol hu).2 else 0)
      (convex_Ici 0) (mirrorFlowLyapunov_continuousOn hσ hf_diff hφ_str hφ_diff hzStar hsol)
      (fun u hu ↦ by
        rw [interior_Ici] at hu
        have hu' : 0 < u := hu
        simp only [hu', ↓reduceDIte]
        exact (Classical.choose_spec (mirrorFlowLyapunov_deriv_le hσ hf_conv hf_diff hφ_str hφ_c2
          hzStar hsol hu').2).1.hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Ici] at hu
        have hu' : 0 < u := hu
        simp only [hu', ↓reduceDIte]
        have hle := (Classical.choose_spec (mirrorFlowLyapunov_deriv_le hσ hf_conv hf_diff hφ_str
          hφ_c2 hzStar hsol hu').2).2
        have hnonpos : -u * σ * ‖deriv X u‖ ^ 2 ≤ 0 := by
          have := mul_nonneg (mul_nonneg hu'.le hσ.le) (sq_nonneg ‖deriv X u‖)
          linarith
        linarith)
  have hEt_le_E0 : E t ≤ E 0 :=
    hE_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show t ∈ Set.Ici 0 from ht.le) ht.le
  have hE0 : E 0 = bregmanDivergence (conjugateReal φ) z0 zStar := by
    simp [E, mirrorFlowLyapunov_apply, hsol.1]
  have hψ_conv : ConvexOn ℝ Set.univ (conjugateReal φ) :=
    convexOn_conjugateReal_of_differentiable hσ hφ_str hφ_diff
  have hψ_diff : Differentiable ℝ (conjugateReal φ) := fun z ↦
    (hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff z).differentiableAt
  have hbreg_nn : 0 ≤ bregmanDivergence (conjugateReal φ) (Z t) zStar :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hψ_diff).mp hψ_conv (Z t) zStar
  have hmul_le : t * σ * (f (X t) - f xStar) ≤ bregmanDivergence (conjugateReal φ) z0 zStar := by
    change mirrorFlowLyapunov σ f φ xStar zStar X Z t ≤ E 0 at hEt_le_E0
    rw [mirrorFlowLyapunov_apply, hE0] at hEt_le_E0
    linarith
  exact (le_div_iff₀ (mul_pos ht hσ)).mpr (by linarith)

/-- Little-$o(1/t^2)$ squared-velocity convergence rate for continuous-time mirror flow
(Corollary 1, Part 2). -/
theorem mirrorFlow_tendsto_deriv_norm_sq {σ : ℝ} {f φ : H → ℝ} {x0 z0 xStar zStar : H}
    {X Z : ℝ → H} (hσ : 0 < σ) (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_c2 : ContDiff ℝ 2 φ)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hsol : IsMirrorFlowSol σ f φ x0 z0 X Z) :
    (fun t : ℝ ↦ sInf ((fun u ↦ ‖deriv X u‖ ^ 2) '' Set.Icc 0 t)) =o[Filter.atTop]
      (fun t : ℝ ↦ 1 / t ^ 2) := by
  have hφ_diff : Differentiable ℝ φ := hφ_c2.differentiable (by norm_num)
  have hψ_conv : ConvexOn ℝ Set.univ (conjugateReal φ) :=
    convexOn_conjugateReal_of_differentiable hσ hφ_str hφ_diff
  have hψ_diff : Differentiable ℝ (conjugateReal φ) := fun z ↦
    (hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff z).differentiableAt
  set E' : ℝ → ℝ := fun t ↦ if ht : 0 < t then
    Classical.choose (mirrorFlowLyapunov_deriv_le hσ hf_conv hf_diff hφ_str hφ_c2
      hzStar hsol ht).2 else 0
  refine sInf_image_Icc_isLittleO_inv_pow (E' := E') (p := 2) (by norm_num) hσ
    (mirrorFlowLyapunov_continuousOn hσ hf_diff hφ_str hφ_diff hzStar hsol)
    (fun t ht ↦ ?_) (fun _ _ ↦ sq_nonneg _)
    (fun t ht ↦ by
      dsimp only [E']; simp only [ht, ↓reduceDIte]
      exact (Classical.choose_spec (mirrorFlowLyapunov_deriv_le hσ hf_conv hf_diff hφ_str hφ_c2
        hzStar hsol ht).2).1)
    (fun t ht ↦ by
      dsimp only [E']; simp only [ht, ↓reduceDIte]
      have hle := (Classical.choose_spec (mirrorFlowLyapunov_deriv_le hσ hf_conv hf_diff hφ_str
        hφ_c2 hzStar hsol ht).2).2
      have hpow : t ^ (2 - 1) = t := by norm_num
      rw [hpow]
      linarith [hle])
  rw [mirrorFlowLyapunov_apply]
  have hf_nn : 0 ≤ t * σ * (f (X t) - f xStar) :=
    mul_nonneg (mul_nonneg ht hσ.le) (sub_nonneg.mpr (hmin (mem_univ (X t))))
  have hb_nn : 0 ≤ bregmanDivergence (conjugateReal φ) (Z t) zStar :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hψ_diff).mp hψ_conv (Z t) zStar
  linarith

/-- Primal Bregman $O(1/(t \sigma))$ function-value convergence rate for continuous-time mirror
flow (Corollary 2). -/
theorem mirrorFlow_sub_le {σ : ℝ} {f φ : H → ℝ} {x0 z0 xStar zStar : H}
    {X Z : ℝ → H} (hσ : 0 < σ) (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_c2 : ContDiff ℝ 2 φ)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hsol : IsMirrorFlowSol σ f φ x0 z0 X Z) {t : ℝ} (ht : 0 < t) :
    f (X t) - f xStar ≤ bregmanDivergence φ xStar x0 / (t * σ) := by
  have hφ_diff : Differentiable ℝ φ := hφ_c2.differentiable (by norm_num)
  rw [← bregmanDivergence_conjugateReal_eq hσ hφ_str hφ_diff hsol.2.2.1 hzStar]
  exact mirrorFlow_sub_le_dual hσ hf_conv hf_diff hφ_str hφ_c2 hzStar hsol ht

/-! ### Discrete-time mirror descent analysis -/

/-- One-step discrete Lyapunov difference bound for mirror descent (Theorem 2, Step 1): along
`IsMirrorMapSeq σ s f φ x z` with $f$ convex and $L$-smooth, $\varphi$ differentiable and
$\sigma$-strongly convex ($\sigma > 0$, $s \ge 0$), and $\nabla \varphi^*(z^*) = x^*$,
$$\mathcal{E}(k+1) - \mathcal{E}(k) \le \left(-k - \frac{1}{2} + \frac{(k+1)Ls}{2}\right)\sigma
\|x_{k+1} - x_k\|^2.$$ -/
theorem mirrorSeqLyapunov_sub_le {σ s L : ℝ} {f φ : H → ℝ} {xStar zStar : H} {x z : ℕ → H}
    (hσ : 0 < σ) (hs : 0 ≤ s) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hseq : IsMirrorMapSeq σ s f φ x z) (k : ℕ) :
    mirrorSeqLyapunov σ s f φ xStar zStar x z (k + 1) -
      mirrorSeqLyapunov σ s f φ xStar zStar x z k ≤
        (-(k : ℝ) - 1 / 2 + ((k : ℝ) + 1) * L * s / 2) * σ * ‖x (k + 1) - x k‖ ^ 2 := by
  set ψ := conjugateReal φ
  have hx_k : x k = gradient ψ (z k) := hseq.apply_eq k
  have hx_k1 : x (k + 1) = gradient ψ (z (k + 1)) := hseq.apply_eq (k + 1)
  have hz_step : z (k + 1) - z k = -((σ * s) • gradient f (x k)) := by
    rw [hseq.z_succ k]; abel
  have hψ_conv : ConvexOn ℝ Set.univ ψ :=
    convexOn_conjugateReal_of_differentiable hσ hφ_str hφ_diff
  have hψ_lip : TauCeti.HasLipschitzGrad σ⁻¹ ψ (gradient ψ) :=
    hasLipschitzGrad_conjugateReal_of_differentiable hσ hφ_str hφ_diff
  have hfd_zStar : HasFDerivAt ψ (innerSL ℝ xStar) zStar := by
    have hga := hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff zStar
    rw [hzStar] at hga
    exact toDual_eq_innerSL xStar ▸ hasGradientAt_iff_hasFDerivAt.mp hga
  have hbreg_diff : bregmanDivergence ψ (z (k + 1)) zStar - bregmanDivergence ψ (z k) zStar =
      ψ (z (k + 1)) - ψ (z k) - ⟪xStar, z (k + 1) - z k⟫_ℝ := by
    rw [hfd_zStar.bregmanDivergence_eq (z (k + 1)), hfd_zStar.bregmanDivergence_eq (z k),
      innerSL_apply_apply, innerSL_apply_apply]
    have hsub_z : ⟪xStar, z (k + 1) - zStar⟫_ℝ - ⟪xStar, z k - zStar⟫_ℝ =
        ⟪xStar, z (k + 1) - z k⟫_ℝ := by
      rw [← inner_sub_right, show (z (k + 1) - zStar) - (z k - zStar) = z (k + 1) - z k by abel]
    linarith
  have hψ_step := sub_le_inner_sub_half_mul_norm_grad_sub_sq hσ hψ_conv hψ_lip (z (k + 1)) (z k)
  rw [← hx_k1, ← hx_k] at hψ_step
  have hpart3 : bregmanDivergence ψ (z (k + 1)) zStar - bregmanDivergence ψ (z k) zStar ≤
      -(σ * s * ⟪gradient f (x k), x (k + 1) - xStar⟫_ℝ) -
        (σ / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    have hinner : ⟪z (k + 1) - z k, x (k + 1)⟫_ℝ - ⟪xStar, z (k + 1) - z k⟫_ℝ =
        -(σ * s * ⟪gradient f (x k), x (k + 1) - xStar⟫_ℝ) := by
      rw [real_inner_comm (x (k + 1)) (z (k + 1) - z k), ← inner_sub_left, hz_step,
        inner_neg_right, inner_smul_right, real_inner_comm]
    linarith
  have hf_step : f (x (k + 1)) - f (x k) ≤
      ⟪gradient f (x k), x (k + 1) - x k⟫_ℝ + L / 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    linarith [hf_lip.apply_le_add_inner_add_div_norm_sq (x k) (x (k + 1))]
  have hf_opt : f (x k) - f xStar ≤ ⟪gradient f (x k), x k - xStar⟫_ℝ := by
    have htan := hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt (x k)) xStar
    have hneg : xStar - x k = -(x k - xStar) := by abel
    rw [hneg, inner_neg_right] at htan
    linarith
  have hpart1 := mul_le_mul_of_nonneg_left hf_step
    (by positivity : 0 ≤ ((k : ℝ) + 1) * s * σ)
  have hpart2 := mul_le_mul_of_nonneg_left hf_opt (by positivity : 0 ≤ s * σ)
  have hcoco : σ * ‖x (k + 1) - x k‖ ^ 2 ≤ ⟪z (k + 1) - z k, x (k + 1) - x k⟫_ℝ := by
    have hc := isCocoercive_gradient_conjugateReal_of_differentiable hσ hφ_str hφ_diff
      (z (k + 1)) (z k)
    rw [← hx_k1, ← hx_k, real_inner_comm] at hc
    exact hc
  have hinner_id :
      ((k : ℝ) + 1) * s * σ * ⟪gradient f (x k), x (k + 1) - x k⟫_ℝ +
        s * σ * ⟪gradient f (x k), x k - xStar⟫_ℝ -
        σ * s * ⟪gradient f (x k), x (k + 1) - xStar⟫_ℝ =
      -(k : ℝ) * ⟪z (k + 1) - z k, x (k + 1) - x k⟫_ℝ := by
    have hsub_in : ⟪gradient f (x k), x k - xStar⟫_ℝ -
        ⟪gradient f (x k), x (k + 1) - xStar⟫_ℝ =
        -⟪gradient f (x k), x (k + 1) - x k⟫_ℝ := by
      rw [← inner_sub_right, show (x k - xStar) - (x (k + 1) - xStar) = -(x (k + 1) - x k) by abel,
        inner_neg_right]
    have hz_in : ⟪z (k + 1) - z k, x (k + 1) - x k⟫_ℝ =
        -(σ * s * ⟪gradient f (x k), x (k + 1) - x k⟫_ℝ) := by
      rw [hz_step, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
    rw [hz_in]
    calc ((k : ℝ) + 1) * s * σ * ⟪gradient f (x k), x (k + 1) - x k⟫_ℝ +
          s * σ * ⟪gradient f (x k), x k - xStar⟫_ℝ -
          σ * s * ⟪gradient f (x k), x (k + 1) - xStar⟫_ℝ
        = ((k : ℝ) + 1) * s * σ * ⟪gradient f (x k), x (k + 1) - x k⟫_ℝ +
            s * σ * (⟪gradient f (x k), x k - xStar⟫_ℝ -
              ⟪gradient f (x k), x (k + 1) - xStar⟫_ℝ) := by ring
      _ = ((k : ℝ) + 1) * s * σ * ⟪gradient f (x k), x (k + 1) - x k⟫_ℝ +
            s * σ * (-⟪gradient f (x k), x (k + 1) - x k⟫_ℝ) := by rw [hsub_in]
      _ = -(k : ℝ) * -(σ * s * ⟪gradient f (x k), x (k + 1) - x k⟫_ℝ) := by ring
  have hk_coco : -(k : ℝ) * ⟪z (k + 1) - z k, x (k + 1) - x k⟫_ℝ ≤
      -(k : ℝ) * (σ * ‖x (k + 1) - x k‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hcoco (Nat.cast_nonneg k)
    linarith
  rw [mirrorSeqLyapunov_apply, mirrorSeqLyapunov_apply]
  push_cast
  have hsplit :
      (((k : ℝ) + 1) * s * σ * (f (x (k + 1)) - f xStar) +
          bregmanDivergence ψ (z (k + 1)) zStar) -
        ((k : ℝ) * s * σ * (f (x k) - f xStar) + bregmanDivergence ψ (z k) zStar) =
      ((k : ℝ) + 1) * s * σ * (f (x (k + 1)) - f (x k)) +
        s * σ * (f (x k) - f xStar) +
        (bregmanDivergence ψ (z (k + 1)) zStar - bregmanDivergence ψ (z k) zStar) := by ring
  rw [hsplit]
  have halg :
      ((k : ℝ) + 1) * s * σ * (L / 2 * ‖x (k + 1) - x k‖ ^ 2) -
        (σ / 2) * ‖x (k + 1) - x k‖ ^ 2 -
        (k : ℝ) * (σ * ‖x (k + 1) - x k‖ ^ 2) =
      (-(k : ℝ) - 1 / 2 + ((k : ℝ) + 1) * L * s / 2) * σ * ‖x (k + 1) - x k‖ ^ 2 := by ring
  linarith

/-- Sharp $O(1/(k \sigma s))$ function-value convergence rate for discrete-time mirror descent
when $0 < s \le 1/L$ (Theorem 2, Part 1). -/
theorem mirrorSeq_sub_le {σ s L : ℝ} {f φ : H → ℝ} {xStar zStar : H} {x z : ℕ → H}
    (hσ : 0 < σ) (hs : 0 < s) (hL : 0 < L) (hsL : s ≤ 1 / L)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hseq : IsMirrorMapSeq σ s f φ x z) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f xStar ≤ bregmanDivergence φ xStar (x 0) / ((k : ℝ) * σ * s) := by
  have hLs : L * s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsL hL.le
    rwa [mul_one_div_cancel hL.ne'] at this
  set E := mirrorSeqLyapunov σ s f φ xStar zStar x z
  have hE_anti : Antitone E := antitone_nat_of_succ_le fun i ↦ by
    have hstep := mirrorSeqLyapunov_sub_le hσ hs.le hf_conv hf_lip hφ_str hφ_diff hzStar hseq i
    have hcoeff : -(i : ℝ) - 1 / 2 + ((i : ℝ) + 1) * L * s / 2 ≤ 0 := by
      have hi1 : 0 ≤ ((i : ℝ) + 1) / 2 := by positivity
      have hmul : ((i : ℝ) + 1) * L * s / 2 ≤ ((i : ℝ) + 1) / 2 := by
        have := mul_le_mul_of_nonneg_left hLs (by positivity : 0 ≤ ((i : ℝ) + 1) / 2)
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have hnonpos : (-(i : ℝ) - 1 / 2 + ((i : ℝ) + 1) * L * s / 2) * σ *
        ‖x (i + 1) - x i‖ ^ 2 ≤ 0 := by
      have : (-(i : ℝ) - 1 / 2 + ((i : ℝ) + 1) * L * s / 2) * σ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoeff hσ.le
      exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
    linarith
  have hEk_le_E0 : E k ≤ E 0 := hE_anti (Nat.zero_le k)
  have hE0 : E 0 = bregmanDivergence φ xStar (x 0) := by
    simp only [E, mirrorSeqLyapunov_apply, Nat.cast_zero, zero_mul, zero_add]
    exact bregmanDivergence_conjugateReal_eq hσ hφ_str hφ_diff hseq.1 hzStar
  have hψ_conv : ConvexOn ℝ Set.univ (conjugateReal φ) :=
    convexOn_conjugateReal_of_differentiable hσ hφ_str hφ_diff
  have hψ_diff : Differentiable ℝ (conjugateReal φ) := fun z ↦
    (hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff z).differentiableAt
  have hbreg_nn : 0 ≤ bregmanDivergence (conjugateReal φ) (z k) zStar :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hψ_diff).mp hψ_conv (z k) zStar
  have hmul_le : (k : ℝ) * σ * s * (f (x k) - f xStar) ≤ bregmanDivergence φ xStar (x 0) := by
    change mirrorSeqLyapunov σ s f φ xStar zStar x z k ≤ E 0 at hEk_le_E0
    rw [mirrorSeqLyapunov_apply, hE0] at hEk_le_E0
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (le_div_iff₀ (by positivity : 0 < (k : ℝ) * σ * s)).mpr (by linarith)

/-- Little-$o(1/k^2)$ squared-step convergence rate for discrete-time mirror descent across the
full step-size range $0 < s < 2/L$ (Theorem 2, Part 2). -/
theorem mirrorSeq_min_step_norm_sq_isLittleO {σ s L : ℝ} {f φ : H → ℝ} {xStar zStar : H}
    {x z : ℕ → H} (hσ : 0 < σ) (hs : 0 < s) (hL : 0 < L) (hsL : s < 2 / L)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : IsMinOn f Set.univ xStar)
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hseq : IsMirrorMapSeq σ s f φ x z) :
    (fun k : ℕ ↦ (Finset.Iic k).inf' Finset.nonempty_Iic (fun i ↦ ‖x (i + 1) - x i‖ ^ 2))
      =o[Filter.atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  have hLs_lt : L * s < 2 := by
    have := mul_lt_mul_of_pos_left hsL hL
    rwa [mul_div_cancel₀ _ hL.ne'] at this
  have h2Ls_pos : 0 < 2 - L * s := by linarith
  have hψ_conv : ConvexOn ℝ Set.univ (conjugateReal φ) :=
    convexOn_conjugateReal_of_differentiable hσ hφ_str hφ_diff
  have hψ_diff : Differentiable ℝ (conjugateReal φ) := fun z ↦
    (hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff z).differentiableAt
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (2 / (2 - L * s))
  refine inf'_Iic_isLittleO_inv_pow (E := mirrorSeqLyapunov σ s f φ xStar zStar x z)
    (p := 1) (c := ((2 - L * s) / 4) * σ)
    (by positivity) (fun k ↦ ?_) (fun _ ↦ sq_nonneg _) ⟨K₀, fun i hi ↦ ?_⟩
  · rw [mirrorSeqLyapunov_apply]
    have hf_nn : 0 ≤ (k : ℝ) * s * σ * (f (x k) - f xStar) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (hmin (mem_univ (x k))))
    have hb_nn : 0 ≤ bregmanDivergence (conjugateReal φ) (z k) zStar :=
      (convexOn_univ_iff_bregmanDivergence_nonneg hψ_diff).mp hψ_conv (z k) zStar
    linarith
  · have hstep := mirrorSeqLyapunov_sub_le hσ hs.le hf_conv hf_lip hφ_str hφ_diff hzStar hseq i
    have hi_ge : 2 / (2 - L * s) ≤ (i : ℝ) := hK₀.trans (Nat.cast_le.mpr hi)
    have h2_le : 2 ≤ (2 - L * s) * (i : ℝ) := (div_le_iff₀' h2Ls_pos).mp hi_ge
    have hcoeff : -(i : ℝ) - 1 / 2 + ((i : ℝ) + 1) * L * s / 2 ≤
        -((2 - L * s) / 4) * (i : ℝ) := by
      have hLs_nn : 0 ≤ L * s := mul_nonneg hL.le hs.le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (mul_nonneg hσ.le (sq_nonneg ‖x (i + 1) - x i‖))
    have hrhs : -((2 - L * s) / 4) * (i : ℝ) * (σ * ‖x (i + 1) - x i‖ ^ 2) =
        -(((2 - L * s) / 4) * σ) * (i : ℝ) ^ 1 * ‖x (i + 1) - x i‖ ^ 2 := by ring
    linarith

/-- Explicit counterexample showing that the $O(1/(k \sigma s))$ function-value bound of
`mirrorSeq_sub_le` fails when $s \in (1/L, 2/L)$: on $H = \mathbb{R}$ with
$f(x) = \varphi(x) = \frac{1}{2}x^2$ ($L = \sigma = 1$), $x^* = z^* = 0$, $x_0 = z_0 = 1$, and
$s = 19/10 \in (1/L, 2/L)$, the trajectory $x_k = z_k = (-9/10)^k$ satisfies `IsMirrorMapSeq`
yet $D_\varphi(x^*, x_0) / (1 \cdot \sigma \cdot s) < f(x_1) - f(x^*)$. -/
theorem mirrorSeq_sub_le_counterexample_of_gt_inv_L :
    ∃ (f φ : ℝ → ℝ) (xStar zStar s : ℝ) (x z : ℕ → ℝ),
      0 < (1 : ℝ) ∧ 0 < s ∧ s < 2 / (1 : ℝ) ∧ 1 / (1 : ℝ) < s ∧
        ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
        IsMinOn f Set.univ xStar ∧ StrongConvexOn Set.univ 1 φ ∧ Differentiable ℝ φ ∧
        gradient (conjugateReal φ) zStar = xStar ∧ IsMirrorMapSeq 1 s f φ x z ∧
        bregmanDivergence φ xStar (x 0) / ((1 : ℝ) * 1 * s) < f (x 1) - f xStar := by
  let q : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
  let s : ℝ := 19 / 10
  let x : ℕ → ℝ := fun k ↦ (-9 / 10 : ℝ) ^ k
  have hq_deriv : ∀ u : ℝ, HasDerivAt q u u := fun u ↦ by
    simpa [q] using ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ))
  have hq_grad : ∀ u : ℝ, gradient q u = u := fun u ↦
    (hq_deriv u).hasGradientAt.gradient
  have hq_diff : Differentiable ℝ q := fun u ↦ (hq_deriv u).differentiableAt
  have hq_str : StrongConvexOn Set.univ 1 q := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [q, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have h1 : a = 1 - b := by linarith
    rw [h1]
    nlinarith [sq_nonneg (u - v)]
  have hq_conv : ConvexOn ℝ Set.univ q := (hq_str.strictConvexOn zero_lt_one).convexOn
  have hq_lip : TauCeti.HasLipschitzGrad 1 q (gradient q) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun u ↦ ?_, fun u v ↦ ?_⟩
    · rw [hq_grad u]
      convert (hq_deriv u).hasFDerivAt using 1
      ext
      simp [innerSL_apply_apply]
    · simp [hq_grad]
  have hq_conj_grad : ∀ u : ℝ, gradient (conjugateReal q) u = u := fun u ↦ by
    simpa [hq_grad u] using gradient_conjugateReal_gradient zero_lt_one hq_str hq_diff u
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmin_q : IsMinOn q Set.univ 0 := fun u _ ↦ by
    change q 0 ≤ q u
    dsimp [q]
    have h0 : (1 / 2 : ℝ) * (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0]
    exact mul_nonneg h12 (sq_nonneg u)
  refine ⟨q, q, 0, 0, s, x, x, zero_lt_one, by norm_num [s], by norm_num [s], by norm_num [s],
    hq_conv, hq_lip, hmin_q,
    hq_str, hq_diff, hq_conj_grad 0,
    ⟨by simp [x, hq_conj_grad], fun k ↦ ⟨?_, by rw [hq_conj_grad]⟩⟩, ?_⟩
  · simp only [x, hq_grad, smul_eq_mul, s, pow_succ]
    ring
  · have hq_norm : q = fun u : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      ext u; simp [q, Real.norm_eq_abs, sq_abs]
    have hbreg : bregmanDivergence q 0 (x 0) = 1 / 2 := by
      rw [hq_norm, bregmanDivergence_half_norm_sq]
      simp [x]
    rw [hbreg]
    norm_num [q, s, x]

end HilbertMirrorDescent

end Papers.arxiv_2308_03242
