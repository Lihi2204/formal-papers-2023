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

public import Papers.arxiv_2308_03242.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# High-Resolution ODE and Unconstrained Accelerated Mirror Descent

Formalization under standard Lean axioms of Section 3.1 (high-resolution accelerated mirror-descent
ODE Lyapunov decay and convergence rates), Section 3.2 (discrete unconstrained accelerated mirror
descent), and Appendix B.1 of Ya-xiang Yuan and Yi Zhang, *Analysis Accelerated Mirror Descent via
High-resolution ODEs* (`arXiv:2308.03242v1`).

## Main declarations

- `highResMirrorLyapunov_deriv_le`: time derivative bound
  $\dot{\mathcal{E}}(t) \le -t^2 \sigma \sqrt{s} \|\nabla f(X(t))\|^2$ along high-resolution
  accelerated mirror-descent ODE trajectories.
- `highResMirrorODE_sub_le` and `highResMirrorODE_sInf_grad_norm_sq_isLittleO`:
  $O(1 / (t^2 \sigma))$ primal suboptimality bound and $o(1 / t^3)$ running-minimum squared
  gradient-norm convergence rate for $s > 0$.
- `unconstrainedAccelLyapunov_sub_le` (`\label{thm:4}`, Appendix B.1 `\label{sec:thm4}`):
  one-step Lyapunov decrease
  $\mathcal{E}(k+1) - \mathcal{E}(k) \le -\frac{(k+1)(k+2)\sigma s^2}{2}\|\nabla f(x_k)\|^2$ for
  unconstrained discrete accelerated mirror descent with $0 < s \le 1/L$.
- `unconstrainedAccel_sub_le` and `unconstrainedAccel_min_grad_norm_sq_isLittleO` (unlabelled
  Corollary after `\label{thm:4}`): $O(1 / ((k+1)(k+2)\sigma s))$ primal suboptimality bound and
  $o(1 / k^3)$ running-minimum squared gradient-norm convergence rate.

## Source correspondence

Anchored to `mirror.tex` (`arXiv:2308.03242v1`):

- Section 3.1: `highResMirrorLyapunov_deriv_le`,
  `highResMirrorODE_sub_le`, `highResMirrorODE_sInf_grad_norm_sq_isLittleO`.
- Section 3.2 & Appendix B.1 (`\label{thm:4}`, unlabelled Corollary):
  `unconstrainedAccelLyapunov_sub_le`, `unconstrainedAccel_sub_le`,
  `unconstrainedAccel_min_grad_norm_sq_isLittleO`.

## Source notes

- In the proof of `\label{thm:3}`, substituting $2\nabla\varphi^*(Z) = t\dot{X} + 2X +
  t\sqrt{s}\nabla f(X)$ yields $\dot{\mathcal{E}}(t) \le -t^2\sigma\sqrt{s}\|\nabla f(X(t))\|^2$
  (the source omits $\sqrt{s}$ in the final step); accordingly `\label{cor:3}` requires $s > 0$
  for the $o(1/t^3)$ gradient-norm rate and $s \ge 0$ for the $O(1/(t^2\sigma))$ value bound.
- Throughout the source (Section 1.2), $x^*$ denotes a minimizer of $f$
  (`IsMinOn f Set.univ xStar`), so $\nabla f(x^*) = 0$ is used in the co-coercive bound on
  $f(x_{k+1}) - f(x^*)$ in `\label{sec:thm4}`.
-/

public section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2308_03242

section HighResAndUnconstrained

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma bregmanDivergence_conjugateReal_nonneg {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ) (z zStar : H) :
    0 ≤ bregmanDivergence (conjugateReal φ) z zStar := by
  have hconv := convexOn_conjugateReal_of_differentiable hσ hφ_str hφ_diff
  have hga := hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff zStar
  have hfd := hasGradientAt_iff_hasFDerivAt.mp hga
  rw [hfd.bregmanDivergence_eq z, InnerProductSpace.toDual_apply_apply]
  have htan := hconv.add_inner_le_of_hasFDerivAt hfd z
  linarith

private lemma bregmanDivergence_conjugateReal_eq {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    {z₀ zStar x₀ xStar : H}
    (hz₀ : gradient (conjugateReal φ) z₀ = x₀)
    (hzStar : gradient (conjugateReal φ) zStar = xStar) :
    bregmanDivergence (conjugateReal φ) z₀ zStar = bregmanDivergence φ xStar x₀ := by
  have hφ_conv : ConvexOn ℝ Set.univ φ := (hφ_str.strictConvexOn hσ).convexOn
  have hz₀' : z₀ = gradient φ x₀ := (gradient_conjugateReal_eq_iff hσ hφ_str hφ_diff).mp hz₀
  have hzStar' : zStar = gradient φ xStar :=
    (gradient_conjugateReal_eq_iff hσ hφ_str hφ_diff).mp hzStar
  have hconj₀ : conjugateReal φ z₀ = ⟪x₀, z₀⟫_ℝ - φ x₀ := by
    rw [hz₀', conjugateReal_gradient_eq hφ_conv hφ_diff x₀]
  have hconjStar : conjugateReal φ zStar = ⟪xStar, zStar⟫_ℝ - φ xStar := by
    rw [hzStar', conjugateReal_gradient_eq hφ_conv hφ_diff xStar]
  have hfd_conj : HasFDerivAt (conjugateReal φ) (InnerProductSpace.toDual ℝ H xStar) zStar := by
    have hga := hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff zStar
    rw [hzStar] at hga
    exact hasGradientAt_iff_hasFDerivAt.mp hga
  have hfd_prim : HasFDerivAt φ (InnerProductSpace.toDual ℝ H z₀) x₀ := by
    have hga := (hφ_diff x₀).hasGradientAt
    rw [← hz₀'] at hga
    exact hasGradientAt_iff_hasFDerivAt.mp hga
  rw [hfd_conj.bregmanDivergence_eq z₀, hfd_prim.bregmanDivergence_eq xStar, hconj₀, hconjStar,
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_sub_right, inner_sub_right, real_inner_comm x₀ z₀, real_inner_comm xStar z₀]
  ring

private lemma continuousOn_highResMirrorLyapunov {σ : ℝ} {f φ : H → ℝ} (xStar zStar : H)
    {X Z : ℝ → H} (hX : ContinuousOn X (Set.Ici 0)) (hZ : ContinuousOn Z (Set.Ici 0))
    (hf_diff : Differentiable ℝ f) (hσ : 0 < σ)
    (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ) :
    ContinuousOn (highResMirrorLyapunov σ f φ xStar zStar X Z) (Set.Ici 0) := by
  have hconj_diff : Differentiable ℝ (conjugateReal φ) := fun z ↦
    (hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff z).differentiableAt
  have hfd : HasFDerivAt (conjugateReal φ)
      (InnerProductSpace.toDual ℝ H (gradient (conjugateReal φ) zStar)) zStar :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff zStar)
  have heq : highResMirrorLyapunov σ f φ xStar zStar X Z = fun t : ℝ ↦
      t ^ 2 * σ * (f (X t) - f xStar) +
        4 * (conjugateReal φ (Z t) - conjugateReal φ zStar -
          (InnerProductSpace.toDual ℝ H (gradient (conjugateReal φ) zStar)) (Z t - zStar)) := by
    ext t
    rw [highResMirrorLyapunov_apply, hfd.bregmanDivergence_eq (Z t)]
  rw [heq]
  refine (((continuous_pow 2).mul continuous_const).continuousOn.mul
    ((hf_diff.continuous.comp_continuousOn hX).sub continuousOn_const)).add ?_
  refine continuousOn_const.mul
    (((hconj_diff.continuous.comp_continuousOn hZ).sub continuousOn_const).sub ?_)
  exact (InnerProductSpace.toDual ℝ H
    (gradient (conjugateReal φ) zStar)).continuous.comp_continuousOn
      (hZ.sub continuousOn_const)

omit [CompleteSpace H] in
private lemma antitoneOn_highResMirrorLyapunov_of_deriv_nonpos {σ : ℝ} {f φ : H → ℝ}
    {xStar zStar : H} {X Z : ℝ → H}
    (hcont : ContinuousOn (highResMirrorLyapunov σ f φ xStar zStar X Z) (Set.Ici 0))
    (hderiv : ∀ t > 0, ∃ E' : ℝ,
      HasDerivAt (highResMirrorLyapunov σ f φ xStar zStar X Z) E' t ∧ E' ≤ 0) :
    AntitoneOn (highResMirrorLyapunov σ f φ xStar zStar X Z) (Set.Ici 0) := by
  choose E' hE_deriv hE_le using fun t (ht : 0 < t) ↦ hderiv t ht
  let d : ℝ → ℝ := fun t ↦ if ht : 0 < t then E' t ht else 0
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Ici 0) hcont
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    have ht' : 0 < t := ht
    simp only [d, ht', ↓reduceDIte]; exact (hE_deriv t ht').hasDerivWithinAt
  · rw [interior_Ici] at ht
    have ht' : 0 < t := ht
    simp only [d, ht', ↓reduceDIte]; exact hE_le t ht'

private lemma gradient_eq_zero_of_isMinOn {f : H → ℝ} (hf_diff : Differentiable ℝ f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    gradient f xStar = 0 := by
  have hloc : IsLocalMin f xStar := hxStar.isLocalMin Filter.univ_mem
  have hdual : InnerProductSpace.toDual ℝ H (gradient f xStar) = 0 :=
    hloc.hasFDerivAt_eq_zero (hasGradientAt_iff_hasFDerivAt.mp (hf_diff xStar).hasGradientAt)
  exact (InnerProductSpace.toDual ℝ H).injective (by simpa using hdual)

/-! ### Section 3.1: High-resolution accelerated mirror-descent ODE -/

/-- **Theorem 3**: Along any trajectory `(X, Z)` solving the high-resolution
accelerated mirror-descent ODE (`IsHighResMirrorODESol σ s f φ x₀ z₀ X Z`) with convex
differentiable `f`, differentiable `σ`-strongly convex `φ` (`σ > 0`), `0 ≤ s`, and
`∇φ^*(z^*) = x^*`, the Lyapunov potential `highResMirrorLyapunov σ f φ xStar zStar X Z` is
differentiable at every `t > 0` with derivative bounded above by
`-t ^ 2 * σ * Real.sqrt s * ‖gradient f (X t)‖ ^ 2`. -/
theorem highResMirrorLyapunov_deriv_le {σ s : ℝ} {f φ : H → ℝ} {x₀ z₀ xStar zStar : H}
    {X Z : ℝ → H} (hsol : IsHighResMirrorODESol σ s f φ x₀ z₀ X Z)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hσ : 0 < σ) (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    (hs : 0 ≤ s) (hzStar : gradient (conjugateReal φ) zStar = xStar) {t : ℝ} (ht : 0 < t) :
    ∃ E' : ℝ, HasDerivAt (highResMirrorLyapunov σ f φ xStar zStar X Z) E' t ∧
      E' ≤ -t ^ 2 * σ * Real.sqrt s * ‖gradient f (X t)‖ ^ 2 := by
  obtain ⟨_, hZ', hX'⟩ := hsol.2.2.2.2.2 t ht
  set X' : H := (2 / t) • (gradient (conjugateReal φ) (Z t) - X t) -
    Real.sqrt s • gradient f (X t)
  set Z' : H := -((t * σ / 2) • gradient f (X t))
  have hfX_deriv : HasDerivAt (fun u : ℝ ↦ f (X u) - f xStar)
      ⟪gradient f (X t), X'⟫_ℝ t := by
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f (X t))) (X t) :=
      hasGradientAt_iff_hasFDerivAt.mp (hf_diff (X t)).hasGradientAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hfd.comp_hasDerivAt t hX').sub_const (f xStar)
  have hterm1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 * σ * (f (X u) - f xStar))
      (2 * t * σ * (f (X t) - f xStar) + t ^ 2 * σ * ⟪gradient f (X t), X'⟫_ℝ) t := by
    have hu2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 * σ) (2 * t * σ) t := by
      convert (hasDerivAt_pow 2 t).mul_const σ using 1
      push_cast
      ring
    exact hu2.mul hfX_deriv
  have hfd_zStar : HasFDerivAt (conjugateReal φ)
      (InnerProductSpace.toDual ℝ H (gradient (conjugateReal φ) zStar)) zStar :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff zStar)
  have hfd_Zt : HasFDerivAt (conjugateReal φ)
      (InnerProductSpace.toDual ℝ H (gradient (conjugateReal φ) (Z t))) (Z t) :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff (Z t))
  have hterm2 : HasDerivAt (fun u : ℝ ↦ 4 * bregmanDivergence (conjugateReal φ) (Z u) zStar)
      (4 * ⟪gradient (conjugateReal φ) (Z t) - gradient (conjugateReal φ) zStar, Z'⟫_ℝ) t := by
    have hconjZ : HasDerivAt (fun u : ℝ ↦ conjugateReal φ (Z u))
        ⟪gradient (conjugateReal φ) (Z t), Z'⟫_ℝ t := by
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hfd_Zt.comp_hasDerivAt t hZ'
    have hlinZ : HasDerivAt
        (fun u : ℝ ↦ (InnerProductSpace.toDual ℝ H
          (gradient (conjugateReal φ) zStar)) (Z u - zStar))
        ⟪gradient (conjugateReal φ) zStar, Z'⟫_ℝ t := by
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (InnerProductSpace.toDual ℝ H
          (gradient (conjugateReal φ) zStar)).hasFDerivAt.comp_hasDerivAt
            t (hZ'.sub_const zStar)
    have hsub := ((hconjZ.sub_const (conjugateReal φ zStar)).sub hlinZ).const_mul (4 : ℝ)
    convert hsub using 1
    · ext u
      rw [hfd_zStar.bregmanDivergence_eq (Z u)]
      rfl
    · rw [inner_sub_left]
  refine ⟨2 * t * σ * (f (X t) - f xStar) + t ^ 2 * σ * ⟪gradient f (X t), X'⟫_ℝ +
      4 * ⟪gradient (conjugateReal φ) (Z t) - gradient (conjugateReal φ) zStar, Z'⟫_ℝ,
    ?_, ?_⟩
  · convert hterm1.add hterm2 using 1
    ext u
    exact highResMirrorLyapunov_apply σ f φ xStar zStar X Z u
  · have htan := hf_conv.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt.mp (hf_diff (X t)).hasGradientAt) xStar
    rw [show xStar - X t = -(X t - xStar) by abel, inner_neg_right] at htan
    have hf_sub : f (X t) - f xStar ≤ ⟪gradient f (X t), X t - xStar⟫_ℝ := by linarith
    have hmul_f : 2 * t * σ * (f (X t) - f xStar) ≤
        2 * t * σ * ⟪gradient f (X t), X t - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hf_sub (by positivity)
    have hgrad_diff : gradient (conjugateReal φ) (Z t) - gradient (conjugateReal φ) zStar =
        (t / 2) • X' + ((t / 2) * Real.sqrt s) • gradient f (X t) + (X t - xStar) := by
      rw [hsol.gradient_conjugateReal_eq ht hX', hzStar]
      abel
    have hinner_Z : 4 * ⟪gradient (conjugateReal φ) (Z t) - gradient (conjugateReal φ) zStar,
        Z'⟫_ℝ = -t ^ 2 * σ * ⟪gradient f (X t), X'⟫_ℝ -
          t ^ 2 * σ * Real.sqrt s * ‖gradient f (X t)‖ ^ 2 -
          2 * t * σ * ⟪gradient f (X t), X t - xStar⟫_ℝ := by
      rw [hgrad_diff]
      dsimp only [Z']
      rw [inner_neg_right, inner_smul_right, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
        real_inner_comm X' (gradient f (X t)), real_inner_comm (X t - xStar) (gradient f (X t)),
        real_inner_self_eq_norm_sq]
      ring
    have _ := hs
    linarith

/-- **Corollary 3, Part 1**: Under Theorem 3's hypotheses with `0 ≤ s` and
global minimality `IsMinOn f Set.univ xStar`, the primal suboptimality along `(X, Z)` satisfies
`f (X t) - f xStar ≤ 4 * bregmanDivergence φ xStar x₀ / (t ^ 2 * σ)` for all `t > 0`. -/
theorem highResMirrorODE_sub_le {σ s : ℝ} {f φ : H → ℝ} {x₀ z₀ xStar zStar : H}
    {X Z : ℝ → H} (hsol : IsHighResMirrorODESol σ s f φ x₀ z₀ X Z)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hσ : 0 < σ) (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    (hs : 0 ≤ s) (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (_hxStar : IsMinOn f Set.univ xStar) {t : ℝ} (ht : 0 < t) :
    f (X t) - f xStar ≤ 4 * bregmanDivergence φ xStar x₀ / (t ^ 2 * σ) := by
  have hcont := continuousOn_highResMirrorLyapunov xStar zStar hsol.1 hsol.2.1
    hf_diff hσ hφ_str hφ_diff
  have hanti := antitoneOn_highResMirrorLyapunov_of_deriv_nonpos hcont fun u hu ↦ by
    obtain ⟨E', hEd, hEle⟩ :=
      highResMirrorLyapunov_deriv_le hsol hf_conv hf_diff hσ hφ_str hφ_diff hs hzStar hu
    have hnn : 0 ≤ u ^ 2 * σ * Real.sqrt s * ‖gradient f (X u)‖ ^ 2 := by positivity
    exact ⟨E', hEd, by linarith⟩
  have hEt_le_E0 : highResMirrorLyapunov σ f φ xStar zStar X Z t ≤
      highResMirrorLyapunov σ f φ xStar zStar X Z 0 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le
  have hE0 : highResMirrorLyapunov σ f φ xStar zStar X Z 0 =
      4 * bregmanDivergence φ xStar x₀ := by
    rw [highResMirrorLyapunov_apply, hsol.2.2.1, hsol.2.2.2.1,
      bregmanDivergence_conjugateReal_eq hσ hφ_str hφ_diff hsol.2.2.2.2.1 hzStar]
    ring
  have hbreg_nn : 0 ≤ bregmanDivergence (conjugateReal φ) (Z t) zStar :=
    bregmanDivergence_conjugateReal_nonneg hσ hφ_str hφ_diff (Z t) zStar
  have hmul_le : (f (X t) - f xStar) * (t ^ 2 * σ) ≤ 4 * bregmanDivergence φ xStar x₀ := by
    rw [highResMirrorLyapunov_apply] at hEt_le_E0
    linarith
  exact (le_div_iff₀ (by positivity)).mpr hmul_le

/-- **Corollary 3, Part 2**: Under Theorem 3's hypotheses with strictly positive
gradient-correction parameter `0 < s` and global minimality `IsMinOn f Set.univ xStar`, the running
infimum of squared gradient norms along `X` satisfies
`inf_{0 ≤ u ≤ t} ‖∇f(X(u))‖^2 = o(1 / t^3)` as `t → ∞`. -/
theorem highResMirrorODE_sInf_grad_norm_sq_isLittleO {σ s : ℝ} {f φ : H → ℝ}
    {x₀ z₀ xStar zStar : H} {X Z : ℝ → H}
    (hsol : IsHighResMirrorODESol σ s f φ x₀ z₀ X Z)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hσ : 0 < σ) (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    (hs : 0 < s) (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hxStar : IsMinOn f Set.univ xStar) :
    (fun t : ℝ ↦ sInf ((fun u ↦ ‖gradient f (X u)‖ ^ 2) '' Set.Icc 0 t)) =o[Filter.atTop]
      (fun t : ℝ ↦ 1 / t ^ 3) := by
  have hcont := continuousOn_highResMirrorLyapunov xStar zStar hsol.1 hsol.2.1
    hf_diff hσ hφ_str hφ_diff
  choose E' hE_deriv hE_le using fun t (ht : 0 < t) ↦
    highResMirrorLyapunov_deriv_le hsol hf_conv hf_diff hσ hφ_str hφ_diff hs.le hzStar ht
  let d : ℝ → ℝ := fun t ↦ if ht : 0 < t then E' t ht else 0
  refine sInf_image_Icc_isLittleO_inv_pow (E' := d) (by omega : 1 ≤ 3)
    (by positivity : 0 < σ * Real.sqrt s)
    hcont (fun t ht ↦ ?_) (fun u _ ↦ sq_nonneg _) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [highResMirrorLyapunov_apply]
    have hf_nn : 0 ≤ f (X t) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (X t)))
    have hb_nn : 0 ≤ bregmanDivergence (conjugateReal φ) (Z t) zStar :=
      bregmanDivergence_conjugateReal_nonneg hσ hφ_str hφ_diff (Z t) zStar
    positivity
  · simp only [d, ht, ↓reduceDIte]; exact hE_deriv t ht
  · simp only [d, ht, ↓reduceDIte]
    exact (hE_le t ht).trans_eq (by ring : -t ^ 2 * σ * Real.sqrt s * ‖gradient f (X t)‖ ^ 2 =
      -(σ * Real.sqrt s) * t ^ (3 - 1) * ‖gradient f (X t)‖ ^ 2)

/-! ### Section 3.2 & Appendix B.1: Unconstrained discrete accelerated mirror descent -/

/-- **Theorem 4** (`\label{thm:4}`, Appendix B.1 `\label{sec:thm4}`): Along any sequence `(x, z)`
solving the unconstrained discrete accelerated mirror-descent recursion
(`IsUnconstrainedAccelMirrorSeq σ s f φ x z`) with convex `L`-smooth `f` (`0 < L`),
differentiable `σ`-strongly convex `φ` (`0 < σ`), step size `0 < s ≤ 1 / L`, and global
minimizer `x^* = ∇φ^*(z^*)`, the Lyapunov potential
`unconstrainedAccelLyapunov σ s f φ xStar zStar x z` satisfies
`ℰ(k + 1) - ℰ(k) ≤ -((k + 1)(k + 2) σ s^2 / 2) ‖∇f(x_k)‖^2`. -/
theorem unconstrainedAccelLyapunov_sub_le {L σ s : ℝ} {f φ : H → ℝ} {xStar zStar : H}
    {x z : ℕ → H} (hseq : IsUnconstrainedAccelMirrorSeq σ s f φ x z)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hσ : 0 < σ) (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hxStar : IsMinOn f Set.univ xStar) (k : ℕ) :
    unconstrainedAccelLyapunov σ s f φ xStar zStar x z (k + 1) -
        unconstrainedAccelLyapunov σ s f φ xStar zStar x z k ≤
      -(((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * s ^ 2 / 2) * ‖gradient f (x k)‖ ^ 2 := by
  have hf_diff : Differentiable ℝ f := fun w ↦ (hf_lip.hasFDerivAt w).differentiableAt
  have hgrad_xStar : gradient f xStar = 0 := gradient_eq_zero_of_isMinOn hf_diff hxStar
  have hco_f := sub_le_inner_sub_half_mul_norm_grad_sub_sq (inv_pos.mpr hL) hf_conv
    (by simpa only [inv_inv] using hf_lip)
  have hconj_lip := hasLipschitzGrad_conjugateReal_of_differentiable hσ hφ_str hφ_diff
  have hfd_zStar : HasFDerivAt (conjugateReal φ)
      (InnerProductSpace.toDual ℝ H (gradient (conjugateReal φ) zStar)) zStar :=
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_conjugateReal_of_differentiable hσ hφ_str hφ_diff zStar)
  set a : ℝ := (k : ℝ) + 1
  set b : ℝ := (k : ℝ) + 2
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  -- Step 1: Decompose ℰ(k + 1) - ℰ(k) into I + II + III.
  have hstep1 : unconstrainedAccelLyapunov σ s f φ xStar zStar x z (k + 1) -
      unconstrainedAccelLyapunov σ s f φ xStar zStar x z k =
      a * b * σ * s * (f (x (k + 1)) - f (x k)) +
        2 * b * σ * s * (f (x (k + 1)) - f xStar) +
        4 * (conjugateReal φ (z (k + 2)) - conjugateReal φ (z (k + 1)) -
          ⟪xStar, z (k + 2) - z (k + 1)⟫_ℝ) := by
    rw [unconstrainedAccelLyapunov_apply, unconstrainedAccelLyapunov_apply,
      hfd_zStar.bregmanDivergence_eq (z (k + 2)), hfd_zStar.bregmanDivergence_eq (z (k + 1)),
      hzStar]
    simp only [InnerProductSpace.toDual_apply_apply, inner_sub_right]
    push_cast
    dsimp only [a, b]
    ring
  -- Step 2a: Bound I using L-smooth co-coercivity of f and s ≤ 1 / L.
  have hI : a * b * σ * s * (f (x (k + 1)) - f (x k)) ≤
      a * b * σ * s * ⟪gradient f (x (k + 1)), x (k + 1) - x k⟫_ℝ -
        (a * b * σ * s ^ 2 / 2) * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 := by
    have h1 := hco_f (x (k + 1)) (x k)
    rw [real_inner_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a * b * σ * s)
    have hs_inv : s ≤ L⁻¹ := by rwa [one_div] at hs_le
    have h3 : (a * b * σ * s ^ 2 / 2) * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 ≤
        a * b * σ * s * ((L⁻¹ / 2) * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2) := by
      have hcoef : a * b * σ * s ^ 2 / 2 ≤ a * b * σ * s * (L⁻¹ / 2) := by
        have hmul := mul_le_mul_of_nonneg_left hs_inv
          (by positivity : 0 ≤ a * b * σ * s / 2)
        linarith
      calc (a * b * σ * s ^ 2 / 2) * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2
          ≤ (a * b * σ * s * (L⁻¹ / 2)) * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = a * b * σ * s * ((L⁻¹ / 2) * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2) := by
            ring
    linarith
  -- Step 2b: Bound II using L-smooth co-coercivity of f at x^* and ∇f(x^*) = 0.
  have hII : 2 * b * σ * s * (f (x (k + 1)) - f xStar) ≤
      2 * b * σ * s * ⟪gradient f (x (k + 1)), x (k + 1) - xStar⟫_ℝ -
        b * σ * s ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2 := by
    have h1 := hco_f (x (k + 1)) xStar
    rw [hgrad_xStar, sub_zero, real_inner_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * b * σ * s)
    have hs_inv : s ≤ L⁻¹ := by rwa [one_div] at hs_le
    have h3 : b * σ * s ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2 ≤
        2 * b * σ * s * ((L⁻¹ / 2) * ‖gradient f (x (k + 1))‖ ^ 2) := by
      have hcoef : b * σ * s ^ 2 ≤ 2 * b * σ * s * (L⁻¹ / 2) := by
        have hmul := mul_le_mul_of_nonneg_left hs_inv (by positivity : 0 ≤ b * σ * s)
        linarith
      calc b * σ * s ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2
          ≤ (2 * b * σ * s * (L⁻¹ / 2)) * ‖gradient f (x (k + 1))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = 2 * b * σ * s * ((L⁻¹ / 2) * ‖gradient f (x (k + 1))‖ ^ 2) := by ring
    linarith
  -- Step 2c: Bound III using σ⁻¹-smoothness of φ^* and z_{k+2} - z_{k+1}.
  have hz_step : z (k + 2) - z (k + 1) = -((b * σ * s / 2) • gradient f (x (k + 1))) := by
    have hz1 := (hseq (k + 1)).1
    push_cast at hz1
    have hcast : (k : ℝ) + 1 + 1 = b := by dsimp only [b]; ring
    rw [hcast] at hz1
    rw [hz1]
    abel
  have hIII : 4 * (conjugateReal φ (z (k + 2)) - conjugateReal φ (z (k + 1)) -
      ⟪xStar, z (k + 2) - z (k + 1)⟫_ℝ) ≤
      -2 * b * σ * s *
          ⟪gradient f (x (k + 1)), gradient (conjugateReal φ) (z (k + 1)) - xStar⟫_ℝ +
        (b ^ 2 * σ * s ^ 2 / 2) * ‖gradient f (x (k + 1))‖ ^ 2 := by
    have hdesc := le_add_fderiv_add_div_two (L := σ⁻¹) convex_univ
      (fun w _ ↦ (hconj_lip.hasFDerivAt w).hasFDerivWithinAt)
      (fun u _ v _ ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        have hsub : (innerSL ℝ (gradient (conjugateReal φ) u) -
            innerSL ℝ (gradient (conjugateReal φ) v)) w =
            ⟪gradient (conjugateReal φ) u - gradient (conjugateReal φ) v, w⟫_ℝ := by
          simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
        rw [hsub, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hconj_lip.lipschitz u v) (norm_nonneg w)))
      (mem_univ (z (k + 2))) (mem_univ (z (k + 1)))
    rw [innerSL_apply_apply] at hdesc
    have hIII1 : 4 * ⟪z (k + 2) - z (k + 1), gradient (conjugateReal φ) (z (k + 1)) - xStar⟫_ℝ =
        -2 * b * σ * s *
          ⟪gradient f (x (k + 1)), gradient (conjugateReal φ) (z (k + 1)) - xStar⟫_ℝ := by
      rw [hz_step, inner_neg_left, inner_smul_left, conj_trivial]
      ring
    have hIII2 : 4 * (σ⁻¹ / 2 * ‖z (k + 2) - z (k + 1)‖ ^ 2) =
        (b ^ 2 * σ * s ^ 2 / 2) * ‖gradient f (x (k + 1))‖ ^ 2 := by
      rw [hz_step, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      field_simp [hσ.ne']
      ring
    have hmul4 : 4 * (conjugateReal φ (z (k + 2)) - conjugateReal φ (z (k + 1)) -
        ⟪xStar, z (k + 2) - z (k + 1)⟫_ℝ) ≤
        4 * ⟪z (k + 2) - z (k + 1), gradient (conjugateReal φ) (z (k + 1)) - xStar⟫_ℝ +
          4 * (σ⁻¹ / 2 * ‖z (k + 2) - z (k + 1)‖ ^ 2) := by
      have hinner_diff : ⟪gradient (conjugateReal φ) (z (k + 1)), z (k + 2) - z (k + 1)⟫_ℝ -
          ⟪xStar, z (k + 2) - z (k + 1)⟫_ℝ =
          ⟪z (k + 2) - z (k + 1), gradient (conjugateReal φ) (z (k + 1)) - xStar⟫_ℝ := by
        simp only [inner_sub_right, inner_sub_left, real_inner_comm _ (z (k + 2) - z (k + 1))]
        ring
      linarith
    linarith
  -- Step 3: Combine I + II + III and cancel inner-product cross terms.
  have hcomb_vec : a • (x (k + 1) - x k) + (2 : ℝ) • (x (k + 1) - xStar) =
      (2 : ℝ) • (gradient (conjugateReal φ) (z (k + 1)) - xStar) -
        (a * s) • gradient f (x k) := by
    have hx_rec := (hseq k).2
    have ha2 : (k : ℝ) + 3 = a + 2 := by dsimp only [a]; ring
    rw [ha2] at hx_rec
    calc a • (x (k + 1) - x k) + (2 : ℝ) • (x (k + 1) - xStar)
        = (a + 2) • x (k + 1) - a • x k - (2 : ℝ) • xStar := by module
      _ = ((2 : ℝ) • gradient (conjugateReal φ) (z (k + 1)) +
            a • (x k - s • gradient f (x k))) - a • x k - (2 : ℝ) • xStar := by rw [hx_rec]
      _ = (2 : ℝ) • (gradient (conjugateReal φ) (z (k + 1)) - xStar) -
            (a * s) • gradient f (x k) := by module
  have hinner_cancel : a * b * σ * s * ⟪gradient f (x (k + 1)), x (k + 1) - x k⟫_ℝ +
      2 * b * σ * s * ⟪gradient f (x (k + 1)), x (k + 1) - xStar⟫_ℝ =
      2 * b * σ * s *
          ⟪gradient f (x (k + 1)), gradient (conjugateReal φ) (z (k + 1)) - xStar⟫_ℝ -
        a * b * σ * s ^ 2 * ⟪gradient f (x (k + 1)), gradient f (x k)⟫_ℝ := by
    have h1 := congrArg (fun v ↦ b * σ * s * ⟪gradient f (x (k + 1)), v⟫_ℝ) hcomb_vec
    simp only [inner_add_right, inner_sub_right, inner_smul_right] at h1
    calc a * b * σ * s * ⟪gradient f (x (k + 1)), x (k + 1) - x k⟫_ℝ +
          2 * b * σ * s * ⟪gradient f (x (k + 1)), x (k + 1) - xStar⟫_ℝ
        = b * σ * s * (a * (⟪gradient f (x (k + 1)), x (k + 1)⟫_ℝ -
              ⟪gradient f (x (k + 1)), x k⟫_ℝ) +
            2 * (⟪gradient f (x (k + 1)), x (k + 1)⟫_ℝ -
              ⟪gradient f (x (k + 1)), xStar⟫_ℝ)) := by
          rw [inner_sub_right, inner_sub_right]; ring
      _ = b * σ * s * (2 * (⟪gradient f (x (k + 1)), gradient (conjugateReal φ) (z (k + 1))⟫_ℝ -
              ⟪gradient f (x (k + 1)), xStar⟫_ℝ) -
            a * s * ⟪gradient f (x (k + 1)), gradient f (x k)⟫_ℝ) := h1
      _ = 2 * b * σ * s *
            ⟪gradient f (x (k + 1)), gradient (conjugateReal φ) (z (k + 1)) - xStar⟫_ℝ -
          a * b * σ * s ^ 2 * ⟪gradient f (x (k + 1)), gradient f (x k)⟫_ℝ := by
          rw [inner_sub_right]; ring
  have hnorm_expand : -(a * b * σ * s ^ 2 / 2) *
      ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 =
      -(a * b * σ * s ^ 2 / 2) * ‖gradient f (x (k + 1))‖ ^ 2 +
        a * b * σ * s ^ 2 * ⟪gradient f (x (k + 1)), gradient f (x k)⟫_ℝ -
        (a * b * σ * s ^ 2 / 2) * ‖gradient f (x k)‖ ^ 2 := by
    rw [norm_sub_sq_real]
    ring
  have hcoef_next : -(a * b * σ * s ^ 2 / 2) * ‖gradient f (x (k + 1))‖ ^ 2 -
      b * σ * s ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2 +
      (b ^ 2 * σ * s ^ 2 / 2) * ‖gradient f (x (k + 1))‖ ^ 2 =
      -(b * σ * s ^ 2 / 2) * ‖gradient f (x (k + 1))‖ ^ 2 := by
    have hba : b = a + 1 := by dsimp only [a, b]; ring
    rw [hba]
    ring
  have hdrop_next : 0 ≤ (b * σ * s ^ 2 / 2) * ‖gradient f (x (k + 1))‖ ^ 2 := by positivity
  linarith

/-- **Unlabelled Corollary after Theorem 4, Part 1** (mirror.tex L367–376): Under Theorem 4's
hypotheses, the primal suboptimality along `(x, z)` satisfies
`f (x k) - f xStar ≤ (2 * σ * s * (f (x 0) - f xStar) + 4 * D_{\varphi^*}(z_1, z^*)) /`
`((k + 1)(k + 2)\sigma s)` for every `k : ℕ`. -/
theorem unconstrainedAccel_sub_le {L σ s : ℝ} {f φ : H → ℝ} {xStar zStar : H}
    {x z : ℕ → H} (hseq : IsUnconstrainedAccelMirrorSeq σ s f φ x z)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hσ : 0 < σ) (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hxStar : IsMinOn f Set.univ xStar) (k : ℕ) :
    f (x k) - f xStar ≤
      (2 * σ * s * (f (x 0) - f xStar) + 4 * bregmanDivergence (conjugateReal φ) (z 1) zStar) /
        (((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * s) := by
  have hanti : Antitone (unconstrainedAccelLyapunov σ s f φ xStar zStar x z) :=
    antitone_nat_of_succ_le fun i ↦ by
      have hstep := unconstrainedAccelLyapunov_sub_le hseq hL hf_conv hf_lip hσ hφ_str hφ_diff
        hs_pos hs_le hzStar hxStar i
      have hnn : 0 ≤ (((i : ℝ) + 1) * ((i : ℝ) + 2) * σ * s ^ 2 / 2) * ‖gradient f (x i)‖ ^ 2 := by
        positivity
      linarith
  have hEk_le_E0 : unconstrainedAccelLyapunov σ s f φ xStar zStar x z k ≤
      unconstrainedAccelLyapunov σ s f φ xStar zStar x z 0 := hanti (Nat.zero_le k)
  have hE0 : unconstrainedAccelLyapunov σ s f φ xStar zStar x z 0 =
      2 * σ * s * (f (x 0) - f xStar) + 4 * bregmanDivergence (conjugateReal φ) (z 1) zStar := by
    rw [unconstrainedAccelLyapunov_apply]
    push_cast
    ring
  have hbreg_nn : 0 ≤ bregmanDivergence (conjugateReal φ) (z (k + 1)) zStar :=
    bregmanDivergence_conjugateReal_nonneg hσ hφ_str hφ_diff (z (k + 1)) zStar
  have hmul_le : (f (x k) - f xStar) * (((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * s) ≤
      2 * σ * s * (f (x 0) - f xStar) + 4 * bregmanDivergence (conjugateReal φ) (z 1) zStar := by
    rw [unconstrainedAccelLyapunov_apply] at hEk_le_E0
    linarith
  exact (le_div_iff₀ (by positivity)).mpr hmul_le

/-- **Unlabelled Corollary after Theorem 4, Part 2** (mirror.tex L367–386): Under Theorem 4's
hypotheses, the running minimum of squared gradient norms along `x` satisfies
`min_{0 ≤ i ≤ k} ‖∇f(x_i)‖^2 = o(1 / k^3)` as `k → ∞`. -/
theorem unconstrainedAccel_min_grad_norm_sq_isLittleO {L σ s : ℝ} {f φ : H → ℝ}
    {xStar zStar : H} {x z : ℕ → H} (hseq : IsUnconstrainedAccelMirrorSeq σ s f φ x z)
    (hL : 0 < L) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hσ : 0 < σ) (hφ_str : StrongConvexOn Set.univ σ φ) (hφ_diff : Differentiable ℝ φ)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L)
    (hzStar : gradient (conjugateReal φ) zStar = xStar)
    (hxStar : IsMinOn f Set.univ xStar) :
    (fun k : ℕ ↦ (Finset.Iic k).inf' Finset.nonempty_Iic (fun i ↦ ‖gradient f (x i)‖ ^ 2))
      =o[Filter.atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 3) := by
  refine inf'_Iic_isLittleO_inv_pow (E := unconstrainedAccelLyapunov σ s f φ xStar zStar x z)
    (p := 2) (c := σ * s ^ 2 / 2) (by positivity)
    (fun k ↦ ?_) (fun i ↦ sq_nonneg _) ⟨0, fun i _ ↦ ?_⟩
  · rw [unconstrainedAccelLyapunov_apply]
    have hf_nn : 0 ≤ f (x k) - f xStar := sub_nonneg.mpr (hxStar (mem_univ (x k)))
    have hb_nn : 0 ≤ bregmanDivergence (conjugateReal φ) (z (k + 1)) zStar :=
      bregmanDivergence_conjugateReal_nonneg hσ hφ_str hφ_diff (z (k + 1)) zStar
    positivity
  · have hstep := unconstrainedAccelLyapunov_sub_le hseq hL hf_conv hf_lip hσ hφ_str hφ_diff
      hs_pos hs_le hzStar hxStar i
    have hi_sq : (i : ℝ) ^ 2 ≤ ((i : ℝ) + 1) * ((i : ℝ) + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have hmul : (σ * s ^ 2 / 2) * (i : ℝ) ^ 2 * ‖gradient f (x i)‖ ^ 2 ≤
        (((i : ℝ) + 1) * ((i : ℝ) + 2) * σ * s ^ 2 / 2) * ‖gradient f (x i)‖ ^ 2 := by
      have h1 : (σ * s ^ 2 / 2) * (i : ℝ) ^ 2 ≤
          ((i : ℝ) + 1) * ((i : ℝ) + 2) * σ * s ^ 2 / 2 := by
        have h2 := mul_le_mul_of_nonneg_left hi_sq (by positivity : 0 ≤ σ * s ^ 2 / 2)
        linarith
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith

end HighResAndUnconstrained

end Papers.arxiv_2308_03242
