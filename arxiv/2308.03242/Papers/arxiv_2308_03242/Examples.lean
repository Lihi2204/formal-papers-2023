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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Intended-Domain Non-Vacuity Witnesses for `arXiv:2308.03242v1`

Constructive joint-satisfiability witnesses on the two-dimensional real Euclidean space
`EuclideanSpace ℝ (Fin 2)` with quadratic mirror potential $\varphi(x) = \frac{1}{2}\|x\|^2$ and
quadratic objective $f(x) = \frac{1}{2}\|x\|^2$, confirming non-vacuity of the continuous-time,
discrete-time, constrained, and higher-order trajectory predicates in `Defs.lean`.

## Main declarations

- `E2`, `quadPot`, `unitBall2`: two-dimensional Euclidean carrier, quadratic potential, and closed
  unit ball.
- `quadPot_strongConvexOn`, `quadPot_isPthStronglyConvex_two`, `quadPot_hasLipschitzGrad`:
  strong convexity, second-order strong convexity, and Lipschitz-gradient witnesses.
- `conjugateReal_quadPot`, `gradient_conjugateReal_quadPot`: explicit Fenchel conjugate and
  mirror map on `E2`.
- `exists_mirrorMapSeq_E2`, `exists_mirrorFlowSol_E2`, `exists_unconstrainedAccelMirrorSeq_E2`,
  `exists_constrainedAccelMirrorSeq_E2`, `exists_higherOrderMirrorSeq_E2`: non-degenerate
  trajectory witnesses on `E2`.
- `highResMirrorLyapunov_deriv_counterexample_of_missing_sqrt_s` and
  `constrainedAccelLyapunov_sub_counterexample_of_missing_sigma`: concrete counterexamples
  showing why $\sqrt{s}$ in Theorem 3 and $\sigma$ in Theorem 5 cannot be omitted.

## Source correspondence

- Sanity and non-vacuity instantiations for `IsMirrorMapSeq`, `IsMirrorFlowSol`,
  `IsUnconstrainedAccelMirrorSeq`, `IsConstrainedAccelMirrorSeq`, `IsNesterovAccelMirrorSeq`,
  `IsPthStronglyConvex`, `IsHigherOrderAccelStep`, and `IsHigherOrderMirrorSeq`
  (`mirror.tex`, Sections 2–3).

## Formalization Notes

- `highResMirrorLyapunov_deriv_counterexample_of_missing_sqrt_s` witnesses that omitting $\sqrt{s}$
  from the dissipation rate in `\label{thm:3}` (`mirror.tex` L319) fails at $s = 1/4, \sigma = 1,
  t = 1$.
- `constrainedAccelLyapunov_sub_counterexample_of_missing_sigma` witnesses that omitting $\sigma$
  from the dissipation factor in `\label{thm:5}` (`mirror.tex` L403) fails at $\sigma = 1/10,
  L = 1, s = 1/2, k = 0$.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2308_03242

/-- Two-dimensional real Euclidean space $\mathbb{R}^2$. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Standard quadratic potential / objective $\varphi(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^2$.
-/
noncomputable def quadPot (x : E2) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Closed Euclidean unit ball $\{x \in \mathbb{R}^2 \mid \|x\| \le 1\}$. -/
noncomputable def unitBall2 : Set E2 := Metric.closedBall 0 1

/-- Definitional unfolding of `quadPot`. -/
theorem quadPot_def (x : E2) : quadPot x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

/-- `quadPot` has Fréchet derivative `innerSL ℝ x` at every $x \in \mathbb{R}^2$. -/
theorem hasFDerivAt_quadPot (x : E2) : HasFDerivAt quadPot (innerSL ℝ x) x := by
  have h : quadPot = fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl
  rw [h]
  exact hasFDerivAt_half_norm_sq x

/-- `quadPot` is everywhere Fréchet differentiable on $\mathbb{R}^2$. -/
theorem differentiable_quadPot : Differentiable ℝ quadPot :=
  fun x ↦ (hasFDerivAt_quadPot x).differentiableAt

/-- The Hilbert-space gradient of `quadPot` is the identity map. -/
@[simp] theorem gradient_quadPot (x : E2) : gradient quadPot x = x := by
  have hfd : HasFDerivAt quadPot (InnerProductSpace.toDual ℝ E2 x) x := by
    convert hasFDerivAt_quadPot x using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- `quadPot` has $1$-Lipschitz gradient on $\mathbb{R}^2$. -/
theorem quadPot_hasLipschitzGrad : TauCeti.HasLipschitzGrad 1 quadPot (gradient quadPot) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_quadPot]; exact hasFDerivAt_quadPot x
  · simp

/-- `quadPot` is $1$-strongly convex on $\mathbb{R}^2$. -/
theorem quadPot_strongConvexOn : StrongConvexOn Set.univ 1 quadPot := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hasFDerivAt_quadPot x).hasFDerivWithinAt)]
  intro x _ y _
  rw [quadPot_def, quadPot_def, innerSL_apply_apply]
  have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [hnorm, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- `quadPot` is globally convex on $\mathbb{R}^2$. -/
theorem quadPot_convexOn : ConvexOn ℝ Set.univ quadPot :=
  (quadPot_strongConvexOn.strictConvexOn zero_lt_one).convexOn

/-- `quadPot` is $1$-strongly convex of order $p = 2$ on $\mathbb{R}^2$. -/
theorem quadPot_isPthStronglyConvex_two : IsPthStronglyConvex 2 1 quadPot := by
  rw [isPthStronglyConvex_iff]
  refine ⟨le_rfl, zero_lt_one, quadPot_convexOn, differentiable_quadPot, fun x y ↦ ?_⟩
  have h : quadPot = fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl
  rw [h, bregmanDivergence_half_norm_sq]
  norm_num

/-- The real Legendre–Fenchel conjugate of `quadPot` equals `quadPot`. -/
theorem conjugateReal_quadPot (z : E2) : conjugateReal quadPot z = quadPot z := by
  have h := conjugateReal_gradient_eq quadPot_convexOn differentiable_quadPot z
  rw [gradient_quadPot, real_inner_self_eq_norm_sq, quadPot_def] at h
  rw [quadPot_def]
  linarith

/-- The mirror map $\nabla \varphi^*$ of `quadPot` is the identity on $\mathbb{R}^2$. -/
@[simp] theorem gradient_conjugateReal_quadPot (z : E2) :
    gradient (conjugateReal quadPot) z = z := by
  have h := gradient_conjugateReal_gradient zero_lt_one quadPot_strongConvexOn
    differentiable_quadPot z
  rwa [gradient_quadPot] at h

private lemma single_zero_ne_zero : (EuclideanSpace.single 0 (1 : ℝ) : E2) ≠ 0 := by
  intro h0
  have h := congrArg (fun v : E2 ↦ v.ofLp 0) h0
  simp at h

/-- Non-degenerate discrete mirror-map trajectory on $\mathbb{R}^2$ with $x_0 = e_0 \neq 0$ and
$s = 1/2$. -/
theorem exists_mirrorMapSeq_E2 :
    ∃ x z : ℕ → E2, x 0 ≠ 0 ∧ IsMirrorMapSeq 1 (1 / 2) quadPot quadPot x z := by
  let x₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨fun k ↦ (1 / 2 : ℝ) ^ k • x₀, fun k ↦ (1 / 2 : ℝ) ^ k • x₀, ?_, ?_⟩
  · simp [x₀]
  · rw [isMirrorMapSeq_iff]
    refine ⟨by simp, fun k ↦ ⟨?_, by simp⟩⟩
    rw [gradient_quadPot, pow_succ']
    module

/-- Non-degenerate continuous-time mirror-flow trajectory on $\mathbb{R}^2$ starting at
$x_0 = e_0 \neq 0$. -/
theorem exists_mirrorFlowSol_E2 :
    ∃ (x₀ : E2) (X Z : ℝ → E2), x₀ ≠ 0 ∧ IsMirrorFlowSol 1 quadPot quadPot x₀ x₀ X Z := by
  let x₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨x₀, fun t ↦ Real.exp (-t) • x₀, fun t ↦ Real.exp (-t) • x₀, single_zero_ne_zero, ?_⟩
  rw [isMirrorFlowSol_iff]
  refine ⟨by simp, by simp, by simp, fun t _ ↦ ⟨by simp, ?_⟩⟩
  rw [gradient_quadPot, one_smul]
  have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id t).neg
    have hd2 := (Real.hasDerivAt_exp (-t)).comp t hd1
    simpa [Function.comp_def] using hd2
  simpa [neg_smul] using hd.smul_const x₀

private noncomputable def unaccelStepE2 : ℕ → E2 × E2
  | 0 => (EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ))
  | k + 1 =>
      let prev := unaccelStepE2 k
      let zNext := prev.2 - (((k : ℝ) + 1) * 1 * (1 / 2) / 2) • prev.1
      let xNext := (1 / ((k : ℝ) + 3)) •
        ((2 : ℝ) • zNext + ((k : ℝ) + 1) • (prev.1 - (1 / 2 : ℝ) • prev.1))
      (xNext, zNext)

/-- Non-degenerate unconstrained discrete accelerated mirror-descent trajectory on $\mathbb{R}^2$
starting at $x_0 = e_0 \neq 0$. -/
theorem exists_unconstrainedAccelMirrorSeq_E2 :
    ∃ x z : ℕ → E2, x 0 ≠ 0 ∧ IsUnconstrainedAccelMirrorSeq 1 (1 / 2) quadPot quadPot x z := by
  refine ⟨fun k ↦ (unaccelStepE2 k).1, fun k ↦ (unaccelStepE2 k).2, ?_, ?_⟩
  · simp [unaccelStepE2]
  · intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    dsimp only [unaccelStepE2]
    rw [gradient_quadPot, gradient_conjugateReal_quadPot]
    refine ⟨rfl, ?_⟩
    rw [smul_smul, mul_one_div_cancel hk_pos.ne', one_smul]

/-- Joint feasibility witness on the closed unit ball `unitBall2 ⊆ ℝ²` for both Nesterov's
primal recursion and the dual mirror-map recursion. -/
theorem exists_constrainedAccelMirrorSeq_E2 :
    ∃ x y z : ℕ → E2,
      IsNesterovAccelMirrorSeq unitBall2 1 (1 / 2) quadPot quadPot x y z ∧
        IsConstrainedAccelMirrorSeq unitBall2 1 (1 / 2) quadPot quadPot x y z := by
  have h0_mem : (0 : E2) ∈ unitBall2 := by simp [unitBall2]
  have hmin0 : IsMinOn quadPot unitBall2 0 := by
    intro w _
    change quadPot 0 ≤ quadPot w
    rw [quadPot_def, quadPot_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hsc_ball : StrongConvexOn unitBall2 1 quadPot :=
    ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦
      quadPot_strongConvexOn.2 (mem_univ x) (mem_univ y) ha hb hab⟩
  have hgrad0 : gradient (constrainedConjugateReal unitBall2 quadPot) 0 = 0 :=
    (gradient_constrainedConjugateReal_zero_of_isMinOn Metric.isClosed_closedBall
      hsc_ball differentiable_quadPot.continuous.continuousOn zero_lt_one h0_mem hmin0).1
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_⟩
  · rw [isNesterovAccelMirrorSeq_iff]
    refine ⟨h0_mem, hmin0, rfl, fun k ↦ ⟨h0_mem, ?_, h0_mem, ?_, by simp⟩⟩
    · intro w _
      change (1 / 2 : ℝ) * ⟪gradient quadPot 0, 0 - 0⟫_ℝ + (1 / 2 : ℝ) * ‖0 - 0‖ ^ 2 ≤
        (1 / 2 : ℝ) * ⟪gradient quadPot 0, w - 0⟫_ℝ + (1 / 2 : ℝ) * ‖w - 0‖ ^ 2
      rw [gradient_quadPot]
      simp only [inner_zero_left, mul_zero, zero_add, sub_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖w‖)
    · intro w _
      change (1 / (1 * (1 / 2 : ℝ))) * quadPot 0 +
          ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * (quadPot 0 + ⟪gradient quadPot 0, 0 - 0⟫_ℝ) ≤
        (1 / (1 * (1 / 2 : ℝ))) * quadPot w +
          ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * (quadPot 0 + ⟪gradient quadPot 0, w - 0⟫_ℝ)
      rw [quadPot_def, quadPot_def]
      simp only [gradient_quadPot, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero, Finset.sum_const_zero]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / (1 * (1 / 2)))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖w‖))
  · rw [isConstrainedAccelMirrorSeq_iff]
    refine ⟨hgrad0.symm, h0_mem, fun k ↦ ⟨by simp, h0_mem, ?_, by simp [hgrad0]⟩⟩
    intro w _
    change (1 / 2 : ℝ) * ⟪gradient quadPot 0, w⟫_ℝ + (1 / 2 : ℝ) * ‖w - 0‖ ^ 2 ≥
      (1 / 2 : ℝ) * ⟪gradient quadPot 0, 0⟫_ℝ + (1 / 2 : ℝ) * ‖0 - 0‖ ^ 2
    rw [gradient_quadPot]
    simp only [inner_zero_left, mul_zero, zero_add, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖w‖)

private noncomputable def hoStepE2 : ℕ → E2 × E2 × StrongDual ℝ E2
  | 0 => (EuclideanSpace.single 0 (1 : ℝ), (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ),
      innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ)))
  | k + 1 =>
      let prev := hoStepE2 k
      let xNext := ((2 : ℝ) / ((k : ℝ) + 2)) • banachConjugateGrad quadPot prev.2.2 +
        ((k : ℝ) / ((k : ℝ) + 2)) • prev.2.1
      let yNext := (1 / 2 : ℝ) • xNext
      let zNext := prev.2.2 - ((1 / 4 : ℝ) * 1 * 2 * risingFactorial (k + 1) 1) •
        fderiv ℝ quadPot yNext
      (xNext, yNext, zNext)

/-- Non-degenerate second-order ($p = 2$) higher-order mirror-descent witness on $\mathbb{R}^2$
with $x_0 = e_0 \neq 0$, $C = 1/4$, $M = 1/2$, $s = 1$. -/
theorem exists_higherOrderMirrorSeq_E2 :
    ∃ (x y : ℕ → E2) (z : ℕ → StrongDual ℝ E2),
      x 0 ≠ 0 ∧ IsHigherOrderMirrorSeq 2 (1 / 4) 1 quadPot quadPot x y z ∧
        IsHigherOrderAccelStep 2 (1 / 2) 1 quadPot x y := by
  let x₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have hmax0 : IsMaxOn (fun u : E2 ↦ innerSL ℝ x₀ u - quadPot u) Set.univ x₀ := by
    intro u _
    change innerSL ℝ x₀ u - quadPot u ≤ innerSL ℝ x₀ x₀ - quadPot x₀
    rw [quadPot_def, quadPot_def, innerSL_apply_apply, innerSL_apply_apply]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖u - x₀‖ ^ 2 := by positivity
    have hnorm : ‖u - x₀‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪x₀, u⟫_ℝ + ‖x₀‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [hnorm] at hsq
    rw [real_inner_self_eq_norm_sq]
    linarith
  have huniq0 : ∀ v : E2,
      IsMaxOn (fun u : E2 ↦ innerSL ℝ x₀ u - quadPot u) Set.univ v → v = x₀ := by
    intro v hv
    have hle : innerSL ℝ x₀ x₀ - quadPot x₀ ≤ innerSL ℝ x₀ v - quadPot v := hv (mem_univ x₀)
    rw [quadPot_def, quadPot_def, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq] at hle
    have hnorm : ‖v - x₀‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪x₀, v⟫_ℝ + ‖x₀‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hzero : ‖v - x₀‖ ^ 2 ≤ 0 := by linarith
    have h0 : ‖v - x₀‖ = 0 := by nlinarith [norm_nonneg (v - x₀)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hgrad_z0 : banachConjugateGrad quadPot (innerSL ℝ x₀) = x₀ :=
    banachConjugateGrad_eq_of_isMaxOn_unique hmax0 huniq0
  refine ⟨fun k ↦ (hoStepE2 k).1, fun k ↦ (hoStepE2 k).2.1, fun k ↦ (hoStepE2 k).2.2, ?_, ?_, ?_⟩
  · simp [hoStepE2]
  · rw [isHigherOrderMirrorSeq_iff]
    refine ⟨?_, fun k ↦ ⟨by dsimp [hoStepE2], by dsimp [hoStepE2]⟩⟩
    simpa [hoStepE2, x₀] using hgrad_z0
  · intro k
    have hy : (hoStepE2 k).2.1 = (1 / 2 : ℝ) • (hoStepE2 k).1 := by
      cases k with
      | zero => rfl
      | succ k => rfl
    dsimp only
    rw [hy]
    have hfd : fderiv ℝ quadPot ((1 / 2 : ℝ) • (hoStepE2 k).1) =
        innerSL ℝ ((1 / 2 : ℝ) • (hoStepE2 k).1) :=
      (hasFDerivAt_quadPot _).fderiv
    rw [hfd, innerSL_apply_apply]
    have hnorm_fd : ‖innerSL ℝ ((1 / 2 : ℝ) • (hoStepE2 k).1)‖ =
        ‖(1 / 2 : ℝ) • (hoStepE2 k).1‖ := innerSL_apply_norm ℝ _
    rw [hnorm_fd]
    norm_num
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [sq_nonneg ‖(hoStepE2 k).1‖]

/-- Counterexample showing that the factor $\sqrt{s}$ in Theorem 3 (`\label{thm:3}`,
`mirror.tex` L319) cannot be omitted: for $f(x) = 9\|x\|^2$ ($L = 18$),
$\varphi(x) = \frac{1}{2}\|x\|^2$ ($\sigma = 1$), $s = 1/4$, $x_0 = e_0 \neq 0$, and the exact
trajectory $X(t) = e^{-3t} x_0$, $Z(t) = (3t + 1) e^{-3t} x_0$, `IsHighResMirrorODESol` holds,
yet at $t = 1$ we have $\dot{\mathcal{E}}(1) = -180 e^{-6} > -324 e^{-6} =
-t^2 \sigma \|\nabla f(X(1))\|^2$. -/
theorem highResMirrorLyapunov_deriv_counterexample_of_missing_sqrt_s :
    ∃ (f : E2 → ℝ) (x₀ : E2) (X Z : ℝ → E2) (E' : ℝ),
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧ IsMinOn f Set.univ 0 ∧
      IsHighResMirrorODESol 1 (1 / 4) f quadPot x₀ x₀ X Z ∧
      HasDerivAt (highResMirrorLyapunov 1 f quadPot 0 0 X Z) E' 1 ∧
      -(1 : ℝ) ^ 2 * 1 * ‖gradient f (X 1)‖ ^ 2 < E' := by
  let f : E2 → ℝ := fun x ↦ 9 * ‖x‖ ^ 2
  let x₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  let X : ℝ → E2 := fun t ↦ Real.exp (-3 * t) • x₀
  let Z : ℝ → E2 := fun t ↦ ((3 * t + 1) * Real.exp (-3 * t)) • x₀
  have hf_fderiv : ∀ x : E2, HasFDerivAt f (innerSL ℝ ((18 : ℝ) • x)) x := by
    intro x
    have h1 : HasFDerivAt (fun z : E2 ↦ (18 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2))
        ((18 : ℝ) • innerSL ℝ x) x := (hasFDerivAt_half_norm_sq x).const_mul (18 : ℝ)
    have heq : (fun z : E2 ↦ (18 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) = f := by
      ext z; dsimp [f]; ring
    rw [heq] at h1
    convert h1 using 1
    ext v; simp [innerSL_apply_apply]
  have hf_diff : Differentiable ℝ f := fun x ↦ (hf_fderiv x).differentiableAt
  have hf_grad : ∀ x : E2, gradient f x = (18 : ℝ) • x := by
    intro x
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ E2 ((18 : ℝ) • x)) x := by
      convert hf_fderiv x using 1
      ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have h18 : ConvexOn ℝ Set.univ (fun x : E2 ↦ (18 : ℝ) * quadPot x) :=
      quadPot_convexOn.smul (by norm_num : (0 : ℝ) ≤ 18)
    convert h18 using 1
    ext x; dsimp [f, quadPot]; ring
  have hf_min : IsMinOn f Set.univ 0 := fun x _ ↦ by
    change f 0 ≤ f x; dsimp [f]; simp
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd_exp :
      ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (-3 * u)) (-3 * Real.exp (-3 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ -3 * u) (-3) t := by
      simpa using (hasDerivAt_id t).const_mul (-3 : ℝ)
    have h2 := (Real.hasDerivAt_exp (-3 * t)).comp t h1
    simpa [Function.comp_def, mul_comm] using h2
  have hsol : IsHighResMirrorODESol 1 (1 / 4) f quadPot x₀ x₀ X Z := by
    rw [isHighResMirrorODESol_iff]
    refine ⟨?_, ?_, by simp [X], by simp [Z], by simp, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        continuous_const).continuousOn
    · exact (((continuous_const.mul continuous_id).add continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul
        continuous_const |>.continuousOn
    · exact ((hd_exp t).smul_const x₀).differentiableAt
    · have hlin : HasDerivAt (fun u : ℝ ↦ 3 * u + 1) 3 t := by
        simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).add_const (1 : ℝ)
      have hprod := hlin.mul (hd_exp t)
      have hcoef : 3 * Real.exp (-3 * t) + (3 * t + 1) * (-3 * Real.exp (-3 * t)) =
          -((t * 1 / 2) * (18 * Real.exp (-3 * t))) := by ring
      rw [hcoef] at hprod
      have hvec := hprod.smul_const x₀
      convert hvec using 1
      dsimp [X]; rw [hf_grad, smul_smul, smul_smul, neg_smul]; congr 1; ring_nf
    · have hvec := (hd_exp t).smul_const x₀
      convert hvec using 1
      dsimp [X, Z]
      rw [gradient_conjugateReal_quadPot, hf_grad, hsqrt, smul_smul, smul_smul, ← sub_smul,
        smul_smul, ← sub_smul]
      congr 1
      field_simp [ht.ne']
      ring
  have hLyap_eq : highResMirrorLyapunov 1 f quadPot 0 0 X Z =
      fun t : ℝ ↦ (27 * t ^ 2 + 12 * t + 2) * Real.exp (-6 * t) := by
    ext t
    rw [highResMirrorLyapunov_apply]
    have hb : bregmanDivergence (conjugateReal quadPot) (Z t) 0 =
        (1 / 2 : ℝ) * ‖Z t‖ ^ 2 := by
      have hceq : conjugateReal quadPot = fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
        ext z; rw [conjugateReal_quadPot, quadPot_def]
      rw [hceq, bregmanDivergence_half_norm_sq, sub_zero]
    rw [hb]
    dsimp [f, X, Z]
    rw [norm_smul, norm_smul, hx₀_norm, mul_one, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_eq_abs]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, mul_one, sq_abs]
    have hexp2 : Real.exp (-3 * t) ^ 2 = Real.exp (-6 * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    calc t ^ 2 * (9 * Real.exp (-3 * t) ^ 2) +
            4 * (1 / 2 * ((3 * t + 1) * Real.exp (-3 * t)) ^ 2)
        = (27 * t ^ 2 + 12 * t + 2) * Real.exp (-3 * t) ^ 2 := by ring
      _ = (27 * t ^ 2 + 12 * t + 2) * Real.exp (-6 * t) := by rw [hexp2]
  have hd_Lyap : HasDerivAt (highResMirrorLyapunov 1 f quadPot 0 0 X Z)
      (-180 * Real.exp (-6)) 1 := by
    rw [hLyap_eq]
    have hsq1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) 2 (1 : ℝ) := by
      have hfd := ((hasFDerivAt_half_norm_sq (1 : ℝ)).const_mul (2 : ℝ)).hasDerivAt
      have heq : (fun z : ℝ ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) = fun u : ℝ ↦ u ^ 2 := by
        ext z; simp only [Real.norm_eq_abs, sq_abs]; ring
      rw [heq] at hfd
      convert hfd using 1
      simp [innerSL_apply_apply]
    have hp : HasDerivAt (fun u : ℝ ↦ 27 * u ^ 2 + 12 * u + 2) (27 * 2 + 12) 1 := by
      simpa using ((hsq1.const_mul (27 : ℝ)).add
        ((hasDerivAt_id (1 : ℝ)).const_mul (12 : ℝ))).add_const (2 : ℝ)
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-6 * u)) (-6 * Real.exp (-6 * 1)) 1 := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -6 * u) (-6) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_mul (-6 : ℝ)
      have h2 := (Real.hasDerivAt_exp (-6 * 1)).comp (1 : ℝ) h1
      simpa [Function.comp_def, mul_comm] using h2
    have hprod := hp.mul he
    convert hprod using 1
    ring_nf
  refine ⟨f, x₀, X, Z, -180 * Real.exp (-6), hf_conv, hf_diff, hf_min, hsol, hd_Lyap, ?_⟩
  dsimp [X]
  rw [hf_grad, norm_smul, norm_smul, hx₀_norm, mul_one, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hexp2 : Real.exp (-3 * 1) ^ 2 = Real.exp (-6) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hexp_pos : 0 < Real.exp (-6) := Real.exp_pos _
  calc -(1 : ℝ) ^ 2 * (18 * (Real.exp (-3 * 1) * 1)) ^ 2
      = -324 * Real.exp (-3 * 1) ^ 2 := by ring
    _ = -324 * Real.exp (-6) := by rw [hexp2]
    _ < -180 * Real.exp (-6) := by linarith

private noncomputable def cSeqStep : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 1, 1 / 10)
  | k + 1 =>
      let prev := cSeqStep k
      let zNext := prev.2.2 - (((k : ℝ) + 1) * (1 / 10) * (1 / 2) / 2) * prev.1
      let yNext := (1 / 2 : ℝ) * prev.1
      let xNext := (((k : ℝ) + 1) / ((k : ℝ) + 3)) * yNext +
        (2 / ((k : ℝ) + 3)) * (10 * zNext)
      (xNext, yNext, zNext)

/-- Counterexample showing that the strong-convexity factor $\sigma$ in Theorem 5
(`\label{thm:5}`, `mirror.tex` L403 vs Appendix B.2 L663) cannot be omitted: on $C = \mathbb{R}$
with $f(x) = \frac{1}{2}x^2$ ($L = 1$), $\varphi(x) = \frac{1}{20}x^2$ ($\sigma = 1/10$),
$s = 1/2$, $x_0 = y_0 = 1$, $z_0 = 1/10$, we have $\mathcal{E}(1) - \mathcal{E}(0) = -3/40 >
-1/8 = -\frac{(0+1)(0+2)(1 - Ls)}{2}\|y_1 - x_0\|^2$. -/
theorem constrainedAccelLyapunov_sub_counterexample_of_missing_sigma :
    ∃ (f φ : ℝ → ℝ) (x y z : ℕ → ℝ),
      ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      StrongConvexOn Set.univ (1 / 10) φ ∧ ContinuousOn φ Set.univ ∧
      IsConstrainedAccelMirrorSeq Set.univ (1 / 10) (1 / 2) f φ x y z ∧
      gradient (constrainedConjugateReal Set.univ φ) 0 = 0 ∧
      -(((0 : ℝ) + 1) * ((0 : ℝ) + 2) * (1 - 1 * (1 / 2)) / 2) * ‖y 1 - x 0‖ ^ 2 <
        constrainedAccelLyapunov Set.univ (1 / 10) (1 / 2) f φ 0 0 y z 1 -
          constrainedAccelLyapunov Set.univ (1 / 10) (1 / 2) f φ 0 0 y z 0 := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  let φ : ℝ → ℝ := fun x ↦ (1 / 20 : ℝ) * x ^ 2
  have hf_fderiv : ∀ x : ℝ, HasFDerivAt f (innerSL ℝ x) x := by
    intro x
    have heq : (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = f := by
      ext z; dsimp [f]; simp only [sq_abs]
    rw [← heq]
    exact hasFDerivAt_half_norm_sq x
  have hφ_fderiv : ∀ x : ℝ, HasFDerivAt φ (innerSL ℝ ((1 / 10 : ℝ) * x)) x := by
    intro x
    have h1 := (hasFDerivAt_half_norm_sq x).const_mul (1 / 10 : ℝ)
    have heq : (fun z : ℝ ↦ (1 / 10 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) = φ := by
      ext z; dsimp [φ]; simp only [sq_abs]; ring
    rw [heq] at h1
    convert h1 using 1
    ext; simp [innerSL_apply_apply]
  have hf_grad : ∀ x : ℝ, gradient f x = x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hf_fderiv x)).gradient
  have hφ_grad : ∀ x : ℝ, gradient φ x = (1 / 10 : ℝ) * x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hφ_fderiv x)).gradient
  have hf_lip : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf_grad]; exact hf_fderiv x
    · rw [hf_grad, hf_grad, one_mul]
  have hφ_str : StrongConvexOn Set.univ (1 / 10) φ := by
    rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun x _ ↦ (hφ_fderiv x).hasFDerivWithinAt)]
    intro x _ y _
    dsimp [φ]
    simp only [conj_trivial, sq_abs]
    nlinarith [sq_nonneg (x - y)]
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun x _ ↦ (hf_fderiv x).hasFDerivWithinAt)]
    intro x _ y _
    dsimp [f]
    simp only [conj_trivial]
    nlinarith [sq_nonneg (x - y)]
  have hφ_diff : Differentiable ℝ φ := fun x ↦ (hφ_fderiv x).differentiableAt
  have hconj_grad : ∀ w : ℝ, gradient (constrainedConjugateReal Set.univ φ) w = 10 * w := by
    intro w
    rw [constrainedConjugateReal_univ]
    have h := gradient_conjugateReal_gradient (by norm_num : (0 : ℝ) < 1 / 10) hφ_str hφ_diff
      (10 * w)
    rw [hφ_grad] at h
    convert h using 2; ring
  have hconj_val : ∀ w : ℝ, constrainedConjugateReal Set.univ φ w = 5 * w ^ 2 := by
    intro w
    rw [constrainedConjugateReal_univ]
    have h := conjugateReal_gradient_eq
      ((hφ_str.strictConvexOn (by norm_num : (0 : ℝ) < 1 / 10)).convexOn) hφ_diff (10 * w)
    rw [hφ_grad] at h
    have hw : (1 / 10 : ℝ) * (10 * w) = w := by ring
    rw [hw, conjugateReal_def] at h
    rw [conjugateReal_def]
    dsimp [φ] at h ⊢
    simp only [conj_trivial] at h
    linarith
  let x : ℕ → ℝ := fun k ↦ (cSeqStep k).1
  let y : ℕ → ℝ := fun k ↦ (cSeqStep k).2.1
  let z : ℕ → ℝ := fun k ↦ (cSeqStep k).2.2
  have hseq : IsConstrainedAccelMirrorSeq Set.univ (1 / 10) (1 / 2) f φ x y z := by
    rw [isConstrainedAccelMirrorSeq_iff]
    refine ⟨?_, mem_univ _, fun k ↦ ⟨?_, mem_univ _, ?_, ?_⟩⟩
    · dsimp [x, z, cSeqStep]; rw [hconj_grad]; norm_num
    · dsimp [x, z, cSeqStep]; rw [hf_grad]
    · intro w _
      dsimp [x, y, cSeqStep]
      rw [hf_grad]
      simp only [conj_trivial, sq_abs]
      nlinarith [sq_nonneg (w - (1 / 2 : ℝ) * (cSeqStep k).1)]
    · dsimp [x, y, z, cSeqStep]
      rw [hconj_grad]
  have hconj0 : gradient (constrainedConjugateReal Set.univ φ) 0 = 0 := by
    rw [hconj_grad]; norm_num
  refine ⟨f, φ, x, y, z, hf_conv, hf_lip, hφ_str, hφ_diff.continuous.continuousOn, hseq,
    hconj0, ?_⟩
  rw [constrainedAccelLyapunov_apply, constrainedAccelLyapunov_apply]
  have hb0 : bregmanDivergence (constrainedConjugateReal Set.univ φ) (z 0) 0 = 1 / 20 := by
    have hga : HasGradientAt (constrainedConjugateReal Set.univ φ) 0 (0 : ℝ) := by
      have hga' := hasGradientAt_constrainedConjugateReal Set.univ_nonempty isClosed_univ hφ_str
        hφ_diff.continuous.continuousOn (by norm_num : (0 : ℝ) < 1 / 10) 0
      rwa [hconj0] at hga'
    rw [hga.hasFDerivAt.bregmanDivergence_eq (z 0), hconj_val, hconj_val]
    dsimp [z, cSeqStep]; norm_num
  have hb1 : bregmanDivergence (constrainedConjugateReal Set.univ φ) (z 1) 0 = 9 / 320 := by
    have hga : HasGradientAt (constrainedConjugateReal Set.univ φ) 0 (0 : ℝ) := by
      have hga' := hasGradientAt_constrainedConjugateReal Set.univ_nonempty isClosed_univ hφ_str
        hφ_diff.continuous.continuousOn (by norm_num : (0 : ℝ) < 1 / 10) 0
      rwa [hconj0] at hga'
    rw [hga.hasFDerivAt.bregmanDivergence_eq (z 1), hconj_val, hconj_val]
    dsimp [z, cSeqStep]; norm_num
  rw [hb0, hb1]
  dsimp [f, x, y, cSeqStep]
  norm_num

end Papers.arxiv_2308_03242
