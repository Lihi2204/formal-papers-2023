module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yesom Park, Chang hoon Song, Jooyoung Hahn,
   Myungjoo Kang, "ReSDF: Redistancing Implicit Surfaces using Neural Networks",
   arXiv:2305.08174 (v1), https://arxiv.org/abs/2305.08174v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_08174.LossOptimality
public import Papers.arxiv_2305_08174.NumericalConsiderations

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2305.08174v1`

This module provides compiling counterexamples on genuine Euclidean carriers demonstrating why
sharp regularity, domain-geometry, parameter-range, and sign hypotheses are required in
Proposition 2 (`prop:HJB`, `main.tex:352-357`), the singularity-regularizing step (`main.tex:303,
349, 358`), and Theorem 1 (`appen:analysis`, `appendix.tex:3-5`) of Park, Song, Hahn, and Kang,
*ReSDF: Redistancing Implicit Surfaces using Neural Networks* (`arXiv:2305.08174v1`):

1. **Non-convex domain in Proposition 2 (`counterexample_prop_hjb_nonconvex`)**: on
   `puncturedDiskDomain` ($\Omega = B(0, 3) \setminus \overline{B((3/2, 0), 1/4)} \subset
   \mathbb{R}^2$) with compact circle $\Gamma = S^1(0, 2) \subset \Omega$ and
   $\phi(x) = \|x\| - 2$, $u = \mathrm{signedDistance}\,\phi\,\Gamma$ is differentiable at
   $x = (1, 0) \in \Omega$, yet the signed normal ray $s(t) = x - t\,\mathrm{sgn}(u(x))\nabla u(x)$
   exits $\Omega$ at $t = 1/2 \in [0, |u(x)|)$.
2. **Step size $\eta > 1$ in $\mathcal{L}_{\mathrm{RS}}$ (`counterexample_eta_gt_one`)**: on the
   open convex domain $\Omega = B(0, 3) \subset \mathbb{R}^2$ with $\Gamma = S^1(0, 1)$ and
   $\eta = 5/2 > 0$, at $x = (2, 0) \in \Omega$ the step $x - \eta u(x)\nabla u(x) = (-1/2, 0)$
   crosses the medial axis into the opposite radial direction, so
   $\nabla u(x - \eta u(x)\nabla u(x)) = (-1, 0) \ne (1, 0) = \nabla u(x)$.
3. **Sign-flip non-uniqueness in Theorem 1 (`totalLoss_neg_pair`,
   `counterexample_theorem_one_sign_flip`)**: $\mathcal{L}(u, V)$ is invariant under
   $(u, V) \mapsto (-u, -V)$, so $(-u, -\nabla u)$ is also a global minimizer with zero loss even
   though $-u \ne u$ everywhere on $\Omega \setminus \Gamma$.
4. **Discontinuous zero-loss minimizer in Theorem 1 (`counterexample_theorem_one_discontinuous`)**:
   on $\Omega = (-2, 2) \subset \mathbb{R}$ with $\phi(x) = x^2 - 1$, $\Gamma = \{-1, 1\}$, and
   $\eta = 1/2$, a piecewise affine pair $(\tilde{u}, \tilde{V})$ with a jump discontinuity at
   $x = 1/2$ satisfies
   `totalLoss volume Ω φ (1 / 2) u_tilde V_tilde = 0` and $\|\tilde{V}\| = 1$ everywhere, yet
   $|\tilde{u}(x)| = x + 1 \ne 1 - x = d(x, \Gamma)$ on the positive-measure interval $(0, 1/2)$.

## Main declarations

- `puncturedDiskDomain`, `counterexample_prop_hjb_nonconvex`: Proposition 2 requires ray/domain
  convexity.
- `counterexample_eta_gt_one`: $\mathcal{L}_{\mathrm{RS}}$ gradient invariance requires $\eta < 1$.
- `totalLoss_neg_pair`, `counterexample_theorem_one_sign_flip`: Theorem 1 requires the sign
  condition `\label{eq:sign_cond}`.
- `counterexample_theorem_one_discontinuous`: Theorem 1 requires Lipschitz/Sobolev regularity
  of $u^*$.

## Source correspondence

Compiled source: `main.tex` and `appendix.tex`
(`arXiv:2305.08174v1`):

- `\label{prop:HJB}` (`main.tex:352-357`): `counterexample_prop_hjb_nonconvex`.
- `\label{eq:total}`, `\label{eq:loss3}` (`main.tex:297-303, 349, 358`):
  `counterexample_eta_gt_one`.
- `\label{appen:analysis}` (`appendix.tex:3-5`): `totalLoss_neg_pair`,
  `counterexample_theorem_one_sign_flip`, `counterexample_theorem_one_discontinuous`.

## Formalization Notes

See `README.md#formalization-notes` for full discussion of these four discrepancies.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2305_08174

/-! ### Helper Lemmas for Radial Distance Gradients on $\mathbb{R}^2$ -/

section RadialHelpers

/-- Point `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def r2Point (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

lemma r2Point_def (a b : ℝ) : r2Point a b = WithLp.toLp 2 ![a, b] := by rfl

private lemma r2Point_zero (a b : ℝ) : r2Point a b 0 = a := rfl

private lemma r2Point_one (a b : ℝ) : r2Point a b 1 = b := rfl

private lemma norm_r2Point_one_zero : ‖r2Point 1 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [r2Point_zero, r2Point_one]

private lemma norm_r2Point_scale (c : ℝ) : ‖r2Point c 0‖ = |c| := by
  have heq : r2Point c 0 = c • r2Point 1 0 := by
    ext i; fin_cases i <;> simp [r2Point_zero, r2Point_one]
  rw [heq, norm_smul, Real.norm_eq_abs, norm_r2Point_one_zero, mul_one]

private lemma hasGradientAt_norm_r2 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - 0‖ ^ 2)
      ((2 : ℝ) • (x - 0)) x := TauCeti.hasGradientAt_norm_sq_sub 0 x
  simp only [sub_zero] at hsq
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 hnx.ne')
  have hcomp := hsqrt.comp_hasGradientAt (g := fun y ↦ ‖y‖ ^ 2) hsq
  have hfun : (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ := by
    funext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq hnx.le, smul_smul] at hcomp
  convert hcomp using 1
  congr 1; field_simp [hnx.ne']

private lemma hasGradientAt_norm_sub_const_r2 (r : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ - r) (‖x‖⁻¹ • x) x := by
  have h : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ + (-r)) (‖x‖⁻¹ • x) x :=
    (hasGradientAt_norm_r2 hx).add_const (-r)
  simpa only [sub_eq_add_neg] using h

private lemma gradient_norm_sub_const_r2 (r : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ - r) x = ‖x‖⁻¹ • x :=
  (hasGradientAt_norm_sub_const_r2 r hx).gradient

end RadialHelpers

/-! ### Counterexample 1: Non-Convex Domain in Proposition 2 (`prop:HJB`) -/

section NonConvexDomain

/-- Open punctured disk
$\Omega = B(0, 3) \setminus \overline{B((3/2, 0), 1/4)} \subset \mathbb{R}^2$:
an open connected domain containing the compact circle $\Gamma = S^1(0, 2)$. -/
noncomputable def puncturedDiskDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 3 \ Metric.closedBall (r2Point (3 / 2) 0) (1 / 4)

/-- Counterexample to Proposition 2 (`prop:HJB`, `main.tex:352-357`) without domain convexity:
$\Omega = \mathrm{puncturedDiskDomain}$ is open and contains the compact circle
$\Gamma = S^1(0, 2) = \{y \in \Omega \mid \|y\| - 2 = 0\}$, and
$u = \mathrm{signedDistance}\,\phi\,\Gamma$ is differentiable at $x = (1, 0) \in \Omega$, yet the
signed normal ray $s(t) = x - t\,\mathrm{sgn}(u(x))\nabla u(x)$ exits $\Omega$ at
$t = 1/2 \in [0, |u(x)|)$. -/
theorem counterexample_prop_hjb_nonconvex :
    let Ω := puncturedDiskDomain
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ - 2
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 2
    let x : EuclideanSpace ℝ (Fin 2) := r2Point 1 0
    IsOpen Ω ∧ IsCompact Γ ∧ Γ.Nonempty ∧ Γ = zeroLevelSet Ω φ ∧
      x ∈ Ω ∧ DifferentiableAt ℝ (signedDistance φ Γ) x ∧
      (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x| ∧
      normalRaySigned (signedDistance φ Γ) x (1 / 2) ∉ Ω := by
  intro Ω φ Γ x
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hΓ_comp : IsCompact Γ := isCompact_sphere 0 2
  have hΓ_ne : Γ.Nonempty := ⟨r2Point 2 0, by
    simp [Γ, norm_r2Point_scale]⟩
  have hΓ_sub_Ω : Γ ⊆ Ω := by
    intro y hy
    have hny : ‖y‖ = 2 := by simpa [Γ, Metric.mem_sphere, dist_zero_right] using hy
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, hny]
      norm_num
    · simp only [Metric.mem_closedBall, dist_eq_norm, not_le]
      have h1 : ‖y‖ - ‖r2Point (3 / 2) 0‖ ≤ ‖y - r2Point (3 / 2) 0‖ := norm_sub_norm_le _ _
      have h2 : ‖r2Point (3 / 2) 0‖ = 3 / 2 := by
        rw [norm_r2Point_scale]; norm_num
      linarith
  have hΓ_eq : Γ = zeroLevelSet Ω φ := by
    ext y
    simp only [Γ, Metric.mem_sphere, dist_zero_right, mem_zeroLevelSet_iff, φ, sub_eq_zero]
    exact ⟨fun h ↦ ⟨hΓ_sub_Ω (by simpa [Γ, Metric.mem_sphere, dist_zero_right] using h), h⟩,
      fun h ↦ h.2⟩
  have hx_norm : ‖x‖ = 1 := norm_r2Point_one_zero
  have hxΩ : x ∈ Ω := by
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, hx_norm]
      norm_num
    · simp only [Metric.mem_closedBall, dist_eq_norm, not_le]
      have hsub : x - r2Point (3 / 2) 0 = r2Point (-1 / 2) 0 := by
        ext i
        fin_cases i
        · simp [x, r2Point_zero]; norm_num
        · simp [x, r2Point_one]
      rw [hsub, norm_r2Point_scale]
      norm_num
  have hu_eq : ∀ y : EuclideanSpace ℝ (Fin 2), signedDistance φ Γ y = ‖y‖ - 2 := by
    intro y
    rw [signedDistance_apply, infDist_sphere_zero_eq (by norm_num : (0 : ℝ) < 2) y]
    rcases lt_trichotomy (‖y‖ - 2) 0 with hlt | h0 | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · simp [h0]
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx_norm; norm_num at hx_norm
  have hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x := by
    have heq : signedDistance φ Γ = fun y ↦ ‖y‖ - 2 := funext hu_eq
    rw [heq]
    exact (hasGradientAt_norm_sub_const_r2 2 hx_ne).differentiableAt
  have hgrad_x : gradient (signedDistance φ Γ) x = x := by
    have heq : signedDistance φ Γ = fun y ↦ ‖y‖ - 2 := funext hu_eq
    rw [heq, gradient_norm_sub_const_r2 2 hx_ne, hx_norm, inv_one, one_smul]
  have hux : signedDistance φ Γ x = -1 := by rw [hu_eq, hx_norm]; norm_num
  have ht : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) |signedDistance φ Γ x| := by
    rw [hux]; norm_num
  have hray_eq : normalRaySigned (signedDistance φ Γ) x (1 / 2) = r2Point (3 / 2) 0 := by
    rw [normalRaySigned_apply, hux, hgrad_x, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
    ext i
    fin_cases i
    · simp [x, r2Point_zero]; norm_num
    · simp [x, r2Point_one]
  have hnotΩ : normalRaySigned (signedDistance φ Γ) x (1 / 2) ∉ Ω := by
    rw [hray_eq]
    intro hm
    exact hm.2 (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))
  exact ⟨hΩ_open, hΓ_comp, hΓ_ne, hΓ_eq, hxΩ, hdiff, ht, hnotΩ⟩

end NonConvexDomain

/-! ### Counterexample 2: Step Size $\eta > 1$ in $\mathcal{L}_{\mathrm{RS}}$ (`main.tex:303`) -/

section EtaGreaterThanOne

/-- Counterexample showing that the step-size parameter $\eta > 0$ in $\mathcal{L}_{\mathrm{RS}}$
(`main.tex:303, 349`) must satisfy $\eta < 1$: on the open convex domain
$\Omega = B(0, 3) \subset \mathbb{R}^2$ with $\Gamma = S^1(0, 1)$ and $\eta = 5 / 2$, at
$x = (2, 0) \in \Omega$, $x - \eta u(x)\nabla u(x) = (-1/2, 0)$ jumps past the center of the circle
so $\nabla u(x - \eta u(x)\nabla u(x)) = (-1, 0) \ne (1, 0) = \nabla u(x)$. -/
theorem counterexample_eta_gt_one :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 3
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ - 1
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let η : ℝ := 5 / 2
    let x : EuclideanSpace ℝ (Fin 2) := r2Point 2 0
    IsOpen Ω ∧ Convex ℝ Ω ∧ IsCompact Γ ∧ Γ.Nonempty ∧ Γ = zeroLevelSet Ω φ ∧
      0 < η ∧ x ∈ Ω ∧ DifferentiableAt ℝ (signedDistance φ Γ) x ∧
      gradient (signedDistance φ Γ)
          (x - (η * signedDistance φ Γ x) • gradient (signedDistance φ Γ) x) ≠
        gradient (signedDistance φ Γ) x := by
  intro Ω φ Γ η x
  have hΓ_comp : IsCompact Γ := isCompact_sphere 0 1
  have hΓ_ne : Γ.Nonempty := ⟨r2Point 1 0, by
    simp [Γ, norm_r2Point_one_zero]⟩
  have hΓ_eq : Γ = zeroLevelSet Ω φ := by
    ext y
    simp only [Γ, Ω, Metric.mem_sphere, Metric.mem_ball, dist_zero_right, mem_zeroLevelSet_iff,
      φ, sub_eq_zero]
    exact ⟨fun h ↦ ⟨by linarith, h⟩, fun h ↦ h.2⟩
  have hu_eq : ∀ y : EuclideanSpace ℝ (Fin 2), signedDistance φ Γ y = ‖y‖ - 1 := by
    intro y
    rw [signedDistance_apply, infDist_sphere_zero_eq one_pos y]
    rcases lt_trichotomy (‖y‖ - 1) 0 with hlt | h0 | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · simp [h0]
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]
  have hx_norm : ‖x‖ = 2 := by rw [norm_r2Point_scale]; norm_num
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx_norm; norm_num at hx_norm
  have hdiff : DifferentiableAt ℝ (signedDistance φ Γ) x := by
    rw [show signedDistance φ Γ = fun y ↦ ‖y‖ - 1 from funext hu_eq]
    exact (hasGradientAt_norm_sub_const_r2 1 hx_ne).differentiableAt
  have hgrad_x : gradient (signedDistance φ Γ) x = r2Point 1 0 := by
    rw [show signedDistance φ Γ = fun y ↦ ‖y‖ - 1 from funext hu_eq,
      gradient_norm_sub_const_r2 1 hx_ne, hx_norm]
    ext i
    fin_cases i
    · simp [x, r2Point_zero]
    · simp [x, r2Point_one]
  have hux : signedDistance φ Γ x = 1 := by rw [hu_eq, hx_norm]; norm_num
  let y : EuclideanSpace ℝ (Fin 2) := r2Point (-1 / 2) 0
  have hstep : x - (η * signedDistance φ Γ x) • gradient (signedDistance φ Γ) x = y := by
    rw [hux, hgrad_x]
    ext i
    fin_cases i
    · simp [x, y, η, r2Point_zero]; norm_num
    · simp [x, y, r2Point_one]
  have hy_norm : ‖y‖ = 1 / 2 := by rw [norm_r2Point_scale]; norm_num
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
  have hgrad_y : gradient (signedDistance φ Γ) y = r2Point (-1) 0 := by
    rw [show signedDistance φ Γ = fun z ↦ ‖z‖ - 1 from funext hu_eq,
      gradient_norm_sub_const_r2 1 hy_ne, hy_norm]
    ext i
    fin_cases i
    · simp [y, r2Point_zero]; norm_num
    · simp [y, r2Point_one]
  have hne : gradient (signedDistance φ Γ)
      (x - (η * signedDistance φ Γ x) • gradient (signedDistance φ Γ) x) ≠
      gradient (signedDistance φ Γ) x := by
    rw [hstep, hgrad_y, hgrad_x]
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [r2Point_zero] at h0
    norm_num at h0
  refine ⟨Metric.isOpen_ball, convex_ball 0 3, hΓ_comp, hΓ_ne, hΓ_eq,
    by norm_num, ?_, hdiff, hne⟩
  simp only [Ω, Metric.mem_ball, dist_zero_right, hx_norm]
  norm_num

end EtaGreaterThanOne

/-! ### Counterexample 3: Sign-Flip Invariance & Discontinuous Minimizers in Theorem 1 -/

section TheoremOneCounterexamples

/-- Exact sign-flip symmetry of `totalLoss`: $\mathcal{L}(-u, -V) = \mathcal{L}(u, V)$ for every
$(u, V)$. -/
theorem totalLoss_neg_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (Ω : Set E) (φ : E → ℝ) (η : ℝ)
    (u : E → ℝ) (V : E → E) :
    totalLoss μ Ω φ η (-u) (-V) = totalLoss μ Ω φ η u V := by
  simp only [totalLoss_def, lossGM_def, lossSP_def, lossRS_def]
  congr 1
  · congr 1
    · refine lintegral_congr fun x ↦ ?_
      rw [TauCeti.gradient_neg]
      simp only [Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    · refine lintegral_congr fun x ↦ ?_
      simp only [Pi.neg_apply, neg_smul, smul_neg, neg_neg]
  · refine lintegral_congr fun x ↦ ?_
    simp only [Pi.neg_apply, mul_neg, neg_smul, smul_neg, neg_neg, neg_sub_neg, norm_sub_rev]

/-- Counterexample showing Theorem 1 (`appen:analysis`, `appendix.tex:3-5`) fails without the sign
condition `\label{eq:sign_cond}`: on $\Omega = B(0, 2) \subset \mathbb{R}^2$ with
$\Gamma = S^1(0, 1)$ and $\eta = 1 / 2$, the negated pair $(-u, -\nabla u)$ is also `1`-Lipschitz,
vanishes on $\Gamma$, and achieves `totalLoss = 0`, yet $-u(x) \ne u(x)$ everywhere on
$\Omega \setminus \Gamma$. -/
theorem counterexample_theorem_one_sign_flip :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ - 1
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let u := signedDistance φ Γ
    totalLoss volume Ω φ (1 / 2) (-u) (-gradient u) = 0 ∧
      ∀ x ∈ Ω \ Γ, (-u) x ≠ u x := by
  intro Ω φ Γ u
  have hΓ_comp : IsCompact Γ := isCompact_sphere 0 1
  have hΓ_ne : Γ.Nonempty := ⟨r2Point 1 0, by
    simp [Γ, norm_r2Point_one_zero]⟩
  have hΓ_eq : Γ = zeroLevelSet Ω φ := by
    ext y
    simp only [Γ, Ω, Metric.mem_sphere, Metric.mem_ball, dist_zero_right, mem_zeroLevelSet_iff,
      φ, sub_eq_zero]
    exact ⟨fun h ↦ ⟨by linarith, h⟩, fun h ↦ h.2⟩
  have hφ_cont : ContinuousOn φ Ω := (continuous_norm.sub continuous_const).continuousOn
  have hloss : totalLoss volume Ω φ (1 / 2) (-u) (-gradient u) = 0 := by
    rw [totalLoss_neg_pair]
    exact totalLoss_signedDistance_eq_zero Metric.isOpen_ball (convex_ball 0 2) hφ_cont
      hΓ_comp hΓ_ne hΓ_eq (by norm_num) (by norm_num)
  refine ⟨hloss, fun x hx ↦ ?_⟩
  have hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0 := fun y hy ↦ by
    rw [hΓ_eq, mem_zeroLevelSet_iff, and_iff_right hy]
  have hx0 : u x ≠ 0 := by
    intro h0
    exact hx.2 ((signedDistance_eq_zero_iff hΓ_ne hΓ_comp.isClosed (hΓ_iff x hx.1)).mp h0)
  simp only [Pi.neg_apply, ne_eq]
  intro hneg
  exact hx0 (by linarith)

/-- Counterexample showing Theorem 1 (`appen:analysis`, `appendix.tex:3-5`) fails without
Lipschitz/Sobolev regularity on $u^*$: on $\Omega = (-2, 2) \subset \mathbb{R}$ with
$\phi(x) = x^2 - 1$, $\Gamma = \{-1, 1\}$, and $\eta = 1 / 2$, the piecewise affine function
$\tilde{u}(x) = -x - 1$ for $x < 1/2$ and $\tilde{u}(x) = x - 1$ for $x \ge 1/2$ together with
$\tilde{V}(x) = \pm 1$ vanishes on $\Gamma$, satisfies $\|\tilde{V}(x)\| = 1$ everywhere, and
achieves `totalLoss volume Ω φ (1 / 2) u_tilde V_tilde = 0`, yet
$|\tilde{u}(x)| = x + 1 \ne 1 - x = d(x, \Gamma)$ on $(0, 1/2)$. -/
theorem counterexample_theorem_one_discontinuous :
    let Ω : Set ℝ := Set.Ioo (-2) 2
    let φ : ℝ → ℝ := fun x ↦ x ^ 2 - 1
    let Γ : Set ℝ := {-1, 1}
    let u_tilde : ℝ → ℝ := fun x ↦ if x < 1 / 2 then -x - 1 else x - 1
    let V_tilde : ℝ → ℝ := fun x ↦ if x < 1 / 2 then -1 else 1
    IsOpen Ω ∧ Convex ℝ Ω ∧ IsCompact Γ ∧ Γ.Nonempty ∧ Γ = zeroLevelSet Ω φ ∧
      (∀ y ∈ Γ, u_tilde y = 0) ∧ (∀ x, ‖V_tilde x‖ = 1) ∧
      totalLoss volume Ω φ (1 / 2) u_tilde V_tilde = 0 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), |u_tilde x| ≠ Metric.infDist x Γ := by
  intro Ω φ Γ u_tilde V_tilde
  have hΓ_comp : IsCompact Γ := (isCompact_singleton (x := (1 : ℝ))).insert (-1)
  have hΓ_ne : Γ.Nonempty := ⟨-1, by simp [Γ]⟩
  have hΓ_eq : Γ = zeroLevelSet Ω φ := by
    ext x
    simp only [Γ, Ω, mem_insert_iff, mem_singleton_iff, mem_zeroLevelSet_iff, Set.mem_Ioo,
      φ, sub_eq_zero, sq_eq_one_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨by norm_num, by norm_num⟩, Or.inr rfl⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, Or.inl rfl⟩
    · rintro ⟨_, h | h⟩
      · exact Or.inr h
      · exact Or.inl h
  have hu_zero : ∀ y ∈ Γ, u_tilde y = 0 := by
    rintro y (rfl | rfl) <;> simp [u_tilde] <;> norm_num
  have hV_norm : ∀ x, ‖V_tilde x‖ = 1 := by
    intro x
    simp only [V_tilde]
    split_ifs <;> norm_num
  have h_ae_pt : ∀ x ∈ Ω, x ≠ 1 / 2 →
      gradient u_tilde x = V_tilde x ∧
      φ (x - u_tilde x • V_tilde x) = 0 ∧
      V_tilde x = V_tilde (x - (1 / 2 * u_tilde x) • V_tilde x) := by
    intro x _ hx_ne
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hev : u_tilde =ᶠ[𝓝 x] fun z : ℝ ↦ -z - 1 := by
        filter_upwards [Iio_mem_nhds hlt] with z hz
        have hzl : z < 1 / 2 := hz
        simp only [u_tilde, hzl, ↓reduceIte]
      have hder : HasDerivAt u_tilde (-1) x := by
        have h1 : HasDerivAt (fun z : ℝ ↦ -z - 1) (-1) x := by
          simpa using ((hasDerivAt_id x).neg).sub_const 1
        exact h1.congr_of_eventuallyEq hev
      have hgrad : gradient u_tilde x = -1 := by
        rw [gradient_eq_deriv']
        exact hder.deriv
      have hu_val : u_tilde x = -x - 1 := by
        simp only [u_tilde, hlt, ↓reduceIte]
      have hV_val : V_tilde x = -1 := by
        simp only [V_tilde, hlt, ↓reduceIte]
      have hstep_lt : x - (1 / 2 * u_tilde x) • V_tilde x < 1 / 2 := by
        rw [hu_val, hV_val, smul_eq_mul]
        linarith
      refine ⟨by rw [hgrad, hV_val], ?_, ?_⟩
      · rw [hu_val, hV_val, smul_eq_mul]
        dsimp [φ]
        ring
      · rw [hV_val] at hstep_lt ⊢
        dsimp only [V_tilde]
        split_ifs
        rfl
    · have hnot : ¬ x < 1 / 2 := not_lt.mpr hgt.le
      have hev : u_tilde =ᶠ[𝓝 x] fun z : ℝ ↦ z - 1 := by
        filter_upwards [Ioi_mem_nhds hgt] with z hz
        have hzn : ¬ z < 1 / 2 := not_lt.mpr hz.le
        simp only [u_tilde, hzn, ↓reduceIte]
      have hder : HasDerivAt u_tilde 1 x := by
        have h1 : HasDerivAt (fun z : ℝ ↦ z - 1) 1 x := by
          simpa using (hasDerivAt_id x).sub_const 1
        exact h1.congr_of_eventuallyEq hev
      have hgrad : gradient u_tilde x = 1 := by
        rw [gradient_eq_deriv']
        exact hder.deriv
      have hu_val : u_tilde x = x - 1 := by
        simp only [u_tilde, hnot, ↓reduceIte]
      have hV_val : V_tilde x = 1 := by
        simp only [V_tilde, hnot, ↓reduceIte]
      have hstep_ge : ¬ x - (1 / 2 * u_tilde x) • V_tilde x < 1 / 2 := by
        rw [hu_val, hV_val, smul_eq_mul]
        linarith
      refine ⟨by rw [hgrad, hV_val], ?_, ?_⟩
      · rw [hu_val, hV_val, smul_eq_mul]
        dsimp [φ]
        ring
      · rw [hV_val] at hstep_ge ⊢
        dsimp only [V_tilde]
        split_ifs
        rfl
  have hae_ne : ∀ᵐ x ∂volume.restrict Ω, x ≠ (1 / 2 : ℝ) := by
    rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
    have h0 : volume ({(1 / 2 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) h0
    simp only [mem_singleton_iff]
    by_contra hne
    exact hx (fun _ ↦ hne)
  have hloss : totalLoss volume Ω φ (1 / 2) u_tilde V_tilde = 0 := by
    rw [totalLoss_eq_zero_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [lossGM_def]
      have hae : (fun x ↦ ENNReal.ofReal (‖gradient u_tilde x - V_tilde x‖ ^ 2))
          =ᵐ[volume.restrict Ω] fun _ ↦ 0 := by
        change ∀ᵐ x ∂volume.restrict Ω,
          ENNReal.ofReal (‖gradient u_tilde x - V_tilde x‖ ^ 2) = 0
        filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, hae_ne] with x hxΩ hne
        simp [(h_ae_pt x hxΩ hne).1]
      rw [lintegral_congr_ae hae, lintegral_zero]
    · rw [lossSP_def]
      have hae : (fun x ↦ ENNReal.ofReal (|φ (x - u_tilde x • V_tilde x)| ^ 2))
          =ᵐ[volume.restrict Ω] fun _ ↦ 0 := by
        change ∀ᵐ x ∂volume.restrict Ω,
          ENNReal.ofReal (|φ (x - u_tilde x • V_tilde x)| ^ 2) = 0
        filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, hae_ne] with x hxΩ hne
        rw [(h_ae_pt x hxΩ hne).2.1]
        simp
      rw [lintegral_congr_ae hae, lintegral_zero]
    · rw [lossRS_def]
      have hae : (fun x ↦
          ENNReal.ofReal (‖V_tilde x - V_tilde (x - (1 / 2 * u_tilde x) • V_tilde x)‖ ^ 2))
          =ᵐ[volume.restrict Ω] fun _ ↦ 0 := by
        change ∀ᵐ x ∂volume.restrict Ω, ENNReal.ofReal
          (‖V_tilde x - V_tilde (x - (1 / 2 * u_tilde x) • V_tilde x)‖ ^ 2) = 0
        filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, hae_ne] with x hxΩ hne
        rw [← (h_ae_pt x hxΩ hne).2.2]
        simp
      rw [lintegral_congr_ae hae, lintegral_zero]
  refine ⟨isOpen_Ioo, convex_Ioo (-2) 2, hΓ_comp, hΓ_ne, hΓ_eq, hu_zero, hV_norm, hloss, ?_⟩
  intro x hx
  have hd_le : Metric.infDist x Γ ≤ 1 - x := by
    calc
      Metric.infDist x Γ ≤ dist x 1 := Metric.infDist_le_dist_of_mem (by simp [Γ])
      _ = |x - 1| := Real.dist_eq x 1
      _ = 1 - x := by rw [abs_of_neg (by linarith [hx.2])]; ring
  have hu_abs : |u_tilde x| = x + 1 := by
    have hlt : x < 1 / 2 := hx.2
    simp only [u_tilde, hlt, ↓reduceIte]
    rw [abs_of_neg (by linarith [hx.1])]
    ring
  linarith [hx.1]

end TheoremOneCounterexamples

end Papers.arxiv_2305_08174
