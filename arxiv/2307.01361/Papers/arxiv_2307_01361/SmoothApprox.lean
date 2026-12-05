module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_01361.ConvexConcave

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Approximation in $\mathcal{S}$ and $\mathcal{S}_0$

This module formalizes the smooth approximation lemma for functions in $\mathcal{S}$ and
$\mathcal{S}_0$ from Christof Schötz, *Quadruple Inequalities: Between Cauchy--Schwarz and
Triangle* (`arXiv:2307.01361`).

Every $\tau \in \mathcal{S}$ (respectively $\mathcal{S}_0$) is a pointwise limit of functions
$\tau_n \in \mathcal{S}^\infty$ (respectively $\mathcal{S}_0^\infty$) whose right-extended
derivatives $\tau_n'$ also converge pointwise on `[0, ∞)` to $\tau'$, and whose classical
derivatives converge pointwise on `(0, ∞)`. To ensure $C^\infty$ regularity up to the boundary
point `0` even for functions such as $\tau(x) = x^{3/2}$, the approximating derivatives are
constructed by shifting the argument by $1/(n + 1)$ and convolving with a smooth compactly
supported mollifier supported in $(-1/(2(n + 1)), 1/(2(n + 1)))$.

## Main declarations

* `IsConvexConcaveDeriv.exists_smooth_tendsto`
* `IsZeroConvexConcaveDeriv.exists_smooth_tendsto`
* `IsConvexConcaveDeriv.exists_smooth_tendsto_deriv`
* `IsZeroConvexConcaveDeriv.exists_smooth_tendsto_deriv`

## Source correspondence

* `\label{lmm:cc:molli}` (`convexconcave.tex:72–102`):
  `IsConvexConcaveDeriv.exists_smooth_tendsto`,
  `IsZeroConvexConcaveDeriv.exists_smooth_tendsto`,
  `IsConvexConcaveDeriv.exists_smooth_tendsto_deriv`,
  `IsZeroConvexConcaveDeriv.exists_smooth_tendsto_deriv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01361

open Filter MeasureTheory Set
open scoped ContDiff Convolution Topology

private noncomputable def smoothApproxBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (4 * ((n : ℝ) + 1))
  rOut := 1 / (2 * ((n : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith

private noncomputable def smoothApproxExtDeriv (τ : ℝ → ℝ) (z : ℝ) : ℝ :=
  derivWithin τ (Set.Ici 0) (max z 0)

private noncomputable def smoothApproxDeriv (τ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((smoothApproxBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (smoothApproxExtDeriv τ)) (x + 1 / ((n : ℝ) + 1))

private noncomputable def smoothApprox (τ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  τ 0 + ∫ t in (0 : ℝ)..x, smoothApproxDeriv τ n t

private lemma continuous_smoothApproxExtDeriv {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    Continuous (smoothApproxExtDeriv τ) := by
  change Continuous (fun z : ℝ ↦ derivWithin τ (Set.Ici 0) (max z 0))
  exact hτ.continuousOn_derivWithin.comp_continuous (continuous_id.max continuous_const)
    fun z ↦ le_max_right z 0

private lemma smoothApproxDeriv_integrable {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    (n : ℕ) (x : ℝ) :
    Integrable (fun t : ℝ ↦
      (smoothApproxBump n).normed volume t * smoothApproxExtDeriv τ (x + 1 / ((n : ℝ) + 1) - t))
      volume := by
  have hsupp : HasCompactSupport ((smoothApproxBump n).normed volume) :=
    (smoothApproxBump n).hasCompactSupport_normed
  have hg_loc : LocallyIntegrable (smoothApproxExtDeriv τ) volume :=
    (continuous_smoothApproxExtDeriv hτ).locallyIntegrable
  have hconv := hsupp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (smoothApproxBump n).continuous_normed hg_loc (x + 1 / ((n : ℝ) + 1))
  simpa only [MeasureTheory.ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul] using hconv

private lemma contDiff_smoothApproxDeriv {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothApproxDeriv τ n) := by
  have hconv : ContDiff ℝ (⊤ : ℕ∞)
      ((smoothApproxBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        smoothApproxExtDeriv τ) :=
    (smoothApproxBump n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((smoothApproxBump n).contDiff_normed (n := ⊤))
      (continuous_smoothApproxExtDeriv hτ).locallyIntegrable
  have hshift : ContDiff ℝ ∞ (fun x : ℝ ↦ x + 1 / ((n : ℝ) + 1)) :=
    contDiff_id.add contDiff_const
  exact hconv.comp hshift

private lemma smoothApproxDeriv_nonneg {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    (n : ℕ) (x : ℝ) : 0 ≤ smoothApproxDeriv τ n x := by
  change 0 ≤ ∫ t, (smoothApproxBump n).normed volume t •
    smoothApproxExtDeriv τ (x + 1 / ((n : ℝ) + 1) - t)
  refine integral_nonneg fun t ↦ ?_
  rw [smul_eq_mul]
  exact mul_nonneg ((smoothApproxBump n).nonneg_normed t)
    (hτ.derivWithin_nonneg (le_max_right _ 0))

private lemma monotone_smoothApproxDeriv {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) (n : ℕ) :
    Monotone (smoothApproxDeriv τ n) := by
  intro x y hxy
  change ∫ t, (smoothApproxBump n).normed volume t •
      smoothApproxExtDeriv τ (x + 1 / ((n : ℝ) + 1) - t) ≤
    ∫ t, (smoothApproxBump n).normed volume t •
      smoothApproxExtDeriv τ (y + 1 / ((n : ℝ) + 1) - t)
  simp_rw [smul_eq_mul]
  refine integral_mono (smoothApproxDeriv_integrable hτ n x)
    (smoothApproxDeriv_integrable hτ n y) fun t ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ ((smoothApproxBump n).nonneg_normed t)
  exact hτ.monotoneOn_derivWithin (le_max_right _ 0) (le_max_right _ 0)
    (max_le_max_right 0 (by linarith))

private lemma concaveOn_smoothApproxDeriv {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) (n : ℕ) :
    ConcaveOn ℝ (Set.Ici 0) (smoothApproxDeriv τ n) := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  let ψ : ℝ → ℝ := (smoothApproxBump n).normed volume
  have hLHS : a • smoothApproxDeriv τ n x + b • smoothApproxDeriv τ n y =
      ∫ t : ℝ, (a * (ψ t * smoothApproxExtDeriv τ (x + δ - t)) +
        b * (ψ t * smoothApproxExtDeriv τ (y + δ - t))) := by
    simp only [smoothApproxDeriv, MeasureTheory.convolution_lsmul, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((smoothApproxDeriv_integrable hτ n x).const_mul a)
        ((smoothApproxDeriv_integrable hτ n y).const_mul b)]
  have hRHS : smoothApproxDeriv τ n (a • x + b • y) =
      ∫ t : ℝ, ψ t * smoothApproxExtDeriv τ (a * x + b * y + δ - t) := by
    dsimp only [ψ, δ]
    simp only [smoothApproxDeriv, MeasureTheory.convolution_lsmul, smul_eq_mul]
  rw [hLHS, hRHS]
  refine integral_mono
    (((smoothApproxDeriv_integrable hτ n x).const_mul a).add
      ((smoothApproxDeriv_integrable hτ n y).const_mul b))
    (smoothApproxDeriv_integrable hτ n (a * x + b * y)) fun t ↦ ?_
  by_cases ht : t ∈ Function.support ψ
  · have ht_ball : t ∈ Metric.ball (0 : ℝ) (smoothApproxBump n).rOut := by
      dsimp only [ψ] at ht
      rwa [(smoothApproxBump n).support_normed_eq (μ := volume)] at ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
    have ht_lt : t < δ := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hro : (smoothApproxBump n).rOut = δ / 2 := by
        simp only [smoothApproxBump, δ]
        field_simp
      linarith [(abs_lt.mp (ht_ball.trans_eq hro)).2, show 0 < δ by dsimp [δ]; positivity]
    have hx_arg : 0 ≤ x + δ - t := by linarith
    have hy_arg : 0 ≤ y + δ - t := by linarith
    have hxy_arg : 0 ≤ a * x + b * y + δ - t := by nlinarith
    have hconc := hτ.concaveOn_derivWithin.2 hx_arg hy_arg ha hb hab
    have hcomb : a • (x + δ - t) + b • (y + δ - t) = a * x + b * y + δ - t := by
      simp only [smul_eq_mul]
      linear_combination (δ - t) * hab
    rw [hcomb] at hconc
    simp only [smoothApproxExtDeriv, max_eq_left hx_arg, max_eq_left hy_arg,
      max_eq_left hxy_arg, smul_eq_mul] at hconc ⊢
    have hψ_nn : 0 ≤ ψ t := (smoothApproxBump n).nonneg_normed t
    have hmul := mul_le_mul_of_nonneg_left hconc hψ_nn
    linarith
  · have hψ0 : ψ t = 0 := Function.notMem_support.mp ht
    simp [hψ0]

private lemma hasDerivAt_smoothApprox {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    (n : ℕ) (x : ℝ) : HasDerivAt (smoothApprox τ n) (smoothApproxDeriv τ n x) x := by
  have hcont : Continuous (smoothApproxDeriv τ n) := (contDiff_smoothApproxDeriv hτ n).continuous
  change HasDerivAt (fun y : ℝ ↦ τ 0 + ∫ t in (0 : ℝ)..y, smoothApproxDeriv τ n t)
    (smoothApproxDeriv τ n x) x
  exact ((hcont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add (τ 0)

private lemma isSmoothConvexConcaveDeriv_smoothApprox {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    (n : ℕ) : IsSmoothConvexConcaveDeriv ⊤ (smoothApprox τ n) := by
  have hhd : ∀ x : ℝ, HasDerivAt (smoothApprox τ n) (smoothApproxDeriv τ n x) x :=
    hasDerivAt_smoothApprox hτ n
  have hdiff : Differentiable ℝ (smoothApprox τ n) := fun x ↦ (hhd x).differentiableAt
  have hderiv_eq : deriv (smoothApprox τ n) = smoothApproxDeriv τ n :=
    funext fun x ↦ (hhd x).deriv
  have hmono : MonotoneOn (smoothApprox τ n) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun x _ ↦ by
        rw [hderiv_eq]
        exact smoothApproxDeriv_nonneg hτ n x
  have hconv : ConvexOn ℝ (Set.Ici 0) (smoothApprox τ n) :=
    (Monotone.convexOn_univ_of_deriv hdiff
      (by rw [hderiv_eq]; exact monotone_smoothApproxDeriv hτ n)).subset
      (subset_univ _) (convex_Ici 0)
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (deriv (smoothApprox τ n)) := by
    rw [hderiv_eq]
    exact (concaveOn_smoothApproxDeriv hτ n).subset Ioi_subset_Ici_self (convex_Ioi 0)
  have hsmooth : ContDiff ℝ ∞ (smoothApprox τ n) :=
    contDiff_infty_iff_deriv.mpr ⟨hdiff, by rw [hderiv_eq]; exact contDiff_smoothApproxDeriv hτ n⟩
  rw [isSmoothConvexConcaveDeriv_iff, isConvexConcaveDeriv_iff]
  exact ⟨⟨hmono, hconv, hdiff.differentiableOn, hconc⟩, hsmooth.contDiffOn⟩

private lemma tendsto_smoothApproxDeriv {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n ↦ smoothApproxDeriv τ n x) atTop (𝓝 (derivWithin τ (Set.Ici 0) x)) := by
  have hrOut : Tendsto (fun n ↦ (smoothApproxBump n).rOut) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at hdiv
    refine hdiv.congr fun n ↦ ?_
    simp only [smoothApproxBump]
    field_simp
  have hig : ∀ᶠ _ : ℕ in atTop, AEStronglyMeasurable (smoothApproxExtDeriv τ) volume :=
    Eventually.of_forall fun _ ↦ (continuous_smoothApproxExtDeriv hτ).aestronglyMeasurable
  have hcg : Tendsto (Function.uncurry fun _ : ℕ ↦ smoothApproxExtDeriv τ) (atTop ×ˢ 𝓝 x)
      (𝓝 (derivWithin τ (Set.Ici 0) x)) := by
    have hgx : smoothApproxExtDeriv τ x = derivWithin τ (Set.Ici 0) x := by
      simp only [smoothApproxExtDeriv, max_eq_left hx]
    rw [← hgx]
    exact ((continuous_smoothApproxExtDeriv hτ).tendsto x).comp tendsto_snd
  have hk : Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ContDiffBump.convolution_tendsto_right hrOut hig hcg hk

private lemma smoothApproxDeriv_le_of_le {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {x t : ℝ} (ht : 0 ≤ t) (htx : t ≤ x) (n : ℕ) :
    smoothApproxDeriv τ n t ≤ derivWithin τ (Set.Ici 0) (x + 2) := by
  let ψ : ℝ → ℝ := (smoothApproxBump n).normed volume
  let C : ℝ := derivWithin τ (Set.Ici 0) (x + 2)
  have hC_int : Integrable (fun u : ℝ ↦ ψ u * C) volume :=
    (smoothApproxBump n).integrable_normed.mul_const C
  have hC_eq : ∫ u : ℝ, ψ u * C = C := by
    rw [integral_mul_const, (smoothApproxBump n).integral_normed, one_mul]
  change smoothApproxDeriv τ n t ≤ C
  rw [← hC_eq]
  change ∫ u : ℝ, ψ u • smoothApproxExtDeriv τ (t + 1 / ((n : ℝ) + 1) - u) ≤ ∫ u : ℝ, ψ u * C
  simp_rw [smul_eq_mul]
  refine integral_mono (smoothApproxDeriv_integrable hτ n t) hC_int fun u ↦ ?_
  by_cases hu : u ∈ Function.support ψ
  · have hu_ball : u ∈ Metric.ball (0 : ℝ) (smoothApproxBump n).rOut := by
      dsimp only [ψ] at hu
      rwa [(smoothApproxBump n).support_normed_eq (μ := volume)] at hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu_ball
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hδ_le : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
    have hro_le : (smoothApproxBump n).rOut ≤ 1 := by
      simp only [smoothApproxBump]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hu_lt : |u| < 1 := hu_ball.trans_le hro_le
    have harg_le : t + 1 / ((n : ℝ) + 1) - u ≤ x + 2 := by
      linarith [(abs_lt.mp hu_lt).1]
    have hmax_le : max (t + 1 / ((n : ℝ) + 1) - u) 0 ≤ x + 2 :=
      max_le harg_le (by linarith)
    refine mul_le_mul_of_nonneg_left ?_ ((smoothApproxBump n).nonneg_normed u)
    exact hτ.monotoneOn_derivWithin (le_max_right _ 0)
      (show (0 : ℝ) ≤ x + 2 from by linarith) hmax_le
  · have hψ0 : ψ u = 0 := Function.notMem_support.mp hu
    simp [hψ0]

private lemma tendsto_smoothApprox {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n ↦ smoothApprox τ n x) atTop (𝓝 (τ x)) := by
  let g : ℝ → ℝ := derivWithin τ (Set.Ici 0)
  have hg_cont : ContinuousOn g (Set.Icc 0 x) :=
    hτ.continuousOn_derivWithin.mono fun t ht ↦ ht.1
  have htau_cont : ContinuousOn τ (Set.Icc 0 x) :=
    hτ.continuousOn.mono fun t ht ↦ ht.1
  have htau_deriv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt τ (g t) t := by
    intro t ht
    dsimp only [g]
    rw [hτ.derivWithin_eq_deriv ht.1]
    exact (hτ.differentiableAt ht.1).hasDerivAt
  have hftc : ∫ t in (0 : ℝ)..x, g t = τ x - τ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx htau_cont htau_deriv
      (hg_cont.intervalIntegrable_of_Icc hx)
  have htau_eq : τ x = τ 0 + ∫ t in (0 : ℝ)..x, g t := by linarith
  rw [htau_eq]
  refine tendsto_const_nhds.add ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ g (x + 2)) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun n ↦
      (contDiff_smoothApproxDeriv hτ n).continuous.aestronglyMeasurable
  · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hx] at ht
    rw [Real.norm_of_nonneg (smoothApproxDeriv_nonneg hτ n t)]
    exact smoothApproxDeriv_le_of_le hτ ht.1.le ht.2 n
  · refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hx] at ht
    exact tendsto_smoothApproxDeriv hτ ht.1.le

/-- Smooth approximation lemma: every `τ ∈ S` is the pointwise limit on `[0, ∞)` of a sequence
`(τ_n)` in `S^∞` whose right-extended derivatives `derivWithin (τ_n) (Set.Ici 0)` also converge
pointwise on `[0, ∞)` to `derivWithin τ (Set.Ici 0)`. -/
theorem IsConvexConcaveDeriv.exists_smooth_tendsto {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    ∃ τseq : ℕ → ℝ → ℝ, (∀ n, IsSmoothConvexConcaveDeriv ⊤ (τseq n)) ∧
      (∀ x ≥ 0, Filter.Tendsto (fun n ↦ τseq n x) Filter.atTop (𝓝 (τ x))) ∧
      (∀ x ≥ 0, Filter.Tendsto (fun n ↦ derivWithin (τseq n) (Set.Ici 0) x) Filter.atTop
        (𝓝 (derivWithin τ (Set.Ici 0) x))) := by
  refine ⟨smoothApprox τ, fun n ↦ isSmoothConvexConcaveDeriv_smoothApprox hτ n,
    fun x hx ↦ tendsto_smoothApprox hτ hx, fun x hx ↦ ?_⟩
  have heq : (fun n ↦ derivWithin (smoothApprox τ n) (Set.Ici 0) x) =
      fun n ↦ smoothApproxDeriv τ n x := by
    ext n
    exact (hasDerivAt_smoothApprox hτ n x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 x hx)
  rw [heq]
  exact tendsto_smoothApproxDeriv hτ hx

/-- Smooth approximation lemma in `S_0`: every `τ ∈ S_0` is the pointwise limit on `[0, ∞)` of a
sequence `(τ_n)` in `S_0^∞` whose right-extended derivatives `derivWithin (τ_n) (Set.Ici 0)` also
converge pointwise on `[0, ∞)` to `derivWithin τ (Set.Ici 0)`. -/
theorem IsZeroConvexConcaveDeriv.exists_smooth_tendsto {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) :
    ∃ τseq : ℕ → ℝ → ℝ, (∀ n, IsZeroSmoothConvexConcaveDeriv ⊤ (τseq n)) ∧
      (∀ x ≥ 0, Filter.Tendsto (fun n ↦ τseq n x) Filter.atTop (𝓝 (τ x))) ∧
      (∀ x ≥ 0, Filter.Tendsto (fun n ↦ derivWithin (τseq n) (Set.Ici 0) x) Filter.atTop
        (𝓝 (derivWithin τ (Set.Ici 0) x))) := by
  obtain ⟨τseq, hsmooth, hlim, hdlim⟩ := hτ.isConvexConcaveDeriv.exists_smooth_tendsto
  refine ⟨fun n x ↦ τseq n x - τseq n 0, fun n ↦ (hsmooth n).sub_apply_zero, ?_, ?_⟩
  · intro x hx
    simpa only [hτ.map_zero, sub_zero] using (hlim x hx).sub (hlim 0 le_rfl)
  · intro x hx
    have heq : (fun n ↦ derivWithin (fun z ↦ τseq n z - τseq n 0) (Set.Ici 0) x) =
        fun n ↦ derivWithin (τseq n) (Set.Ici 0) x := by
      ext n
      have hdw := ((hsmooth n).isConvexConcaveDeriv.differentiableOn x hx).hasDerivWithinAt
      exact (hdw.sub_const (τseq n 0)).derivWithin (uniqueDiffOn_Ici 0 x hx)
    rw [heq]
    exact hdlim x hx

/-- Smooth approximation lemma with classical derivatives on `(0, ∞)` for `τ ∈ S`: there exists
a sequence `(τ_n)` in `S^∞` converging pointwise to `τ` on `[0, ∞)` such that `deriv (τ_n) x`
converges to `deriv τ x` for every `x > 0`. -/
theorem IsConvexConcaveDeriv.exists_smooth_tendsto_deriv {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) :
    ∃ τseq : ℕ → ℝ → ℝ, (∀ n, IsSmoothConvexConcaveDeriv ⊤ (τseq n)) ∧
      (∀ x ≥ 0, Filter.Tendsto (fun n ↦ τseq n x) Filter.atTop (𝓝 (τ x))) ∧
      (∀ x > 0, Filter.Tendsto (fun n ↦ deriv (τseq n) x) Filter.atTop (𝓝 (deriv τ x))) := by
  obtain ⟨τseq, hsmooth, hlim, hdlim⟩ := hτ.exists_smooth_tendsto
  refine ⟨τseq, hsmooth, hlim, fun x hx ↦ ?_⟩
  have hlim' := hdlim x hx.le
  rw [hτ.derivWithin_eq_deriv hx] at hlim'
  refine hlim'.congr fun n ↦ ?_
  exact (hsmooth n).isConvexConcaveDeriv.derivWithin_eq_deriv hx

/-- Smooth approximation lemma with classical derivatives on `(0, ∞)` for `τ ∈ S_0`: there exists
a sequence `(τ_n)` in `S_0^∞` converging pointwise to `τ` on `[0, ∞)` such that `deriv (τ_n) x`
converges to `deriv τ x` for every `x > 0`. -/
theorem IsZeroConvexConcaveDeriv.exists_smooth_tendsto_deriv {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) :
    ∃ τseq : ℕ → ℝ → ℝ, (∀ n, IsZeroSmoothConvexConcaveDeriv ⊤ (τseq n)) ∧
      (∀ x ≥ 0, Filter.Tendsto (fun n ↦ τseq n x) Filter.atTop (𝓝 (τ x))) ∧
      (∀ x > 0, Filter.Tendsto (fun n ↦ deriv (τseq n) x) Filter.atTop (𝓝 (deriv τ x))) := by
  obtain ⟨τseq, hsmooth, hlim, hdlim⟩ := hτ.exists_smooth_tendsto
  refine ⟨τseq, hsmooth, hlim, fun x hx ↦ ?_⟩
  have hlim' := hdlim x hx.le
  rw [hτ.isConvexConcaveDeriv.derivWithin_eq_deriv hx] at hlim'
  refine hlim'.congr fun n ↦ ?_
  exact (hsmooth n).isConvexConcaveDeriv.derivWithin_eq_deriv hx

end Papers.arxiv_2307_01361
