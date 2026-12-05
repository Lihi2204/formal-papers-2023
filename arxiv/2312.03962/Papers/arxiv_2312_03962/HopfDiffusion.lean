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

public import Papers.arxiv_2312_03962.HopfGenerator

import PaperLib.Probability.Diffusion.FosterLyapunov
import PaperLib.Probability.Diffusion.EllipticPositivity
import PaperLib.Probability.HypoellipticDiffusion.HormanderProof

/-!
# Stochastic Hopf Radial Marginal Uniqueness and Foster–Lyapunov Existence

This module establishes the radial marginal uniqueness and invariant-measure existence theory for
the projective-polar stochastic Hopf diffusion `Papers.«arxiv-2312.03962».hopfGenerator` on
`Set.Ioi (0 : ℝ) × AddCircle Real.pi` studied by Baxendale (`arXiv:2312.03962`):

1. **Radial uniqueness and marginal identification**: via isothermal coordinates `u = log r`,
   Hörmander smoothness, and zero-flux integration of the 1D Fokker–Planck ODE, any invariant
   probability measure of `hopfRadialDrift` on `(0, ∞)` (when `0 < σ` and
   `0 < a ∨ a = 0 ∧ μ < 0` ) equals `Papers.«arxiv-2312.03962».radialMeasure μ a σ` , and hence
   every invariant
   probability measure of `Papers.«arxiv-2312.03962».hopfGenerator` has radial marginal
   `Papers.«arxiv-2312.03962».radialMeasure μ a σ`.
2. **Foster–Lyapunov existence**: via the logarithmic-polynomial coercive Lyapunov function
   `r² + √(1 + log(1 + r⁻²))` on `(0, ∞) × AddCircle π` ,
   `Papers.«arxiv-2312.03962».hopfGenerator μ a b σ` admits
   at least one invariant probability measure whenever `0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`.

## Main declarations

* `Papers.«arxiv-2312.03962».eq_radialMeasure_of_integral_diffusionGenerator_eq_zero` : uniqueness
  of the 1D radial
  stationary probability measure `Papers.«arxiv-2312.03962».radialMeasure μ a σ`.
* `Papers.«arxiv-2312.03962».map_fst_eq_radialMeasure_of_isHopfInvariantProbMeasure` :
  identification of the radial
  marginal `Measure.map Prod.fst μtilde = radialMeasure μ a σ` for any invariant probability
  measure of `Papers.«arxiv-2312.03962».hopfGenerator`.
* `Papers.«arxiv-2312.03962».exists_isHopfInvariantProbMeasure` : Foster–Lyapunov existence of an
  invariant
  probability measure on `Set.Ioi (0 : ℝ) × AddCircle Real.pi`.

## Source correspondence

* Section 1.1 (`\eqref{r}`, `\eqref{psi}`), Section 2 (`\eqref{nu}`): autonomous radial SDE
  marginal identification and projective-polar invariant measure existence ↔
  `Papers.«arxiv-2312.03962».eq_radialMeasure_of_integral_diffusionGenerator_eq_zero`,
  `Papers.«arxiv-2312.03962».map_fst_eq_radialMeasure_of_isHopfInvariantProbMeasure`,
  `Papers.«arxiv-2312.03962».exists_isHopfInvariantProbMeasure`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal LineDeriv

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Isothermal coordinates `(u, θ) = (log r, θ)` and 1D radial uniqueness -/

private lemma lineDeriv_eq_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) :
    lineDeriv ℝ f x v = deriv (fun t : ℝ ↦ f (x + t • v)) 0 := rfl

private lemma vecFieldAct_eq_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (f : E → ℝ) (x : E) :
    vecFieldAct V f x = deriv (fun t : ℝ ↦ f (x + t • V x)) 0 := rfl

private lemma single1_zero (u : ℝ) : (EuclideanSpace.single (0 : Fin 1) u) 0 = u := by simp

private lemma single1_eq (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single (0 : Fin 1) (x 0) = x := by
  ext i; fin_cases i; simp

private lemma contDiff_single1 {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun u : ℝ ↦ EuclideanSpace.single (0 : Fin 1) u) := by
  have heq : (fun u : ℝ ↦ EuclideanSpace.single (0 : Fin 1) u) =
      fun u ↦ u • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext u i; fin_cases i; simp
  rw [heq]; exact contDiff_id.smul contDiff_const

private def hopfLogEquiv1 : Set.Ioi (0 : ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 1) where
  toFun r := EuclideanSpace.single 0 (Real.log r.1)
  invFun x := ⟨Real.exp (x 0), Real.exp_pos (x 0)⟩
  left_inv r := Subtype.ext (Real.exp_log r.2)
  right_inv x := by ext i; fin_cases i; simp
  measurable_toFun :=
    (contDiff_single1 (m := (⊤ : ℕ∞))).continuous.measurable.comp
      (Real.continuousOn_log.comp_continuous continuous_subtype_val fun r ↦ r.2.ne').measurable
  measurable_invFun :=
    (Continuous.subtype_mk (Real.continuous_exp.comp (EuclideanSpace.proj (0 : Fin 1)).continuous)
      _).measurable

private def hopfLogPullback1 (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then φ (EuclideanSpace.single 0 (Real.log r)) else 0

private lemma contDiff_and_hasCompactSupport_hopfLogPullback1
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) :
    ContDiff ℝ (⊤ : ℕ∞) (hopfLogPullback1 φ) ∧ HasCompactSupport (hopfLogPullback1 φ) ∧
      tsupport (hopfLogPullback1 φ) ⊆ Set.Ioi (0 : ℝ) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
  let R : ℝ := max R₀ 0 + 1
  let a₀ : ℝ := Real.exp (-R)
  let b₀ : ℝ := Real.exp R
  have ha₀_pos : 0 < a₀ := Real.exp_pos _
  have hsupp_sub : Function.support (hopfLogPullback1 φ) ⊆ Set.Icc a₀ b₀ := by
    intro r hr; by_contra hnot; apply hr
    dsimp only [hopfLogPullback1]; split_ifs with hrpos
    · apply image_eq_zero_of_notMem_tsupport; intro hmem
      have hbd := hR₀ hmem; rw [Metric.mem_closedBall, dist_zero_right] at hbd
      have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (Real.log r)‖ = |Real.log r| := by simp
      rw [hnorm] at hbd
      have hle_R : |Real.log r| < R :=
        lt_of_le_of_lt hbd (by dsimp [R]; linarith [le_max_left R₀ 0])
      rw [abs_lt] at hle_R
      exact hnot ⟨by simpa [a₀, Real.exp_log hrpos] using (Real.exp_lt_exp.mpr hle_R.1).le,
        by simpa [b₀, Real.exp_log hrpos] using (Real.exp_lt_exp.mpr hle_R.2).le⟩
    · rfl
  have htsupp_sub : tsupport (hopfLogPullback1 φ) ⊆ Set.Icc a₀ b₀ :=
    closure_minimal hsupp_sub isClosed_Icc
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (hopfLogPullback1 φ) := by
    rw [contDiff_iff_contDiffAt]; intro r
    by_cases hr : 0 < r
    · refine ((hφ.contDiffAt).comp r (contDiff_single1.contDiffAt.comp r
        (Real.contDiffAt_log.mpr hr.ne'))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hr] with y (hy : 0 < y)
      simp [hopfLogPullback1, hy]
    · have hr_lt : r < a₀ := lt_of_le_of_lt (not_lt.mp hr) ha₀_pos
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hr_lt] with y (hy : y < a₀)
      exact image_eq_zero_of_notMem_tsupport (fun hm ↦ not_lt_of_ge (htsupp_sub hm).1 hy)
  exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub,
    htsupp_sub.trans fun r hr ↦ lt_of_lt_of_le ha₀_pos hr.1⟩

private def hopfRadV0 (μ a σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (μ - a * Real.exp (2 * x 0) + (1 / 2) * σ ^ 2 * Real.exp (-2 * x 0))

private def hopfRadV (σ : ℝ) (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (σ * Real.exp (-x 0))

private lemma isHormanderDiffusion_hopfRad (μ a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsHormanderDiffusion (hopfRadV0 μ a σ) (hopfRadV σ) := by
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hs0 : ContDiff ℝ (⊤ : ℕ∞) (hopfRadV0 μ a σ) := by
    have heq : hopfRadV0 μ a σ = fun x ↦
        (μ - a * Real.exp (2 * x 0) + (1 / 2) * σ ^ 2 * Real.exp (-2 * x 0)) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i; fin_cases i; simp [hopfRadV0]
    rw [heq]
    exact (((contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul hproj)))).add
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hproj)))).smul
      contDiff_const)
  have hs1 : ∀ k : Fin 1, ContDiff ℝ (⊤ : ℕ∞) (hopfRadV σ k) := fun k ↦ by
    have heq : hopfRadV σ 0 = fun x ↦
        (σ * Real.exp (-x 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i; fin_cases i; simp [hopfRadV]
    rw [Fin.eq_zero k, heq]
    exact (contDiff_const.mul (Real.contDiff_exp.comp hproj.neg)).smul contDiff_const
  refine ⟨hs0, hs1, satisfiesHormanderCondition_of_step_zero _ _ fun x ↦ ?_⟩
  rw [eq_top_iff]; intro v _
  have hne : σ * Real.exp (-x 0) ≠ 0 := mul_ne_zero hσ (Real.exp_ne_zero _)
  have hv : v = (v 0 / (σ * Real.exp (-x 0))) • hopfRadV σ 0 x := by
    ext i; fin_cases i; simp [hopfRadV, div_mul_cancel₀ _ hne]
  rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

private lemma hopfRad_deriv_log_pullback {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    let h : ℝ → ℝ := fun u ↦ φ (EuclideanSpace.single 0 u)
    (∀ r > 0, deriv (hopfLogPullback1 φ) r = deriv h (Real.log r) * r⁻¹) ∧
    (∀ r > 0, deriv (deriv (hopfLogPullback1 φ)) r =
      (deriv (deriv h) (Real.log r) - deriv h (Real.log r)) / r ^ 2) := by
  intro h
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := hφ.comp contDiff_single1
  have hh1 : Differentiable ℝ h := hh.differentiable (by simp)
  have hh' : Differentiable ℝ (deriv h) :=
    ((contDiff_succ_iff_deriv.mp (hh.of_le (by simp))).2.2).differentiable one_ne_zero
  have hd1 : ∀ r > 0, deriv (hopfLogPullback1 φ) r = deriv h (Real.log r) * r⁻¹ := fun r hr ↦ by
    have hev : hopfLogPullback1 φ =ᶠ[𝓝 r] fun y ↦ h (Real.log y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with y (hy : 0 < y)
      simp [hopfLogPullback1, h, hy]
    rw [hev.deriv_eq]
    exact ((hh1 (Real.log r)).hasDerivAt.comp r (Real.hasDerivAt_log hr.ne')).deriv
  refine ⟨hd1, fun r hr ↦ ?_⟩
  have hev : deriv (hopfLogPullback1 φ) =ᶠ[𝓝 r] fun y ↦ deriv h (Real.log y) * y⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with y (hy : 0 < y); exact hd1 y hy
  rw [hev.deriv_eq]
  have hd_left : HasDerivAt (fun y ↦ deriv h (Real.log y))
      (deriv (deriv h) (Real.log r) * r⁻¹) r :=
    (hh' (Real.log r)).hasDerivAt.comp r (Real.hasDerivAt_log hr.ne')
  rw [(hd_left.fun_mul (hasDerivAt_inv hr.ne')).deriv]; field_simp [hr.ne']; ring

private lemma stratonovichDiffusionOp_hopfRad_eq {μ a σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    let h : ℝ → ℝ := fun u ↦ φ (EuclideanSpace.single 0 u)
    stratonovichDiffusionOp (hopfRadV0 μ a σ) (hopfRadV σ) φ x =
      (μ - a * Real.exp (2 * x 0)) * deriv h (x 0) +
        (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * x 0) * deriv (deriv h) (x 0) := by
  intro h
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := hφ.comp contDiff_single1
  have hh1 : Differentiable ℝ h := hh.differentiable (by simp)
  have hh' : Differentiable ℝ (deriv h) :=
    ((contDiff_succ_iff_deriv.mp (hh.of_le (by simp))).2.2).differentiable one_ne_zero
  have hsingle_eq : ∀ (y : EuclideanSpace ℝ (Fin 1)) (c t : ℝ),
      y + t • EuclideanSpace.single 0 c = EuclideanSpace.single 0 (y 0 + c * t) := fun y c t ↦ by
    ext i; fin_cases i; simp [mul_comm]
  have hvec : ∀ (V : EuclideanSpace ℝ (Fin 1) → ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      vecFieldAct (fun z ↦ EuclideanSpace.single 0 (V z)) φ y = V y * deriv h (y 0) :=
    fun V y ↦ by
      rw [vecFieldAct_eq_deriv_zero]; simp_rw [hsingle_eq y (V y)]
      have hlin : HasDerivAt (fun t : ℝ ↦ y 0 + V y * t) (V y) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul (V y)).const_add (y 0)).congr_deriv (mul_one _)
      have hcomp := (hh1 (y 0)).hasDerivAt.comp_of_eq (0 : ℝ) hlin (by simp)
      change deriv (h ∘ fun t : ℝ ↦ y 0 + V y * t) 0 = _
      rw [hcomp.deriv]; ring
  have hv0 : vecFieldAct (hopfRadV0 μ a σ) φ x =
      (μ - a * Real.exp (2 * x 0) + (1 / 2) * σ ^ 2 * Real.exp (-2 * x 0)) * deriv h (x 0) :=
    hvec _ x
  have hv1_fn : vecFieldAct (hopfRadV σ 0) φ =
      fun y ↦ σ * Real.exp (-y 0) * deriv h (y 0) := funext fun y ↦ hvec _ y
  have hv2 : vecFieldAct (hopfRadV σ 0) (vecFieldAct (hopfRadV σ 0) φ) x =
      σ ^ 2 * Real.exp (-2 * x 0) * (deriv (deriv h) (x 0) - deriv h (x 0)) := by
    rw [vecFieldAct_eq_deriv_zero, hv1_fn]
    simp_rw [hopfRadV, hsingle_eq x (σ * Real.exp (-x 0)), single1_zero]
    have hlin1 : HasDerivAt (fun t : ℝ ↦ -(x 0 + σ * Real.exp (-x 0) * t))
        (-(σ * Real.exp (-x 0))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul
          (σ * Real.exp (-x 0))).const_add (x 0)).fun_neg.congr_deriv
        (by ring)
    have hexp_d := ((Real.hasDerivAt_exp _).comp (0 : ℝ) hlin1).const_mul σ
    have hlin2 : HasDerivAt (fun t : ℝ ↦ x 0 + σ * Real.exp (-x 0) * t)
        (σ * Real.exp (-x 0)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (σ * Real.exp (-x 0))).const_add (x 0)).congr_deriv
        (mul_one _)
    have hdh_d := (hh' (x 0)).hasDerivAt.comp_of_eq (0 : ℝ) hlin2 (by simp)
    have hfn : (fun t : ℝ ↦ σ * Real.exp (-(x 0 + σ * Real.exp (-x 0) * t)) *
          deriv h (x 0 + σ * Real.exp (-x 0) * t)) =
        fun y ↦ σ * (Real.exp ∘ fun t ↦ -(x 0 + σ * Real.exp (-x 0) * t)) y *
          (deriv h ∘ fun t ↦ x 0 + σ * Real.exp (-x 0) * t) y := rfl
    rw [hfn, (hexp_d.fun_mul hdh_d).deriv]
    simp only [Function.comp_apply, mul_zero, add_zero]
    rw [show -2 * x 0 = -x 0 + -x 0 by ring, Real.exp_add]; ring
  rw [stratonovichDiffusionOp_apply, Fin.sum_univ_one]
  change vecFieldAct (hopfRadV0 μ a σ) φ x +
      (1 / 2 : ℝ) * vecFieldAct (hopfRadV σ 0) (vecFieldAct (hopfRadV σ 0) φ) x = _
  rw [hv0, hv2]; ring

private lemma ellipticOp_hopfRad_eq {μ a σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ellipticOp (fun z ↦ σ ^ 2 * Real.exp (-2 * z 0))
      (fun _ z ↦ μ - a * Real.exp (2 * z 0)) 0 φ x =
      stratonovichDiffusionOp (hopfRadV0 μ a σ) (hopfRadV σ) φ x := by
  let h : ℝ → ℝ := fun u ↦ φ (EuclideanSpace.single 0 u)
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := hφ.comp contDiff_single1
  have hh1 : Differentiable ℝ h := hh.differentiable (by simp)
  have hh' : Differentiable ℝ (deriv h) :=
    ((contDiff_succ_iff_deriv.mp (hh.of_le (by simp))).2.2).differentiable one_ne_zero
  have hsingle_eq : ∀ (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
      y + t • EuclideanSpace.single (0 : Fin 1) 1 =
        EuclideanSpace.single 0 (y 0 + t) := fun y t ↦ by
    ext i; fin_cases i; simp
  have hd1 : ∀ y : EuclideanSpace ℝ (Fin 1),
      lineDeriv ℝ φ y (EuclideanSpace.single 0 1) = deriv h (y 0) := fun y ↦ by
    rw [lineDeriv_eq_deriv_zero]; simp_rw [hsingle_eq y]
    have hlin : HasDerivAt (fun t : ℝ ↦ y 0 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (y 0)
    have hcomp := (hh1 (y 0)).hasDerivAt.comp_of_eq (0 : ℝ) hlin (by simp)
    change deriv (h ∘ fun t : ℝ ↦ y 0 + t) 0 = _
    rw [hcomp.deriv, mul_one]
  have hd2 : lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y (EuclideanSpace.single 0 1)) x
      (EuclideanSpace.single 0 1) = deriv (deriv h) (x 0) := by
    rw [lineDeriv_eq_deriv_zero]; simp_rw [hd1, hsingle_eq x, single1_zero]
    have hlin : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hcomp := (hh' (x 0)).hasDerivAt.comp_of_eq (0 : ℝ) hlin (by simp)
    change deriv ((deriv h) ∘ fun t : ℝ ↦ x 0 + t) 0 = _
    rw [hcomp.deriv, mul_one]
  rw [ellipticOp_apply, Fin.sum_univ_one, Fin.sum_univ_one, hd1 x, hd2,
    stratonovichDiffusionOp_hopfRad_eq hφ x]
  simp only [Pi.zero_apply, zero_mul, add_zero]; ring

private lemma diffusionGenerator_hopfLogPullback1_eq {μ a σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2)
      (hopfLogPullback1 φ) (Real.exp (x 0)) =
      stratonovichDiffusionOp (hopfRadV0 μ a σ) (hopfRadV σ) φ x := by
  have hr_pos : 0 < Real.exp (x 0) := Real.exp_pos _
  obtain ⟨hd1, hd2⟩ := hopfRad_deriv_log_pullback hφ
  rw [diffusionGenerator_apply, hd1 _ hr_pos, hd2 _ hr_pos, Real.log_exp,
    stratonovichDiffusionOp_hopfRad_eq hφ x, hopfRadialDrift_apply]
  have h2x : Real.exp (x 0) ^ 2 = Real.exp (2 * x 0) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hm2x : (Real.exp (2 * x 0))⁻¹ = Real.exp (-2 * x 0) := by
    rw [← Real.exp_neg, neg_mul]
  have hne : Real.exp (x 0) ≠ 0 := hr_pos.ne'
  calc
    (μ * Real.exp (x 0) - a * Real.exp (x 0) ^ 3 + σ ^ 2 / (2 * Real.exp (x 0))) *
        (deriv (fun u ↦ φ (EuclideanSpace.single 0 u)) (x 0) * (Real.exp (x 0))⁻¹) +
      1 / 2 * σ ^ 2 *
        ((deriv (deriv (fun u ↦ φ (EuclideanSpace.single 0 u))) (x 0) -
          deriv (fun u ↦ φ (EuclideanSpace.single 0 u)) (x 0)) / Real.exp (x 0) ^ 2)
      = (μ - a * Real.exp (x 0) ^ 2) *
          deriv (fun u ↦ φ (EuclideanSpace.single 0 u)) (x 0) +
        (1 / 2 : ℝ) * σ ^ 2 * (Real.exp (2 * x 0))⁻¹ *
          deriv (deriv (fun u ↦ φ (EuclideanSpace.single 0 u))) (x 0) := by
        rw [← h2x]; field_simp [hne]; ring
    _ = _ := by rw [h2x, hm2x]

/-- **One-dimensional radial invariant measure uniqueness**: if `0 < σ` and
`0 < a ∨ a = 0 ∧ μ < 0`, then any Borel probability measure `ν` on `Set.Ioi (0 : ℝ)` that
annihilates `diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) g` on all `C^2` functions
`g : ℝ → ℝ` with compact support inside `(0, ∞)` equals `radialMeasure μ a σ`. -/
theorem eq_radialMeasure_of_integral_diffusionGenerator_eq_zero {μ a σ : ℝ}
    (hσ : 0 < σ) (ha : 0 < a ∨ a = 0 ∧ μ < 0)
    {ν : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure ν]
    (hν : ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → HasCompactSupport g → tsupport g ⊆ Set.Ioi (0 : ℝ) →
      ∫ r : Set.Ioi (0 : ℝ),
        diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) g r.1 ∂ν = 0) :
    ν = radialMeasure μ a σ := by
  classical
  let ν_log : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.map hopfLogEquiv1 ν
  have _ : IsProbabilityMeasure ν_log :=
    (Measure.isProbabilityMeasure_map_iff hopfLogEquiv1.measurable.aemeasurable).mpr inferInstance
  have _ : IsHormanderDiffusion (hopfRadV0 μ a σ) (hopfRadV σ) :=
    isHormanderDiffusion_hopfRad μ a hσ.ne'
  have hν_log_inv : IsInfinitesimallyInvariantProbMeasure (hopfRadV0 μ a σ) (hopfRadV σ) ν_log := by
    refine ⟨inferInstance, fun φ hφ hφ_supp ↦ ?_⟩
    obtain ⟨hg_cd, hg_supp, hg_sub⟩ := contDiff_and_hasCompactSupport_hopfLogPullback1 hφ hφ_supp
    have hL_cont : Continuous (stratonovichDiffusionOp (hopfRadV0 μ a σ) (hopfRadV σ) φ) := by
      rw [funext (stratonovichDiffusionOp_hopfRad_eq hφ)]
      have hhd2 : ContDiff ℝ ((1 : ℕ) + 1) (fun u ↦ φ (EuclideanSpace.single 0 u)) :=
        (hφ.comp contDiff_single1).of_le (by simp)
      have hd1 : Continuous (deriv (fun u ↦ φ (EuclideanSpace.single 0 u))) :=
        ((contDiff_succ_iff_deriv.mp hhd2).2.2).continuous
      have hd2 : Continuous (deriv (deriv (fun u ↦ φ (EuclideanSpace.single 0 u)))) :=
        (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv.mp hhd2).2.2)).2
      have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
        (EuclideanSpace.proj (0 : Fin 1)).continuous
      exact (((continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul hproj)))).mul (hd1.comp hproj)).add
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul hproj))).mul (hd2.comp hproj)))
    have hL_supp :
        HasCompactSupport (stratonovichDiffusionOp (hopfRadV0 μ a σ) (hopfRadV σ) φ) := by
      refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun x hx ↦ ?_
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hsingle_ev : (fun u ↦ φ (EuclideanSpace.single 0 u)) =ᶠ[𝓝 (x 0)] 0 := by
        have hcont : ContinuousAt (fun u : ℝ ↦ EuclideanSpace.single (0 : Fin 1) u) (x 0) :=
          (contDiff_single1 (m := (⊤ : ℕ∞))).continuous.continuousAt
        have hev' : ∀ᶠ y in 𝓝 ((fun u : ℝ ↦ EuclideanSpace.single (0 : Fin 1) u) (x 0)),
            φ y = 0 := by
          change ∀ᶠ y in 𝓝 (EuclideanSpace.single (0 : Fin 1) (x 0)), φ y = 0
          rwa [single1_eq x]
        exact hcont.eventually hev'
      have hd1x : deriv (fun u ↦ φ (EuclideanSpace.single 0 u)) (x 0) = 0 := by
        rw [hsingle_ev.deriv_eq]; simp
      have hd2x : deriv (deriv (fun u ↦ φ (EuclideanSpace.single 0 u))) (x 0) = 0 := by
        rw [hsingle_ev.deriv.deriv_eq]; simp
      exact hx (by rw [stratonovichDiffusionOp_hopfRad_eq hφ x, hd1x, hd2x]; ring)
    refine ⟨hL_cont.integrable_of_hasCompactSupport hL_supp, ?_⟩
    rw [integral_map hopfLogEquiv1.measurable.aemeasurable hL_cont.aestronglyMeasurable]
    have hcongr : (fun r : Set.Ioi (0 : ℝ) ↦
          stratonovichDiffusionOp (hopfRadV0 μ a σ) (hopfRadV σ) φ (hopfLogEquiv1 r)) =
        fun r ↦ diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2)
          (hopfLogPullback1 φ) r.1 := by
      ext r
      have hr_eq : Real.exp ((hopfLogEquiv1 r) 0) = r.1 := by
        change Real.exp ((EuclideanSpace.single (0 : Fin 1) (Real.log r.1)) 0) = r.1
        rw [single1_zero, Real.exp_log r.2]
      rw [← diffusionGenerator_hopfLogPullback1_eq hφ (hopfLogEquiv1 r), hr_eq]
    rw [hcongr]
    exact hν _ (hg_cd.of_le (by simp)) hg_supp hg_sub
  obtain ⟨ρ_log, hρ_cd, hρ_nn, hρ_int1, hν_log_eq⟩ :=
    exists_smooth_density_euclideanSpace hν_log_inv
  let σ_sq : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ σ ^ 2 * Real.exp (-2 * x 0)
  let b : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ μ - a * Real.exp (2 * x 0)
  have hσ_cd : ContDiff ℝ 2 σ_sq :=
    contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).contDiff))
  have hb_cd : ∀ i : Fin 1, ContDiff ℝ 2 (b i) := fun _ ↦
    contDiff_const.sub (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).contDiff)))
  have hadj_zero : ∀ y : EuclideanSpace ℝ (Fin 1),
      ellipticOp σ_sq
        (fun i x ↦ lineDeriv ℝ σ_sq x (EuclideanSpace.single i 1) - b i x)
        (fun x ↦ (1 / 2 : ℝ) *
          (∑ i : Fin 1,
            lineDeriv ℝ (fun z ↦ lineDeriv ℝ σ_sq z (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1)) -
          ∑ i : Fin 1, lineDeriv ℝ (b i) x (EuclideanSpace.single i 1))
        ρ_log y = 0 := by
    intro y
    refine ellipticOp_eq_zero_of_ball_invariant_density hσ_cd hb_cd (hρ_cd.of_le (by simp))
      (x₀ := y) (r := 1) (fun φ hφ_sm hφ_supp _ ↦ ?_) y (Metric.mem_ball_self zero_lt_one)
    have hLφ_eq : (fun x ↦ ellipticOp σ_sq b 0 φ x * ρ_log x) =
        fun x ↦ stratonovichDiffusionOp (hopfRadV0 μ a σ) (hopfRadV σ) φ x * ρ_log x := by
      ext x; rw [ellipticOp_hopfRad_eq hφ_sm x]
    rw [hLφ_eq]
    have hint := hν_log_inv.2 φ hφ_sm hφ_supp
    have hmeas : Measurable (fun x ↦ ENNReal.ofReal (ρ_log x)) :=
      hρ_cd.continuous.measurable.ennreal_ofReal
    have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ_log x) < ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have h2 := hint.2
    rw [hν_log_eq, integral_withDensity_eq_integral_toReal_smul hmeas hlt] at h2
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρ_nn x), smul_eq_mul, mul_comm]
  let ρ1D : ℝ → ℝ := fun u ↦ ρ_log (EuclideanSpace.single 0 u)
  have hρ1D_cd : ContDiff ℝ (⊤ : ℕ∞) ρ1D := hρ_cd.comp contDiff_single1
  have hρ1D_nn : ∀ u, 0 ≤ ρ1D u := fun u ↦ hρ_nn _
  have hderiv_comp : ∀ (g : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 1)) (dg : ℝ),
      HasDerivAt g dg (z 0) →
      lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) z
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = dg :=
    fun g z dg hg ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ z 0 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (z 0)
      have heq : (fun t : ℝ ↦
            g (((z + t • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :
              EuclideanSpace ℝ (Fin 1))) : EuclideanSpace ℝ (Fin 1)) 0)) =
          g ∘ fun t : ℝ ↦ z 0 + t := by
        ext t; simp
      rw [lineDeriv_eq_deriv_zero, heq, (hg.comp_of_eq (0 : ℝ) hlin (by simp)).deriv, mul_one]
  have hρ1D_ode : ∀ u : ℝ,
      (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * u) * deriv (deriv ρ1D) u +
        (-2 * σ ^ 2 * Real.exp (-2 * u) - (μ - a * Real.exp (2 * u))) * deriv ρ1D u +
        (2 * σ ^ 2 * Real.exp (-2 * u) + 2 * a * Real.exp (2 * u)) * ρ1D u = 0 := fun u ↦ by
    have h1 := hadj_zero (EuclideanSpace.single 0 u)
    have hderiv_σ_sq : ∀ z : EuclideanSpace ℝ (Fin 1),
        lineDeriv ℝ σ_sq z (EuclideanSpace.single 0 1) = -2 * σ ^ 2 * Real.exp (-2 * z 0) :=
      fun z ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ σ ^ 2 * Real.exp (-2 * t))
            (-2 * σ ^ 2 * Real.exp (-2 * z 0)) (z 0) := by
          have := ((Real.hasDerivAt_exp (-2 * z 0)).comp (z 0)
            (((hasDerivAt_id (z 0)).const_mul (-2)).congr_deriv (mul_one _))).const_mul (σ ^ 2)
          exact this.congr_deriv (by ring)
        exact hderiv_comp (fun t ↦ σ ^ 2 * Real.exp (-2 * t)) z _ hd
    have hderiv2_σ_sq : lineDeriv ℝ (fun z ↦ lineDeriv ℝ σ_sq z (EuclideanSpace.single 0 1))
        (EuclideanSpace.single 0 u) (EuclideanSpace.single 0 1) =
        4 * σ ^ 2 * Real.exp (-2 * u) := by
      have hd : HasDerivAt (fun t : ℝ ↦ -2 * σ ^ 2 * Real.exp (-2 * t))
          (4 * σ ^ 2 * Real.exp (-2 * u)) u := by
        have := ((Real.hasDerivAt_exp (-2 * u)).comp u
          (((hasDerivAt_id u).const_mul (-2)).congr_deriv (mul_one _))).const_mul (-2 * σ ^ 2)
        exact this.congr_deriv (by ring)
      rw [show (fun z ↦ lineDeriv ℝ σ_sq z (EuclideanSpace.single 0 1)) =
        fun z ↦ -2 * σ ^ 2 * Real.exp (-2 * z 0) from funext hderiv_σ_sq]
      simpa [single1_zero] using hderiv_comp (fun t ↦ -2 * σ ^ 2 * Real.exp (-2 * t))
        (EuclideanSpace.single 0 u) _ hd
    have hderiv_b : lineDeriv ℝ (b 0) (EuclideanSpace.single 0 u) (EuclideanSpace.single 0 1) =
        -2 * a * Real.exp (2 * u) := by
      have hd : HasDerivAt (fun t : ℝ ↦ μ - a * Real.exp (2 * t))
          (-2 * a * Real.exp (2 * u)) u := by
        have := (hasDerivAt_const u μ).fun_sub (((Real.hasDerivAt_exp (2 * u)).comp u
          (((hasDerivAt_id u).const_mul 2).congr_deriv (mul_one _))).const_mul a)
        exact this.congr_deriv (by ring)
      simpa [single1_zero] using hderiv_comp (fun t ↦ μ - a * Real.exp (2 * t))
        (EuclideanSpace.single 0 u) _ hd
    have hderiv_ρ1 : ∀ z : EuclideanSpace ℝ (Fin 1),
        lineDeriv ℝ ρ_log z (EuclideanSpace.single 0 1) = deriv ρ1D (z 0) := fun z ↦ by
      rw [show ρ_log = fun y ↦ ρ1D (y 0) from funext fun y ↦ by simp [ρ1D, single1_eq]]
      exact hderiv_comp ρ1D z _ (hρ1D_cd.differentiable (by simp) (z 0)).hasDerivAt
    have hderiv_ρ2 : lineDeriv ℝ (fun y ↦ lineDeriv ℝ ρ_log y (EuclideanSpace.single 0 1))
        (EuclideanSpace.single 0 u) (EuclideanSpace.single 0 1) = deriv (deriv ρ1D) u := by
      have hρ1D' : ContDiff ℝ 1 (deriv ρ1D) :=
        (contDiff_succ_iff_deriv.mp (hρ1D_cd.of_le (by simp))).2.2
      rw [show (fun y ↦ lineDeriv ℝ ρ_log y (EuclideanSpace.single 0 1)) =
        fun y ↦ deriv ρ1D (y 0) from funext hderiv_ρ1]
      simpa [single1_zero] using hderiv_comp (deriv ρ1D) (EuclideanSpace.single 0 u) _
        (hρ1D'.differentiable one_ne_zero u).hasDerivAt
    rw [ellipticOp_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one, hderiv_ρ1, hderiv_ρ2, hderiv_σ_sq, hderiv2_σ_sq, hderiv_b] at h1
    simp only [σ_sq, b, ρ1D, single1_zero] at h1 ⊢
    linarith
  let J_flux : ℝ → ℝ := fun u ↦
    (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * u) * deriv ρ1D u +
      (-(σ ^ 2 * Real.exp (-2 * u)) - (μ - a * Real.exp (2 * u))) * ρ1D u
  have hJ_deriv : ∀ u : ℝ, deriv J_flux u = 0 := fun u ↦ by
    have hρ1D' : ContDiff ℝ 1 (deriv ρ1D) :=
      (contDiff_succ_iff_deriv.mp (hρ1D_cd.of_le (by simp))).2.2
    have hm2u : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) u :=
      ((hasDerivAt_id u).const_mul (-2)).congr_deriv (mul_one _)
    have hp2u : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u :=
      ((hasDerivAt_id u).const_mul 2).congr_deriv (mul_one _)
    have he_m2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * u)) u :=
      ((Real.hasDerivAt_exp _).comp u hm2u).congr_deriv (by ring)
    have he_p2 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * u)) u :=
      ((Real.hasDerivAt_exp _).comp u hp2u).congr_deriv (by ring)
    have ht1 := (he_m2.const_mul ((1 / 2 : ℝ) * σ ^ 2)).fun_mul
      (hρ1D'.differentiable one_ne_zero u).hasDerivAt
    have ht2 := (((he_m2.const_mul (σ ^ 2)).fun_neg).fun_sub
      ((hasDerivAt_const u μ).fun_sub (he_p2.const_mul a))).fun_mul
      (hρ1D_cd.differentiable (by simp) u).hasDerivAt
    change deriv (fun t ↦ (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * t) * deriv ρ1D t +
      (-(σ ^ 2 * Real.exp (-2 * t)) - (μ - a * Real.exp (2 * t))) * ρ1D t) u = 0
    rw [(ht1.fun_add ht2).deriv]; linarith [hρ1D_ode u]
  have hJ_diff : Differentiable ℝ J_flux := by
    have hρ1D' : ContDiff ℝ 1 (deriv ρ1D) :=
      (contDiff_succ_iff_deriv.mp (hρ1D_cd.of_le (by simp))).2.2
    exact (((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul
      hρ1D').add (((contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul contDiff_id))).neg.sub (contDiff_const.sub (contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))))).mul
      (hρ1D_cd.of_le (by simp)))).differentiable one_ne_zero
  let C : ℝ := J_flux 0
  have hJ_const : ∀ u : ℝ, J_flux u = C := fun u ↦ is_const_of_deriv_eq_zero hJ_diff hJ_deriv u 0
  let w1D : ℝ → ℝ := fun u ↦ radialUnnorm μ a σ (Real.exp u) * Real.exp u
  have hw1D_pos : ∀ u : ℝ, 0 < w1D u := fun u ↦
    mul_pos (radialUnnorm_pos μ a σ (Real.exp_pos u)) (Real.exp_pos u)
  have hw1D_eq : ∀ u : ℝ, w1D u = 2 * Real.exp (2 * u) *
      Real.exp ((μ / σ ^ 2) * Real.exp (2 * u) - (a / (2 * σ ^ 2)) * Real.exp (4 * u)) := fun u ↦ by
    dsimp only [w1D]; rw [radialUnnorm_of_pos μ a σ (Real.exp_pos u)]
    rw [show Real.exp u ^ 2 = Real.exp (2 * u) by rw [← Real.exp_nat_mul]; norm_num,
      show Real.exp u ^ 4 = Real.exp (4 * u) by rw [← Real.exp_nat_mul]; norm_num,
      show 2 * Real.exp u * Real.exp ((μ / σ ^ 2) * Real.exp (2 * u) -
        (a / (2 * σ ^ 2)) * Real.exp (4 * u)) * Real.exp u =
      2 * (Real.exp u * Real.exp u) * Real.exp ((μ / σ ^ 2) * Real.exp (2 * u) -
        (a / (2 * σ ^ 2)) * Real.exp (4 * u)) by ring,
      ← Real.exp_add, show u + u = 2 * u by ring]
  have hw1D_deriv : ∀ u : ℝ, HasDerivAt w1D
      ((2 + (2 * μ / σ ^ 2) * Real.exp (2 * u) - (2 * a / σ ^ 2) * Real.exp (4 * u)) * w1D u)
      u := fun u ↦ by
    have he2 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * u)) u :=
      ((Real.hasDerivAt_exp _).comp u (((hasDerivAt_id u).const_mul 2).congr_deriv
        (mul_one _))).congr_deriv (by dsimp [id]; ring)
    have he4 : HasDerivAt (fun t : ℝ ↦ Real.exp (4 * t)) (4 * Real.exp (4 * u)) u :=
      ((Real.hasDerivAt_exp _).comp u (((hasDerivAt_id u).const_mul 4).congr_deriv
        (mul_one _))).congr_deriv (by dsimp [id]; ring)
    have hprod := (he2.const_mul 2).fun_mul ((Real.hasDerivAt_exp _).comp u
      ((he2.const_mul (μ / σ ^ 2)).fun_sub (he4.const_mul (a / (2 * σ ^ 2)))))
    rw [funext hw1D_eq]; refine hprod.congr_deriv ?_
    dsimp only [Function.comp_apply]; field_simp [hσ.ne']; ring
  let q : ℝ → ℝ := fun u ↦ ρ1D u / w1D u
  have hq_nn : ∀ u, 0 ≤ q u := fun u ↦ div_nonneg (hρ1D_nn u) (hw1D_pos u).le
  have hq_deriv : ∀ u : ℝ, HasDerivAt q
      ((C / σ ^ 2) * Real.exp (-((μ / σ ^ 2) * Real.exp (2 * u) -
        (a / (2 * σ ^ 2)) * Real.exp (4 * u)))) u := fun u ↦ by
    refine ((hρ1D_cd.differentiable (by simp) u).hasDerivAt.div (hw1D_deriv u)
      (hw1D_pos u).ne').congr_deriv ?_
    have hρ1D'_eq : (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * u) * deriv ρ1D u =
        C + (σ ^ 2 * Real.exp (-2 * u) + (μ - a * Real.exp (2 * u))) * ρ1D u := by
      have := hJ_const u; dsimp only [J_flux] at this; linarith
    have hexp_sq : Real.exp (2 * u) * Real.exp (-2 * u) = 1 := by
      rw [← Real.exp_add, show 2 * u + -2 * u = 0 by ring, Real.exp_zero]
    have hexp_4 : Real.exp (4 * u) * Real.exp (-2 * u) = Real.exp (2 * u) := by
      rw [← Real.exp_add, show 4 * u + -2 * u = 2 * u by ring]
    have hnum_eq : (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * u) * (deriv ρ1D u * w1D u - ρ1D u *
        ((2 + (2 * μ / σ ^ 2) * Real.exp (2 * u) - (2 * a / σ ^ 2) * Real.exp (4 * u)) *
          w1D u)) = C * w1D u := by
      calc _ = ((1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * u) * deriv ρ1D u) * w1D u -
          ρ1D u * w1D u * ((1 / 2 : ℝ) * σ ^ 2 * (2 * Real.exp (-2 * u) +
            (2 * μ / σ ^ 2) * (Real.exp (2 * u) * Real.exp (-2 * u)) -
            (2 * a / σ ^ 2) * (Real.exp (4 * u) * Real.exp (-2 * u)))) := by ring
        _ = C * w1D u := by rw [hρ1D'_eq, hexp_sq, hexp_4]; field_simp [hσ.ne']; ring
    have hw_ne : w1D u ≠ 0 := (hw1D_pos u).ne'
    have hcoeff_ne : (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * u) ≠ 0 := by positivity
    rw [← mul_div_mul_left _ _ hcoeff_ne, hnum_eq, sq (w1D u), ← mul_assoc _ (w1D u) (w1D u),
      mul_div_mul_right _ _ hw_ne, hw1D_eq u, Real.exp_neg]
    rw [show -2 * u = -(2 * u) by ring]; field_simp [hσ.ne']
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hC_zero : C = 0 := by
    by_contra hC_ne
    have hq_diff : Differentiable ℝ q := fun u ↦ (hq_deriv u).differentiableAt
    rcases lt_or_gt_of_ne hC_ne with hC_neg | hC_pos
    · have hexp_bot : Tendsto (fun u : ℝ ↦ -((μ / σ ^ 2) * Real.exp (2 * u) -
          (a / (2 * σ ^ 2)) * Real.exp (4 * u))) atTop atTop := by
        have he2 : Tendsto (fun u : ℝ ↦ Real.exp (2 * u)) atTop atTop :=
          Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop zero_lt_two tendsto_id)
        rcases ha with ha_pos | ⟨rfl, hμ_neg⟩
        · have hre : (fun u : ℝ ↦ -((μ / σ ^ 2) * Real.exp (2 * u) -
              (a / (2 * σ ^ 2)) * Real.exp (4 * u))) =
              fun u ↦ Real.exp (2 * u) * ((a / (2 * σ ^ 2)) * Real.exp (2 * u) - μ / σ ^ 2) := by
            ext u; rw [show 4 * u = 2 * u + 2 * u by ring, Real.exp_add]; ring
          rw [hre]; exact he2.atTop_mul_atTop₀ ((he2.const_mul_atTop (by positivity)).atTop_add
            tendsto_const_nhds)
        · have hre : (fun u : ℝ ↦ -((μ / σ ^ 2) * Real.exp (2 * u) -
              (0 / (2 * σ ^ 2)) * Real.exp (4 * u))) =
              fun u ↦ (-μ / σ ^ 2) * Real.exp (2 * u) := by ext u; ring
          rw [hre]; exact he2.const_mul_atTop (div_pos (neg_pos.mpr hμ_neg) (sq_pos_of_pos hσ))
      obtain ⟨U₁, hU₁⟩ := (hexp_bot.eventually (eventually_ge_atTop (0 : ℝ))).exists_forall_of_atTop
      let U₂ : ℝ := U₁ + (-σ ^ 2 / C) * (q U₁ + 1)
      have hU12 : U₁ < U₂ := by
        have : 0 < (-σ ^ 2 / C) * (q U₁ + 1) :=
          mul_pos (div_pos_of_neg_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hσ)) hC_neg)
            (by linarith [hq_nn U₁])
        dsimp only [U₂]; linarith
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope q hU12 hq_diff.continuous.continuousOn
        hq_diff.differentiableOn
      have hderiv_le : deriv q c ≤ C / σ ^ 2 := by
        rw [(hq_deriv c).deriv]
        nlinarith [Real.one_le_exp (hU₁ c hc_mem.1.le),
          div_neg_of_neg_of_pos hC_neg (sq_pos_of_pos hσ)]
      have hdiff_le : q U₂ - q U₁ ≤ (C / σ ^ 2) * (U₂ - U₁) :=
        (div_le_iff₀ (sub_pos.mpr hU12)).mp (hc_eq ▸ hderiv_le)
      have hprod_d : (C / σ ^ 2) * (U₂ - U₁) = -(q U₁ + 1) := by
        dsimp only [U₂]; rw [add_sub_cancel_left]; field_simp [hC_neg.ne, hσ.ne']
      linarith [hq_nn U₂]
    · have hexp_lim : Tendsto (fun u : ℝ ↦ Real.exp (-((μ / σ ^ 2) * Real.exp (2 * u) -
          (a / (2 * σ ^ 2)) * Real.exp (4 * u)))) atBot (𝓝 1) := by
        have h2 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot zero_lt_two tendsto_id)
        have h4 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 4)
          tendsto_id)
        have harg : Tendsto (fun u : ℝ ↦ -((μ / σ ^ 2) * Real.exp (2 * u) -
            (a / (2 * σ ^ 2)) * Real.exp (4 * u))) atBot (𝓝 0) := by
          simpa [Function.comp_def, id_eq] using
            ((h2.const_mul (μ / σ ^ 2)).sub (h4.const_mul (a / (2 * σ ^ 2)))).neg
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
      have hderiv_lim : Tendsto (deriv q) atBot (𝓝 (C / σ ^ 2)) := by
        rw [show deriv q = fun u ↦ (C / σ ^ 2) * Real.exp (-((μ / σ ^ 2) * Real.exp (2 * u) -
            (a / (2 * σ ^ 2)) * Real.exp (4 * u))) from funext fun u ↦ (hq_deriv u).deriv]
        simpa using hexp_lim.const_mul (C / σ ^ 2)
      obtain ⟨U₀, hU₀⟩ := (hderiv_lim.eventually (Ici_mem_nhds (by
        have hpos : 0 < C / σ ^ 2 := div_pos hC_pos (sq_pos_of_pos hσ)
        rw [show C / (2 * σ ^ 2) = (C / σ ^ 2) / 2 by ring]; linarith :
        C / (2 * σ ^ 2) < C / σ ^ 2))).exists_forall_of_atBot
      let U₁ : ℝ := U₀ - (2 * σ ^ 2 / C) * (q U₀ + 1)
      have hU10 : U₁ < U₀ := by
        have : 0 < (2 * σ ^ 2 / C) * (q U₀ + 1) := mul_pos (by positivity) (by linarith [hq_nn U₀])
        dsimp only [U₁]; linarith
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope q hU10 hq_diff.continuous.continuousOn
        hq_diff.differentiableOn
      have hdiff_ge : (C / (2 * σ ^ 2)) * (U₀ - U₁) ≤ q U₀ - q U₁ :=
        (le_div_iff₀ (sub_pos.mpr hU10)).mp (hc_eq ▸ hU₀ c hc_mem.2.le)
      have hprod_d : (C / (2 * σ ^ 2)) * (U₀ - U₁) = q U₀ + 1 := by
        dsimp only [U₁]; rw [sub_sub_cancel]; field_simp [hC_pos.ne', hσ.ne']
      linarith [hq_nn U₁]
  have hq_const : ∀ u : ℝ, q u = q 0 := fun u ↦
    is_const_of_deriv_eq_zero (fun v ↦ (hq_deriv v).differentiableAt)
      (fun v ↦ by rw [(hq_deriv v).deriv, hC_zero, zero_div, zero_mul]) u 0
  have hρ1D_eq_w : ∀ u : ℝ, ρ1D u = q 0 * w1D u := fun u ↦
    (div_eq_iff (hw1D_pos u).ne').mp (hq_const u)
  have hZ_pos := radialNormConst_pos_of_nonneg_a hσ ha
  have hw1D_int : ∫ u : ℝ, w1D u = radialNormConst μ a σ := by
    rw [radialNormConst_def]
    simpa only [w1D, smul_eq_mul, mul_comm (Real.exp _)] using
      integral_comp_exp (radialUnnorm μ a σ)
  have hmp1 : MeasurePreserving (fun u : ℝ ↦ EuclideanSpace.single (0 : Fin 1) u)
      (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
    rw [show (fun u : ℝ ↦ EuclideanSpace.single (0 : Fin 1) u) =
      fun u ↦ WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm u) by
        ext u i; fin_cases i; simp]
    exact (PiLp.volume_preserving_toLp (Fin 1)).comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm _)
  have hq0_eq : q 0 = (radialNormConst μ a σ)⁻¹ := eq_inv_of_mul_eq_one_left (calc
    q 0 * radialNormConst μ a σ = q 0 * ∫ u : ℝ, w1D u := by rw [hw1D_int]
      _ = ∫ u : ℝ, q 0 * w1D u := (integral_const_mul _ _).symm
      _ = ∫ u : ℝ, ρ1D u := by congr 1; exact (funext hρ1D_eq_w).symm
      _ = ∫ x : EuclideanSpace ℝ (Fin 1), ρ_log x := by
        rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable
          hρ_cd.continuous.aestronglyMeasurable]
      _ = 1 := hρ_int1)
  have hρ1D_final : ∀ u : ℝ, ρ1D u = radialDensity μ a σ (Real.exp u) * Real.exp u := fun u ↦ by
    rw [hρ1D_eq_w u, hq0_eq, radialDensity_def]; dsimp only [w1D]; ring
  rw [show ν = Measure.map hopfLogEquiv1.symm ν_log by
    rw [Measure.map_map hopfLogEquiv1.symm.measurable hopfLogEquiv1.measurable]
    simp [hopfLogEquiv1], hν_log_eq]
  ext S hS
  rw [Measure.map_apply hopfLogEquiv1.symm.measurable hS,
    withDensity_apply _ (hopfLogEquiv1.symm.measurable hS),
    radialMeasure_def, withDensity_apply _ hS]
  let T : Set ℝ := {u : ℝ | (⟨Real.exp u, Real.exp_pos u⟩ : Set.Ioi (0 : ℝ)) ∈ S}
  have hT_meas : MeasurableSet T := (Continuous.subtype_mk Real.continuous_exp _).measurable hS
  have h1 : ∫⁻ x in hopfLogEquiv1.symm ⁻¹' S, ENNReal.ofReal (ρ_log x) ∂volume =
      ∫⁻ u in T, ENNReal.ofReal (ρ1D u) ∂volume := by
    rw [← lintegral_indicator (hopfLogEquiv1.symm.measurable hS), ← lintegral_indicator hT_meas,
      ← hmp1.map_eq, lintegral_map (hρ_cd.continuous.measurable.ennreal_ofReal.indicator
        (hopfLogEquiv1.symm.measurable hS)) hmp1.measurable]
    refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hmem : (EuclideanSpace.single (0 : Fin 1) u ∈ hopfLogEquiv1.symm ⁻¹' S) ↔ u ∈ T := by
      rw [Set.mem_preimage, show hopfLogEquiv1.symm (EuclideanSpace.single (0 : Fin 1) u) =
        ⟨Real.exp u, Real.exp_pos u⟩ from Subtype.ext (by
          change Real.exp ((EuclideanSpace.single (0 : Fin 1) u) 0) = Real.exp u
          rw [single1_zero])]
      rfl
    dsimp only [Function.comp_apply]
    by_cases hu : u ∈ T
    · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
  have h2 : ∫⁻ r in S, ENNReal.ofReal (radialDensity μ a σ r.1)
        ∂(Measure.comap Subtype.val (volume : Measure ℝ)) =
      ∫⁻ u in T, ENNReal.ofReal (ρ1D u) ∂volume := by
    let g_real : ℝ → ℝ≥0∞ := fun r ↦ if hr : 0 < r then
      if (⟨r, hr⟩ : Set.Ioi (0 : ℝ)) ∈ S then ENNReal.ofReal (radialDensity μ a σ r) else 0 else 0
    have hg_eq : ∀ r : Set.Ioi (0 : ℝ),
        S.indicator (fun y ↦ ENNReal.ofReal (radialDensity μ a σ y.1)) r = g_real r.1 := fun r ↦ by
      dsimp only [g_real]; split_ifs with hr hmem
      · exact Set.indicator_of_mem hmem _
      · exact Set.indicator_of_notMem hmem _
      · exact absurd r.2 hr
    rw [← lintegral_indicator hS]; simp_rw [hg_eq]
    have hch := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn g_real
    rw [← show Set.Ioi (0 : ℝ) = Real.exp '' Set.univ by rw [Set.image_univ, Real.range_exp]] at hch
    rw [lintegral_subtype_comap measurableSet_Ioi g_real, hch, setLIntegral_univ,
      ← lintegral_indicator hT_meas]
    refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [g_real]; rw [abs_of_pos (Real.exp_pos u)]
    split_ifs with hpos hmem
    · have hu : u ∈ T := hmem
      rw [Set.indicator_of_mem hu, hρ1D_final u, mul_comm (radialDensity μ a σ (Real.exp u)),
        ENNReal.ofReal_mul (Real.exp_pos u).le]
    · have hu : u ∉ T := hmem
      rw [mul_zero, Set.indicator_of_notMem hu]
    · exact absurd (Real.exp_pos u) hpos
  rw [h1, h2]

/-- Every invariant probability measure `μtilde` of `hopfGenerator μ a b σ` (`0 < σ` and
`0 < a ∨ a = 0 ∧ μ < 0`) has radial marginal equal to `radialMeasure μ a σ`. -/
theorem map_fst_eq_radialMeasure_of_isHopfInvariantProbMeasure {μ a b σ : ℝ}
    (hσ : 0 < σ) (ha : 0 < a ∨ a = 0 ∧ μ < 0)
    {μtilde : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hμ : IsHopfInvariantProbMeasure μ a b σ μtilde) :
    Measure.map Prod.fst μtilde = radialMeasure μ a σ := by
  have := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure (Measure.map Prod.fst μtilde) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  refine eq_radialMeasure_of_integral_diffusionGenerator_eq_zero hσ ha
    fun g hg_cd hg_supp hg_sub ↦ ?_
  let φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦ g p.1.1
  have hφ_sm : IsHopfSmooth 2 φ := isHopfSmooth_fst_comp hg_cd.contDiffOn
  have hφ_supp : HasCompactSupport φ := by
    have hK_rad : IsCompact (Subtype.val ⁻¹' tsupport g : Set (Set.Ioi (0 : ℝ))) := by
      have heq : (Subtype.val ⁻¹' tsupport g : Set (Set.Ioi (0 : ℝ))) =
          Set.image (fun r : tsupport g ↦ ⟨r.1, hg_sub r.2⟩) Set.univ := by
        ext r; exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, trivial, rfl⟩, fun ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩
      rw [heq]
      have : CompactSpace (tsupport g) := isCompact_iff_compactSpace.mp hg_supp
      exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
    refine HasCompactSupport.of_support_subset_isCompact (hK_rad.prod isCompact_univ) fun p hp ↦ ?_
    exact ⟨subset_tsupport g (by simpa [φ] using hp), trivial⟩
  have hint := hμ.integral_hopfGenerator_eq_zero hφ_sm hφ_supp
  have hcont : Continuous (fun r : Set.Ioi (0 : ℝ) ↦
      diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) g r.1) := by
    have hL : Continuous (hopfGenerator μ a b σ φ) := hφ_sm.continuous_hopfGenerator μ a b σ
    have heq : (fun r : Set.Ioi (0 : ℝ) ↦
          diffusionGenerator (hopfRadialDrift μ a σ) (fun _ ↦ σ ^ 2) g r.1) =
        fun r ↦ hopfGenerator μ a b σ φ (r, (0 : AddCircle Real.pi)) := by
      ext r; exact (hopfGenerator_fst_comp μ a b σ g (r, (0 : AddCircle Real.pi))).symm
    rw [heq]; exact hL.comp (continuous_id.prodMk continuous_const)
  rw [integral_map measurable_fst.aemeasurable hcont.aestronglyMeasurable]
  simpa only [← hopfGenerator_fst_comp μ a b σ g] using hint

/-! ### Part 2: Foster–Lyapunov existence of an invariant probability measure -/

private lemma isHopfSmooth_fst_comp_Ioi {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Ioi (0 : ℝ))) :
    IsHopfSmooth n (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ f p.1.1) := by
  rw [isHopfSmooth_iff]
  have hcomp : ContDiffOn ℝ n (fun q : ℝ × ℝ ↦ f q.1) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    hf.comp contDiff_fst.contDiffOn fun q hq ↦ hq.1
  exact hcomp.congr fun q hq ↦ dite_eq_left_of_eq_true (eq_true hq.1)

private noncomputable def hopfLyapK (r : ℝ) : ℝ :=
  Real.sqrt (1 + Real.log (1 + (r ^ 2)⁻¹))

private noncomputable def hopfLyapR (r : ℝ) : ℝ :=
  r ^ 2 + hopfLyapK r

private noncomputable def hopfLyapV (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  hopfLyapR p.1.1

private lemma hopfLyapK_ge_one {r : ℝ} (hr : 0 < r) : 1 ≤ hopfLyapK r := by
  have hlog : 0 ≤ Real.log (1 + (r ^ 2)⁻¹) :=
    Real.log_nonneg (by linarith [inv_pos.mpr (sq_pos_of_pos hr)])
  dsimp only [hopfLyapK]
  exact Real.one_le_sqrt.mpr (by linarith)

private lemma hopfLyapK_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) hopfLyapK (Set.Ioi (0 : ℝ)) := by
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ 1 + (r ^ 2)⁻¹) (Set.Ioi (0 : ℝ)) :=
    contDiffOn_const.add ((contDiffOn_id.pow 2).inv fun r (hr : 0 < r) ↦ pow_ne_zero 2 hr.ne')
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ 1 + Real.log (1 + (r ^ 2)⁻¹))
      (Set.Ioi (0 : ℝ)) :=
    contDiffOn_const.add (hu.log fun r (hr : 0 < r) ↦ by positivity)
  exact hlog.sqrt fun r (hr : 0 < r) ↦ by
    have := Real.log_nonneg (show 1 ≤ 1 + (r ^ 2)⁻¹ by linarith [inv_pos.mpr (sq_pos_of_pos hr)])
    linarith

private lemma hopfLyapK_derivs {r : ℝ} (hr : 0 < r) :
    HasDerivAt hopfLyapK (-(hopfLyapK r)⁻¹ / (r * (r ^ 2 + 1))) r ∧
    HasDerivAt (deriv hopfLyapK)
      ((hopfLyapK r)⁻¹ * (3 * r ^ 2 + 1) / (r ^ 2 * (r ^ 2 + 1) ^ 2) -
        (hopfLyapK r)⁻¹ ^ 3 / (r ^ 2 * (r ^ 2 + 1) ^ 2)) r := by
  have hk_ge : 1 ≤ hopfLyapK r := hopfLyapK_ge_one hr
  have hk_pos : 0 < hopfLyapK r := lt_of_lt_of_le zero_lt_one hk_ge
  have hw_pos : ∀ {x : ℝ}, 0 < x → 0 < 1 + Real.log (1 + (x ^ 2)⁻¹) := fun {x} hx ↦ by
    have := Real.log_nonneg (show 1 ≤ 1 + (x ^ 2)⁻¹ by linarith [inv_pos.mpr (sq_pos_of_pos hx)])
    linarith
  have hd_u : ∀ {x : ℝ}, 0 < x → HasDerivAt (fun t : ℝ ↦ 1 + (t ^ 2)⁻¹) (-2 / x ^ 3) x :=
    fun {x} hx ↦ by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_id x).fun_pow 2
      have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x :=
        hsq.inv (pow_ne_zero 2 hx.ne')
      exact ((hasDerivAt_const x 1).fun_add hinv).congr_deriv (by
        field_simp [hx.ne']; ring)
  have hd_w : ∀ {x : ℝ}, 0 < x →
      HasDerivAt (fun t : ℝ ↦ 1 + Real.log (1 + (t ^ 2)⁻¹)) (-2 / (x * (x ^ 2 + 1))) x :=
    fun {x} hx ↦ by
      have hlog := (hd_u hx).log (by positivity)
      exact ((hasDerivAt_const x 1).fun_add hlog).congr_deriv (by
        field_simp [hx.ne']; ring)
  have hd_k : ∀ {x : ℝ}, 0 < x →
      HasDerivAt hopfLyapK (-(hopfLyapK x)⁻¹ / (x * (x ^ 2 + 1))) x := fun {x} hx ↦ by
    refine ((hd_w hx).sqrt (hw_pos hx).ne').congr_deriv ?_
    dsimp only [hopfLyapK]; ring
  refine ⟨hd_k hr, ?_⟩
  have hev : deriv hopfLyapK =ᶠ[𝓝 r] fun x ↦ -(hopfLyapK x)⁻¹ / (x * (x ^ 2 + 1)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show r ∈ Set.Ioi (0 : ℝ) from hr)] with x hx
    exact (hd_k hx).deriv
  have hd_kinv : HasDerivAt (fun x : ℝ ↦ -(hopfLyapK x)⁻¹)
      (-((hopfLyapK r)⁻¹ ^ 3 / (r * (r ^ 2 + 1)))) r := by
    have hk_inv := ((hd_k hr).inv hk_pos.ne').neg
    refine hk_inv.congr_deriv ?_
    field_simp [hr.ne', hk_pos.ne']
  have hd_den : HasDerivAt (fun x : ℝ ↦ x * (x ^ 2 + 1)) (3 * r ^ 2 + 1) r := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).fun_add (hasDerivAt_const r 1)
    have hmul := (hasDerivAt_id r).fun_mul hsq
    dsimp only [id_eq] at hmul
    exact hmul.congr_deriv (by ring)
  refine ((hd_kinv.fun_div hd_den (by positivity)).congr_deriv ?_).congr_of_eventuallyEq hev
  have hr21 : r ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hr.ne', hk_pos.ne', hr21]; ring

private lemma hopfLyapV_generator_eq {μ a b σ : ℝ} (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ hopfLyapV p =
      2 * μ * p.1.1 ^ 2 - 2 * a * p.1.1 ^ 4 + 2 * σ ^ 2 +
        (-(μ - a * p.1.1 ^ 2)) / (hopfLyapK p.1.1 * (p.1.1 ^ 2 + 1)) +
        σ ^ 2 / (hopfLyapK p.1.1 * (p.1.1 ^ 2 + 1) ^ 2) -
        (σ ^ 2 / 2) / (hopfLyapK p.1.1 ^ 3 * p.1.1 ^ 2 * (p.1.1 ^ 2 + 1) ^ 2) := by
  have hr : 0 < p.1.1 := p.1.2
  have hk_ne : hopfLyapK p.1.1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (hopfLyapK_ge_one hr)).ne'
  obtain ⟨hk1, hk2⟩ := hopfLyapK_derivs hr
  have hsq1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p.1.1) p.1.1 := by
    simpa using (hasDerivAt_id p.1.1).fun_pow 2
  have hsq2 : HasDerivAt (deriv (fun t : ℝ ↦ t ^ 2)) 2 p.1.1 := by
    have hev : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := funext fun t ↦ by simp
    rw [hev]; exact ((hasDerivAt_id p.1.1).const_mul 2).congr_deriv (mul_one _)
  have hR1 : HasDerivAt hopfLyapR
      (2 * p.1.1 + -(hopfLyapK p.1.1)⁻¹ / (p.1.1 * (p.1.1 ^ 2 + 1))) p.1.1 :=
    hsq1.fun_add hk1
  have hR2 : HasDerivAt (deriv hopfLyapR)
      (2 + ((hopfLyapK p.1.1)⁻¹ * (3 * p.1.1 ^ 2 + 1) / (p.1.1 ^ 2 * (p.1.1 ^ 2 + 1) ^ 2) -
        (hopfLyapK p.1.1)⁻¹ ^ 3 / (p.1.1 ^ 2 * (p.1.1 ^ 2 + 1) ^ 2))) p.1.1 := by
    have hev : deriv hopfLyapR =ᶠ[𝓝 p.1.1]
        fun t ↦ deriv (fun x : ℝ ↦ x ^ 2) t + deriv hopfLyapK t := by
      filter_upwards [isOpen_Ioi.mem_nhds (show p.1.1 ∈ Set.Ioi (0 : ℝ) from hr)] with t ht
      exact deriv_fun_add ((hasDerivAt_id t).fun_pow 2).differentiableAt
        ((hopfLyapK_contDiffOn.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioi.mem_nhds ht))
    exact (hsq2.fun_add hk2).congr_of_eventuallyEq hev
  change hopfGenerator μ a b σ (fun q ↦ hopfLyapR q.1.1) p = _
  rw [hopfGenerator_fst_comp, diffusionGenerator_apply, hR1.deriv, hR2.deriv,
    hopfRadialDrift_apply]
  have hr21 : p.1.1 ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hr.ne', hk_ne, hr21]; ring

private lemma hopfLyapK_pow_four_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    hopfLyapK r ^ 4 ≤ 50 / r := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have h1_le : (1 : ℝ) ≤ (r ^ 2)⁻¹ := (one_le_inv₀ hr2_pos).mpr (by nlinarith)
  have h2_le : 1 / r ^ 2 + 1 / r ^ 2 ≤ 4 / r ^ 2 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hr2_pos.le
  have hu_le : 1 + (r ^ 2)⁻¹ ≤ 4 / r ^ 2 := by
    have hinv : (r ^ 2)⁻¹ = 1 / r ^ 2 := (one_div _).symm; linarith
  have hs_le : Real.sqrt (1 + (r ^ 2)⁻¹) ≤ 2 / r := by
    refine (Real.sqrt_le_sqrt hu_le).trans_eq ?_
    rw [show 4 / r ^ 2 = (2 / r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  let t : ℝ := Real.sqrt (Real.sqrt (1 + (r ^ 2)⁻¹))
  have ht_ge : 1 ≤ t := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge
  have h0 : 0 ≤ 1 + (r ^ 2)⁻¹ := by positivity
  have ht4 : t ^ 4 = 1 + (r ^ 2)⁻¹ := by
    have hsq2 : t ^ 2 = Real.sqrt (1 + (r ^ 2)⁻¹) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (1 + (r ^ 2)⁻¹)) ^ 2 := by rw [hsq2]
      _ = 1 + (r ^ 2)⁻¹ := Real.sq_sqrt h0
  have hlog_le : Real.log (1 + (r ^ 2)⁻¹) ≤ 4 * t := by
    rw [← ht4, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hw0 : 0 ≤ 1 + Real.log (1 + (r ^ 2)⁻¹) := by
    have := Real.log_nonneg (show 1 ≤ 1 + (r ^ 2)⁻¹ by linarith)
    linarith
  have hk2_le : hopfLyapK r ^ 2 ≤ 5 * t := by
    dsimp only [hopfLyapK]; rw [Real.sq_sqrt hw0]; linarith
  have hk4_le : hopfLyapK r ^ 4 ≤ 25 * t ^ 2 := by
    calc hopfLyapK r ^ 4 = (hopfLyapK r ^ 2) ^ 2 := by ring
      _ ≤ (5 * t) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hk2_le 2
      _ = 25 * t ^ 2 := by ring
  have ht2_le : t ^ 2 ≤ 2 / r := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; exact hs_le
  have h25 : 25 * t ^ 2 ≤ 50 / r := by
    calc 25 * t ^ 2 ≤ 25 * (2 / r) := mul_le_mul_of_nonneg_left ht2_le (by norm_num)
      _ = 50 / r := by ring
  exact hk4_le.trans h25

private lemma hopfLyapV_tail_bounds {μ a σ r : ℝ} (hr : 0 < r) :
    (-(μ - a * r ^ 2)) / (hopfLyapK r * (r ^ 2 + 1)) ≤ |μ| + |a| ∧
    σ ^ 2 / (hopfLyapK r * (r ^ 2 + 1) ^ 2) ≤ σ ^ 2 := by
  have hk_ge : 1 ≤ hopfLyapK r := hopfLyapK_ge_one hr
  refine ⟨?_, ?_⟩
  · have hnum : |-(μ - a * r ^ 2)| ≤ (|μ| + |a|) * (r ^ 2 + 1) := by
      calc |-(μ - a * r ^ 2)| = |μ - a * r ^ 2| := abs_neg _
        _ ≤ |μ| + |a * r ^ 2| := abs_sub _ _
        _ = |μ| + |a| * r ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        _ ≤ (|μ| + |a|) * (r ^ 2 + 1) := by nlinarith [abs_nonneg μ, abs_nonneg a, sq_nonneg r]
    have hdiv : (-(μ - a * r ^ 2)) / (hopfLyapK r * (r ^ 2 + 1)) ≤
        ((|μ| + |a|) * (r ^ 2 + 1)) / (hopfLyapK r * (r ^ 2 + 1)) :=
      div_le_div_of_nonneg_right ((le_abs_self _).trans hnum) (by positivity)
    have hmul : (|μ| + |a|) * (r ^ 2 + 1) ≤ (|μ| + |a|) * (hopfLyapK r * (r ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hk_ge) (by positivity)
    exact hdiv.trans ((div_le_iff₀ (by positivity)).mpr hmul)
  · exact div_le_self (sq_nonneg σ)
      (one_le_mul_of_one_le_of_one_le hk_ge (by nlinarith [sq_nonneg r]))

/-- Existence of an invariant probability measure for `hopfGenerator μ a b σ` whenever
`0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`, via Foster–Lyapunov coercivity on `(0, ∞) × AddCircle π`. -/
theorem exists_isHopfInvariantProbMeasure {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    ∃ μtilde : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi),
      IsHopfInvariantProbMeasure μ a b σ μtilde := by
  let logH : Set.Ioi (0 : ℝ) ≃ₜ ℝ :=
    { toFun := fun r ↦ Real.log r.1
      invFun := fun u ↦ ⟨Real.exp u, Real.exp_pos u⟩
      left_inv := fun r ↦ Subtype.ext (Real.exp_log r.2)
      right_inv := fun u ↦ Real.log_exp u
      continuous_toFun := Real.continuousOn_log.comp_continuous continuous_subtype_val
        fun r ↦ r.2.ne'
      continuous_invFun := Real.continuous_exp.subtype_mk _ }
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have : SigmaCompactSpace (Set.Ioi (0 : ℝ)) :=
    ⟨⟨fun n ↦ logH.symm '' Set.Icc (-(n : ℝ)) n,
      fun _ ↦ isCompact_Icc.image logH.symm.continuous,
      Set.eq_univ_of_forall fun r ↦ Set.mem_iUnion.mpr (by
        obtain ⟨n, hn⟩ := exists_nat_ge |Real.log r.1|
        exact ⟨n, Real.log r.1, abs_le.mp (le_trans le_rfl hn),
          Subtype.ext (Real.exp_log r.2)⟩)⟩⟩
  let 𝒟 : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) :=
    {φ | IsHopfSmooth 2 φ ∧ HasCompactSupport φ}
  have hV_sm : IsHopfSmooth 2 hopfLyapV :=
    isHopfSmooth_fst_comp_Ioi (((contDiffOn_id.pow 2).add hopfLyapK_contDiffOn).of_le (by simp))
  have hcocomp : ∀ {f : ℝ → ℝ},
      Tendsto f (𝓝[>] 0) atTop → Tendsto f atTop atTop →
      Tendsto (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ f p.1.1) (cocompact _) atTop := by
    intro f hf0 hf_top
    rw [Filter.tendsto_atTop]; intro M
    obtain ⟨U, hU_open, hU0, hU⟩ := mem_nhdsWithin.mp (hf0.eventually (eventually_ge_atTop M))
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hU_open 0 hU0
    obtain ⟨R, hR⟩ := (hf_top.eventually (eventually_ge_atTop M)).exists_forall_of_atTop
    let R' := max R (ε + 1)
    let K : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi) :=
      (logH.symm '' Set.Icc (Real.log ε) (Real.log R')) ×ˢ Set.univ
    filter_upwards [mem_cocompact.mpr ⟨K, (isCompact_Icc.image logH.symm.continuous).prod
      isCompact_univ, subset_rfl⟩] with p hp
    have hnot : ¬ (ε ≤ p.1.1 ∧ p.1.1 ≤ R') := by
      rintro ⟨h1, h2⟩; apply hp
      exact ⟨⟨Real.log p.1.1, ⟨Real.log_le_log hε_pos h1, Real.log_le_log p.1.2 h2⟩,
        Subtype.ext (Real.exp_log p.1.2)⟩, trivial⟩
    rcases lt_or_ge p.1.1 ε with hlt | hge
    · exact hU ⟨hε_ball (by simpa [Real.dist_eq, abs_of_pos p.1.2] using hlt), p.1.2⟩
    · exact hR p.1.1 ((le_max_left R (ε + 1)).trans (lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩).le)
  have hV_cocompact : Tendsto hopfLyapV (cocompact _) atTop := by
    refine hcocomp ?_ ?_
    · rw [Filter.tendsto_atTop]; intro M
      let δ := min (1 : ℝ) (Real.exp (-((max M 1) ^ 2)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.exp_pos _)
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr0, hrδ⟩
      have hrexp : r < Real.exp (-((max M 1) ^ 2)) := hrδ.trans_le (min_le_right _ _)
      have hsq_lt : r ^ 2 < Real.exp (-(2 * (max M 1) ^ 2)) := by
        calc r ^ 2 < (Real.exp (-((max M 1) ^ 2))) ^ 2 :=
              pow_lt_pow_left₀ hrexp hr0.le two_ne_zero
          _ = Real.exp (-(2 * (max M 1) ^ 2)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      rw [Real.exp_neg] at hsq_lt
      have hinv_gt : Real.exp (2 * (max M 1) ^ 2) < (r ^ 2)⁻¹ :=
        (lt_inv_comm₀ (sq_pos_of_pos hr0) (Real.exp_pos _)).mp hsq_lt
      have hlog_ge : 2 * (max M 1) ^ 2 ≤ Real.log (1 + (r ^ 2)⁻¹) := by
        rw [← Real.log_exp (2 * (max M 1) ^ 2)]
        exact Real.log_le_log (Real.exp_pos _) (by linarith)
      have hk_ge : max M 1 ≤ hopfLyapK r :=
        Real.le_sqrt_of_sq_le (by nlinarith [le_max_right M 1])
      dsimp only [hopfLyapR]; linarith [sq_nonneg r, le_max_left M 1]
    · rw [Filter.tendsto_atTop]; intro M
      filter_upwards [eventually_ge_atTop (Real.sqrt (max M 0))] with r hr
      have hsq : max M 0 ≤ r ^ 2 := by
        calc max M 0 = (Real.sqrt (max M 0)) ^ 2 := (Real.sq_sqrt (le_max_right M 0)).symm
          _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
      have hk_nn : 0 ≤ hopfLyapK r := Real.sqrt_nonneg _
      dsimp only [hopfLyapR]; change M ≤ r ^ 2 + hopfLyapK r
      linarith [le_max_left M 0]
  let D₀ : ℝ := (if 0 < a then μ ^ 2 / (2 * a) else 0) + 3 * σ ^ 2 + |μ| + |a|
  have hD₀_nn : 0 ≤ D₀ := by
    dsimp only [D₀]
    have : 0 ≤ (if 0 < a then μ ^ 2 / (2 * a) else 0) := by split_ifs <;> positivity
    positivity
  have hLV_le : ∀ p, hopfGenerator μ a b σ hopfLyapV p ≤ D₀ := fun p ↦ by
    have hquad : 2 * μ * p.1.1 ^ 2 - 2 * a * p.1.1 ^ 4 ≤ if 0 < a then μ ^ 2 / (2 * a) else 0 := by
      rcases ha with ha_pos | ⟨rfl, hμ_neg⟩
      · split_ifs
        have : 0 ≤ 2 * a * (p.1.1 ^ 2 - μ / (2 * a)) ^ 2 := by positivity
        have hid : 2 * μ * p.1.1 ^ 2 - 2 * a * p.1.1 ^ 4 =
            μ ^ 2 / (2 * a) - 2 * a * (p.1.1 ^ 2 - μ / (2 * a)) ^ 2 := by
          field_simp [ha_pos.ne']; ring
        linarith
      · split_ifs with hlt
        · exact absurd hlt (lt_irrefl 0)
        · nlinarith [sq_nonneg p.1.1]
    obtain ⟨ht1, ht2⟩ := hopfLyapV_tail_bounds (μ := μ) (a := a) (σ := σ) p.1.2
    have ht3 : 0 ≤ (σ ^ 2 / 2) / (hopfLyapK p.1.1 ^ 3 * p.1.1 ^ 2 * (p.1.1 ^ 2 + 1) ^ 2) := by
      have : 1 ≤ hopfLyapK p.1.1 := hopfLyapK_ge_one p.1.2
      have : 0 < p.1.1 := p.1.2
      positivity
    rw [hopfLyapV_generator_eq p]; dsimp only [D₀]; linarith
  have hLV_cocompact :
      Tendsto (fun p ↦ -hopfGenerator μ a b σ hopfLyapV p) (cocompact _) atTop := by
    let gLV : ℝ → ℝ := fun r ↦ -(2 * μ * r ^ 2 - 2 * a * r ^ 4 + 2 * σ ^ 2 +
      (-(μ - a * r ^ 2)) / (hopfLyapK r * (r ^ 2 + 1)) +
      σ ^ 2 / (hopfLyapK r * (r ^ 2 + 1) ^ 2) -
      (σ ^ 2 / 2) / (hopfLyapK r ^ 3 * r ^ 2 * (r ^ 2 + 1) ^ 2))
    have hEq : (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
          -hopfGenerator μ a b σ hopfLyapV p) = fun p ↦ gLV p.1.1 :=
      funext fun p ↦ congrArg Neg.neg (hopfLyapV_generator_eq p)
    rw [hEq]
    refine hcocomp ?_ ?_
    · rw [Filter.tendsto_atTop]; intro M
      let ε := min (1 : ℝ) ((σ ^ 2 / 400) / (max M 0 + 3 * σ ^ 2 + 3 * |μ| + 3 * |a| + 1))
      filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity) : 0 < ε)] with r ⟨hr0, hrε⟩
      have hr1 : r ≤ 1 := hrε.le.trans (min_le_left _ _)
      have hk_ge : 1 ≤ hopfLyapK r := hopfLyapK_ge_one hr0
      have hk3_le : hopfLyapK r ^ 3 ≤ 50 / r := by
        have hk4 : hopfLyapK r ^ 4 ≤ 50 / r := hopfLyapK_pow_four_le hr0 hr1
        nlinarith [pow_nonneg (by linarith : 0 ≤ hopfLyapK r) 3, hk_ge]
      have hr2_le : r ^ 2 ≤ 1 := by nlinarith
      have hr21 : (r ^ 2 + 1) ^ 2 ≤ 4 := by
        have : r ^ 2 + 1 ≤ 2 := by linarith
        nlinarith
      have hden_le : hopfLyapK r ^ 3 * r ^ 2 * (r ^ 2 + 1) ^ 2 ≤ 200 * r := by
        calc hopfLyapK r ^ 3 * r ^ 2 * (r ^ 2 + 1) ^ 2
            ≤ (50 / r) * r ^ 2 * 4 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hk3_le (sq_nonneg r))
                hr21 (by positivity) (by positivity)
          _ = 200 * r := by field_simp [hr0.ne']; ring
      have hterm_ge : σ ^ 2 / (400 * r) ≤
          (σ ^ 2 / 2) / (hopfLyapK r ^ 3 * r ^ 2 * (r ^ 2 + 1) ^ 2) := by
        rw [show σ ^ 2 / (400 * r) = (σ ^ 2 / 2) / (200 * r) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      obtain ⟨ht1, ht2⟩ := hopfLyapV_tail_bounds (μ := μ) (a := a) (σ := σ) hr0
      have hpoly_le : 2 * μ * r ^ 2 - 2 * a * r ^ 4 ≤ 2 * |μ| + 2 * |a| := by
        have h1 : 2 * μ * r ^ 2 ≤ 2 * |μ| := by
          have : μ ≤ |μ| := le_abs_self μ
          have : 0 ≤ 2 * |μ| := by positivity
          nlinarith
        have hr4 : r ^ 4 ≤ 1 := by
          calc r ^ 4 = (r ^ 2) ^ 2 := by ring
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ (sq_nonneg r) hr2_le 2
            _ = 1 := one_pow 2
        have h2 : -2 * a * r ^ 4 ≤ 2 * |a| := by
          calc -2 * a * r ^ 4 = (-2 * a) * r ^ 4 := by ring
            _ ≤ (2 * |a|) * r ^ 4 := mul_le_mul_of_nonneg_right (by linarith [neg_le_abs a])
                (pow_nonneg hr0.le 4)
            _ ≤ (2 * |a|) * 1 := mul_le_mul_of_nonneg_left hr4 (by positivity)
            _ = 2 * |a| := mul_one _
        linarith
      have hsmall : max M 0 + 3 * σ ^ 2 + 3 * |μ| + 3 * |a| + 1 ≤ σ ^ 2 / (400 * r) := by
        have hlt : r < (σ ^ 2 / 400) / (max M 0 + 3 * σ ^ 2 + 3 * |μ| + 3 * |a| + 1) :=
          hrε.trans_le (min_le_right _ _)
        have hdiv := (lt_div_iff₀ hr0).mpr (by rwa [lt_div_iff₀ (by positivity), mul_comm] at hlt)
        linarith [show (σ ^ 2 / 400) / r = σ ^ 2 / (400 * r) by ring]
      dsimp only [gLV]; linarith [le_max_left M 0]
    · rw [Filter.tendsto_atTop]; intro M
      have hpoly : Tendsto (fun r : ℝ ↦ -(2 * μ * r ^ 2 - 2 * a * r ^ 4)) atTop atTop := by
        rcases ha with ha_pos | ⟨rfl, hμ_neg⟩
        · have heq : (fun r : ℝ ↦ -(2 * μ * r ^ 2 - 2 * a * r ^ 4)) =
              fun r ↦ r ^ 2 * (2 * a * r ^ 2 - 2 * μ) := funext fun r ↦ by ring
          rw [heq]
          exact (tendsto_pow_atTop two_ne_zero).atTop_mul_atTop₀
            (((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)).atTop_add
              tendsto_const_nhds)
        · have heq : (fun r : ℝ ↦ -(2 * μ * r ^ 2 - 2 * 0 * r ^ 4)) =
              fun r ↦ (-2 * μ) * r ^ 2 := funext fun r ↦ by ring
          rw [heq]; exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by linarith)
      filter_upwards [hpoly.eventually (eventually_ge_atTop (M + 3 * σ ^ 2 + |μ| + |a|)),
        eventually_gt_atTop (0 : ℝ)] with r hrM hr0
      obtain ⟨ht1, ht2⟩ := hopfLyapV_tail_bounds (μ := μ) (a := a) (σ := σ) hr0
      have hk_ge : 1 ≤ hopfLyapK r := hopfLyapK_ge_one hr0
      have h3 : 0 ≤ (σ ^ 2 / 2) / (hopfLyapK r ^ 3 * r ^ 2 * (r ^ 2 + 1) ^ 2) := by positivity
      dsimp only [gLV]; linarith
  obtain ⟨μtilde, hprob, hinv, _⟩ := exists_invariant_probMeasure_of_fosterLyapunov
    (𝒟 := 𝒟) (L := hopfGenerator μ a b σ) (V := hopfLyapV) (LV := hopfGenerator μ a b σ hopfLyapV)
    (D₀ := D₀)
    ⟨isHopfSmooth_const 2 0, HasCompactSupport.zero⟩
    (fun h₁ h₂ ↦ ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩)
    (fun c _ h ↦ ⟨h.1.smul c, h.2.smul_left⟩)
    (fun h ↦ h.1.continuous)
    (fun h ↦ h.2)
    (hopfGenerator_const μ a b σ 0)
    (fun h₁ h₂ ↦ funext (hopfGenerator_add μ a b σ h₁.1 h₂.1))
    (fun c _ h ↦ funext (hopfGenerator_smul μ a b σ c _))
    (fun h ↦ h.1.continuous_hopfGenerator μ a b σ)
    (fun h ↦ HasCompactSupport.hopfGenerator μ a b σ h.2)
    hV_sm.continuous hV_cocompact (hV_sm.continuous_hopfGenerator μ a b σ)
    hD₀_nn hLV_le hLV_cocompact
    (fun {c φ p₀} hc hφ hmax ↦ by
      have hu_sm : IsHopfSmooth 2 (c • hopfLyapV + φ) := (hV_sm.smul c).add hφ.1
      have hnonpos := hopfGenerator_nonpos_of_isLocalMax μ a b σ hu_sm (.of_forall hmax)
      rw [hopfGenerator_add μ a b σ (hV_sm.smul c) hφ.1, hopfGenerator_smul μ a b σ c hopfLyapV]
        at hnonpos
      exact hnonpos)
  exact ⟨μtilde, hprob, fun φ hφ_sm hφ_supp ↦ (hinv φ ⟨hφ_sm, hφ_supp⟩).2⟩

end Papers.arxiv_2312_03962

end
