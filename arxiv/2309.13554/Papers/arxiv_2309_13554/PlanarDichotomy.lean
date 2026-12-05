/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang, "A
   Novel Stochastic Interacting Particle-Field Algorithm for 3D Parabolic-Parabolic Keller-Segel
   Chemotaxis System", arXiv:2309.13554, https://arxiv.org/abs/2309.13554, DOI:
   https://doi.org/10.1007/s10915-025-02816-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13554.KellerSegelPDE
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# 2D Parabolic-Elliptic Keller-Segel Critical-Mass Dichotomy and Second-Moment Identity

Exact planar Newtonian potential on $\mathbb{R}^2$, regularity, gradient, and Poisson equation
$\Delta c = -\rho$ under compact support and whole-space weighted $L^1$ decay, whole-space
second-moment evolution, end-to-end subcritical variance expansion ($0 < M < 8\pi$) and
supercritical finite-time lifespan obstruction ($M > 8\pi$) from `IsClassicalKellerSegelOn` and
mass conservation, and whole-space Gaussian and compact bump non-vacuity witnesses.

## Main declarations

* `Papers.«arxiv-2309.13554».equivFin2Complex`, `Papers.«arxiv-2309.13554».planarPotential2D`,
  `Papers.«arxiv-2309.13554».contDiff_planarPotential2D`,
  `Papers.«arxiv-2309.13554».laplacian_planarPotential2D`,
  `Papers.«arxiv-2309.13554».contDiff_planarPotential2D_of_decay`,
  `Papers.«arxiv-2309.13554».gradient_planarPotential2D_of_decay`,
  `Papers.«arxiv-2309.13554».laplacian_planarPotential2D_of_decay`.
* `Papers.«arxiv-2309.13554».HasPlanarSecondMomentDecay`,
  `Papers.«arxiv-2309.13554».integral_norm_sq_mul_pointwiseDiv_ksFlux_planarPotential2D_of_decay`,
  `Papers.«arxiv-2309.13554».integral_norm_sq_mul_pointwiseDiv_ksFlux_planarPotential2D`,
  `Papers.«arxiv-2309.13554».hasDerivAt_secondMoment_planarKS`,
  `Papers.«arxiv-2309.13554».secondMoment_strictMono_of_mass_lt_eight_pi`,
  `Papers.«arxiv-2309.13554».no_global_planarKS_of_mass_gt_eight_pi`,
  `Papers.«arxiv-2309.13554».gaussian2D_planarPotential_secondMoment_witness`,
  `Papers.«arxiv-2309.13554».exists_compact_bump_supercritical_flux_neg`,
  `Papers.«arxiv-2309.13554».exists_compact_bump_subcritical_flux_pos`.

## Source correspondence

* `arXiv:2309.13554` (`TDKS-JSC-Final.tex`): Section 2.1 (Eqs. (5)–(6), lines 143-156) and
  Section 2.2 (line 186).
-/

public section
noncomputable section
namespace Papers.arxiv_2309_13554

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti
open TauCeti.PDE
open scoped ContDiff Convolution Gradient RealInnerProductSpace Topology

/-! ### Planar Isometric Equivalence and Newtonian Potential -/

/-- Canonical isometric isomorphism between $\mathbb{R}^2$ and $\mathbb{C}$. -/
def equivFin2Complex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Coordinate action of `equivFin2Complex`. -/
theorem equivFin2Complex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    equivFin2Complex x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by rw [equivFin2Complex]; rfl

/-- Planar Newtonian potential $c(x) = -(2\pi)^{-1}\int_{\mathbb{R}^2}\ln\|x-y\|f(y)\,dy$. -/
def planarPotential2D (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (TauCeti.planarNewtonianKernel ⋆ (f ∘ equivFin2Complex.symm)) (equivFin2Complex x)

/-- Defining formula for `planarPotential2D`. -/
theorem planarPotential2D_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPotential2D f x =
      (TauCeti.planarNewtonianKernel ⋆ (f ∘ equivFin2Complex.symm)) (equivFin2Complex x) := by
  rw [planarPotential2D]

/-- Smoothness of `planarPotential2D f` when `f` is `C^k` with compact support. -/
theorem contDiff_planarPotential2D {k : ℕ∞} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) : ContDiff ℝ k (planarPotential2D f) := by
  have hf' : ContDiff ℝ k (f ∘ equivFin2Complex.symm) := hf.comp equivFin2Complex.symm.contDiff
  have hc' : HasCompactSupport (f ∘ equivFin2Complex.symm) :=
    hc.comp_homeomorph equivFin2Complex.symm.toHomeomorph
  rw [show planarPotential2D f =
      (TauCeti.planarNewtonianKernel ⋆ (f ∘ equivFin2Complex.symm)) ∘ equivFin2Complex from
    funext fun x ↦ planarPotential2D_def f x]
  exact (TauCeti.contDiff_planarNewtonianKernel_convolution hf' hc').comp
    equivFin2Complex.contDiff

/-- Poisson's equation $\Delta (\mathrm{planarPotential2D}\, f) = -f$ under compact support. -/
theorem laplacian_planarPotential2D {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) : Δ (planarPotential2D f) = -f := by
  have hf' : ContDiff ℝ 2 (f ∘ equivFin2Complex.symm) := hf.comp equivFin2Complex.symm.contDiff
  have hc' : HasCompactSupport (f ∘ equivFin2Complex.symm) :=
    hc.comp_homeomorph equivFin2Complex.symm.toHomeomorph
  funext x
  rw [show planarPotential2D f =
      (TauCeti.planarNewtonianKernel ⋆ (f ∘ equivFin2Complex.symm)) ∘ equivFin2Complex from
    funext fun y ↦ planarPotential2D_def f y,
    laplacian_comp_linearIsometryEquiv_right equivFin2Complex,
    TauCeti.laplacian_planarNewtonianKernel_convolution hf' hc']
  simp [Function.comp_def]

/-! ### Whole-Space Rapid-Decay Regularity, Gradient, and Poisson Equation -/

private lemma integrable_comp_equivFin2Complex_symm {F : Type*} [NormedAddCommGroup F]
    {h : EuclideanSpace ℝ (Fin 2) → F} (hh : Integrable h volume) :
    Integrable (h ∘ equivFin2Complex.symm) volume :=
  (equivFin2Complex.symm.measurePreserving.integrable_comp_emb
    equivFin2Complex.symm.toMeasurableEquiv.measurableEmbedding).mpr hh

private def planarBump0 : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
private def planarFarKernel (u : ℂ) : ℝ := (1 - planarBump0 u) * TauCeti.planarNewtonianKernel u

private lemma contDiff_planarFarKernel {n : ℕ∞} : ContDiff ℝ n planarFarKernel := by
  rw [contDiff_iff_contDiffAt]; intro u
  rcases eq_or_ne u 0 with rfl | hu
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (planarBump0.eventuallyEq_one.mono fun z hz ↦ by simp [planarFarKernel, hz])
  · exact (contDiffAt_const.sub planarBump0.contDiffAt).mul
      (TauCeti.contDiffAt_planarNewtonianKernel (n := n) hu)

private lemma planarFarKernel_eq_of_one_le {u : ℂ} (hu : 1 ≤ ‖u‖) :
    planarFarKernel u = TauCeti.planarNewtonianKernel u := by
  have hb := planarBump0.zero_of_le_dist (by simpa [planarBump0, dist_zero_right] using hu)
  simp [planarFarKernel, hb]

private lemma fderiv_planarFarKernel_of_one_lt {u : ℂ} (hu : 1 < ‖u‖) :
    fderiv ℝ planarFarKernel u = fderiv ℝ TauCeti.planarNewtonianKernel u :=
  Filter.EventuallyEq.fderiv_eq <|
    Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hu) fun _ hz ↦
      planarFarKernel_eq_of_one_le hz.le

private lemma laplacian_planarFarKernel_of_one_lt {u : ℂ} (hu : 1 < ‖u‖) :
    Δ planarFarKernel u = 0 := by
  have hfd : fderiv ℝ planarFarKernel =ᶠ[𝓝 u] fderiv ℝ TauCeti.planarNewtonianKernel :=
    Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hu) fun _ hz ↦
      fderiv_planarFarKernel_of_one_lt hz
  rw [TauCeti.laplacian_eq_traceL, hfd.fderiv_eq, ← TauCeti.laplacian_eq_traceL,
    TauCeti.laplacian_planarNewtonianKernel]

private lemma exists_norm_planarFarKernel_le :
    ∃ C₀ : ℝ, ∀ u : ℂ, ‖planarFarKernel u‖ ≤ C₀ * (1 + ‖u‖) := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (contDiff_planarFarKernel (n := 0)).continuous.continuousOn
  set C₀ := max (max B₀ 0) (2 * Real.pi)⁻¹
  have hC₀ : 0 ≤ C₀ := le_trans (by positivity) (le_max_right _ _)
  refine ⟨C₀, fun u ↦ ?_⟩
  by_cases hu : u ∈ closedBall (0 : ℂ) 1
  · exact ((hB₀ u hu).trans ((le_max_left B₀ 0).trans (le_max_left _ _))).trans
      (le_mul_of_one_le_right hC₀ (by linarith [norm_nonneg u]))
  · rw [mem_closedBall_zero_iff, not_le] at hu
    rw [planarFarKernel_eq_of_one_le hu.le, TauCeti.planarNewtonianKernel_def, norm_mul, norm_neg,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.log_nonneg hu.le)]
    exact mul_le_mul (le_max_right _ _)
      (by linarith [Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hu)])
      (Real.log_nonneg hu.le) hC₀

private lemma exists_norm_fderiv_planarFarKernel_le :
    ∃ C₁ : ℝ, ∀ u : ℂ, ‖fderiv ℝ planarFarKernel u‖ ≤ C₁ := by
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    ((contDiff_planarFarKernel (n := 1)).continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max (max B₁ 0) (2 * Real.pi)⁻¹, fun u ↦ ?_⟩
  by_cases hu : u ∈ closedBall (0 : ℂ) 2
  · exact (hB₁ u hu).trans ((le_max_left B₁ 0).trans (le_max_left _ _))
  · rw [mem_closedBall_zero_iff, not_le] at hu
    rw [fderiv_planarFarKernel_of_one_lt (by linarith), TauCeti.norm_fderiv_planarNewtonianKernel]
    exact (inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])).trans (le_max_right _ _)

private lemma exists_norm_fderiv2_planarFarKernel_le :
    ∃ C₂ : ℝ, ∀ u : ℂ, ‖fderiv ℝ (fderiv ℝ planarFarKernel) u‖ ≤ C₂ := by
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ planarFarKernel)) :=
    ((contDiff_planarFarKernel (n := 2)).fderiv_right (m := 1) le_rfl).continuous_fderiv
      one_ne_zero
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hcont2.continuousOn
  set κ : ℝ := 3 * (2 * Real.pi)⁻¹
  refine ⟨max (max B₂ 0) κ, fun u ↦ ?_⟩
  by_cases hu : u ∈ closedBall (0 : ℂ) 2
  · exact (hB₂ u hu).trans ((le_max_left B₂ 0).trans (le_max_left _ _))
  · rw [mem_closedBall_zero_iff, not_le] at hu
    have hu1 : 1 < ‖u‖ := by linarith
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hfd_ev : fderiv ℝ planarFarKernel =ᶠ[𝓝 u] fderiv ℝ TauCeti.planarNewtonianKernel :=
      Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hu1) fun _ ↦
        fderiv_planarFarKernel_of_one_lt
    let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
    have hfun : fderiv ℝ TauCeti.planarNewtonianKernel =
        ((fun z : ℂ ↦ -(2 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹) • ⇑L) :=
      funext fun z ↦ by
        dsimp only [Pi.smul_apply, L]; exact TauCeti.fderiv_planarNewtonianKernel z
    have hφ : HasFDerivAt (fun z : ℂ ↦ -(2 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹)
        ((-(2 * Real.pi)⁻¹) • ((-((‖u‖ ^ 2) ^ 2)⁻¹) • ((2 : ℕ) • L u))) u :=
      ((hasDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0))).comp_hasFDerivAt u
        (hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_smul (-(2 * Real.pi)⁻¹)
    rw [hfd_ev.fderiv_eq, hfun, (hφ.smul L.hasFDerivAt).fderiv]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
      (le_max_right _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Real.norm_eq_abs]
    have hu_sq : 1 ≤ ‖u‖ ^ 2 := by nlinarith
    have hvw : |⟪v, w⟫_ℝ| ≤ ‖v‖ * ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm v w
    have huv : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm u v
    have huw : |⟪u, w⟫_ℝ| ≤ ‖u‖ * ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm u w
    have ht1 : |-(2 * Real.pi)⁻¹ * (‖u‖ ^ 2)⁻¹ * ⟪v, w⟫_ℝ| ≤ (2 * Real.pi)⁻¹ * (‖v‖ * ‖w‖) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact mul_le_mul (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hu_sq))
        hvw (abs_nonneg _) (by positivity)
    have ht2 : |-(2 * Real.pi)⁻¹ * (-((‖u‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪u, v⟫_ℝ)) * ⟪u, w⟫_ℝ| ≤
        2 * (2 * Real.pi)⁻¹ * (‖v‖ * ‖w‖) := by
      rw [show -(2 * Real.pi)⁻¹ * (-((‖u‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪u, v⟫_ℝ)) * ⟪u, w⟫_ℝ =
          (2 * (2 * Real.pi)⁻¹ * (‖u‖ ^ 4)⁻¹) * (⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ) by ring,
        abs_mul, abs_of_pos (by positivity), abs_mul]
      have hp : |⟪u, v⟫_ℝ| * |⟪u, w⟫_ℝ| ≤ ‖u‖ ^ 2 * (‖v‖ * ‖w‖) :=
        (mul_le_mul huv huw (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hd1 : (‖u‖ ^ 4)⁻¹ * ‖u‖ ^ 2 ≤ 1 := (inv_mul_le_iff₀ (by positivity)).mpr (by nlinarith)
      calc (2 * (2 * Real.pi)⁻¹ * (‖u‖ ^ 4)⁻¹) * (|⟪u, v⟫_ℝ| * |⟪u, w⟫_ℝ|)
          ≤ 2 * (2 * Real.pi)⁻¹ * (((‖u‖ ^ 4)⁻¹ * ‖u‖ ^ 2) * (‖v‖ * ‖w‖)) :=
            (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
        _ ≤ 2 * (2 * Real.pi)⁻¹ * (‖v‖ * ‖w‖) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd1 (by positivity))
              (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp [κ]; ring))

private lemma contDiff_two_planarFarKernel_integral {h : ℂ → ℝ}
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_wt : Integrable (fun y : ℂ ↦ (1 + ‖y‖) * ‖h y‖) volume) :
    ContDiff ℝ 2 (fun w : ℂ ↦ ∫ y : ℂ, planarFarKernel (w - y) * h y) ∧
      (∀ w : ℂ, Integrable (fun y : ℂ ↦ planarFarKernel (w - y) * h y) volume) ∧
      (∀ w : ℂ, fderiv ℝ (fun z : ℂ ↦ ∫ y : ℂ, planarFarKernel (z - y) * h y) w =
        ∫ y : ℂ, h y • fderiv ℝ planarFarKernel (w - y)) ∧
      (∀ w : ℂ, Δ (fun z : ℂ ↦ ∫ y : ℂ, planarFarKernel (z - y) * h y) w =
        ∫ y : ℂ, h y * Δ planarFarKernel (w - y)) := by
  have hh_int : Integrable h volume := hh_wt.mono' hh_meas
    (ae_of_all _ fun y ↦ le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg y]))
  obtain ⟨C₀, hK₀⟩ := exists_norm_planarFarKernel_le
  obtain ⟨C₁, hK₁⟩ := exists_norm_fderiv_planarFarKernel_le
  obtain ⟨C₂, hK₂⟩ := exists_norm_fderiv2_planarFarKernel_le
  have hK_cd : ContDiff ℝ 2 planarFarKernel := contDiff_planarFarKernel
  have hK'_cd : ContDiff ℝ 1 (fderiv ℝ planarFarKernel) := hK_cd.fderiv_right (m := 1) le_rfl
  have hK''_cont : Continuous (fderiv ℝ (fderiv ℝ planarFarKernel)) :=
    hK'_cd.continuous_fderiv one_ne_zero
  have hint0 : ∀ w : ℂ, Integrable (fun y : ℂ ↦ planarFarKernel (w - y) * h y) volume :=
    fun w ↦ by
      have hm : AEStronglyMeasurable (fun y : ℂ ↦ planarFarKernel (w - y) * h y) volume :=
        (hK_cd.continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hh_meas
      refine (hh_wt.const_mul (max C₀ 0 * (1 + ‖w‖))).mono' hm (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul]
      have hsub : 1 + ‖w - y‖ ≤ (1 + ‖w‖) * (1 + ‖y‖) := by
        have htri := norm_sub_le w y; nlinarith [norm_nonneg w, norm_nonneg y]
      have h0 := (hK₀ (w - y)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
      exact (mul_le_mul_of_nonneg_right
        (h0.trans (mul_le_mul_of_nonneg_left hsub (by positivity))) (norm_nonneg _)).trans_eq
        (by ring)
  let Φ : ℂ → ℝ := fun w ↦ ∫ y : ℂ, planarFarKernel (w - y) * h y
  let Φ₁ : ℂ → ℂ →L[ℝ] ℝ := fun w ↦ ∫ y : ℂ, h y • fderiv ℝ planarFarKernel (w - y)
  let Φ₂ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun w ↦ ∫ y, h y • fderiv ℝ (fderiv ℝ planarFarKernel) (w - y)
  have hF₁_meas : ∀ w, AEStronglyMeasurable (fun y ↦ h y • fderiv ℝ planarFarKernel (w - y))
      volume := fun _ ↦ hh_meas.smul
    (hK'_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF₂_meas : ∀ w, AEStronglyMeasurable
      (fun y ↦ h y • fderiv ℝ (fderiv ℝ planarFarKernel) (w - y)) volume := fun _ ↦
    hh_meas.smul (hK''_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint1 : ∀ w, Integrable (fun y ↦ h y • fderiv ℝ planarFarKernel (w - y)) volume := fun w ↦
    (hh_int.norm.const_mul C₁).mono' (hF₁_meas w) (ae_of_all _ fun y ↦ by
      rw [norm_smul, mul_comm C₁]; exact mul_le_mul_of_nonneg_left (hK₁ _) (norm_nonneg _))
  have hint2 : ∀ w, Integrable (fun y ↦ h y • fderiv ℝ (fderiv ℝ planarFarKernel) (w - y))
      volume := fun w ↦ (hh_int.norm.const_mul C₂).mono' (hF₂_meas w) (ae_of_all _ fun y ↦ by
    rw [norm_smul, mul_comm C₂]; exact mul_le_mul_of_nonneg_left (hK₂ _) (norm_nonneg _))
  have hΦ_deriv : ∀ w : ℂ, HasFDerivAt Φ (Φ₁ w) w := fun w ↦ by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z y ↦ planarFarKernel (z - y) * h y)
      (F' := fun z y ↦ h y • fderiv ℝ planarFarKernel (z - y)) (bound := fun y ↦ C₁ * ‖h y‖)
      univ_mem (Eventually.of_forall fun z ↦ (hint0 z).aestronglyMeasurable) (hint0 w)
      (hF₁_meas w) (ae_of_all _ fun y z _ ↦ by
        rw [norm_smul, mul_comm C₁]; exact mul_le_mul_of_nonneg_left (hK₁ _) (norm_nonneg _))
      (hh_int.norm.const_mul C₁) (ae_of_all _ fun y z _ ↦ ?_)
    have hd := (hK_cd.differentiable two_ne_zero (z - y)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub (hasFDerivAt_const y z))
    rw [sub_zero, ContinuousLinearMap.comp_id] at hd
    exact (hd.const_smul (h y)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hΦ₁_deriv : ∀ w : ℂ, HasFDerivAt Φ₁ (Φ₂ w) w := fun w ↦ by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z y ↦ h y • fderiv ℝ planarFarKernel (z - y))
      (F' := fun z y ↦ h y • fderiv ℝ (fderiv ℝ planarFarKernel) (z - y))
      (bound := fun y ↦ C₂ * ‖h y‖) univ_mem (Eventually.of_forall hF₁_meas) (hint1 w)
      (hF₂_meas w) (ae_of_all _ fun y z _ ↦ by
        rw [norm_smul, mul_comm C₂]; exact mul_le_mul_of_nonneg_left (hK₂ _) (norm_nonneg _))
      (hh_int.norm.const_mul C₂) (ae_of_all _ fun y z _ ↦ ?_)
    have hd := (hK'_cd.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub (hasFDerivAt_const y z))
    rw [sub_zero, ContinuousLinearMap.comp_id] at hd
    exact (hd.const_smul (h y)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hΦ₂_cont : Continuous Φ₂ := continuous_iff_continuousAt.mpr fun w₀ ↦
    tendsto_integral_filter_of_dominated_convergence (fun y ↦ C₂ * ‖h y‖)
      (Eventually.of_forall hF₂_meas) (Eventually.of_forall fun _ ↦ ae_of_all _ fun y ↦ by
        rw [norm_smul, mul_comm C₂]; exact mul_le_mul_of_nonneg_left (hK₂ _) (norm_nonneg _))
      (hh_int.norm.const_mul C₂) (ae_of_all _ fun y ↦ ((continuous_const (y := h y)).smul
        (hK''_cont.comp (continuous_sub_right y))).tendsto w₀)
  have hΦ₁_cd : ContDiff ℝ 1 Φ₁ := contDiff_one_iff_hasFDerivAt.mpr ⟨Φ₂, hΦ₂_cont, hΦ₁_deriv⟩
  have hΦ_cd : ContDiff ℝ 2 Φ := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num]
    exact (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr ⟨Φ₁, hΦ₁_cd, hΦ_deriv⟩
  have hΦ_fd : ∀ w : ℂ, fderiv ℝ Φ w = Φ₁ w := fun w ↦ (hΦ_deriv w).fderiv
  refine ⟨hΦ_cd, hint0, hΦ_fd, fun w ↦ ?_⟩
  have hfd2 : fderiv ℝ (fderiv ℝ Φ) w = Φ₂ w := by rw [funext hΦ_fd, (hΦ₁_deriv w).fderiv]
  rw [TauCeti.laplacian_eq_traceL, hfd2,
    ← (TauCeti.traceL (E := ℂ) (F := ℝ)).integral_comp_comm (hint2 w)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only [Function.comp_def]; rw [map_smul, smul_eq_mul, ← TauCeti.laplacian_eq_traceL])

private lemma measurable_fderiv_planarNewtonianKernel :
    Measurable (fderiv ℝ TauCeti.planarNewtonianKernel) := by
  rw [funext TauCeti.fderiv_planarNewtonianKernel]
  exact (measurable_const.mul (continuous_norm.measurable.pow_const 2).inv).smul
    (innerSL ℝ).continuous.measurable

private lemma integrable_and_norm_integral_fderiv_planarNewtonianKernel_le
    {g : ℂ → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg_int : Integrable g volume)
    {w₀ : ℂ} {B : ℝ} (hB : ∀ y ∈ closedBall w₀ 1, ‖g y‖ ≤ B) :
    Integrable (fun y : ℂ ↦ g y • fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - y)) volume ∧
      ‖∫ y : ℂ, g y • fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - y)‖ ≤
        max B 0 * (∫ u in closedBall (0 : ℂ) 1, ‖fderiv ℝ TauCeti.planarNewtonianKernel u‖) +
          (2 * Real.pi)⁻¹ * ∫ y : ℂ, ‖g y‖ := by
  set B' := max B 0
  let K₁ : ℂ → ℝ :=
    (closedBall (0 : ℂ) 1).indicator fun u ↦ ‖fderiv ℝ TauCeti.planarNewtonianKernel u‖
  have hK₁_int : Integrable K₁ volume := (integrable_indicator_iff measurableSet_closedBall).mpr
    (TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel.integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) 1)).norm
  let D : ℂ → ℝ := fun y ↦ B' * K₁ (w₀ - y) + (2 * Real.pi)⁻¹ * ‖g y‖
  have hD_int : Integrable D volume :=
    ((hK₁_int.comp_sub_left w₀).const_mul B').add (hg_int.norm.const_mul (2 * Real.pi)⁻¹)
  have hF_meas : AEStronglyMeasurable
      (fun y : ℂ ↦ g y • fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - y)) volume :=
    hg_meas.smul (measurable_fderiv_planarNewtonianKernel.comp
      (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  have h_le : ∀ y : ℂ, ‖g y • fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - y)‖ ≤ D y := fun y ↦ by
    rw [norm_smul]; dsimp only [D, K₁]
    by_cases hmem : w₀ - y ∈ closedBall (0 : ℂ) 1
    · have hy : y ∈ closedBall w₀ 1 := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact mem_closedBall_zero_iff.mp hmem
      rw [indicator_of_mem hmem]
      have h1 := mul_le_mul_of_nonneg_right ((hB y hy).trans (le_max_left B 0))
        (norm_nonneg (fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - y)))
      linarith [mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
        (norm_nonneg (g y))]
    · rw [indicator_of_notMem hmem, mul_zero, zero_add,
        TauCeti.norm_fderiv_planarNewtonianKernel, mul_comm ‖g y‖]
      rw [mem_closedBall_zero_iff, not_le] at hmem
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])) (norm_nonneg _)
  refine ⟨hD_int.mono' hF_meas (ae_of_all _ h_le),
    (norm_integral_le_of_norm_le hD_int (ae_of_all _ h_le)).trans_eq ?_⟩
  rw [integral_add ((hK₁_int.comp_sub_left w₀).const_mul B')
    (hg_int.norm.const_mul (2 * Real.pi)⁻¹), integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self, integral_indicator measurableSet_closedBall]

private lemma integrable_smul_fderiv_planarNewtonianKernel_of_continuous
    {g : ℂ → ℝ} (hg_cont : Continuous g) (hg_int : Integrable g volume) (w₀ : ℂ) :
    Integrable (fun y : ℂ ↦ g y • fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - y)) volume := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall w₀ 1).exists_bound_of_continuousOn hg_cont.continuousOn
  exact (integrable_and_norm_integral_fderiv_planarNewtonianKernel_le
    hg_cont.aestronglyMeasurable hg_int hB).1

private lemma exists_local_split_planarNewtonianKernel {k : ℕ∞} {g : ℂ → ℝ} (hg : ContDiff ℝ k g)
    (hg_wt : Integrable (fun y : ℂ ↦ (1 + ‖y‖) * ‖g y‖) volume) (w₀ : ℂ) :
    ∃ (g₁ g₂ : ℂ → ℝ), ContDiff ℝ k g₁ ∧ HasCompactSupport g₁ ∧ g₁ w₀ = g w₀ ∧
      g = g₁ + g₂ ∧ Continuous g₂ ∧ (∀ y ∈ closedBall w₀ 2, g₂ y = 0) ∧
      (∀ y : ℂ, ‖g₂ y‖ ≤ ‖g y‖) ∧
      ContDiff ℝ 2 (fun w : ℂ ↦ ∫ y : ℂ, planarFarKernel (w - y) * g₂ y) ∧
      (∀ w : ℂ, fderiv ℝ (fun z : ℂ ↦ ∫ y : ℂ, planarFarKernel (z - y) * g₂ y) w =
        ∫ y : ℂ, g₂ y • fderiv ℝ planarFarKernel (w - y)) ∧
      (∀ w : ℂ, Δ (fun z : ℂ ↦ ∫ y : ℂ, planarFarKernel (z - y) * g₂ y) w =
        ∫ y : ℂ, g₂ y * Δ planarFarKernel (w - y)) ∧
      ∀ w ∈ ball w₀ 1, (TauCeti.planarNewtonianKernel ⋆ g) w =
        (TauCeti.planarNewtonianKernel ⋆ g₁) w + ∫ y : ℂ, planarFarKernel (w - y) * g₂ y := by
  let ψ : ContDiffBump w₀ := ⟨2, 3, by norm_num, by norm_num⟩
  let g₁ : ℂ → ℝ := fun y ↦ ψ y * g y
  let g₂ : ℂ → ℝ := fun y ↦ (1 - ψ y) * g y
  have hg₁_cd : ContDiff ℝ k g₁ := ψ.contDiff.mul hg
  have hg₁_cs : HasCompactSupport g₁ := ψ.hasCompactSupport.mono fun y hy ↦
    by_contra fun hn ↦ hy (by simp [g₁, Function.notMem_support.mp hn])
  have hg₁_w₀ : g₁ w₀ = g w₀ := by
    dsimp only [g₁]; rw [ψ.one_of_mem_closedBall (mem_closedBall_self (by norm_num)), one_mul]
  have hg_eq : g = g₁ + g₂ := funext fun y ↦ by dsimp [g₁, g₂]; ring
  have hg₂_cont : Continuous g₂ := (continuous_const.sub ψ.continuous).mul hg.continuous
  have hg₂_zero : ∀ y ∈ closedBall w₀ 2, g₂ y = 0 := fun y hy ↦ by
    dsimp only [g₂]; rw [ψ.one_of_mem_closedBall hy, sub_self, zero_mul]
  have hg₂_le : ∀ y : ℂ, ‖g₂ y‖ ≤ ‖g y‖ := fun y ↦ by
    dsimp only [g₂]; rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ψ.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 ψ.nonneg)
  have hg₂_wt : Integrable (fun y : ℂ ↦ (1 + ‖y‖) * ‖g₂ y‖) volume :=
    hg_wt.mono' ((continuous_const.add continuous_norm).mul hg₂_cont.norm).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hg₂_le y) (by positivity))
  obtain ⟨hΦ_cd, hΦ_int0, hΦ_fd, hΦ_Δ⟩ :=
    contDiff_two_planarFarKernel_integral hg₂_cont.aestronglyMeasurable hg₂_wt
  have hker_eq : ∀ w ∈ ball w₀ 1, ∀ y : ℂ,
      TauCeti.planarNewtonianKernel (w - y) * g₂ y = planarFarKernel (w - y) * g₂ y := by
    intro w hw y
    by_cases hy : y ∈ closedBall w₀ 2
    · rw [hg₂_zero y hy, mul_zero, mul_zero]
    · rw [mem_closedBall, dist_eq_norm, not_le] at hy
      have hw' : ‖w - w₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
      have htri := norm_add_le (y - w) (w - w₀)
      rw [sub_add_sub_cancel, norm_sub_rev y w] at htri
      rw [planarFarKernel_eq_of_one_le (by linarith)]
  refine ⟨g₁, g₂, hg₁_cd, hg₁_cs, hg₁_w₀, hg_eq, hg₂_cont, hg₂_zero, hg₂_le,
    hΦ_cd, hΦ_fd, hΦ_Δ, fun w hw ↦ ?_⟩
  have hconv1 : ConvolutionExistsAt TauCeti.planarNewtonianKernel g₁ w (lsmul ℝ ℝ) volume :=
    hg₁_cs.convolutionExists_right (lsmul ℝ ℝ)
      TauCeti.locallyIntegrable_planarNewtonianKernel hg₁_cd.continuous w
  have hconv2 : ConvolutionExistsAt TauCeti.planarNewtonianKernel g₂ w (lsmul ℝ ℝ) volume := by
    change Integrable (fun t : ℂ ↦ TauCeti.planarNewtonianKernel t * g₂ (w - t)) volume
    exact ((hΦ_int0 w).comp_sub_left w).congr (ae_of_all _ fun t ↦ by
      dsimp only; simpa [sub_sub_cancel] using (hker_eq w hw (w - t)).symm)
  rw [hg_eq, hconv1.distrib_add hconv2, add_right_inj, convolution_lsmul_swap]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simpa [smul_eq_mul] using hker_eq w hw y)

private lemma fderiv_planarNewtonianKernel_convolution_of_decay {g : ℂ → ℝ}
    (hg : ContDiff ℝ 1 g) (hg_wt : Integrable (fun y : ℂ ↦ (1 + ‖y‖) * ‖g y‖) volume) :
    ContDiff ℝ 1 (TauCeti.planarNewtonianKernel ⋆ g) ∧
      ∀ w₀ : ℂ, fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) w₀ =
        ∫ y : ℂ, g y • fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - y) := by
  have hg_int : Integrable g volume := hg_wt.mono' hg.continuous.aestronglyMeasurable
    (ae_of_all _ fun y ↦ le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg y]))
  have hpt : ∀ w₀ : ℂ, ContDiffAt ℝ 1 (TauCeti.planarNewtonianKernel ⋆ g) w₀ ∧
      fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) w₀ =
        ∫ y : ℂ, g y • fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - y) := fun w₀ ↦ by
    obtain ⟨g₁, g₂, hg₁_cd, hg₁_cs, _, hg_eq, hg₂_cont, hg₂_zero, hg₂_le, hΦ_cd, hΦ_fd, _,
      hball_eq⟩ := exists_local_split_planarNewtonianKernel hg hg_wt w₀
    have hc1 := TauCeti.contDiff_planarNewtonianKernel_convolution hg₁_cd hg₁_cs
    have hc2 := hΦ_cd.of_le one_le_two
    have hev : (TauCeti.planarNewtonianKernel ⋆ g) =ᶠ[𝓝 w₀]
        (TauCeti.planarNewtonianKernel ⋆ g₁) + fun w ↦ ∫ y : ℂ, planarFarKernel (w - y) * g₂ y :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun w hw ↦
        hball_eq w hw
    refine ⟨(hc1.add hc2).contDiffAt.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.fderiv_eq, ((hc1.differentiable one_ne_zero w₀).hasFDerivAt.add
      (hc2.differentiable one_ne_zero w₀).hasFDerivAt).fderiv, hΦ_fd w₀]
    have hi_g₁ := integrable_smul_fderiv_planarNewtonianKernel_of_continuous hg₁_cd.continuous
      (hg₁_cd.continuous.integrable_of_hasCompactSupport hg₁_cs) w₀
    have hi_g₂ := integrable_smul_fderiv_planarNewtonianKernel_of_continuous hg₂_cont
      (hg_int.norm.mono' hg₂_cont.aestronglyMeasurable (ae_of_all _ hg₂_le)) w₀
    have hfar_eq : (fun y : ℂ ↦ g₂ y • fderiv ℝ planarFarKernel (w₀ - y)) =
        fun y ↦ g₂ y • fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - y) := funext fun y ↦ by
      by_cases hy : y ∈ closedBall w₀ 2
      · rw [hg₂_zero y hy, zero_smul, zero_smul]
      · rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
        rw [fderiv_planarFarKernel_of_one_lt (by linarith)]
    have hfd_g₁ : fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g₁) w₀ =
        ∫ y : ℂ, g₁ y • fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - y) := by
      ext v
      have h1 := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hi_g₁
      simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at h1
      rw [hg₁_cs.fderiv_planarNewtonianKernel_convolution_apply hg₁_cd w₀ v,
        ← integral_sub_left_eq_self _ volume w₀, ← h1]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_sub_cancel, mul_comm])
    rw [hfar_eq, hfd_g₁, ← integral_add hi_g₁ hi_g₂]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [← add_smul, congrFun hg_eq y]; rfl)
  exact ⟨contDiff_iff_contDiffAt.mpr fun w₀ ↦ (hpt w₀).1, fun w₀ ↦ (hpt w₀).2⟩

private lemma contDiff_and_laplacian_planarNewtonianKernel_convolution_of_decay {g : ℂ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg_wt : Integrable (fun y : ℂ ↦ (1 + ‖y‖) * ‖g y‖) volume) :
    ContDiff ℝ 2 (TauCeti.planarNewtonianKernel ⋆ g) ∧
      Δ (TauCeti.planarNewtonianKernel ⋆ g) = -g := by
  have hpt : ∀ w₀ : ℂ, ContDiffAt ℝ 2 (TauCeti.planarNewtonianKernel ⋆ g) w₀ ∧
      Δ (TauCeti.planarNewtonianKernel ⋆ g) w₀ = -g w₀ := fun w₀ ↦ by
    obtain ⟨g₁, g₂, hg₁_cd, hg₁_cs, hg₁_w₀, _, _, hg₂_zero, _, hΦ_cd, _, hΦ_Δ, hball_eq⟩ :=
      exists_local_split_planarNewtonianKernel hg hg_wt w₀
    let Φ : ℂ → ℝ := fun w ↦ ∫ y : ℂ, planarFarKernel (w - y) * g₂ y
    have hc1 := TauCeti.contDiff_planarNewtonianKernel_convolution hg₁_cd hg₁_cs
    have hev : (TauCeti.planarNewtonianKernel ⋆ g) =ᶠ[𝓝 w₀]
        (TauCeti.planarNewtonianKernel ⋆ g₁) + Φ :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun w hw ↦
        hball_eq w hw
    refine ⟨(hc1.add hΦ_cd).contDiffAt.congr_of_eventuallyEq hev, ?_⟩
    have hfd_ev : fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) =ᶠ[𝓝 w₀]
        fderiv ℝ ((TauCeti.planarNewtonianKernel ⋆ g₁) + Φ) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun z hz ↦
        Filter.EventuallyEq.fderiv_eq
          (Filter.Eventually.mono (isOpen_ball.mem_nhds hz) fun w hw ↦ hball_eq w hw)
    have hΔ_loc : Δ (TauCeti.planarNewtonianKernel ⋆ g) w₀ =
        Δ ((TauCeti.planarNewtonianKernel ⋆ g₁) + Φ) w₀ := by
      rw [TauCeti.laplacian_eq_traceL, hfd_ev.fderiv_eq, ← TauCeti.laplacian_eq_traceL]
    have hΔ1 : Δ (TauCeti.planarNewtonianKernel ⋆ g₁) w₀ = -g w₀ := by
      rw [TauCeti.laplacian_planarNewtonianKernel_convolution hg₁_cd hg₁_cs, Pi.neg_apply, hg₁_w₀]
    have hΔ2 : Δ Φ w₀ = 0 := by
      rw [hΦ_Δ w₀]; refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [Pi.zero_apply]
      by_cases hy : y ∈ closedBall w₀ 2
      · rw [hg₂_zero y hy, zero_mul]
      · rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
        rw [laplacian_planarFarKernel_of_one_lt (by linarith), mul_zero]
    rw [hΔ_loc, hc1.contDiffAt.laplacian_add hΦ_cd.contDiffAt, hΔ1, hΔ2, add_zero]
  exact ⟨contDiff_iff_contDiffAt.mpr fun w₀ ↦ (hpt w₀).1, funext fun w₀ ↦ (hpt w₀).2⟩

/-- Whole-space $C^2$ regularity of `planarPotential2D f` when `f` is $C^2$ and
$(1 + \|x\|) \|f(x)\|$ is integrable over $\mathbb{R}^2$. -/
theorem contDiff_planarPotential2D_of_decay {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖x‖) * ‖f x‖) volume) :
    ContDiff ℝ 2 (planarPotential2D f) := by
  have hg_wt : Integrable (fun y : ℂ ↦ (1 + ‖y‖) * ‖(f ∘ equivFin2Complex.symm) y‖) volume := by
    simpa [Function.comp_def, equivFin2Complex.symm.norm_map] using
      integrable_comp_equivFin2Complex_symm hint
  rw [show planarPotential2D f =
      (TauCeti.planarNewtonianKernel ⋆ (f ∘ equivFin2Complex.symm)) ∘ equivFin2Complex from
    funext fun x ↦ planarPotential2D_def f x]
  exact (contDiff_and_laplacian_planarNewtonianKernel_convolution_of_decay
    (hf.comp equivFin2Complex.symm.contDiff) hg_wt).1.comp equivFin2Complex.contDiff

/-- Poisson's equation $\Delta (\mathrm{planarPotential2D}\, f) = -f$ on $\mathbb{R}^2$ under
whole-space weighted $L^1$ decay. -/
theorem laplacian_planarPotential2D_of_decay {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖x‖) * ‖f x‖) volume) :
    Δ (planarPotential2D f) = -f := by
  have hg_wt : Integrable (fun y : ℂ ↦ (1 + ‖y‖) * ‖(f ∘ equivFin2Complex.symm) y‖) volume := by
    simpa [Function.comp_def, equivFin2Complex.symm.norm_map] using
      integrable_comp_equivFin2Complex_symm hint
  funext x
  rw [show planarPotential2D f =
      (TauCeti.planarNewtonianKernel ⋆ (f ∘ equivFin2Complex.symm)) ∘ equivFin2Complex from
    funext fun y ↦ planarPotential2D_def f y,
    laplacian_comp_linearIsometryEquiv_right equivFin2Complex,
    (contDiff_and_laplacian_planarNewtonianKernel_convolution_of_decay
      (hf.comp equivFin2Complex.symm.contDiff) hg_wt).2]
  simp [Function.comp_def]

/-- Gradient of `planarPotential2D f` under whole-space weighted $L^1$ decay:
$\nabla (\mathrm{planarPotential2D}\, f)(x) =
  -(2\pi)^{-1} \int_{\mathbb{R}^2} (\|x - y\|^{-2} f(y)) (x - y)\, dy$. -/
theorem gradient_planarPotential2D_of_decay {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖x‖) * ‖f x‖) volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (planarPotential2D f) x = -(2 * Real.pi)⁻¹ •
      ∫ y : EuclideanSpace ℝ (Fin 2), ((‖x - y‖ ^ 2)⁻¹ * f y) • (x - y) := by
  let g : ℂ → ℝ := f ∘ equivFin2Complex.symm
  have hg : ContDiff ℝ 1 g := hf.comp equivFin2Complex.symm.contDiff
  have hg_wt : Integrable (fun y : ℂ ↦ (1 + ‖y‖) * ‖g y‖) volume := by
    simpa [g, Function.comp_def, equivFin2Complex.symm.norm_map] using
      integrable_comp_equivFin2Complex_symm hint
  have hg_int : Integrable g volume := hg_wt.mono' hg.continuous.aestronglyMeasurable
    (ae_of_all _ fun y ↦ le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg y]))
  set w₀ : ℂ := equivFin2Complex x
  obtain ⟨hc_conv, hfd_conv⟩ := fderiv_planarNewtonianKernel_convolution_of_decay hg hg_wt
  have hdual : ∀ u : ℂ, (toDual ℝ ℂ).symm (fderiv ℝ TauCeti.planarNewtonianKernel u) =
      (-(2 * Real.pi)⁻¹ * (‖u‖ ^ 2)⁻¹) • u := fun u ↦ (toDual ℝ ℂ).injective <| by
    rw [(toDual ℝ ℂ).apply_symm_apply, map_smul, TauCeti.fderiv_planarNewtonianKernel]; ext; simp
  let T : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ := (toDual ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hi_fd := integrable_smul_fderiv_planarNewtonianKernel_of_continuous hg.continuous hg_int w₀
  have hint_c : Integrable (fun z : ℂ ↦ ((‖w₀ - z‖ ^ 2)⁻¹ * g z) • (w₀ - z)) volume := by
    refine ((T.integrable_comp hi_fd).smul (-2 * Real.pi)).congr (ae_of_all _ fun z ↦ ?_)
    change (-2 * Real.pi) • (toDual ℝ ℂ).symm
      (g z • fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - z)) = _
    rw [map_smul, hdual (w₀ - z), smul_smul, smul_smul]; congr 1; field_simp [Real.pi_pos.ne']
  have hint_vec : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ((‖x - y‖ ^ 2)⁻¹ * f y) • (x - y)) volume := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((‖x - y‖ ^ 2)⁻¹ * f y) • (x - y)) =
        fun y ↦ equivFin2Complex.symm (((‖w₀ - equivFin2Complex y‖ ^ 2)⁻¹ *
          g (equivFin2Complex y)) • (w₀ - equivFin2Complex y)) := funext fun y ↦ by
      dsimp only [g, w₀, Function.comp_def]
      rw [← map_sub equivFin2Complex, equivFin2Complex.norm_map,
        equivFin2Complex.symm_apply_apply, map_smul, equivFin2Complex.symm_apply_apply]
    rw [heq]
    exact equivFin2Complex.symm.toContinuousLinearMap.integrable_comp
      ((equivFin2Complex.measurePreserving.integrable_comp_emb
        equivFin2Complex.toMeasurableEquiv.measurableEmbedding).mpr hint_c)
  refine ext_inner_right ℝ fun v ↦ ?_
  have hpot_eq : planarPotential2D f = (TauCeti.planarNewtonianKernel ⋆ g) ∘ equivFin2Complex :=
    funext fun y ↦ planarPotential2D_def f y
  rw [inner_gradient_left, real_inner_smul_left, real_inner_comm v _,
    ← innerSL_apply_apply ℝ v, ← (innerSL ℝ v).integral_comp_comm hint_vec]
  simp only [innerSL_apply_apply]; rw [← integral_const_mul]
  have hfd_comp : fderiv ℝ (planarPotential2D f) x v =
      fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) w₀ (equivFin2Complex v) := by
    rw [hpot_eq]; exact ((hc_conv.differentiable one_ne_zero w₀).hasFDerivAt.comp x
      equivFin2Complex.toContinuousLinearMap.hasFDerivAt).fderiv ▸ rfl
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (equivFin2Complex v)).integral_comp_comm hi_fd
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at hcomm
  rw [hfd_comp, hfd_conv w₀, ← hcomm,
    ← equivFin2Complex.measurePreserving.integral_comp' (f := equivFin2Complex.toMeasurableEquiv)
      (fun z : ℂ ↦ g z * fderiv ℝ TauCeti.planarNewtonianKernel (w₀ - z) (equivFin2Complex v))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hy_eq : equivFin2Complex.toMeasurableEquiv y = equivFin2Complex y := rfl
  dsimp only [w₀]; rw [hy_eq, TauCeti.fderiv_planarNewtonianKernel_apply,
    ← map_sub equivFin2Complex, equivFin2Complex.norm_map, equivFin2Complex.inner_map_map,
    real_inner_smul_right, real_inner_comm (x - y) v]
  simp only [g, Function.comp_def, equivFin2Complex.symm_apply_apply]; ring

/-! ### Whole-Space Second-Moment Decay and Flux Identity -/

/-- Whole-space $C^2$ regularity, uniform boundedness, and quadratic-moment weighted $L^1$ decay
of a planar density together with its gradient and Laplacian. -/
def HasPlanarSecondMomentDecay (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∃ B, ∀ x, |f x| ≤ B) ∧ Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * |f x|) volume ∧
    Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * ‖∇ f x‖) volume ∧
    Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * |Δ f x|) volume

/-- Defining formula for `HasPlanarSecondMomentDecay`. -/
theorem hasPlanarSecondMomentDecay_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasPlanarSecondMomentDecay f = (ContDiff ℝ 2 f ∧ (∃ B, ∀ x, |f x| ≤ B) ∧
      Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * |f x|) volume ∧
      Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * ‖∇ f x‖) volume ∧
      Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * |Δ f x|) volume) := by rw [HasPlanarSecondMomentDecay]

@[simp, grind =]
theorem hasPlanarSecondMomentDecay_iff {f : EuclideanSpace ℝ (Fin 2) → ℝ} :
    HasPlanarSecondMomentDecay f ↔ ContDiff ℝ 2 f ∧ (∃ B, ∀ x, |f x| ≤ B) ∧
      Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * |f x|) volume ∧
      Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * ‖∇ f x‖) volume ∧
      Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * |Δ f x|) volume := by rw [HasPlanarSecondMomentDecay]

private lemma integrable_of_quad_weight {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] {f : E → ℝ} (hf_cont : Continuous f)
    (hf_wt : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |f x|) volume) : Integrable f volume :=
  hf_wt.mono' hf_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))

private lemma integrable_one_add_norm_of_quad_weight {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] {f : E → ℝ} (hf_cont : Continuous f)
    (hf_wt : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |f x|) volume) :
    Integrable (fun x : E ↦ (1 + ‖x‖) * ‖f x‖) volume := by
  refine (hf_wt.const_mul 2).mono'
    ((continuous_const.add continuous_norm).mul hf_cont.norm).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x] : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2))
    (abs_nonneg _)).trans_eq (by ring)

private lemma exists_norm_fderiv_planarConvolution_le {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    {B : ℝ} (hB : ∀ z : ℂ, |g z| ≤ B)
    (hg_wt1 : Integrable (fun z : ℂ ↦ (1 + ‖z‖) * ‖g z‖) volume) :
    ∃ M ≥ 0, ∀ z : ℂ, ‖fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ g) z‖ ≤ M := by
  have hg_int : Integrable g volume := hg_wt1.mono' hg.continuous.aestronglyMeasurable
    (ae_of_all _ fun y ↦ le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg y]))
  obtain ⟨_, hfdc⟩ := fderiv_planarNewtonianKernel_convolution_of_decay hg hg_wt1
  refine ⟨max B 0 * (∫ u in closedBall (0 : ℂ) 1, ‖fderiv ℝ TauCeti.planarNewtonianKernel u‖) +
    (2 * Real.pi)⁻¹ * ∫ y : ℂ, ‖g y‖,
    add_nonneg (mul_nonneg (le_max_right _ _) (integral_nonneg fun _ ↦ norm_nonneg _))
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)), fun z ↦ ?_⟩
  rw [hfdc z]
  exact (integrable_and_norm_integral_fderiv_planarNewtonianKernel_le
    hg.continuous.aestronglyMeasurable hg_int (w₀ := z) (B := B)
    (fun y _ ↦ by rw [Real.norm_eq_abs]; exact hB y)).2

private lemma pointwiseDiv_sub_diffAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E → E} {x : E} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    pointwiseDiv (fun y ↦ u y - v y) x = pointwiseDiv u x - pointwiseDiv v x := by
  rw [show (fun y ↦ u y - v y) = u - v from rfl, pointwiseDiv_apply, pointwiseDiv_apply,
    pointwiseDiv_apply, (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv]; simp

private lemma planar_secondMoment_diff_term_of_decay {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g)
    (hg_wt : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * |g z|) volume)
    (hgrad_wt : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * ‖∇ g z‖) volume)
    (hΔ_wt : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * |Δ g z|) volume) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * Δ g z) volume ∧
      ∫ z : ℂ, ‖z‖ ^ 2 * Δ g z = 4 * ∫ z : ℂ, g z := by
  have hg_int := integrable_of_quad_weight hg.continuous hg_wt
  let w : ℂ → ℂ := fun z ↦ ‖z‖ ^ 2 • ∇ g z - g z • ∇ (fun y : ℂ ↦ ‖y‖ ^ 2) z
  have hw_cd : ContDiff ℝ 1 w :=
    ((contDiff_norm_sq (n := 1) ℝ).smul (hg.gradient_right (m := 1) le_rfl)).sub
      ((hg.of_le one_le_two).smul ((contDiff_norm_sq (n := 2) ℝ).gradient_right (m := 1) le_rfl))
  have hw_int_vec : Integrable w volume := by
    refine (hgrad_wt.add (hg_wt.const_mul 2)).mono' hw_cd.continuous.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hgn : ∇ (fun y : ℂ ↦ ‖y‖ ^ 2) z = (2 : ℝ) • z := by
      simpa using gradient_mul_norm_sq_add (2 : ℝ) 0 z
    dsimp only [w]; rw [hgn]
    have h1 : ‖‖z‖ ^ 2 • ∇ g z‖ ≤ (1 + ‖z‖ ^ 2) * ‖∇ g z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : ‖g z • ((2 : ℝ) • z)‖ ≤ 2 * ((1 + ‖z‖ ^ 2) * |g z|) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg zero_le_two]
      exact (show |g z| * (2 * ‖z‖) = 2 * (‖z‖ * |g z|) by ring).trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by nlinarith [norm_nonneg z]) (abs_nonneg _)) zero_le_two)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hdiv : ∀ z : ℂ, pointwiseDiv w z = ‖z‖ ^ 2 * Δ g z - 4 * g z := fun z ↦ by
    have hns : ContDiff ℝ 2 fun u : ℂ ↦ ‖u‖ ^ 2 := contDiff_norm_sq ℝ
    have h1 : DifferentiableAt ℝ (fun y : ℂ ↦ ‖y‖ ^ 2 • ∇ g y) z :=
      (hns.differentiable two_ne_zero z).smul
        ((hg.contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    have h2 : DifferentiableAt ℝ (fun y : ℂ ↦ g y • ∇ (fun u : ℂ ↦ ‖u‖ ^ 2) y) z :=
      (hg.contDiffAt.differentiableAt two_ne_zero).smul
        ((hns.contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    have hΔnorm : Δ (fun u : ℂ ↦ ‖u‖ ^ 2) z = 4 := by
      rw [laplacian_norm_sq, Complex.finrank_real_complex]; norm_num
    change pointwiseDiv (fun y ↦ ‖y‖ ^ 2 • ∇ g y - g y • ∇ (fun u : ℂ ↦ ‖u‖ ^ 2) y) z = _
    rw [pointwiseDiv_sub_diffAt h1 h2, pointwiseDiv_smul_gradient_eq hns.contDiffAt hg.contDiffAt,
      pointwiseDiv_smul_gradient_eq hg.contDiffAt hns.contDiffAt,
      hΔnorm, real_inner_comm (∇ (fun y : ℂ ↦ ‖y‖ ^ 2) z) (∇ g z)]; ring
  have hi1 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * Δ g z) volume :=
    hΔ_wt.mono'
      ((contDiff_norm_sq (n := 2) ℝ).continuous.mul hg.continuous_laplacian).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hi2 : Integrable (fun z : ℂ ↦ 4 * g z) volume := hg_int.const_mul 4
  have hw_int := integral_pointwiseDiv_eq_zero_of_integrable hw_cd hw_int_vec
    (by rw [funext hdiv]; exact hi1.sub hi2)
  simp_rw [hdiv] at hw_int; rw [integral_sub hi1 hi2, sub_eq_zero] at hw_int
  exact ⟨hi1, by simpa [integral_const_mul] using hw_int⟩

private lemma integrable_prod_planar_interaction_of_decay {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g)
    {B : ℝ} (hg_le : ∀ z : ℂ, |g z| ≤ B)
    (hg_wt : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * |g z|) volume) :
    Integrable (fun p : ℂ × ℂ ↦
        g p.1 * (fderiv ℝ TauCeti.planarNewtonianKernel (p.1 - p.2) p.1 * g p.2))
      ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
  have hg_int := integrable_of_quad_weight hg.continuous hg_wt
  have hzg_int : Integrable (fun z : ℂ ↦ ‖z‖ * |g z|) volume :=
    hg_wt.mono' (continuous_norm.mul hg.continuous.abs).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) (abs_nonneg _))
  have hfd : Measurable fun p : ℂ × ℂ ↦
      fderiv ℝ TauCeti.planarNewtonianKernel (p.1 - p.2) p.1 := by
    simp_rw [TauCeti.fderiv_planarNewtonianKernel_apply]
    exact (measurable_const.mul
      ((continuous_fst.sub continuous_snd).measurable.norm.pow_const 2).inv).mul
      ((continuous_fst.sub continuous_snd).inner continuous_fst).measurable
  have hmeas : AEStronglyMeasurable (fun p : ℂ × ℂ ↦
      g p.1 * (fderiv ℝ TauCeti.planarNewtonianKernel (p.1 - p.2) p.1 * g p.2))
      ((volume : Measure ℂ).prod (volume : Measure ℂ)) :=
    ((hg.continuous.comp continuous_fst).measurable.mul
      (hfd.mul (hg.continuous.comp continuous_snd).measurable)).aestronglyMeasurable
  let K₁ : ℂ → ℝ :=
    (closedBall (0 : ℂ) 1).indicator fun w ↦ ‖fderiv ℝ TauCeti.planarNewtonianKernel w‖
  have hK₁_int : Integrable K₁ volume := (integrable_indicator_iff measurableSet_closedBall).mpr
    (TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel.integrableOn_isCompact
      (isCompact_closedBall (0 : ℂ) 1)).norm
  have hpt_le : ∀ z y : ℂ, ‖g z * (fderiv ℝ TauCeti.planarNewtonianKernel (z - y) z * g y)‖ ≤
      (B * (‖z‖ * |g z|)) * K₁ (z - y) + ((2 * Real.pi)⁻¹ * (‖z‖ * |g z|)) * ‖g y‖ := fun z y ↦ by
    have hnorm : |fderiv ℝ TauCeti.planarNewtonianKernel (z - y) z| ≤
        ‖fderiv ℝ TauCeti.planarNewtonianKernel (z - y)‖ * ‖z‖ := by
      simpa [Real.norm_eq_abs] using (fderiv ℝ TauCeti.planarNewtonianKernel (z - y)).le_opNorm z
    simp only [norm_mul, Real.norm_eq_abs]; dsimp only [K₁]
    by_cases hmem : z - y ∈ closedBall (0 : ℂ) 1
    · rw [indicator_of_mem hmem]
      have h1 : |g z| * (|fderiv ℝ TauCeti.planarNewtonianKernel (z - y) z| * |g y|) ≤
          (B * (‖z‖ * |g z|)) * ‖fderiv ℝ TauCeti.planarNewtonianKernel (z - y)‖ :=
        (mul_le_mul_of_nonneg_left (mul_le_mul hnorm (hg_le y) (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)).trans_eq (by ring)
      linarith [show 0 ≤ ((2 * Real.pi)⁻¹ * (‖z‖ * |g z|)) * |g y| by positivity]
    · rw [indicator_of_notMem hmem, mul_zero, zero_add]
      rw [mem_closedBall_zero_iff, not_le] at hmem
      have hfar : ‖fderiv ℝ TauCeti.planarNewtonianKernel (z - y)‖ ≤ (2 * Real.pi)⁻¹ := by
        rw [TauCeti.norm_fderiv_planarNewtonianKernel]
        exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hnorm.trans (mul_le_mul_of_nonneg_right hfar (norm_nonneg _))) (abs_nonneg _))
        (abs_nonneg _)).trans_eq (by ring)
  refine (integrable_prod_iff hmeas).mpr ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
  · have hmy : Measurable fun y ↦
        g z * (fderiv ℝ TauCeti.planarNewtonianKernel (z - y) z * g y) :=
      measurable_const.mul ((hfd.comp (measurable_const.prodMk measurable_id)).mul
        hg.continuous.measurable)
    exact (((hK₁_int.comp_sub_left z).const_mul (B * (‖z‖ * |g z|))).add
      (hg_int.norm.const_mul ((2 * Real.pi)⁻¹ * (‖z‖ * |g z|)))).mono'
      hmy.aestronglyMeasurable (ae_of_all _ (hpt_le z))
  · set I₀ := ∫ u : ℂ, K₁ u; set J₀ := ∫ y : ℂ, ‖g y‖
    refine (hzg_int.const_mul (B * I₀ + (2 * Real.pi)⁻¹ * J₀)).mono'
      hmeas.norm.integral_prod_right' (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hdom1 := (hK₁_int.comp_sub_left z).const_mul (B * (‖z‖ * |g z|))
    have hdom2 := hg_int.norm.const_mul ((2 * Real.pi)⁻¹ * (‖z‖ * |g z|))
    have hdom_z : Integrable (fun y ↦ (B * (‖z‖ * |g z|)) * K₁ (z - y) +
        ((2 * Real.pi)⁻¹ * (‖z‖ * |g z|)) * ‖g y‖) volume := hdom1.add hdom2
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_z
      (ae_of_all _ (hpt_le z))).trans_eq ?_
    rw [integral_add hdom1 hdom2, integral_const_mul, integral_const_mul,
      integral_sub_left_eq_self]
    dsimp only [I₀, J₀]; ring

private lemma planar_secondMoment_chemotaxis_term_of_decay {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g)
    (hbdd : ∃ B, ∀ z : ℂ, |g z| ≤ B)
    (hg_wt : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * |g z|) volume)
    (hgrad_wt : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * ‖∇ g z‖) volume) :
    (Integrable (fun z : ℂ ↦
      ‖z‖ ^ 2 * pointwiseDiv (fun y ↦ g y • ∇ (TauCeti.planarNewtonianKernel ⋆ g) y) z) volume) ∧
      (-∫ z : ℂ, ‖z‖ ^ 2 *
          pointwiseDiv (fun y ↦ g y • ∇ (TauCeti.planarNewtonianKernel ⋆ g) y) z =
        -(2 * Real.pi)⁻¹ * (∫ z : ℂ, g z) ^ 2) := by
  rcases hbdd with ⟨B₀, hB₀⟩; set B := max B₀ 0
  have hg_le : ∀ z : ℂ, |g z| ≤ B := fun z ↦ (hB₀ z).trans (le_max_left B₀ 0)
  have hg_wt1 := integrable_one_add_norm_of_quad_weight hg.continuous hg_wt
  have hg_int := integrable_of_quad_weight hg.continuous hg_wt
  let c : ℂ → ℝ := TauCeti.planarNewtonianKernel ⋆ g
  obtain ⟨hc2, hΔc⟩ := contDiff_and_laplacian_planarNewtonianKernel_convolution_of_decay hg hg_wt1
  obtain ⟨_, hfdc⟩ :=
    fderiv_planarNewtonianKernel_convolution_of_decay (hg.of_le one_le_two) hg_wt1
  obtain ⟨M_grad, hM_grad_nn, hfdc_le⟩ :=
    exists_norm_fderiv_planarConvolution_le (hg.of_le one_le_two) hg_le hg_wt1
  have hgrad_c_le : ∀ z : ℂ, ‖∇ c z‖ ≤ M_grad := fun z ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hfdc_le z
  let w : ℂ → ℂ := fun z ↦ ‖z‖ ^ 2 • (g z • ∇ c z)
  have hw_cd : ContDiff ℝ 1 w := (contDiff_norm_sq (n := 1) ℝ).smul
    ((hg.of_le one_le_two).smul (hc2.gradient_right (m := 1) le_rfl))
  have hw_int_vec : Integrable w volume := by
    refine (hg_wt.const_mul M_grad).mono' hw_cd.continuous.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [w]; rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact (mul_le_mul (by linarith : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 2)
      (mul_le_mul_of_nonneg_left (hgrad_c_le z) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  have hdiv : ∀ z : ℂ, pointwiseDiv w z =
      2 * (g z * fderiv ℝ c z z) + ‖z‖ ^ 2 * pointwiseDiv (fun y ↦ g y • ∇ c y) z := fun z ↦ by
    have hf1 := (contDiff_norm_sq (n := 2) ℝ).differentiable two_ne_zero z
    have hv1 : DifferentiableAt ℝ (fun y ↦ g y • ∇ c y) z :=
      (hg.contDiffAt.differentiableAt two_ne_zero).smul
        ((hc2.contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    have hgn : ∇ (fun y : ℂ ↦ ‖y‖ ^ 2) z = (2 : ℝ) • z := by
      simpa using gradient_mul_norm_sq_add (2 : ℝ) 0 z
    change pointwiseDiv (fun y ↦ ‖y‖ ^ 2 • (g y • ∇ c y)) z = _
    rw [pointwiseDiv_smul_eq hf1 hv1, hgn, real_inner_smul_left, real_inner_smul_right,
      inner_gradient_right, conj_trivial]
  have hi_first : Integrable (fun z : ℂ ↦ 2 * (g z * fderiv ℝ c z z)) volume := by
    have hcont : Continuous fun z : ℂ ↦ 2 * (g z * fderiv ℝ c z z) := continuous_const.mul
      (hg.continuous.mul ((hc2.continuous_fderiv two_ne_zero).clm_apply continuous_id))
    refine (hg_wt.const_mul (2 * M_grad)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs]
    have h1 := ((fderiv ℝ c z).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hfdc_le z) (norm_nonneg z))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg z] : ‖z‖ ≤ 1 + ‖z‖ ^ 2)
        hM_grad_nn)) (abs_nonneg _)) zero_le_two).trans_eq (by ring)
  have hi_second :
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 * pointwiseDiv (fun y ↦ g y • ∇ c y) z) volume := by
    have heq : (fun z : ℂ ↦ ‖z‖ ^ 2 * pointwiseDiv (fun y ↦ g y • ∇ c y) z) =
        fun z ↦ ‖z‖ ^ 2 * (⟪∇ g z, ∇ c z⟫_ℝ + g z * Δ c z) :=
      funext fun z ↦ by rw [pointwiseDiv_smul_gradient_eq hg.contDiffAt hc2.contDiffAt]
    rw [heq]
    have hcont : Continuous fun z : ℂ ↦ ‖z‖ ^ 2 * (⟪∇ g z, ∇ c z⟫_ℝ + g z * Δ c z) :=
      (contDiff_norm_sq (n := 2) ℝ).continuous.mul
        (((hg.continuous_gradient two_ne_zero).inner (hc2.continuous_gradient two_ne_zero)).add
          (hg.continuous.mul hc2.continuous_laplacian))
    refine ((hgrad_wt.const_mul M_grad).add (hg_wt.const_mul B)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [congrFun hΔc z, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have h_in : ‖⟪∇ g z, ∇ c z⟫_ℝ‖ ≤ M_grad * ‖∇ g z‖ := (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hgrad_c_le z) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have h_gg : ‖g z * -g z‖ ≤ B * |g z| := by
      rw [norm_mul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hg_le z) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans
      ((mul_le_mul (by linarith : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 2) (add_le_add h_in h_gg)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq
        (by dsimp only [Pi.add_apply]; ring))
  refine ⟨hi_second, ?_⟩
  have hw_int := integral_pointwiseDiv_eq_zero_of_integrable hw_cd hw_int_vec
    (by rw [funext hdiv]; exact hi_first.add hi_second)
  simp_rw [hdiv] at hw_int; rw [integral_add hi_first hi_second] at hw_int
  rw [show -∫ z : ℂ, ‖z‖ ^ 2 * pointwiseDiv (fun y ↦ g y • ∇ c y) z =
      ∫ z : ℂ, 2 * (g z * fderiv ℝ c z z) by linarith, integral_const_mul]
  have hfderiv : ∀ z : ℂ, fderiv ℝ c z z =
      ∫ y : ℂ, fderiv ℝ TauCeti.planarNewtonianKernel (z - y) z * g y := fun z ↦ by
    have hi_fd :=
      integrable_smul_fderiv_planarNewtonianKernel_of_continuous hg.continuous hg_int z
    have h_ev := (ContinuousLinearMap.apply ℝ ℝ z).integral_comp_comm hi_fd
    simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at h_ev
    rw [hfdc z, ← h_ev]; exact integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
  set μ2 : Measure (ℂ × ℂ) := (volume : Measure ℂ).prod (volume : Measure ℂ)
  have hF : Integrable (fun p : ℂ × ℂ ↦
      g p.1 * (fderiv ℝ TauCeti.planarNewtonianKernel (p.1 - p.2) p.1 * g p.2)) μ2 :=
    integrable_prod_planar_interaction_of_decay hg hg_le hg_wt
  have hF_swap : Integrable (fun p : ℂ × ℂ ↦
      g p.2 * (fderiv ℝ TauCeti.planarNewtonianKernel (p.2 - p.1) p.2 * g p.1)) μ2 :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp (by simpa [Function.comp_def] using hF)
  have hF_symm : ∀ z y : ℂ, z ≠ y →
      g z * (fderiv ℝ TauCeti.planarNewtonianKernel (z - y) z * g y) +
        g y * (fderiv ℝ TauCeti.planarNewtonianKernel (y - z) y * g z) =
      -(2 * Real.pi)⁻¹ * (g z * g y) := fun z y hzy ↦ by
    have hnorm : ‖z - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzy)
    rw [TauCeti.fderiv_planarNewtonianKernel_apply, TauCeti.fderiv_planarNewtonianKernel_apply,
      norm_sub_rev y z]
    have hinn : ⟪z - y, z⟫_ℝ + ⟪y - z, y⟫_ℝ = ‖z - y‖ ^ 2 := by
      rw [← neg_sub z y, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right,
        real_inner_self_eq_norm_sq]
    rw [show g z * ((-(2 * Real.pi)⁻¹ * (‖z - y‖ ^ 2)⁻¹ * ⟪z - y, z⟫_ℝ) * g y) +
        g y * ((-(2 * Real.pi)⁻¹ * (‖z - y‖ ^ 2)⁻¹ * ⟪y - z, y⟫_ℝ) * g z) =
      g z * g y * (-(2 * Real.pi)⁻¹ * ((‖z - y‖ ^ 2)⁻¹ * (⟪z - y, z⟫_ℝ + ⟪y - z, y⟫_ℝ))) by ring,
      hinn, inv_mul_cancel₀ (pow_ne_zero 2 hnorm), mul_one]; ring
  set I : ℝ := ∫ z : ℂ, g z * fderiv ℝ c z z
  have hI_eq : I = ∫ p : ℂ × ℂ,
      g p.1 * (fderiv ℝ TauCeti.planarNewtonianKernel (p.1 - p.2) p.1 * g p.2) ∂μ2 := by
    rw [integral_prod _ hF]; exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [hfderiv z, integral_const_mul])
  have hI_swap : I = ∫ p : ℂ × ℂ,
      g p.2 * (fderiv ℝ TauCeti.planarNewtonianKernel (p.2 - p.1) p.2 * g p.1) ∂μ2 :=
    hI_eq.trans (Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding _).symm
  calc 2 * I = ∫ p : ℂ × ℂ,
        (g p.1 * (fderiv ℝ TauCeti.planarNewtonianKernel (p.1 - p.2) p.1 * g p.2) +
          g p.2 * (fderiv ℝ TauCeti.planarNewtonianKernel (p.2 - p.1) p.2 * g p.1)) ∂μ2 :=
        (by ring : 2 * I = I + I).trans
          ((congrArg₂ (· + ·) hI_eq hI_swap).trans (integral_add hF hF_swap).symm)
    _ = ∫ z : ℂ, ∫ y : ℂ, (g z * (fderiv ℝ TauCeti.planarNewtonianKernel (z - y) z * g y) +
          g y * (fderiv ℝ TauCeti.planarNewtonianKernel (y - z) y * g z)) :=
        integral_prod _ (hF.add hF_swap)
    _ = ∫ z : ℂ, ∫ y : ℂ, -(2 * Real.pi)⁻¹ * (g z * g y) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ integral_congr_ae ?_)
        have hae : ∀ᵐ y : ℂ ∂volume, z ≠ y := by
          rw [ae_iff, show {y : ℂ | ¬z ≠ y} = {z} by ext y; simp [eq_comm], measure_singleton]
        filter_upwards [hae] with y hy using hF_symm z y hy
    _ = -(2 * Real.pi)⁻¹ * (∫ z : ℂ, g z) ^ 2 := by
        simp_rw [← mul_assoc, integral_const_mul]
        rw [integral_mul_const, integral_const_mul]; ring

/-- Whole-space spatial second-moment flux identity on $\mathbb{R}^2$ under
`HasPlanarSecondMomentDecay f`. -/
theorem integral_norm_sq_mul_pointwiseDiv_ksFlux_planarPotential2D_of_decay
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_dec : HasPlanarSecondMomentDecay f) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        ‖x‖ ^ 2 * pointwiseDiv (ksFlux 1 1 f (planarPotential2D f)) x) =
      (∫ x : EuclideanSpace ℝ (Fin 2), f x) / (2 * Real.pi) *
        (8 * Real.pi - ∫ x : EuclideanSpace ℝ (Fin 2), f x) := by
  obtain ⟨hf, ⟨B, hB⟩, hf_wt, hgrad_wt, hΔ_wt⟩ := hf_dec
  have hf_wt1 := integrable_one_add_norm_of_quad_weight hf.continuous hf_wt
  have hpot_cd := contDiff_planarPotential2D_of_decay hf hf_wt1
  let g : ℂ → ℝ := f ∘ equivFin2Complex.symm
  have hg : ContDiff ℝ 2 g := hf.comp equivFin2Complex.symm.contDiff
  have hg_wt : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * |g z|) volume := by
    simpa [g, Function.comp_def, equivFin2Complex.symm.norm_map] using
      integrable_comp_equivFin2Complex_symm hf_wt
  have hf_eq : f = g ∘ equivFin2Complex := funext fun x ↦ by simp [g]
  have hgrad_f : ∀ x, ∇ f x = equivFin2Complex.symm (∇ g (equivFin2Complex x)) := fun x ↦ by
    rw [hf_eq, TauCeti.gradient_comp_linearIsometryEquiv_right equivFin2Complex g x]
  have hΔ_f : ∀ x, Δ f x = Δ g (equivFin2Complex x) := fun x ↦ by
    rw [hf_eq, laplacian_comp_linearIsometryEquiv_right equivFin2Complex]; rfl
  have hg_grad_wt : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * ‖∇ g z‖) volume :=
    (integrable_comp_equivFin2Complex_symm hgrad_wt).congr (ae_of_all _ fun z ↦ by
      dsimp only [Function.comp_def]; rw [equivFin2Complex.symm.norm_map,
        hgrad_f (equivFin2Complex.symm z), equivFin2Complex.apply_symm_apply,
        equivFin2Complex.symm.norm_map])
  have hg_Δ_wt : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) * |Δ g z|) volume :=
    (integrable_comp_equivFin2Complex_symm hΔ_wt).congr (ae_of_all _ fun z ↦ by
      dsimp only [Function.comp_def]; rw [equivFin2Complex.symm.norm_map,
        hΔ_f (equivFin2Complex.symm z), equivFin2Complex.apply_symm_apply])
  let φ : ℂ → ℝ := TauCeti.planarNewtonianKernel ⋆ g
  have hφ : ContDiff ℝ 2 φ :=
    (contDiff_and_laplacian_planarNewtonianKernel_convolution_of_decay hg
      (integrable_one_add_norm_of_quad_weight hg.continuous hg_wt)).1
  have hpot : planarPotential2D f = φ ∘ equivFin2Complex :=
    funext fun x ↦ planarPotential2D_def f x
  have hdiv_pt : ∀ x, pointwiseDiv (ksFlux 1 1 f (planarPotential2D f)) x =
      Δ g (equivFin2Complex x) - pointwiseDiv (fun y ↦ g y • ∇ φ y) (equivFin2Complex x) :=
    fun x ↦ by
      rw [pointwiseDiv_ksFlux_eq hf.contDiffAt hpot_cd.contDiffAt, one_mul, one_mul, hΔ_f x,
        show Δ (planarPotential2D f) x = Δ φ (equivFin2Complex x) by
          rw [hpot, laplacian_comp_linearIsometryEquiv_right equivFin2Complex]; rfl,
        hgrad_f x,
        show ∇ (planarPotential2D f) x = equivFin2Complex.symm (∇ φ (equivFin2Complex x)) by
          rw [hpot, TauCeti.gradient_comp_linearIsometryEquiv_right equivFin2Complex φ x],
        equivFin2Complex.symm.inner_map_map,
        pointwiseDiv_smul_gradient_eq hg.contDiffAt hφ.contDiffAt]
      simp [g, Function.comp_def]
  have htrans_M : ∫ x : EuclideanSpace ℝ (Fin 2), f x = ∫ z : ℂ, g z := by
    rw [hf_eq]; exact equivFin2Complex.measurePreserving.integral_comp'
      (f := equivFin2Complex.toMeasurableEquiv) g
  let H : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2 * (Δ g z - pointwiseDiv (fun y ↦ g y • ∇ φ y) z)
  have htrans_lhs : (∫ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ 2 * pointwiseDiv (ksFlux 1 1 f (planarPotential2D f)) x) = ∫ z : ℂ, H z := by
    rw [show (fun x ↦ ‖x‖ ^ 2 * pointwiseDiv (ksFlux 1 1 f (planarPotential2D f)) x) =
      fun x ↦ H (equivFin2Complex x) from funext fun x ↦ by
        dsimp only [H]; rw [equivFin2Complex.norm_map, hdiv_pt x]]
    exact equivFin2Complex.measurePreserving.integral_comp'
      (f := equivFin2Complex.toMeasurableEquiv) H
  obtain ⟨hi1, hdiff⟩ := planar_secondMoment_diff_term_of_decay hg hg_wt hg_grad_wt hg_Δ_wt
  obtain ⟨hi2, hchem⟩ := planar_secondMoment_chemotaxis_term_of_decay hg
    ⟨B, fun z ↦ hB (equivFin2Complex.symm z)⟩ hg_wt hg_grad_wt
  rw [htrans_lhs, htrans_M]; dsimp only [H]; simp_rw [mul_sub]
  rw [integral_sub hi1 hi2, sub_eq_add_neg, hdiff, hchem]; field_simp [Real.pi_pos.ne']; ring

private lemma hasPlanarSecondMomentDecay_of_hasCompactSupport
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    HasPlanarSecondMomentDecay f := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf.continuous
  have hc_wt : ∀ {q : EuclideanSpace ℝ (Fin 2) → ℝ}, Continuous q → HasCompactSupport q →
      Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * q x) volume := fun hq hcq ↦
    ((continuous_const.add (contDiff_norm_sq (n := 2) ℝ).continuous).mul
      hq).integrable_of_hasCompactSupport
      (hcq.mono fun x hx ↦ by_contra fun hn ↦ hx (by simp [Function.notMem_support.mp hn]))
  exact ⟨hf, ⟨B, fun x ↦ by simpa [Real.norm_eq_abs] using hB x⟩,
    hc_wt hf.continuous.abs (hc.comp_left abs_zero),
    hc_wt (hf.continuous_gradient two_ne_zero).norm (hc.gradient.comp_left norm_zero),
    hc_wt hf.continuous_laplacian.abs (hc.laplacian.comp_left abs_zero)⟩

/-- Spatial second-moment flux identity on $\mathbb{R}^2$ for compactly supported $C^2$
densities. -/
theorem integral_norm_sq_mul_pointwiseDiv_ksFlux_planarPotential2D
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        ‖x‖ ^ 2 * pointwiseDiv (ksFlux 1 1 f (planarPotential2D f)) x) =
      (∫ x : EuclideanSpace ℝ (Fin 2), f x) / (2 * Real.pi) *
        (8 * Real.pi - ∫ x : EuclideanSpace ℝ (Fin 2), f x) :=
  integral_norm_sq_mul_pointwiseDiv_ksFlux_planarPotential2D_of_decay
    (hasPlanarSecondMomentDecay_of_hasCompactSupport hf hc)

/-! ### Whole-Space Second-Moment Time Derivative and End-to-End $8\pi$ Dichotomy -/

private lemma integrable_ksFlux_planarPotential2D_of_decay
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : HasPlanarSecondMomentDecay f) :
    Integrable f volume ∧ Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * f x) volume ∧
      Integrable (ksFlux 1 1 f (planarPotential2D f)) volume := by
  obtain ⟨hf_cd, ⟨B, hB⟩, hf_wt, hgrad_wt, _⟩ := hf
  have hf_wt1 := integrable_one_add_norm_of_quad_weight hf_cd.continuous hf_wt
  have hpot_cd := contDiff_planarPotential2D_of_decay hf_cd hf_wt1
  have hf_int := integrable_of_quad_weight hf_cd.continuous hf_wt
  have hf_x2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * f x) volume :=
    hf_wt.mono'
      ((contDiff_norm_sq (n := 2) ℝ).continuous.mul hf_cd.continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hgrad_int : Integrable (∇ f) volume :=
    hgrad_wt.mono' (hf_cd.continuous_gradient two_ne_zero).aestronglyMeasurable
      (ae_of_all _ fun x ↦ le_mul_of_one_le_left (norm_nonneg _) (by linarith [sq_nonneg ‖x‖]))
  let g : ℂ → ℝ := f ∘ equivFin2Complex.symm
  have hg_wt1 : Integrable (fun y : ℂ ↦ (1 + ‖y‖) * ‖g y‖) volume := by
    simpa [g, Function.comp_def, equivFin2Complex.symm.norm_map] using
      integrable_comp_equivFin2Complex_symm hf_wt1
  obtain ⟨M_grad, _, hfdc_le⟩ := exists_norm_fderiv_planarConvolution_le
    ((hf_cd.of_le one_le_two).comp equivFin2Complex.symm.contDiff)
    (fun z ↦ hB (equivFin2Complex.symm z)) hg_wt1
  have hchem_int : Integrable (fun x ↦ f x • ∇ (planarPotential2D f) x) volume :=
    (hf_int.norm.const_mul M_grad).mono'
      (hf_cd.continuous.smul (hpot_cd.continuous_gradient two_ne_zero)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, mul_comm M_grad]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [show planarPotential2D f = (TauCeti.planarNewtonianKernel ⋆ g) ∘ equivFin2Complex from
            funext fun y ↦ planarPotential2D_def f y,
          TauCeti.gradient_comp_linearIsometryEquiv_right equivFin2Complex,
          equivFin2Complex.symm.norm_map, TauCeti.norm_gradient_eq_norm_fderiv]
        exact hfdc_le (equivFin2Complex x))
  refine ⟨hf_int, hf_x2, ?_⟩
  rw [show ksFlux 1 1 f (planarPotential2D f) =
      fun x ↦ ∇ f x - f x • ∇ (planarPotential2D f) x from funext fun x ↦ by simp [ksFlux_def]]
  exact hgrad_int.sub hchem_int

/-- 2D Keller-Segel second-moment identity on $\mathbb{R}^2$ under `HasPlanarSecondMomentDecay`.
-/
theorem hasDerivAt_secondMoment_planarKS {I : Set ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t₀ : ℝ} {bound : EuclideanSpace ℝ (Fin 2) → ℝ}
    (δ : ℝ) (hδ : 0 < δ) (hsub : Metric.ball t₀ δ ⊆ I)
    (hKS : IsClassicalKellerSegelOn I Set.univ 1 1 0 0 ρ (fun t ↦ planarPotential2D (ρ t)))
    (hdecay : ∀ t ∈ Metric.ball t₀ δ, HasPlanarSecondMomentDecay (ρ t))
    (hbound_int : Integrable bound volume)
    (hbound : ∀ t ∈ Metric.ball t₀ δ, ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ 2 * ‖pointwiseDiv (ksFlux 1 1 (ρ t) (planarPotential2D (ρ t))) x‖ ≤ bound x) :
    HasDerivAt (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * ρ t x)
      ((∫ x : EuclideanSpace ℝ (Fin 2), ρ t₀ x) / (2 * Real.pi) *
        (8 * Real.pi - ∫ x : EuclideanSpace ℝ (Fin 2), ρ t₀ x)) t₀ := by
  have hmem : Metric.ball t₀ δ ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ
  have ht₀ : t₀ ∈ Metric.ball t₀ δ := Metric.mem_ball_self hδ
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ρ t x) volume :=
    Filter.Eventually.mono hmem fun t ht ↦ ((contDiff_norm_sq (n := 2) ℝ).continuous.mul
      (hdecay t ht).1.continuous).aestronglyMeasurable
  have hF_int := (integrable_ksFlux_planarPotential2D_of_decay (hdecay t₀ ht₀)).2.1
  have hpot₀ := contDiff_planarPotential2D_of_decay (hdecay t₀ ht₀).1
    (integrable_one_add_norm_of_quad_weight (hdecay t₀ ht₀).1.continuous (hdecay t₀ ht₀).2.2.1)
  have hF'_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x‖ ^ 2 * pointwiseDiv (ksFlux 1 1 (ρ t₀) (planarPotential2D (ρ t₀))) x) volume :=
    ((contDiff_norm_sq (n := 2) ℝ).continuous.mul
      (continuous_pointwiseDiv_ksFlux 1 1 (hdecay t₀ ht₀).1 hpot₀)).aestronglyMeasurable
  have h_le : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball t₀ δ,
      ‖‖x‖ ^ 2 * pointwiseDiv (ksFlux 1 1 (ρ t) (planarPotential2D (ρ t))) x‖ ≤ bound x :=
    ae_of_all _ fun x t ht ↦ by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]; exact hbound t ht x
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball t₀ δ, HasDerivAt (fun s ↦ ‖x‖ ^ 2 * ρ s x)
      (‖x‖ ^ 2 * pointwiseDiv (ksFlux 1 1 (ρ t) (planarPotential2D (ρ t))) x) t :=
    ae_of_all _ fun x t ht ↦ ((isClassicalKellerSegelOn_def _ _ _ _ _ _ _ _).mp hKS t (hsub ht) x
      (mem_univ x)).2.2.1.const_mul (‖x‖ ^ 2)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem hF_meas hF_int hF'_meas
    h_le hbound_int h_diff).2
  rwa [integral_norm_sq_mul_pointwiseDiv_ksFlux_planarPotential2D_of_decay (hdecay t₀ ht₀)]
    at hres

private lemma hasDerivAt_secondMoment_on_Icc {I : Set ℝ} {T : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hKS : IsClassicalKellerSegelOn I Set.univ 1 1 0 0 ρ (fun t ↦ planarPotential2D (ρ t)))
    (hloc : ∀ t ∈ Icc 0 T, ∃ (δ : ℝ) (bound : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < δ ∧ Metric.ball t δ ⊆ I ∧ (∀ s ∈ Metric.ball t δ, HasPlanarSecondMomentDecay (ρ s)) ∧
      Integrable bound volume ∧ ∀ s ∈ Metric.ball t δ, ∀ x : EuclideanSpace ℝ (Fin 2),
        (1 + ‖x‖ ^ 2) * ‖pointwiseDiv (ksFlux 1 1 (ρ s) (planarPotential2D (ρ s))) x‖ ≤ bound x) :
    ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * ρ s x)
      ((∫ x : EuclideanSpace ℝ (Fin 2), ρ 0 x) / (2 * Real.pi) *
        (8 * Real.pi - ∫ x : EuclideanSpace ℝ (Fin 2), ρ 0 x)) t := fun t ht ↦ by
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), ρ t x = ∫ x : EuclideanSpace ℝ (Fin 2), ρ 0 x := by
    refine integral_density_eq_const ht.1 hKS fun u hu ↦ ?_
    obtain ⟨δ, bound, hδ, hsub, hdec, hb_int, hb⟩ := hloc u ⟨hu.1, hu.2.trans ht.2⟩
    obtain ⟨hρu_int, _, hflux_int⟩ :=
      integrable_ksFlux_planarPotential2D_of_decay (hdec u (Metric.mem_ball_self hδ))
    exact ⟨δ, bound, hδ, hsub, fun s hs ↦ ⟨(hdec s hs).1,
      contDiff_planarPotential2D_of_decay (hdec s hs).1
        (integrable_one_add_norm_of_quad_weight (hdec s hs).1.continuous (hdec s hs).2.2.1)⟩,
      hρu_int, hflux_int, hb_int, fun s hs x ↦
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith [sq_nonneg ‖x‖])).trans (hb s hs x)⟩
  obtain ⟨δ, bound, hδ, hsub, hdec, hb_int, hb⟩ := hloc t ht
  have hd := hasDerivAt_secondMoment_planarKS δ hδ hsub hKS hdec hb_int fun s hs x ↦
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hb s hs x)
  rwa [hmass] at hd

private lemma strictMonoOn_of_hasDerivAt_const_pos {T c : ℝ} (hc : 0 < c) {V : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt V c t) : StrictMonoOn V (Icc 0 T) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Icc] at ht; rwa [(hderiv t (Ioo_subset_Icc_self ht)).deriv]

private lemma upper_bound_of_hasDerivAt_const_neg {T M V₀ V_T : ℝ} (hT : 0 ≤ T)
    (hM : 8 * Real.pi < M) (hVT : 0 ≤ V_T) {V : ℝ → ℝ} (h0 : V 0 = V₀) (hT_eq : V T = V_T)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt V (M / (2 * Real.pi) * (8 * Real.pi - M)) t) :
    T ≤ 2 * Real.pi * V₀ / (M * (M - 8 * Real.pi)) := by
  let g : ℝ → ℝ := fun t ↦ V t - (M / (2 * Real.pi) * (8 * Real.pi - M)) * t
  have hg_zero : ∀ t ∈ uIcc 0 T, HasDerivAt g 0 t := fun t ht ↦ by
    simpa [g] using (hderiv t (uIcc_of_le hT ▸ ht)).fun_sub
      ((hasDerivAt_id t).const_mul (M / (2 * Real.pi) * (8 * Real.pi - M)))
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_zero intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hI
  have hlin : V_T = V₀ + (M / (2 * Real.pi) * (8 * Real.pi - M)) * T := by
    dsimp [g] at hI; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [le_div_iff₀ (by nlinarith [hpi] : 0 < M * (M - 8 * Real.pi))]
  rw [show (M / (2 * Real.pi) * (8 * Real.pi - M)) * T =
      -(M * (M - 8 * Real.pi) * T / (2 * Real.pi)) by field_simp [hpi.ne']; ring] at hlin
  have h2 : M * (M - 8 * Real.pi) * T / (2 * Real.pi) ≤ V₀ := by linarith
  calc T * (M * (M - 8 * Real.pi))
      = (M * (M - 8 * Real.pi) * T / (2 * Real.pi)) * (2 * Real.pi) := by field_simp [hpi.ne']
    _ ≤ 2 * Real.pi * V₀ := (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)

/-- End-to-end subcritical second-moment expansion in 2D ($0 < M_0 < 8\pi$). -/
theorem secondMoment_strictMono_of_mass_lt_eight_pi {I : Set ℝ} {T : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hM0 : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), ρ 0 x)
    (hM : (∫ x : EuclideanSpace ℝ (Fin 2), ρ 0 x) < 8 * Real.pi)
    (hKS : IsClassicalKellerSegelOn I Set.univ 1 1 0 0 ρ (fun t ↦ planarPotential2D (ρ t)))
    (hloc : ∀ t ∈ Icc 0 T, ∃ (δ : ℝ) (bound : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < δ ∧ Metric.ball t δ ⊆ I ∧ (∀ s ∈ Metric.ball t δ, HasPlanarSecondMomentDecay (ρ s)) ∧
      Integrable bound volume ∧ ∀ s ∈ Metric.ball t δ, ∀ x : EuclideanSpace ℝ (Fin 2),
        (1 + ‖x‖ ^ 2) * ‖pointwiseDiv (ksFlux 1 1 (ρ s) (planarPotential2D (ρ s))) x‖ ≤ bound x) :
    StrictMonoOn (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * ρ t x) (Icc 0 T) :=
  strictMonoOn_of_hasDerivAt_const_pos (mul_pos (div_pos hM0 (by positivity)) (sub_pos.mpr hM))
    (hasDerivAt_secondMoment_on_Icc hKS hloc)

/-- End-to-end supercritical finite-time blowup obstruction in 2D ($M_0 > 8\pi$):
$T \le 2\pi \int_{\mathbb{R}^2} \|x\|^2 \rho(0, x)\, dx / (M_0 (M_0 - 8\pi))$. -/
theorem no_global_planarKS_of_mass_gt_eight_pi {I : Set ℝ} {T : ℝ} (hT : 0 ≤ T)
    {ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hM : 8 * Real.pi < ∫ x : EuclideanSpace ℝ (Fin 2), ρ 0 x)
    (hnonneg : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ ρ T x)
    (hKS : IsClassicalKellerSegelOn I Set.univ 1 1 0 0 ρ (fun t ↦ planarPotential2D (ρ t)))
    (hloc : ∀ t ∈ Icc 0 T, ∃ (δ : ℝ) (bound : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < δ ∧ Metric.ball t δ ⊆ I ∧ (∀ s ∈ Metric.ball t δ, HasPlanarSecondMomentDecay (ρ s)) ∧
      Integrable bound volume ∧ ∀ s ∈ Metric.ball t δ, ∀ x : EuclideanSpace ℝ (Fin 2),
        (1 + ‖x‖ ^ 2) * ‖pointwiseDiv (ksFlux 1 1 (ρ s) (planarPotential2D (ρ s))) x‖ ≤ bound x) :
    T ≤ 2 * Real.pi * (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * ρ 0 x) /
      ((∫ x : EuclideanSpace ℝ (Fin 2), ρ 0 x) *
        ((∫ x : EuclideanSpace ℝ (Fin 2), ρ 0 x) - 8 * Real.pi)) :=
  upper_bound_of_hasDerivAt_const_neg hT hM
    (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hnonneg x)) rfl rfl
    (hasDerivAt_secondMoment_on_Icc hKS hloc)

/-! ### Whole-Space Gaussian and Compact Bump Non-Vacuity Witnesses -/

/-- Non-vacuity witness on a strictly positive whole-space Gaussian density $f(x) = M_0 G_1(x)$
($M_0 > 0$) on $\mathbb{R}^2$ solving $\Delta(\mathrm{planarPotential2D}\,f) = -f$ and the exact
planar second-moment flux identity. -/
theorem gaussian2D_planarPotential_secondMoment_witness {M₀ : ℝ} (hM₀ : 0 < M₀) :
    HasPlanarSecondMomentDecay (fun x : EuclideanSpace ℝ (Fin 2) ↦ M₀ * heatKernel 1 x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 < M₀ * heatKernel 1 x) ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), M₀ * heatKernel 1 x) = M₀ ∧
      Δ (planarPotential2D (fun x : EuclideanSpace ℝ (Fin 2) ↦ M₀ * heatKernel 1 x)) =
        -(fun x : EuclideanSpace ℝ (Fin 2) ↦ M₀ * heatKernel 1 x) ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * pointwiseDiv (ksFlux 1 1
        (fun y ↦ M₀ * heatKernel 1 y) (planarPotential2D (fun y ↦ M₀ * heatKernel 1 y))) x) =
        M₀ / (2 * Real.pi) * (8 * Real.pi - M₀) := by
  let K : EuclideanSpace ℝ (Fin 2) → ℝ := heatKernel 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ M₀ * K x
  have hf_smul : f = M₀ • K := rfl
  have hf_pos : ∀ x, 0 < f x := fun x ↦ mul_pos hM₀ (TauCeti.heatKernel_pos zero_lt_one x)
  have hf_cd : ContDiff ℝ 2 f := contDiff_const.mul (TauCeti.contDiff_heatKernel 1 (k := 2))
  have hK2_int : Integrable (heatKernel 2 : EuclideanSpace ℝ (Fin 2) → ℝ) volume :=
    TauCeti.integrable_heatKernel (by norm_num)
  have hdom_K : ∀ {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : Continuous q) (k : ℕ),
      (∀ x, 0 ≤ q x) → (∀ x, (1 + ‖x‖ ^ 2) * q x ≤ M₀ * ((1 + ‖x‖) ^ k * K x)) →
      Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * q x) volume := fun {q} hq k hq_nn hq_le ↦ by
    obtain ⟨Ck, _, hCk⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le
      (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one k
    refine (hK2_int.const_mul (M₀ * Ck)).mono'
      ((continuous_const.add (contDiff_norm_sq (n := 2) ℝ).continuous).mul
        hq).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hq_nn x))]
    exact (hq_le x).trans ((mul_le_mul_of_nonneg_left (hCk x) hM₀.le).trans_eq
      (by rw [mul_one]; ring))
  have hgrad_K : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ K x = -(2⁻¹ : ℝ) • (K x • x) := fun x ↦ by
    set c₀ : ℝ := (4 * Real.pi * 1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2)
    let φ : ℝ → ℝ := fun r ↦ c₀ * Real.exp (-r / (4 * 1))
    have hcomp : K = φ ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - 0‖ ^ 2 :=
      funext fun z ↦ by dsimp only [K, φ, c₀, Function.comp_def]; rw [sub_zero, heatKernel_apply]
    have hlin : HasDerivAt (fun r : ℝ ↦ -r / (4 * 1)) (-(4 : ℝ)⁻¹) (‖x - 0‖ ^ 2) := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id (‖x - 0‖ ^ 2)).neg.div_const (4 : ℝ)
    have hdφ : HasDerivAt φ (-(4 : ℝ)⁻¹ * K x) (‖x - 0‖ ^ 2) :=
      (hlin.exp.const_mul c₀).congr_deriv (by
        dsimp only [K, c₀]; rw [sub_zero, heatKernel_apply]; ring)
    have hgrad := HasDerivAt.comp_hasGradientAt (g := fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖z - 0‖ ^ 2) hdφ (TauCeti.hasGradientAt_norm_sq_sub 0 x)
    conv_lhs => rw [hcomp]
    rw [hgrad.gradient, sub_zero, smul_smul, neg_smul, smul_smul, ← neg_smul]; congr 1; ring
  have hdec : HasPlanarSecondMomentDecay f := by
    refine ⟨hf_cd, ⟨M₀ * (4 * Real.pi * 1) ^
        (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2), fun x ↦ ?_⟩, ?_, ?_, ?_⟩
    · rw [abs_of_pos (hf_pos x)]
      exact mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le zero_lt_one x) hM₀.le
    · refine hdom_K hf_cd.continuous.abs 2 (fun _ ↦ abs_nonneg _) fun x ↦ ?_
      have hK_pos := TauCeti.heatKernel_pos zero_lt_one x
      rw [abs_of_pos (hf_pos x),
        show (1 + ‖x‖ ^ 2) * (M₀ * K x) = M₀ * ((1 + ‖x‖ ^ 2) * K x) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x]) hK_pos.le) hM₀.le
    · refine hdom_K (hf_cd.continuous_gradient two_ne_zero).norm 3 (fun _ ↦ norm_nonneg _)
        fun x ↦ ?_
      have hK_pos := TauCeti.heatKernel_pos zero_lt_one x
      have hgf : ∇ f x = M₀ • ∇ K x := by
        rw [hf_smul, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
      rw [hgf, hgrad_K x, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hM₀.le, norm_neg,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hK_pos.le,
        show (1 + ‖x‖ ^ 2) * (M₀ * (2⁻¹ * (K x * ‖x‖))) =
          M₀ * (((1 + ‖x‖ ^ 2) * (2⁻¹ * ‖x‖)) * K x) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by nlinarith [norm_nonneg x, sq_nonneg ‖x‖]) hK_pos.le) hM₀.le
    · refine hdom_K hf_cd.continuous_laplacian.abs 4 (fun _ ↦ abs_nonneg _) fun x ↦ ?_
      have hK_pos := TauCeti.heatKernel_pos zero_lt_one x
      have hΔf : Δ f x = M₀ * Δ K x := by
        rw [hf_smul]; exact laplacian_smul M₀ (TauCeti.contDiff_heatKernel 1 (k := 2)).contDiffAt
      rw [hΔf, TauCeti.laplacian_heatKernel 1 x, finrank_euclideanSpace_fin, Nat.cast_ofNat,
        abs_mul, abs_mul, abs_of_pos hM₀, abs_of_pos hK_pos]
      have habs : |‖x‖ ^ 2 / (4 * 1 ^ 2) - 2 / (2 * 1)| ≤ ‖x‖ ^ 2 / 4 + 1 :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity)]; norm_num)
      calc (1 + ‖x‖ ^ 2) * (M₀ * (|‖x‖ ^ 2 / (4 * 1 ^ 2) - 2 / (2 * 1)| * K x))
          ≤ M₀ * (((1 + ‖x‖ ^ 2) * (‖x‖ ^ 2 / 4 + 1)) * K x) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right habs hK_pos.le) hM₀.le) (by positivity)).trans_eq
              (by ring)
        _ ≤ M₀ * ((1 + ‖x‖) ^ 4 * K x) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x, sq_nonneg ‖x‖]) hK_pos.le)
            hM₀.le
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), f x = M₀ := by
    dsimp only [f, K]; rw [integral_const_mul, TauCeti.integral_heatKernel zero_lt_one, mul_one]
  refine ⟨hdec, hf_pos, hmass, laplacian_planarPotential2D_of_decay hf_cd
    (integrable_one_add_norm_of_quad_weight hf_cd.continuous hdec.2.2.1), ?_⟩
  rw [integral_norm_sq_mul_pointwiseDiv_ksFlux_planarPotential2D_of_decay hdec, hmass]

private lemma unitBump2D_integral_bounds :
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    Real.pi ≤ ∫ x : EuclideanSpace ℝ (Fin 2), b x ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), b x) ≤ 4 * Real.pi := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_int : Integrable b volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hvol : ∀ r : ℝ, 0 ≤ r →
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = r ^ 2 * Real.pi := fun r hr ↦ by
    rw [Measure.real_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ← ENNReal.ofReal_pow hr, ENNReal.toReal_ofReal (sq_nonneg r),
      ENNReal.toReal_ofReal Real.pi_pos.le]
  refine ⟨?_, ?_⟩
  · calc Real.pi = ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, b x := by
          rw [setIntegral_congr_fun measurableSet_closedBall
              fun x hx ↦ b.one_of_mem_closedBall hx,
            setIntegral_const, smul_eq_mul, mul_one, hvol 1 zero_le_one, one_pow, one_mul]
      _ ≤ ∫ x : EuclideanSpace ℝ (Fin 2), b x :=
          setIntegral_le_integral hb_int (ae_of_all _ fun _ ↦ b.nonneg)
  · calc ∫ x : EuclideanSpace ℝ (Fin 2), b x
        = ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, b x :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ b.zero_of_le_dist
            (by rw [mem_closedBall_zero_iff, not_le] at hx
                simpa [dist_zero_right] using hx.le)).symm
      _ ≤ ∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, (1 : ℝ) :=
          setIntegral_mono_on hb_int.integrableOn
            (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall
            fun _ _ ↦ b.le_one
      _ = 4 * Real.pi := by
          rw [setIntegral_const, smul_eq_mul, mul_one, hvol 2 zero_le_two]; norm_num

/-- Non-vacuity witness for the supercritical 2D second-moment flux identity ($M > 8\pi$). -/
theorem exists_compact_bump_supercritical_flux_neg :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x) ∧ 8 * Real.pi < (∫ x, f x) ∧
      (∫ x, ‖x‖ ^ 2 * pointwiseDiv (ksFlux 1 1 f (planarPotential2D f)) x) < 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 10 * b x
  have hf_cd : ContDiff ℝ 2 f := contDiff_const.mul (b.contDiff (n := 2))
  have hf_cs : HasCompactSupport f := b.hasCompactSupport.comp_left (by simp)
  have hM : 8 * Real.pi < ∫ x : EuclideanSpace ℝ (Fin 2), f x := by
    have hmul : ∫ x : EuclideanSpace ℝ (Fin 2), f x = 10 * ∫ x, b x := integral_const_mul 10 b
    nlinarith [Real.pi_pos, unitBump2D_integral_bounds.1]
  refine ⟨f, hf_cd, hf_cs, fun _ ↦ mul_nonneg (by norm_num) b.nonneg, hM, ?_⟩
  rw [integral_norm_sq_mul_pointwiseDiv_ksFlux_planarPotential2D hf_cd hf_cs]
  have h1 : 0 < (∫ x, f x) / (2 * Real.pi) := div_pos (by linarith [Real.pi_pos]) (by positivity)
  nlinarith

/-- Non-vacuity witness for the subcritical 2D second-moment flux identity ($0 < M < 8\pi$). -/
theorem exists_compact_bump_subcritical_flux_pos :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x) ∧ 0 < (∫ x, f x) ∧ (∫ x, f x) < 8 * Real.pi ∧
      0 < (∫ x, ‖x‖ ^ 2 * pointwiseDiv (ksFlux 1 1 f (planarPotential2D f)) x) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_cd : ContDiff ℝ 2 b := b.contDiff (n := 2)
  have hb_cs : HasCompactSupport b := b.hasCompactSupport
  obtain ⟨hb_ge, hb_le⟩ := unitBump2D_integral_bounds
  have hb_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), b x := by linarith [Real.pi_pos]
  have hb_lt : (∫ x : EuclideanSpace ℝ (Fin 2), b x) < 8 * Real.pi := by linarith [Real.pi_pos]
  refine ⟨b, hb_cd, hb_cs, fun _ ↦ b.nonneg, hb_pos, hb_lt, ?_⟩
  rw [integral_norm_sq_mul_pointwiseDiv_ksFlux_planarPotential2D hb_cd hb_cs]
  exact mul_pos (div_pos hb_pos (by positivity)) (sub_pos.mpr hb_lt)

end Papers.arxiv_2309_13554
