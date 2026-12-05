module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Brown, "An estimate arising in
   scattering theory", arXiv:2303.17501, https://arxiv.org/abs/2303.17501v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2303_17501.ComplexStokes

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Radial Puncture Bumps and Cauchy Principal-Value Integration by Parts

This module constructs smooth radial puncture cutoffs around a pole $z \in \mathbb{C}$, proves
cancellation of angular $e^{-2i\theta}$ singular integrals on annuli, and establishes the Cauchy
principal-value oscillatory Stokes limit for globally $C^1$ potentials and compactly supported
$C^1$ sources in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_17501.radialPunctureBump`: smooth radial cutoff equal to $1$ on
  $\overline{B(z, \varepsilon)}$ and vanishing outside $B(z, 2\varepsilon)$.
* `Papers.arxiv_2303_17501.tendsto_pv_ibp_of_smooth_source`: Cauchy principal-value oscillatory
  integration-by-parts limit on bounded planar Lipschitz domains for $C^1_c(\mathbb{C})$ sources.
* `Papers.arxiv_2303_17501.norm_innerConjCauchy_sub_le_of_disjoint`,
  `Papers.arxiv_2303_17501.norm_setIntegral_annulus_inv_sq_le`: local Lipschitz and uniform
  annular singular-integral bounds away from the support of a rough $L^4$ source.

## Source correspondence

* `main.tex` (`arXiv:2303.17501`):
  * Punctured-domain principal-value Stokes limit in `\label{OpRep}`:
    `tendsto_pv_ibp_of_smooth_source`, `norm_setIntegral_annulus_inv_sq_le`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ComplexConjugate ContDiff Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_17501

private lemma wirtingerDeriv_sub_inv_right {z ζ : ℂ} (hne : ζ ≠ z) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ (z - w)⁻¹) ζ 1 = ((z - ζ) ^ 2)⁻¹ := by
  have hsub : HasDerivAt (fun w : ℂ ↦ z - w) (-1) ζ := by
    have h1 := (hasDerivAt_id ζ).const_sub z
    exact h1
  have hd : HasDerivAt (fun w : ℂ ↦ (z - w)⁻¹) (-(-1) / (z - ζ) ^ 2) ζ :=
    hsub.inv (sub_ne_zero.mpr hne.symm)
  rw [hd.differentiableAt.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv, hd.deriv]
  ring

private lemma integral_exp_neg_two_mul_I_local :
    ∫ θ : ℝ in -Real.pi..Real.pi, Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
  let F : ℝ → ℂ := fun t ↦
    ((-2 : ℂ) * Complex.I)⁻¹ * Complex.exp ((-2 : ℂ) * (t : ℂ) * Complex.I)
  have hd : ∀ θ : ℝ, HasDerivAt F (Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-2 : ℂ) * (t : ℂ) * Complex.I)
        ((-2 : ℂ) * Complex.I) θ := by
      have h0 := (((hasDerivAt_id θ).ofReal_comp).const_mul (-2 : ℂ)).mul_const Complex.I
      simpa using h0
    have h2 := ((Complex.hasDerivAt_exp _).comp θ h1).const_mul ((-2 : ℂ) * Complex.I)⁻¹
    refine h2.congr_deriv ?_
    have hne : (-2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    calc ((-2 : ℂ) * Complex.I)⁻¹ *
          (Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I) * ((-2 : ℂ) * Complex.I))
        = ((-2 : ℂ) * Complex.I)⁻¹ * ((-2 : ℂ) * Complex.I) *
            Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I) := by ring
      _ = Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I) := by rw [inv_mul_cancel₀ hne, one_mul]
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I))
      volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ) hint]
  have hper : Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I) =
      Complex.exp ((-2 : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-2, ?_⟩
    push_cast; ring
  dsimp [F]
  rw [hper, sub_self]

/-- Smooth radial bump `ψ_ε(ζ) = Real.smoothTransition ((4 * ε^2 - ‖ζ - z‖^2) / (3 * ε^2))`
equal to `1` on `closedBall z ε` and supported in `closedBall z (2 * ε)`. Its Wirtinger derivative
multiplied by `(z - ζ)⁻¹` integrates to `0` over `ℂ` by angular orthogonality (`e^{-2iθ}`), and
against any continuous `H` its error `∫_ℂ (z - ζ)⁻¹ * ∂_ζ ψ_ε(ζ) * H(ζ)` tends to `0` as
`ε → 0⁺`. -/
def radialPunctureBump (z : ℂ) (ε : ℝ) (ζ : ℂ) : ℝ :=
  Real.smoothTransition ((4 * ε ^ 2 - ‖ζ - z‖ ^ 2) / (3 * ε ^ 2))

theorem radialPunctureBump_def (z : ℂ) (ε : ℝ) (ζ : ℂ) :
    radialPunctureBump z ε ζ =
      Real.smoothTransition ((4 * ε ^ 2 - ‖ζ - z‖ ^ 2) / (3 * ε ^ 2)) := by rfl

theorem radialPunctureBump_nonneg (z : ℂ) (ε : ℝ) (ζ : ℂ) :
    0 ≤ radialPunctureBump z ε ζ :=
  Real.smoothTransition.nonneg _

theorem radialPunctureBump_le_one (z : ℂ) (ε : ℝ) (ζ : ℂ) :
    radialPunctureBump z ε ζ ≤ 1 :=
  Real.smoothTransition.le_one _

theorem radialPunctureBump_one {z ζ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hζ : ζ ∈ closedBall z ε) : radialPunctureBump z ε ζ = 1 := by
  rw [mem_closedBall, dist_eq_norm] at hζ
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity : 0 < 3 * ε ^ 2)]
  nlinarith [norm_nonneg (ζ - z)]

theorem radialPunctureBump_zero {z ζ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hζ : 2 * ε ≤ dist ζ z) : radialPunctureBump z ε ζ = 0 := by
  rw [dist_eq_norm] at hζ
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (ζ - z)]) (by positivity)

theorem contDiff_radialPunctureBump (z : ℂ) (ε : ℝ) :
    ContDiff ℝ ∞ (radialPunctureBump z ε) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

private lemma wirtingerDeriv_radialPunctureBump {z ζ : ℂ} {ε : ℝ} :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) ζ 1 =
      ((-deriv Real.smoothTransition ((4 * ε ^ 2 - ‖ζ - z‖ ^ 2) / (3 * ε ^ 2)) /
        (3 * ε ^ 2) : ℝ) : ℂ) * starRingEnd ℂ (ζ - z) := by
  have hd_norm_sq := ((hasFDerivAt_id ζ).sub_const z).norm_sq
  have hd_sub := (hasFDerivAt_const (4 * ε ^ 2) ζ).sub hd_norm_sq
  have hd_arg := hd_sub.const_smul (3 * ε ^ 2)⁻¹
  have hd_real :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      |>.comp_hasFDerivAt ζ hd_arg
  have hd_cplx : HasFDerivAt (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) _ ζ :=
    (Complex.ofRealCLM.hasFDerivAt.comp ζ hd_real).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [radialPunctureBump, div_eq_inv_mul])
  rw [TauCeti.wirtingerDeriv_apply, hd_cplx.fderiv]
  apply Complex.ext <;> simp [Complex.inner, div_eq_inv_mul] <;> ring

private lemma continuous_sub_inv_mul_wirtingerDeriv_radialPunctureBump
    (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun ζ : ℂ ↦ (z - ζ)⁻¹ *
      TauCeti.wirtingerDeriv (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) ζ 1) := by
  rw [continuous_iff_continuousAt]
  intro ζ
  by_cases hζ : ζ ∈ ball z ε
  · refine continuousAt_const (y := (0 : ℂ)) |>.congr
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hζ) fun w hw ↦ ?_)
    have hev : (fun u : ℂ ↦ (radialPunctureBump z ε u : ℂ)) =ᶠ[𝓝 w] 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      simp [radialPunctureBump_one hε (ball_subset_closedBall hu)]
    simp [hev.wirtingerDeriv_eq]
  · have hne : z - ζ ≠ 0 := fun h0 ↦ hζ ((sub_eq_zero.mp h0).symm ▸ mem_ball_self hε)
    have hc1 : ContinuousAt (fun w : ℂ ↦ (z - w)⁻¹) ζ :=
      (continuousAt_const.sub continuousAt_id).inv₀ hne
    have hc2 : Continuous (fun w : ℂ ↦
        TauCeti.wirtingerDeriv (fun u : ℂ ↦ (radialPunctureBump z ε u : ℂ)) w 1) := by
      simp only [wirtingerDeriv_radialPunctureBump]
      have hdS : Continuous (deriv Real.smoothTransition) :=
        (Real.smoothTransition.contDiff.iterate_deriv 1).continuous
      fun_prop
    exact hc1.mul hc2.continuousAt

private lemma integral_sub_inv_mul_wirtingerDeriv_radialPunctureBump_eq_zero
    (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ ζ : ℂ, (z - ζ)⁻¹ *
      TauCeti.wirtingerDeriv (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) ζ 1 = 0 := by
  let g : ℂ → ℂ := fun ζ ↦ (z - ζ)⁻¹ *
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) ζ 1
  have hg_zero_out : ∀ ζ, 2 * ε < dist ζ z → g ζ = 0 := fun ζ hζ ↦ by
    have hopen : IsOpen {w : ℂ | 2 * ε < dist w z} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hev : (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) =ᶠ[𝓝 ζ] 0 := by
      filter_upwards [hopen.mem_nhds hζ] with w hw
      simp [radialPunctureBump_zero hε (le_of_lt hw)]
    simp [g, hev.wirtingerDeriv_eq]
  have hg_cont : Continuous g :=
    continuous_sub_inv_mul_wirtingerDeriv_radialPunctureBump z hε
  have hg_cpt : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall z (2 * ε)) fun ζ hζ ↦ ?_
    rw [mem_closedBall, not_le] at hζ
    exact hg_zero_out ζ hζ
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_cpt
  rw [hg_int.integral_eq_integral_circleMap z]
  refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := hρ
  have hcirc : ∀ θ : ℝ, g (circleMap z ρ θ) =
      ((deriv Real.smoothTransition ((4 * ε ^ 2 - ρ ^ 2) / (3 * ε ^ 2)) / (3 * ε ^ 2) : ℝ) : ℂ) *
        Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I) := fun θ ↦ by
    dsimp only [g]
    rw [wirtingerDeriv_radialPunctureBump]
    have h1 : circleMap z ρ θ - z = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [circleMap]
    have h2 : z - circleMap z ρ θ = -((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      simp [circleMap]
    have hnorm : ‖circleMap z ρ θ - z‖ = ρ := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ_pos]
    have hconj : starRingEnd ℂ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (ρ : ℂ) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [hnorm, h1, h2, hconj]
    have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    have he_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hρ_ne, he_ne]
    push_cast; ring
  simp_rw [hcirc, intervalIntegral.integral_const_mul, integral_exp_neg_two_mul_I_local,
    mul_zero, smul_zero]

private lemma tendsto_integral_wirtingerDeriv_radialPunctureBump_mul
    {Ω : Set ℂ} (hΩ_open : IsOpen Ω) {H : ℂ → ℂ} (hH : Continuous H) {z : ℂ} (hz : z ∈ Ω) :
    Tendsto (fun ε : ℝ ↦ ∫ ζ in Ω,
        (-2 * Complex.I) * ((z - ζ)⁻¹ *
          TauCeti.wirtingerDeriv (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) ζ 1 * H ζ))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀Ω⟩ := Metric.isOpen_iff.mp hΩ_open z hz
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL₁_nn : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  let g (ε : ℝ) (ζ : ℂ) : ℂ := (z - ζ)⁻¹ *
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) ζ 1
  have hg_norm_le {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
      ‖g ε ζ‖ ≤ (closedBall z (2 * ε)).indicator (fun _ ↦ 2 * L₁ / (3 * ε ^ 2)) ζ := by
    by_cases hζ_cb : ζ ∈ closedBall z (2 * ε)
    · rw [indicator_of_mem hζ_cb]
      by_cases hζ_in : ζ ∈ ball z ε
      · have hev : (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) =ᶠ[𝓝 ζ] 1 := by
          filter_upwards [isOpen_ball.mem_nhds hζ_in] with w hw
          simp [radialPunctureBump_one hε (ball_subset_closedBall hw)]
        have hg0 : g ε ζ = 0 := by simp [g, hev.wirtingerDeriv_eq]
        rw [hg0, norm_zero]; positivity
      · have hdist_ge : ε ≤ ‖ζ - z‖ := by
          rw [mem_ball, dist_eq_norm, not_lt] at hζ_in; exact hζ_in
        have hne : ‖ζ - z‖ ≠ 0 := (lt_of_lt_of_le hε hdist_ge).ne'
        dsimp only [g]
        rw [wirtingerDeriv_radialPunctureBump, norm_mul, norm_inv, norm_mul,
          Complex.norm_conj, Complex.norm_real, norm_sub_rev]
        calc ‖ζ - z‖⁻¹ *
              (‖-deriv Real.smoothTransition ((4 * ε ^ 2 - ‖ζ - z‖ ^ 2) / (3 * ε ^ 2)) /
                (3 * ε ^ 2)‖ * ‖ζ - z‖)
            = ‖deriv Real.smoothTransition ((4 * ε ^ 2 - ‖ζ - z‖ ^ 2) / (3 * ε ^ 2))‖ /
                (3 * ε ^ 2) := by
                rw [norm_div, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ 3 * ε ^ 2)]
                field_simp [hne]
          _ ≤ L₁ / (3 * ε ^ 2) :=
              div_le_div_of_nonneg_right (hL₁ _) (by positivity)
          _ ≤ 2 * L₁ / (3 * ε ^ 2) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [indicator_of_notMem hζ_cb]
      have hgt : 2 * ε < dist ζ z := not_le.mp hζ_cb
      have hopen : IsOpen {w : ℂ | 2 * ε < dist w z} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hev : (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) =ᶠ[𝓝 ζ] 0 := by
        filter_upwards [hopen.mem_nhds hgt] with w hw
        simp [radialPunctureBump_zero hε (le_of_lt hw)]
      simp [g, hev.wirtingerDeriv_eq]
  rw [Metric.tendsto_nhds]
  intro η hη
  set C := 2 * (8 * Real.pi * L₁ / 3) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hH.continuousAt (x := z))
    (η / C) (div_pos hη hC_pos)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hδ₀_pos) (half_pos hδ₁_pos))] with ε hε
  have hε_pos : 0 < ε := hε.1
  have h2ε_δ₀ : 2 * ε < δ₀ := by linarith [(lt_min_iff.mp hε.2).1]
  have h2ε_δ₁ : 2 * ε < δ₁ := by linarith [(lt_min_iff.mp hε.2).2]
  have hcb_Ω : closedBall z (2 * ε) ⊆ Ω := (closedBall_subset_ball h2ε_δ₀).trans hδ₀Ω
  have hg_cont : Continuous (g ε) :=
    continuous_sub_inv_mul_wirtingerDeriv_radialPunctureBump z hε_pos
  have hg_cpt : HasCompactSupport (g ε) := by
    refine HasCompactSupport.intro (isCompact_closedBall z (2 * ε)) fun ζ hζ ↦ ?_
    have hnorm0 := hg_norm_le hε_pos ζ
    rw [indicator_of_notMem hζ, norm_le_zero_iff] at hnorm0
    exact hnorm0
  have heq_univ : (∫ ζ in Ω, (-2 * Complex.I) * (g ε ζ * H ζ)) =
      (-2 * Complex.I) * ∫ ζ : ℂ, g ε ζ * (H ζ - H z) := by
    have h1 : (∫ ζ in Ω, (-2 * Complex.I) * (g ε ζ * H ζ)) =
        ∫ ζ : ℂ, (-2 * Complex.I) * (g ε ζ * H ζ) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζΩ ↦ ?_
      have hζ_ncb : ζ ∉ closedBall z (2 * ε) := fun hcb ↦ hζΩ (hcb_Ω hcb)
      have h0 : g ε ζ = 0 := by
        have hle := hg_norm_le hε_pos ζ
        rwa [indicator_of_notMem hζ_ncb, norm_le_zero_iff] at hle
      simp [h0]
    have hint_gH : Integrable (fun ζ ↦ g ε ζ * H ζ) :=
      (hg_cont.mul hH).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hg_cpt)
    have hint_g : Integrable (g ε) := hg_cont.integrable_of_hasCompactSupport hg_cpt
    rw [h1, integral_const_mul]
    congr 1
    have hzero : ∫ ζ : ℂ, g ε ζ * H z = 0 := by
      rw [integral_mul_const,
        integral_sub_inv_mul_wirtingerDeriv_radialPunctureBump_eq_zero z hε_pos, zero_mul]
    rw [← sub_zero (∫ ζ : ℂ, g ε ζ * H ζ), ← hzero, ← integral_sub hint_gH (hint_g.mul_const _)]
    congr 1; ext ζ; ring
  rw [dist_zero_right]
  change ‖∫ ζ in Ω, (-2 * Complex.I) * (g ε ζ * H ζ)‖ < η
  rw [heq_univ, norm_mul, show ‖-2 * Complex.I‖ = 2 by simp]
  have hint_bound : Integrable
      ((closedBall z (2 * ε)).indicator (fun _ : ℂ ↦ (2 * L₁ / (3 * ε ^ 2)) * (η / C))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hint_le : ‖∫ ζ : ℂ, g ε ζ * (H ζ - H z)‖ ≤
      (8 * Real.pi * L₁ / 3) * (η / C) := by
    calc ‖∫ ζ : ℂ, g ε ζ * (H ζ - H z)‖
        ≤ ∫ ζ : ℂ, (closedBall z (2 * ε)).indicator
            (fun _ ↦ (2 * L₁ / (3 * ε ^ 2)) * (η / C)) ζ := by
          refine norm_integral_le_of_norm_le hint_bound (Eventually.of_forall fun ζ ↦ ?_)
          by_cases hζ : ζ ∈ closedBall z (2 * ε)
          · rw [indicator_of_mem hζ, norm_mul]
            have h1 := hg_norm_le hε_pos ζ
            rw [indicator_of_mem hζ] at h1
            have h2 : ‖H ζ - H z‖ ≤ η / C := by
              rw [← dist_eq_norm]
              exact (hδ₁ ((mem_closedBall.mp hζ).trans_lt h2ε_δ₁)).le
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          · have h0 := hg_norm_le hε_pos ζ
            rw [indicator_of_notMem hζ, norm_le_zero_iff] at h0
            simp [h0, indicator_of_notMem hζ]
      _ = (volume.real (closedBall z (2 * ε))) * ((2 * L₁ / (3 * ε ^ 2)) * (η / C)) := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      _ = (8 * Real.pi * L₁ / 3) * (η / C) := by
          rw [measureReal_def, Complex.volume_closedBall,
            ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
            ENNReal.coe_toReal, NNReal.coe_real_pi]
          field_simp [hε_pos.ne']; ring
  calc 2 * ‖∫ ζ : ℂ, g ε ζ * (H ζ - H z)‖
      ≤ 2 * ((8 * Real.pi * L₁ / 3) * (η / C)) :=
        mul_le_mul_of_nonneg_left hint_le zero_le_two
    _ = (2 * (8 * Real.pi * L₁ / 3)) * (η / C) := by ring
    _ < C * (η / C) := by gcongr; dsimp [C]; linarith
    _ = η := mul_div_cancel₀ η hC_pos.ne'

private lemma tendsto_annulus_bump_inv_sq_mul
    {Ω : Set ℂ} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    {H : ℂ → ℂ} (hH : Continuous H) {z : ℂ} (hz : z ∈ Ω) :
    Tendsto (fun ε : ℝ ↦
        (∫ ζ in Ω \ closedBall z ε, (-2 * Complex.I) * (((z - ζ) ^ 2)⁻¹ * H ζ)) -
        ∫ ζ in Ω, (-2 * Complex.I) *
          (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ * H ζ))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀Ω⟩ := Metric.isOpen_iff.mp hΩ_open z hz
  let A (ε : ℝ) : Set ℂ := closedBall z (2 * ε) \ closedBall z ε
  let K (ε : ℝ) (ζ : ℂ) : ℂ :=
    (A ε).indicator (fun w ↦ (radialPunctureBump z ε w : ℂ) * ((z - w) ^ 2)⁻¹) ζ
  have hA_meas (ε : ℝ) : MeasurableSet (A ε) :=
    measurableSet_closedBall.diff measurableSet_closedBall
  have hK_asm (ε : ℝ) : AEStronglyMeasurable (K ε) volume := by
    refine AEStronglyMeasurable.indicator ?_ (hA_meas ε)
    exact ((Complex.continuous_ofReal.comp
      (contDiff_radialPunctureBump z ε).continuous).measurable.mul
      ((measurable_const.sub measurable_id).pow_const 2).inv).aestronglyMeasurable
  have hK_norm {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
      ‖K ε ζ‖ ≤ (closedBall z (2 * ε)).indicator (fun _ ↦ ε⁻¹ ^ 2) ζ := by
    by_cases hζA : ζ ∈ A ε
    · dsimp only [K]
      rw [Set.indicator_of_mem hζA, Set.indicator_of_mem hζA.1]
      have hrb : ‖(radialPunctureBump z ε ζ : ℂ)‖ ≤ 1 := by
        dsimp only [radialPunctureBump]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hdist : ε < ‖z - ζ‖ := by
        have h := not_le.mp (mt mem_closedBall.mpr hζA.2)
        rwa [dist_eq_norm, norm_sub_rev] at h
      calc ‖(radialPunctureBump z ε ζ : ℂ) * ((z - ζ) ^ 2)⁻¹‖
          = ‖(radialPunctureBump z ε ζ : ℂ)‖ * ‖((z - ζ) ^ 2)⁻¹‖ := norm_mul _ _
        _ ≤ 1 * ‖((z - ζ) ^ 2)⁻¹‖ := mul_le_mul_of_nonneg_right hrb (norm_nonneg _)
        _ = (‖z - ζ‖ ^ 2)⁻¹ := by simp
        _ ≤ (ε ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hdist.le 2)
        _ = ε⁻¹ ^ 2 := (inv_pow ε 2).symm
    · dsimp only [K]
      rw [Set.indicator_of_notMem hζA, norm_zero]
      by_cases hcb : ζ ∈ closedBall z (2 * ε)
      · rw [Set.indicator_of_mem hcb]; positivity
      · rw [Set.indicator_of_notMem hcb]
  have hK_int {ε : ℝ} (hε : 0 < ε) : Integrable (K ε) :=
    Integrable.mono'
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne))
      (hK_asm ε) (Eventually.of_forall (hK_norm hε))
  have hK_int_zero {ε : ℝ} (hε : 0 < ε) : ∫ ζ : ℂ, K ε ζ = 0 := by
    rw [(hK_int hε).integral_eq_integral_circleMap z]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ ↦ ?_
    have hρ_pos : 0 < ρ := hρ
    by_cases hρA : ε < ρ ∧ ρ ≤ 2 * ε
    · have hcirc : ∀ θ : ℝ, K ε (circleMap z ρ θ) =
          ((Real.smoothTransition ((4 * ε ^ 2 - ρ ^ 2) / (3 * ε ^ 2)) / ρ ^ 2 : ℝ) : ℂ) *
            Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I) := fun θ ↦ by
        have hmemA : circleMap z ρ θ ∈ A ε := by
          refine ⟨?_, ?_⟩
          · rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
              abs_of_pos hρ_pos]; exact hρA.2
          · rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
              abs_of_pos hρ_pos, not_le]; exact hρA.1
        dsimp only [K]
        rw [Set.indicator_of_mem hmemA]
        dsimp only [radialPunctureBump]
        have hnorm : ‖circleMap z ρ θ - z‖ = ρ := by
          rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ_pos]
        have hsub : z - circleMap z ρ θ = -((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          simp [circleMap]
        have hexp_inv : (Complex.exp ((θ : ℂ) * Complex.I) ^ 2)⁻¹ =
            Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
          congr 1; push_cast; ring
        rw [hnorm, hsub, neg_sq, mul_pow, mul_inv, hexp_inv]
        push_cast; ring
      simp_rw [hcirc, intervalIntegral.integral_const_mul, integral_exp_neg_two_mul_I_local,
        mul_zero, smul_zero]
    · have hcirc0 : ∀ θ : ℝ, K ε (circleMap z ρ θ) = 0 := fun θ ↦ by
        have hnotA : circleMap z ρ θ ∉ A ε := fun hm ↦ hρA ⟨by
          have h := not_le.mp (mt mem_closedBall.mpr hm.2)
          rwa [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ_pos] at h,
          by
            have h := mem_closedBall.mp hm.1
            rwa [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ_pos] at h⟩
        simp [K, Set.indicator_of_notMem hnotA]
      simp_rw [hcirc0, intervalIntegral.integral_zero, smul_zero]
  have hK_cl : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  rw [Metric.tendsto_nhds]
  intro η hη
  set C := 8 * Real.pi + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hH.continuousAt (x := z))
    (η / C) (div_pos hη hC_pos)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hδ₀_pos) (half_pos hδ₁_pos))] with ε hε
  have hε_pos : 0 < ε := hε.1
  have h2ε_δ₀ : 2 * ε < δ₀ := by linarith [(lt_min_iff.mp hε.2).1]
  have h2ε_δ₁ : 2 * ε < δ₁ := by linarith [(lt_min_iff.mp hε.2).2]
  have hcb_Ω : closedBall z (2 * ε) ⊆ Ω := (closedBall_subset_ball h2ε_δ₀).trans hδ₀Ω
  have hint1 : Integrable ((Ω \ closedBall z ε).indicator
      (fun ζ ↦ (-2 * Complex.I) * (((z - ζ) ^ 2)⁻¹ * H ζ))) := by
    rw [integrable_indicator_iff (hΩ_open.measurableSet.diff measurableSet_closedBall)]
    have hcont_on : ContinuousOn (fun ζ ↦ (-2 * Complex.I) * (((z - ζ) ^ 2)⁻¹ * H ζ))
        (closure Ω \ ball z ε) := by
      refine ContinuousOn.const_mul (ContinuousOn.mul ?_ hH.continuousOn) _
      intro w hw
      have hne : z - w ≠ 0 := by
        intro h0; exact hw.2 ((sub_eq_zero.mp h0).symm ▸ mem_ball_self hε_pos)
      exact (((continuousAt_const.sub continuousAt_id).pow 2).inv₀
        (pow_ne_zero 2 hne)).continuousWithinAt
    refine (hcont_on.integrableOn_compact (hK_cl.diff isOpen_ball)).mono_set fun w hw ↦
      ⟨subset_closure hw.1, fun hb ↦ hw.2 (ball_subset_closedBall hb)⟩
  have hint2 : Integrable (Ω.indicator (fun ζ ↦ (-2 * Complex.I) *
      (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ * H ζ))) := by
    have heq_fn : Ω.indicator (fun ζ ↦ (-2 * Complex.I) *
        (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ * H ζ)) =
      (Ω \ closedBall z ε).indicator (fun ζ ↦ (-2 * Complex.I) *
        (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ * H ζ)) := by
      ext ζ
      by_cases hζcb : ζ ∈ closedBall z ε
      · have hnot : ζ ∉ Ω \ closedBall z ε := fun h ↦ h.2 hζcb
        rw [Set.indicator_of_notMem hnot]
        by_cases hζΩ : ζ ∈ Ω
        · simp [Set.indicator_of_mem hζΩ, radialPunctureBump_one hε_pos hζcb]
        · simp [Set.indicator_of_notMem hζΩ]
      · by_cases hζΩ : ζ ∈ Ω
        · have hm : ζ ∈ Ω \ closedBall z ε := ⟨hζΩ, hζcb⟩
          rw [Set.indicator_of_mem hζΩ, Set.indicator_of_mem hm]
        · have hnot : ζ ∉ Ω \ closedBall z ε := fun h ↦ hζΩ h.1
          rw [Set.indicator_of_notMem hζΩ, Set.indicator_of_notMem hnot]
    rw [heq_fn]
    refine Integrable.mono' hint1.norm ?_ (Eventually.of_forall fun ζ ↦ ?_)
    · refine AEStronglyMeasurable.indicator ?_ (hΩ_open.measurableSet.diff measurableSet_closedBall)
      exact (measurable_const.mul (((Complex.continuous_ofReal.comp
        (continuous_const.sub (contDiff_radialPunctureBump z ε).continuous)).measurable.mul
        ((measurable_const.sub measurable_id).pow_const 2).inv).mul hH.measurable))
        |>.aestronglyMeasurable
    · by_cases hζ : ζ ∈ Ω \ closedBall z ε
      · rw [Set.indicator_of_mem hζ, norm_indicator_eq_indicator_norm, Set.indicator_of_mem hζ]
        have h1 : ‖((1 - radialPunctureBump z ε ζ : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          have h0 := Real.smoothTransition.nonneg ((4 * ε ^ 2 - ‖ζ - z‖ ^ 2) / (3 * ε ^ 2))
          have hle := Real.smoothTransition.le_one ((4 * ε ^ 2 - ‖ζ - z‖ ^ 2) / (3 * ε ^ 2))
          dsimp only [radialPunctureBump]
          constructor <;> linarith
        have hmul_eq : (-2 * Complex.I) * (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) *
              ((z - ζ) ^ 2)⁻¹ * H ζ) =
            ((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) *
              ((-2 * Complex.I) * (((z - ζ) ^ 2)⁻¹ * H ζ)) := by ring
        rw [hmul_eq, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      · simp [Set.indicator_of_notMem hζ]
  have hdiff_eq :
      (∫ ζ in Ω \ closedBall z ε, (-2 * Complex.I) * (((z - ζ) ^ 2)⁻¹ * H ζ)) -
        (∫ ζ in Ω, (-2 * Complex.I) *
          (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ * H ζ)) =
      (-2 * Complex.I) * ∫ ζ : ℂ, K ε ζ * (H ζ - H z) := by
    rw [← integral_indicator (hΩ_open.measurableSet.diff measurableSet_closedBall),
      ← integral_indicator hΩ_open.measurableSet, ← integral_sub hint1 hint2]
    have hpt_diff : (fun ζ ↦
        (Ω \ closedBall z ε).indicator
          (fun w ↦ (-2 * Complex.I) * (((z - w) ^ 2)⁻¹ * H w)) ζ -
        Ω.indicator (fun w ↦ (-2 * Complex.I) *
          (((1 - radialPunctureBump z ε w : ℝ) : ℂ) * ((z - w) ^ 2)⁻¹ * H w)) ζ) =
        fun ζ ↦ (-2 * Complex.I) * (K ε ζ * H ζ) := by
      ext ζ
      by_cases hζ_cb : ζ ∈ closedBall z ε
      · have hnot1 : ζ ∉ Ω \ closedBall z ε := fun h ↦ h.2 hζ_cb
        have hnotA : ζ ∉ A ε := fun h ↦ h.2 hζ_cb
        dsimp only [K]
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnotA]
        by_cases hζΩ : ζ ∈ Ω
        · simp [Set.indicator_of_mem hζΩ, radialPunctureBump_one hε_pos hζ_cb]
        · simp [Set.indicator_of_notMem hζΩ]
      · by_cases hζ_2cb : ζ ∈ closedBall z (2 * ε)
        · have hζΩ : ζ ∈ Ω := hcb_Ω hζ_2cb
          have hm1 : ζ ∈ Ω \ closedBall z ε := ⟨hζΩ, hζ_cb⟩
          have hmA : ζ ∈ A ε := ⟨hζ_2cb, hζ_cb⟩
          dsimp only [K]
          rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hζΩ, Set.indicator_of_mem hmA]
          push_cast; ring
        · have hnotA : ζ ∉ A ε := fun h ↦ hζ_2cb h.1
          have hrb0 : radialPunctureBump z ε ζ = 0 :=
            radialPunctureBump_zero hε_pos (le_of_lt (not_le.mp hζ_2cb))
          dsimp only [K]
          rw [Set.indicator_of_notMem hnotA]
          by_cases hζΩ : ζ ∈ Ω
          · have hm1 : ζ ∈ Ω \ closedBall z ε := ⟨hζΩ, hζ_cb⟩
            simp [Set.indicator_of_mem hm1, Set.indicator_of_mem hζΩ, hrb0]
          · have hnot1 : ζ ∉ Ω \ closedBall z ε := fun h ↦ hζΩ h.1
            simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hζΩ]
    have hint_KH : Integrable (fun ζ ↦ K ε ζ * H ζ) := by
      obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall z (2 * ε)).exists_bound_of_continuousOn
        hH.continuousOn
      refine Integrable.mono' ((hK_int hε_pos).norm.mul_const (max M₂ 0))
        ((hK_asm ε).mul hH.aestronglyMeasurable) (Eventually.of_forall fun ζ ↦ ?_)
      by_cases hζ : ζ ∈ closedBall z (2 * ε)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hM₂ ζ hζ).trans (le_max_left _ _)) (norm_nonneg _)
      · have h0 := hK_norm hε_pos ζ
        rw [Set.indicator_of_notMem hζ, norm_le_zero_iff] at h0
        simp [h0]
    rw [hpt_diff, integral_const_mul]
    congr 1
    have hzero : ∫ ζ : ℂ, K ε ζ * H z = 0 := by
      rw [integral_mul_const, hK_int_zero hε_pos, zero_mul]
    rw [← sub_zero (∫ ζ : ℂ, K ε ζ * H ζ), ← hzero,
      ← integral_sub hint_KH ((hK_int hε_pos).mul_const _)]
    congr 1; ext ζ; ring
  rw [dist_zero_right, hdiff_eq, norm_mul, show ‖-2 * Complex.I‖ = 2 by simp]
  have hint_bd : Integrable
      ((closedBall z (2 * ε)).indicator (fun _ : ℂ ↦ ε⁻¹ ^ 2 * (η / C))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hint_le : ‖∫ ζ : ℂ, K ε ζ * (H ζ - H z)‖ ≤ 4 * Real.pi * (η / C) := by
    calc ‖∫ ζ : ℂ, K ε ζ * (H ζ - H z)‖
        ≤ ∫ ζ : ℂ, (closedBall z (2 * ε)).indicator (fun _ ↦ ε⁻¹ ^ 2 * (η / C)) ζ := by
          refine norm_integral_le_of_norm_le hint_bd (Eventually.of_forall fun ζ ↦ ?_)
          by_cases hζ : ζ ∈ closedBall z (2 * ε)
          · rw [Set.indicator_of_mem hζ, norm_mul]
            have h1 := hK_norm hε_pos ζ
            rw [Set.indicator_of_mem hζ] at h1
            have h2 : ‖H ζ - H z‖ ≤ η / C := by
              rw [← dist_eq_norm]
              exact (hδ₁ ((mem_closedBall.mp hζ).trans_lt h2ε_δ₁)).le
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          · have h0 := hK_norm hε_pos ζ
            rw [Set.indicator_of_notMem hζ, norm_le_zero_iff] at h0
            simp [h0, Set.indicator_of_notMem hζ]
      _ = volume.real (closedBall z (2 * ε)) * (ε⁻¹ ^ 2 * (η / C)) := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      _ = 4 * Real.pi * (η / C) := by
          rw [measureReal_def, Complex.volume_closedBall,
            ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
            ENNReal.coe_toReal, NNReal.coe_real_pi]
          field_simp [hε_pos.ne']; ring
  calc 2 * ‖∫ ζ : ℂ, K ε ζ * (H ζ - H z)‖
      ≤ 2 * (4 * Real.pi * (η / C)) := mul_le_mul_of_nonneg_left hint_le zero_le_two
    _ = 8 * Real.pi * (η / C) := by ring
    _ < C * (η / C) := by gcongr; dsimp [C]; linarith
    _ = η := mul_div_cancel₀ η hC_pos.ne'

private lemma tendsto_pv_ibp_of_contDiff_global {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {J : ℂ → ℂ} (hJ : ContDiff ℝ 1 J) {z : ℂ} (hz : z ∉ frontier Ω) :
    Tendsto (fun ε : ℝ ↦ ∫ ζ in Ω \ closedBall z ε,
        (-2 * Complex.I) * (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * J ζ))
      (𝓝[>] 0)
      (𝓝 (k * (∫ ζ in Ω, (-2 * Complex.I) * (((z - ζ)⁻¹ * J ζ) * scatteringPhase (-k) ζ)) -
          (∫ ζ in Ω, (-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1))) +
          boundaryIntegralDBar Ω (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J ζ)))) := by
  have hK : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  have hint_pole (f : ℂ → ℂ) (hf : Continuous f) :
      IntegrableOn (fun ζ ↦ (-2 * Complex.I) * ((z - ζ)⁻¹ * f ζ)) Ω volume := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    have hloc : IntegrableOn (fun ζ : ℂ ↦ (z - ζ)⁻¹) (closure Ω) volume :=
      (Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact hK
    have hm : AEStronglyMeasurable (fun ζ ↦ (-2 * Complex.I) * ((z - ζ)⁻¹ * f ζ))
        (volume.restrict Ω) :=
      (measurable_const.mul ((measurable_const.sub measurable_id).inv.mul hf.measurable))
        |>.aestronglyMeasurable
    refine Integrable.mono' ((hloc.mono_set subset_closure).norm.const_mul (2 * max M 0)) hm ?_
    filter_upwards [ae_restrict_mem hΩ_lip.isOpen.measurableSet] with ζ hζ
    calc ‖(-2 * Complex.I) * ((z - ζ)⁻¹ * f ζ)‖
        = 2 * (‖(z - ζ)⁻¹‖ * ‖f ζ‖) := by simp
      _ ≤ 2 * (‖(z - ζ)⁻¹‖ * max M 0) := by
          gcongr; exact (hM ζ (subset_closure hζ)).trans (le_max_left _ _)
      _ = 2 * max M 0 * ‖(z - ζ)⁻¹‖ := by ring
  have hdJ_cont : Continuous (fun ζ ↦ TauCeti.wirtingerDeriv J ζ 1) := by
    simp only [TauCeti.wirtingerDeriv_apply]
    have hdf := hJ.continuous_fderiv one_ne_zero
    fun_prop
  let F_reg (ε : ℝ) (ζ : ℂ) : ℂ := ((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * (z - ζ)⁻¹ * J ζ
  have hF_reg_cd {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (F_reg ε) := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ ∈ ball z ε
    · have hev0 : F_reg ε =ᶠ[𝓝 ζ] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
        simp [F_reg, radialPunctureBump_one hε (ball_subset_closedBall hw)]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
    · have hne : z - ζ ≠ 0 := fun h0 ↦ hζ ((sub_eq_zero.mp h0).symm ▸ mem_ball_self hε)
      have h1 : ContDiffAt ℝ 1 (fun w : ℂ ↦ ((1 - radialPunctureBump z ε w : ℝ) : ℂ)) ζ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp ζ
          (contDiffAt_const.sub ((contDiff_radialPunctureBump z ε).of_le (by simp)).contDiffAt)
      have h2 : ContDiffAt ℝ 1 (fun w : ℂ ↦ (z - w)⁻¹) ζ :=
        (((contDiffAt_const (𝕜 := ℂ) (c := z)).sub contDiffAt_id).inv hne).restrict_scalars ℝ
      exact (h1.mul h2).mul hJ.contDiffAt
  have htendsto_one_sub_bump {g : ℂ → ℂ} (hg : IntegrableOn g Ω volume) :
      Tendsto (fun ε : ℝ ↦ ∫ ζ in Ω, ((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * g ζ)
        (𝓝[>] 0) (𝓝 (∫ ζ in Ω, g ζ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ ↦ ‖g ζ‖) ?_ ?_ hg.norm ?_
    · refine Eventually.of_forall fun ε ↦ ?_
      exact ((Complex.continuous_ofReal.comp
        (continuous_const.sub (contDiff_radialPunctureBump z ε).continuous)).aestronglyMeasurable
        |>.mul hg.aestronglyMeasurable)
    · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun ζ ↦ ?_
      have hle : ‖((1 - radialPunctureBump z ε ζ : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        have h0 := Real.smoothTransition.nonneg ((4 * ε ^ 2 - ‖ζ - z‖ ^ 2) / (3 * ε ^ 2))
        have h1 := Real.smoothTransition.le_one ((4 * ε ^ 2 - ‖ζ - z‖ ^ 2) / (3 * ε ^ 2))
        dsimp only [radialPunctureBump]; constructor <;> linarith
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    · have hz_null : ∀ᵐ ζ : ℂ ∂volume.restrict Ω, ζ ≠ z :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [hz_null] with ζ hζ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr hζ))] with ε hε
      have h0 : radialPunctureBump z ε ζ = 0 :=
        radialPunctureBump_zero hε.1 (by linarith [hε.2])
      simp [h0]
  by_cases hzΩ : z ∈ Ω
  · obtain ⟨δ₀, hδ₀_pos, hδ₀Ω⟩ := Metric.isOpen_iff.mp hΩ_lip.isOpen z hzΩ
    have hev_ibp : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (∫ ζ in Ω, (-2 * Complex.I) *
          (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ *
            (scatteringPhase (-k) ζ * J ζ))) =
        k * (∫ ζ in Ω, ((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) *
            ((-2 * Complex.I) * (((z - ζ)⁻¹ * J ζ) * scatteringPhase (-k) ζ))) -
        (∫ ζ in Ω, ((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) *
            ((-2 * Complex.I) *
              (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1)))) +
        boundaryIntegralDBar Ω (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J ζ)) +
        ∫ ζ in Ω, (-2 * Complex.I) *
          ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv (fun w ↦ (radialPunctureBump z ε w : ℂ)) ζ 1 *
            (scatteringPhase (-k) ζ * J ζ)) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀_pos)] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hcb_Ω : closedBall z (2 * ε) ⊆ Ω :=
        (closedBall_subset_ball (by linarith [hε.2])).trans hδ₀Ω
      have hibp := complex_stokes_oscillatory_ibp hΩ_bdd hΩ_lip hk (hF_reg_cd hε_pos)
      simp_rw [← scatteringPhase_neg k] at hibp
      have hbdy : boundaryIntegralDBar Ω (fun ζ ↦ scatteringPhase (-k) ζ * F_reg ε ζ) =
          boundaryIntegralDBar Ω (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J ζ)) := by
        rw [boundaryIntegralDBar_def, boundaryIntegralDBar_def]
        refine setIntegral_congr_fun isClosed_frontier.measurableSet fun ζ hζ ↦ ?_
        have hge : 2 * ε ≤ dist ζ z := by
          by_contra! hlt
          have hin : ζ ∈ Ω := hcb_Ω (mem_closedBall.mpr hlt.le)
          rw [frontier, hΩ_lip.isOpen.interior_eq] at hζ
          exact hζ.2 hin
        simp [F_reg, radialPunctureBump_zero hε_pos hge, mul_assoc]
      have hpt_dF : ∀ ζ : ℂ,
          (-2 * Complex.I) * (scatteringPhase (-k) ζ * TauCeti.wirtingerDeriv (F_reg ε) ζ 1) =
          (-2 * Complex.I) * (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ *
            (scatteringPhase (-k) ζ * J ζ)) +
          ((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1))) -
          (-2 * Complex.I) * ((z - ζ)⁻¹ *
            TauCeti.wirtingerDeriv (fun w ↦ (radialPunctureBump z ε w : ℂ)) ζ 1 *
            (scatteringPhase (-k) ζ * J ζ)) := fun ζ ↦ by
        by_cases hζ : ζ ∈ ball z ε
        · have hev0 : F_reg ε =ᶠ[𝓝 ζ] 0 := by
            filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
            simp [F_reg, radialPunctureBump_one hε_pos (ball_subset_closedBall hw)]
          have hev1 : (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) =ᶠ[𝓝 ζ] 1 := by
            filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
            simp [radialPunctureBump_one hε_pos (ball_subset_closedBall hw)]
          simp [hev0.wirtingerDeriv_eq, hev1.wirtingerDeriv_eq,
            radialPunctureBump_one hε_pos (ball_subset_closedBall hζ)]
        · have hne : ζ ≠ z := fun heq ↦ hζ (heq ▸ mem_ball_self hε_pos)
          have hd_bump : DifferentiableAt ℝ
              (fun w : ℂ ↦ ((1 - radialPunctureBump z ε w : ℝ) : ℂ)) ζ :=
            (Complex.ofRealCLM.contDiff.comp
              (contDiff_const.sub (contDiff_radialPunctureBump z ε))).differentiable
              (by simp) ζ
          have hd_inv : DifferentiableAt ℝ (fun w : ℂ ↦ (z - w)⁻¹) ζ :=
            (((hasDerivAt_id ζ).const_sub z).inv
              (sub_ne_zero.mpr hne.symm)).differentiableAt.restrictScalars ℝ
          have hd_J : DifferentiableAt ℝ J ζ := hJ.differentiable one_ne_zero ζ
          have hd1 := TauCeti.wirtingerDeriv_smul_apply (hd_bump.mul hd_inv) hd_J 1
          have hd2 := TauCeti.wirtingerDeriv_smul_apply hd_bump hd_inv 1
          have hd_sub_one : TauCeti.wirtingerDeriv
              (fun w : ℂ ↦ ((1 - radialPunctureBump z ε w : ℝ) : ℂ)) ζ 1 =
              -TauCeti.wirtingerDeriv (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) ζ 1 := by
            have heq : (fun w : ℂ ↦ ((1 - radialPunctureBump z ε w : ℝ) : ℂ)) =
                (fun _ ↦ (1 : ℂ)) - fun w ↦ (radialPunctureBump z ε w : ℂ) := by
              ext w; simp
            have hdiff_r : DifferentiableAt ℝ (fun w : ℂ ↦ (radialPunctureBump z ε w : ℂ)) ζ :=
              (Complex.ofRealCLM.contDiff.comp (contDiff_radialPunctureBump z ε)).differentiable
                (by simp) ζ
            rw [heq, TauCeti.wirtingerDeriv_sub (differentiableAt_const _) hdiff_r]
            simp
          simp only [smul_eq_mul, Pi.mul_apply] at hd1 hd2
          have hF_eta : F_reg ε =
              fun y ↦ (((1 - radialPunctureBump z ε y : ℝ) : ℂ) * (z - y)⁻¹) * J y := rfl
          have hprod_eta : ((fun w : ℂ ↦ ((1 - radialPunctureBump z ε w : ℝ) : ℂ)) *
              fun w : ℂ ↦ (z - w)⁻¹) =
              fun y ↦ ((1 - radialPunctureBump z ε y : ℝ) : ℂ) * (z - y)⁻¹ := rfl
          rw [hF_eta, hd1, hprod_eta, hd2, hd_sub_one, wirtingerDeriv_sub_inv_right hne]
          ring
      have hint_p1 : IntegrableOn (fun ζ ↦ (-2 * Complex.I) *
          (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ *
            (scatteringPhase (-k) ζ * J ζ))) Ω volume := by
        have hcont : Continuous (fun ζ ↦ (-2 * Complex.I) *
            (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ *
              (scatteringPhase (-k) ζ * J ζ))) := by
          rw [continuous_iff_continuousAt]; intro ζ
          by_cases hζ : ζ ∈ ball z ε
          · refine continuousAt_const (y := (0 : ℂ)) |>.congr
              (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hζ) fun w hw ↦ ?_)
            simp [radialPunctureBump_one hε_pos (ball_subset_closedBall hw)]
          · have hne : z - ζ ≠ 0 := fun h0 ↦ hζ ((sub_eq_zero.mp h0).symm ▸ mem_ball_self hε_pos)
            have hc_b : Continuous (fun w : ℂ ↦ ((1 - radialPunctureBump z ε w : ℝ) : ℂ)) :=
              Complex.continuous_ofReal.comp
                (continuous_const.sub (contDiff_radialPunctureBump z ε).continuous)
            have hc_inv : ContinuousAt (fun w : ℂ ↦ ((z - w) ^ 2)⁻¹) ζ :=
              ((continuousAt_const.sub continuousAt_id).pow 2).inv₀ (pow_ne_zero 2 hne)
            have hc_SJ : Continuous (fun w : ℂ ↦ scatteringPhase (-k) w * J w) :=
              (contDiff_scatteringPhase (-k) (n := 0)).continuous.mul hJ.continuous
            exact continuousAt_const.mul ((hc_b.continuousAt.mul hc_inv).mul hc_SJ.continuousAt)
        exact (hcont.continuousOn.integrableOn_compact hK).mono_set subset_closure
      have hint_p2 : IntegrableOn (fun ζ ↦ ((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) *
          ((-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1)))) Ω volume := by
        have hbase : IntegrableOn (fun ζ ↦ (-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1))) Ω volume := by
          have heq : (fun ζ ↦ (-2 * Complex.I) *
              (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1))) =
              fun ζ ↦ (-2 * Complex.I) *
                ((z - ζ)⁻¹ * (scatteringPhase (-k) ζ * TauCeti.wirtingerDeriv J ζ 1)) := by
            ext ζ; ring
          rw [heq]
          exact hint_pole _ ((contDiff_scatteringPhase (-k) (n := 0)).continuous.mul hdJ_cont)
        have hc_b : Continuous (fun w : ℂ ↦ ((1 - radialPunctureBump z ε w : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (continuous_const.sub (contDiff_radialPunctureBump z ε).continuous)
        obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn hc_b.continuousOn
        refine Integrable.mono' (hbase.norm.const_mul (max Mb 0))
          (hc_b.aestronglyMeasurable.mul hbase.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hΩ_lip.isOpen.measurableSet] with ζ hζ
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((hMb ζ (subset_closure hζ)).trans (le_max_left _ _)) (norm_nonneg _)
      have hint_p3 : IntegrableOn (fun ζ ↦ (-2 * Complex.I) *
          ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv (fun w ↦ (radialPunctureBump z ε w : ℂ)) ζ 1 *
            (scatteringPhase (-k) ζ * J ζ))) Ω volume := by
        have hcont : Continuous (fun ζ ↦ (-2 * Complex.I) *
            ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv (fun w ↦ (radialPunctureBump z ε w : ℂ)) ζ 1 *
              (scatteringPhase (-k) ζ * J ζ))) :=
          continuous_const.mul
            ((continuous_sub_inv_mul_wirtingerDeriv_radialPunctureBump z hε_pos).mul
              ((contDiff_scatteringPhase (-k) (n := 0)).continuous.mul hJ.continuous))
        exact (hcont.continuousOn.integrableOn_compact hK).mono_set subset_closure
      have hint_p12 : IntegrableOn (fun ζ ↦
          (-2 * Complex.I) * (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ *
            (scatteringPhase (-k) ζ * J ζ)) +
          ((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1)))) Ω volume :=
        hint_p1.add hint_p2
      simp_rw [hpt_dF] at hibp
      rw [integral_sub hint_p12 hint_p3, integral_add hint_p1 hint_p2, hbdy] at hibp
      have hlhs_eq : (∫ ζ in Ω, (-2 * Complex.I) * (F_reg ε ζ * scatteringPhase (-k) ζ)) =
          ∫ ζ in Ω, ((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) *
            ((-2 * Complex.I) * (((z - ζ)⁻¹ * J ζ) * scatteringPhase (-k) ζ)) := by
        refine setIntegral_congr_fun hΩ_lip.isOpen.measurableSet fun ζ _ ↦ ?_
        dsimp [F_reg]; ring
      rw [hlhs_eq] at hibp
      have hmul := congrArg (k * ·) hibp
      rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul] at hmul
      linear_combination -hmul
    have hlim_smooth : Tendsto (fun ε : ℝ ↦
        ∫ ζ in Ω, (-2 * Complex.I) *
          (((1 - radialPunctureBump z ε ζ : ℝ) : ℂ) * ((z - ζ) ^ 2)⁻¹ *
            (scatteringPhase (-k) ζ * J ζ)))
        (𝓝[>] 0)
        (𝓝 (k * (∫ ζ in Ω, (-2 * Complex.I) * (((z - ζ)⁻¹ * J ζ) * scatteringPhase (-k) ζ)) -
          (∫ ζ in Ω, (-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1))) +
          boundaryIntegralDBar Ω (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J ζ)))) := by
      have ht1 : IntegrableOn
          (fun ζ ↦ (-2 * Complex.I) * (((z - ζ)⁻¹ * J ζ) * scatteringPhase (-k) ζ)) Ω volume := by
        have heq : (fun ζ ↦ (-2 * Complex.I) * (((z - ζ)⁻¹ * J ζ) * scatteringPhase (-k) ζ)) =
            fun ζ ↦ (-2 * Complex.I) * ((z - ζ)⁻¹ * (J ζ * scatteringPhase (-k) ζ)) := by
          ext ζ; ring
        rw [heq]
        exact hint_pole _ (hJ.continuous.mul (contDiff_scatteringPhase (-k) (n := 0)).continuous)
      have ht2 : IntegrableOn (fun ζ ↦ (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1))) Ω volume := by
        have heq : (fun ζ ↦ (-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1))) =
            fun ζ ↦ (-2 * Complex.I) *
              ((z - ζ)⁻¹ * (scatteringPhase (-k) ζ * TauCeti.wirtingerDeriv J ζ 1)) := by
          ext ζ; ring
        rw [heq]
        exact hint_pole _ ((contDiff_scatteringPhase (-k) (n := 0)).continuous.mul hdJ_cont)
      have hl1 := (htendsto_one_sub_bump ht1).const_mul k
      have hl2 := htendsto_one_sub_bump ht2
      have hl4 := tendsto_integral_wirtingerDeriv_radialPunctureBump_mul
        (H := fun ζ ↦ scatteringPhase (-k) ζ * J ζ) hΩ_lip.isOpen
        ((contDiff_scatteringPhase (-k) (n := 0)).continuous.mul hJ.continuous) hzΩ
      have hcomb := ((hl1.sub hl2).add
        (tendsto_const_nhds (x := boundaryIntegralDBar Ω
          (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J ζ))))).add hl4
      rw [add_zero] at hcomb
      exact hcomb.congr' (hev_ibp.mono fun _ h ↦ h.symm)
    have hdiff := tendsto_annulus_bump_inv_sq_mul
      (H := fun ζ ↦ scatteringPhase (-k) ζ * J ζ) hΩ_bdd hΩ_lip.isOpen
      ((contDiff_scatteringPhase (-k) (n := 0)).continuous.mul hJ.continuous) hzΩ
    have hsum := hdiff.add hlim_smooth
    rw [zero_add] at hsum
    refine hsum.congr (fun ε ↦ ?_)
    rw [sub_add_cancel]
    refine setIntegral_congr_fun (hΩ_lip.isOpen.measurableSet.diff measurableSet_closedBall)
      fun ζ _ ↦ ?_
    ring
  · -- Exterior case: `z ∉ closure Ω`!
    have hz_ncl : z ∉ closure Ω := by
      rw [closure_eq_self_union_frontier]; exact fun h ↦ h.elim hzΩ hz
    obtain ⟨δ₀, hδ₀_pos, hδ₀_compl⟩ :=
      Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hz_ncl
    have hcl_ge : ∀ w ∈ closure Ω, δ₀ ≤ dist w z := fun w hw ↦ by
      by_contra! hlt; exact hδ₀_compl (by rwa [mem_ball]) hw
    let ε₀ : ℝ := δ₀ / 3
    have hε₀_pos : 0 < ε₀ := by positivity
    have hibp := complex_stokes_oscillatory_ibp hΩ_bdd hΩ_lip hk (hF_reg_cd hε₀_pos)
    simp_rw [← scatteringPhase_neg k] at hibp
    have hF_eq_cl : ∀ w ∈ closure Ω, F_reg ε₀ w = (z - w)⁻¹ * J w := fun w hw ↦ by
      have hge : 2 * ε₀ ≤ dist w z := by dsimp [ε₀]; linarith [hcl_ge w hw]
      simp [F_reg, radialPunctureBump_zero hε₀_pos hge]
    have hlhs : (∫ ζ in Ω, (-2 * Complex.I) * (F_reg ε₀ ζ * scatteringPhase (-k) ζ)) =
        ∫ ζ in Ω, (-2 * Complex.I) * (((z - ζ)⁻¹ * J ζ) * scatteringPhase (-k) ζ) :=
      setIntegral_congr_fun hΩ_lip.isOpen.measurableSet fun ζ hζ ↦ by
        rw [hF_eq_cl ζ (subset_closure hζ)]
    have hbdy : boundaryIntegralDBar Ω (fun ζ ↦ scatteringPhase (-k) ζ * F_reg ε₀ ζ) =
        boundaryIntegralDBar Ω (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J ζ)) := by
      rw [boundaryIntegralDBar_def, boundaryIntegralDBar_def]
      exact setIntegral_congr_fun isClosed_frontier.measurableSet fun ζ hζ ↦ by
        rw [hF_eq_cl ζ (frontier_subset_closure hζ)]
    have hdF : (∫ ζ in Ω, (-2 * Complex.I) *
        (scatteringPhase (-k) ζ * TauCeti.wirtingerDeriv (F_reg ε₀) ζ 1)) =
        (∫ ζ in Ω, (-2 * Complex.I) * (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * J ζ)) +
        ∫ ζ in Ω, (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1)) := by
      have hpt : ∀ ζ ∈ Ω, (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * TauCeti.wirtingerDeriv (F_reg ε₀) ζ 1) =
          (-2 * Complex.I) * (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * J ζ) +
          (-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1)) := by
        intro ζ hζ
        have hev : F_reg ε₀ =ᶠ[𝓝 ζ] fun w ↦ (z - w)⁻¹ * J w := by
          filter_upwards [hΩ_lip.isOpen.mem_nhds hζ] with w hw
          exact hF_eq_cl w (subset_closure hw)
        have hne : ζ ≠ z := fun heq ↦ by
          subst heq; linarith [hcl_ge ζ (subset_closure hζ), dist_self ζ]
        have hd_inv : DifferentiableAt ℝ (fun w : ℂ ↦ (z - w)⁻¹) ζ :=
          (((hasDerivAt_id ζ).const_sub z).inv
            (sub_ne_zero.mpr hne.symm)).differentiableAt.restrictScalars ℝ
        have hd_prod := TauCeti.wirtingerDeriv_smul_apply hd_inv
          (hJ.differentiable one_ne_zero ζ) 1
        simp only [smul_eq_mul] at hd_prod
        rw [hev.wirtingerDeriv_eq, hd_prod, wirtingerDeriv_sub_inv_right hne]; ring
      have hi1 : IntegrableOn
          (fun ζ ↦ (-2 * Complex.I) * (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * J ζ))
          Ω volume := by
        have hc : ContinuousOn
            (fun ζ ↦ (-2 * Complex.I) * (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * J ζ))
            (closure Ω) := by
          refine ContinuousOn.const_mul (ContinuousOn.mul (ContinuousOn.mul
            (contDiff_scatteringPhase (-k) (n := 0)).continuous.continuousOn ?_)
            hJ.continuous.continuousOn) _
          intro w hw
          have hne : z - w ≠ 0 := fun h0 ↦ by
            have hwz := (sub_eq_zero.mp h0).symm
            subst hwz; linarith [hcl_ge w hw, dist_self w]
          exact (((continuousAt_const.sub continuousAt_id).pow 2).inv₀
            (pow_ne_zero 2 hne)).continuousWithinAt
        exact (hc.integrableOn_compact hK).mono_set subset_closure
      have hi2 : IntegrableOn (fun ζ ↦ (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1))) Ω volume := by
        have heq : (fun ζ ↦ (-2 * Complex.I) *
            (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1))) =
            fun ζ ↦ (-2 * Complex.I) *
              ((z - ζ)⁻¹ * (scatteringPhase (-k) ζ * TauCeti.wirtingerDeriv J ζ 1)) := by
          ext ζ; ring
        rw [heq]
        exact hint_pole _ ((contDiff_scatteringPhase (-k) (n := 0)).continuous.mul hdJ_cont)
      rw [setIntegral_congr_fun hΩ_lip.isOpen.measurableSet hpt, integral_add hi1 hi2]
    rw [hlhs, hdF, hbdy] at hibp
    have hmul := congrArg (k * ·) hibp
    rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul] at hmul
    have hval : (∫ ζ in Ω, (-2 * Complex.I) * (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * J ζ)) =
        k * (∫ ζ in Ω, (-2 * Complex.I) * (((z - ζ)⁻¹ * J ζ) * scatteringPhase (-k) ζ)) -
        (∫ ζ in Ω, (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv J ζ 1))) +
        boundaryIntegralDBar Ω (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J ζ)) := by
      linear_combination -hmul
    rw [← hval]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
    have hsdiff : Ω \ closedBall z ε = Ω := by
      ext w; simp only [Set.mem_sdiff, mem_closedBall, and_iff_left_iff_imp]
      intro hwΩ hwcb; linarith [hcl_ge w (subset_closure hwΩ), hε.2]
    rw [hsdiff]

theorem tendsto_pv_ibp_of_smooth_source {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {v : ℂ → ℂ} (hvc : HasCompactSupport v) (hv : ContDiff ℝ 1 v)
    {z : ℂ} (hz : z ∉ frontier Ω) :
    Tendsto (fun ε : ℝ ↦ ∫ ζ in Ω \ closedBall z ε,
        (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * ((z - ζ) ^ 2)⁻¹ * innerConjCauchy k v ζ))
      (𝓝[>] 0)
      (𝓝 (k * (∫ ζ in Ω, (-2 * Complex.I) *
            (((z - ζ)⁻¹ * innerConjCauchy k v ζ) * scatteringPhase (-k) ζ)) -
          (Real.pi : ℂ) * (∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * v ζ)) +
          boundaryIntegralDBar Ω
            (fun ζ ↦ scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * innerConjCauchy k v ζ)))) := by
  have h1 := tendsto_pv_ibp_of_contDiff_global hΩ_bdd hΩ_lip hk
    (contDiff_innerConjCauchy k hvc hv) hz
  have hphase_cancel : ∀ ζ, scatteringPhase (-k) ζ * scatteringPhase k ζ = 1 := fun ζ ↦ by
    rw [scatteringPhase_neg, scatteringPhase_def, ← Complex.exp_add]
    have h0 : (-k * ζ + starRingEnd ℂ k * starRingEnd ℂ ζ) +
        (k * ζ - starRingEnd ℂ k * starRingEnd ℂ ζ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hd_eq : (∫ ζ in Ω, (-2 * Complex.I) *
      (scatteringPhase (-k) ζ *
        ((z - ζ)⁻¹ * TauCeti.wirtingerDeriv (innerConjCauchy k v) ζ 1))) =
      (Real.pi : ℂ) * ∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * v ζ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ_lip.isOpen.measurableSet fun ζ _ ↦ ?_
    rw [wirtingerDeriv_innerConjCauchy k hvc hv ζ]
    calc (-2 * Complex.I) *
          (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * ((Real.pi : ℂ) * scatteringPhase k ζ * v ζ)))
        = ((Real.pi : ℂ) * ((-2 * Complex.I) * ((z - ζ)⁻¹ * v ζ))) *
            (scatteringPhase (-k) ζ * scatteringPhase k ζ) := by ring
      _ = (Real.pi : ℂ) * ((-2 * Complex.I) * ((z - ζ)⁻¹ * v ζ)) := by
          rw [hphase_cancel ζ, mul_one]
  rwa [hd_eq] at h1

/-- When `v` is integrable and vanishes on `ball z δ` (`0 < δ`), `innerConjCauchy k v` is Lipschitz
around `z` on `closedBall z (δ / 2)` with constant `(δ / 2)⁻¹ ^ 2 * ∫ w, ‖v w‖`. -/
theorem norm_innerConjCauchy_sub_le_of_disjoint (k : ℂ) {v : ℂ → ℂ} (hv : Integrable v)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hsupp : ∀ w ∈ ball z δ, v w = 0)
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ closedBall z (δ / 2)) (hζ₂ : ζ₂ ∈ closedBall z (δ / 2)) :
    ‖innerConjCauchy k v ζ₁ - innerConjCauchy k v ζ₂‖ ≤
      (δ / 2)⁻¹ ^ 2 * ‖ζ₁ - ζ₂‖ * ∫ w, ‖v w‖ := by
  have hdist {ζ w : ℂ} (hζ : ζ ∈ closedBall z (δ / 2)) (hw : w ∉ ball z δ) :
      δ / 2 ≤ ‖ζ - w‖ := by
    have h1 : δ ≤ dist w z := not_lt.mp (mt mem_ball.mpr hw)
    have h2 : dist ζ z ≤ δ / 2 := mem_closedBall.mp hζ
    have htr := dist_triangle w ζ z
    have hcomm : dist w ζ = ‖ζ - w‖ := by rw [dist_comm, dist_eq_norm]
    linarith
  have hint_pt {ζ : ℂ} (hζ : ζ ∈ closedBall z (δ / 2)) :
      Integrable (fun w ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w) := by
    have hm : AEStronglyMeasurable
        (fun w ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w) volume :=
      (((continuous_const.sub Complex.continuous_conj).measurable.inv.mul
        (contDiff_scatteringPhase k (n := 0)).continuous.measurable).aestronglyMeasurable)
        |>.mul hv.aestronglyMeasurable
    refine Integrable.mono' (hv.norm.const_mul (δ / 2)⁻¹) hm (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ ball z δ
    · simp [hsupp w hw]
    · rw [norm_mul, norm_mul, norm_scatteringPhase, mul_one, norm_inv, ← map_sub,
        Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (hdist hζ hw)) (norm_nonneg _)
  rw [innerConjCauchy_def, innerConjCauchy_def, ← integral_sub (hint_pt hζ₁) (hint_pt hζ₂)]
  calc ‖∫ w, ((starRingEnd ℂ ζ₁ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w -
            (starRingEnd ℂ ζ₂ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w)‖
      ≤ ∫ w, (δ / 2)⁻¹ ^ 2 * ‖ζ₁ - ζ₂‖ * ‖v w‖ := by
        refine norm_integral_le_of_norm_le (hv.norm.const_mul _) (Eventually.of_forall fun w ↦ ?_)
        by_cases hw : w ∈ ball z δ
        · simp [hsupp w hw]
        · have h1 := hdist hζ₁ hw
          have h2 := hdist hζ₂ hw
          have hne1 : starRingEnd ℂ ζ₁ - starRingEnd ℂ w ≠ 0 := by
            rw [← map_sub]; exact (map_ne_zero (starRingEnd ℂ)).mpr
              (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h1))
          have hne2 : starRingEnd ℂ ζ₂ - starRingEnd ℂ w ≠ 0 := by
            rw [← map_sub]; exact (map_ne_zero (starRingEnd ℂ)).mpr
              (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h2))
          have halg : (starRingEnd ℂ ζ₁ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w -
              (starRingEnd ℂ ζ₂ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w =
              -(starRingEnd ℂ (ζ₁ - ζ₂)) *
                ((starRingEnd ℂ (ζ₁ - w))⁻¹ * (starRingEnd ℂ (ζ₂ - w))⁻¹) *
                scatteringPhase k w * v w := by
            rw [map_sub, map_sub, map_sub]
            field_simp [hne1, hne2]
            ring
          rw [halg]
          simp only [norm_mul, norm_neg, Complex.norm_conj, norm_inv, norm_scatteringPhase,
            mul_one]
          have hinv_prod : ‖ζ₁ - w‖⁻¹ * ‖ζ₂ - w‖⁻¹ ≤ (δ / 2)⁻¹ ^ 2 := by
            rw [sq]
            exact mul_le_mul (inv_anti₀ (by positivity) h1) (inv_anti₀ (by positivity) h2)
              (by positivity) (by positivity)
          calc ‖ζ₁ - ζ₂‖ * (‖ζ₁ - w‖⁻¹ * ‖ζ₂ - w‖⁻¹) * ‖v w‖
              ≤ ‖ζ₁ - ζ₂‖ * (δ / 2)⁻¹ ^ 2 * ‖v w‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hinv_prod (norm_nonneg _)) (norm_nonneg _)
            _ = (δ / 2)⁻¹ ^ 2 * ‖ζ₁ - ζ₂‖ * ‖v w‖ := by ring
    _ = (δ / 2)⁻¹ ^ 2 * ‖ζ₁ - ζ₂‖ * ∫ w, ‖v w‖ := integral_const_mul _ _

/-- Uniform annular singular-integral bound on `closedBall z r \ closedBall z ε` for any function
`Φ` satisfying `‖Φ ζ - Φ z‖ ≤ L * ‖ζ - z‖` on `closedBall z r`: the integral of
`((z - ζ)^2)⁻¹ * Φ ζ` is bounded by `2 * π * r * L` uniformly for all `0 < ε ≤ r` because
`∫_{annulus} ((z - ζ)^2)⁻¹ = 0`. -/
theorem norm_setIntegral_annulus_inv_sq_le {z : ℂ} {ε r L : ℝ} (hε : 0 < ε) (hεr : ε ≤ r)
    (hL : 0 ≤ L) {Φ : ℂ → ℂ} (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_lip : ∀ ζ ∈ closedBall z r, ‖Φ ζ - Φ z‖ ≤ L * ‖ζ - z‖) :
    ‖∫ ζ in closedBall z r \ closedBall z ε, ((z - ζ) ^ 2)⁻¹ * Φ ζ‖ ≤
      2 * Real.pi * r * L := by
  let S : Set ℂ := closedBall z r \ closedBall z ε
  have hS_meas : MeasurableSet S := measurableSet_closedBall.diff measurableSet_closedBall
  have hzero_inv_sq : ∫ ζ in S, ((z - ζ) ^ 2)⁻¹ = 0 := by
    let f : ℂ → ℂ := S.indicator (fun ζ ↦ ((z - ζ) ^ 2)⁻¹)
    have hf_int : Integrable f := by
      rw [integrable_indicator_iff hS_meas]
      refine Measure.integrableOn_of_bounded
        ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
        (((measurable_const.sub measurable_id).pow_const 2).inv.aestronglyMeasurable)
        (M := ε⁻¹ ^ 2) ?_
      filter_upwards [ae_restrict_mem hS_meas] with ζ hζ
      have hgt : ε < ‖z - ζ‖ := by
        have h := not_le.mp (mt mem_closedBall.mpr hζ.2)
        rwa [dist_eq_norm, norm_sub_rev] at h
      rw [norm_inv, norm_pow, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hε hgt.le) 2
    rw [← integral_indicator hS_meas, hf_int.integral_eq_integral_circleMap z]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ ↦ ?_
    have hρ_pos : 0 < ρ := hρ
    by_cases hρS : ε < ρ ∧ ρ ≤ r
    · have hcirc : ∀ θ : ℝ, f (circleMap z ρ θ) =
          ((ρ ^ 2)⁻¹ : ℂ) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I) := fun θ ↦ by
        have hm : circleMap z ρ θ ∈ S := ⟨by
          rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
            abs_of_pos hρ_pos]; exact hρS.2,
          by
            rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
              abs_of_pos hρ_pos, not_le]; exact hρS.1⟩
        dsimp only [f]; rw [Set.indicator_of_mem hm]
        have hsub : z - circleMap z ρ θ = -((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          simp [circleMap]
        have hexp_inv : (Complex.exp ((θ : ℂ) * Complex.I) ^ 2)⁻¹ =
            Complex.exp ((-2 : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
        rw [hsub, neg_sq, mul_pow, mul_inv, hexp_inv]
      simp_rw [hcirc, intervalIntegral.integral_const_mul, integral_exp_neg_two_mul_I_local,
        mul_zero, smul_zero]
    · have hcirc0 : ∀ θ : ℝ, f (circleMap z ρ θ) = 0 := fun θ ↦ by
        have hnot : circleMap z ρ θ ∉ S := fun hm ↦ hρS ⟨by
          have h := not_le.mp (mt mem_closedBall.mpr hm.2)
          rwa [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ_pos] at h,
          by
            have h := mem_closedBall.mp hm.1
            rwa [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ_pos] at h⟩
        simp [f, Set.indicator_of_notMem hnot]
      simp_rw [hcirc0, intervalIntegral.integral_zero, smul_zero]
  have hint_inv_sq : IntegrableOn (fun ζ ↦ ((z - ζ) ^ 2)⁻¹) S volume := by
    refine Measure.integrableOn_of_bounded
      ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
      (((measurable_const.sub measurable_id).pow_const 2).inv.aestronglyMeasurable)
      (M := ε⁻¹ ^ 2) ?_
    filter_upwards [ae_restrict_mem hS_meas] with ζ hζ
    have hgt : ε < ‖z - ζ‖ := by
      have h := not_le.mp (mt mem_closedBall.mpr hζ.2)
      rwa [dist_eq_norm, norm_sub_rev] at h
    rw [norm_inv, norm_pow, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hε hgt.le) 2
  have hint_diff : IntegrableOn (fun ζ ↦ ((z - ζ) ^ 2)⁻¹ * (Φ ζ - Φ z)) S volume := by
    refine Measure.integrableOn_of_bounded
      ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
      (AEStronglyMeasurable.mul
        (((measurable_const.sub measurable_id).pow_const 2).inv.aestronglyMeasurable)
        (hΦ_meas.sub aestronglyMeasurable_const))
      (M := L * ε⁻¹) ?_
    filter_upwards [ae_restrict_mem hS_meas] with ζ hζ
    have hgt : ε < ‖z - ζ‖ := by
      have h := not_le.mp (mt mem_closedBall.mpr hζ.2)
      rwa [dist_eq_norm, norm_sub_rev] at h
    have hne : ‖z - ζ‖ ≠ 0 := (hε.trans hgt).ne'
    calc ‖((z - ζ) ^ 2)⁻¹ * (Φ ζ - Φ z)‖
        = (‖z - ζ‖ ^ 2)⁻¹ * ‖Φ ζ - Φ z‖ := by simp
      _ ≤ (‖z - ζ‖ ^ 2)⁻¹ * (L * ‖ζ - z‖) :=
          mul_le_mul_of_nonneg_left (hΦ_lip ζ hζ.1) (by positivity)
      _ = L * ‖z - ζ‖⁻¹ := by rw [norm_sub_rev ζ z]; field_simp [hne]
      _ ≤ L * ε⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hε hgt.le) hL
  have hint_Φ : IntegrableOn (fun ζ ↦ ((z - ζ) ^ 2)⁻¹ * Φ ζ) S volume := by
    have heq : (fun ζ ↦ ((z - ζ) ^ 2)⁻¹ * Φ ζ) =
        fun ζ ↦ ((z - ζ) ^ 2)⁻¹ * (Φ ζ - Φ z) + ((z - ζ) ^ 2)⁻¹ * Φ z := by ext ζ; ring
    rw [heq]
    exact hint_diff.add (hint_inv_sq.mul_const (Φ z))
  have heq_sub : (∫ ζ in S, ((z - ζ) ^ 2)⁻¹ * Φ ζ) =
      ∫ ζ in S, ((z - ζ) ^ 2)⁻¹ * (Φ ζ - Φ z) := by
    have h0 : ∫ ζ in S, ((z - ζ) ^ 2)⁻¹ * Φ z = 0 := by
      rw [integral_mul_const, hzero_inv_sq, zero_mul]
    rw [← sub_zero (∫ ζ in S, ((z - ζ) ^ 2)⁻¹ * Φ ζ), ← h0,
      ← integral_sub hint_Φ (hint_inv_sq.mul_const _)]
    refine setIntegral_congr_fun hS_meas fun ζ _ ↦ by ring
  have hint_rad : Integrable ((closedBall z r).indicator (fun ζ : ℂ ↦ L * ‖z - ζ‖⁻¹)) := by
    have hloc : IntegrableOn (fun ζ : ℂ ↦ (z - ζ)⁻¹) (closedBall z r) volume :=
      (Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact (isCompact_closedBall z r)
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (Integrable.const_mul hloc.norm L).congr
      (Eventually.of_forall fun ζ ↦ by simp)
  have hval_rad : ∫ ζ : ℂ, (closedBall z r).indicator (fun ζ : ℂ ↦ L * ‖z - ζ‖⁻¹) ζ =
      2 * Real.pi * r * L := by
    rw [hint_rad.integral_eq_integral_circleMap z]
    have hr_pos : 0 < r := hε.trans_le hεr
    have heq_rho : (fun ρ : ℝ ↦ ρ • ∫ θ in -Real.pi..Real.pi,
          (closedBall z r).indicator (fun ζ : ℂ ↦ L * ‖z - ζ‖⁻¹) (circleMap z ρ θ))
          =ᵐ[volume.restrict (Ioi 0)]
        (Ioc 0 r).indicator (fun _ ↦ 2 * Real.pi * L) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ0 : 0 < ρ := mem_Ioi.mp hρ
      by_cases hρr : ρ ≤ r
      · have hm_ioc : ρ ∈ Ioc 0 r := ⟨hρ0, hρr⟩
        rw [Set.indicator_of_mem hm_ioc]
        have hpt (θ : ℝ) : (closedBall z r).indicator (fun ζ : ℂ ↦ L * ‖z - ζ‖⁻¹)
            (circleMap z ρ θ) = L * ρ⁻¹ := by
          have hm : circleMap z ρ θ ∈ closedBall z r := by
            rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
              abs_of_pos hρ0]; exact hρr
          rw [Set.indicator_of_mem hm, norm_sub_rev, circleMap_sub_center, norm_circleMap_zero,
            abs_of_pos hρ0]
        simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hρ0.ne']; ring
      · have hnm_ioc : ρ ∉ Ioc 0 r := fun hm ↦ hρr hm.2
        rw [Set.indicator_of_notMem hnm_ioc]
        have hpt (θ : ℝ) : (closedBall z r).indicator (fun ζ : ℂ ↦ L * ‖z - ζ‖⁻¹)
            (circleMap z ρ θ) = 0 := by
          have hnm : circleMap z ρ θ ∉ closedBall z r := by
            rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
              abs_of_pos hρ0]; exact hρr
          exact Set.indicator_of_notMem hnm _
        simp_rw [hpt, intervalIntegral.integral_zero, smul_zero]
    rw [integral_congr_ae heq_rho, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le hr_pos.le, sub_zero, smul_eq_mul]
    ring
  rw [heq_sub, ← integral_indicator hS_meas]
  calc ‖∫ ζ : ℂ, S.indicator (fun w ↦ ((z - w) ^ 2)⁻¹ * (Φ w - Φ z)) ζ‖
      ≤ ∫ ζ : ℂ, (closedBall z r).indicator (fun w : ℂ ↦ L * ‖z - w‖⁻¹) ζ := by
        refine norm_integral_le_of_norm_le hint_rad (Eventually.of_forall fun ζ ↦ ?_)
        by_cases hζS : ζ ∈ S
        · rw [Set.indicator_of_mem hζS, Set.indicator_of_mem hζS.1]
          have hgt : ε < ‖z - ζ‖ := by
            have h := not_le.mp (mt mem_closedBall.mpr hζS.2)
            rwa [dist_eq_norm, norm_sub_rev] at h
          have hne : ‖z - ζ‖ ≠ 0 := (hε.trans hgt).ne'
          calc ‖((z - ζ) ^ 2)⁻¹ * (Φ ζ - Φ z)‖
              = (‖z - ζ‖ ^ 2)⁻¹ * ‖Φ ζ - Φ z‖ := by simp
            _ ≤ (‖z - ζ‖ ^ 2)⁻¹ * (L * ‖ζ - z‖) :=
                mul_le_mul_of_nonneg_left (hΦ_lip ζ hζS.1) (by positivity)
            _ = L * ‖z - ζ‖⁻¹ := by rw [norm_sub_rev ζ z]; field_simp [hne]
        · rw [Set.indicator_of_notMem hζS, norm_zero]
          by_cases hcb : ζ ∈ closedBall z r
          · rw [Set.indicator_of_mem hcb]; positivity
          · rw [Set.indicator_of_notMem hcb]
    _ = 2 * Real.pi * r * L := hval_rad


end Papers.arxiv_2303_17501

end
