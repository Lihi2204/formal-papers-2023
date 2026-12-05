module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravshan Ashurov and Oqila Mukhiddinova, "Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation", arXiv:2303.10669 (v1),
https://arxiv.org/abs/2303.10669. Original paper copyright (c) 2023 Ravshan Ashurov and Oqila
Mukhiddinova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_10669.KernelDefs

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Mode Propagator Stieltjes Transform, Unit Mass, and Time Regularity

This module establishes the Stieltjes transform, spectral unit mass, positivity, time regularity,
derivative bounds, and short-time slope blow-up for the mode propagator $B_\alpha(\lambda, t)$
of the one-dimensional fractional Rayleigh-Stokes equation:
1. The Stieltjes transform $\int_0^\infty \frac{b_\alpha(\lambda, r)}{s + r}\,\mathrm{d}r =
   \frac{1}{s + \lambda(1 + \gamma s^\alpha)}$ via slit-plane contour integration of the
   desingularized resolvent `dslope`, yielding unit spectral mass
   $\int_0^\infty b_\alpha(\lambda, r)\,\mathrm{d}r = 1$ and $B_\alpha(\lambda, 0) = 1$.
2. Positivity, $B_\alpha(\lambda, t) < 1$ for $t > 0$, continuity on $[0, \infty)$,
   differentiability and $\partial_t B_\alpha(\lambda, t) < 0$ on $(0, \infty)$, the uniform
   derivative bound $|\partial_t B_\alpha(\lambda, t)| \le t^{-1}$, and right-derivative
   blow-up $\lim_{t \to 0^+} (B_\alpha(\lambda, t) - B_\alpha(\lambda, 0)) / t = -\infty$.

## Main declarations

* `integral_spectralDensity_div_add`,
  `integral_spectralDensity_eq_one`, `propagator_zero`.
* `propagator_pos`, `propagator_lt_one`,
  `continuousOn_propagator_Ici`,
  `integrableOn_mul_exp_neg_mul_spectralDensity`,
  `hasDerivAt_propagator`, `differentiableOn_propagator_Ioi`,
  `continuousOn_deriv_propagator_Ioi`, `deriv_propagator_neg`,
  `abs_deriv_propagator_le_inv`,
  `tendsto_slope_propagator_zero_atBot`,
  `not_differentiableWithinAt_propagator_zero`.

## Source correspondence

Formalizes Section 3 (Lemma `\label{Bazh}` items (1) and (2)) of `arXiv:2303.10669v1`.

## Formalization Notes

* In Lemma `\label{Bazh}` item (2) (line 290), $\partial_t B_\alpha(\lambda, t) < 0$ is stated for
  $t \ge 0$. Because $b_\alpha(\lambda, r) \sim \frac{\gamma \lambda \sin(\alpha \pi)}{\pi}
  r^{\alpha - 2}$ as $r \to \infty$ with $\alpha \in (0, 1)$, $\partial_t B_\alpha(\lambda, t) < 0$
  holds on the open half-line $t > 0$ (`deriv_propagator_neg`), whereas at $t = 0$
  the right-hand difference quotient $(B_\alpha(\lambda, t) - B_\alpha(\lambda, 0)) / t$ diverges
  to $-\infty$ as $t \to 0^+$ (`tendsto_slope_propagator_zero_atBot`,
  `not_differentiableWithinAt_propagator_zero`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2303_10669

/-! ### Common helpers -/

private lemma sin_pi_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 < Real.sin (α * Real.pi) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hα.2)

private lemma integrableOn_spectralDensity {γ α lam : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) : IntegrableOn (spectralDensity γ α lam) (Set.Ioi (0 : ℝ)) := by
  simpa only [mul_zero, Real.exp_zero, one_mul] using
    integrableOn_exp_neg_mul_spectralDensity hγ hα hlam le_rfl

private lemma continuousOn_spectralDensity_Ici' {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    ContinuousOn (spectralDensity γ α lam) (Set.Ici 0) := by
  have : Continuous (fun r : ℝ ↦ r ^ α) := Real.continuous_rpow_const hα.1.le
  rw [funext (spectralDensity_def γ α lam)]
  refine (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
    fun r (hr : 0 ≤ r) ↦ ?_
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hα.1.ne', (sq_pos_of_pos hlam).ne']
  · have := sin_pi_pos hα; have := Real.rpow_pos_of_pos hr_pos α
    exact (by positivity : 0 < (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
      (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2).ne'

private lemma rpow_mul_le_of_inv_rpow_le {c r α : ℝ} (hc : 0 < c) (hα : α ∈ Set.Ioo 0 1)
    (hr : c ^ (1 - α)⁻¹ ≤ r) : c * r ^ α ≤ r := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hr_pos : 0 < r := (Real.rpow_pos_of_pos hc _).trans_le hr
  have hpow : c ≤ r ^ (1 - α) := by
    calc c = (c ^ (1 - α)⁻¹) ^ (1 - α) := by
          rw [← Real.rpow_mul hc.le, inv_mul_cancel₀ h1α.ne', Real.rpow_one]
      _ ≤ r ^ (1 - α) := Real.rpow_le_rpow (by positivity) hr h1α.le
  calc c * r ^ α ≤ r ^ (1 - α) * r ^ α :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr_pos.le α)
    _ = r := by rw [← Real.rpow_add hr_pos, sub_add_cancel, Real.rpow_one]

private lemma mul_exp_neg_mul_le_inv {r t : ℝ} (ht : 0 < t) : r * Real.exp (-r * t) ≤ 1 / t := by
  have h1 : r * t ≤ Real.exp (r * t) :=
    (by linarith : r * t ≤ r * t + 1).trans (Real.add_one_le_exp (r * t))
  have h2 : (r * t) * Real.exp (-(r * t)) ≤ 1 := by
    calc (r * t) * Real.exp (-(r * t))
        ≤ Real.exp (r * t) * Real.exp (-(r * t)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ ht]; linarith [show r * Real.exp (-r * t) * t = (r * t) * Real.exp (-(r * t)) by
    rw [neg_mul]; ring]

/-! ### Stieltjes transform and unit mass of the spectral density -/

private noncomputable def charDenom (γ α lam : ℝ) (z : ℂ) : ℂ :=
  z + (lam : ℂ) + ((lam * γ : ℝ) : ℂ) * z ^ (α : ℂ)

private noncomputable def charResolvent (γ α lam : ℝ) (z : ℂ) : ℂ := (charDenom γ α lam z)⁻¹

private noncomputable def polarPt (ρ θ : ℝ) : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

private lemma continuous_polarPt_right (r : ℝ) : Continuous (polarPt r) := by
  unfold polarPt; fun_prop

private lemma polarPt_eq_trig (ρ θ : ℝ) :
    polarPt ρ θ = (ρ : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
  rw [polarPt, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma norm_polarPt {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ‖polarPt ρ θ‖ = ρ := by
  rw [polarPt, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hρ]

private lemma polarPt_mem_slitPlane {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) : polarPt ρ θ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, polarPt_eq_trig]
  rcases eq_or_ne θ 0 with rfl | hne
  · left; simp [hρ]
  · right
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add, zero_mul]
    refine mul_ne_zero hρ.ne' ?_
    rcases hne.lt_or_gt with hlt | hgt
    · linarith [Real.sin_neg θ,
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1] : 0 < -θ) (by linarith [hθ.1])]
    · exact (Real.sin_pos_of_pos_of_lt_pi hgt hθ.2).ne'

private lemma cpow_ofReal_eq_polar {z : ℂ} (hz : z ≠ 0) (α : ℝ) :
    z ^ (α : ℂ) = ((‖z‖ ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * ((α * z.arg : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero hz, Real.rpow_def_of_pos (norm_pos_iff.mpr hz),
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im]; push_cast; ring

private lemma polarPt_cpow_ofReal {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) (α : ℝ) :
    (polarPt ρ θ) ^ (α : ℂ) =
      ((ρ ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * ((α * θ : ℝ) : ℂ)) := by
  have hz0 : polarPt ρ θ ≠ 0 := Complex.slitPlane_ne_zero (polarPt_mem_slitPlane hρ hθ)
  have harg : (polarPt ρ θ).arg = θ := by
    rw [polarPt_eq_trig, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hρ ⟨hθ.1, hθ.2.le⟩
  rw [cpow_ofReal_eq_polar hz0 α, norm_polarPt hρ.le θ, harg]

private lemma charDenom_ne_zero_of_mem_slitPlane {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    charDenom γ α lam z ≠ 0 := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hlg : 0 < lam * γ * ‖z‖ ^ α := mul_pos (mul_pos hlam hγ) (Real.rpow_pos_of_pos hnorm α)
  have harg_lt : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have hpow : (z ^ (α : ℂ)).re = ‖z‖ ^ α * Real.cos (α * z.arg) ∧
      (z ^ (α : ℂ)).im = ‖z‖ ^ α * Real.sin (α * z.arg) := by
    rw [cpow_ofReal_eq_polar hz0 α, mul_comm Complex.I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add, sub_zero]
    constructor <;> ring
  rcases lt_trichotomy z.arg 0 with hneg | hzero | hpos <;> intro h0
  · have him := congr_arg Complex.im h0
    simp only [charDenom, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
      zero_mul, add_zero, Complex.zero_im, hpow.2] at him
    have hsz : Real.sin z.arg < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith)
      rwa [Real.sin_neg, neg_pos] at this
    have hsa : Real.sin (α * z.arg) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 (neg_pos.mpr hneg))
        ((mul_le_mul_of_nonneg_left (by linarith) hα.1.le).trans_lt
          (mul_lt_of_lt_one_left Real.pi_pos hα.2))
      rwa [mul_neg, Real.sin_neg, neg_pos] at this
    have hzim : z.im < 0 := by
      rw [← Complex.norm_mul_sin_arg z]; exact mul_neg_of_pos_of_neg hnorm hsz
    linarith [mul_neg_of_pos_of_neg hlg hsa]
  · have hre := congr_arg Complex.re h0
    simp only [charDenom, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re, hpow.1, hzero, mul_zero, Real.cos_zero, mul_one] at hre
    have hzre : 0 ≤ z.re := by
      rw [← Complex.norm_mul_cos_arg z, hzero, Real.cos_zero, mul_one]; exact hnorm.le
    linarith
  · have him := congr_arg Complex.im h0
    simp only [charDenom, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
      zero_mul, add_zero, Complex.zero_im, hpow.2] at him
    have hsz := Real.sin_pos_of_pos_of_lt_pi hpos harg_lt
    have hsa := Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 hpos)
      ((mul_le_mul_of_nonneg_left harg_lt.le hα.1.le).trans_lt
        (mul_lt_of_lt_one_left Real.pi_pos hα.2))
    have hzim : 0 < z.im := by rw [← Complex.norm_mul_sin_arg z]; exact mul_pos hnorm hsz
    linarith [mul_pos hlg hsa]

private lemma differentiableOn_charResolvent {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    DifferentiableOn ℂ (charResolvent γ α lam) Complex.slitPlane :=
  (((differentiableOn_id.add (differentiableOn_const _)).add
    ((differentiableOn_const _).mul (differentiableOn_id.cpow_const fun _ hz ↦ hz)))).inv
    fun _ hz ↦ charDenom_ne_zero_of_mem_slitPlane hγ hα hlam hz

private lemma rectangle_contour_identity {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H Complex.slitPlane) {ε R θ₀ : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (hθ₀_pos : 0 < θ₀) (hθ₀_pi : θ₀ < Real.pi) :
    (∫ ρ in ε..R, (Complex.exp (Complex.I * (θ₀ : ℂ)) * H (polarPt ρ θ₀) -
      Complex.exp (Complex.I * ((-θ₀ : ℝ) : ℂ)) * H (polarPt ρ (-θ₀)))) =
    ∫ θ in (-θ₀)..θ₀, (Complex.I * polarPt R θ * H (polarPt R θ) -
      Complex.I * polarPt ε θ * H (polarPt ε θ)) := by
  have hcd : ContDiffOn ℂ ⊤ H Complex.slitPlane :=
    hH.contDiffOn Complex.isOpen_slitPlane
  let W : ℝ → ℝ → ℂ := fun ρ θ ↦ Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
    (H (polarPt ρ θ) + polarPt ρ θ * deriv H (polarPt ρ θ))
  have hmem : ∀ ρ ∈ Set.uIcc ε R, ∀ θ ∈ Set.uIcc (-θ₀) θ₀,
      polarPt ρ θ ∈ Complex.slitPlane := fun ρ hρ θ hθ ↦ by
    rw [Set.uIcc_of_le hεR] at hρ; rw [Set.uIcc_of_le (by linarith)] at hθ
    exact polarPt_mem_slitPlane (hε.trans_le hρ.1) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hpc : Continuous fun p : ℝ × ℝ ↦ polarPt p.1 p.2 := by dsimp [polarPt]; fun_prop
  have hWc : ContinuousOn W.uncurry (Set.uIcc ε R ×ˢ Set.uIcc (-θ₀) θ₀) := by
    have hm : Set.MapsTo (fun p : ℝ × ℝ ↦ polarPt p.1 p.2)
        (Set.uIcc ε R ×ˢ Set.uIcc (-θ₀) θ₀) Complex.slitPlane :=
      fun p hp ↦ hmem p.1 hp.1 p.2 hp.2
    exact (Continuous.continuousOn (by fun_prop)).mul
      ((hcd.continuousOn.comp hpc.continuousOn hm).add
        (hpc.continuousOn.mul ((hcd.continuousOn_deriv_of_isOpen Complex.isOpen_slitPlane
          le_top).comp hpc.continuousOn hm)))
  have hWi : IntegrableOn W.uncurry (Set.uIoc ε R ×ˢ Set.uIoc (-θ₀) θ₀) :=
    (hWc.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hofReal_d : ∀ t : ℝ, HasDerivAt ((↑) : ℝ → ℂ) (1 : ℂ) t := fun t ↦ by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
  have hlhs : ∀ ρ ∈ Set.uIcc ε R, (∫ θ in (-θ₀)..θ₀, W ρ θ) =
      Complex.exp (Complex.I * (θ₀ : ℂ)) * H (polarPt ρ θ₀) -
        Complex.exp (Complex.I * ((-θ₀ : ℝ) : ℂ)) * H (polarPt ρ (-θ₀)) := fun ρ hρ ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) * H (polarPt ρ θ)) (fun θ hθ ↦ ?_)
      ((hWc.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ hθ ↦ ⟨hρ, hθ⟩).intervalIntegrable)
    have hH_at := (hH.differentiableAt (Complex.isOpen_slitPlane.mem_nhds
      (hmem ρ hρ θ hθ))).hasDerivAt
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
      simpa [mul_comm, mul_one] using ((hofReal_d θ).const_mul Complex.I).cexp
    have hpol_d : HasDerivAt (polarPt ρ) (Complex.I * polarPt ρ θ) θ := by
      change HasDerivAt (fun t : ℝ ↦ (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
        (Complex.I * ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) θ
      simpa [mul_left_comm] using hexp_d.const_mul (ρ : ℂ)
    exact (hexp_d.mul (hH_at.comp θ hpol_d)).congr_deriv (by dsimp [W]; ring)
  have hrhs : ∀ θ ∈ Set.uIcc (-θ₀) θ₀, (∫ ρ in ε..R, W ρ θ) =
      Complex.I * polarPt R θ * H (polarPt R θ) -
        Complex.I * polarPt ε θ * H (polarPt ε θ) := fun θ hθ ↦ by
    have hsub_eq : Complex.I * polarPt R θ * H (polarPt R θ) -
        Complex.I * polarPt ε θ * H (polarPt ε θ) =
        Complex.I * (polarPt R θ * H (polarPt R θ)) -
          Complex.I * (polarPt ε θ * H (polarPt ε θ)) := by ring
    rw [hsub_eq]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ Complex.I * (polarPt r θ * H (polarPt r θ))) (fun ρ hρ ↦ ?_)
      ((hWc.comp (continuous_id.prodMk continuous_const).continuousOn
        fun ρ hρ ↦ ⟨hρ, hθ⟩).intervalIntegrable)
    have hH_at := (hH.differentiableAt (Complex.isOpen_slitPlane.mem_nhds
      (hmem ρ hρ θ hθ))).hasDerivAt
    have hpol_d : HasDerivAt (fun r : ℝ ↦ polarPt r θ)
        (Complex.exp (Complex.I * (θ : ℂ))) ρ := by
      simpa [polarPt, one_mul] using (hofReal_d ρ).mul_const (Complex.exp (Complex.I * (θ : ℂ)))
    exact ((hpol_d.mul (hH_at.comp ρ hpol_d)).const_mul Complex.I).congr_deriv (by dsimp [W]; ring)
  calc (∫ ρ in ε..R, _) = ∫ ρ in ε..R, ∫ θ in (-θ₀)..θ₀, W ρ θ :=
        intervalIntegral.integral_congr fun ρ hρ ↦ (hlhs ρ hρ).symm
    _ = ∫ θ in (-θ₀)..θ₀, ∫ ρ in ε..R, W ρ θ := intervalIntegral_intervalIntegral_swap hWi
    _ = ∫ θ in (-θ₀)..θ₀, _ := intervalIntegral.integral_congr fun θ hθ ↦ hrhs θ hθ

private lemma norm_charDenom_ge_half_of_large {γ α lam R θ : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hR : max 1 (max (4 * lam) ((4 * lam * γ) ^ (1 - α)⁻¹)) ≤ R)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) : R / 2 ≤ ‖charDenom γ α lam (polarPt R θ)‖ := by
  have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hlam_bound : 4 * lam ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hterm : 4 * (lam * γ * R ^ α) ≤ R := by
    have := rpow_mul_le_of_inv_rpow_le (by positivity : 0 < 4 * lam * γ) hα
      (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
    linarith
  have hnorm_pow : ‖((lam * γ : ℝ) : ℂ) * (polarPt R θ) ^ (α : ℂ)‖ = lam * γ * R ^ α := by
    rw [polarPt_cpow_ofReal hR_pos hθ α, norm_mul, norm_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le α)]
  have hnorm_rest : ‖(lam : ℂ) + ((lam * γ : ℝ) : ℂ) * (polarPt R θ) ^ (α : ℂ)‖ ≤ R / 2 :=
    (norm_add_le _ _).trans (by
      rw [hnorm_pow, Complex.norm_real, Real.norm_of_nonneg hlam.le]; linarith)
  have htri := norm_sub_norm_le (polarPt R θ)
    (-((lam : ℂ) + ((lam * γ : ℝ) : ℂ) * (polarPt R θ) ^ (α : ℂ)))
  rw [norm_neg, sub_neg_eq_add, norm_polarPt hR_pos.le θ, show polarPt R θ + ((lam : ℂ) +
    ((lam * γ : ℝ) : ℂ) * (polarPt R θ) ^ (α : ℂ)) = charDenom γ α lam (polarPt R θ) from by
    dsimp [charDenom]; ring] at htri
  linarith

private lemma norm_charDenom_ge_half_lam_of_small {γ α lam ε θ : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hε_pos : 0 < ε) (hε_sum : ε + lam * γ * ε ^ α ≤ lam / 2)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    lam / 2 ≤ ‖charDenom γ α lam (polarPt ε θ)‖ := by
  have hnorm_pow : ‖((lam * γ : ℝ) : ℂ) * (polarPt ε θ) ^ (α : ℂ)‖ = lam * γ * ε ^ α := by
    rw [polarPt_cpow_ofReal hε_pos hθ α, norm_mul, norm_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hε_pos.le α)]
  have hnorm_rest : ‖polarPt ε θ + ((lam * γ : ℝ) : ℂ) * (polarPt ε θ) ^ (α : ℂ)‖ ≤ lam / 2 :=
    (norm_add_le _ _).trans (by rw [norm_polarPt hε_pos.le θ, hnorm_pow]; exact hε_sum)
  have htri := norm_sub_norm_le (lam : ℂ)
    (-(polarPt ε θ + ((lam * γ : ℝ) : ℂ) * (polarPt ε θ) ^ (α : ℂ)))
  rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_of_nonneg hlam.le, show (lam : ℂ) +
    (polarPt ε θ + ((lam * γ : ℝ) : ℂ) * (polarPt ε θ) ^ (α : ℂ)) =
    charDenom γ α lam (polarPt ε θ) from by dsimp [charDenom]; ring] at htri
  linarith

private noncomputable def cutDenomExt (γ α lam ρ θ : ℝ) : ℂ :=
  polarPt ρ θ + (lam : ℂ) + ((lam * γ * ρ ^ α : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((α * θ : ℝ) : ℂ))

private lemma cutDenomExt_ne_zero {γ α lam ρ θ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (hρ : 0 < ρ) (hθ_lo : Real.pi / 2 ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi) :
    cutDenomExt γ α lam ρ θ ≠ 0 := by
  intro h0; have him := congr_arg Complex.im h0
  rw [show cutDenomExt γ α lam ρ θ = polarPt ρ θ + (lam : ℂ) + ((lam * γ * ρ ^ α : ℝ) : ℂ) *
    ((Real.cos (α * θ) : ℂ) + (Real.sin (α * θ) : ℂ) * Complex.I) from by
    dsimp [cutDenomExt]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]] at him
  simp only [polarPt_eq_trig, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
    zero_mul, Complex.zero_im] at him
  have hrpow := Real.rpow_pos_of_pos hρ α
  have hsin_abs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 (by linarith [Real.pi_pos]))
    ((mul_le_mul_of_nonneg_left hθ_hi hα.1.le).trans_lt (mul_lt_of_lt_one_left Real.pi_pos hα.2))
  rcases le_or_gt 0 θ with hθ_nn | hθ_neg
  · rw [abs_of_nonneg hθ_nn] at hθ_hi hsin_abs
    have h1 := mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_hi)
    have h2 : 0 < lam * γ * ρ ^ α * Real.sin (α * θ) := by positivity
    linarith
  · rw [abs_of_neg hθ_neg] at hθ_hi hsin_abs
    have h1 : ρ * Real.sin θ ≤ 0 := by
      have := mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hθ_hi)
      rwa [Real.sin_neg, mul_neg, neg_nonneg] at this
    rw [mul_neg, Real.sin_neg] at hsin_abs
    have h2 : lam * γ * ρ ^ α * Real.sin (α * θ) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith

private lemma cut_jump_limit_intervalIntegral {γ α lam s ε R : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hs : 0 < s) (hε : 0 < ε) (hεR : ε ≤ R) :
    Tendsto (fun θ₀ : ℝ ↦ ∫ ρ in ε..R, (Complex.exp (Complex.I * (θ₀ : ℂ)) *
        dslope (charResolvent γ α lam) (s : ℂ) (polarPt ρ θ₀) -
      Complex.exp (Complex.I * ((-θ₀ : ℝ) : ℂ)) *
        dslope (charResolvent γ α lam) (s : ℂ) (polarPt ρ (-θ₀)))) (𝓝[<] Real.pi)
      (𝓝 ((-2 * (Real.pi : ℂ) * Complex.I) *
        ↑(∫ ρ in ε..R, spectralDensity γ α lam ρ / (s + ρ)))) := by
  let Gs : ℂ := charResolvent γ α lam (s : ℂ)
  let Φ : ℝ → ℝ → ℂ := fun ρ θ ↦
    Complex.exp (Complex.I * (θ : ℂ)) *
        (((cutDenomExt γ α lam ρ θ)⁻¹ - Gs) / (polarPt ρ θ - (s : ℂ))) -
      Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) *
        (((cutDenomExt γ α lam ρ (-θ))⁻¹ - Gs) / (polarPt ρ (-θ) - (s : ℂ)))
  have hsub_ne : ∀ ρ ∈ Set.Icc ε R, ∀ θ : ℝ, Real.cos θ ≤ 0 → polarPt ρ θ - (s : ℂ) ≠ 0 := by
    intro ρ hρ θ hcos h0; have hre := congr_arg Complex.re h0
    simp only [polarPt_eq_trig, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.add_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      add_zero, zero_mul, Complex.zero_re] at hre
    nlinarith [hε.trans_le hρ.1]
  have hcos_nonpos : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, Real.cos θ ≤ 0 := fun θ hθ ↦
    Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hD_cont : ∀ sgn : ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ cutDenomExt γ α lam p.1 (sgn * p.2))
      (Set.Icc ε R ×ˢ Set.Icc (Real.pi / 2) Real.pi) := fun sgn ↦ by
    have hrpow : ContinuousOn (fun p : ℝ × ℝ ↦ ((p.1 ^ α : ℝ) : ℂ))
        (Set.Icc ε R ×ˢ Set.Icc (Real.pi / 2) Real.pi) :=
      Complex.continuous_ofReal.continuousOn.comp
        (continuous_fst.continuousOn.rpow_const fun p hp ↦ Or.inl (hε.trans_le hp.1.1).ne')
        (Set.mapsTo_univ _ _)
    rw [show (fun p : ℝ × ℝ ↦ cutDenomExt γ α lam p.1 (sgn * p.2)) = fun p : ℝ × ℝ ↦
        polarPt p.1 (sgn * p.2) + (lam : ℂ) + ((lam * γ : ℝ) : ℂ) * ((p.1 ^ α : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((α * (sgn * p.2) : ℝ) : ℂ)) from by
      ext p; dsimp [cutDenomExt]; push_cast; ring]
    exact ((Continuous.continuousOn (by dsimp [polarPt]; fun_prop)).add continuousOn_const).add
      ((continuousOn_const.mul hrpow).mul (Continuous.continuousOn (by fun_prop)))
  have hΦ_cont : ContinuousOn Φ.uncurry (Set.Icc ε R ×ˢ Set.Icc (Real.pi / 2) Real.pi) := by
    refine ContinuousOn.sub ?_ ?_
    · refine (Continuous.continuousOn (by fun_prop)).mul (ContinuousOn.div ?_
        ((Continuous.continuousOn (by dsimp [polarPt]; fun_prop)).sub continuousOn_const)
        fun p hp ↦ hsub_ne p.1 hp.1 p.2 (hcos_nonpos p.2 hp.2))
      exact ((hD_cont 1).congr (fun p _ ↦ by simp)).inv₀ (fun p hp ↦
        cutDenomExt_ne_zero hγ hα hlam (hε.trans_le hp.1.1)
          (by rw [abs_of_nonneg (by linarith [Real.pi_pos, hp.2.1])]; exact hp.2.1)
          (by rw [abs_of_nonneg (by linarith [Real.pi_pos, hp.2.1])]; exact hp.2.2)) |>.sub
        continuousOn_const
    · refine (Continuous.continuousOn (by fun_prop)).mul (ContinuousOn.div ?_
        ((Continuous.continuousOn (by dsimp [polarPt]; fun_prop)).sub continuousOn_const)
        fun p hp ↦ hsub_ne p.1 hp.1 (-p.2) (by rw [Real.cos_neg]; exact hcos_nonpos p.2 hp.2))
      exact ((hD_cont (-1)).congr (fun p _ ↦ by simp)).inv₀ (fun p hp ↦
        cutDenomExt_ne_zero hγ hα hlam (hε.trans_le hp.1.1)
          (by rw [abs_neg, abs_of_nonneg (by linarith [Real.pi_pos, hp.2.1])]; exact hp.2.1)
          (by rw [abs_neg, abs_of_nonneg (by linarith [Real.pi_pos, hp.2.1])]; exact hp.2.2))
        |>.sub continuousOn_const
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦ_cont
  have hΦ_eq_pi : ∀ ρ ∈ Set.Icc ε R, Φ ρ Real.pi = (-2 * (Real.pi : ℂ) * Complex.I) *
      ((spectralDensity γ α lam ρ / (s + ρ) : ℝ) : ℂ) := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := hε.trans_le hρ.1
    have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have hexp_npi : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, hexp_pi, inv_neg, inv_one]
    have hpol_pi : polarPt ρ Real.pi = -(ρ : ℂ) := by rw [polarPt, hexp_pi, mul_neg, mul_one]
    have hpol_npi : polarPt ρ (-Real.pi) = -(ρ : ℂ) := by rw [polarPt, hexp_npi, mul_neg, mul_one]
    let a : ℝ := -ρ + lam * γ * ρ ^ α * Real.cos (α * Real.pi) + lam
    let b : ℝ := lam * γ * ρ ^ α * Real.sin (α * Real.pi)
    have hsin := sin_pi_pos hα
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by
      have : 0 < b := by dsimp [b]; have := Real.rpow_pos_of_pos hρ_pos α; positivity
      positivity
    have hDp : cutDenomExt γ α lam ρ Real.pi = (a : ℂ) + (b : ℂ) * Complex.I := by
      dsimp [cutDenomExt, a, b]
      rw [hpol_pi, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      push_cast; ring
    have hDn : cutDenomExt γ α lam ρ (-Real.pi) = (a : ℂ) - (b : ℂ) * Complex.I := by
      dsimp [cutDenomExt, a, b]
      rw [hpol_npi, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      push_cast; ring
    have hap : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := hDp ▸ cutDenomExt_ne_zero hγ hα hlam hρ_pos
      (by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]) (by rw [abs_of_pos Real.pi_pos])
    have ham : (a : ℂ) - (b : ℂ) * Complex.I ≠ 0 := hDn ▸ cutDenomExt_ne_zero hγ hα hlam hρ_pos
      (by rw [abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
      (by rw [abs_neg, abs_of_pos Real.pi_pos])
    have hdiff_inv : ((a : ℂ) + (b : ℂ) * Complex.I)⁻¹ - ((a : ℂ) - (b : ℂ) * Complex.I)⁻¹ =
        (-2 * Complex.I) * ((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
      have hc : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hab_pos.ne'
      have hp : ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) - (b : ℂ) * Complex.I) =
          ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hap ham, hp]; push_cast; field_simp; ring
    have hspec_eq : b / (a ^ 2 + b ^ 2) = Real.pi * spectralDensity γ α lam ρ := by
      rw [spectralDensity_def]; dsimp [a, b]; field_simp [Real.pi_ne_zero]
    have hsr_ne : ((s + ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    dsimp [Φ]; rw [hexp_pi, hexp_npi, hpol_pi, hpol_npi, hDp, hDn,
      show -(ρ : ℂ) - (s : ℂ) = -((s + ρ : ℝ) : ℂ) by push_cast; ring,
      show (-1 : ℂ) * ((((a : ℂ) + (b : ℂ) * Complex.I)⁻¹ - Gs) / -((s + ρ : ℝ) : ℂ)) -
        (-1 : ℂ) * ((((a : ℂ) - (b : ℂ) * Complex.I)⁻¹ - Gs) / -((s + ρ : ℝ) : ℂ)) =
        (((a : ℂ) + (b : ℂ) * Complex.I)⁻¹ - ((a : ℂ) - (b : ℂ) * Complex.I)⁻¹) /
          ((s + ρ : ℝ) : ℂ) by field_simp; ring, hdiff_inv, hspec_eq]
    push_cast; ring
  have hmem_nhds : Set.Ico (Real.pi / 2) Real.pi ∈ 𝓝[<] Real.pi :=
    Ico_mem_nhdsLT (by linarith [Real.pi_pos])
  have htend_Φ : Tendsto (fun θ₀ : ℝ ↦ ∫ ρ in ε..R, Φ ρ θ₀) (𝓝[<] Real.pi)
      (𝓝 (∫ ρ in ε..R, Φ ρ Real.pi)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hmem_nhds] with θ₀ hθ₀
      exact (hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun ρ hρ ↦ by
        rw [Set.uIoc_of_le hεR] at hρ
        exact ⟨⟨hρ.1.le, hρ.2⟩, ⟨hθ₀.1, hθ₀.2.le⟩⟩).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hmem_nhds] with θ₀ hθ₀
      exact Eventually.of_forall fun ρ hρ ↦ by
        rw [Set.uIoc_of_le hεR] at hρ; exact hM (ρ, θ₀) ⟨⟨hρ.1.le, hρ.2⟩, ⟨hθ₀.1, hθ₀.2.le⟩⟩
    · exact Eventually.of_forall fun ρ hρ ↦ by
        rw [Set.uIoc_of_le hεR] at hρ
        exact (((hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦
          ⟨⟨hρ.1.le, hρ.2⟩, hθ⟩) Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩).mono
          Set.Ico_subset_Icc_self).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem_nhds)
  rw [show (∫ ρ in ε..R, Φ ρ Real.pi) = (-2 * (Real.pi : ℂ) * Complex.I) *
      ↑(∫ ρ in ε..R, spectralDensity γ α lam ρ / (s + ρ)) by
    rw [intervalIntegral.integral_congr fun ρ hρ ↦ hΦ_eq_pi ρ (by rwa [Set.uIcc_of_le hεR] at hρ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]] at htend_Φ
  refine htend_Φ.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)] with θ₀ hθ₀
  refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
  rw [Set.uIcc_of_le hεR] at hρ; have hρ_pos : 0 < ρ := hε.trans_le hρ.1
  have hne_pos : polarPt ρ θ₀ ≠ (s : ℂ) := fun heq ↦
    hsub_ne ρ hρ θ₀ (hcos_nonpos θ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩) (sub_eq_zero.mpr heq)
  have hne_neg : polarPt ρ (-θ₀) ≠ (s : ℂ) := fun heq ↦
    hsub_ne ρ hρ (-θ₀) (by rw [Real.cos_neg]; exact hcos_nonpos θ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩)
      (sub_eq_zero.mpr heq)
  have hR1 : charResolvent γ α lam (polarPt ρ θ₀) = (cutDenomExt γ α lam ρ θ₀)⁻¹ := by
    rw [charResolvent, charDenom,
      polarPt_cpow_ofReal hρ_pos ⟨by linarith [Real.pi_pos, hθ₀.1], hθ₀.2⟩ α]
    dsimp [cutDenomExt]; push_cast; ring_nf
  have hR2 : charResolvent γ α lam (polarPt ρ (-θ₀)) = (cutDenomExt γ α lam ρ (-θ₀))⁻¹ := by
    rw [charResolvent, charDenom,
      polarPt_cpow_ofReal hρ_pos ⟨by linarith [hθ₀.2], by linarith [Real.pi_pos, hθ₀.1]⟩ α]
    dsimp [cutDenomExt]; push_cast; ring_nf
  rw [dslope_of_ne _ hne_pos, dslope_of_ne _ hne_neg, slope_def_field, slope_def_field, hR1, hR2]

private lemma stieltjes_annulus_bound {γ α lam s ε R : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hs : 0 < s) (hε_pos : 0 < ε) (hε_s : ε < s / 2)
    (hε_sum : ε + lam * γ * ε ^ α ≤ lam / 2)
    (hR_big : max 1 (max (2 * s) (max (4 * lam) ((4 * lam * γ) ^ (1 - α)⁻¹))) ≤ R) :
    |(∫ ρ in ε..R, spectralDensity γ α lam ρ / (s + ρ)) - 1 / (s + lam * (1 + γ * s ^ α))| ≤
      (2 + s * ‖charResolvent γ α lam (s : ℂ)‖) / (R - s) +
        ε * (2 / lam + ‖charResolvent γ α lam (s : ℂ)‖) / (s / 2) := by
  let target : ℝ := 1 / (s + lam * (1 + γ * s ^ α))
  let Gs : ℂ := charResolvent γ α lam (s : ℂ)
  have hGs_eq : Gs = (target : ℂ) := by
    dsimp [Gs, charResolvent, charDenom, target]; rw [← Complex.ofReal_cpow hs.le α]
    push_cast; ring
  have hH_diff : DifferentiableOn ℂ (dslope (charResolvent γ α lam) (s : ℂ)) Complex.slitPlane :=
    (Complex.differentiableOn_dslope
      (Complex.isOpen_slitPlane.mem_nhds (Complex.ofReal_mem_slitPlane.mpr hs))).mpr
      (differentiableOn_charResolvent hγ hα hlam)
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR_big
  have hR2s : 2 * s ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_big
  have hR_large := max_le hR1 (((le_max_right _ _).trans (le_max_right _ _)).trans hR_big)
  let err : ℝ := (2 + s * ‖Gs‖) / (R - s) + ε * (2 / lam + ‖Gs‖) / (s / 2)
  have herr_θ₀ : ∀ θ₀ ∈ Set.Ioo 0 Real.pi, ‖(∫ ρ in ε..R,
      (Complex.exp (Complex.I * (θ₀ : ℂ)) * dslope (charResolvent γ α lam) (s : ℂ) (polarPt ρ θ₀) -
        Complex.exp (Complex.I * ((-θ₀ : ℝ) : ℂ)) *
          dslope (charResolvent γ α lam) (s : ℂ) (polarPt ρ (-θ₀)))) -
      (2 * θ₀ : ℝ) • (-Complex.I * Gs)‖ ≤ 2 * Real.pi * err := fun θ₀ hθ₀ ↦ by
    rw [rectangle_contour_identity hH_diff hε_pos (by linarith) hθ₀.1 hθ₀.2]
    have hconst_int : (∫ _ in (-θ₀)..θ₀, (-Complex.I * Gs)) =
        (2 * θ₀ : ℝ) • (-Complex.I * Gs) := by rw [intervalIntegral.integral_const]; congr 1; ring
    have hB_int : IntervalIntegrable (fun θ ↦ Complex.I * polarPt R θ *
          dslope (charResolvent γ α lam) (s : ℂ) (polarPt R θ) - Complex.I * polarPt ε θ *
          dslope (charResolvent γ α lam) (s : ℂ) (polarPt ε θ)) volume (-θ₀) θ₀ := by
      refine (ContinuousOn.sub ?_ ?_).intervalIntegrable
      · refine (continuous_const.mul (continuous_polarPt_right R)).continuousOn.mul
          (hH_diff.continuousOn.comp (continuous_polarPt_right R).continuousOn fun θ hθ ↦ ?_)
        rw [Set.uIcc_of_le (by linarith [hθ₀.1])] at hθ
        exact polarPt_mem_slitPlane (by linarith)
          ⟨by linarith [hθ.1, hθ₀.2], by linarith [hθ.2, hθ₀.2]⟩
      · refine (continuous_const.mul (continuous_polarPt_right ε)).continuousOn.mul
          (hH_diff.continuousOn.comp (continuous_polarPt_right ε).continuousOn fun θ hθ ↦ ?_)
        rw [Set.uIcc_of_le (by linarith [hθ₀.1])] at hθ
        exact polarPt_mem_slitPlane hε_pos
          ⟨by linarith [hθ.1, hθ₀.2], by linarith [hθ.2, hθ₀.2]⟩
    rw [← hconst_int, ← intervalIntegral.integral_sub hB_int intervalIntegrable_const]
    have hpt : ∀ θ ∈ Set.Ioc (-θ₀) θ₀,
        ‖(Complex.I * polarPt R θ * dslope (charResolvent γ α lam) (s : ℂ) (polarPt R θ) -
          Complex.I * polarPt ε θ * dslope (charResolvent γ α lam) (s : ℂ) (polarPt ε θ)) -
          (-Complex.I * Gs)‖ ≤ err := fun θ hθ ↦ by
      have hθ_pi : θ ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [hθ.1, hθ₀.2], by linarith [hθ.2, hθ₀.2]⟩
      let zR := polarPt R θ; let zε := polarPt ε θ
      have hzR_sub : R - s ≤ ‖zR - (s : ℂ)‖ := by
        simpa [zR, norm_polarPt (by linarith : 0 ≤ R) θ, Complex.norm_real,
          Real.norm_of_nonneg hs.le] using norm_sub_norm_le zR (s : ℂ)
      have hzε_sub : s / 2 ≤ ‖zε - (s : ℂ)‖ := by
        have h := norm_sub_norm_le (s : ℂ) zε
        rw [norm_sub_rev, norm_polarPt hε_pos.le θ, Complex.norm_real,
          Real.norm_of_nonneg hs.le] at h
        linarith
      have hzR_ne : zR ≠ (s : ℂ) :=
        sub_ne_zero.mp fun h0 ↦ by rw [h0, norm_zero] at hzR_sub; linarith
      have hzε_ne : zε ≠ (s : ℂ) :=
        sub_ne_zero.mp fun h0 ↦ by rw [h0, norm_zero] at hzε_sub; linarith
      have hdR := norm_charDenom_ge_half_of_large hγ hα hlam hR_large hθ_pi
      have hdε := norm_charDenom_ge_half_lam_of_small hγ hlam hε_pos hε_sum hθ_pi
      have hGR : ‖charResolvent γ α lam zR‖ ≤ 2 / R := by
        rw [charResolvent, norm_inv]
        exact ((inv_le_inv₀ (hdR.trans_lt' (by linarith)) (by linarith)).mpr hdR).trans_eq
          (by field_simp)
      have hGε : ‖charResolvent γ α lam zε‖ ≤ 2 / lam := by
        rw [charResolvent, norm_inv]
        exact ((inv_le_inv₀ (hdε.trans_lt' (by linarith)) (by linarith)).mpr hdε).trans_eq
          (by field_simp)
      rw [dslope_of_ne _ hzR_ne, dslope_of_ne _ hzε_ne, slope_def_field, slope_def_field,
        show (Complex.I * zR * ((charResolvent γ α lam zR - Gs) / (zR - (s : ℂ))) -
          Complex.I * zε * ((charResolvent γ α lam zε - Gs) / (zε - (s : ℂ)))) - (-Complex.I * Gs) =
          Complex.I * ((zR * charResolvent γ α lam zR - (s : ℂ) * Gs) / (zR - (s : ℂ))) -
            Complex.I * zε * ((charResolvent γ α lam zε - Gs) / (zε - (s : ℂ))) from by
          have := sub_ne_zero.mpr hzR_ne; field_simp; ring]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_I, one_mul, norm_div]
        have hnum : ‖zR * charResolvent γ α lam zR - (s : ℂ) * Gs‖ ≤ 2 + s * ‖Gs‖ :=
          (norm_sub_le _ _).trans (add_le_add (by
            rw [norm_mul, norm_polarPt (by linarith) θ]
            exact (mul_le_mul_of_nonneg_left hGR (by linarith)).trans_eq
              (by field_simp [show R ≠ 0 by linarith]))
            (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]))
        exact div_le_div₀ (by positivity) hnum (by linarith) hzR_sub
      · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_polarPt hε_pos.le θ, norm_div,
          ← mul_div_assoc]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
          ((norm_sub_le (charResolvent γ α lam zε) Gs).trans (add_le_add hGε le_rfl))
          hε_pos.le) (half_pos hs) hzε_sub
    have herr_nn : 0 ≤ err := by
      have : 0 ≤ s * ‖Gs‖ := mul_nonneg hs.le (norm_nonneg Gs)
      have : 0 ≤ ε * (2 / lam + ‖Gs‖) := mul_nonneg hε_pos.le
        (add_nonneg (div_nonneg two_pos.le hlam.le) (norm_nonneg Gs))
      dsimp [err]
      exact add_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg this (half_pos hs).le)
    have hθ_len : 0 ≤ θ₀ - (-θ₀) := by linarith [hθ₀.1]
    calc ‖∫ θ in (-θ₀)..θ₀, _‖ ≤ err * |θ₀ - (-θ₀)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
            rw [Set.uIoc_of_le (by linarith [hθ₀.1])] at hθ; exact hpt θ hθ
      _ = (2 * θ₀) * err := by rw [abs_of_nonneg hθ_len]; ring
      _ ≤ 2 * Real.pi * err := by nlinarith [hθ₀.2]
  have htend_rhs : Tendsto (fun θ₀ : ℝ ↦ (2 * θ₀ : ℝ) • (-Complex.I * Gs))
      (𝓝[<] Real.pi) (𝓝 ((-2 * (Real.pi : ℂ) * Complex.I) * Gs)) := by
    have h1 : Continuous fun θ₀ : ℝ ↦ (2 * θ₀ : ℝ) • (-Complex.I * Gs) := by fun_prop
    rw [show (-2 * (Real.pi : ℂ) * Complex.I) * Gs = (2 * Real.pi : ℝ) • (-Complex.I * Gs) by
      rw [Complex.real_smul]; push_cast; ring]
    exact h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_le := le_of_tendsto ((cut_jump_limit_intervalIntegral hγ hα hlam hs hε_pos
    (by linarith)).sub htend_rhs).norm (Filter.eventually_of_mem (Ioo_mem_nhdsLT Real.pi_pos)
    fun θ₀ hθ₀ ↦ herr_θ₀ θ₀ hθ₀)
  rw [← mul_sub, norm_mul, hGs_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hlim_le
  exact le_of_mul_le_mul_left hlim_le (by positivity)

/-- **Stieltjes transform of the spectral density**: for $\gamma > 0$, $\alpha \in (0, 1)$,
$\lambda > 0$, and $s > 0$,
$\int_0^\infty \frac{b_\alpha(\lambda, r)}{s + r}\,\mathrm{d}r =
\frac{1}{s + \lambda(1 + \gamma s^\alpha)}$. -/
theorem integral_spectralDensity_div_add {γ α lam s : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hs : 0 < s) :
    ∫ r in Set.Ioi (0 : ℝ), spectralDensity γ α lam r / (s + r) =
      1 / (s + lam * (1 + γ * s ^ α)) := by
  let target : ℝ := 1 / (s + lam * (1 + γ * s ^ α))
  let Gs : ℂ := charResolvent γ α lam (s : ℂ)
  have hint_div : IntegrableOn (fun r ↦ spectralDensity γ α lam r / (s + r)) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun r ↦ (1 / s) * spectralDensity γ α lam r) (Set.Ioi 0) :=
      (integrableOn_spectralDensity hγ hα hlam).const_mul (1 / s)
    refine hdom.mono' ?_ ?_
    · simp only [div_eq_mul_inv]
      exact (integrableOn_spectralDensity hγ hα hlam).aestronglyMeasurable.mul
        (continuous_const.add continuous_id).measurable.inv.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := Set.mem_Ioi.mp hr
      have hnn := spectralDensity_nonneg hγ hα hlam hr_pos.le
      rw [Real.norm_of_nonneg (div_nonneg hnn (add_pos hs hr_pos).le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (((inv_le_inv₀ (add_pos hs hr_pos) hs).mpr (by linarith)).trans_eq (one_div s).symm) hnn
  have hcont_f : ContinuousOn (fun ρ ↦ spectralDensity γ α lam ρ / (s + ρ)) (Set.Ici 0) :=
    (continuousOn_spectralDensity_Ici' hγ hα hlam).div
      (continuousOn_const.add continuousOn_id) fun ρ (hρ : 0 ≤ ρ) ↦ (by linarith : 0 < s + ρ).ne'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_f.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0))
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε + lam * γ * ε ^ α) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun ε : ℝ ↦ ε + lam * γ * ε ^ α :=
      continuous_id.add (continuous_const.mul (Real.continuous_rpow_const hα.1.le))
    simpa [Real.zero_rpow hα.1.ne'] using (h1.continuousAt (x := (0 : ℝ))).tendsto
  let R₀ : ℝ := max 1 (max (2 * s) (max (4 * lam) ((4 * lam * γ) ^ (1 - α)⁻¹)))
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let RSeq : ℕ → ℝ := fun n ↦ R₀ + (n : ℝ)
  have htend_ε : Tendsto εSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_R : Tendsto RSeq atTop atTop :=
    tendsto_atTop_add_const_left atTop R₀ tendsto_natCast_atTop_atTop
  have htend_int_R := (intervalIntegral_tendsto_integral_Ioi 0 hint_div tendsto_id).comp htend_R
  have htend_int_ε : Tendsto
      (fun n : ℕ ↦ ∫ ρ in (0 : ℝ)..εSeq n, spectralDensity γ α lam ρ / (s + ρ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa [mul_zero] using htend_ε.const_mul (max M₀ 0))
    have hεn_pos : 0 < εSeq n := by dsimp [εSeq]; positivity
    have hεn_le : εSeq n ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    calc ‖∫ ρ in (0 : ℝ)..εSeq n, spectralDensity γ α lam ρ / (s + ρ)‖
        ≤ max M₀ 0 * |εSeq n - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun ρ hρ ↦ by
            rw [Set.uIoc_of_le hεn_pos.le] at hρ
            exact (hM₀ ρ ⟨hρ.1.le, hρ.2.trans hεn_le⟩).trans (le_max_left _ _)
      _ = max M₀ 0 * εSeq n := by rw [sub_zero, abs_of_pos hεn_pos]
  have htend_diff : Tendsto
      (fun n : ℕ ↦ ∫ ρ in εSeq n..RSeq n, spectralDensity γ α lam ρ / (s + ρ))
      atTop (𝓝 (∫ ρ in Set.Ioi (0 : ℝ), spectralDensity γ α lam ρ / (s + ρ))) := by
    have hsub := htend_int_R.sub htend_int_ε
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hεn_pos : 0 < εSeq n := by dsimp [εSeq]; positivity
    have hεn_le : εSeq n ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hRn_ge : 1 ≤ RSeq n :=
      (le_max_left _ _).trans (by dsimp [RSeq]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hint1 : IntervalIntegrable (fun ρ ↦ spectralDensity γ α lam ρ / (s + ρ))
        volume 0 (εSeq n) :=
      (hcont_f.mono (fun x hx ↦ by
        rw [Set.uIcc_of_le hεn_pos.le] at hx; exact hx.1 :
        Set.uIcc (0 : ℝ) (εSeq n) ⊆ Set.Ici 0)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun ρ ↦ spectralDensity γ α lam ρ / (s + ρ))
        volume (εSeq n) (RSeq n) :=
      (hcont_f.mono (fun x hx ↦ by
        rw [Set.uIcc_of_le (hεn_le.trans hRn_ge)] at hx; exact hεn_pos.le.trans hx.1 :
        Set.uIcc (εSeq n) (RSeq n) ⊆ Set.Ici 0)).intervalIntegrable
    dsimp [Function.comp_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have htend_target : Tendsto
      (fun n : ℕ ↦ ∫ ρ in εSeq n..RSeq n, spectralDensity γ α lam ρ / (s + ρ))
      atTop (𝓝 target) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have herr : Tendsto (fun n : ℕ ↦
        (2 + s * ‖Gs‖) / (RSeq n - s) + εSeq n * (2 / lam + ‖Gs‖) / (s / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 + s * ‖Gs‖) / (RSeq n - s)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := 2 + s * ‖Gs‖)).div_atTop
          (tendsto_atTop_add_const_right atTop (-s) htend_R)
      have h2 : Tendsto (fun n : ℕ ↦ εSeq n * (2 / lam + ‖Gs‖) / (s / 2)) atTop (𝓝 0) := by
        simpa using (htend_ε.mul_const (2 / lam + ‖Gs‖)).div_const (s / 2)
      simpa using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr
    filter_upwards [htend_ε.eventually (gt_mem_nhds (half_pos hs)),
      (hε_lim.comp htend_ε).eventually (ge_mem_nhds (half_pos hlam))] with n hn1 hn2
    rw [Real.norm_eq_abs]
    exact stieltjes_annulus_bound hγ hα hlam hs (by dsimp [εSeq]; positivity) hn1 hn2
      (by dsimp [RSeq]; linarith [Nat.cast_nonneg (α := ℝ) n])
  exact tendsto_nhds_unique htend_diff htend_target

/-- **Unit total mass of the spectral density**: for $\gamma > 0$, $\alpha \in (0, 1)$, and
$\lambda > 0$, $\int_0^\infty b_\alpha(\lambda, r)\,\mathrm{d}r = 1$. -/
theorem integral_spectralDensity_eq_one {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    ∫ r in Set.Ioi (0 : ℝ), spectralDensity γ α lam r = 1 := by
  have hint := integrableOn_spectralDensity hγ hα hlam
  have htend_lhs : Tendsto
      (fun s : ℝ ↦ ∫ r in Set.Ioi (0 : ℝ), s * (spectralDensity γ α lam r / (s + r)))
      atTop (𝓝 (∫ r in Set.Ioi (0 : ℝ), spectralDensity γ α lam r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (spectralDensity γ α lam) ?_ ?_ hint ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
      simp only [div_eq_mul_inv]
      exact (hint.aestronglyMeasurable.mul
        (continuous_const.add continuous_id).measurable.inv.aestronglyMeasurable).const_mul s
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := Set.mem_Ioi.mp hr
      have hnn := spectralDensity_nonneg hγ hα hlam hr_pos.le
      rw [Real.norm_of_nonneg (by positivity)]
      calc s * (spectralDensity γ α lam r / (s + r))
          = (s / (s + r)) * spectralDensity γ α lam r := by ring
        _ ≤ 1 * spectralDensity γ α lam r :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) hnn
        _ = spectralDensity γ α lam r := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := Set.mem_Ioi.mp hr
      have hquot : Tendsto (fun s : ℝ ↦ (1 + r * s⁻¹)⁻¹ * spectralDensity γ α lam r)
          atTop (𝓝 ((1 + r * 0)⁻¹ * spectralDensity γ α lam r)) :=
        (((tendsto_inv_atTop_zero.const_mul r).const_add 1).inv₀ (by norm_num)).mul_const _
      simp only [mul_zero, add_zero, inv_one, one_mul] at hquot
      refine hquot.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have := hs.ne'; have := (add_pos hs hr_pos).ne'; field_simp
  have htend_rhs : Tendsto (fun s : ℝ ↦ s * (1 / (s + lam * (1 + γ * s ^ α))))
      atTop (𝓝 1) := by
    have ha : Tendsto (fun s : ℝ ↦ s ^ (α - 1)) atTop (𝓝 0) := by
      rw [show α - 1 = -(1 - α) by ring]; exact tendsto_rpow_neg_atTop (sub_pos.mpr hα.2)
    have h1 := (((tendsto_inv_atTop_zero.const_mul lam).const_add 1).add
      (ha.const_mul (lam * γ))).inv₀ (by norm_num)
    simp only [mul_zero, add_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [Real.rpow_sub_one hs.ne' α]
    have : 0 < s ^ α := Real.rpow_pos_of_pos hs α
    have : 0 < s + lam * (1 + γ * s ^ α) := by positivity
    have : 0 < s + lam + lam * γ * s ^ α := by linarith
    field_simp; ring
  have heq : (fun s : ℝ ↦
      ∫ r in Set.Ioi (0 : ℝ), s * (spectralDensity γ α lam r / (s + r))) =ᶠ[atTop]
      (fun s : ℝ ↦ s * (1 / (s + lam * (1 + γ * s ^ α)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [integral_const_mul, integral_spectralDensity_div_add hγ hα hlam hs]
  exact tendsto_nhds_unique (htend_lhs.congr' heq) htend_rhs

/-- At $t = 0$, the mode propagator satisfies $B_\alpha(\lambda, 0) = 1$ for $\gamma > 0$,
$\alpha \in (0, 1)$, and $\lambda > 0$. -/
theorem propagator_zero {γ α lam : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) : propagator γ α lam 0 = 1 := by
  rw [propagator_def]
  simpa only [mul_zero, Real.exp_zero, one_mul] using integral_spectralDensity_eq_one hγ hα hlam

/-! ### Positivity, time regularity, derivative bounds, and blow-up at $t = 0$ -/

private lemma setIntegral_Ioi_pos_of_forall_pos {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ))) (hf_pos : ∀ r > 0, 0 < f r) :
    0 < ∫ r in Set.Ioi (0 : ℝ), f r := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hf_int]
  · exact (isOpen_Ioi.measure_pos volume ⟨1, one_pos⟩).trans_le
      (measure_mono fun r hr ↦ ⟨(hf_pos r hr).ne', hr⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact (hf_pos r hr).le

/-- Strict positivity $B_\alpha(\lambda, t) > 0$ for $\gamma > 0$, $\alpha \in (0, 1)$,
$\lambda > 0$, and $t \ge 0$. -/
theorem propagator_pos {γ α lam t : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht : 0 ≤ t) : 0 < propagator γ α lam t := by
  rw [propagator_def]
  exact setIntegral_Ioi_pos_of_forall_pos (integrableOn_exp_neg_mul_spectralDensity hγ hα hlam ht)
    fun r hr ↦ mul_pos (Real.exp_pos _) (spectralDensity_pos hγ hα hlam hr)

/-- Strict upper bound $B_\alpha(\lambda, t) < 1$ for $\gamma > 0$, $\alpha \in (0, 1)$,
$\lambda > 0$, and $t > 0$. -/
theorem propagator_lt_one {γ α lam t : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht : 0 < t) : propagator γ α lam t < 1 := by
  have hint0 := integrableOn_spectralDensity hγ hα hlam
  have hint_t := integrableOn_exp_neg_mul_spectralDensity hγ hα hlam ht.le
  suffices 0 < 1 - propagator γ α lam t by linarith
  rw [← integral_spectralDensity_eq_one hγ hα hlam, propagator_def, ← integral_sub hint0 hint_t]
  refine setIntegral_Ioi_pos_of_forall_pos (hint0.sub hint_t) fun r hr ↦ ?_
  have := Real.exp_lt_one_iff.mpr (by nlinarith : -r * t < 0)
  have := spectralDensity_pos hγ hα hlam hr
  nlinarith

/-- Continuity of $t \mapsto B_\alpha(\lambda, t)$ on $[0, \infty)$ for $\gamma > 0$,
$\alpha \in (0, 1)$, and $\lambda > 0$. -/
theorem continuousOn_propagator_Ici {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) : ContinuousOn (propagator γ α lam) (Set.Ici 0) := by
  intro t₀ _; rw [ContinuousWithinAt, propagator_def]
  have hint0 := integrableOn_spectralDensity hγ hα hlam
  refine tendsto_integral_filter_of_dominated_convergence (spectralDensity γ α lam)
    (Eventually.of_forall fun _ ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hint0.aestronglyMeasurable)
    ?_ hint0 ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    have hnn := spectralDensity_nonneg hγ hα hlam hr_pos.le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) hnn).trans_eq
      (one_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    exact (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds

/-- Bochner integrability of $r \mapsto r e^{-r t} b_\alpha(\lambda, r)$ on $(0, \infty)$ for
$\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and $t > 0$. -/
theorem integrableOn_mul_exp_neg_mul_spectralDensity {γ α lam t : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (ht : 0 < t) :
    IntegrableOn (fun r ↦ r * Real.exp (-r * t) * spectralDensity γ α lam r)
      (Set.Ioi (0 : ℝ)) := by
  have hint0 := integrableOn_spectralDensity hγ hα hlam
  refine (hint0.const_mul (1 / t)).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hint0.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hnn := spectralDensity_nonneg hγ hα hlam (Set.mem_Ioi.mp hr).le
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Set.mem_Ioi.mp hr).le (Real.exp_pos _).le) hnn)]
  exact mul_le_mul_of_nonneg_right (mul_exp_neg_mul_le_inv ht) hnn

/-- Pointwise derivative $\partial_t B_\alpha(\lambda, t) = -\int_0^\infty r e^{-r t}
b_\alpha(\lambda, r)\,\mathrm{d}r$ for $\gamma > 0$, $\alpha \in (0, 1)$, $\lambda > 0$, and
$t > 0$. -/
theorem hasDerivAt_propagator {γ α lam t : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht : 0 < t) :
    HasDerivAt (propagator γ α lam)
      (-(∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r * t) * spectralDensity γ α lam r)) t := by
  have hint0 := integrableOn_spectralDensity hγ hα hlam
  let F : ℝ → ℝ → ℝ := fun τ r ↦ Real.exp (-r * τ) * spectralDensity γ α lam r
  let F' : ℝ → ℝ → ℝ := fun τ r ↦ -(r * Real.exp (-r * τ) * spectralDensity γ α lam r)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun r ↦ (1 / (t / 2)) * spectralDensity γ α lam r) (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun _ ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hint0.aestronglyMeasurable)
    (integrableOn_exp_neg_mul_spectralDensity hγ hα hlam ht.le)
    (((Continuous.aestronglyMeasurable (by fun_prop)).mul hint0.aestronglyMeasurable).neg)
    ?_ (hint0.const_mul (1 / (t / 2))) ?_).2
  · rw [funext (propagator_def γ α lam)]; simpa only [F', integral_neg] using hd
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr τ hτ
    have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    have hnn := spectralDensity_nonneg hγ hα hlam hr_pos.le
    change |(-(r * Real.exp (-r * τ) * spectralDensity γ α lam r))| ≤
      (1 / (t / 2)) * spectralDensity γ α lam r
    rw [abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hr_pos.le (Real.exp_pos _).le) hnn)]
    exact mul_le_mul_of_nonneg_right ((mul_exp_neg_mul_le_inv ((half_pos ht).trans hτ)).trans
      (one_div_le_one_div_of_le (half_pos ht) hτ.le)) hnn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _ τ _
    exact ((((hasDerivAt_id τ).const_mul (-r)).exp).mul_const
      (spectralDensity γ α lam r)).congr_deriv (by dsimp [F']; ring)

/-- Differentiability of $t \mapsto B_\alpha(\lambda, t)$ on $(0, \infty)$ for $\gamma > 0$,
$\alpha \in (0, 1)$, and $\lambda > 0$. -/
theorem differentiableOn_propagator_Ioi {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    DifferentiableOn ℝ (propagator γ α lam) (Set.Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_propagator hγ hα hlam ht).differentiableAt.differentiableWithinAt

/-- Continuity of $t \mapsto \partial_t B_\alpha(\lambda, t)$ on $(0, \infty)$ for $\gamma > 0$,
$\alpha \in (0, 1)$, and $\lambda > 0$. -/
theorem continuousOn_deriv_propagator_Ioi {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    ContinuousOn (deriv (propagator γ α lam)) (Set.Ioi 0) := by
  refine ContinuousOn.congr (fun t₀ (ht₀ : 0 < t₀) ↦ ?_)
    (fun t ht ↦ (hasDerivAt_propagator hγ hα hlam ht).deriv)
  have hint0 := integrableOn_spectralDensity hγ hα hlam
  have hmem : Set.Ioi (t₀ / 2) ∈ 𝓝[Set.Ioi 0] t₀ :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self ht₀))
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun r ↦ (1 / (t₀ / 2)) * spectralDensity γ α lam r)
    (Eventually.of_forall fun _ ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hint0.aestronglyMeasurable)
    ?_ (hint0.const_mul (1 / (t₀ / 2))) ?_).neg
  · filter_upwards [hmem] with t (ht : t₀ / 2 < t)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hnn := spectralDensity_nonneg hγ hα hlam (Set.mem_Ioi.mp hr).le
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg (mul_nonneg (Set.mem_Ioi.mp hr).le
      (Real.exp_pos _).le) hnn)]
    exact mul_le_mul_of_nonneg_right ((mul_exp_neg_mul_le_inv ((half_pos ht₀).trans ht)).trans
      (one_div_le_one_div_of_le (half_pos ht₀) ht.le)) hnn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    exact (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds

/-- Strict negativity $\partial_t B_\alpha(\lambda, t) < 0$ for $\gamma > 0$, $\alpha \in (0, 1)$,
$\lambda > 0$, and $t > 0$. -/
theorem deriv_propagator_neg {γ α lam t : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht : 0 < t) : deriv (propagator γ α lam) t < 0 := by
  rw [(hasDerivAt_propagator hγ hα hlam ht).deriv, neg_lt_zero]
  exact setIntegral_Ioi_pos_of_forall_pos
    (integrableOn_mul_exp_neg_mul_spectralDensity hγ hα hlam ht)
    fun r hr ↦ mul_pos (mul_pos hr (Real.exp_pos _)) (spectralDensity_pos hγ hα hlam hr)

/-- Uniform derivative bound $|\partial_t B_\alpha(\lambda, t)| \le t^{-1}$ for $\gamma > 0$,
$\alpha \in (0, 1)$, $\lambda > 0$, and $t > 0$, independent of $\lambda$. -/
theorem abs_deriv_propagator_le_inv {γ α lam t : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) (ht : 0 < t) :
    |deriv (propagator γ α lam) t| ≤ 1 / t := by
  rw [(hasDerivAt_propagator hγ hα hlam ht).deriv, abs_neg]
  have hint := integrableOn_mul_exp_neg_mul_spectralDensity hγ hα hlam ht
  have hint0 := integrableOn_spectralDensity hγ hα hlam
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
    mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le) (spectralDensity_nonneg hγ hα hlam hr.le))]
  calc (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r * t) * spectralDensity γ α lam r)
      ≤ ∫ r in Set.Ioi (0 : ℝ), (1 / t) * spectralDensity γ α lam r :=
        setIntegral_mono_on hint (hint0.const_mul (1 / t)) measurableSet_Ioi fun r hr ↦
          mul_le_mul_of_nonneg_right (mul_exp_neg_mul_le_inv ht)
            (spectralDensity_nonneg hγ hα hlam hr.le)
    _ = 1 / t := by rw [integral_const_mul, integral_spectralDensity_eq_one hγ hα hlam, mul_one]

/-- Right-hand difference quotient blow-up $\lim_{t \to 0^+} \frac{B_\alpha(\lambda, t) -
B_\alpha(\lambda, 0)}{t} = -\infty$ for $\gamma > 0$, $\alpha \in (0, 1)$, and $\lambda > 0$. -/
theorem tendsto_slope_propagator_zero_atBot {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    Filter.Tendsto (fun t ↦ (propagator γ α lam t - propagator γ α lam 0) / t)
      (𝓝[>] 0) Filter.atBot := by
  rw [Filter.tendsto_atBot]; intro M
  let R₀ : ℝ := max 1 (max (2 * lam) ((2 * lam * γ) ^ (1 - α)⁻¹))
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hsin := sin_pi_pos hα
  let c : ℝ := (γ * lam * Real.sin (α * Real.pi)) / (5 * Real.pi)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hspec_ge : ∀ r ≥ R₀, c * r ^ (α - 2) ≤ spectralDensity γ α lam r := fun r hr ↦ by
    have hr_pos : 0 < r := hR₀_pos.trans_le hr
    have hlam_le : 2 * lam ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
    have hterm_le : 2 * (lam * γ * r ^ α) ≤ r := by
      have := rpow_mul_le_of_inv_rpow_le (by positivity : 0 < 2 * lam * γ) hα
        (((le_max_right _ _).trans (le_max_right _ _)).trans hr)
      linarith
    have hcos_abs : |lam * γ * r ^ α * Real.cos (α * Real.pi)| ≤ r / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < lam * γ * r ^ α)]
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ lam * γ * r ^ α)
        (Real.abs_cos_le_one (α * Real.pi))]
    have hsin_le : lam * γ * r ^ α * Real.sin (α * Real.pi) ≤ r / 2 := by
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ lam * γ * r ^ α)
        (Real.sin_le_one (α * Real.pi))]
    have hden_le : (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
        (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2 ≤ 5 * r ^ 2 := by
      have h1 : (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 ≤ (2 * r) ^ 2 := by
        rw [← sq_abs (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have htri : |-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam| ≤
            r + |lam * γ * r ^ α * Real.cos (α * Real.pi)| + lam := by
          calc |-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam|
              ≤ |-r + lam * γ * r ^ α * Real.cos (α * Real.pi)| + |lam| := abs_add_le _ _
            _ ≤ (|-r| + |lam * γ * r ^ α * Real.cos (α * Real.pi)|) + lam :=
                add_le_add (abs_add_le _ _) (abs_of_pos hlam).le
            _ = r + |lam * γ * r ^ α * Real.cos (α * Real.pi)| + lam := by
                rw [abs_neg, abs_of_pos hr_pos]
        linarith
      have h2 : (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2 ≤ (r / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_le 2
      nlinarith
    have hden_pos : 0 < (-r + lam * γ * r ^ α * Real.cos (α * Real.pi) + lam) ^ 2 +
        (lam * γ * r ^ α * Real.sin (α * Real.pi)) ^ 2 := by
      have := Real.rpow_pos_of_pos hr_pos α; positivity
    rw [spectralDensity_def]
    calc c * r ^ (α - 2)
        = (γ / Real.pi) * (lam * r ^ α * Real.sin (α * Real.pi)) / (5 * r ^ 2) := by
            rw [show α - 2 = α - (2 : ℕ) by norm_num, Real.rpow_sub hr_pos, Real.rpow_natCast]
            dsimp [c]; field_simp [Real.pi_ne_zero, hr_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have htend_A : Tendsto (fun A : ℝ ↦ (c / (2 * α)) * (A ^ α - R₀ ^ α)) atTop atTop :=
    ((tendsto_rpow_atTop hα.1).atTop_add tendsto_const_nhds).const_mul_atTop
      (div_pos hc_pos (mul_pos two_pos hα.1))
  obtain ⟨A, hA_R₀, hA_M⟩ :=
    ((eventually_gt_atTop R₀).and (htend_A.eventually (eventually_ge_atTop (-M)))).exists
  have hA_pos : 0 < A := hR₀_pos.trans hA_R₀
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hA_pos)] with t ht
  have ht_pos : 0 < t := ht.1
  have hdiff_eq : (propagator γ α lam 0 - propagator γ α lam t) / t =
      ∫ r in Set.Ioi (0 : ℝ), ((1 - Real.exp (-r * t)) / t) * spectralDensity γ α lam r := by
    rw [propagator_zero hγ hα hlam, ← integral_spectralDensity_eq_one hγ hα hlam, propagator_def,
      ← integral_sub (integrableOn_spectralDensity hγ hα hlam)
        (integrableOn_exp_neg_mul_spectralDensity hγ hα hlam ht_pos.le), ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [integral_spectralDensity_eq_one hγ hα hlam]
    change (spectralDensity γ α lam r - Real.exp (-r * t) * spectralDensity γ α lam r) / t =
      (1 - Real.exp (-r * t)) / t * spectralDensity γ α lam r
    ring
  have hint_diff : IntegrableOn
      (fun r ↦ ((1 - Real.exp (-r * t)) / t) * spectralDensity γ α lam r) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun r ↦ (spectralDensity γ α lam r -
        Real.exp (-r * t) * spectralDensity γ α lam r) / t) (Set.Ioi 0) :=
      ((integrableOn_spectralDensity hγ hα hlam).sub
        (integrableOn_exp_neg_mul_spectralDensity hγ hα hlam ht_pos.le)).div_const t
    exact h1.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi
  have hsub_set : Set.Ioc R₀ A ⊆ Set.Ioi (0 : ℝ) := fun _ hr ↦ hR₀_pos.trans hr.1
  have hmono1 : (∫ r in Set.Ioc R₀ A, ((1 - Real.exp (-r * t)) / t) * spectralDensity γ α lam r) ≤
      ∫ r in Set.Ioi (0 : ℝ), ((1 - Real.exp (-r * t)) / t) * spectralDensity γ α lam r := by
    refine setIntegral_mono_set hint_diff ?_ (Eventually.of_forall hsub_set)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by nlinarith [mem_Ioi.mp hr]))) ht_pos.le)
      (spectralDensity_nonneg hγ hα hlam (mem_Ioi.mp hr).le)
  have hrpow_int : IntegrableOn (fun r : ℝ ↦ (c / 2) * r ^ (α - 1)) (Set.Ioc R₀ A) :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun r (hr : r ∈ Set.Icc R₀ A) ↦
      Or.inl (hR₀_pos.trans_le hr.1).ne')).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmono2 : (∫ r in Set.Ioc R₀ A, (c / 2) * r ^ (α - 1)) ≤
      ∫ r in Set.Ioc R₀ A, ((1 - Real.exp (-r * t)) / t) * spectralDensity γ α lam r := by
    refine setIntegral_mono_on hrpow_int (hint_diff.mono_set hsub_set) measurableSet_Ioc
      fun r hr ↦ ?_
    have hr_pos : 0 < r := hR₀_pos.trans hr.1
    have hrt_le : r * t ≤ 1 := by
      have h1 : t < 1 / A := ht.2
      have h2 : t * A < 1 := (lt_div_iff₀ hA_pos).mp h1
      have hrA : r ≤ A := hr.2
      have hta : r * t ≤ A * t := mul_le_mul_of_nonneg_right hrA ht_pos.le
      linarith [show A * t = t * A by ring]
    have hexp_ineq : r / 2 ≤ (1 - Real.exp (-r * t)) / t := by
      have h1 : (1 + r * t) * Real.exp (-(r * t)) ≤ 1 := by
        have ha : 1 + r * t ≤ Real.exp (r * t) := by linarith [Real.add_one_le_exp (r * t)]
        calc (1 + r * t) * Real.exp (-(r * t))
            ≤ Real.exp (r * t) * Real.exp (-(r * t)) :=
              mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hrt_nn : 0 ≤ r * t := mul_nonneg hr_pos.le ht_pos.le
      have h1_nn : 0 < 1 + r * t := by linarith
      have hstep1 : r * t * (1 + r * t) ≤ 2 * (r * t) := by nlinarith
      have hstep2 : r * t ≤ (1 - Real.exp (-(r * t))) * (1 + r * t) := by
        linarith [show (1 - Real.exp (-(r * t))) * (1 + r * t) =
          (1 + r * t) - (1 + r * t) * Real.exp (-(r * t)) by ring]
      have h1' : r * t * (1 + r * t) ≤ 2 * (1 - Real.exp (-(r * t))) * (1 + r * t) := by linarith
      have h2 : r * t ≤ 2 * (1 - Real.exp (-r * t)) := by
        rw [show -r * t = -(r * t) by ring]
        exact le_of_mul_le_mul_right h1' h1_nn
      rw [div_le_div_iff₀ two_pos ht_pos]; linarith
    have hc2_nn : 0 ≤ (1 - Real.exp (-r * t)) / t :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) ht_pos.le
    calc (c / 2) * r ^ (α - 1) = (r / 2) * (c * r ^ (α - 2)) := by
          rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hr_pos, Real.rpow_one]; ring
      _ ≤ ((1 - Real.exp (-r * t)) / t) * spectralDensity γ α lam r :=
          mul_le_mul hexp_ineq (hspec_ge r hr.1.le) (mul_nonneg hc_pos.le
            (Real.rpow_nonneg hr_pos.le _)) hc2_nn
  have heval : (∫ r in Set.Ioc R₀ A, (c / 2) * r ^ (α - 1)) = (c / (2 * α)) * (A ^ α - R₀ ^ α) := by
    rw [← intervalIntegral.integral_of_le hA_R₀.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith [hα.1])), sub_add_cancel]
    field_simp [hα.1.ne']
  rw [show (propagator γ α lam t - propagator γ α lam 0) / t =
    -((propagator γ α lam 0 - propagator γ α lam t) / t) by ring, hdiff_eq]
  linarith [hmono1, hmono2, heval]

/-- Non-differentiability of $B_\alpha(\lambda, \cdot)$ from the right at $t = 0$ for
$\gamma > 0$, $\alpha \in (0, 1)$, and $\lambda > 0$. -/
theorem not_differentiableWithinAt_propagator_zero {γ α lam : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    ¬ DifferentiableWithinAt ℝ (propagator γ α lam) (Set.Ici 0) 0 := by
  intro hd
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
  rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm]] at hslope
  have hslope' : Tendsto (fun t ↦ (propagator γ α lam t - propagator γ α lam 0) / t)
      (𝓝[>] 0) (𝓝 (derivWithin (propagator γ α lam) (Set.Ici 0) 0)) :=
    hslope.congr fun t ↦ by simp [slope_def_field]
  exact not_tendsto_atBot_of_tendsto_nhds hslope' (tendsto_slope_propagator_zero_atBot hγ hα hlam)

end Papers.arxiv_2303_10669
