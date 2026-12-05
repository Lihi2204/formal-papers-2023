module

/- Source paper attribution (adapted work):
   Adapted from: Ali Alshawabkeh, Georgios Tzounas, Ángel Molina-García, and Federico Milano,
   "Instantaneous Frequency Estimation in Unbalanced Systems Using Affine Differential Geometry",
   arXiv:2310.12299 (v1), https://arxiv.org/abs/2310.12299.
   Copyright (c) 2023 Ali Alshawabkeh, Georgios Tzounas, Ángel Molina-García, and Federico Milano.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2310_12299.FrequencyEstimation

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Single-Phase Derivative-Quadrature Lift and Frequency Estimation

This module formalizes Section III-B of Alshawabkeh,
Tzounas, Molina-García, and Milano (`arXiv:2310.12299v1`), lifting a scalar single-phase ac voltage
$v : \mathbb{R} \to \mathbb{R}$ to the planar trajectory $\mathbf{v}(t) = (v(t), \dot{v}(t))$ and
proving stationary recovery, orientation erratum witnesses, $C^3$ slow-modulation tracking bounds,
and the concrete benchmark signal bound `\label{eq:single:ex}`.

## Main declarations

- `singlePhaseDerivativeLift`,
  `deriv_singlePhaseDerivativeLift`,
  `deriv2_singlePhaseDerivativeLift`,
  `planarDetForm_singlePhaseDerivativeLift`,
  `planarDetForm_deriv_singlePhaseDerivativeLift`.
- `singlePhaseDerivativeLift_cos`,
  `planarDetForm_singlePhaseDerivativeLift_cos`,
  `planarDetForm_deriv_singlePhaseDerivativeLift_cos`,
  `equiaffineSpeed_singlePhaseStationary`,
  `signedAffineSpeed_singlePhaseStationary`,
  `affineParamCurvature_singlePhaseStationary`,
  `singlePhaseStationary_signedAffineSpeed_counterexample`,
  `affineInstFreq_singlePhaseDerivativeLift_cos`,
  `affineInstFreq_singlePhaseDerivativeLift_sin`.
- `singlePhaseDerivativeLift_mul_cos`,
  `planarDetForm_singlePhaseDerivativeLift_cos_neg_of_slowModulation`,
  `abs_affineInstFreq_singlePhaseDerivativeLift_cos_sub_le`,
  `abs_affineInstFreq_singlePhaseDerivativeLift_sin_sub_le`,
  `abs_affineInstFreq_singlePhaseDerivativeLift_cos_sub_le_of_avg`,
  `planarDetForm_singlePhaseDerivativeLift_singlePhaseCaseSignal_neg`,
  `abs_affineInstFreq_singlePhaseDerivativeLift_singlePhaseCaseSignal_sub_le`.

## Source correspondence

- `freqaffine.tex` (`arXiv:2310.12299v1`):
  - `\label{sub:single}`, `\label{eq:omega_o}`:
    `singlePhaseDerivativeLift`,
    `singlePhaseDerivativeLift_cos`,
    `planarDetForm_singlePhaseDerivativeLift_cos`,
    `planarDetForm_deriv_singlePhaseDerivativeLift_cos`,
    `equiaffineSpeed_singlePhaseStationary`,
    `signedAffineSpeed_singlePhaseStationary`,
    `affineParamCurvature_singlePhaseStationary`,
    `singlePhaseStationary_signedAffineSpeed_counterexample`,
    `affineInstFreq_singlePhaseDerivativeLift_cos`,
    `affineInstFreq_singlePhaseDerivativeLift_sin`.
  - `\label{sub:vt1ph}`, `\label{eq:single:ex}`:
    `deriv_singlePhaseDerivativeLift`,
    `deriv2_singlePhaseDerivativeLift`,
    `planarDetForm_singlePhaseDerivativeLift`,
    `planarDetForm_deriv_singlePhaseDerivativeLift`,
    `singlePhaseDerivativeLift_mul_cos`,
    `planarDetForm_singlePhaseDerivativeLift_cos_neg_of_slowModulation`,
    `abs_affineInstFreq_singlePhaseDerivativeLift_cos_sub_le`,
    `abs_affineInstFreq_singlePhaseDerivativeLift_sin_sub_le`,
    `abs_affineInstFreq_singlePhaseDerivativeLift_cos_sub_le_of_avg`,
    `planarDetForm_singlePhaseDerivativeLift_singlePhaseCaseSignal_neg`,
    `abs_affineInstFreq_singlePhaseDerivativeLift_singlePhaseCaseSignal_sub_le`.

## Formalization Notes

- Statement discrepancy in `\label{eq:sigma_1ph}` and lines 398–408: the
  lift $(v(t), \dot{v}(t)) = (V \cos(\omega_0 t + \theta_0), -\omega_0 V \sin(\omega_0 t +
  \theta_0))$ has $\beta$-amplitude $-\omega_0 V$
  (`singlePhaseDerivativeLift_cos`), giving
  negative planar bracket $[\mathbf{v}, \dot{\mathbf{v}}] = -\omega_0^2 V^2 < 0$
  (`planarDetForm_singlePhaseDerivativeLift_cos`) and negative signed
  affine speed
  $\dot{\sigma} = -((\omega_0 V)^2)^{1/3} < 0$
  (`signedAffineSpeed_singlePhaseStationary`),
  rather than $((\omega_0 V)^2)^{1/3} > 0$, so $\sqrt{\kappa_a}\dot{\sigma} = -\omega_0$ rather
  than $+\omega_0$
  (`singlePhaseStationary_signedAffineSpeed_counterexample`). Using
  unsigned equiaffine speed $|\dot{\sigma}|$
  (`equiaffineSpeed_singlePhaseStationary`) or
  the bracket-ratio formula `affineInstFreq` cancels the orientation sign
  and recovers
  $\omega_0$ identically (`affineInstFreq_singlePhaseDerivativeLift_cos`).
-/

public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2310_12299

open Affine

section SinglePhaseHelpers

@[simp] private lemma vec2_zero (x y : ℝ) : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 0 = x := rfl
@[simp] private lemma vec2_one (x y : ℝ) : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 1 = y := rfl

private lemma ext_fin_two {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma vec2_eq_smul_std (x y : ℝ) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) =
      x • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) + y • !₂[0, 1] :=
  ext_fin_two (by simp) (by simp)

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2)))
      (!₂[f', g'] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [show (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f s • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) + g s • !₂[0, 1] from
        funext fun s ↦ vec2_eq_smul_std (f s) (g s),
    vec2_eq_smul_std f' g']
  exact (hf.smul_const _).add (hg.smul_const _)

private lemma hasDerivAt_of_contDiffAt2 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ⟨((hf.of_le (by norm_num)).differentiableAt one_ne_zero).hasDerivAt,
   ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt⟩

private lemma hasDerivAt_of_contDiffAt3 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 3 f t) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t ∧
      HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) t) t := by
  have hd := hasDerivAt_of_contDiffAt2 (hf.of_le (by norm_num))
  have hf2 : ContDiffAt ℝ 2 (deriv f) t := hf.derivWithin (m := 2) (by norm_num)
  exact ⟨hd.1, hd.2, (hasDerivAt_of_contDiffAt2 hf2).2⟩

private lemma sqrt_ratio_sub_one_le {d₁ d₂ L₁ B : ℝ} (hL1 : 0 < L₁) (hd1_l : L₁ ≤ d₁)
    (hd1_pos : 0 < d₁) (hr_l : 1 / 4 ≤ d₂ / d₁) (hB : |d₂ - 1| + |d₁ - 1| ≤ B) :
    |Real.sqrt (d₂ / d₁) - 1| ≤ (2 / 3) * L₁⁻¹ * B := by
  have hsqrt_lo : 1 / 2 ≤ Real.sqrt (d₂ / d₁) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hr_l
  have hdiff : |d₂ / d₁ - 1| ≤ L₁⁻¹ * B := by
    have hsp : d₂ / d₁ - 1 = ((d₂ - 1) - (d₁ - 1)) / d₁ := by field_simp [hd1_pos.ne']; ring
    rw [hsp, abs_div, abs_of_pos hd1_pos, div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hL1 hd1_l) ((abs_sub _ _).trans hB)
      (abs_nonneg _) (by positivity)
  have hprod : |Real.sqrt (d₂ / d₁) - 1| * (Real.sqrt (d₂ / d₁) + 1) = |d₂ / d₁ - 1| := by
    rw [← abs_of_pos (by positivity : 0 < Real.sqrt (d₂ / d₁) + 1), ← abs_mul,
      show (Real.sqrt (d₂ / d₁) - 1) * (Real.sqrt (d₂ / d₁) + 1) =
        Real.sqrt (d₂ / d₁) ^ 2 - 1 by ring, Real.sq_sqrt (by linarith)]
  have h1 : |Real.sqrt (d₂ / d₁) - 1| * (3 / 2) ≤ |d₂ / d₁ - 1| := by
    have hden : 3 / 2 ≤ Real.sqrt (d₂ / d₁) + 1 := by linarith
    exact (mul_le_mul_of_nonneg_left hden (abs_nonneg _)).trans hprod.le
  have h2 : |Real.sqrt (d₂ / d₁) - 1| ≤ (2 / 3) * |d₂ / d₁ - 1| := by linarith
  have h3 : (2 / 3) * |d₂ / d₁ - 1| ≤ (2 / 3) * (L₁⁻¹ * B) :=
    mul_le_mul_of_nonneg_left hdiff (by norm_num)
  linarith

private lemma affine_phase_derivs {φ : ℝ → ℝ} {ω₀ t : ℝ} (hφ : ContDiffAt ℝ 3 φ t) :
    deriv (fun s ↦ ω₀ * s + φ s) t = ω₀ + deriv φ t ∧
      deriv (deriv (fun s ↦ ω₀ * s + φ s)) t = deriv (deriv φ) t ∧
      deriv (deriv (deriv (fun s ↦ ω₀ * s + φ s))) t = deriv (deriv (deriv φ)) t := by
  have h1 : ∀ {ψ : ℝ → ℝ} {s : ℝ}, ContDiffAt ℝ 2 ψ s →
      deriv (fun r ↦ ω₀ * r + ψ r) s = ω₀ + deriv ψ s := fun {ψ s} hψ ↦
    ((((hasDerivAt_id' s).const_mul ω₀).congr_deriv (by ring)).add
      ((hψ.of_le (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv
  have hd1_ev : deriv (fun s ↦ ω₀ * s + φ s) =ᶠ[𝓝 t] fun s ↦ ω₀ + deriv φ s :=
    (hφ.eventually (by simp)).mono fun s hs ↦ h1 (hs.of_le (by norm_num))
  have hd2_ev : deriv (deriv (fun s ↦ ω₀ * s + φ s)) =ᶠ[𝓝 t] deriv (deriv φ) := by
    filter_upwards [hd1_ev.eventually_nhds, hφ.eventually (by simp)] with s hs1 hsφ
    have h2 := ((hasDerivAt_const s ω₀).add (hasDerivAt_of_contDiffAt2
      (hsφ.of_le (by norm_num))).2).congr_deriv (by ring)
    exact (h2.congr_of_eventuallyEq hs1).deriv
  exact ⟨hd1_ev.eq_of_nhds, hd2_ev.eq_of_nhds, hd2_ev.deriv_eq⟩

end SinglePhaseHelpers

section SinglePhaseDerivativeLift

/-- Single-phase derivative-quadrature lift $t \mapsto (v(t), \dot{v}(t))$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def singlePhaseDerivativeLift (v : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v t, deriv v t]

/-- Definitional equality for `singlePhaseDerivativeLift`. -/
lemma singlePhaseDerivativeLift_def (v : ℝ → ℝ) (t : ℝ) :
    singlePhaseDerivativeLift v t = !₂[v t, deriv v t] := by rfl

@[simp, grind =]
lemma singlePhaseDerivativeLift_apply_zero (v : ℝ → ℝ) (t : ℝ) :
    singlePhaseDerivativeLift v t 0 = v t := by rfl

@[simp, grind =]
lemma singlePhaseDerivativeLift_apply_one (v : ℝ → ℝ) (t : ℝ) :
    singlePhaseDerivativeLift v t 1 = deriv v t := by rfl

/-- First time derivative of `singlePhaseDerivativeLift v` for $C^2$
signals $v$. -/
theorem deriv_singlePhaseDerivativeLift {v : ℝ → ℝ} {t : ℝ} (hv : ContDiffAt ℝ 2 v t) :
    deriv (singlePhaseDerivativeLift v) t = !₂[deriv v t, deriv (deriv v) t] := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_of_contDiffAt2 hv
  exact (hasDerivAt_vec2 hd1 hd2).deriv

/-- Second time derivative of `singlePhaseDerivativeLift v` for $C^3$
signals $v$,
requiring the third derivative $\dddot{v}(t)$. -/
theorem deriv2_singlePhaseDerivativeLift {v : ℝ → ℝ} {t : ℝ} (hv : ContDiffAt ℝ 3 v t) :
    deriv (deriv (singlePhaseDerivativeLift v)) t =
      !₂[deriv (deriv v) t, deriv (deriv (deriv v)) t] := by
  have hev : deriv (singlePhaseDerivativeLift v) =ᶠ[𝓝 t]
      fun s ↦ (!₂[deriv v s, deriv (deriv v) s] : EuclideanSpace ℝ (Fin 2)) :=
    (hv.eventually (by simp)).mono fun _ hs ↦
      deriv_singlePhaseDerivativeLift (hs.of_le (by norm_num))
  obtain ⟨_, hd2, hd3⟩ := hasDerivAt_of_contDiffAt3 hv
  exact ((hasDerivAt_vec2 hd2 hd3).congr_of_eventuallyEq hev).deriv

/-- First planar bracket of `singlePhaseDerivativeLift v` for $C^2$
signals $v$:
$[\mathbf{v}, \dot{\mathbf{v}}] = v(t)\ddot{v}(t) - \dot{v}(t)^2$. -/
theorem planarDetForm_singlePhaseDerivativeLift {v : ℝ → ℝ} {t : ℝ} (hv : ContDiffAt ℝ 2 v t) :
    planarDetForm ![singlePhaseDerivativeLift v t, deriv (singlePhaseDerivativeLift v) t] =
      v t * deriv (deriv v) t - deriv v t ^ 2 := by
  rw [deriv_singlePhaseDerivativeLift hv, planarDetForm_apply,
    singlePhaseDerivativeLift_apply_zero, singlePhaseDerivativeLift_apply_one, vec2_zero, vec2_one]
  ring

/-- Second planar bracket of `singlePhaseDerivativeLift v` for $C^3$
signals $v$:
$[\dot{\mathbf{v}}, \ddot{\mathbf{v}}] = \dot{v}(t)\dddot{v}(t) - \ddot{v}(t)^2$. -/
theorem planarDetForm_deriv_singlePhaseDerivativeLift {v : ℝ → ℝ} {t : ℝ}
    (hv : ContDiffAt ℝ 3 v t) :
    planarDetForm
        ![deriv (singlePhaseDerivativeLift v) t,
          deriv (deriv (singlePhaseDerivativeLift v)) t] =
      deriv v t * deriv (deriv (deriv v)) t - deriv (deriv v) t ^ 2 := by
  rw [deriv_singlePhaseDerivativeLift (hv.of_le (by norm_num)),
    deriv2_singlePhaseDerivativeLift hv, planarDetForm_apply, vec2_zero, vec2_one, vec2_zero,
    vec2_one]
  ring

/-- Identification of the stationary single-phase cosine lift with
`stationaryEllipticVoltage` having negative $\beta$-amplitude $-\omega_0
V$. -/
theorem singlePhaseDerivativeLift_cos (V ω₀ θ₀ t : ℝ) :
    singlePhaseDerivativeLift (fun s ↦ V * Real.cos (ω₀ * s + θ₀)) t =
      stationaryEllipticVoltage V (-ω₀ * V) ω₀ θ₀ t := by
  have hd : deriv (fun s ↦ V * Real.cos (ω₀ * s + θ₀)) t = -ω₀ * V * Real.sin (ω₀ * t + θ₀) :=
    (((((hasDerivAt_id' t).const_mul ω₀).add_const θ₀).cos.const_mul V).congr_deriv
      (by ring)).deriv
  exact ext_fin_two (by simp [singlePhaseDerivativeLift_apply_zero])
    (by simp [singlePhaseDerivativeLift_apply_one, hd])

/-- First bracket of the stationary single-phase cosine lift:
$[\mathbf{v}, \dot{\mathbf{v}}] = -(\omega_0^2 V^2)$. -/
theorem planarDetForm_singlePhaseDerivativeLift_cos (V ω₀ θ₀ t : ℝ) :
    planarDetForm
        ![singlePhaseDerivativeLift (fun s ↦ V * Real.cos (ω₀ * s + θ₀)) t,
          deriv (singlePhaseDerivativeLift (fun s ↦ V * Real.cos (ω₀ * s + θ₀))) t] =
      -(ω₀ ^ 2 * V ^ 2) := by
  rw [funext (singlePhaseDerivativeLift_cos V ω₀ θ₀), planarDetForm_stationaryEllipticVoltage]
  ring

/-- Second bracket of the stationary single-phase cosine lift:
$[\dot{\mathbf{v}}, \ddot{\mathbf{v}}] = -(\omega_0^4 V^2)$. -/
theorem planarDetForm_deriv_singlePhaseDerivativeLift_cos (V ω₀ θ₀ t : ℝ) :
    planarDetForm
        ![deriv (singlePhaseDerivativeLift (fun s ↦ V * Real.cos (ω₀ * s + θ₀))) t,
          deriv (deriv (singlePhaseDerivativeLift (fun s ↦ V * Real.cos (ω₀ * s + θ₀)))) t] =
      -(ω₀ ^ 4 * V ^ 2) := by
  rw [funext (singlePhaseDerivativeLift_cos V ω₀ θ₀),
    planarDetForm_deriv_stationaryEllipticVoltage]
  ring

/-- Unsigned equiaffine speed of the stationary single-phase position trajectory
`stationaryEllipticPosition V (-ω₀ * V) ω₀ θ₀`: $|\dot{\sigma}| = ((\omega_0 V)^2)^{1/3}$. -/
theorem equiaffineSpeed_singlePhaseStationary {V ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0) (t : ℝ) :
    equiaffineSpeed planarDetForm (stationaryEllipticPosition V (-ω₀ * V) ω₀ θ₀) t =
      ((ω₀ * V) ^ 2) ^ ((1 : ℝ) / 3) := by
  rw [equiaffineSpeed_stationaryEllipticPosition hω,
    show ω₀ * V * (-ω₀ * V) = -((ω₀ * V) ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg _)]

/-- Signed affine speed of the stationary single-phase position trajectory
`stationaryEllipticPosition V (-ω₀ * V) ω₀ θ₀`: $\dot{\sigma} = -((\omega_0 V)^2)^{1/3} \le 0$. -/
theorem signedAffineSpeed_singlePhaseStationary {V ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0) (t : ℝ) :
    signedAffineSpeed (stationaryEllipticPosition V (-ω₀ * V) ω₀ θ₀) t =
      -(((ω₀ * V) ^ 2) ^ ((1 : ℝ) / 3)) := by
  rw [signedAffineSpeed_stationaryEllipticPosition hω,
    show ω₀ * V * (-ω₀ * V) = -((ω₀ * V) ^ 2) by ring, Real.signedCbrt_neg,
    Real.signedCbrt_of_nonneg (sq_nonneg _)]

/-- Constant positive affine curvature of the stationary single-phase position trajectory, expressed
in terms of both `signedAffineSpeed` and `equiaffineSpeed`. -/
theorem affineParamCurvature_singlePhaseStationary {V ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0) (hV : V ≠ 0)
    (t : ℝ) :
    affineParamCurvature (stationaryEllipticPosition V (-ω₀ * V) ω₀ θ₀) t =
        -(ω₀ ^ 4 * V ^ 2) /
          signedAffineSpeed (stationaryEllipticPosition V (-ω₀ * V) ω₀ θ₀) t ^ 5 ∧
      affineParamCurvature (stationaryEllipticPosition V (-ω₀ * V) ω₀ θ₀) t =
        (ω₀ ^ 4 * V ^ 2) /
          equiaffineSpeed planarDetForm (stationaryEllipticPosition V (-ω₀ * V) ω₀ θ₀) t ^ 5 := by
  have h1 := affineParamCurvature_stationaryEllipticPosition (θ₀ := θ₀) hω hV
    (mul_ne_zero (neg_ne_zero.mpr hω) hV) t
  rw [show ω₀ ^ 3 * V * (-ω₀ * V) = -(ω₀ ^ 4 * V ^ 2) by ring] at h1
  refine ⟨h1, ?_⟩
  rw [h1, signedAffineSpeed_singlePhaseStationary hω, equiaffineSpeed_singlePhaseStationary hω,
    neg_pow, show (-1 : ℝ) ^ 5 = -1 by norm_num]
  ring

/-- Counterexample witnessing the sign convention slip in `\label{eq:sigma_1ph}` at $V = 12$,
$\omega_0 = \text{`gridOmega`}$, $\theta_0 = 0$: `signedAffineSpeed` is negative rather than
$((\omega_0 V)^2)^{1/3}$, and $\sqrt{\kappa_a}\,\dot{\sigma} \neq \omega_0$. -/
theorem singlePhaseStationary_signedAffineSpeed_counterexample (t : ℝ) :
    let x := stationaryEllipticPosition 12 (-gridOmega * 12) gridOmega 0
    signedAffineSpeed x t ≠ ((gridOmega * 12) ^ 2) ^ ((1 : ℝ) / 3) ∧
      Real.sqrt (affineParamCurvature x t) * signedAffineSpeed x t ≠ gridOmega := by
  intro x
  have hpos : 0 < ((gridOmega * 12) ^ 2) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (sq_pos_of_ne_zero (mul_ne_zero gridOmega_pos.ne' (by norm_num))) _
  refine ⟨by rw [signedAffineSpeed_singlePhaseStationary gridOmega_pos.ne']; linarith, ?_⟩
  rw [sqrt_curvature_mul_signedAffineSpeed_stationaryEllipticPosition_of_neg gridOmega_pos
    (by nlinarith [gridOmega_pos])]
  linarith [gridOmega_pos]

/-- Exact affine frequency recovery $\omega_a = \omega_0$ on stationary single-phase cosines
for $\omega_0 > 0$ and $V \neq 0$. -/
theorem affineInstFreq_singlePhaseDerivativeLift_cos {V ω₀ : ℝ} (hω : 0 < ω₀) (hV : V ≠ 0)
    (θ₀ t : ℝ) :
    affineInstFreq (singlePhaseDerivativeLift (fun s ↦ V * Real.cos (ω₀ * s + θ₀))) t = ω₀ := by
  rw [funext (singlePhaseDerivativeLift_cos V ω₀ θ₀),
    affineInstFreq_stationaryEllipticVoltage hω hV (mul_ne_zero (neg_ne_zero.mpr hω.ne') hV)]

/-- Exact affine frequency recovery $\omega_a = \omega_0$ on stationary single-phase sines
for $\omega_0 > 0$ and $V \neq 0$. -/
theorem affineInstFreq_singlePhaseDerivativeLift_sin {V ω₀ : ℝ} (hω : 0 < ω₀) (hV : V ≠ 0)
    (θ₀ t : ℝ) :
    affineInstFreq (singlePhaseDerivativeLift (fun s ↦ V * Real.sin (ω₀ * s + θ₀))) t = ω₀ := by
  rw [show (fun s ↦ V * Real.sin (ω₀ * s + θ₀)) =
      fun s ↦ V * Real.cos (ω₀ * s + (θ₀ - Real.pi / 2)) from funext fun s ↦ by
        rw [show ω₀ * s + (θ₀ - Real.pi / 2) = (ω₀ * s + θ₀) - Real.pi / 2 by ring,
          Real.cos_sub_pi_div_two]]
  exact affineInstFreq_singlePhaseDerivativeLift_cos hω hV _ t

/-- Explicit component formula for `singlePhaseDerivativeLift` of a
modulated cosine
$v(t) = V(t)\cos\vartheta(t)$ (`\label{sub:vt1ph}`, lines 422–429). -/
theorem singlePhaseDerivativeLift_mul_cos {V ϑ : ℝ → ℝ} {t : ℝ}
    (hV : DifferentiableAt ℝ V t) (hϑ : DifferentiableAt ℝ ϑ t) :
    singlePhaseDerivativeLift (fun s ↦ V s * Real.cos (ϑ s)) t =
      !₂[V t * Real.cos (ϑ t), deriv V t * Real.cos (ϑ t) - V t * deriv ϑ t * Real.sin (ϑ t)] := by
  have hd : deriv (fun s ↦ V s * Real.cos (ϑ s)) t =
      deriv V t * Real.cos (ϑ t) - V t * deriv ϑ t * Real.sin (ϑ t) :=
    ((hV.hasDerivAt.mul hϑ.hasDerivAt.cos).congr_deriv (by ring)).deriv
  exact ext_fin_two (by simp [singlePhaseDerivativeLift_apply_zero])
    (by simp [singlePhaseDerivativeLift_apply_one, hd])

private lemma cos_carrier_derivs {V ϑ : ℝ → ℝ} {t : ℝ}
    (hV : ContDiffAt ℝ 3 V t) (hϑ : ContDiffAt ℝ 3 ϑ t) :
    let v := fun s ↦ V s * Real.cos (ϑ s)
    ContDiffAt ℝ 3 v t ∧
      deriv v t = deriv V t * Real.cos (ϑ t) - V t * deriv ϑ t * Real.sin (ϑ t) ∧
      deriv (deriv v) t =
        (deriv (deriv V) t - V t * deriv ϑ t ^ 2) * Real.cos (ϑ t) -
          (2 * deriv V t * deriv ϑ t + V t * deriv (deriv ϑ) t) * Real.sin (ϑ t) ∧
      deriv (deriv (deriv v)) t =
        (deriv (deriv (deriv V)) t - 3 * deriv V t * deriv ϑ t ^ 2 -
            3 * V t * deriv ϑ t * deriv (deriv ϑ) t) * Real.cos (ϑ t) -
          (3 * deriv (deriv V) t * deriv ϑ t + 3 * deriv V t * deriv (deriv ϑ) t +
            V t * deriv (deriv (deriv ϑ)) t - V t * deriv ϑ t ^ 3) * Real.sin (ϑ t) := by
  intro v
  have hd1_ev : deriv v =ᶠ[𝓝 t]
      fun s ↦ deriv V s * Real.cos (ϑ s) - V s * deriv ϑ s * Real.sin (ϑ s) := by
    filter_upwards [hV.eventually (by simp), hϑ.eventually (by simp)] with s hVs hϑs
    exact ((((hVs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt
      one_ne_zero).hasDerivAt.mul ((hϑs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt
      one_ne_zero).hasDerivAt.cos).congr_deriv (by ring)).deriv
  have hd2_ev : deriv (deriv v) =ᶠ[𝓝 t] fun s ↦
      (deriv (deriv V) s - V s * deriv ϑ s ^ 2) * Real.cos (ϑ s) -
        (2 * deriv V s * deriv ϑ s + V s * deriv (deriv ϑ) s) * Real.sin (ϑ s) := by
    filter_upwards [hd1_ev.eventually_nhds, hV.eventually (by simp),
      hϑ.eventually (by simp)] with s heqs hVs hϑs
    obtain ⟨dV1, dV2⟩ := hasDerivAt_of_contDiffAt2 (hVs.of_le (by norm_num))
    obtain ⟨dϑ1, dϑ2⟩ := hasDerivAt_of_contDiffAt2 (hϑs.of_le (by norm_num))
    exact (((dV2.mul dϑ1.cos).sub ((dV1.mul dϑ2).mul dϑ1.sin)).congr_deriv
      (by simp only [Pi.mul_apply]; ring) |>.congr_of_eventuallyEq heqs).deriv
  have hd3 : deriv (deriv (deriv v)) t =
      (deriv (deriv (deriv V)) t - 3 * deriv V t * deriv ϑ t ^ 2 -
          3 * V t * deriv ϑ t * deriv (deriv ϑ) t) * Real.cos (ϑ t) -
        (3 * deriv (deriv V) t * deriv ϑ t + 3 * deriv V t * deriv (deriv ϑ) t +
          V t * deriv (deriv (deriv ϑ)) t - V t * deriv ϑ t ^ 3) * Real.sin (ϑ t) := by
    obtain ⟨dV1, dV2, dV3⟩ := hasDerivAt_of_contDiffAt3 hV
    obtain ⟨dϑ1, dϑ2, dϑ3⟩ := hasDerivAt_of_contDiffAt3 hϑ
    have hsq : HasDerivAt (fun s ↦ deriv ϑ s ^ 2) (2 * deriv ϑ t * deriv (deriv ϑ) t) t := by
      have hm : HasDerivAt (fun s ↦ deriv ϑ s * deriv ϑ s) (2 * deriv ϑ t * deriv (deriv ϑ) t) t :=
        (dϑ2.mul dϑ2).congr_deriv (by ring)
      simpa only [← sq] using hm
    have hA : HasDerivAt (fun s ↦ deriv (deriv V) s - V s * deriv ϑ s ^ 2)
        (deriv (deriv (deriv V)) t - (deriv V t * deriv ϑ t ^ 2 +
          V t * (2 * deriv ϑ t * deriv (deriv ϑ) t))) t :=
      dV3.sub (dV1.mul hsq)
    have hB : HasDerivAt (fun s ↦ 2 * deriv V s * deriv ϑ s + V s * deriv (deriv ϑ) s)
        (2 * deriv (deriv V) t * deriv ϑ t + 2 * deriv V t * deriv (deriv ϑ) t +
          (deriv V t * deriv (deriv ϑ) t + V t * deriv (deriv (deriv ϑ)) t)) t :=
      (((dV2.const_mul 2).mul dϑ2).add (dV1.mul dϑ3)).congr_deriv (by ring)
    exact (((hA.mul dϑ1.cos).sub (hB.mul dϑ1.sin)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq hd2_ev).deriv
  exact ⟨hV.mul hϑ.cos, hd1_ev.eq_of_nhds, hd2_ev.eq_of_nhds, hd3⟩

private lemma singlePhase_error_bounds {a₁ a₂ a₃ b₂ b₃ s c ε η : ℝ}
    (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 20) (hε40 : ε ≤ 1 / 40)
    (hc1 : |c| ≤ 1) (hs1 : |s| ≤ 1)
    (ha₁ : |a₁| ≤ (40 / 39) * ε) (ha₂ : |a₂| ≤ (1600 / 1521) * ε)
    (ha₃ : |a₃| ≤ (64000 / 59319) * ε)
    (hb₂ : |b₂| ≤ (1600 / 1521) * ε + η) (hb₃ : |b₃| ≤ (64000 / 59319) * ε + η) :
    let e₁ := a₁ * c
    let e₂ := a₂ * c - (2 * a₁ + b₂) * s
    let e₃ := (a₃ - 3 * a₁ - 3 * b₂) * c - (3 * a₂ + 3 * a₁ * b₂ + b₃) * s
    |e₁| ≤ (40 / 39) * ε ∧ |e₂| ≤ (21 / 5) * ε + η ∧ |e₃| ≤ 12 * ε + 4 * η := by
  intro e₁ e₂ e₃
  have he₁ : |e₁| ≤ (40 / 39) * ε := by
    dsimp only [e₁]; rw [abs_mul]
    exact (mul_le_mul ha₁ hc1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have he₂ : |e₂| ≤ (21 / 5) * ε + η := by
    dsimp only [e₂]
    have htri := abs_sub (a₂ * c) ((2 * a₁ + b₂) * s)
    have ht1 : |a₂ * c| ≤ (1600 / 1521) * ε := by
      rw [abs_mul]; exact (mul_le_mul ha₂ hc1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum : |2 * a₁ + b₂| ≤ (2 * (40 / 39) + 1600 / 1521) * ε + η := by
      have := abs_add_le (2 * a₁) b₂; rw [abs_mul, abs_two] at this; linarith
    have ht2 : |(2 * a₁ + b₂) * s| ≤ (2 * (40 / 39) + 1600 / 1521) * ε + η := by
      rw [abs_mul]; exact (mul_le_mul hsum hs1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hcoef : (1600 / 1521 : ℝ) + (2 * (40 / 39) + 1600 / 1521) ≤ 21 / 5 := by norm_num
    have hbnd : (1600 / 1521 + (2 * (40 / 39) + 1600 / 1521)) * ε ≤ (21 / 5) * ε :=
      mul_le_mul_of_nonneg_right hcoef hε0
    linarith
  have he₃ : |e₃| ≤ 12 * ε + 4 * η := by
    dsimp only [e₃]
    have htri := abs_sub ((a₃ - 3 * a₁ - 3 * b₂) * c) ((3 * a₂ + 3 * a₁ * b₂ + b₃) * s)
    have hsA : |a₃ - 3 * a₁ - 3 * b₂| ≤
        (64000 / 59319 + 3 * (40 / 39) + 3 * (1600 / 1521)) * ε + 3 * η := by
      have ha := abs_sub (a₃ - 3 * a₁) (3 * b₂)
      have hb := abs_sub a₃ (3 * a₁)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ha hb; linarith
    have ht1 : |(a₃ - 3 * a₁ - 3 * b₂) * c| ≤
        (64000 / 59319 + 3 * (40 / 39) + 3 * (1600 / 1521)) * ε + 3 * η := by
      rw [abs_mul]; exact (mul_le_mul hsA hc1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hab : |a₁ * b₂| ≤ ((40 / 39) * ε) * ((1600 / 1521) * ε + η) := by
      rw [abs_mul]; exact mul_le_mul ha₁ hb₂ (abs_nonneg _) (by positivity)
    have hε_hi : ε ≤ 1 / 35 := by linarith
    have h1 : ε ^ 2 ≤ (1 / 35) * ε := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hε_hi hε0
    have h2 : ε * η ≤ (1 / 20) * ε := (mul_le_mul_of_nonneg_left hη2 hε0).trans_eq (by ring)
    have hab' : |a₁ * b₂| ≤ ((40 / 39) * (1600 / 1521) * (1 / 35) + (40 / 39) * (1 / 20)) * ε := by
      have hprod_eq : ((40 / 39) * ε) * ((1600 / 1521) * ε + η) =
          (40 / 39) * (1600 / 1521) * ε ^ 2 + (40 / 39) * (ε * η) := by ring
      have hb1 : (40 / 39 : ℝ) * (1600 / 1521) * ε ^ 2 ≤
          (40 / 39) * (1600 / 1521) * ((1 / 35) * ε) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hb2' : (40 / 39 : ℝ) * (ε * η) ≤ (40 / 39) * ((1 / 20) * ε) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hsB : |3 * a₂ + 3 * a₁ * b₂ + b₃| ≤
        (3 * (1600 / 1521) + 64000 / 59319 + 3 * (40 / 39) * (1600 / 1521) * (1 / 35) +
          3 * (40 / 39) * (1 / 20)) * ε + η := by
      have ha := abs_add_le (3 * a₂ + 3 * a₁ * b₂) b₃
      have hb := abs_add_le (3 * a₂) (3 * a₁ * b₂)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hb
      have hc' : |3 * a₁ * b₂| = 3 * |a₁ * b₂| := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have ht2 : |(3 * a₂ + 3 * a₁ * b₂ + b₃) * s| ≤
        (3 * (1600 / 1521) + 64000 / 59319 + 3 * (40 / 39) * (1600 / 1521) * (1 / 35) +
          3 * (40 / 39) * (1 / 20)) * ε + η := by
      rw [abs_mul]; exact (mul_le_mul hsB hs1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hcoef : (64000 / 59319 + 3 * (40 / 39) + 3 * (1600 / 1521) : ℝ) +
        (3 * (1600 / 1521) + 64000 / 59319 + 3 * (40 / 39) * (1600 / 1521) * (1 / 35) +
          3 * (40 / 39) * (1 / 20)) ≤ 12 := by norm_num
    have hbnd : ((64000 / 59319 + 3 * (40 / 39) + 3 * (1600 / 1521)) +
        (3 * (1600 / 1521) + 64000 / 59319 + 3 * (40 / 39) * (1600 / 1521) * (1 / 35) +
          3 * (40 / 39) * (1 / 20))) * ε ≤ 12 * ε :=
      mul_le_mul_of_nonneg_right hcoef hε0
    linarith
  exact ⟨he₁, he₂, he₃⟩

private lemma singlePhase_bracket_bounds {e₁ e₂ e₃ s c ε η : ℝ}
    (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 20) (hε40 : ε ≤ 1 / 40)
    (hc1 : |c| ≤ 1) (hs1 : |s| ≤ 1)
    (he₁_le : |e₁| ≤ (40 / 39) * ε) (he₂_le : |e₂| ≤ (21 / 5) * ε + η)
    (he₃_le : |e₃| ≤ 12 * ε + 4 * η) :
    |-(2 * s * e₁) + e₁ ^ 2 - c * e₂| ≤ 7 * ε + 2 * η ∧
      |-(2 * c * e₂) + e₂ ^ 2 + s * (e₃ - e₁) - e₁ * e₃| ≤ 23 * ε + 7 * η := by
  have hε_hi : ε ≤ 1 / 35 := by linarith
  have h1 : ε ^ 2 ≤ (1 / 35) * ε := by rw [sq]; exact mul_le_mul_of_nonneg_right hε_hi hε0
  have h2 : ε * η ≤ (1 / 20) * ε := (mul_le_mul_of_nonneg_left hη2 hε0).trans_eq (by ring)
  have h3 : η ^ 2 ≤ (1 / 20) * η := by rw [sq]; exact mul_le_mul_of_nonneg_right hη2 hη0
  have hd₁_le : |-(2 * s * e₁) + e₁ ^ 2 - c * e₂| ≤ 7 * ε + 2 * η := by
    have ht1 : |2 * s * e₁| ≤ 2 * (40 / 39) * ε := by
      rw [abs_mul, abs_mul, abs_two]
      have hm := mul_le_mul hs1 he₁_le (abs_nonneg _) zero_le_one
      linarith [show 2 * (1 * ((40 / 39) * ε)) = 2 * (40 / 39) * ε by ring]
    have ht2 : |e₁ ^ 2| ≤ (40 / 39) ^ 2 * ε ^ 2 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) he₁_le 2).trans_eq (by ring)
    have ht3 : |c * e₂| ≤ (21 / 5) * ε + η := by
      rw [abs_mul]; exact (mul_le_mul hc1 he₂_le (abs_nonneg _) zero_le_one).trans_eq (by ring)
    have hε2' : (40 / 39 : ℝ) ^ 2 * ε ^ 2 ≤ (40 / 39) ^ 2 * (1 / 35) * ε := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (40 / 39) ^ 2)
      linarith
    have ha := abs_sub (-(2 * s * e₁) + e₁ ^ 2) (c * e₂)
    have hb := abs_add_le (-(2 * s * e₁)) (e₁ ^ 2)
    rw [abs_neg] at hb
    have hcoef : (2 * (40 / 39) + (40 / 39) ^ 2 * (1 / 35) + 21 / 5 : ℝ) ≤ 7 := by norm_num
    have hbnd : (2 * (40 / 39) + (40 / 39) ^ 2 * (1 / 35) + 21 / 5) * ε ≤ 7 * ε :=
      mul_le_mul_of_nonneg_right hcoef hε0
    linarith
  have hd₂_le : |-(2 * c * e₂) + e₂ ^ 2 + s * (e₃ - e₁) - e₁ * e₃| ≤ 23 * ε + 7 * η := by
    have ht1 : |2 * c * e₂| ≤ 2 * ((21 / 5) * ε + η) := by
      rw [abs_mul, abs_mul, abs_two]
      have hm := mul_le_mul hc1 he₂_le (abs_nonneg _) zero_le_one
      linarith [show 2 * (1 * ((21 / 5) * ε + η)) = 2 * ((21 / 5) * ε + η) by ring]
    have ht2 : |e₂ ^ 2| ≤ ((21 / 5) * ε + η) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) he₂_le 2
    have ht2' : ((21 / 5) * ε + η) ^ 2 ≤
        ((21 / 5) ^ 2 * (1 / 35) + 2 * (21 / 5) * (1 / 20)) * ε + (1 / 20) * η := by
      have hb1 : (21 / 5 : ℝ) ^ 2 * ε ^ 2 ≤ (21 / 5) ^ 2 * ((1 / 35) * ε) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hb2' : 2 * (21 / 5 : ℝ) * (ε * η) ≤ 2 * (21 / 5) * ((1 / 20) * ε) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith [show ((21 / 5) * ε + η) ^ 2 =
        (21 / 5) ^ 2 * ε ^ 2 + 2 * (21 / 5) * (ε * η) + η ^ 2 by ring]
    have ht3 : |s * (e₃ - e₁)| ≤ (12 + 40 / 39) * ε + 4 * η := by
      rw [abs_mul]
      have hd : |e₃ - e₁| ≤ (12 + 40 / 39) * ε + 4 * η := by
        have := abs_sub e₃ e₁; linarith
      exact (mul_le_mul hs1 hd (abs_nonneg _) zero_le_one).trans_eq (by ring)
    have ht4 : |e₁ * e₃| ≤ ((40 / 39) * ε) * (12 * ε + 4 * η) := by
      rw [abs_mul]; exact mul_le_mul he₁_le he₃_le (abs_nonneg _) (by positivity)
    have ht4' : ((40 / 39) * ε) * (12 * ε + 4 * η) ≤
        ((40 / 39) * 12 * (1 / 35) + (40 / 39) * 4 * (1 / 20)) * ε := by
      have hb1 : (40 / 39 : ℝ) * 12 * ε ^ 2 ≤ (40 / 39) * 12 * ((1 / 35) * ε) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hb2' : (40 / 39 : ℝ) * 4 * (ε * η) ≤ (40 / 39) * 4 * ((1 / 20) * ε) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith [show ((40 / 39) * ε) * (12 * ε + 4 * η) =
        (40 / 39) * 12 * ε ^ 2 + (40 / 39) * 4 * (ε * η) by ring]
    have ha := abs_sub (-(2 * c * e₂) + e₂ ^ 2 + s * (e₃ - e₁)) (e₁ * e₃)
    have hb := abs_add_le (-(2 * c * e₂) + e₂ ^ 2) (s * (e₃ - e₁))
    have hc' := abs_add_le (-(2 * c * e₂)) (e₂ ^ 2)
    rw [abs_neg] at hc'
    have hcoef1 : (2 * (21 / 5) + ((21 / 5) ^ 2 * (1 / 35) + 2 * (21 / 5) * (1 / 20)) +
        (12 + 40 / 39) + ((40 / 39) * 12 * (1 / 35) + (40 / 39) * 4 * (1 / 20)) : ℝ) ≤ 23 := by
      norm_num
    have hbnd1 : (2 * (21 / 5) + ((21 / 5) ^ 2 * (1 / 35) + 2 * (21 / 5) * (1 / 20)) +
        (12 + 40 / 39) + ((40 / 39) * 12 * (1 / 35) + (40 / 39) * 4 * (1 / 20))) * ε ≤ 23 * ε :=
      mul_le_mul_of_nonneg_right hcoef1 hε0
    linarith
  exact ⟨hd₁_le, hd₂_le⟩

private lemma singlePhase_sqrt_sub_bound {d₁ d₂ ε η : ℝ}
    (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 20) (hε40 : ε ≤ 1 / 40) (hεη : ε = 0 ∨ η = 0)
    (hd₁_pos : 0 < d₁) (hd₁_le : |d₁ - 1| ≤ 7 * ε + 2 * η)
    (hd₂_le : |d₂ - 1| ≤ 23 * ε + 7 * η) :
    |Real.sqrt (d₂ / d₁) - 1| ≤ (800 / 33) * ε + 10 * η := by
  rcases hεη with rfl | rfl
  · have hd₁_lo' : 9 / 10 ≤ d₁ := by
      have h' := (abs_le.mp hd₁_le).1
      linarith only [h', hη2]
    have hd₁_hi' : d₁ ≤ 11 / 10 := by
      have h' := (abs_le.mp hd₁_le).2
      linarith only [h', hη2]
    have hd₂_lo' : 13 / 20 ≤ d₂ := by
      have h' := (abs_le.mp hd₂_le).1
      linarith only [h', hη2]
    have hr_lo' : 1 / 4 ≤ d₂ / d₁ := by
      rw [le_div_iff₀ hd₁_pos]; linarith only [hd₁_hi', hd₂_lo']
    have hB : |d₂ - 1| + |d₁ - 1| ≤ 9 * η := by linarith only [hd₁_le, hd₂_le]
    have hs := sqrt_ratio_sub_one_le (by norm_num : (0 : ℝ) < 9 / 10) hd₁_lo' hd₁_pos hr_lo' hB
    have h2 : (2 / 3 : ℝ) * (9 / 10)⁻¹ * (9 * η) = (20 / 3) * η := by ring
    linarith only [hs, h2, hη0]
  · have hd₁_lo' : 33 / 40 ≤ d₁ := by
      have h' := (abs_le.mp hd₁_le).1
      linarith only [h', hε40]
    have hd₁_hi' : d₁ ≤ 47 / 40 := by
      have h' := (abs_le.mp hd₁_le).2
      linarith only [h', hε40]
    have hd₂_lo' : 17 / 40 ≤ d₂ := by
      have h' := (abs_le.mp hd₂_le).1
      linarith only [h', hε40]
    have hr_lo' : 1 / 4 ≤ d₂ / d₁ := by
      rw [le_div_iff₀ hd₁_pos]; linarith only [hd₁_hi', hd₂_lo']
    have hB : |d₂ - 1| + |d₁ - 1| ≤ 30 * ε := by linarith only [hd₁_le, hd₂_le]
    have hs :=
      sqrt_ratio_sub_one_le (by norm_num : (0 : ℝ) < 33 / 40) hd₁_lo' hd₁_pos hr_lo' hB
    have h2 : (2 / 3 : ℝ) * (33 / 40)⁻¹ * (30 * ε) = (800 / 33) * ε := by ring
    linarith only [hs, h2]

private lemma singlePhase_cos_core {V φ : ℝ → ℝ} {ω₀ t ε η : ℝ}
    (hV : ContDiffAt ℝ 3 V t) (hφ : ContDiffAt ℝ 3 φ t) (hVt : V t ≠ 0)
    (hωi_pos : 0 < ω₀ + deriv φ t) (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 20)
    (hε40 : ε ≤ 1 / 40) (hεη : ε = 0 ∨ η = 0)
    (hbr1_bound : |deriv V t / ((ω₀ + deriv φ t) * V t)| ≤ (40 / 39) * ε)
    (hbr2_V : |deriv (deriv V) t / ((ω₀ + deriv φ t) ^ 2 * V t)| ≤ (1600 / 1521) * ε)
    (hbr3_V : |deriv (deriv (deriv V)) t / ((ω₀ + deriv φ t) ^ 3 * V t)| ≤ (64000 / 59319) * ε)
    (hb2 : |deriv (deriv φ) t / (ω₀ + deriv φ t) ^ 2| ≤ (1600 / 1521) * ε + η)
    (hb3 : |deriv (deriv (deriv φ)) t / (ω₀ + deriv φ t) ^ 3| ≤ (64000 / 59319) * ε + η) :
    let w := singlePhaseDerivativeLift (fun s ↦ V s * Real.cos (ω₀ * s + φ s))
    let ωi := ω₀ + deriv φ t
    planarDetForm ![w t, deriv w t] < 0 ∧
      |affineInstFreq w t - ωi| ≤ ((800 / 33) * ε + 10 * η) * ωi := by
  intro w ωi
  have hϑ_cd : ContDiffAt ℝ 3 (fun s ↦ ω₀ * s + φ s) t :=
    ((contDiff_const.mul contDiff_id).contDiffAt).add hφ
  obtain ⟨hv_cd, hdv, hddv, hdddv⟩ := cos_carrier_derivs hV hϑ_cd
  obtain ⟨hdϑ, hddϑ, hdddϑ⟩ := affine_phase_derivs hφ
  set a₁ := deriv V t / (ωi * V t)
  set a₂ := deriv (deriv V) t / (ωi ^ 2 * V t)
  set a₃ := deriv (deriv (deriv V)) t / (ωi ^ 3 * V t)
  set b₂ := deriv (deriv φ) t / ωi ^ 2
  set b₃ := deriv (deriv (deriv φ)) t / ωi ^ 3
  set s := Real.sin (ω₀ * t + φ t)
  set c := Real.cos (ω₀ * t + φ t)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hc1 : |c| ≤ 1 := Real.abs_cos_le_one _
  have hs1 : |s| ≤ 1 := Real.abs_sin_le_one _
  set e₁ := a₁ * c
  set e₂ := a₂ * c - (2 * a₁ + b₂) * s
  set e₃ := (a₃ - 3 * a₁ - 3 * b₂) * c - (3 * a₂ + 3 * a₁ * b₂ + b₃) * s
  obtain ⟨he₁_le, he₂_le, he₃_le⟩ := singlePhase_error_bounds hε0 hη0 hη2 hε40 hc1 hs1
    hbr1_bound hbr2_V hbr3_V hb2 hb3
  set v := fun s ↦ V s * Real.cos (ω₀ * s + φ s)
  have hd1_norm : deriv v t / (ωi * V t) = -s + e₁ := by
    rw [hdv, hdϑ]
    have halg : ∀ V₀ V₁ W C S : ℝ, W ≠ 0 → V₀ ≠ 0 →
        (V₁ * C - V₀ * W * S) / (W * V₀) = -S + (V₁ / (W * V₀)) * C := by
      intro V₀ V₁ W C S hW hV₀; field_simp [hW, hV₀]; ring
    exact halg (V t) (deriv V t) ωi c s hωi_pos.ne' hVt
  have hd2_norm : deriv (deriv v) t / (ωi ^ 2 * V t) = -c + e₂ := by
    rw [hddv, hdϑ, hddϑ]
    have halg : ∀ V₀ V₁ V₂ W p₂ C S : ℝ, W ≠ 0 → V₀ ≠ 0 →
        ((V₂ - V₀ * W ^ 2) * C - (2 * V₁ * W + V₀ * p₂) * S) / (W ^ 2 * V₀) =
          -C + ((V₂ / (W ^ 2 * V₀)) * C - (2 * (V₁ / (W * V₀)) + p₂ / W ^ 2) * S) := by
      intro V₀ V₁ V₂ W p₂ C S hW hV₀; field_simp [hW, hV₀]; ring
    exact halg (V t) (deriv V t) (deriv (deriv V) t) ωi (deriv (deriv φ) t) c s
      hωi_pos.ne' hVt
  have hd3_norm : deriv (deriv (deriv v)) t / (ωi ^ 3 * V t) = s + e₃ := by
    rw [hdddv, hdϑ, hddϑ, hdddϑ]
    have halg : ∀ V₀ V₁ V₂ V₃ W p₂ p₃ C S : ℝ, W ≠ 0 → V₀ ≠ 0 →
        ((V₃ - 3 * V₁ * W ^ 2 - 3 * V₀ * W * p₂) * C -
          (3 * V₂ * W + 3 * V₁ * p₂ + V₀ * p₃ - V₀ * W ^ 3) * S) / (W ^ 3 * V₀) =
          S + (((V₃ / (W ^ 3 * V₀)) - 3 * (V₁ / (W * V₀)) - 3 * (p₂ / W ^ 2)) * C -
            (3 * (V₂ / (W ^ 2 * V₀)) + 3 * (V₁ / (W * V₀)) * (p₂ / W ^ 2) + p₃ / W ^ 3) * S) := by
      intro V₀ V₁ V₂ V₃ W p₂ p₃ C S hW hV₀; field_simp [hW, hV₀]; ring
    exact halg (V t) (deriv V t) (deriv (deriv V) t) (deriv (deriv (deriv V)) t) ωi
      (deriv (deriv φ) t) (deriv (deriv (deriv φ)) t) c s hωi_pos.ne' hVt
  set d₁ := -(planarDetForm ![w t, deriv w t]) / (ωi ^ 2 * V t ^ 2)
  set d₂ := -(planarDetForm ![deriv w t, deriv (deriv w) t]) / (ωi ^ 4 * V t ^ 2)
  have hd₁_eq : d₁ - 1 = -(2 * s * e₁) + e₁ ^ 2 - c * e₂ := by
    dsimp only [d₁, w]
    rw [planarDetForm_singlePhaseDerivativeLift (hv_cd.of_le (by norm_num))]
    have hcalc : -(v t * deriv (deriv v) t - deriv v t ^ 2) / (ωi ^ 2 * V t ^ 2) =
        (deriv v t / (ωi * V t)) ^ 2 - (v t / V t) * (deriv (deriv v) t / (ωi ^ 2 * V t)) := by
      field_simp [hωi_pos.ne', hVt]; ring
    rw [hcalc, hd1_norm, hd2_norm, show v t / V t = c by dsimp only [v, c]; field_simp [hVt]]
    calc
      (-s + e₁) ^ 2 - c * (-c + e₂) - 1 =
          (s ^ 2 + c ^ 2 - 1) - (2 * s * e₁) + e₁ ^ 2 - c * e₂ := by ring
      _ = -(2 * s * e₁) + e₁ ^ 2 - c * e₂ := by rw [hsc]; ring
  have hd₂_eq : d₂ - 1 = -(2 * c * e₂) + e₂ ^ 2 + s * (e₃ - e₁) - e₁ * e₃ := by
    dsimp only [d₂, w]
    rw [planarDetForm_deriv_singlePhaseDerivativeLift hv_cd]
    have hcalc : -(deriv v t * deriv (deriv (deriv v)) t - deriv (deriv v) t ^ 2) /
        (ωi ^ 4 * V t ^ 2) =
        (deriv (deriv v) t / (ωi ^ 2 * V t)) ^ 2 -
          (deriv v t / (ωi * V t)) * (deriv (deriv (deriv v)) t / (ωi ^ 3 * V t)) := by
      field_simp [hωi_pos.ne', hVt]; ring
    rw [hcalc, hd1_norm, hd2_norm, hd3_norm]
    calc
      (-c + e₂) ^ 2 - (-s + e₁) * (s + e₃) - 1 =
          (s ^ 2 + c ^ 2 - 1) - (2 * c * e₂) + e₂ ^ 2 + s * (e₃ - e₁) - e₁ * e₃ := by ring
      _ = -(2 * c * e₂) + e₂ ^ 2 + s * (e₃ - e₁) - e₁ * e₃ := by rw [hsc]; ring
  obtain ⟨hd₁_le, hd₂_le⟩ :=
    singlePhase_bracket_bounds hε0 hη0 hη2 hε40 hc1 hs1 he₁_le he₂_le he₃_le
  rw [← hd₁_eq] at hd₁_le
  rw [← hd₂_eq] at hd₂_le
  have hd₁_lo : 7 / 10 ≤ d₁ := by have := (abs_le.mp hd₁_le).1; linarith
  have hd₁_pos : 0 < d₁ := by linarith
  have hbr1_neg : planarDetForm ![w t, deriv w t] < 0 := by
    have hden : 0 < ωi ^ 2 * V t ^ 2 := mul_pos (sq_pos_of_pos hωi_pos) (sq_pos_of_ne_zero hVt)
    have hpos : 0 < -(planarDetForm ![w t, deriv w t]) := by
      have hm := mul_pos hd₁_pos hden
      dsimp only [d₁] at hm
      rwa [div_mul_cancel₀ _ hden.ne'] at hm
    linarith
  refine ⟨hbr1_neg, ?_⟩
  have hratio_eq : planarDetForm ![deriv w t, deriv (deriv w) t] / planarDetForm ![w t, deriv w t] =
      ωi ^ 2 * (d₂ / d₁) := by
    have hden1 : ωi ^ 2 * V t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hωi_pos.ne') (pow_ne_zero 2 hVt)
    have hden2 : ωi ^ 4 * V t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hωi_pos.ne') (pow_ne_zero 2 hVt)
    have hd1_mul : d₁ * (ωi ^ 2 * V t ^ 2) = -planarDetForm ![w t, deriv w t] :=
      div_mul_cancel₀ _ hden1
    have hd2_mul : d₂ * (ωi ^ 4 * V t ^ 2) = -planarDetForm ![deriv w t, deriv (deriv w) t] :=
      div_mul_cancel₀ _ hden2
    rw [div_eq_iff hbr1_neg.ne]
    symm
    calc
      ωi ^ 2 * (d₂ / d₁) * planarDetForm ![w t, deriv w t] =
          -(ωi ^ 2 * (d₂ / d₁) * (-planarDetForm ![w t, deriv w t])) := by ring
      _ = -(ωi ^ 2 * (d₂ / d₁) * (d₁ * (ωi ^ 2 * V t ^ 2))) := by rw [hd1_mul]
      _ = -(d₂ * (ωi ^ 4 * V t ^ 2)) := by
            rw [show ωi ^ 2 * (d₂ / d₁) * (d₁ * (ωi ^ 2 * V t ^ 2)) =
              (d₂ / d₁ * d₁) * (ωi ^ 4 * V t ^ 2) by ring, div_mul_cancel₀ _ hd₁_pos.ne']
      _ = -(-planarDetForm ![deriv w t, deriv (deriv w) t]) := by rw [hd2_mul]
      _ = planarDetForm ![deriv w t, deriv (deriv w) t] := neg_neg _
  have hfreq_eq : affineInstFreq w t = ωi * Real.sqrt (d₂ / d₁) := by
    rw [affineInstFreq_apply, hratio_eq, Real.sqrt_mul (sq_nonneg ωi), Real.sqrt_sq hωi_pos.le]
  have hsqrt_sub : |Real.sqrt (d₂ / d₁) - 1| ≤ (800 / 33) * ε + 10 * η :=
    singlePhase_sqrt_sub_bound hη0 hη2 hε40 hεη hd₁_pos hd₁_le hd₂_le
  rw [hfreq_eq, show ωi * Real.sqrt (d₂ / d₁) - ωi = ωi * (Real.sqrt (d₂ / d₁) - 1) by ring,
    abs_mul, abs_of_pos hωi_pos]
  exact (mul_le_mul_of_nonneg_left hsqrt_sub hωi_pos.le).trans_eq (mul_comm _ _)

private lemma singlePhase_cos_bounds_of_slowModulation {V φ : ℝ → ℝ} {ω₀ t ε : ℝ}
    (hV : ContDiffAt ℝ 3 V t) (hφ : ContDiffAt ℝ 3 φ t)
    (hω : 0 < ω₀) (hVt : V t ≠ 0) (hε0 : 0 ≤ ε) (hε40 : ε ≤ 1 / 40)
    (hdφ : |deriv φ t| ≤ ε * ω₀) (hddφ : |deriv (deriv φ) t| ≤ ε * ω₀ ^ 2)
    (hdddφ : |deriv (deriv (deriv φ)) t| ≤ ε * ω₀ ^ 3)
    (hdV : |deriv V t| ≤ ε * ω₀ * |V t|) (hddV : |deriv (deriv V) t| ≤ ε * ω₀ ^ 2 * |V t|)
    (hdddV : |deriv (deriv (deriv V)) t| ≤ ε * ω₀ ^ 3 * |V t|) :
    let w := singlePhaseDerivativeLift (fun s ↦ V s * Real.cos (ω₀ * s + φ s))
    planarDetForm ![w t, deriv w t] < 0 ∧
      |affineInstFreq w t - (ω₀ + deriv φ t)| ≤ 25 * ε * ω₀ := by
  have hωi_lo : (39 / 40) * ω₀ ≤ ω₀ + deriv φ t := by have := (abs_le.mp hdφ).1; nlinarith
  have hωi_hi : ω₀ + deriv φ t ≤ (41 / 40) * ω₀ := by have := (abs_le.mp hdφ).2; nlinarith
  have hωi_pos : 0 < ω₀ + deriv φ t := by nlinarith
  have hω0_le : ω₀ ≤ (40 / 39) * (ω₀ + deriv φ t) := by linarith
  have hω_sq : ω₀ ^ 2 ≤ (1600 / 1521) * (ω₀ + deriv φ t) ^ 2 := by nlinarith
  have hω_cu : ω₀ ^ 3 ≤ (64000 / 59319) * (ω₀ + deriv φ t) ^ 3 := by nlinarith
  have hbr1 : |deriv V t / ((ω₀ + deriv φ t) * V t)| ≤ (40 / 39) * ε := by
    rw [abs_div, abs_mul, abs_of_pos hωi_pos, div_le_iff₀ (mul_pos hωi_pos (abs_pos.mpr hVt))]
    have h1 : ε * ω₀ * |V t| ≤ ε * ((40 / 39) * (ω₀ + deriv φ t)) * |V t| := by gcongr
    linarith [show ε * ((40 / 39) * (ω₀ + deriv φ t)) * |V t| =
      (40 / 39) * ε * ((ω₀ + deriv φ t) * |V t|) by ring]
  have hbr2 : |deriv (deriv V) t / ((ω₀ + deriv φ t) ^ 2 * V t)| ≤ (1600 / 1521) * ε := by
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hωi_pos),
      div_le_iff₀ (mul_pos (sq_pos_of_pos hωi_pos) (abs_pos.mpr hVt))]
    have h1 : ε * ω₀ ^ 2 * |V t| ≤ ε * ((1600 / 1521) * (ω₀ + deriv φ t) ^ 2) * |V t| := by
      gcongr
    linarith [show ε * ((1600 / 1521) * (ω₀ + deriv φ t) ^ 2) * |V t| =
      (1600 / 1521) * ε * ((ω₀ + deriv φ t) ^ 2 * |V t|) by ring]
  have hbr3 : |deriv (deriv (deriv V)) t / ((ω₀ + deriv φ t) ^ 3 * V t)| ≤
      (64000 / 59319) * ε := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hωi_pos 3),
      div_le_iff₀ (mul_pos (pow_pos hωi_pos 3) (abs_pos.mpr hVt))]
    have h1 : ε * ω₀ ^ 3 * |V t| ≤ ε * ((64000 / 59319) * (ω₀ + deriv φ t) ^ 3) * |V t| := by
      gcongr
    linarith [show ε * ((64000 / 59319) * (ω₀ + deriv φ t) ^ 3) * |V t| =
      (64000 / 59319) * ε * ((ω₀ + deriv φ t) ^ 3 * |V t|) by ring]
  have hb2 : |deriv (deriv φ) t / (ω₀ + deriv φ t) ^ 2| ≤ (1600 / 1521) * ε + 0 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hωi_pos), div_le_iff₀ (sq_pos_of_pos hωi_pos), add_zero]
    have h1 : ε * ω₀ ^ 2 ≤ ε * ((1600 / 1521) * (ω₀ + deriv φ t) ^ 2) := by gcongr
    linarith
  have hb3 : |deriv (deriv (deriv φ)) t / (ω₀ + deriv φ t) ^ 3| ≤ (64000 / 59319) * ε + 0 := by
    rw [abs_div, abs_of_pos (pow_pos hωi_pos 3), div_le_iff₀ (pow_pos hωi_pos 3), add_zero]
    have h1 : ε * ω₀ ^ 3 ≤ ε * ((64000 / 59319) * (ω₀ + deriv φ t) ^ 3) := by gcongr
    linarith
  have hcore := singlePhase_cos_core hV hφ hVt hωi_pos hε0 le_rfl (by norm_num) hε40
    (Or.inr rfl) hbr1 hbr2 hbr3 hb2 hb3
  refine ⟨hcore.1, ?_⟩
  have h1 : ((800 / 33) * ε + 10 * 0) * (ω₀ + deriv φ t) ≤
      ((800 / 33) * ε) * ((41 / 40) * ω₀) := by nlinarith [mul_nonneg hε0 hω.le]
  have h2 : ((800 / 33) * ε) * ((41 / 40) * ω₀) ≤ 25 * ε * ω₀ := by
    have hc : (800 / 33 : ℝ) * (41 / 40) ≤ 25 := by norm_num
    rw [show ((800 / 33) * ε) * ((41 / 40) * ω₀) =
      ((800 / 33 : ℝ) * (41 / 40)) * (ε * ω₀) by ring]
    exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hε0 hω.le)).trans_eq (by ring)
  linarith [hcore.2]

/-- Non-inflectionality (`[v, v'] < 0`) of the single-phase derivative lift on a $C^3$
slow-modulation cosine carrier (`ε ≤ 1 / 40`). -/
theorem planarDetForm_singlePhaseDerivativeLift_cos_neg_of_slowModulation
    {V φ : ℝ → ℝ} {ω₀ t ε : ℝ}
    (hV : ContDiffAt ℝ 3 V t) (hφ : ContDiffAt ℝ 3 φ t)
    (hω : 0 < ω₀) (hVt : V t ≠ 0) (hε0 : 0 ≤ ε) (hε40 : ε ≤ 1 / 40)
    (hdφ : |deriv φ t| ≤ ε * ω₀) (hddφ : |deriv (deriv φ) t| ≤ ε * ω₀ ^ 2)
    (hdddφ : |deriv (deriv (deriv φ)) t| ≤ ε * ω₀ ^ 3)
    (hdV : |deriv V t| ≤ ε * ω₀ * |V t|) (hddV : |deriv (deriv V) t| ≤ ε * ω₀ ^ 2 * |V t|)
    (hdddV : |deriv (deriv (deriv V)) t| ≤ ε * ω₀ ^ 3 * |V t|) :
    planarDetForm
        ![singlePhaseDerivativeLift (fun s ↦ V s * Real.cos (ω₀ * s + φ s)) t,
          deriv (singlePhaseDerivativeLift (fun s ↦ V s * Real.cos (ω₀ * s + φ s))) t] < 0 :=
  (singlePhase_cos_bounds_of_slowModulation hV hφ hω hVt hε0 hε40
    hdφ hddφ hdddφ hdV hddV hdddV).1

/-- **Quantitative $C^3$ slow-modulation tracking bound for single-phase cosine carriers**
(`\label{eq:cond112}`, `ε ≤ 1 / 40`):
$|\omega_a(\mathbf{v})(t) - (\omega_0 + \dot{\varphi}(t))| \le 25\,\varepsilon\,\omega_0$. -/
theorem abs_affineInstFreq_singlePhaseDerivativeLift_cos_sub_le
    {V φ : ℝ → ℝ} {ω₀ t ε : ℝ}
    (hV : ContDiffAt ℝ 3 V t) (hφ : ContDiffAt ℝ 3 φ t)
    (hω : 0 < ω₀) (hVt : V t ≠ 0) (hε0 : 0 ≤ ε) (hε40 : ε ≤ 1 / 40)
    (hdφ : |deriv φ t| ≤ ε * ω₀) (hddφ : |deriv (deriv φ) t| ≤ ε * ω₀ ^ 2)
    (hdddφ : |deriv (deriv (deriv φ)) t| ≤ ε * ω₀ ^ 3)
    (hdV : |deriv V t| ≤ ε * ω₀ * |V t|) (hddV : |deriv (deriv V) t| ≤ ε * ω₀ ^ 2 * |V t|)
    (hdddV : |deriv (deriv (deriv V)) t| ≤ ε * ω₀ ^ 3 * |V t|) :
    |affineInstFreq (singlePhaseDerivativeLift (fun s ↦ V s * Real.cos (ω₀ * s + φ s))) t -
        (ω₀ + deriv φ t)| ≤ 25 * ε * ω₀ :=
  (singlePhase_cos_bounds_of_slowModulation hV hφ hω hVt hε0 hε40
    hdφ hddφ hdddφ hdV hddV hdddV).2

/-- **Quantitative $C^3$ slow-modulation tracking bound for single-phase sine carriers**
(`\label{eq:cond112}`, `ε ≤ 1 / 40`):
$|\omega_a(\mathbf{v})(t) - (\omega_0 + \dot{\varphi}(t))| \le 25\,\varepsilon\,\omega_0$. -/
theorem abs_affineInstFreq_singlePhaseDerivativeLift_sin_sub_le
    {V φ : ℝ → ℝ} {ω₀ t ε : ℝ}
    (hV : ContDiffAt ℝ 3 V t) (hφ : ContDiffAt ℝ 3 φ t)
    (hω : 0 < ω₀) (hVt : V t ≠ 0) (hε0 : 0 ≤ ε) (hε40 : ε ≤ 1 / 40)
    (hdφ : |deriv φ t| ≤ ε * ω₀) (hddφ : |deriv (deriv φ) t| ≤ ε * ω₀ ^ 2)
    (hdddφ : |deriv (deriv (deriv φ)) t| ≤ ε * ω₀ ^ 3)
    (hdV : |deriv V t| ≤ ε * ω₀ * |V t|) (hddV : |deriv (deriv V) t| ≤ ε * ω₀ ^ 2 * |V t|)
    (hdddV : |deriv (deriv (deriv V)) t| ≤ ε * ω₀ ^ 3 * |V t|) :
    |affineInstFreq (singlePhaseDerivativeLift (fun s ↦ V s * Real.sin (ω₀ * s + φ s))) t -
        (ω₀ + deriv φ t)| ≤ 25 * ε * ω₀ := by
  let ψ : ℝ → ℝ := fun s ↦ φ s - Real.pi / 2
  have hsin : (fun s ↦ V s * Real.sin (ω₀ * s + φ s)) =
      fun s ↦ V s * Real.cos (ω₀ * s + ψ s) := funext fun s ↦ by
    dsimp only [ψ]
    rw [show ω₀ * s + (φ s - Real.pi / 2) = (ω₀ * s + φ s) - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  have hψ_cd : ContDiffAt ℝ 3 ψ t := hφ.sub contDiffAt_const
  have hd1 : deriv ψ =ᶠ[𝓝 t] deriv φ := (hφ.eventually (by simp)).mono fun s hs ↦
    (((hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt
      one_ne_zero).hasDerivAt.sub_const (Real.pi / 2)).deriv
  have hd2 : deriv (deriv ψ) =ᶠ[𝓝 t] deriv (deriv φ) :=
    hd1.eventually_nhds.mono fun _ hs ↦ Filter.EventuallyEq.deriv_eq hs
  rw [hsin, ← hd1.eq_of_nhds]
  exact abs_affineInstFreq_singlePhaseDerivativeLift_cos_sub_le hV hψ_cd hω hVt hε0 hε40
    (hd1.eq_of_nhds ▸ hdφ) (hd2.eq_of_nhds ▸ hddφ) (hd2.deriv_eq ▸ hdddφ) hdV hddV hdddV

/-- **Reference-amplitude $C^3$ slow-modulation tracking bound for single-phase cosine carriers**
directly matching `\label{eq:cond112}` normalized by positive average amplitude
$\langle V \rangle > 0$ (`V_avg / 2 ≤ |V t|`, `ε ≤ 1 / 80`):
$|\omega_a(\mathbf{v})(t) - (\omega_0 + \dot{\varphi}(t))| \le 50\,\varepsilon\,\omega_0$. -/
theorem abs_affineInstFreq_singlePhaseDerivativeLift_cos_sub_le_of_avg
    {V φ : ℝ → ℝ} {V_avg ω₀ t ε : ℝ}
    (hV : ContDiffAt ℝ 3 V t) (hφ : ContDiffAt ℝ 3 φ t)
    (hω : 0 < ω₀) (havg : 0 < V_avg) (hlow : V_avg / 2 ≤ |V t|)
    (hε0 : 0 ≤ ε) (hε80 : ε ≤ 1 / 80)
    (hdφ : |deriv φ t| ≤ ε * ω₀) (hddφ : |deriv (deriv φ) t| ≤ ε * ω₀ ^ 2)
    (hdddφ : |deriv (deriv (deriv φ)) t| ≤ ε * ω₀ ^ 3)
    (hdV : |deriv (fun s ↦ V s / V_avg) t| ≤ ε * ω₀)
    (hddV : |deriv (deriv (fun s ↦ V s / V_avg)) t| ≤ ε * ω₀ ^ 2)
    (hdddV : |deriv (deriv (deriv (fun s ↦ V s / V_avg))) t| ≤ ε * ω₀ ^ 3) :
    |affineInstFreq (singlePhaseDerivativeLift (fun s ↦ V s * Real.cos (ω₀ * s + φ s))) t -
        (ω₀ + deriv φ t)| ≤ 50 * ε * ω₀ := by
  have hVt : V t ≠ 0 := abs_pos.mp (by linarith)
  have hdiv1 : ∀ s, deriv (fun r ↦ V r / V_avg) s = deriv V s / V_avg := fun s ↦ by
    rw [show (fun r ↦ V r / V_avg) = fun r ↦ V_avg⁻¹ * V r from funext fun r ↦ div_eq_inv_mul _ _,
      deriv_const_mul_field, div_eq_inv_mul]
  have hdiv2 : ∀ s, deriv (deriv (fun r ↦ V r / V_avg)) s =
      deriv (deriv V) s / V_avg := fun s ↦ by
    rw [funext hdiv1, show (fun r ↦ deriv V r / V_avg) = fun r ↦ V_avg⁻¹ * deriv V r from
      funext fun r ↦ div_eq_inv_mul _ _, deriv_const_mul_field, div_eq_inv_mul]
  have hdiv3 : deriv (deriv (deriv (fun r ↦ V r / V_avg))) t =
      deriv (deriv (deriv V)) t / V_avg := by
    rw [funext hdiv2, show (fun r ↦ deriv (deriv V) r / V_avg) =
      fun r ↦ V_avg⁻¹ * deriv (deriv V) r from funext fun r ↦ div_eq_inv_mul _ _,
      deriv_const_mul_field, div_eq_inv_mul]
  have hbnd : ∀ {x M : ℝ}, 0 ≤ M → |x / V_avg| ≤ M → |x| ≤ (2 * M) * |V t| :=
    fun {x M} hM0 hx ↦ by
      rw [abs_div, abs_of_pos havg, div_le_iff₀ havg] at hx
      have hm := mul_le_mul_of_nonneg_left (by linarith : V_avg ≤ 2 * |V t|) hM0
      linarith
  have hdφ' : |deriv φ t| ≤ (2 * ε) * ω₀ := by nlinarith [mul_nonneg hε0 hω.le]
  have hddφ' : |deriv (deriv φ) t| ≤ (2 * ε) * ω₀ ^ 2 := by
    nlinarith [mul_nonneg hε0 (sq_nonneg ω₀)]
  have hdddφ' : |deriv (deriv (deriv φ)) t| ≤ (2 * ε) * ω₀ ^ 3 := by
    nlinarith [mul_nonneg hε0 (pow_nonneg hω.le 3)]
  have hdV' := hbnd (by positivity) (hdiv1 t ▸ hdV)
  have hddV' := hbnd (by positivity) (hdiv2 t ▸ hddV)
  have hdddV' := hbnd (by positivity) (hdiv3 ▸ hdddV)
  simpa [show 25 * (2 * ε) * ω₀ = 50 * ε * ω₀ by ring] using
    abs_affineInstFreq_singlePhaseDerivativeLift_cos_sub_le hV hφ hω hVt (by positivity)
      (by linarith) hdφ' hddφ' hdddφ'
      (by simpa [mul_assoc] using hdV') (by simpa [mul_assoc] using hddV')
      (by simpa [mul_assoc] using hdddV')

private lemma singlePhaseCasePhase_derivs (t : ℝ) :
    ContDiff ℝ 3 singlePhaseCasePhase ∧
      (∀ s, deriv singlePhaseCasePhase s =
        (1 / 20) * gridOmega * Real.exp (-s) *
          (Real.pi * Real.sin (Real.pi * s) - (1 - Real.cos (Real.pi * s)))) ∧
      (∀ s, deriv (deriv singlePhaseCasePhase) s =
        (1 / 20) * gridOmega * Real.exp (-s) *
          ((Real.pi ^ 2 - 1) * Real.cos (Real.pi * s) -
            2 * Real.pi * Real.sin (Real.pi * s) + 1)) ∧
      deriv (deriv (deriv singlePhaseCasePhase)) t =
        (1 / 20) * gridOmega * Real.exp (-t) *
          (-((3 * Real.pi ^ 2 - 1) * Real.cos (Real.pi * t)) +
            Real.pi * (3 - Real.pi ^ 2) * Real.sin (Real.pi * t) - 1) := by
  have hφ_eq : singlePhaseCasePhase = fun s ↦
      (1 / 20) * gridOmega * Real.exp (-s) * (1 - Real.cos (Real.pi * s)) :=
    funext singlePhaseCasePhase_def
  have hφ_cd : ContDiff ℝ 3 singlePhaseCasePhase := by
    rw [hφ_eq]
    exact (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).mul
      (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hφ_diff : ∀ s, DifferentiableAt ℝ singlePhaseCasePhase s := fun s ↦
    (hφ_cd.contDiffAt (x := s) |>.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt
      one_ne_zero
  have hexp1 : ∀ s, HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := fun s ↦
    (hasDerivAt_neg s).exp.congr_deriv (by ring)
  have hd1 : ∀ s, deriv singlePhaseCasePhase s =
      (1 / 20) * gridOmega * Real.exp (-s) *
        (Real.pi * Real.sin (Real.pi * s) - (1 - Real.cos (Real.pi * s))) := fun s ↦ by
    have h0 := (deriv_singlePhaseCaseTotalPhase s).symm
    have hlin : HasDerivAt (fun r ↦ gridOmega * r) gridOmega s :=
      ((hasDerivAt_id' s).const_mul gridOmega).congr_deriv (by ring)
    have hadd : deriv (fun r ↦ gridOmega * r + singlePhaseCasePhase r) s =
        gridOmega + deriv singlePhaseCasePhase s :=
      (hlin.add (hφ_diff s).hasDerivAt).deriv
    linarith
  have hd2 : ∀ s, deriv (deriv singlePhaseCasePhase) s =
      (1 / 20) * gridOmega * Real.exp (-s) *
        ((Real.pi ^ 2 - 1) * Real.cos (Real.pi * s) - 2 * Real.pi * Real.sin (Real.pi * s) + 1) :=
    fun s ↦ by
      rw [funext hd1]
      have ha : HasDerivAt (fun r ↦ (1 / 20 : ℝ) * gridOmega * Real.exp (-r))
          (-((1 / 20) * gridOmega * Real.exp (-s))) s :=
        ((hexp1 s).const_mul ((1 / 20) * gridOmega)).congr_deriv (by ring)
      have hsin : HasDerivAt (fun r ↦ Real.pi * Real.sin (Real.pi * r))
          (Real.pi ^ 2 * Real.cos (Real.pi * s)) s :=
        (((hasDerivAt_id' s).const_mul Real.pi).sin.const_mul Real.pi).congr_deriv (by ring)
      have hcos : HasDerivAt (fun r ↦ 1 - Real.cos (Real.pi * r))
          (Real.pi * Real.sin (Real.pi * s)) s := by
        have hc0 : HasDerivAt (fun r ↦ Real.cos (Real.pi * r))
            (-Real.pi * Real.sin (Real.pi * s)) s :=
          ((hasDerivAt_id' s).const_mul Real.pi).cos.congr_deriv (by ring)
        exact ((hasDerivAt_const s (1 : ℝ)).sub hc0).congr_deriv (by ring)
      have hb : HasDerivAt
          (fun r ↦ Real.pi * Real.sin (Real.pi * r) - (1 - Real.cos (Real.pi * r)))
          (Real.pi ^ 2 * Real.cos (Real.pi * s) - Real.pi * Real.sin (Real.pi * s)) s :=
        hsin.sub hcos
      exact ((ha.mul hb).congr_deriv (by ring)).deriv
  have hd3 : deriv (deriv (deriv singlePhaseCasePhase)) t =
      (1 / 20) * gridOmega * Real.exp (-t) *
        (-((3 * Real.pi ^ 2 - 1) * Real.cos (Real.pi * t)) +
          Real.pi * (3 - Real.pi ^ 2) * Real.sin (Real.pi * t) - 1) := by
    rw [funext hd2]
    have ha : HasDerivAt (fun r ↦ (1 / 20 : ℝ) * gridOmega * Real.exp (-r))
        (-((1 / 20) * gridOmega * Real.exp (-t))) t :=
      ((hexp1 t).const_mul ((1 / 20) * gridOmega)).congr_deriv (by ring)
    have hcos : HasDerivAt (fun r ↦ (Real.pi ^ 2 - 1) * Real.cos (Real.pi * r))
        (-((Real.pi ^ 2 - 1) * Real.pi * Real.sin (Real.pi * t))) t :=
      (((hasDerivAt_id' t).const_mul Real.pi).cos.const_mul (Real.pi ^ 2 - 1)).congr_deriv (by ring)
    have hsin : HasDerivAt (fun r ↦ 2 * Real.pi * Real.sin (Real.pi * r))
        (2 * Real.pi ^ 2 * Real.cos (Real.pi * t)) t :=
      (((hasDerivAt_id' t).const_mul Real.pi).sin.const_mul (2 * Real.pi)).congr_deriv (by ring)
    have hb : HasDerivAt
        (fun r ↦ (Real.pi ^ 2 - 1) * Real.cos (Real.pi * r) -
          2 * Real.pi * Real.sin (Real.pi * r) + 1)
        (-((Real.pi ^ 2 - 1) * Real.pi * Real.sin (Real.pi * t)) -
          2 * Real.pi ^ 2 * Real.cos (Real.pi * t)) t :=
      ((hcos.sub hsin).add_const 1).congr_deriv (by ring)
    exact ((ha.mul hb).congr_deriv (by ring)).deriv
  exact ⟨hφ_cd, hd1, hd2, hd3⟩

private lemma singlePhaseCasePhase_ωi_bounds {t : ℝ} (ht : 0 ≤ t) :
    (3 / 4) * gridOmega ≤ gridOmega + deriv singlePhaseCasePhase t ∧
      gridOmega + deriv singlePhaseCasePhase t ≤ (5 / 4) * gridOmega := by
  obtain ⟨_, hd1, _, _⟩ := singlePhaseCasePhase_derivs t
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht])
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hs1 : |Real.sin (Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
  have hωi_hi : gridOmega + deriv singlePhaseCasePhase t ≤ (5 / 4) * gridOmega := by
    rw [hd1 t]
    have hps : Real.pi * Real.sin (Real.pi * t) ≤ 4 := by
      have h' : |Real.pi * Real.sin (Real.pi * t)| ≤ 4 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        exact (mul_le_mul hpi4.le hs1 (abs_nonneg _) (by positivity)).trans_eq (mul_one 4)
      exact (abs_le.mp h').2
    have h1c : 0 ≤ 1 - Real.cos (Real.pi * t) := by
      linarith only [Real.cos_le_one (Real.pi * t)]
    have hmul : Real.exp (-t) * (Real.pi * Real.sin (Real.pi * t) -
        (1 - Real.cos (Real.pi * t))) ≤ 1 * 4 := by nlinarith only [hexp_pos, hexp_le, hps, h1c]
    nlinarith only [hmul, gridOmega_pos]
  have hωi_34 : (3 / 4) * gridOmega ≤ gridOmega + deriv singlePhaseCasePhase t := by
    rw [hd1 t]
    have hcs : (Real.pi * Real.sin (Real.pi * t) + Real.cos (Real.pi * t)) ^ 2 ≤ (7 / 2) ^ 2 := by
      have h1 : (Real.pi * Real.sin (Real.pi * t) + Real.cos (Real.pi * t)) ^ 2 ≤
          (Real.pi ^ 2 + 1) * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) := by
        nlinarith only [sq_nonneg (Real.pi * Real.cos (Real.pi * t) - Real.sin (Real.pi * t))]
      rw [Real.sin_sq_add_cos_sq, mul_one] at h1
      have hpi32 : Real.pi < 33 / 10 := by linarith only [Real.pi_lt_d2]
      nlinarith only [h1, Real.pi_pos, hpi32]
    have hcs_abs : |Real.pi * Real.sin (Real.pi * t) + Real.cos (Real.pi * t)| ≤ 7 / 2 := by
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 2)]
      exact sq_le_sq.mp hcs
    have hcs_lo : -(7 / 2 : ℝ) ≤ Real.pi * Real.sin (Real.pi * t) + Real.cos (Real.pi * t) :=
      (abs_le.mp hcs_abs).1
    have hlo : -5 ≤ Real.pi * Real.sin (Real.pi * t) - (1 - Real.cos (Real.pi * t)) := by
      linarith only [hcs_lo]
    have hmul : -5 ≤ Real.exp (-t) *
        (Real.pi * Real.sin (Real.pi * t) - (1 - Real.cos (Real.pi * t))) := by
      rcases le_or_gt 0 (Real.pi * Real.sin (Real.pi * t) - (1 - Real.cos (Real.pi * t))) with h | h
      · linarith only [mul_nonneg hexp_pos.le h]
      · nlinarith only [hexp_pos, hexp_le, hlo, h]
    nlinarith only [hmul, gridOmega_pos]
  exact ⟨hωi_34, hωi_hi⟩

private lemma singlePhaseCasePhase_bounds {t : ℝ} (ht : 0 ≤ t) :
    (3 / 4) * gridOmega ≤ gridOmega + deriv singlePhaseCasePhase t ∧
      gridOmega + deriv singlePhaseCasePhase t ≤ (5 / 4) * gridOmega ∧
      |deriv (deriv singlePhaseCasePhase) t / (gridOmega + deriv singlePhaseCasePhase t) ^ 2| ≤
        (1 / 125) * Real.exp (-t) ∧
      |deriv (deriv (deriv singlePhaseCasePhase)) t /
        (gridOmega + deriv singlePhaseCasePhase t) ^ 3| ≤ (1 / 125) * Real.exp (-t) := by
  obtain ⟨_, _, hd2, hd3⟩ := singlePhaseCasePhase_derivs t
  obtain ⟨hωi_34, hωi_hi⟩ := singlePhaseCasePhase_ωi_bounds ht
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hc1 : |Real.cos (Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
  have hs1 : |Real.sin (Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
  have htrig2 : |(Real.pi ^ 2 - 1) * Real.cos (Real.pi * t) - 2 * Real.pi * Real.sin (Real.pi * t) +
      1| ≤ 26 := by
    have h1p : 0 ≤ Real.pi ^ 2 - 1 := by nlinarith only [hpi3]
    have ha : |(Real.pi ^ 2 - 1) * Real.cos (Real.pi * t)| ≤ 17 := by
      rw [abs_mul, abs_of_nonneg h1p]
      have hpi_sq : Real.pi ^ 2 - 1 ≤ 17 := by nlinarith only [hpi3, hpi4]
      exact (mul_le_mul hpi_sq hc1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hb : |2 * Real.pi * Real.sin (Real.pi * t)| ≤ 8 := by
      rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      have h2pi : 2 * Real.pi ≤ 8 := by linarith only [hpi4]
      exact (mul_le_mul h2pi hs1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have h1 := abs_add_le ((Real.pi ^ 2 - 1) * Real.cos (Real.pi * t) -
      2 * Real.pi * Real.sin (Real.pi * t)) 1
    have h2 := abs_sub ((Real.pi ^ 2 - 1) * Real.cos (Real.pi * t))
      (2 * Real.pi * Real.sin (Real.pi * t))
    rw [abs_one] at h1; linarith only [h1, h2, ha, hb]
  have htrig3 : |-((3 * Real.pi ^ 2 - 1) * Real.cos (Real.pi * t)) +
      Real.pi * (3 - Real.pi ^ 2) * Real.sin (Real.pi * t) - 1| ≤ 103 := by
    have h13p : 0 ≤ 3 * Real.pi ^ 2 - 1 := by nlinarith only [hpi3]
    have ha : |-((3 * Real.pi ^ 2 - 1) * Real.cos (Real.pi * t))| ≤ 49 := by
      rw [abs_neg, abs_mul, abs_of_nonneg h13p]
      have hpi_sq : 3 * Real.pi ^ 2 - 1 ≤ 49 := by nlinarith only [hpi3, hpi4]
      exact (mul_le_mul hpi_sq hc1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hb : |Real.pi * (3 - Real.pi ^ 2) * Real.sin (Real.pi * t)| ≤ 52 := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      have h3p : |3 - Real.pi ^ 2| ≤ 13 := by
        rw [abs_le]; exact ⟨by nlinarith only [hpi3, hpi4], by nlinarith only [hpi3]⟩
      have hm1 : Real.pi * |3 - Real.pi ^ 2| ≤ 52 := by nlinarith only [hpi3, hpi4, h3p]
      have hm2 : Real.pi * |3 - Real.pi ^ 2| * |Real.sin (Real.pi * t)| ≤
          Real.pi * |3 - Real.pi ^ 2| * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
      linarith only [hm1, hm2]
    have h1 := abs_sub (-((3 * Real.pi ^ 2 - 1) * Real.cos (Real.pi * t)) +
      Real.pi * (3 - Real.pi ^ 2) * Real.sin (Real.pi * t)) 1
    have h2 := abs_add_le (-((3 * Real.pi ^ 2 - 1) * Real.cos (Real.pi * t)))
      (Real.pi * (3 - Real.pi ^ 2) * Real.sin (Real.pi * t))
    rw [abs_one] at h1; linarith only [h1, h2, ha, hb]
  have hωi_pos : 0 < gridOmega + deriv singlePhaseCasePhase t := by
    linarith only [hωi_34, gridOmega_pos]
  have h314 : (314 : ℝ) < gridOmega := by
    rw [gridOmega_def]; linarith only [Real.pi_gt_d2]
  have hsq_ωi :
      (3 / 4 : ℝ) ^ 2 * gridOmega ^ 2 ≤ (gridOmega + deriv singlePhaseCasePhase t) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 4) * gridOmega) hωi_34 2
    linarith only [hpow, show ((3 / 4 : ℝ) * gridOmega) ^ 2 = (3 / 4) ^ 2 * gridOmega ^ 2 by ring]
  have hcu_ωi :
      (3 / 4 : ℝ) ^ 3 * gridOmega ^ 3 ≤ (gridOmega + deriv singlePhaseCasePhase t) ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 4) * gridOmega) hωi_34 3
    linarith only [hpow, show ((3 / 4 : ℝ) * gridOmega) ^ 3 = (3 / 4) ^ 3 * gridOmega ^ 3 by ring]
  have hb2 :
      |deriv (deriv singlePhaseCasePhase) t / (gridOmega + deriv singlePhaseCasePhase t) ^ 2| ≤
        (1 / 125) * Real.exp (-t) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hωi_pos), div_le_iff₀ (sq_pos_of_pos hωi_pos),
      hd2 t, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
      abs_of_pos gridOmega_pos, abs_of_pos hexp_pos]
    have h1 : (1 / 20 : ℝ) * gridOmega * Real.exp (-t) *
        |(Real.pi ^ 2 - 1) * Real.cos (Real.pi * t) - 2 * Real.pi * Real.sin (Real.pi * t) + 1| ≤
        (1 / 20) * gridOmega * Real.exp (-t) * 26 :=
      mul_le_mul_of_nonneg_left htrig2 (by positivity)
    have hg : 314 * gridOmega ≤ gridOmega ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right h314.le gridOmega_pos.le
    have h2 : (13 / 10 : ℝ) * gridOmega ≤ (1 / 125) * ((3 / 4 : ℝ) ^ 2 * gridOmega ^ 2) := by
      calc
        (13 / 10 : ℝ) * gridOmega ≤ (1 / 125 : ℝ) * (3 / 4) ^ 2 * (314 * gridOmega) := by
          have hc : (13 / 10 : ℝ) ≤ (1 / 125 : ℝ) * (3 / 4) ^ 2 * 314 := by norm_num
          exact (mul_le_mul_of_nonneg_right hc gridOmega_pos.le).trans_eq (by ring)
        _ ≤ (1 / 125 : ℝ) * (3 / 4) ^ 2 * gridOmega ^ 2 :=
          mul_le_mul_of_nonneg_left hg (by norm_num)
        _ = (1 / 125) * ((3 / 4 : ℝ) ^ 2 * gridOmega ^ 2) := by ring
    have h2' : (13 / 10 : ℝ) * gridOmega ≤
        (1 / 125) * (gridOmega + deriv singlePhaseCasePhase t) ^ 2 := by
      linarith only [h2, hsq_ωi]
    have h3 : (1 / 20 : ℝ) * gridOmega * Real.exp (-t) * 26 ≤
        (1 / 125 : ℝ) * Real.exp (-t) * (gridOmega + deriv singlePhaseCasePhase t) ^ 2 := by
      calc
        (1 / 20 : ℝ) * gridOmega * Real.exp (-t) * 26 =
            ((13 / 10 : ℝ) * gridOmega) * Real.exp (-t) := by ring
        _ ≤ ((1 / 125) * (gridOmega + deriv singlePhaseCasePhase t) ^ 2) * Real.exp (-t) := by
              gcongr
        _ = (1 / 125 : ℝ) * Real.exp (-t) * (gridOmega + deriv singlePhaseCasePhase t) ^ 2 := by
              ring
    linarith only [h1, h3]
  have hb3 : |deriv (deriv (deriv singlePhaseCasePhase)) t /
      (gridOmega + deriv singlePhaseCasePhase t) ^ 3| ≤ (1 / 125) * Real.exp (-t) := by
    rw [abs_div, abs_of_pos (pow_pos hωi_pos 3), div_le_iff₀ (pow_pos hωi_pos 3),
      hd3, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
      abs_of_pos gridOmega_pos, abs_of_pos hexp_pos]
    have h1 : (1 / 20 : ℝ) * gridOmega * Real.exp (-t) *
        |-((3 * Real.pi ^ 2 - 1) * Real.cos (Real.pi * t)) +
          Real.pi * (3 - Real.pi ^ 2) * Real.sin (Real.pi * t) - 1| ≤
        (1 / 20) * gridOmega * Real.exp (-t) * 103 :=
      mul_le_mul_of_nonneg_left htrig3 (by positivity)
    have hg2 : (314 : ℝ) ^ 2 ≤ gridOmega ^ 2 := pow_le_pow_left₀ (by norm_num) h314.le 2
    have hg3 : (314 : ℝ) ^ 2 * gridOmega ≤ gridOmega ^ 3 := by
      rw [show gridOmega ^ 3 = gridOmega ^ 2 * gridOmega by ring]
      exact mul_le_mul_of_nonneg_right hg2 gridOmega_pos.le
    have h2 : (103 / 20 : ℝ) * gridOmega ≤ (1 / 125) * ((3 / 4 : ℝ) ^ 3 * gridOmega ^ 3) := by
      calc
        (103 / 20 : ℝ) * gridOmega ≤
            (1 / 125 : ℝ) * (3 / 4) ^ 3 * ((314 : ℝ) ^ 2 * gridOmega) := by
          have hc : (103 / 20 : ℝ) ≤ (1 / 125 : ℝ) * (3 / 4) ^ 3 * (314 : ℝ) ^ 2 := by norm_num
          exact (mul_le_mul_of_nonneg_right hc gridOmega_pos.le).trans_eq (by ring)
        _ ≤ (1 / 125 : ℝ) * (3 / 4) ^ 3 * gridOmega ^ 3 :=
          mul_le_mul_of_nonneg_left hg3 (by norm_num)
        _ = (1 / 125) * ((3 / 4 : ℝ) ^ 3 * gridOmega ^ 3) := by ring
    have h2' : (103 / 20 : ℝ) * gridOmega ≤
        (1 / 125) * (gridOmega + deriv singlePhaseCasePhase t) ^ 3 := by
      linarith only [h2, hcu_ωi]
    have h3 : (1 / 20 : ℝ) * gridOmega * Real.exp (-t) * 103 ≤
        (1 / 125 : ℝ) * Real.exp (-t) * (gridOmega + deriv singlePhaseCasePhase t) ^ 3 := by
      calc
        (1 / 20 : ℝ) * gridOmega * Real.exp (-t) * 103 =
            ((103 / 20 : ℝ) * gridOmega) * Real.exp (-t) := by ring
        _ ≤ ((1 / 125) * (gridOmega + deriv singlePhaseCasePhase t) ^ 3) * Real.exp (-t) := by
              gcongr
        _ = (1 / 125 : ℝ) * Real.exp (-t) * (gridOmega + deriv singlePhaseCasePhase t) ^ 3 := by
              ring
    linarith only [h1, h3]
  exact ⟨hωi_34, hωi_hi, hb2, hb3⟩

private lemma singlePhaseCaseSignal_core {t : ℝ} (ht : 0 ≤ t) :
    planarDetForm
        ![singlePhaseDerivativeLift singlePhaseCaseSignal t,
          deriv (singlePhaseDerivativeLift singlePhaseCaseSignal) t] < 0 ∧
      |affineInstFreq (singlePhaseDerivativeLift singlePhaseCaseSignal) t -
          deriv (fun s ↦ gridOmega * s + singlePhaseCasePhase s) t| ≤
        (1 / 10) * gridOmega * Real.exp (-t) := by
  obtain ⟨hφ_cd, _, _, _⟩ := singlePhaseCasePhase_derivs t
  obtain ⟨hωi_34, hωi_hi, hb2, hb3⟩ := singlePhaseCasePhase_bounds ht
  have hφ_diff : DifferentiableAt ℝ singlePhaseCasePhase t :=
    (hφ_cd.contDiffAt (x := t) |>.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt
      one_ne_zero
  have hωi_pos : 0 < gridOmega + deriv singlePhaseCasePhase t := by
    linarith only [hωi_34, gridOmega_pos]
  let η : ℝ := (1 / 125 : ℝ) * Real.exp (-t)
  have hη0 : 0 ≤ η := by positivity
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht])
  have hη20 : η ≤ 1 / 20 := by
    have hle : (1 / 125 : ℝ) * Real.exp (-t) ≤ (1 / 125) * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    exact hle.trans (by norm_num)
  let ψ : ℝ → ℝ := fun s ↦ singlePhaseCasePhase s - Real.pi / 2
  have hsin : singlePhaseCaseSignal = fun s ↦ 12 * Real.cos (gridOmega * s + ψ s) :=
    funext fun s ↦ by
      rw [singlePhaseCaseSignal_def]; dsimp only [ψ]
      rw [show gridOmega * s + (singlePhaseCasePhase s - Real.pi / 2) =
          (gridOmega * s + singlePhaseCasePhase s) - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two]
  have hψ_cd : ContDiffAt ℝ 3 ψ t := hφ_cd.contDiffAt.sub contDiffAt_const
  have hd1ψ : deriv ψ =ᶠ[𝓝 t] deriv singlePhaseCasePhase := (hφ_cd.contDiffAt.eventually
    (by simp)).mono fun s hs ↦ (((hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt
      one_ne_zero).hasDerivAt.sub_const (Real.pi / 2)).deriv
  have hd2ψ : deriv (deriv ψ) =ᶠ[𝓝 t] deriv (deriv singlePhaseCasePhase) :=
    hd1ψ.eventually_nhds.mono fun _ hs ↦ Filter.EventuallyEq.deriv_eq hs
  have hz1 : |deriv (fun _ : ℝ ↦ (12 : ℝ)) t / ((gridOmega + deriv ψ t) * 12)| ≤
      (40 / 39) * 0 := by rw [deriv_const, zero_div, abs_zero, mul_zero]
  have hz2 : |deriv (deriv (fun _ : ℝ ↦ (12 : ℝ))) t / ((gridOmega + deriv ψ t) ^ 2 * 12)| ≤
      (1600 / 1521) * 0 := by
    have h01 : deriv (fun _ : ℝ ↦ (12 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [h01, deriv_const, zero_div, abs_zero, mul_zero]
  have hz3 : |deriv (deriv (deriv (fun _ : ℝ ↦ (12 : ℝ)))) t /
      ((gridOmega + deriv ψ t) ^ 3 * 12)| ≤ (64000 / 59319) * 0 := by
    have h01 : deriv (fun _ : ℝ ↦ (12 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    have h02 : deriv (deriv (fun _ : ℝ ↦ (12 : ℝ))) = fun _ ↦ 0 := by
      rw [h01]; exact funext fun _ ↦ deriv_const _ _
    rw [h02, deriv_const, zero_div, abs_zero, mul_zero]
  have hωi_pos' : 0 < gridOmega + deriv ψ t := by rw [hd1ψ.eq_of_nhds]; exact hωi_pos
  have hb2' : |deriv (deriv ψ) t / (gridOmega + deriv ψ t) ^ 2| ≤ (1600 / 1521) * 0 + η := by
    rw [hd1ψ.eq_of_nhds, hd2ψ.eq_of_nhds, mul_zero, zero_add]; exact hb2
  have hb3' : |deriv (deriv (deriv ψ)) t / (gridOmega + deriv ψ t) ^ 3| ≤
      (64000 / 59319) * 0 + η := by
    rw [hd1ψ.eq_of_nhds, hd2ψ.deriv_eq, mul_zero, zero_add]; exact hb3
  have hcore :
      planarDetForm ![singlePhaseDerivativeLift (fun s ↦ 12 * Real.cos (gridOmega * s + ψ s)) t,
          deriv (singlePhaseDerivativeLift (fun s ↦ 12 * Real.cos (gridOmega * s + ψ s))) t] < 0 ∧
        |affineInstFreq (singlePhaseDerivativeLift (fun s ↦ 12 * Real.cos (gridOmega * s + ψ s)))
            t - (gridOmega + deriv ψ t)| ≤
          ((800 / 33) * 0 + 10 * η) * (gridOmega + deriv ψ t) :=
    singlePhase_cos_core (V := fun _ ↦ 12) (φ := ψ) (ω₀ := gridOmega) (t := t)
      (ε := 0) (η := η) contDiffAt_const hψ_cd (by norm_num) hωi_pos' le_rfl hη0 hη20
      (by norm_num) (Or.inl rfl) hz1 hz2 hz3 hb2' hb3'
  have hd_tot : deriv (fun s ↦ gridOmega * s + singlePhaseCasePhase s) t =
      gridOmega + deriv ψ t := by
    rw [hd1ψ.eq_of_nhds]
    exact ((((hasDerivAt_id' t).const_mul gridOmega).congr_deriv (by ring)).add
      hφ_diff.hasDerivAt).deriv
  rw [hsin, hd_tot]
  refine ⟨hcore.1, ?_⟩
  have h1 : gridOmega + deriv ψ t ≤ (5 / 4) * gridOmega := hd1ψ.eq_of_nhds ▸ hωi_hi
  have h2 : ((800 / 33) * 0 + 10 * η) * (gridOmega + deriv ψ t) ≤
      10 * η * ((5 / 4) * gridOmega) := by
    rw [mul_zero, zero_add]
    have hη_nonneg : 0 ≤ 10 * η := by positivity
    exact mul_le_mul_of_nonneg_left h1 hη_nonneg
  have h3 : 10 * η * ((5 / 4) * gridOmega) = (1 / 10) * gridOmega * Real.exp (-t) := by
    dsimp only [η]; ring
  linarith only [hcore.2, h2, h3]

/-- Non-inflectionality (`[v, v'] < 0`) of the single-phase derivative lift on the benchmark signal
`singlePhaseCaseSignal` for all $t \ge 0$. -/
theorem planarDetForm_singlePhaseDerivativeLift_singlePhaseCaseSignal_neg {t : ℝ} (ht : 0 ≤ t) :
    planarDetForm
        ![singlePhaseDerivativeLift singlePhaseCaseSignal t,
          deriv (singlePhaseDerivativeLift singlePhaseCaseSignal) t] < 0 :=
  (singlePhaseCaseSignal_core ht).1

/-- **Concrete tracking error bound on the single-phase benchmark `\label{eq:single:ex}`** for all
$t \ge 0$:
$|\omega_a(\mathbf{v})(t) - (\omega_0 + \dot{\varphi}(t))| \le
\frac{1}{10}\,\omega_0 e^{-t}$. -/
theorem abs_affineInstFreq_singlePhaseDerivativeLift_singlePhaseCaseSignal_sub_le {t : ℝ}
    (ht : 0 ≤ t) :
    |affineInstFreq (singlePhaseDerivativeLift singlePhaseCaseSignal) t -
        deriv (fun s ↦ gridOmega * s + singlePhaseCasePhase s) t| ≤
      (1 / 10) * gridOmega * Real.exp (-t) :=
  (singlePhaseCaseSignal_core ht).2

end SinglePhaseDerivativeLift

end Papers.arxiv_2310_12299
