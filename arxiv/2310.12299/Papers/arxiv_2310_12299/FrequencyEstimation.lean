module

/- Source paper attribution (adapted work):
   Adapted from: Ali Alshawabkeh, Georgios Tzounas, Ángel Molina-García, and Federico Milano,
   "Instantaneous Frequency Estimation in Unbalanced Systems Using Affine Differential Geometry",
   arXiv:2310.12299 (v2), https://arxiv.org/abs/2310.12299.
   Copyright (c) 2023 Ali Alshawabkeh, Georgios Tzounas, Ángel Molina-García, and Federico Milano.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2310_12299.AffinePlaneCurve
public import Papers.arxiv_2310_12299.CaseStudies

/-!
# Affine Plane Voltage Curves and Three-Phase Instantaneous Frequency Estimation

This module formalizes the theoretical derivation of the affine instantaneous frequency estimator
for three-phase unbalanced ac voltages (`\label{sec.theory}`, and
`\label{sub:vt}`) from Alshawabkeh, Tzounas, Molina-García, and Milano (`arXiv:2310.12299v2`).
Single-phase derivative-quadrature lifts (`\label{sub:single}`–`\label{eq:single:ex}`) live in
`SinglePhaseEstimation`.

1. **Flux–position–voltage curve bridges**: local derivative bridges between a planar position
   trajectory $x : \mathbb{R} \to \mathbb{R}^2$ and its velocity voltage curve $v = \dot{x}$,
   constant-bracket formulas for `affineParamTangent`,
   `affineParamNormal`,
   `affineParamThirdDeriv`, and
   `affineParamCurvature`, and the identity
   $\sqrt{\kappa_a}\,|\dot{\sigma}| = \omega_a(v)$ in unsigned and signed forms.
2. **Stationary elliptical three-phase voltages**:
`stationaryEllipticVoltage` and
   `stationaryEllipticPosition`, closed-form derivatives, constant planar
   brackets,
   positive affine curvature, and exact recovery $\omega_a = \omega_0$ for both signs of
   $V_1 V_2$.
3. **Transient elliptical voltages and slow-modulation bounds**:
`transientEllipticVoltage`,
   first and repaired second derivatives versus `printedTransientDeriv2`,
   exact recovery
   under constant amplitudes, quantitative $O(\varepsilon \omega_0)$ slow-modulation bounds, and
   the fifth-harmonic inflection witness
   `harmonicDistortedEllipticVoltage`.

## Main declarations

- `affineWronskian_of_deriv_eq`,
  `signedAffineSpeed_of_deriv_eq`,
  `equiaffineSpeed_of_deriv_eq`,
  `affineParamTangent_of_deriv_const_bracket`,
  `affineParamNormal_of_deriv_const_bracket`,
  `affineParamThirdDeriv_of_deriv_const_bracket`,
  `affineParamCurvature_of_deriv_const_bracket`,
  `sqrt_affineParamCurvature_mul_equiaffineSpeed_of_deriv_const_bracket`,
  `sqrt_affineParamCurvature_mul_signedAffineSpeed_of_deriv_pos_bracket`,
  `sqrt_affineParamCurvature_mul_signedAffineSpeed_of_deriv_neg_bracket`.
- `stationaryEllipticVoltage`,
  `stationaryEllipticPosition`,
  `planarDetForm_stationaryEllipticVoltage`,
  `planarDetForm_deriv_stationaryEllipticVoltage`,
  `signedAffineSpeed_stationaryEllipticPosition`,
  `equiaffineSpeed_stationaryEllipticPosition`,
  `affineParamCurvature_stationaryEllipticPosition`,
  `affineParamCurvature_stationaryEllipticPosition_pos`,
  `affineInstFreq_stationaryEllipticVoltage`,
  `sqrt_curvature_mul_equiaffineSpeed_stationaryEllipticPosition`.
- `transientEllipticVoltage`,
  `deriv_transientEllipticVoltage`,
  `deriv2_transientEllipticVoltage`,
  `printedTransientDeriv2`,
  `printedTransientDeriv2_ne_deriv2`,
  `planarDetForm_transientEllipticVoltage`,
  `affineInstFreq_transientEllipticVoltage_const_amp`,
  `planarDetForm_transientEllipticVoltage_ne_zero_of_slowModulation`,
  `abs_affineInstFreq_transientEllipticVoltage_sub_le`,
  `abs_affineInstFreq_transientEllipticVoltage_sub_omega_le`,
  `abs_affineInstFreq_transientEllipticVoltage_sub_le_of_avg`,
  `harmonicDistortedEllipticVoltage`,
  `planarDetForm_harmonicDistortedEllipticVoltage_zero_neg`.

## Source correspondence

- `freqaffine.tex` (`arXiv:2310.12299v2`):
  - `\label{sec.theory}`, `\label{eq:flux}`:
    `affineWronskian_of_deriv_eq`,
    `signedAffineSpeed_of_deriv_eq`,
    `equiaffineSpeed_of_deriv_eq`,
    `faradayVoltage_neg_stationaryEllipticPosition`.
  - `\label{sub:ellipse}`, `\label{eq:omega_o}`:
    `stationaryEllipticVoltage`,
    `stationaryEllipticPosition`,
    `hasDerivAt_stationaryEllipticPosition`,
    `deriv_stationaryEllipticPosition`,
    `deriv_stationaryEllipticVoltage`,
    `deriv2_stationaryEllipticVoltage`,
    `planarDetForm_stationaryEllipticVoltage`,
    `signedAffineSpeed_stationaryEllipticPosition`,
    `signedAffineSpeed_stationaryEllipticPosition_of_nonneg`,
    `equiaffineSpeed_stationaryEllipticPosition`,
    `planarDetForm_deriv_stationaryEllipticVoltage`,
    `affineParamTangent_of_deriv_const_bracket`,
    `affineParamNormal_of_deriv_const_bracket`,
    `affineParamThirdDeriv_of_deriv_const_bracket`,
    `affineParamCurvature_of_deriv_const_bracket`,
    `affineParamTangent_stationaryEllipticPosition`,
    `affineParamNormal_stationaryEllipticPosition`,
    `affineParamThirdDeriv_stationaryEllipticPosition`,
    `affineParamCurvature_stationaryEllipticPosition`,
    `affineParamCurvature_stationaryEllipticPosition_pos`,
    `sqrt_affineParamCurvature_mul_equiaffineSpeed_of_deriv_const_bracket`,
    `sqrt_affineParamCurvature_mul_signedAffineSpeed_of_deriv_pos_bracket`,
    `sqrt_affineParamCurvature_mul_signedAffineSpeed_of_deriv_neg_bracket`,
    `affineInstFreq_stationaryEllipticVoltage`,
    `sqrt_curvature_mul_equiaffineSpeed_stationaryEllipticPosition`,
    `sqrt_curvature_mul_signedAffineSpeed_stationaryEllipticPosition_of_pos`,
    `sqrt_curvature_mul_signedAffineSpeed_stationaryEllipticPosition_of_neg`.
  - `\label{sub:vt}`, `\label{eq:IF}`:
    `transientEllipticVoltage`,
    `deriv_transientEllipticVoltage`,
    `deriv2_transientEllipticVoltage`,
    `printedTransientDeriv2`,
    `printedTransientDeriv2_ne_deriv2`,
    `planarDetForm_transientEllipticVoltage`,
    `affineInstFreq_transientEllipticVoltage_const_amp`,
    `planarDetForm_transientEllipticVoltage_ne_zero_of_slowModulation`,
    `abs_affineInstFreq_transientEllipticVoltage_sub_le`,
    `abs_affineInstFreq_transientEllipticVoltage_sub_omega_le`,
    `abs_affineInstFreq_transientEllipticVoltage_sub_le_of_avg`,
    `harmonicDistortedEllipticVoltage`,
    `planarDetForm_harmonicDistortedEllipticVoltage_zero_neg`,
    `planarDetForm_harmonicDistortedEllipticVoltage_pos_at_pi_div_five`.

## Formalization Notes

- Statement discrepancy in `\label{eq:omega_o}` (`\label{sub:ellipse}`, lines 290–295): for
  $\omega_0 > 0$ and clockwise stationary ellipses with $V_1 V_2 < 0$, the signed affine speed
  $\dot{\sigma} = (\omega_0 V_1 V_2)^{1/3}$ is negative, so $\sqrt{\kappa_a}\,\dot{\sigma} =
  -\omega_0$
  (`sqrt_curvature_mul_signedAffineSpeed_stationaryEllipticPosition_of_neg`),
  whereas both $\sqrt{\kappa_a}\,|\dot{\sigma}| = \omega_0$
  (`sqrt_curvature_mul_equiaffineSpeed_stationaryEllipticPosition`) and
  the bracket-ratio
  formula $\omega_a(v)(t) = \sqrt{[\dot{v}, \ddot{v}] / [v, \dot{v}]} = \omega_0$
  (`affineInstFreq_stationaryEllipticVoltage`) hold for either sign of
  $V_1 V_2 \neq 0$.
- Statement discrepancy in the unnumbered second-derivative display on lines 337–350:
  differentiating $\dot{\mathbf{v}}$ in lines 328–331 yields factor $2$ on both
  Coriolis terms $\dot{\vartheta}\dot{V}_i$ and signs $-\dot{\vartheta}^2 V_2 \sin\vartheta +
  \ddot{V}_2 \sin\vartheta$ in the $\mathbf{e}_2$ component
  (`deriv2_transientEllipticVoltage`), whereas the displayed expression
  omits both factors of
  $2$ and flips both $\sin\vartheta$ signs in $\mathbf{e}_2$
  (`printedTransientDeriv2`). Both
  coordinates differ on the Case E2 trajectory at $t = 1 / 200$
  (`printedTransientDeriv2_ne_deriv2`).
-/

public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2310_12299

open Affine

section PrivateHelpers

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

private lemma contDiff_vec2 {n : WithTop ℕ∞} {f g : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun t ↦ (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) := by
  rw [show (fun t ↦ (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) =
      fun t ↦ f t • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) + g t • !₂[0, 1] from
        funext fun t ↦ vec2_eq_smul_std (f t) (g t)]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

private lemma hasDerivAt_of_contDiffAt2 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ⟨((hf.of_le (by norm_num)).differentiableAt one_ne_zero).hasDerivAt,
   ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt⟩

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

private lemma deriv2_of_deriv_eq {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hxv : deriv x =ᶠ[𝓝 t] v) : deriv (deriv (deriv x)) t = deriv (deriv v) t := by
  have h1 : deriv (deriv x) =ᶠ[𝓝 t] deriv v :=
    hxv.eventually_nhds.mono fun _ hs ↦ Filter.EventuallyEq.deriv_eq hs
  exact Filter.EventuallyEq.deriv_eq h1

private lemma eventually_wronskian_of_deriv_eq {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hxv : deriv x =ᶠ[𝓝 t] v) (hbr : ∀ᶠ s in 𝓝 t, planarDetForm ![v s, deriv v s] = c) :
    ∀ᶠ s in 𝓝 t, affineWronskian planarDetForm x s = c := by
  filter_upwards [hxv.eventually_nhds, hbr] with s hxs hbrs
  rw [affineWronskian_apply, Filter.EventuallyEq.eq_of_nhds hxs,
    Filter.EventuallyEq.deriv_eq hxs, hbrs]

private lemma abs_cos_mul_sin_le_half (θ : ℝ) : |Real.cos θ * Real.sin θ| ≤ 1 / 2 := by
  have h2 : 2 * |Real.cos θ * Real.sin θ| ≤ Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
    have h1 : |2 * (Real.cos θ * Real.sin θ)| ≤ Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (Real.cos θ + Real.sin θ)],
        by nlinarith [sq_nonneg (Real.cos θ - Real.sin θ)]⟩
    rw [abs_mul, abs_two] at h1
    exact h1
  linarith [Real.sin_sq_add_cos_sq θ]

end PrivateHelpers

section FluxPositionVoltageBridges

/-- If $\dot{x}$ agrees with $v$ near $t$, the planar affine Wronskian of $x$ at $t$ equals
$[v(t), \dot{v}(t)]$. -/
theorem affineWronskian_of_deriv_eq {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hxv : deriv x =ᶠ[𝓝 t] v) :
    affineWronskian planarDetForm x t = planarDetForm ![v t, deriv v t] := by
  rw [affineWronskian_apply, hxv.eq_of_nhds, hxv.deriv_eq]

/-- If $\dot{x}$ agrees with $v$ near $t$, `signedAffineSpeed x t` equals
`Real.signedCbrt (planarDetForm ![v t, deriv v t])`. -/
theorem signedAffineSpeed_of_deriv_eq {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hxv : deriv x =ᶠ[𝓝 t] v) :
    signedAffineSpeed x t = Real.signedCbrt (planarDetForm ![v t, deriv v t]) := by
  rw [signedAffineSpeed_apply, affineWronskian_of_deriv_eq hxv]

/-- If $\dot{x}$ agrees with $v$ near $t$, `Affine.equiaffineSpeed planarDetForm x t` equals
$|[v(t), \dot{v}(t)]|^{1/3}$. -/
theorem equiaffineSpeed_of_deriv_eq {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hxv : deriv x =ᶠ[𝓝 t] v) :
    equiaffineSpeed planarDetForm x t = |planarDetForm ![v t, deriv v t]| ^ ((1 : ℝ) / 3) := by
  rw [equiaffineSpeed_apply, affineWronskian_of_deriv_eq hxv]

/-- Affine tangent in terms of the voltage trajectory $v$ when $\dot{x} = v$ near $t$:
$x'(\sigma) = \dot{\sigma}(t)^{-1} v(t)$. -/
theorem affineParamTangent_of_deriv_const_bracket {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hxv : deriv x =ᶠ[𝓝 t] v) :
    affineParamTangent x t = (signedAffineSpeed x t)⁻¹ • v t := by
  rw [affineParamTangent_apply, hxv.eq_of_nhds]

/-- Constant-bracket affine normal formula: when $x$ is $C^3$ at $t$, $\dot{x} = v$ near $t$, and
$[v, \dot{v}] = c \neq 0$ near $t$, $x''(\sigma) = \dot{\sigma}(t)^{-2} \dot{v}(t)$. -/
theorem affineParamNormal_of_deriv_const_bracket {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hxv : deriv x =ᶠ[𝓝 t] v)
    (hbr : ∀ᶠ s in 𝓝 t, planarDetForm ![v s, deriv v s] = c) (hc : c ≠ 0) :
    affineParamNormal x t = (signedAffineSpeed x t ^ 2)⁻¹ • deriv v t := by
  have hW := eventually_wronskian_of_deriv_eq hxv hbr
  rw [affineParamNormal_of_const_wronskian hx hW hc, signedAffineSpeed_apply,
    hW.self_of_nhds, hxv.deriv_eq]

/-- Constant-bracket third affine derivative formula: when $x$ is $C^3$ at $t$, $\dot{x} = v$ near
$t$, and $[v, \dot{v}] = c \neq 0$ near $t$,
$x'''(\sigma) = \dot{\sigma}(t)^{-3} \ddot{v}(t)$. -/
theorem affineParamThirdDeriv_of_deriv_const_bracket {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hxv : deriv x =ᶠ[𝓝 t] v)
    (hbr : ∀ᶠ s in 𝓝 t, planarDetForm ![v s, deriv v s] = c) (hc : c ≠ 0) :
    affineParamThirdDeriv x t = (signedAffineSpeed x t ^ 3)⁻¹ • deriv (deriv v) t := by
  have hW := eventually_wronskian_of_deriv_eq hxv hbr
  rw [affineParamThirdDeriv_of_const_wronskian_signedCbrt hx hW hc, signedAffineSpeed_apply,
    hW.self_of_nhds, deriv2_of_deriv_eq hxv]

/-- Constant-bracket affine curvature formula in terms of $v$: when $x$ is $C^3$ at $t$,
$\dot{x} = v$ near $t$, and $[v, \dot{v}] = c \neq 0$ near $t$,
$\kappa_a(t) = [\dot{v}(t), \ddot{v}(t)] / \dot{\sigma}(t)^5$. -/
theorem affineParamCurvature_of_deriv_const_bracket {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hxv : deriv x =ᶠ[𝓝 t] v)
    (hbr : ∀ᶠ s in 𝓝 t, planarDetForm ![v s, deriv v s] = c) (hc : c ≠ 0) :
    affineParamCurvature x t =
      planarDetForm ![deriv v t, deriv (deriv v) t] / signedAffineSpeed x t ^ 5 := by
  have hW := eventually_wronskian_of_deriv_eq hxv hbr
  rw [affineParamCurvature_of_const_wronskian hx hW hc, signedAffineSpeed_apply,
    hW.self_of_nhds, hxv.deriv_eq, deriv2_of_deriv_eq hxv]

/-- **Universal unsigned-speed geometric frequency identity**: when $x$ is $C^3$ at $t$,
$\dot{x} = v$ near $t$, and $[v, \dot{v}] = c \neq 0$ near $t$,
$\sqrt{\kappa_a(t)}\,|\dot{\sigma}(t)| = \omega_a(v)(t)$ regardless of the sign of $c$. -/
theorem sqrt_affineParamCurvature_mul_equiaffineSpeed_of_deriv_const_bracket
    {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hxv : deriv x =ᶠ[𝓝 t] v)
    (hbr : ∀ᶠ s in 𝓝 t, planarDetForm ![v s, deriv v s] = c) (hc : c ≠ 0) :
    Real.sqrt (affineParamCurvature x t) * equiaffineSpeed planarDetForm x t =
      affineInstFreq v t := by
  set s := signedAffineSpeed x t
  have hs3 : s ^ 3 = planarDetForm ![v t, deriv v t] := by
    rw [← affineWronskian_of_deriv_eq hxv, signedAffineSpeed_pow_three]
  have hs_ne : s ≠ 0 := by
    rw [signedAffineSpeed_ne_zero_iff, affineWronskian_of_deriv_eq hxv, hbr.self_of_nhds]
    exact hc
  have hcurv : affineParamCurvature x t =
      (planarDetForm ![deriv v t, deriv (deriv v) t] / planarDetForm ![v t, deriv v t]) *
        (s ^ 2)⁻¹ := by
    rw [affineParamCurvature_of_deriv_const_bracket hx hxv hbr hc, ← hs3]
    dsimp only [s]; field_simp [hs_ne]
  rw [hcurv, Real.sqrt_mul' _ (inv_nonneg.mpr (sq_nonneg s)), Real.sqrt_inv, Real.sqrt_sq_eq_abs,
    ← abs_signedAffineSpeed, mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hs_ne), mul_one,
    affineInstFreq_apply]

/-- Positive-orientation signed-speed geometric frequency identity (`0 < c`):
$\sqrt{\kappa_a(t)}\,\dot{\sigma}(t) = \omega_a(v)(t)$. -/
theorem sqrt_affineParamCurvature_mul_signedAffineSpeed_of_deriv_pos_bracket
    {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hxv : deriv x =ᶠ[𝓝 t] v)
    (hbr : ∀ᶠ s in 𝓝 t, planarDetForm ![v s, deriv v s] = c) (hc : 0 < c) :
    Real.sqrt (affineParamCurvature x t) * signedAffineSpeed x t = affineInstFreq v t := by
  have hs_pos : 0 < signedAffineSpeed x t := by
    rw [signedAffineSpeed_pos_iff, affineWronskian_of_deriv_eq hxv, hbr.self_of_nhds]
    exact hc
  rw [← abs_of_pos hs_pos, abs_signedAffineSpeed,
    sqrt_affineParamCurvature_mul_equiaffineSpeed_of_deriv_const_bracket hx hxv hbr hc.ne']

/-- Negative-orientation signed-speed geometric frequency identity (`c < 0`):
$\sqrt{\kappa_a(t)}\,\dot{\sigma}(t) = -\omega_a(v)(t)$. -/
theorem sqrt_affineParamCurvature_mul_signedAffineSpeed_of_deriv_neg_bracket
    {x v : ℝ → EuclideanSpace ℝ (Fin 2)} {t c : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hxv : deriv x =ᶠ[𝓝 t] v)
    (hbr : ∀ᶠ s in 𝓝 t, planarDetForm ![v s, deriv v s] = c) (hc : c < 0) :
    Real.sqrt (affineParamCurvature x t) * signedAffineSpeed x t = -affineInstFreq v t := by
  have hs_neg : signedAffineSpeed x t < 0 := by
    rw [signedAffineSpeed_neg_iff, affineWronskian_of_deriv_eq hxv, hbr.self_of_nhds]
    exact hc
  have hs_eq : signedAffineSpeed x t = -equiaffineSpeed planarDetForm x t := by
    rw [← abs_signedAffineSpeed, abs_of_neg hs_neg, neg_neg]
  rw [hs_eq, mul_neg,
    sqrt_affineParamCurvature_mul_equiaffineSpeed_of_deriv_const_bracket hx hxv hbr hc.ne]

end FluxPositionVoltageBridges

section StationaryEllipticalVoltages

/-- Stationary unbalanced elliptical planar voltage
$v(t) = \bigl(V_1 \cos(\omega_0 t + \theta_0),\, V_2 \sin(\omega_0 t + \theta_0)\bigr)$. -/
noncomputable def stationaryEllipticVoltage (V₁ V₂ ω₀ θ₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[V₁ * Real.cos (ω₀ * t + θ₀), V₂ * Real.sin (ω₀ * t + θ₀)]

/-- Definitional equality for `stationaryEllipticVoltage`. -/
lemma stationaryEllipticVoltage_def (V₁ V₂ ω₀ θ₀ t : ℝ) :
    stationaryEllipticVoltage V₁ V₂ ω₀ θ₀ t =
      !₂[V₁ * Real.cos (ω₀ * t + θ₀), V₂ * Real.sin (ω₀ * t + θ₀)] := by rfl

@[simp, grind =]
lemma stationaryEllipticVoltage_apply_zero (V₁ V₂ ω₀ θ₀ t : ℝ) :
    stationaryEllipticVoltage V₁ V₂ ω₀ θ₀ t 0 = V₁ * Real.cos (ω₀ * t + θ₀) := by rfl

@[simp, grind =]
lemma stationaryEllipticVoltage_apply_one (V₁ V₂ ω₀ θ₀ t : ℝ) :
    stationaryEllipticVoltage V₁ V₂ ω₀ θ₀ t 1 = V₂ * Real.sin (ω₀ * t + θ₀) := by rfl

/-- Planar position antiderivative
$x(t) = \bigl((V_1 / \omega_0)\sin(\omega_0 t + \theta_0),\, -(V_2 / \omega_0)\cos(\omega_0 t +
\theta_0)\bigr)$ associated with `stationaryEllipticVoltage` via $\varphi
= -x$. -/
noncomputable def stationaryEllipticPosition (V₁ V₂ ω₀ θ₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(V₁ / ω₀) * Real.sin (ω₀ * t + θ₀), -(V₂ / ω₀) * Real.cos (ω₀ * t + θ₀)]

/-- Definitional equality for `stationaryEllipticPosition`. -/
lemma stationaryEllipticPosition_def (V₁ V₂ ω₀ θ₀ t : ℝ) :
    stationaryEllipticPosition V₁ V₂ ω₀ θ₀ t =
      !₂[(V₁ / ω₀) * Real.sin (ω₀ * t + θ₀), -(V₂ / ω₀) * Real.cos (ω₀ * t + θ₀)] := by rfl

@[simp, grind =]
lemma stationaryEllipticPosition_apply_zero (V₁ V₂ ω₀ θ₀ t : ℝ) :
    stationaryEllipticPosition V₁ V₂ ω₀ θ₀ t 0 = (V₁ / ω₀) * Real.sin (ω₀ * t + θ₀) := by rfl

@[simp, grind =]
lemma stationaryEllipticPosition_apply_one (V₁ V₂ ω₀ θ₀ t : ℝ) :
    stationaryEllipticPosition V₁ V₂ ω₀ θ₀ t 1 = -(V₂ / ω₀) * Real.cos (ω₀ * t + θ₀) := by rfl

private lemma contDiff_stationaryEllipticPosition {n : WithTop ℕ∞} (V₁ V₂ ω₀ θ₀ : ℝ) :
    ContDiff ℝ n (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) :=
  contDiff_vec2
    (contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add
      contDiff_const)))
    (contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).add
      contDiff_const)))

/-- For $\omega_0 \neq 0$, `stationaryEllipticPosition` has derivative
`stationaryEllipticVoltage` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_stationaryEllipticPosition {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0) (t : ℝ) :
    HasDerivAt (stationaryEllipticPosition V₁ V₂ ω₀ θ₀)
      (stationaryEllipticVoltage V₁ V₂ ω₀ θ₀ t) t := by
  have hθ : HasDerivAt (fun s ↦ ω₀ * s + θ₀) ω₀ t :=
    (((hasDerivAt_id' t).const_mul ω₀).add_const θ₀).congr_deriv (by ring)
  exact hasDerivAt_vec2
    ((hθ.sin.const_mul (V₁ / ω₀)).congr_deriv (by field_simp [hω]))
    ((hθ.cos.const_mul (-(V₂ / ω₀))).congr_deriv (by field_simp [hω]))

/-- Velocity of `stationaryEllipticPosition` when $\omega_0 \neq 0$. -/
theorem deriv_stationaryEllipticPosition {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0) (t : ℝ) :
    deriv (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t = stationaryEllipticVoltage V₁ V₂ ω₀ θ₀ t :=
  (hasDerivAt_stationaryEllipticPosition hω t).deriv

/-- Faraday's law recovery $v(t) = -\dot{\varphi}(t)$ for
$\varphi = -\text{`stationaryEllipticPosition`}$ when $\omega_0 \neq 0$. -/
theorem faradayVoltage_neg_stationaryEllipticPosition {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0) (t : ℝ) :
    faradayVoltage (-stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      stationaryEllipticVoltage V₁ V₂ ω₀ θ₀ t := by
  rw [faradayVoltage_neg, deriv_stationaryEllipticPosition hω]

/-- First time derivative of `stationaryEllipticVoltage`:
$\dot{v}(t) = (-\omega_0 V_1 \sin(\omega_0 t + \theta_0),\, \omega_0 V_2 \cos(\omega_0 t +
\theta_0))$. -/
theorem deriv_stationaryEllipticVoltage (V₁ V₂ ω₀ θ₀ t : ℝ) :
    deriv (stationaryEllipticVoltage V₁ V₂ ω₀ θ₀) t =
      !₂[-ω₀ * V₁ * Real.sin (ω₀ * t + θ₀), ω₀ * V₂ * Real.cos (ω₀ * t + θ₀)] := by
  have hθ : HasDerivAt (fun s ↦ ω₀ * s + θ₀) ω₀ t :=
    (((hasDerivAt_id' t).const_mul ω₀).add_const θ₀).congr_deriv (by ring)
  exact (hasDerivAt_vec2 ((hθ.cos.const_mul V₁).congr_deriv (by ring))
    ((hθ.sin.const_mul V₂).congr_deriv (by ring))).deriv

/-- Second time derivative of `stationaryEllipticVoltage`:
$\ddot{v}(t) = (-\omega_0^2 V_1 \cos(\omega_0 t + \theta_0),\, -\omega_0^2 V_2 \sin(\omega_0 t +
\theta_0))$. -/
theorem deriv2_stationaryEllipticVoltage (V₁ V₂ ω₀ θ₀ t : ℝ) :
    deriv (deriv (stationaryEllipticVoltage V₁ V₂ ω₀ θ₀)) t =
      !₂[-ω₀ ^ 2 * V₁ * Real.cos (ω₀ * t + θ₀), -ω₀ ^ 2 * V₂ * Real.sin (ω₀ * t + θ₀)] := by
  rw [funext (deriv_stationaryEllipticVoltage V₁ V₂ ω₀ θ₀)]
  have hθ : HasDerivAt (fun s ↦ ω₀ * s + θ₀) ω₀ t :=
    (((hasDerivAt_id' t).const_mul ω₀).add_const θ₀).congr_deriv (by ring)
  exact (hasDerivAt_vec2 ((hθ.sin.const_mul (-ω₀ * V₁)).congr_deriv (by ring))
    ((hθ.cos.const_mul (ω₀ * V₂)).congr_deriv (by ring))).deriv

/-- Constant bracket identity $[v(t), \dot{v}(t)] = \omega_0 V_1 V_2$ along
`stationaryEllipticVoltage`. -/
theorem planarDetForm_stationaryEllipticVoltage (V₁ V₂ ω₀ θ₀ t : ℝ) :
    planarDetForm
        ![stationaryEllipticVoltage V₁ V₂ ω₀ θ₀ t,
          deriv (stationaryEllipticVoltage V₁ V₂ ω₀ θ₀) t] =
      ω₀ * V₁ * V₂ := by
  rw [deriv_stationaryEllipticVoltage, planarDetForm_apply, stationaryEllipticVoltage_apply_zero,
    stationaryEllipticVoltage_apply_one, vec2_zero, vec2_one]
  linear_combination ω₀ * V₁ * V₂ * Real.sin_sq_add_cos_sq (ω₀ * t + θ₀)

/-- Constant signed affine speed $\dot{\sigma}(t) = \mathrm{signedCbrt}(\omega_0 V_1 V_2)$ of
`stationaryEllipticPosition` when $\omega_0 \neq 0$. -/
theorem signedAffineSpeed_stationaryEllipticPosition {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0) (t : ℝ) :
    signedAffineSpeed (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      Real.signedCbrt (ω₀ * V₁ * V₂) := by
  rw [signedAffineSpeed_of_deriv_eq (Filter.Eventually.of_forall
    (deriv_stationaryEllipticPosition hω)), planarDetForm_stationaryEllipticVoltage]

/-- For $\omega_0 \neq 0$ and $\omega_0 V_1 V_2 \ge 0$,
`signedAffineSpeed` on
`stationaryEllipticPosition` equals $(\omega_0 V_1 V_2)^{1/3}$. -/
theorem signedAffineSpeed_stationaryEllipticPosition_of_nonneg {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0)
    (h : 0 ≤ ω₀ * V₁ * V₂) (t : ℝ) :
    signedAffineSpeed (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      (ω₀ * V₁ * V₂) ^ ((1 : ℝ) / 3) := by
  rw [signedAffineSpeed_stationaryEllipticPosition hω, Real.signedCbrt_of_nonneg h]

/-- Constant unsigned equiaffine speed $|\dot{\sigma}(t)| = |\omega_0 V_1 V_2|^{1/3}$ of
`stationaryEllipticPosition` when $\omega_0 \neq 0$. -/
theorem equiaffineSpeed_stationaryEllipticPosition {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0) (t : ℝ) :
    equiaffineSpeed planarDetForm (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      |ω₀ * V₁ * V₂| ^ ((1 : ℝ) / 3) := by
  rw [equiaffineSpeed_of_deriv_eq (Filter.Eventually.of_forall
    (deriv_stationaryEllipticPosition hω)), planarDetForm_stationaryEllipticVoltage]

/-- Constant derivative-bracket identity $[\dot{v}(t), \ddot{v}(t)] = \omega_0^3 V_1 V_2$ along
`stationaryEllipticVoltage`. -/
theorem planarDetForm_deriv_stationaryEllipticVoltage (V₁ V₂ ω₀ θ₀ t : ℝ) :
    planarDetForm
        ![deriv (stationaryEllipticVoltage V₁ V₂ ω₀ θ₀) t,
          deriv (deriv (stationaryEllipticVoltage V₁ V₂ ω₀ θ₀)) t] =
      ω₀ ^ 3 * V₁ * V₂ := by
  rw [deriv_stationaryEllipticVoltage, deriv2_stationaryEllipticVoltage, planarDetForm_apply,
    vec2_zero, vec2_one, vec2_zero, vec2_one]
  linear_combination ω₀ ^ 3 * V₁ * V₂ * Real.sin_sq_add_cos_sq (ω₀ * t + θ₀)

/-- Affine tangent of `stationaryEllipticPosition` when $\omega_0 \neq 0$.
-/
theorem affineParamTangent_stationaryEllipticPosition {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0) (t : ℝ) :
    affineParamTangent (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      (signedAffineSpeed (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t)⁻¹ •
        stationaryEllipticVoltage V₁ V₂ ω₀ θ₀ t :=
  affineParamTangent_of_deriv_const_bracket
    (Filter.Eventually.of_forall (deriv_stationaryEllipticPosition hω))

/-- Affine normal of `stationaryEllipticPosition` when $\omega_0, V_1, V_2
\neq 0$. -/
theorem affineParamNormal_stationaryEllipticPosition {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0)
    (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (t : ℝ) :
    affineParamNormal (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      (signedAffineSpeed (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t ^ 2)⁻¹ •
        deriv (stationaryEllipticVoltage V₁ V₂ ω₀ θ₀) t :=
  affineParamNormal_of_deriv_const_bracket
    (contDiff_stationaryEllipticPosition V₁ V₂ ω₀ θ₀).contDiffAt
    (Filter.Eventually.of_forall (deriv_stationaryEllipticPosition hω))
    (Filter.Eventually.of_forall (planarDetForm_stationaryEllipticVoltage V₁ V₂ ω₀ θ₀))
    (mul_ne_zero (mul_ne_zero hω hV₁) hV₂)

/-- Third affine derivative of `stationaryEllipticPosition` when
$\omega_0, V_1, V_2 \neq 0$. -/
theorem affineParamThirdDeriv_stationaryEllipticPosition {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0)
    (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (t : ℝ) :
    affineParamThirdDeriv (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      (signedAffineSpeed (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t ^ 3)⁻¹ •
        deriv (deriv (stationaryEllipticVoltage V₁ V₂ ω₀ θ₀)) t :=
  affineParamThirdDeriv_of_deriv_const_bracket
    (contDiff_stationaryEllipticPosition V₁ V₂ ω₀ θ₀).contDiffAt
    (Filter.Eventually.of_forall (deriv_stationaryEllipticPosition hω))
    (Filter.Eventually.of_forall (planarDetForm_stationaryEllipticVoltage V₁ V₂ ω₀ θ₀))
    (mul_ne_zero (mul_ne_zero hω hV₁) hV₂)

/-- Constant affine curvature $\kappa_a = \omega_0^3 V_1 V_2 / \dot{\sigma}^5$ of
`stationaryEllipticPosition` when $\omega_0, V_1, V_2 \neq 0$. -/
theorem affineParamCurvature_stationaryEllipticPosition {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0)
    (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (t : ℝ) :
    affineParamCurvature (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      (ω₀ ^ 3 * V₁ * V₂) / signedAffineSpeed (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t ^ 5 := by
  rw [affineParamCurvature_of_deriv_const_bracket
    (contDiff_stationaryEllipticPosition V₁ V₂ ω₀ θ₀).contDiffAt
    (Filter.Eventually.of_forall (deriv_stationaryEllipticPosition hω))
    (Filter.Eventually.of_forall (planarDetForm_stationaryEllipticVoltage V₁ V₂ ω₀ θ₀))
    (mul_ne_zero (mul_ne_zero hω hV₁) hV₂),
    planarDetForm_deriv_stationaryEllipticVoltage]

/-- Every nonsingular `stationaryEllipticPosition` ($\omega_0, V_1, V_2
\neq 0$) has strictly
positive affine curvature $\kappa_a(t) > 0$. -/
theorem affineParamCurvature_stationaryEllipticPosition_pos {V₁ V₂ ω₀ θ₀ : ℝ} (hω : ω₀ ≠ 0)
    (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (t : ℝ) :
    0 < affineParamCurvature (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t := by
  set s := signedAffineSpeed (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t
  have hs3 : s ^ 3 = ω₀ * V₁ * V₂ := by
    dsimp only [s]; rw [signedAffineSpeed_stationaryEllipticPosition hω, Real.signedCbrt_pow_three]
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hs3
    exact mul_ne_zero (mul_ne_zero hω hV₁) hV₂ hs3.symm
  have hsimpl : (ω₀ ^ 3 * V₁ * V₂) / s ^ 5 = ω₀ ^ 2 / s ^ 2 := by
    calc
      (ω₀ ^ 3 * V₁ * V₂) / s ^ 5 = ω₀ ^ 2 * (ω₀ * V₁ * V₂) / (s ^ 3 * s ^ 2) := by ring
      _ = ω₀ ^ 2 * s ^ 3 / (s ^ 3 * s ^ 2) := by rw [hs3]
      _ = ω₀ ^ 2 / s ^ 2 := by field_simp [hs_ne]
  rw [affineParamCurvature_stationaryEllipticPosition hω hV₁ hV₂, hsimpl]
  exact div_pos (sq_pos_of_ne_zero hω) (sq_pos_of_ne_zero hs_ne)

/-- **Exact affine frequency recovery on stationary elliptical voltages**: for $\omega_0 > 0$ and
$V_1, V_2 \neq 0$ (of either relative sign), $\omega_a(v)(t) = \omega_0$ for all $t \in \mathbb{R}$.
-/
theorem affineInstFreq_stationaryEllipticVoltage {V₁ V₂ ω₀ : ℝ} (hω : 0 < ω₀) (hV₁ : V₁ ≠ 0)
    (hV₂ : V₂ ≠ 0) (θ₀ t : ℝ) :
    affineInstFreq (stationaryEllipticVoltage V₁ V₂ ω₀ θ₀) t = ω₀ := by
  rw [affineInstFreq_apply, planarDetForm_deriv_stationaryEllipticVoltage,
    planarDetForm_stationaryEllipticVoltage,
    show ω₀ ^ 3 * V₁ * V₂ / (ω₀ * V₁ * V₂) = ω₀ ^ 2 by field_simp [hω.ne', hV₁, hV₂],
    Real.sqrt_sq hω.le]

/-- Unsigned-speed geometric frequency recovery $\sqrt{\kappa_a}\,|\dot{\sigma}| = \omega_0$ on
`stationaryEllipticPosition` for $\omega_0 > 0$ and $V_1, V_2 \neq 0$. -/
theorem sqrt_curvature_mul_equiaffineSpeed_stationaryEllipticPosition {V₁ V₂ ω₀ : ℝ}
    (hω : 0 < ω₀) (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (θ₀ t : ℝ) :
    Real.sqrt (affineParamCurvature (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t) *
        equiaffineSpeed planarDetForm (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      ω₀ := by
  rw [sqrt_affineParamCurvature_mul_equiaffineSpeed_of_deriv_const_bracket
    (contDiff_stationaryEllipticPosition V₁ V₂ ω₀ θ₀).contDiffAt
    (Filter.Eventually.of_forall (deriv_stationaryEllipticPosition hω.ne'))
    (Filter.Eventually.of_forall (planarDetForm_stationaryEllipticVoltage V₁ V₂ ω₀ θ₀))
    (mul_ne_zero (mul_ne_zero hω.ne' hV₁) hV₂),
    affineInstFreq_stationaryEllipticVoltage hω hV₁ hV₂]

/-- Positive-orientation signed-speed frequency recovery $\sqrt{\kappa_a}\,\dot{\sigma} = \omega_0$
when $\omega_0 > 0$ and $V_1 V_2 > 0$. -/
theorem sqrt_curvature_mul_signedAffineSpeed_stationaryEllipticPosition_of_pos {V₁ V₂ ω₀ : ℝ}
    (hω : 0 < ω₀) (hV : 0 < V₁ * V₂) (θ₀ t : ℝ) :
    Real.sqrt (affineParamCurvature (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t) *
        signedAffineSpeed (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      ω₀ := by
  have hc : 0 < ω₀ * V₁ * V₂ := by rw [mul_assoc]; exact mul_pos hω hV
  rw [sqrt_affineParamCurvature_mul_signedAffineSpeed_of_deriv_pos_bracket
    (contDiff_stationaryEllipticPosition V₁ V₂ ω₀ θ₀).contDiffAt
    (Filter.Eventually.of_forall (deriv_stationaryEllipticPosition hω.ne'))
    (Filter.Eventually.of_forall (planarDetForm_stationaryEllipticVoltage V₁ V₂ ω₀ θ₀)) hc,
    affineInstFreq_stationaryEllipticVoltage hω (left_ne_zero_of_mul hV.ne')
      (right_ne_zero_of_mul hV.ne')]

/-- Negative-orientation signed-speed identity $\sqrt{\kappa_a}\,\dot{\sigma} = -\omega_0$ when
$\omega_0 > 0$ and $V_1 V_2 < 0$. -/
theorem sqrt_curvature_mul_signedAffineSpeed_stationaryEllipticPosition_of_neg {V₁ V₂ ω₀ : ℝ}
    (hω : 0 < ω₀) (hV : V₁ * V₂ < 0) (θ₀ t : ℝ) :
    Real.sqrt (affineParamCurvature (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t) *
        signedAffineSpeed (stationaryEllipticPosition V₁ V₂ ω₀ θ₀) t =
      -ω₀ := by
  have hc : ω₀ * V₁ * V₂ < 0 := by rw [mul_assoc]; exact mul_neg_of_pos_of_neg hω hV
  rw [sqrt_affineParamCurvature_mul_signedAffineSpeed_of_deriv_neg_bracket
    (contDiff_stationaryEllipticPosition V₁ V₂ ω₀ θ₀).contDiffAt
    (Filter.Eventually.of_forall (deriv_stationaryEllipticPosition hω.ne'))
    (Filter.Eventually.of_forall (planarDetForm_stationaryEllipticVoltage V₁ V₂ ω₀ θ₀)) hc,
    affineInstFreq_stationaryEllipticVoltage hω (left_ne_zero_of_mul hV.ne)
      (right_ne_zero_of_mul hV.ne)]

end StationaryEllipticalVoltages

section TransientEllipticalVoltages

/-- Time-varying unbalanced elliptical planar voltage
$v(t) = \bigl(V_1(t)\cos\vartheta(t),\, V_2(t)\sin\vartheta(t)\bigr)$. -/
noncomputable def transientEllipticVoltage (V₁ V₂ ϑ : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[V₁ t * Real.cos (ϑ t), V₂ t * Real.sin (ϑ t)]

/-- Definitional equality for `transientEllipticVoltage`. -/
lemma transientEllipticVoltage_def (V₁ V₂ ϑ : ℝ → ℝ) (t : ℝ) :
    transientEllipticVoltage V₁ V₂ ϑ t = !₂[V₁ t * Real.cos (ϑ t), V₂ t * Real.sin (ϑ t)] := by
  rfl

@[simp, grind =]
lemma transientEllipticVoltage_apply_zero (V₁ V₂ ϑ : ℝ → ℝ) (t : ℝ) :
    transientEllipticVoltage V₁ V₂ ϑ t 0 = V₁ t * Real.cos (ϑ t) := by rfl

@[simp, grind =]
lemma transientEllipticVoltage_apply_one (V₁ V₂ ϑ : ℝ → ℝ) (t : ℝ) :
    transientEllipticVoltage V₁ V₂ ϑ t 1 = V₂ t * Real.sin (ϑ t) := by rfl

/-- First time derivative of `transientEllipticVoltage`. -/
theorem deriv_transientEllipticVoltage {V₁ V₂ ϑ : ℝ → ℝ} {t : ℝ}
    (hV₁ : DifferentiableAt ℝ V₁ t) (hV₂ : DifferentiableAt ℝ V₂ t)
    (hϑ : DifferentiableAt ℝ ϑ t) :
    deriv (transientEllipticVoltage V₁ V₂ ϑ) t =
      !₂[deriv V₁ t * Real.cos (ϑ t) - deriv ϑ t * V₁ t * Real.sin (ϑ t),
        deriv V₂ t * Real.sin (ϑ t) + deriv ϑ t * V₂ t * Real.cos (ϑ t)] :=
  (hasDerivAt_vec2 ((hV₁.hasDerivAt.mul hϑ.hasDerivAt.cos).congr_deriv (by ring))
    ((hV₂.hasDerivAt.mul hϑ.hasDerivAt.sin).congr_deriv (by ring))).deriv

/-- Exact second time derivative of `transientEllipticVoltage` for $C^2$
envelopes and
phase at $t$ (correcting the missing factor $2$ on the Coriolis terms and the $\mathbf{e}_2$ sign
in the unnumbered display of `\label{sub:vt}`). -/
theorem deriv2_transientEllipticVoltage {V₁ V₂ ϑ : ℝ → ℝ} {t : ℝ}
    (hV₁ : ContDiffAt ℝ 2 V₁ t) (hV₂ : ContDiffAt ℝ 2 V₂ t) (hϑ : ContDiffAt ℝ 2 ϑ t) :
    deriv (deriv (transientEllipticVoltage V₁ V₂ ϑ)) t =
      !₂[-(deriv (deriv ϑ) t * V₁ t * Real.sin (ϑ t) + deriv ϑ t ^ 2 * V₁ t * Real.cos (ϑ t) +
            2 * deriv ϑ t * deriv V₁ t * Real.sin (ϑ t) - deriv (deriv V₁) t * Real.cos (ϑ t)),
        deriv (deriv ϑ) t * V₂ t * Real.cos (ϑ t) - deriv ϑ t ^ 2 * V₂ t * Real.sin (ϑ t) +
          2 * deriv ϑ t * deriv V₂ t * Real.cos (ϑ t) + deriv (deriv V₂) t * Real.sin (ϑ t)] := by
  have hev : deriv (transientEllipticVoltage V₁ V₂ ϑ) =ᶠ[𝓝 t] fun s ↦
      (!₂[deriv V₁ s * Real.cos (ϑ s) - deriv ϑ s * V₁ s * Real.sin (ϑ s),
        deriv V₂ s * Real.sin (ϑ s) + deriv ϑ s * V₂ s * Real.cos (ϑ s)] :
        EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [hV₁.eventually (by simp), hV₂.eventually (by simp),
      hϑ.eventually (by simp)] with s hs1 hs2 hsϑ
    exact deriv_transientEllipticVoltage
      ((hs1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)
      ((hs2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)
      ((hsϑ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)
  obtain ⟨dV₁, ddV₁⟩ := hasDerivAt_of_contDiffAt2 hV₁
  obtain ⟨dV₂, ddV₂⟩ := hasDerivAt_of_contDiffAt2 hV₂
  obtain ⟨dϑ, ddϑ⟩ := hasDerivAt_of_contDiffAt2 hϑ
  have h0 : HasDerivAt (fun s ↦ deriv V₁ s * Real.cos (ϑ s) - deriv ϑ s * V₁ s * Real.sin (ϑ s))
      (-(deriv (deriv ϑ) t * V₁ t * Real.sin (ϑ t) + deriv ϑ t ^ 2 * V₁ t * Real.cos (ϑ t) +
          2 * deriv ϑ t * deriv V₁ t * Real.sin (ϑ t) - deriv (deriv V₁) t * Real.cos (ϑ t))) t :=
    ((ddV₁.mul dϑ.cos).sub ((ddϑ.mul dV₁).mul dϑ.sin)).congr_deriv (by
      simp only [Pi.mul_apply]; ring)
  have h1 : HasDerivAt (fun s ↦ deriv V₂ s * Real.sin (ϑ s) + deriv ϑ s * V₂ s * Real.cos (ϑ s))
      (deriv (deriv ϑ) t * V₂ t * Real.cos (ϑ t) - deriv ϑ t ^ 2 * V₂ t * Real.sin (ϑ t) +
          2 * deriv ϑ t * deriv V₂ t * Real.cos (ϑ t) + deriv (deriv V₂) t * Real.sin (ϑ t)) t :=
    ((ddV₂.mul dϑ.sin).add ((ddϑ.mul dV₂).mul dϑ.cos)).congr_deriv (by
      simp only [Pi.mul_apply]; ring)
  exact ((hasDerivAt_vec2 h0 h1).congr_of_eventuallyEq hev).deriv

/-- Verbatim printed second-derivative formula displayed in lines 337–350,
omitting the factor $2$ on both Coriolis terms and inverting the signs of $\dot{\vartheta}^2 V_2
\sin\vartheta$ and $\ddot{V}_2 \sin\vartheta$ in the second coordinate. -/
noncomputable def printedTransientDeriv2 (V₁ V₂ ϑ : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[-(deriv (deriv ϑ) t * V₁ t * Real.sin (ϑ t) + deriv ϑ t ^ 2 * V₁ t * Real.cos (ϑ t) +
        deriv ϑ t * deriv V₁ t * Real.sin (ϑ t) - deriv (deriv V₁) t * Real.cos (ϑ t)),
    deriv (deriv ϑ) t * V₂ t * Real.cos (ϑ t) + deriv ϑ t ^ 2 * V₂ t * Real.sin (ϑ t) +
      deriv ϑ t * deriv V₂ t * Real.cos (ϑ t) - deriv (deriv V₂) t * Real.sin (ϑ t)]

/-- Definitional equality for `printedTransientDeriv2`. -/
lemma printedTransientDeriv2_def (V₁ V₂ ϑ : ℝ → ℝ) (t : ℝ) :
    printedTransientDeriv2 V₁ V₂ ϑ t =
      !₂[-(deriv (deriv ϑ) t * V₁ t * Real.sin (ϑ t) + deriv ϑ t ^ 2 * V₁ t * Real.cos (ϑ t) +
            deriv ϑ t * deriv V₁ t * Real.sin (ϑ t) - deriv (deriv V₁) t * Real.cos (ϑ t)),
        deriv (deriv ϑ) t * V₂ t * Real.cos (ϑ t) + deriv ϑ t ^ 2 * V₂ t * Real.sin (ϑ t) +
          deriv ϑ t * deriv V₂ t * Real.cos (ϑ t) - deriv (deriv V₂) t * Real.sin (ϑ t)] := by
  rfl

@[simp, grind =]
lemma printedTransientDeriv2_apply_zero (V₁ V₂ ϑ : ℝ → ℝ) (t : ℝ) :
    printedTransientDeriv2 V₁ V₂ ϑ t 0 =
      -(deriv (deriv ϑ) t * V₁ t * Real.sin (ϑ t) + deriv ϑ t ^ 2 * V₁ t * Real.cos (ϑ t) +
        deriv ϑ t * deriv V₁ t * Real.sin (ϑ t) - deriv (deriv V₁) t * Real.cos (ϑ t)) := by rfl

@[simp, grind =]
lemma printedTransientDeriv2_apply_one (V₁ V₂ ϑ : ℝ → ℝ) (t : ℝ) :
    printedTransientDeriv2 V₁ V₂ ϑ t 1 =
      deriv (deriv ϑ) t * V₂ t * Real.cos (ϑ t) + deriv ϑ t ^ 2 * V₂ t * Real.sin (ϑ t) +
        deriv ϑ t * deriv V₂ t * Real.cos (ϑ t) - deriv (deriv V₂) t * Real.sin (ϑ t) := by rfl

/-- Witness showing `printedTransientDeriv2` disagrees with the true
second derivative on
Case E2 ($V_1 = V_2 = \text{`caseE2Amp`}$, $\vartheta(s) = \text{`gridOmega`} s$) at $t = 1 / 200$
in **both** coordinates. -/
theorem printedTransientDeriv2_ne_deriv2 :
    let V := caseE2Amp
    let ϑ := fun s ↦ gridOmega * s
    let t : ℝ := 1 / 200
    printedTransientDeriv2 V V ϑ t 0 ≠
        deriv (deriv (transientEllipticVoltage V V ϑ)) t 0 ∧
      printedTransientDeriv2 V V ϑ t 1 ≠
        deriv (deriv (transientEllipticVoltage V V ϑ)) t 1 := by
  intro V ϑ t
  have hV_eq : V = fun s ↦ 12 + 3 * Real.sin (Real.pi * s) := funext caseE2Amp_def
  have hV_cd : ContDiff ℝ 2 V := by
    rw [hV_eq]
    exact contDiff_const.add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hϑ_cd : ContDiff ℝ 2 ϑ := contDiff_const.mul contDiff_id
  have hdV : ∀ s, deriv V s = 3 * Real.pi * Real.cos (Real.pi * s) := fun s ↦ by
    rw [hV_eq]
    exact ((((hasDerivAt_id' s).const_mul Real.pi).sin.const_mul 3).const_add 12).congr_deriv
      (by ring) |>.deriv
  have hd2V : deriv (deriv V) t = -(3 * Real.pi ^ 2 * Real.sin (Real.pi * t)) := by
    rw [funext hdV]
    exact (((hasDerivAt_id' t).const_mul Real.pi).cos.const_mul (3 * Real.pi)).congr_deriv
      (by ring) |>.deriv
  have hdϑ : ∀ s, deriv ϑ s = gridOmega := fun s ↦
    ((hasDerivAt_id' s).const_mul gridOmega).congr_deriv (by ring) |>.deriv
  have hd2ϑ : deriv (deriv ϑ) t = 0 := by rw [funext hdϑ, deriv_const]
  have hθ : ϑ t = Real.pi / 2 := by dsimp only [ϑ, t]; rw [gridOmega_def]; ring
  rw [deriv2_transientEllipticVoltage hV_cd.contDiffAt hV_cd.contDiffAt hϑ_cd.contDiffAt,
    printedTransientDeriv2_apply_zero, printedTransientDeriv2_apply_one, vec2_zero, vec2_one,
    hdV t, hd2V, hdϑ t, hd2ϑ, hθ, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hcos_pt : Real.cos (Real.pi * t) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by dsimp only [t]; linarith [Real.pi_pos],
      by dsimp only [t]; linarith [Real.pi_pos]⟩).ne'
  have hV_pos : 0 < V t := by
    change 0 < caseE2Amp t
    rw [caseE2Amp_def]; linarith [Real.neg_one_le_sin (Real.pi * t)]
  have hsin_pt : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_mem_Icc ⟨by dsimp only [t]; positivity,
      by dsimp only [t]; linarith [Real.pi_pos]⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : gridOmega * (3 * Real.pi * Real.cos (Real.pi * t)) = 0 := by linarith
    exact (mul_ne_zero gridOmega_pos.ne' (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      hcos_pt)) hmul
  · have h1 : 0 < gridOmega ^ 2 * V t := mul_pos (sq_pos_of_ne_zero gridOmega_pos.ne') hV_pos
    have h2 : 0 ≤ 3 * Real.pi ^ 2 * Real.sin (Real.pi * t) := by positivity
    linarith

/-- Exact first bracket of `transientEllipticVoltage`:
$[v(t), \dot{v}(t)] = \dot{\vartheta}(t) V_1(t) V_2(t) +
(V_1(t)\dot{V}_2(t) - \dot{V}_1(t) V_2(t))\cos\vartheta(t)\sin\vartheta(t)$. -/
theorem planarDetForm_transientEllipticVoltage {V₁ V₂ ϑ : ℝ → ℝ} {t : ℝ}
    (hV₁ : DifferentiableAt ℝ V₁ t) (hV₂ : DifferentiableAt ℝ V₂ t)
    (hϑ : DifferentiableAt ℝ ϑ t) :
    planarDetForm
        ![transientEllipticVoltage V₁ V₂ ϑ t, deriv (transientEllipticVoltage V₁ V₂ ϑ) t] =
      deriv ϑ t * V₁ t * V₂ t +
        (V₁ t * deriv V₂ t - deriv V₁ t * V₂ t) * Real.cos (ϑ t) * Real.sin (ϑ t) := by
  rw [deriv_transientEllipticVoltage hV₁ hV₂ hϑ, planarDetForm_apply,
    transientEllipticVoltage_apply_zero, transientEllipticVoltage_apply_one, vec2_zero, vec2_one]
  linear_combination deriv ϑ t * V₁ t * V₂ t * Real.sin_sq_add_cos_sq (ϑ t)

/-- **Exact affine frequency recovery on constant-amplitude frequency-modulated ellipses**: when
$V_1, V_2 \neq 0$ are constant, $\vartheta$ is $C^2$ at $t$, and $\dot{\vartheta}(t) > 0$,
$\omega_a(v)(t) = \dot{\vartheta}(t)$ identically. -/
theorem affineInstFreq_transientEllipticVoltage_const_amp {V₁ V₂ : ℝ} (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0)
    {ϑ : ℝ → ℝ} {t : ℝ} (hϑ : ContDiffAt ℝ 2 ϑ t) (hϑ' : 0 < deriv ϑ t) :
    affineInstFreq (transientEllipticVoltage (fun _ ↦ V₁) (fun _ ↦ V₂) ϑ) t = deriv ϑ t := by
  have hconst : ∀ (a : ℝ), deriv (deriv (fun _ : ℝ ↦ a)) t = 0 := fun a ↦ by
    have : deriv (fun _ : ℝ ↦ a) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [this, deriv_const]
  have hb1 : planarDetForm
      ![transientEllipticVoltage (fun _ ↦ V₁) (fun _ ↦ V₂) ϑ t,
        deriv (transientEllipticVoltage (fun _ ↦ V₁) (fun _ ↦ V₂) ϑ) t] =
      deriv ϑ t * V₁ * V₂ := by
    rw [planarDetForm_transientEllipticVoltage (differentiableAt_const _) (differentiableAt_const _)
      ((hϑ.of_le (by norm_num)).differentiableAt one_ne_zero), deriv_const, deriv_const]
    ring
  have hb2 : planarDetForm
      ![deriv (transientEllipticVoltage (fun _ ↦ V₁) (fun _ ↦ V₂) ϑ) t,
        deriv (deriv (transientEllipticVoltage (fun _ ↦ V₁) (fun _ ↦ V₂) ϑ)) t] =
      deriv ϑ t ^ 3 * V₁ * V₂ := by
    rw [deriv_transientEllipticVoltage (differentiableAt_const _) (differentiableAt_const _)
        ((hϑ.of_le (by norm_num)).differentiableAt one_ne_zero),
      deriv2_transientEllipticVoltage contDiffAt_const contDiffAt_const hϑ,
      planarDetForm_apply, vec2_zero, vec2_one, vec2_zero, vec2_one,
      deriv_const, deriv_const, hconst V₁, hconst V₂]
    linear_combination deriv ϑ t ^ 3 * V₁ * V₂ * Real.sin_sq_add_cos_sq (ϑ t)
  rw [affineInstFreq_apply, hb2, hb1,
    show deriv ϑ t ^ 3 * V₁ * V₂ / (deriv ϑ t * V₁ * V₂) = deriv ϑ t ^ 2 by
      field_simp [hϑ'.ne', hV₁, hV₂],
    Real.sqrt_sq hϑ'.le]

private lemma transientElliptic_bracket2_le {a₁ a₂ b₁ b₂ c s co ε : ℝ}
    (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (hsc : s ^ 2 + co ^ 2 = 1) (hsc_prod : |co * s| ≤ 1 / 2)
    (ha₁ : |a₁| ≤ (8 / 7) * ε) (ha₂ : |a₂| ≤ (8 / 7) * ε)
    (hb₁ : |b₁| ≤ (64 / 49) * ε) (hb₂ : |b₂| ≤ (64 / 49) * ε) (hc : |c| ≤ (64 / 49) * ε) :
    |2 * a₁ * a₂ + (a₁ * c * co ^ 2 + a₂ * c * s ^ 2) - (b₁ * co ^ 2 + b₂ * s ^ 2) +
        (a₁ - a₂ + a₁ * b₂ - a₂ * b₁) * (co * s)| ≤ 4 * ε := by
  have h1 : |2 * a₁ * a₂| ≤ (128 / 49) * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have hm := mul_le_mul ha₁ ha₂ (abs_nonneg _) (by positivity)
    linarith [show 2 * ((8 / 7 * ε) * (8 / 7 * ε)) = (128 / 49) * ε ^ 2 by ring]
  have h2 : |a₁ * c * co ^ 2 + a₂ * c * s ^ 2| ≤ (512 / 343) * ε ^ 2 := by
    have ha1c : |a₁ * c| ≤ (512 / 343) * ε ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul ha₁ hc (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ha2c : |a₂ * c| ≤ (512 / 343) * ε ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul ha₂ hc (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht1 : |a₁ * c * co ^ 2| ≤ |a₁ * c| * co ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg co)]
    have ht2 : |a₂ * c * s ^ 2| ≤ |a₂ * c| * s ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    calc
      |a₁ * c * co ^ 2 + a₂ * c * s ^ 2| ≤ |a₁ * c * co ^ 2| + |a₂ * c * s ^ 2| := abs_add_le _ _
      _ ≤ |a₁ * c| * co ^ 2 + |a₂ * c| * s ^ 2 := add_le_add ht1 ht2
      _ ≤ (512 / 343) * ε ^ 2 * co ^ 2 + (512 / 343) * ε ^ 2 * s ^ 2 := by gcongr
      _ = (512 / 343) * ε ^ 2 := by linear_combination (512 / 343) * ε ^ 2 * hsc
  have h3 : |b₁ * co ^ 2 + b₂ * s ^ 2| ≤ (64 / 49) * ε := by
    have ht1 : |b₁ * co ^ 2| ≤ |b₁| * co ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg co)]
    have ht2 : |b₂ * s ^ 2| ≤ |b₂| * s ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    calc
      |b₁ * co ^ 2 + b₂ * s ^ 2| ≤ |b₁ * co ^ 2| + |b₂ * s ^ 2| := abs_add_le _ _
      _ ≤ |b₁| * co ^ 2 + |b₂| * s ^ 2 := add_le_add ht1 ht2
      _ ≤ (64 / 49) * ε * co ^ 2 + (64 / 49) * ε * s ^ 2 := by gcongr
      _ = (64 / 49) * ε := by linear_combination (64 / 49) * ε * hsc
  have h4 : |(a₁ - a₂ + a₁ * b₂ - a₂ * b₁) * (co * s)| ≤ (8 / 7) * ε + (512 / 343) * ε ^ 2 := by
    have hab1 : |a₁ * b₂| ≤ (512 / 343) * ε ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul ha₁ hb₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hab2 : |a₂ * b₁| ≤ (512 / 343) * ε ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul ha₂ hb₁ (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hlin : |a₁ - a₂ + a₁ * b₂ - a₂ * b₁| ≤ (16 / 7) * ε + (1024 / 343) * ε ^ 2 := by
      have htri1 := abs_sub (a₁ - a₂ + a₁ * b₂) (a₂ * b₁)
      have htri2 := abs_add_le (a₁ - a₂) (a₁ * b₂)
      have hsub := abs_sub a₁ a₂
      linarith
    rw [abs_mul]
    exact (mul_le_mul hlin hsc_prod (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have he2 : ε ^ 2 ≤ (1 / 8) * ε := by nlinarith
  have ha := abs_add_le
    (2 * a₁ * a₂ + (a₁ * c * co ^ 2 + a₂ * c * s ^ 2) - (b₁ * co ^ 2 + b₂ * s ^ 2))
    ((a₁ - a₂ + a₁ * b₂ - a₂ * b₁) * (co * s))
  have hb := abs_sub (2 * a₁ * a₂ + (a₁ * c * co ^ 2 + a₂ * c * s ^ 2)) (b₁ * co ^ 2 + b₂ * s ^ 2)
  have hc' := abs_add_le (2 * a₁ * a₂) (a₁ * c * co ^ 2 + a₂ * c * s ^ 2)
  linarith

private lemma transientElliptic_normalized_brackets {V₁ V₂ φ : ℝ → ℝ} {ω₀ t ε : ℝ}
    (hV₁ : ContDiffAt ℝ 2 V₁ t) (hV₂ : ContDiffAt ℝ 2 V₂ t) (hφ : ContDiffAt ℝ 2 φ t)
    (hω : 0 < ω₀) (hV₁t : V₁ t ≠ 0) (hV₂t : V₂ t ≠ 0) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8)
    (hdφ : |deriv φ t| ≤ ε * ω₀) (hddφ : |deriv (deriv φ) t| ≤ ε * ω₀ ^ 2)
    (hdV₁ : |deriv V₁ t| ≤ ε * ω₀ * |V₁ t|) (hddV₁ : |deriv (deriv V₁) t| ≤ ε * ω₀ ^ 2 * |V₁ t|)
    (hdV₂ : |deriv V₂ t| ≤ ε * ω₀ * |V₂ t|) (hddV₂ : |deriv (deriv V₂) t| ≤ ε * ω₀ ^ 2 * |V₂ t|) :
    let ϑ := fun s ↦ ω₀ * s + φ s
    let v := transientEllipticVoltage V₁ V₂ ϑ
    let ωi := ω₀ + deriv φ t
    |planarDetForm ![v t, deriv v t] / (ωi * V₁ t * V₂ t) - 1| ≤ 8 / 7 * ε ∧
      |planarDetForm ![deriv v t, deriv (deriv v) t] / (ωi ^ 3 * V₁ t * V₂ t) - 1| ≤ 4 * ε ∧
      0 < planarDetForm ![v t, deriv v t] / (ωi * V₁ t * V₂ t) ∧
      planarDetForm ![v t, deriv v t] ≠ 0 ∧ 0 < ωi := by
  intro ϑ v ωi
  have hϑ_cd : ContDiffAt ℝ 2 ϑ t := ((contDiff_const.mul contDiff_id).contDiffAt).add hφ
  have hV₁1 := (hV₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hV₂1 := (hV₂.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hϑ1 := (hϑ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hdϑ : deriv ϑ t = ωi :=
    ((((hasDerivAt_id' t).const_mul ω₀).congr_deriv (by ring)).add
      ((hφ.of_le (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv
  have hddϑ : deriv (deriv ϑ) t = deriv (deriv φ) t := by
    have hfun : deriv ϑ =ᶠ[𝓝 t] fun s ↦ ω₀ + deriv φ s := by
      filter_upwards [hφ.eventually (by simp)] with s hs
      exact ((((hasDerivAt_id' s).const_mul ω₀).congr_deriv (by ring)).add
        ((hs.of_le (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv
    exact hfun.deriv_eq.trans
      (((hasDerivAt_const t ω₀).add (hasDerivAt_of_contDiffAt2 hφ).2).congr_deriv (by ring)).deriv
  have hωi_lo : (7 / 8) * ω₀ ≤ ωi := by
    have := (abs_le.mp hdφ).1; dsimp only [ωi]; nlinarith
  have hωi_pos : 0 < ωi := by nlinarith
  have hω0_le : ω₀ ≤ (8 / 7) * ωi := by linarith
  have hω0_sq : ω₀ ^ 2 ≤ (64 / 49) * ωi ^ 2 := by nlinarith
  set a₁ := deriv V₁ t / (ωi * V₁ t)
  set a₂ := deriv V₂ t / (ωi * V₂ t)
  set b₁ := deriv (deriv V₁) t / (ωi ^ 2 * V₁ t)
  set b₂ := deriv (deriv V₂) t / (ωi ^ 2 * V₂ t)
  set c := deriv (deriv ϑ) t / ωi ^ 2
  set s := Real.sin (ϑ t)
  set co := Real.cos (ϑ t)
  have hsc : s ^ 2 + co ^ 2 = 1 := Real.sin_sq_add_cos_sq (ϑ t)
  have hsc_prod : |co * s| ≤ 1 / 2 := abs_cos_mul_sin_le_half (ϑ t)
  have ha₁ : |a₁| ≤ (8 / 7) * ε := by
    rw [abs_div, abs_mul, abs_of_pos hωi_pos, div_le_iff₀ (mul_pos hωi_pos (abs_pos.mpr hV₁t))]
    have h1 : ε * ω₀ * |V₁ t| ≤ ε * ((8 / 7) * ωi) * |V₁ t| := by gcongr
    linarith [show ε * ((8 / 7) * ωi) * |V₁ t| = (8 / 7) * ε * (ωi * |V₁ t|) by ring]
  have ha₂ : |a₂| ≤ (8 / 7) * ε := by
    rw [abs_div, abs_mul, abs_of_pos hωi_pos, div_le_iff₀ (mul_pos hωi_pos (abs_pos.mpr hV₂t))]
    have h1 : ε * ω₀ * |V₂ t| ≤ ε * ((8 / 7) * ωi) * |V₂ t| := by gcongr
    linarith [show ε * ((8 / 7) * ωi) * |V₂ t| = (8 / 7) * ε * (ωi * |V₂ t|) by ring]
  have hb₁ : |b₁| ≤ (64 / 49) * ε := by
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hωi_pos),
      div_le_iff₀ (mul_pos (sq_pos_of_pos hωi_pos) (abs_pos.mpr hV₁t))]
    have h1 : ε * ω₀ ^ 2 * |V₁ t| ≤ ε * ((64 / 49) * ωi ^ 2) * |V₁ t| := by gcongr
    linarith [show ε * ((64 / 49) * ωi ^ 2) * |V₁ t| = (64 / 49) * ε * (ωi ^ 2 * |V₁ t|) by ring]
  have hb₂ : |b₂| ≤ (64 / 49) * ε := by
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hωi_pos),
      div_le_iff₀ (mul_pos (sq_pos_of_pos hωi_pos) (abs_pos.mpr hV₂t))]
    have h1 : ε * ω₀ ^ 2 * |V₂ t| ≤ ε * ((64 / 49) * ωi ^ 2) * |V₂ t| := by gcongr
    linarith [show ε * ((64 / 49) * ωi ^ 2) * |V₂ t| = (64 / 49) * ε * (ωi ^ 2 * |V₂ t|) by ring]
  have hc : |c| ≤ (64 / 49) * ε := by
    rw [show c = deriv (deriv φ) t / ωi ^ 2 by dsimp only [c]; rw [hddϑ],
      abs_div, abs_of_pos (sq_pos_of_pos hωi_pos), div_le_iff₀ (sq_pos_of_pos hωi_pos)]
    have h1 : ε * ω₀ ^ 2 ≤ ε * ((64 / 49) * ωi ^ 2) := by gcongr
    linarith
  have hbr1_eq : planarDetForm ![v t, deriv v t] / (ωi * V₁ t * V₂ t) - 1 =
      (a₂ - a₁) * (co * s) := by
    rw [planarDetForm_transientEllipticVoltage hV₁1 hV₂1 hϑ1, hdϑ]
    dsimp only [a₁, a₂, co, s]; field_simp [hωi_pos.ne', hV₁t, hV₂t]; ring
  have hbr1_le : |planarDetForm ![v t, deriv v t] / (ωi * V₁ t * V₂ t) - 1| ≤ 8 / 7 * ε := by
    rw [hbr1_eq, abs_mul]
    have hdiff : |a₂ - a₁| ≤ (16 / 7) * ε := (abs_sub a₂ a₁).trans (by linarith)
    have hm := mul_le_mul hdiff hsc_prod (abs_nonneg _) (by positivity)
    linarith [show (16 / 7 : ℝ) * ε * (1 / 2) = 8 / 7 * ε by ring]
  have hbr1_pos : 0 < planarDetForm ![v t, deriv v t] / (ωi * V₁ t * V₂ t) := by
    have := (abs_le.mp hbr1_le).1; linarith
  have hbr2_norm : planarDetForm ![deriv v t, deriv (deriv v) t] / (ωi ^ 3 * V₁ t * V₂ t) =
      (a₁ * co - s) * (c * co - s + 2 * a₂ * co + b₂ * s) +
        (a₂ * s + co) * (c * s + co + 2 * a₁ * s - b₁ * co) := by
    rw [deriv_transientEllipticVoltage hV₁1 hV₂1 hϑ1,
      deriv2_transientEllipticVoltage hV₁ hV₂ hϑ_cd, planarDetForm_apply, vec2_zero, vec2_one,
      vec2_zero, vec2_one, hdϑ]
    dsimp only [a₁, a₂, b₁, b₂, c, co, s]
    field_simp [hωi_pos.ne', hV₁t, hV₂t]
    ring
  have hbr2_eq : planarDetForm ![deriv v t, deriv (deriv v) t] / (ωi ^ 3 * V₁ t * V₂ t) - 1 =
      2 * a₁ * a₂ + (a₁ * c * co ^ 2 + a₂ * c * s ^ 2) - (b₁ * co ^ 2 + b₂ * s ^ 2) +
        (a₁ - a₂ + a₁ * b₂ - a₂ * b₁) * (co * s) := by
    rw [hbr2_norm]
    calc
      (a₁ * co - s) * (c * co - s + 2 * a₂ * co + b₂ * s) +
            (a₂ * s + co) * (c * s + co + 2 * a₁ * s - b₁ * co) - 1
          = (s ^ 2 + co ^ 2 - 1) + 2 * a₁ * a₂ * (s ^ 2 + co ^ 2) +
              (a₁ * c * co ^ 2 + a₂ * c * s ^ 2) - (b₁ * co ^ 2 + b₂ * s ^ 2) +
              (a₁ - a₂ + a₁ * b₂ - a₂ * b₁) * (co * s) := by ring
      _ = 2 * a₁ * a₂ + (a₁ * c * co ^ 2 + a₂ * c * s ^ 2) - (b₁ * co ^ 2 + b₂ * s ^ 2) +
            (a₁ - a₂ + a₁ * b₂ - a₂ * b₁) * (co * s) := by rw [hsc]; ring
  have hbr2_le : |planarDetForm ![deriv v t, deriv (deriv v) t] / (ωi ^ 3 * V₁ t * V₂ t) - 1| ≤
      4 * ε :=
    hbr2_eq ▸ transientElliptic_bracket2_le hε0 hε8 hsc hsc_prod ha₁ ha₂ hb₁ hb₂ hc
  have hbr1_ne : planarDetForm ![v t, deriv v t] ≠ 0 := by
    intro h0; rw [h0, zero_div] at hbr1_pos; exact lt_irrefl 0 hbr1_pos
  exact ⟨hbr1_le, hbr2_le, hbr1_pos, hbr1_ne, hωi_pos⟩

/-- Non-inflectionality of `transientEllipticVoltage` under slow phase and
amplitude
modulation (`ε ≤ 1 / 8`). -/
theorem planarDetForm_transientEllipticVoltage_ne_zero_of_slowModulation
    {V₁ V₂ φ : ℝ → ℝ} {ω₀ t ε : ℝ}
    (hV₁ : ContDiffAt ℝ 2 V₁ t) (hV₂ : ContDiffAt ℝ 2 V₂ t) (hφ : ContDiffAt ℝ 2 φ t)
    (hω : 0 < ω₀) (hV₁t : V₁ t ≠ 0) (hV₂t : V₂ t ≠ 0) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8)
    (hdφ : |deriv φ t| ≤ ε * ω₀) (hddφ : |deriv (deriv φ) t| ≤ ε * ω₀ ^ 2)
    (hdV₁ : |deriv V₁ t| ≤ ε * ω₀ * |V₁ t|) (hddV₁ : |deriv (deriv V₁) t| ≤ ε * ω₀ ^ 2 * |V₁ t|)
    (hdV₂ : |deriv V₂ t| ≤ ε * ω₀ * |V₂ t|) (hddV₂ : |deriv (deriv V₂) t| ≤ ε * ω₀ ^ 2 * |V₂ t|) :
    planarDetForm
        ![transientEllipticVoltage V₁ V₂ (fun s ↦ ω₀ * s + φ s) t,
          deriv (transientEllipticVoltage V₁ V₂ (fun s ↦ ω₀ * s + φ s)) t] ≠ 0 :=
  (transientElliptic_normalized_brackets hV₁ hV₂ hφ hω hV₁t hV₂t hε0 hε8
    hdφ hddφ hdV₁ hddV₁ hdV₂ hddV₂).2.2.2.1

/-- **Quantitative tracking bound for `\label{eq:IF}` under slow modulation** (`ε ≤ 1 / 8`):
$|\omega_a(v)(t) - (\omega_0 + \dot{\varphi}(t))| \le 8\,\varepsilon\,\omega_0$. -/
theorem abs_affineInstFreq_transientEllipticVoltage_sub_le
    {V₁ V₂ φ : ℝ → ℝ} {ω₀ t ε : ℝ}
    (hV₁ : ContDiffAt ℝ 2 V₁ t) (hV₂ : ContDiffAt ℝ 2 V₂ t) (hφ : ContDiffAt ℝ 2 φ t)
    (hω : 0 < ω₀) (hV₁t : V₁ t ≠ 0) (hV₂t : V₂ t ≠ 0) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8)
    (hdφ : |deriv φ t| ≤ ε * ω₀) (hddφ : |deriv (deriv φ) t| ≤ ε * ω₀ ^ 2)
    (hdV₁ : |deriv V₁ t| ≤ ε * ω₀ * |V₁ t|) (hddV₁ : |deriv (deriv V₁) t| ≤ ε * ω₀ ^ 2 * |V₁ t|)
    (hdV₂ : |deriv V₂ t| ≤ ε * ω₀ * |V₂ t|) (hddV₂ : |deriv (deriv V₂) t| ≤ ε * ω₀ ^ 2 * |V₂ t|) :
    |affineInstFreq (transientEllipticVoltage V₁ V₂ (fun s ↦ ω₀ * s + φ s)) t -
        (ω₀ + deriv φ t)| ≤ 8 * ε * ω₀ := by
  obtain ⟨h1, h2, hd₁_pos, hbr1_ne, hωi_pos⟩ :=
    transientElliptic_normalized_brackets hV₁ hV₂ hφ hω hV₁t hV₂t hε0 hε8
      hdφ hddφ hdV₁ hddV₁ hdV₂ hddV₂
  set v := transientEllipticVoltage V₁ V₂ (fun s ↦ ω₀ * s + φ s)
  set ωi := ω₀ + deriv φ t
  set d₁ := planarDetForm ![v t, deriv v t] / (ωi * V₁ t * V₂ t)
  set d₂ := planarDetForm ![deriv v t, deriv (deriv v) t] / (ωi ^ 3 * V₁ t * V₂ t)
  have hd₁_lo : 6 / 7 ≤ d₁ := by have := (abs_le.mp h1).1; linarith
  have hd₁_hi : d₁ ≤ 8 / 7 := by have := (abs_le.mp h1).2; linarith
  have hd₂_lo : 1 / 2 ≤ d₂ := by have := (abs_le.mp h2).1; linarith
  have hr_lo : 1 / 4 ≤ d₂ / d₁ := by rw [le_div_iff₀ hd₁_pos]; linarith
  have hB : |d₂ - 1| + |d₁ - 1| ≤ 4 * ε + (8 / 7) * ε := add_le_add h2 h1
  have hsqrt_le : |Real.sqrt (d₂ / d₁) - 1| ≤ 4 * ε := by
    have hs := sqrt_ratio_sub_one_le (by norm_num : (0 : ℝ) < 6 / 7) hd₁_lo hd₁_pos hr_lo hB
    have hcoef : (2 / 3 : ℝ) * (6 / 7)⁻¹ * (4 + 8 / 7) ≤ 4 := by norm_num
    calc
      |Real.sqrt (d₂ / d₁) - 1| ≤ (2 / 3) * (6 / 7)⁻¹ * (4 * ε + (8 / 7) * ε) := hs
      _ = ((2 / 3 : ℝ) * (6 / 7)⁻¹ * (4 + 8 / 7)) * ε := by ring
      _ ≤ 4 * ε := mul_le_mul_of_nonneg_right hcoef hε0
  have hratio_eq : planarDetForm ![deriv v t, deriv (deriv v) t] / planarDetForm ![v t, deriv v t] =
      ωi ^ 2 * (d₂ / d₁) := by dsimp only [d₁, d₂]; field_simp [hbr1_ne, hωi_pos.ne', hV₁t, hV₂t]
  have hfreq_eq : affineInstFreq v t = ωi * Real.sqrt (d₂ / d₁) := by
    rw [affineInstFreq_apply, hratio_eq, Real.sqrt_mul (sq_nonneg ωi), Real.sqrt_sq hωi_pos.le]
  have hωi_hi : ωi ≤ (9 / 8) * ω₀ := by have := (abs_le.mp hdφ).2; dsimp only [ωi]; nlinarith
  rw [hfreq_eq, show ωi * Real.sqrt (d₂ / d₁) - ωi = ωi * (Real.sqrt (d₂ / d₁) - 1) by ring,
    abs_mul, abs_of_pos hωi_pos]
  have hprod := mul_le_mul hωi_hi hsqrt_le (abs_nonneg _) (by positivity)
  have hbound : ((9 / 8) * ω₀) * (4 * ε) ≤ 8 * ε * ω₀ := by nlinarith [mul_nonneg hε0 hω.le]
  exact hprod.trans hbound

/-- **Quantitative tracking bound against nominal frequency $\omega_0$** (`ε ≤ 1 / 8`):
$|\omega_a(v)(t) - \omega_0| \le 9\,\varepsilon\,\omega_0$. -/
theorem abs_affineInstFreq_transientEllipticVoltage_sub_omega_le
    {V₁ V₂ φ : ℝ → ℝ} {ω₀ t ε : ℝ}
    (hV₁ : ContDiffAt ℝ 2 V₁ t) (hV₂ : ContDiffAt ℝ 2 V₂ t) (hφ : ContDiffAt ℝ 2 φ t)
    (hω : 0 < ω₀) (hV₁t : V₁ t ≠ 0) (hV₂t : V₂ t ≠ 0) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 8)
    (hdφ : |deriv φ t| ≤ ε * ω₀) (hddφ : |deriv (deriv φ) t| ≤ ε * ω₀ ^ 2)
    (hdV₁ : |deriv V₁ t| ≤ ε * ω₀ * |V₁ t|) (hddV₁ : |deriv (deriv V₁) t| ≤ ε * ω₀ ^ 2 * |V₁ t|)
    (hdV₂ : |deriv V₂ t| ≤ ε * ω₀ * |V₂ t|) (hddV₂ : |deriv (deriv V₂) t| ≤ ε * ω₀ ^ 2 * |V₂ t|) :
    |affineInstFreq (transientEllipticVoltage V₁ V₂ (fun s ↦ ω₀ * s + φ s)) t - ω₀| ≤
      9 * ε * ω₀ := by
  have hsub := abs_affineInstFreq_transientEllipticVoltage_sub_le hV₁ hV₂ hφ hω hV₁t hV₂t hε0 hε8
    hdφ hddφ hdV₁ hddV₁ hdV₂ hddV₂
  have htri := abs_add_le
    (affineInstFreq (transientEllipticVoltage V₁ V₂ (fun s ↦ ω₀ * s + φ s)) t - (ω₀ + deriv φ t))
    (deriv φ t)
  rw [show affineInstFreq (transientEllipticVoltage V₁ V₂ (fun s ↦ ω₀ * s + φ s)) t -
      (ω₀ + deriv φ t) + deriv φ t =
      affineInstFreq (transientEllipticVoltage V₁ V₂ (fun s ↦ ω₀ * s + φ s)) t - ω₀ by ring] at htri
  linarith

/-- **Reference-amplitude slow-modulation tracking bound** directly matching `\label{eq:cond1}` and
`\label{eq:cond2}` normalized by positive average amplitudes $\langle V_i \rangle$
(`Vᵢ_avg / 2 ≤ |Vᵢ t|`, `ε ≤ 1 / 16`). -/
theorem abs_affineInstFreq_transientEllipticVoltage_sub_le_of_avg
    {V₁ V₂ φ : ℝ → ℝ} {V₁_avg V₂_avg ω₀ t ε : ℝ}
    (hV₁ : ContDiffAt ℝ 2 V₁ t) (hV₂ : ContDiffAt ℝ 2 V₂ t) (hφ : ContDiffAt ℝ 2 φ t)
    (hω : 0 < ω₀) (havg₁ : 0 < V₁_avg) (havg₂ : 0 < V₂_avg)
    (hlow₁ : V₁_avg / 2 ≤ |V₁ t|) (hlow₂ : V₂_avg / 2 ≤ |V₂ t|)
    (hε0 : 0 ≤ ε) (hε16 : ε ≤ 1 / 16)
    (hdφ : |deriv φ t| ≤ ε * ω₀) (hddφ : |deriv (deriv φ) t| ≤ ε * ω₀ ^ 2)
    (hdV₁ : |deriv (fun s ↦ V₁ s / V₁_avg) t| ≤ ε * ω₀)
    (hddV₁ : |deriv (deriv (fun s ↦ V₁ s / V₁_avg)) t| ≤ ε * ω₀ ^ 2)
    (hdV₂ : |deriv (fun s ↦ V₂ s / V₂_avg) t| ≤ ε * ω₀)
    (hddV₂ : |deriv (deriv (fun s ↦ V₂ s / V₂_avg)) t| ≤ ε * ω₀ ^ 2) :
    |affineInstFreq (transientEllipticVoltage V₁ V₂ (fun s ↦ ω₀ * s + φ s)) t -
        (ω₀ + deriv φ t)| ≤ 16 * ε * ω₀ := by
  have hV₁t : V₁ t ≠ 0 := abs_pos.mp (by linarith)
  have hV₂t : V₂ t ≠ 0 := abs_pos.mp (by linarith)
  have hdiv : ∀ (f : ℝ → ℝ) (a M : ℝ), 0 < a → 0 ≤ M → a / 2 ≤ |f t| →
      |deriv (fun s ↦ f s / a) t| ≤ M → |deriv f t| ≤ (2 * M) * |f t| := fun f a M ha hM0 hl hd ↦ by
    have h1 : deriv (fun s ↦ f s / a) t = deriv f t / a := by
      rw [show (fun s ↦ f s / a) = fun s ↦ a⁻¹ * f s from funext fun s ↦ div_eq_inv_mul _ _,
        deriv_const_mul_field, div_eq_inv_mul]
    rw [h1, abs_div, abs_of_pos ha, div_le_iff₀ ha] at hd
    have h2 : M * a ≤ M * (2 * |f t|) := mul_le_mul_of_nonneg_left (by linarith) hM0
    linarith
  have hdiv2 : ∀ (f : ℝ → ℝ) (a M : ℝ), 0 < a → 0 ≤ M → a / 2 ≤ |f t| →
      |deriv (deriv (fun s ↦ f s / a)) t| ≤ M → |deriv (deriv f) t| ≤ (2 * M) * |f t| :=
    fun f a M ha hM0 hl hd ↦ by
      have h1 : ∀ s, deriv (fun r ↦ f r / a) s = deriv f s / a := fun s ↦ by
        rw [show (fun r ↦ f r / a) = fun r ↦ a⁻¹ * f r from funext fun r ↦ div_eq_inv_mul _ _,
          deriv_const_mul_field, div_eq_inv_mul]
      have h2 : deriv (deriv (fun s ↦ f s / a)) t = deriv (deriv f) t / a := by
        rw [funext h1, show (fun s ↦ deriv f s / a) = fun s ↦ a⁻¹ * deriv f s from
          funext fun s ↦ div_eq_inv_mul _ _, deriv_const_mul_field, div_eq_inv_mul]
      rw [h2, abs_div, abs_of_pos ha, div_le_iff₀ ha] at hd
      have h3 : M * a ≤ M * (2 * |f t|) := mul_le_mul_of_nonneg_left (by linarith) hM0
      linarith
  have hdφ' : |deriv φ t| ≤ (2 * ε) * ω₀ := by nlinarith [mul_nonneg hε0 hω.le]
  have hddφ' : |deriv (deriv φ) t| ≤ (2 * ε) * ω₀ ^ 2 := by
    nlinarith [mul_nonneg hε0 (sq_nonneg ω₀)]
  have hdV₁' := hdiv V₁ V₁_avg (ε * ω₀) havg₁ (by positivity) hlow₁ hdV₁
  have hddV₁' := hdiv2 V₁ V₁_avg (ε * ω₀ ^ 2) havg₁ (by positivity) hlow₁ hddV₁
  have hdV₂' := hdiv V₂ V₂_avg (ε * ω₀) havg₂ (by positivity) hlow₂ hdV₂
  have hddV₂' := hdiv2 V₂ V₂_avg (ε * ω₀ ^ 2) havg₂ (by positivity) hlow₂ hddV₂
  simpa [show 8 * (2 * ε) * ω₀ = 16 * ε * ω₀ by ring] using
    abs_affineInstFreq_transientEllipticVoltage_sub_le hV₁ hV₂ hφ hω hV₁t hV₂t (by positivity)
      (by linarith) hdφ' hddφ'
      (by simpa [mul_assoc] using hdV₁') (by simpa [mul_assoc] using hddV₁')
      (by simpa [mul_assoc] using hdV₂') (by simpa [mul_assoc] using hddV₂')

/-- Fifth-harmonic distorted elliptical voltage illustrating inflection-point sign changes
(`\label{sub:vt}`, line 367):
$v(t) = \bigl(\cos(\omega_0 t) + \frac{1}{4}\cos(5\omega_0 t),\,
\sin(\omega_0 t) - \frac{1}{4}\sin(5\omega_0 t)\bigr)$. -/
noncomputable def harmonicDistortedEllipticVoltage (ω₀ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (ω₀ * t) + (1 / 4) * Real.cos (5 * ω₀ * t),
    Real.sin (ω₀ * t) - (1 / 4) * Real.sin (5 * ω₀ * t)]

/-- Definitional equality for `harmonicDistortedEllipticVoltage`. -/
lemma harmonicDistortedEllipticVoltage_def (ω₀ t : ℝ) :
    harmonicDistortedEllipticVoltage ω₀ t =
      !₂[Real.cos (ω₀ * t) + (1 / 4) * Real.cos (5 * ω₀ * t),
        Real.sin (ω₀ * t) - (1 / 4) * Real.sin (5 * ω₀ * t)] := by rfl

@[simp, grind =]
lemma harmonicDistortedEllipticVoltage_apply_zero (ω₀ t : ℝ) :
    harmonicDistortedEllipticVoltage ω₀ t 0 =
      Real.cos (ω₀ * t) + (1 / 4) * Real.cos (5 * ω₀ * t) := by rfl

@[simp, grind =]
lemma harmonicDistortedEllipticVoltage_apply_one (ω₀ t : ℝ) :
    harmonicDistortedEllipticVoltage ω₀ t 1 =
      Real.sin (ω₀ * t) - (1 / 4) * Real.sin (5 * ω₀ * t) := by rfl

private lemma deriv_harmonicDistortedEllipticVoltage (ω₀ t : ℝ) :
    deriv (harmonicDistortedEllipticVoltage ω₀) t =
      !₂[-ω₀ * Real.sin (ω₀ * t) - (5 / 4) * ω₀ * Real.sin (5 * ω₀ * t),
        ω₀ * Real.cos (ω₀ * t) - (5 / 4) * ω₀ * Real.cos (5 * ω₀ * t)] := by
  have ha1 : HasDerivAt (fun s ↦ Real.cos (ω₀ * s)) (-ω₀ * Real.sin (ω₀ * t)) t :=
    (((hasDerivAt_id' t).const_mul ω₀).cos).congr_deriv (by ring)
  have hb1 : HasDerivAt (fun s ↦ (1 / 4 : ℝ) * Real.cos (5 * ω₀ * s))
      (-((5 / 4) * ω₀ * Real.sin (5 * ω₀ * t))) t :=
    ((((hasDerivAt_id' t).const_mul (5 * ω₀)).cos).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
  have ha2 : HasDerivAt (fun s ↦ Real.sin (ω₀ * s)) (ω₀ * Real.cos (ω₀ * t)) t :=
    (((hasDerivAt_id' t).const_mul ω₀).sin).congr_deriv (by ring)
  have hb2 : HasDerivAt (fun s ↦ (1 / 4 : ℝ) * Real.sin (5 * ω₀ * s))
      ((5 / 4) * ω₀ * Real.cos (5 * ω₀ * t)) t :=
    ((((hasDerivAt_id' t).const_mul (5 * ω₀)).sin).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
  exact (hasDerivAt_vec2 ((ha1.add hb1).congr_deriv (by ring))
    ((ha2.sub hb2).congr_deriv (by ring))).deriv

/-- For $\omega_0 > 0$, `harmonicDistortedEllipticVoltage` has strictly
negative planar
bracket at $t = 0$: $[v(0), \dot{v}(0)] = -(5 / 16)\,\omega_0 < 0$. -/
theorem planarDetForm_harmonicDistortedEllipticVoltage_zero_neg {ω₀ : ℝ} (hω : 0 < ω₀) :
    planarDetForm
        ![harmonicDistortedEllipticVoltage ω₀ 0,
          deriv (harmonicDistortedEllipticVoltage ω₀) 0] < 0 := by
  rw [deriv_harmonicDistortedEllipticVoltage, planarDetForm_apply,
    harmonicDistortedEllipticVoltage_apply_zero, harmonicDistortedEllipticVoltage_apply_one,
    vec2_zero, vec2_one]
  norm_num; linarith

/-- For $\omega_0 > 0$, `harmonicDistortedEllipticVoltage` has strictly
positive planar
bracket at $t = \pi / (5\omega_0)$, witnessing sign change across an inflection point. -/
theorem planarDetForm_harmonicDistortedEllipticVoltage_pos_at_pi_div_five {ω₀ : ℝ} (hω : 0 < ω₀) :
    0 < planarDetForm
        ![harmonicDistortedEllipticVoltage ω₀ (Real.pi / (5 * ω₀)),
          deriv (harmonicDistortedEllipticVoltage ω₀) (Real.pi / (5 * ω₀))] := by
  rw [deriv_harmonicDistortedEllipticVoltage, planarDetForm_apply,
    harmonicDistortedEllipticVoltage_apply_zero, harmonicDistortedEllipticVoltage_apply_one,
    vec2_zero, vec2_one, show 5 * ω₀ * (Real.pi / (5 * ω₀)) = Real.pi by field_simp [hω.ne'],
    show ω₀ * (Real.pi / (5 * ω₀)) = Real.pi / 5 by field_simp [hω.ne'], Real.cos_pi, Real.sin_pi]
  have hcos_pos : 0 < Real.cos (Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hid : (Real.cos (Real.pi / 5) + 1 / 4 * (-1)) *
      (ω₀ * Real.cos (Real.pi / 5) - 5 / 4 * ω₀ * (-1)) -
      (Real.sin (Real.pi / 5) - 1 / 4 * 0) * (-ω₀ * Real.sin (Real.pi / 5) - 5 / 4 * ω₀ * 0) =
      ω₀ * (11 / 16 + Real.cos (Real.pi / 5)) := by
    linear_combination ω₀ * Real.cos_sq_add_sin_sq (Real.pi / 5)
  rw [hid]
  exact mul_pos hω (by linarith)

end TransientEllipticalVoltages

end Papers.arxiv_2310_12299
