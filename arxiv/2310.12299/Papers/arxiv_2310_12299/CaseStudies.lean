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

public import Papers.arxiv_2310_12299.ClarkeTransform

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytical Three-Phase and Single-Phase Case Studies

Analytical waveform families, power-invariant Clarke trajectories, and instantaneous frequency
benchmarks from the case-study section of Alshawabkeh, Tzounas, Molina-García, and Milano
(`arXiv:2310.12299v2`):

1. **General three-phase sinusoidal family**: `threePhaseWaveform` and its Clarke projection
   `clarkeThreePhaseWaveform`, exact constant-area bracket identities and affine frequency
   recovery $\omega_a = \omega_0$ for arbitrary unbalanced stationary amplitudes and phase shifts
   (`stationaryThreePhaseArea`, `planarDetForm_stationary_clarkeThreePhaseWaveform`,
   `affineInstFreq_stationary_clarkeThreePhaseWaveform`), and balanced modulated circle or
   spiral reductions (`clarkeThreePhaseWaveform_balanced`,
   `frenetInstFreq_clarkeThreePhaseWaveform_balanced`,
   `affineInstFreq_sq_clarkeThreePhaseWaveform_balanced_zero_phase`).
2. **Three-phase benchmarks E1–E7** at nominal grid angular frequency
   $\omega_0 = 100\pi\;\mathrm{rad/s}$ (`gridOmega`): balanced stationary (E1), balanced
   amplitude-modulated (E2, including both exact radial-modulation invariance of $\omega_\kappa$ and
   literal non-constancy plus a uniform $10^{-4}\;\mathrm{pu}$ accuracy bound for $\omega_a$),
   unbalanced magnitudes and phase shifts (E3–E5, proving exact constancy of $\omega_a$, global
   non-inflectionality of E4, and $100\;\mathrm{Hz}$ periodicity and non-constancy of
   $\omega_\kappa$ on E3 and E5), and time-varying synchronous and unbalanced phase swings (E6–E7,
   establishing exact $\omega_\kappa$ tracking on E6 and global non-inflectionality on E6 and E7).
3. **Single-phase benchmark and transport-delay quadrature**: the damped phase-oscillation test
   signal `singlePhaseCaseSignal` and its analytical instantaneous frequency, together with
   the transport-delay quadrature lift `delayQuadratureLift` $t \mapsto (v(t), v(t - \tau))$,
   proving exact circularity at nominal quarter-period delay, norm and $\omega_\kappa$ ripple under
   off-nominal frequency when $\cos(\omega_1 \tau) \neq 0$, and exact $\omega_a = \omega_1$
   recovery whenever $\sin(\omega_1 \tau) \neq 0$.

Empirical 10.25 kHz DFIG stator fault recordings post-processed with digital Butterworth and IIR
filters in `\label{sub:realdata}` do not specify closed-form waveform equations in the source text
and are outside the analytical scope of this module.

## Main declarations

- `threePhaseWaveform`, `clarkeThreePhaseWaveform`, `stationaryThreePhaseArea`,
  `planarDetForm_stationary_clarkeThreePhaseWaveform`,
  `affineInstFreq_stationary_clarkeThreePhaseWaveform`, `clarkeThreePhaseWaveform_balanced`,
  `norm_sq_clarkeThreePhaseWaveform_balanced`, `frenetInstFreq_clarkeThreePhaseWaveform_balanced`,
  `affineInstFreq_sq_clarkeThreePhaseWaveform_balanced_zero_phase`.
- `gridOmega`, `clarkeCaseE1`, `clarkeCaseE2`, `frenetInstFreq_clarkeCaseE2`,
  `affineInstFreq_clarkeCaseE2_zero_eq`, `affineInstFreq_clarkeCaseE2_not_const`,
  `abs_affineInstFreq_clarkeCaseE2_pu_sub_one_le`, `clarkeCaseE3`, `affineInstFreq_clarkeCaseE3`,
  `frenetInstFreq_clarkeCaseE3_periodic`, `frenetInstFreq_clarkeCaseE3_not_const`,
  `clarkeCaseE4`, `planarDetForm_clarkeCaseE4_pos`, `clarkeCaseE5`, `affineInstFreq_clarkeCaseE5`,
  `frenetInstFreq_clarkeCaseE5_periodic`, `frenetInstFreq_clarkeCaseE5_not_const`,
  `clarkeCaseE6`, `frenetInstFreq_clarkeCaseE6`, `planarDetForm_clarkeCaseE6_pos`,
  `clarkeCaseE7`, `contDiff_clarkeCaseE7`, `planarDetForm_clarkeCaseE7_pos`.
- `singlePhaseCasePhase`, `singlePhaseCaseSignal`, `deriv_singlePhaseCaseTotalPhase`,
  `delayQuadratureLift`, `delayQuadratureLift_stationary_sin`,
  `affineInstFreq_delayQuadratureLift_sin`, `affineInstFreq_delayQuadratureLift_stationary_sin`,
  `delayQuadratureLift_offNominal_norm_not_const`,
  `frenetInstFreq_delayQuadratureLift_sin_not_const`.

## Source correspondence

- `freqaffine.tex`:
  - Three-phase family (lines 451–467): `threePhaseWaveform`, `clarkeThreePhaseWaveform`,
    `stationaryThreePhaseArea`, `planarDetForm_stationary_clarkeThreePhaseWaveform`,
    `affineInstFreq_stationary_clarkeThreePhaseWaveform`, `clarkeThreePhaseWaveform_balanced`,
    `frenetInstFreq_clarkeThreePhaseWaveform_balanced`,
    `affineInstFreq_sq_clarkeThreePhaseWaveform_balanced_zero_phase`.
  - Balanced voltage E1–E2 (lines 469–502): `gridOmega`, `caseE1Waveform`, `clarkeCaseE1`,
    `norm_sq_clarkeCaseE1`, `affineInstFreq_clarkeCaseE1`, `frenetInstFreq_clarkeCaseE1`,
    `caseE2Amp`, `caseE2Waveform`, `clarkeCaseE2`, `frenetInstFreq_clarkeCaseE2`,
    `affineInstFreq_clarkeCaseE2_zero_eq`, `abs_affineInstFreq_clarkeCaseE2_pu_sub_one_le`.
  - Unbalanced voltage E3–E5 (lines 505–574): `caseE3Waveform`, `clarkeCaseE3`,
    `planarDetForm_clarkeCaseE3`, `affineInstFreq_clarkeCaseE3`,
    `frenetInstFreq_clarkeCaseE3_periodic`, `frenetInstFreq_clarkeCaseE3_not_const`,
    `caseE4AmpB`, `caseE4Waveform`, `clarkeCaseE4`, `planarDetForm_clarkeCaseE4_pos`,
    `caseE5Waveform`, `clarkeCaseE5`, `planarDetForm_clarkeCaseE5`, `affineInstFreq_clarkeCaseE5`,
    `frenetInstFreq_clarkeCaseE5_periodic`, `frenetInstFreq_clarkeCaseE5_not_const`.
  - Time-varying frequency E6–E7 (lines 577–611): `caseE6Phase`, `caseE6Waveform`, `clarkeCaseE6`,
    `frenetInstFreq_clarkeCaseE6`, `planarDetForm_clarkeCaseE6_pos`, `caseE7PhaseC`,
    `caseE7Waveform`, `clarkeCaseE7`, `contDiff_clarkeCaseE7`, `planarDetForm_clarkeCaseE7_pos`.
  - Single-phase benchmark `\label{eq:single:ex}` and quarter-period delay quadrature (lines
    683–697): `singlePhaseCasePhase`, `singlePhaseCaseSignal`, `contDiff_singlePhaseCaseSignal`,
    `deriv_singlePhaseCaseTotalPhase`, `delayQuadratureLift`,
    `delayQuadratureLift_stationary_sin`, `norm_sq_delayQuadratureLift_stationary_sin`,
    `affineInstFreq_delayQuadratureLift_stationary_sin`,
    `delayQuadratureLift_offNominal_norm_not_const`,
    `frenetInstFreq_delayQuadratureLift_sin_not_const`, `affineInstFreq_delayQuadratureLift_sin`.

## Formalization Notes

- Statement discrepancy on line 478 (`arXiv:2310.12299v2`): discussing balanced
  benchmarks E1 and E2 ($V_i(t) = 12 + 3\sin(\pi t)\;\mathrm{kV}$, $\varphi_i = 0$), the prose
  writes that the $(\alpha, \beta)$ trajectory is a circle and that both geometric estimators return
  a constant frequency ($\omega_a = \omega_\kappa = 1\;\mathrm{pu}$, $\forall t$). For E2 the radius
  varies with time (`norm_clarkeCaseE2_not_const`); while $\omega_\kappa = 1\;\mathrm{pu}$ holds
  identically (`frenetInstFreq_clarkeCaseE2`), $\omega_a$ includes the radial-envelope perturbation
  $(2\dot{V}^2 - V\ddot{V}) / V^2$ so that
  $\omega_a(0) = \pi\sqrt{10000 + 1/8} \neq 100\pi$ (`affineInstFreq_clarkeCaseE2_zero_eq`,
  `affineInstFreq_clarkeCaseE2_zero_ne_gridOmega`, `affineInstFreq_clarkeCaseE2_not_const`), while
  remaining uniformly within $10^{-4}\;\mathrm{pu}$ of $1\;\mathrm{pu}$ for all $t \in \mathbb{R}$
  (`abs_affineInstFreq_clarkeCaseE2_pu_sub_one_le`).
-/

public section

open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2310_12299

open Affine

section PrivateHelpers

@[simp] private lemma vec2_zero (x y : ℝ) : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 0 = x := rfl
@[simp] private lemma vec2_one (x y : ℝ) : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 1 = y := rfl
@[simp] private lemma vec3_zero (x y z : ℝ) : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 0 = x := rfl
@[simp] private lemma vec3_one (x y z : ℝ) : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 1 = y := rfl
@[simp] private lemma vec3_two (x y z : ℝ) : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 2 = z := rfl

private lemma ext_fin_two {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma ext_fin_three {u v : EuclideanSpace ℝ (Fin 3)} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := by ext i; fin_cases i <;> assumption

private lemma vec2_eq_smul_std (x y : ℝ) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) =
      x • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) + y • !₂[0, 1] :=
  ext_fin_two (by simp) (by simp)

private lemma vec3_eq_smul_std (x y z : ℝ) :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) =
      x • (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        y • !₂[0, 1, 0] + z • !₂[0, 0, 1] :=
  ext_fin_three (by simp) (by simp) (by simp)

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2)))
      (!₂[f', g'] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [show (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f s • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) + g s • !₂[0, 1] from
        funext fun s ↦ vec2_eq_smul_std (f s) (g s),
    vec2_eq_smul_std f' g']
  exact (hf.smul_const _).add (hg.smul_const _)

private lemma hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s, h s] : EuclideanSpace ℝ (Fin 3)))
      (!₂[f', g', h'] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [show (fun s ↦ (!₂[f s, g s, h s] : EuclideanSpace ℝ (Fin 3))) =
      fun s ↦ f s • (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        g s • !₂[0, 1, 0] + h s • !₂[0, 0, 1] from
          funext fun s ↦ vec3_eq_smul_std (f s) (g s) (h s),
    vec3_eq_smul_std f' g' h']
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

private lemma contDiff_vec3 {n : WithTop ℕ∞} {f g h : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun t ↦ (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) := by
  rw [show (fun t ↦ (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) =
      fun t ↦ f t • (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        g t • !₂[0, 1, 0] + h t • !₂[0, 0, 1] from
          funext fun t ↦ vec3_eq_smul_std (f t) (g t) (h t)]
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

private lemma planarDetForm_add_right (x y z : EuclideanSpace ℝ (Fin 2)) :
    planarDetForm ![x, y + z] = planarDetForm ![x, y] + planarDetForm ![x, z] := by
  rw [planarDetForm_apply, planarDetForm_apply, planarDetForm_apply, PiLp.add_apply, PiLp.add_apply]
  ring

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

private lemma inv_sqrt_three_le_one : (Real.sqrt 3)⁻¹ ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  rw [Real.le_sqrt zero_le_one (by positivity)]; norm_num

private lemma sqrt_two_div_three_mul_three_div_two :
    Real.sqrt (2 / 3) * (3 / 2) = Real.sqrt (3 / 2) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; norm_num

private lemma inv_sqrt_two_mul_sqrt_three :
    (Real.sqrt 2)⁻¹ * Real.sqrt 3 = Real.sqrt (3 / 2) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]; norm_num

private lemma clarke_sin_cos_bracket (Va Vb Vc θa θb θc ω : ℝ) :
    planarDetForm
        ![clarkeTransform (!₂[Va * Real.sin θa, Vb * Real.sin θb, Vc * Real.sin θc] :
            EuclideanSpace ℝ (Fin 3)),
          clarkeTransform (!₂[ω * Va * Real.cos θa, ω * Vb * Real.cos θb, ω * Vc * Real.cos θc] :
            EuclideanSpace ℝ (Fin 3))] =
      ω * (Real.sqrt 3)⁻¹ *
        (Va * Vb * Real.sin (θa - θb) + Vb * Vc * Real.sin (θb - θc) +
          Vc * Va * Real.sin (θc - θa)) := by
  rw [planarDetForm_clarkeTransform, vec3_zero, vec3_one, vec3_two, vec3_zero, vec3_one, vec3_two,
    Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring

private lemma norm_clarkeTransform_sq_eq (u : EuclideanSpace ℝ (Fin 3)) :
    ‖clarkeTransform u‖ ^ 2 = (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - (u 0 + u 1 + u 2) ^ 2 / 3 := by
  have h := norm_clarkeTransform_sq_add_zeroSeq_sq u
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rw [div_pow, hs3, EuclideanSpace.norm_sq_eq u, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith

private lemma frenetInstFreq_periodic_of_neg_shift {v : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hv : ∀ t, v (t + T) = -v t) : Function.Periodic (frenetInstFreq v) T := by
  intro t
  have hd : deriv v (t + T) = -deriv v t := by
    calc
      deriv v (t + T) = deriv (fun s ↦ v (s + T)) t := (deriv_comp_add_const v T t).symm
      _ = deriv (fun s ↦ -v s) t := by rw [funext hv]
      _ = -deriv v t := deriv.neg
  have hbr : planarDetForm ![-v t, -deriv v t] = planarDetForm ![v t, deriv v t] := by
    rw [planarDetForm_apply, planarDetForm_apply, PiLp.neg_apply, PiLp.neg_apply, PiLp.neg_apply,
      PiLp.neg_apply]; ring
  rw [frenetInstFreq_apply, frenetInstFreq_apply, hv t, hd, hbr, norm_neg]

end PrivateHelpers

section ThreePhaseWaveforms

/-- Three-phase sinusoidal voltage vector
$\bigl(V_{\mathrm{a}}(t)\sin(\omega_0 t + \varphi_{\mathrm{a}}(t)),\;
V_{\mathrm{b}}(t)\sin(\omega_0 t + \varphi_{\mathrm{b}}(t) - \zeta_{\mathrm{b}}),\;
V_{\mathrm{c}}(t)\sin(\omega_0 t + \varphi_{\mathrm{c}}(t) + \zeta_{\mathrm{c}})\bigr)$
in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def threePhaseWaveform (Va Vb Vc φa φb φc : ℝ → ℝ) (ζb ζc ω₀ t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[Va t * Real.sin (ω₀ * t + φa t), Vb t * Real.sin (ω₀ * t + φb t - ζb),
    Vc t * Real.sin (ω₀ * t + φc t + ζc)]
/-- Definitional equality for `threePhaseWaveform`. -/
lemma threePhaseWaveform_def (Va Vb Vc φa φb φc : ℝ → ℝ) (ζb ζc ω₀ t : ℝ) :
    threePhaseWaveform Va Vb Vc φa φb φc ζb ζc ω₀ t =
      !₂[Va t * Real.sin (ω₀ * t + φa t), Vb t * Real.sin (ω₀ * t + φb t - ζb),
        Vc t * Real.sin (ω₀ * t + φc t + ζc)] := by rfl
@[simp, grind =]
lemma threePhaseWaveform_apply_zero (Va Vb Vc φa φb φc : ℝ → ℝ) (ζb ζc ω₀ t : ℝ) :
    threePhaseWaveform Va Vb Vc φa φb φc ζb ζc ω₀ t 0 = Va t * Real.sin (ω₀ * t + φa t) := by rfl
@[simp, grind =]
lemma threePhaseWaveform_apply_one (Va Vb Vc φa φb φc : ℝ → ℝ) (ζb ζc ω₀ t : ℝ) :
    threePhaseWaveform Va Vb Vc φa φb φc ζb ζc ω₀ t 1 =
      Vb t * Real.sin (ω₀ * t + φb t - ζb) := by rfl
@[simp, grind =]
lemma threePhaseWaveform_apply_two (Va Vb Vc φa φb φc : ℝ → ℝ) (ζb ζc ω₀ t : ℝ) :
    threePhaseWaveform Va Vb Vc φa φb φc ζb ζc ω₀ t 2 =
      Vc t * Real.sin (ω₀ * t + φc t + ζc) := by rfl

private lemma hasDerivAt_threePhaseWaveform {Va Vb Vc φa φb φc : ℝ → ℝ}
    {dVa dVb dVc dφa dφb dφc ζb ζc ω₀ t : ℝ}
    (hVa : HasDerivAt Va dVa t) (hVb : HasDerivAt Vb dVb t) (hVc : HasDerivAt Vc dVc t)
    (hφa : HasDerivAt φa dφa t) (hφb : HasDerivAt φb dφb t) (hφc : HasDerivAt φc dφc t) :
    HasDerivAt (threePhaseWaveform Va Vb Vc φa φb φc ζb ζc ω₀)
      (!₂[dVa * Real.sin (ω₀ * t + φa t) + Va t * (ω₀ + dφa) * Real.cos (ω₀ * t + φa t),
        dVb * Real.sin (ω₀ * t + φb t - ζb) + Vb t * (ω₀ + dφb) * Real.cos (ω₀ * t + φb t - ζb),
        dVc * Real.sin (ω₀ * t + φc t + ζc) + Vc t * (ω₀ + dφc) * Real.cos (ω₀ * t + φc t + ζc)] :
        EuclideanSpace ℝ (Fin 3)) t := by
  have h0 : HasDerivAt (fun s ↦ Va s * Real.sin (ω₀ * s + φa s))
      (dVa * Real.sin (ω₀ * t + φa t) + Va t * (ω₀ + dφa) * Real.cos (ω₀ * t + φa t)) t :=
    (hVa.mul (((hasDerivAt_id' t).const_mul ω₀).add hφa).sin).congr_deriv (by dsimp; ring)
  have h1 : HasDerivAt (fun s ↦ Vb s * Real.sin (ω₀ * s + φb s - ζb))
      (dVb * Real.sin (ω₀ * t + φb t - ζb) + Vb t * (ω₀ + dφb) * Real.cos (ω₀ * t + φb t - ζb)) t :=
    (hVb.mul ((((hasDerivAt_id' t).const_mul ω₀).add hφb).sub_const ζb).sin).congr_deriv
      (by dsimp; ring)
  have h2 : HasDerivAt (fun s ↦ Vc s * Real.sin (ω₀ * s + φc s + ζc))
      (dVc * Real.sin (ω₀ * t + φc t + ζc) + Vc t * (ω₀ + dφc) * Real.cos (ω₀ * t + φc t + ζc)) t :=
    (hVc.mul ((((hasDerivAt_id' t).const_mul ω₀).add hφc).add_const ζc).sin).congr_deriv
      (by dsimp; ring)
  exact hasDerivAt_vec3 h0 h1 h2

/-- Power-invariant Clarke $(\alpha, \beta)$ projection of
`threePhaseWaveform`. -/
noncomputable def clarkeThreePhaseWaveform (Va Vb Vc φa φb φc : ℝ → ℝ) (ζb ζc ω₀ t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  clarkeTransform (threePhaseWaveform Va Vb Vc φa φb φc ζb ζc ω₀ t)
/-- Definitional equality for `clarkeThreePhaseWaveform`. -/
lemma clarkeThreePhaseWaveform_def (Va Vb Vc φa φb φc : ℝ → ℝ) (ζb ζc ω₀ : ℝ) :
    clarkeThreePhaseWaveform Va Vb Vc φa φb φc ζb ζc ω₀ =
      fun t ↦ clarkeTransform (threePhaseWaveform Va Vb Vc φa φb φc ζb ζc ω₀ t) := by rfl
@[grind =]
lemma clarkeThreePhaseWaveform_apply (Va Vb Vc φa φb φc : ℝ → ℝ) (ζb ζc ω₀ t : ℝ) :
    clarkeThreePhaseWaveform Va Vb Vc φa φb φc ζb ζc ω₀ t =
      clarkeTransform (threePhaseWaveform Va Vb Vc φa φb φc ζb ζc ω₀ t) := by rfl

/-- Signed elliptical area factor
$A := \frac{1}{\sqrt{3}}\bigl(V_{\mathrm{a}} V_{\mathrm{b}} \sin\zeta_{\mathrm{b}} +
V_{\mathrm{a}} V_{\mathrm{c}} \sin\zeta_{\mathrm{c}} -
V_{\mathrm{b}} V_{\mathrm{c}} \sin(\zeta_{\mathrm{b}} + \zeta_{\mathrm{c}})\bigr)$
of a stationary three-phase waveform after power-invariant Clarke projection. -/
noncomputable def stationaryThreePhaseArea (Va Vb Vc ζb ζc : ℝ) : ℝ :=
  (Real.sqrt 3)⁻¹ *
    (Va * Vb * Real.sin ζb + Va * Vc * Real.sin ζc - Vb * Vc * Real.sin (ζb + ζc))
/-- Definitional equality for `stationaryThreePhaseArea`. -/
lemma stationaryThreePhaseArea_def (Va Vb Vc ζb ζc : ℝ) :
    stationaryThreePhaseArea Va Vb Vc ζb ζc =
      (Real.sqrt 3)⁻¹ *
        (Va * Vb * Real.sin ζb + Va * Vc * Real.sin ζc - Vb * Vc * Real.sin (ζb + ζc)) := by rfl

/-- **Stationary three-phase Clarke bracket identities**: for constant amplitudes
$(V_{\mathrm{a}}, V_{\mathrm{b}}, V_{\mathrm{c}})$, zero phase offsets, and arbitrary phase shifts
$(\zeta_{\mathrm{b}}, \zeta_{\mathrm{c}})$, the Clarke trajectory $v$ satisfies
$[v(t), \dot{v}(t)] = \omega_0 A$ and $[\dot{v}(t), \ddot{v}(t)] = \omega_0^3 A$ for all $t$. -/
theorem planarDetForm_stationary_clarkeThreePhaseWaveform (Va Vb Vc ζb ζc ω₀ t : ℝ) :
    planarDetForm
        ![clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) 0 0 0 ζb ζc ω₀ t,
          deriv (clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) 0 0 0 ζb ζc ω₀)
            t] =
      ω₀ * stationaryThreePhaseArea Va Vb Vc ζb ζc ∧
    planarDetForm
        ![deriv (clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) 0 0 0 ζb ζc ω₀)
            t,
          deriv (deriv
            (clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) 0 0 0 ζb ζc ω₀))
            t] =
      ω₀ ^ 3 * stationaryThreePhaseArea Va Vb Vc ζb ζc := by
  set u := threePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) 0 0 0 ζb ζc ω₀
  have hcomp : clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) 0 0 0 ζb ζc ω₀ =
      clarkeTransform ∘ u := rfl
  have hu_cd : ContDiff ℝ 2 u := contDiff_vec3
    (contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add
      contDiff_const)))
    (contDiff_const.mul (Real.contDiff_sin.comp (((contDiff_const.mul contDiff_id).add
      contDiff_const).sub contDiff_const)))
    (contDiff_const.mul (Real.contDiff_sin.comp (((contDiff_const.mul contDiff_id).add
      contDiff_const).add contDiff_const)))
  have hdu : ∀ s, HasDerivAt u
      (!₂[ω₀ * Va * Real.cos (ω₀ * s), ω₀ * Vb * Real.cos (ω₀ * s - ζb),
        ω₀ * Vc * Real.cos (ω₀ * s + ζc)] : EuclideanSpace ℝ (Fin 3)) s := fun s ↦ by
    have h0 : HasDerivAt (0 : ℝ → ℝ) 0 s := hasDerivAt_const s 0
    exact (hasDerivAt_threePhaseWaveform (hasDerivAt_const s Va) (hasDerivAt_const s Vb)
      (hasDerivAt_const s Vc) h0 h0 h0).congr_deriv
      (ext_fin_three (by dsimp; ring_nf) (by dsimp; ring_nf) (by dsimp; ring_nf))
  have hd2u : deriv (deriv u) t = -(ω₀ ^ 2) • u t := by
    rw [funext fun s ↦ (hdu s).deriv]
    have h0 : HasDerivAt (fun r ↦ ω₀ * Va * Real.cos (ω₀ * r))
        (-(ω₀ ^ 2) * (Va * Real.sin (ω₀ * t + 0))) t :=
      (((hasDerivAt_id' t).const_mul ω₀).cos.const_mul (ω₀ * Va)).congr_deriv (by simp; ring)
    have h1 : HasDerivAt (fun r ↦ ω₀ * Vb * Real.cos (ω₀ * r - ζb))
        (-(ω₀ ^ 2) * (Vb * Real.sin (ω₀ * t + 0 - ζb))) t :=
      ((((hasDerivAt_id' t).const_mul ω₀).sub_const ζb).cos.const_mul (ω₀ * Vb)).congr_deriv
        (by simp; ring)
    have h2 : HasDerivAt (fun r ↦ ω₀ * Vc * Real.cos (ω₀ * r + ζc))
        (-(ω₀ ^ 2) * (Vc * Real.sin (ω₀ * t + 0 + ζc))) t :=
      ((((hasDerivAt_id' t).const_mul ω₀).add_const ζc).cos.const_mul (ω₀ * Vc)).congr_deriv
        (by simp; ring)
    rw [(hasDerivAt_vec3 h0 h1 h2).deriv]
    exact ext_fin_three (by simp [u]) (by simp [u]) (by simp [u])
  have hbr1 : planarDetForm ![clarkeTransform (u t), clarkeTransform (deriv u t)] =
      ω₀ * stationaryThreePhaseArea Va Vb Vc ζb ζc := by
    have hut : u t = !₂[Va * Real.sin (ω₀ * t), Vb * Real.sin (ω₀ * t - ζb),
        Vc * Real.sin (ω₀ * t + ζc)] :=
      ext_fin_three (by simp [u]) (by simp [u]) (by simp [u])
    rw [hut, (hdu t).deriv, clarke_sin_cos_bracket, stationaryThreePhaseArea_def,
      show ω₀ * t - (ω₀ * t - ζb) = ζb by ring,
      show ω₀ * t - ζb - (ω₀ * t + ζc) = -(ζb + ζc) by ring, Real.sin_neg,
      show ω₀ * t + ζc - ω₀ * t = ζc by ring]; ring
  rw [hcomp, Function.comp_apply, deriv_clarkeTransform_comp (hdu t).differentiableAt,
    deriv_deriv_clarkeTransform_comp hu_cd.contDiffAt, hbr1, hd2u, map_smul]
  refine ⟨rfl, ?_⟩
  have hlin := alternatingTwoForm_linear_comb planarDetForm 0 1 (-(ω₀ ^ 2)) 0
    (clarkeTransform (u t)) (clarkeTransform (deriv u t))
  simp only [zero_smul, one_smul, zero_add, add_zero, zero_mul, one_mul, zero_sub, neg_neg] at hlin
  rw [hlin, hbr1]; ring

/-- **Exact affine frequency recovery for unbalanced stationary three-phase voltages**: whenever
$\omega_0 > 0$ and `stationaryThreePhaseArea Va Vb Vc ζb ζc ≠ 0`, `affineInstFreq` recovers
$\omega_0$ identically at every $t \in \mathbb{R}$. -/
theorem affineInstFreq_stationary_clarkeThreePhaseWaveform {Va Vb Vc ζb ζc ω₀ : ℝ}
    (hω : 0 < ω₀) (hA : stationaryThreePhaseArea Va Vb Vc ζb ζc ≠ 0) (t : ℝ) :
    affineInstFreq
      (clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) 0 0 0 ζb ζc ω₀) t = ω₀ := by
  obtain ⟨hb1, hb2⟩ := planarDetForm_stationary_clarkeThreePhaseWaveform Va Vb Vc ζb ζc ω₀ t
  rw [affineInstFreq_apply, hb2, hb1,
    show ω₀ ^ 3 * stationaryThreePhaseArea Va Vb Vc ζb ζc /
        (ω₀ * stationaryThreePhaseArea Va Vb Vc ζb ζc) = ω₀ ^ 2 by field_simp [hω.ne', hA],
    Real.sqrt_sq hω.le]

/-- **Balanced modulated Clarke trajectory**: when $V_{\mathrm{a}} = V_{\mathrm{b}} = V_{\mathrm{c}}
= V$, $\varphi_{\mathrm{a}} = \varphi_{\mathrm{b}} = \varphi_{\mathrm{c}} = \varphi$, and
$\zeta_{\mathrm{b}} = \zeta_{\mathrm{c}} = 2\pi / 3$, the Clarke projection equals
$\sqrt{3 / 2}\,V(t)\,(\sin(\omega_0 t + \varphi(t)), -\cos(\omega_0 t + \varphi(t)))$. -/
theorem clarkeThreePhaseWaveform_balanced (V φ : ℝ → ℝ) (ω₀ t : ℝ) :
    clarkeThreePhaseWaveform V V V φ φ φ (2 * Real.pi / 3) (2 * Real.pi / 3) ω₀ t =
      (Real.sqrt (3 / 2) * V t) • !₂[Real.sin (ω₀ * t + φ t), -Real.cos (ω₀ * t + φ t)] := by
  refine ext_fin_two ?_ ?_
  · rw [clarkeThreePhaseWaveform_apply, clarkeTransform_apply_zero, threePhaseWaveform_apply_zero,
      threePhaseWaveform_apply_one, threePhaseWaveform_apply_two,
      Real.sin_sub (ω₀ * t + φ t) (2 * Real.pi / 3),
      Real.sin_add (ω₀ * t + φ t) (2 * Real.pi / 3), cos_two_pi_div_three, sin_two_pi_div_three,
      PiLp.smul_apply, smul_eq_mul, vec2_zero]
    linear_combination V t * Real.sin (ω₀ * t + φ t) *
      sqrt_two_div_three_mul_three_div_two
  · rw [clarkeThreePhaseWaveform_apply, clarkeTransform_apply_one_eq_inv_sqrt_two,
      threePhaseWaveform_apply_one, threePhaseWaveform_apply_two,
      Real.sin_sub (ω₀ * t + φ t) (2 * Real.pi / 3),
      Real.sin_add (ω₀ * t + φ t) (2 * Real.pi / 3), cos_two_pi_div_three, sin_two_pi_div_three,
      PiLp.smul_apply, smul_eq_mul, vec2_one]
    linear_combination -V t * Real.cos (ω₀ * t + φ t) * inv_sqrt_two_mul_sqrt_three

/-- Squared Euclidean norm of a balanced modulated Clarke trajectory:
$\|v_{\alpha\beta}(t)\|^2 = \frac{3}{2} V(t)^2$. -/
theorem norm_sq_clarkeThreePhaseWaveform_balanced (V φ : ℝ → ℝ) (ω₀ t : ℝ) :
    ‖clarkeThreePhaseWaveform V V V φ φ φ (2 * Real.pi / 3) (2 * Real.pi / 3) ω₀ t‖ ^ 2 =
      (3 / 2) * V t ^ 2 := by
  rw [clarkeThreePhaseWaveform_balanced, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
    Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_sq, Real.sin_sq_add_cos_sq, mul_one]

/-- **Exact Frenet frequency tracking on balanced modulated three-phase voltages**: when
$V(t) \neq 0$ and both $V$ and $\varphi$ are differentiable at $t$,
$\omega_\kappa(v)(t) = \omega_0 + \dot{\varphi}(t)$. -/
theorem frenetInstFreq_clarkeThreePhaseWaveform_balanced {V φ : ℝ → ℝ} {ω₀ t : ℝ}
    (hVt : V t ≠ 0) (hV : DifferentiableAt ℝ V t) (hφ : DifferentiableAt ℝ φ t) :
    frenetInstFreq
        (clarkeThreePhaseWaveform V V V φ φ φ (2 * Real.pi / 3) (2 * Real.pi / 3) ω₀) t =
      ω₀ + deriv φ t := by
  let e : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ !₂[Real.sin (ω₀ * s + φ s), -Real.cos (ω₀ * s + φ s)]
  have hθ : HasDerivAt (fun s ↦ ω₀ * s + φ s) (ω₀ + deriv φ t) t :=
    (((hasDerivAt_id' t).const_mul ω₀).add hφ.hasDerivAt).congr_deriv (by ring)
  have he : HasDerivAt e
      (!₂[(ω₀ + deriv φ t) * Real.cos (ω₀ * t + φ t),
        (ω₀ + deriv φ t) * Real.sin (ω₀ * t + φ t)] : EuclideanSpace ℝ (Fin 2)) t :=
    hasDerivAt_vec2 (hθ.sin.congr_deriv (by ring)) (hθ.cos.neg.congr_deriv (by ring))
  have hR_ne : Real.sqrt (3 / 2) * V t ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)) hVt
  rw [funext (clarkeThreePhaseWaveform_balanced V φ ω₀),
    frenetInstFreq_smul_fun (R := fun s ↦ Real.sqrt (3 / 2) * V s) hR_ne (hV.const_mul _)
      he.differentiableAt,
    frenetInstFreq_apply, he.deriv, planarDetForm_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [e, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_sq, Real.sin_sq_add_cos_sq, div_one]
  linear_combination (ω₀ + deriv φ t) * Real.sin_sq_add_cos_sq (ω₀ * t + φ t)

/-- **Balanced amplitude-modulated bracket ratio**: for $\varphi = 0$, $\omega_0 > 0$,
$V(t) \neq 0$, and $C^2$ amplitude $V$ at $t$,
$[\dot{v}(t), \ddot{v}(t)] / [v(t), \dot{v}(t)] = \omega_0^2 + (2 \dot{V}(t)^2 - V(t)\ddot{V}(t)) /
V(t)^2$. -/
theorem affineInstFreq_sq_clarkeThreePhaseWaveform_balanced_zero_phase {V : ℝ → ℝ} {ω₀ t : ℝ}
    (hω : 0 < ω₀) (hVt : V t ≠ 0) (hV : ContDiffAt ℝ 2 V t) :
    planarDetForm
        ![deriv (clarkeThreePhaseWaveform V V V 0 0 0 (2 * Real.pi / 3) (2 * Real.pi / 3) ω₀) t,
          deriv (deriv
            (clarkeThreePhaseWaveform V V V 0 0 0 (2 * Real.pi / 3) (2 * Real.pi / 3) ω₀)) t] /
      planarDetForm
        ![clarkeThreePhaseWaveform V V V 0 0 0 (2 * Real.pi / 3) (2 * Real.pi / 3) ω₀ t,
          deriv (clarkeThreePhaseWaveform V V V 0 0 0 (2 * Real.pi / 3) (2 * Real.pi / 3) ω₀) t] =
      ω₀ ^ 2 + (2 * deriv V t ^ 2 - V t * deriv (deriv V) t) / V t ^ 2 := by
  let e₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[Real.sin (ω₀ * s), -Real.cos (ω₀ * s)]
  let e₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[Real.cos (ω₀ * s), Real.sin (ω₀ * s)]
  let R : ℝ → ℝ := fun s ↦ Real.sqrt (3 / 2) * V s
  have hv_eq : clarkeThreePhaseWaveform V V V 0 0 0 (2 * Real.pi / 3) (2 * Real.pi / 3) ω₀ =
      fun s ↦ R s • e₀ s := funext fun s ↦ by
    rw [clarkeThreePhaseWaveform_balanced]
    exact ext_fin_two (by simp [R, e₀]) (by simp [R, e₀])
  have he₀ : ∀ s, HasDerivAt e₀ (ω₀ • e₁ s) s := fun s ↦ by
    have h0 : HasDerivAt (fun r ↦ Real.sin (ω₀ * r)) (ω₀ * Real.cos (ω₀ * s)) s :=
      ((hasDerivAt_id' s).const_mul ω₀).sin.congr_deriv (by ring)
    have h1 : HasDerivAt (fun r ↦ -Real.cos (ω₀ * r)) (ω₀ * Real.sin (ω₀ * s)) s :=
      ((hasDerivAt_id' s).const_mul ω₀).cos.neg.congr_deriv (by ring)
    exact (hasDerivAt_vec2 h0 h1).congr_deriv (ext_fin_two (by simp [e₁]) (by simp [e₁]))
  have he₁ : HasDerivAt e₁ ((-ω₀) • e₀ t) t := by
    have h0 : HasDerivAt (fun r ↦ Real.cos (ω₀ * r)) (-ω₀ * Real.sin (ω₀ * t)) t :=
      ((hasDerivAt_id' t).const_mul ω₀).cos.congr_deriv (by ring)
    have h1 : HasDerivAt (fun r ↦ Real.sin (ω₀ * r)) (ω₀ * Real.cos (ω₀ * t)) t :=
      ((hasDerivAt_id' t).const_mul ω₀).sin.congr_deriv (by ring)
    exact (hasDerivAt_vec2 h0 h1).congr_deriv (ext_fin_two (by simp [e₀]) (by simp [e₀]))
  have hdR_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ V s :=
    (hV.eventually (by simp)).mono fun s hs ↦
      ((hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)
  have hdR_at : HasDerivAt R (Real.sqrt (3 / 2) * deriv V t) t :=
    ((hV.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero).hasDerivAt.const_mul (Real.sqrt (3 / 2))
  have hdv_ev : deriv (fun s ↦ R s • e₀ s) =ᶠ[𝓝 t]
      fun s ↦ (Real.sqrt (3 / 2) * deriv V s) • e₀ s + (ω₀ * R s) • e₁ s := by
    filter_upwards [hdR_ev] with s hs
    have hsmul : HasDerivAt (fun r ↦ R r • e₀ r)
        (R s • (ω₀ • e₁ s) + (Real.sqrt (3 / 2) * deriv V s) • e₀ s) s :=
      (hs.hasDerivAt.const_mul (Real.sqrt (3 / 2))).smul (he₀ s)
    rw [hsmul.deriv, smul_smul, mul_comm (R s) ω₀, add_comm]
  have hd2V : HasDerivAt (deriv V) (deriv (deriv V) t) t :=
    ((hV.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd2v_t : deriv (deriv (fun s ↦ R s • e₀ s)) t =
      (Real.sqrt (3 / 2) * deriv (deriv V) t - ω₀ ^ 2 * R t) • e₀ t +
        (2 * ω₀ * (Real.sqrt (3 / 2) * deriv V t)) • e₁ t := by
    have hpart1 : HasDerivAt (fun s ↦ (Real.sqrt (3 / 2) * deriv V s) • e₀ s)
        ((Real.sqrt (3 / 2) * deriv V t) • (ω₀ • e₁ t) +
          (Real.sqrt (3 / 2) * deriv (deriv V) t) • e₀ t) t :=
      (hd2V.const_mul (Real.sqrt (3 / 2))).smul (he₀ t)
    have hpart2 : HasDerivAt (fun s ↦ (ω₀ * R s) • e₁ s)
        ((ω₀ * R t) • ((-ω₀) • e₀ t) + (ω₀ * (Real.sqrt (3 / 2) * deriv V t)) • e₁ t) t :=
      (hdR_at.const_mul ω₀).smul he₁
    rw [((hpart1.add hpart2).congr_of_eventuallyEq hdv_ev).deriv]
    exact ext_fin_two (by simp; ring) (by simp; ring)
  have hdet_e : planarDetForm ![e₀ t, e₁ t] = 1 := by
    rw [planarDetForm_apply]; dsimp only [e₀, e₁, vec2_zero, vec2_one]
    linear_combination Real.sin_sq_add_cos_sq (ω₀ * t)
  rw [hv_eq, hdv_ev.self_of_nhds, hd2v_t]
  have hb1 : planarDetForm ![R t • e₀ t,
      (Real.sqrt (3 / 2) * deriv V t) • e₀ t + (ω₀ * R t) • e₁ t] = ω₀ * R t ^ 2 := by
    have hlin := alternatingTwoForm_linear_comb planarDetForm (R t) 0
      (Real.sqrt (3 / 2) * deriv V t) (ω₀ * R t) (e₀ t) (e₁ t)
    simp only [zero_smul, add_zero, hdet_e, mul_one] at hlin
    rw [hlin]; ring
  have hb2 : planarDetForm
      ![(Real.sqrt (3 / 2) * deriv V t) • e₀ t + (ω₀ * R t) • e₁ t,
        (Real.sqrt (3 / 2) * deriv (deriv V) t - ω₀ ^ 2 * R t) • e₀ t +
          (2 * ω₀ * (Real.sqrt (3 / 2) * deriv V t)) • e₁ t] =
      ω₀ * (ω₀ ^ 2 * R t ^ 2 + 2 * (Real.sqrt (3 / 2) * deriv V t) ^ 2 -
        R t * (Real.sqrt (3 / 2) * deriv (deriv V) t)) := by
    rw [alternatingTwoForm_linear_comb, hdet_e, mul_one]; ring
  have hc_ne : Real.sqrt (3 / 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [hb1, hb2]; dsimp only [R]; field_simp [hω.ne', hVt, hc_ne]; ring

end ThreePhaseWaveforms

section CaseStudiesE1ToE7

/-- Nominal $50\;\mathrm{Hz}$ grid angular frequency $\omega_0 = 100\pi\;\mathrm{rad/s}$. -/
noncomputable def gridOmega : ℝ := 100 * Real.pi
/-- Definitional equality for `gridOmega`. -/
lemma gridOmega_def : gridOmega = 100 * Real.pi := by rfl
/-- The nominal grid angular frequency `gridOmega` is strictly positive.
-/
theorem gridOmega_pos : 0 < gridOmega := by rw [gridOmega_def]; positivity

/-- Case E1 three-phase balanced stationary waveform ($V_i = 12\;\mathrm{kV}$, $\varphi_i = 0$,
$\zeta_{\mathrm{b}} = \zeta_{\mathrm{c}} = 2\pi / 3$). -/
noncomputable def caseE1Waveform (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  threePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) 0 0 0
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `caseE1Waveform`. -/
lemma caseE1Waveform_def (t : ℝ) : caseE1Waveform t =
    threePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) 0 0 0
      (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t := by rfl
/-- Case E1 Clarke $(\alpha, \beta)$ trajectory. -/
noncomputable def clarkeCaseE1 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  clarkeThreePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) 0 0 0
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `clarkeCaseE1`. -/
lemma clarkeCaseE1_def : clarkeCaseE1 =
    clarkeThreePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) 0 0 0
      (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega := by rfl
/-- Case E1 traces a circle of constant squared radius $\|v_{\alpha\beta}(t)\|^2 = 216$. -/
theorem norm_sq_clarkeCaseE1 (t : ℝ) : ‖clarkeCaseE1 t‖ ^ 2 = 216 := by
  rw [clarkeCaseE1_def, norm_sq_clarkeThreePhaseWaveform_balanced]; norm_num
/-- Case E1 exact affine instantaneous frequency: $\omega_a(t) = 100\pi$. -/
theorem affineInstFreq_clarkeCaseE1 (t : ℝ) : affineInstFreq clarkeCaseE1 t = gridOmega := by
  rw [clarkeCaseE1_def]
  refine affineInstFreq_stationary_clarkeThreePhaseWaveform gridOmega_pos ?_ t
  rw [stationaryThreePhaseArea_def, sin_two_pi_div_three,
    show 2 * Real.pi / 3 + 2 * Real.pi / 3 = 4 * Real.pi / 3 by ring, sin_four_pi_div_three]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hs3]; norm_num
/-- Case E1 per-unit affine instantaneous frequency: $\omega_a(t) / \omega_0 = 1$. -/
theorem affineInstFreq_clarkeCaseE1_pu (t : ℝ) :
    affineInstFreq clarkeCaseE1 t / gridOmega = 1 := by
  rw [affineInstFreq_clarkeCaseE1, div_self gridOmega_pos.ne']
/-- Case E1 exact Frenet instantaneous frequency: $\omega_\kappa(t) = 100\pi$. -/
theorem frenetInstFreq_clarkeCaseE1 (t : ℝ) : frenetInstFreq clarkeCaseE1 t = gridOmega := by
  have hφ : DifferentiableAt ℝ (0 : ℝ → ℝ) t := differentiableAt_const 0
  rw [clarkeCaseE1_def,
    frenetInstFreq_clarkeThreePhaseWaveform_balanced (V := fun _ ↦ 12) (φ := 0) (by norm_num)
      (differentiableAt_const _) hφ]; simp
/-- Case E1 per-unit Frenet instantaneous frequency: $\omega_\kappa(t) / \omega_0 = 1$. -/
theorem frenetInstFreq_clarkeCaseE1_pu (t : ℝ) :
    frenetInstFreq clarkeCaseE1 t / gridOmega = 1 := by
  rw [frenetInstFreq_clarkeCaseE1, div_self gridOmega_pos.ne']

/-- Case E2 time-varying amplitude envelope $V(t) = 12 + 3\sin(\pi t)$. -/
noncomputable def caseE2Amp (t : ℝ) : ℝ := 12 + 3 * Real.sin (Real.pi * t)
/-- Definitional equality for `caseE2Amp`. -/
lemma caseE2Amp_def (t : ℝ) : caseE2Amp t = 12 + 3 * Real.sin (Real.pi * t) := by rfl
/-- The Case E2 amplitude envelope takes values in $[9, 15]$. -/
theorem caseE2Amp_bounds (t : ℝ) : 9 ≤ caseE2Amp t ∧ caseE2Amp t ≤ 15 := by
  rw [caseE2Amp_def]
  exact ⟨by linarith [Real.neg_one_le_sin (Real.pi * t)],
    by linarith [Real.sin_le_one (Real.pi * t)]⟩
/-- Case E2 three-phase balanced amplitude-modulated waveform. -/
noncomputable def caseE2Waveform (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  threePhaseWaveform caseE2Amp caseE2Amp caseE2Amp 0 0 0
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `caseE2Waveform`. -/
lemma caseE2Waveform_def (t : ℝ) : caseE2Waveform t =
    threePhaseWaveform caseE2Amp caseE2Amp caseE2Amp 0 0 0
      (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t := by rfl
/-- Case E2 Clarke $(\alpha, \beta)$ trajectory. -/
noncomputable def clarkeCaseE2 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  clarkeThreePhaseWaveform caseE2Amp caseE2Amp caseE2Amp 0 0 0
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `clarkeCaseE2`. -/
lemma clarkeCaseE2_def : clarkeCaseE2 =
    clarkeThreePhaseWaveform caseE2Amp caseE2Amp caseE2Amp 0 0 0
      (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega := by rfl

/-- Case E2 does not have constant Euclidean norm: $\|v(1/2)\| \neq \|v(3/2)\|$. -/
theorem norm_clarkeCaseE2_not_const : ‖clarkeCaseE2 (1 / 2)‖ ≠ ‖clarkeCaseE2 (3 / 2)‖ := by
  intro heq
  have hsq : ‖clarkeCaseE2 (1 / 2)‖ ^ 2 = ‖clarkeCaseE2 (3 / 2)‖ ^ 2 := by rw [heq]
  rw [clarkeCaseE2_def, norm_sq_clarkeThreePhaseWaveform_balanced,
    norm_sq_clarkeThreePhaseWaveform_balanced, caseE2Amp_def, caseE2Amp_def,
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    at hsq
  norm_num at hsq

private lemma contDiff_caseE2Amp {n : WithTop ℕ∞} : ContDiff ℝ n caseE2Amp :=
  contDiff_const.add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private lemma hasDerivAt_caseE2Amp (t : ℝ) :
    HasDerivAt caseE2Amp (3 * Real.pi * Real.cos (Real.pi * t)) t :=
  ((((hasDerivAt_id' t).const_mul Real.pi).sin.const_mul 3).const_add 12).congr_deriv (by ring)

private lemma deriv2_caseE2Amp (t : ℝ) :
    deriv (deriv caseE2Amp) t = -(3 * Real.pi ^ 2 * Real.sin (Real.pi * t)) := by
  rw [funext fun s ↦ (hasDerivAt_caseE2Amp s).deriv]
  exact (((hasDerivAt_id' t).const_mul Real.pi).cos.const_mul (3 * Real.pi)).congr_deriv
    (by ring) |>.deriv

/-- Case E2 exact Frenet instantaneous frequency: radial modulation cancels identically so
$\omega_\kappa(t) = 100\pi$ for every $t \in \mathbb{R}$. -/
theorem frenetInstFreq_clarkeCaseE2 (t : ℝ) : frenetInstFreq clarkeCaseE2 t = gridOmega := by
  have hpos : 0 < caseE2Amp t := by linarith [(caseE2Amp_bounds t).1]
  have hφ : DifferentiableAt ℝ (0 : ℝ → ℝ) t := differentiableAt_const 0
  rw [clarkeCaseE2_def,
    frenetInstFreq_clarkeThreePhaseWaveform_balanced (V := caseE2Amp) (φ := 0) hpos.ne'
      (hasDerivAt_caseE2Amp t).differentiableAt hφ]; simp

/-- Case E2 per-unit Frenet instantaneous frequency: $\omega_\kappa(t) / \omega_0 = 1$. -/
theorem frenetInstFreq_clarkeCaseE2_pu (t : ℝ) :
    frenetInstFreq clarkeCaseE2 t / gridOmega = 1 := by
  rw [frenetInstFreq_clarkeCaseE2, div_self gridOmega_pos.ne']

private lemma clarkeCaseE2_ratio (t : ℝ) :
    planarDetForm ![deriv clarkeCaseE2 t, deriv (deriv clarkeCaseE2) t] /
        planarDetForm ![clarkeCaseE2 t, deriv clarkeCaseE2 t] =
      Real.pi ^ 2 *
        (10000 + (2 + 4 * Real.sin (Real.pi * t) - Real.sin (Real.pi * t) ^ 2) /
          (4 + Real.sin (Real.pi * t)) ^ 2) := by
  have hpos : 0 < caseE2Amp t := by linarith [(caseE2Amp_bounds t).1]
  have h4s : 4 + Real.sin (Real.pi * t) ≠ 0 := by linarith [Real.neg_one_le_sin (Real.pi * t)]
  rw [clarkeCaseE2_def, affineInstFreq_sq_clarkeThreePhaseWaveform_balanced_zero_phase
    gridOmega_pos hpos.ne' (contDiff_caseE2Amp (n := 2)).contDiffAt,
    (hasDerivAt_caseE2Amp t).deriv, deriv2_caseE2Amp t, gridOmega_def, caseE2Amp_def]
  have hc2 : Real.cos (Real.pi * t) ^ 2 = 1 - Real.sin (Real.pi * t) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (Real.pi * t)
  have hnum : 2 * (3 * Real.pi * Real.cos (Real.pi * t)) ^ 2 -
      (12 + 3 * Real.sin (Real.pi * t)) * -(3 * Real.pi ^ 2 * Real.sin (Real.pi * t)) =
      9 * Real.pi ^ 2 * (2 + 4 * Real.sin (Real.pi * t) - Real.sin (Real.pi * t) ^ 2) := by
    linear_combination 18 * Real.pi ^ 2 * hc2
  rw [hnum, show (12 + 3 * Real.sin (Real.pi * t)) ^ 2 = 9 * (4 + Real.sin (Real.pi * t)) ^ 2 by
    ring]
  field_simp [h4s]; ring

/-- Exact closed-form evaluation of `affineInstFreq clarkeCaseE2` at $t = 0$:
$\omega_a(0) = \pi\sqrt{10000 + 1 / 8}$. -/
theorem affineInstFreq_clarkeCaseE2_zero_eq :
    affineInstFreq clarkeCaseE2 0 = Real.pi * Real.sqrt (10000 + 1 / 8) := by
  rw [affineInstFreq_apply, clarkeCaseE2_ratio 0, mul_zero, Real.sin_zero]
  norm_num [Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]

/-- At $t = 0$, the Case E2 affine instantaneous frequency differs from `gridOmega`. -/
theorem affineInstFreq_clarkeCaseE2_zero_ne_gridOmega :
    affineInstFreq clarkeCaseE2 0 ≠ gridOmega := by
  rw [affineInstFreq_clarkeCaseE2_zero_eq, gridOmega_def]
  intro heq
  have hsqrt : Real.sqrt (10000 + 1 / 8) = 100 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hsq := congrArg (· ^ 2) hsqrt
  rw [Real.sq_sqrt (by positivity)] at hsq; norm_num at hsq

/-- `affineInstFreq clarkeCaseE2` is not constant in time: $\omega_a(1/2) \neq \omega_a(3/2)$. -/
theorem affineInstFreq_clarkeCaseE2_not_const :
    affineInstFreq clarkeCaseE2 (1 / 2) ≠ affineInstFreq clarkeCaseE2 (3 / 2) := by
  intro heq
  have hsq : affineInstFreq clarkeCaseE2 (1 / 2) ^ 2 =
      affineInstFreq clarkeCaseE2 (3 / 2) ^ 2 := by rw [heq]
  have hr1 := clarkeCaseE2_ratio (1 / 2)
  have hr2 := clarkeCaseE2_ratio (3 / 2)
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hr1
  rw [show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_two] at hr2
  have hpos1 : 0 ≤ planarDetForm ![deriv clarkeCaseE2 (1 / 2), deriv (deriv clarkeCaseE2) (1 / 2)] /
      planarDetForm ![clarkeCaseE2 (1 / 2), deriv clarkeCaseE2 (1 / 2)] := by rw [hr1]; positivity
  have hpos2 : 0 ≤ planarDetForm ![deriv clarkeCaseE2 (3 / 2), deriv (deriv clarkeCaseE2) (3 / 2)] /
      planarDetForm ![clarkeCaseE2 (3 / 2), deriv clarkeCaseE2 (3 / 2)] := by rw [hr2]; positivity
  rw [affineInstFreq_sq hpos1, affineInstFreq_sq hpos2, hr1, hr2] at hsq
  have hnum := mul_left_cancel₀ (pow_ne_zero 2 Real.pi_ne_zero) hsq
  norm_num at hnum

/-- **Uniform high-precision per-unit accuracy of $\omega_a$ on Case E2**: despite radial modulation
perturbing $\omega_a$ away from literal constancy, $|\omega_a(t) / \omega_0 - 1| \le 10^{-4}$ holds
for every $t \in \mathbb{R}$. -/
theorem abs_affineInstFreq_clarkeCaseE2_pu_sub_one_le (t : ℝ) :
    |affineInstFreq clarkeCaseE2 t / gridOmega - 1| ≤ 1 / 10000 := by
  set s := Real.sin (Real.pi * t)
  have hs_lo : -1 ≤ s := Real.neg_one_le_sin (Real.pi * t)
  have hs_hi : s ≤ 1 := Real.sin_le_one (Real.pi * t)
  have hden_pos : 0 < (4 + s) ^ 2 := sq_pos_of_pos (by linarith)
  have hδ_lo : -(1 / 3) ≤ (2 + 4 * s - s ^ 2) / (4 + s) ^ 2 :=
    (le_div_iff₀ hden_pos).mpr
      (by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + s) (by linarith : 0 ≤ 11 - s)])
  have hδ_hi : (2 + 4 * s - s ^ 2) / (4 + s) ^ 2 ≤ 1 / 5 :=
    (div_le_iff₀ hden_pos).mpr (by nlinarith [sq_nonneg (1 - s)])
  have hr := clarkeCaseE2_ratio t
  have hr_nonneg : 0 ≤ planarDetForm ![deriv clarkeCaseE2 t, deriv (deriv clarkeCaseE2) t] /
      planarDetForm ![clarkeCaseE2 t, deriv clarkeCaseE2 t] := by
    rw [hr]; exact mul_nonneg (sq_nonneg Real.pi) (by linarith)
  have hpu_sq : (affineInstFreq clarkeCaseE2 t / gridOmega) ^ 2 =
      1 + ((2 + 4 * s - s ^ 2) / (4 + s) ^ 2) / 10000 := by
    rw [div_pow, affineInstFreq_sq hr_nonneg, hr, gridOmega_def]
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hpi2]; ring
  have hpu_nonneg : 0 ≤ affineInstFreq clarkeCaseE2 t / gridOmega :=
    div_nonneg (affineInstFreq_nonneg _ _) gridOmega_pos.le
  set u := affineInstFreq clarkeCaseE2 t / gridOmega
  have hu_sq_lo : (1 - 1 / 10000 : ℝ) ^ 2 ≤ u ^ 2 := by linarith
  have hu_sq_hi : u ^ 2 ≤ (1 + 1 / 10000 : ℝ) ^ 2 := by linarith
  rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩

/-- Case E3 unbalanced stationary three-phase waveform ($V_{\mathrm{a}} = V_{\mathrm{c}} = 12\;
\mathrm{kV}$, $V_{\mathrm{b}} = 8\;\mathrm{kV}$, $\varphi_i = 0$,
$\zeta_{\mathrm{b}} = \zeta_{\mathrm{c}} = 2\pi / 3$). -/
noncomputable def caseE3Waveform (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  threePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 8) (fun _ ↦ 12) 0 0 0
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `caseE3Waveform`. -/
lemma caseE3Waveform_def (t : ℝ) : caseE3Waveform t =
    threePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 8) (fun _ ↦ 12) 0 0 0
      (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t := by rfl
/-- Case E3 Clarke $(\alpha, \beta)$ elliptical trajectory. -/
noncomputable def clarkeCaseE3 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  clarkeThreePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 8) (fun _ ↦ 12) 0 0 0
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `clarkeCaseE3`. -/
lemma clarkeCaseE3_def : clarkeCaseE3 =
    clarkeThreePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 8) (fun _ ↦ 12) 0 0 0
      (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega := by rfl
private lemma stationaryArea_caseE3 :
    stationaryThreePhaseArea 12 8 12 (2 * Real.pi / 3) (2 * Real.pi / 3) = 168 := by
  rw [stationaryThreePhaseArea_def, sin_two_pi_div_three,
    show 2 * Real.pi / 3 + 2 * Real.pi / 3 = 4 * Real.pi / 3 by ring, sin_four_pi_div_three]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hs3]; norm_num
/-- Case E3 has constant positive planar bracket $[v(t), \dot{v}(t)] = 168\,\omega_0$. -/
theorem planarDetForm_clarkeCaseE3 (t : ℝ) :
    planarDetForm ![clarkeCaseE3 t, deriv clarkeCaseE3 t] = 168 * gridOmega := by
  rw [clarkeCaseE3_def, (planarDetForm_stationary_clarkeThreePhaseWaveform 12 8 12
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t).1, stationaryArea_caseE3, mul_comm]
/-- Case E3 exact affine instantaneous frequency: $\omega_a(t) = 100\pi$ despite magnitude
unbalance. -/
theorem affineInstFreq_clarkeCaseE3 (t : ℝ) : affineInstFreq clarkeCaseE3 t = gridOmega := by
  rw [clarkeCaseE3_def]
  refine affineInstFreq_stationary_clarkeThreePhaseWaveform gridOmega_pos ?_ t
  rw [stationaryArea_caseE3]; norm_num
/-- Case E3 per-unit affine instantaneous frequency: $\omega_a(t) / \omega_0 = 1$. -/
theorem affineInstFreq_clarkeCaseE3_pu (t : ℝ) :
    affineInstFreq clarkeCaseE3 t / gridOmega = 1 := by
  rw [affineInstFreq_clarkeCaseE3, div_self gridOmega_pos.ne']

private lemma stationary_clarke_neg_shift (Va Vb Vc ζb ζc t : ℝ) :
    clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) 0 0 0 ζb ζc gridOmega
        (t + 1 / 100) =
      -clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) 0 0 0 ζb ζc gridOmega t := by
  rw [clarkeThreePhaseWaveform_apply, clarkeThreePhaseWaveform_apply, ← map_neg]
  congr 1
  refine ext_fin_three ?_ ?_ ?_ <;>
    simp only [threePhaseWaveform_apply_zero, threePhaseWaveform_apply_one,
      threePhaseWaveform_apply_two, Pi.zero_apply, add_zero, PiLp.neg_apply, gridOmega_def]
  · rw [show 100 * Real.pi * (t + 1 / 100) = 100 * Real.pi * t + Real.pi by ring,
      Real.sin_add_pi]; ring
  · rw [show 100 * Real.pi * (t + 1 / 100) - ζb = (100 * Real.pi * t - ζb) + Real.pi by ring,
      Real.sin_add_pi]; ring
  · rw [show 100 * Real.pi * (t + 1 / 100) + ζc = (100 * Real.pi * t + ζc) + Real.pi by ring,
      Real.sin_add_pi]; ring

/-- Case E3 Frenet instantaneous frequency is periodic with double-grid-frequency period
$1 / 100\;\mathrm{s}$. -/
theorem frenetInstFreq_clarkeCaseE3_periodic :
    Function.Periodic (frenetInstFreq clarkeCaseE3) (1 / 100) := by
  rw [clarkeCaseE3_def]
  exact frenetInstFreq_periodic_of_neg_shift
    (stationary_clarke_neg_shift 12 8 12 (2 * Real.pi / 3) (2 * Real.pi / 3))

/-- Case E3 Frenet instantaneous frequency is non-constant:
$\omega_\kappa(0) \neq \omega_\kappa(1 / 200)$. -/
theorem frenetInstFreq_clarkeCaseE3_not_const :
    frenetInstFreq clarkeCaseE3 0 ≠ frenetInstFreq clarkeCaseE3 (1 / 200) := by
  have hn0 : ‖clarkeCaseE3 0‖ ^ 2 = 152 := by
    rw [clarkeCaseE3_def, clarkeThreePhaseWaveform_apply, norm_clarkeTransform_sq_eq]
    simp only [threePhaseWaveform_apply_zero, threePhaseWaveform_apply_one,
      threePhaseWaveform_apply_two, Pi.zero_apply, mul_zero, add_zero, zero_add, zero_sub,
      Real.sin_zero, Real.sin_neg, sin_two_pi_div_three]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    linear_combination (152 / 3 : ℝ) * hs3
  have hn1 : ‖clarkeCaseE3 (1 / 200)‖ ^ 2 = 584 / 3 := by
    have hsin1 : Real.sin (gridOmega * (1 / 200) - 2 * Real.pi / 3) = -(1 / 2) := by
      rw [gridOmega_def, show 100 * Real.pi * (1 / 200) - 2 * Real.pi / 3 = -(Real.pi / 6) by ring,
        Real.sin_neg, Real.sin_pi_div_six]
    have hsin2 : Real.sin (gridOmega * (1 / 200) + 2 * Real.pi / 3) = -(1 / 2) := by
      rw [gridOmega_def,
        show 100 * Real.pi * (1 / 200) + 2 * Real.pi / 3 = Real.pi / 6 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_six]
    rw [clarkeCaseE3_def, clarkeThreePhaseWaveform_apply, norm_clarkeTransform_sq_eq]
    simp only [threePhaseWaveform_apply_zero, threePhaseWaveform_apply_one,
      threePhaseWaveform_apply_two, Pi.zero_apply, add_zero, hsin1, hsin2]
    rw [gridOmega_def, show 100 * Real.pi * (1 / 200) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  rw [frenetInstFreq_apply, frenetInstFreq_apply, planarDetForm_clarkeCaseE3,
    planarDetForm_clarkeCaseE3, hn0, hn1]
  intro heq
  have hω : gridOmega ≠ 0 := gridOmega_pos.ne'
  field_simp [hω] at heq; norm_num at heq

/-- Case E4 phase-`b` time-varying amplitude envelope $V_{\mathrm{b}}(t) = 8 + 2\sin(2\pi t)$. -/
noncomputable def caseE4AmpB (t : ℝ) : ℝ := 8 + 2 * Real.sin (2 * Real.pi * t)
/-- Definitional equality for `caseE4AmpB`. -/
lemma caseE4AmpB_def (t : ℝ) : caseE4AmpB t = 8 + 2 * Real.sin (2 * Real.pi * t) := by rfl
/-- Case E4 unbalanced time-varying-amplitude three-phase waveform. -/
noncomputable def caseE4Waveform (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  threePhaseWaveform caseE2Amp caseE4AmpB caseE2Amp 0 0 0
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `caseE4Waveform`. -/
lemma caseE4Waveform_def (t : ℝ) :
    caseE4Waveform t =
      threePhaseWaveform caseE2Amp caseE4AmpB caseE2Amp 0 0 0
        (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t := by rfl
/-- Case E4 Clarke $(\alpha, \beta)$ trajectory. -/
noncomputable def clarkeCaseE4 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  clarkeThreePhaseWaveform caseE2Amp caseE4AmpB caseE2Amp 0 0 0
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `clarkeCaseE4`. -/
lemma clarkeCaseE4_def :
    clarkeCaseE4 =
      clarkeThreePhaseWaveform caseE2Amp caseE4AmpB caseE2Amp 0 0 0
        (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega := by rfl

/-- **Global non-inflectionality of Case E4**: $[v(t), \dot{v}(t)] > 0$ for every
$t \in \mathbb{R}$, guaranteeing that `affineInstFreq clarkeCaseE4` is nonsingular at all times. -/
theorem planarDetForm_clarkeCaseE4_pos (t : ℝ) :
    0 < planarDetForm ![clarkeCaseE4 t, deriv clarkeCaseE4 t] := by
  let A := caseE2Amp t
  let B := caseE4AmpB t
  let dA := 3 * Real.pi * Real.cos (Real.pi * t)
  let dB := 4 * Real.pi * Real.cos (2 * Real.pi * t)
  let θ := gridOmega * t
  let u_main : EuclideanSpace ℝ (Fin 3) :=
    !₂[gridOmega * A * Real.cos θ, gridOmega * B * Real.cos (θ - 2 * Real.pi / 3),
      gridOmega * A * Real.cos (θ + 2 * Real.pi / 3)]
  let u_env : EuclideanSpace ℝ (Fin 3) :=
    !₂[dA * Real.sin θ, dB * Real.sin (θ - 2 * Real.pi / 3), dA * Real.sin (θ + 2 * Real.pi / 3)]
  have hdB : HasDerivAt caseE4AmpB dB t :=
    ((((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin.const_mul 2).const_add 8).congr_deriv
      (by dsimp only [dB]; ring)
  have h0 : HasDerivAt (0 : ℝ → ℝ) 0 t := hasDerivAt_const t 0
  have hdu : HasDerivAt caseE4Waveform (u_main + u_env) t :=
    (hasDerivAt_threePhaseWaveform (hasDerivAt_caseE2Amp t) hdB (hasDerivAt_caseE2Amp t)
      h0 h0 h0).congr_deriv
      (ext_fin_three (by dsimp [u_main, u_env, A, dA, θ]; ring_nf)
        (by dsimp [u_main, u_env, B, dB, θ]; ring_nf)
        (by dsimp [u_main, u_env, A, dA, θ]; ring_nf))
  have hcomp : clarkeCaseE4 = clarkeTransform ∘ caseE4Waveform := rfl
  rw [hcomp, Function.comp_apply, deriv_clarkeTransform_comp hdu.differentiableAt, hdu.deriv,
    map_add, planarDetForm_add_right]
  have hut : caseE4Waveform t =
      !₂[A * Real.sin θ, B * Real.sin (θ - 2 * Real.pi / 3), A * Real.sin (θ + 2 * Real.pi / 3)] :=
    ext_fin_three (by simp [caseE4Waveform, A, θ]) (by simp [caseE4Waveform, B, θ])
      (by simp [caseE4Waveform, A, θ])
  have hmain : planarDetForm ![clarkeTransform (caseE4Waveform t), clarkeTransform u_main] =
      gridOmega * ((1 / 2) * A ^ 2 + A * B) := by
    rw [hut, clarke_sin_cos_bracket, show θ - (θ - 2 * Real.pi / 3) = 2 * Real.pi / 3 by ring,
      show θ - 2 * Real.pi / 3 - (θ + 2 * Real.pi / 3) = -(4 * Real.pi / 3) by ring, Real.sin_neg,
      show θ + 2 * Real.pi / 3 - θ = 2 * Real.pi / 3 by ring, sin_two_pi_div_three,
      sin_four_pi_div_three]
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hs3]; ring
  have henv : planarDetForm ![clarkeTransform (caseE4Waveform t), clarkeTransform u_env] =
      (Real.sqrt 3)⁻¹ *
        ((A * dB - B * dA) * Real.sin (θ - 2 * Real.pi / 3) *
          (Real.sin θ - Real.sin (θ + 2 * Real.pi / 3))) := by
    rw [hut, planarDetForm_clarkeTransform]; dsimp only [u_env, vec3_zero, vec3_one, vec3_two]; ring
  have hA_bds : 9 ≤ A ∧ A ≤ 15 := caseE2Amp_bounds t
  have hB_bds : 6 ≤ B ∧ B ≤ 10 := by
    dsimp only [B, caseE4AmpB]
    exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * t)],
      by linarith [Real.sin_le_one (2 * Real.pi * t)]⟩
  have hmain_lo : 9450 * Real.pi ≤
      planarDetForm ![clarkeTransform (caseE4Waveform t), clarkeTransform u_main] := by
    rw [hmain, gridOmega_def]
    have hAB : (189 / 2 : ℝ) ≤ (1 / 2) * A ^ 2 + A * B := by nlinarith
    nlinarith [Real.pi_pos]
  have hdA_abs : |dA| ≤ 3 * Real.pi := by
    dsimp only [dA]; rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * Real.pi)]
    nlinarith [Real.abs_cos_le_one (Real.pi * t), Real.pi_pos]
  have hdB_abs : |dB| ≤ 4 * Real.pi := by
    dsimp only [dB]; rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
    nlinarith [Real.abs_cos_le_one (2 * Real.pi * t), Real.pi_pos]
  have hAdB_abs : |A * dB - B * dA| ≤ 90 * Real.pi := by
    rw [abs_le] at hdA_abs hdB_abs ⊢; exact ⟨by nlinarith, by nlinarith⟩
  have hsin_diff : |Real.sin θ - Real.sin (θ + 2 * Real.pi / 3)| ≤ 2 := by
    rw [abs_le]
    exact ⟨by linarith [Real.neg_one_le_sin θ, Real.sin_le_one (θ + 2 * Real.pi / 3)],
      by linarith [Real.sin_le_one θ, Real.neg_one_le_sin (θ + 2 * Real.pi / 3)]⟩
  have henv_abs : |planarDetForm ![clarkeTransform (caseE4Waveform t), clarkeTransform u_env]| ≤
      180 * Real.pi := by
    rw [henv, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt 3)⁻¹)]
    have hp1 := mul_le_mul hAdB_abs (Real.abs_sin_le_one (θ - 2 * Real.pi / 3))
      (abs_nonneg _) (by positivity)
    have hp2 := mul_le_mul hp1 hsin_diff (abs_nonneg _) (by positivity)
    have hp3 := mul_le_mul inv_sqrt_three_le_one hp2 (by positivity) zero_le_one
    linarith
  linarith [(abs_le.mp henv_abs).1, Real.pi_pos]

/-- Case E5 unbalanced phase-shift stationary waveform ($V_i = 12\;\mathrm{kV}$, $\varphi_i = 0$,
$\zeta_{\mathrm{b}} = -2\pi / 3$, $\zeta_{\mathrm{c}} = 1.5\pi / 3 = \pi / 2$). -/
noncomputable def caseE5Waveform (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  threePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) 0 0 0
    (-(2 * Real.pi / 3)) ((3 / 2) * Real.pi / 3) gridOmega t
/-- Definitional equality for `caseE5Waveform`. -/
lemma caseE5Waveform_def (t : ℝ) : caseE5Waveform t =
    threePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) 0 0 0
      (-(2 * Real.pi / 3)) ((3 / 2) * Real.pi / 3) gridOmega t := by rfl
/-- Case E5 Clarke $(\alpha, \beta)$ elliptical trajectory. -/
noncomputable def clarkeCaseE5 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  clarkeThreePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) 0 0 0
    (-(2 * Real.pi / 3)) ((3 / 2) * Real.pi / 3) gridOmega t
/-- Definitional equality for `clarkeCaseE5`. -/
lemma clarkeCaseE5_def : clarkeCaseE5 =
    clarkeThreePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) 0 0 0
      (-(2 * Real.pi / 3)) ((3 / 2) * Real.pi / 3) gridOmega := by rfl
private lemma stationaryArea_caseE5 :
    stationaryThreePhaseArea 12 12 12 (-(2 * Real.pi / 3)) ((3 / 2) * Real.pi / 3) =
      72 * (Real.sqrt 3 - 1) := by
  rw [stationaryThreePhaseArea_def, Real.sin_neg, sin_two_pi_div_three,
    show (3 / 2) * Real.pi / 3 = Real.pi / 2 by ring, Real.sin_pi_div_two,
    show -(2 * Real.pi / 3) + Real.pi / 2 = -(Real.pi / 6) by ring, Real.sin_neg,
    Real.sin_pi_div_six]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  apply mul_right_cancel₀ hs3
  calc
    (Real.sqrt 3)⁻¹ *
          (12 * 12 * -(Real.sqrt 3 / 2) + 12 * 12 * 1 - 12 * 12 * -(1 / 2)) * Real.sqrt 3
        = ((Real.sqrt 3)⁻¹ * Real.sqrt 3) * (216 - 72 * Real.sqrt 3) := by ring
    _ = 216 - 72 * Real.sqrt 3 := by rw [inv_mul_cancel₀ hs3, one_mul]
    _ = 72 * (Real.sqrt 3 * Real.sqrt 3 - Real.sqrt 3) := by
      rw [Real.mul_self_sqrt (by positivity)]; ring
    _ = 72 * (Real.sqrt 3 - 1) * Real.sqrt 3 := by ring
/-- Case E5 constant planar bracket: $[v(t), \dot{v}(t)] = 72(\sqrt{3} - 1)\,\omega_0$. -/
theorem planarDetForm_clarkeCaseE5 (t : ℝ) :
    planarDetForm ![clarkeCaseE5 t, deriv clarkeCaseE5 t] =
      72 * (Real.sqrt 3 - 1) * gridOmega := by
  rw [clarkeCaseE5_def, (planarDetForm_stationary_clarkeThreePhaseWaveform 12 12 12
    (-(2 * Real.pi / 3)) ((3 / 2) * Real.pi / 3) gridOmega t).1, stationaryArea_caseE5, mul_comm]
/-- Case E5 planar bracket is strictly positive everywhere. -/
theorem planarDetForm_clarkeCaseE5_pos (t : ℝ) :
    0 < planarDetForm ![clarkeCaseE5 t, deriv clarkeCaseE5 t] := by
  rw [planarDetForm_clarkeCaseE5]
  have h1lt : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  exact mul_pos (mul_pos (by positivity) (sub_pos.mpr h1lt)) gridOmega_pos
/-- Case E5 exact affine instantaneous frequency: $\omega_a(t) = 100\pi$ despite phase unbalance. -/
theorem affineInstFreq_clarkeCaseE5 (t : ℝ) : affineInstFreq clarkeCaseE5 t = gridOmega := by
  have h1lt : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  rw [clarkeCaseE5_def]
  refine affineInstFreq_stationary_clarkeThreePhaseWaveform gridOmega_pos ?_ t
  rw [stationaryArea_caseE5]
  exact (mul_pos (by positivity) (sub_pos.mpr h1lt)).ne'
/-- Case E5 per-unit affine instantaneous frequency: $\omega_a(t) / \omega_0 = 1$. -/
theorem affineInstFreq_clarkeCaseE5_pu (t : ℝ) :
    affineInstFreq clarkeCaseE5 t / gridOmega = 1 := by
  rw [affineInstFreq_clarkeCaseE5, div_self gridOmega_pos.ne']
/-- Case E5 Frenet instantaneous frequency is periodic with double-grid-frequency period
$1 / 100\;\mathrm{s}$. -/
theorem frenetInstFreq_clarkeCaseE5_periodic :
    Function.Periodic (frenetInstFreq clarkeCaseE5) (1 / 100) := by
  rw [clarkeCaseE5_def]
  exact frenetInstFreq_periodic_of_neg_shift
    (stationary_clarke_neg_shift 12 12 12 (-(2 * Real.pi / 3)) ((3 / 2) * Real.pi / 3))

/-- Case E5 Frenet instantaneous frequency is non-constant across time. -/
theorem frenetInstFreq_clarkeCaseE5_not_const :
    ∃ t₁ t₂ : ℝ, frenetInstFreq clarkeCaseE5 t₁ ≠ frenetInstFreq clarkeCaseE5 t₂ := by
  refine ⟨0, 1 / 200, ?_⟩
  have hn0 : ‖clarkeCaseE5 0‖ ^ 2 = 168 - 48 * Real.sqrt 3 := by
    rw [clarkeCaseE5_def, clarkeThreePhaseWaveform_apply, norm_clarkeTransform_sq_eq]
    simp only [threePhaseWaveform_apply_zero, threePhaseWaveform_apply_one,
      threePhaseWaveform_apply_two, Pi.zero_apply, mul_zero, add_zero, zero_add, sub_neg_eq_add,
      Real.sin_zero, sin_two_pi_div_three]
    rw [show (3 / 2) * Real.pi / 3 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    linear_combination 24 * hs3
  have hn1 : ‖clarkeCaseE5 (1 / 200)‖ ^ 2 = 168 := by
    have hsin1 : Real.sin (gridOmega * (1 / 200) - -(2 * Real.pi / 3)) = -(1 / 2) := by
      rw [gridOmega_def,
        show 100 * Real.pi * (1 / 200) - -(2 * Real.pi / 3) = Real.pi / 6 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_six]
    have hsin2 : Real.sin (gridOmega * (1 / 200) + (3 / 2) * Real.pi / 3) = 0 := by
      rw [gridOmega_def, show 100 * Real.pi * (1 / 200) + (3 / 2) * Real.pi / 3 = Real.pi by ring,
        Real.sin_pi]
    rw [clarkeCaseE5_def, clarkeThreePhaseWaveform_apply, norm_clarkeTransform_sq_eq]
    simp only [threePhaseWaveform_apply_zero, threePhaseWaveform_apply_one,
      threePhaseWaveform_apply_two, Pi.zero_apply, add_zero, hsin1, hsin2]
    rw [gridOmega_def, show 100 * Real.pi * (1 / 200) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have hs3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hn0_ne : 168 - 48 * Real.sqrt 3 ≠ 0 := (by linarith : 0 < 168 - 48 * Real.sqrt 3).ne'
  have hbr_ne : 72 * (Real.sqrt 3 - 1) * gridOmega ≠ 0 := by
    have h := planarDetForm_clarkeCaseE5_pos 0
    rw [planarDetForm_clarkeCaseE5] at h; exact h.ne'
  rw [frenetInstFreq_apply, frenetInstFreq_apply, planarDetForm_clarkeCaseE5,
    planarDetForm_clarkeCaseE5, hn0, hn1]
  intro heq
  rw [div_eq_div_iff hn0_ne (by norm_num)] at heq
  have hdiff := mul_left_cancel₀ hbr_ne heq
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  linarith

/-- Case E6 synchronous electromechanical phase oscillation
$\varphi(t) = \pi\sin\bigl(\frac{2}{5}\pi t\bigr)$. -/
noncomputable def caseE6Phase (t : ℝ) : ℝ := Real.pi * Real.sin ((2 / 5) * Real.pi * t)
/-- Definitional equality for `caseE6Phase`. -/
lemma caseE6Phase_def (t : ℝ) : caseE6Phase t = Real.pi * Real.sin ((2 / 5) * Real.pi * t) := by rfl
/-- Case E6 balanced time-varying-frequency three-phase waveform. -/
noncomputable def caseE6Waveform (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  threePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) caseE6Phase caseE6Phase caseE6Phase
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `caseE6Waveform`. -/
lemma caseE6Waveform_def (t : ℝ) :
    caseE6Waveform t =
      threePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) caseE6Phase caseE6Phase caseE6Phase
        (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t := by rfl
/-- Case E6 Clarke $(\alpha, \beta)$ circular trajectory with time-varying angular speed. -/
noncomputable def clarkeCaseE6 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  clarkeThreePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12)
    caseE6Phase caseE6Phase caseE6Phase (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `clarkeCaseE6`. -/
lemma clarkeCaseE6_def :
    clarkeCaseE6 =
      clarkeThreePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12)
        caseE6Phase caseE6Phase caseE6Phase (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega := by rfl

private lemma hasDerivAt_caseE6Phase (t : ℝ) :
    HasDerivAt caseE6Phase ((2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)) t :=
  (((hasDerivAt_id' t).const_mul ((2 / 5) * Real.pi)).sin.const_mul Real.pi).congr_deriv (by ring)

/-- Case E6 exact Frenet instantaneous frequency:
$\omega_\kappa(t) = \omega_0 + \frac{2}{5}\pi^2 \cos\bigl(\frac{2}{5}\pi t\bigr)$. -/
theorem frenetInstFreq_clarkeCaseE6 (t : ℝ) :
    frenetInstFreq clarkeCaseE6 t =
      gridOmega + (2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t) := by
  rw [clarkeCaseE6_def,
    frenetInstFreq_clarkeThreePhaseWaveform_balanced (by norm_num) (differentiableAt_const _)
      (hasDerivAt_caseE6Phase t).differentiableAt,
    (hasDerivAt_caseE6Phase t).deriv]

/-- Global positivity of the planar bracket along Case E6. -/
theorem planarDetForm_clarkeCaseE6_pos (t : ℝ) :
    0 < planarDetForm ![clarkeCaseE6 t, deriv clarkeCaseE6 t] := by
  have hn : ‖clarkeCaseE6 t‖ ^ 2 = 216 := by
    rw [clarkeCaseE6_def, norm_sq_clarkeThreePhaseWaveform_balanced]; norm_num
  have hf := frenetInstFreq_clarkeCaseE6 t
  rw [frenetInstFreq_apply, hn] at hf
  have hbr : planarDetForm ![clarkeCaseE6 t, deriv clarkeCaseE6 t] =
      216 * (gridOmega + (2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)) := by linarith
  rw [hbr, gridOmega_def]
  have h1 : -((2 / 5) * Real.pi ^ 2) ≤
      (2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t) := by
    nlinarith [sq_nonneg Real.pi, Real.neg_one_le_cos ((2 / 5) * Real.pi * t)]
  have h2 : Real.pi ^ 2 ≤ 4 * Real.pi := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  linarith [Real.pi_pos]

/-- Case E7 phase-`c` distinct phase modulation
$\varphi_{\mathrm{c}}(t) = \frac{11}{10}\pi\sin\bigl(\frac{2}{5}\pi t\bigr)$. -/
noncomputable def caseE7PhaseC (t : ℝ) : ℝ := (11 / 10) * Real.pi * Real.sin ((2 / 5) * Real.pi * t)
/-- Definitional equality for `caseE7PhaseC`. -/
lemma caseE7PhaseC_def (t : ℝ) :
    caseE7PhaseC t = (11 / 10) * Real.pi * Real.sin ((2 / 5) * Real.pi * t) := by rfl
/-- Case E7 three-phase waveform with unequal phase-angle oscillations. -/
noncomputable def caseE7Waveform (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  threePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) caseE6Phase caseE6Phase caseE7PhaseC
    (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `caseE7Waveform`. -/
lemma caseE7Waveform_def (t : ℝ) :
    caseE7Waveform t =
      threePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12) caseE6Phase caseE6Phase
        caseE7PhaseC (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t := by rfl
/-- Case E7 Clarke $(\alpha, \beta)$ trajectory. -/
noncomputable def clarkeCaseE7 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  clarkeThreePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12)
    caseE6Phase caseE6Phase caseE7PhaseC (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega t
/-- Definitional equality for `clarkeCaseE7`. -/
lemma clarkeCaseE7_def :
    clarkeCaseE7 =
      clarkeThreePhaseWaveform (fun _ ↦ 12) (fun _ ↦ 12) (fun _ ↦ 12)
        caseE6Phase caseE6Phase caseE7PhaseC (2 * Real.pi / 3) (2 * Real.pi / 3) gridOmega := by rfl

/-- `clarkeCaseE7` is smooth ($C^\infty$ / analytic) on $\mathbb{R}$. -/
theorem contDiff_clarkeCaseE7 : ContDiff ℝ ⊤ clarkeCaseE7 := by
  have hφa : ContDiff ℝ ⊤ caseE6Phase :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hφc : ContDiff ℝ ⊤ caseE7PhaseC :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hu : ContDiff ℝ ⊤ caseE7Waveform := contDiff_vec3
    (contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add hφa)))
    (contDiff_const.mul (Real.contDiff_sin.comp
      (((contDiff_const.mul contDiff_id).add hφa).sub contDiff_const)))
    (contDiff_const.mul (Real.contDiff_sin.comp
      (((contDiff_const.mul contDiff_id).add hφc).add contDiff_const)))
  exact clarkeTransform.contDiff.comp hu

/-- **Global non-inflectionality of Case E7**: $[v(t), \dot{v}(t)] > 0$ for every $t \in \mathbb{R}$
even under unequal phase-angle oscillations across the three phases. -/
theorem planarDetForm_clarkeCaseE7_pos (t : ℝ) :
    0 < planarDetForm ![clarkeCaseE7 t, deriv clarkeCaseE7 t] := by
  let ωi := gridOmega + (2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)
  let δ := (1 / 10) * Real.pi * Real.sin ((2 / 5) * Real.pi * t)
  let dδ := (1 / 25) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)
  let θa := gridOmega * t + caseE6Phase t
  let θb := gridOmega * t + caseE6Phase t - 2 * Real.pi / 3
  let θc := gridOmega * t + caseE7PhaseC t + 2 * Real.pi / 3
  let u_main : EuclideanSpace ℝ (Fin 3) :=
    !₂[ωi * 12 * Real.cos θa, ωi * 12 * Real.cos θb, ωi * 12 * Real.cos θc]
  let u_env : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 12 * dδ * Real.cos θc]
  have hdφc : HasDerivAt caseE7PhaseC (ωi - gridOmega + dδ) t :=
    (((hasDerivAt_id' t).const_mul ((2 / 5) * Real.pi)).sin.const_mul
      ((11 / 10) * Real.pi)).congr_deriv (by dsimp only [ωi, dδ]; ring)
  have hdu : HasDerivAt caseE7Waveform (u_main + u_env) t :=
    (hasDerivAt_threePhaseWaveform (hasDerivAt_const t 12) (hasDerivAt_const t 12)
      (hasDerivAt_const t 12) (hasDerivAt_caseE6Phase t) (hasDerivAt_caseE6Phase t)
      hdφc).congr_deriv
      (ext_fin_three (by dsimp [u_main, u_env, ωi, θa]; ring)
        (by dsimp [u_main, u_env, ωi, θb]; ring) (by dsimp [u_main, u_env, ωi, dδ, θc]; ring))
  have hcomp : clarkeCaseE7 = clarkeTransform ∘ caseE7Waveform := rfl
  rw [hcomp, Function.comp_apply, deriv_clarkeTransform_comp hdu.differentiableAt, hdu.deriv,
    map_add, planarDetForm_add_right]
  have hut : caseE7Waveform t = !₂[12 * Real.sin θa, 12 * Real.sin θb, 12 * Real.sin θc] :=
    ext_fin_three (by simp [caseE7Waveform, θa]) (by simp [caseE7Waveform, θb])
      (by simp [caseE7Waveform, θc])
  have hmain : planarDetForm ![clarkeTransform (caseE7Waveform t), clarkeTransform u_main] =
      144 * ωi * (1 / 2 + Real.cos δ) := by
    have hd1 : θa - θb = 2 * Real.pi / 3 := by dsimp only [θa, θb]; ring
    have hd2 : θb - θc = (2 * Real.pi / 3 - δ) - 2 * Real.pi := by
      dsimp only [θb, θc, δ, caseE6Phase, caseE7PhaseC]; ring
    have hd3 : θc - θa = 2 * Real.pi / 3 + δ := by
      dsimp only [θc, θa, δ, caseE6Phase, caseE7PhaseC]; ring
    have hsum : Real.sin (2 * Real.pi / 3 - δ) + Real.sin (2 * Real.pi / 3 + δ) =
        Real.sqrt 3 * Real.cos δ := by rw [Real.sin_sub, Real.sin_add, sin_two_pi_div_three]; ring
    rw [hut, clarke_sin_cos_bracket, hd1, hd2, Real.sin_sub_two_pi, hd3, sin_two_pi_div_three]
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    calc
      ωi * (Real.sqrt 3)⁻¹ *
            (12 * 12 * (Real.sqrt 3 / 2) + 12 * 12 * Real.sin (2 * Real.pi / 3 - δ) +
              12 * 12 * Real.sin (2 * Real.pi / 3 + δ))
          = 144 * ωi * ((Real.sqrt 3)⁻¹ *
              (Real.sqrt 3 / 2 +
                (Real.sin (2 * Real.pi / 3 - δ) + Real.sin (2 * Real.pi / 3 + δ)))) := by ring
      _ = 144 * ωi * (1 / 2 + Real.cos δ) := by rw [hsum]; field_simp [hs3]
  have henv : planarDetForm ![clarkeTransform (caseE7Waveform t), clarkeTransform u_env] =
      (Real.sqrt 3)⁻¹ * (144 * dδ * Real.cos θc * (Real.sin θb - Real.sin θa)) := by
    rw [hut, planarDetForm_clarkeTransform]; dsimp only [u_env, vec3_zero, vec3_one, vec3_two]; ring
  have hω_lo : 98 * Real.pi ≤ ωi := by
    dsimp only [ωi]; rw [gridOmega_def]
    have h1 : -(Real.pi ^ 2) ≤ Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t) := by
      nlinarith [sq_nonneg Real.pi, Real.neg_one_le_cos ((2 / 5) * Real.pi * t)]
    have h2 : Real.pi ^ 2 ≤ 4 * Real.pi := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    nlinarith [Real.pi_pos]
  have hcos_δ : 0 ≤ Real.cos δ := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · dsimp only [δ]; nlinarith [Real.neg_one_le_sin ((2 / 5) * Real.pi * t), Real.pi_pos]
    · dsimp only [δ]; nlinarith [Real.sin_le_one ((2 / 5) * Real.pi * t), Real.pi_pos]
  have hmain_lo : 7056 * Real.pi ≤
      planarDetForm ![clarkeTransform (caseE7Waveform t), clarkeTransform u_main] := by
    rw [hmain]; nlinarith [Real.pi_pos]
  have hdδ_abs : |dδ| ≤ (4 / 25) * Real.pi := by
    dsimp only [dδ]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / 25) * Real.pi ^ 2)]
    have h1 : Real.pi ^ 2 ≤ 4 * Real.pi := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    nlinarith [Real.abs_cos_le_one ((2 / 5) * Real.pi * t), sq_nonneg Real.pi]
  have hsin_diff : |Real.sin θb - Real.sin θa| ≤ 2 := by
    rw [abs_le]
    exact ⟨by linarith [Real.neg_one_le_sin θb, Real.sin_le_one θa],
      by linarith [Real.sin_le_one θb, Real.neg_one_le_sin θa]⟩
  have henv_abs : |planarDetForm ![clarkeTransform (caseE7Waveform t), clarkeTransform u_env]| ≤
      (1152 / 25) * Real.pi := by
    rw [henv, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt 3)⁻¹),
      abs_of_pos (by positivity : (0 : ℝ) < 144)]
    have hp1 := mul_le_mul hdδ_abs (Real.abs_cos_le_one θc) (abs_nonneg _) (by positivity)
    have hp2 := mul_le_mul hp1 hsin_diff (abs_nonneg _) (by positivity)
    have hp3 : 144 * |dδ| * |Real.cos θc| * |Real.sin θb - Real.sin θa| ≤ (1152 / 25) * Real.pi :=
      by linarith
    have hp4 := mul_le_mul inv_sqrt_three_le_one hp3 (by positivity) zero_le_one
    linarith
  linarith [(abs_le.mp henv_abs).1, Real.pi_pos]

end CaseStudiesE1ToE7

section SinglePhaseAndDelayQuadrature

/-- Damped phase-angle modulation
$\varphi(t) = \frac{1}{20}\,\omega_0 e^{-t}\bigl(1 - \cos(\pi t)\bigr)$ of the single-phase case
study. -/
noncomputable def singlePhaseCasePhase (t : ℝ) : ℝ :=
  (1 / 20) * gridOmega * Real.exp (-t) * (1 - Real.cos (Real.pi * t))
/-- Definitional equality for `singlePhaseCasePhase`. -/
lemma singlePhaseCasePhase_def (t : ℝ) :
    singlePhaseCasePhase t =
      (1 / 20) * gridOmega * Real.exp (-t) * (1 - Real.cos (Real.pi * t)) := by rfl
/-- Single-phase benchmark signal $v(t) = 12\sin(\omega_0 t + \varphi(t))$ with
$\varphi = \text{`singlePhaseCasePhase`}$. -/
noncomputable def singlePhaseCaseSignal (t : ℝ) : ℝ :=
  12 * Real.sin (gridOmega * t + singlePhaseCasePhase t)
/-- Definitional equality for `singlePhaseCaseSignal`. -/
lemma singlePhaseCaseSignal_def (t : ℝ) :
    singlePhaseCaseSignal t = 12 * Real.sin (gridOmega * t + singlePhaseCasePhase t) := by rfl

/-- `singlePhaseCaseSignal` is smooth ($C^\infty$ / analytic) on
$\mathbb{R}$. -/
theorem contDiff_singlePhaseCaseSignal : ContDiff ℝ ⊤ singlePhaseCaseSignal := by
  have hφ : ContDiff ℝ ⊤ singlePhaseCasePhase :=
    ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).mul
      (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))
  exact contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add hφ))

/-- Closed-form analytical instantaneous frequency $\omega_0 + \dot{\varphi}(t)$ of the
single-phase benchmark signal `singlePhaseCaseSignal`. -/
theorem deriv_singlePhaseCaseTotalPhase (t : ℝ) :
    deriv (fun s ↦ gridOmega * s + singlePhaseCasePhase s) t =
      gridOmega +
        (1 / 20) * gridOmega * Real.exp (-t) *
          (Real.pi * Real.sin (Real.pi * t) - (1 - Real.cos (Real.pi * t))) := by
  have hexp : HasDerivAt (fun s ↦ (1 / 20) * gridOmega * Real.exp (-s))
      (-((1 / 20) * gridOmega * Real.exp (-t))) t :=
    ((hasDerivAt_neg t).exp.const_mul ((1 / 20) * gridOmega)).congr_deriv (by ring)
  have hcos : HasDerivAt (fun s ↦ 1 - Real.cos (Real.pi * s))
      (Real.pi * Real.sin (Real.pi * t)) t :=
    ((hasDerivAt_id' t).const_mul Real.pi).cos.const_sub 1 |>.congr_deriv (by ring)
  have hφ : HasDerivAt singlePhaseCasePhase
      ((1 / 20) * gridOmega * Real.exp (-t) *
        (Real.pi * Real.sin (Real.pi * t) - (1 - Real.cos (Real.pi * t)))) t :=
    (hexp.mul hcos).congr_deriv (by ring)
  exact (((hasDerivAt_id' t).const_mul gridOmega).add hφ).congr_deriv (by ring) |>.deriv

/-- Transport-delay two-dimensional quadrature lift $t \mapsto (v(t), v(t - \tau))$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def delayQuadratureLift (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v t, v (t - τ)]
/-- Definitional equality for `delayQuadratureLift`. -/
lemma delayQuadratureLift_def (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    delayQuadratureLift τ v t = !₂[v t, v (t - τ)] := by rfl
@[simp, grind =]
lemma delayQuadratureLift_apply_zero (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    delayQuadratureLift τ v t 0 = v t := by rfl
@[simp, grind =]
lemma delayQuadratureLift_apply_one (τ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    delayQuadratureLift τ v t 1 = v (t - τ) := by rfl

/-- At nominal quarter-period transport delay $\tau = \pi / (2\omega_0)$ ($\omega_0 > 0$),
`delayQuadratureLift` maps $v(s) = V\sin(\omega_0 s + \theta_0)$ onto the orthogonal circular pair
$(V\sin(\omega_0 t + \theta_0), -V\cos(\omega_0 t + \theta_0))$. -/
theorem delayQuadratureLift_stationary_sin {ω₀ : ℝ} (hω : 0 < ω₀) (V θ₀ t : ℝ) :
    delayQuadratureLift (Real.pi / (2 * ω₀)) (fun s ↦ V * Real.sin (ω₀ * s + θ₀)) t =
      !₂[V * Real.sin (ω₀ * t + θ₀), -V * Real.cos (ω₀ * t + θ₀)] := by
  refine ext_fin_two rfl ?_
  rw [delayQuadratureLift_apply_one, vec2_one]
  have harg : ω₀ * (t - Real.pi / (2 * ω₀)) + θ₀ = (ω₀ * t + θ₀) - Real.pi / 2 := by
    field_simp [hω.ne']; ring
  rw [harg, Real.sin_sub_pi_div_two]; ring

/-- At nominal quarter-period transport delay $\tau = \pi / (2\omega_0)$ ($\omega_0 > 0$), a
stationary sinusoid of amplitude $V$ has constant squared Euclidean norm $V^2$. -/
theorem norm_sq_delayQuadratureLift_stationary_sin {ω₀ : ℝ} (hω : 0 < ω₀) (V θ₀ t : ℝ) :
    ‖delayQuadratureLift (Real.pi / (2 * ω₀)) (fun s ↦ V * Real.sin (ω₀ * s + θ₀)) t‖ ^ 2 =
      V ^ 2 := by
  rw [delayQuadratureLift_stationary_sin hω, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination V ^ 2 * Real.sin_sq_add_cos_sq (ω₀ * t + θ₀)

private lemma delayQuadratureLift_sin_brackets (ω₁ V θ₀ τ t : ℝ) :
    planarDetForm
        ![delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s + θ₀)) t,
          deriv (delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s + θ₀))) t] =
      ω₁ * V ^ 2 * Real.sin (ω₁ * τ) ∧
    planarDetForm
        ![deriv (delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s + θ₀))) t,
          deriv (deriv (delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s + θ₀)))) t] =
      ω₁ ^ 3 * V ^ 2 * Real.sin (ω₁ * τ) := by
  set w := delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s + θ₀))
  have hdw : ∀ s, HasDerivAt w
      (!₂[ω₁ * V * Real.cos (ω₁ * s + θ₀), ω₁ * V * Real.cos (ω₁ * (s - τ) + θ₀)] :
        EuclideanSpace ℝ (Fin 2)) s := fun s ↦ by
    have h0 : HasDerivAt (fun r ↦ V * Real.sin (ω₁ * r + θ₀)) (ω₁ * V * Real.cos (ω₁ * s + θ₀)) s :=
      ((((hasDerivAt_id' s).const_mul ω₁).add_const θ₀).sin.const_mul V).congr_deriv (by ring)
    have h1 : HasDerivAt (fun r ↦ V * Real.sin (ω₁ * (r - τ) + θ₀))
        (ω₁ * V * Real.cos (ω₁ * (s - τ) + θ₀)) s :=
      (((((hasDerivAt_id' s).sub_const τ).const_mul ω₁).add_const θ₀).sin.const_mul V).congr_deriv
        (by ring)
    exact hasDerivAt_vec2 h0 h1
  have hd2w : deriv (deriv w) t = -(ω₁ ^ 2) • w t := by
    rw [funext fun s ↦ (hdw s).deriv]
    have h0 : HasDerivAt (fun r ↦ ω₁ * V * Real.cos (ω₁ * r + θ₀))
        (-(ω₁ ^ 2 * V * Real.sin (ω₁ * t + θ₀))) t :=
      ((((hasDerivAt_id' t).const_mul ω₁).add_const θ₀).cos.const_mul (ω₁ * V)).congr_deriv
        (by ring)
    have h1 : HasDerivAt (fun r ↦ ω₁ * V * Real.cos (ω₁ * (r - τ) + θ₀))
        (-(ω₁ ^ 2 * V * Real.sin (ω₁ * (t - τ) + θ₀))) t :=
      (((((hasDerivAt_id' t).sub_const τ).const_mul ω₁).add_const θ₀).cos.const_mul
        (ω₁ * V)).congr_deriv (by ring)
    rw [(hasDerivAt_vec2 h0 h1).deriv]
    exact ext_fin_two (by simp [w]; ring) (by simp [w]; ring)
  have hb1 : planarDetForm ![w t, deriv w t] = ω₁ * V ^ 2 * Real.sin (ω₁ * τ) := by
    rw [(hdw t).deriv, planarDetForm_apply]
    dsimp only [w, delayQuadratureLift_apply_zero, delayQuadratureLift_apply_one, vec2_zero,
      vec2_one]
    calc
      V * Real.sin (ω₁ * t + θ₀) * (ω₁ * V * Real.cos (ω₁ * (t - τ) + θ₀)) -
            V * Real.sin (ω₁ * (t - τ) + θ₀) * (ω₁ * V * Real.cos (ω₁ * t + θ₀))
          = ω₁ * V ^ 2 * Real.sin ((ω₁ * t + θ₀) - (ω₁ * (t - τ) + θ₀)) := by
            rw [Real.sin_sub]; ring
      _ = ω₁ * V ^ 2 * Real.sin (ω₁ * τ) := by
        rw [show (ω₁ * t + θ₀) - (ω₁ * (t - τ) + θ₀) = ω₁ * τ by ring]
  refine ⟨hb1, ?_⟩
  rw [hd2w]
  have hlin := alternatingTwoForm_linear_comb planarDetForm 0 1 (-(ω₁ ^ 2)) 0 (w t) (deriv w t)
  simp only [zero_smul, one_smul, zero_add, add_zero, zero_mul, one_mul, zero_sub, neg_neg] at hlin
  rw [hlin, hb1]; ring

/-- **Exact affine frequency recovery under arbitrary non-degenerate transport delay**: for any
stationary sinusoid $v(s) = V\sin(\omega_1 s + \theta_0)$ with $\omega_1 > 0$, $V \neq 0$, and
transport delay $\tau$ satisfying $\sin(\omega_1 \tau) \neq 0$, `affineInstFreq` on
`delayQuadratureLift τ v` recovers $\omega_1$ identically. -/
theorem affineInstFreq_delayQuadratureLift_sin {ω₁ V τ : ℝ} (hω₁ : 0 < ω₁) (hV : V ≠ 0)
    (hsin : Real.sin (ω₁ * τ) ≠ 0) (θ₀ t : ℝ) :
    affineInstFreq (delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s + θ₀))) t = ω₁ := by
  obtain ⟨hb1, hb2⟩ := delayQuadratureLift_sin_brackets ω₁ V θ₀ τ t
  have hV2 : V ^ 2 ≠ 0 := pow_ne_zero 2 hV
  rw [affineInstFreq_apply, hb2, hb1,
    show ω₁ ^ 3 * V ^ 2 * Real.sin (ω₁ * τ) / (ω₁ * V ^ 2 * Real.sin (ω₁ * τ)) = ω₁ ^ 2 by
      field_simp [hω₁.ne', hV2, hsin],
    Real.sqrt_sq hω₁.le]

/-- At nominal quarter-period transport delay $\tau = \pi / (2\omega_0)$ ($\omega_0 > 0$,
$V \neq 0$), `affineInstFreq` on `delayQuadratureLift` recovers $\omega_0$ identically. -/
theorem affineInstFreq_delayQuadratureLift_stationary_sin {ω₀ V : ℝ} (hω : 0 < ω₀) (hV : V ≠ 0)
    (θ₀ t : ℝ) :
    affineInstFreq
      (delayQuadratureLift (Real.pi / (2 * ω₀)) (fun s ↦ V * Real.sin (ω₀ * s + θ₀))) t = ω₀ := by
  refine affineInstFreq_delayQuadratureLift_sin hω hV ?_ θ₀ t
  rw [show ω₀ * (Real.pi / (2 * ω₀)) = Real.pi / 2 by field_simp [hω.ne'], Real.sin_pi_div_two]
  exact one_ne_zero

private lemma delayQuadratureLift_norm_sq_pair {ω₁ : ℝ} (hω₁ : 0 < ω₁) (V τ : ℝ) :
    ‖delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s)) (τ / 2)‖ ^ 2 =
        2 * V ^ 2 * Real.sin (ω₁ * τ / 2) ^ 2 ∧
      ‖delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s)) (τ / 2 + Real.pi / (2 * ω₁))‖ ^ 2 =
        2 * V ^ 2 * Real.cos (ω₁ * τ / 2) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, delayQuadratureLift_apply_zero,
      delayQuadratureLift_apply_one]
    rw [show ω₁ * (τ / 2) = ω₁ * τ / 2 by ring,
      show ω₁ * (τ / 2 - τ) = -(ω₁ * τ / 2) by ring, Real.sin_neg]; ring
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, delayQuadratureLift_apply_zero,
      delayQuadratureLift_apply_one]
    have ha1 : ω₁ * (τ / 2 + Real.pi / (2 * ω₁)) = ω₁ * τ / 2 + Real.pi / 2 := by
      field_simp [hω₁.ne']
    have ha2 : ω₁ * (τ / 2 + Real.pi / (2 * ω₁) - τ) = Real.pi / 2 - ω₁ * τ / 2 := by
      field_simp [hω₁.ne']; ring
    rw [ha1, ha2, Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub]; ring

private lemma delayQuadratureLift_norm_sq_ne {ω₁ V τ : ℝ} (hV : V ≠ 0)
    (hcos : Real.cos (ω₁ * τ) ≠ 0) :
    2 * V ^ 2 * Real.sin (ω₁ * τ / 2) ^ 2 ≠ 2 * V ^ 2 * Real.cos (ω₁ * τ / 2) ^ 2 := by
  intro heq
  have hdouble : Real.cos (ω₁ * τ) = Real.cos (ω₁ * τ / 2) ^ 2 - Real.sin (ω₁ * τ / 2) ^ 2 := by
    calc
      Real.cos (ω₁ * τ) = Real.cos (2 * (ω₁ * τ / 2)) := by congr 1; ring
      _ = Real.cos (ω₁ * τ / 2) ^ 2 - Real.sin (ω₁ * τ / 2) ^ 2 := Real.cos_two_mul' _
  have hzero : 2 * V ^ 2 * Real.cos (ω₁ * τ) = 0 := by rw [hdouble]; linarith
  exact hcos ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hV)))

/-- **Loss of orthogonality under off-nominal transport-delay quadrature**: whenever $\omega_1 > 0$,
$V \neq 0$, and $\cos(\omega_1 \tau) \neq 0$, the squared norm $\|w(t)\|^2$ of
`delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s))` is not constant in time. -/
theorem delayQuadratureLift_offNominal_norm_not_const {ω₁ V τ : ℝ} (hω₁ : 0 < ω₁) (hV : V ≠ 0)
    (hcos : Real.cos (ω₁ * τ) ≠ 0) :
    ∃ t₁ t₂ : ℝ,
      ‖delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s)) t₁‖ ^ 2 ≠
        ‖delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s)) t₂‖ ^ 2 := by
  obtain ⟨hn1, hn2⟩ := delayQuadratureLift_norm_sq_pair hω₁ V τ
  exact ⟨τ / 2, τ / 2 + Real.pi / (2 * ω₁), by
    rw [hn1, hn2]; exact delayQuadratureLift_norm_sq_ne hV hcos⟩

/-- Under off-nominal transport-delay quadrature ($\omega_1 > 0$, $V \neq 0$,
$\sin(\omega_1 \tau) \neq 0$, $\cos(\omega_1 \tau) \neq 0$), `frenetInstFreq` oscillates across time
while `affineInstFreq` remains identically equal to $\omega_1$. -/
theorem frenetInstFreq_delayQuadratureLift_sin_not_const {ω₁ V τ : ℝ} (hω₁ : 0 < ω₁) (hV : V ≠ 0)
    (hsin : Real.sin (ω₁ * τ) ≠ 0) (hcos : Real.cos (ω₁ * τ) ≠ 0) :
    ∃ t₁ t₂ : ℝ,
      frenetInstFreq (delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s))) t₁ ≠
        frenetInstFreq (delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s))) t₂ := by
  obtain ⟨hn1, hn2⟩ := delayQuadratureLift_norm_sq_pair hω₁ V τ
  let t₁ := τ / 2
  let t₂ := τ / 2 + Real.pi / (2 * ω₁)
  refine ⟨t₁, t₂, ?_⟩
  have hsin_half : Real.sin (ω₁ * τ) = 2 * Real.sin (ω₁ * τ / 2) * Real.cos (ω₁ * τ / 2) := by
    calc
      Real.sin (ω₁ * τ) = Real.sin (2 * (ω₁ * τ / 2)) := by congr 1; ring
      _ = 2 * Real.sin (ω₁ * τ / 2) * Real.cos (ω₁ * τ / 2) := Real.sin_two_mul _
  have hs_ne : Real.sin (ω₁ * τ / 2) ≠ 0 := fun h0 ↦ hsin (by rw [hsin_half, h0]; ring)
  have hc_ne : Real.cos (ω₁ * τ / 2) ≠ 0 := fun h0 ↦ hsin (by rw [hsin_half, h0]; ring)
  have hb1 : planarDetForm
      ![delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s)) t₁,
        deriv (delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s))) t₁] =
      ω₁ * V ^ 2 * Real.sin (ω₁ * τ) := by
    simpa using (delayQuadratureLift_sin_brackets ω₁ V 0 τ t₁).1
  have hb2 : planarDetForm
      ![delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s)) t₂,
        deriv (delayQuadratureLift τ (fun s ↦ V * Real.sin (ω₁ * s))) t₂] =
      ω₁ * V ^ 2 * Real.sin (ω₁ * τ) := by
    simpa using (delayQuadratureLift_sin_brackets ω₁ V 0 τ t₂).1
  have hn1_ne : 2 * V ^ 2 * Real.sin (ω₁ * τ / 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hV)) (pow_ne_zero 2 hs_ne)
  have hn2_ne : 2 * V ^ 2 * Real.cos (ω₁ * τ / 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hV)) (pow_ne_zero 2 hc_ne)
  have hbr_ne : ω₁ * V ^ 2 * Real.sin (ω₁ * τ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hω₁.ne' (pow_ne_zero 2 hV)) hsin
  rw [frenetInstFreq_apply, frenetInstFreq_apply, hb1, hb2, hn1, hn2]
  intro heq
  rw [div_eq_div_iff hn1_ne hn2_ne] at heq
  exact delayQuadratureLift_norm_sq_ne hV hcos (mul_left_cancel₀ hbr_ne heq).symm

/-- Concrete off-nominal witness at $\omega_1 = \frac{1}{2}\omega_0$, nominal delay
$\tau = \pi / (2\omega_0)$, and $V = 12$: the transport-delay quadrature norm is not constant, while
`affineInstFreq` still recovers $\frac{1}{2}\omega_0$ everywhere. -/
theorem delayQuadratureLift_halfGridOmega_norm_not_const :
    (∃ t₁ t₂ : ℝ,
      ‖delayQuadratureLift (Real.pi / (2 * gridOmega))
          (fun s ↦ 12 * Real.sin ((1 / 2) * gridOmega * s)) t₁‖ ^ 2 ≠
        ‖delayQuadratureLift (Real.pi / (2 * gridOmega))
          (fun s ↦ 12 * Real.sin ((1 / 2) * gridOmega * s)) t₂‖ ^ 2) ∧
    ∀ t : ℝ,
      affineInstFreq
        (delayQuadratureLift (Real.pi / (2 * gridOmega))
          (fun s ↦ 12 * Real.sin ((1 / 2) * gridOmega * s))) t = (1 / 2) * gridOmega := by
  have hω₁ : 0 < (1 / 2) * gridOmega := mul_pos (by positivity) gridOmega_pos
  have harg : (1 / 2) * gridOmega * (Real.pi / (2 * gridOmega)) = Real.pi / 4 := by
    field_simp [gridOmega_pos.ne']; ring
  have hcos : Real.cos ((1 / 2) * gridOmega * (Real.pi / (2 * gridOmega))) ≠ 0 := by
    rw [harg, Real.cos_pi_div_four]; positivity
  have hsin : Real.sin ((1 / 2) * gridOmega * (Real.pi / (2 * gridOmega))) ≠ 0 := by
    rw [harg, Real.sin_pi_div_four]; positivity
  refine ⟨delayQuadratureLift_offNominal_norm_not_const hω₁ (by norm_num) hcos, fun t ↦ ?_⟩
  simpa using affineInstFreq_delayQuadratureLift_sin hω₁ (by norm_num) hsin 0 t

end SinglePhaseAndDelayQuadrature

end Papers.arxiv_2310_12299
