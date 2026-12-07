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

public import Papers.arxiv_2310_12299.CaseStudies

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Transient Three-Phase Instantaneous Frequency Benchmarks

Analytical frequency-tracking theorems and statement-discrepancy characterizations for synchronous
and transient unbalanced three-phase waveforms in `arXiv:2310.12299v2`:
1. **Synchronous phase modulation and Case E6**: for constant $(V_{\mathrm{a}}, V_{\mathrm{b}},
   V_{\mathrm{c}})$, shifts $(\zeta_{\mathrm{b}}, \zeta_{\mathrm{c}})$, and $C^2$ phase $\varphi$,
   $\ddot{\varphi}(t)$ cancels in $[\dot{v}(t), \ddot{v}(t)]$, giving $\omega_a(t) = \omega_0 +
   \dot{\varphi}(t)$ (and $\omega_a = \omega_\kappa$ on Case E6).
2. **Case E4 unbalanced amplitude modulation**: neither $[v(t), \dot{v}(t)]$ nor $\omega_a(t)$ is
   constant ($\omega_a(0) < \omega_0 < \omega_a(1 / 2)$), while $|\omega_a(t) / \omega_0 - 1| \le
   1 / 50$ holds for all $t \in \mathbb{R}$.
3. **Case E7 unequal phase swings**: $\omega_a(t)$ tracks $\omega_0 + \frac{2}{5}\pi^2
   \cos(\frac{2}{5}\pi t)$ within $\frac{1}{40}\omega_0$, whereas at $t = 5 / 4$ all phase
   modulations have zero derivative yet $\omega_\kappa(5 / 4) > \omega_0$.

## Main declarations

- `planarDetForm_synchronous_clarkeThreePhaseWaveform`,
  `affineInstFreq_synchronous_clarkeThreePhaseWaveform`,
  `affineInstFreq_clarkeCaseE6`,
  `affineInstFreq_clarkeCaseE6_eq_frenetInstFreq`.
- `planarDetForm_clarkeCaseE4_not_const`,
  `affineInstFreq_clarkeCaseE4_zero_lt_gridOmega`,
  `affineInstFreq_clarkeCaseE4_zero_ne_gridOmega`,
  `affineInstFreq_clarkeCaseE4_not_const`,
  `abs_affineInstFreq_clarkeCaseE4_pu_sub_one_le`.
- `abs_affineInstFreq_clarkeCaseE7_sub_le`,
  `deriv_caseE6Phase_five_div_four`,
  `deriv_caseE7PhaseC_five_div_four`,
  `frenetInstFreq_clarkeCaseE7_five_div_four_gt_gridOmega`,
  `frenetInstFreq_clarkeCaseE7_five_div_four_ne_instFreq`.

## Source correspondence

- `freqaffine.tex`: lines 451–467 (synchronous
  family), lines 505–574 (Case E4), and lines 577–611 (Cases E6–E7).

## Formalization Notes

- Statement discrepancy on line 515 (`arXiv:2310.12299v2`): for E3–E5
  ($\varphi_i = 0$), the prose states that the $(\alpha, \beta)$ curves are ellipses and
  `\label{eq:IF}` returns a constant $\omega_a = \omega_0$ (in pu). While E3 and E5 have constant
  amplitudes and $\omega_a(t) = \omega_0$, E4 has time-varying unequal envelopes, so
  $[v(t), \dot{v}(t)]$ (`planarDetForm_clarkeCaseE4_not_const`) and
  $\omega_a$
  (`affineInstFreq_clarkeCaseE4_not_const`) vary in time while
  $|\omega_a(t) / \omega_0 - 1|
  \le 1 / 50$ globally (`abs_affineInstFreq_clarkeCaseE4_pu_sub_one_le`).
-/

public section

open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2310_12299

open Affine

section PrivateHelpers

@[simp] private lemma vec3_zero (x y z : ℝ) : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 0 = x := rfl
@[simp] private lemma vec3_one (x y z : ℝ) : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 1 = y := rfl
@[simp] private lemma vec3_two (x y z : ℝ) : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 2 = z := rfl
private lemma ext_fin_three {u v : EuclideanSpace ℝ (Fin 3)} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := by ext i; fin_cases i <;> assumption
private lemma vec3_eq_smul_std (x y z : ℝ) : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) =
    x • (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) + y • !₂[0, 1, 0] + z • !₂[0, 0, 1] :=
  ext_fin_three (by simp) (by simp) (by simp)
private lemma hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s, h s] : EuclideanSpace ℝ (Fin 3))) (!₂[f', g', h']) t := by
  rw [show (fun s ↦ (!₂[f s, g s, h s] : EuclideanSpace ℝ (Fin 3))) = fun s ↦
    f s • (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) + g s • !₂[0, 1, 0] + h s • !₂[0, 0, 1]
    from funext fun s ↦ vec3_eq_smul_std (f s) (g s) (h s), vec3_eq_smul_std f' g' h']
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)
private lemma clarkeTransform_comp_jets {u du : ℝ → EuclideanSpace ℝ (Fin 3)}
    {d2u : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hdu : ∀ s, HasDerivAt u (du s) s)
    (hd2u : HasDerivAt du d2u t) : deriv (clarkeTransform ∘ u) t = clarkeTransform (du t) ∧
      deriv (deriv (clarkeTransform ∘ u)) t = clarkeTransform d2u := by
  have hd1 := fun s ↦ hasDerivAt_clarkeTransform_comp (hdu s)
  exact ⟨(hd1 t).deriv, by
    rw [funext fun s ↦ (hd1 s).deriv]; exact (hasDerivAt_clarkeTransform_comp hd2u).deriv⟩
private lemma planarDetForm_add_right (x y z : EuclideanSpace ℝ (Fin 2)) :
    planarDetForm ![x, y + z] = planarDetForm ![x, y] + planarDetForm ![x, z] := by
  simp only [planarDetForm_apply, PiLp.add_apply]; ring
private lemma planarDetForm_jet_decomp (a b : ℝ) (v dv w : EuclideanSpace ℝ (Fin 2)) :
    planarDetForm ![dv, a • dv - b • v + w] =
      b * planarDetForm ![v, dv] + planarDetForm ![dv, w] := by
  simp only [planarDetForm_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring
private lemma planarDetForm_clarkeTransform_zero_zero (u : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    planarDetForm ![clarkeTransform u, clarkeTransform (!₂[0, 0, ρ] : EuclideanSpace ℝ (Fin 3))] =
      (Real.sqrt 3)⁻¹ * ((u 1 - u 0) * ρ) := by
  rw [planarDetForm_clarkeTransform]; dsimp only [vec3_zero, vec3_one, vec3_two]; ring
private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
private lemma inv_sqrt_three_le_ten_div_seventeen : (Real.sqrt 3)⁻¹ ≤ 10 / 17 := by
  have hle : (17 : ℝ) / 10 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; norm_num
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 17 / 10) hle; norm_num at hinv; exact hinv
private lemma abs_inv_sqrt_three_mul_three_le {a b c A B C : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) : |(Real.sqrt 3)⁻¹ * (a * b * c)| ≤ A * B * C := by
  have hab := mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)
  have habc := mul_le_mul hab hc (abs_nonneg _)
    (mul_nonneg (le_trans (abs_nonneg _) ha) (le_trans (abs_nonneg _) hb))
  have h1 : (Real.sqrt 3)⁻¹ ≤ 1 := inv_sqrt_three_le_ten_div_seventeen.trans (by norm_num)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt 3)⁻¹)]
  linarith [mul_le_mul h1 habc (by positivity) zero_le_one]
private lemma abs_planarDetForm_clarkeTransform_le_symm {u w : EuclideanSpace ℝ (Fin 3)}
    {u0 u1 w0 w1 : ℝ} (hu0 : |u 0| ≤ u0) (hu1 : |u 1| ≤ u1) (hu2 : |u 2| ≤ u0)
    (hw0 : |w 0| ≤ w0) (hw1 : |w 1| ≤ w1) (hw2 : |w 2| ≤ w0) :
    |planarDetForm ![clarkeTransform u, clarkeTransform w]| ≤
      (20 / 17) * (u0 * w1 + u1 * w0 + u0 * w0) := by
  rw [planarDetForm_clarkeTransform, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt 3)⁻¹)]
  have h1 := abs_add_le (u 0 * w 1 - u 1 * w 0 + (u 1 * w 2 - u 2 * w 1)) (u 2 * w 0 - u 0 * w 2)
  have h2 := abs_add_le (u 0 * w 1 - u 1 * w 0) (u 1 * w 2 - u 2 * w 1)
  have h3 := abs_sub (u 0 * w 1) (u 1 * w 0); have h4 := abs_sub (u 1 * w 2) (u 2 * w 1)
  have h5 := abs_sub (u 2 * w 0) (u 0 * w 2); simp only [abs_mul] at h3 h4 h5
  have hu0' := le_trans (abs_nonneg _) hu0; have hu1' := le_trans (abs_nonneg _) hu1
  have hsum : |(u 0 * w 1 - u 1 * w 0) + (u 1 * w 2 - u 2 * w 1) + (u 2 * w 0 - u 0 * w 2)| ≤
      2 * (u0 * w1 + u1 * w0 + u0 * w0) := by
    linarith [mul_le_mul hu0 hw1 (abs_nonneg _) hu0', mul_le_mul hu1 hw0 (abs_nonneg _) hu1',
      mul_le_mul hu1 hw2 (abs_nonneg _) hu1', mul_le_mul hu2 hw1 (abs_nonneg _) hu0',
      mul_le_mul hu2 hw0 (abs_nonneg _) hu0', mul_le_mul hu0 hw2 (abs_nonneg _) hu0']
  linarith [mul_le_mul inv_sqrt_three_le_ten_div_seventeen hsum (abs_nonneg _) (by positivity)]
private lemma abs_lin_comb_trig_le {a b A B : ℝ} (θ : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * Real.cos θ + b * Real.sin θ| ≤ A + B := by
  have h1 := mul_le_mul ha (Real.abs_cos_le_one θ) (abs_nonneg _) (le_trans (abs_nonneg a) ha)
  have h2 := mul_le_mul hb (Real.abs_sin_le_one θ) (abs_nonneg _) (le_trans (abs_nonneg b) hb)
  have htri := abs_add_le (a * Real.cos θ) (b * Real.sin θ); rw [abs_mul, abs_mul] at htri; linarith
private lemma abs_mul_cos_le {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) : |c * Real.cos θ| ≤ c := by
  rw [abs_mul, abs_of_nonneg hc]; simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hc
private lemma abs_neg_mul_sin_le {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) : |-(c * Real.sin θ)| ≤ c := by
  rw [abs_neg, abs_mul, abs_of_nonneg hc]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hc
private lemma abs_sin_sub_sin_le_two (x y : ℝ) : |Real.sin x - Real.sin y| ≤ 2 :=
  abs_le.mpr ⟨by linarith [Real.neg_one_le_sin x, Real.sin_le_one y],
    by linarith [Real.sin_le_one x, Real.neg_one_le_sin y]⟩
private lemma abs_cos_sub_cos_le_two (x y : ℝ) : |Real.cos x - Real.cos y| ≤ 2 :=
  abs_le.mpr ⟨by linarith [Real.neg_one_le_cos x, Real.cos_le_one y],
    by linarith [Real.cos_le_one x, Real.neg_one_le_cos y]⟩
private lemma clarke_sin_cos_bracket (Va Vb Vc θa θb θc ω : ℝ) : planarDetForm
      ![clarkeTransform (!₂[Va * Real.sin θa, Vb * Real.sin θb, Vc * Real.sin θc]),
        clarkeTransform (!₂[ω * Va * Real.cos θa, ω * Vb * Real.cos θb, ω * Vc * Real.cos θc])] =
    ω * (Real.sqrt 3)⁻¹ * (Va * Vb * Real.sin (θa - θb) + Vb * Vc * Real.sin (θb - θc) +
      Vc * Va * Real.sin (θc - θa)) := by
  rw [planarDetForm_clarkeTransform, vec3_zero, vec3_one, vec3_two, vec3_zero, vec3_one, vec3_two,
    Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
private lemma norm_clarkeTransform_sq_eq (u : EuclideanSpace ℝ (Fin 3)) :
    ‖clarkeTransform u‖ ^ 2 = (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - (u 0 + u 1 + u 2) ^ 2 / 3 := by
  have h := norm_clarkeTransform_sq_add_zeroSeq_sq u
  rw [div_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq u, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h; linarith
private lemma hasDerivAt_const_add_sin (c₀ c₁ ω s : ℝ) :
    HasDerivAt (fun r ↦ c₀ + c₁ * Real.sin (ω * r)) (c₁ * ω * Real.cos (ω * s)) s :=
  ((((hasDerivAt_id' s).const_mul ω).sin.const_mul c₁).const_add c₀).congr_deriv (by ring)
private lemma hasDerivAt_amp_sin {V dV θ : ℝ → ℝ} {ddV ω₀ t : ℝ}
    (hV : ∀ s, HasDerivAt V (dV s) s) (hdV : HasDerivAt dV ddV t) (hθ : ∀ s, HasDerivAt θ ω₀ s) :
    (∀ s, HasDerivAt (fun r ↦ V r * Real.sin (θ r))
        (ω₀ * V s * Real.cos (θ s) + dV s * Real.sin (θ s)) s) ∧
      HasDerivAt (fun r ↦ ω₀ * V r * Real.cos (θ r) + dV r * Real.sin (θ r))
        (-(ω₀ ^ 2 * (V t * Real.sin (θ t))) +
          (2 * ω₀ * dV t * Real.cos (θ t) + ddV * Real.sin (θ t))) t :=
  ⟨fun s ↦ ((hV s).mul (hθ s).sin).congr_deriv (by ring),
    ((((hV t).const_mul ω₀).mul (hθ t).cos).add (hdV.mul (hθ t).sin)).congr_deriv (by ring)⟩
private lemma hasDerivAt_phase_sin {θ ω : ℝ → ℝ} {dω V t : ℝ}
    (hθ : ∀ s, HasDerivAt θ (ω s) s) (hω : HasDerivAt ω dω t) :
    (∀ s, HasDerivAt (fun r ↦ V * Real.sin (θ r)) (V * ω s * Real.cos (θ s)) s) ∧
      HasDerivAt (fun r ↦ V * ω r * Real.cos (θ r))
        (V * dω * Real.cos (θ t) - V * ω t ^ 2 * Real.sin (θ t)) t :=
  ⟨fun s ↦ ((hθ s).sin.const_mul V).congr_deriv (by ring),
    ((hω.const_mul V).mul (hθ t).cos).congr_deriv (by ring)⟩

end PrivateHelpers

section SynchronousPhaseModulationAndCaseE6

/-- **Synchronous phase-modulated three-phase Clarke bracket identities**: for constant amplitudes
$(V_{\mathrm{a}}, V_{\mathrm{b}}, V_{\mathrm{c}})$, phase shifts $(\zeta_{\mathrm{b}},
\zeta_{\mathrm{c}})$, and $C^2$ modulation $\varphi$ at $t$, $[v(t), \dot{v}(t)] = (\omega_0 +
\dot{\varphi}(t)) A$ and $[\dot{v}(t), \ddot{v}(t)] = (\omega_0 + \dot{\varphi}(t))^3 A$. -/
theorem planarDetForm_synchronous_clarkeThreePhaseWaveform (Va Vb Vc ζb ζc ω₀ : ℝ) {φ : ℝ → ℝ}
    {t : ℝ} (hφ : ContDiffAt ℝ 2 φ t) :
    planarDetForm
      ![clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) φ φ φ ζb ζc ω₀ t,
        deriv (clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) φ φ φ ζb ζc ω₀) t] =
      (ω₀ + deriv φ t) * stationaryThreePhaseArea Va Vb Vc ζb ζc ∧
    planarDetForm
      ![deriv (clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) φ φ φ ζb ζc ω₀) t,
        deriv (deriv (clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc)
          φ φ φ ζb ζc ω₀)) t] =
      (ω₀ + deriv φ t) ^ 3 * stationaryThreePhaseArea Va Vb Vc ζb ζc := by
  let c₁ : EuclideanSpace ℝ (Fin 3) := !₂[Va, Vb * Real.cos ζb, Vc * Real.cos ζc]
  let c₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, -(Vb * Real.sin ζb), Vc * Real.sin ζc]
  let w₁ := clarkeTransform c₁; let w₂ := clarkeTransform c₂
  let θ : ℝ → ℝ := fun s ↦ ω₀ * s + φ s; let ω : ℝ → ℝ := fun s ↦ ω₀ + deriv φ s
  have hv_eq : clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc) φ φ φ ζb ζc ω₀ =
      fun s ↦ Real.sin (θ s) • w₁ + Real.cos (θ s) • w₂ := funext fun s ↦ by
    rw [clarkeThreePhaseWaveform_apply, show threePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb)
      (fun _ ↦ Vc) φ φ φ ζb ζc ω₀ s = Real.sin (θ s) • c₁ + Real.cos (θ s) • c₂ from
        ext_fin_three (by simp [θ, c₁, c₂]; ring) (by simp [θ, c₁, c₂, Real.sin_sub]; ring)
          (by simp [θ, c₁, c₂, Real.sin_add]; ring), map_add, map_smul, map_smul]
  have hw_det : planarDetForm ![w₁, w₂] = -stationaryThreePhaseArea Va Vb Vc ζb ζc := by
    rw [planarDetForm_clarkeTransform, stationaryThreePhaseArea_def, Real.sin_add]
    dsimp only [c₁, c₂, vec3_zero, vec3_one, vec3_two]; ring
  have hdθ_ev : ∀ᶠ s in 𝓝 t, HasDerivAt θ (ω s) s :=
    (hφ.eventually (by simp)).mono fun s hs ↦ (((hasDerivAt_id' s).const_mul ω₀).add
      ((hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
        one_ne_zero).hasDerivAt).congr_deriv (by ring)
  have hdv_ev : deriv (fun s ↦ Real.sin (θ s) • w₁ + Real.cos (θ s) • w₂) =ᶠ[𝓝 t]
      fun s ↦ (ω s * Real.cos (θ s)) • w₁ + (-(ω s * Real.sin (θ s))) • w₂ :=
    hdθ_ev.mono fun _ hdθ ↦ (((hdθ.sin.congr_deriv (by ring)).smul_const w₁).add
      ((hdθ.cos.congr_deriv (by ring)).smul_const w₂)).deriv
  have hdω : HasDerivAt ω (deriv (deriv φ) t) t :=
    ((((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).const_add
      ω₀).congr_deriv (by ring)
  have hd2v_t : deriv (deriv (fun s ↦ Real.sin (θ s) • w₁ + Real.cos (θ s) • w₂)) t =
      (deriv (deriv φ) t * Real.cos (θ t) - ω t ^ 2 * Real.sin (θ t)) • w₁ +
        (-(deriv (deriv φ) t * Real.sin (θ t)) - ω t ^ 2 * Real.cos (θ t)) • w₂ :=
    (((((hdω.mul hdθ_ev.self_of_nhds.cos).congr_deriv (by ring)).smul_const w₁).add
      (((hdω.mul hdθ_ev.self_of_nhds.sin).neg.congr_deriv (by ring)).smul_const
        w₂)).congr_of_eventuallyEq hdv_ev).deriv
  rw [hv_eq, hdv_ev.self_of_nhds, hd2v_t]; refine ⟨?_, ?_⟩
  · rw [alternatingTwoForm_linear_comb, hw_det]
    linear_combination ω t * stationaryThreePhaseArea Va Vb Vc ζb ζc * Real.sin_sq_add_cos_sq (θ t)
  · rw [alternatingTwoForm_linear_comb, hw_det]
    linear_combination ω t ^ 3 * stationaryThreePhaseArea Va Vb Vc ζb ζc *
      Real.sin_sq_add_cos_sq (θ t)

/-- **Exact affine frequency tracking for synchronous phase-modulated three-phase waveforms**: when
$\varphi$ is $C^2$ at $t$, $\omega_0 + \dot{\varphi}(t) > 0$, and $A \neq 0$,
$\omega_a(v)(t) = \omega_0 + \dot{\varphi}(t)$. -/
theorem affineInstFreq_synchronous_clarkeThreePhaseWaveform {Va Vb Vc ζb ζc ω₀ : ℝ} {φ : ℝ → ℝ}
    {t : ℝ} (hφ : ContDiffAt ℝ 2 φ t) (hω : 0 < ω₀ + deriv φ t)
    (hA : stationaryThreePhaseArea Va Vb Vc ζb ζc ≠ 0) :
    affineInstFreq (clarkeThreePhaseWaveform (fun _ ↦ Va) (fun _ ↦ Vb) (fun _ ↦ Vc)
      φ φ φ ζb ζc ω₀) t = ω₀ + deriv φ t := by
  obtain ⟨hb1, hb2⟩ := planarDetForm_synchronous_clarkeThreePhaseWaveform Va Vb Vc ζb ζc ω₀ hφ
  rw [affineInstFreq_apply, hb2, hb1, show (ω₀ + deriv φ t) ^ 3 *
    stationaryThreePhaseArea Va Vb Vc ζb ζc / ((ω₀ + deriv φ t) *
      stationaryThreePhaseArea Va Vb Vc ζb ζc) = (ω₀ + deriv φ t) ^ 2 by field_simp [hω.ne', hA],
    Real.sqrt_sq hω.le]

private lemma hasDerivAt_caseE6Phase_eq (t : ℝ) :
    HasDerivAt caseE6Phase ((2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)) t := by
  rw [funext caseE6Phase_def]
  exact (((hasDerivAt_id' t).const_mul ((2 / 5) * Real.pi)).sin.const_mul Real.pi).congr_deriv
    (by ring)

/-- **Case E6 exact affine instantaneous frequency**:
$\omega_a(t) = \omega_0 + \frac{2}{5}\pi^2 \cos\bigl(\frac{2}{5}\pi t\bigr)$ for all $t$. -/
theorem affineInstFreq_clarkeCaseE6 (t : ℝ) : affineInstFreq clarkeCaseE6 t =
    gridOmega + (2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t) := by
  have hcd : ContDiff ℝ 2 caseE6Phase := by
    rw [funext caseE6Phase_def]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hdφ := (hasDerivAt_caseE6Phase_eq t).deriv
  have hω : 0 < gridOmega + deriv caseE6Phase t := by
    rw [hdφ, gridOmega_def]
    have h1 : -((2 / 5) * Real.pi ^ 2) ≤ (2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t) :=
      by nlinarith [sq_nonneg Real.pi, Real.neg_one_le_cos ((2 / 5) * Real.pi * t)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hA : stationaryThreePhaseArea 12 12 12 (2 * Real.pi / 3) (2 * Real.pi / 3) ≠ 0 := by
    rw [stationaryThreePhaseArea_def, sin_two_pi_div_three,
      show 2 * Real.pi / 3 + 2 * Real.pi / 3 = 4 * Real.pi / 3 by ring, sin_four_pi_div_three]
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hs3]; norm_num
  rw [clarkeCaseE6_def, affineInstFreq_synchronous_clarkeThreePhaseWaveform hcd.contDiffAt hω hA,
    hdφ]

/-- On Case E6, `affineInstFreq` and
`frenetInstFreq` coincide everywhere. -/
theorem affineInstFreq_clarkeCaseE6_eq_frenetInstFreq (t : ℝ) :
    affineInstFreq clarkeCaseE6 t = frenetInstFreq clarkeCaseE6 t := by
  rw [affineInstFreq_clarkeCaseE6, frenetInstFreq_clarkeCaseE6]

end SynchronousPhaseModulationAndCaseE6

section CaseE4DynamicsAndAccuracy

private noncomputable def caseE4Vel (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[gridOmega * caseE2Amp t * Real.cos (gridOmega * t) +
      (3 * Real.pi * Real.cos (Real.pi * t)) * Real.sin (gridOmega * t),
    gridOmega * caseE4AmpB t * Real.cos (gridOmega * t - 2 * Real.pi / 3) +
      (4 * Real.pi * Real.cos (2 * Real.pi * t)) * Real.sin (gridOmega * t - 2 * Real.pi / 3),
    gridOmega * caseE2Amp t * Real.cos (gridOmega * t + 2 * Real.pi / 3) +
      (3 * Real.pi * Real.cos (Real.pi * t)) * Real.sin (gridOmega * t + 2 * Real.pi / 3)]
private noncomputable def caseE4Rem (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * gridOmega * (3 * Real.pi * Real.cos (Real.pi * t)) * Real.cos (gridOmega * t) +
      (-(3 * Real.pi ^ 2 * Real.sin (Real.pi * t))) * Real.sin (gridOmega * t),
    2 * gridOmega * (4 * Real.pi * Real.cos (2 * Real.pi * t)) *
      Real.cos (gridOmega * t - 2 * Real.pi / 3) + (-(8 * Real.pi ^ 2 * Real.sin (2 * Real.pi * t)))
      * Real.sin (gridOmega * t - 2 * Real.pi / 3),
    2 * gridOmega * (3 * Real.pi * Real.cos (Real.pi * t)) *
      Real.cos (gridOmega * t + 2 * Real.pi / 3) + (-(3 * Real.pi ^ 2 * Real.sin (Real.pi * t))) *
      Real.sin (gridOmega * t + 2 * Real.pi / 3)]
private lemma caseE4AmpB_bounds (t : ℝ) : 6 ≤ caseE4AmpB t ∧ caseE4AmpB t ≤ 10 := by
  rw [caseE4AmpB_def]; exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * t)],
    by linarith [Real.sin_le_one (2 * Real.pi * t)]⟩
private lemma clarkeCaseE4_jets (t : ℝ) : deriv clarkeCaseE4 t = clarkeTransform (caseE4Vel t) ∧
    planarDetForm ![deriv clarkeCaseE4 t, deriv (deriv clarkeCaseE4) t] =
      gridOmega ^ 2 * planarDetForm ![clarkeCaseE4 t, deriv clarkeCaseE4 t] +
        planarDetForm ![clarkeTransform (caseE4Vel t), clarkeTransform (caseE4Rem t)] := by
  have hcomp : clarkeCaseE4 = clarkeTransform ∘ caseE4Waveform := funext fun s ↦ by
    rw [clarkeCaseE4_def, clarkeThreePhaseWaveform_apply, Function.comp_apply, ← caseE4Waveform_def]
  have hdA : ∀ s, HasDerivAt caseE2Amp (3 * Real.pi * Real.cos (Real.pi * s)) s := fun s ↦ by
    rw [funext caseE2Amp_def]; exact hasDerivAt_const_add_sin 12 3 Real.pi s
  have hdB : ∀ s, HasDerivAt caseE4AmpB (4 * Real.pi * Real.cos (2 * Real.pi * s)) s := fun s ↦ by
    rw [funext caseE4AmpB_def]
    exact (hasDerivAt_const_add_sin 8 2 (2 * Real.pi) s).congr_deriv (by ring)
  have hddA : HasDerivAt (fun s ↦ 3 * Real.pi * Real.cos (Real.pi * s))
      (-(3 * Real.pi ^ 2 * Real.sin (Real.pi * t))) t :=
    (((hasDerivAt_id' t).const_mul Real.pi).cos.const_mul (3 * Real.pi)).congr_deriv (by ring)
  have hddB : HasDerivAt (fun s ↦ 4 * Real.pi * Real.cos (2 * Real.pi * s))
      (-(8 * Real.pi ^ 2 * Real.sin (2 * Real.pi * t))) t :=
    (((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos.const_mul (4 * Real.pi)).congr_deriv (by ring)
  obtain ⟨hc0_1, hc0_2⟩ := hasDerivAt_amp_sin (θ := fun s ↦ gridOmega * s) hdA hddA fun s ↦
    ((hasDerivAt_id' s).const_mul gridOmega).congr_deriv (mul_one gridOmega)
  obtain ⟨hc1_1, hc1_2⟩ := hasDerivAt_amp_sin (θ := fun s ↦ gridOmega * s - 2 * Real.pi / 3) hdB
    hddB fun s ↦ (((hasDerivAt_id' s).const_mul gridOmega).sub_const _).congr_deriv
      (mul_one gridOmega)
  obtain ⟨hc2_1, hc2_2⟩ := hasDerivAt_amp_sin (θ := fun s ↦ gridOmega * s + 2 * Real.pi / 3) hdA
    hddA fun s ↦ (((hasDerivAt_id' s).const_mul gridOmega).add_const _).congr_deriv
      (mul_one gridOmega)
  have hdu : ∀ s, HasDerivAt caseE4Waveform (caseE4Vel s) s := fun s ↦ by
    rw [show caseE4Waveform = fun r ↦ !₂[caseE2Amp r * Real.sin (gridOmega * r),
      caseE4AmpB r * Real.sin (gridOmega * r - 2 * Real.pi / 3),
      caseE2Amp r * Real.sin (gridOmega * r + 2 * Real.pi / 3)] from funext fun r ↦ by
        rw [caseE4Waveform_def]; exact ext_fin_three (by simp) (by simp) (by simp)]
    exact hasDerivAt_vec3 (hc0_1 s) (hc1_1 s) (hc2_1 s)
  have hd2u : HasDerivAt caseE4Vel
      ((0 : ℝ) • caseE4Vel t - gridOmega ^ 2 • caseE4Waveform t + caseE4Rem t) t :=
    (hasDerivAt_vec3 hc0_2 hc1_2 hc2_2).congr_deriv (by
      rw [caseE4Waveform_def]
      exact ext_fin_three (by simp [caseE4Rem]) (by simp [caseE4Rem]) (by simp [caseE4Rem]))
  obtain ⟨hd1, hd2⟩ := clarkeTransform_comp_jets hdu hd2u
  rw [hcomp, Function.comp_apply, hd1, hd2, map_add, map_sub, map_smul, map_smul,
    planarDetForm_jet_decomp]; exact ⟨rfl, rfl⟩
private lemma clarkeCaseE4_first_bracket_decomp (t : ℝ) :
    (∃ env : ℝ, planarDetForm ![clarkeCaseE4 t, deriv clarkeCaseE4 t] =
      gridOmega * ((1 / 2) * caseE2Amp t ^ 2 + caseE2Amp t * caseE4AmpB t) + env ∧
      |env| ≤ 180 * Real.pi) ∧
    9270 * Real.pi ≤ planarDetForm ![clarkeCaseE4 t, deriv clarkeCaseE4 t] := by
  let A := caseE2Amp t; let B := caseE4AmpB t; let θ := gridOmega * t
  let dA := 3 * Real.pi * Real.cos (Real.pi * t); let dB := 4 * Real.pi * Real.cos (2 * Real.pi * t)
  let u_main : EuclideanSpace ℝ (Fin 3) := !₂[gridOmega * A * Real.cos θ,
    gridOmega * B * Real.cos (θ - 2 * Real.pi / 3), gridOmega * A * Real.cos (θ + 2 * Real.pi / 3)]
  let u_env : EuclideanSpace ℝ (Fin 3) :=
    !₂[dA * Real.sin θ, dB * Real.sin (θ - 2 * Real.pi / 3), dA * Real.sin (θ + 2 * Real.pi / 3)]
  have hut : caseE4Waveform t = !₂[A * Real.sin θ, B * Real.sin (θ - 2 * Real.pi / 3),
      A * Real.sin (θ + 2 * Real.pi / 3)] := by
    rw [caseE4Waveform_def]; exact ext_fin_three (by simp; rfl) (by simp; rfl) (by simp; rfl)
  have hA_bds := caseE2Amp_bounds t; have hB_bds := caseE4AmpB_bounds t
  have hdecomp : planarDetForm ![clarkeCaseE4 t, deriv clarkeCaseE4 t] = gridOmega *
      ((1 / 2) * A ^ 2 + A * B) + planarDetForm ![clarkeTransform (caseE4Waveform t),
        clarkeTransform u_env] := by
    have hvel : caseE4Vel t = u_main + u_env := ext_fin_three
      (by simp [caseE4Vel, u_main, u_env]; rfl) (by simp [caseE4Vel, u_main, u_env]; rfl)
      (by simp [caseE4Vel, u_main, u_env]; rfl)
    have hmain : planarDetForm ![clarkeTransform (caseE4Waveform t), clarkeTransform u_main] =
        gridOmega * ((1 / 2) * A ^ 2 + A * B) := by
      rw [hut, clarke_sin_cos_bracket, show θ - (θ - 2 * Real.pi / 3) = 2 * Real.pi / 3 by ring,
        show θ - 2 * Real.pi / 3 - (θ + 2 * Real.pi / 3) = -(4 * Real.pi / 3) by ring,
        Real.sin_neg, show θ + 2 * Real.pi / 3 - θ = 2 * Real.pi / 3 by ring,
        sin_two_pi_div_three, sin_four_pi_div_three]
      have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp [hs3]; ring
    rw [(clarkeCaseE4_jets t).1, clarkeCaseE4_def, clarkeThreePhaseWaveform_apply,
      ← caseE4Waveform_def, hvel, map_add, planarDetForm_add_right, hmain]
  have henv_le : |planarDetForm ![clarkeTransform (caseE4Waveform t), clarkeTransform u_env]| ≤
      180 * Real.pi := by
    have hdA_abs : |dA| ≤ 3 * Real.pi := abs_mul_cos_le (by positivity) _
    have hdB_abs : |dB| ≤ 4 * Real.pi := abs_mul_cos_le (by positivity) _
    have hAdB_abs : |A * dB - B * dA| ≤ 90 * Real.pi := by
      rw [abs_le] at hdA_abs hdB_abs ⊢; exact ⟨by nlinarith, by nlinarith⟩
    rw [show planarDetForm ![clarkeTransform (caseE4Waveform t), clarkeTransform u_env] =
      (Real.sqrt 3)⁻¹ * ((A * dB - B * dA) * Real.sin (θ - 2 * Real.pi / 3) *
        (Real.sin θ - Real.sin (θ + 2 * Real.pi / 3))) by
          rw [hut, planarDetForm_clarkeTransform]
          dsimp only [u_env, vec3_zero, vec3_one, vec3_two]; ring]
    linarith [abs_inv_sqrt_three_mul_three_le hAdB_abs (Real.abs_sin_le_one (θ - 2 * Real.pi / 3))
      (abs_sin_sub_sin_le_two θ (θ + 2 * Real.pi / 3))]
  refine ⟨⟨_, hdecomp, henv_le⟩, ?_⟩; rw [hdecomp, gridOmega_def]
  have hAB : (189 / 2 : ℝ) ≤ (1 / 2) * A ^ 2 + A * B := by nlinarith
  nlinarith [(abs_le.mp henv_le).1, Real.pi_pos]

/-- **Case E4 does not have constant Clarke area-rate bracket**. -/
theorem planarDetForm_clarkeCaseE4_not_const :
    planarDetForm ![clarkeCaseE4 (1 / 2), deriv clarkeCaseE4 (1 / 2)] ≠
      planarDetForm ![clarkeCaseE4 (3 / 2), deriv clarkeCaseE4 (3 / 2)] := by
  obtain ⟨⟨env1, hb1, henv1⟩, -⟩ := clarkeCaseE4_first_bracket_decomp (1 / 2)
  obtain ⟨⟨env2, hb2, henv2⟩, -⟩ := clarkeCaseE4_first_bracket_decomp (3 / 2)
  have hA1 : caseE2Amp (1 / 2) = 15 := by
    rw [caseE2Amp_def, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  have hB1 : caseE4AmpB (1 / 2) = 8 := by
    rw [caseE4AmpB_def, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]; norm_num
  have hA2 : caseE2Amp (3 / 2) = 9 := by
    rw [caseE2Amp_def, show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]; norm_num
  have hB2 : caseE4AmpB (3 / 2) = 8 := by
    rw [caseE4AmpB_def, show 2 * Real.pi * (3 / 2) = Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi]; norm_num
  rw [hb1, hb2, hA1, hB1, hA2, hB2, gridOmega_def]; intro heq
  linarith [(abs_le.mp henv1).1, (abs_le.mp henv2).2, Real.pi_pos]

/-- **At $t = 0$, the Case E4 affine instantaneous frequency is strictly below $\omega_0$**. -/
theorem affineInstFreq_clarkeCaseE4_zero_lt_gridOmega :
    affineInstFreq clarkeCaseE4 0 < gridOmega := by
  have hb2 := (clarkeCaseE4_jets 0).2
  have hrem_eq : planarDetForm ![clarkeTransform (caseE4Vel 0), clarkeTransform (caseE4Rem 0)] =
      (Real.sqrt 3)⁻¹ * (Real.pi ^ 3 * (-360000 + 3300 * Real.sqrt 3)) := by
    rw [planarDetForm_clarkeTransform]; dsimp only [caseE4Vel, caseE4Rem, vec3_zero, vec3_one,
      vec3_two]; rw [caseE2Amp_def, caseE4AmpB_def, gridOmega_def]
    simp only [mul_zero, zero_sub, zero_add, Real.sin_zero, Real.cos_zero, Real.cos_neg,
      Real.sin_neg, cos_two_pi_div_three, sin_two_pi_div_three]; ring
  have hs3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < (Real.sqrt 3)⁻¹)
    (mul_neg_of_pos_of_neg (by positivity : 0 < Real.pi ^ 3)
      (by linarith : -360000 + 3300 * Real.sqrt 3 < 0))
  rw [affineInstFreq_apply, Real.sqrt_lt' gridOmega_pos,
    div_lt_iff₀ (planarDetForm_clarkeCaseE4_pos 0)]; linarith

/-- At $t = 0$, the Case E4 affine instantaneous frequency is not equal to `gridOmega`. -/
theorem affineInstFreq_clarkeCaseE4_zero_ne_gridOmega :
    affineInstFreq clarkeCaseE4 0 ≠ gridOmega := affineInstFreq_clarkeCaseE4_zero_lt_gridOmega.ne

/-- **Case E4 affine instantaneous frequency is non-constant across time**. -/
theorem affineInstFreq_clarkeCaseE4_not_const :
    ∃ t₁ t₂ : ℝ, affineInstFreq clarkeCaseE4 t₁ ≠ affineInstFreq clarkeCaseE4 t₂ := by
  refine ⟨0, 1 / 2, ?_⟩; suffices hgt : gridOmega < affineInstFreq clarkeCaseE4 (1 / 2) from
    (affineInstFreq_clarkeCaseE4_zero_lt_gridOmega.trans hgt).ne
  have hb2 := (clarkeCaseE4_jets (1 / 2)).2
  have hθ0 : gridOmega * (1 / 2) = 0 + (25 : ℕ) * (2 * Real.pi) := by
    rw [gridOmega_def]; push_cast; ring
  have hθ1 : gridOmega * (1 / 2) - 2 * Real.pi / 3 =
      -(2 * Real.pi / 3) + (25 : ℕ) * (2 * Real.pi) := by rw [gridOmega_def]; push_cast; ring
  have hθ2 : gridOmega * (1 / 2) + 2 * Real.pi / 3 =
      2 * Real.pi / 3 + (25 : ℕ) * (2 * Real.pi) := by rw [gridOmega_def]; push_cast; ring
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hrem_eq : planarDetForm
      ![clarkeTransform (caseE4Vel (1 / 2)), clarkeTransform (caseE4Rem (1 / 2))] =
      (Real.sqrt 3)⁻¹ * (Real.pi ^ 3 * (899991 + 2850 * Real.sqrt 3)) := by
    rw [planarDetForm_clarkeTransform]; dsimp only [caseE4Vel, caseE4Rem, vec3_zero, vec3_one,
      vec3_two]; rw [caseE2Amp_def, caseE4AmpB_def, hθ1, hθ2, hθ0,
      show Real.pi * (1 / 2) = Real.pi / 2 by ring, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp only [Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_zero,
      Real.cos_zero, Real.sin_neg, Real.cos_neg, sin_two_pi_div_three, cos_two_pi_div_three,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi]
    rw [gridOmega_def]; linear_combination -((Real.sqrt 3)⁻¹ * 3 * Real.pi ^ 3) * hs3_sq
  have hpos : 0 < (Real.sqrt 3)⁻¹ * (Real.pi ^ 3 * (899991 + 2850 * Real.sqrt 3)) := by positivity
  rw [affineInstFreq_apply, Real.lt_sqrt gridOmega_pos.le,
    lt_div_iff₀ (planarDetForm_clarkeCaseE4_pos (1 / 2))]; linarith

/-- **Uniform global per-unit accuracy of $\omega_a$ on Case E4**. -/
theorem abs_affineInstFreq_clarkeCaseE4_pu_sub_one_le (t : ℝ) :
    |affineInstFreq clarkeCaseE4 t / gridOmega - 1| ≤ 1 / 50 := by
  have hD_lo := (clarkeCaseE4_first_bracket_decomp t).2
  have hD_pos := planarDetForm_clarkeCaseE4_pos t; have hb2 := (clarkeCaseE4_jets t).2
  have hA_bds := caseE2Amp_bounds t; have hB_bds := caseE4AmpB_bounds t
  have hGA : |gridOmega * caseE2Amp t| ≤ 1500 * Real.pi := by
    rw [gridOmega_def, abs_of_pos (by nlinarith [Real.pi_pos])]; nlinarith [Real.pi_pos]
  have hGB : |gridOmega * caseE4AmpB t| ≤ 1000 * Real.pi := by
    rw [gridOmega_def, abs_of_pos (by nlinarith [Real.pi_pos])]; nlinarith [Real.pi_pos]
  have h2GA : |2 * gridOmega * (3 * Real.pi * Real.cos (Real.pi * t))| ≤ 600 * Real.pi ^ 2 := by
    rw [gridOmega_def, show 2 * (100 * Real.pi) * (3 * Real.pi * Real.cos (Real.pi * t)) =
      (600 * Real.pi ^ 2) * Real.cos (Real.pi * t) by ring]; exact abs_mul_cos_le (by positivity) _
  have h2GB : |2 * gridOmega * (4 * Real.pi * Real.cos (2 * Real.pi * t))| ≤ 800 * Real.pi ^ 2 := by
    rw [gridOmega_def, show 2 * (100 * Real.pi) * (4 * Real.pi * Real.cos (2 * Real.pi * t)) =
      (800 * Real.pi ^ 2) * Real.cos (2 * Real.pi * t) by ring]
    exact abs_mul_cos_le (by positivity) _
  have hyA : ∀ θ, |gridOmega * caseE2Amp t * Real.cos θ +
      (3 * Real.pi * Real.cos (Real.pi * t)) * Real.sin θ| ≤ 1503 * Real.pi := fun θ ↦ by
    linarith [abs_lin_comb_trig_le θ hGA
      (abs_mul_cos_le (c := 3 * Real.pi) (by positivity) (Real.pi * t))]
  have hwA : ∀ θ, |2 * gridOmega * (3 * Real.pi * Real.cos (Real.pi * t)) * Real.cos θ +
      (-(3 * Real.pi ^ 2 * Real.sin (Real.pi * t))) * Real.sin θ| ≤ 603 * Real.pi ^ 2 := fun θ ↦ by
    linarith [abs_lin_comb_trig_le θ h2GA
      (abs_neg_mul_sin_le (c := 3 * Real.pi ^ 2) (by positivity) (Real.pi * t))]
  have hy1 : |caseE4Vel t 1| ≤ 1004 * Real.pi := by
    dsimp only [caseE4Vel, vec3_one]; linarith [abs_lin_comb_trig_le
      (gridOmega * t - 2 * Real.pi / 3) hGB
      (abs_mul_cos_le (c := 4 * Real.pi) (by positivity) (2 * Real.pi * t))]
  have hw1 : |caseE4Rem t 1| ≤ 808 * Real.pi ^ 2 := by
    dsimp only [caseE4Rem, vec3_one]; linarith [abs_lin_comb_trig_le
      (gridOmega * t - 2 * Real.pi / 3) h2GB
      (abs_neg_mul_sin_le (c := 8 * Real.pi ^ 2) (by positivity) (2 * Real.pi * t))]
  have hpi3 : 0 < Real.pi ^ 3 := by positivity
  have hrem_le : |planarDetForm ![clarkeTransform (caseE4Vel t), clarkeTransform (caseE4Rem t)]| ≤
      3207230 * Real.pi ^ 3 := by
    have hcl := abs_planarDetForm_clarkeTransform_le_symm (hyA (gridOmega * t)) hy1
      (hyA (gridOmega * t + 2 * Real.pi / 3)) (hwA (gridOmega * t)) hw1
      (hwA (gridOmega * t + 2 * Real.pi / 3)); ring_nf at hcl; linarith
  have hden_lo : 92700000 * Real.pi ^ 3 ≤
      gridOmega ^ 2 * planarDetForm ![clarkeCaseE4 t, deriv clarkeCaseE4 t] := by
    rw [gridOmega_def]; linarith [mul_le_mul_of_nonneg_left hD_lo (sq_nonneg (100 * Real.pi)),
      show (100 * Real.pi) ^ 2 * (9270 * Real.pi) = 92700000 * Real.pi ^ 3 by ring]
  have hden_pos := mul_pos (sq_pos_of_pos gridOmega_pos) hD_pos
  have hr_nonneg : 0 ≤ planarDetForm ![deriv clarkeCaseE4 t, deriv (deriv clarkeCaseE4) t] /
      planarDetForm ![clarkeCaseE4 t, deriv clarkeCaseE4 t] :=
    div_nonneg (by rw [hb2]; linarith [(abs_le.mp hrem_le).1]) hD_pos.le
  have hpu_sq : (affineInstFreq clarkeCaseE4 t / gridOmega) ^ 2 =
      1 + planarDetForm ![clarkeTransform (caseE4Vel t), clarkeTransform (caseE4Rem t)] /
        (gridOmega ^ 2 * planarDetForm ![clarkeCaseE4 t, deriv clarkeCaseE4 t]) := by
    rw [div_pow, affineInstFreq_sq hr_nonneg, hb2]; field_simp [gridOmega_pos.ne', hD_pos.ne']
  have herr_abs : |planarDetForm ![clarkeTransform (caseE4Vel t), clarkeTransform (caseE4Rem t)] /
      (gridOmega ^ 2 * planarDetForm ![clarkeCaseE4 t, deriv clarkeCaseE4 t])| ≤ 99 / 2500 := by
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]; linarith
  set u := affineInstFreq clarkeCaseE4 t / gridOmega
  have hu_nn : 0 ≤ u := div_nonneg (affineInstFreq_nonneg _ _) gridOmega_pos.le
  rw [abs_le]
  exact ⟨by nlinarith [(abs_le.mp herr_abs).1], by nlinarith [(abs_le.mp herr_abs).2]⟩

end CaseE4DynamicsAndAccuracy

section CaseE7TrackingAndFrenetOvershoot

private noncomputable def caseE7Omega (t : ℝ) : ℝ :=
  gridOmega + (2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)
private noncomputable def caseE7Vel (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[12 * caseE7Omega t * Real.cos (gridOmega * t + caseE6Phase t),
    12 * caseE7Omega t * Real.cos (gridOmega * t + caseE6Phase t - 2 * Real.pi / 3),
    12 * (gridOmega + (11 / 25) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)) *
      Real.cos (gridOmega * t + caseE7PhaseC t + 2 * Real.pi / 3)]
private lemma hasDerivAt_caseE7PhaseC_eq (t : ℝ) :
    HasDerivAt caseE7PhaseC ((11 / 25) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)) t := by
  rw [funext caseE7PhaseC_def]; exact (((hasDerivAt_id' t).const_mul
    ((2 / 5) * Real.pi)).sin.const_mul ((11 / 10) * Real.pi)).congr_deriv (by ring)
private lemma caseE7Omega_bounds (t : ℝ) :
    98 * Real.pi ≤ caseE7Omega t ∧ caseE7Omega t ≤ 102 * Real.pi := by
  dsimp only [caseE7Omega]; rw [gridOmega_def]
  have hlo : -(Real.pi ^ 2) ≤ Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t) := by
    nlinarith [sq_nonneg Real.pi, Real.neg_one_le_cos ((2 / 5) * Real.pi * t)]
  have hhi : Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t) ≤ Real.pi ^ 2 := by
    nlinarith [sq_nonneg Real.pi, Real.cos_le_one ((2 / 5) * Real.pi * t)]
  exact ⟨by nlinarith [Real.pi_pos, Real.pi_lt_four], by nlinarith [Real.pi_pos, Real.pi_lt_four]⟩
private lemma clarkeCaseE7_jets (t : ℝ) : deriv clarkeCaseE7 t = clarkeTransform (caseE7Vel t) ∧
    ∃ ρ : ℝ, |ρ| ≤ 397 * Real.pi ^ 2 ∧
      planarDetForm ![deriv clarkeCaseE7 t, deriv (deriv clarkeCaseE7) t] =
        caseE7Omega t ^ 2 * planarDetForm ![clarkeCaseE7 t, deriv clarkeCaseE7 t] +
          planarDetForm ![clarkeTransform (caseE7Vel t),
            clarkeTransform (!₂[0, 0, ρ] : EuclideanSpace ℝ (Fin 3))] := by
  let ωi := caseE7Omega t; let dωi := -((4 / 25) * Real.pi ^ 3 * Real.sin ((2 / 5) * Real.pi * t))
  let dδ := (1 / 25) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)
  let ddδ := -((2 / 125) * Real.pi ^ 3 * Real.sin ((2 / 5) * Real.pi * t))
  let θc := gridOmega * t + caseE7PhaseC t + 2 * Real.pi / 3
  let ρ := 12 * ((ddδ - (dωi / ωi) * dδ) * Real.cos θc + (-(2 * ωi * dδ + dδ ^ 2)) * Real.sin θc)
  have hcomp : clarkeCaseE7 = clarkeTransform ∘ caseE7Waveform := funext fun s ↦ by
    rw [clarkeCaseE7_def, clarkeThreePhaseWaveform_apply, Function.comp_apply, ← caseE7Waveform_def]
  have hdωa : HasDerivAt caseE7Omega dωi t := ((((hasDerivAt_id' t).const_mul
    ((2 / 5) * Real.pi)).cos.const_mul ((2 / 5) * Real.pi ^ 2)).const_add gridOmega).congr_deriv
      (by dsimp only [dωi]; ring)
  have hdωc : HasDerivAt (fun s ↦ gridOmega + (11 / 25) * Real.pi ^ 2 *
      Real.cos ((2 / 5) * Real.pi * s)) (dωi + ddδ) t :=
    ((((hasDerivAt_id' t).const_mul ((2 / 5) * Real.pi)).cos.const_mul
      ((11 / 25) * Real.pi ^ 2)).const_add gridOmega).congr_deriv (by dsimp only [dωi, ddδ]; ring)
  obtain ⟨hc0_1, hc0_2⟩ := hasDerivAt_phase_sin (θ := fun s ↦ gridOmega * s + caseE6Phase s)
    (V := 12) (fun s ↦ (((hasDerivAt_id' s).const_mul gridOmega).add
      (hasDerivAt_caseE6Phase_eq s)).congr_deriv (by dsimp only [caseE7Omega]; ring)) hdωa
  obtain ⟨hc1_1, hc1_2⟩ := hasDerivAt_phase_sin
    (θ := fun s ↦ gridOmega * s + caseE6Phase s - 2 * Real.pi / 3) (V := 12) (fun s ↦
      ((((hasDerivAt_id' s).const_mul gridOmega).add (hasDerivAt_caseE6Phase_eq s)).sub_const
        (2 * Real.pi / 3)).congr_deriv (by dsimp only [caseE7Omega]; ring)) hdωa
  obtain ⟨hc2_1, hc2_2⟩ := hasDerivAt_phase_sin
    (θ := fun s ↦ gridOmega * s + caseE7PhaseC s + 2 * Real.pi / 3) (V := 12) (fun s ↦
      ((((hasDerivAt_id' s).const_mul gridOmega).add (hasDerivAt_caseE7PhaseC_eq s)).add_const
        (2 * Real.pi / 3)).congr_deriv (by ring)) hdωc
  have hdu : ∀ s, HasDerivAt caseE7Waveform (caseE7Vel s) s := fun s ↦ by
    rw [show caseE7Waveform = fun r ↦ !₂[12 * Real.sin (gridOmega * r + caseE6Phase r),
      12 * Real.sin (gridOmega * r + caseE6Phase r - 2 * Real.pi / 3),
      12 * Real.sin (gridOmega * r + caseE7PhaseC r + 2 * Real.pi / 3)] from funext fun r ↦ by
        rw [caseE7Waveform_def]; exact ext_fin_three (by simp) (by simp) (by simp)]
    exact hasDerivAt_vec3 (hc0_1 s) (hc1_1 s) (hc2_1 s)
  obtain ⟨hω_lo, hω_hi⟩ := caseE7Omega_bounds t; have hω_pos : 0 < caseE7Omega t := by
    linarith [Real.pi_pos]
  have hd2u : HasDerivAt caseE7Vel
      ((dωi / ωi) • caseE7Vel t - ωi ^ 2 • caseE7Waveform t + !₂[0, 0, ρ]) t := by
    refine (hasDerivAt_vec3 hc0_2 hc1_2 hc2_2).congr_deriv ?_
    rw [caseE7Waveform_def]; have hω_ne : caseE7Omega t ≠ 0 := hω_pos.ne'
    have hsum_ω : gridOmega + (11 / 25) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t) =
        caseE7Omega t + dδ := by dsimp only [caseE7Omega, dδ]; ring
    refine ext_fin_three ?_ ?_ ?_
    · rw [vec3_zero, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, threePhaseWaveform_apply_zero, vec3_zero]
      dsimp only [caseE7Vel, vec3_zero, ωi]; field_simp [hω_ne]; ring
    · rw [vec3_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, threePhaseWaveform_apply_one, vec3_one]
      dsimp only [caseE7Vel, vec3_one, ωi]; field_simp [hω_ne]; ring
    · rw [vec3_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, threePhaseWaveform_apply_two, vec3_two]
      dsimp only [caseE7Vel, vec3_two, θc, ρ, ωi]; rw [hsum_ω]; field_simp [hω_ne]; ring
  obtain ⟨hd1, hd2⟩ := clarkeTransform_comp_jets hdu hd2u; refine ⟨by rw [hcomp, hd1], ρ, ?_, ?_⟩
  · have hpi2 : Real.pi ^ 2 ≤ 4 * Real.pi := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hpi3 : Real.pi ^ 3 ≤ 4 * Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi, Real.pi_lt_four]
    have hdδ_abs : |dδ| ≤ 4 / 25 * Real.pi := (abs_mul_cos_le (by positivity) _).trans (by linarith)
    have hddδ_abs : |ddδ| ≤ (8 / 125) * Real.pi ^ 2 :=
      (abs_neg_mul_sin_le (by positivity) _).trans (by linarith)
    have hdω_div : |dωi / ωi| ≤ (1 / 100) * Real.pi := by
      rw [abs_div, abs_of_pos hω_pos, div_le_iff₀ hω_pos]
      have hs : |dωi| ≤ (4 / 25) * Real.pi ^ 3 := abs_neg_mul_sin_le (by positivity) _
      nlinarith [Real.pi_pos, sq_nonneg Real.pi]
    have h1 : |ddδ - (dωi / ωi) * dδ| ≤ (41 / 625) * Real.pi ^ 2 := by
      have hp1 : |(dωi / ωi) * dδ| ≤ (1 / 625) * Real.pi ^ 2 := by
        rw [abs_mul]; nlinarith [mul_le_mul hdω_div hdδ_abs (abs_nonneg _) (by positivity),
          sq_nonneg Real.pi]
      linarith [abs_sub ddδ ((dωi / ωi) * dδ)]
    have h2 : |-(2 * ωi * dδ + dδ ^ 2)| ≤ 33 * Real.pi ^ 2 := by
      have hdδ2 : dδ ^ 2 ≤ (16 / 625) * Real.pi ^ 2 := by
        rw [← sq_abs dδ]
        nlinarith [mul_le_mul hdδ_abs hdδ_abs (abs_nonneg _) (by positivity), sq_nonneg Real.pi]
      have h2ωdδ : |2 * ωi * dδ| ≤ (816 / 25) * Real.pi ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ωi)]; nlinarith [mul_le_mul
          (by linarith : 2 * ωi ≤ 204 * Real.pi) hdδ_abs (abs_nonneg _) (by positivity),
          sq_nonneg Real.pi]
      have htri := abs_add_le (2 * ωi * dδ) (dδ ^ 2)
      rw [abs_of_nonneg (sq_nonneg dδ)] at htri; rw [abs_neg]; linarith [sq_nonneg Real.pi]
    dsimp only [ρ]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 12)]
    linarith [abs_lin_comb_trig_le θc h1 h2, sq_nonneg Real.pi]
  · rw [hcomp, Function.comp_apply, hd1, hd2, map_add, map_sub, map_smul, map_smul,
      planarDetForm_jet_decomp]
private lemma clarkeCaseE7_first_bracket_decomp (t : ℝ) :
    planarDetForm ![clarkeCaseE7 t, deriv clarkeCaseE7 t] = 144 * caseE7Omega t *
        (1 / 2 + Real.cos ((1 / 10) * Real.pi * Real.sin ((2 / 5) * Real.pi * t))) +
      (Real.sqrt 3)⁻¹ * (144 * ((1 / 25) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)) *
        Real.cos (gridOmega * t + caseE7PhaseC t + 2 * Real.pi / 3) *
        (Real.sin (gridOmega * t + caseE6Phase t - 2 * Real.pi / 3) -
          Real.sin (gridOmega * t + caseE6Phase t))) ∧
    7000 * Real.pi ≤ planarDetForm ![clarkeCaseE7 t, deriv clarkeCaseE7 t] := by
  let δ := (1 / 10) * Real.pi * Real.sin ((2 / 5) * Real.pi * t)
  let dδ := (1 / 25) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t)
  let θa := gridOmega * t + caseE6Phase t; let θb := gridOmega * t + caseE6Phase t - 2 * Real.pi / 3
  let θc := gridOmega * t + caseE7PhaseC t + 2 * Real.pi / 3
  let u_main : EuclideanSpace ℝ (Fin 3) := !₂[caseE7Omega t * 12 * Real.cos θa,
    caseE7Omega t * 12 * Real.cos θb, caseE7Omega t * 12 * Real.cos θc]
  let u_env : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 12 * dδ * Real.cos θc]
  have hvel : caseE7Vel t = u_main + u_env := ext_fin_three
    (by rw [PiLp.add_apply]; dsimp only [caseE7Vel, u_main, u_env, vec3_zero, θa]; ring)
    (by rw [PiLp.add_apply]; dsimp only [caseE7Vel, u_main, u_env, vec3_one, θb]; ring)
    (by rw [PiLp.add_apply]
        dsimp only [caseE7Vel, caseE7Omega, u_main, u_env, vec3_two, dδ, θc]; ring)
  have hut : caseE7Waveform t = !₂[12 * Real.sin θa, 12 * Real.sin θb, 12 * Real.sin θc] := by
    rw [caseE7Waveform_def]; exact ext_fin_three (by simp; rfl) (by simp; rfl) (by simp; rfl)
  have hbr : planarDetForm ![clarkeCaseE7 t, deriv clarkeCaseE7 t] =
      144 * caseE7Omega t * (1 / 2 + Real.cos δ) +
        (Real.sqrt 3)⁻¹ * (144 * dδ * Real.cos θc * (Real.sin θb - Real.sin θa)) := by
    have hd1 : θa - θb = 2 * Real.pi / 3 := by dsimp only [θa, θb]; ring
    have hd2 : θb - θc = (2 * Real.pi / 3 - δ) - 2 * Real.pi := by
      dsimp only [θb, θc, δ]; rw [caseE6Phase_def, caseE7PhaseC_def]; ring
    have hd3 : θc - θa = 2 * Real.pi / 3 + δ := by
      dsimp only [θc, θa, δ]; rw [caseE6Phase_def, caseE7PhaseC_def]; ring
    have hmain : planarDetForm ![clarkeTransform (caseE7Waveform t), clarkeTransform u_main] =
        144 * caseE7Omega t * (1 / 2 + Real.cos δ) := by
      rw [hut, clarke_sin_cos_bracket, hd1, hd2, Real.sin_sub_two_pi, hd3, Real.sin_sub,
        Real.sin_add, sin_two_pi_div_three]
      have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp [hs3]; ring
    have henv : planarDetForm ![clarkeTransform (caseE7Waveform t), clarkeTransform u_env] =
        (Real.sqrt 3)⁻¹ * (144 * dδ * Real.cos θc * (Real.sin θb - Real.sin θa)) := by
      rw [planarDetForm_clarkeTransform_zero_zero, hut]; dsimp only [vec3_zero, vec3_one]; ring
    rw [(clarkeCaseE7_jets t).1, clarkeCaseE7_def, clarkeThreePhaseWaveform_apply,
      ← caseE7Waveform_def, hvel, map_add, planarDetForm_add_right, hmain, henv]
  refine ⟨hbr, ?_⟩; have hcos_δ : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc
    ⟨by dsimp only [δ]; nlinarith [Real.neg_one_le_sin ((2 / 5) * Real.pi * t), Real.pi_pos],
      by dsimp only [δ]; nlinarith [Real.sin_le_one ((2 / 5) * Real.pi * t), Real.pi_pos]⟩
  have hpi2 : Real.pi ^ 2 ≤ 4 * Real.pi := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hdδ_abs : |dδ| ≤ 4 / 25 * Real.pi := (abs_mul_cos_le (by positivity) _).trans (by linarith)
  have h144dδ : |144 * dδ| ≤ (576 / 25) * Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 144)]; linarith
  have henv_abs : |(Real.sqrt 3)⁻¹ * (144 * dδ * Real.cos θc * (Real.sin θb - Real.sin θa))| ≤
      (1152 / 25) * Real.pi := by
    linarith [abs_inv_sqrt_three_mul_three_le h144dδ (Real.abs_cos_le_one θc)
      (abs_sin_sub_sin_le_two θb θa)]
  rw [hbr]; have hmain : 7056 * Real.pi ≤ 144 * caseE7Omega t * (1 / 2 + Real.cos δ) := by
    nlinarith [(caseE7Omega_bounds t).1, Real.pi_pos]
  linarith [(abs_le.mp henv_abs).1, Real.pi_pos]

/-- **Uniform tracking accuracy of $\omega_a$ on Case E7** (within $\frac{1}{40}\omega_0$). -/
theorem abs_affineInstFreq_clarkeCaseE7_sub_le (t : ℝ) :
    |affineInstFreq clarkeCaseE7 t -
      (gridOmega + (2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * t))| ≤
      (1 / 40) * gridOmega := by
  change |affineInstFreq clarkeCaseE7 t - caseE7Omega t| ≤ (1 / 40) * gridOmega
  let ωi := caseE7Omega t; have hω_lo : 98 * Real.pi ≤ ωi := (caseE7Omega_bounds t).1
  have hD_pos := planarDetForm_clarkeCaseE7_pos t; have hω_pos : 0 < ωi := by linarith [Real.pi_pos]
  have hD_lo := (clarkeCaseE7_first_bracket_decomp t).2
  obtain ⟨ρ, hρ_abs, hb2⟩ := (clarkeCaseE7_jets t).2
  have hrem_abs : |planarDetForm ![clarkeTransform (caseE7Vel t),
      clarkeTransform (!₂[0, 0, ρ] : EuclideanSpace ℝ (Fin 3))]| ≤ 9528 * ωi * Real.pi ^ 2 := by
    let θa := gridOmega * t + caseE6Phase t; let θb := θa - 2 * Real.pi / 3
    rw [planarDetForm_clarkeTransform_zero_zero,
      show (caseE7Vel t 1 - caseE7Vel t 0) * ρ = 12 * ωi * (Real.cos θb - Real.cos θa) * ρ by
        dsimp only [caseE7Vel, vec3_zero, vec3_one, ωi, θa, θb]; ring]
    linarith [abs_inv_sqrt_three_mul_three_le (le_of_eq (abs_of_pos (by positivity : 0 < 12 * ωi)))
      (abs_cos_sub_cos_le_two θb θa) hρ_abs]
  have hωpi2_nn : 0 ≤ ωi * Real.pi ^ 2 := mul_nonneg hω_pos.le (sq_nonneg Real.pi)
  have hr_nonneg : 0 ≤ planarDetForm ![deriv clarkeCaseE7 t, deriv (deriv clarkeCaseE7) t] /
      planarDetForm ![clarkeCaseE7 t, deriv clarkeCaseE7 t] := by
    refine div_nonneg ?_ hD_pos.le; rw [hb2]
    have hp := mul_le_mul hω_lo hD_lo (by positivity) hω_pos.le
    have hlo1 : 686000 * (ωi * Real.pi ^ 2) ≤
        ωi ^ 2 * planarDetForm ![clarkeCaseE7 t, deriv clarkeCaseE7 t] := by
      nlinarith [mul_le_mul_of_nonneg_left hp hω_pos.le]
    linarith [(abs_le.mp hrem_abs).1]
  have hsq_diff : |affineInstFreq clarkeCaseE7 t ^ 2 - ωi ^ 2| ≤ (5 / 2) * Real.pi * ωi := by
    rw [affineInstFreq_sq hr_nonneg, hb2, add_div, mul_div_cancel_right₀ _ hD_pos.ne',
      add_sub_cancel_left, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
    have hD_ω : 17500 * (ωi * Real.pi ^ 2) ≤
        (5 / 2) * Real.pi * ωi * planarDetForm ![clarkeCaseE7 t, deriv clarkeCaseE7 t] := by
      nlinarith [mul_le_mul_of_nonneg_left hD_lo (by positivity : 0 ≤ (5 / 2) * Real.pi * ωi)]
    linarith
  have hprod_le : |affineInstFreq clarkeCaseE7 t - ωi| * ωi ≤
      |affineInstFreq clarkeCaseE7 t ^ 2 - ωi ^ 2| := by
    have hnn := affineInstFreq_nonneg clarkeCaseE7 t
    rw [show affineInstFreq clarkeCaseE7 t ^ 2 - ωi ^ 2 =
        (affineInstFreq clarkeCaseE7 t - ωi) * (affineInstFreq clarkeCaseE7 t + ωi) by ring,
      abs_mul, abs_of_pos (by linarith : 0 < affineInstFreq clarkeCaseE7 t + ωi)]
    nlinarith [abs_nonneg (affineInstFreq clarkeCaseE7 t - ωi)]
  rw [gridOmega_def]; nlinarith

/-- At $t = 5 / 4$, the phase-`a`/`b` modulation `caseE6Phase` has
vanishing derivative. -/
theorem deriv_caseE6Phase_five_div_four : deriv caseE6Phase (5 / 4) = 0 := by
  rw [(hasDerivAt_caseE6Phase_eq (5 / 4)).deriv,
    show (2 / 5) * Real.pi * (5 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]

/-- At $t = 5 / 4$, the phase-`c` modulation `caseE7PhaseC` has vanishing
derivative. -/
theorem deriv_caseE7PhaseC_five_div_four : deriv caseE7PhaseC (5 / 4) = 0 := by
  rw [(hasDerivAt_caseE7PhaseC_eq (5 / 4)).deriv,
    show (2 / 5) * Real.pi * (5 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]

/-- **Frenet instantaneous frequency overshoot on Case E7 at $t = 5 / 4$**. -/
theorem frenetInstFreq_clarkeCaseE7_five_div_four_gt_gridOmega :
    gridOmega < frenetInstFreq clarkeCaseE7 (5 / 4) := by
  have hb1 := (clarkeCaseE7_first_bracket_decomp (5 / 4)).1; dsimp only [caseE7Omega] at hb1
  have harg : (2 / 5) * Real.pi * (5 / 4) = Real.pi / 2 := by ring
  rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two,
    show (1 / 10) * Real.pi * 1 = Real.pi / 10 by ring] at hb1
  have hbr : planarDetForm ![clarkeCaseE7 (5 / 4), deriv clarkeCaseE7 (5 / 4)] =
      144 * gridOmega * (1 / 2 + Real.cos (Real.pi / 10)) := by rw [hb1]; ring
  let sc := Real.sin (2 * Real.pi / 3 + Real.pi / 10)
  have hθa : gridOmega * (5 / 4) + caseE6Phase (5 / 4) = 0 + (63 : ℕ) * (2 * Real.pi) := by
    rw [gridOmega_def, caseE6Phase_def, harg, Real.sin_pi_div_two]; push_cast; ring
  have hsin_a : Real.sin (gridOmega * (5 / 4) + caseE6Phase (5 / 4)) = 0 := by
    rw [hθa, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have hsin_b : Real.sin (gridOmega * (5 / 4) + caseE6Phase (5 / 4) - 2 * Real.pi / 3) =
      -(Real.sqrt 3 / 2) := by
    rw [hθa, show 0 + (63 : ℕ) * (2 * Real.pi) - 2 * Real.pi / 3 =
      -(2 * Real.pi / 3) + (63 : ℕ) * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi,
      Real.sin_neg, sin_two_pi_div_three]
  have hsin_c : Real.sin (gridOmega * (5 / 4) + caseE7PhaseC (5 / 4) + 2 * Real.pi / 3) = sc := by
    rw [gridOmega_def, caseE7PhaseC_def, harg, Real.sin_pi_div_two,
      show 100 * Real.pi * (5 / 4) + (11 / 10) * Real.pi * 1 + 2 * Real.pi / 3 =
        (2 * Real.pi / 3 + Real.pi / 10) + (63 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hnorm_sq : ‖clarkeCaseE7 (5 / 4)‖ ^ 2 =
      144 * (1 / 2 + (Real.sqrt 3 / 3) * sc + (2 / 3) * sc ^ 2) := by
    rw [clarkeCaseE7_def, clarkeThreePhaseWaveform_apply, norm_clarkeTransform_sq_eq]
    simp only [threePhaseWaveform_apply_zero, threePhaseWaveform_apply_one,
      threePhaseWaveform_apply_two, hsin_a, hsin_b, hsin_c]; linear_combination 24 * hs3_sq
  have hs10_pos := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 10) (by positivity)
    (by linarith [Real.pi_pos])
  have hc10_pos : 0 < Real.cos (Real.pi / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsc_pos : 0 < sc := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsc_lt : sc < (Real.sqrt 3 / 2) * Real.cos (Real.pi / 10) := by
    linarith [show sc = (Real.sqrt 3 / 2) * Real.cos (Real.pi / 10) -
      (1 / 2) * Real.sin (Real.pi / 10) by
        dsimp only [sc]; rw [Real.sin_add, sin_two_pi_div_three, cos_two_pi_div_three]; ring]
  have hsc_lt_half : sc < Real.sqrt 3 / 2 := by nlinarith [Real.cos_le_one (Real.pi / 10)]
  have hquad_lt : (Real.sqrt 3 / 3) * sc + (2 / 3) * sc ^ 2 < Real.cos (Real.pi / 10) := by
    have hprod : (Real.sqrt 3 / 3 + (2 / 3) * sc) * sc < (Real.sqrt 3 / 3 + (2 / 3) *
      (Real.sqrt 3 / 2)) * ((Real.sqrt 3 / 2) * Real.cos (Real.pi / 10)) := by nlinarith
    linear_combination hprod + (1 / 3) * Real.cos (Real.pi / 10) * hs3_sq
  rw [frenetInstFreq_apply, lt_div_iff₀ (by rw [hnorm_sq]; nlinarith), hbr, hnorm_sq]
  nlinarith [gridOmega_pos]

/-- At $t = 5 / 4$, `frenetInstFreq` on Case E7 differs from the reference frequency. -/
theorem frenetInstFreq_clarkeCaseE7_five_div_four_ne_instFreq : frenetInstFreq clarkeCaseE7 (5 / 4)
    ≠ gridOmega + (2 / 5) * Real.pi ^ 2 * Real.cos ((2 / 5) * Real.pi * (5 / 4)) := by
  rw [show (2 / 5) * Real.pi * (5 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero,
    add_zero]; exact frenetInstFreq_clarkeCaseE7_five_div_four_gt_gridOmega.ne'

end CaseE7TrackingAndFrenetOvershoot

end Papers.arxiv_2310_12299
