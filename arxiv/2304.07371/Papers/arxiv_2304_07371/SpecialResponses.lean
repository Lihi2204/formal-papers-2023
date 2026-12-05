module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Nonergodic Brownian
   oscillator: High-frequency response", arXiv:2304.07371 (v1),
   https://arxiv.org/abs/2304.07371, DOI: https://doi.org/10.1103/PhysRevE.107.044107. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Papers.arxiv_2304_07371.Defs

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.BesselKapteyn
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2304_07371.KernelAndGreen

/-!
# Special Exact Responses: Quasi-Resonance and Special Ergodic Configuration

This module formalizes Sections 3 (`Response of critical configuration: Quasi-resonance`), 4
(`Response of special ergodic configuration`), and the Appendix of Alex V. Plyukhin,
*"Nonergodic Brownian oscillator: High-frequency response"*, `arXiv:2304.07371v1`
(Phys. Rev. E 107, 044107, 2023).

## Main declarations

- `Papers.arxiv_2304_07371.kapteyn_integral_besselJ_one`: Kapteyn's convolution integral
  $\int_0^t J_1(\tau)\sin(t - \tau)\,d\tau = \sin t - t J_0(t)$.
- `Papers.arxiv_2304_07371.appendix_laplace_besselJ_zero`,
  `Papers.arxiv_2304_07371.appendix_laplace_besselJ_one`,
  `Papers.arxiv_2304_07371.appendix_laplace_kapteyn`,
  `Papers.arxiv_2304_07371.appendix_laplace_partial_fraction`,
  `Papers.arxiv_2304_07371.hasDerivAt_inv_sqrt_one_add_sq`: Appendix Laplace transforms,
  partial-fraction decomposition, and derivative identities for $\mathcal{L}\{I(t)\}$.
- `Papers.arxiv_2304_07371.avgDisplacement_quasiResonance`,
  `Papers.arxiv_2304_07371.exists_abs_avgDisplacement_quasiResonance_le_sqrt`,
  `Papers.arxiv_2304_07371.exists_abs_avgDisplacement_quasiResonance_sub_cos_asymptotic_le`,
  `Papers.arxiv_2304_07371.unbounded_quasiResonance`:
  exact quasi-resonance response at $(\omega, \Omega) = (\omega_c, \omega_0)$, its $O(\sqrt{t})$
  sublinear amplitude growth bound, its Hankel $t^{1/2}\cos(\omega_0 t - \pi/4)$ asymptotic, and
  unboundedness of $|q(t)|$.
- `Papers.arxiv_2304_07371.tendsto_locModeFreq_nhdsGT_criticalFreq`: incipient localized mode
  frequency limit $\lim_{\omega \to \omega_c^+} \omega_*(\omega) = \omega_0$.
- `Papers.arxiv_2304_07371.bailey_integral_besselJ_three`,
  `Papers.arxiv_2304_07371.bailey_integral_besselJ_three_eq_besselJ_two`: Bailey's $J_3$
  convolution integral $\int_0^t J_3(\tau)\sin(t - \tau)\,d\tau = t J_0(t) + 4 J_1(t) - 3\sin t$.
- `Papers.arxiv_2304_07371.avgDisplacement_special_half`,
  `Papers.arxiv_2304_07371.tendsto_avgDisplacement_special_half_sub_steady`: exact response at
  $(\omega, \Omega) = (\omega_0 / 2, \omega_0)$ with phase shift $\pi$ and long-time convergence
  to steady state.
- `Papers.arxiv_2304_07371.special_half_green_besselJ_one_add_three`,
  `Papers.arxiv_2304_07371.erratum_aux2_counterexample`,
  `Papers.arxiv_2304_07371.erratum_aux2_greenFn_counterexample`,
  `Papers.arxiv_2304_07371.critical_green_besselJ_omega_ne`: formalization notes verifying
  the printed special-case Green's function expressions in Eq. (19)
  ($J_1(\omega_0 t) + J_2(\omega_0 t)$ in place of $J_1(\omega_0 t) + J_3(\omega_0 t)$) and at
  `paper.tex:364` ($J_1(\omega t)$ in place of $J_1(\omega_0 t)$ at $\omega = \omega_c$).

## Source correspondence

From `paper.tex` (`arXiv:2304.07371v1`):
- Eq. (17), Eq. (A1): `kapteyn_integral_besselJ_one`.
- Eqs. (A3)–(A4), `paper.tex:885-916`: `appendix_laplace_besselJ_zero`,
  `appendix_laplace_besselJ_one`, `appendix_laplace_kapteyn`,
  `appendix_laplace_partial_fraction`, `hasDerivAt_inv_sqrt_one_add_sq`.
- Eq. (18), `paper.tex:373-384, 861-864`: `avgDisplacement_quasiResonance`,
  `exists_abs_avgDisplacement_quasiResonance_le_sqrt`,
  `exists_abs_avgDisplacement_quasiResonance_sub_cos_asymptotic_le`,
  `unbounded_quasiResonance`.
- `paper.tex:364`: `critical_green_besselJ_omega_ne` (reusing `ergodicGreen_special_critical` from
  `Papers.arxiv_2304_07371.KernelAndGreen`; see `Papers/arxiv_2304_07371/README.md`
  `## Formalization Notes`).
- `paper.tex:395`: `tendsto_locModeFreq_nhdsGT_criticalFreq`.
- `paper.tex:435-444`: `bailey_integral_besselJ_three`,
  `bailey_integral_besselJ_three_eq_besselJ_two`.
- Eq. (22), `paper.tex:446-457`: `avgDisplacement_special_half`,
  `tendsto_avgDisplacement_special_half_sub_steady`.
- Eq. (19), `paper.tex:427`: `special_half_green_besselJ_one_add_three`,
  `erratum_aux2_counterexample`, `erratum_aux2_greenFn_counterexample` (reusing
  `ergodicGreen_special_half` and `ergodicGreen_special_half_all` from
  `Papers.arxiv_2304_07371.KernelAndGreen`; see `Papers/arxiv_2304_07371/README.md`
  `## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2304_07371

/-! ### Kapteyn's and Bailey's Bessel convolution integrals -/

/-- Kapteyn's convolution integral
$\int_0^t J_1(\tau)\sin(t - \tau)\,d\tau = \sin t - t J_0(t)$. -/
theorem kapteyn_integral_besselJ_one (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, Real.besselJ 1 τ * Real.sin (t - τ) = Real.sin t - t * Real.besselJ 0 t :=
  Real.integral_besselJ_one_mul_sin t

/-- Bailey's $J_3$ convolution integral in $J_0, J_1$ form:
$\int_0^t J_3(\tau)\sin(t - \tau)\,d\tau = t J_0(t) + 4 J_1(t) - 3\sin t$. -/
theorem bailey_integral_besselJ_three (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, Real.besselJ 3 τ * Real.sin (t - τ) =
      t * Real.besselJ 0 t + 4 * Real.besselJ 1 t - 3 * Real.sin t :=
  Real.integral_besselJ_three_mul_sin t

/-- Bailey's $J_3$ convolution integral in $J_1, J_2$ form:
$\int_0^t J_3(\tau)\sin(t - \tau)\,d\tau = -t J_2(t) + 6 J_1(t) - 3\sin t$. -/
theorem bailey_integral_besselJ_three_eq_besselJ_two (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, Real.besselJ 3 τ * Real.sin (t - τ) =
      -t * Real.besselJ 2 t + 6 * Real.besselJ 1 t - 3 * Real.sin t :=
  Real.integral_besselJ_three_mul_sin_eq_besselJ_two t

/-! ### Appendix Laplace transforms, partial-fraction, and derivative identities -/

/-- Appendix Laplace transform of $J_0(t)$:
$\mathcal{L}\{J_0\}(s) = \frac{1}{\sqrt{s^2 + 1}}$ for $s > 0$ (`paper.tex:912`). -/
theorem appendix_laplace_besselJ_zero {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (Real.besselJ 0) s = 1 / Real.sqrt (s ^ 2 + 1) :=
  Real.realLaplaceTransform_besselJ_zero hs

/-- Appendix Laplace transform of $J_1(t)$:
$\mathcal{L}\{J_1\}(s) = \frac{1}{s^2 + s\sqrt{s^2 + 1} + 1}$ for $s > 0$ (`paper.tex:888`). -/
theorem appendix_laplace_besselJ_one {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (Real.besselJ 1) s =
      1 / (s ^ 2 + s * Real.sqrt (s ^ 2 + 1) + 1) :=
  Real.realLaplaceTransform_besselJ_one hs

/-- Appendix Laplace transform of Kapteyn's convolution (Eq. (A3), `paper.tex:892`):
$\mathcal{L}\{I\}(s) = \frac{1}{(s^2 + 1)(s^2 + s\sqrt{s^2 + 1} + 1)}$ for $s > 0$. -/
theorem appendix_laplace_kapteyn {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, Real.besselJ 1 τ * Real.sin (t - τ)) s =
      1 / ((s ^ 2 + 1) * (s ^ 2 + s * Real.sqrt (s ^ 2 + 1) + 1)) :=
  Real.realLaplaceTransform_integral_besselJ_one_mul_sin hs

private lemma one_add_sq_rpow_three_halves (s : ℝ) :
    (s ^ 2 + 1) ^ ((3 : ℝ) / 2) = (s ^ 2 + 1) * Real.sqrt (s ^ 2 + 1) := by
  have hpos : 0 < s ^ 2 + 1 := by positivity
  rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- Appendix partial-fraction decomposition
$\frac{1}{(s^2 + 1)(s^2 + s\sqrt{s^2 + 1} + 1)} = \frac{1}{s^2 + 1} - \frac{s}{(s^2 + 1)^{3/2}}$
(Eq. (A4)). -/
theorem appendix_laplace_partial_fraction (s : ℝ) :
    1 / ((s ^ 2 + 1) * (s ^ 2 + s * Real.sqrt (s ^ 2 + 1) + 1)) =
      1 / (s ^ 2 + 1) - s / (s ^ 2 + 1) ^ ((3 : ℝ) / 2) := by
  rw [one_add_sq_rpow_three_halves]
  have hpos : 0 < s ^ 2 + 1 := by positivity
  have hrpos : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have hrsq : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hpos.le
  have hden : s ^ 2 + s * Real.sqrt (s ^ 2 + 1) + 1 ≠ 0 := by
    intro h0
    have hfac : (Real.sqrt (s ^ 2 + 1) - s) * (s ^ 2 + s * Real.sqrt (s ^ 2 + 1) + 1) =
        Real.sqrt (s ^ 2 + 1) := by
      have hid1 : (Real.sqrt (s ^ 2 + 1) - s) * (s ^ 2 + s * Real.sqrt (s ^ 2 + 1) + 1) =
          (Real.sqrt (s ^ 2 + 1) ^ 2 - s ^ 2) * Real.sqrt (s ^ 2 + 1) +
            (Real.sqrt (s ^ 2 + 1) - s) * (s ^ 2 + 1 - Real.sqrt (s ^ 2 + 1) ^ 2) := by ring
      rw [hid1, hrsq]
      ring
    rw [h0, mul_zero] at hfac
    exact hrpos.ne' hfac.symm
  rw [div_sub_div _ _ hpos.ne' (mul_ne_zero hpos.ne' hrpos.ne'),
    div_eq_div_iff (mul_ne_zero hpos.ne' hden)
      (mul_ne_zero hpos.ne' (mul_ne_zero hpos.ne' hrpos.ne'))]
  have hid2 : (1 * ((s ^ 2 + 1) * Real.sqrt (s ^ 2 + 1)) - (s ^ 2 + 1) * s) *
      ((s ^ 2 + 1) * (s ^ 2 + s * Real.sqrt (s ^ 2 + 1) + 1)) =
      (s ^ 2 + 1) ^ 2 * ((Real.sqrt (s ^ 2 + 1) ^ 2 - s ^ 2) * Real.sqrt (s ^ 2 + 1) +
        (Real.sqrt (s ^ 2 + 1) - s) * (s ^ 2 + 1 - Real.sqrt (s ^ 2 + 1) ^ 2)) := by ring
  rw [hid2, hrsq]
  ring

/-- Appendix derivative identity
$\frac{d}{ds}(s^2 + 1)^{-1/2} = -s / (s^2 + 1)^{3/2}$ (Eq. (A4)). -/
theorem hasDerivAt_inv_sqrt_one_add_sq (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 / Real.sqrt (u ^ 2 + 1)) (-s / (s ^ 2 + 1) ^ ((3 : ℝ) / 2)) s := by
  have hpos : 0 < s ^ 2 + 1 := by positivity
  have hrpos : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * s) s := by
    convert (hasDerivAt_pow 2 s).add_const (1 : ℝ) using 1
    norm_num
  have hinv := (hpoly.sqrt hpos.ne').inv hrpos.ne'
  rw [show (fun u : ℝ ↦ 1 / Real.sqrt (u ^ 2 + 1)) = fun u : ℝ ↦ (Real.sqrt (u ^ 2 + 1))⁻¹ by
    ext u; exact one_div _]
  convert hinv using 1
  rw [one_add_sq_rpow_three_halves, neg_div, neg_div, div_div, neg_inj,
    div_eq_div_iff (mul_ne_zero hpos.ne' hrpos.ne')
      (mul_ne_zero (mul_ne_zero two_ne_zero hrpos.ne') (pow_ne_zero 2 hrpos.ne'))]
  calc s * ((2 * Real.sqrt (s ^ 2 + 1)) * Real.sqrt (s ^ 2 + 1) ^ 2)
      = (2 * s) * (Real.sqrt (s ^ 2 + 1) ^ 2 * Real.sqrt (s ^ 2 + 1)) := by ring
    _ = (2 * s) * ((s ^ 2 + 1) * Real.sqrt (s ^ 2 + 1)) := by rw [Real.sq_sqrt hpos.le]

/-! ### Special Bessel forms and convolution rescaling -/

private lemma ergodicGreen_criticalFreq {ω₀ : ℝ} (hω₀ : 0 < ω₀) (u : ℝ) :
    ergodicGreen ω₀ (criticalFreq ω₀) u = 2 / ω₀ * Real.besselJ 1 (ω₀ * u) := by
  rw [← greenFn_eq_ergodicGreen le_rfl u]
  exact ergodicGreen_special_critical hω₀ u

private lemma ergodicGreen_half {ω₀ : ℝ} (hω₀ : 0 < ω₀) (u : ℝ) :
    ergodicGreen ω₀ (ω₀ / 2) u =
      2 / ω₀ * (Real.besselJ 1 (ω₀ * u) + Real.besselJ 3 (ω₀ * u)) := by
  have hle : ω₀ / 2 ≤ criticalFreq ω₀ := by
    rw [criticalFreq_def]
    have hs2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    exact div_le_div_of_nonneg_left hω₀.le (Real.sqrt_pos.mpr two_pos) hs2_le
  rw [← greenFn_eq_ergodicGreen hle u]
  exact ergodicGreen_special_half_all hω₀ u

private lemma integral_bessel_conv_rescale {ω₀ : ℝ} (hω₀ : 0 < ω₀) (f : ℝ → ℝ) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, f (ω₀ * (t - τ)) * Real.sin (ω₀ * τ) =
      ω₀⁻¹ * ∫ u in (0 : ℝ)..(ω₀ * t), f u * Real.sin (ω₀ * t - u) := by
  have h1 := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ f (ω₀ * t - s) * Real.sin s) hω₀.ne' (a := 0) (b := t)
  simp only [mul_zero] at h1
  have h2 := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ f u * Real.sin (ω₀ * t - u)) (ω₀ * t) (a := 0) (b := ω₀ * t)
  simp only [sub_self, sub_zero, sub_sub_cancel] at h2
  rw [← h2]
  convert h1 using 3 with τ
  congr 2
  ring

private lemma avgDisplacement_eq_bessel_conv {m ω₀ ω F₀ : ℝ} (hω₀ : 0 < ω₀)
    (hω : ω ≤ criticalFreq ω₀) (f : ℝ → ℝ)
    (hG : ∀ u : ℝ, ergodicGreen ω₀ ω u = 2 / ω₀ * f (ω₀ * u)) (t : ℝ) :
    avgDisplacement m ω₀ ω F₀ ω₀ t =
      2 * F₀ / (m * ω₀ ^ 2) * ∫ u in (0 : ℝ)..(ω₀ * t), f u * Real.sin (ω₀ * t - u) := by
  rw [avgDisplacement_eq_ergodicResponse hω t, ergodicResponse_def]
  have hint1 :
      ∫ τ in (0 : ℝ)..t, ergodicGreen ω₀ ω (t - τ) * Real.sin (ω₀ * τ) =
        2 / ω₀ * ∫ τ in (0 : ℝ)..t, f (ω₀ * (t - τ)) * Real.sin (ω₀ * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ by rw [hG]; ring
  rw [hint1, integral_bessel_conv_rescale hω₀ f t]
  field_simp [hω₀.ne']

/-! ### Quasi-resonance at critical oscillator frequency and cutoff driving -/

/-- Exact quasi-resonance response at $(\omega, \Omega) = (\omega_c, \omega_0)$:
$q(t) = \frac{2 F_0}{m \omega_0^2}\{\sin(\omega_0 t) - \omega_0 t J_0(\omega_0 t)\}$. -/
theorem avgDisplacement_quasiResonance {m ω₀ F₀ : ℝ} (hω₀ : 0 < ω₀) (t : ℝ) :
    avgDisplacement m ω₀ (criticalFreq ω₀) F₀ ω₀ t =
      2 * F₀ / (m * ω₀ ^ 2) * (Real.sin (ω₀ * t) - ω₀ * t * Real.besselJ 0 (ω₀ * t)) := by
  rw [avgDisplacement_eq_bessel_conv hω₀ le_rfl (Real.besselJ 1) (ergodicGreen_criticalFreq hω₀) t,
    kapteyn_integral_besselJ_one (ω₀ * t)]

/-- Sublinear $\sqrt{t}$ amplitude growth bound for the quasi-resonance response for
$t \ge 1 / \omega_0$. -/
theorem exists_abs_avgDisplacement_quasiResonance_le_sqrt {m ω₀ F₀ : ℝ}
    (hm : m ≠ 0) (hω₀ : 0 < ω₀) (hF₀ : F₀ ≠ 0) :
    ∃ C > 0, ∀ t : ℝ, 1 / ω₀ ≤ t →
      |avgDisplacement m ω₀ (criticalFreq ω₀) F₀ ω₀ t| ≤ C * Real.sqrt t := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_besselJ_le_rpow_neg_half_all 0
  refine ⟨|2 * F₀ / (m * ω₀ ^ 2)| * ((1 + C₀) * Real.sqrt ω₀), by positivity, fun t ht ↦ ?_⟩
  rw [avgDisplacement_quasiResonance hω₀ t, abs_mul]
  have hωt_ge : 1 ≤ ω₀ * t := by
    have h1 := (div_le_iff₀ hω₀).mp ht
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos zero_lt_one hω₀) ht
  have hωt_pos : 0 < ω₀ * t := mul_pos hω₀ ht_pos
  have hb0 : |Real.besselJ 0 (ω₀ * t)| ≤ C₀ * (ω₀ * t) ^ (-(1 / 2 : ℝ)) := by
    simpa using hC₀ (ω₀ * t) hωt_ge
  have hsqrt_ge : 1 ≤ Real.sqrt (ω₀ * t) := by
    rw [Real.le_sqrt zero_le_one hωt_pos.le]
    linarith
  have hrpow : (ω₀ * t) * (ω₀ * t) ^ (-(1 / 2 : ℝ)) = Real.sqrt (ω₀ * t) := by
    calc (ω₀ * t) * (ω₀ * t) ^ (-(1 / 2 : ℝ))
        = (ω₀ * t) ^ (1 : ℝ) * (ω₀ * t) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = (ω₀ * t) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hωt_pos _ _).symm
      _ = (ω₀ * t) ^ ((1 : ℝ) / 2) := by norm_num
      _ = Real.sqrt (ω₀ * t) := (Real.sqrt_eq_rpow _).symm
  have htri : |Real.sin (ω₀ * t) - ω₀ * t * Real.besselJ 0 (ω₀ * t)| ≤
      (1 + C₀) * Real.sqrt ω₀ * Real.sqrt t := by
    calc |Real.sin (ω₀ * t) - ω₀ * t * Real.besselJ 0 (ω₀ * t)|
        ≤ |Real.sin (ω₀ * t)| + |ω₀ * t * Real.besselJ 0 (ω₀ * t)| := abs_sub _ _
      _ ≤ 1 + (ω₀ * t) * |Real.besselJ 0 (ω₀ * t)| := by
          rw [abs_mul, abs_of_pos hωt_pos]
          gcongr
          exact Real.abs_sin_le_one _
      _ ≤ 1 + (ω₀ * t) * (C₀ * (ω₀ * t) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 1 + C₀ * ((ω₀ * t) * (ω₀ * t) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 1 + C₀ * Real.sqrt (ω₀ * t) := by rw [hrpow]
      _ ≤ Real.sqrt (ω₀ * t) + C₀ * Real.sqrt (ω₀ * t) := by linarith
      _ = (1 + C₀) * Real.sqrt (ω₀ * t) := by ring
      _ = (1 + C₀) * Real.sqrt ω₀ * Real.sqrt t := by
          rw [Real.sqrt_mul hω₀.le t]
          ring
  calc |2 * F₀ / (m * ω₀ ^ 2)| * |Real.sin (ω₀ * t) - ω₀ * t * Real.besselJ 0 (ω₀ * t)|
      ≤ |2 * F₀ / (m * ω₀ ^ 2)| * ((1 + C₀) * Real.sqrt ω₀ * Real.sqrt t) := by gcongr
    _ = |2 * F₀ / (m * ω₀ ^ 2)| * ((1 + C₀) * Real.sqrt ω₀) * Real.sqrt t := by ring

/-- Hankel large-argument asymptotic for the quasi-resonance response (`paper.tex:861-864`):
$q(t) = -\frac{2 F_0}{m\omega_0^2}\sqrt{\frac{2\omega_0}{\pi}}\,t^{1/2}\cos(\omega_0 t - \pi/4) +
O(1)$ for $t \ge 1 / \omega_0$. -/
theorem exists_abs_avgDisplacement_quasiResonance_sub_cos_asymptotic_le {m ω₀ F₀ : ℝ}
    (hm : m ≠ 0) (hω₀ : 0 < ω₀) (hF₀ : F₀ ≠ 0) :
    ∃ C > 0, ∀ t : ℝ, 1 / ω₀ ≤ t →
      |avgDisplacement m ω₀ (criticalFreq ω₀) F₀ ω₀ t -
        (-(2 * F₀ / (m * ω₀ ^ 2)) * Real.sqrt (2 * ω₀ / Real.pi) *
          Real.sqrt t * Real.cos (ω₀ * t - Real.pi / 4))| ≤ C := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
    Real.exists_abs_besselJ_sub_hankelCosApprox_le (ν := 0) (by norm_num) 1
  let A : ℝ := |2 * F₀ / (m * ω₀ ^ 2)|
  have hA : 0 < A := abs_pos.mpr (by positivity)
  let B : ℝ := 1 + Real.sqrt (2 / Real.pi) / 8 + C₀
  refine ⟨A * B + 1, by positivity, fun t ht ↦ ?_⟩
  have hωt_ge : 1 ≤ ω₀ * t := by
    have h1 := (div_le_iff₀ hω₀).mp ht
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos zero_lt_one hω₀) ht
  have hωt_pos : 0 < ω₀ * t := mul_pos hω₀ ht_pos
  set x : ℝ := ω₀ * t
  have hx_ge : 1 ≤ x := hωt_ge
  have hx_pos : 0 < x := hωt_pos
  have hcos :
      Real.hankelCosApprox 0 1 x =
        Real.sqrt (2 / (Real.pi * x)) *
          (Real.cos (x - Real.pi / 4) +
            1 / (8 * x) * Real.sin (x - Real.pi / 4)) := by
    rw [Real.hankelCosApprox_def, Real.hankelPhase_def,
      Real.hankelEvenPoly_succ, Real.hankelEvenPoly_zero,
      Real.hankelOddPoly_succ, Real.hankelOddPoly_zero,
      Real.hankelCoeff_zero, Real.hankelCoeff_zero_one]
    ring_nf
  have hmul_lead :
      x * (Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi / 4)) =
        Real.sqrt (2 * ω₀ / Real.pi) * Real.sqrt t * Real.cos (ω₀ * t - Real.pi / 4) := by
    have hsqrt_x :
        x * Real.sqrt (2 / (Real.pi * x)) = Real.sqrt (2 * ω₀ / Real.pi) * Real.sqrt t := by
      have hsq_lhs : (x * Real.sqrt (2 / (Real.pi * x))) ^ 2 = (2 * ω₀ / Real.pi) * t := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        dsimp [x]
        field_simp [hω₀.ne', ht_pos.ne', Real.pi_ne_zero]
      have hsq_rhs : (Real.sqrt (2 * ω₀ / Real.pi) * Real.sqrt t) ^ 2 =
          (2 * ω₀ / Real.pi) * t := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ht_pos.le]
      nlinarith [mul_nonneg hx_pos.le (Real.sqrt_nonneg (2 / (Real.pi * x))),
        mul_nonneg (Real.sqrt_nonneg (2 * ω₀ / Real.pi)) (Real.sqrt_nonneg t)]
    calc x * (Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi / 4))
        = (x * Real.sqrt (2 / (Real.pi * x))) * Real.cos (ω₀ * t - Real.pi / 4) := by
            dsimp [x]; ring
      _ = Real.sqrt (2 * ω₀ / Real.pi) * Real.sqrt t * Real.cos (ω₀ * t - Real.pi / 4) := by
            rw [hsqrt_x]
  have hdiff_eq :
      avgDisplacement m ω₀ (criticalFreq ω₀) F₀ ω₀ t -
        (-(2 * F₀ / (m * ω₀ ^ 2)) * Real.sqrt (2 * ω₀ / Real.pi) *
          Real.sqrt t * Real.cos (ω₀ * t - Real.pi / 4)) =
        (2 * F₀ / (m * ω₀ ^ 2)) *
          (Real.sin x -
            x * (Real.besselJ 0 x - Real.hankelCosApprox 0 1 x) -
            x * (Real.sqrt (2 / (Real.pi * x)) *
              (1 / (8 * x) * Real.sin (x - Real.pi / 4)))) := by
    rw [avgDisplacement_quasiResonance hω₀ t]
    have hcomb :
        Real.sin x - x * Real.besselJ 0 x +
            Real.sqrt (2 * ω₀ / Real.pi) * Real.sqrt t * Real.cos (ω₀ * t - Real.pi / 4) =
          Real.sin x - x * (Real.besselJ 0 x - Real.hankelCosApprox 0 1 x) -
            x * (Real.sqrt (2 / (Real.pi * x)) *
              (1 / (8 * x) * Real.sin (x - Real.pi / 4))) := by
      rw [← hmul_lead, hcos]
      ring
    calc 2 * F₀ / (m * ω₀ ^ 2) * (Real.sin x - x * Real.besselJ 0 x) -
          (-(2 * F₀ / (m * ω₀ ^ 2)) * Real.sqrt (2 * ω₀ / Real.pi) *
            Real.sqrt t * Real.cos (ω₀ * t - Real.pi / 4))
        = 2 * F₀ / (m * ω₀ ^ 2) *
            (Real.sin x - x * Real.besselJ 0 x +
              Real.sqrt (2 * ω₀ / Real.pi) * Real.sqrt t * Real.cos (ω₀ * t - Real.pi / 4)) := by
            ring
      _ = 2 * F₀ / (m * ω₀ ^ 2) *
            (Real.sin x - x * (Real.besselJ 0 x - Real.hankelCosApprox 0 1 x) -
              x * (Real.sqrt (2 / (Real.pi * x)) *
                (1 / (8 * x) * Real.sin (x - Real.pi / 4)))) := by
            rw [hcomb]
  have hterm1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have hterm2 : |x * (Real.besselJ 0 x - Real.hankelCosApprox 0 1 x)| ≤ C₀ := by
    rw [abs_mul, abs_of_pos hx_pos]
    have hrem := hC₀ x hx_ge
    have hpow_le : x * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) ≤ 1 := by
      have heq : x * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) = x ^ (-(3 / 2 : ℝ)) := by
        calc x * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))
            = x ^ (1 : ℝ) * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) := by rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + -(2 * ((1 : ℕ) : ℝ) + 1 / 2)) := (Real.rpow_add hx_pos _ _).symm
          _ = x ^ (-(3 / 2 : ℝ)) := by norm_num
      rw [heq]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx_ge (by norm_num)
    calc x * |Real.besselJ 0 x - Real.hankelCosApprox 0 1 x|
        ≤ x * (C₀ * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left hrem hx_pos.le
      _ = C₀ * (x * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) := by ring
      _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hpow_le hC₀_nn
      _ = C₀ := mul_one C₀
  have hterm3 :
      |x * (Real.sqrt (2 / (Real.pi * x)) * (1 / (8 * x) * Real.sin (x - Real.pi / 4)))| ≤
        Real.sqrt (2 / Real.pi) / 8 := by
    have hsqrt_le : Real.sqrt (2 / (Real.pi * x)) ≤ Real.sqrt (2 / Real.pi) := by
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_left zero_le_two Real.pi_pos
        (le_mul_of_one_le_right Real.pi_pos.le hx_ge)
    have hid3 :
        x * (Real.sqrt (2 / (Real.pi * x)) * (1 / (8 * x) * Real.sin (x - Real.pi / 4))) =
          (Real.sqrt (2 / (Real.pi * x)) / 8) * Real.sin (x - Real.pi / 4) := by
      field_simp [hx_pos.ne']
    rw [hid3, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num)]
    calc Real.sqrt (2 / (Real.pi * x)) / 8 * |Real.sin (x - Real.pi / 4)|
        ≤ Real.sqrt (2 / Real.pi) / 8 * 1 := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = Real.sqrt (2 / Real.pi) / 8 := mul_one _
  have hinner_bd :
      |Real.sin x - x * (Real.besselJ 0 x - Real.hankelCosApprox 0 1 x) -
          x * (Real.sqrt (2 / (Real.pi * x)) * (1 / (8 * x) * Real.sin (x - Real.pi / 4)))| ≤
        B := by
    calc |Real.sin x - x * (Real.besselJ 0 x - Real.hankelCosApprox 0 1 x) -
            x * (Real.sqrt (2 / (Real.pi * x)) * (1 / (8 * x) * Real.sin (x - Real.pi / 4)))|
        ≤ |Real.sin x - x * (Real.besselJ 0 x - Real.hankelCosApprox 0 1 x)| +
            |x * (Real.sqrt (2 / (Real.pi * x)) * (1 / (8 * x) * Real.sin (x - Real.pi / 4)))| :=
          abs_sub _ _
      _ ≤ (|Real.sin x| + |x * (Real.besselJ 0 x - Real.hankelCosApprox 0 1 x)|) +
            |x * (Real.sqrt (2 / (Real.pi * x)) * (1 / (8 * x) * Real.sin (x - Real.pi / 4)))| := by
          gcongr
          exact abs_sub _ _
      _ ≤ (1 + C₀) + Real.sqrt (2 / Real.pi) / 8 := by linarith
      _ = B := by dsimp [B]; ring
  rw [hdiff_eq, abs_mul]
  calc A * |Real.sin x - x * (Real.besselJ 0 x - Real.hankelCosApprox 0 1 x) -
          x * (Real.sqrt (2 / (Real.pi * x)) * (1 / (8 * x) * Real.sin (x - Real.pi / 4)))|
      ≤ A * B := mul_le_mul_of_nonneg_left hinner_bd hA.le
    _ ≤ A * B + 1 := le_add_of_nonneg_right zero_le_one

/-- Unboundedness of the quasi-resonance response at $(\omega, \Omega) = (\omega_c, \omega_0)$
(`paper.tex:383-384`): $|q(t)|$ exceeds every bound $M \in \mathbb{R}$ at arbitrarily large
times $t > 0$. -/
theorem unbounded_quasiResonance {m ω₀ F₀ : ℝ} (hm : m ≠ 0) (hω₀ : 0 < ω₀) (hF₀ : F₀ ≠ 0) :
    ∀ M : ℝ, ∃ t : ℝ, 0 < t ∧ M < |avgDisplacement m ω₀ (criticalFreq ω₀) F₀ ω₀ t| := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_abs_avgDisplacement_quasiResonance_sub_cos_asymptotic_le hm hω₀ hF₀
  intro M
  let K : ℝ := |2 * F₀ / (m * ω₀ ^ 2)| * Real.sqrt (2 * ω₀ / Real.pi)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (((M + C) / K) ^ 2 * ω₀ / (2 * Real.pi))
  let n : ℕ := max N 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
  have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left N 1
  let t : ℝ := (2 * (n : ℝ) * Real.pi + Real.pi / 4) / ω₀
  have h1_le_t : 1 / ω₀ ≤ t := by
    refine div_le_div_of_nonneg_right ?_ hω₀.le
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    nlinarith
  have ht_pos : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hω₀) h1_le_t
  have hcos : Real.cos (ω₀ * t - Real.pi / 4) = 1 := by
    have harg : ω₀ * t - Real.pi / 4 = (n : ℝ) * (2 * Real.pi) := by
      dsimp [t]
      field_simp [hω₀.ne']
      ring
    rw [harg, Real.cos_nat_mul_two_pi]
  have hasymp := hbound t h1_le_t
  rw [hcos, mul_one] at hasymp
  have hsqrt_gt : (M + C) / K < Real.sqrt t := by
    by_cases hMC : M + C ≤ 0
    · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hMC hK.le) (Real.sqrt_pos.mpr ht_pos)
    · push Not at hMC
      have hsq : ((M + C) / K) ^ 2 < t := by
        have hlt1 : ((M + C) / K) ^ 2 * ω₀ / (2 * Real.pi) < (n : ℝ) := lt_of_lt_of_le hN hNle
        have hlt2 : ((M + C) / K) ^ 2 < 2 * (n : ℝ) * Real.pi / ω₀ := by
          rw [lt_div_iff₀ hω₀]
          have hlt1' := (div_lt_iff₀ (mul_pos two_pos Real.pi_pos)).mp hlt1
          linarith
        have hpi4 : 0 < Real.pi / 4 := by positivity
        have hadd : 2 * (n : ℝ) * Real.pi / ω₀ < t := by
          dsimp [t]
          exact div_lt_div_of_pos_right (lt_add_of_pos_right _ hpi4) hω₀
        exact lt_trans hlt2 hadd
      exact (Real.lt_sqrt (div_nonneg hMC.le hK.le)).mpr hsq
  have hlead_abs :
      |-(2 * F₀ / (m * ω₀ ^ 2)) * Real.sqrt (2 * ω₀ / Real.pi) * Real.sqrt t| =
        K * Real.sqrt t := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hrev := abs_sub_abs_le_abs_sub
    (-(2 * F₀ / (m * ω₀ ^ 2)) * Real.sqrt (2 * ω₀ / Real.pi) * Real.sqrt t)
    (avgDisplacement m ω₀ (criticalFreq ω₀) F₀ ω₀ t)
  rw [abs_sub_comm, hlead_abs] at hrev
  have hMC_lt : M + C < K * Real.sqrt t := by
    calc M + C = K * ((M + C) / K) := by field_simp [hK.ne']
      _ < K * Real.sqrt t := mul_lt_mul_of_pos_left hsqrt_gt hK
  refine ⟨t, ht_pos, ?_⟩
  linarith

/-- Incipient localized normal mode frequency limit as $\omega \to \omega_c^+$:
$\lim_{\omega \to \omega_c^+} \omega_*(\omega) = \omega_0$. -/
theorem tendsto_locModeFreq_nhdsGT_criticalFreq {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    Tendsto (locModeFreq ω₀) (𝓝[>] (criticalFreq ω₀)) (𝓝 ω₀) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hdiv : (criticalFreq ω₀ / ω₀) ^ 2 = 1 / 2 := by
    rw [criticalFreq_def]
    field_simp [hω₀.ne', hs2]
    rw [Real.sq_sqrt two_pos.le]
  have hval : locModeFreq ω₀ (criticalFreq ω₀) = ω₀ := by
    rw [locModeFreq_def, hdiv]
    norm_num
  have hden : Real.sqrt (4 * (criticalFreq ω₀ / ω₀) ^ 2 - 1) ≠ 0 := by
    rw [hdiv]
    norm_num
  have hcont : ContinuousAt (locModeFreq ω₀) (criticalFreq ω₀) := by
    have heq : locModeFreq ω₀ =
        fun ω : ℝ ↦ 2 * (ω / ω₀) ^ 2 / Real.sqrt (4 * (ω / ω₀) ^ 2 - 1) * ω₀ := rfl
    rw [heq]
    exact (((continuousAt_id.div_const ω₀).pow 2).const_mul 2 |>.div
      (Real.continuous_sqrt.continuousAt.comp
        ((((continuousAt_id.div_const ω₀).pow 2).const_mul 4).sub continuousAt_const))
      hden).mul_const ω₀
  suffices hlim : Tendsto (locModeFreq ω₀) (𝓝[>] (criticalFreq ω₀))
      (𝓝 (locModeFreq ω₀ (criticalFreq ω₀))) by
    rwa [hval] at hlim
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Special ergodic configuration $(\omega = \omega_0 / 2, \Omega = \omega_0)$ -/

/-- Exact response in the special ergodic configuration
$(\omega, \Omega) = (\omega_0 / 2, \omega_0)$:
$q(t) = \frac{4 F_0}{m \omega_0^2}\{\sin(\omega_0 t - \pi) + 2 J_1(\omega_0 t)\}$. -/
theorem avgDisplacement_special_half {m ω₀ F₀ : ℝ} (hω₀ : 0 < ω₀) (t : ℝ) :
    avgDisplacement m ω₀ (ω₀ / 2) F₀ ω₀ t =
      4 * F₀ / (m * ω₀ ^ 2) * (Real.sin (ω₀ * t - Real.pi) + 2 * Real.besselJ 1 (ω₀ * t)) := by
  have hle : ω₀ / 2 ≤ criticalFreq ω₀ := by
    rw [criticalFreq_def]
    have hs2_le : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      norm_num
    exact div_le_div_of_nonneg_left hω₀.le (Real.sqrt_pos.mpr two_pos) hs2_le
  have hsplit :
      ∫ u in (0 : ℝ)..(ω₀ * t), (Real.besselJ 1 u + Real.besselJ 3 u) * Real.sin (ω₀ * t - u) =
        (∫ u in (0 : ℝ)..(ω₀ * t), Real.besselJ 1 u * Real.sin (ω₀ * t - u)) +
          ∫ u in (0 : ℝ)..(ω₀ * t), Real.besselJ 3 u * Real.sin (ω₀ * t - u) := by
    have hb1 : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_int 1
    have hb3 : Continuous (Real.besselJ 3) := by simpa using Real.continuous_besselJ_int 3
    have hcont1 : Continuous (fun u : ℝ ↦ Real.besselJ 1 u * Real.sin (ω₀ * t - u)) := by
      fun_prop
    have hcont3 : Continuous (fun u : ℝ ↦ Real.besselJ 3 u * Real.sin (ω₀ * t - u)) := by
      fun_prop
    rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable 0 (ω₀ * t))
      (hcont3.intervalIntegrable 0 (ω₀ * t))]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [avgDisplacement_eq_bessel_conv hω₀ hle (fun u ↦ Real.besselJ 1 u + Real.besselJ 3 u)
      (ergodicGreen_half hω₀) t,
    hsplit, kapteyn_integral_besselJ_one (ω₀ * t), bailey_integral_besselJ_three (ω₀ * t),
    Real.sin_sub_pi]
  ring

/-- Long-time convergence of the special ergodic response at $(\omega_0 / 2, \omega_0)$ to the
steady-state oscillation $\frac{4 F_0}{m \omega_0^2}\sin(\omega_0 t - \pi)$. -/
theorem tendsto_avgDisplacement_special_half_sub_steady {m ω₀ F₀ : ℝ} (hω₀ : 0 < ω₀) :
    Tendsto
      (fun t : ℝ ↦
        avgDisplacement m ω₀ (ω₀ / 2) F₀ ω₀ t -
          4 * F₀ / (m * ω₀ ^ 2) * Real.sin (ω₀ * t - Real.pi))
      atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦
      avgDisplacement m ω₀ (ω₀ / 2) F₀ ω₀ t -
        4 * F₀ / (m * ω₀ ^ 2) * Real.sin (ω₀ * t - Real.pi)) =
      fun t : ℝ ↦ (8 * F₀ / (m * ω₀ ^ 2)) * Real.besselJ 1 (ω₀ * t) := by
    ext t
    rw [avgDisplacement_special_half hω₀ t]
    ring
  rw [heq]
  obtain ⟨C, _, hC⟩ := exists_abs_besselJ_le_rpow_neg_half_all 1
  have hlim_bessel : Tendsto (fun x : ℝ ↦ Real.besselJ 1 x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun x : ℝ ↦ C * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simpa [Real.norm_eq_abs] using hC x hx
  have hcomp : Tendsto (fun t : ℝ ↦ Real.besselJ 1 (ω₀ * t)) atTop (𝓝 0) :=
    hlim_bessel.comp (Filter.Tendsto.const_mul_atTop hω₀ tendsto_id)
  simpa using hcomp.const_mul (8 * F₀ / (m * ω₀ ^ 2))

/-! ### Formalization Notes on printed special-case Green's function formulas -/

/-- Exact Bessel-recurrence identity for the special ergodic Green's function at
$\omega = \omega_0 / 2$ ($t \neq 0$):
$\frac{2}{\omega_0}[J_1(\omega_0 t) + J_3(\omega_0 t)] = \frac{8}{\omega_0^2 t} J_2(\omega_0 t)$. -/
theorem special_half_green_besselJ_one_add_three {ω₀ : ℝ} (hω₀ : 0 < ω₀) {t : ℝ} (ht : t ≠ 0) :
    2 / ω₀ * (Real.besselJ 1 (ω₀ * t) + Real.besselJ 3 (ω₀ * t)) =
      8 / (ω₀ ^ 2 * t) * Real.besselJ 2 (ω₀ * t) := by
  have hrec := Real.two_mul_self_mul_besselJ 2 (ω₀ * t)
  norm_num at hrec
  field_simp [hω₀.ne', ht]
  linarith

private lemma besselJ_two_one_gt_besselJ_three_one :
    Real.besselJ 3 1 < Real.besselJ 2 1 := by
  have h3_abs := Real.abs_besselJ_le_div_Gamma (by norm_num : (-1 / 2 : ℝ) < 3) zero_lt_one
  have hg4 : Real.Gamma ((3 : ℝ) + 1) = 6 := by
    have h4 : (3 : ℝ) + 1 = ((3 : ℕ) : ℝ) + 1 := by norm_num
    rw [h4, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hg4] at h3_abs
  have h3_le : Real.besselJ 3 1 ≤ 1 / 48 := by
    have hnum : ((1 : ℝ) / 2) ^ (3 : ℝ) / 6 = 1 / 48 := by norm_num
    linarith [le_abs_self (Real.besselJ 3 1)]
  have hsumC := Complex.hasSum_besselJ_natCast 2 (1 : ℂ)
  let a : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j + 2) / (j.factorial * (j + 2).factorial)
  have hsumR : HasSum a (Real.besselJ 2 1) := by
    have hre := Complex.reCLM.hasSum hsumC
    simp only [Complex.reCLM_apply] at hre
    have hval : (Complex.besselJ ((2 : ℕ) : ℂ) (1 : ℂ)).re = Real.besselJ 2 1 := by
      have heq : Complex.besselJ ((2 : ℕ) : ℂ) (1 : ℂ) = Complex.besselJ (2 : ℝ) ((1 : ℝ) : ℂ) := by
        norm_num
      rw [heq, ← Real.besselJ_eq_re]
    rw [hval] at hre
    refine hre.congr_fun fun j ↦ ?_
    dsimp [a]
    have hcast :
        (((-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j + 2) /
          ((j.factorial : ℝ) * ((j + 2).factorial : ℝ)) : ℝ) : ℂ) =
        (-1 : ℂ) ^ j * ((1 : ℂ) / 2) ^ (2 * j + 2) /
          ((j.factorial : ℂ) * ((j + 2).factorial : ℂ)) := by
      push_cast; ring
    rw [← hcast, Complex.ofReal_re]
  have htail : HasSum (fun j : ℕ ↦ a (j + 2)) (Real.besselJ 2 1 - (a 0 + a 1)) := by
    rw [hasSum_nat_add_iff 2]
    simpa [Finset.sum_range_succ, add_assoc] using hsumR
  have hgeom : HasSum (fun j : ℕ ↦ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ j)
      ((1 / 64 : ℝ) * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 64)
  have hbound : ‖Real.besselJ 2 1 - (a 0 + a 1)‖ ≤ (1 / 64 : ℝ) * (1 - 1 / 4)⁻¹ := by
    rw [← htail.tsum_eq, ← hgeom.tsum_eq]
    refine (norm_tsum_le_tsum_norm htail.summable.norm).trans
      (htail.summable.norm.tsum_le_tsum (fun j ↦ ?_) hgeom.summable)
    dsimp [a]
    have hnum_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * (j + 2) + 2) := by positivity
    have hfac_pos : (0 : ℝ) < ((j + 2).factorial * (j + 2 + 2).factorial : ℝ) := by positivity
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hnum_pos, abs_of_pos hfac_pos]
    have hfac_ge : (1 : ℝ) ≤ ((j + 2).factorial * (j + 2 + 2).factorial : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hpow : (1 / 2 : ℝ) ^ (2 * (j + 2) + 2) = (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ j := by
      calc (1 / 2 : ℝ) ^ (2 * (j + 2) + 2)
          = (1 / 2 : ℝ) ^ 6 * ((1 / 2 : ℝ) ^ 2) ^ j := by
              rw [show 2 * (j + 2) + 2 = 6 + 2 * j by ring, pow_add, pow_mul]
        _ = (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ j := by norm_num
    calc (1 / 2 : ℝ) ^ (2 * (j + 2) + 2) / ((j + 2).factorial * (j + 2 + 2).factorial : ℝ)
        ≤ (1 / 2 : ℝ) ^ (2 * (j + 2) + 2) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac_ge
      _ = (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ j := by rw [div_one, hpow]
  have ha01 : a 0 + a 1 = 11 / 96 := by
    dsimp [a]
    norm_num [Nat.factorial]
  rw [ha01, Real.norm_eq_abs, abs_sub_le_iff] at hbound
  linarith

/-- Explicit counterexample at $(\omega_0, t) = (1, 1)$ refuting the printed identity
Eq. (19) (`paper.tex:427`), which wrote $J_1(\omega_0 t) + J_2(\omega_0 t)$ instead of
$J_1(\omega_0 t) + J_3(\omega_0 t)$. -/
theorem erratum_aux2_counterexample :
    2 / (1 : ℝ) * (Real.besselJ 1 (1 * 1) + Real.besselJ 2 (1 * 1)) ≠
      8 / ((1 : ℝ) ^ 2 * 1) * Real.besselJ 2 (1 * 1) := by
  rw [← special_half_green_besselJ_one_add_three zero_lt_one one_ne_zero]
  simp only [mul_one, div_one]
  intro heq
  have hne := besselJ_two_one_gt_besselJ_three_one
  linarith

/-- Source-note disproof directly in terms of `greenFn` at $(\omega_0, \omega, t) = (1, 1/2, 1)$
refuting the printed formula Eq. (19) (`paper.tex:427`). -/
theorem erratum_aux2_greenFn_counterexample :
    greenFn 1 (1 / 2) 1 ≠ 2 / (1 : ℝ) * (Real.besselJ 1 (1 * 1) + Real.besselJ 2 (1 * 1)) := by
  have hhalf := ergodicGreen_special_half (ω₀ := (1 : ℝ)) zero_lt_one (t := (1 : ℝ)) one_ne_zero
  norm_num at hhalf ⊢
  rw [hhalf]
  have hne := erratum_aux2_counterexample
  norm_num at hne
  exact Ne.symm hne

private lemma hasSum_besselJ_one_real (x : ℝ) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 1) / (j.factorial * (j + 1).factorial))
      (Real.besselJ 1 x) := by
  have hre := Complex.reCLM.hasSum (Complex.hasSum_besselJ_natCast 1 (x : ℂ))
  simp only [Complex.reCLM_apply] at hre
  have hval : (Complex.besselJ ((1 : ℕ) : ℂ) (x : ℂ)).re = Real.besselJ 1 x := by
    have heq : Complex.besselJ ((1 : ℕ) : ℂ) (x : ℂ) = Complex.besselJ (1 : ℝ) (x : ℂ) := by
      norm_num
    rw [heq, ← Real.besselJ_eq_re]
  rw [hval] at hre
  refine hre.congr_fun fun j ↦ ?_
  have hcast :
      (((-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 1) /
        ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) : ℝ) : ℂ) =
      (-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * j + 1) /
        ((j.factorial : ℂ) * ((j + 1).factorial : ℂ)) := by
    push_cast; ring
  rw [← hcast, Complex.ofReal_re]

private lemma besselJ_one_tail_abs_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.besselJ 1 x - ((x / 2) - (x / 2) ^ 3 / 2)| ≤ 1 / 288 := by
  let a : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 1) / (j.factorial * (j + 1).factorial)
  have hsumR : HasSum a (Real.besselJ 1 x) := hasSum_besselJ_one_real x
  have htail : HasSum (fun j : ℕ ↦ a (j + 2)) (Real.besselJ 1 x - (a 0 + a 1)) := by
    rw [hasSum_nat_add_iff 2]
    simpa [Finset.sum_range_succ, add_assoc] using hsumR
  have ha01 : a 0 + a 1 = (x / 2) - (x / 2) ^ 3 / 2 := by
    dsimp [a]
    norm_num [Nat.factorial]
    ring
  have hgeom : HasSum (fun j : ℕ ↦ (1 / 384 : ℝ) * (1 / 4 : ℝ) ^ j)
      ((1 / 384 : ℝ) * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 384)
  have hbound : ‖Real.besselJ 1 x - (a 0 + a 1)‖ ≤ (1 / 384 : ℝ) * (1 - 1 / 4)⁻¹ := by
    rw [← htail.tsum_eq, ← hgeom.tsum_eq]
    refine (norm_tsum_le_tsum_norm htail.summable.norm).trans
      (htail.summable.norm.tsum_le_tsum (fun j ↦ ?_) hgeom.summable)
    dsimp [a]
    have hnum_nn : 0 ≤ (x / 2) ^ (2 * (j + 2) + 1) := pow_nonneg (by positivity) _
    have hfac_pos : (0 : ℝ) < ((j + 2).factorial * (j + 2 + 1).factorial : ℝ) := by positivity
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hnum_nn, abs_of_pos hfac_pos]
    have hnum_le : (x / 2) ^ (2 * (j + 2) + 1) ≤ (1 / 2 : ℝ) ^ (2 * (j + 2) + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hpow : (1 / 2 : ℝ) ^ (2 * (j + 2) + 1) = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ j := by
      calc (1 / 2 : ℝ) ^ (2 * (j + 2) + 1)
          = (1 / 2 : ℝ) ^ 5 * ((1 / 2 : ℝ) ^ 2) ^ j := by
              rw [show 2 * (j + 2) + 1 = 5 + 2 * j by ring, pow_add, pow_mul]
        _ = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ j := by norm_num
    have hfac2 : (2 : ℝ) ≤ ((j + 2).factorial : ℝ) := by
      exact_mod_cast (show 2 ≤ (j + 2).factorial by
        calc 2 = Nat.factorial 2 := by norm_num [Nat.factorial]
          _ ≤ (j + 2).factorial := Nat.factorial_le (by omega))
    have hfac3 : (6 : ℝ) ≤ ((j + 2 + 1).factorial : ℝ) := by
      exact_mod_cast (show 6 ≤ (j + 2 + 1).factorial by
        calc 6 = Nat.factorial 3 := by norm_num [Nat.factorial]
          _ ≤ (j + 2 + 1).factorial := Nat.factorial_le (by omega))
    have hfac_ge : (12 : ℝ) ≤ ((j + 2).factorial * (j + 2 + 1).factorial : ℝ) := by nlinarith
    calc (x / 2) ^ (2 * (j + 2) + 1) / ((j + 2).factorial * (j + 2 + 1).factorial : ℝ)
        ≤ (1 / 2 : ℝ) ^ (2 * (j + 2) + 1) / 12 :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hfac_ge
      _ = (1 / 384 : ℝ) * (1 / 4 : ℝ) ^ j := by rw [hpow]; ring
  rw [ha01, Real.norm_eq_abs] at hbound
  linarith [show (1 / 384 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 288 by norm_num]

private lemma besselJ_one_critical_lt_one :
    Real.besselJ 1 (1 / Real.sqrt 2) < Real.besselJ 1 1 := by
  have h1 := besselJ_one_tail_abs_le zero_le_one le_rfl
  have h1_ge : 125 / 288 ≤ Real.besselJ 1 1 := by
    rw [abs_sub_le_iff] at h1
    linarith
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hx_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have hx_le : 1 / Real.sqrt 2 ≤ 1 :=
    div_le_one_of_le₀ Real.one_lt_sqrt_two.le hs2_pos.le
  have h2 := besselJ_one_tail_abs_le hx_nn hx_le
  have h2_le : Real.besselJ 1 (1 / Real.sqrt 2) ≤
      (1 / Real.sqrt 2) / 2 - ((1 / Real.sqrt 2) / 2) ^ 3 / 2 + 1 / 288 := by
    rw [abs_sub_le_iff] at h2
    linarith
  have hterm0 : (1 / Real.sqrt 2) / 2 < 5 / 14 := by
    have hinv : 1 / Real.sqrt 2 < 5 / 7 := by
      have h1div := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 7 / 5) hs2_gt
      linarith
    linarith
  have hterm1 : 0 ≤ ((1 / Real.sqrt 2) / 2) ^ 3 / 2 := by positivity
  linarith

/-- Source-note disproof at $(\omega_0, t) = (1, 1)$ refuting the inline critical-configuration
expression $G(t) = \frac{2}{\omega_0} J_1(\omega t)$ printed at `paper.tex:364` (where the
argument should be $\omega_0 t$ rather than $\omega t = \omega_c t$). -/
theorem critical_green_besselJ_omega_ne :
    greenFn 1 (criticalFreq 1) 1 ≠ 2 / (1 : ℝ) * Real.besselJ 1 (criticalFreq 1 * 1) := by
  rw [ergodicGreen_special_critical zero_lt_one 1, criticalFreq_def]
  simp only [mul_one, one_div, div_one]
  have hlt := besselJ_one_critical_lt_one
  rw [one_div] at hlt
  linarith

end Papers.arxiv_2304_07371

end
end
