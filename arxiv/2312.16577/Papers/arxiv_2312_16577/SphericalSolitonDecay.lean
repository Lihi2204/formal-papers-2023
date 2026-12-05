module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. N. Koutsokostas, S. Sypsas, O. Evnin, T.
   P. Horikis, D. J. Frantzeskakis, "Nonlinear instability and solitons in a self-gravitating
   fluid", arXiv:2312.16577 (v1), https://arxiv.org/abs/2312.16577v1, DOI:
   https://doi.org/10.1002/mma.9912. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_16577.ExactSolitons1D

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Spherical Soliton Decay: Short-Time Curvature Dominance and Long-Time Adiabatic Evolution

Formalization of the spherical geometry asymptotics in Section 5 of G. N. Koutsokostas, S. Sypsas,
O. Evnin, T. P. Horikis, and D. J. Frantzeskakis, *Nonlinear instability and solitons in a
self-gravitating fluid*, `arXiv:2312.16577v1` (compiled source `fluid14.tex`, Section 5, lines
1223–1337), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16577.sphericalNLSOp_eq_nls1DOp_add`,
  `Papers.arxiv_2312_16577.brightSoliton1D_sphericalNLSOp_ne_zero`,
  `Papers.arxiv_2312_16577.peregrineSoliton1D_sphericalNLSOp_ne_zero`: connection between
  `sphericalNLSOp` and `nls1DOp` showing that exact 1D solitons leave a nonzero curvature residual
  $(i/T_2)A$ in the spherical NLS (lines 1110–1111, 1223–1225).
- `Papers.arxiv_2312_16577.shortTime_curvature_dominates_soliton`,
  `Papers.arxiv_2312_16577.longTime_curvature_dominated_by_soliton`: quantitative separation
  of curvature vs. dispersion/nonlinearity in the short-time ($\eta^2\tau \ll 1$, line 1244) and
  long-time ($\eta^2\tau \gg 1$, line 1298) regimes.
- `Papers.arxiv_2312_16577.shortTimeDamped`,
  `Papers.arxiv_2312_16577.shortTimeDamped_solves_curvatureODE`,
  `Papers.arxiv_2312_16577.shortTimeBrightSoliton`,
  `Papers.arxiv_2312_16577.shortTimePeregrineSoliton`: short-time curvature-dominated reduction
  (`AB`–`damp`, `sol1ds`) exhibiting $O(T_2^{-1})$ algebraic amplitude decay.
- `Papers.arxiv_2312_16577.sphericalNLS_normSq_time_deriv`,
  `Papers.arxiv_2312_16577.sphericalNLS_real_line_mass_deriv`,
  `Papers.arxiv_2312_16577.sphericalNLS_mass_decay`,
  `Papers.arxiv_2312_16577.brightSoliton1D_l2_mass`,
  `Papers.arxiv_2312_16577.adiabatic_amplitude_law_of_mass_decay`: spherical NLS $L^2$-mass
  balance $M'(T_2) = -\frac{2}{T_2} M(T_2)$ and adiabatic amplitude decay
  $\eta(T_2) = \eta_0 (T_0/T_2)^2$.
- `Papers.arxiv_2312_16577.adiabaticPhase`,
  `Papers.arxiv_2312_16577.adiabaticPhase_eq_integral`,
  `Papers.arxiv_2312_16577.adiabaticSphericalSoliton`,
  `Papers.arxiv_2312_16577.adiabaticSphericalSoliton_l2_mass_decay`,
  `Papers.arxiv_2312_16577.erratum_eq_sol3d_phase_factor`: accumulated phase, long-time
  adiabatic soliton (`sol3d`, line 1316), $L^2$-mass decay law, and erratum for `sol3d` line 1319.

## Source correspondence

- Non-existence of exact 1D solitons in the spherical NLS (lines 1110–1111, 1223–1225):
  `sphericalNLSOp_eq_nls1DOp_add`, `brightSoliton1D_sphericalNLSOp_residual`,
  `brightSoliton1D_sphericalNLSOp_ne_zero`, `peregrineSoliton1D_sphericalNLSOp_residual`,
  `peregrineSoliton1D_sphericalNLSOp_ne_zero`.
- Short-time vs. long-time regime separation (lines 1231–1247, 1295–1303):
  `shortTime_curvature_dominates_soliton`, `longTime_curvature_dominated_by_soliton`.
- Equations `AB`–`damp` (lines 1258–1272) and `sol1ds` (line 1282): `shortTimeDamped`,
  `shortTimeDamped_solves_curvatureODE`, `shortTimeDamped_initial`, `shortTimeDamped_norm`,
  `shortTimeBrightSoliton`, `shortTimeBrightSoliton_curvatureODE_and_norm`,
  `shortTimePeregrineSoliton`, `shortTimePeregrineSoliton_curvatureODE_and_norm_le`.
- Long-time adiabatic evolution and `sol3d` (lines 1304–1325): `sphericalNLS_normSq_time_deriv`,
  `sphericalNLS_real_line_mass_deriv`, `sphericalNLS_mass_decay`,
  `brightSoliton1D_integrable_normSq`, `brightSoliton1D_l2_mass`, `adiabaticAmplitude`,
  `adiabatic_amplitude_law_of_mass_decay`, `adiabaticPhase`, `adiabaticPhase_hasDerivAt`,
  `adiabaticPhase_eq_integral`, `adiabaticSphericalSoliton`,
  `adiabaticSphericalSoliton_peak_norm`, `adiabaticSphericalSoliton_l2_mass`,
  `adiabaticSphericalSoliton_l2_mass_decay`.

## Formalization Notes

- In Equation `sol3d` (`fluid14.tex`, line 1319), the phase factor
  $\exp\{i|\omega''|\int_{T_0}^{T_2}\eta_0^2(T_0/T_2)^4\,dT_2'\}$ contains two discrepancies:
  (1) the integrand writes the upper limit $T_2$ instead of the integration variable $T_2'$, and
  (2) the prefactor $+i|\omega''|$ (inherited from `sol1d`) differs from the exact adiabatic
  phase rate $-\frac{i}{2}|\omega''|\eta(T_2)^2$ (`erratum_eq_sol3d_phase_factor`).
- Equation `sol1ds` (`fluid14.tex`, line 1282) similarly prints the constant initial phase
  $\exp(i\eta^2|\omega''|T_0)$ from `sol1d` rather than $\exp(-\frac{i}{2}\eta^2|\omega''|T_0)$,
  though any time-independent spatial factor $F(R)$ satisfies $A_{T_2} + A/T_2 = 0$ identically.
-/

public section

namespace Papers.arxiv_2312_16577

open Filter MeasureTheory Topology

private lemma hasDerivAt_ofReal_mul_const' {f : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (z : ℂ) :
    HasDerivAt (fun t ↦ ((f t : ℝ) : ℂ) * z) ((f' : ℂ) * z) x := by
  simpa using hf.ofReal_comp.mul_const z

private lemma hasDerivAt_const_mul_ofReal' {f : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (z : ℂ) :
    HasDerivAt (fun t ↦ z * ((f t : ℝ) : ℂ)) (z * (f' : ℂ)) x := by
  simpa using hf.ofReal_comp.const_mul z

private lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t ↦ star (f t)) (star f') x :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t ↦ Complex.re (f t)) (Complex.re f') x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t ↦ Complex.im (f t)) (Complex.im f') x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_affine' (η R0 r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ η * (x - R0)) η r := by
  simpa using ((hasDerivAt_id r).sub_const R0).const_mul η

private lemma inv_cosh_le_two_exp' {η u : ℝ} (hη : 0 ≤ η) :
    (Real.cosh (η * u))⁻¹ ≤ 2 * Real.exp (-(η * |u|)) := by
  have h_cosh : Real.exp (η * |u|) ≤ 2 * Real.cosh (η * u) := by
    rw [show η * |u| = |η * u| by rw [abs_mul, abs_of_nonneg hη], Real.cosh_eq]
    cases le_total 0 (η * u) with
    | inl h => rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(η * u))]
    | inr h => rw [abs_of_nonpos h]; linarith [Real.exp_pos (η * u)]
  rw [inv_le_comm₀ (Real.cosh_pos _) (by positivity)]
  have h_exp : (2 * Real.exp (-(η * |u|)))⁻¹ = (1 / 2 : ℝ) * Real.exp (η * |u|) := by
    rw [mul_inv, Real.exp_neg, inv_inv]; ring
  rw [h_exp]
  linarith

/-! ### Non-existence of exact 1D solitons in the spherical NLS and regime scaling -/

/-- Relationship between the spherical NLS operator (`sphericalNLSOp`) and the 1D NLS operator
(`nls1DOp`): they differ solely by the curvature term $\frac{i}{T_2} A$ (`lines 1110–1111`). -/
theorem sphericalNLSOp_eq_nls1DOp_add (ω'' γ : ℝ) (A : ℝ → ℝ → ℂ) (R T2 : ℝ) :
    sphericalNLSOp ω'' γ A R T2 =
      nls1DOp ω'' γ A R T2 + Complex.I / (T2 : ℂ) * A R T2 := by
  rw [sphericalNLSOp_apply, nls1DOp_apply]
  ring

/-- Substituting the exact 1D bright $\mathrm{sech}$ soliton into the spherical NLS operator leaves
the curvature residual $\frac{i}{T_2} A_{\mathrm{sol}}$. -/
theorem brightSoliton1D_sphericalNLSOp_residual {ω'' γ : ℝ} (hω : ω'' < 0) (hγ : γ < 0)
    (η R0 R T2 : ℝ) :
    sphericalNLSOp ω'' γ (brightSoliton1D ω'' γ η R0) R T2 =
      Complex.I / (T2 : ℂ) * brightSoliton1D ω'' γ η R0 R T2 := by
  rw [sphericalNLSOp_eq_nls1DOp_add, brightSoliton1D_solves_nls1D hω hγ, zero_add]

/-- The 1D bright $\mathrm{sech}$ soliton does not solve the spherical NLS for any nontrivial
amplitude $\eta \ne 0$ and finite time $T_2 \ne 0$ (`lines 1110–1111, 1224`). -/
theorem brightSoliton1D_sphericalNLSOp_ne_zero {ω'' γ η T2 : ℝ}
    (hω : ω'' < 0) (hγ : γ < 0) (hη : η ≠ 0) (hT2 : T2 ≠ 0) (R0 R : ℝ) :
    sphericalNLSOp ω'' γ (brightSoliton1D ω'' γ η R0) R T2 ≠ 0 := by
  rw [brightSoliton1D_sphericalNLSOp_residual hω hγ, mul_ne_zero_iff]
  refine ⟨div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hT2), ?_⟩
  rw [← norm_ne_zero_iff, brightSoliton1D_norm]
  have hc : 0 < Real.sqrt (|ω''| / |γ|) :=
    Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hω.ne) (abs_pos.mpr hγ.ne))
  have hs : 0 < (Real.cosh (η * (R - R0)))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
  exact mul_ne_zero (mul_ne_zero hc.ne' (abs_ne_zero.mpr hη)) hs.ne'

/-- Substituting the exact 1D Peregrine rogue wave into the spherical NLS operator leaves the
curvature residual $\frac{i}{T_2} A_{\mathrm{RW}}$. -/
theorem peregrineSoliton1D_sphericalNLSOp_residual {ω'' γ : ℝ} (hω : ω'' < 0) (hγ : γ < 0)
    (η R0 R T2 : ℝ) :
    sphericalNLSOp ω'' γ (peregrineSoliton1D ω'' γ η R0) R T2 =
      Complex.I / (T2 : ℂ) * peregrineSoliton1D ω'' γ η R0 R T2 := by
  rw [sphericalNLSOp_eq_nls1DOp_add, peregrineSoliton1D_solves_nls1D hω hγ, zero_add]

/-- The 1D Peregrine rogue wave does not solve the spherical NLS for any $\eta \ne 0$ and
$T_2 \ne 0$ (`lines 1110–1111, 1224`). -/
theorem peregrineSoliton1D_sphericalNLSOp_ne_zero {ω'' γ η T2 : ℝ}
    (hω : ω'' < 0) (hγ : γ < 0) (hη : η ≠ 0) (hT2 : T2 ≠ 0) (R0 R : ℝ) :
    sphericalNLSOp ω'' γ (peregrineSoliton1D ω'' γ η R0) R T2 ≠ 0 := by
  rw [peregrineSoliton1D_sphericalNLSOp_residual hω hγ, mul_ne_zero_iff]
  refine ⟨div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hT2), ?_⟩
  simp only [peregrineSoliton1D_apply, mul_ne_zero_iff]
  refine ⟨⟨Complex.ofReal_ne_zero.mpr (mul_ne_zero
    (Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hω.ne) (abs_pos.mpr hγ.ne))).ne' hη), ?_⟩,
    Complex.exp_ne_zero _⟩
  set X := η * (R - R0)
  set T := η ^ 2 * |ω''| * T2
  set D := 1 + 4 * X ^ 2 + 4 * T ^ 2
  have hT_ne : T ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hη) (abs_ne_zero.mpr hω.ne)) hT2
  have hD_pos : 0 < D := by positivity
  intro hzero
  have him := congrArg Complex.im hzero
  have hfrac_im : (1 - 4 * (1 - 2 * Complex.I * (T : ℂ)) / (D : ℂ)).im = 8 * T / D := by
    have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have h_eq : 1 - 4 * (1 - 2 * Complex.I * (T : ℂ)) / (D : ℂ) =
        (((1 - 4 / D : ℝ) : ℂ)) + ((8 * T / D : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp; ring
    rw [h_eq]
    simp
  rw [hfrac_im, Complex.zero_im] at him
  exact (div_ne_zero (mul_ne_zero (by norm_num) hT_ne) hD_pos.ne') him

private lemma brightSoliton1D_second_deriv_norm {ω'' γ η R0 R T2 : ℝ} :
    ‖((ω'' / 2 : ℝ) : ℂ) *
        deriv (fun r ↦ deriv (fun r' ↦ brightSoliton1D ω'' γ η R0 r' T2) r) R‖ =
      (1 / 2) * |ω''| * |η| ^ 3 * Real.sqrt (|ω''| / |γ|) *
        |(Real.cosh (η * (R - R0)))⁻¹ - 2 * (Real.cosh (η * (R - R0)))⁻¹ ^ 3| := by
  set c := Real.sqrt (|ω''| / |γ|)
  set s := (Real.cosh (η * (R - R0)))⁻¹
  set z := Complex.exp (-Complex.I * (((1 / 2 : ℝ) * η ^ 2 * |ω''| * T2 : ℝ) : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    have h : -Complex.I * (((1 / 2 : ℝ) * η ^ 2 * |ω''| * T2 : ℝ) : ℂ) =
        ((-((1 / 2 : ℝ) * η ^ 2 * |ω''| * T2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [z]
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hr2 : deriv (fun r ↦ deriv (fun r' ↦ brightSoliton1D ω'' γ η R0 r' T2) r) R =
      ((c * η ^ 3 * (s - 2 * s ^ 3) : ℝ) : ℂ) * z := by
    have h_d1 : ∀ r, HasDerivAt (fun r' ↦ brightSoliton1D ω'' γ η R0 r' T2)
        (((c * η : ℝ) : ℂ) * ((-η * Real.tanh (η * (r - R0)) *
          (Real.cosh (η * (r - R0)))⁻¹ : ℝ) : ℂ) * z) r := by
      intro r
      have h_cosh := (Real.hasDerivAt_inv_cosh (η * (r - R0))).comp r (hasDerivAt_affine' η R0 r)
      have h_real : HasDerivAt (fun r' ↦ c * η * (Real.cosh (η * (r' - R0)))⁻¹)
          (c * η * (-η * Real.tanh (η * (r - R0)) * (Real.cosh (η * (r - R0)))⁻¹)) r := by
        simpa [mul_assoc] using (h_cosh.const_mul (c * η)).congr_deriv (by ring)
      have h_fn : (fun r' ↦ brightSoliton1D ω'' γ η R0 r' T2) =
          fun r' ↦ ((c * η * (Real.cosh (η * (r' - R0)))⁻¹ : ℝ) : ℂ) * z := rfl
      rw [h_fn]
      exact (hasDerivAt_ofReal_mul_const' h_real z).congr_deriv (by push_cast; ring)
    have h_eq : (fun r ↦ deriv (fun r' ↦ brightSoliton1D ω'' γ η R0 r' T2) r) =
        fun r ↦ ((c * η : ℝ) : ℂ) * z *
          (((-η * Real.tanh (η * (r - R0)) * (Real.cosh (η * (r - R0)))⁻¹ : ℝ) : ℂ)) := by
      ext r; rw [(h_d1 r).deriv]; ring
    rw [h_eq]
    have h_inner : HasDerivAt
        (fun r ↦ -η * Real.tanh (η * (r - R0)) * (Real.cosh (η * (r - R0)))⁻¹)
        (η ^ 2 * (s - 2 * s ^ 3)) R := by
      have h_tanh : HasDerivAt (fun r ↦ -η * Real.tanh (η * (r - R0)))
          (-η * (1 / Real.cosh (η * (R - R0)) ^ 2 * η)) R :=
        ((Real.hasDerivAt_tanh (η * (R - R0))).comp R (hasDerivAt_affine' η R0 R)).const_mul (-η)
      have h_inv : HasDerivAt (fun r ↦ (Real.cosh (η * (r - R0)))⁻¹)
          (-η * Real.tanh (η * (R - R0)) * s) R := by
        have hc := (Real.hasDerivAt_inv_cosh (η * (R - R0))).comp R (hasDerivAt_affine' η R0 R)
        exact hc.congr_deriv (by simp [s]; ring)
      refine (h_tanh.mul h_inv).congr_deriv ?_
      have h_cosh_ne : Real.cosh (η * (R - R0)) ≠ 0 := (Real.cosh_pos _).ne'
      have h2 : 1 / Real.cosh (η * (R - R0)) ^ 2 = s ^ 2 := by
        simp [s, one_div, inv_pow]
      have h_tsq : Real.tanh (η * (R - R0)) ^ 2 = 1 - s ^ 2 := by
        linarith [Real.one_sub_tanh_sq (η * (R - R0)), h2]
      calc
        -η * (1 / Real.cosh (η * (R - R0)) ^ 2 * η) * s +
            -η * Real.tanh (η * (R - R0)) * (-η * Real.tanh (η * (R - R0)) * s)
          = η ^ 2 * s * (Real.tanh (η * (R - R0)) ^ 2 - 1 / Real.cosh (η * (R - R0)) ^ 2) := by
              ring
        _ = η ^ 2 * (s - 2 * s ^ 3) := by rw [h_tsq, h2]; ring
    rw [(hasDerivAt_const_mul_ofReal' h_inner (((c * η : ℝ) : ℂ) * z)).deriv]
    push_cast; ring
  rw [hr2, norm_mul, norm_mul, hz_norm, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_pow]
  ring

private lemma brightSoliton1D_nonlinear_norm {ω'' γ : ℝ} (hγ : γ < 0)
    (η R0 R T2 : ℝ) :
    ‖(γ : ℂ) * ((‖brightSoliton1D ω'' γ η R0 R T2‖ ^ 2 : ℝ) : ℂ) *
        brightSoliton1D ω'' γ η R0 R T2‖ =
      |ω''| * |η| ^ 3 * Real.sqrt (|ω''| / |γ|) * (Real.cosh (η * (R - R0)))⁻¹ ^ 3 := by
  have h_gc : |γ| * Real.sqrt (|ω''| / |γ|) ^ 2 = |ω''| := by
    rw [Real.sq_sqrt (div_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hγ_ne : |γ| ≠ 0 := abs_ne_zero.mpr hγ.ne
    field_simp
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (‖brightSoliton1D ω'' γ η R0 R T2‖)), brightSoliton1D_norm]
  calc
    |γ| * (Real.sqrt (|ω''| / |γ|) * |η| * (Real.cosh (η * (R - R0)))⁻¹) ^ 2 *
        (Real.sqrt (|ω''| / |γ|) * |η| * (Real.cosh (η * (R - R0)))⁻¹)
      = (|γ| * Real.sqrt (|ω''| / |γ|) ^ 2) * |η| ^ 3 * Real.sqrt (|ω''| / |γ|) *
          (Real.cosh (η * (R - R0)))⁻¹ ^ 3 := by ring
    _ = |ω''| * |η| ^ 3 * Real.sqrt (|ω''| / |γ|) * (Real.cosh (η * (R - R0)))⁻¹ ^ 3 := by
        rw [h_gc]

/-- Short-time curvature dominance (`Case (a)`, lines 1244–1247): on an interval
$T_0 \le T_2 \le T_0 + \tau$ with $\eta^2 |\omega''| (T_0 + \tau) < \frac{2}{3}$, the
curvature term $\frac{i}{T_2} A$ strictly dominates the sum of dispersion and nonlinearity terms
of the exact bright soliton uniformly in $R \in \mathbb{R}$. -/
theorem shortTime_curvature_dominates_soliton {ω'' γ η T0 τ T2 : ℝ}
    (hω : ω'' < 0) (hγ : γ < 0) (hη : η ≠ 0) (hT0 : 0 < T0) (hT2_lo : T0 ≤ T2)
    (hT2_hi : T2 ≤ T0 + τ) (hsmall : η ^ 2 * |ω''| * (T0 + τ) < 2 / 3) (R0 R : ℝ) :
    ‖((ω'' / 2 : ℝ) : ℂ) *
        deriv (fun r ↦ deriv (fun r' ↦ brightSoliton1D ω'' γ η R0 r' T2) r) R‖ +
      ‖(γ : ℂ) * ((‖brightSoliton1D ω'' γ η R0 R T2‖ ^ 2 : ℝ) : ℂ) *
        brightSoliton1D ω'' γ η R0 R T2‖ <
      ‖Complex.I / (T2 : ℂ) * brightSoliton1D ω'' γ η R0 R T2‖ := by
  set c := Real.sqrt (|ω''| / |γ|)
  set s := (Real.cosh (η * (R - R0)))⁻¹
  have hT2_pos : 0 < T2 := lt_of_lt_of_le hT0 hT2_lo
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hω.ne) (abs_pos.mpr hγ.ne))
  have hs_pos : 0 < s := inv_pos.mpr (Real.cosh_pos _)
  have hs_le1 : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have h_curv : ‖Complex.I / (T2 : ℂ) * brightSoliton1D ω'' γ η R0 R T2‖ =
      (1 / T2) * c * |η| * s := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT2_pos,
      brightSoliton1D_norm]
    ring
  have h_disp_le : ‖((ω'' / 2 : ℝ) : ℂ) *
      deriv (fun r ↦ deriv (fun r' ↦ brightSoliton1D ω'' γ η R0 r' T2) r) R‖ ≤
      (1 / 2) * |ω''| * |η| ^ 3 * c * s := by
    rw [brightSoliton1D_second_deriv_norm]
    have hs_cub : |s - 2 * s ^ 3| ≤ s := by
      have h1 : |1 - 2 * s ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      rw [show s - 2 * s ^ 3 = s * (1 - 2 * s ^ 2) by ring, abs_mul, abs_of_pos hs_pos]
      exact mul_le_of_le_one_right hs_pos.le h1
    gcongr
  have h_nl_le : ‖(γ : ℂ) * ((‖brightSoliton1D ω'' γ η R0 R T2‖ ^ 2 : ℝ) : ℂ) *
      brightSoliton1D ω'' γ η R0 R T2‖ ≤ |ω''| * |η| ^ 3 * c * s := by
    rw [brightSoliton1D_nonlinear_norm hγ]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have hs3_le : s ^ 3 ≤ s := by
      calc
        s ^ 3 = s * s ^ 2 := by ring
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left hs2 hs_pos.le
        _ = s := mul_one s
    gcongr
  have h_sum_le :
      ‖((ω'' / 2 : ℝ) : ℂ) *
          deriv (fun r ↦ deriv (fun r' ↦ brightSoliton1D ω'' γ η R0 r' T2) r) R‖ +
        ‖(γ : ℂ) * ((‖brightSoliton1D ω'' γ η R0 R T2‖ ^ 2 : ℝ) : ℂ) *
          brightSoliton1D ω'' γ η R0 R T2‖ ≤
        (3 / 2) * |ω''| * |η| ^ 3 * c * s := by
    linarith
  have h_eta_abs : |η| ^ 3 = η ^ 2 * |η| := by
    rw [show |η| ^ 3 = |η| ^ 2 * |η| by ring, sq_abs]
  have h_eps_lt : (3 / 2) * |ω''| * η ^ 2 * T2 < 1 := by
    have h_ω_nn : 0 ≤ η ^ 2 * |ω''| := by positivity
    have h_le : η ^ 2 * |ω''| * T2 ≤ η ^ 2 * |ω''| * (T0 + τ) :=
      mul_le_mul_of_nonneg_left hT2_hi h_ω_nn
    linarith
  have h_strict : (3 / 2) * |ω''| * |η| ^ 3 * c * s < (1 / T2) * c * |η| * s := by
    have h_pos_fac : 0 < c * |η| * s := mul_pos (mul_pos hc_pos (abs_pos.mpr hη)) hs_pos
    have h_cmp : (3 / 2) * |ω''| * η ^ 2 < 1 / T2 := by
      rw [lt_div_iff₀ hT2_pos]; linarith
    calc
      (3 / 2) * |ω''| * |η| ^ 3 * c * s
        = ((3 / 2) * |ω''| * η ^ 2) * (c * |η| * s) := by rw [h_eta_abs]; ring
      _ < (1 / T2) * (c * |η| * s) := mul_lt_mul_of_pos_right h_cmp h_pos_fac
      _ = (1 / T2) * c * |η| * s := by ring
  rw [h_curv]
  exact lt_of_le_of_lt h_sum_le h_strict

/-- Long-time dispersion/nonlinearity dominance (`Case (b)`, line 1298): when
$\eta^2 |\omega''| T_2 > 2$, both the dispersive term and the cubic nonlinear term strictly
exceed the curvature term $\frac{i}{T_2} A$ at the soliton core $R = R_0$. -/
theorem longTime_curvature_dominated_by_soliton {ω'' γ η T2 : ℝ}
    (hω : ω'' < 0) (hγ : γ < 0) (hη : η ≠ 0) (hT2 : 0 < T2)
    (hlarge : 2 < η ^ 2 * |ω''| * T2) (R0 : ℝ) :
    ‖Complex.I / (T2 : ℂ) * brightSoliton1D ω'' γ η R0 R0 T2‖ <
      ‖((ω'' / 2 : ℝ) : ℂ) *
        deriv (fun r ↦ deriv (fun r' ↦ brightSoliton1D ω'' γ η R0 r' T2) r) R0‖ ∧
      ‖Complex.I / (T2 : ℂ) * brightSoliton1D ω'' γ η R0 R0 T2‖ <
        ‖(γ : ℂ) * ((‖brightSoliton1D ω'' γ η R0 R0 T2‖ ^ 2 : ℝ) : ℂ) *
          brightSoliton1D ω'' γ η R0 R0 T2‖ := by
  set c := Real.sqrt (|ω''| / |γ|)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hω.ne) (abs_pos.mpr hγ.ne))
  have h_curv : ‖Complex.I / (T2 : ℂ) * brightSoliton1D ω'' γ η R0 R0 T2‖ = (1 / T2) * c * |η| := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT2,
      brightSoliton1D_norm, sub_self, mul_zero, Real.cosh_zero, inv_one, mul_one]
    ring
  have h_disp : ‖((ω'' / 2 : ℝ) : ℂ) *
      deriv (fun r ↦ deriv (fun r' ↦ brightSoliton1D ω'' γ η R0 r' T2) r) R0‖ =
      (1 / 2) * |ω''| * η ^ 2 * (c * |η|) := by
    rw [brightSoliton1D_second_deriv_norm, sub_self, mul_zero, Real.cosh_zero, inv_one,
      show |(1 : ℝ) - 2 * 1 ^ 3| = 1 by norm_num, mul_one,
      show |η| ^ 3 = |η| ^ 2 * |η| by ring, sq_abs]
    change (1 / 2) * |ω''| * (η ^ 2 * |η|) * c = _
    ring
  have h_nl : ‖(γ : ℂ) * ((‖brightSoliton1D ω'' γ η R0 R0 T2‖ ^ 2 : ℝ) : ℂ) *
      brightSoliton1D ω'' γ η R0 R0 T2‖ = |ω''| * η ^ 2 * (c * |η|) := by
    rw [brightSoliton1D_nonlinear_norm hγ, sub_self, mul_zero, Real.cosh_zero, inv_one,
      one_pow, mul_one, show |η| ^ 3 = |η| ^ 2 * |η| by ring, sq_abs]
    change |ω''| * (η ^ 2 * |η|) * c = _
    ring
  have h_pos_fac : 0 < c * |η| := mul_pos hc_pos (abs_pos.mpr hη)
  have h_cmp1 : 1 / T2 < (1 / 2) * |ω''| * η ^ 2 := by
    rw [div_lt_iff₀ hT2]; linarith
  have h_cmp2 : 1 / T2 < |ω''| * η ^ 2 := by
    rw [div_lt_iff₀ hT2]; linarith
  rw [h_curv, h_disp, h_nl]
  exact ⟨by simpa [mul_assoc] using mul_lt_mul_of_pos_right h_cmp1 h_pos_fac,
    by simpa [mul_assoc] using mul_lt_mul_of_pos_right h_cmp2 h_pos_fac⟩

/-! ### Short-time curvature-dominated reduction (`AB`–`damp`, `sol1ds`) -/

/-- Short-time curvature-dominated profile $A(R, T_2) = \frac{T_0}{T_2} F(R)$ (`damp`,
line 1270). -/
@[expose] noncomputable def shortTimeDamped (T0 : ℝ) (F : ℝ → ℂ) (R T2 : ℝ) : ℂ :=
  ((T0 / T2 : ℝ) : ℂ) * F R

/-- Unfolding lemma for `shortTimeDamped`. -/
theorem shortTimeDamped_def :
    shortTimeDamped = fun T0 F R T2 ↦ ((T0 / T2 : ℝ) : ℂ) * F R :=
  rfl

/-- Evaluation lemma for `shortTimeDamped`. -/
@[simp]
theorem shortTimeDamped_apply (T0 : ℝ) (F : ℝ → ℂ) (R T2 : ℝ) :
    shortTimeDamped T0 F R T2 = ((T0 / T2 : ℝ) : ℂ) * F R :=
  rfl

/-- The profile $A(R, T_2) = (T_0/T_2) F(R)$ solves the curvature-dominated evolution equation
$\partial_{T_2} A + \frac{1}{T_2} A = 0$ (`AB`, line 1259) for every $T_2 \ne 0$. -/
theorem shortTimeDamped_solves_curvatureODE (T0 : ℝ) (F : ℝ → ℂ) (R : ℝ)
    {T2 : ℝ} (hT2 : T2 ≠ 0) :
    deriv (fun t ↦ shortTimeDamped T0 F R t) T2 +
      (1 / (T2 : ℂ)) * shortTimeDamped T0 F R T2 = 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ T0 / t) (-T0 / T2 ^ 2) T2 := by
    have hm := (hasDerivAt_inv hT2).const_mul T0
    have h_fn : (fun t : ℝ ↦ T0 * t⁻¹) = fun t ↦ T0 / t := funext fun t ↦ (div_eq_mul_inv T0 t).symm
    rw [h_fn] at hm
    convert hm using 1; ring
  have h_eq : (fun t ↦ shortTimeDamped T0 F R t) = fun t ↦ ((T0 / t : ℝ) : ℂ) * F R := rfl
  rw [h_eq, (hasDerivAt_ofReal_mul_const' h1 (F R)).deriv, shortTimeDamped_apply]
  have hT2c : (T2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT2
  push_cast; field_simp; ring

/-- Initial condition $A(R, T_0) = F(R)$ for `shortTimeDamped` when $T_0 \ne 0$. -/
theorem shortTimeDamped_initial {T0 : ℝ} (hT0 : T0 ≠ 0) (F : ℝ → ℂ) (R : ℝ) :
    shortTimeDamped T0 F R T0 = F R := by
  simp [shortTimeDamped_apply, div_self hT0]

/-- Algebraic $O(T_2^{-1})$ amplitude scaling of `shortTimeDamped`. -/
theorem shortTimeDamped_norm (T0 : ℝ) (F : ℝ → ℂ) (R T2 : ℝ) :
    ‖shortTimeDamped T0 F R T2‖ = |T0 / T2| * ‖F R‖ := by
  rw [shortTimeDamped_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Short-time damped bright soliton (`sol1ds`, line 1282, with the corrected initial soliton
phase at $T_2 = T_0$). -/
@[expose] noncomputable def shortTimeBrightSoliton (ω'' γ η R0 T0 R T2 : ℝ) : ℂ :=
  shortTimeDamped T0 (fun r ↦ brightSoliton1D ω'' γ η R0 r T0) R T2

/-- Unfolding lemma for `shortTimeBrightSoliton`. -/
theorem shortTimeBrightSoliton_def :
    shortTimeBrightSoliton = fun ω'' γ η R0 T0 R T2 ↦
      shortTimeDamped T0 (fun r ↦ brightSoliton1D ω'' γ η R0 r T0) R T2 :=
  rfl

/-- Evaluation lemma for `shortTimeBrightSoliton`. -/
@[simp]
theorem shortTimeBrightSoliton_apply (ω'' γ η R0 T0 R T2 : ℝ) :
    shortTimeBrightSoliton ω'' γ η R0 T0 R T2 =
      shortTimeDamped T0 (fun r ↦ brightSoliton1D ω'' γ η R0 r T0) R T2 :=
  rfl

/-- The short-time damped bright soliton solves $\partial_{T_2} A + \frac{1}{T_2} A = 0$ and
exhibits $O(T_2^{-1})$ amplitude decay. -/
theorem shortTimeBrightSoliton_curvatureODE_and_norm (ω'' γ η R0 : ℝ)
    {T0 T2 : ℝ} (hT0 : 0 < T0) (hT2 : 0 < T2) (R : ℝ) :
    deriv (fun t ↦ shortTimeBrightSoliton ω'' γ η R0 T0 R t) T2 +
      (1 / (T2 : ℂ)) * shortTimeBrightSoliton ω'' γ η R0 T0 R T2 = 0 ∧
      ‖shortTimeBrightSoliton ω'' γ η R0 T0 R T2‖ =
        (T0 / T2) * Real.sqrt (|ω''| / |γ|) * |η| * (Real.cosh (η * (R - R0)))⁻¹ := by
  refine ⟨shortTimeDamped_solves_curvatureODE T0 _ R hT2.ne', ?_⟩
  rw [shortTimeBrightSoliton_apply, shortTimeDamped_norm, brightSoliton1D_norm,
    abs_of_pos (div_pos hT0 hT2)]
  ring

/-- Short-time damped Peregrine profile (line 1287). -/
@[expose] noncomputable def shortTimePeregrineSoliton (ω'' γ η R0 T0 R T2 : ℝ) : ℂ :=
  shortTimeDamped T0 (fun r ↦ peregrineSoliton1D ω'' γ η R0 r T0) R T2

/-- Unfolding lemma for `shortTimePeregrineSoliton`. -/
theorem shortTimePeregrineSoliton_def :
    shortTimePeregrineSoliton = fun ω'' γ η R0 T0 R T2 ↦
      shortTimeDamped T0 (fun r ↦ peregrineSoliton1D ω'' γ η R0 r T0) R T2 :=
  rfl

/-- Evaluation lemma for `shortTimePeregrineSoliton`. -/
@[simp]
theorem shortTimePeregrineSoliton_apply (ω'' γ η R0 T0 R T2 : ℝ) :
    shortTimePeregrineSoliton ω'' γ η R0 T0 R T2 =
      shortTimeDamped T0 (fun r ↦ peregrineSoliton1D ω'' γ η R0 r T0) R T2 :=
  rfl

/-- The short-time damped Peregrine profile solves $\partial_{T_2} A + \frac{1}{T_2} A = 0$ and
exhibits $O(T_2^{-1})$ algebraic amplitude decay. -/
theorem shortTimePeregrineSoliton_curvatureODE_and_norm_le (ω'' γ η R0 : ℝ)
    {T0 T2 : ℝ} (hT0 : 0 < T0) (hT2 : 0 < T2) (R : ℝ) :
    deriv (fun t ↦ shortTimePeregrineSoliton ω'' γ η R0 T0 R t) T2 +
      (1 / (T2 : ℂ)) * shortTimePeregrineSoliton ω'' γ η R0 T0 R T2 = 0 ∧
      ‖shortTimePeregrineSoliton ω'' γ η R0 T0 R T2‖ ≤
        5 * (T0 / T2) * |η| * Real.sqrt (|ω''| / |γ|) := by
  refine ⟨shortTimeDamped_solves_curvatureODE T0 _ R hT2.ne', ?_⟩
  rw [shortTimePeregrineSoliton_apply, shortTimeDamped_norm, abs_of_pos (div_pos hT0 hT2)]
  have h_norm_sub := peregrineSoliton1D_algebraic_decay ω'' γ η R0 R T0
  set B := |η| * Real.sqrt (|ω''| / |γ|)
  have hB : 0 ≤ B := by positivity
  have hD_ge : (1 : ℝ) ≤
      Real.sqrt (1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T0) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (η * (R - R0)), sq_nonneg (η ^ 2 * |ω''| * T0)])
  have h_le4 : 4 * B /
      Real.sqrt (1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T0) ^ 2) ≤ 4 * B := by
    exact div_le_self (by positivity) hD_ge
  have h_pe_le : ‖peregrineSoliton1D ω'' γ η R0 R T0‖ ≤ 5 * B := by
    have := (abs_le.mp h_norm_sub).2
    linarith
  calc
    (T0 / T2) * ‖peregrineSoliton1D ω'' γ η R0 R T0‖ ≤ (T0 / T2) * (5 * B) := by gcongr
    _ = 5 * (T0 / T2) * |η| * Real.sqrt (|ω''| / |γ|) := by simp only [B]; ring

/-! ### Spherical NLS $L^2$-mass balance and long-time adiabatic soliton -/

/-- Pointwise continuity / $L^2$-density balance law for any differentiable solution of
`sphericalNLSOp ω'' γ A R T2 = 0` (`NLS`, line 765):
$$\partial_{T_2}\|A\|^2 = -\frac{2}{T_2}\|A\|^2 -
\omega''\partial_R\mathrm{Im}(\overline{A}\partial_R A).$$ -/
theorem sphericalNLS_normSq_time_deriv {ω'' γ : ℝ} {A : ℝ → ℝ → ℂ} {R T2 : ℝ}
    (hT2 : T2 ≠ 0)
    (h_pde : sphericalNLSOp ω'' γ A R T2 = 0)
    (ht : DifferentiableAt ℝ (fun t ↦ A R t) T2)
    (hr : ∀ r, DifferentiableAt ℝ (fun r' ↦ A r' T2) r)
    (hr2 : DifferentiableAt ℝ (fun r ↦ deriv (fun r' ↦ A r' T2) r) R) :
    HasDerivAt (fun t ↦ ‖A R t‖ ^ 2)
      (-(2 / T2) * ‖A R T2‖ ^ 2 -
        ω'' * deriv (fun r ↦ Complex.im (star (A r T2) * deriv (fun r' ↦ A r' T2) r)) R) T2 := by
  have h_flux_deriv : deriv (fun r ↦ Complex.im (star (A r T2) * deriv (fun r' ↦ A r' T2) r)) R =
      Complex.im (star (A R T2) * deriv (fun r ↦ deriv (fun r' ↦ A r' T2) r) R) := by
    have h_im := hasDerivAt_im_comp ((hasDerivAt_conj (hr R).hasDerivAt).mul hr2.hasDerivAt)
    have h_fn : (fun r ↦ Complex.im (((fun r' ↦ star (A r' T2)) *
        fun r' ↦ deriv (fun r'' ↦ A r'' T2) r') r)) =
        fun r ↦ Complex.im (star (A r T2) * deriv (fun r' ↦ A r' T2) r) := rfl
    rw [h_fn] at h_im
    rw [h_im.deriv, Complex.add_im]
    have h_re_term : Complex.im (star (deriv (fun r' ↦ A r' T2) R) *
        deriv (fun r' ↦ A r' T2) R) = 0 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
    rw [h_re_term, zero_add]
  have h_norm_deriv : HasDerivAt (fun t ↦ ‖A R t‖ ^ 2)
      (2 * Complex.re (star (A R T2) * deriv (fun t ↦ A R t) T2)) T2 := by
    have h_eq : (fun t ↦ ‖A R t‖ ^ 2) = fun t ↦ Complex.re (star (A R t) * A R t) := by
      ext t; rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h_eq]
    have h_prod := hasDerivAt_re_comp ((hasDerivAt_conj ht.hasDerivAt).mul ht.hasDerivAt)
    have h_fn : (fun t ↦ Complex.re (((fun s ↦ star (A R s)) * fun s ↦ A R s) t)) =
        fun t ↦ Complex.re (star (A R t) * A R t) := rfl
    rw [h_fn] at h_prod
    convert h_prod using 1
    rw [Complex.add_re]
    have h_symm : Complex.re (star (deriv (fun t ↦ A R t) T2) * A R T2) =
        Complex.re (star (A R T2) * deriv (fun t ↦ A R t) T2) := by
      rw [show star (deriv (fun t ↦ A R t) T2) * A R T2 =
        star (star (A R T2) * deriv (fun t ↦ A R t) T2) by simp [star_mul, mul_comm],
        Complex.star_def, Complex.conj_re]
    linarith
  have h_at : deriv (fun t ↦ A R t) T2 =
      -(1 / (T2 : ℂ)) * A R T2 +
        Complex.I * ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ A r' T2) r) R +
        Complex.I * (γ : ℂ) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ) * A R T2 := by
    have h_mul := congrArg (fun z ↦ -Complex.I * z) h_pde
    simp only [sphericalNLSOp_apply, mul_zero] at h_mul
    have hT2c : (T2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT2
    linear_combination
      h_mul + (deriv (fun t ↦ A R t) T2 + (1 / (T2 : ℂ)) * A R T2) * Complex.I_sq
  convert h_norm_deriv using 1
  rw [h_flux_deriv, h_at]
  have h_aa : star (A R T2) * A R T2 = ((‖A R T2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  set w := star (A R T2) * deriv (fun r ↦ deriv (fun r' ↦ A r' T2) r) R
  have h_expand : star (A R T2) *
      (-(1 / (T2 : ℂ)) * A R T2 +
        Complex.I * ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ A r' T2) r) R +
        Complex.I * (γ : ℂ) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ) * A R T2) =
      ((-(1 / T2) * ‖A R T2‖ ^ 2 : ℝ) : ℂ) +
        ((ω'' / 2 : ℝ) : ℂ) * (Complex.I * w) +
        ((γ * ‖A R T2‖ ^ 4 : ℝ) : ℂ) * Complex.I := by
    have h_real1 : ((-(1 / T2) * ‖A R T2‖ ^ 2 : ℝ) : ℂ) =
        -(1 / (T2 : ℂ)) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h_real2 : ((γ * ‖A R T2‖ ^ 4 : ℝ) : ℂ) =
        (γ : ℂ) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
    rw [h_real1, h_real2]
    linear_combination
      (-(1 / (T2 : ℂ)) + Complex.I * (γ : ℂ) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ)) * h_aa
  rw [h_expand, Complex.add_re, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.I_mul_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Spherical NLS $L^2$-mass balance on $\mathbb{R}$: for a spatially localized solution of
`sphericalNLSOp ω'' γ A R T2 = 0`, the spatial flux integrates to zero and
$\frac{d}{dT_2}\int_{\mathbb{R}}\|A(R, T_2)\|^2\,dR =
-\frac{2}{T_2}\int_{\mathbb{R}}\|A(R, T_2)\|^2\,dR$. -/
theorem sphericalNLS_real_line_mass_deriv {ω'' γ : ℝ} {A : ℝ → ℝ → ℂ} {T2 : ℝ}
    (hT2 : T2 ≠ 0)
    (h_pde : ∀ R, sphericalNLSOp ω'' γ A R T2 = 0)
    (ht : ∀ R, DifferentiableAt ℝ (fun t ↦ A R t) T2)
    (hr : ∀ R, DifferentiableAt ℝ (fun r ↦ A r T2) R)
    (hr2 : ∀ R, DifferentiableAt ℝ (fun r ↦ deriv (fun r' ↦ A r' T2) r) R)
    (h_int_mass : Integrable (fun R ↦ ‖A R T2‖ ^ 2))
    (h_int_flux : Integrable
      (fun R ↦ deriv (fun r ↦ Complex.im (star (A r T2) * deriv (fun r' ↦ A r' T2) r)) R))
    (h_vanish : Tendsto
      (fun R ↦ Complex.im (star (A R T2) * deriv (fun r ↦ A r T2) R)) (cocompact ℝ) (nhds 0))
    (h_leibniz : HasDerivAt (fun t ↦ ∫ R, ‖A R t‖ ^ 2)
      (∫ R, deriv (fun t ↦ ‖A R t‖ ^ 2) T2) T2) :
    HasDerivAt (fun t ↦ ∫ R, ‖A R t‖ ^ 2) (-(2 / T2) * ∫ R, ‖A R T2‖ ^ 2) T2 := by
  let F : ℝ → ℝ := fun R ↦ Complex.im (star (A R T2) * deriv (fun r ↦ A r T2) R)
  have hF_deriv : ∀ R, HasDerivAt F (deriv F R) R := fun R ↦
    (hasDerivAt_im_comp
      ((hasDerivAt_conj (hr R).hasDerivAt).mul (hr2 R).hasDerivAt)).differentiableAt.hasDerivAt
  have h_flux_zero : ∫ R, deriv F R = 0 := by
    rw [integral_of_hasDerivAt_of_tendsto hF_deriv h_int_flux
      (h_vanish.comp (tendsto_id.mono_left atBot_le_cocompact))
      (h_vanish.comp (tendsto_id.mono_left atTop_le_cocompact)), sub_self]
  have h_pt : (fun R ↦ deriv (fun t ↦ ‖A R t‖ ^ 2) T2) =
      fun R ↦ -(2 / T2) * ‖A R T2‖ ^ 2 - ω'' * deriv F R := funext fun R ↦
    (sphericalNLS_normSq_time_deriv hT2 (h_pde R) (ht R) hr (hr2 R)).deriv
  convert h_leibniz using 1
  rw [h_pt, integral_sub (h_int_mass.const_mul _) (h_int_flux.const_mul _),
    integral_const_mul, integral_const_mul, h_flux_zero, mul_zero, sub_zero]

/-- Integration of the spherical $L^2$-mass ODE $M'(T_2) = -\frac{2}{T_2} M(T_2)$ on
$T_2 > 0$: $M(T_2) = (T_0/T_2)^2 M(T_0)$. -/
theorem sphericalNLS_mass_decay {M : ℝ → ℝ}
    (hM : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt M (-(2 / t) * M t) t)
    {T0 T2 : ℝ} (hT0 : 0 < T0) (hT2 : 0 < T2) :
    M T2 = (T0 / T2) ^ 2 * M T0 := by
  have h_const : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s ↦ s ^ 2 * M s) 0 t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    convert (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).mul
      (hM t ht) using 1
    field_simp; ring
  have h_eq := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht ↦ (h_const t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (h_const t ht).deriv) hT2 hT0
  have hT2_ne : T2 ≠ 0 := hT2.ne'
  calc
    M T2 = (T2 ^ 2 * M T2) / T2 ^ 2 := by field_simp
    _ = (T0 ^ 2 * M T0) / T2 ^ 2 := by rw [h_eq]
    _ = (T0 / T2) ^ 2 * M T0 := by ring

private lemma integrable_inv_cosh_sq_shifted {η : ℝ} (hη : 0 < η) (R0 : ℝ) :
    Integrable (fun R ↦ (Real.cosh (η * (R - R0)))⁻¹ ^ 2) := by
  have h_dom : Integrable (fun R : ℝ ↦ (4 * Real.exp (2 * η * |R0|)) *
      Real.exp (-(2 * η * |R|))) :=
    (TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < 2 * η)).const_mul _
  have h_cont : Continuous (fun R : ℝ ↦ (Real.cosh (η * (R - R0)))⁻¹ ^ 2) :=
    ((Real.continuous_cosh.comp (continuous_const.mul (continuous_id.sub continuous_const))).inv₀
      (fun R ↦ (Real.cosh_pos _).ne')).pow 2
  refine h_dom.mono' h_cont.aestronglyMeasurable ?_
  filter_upwards with R
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h_inv := inv_cosh_le_two_exp' (u := R - R0) hη.le
  have h_tri : |R| ≤ |R - R0| + |R0| := by simpa [sub_add_cancel] using abs_add_le (R - R0) R0
  calc
    (Real.cosh (η * (R - R0)))⁻¹ ^ 2
      ≤ (2 * Real.exp (-(η * |R - R0|))) ^ 2 := by gcongr
    _ = 4 * Real.exp (-(2 * η * |R - R0|)) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    _ ≤ 4 * Real.exp (2 * η * |R0| - 2 * η * |R|) := by gcongr; nlinarith
    _ = 4 * Real.exp (2 * η * |R0|) * Real.exp (-(2 * η * |R|)) := by
      rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]

private lemma brightSoliton1D_normSq_eq {η : ℝ} (hη : 0 < η) (ω'' γ R0 T2 R : ℝ) :
    ‖brightSoliton1D ω'' γ η R0 R T2‖ ^ 2 =
      (|ω''| / |γ|) * η ^ 2 * (Real.cosh (η * (R - R0)))⁻¹ ^ 2 := by
  rw [brightSoliton1D_norm, abs_of_pos hη, mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg (abs_nonneg _) (abs_nonneg _))]

/-- Integrability of $\|A_{\mathrm{sol}}(R, T_2)\|^2$ on $\mathbb{R}$ for $\eta > 0$. -/
theorem brightSoliton1D_integrable_normSq {η : ℝ} (hη : 0 < η) (ω'' γ R0 T2 : ℝ) :
    Integrable (fun R ↦ ‖brightSoliton1D ω'' γ η R0 R T2‖ ^ 2) := by
  simp_rw [brightSoliton1D_normSq_eq hη]
  exact (integrable_inv_cosh_sq_shifted hη R0).const_mul _

/-- Exact $L^2$-mass of the 1D bright $\mathrm{sech}$ soliton for $\eta > 0$:
$$\int_{\mathbb{R}} \|A_{\mathrm{sol}}(R, T_2)\|^2\,dR = \frac{2|\omega''|}{|\gamma|}\eta.$$ -/
theorem brightSoliton1D_l2_mass {η : ℝ} (hη : 0 < η) (ω'' : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (R0 T2 : ℝ) :
    ∫ R, ‖brightSoliton1D ω'' γ η R0 R T2‖ ^ 2 = 2 * (|ω''| / |γ|) * η := by
  let F : ℝ → ℝ := fun R ↦ (1 / η) * Real.tanh (η * (R - R0))
  have hη_ne : η ≠ 0 := hη.ne'
  have hF_deriv : ∀ R, HasDerivAt F ((Real.cosh (η * (R - R0)))⁻¹ ^ 2) R := fun R ↦ by
    have h_t := ((Real.hasDerivAt_tanh (η * (R - R0))).comp R
      (hasDerivAt_affine' η R0 R)).const_mul (1 / η)
    have h_fn : (fun y ↦ 1 / η * (Real.tanh ∘ fun x ↦ η * (x - R0)) y) = F := rfl
    rw [h_fn] at h_t
    convert h_t using 1
    field_simp
  have h_lin_top : Tendsto (fun R ↦ η * (R - R0)) atTop atTop := by
    have h1 := (tendsto_id.atTop_add (tendsto_const_nhds (x := -R0))).const_mul_atTop hη
    convert h1 using 1; ext x; simp only [id]; ring
  have h_lin_bot : Tendsto (fun R ↦ η * (R - R0)) atBot atBot := by
    have h1 := (tendsto_id.atBot_add (tendsto_const_nhds (x := -R0))).const_mul_atBot hη
    convert h1 using 1; ext x; simp only [id]; ring
  have hF_top : Tendsto F atTop (nhds (1 / η)) := by
    simpa [F] using (Real.tendsto_tanh_atTop.comp h_lin_top).const_mul (1 / η)
  have hF_bot : Tendsto F atBot (nhds (-(1 / η))) := by
    rw [show (-(1 / η)) = (1 / η) * (-1) by ring]
    exact (Real.tendsto_tanh_atBot.comp h_lin_bot).const_mul (1 / η)
  have h_int_sech : ∫ R, (Real.cosh (η * (R - R0)))⁻¹ ^ 2 = 2 / η := by
    rw [integral_of_hasDerivAt_of_tendsto hF_deriv (integrable_inv_cosh_sq_shifted hη R0)
      hF_bot hF_top]; ring
  simp_rw [brightSoliton1D_normSq_eq hη]
  rw [integral_const_mul, h_int_sech]
  have hγ_abs : |γ| ≠ 0 := abs_ne_zero.mpr hγ
  field_simp [hη_ne, hγ_abs]

/-- Adiabatic amplitude law $\eta(T_2) = \eta_0 (T_0/T_2)^2$ (line 1310). -/
@[expose] noncomputable def adiabaticAmplitude (η0 T0 T2 : ℝ) : ℝ :=
  η0 * (T0 / T2) ^ 2

/-- Unfolding lemma for `adiabaticAmplitude`. -/
theorem adiabaticAmplitude_def :
    adiabaticAmplitude = fun η0 T0 T2 ↦ η0 * (T0 / T2) ^ 2 :=
  rfl

/-- Evaluation lemma for `adiabaticAmplitude`. -/
@[simp]
theorem adiabaticAmplitude_apply (η0 T0 T2 : ℝ) :
    adiabaticAmplitude η0 T0 T2 = η0 * (T0 / T2) ^ 2 :=
  rfl

/-- Equivalence between the spherical $L^2$-mass balance
$M_{\mathrm{sol}}(\eta(T_2)) = (T_0/T_2)^2 M_{\mathrm{sol}}(\eta_0)$ and the adiabatic
amplitude law $\eta(T_2) = \eta_0 (T_0/T_2)^2$ (line 1310). -/
theorem adiabatic_amplitude_law_of_mass_decay {ω'' γ : ℝ}
    (hω : ω'' ≠ 0) (hγ : γ ≠ 0) (T0 : ℝ) {T2 : ℝ} (hT2 : T2 ≠ 0) (η η0 : ℝ) :
    2 * (|ω''| / |γ|) * η = (T0 / T2) ^ 2 * (2 * (|ω''| / |γ|) * η0) ↔
      η = adiabaticAmplitude η0 T0 T2 := by
  have h_pref : 2 * (|ω''| / |γ|) ≠ 0 := by
    have := abs_pos.mpr hω; have := abs_pos.mpr hγ; positivity
  constructor
  · intro h
    apply mul_left_cancel₀ h_pref
    calc
      2 * (|ω''| / |γ|) * η = (T0 / T2) ^ 2 * (2 * (|ω''| / |γ|) * η0) := h
      _ = 2 * (|ω''| / |γ|) * adiabaticAmplitude η0 T0 T2 := by
        simp only [adiabaticAmplitude_apply]; field_simp [hT2]
  · intro h; rw [h, adiabaticAmplitude_apply]; field_simp [hT2]

/-- Accumulated adiabatic phase $-\frac{1}{2}|\omega''|\int_{T_0}^{T_2} \eta(s)^2\,ds =
-\frac{1}{6}|\omega''|\eta_0^2 T_0 (1 - (T_0/T_2)^3)$ (line 1319). -/
@[expose] noncomputable def adiabaticPhase (ω'' η0 T0 T2 : ℝ) : ℝ :=
  -(1 / 6) * |ω''| * η0 ^ 2 * T0 * (1 - (T0 / T2) ^ 3)

/-- Unfolding lemma for `adiabaticPhase`. -/
theorem adiabaticPhase_def :
    adiabaticPhase = fun ω'' η0 T0 T2 ↦ -(1 / 6) * |ω''| * η0 ^ 2 * T0 * (1 - (T0 / T2) ^ 3) :=
  rfl

/-- Evaluation lemma for `adiabaticPhase`. -/
@[simp]
theorem adiabaticPhase_apply (ω'' η0 T0 T2 : ℝ) :
    adiabaticPhase ω'' η0 T0 T2 = -(1 / 6) * |ω''| * η0 ^ 2 * T0 * (1 - (T0 / T2) ^ 3) :=
  rfl

/-- Derivative of `adiabaticPhase` with respect to $T_2$:
$\frac{d}{dT_2}\Phi_{\mathrm{ad}}(T_2) = -\frac{1}{2}|\omega''|\eta(T_2)^2$. -/
theorem adiabaticPhase_hasDerivAt (ω'' η0 T0 : ℝ) {T2 : ℝ} (hT2 : T2 ≠ 0) :
    HasDerivAt (adiabaticPhase ω'' η0 T0)
      (-(1 / 2) * |ω''| * adiabaticAmplitude η0 T0 T2 ^ 2) T2 := by
  have h_inv3 : HasDerivAt (fun t : ℝ ↦ (t ^ 3)⁻¹) (-3 * T2 ^ 2 / (T2 ^ 3) ^ 2) T2 := by
    convert (hasDerivAt_pow 3 T2).inv (pow_ne_zero 3 hT2) using 1; norm_num
  have h_eq : adiabaticPhase ω'' η0 T0 =
      fun t ↦ -(1 / 6) * |ω''| * η0 ^ 2 * T0 * (1 - T0 ^ 3 * (t ^ 3)⁻¹) := by
    ext t; simp only [adiabaticPhase_apply]; ring
  rw [h_eq]
  convert ((h_inv3.const_mul (T0 ^ 3)).const_sub 1).const_mul (-(1 / 6) * |ω''| * η0 ^ 2 * T0)
    using 1
  simp only [adiabaticAmplitude_apply]; field_simp; ring

/-- Exact FTC evaluation of the accumulated adiabatic phase integral on $[T_0, T_2]$ for
$0 < T_0 \le T_2$:
$-\frac{1}{2}|\omega''|\int_{T_0}^{T_2} \eta(s)^2\,ds =
-\frac{1}{6}|\omega''|\eta_0^2 T_0 (1 - (T_0/T_2)^3)$. -/
theorem adiabaticPhase_eq_integral (ω'' η0 : ℝ) {T0 T2 : ℝ} (hT0 : 0 < T0) (hT02 : T0 ≤ T2) :
    -(1 / 2) * |ω''| * ∫ s in T0..T2, adiabaticAmplitude η0 T0 s ^ 2 =
      adiabaticPhase ω'' η0 T0 T2 := by
  have h_mem : ∀ s ∈ Set.uIcc T0 T2, s ≠ 0 := by
    intro s hs; rw [Set.uIcc_of_le hT02] at hs; exact (lt_of_lt_of_le hT0 hs.1).ne'
  have h_deriv : ∀ s ∈ Set.uIcc T0 T2, HasDerivAt (adiabaticPhase ω'' η0 T0)
      (-(1 / 2) * |ω''| * adiabaticAmplitude η0 T0 s ^ 2) s := fun s hs ↦
    adiabaticPhase_hasDerivAt ω'' η0 T0 (h_mem s hs)
  have h_cont : ContinuousOn (fun s ↦ -(1 / 2) * |ω''| * adiabaticAmplitude η0 T0 s ^ 2)
      (Set.uIcc T0 T2) := by
    simp only [adiabaticAmplitude_apply]
    refine continuousOn_const.mul ((continuousOn_const.mul ?_).pow 2)
    exact (continuousOn_const.div₀ (continuousOn_id' _) h_mem).pow 2
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_cont.intervalIntegrable
  have h_at_T0 : adiabaticPhase ω'' η0 T0 T0 = 0 := by
    simp [adiabaticPhase_apply, div_self hT0.ne']
  rw [← intervalIntegral.integral_const_mul, h_ftc, h_at_T0, sub_zero]

/-- Long-time adiabatic spherical soliton (`sol3d`, line 1316). -/
@[expose] noncomputable def adiabaticSphericalSoliton (ω'' γ η0 R0 T0 R T2 : ℝ) : ℂ :=
  ((Real.sqrt (|ω''| / |γ|) * adiabaticAmplitude η0 T0 T2 *
      (Real.cosh (adiabaticAmplitude η0 T0 T2 * (R - R0)))⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((adiabaticPhase ω'' η0 T0 T2 : ℝ) : ℂ))

/-- Unfolding lemma for `adiabaticSphericalSoliton`. -/
theorem adiabaticSphericalSoliton_def :
    adiabaticSphericalSoliton = fun ω'' γ η0 R0 T0 R T2 ↦
      ((Real.sqrt (|ω''| / |γ|) * adiabaticAmplitude η0 T0 T2 *
          (Real.cosh (adiabaticAmplitude η0 T0 T2 * (R - R0)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((adiabaticPhase ω'' η0 T0 T2 : ℝ) : ℂ)) :=
  rfl

/-- Evaluation lemma for `adiabaticSphericalSoliton`. -/
@[simp]
theorem adiabaticSphericalSoliton_apply (ω'' γ η0 R0 T0 R T2 : ℝ) :
    adiabaticSphericalSoliton ω'' γ η0 R0 T0 R T2 =
      ((Real.sqrt (|ω''| / |γ|) * adiabaticAmplitude η0 T0 T2 *
          (Real.cosh (adiabaticAmplitude η0 T0 T2 * (R - R0)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((adiabaticPhase ω'' η0 T0 T2 : ℝ) : ℂ)) :=
  rfl

/-- Peak amplitude $O(T_2^{-2})$ decay of the adiabatic spherical soliton at $R = R_0$. -/
theorem adiabaticSphericalSoliton_peak_norm {η0 T0 T2 : ℝ}
    (hη0 : 0 ≤ η0) (hT0 : 0 < T0) (hT2 : 0 < T2) (ω'' γ R0 : ℝ) :
    ‖adiabaticSphericalSoliton ω'' γ η0 R0 T0 R0 T2‖ =
      Real.sqrt (|ω''| / |γ|) * η0 * (T0 / T2) ^ 2 := by
  have h_div_nonneg : 0 ≤ (T0 / T2) ^ 2 := by positivity
  rw [adiabaticSphericalSoliton_apply, norm_mul,
    show Complex.exp (Complex.I * (adiabaticPhase ω'' η0 T0 T2 : ℂ)) =
      Complex.exp ((adiabaticPhase ω'' η0 T0 T2 : ℂ) * Complex.I) by rw [mul_comm],
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp only [sub_self, mul_zero, Real.cosh_zero, inv_one, mul_one, adiabaticAmplitude_apply]
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hη0,
    abs_of_nonneg h_div_nonneg]
  ring

/-- Instantaneous $L^2$-mass of the adiabatic spherical soliton at $T_2 > 0$. -/
theorem adiabaticSphericalSoliton_l2_mass {η0 T0 T2 : ℝ}
    (hη0 : 0 < η0) (hT0 : 0 < T0) (hT2 : 0 < T2) (ω'' : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (R0 : ℝ) :
    ∫ R, ‖adiabaticSphericalSoliton ω'' γ η0 R0 T0 R T2‖ ^ 2 =
      2 * (|ω''| / |γ|) * adiabaticAmplitude η0 T0 T2 := by
  have h_eq : ∀ R, ‖adiabaticSphericalSoliton ω'' γ η0 R0 T0 R T2‖ =
      ‖brightSoliton1D ω'' γ (adiabaticAmplitude η0 T0 T2) R0 R T2‖ := by
    intro R
    rw [adiabaticSphericalSoliton_apply, brightSoliton1D_norm, norm_mul,
      Complex.norm_real, Real.norm_eq_abs,
      show Complex.exp (Complex.I * (adiabaticPhase ω'' η0 T0 T2 : ℂ)) =
        Complex.exp ((adiabaticPhase ω'' η0 T0 T2 : ℂ) * Complex.I) by rw [mul_comm],
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hη_pos : 0 < adiabaticAmplitude η0 T0 T2 := by
      rw [adiabaticAmplitude_apply]; positivity
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hη_pos,
      abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
  have h_sq : (fun R ↦ ‖adiabaticSphericalSoliton ω'' γ η0 R0 T0 R T2‖ ^ 2) =
      fun R ↦ ‖brightSoliton1D ω'' γ (adiabaticAmplitude η0 T0 T2) R0 R T2‖ ^ 2 :=
    funext fun R ↦ by rw [h_eq R]
  rw [h_sq]
  exact brightSoliton1D_l2_mass (by rw [adiabaticAmplitude_apply]; positivity) ω'' hγ R0 T2

/-- The adiabatic spherical soliton satisfies the exact $L^2$-mass decay ODE
$M'(T_2) = -\frac{2}{T_2} M(T_2)$ and scaling $M(T_2) = (T_0/T_2)^2 M(T_0)$. -/
theorem adiabaticSphericalSoliton_l2_mass_decay {η0 T0 T2 : ℝ}
    (hη0 : 0 < η0) (hT0 : 0 < T0) (hT2 : 0 < T2) (ω'' : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (R0 : ℝ) :
    HasDerivAt (fun t ↦ ∫ R, ‖adiabaticSphericalSoliton ω'' γ η0 R0 T0 R t‖ ^ 2)
      (-(2 / T2) * ∫ R, ‖adiabaticSphericalSoliton ω'' γ η0 R0 T0 R T2‖ ^ 2) T2 ∧
      ∫ R, ‖adiabaticSphericalSoliton ω'' γ η0 R0 T0 R T2‖ ^ 2 =
        (T0 / T2) ^ 2 * ∫ R, ‖adiabaticSphericalSoliton ω'' γ η0 R0 T0 R T0‖ ^ 2 := by
  let M : ℝ → ℝ := fun t ↦ ∫ R, ‖adiabaticSphericalSoliton ω'' γ η0 R0 T0 R t‖ ^ 2
  have hM_ode : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt M (-(2 / t) * M t) t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have h_eq : Set.EqOn M (fun s ↦ 2 * (|ω''| / |γ|) * η0 * T0 ^ 2 * (s ^ 2)⁻¹)
        (Set.Ioi (0 : ℝ)) := by
      intro s hs
      change ∫ R, ‖adiabaticSphericalSoliton ω'' γ η0 R0 T0 R s‖ ^ 2 = _
      rw [adiabaticSphericalSoliton_l2_mass hη0 hT0 hs ω'' hγ R0, adiabaticAmplitude_apply]
      ring
    have h_inv : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-2 * t / (t ^ 2) ^ 2) t := by
      convert (hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht_pos.ne') using 1; norm_num
    have h_d := h_inv.const_mul (2 * (|ω''| / |γ|) * η0 * T0 ^ 2)
    have h_congr := h_d.congr_of_eventuallyEq (h_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht))
    refine h_congr.congr_deriv ?_
    rw [h_eq ht]
    field_simp [ht_pos.ne']
  refine ⟨hM_ode T2 hT2, sphericalNLS_mass_decay hM_ode hT0 hT2⟩

/-- Printed phase integral in Equation (`sol3d`) (`fluid14.tex`, line 1319) reading the unprimed
integrand $T_2$ literally as a constant in $T_2'$. -/
@[expose] noncomputable def paperAdiabaticPhase (ω'' η0 T0 T2 : ℝ) : ℝ :=
  |ω''| * ∫ _s in T0..T2, adiabaticAmplitude η0 T0 T2 ^ 2

/-- Unfolding lemma for `paperAdiabaticPhase`. -/
theorem paperAdiabaticPhase_def :
    paperAdiabaticPhase = fun ω'' η0 T0 T2 ↦
      |ω''| * ∫ _s in T0..T2, adiabaticAmplitude η0 T0 T2 ^ 2 :=
  rfl

/-- Evaluation lemma for `paperAdiabaticPhase`. -/
@[simp]
theorem paperAdiabaticPhase_apply (ω'' η0 T0 T2 : ℝ) :
    paperAdiabaticPhase ω'' η0 T0 T2 =
      |ω''| * ∫ _s in T0..T2, adiabaticAmplitude η0 T0 T2 ^ 2 :=
  rfl

/-- Erratum for Equation (`sol3d`) (`fluid14.tex`, line 1319), recording both discrepancies:
(1) reading the unprimed $T_2$ in the integrand literally yields
$|\omega''|(T_2 - T_0)\eta_0^2(T_0/T_2)^4$, which differs strictly from the primed integral
$|\omega''|\int_{T_0}^{T_2}\eta(s)^2\,ds$ for $0 < T_0 < T_2$; and
(2) the prefactor $+|\omega''|$ yields the opposite sign and twice the magnitude of the exact
adiabatic phase `adiabaticPhase`, leaving the same frozen-$\eta$ 1D NLS phase mismatch
$-\frac{3}{2}\eta(T_2)^2|\omega''|$ as `erratum_eq_sol1d_phase_residual`. -/
theorem erratum_eq_sol3d_phase_factor {ω'' η0 T0 T2 : ℝ}
    (hω : ω'' ≠ 0) (hη0 : η0 ≠ 0) (hT0 : 0 < T0) (hT02 : T0 < T2) :
    paperAdiabaticPhase ω'' η0 T0 T2 = |ω''| * (T2 - T0) * adiabaticAmplitude η0 T0 T2 ^ 2 ∧
      paperAdiabaticPhase ω'' η0 T0 T2 ≠
        |ω''| * ∫ s in T0..T2, adiabaticAmplitude η0 T0 s ^ 2 ∧
      |ω''| * ∫ s in T0..T2, adiabaticAmplitude η0 T0 s ^ 2 =
        -2 * adiabaticPhase ω'' η0 T0 T2 ∧
      |ω''| * ∫ s in T0..T2, adiabaticAmplitude η0 T0 s ^ 2 ≠
        adiabaticPhase ω'' η0 T0 T2 := by
  have hT2_pos : 0 < T2 := lt_trans hT0 hT02
  have h_lit : paperAdiabaticPhase ω'' η0 T0 T2 =
      |ω''| * (T2 - T0) * adiabaticAmplitude η0 T0 T2 ^ 2 := by
    rw [paperAdiabaticPhase_apply, intervalIntegral.integral_const, smul_eq_mul]; ring
  have h_int_pos : |ω''| * ∫ s in T0..T2, adiabaticAmplitude η0 T0 s ^ 2 =
      -2 * adiabaticPhase ω'' η0 T0 T2 := by
    have h_ftc := adiabaticPhase_eq_integral ω'' η0 hT0 hT02.le
    linarith
  have h_ad_neg : adiabaticPhase ω'' η0 T0 T2 < 0 := by
    rw [adiabaticPhase_apply]
    have h_abs : 0 < |ω''| := abs_pos.mpr hω
    have h_eta : 0 < η0 ^ 2 := sq_pos_of_ne_zero hη0
    have h_ratio : (T0 / T2) ^ 3 < 1 :=
      pow_lt_one₀ (div_pos hT0 hT2_pos).le ((div_lt_one hT2_pos).mpr hT02) (by norm_num)
    have h_sub : 0 < 1 - (T0 / T2) ^ 3 := sub_pos.mpr h_ratio
    nlinarith [mul_pos (mul_pos (mul_pos h_abs h_eta) hT0) h_sub]
  have h_lit_ne : paperAdiabaticPhase ω'' η0 T0 T2 ≠
      |ω''| * ∫ s in T0..T2, adiabaticAmplitude η0 T0 s ^ 2 := by
    rw [h_lit, h_int_pos, adiabaticPhase_apply, adiabaticAmplitude_apply]
    set x := T0 / T2
    have hx_pos : 0 < x := div_pos hT0 hT2_pos
    have hx_lt1 : x < 1 := (div_lt_one hT2_pos).mpr hT02
    have hx2_lt1 : x ^ 2 < 1 := by nlinarith
    have h_poly : 3 * x ^ 3 < 1 + x + x ^ 2 := by nlinarith
    have h_diff : (T2 - T0) * (T0 / T2) ^ 4 < (1 / 3) * T0 * (1 - (T0 / T2) ^ 3) := by
      have h1 : (T2 - T0) * (T0 / T2) ^ 4 = T0 * (1 - x) * x ^ 3 := by
        simp only [x]; field_simp [hT0.ne', hT2_pos.ne']
      have h2 : (1 / 3 : ℝ) * T0 * (1 - x ^ 3) = T0 * (1 - x) * ((1 + x + x ^ 2) / 3) := by ring
      rw [h1, show (1 / 3 : ℝ) * T0 * (1 - (T0 / T2) ^ 3) = (1 / 3) * T0 * (1 - x ^ 3) from rfl,
        h2]
      have h_pref : 0 < T0 * (1 - x) := mul_pos hT0 (sub_pos.mpr hx_lt1)
      nlinarith
    have h_pref2 : 0 < |ω''| * η0 ^ 2 := mul_pos (abs_pos.mpr hω) (sq_pos_of_ne_zero hη0)
    have h_eq1 : |ω''| * (T2 - T0) * (η0 * (T0 / T2) ^ 2) ^ 2 =
        (|ω''| * η0 ^ 2) * ((T2 - T0) * (T0 / T2) ^ 4) := by ring
    have h_eq2 : -2 * (-(1 / 6) * |ω''| * η0 ^ 2 * T0 * (1 - (T0 / T2) ^ 3)) =
        (|ω''| * η0 ^ 2) * ((1 / 3) * T0 * (1 - (T0 / T2) ^ 3)) := by ring
    rw [h_eq1, h_eq2]
    exact (mul_lt_mul_of_pos_left h_diff h_pref2).ne
  refine ⟨h_lit, h_lit_ne, h_int_pos, ?_⟩
  rw [h_int_pos]
  linarith

end Papers.arxiv_2312_16577
