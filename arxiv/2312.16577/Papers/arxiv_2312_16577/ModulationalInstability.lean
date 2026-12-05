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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2312_16577.SphericalNLSDerivation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear Modulational Instability in Self-Gravitating Spherical Fluids

Formalization of the first half of Section 4 of G. N. Koutsokostas, S. Sypsas, O. Evnin, T. P.
Horikis, and D. J. Frantzeskakis, *Nonlinear instability and solitons in a self-gravitating fluid*,
`arXiv:2312.16577v1` (compiled source `fluid14.tex`, Section 4, lines 800–973), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16577.sphericalNLSOp`,
  `Papers.arxiv_2312_16577.sphericalNLSEq_iff_sphericalNLSOp`,
  `Papers.arxiv_2312_16577.conformalAmplitude`,
  `Papers.arxiv_2312_16577.timeDependentNLS1DOp`,
  `Papers.arxiv_2312_16577.sphericalNLS_iff_timeDependentNLS1D`,
  `Papers.arxiv_2312_16577.tendsto_effectiveNonlinearity_atTop`: conformal amplitude rescaling
  $A(R, T_2) = (T_0/T_2)\Psi(R, T_2)$ (`metasx`) reducing the spherical NLS (`NLS`) to the 1D NLS
  with decaying nonlinearity $\gamma(k)(T_0/T_2)^2 \to 0$ (`1DNLSb`).
- `Papers.arxiv_2312_16577.cwBackground`, `Papers.arxiv_2312_16577.cwPhase`,
  `Papers.arxiv_2312_16577.cwBackground_solves_timeDependentNLS1D_iff`: spatially homogeneous
  continuous-wave background $\Psi_b(T_2) = \Psi_0 e^{i\Theta(T_2)}$ (`bg`) and its nonlinear
  frequency shift $d\Theta/dT_2 = \gamma(k)\Psi_0^2(T_0/T_2)^2$ (`dtheta`).
- `Papers.arxiv_2312_16577.linearizedPerturbOp`, `Papers.arxiv_2312_16577.lp1Op`,
  `Papers.arxiv_2312_16577.lp2Op`, `Papers.arxiv_2312_16577.tdBOp`,
  `Papers.arxiv_2312_16577.lp1_lp2_implies_tdB`: linearization (`dpsi`), real/imaginary system
  (`lp1`–`lp2`), and fourth-order PDE (`tdB`) for $\delta\Psi_r$.
- `Papers.arxiv_2312_16577.criticalWavenumberSq`, `Papers.arxiv_2312_16577.modulationFreqSq`,
  `Papers.arxiv_2312_16577.fourierMode_tdB_iff_ode`,
  `Papers.arxiv_2312_16577.fourierMode_complex_tdB_iff_ode`: time-dependent mode ODE (`2ndovc`)
  and dispersion relation $\Omega^2(T_2) = \frac{1}{4}(\omega''(k))^2 K^2 (K^2 - K_c^2(T_2))$
  (`igr`).
- `Papers.arxiv_2312_16577.modulationFreqSq_neg_iff`,
  `Papers.arxiv_2312_16577.nonlinearInstabilityBand_iff`: modulational instability condition
  (`MIcond`) and nonlinear extension of the Jeans instability band to $1 < |k| < \alpha$ (`extens`)
  with $\alpha = \frac{1}{4}\sqrt{21 + \sqrt{57}} \in (1.33, 1.35)$.

## Source correspondence

- Equations `metasx` (line 814) and `1DNLSb` (lines 823–834): `conformalAmplitude`,
  `timeDependentNLS1DOp`, `sphericalNLSEq_iff_sphericalNLSOp`,
  `sphericalNLS_iff_timeDependentNLS1D`, `tendsto_effectiveNonlinearity_atTop`.
- Equations `bg` (line 840) and `dtheta` (line 849): `cwBackground`, `cwPhase`,
  `cwPhase_hasDerivAt`, `cwBackground_solves_timeDependentNLS1D_iff`, `cwBackground_cwPhase_solves`.
- Equations `dpsi` (line 865), `lp1`–`lp2` (lines 877–885), and `tdB` (line 894):
  `linearizedPerturbOp`, `timeDependentNLS1DOp_cwPerturb`, `lp1Op`, `lp2Op`,
  `linearizedPerturbOp_iff_lp1_lp2`, `tdBOp`, `lp1_lp2_implies_tdB`.
- Equations `2ndovc` (lines 905, 911) and `igr` (line 942): `criticalWavenumberSq`,
  `modulationFreqSq`, `fourierMode_tdB_iff_ode`, `fourierMode_complex_tdB_iff_ode`.
- Equations `MIcond` (line 953) and `extens` (line 964):
  `modulationFreqSq_neg_iff`, `omegaSecondDeriv_neg_of_one_lt_abs`,
  `gammaCoeff_neg_iff_of_one_lt_abs`, `nonlinearInstabilityBand_iff`.
-/

public section

namespace Papers.arxiv_2312_16577

open Filter Topology

/-! ### Conformal transformation from spherical NLS to time-dependent 1D NLS -/

/-- Spherical NLS differential operator
$i \partial_{T_2} A + \frac{i}{T_2} A + \frac{1}{2}\omega'' \partial_R^2 A + \gamma |A|^2 A$
(`NLS`, line 765). -/
@[expose] noncomputable def sphericalNLSOp (ω'' γ : ℝ) (A : ℝ → ℝ → ℂ) (R T2 : ℝ) : ℂ :=
  Complex.I * deriv (fun t ↦ A R t) T2 +
    Complex.I / (T2 : ℂ) * A R T2 +
    ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ A r' T2) r) R +
    (γ : ℂ) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ) * A R T2

/-- Unfolding lemma for `sphericalNLSOp`. -/
theorem sphericalNLSOp_def :
    sphericalNLSOp = fun (ω'' γ : ℝ) (A : ℝ → ℝ → ℂ) (R T2 : ℝ) ↦
      Complex.I * deriv (fun t ↦ A R t) T2 +
        Complex.I / (T2 : ℂ) * A R T2 +
        ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ A r' T2) r) R +
        (γ : ℂ) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ) * A R T2 :=
  rfl

/-- Evaluation lemma for `sphericalNLSOp`. -/
@[simp]
theorem sphericalNLSOp_apply (ω'' γ : ℝ) (A : ℝ → ℝ → ℂ) (R T2 : ℝ) :
    sphericalNLSOp ω'' γ A R T2 =
      Complex.I * deriv (fun t ↦ A R t) T2 +
        Complex.I / (T2 : ℂ) * A R T2 +
        ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ A r' T2) r) R +
        (γ : ℂ) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ) * A R T2 :=
  rfl

/-- Equivalence between `SphericalNLSEq k A` (Section 3.5) and `sphericalNLSOp` vanishing
for all $T_2 \ne 0$ (`NLS`, line 765). -/
theorem sphericalNLSEq_iff_sphericalNLSOp (k : ℝ) (A : ℝ → ℝ → ℂ) :
    SphericalNLSEq k A ↔
      ∀ R T2, T2 ≠ 0 → sphericalNLSOp (omegaSecondDeriv k) (gammaCoeff k) A R T2 = 0 := by
  simp [sphericalNLSEq_iff, sphericalNLSResidual_apply, sphericalNLSOp_apply]

/-- Time-dependent 1D NLS differential operator
$i \partial_{T_2} \Psi + \frac{1}{2}\omega'' \partial_R^2 \Psi + \gamma \frac{T_0^2}{T_2^2}
|\Psi|^2 \Psi$ (`1DNLSb`, line 823). -/
@[expose] noncomputable def timeDependentNLS1DOp (ω'' γ T0 : ℝ) (Ψ : ℝ → ℝ → ℂ) (R T2 : ℝ) : ℂ :=
  Complex.I * deriv (fun t ↦ Ψ R t) T2 +
    ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ Ψ r' T2) r) R +
    (γ : ℂ) * (((T0 / T2) ^ 2 : ℝ) : ℂ) * ((‖Ψ R T2‖ ^ 2 : ℝ) : ℂ) * Ψ R T2

/-- Unfolding lemma for `timeDependentNLS1DOp`. -/
theorem timeDependentNLS1DOp_def :
    timeDependentNLS1DOp = fun (ω'' γ T0 : ℝ) (Ψ : ℝ → ℝ → ℂ) (R T2 : ℝ) ↦
      Complex.I * deriv (fun t ↦ Ψ R t) T2 +
        ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ Ψ r' T2) r) R +
        (γ : ℂ) * (((T0 / T2) ^ 2 : ℝ) : ℂ) * ((‖Ψ R T2‖ ^ 2 : ℝ) : ℂ) * Ψ R T2 :=
  rfl

/-- Evaluation lemma for `timeDependentNLS1DOp`. -/
@[simp]
theorem timeDependentNLS1DOp_apply (ω'' γ T0 : ℝ) (Ψ : ℝ → ℝ → ℂ) (R T2 : ℝ) :
    timeDependentNLS1DOp ω'' γ T0 Ψ R T2 =
      Complex.I * deriv (fun t ↦ Ψ R t) T2 +
        ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ Ψ r' T2) r) R +
        (γ : ℂ) * (((T0 / T2) ^ 2 : ℝ) : ℂ) * ((‖Ψ R T2‖ ^ 2 : ℝ) : ℂ) * Ψ R T2 :=
  rfl

/-- Amplitude rescaling $A(R, T_2) = \frac{T_0}{T_2}\Psi(R, T_2)$ (`metasx`, line 814). -/
@[expose] noncomputable def conformalAmplitude (T0 : ℝ) (Ψ : ℝ → ℝ → ℂ) (R T2 : ℝ) : ℂ :=
  ((T0 / T2 : ℝ) : ℂ) * Ψ R T2

/-- Unfolding lemma for `conformalAmplitude`. -/
theorem conformalAmplitude_def :
    conformalAmplitude = fun T0 Ψ R T2 ↦ ((T0 / T2 : ℝ) : ℂ) * Ψ R T2 :=
  rfl

/-- Evaluation lemma for `conformalAmplitude`. -/
@[simp]
theorem conformalAmplitude_apply (T0 : ℝ) (Ψ : ℝ → ℝ → ℂ) (R T2 : ℝ) :
    conformalAmplitude T0 Ψ R T2 = ((T0 / T2 : ℝ) : ℂ) * Ψ R T2 :=
  rfl

private lemma hasDerivAt_ofReal_div_self (T0 T2 : ℝ) (hT2 : T2 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((T0 / t : ℝ) : ℂ)) (((-(T0 / T2 ^ 2) : ℝ) : ℂ)) T2 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ T0 / t) (-(T0 / T2 ^ 2)) T2 := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hT2).const_mul T0)
  exact h1.ofReal_comp

private lemma deriv_const_mul_complex (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun r ↦ c * f r) x = c * deriv f x := by
  have h : (fun r ↦ c * f r) = c • f := rfl
  rw [h, deriv_const_smul_field, smul_eq_mul]

/-- Exact operator transformation under $A(R, T_2) = (T_0/T_2)\Psi(R, T_2)$: the curvature term
$\frac{i}{T_2}A$ cancels $\partial_{T_2}(T_0/T_2)$, yielding
$\mathcal{L}_{\mathrm{sph}}[A] = \frac{T_0}{T_2}\mathcal{L}_{1\mathrm{D}}(T_2)[\Psi]$ (`1DNLSb`,
line 823). -/
theorem sphericalNLSOp_conformalAmplitude {T2 : ℝ} (hT2 : T2 ≠ 0)
    (ω'' γ T0 : ℝ) {Ψ : ℝ → ℝ → ℂ} {R : ℝ} (hΨt : DifferentiableAt ℝ (Ψ R) T2) :
    sphericalNLSOp ω'' γ (conformalAmplitude T0 Ψ) R T2 =
      ((T0 / T2 : ℝ) : ℂ) * timeDependentNLS1DOp ω'' γ T0 Ψ R T2 := by
  have ht : deriv (fun t ↦ conformalAmplitude T0 Ψ R t) T2 =
      ((-(T0 / T2 ^ 2) : ℝ) : ℂ) * Ψ R T2 +
        ((T0 / T2 : ℝ) : ℂ) * deriv (fun t ↦ Ψ R t) T2 :=
    ((hasDerivAt_ofReal_div_self T0 T2 hT2).mul hΨt.hasDerivAt).deriv
  have hr2 : deriv (fun r ↦ deriv (fun r' ↦ conformalAmplitude T0 Ψ r' T2) r) R =
      ((T0 / T2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ Ψ r' T2) r) R := by
    have h1 : (fun r ↦ deriv (fun r' ↦ conformalAmplitude T0 Ψ r' T2) r) =
        fun r ↦ ((T0 / T2 : ℝ) : ℂ) * deriv (fun r' ↦ Ψ r' T2) r :=
      funext fun r ↦ deriv_const_mul_complex _ (fun r' ↦ Ψ r' T2) r
    rw [h1, deriv_const_mul_complex]
  have hnorm : ‖conformalAmplitude T0 Ψ R T2‖ ^ 2 = (T0 / T2) ^ 2 * ‖Ψ R T2‖ ^ 2 := by
    rw [conformalAmplitude_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [sphericalNLSOp_apply, timeDependentNLS1DOp_apply, ht, hr2, hnorm, conformalAmplitude_apply]
  have hT2_c : (T2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT2
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul]
  field_simp [hT2_c]
  ring

/-- Equivalence of the spherical NLS (`NLS`) and the time-dependent 1D NLS (`1DNLSb`) under
$A(R, T_2) = (T_0/T_2)\Psi(R, T_2)$ when $T_0 \ne 0$ and $T_2 \ne 0$. -/
theorem sphericalNLS_iff_timeDependentNLS1D {T0 T2 : ℝ} (hT0 : T0 ≠ 0) (hT2 : T2 ≠ 0)
    (ω'' γ : ℝ) {Ψ : ℝ → ℝ → ℂ} {R : ℝ} (hΨt : DifferentiableAt ℝ (Ψ R) T2) :
    sphericalNLSOp ω'' γ (conformalAmplitude T0 Ψ) R T2 = 0 ↔
      timeDependentNLS1DOp ω'' γ T0 Ψ R T2 = 0 := by
  rw [sphericalNLSOp_conformalAmplitude hT2 ω'' γ T0 hΨt, mul_eq_zero, Complex.ofReal_eq_zero,
    div_eq_zero_iff]
  simp [hT0, hT2]

/-- Asymptotic linearization of `1DNLSb` (lines 831–834): the effective nonlinearity coefficient
$\gamma (T_0 / T_2)^2$ vanishes as $T_2 \to +\infty$. -/
theorem tendsto_effectiveNonlinearity_atTop (γ T0 : ℝ) :
    Tendsto (fun T2 : ℝ ↦ γ * (T0 / T2) ^ 2) atTop (nhds 0) := by
  have h : Tendsto (fun T2 : ℝ ↦ T0 / T2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (h.pow 2).const_mul γ

/-! ### Spatially homogeneous continuous-wave background -/

/-- Spatially homogeneous continuous-wave background $\Psi_b(R, T_2) = \Psi_0 \exp(i\Theta(T_2))$
(`bg`, line 840). -/
@[expose] noncomputable def cwBackground (Ψ₀ : ℝ) (Θ : ℝ → ℝ) (_R T2 : ℝ) : ℂ :=
  (Ψ₀ : ℂ) * Complex.exp (Complex.I * (Θ T2 : ℂ))

/-- Unfolding lemma for `cwBackground`. -/
theorem cwBackground_def :
    cwBackground = fun (Ψ₀ : ℝ) (Θ : ℝ → ℝ) (_R T2 : ℝ) ↦
      (Ψ₀ : ℂ) * Complex.exp (Complex.I * (Θ T2 : ℂ)) :=
  rfl

/-- Evaluation lemma for `cwBackground`. -/
@[simp]
theorem cwBackground_apply (Ψ₀ : ℝ) (Θ : ℝ → ℝ) (R T2 : ℝ) :
    cwBackground Ψ₀ Θ R T2 = (Ψ₀ : ℂ) * Complex.exp (Complex.I * (Θ T2 : ℂ)) :=
  rfl

/-- Explicit phase evolution $\Theta(T_2) = \gamma \Psi_0^2 T_0 (1 - T_0 / T_2)$ solving
$d\Theta/dT_2 = \gamma \Psi_0^2 (T_0/T_2)^2$ (`dtheta`, line 849) with $\Theta(T_0) = 0$. -/
@[expose] noncomputable def cwPhase (γ Ψ₀ T0 T2 : ℝ) : ℝ :=
  γ * Ψ₀ ^ 2 * T0 * (1 - T0 / T2)

/-- Unfolding lemma for `cwPhase`. -/
theorem cwPhase_def :
    cwPhase = fun (γ Ψ₀ T0 T2 : ℝ) ↦ γ * Ψ₀ ^ 2 * T0 * (1 - T0 / T2) :=
  rfl

/-- Evaluation lemma for `cwPhase`. -/
@[simp]
theorem cwPhase_apply (γ Ψ₀ T0 T2 : ℝ) :
    cwPhase γ Ψ₀ T0 T2 = γ * Ψ₀ ^ 2 * T0 * (1 - T0 / T2) :=
  rfl

/-- Derivative of `cwPhase`: $\frac{d\Theta}{dT_2} = \gamma \Psi_0^2 \frac{T_0^2}{T_2^2}$
(`dtheta`, line 849). -/
theorem cwPhase_hasDerivAt (γ Ψ₀ T0 : ℝ) {T2 : ℝ} (hT2 : T2 ≠ 0) :
    HasDerivAt (cwPhase γ Ψ₀ T0) (γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2) T2 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - T0 / t) (T0 / T2 ^ 2) T2 := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ T0 / t) (-(T0 / T2 ^ 2)) T2 := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv hT2).const_mul T0)
    convert (hasDerivAt_const T2 (1 : ℝ)).sub hdiv using 1
    ring
  change HasDerivAt (fun t : ℝ ↦ (γ * Ψ₀ ^ 2 * T0) * (1 - T0 / t)) _ T2
  convert h1.const_mul (γ * Ψ₀ ^ 2 * T0) using 1
  ring

private lemma hasDerivAt_exp_I_comp {Θ : ℝ → ℝ} {dΘ T2 : ℝ} (hΘ : HasDerivAt Θ dΘ T2) :
    HasDerivAt (fun t ↦ Complex.exp (Complex.I * (Θ t : ℂ)))
      (Complex.I * (dΘ : ℂ) * Complex.exp (Complex.I * (Θ T2 : ℂ))) T2 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (Θ t : ℂ)) (Complex.I * (dΘ : ℂ)) T2 :=
    hΘ.ofReal_comp.const_mul Complex.I
  simpa [Function.comp_def, mul_comm] using ((Complex.hasDerivAt_exp _).comp T2 h1)

private lemma norm_cwBackground_sq (Ψ₀ : ℝ) (Θ : ℝ → ℝ) (R T2 : ℝ) :
    ‖cwBackground Ψ₀ Θ R T2‖ ^ 2 = Ψ₀ ^ 2 := by
  rw [cwBackground_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, mul_one, sq_abs]

/-- Necessary and sufficient condition for the homogeneous background $\Psi_b(T_2) =
\Psi_0 e^{i\Theta(T_2)}$ (`bg`) to solve `1DNLSb`: $\Theta'(T_2) = \gamma\Psi_0^2(T_0/T_2)^2$
(`dtheta`, line 849). -/
theorem cwBackground_solves_timeDependentNLS1D_iff {Ψ₀ : ℝ} (hΨ₀ : Ψ₀ ≠ 0)
    (ω'' γ T0 : ℝ) {Θ : ℝ → ℝ} {dΘ T2 : ℝ} (hT2 : T2 ≠ 0)
    (hΘ : HasDerivAt Θ dΘ T2) (R : ℝ) :
    timeDependentNLS1DOp ω'' γ T0 (cwBackground Ψ₀ Θ) R T2 = 0 ↔
      dΘ = γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 := by
  have ht : deriv (fun t ↦ cwBackground Ψ₀ Θ R t) T2 =
      (Ψ₀ : ℂ) * (Complex.I * (dΘ : ℂ) * Complex.exp (Complex.I * (Θ T2 : ℂ))) :=
    ((hasDerivAt_exp_I_comp hΘ).const_mul (Ψ₀ : ℂ)).deriv
  have hr2 : deriv (fun r ↦ deriv (fun r' ↦ cwBackground Ψ₀ Θ r' T2) r) R = 0 := by
    have h1 : (fun r ↦ deriv (fun r' ↦ cwBackground Ψ₀ Θ r' T2) r) = fun _ ↦ 0 :=
      funext fun r ↦ deriv_const r _
    rw [h1, deriv_const]
  rw [timeDependentNLS1DOp_apply, ht, hr2, norm_cwBackground_sq, cwBackground_apply]
  have hT2_c : (T2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT2
  have hfac :
      Complex.I * ((Ψ₀ : ℂ) * (Complex.I * (dΘ : ℂ) * Complex.exp (Complex.I * (Θ T2 : ℂ)))) +
        ((ω'' / 2 : ℝ) : ℂ) * 0 +
        (γ : ℂ) * (((T0 / T2) ^ 2 : ℝ) : ℂ) * ((Ψ₀ ^ 2 : ℝ) : ℂ) *
          ((Ψ₀ : ℂ) * Complex.exp (Complex.I * (Θ T2 : ℂ))) =
      ((Ψ₀ : ℂ) * Complex.exp (Complex.I * (Θ T2 : ℂ)) / (T2 : ℂ) ^ 2) *
        (-(dΘ : ℂ) * (T2 : ℂ) ^ 2 + (γ : ℂ) * (Ψ₀ : ℂ) ^ 2 * (T0 : ℂ) ^ 2) := by
    simp only [Complex.ofReal_pow, Complex.ofReal_div]
    field_simp [hT2_c]
    simp only [Complex.I_sq]
    ring
  rw [hfac, mul_eq_zero, div_eq_zero_iff, mul_eq_zero]
  simp only [Complex.ofReal_eq_zero, hΨ₀, Complex.exp_ne_zero, or_self, pow_eq_zero_iff,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, hT2_c, false_or]
  rw [neg_mul, neg_add_eq_zero]
  norm_cast
  rw [← eq_div_iff (pow_ne_zero 2 hT2)]
  simp only [mul_div_assoc, div_pow]

/-- The explicit background `cwBackground Ψ₀ (cwPhase γ Ψ₀ T0)` solves `timeDependentNLS1DOp`
for all $R$ and all $T_2 \ne 0$. -/
theorem cwBackground_cwPhase_solves (ω'' γ Ψ₀ T0 R : ℝ) {T2 : ℝ} (hT2 : T2 ≠ 0) :
    timeDependentNLS1DOp ω'' γ T0 (cwBackground Ψ₀ (cwPhase γ Ψ₀ T0)) R T2 = 0 := by
  by_cases hΨ₀ : Ψ₀ = 0
  · subst hΨ₀; simp [timeDependentNLS1DOp_apply, cwBackground_apply]
  · exact (cwBackground_solves_timeDependentNLS1D_iff hΨ₀ ω'' γ T0 hT2
      (cwPhase_hasDerivAt γ Ψ₀ T0 hT2) R).mpr rfl

/-! ### Linearization around the homogeneous background -/

/-- Linearized perturbation operator around $\Psi_b(T_2)$ (`dpsi`, line 865):
$i\partial_{T_2}(\delta\Psi) + \frac{1}{2}\omega''\partial_R^2(\delta\Psi) +
\gamma\Psi_0^2\frac{T_0^2}{T_2^2}(\delta\Psi + \overline{\delta\Psi})$. -/
@[expose] noncomputable def linearizedPerturbOp (ω'' γ Ψ₀ T0 : ℝ) (δΨ : ℝ → ℝ → ℂ)
    (R T2 : ℝ) : ℂ :=
  Complex.I * deriv (fun t ↦ δΨ R t) T2 +
    ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ δΨ r' T2) r) R +
    ((γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 : ℝ) : ℂ) * (δΨ R T2 + star (δΨ R T2))

/-- Unfolding lemma for `linearizedPerturbOp`. -/
theorem linearizedPerturbOp_def :
    linearizedPerturbOp = fun (ω'' γ Ψ₀ T0 : ℝ) (δΨ : ℝ → ℝ → ℂ) (R T2 : ℝ) ↦
      Complex.I * deriv (fun t ↦ δΨ R t) T2 +
        ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ δΨ r' T2) r) R +
        ((γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 : ℝ) : ℂ) * (δΨ R T2 + star (δΨ R T2)) :=
  rfl

/-- Evaluation lemma for `linearizedPerturbOp`. -/
@[simp]
theorem linearizedPerturbOp_apply (ω'' γ Ψ₀ T0 : ℝ) (δΨ : ℝ → ℝ → ℂ) (R T2 : ℝ) :
    linearizedPerturbOp ω'' γ Ψ₀ T0 δΨ R T2 =
      Complex.I * deriv (fun t ↦ δΨ R t) T2 +
        ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ δΨ r' T2) r) R +
        ((γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 : ℝ) : ℂ) * (δΨ R T2 + star (δΨ R T2)) :=
  rfl

private lemma complex_normSq_mul_self (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) * w = w ^ 2 * star w := by
  have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl
  rw [h1]
  ring

/-- Exact perturbation expansion of `1DNLSb` under $\Psi(R, T_2) = (\Psi_0 + \delta\Psi(R, T_2))
e^{i\Theta(T_2)}$ (`dpsi`, line 865), separating `linearizedPerturbOp` from the explicit
$O(|\delta\Psi|^2)$ remainder. -/
theorem timeDependentNLS1DOp_cwPerturb (ω'' γ Ψ₀ T0 : ℝ) {Θ : ℝ → ℝ}
    {δΨ : ℝ → ℝ → ℂ} {R T2 : ℝ} (hT2 : T2 ≠ 0)
    (hΘ : HasDerivAt Θ (γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2) T2)
    (hδt : DifferentiableAt ℝ (δΨ R) T2) :
    let Ψ : ℝ → ℝ → ℂ := fun r t ↦ ((Ψ₀ : ℂ) + δΨ r t) * Complex.exp (Complex.I * (Θ t : ℂ))
    let rem : ℂ := ((γ * (T0 / T2) ^ 2 : ℝ) : ℂ) *
      ((Ψ₀ : ℂ) * (δΨ R T2 ^ 2 + 2 * δΨ R T2 * star (δΨ R T2)) + δΨ R T2 ^ 2 * star (δΨ R T2))
    timeDependentNLS1DOp ω'' γ T0 Ψ R T2 =
      Complex.exp (Complex.I * (Θ T2 : ℂ)) * (linearizedPerturbOp ω'' γ Ψ₀ T0 δΨ R T2 + rem) := by
  intro Ψ rem
  set z := Complex.exp (Complex.I * (Θ T2 : ℂ))
  set dΘ := γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2
  have ht : deriv (fun t ↦ Ψ R t) T2 =
      deriv (fun t ↦ δΨ R t) T2 * z +
        ((Ψ₀ : ℂ) + δΨ R T2) * (Complex.I * (dΘ : ℂ) * z) := by
    have h1 : HasDerivAt (fun t ↦ (Ψ₀ : ℂ) + δΨ R t) (deriv (fun t ↦ δΨ R t) T2) T2 := by
      simpa using hδt.hasDerivAt.const_add (Ψ₀ : ℂ)
    exact (h1.mul (hasDerivAt_exp_I_comp hΘ)).deriv
  have hr2 : deriv (fun r ↦ deriv (fun r' ↦ Ψ r' T2) r) R =
      deriv (fun r ↦ deriv (fun r' ↦ δΨ r' T2) r) R * z := by
    have h1 : (fun r ↦ deriv (fun r' ↦ Ψ r' T2) r) =
        fun r ↦ z * deriv (fun r' ↦ δΨ r' T2) r := by
      ext r
      have hfn : (fun r' ↦ Ψ r' T2) = fun r' ↦ z * ((Ψ₀ : ℂ) + δΨ r' T2) := by
        ext r'; dsimp [Ψ, z]; ring
      rw [hfn, deriv_const_mul_complex]
      have hadd : (fun r' ↦ (Ψ₀ : ℂ) + δΨ r' T2) = fun r' ↦ δΨ r' T2 + (Ψ₀ : ℂ) := by
        ext r'; ring
      rw [hadd, deriv_add_const]
    rw [h1, deriv_const_mul_complex]
    ring
  have hnorm : ‖Ψ R T2‖ ^ 2 = ‖(Ψ₀ : ℂ) + δΨ R T2‖ ^ 2 := by
    dsimp [Ψ, z]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [timeDependentNLS1DOp_apply, ht, hr2, hnorm]
  have hΨ_val : Ψ R T2 = ((Ψ₀ : ℂ) + δΨ R T2) * z := rfl
  rw [hΨ_val, mul_assoc ((γ : ℂ) * _), ← mul_assoc (((‖(Ψ₀ : ℂ) + δΨ R T2‖ ^ 2 : ℝ) : ℂ)),
    complex_normSq_mul_self ((Ψ₀ : ℂ) + δΨ R T2)]
  have hstar : star ((Ψ₀ : ℂ) + δΨ R T2) = (Ψ₀ : ℂ) + star (δΨ R T2) := by simp
  rw [hstar]
  dsimp [linearizedPerturbOp, rem, dΘ]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
  have hT2_c : (T2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT2
  field_simp [hT2_c]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Real-part linearized PDE (`lp1`, line 877) for $\delta\Psi = \delta\Psi_r + i\,\delta\Psi_i$. -/
@[expose] noncomputable def lp1Op (ω'' γ Ψ₀ T0 : ℝ) (δΨr δΨi : ℝ → ℝ → ℝ) (R T2 : ℝ) : ℝ :=
  -deriv (fun t ↦ δΨi R t) T2 +
    (ω'' / 2) * deriv (fun r ↦ deriv (fun r' ↦ δΨr r' T2) r) R +
    2 * γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 * δΨr R T2

/-- Unfolding lemma for `lp1Op`. -/
theorem lp1Op_def :
    lp1Op = fun (ω'' γ Ψ₀ T0 : ℝ) (δΨr δΨi : ℝ → ℝ → ℝ) (R T2 : ℝ) ↦
      -deriv (fun t ↦ δΨi R t) T2 +
        (ω'' / 2) * deriv (fun r ↦ deriv (fun r' ↦ δΨr r' T2) r) R +
        2 * γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 * δΨr R T2 :=
  rfl

/-- Evaluation lemma for `lp1Op`. -/
@[simp]
theorem lp1Op_apply (ω'' γ Ψ₀ T0 : ℝ) (δΨr δΨi : ℝ → ℝ → ℝ) (R T2 : ℝ) :
    lp1Op ω'' γ Ψ₀ T0 δΨr δΨi R T2 =
      -deriv (fun t ↦ δΨi R t) T2 +
        (ω'' / 2) * deriv (fun r ↦ deriv (fun r' ↦ δΨr r' T2) r) R +
        2 * γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 * δΨr R T2 :=
  rfl

/-- Imaginary-part linearized PDE (`lp2`, line 882) for
$\delta\Psi = \delta\Psi_r + i\,\delta\Psi_i$. -/
@[expose] noncomputable def lp2Op (ω'' : ℝ) (δΨr δΨi : ℝ → ℝ → ℝ) (R T2 : ℝ) : ℝ :=
  deriv (fun t ↦ δΨr R t) T2 +
    (ω'' / 2) * deriv (fun r ↦ deriv (fun r' ↦ δΨi r' T2) r) R

/-- Unfolding lemma for `lp2Op`. -/
theorem lp2Op_def :
    lp2Op = fun ω'' δΨr δΨi R T2 ↦
      deriv (fun t ↦ δΨr R t) T2 +
        (ω'' / 2) * deriv (fun r ↦ deriv (fun r' ↦ δΨi r' T2) r) R :=
  rfl

/-- Evaluation lemma for `lp2Op`. -/
@[simp]
theorem lp2Op_apply (ω'' : ℝ) (δΨr δΨi : ℝ → ℝ → ℝ) (R T2 : ℝ) :
    lp2Op ω'' δΨr δΨi R T2 =
      deriv (fun t ↦ δΨr R t) T2 +
        (ω'' / 2) * deriv (fun r ↦ deriv (fun r' ↦ δΨi r' T2) r) R :=
  rfl

private lemma deriv_re_of_differentiableAt {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t ↦ (f t).re) x = (deriv f x).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

private lemma deriv_im_of_differentiableAt {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t ↦ (f t).im) x = (deriv f x).im :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

/-- Splitting `linearizedPerturbOp = 0` (`dpsi`) into the real/imaginary system `lp1Op = 0` and
`lp2Op = 0` (`lp1`–`lp2`, lines 877–885). -/
theorem linearizedPerturbOp_iff_lp1_lp2 (ω'' γ Ψ₀ T0 : ℝ) {δΨ : ℝ → ℝ → ℂ} {R T2 : ℝ}
    (hT2 : T2 ≠ 0)
    (hδt : DifferentiableAt ℝ (δΨ R) T2)
    (hδr : ∀ r, DifferentiableAt ℝ (fun r' ↦ δΨ r' T2) r)
    (hδrr : DifferentiableAt ℝ (fun r ↦ deriv (fun r' ↦ δΨ r' T2) r) R) :
    linearizedPerturbOp ω'' γ Ψ₀ T0 δΨ R T2 = 0 ↔
      lp1Op ω'' γ Ψ₀ T0 (fun r t ↦ (δΨ r t).re) (fun r t ↦ (δΨ r t).im) R T2 = 0 ∧
        lp2Op ω'' (fun r t ↦ (δΨ r t).re) (fun r t ↦ (δΨ r t).im) R T2 = 0 := by
  have h1r : deriv (fun r ↦ deriv (fun r' ↦ (δΨ r' T2).re) r) R =
      (deriv (fun r ↦ deriv (fun r' ↦ δΨ r' T2) r) R).re := by
    have hfn : (fun r ↦ deriv (fun r' ↦ (δΨ r' T2).re) r) =
        fun r ↦ (deriv (fun r' ↦ δΨ r' T2) r).re :=
      funext fun r ↦ deriv_re_of_differentiableAt (hδr r)
    rw [hfn, deriv_re_of_differentiableAt hδrr]
  have h1i : deriv (fun r ↦ deriv (fun r' ↦ (δΨ r' T2).im) r) R =
      (deriv (fun r ↦ deriv (fun r' ↦ δΨ r' T2) r) R).im := by
    have hfn : (fun r ↦ deriv (fun r' ↦ (δΨ r' T2).im) r) =
        fun r ↦ (deriv (fun r' ↦ δΨ r' T2) r).im :=
      funext fun r ↦ deriv_im_of_differentiableAt (hδr r)
    rw [hfn, deriv_im_of_differentiableAt hδrr]
  rw [Complex.ext_iff, linearizedPerturbOp_apply, lp1Op_apply, lp2Op_apply,
    deriv_re_of_differentiableAt hδt, deriv_im_of_differentiableAt hδt, h1r, h1i]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨?_, by linarith⟩
    field_simp [hT2] at hre ⊢
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith⟩
    field_simp [hT2] at h1 ⊢
    linarith

/-- Fourth-order PDE (`tdB`, line 894) for the real perturbation $\delta\Psi_r$:
$\partial_{T_2}^2 (\delta\Psi_r) + \frac{1}{4}(\omega'')^2 \partial_R^4 (\delta\Psi_r) +
\gamma\omega''\Psi_0^2 \frac{T_0^2}{T_2^2}\partial_R^2 (\delta\Psi_r) = 0$. -/
@[expose] noncomputable def tdBOp (ω'' γ Ψ₀ T0 : ℝ) (δΨr : ℝ → ℝ → ℝ) (R T2 : ℝ) : ℝ :=
  deriv (fun t ↦ deriv (fun t' ↦ δΨr R t') t) T2 +
    (1 / 4) * ω'' ^ 2 *
      deriv (fun r ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦ δΨr r₃ T2) r₂) r₁) r) R +
    γ * ω'' * Ψ₀ ^ 2 * (T0 / T2) ^ 2 * deriv (fun r ↦ deriv (fun r' ↦ δΨr r' T2) r) R

/-- Unfolding lemma for `tdBOp`. -/
theorem tdBOp_def :
    tdBOp = fun ω'' γ Ψ₀ T0 δΨr R T2 ↦
      deriv (fun t ↦ deriv (fun t' ↦ δΨr R t') t) T2 +
        (1 / 4) * ω'' ^ 2 *
          deriv (fun r ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦ δΨr r₃ T2) r₂) r₁) r) R +
        γ * ω'' * Ψ₀ ^ 2 * (T0 / T2) ^ 2 * deriv (fun r ↦ deriv (fun r' ↦ δΨr r' T2) r) R :=
  rfl

/-- Evaluation lemma for `tdBOp`. -/
@[simp]
theorem tdBOp_apply (ω'' γ Ψ₀ T0 : ℝ) (δΨr : ℝ → ℝ → ℝ) (R T2 : ℝ) :
    tdBOp ω'' γ Ψ₀ T0 δΨr R T2 =
      deriv (fun t ↦ deriv (fun t' ↦ δΨr R t') t) T2 +
        (1 / 4) * ω'' ^ 2 *
          deriv (fun r ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦ δΨr r₃ T2) r₂) r₁) r) R +
        γ * ω'' * Ψ₀ ^ 2 * (T0 / T2) ^ 2 * deriv (fun r ↦ deriv (fun r' ↦ δΨr r' T2) r) R :=
  rfl

private lemma deriv_time_space_comm {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) U) {R T2 : ℝ} (hmem : (R, T2) ∈ U) :
    deriv (fun t ↦ deriv (fun r ↦ f r t) R) T2 =
      deriv (fun r ↦ deriv (fun t ↦ f r t) T2) R := by
  have hf_at : ContDiffAt ℝ 2 (Function.uncurry f) (R, T2) := hf.contDiffAt (hU.mem_nhds hmem)
  have ht_mem : ∀ᶠ t in nhds T2, (R, t) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually_mem (hU.mem_nhds hmem)
  have h1 : (fun t ↦ deriv (fun r ↦ f r t) R) =ᶠ[nhds T2]
      fun t ↦ fderiv ℝ (Function.uncurry f) (R, t) (1, 0) := by
    filter_upwards [ht_mem] with t ht
    have harg : HasDerivAt (fun r : ℝ ↦ (r, t)) ((1 : ℝ), (0 : ℝ)) R :=
      (hasDerivAt_id R).prodMk (hasDerivAt_const R t)
    have hft := (hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
    simpa [Function.comp_def] using (hft.hasFDerivAt.comp_hasDerivAt R harg).deriv
  have hr_mem : ∀ᶠ r in nhds R, (r, T2) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually_mem (hU.mem_nhds hmem)
  have h2 : (fun r ↦ deriv (fun t ↦ f r t) T2) =ᶠ[nhds R]
      fun r ↦ fderiv ℝ (Function.uncurry f) (r, T2) (0, 1) := by
    filter_upwards [hr_mem] with r hr
    have harg : HasDerivAt (fun t : ℝ ↦ (r, t)) ((0 : ℝ), (1 : ℝ)) T2 :=
      (hasDerivAt_const T2 r).prodMk (hasDerivAt_id T2)
    have hfr := (hf.contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
    simpa [Function.comp_def] using (hfr.hasFDerivAt.comp_hasDerivAt T2 harg).deriv
  rw [h1.deriv_eq, h2.deriv_eq]
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry f)) (R, T2) :=
    hf_at.fderiv_right (by norm_num)
  have hd1 :
      HasDerivAt (fun t ↦ fderiv ℝ (Function.uncurry f) (R, t) (1, 0))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (R, T2) (0, 1) (1, 0)) T2 := by
    have harg : HasDerivAt (fun t : ℝ ↦ (R, t)) ((0 : ℝ), (1 : ℝ)) T2 :=
      (hasDerivAt_const T2 R).prodMk (hasDerivAt_id T2)
    have hcomp := (hdf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt T2 harg
    have happ :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt T2 hcomp
    simpa [Function.comp_def] using happ
  have hd2 :
      HasDerivAt (fun r ↦ fderiv ℝ (Function.uncurry f) (r, T2) (0, 1))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (R, T2) (1, 0) (0, 1)) R := by
    have harg : HasDerivAt (fun r : ℝ ↦ (r, T2)) ((1 : ℝ), (0 : ℝ)) R :=
      (hasDerivAt_id R).prodMk (hasDerivAt_const R T2)
    have hcomp := (hdf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt R harg
    have happ :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt R hcomp
    simpa [Function.comp_def] using happ
  rw [hd1.deriv, hd2.deriv]
  exact (hf_at.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)

private lemma contDiff_space_deriv {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) (Function.uncurry f) U) :
    ContDiffOn ℝ n (Function.uncurry fun r t ↦ deriv (fun r' ↦ f r' t) r) U := by
  have heq : ∀ p ∈ U,
      (Function.uncurry fun r t ↦ deriv (fun r' ↦ f r' t) r) p =
        fderivWithin ℝ (Function.uncurry f) U p (1, 0) := by
    rintro ⟨r, t⟩ hmem
    have harg : HasDerivAt (fun r' : ℝ ↦ (r', t)) ((1 : ℝ), (0 : ℝ)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r t)
    have hft := (hf.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)
    rw [fderivWithin_of_isOpen hU hmem]
    simpa [Function.comp_def] using (hft.hasFDerivAt.comp_hasDerivAt r harg).deriv
  have hdf : ContDiffOn ℝ n (fderivWithin ℝ (Function.uncurry f) U) U :=
    hf.fderivWithin hU.uniqueDiffOn (by norm_cast)
  have happ : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry f) U p (1, 0)) U :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hdf
  exact happ.congr heq

private lemma differentiableAt_snd_of_contDiff {g : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 1 (Function.uncurry g) U) {R T2 : ℝ}
    (hmem : (R, T2) ∈ U) :
    DifferentiableAt ℝ (fun t ↦ g R t) T2 := by
  have harg : HasDerivAt (fun t : ℝ ↦ (R, t)) ((0 : ℝ), (1 : ℝ)) T2 :=
    (hasDerivAt_const T2 R).prodMk (hasDerivAt_id T2)
  exact ((hg.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt T2 harg |>.differentiableAt

private lemma differentiableAt_fst_of_contDiff {g : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 1 (Function.uncurry g) U) {R T2 : ℝ}
    (hmem : (R, T2) ∈ U) :
    DifferentiableAt ℝ (fun r ↦ g r T2) R := by
  have harg : HasDerivAt (fun r : ℝ ↦ (r, T2)) ((1 : ℝ), (0 : ℝ)) R :=
    (hasDerivAt_id R).prodMk (hasDerivAt_const R T2)
  exact ((hg.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt R harg |>.differentiableAt

/-- Elimination of $\delta\Psi_i$ via compatibility $\partial_{T_2}\partial_R^2(\delta\Psi_i) =
\partial_R^2\partial_{T_2}(\delta\Psi_i)$ on $T_2 > 0$ (`tdB`, line 894). -/
theorem lp1_lp2_implies_tdB (ω'' γ Ψ₀ T0 : ℝ) {δΨr δΨi : ℝ → ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 (Function.uncurry δΨr) (Set.univ ×ˢ Set.Ioi 0))
    (hi : ContDiffOn ℝ 3 (Function.uncurry δΨi) (Set.univ ×ˢ Set.Ioi 0))
    (hlp1 : ∀ r t, 0 < t → lp1Op ω'' γ Ψ₀ T0 δΨr δΨi r t = 0)
    (hlp2 : ∀ r t, 0 < t → lp2Op ω'' δΨr δΨi r t = 0)
    (R : ℝ) {T2 : ℝ} (hT2 : 0 < T2) :
    tdBOp ω'' γ Ψ₀ T0 δΨr R T2 = 0 := by
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi 0
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioi
  have hmem : ∀ r {t}, 0 < t → (r, t) ∈ U := fun r _ ht ↦ ⟨Set.mem_univ r, ht⟩
  have hi_r :
      ContDiffOn ℝ 2 (Function.uncurry fun r t ↦ deriv (fun r' ↦ δΨi r' t) r) U :=
    contDiff_space_deriv hU hi
  have hi_rr :
      ContDiffOn ℝ 1
        (Function.uncurry fun r t ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ δΨi r₂ t) r₁) r) U :=
    contDiff_space_deriv hU hi_r
  have hr_r :
      ContDiffOn ℝ 3 (Function.uncurry fun r t ↦ deriv (fun r' ↦ δΨr r' t) r) U :=
    contDiff_space_deriv hU hr
  have hr_rr :
      ContDiffOn ℝ 2
        (Function.uncurry fun r t ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ δΨr r₂ t) r₁) r) U :=
    contDiff_space_deriv hU hr_r
  have hr_rrr :
      ContDiffOn ℝ 1 (Function.uncurry fun r t ↦
        deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦ δΨr r₃ t) r₂) r₁) r) U :=
    contDiff_space_deriv hU hr_rr
  have hdt_r : ∀ᶠ t in nhds T2, deriv (fun t' ↦ δΨr R t') t =
      -(ω'' / 2) * deriv (fun r ↦ deriv (fun r' ↦ δΨi r' t) r) R := by
    filter_upwards [isOpen_Ioi.mem_nhds hT2] with t ht
    have h2 := hlp2 R t ht
    rw [lp2Op_apply] at h2
    linarith
  have hdtt_r :
      deriv (fun t ↦ deriv (fun t' ↦ δΨr R t') t) T2 =
        -(ω'' / 2) * deriv (fun t ↦ deriv (fun r ↦ deriv (fun r' ↦ δΨi r' t) r) R) T2 := by
    rw [Filter.EventuallyEq.deriv_eq hdt_r]
    exact deriv_const_mul _ (differentiableAt_snd_of_contDiff hU hi_rr (hmem R hT2))
  have hcomm1 := deriv_time_space_comm hU hi_r (hmem R hT2)
  have hcomm2 :
      deriv (fun r ↦ deriv (fun t ↦ deriv (fun r' ↦ δΨi r' t) r) T2) R =
        deriv (fun r ↦ deriv (fun r' ↦ deriv (fun t ↦ δΨi r' t) T2) r) R := by
    congr 1; ext r; exact deriv_time_space_comm hU (hi.of_le (by norm_num)) (hmem r hT2)
  have hdt_i : ∀ r, deriv (fun t ↦ δΨi r t) T2 =
      (ω'' / 2) * deriv (fun r₁ ↦ deriv (fun r₂ ↦ δΨr r₂ T2) r₁) r +
        2 * γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 * δΨr r T2 := by
    intro r
    have h1 := hlp1 r T2 hT2
    rw [lp1Op_apply] at h1
    linarith
  have h_drr_dti :
      deriv (fun r ↦ deriv (fun r' ↦ deriv (fun t ↦ δΨi r' t) T2) r) R =
        (ω'' / 2) *
          deriv (fun r ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦ δΨr r₃ T2) r₂) r₁) r) R +
        2 * γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 * deriv (fun r ↦ deriv (fun r' ↦ δΨr r' T2) r) R := by
    simp_rw [hdt_i]
    have hd_r2_all : ∀ r,
        DifferentiableAt ℝ (fun r' ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ δΨr r₂ T2) r₁) r') r :=
      fun r ↦ differentiableAt_fst_of_contDiff hU (hr_rr.of_le (by norm_num)) (hmem r hT2)
    have hd_r3_R :
        DifferentiableAt ℝ
          (fun r ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦ δΨr r₃ T2) r₂) r₁) r) R :=
      differentiableAt_fst_of_contDiff hU hr_rrr (hmem R hT2)
    have hd_r1 : ∀ r, DifferentiableAt ℝ (fun r' ↦ δΨr r' T2) r :=
      fun r ↦ differentiableAt_fst_of_contDiff hU (hr.of_le (by norm_num)) (hmem r hT2)
    have hd_r2_R : DifferentiableAt ℝ (fun r ↦ deriv (fun r' ↦ δΨr r' T2) r) R :=
      differentiableAt_fst_of_contDiff hU (hr_r.of_le (by norm_num)) (hmem R hT2)
    have hstep1 :
        (fun r ↦ deriv (fun r' ↦
          (ω'' / 2) * deriv (fun r₁ ↦ deriv (fun r₂ ↦ δΨr r₂ T2) r₁) r' +
            2 * γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 * δΨr r' T2) r) =
        fun r ↦
          (ω'' / 2) * deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦ δΨr r₃ T2) r₂) r₁) r +
            2 * γ * Ψ₀ ^ 2 * (T0 / T2) ^ 2 * deriv (fun r' ↦ δΨr r' T2) r := by
      funext r
      rw [deriv_fun_add ((hd_r2_all r).const_mul _) ((hd_r1 r).const_mul _)]
      congr 1
      · exact deriv_const_mul _ (hd_r2_all r)
      · exact deriv_const_mul _ (hd_r1 r)
    rw [hstep1, deriv_fun_add (hd_r3_R.const_mul _) (hd_r2_R.const_mul _)]
    congr 1
    · exact deriv_const_mul _ hd_r3_R
    · exact deriv_const_mul _ hd_r2_R
  rw [tdBOp_apply, hdtt_r, hcomm1, hcomm2, h_drr_dti]
  ring

/-! ### Fourier mode ODE and time-dependent dispersion relation -/

/-- Critical modulation wavenumber squared
$K_c^2(T_2) = \frac{4\gamma(k) A_0^2}{\omega''(k)} \frac{T_0^2}{T_2^2}$ (`igr`, line 943). -/
@[expose] noncomputable def criticalWavenumberSq (ω'' γ A₀ T0 T2 : ℝ) : ℝ :=
  (4 * γ * A₀ ^ 2 / ω'') * (T0 / T2) ^ 2

/-- Unfolding lemma for `criticalWavenumberSq`. -/
theorem criticalWavenumberSq_def :
    criticalWavenumberSq = fun ω'' γ A₀ T0 T2 ↦ (4 * γ * A₀ ^ 2 / ω'') * (T0 / T2) ^ 2 :=
  rfl

/-- Evaluation lemma for `criticalWavenumberSq`. -/
@[simp]
theorem criticalWavenumberSq_apply (ω'' γ A₀ T0 T2 : ℝ) :
    criticalWavenumberSq ω'' γ A₀ T0 T2 = (4 * γ * A₀ ^ 2 / ω'') * (T0 / T2) ^ 2 :=
  rfl

/-- Time-dependent modulation frequency squared
$\Omega^2(T_2) = \frac{1}{4}(\omega''(k))^2 K^2 (K^2 - K_c^2(T_2))$ (`igr`, line 942). -/
@[expose] noncomputable def modulationFreqSq (ω'' γ A₀ T0 K T2 : ℝ) : ℝ :=
  (1 / 4) * ω'' ^ 2 * K ^ 2 * (K ^ 2 - criticalWavenumberSq ω'' γ A₀ T0 T2)

/-- Unfolding lemma for `modulationFreqSq`. -/
theorem modulationFreqSq_def :
    modulationFreqSq = fun ω'' γ A₀ T0 K T2 ↦
      (1 / 4) * ω'' ^ 2 * K ^ 2 * (K ^ 2 - criticalWavenumberSq ω'' γ A₀ T0 T2) :=
  rfl

/-- Evaluation lemma for `modulationFreqSq`. -/
@[simp]
theorem modulationFreqSq_apply (ω'' γ A₀ T0 K T2 : ℝ) :
    modulationFreqSq ω'' γ A₀ T0 K T2 =
      (1 / 4) * ω'' ^ 2 * K ^ 2 * (K ^ 2 - criticalWavenumberSq ω'' γ A₀ T0 T2) :=
  rfl

private lemma deriv_cos_mul (K r : ℝ) :
    deriv (fun r' ↦ Real.cos (K * r')) r = -K * Real.sin (K * r) := by
  have h1 : HasDerivAt (fun r' : ℝ ↦ K * r') K r := by
    simpa using (hasDerivAt_id r).const_mul K
  simpa [Function.comp_def, mul_comm] using ((Real.hasDerivAt_cos (K * r)).comp r h1).deriv

private lemma deriv_sin_mul (K r : ℝ) :
    deriv (fun r' ↦ Real.sin (K * r')) r = K * Real.cos (K * r) := by
  have h1 : HasDerivAt (fun r' : ℝ ↦ K * r') K r := by
    simpa using (hasDerivAt_id r).const_mul K
  simpa [Function.comp_def, mul_comm] using ((Real.hasDerivAt_sin (K * r)).comp r h1).deriv

private lemma second_deriv_cos_mul (K r : ℝ) :
    deriv (fun r₁ ↦ deriv (fun r₂ ↦ Real.cos (K * r₂)) r₁) r = -K ^ 2 * Real.cos (K * r) := by
  simp_rw [deriv_cos_mul]
  rw [deriv_const_mul_field, deriv_sin_mul]
  ring

private lemma fourth_deriv_cos_mul (K r : ℝ) :
    deriv (fun r ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦
      Real.cos (K * r₃)) r₂) r₁) r) r = K ^ 4 * Real.cos (K * r) := by
  simp_rw [second_deriv_cos_mul, deriv_const_mul_field]
  rw [second_deriv_cos_mul]
  ring

/-- Substitution of a Fourier mode $\delta\Psi_r(R, T_2) = \psi_0(T_2)\cos(KR)$ into `tdBOp`
reduces the PDE (`tdB`) to the second-order ODE $\psi_0''(T_2) + \Omega^2(T_2)\psi_0(T_2) = 0$
(`2ndovc`, line 911; `igr`, line 942). -/
theorem fourierMode_tdB_iff_ode {ω'' : ℝ} (hω : ω'' ≠ 0) (γ A₀ T0 K R : ℝ) {T2 : ℝ}
    (hT2 : T2 ≠ 0) (hcos : Real.cos (K * R) ≠ 0) (ψ₀ : ℝ → ℝ) :
    tdBOp ω'' γ A₀ T0 (fun r t ↦ ψ₀ t * Real.cos (K * r)) R T2 = 0 ↔
      deriv (fun t ↦ deriv ψ₀ t) T2 + modulationFreqSq ω'' γ A₀ T0 K T2 * ψ₀ T2 = 0 := by
  have ht2 : deriv (fun t ↦ deriv (fun t' ↦ ψ₀ t' * Real.cos (K * R)) t) T2 =
      deriv (fun t ↦ deriv ψ₀ t) T2 * Real.cos (K * R) := by
    simp_rw [deriv_mul_const_field]
  have hr2 : deriv (fun r ↦ deriv (fun r' ↦ ψ₀ T2 * Real.cos (K * r')) r) R =
      ψ₀ T2 * (-K ^ 2 * Real.cos (K * R)) := by
    simp_rw [deriv_const_mul_field]
    rw [second_deriv_cos_mul]
  have hr4 :
      deriv (fun r ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦
        ψ₀ T2 * Real.cos (K * r₃)) r₂) r₁) r) R =
      ψ₀ T2 * (K ^ 4 * Real.cos (K * R)) := by
    simp_rw [deriv_const_mul_field]
    rw [fourth_deriv_cos_mul]
  rw [tdBOp_apply, ht2, hr2, hr4, modulationFreqSq_apply, criticalWavenumberSq_apply]
  have halg :
      deriv (fun t ↦ deriv ψ₀ t) T2 * Real.cos (K * R) +
        1 / 4 * ω'' ^ 2 * (ψ₀ T2 * (K ^ 4 * Real.cos (K * R))) +
        γ * ω'' * A₀ ^ 2 * (T0 / T2) ^ 2 * (ψ₀ T2 * (-K ^ 2 * Real.cos (K * R))) =
      (deriv (fun t ↦ deriv ψ₀ t) T2 +
        1 / 4 * ω'' ^ 2 * K ^ 2 * (K ^ 2 - 4 * γ * A₀ ^ 2 / ω'' * (T0 / T2) ^ 2) * ψ₀ T2) *
        Real.cos (K * R) := by
    field_simp [hω, hT2]
    ring
  rw [halg, mul_eq_zero]
  simp [hcos]

private lemma hasDerivAt_cos_mul (K r : ℝ) :
    HasDerivAt (fun r' ↦ Real.cos (K * r')) (-K * Real.sin (K * r)) r := by
  have h1 : HasDerivAt (fun r' : ℝ ↦ K * r') K r := by
    simpa using (hasDerivAt_id r).const_mul K
  have hc := (Real.hasDerivAt_cos (K * r)).comp r h1
  change HasDerivAt (fun r' ↦ Real.cos (K * r')) (-Real.sin (K * r) * K) r at hc
  exact hc.congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (K r : ℝ) :
    HasDerivAt (fun r' ↦ Real.sin (K * r')) (K * Real.cos (K * r)) r := by
  have h1 : HasDerivAt (fun r' : ℝ ↦ K * r') K r := by
    simpa using (hasDerivAt_id r).const_mul K
  have hs := (Real.hasDerivAt_sin (K * r)).comp r h1
  change HasDerivAt (fun r' ↦ Real.sin (K * r')) (Real.cos (K * r) * K) r at hs
  exact hs.congr_deriv (mul_comm _ _)

private lemma second_deriv_trig_comb (a b K r : ℝ) :
    deriv (fun r₁ ↦ deriv (fun r₂ ↦ a * Real.cos (K * r₂) + b * Real.sin (K * r₂)) r₁) r =
      -(K ^ 2) * (a * Real.cos (K * r) + b * Real.sin (K * r)) := by
  have hd1 : ∀ r₁ : ℝ,
      deriv (fun r₂ ↦ a * Real.cos (K * r₂) + b * Real.sin (K * r₂)) r₁ =
        (-a * K) * Real.sin (K * r₁) + (b * K) * Real.cos (K * r₁) := by
    intro r₁
    have hc := (hasDerivAt_cos_mul K r₁).const_mul a
    have hs := (hasDerivAt_sin_mul K r₁).const_mul b
    convert (hc.add hs).deriv using 1
    ring
  simp_rw [hd1]
  have hs' := (hasDerivAt_sin_mul K r).const_mul (-a * K)
  have hc' := (hasDerivAt_cos_mul K r).const_mul (b * K)
  convert (hs'.add hc').deriv using 1
  ring

private lemma fourth_deriv_trig_comb (a b K r : ℝ) :
    deriv (fun r₀ ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦
      a * Real.cos (K * r₃) + b * Real.sin (K * r₃)) r₂) r₁) r₀) r =
      K ^ 4 * (a * Real.cos (K * r) + b * Real.sin (K * r)) := by
  simp_rw [second_deriv_trig_comb, deriv_const_mul_field]
  rw [second_deriv_trig_comb]
  ring

private lemma reHarmonic_mul_exp_neg_I (z : ℂ) (θ : ℝ) :
    reHarmonic (z * Complex.exp (-Complex.I * (θ : ℂ))) =
      (2 * z.re) * Real.cos θ + (2 * z.im) * Real.sin θ := by
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [reHarmonic_eq_two_mul_re, hexp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Substitution of the full complex conjugate pair Fourier mode
$(\delta\Psi)_r(R, T_2) = \psi_0(T_2)e^{-iKR} + \mathrm{c.c.}$ (`line 905`) into `tdBOp` for
$K \ne 0$: the PDE holds for all $R$ if and only if $\psi_0''(T_2) + \Omega^2(T_2)\psi_0(T_2) = 0$
in $\mathbb{C}$ (`2ndovc`, line 911; `igr`, line 942). -/
theorem fourierMode_complex_tdB_iff_ode {ω'' : ℝ} (hω : ω'' ≠ 0) (γ A₀ T0 : ℝ) {K : ℝ}
    (hK : K ≠ 0) {T2 : ℝ} (hT2 : T2 ≠ 0) {ψ₀ : ℝ → ℂ} (hψ : Differentiable ℝ ψ₀)
    (hψ' : DifferentiableAt ℝ (deriv ψ₀) T2) :
    (∀ R, tdBOp ω'' γ A₀ T0 (fun r t ↦
      reHarmonic (ψ₀ t * Complex.exp (-Complex.I * ((K * r : ℝ) : ℂ)))) R T2 = 0) ↔
      deriv (fun t ↦ deriv ψ₀ t) T2 +
        (modulationFreqSq ω'' γ A₀ T0 K T2 : ℂ) * ψ₀ T2 = 0 := by
  have hfn_eq : (fun r t ↦
      reHarmonic (ψ₀ t * Complex.exp (-Complex.I * ((K * r : ℝ) : ℂ)))) =
      fun r t ↦ (2 * (ψ₀ t).re) * Real.cos (K * r) + (2 * (ψ₀ t).im) * Real.sin (K * r) := by
    ext r t; exact reHarmonic_mul_exp_neg_I (ψ₀ t) (K * r)
  rw [hfn_eq]
  have h_pt : ∀ R,
      tdBOp ω'' γ A₀ T0
        (fun r t ↦ (2 * (ψ₀ t).re) * Real.cos (K * r) + (2 * (ψ₀ t).im) * Real.sin (K * r))
        R T2 =
      reHarmonic ((deriv (fun t ↦ deriv ψ₀ t) T2 +
        (modulationFreqSq ω'' γ A₀ T0 K T2 : ℂ) * ψ₀ T2) *
        Complex.exp (-Complex.I * ((K * R : ℝ) : ℂ))) := by
    intro R
    have hdt1 : ∀ t,
        deriv (fun t' ↦ (2 * (ψ₀ t').re) * Real.cos (K * R) +
          (2 * (ψ₀ t').im) * Real.sin (K * R)) t =
          (2 * (deriv ψ₀ t).re) * Real.cos (K * R) + (2 * (deriv ψ₀ t).im) * Real.sin (K * R) := by
      intro t
      have hre : HasDerivAt (fun t' ↦ (2 * (ψ₀ t').re) * Real.cos (K * R))
          (2 * (deriv ψ₀ t).re * Real.cos (K * R)) t := by
        have h1 : HasDerivAt (fun t' ↦ (ψ₀ t').re) (deriv ψ₀ t).re t :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hψ t).hasDerivAt
        exact (h1.const_mul 2).mul_const _
      have him : HasDerivAt (fun t' ↦ (2 * (ψ₀ t').im) * Real.sin (K * R))
          (2 * (deriv ψ₀ t).im * Real.sin (K * R)) t := by
        have h1 : HasDerivAt (fun t' ↦ (ψ₀ t').im) (deriv ψ₀ t).im t :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hψ t).hasDerivAt
        exact (h1.const_mul 2).mul_const _
      exact (hre.add him).deriv
    have hdt2 :
        deriv (fun t ↦ deriv (fun t' ↦ (2 * (ψ₀ t').re) * Real.cos (K * R) +
          (2 * (ψ₀ t').im) * Real.sin (K * R)) t) T2 =
          (2 * (deriv (fun t ↦ deriv ψ₀ t) T2).re) * Real.cos (K * R) +
            (2 * (deriv (fun t ↦ deriv ψ₀ t) T2).im) * Real.sin (K * R) := by
      simp_rw [hdt1]
      have hre : HasDerivAt (fun t ↦ (2 * (deriv ψ₀ t).re) * Real.cos (K * R))
          (2 * (deriv (fun t ↦ deriv ψ₀ t) T2).re * Real.cos (K * R)) T2 := by
        have h1 : HasDerivAt (fun t ↦ (deriv ψ₀ t).re) (deriv (fun t ↦ deriv ψ₀ t) T2).re T2 :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt T2 hψ'.hasDerivAt
        exact (h1.const_mul 2).mul_const _
      have him : HasDerivAt (fun t ↦ (2 * (deriv ψ₀ t).im) * Real.sin (K * R))
          (2 * (deriv (fun t ↦ deriv ψ₀ t) T2).im * Real.sin (K * R)) T2 := by
        have h1 : HasDerivAt (fun t ↦ (deriv ψ₀ t).im) (deriv (fun t ↦ deriv ψ₀ t) T2).im T2 :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt T2 hψ'.hasDerivAt
        exact (h1.const_mul 2).mul_const _
      exact (hre.add him).deriv
    have hr2 : deriv (fun r ↦ deriv (fun r' ↦
        (2 * (ψ₀ T2).re) * Real.cos (K * r') + (2 * (ψ₀ T2).im) * Real.sin (K * r')) r) R =
        -(K ^ 2) * ((2 * (ψ₀ T2).re) * Real.cos (K * R) +
          (2 * (ψ₀ T2).im) * Real.sin (K * R)) :=
      second_deriv_trig_comb (2 * (ψ₀ T2).re) (2 * (ψ₀ T2).im) K R
    have hr4 : deriv (fun r ↦ deriv (fun r₁ ↦ deriv (fun r₂ ↦ deriv (fun r₃ ↦
        (2 * (ψ₀ T2).re) * Real.cos (K * r₃) + (2 * (ψ₀ T2).im) * Real.sin (K * r₃))
        r₂) r₁) r) R =
        K ^ 4 * ((2 * (ψ₀ T2).re) * Real.cos (K * R) +
          (2 * (ψ₀ T2).im) * Real.sin (K * R)) :=
      fourth_deriv_trig_comb (2 * (ψ₀ T2).re) (2 * (ψ₀ T2).im) K R
    rw [tdBOp_apply, hdt2, hr2, hr4, reHarmonic_mul_exp_neg_I]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rw [modulationFreqSq_apply, criticalWavenumberSq_apply]
    field_simp [hω, hT2]
    ring
  simp_rw [h_pt]
  set Z := deriv (fun t ↦ deriv ψ₀ t) T2 + (modulationFreqSq ω'' γ A₀ T0 K T2 : ℂ) * ψ₀ T2
  constructor
  · intro hR
    have h0 := hR 0
    have hpi := hR (Real.pi / (2 * K))
    rw [reHarmonic_mul_exp_neg_I, mul_zero, Real.cos_zero, Real.sin_zero] at h0
    rw [reHarmonic_mul_exp_neg_I, show K * (Real.pi / (2 * K)) = Real.pi / 2 by field_simp [hK],
      Real.cos_pi_div_two, Real.sin_pi_div_two] at hpi
    rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im]
    exact ⟨by linarith, by linarith⟩
  · intro hZ R
    rw [hZ, zero_mul, reHarmonic_eq_two_mul_re, Complex.zero_re, mul_zero]

/-! ### Modulational instability criterion and nonlinear extension of the Jeans band -/

/-- Modulational instability criterion (`MIcond`, line 953): $\Omega^2(T_2) < 0$ holds if and only
if $\gamma(k)\omega''(k) > 0$ and $K^2 < K_c^2(T_2)$. -/
theorem modulationFreqSq_neg_iff {ω'' γ A₀ T0 K T2 : ℝ}
    (hω : ω'' ≠ 0) (hA₀ : A₀ ≠ 0) (hT0 : T0 ≠ 0) (hK : K ≠ 0) (hT2 : T2 ≠ 0) :
    modulationFreqSq ω'' γ A₀ T0 K T2 < 0 ↔
      0 < γ * ω'' ∧ K ^ 2 < criticalWavenumberSq ω'' γ A₀ T0 T2 := by
  rw [modulationFreqSq_apply, criticalWavenumberSq_apply]
  have hpre : 0 < (1 / 4 : ℝ) * ω'' ^ 2 * K ^ 2 := by positivity
  rw [mul_neg_iff]
  have h1 : ¬ ((1 / 4 : ℝ) * ω'' ^ 2 * K ^ 2 < 0 ∧
      0 < K ^ 2 - (4 * γ * A₀ ^ 2 / ω'') * (T0 / T2) ^ 2) := fun h ↦ absurd h.1 (not_lt.mpr hpre.le)
  simp only [h1, hpre, true_and, sub_neg, or_false]
  constructor
  · intro hlt
    have hpos : 0 < (4 * γ * A₀ ^ 2 / ω'') * (T0 / T2) ^ 2 := lt_trans (sq_pos_of_ne_zero hK) hlt
    have hsq : 0 < (T0 / T2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hT0 hT2)
    have hrat : 0 < 4 * γ * A₀ ^ 2 / ω'' := pos_of_mul_pos_left hpos hsq.le
    have hprod : 0 < (4 * γ * A₀ ^ 2 / ω'') * ω'' ^ 2 := mul_pos hrat (sq_pos_of_ne_zero hω)
    have heq : (4 * γ * A₀ ^ 2 / ω'') * ω'' ^ 2 = 4 * A₀ ^ 2 * (γ * ω'') := by
      field_simp [hω]
    rw [heq] at hprod
    have hA : 0 < 4 * A₀ ^ 2 := by positivity
    exact ⟨pos_of_mul_pos_right hprod hA.le, hlt⟩
  · rintro ⟨_, hlt⟩; exact hlt

/-- The dispersion coefficient $\omega''(k)$ is strictly negative for all $|k| > 1$
(`Fig. omgamo`). -/
theorem omegaSecondDeriv_neg_of_one_lt_abs {k : ℝ} (hk : 1 < |k|) :
    omegaSecondDeriv k < 0 := by
  have heq : omegaSecondDeriv k = omegaSecondDeriv |k| := by
    simp [omegaSecondDeriv_apply, jeansFreq_apply]
  rw [heq]
  exact omegaSecondDeriv_neg hk

/-- For $|k| > 1$, $\gamma(k) < 0$ if and only if $|k| < \alpha$ (`extens`, line 964). -/
theorem gammaCoeff_neg_iff_of_one_lt_abs {k : ℝ} (hk : 1 < |k|) :
    gammaCoeff k < 0 ↔ |k| < miAlpha := by
  have heq : gammaCoeff k = gammaCoeff |k| := by
    have h4 : |k| ^ 4 = k ^ 4 := by
      calc
        |k| ^ 4 = (|k| ^ 2) ^ 2 := by ring
        _ = (k ^ 2) ^ 2 := by rw [sq_abs]
        _ = k ^ 4 := by ring
    simp [gammaCoeff_apply, jeansFreq_apply, h4]
  rw [heq]
  exact gammaCoeff_neg_iff hk

/-- Nonlinear extension of the Jeans instability band (`extens`, line 964): for $|k| > 1$,
$\gamma(k)\omega''(k) > 0$ holds if and only if $1 < |k| < \alpha$. -/
theorem nonlinearInstabilityBand_iff {k : ℝ} (hk : 1 < |k|) :
    0 < gammaCoeff k * omegaSecondDeriv k ↔ 1 < |k| ∧ |k| < miAlpha := by
  have hω := omegaSecondDeriv_neg_of_one_lt_abs hk
  rw [mul_pos_iff]
  have h1 : ¬ (0 < gammaCoeff k ∧ 0 < omegaSecondDeriv k) := fun h ↦ absurd h.2 (not_lt.mpr hω.le)
  simp only [h1, hω, and_true, false_or, gammaCoeff_neg_iff_of_one_lt_abs hk, hk, true_and]

/-- Numerical bounds $1.335 < \alpha < 1.337$ showing that the nonlinear instability band
$1 < |k| < \alpha$ extends the linear Jeans instability band by approximately $33.6\%$
(`extens`, lines 964–972). -/
theorem miAlpha_extension_bounds :
    (1335 / 1000 : ℝ) < miAlpha ∧ miAlpha < (1337 / 1000 : ℝ) ∧
      (335 / 1000 : ℝ) < miAlpha - 1 ∧ miAlpha - 1 < (337 / 1000 : ℝ) := by
  have hs57_lo : (75498 / 10000 : ℝ) < Real.sqrt 57 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs57_hi : Real.sqrt 57 < (75499 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlo : (1335 / 1000 : ℝ) < miAlpha := by
    rw [miAlpha_apply]
    have h1 : (534 / 100 : ℝ) < Real.sqrt (21 + Real.sqrt 57) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  have hhi : miAlpha < (1337 / 1000 : ℝ) := by
    rw [miAlpha_apply]
    have h1 : Real.sqrt (21 + Real.sqrt 57) < (5348 / 1000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    linarith
  exact ⟨hlo, hhi, by linarith, by linarith⟩

end Papers.arxiv_2312_16577
