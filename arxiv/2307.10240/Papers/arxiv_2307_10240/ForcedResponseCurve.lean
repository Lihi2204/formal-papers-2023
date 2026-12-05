module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Thurnher, George Haller, Shobhit
   Jain, "Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical
   Systems under Parametric Resonance", arXiv:2307.10240v1, https://arxiv.org/abs/2307.10240.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2307_10240.FirstOrderSetup
public import Papers.arxiv_2307_10240.MultiIndex

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forced Response Curves, Polar Normal-Form Dynamics, and Stability

Formalizes Section VI.A and Appendix B of Thomas
Thurnher, George Haller, and Shobhit Jain, *Nonautonomous Spectral Submanifolds for Model Reduction
of Nonlinear Mechanical Systems under Parametric Resonance* (`arXiv:2307.10240v1`), under standard
Lean axioms.

## Main declarations

* `polarPair`, `polarRotMatrix`, `frcCosTerm`, `frcSinTerm`, `frcAutReal`, `frcAutImag`,
  `frcPolarResidual`, `frcComplexReducedField`, `frcPolarVectorField`.
* `polar_reduced_ode_iff`, `polar_reduced_dynamics_iff`, `frcPolarVectorField_eq_zero_iff`,
  `hasDerivAt_polarPair_steadyState`, `frc_periodic_lift_of_residual_eq_zero`.
* `frcAutRealDeriv`, `frcAutAngDeriv`, `frcPolarJacobian`, `contDiffAt_frcPolarVectorField`,
  `hasFDerivAt_frcPolarVectorField`, `isSpectrallyHyperbolic_fin_two_iff`,
  `frc_asymptotic_stability_of_isHurwitzStable`, `frc_instability_of_det_neg`,
  `frc_instability_of_trace_pos_det_pos`, `frc_hyperbolic_stability_iff`.
* `frc_duffing_stability_and_saddle_witness`, `frc_unstable_focus_witness`,
  `frc_double_counted_zero_multiIndex_counterexample`.

## Source correspondence

* `\label{eq:ResCond_FRC}`, `\label{eq:polar_red_complex}`: `polarPair`, `polarRotMatrix`,
  `frcCosTerm`, `frcSinTerm`, `evalMonomial_polarPair_aut_cancel`,
  `evalMonomial_polarPair_nonaut_phaseShift`, `frcAutReal`, `frcAutImag`, `frcPolarResidual`,
  `frcComplexReducedField`, `polar_reduced_ode_iff`, `polar_reduced_dynamics_iff`.
* `\label{lem:ii_FRC}`: `periodic_polarPair_steadyState`, `frcPolarVectorField_eq_zero_iff`,
  `hasDerivAt_polarPair_steadyState`, `frc_periodic_lift_of_residual_eq_zero`.
* `\label{lem:iii_FRC_stab}`, `\label{eq:jacobian_polar}`: `frcAutRealDeriv`, `frcAutAngDeriv`,
  `frcPolarJacobian`, `contDiffAt_frcPolarVectorField`, `hasFDerivAt_frcPolarVectorField`,
  `isSpectrallyHyperbolic_fin_two_iff`, `frc_asymptotic_stability_of_isHurwitzStable`,
  `frc_instability_of_det_neg`, `frc_instability_of_trace_pos_det_pos`,
  `frc_hyperbolic_stability_iff`.

## Formalization Notes

* In `\label{lem:FRC}` (lines 840 and 881 of `arXiv:2307.10240v1`) and `\label{eq:jacobian_polar}`
  (lines 1980–1982), after separating out the external-forcing term $(\bm{0}, \kappa_0)$ in lines
  834–837, 876–878, and 1977–1978, the remaining sum over $(\bm{m}, \kappa)$ must exclude
  $(\bm{0}, \kappa_0)$ (i.e. $|\bm{m}| \ge 1$, cf. `\label{eq:red_dyn_expansion}` line 543) to
  avoid double-counting $S^1_{\bm{0},\kappa_0}$ (moreover, the intermediate display
  `\label{eq:polar_red_complex}`, line 1953, omits the radial factor $\rho^{|\bm{m}|}$ retained in
  lines 841 and 1981); see `frc_double_counted_zero_multiIndex_counterexample`.
-/
@[expose] public section
namespace Papers.arxiv_2307_10240
open scoped BigOperators Topology
open Matrix Polynomial

/-! ### 1. Polar Coordinates, Rotation Matrix `Q`, and Trigonometric Helpers -/
/-- Complex conjugate polar coordinate pair `![ρ exp(i θ), ρ exp(-i θ)]` on a 2D SSM. -/
noncomputable def polarPair (r a : ℝ) : Fin 2 → ℂ :=
  ![↑r * Complex.exp (Complex.I * ↑a), ↑r * Complex.exp (-Complex.I * ↑a)]
theorem polarPair_def (r a : ℝ) :
    polarPair r a = ![↑r * Complex.exp (Complex.I * ↑a), ↑r * Complex.exp (-Complex.I * ↑a)] := rfl
@[simp] theorem polarPair_zero (r a : ℝ) :
    polarPair r a 0 = ↑r * Complex.exp (Complex.I * ↑a) := rfl
@[simp] theorem polarPair_one (r a : ℝ) :
    polarPair r a 1 = ↑r * Complex.exp (-Complex.I * ↑a) := rfl
/-- Complex conjugation maps `polarPair r a 0` to `polarPair r a 1`. -/
theorem star_polarPair_zero (r a : ℝ) : star (polarPair r a 0) = polarPair r a 1 := by
  simp [← Complex.exp_conj]
private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {df t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun τ ↦ (f τ : ℂ)) (df : ℂ) t :=
  (Complex.ofRealCLM.hasFDerivAt (x := f t)).comp_hasDerivAt t hf
/-- Time derivative `(dr + r * i * dθ) * exp(i * θ)` of `polarPair _ _ 0`. -/
theorem hasDerivAt_polarPair_zero {r θ : ℝ → ℝ} {dr dθ t : ℝ} (hr : HasDerivAt r dr t)
    (hθ : HasDerivAt θ dθ t) : HasDerivAt (fun τ ↦ polarPair (r τ) (θ τ) 0)
      (((dr : ℂ) + ↑(r t) * Complex.I * ↑dθ) * Complex.exp (Complex.I * ↑(θ t))) t :=
  ((hasDerivAt_ofReal_comp hr).mul (Complex.hasDerivAt_exp _ |>.comp t
    ((hasDerivAt_ofReal_comp hθ).const_mul Complex.I))).congr_deriv (by dsimp; ring)
/-- Time derivative `(dr - r * i * dθ) * exp(-i * θ)` of `polarPair _ _ 1`. -/
theorem hasDerivAt_polarPair_one {r θ : ℝ → ℝ} {dr dθ t : ℝ} (hr : HasDerivAt r dr t)
    (hθ : HasDerivAt θ dθ t) : HasDerivAt (fun τ ↦ polarPair (r τ) (θ τ) 1)
      (((dr : ℂ) - ↑(r t) * Complex.I * ↑dθ) * Complex.exp (-Complex.I * ↑(θ t))) t :=
  ((hasDerivAt_ofReal_comp hr).mul (Complex.hasDerivAt_exp _ |>.comp t
    ((hasDerivAt_ofReal_comp hθ).const_mul (-Complex.I)))).congr_deriv (by dsimp; ring)
/-- Joint vector time derivative of `polarPair (r τ) (θ τ)` in `Fin 2 → ℂ`. -/
theorem hasDerivAt_polarPair {r θ : ℝ → ℝ} {dr dθ t : ℝ} (hr : HasDerivAt r dr t)
    (hθ : HasDerivAt θ dθ t) : HasDerivAt (fun τ ↦ polarPair (r τ) (θ τ))
      ![((dr : ℂ) + ↑(r t) * Complex.I * ↑dθ) * Complex.exp (Complex.I * ↑(θ t)),
        ((dr : ℂ) - ↑(r t) * Complex.I * ↑dθ) * Complex.exp (-Complex.I * ↑(θ t))] t :=
  hasDerivAt_pi.mpr fun j ↦ by
    fin_cases j <;> [exact hasDerivAt_polarPair_zero hr hθ; exact hasDerivAt_polarPair_one hr hθ]
/-- Planar rotation matrix `Q(a) = ![![cos a, sin a], ![-sin a, cos a]]`. -/
noncomputable def polarRotMatrix (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos a, Real.sin a], ![-Real.sin a, Real.cos a]]
theorem polarRotMatrix_def (a : ℝ) :
    polarRotMatrix a = Matrix.of ![![Real.cos a, Real.sin a], ![-Real.sin a, Real.cos a]] := rfl
@[simp] theorem polarRotMatrix_zero_zero (a : ℝ) : polarRotMatrix a 0 0 = Real.cos a := rfl
@[simp] theorem polarRotMatrix_zero_one (a : ℝ) : polarRotMatrix a 0 1 = Real.sin a := rfl
@[simp] theorem polarRotMatrix_one_zero (a : ℝ) : polarRotMatrix a 1 0 = -Real.sin a := rfl
@[simp] theorem polarRotMatrix_one_one (a : ℝ) : polarRotMatrix a 1 1 = Real.cos a := rfl
@[simp] theorem polarRotMatrix_zero : polarRotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Trigonometric real-part projection `Re(S) cos(r p) + Im(S) sin(r p)`. -/
noncomputable def frcCosTerm (S : ℂ) (r p : ℝ) : ℝ :=
  S.re * Real.cos (r * p) + S.im * Real.sin (r * p)
theorem frcCosTerm_def (S : ℂ) (r p : ℝ) :
    frcCosTerm S r p = S.re * Real.cos (r * p) + S.im * Real.sin (r * p) := rfl
/-- Trigonometric imaginary-part projection `-Re(S) sin(r p) + Im(S) cos(r p)`. -/
noncomputable def frcSinTerm (S : ℂ) (r p : ℝ) : ℝ :=
  -S.re * Real.sin (r * p) + S.im * Real.cos (r * p)
theorem frcSinTerm_def (S : ℂ) (r p : ℝ) :
    frcSinTerm S r p = -S.re * Real.sin (r * p) + S.im * Real.cos (r * p) := rfl
@[simp] theorem frcCosTerm_zero_left (r p : ℝ) : frcCosTerm 0 r p = 0 := by simp [frcCosTerm]
@[simp] theorem frcSinTerm_zero_left (r p : ℝ) : frcSinTerm 0 r p = 0 := by simp [frcSinTerm]
@[simp] theorem frcCosTerm_zero_right (z : ℂ) (r : ℝ) : frcCosTerm z r 0 = z.re := by
  simp [frcCosTerm]
@[simp] theorem frcSinTerm_zero_right (z : ℂ) (r : ℝ) : frcSinTerm z r 0 = z.im := by
  simp [frcSinTerm]
/-- Action of `polarRotMatrix (r * p)` on `![S.re, S.im]`. -/
theorem polarRotMatrix_mulVec (S : ℂ) (r p : ℝ) :
    polarRotMatrix (r * p) *ᵥ ![S.re, S.im] = ![frcCosTerm S r p, frcSinTerm S r p] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, frcCosTerm, frcSinTerm] <;> ring
private lemma exp_neg_I_eq_mk (α : ℝ) :
    Complex.exp (-Complex.I * (α : ℂ)) = ⟨Real.cos α, -Real.sin α⟩ := by
  rw [show -Complex.I * (α : ℂ) = (-(α : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im] <;> ring
/-- Real part of `S * exp(-i * (r * p))` equals `frcCosTerm S r p`. -/
theorem re_mul_exp_neg_I (S : ℂ) (r p : ℝ) :
    (S * Complex.exp (-Complex.I * ((r * p : ℝ) : ℂ))).re = frcCosTerm S r p := by
  rw [exp_neg_I_eq_mk]; simp only [Complex.mul_re, frcCosTerm]; ring
/-- Imaginary part of `S * exp(-i * (r * p))` equals `frcSinTerm S r p`. -/
theorem im_mul_exp_neg_I (S : ℂ) (r p : ℝ) :
    (S * Complex.exp (-Complex.I * ((r * p : ℝ) : ℂ))).im = frcSinTerm S r p := by
  rw [exp_neg_I_eq_mk]; simp only [Complex.mul_im, frcSinTerm]; ring
/-- Phase derivative `∂_ψ c_{m,κ}(ψ) = r * d_{m,κ}(ψ)`. -/
theorem hasDerivAt_frcCosTerm (S : ℂ) (r p : ℝ) :
    HasDerivAt (frcCosTerm S r) (r * frcSinTerm S r p) p := by
  have h : HasDerivAt (r * ·) r p := by simpa using (hasDerivAt_id p).const_mul r
  exact (((Real.hasDerivAt_cos _).comp p h |>.const_mul S.re).fun_add
    ((Real.hasDerivAt_sin _).comp p h |>.const_mul S.im)).congr_deriv (by simp [frcSinTerm]; ring)
/-- Phase derivative `∂_ψ d_{m,κ}(ψ) = -r * c_{m,κ}(ψ)`. -/
theorem hasDerivAt_frcSinTerm (S : ℂ) (r p : ℝ) :
    HasDerivAt (frcSinTerm S r) (-r * frcCosTerm S r p) p := by
  have h : HasDerivAt (r * ·) r p := by simpa using (hasDerivAt_id p).const_mul r
  exact (((Real.hasDerivAt_sin _).comp p h |>.const_mul (-S.re)).fun_add
    ((Real.hasDerivAt_cos _).comp p h |>.const_mul S.im)).congr_deriv (by simp [frcCosTerm]; ring)

/-! ### 2. Resonance Angular Cancellation and Polar Residual Definitions -/
/-- Polar monomial expansion of `evalMonomial (polarPair r θ) m * exp(-i * θ)`. -/
theorem evalMonomial_polarPair_mul_exp_neg_I (r θ : ℝ) (m : Fin 2 →₀ ℕ) :
    evalMonomial (polarPair r θ) m * Complex.exp (-Complex.I * ↑θ) = (r : ℂ) ^ m.degree *
      Complex.exp (Complex.I * ↑θ * (((m 0 : ℤ) - (m 1 : ℤ) - 1 : ℤ) : ℂ)) := by
  rw [evalMonomial_def, Fin.prod_univ_two, polarPair_zero, polarPair_one, mul_pow, mul_pow,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Finsupp.degree_eq_sum, Fin.sum_univ_two, pow_add]
  have hexp : Complex.exp (↑(m 0) * (Complex.I * ↑θ)) * Complex.exp (↑(m 1) * (-Complex.I * ↑θ)) *
      Complex.exp (-Complex.I * ↑θ) =
      Complex.exp (Complex.I * ↑θ * (((m 0 : ℤ) - (m 1 : ℤ) - 1 : ℤ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination ((r : ℂ) ^ m 0 * (r : ℂ) ^ m 1) * hexp
/-- Autonomous normal-form angular cancellation when `m 0 - m 1 - 1 = 0`. -/
theorem evalMonomial_polarPair_aut_cancel (r θ : ℝ) {m : Fin 2 →₀ ℕ}
    (hm : (m 0 : ℤ) - (m 1 : ℤ) - 1 = 0) :
    evalMonomial (polarPair r θ) m * Complex.exp (-Complex.I * ↑θ) = (r : ℂ) ^ m.degree := by
  rw [evalMonomial_polarPair_mul_exp_neg_I, hm]; simp
/-- Non-autonomous phase-shift identity under `κ = (1 - m_0 + m_1) κ_0` and `ψ = θ - κ_0 φ`. -/
theorem evalMonomial_polarPair_nonaut_phaseShift (r θ φ : ℝ) {k₀ k : ℤ} (hk₀ : k₀ ≠ 0)
    {m : Fin 2 →₀ ℕ} (hres : k = (1 - (m 0 : ℤ) + (m 1 : ℤ)) * k₀) :
    let psi := θ - (k₀ : ℝ) * φ
    Complex.exp (Complex.I * ↑k * ↑φ) * evalMonomial (polarPair r θ) m *
      Complex.exp (-Complex.I * ↑θ) =
        (r : ℂ) ^ m.degree * Complex.exp (-Complex.I * ((((k : ℝ) / (k₀ : ℝ)) * psi : ℝ) : ℂ)) := by
  intro psi; rw [mul_assoc, evalMonomial_polarPair_mul_exp_neg_I, mul_left_comm, ← Complex.exp_add,
    show (k : ℝ) / (k₀ : ℝ) = ((1 - (m 0 : ℤ) + (m 1 : ℤ) : ℤ) : ℝ) by
      rw [hres, Int.cast_mul, mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr hk₀)]]
  congr 2; dsimp [psi]; rw [hres]; push_cast; ring
/-- Autonomous radial polynomial `a(ρ) = ∑_{m ∈ sA} Re(R^1_m) ρ^{|m|}` of the polar ROM. -/
def frcAutReal (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (r : ℝ) : ℝ :=
  ∑ m ∈ sA, (R1 m).re * r ^ m.degree
theorem frcAutReal_def (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (r : ℝ) :
    frcAutReal sA R1 r = ∑ m ∈ sA, (R1 m).re * r ^ m.degree := rfl
/-- Autonomous detuned angular polynomial `b(ρ, Ω) = ∑_{m ∈ sA} Im(R^1_m) ρ^{|m|} - κ₀ ρ Ω`. -/
def frcAutImag (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (k₀ : ℤ) (r Om : ℝ) : ℝ :=
  (∑ m ∈ sA, (R1 m).im * r ^ m.degree) - (k₀ : ℝ) * r * Om
theorem frcAutImag_def (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (k₀ : ℤ) (r Om : ℝ) :
    frcAutImag sA R1 k₀ r Om = (∑ m ∈ sA, (R1 m).im * r ^ m.degree) - ↑k₀ * r * Om := rfl
section PolarResidualDefs
variable (sA : Finset (Fin 2 →₀ ℕ)) (sN : Finset ((Fin 2 →₀ ℕ) × ℤ))
  (R1 : (Fin 2 →₀ ℕ) → ℂ) (S0 : ℂ) (S1 : ((Fin 2 →₀ ℕ) × ℤ) → ℂ) (k₀ : ℤ)
/-- Polar forced-response residual `r(ρ, ψ, Ω) : Fin 2 → ℝ` on a 2D normal-form SSM. -/
noncomputable def frcPolarResidual (eps r ψ Om : ℝ) : Fin 2 → ℝ :=
  ![frcAutReal sA R1 r, frcAutImag sA R1 k₀ r Om] + eps • (polarRotMatrix ψ *ᵥ ![S0.re, S0.im] +
    ∑ mk ∈ sN, (r ^ mk.1.degree) •
      (polarRotMatrix ((↑mk.2 / ↑k₀) * ψ) *ᵥ ![(S1 mk).re, (S1 mk).im]))
theorem frcPolarResidual_def (eps r ψ Om : ℝ) : frcPolarResidual sA sN R1 S0 S1 k₀ eps r ψ Om =
    ![frcAutReal sA R1 r, frcAutImag sA R1 k₀ r Om] + eps • (polarRotMatrix ψ *ᵥ ![S0.re, S0.im] +
      ∑ mk ∈ sN, (r ^ mk.1.degree) •
        (polarRotMatrix ((↑mk.2 / ↑k₀) * ψ) *ᵥ ![(S1 mk).re, (S1 mk).im])) := rfl
/-- First coordinate of `frcPolarResidual` expanded via `frcCosTerm`. -/
theorem frcPolarResidual_zero (eps r ψ Om : ℝ) :
    frcPolarResidual sA sN R1 S0 S1 k₀ eps r ψ Om 0 = frcAutReal sA R1 r + eps *
      (frcCosTerm S0 1 ψ + ∑ mk ∈ sN, r ^ mk.1.degree * frcCosTerm (S1 mk) (↑mk.2 / ↑k₀) ψ) := by
  rw [frcPolarResidual_def, show polarRotMatrix ψ = polarRotMatrix (1 * ψ) by rw [one_mul],
    Pi.add_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply]
  simp only [Matrix.cons_val_zero, Pi.smul_apply, polarRotMatrix_mulVec, smul_eq_mul]
/-- Second coordinate of `frcPolarResidual` expanded via `frcSinTerm`. -/
theorem frcPolarResidual_one (eps r ψ Om : ℝ) :
    frcPolarResidual sA sN R1 S0 S1 k₀ eps r ψ Om 1 = frcAutImag sA R1 k₀ r Om + eps *
      (frcSinTerm S0 1 ψ + ∑ mk ∈ sN, r ^ mk.1.degree * frcSinTerm (S1 mk) (↑mk.2 / ↑k₀) ψ) := by
  rw [frcPolarResidual_def, show polarRotMatrix ψ = polarRotMatrix (1 * ψ) by rw [one_mul],
    Pi.add_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply]
  simp only [cons_val_one, cons_val_zero, Pi.smul_apply, polarRotMatrix_mulVec, smul_eq_mul]
/-- Conjugate-symmetric 2D complex SSM reduced vector field. -/
noncomputable def frcComplexReducedField (eps : ℝ) (q : Fin 2 → ℂ) (phi : Fin 1 → ℝ) : Fin 2 → ℂ :=
  let c := (∑ m ∈ sA, R1 m * evalMonomial q m) + ↑eps * (S0 * Complex.exp (Complex.I * ↑k₀ *
    ↑(phi 0)) + ∑ mk ∈ sN, S1 mk * Complex.exp (Complex.I * ↑mk.2 * ↑(phi 0)) * evalMonomial q mk.1)
  ![c, star c]
theorem frcComplexReducedField_def (eps : ℝ) (q : Fin 2 → ℂ) (phi : Fin 1 → ℝ) :
    frcComplexReducedField sA sN R1 S0 S1 k₀ eps q phi =
      let c := (∑ m ∈ sA, R1 m * evalMonomial q m) + ↑eps * (S0 * Complex.exp (Complex.I * ↑k₀ *
        ↑(phi 0)) + ∑ mk ∈ sN, S1 mk * Complex.exp (Complex.I * ↑mk.2 * ↑(phi 0)) *
          evalMonomial q mk.1); ![c, star c] := rfl
/-- Autonomous planar polar vector field `x ↦ ![r_0(x_0, x_1, Ω), r_1(x_0, x_1, Ω) / x_0]`. -/
noncomputable def frcPolarVectorField (eps Om : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![frcPolarResidual sA sN R1 S0 S1 k₀ eps (x 0) (x 1) Om 0,
    frcPolarResidual sA sN R1 S0 S1 k₀ eps (x 0) (x 1) Om 1 / x 0]
theorem frcPolarVectorField_def (eps Om : ℝ) (x : Fin 2 → ℝ) :
    frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om x =
      ![frcPolarResidual sA sN R1 S0 S1 k₀ eps (x 0) (x 1) Om 0,
        frcPolarResidual sA sN R1 S0 S1 k₀ eps (x 0) (x 1) Om 1 / x 0] := rfl
@[simp] theorem frcPolarVectorField_zero_coord (eps Om : ℝ) (x : Fin 2 → ℝ) :
    frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om x 0 =
      frcPolarResidual sA sN R1 S0 S1 k₀ eps (x 0) (x 1) Om 0 := rfl
@[simp] theorem frcPolarVectorField_one_coord (eps Om : ℝ) (x : Fin 2 → ℝ) :
    frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om x 1 =
      frcPolarResidual sA sN R1 S0 S1 k₀ eps (x 0) (x 1) Om 1 / x 0 := rfl
end PolarResidualDefs

/-! ### 3. Polar Dynamics Equivalence and Periodic Steady-State Lifting -/
/-- Steady-state polar coordinates define a `(2 * π / Om)`-periodic orbit when `Om ≠ 0`. -/
theorem periodic_polarPair_steadyState (r₀ ψ₀ φ₀ : ℝ) (k₀ : ℤ) {Om : ℝ} (hOm : Om ≠ 0) :
    Function.Periodic (fun t : ℝ ↦ polarPair r₀ (ψ₀ + ↑k₀ * (φ₀ + Om * t))) (2 * Real.pi / Om) := by
  intro t; ext j
  have hs : ψ₀ + ↑k₀ * (φ₀ + Om * (t + 2 * Real.pi / Om)) =
      (ψ₀ + ↑k₀ * (φ₀ + Om * t)) + ↑k₀ * (2 * Real.pi) := by
    rw [mul_add Om, mul_div_cancel₀ _ hOm]; ring
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, polarPair_zero, polarPair_one, hs]
  · rw [show Complex.I * ↑((ψ₀ + ↑k₀ * (φ₀ + Om * t)) + ↑k₀ * (2 * Real.pi)) =
      Complex.I * ↑(ψ₀ + ↑k₀ * (φ₀ + Om * t)) + ↑k₀ * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [show -Complex.I * ↑((ψ₀ + ↑k₀ * (φ₀ + Om * t)) + ↑k₀ * (2 * Real.pi)) =
      -Complex.I * ↑(ψ₀ + ↑k₀ * (φ₀ + Om * t)) + ↑(-k₀) * (2 * ↑Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
section PolarDynamicsAndLift
variable {sA : Finset (Fin 2 →₀ ℕ)} {sN : Finset ((Fin 2 →₀ ℕ) × ℤ)}
  {R1 : (Fin 2 →₀ ℕ) → ℂ} {S0 : ℂ} {S1 : ((Fin 2 →₀ ℕ) × ℤ) → ℂ} {k₀ : ℤ}
/-- Equivalence between the complex normal-form reduced equation and `frcPolarResidual`. -/
theorem polar_reduced_ode_iff (hk₀ : k₀ ≠ 0) (hAut : ∀ m ∈ sA, (m 0 : ℤ) - (m 1 : ℤ) - 1 = 0)
    (hNonaut : ∀ mk ∈ sN, mk.2 = (1 - (mk.1 0 : ℤ) + (mk.1 1 : ℤ)) * k₀)
    (eps r θ φ dr dθ Om : ℝ) :
    (dr : ℂ) * Complex.exp (Complex.I * ↑θ) + ↑r * Complex.I * ↑dθ * Complex.exp (Complex.I * ↑θ) =
      (∑ m ∈ sA, R1 m * evalMonomial (polarPair r θ) m) + ↑eps * (S0 * Complex.exp (Complex.I *
        ↑k₀ * ↑φ) + ∑ mk ∈ sN, S1 mk * Complex.exp (Complex.I * ↑mk.2 * ↑φ) *
          evalMonomial (polarPair r θ) mk.1) ↔
      ![dr, r * (dθ - ↑k₀ * Om)] = frcPolarResidual sA sN R1 S0 S1 k₀ eps r (θ - ↑k₀ * φ) Om := by
  set psi : ℝ := θ - ↑k₀ * φ
  let ePos := Complex.exp (Complex.I * ↑θ); let eNeg := Complex.exp (-Complex.I * ↑θ)
  have heCancel : ePos * eNeg = 1 := by dsimp [ePos, eNeg]; rw [← Complex.exp_add]; simp
  rw [show (dr : ℂ) * ePos + ↑r * Complex.I * ↑dθ * ePos = ((dr : ℂ) + ↑r * Complex.I * ↑dθ) * ePos
      by ring, show ∀ u v : ℂ, u * ePos = v ↔ u = v * eNeg from fun u v ↦
      ⟨fun h ↦ by rw [← h, mul_assoc, heCancel, mul_one], fun h ↦
        mul_right_cancel₀ (Complex.exp_ne_zero _) (by rw [mul_assoc, heCancel, mul_one, h])⟩]
  have hAutSum : (∑ m ∈ sA, R1 m * evalMonomial (polarPair r θ) m) * eNeg =
      ∑ m ∈ sA, ((r ^ m.degree : ℝ) : ℂ) * R1 m := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m hm ↦ by
      rw [mul_assoc, evalMonomial_polarPair_aut_cancel r θ (hAut m hm), ← Complex.ofReal_pow,
        mul_comm]
  have hNonautSum : (∑ mk ∈ sN, S1 mk * Complex.exp (Complex.I * ↑mk.2 * ↑φ) *
        evalMonomial (polarPair r θ) mk.1) * eNeg = ∑ mk ∈ sN, ((r ^ mk.1.degree : ℝ) : ℂ) *
      (S1 mk * Complex.exp (-Complex.I * ((((mk.2 : ℝ) / (k₀ : ℝ)) * psi : ℝ) : ℂ))) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun mk hmk ↦ ?_
    have hps := evalMonomial_polarPair_nonaut_phaseShift r θ φ hk₀ (hNonaut mk hmk)
    dsimp only at hps; rw [show S1 mk * Complex.exp (Complex.I * ↑mk.2 * ↑φ) *
      evalMonomial (polarPair r θ) mk.1 * eNeg = S1 mk * (Complex.exp (Complex.I * ↑mk.2 * ↑φ) *
        evalMonomial (polarPair r θ) mk.1 * eNeg) by dsimp [eNeg]; ring, hps, ← Complex.ofReal_pow]
    ring
  rw [add_mul, hAutSum, mul_assoc (eps : ℂ), add_mul, show S0 * Complex.exp (Complex.I * ↑k₀ *
      ↑φ) * eNeg = S0 * Complex.exp (-Complex.I * ↑(1 * psi)) by
        dsimp [eNeg, psi]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring,
    hNonautSum, Complex.ext_iff, show ((dr : ℂ) + ↑r * Complex.I * ↑dθ).re = dr by simp,
    show ((dr : ℂ) + ↑r * Complex.I * ↑dθ).im = r * dθ by simp]
  simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, re_mul_exp_neg_I, im_mul_exp_neg_I,
    mul_comm (r ^ _ : ℝ) ((R1 _).re), mul_comm (r ^ _ : ℝ) ((R1 _).im)]
  rw [← frcAutReal_def, ← frcPolarResidual_zero (Om := Om)]
  simp only [funext_iff, Fin.forall_fin_two, cons_val_zero, cons_val_one, frcPolarResidual_one,
    frcAutImag_def]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩⟩
/-- Equivalence between the 2D complex normal-form reduced ODE and the polar ODE `[ρ', ρ ψ'] = r`
along differentiable polar trajectories `(rho, theta)` and phase `phi`. -/
theorem polar_reduced_dynamics_iff (hk₀ : k₀ ≠ 0) (hAut : ∀ m ∈ sA, (m 0 : ℤ) - (m 1 : ℤ) - 1 = 0)
    (hNonaut : ∀ mk ∈ sN, mk.2 = (1 - (mk.1 0 : ℤ) + (mk.1 1 : ℤ)) * k₀)
    {rho theta phi : ℝ → ℝ} {drho dtheta Om eps t : ℝ} (hrho : HasDerivAt rho drho t)
    (htheta : HasDerivAt theta dtheta t) (hphi : HasDerivAt phi Om t) :
    let psi := fun τ ↦ theta τ - ↑k₀ * phi τ
    HasDerivAt psi (dtheta - ↑k₀ * Om) t ∧ (HasDerivAt (fun τ ↦ polarPair (rho τ) (theta τ) 0)
        (frcComplexReducedField sA sN R1 S0 S1 k₀ eps (polarPair (rho t) (theta t))
          (fun _ ↦ phi t) 0) t ↔ ![drho, rho t * (dtheta - ↑k₀ * Om)] =
            frcPolarResidual sA sN R1 S0 S1 k₀ eps (rho t) (psi t) Om) := by
  intro psi; refine ⟨htheta.fun_sub (hphi.const_mul ↑k₀), ?_⟩
  have hp0 := hasDerivAt_polarPair_zero hrho htheta
  rw [frcComplexReducedField_def, cons_val_zero, ← polar_reduced_ode_iff (R1 := R1)
    (S0 := S0) (S1 := S1) hk₀ hAut hNonaut eps (rho t) (theta t) (phi t) drho dtheta Om, ← add_mul]
  exact ⟨fun h ↦ hp0.unique h, fun h ↦ h ▸ hp0⟩
/-- For nonzero amplitude `r₀ ≠ 0`, `frcPolarVectorField` vanishes iff `frcPolarResidual`
vanishes. -/
theorem frcPolarVectorField_eq_zero_iff {eps r₀ ψ₀ Om : ℝ} (hr₀ : r₀ ≠ 0) :
    frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om ![r₀, ψ₀] = 0 ↔
      frcPolarResidual sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om = 0 := by
  simp [funext_iff, Fin.forall_fin_two, hr₀]
/-- Every zero of `frcPolarResidual` yields a global solution of `frcComplexReducedField` on `ℝ`. -/
theorem hasDerivAt_polarPair_steadyState (hk₀ : k₀ ≠ 0)
    (hAut : ∀ m ∈ sA, (m 0 : ℤ) - (m 1 : ℤ) - 1 = 0)
    (hNonaut : ∀ mk ∈ sN, mk.2 = (1 - (mk.1 0 : ℤ) + (mk.1 1 : ℤ)) * k₀) {eps r₀ ψ₀ φ₀ Om : ℝ}
    (hzero : frcPolarResidual sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om = 0) (t : ℝ) :
    let p := fun τ : ℝ ↦ polarPair r₀ (ψ₀ + ↑k₀ * (φ₀ + Om * τ))
    let phiVec := fun τ : ℝ ↦ (fun _ : Fin 1 ↦ φ₀) + τ • (fun _ : Fin 1 ↦ Om)
    HasDerivAt p (frcComplexReducedField sA sN R1 S0 S1 k₀ eps (p t) (phiVec t)) t := by
  intro p phiVec; have hphi : HasDerivAt (fun τ : ℝ ↦ φ₀ + Om * τ) Om t := by
    simpa using (hasDerivAt_const t φ₀).fun_add ((hasDerivAt_id t).const_mul Om)
  have htheta : HasDerivAt (fun τ : ℝ ↦ ψ₀ + ↑k₀ * (φ₀ + Om * τ)) (↑k₀ * Om) t := by
    simpa using (hasDerivAt_const t ψ₀).fun_add (hphi.const_mul ↑k₀)
  have hp0 : HasDerivAt (fun τ ↦ p τ 0)
      (frcComplexReducedField sA sN R1 S0 S1 k₀ eps (p t) (phiVec t) 0) t :=
    (show (fun _ : Fin 1 ↦ φ₀ + Om * t) = phiVec t by ext _; simp [phiVec, mul_comm Om t]) ▸
      ((polar_reduced_dynamics_iff (R1 := R1) (S0 := S0) (S1 := S1) (eps := eps) hk₀ hAut hNonaut
        (hasDerivAt_const t r₀) htheta hphi).2.mpr (by
          dsimp only; rw [show (ψ₀ + ↑k₀ * (φ₀ + Om * t)) - ↑k₀ * (φ₀ + Om * t) = ψ₀ by ring,
            hzero, sub_self, mul_zero]; ext i; fin_cases i <;> rfl))
  have hp1 : HasDerivAt (fun τ ↦ p τ 1)
      (frcComplexReducedField sA sN R1 S0 S1 k₀ eps (p t) (phiVec t) 1) t := by
    rw [show (fun τ ↦ p τ 1) = fun τ ↦ Complex.conjCLE (p τ 0) from
      funext fun _ ↦ (star_polarPair_zero _ _).symm, frcComplexReducedField_def]
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := p t 0)).comp_hasDerivAt t hp0
  exact hasDerivAt_pi.mpr fun j ↦ by fin_cases j <;> [exact hp0; exact hp1]
/-- Every zero of `frcPolarResidual` lifts via a `2π`-periodic invariant SSM parametrization `W_eps`
to a `(2 * π / Om)`-periodic orbit solving the full first-order system. -/
theorem frc_periodic_lift_of_residual_eq_zero {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} {F : (ι → 𝕜) → ι → 𝕜} {G : (Fin 1 → ℝ) → (ι → 𝕜) → ι → 𝕜}
    (hk₀ : k₀ ≠ 0) (hAut : ∀ m ∈ sA, (m 0 : ℤ) - (m 1 : ℤ) - 1 = 0)
    (hNonaut : ∀ mk ∈ sN, mk.2 = (1 - (mk.1 0 : ℤ) + (mk.1 1 : ℤ)) * k₀) {eps r₀ ψ₀ φ₀ Om : ℝ}
    (hOm : Om ≠ 0) (hzero : frcPolarResidual sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om = 0)
    {W_eps : (Fin 2 → ℂ) → (Fin 1 → ℝ) → ι → 𝕜}
    (hW_per : ∀ q ph, W_eps q (ph + fun _ ↦ 2 * Real.pi) = W_eps q ph)
    (hW_diff : ∀ t : ℝ, DifferentiableAt ℝ (Function.uncurry W_eps)
      (polarPair r₀ (ψ₀ + ↑k₀ * (φ₀ + Om * t)), (fun _ : Fin 1 ↦ φ₀) + t • (fun _ : Fin 1 ↦ Om)))
    (hinv : ∀ t : ℝ, invarianceResidual A B F G (fun _ : Fin 1 ↦ Om) eps W_eps
      (frcComplexReducedField sA sN R1 S0 S1 k₀ eps) (polarPair r₀ (ψ₀ + ↑k₀ * (φ₀ + Om * t)))
      ((fun _ : Fin 1 ↦ φ₀) + t • (fun _ : Fin 1 ↦ Om)) = 0) :
    let p := fun t : ℝ ↦ polarPair r₀ (ψ₀ + ↑k₀ * (φ₀ + Om * t))
    let phiVec := fun t : ℝ ↦ (fun _ : Fin 1 ↦ φ₀) + t • (fun _ : Fin 1 ↦ Om)
    let z := fun t : ℝ ↦ W_eps (p t) (phiVec t)
    Function.Periodic p (2 * Real.pi / Om) ∧ Function.Periodic z (2 * Real.pi / Om) ∧
      ∀ t : ℝ, ∃ dz : ι → 𝕜, HasDerivAt z dz t ∧
        B *ᵥ dz = A *ᵥ z t + F (z t) + (eps : 𝕜) • G (phiVec t) (z t) := by
  intro p phiVec z; have hp_per := periodic_polarPair_steadyState r₀ ψ₀ φ₀ k₀ hOm
  refine ⟨hp_per, periodic_lift_of_periodic_reduced hp_per fun q ph ↦ by
    rw [show (2 * Real.pi / Om) • (fun _ : Fin 1 ↦ Om) = fun _ ↦ 2 * Real.pi by
      ext _; simp [div_mul_cancel₀ _ hOm]]; exact hW_per q ph, fun t ↦ ?_⟩
  exact lift_trajectory_of_invarianceResidual_eq_zero (hW_diff t).hasFDerivAt
    (hasDerivAt_polarPair_steadyState hk₀ hAut hNonaut hzero t) (hasDerivAt_pi.mpr fun _ ↦ by
      simpa [phiVec] using (hasDerivAt_const t φ₀).fun_add ((hasDerivAt_id t).mul_const Om))
    (hinv t)
end PolarDynamicsAndLift

/-! ### 4. Exact Fréchet Jacobian and Hyperbolic Stability -/
/-- Radial derivative `∂_ρ a(ρ) = ∑_{m ∈ sA} Re(R^1_m) |m| ρ^{|m|-1}` via integer powers. -/
noncomputable def frcAutRealDeriv (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (r : ℝ) : ℝ :=
  ∑ m ∈ sA, (R1 m).re * (m.degree : ℝ) * r ^ ((m.degree : ℤ) - 1)
theorem frcAutRealDeriv_def (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (r : ℝ) :
    frcAutRealDeriv sA R1 r = ∑ m ∈ sA, (R1 m).re * (m.degree : ℝ) * r ^ ((m.degree : ℤ) - 1) := rfl
/-- Radial derivative `∂_ρ (b(ρ, Ω)/ρ) = ∑_{m ∈ sA} Im(R^1_m) (|m|-1) ρ^{|m|-2}` via `zpow`. -/
noncomputable def frcAutAngDeriv (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (r : ℝ) : ℝ :=
  ∑ m ∈ sA, (R1 m).im * ((m.degree : ℝ) - 1) * r ^ ((m.degree : ℤ) - 2)
theorem frcAutAngDeriv_def (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (r : ℝ) :
    frcAutAngDeriv sA R1 r =
      ∑ m ∈ sA, (R1 m).im * ((m.degree : ℝ) - 1) * r ^ ((m.degree : ℤ) - 2) := rfl
private lemma pow_div_self_eq_zpow {r : ℝ} (hr : r ≠ 0) (d : ℕ) : r ^ d / r = r ^ ((d : ℤ) - 1) :=
  by rw [← zpow_natCast, div_eq_mul_inv, ← _root_.zpow_neg_one, ← zpow_add₀ hr, ← sub_eq_add_neg]
private lemma hasDerivAt_zpow_pred {r : ℝ} (hr : r ≠ 0) (d : ℕ) :
    HasDerivAt (fun x : ℝ ↦ x ^ ((d : ℤ) - 1)) (((d : ℝ) - 1) * r ^ ((d : ℤ) - 2)) r := by
  refine (hasDerivAt_zpow ((d : ℤ) - 1) r (Or.inl hr)).congr_deriv ?_
  rw [show ((d : ℤ) - 1) - 1 = (d : ℤ) - 2 by omega]; push_cast; ring
/-- Exact derivative `∂_ρ a(ρ) = frcAutRealDeriv sA R1 r` for `r ≠ 0`. -/
theorem hasDerivAt_frcAutReal (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ)
    {r : ℝ} (hr : r ≠ 0) : HasDerivAt (frcAutReal sA R1) (frcAutRealDeriv sA R1 r) r := by
  rw [frcAutRealDeriv_def]; change HasDerivAt (fun x ↦ ∑ m ∈ sA, (R1 m).re * x ^ m.degree) _ _
  exact HasDerivAt.fun_sum fun m (_ : m ∈ sA) ↦ by simpa [zpow_natCast, mul_assoc] using
    (hasDerivAt_zpow (m.degree : ℤ) r (Or.inl hr)).const_mul (R1 m).re
/-- Closed-form identity for `deriv (frcAutReal sA R1) r` when `r ≠ 0`. -/
theorem deriv_frcAutReal (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) {r : ℝ} (hr : r ≠ 0) :
    deriv (frcAutReal sA R1) r = frcAutRealDeriv sA R1 r := (hasDerivAt_frcAutReal sA R1 hr).deriv
/-- Exact derivative `∂_ρ (b(ρ, Ω)/ρ) = frcAutAngDeriv sA R1 r` for `r ≠ 0`. -/
theorem hasDerivAt_frcAutImag_div (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (k₀ : ℤ)
    (Om : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x ↦ frcAutImag sA R1 k₀ x Om / x) (frcAutAngDeriv sA R1 r) r := by
  have heq : (fun x ↦ frcAutImag sA R1 k₀ x Om / x) =ᶠ[𝓝 r]
      fun x ↦ (∑ m ∈ sA, (R1 m).im * x ^ ((m.degree : ℤ) - 1)) - ↑k₀ * Om := by
    filter_upwards [eventually_ne_nhds hr] with x hx; rw [frcAutImag_def, sub_div, Finset.sum_div,
      show (k₀ : ℝ) * x * Om / x = ↑k₀ * Om by rw [mul_right_comm, mul_div_cancel_right₀ _ hx]]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_div_assoc, pow_div_self_eq_zpow hx]
  exact ((HasDerivAt.fun_sum fun m (_ : m ∈ sA) ↦ ((hasDerivAt_zpow_pred hr m.degree).const_mul
    (R1 m).im).congr_deriv (by ring)).sub_const (↑k₀ * Om)).congr_of_eventuallyEq heq
/-- Closed-form identity for `deriv (fun x ↦ frcAutImag sA R1 k₀ x Om / x) r`. -/
theorem deriv_frcAutImag_div (sA : Finset (Fin 2 →₀ ℕ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (k₀ : ℤ) (Om : ℝ)
    {r : ℝ} (hr : r ≠ 0) :
    deriv (fun x ↦ frcAutImag sA R1 k₀ x Om / x) r = frcAutAngDeriv sA R1 r :=
  (hasDerivAt_frcAutImag_div sA R1 k₀ Om hr).deriv
private abbrev coordProj (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
private lemma hasFDerivAt_comp_fst {u : ℝ → ℝ} {rho psi du : ℝ} (hu : HasDerivAt u du rho) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ u (x 0)) (du • coordProj 0) ![rho, psi] :=
  (hu.hasFDerivAt.comp ![rho, psi] (coordProj 0).hasFDerivAt).congr_fderiv (by ext v; simp; ring)
private lemma hasFDerivAt_comp_snd {v : ℝ → ℝ} {rho psi dv : ℝ} (hv : HasDerivAt v dv psi) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ v (x 1)) (dv • coordProj 1) ![rho, psi] :=
  (hv.hasFDerivAt.comp ![rho, psi] (coordProj 1).hasFDerivAt).congr_fderiv (by ext w; simp; ring)
private lemma hasFDerivAt_mul_coords {u v : ℝ → ℝ} {rho psi du dv : ℝ} (hu : HasDerivAt u du rho)
    (hv : HasDerivAt v dv psi) : HasFDerivAt (fun x : Fin 2 → ℝ ↦ u (x 0) * v (x 1))
      ((du * v psi) • coordProj 0 + (u rho * dv) • coordProj 1) ![rho, psi] :=
  ((hasFDerivAt_comp_fst (psi := psi) hu).mul (hasFDerivAt_comp_snd (rho := rho) hv)).congr_fderiv
    (by ext w; simp; ring)
section PolarJacobian
variable (sA : Finset (Fin 2 →₀ ℕ)) (sN : Finset ((Fin 2 →₀ ℕ) × ℤ))
  (R1 : (Fin 2 →₀ ℕ) → ℂ) (S0 : ℂ) (S1 : ((Fin 2 →₀ ℕ) × ℤ) → ℂ) (k₀ : ℤ)
/-- Polar Jacobian matrix `J : Matrix (Fin 2) (Fin 2) ℝ` of `frcPolarVectorField`. -/
noncomputable def frcPolarJacobian (eps r ψ Om : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![deriv (frcAutReal sA R1) r, 0],
      ![deriv (fun x ↦ frcAutImag sA R1 k₀ x Om / x) r, 0]] +
    eps • (Matrix.of ![![0, frcSinTerm S0 1 ψ], ![-frcSinTerm S0 1 ψ / r ^ 2, -frcCosTerm S0 1 ψ /
      r]] + ∑ mk ∈ sN, let q := (mk.2 : ℝ) / (k₀ : ℝ)
        Matrix.of ![![frcCosTerm (S1 mk) q ψ * ↑mk.1.degree * r ^ ((mk.1.degree : ℤ) - 1),
          q * frcSinTerm (S1 mk) q ψ * r ^ mk.1.degree],
          ![frcSinTerm (S1 mk) q ψ * (↑mk.1.degree - 1) * r ^ ((mk.1.degree : ℤ) - 2),
            -q * frcCosTerm (S1 mk) q ψ * r ^ ((mk.1.degree : ℤ) - 1)]])
theorem frcPolarJacobian_def (eps r ψ Om : ℝ) : frcPolarJacobian sA sN R1 S0 S1 k₀ eps r ψ Om =
    Matrix.of ![![deriv (frcAutReal sA R1) r, 0],
        ![deriv (fun x ↦ frcAutImag sA R1 k₀ x Om / x) r, 0]] +
      eps • (Matrix.of ![![0, frcSinTerm S0 1 ψ], ![-frcSinTerm S0 1 ψ / r ^ 2,
        -frcCosTerm S0 1 ψ / r]] + ∑ mk ∈ sN, let q := (mk.2 : ℝ) / (k₀ : ℝ)
          Matrix.of ![![frcCosTerm (S1 mk) q ψ * ↑mk.1.degree * r ^ ((mk.1.degree : ℤ) - 1),
            q * frcSinTerm (S1 mk) q ψ * r ^ mk.1.degree],
            ![frcSinTerm (S1 mk) q ψ * (↑mk.1.degree - 1) * r ^ ((mk.1.degree : ℤ) - 2),
              -q * frcCosTerm (S1 mk) q ψ * r ^ ((mk.1.degree : ℤ) - 1)]]) := rfl
/-- Smoothness (`ContDiffAt ℝ ⊤`) of `frcPolarVectorField` on the polar domain `0 < r`. -/
theorem contDiffAt_frcPolarVectorField (eps Om : ℝ) {r : ℝ} (hr : 0 < r) (ψ : ℝ) :
    ContDiffAt ℝ ⊤ (frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om) ![r, ψ] := by
  have hx (i : Fin 2) : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x i) := contDiff_apply ℝ _ i
  have hc (S : ℂ) (q : ℝ) : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ frcCosTerm S q (x 1)) :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (hx 1)))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (hx 1))))
  have hs (S : ℂ) (q : ℝ) : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ frcSinTerm S q (x 1)) :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (hx 1)))).add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (hx 1))))
  refine contDiffAt_pi.mpr fun j ↦ ?_; fin_cases j
  · simp only [Fin.zero_eta, frcPolarVectorField_zero_coord, frcPolarResidual_zero, frcAutReal_def]
    exact ((ContDiff.sum fun m _ ↦ contDiff_const.mul ((hx 0).pow m.degree)).add
      (contDiff_const.mul ((hc S0 1).add (ContDiff.sum fun mk _ ↦
        ((hx 0).pow mk.1.degree).mul (hc (S1 mk) (↑mk.2 / ↑k₀)))))).contDiffAt
  · simp only [Fin.mk_one, frcPolarVectorField_one_coord, frcPolarResidual_one, frcAutImag_def]
    exact (((ContDiff.sum fun m _ ↦ contDiff_const.mul ((hx 0).pow m.degree)).sub
      ((contDiff_const.mul (hx 0)).mul contDiff_const)).add (contDiff_const.mul ((hs S0 1).add
        (ContDiff.sum fun mk _ ↦ ((hx 0).pow mk.1.degree).mul
          (hs (S1 mk) (↑mk.2 / ↑k₀)))))).contDiffAt.div (hx 0).contDiffAt hr.ne'
/-- Exact Fréchet derivative of `frcPolarVectorField` on `0 < r`. -/
theorem hasFDerivAt_frcPolarVectorField (eps Om : ℝ) {r : ℝ} (hr : 0 < r) (ψ : ℝ) :
    HasFDerivAt (frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om)
      (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r ψ Om).mulVecLin.toContinuousLinearMap ![r, ψ] := by
  refine hasFDerivAt_pi'' fun j ↦ ?_; fin_cases j
  · simp only [Fin.zero_eta]; have hsum := HasFDerivAt.fun_sum fun mk (_ : mk ∈ sN) ↦
      hasFDerivAt_mul_coords (psi := ψ)
        (by simpa [zpow_natCast] using hasDerivAt_zpow (mk.1.degree : ℤ) r (Or.inl hr.ne'))
        (hasDerivAt_frcCosTerm (S1 mk) ((mk.2 : ℝ) / (k₀ : ℝ)) ψ)
    refine (((hasFDerivAt_comp_fst (psi := ψ) (hasDerivAt_frcAutReal sA R1 hr.ne')).fun_add
      (((hasFDerivAt_comp_snd (rho := r) (hasDerivAt_frcCosTerm S0 1 ψ)).fun_add hsum).const_mul
        eps)).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun x ↦
          frcPolarResidual_zero sA sN R1 S0 S1 k₀ eps (x 0) (x 1) Om))).congr_fderiv ?_
    ext v; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, frcPolarJacobian_def,
      deriv_frcAutReal sA R1 hr.ne', add_mulVec, smul_mulVec, add_mulVec, sum_mulVec, Pi.add_apply,
      Pi.smul_apply, Pi.add_apply, Finset.sum_apply]
    simp only [Fin.isValue, one_mul, smul_add, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, sum_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      cons_mulVec, cons_dotProduct, zero_mul, dotProduct_of_isEmpty, add_zero, empty_mulVec,
      cons_val_zero, zero_add, neg_mul, vecHead, vecTail]
    rw [← mul_add]; congr 3; exact Finset.sum_congr rfl fun mk _ ↦ by dsimp; ring
  · simp only [Fin.mk_one]
    have hev : (fun x : Fin 2 → ℝ ↦ frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om x 1) =ᶠ[𝓝 ![r, ψ]]
        fun x : Fin 2 → ℝ ↦ frcAutImag sA R1 k₀ (x 0) Om / (x 0) + eps *
          ((x 0)⁻¹ * frcSinTerm S0 1 (x 1) + ∑ mk ∈ sN,
            (x 0) ^ ((mk.1.degree : ℤ) - 1) * frcSinTerm (S1 mk) (↑mk.2 / ↑k₀) (x 1)) := by
      filter_upwards [(isOpen_ne_fun (continuous_apply 0) continuous_const).mem_nhds hr.ne'] with x
        hx; rw [frcPolarVectorField_one_coord, frcPolarResidual_one, add_div, mul_div_assoc,
        add_div, div_eq_inv_mul (frcSinTerm S0 1 (x 1)) (x 0), Finset.sum_div]
      congr 3; exact Finset.sum_congr rfl fun mk _ ↦ by
        rw [mul_div_right_comm, pow_div_self_eq_zpow hx]
    have hsum := HasFDerivAt.fun_sum fun mk (_ : mk ∈ sN) ↦
      hasFDerivAt_mul_coords (psi := ψ) (hasDerivAt_zpow_pred hr.ne' mk.1.degree)
        (hasDerivAt_frcSinTerm (S1 mk) ((mk.2 : ℝ) / (k₀ : ℝ)) ψ)
    refine (((hasFDerivAt_comp_fst (psi := ψ) (hasDerivAt_frcAutImag_div sA R1 k₀ Om hr.ne')
      ).fun_add (((hasFDerivAt_mul_coords (psi := ψ) (hasDerivAt_inv hr.ne')
        (hasDerivAt_frcSinTerm S0 1 ψ)).fun_add hsum).const_mul eps)).congr_of_eventuallyEq
          hev).congr_fderiv ?_
    ext v; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, frcPolarJacobian_def,
      deriv_frcAutImag_div sA R1 k₀ Om hr.ne', add_mulVec, smul_mulVec, add_mulVec, sum_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply]
    simp only [Fin.isValue, neg_mul, neg_smul, one_mul, mul_neg, smul_add, smul_neg, add_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, neg_apply, sum_apply,
      Nat.succ_eq_add_one, Nat.reduceAdd, cons_mulVec, cons_dotProduct, zero_mul,
      dotProduct_of_isEmpty, add_zero, empty_mulVec, cons_val_one, cons_val_fin_one, zero_add,
      vecHead, vecTail]; rw [mul_add]; congr 2
    · dsimp; ring
    · congr 1; exact Finset.sum_congr rfl fun mk _ ↦ by dsimp; ring
end PolarJacobian
private lemma aeval_charpoly_fin_two_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    aeval z M.charpoly = 0 ↔ z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
  rw [← eval_map_algebraMap,
    show M.charpoly.map (algebraMap ℝ ℂ) = (M.map Complex.ofReal).charpoly by
      rw [← charpoly_map]; rfl,
    ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, ← trace_fin_two, ← det_fin_two]

private lemma isSpectrallyHyperbolic_of_det_neg {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det < 0) :
    M.IsSpectrallyHyperbolic := by
  rw [isSpectrallyHyperbolic_iff]; intro z hz hre0
  rw [aeval_charpoly_fin_two_eq_zero_iff] at hz
  have hre := congr_arg Complex.re hz
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, hre0, mul_zero, zero_mul, sub_zero] at hre
  linarith [sq_nonneg z.im]

/-- A `2 × 2` real matrix is spectrally hyperbolic if and only if it lies in one of the three
disjoint hyperbolic regimes: Hurwitz stable (`M.trace < 0 ∧ 0 < M.det`), saddle (`M.det < 0`), or
repelling (`0 < M.trace ∧ 0 < M.det`). -/
theorem isSpectrallyHyperbolic_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsSpectrallyHyperbolic ↔ M.IsHurwitzStable ∨ M.det < 0 ∨ (0 < M.trace ∧ 0 < M.det) := by
  refine ⟨fun hM ↦ ?_, fun h ↦ ?_⟩
  · rw [isSpectrallyHyperbolic_iff] at hM
    rcases lt_trichotomy M.det 0 with hdet_neg | hdet_zero | hdet_pos
    · exact Or.inr (Or.inl hdet_neg)
    · exfalso; refine hM 0 ?_ Complex.zero_re
      rw [aeval_charpoly_fin_two_eq_zero_iff, hdet_zero]; simp
    · rcases lt_trichotomy M.trace 0 with htr_neg | htr_zero | htr_pos
      · exact Or.inl ((isHurwitzStable_fin_two_iff M).mpr ⟨htr_neg, hdet_pos⟩)
      · exfalso
        let z : ℂ := Complex.I * (Real.sqrt M.det : ℂ)
        refine hM z ?_ (by simp [z])
        rw [aeval_charpoly_fin_two_eq_zero_iff, htr_zero]
        dsimp [z]
        have hsq : ((Real.sqrt M.det : ℝ) : ℂ) ^ 2 = (M.det : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hdet_pos.le]
        rw [mul_pow, Complex.I_sq, hsq]; ring
      · exact Or.inr (Or.inr ⟨htr_pos, hdet_pos⟩)
  · rcases h with hstab | hdet_neg | ⟨htr_pos, hdet_pos⟩
    · exact hstab.isSpectrallyHyperbolic
    · exact isSpectrallyHyperbolic_of_det_neg hdet_neg
    · rw [isSpectrallyHyperbolic_iff]; intro z hz hre0
      rw [aeval_charpoly_fin_two_eq_zero_iff] at hz
      have hre := congr_arg Complex.re hz
      have him := congr_arg Complex.im hz
      simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
        Complex.zero_im, hre0, mul_zero, zero_mul, sub_zero, add_zero] at hre him
      have him0 : z.im = 0 := by
        rcases mul_eq_zero.mp (show M.trace * z.im = 0 by linarith) with h0 | h0
        · linarith
        · exact h0
      rw [him0] at hre; linarith

private lemma finTwo_norm_sq_le_sum_sq (v : Fin 2 → ℝ) : ‖v‖ ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 := by
  have hv : ‖v‖ ≤ max |v 0| |v 1| := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hsq : ‖v‖ ^ 2 ≤ (max |v 0| |v 1|) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  rcases max_cases |v 0| |v 1| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] at hsq <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma finTwo_sum_sq_le_two_norm_sq (v : Fin 2 → ℝ) : v 0 ^ 2 + v 1 ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  have h0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := norm_le_pi_norm v 1
  nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1), norm_nonneg v]

private lemma abs_dotProduct_mulVec_finTwo_le (Q : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    |u ⬝ᵥ (Q *ᵥ v)| ≤ (|Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1) * ‖u‖ * ‖v‖ := by
  have ht : ∀ a b c : ℝ, |a| ≤ ‖u‖ → |c| ≤ ‖v‖ → |a * (b * c)| ≤ |b| * ‖u‖ * ‖v‖ := by
    intro a b c ha hc; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul ha hc (abs_nonneg c) (norm_nonneg u), abs_nonneg b]
  rw [show u ⬝ᵥ (Q *ᵥ v) =
      u 0 * (Q 0 0 * v 0) + u 0 * (Q 0 1 * v 1) + u 1 * (Q 1 0 * v 0) + u 1 * (Q 1 1 * v 1) by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  nlinarith [ht (u 0) (Q 0 0) (v 0) (norm_le_pi_norm u 0) (norm_le_pi_norm v 0),
    ht (u 0) (Q 0 1) (v 1) (norm_le_pi_norm u 0) (norm_le_pi_norm v 1),
    ht (u 1) (Q 1 0) (v 0) (norm_le_pi_norm u 1) (norm_le_pi_norm v 0),
    ht (u 1) (Q 1 1) (v 1) (norm_le_pi_norm u 1) (norm_le_pi_norm v 1),
    abs_add_le (u 0 * (Q 0 0 * v 0) + u 0 * (Q 0 1 * v 1) + u 1 * (Q 1 0 * v 0))
      (u 1 * (Q 1 1 * v 1)),
    abs_add_le (u 0 * (Q 0 0 * v 0) + u 0 * (Q 0 1 * v 1)) (u 1 * (Q 1 0 * v 0)),
    abs_add_le (u 0 * (Q 0 0 * v 0)) (u 0 * (Q 0 1 * v 1)), norm_nonneg u, norm_nonneg v]

private lemma not_isLyapunovStable_finTwo_of_contDiffAt_trace_pos_det_pos
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) : ¬ ODE.IsLyapunovStable f x₀ := by
  intro hstab
  let Q := ODE.planarHurwitzLyapunov M
  let C : ℝ := M.det + (Mᵀ * M).trace
  have hC : 0 < C := by
    have : 0 ≤ (Mᵀ * M).trace := by rw [ODE.trace_transpose_mul_self_finTwo]; positivity
    linarith
  let γ : ℝ := M.trace * M.det; have hγ : 0 < γ := mul_pos htr hdet
  let B : ℝ := |Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1; have hB : 0 < B := by positivity
  let η : ℝ := γ / (2 * B); have hη : 0 < η := div_pos hγ (by positivity)
  let μ : ℝ := γ / C; have hμ : 0 < μ := div_pos hγ hC
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) hη)
  obtain ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (ρ / 2) (R / 2); have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
  let s : ℝ := min (δ / 2) (ε / 2); have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  let y₀ : Fin 2 → ℝ := x₀ + ![s, 0]
  have hy₀_sub : y₀ - x₀ = ![s, 0] := add_sub_cancel_left x₀ ![s, 0]
  have hy₀_norm : ‖y₀ - x₀‖ = s := by
    rw [hy₀_sub]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hs.le).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [abs_of_pos hs, hs.le]
    · simpa [abs_of_pos hs] using norm_le_pi_norm (![s, 0] : Fin 2 → ℝ) 0
  obtain ⟨y, hy_sol, hy_ball⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    Metric.isOpen_ball
    (fun z hz ↦ ⟨K, Metric.ball x₀ R,
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hz), hK.mono hR_sub⟩)
    (isCompact_closedBall x₀ ε)
    (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (by rw [Metric.mem_closedBall, dist_eq_norm, hy₀_norm]
        exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT z hz t ht ↦ by
      have hlt := hδ_stab T hT z (by rw [hz.apply_zero]; exact hz.mono_domain (Set.subset_univ _))
        (by rw [hz.apply_zero, hy₀_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le)
  let w : ℝ → Fin 2 → ℝ := fun t ↦ y t - x₀
  let W : ℝ → ℝ := fun t ↦ w t ⬝ᵥ (Q *ᵥ w t)
  have hW_cont : ContinuousOn (fun t ↦ -W t) (Set.Ici 0) := by
    have hw_cont : ContinuousOn w (Set.Ici 0) := hy_sol.continuousOn.sub continuousOn_const
    exact (show Continuous fun v : Fin 2 → ℝ ↦ -(v ⬝ᵥ (Q *ᵥ v)) by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; fun_prop).comp_continuousOn hw_cont
  have hW_deriv : ∀ t ∈ Set.Ici 0, HasDerivWithinAt (fun r ↦ -W r)
      (-(2 * γ * (w t 0 ^ 2 + w t 1 ^ 2) +
        2 * ((f (y t) - M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t)))) (Set.Ici t) t := fun t ht ↦ by
    have hw_d : HasDerivWithinAt w (f (y t)) (Set.Ici t) t :=
      (hy_sol.hasDerivWithinAt_Ici ht).sub_const x₀
    refine ((ODE.hasDerivWithinAt_dotProduct_mulVec_finTwo Q hw_d).neg).congr_deriv ?_
    let e : Fin 2 → ℝ := f (y t) - M *ᵥ w t
    have hsplit : f (y t) = M *ᵥ w t + e := (add_sub_cancel _ _).symm
    have hlin : (M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t)) =
        2 * γ * (w t 0 ^ 2 + w t 1 ^ 2) := by
      rw [show (M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t)) =
          w t ⬝ᵥ ((Q * M + Mᵀ * Q) *ᵥ w t) by
            simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring,
        ODE.planarHurwitzLyapunov_mul_add_transpose_mul]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, γ]; ring
    have hsym : w t ⬝ᵥ (Q *ᵥ e) = e ⬝ᵥ (Q *ᵥ w t) := by
      have h01 : Q 0 1 = Q 1 0 := by
        simpa using congr_fun (congr_fun (ODE.planarHurwitzLyapunov_transpose M) 1) 0
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]; ring
    change -(f (y t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ f (y t))) =
      -(2 * γ * (w t 0 ^ 2 + w t 1 ^ 2) + 2 * (e ⬝ᵥ (Q *ᵥ w t)))
    rw [hsplit, add_dotProduct, Matrix.mulVec_add, dotProduct_add, hsym]; linarith
  have hW_ineq : ∀ t ∈ Set.Ici 0,
      -(2 * γ * (w t 0 ^ 2 + w t 1 ^ 2) +
        2 * ((f (y t) - M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t))) ≤ -(-μ) * (-W t) := fun t ht ↦ by
    have hnorm_lt : ‖w t‖ < ρ :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm, w] using hy_ball t ht : ‖w t‖ ≤ ε).trans_lt
        hε_ρ
    have hrem : ‖f (y t) - M *ᵥ w t‖ ≤ η * ‖w t‖ := by
      simpa only [hf0, sub_zero, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, w] using
        hρ_ball (y := y t) (by simpa [dist_eq_norm, w] using hnorm_lt)
    have h1 := (abs_le.mp (abs_dotProduct_mulVec_finTwo_le Q (f (y t) - M *ᵥ w t) (w t))).1
    have h2 : 2 * (B * (η * ‖w t‖) * ‖w t‖) = γ * ‖w t‖ ^ 2 := by
      dsimp [η]; field_simp [hB.ne']
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem hB.le) (norm_nonneg (w t))
    have h4 : W t / C ≤ w t 0 ^ 2 + w t 1 ^ 2 :=
      (div_le_iff₀ hC).mpr (by rw [mul_comm]; exact ODE.planarHurwitzLyapunov_quadForm_upper M _)
    have h5 : μ * W t ≤ γ * (w t 0 ^ 2 + w t 1 ^ 2) := by
      have := mul_le_mul_of_nonneg_left h4 hγ.le
      rwa [show γ * (W t / C) = μ * W t by dsimp [μ]; ring] at this
    nlinarith [mul_le_mul_of_nonneg_left (finTwo_norm_sq_le_sum_sq (w t)) hγ.le]
  let T : ℝ := ((2 * C * ε ^ 2) / (M.det * s ^ 2)) / μ
  have hT : 0 ≤ T := by positivity
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_ineq hT
  have hW0_low : M.det * s ^ 2 ≤ W 0 := by
    have hlow := ODE.planarHurwitzLyapunov_quadForm_lower M (w 0)
    have hw0 : w 0 = ![s, 0] := by dsimp [w]; rw [hy_sol.apply_zero, hy₀_sub]
    have hw0_sq : w 0 0 ^ 2 + w 0 1 ^ 2 = s ^ 2 := by rw [hw0]; simp
    dsimp only [W, Q]; rw [← hw0_sq]; exact hlow
  have hWT_up : W T ≤ 2 * C * ε ^ 2 := by
    have hnorm_T : ‖w T‖ ≤ ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm, w] using hy_ball T hT
    have hsq_T : w T 0 ^ 2 + w T 1 ^ 2 ≤ 2 * ε ^ 2 :=
      (finTwo_sum_sq_le_two_norm_sq (w T)).trans (by
        nlinarith [pow_le_pow_left₀ (norm_nonneg (w T)) hnorm_T 2])
    exact (ODE.planarHurwitzLyapunov_quadForm_upper M (w T)).trans
      ((mul_le_mul_of_nonneg_left hsq_T hC.le).trans_eq (by ring))
  have hdet_s_pos : 0 < M.det * s ^ 2 := mul_pos hdet (sq_pos_of_pos hs)
  have hlow : M.det * s ^ 2 + 2 * C * ε ^ 2 ≤ W 0 * Real.exp (μ * T) := by
    calc M.det * s ^ 2 + 2 * C * ε ^ 2
        = (M.det * s ^ 2) * (1 + μ * T) := by dsimp [T]; field_simp [hμ.ne', hdet_s_pos.ne']
      _ ≤ (M.det * s ^ 2) * Real.exp (μ * T) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (μ * T)]) hdet_s_pos.le
      _ ≤ W 0 * Real.exp (μ * T) :=
          mul_le_mul_of_nonneg_right hW0_low (Real.exp_pos _).le
  rw [sub_zero, neg_neg] at hgron
  linarith

section PolarStability
variable {sA : Finset (Fin 2 →₀ ℕ)} {sN : Finset ((Fin 2 →₀ ℕ) × ℤ)}
  {R1 : (Fin 2 →₀ ℕ) → ℂ} {S0 : ℂ} {S1 : ((Fin 2 →₀ ℕ) × ℤ) → ℂ} {k₀ : ℤ}

/-- Hurwitz stability of `frcPolarJacobian` at a positive-radius polar equilibrium implies spectral
hyperbolicity and local asymptotic stability of `frcPolarVectorField`. -/
theorem frc_asymptotic_stability_of_isHurwitzStable {eps r₀ ψ₀ Om : ℝ} (hr₀ : 0 < r₀)
    (hzero : frcPolarResidual sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om = 0)
    (hstab : (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).IsHurwitzStable) :
    (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).IsSpectrallyHyperbolic ∧
      ODE.IsLocallyAsymptoticallyStable (frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om) ![r₀, ψ₀] :=
  let ⟨htr, hdet⟩ := (isHurwitzStable_fin_two_iff _).mp hstab
  ⟨hstab.isSpectrallyHyperbolic, ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz
    ((frcPolarVectorField_eq_zero_iff hr₀.ne').mpr hzero)
    (hasFDerivAt_frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om hr₀ ψ₀) htr hdet⟩

/-- Negative determinant of `frcPolarJacobian` at a positive-radius polar equilibrium implies
spectral hyperbolicity and Lyapunov instability (saddle) of `frcPolarVectorField`. -/
theorem frc_instability_of_det_neg {eps r₀ ψ₀ Om : ℝ} (hr₀ : 0 < r₀)
    (hzero : frcPolarResidual sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om = 0)
    (hdet : (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).det < 0) :
    (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).IsSpectrallyHyperbolic ∧
      ¬ ODE.IsLyapunovStable (frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om) ![r₀, ψ₀] :=
  ⟨isSpectrallyHyperbolic_of_det_neg hdet, ODE.not_isLyapunovStable_finTwo_of_contDiffAt_det_neg
    ((frcPolarVectorField_eq_zero_iff hr₀.ne').mpr hzero)
    ((contDiffAt_frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om hr₀ ψ₀).of_le (by simp))
    (hasFDerivAt_frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om hr₀ ψ₀) hdet⟩

/-- Positive trace and positive determinant of `frcPolarJacobian` at a positive-radius polar
equilibrium implies spectral hyperbolicity and Lyapunov instability (repelling node or focus) of
`frcPolarVectorField`. -/
theorem frc_instability_of_trace_pos_det_pos {eps r₀ ψ₀ Om : ℝ} (hr₀ : 0 < r₀)
    (hzero : frcPolarResidual sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om = 0)
    (htr : 0 < (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).trace)
    (hdet : 0 < (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).det) :
    (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).IsSpectrallyHyperbolic ∧
      ¬ ODE.IsLyapunovStable (frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om) ![r₀, ψ₀] :=
  ⟨(isSpectrallyHyperbolic_fin_two_iff _).mpr (Or.inr (Or.inr ⟨htr, hdet⟩)),
    not_isLyapunovStable_finTwo_of_contDiffAt_trace_pos_det_pos
      ((frcPolarVectorField_eq_zero_iff hr₀.ne').mpr hzero)
      ((contDiffAt_frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om hr₀ ψ₀).of_le (by simp))
      (hasFDerivAt_frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om hr₀ ψ₀) htr hdet⟩

/-- For any spectrally hyperbolic positive-radius fixed point of `frcPolarVectorField`, both local
asymptotic stability and Lyapunov stability are equivalent to Hurwitz stability of
`frcPolarJacobian`. -/
theorem frc_hyperbolic_stability_iff {eps r₀ ψ₀ Om : ℝ} (hr₀ : 0 < r₀)
    (hzero : frcPolarResidual sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om = 0)
    (hJ : (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).IsSpectrallyHyperbolic) :
    (ODE.IsLocallyAsymptoticallyStable (frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om) ![r₀, ψ₀] ↔
        (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).IsHurwitzStable) ∧
      (ODE.IsLyapunovStable (frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om) ![r₀, ψ₀] ↔
        (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).IsHurwitzStable) := by
  have hlyap_imp :
      ODE.IsLyapunovStable (frcPolarVectorField sA sN R1 S0 S1 k₀ eps Om) ![r₀, ψ₀] →
        (frcPolarJacobian sA sN R1 S0 S1 k₀ eps r₀ ψ₀ Om).IsHurwitzStable := fun hlyap ↦ by
    rcases (isSpectrallyHyperbolic_fin_two_iff _).mp hJ with hstab | hdet_neg | ⟨htr_pos, hdet_pos⟩
    · exact hstab
    · exact False.elim ((frc_instability_of_det_neg hr₀ hzero hdet_neg).2 hlyap)
    · exact False.elim ((frc_instability_of_trace_pos_det_pos hr₀ hzero htr_pos hdet_pos).2 hlyap)
  refine ⟨⟨fun hasym ↦ hlyap_imp hasym.isLyapunovStable,
      fun hstab ↦ (frc_asymptotic_stability_of_isHurwitzStable hr₀ hzero hstab).2⟩,
    ⟨hlyap_imp,
      fun hstab ↦ (frc_asymptotic_stability_of_isHurwitzStable hr₀ hzero hstab).2.isLyapunovStable⟩⟩
end PolarStability

/-! ### 5. Non-Vacuity Witnesses and Zero-Multi-Index Double-Counting Counterexample -/
/-- Concrete damped cubic Duffing normal forms inhabiting Hurwitz-stable and saddle equilibria. -/
theorem frc_duffing_stability_and_saddle_witness :
    let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1; let m₃ := Finsupp.single 0 2 + Finsupp.single 1 1
    let sA : Finset (Fin 2 →₀ ℕ) := {m₁, m₃}; let S1 : ((Fin 2 →₀ ℕ) × ℤ) → ℂ := fun _ ↦ 0
    let R1 : (Fin 2 →₀ ℕ) → ℂ := fun m ↦
      if m = m₁ then -(1 / 10 : ℂ) + Complex.I else if m = m₃ then Complex.I else 0
    (∀ m ∈ sA, (m 0 : ℤ) - (m 1 : ℤ) - 1 = 0 ∧ 1 ≤ m.degree) ∧
      frcPolarResidual sA ∅ R1 1 S1 1 (1 / 10) 1 0 2 = 0 ∧
      (frcPolarJacobian sA ∅ R1 1 S1 1 (1 / 10) 1 0 2).IsHurwitzStable ∧
      ODE.IsLocallyAsymptoticallyStable (frcPolarVectorField sA ∅ R1 1 S1 1 (1 / 10) 2) ![1, 0] ∧
      frcPolarResidual sA ∅ R1 (1 + 2 * Complex.I) S1 1 (1 / 10) 1 0 (11 / 5) = 0 ∧
      (frcPolarJacobian sA ∅ R1 (1 + 2 * Complex.I) S1 1 (1 / 10) 1 0 (11 / 5)).det < 0 ∧
      ¬ ODE.IsLyapunovStable
        (frcPolarVectorField sA ∅ R1 (1 + 2 * Complex.I) S1 1 (1 / 10) (11 / 5)) ![1, 0] := by
  intro m₁ m₃ sA S1 R1
  have hne : m₁ ≠ m₃ := fun h ↦ by have := congr_arg (· 0) h; simp [m₁, m₃] at this
  have hd : m₁.degree = 1 ∧ m₃.degree = 3 := ⟨by simp [m₁], by simp [m₃, map_add]⟩
  have hp (f : (Fin 2 →₀ ℕ) → ℝ) : ∑ m ∈ sA, f m = f m₁ + f m₃ := Finset.sum_pair hne
  have ha : frcAutReal sA R1 1 = -(1 / 10) := by norm_num [frcAutReal_def, hp, R1, hne, hne.symm]
  have him (Om : ℝ) : frcAutImag sA R1 1 1 Om = 2 - Om := by
    norm_num [frcAutImag_def, hp, R1, hne, hne.symm, hd.1, hd.2]
  have had : deriv (frcAutReal sA R1) 1 = -(1 / 10) := by
    rw [deriv_frcAutReal _ _ one_ne_zero]; norm_num [frcAutRealDeriv_def, hp, R1, hne, hne.symm, hd]
  have hangd (Om : ℝ) : deriv (fun x ↦ frcAutImag sA R1 1 x Om / x) 1 = 2 := by
    rw [deriv_frcAutImag_div _ _ _ _ one_ne_zero]
    norm_num [frcAutAngDeriv_def, hp, R1, hne, hne.symm, hd]
  have hz1 : frcPolarResidual sA ∅ R1 1 S1 1 (1 / 10) 1 0 2 = 0 := by
    ext i; fin_cases i <;> [simp [frcPolarResidual_zero, ha]; simp [frcPolarResidual_one, him]]
  have hJ1 : (frcPolarJacobian sA ∅ R1 1 S1 1 (1 / 10) 1 0 2).IsHurwitzStable := by
    simp [isHurwitzStable_fin_two_iff, trace_fin_two, det_fin_two, frcPolarJacobian_def, had, hangd]
  have hz2 : frcPolarResidual sA ∅ R1 (1 + 2 * Complex.I) S1 1 (1 / 10) 1 0 (11 / 5) = 0 := by
    ext i; fin_cases i <;> [simp [frcPolarResidual_zero, ha]; norm_num [frcPolarResidual_one, him]]
  have hdet2 : (frcPolarJacobian sA ∅ R1 (1 + 2 * Complex.I) S1 1 (1 / 10) 1 0 (11 / 5)).det < 0 :=
    by rw [det_fin_two]; norm_num [frcPolarJacobian_def, had, hangd]
  refine ⟨fun m hm ↦ ?_, hz1, hJ1,
    (frc_asymptotic_stability_of_isHurwitzStable zero_lt_one hz1 hJ1).2, hz2, hdet2,
    (frc_instability_of_det_neg zero_lt_one hz2 hdet2).2⟩
  rcases Finset.mem_insert.mp hm with rfl | hm' <;> simp_all [m₁, m₃]

/-- Concrete self-excited softening oscillator normal form inhabiting the non-diagonal unstable
focus regime (`0 < J.trace ∧ 0 < J.det ∧ J.trace ^ 2 < 4 * J.det`). -/
theorem frc_unstable_focus_witness :
    let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1; let m₃ := Finsupp.single 0 2 + Finsupp.single 1 1
    let sA : Finset (Fin 2 →₀ ℕ) := {m₁, m₃}; let S1 : ((Fin 2 →₀ ℕ) × ℤ) → ℂ := fun _ ↦ 0
    let R1 : (Fin 2 →₀ ℕ) → ℂ := fun m ↦
      if m = m₁ then (1 / 2 : ℂ) + Complex.I
      else if m = m₃ then -(1 / 10 : ℂ) - Complex.I else 0
    let S0 : ℂ := -4 + Complex.I
    let J := frcPolarJacobian sA ∅ R1 S0 S1 1 (1 / 10) 1 0 (1 / 10)
    frcPolarResidual sA ∅ R1 S0 S1 1 (1 / 10) 1 0 (1 / 10) = 0 ∧
      0 < J.trace ∧ 0 < J.det ∧ J.trace ^ 2 < 4 * J.det ∧
      J.IsSpectrallyHyperbolic ∧ ¬ J.IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (frcPolarVectorField sA ∅ R1 S0 S1 1 (1 / 10) (1 / 10)) ![1, 0] := by
  intro m₁ m₃ sA S1 R1 S0 J
  have hne : m₁ ≠ m₃ := fun h ↦ by have := congr_arg (· 0) h; simp [m₁, m₃] at this
  have hd : m₁.degree = 1 ∧ m₃.degree = 3 := ⟨by simp [m₁], by simp [m₃, map_add]⟩
  have hp (f : (Fin 2 →₀ ℕ) → ℝ) : ∑ m ∈ sA, f m = f m₁ + f m₃ := Finset.sum_pair hne
  have ha : frcAutReal sA R1 1 = 2 / 5 := by norm_num [frcAutReal_def, hp, R1, hne, hne.symm]
  have him : frcAutImag sA R1 1 1 (1 / 10) = -(1 / 10) := by
    norm_num [frcAutImag_def, hp, R1, hne, hne.symm, hd.1, hd.2]
  have had : deriv (frcAutReal sA R1) 1 = 1 / 5 := by
    rw [deriv_frcAutReal _ _ one_ne_zero]; norm_num [frcAutRealDeriv_def, hp, R1, hne, hne.symm, hd]
  have hangd : deriv (fun x ↦ frcAutImag sA R1 1 x (1 / 10) / x) 1 = -2 := by
    rw [deriv_frcAutImag_div _ _ _ _ one_ne_zero]
    norm_num [frcAutAngDeriv_def, hp, R1, hne, hne.symm, hd]
  have hz : frcPolarResidual sA ∅ R1 S0 S1 1 (1 / 10) 1 0 (1 / 10) = 0 := by
    ext i; fin_cases i <;>
      [norm_num [frcPolarResidual_zero, ha, S0]; norm_num [frcPolarResidual_one, him, S0]]
  have htr : J.trace = 3 / 5 := by
    dsimp [J]; rw [trace_fin_two]; norm_num [frcPolarJacobian_def, had, hangd, S0]
  have hdet : J.det = 29 / 100 := by
    dsimp [J]; rw [det_fin_two]; norm_num [frcPolarJacobian_def, had, hangd, S0]
  have htr_pos : 0 < J.trace := by linarith
  have hdet_pos : 0 < J.det := by linarith
  have hinst := frc_instability_of_trace_pos_det_pos zero_lt_one hz htr_pos hdet_pos
  refine ⟨hz, htr_pos, hdet_pos, by nlinarith, hinst.1, fun h ↦ ?_, hinst.2⟩
  rw [isHurwitzStable_fin_two_iff] at h; linarith [h.1]
/-- Counterexample showing including `(0, kappa₀)` in both `S0` and `suppNonaut` double-counts. -/
theorem frc_double_counted_zero_multiIndex_counterexample :
    let k₀ : ℤ := 1; let S0 : ℂ := 1; let eps : ℝ := 1 / 10; let r : ℝ := 1; let ψ : ℝ := 0
    let sA : Finset (Fin 2 →₀ ℕ) := {Finsupp.single 0 1}
    let R1 : (Fin 2 →₀ ℕ) → ℂ := fun m ↦ if m = Finsupp.single 0 1 then -1 + Complex.I else 0
    let S1 : ((Fin 2 →₀ ℕ) × ℤ) → ℂ := fun mk ↦ if mk = (0, k₀) then S0 else 0
    let sH : Finset ((Fin 2 →₀ ℕ) × ℤ) := ∅; let sU : Finset ((Fin 2 →₀ ℕ) × ℤ) := {(0, k₀)}
    k₀ ≠ 0 ∧ (∀ m ∈ sA, (m 0 : ℤ) - (m 1 : ℤ) - 1 = 0) ∧
      (∀ mk ∈ sU, mk.2 ≠ 0 ∧ mk.2 = (1 - (mk.1 0 : ℤ) + (mk.1 1 : ℤ)) * k₀) ∧
      frcPolarResidual sA sU R1 S0 S1 k₀ eps r ψ 1 ≠ frcPolarResidual sA sH R1 S0 S1 k₀ eps r ψ 1 ∧
      frcPolarJacobian sA sU R1 S0 S1 k₀ eps r ψ 1 ≠ frcPolarJacobian sA sH R1 S0 S1 k₀ eps r ψ 1 ∧
      (frcPolarJacobian sA sU R1 S0 S1 k₀ eps r ψ 1).mulVecLin.toContinuousLinearMap ≠
        fderiv ℝ (frcPolarVectorField sA sH R1 S0 S1 k₀ eps 1) ![r, ψ] := by
  intro k₀ S0 eps r ψ sA R1 S1 sH sU
  have hJ_diff : frcPolarJacobian sA sU R1 S0 S1 k₀ eps r ψ 1 1 1 ≠
      frcPolarJacobian sA sH R1 S0 S1 k₀ eps r ψ 1 1 1 := by
    simp [frcPolarJacobian_def, sU, sH, S1, S0, eps, r, ψ, k₀]; norm_num
  have hfderiv_eq := (hasFDerivAt_frcPolarVectorField sA sH R1 S0 S1 k₀ eps 1
    (by norm_num : 0 < r) ψ).fderiv; refine ⟨by decide, by simp [sA], by simp [sU, k₀], fun h ↦ by
      have h0 := congr_fun h 0; simp [frcPolarResidual_zero, sU, sH, S1, S0, eps, r, ψ] at h0,
      fun h ↦ hJ_diff (by rw [h]), fun h ↦ ?_⟩
  rw [hfderiv_eq] at h; have hv := congr_fun (DFunLike.congr_fun h ![0, 1]) 1
  simp only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add] at hv
  exact hJ_diff hv
end Papers.arxiv_2307_10240
