module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, James C.
   McWilliams, "Optimal Parameterizing Manifolds for Anticipating Tipping Points and
   Higher-order Critical Transitions", arXiv:2307.06537v2, https://arxiv.org/abs/2307.06537v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06537.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit OPM Formulas and Spectral Gap Regularization

This file proves the explicit closed-form quadratic Optimal Parameterizing Manifold (OPM)
parameterizations and their asymptotic properties from Sections 3.3.1–3.3.3 and Appendices B and D
of M. D. Chekroun, H. Liu, and J. C. McWilliams, *Optimal Parameterizing Manifolds for
Anticipating Tipping Points and Higher-order Critical Transitions* (`arXiv:2307.06537v2`, compiled
from `OPM_transitions_arXiv_v2.tex`), under standard Lean axioms:

1. **Elementary complex exponential integrals and modewise kernels**: exact evaluations of
   `opmExpKernel`, `opmLinearExpKernel`, `opmCoeffU` (all four zero/nonzero eigenvalue cases), and
   `opmCoeffV` (both cases, including resonant spectral gaps `l_i + l_j - l_n = 0`).
2. **Constant-forcing quadratic OPM (`Eq_Phi_tau`, `Formula_GammaF`)**: exact evaluation of the
   modewise backward-forward (BF) integral and unique ODE solution to `opmQuadParam`, plus
   Galerkin recovery at `τ = 0`.
3. **Time-dependent forcing quadratic OPM (`Eq_param_timedependent`, `Eq_def_I`, `Eq_for_I`)**:
   exact evaluation of the modewise BF ODE with nonzero initial value `ζ` and time-dependent
   small-scale forcing `σ_n f_n(s)` to `opmTimeDepParam`, and the differential equation for the
   exogenous memory integral `I(t)`.
4. **Small spectral gap regularization and asymptotic limits (`Rem_smallgap`, `Rem_FMT`, `Eq_h2`,
   `Eq_FMT`)**: uniform bound `‖opmCoeffD τ li lj ln‖ ≤ τ` for `Re(δ_{ij}^n) ≥ 0`, convergence of
   `opmCoeffD`, `opmCoeffU`, `opmCoeffV`, and `opmQuadParam` as `τ → ∞` (recovering the local
   invariant manifold formula `imQuadParam`), and recovery of the FMT parameterization
   `fmtQuadParam` when coarse eigenvalues vanish.

## Main declarations

- `Papers.arxiv_2307_06537.integral_cexp_eq_opmExpKernel`
- `Papers.arxiv_2307_06537.integral_mul_cexp_eq_opmLinearExpKernel`
- `Papers.arxiv_2307_06537.integral_sq_mul_cexp`
- `Papers.arxiv_2307_06537.scalarBackwardSol`
- `Papers.arxiv_2307_06537.integral_cexp_mul_forcedPart_prod`
- `Papers.arxiv_2307_06537.integral_cexp_mul_state_forcedPart`
- `Papers.arxiv_2307_06537.bf_quad_const_forcing_eq_opmQuadParam`
- `Papers.arxiv_2307_06537.existsUnique_bf_quad_const_forcing_ode`
- `Papers.arxiv_2307_06537.opmQuadParam_zero_tau`
- `Papers.arxiv_2307_06537.existsUnique_bf_quad_timeDep_ode`
- `Papers.arxiv_2307_06537.norm_opmCoeffD_le_of_re_nonneg`
- `Papers.arxiv_2307_06537.tendsto_opmCoeffD_atTop`
- `Papers.arxiv_2307_06537.tendsto_opmCoeffU_atTop`
- `Papers.arxiv_2307_06537.tendsto_opmCoeffV_atTop`
- `Papers.arxiv_2307_06537.tendsto_opmQuadParam_zero_forcing_atTop`
- `Papers.arxiv_2307_06537.imQuadParam_eq_fmtQuadParam_of_zero_coarse`
-/

public section

open MeasureTheory Set Filter

noncomputable section

namespace Papers.arxiv_2307_06537

/-! ### Elementary complex exponential integrals -/

section ElementaryIntegrals

private lemma hasDerivAt_ofReal_complex (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := by
  simpa using (hasDerivAt_id s).ofReal_comp

private lemma hasDerivAt_ofReal_sq (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (s : ℂ)) s := by
  have h := (hasDerivAt_pow 2 s).ofReal_comp
  simpa [Complex.ofReal_pow, pow_one] using h

private lemma hasDerivAt_cexp_const_mul (a : ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (a * (x : ℂ))) (a * Complex.exp (a * (s : ℂ))) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) a s := by
    simpa using (hasDerivAt_ofReal_complex s).const_mul a
  simpa [mul_comm] using h1.cexp

private lemma continuous_cexp_const_mul (a : ℂ) :
    Continuous (fun x : ℝ ↦ Complex.exp (a * (x : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Exact evaluation of `∫_{-τ}^0 exp (a s) ds = opmExpKernel τ a`, covering both `a = 0` and
`a ≠ 0` (Eq. `Eq_D_term0`). -/
theorem integral_cexp_eq_opmExpKernel (τ : ℝ) (a : ℂ) :
    ∫ s in (-τ)..(0 : ℝ), Complex.exp (a * (s : ℂ)) = opmExpKernel τ a := by
  by_cases ha : a = 0
  · subst ha
    rw [opmExpKernel_zero_denom]
    simp [Complex.real_smul]
  · rw [opmExpKernel_of_ne_zero τ ha]
    have hderiv : ∀ s ∈ uIcc (-τ) (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ Complex.exp (a * (x : ℂ)) / a)
          (Complex.exp (a * (s : ℂ))) s := fun s _ ↦ by
      simpa [mul_div_cancel_left₀ _ ha] using (hasDerivAt_cexp_const_mul a s).div_const a
    have hint := (continuous_cexp_const_mul a).intervalIntegrable (μ := volume) (-τ) 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg]
    ring_nf

/-- Exact evaluation of `∫_{-τ}^0 s exp (a s) ds = opmLinearExpKernel τ a`, covering both `a = 0`
and `a ≠ 0` (occurring in Eqs. `Eq_Un` and `Eq_Vn`). -/
theorem integral_mul_cexp_eq_opmLinearExpKernel (τ : ℝ) (a : ℂ) :
    ∫ s in (-τ)..(0 : ℝ), (s : ℂ) * Complex.exp (a * (s : ℂ)) = opmLinearExpKernel τ a := by
  rw [opmLinearExpKernel_def]
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte, zero_mul, Complex.exp_zero, mul_one]
    have hderiv : ∀ s ∈ uIcc (-τ) (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2 / 2) (s : ℂ) s := fun s _ ↦ by
      convert (hasDerivAt_ofReal_sq s).div_const (2 : ℂ) using 1
      ring
    have hint := Complex.continuous_ofReal.intervalIntegrable (μ := volume) (-τ) 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Complex.ofReal_zero, zero_pow two_ne_zero, zero_div, Complex.ofReal_neg,
      even_two, Even.neg_pow, zero_sub]
  · simp only [ha, ↓reduceIte]
    have hderiv : ∀ s ∈ uIcc (-τ) (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ ((a * (x : ℂ) - 1) / a ^ 2) * Complex.exp (a * (x : ℂ)))
          ((s : ℂ) * Complex.exp (a * (s : ℂ))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (a * (x : ℂ) - 1) / a ^ 2) (a / a ^ 2) s := by
        simpa using (((hasDerivAt_ofReal_complex s).const_mul a).sub_const 1).div_const (a ^ 2)
      convert h1.mul (hasDerivAt_cexp_const_mul a s) using 1
      field_simp [ha]
      ring
    have hint := (Complex.continuous_ofReal.mul
      (continuous_cexp_const_mul a)).intervalIntegrable (μ := volume) (-τ) 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.exp_zero, mul_one,
      Complex.ofReal_neg]
    have hneg : a * -(τ : ℂ) = -a * (τ : ℂ) := by ring
    rw [hneg]
    field_simp [ha]
    ring

/-- Exact evaluation of `∫_{-τ}^0 s^2 exp (-l_n s) ds = opmCoeffU τ 0 0 l_n` for `l_n ≠ 0`
(the `λ_i = λ_j = 0` branch of Eq. `Eq_Un`). -/
theorem integral_sq_mul_cexp (τ : ℝ) {ln : ℂ} (hln : ln ≠ 0) :
    ∫ s in (-τ)..(0 : ℝ), (s : ℂ) ^ 2 * Complex.exp (-ln * (s : ℂ)) = opmCoeffU τ 0 0 ln := by
  rw [opmCoeffU_def]
  simp only [ne_eq, not_true_eq_false, and_self, ↓reduceIte, and_true, true_and]
  have hderiv : ∀ s ∈ uIcc (-τ) (0 : ℝ),
      HasDerivAt
        (fun x : ℝ ↦
          (-((x : ℂ) ^ 2 / ln) - 2 * (x : ℂ) / ln ^ 2 - 2 / ln ^ 3) *
            Complex.exp (-ln * (x : ℂ)))
        ((s : ℂ) ^ 2 * Complex.exp (-ln * (s : ℂ))) s := fun s _ ↦ by
    have hp1 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ 2 / ln)) (-(2 * (s : ℂ) / ln)) s :=
      ((hasDerivAt_ofReal_sq s).div_const ln).neg
    have hp2 : HasDerivAt (fun x : ℝ ↦ 2 * (x : ℂ) / ln ^ 2) (2 / ln ^ 2) s := by
      simpa using ((hasDerivAt_ofReal_complex s).const_mul (2 : ℂ)).div_const (ln ^ 2)
    have hpoly : HasDerivAt
        (fun x : ℝ ↦ -((x : ℂ) ^ 2 / ln) - 2 * (x : ℂ) / ln ^ 2 - 2 / ln ^ 3)
        (-(2 * (s : ℂ) / ln) - 2 / ln ^ 2) s := by
      simpa using (hp1.sub hp2).sub_const (2 / ln ^ 3)
    convert hpoly.mul (hasDerivAt_cexp_const_mul (-ln) s) using 1
    field_simp [hln]
    ring
  have hint := ((Complex.continuous_ofReal.pow 2).mul
    (continuous_cexp_const_mul (-ln))).intervalIntegrable (μ := volume) (-τ) 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Complex.ofReal_zero, zero_pow two_ne_zero, zero_div, neg_zero, mul_zero, sub_zero,
    zero_sub, Complex.exp_zero, mul_one, Complex.ofReal_neg, even_two, Even.neg_pow]
  have harg : -ln * -(τ : ℂ) = (τ : ℂ) * ln := by ring
  rw [harg]
  field_simp [hln]
  ring

end ElementaryIntegrals

/-! ### Scalar backward solution and modewise OPM coefficients -/

section ModewiseCoefficients

/-- The scalar backward solution `p_i(s)` of `dp_i/ds = l_i p_i + F_i` with `p_i(0) = X_i`
(Eq. `Eq_p_soln` in eigenmode coordinates). -/
def scalarBackwardSol (l F X : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (l * (s : ℂ)) * X +
    (if l = 0 then (s : ℂ) else (Complex.exp (l * (s : ℂ)) - 1) / l) * F

lemma scalarBackwardSol_def (l F X : ℂ) :
    scalarBackwardSol l F X = fun s : ℝ ↦
      Complex.exp (l * (s : ℂ)) * X +
        (if l = 0 then (s : ℂ) else (Complex.exp (l * (s : ℂ)) - 1) / l) * F := by
  rfl

@[simp]
lemma scalarBackwardSol_apply (l F X : ℂ) (s : ℝ) :
    scalarBackwardSol l F X s =
      Complex.exp (l * (s : ℂ)) * X +
        (if l = 0 then (s : ℂ) else (Complex.exp (l * (s : ℂ)) - 1) / l) * F := by
  rfl

/-- Terminal condition `p_i(0) = X_i` of the scalar backward solution. -/
theorem scalarBackwardSol_zero (l F X : ℂ) : scalarBackwardSol l F X 0 = X := by
  simp

/-- The scalar backward solution satisfies the linear ODE `dp_i/ds = l_i p_i + F_i`. -/
theorem hasDerivAt_scalarBackwardSol (l F X : ℂ) (s : ℝ) :
    HasDerivAt (scalarBackwardSol l F X) (l * scalarBackwardSol l F X s + F) s := by
  rw [scalarBackwardSol_def]
  by_cases hl : l = 0
  · subst hl
    simp only [zero_mul, Complex.exp_zero, one_mul, ↓reduceIte, zero_add]
    simpa using ((hasDerivAt_ofReal_complex s).mul_const F).const_add X
  · simp only [hl, ↓reduceIte]
    have h1 := (hasDerivAt_cexp_const_mul l s).mul_const X
    have h2 := (((hasDerivAt_cexp_const_mul l s).sub_const 1).div_const l).mul_const F
    convert h1.add h2 using 1
    field_simp [hl]
    ring

/-- Continuity of the scalar backward solution `scalarBackwardSol l F X`. -/
theorem continuous_scalarBackwardSol (l F X : ℂ) : Continuous (scalarBackwardSol l F X) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_scalarBackwardSol l F X s).continuousAt

private lemma continuous_forcedPart (l : ℂ) :
    Continuous (fun s : ℝ ↦
      if l = 0 then (s : ℂ) else (Complex.exp (l * (s : ℂ)) - 1) / l) := by
  by_cases hl : l = 0
  · simpa [hl] using Complex.continuous_ofReal
  · simp only [hl, ↓reduceIte]
    exact ((continuous_cexp_const_mul l).sub continuous_const).div_const l

private lemma integral_forcedPart_one_zero (τ : ℝ) {l ln : ℂ}
    (hl : l ≠ 0) (hln : ln ≠ 0) (hsep : l - ln ≠ 0) :
    ∫ s in (-τ)..(0 : ℝ),
      Complex.exp (-ln * (s : ℂ)) * ((Complex.exp (l * (s : ℂ)) - 1) / l) * (s : ℂ) =
      l⁻¹ * ((τ : ℂ) * Complex.exp (-(τ : ℂ) * (l - ln)) / (l - ln) -
        (1 - Complex.exp (-(τ : ℂ) * (l - ln))) / (l - ln) ^ 2 +
        (τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
        (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2) := by
  have hne_neg_ln : -ln ≠ 0 := neg_ne_zero.mpr hln
  have hfun : (fun s : ℝ ↦
      Complex.exp (-ln * (s : ℂ)) * ((Complex.exp (l * (s : ℂ)) - 1) / l) * (s : ℂ)) =
      fun s : ℝ ↦ l⁻¹ *
        ((s : ℂ) * Complex.exp ((l - ln) * (s : ℂ)) -
          (s : ℂ) * Complex.exp (-ln * (s : ℂ))) := by
    ext s
    have hexp : Complex.exp ((l - ln) * (s : ℂ)) =
        Complex.exp (-ln * (s : ℂ)) * Complex.exp (l * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ (s : ℂ) * Complex.exp ((l - ln) * (s : ℂ))) volume (-τ) 0 :=
    (Complex.continuous_ofReal.mul (continuous_cexp_const_mul (l - ln))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ (s : ℂ) * Complex.exp (-ln * (s : ℂ))) volume (-τ) 0 :=
    (Complex.continuous_ofReal.mul (continuous_cexp_const_mul (-ln))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2,
    integral_mul_cexp_eq_opmLinearExpKernel τ (l - ln),
    integral_mul_cexp_eq_opmLinearExpKernel τ (-ln),
    opmLinearExpKernel_def, opmLinearExpKernel_def]
  simp only [hsep, hne_neg_ln, ↓reduceIte]
  have harg1 : -(l - ln) * (τ : ℂ) = -(τ : ℂ) * (l - ln) := by ring
  have harg2 : - -ln * (τ : ℂ) = (τ : ℂ) * ln := by ring
  rw [harg1, harg2]
  field_simp [hl, hsep, hln]
  ring

/-- Exact evaluation of the forcing–forcing interaction integral to `opmCoeffU τ l_i l_j l_n`,
covering all four zero/nonzero eigenvalue cases of Appendix B, Eq. `Eq_Un`. -/
theorem integral_cexp_mul_forcedPart_prod (τ : ℝ) {li lj ln : ℂ}
    (hln : ln ≠ 0) (hiln : li - ln ≠ 0) (hjln : lj - ln ≠ 0) :
    ∫ s in (-τ)..(0 : ℝ),
      Complex.exp (-ln * (s : ℂ)) *
        (if li = 0 then (s : ℂ) else (Complex.exp (li * (s : ℂ)) - 1) / li) *
        (if lj = 0 then (s : ℂ) else (Complex.exp (lj * (s : ℂ)) - 1) / lj) =
      opmCoeffU τ li lj ln := by
  by_cases hli : li = 0
  · by_cases hlj : lj = 0
    · subst hli; subst hlj
      have hcongr : (fun s : ℝ ↦ Complex.exp (-ln * (s : ℂ)) * (s : ℂ) * (s : ℂ)) =
          fun s : ℝ ↦ (s : ℂ) ^ 2 * Complex.exp (-ln * (s : ℂ)) := by ext s; ring
      simp only [↓reduceIte]
      rw [hcongr, integral_sq_mul_cexp τ hln]
    · subst hli
      rw [opmCoeffU_def]
      simp only [ne_eq, not_true_eq_false, hlj, not_false_eq_true, false_and, ↓reduceIte,
        true_and]
      have hcomm : (fun s : ℝ ↦
          Complex.exp (-ln * (s : ℂ)) * (s : ℂ) * ((Complex.exp (lj * (s : ℂ)) - 1) / lj)) =
          fun s : ℝ ↦
            Complex.exp (-ln * (s : ℂ)) * ((Complex.exp (lj * (s : ℂ)) - 1) / lj) * (s : ℂ) := by
        ext s; ring
      rw [hcomm, integral_forcedPart_one_zero τ hlj hln hjln]
  · by_cases hlj : lj = 0
    · subst hlj
      rw [opmCoeffU_def]
      simp only [ne_eq, hli, not_false_eq_true, not_true_eq_false, and_false, ↓reduceIte,
        and_true]
      exact integral_forcedPart_one_zero τ hli hln hiln
    · rw [opmCoeffU_def]
      simp only [ne_eq, hli, hlj, not_false_eq_true, and_self, ↓reduceIte]
      have hfun : (fun s : ℝ ↦
          Complex.exp (-ln * (s : ℂ)) * ((Complex.exp (li * (s : ℂ)) - 1) / li) *
            ((Complex.exp (lj * (s : ℂ)) - 1) / lj)) =
          fun s : ℝ ↦ (li * lj)⁻¹ *
            ((Complex.exp (spectralGap li lj ln * (s : ℂ)) -
              Complex.exp ((li - ln) * (s : ℂ))) -
              Complex.exp ((lj - ln) * (s : ℂ)) +
              Complex.exp (-ln * (s : ℂ))) := by
        ext s
        have he1 : Complex.exp (spectralGap li lj ln * (s : ℂ)) =
            Complex.exp (-ln * (s : ℂ)) * Complex.exp (li * (s : ℂ)) *
              Complex.exp (lj * (s : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, spectralGap_def]; congr 1; ring
        have he2 : Complex.exp ((li - ln) * (s : ℂ)) =
            Complex.exp (-ln * (s : ℂ)) * Complex.exp (li * (s : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        have he3 : Complex.exp ((lj - ln) * (s : ℂ)) =
            Complex.exp (-ln * (s : ℂ)) * Complex.exp (lj * (s : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [he1, he2, he3]
        field_simp [hli, hlj]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
      have hi1 := (continuous_cexp_const_mul (spectralGap li lj ln)).intervalIntegrable
        (μ := volume) (-τ) 0
      have hi2 := (continuous_cexp_const_mul (li - ln)).intervalIntegrable (μ := volume) (-τ) 0
      have hi3 := (continuous_cexp_const_mul (lj - ln)).intervalIntegrable (μ := volume) (-τ) 0
      have hi4 := (continuous_cexp_const_mul (-ln)).intervalIntegrable (μ := volume) (-τ) 0
      rw [intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
        intervalIntegral.integral_sub (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        integral_cexp_eq_opmExpKernel τ (spectralGap li lj ln),
        integral_cexp_eq_opmExpKernel τ (li - ln),
        integral_cexp_eq_opmExpKernel τ (lj - ln),
        integral_cexp_eq_opmExpKernel τ (-ln),
        ← opmCoeffD_def, opmExpKernel_of_ne_zero τ (neg_ne_zero.mpr hln)]
      have harg : - -ln * (τ : ℂ) = (τ : ℂ) * ln := by ring
      rw [harg]
      ring

/-- Exact evaluation of the state–forcing interaction integral to `opmCoeffV τ l_i l_j l_n`,
covering both `l_j ≠ 0` (including resonant `l_i + l_j - l_n = 0` via `opmCoeffD`) and `l_j = 0`
(Appendix B, Eq. `Eq_Vn`). -/
theorem integral_cexp_mul_state_forcedPart (τ : ℝ) {li lj ln : ℂ} (hiln : li - ln ≠ 0) :
    ∫ s in (-τ)..(0 : ℝ),
      Complex.exp (-ln * (s : ℂ)) * Complex.exp (li * (s : ℂ)) *
        (if lj = 0 then (s : ℂ) else (Complex.exp (lj * (s : ℂ)) - 1) / lj) =
      opmCoeffV τ li lj ln := by
  rw [opmCoeffV_def]
  by_cases hlj : lj = 0
  · subst hlj
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hfun : (fun s : ℝ ↦
        Complex.exp (-ln * (s : ℂ)) * Complex.exp (li * (s : ℂ)) * (s : ℂ)) =
        fun s : ℝ ↦ (s : ℂ) * Complex.exp ((li - ln) * (s : ℂ)) := by
      ext s
      rw [← Complex.exp_add]
      have harg : -ln * (s : ℂ) + li * (s : ℂ) = (li - ln) * (s : ℂ) := by ring
      rw [harg]; ring
    rw [hfun, integral_mul_cexp_eq_opmLinearExpKernel τ (li - ln), opmLinearExpKernel_def]
    simp only [hiln, ↓reduceIte]
    have harg : -(li - ln) * (τ : ℂ) = -(τ : ℂ) * (li - ln) := by ring
    rw [harg]
  · simp only [ne_eq, hlj, not_false_eq_true, ↓reduceIte]
    have hfun : (fun s : ℝ ↦
        Complex.exp (-ln * (s : ℂ)) * Complex.exp (li * (s : ℂ)) *
          ((Complex.exp (lj * (s : ℂ)) - 1) / lj)) =
        fun s : ℝ ↦
          (Complex.exp (spectralGap li lj ln * (s : ℂ)) -
            Complex.exp ((li - ln) * (s : ℂ))) / lj := by
      ext s
      have he1 : Complex.exp (spectralGap li lj ln * (s : ℂ)) =
          Complex.exp (-ln * (s : ℂ)) * Complex.exp (li * (s : ℂ)) *
            Complex.exp (lj * (s : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, spectralGap_def]; congr 1; ring
      have he2 : Complex.exp ((li - ln) * (s : ℂ)) =
          Complex.exp (-ln * (s : ℂ)) * Complex.exp (li * (s : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [he1, he2]; ring
    rw [hfun, intervalIntegral.integral_div]
    have hi1 := (continuous_cexp_const_mul (spectralGap li lj ln)).intervalIntegrable
      (μ := volume) (-τ) 0
    have hi2 := (continuous_cexp_const_mul (li - ln)).intervalIntegrable (μ := volume) (-τ) 0
    rw [intervalIntegral.integral_sub hi1 hi2,
      integral_cexp_eq_opmExpKernel τ (spectralGap li lj ln),
      integral_cexp_eq_opmExpKernel τ (li - ln), ← opmCoeffD_def]

end ModewiseCoefficients

/-! ### Variation-of-constants formula for scalar linear ODEs -/

section ScalarLinearODE

private lemma hasDerivAt_variationOfConstants (ln ζ : ℂ) (t₀ : ℝ) {r : ℝ → ℂ} (hr : Continuous r)
    (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ Complex.exp (ln * ((y - t₀ : ℝ) : ℂ)) * ζ +
        Complex.exp (ln * (y : ℂ)) * ∫ u in t₀..y, Complex.exp (-ln * (u : ℂ)) * r u)
      (ln * (Complex.exp (ln * ((x - t₀ : ℝ) : ℂ)) * ζ +
        Complex.exp (ln * (x : ℂ)) * ∫ u in t₀..x, Complex.exp (-ln * (u : ℂ)) * r u) +
        r x) x := by
  have hcont_int : Continuous (fun u : ℝ ↦ Complex.exp (-ln * (u : ℂ)) * r u) :=
    (continuous_cexp_const_mul (-ln)).mul hr
  have h1 : HasDerivAt (fun y : ℝ ↦ Complex.exp (ln * ((y - t₀ : ℝ) : ℂ)) * ζ)
      (ln * Complex.exp (ln * ((x - t₀ : ℝ) : ℂ)) * ζ) x := by
    have ha : HasDerivAt (fun y : ℝ ↦ ln * ((y - t₀ : ℝ) : ℂ)) ln x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ ((y - t₀ : ℝ) : ℂ)) 1 x := by
        simpa [Complex.ofReal_sub] using (hasDerivAt_ofReal_complex x).sub_const (t₀ : ℂ)
      simpa using hsub.const_mul ln
    simpa [mul_comm, mul_assoc] using ha.cexp.mul_const ζ
  have hI : HasDerivAt (fun y : ℝ ↦ ∫ u in t₀..y, Complex.exp (-ln * (u : ℂ)) * r u)
      (Complex.exp (-ln * (x : ℂ)) * r x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont_int.intervalIntegrable (μ := volume) t₀ x)
      (hcont_int.stronglyMeasurableAtFilter volume (nhds x))
      hcont_int.continuousAt
  convert h1.add ((hasDerivAt_cexp_const_mul ln x).mul hI) using 1
  have hcancel : Complex.exp (ln * (x : ℂ)) * Complex.exp (-ln * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : ln * (x : ℂ) + -ln * (x : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  symm
  calc
    ln * Complex.exp (ln * ((x - t₀ : ℝ) : ℂ)) * ζ +
        (ln * Complex.exp (ln * (x : ℂ)) *
          (∫ u in t₀..x, Complex.exp (-ln * (u : ℂ)) * r u) +
          Complex.exp (ln * (x : ℂ)) * (Complex.exp (-ln * (x : ℂ)) * r x))
      = ln * (Complex.exp (ln * ((x - t₀ : ℝ) : ℂ)) * ζ +
          Complex.exp (ln * (x : ℂ)) *
            ∫ u in t₀..x, Complex.exp (-ln * (u : ℂ)) * r u) +
        (Complex.exp (ln * (x : ℂ)) * Complex.exp (-ln * (x : ℂ))) * r x := by ring
    _ = ln * (Complex.exp (ln * ((x - t₀ : ℝ) : ℂ)) * ζ +
          Complex.exp (ln * (x : ℂ)) *
            ∫ u in t₀..x, Complex.exp (-ln * (u : ℂ)) * r u) + r x := by
        rw [hcancel, one_mul]

/-- Variation-of-constants solution of the scalar linear ODE `dq/ds = l_n q + r(s)` with
`q(t₀) = ζ` for continuous forcing `r`. -/
theorem scalar_linear_ode_eq_variationOfConstants (ln ζ : ℂ) (t₀ : ℝ) {r q : ℝ → ℂ}
    (hr : Continuous r)
    (hode : ∀ s : ℝ, HasDerivAt q (ln * q s + r s) s) (hinit : q t₀ = ζ) (s : ℝ) :
    q s = Complex.exp (ln * ((s - t₀ : ℝ) : ℂ)) * ζ +
      Complex.exp (ln * (s : ℂ)) * ∫ u in t₀..s, Complex.exp (-ln * (u : ℂ)) * r u := by
  let q₀ : ℝ → ℂ := fun x ↦
    Complex.exp (ln * ((x - t₀ : ℝ) : ℂ)) * ζ +
      Complex.exp (ln * (x : ℂ)) * ∫ u in t₀..x, Complex.exp (-ln * (u : ℂ)) * r u
  let w : ℝ → ℂ := fun x ↦ Complex.exp (-ln * (x : ℂ)) * (q x - q₀ x)
  have hw_deriv : ∀ x : ℝ, HasDerivAt w 0 x := fun x ↦ by
    have hdiff : HasDerivAt (fun y : ℝ ↦ q y - q₀ y) (ln * (q x - q₀ x)) x := by
      convert (hode x).sub (hasDerivAt_variationOfConstants ln ζ t₀ hr x) using 1; ring
    convert (hasDerivAt_cexp_const_mul (-ln) x).mul hdiff using 1
    ring
  have hw_const : w s = w t₀ :=
    is_const_of_deriv_eq_zero
      (fun x ↦ (hw_deriv x).differentiableAt) (fun x ↦ (hw_deriv x).deriv) s t₀
  have hw_s : Complex.exp (-ln * (s : ℂ)) * (q s - q₀ s) = 0 :=
    hw_const.trans (by simp [w, q₀, hinit])
  exact sub_eq_zero.mp ((mul_eq_zero.mp hw_s).resolve_left (Complex.exp_ne_zero _))

/-- Existence and uniqueness of the solution to the scalar linear initial-value problem
`dq/ds = l_n q + r(s)`, `q(t₀) = ζ` for continuous forcing `r`. -/
theorem existsUnique_scalar_linear_ode (ln ζ : ℂ) (t₀ : ℝ) {r : ℝ → ℂ} (hr : Continuous r) :
    ∃! q : ℝ → ℂ, (∀ s : ℝ, HasDerivAt q (ln * q s + r s) s) ∧ q t₀ = ζ := by
  let q₀ : ℝ → ℂ := fun x ↦
    Complex.exp (ln * ((x - t₀ : ℝ) : ℂ)) * ζ +
      Complex.exp (ln * (x : ℂ)) * ∫ u in t₀..x, Complex.exp (-ln * (u : ℂ)) * r u
  refine ⟨q₀, ⟨fun x ↦ hasDerivAt_variationOfConstants ln ζ t₀ hr x, by simp [q₀]⟩, ?_⟩
  rintro q ⟨hode, hinit⟩
  ext s
  exact scalar_linear_ode_eq_variationOfConstants ln ζ t₀ hr hode hinit s

end ScalarLinearODE

/-! ### Constant-forcing quadratic OPM theorem (Section 3.3.1 & Appendix B) -/

section ConstantForcingOPM

/-- Exact evaluation of the modewise quadratic BF integral with constant forcing to
`opmQuadParam lc ln Bn Fc Fn τ X` (Section 3.3.1 Eq. `Eq_Phi_tau` and Appendix B
Eq. `Formula_GammaF`). -/
theorem bf_quad_const_forcing_eq_opmQuadParam {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ)
    (Bn : Fin mc → Fin mc → ℂ) (Fc : Fin mc → ℂ) (Fn : ℂ) (τ : ℝ) (X : Fin mc → ℂ)
    (hln : ln ≠ 0) (hsep : ∀ i : Fin mc, lc i - ln ≠ 0) :
    ∫ s in (-τ)..(0 : ℝ), Complex.exp (-ln * (s : ℂ)) *
      ((∑ i : Fin mc, ∑ j : Fin mc,
        Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
          scalarBackwardSol (lc j) (Fc j) (X j) s) + Fn) =
    opmQuadParam lc ln Bn Fc Fn τ X := by
  let g : Fin mc → ℝ → ℂ := fun i s ↦
    if lc i = 0 then (s : ℂ) else (Complex.exp (lc i * (s : ℂ)) - 1) / lc i
  have hg_cont : ∀ i : Fin mc, Continuous (g i) := fun i ↦ continuous_forcedPart (lc i)
  have hterm_cont : ∀ i j : Fin mc, Continuous (fun s : ℝ ↦
      Complex.exp (-ln * (s : ℂ)) *
        (Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
          scalarBackwardSol (lc j) (Fc j) (X j) s)) := fun i j ↦
    (continuous_cexp_const_mul (-ln)).mul
      ((continuous_const.mul (continuous_scalarBackwardSol _ _ _)).mul
        (continuous_scalarBackwardSol _ _ _))
  have hsum_cont : Continuous (fun s : ℝ ↦
      Complex.exp (-ln * (s : ℂ)) *
        ∑ i : Fin mc, ∑ j : Fin mc,
          Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
            scalarBackwardSol (lc j) (Fc j) (X j) s) :=
    (continuous_cexp_const_mul (-ln)).mul
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_const.mul (continuous_scalarBackwardSol _ _ _)).mul
          (continuous_scalarBackwardSol _ _ _))
  have hFn_cont : Continuous (fun s : ℝ ↦ Complex.exp (-ln * (s : ℂ)) * Fn) :=
    (continuous_cexp_const_mul (-ln)).mul continuous_const
  have hsplit : (fun s : ℝ ↦ Complex.exp (-ln * (s : ℂ)) *
      ((∑ i : Fin mc, ∑ j : Fin mc,
        Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
          scalarBackwardSol (lc j) (Fc j) (X j) s) + Fn)) =
      fun s : ℝ ↦
        (Complex.exp (-ln * (s : ℂ)) *
          ∑ i : Fin mc, ∑ j : Fin mc,
            Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
              scalarBackwardSol (lc j) (Fc j) (X j) s) +
        Complex.exp (-ln * (s : ℂ)) * Fn := by ext s; ring
  rw [hsplit, intervalIntegral.integral_add
    (hsum_cont.intervalIntegrable (μ := volume) (-τ) 0)
    (hFn_cont.intervalIntegrable (μ := volume) (-τ) 0)]
  have hFn_eval :
      (∫ s in (-τ)..(0 : ℝ), Complex.exp (-ln * (s : ℂ)) * Fn) =
        -((1 - Complex.exp ((τ : ℂ) * ln)) / ln * Fn) := by
    rw [intervalIntegral.integral_mul_const, integral_cexp_eq_opmExpKernel τ (-ln),
      opmExpKernel_of_ne_zero τ (neg_ne_zero.mpr hln)]
    have harg : - -ln * (τ : ℂ) = (τ : ℂ) * ln := by ring
    rw [harg]; ring
  have hmul_sum : (fun s : ℝ ↦ Complex.exp (-ln * (s : ℂ)) *
      ∑ i : Fin mc, ∑ j : Fin mc,
        Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
          scalarBackwardSol (lc j) (Fc j) (X j) s) =
      fun s : ℝ ↦ ∑ i : Fin mc, ∑ j : Fin mc,
        Complex.exp (-ln * (s : ℂ)) *
          (Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
            scalarBackwardSol (lc j) (Fc j) (X j) s) := by
    ext s; simp only [Finset.mul_sum]
  rw [hmul_sum, intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦ hterm_cont i j).intervalIntegrable (μ := volume) (-τ) 0]
  have hinner : ∀ i : Fin mc,
      (∫ s in (-τ)..(0 : ℝ), ∑ j : Fin mc,
        Complex.exp (-ln * (s : ℂ)) *
          (Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
            scalarBackwardSol (lc j) (Fc j) (X j) s)) =
      ∑ j : Fin mc,
        (opmCoeffD τ (lc i) (lc j) ln * Bn i j * X i * X j +
          opmCoeffV τ (lc i) (lc j) ln * Bn i j * X i * Fc j +
          opmCoeffV τ (lc j) (lc i) ln * Bn i j * Fc i * X j +
          opmCoeffU τ (lc i) (lc j) ln * Bn i j * Fc i * Fc j) := by
    intro i
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (hterm_cont i j).intervalIntegrable (μ := volume) (-τ) 0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexpand : (fun s : ℝ ↦
        Complex.exp (-ln * (s : ℂ)) *
          (Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
            scalarBackwardSol (lc j) (Fc j) (X j) s)) =
        fun s : ℝ ↦
          ((Bn i j * X i * X j) * Complex.exp (spectralGap (lc i) (lc j) ln * (s : ℂ)) +
            (Bn i j * X i * Fc j) *
              (Complex.exp (-ln * (s : ℂ)) * Complex.exp (lc i * (s : ℂ)) * g j s)) +
            (Bn i j * Fc i * X j) *
              (Complex.exp (-ln * (s : ℂ)) * Complex.exp (lc j * (s : ℂ)) * g i s) +
            (Bn i j * Fc i * Fc j) *
              (Complex.exp (-ln * (s : ℂ)) * g i s * g j s) := by
      ext s
      have he : Complex.exp (spectralGap (lc i) (lc j) ln * (s : ℂ)) =
          Complex.exp (-ln * (s : ℂ)) * Complex.exp (lc i * (s : ℂ)) *
            Complex.exp (lc j * (s : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, spectralGap_def]; congr 1; ring
      simp only [scalarBackwardSol_apply, g, he]
      ring
    rw [hexpand]
    have ht1 : IntervalIntegrable
        (fun s : ℝ ↦ (Bn i j * X i * X j) *
          Complex.exp (spectralGap (lc i) (lc j) ln * (s : ℂ))) volume (-τ) 0 :=
      (continuous_const.mul
        (continuous_cexp_const_mul (spectralGap (lc i) (lc j) ln))).intervalIntegrable _ _
    have ht2 : IntervalIntegrable
        (fun s : ℝ ↦ (Bn i j * X i * Fc j) *
          (Complex.exp (-ln * (s : ℂ)) * Complex.exp (lc i * (s : ℂ)) * g j s)) volume (-τ) 0 :=
      (continuous_const.mul (((continuous_cexp_const_mul (-ln)).mul
        (continuous_cexp_const_mul (lc i))).mul (hg_cont j))).intervalIntegrable _ _
    have ht3 : IntervalIntegrable
        (fun s : ℝ ↦ (Bn i j * Fc i * X j) *
          (Complex.exp (-ln * (s : ℂ)) * Complex.exp (lc j * (s : ℂ)) * g i s)) volume (-τ) 0 :=
      (continuous_const.mul (((continuous_cexp_const_mul (-ln)).mul
        (continuous_cexp_const_mul (lc j))).mul (hg_cont i))).intervalIntegrable _ _
    have ht4 : IntervalIntegrable
        (fun s : ℝ ↦ (Bn i j * Fc i * Fc j) *
          (Complex.exp (-ln * (s : ℂ)) * g i s * g j s)) volume (-τ) 0 :=
      (continuous_const.mul (((continuous_cexp_const_mul (-ln)).mul
        (hg_cont i)).mul (hg_cont j))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((ht1.add ht2).add ht3) ht4,
      intervalIntegral.integral_add (ht1.add ht2) ht3,
      intervalIntegral.integral_add ht1 ht2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cexp_eq_opmExpKernel τ (spectralGap (lc i) (lc j) ln),
      ← opmCoeffD_def,
      integral_cexp_mul_state_forcedPart τ (hsep i),
      integral_cexp_mul_state_forcedPart τ (hsep j),
      integral_cexp_mul_forcedPart_prod τ hln (hsep i) (hsep j)]
    ring
  simp_rw [hinner, hFn_eval, opmQuadParam_def, opmLowOrderR_def]
  simp only [Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin mc, ∑ j : Fin mc, opmCoeffV τ (lc j) (lc i) ln * Bn i j * Fc i * X j) =
      ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffV τ (lc i) (lc j) ln * Bn j i * Fc j * X i :=
    Finset.sum_comm
  rw [hswap]
  have hcomb :
      (∑ i : Fin mc, ∑ j : Fin mc, opmCoeffV τ (lc i) (lc j) ln * Bn i j * X i * Fc j) +
      (∑ i : Fin mc, ∑ j : Fin mc, opmCoeffV τ (lc i) (lc j) ln * Bn j i * Fc j * X i) =
      ∑ i : Fin mc, ∑ j : Fin mc,
        opmCoeffV τ (lc i) (lc j) ln * Fc j * (Bn i j + Bn j i) * X i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    (((∑ i : Fin mc, ∑ j : Fin mc, opmCoeffD τ (lc i) (lc j) ln * Bn i j * X i * X j) +
        ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffV τ (lc i) (lc j) ln * Bn i j * X i * Fc j) +
        ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffV τ (lc i) (lc j) ln * Bn j i * Fc j * X i) +
        (∑ i : Fin mc, ∑ j : Fin mc, opmCoeffU τ (lc i) (lc j) ln * Bn i j * Fc i * Fc j) +
        -((1 - Complex.exp ((τ : ℂ) * ln)) / ln * Fn)
      = (∑ i : Fin mc, ∑ j : Fin mc, opmCoeffU τ (lc i) (lc j) ln * Bn i j * Fc i * Fc j) +
        ((∑ i : Fin mc, ∑ j : Fin mc, opmCoeffV τ (lc i) (lc j) ln * Bn i j * X i * Fc j) +
          ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffV τ (lc i) (lc j) ln * Bn j i * Fc j * X i) -
        (1 - Complex.exp ((τ : ℂ) * ln)) / ln * Fn +
        ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffD τ (lc i) (lc j) ln * Bn i j * X i * X j := by
        ring
    _ = (∑ i : Fin mc, ∑ j : Fin mc, opmCoeffU τ (lc i) (lc j) ln * Bn i j * Fc i * Fc j) +
        (∑ i : Fin mc, ∑ j : Fin mc,
          opmCoeffV τ (lc i) (lc j) ln * Fc j * (Bn i j + Bn j i) * X i) -
        (1 - Complex.exp ((τ : ℂ) * ln)) / ln * Fn +
        ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffD τ (lc i) (lc j) ln * Bn i j * X i * X j := by
        rw [hcomb]

/-- Unique solvability and closed-form evaluation at `s = 0` of the constant-forcing modewise
quadratic BF ODE `dq_n/ds = l_n q_n + ∑ B_{ij}^n p_i(s) p_j(s) + F_n`, `q_n(-τ) = 0`
(Section 3.3.1, Eqs. `Eq_BF_quad` and `Eq_Phi_tau`). -/
theorem existsUnique_bf_quad_const_forcing_ode {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ)
    (Bn : Fin mc → Fin mc → ℂ) (Fc : Fin mc → ℂ) (Fn : ℂ) (τ : ℝ) (X : Fin mc → ℂ)
    (hln : ln ≠ 0) (hsep : ∀ i : Fin mc, lc i - ln ≠ 0) :
    (∃! q : ℝ → ℂ,
      (∀ s : ℝ, HasDerivAt q (ln * q s +
        ((∑ i : Fin mc, ∑ j : Fin mc,
          Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
            scalarBackwardSol (lc j) (Fc j) (X j) s) + Fn)) s) ∧
      q (-τ) = 0) ∧
    ∀ q : ℝ → ℂ,
      (∀ s : ℝ, HasDerivAt q (ln * q s +
        ((∑ i : Fin mc, ∑ j : Fin mc,
          Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
            scalarBackwardSol (lc j) (Fc j) (X j) s) + Fn)) s) →
      q (-τ) = 0 →
      q 0 = opmQuadParam lc ln Bn Fc Fn τ X := by
  let r : ℝ → ℂ := fun s ↦
    (∑ i : Fin mc, ∑ j : Fin mc,
      Bn i j * scalarBackwardSol (lc i) (Fc i) (X i) s *
        scalarBackwardSol (lc j) (Fc j) (X j) s) + Fn
  have hr : Continuous r :=
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (continuous_scalarBackwardSol _ _ _)).mul
        (continuous_scalarBackwardSol _ _ _)).add continuous_const
  refine ⟨existsUnique_scalar_linear_ode ln 0 (-τ) hr, fun q hode hinit ↦ ?_⟩
  have hval := scalar_linear_ode_eq_variationOfConstants ln 0 (-τ) hr hode hinit 0
  simp only [mul_zero, zero_add, Complex.ofReal_zero, Complex.exp_zero, one_mul] at hval
  exact hval.trans (bf_quad_const_forcing_eq_opmQuadParam lc ln Bn Fc Fn τ X hln hsep)

/-- At `τ = 0`, `opmExpKernel 0 δ = 0`. -/
@[simp]
theorem opmExpKernel_zero (δ : ℂ) : opmExpKernel 0 δ = 0 := by
  rw [opmExpKernel_def]; split_ifs <;> simp

/-- At `τ = 0`, `opmCoeffD 0 l_i l_j l_n = 0`. -/
@[simp]
theorem opmCoeffD_zero (li lj ln : ℂ) : opmCoeffD 0 li lj ln = 0 := by
  rw [opmCoeffD_def, opmExpKernel_zero]

/-- At `τ = 0`, `opmLinearExpKernel 0 a = 0`. -/
@[simp]
theorem opmLinearExpKernel_zero (a : ℂ) : opmLinearExpKernel 0 a = 0 := by
  rw [opmLinearExpKernel_def]; split_ifs <;> simp

/-- At `τ = 0`, `opmCoeffU 0 l_i l_j l_n = 0`. -/
@[simp]
theorem opmCoeffU_zero (li lj ln : ℂ) : opmCoeffU 0 li lj ln = 0 := by
  rw [opmCoeffU_def]; split_ifs <;> simp

/-- At `τ = 0`, `opmCoeffV 0 l_i l_j l_n = 0`. -/
@[simp]
theorem opmCoeffV_zero (li lj ln : ℂ) : opmCoeffV 0 li lj ln = 0 := by
  rw [opmCoeffV_def]; split_ifs <;> simp

/-- At `τ = 0`, the low-order forcing correction `opmLowOrderR` vanishes identically. -/
@[simp]
theorem opmLowOrderR_zero_tau {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ)
    (Bn : Fin mc → Fin mc → ℂ) (Fc : Fin mc → ℂ) (X : Fin mc → ℂ) :
    opmLowOrderR lc ln Bn Fc 0 X = 0 := by
  rw [opmLowOrderR_def]; simp

/-- Galerkin recovery: at `τ = 0`, the quadratic constant-forcing OPM parameterization vanishes
identically (Section 2, line 224). -/
@[simp]
theorem opmQuadParam_zero_tau {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ)
    (Bn : Fin mc → Fin mc → ℂ) (Fc : Fin mc → ℂ) (Fn : ℂ) (X : Fin mc → ℂ) :
    opmQuadParam lc ln Bn Fc Fn 0 X = 0 := by
  rw [opmQuadParam_def]; simp

end ConstantForcingOPM

/-! ### Time-dependent forcing quadratic OPM theorem (Section 3.3.2) -/

section TimeDependentOPM

/-- Unique solvability and closed-form evaluation at `s = t` of the time-dependent forcing
modewise quadratic BF ODE with `Π_c F = 0` and initial condition `q_n(t - τ) = ζ`
(Section 3.3.2, Eq. `Eq_param_timedependent`). -/
theorem existsUnique_bf_quad_timeDep_ode {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ)
    (Bn : Fin mc → Fin mc → ℂ) (σn ζ : ℂ) {fn : ℝ → ℂ} (hfn : Continuous fn)
    (τ : ℝ) (X : Fin mc → ℂ) (t : ℝ) :
    (∃! q : ℝ → ℂ,
      (∀ s : ℝ, HasDerivAt q (ln * q s +
        ((∑ i : Fin mc, ∑ j : Fin mc,
          Bn i j * (Complex.exp (lc i * ((s - t : ℝ) : ℂ)) * X i) *
            (Complex.exp (lc j * ((s - t : ℝ) : ℂ)) * X j)) +
          σn * fn s)) s) ∧
      q (t - τ) = ζ) ∧
    ∀ q : ℝ → ℂ,
      (∀ s : ℝ, HasDerivAt q (ln * q s +
        ((∑ i : Fin mc, ∑ j : Fin mc,
          Bn i j * (Complex.exp (lc i * ((s - t : ℝ) : ℂ)) * X i) *
            (Complex.exp (lc j * ((s - t : ℝ) : ℂ)) * X j)) +
          σn * fn s)) s) →
      q (t - τ) = ζ →
      q t = opmTimeDepParam lc ln Bn σn ζ fn τ X t := by
  let r : ℝ → ℂ := fun s ↦
    (∑ i : Fin mc, ∑ j : Fin mc,
      Bn i j * (Complex.exp (lc i * ((s - t : ℝ) : ℂ)) * X i) *
        (Complex.exp (lc j * ((s - t : ℝ) : ℂ)) * X j)) +
      σn * fn s
  have hp_cont : ∀ i : Fin mc, Continuous (fun s : ℝ ↦ Complex.exp (lc i * ((s - t : ℝ) : ℂ))) :=
    fun i ↦ Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))
  have hr : Continuous r :=
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul ((hp_cont i).mul continuous_const)).mul
        ((hp_cont j).mul continuous_const)).add (continuous_const.mul hfn)
  refine ⟨existsUnique_scalar_linear_ode ln ζ (t - τ) hr, fun q hode hinit ↦ ?_⟩
  have hval := scalar_linear_ode_eq_variationOfConstants ln ζ (t - τ) hr hode hinit t
  rw [hval, opmTimeDepParam_def]
  have ht_sub : t - (t - τ) = τ := by ring
  rw [ht_sub]
  have hcont_nl : Continuous (fun s : ℝ ↦
      Complex.exp (-ln * (s : ℂ)) *
        ∑ i : Fin mc, ∑ j : Fin mc,
          Bn i j * (Complex.exp (lc i * ((s - t : ℝ) : ℂ)) * X i) *
            (Complex.exp (lc j * ((s - t : ℝ) : ℂ)) * X j)) :=
    (continuous_cexp_const_mul (-ln)).mul
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_const.mul ((hp_cont i).mul continuous_const)).mul
          ((hp_cont j).mul continuous_const))
  have hcont_f : Continuous (fun s : ℝ ↦ Complex.exp (-ln * (s : ℂ)) * (σn * fn s)) :=
    (continuous_cexp_const_mul (-ln)).mul (continuous_const.mul hfn)
  have hsplit : (fun s : ℝ ↦ Complex.exp (-ln * (s : ℂ)) * r s) =
      fun s : ℝ ↦
        (Complex.exp (-ln * (s : ℂ)) *
          ∑ i : Fin mc, ∑ j : Fin mc,
            Bn i j * (Complex.exp (lc i * ((s - t : ℝ) : ℂ)) * X i) *
              (Complex.exp (lc j * ((s - t : ℝ) : ℂ)) * X j)) +
        Complex.exp (-ln * (s : ℂ)) * (σn * fn s) := by ext s; simp only [r]; ring
  rw [hsplit, intervalIntegral.integral_add
    (hcont_nl.intervalIntegrable (μ := volume) (t - τ) t)
    (hcont_f.intervalIntegrable (μ := volume) (t - τ) t), mul_add]
  have hforcing_term :
      Complex.exp (ln * (t : ℂ)) *
        (∫ s in (t - τ)..t, Complex.exp (-ln * (s : ℂ)) * (σn * fn s)) =
      σn * exogenousMemoryIntegral ln fn τ t := by
    have hre : (fun s : ℝ ↦ Complex.exp (-ln * (s : ℂ)) * (σn * fn s)) =
        fun s : ℝ ↦ σn * (Complex.exp (-ln * (s : ℂ)) * fn s) := by ext s; ring
    rw [hre, intervalIntegral.integral_const_mul, exogenousMemoryIntegral_apply]
    ring
  have hnl_term :
      Complex.exp (ln * (t : ℂ)) *
        (∫ s in (t - τ)..t, Complex.exp (-ln * (s : ℂ)) *
          ∑ i : Fin mc, ∑ j : Fin mc,
            Bn i j * (Complex.exp (lc i * ((s - t : ℝ) : ℂ)) * X i) *
              (Complex.exp (lc j * ((s - t : ℝ) : ℂ)) * X j)) =
      ∑ i : Fin mc, ∑ j : Fin mc, opmCoeffD τ (lc i) (lc j) ln * Bn i j * X i * X j := by
    rw [← intervalIntegral.integral_const_mul]
    have hinside : (fun s : ℝ ↦ Complex.exp (ln * (t : ℂ)) *
        (Complex.exp (-ln * (s : ℂ)) *
          ∑ i : Fin mc, ∑ j : Fin mc,
            Bn i j * (Complex.exp (lc i * ((s - t : ℝ) : ℂ)) * X i) *
              (Complex.exp (lc j * ((s - t : ℝ) : ℂ)) * X j))) =
        fun s : ℝ ↦ ∑ i : Fin mc, ∑ j : Fin mc,
          (Bn i j * X i * X j) *
            Complex.exp (spectralGap (lc i) (lc j) ln * ((s - t : ℝ) : ℂ)) := by
      ext s
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : Complex.exp (spectralGap (lc i) (lc j) ln * ((s - t : ℝ) : ℂ)) =
          Complex.exp (ln * (t : ℂ)) * Complex.exp (-ln * (s : ℂ)) *
            Complex.exp (lc i * ((s - t : ℝ) : ℂ)) *
            Complex.exp (lc j * ((s - t : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, spectralGap_def]
        congr 1; simp only [Complex.ofReal_sub]; ring
      rw [hexp]; ring
    rw [hinside]
    have hcont_term : ∀ i j : Fin mc,
        Continuous (fun s : ℝ ↦ (Bn i j * X i * X j) *
          Complex.exp (spectralGap (lc i) (lc j) ln * ((s - t : ℝ) : ℂ))) := fun i j ↦
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const))))
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      (continuous_finsetSum _ fun j _ ↦ hcont_term i j).intervalIntegrable
        (μ := volume) (t - τ) t]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (hcont_term i j).intervalIntegrable (μ := volume) (t - τ) t]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hsub_int :
        (∫ s in (t - τ)..t,
          Complex.exp (spectralGap (lc i) (lc j) ln * ((s - t : ℝ) : ℂ))) =
        ∫ u in (-τ)..(0 : ℝ), Complex.exp (spectralGap (lc i) (lc j) ln * (u : ℂ)) := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ Complex.exp (spectralGap (lc i) (lc j) ln * (u : ℂ))) t
        (a := t - τ) (b := t)
      have ha : t - τ - t = -τ := by ring
      have hb : t - t = 0 := by ring
      simpa only [ha, hb] using hcomp
    rw [hsub_int, integral_cexp_eq_opmExpKernel τ (spectralGap (lc i) (lc j) ln), ← opmCoeffD_def]
    ring
  rw [hforcing_term, hnl_term]
  ring

/-- At `τ = 0`, the time-dependent quadratic OPM parameterization evaluates to the initial value
`ζ`. -/
@[simp]
theorem opmTimeDepParam_zero_tau {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ)
    (Bn : Fin mc → Fin mc → ℂ) (σn ζ : ℂ) (fn : ℝ → ℂ) (X : Fin mc → ℂ) (t : ℝ) :
    opmTimeDepParam lc ln Bn σn ζ fn 0 X t = ζ := by
  rw [opmTimeDepParam_def]; simp

end TimeDependentOPM

/-! ### Small spectral gap regularization and asymptotic limits (`Rem_smallgap`, `Rem_FMT`) -/

section SpectralGapAndAsymptotics

/-- Uniform finite-`τ` bound `‖opmExpKernel τ δ‖ ≤ τ` whenever `0 ≤ τ` and `0 ≤ Re(δ)`, valid
uniformly as `δ → 0`. -/
theorem norm_opmExpKernel_le_of_re_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {δ : ℂ} (hre : 0 ≤ δ.re) :
    ‖opmExpKernel τ δ‖ ≤ τ := by
  rw [← integral_cexp_eq_opmExpKernel τ δ]
  have hle : ∀ s ∈ uIoc (-τ) (0 : ℝ), ‖Complex.exp (δ * (s : ℂ))‖ ≤ 1 := fun s hs ↦ by
    rw [uIoc_of_le (neg_nonpos.mpr hτ)] at hs
    rw [Complex.norm_exp]
    have hprod : (δ * (s : ℂ)).re = δ.re * s := by simp
    rw [hprod]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hre hs.2)
  simpa [abs_of_nonneg hτ] using intervalIntegral.norm_integral_le_of_norm_le_const hle

/-- Small spectral gap regularization (Remark `Rem_smallgap`): for every `τ ≥ 0` and any
eigenvalues with `Re(δ_{ij}^n) ≥ 0`, `‖D_{ij}^n(τ, λ)‖ ≤ τ`, preventing the blow-up of
`1 / δ_{ij}^n` as the spectral gap `δ_{ij}^n → 0`. -/
theorem norm_opmCoeffD_le_of_re_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {li lj ln : ℂ}
    (hre : 0 ≤ (spectralGap li lj ln).re) :
    ‖opmCoeffD τ li lj ln‖ ≤ τ := by
  rw [opmCoeffD_def]
  exact norm_opmExpKernel_le_of_re_nonneg hτ hre

private lemma tendsto_pow_mul_cexp_atTop_nhds_zero (n : ℕ) {a : ℂ} (ha : a.re < 0) :
    Tendsto (fun τ : ℝ ↦ (τ : ℂ) ^ n * Complex.exp ((τ : ℂ) * a)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpos : 0 < -a.re := neg_pos.mpr ha
  have hbase : Tendsto
      (fun τ : ℝ ↦ ((-a.re) ^ n)⁻¹ * (((-a.re) * τ) ^ n * Real.exp (-((-a.re) * τ))))
      atTop (nhds 0) := by
    have hmul : Tendsto (fun τ : ℝ ↦ (-a.re) * τ) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hpos tendsto_id
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hmul).const_mul
      (((-a.re) ^ n)⁻¹)
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ,
    Complex.norm_exp]
  have hre : ((τ : ℂ) * a).re = -((-a.re) * τ) := by simp [mul_comm]
  rw [hre, mul_pow]
  have hne : (-a.re) ^ n ≠ 0 := pow_ne_zero n hpos.ne'
  field_simp [hne]

private lemma tendsto_cexp_atTop_nhds_zero {a : ℂ} (ha : a.re < 0) :
    Tendsto (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * a)) atTop (nhds 0) := by
  simpa using tendsto_pow_mul_cexp_atTop_nhds_zero 0 ha

private lemma tendsto_one_sub_cexp_div_atTop {a c : ℂ} (ha : a.re < 0) :
    Tendsto (fun τ : ℝ ↦ (1 - Complex.exp ((τ : ℂ) * a)) / c) atTop (nhds (1 / c)) := by
  have h := (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_cexp_atTop_nhds_zero ha)
  simpa only [sub_zero] using h.div_const c

/-- As `τ → ∞`, `opmExpKernel τ δ → 1 / δ` whenever `Re(δ) > 0`. -/
theorem tendsto_opmExpKernel_atTop {δ : ℂ} (hre : 0 < δ.re) :
    Tendsto (fun τ : ℝ ↦ opmExpKernel τ δ) atTop (nhds (1 / δ)) := by
  have hne : δ ≠ 0 := by intro h0; simp [h0] at hre
  have heq : (fun τ : ℝ ↦ opmExpKernel τ δ) =
      fun τ : ℝ ↦ (1 - Complex.exp ((τ : ℂ) * (-δ))) / δ := by
    ext τ
    rw [opmExpKernel_of_ne_zero τ hne]
    have harg : -δ * (τ : ℂ) = (τ : ℂ) * (-δ) := by ring
    rw [harg]
  rw [heq]
  exact tendsto_one_sub_cexp_div_atTop (by simpa using neg_lt_zero.mpr hre)

/-- As `τ → ∞`, `D_{ij}^n(τ, λ) → 1 / δ_{ij}^n` whenever `Re(δ_{ij}^n) > 0`
(Remark `Rem_smallgap`). -/
theorem tendsto_opmCoeffD_atTop {li lj ln : ℂ} (hre : 0 < (spectralGap li lj ln).re) :
    Tendsto (fun τ : ℝ ↦ opmCoeffD τ li lj ln) atTop (nhds (1 / spectralGap li lj ln)) := by
  simpa [opmCoeffD_def] using tendsto_opmExpKernel_atTop hre

/-- As `τ → ∞`, `opmLinearExpKernel τ a → -(1 / a ^ 2)` whenever `Re(a) > 0`. -/
theorem tendsto_opmLinearExpKernel_atTop {a : ℂ} (hre : 0 < a.re) :
    Tendsto (fun τ : ℝ ↦ opmLinearExpKernel τ a) atTop (nhds (-(1 / a ^ 2))) := by
  have ha : a ≠ 0 := by intro h0; simp [h0] at hre
  have hneg : (-a).re < 0 := by simpa using neg_lt_zero.mpr hre
  have heq : (fun τ : ℝ ↦ opmLinearExpKernel τ a) = fun τ : ℝ ↦
      ((τ : ℂ) * Complex.exp ((τ : ℂ) * (-a))) / a -
        (1 - Complex.exp ((τ : ℂ) * (-a))) / a ^ 2 := by
    ext τ
    rw [opmLinearExpKernel_def]
    simp only [ha, ↓reduceIte]
    have harg : -a * (τ : ℂ) = (τ : ℂ) * (-a) := by ring
    rw [harg]
  rw [heq]
  have h1 : Tendsto (fun τ : ℝ ↦ ((τ : ℂ) * Complex.exp ((τ : ℂ) * (-a))) / a)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_cexp_atTop_nhds_zero 1 hneg).div_const a
  simpa only [zero_sub] using h1.sub (tendsto_one_sub_cexp_div_atTop (c := a ^ 2) hneg)

/-- Convergence of the state–forcing coefficient `V_{ij}^n(τ, λ)` as `τ → ∞` under
`Re(l_i - l_n) > 0` and `Re(δ_{ij}^n) > 0` (Remark `Rem_smallgap`). Both branches of Eq. `Eq_Vn`
converge to the unified limit `-1 / (δ_{ij}^n (l_i - l_n))`. -/
theorem tendsto_opmCoeffV_atTop {li lj ln : ℂ}
    (hiln : 0 < (li - ln).re) (hgap : 0 < (spectralGap li lj ln).re) :
    Tendsto (fun τ : ℝ ↦ opmCoeffV τ li lj ln) atTop
      (nhds (-(1 / (spectralGap li lj ln * (li - ln))))) := by
  have hiln_ne : li - ln ≠ 0 := by intro h; simp [h] at hiln
  have hgap_ne : spectralGap li lj ln ≠ 0 := by intro h; simp [h] at hgap
  by_cases hlj : lj = 0
  · subst hlj
    have hfun : (fun τ : ℝ ↦ opmCoeffV τ li 0 ln) =
        fun τ : ℝ ↦ opmLinearExpKernel τ (li - ln) := by
      ext τ
      rw [opmCoeffV_def, opmLinearExpKernel_def]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hiln_ne]
      have harg : -(τ : ℂ) * (li - ln) = -(li - ln) * (τ : ℂ) := by ring
      rw [harg]
    rw [hfun]
    have hlim : -(1 / (li - ln) ^ 2) = -(1 / (spectralGap li 0 ln * (li - ln))) := by
      rw [spectralGap_def]; ring
    rw [← hlim]
    exact tendsto_opmLinearExpKernel_atTop hiln
  · have hfun : (fun τ : ℝ ↦ opmCoeffV τ li lj ln) =
        fun τ : ℝ ↦ (opmCoeffD τ li lj ln - opmExpKernel τ (li - ln)) / lj := by
      ext τ; rw [opmCoeffV_def]; simp [hlj]
    rw [hfun]
    have hlim : (1 / spectralGap li lj ln - 1 / (li - ln)) / lj =
        -(1 / (spectralGap li lj ln * (li - ln))) := by
      have hgap_eq : spectralGap li lj ln = li + lj - ln := spectralGap_def li lj ln
      field_simp [hlj, hiln_ne, hgap_ne]
      rw [hgap_eq]; ring
    rw [← hlim]
    exact ((tendsto_opmCoeffD_atTop hgap).sub (tendsto_opmExpKernel_atTop hiln)).div_const lj

/-- Convergence of the forcing–forcing coefficient `U_{ij}^n(τ, λ)` as `τ → ∞` under
`Re(l_n) < 0`, `Re(l_i - l_n) > 0`, `Re(l_j - l_n) > 0`, and `Re(δ_{ij}^n) > 0`
(Remark `Rem_smallgap`). All four branches of Eq. `Eq_Un` converge to the unified limit
`(2 l_n - l_i - l_j) / (δ_{ij}^n (l_i - l_n) (l_j - l_n) l_n)`. -/
theorem tendsto_opmCoeffU_atTop {li lj ln : ℂ}
    (hln : ln.re < 0) (hiln : 0 < (li - ln).re) (hjln : 0 < (lj - ln).re)
    (hgap : 0 < (spectralGap li lj ln).re) :
    Tendsto (fun τ : ℝ ↦ opmCoeffU τ li lj ln) atTop
      (nhds ((2 * ln - li - lj) / (spectralGap li lj ln * (li - ln) * (lj - ln) * ln))) := by
  have hln_ne : ln ≠ 0 := by intro h; simp [h] at hln
  have hiln_ne : li - ln ≠ 0 := by intro h; simp [h] at hiln
  have hjln_ne : lj - ln ≠ 0 := by intro h; simp [h] at hjln
  have hgap_ne : spectralGap li lj ln ≠ 0 := by intro h; simp [h] at hgap
  have hlin_ln : Tendsto
      (fun τ : ℝ ↦
        (τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
          (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2)
      atTop (nhds (1 / ln ^ 2)) := by
    have h1 : Tendsto (fun τ : ℝ ↦ (τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln)
        atTop (nhds 0) := by
      simpa using (tendsto_pow_mul_cexp_atTop_nhds_zero 1 hln).div_const ln
    simpa only [zero_add] using h1.add (tendsto_one_sub_cexp_div_atTop (c := ln ^ 2) hln)
  by_cases hli : li = 0
  · by_cases hlj : lj = 0
    · subst hli; subst hlj
      have hfun : (fun τ : ℝ ↦ opmCoeffU τ 0 0 ln) = fun τ : ℝ ↦
          (τ : ℂ) ^ 2 * Complex.exp ((τ : ℂ) * ln) / ln -
            (2 / ln) * ((τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
              (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2) := by
        ext τ; rw [opmCoeffU_def]; simp
      rw [hfun]
      have hsq : Tendsto (fun τ : ℝ ↦ (τ : ℂ) ^ 2 * Complex.exp ((τ : ℂ) * ln) / ln)
          atTop (nhds 0) := by
        simpa using (tendsto_pow_mul_cexp_atTop_nhds_zero 2 hln).div_const ln
      have hlim : 0 - (2 / ln) * (1 / ln ^ 2) =
          (2 * ln - 0 - 0) / (spectralGap 0 0 ln * (0 - ln) * (0 - ln) * ln) := by
        rw [spectralGap_def]; field_simp [hln_ne]; ring
      rw [← hlim]
      exact hsq.sub (hlin_ln.const_mul (2 / ln))
    · subst hli
      have hfun : (fun τ : ℝ ↦ opmCoeffU τ 0 lj ln) = fun τ : ℝ ↦
          lj⁻¹ * (opmLinearExpKernel τ (lj - ln) +
            ((τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
              (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2)) := by
        ext τ
        rw [opmCoeffU_def, opmLinearExpKernel_def]
        simp only [ne_eq, not_true_eq_false, hlj, not_false_eq_true, false_and, ↓reduceIte,
          true_and, hjln_ne]
        have harg : -(τ : ℂ) * (lj - ln) = -(lj - ln) * (τ : ℂ) := by ring
        rw [harg]; ring
      rw [hfun]
      have hlim : lj⁻¹ * (-(1 / (lj - ln) ^ 2) + 1 / ln ^ 2) =
          (2 * ln - 0 - lj) / (spectralGap 0 lj ln * (0 - ln) * (lj - ln) * ln) := by
        rw [spectralGap_def]; field_simp [hlj, hjln_ne, hln_ne]; ring
      rw [← hlim]
      exact ((tendsto_opmLinearExpKernel_atTop hjln).add hlin_ln).const_mul lj⁻¹
  · by_cases hlj : lj = 0
    · subst hlj
      have hfun : (fun τ : ℝ ↦ opmCoeffU τ li 0 ln) = fun τ : ℝ ↦
          li⁻¹ * (opmLinearExpKernel τ (li - ln) +
            ((τ : ℂ) * Complex.exp ((τ : ℂ) * ln) / ln +
              (1 - Complex.exp ((τ : ℂ) * ln)) / ln ^ 2)) := by
        ext τ
        rw [opmCoeffU_def, opmLinearExpKernel_def]
        simp only [ne_eq, hli, not_false_eq_true, not_true_eq_false, and_false, ↓reduceIte,
          and_true, hiln_ne]
        have harg : -(τ : ℂ) * (li - ln) = -(li - ln) * (τ : ℂ) := by ring
        rw [harg]; ring
      rw [hfun]
      have hlim : li⁻¹ * (-(1 / (li - ln) ^ 2) + 1 / ln ^ 2) =
          (2 * ln - li - 0) / (spectralGap li 0 ln * (li - ln) * (0 - ln) * ln) := by
        rw [spectralGap_def]; field_simp [hli, hiln_ne, hln_ne]; ring
      rw [← hlim]
      exact ((tendsto_opmLinearExpKernel_atTop hiln).add hlin_ln).const_mul li⁻¹
    · have hfun : (fun τ : ℝ ↦ opmCoeffU τ li lj ln) = fun τ : ℝ ↦
          (li * lj)⁻¹ * (opmCoeffD τ li lj ln - opmExpKernel τ (li - ln) -
            opmExpKernel τ (lj - ln) - (1 - Complex.exp ((τ : ℂ) * ln)) / ln) := by
        ext τ; rw [opmCoeffU_def]; simp [hli, hlj]
      rw [hfun]
      have hlim : (li * lj)⁻¹ *
          (1 / spectralGap li lj ln - 1 / (li - ln) - 1 / (lj - ln) - 1 / ln) =
          (2 * ln - li - lj) / (spectralGap li lj ln * (li - ln) * (lj - ln) * ln) := by
        have hgap_eq : spectralGap li lj ln = li + lj - ln := spectralGap_def li lj ln
        field_simp [hli, hlj, hln_ne, hiln_ne, hjln_ne, hgap_ne]
        rw [hgap_eq]; ring
      rw [← hlim]
      exact ((((tendsto_opmCoeffD_atTop hgap).sub (tendsto_opmExpKernel_atTop hiln)).sub
        (tendsto_opmExpKernel_atTop hjln)).sub
        (tendsto_one_sub_cexp_div_atTop (c := ln) hln)).const_mul (li * lj)⁻¹

/-- Asymptotic convergence of the low-order forcing correction `R_n(F, λ, τ, X)` as `τ → ∞`
under `Re(l_n) < 0`, `Re(l_i - l_n) > 0`, and `Re(δ_{ij}^n) > 0` (Remark `Rem_smallgap`). -/
theorem tendsto_opmLowOrderR_atTop {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ)
    (Bn : Fin mc → Fin mc → ℂ) (Fc : Fin mc → ℂ) (X : Fin mc → ℂ)
    (hln : ln.re < 0) (hsep : ∀ i : Fin mc, 0 < (lc i - ln).re)
    (hgap : ∀ i j : Fin mc, 0 < (spectralGap (lc i) (lc j) ln).re) :
    Tendsto (fun τ : ℝ ↦ opmLowOrderR lc ln Bn Fc τ X) atTop
      (nhds
        ((∑ i : Fin mc, ∑ j : Fin mc,
          (2 * ln - lc i - lc j) /
            (spectralGap (lc i) (lc j) ln * (lc i - ln) * (lc j - ln) * ln) *
            Bn i j * Fc i * Fc j) +
          ∑ i : Fin mc, ∑ j : Fin mc,
            -(1 / (spectralGap (lc i) (lc j) ln * (lc i - ln))) *
              Fc j * (Bn i j + Bn j i) * X i)) := by
  have hfun : (fun τ : ℝ ↦ opmLowOrderR lc ln Bn Fc τ X) = fun τ : ℝ ↦
      (∑ i : Fin mc, ∑ j : Fin mc, opmCoeffU τ (lc i) (lc j) ln * Bn i j * Fc i * Fc j) +
        ∑ i : Fin mc, ∑ j : Fin mc,
          opmCoeffV τ (lc i) (lc j) ln * Fc j * (Bn i j + Bn j i) * X i := by
    ext τ; exact opmLowOrderR_def lc ln Bn Fc τ X
  rw [hfun]
  refine (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_).add
    (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_)
  · exact (((tendsto_opmCoeffU_atTop hln (hsep i) (hsep j) (hgap i j)).mul_const
      (Bn i j)).mul_const (Fc i)).mul_const (Fc j)
  · exact (((tendsto_opmCoeffV_atTop (hsep i) (hgap i j)).mul_const
      (Fc j)).mul_const (Bn i j + Bn j i)).mul_const (X i)

/-- Asymptotic convergence of the unforced quadratic OPM parameterization `opmQuadParam` to the
local invariant manifold formula `imQuadParam` (Eq. `Eq_h2`) as `τ → ∞` under the spectral gap
condition `Re(δ_{ij}^n) > 0` for active interactions `B_{ij}^n ≠ 0` (Remark `Rem_smallgap` and
Appendix D). -/
theorem tendsto_opmQuadParam_zero_forcing_atTop {mc : ℕ} (lc : Fin mc → ℂ) (ln : ℂ)
    (Bn : Fin mc → Fin mc → ℂ) (X : Fin mc → ℂ)
    (hgap : ∀ i j : Fin mc, Bn i j ≠ 0 → 0 < (spectralGap (lc i) (lc j) ln).re) :
    Tendsto (fun τ : ℝ ↦ opmQuadParam lc ln Bn 0 0 τ X) atTop
      (nhds (imQuadParam lc ln Bn X)) := by
  have hfun : (fun τ : ℝ ↦ opmQuadParam lc ln Bn 0 0 τ X) =
      fun τ : ℝ ↦ ∑ i : Fin mc, ∑ j : Fin mc,
        opmCoeffD τ (lc i) (lc j) ln * Bn i j * X i * X j := by
    ext τ; rw [opmQuadParam_def, opmLowOrderR_def]; simp
  rw [hfun, imQuadParam_def]
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
  by_cases hB : Bn i j = 0
  · simp [hB]
  · have hlim : 1 / spectralGap (lc i) (lc j) ln * Bn i j * X i * X j =
        Bn i j / spectralGap (lc i) (lc j) ln * X i * X j := by ring
    rw [← hlim]
    exact (((tendsto_opmCoeffD_atTop (hgap i j hB)).mul_const (Bn i j)).mul_const (X i)).mul_const
      (X j)

/-- Recovery of the Foias–Manley–Temam (FMT) approximate inertial manifold parameterization
(Appendix D Eq. `Eq_FMT` and Remark `Rem_FMT`) from the local invariant manifold formula
`imQuadParam` (Eq. `Eq_h2`) when the coarse eigenvalues vanish (`l_c = 0`) and `l_n ≠ 0`. -/
theorem imQuadParam_eq_fmtQuadParam_of_zero_coarse {mc : ℕ} (ln : ℂ)
    (Bn : Fin mc → Fin mc → ℂ) (X : Fin mc → ℂ) (hln : ln ≠ 0) :
    imQuadParam (0 : Fin mc → ℂ) ln Bn X = fmtQuadParam ln Bn X := by
  rw [imQuadParam_def, fmtQuadParam_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.zero_apply, spectralGap_def, zero_add, zero_sub]
  apply mul_right_cancel₀ hln
  calc
    Bn i j / (-ln) * X i * X j * ln
      = -(Bn i j / (-ln) * (-ln) * X i * X j) := by ring
    _ = -(Bn i j * X i * X j) := by rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hln)]
    _ = -(Bn i j / ln * ln * X i * X j) := by rw [div_mul_cancel₀ _ hln]
    _ = -(Bn i j / ln * X i * X j) * ln := by ring

end SpectralGapAndAsymptotics

end Papers.arxiv_2307_06537

end
