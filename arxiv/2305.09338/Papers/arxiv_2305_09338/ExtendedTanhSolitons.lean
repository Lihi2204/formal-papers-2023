module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Al-Zafar Khan, Mervlyn Moodley,
   Francesco Petruccione, "Soliton Solutions and Conservation Laws for a Self-interacting Scalar
   Field in \(\phi^{4}\) Theory", arXiv:2305.09338 (v1), https://arxiv.org/abs/2305.09338v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2305_09338.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Traveling-Wave Reduction and Extended Tanh Solitons (Section 3.1, Table 1, Appendix A)

This module formalizes the traveling-wave reduction of the $(1+1)$-dimensional $\Phi^{4}$ PDE
(Section 3, Equations `(7.1)`–`(8)`), the degree-balance and polynomial algebraic system of the
extended hyperbolic tangent method (Section 3.1, Equations `(9)`–`(10.7)`, Appendix A), the
complete algebraic classification of nontrivial solutions, and verification of all ten rows of
Table 1, including counterexamples and sharp sign repairs for Rows 3 and 10.

## Main declarations

* `Papers.arxiv_2305_09338.travelingWaveR`, `Papers.arxiv_2305_09338.travelingWaveC`,
  `Papers.arxiv_2305_09338.phi4Residual1DR_travelingWaveR`,
  `Papers.arxiv_2305_09338.phi4Residual1DC_travelingWaveC`: real and complex traveling-wave
  reductions from the $(1+1)$-dimensional PDE `(6.5)` to the ODE `(8)`.
* `Papers.arxiv_2305_09338.xtanh_degree_balance`, `Papers.arxiv_2305_09338.xtanhAnsatz`,
  `Papers.arxiv_2305_09338.xtanhCoeff6` .. `Papers.arxiv_2305_09338.xtanhCoeff0`,
  `Papers.arxiv_2305_09338.xtanh_ode_residual_eq_poly`,
  `Papers.arxiv_2305_09338.xtanh_algebraic_classification`: extended tanh ansatz, polynomial
  master identity, and complete algebraic classification of nontrivial parameter branches.
* `Papers.arxiv_2305_09338.table1Row1Sol` .. `Papers.arxiv_2305_09338.table1Row10RepairedSol`:
  explicit soliton families for all ten rows of Table 1, ODE/PDE verification theorems, Figure 1
  stationary threshold check at `m = 2, c = 1`, and counterexamples for printed Rows 3 and 10.

## Source correspondence

Read against `arXiv:2305.09338v1`: `\label{7.1}`,
`\label{10.1}`–`\label{10.7}`, Figure 1, Appendix A `\label{A.4}`,
`\label{table:8}`.

## Formalization Notes

* Table 1, Row 1 (`table:1`): the tuple column lists a 3-tuple `(0, ± im/√c, ± √((m²+2)/2))`,
  omitting `b₁ = 0`.
* Table 1, Rows 1, 2, 5, 6 (`table:1`): Row 2's tuple lists only `+√((m²+2)/2)` whereas the
  solution column includes both `±`; Rows 5 and 6's tuples repeat `w = -√(4-m²)/2` whereas their
  solution columns use `x - (√(4-m²)/2) t`, corresponding to `w = +√(4-m²)/2`.
* Table 1, Row 3 (`table:1`): the printed solution has `+(m/√(2c)) tanh + (m/√(2c)) coth`, which
  fails ODE `(8)` and PDE `(6.5)` (`table1Row3PrintedSol_counterexample_ode` and
  `table1Row3PrintedSol_counterexample_pde`); replacing the `tanh` sign with `-` matches the Row 3
  tuple and yields a genuine solution (`table1Row3RepairedSol_solves_ode`,
  `table1Row3RepairedSol_solves_pde`).
* Table 1, Row 10 (`table:1`): the printed solution has `-(im/(2√c)) tanh + (im/(2√c)) coth`,
  which fails ODE `(8)` and PDE `(6.5)` (`table1Row10PrintedSol_counterexample_ode` and
  `table1Row10PrintedSol_counterexample_pde`); replacing the `tanh` sign with `+` matches the Row 10
  tuple and yields a genuine solution (`table1Row10RepairedSol_solves_ode`,
  `table1Row10RepairedSol_solves_pde`).
-/

public section

namespace Papers.arxiv_2305_09338

open Real
open scoped Topology

/-! ### Traveling-Wave Reduction (Equations `(7.1)`, `(7.2)`, `(8)`) -/

private noncomputable def waveCoordCLM (w : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - w • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma waveCoordCLM_apply (w : ℝ) (p : ℝ × ℝ) :
    waveCoordCLM w p = p.1 - w * p.2 := by
  simp [waveCoordCLM]

private noncomputable def waveCoordCLMC (w : ℝ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (waveCoordCLM w)

private lemma waveCoordCLMC_apply (w : ℝ) (p : ℝ × ℝ) :
    waveCoordCLMC w p = ((p.1 - w * p.2 : ℝ) : ℂ) := by
  simp [waveCoordCLMC, waveCoordCLM_apply]

/-- Real traveling-wave ansatz $\phi(x, t) = U(x - wt)$ from Equations `(7.1)`–`(7.2)`. -/
noncomputable def travelingWaveR (w : ℝ) (U : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  U (p.1 - w * p.2)

theorem travelingWaveR_def (w : ℝ) (U : ℝ → ℝ) :
    travelingWaveR w U = fun p ↦ U (p.1 - w * p.2) := by
  rfl

@[simp]
theorem travelingWaveR_apply (w : ℝ) (U : ℝ → ℝ) (p : ℝ × ℝ) :
    travelingWaveR w U p = U (p.1 - w * p.2) := by
  rfl

/-- Complex traveling-wave ansatz $\phi(x, t) = U(x - wt)$ with real spacetime coordinates
`(x, t)` embedded into `ℂ`. -/
noncomputable def travelingWaveC (w : ℝ) (U : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  U (((p.1 - w * p.2 : ℝ) : ℂ))

theorem travelingWaveC_def (w : ℝ) (U : ℂ → ℂ) :
    travelingWaveC w U = fun p ↦ U (((p.1 - w * p.2 : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem travelingWaveC_apply (w : ℝ) (U : ℂ → ℂ) (p : ℝ × ℝ) :
    travelingWaveC w U p = U ((p.1 : ℂ) - (w : ℂ) * (p.2 : ℂ)) := by
  simp [travelingWaveC]

/-- Real traveling-wave reduction from the $(1+1)$-dimensional $\Phi^{4}$ PDE `(6.5)` to the
ODE `(8)` for `ContDiffAt ℝ 2` profiles. -/
theorem phi4Residual1DR_travelingWaveR {w m c : ℝ} {U : ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U (p.1 - w * p.2)) :
    phi4Residual1DR m c (travelingWaveR w U) p = phi4ODEResidual w m c U (p.1 - w * p.2) := by
  have hev : ∀ᶠ ξ in 𝓝 (waveCoordCLM w p), ContDiffAt ℝ 2 U ξ :=
    hU.eventually (by simp)
  have hmem : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 U (waveCoordCLM w q) :=
    (waveCoordCLM w).continuous.continuousAt.eventually hev
  have hderivU : DifferentiableAt ℝ (deriv U) (waveCoordCLM w p) := by
    have hf : ContDiffAt ℝ 1 (fderiv ℝ U) (waveCoordCLM w p) :=
      hU.fderiv_right (m := 1) (by norm_num)
    have hd : DifferentiableAt ℝ (fderiv ℝ U) (waveCoordCLM w p) :=
      hf.differentiableAt (by norm_num)
    have hcomp : DifferentiableAt ℝ (fun ξ ↦ fderiv ℝ U ξ (1 : ℝ)) (waveCoordCLM w p) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (waveCoordCLM w p) hd
    simpa [fderiv_eq_smul_deriv] using hcomp
  have hsecond : ∀ v : ℝ × ℝ,
      partialDir (partialDir (travelingWaveR w U) v) v p =
        (waveCoordCLM w v) ^ 2 * deriv (deriv U) (p.1 - w * p.2) := by
    intro v
    have heq : partialDir (travelingWaveR w U) v =ᶠ[𝓝 p]
        fun q ↦ waveCoordCLM w v * deriv U (waveCoordCLM w q) := by
      filter_upwards [hmem] with q hq
      have hqd : DifferentiableAt ℝ U (waveCoordCLM w q) := hq.differentiableAt (by norm_num)
      change partialDir (fun r ↦ U (waveCoordCLM w r)) v q = _
      rw [partialDir_comp_linear_real (waveCoordCLM w) hqd, smul_eq_mul]
    rw [partialDir_def, heq.fderiv_eq, ← partialDir_def]
    have hcomp_diff : DifferentiableAt ℝ (fun q ↦ deriv U (waveCoordCLM w q)) p :=
      hderivU.comp p (waveCoordCLM w).differentiableAt
    rw [partialDir_const_mul (waveCoordCLM w v) (fun q ↦ deriv U (waveCoordCLM w q)) v p
      hcomp_diff]
    rw [partialDir_comp_linear_real (waveCoordCLM w) hderivU, smul_eq_mul]
    simp only [waveCoordCLM_apply]
    ring
  have ht := hsecond (0, 1)
  have hx := hsecond (1, 0)
  have hvt : waveCoordCLM w (0, 1) = -w := by simp [waveCoordCLM_apply]
  have hvx : waveCoordCLM w (1, 0) = 1 := by simp [waveCoordCLM_apply]
  rw [hvt] at ht
  rw [hvx] at hx
  rw [phi4Residual1DR_def, phi4ODEResidual_def, ht, hx, travelingWaveR_def]
  ring

/-- Global version of `phi4Residual1DR_travelingWaveR` for `ContDiff ℝ 2` profiles. -/
theorem phi4Residual1DR_travelingWaveR_of_contDiff {w m c : ℝ} {U : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (p : ℝ × ℝ) :
    phi4Residual1DR m c (travelingWaveR w U) p = phi4ODEResidual w m c U (p.1 - w * p.2) :=
  phi4Residual1DR_travelingWaveR hU.contDiffAt

/-- Complex traveling-wave reduction from the $(1+1)$-dimensional complex $\Phi^{4}$ PDE `(6.5)`
to the complex ODE `(8)` on a neighborhood of complex differentiability. -/
theorem phi4Residual1DC_travelingWaveC {w : ℝ} {m c : ℂ} {U : ℂ → ℂ} {p : ℝ × ℝ}
    (hU : ∀ᶠ z in 𝓝 (((p.1 - w * p.2 : ℝ) : ℂ)), DifferentiableAt ℂ U z)
    (hU' : DifferentiableAt ℂ (deriv U) (((p.1 - w * p.2 : ℝ) : ℂ))) :
    phi4Residual1DC m c (travelingWaveC w U) p =
      phi4ODEResidualC (w : ℂ) m c U (((p.1 - w * p.2 : ℝ) : ℂ)) := by
  have hmem : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ U (waveCoordCLMC w q) :=
    (waveCoordCLMC w).continuous.continuousAt.eventually hU
  have hsecond : ∀ v : ℝ × ℝ,
      partialDir (partialDir (travelingWaveC w U) v) v p =
        (waveCoordCLMC w v) ^ 2 * deriv (deriv U) (((p.1 - w * p.2 : ℝ) : ℂ)) := by
    intro v
    have heq : partialDir (travelingWaveC w U) v =ᶠ[𝓝 p]
        fun q ↦ waveCoordCLMC w v * deriv U (waveCoordCLMC w q) := by
      filter_upwards [hmem] with q hq
      change partialDir (fun r ↦ U (waveCoordCLMC w r)) v q = _
      rw [partialDir_comp_scalar hq (waveCoordCLMC w).differentiableAt, partialDir_clm, mul_comm]
    rw [partialDir_def, heq.fderiv_eq, ← partialDir_def]
    have hU'R : DifferentiableAt ℝ (deriv U) (waveCoordCLMC w p) := by
      simpa [waveCoordCLMC_apply] using hU'.restrictScalars ℝ
    have hcomp_diff : DifferentiableAt ℝ (fun q ↦ deriv U (waveCoordCLMC w q)) p :=
      hU'R.comp p (waveCoordCLMC w).differentiableAt
    rw [partialDir_const_mul (waveCoordCLMC w v) (fun q ↦ deriv U (waveCoordCLMC w q)) v p
      hcomp_diff]
    have hU'p : DifferentiableAt ℂ (deriv U) (waveCoordCLMC w p) := by
      simpa [waveCoordCLMC_apply] using hU'
    rw [partialDir_comp_scalar hU'p (waveCoordCLMC w).differentiableAt, partialDir_clm]
    simp only [waveCoordCLMC_apply]
    ring
  have ht := hsecond (0, 1)
  have hx := hsecond (1, 0)
  have hvt : waveCoordCLMC w (0, 1) = (-w : ℂ) := by simp [waveCoordCLMC_apply]
  have hvx : waveCoordCLMC w (1, 0) = (1 : ℂ) := by simp [waveCoordCLMC_apply]
  rw [hvt] at ht
  rw [hvx] at hx
  rw [phi4Residual1DC_def, phi4ODEResidualC_def, ht, hx]
  have hval : travelingWaveC w U p = U (((p.1 - w * p.2 : ℝ) : ℂ)) := by rfl
  rw [hval]
  ring

/-- Complex traveling-wave reduction under `ContDiffAt ℂ 2`. -/
theorem phi4Residual1DC_travelingWaveC_of_contDiffAt {w : ℝ} {m c : ℂ} {U : ℂ → ℂ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℂ 2 U (((p.1 - w * p.2 : ℝ) : ℂ))) :
    phi4Residual1DC m c (travelingWaveC w U) p =
      phi4ODEResidualC (w : ℂ) m c U (((p.1 - w * p.2 : ℝ) : ℂ)) := by
  have hnhds : ∀ᶠ z in 𝓝 (((p.1 - w * p.2 : ℝ) : ℂ)), DifferentiableAt ℂ U z :=
    (hU.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hU' : DifferentiableAt ℂ (deriv U) (((p.1 - w * p.2 : ℝ) : ℂ)) := by
    have hf : ContDiffAt ℂ 1 (fderiv ℂ U) (((p.1 - w * p.2 : ℝ) : ℂ)) :=
      hU.fderiv_right (m := 1) (by norm_num)
    have hd : DifferentiableAt ℂ (fderiv ℂ U) (((p.1 - w * p.2 : ℝ) : ℂ)) :=
      hf.differentiableAt (by norm_num)
    have hcomp : DifferentiableAt ℂ (fun z ↦ fderiv ℂ U z (1 : ℂ))
        (((p.1 - w * p.2 : ℝ) : ℂ)) :=
      (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).differentiableAt.comp _ hd
    simpa [fderiv_eq_smul_deriv] using hcomp
  exact phi4Residual1DC_travelingWaveC hnhds hU'

/-! ### Complex Hyperbolic Calculus and Extended Tanh Master Identity -/

/-- Complex derivative of `Complex.tanh` away from zeros of `Complex.cosh`. -/
theorem hasDerivAt_tanhC {z : ℂ} (hc : Complex.cosh z ≠ 0) :
    HasDerivAt Complex.tanh (1 / Complex.cosh z ^ 2) z := by
  have h : HasDerivAt (fun w ↦ Complex.sinh w / Complex.cosh w) _ z :=
    (Complex.hasDerivAt_sinh z).div (Complex.hasDerivAt_cosh z) hc
  have hfun : Complex.tanh = fun w ↦ Complex.sinh w / Complex.cosh w :=
    funext fun w ↦ Complex.tanh_eq_sinh_div_cosh w
  rw [← hfun] at h
  convert h using 1
  have hpyth := Complex.cosh_sq_sub_sinh_sq z
  rw [← sq, ← sq]
  linear_combination (1 / Complex.cosh z ^ 2) * (-hpyth)

/-- Identity `1 - Complex.tanh z ^ 2 = 1 / Complex.cosh z ^ 2` for `Complex.cosh z ≠ 0`. -/
theorem one_sub_tanh_sqC {z : ℂ} (hc : Complex.cosh z ≠ 0) :
    1 - Complex.tanh z ^ 2 = 1 / Complex.cosh z ^ 2 := by
  have hpyth := Complex.cosh_sq_sub_sinh_sq z
  rw [Complex.tanh_eq_sinh_div_cosh]
  field_simp [hc]
  linear_combination hpyth

/-- Identity `1 - Complex.coth z ^ 2 = -1 / Complex.sinh z ^ 2` for `Complex.sinh z ≠ 0`. -/
theorem one_sub_coth_sqC {z : ℂ} (hs : Complex.sinh z ≠ 0) :
    1 - Complex.coth z ^ 2 = -1 / Complex.sinh z ^ 2 := by
  have hpyth := Complex.cosh_sq_sub_sinh_sq z
  rw [Complex.coth_def]
  field_simp [hs]
  linear_combination -hpyth

/-- `Complex.coth` is the pointwise reciprocal of `Complex.tanh` on `ℂ`. -/
theorem coth_eq_inv_tanhC (z : ℂ) : Complex.coth z = (Complex.tanh z)⁻¹ := by
  rw [Complex.coth_def, Complex.tanh_eq_sinh_div_cosh, inv_div]

/-- Nonvanishing of `Complex.tanh z` when both `Complex.cosh z` and `Complex.sinh z` are
nonzero. -/
theorem tanh_ne_zero_of_ne {z : ℂ} (hc : Complex.cosh z ≠ 0) (hs : Complex.sinh z ≠ 0) :
    Complex.tanh z ≠ 0 := by
  rw [Complex.tanh_eq_sinh_div_cosh]
  exact div_ne_zero hs hc

/-- Appendix A degree-balance equation `n + 2 = 3 * n ↔ n = 1` for the $\Phi^{4}$ ODE `(8)`. -/
theorem xtanh_degree_balance (n : ℤ) : n + 2 = 3 * n ↔ n = 1 := by
  omega

/-- Extended hyperbolic tangent ansatz `U(ξ) = a₀ + a₁ * tanh ξ + b₁ * coth ξ` from
Equation `(9)`. -/
noncomputable def xtanhAnsatz (a₀ a₁ b₁ : ℂ) (ξ : ℂ) : ℂ :=
  a₀ + a₁ * Complex.tanh ξ + b₁ * Complex.coth ξ

theorem xtanhAnsatz_def (a₀ a₁ b₁ : ℂ) :
    xtanhAnsatz a₀ a₁ b₁ = fun ξ ↦ a₀ + a₁ * Complex.tanh ξ + b₁ * Complex.coth ξ := by
  rfl

@[simp]
theorem xtanhAnsatz_apply (a₀ a₁ b₁ ξ : ℂ) :
    xtanhAnsatz a₀ a₁ b₁ ξ = a₀ + a₁ * Complex.tanh ξ + b₁ * Complex.coth ξ := by
  rfl

/-- Coefficient of $Z^{6}$ in Equation `(10.1)`. -/
def xtanhCoeff6 (w c a₁ : ℂ) : ℂ :=
  2 * a₁ * w ^ 2 + a₁ ^ 3 * c - 2 * a₁

/-- Coefficient of $Z^{5}$ in Equation `(10.2)`. -/
def xtanhCoeff5 (c a₀ a₁ : ℂ) : ℂ :=
  3 * a₀ * a₁ ^ 2 * c

/-- Coefficient of $Z^{4}$ in Equation `(10.3)`. -/
def xtanhCoeff4 (w m c a₀ a₁ b₁ : ℂ) : ℂ :=
  2 * a₁ + 3 * a₀ ^ 2 * a₁ * c + 3 * a₁ ^ 2 * b₁ * c + a₁ * m ^ 2 - 2 * a₁ * w ^ 2

/-- Coefficient of $Z^{3}$ in Equation `(10.4)`. -/
def xtanhCoeff3 (m c a₀ a₁ b₁ : ℂ) : ℂ :=
  a₀ ^ 3 * c + 6 * a₀ * a₁ * b₁ * c + a₀ * m ^ 2

/-- Coefficient of $Z^{2}$ in Equation `(10.5)`. -/
def xtanhCoeff2 (w m c a₀ a₁ b₁ : ℂ) : ℂ :=
  2 * b₁ + 3 * a₀ ^ 2 * b₁ * c + 3 * a₁ * b₁ ^ 2 * c + b₁ * m ^ 2 - 2 * b₁ * w ^ 2

/-- Coefficient of $Z^{1}$ in Equation `(10.6)`. -/
def xtanhCoeff1 (c a₀ b₁ : ℂ) : ℂ :=
  3 * a₀ * b₁ ^ 2 * c

/-- Constant coefficient ($Z^{0}$) in Equation `(10.7)`. -/
def xtanhCoeff0 (w c b₁ : ℂ) : ℂ :=
  2 * b₁ * w ^ 2 + b₁ ^ 3 * c - 2 * b₁

theorem xtanhCoeff6_def (w c a₁ : ℂ) :
    xtanhCoeff6 w c a₁ = 2 * a₁ * w ^ 2 + a₁ ^ 3 * c - 2 * a₁ := by
  rfl

theorem xtanhCoeff5_def (c a₀ a₁ : ℂ) :
    xtanhCoeff5 c a₀ a₁ = 3 * a₀ * a₁ ^ 2 * c := by
  rfl

theorem xtanhCoeff4_def (w m c a₀ a₁ b₁ : ℂ) :
    xtanhCoeff4 w m c a₀ a₁ b₁ =
      2 * a₁ + 3 * a₀ ^ 2 * a₁ * c + 3 * a₁ ^ 2 * b₁ * c + a₁ * m ^ 2 - 2 * a₁ * w ^ 2 := by
  rfl

theorem xtanhCoeff3_def (m c a₀ a₁ b₁ : ℂ) :
    xtanhCoeff3 m c a₀ a₁ b₁ = a₀ ^ 3 * c + 6 * a₀ * a₁ * b₁ * c + a₀ * m ^ 2 := by
  rfl

theorem xtanhCoeff2_def (w m c a₀ a₁ b₁ : ℂ) :
    xtanhCoeff2 w m c a₀ a₁ b₁ =
      2 * b₁ + 3 * a₀ ^ 2 * b₁ * c + 3 * a₁ * b₁ ^ 2 * c + b₁ * m ^ 2 - 2 * b₁ * w ^ 2 := by
  rfl

theorem xtanhCoeff1_def (c a₀ b₁ : ℂ) :
    xtanhCoeff1 c a₀ b₁ = 3 * a₀ * b₁ ^ 2 * c := by
  rfl

theorem xtanhCoeff0_def (w c b₁ : ℂ) :
    xtanhCoeff0 w c b₁ = 2 * b₁ * w ^ 2 + b₁ ^ 3 * c - 2 * b₁ := by
  rfl

private noncomputable def xtanhDeriv (a₁ b₁ : ℂ) (z : ℂ) : ℂ :=
  a₁ * (1 / Complex.cosh z ^ 2) + b₁ * (-1 / Complex.sinh z ^ 2)

private lemma hasDerivAt_xtanhAnsatz {a₀ a₁ b₁ z : ℂ}
    (hc : Complex.cosh z ≠ 0) (hs : Complex.sinh z ≠ 0) :
    HasDerivAt (xtanhAnsatz a₀ a₁ b₁) (xtanhDeriv a₁ b₁ z) z := by
  have ht : HasDerivAt (fun w ↦ a₀ + a₁ * Complex.tanh w)
      (a₁ * (1 / Complex.cosh z ^ 2)) z :=
    ((hasDerivAt_tanhC hc).const_mul a₁).const_add a₀
  have hct : HasDerivAt (fun w ↦ b₁ * Complex.coth w) (b₁ * (-1 / Complex.sinh z ^ 2)) z :=
    (Complex.hasDerivAt_coth hs).const_mul b₁
  simpa only [xtanhAnsatz_def, xtanhDeriv] using ht.fun_add hct

private lemma hasDerivAt_inv_cosh_sq {z : ℂ} (hc : Complex.cosh z ≠ 0) :
    HasDerivAt (fun w ↦ 1 / Complex.cosh w ^ 2)
      (2 * Complex.tanh z * (Complex.tanh z ^ 2 - 1)) z := by
  have hpow : HasDerivAt (fun w ↦ Complex.cosh w ^ 2)
      (2 * Complex.cosh z ^ (2 - 1) * Complex.sinh z) z :=
    (Complex.hasDerivAt_cosh z).pow 2
  have hc2 : Complex.cosh z ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hinv : HasDerivAt (fun w ↦ (Complex.cosh w ^ 2)⁻¹)
      (-(2 * Complex.cosh z ^ (2 - 1) * Complex.sinh z) / (Complex.cosh z ^ 2) ^ 2) z :=
    hpow.inv hc2
  have hsub : Complex.tanh z ^ 2 - 1 = -(1 / Complex.cosh z ^ 2) := by
    linear_combination -(one_sub_tanh_sqC hc)
  convert hinv using 1
  · ext w; simp [one_div]
  · rw [hsub, Complex.tanh_eq_sinh_div_cosh]
    field_simp [hc]
    ring

private lemma hasDerivAt_neg_inv_sinh_sq {z : ℂ} (hs : Complex.sinh z ≠ 0) :
    HasDerivAt (fun w ↦ -1 / Complex.sinh w ^ 2)
      (2 * Complex.coth z * (Complex.coth z ^ 2 - 1)) z := by
  have hpow : HasDerivAt (fun w ↦ Complex.sinh w ^ 2)
      (2 * Complex.sinh z ^ (2 - 1) * Complex.cosh z) z :=
    (Complex.hasDerivAt_sinh z).pow 2
  have hs2 : Complex.sinh z ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hinv : HasDerivAt (fun w ↦ (Complex.sinh w ^ 2)⁻¹)
      (-(2 * Complex.sinh z ^ (2 - 1) * Complex.cosh z) / (Complex.sinh z ^ 2) ^ 2) z :=
    hpow.inv hs2
  have hcoth : Complex.coth z ^ 2 - 1 = 1 / Complex.sinh z ^ 2 := by
    linear_combination -(one_sub_coth_sqC hs)
  convert hinv.fun_neg using 1
  · ext w; ring
  · rw [hcoth, Complex.coth_def]
    field_simp [hs]
    ring

private lemma hasDerivAt_xtanhDeriv {a₁ b₁ z : ℂ}
    (hc : Complex.cosh z ≠ 0) (hs : Complex.sinh z ≠ 0) :
    HasDerivAt (xtanhDeriv a₁ b₁)
      (2 * a₁ * (Complex.tanh z ^ 3 - Complex.tanh z) +
        2 * b₁ * (Complex.coth z ^ 3 - Complex.coth z)) z := by
  have h1 := (hasDerivAt_inv_cosh_sq hc).const_mul a₁
  have h2 := (hasDerivAt_neg_inv_sinh_sq hs).const_mul b₁
  have hfun : xtanhDeriv a₁ b₁ = fun w ↦
      a₁ * (1 / Complex.cosh w ^ 2) + b₁ * (-1 / Complex.sinh w ^ 2) := rfl
  rw [hfun]
  convert h1.fun_add h2 using 1
  ring

private lemma differentiable_xtanh_nhds {a₀ a₁ b₁ ξ : ℂ}
    (hc : Complex.cosh ξ ≠ 0) (hs : Complex.sinh ξ ≠ 0) :
    (∀ᶠ z in 𝓝 ξ, DifferentiableAt ℂ (xtanhAnsatz a₀ a₁ b₁) z) ∧
      DifferentiableAt ℂ (deriv (xtanhAnsatz a₀ a₁ b₁)) ξ := by
  let S : Set ℂ := {z : ℂ | Complex.cosh z ≠ 0 ∧ Complex.sinh z ≠ 0}
  have hS_open : IsOpen S :=
    (isOpen_ne.preimage Complex.continuous_cosh).inter
      (isOpen_ne.preimage Complex.continuous_sinh)
  have hS_nhds : S ∈ 𝓝 ξ := hS_open.mem_nhds ⟨hc, hs⟩
  have hev_deriv : deriv (xtanhAnsatz a₀ a₁ b₁) =ᶠ[𝓝 ξ] xtanhDeriv a₁ b₁ := by
    filter_upwards [hS_nhds] with z hz
    exact (hasDerivAt_xtanhAnsatz hz.1 hz.2).deriv
  refine ⟨?_, ?_⟩
  · filter_upwards [hS_nhds] with z hz
    exact (hasDerivAt_xtanhAnsatz hz.1 hz.2).differentiableAt
  · exact ((hasDerivAt_xtanhDeriv hc hs).differentiableAt).congr_of_eventuallyEq hev_deriv

private lemma second_deriv_xtanhAnsatz {a₀ a₁ b₁ ξ : ℂ}
    (hc : Complex.cosh ξ ≠ 0) (hs : Complex.sinh ξ ≠ 0) :
    deriv (deriv (xtanhAnsatz a₀ a₁ b₁)) ξ =
      2 * a₁ * (Complex.tanh ξ ^ 3 - Complex.tanh ξ) +
        2 * b₁ * (Complex.coth ξ ^ 3 - Complex.coth ξ) := by
  let S : Set ℂ := {z : ℂ | Complex.cosh z ≠ 0 ∧ Complex.sinh z ≠ 0}
  have hS_open : IsOpen S :=
    (isOpen_ne.preimage Complex.continuous_cosh).inter
      (isOpen_ne.preimage Complex.continuous_sinh)
  have hS_nhds : S ∈ 𝓝 ξ := hS_open.mem_nhds ⟨hc, hs⟩
  have hev_deriv : deriv (xtanhAnsatz a₀ a₁ b₁) =ᶠ[𝓝 ξ] xtanhDeriv a₁ b₁ := by
    filter_upwards [hS_nhds] with z hz
    exact (hasDerivAt_xtanhAnsatz hz.1 hz.2).deriv
  rw [hev_deriv.deriv_eq, (hasDerivAt_xtanhDeriv hc hs).deriv]

/-- Master polynomial identity for the extended tanh ansatz in the $\Phi^{4}$ ODE `(8)`:
clearing the denominator $Z^{3}$ reproduces Equations `(10.1)`–`(10.7)` exactly. -/
theorem xtanh_ode_residual_eq_poly (w m c a₀ a₁ b₁ ξ : ℂ)
    (hc : Complex.cosh ξ ≠ 0) (hs : Complex.sinh ξ ≠ 0) :
    Complex.tanh ξ ^ 3 * phi4ODEResidualC w m c (xtanhAnsatz a₀ a₁ b₁) ξ =
      xtanhCoeff6 w c a₁ * Complex.tanh ξ ^ 6 +
        xtanhCoeff5 c a₀ a₁ * Complex.tanh ξ ^ 5 +
        xtanhCoeff4 w m c a₀ a₁ b₁ * Complex.tanh ξ ^ 4 +
        xtanhCoeff3 m c a₀ a₁ b₁ * Complex.tanh ξ ^ 3 +
        xtanhCoeff2 w m c a₀ a₁ b₁ * Complex.tanh ξ ^ 2 +
        xtanhCoeff1 c a₀ b₁ * Complex.tanh ξ +
        xtanhCoeff0 w c b₁ := by
  have hZ : Complex.tanh ξ ≠ 0 := tanh_ne_zero_of_ne hc hs
  rw [phi4ODEResidualC_def, second_deriv_xtanhAnsatz hc hs, xtanhAnsatz_apply,
    coth_eq_inv_tanhC, xtanhCoeff6_def, xtanhCoeff5_def, xtanhCoeff4_def, xtanhCoeff3_def,
    xtanhCoeff2_def, xtanhCoeff1_def, xtanhCoeff0_def]
  field_simp [hZ]
  ring

/-- Vanishing of the seven algebraic coefficients `(10.1)`–`(10.7)` implies that
`xtanhAnsatz a₀ a₁ b₁` solves the complex $\Phi^{4}$ ODE `(8)` away from `cosh ξ = 0` and
`sinh ξ = 0`. -/
theorem xtanh_solves_ode_of_coeffs_zero {w m c a₀ a₁ b₁ ξ : ℂ}
    (h6 : xtanhCoeff6 w c a₁ = 0) (h5 : xtanhCoeff5 c a₀ a₁ = 0)
    (h4 : xtanhCoeff4 w m c a₀ a₁ b₁ = 0) (h3 : xtanhCoeff3 m c a₀ a₁ b₁ = 0)
    (h2 : xtanhCoeff2 w m c a₀ a₁ b₁ = 0) (h1 : xtanhCoeff1 c a₀ b₁ = 0)
    (h0 : xtanhCoeff0 w c b₁ = 0) (hc : Complex.cosh ξ ≠ 0) (hs : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC w m c (xtanhAnsatz a₀ a₁ b₁) ξ = 0 := by
  have hpoly := xtanh_ode_residual_eq_poly w m c a₀ a₁ b₁ ξ hc hs
  rw [h6, h5, h4, h3, h2, h1, h0] at hpoly
  simp only [zero_mul, add_zero] at hpoly
  exact (mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 3 (tanh_ne_zero_of_ne hc hs))

/-- When `b₁ = 0`, `xtanhAnsatz a₀ a₁ 0` has no `coth` term, so vanishing of coefficients
`(10.1)`–`(10.4)` gives an ODE solution everywhere `Complex.cosh ξ ≠ 0` (including `ξ = 0`). -/
theorem xtanh_b1_zero_solves_ode_of_coeffs_zero {w m c a₀ a₁ ξ : ℂ}
    (h6 : xtanhCoeff6 w c a₁ = 0) (h5 : xtanhCoeff5 c a₀ a₁ = 0)
    (h4 : xtanhCoeff4 w m c a₀ a₁ 0 = 0) (h3 : xtanhCoeff3 m c a₀ a₁ 0 = 0)
    (hc : Complex.cosh ξ ≠ 0) :
    phi4ODEResidualC w m c (xtanhAnsatz a₀ a₁ 0) ξ = 0 := by
  let S : Set ℂ := {z : ℂ | Complex.cosh z ≠ 0}
  have hS_nhds : S ∈ 𝓝 ξ := (isOpen_ne.preimage Complex.continuous_cosh).mem_nhds hc
  have hderiv1 : ∀ z ∈ S,
      HasDerivAt (xtanhAnsatz a₀ a₁ 0) (a₁ * (1 / Complex.cosh z ^ 2)) z := by
    intro z hz
    have hfun : xtanhAnsatz a₀ a₁ 0 = fun u ↦ a₀ + a₁ * Complex.tanh u := by
      ext u; simp [xtanhAnsatz]
    rw [hfun]
    exact ((hasDerivAt_tanhC hz).const_mul a₁).const_add a₀
  have hev : deriv (xtanhAnsatz a₀ a₁ 0) =ᶠ[𝓝 ξ] fun z ↦ a₁ * (1 / Complex.cosh z ^ 2) := by
    filter_upwards [hS_nhds] with z hz
    exact (hderiv1 z hz).deriv
  have hderiv2 : deriv (deriv (xtanhAnsatz a₀ a₁ 0)) ξ =
      2 * a₁ * (Complex.tanh ξ ^ 3 - Complex.tanh ξ) := by
    rw [hev.deriv_eq, ((hasDerivAt_inv_cosh_sq hc).const_mul a₁).deriv]
    ring
  have hpoly : phi4ODEResidualC w m c (xtanhAnsatz a₀ a₁ 0) ξ =
      xtanhCoeff6 w c a₁ * Complex.tanh ξ ^ 3 +
        xtanhCoeff5 c a₀ a₁ * Complex.tanh ξ ^ 2 +
        xtanhCoeff4 w m c a₀ a₁ 0 * Complex.tanh ξ +
        xtanhCoeff3 m c a₀ a₁ 0 := by
    rw [phi4ODEResidualC_def, hderiv2, xtanhAnsatz_apply, xtanhCoeff6_def, xtanhCoeff5_def,
      xtanhCoeff4_def, xtanhCoeff3_def]
    ring
  rw [hpoly, h6, h5, h4, h3]
  simp

private lemma cosh_ofReal_ne_zero (r : ℝ) : Complex.cosh (r : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_cosh]
  exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos r).ne'

private lemma sinh_ofReal_ne_zero {r : ℝ} (hr : r ≠ 0) : Complex.sinh (r : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_sinh]
  exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hr)

private theorem xtanh_solves_pde_of_coeffs_zero {w : ℝ} {m c a₀ a₁ b₁ : ℂ} {p : ℝ × ℝ}
    (h6 : xtanhCoeff6 (w : ℂ) c a₁ = 0) (h5 : xtanhCoeff5 c a₀ a₁ = 0)
    (h4 : xtanhCoeff4 (w : ℂ) m c a₀ a₁ b₁ = 0) (h3 : xtanhCoeff3 m c a₀ a₁ b₁ = 0)
    (h2 : xtanhCoeff2 (w : ℂ) m c a₀ a₁ b₁ = 0) (h1 : xtanhCoeff1 c a₀ b₁ = 0)
    (h0 : xtanhCoeff0 (w : ℂ) c b₁ = 0) (hp : p.1 - w * p.2 ≠ 0) :
    phi4Residual1DC m c (travelingWaveC w (xtanhAnsatz a₀ a₁ b₁)) p = 0 := by
  have hc : Complex.cosh ((p.1 - w * p.2 : ℝ) : ℂ) ≠ 0 := cosh_ofReal_ne_zero _
  have hs : Complex.sinh ((p.1 - w * p.2 : ℝ) : ℂ) ≠ 0 := sinh_ofReal_ne_zero hp
  have hdiff := differentiable_xtanh_nhds (a₀ := a₀) (a₁ := a₁) (b₁ := b₁) hc hs
  rw [phi4Residual1DC_travelingWaveC hdiff.1 hdiff.2]
  exact xtanh_solves_ode_of_coeffs_zero h6 h5 h4 h3 h2 h1 h0 hc hs

private theorem xtanh_b1_zero_solves_pde_of_coeffs_zero {w : ℝ} {m c a₀ a₁ : ℂ} (p : ℝ × ℝ)
    (h6 : xtanhCoeff6 (w : ℂ) c a₁ = 0) (h5 : xtanhCoeff5 c a₀ a₁ = 0)
    (h4 : xtanhCoeff4 (w : ℂ) m c a₀ a₁ 0 = 0) (h3 : xtanhCoeff3 m c a₀ a₁ 0 = 0) :
    phi4Residual1DC m c (travelingWaveC w (xtanhAnsatz a₀ a₁ 0)) p = 0 := by
  have hc : Complex.cosh ((p.1 - w * p.2 : ℝ) : ℂ) ≠ 0 := cosh_ofReal_ne_zero _
  let S : Set ℂ := {z : ℂ | Complex.cosh z ≠ 0}
  have hS_nhds : S ∈ 𝓝 (((p.1 - w * p.2 : ℝ) : ℂ)) :=
    (isOpen_ne.preimage Complex.continuous_cosh).mem_nhds hc
  have hfun : xtanhAnsatz a₀ a₁ 0 = fun u ↦ a₀ + a₁ * Complex.tanh u := by
    ext u; simp [xtanhAnsatz]
  have hderiv : ∀ z ∈ S,
      HasDerivAt (xtanhAnsatz a₀ a₁ 0) (a₁ * (1 / Complex.cosh z ^ 2)) z := by
    intro z hz
    rw [hfun]
    exact ((hasDerivAt_tanhC hz).const_mul a₁).const_add a₀
  have hnhds : ∀ᶠ z in 𝓝 (((p.1 - w * p.2 : ℝ) : ℂ)),
      DifferentiableAt ℂ (xtanhAnsatz a₀ a₁ 0) z := by
    filter_upwards [hS_nhds] with z hz
    exact (hderiv z hz).differentiableAt
  have hev : deriv (xtanhAnsatz a₀ a₁ 0) =ᶠ[𝓝 (((p.1 - w * p.2 : ℝ) : ℂ))]
      fun z ↦ a₁ * (1 / Complex.cosh z ^ 2) := by
    filter_upwards [hS_nhds] with z hz
    exact (hderiv z hz).deriv
  have hU' : DifferentiableAt ℂ (deriv (xtanhAnsatz a₀ a₁ 0)) (((p.1 - w * p.2 : ℝ) : ℂ)) :=
    (((hasDerivAt_inv_cosh_sq hc).const_mul a₁).differentiableAt).congr_of_eventuallyEq hev
  rw [phi4Residual1DC_travelingWaveC hnhds hU']
  exact xtanh_b1_zero_solves_ode_of_coeffs_zero h6 h5 h4 h3 hc

/-! ### Complete Algebraic Classification of Equations `(10.1)`–`(10.7)` -/

private lemma coeffs_zero_of_b1_zero {w m c a₁ : ℂ}
    (hw : w ^ 2 = (m ^ 2 + 2) / 2) (ha : a₁ ^ 2 * c = -m ^ 2) :
    xtanhCoeff6 w c a₁ = 0 ∧ xtanhCoeff5 c 0 a₁ = 0 ∧
      xtanhCoeff4 w m c 0 a₁ 0 = 0 ∧ xtanhCoeff3 m c 0 a₁ 0 = 0 ∧
      xtanhCoeff2 w m c 0 a₁ 0 = 0 ∧ xtanhCoeff1 c 0 0 = 0 ∧
      xtanhCoeff0 w c 0 = 0 := by
  rw [xtanhCoeff6_def, xtanhCoeff5_def, xtanhCoeff4_def, xtanhCoeff3_def,
    xtanhCoeff2_def, xtanhCoeff1_def, xtanhCoeff0_def]
  refine ⟨?_, by ring, ?_, by ring, by ring, by ring, by ring⟩
  · linear_combination 2 * a₁ * hw + a₁ * ha
  · linear_combination -2 * a₁ * hw

private lemma coeffs_zero_of_a1_zero {w m c b₁ : ℂ}
    (hw : w ^ 2 = (m ^ 2 + 2) / 2) (hb : b₁ ^ 2 * c = -m ^ 2) :
    xtanhCoeff6 w c 0 = 0 ∧ xtanhCoeff5 c 0 0 = 0 ∧
      xtanhCoeff4 w m c 0 0 b₁ = 0 ∧ xtanhCoeff3 m c 0 0 b₁ = 0 ∧
      xtanhCoeff2 w m c 0 0 b₁ = 0 ∧ xtanhCoeff1 c 0 b₁ = 0 ∧
      xtanhCoeff0 w c b₁ = 0 := by
  rw [xtanhCoeff6_def, xtanhCoeff5_def, xtanhCoeff4_def, xtanhCoeff3_def,
    xtanhCoeff2_def, xtanhCoeff1_def, xtanhCoeff0_def]
  refine ⟨by ring, by ring, by ring, by ring, ?_, by ring, ?_⟩
  · linear_combination -2 * b₁ * hw
  · linear_combination 2 * b₁ * hw + b₁ * hb

private lemma coeffs_zero_of_neg {w m c a₁ : ℂ}
    (hw : w ^ 2 = (4 - m ^ 2) / 4) (ha : a₁ ^ 2 * c = m ^ 2 / 2) :
    xtanhCoeff6 w c a₁ = 0 ∧ xtanhCoeff5 c 0 a₁ = 0 ∧
      xtanhCoeff4 w m c 0 a₁ (-a₁) = 0 ∧ xtanhCoeff3 m c 0 a₁ (-a₁) = 0 ∧
      xtanhCoeff2 w m c 0 a₁ (-a₁) = 0 ∧ xtanhCoeff1 c 0 (-a₁) = 0 ∧
      xtanhCoeff0 w c (-a₁) = 0 := by
  rw [xtanhCoeff6_def, xtanhCoeff5_def, xtanhCoeff4_def, xtanhCoeff3_def,
    xtanhCoeff2_def, xtanhCoeff1_def, xtanhCoeff0_def]
  refine ⟨?_, by ring, ?_, by ring, ?_, by ring, ?_⟩
  · linear_combination 2 * a₁ * hw + a₁ * ha
  · linear_combination -2 * a₁ * hw - 3 * a₁ * ha
  · linear_combination 2 * a₁ * hw + 3 * a₁ * ha
  · linear_combination -2 * a₁ * hw - a₁ * ha

private lemma coeffs_zero_of_eq {w m c a₁ : ℂ}
    (hw : w ^ 2 = (m ^ 2 + 8) / 8) (ha : a₁ ^ 2 * c = -m ^ 2 / 4) :
    xtanhCoeff6 w c a₁ = 0 ∧ xtanhCoeff5 c 0 a₁ = 0 ∧
      xtanhCoeff4 w m c 0 a₁ a₁ = 0 ∧ xtanhCoeff3 m c 0 a₁ a₁ = 0 ∧
      xtanhCoeff2 w m c 0 a₁ a₁ = 0 ∧ xtanhCoeff1 c 0 a₁ = 0 ∧
      xtanhCoeff0 w c a₁ = 0 := by
  rw [xtanhCoeff6_def, xtanhCoeff5_def, xtanhCoeff4_def, xtanhCoeff3_def,
    xtanhCoeff2_def, xtanhCoeff1_def, xtanhCoeff0_def]
  refine ⟨?_, by ring, ?_, by ring, ?_, by ring, ?_⟩
  · linear_combination 2 * a₁ * hw + a₁ * ha
  · linear_combination -2 * a₁ * hw + 3 * a₁ * ha
  · linear_combination -2 * a₁ * hw + 3 * a₁ * ha
  · linear_combination 2 * a₁ * hw + a₁ * ha

/-- Complete classification of nontrivial solutions `(a₀, a₁, b₁, w)` of the extended tanh
algebraic system `(10.1)`–`(10.7)` for `c ≠ 0` and `a₁ ≠ 0 ∨ b₁ ≠ 0`. -/
theorem xtanh_algebraic_classification {w m c a₀ a₁ b₁ : ℂ}
    (hc : c ≠ 0) (hnontriv : a₁ ≠ 0 ∨ b₁ ≠ 0) :
    (xtanhCoeff6 w c a₁ = 0 ∧ xtanhCoeff5 c a₀ a₁ = 0 ∧
        xtanhCoeff4 w m c a₀ a₁ b₁ = 0 ∧ xtanhCoeff3 m c a₀ a₁ b₁ = 0 ∧
        xtanhCoeff2 w m c a₀ a₁ b₁ = 0 ∧ xtanhCoeff1 c a₀ b₁ = 0 ∧
        xtanhCoeff0 w c b₁ = 0) ↔
      a₀ = 0 ∧
        ((b₁ = 0 ∧ a₁ ≠ 0 ∧ w ^ 2 = (m ^ 2 + 2) / 2 ∧ a₁ ^ 2 * c = -m ^ 2) ∨
          (a₁ = 0 ∧ b₁ ≠ 0 ∧ w ^ 2 = (m ^ 2 + 2) / 2 ∧ b₁ ^ 2 * c = -m ^ 2) ∨
          (a₁ ≠ 0 ∧ b₁ = -a₁ ∧ w ^ 2 = (4 - m ^ 2) / 4 ∧ a₁ ^ 2 * c = m ^ 2 / 2) ∨
          (a₁ ≠ 0 ∧ b₁ = a₁ ∧ w ^ 2 = (m ^ 2 + 8) / 8 ∧ a₁ ^ 2 * c = -m ^ 2 / 4)) := by
  constructor
  · rintro ⟨h6, h5, h4, -, h2, h1, h0⟩
    have ha0 : a₀ = 0 := by
      rcases hnontriv with ha1 | hb1
      · have hprod : 3 * a₀ * a₁ ^ 2 * c = 0 := by simpa [xtanhCoeff5_def] using h5
        rcases mul_eq_zero.mp hprod with hprod1 | hc0
        · rcases mul_eq_zero.mp hprod1 with hprod2 | ha1sq
          · exact (mul_eq_zero.mp hprod2).resolve_left (by norm_num)
          · exact False.elim (ha1 (eq_zero_of_pow_eq_zero ha1sq))
        · exact False.elim (hc hc0)
      · have hprod : 3 * a₀ * b₁ ^ 2 * c = 0 := by simpa [xtanhCoeff1_def] using h1
        rcases mul_eq_zero.mp hprod with hprod1 | hc0
        · rcases mul_eq_zero.mp hprod1 with hprod2 | hb1sq
          · exact (mul_eq_zero.mp hprod2).resolve_left (by norm_num)
          · exact False.elim (hb1 (eq_zero_of_pow_eq_zero hb1sq))
        · exact False.elim (hc hc0)
    refine ⟨ha0, ?_⟩
    subst ha0
    by_cases ha1 : a₁ = 0
    · by_cases hb1 : b₁ = 0
      · exact False.elim (hnontriv.elim (fun h ↦ h ha1) (fun h ↦ h hb1))
      · right; left
        have h0' : b₁ * (2 * w ^ 2 + b₁ ^ 2 * c - 2) = 0 := by
          rw [xtanhCoeff0_def] at h0; linear_combination h0
        have h2' : b₁ * (2 + m ^ 2 - 2 * w ^ 2) = 0 := by
          rw [xtanhCoeff2_def, ha1] at h2; linear_combination h2
        have eq0 := (mul_eq_zero.mp h0').resolve_left hb1
        have eq2 := (mul_eq_zero.mp h2').resolve_left hb1
        refine ⟨ha1, hb1, ?_, ?_⟩
        · linear_combination -eq2 / 2
        · linear_combination eq0 + eq2
    · by_cases hb1 : b₁ = 0
      · left
        have h6' : a₁ * (2 * w ^ 2 + a₁ ^ 2 * c - 2) = 0 := by
          rw [xtanhCoeff6_def] at h6; linear_combination h6
        have h4' : a₁ * (2 + m ^ 2 - 2 * w ^ 2) = 0 := by
          rw [xtanhCoeff4_def, hb1] at h4; linear_combination h4
        have eq6 := (mul_eq_zero.mp h6').resolve_left ha1
        have eq4 := (mul_eq_zero.mp h4').resolve_left ha1
        refine ⟨hb1, ha1, ?_, ?_⟩
        · linear_combination -eq4 / 2
        · linear_combination eq6 + eq4
      · have h6' : a₁ * (2 * w ^ 2 + a₁ ^ 2 * c - 2) = 0 := by
          rw [xtanhCoeff6_def] at h6; linear_combination h6
        have h0' : b₁ * (2 * w ^ 2 + b₁ ^ 2 * c - 2) = 0 := by
          rw [xtanhCoeff0_def] at h0; linear_combination h0
        have h4' : a₁ * (2 + 3 * a₁ * b₁ * c + m ^ 2 - 2 * w ^ 2) = 0 := by
          rw [xtanhCoeff4_def] at h4; linear_combination h4
        have eq6 := (mul_eq_zero.mp h6').resolve_left ha1
        have eq0 := (mul_eq_zero.mp h0').resolve_left hb1
        have eq4 := (mul_eq_zero.mp h4').resolve_left ha1
        have hsq : (a₁ - b₁) * (a₁ + b₁) * c = 0 := by
          linear_combination eq6 - eq0
        have hdiff : a₁ - b₁ = 0 ∨ a₁ + b₁ = 0 :=
          mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hc)
        rcases hdiff with heq | hneg
        · right; right; right
          have hba : b₁ = a₁ := by linear_combination -heq
          refine ⟨ha1, hba, ?_, ?_⟩
          · rw [hba] at eq4; linear_combination (3 * eq6 - eq4) / 8
          · rw [hba] at eq4; linear_combination (eq6 + eq4) / 4
        · right; right; left
          have hba : b₁ = -a₁ := by linear_combination hneg
          refine ⟨ha1, hba, ?_, ?_⟩
          · rw [hba] at eq4; linear_combination (3 * eq6 + eq4) / 4
          · rw [hba] at eq4; linear_combination -(eq6 + eq4) / 2
  · rintro ⟨ha0, hcases⟩
    subst ha0
    rcases hcases with ⟨hb1, _, hw, ha⟩ | ⟨ha1, _, hw, hb⟩ | ⟨_, hba, hw, ha⟩ | ⟨_, hba, hw, ha⟩
    · subst hb1; exact coeffs_zero_of_b1_zero hw ha
    · subst ha1; exact coeffs_zero_of_a1_zero hw hb
    · subst hba; exact coeffs_zero_of_neg hw ha
    · subst hba; exact coeffs_zero_of_eq hw ha

/-! ### Table 1 Solutions, Figure 1 Check, and Errata on Rows 3 and 10 -/

private lemma ofReal_sqrt_sq {r : ℝ} (hr : 0 ≤ r) : ((Real.sqrt r : ℂ)) ^ 2 = (r : ℂ) := by
  exact_mod_cast Real.sq_sqrt hr

private lemma ofReal_sqrt_ne_zero {r : ℝ} (hr : 0 < r) : (Real.sqrt r : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'

/-- Table 1, Row 1 (`b₁ = 0`, 4-parameter family indexed by `s₁, s₂ ∈ {±1}`):
$\phi(x,t) = s_1 \frac{im}{\sqrt{c}} \tanh\bigl(x - s_2 \sqrt{\frac{m^2+2}{2}}\, t\bigr)$.
Note: Table 1's parameter column prints a 3-tuple omitting `b₁ = 0`. -/
noncomputable def table1Row1Sol (m c s₁ s₂ : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (s₂ * Real.sqrt ((m ^ 2 + 2) / 2))
    (xtanhAnsatz 0 ((s₁ : ℂ) * Complex.I * (m : ℂ) / (Real.sqrt c : ℂ)) 0)

theorem table1Row1Sol_def (m c s₁ s₂ : ℝ) :
    table1Row1Sol m c s₁ s₂ =
      travelingWaveC (s₂ * Real.sqrt ((m ^ 2 + 2) / 2))
        (xtanhAnsatz 0 ((s₁ : ℂ) * Complex.I * (m : ℂ) / (Real.sqrt c : ℂ)) 0) := by
  rfl

private lemma row1_params {m c s₁ s₂ : ℝ} (hc : 0 < c)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ((s₂ * Real.sqrt ((m ^ 2 + 2) / 2) : ℝ) : ℂ) ^ 2 = ((m : ℂ) ^ 2 + 2) / 2 ∧
      ((s₁ : ℂ) * Complex.I * (m : ℂ) / (Real.sqrt c : ℂ)) ^ 2 * (c : ℂ) = -(m : ℂ) ^ 2 := by
  have hrc : (Real.sqrt c : ℂ) ≠ 0 := ofReal_sqrt_ne_zero hc
  have hrc2 : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := ofReal_sqrt_sq hc.le
  have hrw2 : (Real.sqrt ((m ^ 2 + 2) / 2) : ℂ) ^ 2 = (((m ^ 2 + 2) / 2 : ℝ) : ℂ) :=
    ofReal_sqrt_sq (by positivity)
  have hs1c : (s₁ : ℂ) ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs2c : (s₂ : ℂ) ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  constructor
  · push_cast
    rw [mul_pow, hrw2, hs2c]
    push_cast
    ring
  · field_simp [hrc]
    rw [hrc2, hs1c, Complex.I_sq]
    ring

/-- All four sign choices `s₁, s₂ ∈ {±1}` of Table 1 Row 1 solve the complex $\Phi^{4}$ ODE `(8)`
away from `Complex.cosh ξ = 0`. -/
theorem table1Row1Sol_solves_ode {m c s₁ s₂ : ℝ} (hc : 0 < c)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {ξ : ℂ} (hcosh : Complex.cosh ξ ≠ 0) :
    phi4ODEResidualC ((s₂ * Real.sqrt ((m ^ 2 + 2) / 2) : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 ((s₁ : ℂ) * Complex.I * (m : ℂ) / (Real.sqrt c : ℂ)) 0) ξ = 0 := by
  obtain ⟨hw, ha⟩ := row1_params hc hs₁ hs₂
  obtain ⟨h6, h5, h4, h3, -⟩ := coeffs_zero_of_b1_zero hw ha
  exact xtanh_b1_zero_solves_ode_of_coeffs_zero h6 h5 h4 h3 hcosh

/-- All four sign choices `s₁, s₂ ∈ {±1}` of Table 1 Row 1 solve the $(1+1)$-dimensional complex
$\Phi^{4}$ PDE `(6.5)` everywhere on `ℝ × ℝ`. -/
theorem table1Row1Sol_solves_pde {m c s₁ s₂ : ℝ} (hc : 0 < c)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (p : ℝ × ℝ) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (table1Row1Sol m c s₁ s₂) p = 0 := by
  obtain ⟨hw, ha⟩ := row1_params hc hs₁ hs₂
  obtain ⟨h6, h5, h4, h3, -⟩ := coeffs_zero_of_b1_zero hw ha
  rw [table1Row1Sol_def]
  exact xtanh_b1_zero_solves_pde_of_coeffs_zero p h6 h5 h4 h3

/-- Table 1, Row 2 (`a₁ = 0`, 4-parameter family indexed by `s₁, s₂ ∈ {±1}`):
$\phi(x,t) = s_1 \frac{im}{\sqrt{c}} \coth\bigl(x - s_2 \sqrt{\frac{m^2+2}{2}}\, t\bigr)$.
Note: the tuple column displays only `w = +√((m²+2)/2)` (`s₂ = 1`), whereas the solution column
displays both signs `x ± √((m²+2)/2) t`. -/
noncomputable def table1Row2Sol (m c s₁ s₂ : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (s₂ * Real.sqrt ((m ^ 2 + 2) / 2))
    (xtanhAnsatz 0 0 ((s₁ : ℂ) * Complex.I * (m : ℂ) / (Real.sqrt c : ℂ)))

theorem table1Row2Sol_def (m c s₁ s₂ : ℝ) :
    table1Row2Sol m c s₁ s₂ =
      travelingWaveC (s₂ * Real.sqrt ((m ^ 2 + 2) / 2))
        (xtanhAnsatz 0 0 ((s₁ : ℂ) * Complex.I * (m : ℂ) / (Real.sqrt c : ℂ))) := by
  rfl

/-- All four sign choices `s₁, s₂ ∈ {±1}` of Table 1 Row 2 solve the complex $\Phi^{4}$ ODE `(8)`
away from `Complex.cosh ξ = 0` and `Complex.sinh ξ = 0`. -/
theorem table1Row2Sol_solves_ode {m c s₁ s₂ : ℝ} (hc : 0 < c)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((s₂ * Real.sqrt ((m ^ 2 + 2) / 2) : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 0 ((s₁ : ℂ) * Complex.I * (m : ℂ) / (Real.sqrt c : ℂ))) ξ = 0 := by
  obtain ⟨hw, hb⟩ := row1_params hc hs₁ hs₂
  obtain ⟨h6, h5, h4, h3, h2, h1, h0⟩ := coeffs_zero_of_a1_zero hw hb
  exact xtanh_solves_ode_of_coeffs_zero h6 h5 h4 h3 h2 h1 h0 hcosh hsinh

/-- All four sign choices `s₁, s₂ ∈ {±1}` of Table 1 Row 2 solve the $(1+1)$-dimensional complex
$\Phi^{4}$ PDE `(6.5)` away from the pole locus `x - w t = 0`. -/
theorem table1Row2Sol_solves_pde {m c s₁ s₂ : ℝ} (hc : 0 < c)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {p : ℝ × ℝ}
    (hp : p.1 - s₂ * Real.sqrt ((m ^ 2 + 2) / 2) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (table1Row2Sol m c s₁ s₂) p = 0 := by
  obtain ⟨hw, hb⟩ := row1_params hc hs₁ hs₂
  obtain ⟨h6, h5, h4, h3, h2, h1, h0⟩ := coeffs_zero_of_a1_zero hw hb
  rw [table1Row2Sol_def]
  exact xtanh_solves_pde_of_coeffs_zero h6 h5 h4 h3 h2 h1 h0 hp

/-- Literal printed solution in Table 1, Row 3 (erroneous `+` sign on the `tanh` term):
$\frac{m}{\sqrt{2c}} \tanh\bigl(x + \frac{\sqrt{4-m^2}}{2}t\bigr)
  + \frac{m}{\sqrt{2c}} \coth\bigl(x + \frac{\sqrt{4-m^2}}{2}t\bigr)$. -/
noncomputable def table1Row3PrintedSol (m c : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (-Real.sqrt (4 - m ^ 2) / 2)
    (xtanhAnsatz 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)))

/-- Repaired Table 1, Row 3 solution matching the Row 3 tuple
`(0, -m / √(2c), m / √(2c), -√(4-m²)/2)`. -/
noncomputable def table1Row3RepairedSol (m c : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (-Real.sqrt (4 - m ^ 2) / 2)
    (xtanhAnsatz 0 (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)))

theorem table1Row3PrintedSol_def (m c : ℝ) :
    table1Row3PrintedSol m c =
      travelingWaveC (-Real.sqrt (4 - m ^ 2) / 2)
        (xtanhAnsatz 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))
          ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))) := by
  rfl

theorem table1Row3RepairedSol_def (m c : ℝ) :
    table1Row3RepairedSol m c =
      travelingWaveC (-Real.sqrt (4 - m ^ 2) / 2)
        (xtanhAnsatz 0 (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ))
          ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))) := by
  rfl

private lemma table1Row3Printed_residual_at_one {m c : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4) :
    Complex.tanh 1 ^ 3 * phi4ODEResidualC ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ)
        (m : ℂ) (c : ℂ)
        (xtanhAnsatz 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))
          ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))) 1 =
      3 * (m : ℂ) ^ 2 * ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) *
        Complex.tanh 1 ^ 2 * (Complex.tanh 1 ^ 2 + 1) := by
  have hc2 : 0 < 2 * c := by linarith
  have hrc : (Real.sqrt (2 * c) : ℂ) ≠ 0 := ofReal_sqrt_ne_zero hc2
  have hrc2 : (Real.sqrt (2 * c) : ℂ) ^ 2 = (2 * c : ℂ) := by
    simpa [Complex.ofReal_mul] using ofReal_sqrt_sq hc2.le
  have hrw2 : (Real.sqrt (4 - m ^ 2) : ℂ) ^ 2 = ((4 - m ^ 2 : ℝ) : ℂ) :=
    ofReal_sqrt_sq (sub_nonneg.mpr hm4)
  have h6 : xtanhCoeff6 ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) (c : ℂ)
      ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) = 0 := by
    rw [xtanhCoeff6_def]
    have hfac : 2 * ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) *
          ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) ^ 2 +
        ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ^ 3 * (c : ℂ) -
        2 * ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) =
        ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) *
          (2 * ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) ^ 2 +
            ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ^ 2 * (c : ℂ) - 2) := by ring
    rw [hfac]
    have hinner : 2 * ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) ^ 2 +
        ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ^ 2 * (c : ℂ) - 2 = 0 := by
      push_cast; field_simp [hrc]; rw [hrw2, hrc2]; push_cast; ring
    rw [hinner, mul_zero]
  have h0 : xtanhCoeff0 ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) (c : ℂ)
      ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) = 0 := by
    simpa [xtanhCoeff0_def, xtanhCoeff6_def] using h6
  have h4 : xtanhCoeff4 ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) (m : ℂ) (c : ℂ) 0
      ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) =
      3 * (m : ℂ) ^ 2 * ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) := by
    rw [xtanhCoeff4_def]
    have hinner : 2 + 3 * ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ^ 2 * (c : ℂ) + (m : ℂ) ^ 2 -
        2 * ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) ^ 2 = 3 * (m : ℂ) ^ 2 := by
      push_cast; field_simp [hrc]; rw [hrw2, hrc2]; push_cast; ring
    linear_combination ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) * hinner
  have h2 : xtanhCoeff2 ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) (m : ℂ) (c : ℂ) 0
      ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) =
      3 * (m : ℂ) ^ 2 * ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) := by
    simpa [xtanhCoeff2_def, xtanhCoeff4_def, mul_comm, mul_left_comm, mul_assoc] using h4
  have hpoly := xtanh_ode_residual_eq_poly ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ)
    (m : ℂ) (c : ℂ) 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))
    ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) 1
    (by simpa using cosh_ofReal_ne_zero 1) (by simpa using sinh_ofReal_ne_zero one_ne_zero)
  rw [h6, h4, h2, h0] at hpoly
  simp only [xtanhCoeff5_def, xtanhCoeff3_def, xtanhCoeff1_def, mul_zero, zero_mul, add_zero,
    zero_add] at hpoly
  rw [hpoly]
  ring

private lemma tanh_one_sq_add_one_ne_zero : Complex.tanh (1 : ℂ) ^ 2 + 1 ≠ 0 := by
  have hreal : Complex.tanh (1 : ℂ) = (Real.tanh 1 : ℂ) :=
    (Complex.ofReal_tanh 1).symm
  rw [hreal]
  exact_mod_cast (by positivity : Real.tanh 1 ^ 2 + 1 ≠ 0)

/-- Counterexample (ODE `(8)`): for every `m ≠ 0`, `c > 0`, `m² ≤ 4`, the literal printed Table 1
Row 3 profile fails the $\Phi^{4}$ ODE at `ξ = 1`. -/
theorem table1Row3PrintedSol_counterexample_ode {m c : ℝ} (hm : m ≠ 0) (hc : 0 < c)
    (hm4 : m ^ 2 ≤ 4) :
    phi4ODEResidualC ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))
        ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))) 1 ≠ 0 := by
  intro hzero
  have hprod := table1Row3Printed_residual_at_one hc hm4
  rw [hzero, mul_zero] at hprod
  have hZ : Complex.tanh (1 : ℂ) ≠ 0 :=
    tanh_ne_zero_of_ne (by simpa using cosh_ofReal_ne_zero 1)
      (by simpa using sinh_ofReal_ne_zero one_ne_zero)
  have hrc : (Real.sqrt (2 * c) : ℂ) ≠ 0 := ofReal_sqrt_ne_zero (by linarith)
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hne : 3 * (m : ℂ) ^ 2 * ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) *
      Complex.tanh 1 ^ 2 * (Complex.tanh 1 ^ 2 + 1) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hmC)) (div_ne_zero hmC hrc))
        (pow_ne_zero 2 hZ))
      tanh_one_sq_add_one_ne_zero
  exact hne hprod.symm

/-- Counterexample (PDE `(6.5)`): the literal printed Table 1 Row 3 solution fails the
$(1+1)$-dimensional $\Phi^{4}$ PDE at `m = 1, c = 1, x = 1, t = 0`. -/
theorem table1Row3PrintedSol_counterexample_pde :
    phi4Residual1DC (1 : ℂ) (1 : ℂ) (table1Row3PrintedSol 1 1) (1, 0) ≠ 0 := by
  have hc : Complex.cosh ((((1 : ℝ) - (-Real.sqrt (4 - (1 : ℝ) ^ 2) / 2) * (0 : ℝ) : ℝ) : ℂ)) ≠
      0 := cosh_ofReal_ne_zero _
  have hs : Complex.sinh ((((1 : ℝ) - (-Real.sqrt (4 - (1 : ℝ) ^ 2) / 2) * (0 : ℝ) : ℝ) : ℂ)) ≠
      0 := sinh_ofReal_ne_zero (by norm_num)
  have hdiff := differentiable_xtanh_nhds
    (a₀ := (0 : ℂ)) (a₁ := (1 : ℂ) / (Real.sqrt (2 * (1 : ℝ)) : ℂ))
    (b₁ := (1 : ℂ) / (Real.sqrt (2 * (1 : ℝ)) : ℂ)) hc hs
  rw [table1Row3PrintedSol_def, phi4Residual1DC_travelingWaveC hdiff.1 hdiff.2]
  have hode := table1Row3PrintedSol_counterexample_ode (m := 1) (c := 1) one_ne_zero zero_lt_one
    (by norm_num)
  simpa using hode

private lemma realPair_params {m c s₁ s₂ : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ((s₂ * Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) ^ 2 = (4 - (m : ℂ) ^ 2) / 4 ∧
      ((s₁ : ℂ) * (m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ^ 2 * (c : ℂ) = (m : ℂ) ^ 2 / 2 := by
  have hc2 : 0 < 2 * c := by linarith
  have hrc : (Real.sqrt (2 * c) : ℂ) ≠ 0 := ofReal_sqrt_ne_zero hc2
  have hrc2 : (Real.sqrt (2 * c) : ℂ) ^ 2 = (2 * c : ℂ) := by
    simpa [Complex.ofReal_mul] using ofReal_sqrt_sq hc2.le
  have hrw2 : (Real.sqrt (4 - m ^ 2) : ℂ) ^ 2 = ((4 - m ^ 2 : ℝ) : ℂ) :=
    ofReal_sqrt_sq (sub_nonneg.mpr hm4)
  have hs1c : (s₁ : ℂ) ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs2c : (s₂ : ℂ) ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  constructor
  · push_cast
    rw [div_pow, mul_pow, hrw2, hs2c]
    push_cast
    ring
  · field_simp [hrc]
    rw [hrc2, hs1c]
    ring

private theorem realPairBranch_solves_ode {m c s₁ s₂ : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((s₂ * Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 ((s₁ : ℂ) * (m : ℂ) / (Real.sqrt (2 * c) : ℂ))
        (-((s₁ : ℂ) * (m : ℂ) / (Real.sqrt (2 * c) : ℂ)))) ξ = 0 := by
  obtain ⟨hw, ha⟩ := realPair_params hc hm4 hs₁ hs₂
  obtain ⟨h6, h5, h4, h3, h2, h1, h0⟩ := coeffs_zero_of_neg hw ha
  exact xtanh_solves_ode_of_coeffs_zero h6 h5 h4 h3 h2 h1 h0 hcosh hsinh

private theorem realPairBranch_solves_pde {m c s₁ s₂ : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {p : ℝ × ℝ}
    (hp : p.1 - (s₂ * Real.sqrt (4 - m ^ 2) / 2) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ)
      (travelingWaveC (s₂ * Real.sqrt (4 - m ^ 2) / 2)
        (xtanhAnsatz 0 ((s₁ : ℂ) * (m : ℂ) / (Real.sqrt (2 * c) : ℂ))
          (-((s₁ : ℂ) * (m : ℂ) / (Real.sqrt (2 * c) : ℂ))))) p = 0 := by
  obtain ⟨hw, ha⟩ := realPair_params hc hm4 hs₁ hs₂
  obtain ⟨h6, h5, h4, h3, h2, h1, h0⟩ := coeffs_zero_of_neg hw ha
  exact xtanh_solves_pde_of_coeffs_zero h6 h5 h4 h3 h2 h1 h0 hp

/-- The repaired Table 1 Row 3 profile solves the complex $\Phi^{4}$ ODE `(8)` away from
`Complex.cosh ξ = 0` and `Complex.sinh ξ = 0`. -/
theorem table1Row3RepairedSol_solves_ode {m c : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)))
      ξ = 0 := by
  have h := realPairBranch_solves_ode (m := m) (c := c) (s₁ := -1) (s₂ := -1)
    hc hm4 (Or.inr rfl) (Or.inr rfl) hcosh hsinh
  simpa [neg_div] using h

/-- The repaired Table 1 Row 3 profile solves the $(1+1)$-dimensional complex $\Phi^{4}$ PDE
`(6.5)` away from `x + (√(4-m²)/2) t = 0`. -/
theorem table1Row3RepairedSol_solves_pde {m c : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4) {p : ℝ × ℝ}
    (hp : p.1 - (-Real.sqrt (4 - m ^ 2) / 2) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (table1Row3RepairedSol m c) p = 0 := by
  have h := realPairBranch_solves_pde (m := m) (c := c) (s₁ := -1) (s₂ := -1)
    hc hm4 (Or.inr rfl) (Or.inr rfl) (by simpa [neg_div] using hp)
  rw [table1Row3RepairedSol_def]
  simpa [neg_div] using h

/-- Table 1, Row 4 (`a₁ = m / √(2c), b₁ = -m / √(2c), w = -√(4-m²)/2`). -/
noncomputable def table1Row4Sol (m c : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (-Real.sqrt (4 - m ^ 2) / 2)
    (xtanhAnsatz 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ)))

theorem table1Row4Sol_def (m c : ℝ) :
    table1Row4Sol m c =
      travelingWaveC (-Real.sqrt (4 - m ^ 2) / 2)
        (xtanhAnsatz 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))
          (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ))) := by
  rfl

/-- Table 1 Row 4 solves the complex $\Phi^{4}$ ODE `(8)` away from `Complex.cosh ξ = 0` and
`Complex.sinh ξ = 0`. -/
theorem table1Row4Sol_solves_ode {m c : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((-Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ)))
      ξ = 0 := by
  have h := realPairBranch_solves_ode (m := m) (c := c) (s₁ := 1) (s₂ := -1)
    hc hm4 (Or.inl rfl) (Or.inr rfl) hcosh hsinh
  simpa [neg_div] using h

/-- Table 1 Row 4 solves the $(1+1)$-dimensional complex $\Phi^{4}$ PDE `(6.5)` away from
`x + (√(4-m²)/2) t = 0`. -/
theorem table1Row4Sol_solves_pde {m c : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4) {p : ℝ × ℝ}
    (hp : p.1 - (-Real.sqrt (4 - m ^ 2) / 2) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (table1Row4Sol m c) p = 0 := by
  have h := realPairBranch_solves_pde (m := m) (c := c) (s₁ := 1) (s₂ := -1)
    hc hm4 (Or.inl rfl) (Or.inr rfl) (by simpa [neg_div] using hp)
  rw [table1Row4Sol_def]
  simpa [neg_div] using h

/-- Figure 1 threshold (`m = 2, c = 1`): wave speed vanishes (`w = 0`), yielding a stationary
soliton `√2 (tanh x - coth x)` solving PDE `(6.5)` for all `x ≠ 0` and all `t : ℝ`. -/
theorem table1Row4Sol_figure1_stationary (x t : ℝ) (hx : x ≠ 0) :
    table1Row4Sol 2 1 (x, t) =
        ((Real.sqrt 2 : ℂ)) * (Complex.tanh (x : ℂ) - Complex.coth (x : ℂ)) ∧
      phi4Residual1DC (2 : ℂ) (1 : ℂ) (table1Row4Sol 2 1) (x, t) = 0 := by
  have harg : x - (-Real.sqrt (4 - (2 : ℝ) ^ 2) / 2) * t = x := by norm_num
  refine ⟨?_, ?_⟩
  · have hsqrt : (-Real.sqrt (4 - (2 : ℝ) ^ 2) / 2 : ℝ) = 0 := by norm_num
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := ofReal_sqrt_sq (by norm_num)
    have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_sqrt_ne_zero (by norm_num)
    rw [table1Row4Sol_def, travelingWaveC_def]
    simp only [hsqrt, zero_mul, sub_zero, xtanhAnsatz_apply, zero_add]
    have h2div : ((2 : ℝ) : ℂ) / (Real.sqrt (2 * (1 : ℝ)) : ℂ) = (Real.sqrt 2 : ℂ) := by
      simp only [mul_one, Complex.ofReal_ofNat]
      field_simp [h2ne]
      exact h2.symm
    rw [neg_div, h2div]
    ring
  · apply table1Row4Sol_solves_pde (m := 2) (c := 1) zero_lt_one (by norm_num)
    rw [harg]
    exact hx

/-- Table 1, Row 5 (`a₁ = -m / √(2c), b₁ = m / √(2c)`, solution-column speed `w = √(4-m²)/2`;
the tuple column repeats `-√(4-m²)/2`). -/
noncomputable def table1Row5Sol (m c : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (Real.sqrt (4 - m ^ 2) / 2)
    (xtanhAnsatz 0 (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)))

theorem table1Row5Sol_def (m c : ℝ) :
    table1Row5Sol m c =
      travelingWaveC (Real.sqrt (4 - m ^ 2) / 2)
        (xtanhAnsatz 0 (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ))
          ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))) := by
  rfl

/-- Table 1 Row 5 solves the complex $\Phi^{4}$ ODE `(8)` away from `Complex.cosh ξ = 0` and
`Complex.sinh ξ = 0`. -/
theorem table1Row5Sol_solves_ode {m c : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ)) ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)))
      ξ = 0 := by
  have h := realPairBranch_solves_ode (m := m) (c := c) (s₁ := -1) (s₂ := 1)
    hc hm4 (Or.inr rfl) (Or.inl rfl) hcosh hsinh
  simpa [neg_div] using h

/-- Table 1 Row 5 solves the $(1+1)$-dimensional complex $\Phi^{4}$ PDE `(6.5)` away from
`x - (√(4-m²)/2) t = 0`. -/
theorem table1Row5Sol_solves_pde {m c : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4) {p : ℝ × ℝ}
    (hp : p.1 - (Real.sqrt (4 - m ^ 2) / 2) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (table1Row5Sol m c) p = 0 := by
  have h := realPairBranch_solves_pde (m := m) (c := c) (s₁ := -1) (s₂ := 1)
    hc hm4 (Or.inr rfl) (Or.inl rfl) (by simpa using hp)
  rw [table1Row5Sol_def]
  simpa [neg_div] using h

/-- Table 1, Row 6 (`a₁ = m / √(2c), b₁ = -m / √(2c)`, solution-column speed `w = √(4-m²)/2`;
the tuple column repeats `-√(4-m²)/2`). -/
noncomputable def table1Row6Sol (m c : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (Real.sqrt (4 - m ^ 2) / 2)
    (xtanhAnsatz 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ)))

theorem table1Row6Sol_def (m c : ℝ) :
    table1Row6Sol m c =
      travelingWaveC (Real.sqrt (4 - m ^ 2) / 2)
        (xtanhAnsatz 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ))
          (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ))) := by
  rfl

/-- Table 1 Row 6 solves the complex $\Phi^{4}$ ODE `(8)` away from `Complex.cosh ξ = 0` and
`Complex.sinh ξ = 0`. -/
theorem table1Row6Sol_solves_ode {m c : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((Real.sqrt (4 - m ^ 2) / 2 : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 ((m : ℂ) / (Real.sqrt (2 * c) : ℂ)) (-(m : ℂ) / (Real.sqrt (2 * c) : ℂ)))
      ξ = 0 := by
  have h := realPairBranch_solves_ode (m := m) (c := c) (s₁ := 1) (s₂ := 1)
    hc hm4 (Or.inl rfl) (Or.inl rfl) hcosh hsinh
  simpa [neg_div] using h

/-- Table 1 Row 6 solves the $(1+1)$-dimensional complex $\Phi^{4}$ PDE `(6.5)` away from
`x - (√(4-m²)/2) t = 0`. -/
theorem table1Row6Sol_solves_pde {m c : ℝ} (hc : 0 < c) (hm4 : m ^ 2 ≤ 4) {p : ℝ × ℝ}
    (hp : p.1 - (Real.sqrt (4 - m ^ 2) / 2) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (table1Row6Sol m c) p = 0 := by
  have h := realPairBranch_solves_pde (m := m) (c := c) (s₁ := 1) (s₂ := 1)
    hc hm4 (Or.inl rfl) (Or.inl rfl) (by simpa using hp)
  rw [table1Row6Sol_def]
  simpa [neg_div] using h

private lemma imagPair_params {m c s₁ s₂ : ℝ} (hc : 0 < c)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ((s₂ * Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) ^ 2 = ((m : ℂ) ^ 2 + 8) / 8 ∧
      ((s₁ : ℂ) * Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) ^ 2 * (c : ℂ) =
        -(m : ℂ) ^ 2 / 4 := by
  have hrc : (Real.sqrt c : ℂ) ≠ 0 := ofReal_sqrt_ne_zero hc
  have hrc2 : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := ofReal_sqrt_sq hc.le
  have hrw2 : (Real.sqrt ((m ^ 2 + 8) / 8) : ℂ) ^ 2 = (((m ^ 2 + 8) / 8 : ℝ) : ℂ) :=
    ofReal_sqrt_sq (by positivity)
  have hs1c : (s₁ : ℂ) ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs2c : (s₂ : ℂ) ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  constructor
  · push_cast
    rw [mul_pow, hrw2, hs2c]
    push_cast
    ring
  · field_simp [hrc]
    rw [hrc2, hs1c, Complex.I_sq]
    ring

private theorem imagPairBranch_solves_ode {m c s₁ s₂ : ℝ} (hc : 0 < c)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((s₂ * Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 ((s₁ : ℂ) * Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
        ((s₁ : ℂ) * Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) ξ = 0 := by
  obtain ⟨hw, ha⟩ := imagPair_params hc hs₁ hs₂
  obtain ⟨h6, h5, h4, h3, h2, h1, h0⟩ := coeffs_zero_of_eq hw ha
  exact xtanh_solves_ode_of_coeffs_zero h6 h5 h4 h3 h2 h1 h0 hcosh hsinh

private theorem imagPairBranch_solves_pde {m c s₁ s₂ : ℝ} (hc : 0 < c)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {p : ℝ × ℝ}
    (hp : p.1 - (s₂ * Real.sqrt ((m ^ 2 + 8) / 8)) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ)
      (travelingWaveC (s₂ * Real.sqrt ((m ^ 2 + 8) / 8))
        (xtanhAnsatz 0 ((s₁ : ℂ) * Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
          ((s₁ : ℂ) * Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))))) p = 0 := by
  obtain ⟨hw, ha⟩ := imagPair_params hc hs₁ hs₂
  obtain ⟨h6, h5, h4, h3, h2, h1, h0⟩ := coeffs_zero_of_eq hw ha
  exact xtanh_solves_pde_of_coeffs_zero h6 h5 h4 h3 h2 h1 h0 hp

/-- Table 1, Row 7 (`a₁ = b₁ = -im/(2√c), w = -√((m²+8)/8)`). -/
noncomputable def table1Row7Sol (m c : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (-Real.sqrt ((m ^ 2 + 8) / 8))
    (xtanhAnsatz 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
      (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))))

theorem table1Row7Sol_def (m c : ℝ) :
    table1Row7Sol m c =
      travelingWaveC (-Real.sqrt ((m ^ 2 + 8) / 8))
        (xtanhAnsatz 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
          (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) := by
  rfl

/-- Table 1 Row 7 solves the complex $\Phi^{4}$ ODE `(8)` away from `Complex.cosh ξ = 0` and
`Complex.sinh ξ = 0`. -/
theorem table1Row7Sol_solves_ode {m c : ℝ} (hc : 0 < c) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((-Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
        (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) ξ = 0 := by
  have h := imagPairBranch_solves_ode (m := m) (c := c) (s₁ := -1) (s₂ := -1)
    hc (Or.inr rfl) (Or.inr rfl) hcosh hsinh
  simpa using h

/-- Table 1 Row 7 solves the $(1+1)$-dimensional complex $\Phi^{4}$ PDE `(6.5)` away from
`x + √((m²+8)/8) t = 0`. -/
theorem table1Row7Sol_solves_pde {m c : ℝ} (hc : 0 < c) {p : ℝ × ℝ}
    (hp : p.1 - (-Real.sqrt ((m ^ 2 + 8) / 8)) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (table1Row7Sol m c) p = 0 := by
  have h := imagPairBranch_solves_pde (m := m) (c := c) (s₁ := -1) (s₂ := -1)
    hc (Or.inr rfl) (Or.inr rfl) (by simpa using hp)
  rw [table1Row7Sol_def]
  simpa using h

/-- Table 1, Row 8 (`a₁ = b₁ = im/(2√c), w = -√((m²+8)/8)`). -/
noncomputable def table1Row8Sol (m c : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (-Real.sqrt ((m ^ 2 + 8) / 8))
    (xtanhAnsatz 0 (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
      (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))))

theorem table1Row8Sol_def (m c : ℝ) :
    table1Row8Sol m c =
      travelingWaveC (-Real.sqrt ((m ^ 2 + 8) / 8))
        (xtanhAnsatz 0 (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
          (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) := by
  rfl

/-- Table 1 Row 8 solves the complex $\Phi^{4}$ ODE `(8)` away from `Complex.cosh ξ = 0` and
`Complex.sinh ξ = 0`. -/
theorem table1Row8Sol_solves_ode {m c : ℝ} (hc : 0 < c) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((-Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
        (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) ξ = 0 := by
  have h := imagPairBranch_solves_ode (m := m) (c := c) (s₁ := 1) (s₂ := -1)
    hc (Or.inl rfl) (Or.inr rfl) hcosh hsinh
  simpa using h

/-- Table 1 Row 8 solves the $(1+1)$-dimensional complex $\Phi^{4}$ PDE `(6.5)` away from
`x + √((m²+8)/8) t = 0`. -/
theorem table1Row8Sol_solves_pde {m c : ℝ} (hc : 0 < c) {p : ℝ × ℝ}
    (hp : p.1 - (-Real.sqrt ((m ^ 2 + 8) / 8)) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (table1Row8Sol m c) p = 0 := by
  have h := imagPairBranch_solves_pde (m := m) (c := c) (s₁ := 1) (s₂ := -1)
    hc (Or.inl rfl) (Or.inr rfl) (by simpa using hp)
  rw [table1Row8Sol_def]
  simpa using h

/-- Table 1, Row 9 (`a₁ = b₁ = -im/(2√c), w = √((m²+8)/8)`). -/
noncomputable def table1Row9Sol (m c : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (Real.sqrt ((m ^ 2 + 8) / 8))
    (xtanhAnsatz 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
      (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))))

theorem table1Row9Sol_def (m c : ℝ) :
    table1Row9Sol m c =
      travelingWaveC (Real.sqrt ((m ^ 2 + 8) / 8))
        (xtanhAnsatz 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
          (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) := by
  rfl

/-- Table 1 Row 9 solves the complex $\Phi^{4}$ ODE `(8)` away from `Complex.cosh ξ = 0` and
`Complex.sinh ξ = 0`. -/
theorem table1Row9Sol_solves_ode {m c : ℝ} (hc : 0 < c) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
        (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) ξ = 0 := by
  have h := imagPairBranch_solves_ode (m := m) (c := c) (s₁ := -1) (s₂ := 1)
    hc (Or.inr rfl) (Or.inl rfl) hcosh hsinh
  simpa using h

/-- Table 1 Row 9 solves the $(1+1)$-dimensional complex $\Phi^{4}$ PDE `(6.5)` away from
`x - √((m²+8)/8) t = 0`. -/
theorem table1Row9Sol_solves_pde {m c : ℝ} (hc : 0 < c) {p : ℝ × ℝ}
    (hp : p.1 - Real.sqrt ((m ^ 2 + 8) / 8) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (table1Row9Sol m c) p = 0 := by
  have h := imagPairBranch_solves_pde (m := m) (c := c) (s₁ := -1) (s₂ := 1)
    hc (Or.inr rfl) (Or.inl rfl) (by simpa using hp)
  rw [table1Row9Sol_def]
  simpa using h

/-- Literal printed solution in Table 1, Row 10 (erroneous `-` sign on the `tanh` term):
$-\frac{im}{2\sqrt{c}} \tanh\bigl(x - \sqrt{\frac{m^2+8}{8}}t\bigr)
  + \frac{im}{2\sqrt{c}} \coth\bigl(x - \sqrt{\frac{m^2+8}{8}}t\bigr)$. -/
noncomputable def table1Row10PrintedSol (m c : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (Real.sqrt ((m ^ 2 + 8) / 8))
    (xtanhAnsatz 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
      (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))))

/-- Repaired Table 1, Row 10 solution matching the Row 10 tuple
`(0, im/(2√c), im/(2√c), √((m²+8)/8))`. -/
noncomputable def table1Row10RepairedSol (m c : ℝ) : ℝ × ℝ → ℂ :=
  travelingWaveC (Real.sqrt ((m ^ 2 + 8) / 8))
    (xtanhAnsatz 0 (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
      (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))))

theorem table1Row10PrintedSol_def (m c : ℝ) :
    table1Row10PrintedSol m c =
      travelingWaveC (Real.sqrt ((m ^ 2 + 8) / 8))
        (xtanhAnsatz 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
          (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) := by
  rfl

theorem table1Row10RepairedSol_def (m c : ℝ) :
    table1Row10RepairedSol m c =
      travelingWaveC (Real.sqrt ((m ^ 2 + 8) / 8))
        (xtanhAnsatz 0 (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
          (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) := by
  rfl

private lemma table1Row10Printed_residual_at_one {m c : ℝ} (hc : 0 < c) :
    Complex.tanh 1 ^ 3 * phi4ODEResidualC ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ)
        (m : ℂ) (c : ℂ)
        (xtanhAnsatz 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
          (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) 1 =
      (3 / 2 : ℂ) * (m : ℂ) ^ 2 * (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) *
        Complex.tanh 1 ^ 2 * (Complex.tanh 1 ^ 2 - 1) := by
  have hrc : (Real.sqrt c : ℂ) ≠ 0 := ofReal_sqrt_ne_zero hc
  have hrc2 : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := ofReal_sqrt_sq hc.le
  have hrw2 : (Real.sqrt ((m ^ 2 + 8) / 8) : ℂ) ^ 2 = (((m ^ 2 + 8) / 8 : ℝ) : ℂ) :=
    ofReal_sqrt_sq (by positivity)
  have h6 : xtanhCoeff6 ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) (c : ℂ)
      (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) = 0 := by
    rw [xtanhCoeff6_def]
    have hfac : 2 * (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) *
          ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) ^ 2 +
        (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) ^ 3 * (c : ℂ) -
        2 * (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) =
        (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) *
          (2 * ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) ^ 2 +
            (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) ^ 2 * (c : ℂ) - 2) := by ring
    rw [hfac]
    have hinner : 2 * ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) ^ 2 +
        (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) ^ 2 * (c : ℂ) - 2 = 0 := by
      field_simp [hrc]; rw [hrw2, hrc2, Complex.I_sq]; push_cast; ring
    rw [hinner, mul_zero]
  have h0 : xtanhCoeff0 ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) (c : ℂ)
      (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) = 0 := by
    rw [xtanhCoeff0_def]
    have hfac : 2 * (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) *
          ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) ^ 2 +
        (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) ^ 3 * (c : ℂ) -
        2 * (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) =
        (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) *
          (2 * ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) ^ 2 +
            (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) ^ 2 * (c : ℂ) - 2) := by ring
    rw [hfac]
    have hinner : 2 * ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) ^ 2 +
        (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) ^ 2 * (c : ℂ) - 2 = 0 := by
      field_simp [hrc]; rw [hrw2, hrc2, Complex.I_sq]; push_cast; ring
    rw [hinner, mul_zero]
  have h4 : xtanhCoeff4 ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) (m : ℂ) (c : ℂ) 0
      (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
      (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) =
      (3 / 2 : ℂ) * (m : ℂ) ^ 2 * (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) := by
    rw [xtanhCoeff4_def]
    have hinner : 2 + 3 * (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) *
          (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) * (c : ℂ) + (m : ℂ) ^ 2 -
        2 * ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) ^ 2 = (3 / 2 : ℂ) * (m : ℂ) ^ 2 := by
      field_simp [hrc]; rw [hrw2, hrc2, Complex.I_sq]; push_cast; ring
    linear_combination (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) * hinner
  have h2 : xtanhCoeff2 ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) (m : ℂ) (c : ℂ) 0
      (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
      (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) =
      -((3 / 2 : ℂ) * (m : ℂ) ^ 2 * (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) := by
    rw [xtanhCoeff2_def]
    have hinner : 2 + 3 * (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) *
          (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) * (c : ℂ) + (m : ℂ) ^ 2 -
        2 * ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) ^ 2 = (3 / 2 : ℂ) * (m : ℂ) ^ 2 := by
      field_simp [hrc]; rw [hrw2, hrc2, Complex.I_sq]; push_cast; ring
    linear_combination (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) * hinner
  have hpoly := xtanh_ode_residual_eq_poly ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ)
    (m : ℂ) (c : ℂ) 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
    (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) 1
    (by simpa using cosh_ofReal_ne_zero 1) (by simpa using sinh_ofReal_ne_zero one_ne_zero)
  rw [h6, h4, h2, h0] at hpoly
  simp only [xtanhCoeff5_def, xtanhCoeff3_def, xtanhCoeff1_def, mul_zero, zero_mul, add_zero,
    zero_add] at hpoly
  rw [hpoly]
  ring

private lemma tanh_one_sq_sub_one_ne_zero : Complex.tanh (1 : ℂ) ^ 2 - 1 ≠ 0 := by
  have hc : Complex.cosh (1 : ℂ) ≠ 0 := by simpa using cosh_ofReal_ne_zero 1
  have h := one_sub_tanh_sqC hc
  intro hzero
  have h1 : (1 : ℂ) / Complex.cosh 1 ^ 2 = 0 := by linear_combination -h - hzero
  exact div_ne_zero one_ne_zero (pow_ne_zero 2 hc) h1

/-- Counterexample (ODE `(8)`): for every `m ≠ 0` and `c > 0`, the literal printed Table 1
Row 10 profile fails the $\Phi^{4}$ ODE at `ξ = 1`. -/
theorem table1Row10PrintedSol_counterexample_ode {m c : ℝ} (hm : m ≠ 0) (hc : 0 < c) :
    phi4ODEResidualC ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
        (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) 1 ≠ 0 := by
  intro hzero
  have hprod := table1Row10Printed_residual_at_one hc (m := m)
  rw [hzero, mul_zero] at hprod
  have hZ : Complex.tanh (1 : ℂ) ≠ 0 :=
    tanh_ne_zero_of_ne (by simpa using cosh_ofReal_ne_zero 1)
      (by simpa using sinh_ofReal_ne_zero one_ne_zero)
  have hrc : (Real.sqrt c : ℂ) ≠ 0 := ofReal_sqrt_ne_zero hc
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hcoeff : -Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hmC)
      (mul_ne_zero (by norm_num) hrc)
  have hne : (3 / 2 : ℂ) * (m : ℂ) ^ 2 *
      (-Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ))) *
      Complex.tanh 1 ^ 2 * (Complex.tanh 1 ^ 2 - 1) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hmC)) hcoeff)
        (pow_ne_zero 2 hZ))
      tanh_one_sq_sub_one_ne_zero
  exact hne hprod.symm

/-- Counterexample (PDE `(6.5)`): the literal printed Table 1 Row 10 solution fails the
$(1+1)$-dimensional $\Phi^{4}$ PDE at `m = 1, c = 1, x = 1, t = 0`. -/
theorem table1Row10PrintedSol_counterexample_pde :
    phi4Residual1DC (1 : ℂ) (1 : ℂ) (table1Row10PrintedSol 1 1) (1, 0) ≠ 0 := by
  have hc : Complex.cosh ((((1 : ℝ) - Real.sqrt (((1 : ℝ) ^ 2 + 8) / 8) * (0 : ℝ) : ℝ) : ℂ)) ≠
      0 := cosh_ofReal_ne_zero _
  have hs : Complex.sinh ((((1 : ℝ) - Real.sqrt (((1 : ℝ) ^ 2 + 8) / 8) * (0 : ℝ) : ℝ) : ℂ)) ≠
      0 := sinh_ofReal_ne_zero (by norm_num)
  have hdiff := differentiable_xtanh_nhds
    (a₀ := (0 : ℂ)) (a₁ := -Complex.I * (1 : ℂ) / (2 * (Real.sqrt (1 : ℝ) : ℂ)))
    (b₁ := Complex.I * (1 : ℂ) / (2 * (Real.sqrt (1 : ℝ) : ℂ))) hc hs
  rw [table1Row10PrintedSol_def, phi4Residual1DC_travelingWaveC hdiff.1 hdiff.2]
  have hode := table1Row10PrintedSol_counterexample_ode (m := 1) (c := 1) one_ne_zero zero_lt_one
  simpa using hode

/-- The repaired Table 1 Row 10 profile solves the complex $\Phi^{4}$ ODE `(8)` away from
`Complex.cosh ξ = 0` and `Complex.sinh ξ = 0`. -/
theorem table1Row10RepairedSol_solves_ode {m c : ℝ} (hc : 0 < c) {ξ : ℂ}
    (hcosh : Complex.cosh ξ ≠ 0) (hsinh : Complex.sinh ξ ≠ 0) :
    phi4ODEResidualC ((Real.sqrt ((m ^ 2 + 8) / 8) : ℝ) : ℂ) (m : ℂ) (c : ℂ)
      (xtanhAnsatz 0 (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))
        (Complex.I * (m : ℂ) / (2 * (Real.sqrt c : ℂ)))) ξ = 0 := by
  have h := imagPairBranch_solves_ode (m := m) (c := c) (s₁ := 1) (s₂ := 1)
    hc (Or.inl rfl) (Or.inl rfl) hcosh hsinh
  simpa using h

/-- The repaired Table 1 Row 10 profile solves the $(1+1)$-dimensional complex $\Phi^{4}$ PDE
`(6.5)` away from `x - √((m²+8)/8) t = 0`. -/
theorem table1Row10RepairedSol_solves_pde {m c : ℝ} (hc : 0 < c) {p : ℝ × ℝ}
    (hp : p.1 - Real.sqrt ((m ^ 2 + 8) / 8) * p.2 ≠ 0) :
    phi4Residual1DC (m : ℂ) (c : ℂ) (table1Row10RepairedSol m c) p = 0 := by
  have h := imagPairBranch_solves_pde (m := m) (c := c) (s₁ := 1) (s₂ := 1)
    hc (Or.inl rfl) (Or.inl rfl) (by simpa using hp)
  rw [table1Row10RepairedSol_def]
  simpa using h

end Papers.arxiv_2305_09338

end
