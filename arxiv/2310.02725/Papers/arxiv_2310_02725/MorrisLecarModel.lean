module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2310_02725.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isolated Planar Morris–Lecar Neuron Model

Single-node biophysical equations, steady-state gating curves, voltage-dependent potassium
relaxation rate, nullclines, equilibrium characterizations, and explicit Jacobian for the planar
Morris–Lecar neuron model on `Fin 2 → ℝ`, reusing `MorrisLecarNeuron` and the near-homoclinic
configuration `defaultNeuron` from `Papers.«arxiv-2310.02725».Defs`.

## Main declarations

- `Papers.«arxiv-2310.02725».MorrisLecar.mInf`, `wInf`, `rateLambda`: steady-state calcium and
  potassium activation gating functions $m_\infty(v)$, $w_\infty(v)$ and potassium relaxation
  rate $\lambda(v)$, together with half-activation values, reflection symmetries, strict $(0, 1)$
  bounds (`mInf_mem_Ioo`, `wInf_mem_Ioo`), and lower bound $1 \le \lambda(v)$
  (`one_le_rateLambda`, `rateLambda_pos`).
- `Papers.«arxiv-2310.02725».MorrisLecar.mInfDeriv`, `wInfDeriv`, `rateLambdaDeriv`,
  `hasDerivAt_mInf`, `hasDerivAt_wInf`, `hasDerivAt_rateLambda`, `strictMono_mInf`,
  `strictMono_wInf`, `strictMono_mInf_defaultNeuron`, `strictMono_wInf_defaultNeuron`: explicit
  voltage derivatives, positivity, and strict monotonicity of the gating curves.
- `Papers.«arxiv-2310.02725».MorrisLecar.morrisLecarF`, `hasDerivAt_morrisLecarF_iff`,
  `vNullcline`, `morrisLecarF_zero_eq_zero_iff`, `morrisLecarF_zero_eq_zero_iff_vNullcline`,
  `morrisLecarF_one_eq_zero_iff`, `morrisLecarF_eq_zero_iff`,
  `morrisLecarF_eq_zero_iff_nullclines`, `morrisLecarF_eq_zero_iff_defaultNeuron`: isolated planar
  Morris–Lecar vector field, equivalence with the coupled capacitance-voltage and potassium
  recovery differential equations, voltage and recovery nullclines, and equilibrium
  characterizations.
- `Papers.«arxiv-2310.02725».MorrisLecar.morrisLecarJacobian`, `hasFDerivAt_morrisLecarF`,
  `fderiv_morrisLecarF`, `differentiable_morrisLecarF`, `hasFDerivAt_morrisLecarF_defaultNeuron`,
  `differentiable_morrisLecarF_defaultNeuron`: explicit $2 \times 2$ Jacobian matrix and Fréchet
  differentiability of the isolated Morris–Lecar vector field.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- Appendix E (`\label{sec:AppendixE}`, `\label{eqs:ML}`, `\label{eq:MLv}`, `\label{eq:MLw}`):
  isolated planar Morris–Lecar membrane voltage and potassium recovery dynamics, steady-state
  gating functions $m_\infty$, $w_\infty$, voltage-dependent relaxation rate $\lambda$, and
  near-homoclinic configuration `defaultNeuron`.
- Section 5 (`\label{sec:ML}`, `\label{fig:MLphaseplane}`): planar phase-space nullclines,
  equilibrium characterization, and smooth single-node vector field structure.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725.MorrisLecar

/-! ### Steady-state gating functions and potassium relaxation rate -/

/-- Steady-state calcium activation gating function
$m_\infty(v) = \frac{1}{2}(1 + \tanh((v - V_1) / V_2))$. -/
noncomputable def mInf (p : MorrisLecarNeuron) (v : ℝ) : ℝ :=
  (1 + Real.tanh ((v - p.V₁) / p.V₂)) / 2

/-- Steady-state potassium activation gating function
$w_\infty(v) = \frac{1}{2}(1 + \tanh((v - V_3) / V_4))$. -/
noncomputable def wInf (p : MorrisLecarNeuron) (v : ℝ) : ℝ :=
  (1 + Real.tanh ((v - p.V₃) / p.V₄)) / 2

/-- Voltage-dependent potassium relaxation rate
$\lambda(v) = \cosh((v - V_3) / (2 V_4))$. -/
noncomputable def rateLambda (p : MorrisLecarNeuron) (v : ℝ) : ℝ :=
  Real.cosh ((v - p.V₃) / (2 * p.V₄))

theorem mInf_def (p : MorrisLecarNeuron) (v : ℝ) :
    mInf p v = (1 + Real.tanh ((v - p.V₁) / p.V₂)) / 2 :=
  rfl

theorem wInf_def (p : MorrisLecarNeuron) (v : ℝ) :
    wInf p v = (1 + Real.tanh ((v - p.V₃) / p.V₄)) / 2 :=
  rfl

theorem rateLambda_def (p : MorrisLecarNeuron) (v : ℝ) :
    rateLambda p v = Real.cosh ((v - p.V₃) / (2 * p.V₄)) :=
  rfl

/-- At the calcium half-activation voltage $V_1$, $m_\infty(V_1) = 1 / 2$. -/
@[simp]
theorem mInf_half (p : MorrisLecarNeuron) :
    mInf p p.V₁ = 1 / 2 := by
  simp only [mInf_def, sub_self, zero_div, Real.tanh_zero, add_zero]

/-- At the potassium half-activation voltage $V_3$, $w_\infty(V_3) = 1 / 2$. -/
@[simp]
theorem wInf_half (p : MorrisLecarNeuron) :
    wInf p p.V₃ = 1 / 2 := by
  simp only [wInf_def, sub_self, zero_div, Real.tanh_zero, add_zero]

/-- At the potassium half-activation voltage $V_3$, the relaxation rate satisfies
$\lambda(V_3) = 1$. -/
@[simp]
theorem rateLambda_half (p : MorrisLecarNeuron) :
    rateLambda p p.V₃ = 1 := by
  simp only [rateLambda_def, sub_self, zero_div, Real.cosh_zero]

/-- Antisymmetric reflection identity $m_\infty(V_1 - u) + m_\infty(V_1 + u) = 1$ around the
calcium half-activation voltage $V_1$. -/
theorem mInf_sub_add_mInf_add (p : MorrisLecarNeuron) (u : ℝ) :
    mInf p (p.V₁ - u) + mInf p (p.V₁ + u) = 1 := by
  rw [mInf_def, mInf_def]
  have harg : (p.V₁ - u - p.V₁) / p.V₂ = -((p.V₁ + u - p.V₁) / p.V₂) := by ring
  rw [harg, Real.tanh_neg]
  ring

/-- Antisymmetric reflection identity $w_\infty(V_3 - u) + w_\infty(V_3 + u) = 1$ around the
potassium half-activation voltage $V_3$. -/
theorem wInf_sub_add_wInf_add (p : MorrisLecarNeuron) (u : ℝ) :
    wInf p (p.V₃ - u) + wInf p (p.V₃ + u) = 1 := by
  rw [wInf_def, wInf_def]
  have harg : (p.V₃ - u - p.V₃) / p.V₄ = -((p.V₃ + u - p.V₃) / p.V₄) := by ring
  rw [harg, Real.tanh_neg]
  ring

/-- Even reflection symmetry $\lambda(V_3 - u) = \lambda(V_3 + u)$ of the potassium relaxation
rate around $V_3$. -/
theorem rateLambda_sub_eq_rateLambda_add (p : MorrisLecarNeuron) (u : ℝ) :
    rateLambda p (p.V₃ - u) = rateLambda p (p.V₃ + u) := by
  rw [rateLambda_def, rateLambda_def]
  have harg : (p.V₃ - u - p.V₃) / (2 * p.V₄) = -((p.V₃ + u - p.V₃) / (2 * p.V₄)) := by ring
  rw [harg, Real.cosh_neg]

private lemma tanh_abs_lt_one (u : ℝ) : -1 < Real.tanh u ∧ Real.tanh u < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : 0 < Real.cosh u := Real.cosh_pos u
  have hlt : |Real.sinh u| < Real.cosh u := by
    have hsq : Real.sinh u ^ 2 < Real.cosh u ^ 2 := by
      have h := Real.cosh_sq_sub_sinh_sq u
      linarith
    have h1 : |Real.sinh u| < |Real.cosh u| := sq_lt_sq.mp hsq
    rwa [abs_of_pos hcosh] at h1
  rw [abs_lt] at hlt
  constructor
  · rw [lt_div_iff₀ hcosh]
    linarith
  · rw [div_lt_iff₀ hcosh]
    linarith

/-- The calcium activation gating function takes values strictly in $(0, 1)$. -/
theorem mInf_mem_Ioo (p : MorrisLecarNeuron) (v : ℝ) :
    0 < mInf p v ∧ mInf p v < 1 := by
  obtain ⟨hlo, hhi⟩ := tanh_abs_lt_one ((v - p.V₁) / p.V₂)
  rw [mInf_def]
  constructor <;> linarith

/-- The potassium activation gating function takes values strictly in $(0, 1)$. -/
theorem wInf_mem_Ioo (p : MorrisLecarNeuron) (v : ℝ) :
    0 < wInf p v ∧ wInf p v < 1 := by
  obtain ⟨hlo, hhi⟩ := tanh_abs_lt_one ((v - p.V₃) / p.V₄)
  rw [wInf_def]
  constructor <;> linarith

/-- The potassium relaxation rate satisfies $1 \le \lambda(v)$ for every voltage $v$. -/
theorem one_le_rateLambda (p : MorrisLecarNeuron) (v : ℝ) :
    1 ≤ rateLambda p v :=
  Real.one_le_cosh _

/-- The potassium relaxation rate is strictly positive for every voltage $v$. -/
theorem rateLambda_pos (p : MorrisLecarNeuron) (v : ℝ) :
    0 < rateLambda p v :=
  Real.cosh_pos _

/-! ### Voltage derivatives and strict monotonicity of gating curves -/

/-- Explicit voltage derivative $(2 V_2 \cosh^2((v - V_1) / V_2))^{-1}$ of `mInf p`. -/
noncomputable def mInfDeriv (p : MorrisLecarNeuron) (v : ℝ) : ℝ :=
  (2 * p.V₂ * Real.cosh ((v - p.V₁) / p.V₂) ^ 2)⁻¹

/-- Explicit voltage derivative $(2 V_4 \cosh^2((v - V_3) / V_4))^{-1}$ of `wInf p`. -/
noncomputable def wInfDeriv (p : MorrisLecarNeuron) (v : ℝ) : ℝ :=
  (2 * p.V₄ * Real.cosh ((v - p.V₃) / p.V₄) ^ 2)⁻¹

/-- Explicit voltage derivative $\sinh((v - V_3) / (2 V_4)) / (2 V_4)$ of `rateLambda p`. -/
noncomputable def rateLambdaDeriv (p : MorrisLecarNeuron) (v : ℝ) : ℝ :=
  Real.sinh ((v - p.V₃) / (2 * p.V₄)) / (2 * p.V₄)

theorem mInfDeriv_def (p : MorrisLecarNeuron) (v : ℝ) :
    mInfDeriv p v = (2 * p.V₂ * Real.cosh ((v - p.V₁) / p.V₂) ^ 2)⁻¹ :=
  rfl

theorem wInfDeriv_def (p : MorrisLecarNeuron) (v : ℝ) :
    wInfDeriv p v = (2 * p.V₄ * Real.cosh ((v - p.V₃) / p.V₄) ^ 2)⁻¹ :=
  rfl

theorem rateLambdaDeriv_def (p : MorrisLecarNeuron) (v : ℝ) :
    rateLambdaDeriv p v = Real.sinh ((v - p.V₃) / (2 * p.V₄)) / (2 * p.V₄) :=
  rfl

/-- When $V_2 > 0$, `mInfDeriv p v` is strictly positive for every voltage $v$. -/
theorem mInfDeriv_pos (p : MorrisLecarNeuron) (hV₂ : 0 < p.V₂) (v : ℝ) :
    0 < mInfDeriv p v := by
  rw [mInfDeriv_def]
  positivity

/-- When $V_4 > 0$, `wInfDeriv p v` is strictly positive for every voltage $v$. -/
theorem wInfDeriv_pos (p : MorrisLecarNeuron) (hV₄ : 0 < p.V₄) (v : ℝ) :
    0 < wInfDeriv p v := by
  rw [wInfDeriv_def]
  positivity

private lemma hasDerivAt_tanh_real (u : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh u) ^ 2)⁻¹ u := by
  have hfn : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t := by
    funext t
    exact Real.tanh_eq_sinh_div_cosh t
  rw [hfn]
  have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hd := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hcosh
  convert hd using 1
  have hsq : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  field_simp [hcosh]
  linarith

/-- Explicit derivative of the calcium gating function `mInf p` when $V_2 \ne 0$. -/
theorem hasDerivAt_mInf (p : MorrisLecarNeuron) (hV₂ : p.V₂ ≠ 0) (v : ℝ) :
    HasDerivAt (mInf p) (mInfDeriv p v) v := by
  have harg : HasDerivAt (fun t : ℝ ↦ (t - p.V₁) / p.V₂) (1 / p.V₂) v :=
    ((hasDerivAt_id v).sub_const p.V₁).div_const p.V₂
  have htanh := (hasDerivAt_tanh_real ((v - p.V₁) / p.V₂)).comp v harg
  have hfull := (htanh.const_add 1).div_const 2
  have hderiv :
      (Real.cosh ((v - p.V₁) / p.V₂) ^ 2)⁻¹ * (1 / p.V₂) / 2 = mInfDeriv p v := by
    rw [mInfDeriv_def]
    have hc : Real.cosh ((v - p.V₁) / p.V₂) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hV₂, hc]
  rw [← hderiv]
  exact hfull

/-- Explicit derivative of the potassium gating function `wInf p` when $V_4 \ne 0$. -/
theorem hasDerivAt_wInf (p : MorrisLecarNeuron) (hV₄ : p.V₄ ≠ 0) (v : ℝ) :
    HasDerivAt (wInf p) (wInfDeriv p v) v := by
  have harg : HasDerivAt (fun t : ℝ ↦ (t - p.V₃) / p.V₄) (1 / p.V₄) v :=
    ((hasDerivAt_id v).sub_const p.V₃).div_const p.V₄
  have htanh := (hasDerivAt_tanh_real ((v - p.V₃) / p.V₄)).comp v harg
  have hfull := (htanh.const_add 1).div_const 2
  have hderiv :
      (Real.cosh ((v - p.V₃) / p.V₄) ^ 2)⁻¹ * (1 / p.V₄) / 2 = wInfDeriv p v := by
    rw [wInfDeriv_def]
    have hc : Real.cosh ((v - p.V₃) / p.V₄) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hV₄, hc]
  rw [← hderiv]
  exact hfull

/-- Explicit derivative of the potassium relaxation rate `rateLambda p` when $V_4 \ne 0$. -/
theorem hasDerivAt_rateLambda (p : MorrisLecarNeuron) (hV₄ : p.V₄ ≠ 0) (v : ℝ) :
    HasDerivAt (rateLambda p) (rateLambdaDeriv p v) v := by
  have harg : HasDerivAt (fun t : ℝ ↦ (t - p.V₃) / (2 * p.V₄)) (1 / (2 * p.V₄)) v :=
    ((hasDerivAt_id v).sub_const p.V₃).div_const (2 * p.V₄)
  have hfull := (Real.hasDerivAt_cosh ((v - p.V₃) / (2 * p.V₄))).comp v harg
  have hderiv :
      Real.sinh ((v - p.V₃) / (2 * p.V₄)) * (1 / (2 * p.V₄)) = rateLambdaDeriv p v := by
    rw [rateLambdaDeriv_def]
    field_simp [hV₄]
  rw [← hderiv]
  exact hfull

/-- Value of `deriv (mInf p) v` when $V_2 \ne 0$. -/
theorem deriv_mInf (p : MorrisLecarNeuron) (hV₂ : p.V₂ ≠ 0) (v : ℝ) :
    deriv (mInf p) v = mInfDeriv p v :=
  (hasDerivAt_mInf p hV₂ v).deriv

/-- Value of `deriv (wInf p) v` when $V_4 \ne 0$. -/
theorem deriv_wInf (p : MorrisLecarNeuron) (hV₄ : p.V₄ ≠ 0) (v : ℝ) :
    deriv (wInf p) v = wInfDeriv p v :=
  (hasDerivAt_wInf p hV₄ v).deriv

/-- Value of `deriv (rateLambda p) v` when $V_4 \ne 0$. -/
theorem deriv_rateLambda (p : MorrisLecarNeuron) (hV₄ : p.V₄ ≠ 0) (v : ℝ) :
    deriv (rateLambda p) v = rateLambdaDeriv p v :=
  (hasDerivAt_rateLambda p hV₄ v).deriv

/-- When $V_2 > 0$, the calcium gating function `mInf p` is strictly increasing in $v$. -/
theorem strictMono_mInf (p : MorrisLecarNeuron) (hV₂ : 0 < p.V₂) :
    StrictMono (mInf p) := by
  apply strictMono_of_deriv_pos
  intro v
  rw [deriv_mInf p hV₂.ne' v]
  exact mInfDeriv_pos p hV₂ v

/-- When $V_4 > 0$, the potassium gating function `wInf p` is strictly increasing in $v$. -/
theorem strictMono_wInf (p : MorrisLecarNeuron) (hV₄ : 0 < p.V₄) :
    StrictMono (wInf p) := by
  apply strictMono_of_deriv_pos
  intro v
  rw [deriv_wInf p hV₄.ne' v]
  exact wInfDeriv_pos p hV₄ v

/-- For the near-homoclinic configuration `defaultNeuron`, the steady-state calcium gating
function `mInf defaultNeuron` is strictly increasing. -/
theorem strictMono_mInf_defaultNeuron : StrictMono (mInf defaultNeuron) :=
  strictMono_mInf defaultNeuron defaultNeuron_valid.2.2.1

/-- For the near-homoclinic configuration `defaultNeuron`, the steady-state potassium gating
function `wInf defaultNeuron` is strictly increasing. -/
theorem strictMono_wInf_defaultNeuron : StrictMono (wInf defaultNeuron) :=
  strictMono_wInf defaultNeuron defaultNeuron_valid.2.2.2

/-! ### Isolated Morris–Lecar vector field, nullclines, and equilibria -/

/-- Planar Morris–Lecar single-node vector field $F(v, w)$ on `Fin 2 → ℝ`, where `x 0 = v` is
membrane voltage and `x 1 = w` is the open fraction of potassium channels. -/
noncomputable def morrisLecarF (p : MorrisLecarNeuron) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(p.Ib - p.gL * (x 0 - p.EL) - p.gK * x 1 * (x 0 - p.EK) -
      p.gCa * mInf p (x 0) * (x 0 - p.ECa)) / p.Cm,
    p.φ * (wInf p (x 0) - x 1) * rateLambda p (x 0)]

@[simp]
theorem morrisLecarF_zero (p : MorrisLecarNeuron) (x : Fin 2 → ℝ) :
    morrisLecarF p x 0 =
      (p.Ib - p.gL * (x 0 - p.EL) - p.gK * x 1 * (x 0 - p.EK) -
        p.gCa * mInf p (x 0) * (x 0 - p.ECa)) / p.Cm :=
  rfl

@[simp]
theorem morrisLecarF_one (p : MorrisLecarNeuron) (x : Fin 2 → ℝ) :
    morrisLecarF p x 1 = p.φ * (wInf p (x 0) - x 1) * rateLambda p (x 0) :=
  rfl

/-- When $C_m \ne 0$, a planar trajectory `x : ℝ → Fin 2 → ℝ` satisfies the vector differential
equation $\dot{x}(t) = F(x(t))$ if and only if its voltage and potassium recovery components
satisfy $C_m \dot{v}(t) = I_b - g_L(v - E_L) - g_K w (v - E_K) - g_{\mathrm{Ca}} m_\infty(v)
(v - E_{\mathrm{Ca}})$ and $\dot{w}(t) = \phi (w_\infty(v) - w) \lambda(v)$. -/
theorem hasDerivAt_morrisLecarF_iff (p : MorrisLecarNeuron) (hCm : p.Cm ≠ 0)
    (x : ℝ → Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt x (morrisLecarF p (x t)) t ↔
      HasDerivAt (fun s ↦ p.Cm * x s 0)
        (p.Ib - p.gL * (x t 0 - p.EL) - p.gK * x t 1 * (x t 0 - p.EK) -
          p.gCa * mInf p (x t 0) * (x t 0 - p.ECa)) t ∧
      HasDerivAt (fun s ↦ x s 1)
        (p.φ * (wInf p (x t 0) - x t 1) * rateLambda p (x t 0)) t := by
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  simp only [morrisLecarF_zero, morrisLecarF_one]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hv
    have hmul := hv.const_mul p.Cm
    rwa [mul_div_cancel₀ _ hCm] at hmul
  · intro hCmv
    have hdiv := hCmv.const_mul p.Cm⁻¹
    have hfn : (fun y : ℝ ↦ p.Cm⁻¹ * (p.Cm * x y 0)) = fun y ↦ x y 0 := by
      funext y
      exact inv_mul_cancel_left₀ hCm (x y 0)
    rw [hfn, ← div_eq_inv_mul] at hdiv
    exact hdiv

/-- Voltage-nullcline graph
$w = (I_b - g_L (v - E_L) - g_{\mathrm{Ca}} m_\infty(v)(v - E_{\mathrm{Ca}})) / (g_K (v - E_K))$
expressing the potassium gating variable along the zero-net-current curve for $v \ne E_K$. -/
noncomputable def vNullcline (p : MorrisLecarNeuron) (v : ℝ) : ℝ :=
  (p.Ib - p.gL * (v - p.EL) - p.gCa * mInf p v * (v - p.ECa)) / (p.gK * (v - p.EK))

theorem vNullcline_def (p : MorrisLecarNeuron) (v : ℝ) :
    vNullcline p v =
      (p.Ib - p.gL * (v - p.EL) - p.gCa * mInf p v * (v - p.ECa)) / (p.gK * (v - p.EK)) :=
  rfl

/-- Characterization of the voltage nullcline $\dot{v} = 0$ by ionic current balance when
$C_m \ne 0$. -/
theorem morrisLecarF_zero_eq_zero_iff (p : MorrisLecarNeuron) (hCm : p.Cm ≠ 0)
    (x : Fin 2 → ℝ) :
    morrisLecarF p x 0 = 0 ↔
      p.Ib - p.gL * (x 0 - p.EL) - p.gK * x 1 * (x 0 - p.EK) -
        p.gCa * mInf p (x 0) * (x 0 - p.ECa) = 0 := by
  rw [morrisLecarF_zero, div_eq_zero_iff]
  simp only [hCm, or_false]

/-- Away from the potassium reversal potential $E_K$, when $C_m \ne 0$ and $g_K \ne 0$, the
voltage nullcline is the graph $w = \mathrm{vNullcline}(v)$. -/
theorem morrisLecarF_zero_eq_zero_iff_vNullcline (p : MorrisLecarNeuron)
    (hCm : p.Cm ≠ 0) (hgK : p.gK ≠ 0) {x : Fin 2 → ℝ} (hv : x 0 ≠ p.EK) :
    morrisLecarF p x 0 = 0 ↔ x 1 = vNullcline p (x 0) := by
  rw [morrisLecarF_zero_eq_zero_iff p hCm, vNullcline_def]
  have hdenom : p.gK * (x 0 - p.EK) ≠ 0 := mul_ne_zero hgK (sub_ne_zero.mpr hv)
  rw [eq_div_iff hdenom]
  constructor <;> intro h <;> linarith

/-- Characterization of the potassium recovery nullcline $\dot{w} = 0$ when $\phi \ne 0$. -/
theorem morrisLecarF_one_eq_zero_iff (p : MorrisLecarNeuron) (hφ : p.φ ≠ 0) (x : Fin 2 → ℝ) :
    morrisLecarF p x 1 = 0 ↔ x 1 = wInf p (x 0) := by
  rw [morrisLecarF_one]
  have hlam : rateLambda p (x 0) ≠ 0 := (rateLambda_pos p (x 0)).ne'
  simp only [mul_eq_zero, hφ, hlam, false_or, or_false, sub_eq_zero]
  exact eq_comm

/-- Characterization of equilibria of the isolated Morris–Lecar vector field when $C_m \ne 0$
and $\phi \ne 0$. -/
theorem morrisLecarF_eq_zero_iff (p : MorrisLecarNeuron) (hCm : p.Cm ≠ 0) (hφ : p.φ ≠ 0)
    (x : Fin 2 → ℝ) :
    morrisLecarF p x = 0 ↔
      x 1 = wInf p (x 0) ∧
        p.Ib - p.gL * (x 0 - p.EL) - p.gK * wInf p (x 0) * (x 0 - p.EK) -
          p.gCa * mInf p (x 0) * (x 0 - p.ECa) = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, morrisLecarF_zero_eq_zero_iff p hCm,
    morrisLecarF_one_eq_zero_iff p hφ]
  constructor
  · rintro ⟨hv, hw⟩
    refine ⟨hw, ?_⟩
    rwa [hw] at hv
  · rintro ⟨hw, hv⟩
    refine ⟨?_, hw⟩
    rwa [hw]

/-- Away from $v = E_K$, equilibria of the Morris–Lecar model (for $C_m \ne 0$, $\phi \ne 0$,
and $g_K \ne 0$) are precisely intersections of the voltage and recovery nullcline graphs. -/
theorem morrisLecarF_eq_zero_iff_nullclines (p : MorrisLecarNeuron)
    (hCm : p.Cm ≠ 0) (hφ : p.φ ≠ 0) (hgK : p.gK ≠ 0) {x : Fin 2 → ℝ} (hv : x 0 ≠ p.EK) :
    morrisLecarF p x = 0 ↔ x 1 = vNullcline p (x 0) ∧ x 1 = wInf p (x 0) := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, morrisLecarF_zero_eq_zero_iff_vNullcline p hCm hgK hv,
    morrisLecarF_one_eq_zero_iff p hφ]

/-- Equilibrium characterization specialized to the near-homoclinic configuration
`defaultNeuron`. -/
theorem morrisLecarF_eq_zero_iff_defaultNeuron (x : Fin 2 → ℝ) :
    morrisLecarF defaultNeuron x = 0 ↔
      x 1 = wInf defaultNeuron (x 0) ∧
        defaultNeuron.Ib - defaultNeuron.gL * (x 0 - defaultNeuron.EL) -
          defaultNeuron.gK * wInf defaultNeuron (x 0) * (x 0 - defaultNeuron.EK) -
          defaultNeuron.gCa * mInf defaultNeuron (x 0) * (x 0 - defaultNeuron.ECa) = 0 :=
  morrisLecarF_eq_zero_iff defaultNeuron defaultNeuron_valid.1 defaultNeuron_valid.2.1 x

/-! ### Explicit Jacobian matrix and Fréchet derivative -/

/-- Explicit $2 \times 2$ Jacobian matrix $DF(x)$ of the planar Morris–Lecar vector field. -/
noncomputable def morrisLecarJacobian (p : MorrisLecarNeuron) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 =>
        (-p.gL - p.gK * x 1 - p.gCa * mInf p (x 0) -
          p.gCa * mInfDeriv p (x 0) * (x 0 - p.ECa)) / p.Cm
    | 0, 1 => -(p.gK * (x 0 - p.EK)) / p.Cm
    | 1, 0 =>
        p.φ * (wInfDeriv p (x 0) * rateLambda p (x 0) +
          (wInf p (x 0) - x 1) * rateLambdaDeriv p (x 0))
    | 1, 1 => -(p.φ * rateLambda p (x 0))

@[simp]
theorem morrisLecarJacobian_zero_zero (p : MorrisLecarNeuron) (x : Fin 2 → ℝ) :
    morrisLecarJacobian p x 0 0 =
      (-p.gL - p.gK * x 1 - p.gCa * mInf p (x 0) -
        p.gCa * mInfDeriv p (x 0) * (x 0 - p.ECa)) / p.Cm :=
  rfl

@[simp]
theorem morrisLecarJacobian_zero_one (p : MorrisLecarNeuron) (x : Fin 2 → ℝ) :
    morrisLecarJacobian p x 0 1 = -(p.gK * (x 0 - p.EK)) / p.Cm :=
  rfl

@[simp]
theorem morrisLecarJacobian_one_zero (p : MorrisLecarNeuron) (x : Fin 2 → ℝ) :
    morrisLecarJacobian p x 1 0 =
      p.φ * (wInfDeriv p (x 0) * rateLambda p (x 0) +
        (wInf p (x 0) - x 1) * rateLambdaDeriv p (x 0)) :=
  rfl

@[simp]
theorem morrisLecarJacobian_one_one (p : MorrisLecarNeuron) (x : Fin 2 → ℝ) :
    morrisLecarJacobian p x 1 1 = -(p.φ * rateLambda p (x 0)) :=
  rfl

private lemma hasFDerivAt_proj_zero (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt

private lemma hasFDerivAt_proj_one (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt

private lemma hasFDerivAt_comp_proj_zero {g : ℝ → ℝ} {d : ℝ} (x : Fin 2 → ℝ)
    (hg : HasDerivAt g d (x 0)) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ g (y 0))
      (d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) x := by
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  have h := hg.hasFDerivAt.comp x (hasFDerivAt_proj_zero x)
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ d).comp proj0 = d • proj0 := by
    ext hvec
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, mul_comm]
  rwa [heq] at h

/-- The Fréchet derivative of `morrisLecarF p` at `x` is the continuous linear map induced by
`morrisLecarJacobian p x`. -/
theorem hasFDerivAt_morrisLecarF (p : MorrisLecarNeuron)
    (hCm : p.Cm ≠ 0) (hV₂ : p.V₂ ≠ 0) (hV₄ : p.V₄ ≠ 0) (x : Fin 2 → ℝ) :
    HasFDerivAt (morrisLecarF p)
      (LinearMap.toContinuousLinearMap (morrisLecarJacobian p x).toLin') x := by
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) proj0 x := hasFDerivAt_proj_zero x
  have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) proj1 x := hasFDerivAt_proj_one x
  have hm := hasFDerivAt_comp_proj_zero x (hasDerivAt_mInf p hV₂ (x 0))
  have hw := hasFDerivAt_comp_proj_zero x (hasDerivAt_wInf p hV₄ (x 0))
  have hlam := hasFDerivAt_comp_proj_zero x (hasDerivAt_rateLambda p hV₄ (x 0))
  have hcomp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ morrisLecarF p y 0)
      (morrisLecarJacobian p x 0 0 • proj0 + morrisLecarJacobian p x 0 1 • proj1) x := by
    have hL : HasFDerivAt (fun y : Fin 2 → ℝ ↦ p.gL * (y 0 - p.EL)) (p.gL • proj0) x := by
      simpa using (hp0.sub_const p.EL).const_mul p.gL
    have hK : HasFDerivAt (fun y : Fin 2 → ℝ ↦ p.gK * y 1 * (y 0 - p.EK))
        ((p.gK * x 1) • proj0 + (p.gK * (x 0 - p.EK)) • proj1) x := by
      have h := (hp1.const_mul p.gK).mul (hp0.sub_const p.EK)
      have heq : (p.gK * x 1) • proj0 + (x 0 - p.EK) • p.gK • proj1 =
          (p.gK * x 1) • proj0 + (p.gK * (x 0 - p.EK)) • proj1 := by
        ext hvec
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      rwa [heq] at h
    have hCa : HasFDerivAt (fun y : Fin 2 → ℝ ↦ p.gCa * mInf p (y 0) * (y 0 - p.ECa))
        ((p.gCa * mInf p (x 0) + p.gCa * mInfDeriv p (x 0) * (x 0 - p.ECa)) • proj0) x := by
      have h := (hm.const_mul p.gCa).mul (hp0.sub_const p.ECa)
      have heq : (p.gCa * mInf p (x 0)) • proj0 +
            (x 0 - p.ECa) • p.gCa • mInfDeriv p (x 0) • proj0 =
          (p.gCa * mInf p (x 0) + p.gCa * mInfDeriv p (x 0) * (x 0 - p.ECa)) • proj0 := by
        ext hvec
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      rwa [heq] at h
    have hdiv := ((((hasFDerivAt_const p.Ib x).sub hL).sub hK).sub hCa).mul_const p.Cm⁻¹
    have hlin :
        p.Cm⁻¹ •
          ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - p.gL • proj0 -
            ((p.gK * x 1) • proj0 + (p.gK * (x 0 - p.EK)) • proj1) -
            (p.gCa * mInf p (x 0) + p.gCa * mInfDeriv p (x 0) * (x 0 - p.ECa)) • proj0) =
        morrisLecarJacobian p x 0 0 • proj0 + morrisLecarJacobian p x 0 1 • proj1 := by
      ext hvec
      simp only [smul_apply, sub_apply, add_apply, zero_apply, smul_eq_mul,
        morrisLecarJacobian_zero_zero, morrisLecarJacobian_zero_one]
      field_simp [hCm]
      ring
    rw [hlin] at hdiv
    exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [morrisLecarF_zero, div_eq_mul_inv, Pi.sub_apply])
  have hcomp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ morrisLecarF p y 1)
      (morrisLecarJacobian p x 1 0 • proj0 + morrisLecarJacobian p x 1 1 • proj1) x := by
    have h := ((hw.sub hp1).const_mul p.φ).mul hlam
    have hlin :
        (p.φ * (wInf p (x 0) - x 1)) • rateLambdaDeriv p (x 0) • proj0 +
          rateLambda p (x 0) • p.φ • (wInfDeriv p (x 0) • proj0 - proj1) =
        morrisLecarJacobian p x 1 0 • proj0 + morrisLecarJacobian p x 1 1 • proj1 := by
      ext hvec
      simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, morrisLecarJacobian_one_zero,
        morrisLecarJacobian_one_one]
      ring
    rw [show (fun y : Fin 2 → ℝ ↦ wInf p (y 0)) - (fun y : Fin 2 → ℝ ↦ y 1) =
      fun y : Fin 2 → ℝ ↦ wInf p (y 0) - y 1 from rfl] at h
    rw [hlin] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [morrisLecarF_one, Pi.mul_apply])
  have hpi : HasFDerivAt (morrisLecarF p)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        morrisLecarJacobian p x i 0 • proj0 + morrisLecarJacobian p x i 1 • proj1) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hcomp0
    · exact hcomp1
  have hmat :
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        morrisLecarJacobian p x i 0 • proj0 + morrisLecarJacobian p x i 1 • proj1) =
      LinearMap.toContinuousLinearMap (morrisLecarJacobian p x).toLin' := by
    ext hvec i
    fin_cases i <;>
      simp [proj0, proj1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        smul_eq_mul]
  rwa [hmat] at hpi

/-- Explicit formula for `fderiv ℝ (morrisLecarF p) x` when $C_m \ne 0$, $V_2 \ne 0$, and
$V_4 \ne 0$. -/
theorem fderiv_morrisLecarF (p : MorrisLecarNeuron)
    (hCm : p.Cm ≠ 0) (hV₂ : p.V₂ ≠ 0) (hV₄ : p.V₄ ≠ 0) (x : Fin 2 → ℝ) :
    fderiv ℝ (morrisLecarF p) x =
      LinearMap.toContinuousLinearMap (morrisLecarJacobian p x).toLin' :=
  (hasFDerivAt_morrisLecarF p hCm hV₂ hV₄ x).fderiv

/-- Global Fréchet differentiability of `morrisLecarF p` when $C_m \ne 0$, $V_2 \ne 0$, and
$V_4 \ne 0$. -/
theorem differentiable_morrisLecarF (p : MorrisLecarNeuron)
    (hCm : p.Cm ≠ 0) (hV₂ : p.V₂ ≠ 0) (hV₄ : p.V₄ ≠ 0) :
    Differentiable ℝ (morrisLecarF p) :=
  fun x ↦ (hasFDerivAt_morrisLecarF p hCm hV₂ hV₄ x).differentiableAt

/-- For the near-homoclinic configuration `defaultNeuron`, `morrisLecarF defaultNeuron` has
Fréchet derivative `morrisLecarJacobian defaultNeuron x` at every state `x`. -/
theorem hasFDerivAt_morrisLecarF_defaultNeuron (x : Fin 2 → ℝ) :
    HasFDerivAt (morrisLecarF defaultNeuron)
      (LinearMap.toContinuousLinearMap (morrisLecarJacobian defaultNeuron x).toLin') x :=
  have ⟨hCm, _, hV₂, hV₄⟩ := defaultNeuron_valid
  hasFDerivAt_morrisLecarF defaultNeuron hCm hV₂.ne' hV₄.ne' x

/-- Global Fréchet differentiability of `morrisLecarF defaultNeuron`. -/
theorem differentiable_morrisLecarF_defaultNeuron :
    Differentiable ℝ (morrisLecarF defaultNeuron) :=
  fun x ↦ (hasFDerivAt_morrisLecarF_defaultNeuron x).differentiableAt

end Papers.arxiv_2310_02725.MorrisLecar
