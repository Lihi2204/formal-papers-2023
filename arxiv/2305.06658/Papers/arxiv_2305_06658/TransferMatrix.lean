module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke S. Baker, Sachin Shivakumar, Dieter Armbruster, Rodrigo B. Platte, and Anatoly Zlotnik,
"Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks",
arXiv:2305.06658 (v6), https://arxiv.org/abs/2305.06658. Original paper copyright
(c) 2023-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_06658/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Single-Pipe Gas Flow PDEs, Transfer Matrix, and Pole Analysis

This module formalizes the single-pipeline PDE models, Darcy-Weisbach friction linearization,
Laplace-domain boundary propagation, $2 \times 2$ input-to-output transfer matrix, and closed-form
transfer-matrix poles from Section 2 and Section 6.2 of Baker, Shivakumar, Armbruster, Platte, and
Zlotnik, *Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks*
(`arXiv:2305.06658v6`).

## Main declarations

* `GasNetwork.PipeParams`, `GasNetwork.PipeParams.area`, `GasNetwork.PipeParams.darcyCoeff`,
  `GasNetwork.fig1ShortPipe`: physical pipeline parameters and the 5 km benchmark pipe of Figure 1.
* `GasNetwork.IsIsothermalEulerSolution`, `GasNetwork.darcyFriction`,
  `GasNetwork.IsSimplifiedPipeSolution`, `GasNetwork.steadyPipeDensity`,
  `GasNetwork.isSimplifiedPipeSolution_steadyPipeDensity`: isothermal Euler and simplified pipe
  PDEs, with steady-state profiles verified on `fig1ShortPipe`.
* `GasNetwork.pipeJacobianAlpha`, `GasNetwork.pipeJacobianBeta`, `GasNetwork.paperAlphaFormula`,
  `GasNetwork.hasDerivAt_mul_abs`, `GasNetwork.hasFDerivAt_darcyFriction`,
  `GasNetwork.paperAlphaFormula_ne_deriv_darcyFriction_fig1`: exact Fréchet and partial derivatives
  of Darcy-Weisbach friction for all real fluxes and positive densities.
* `GasNetwork.IsLinearFreqDomainSolution`, `GasNetwork.seriesImpedance`, `GasNetwork.complexSqrt`,
  `GasNetwork.complexSqrt_sq`, `GasNetwork.propFactor`, `GasNetwork.propFactorPlus`,
  `GasNetwork.propFactorMinus`, `GasNetwork.boundary_eval_of_isLinearFreqDomainSolution`,
  `GasNetwork.isLinearFreqDomainSolution_linearFreqSol`: frequency-domain linearized ODEs,
  series impedance, propagation factors, and existence, uniqueness, and boundary propagation.
* `GasNetwork.pipeTransferMatrix`, `GasNetwork.boundary_vec_eq_pipeTransferMatrix_mulVec`,
  `GasNetwork.charImpedance`, `GasNetwork.pipeTransferMatrix_alpha_zero_eq`: $2 \times 2$
  input-to-output transfer matrix and its hyperbolic reduction when $\alpha = 0$.
* `GasNetwork.pipeTransferPole`, `GasNetwork.cosh_mul_propFactor_eq_zero_iff`,
  `GasNetwork.re_pipeTransferPole_neg`, `GasNetwork.re_pipeTransferPole_eq_neg_half_of_le`,
  `GasNetwork.tendsto_re_pipeTransferPole`, `GasNetwork.transferGainMag`,
  `GasNetwork.transferGainPhase`, `GasNetwork.AreFreqApproxEquiv`: closed-form transfer-matrix
  poles, left-half-plane stability, $-\beta / 2$ asymptote, and frequency-response equivalence.

## Source correspondence

* Section 2 (`sec:pipe_flow`), `\eqref{eq:gaspde0}`, `\eqref{eq:simplified}`:
  `GasNetwork.IsIsothermalEulerSolution`, `GasNetwork.darcyFriction`,
  `GasNetwork.IsSimplifiedPipeSolution`, `GasNetwork.steadyPipeDensity`.
* Section 2.2 (`sec:transfer_matrix`), Figure 1 (`fig:magG`), `\eqref{eq:linear_dyn}`,
  `\eqref{eq:alpha_beta}`, `\eqref{eq:transfer_rep}`, `\eqref{eq:transfer_matrix}`, Eq. (6):
  `GasNetwork.fig1ShortPipe`, `GasNetwork.IsLinearFreqDomainSolution`,
  `GasNetwork.pipeJacobianAlpha`, `GasNetwork.pipeJacobianBeta`, `GasNetwork.seriesImpedance`,
  `GasNetwork.boundary_eval_of_isLinearFreqDomainSolution`, `GasNetwork.pipeTransferMatrix`,
  `GasNetwork.pipeTransferMatrix_alpha_zero_eq`, `GasNetwork.AreFreqApproxEquiv`.
* Section 6.2 (`Poles of the Pipeline Transfer Matrix`), `\eqref{eq:poles}`:
  `GasNetwork.pipeTransferPole`, `GasNetwork.cosh_mul_propFactor_eq_zero_iff`,
  `GasNetwork.re_pipeTransferPole_neg`, `GasNetwork.tendsto_re_pipeTransferPole`.

## Formalization notes

* **Density Jacobian exponent in `\eqref{eq:alpha_beta}`**: `\eqref{eq:alpha_beta}` prints
  $\alpha = \lambda \overline{\varphi} |\overline{\varphi}| / (2 D \overline{\rho})$
  (`GasNetwork.paperAlphaFormula`), whereas differentiating
  $-\frac{\lambda}{2 D} \frac{\varphi |\varphi|}{\rho}$ with respect to $\rho$ gives
  $\alpha = \lambda \overline{\varphi} |\overline{\varphi}| / (2 D \overline{\rho}^2)$
  (`GasNetwork.pipeJacobianAlpha`, `GasNetwork.paperAlphaFormula_ne_deriv_darcyFriction_fig1`).
* **Series impedance sign in Section 2.2 prose**: Section 2.2 prose writes
  $z(s) = \delta s - \beta$ (`GasNetwork.paperSeriesImpedance`), whereas solving
  `\eqref{eq:linear_dyn2}` and obtaining left-half-plane poles in `\eqref{eq:poles}` requires
  $z(s) = \delta s + \beta$ (`GasNetwork.seriesImpedance`,
  `GasNetwork.paperSeriesImpedance_counterexample_fig1`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2305_06658

namespace GasNetwork

/-! ### 1. Pipeline geometry, Darcy-Weisbach constants, and Figure 1 benchmark pipe -/

/-- Physical parameters of a horizontal cylindrical gas pipeline: axial length `length`, internal
diameter `diameter`, Darcy-Weisbach friction factor `friction`, and isothermal sound speed
`soundSpeed`, all strictly positive. -/
@[ext]
structure PipeParams where
  /-- Axial length $\ell$ of the pipeline (m). -/
  length : ℝ
  /-- Internal diameter $D$ of the pipeline (m). -/
  diameter : ℝ
  /-- Dimensionless Darcy-Weisbach turbulent friction factor $\lambda$. -/
  friction : ℝ
  /-- Constant isothermal sound speed $\sigma$ of the gas (m/s). -/
  soundSpeed : ℝ
  /-- Positivity of pipeline axial length $0 < \ell$. -/
  length_pos : 0 < length
  /-- Positivity of internal pipe diameter $0 < D$. -/
  diameter_pos : 0 < diameter
  /-- Positivity of Darcy-Weisbach friction factor $0 < \lambda$. -/
  friction_pos : 0 < friction
  /-- Positivity of isothermal sound speed $0 < \sigma$. -/
  soundSpeed_pos : 0 < soundSpeed

/-- Cross-sectional area $\chi = \pi D^2 / 4$ of a cylindrical pipeline. -/
noncomputable def PipeParams.area (P : PipeParams) : ℝ := Real.pi * P.diameter ^ 2 / 4
theorem PipeParams.area_def (P : PipeParams) : P.area = Real.pi * P.diameter ^ 2 / 4 := rfl
@[simp, grind =] theorem PipeParams.area_eq (P : PipeParams) :
    P.area = Real.pi * P.diameter ^ 2 / 4 := rfl

/-- Cross-sectional area of a pipeline is strictly positive. -/
theorem PipeParams.area_pos (P : PipeParams) : 0 < P.area := by
  rw [PipeParams.area_def]; have := Real.pi_pos; have := P.diameter_pos; positivity

/-- Darcy-Weisbach momentum-loss coefficient $\lambda / (2 D)$ of a pipeline. -/
noncomputable def PipeParams.darcyCoeff (P : PipeParams) : ℝ := P.friction / (2 * P.diameter)
theorem PipeParams.darcyCoeff_def (P : PipeParams) :
    P.darcyCoeff = P.friction / (2 * P.diameter) := rfl

/-- The Darcy-Weisbach coefficient $\lambda / (2 D)$ is strictly positive. -/
theorem PipeParams.darcyCoeff_pos (P : PipeParams) : 0 < P.darcyCoeff := by
  rw [PipeParams.darcyCoeff_def]; have := P.friction_pos; have := P.diameter_pos; positivity

/-- Concrete 5 km benchmark pipeline from Figure 1 ($\ell = 5000\text{ m}$, $D = 0.5\text{ m}$,
$\lambda = 0.011$, $\sigma = 377\text{ m/s}$). -/
noncomputable def fig1ShortPipe : PipeParams :=
  ⟨5000, 1 / 2, 11 / 1000, 377, by norm_num, by norm_num, by norm_num, by norm_num⟩
@[simp, grind =] theorem fig1ShortPipe_length : fig1ShortPipe.length = 5000 := rfl
@[simp, grind =] theorem fig1ShortPipe_diameter : fig1ShortPipe.diameter = 1 / 2 := rfl
@[simp, grind =] theorem fig1ShortPipe_friction : fig1ShortPipe.friction = 11 / 1000 := rfl
@[simp, grind =] theorem fig1ShortPipe_soundSpeed : fig1ShortPipe.soundSpeed = 377 := rfl

/-! ### 2. Isothermal Euler PDEs, simplified pipe PDEs, and steady-state profiles -/

/-- Classical subsonic positive-density solution $(\rho, v)$ on $[0, T] \times [0, \ell]$ of the
one-dimensional isothermal Euler equations $\partial_t \rho + \partial_x (\rho v) = 0$ and
$\partial_t (\rho v) + \partial_x (\sigma^2 \rho + v^2 \rho) = -\frac{\lambda}{2 D} \rho v |v|$,
with explicit differentiability guards on every partial derivative. -/
def IsIsothermalEulerSolution (P : PipeParams) (T : ℝ) (ρ v : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ T ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 P.length,
    0 < ρ t x ∧ |v t x| < P.soundSpeed ∧
    DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun y ↦ ρ t y * v t y) x ∧
    DifferentiableAt ℝ (fun s ↦ ρ s x * v s x) t ∧
    DifferentiableAt ℝ (fun y ↦ P.soundSpeed ^ 2 * ρ t y + v t y ^ 2 * ρ t y) x ∧
    deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ ρ t y * v t y) x = 0 ∧
    deriv (fun s ↦ ρ s x * v s x) t +
      deriv (fun y ↦ P.soundSpeed ^ 2 * ρ t y + v t y ^ 2 * ρ t y) x =
        -(P.friction / (2 * P.diameter)) * ρ t x * v t x * |v t x|
theorem isIsothermalEulerSolution_def (P : PipeParams) (T : ℝ) (ρ v : ℝ → ℝ → ℝ) :
    IsIsothermalEulerSolution P T ρ v ↔ 0 ≤ T ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 P.length,
      0 < ρ t x ∧ |v t x| < P.soundSpeed ∧
      DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun y ↦ ρ t y * v t y) x ∧
      DifferentiableAt ℝ (fun s ↦ ρ s x * v s x) t ∧
      DifferentiableAt ℝ (fun y ↦ P.soundSpeed ^ 2 * ρ t y + v t y ^ 2 * ρ t y) x ∧
      deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ ρ t y * v t y) x = 0 ∧
      deriv (fun s ↦ ρ s x * v s x) t +
        deriv (fun y ↦ P.soundSpeed ^ 2 * ρ t y + v t y ^ 2 * ρ t y) x =
          -(P.friction / (2 * P.diameter)) * ρ t x * v t x * |v t x| := Iff.rfl
@[simp, grind =] theorem isIsothermalEulerSolution_iff (P : PipeParams) (T : ℝ) (ρ v : ℝ → ℝ → ℝ) :
    IsIsothermalEulerSolution P T ρ v ↔ 0 ≤ T ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 P.length,
      0 < ρ t x ∧ |v t x| < P.soundSpeed ∧
      DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun y ↦ ρ t y * v t y) x ∧
      DifferentiableAt ℝ (fun s ↦ ρ s x * v s x) t ∧
      DifferentiableAt ℝ (fun y ↦ P.soundSpeed ^ 2 * ρ t y + v t y ^ 2 * ρ t y) x ∧
      deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ ρ t y * v t y) x = 0 ∧
      deriv (fun s ↦ ρ s x * v s x) t +
        deriv (fun y ↦ P.soundSpeed ^ 2 * ρ t y + v t y ^ 2 * ρ t y) x =
          -(P.friction / (2 * P.diameter)) * ρ t x * v t x * |v t x| := Iff.rfl

/-- Any uniform positive-density zero-velocity state solves `IsIsothermalEulerSolution`. -/
theorem isIsothermalEulerSolution_const_zero_vel (P : PipeParams) {T ρ₀ : ℝ} (hT : 0 ≤ T)
    (hρ₀ : 0 < ρ₀) : IsIsothermalEulerSolution P T (fun _ _ ↦ ρ₀) (fun _ _ ↦ 0) :=
  ⟨hT, fun _ _ _ _ ↦ ⟨hρ₀, by simpa using P.soundSpeed_pos, differentiableAt_const ρ₀,
    by simp, by simp, by simp, by simp, by simp⟩⟩

/-- Nonlinear Darcy-Weisbach friction source $-\frac{\lambda}{2 D} \frac{\varphi |\varphi|}{\rho}$
in density $\rho$ and mass flux $\varphi$. -/
noncomputable def darcyFriction (P : PipeParams) (ρ φ : ℝ) : ℝ :=
  -(P.friction / (2 * P.diameter)) * (φ * |φ| / ρ)
theorem darcyFriction_def (P : PipeParams) (ρ φ : ℝ) :
    darcyFriction P ρ φ = -(P.friction / (2 * P.diameter)) * (φ * |φ| / ρ) := rfl
@[simp, grind =] theorem darcyFriction_zero_right (P : PipeParams) (ρ : ℝ) :
    darcyFriction P ρ 0 = 0 := by simp [darcyFriction_def]
@[simp, grind =] theorem darcyFriction_zero_left (P : PipeParams) (φ : ℝ) :
    darcyFriction P 0 φ = 0 := by simp [darcyFriction_def]
@[simp, grind =] theorem darcyFriction_neg_right (P : PipeParams) (ρ φ : ℝ) :
    darcyFriction P ρ (-φ) = -darcyFriction P ρ φ := by
  rw [darcyFriction_def, darcyFriction_def, abs_neg]; ring

/-- Classical positive-density solution $(\rho, \varphi)$ on $[0, T] \times [0, \ell]$ of the
simplified pipeline PDEs $\partial_t \rho + \partial_x \varphi = 0$ and
$\delta \partial_t \varphi + \sigma^2 \partial_x \rho = -\frac{\lambda}{2 D}
\frac{\varphi |\varphi|}{\rho}$, with explicit differentiability guards. -/
def IsSimplifiedPipeSolution (P : PipeParams) (δ T : ℝ) (ρ φ : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ T ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 P.length,
    0 < ρ t x ∧ DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun y ↦ φ t y) x ∧
    (δ = 0 ∨ DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧ DifferentiableAt ℝ (fun y ↦ ρ t y) x ∧
    deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ φ t y) x = 0 ∧
    δ * deriv (fun s ↦ φ s x) t + P.soundSpeed ^ 2 * deriv (fun y ↦ ρ t y) x =
      darcyFriction P (ρ t x) (φ t x)
theorem isSimplifiedPipeSolution_def (P : PipeParams) (δ T : ℝ) (ρ φ : ℝ → ℝ → ℝ) :
    IsSimplifiedPipeSolution P δ T ρ φ ↔ 0 ≤ T ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 P.length,
      0 < ρ t x ∧ DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun y ↦ φ t y) x ∧
      (δ = 0 ∨ DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧ DifferentiableAt ℝ (fun y ↦ ρ t y) x ∧
      deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ φ t y) x = 0 ∧
      δ * deriv (fun s ↦ φ s x) t + P.soundSpeed ^ 2 * deriv (fun y ↦ ρ t y) x =
        darcyFriction P (ρ t x) (φ t x) := Iff.rfl
@[simp, grind =] theorem isSimplifiedPipeSolution_iff (P : PipeParams) (δ T : ℝ)
    (ρ φ : ℝ → ℝ → ℝ) : IsSimplifiedPipeSolution P δ T ρ φ ↔
      0 ≤ T ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 P.length,
        0 < ρ t x ∧ DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧ DifferentiableAt ℝ (fun y ↦ φ t y) x ∧
        (δ = 0 ∨ DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧ DifferentiableAt ℝ (fun y ↦ ρ t y) x ∧
        deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ φ t y) x = 0 ∧
        δ * deriv (fun s ↦ φ s x) t + P.soundSpeed ^ 2 * deriv (fun y ↦ ρ t y) x =
          darcyFriction P (ρ t x) (φ t x) := Iff.rfl

/-- Exact steady-state axial density profile
$\rho(x) = \sqrt{\rho_0^2 - \frac{\lambda \varphi_0 |\varphi_0|}{\sigma^2 D} x}$ along a single
pipe with inlet density $\rho_0$ and constant mass flux $\varphi_0$. -/
noncomputable def steadyPipeDensity (P : PipeParams) (ρ₀ φ₀ x : ℝ) : ℝ :=
  Real.sqrt (ρ₀ ^ 2 - (P.friction * φ₀ * |φ₀| / (P.soundSpeed ^ 2 * P.diameter)) * x)
theorem steadyPipeDensity_def (P : PipeParams) (ρ₀ φ₀ x : ℝ) :
    steadyPipeDensity P ρ₀ φ₀ x =
      Real.sqrt (ρ₀ ^ 2 - (P.friction * φ₀ * |φ₀| / (P.soundSpeed ^ 2 * P.diameter)) * x) := rfl

/-- Spatial derivative of `steadyPipeDensity` where the steady-state radicand is positive. -/
theorem hasDerivAt_steadyPipeDensity (P : PipeParams) (ρ₀ φ₀ x : ℝ)
    (hx : 0 < ρ₀ ^ 2 - (P.friction * φ₀ * |φ₀| / (P.soundSpeed ^ 2 * P.diameter)) * x) :
    HasDerivAt (steadyPipeDensity P ρ₀ φ₀)
      (-(P.friction * φ₀ * |φ₀| / (P.soundSpeed ^ 2 * P.diameter)) /
        (2 * steadyPipeDensity P ρ₀ φ₀ x)) x := by
  let c : ℝ := P.friction * φ₀ * |φ₀| / (P.soundSpeed ^ 2 * P.diameter)
  exact ((((hasDerivAt_id x).const_mul c).const_sub (ρ₀ ^ 2)).congr_deriv (by ring)).sqrt hx.ne'

/-- Whenever the steady-state radicand remains strictly positive across $[0, \ell]$, the
stationary profile $(\mathrm{steadyPipeDensity}\;x, \varphi_0)$ solves `IsSimplifiedPipeSolution`
for every $\delta \in \mathbb{R}$ and $T \ge 0$. -/
theorem isSimplifiedPipeSolution_steadyPipeDensity (P : PipeParams) (δ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (ρ₀ φ₀ : ℝ) (hpos : ∀ x ∈ Set.Icc 0 P.length,
      0 < ρ₀ ^ 2 - (P.friction * φ₀ * |φ₀| / (P.soundSpeed ^ 2 * P.diameter)) * x) :
    IsSimplifiedPipeSolution P δ T (fun _ x ↦ steadyPipeDensity P ρ₀ φ₀ x) (fun _ _ ↦ φ₀) := by
  refine ⟨hT, fun _ _ x hx ↦ ?_⟩
  have hρpos : 0 < steadyPipeDensity P ρ₀ φ₀ x := Real.sqrt_pos.mpr (hpos x hx)
  have hderivx := hasDerivAt_steadyPipeDensity P ρ₀ φ₀ x (hpos x hx)
  refine ⟨hρpos, differentiableAt_const _, differentiableAt_const _,
    Or.inr (differentiableAt_const _), hderivx.differentiableAt, by simp, ?_⟩
  rw [deriv_const, mul_zero, zero_add, hderivx.deriv, darcyFriction_def]
  have hσ := P.soundSpeed_pos.ne'; have hD := P.diameter_pos.ne'; have hρ0 := hρpos.ne'
  field_simp

private lemma fig1ShortPipe_steady_radicand_gt_900 {x : ℝ}
    (hx : x ∈ Set.Icc 0 fig1ShortPipe.length) :
    900 < (35 : ℝ) ^ 2 - (fig1ShortPipe.friction * 300 * |(300 : ℝ)| /
      (fig1ShortPipe.soundSpeed ^ 2 * fig1ShortPipe.diameter)) * x := by
  rcases hx with ⟨_, hx1⟩
  simp only [fig1ShortPipe_length, fig1ShortPipe_friction, fig1ShortPipe_soundSpeed,
    fig1ShortPipe_diameter] at hx1 ⊢
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 300)]; nlinarith

/-- On `fig1ShortPipe` with $\rho_0 = 35$ and $\varphi_0 = 300$, the steady-state profile has
positive radicand, solves `IsSimplifiedPipeSolution` for every $\delta \in \mathbb{R}$ and
$T \ge 0$, and satisfies the subsonic condition $|\varphi_0 / \rho(x)| < \sigma$ on $[0, \ell]$. -/
theorem fig1ShortPipe_steady_isSimplified_and_subsonic (δ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∀ x ∈ Set.Icc 0 fig1ShortPipe.length,
      0 < (35 : ℝ) ^ 2 - (fig1ShortPipe.friction * 300 * |(300 : ℝ)| /
        (fig1ShortPipe.soundSpeed ^ 2 * fig1ShortPipe.diameter)) * x) ∧
    IsSimplifiedPipeSolution fig1ShortPipe δ T
      (fun _ x ↦ steadyPipeDensity fig1ShortPipe 35 300 x) (fun _ _ ↦ 300) ∧
    ∀ x ∈ Set.Icc 0 fig1ShortPipe.length,
      |300 / steadyPipeDensity fig1ShortPipe 35 300 x| < fig1ShortPipe.soundSpeed := by
  have hrad : ∀ x ∈ Set.Icc 0 fig1ShortPipe.length,
      0 < (35 : ℝ) ^ 2 - (fig1ShortPipe.friction * 300 * |(300 : ℝ)| /
        (fig1ShortPipe.soundSpeed ^ 2 * fig1ShortPipe.diameter)) * x :=
    fun _ hx ↦ lt_trans (by norm_num : (0 : ℝ) < 900) (fig1ShortPipe_steady_radicand_gt_900 hx)
  refine ⟨hrad, isSimplifiedPipeSolution_steadyPipeDensity fig1ShortPipe δ hT 35 300 hrad,
    fun x hx ↦ ?_⟩
  have hgt900 := fig1ShortPipe_steady_radicand_gt_900 hx
  have hρ_gt_30 : 30 < steadyPipeDensity fig1ShortPipe 35 300 x := by
    rw [steadyPipeDensity_def, Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 30)]; linarith
  have hρ_pos : 0 < steadyPipeDensity fig1ShortPipe 35 300 x := by linarith
  rw [abs_of_pos (div_pos (by norm_num) hρ_pos), fig1ShortPipe_soundSpeed, div_lt_iff₀ hρ_pos]
  linarith

/-! ### 3. Exact Jacobian of Darcy-Weisbach friction and `\eqref{eq:alpha_beta}` discrepancy -/

/-- Exact density-sensitivity Jacobian parameter
$\alpha = \frac{\lambda \overline{\varphi} |\overline{\varphi}|}{2 D \overline{\rho}^2}$. -/
noncomputable def pipeJacobianAlpha (P : PipeParams) (ρBar φBar : ℝ) : ℝ :=
  P.friction * φBar * |φBar| / (2 * P.diameter * ρBar ^ 2)
theorem pipeJacobianAlpha_def (P : PipeParams) (ρBar φBar : ℝ) :
    pipeJacobianAlpha P ρBar φBar = P.friction * φBar * |φBar| / (2 * P.diameter * ρBar ^ 2) := rfl

/-- Exact flux-sensitivity Jacobian magnitude
$\beta = \frac{\lambda |\overline{\varphi}|}{D \overline{\rho}}$. -/
noncomputable def pipeJacobianBeta (P : PipeParams) (ρBar φBar : ℝ) : ℝ :=
  P.friction * |φBar| / (P.diameter * ρBar)
theorem pipeJacobianBeta_def (P : PipeParams) (ρBar φBar : ℝ) :
    pipeJacobianBeta P ρBar φBar = P.friction * |φBar| / (P.diameter * ρBar) := rfl

/-- Whenever $\overline{\rho} > 0$ and $\overline{\varphi} \ne 0$, $\beta > 0$. -/
theorem pipeJacobianBeta_pos (P : PipeParams) {ρBar φBar : ℝ} (hρ : 0 < ρBar) (hφ : φBar ≠ 0) :
    0 < pipeJacobianBeta P ρBar φBar := by
  rw [pipeJacobianBeta_def]
  have := P.friction_pos; have := P.diameter_pos; have := abs_pos.mpr hφ; positivity

/-- Literal formula $\frac{\lambda \overline{\varphi} |\overline{\varphi}|}{2 D \overline{\rho}}$
printed for $\alpha$ in `\eqref{eq:alpha_beta}`. -/
noncomputable def paperAlphaFormula (P : PipeParams) (ρBar φBar : ℝ) : ℝ :=
  P.friction * φBar * |φBar| / (2 * P.diameter * ρBar)
theorem paperAlphaFormula_def (P : PipeParams) (ρBar φBar : ℝ) :
    paperAlphaFormula P ρBar φBar = P.friction * φBar * |φBar| / (2 * P.diameter * ρBar) := rfl

/-- The function $u \mapsto u |u|$ is differentiable at every $\varphi \in \mathbb{R}$ (including
$\varphi = 0$) with derivative $2 |\varphi|$. -/
theorem hasDerivAt_mul_abs (φ : ℝ) : HasDerivAt (fun u : ℝ ↦ u * |u|) (2 * |φ|) φ := by
  rcases lt_trichotomy φ 0 with hneg | rfl | hpos
  · have heq : (fun u : ℝ ↦ u * |u|) =ᶠ[nhds φ] fun u : ℝ ↦ -(u ^ 2) := by
      filter_upwards [Iio_mem_nhds hneg] with u hu; rw [abs_of_neg hu]; ring
    exact ((hasDerivAt_pow 2 φ).neg.congr_deriv
      (by rw [abs_of_neg hneg]; ring)).congr_of_eventuallyEq heq
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto]
    have hfun : (fun x' : ℝ ↦ ‖x' - 0‖⁻¹ * ‖x' * |x'| - 0 * |0| - (x' - 0) • (0 : ℝ)‖) =
        fun x' : ℝ ↦ |x'| := by
      ext x'
      simp only [sub_zero, abs_zero, mul_zero, smul_zero, Real.norm_eq_abs, abs_mul, abs_abs]
      by_cases hx : x' = 0
      · simp [hx]
      · have ha : |x'| ≠ 0 := abs_ne_zero.mpr hx; field_simp
    rw [hfun]; simpa using continuous_abs.tendsto (0 : ℝ)
  · have heq : (fun u : ℝ ↦ u * |u|) =ᶠ[nhds φ] fun u : ℝ ↦ u ^ 2 := by
      filter_upwards [Ioi_mem_nhds hpos] with u hu; rw [abs_of_pos hu]; ring
    exact ((hasDerivAt_pow 2 φ).congr_deriv
      (by rw [abs_of_pos hpos]; ring)).congr_of_eventuallyEq heq

/-- Total Fréchet derivative of `darcyFriction P` at any $(\overline{\rho}, \overline{\varphi})$
with $\overline{\rho} > 0$ and arbitrary $\overline{\varphi} \in \mathbb{R}$. -/
theorem hasFDerivAt_darcyFriction (P : PipeParams) {ρBar : ℝ} (hρ : 0 < ρBar) (φBar : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ darcyFriction P p.1 p.2)
      (pipeJacobianAlpha P ρBar φBar • ContinuousLinearMap.fst ℝ ℝ ℝ -
        pipeJacobianBeta P ρBar φBar • ContinuousLinearMap.snd ℝ ℝ ℝ) (ρBar, φBar) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -(P.friction / (2 * P.diameter)) * (p.2 * |p.2|))
      ((-(P.friction / (2 * P.diameter)) * (2 * |φBar|)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρBar, φBar) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (ρBar, φBar)
      ((hasDerivAt_mul_abs φBar).const_mul (-(P.friction / (2 * P.diameter))))
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1⁻¹)
      ((-(ρBar ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (ρBar, φBar) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (ρBar, φBar) (hasDerivAt_inv hρ.ne')
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hfn : (fun p : ℝ × ℝ ↦ darcyFriction P p.1 p.2) =
      ((fun p : ℝ × ℝ ↦ -(P.friction / (2 * P.diameter)) * (p.2 * |p.2|)) *
        fun p : ℝ × ℝ ↦ p.1⁻¹) := by ext p; simp only [Pi.mul_apply, darcyFriction_def]; ring
  rw [hfn]; refine (h1.mul h2).congr_fderiv ?_
  have hD := P.diameter_pos.ne'; have hρ0 := hρ.ne'
  ext <;> simp [pipeJacobianAlpha_def, pipeJacobianBeta_def] <;> field_simp

/-- Partial derivative of `darcyFriction` with respect to $\rho$ at any $\overline{\rho} > 0$. -/
theorem hasDerivAt_darcyFriction_rho (P : PipeParams) {ρBar : ℝ} (hρ : 0 < ρBar) (φBar : ℝ) :
    HasDerivAt (fun ρ ↦ darcyFriction P ρ φBar) (pipeJacobianAlpha P ρBar φBar) ρBar := by
  have h := (hasDerivAt_inv hρ.ne').const_mul (-(P.friction / (2 * P.diameter)) * (φBar * |φBar|))
  have hfn : (fun ρ : ℝ ↦ darcyFriction P ρ φBar) =
      fun ρ : ℝ ↦ (-(P.friction / (2 * P.diameter)) * (φBar * |φBar|)) * ρ⁻¹ := by
    ext ρ; rw [darcyFriction_def]; ring
  rw [hfn]; refine h.congr_deriv ?_
  rw [pipeJacobianAlpha_def]; have hD := P.diameter_pos.ne'; have hρ0 := hρ.ne'; field_simp

/-- Partial derivative of `darcyFriction` with respect to $\varphi$ at any $\overline{\rho} > 0$. -/
theorem hasDerivAt_darcyFriction_phi (P : PipeParams) {ρBar : ℝ} (hρ : 0 < ρBar) (φBar : ℝ) :
    HasDerivAt (fun φ ↦ darcyFriction P ρBar φ) (-pipeJacobianBeta P ρBar φBar) φBar := by
  have h := (hasDerivAt_mul_abs φBar).const_mul (-(P.friction / (2 * P.diameter)) / ρBar)
  have hfn : (fun φ : ℝ ↦ darcyFriction P ρBar φ) =
      fun φ : ℝ ↦ (-(P.friction / (2 * P.diameter)) / ρBar) * (φ * |φ|) := by
    ext φ; rw [darcyFriction_def]; ring
  rw [hfn]; refine h.congr_deriv ?_
  rw [pipeJacobianBeta_def]; have hD := P.diameter_pos.ne'; have hρ0 := hρ.ne'; field_simp

/-- On `fig1ShortPipe` with $\overline{\rho} = 35$ and $\overline{\varphi} = 300$,
`pipeJacobianAlpha` equals the exact density derivative whereas `paperAlphaFormula` disagrees. -/
theorem paperAlphaFormula_ne_deriv_darcyFriction_fig1 :
    pipeJacobianAlpha fig1ShortPipe 35 300 =
      deriv (fun ρ ↦ darcyFriction fig1ShortPipe ρ 300) 35 ∧
    paperAlphaFormula fig1ShortPipe 35 300 ≠
      deriv (fun ρ ↦ darcyFriction fig1ShortPipe ρ 300) 35 := by
  have hderiv := (hasDerivAt_darcyFriction_rho fig1ShortPipe (by norm_num : (0 : ℝ) < 35) 300).deriv
  refine ⟨hderiv.symm, ?_⟩
  rw [hderiv, paperAlphaFormula_def, pipeJacobianAlpha_def, fig1ShortPipe_friction,
    fig1ShortPipe_diameter, abs_of_pos (by norm_num : (0 : ℝ) < 300)]
  norm_num

/-! ### 4. Frequency-domain linear ODE, complex square root, and boundary propagation -/

/-- Classical solution $(P_s, \Phi_s)$ on $[0, \ell]$ of the Laplace-transformed linearized pipe
ODEs $s P + \partial_x \Phi = 0$ and $\delta s \Phi + \sigma^2 \partial_x P = \alpha P - \beta \Phi$
at frequency $s \in \mathbb{C}$, with explicit real-differentiability guards. -/
def IsLinearFreqDomainSolution (P : PipeParams) (δ α β : ℝ) (s : ℂ) (Ps Φs : ℝ → ℂ) : Prop :=
  ∀ x ∈ Set.Icc 0 P.length,
    DifferentiableAt ℝ Ps x ∧ DifferentiableAt ℝ Φs x ∧ s * Ps x + deriv Φs x = 0 ∧
    (δ : ℂ) * s * Φs x + (P.soundSpeed : ℂ) ^ 2 * deriv Ps x = (α : ℂ) * Ps x - (β : ℂ) * Φs x
theorem isLinearFreqDomainSolution_def (P : PipeParams) (δ α β : ℝ) (s : ℂ) (Ps Φs : ℝ → ℂ) :
    IsLinearFreqDomainSolution P δ α β s Ps Φs ↔ ∀ x ∈ Set.Icc 0 P.length,
      DifferentiableAt ℝ Ps x ∧ DifferentiableAt ℝ Φs x ∧ s * Ps x + deriv Φs x = 0 ∧
      (δ : ℂ) * s * Φs x + (P.soundSpeed : ℂ) ^ 2 * deriv Ps x =
        (α : ℂ) * Ps x - (β : ℂ) * Φs x := Iff.rfl
@[simp, grind =] theorem isLinearFreqDomainSolution_iff (P : PipeParams) (δ α β : ℝ) (s : ℂ)
    (Ps Φs : ℝ → ℂ) : IsLinearFreqDomainSolution P δ α β s Ps Φs ↔ ∀ x ∈ Set.Icc 0 P.length,
      DifferentiableAt ℝ Ps x ∧ DifferentiableAt ℝ Φs x ∧ s * Ps x + deriv Φs x = 0 ∧
      (δ : ℂ) * s * Φs x + (P.soundSpeed : ℂ) ^ 2 * deriv Ps x =
        (α : ℂ) * Ps x - (β : ℂ) * Φs x := Iff.rfl

/-- Repaired pipeline series impedance $z(s) = \delta s + \beta$. -/
def seriesImpedance (δ β : ℝ) (s : ℂ) : ℂ := (δ : ℂ) * s + (β : ℂ)
theorem seriesImpedance_def (δ β : ℝ) (s : ℂ) :
    seriesImpedance δ β s = (δ : ℂ) * s + (β : ℂ) := rfl
@[simp, grind =] theorem seriesImpedance_zero (δ β : ℝ) : seriesImpedance δ β 0 = (β : ℂ) := by
  simp [seriesImpedance_def]

/-- Literal series-impedance formula $\delta s - \beta$ printed in Section 2.2 prose. -/
def paperSeriesImpedance (δ β : ℝ) (s : ℂ) : ℂ := (δ : ℂ) * s - (β : ℂ)
theorem paperSeriesImpedance_def (δ β : ℝ) (s : ℂ) :
    paperSeriesImpedance δ β s = (δ : ℂ) * s - (β : ℂ) := rfl

/-- Principal-branch complex square root mapping $0 \mapsto 0$ and
$w \ne 0 \mapsto \exp(\log w / 2)$, satisfying $(\mathrm{complexSqrt}\;w)^2 = w$. -/
noncomputable def complexSqrt (w : ℂ) : ℂ :=
  by classical exact if w = 0 then 0 else Complex.exp (Complex.log w / 2)
theorem complexSqrt_def (w : ℂ) :
    complexSqrt w = by classical exact if w = 0 then 0 else Complex.exp (Complex.log w / 2) := rfl
@[simp, grind =] theorem complexSqrt_zero : complexSqrt 0 = 0 := by simp [complexSqrt]

/-- Squaring `complexSqrt w` recovers `w` unconditionally for every $w \in \mathbb{C}$. -/
@[simp, grind =] theorem complexSqrt_sq (w : ℂ) : complexSqrt w ^ 2 = w := by
  classical
  by_cases hw : w = 0
  · simp [complexSqrt, hw]
  · simp only [complexSqrt, hw, ↓reduceIte, sq, ← Complex.exp_add]
    rw [show Complex.log w / 2 + Complex.log w / 2 = Complex.log w by ring, Complex.exp_log hw]
@[simp, grind =] theorem complexSqrt_eq_zero_iff (w : ℂ) : complexSqrt w = 0 ↔ w = 0 :=
  ⟨fun h ↦ by rw [← complexSqrt_sq w, h, zero_pow two_ne_zero], fun h ↦ h ▸ complexSqrt_zero⟩

/-- On nonnegative real numbers $r \ge 0$, `complexSqrt` agrees with `Real.sqrt`. -/
theorem complexSqrt_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    complexSqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · classical
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    simp only [complexSqrt, hr0, ↓reduceIte, ← Complex.ofReal_log hr]
    rw [show ((Real.log r : ℂ) / 2) = ((Real.log r / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    congr 1; rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves,
      Real.exp_log hpos]

/-- Pipeline frequency-domain propagation factor
$\gamma(s) = \sqrt{\frac{\alpha^2}{4 \sigma^4} + \frac{s \, z(s)}{\sigma^2}}$. -/
noncomputable def propFactor (P : PipeParams) (δ α β : ℝ) (s : ℂ) : ℂ :=
  complexSqrt ((α : ℂ) ^ 2 / (4 * (P.soundSpeed : ℂ) ^ 4) +
    s * seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2)
theorem propFactor_def (P : PipeParams) (δ α β : ℝ) (s : ℂ) :
    propFactor P δ α β s = complexSqrt ((α : ℂ) ^ 2 / (4 * (P.soundSpeed : ℂ) ^ 4) +
      s * seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) := rfl

/-- Algebraic square of `propFactor P δ α β s`. -/
theorem propFactor_sq (P : PipeParams) (δ α β : ℝ) (s : ℂ) :
    propFactor P δ α β s ^ 2 = (α : ℂ) ^ 2 / (4 * (P.soundSpeed : ℂ) ^ 4) +
      s * seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2 := complexSqrt_sq _

/-- Forward spatial characteristic root $\gamma_+(s) = \frac{\alpha}{2 \sigma^2} + \gamma(s)$. -/
noncomputable def propFactorPlus (P : PipeParams) (δ α β : ℝ) (s : ℂ) : ℂ :=
  (α : ℂ) / (2 * (P.soundSpeed : ℂ) ^ 2) + propFactor P δ α β s
theorem propFactorPlus_def (P : PipeParams) (δ α β : ℝ) (s : ℂ) :
    propFactorPlus P δ α β s = (α : ℂ) / (2 * (P.soundSpeed : ℂ) ^ 2) + propFactor P δ α β s := rfl

/-- Backward spatial characteristic root $\gamma_-(s) = \frac{\alpha}{2 \sigma^2} - \gamma(s)$. -/
noncomputable def propFactorMinus (P : PipeParams) (δ α β : ℝ) (s : ℂ) : ℂ :=
  (α : ℂ) / (2 * (P.soundSpeed : ℂ) ^ 2) - propFactor P δ α β s
theorem propFactorMinus_def (P : PipeParams) (δ α β : ℝ) (s : ℂ) :
    propFactorMinus P δ α β s =
      (α : ℂ) / (2 * (P.soundSpeed : ℂ) ^ 2) - propFactor P δ α β s := rfl

/-- Sum of characteristic roots: $\gamma_+(s) + \gamma_-(s) = \alpha / \sigma^2$. -/
theorem propFactorPlus_add_propFactorMinus (P : PipeParams) (δ α β : ℝ) (s : ℂ) :
    propFactorPlus P δ α β s + propFactorMinus P δ α β s = (α : ℂ) / (P.soundSpeed : ℂ) ^ 2 := by
  rw [propFactorPlus_def, propFactorMinus_def]; ring

/-- Difference of characteristic roots: $\gamma_+(s) - \gamma_-(s) = 2 \gamma(s)$. -/
theorem propFactorPlus_sub_propFactorMinus (P : PipeParams) (δ α β : ℝ) (s : ℂ) :
    propFactorPlus P δ α β s - propFactorMinus P δ α β s = 2 * propFactor P δ α β s := by
  rw [propFactorPlus_def, propFactorMinus_def]; ring

/-- Product of characteristic roots: $\gamma_+(s) \gamma_-(s) = -s z(s) / \sigma^2$. -/
theorem propFactorPlus_mul_propFactorMinus (P : PipeParams) (δ α β : ℝ) (s : ℂ) :
    propFactorPlus P δ α β s * propFactorMinus P δ α β s =
      -(s * seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) := by
  have hσ : (P.soundSpeed : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.soundSpeed_pos.ne'
  calc
    propFactorPlus P δ α β s * propFactorMinus P δ α β s =
        ((α : ℂ) / (2 * (P.soundSpeed : ℂ) ^ 2)) ^ 2 - propFactor P δ α β s ^ 2 := by
      rw [propFactorPlus_def, propFactorMinus_def]; ring
    _ = -(s * seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) := by
      rw [propFactor_sq]; field_simp; ring

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin := (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).const_mul c
    |>.congr_deriv (mul_one c)
  exact ((Complex.hasDerivAt_exp (c * (x : ℂ))).scomp x hlin).congr_deriv (smul_eq_mul c _)

private lemma eq_of_hasDerivAt_zero_on_Icc {f : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ y ∈ Set.Icc 0 b, HasDerivAt f 0 y) : f b = f 0 := by
  have hf' : ∀ y ∈ Set.Icc 0 b, HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℂ) (Set.Icc 0 b) y :=
    fun y hy ↦ by simpa using (hf y hy).hasDerivWithinAt.hasFDerivWithinAt
  have hle := (convex_Icc (0 : ℝ) b).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hf'
    (fun _ _ ↦ by simp) ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle

private lemma eq_exp_mul_of_hasDerivAt_linear_on_Icc {g : ℝ → ℂ} {r : ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ y ∈ Set.Icc 0 b, HasDerivAt g (r * g y) y) :
    g b = Complex.exp (r * (b : ℂ)) * g 0 := by
  have heq := eq_of_hasDerivAt_zero_on_Icc (f := fun y ↦ Complex.exp (-r * (y : ℂ)) * g y) hb
    fun y hy ↦ ((hasDerivAt_cexp_mul_ofReal (-r) y).mul (hg y hy)).congr_deriv (by ring)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at heq
  rw [← heq, ← mul_assoc, ← Complex.exp_add, show r * (b : ℂ) + -r * (b : ℂ) = 0 by ring,
    Complex.exp_zero, one_mul]

private lemma linearFreq_ode_derivs {P : PipeParams} {δ α β : ℝ} {s : ℂ} {Ps Φs : ℝ → ℂ}
    (hsol : IsLinearFreqDomainSolution P δ α β s Ps Φs) {x : ℝ} (hx : x ∈ Set.Icc 0 P.length) :
    HasDerivAt Φs (-s * Ps x) x ∧
      HasDerivAt Ps (((α : ℂ) / (P.soundSpeed : ℂ) ^ 2) * Ps x -
        (seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) * Φs x) x := by
  obtain ⟨hDiffP, hDiffPhi, heq1, heq2⟩ := hsol x hx
  have hPhi' : deriv Φs x = -s * Ps x := by linear_combination heq1
  have hσ : (P.soundSpeed : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.soundSpeed_pos.ne'
  have hP_mul : (P.soundSpeed : ℂ) ^ 2 * deriv Ps x =
      (α : ℂ) * Ps x - seriesImpedance δ β s * Φs x := by
    rw [seriesImpedance_def]; linear_combination heq2
  have hP' : deriv Ps x = ((α : ℂ) / (P.soundSpeed : ℂ) ^ 2) * Ps x -
      (seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) * Φs x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hσ); rw [hP_mul]; field_simp
  exact ⟨hPhi' ▸ hDiffPhi.hasDerivAt, hP' ▸ hDiffP.hasDerivAt⟩

/-- Axial propagation coefficient mapping inlet density $P^0$ to $P(s, x)$. -/
noncomputable def transferCoeffPP (P : PipeParams) (δ α β : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (propFactorPlus P δ α β s * Complex.exp (propFactorPlus P δ α β s * (x : ℂ)) -
    propFactorMinus P δ α β s * Complex.exp (propFactorMinus P δ α β s * (x : ℂ))) /
      (propFactorPlus P δ α β s - propFactorMinus P δ α β s)
theorem transferCoeffPP_def (P : PipeParams) (δ α β : ℝ) (s : ℂ) (x : ℝ) :
    transferCoeffPP P δ α β s x =
      (propFactorPlus P δ α β s * Complex.exp (propFactorPlus P δ α β s * (x : ℂ)) -
        propFactorMinus P δ α β s * Complex.exp (propFactorMinus P δ α β s * (x : ℂ))) /
          (propFactorPlus P δ α β s - propFactorMinus P δ α β s) := rfl

/-- Axial propagation coefficient mapping inlet flux $\Phi^0$ to $P(s, x)$. -/
noncomputable def transferCoeffPPhi (P : PipeParams) (δ α β : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  -(seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) *
    ((Complex.exp (propFactorPlus P δ α β s * (x : ℂ)) -
      Complex.exp (propFactorMinus P δ α β s * (x : ℂ))) /
        (propFactorPlus P δ α β s - propFactorMinus P δ α β s))
theorem transferCoeffPPhi_def (P : PipeParams) (δ α β : ℝ) (s : ℂ) (x : ℝ) :
    transferCoeffPPhi P δ α β s x = -(seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) *
      ((Complex.exp (propFactorPlus P δ α β s * (x : ℂ)) -
        Complex.exp (propFactorMinus P δ α β s * (x : ℂ))) /
          (propFactorPlus P δ α β s - propFactorMinus P δ α β s)) := rfl

/-- Axial propagation coefficient mapping inlet density $P^0$ to $\Phi(s, x)$. -/
noncomputable def transferCoeffPhiP (P : PipeParams) (δ α β : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  -s * ((Complex.exp (propFactorPlus P δ α β s * (x : ℂ)) -
    Complex.exp (propFactorMinus P δ α β s * (x : ℂ))) /
      (propFactorPlus P δ α β s - propFactorMinus P δ α β s))
theorem transferCoeffPhiP_def (P : PipeParams) (δ α β : ℝ) (s : ℂ) (x : ℝ) :
    transferCoeffPhiP P δ α β s x = -s * ((Complex.exp (propFactorPlus P δ α β s * (x : ℂ)) -
      Complex.exp (propFactorMinus P δ α β s * (x : ℂ))) /
        (propFactorPlus P δ α β s - propFactorMinus P δ α β s)) := rfl

/-- Axial propagation coefficient mapping inlet flux $\Phi^0$ to $\Phi(s, x)$. -/
noncomputable def transferCoeffPhiPhi (P : PipeParams) (δ α β : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  -((propFactorMinus P δ α β s * Complex.exp (propFactorPlus P δ α β s * (x : ℂ)) -
    propFactorPlus P δ α β s * Complex.exp (propFactorMinus P δ α β s * (x : ℂ))) /
      (propFactorPlus P δ α β s - propFactorMinus P δ α β s))
theorem transferCoeffPhiPhi_def (P : PipeParams) (δ α β : ℝ) (s : ℂ) (x : ℝ) :
    transferCoeffPhiPhi P δ α β s x =
      -((propFactorMinus P δ α β s * Complex.exp (propFactorPlus P δ α β s * (x : ℂ)) -
        propFactorPlus P δ α β s * Complex.exp (propFactorMinus P δ α β s * (x : ℂ))) /
          (propFactorPlus P δ α β s - propFactorMinus P δ α β s)) := rfl

private lemma axial_eval_of_isLinearFreqDomainSolution {P : PipeParams} {δ α β : ℝ} {s : ℂ}
    {Ps Φs : ℝ → ℂ} (hsol : IsLinearFreqDomainSolution P δ α β s Ps Φs)
    (hγ : propFactor P δ α β s ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc 0 P.length) :
    Ps x = transferCoeffPP P δ α β s x * Ps 0 + transferCoeffPPhi P δ α β s x * Φs 0 ∧
      Φs x = transferCoeffPhiP P δ α β s x * Ps 0 + transferCoeffPhiPhi P δ α β s x * Φs 0 := by
  have hsum := propFactorPlus_add_propFactorMinus P δ α β s
  have hmul := propFactorPlus_mul_propFactorMinus P δ α β s
  have hdiff : propFactorPlus P δ α β s - propFactorMinus P δ α β s ≠ 0 := by
    rw [propFactorPlus_sub_propFactorMinus]; exact mul_ne_zero two_ne_zero hγ
  set gp := propFactorPlus P δ α β s with ← hgp_def
  set gm := propFactorMinus P δ α β s with ← hgm_def
  set zσ := seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2 with ← hzσ_def
  have hmul' : gp * gm = -(s * zσ) := by simpa [hzσ_def, mul_div_assoc] using hmul
  have hsub : Set.Icc 0 x ⊆ Set.Icc 0 P.length := fun y hy ↦ ⟨hy.1, hy.2.trans hx.2⟩
  have hL : ∀ r r' : ℂ, r + r' = (α : ℂ) / (P.soundSpeed : ℂ) ^ 2 → r * r' = -(s * zσ) →
      r * Ps x - zσ * Φs x = Complex.exp (r * (x : ℂ)) * (r * Ps 0 - zσ * Φs 0) := by
    intro r r' hrr' hprod
    refine eq_exp_mul_of_hasDerivAt_linear_on_Icc (g := fun y ↦ r * Ps y - zσ * Φs y) hx.1 ?_
    intro y hy; obtain ⟨hdPhi, hdP⟩ := linearFreq_ode_derivs hsol (hsub hy)
    refine ((hdP.const_mul r).sub (hdPhi.const_mul zσ)).congr_deriv ?_
    have h1 : r * ((r + r') * Ps y - zσ * Φs y) - zσ * (-s * Ps y) =
        r * (r * Ps y - zσ * Φs y) + (r * r' + s * zσ) * Ps y := by ring
    rw [← hrr', hzσ_def, h1, hprod]; ring
  have hM : ∀ r r' : ℂ, r + r' = (α : ℂ) / (P.soundSpeed : ℂ) ^ 2 → r * r' = -(s * zσ) →
      s * Ps x + r * Φs x = Complex.exp (r' * (x : ℂ)) * (s * Ps 0 + r * Φs 0) := by
    intro r r' hrr' hprod
    refine eq_exp_mul_of_hasDerivAt_linear_on_Icc (g := fun y ↦ s * Ps y + r * Φs y) hx.1 ?_
    intro y hy; obtain ⟨hdPhi, hdP⟩ := linearFreq_ode_derivs hsol (hsub hy)
    refine ((hdP.const_mul s).add (hdPhi.const_mul r)).congr_deriv ?_
    have h1 : s * ((r + r') * Ps y - zσ * Φs y) + r * (-s * Ps y) =
        r' * (s * Ps y + r * Φs y) - (r * r' + s * zσ) * Φs y := by ring
    rw [← hrr', hzσ_def, h1, hprod]; ring
  have hLp := hL gp gm hsum hmul'
  have hLm := hL gm gp (add_comm gp gm ▸ hsum) (mul_comm gp gm ▸ hmul')
  have hMp := hM gp gm hsum hmul'
  have hMm := hM gm gp (add_comm gp gm ▸ hsum) (mul_comm gp gm ▸ hmul')
  constructor
  · rw [transferCoeffPP_def, transferCoeffPPhi_def, hgp_def, hgm_def, hzσ_def]
    apply mul_left_cancel₀ hdiff
    have hP_eq : (gp - gm) * Ps x =
        (gp * Complex.exp (gp * (x : ℂ)) - gm * Complex.exp (gm * (x : ℂ))) * Ps 0 -
          zσ * (Complex.exp (gp * (x : ℂ)) - Complex.exp (gm * (x : ℂ))) * Φs 0 := by
      linear_combination hLp - hLm
    rw [hP_eq]; field_simp; ring
  · rw [transferCoeffPhiP_def, transferCoeffPhiPhi_def, hgp_def, hgm_def]
    apply mul_left_cancel₀ hdiff
    have hPhi_eq : (gp - gm) * Φs x =
        -s * (Complex.exp (gp * (x : ℂ)) - Complex.exp (gm * (x : ℂ))) * Ps 0 -
          (gm * Complex.exp (gp * (x : ℂ)) - gp * Complex.exp (gm * (x : ℂ))) * Φs 0 := by
      linear_combination hMp - hMm
    rw [hPhi_eq]; field_simp; ring

/-- Boundary propagation equations `\eqref{eq:transfer_rep}` (`eq:transfer_rep_P` and
`eq:transfer_rep_Phi`) for any classical solution $(P_s, \Phi_s)$ of `\eqref{eq:linear_dyn}` on
$[0, \ell]$ whenever $\gamma(s) \ne 0$. -/
theorem boundary_eval_of_isLinearFreqDomainSolution {P : PipeParams} {δ α β : ℝ} {s : ℂ}
    {Ps Φs : ℝ → ℂ} (hsol : IsLinearFreqDomainSolution P δ α β s Ps Φs)
    (hγ : propFactor P δ α β s ≠ 0) :
    Ps P.length =
        ((propFactorPlus P δ α β s *
              Complex.exp (propFactorPlus P δ α β s * (P.length : ℂ)) -
            propFactorMinus P δ α β s *
              Complex.exp (propFactorMinus P δ α β s * (P.length : ℂ))) /
          (propFactorPlus P δ α β s - propFactorMinus P δ α β s)) * Ps 0 -
        (seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) *
          ((Complex.exp (propFactorPlus P δ α β s * (P.length : ℂ)) -
              Complex.exp (propFactorMinus P δ α β s * (P.length : ℂ))) /
            (propFactorPlus P δ α β s - propFactorMinus P δ α β s)) * Φs 0 ∧
      Φs P.length =
        -s * ((Complex.exp (propFactorPlus P δ α β s * (P.length : ℂ)) -
              Complex.exp (propFactorMinus P δ α β s * (P.length : ℂ))) /
            (propFactorPlus P δ α β s - propFactorMinus P δ α β s)) * Ps 0 -
        ((propFactorMinus P δ α β s *
              Complex.exp (propFactorPlus P δ α β s * (P.length : ℂ)) -
            propFactorPlus P δ α β s *
              Complex.exp (propFactorMinus P δ α β s * (P.length : ℂ))) /
          (propFactorPlus P δ α β s - propFactorMinus P δ α β s)) * Φs 0 := by
  obtain ⟨hP, hPhi⟩ := axial_eval_of_isLinearFreqDomainSolution hsol hγ ⟨P.length_pos.le, le_rfl⟩
  rw [transferCoeffPP_def, transferCoeffPPhi_def] at hP
  rw [transferCoeffPhiP_def, transferCoeffPhiPhi_def] at hPhi
  exact ⟨by linear_combination hP, by linear_combination hPhi⟩

/-- Explicit frequency-domain density profile $P_s(x)$ realizing inlet data $(P_0, \Phi_0)$. -/
noncomputable def linearFreqSolP (P : PipeParams) (δ α β : ℝ) (s P₀ Φ₀ : ℂ) (x : ℝ) : ℂ :=
  transferCoeffPP P δ α β s x * P₀ + transferCoeffPPhi P δ α β s x * Φ₀
theorem linearFreqSolP_def (P : PipeParams) (δ α β : ℝ) (s P₀ Φ₀ : ℂ) (x : ℝ) :
    linearFreqSolP P δ α β s P₀ Φ₀ x =
      transferCoeffPP P δ α β s x * P₀ + transferCoeffPPhi P δ α β s x * Φ₀ := rfl

/-- Explicit frequency-domain mass-flux profile $\Phi_s(x)$ realizing inlet data $(P_0, \Phi_0)$. -/
noncomputable def linearFreqSolPhi (P : PipeParams) (δ α β : ℝ) (s P₀ Φ₀ : ℂ) (x : ℝ) : ℂ :=
  transferCoeffPhiP P δ α β s x * P₀ + transferCoeffPhiPhi P δ α β s x * Φ₀
theorem linearFreqSolPhi_def (P : PipeParams) (δ α β : ℝ) (s P₀ Φ₀ : ℂ) (x : ℝ) :
    linearFreqSolPhi P δ α β s P₀ Φ₀ x =
      transferCoeffPhiP P δ α β s x * P₀ + transferCoeffPhiPhi P δ α β s x * Φ₀ := rfl

private lemma hasDerivAt_exp_comb (gp gm a b d : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (a * Complex.exp (gp * (y : ℂ)) - b * Complex.exp (gm * (y : ℂ))) / d)
      ((a * gp * Complex.exp (gp * (x : ℂ)) - b * gm * Complex.exp (gm * (x : ℂ))) / d) x := by
  have h := (((hasDerivAt_cexp_mul_ofReal gp x).const_mul a).sub
    ((hasDerivAt_cexp_mul_ofReal gm x).const_mul b)).div_const d
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

/-- Whenever $\gamma(s) \ne 0$, `(linearFreqSolP, linearFreqSolPhi)` solves
`IsLinearFreqDomainSolution` and attains prescribed inlet data $(P_0, \Phi_0)$ at $x = 0$. -/
theorem isLinearFreqDomainSolution_linearFreqSol (P : PipeParams) (δ α β : ℝ) {s : ℂ}
    (hγ : propFactor P δ α β s ≠ 0) (P₀ Φ₀ : ℂ) :
    IsLinearFreqDomainSolution P δ α β s
      (linearFreqSolP P δ α β s P₀ Φ₀) (linearFreqSolPhi P δ α β s P₀ Φ₀) ∧
    linearFreqSolP P δ α β s P₀ Φ₀ 0 = P₀ ∧
    linearFreqSolPhi P δ α β s P₀ Φ₀ 0 = Φ₀ := by
  have hσ : (P.soundSpeed : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.soundSpeed_pos.ne'
  have hsum := propFactorPlus_add_propFactorMinus P δ α β s
  have hmul := propFactorPlus_mul_propFactorMinus P δ α β s
  have hdiff : propFactorPlus P δ α β s - propFactorMinus P δ α β s ≠ 0 := by
    rw [propFactorPlus_sub_propFactorMinus]; exact mul_ne_zero two_ne_zero hγ
  set gp := propFactorPlus P δ α β s with ← hgp_def
  set gm := propFactorMinus P δ α β s with ← hgm_def
  have hdP : ∀ x : ℝ, HasDerivAt (linearFreqSolP P δ α β s P₀ Φ₀)
      (((gp ^ 2 * Complex.exp (gp * (x : ℂ)) - gm ^ 2 * Complex.exp (gm * (x : ℂ))) / (gp - gm)) *
          P₀ + (-(seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) *
          ((gp * Complex.exp (gp * (x : ℂ)) - gm * Complex.exp (gm * (x : ℂ))) / (gp - gm))) *
            Φ₀) x := fun x ↦ by
    have h1 := (hasDerivAt_exp_comb gp gm gp gm (gp - gm) x).mul_const P₀
    have h2 := ((hasDerivAt_exp_comb gp gm 1 1 (gp - gm) x).const_mul
      (-(seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2))).mul_const Φ₀
    refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv
      (by ring)
    simp [linearFreqSolP_def, transferCoeffPP_def, transferCoeffPPhi_def, hgp_def, hgm_def]
  have hdPhi : ∀ x : ℝ, HasDerivAt (linearFreqSolPhi P δ α β s P₀ Φ₀)
      ((-s * ((gp * Complex.exp (gp * (x : ℂ)) - gm * Complex.exp (gm * (x : ℂ))) / (gp - gm))) *
          P₀ + (-((gm * gp * Complex.exp (gp * (x : ℂ)) - gp * gm * Complex.exp (gm * (x : ℂ))) /
            (gp - gm))) * Φ₀) x := fun x ↦ by
    have h1 := ((hasDerivAt_exp_comb gp gm 1 1 (gp - gm) x).const_mul (-s)).mul_const P₀
    have h2 := ((hasDerivAt_exp_comb gp gm gm gp (gp - gm) x).neg).mul_const Φ₀
    refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv
      (by ring)
    simp [linearFreqSolPhi_def, transferCoeffPhiP_def, transferCoeffPhiPhi_def, hgp_def, hgm_def]
  refine ⟨fun x _ ↦ ⟨(hdP x).differentiableAt, (hdPhi x).differentiableAt, ?_, ?_⟩, ?_, ?_⟩
  · rw [(hdPhi x).deriv, linearFreqSolP_def, transferCoeffPP_def, transferCoeffPPhi_def,
      hgp_def, hgm_def]
    have hgm : gm * gp = -(s * seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) :=
      mul_comm gp gm ▸ hmul
    rw [hmul, hgm]; field_simp; ring
  · rw [(hdP x).deriv, linearFreqSolP_def, linearFreqSolPhi_def, transferCoeffPP_def,
      transferCoeffPPhi_def, transferCoeffPhiP_def, transferCoeffPhiPhi_def, hgp_def, hgm_def]
    apply mul_left_cancel₀ (mul_ne_zero hdiff (pow_ne_zero 2 hσ))
    have hα : (α : ℂ) = (P.soundSpeed : ℂ) ^ 2 * (gp + gm) := by rw [hsum]; field_simp
    have hsz : s * seriesImpedance δ β s = -(P.soundSpeed : ℂ) ^ 2 * (gp * gm) := by
      rw [hmul]; field_simp
    have hβ_eq : (β : ℂ) = seriesImpedance δ β s - (δ : ℂ) * s := by rw [seriesImpedance_def]; ring
    generalize Complex.exp (gp * (x : ℂ)) = ep, Complex.exp (gm * (x : ℂ)) = em
    rw [hβ_eq, hα]; field_simp
    linear_combination -((ep - em) * P₀) * hsz
  · simp only [linearFreqSolP_def, transferCoeffPP_def, transferCoeffPPhi_def, hgp_def, hgm_def,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_self, zero_div]
    rw [div_self hdiff]; ring
  · simp only [linearFreqSolPhi_def, transferCoeffPhiP_def, transferCoeffPhiPhi_def, hgp_def,
      hgm_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_self, zero_div]
    rw [show gm - gp = -(gp - gm) by ring, neg_div, div_self hdiff]; ring

/-- Uniqueness of classical solutions to `\eqref{eq:linear_dyn}` on $[0, \ell]$ given inlet data
$(P_s(0), \Phi_s(0))$ whenever $\gamma(s) \ne 0$. -/
theorem eqOn_of_isLinearFreqDomainSolution {P : PipeParams} {δ α β : ℝ} {s : ℂ}
    {Ps₁ Φs₁ Ps₂ Φs₂ : ℝ → ℂ} (hsol₁ : IsLinearFreqDomainSolution P δ α β s Ps₁ Φs₁)
    (hsol₂ : IsLinearFreqDomainSolution P δ α β s Ps₂ Φs₂)
    (hγ : propFactor P δ α β s ≠ 0) (hP₀ : Ps₁ 0 = Ps₂ 0) (hΦ₀ : Φs₁ 0 = Φs₂ 0) :
    Set.EqOn Ps₁ Ps₂ (Set.Icc 0 P.length) ∧ Set.EqOn Φs₁ Φs₂ (Set.Icc 0 P.length) :=
  ⟨fun _ hx ↦ by
    rw [(axial_eval_of_isLinearFreqDomainSolution hsol₁ hγ hx).1,
      (axial_eval_of_isLinearFreqDomainSolution hsol₂ hγ hx).1, hP₀, hΦ₀],
   fun _ hx ↦ by
    rw [(axial_eval_of_isLinearFreqDomainSolution hsol₁ hγ hx).2,
      (axial_eval_of_isLinearFreqDomainSolution hsol₂ hγ hx).2, hP₀, hΦ₀]⟩

/-- Outlet density response to unit inlet mass flux ($\alpha = 0, P^0 = 0, \Phi^0 = 1$) computed by
substituting the literal prose formula `paperSeriesImpedance` into `\eqref{eq:transfer_rep_P}`. -/
noncomputable def paperOutletDensityUnitFlux (P : PipeParams) (δ β : ℝ) (s : ℂ) : ℂ :=
  let γp := complexSqrt (s * paperSeriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2);
  -(paperSeriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) *
    ((Complex.exp (γp * (P.length : ℂ)) - Complex.exp (-(γp * (P.length : ℂ)))) / (2 * γp))
theorem paperOutletDensityUnitFlux_def (P : PipeParams) (δ β : ℝ) (s : ℂ) :
    paperOutletDensityUnitFlux P δ β s =
      let γp := complexSqrt (s * paperSeriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2);
      -(paperSeriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2) *
        ((Complex.exp (γp * (P.length : ℂ)) - Complex.exp (-(γp * (P.length : ℂ)))) / (2 * γp)) :=
  rfl

/-- On `fig1ShortPipe` ($\overline{\rho} = 35, \overline{\varphi} = 300, \alpha = 0, \delta = 1,
s = 0, P^0 = 0, \Phi^0 = 1$), the unique ODE solution has $P_s(\ell) = -\beta \ell / \sigma^2$,
whereas `paperOutletDensityUnitFlux` (using `paperSeriesImpedance`) approaches
$+\beta \ell / \sigma^2 \ne -\beta \ell / \sigma^2$ as $s \to 0$ ($s \ne 0$). -/
theorem paperSeriesImpedance_counterexample_fig1 :
    let P := fig1ShortPipe; let β := pipeJacobianBeta P 35 300
    (∃ Ps Φs : ℝ → ℂ, IsLinearFreqDomainSolution P 1 0 β 0 Ps Φs ∧ Ps 0 = 0 ∧ Φs 0 = 1) ∧
    (∀ Ps Φs : ℝ → ℂ, IsLinearFreqDomainSolution P 1 0 β 0 Ps Φs → Ps 0 = 0 → Φs 0 = 1 →
      Ps P.length = -((β : ℂ) * (P.length : ℂ) / (P.soundSpeed : ℂ) ^ 2)) ∧
    Filter.Tendsto (paperOutletDensityUnitFlux P 1 β) (nhdsWithin 0 ({0}ᶜ))
      (nhds ((β : ℂ) * (P.length : ℂ) / (P.soundSpeed : ℂ) ^ 2)) ∧
    ((β : ℂ) * (P.length : ℂ) / (P.soundSpeed : ℂ) ^ 2) ≠
      -((β : ℂ) * (P.length : ℂ) / (P.soundSpeed : ℂ) ^ 2) := by
  intro P β
  have hβpos : 0 < β := pipeJacobianBeta_pos P (by norm_num) (by norm_num)
  have hσ : (P.soundSpeed : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.soundSpeed_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun x ↦ -((β : ℂ) / (P.soundSpeed : ℂ) ^ 2) * (x : ℂ), fun _ ↦ 1, ?_, by simp, rfl⟩
    intro x _
    have hdP : HasDerivAt (fun y : ℝ ↦ -((β : ℂ) / (P.soundSpeed : ℂ) ^ 2) * (y : ℂ))
        (-((β : ℂ) / (P.soundSpeed : ℂ) ^ 2)) x :=
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul
        (-((β : ℂ) / (P.soundSpeed : ℂ) ^ 2))).congr_deriv (mul_one _)
    exact ⟨hdP.differentiableAt, differentiableAt_const 1, by simp,
      by rw [hdP.deriv]; push_cast; field_simp; ring⟩
  · intro Ps Φs hsol hP0 hPhi0
    have hPhi1 : ∀ x ∈ Set.Icc 0 P.length, Φs x = 1 := fun x hx ↦ by
      rw [eq_of_hasDerivAt_zero_on_Icc (f := Φs) hx.1 fun y hy ↦ by
        simpa using (linearFreq_ode_derivs hsol ⟨hy.1, hy.2.trans hx.2⟩).1, hPhi0]
    have heval := eq_of_hasDerivAt_zero_on_Icc (f := fun y ↦
        Ps y + ((β : ℂ) / (P.soundSpeed : ℂ) ^ 2) * (y : ℂ)) P.length_pos.le fun y hy ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ ((β : ℂ) / (P.soundSpeed : ℂ) ^ 2) * (z : ℂ))
          ((β : ℂ) / (P.soundSpeed : ℂ) ^ 2) y :=
        ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := y)).const_mul
          ((β : ℂ) / (P.soundSpeed : ℂ) ^ 2)).congr_deriv (mul_one _)
      refine ((linearFreq_ode_derivs hsol hy).2.add hlin).congr_deriv ?_
      rw [hPhi1 y hy, seriesImpedance_zero]; push_cast; ring
    simp only [hP0, Complex.ofReal_zero, mul_zero, add_zero] at heval
    rw [eq_neg_of_add_eq_zero_left heval]; ring
  · let ℓc : ℂ := P.length
    have hd1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * ℓc)) ℓc 0 :=
      ((Complex.hasDerivAt_exp (0 * ℓc)).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).mul_const ℓc)).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(w * ℓc))) (-ℓc) 0 :=
      ((Complex.hasDerivAt_exp (-(0 * ℓc))).comp (0 : ℂ)
        (((hasDerivAt_id (0 : ℂ)).mul_const ℓc).neg)).congr_deriv (by simp)
    have hsub_d : HasDerivAt (fun w : ℂ ↦ (Complex.exp (w * ℓc) - Complex.exp (-(w * ℓc))) / 2)
        ℓc 0 := ((hd1.sub hd2).div_const (2 : ℂ)).congr_deriv (by ring)
    have hsinh_lim : Filter.Tendsto
        (fun w : ℂ ↦ (Complex.exp (w * ℓc) - Complex.exp (-(w * ℓc))) / (2 * w))
        (nhdsWithin 0 ({0}ᶜ)) (nhds ℓc) := by
      refine (hasDerivAt_iff_tendsto_slope_zero.mp hsub_d).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
      simp only [zero_add, zero_mul, neg_zero, Complex.exp_zero, sub_self, zero_div, sub_zero,
        smul_eq_mul]; field_simp
    let rad : ℂ → ℂ := fun s ↦ s * paperSeriesImpedance 1 β s / (P.soundSpeed : ℂ) ^ 2
    have hrad_cont : Continuous rad := by simp only [rad, paperSeriesImpedance_def]; fun_prop
    have hγp_lim : Filter.Tendsto (fun s : ℂ ↦ complexSqrt (rad s))
        (nhdsWithin 0 ({0}ᶜ)) (nhdsWithin 0 ({0}ᶜ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_, ?_⟩
      · have hcont0 : Filter.Tendsto rad (nhds 0) (nhds 0) := by
          simpa [rad] using hrad_cont.tendsto 0
        rcases Metric.tendsto_nhds_nhds.mp hcont0 (ε ^ 2) (sq_pos_of_pos hε) with ⟨δ₀, hδ₀, hball⟩
        refine ⟨δ₀, hδ₀, fun s _ hs ↦ ?_⟩
        have hlt := hball hs; simp only [dist_zero_right] at hlt ⊢
        have hsq_norm : ‖complexSqrt (rad s)‖ ^ 2 = ‖rad s‖ := by rw [← norm_pow, complexSqrt_sq]
        nlinarith [norm_nonneg (complexSqrt (rad s))]
      · have hmem0 : (0 : ℂ) ∈ {s : ℂ | s ≠ (β : ℂ)} :=
          (Complex.ofReal_ne_zero.mpr hβpos.ne').symm
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hmem0)]
          with s hs0 hsβ
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, complexSqrt_eq_zero_iff, rad,
          paperSeriesImpedance_def, Complex.ofReal_one, one_mul] at hs0 hsβ ⊢
        exact div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hsβ)) (pow_ne_zero 2 hσ)
    have hc : Continuous
        (fun s : ℂ ↦ -(paperSeriesImpedance 1 β s / (P.soundSpeed : ℂ) ^ 2)) := by
      simp only [paperSeriesImpedance_def]; fun_prop
    have h0 : -(paperSeriesImpedance 1 β 0 / (P.soundSpeed : ℂ) ^ 2) =
        (β : ℂ) / (P.soundSpeed : ℂ) ^ 2 := by simp [paperSeriesImpedance_def]; ring
    have hfac : Filter.Tendsto (fun s : ℂ ↦ -(paperSeriesImpedance 1 β s / (P.soundSpeed : ℂ) ^ 2))
        (nhdsWithin 0 ({0}ᶜ)) (nhds ((β : ℂ) / (P.soundSpeed : ℂ) ^ 2)) :=
      h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [show (β : ℂ) * (P.length : ℂ) / (P.soundSpeed : ℂ) ^ 2 =
      ((β : ℂ) / (P.soundSpeed : ℂ) ^ 2) * ℓc by dsimp [ℓc]; ring]
    exact (hfac.mul (hsinh_lim.comp hγp_lim)).congr fun _ ↦ rfl
  · intro heq
    have h2 : (2 : ℂ) * ((β : ℂ) * (P.length : ℂ) / (P.soundSpeed : ℂ) ^ 2) = 0 := by
      linear_combination heq
    have hpos : 0 < β * P.length / P.soundSpeed ^ 2 := by
      have := P.length_pos; have := P.soundSpeed_pos; positivity
    exact (Complex.ofReal_ne_zero.mpr hpos.ne')
      (by push_cast; exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-! ### 5. Input-to-output $2 \times 2$ pipeline transfer matrix and $\alpha = 0$ reduction -/

/-- The $2 \times 2$ single-pipe transfer matrix $G(s)$ from `\eqref{eq:transfer_matrix}`,
mapping $\begin{bmatrix} P^0 \\ \Phi^\ell \end{bmatrix}$ to
$\begin{bmatrix} P^\ell \\ \Phi^0 \end{bmatrix}$. -/
noncomputable def pipeTransferMatrix (P : PipeParams) (δ α β : ℝ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let a11 := transferCoeffPP P δ α β s P.length
  let a12 := transferCoeffPPhi P δ α β s P.length
  let a21 := transferCoeffPhiP P δ α β s P.length
  let a22 := transferCoeffPhiPhi P δ α β s P.length
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a11 - a12 * a21 / a22
    | 0, 1 => a12 / a22
    | 1, 0 => -a21 / a22
    | 1, 1 => a22⁻¹
theorem pipeTransferMatrix_def (P : PipeParams) (δ α β : ℝ) (s : ℂ) :
    pipeTransferMatrix P δ α β s = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => transferCoeffPP P δ α β s P.length -
          transferCoeffPPhi P δ α β s P.length * transferCoeffPhiP P δ α β s P.length /
            transferCoeffPhiPhi P δ α β s P.length
      | 0, 1 => transferCoeffPPhi P δ α β s P.length / transferCoeffPhiPhi P δ α β s P.length
      | 1, 0 => -transferCoeffPhiP P δ α β s P.length / transferCoeffPhiPhi P δ α β s P.length
      | 1, 1 => (transferCoeffPhiPhi P δ α β s P.length)⁻¹ := rfl

/-- Input-to-output transfer matrix relation `\eqref{eq:transfer_matrix}`: if $\gamma(s) \ne 0$
and the $(\Phi^0 \to \Phi^\ell)$ propagation coefficient is nonzero,
$\begin{bmatrix} P_s(\ell) \\ \Phi_s(0) \end{bmatrix}
= G(s) \begin{bmatrix} P_s(0) \\ \Phi_s(\ell) \end{bmatrix}$. -/
theorem boundary_vec_eq_pipeTransferMatrix_mulVec {P : PipeParams} {δ α β : ℝ} {s : ℂ}
    {Ps Φs : ℝ → ℂ} (hsol : IsLinearFreqDomainSolution P δ α β s Ps Φs)
    (hγ : propFactor P δ α β s ≠ 0) (ha22 : transferCoeffPhiPhi P δ α β s P.length ≠ 0) :
    ![Ps P.length, Φs 0] = pipeTransferMatrix P δ α β s *ᵥ ![Ps 0, Φs P.length] := by
  obtain ⟨hP, hPhi⟩ := axial_eval_of_isLinearFreqDomainSolution hsol hγ ⟨P.length_pos.le, le_rfl⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, pipeTransferMatrix_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_one, hP, hPhi]
    field_simp; ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, pipeTransferMatrix_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, hPhi]
    field_simp; ring

/-- Pipeline characteristic impedance $z_c(s) = \frac{\sigma \gamma(s)}{s}$ (for $\alpha = 0$),
chosen coherently with `propFactor P δ 0 β s` so that $z_c(s)^2 = z(s) / s$. -/
noncomputable def charImpedance (P : PipeParams) (δ β : ℝ) (s : ℂ) : ℂ :=
  (P.soundSpeed : ℂ) * propFactor P δ 0 β s / s
theorem charImpedance_def (P : PipeParams) (δ β : ℝ) (s : ℂ) :
    charImpedance P δ β s = (P.soundSpeed : ℂ) * propFactor P δ 0 β s / s := rfl

/-- For every nonzero complex frequency $s \ne 0$, $z_c(s)^2 = z(s) / s$. -/
theorem charImpedance_sq (P : PipeParams) (δ β : ℝ) {s : ℂ} (hs : s ≠ 0) :
    charImpedance P δ β s ^ 2 = seriesImpedance δ β s / s := by
  rw [charImpedance_def, div_pow, mul_pow, propFactor_sq]
  have hσ : (P.soundSpeed : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.soundSpeed_pos.ne'
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, zero_add]
  field_simp

/-- Hyperbolic transfer-matrix simplification (Eq. (6) of Section 2.2): when $\alpha = 0$,
$s \ne 0$, and $z(s) \ne 0$, `pipeTransferMatrix` reduces to hyperbolic `cosh⁻¹` and `tanh`
entries in $(\ell \gamma(s))$ and `charImpedance`. -/
theorem pipeTransferMatrix_alpha_zero_eq (P : PipeParams) (δ β : ℝ) {s : ℂ}
    (hs : s ≠ 0) (hz : seriesImpedance δ β s ≠ 0) :
    let γ := propFactor P δ 0 β s; let zc := charImpedance P δ β s
    pipeTransferMatrix P δ 0 β s = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (Complex.cosh ((P.length : ℂ) * γ))⁻¹
      | 0, 1 => -(zc / (P.soundSpeed : ℂ)) * Complex.tanh ((P.length : ℂ) * γ)
      | 1, 0 => ((P.soundSpeed : ℂ) / zc) * Complex.tanh ((P.length : ℂ) * γ)
      | 1, 1 => (Complex.cosh ((P.length : ℂ) * γ))⁻¹ := by
  intro γ zc
  have hσ : (P.soundSpeed : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.soundSpeed_pos.ne'
  have hγ_sq : γ ^ 2 = s * seriesImpedance δ β s / (P.soundSpeed : ℂ) ^ 2 := by
    simpa [γ] using propFactor_sq P δ 0 β s
  have hγ : γ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hγ_sq
    exact div_ne_zero (mul_ne_zero hs hz) (pow_ne_zero 2 hσ) hγ_sq.symm
  have hgp : propFactorPlus P δ 0 β s = γ := by simp [propFactorPlus_def, γ]
  have hgm : propFactorMinus P δ 0 β s = -γ := by simp [propFactorMinus_def, γ]
  have hexp_neg : -γ * (P.length : ℂ) = -((P.length : ℂ) * γ) := by ring
  have ha11 : transferCoeffPP P δ 0 β s P.length = Complex.cosh ((P.length : ℂ) * γ) := by
    rw [transferCoeffPP_def, hgp, hgm, Complex.cosh, mul_comm γ, hexp_neg]; field_simp; ring
  have ha22 : transferCoeffPhiPhi P δ 0 β s P.length = Complex.cosh ((P.length : ℂ) * γ) := by
    rw [transferCoeffPhiPhi_def, hgp, hgm, Complex.cosh, mul_comm γ, hexp_neg]; field_simp; ring
  have ha12 : transferCoeffPPhi P δ 0 β s P.length =
      -(seriesImpedance δ β s / ((P.soundSpeed : ℂ) ^ 2 * γ)) *
        Complex.sinh ((P.length : ℂ) * γ) := by
    rw [transferCoeffPPhi_def, hgp, hgm, Complex.sinh, mul_comm γ, hexp_neg]; field_simp; ring
  have ha21 : transferCoeffPhiP P δ 0 β s P.length =
      -(s / γ) * Complex.sinh ((P.length : ℂ) * γ) := by
    rw [transferCoeffPhiP_def, hgp, hgm, Complex.sinh, mul_comm γ, hexp_neg]; field_simp; ring
  have hmul_eq : s * seriesImpedance δ β s = (P.soundSpeed : ℂ) ^ 2 * γ ^ 2 := by
    rw [hγ_sq]; field_simp
  ext i j; fin_cases i <;> fin_cases j
  · simp only [pipeTransferMatrix_def, Matrix.of_apply, ha11, ha12, ha21, ha22]
    by_cases hcosh : Complex.cosh ((P.length : ℂ) * γ) = 0
    · simp [hcosh]
    · have hprod : (-(seriesImpedance δ β s / ((P.soundSpeed : ℂ) ^ 2 * γ))) * (-(s / γ)) = 1 := by
        field_simp; linear_combination hmul_eq
      rw [show -(seriesImpedance δ β s / ((P.soundSpeed : ℂ) ^ 2 * γ)) *
            Complex.sinh ((P.length : ℂ) * γ) * (-(s / γ) * Complex.sinh ((P.length : ℂ) * γ)) =
          ((-(seriesImpedance δ β s / ((P.soundSpeed : ℂ) ^ 2 * γ))) * (-(s / γ))) *
            Complex.sinh ((P.length : ℂ) * γ) ^ 2 by ring, hprod, one_mul]
      field_simp; rw [Complex.cosh_sq_sub_sinh_sq]
  · simp only [pipeTransferMatrix_def, Matrix.of_apply, ha12, ha22, Complex.tanh_eq_sinh_div_cosh]
    have hcoeff : -(seriesImpedance δ β s / ((P.soundSpeed : ℂ) ^ 2 * γ)) =
        -(zc / (P.soundSpeed : ℂ)) := by
      simp only [zc, charImpedance_def, γ]
      change -(seriesImpedance δ β s / ((P.soundSpeed : ℂ) ^ 2 * γ)) =
        -((P.soundSpeed : ℂ) * γ / s / (P.soundSpeed : ℂ))
      field_simp; linear_combination hmul_eq.symm
    rw [hcoeff, mul_div_assoc]
  · simp only [pipeTransferMatrix_def, Matrix.of_apply, ha21, ha22, Complex.tanh_eq_sinh_div_cosh]
    have hcoeff : s / γ = (P.soundSpeed : ℂ) / zc := by
      simp only [zc, charImpedance_def]
      change s / γ = (P.soundSpeed : ℂ) / ((P.soundSpeed : ℂ) * γ / s)
      field_simp
    rw [neg_mul, neg_neg, hcoeff, mul_div_assoc]
  · simp only [pipeTransferMatrix_def, Matrix.of_apply, ha22]

/-! ### 6. Poles of the pipeline transfer matrix (`\eqref{eq:poles}`) and frequency equivalence -/

/-- Closed-form pole $\zeta^{\pm}(m)$ (`posSign = true` for $+$, `posSign = false` for $-$,
$m \in \mathbb{N}$) of the single-pipeline transfer matrix $G(s)$ for $\delta = 1$ and $\alpha = 0$,
matching `\eqref{eq:poles}`. -/
noncomputable def pipeTransferPole (P : PipeParams) (β : ℝ) (posSign : Bool) (m : ℕ) : ℂ :=
  -(β : ℂ) / 2 + (if posSign then (1 : ℂ) else -1) * Complex.I * complexSqrt
    ((((Real.pi * P.soundSpeed / (2 * P.length)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 -
      (β / 2) ^ 2 : ℝ) : ℂ))
theorem pipeTransferPole_def (P : PipeParams) (β : ℝ) (posSign : Bool) (m : ℕ) :
    pipeTransferPole P β posSign m = -(β : ℂ) / 2 + (if posSign then (1 : ℂ) else -1) *
      Complex.I * complexSqrt
        ((((Real.pi * P.soundSpeed / (2 * P.length)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 -
          (β / 2) ^ 2 : ℝ) : ℂ)) := rfl

private lemma cosh_eq_zero_iff_exists_nat_sq (z : ℂ) :
    Complex.cosh z = 0 ↔ ∃ m : ℕ, z ^ 2 = -(((2 * (m : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) ^ 2 := by
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hk0 : 0 ≤ k
    · refine ⟨k.toNat, ?_⟩
      have hk_eq : (k : ℂ) = (k.toNat : ℂ) := by exact_mod_cast (Int.toNat_of_nonneg hk0).symm
      have hsq := congr_arg (· ^ 2) hk; rw [mul_pow, Complex.I_sq, mul_neg_one, hk_eq] at hsq
      push_cast; linear_combination -hsq
    · push Not at hk0; refine ⟨(-k - 1).toNat, ?_⟩
      have hk_int : k = -((-k - 1).toNat : ℤ) - 1 := by omega
      have hk_c : (k : ℂ) = -((-k - 1).toNat : ℂ) - 1 := by exact_mod_cast hk_int
      have hsq := congr_arg (· ^ 2) hk; rw [mul_pow, Complex.I_sq, mul_neg_one, hk_c] at hsq
      push_cast; linear_combination -hsq
  · rintro ⟨m, hm⟩
    let a : ℂ := (((2 * (m : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ)
    have hsq : (z * Complex.I) ^ 2 = a ^ 2 := by
      rw [mul_pow, Complex.I_sq, mul_neg_one, hm, neg_neg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact ⟨(m : ℤ), by rw [hpos]; simp [a]⟩
    · exact ⟨-(m : ℤ) - 1, by rw [hneg]; simp only [a]; push_cast; ring⟩

/-- Exact algebraic identity satisfied by every transfer-matrix pole:
$\zeta^{\pm}(m) (\zeta^{\pm}(m) + \beta) =
-\left(\frac{\pi \sigma}{2 \ell}\right)^2 (2 m + 1)^2$. -/
theorem pipeTransferPole_mul_seriesImpedance (P : PipeParams) (β : ℝ) (posSign : Bool) (m : ℕ) :
    pipeTransferPole P β posSign m * seriesImpedance 1 β (pipeTransferPole P β posSign m) =
      -(((Real.pi * P.soundSpeed / (2 * P.length)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
  let R : ℝ :=
    (Real.pi * P.soundSpeed / (2 * P.length)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 - (β / 2) ^ 2
  let ε : ℂ := if posSign then 1 else -1
  have hε2 : ε ^ 2 = 1 := by cases posSign <;> simp [ε]
  have hpole : pipeTransferPole P β posSign m =
      -(β : ℂ) / 2 + ε * Complex.I * complexSqrt (R : ℂ) := rfl
  rw [seriesImpedance_def, Complex.ofReal_one, one_mul, hpole]
  calc
    (-(β : ℂ) / 2 + ε * Complex.I * complexSqrt (R : ℂ)) *
        (-(β : ℂ) / 2 + ε * Complex.I * complexSqrt (R : ℂ) + (β : ℂ)) =
      (ε ^ 2 * Complex.I ^ 2) * (complexSqrt (R : ℂ)) ^ 2 - ((β : ℂ) / 2) ^ 2 := by ring
    _ = -(((Real.pi * P.soundSpeed / (2 * P.length)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
      rw [hε2, Complex.I_sq, one_mul, neg_one_mul, complexSqrt_sq]; simp only [R]; push_cast; ring

/-- Complete characterization of the zeros of $\cosh(\ell \gamma(s))$ for $\delta = 1, \alpha = 0$:
$\cosh(\ell \gamma(s)) = 0 \iff \exists \text{posSign } m,\; s = \zeta^{\pm}(m)$. -/
theorem cosh_mul_propFactor_eq_zero_iff (P : PipeParams) (β : ℝ) (s : ℂ) :
    Complex.cosh ((P.length : ℂ) * propFactor P 1 0 β s) = 0 ↔
      ∃ (posSign : Bool) (m : ℕ), s = pipeTransferPole P β posSign m := by
  rw [cosh_eq_zero_iff_exists_nat_sq, exists_comm]
  have hℓ : (P.length : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.length_pos.ne'
  have hσ : (P.soundSpeed : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.soundSpeed_pos.ne'
  refine exists_congr fun m ↦ ?_
  let ωm : ℝ := (Real.pi * P.soundSpeed / (2 * P.length)) * (2 * (m : ℝ) + 1)
  let R : ℝ := (Real.pi * P.soundSpeed / (2 * P.length)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 - (β / 2) ^ 2
  constructor
  · intro hsq
    rw [mul_pow, propFactor_sq] at hsq
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, zero_add, seriesImpedance_def, Complex.ofReal_one, one_mul] at hsq
    have hs_quad : (s + (β : ℂ) / 2) ^ 2 = (Complex.I * complexSqrt (R : ℂ)) ^ 2 := by
      rw [mul_pow, Complex.I_sq, neg_one_mul, complexSqrt_sq]
      have hmul : s * (s + (β : ℂ)) = -((ωm : ℂ) ^ 2) := by
        apply mul_left_cancel₀ (div_ne_zero (pow_ne_zero 2 hℓ) (pow_ne_zero 2 hσ))
        rw [show (P.length : ℂ) ^ 2 / (P.soundSpeed : ℂ) ^ 2 * (s * (s + (β : ℂ))) =
          (P.length : ℂ) ^ 2 * (s * (s + (β : ℂ)) / (P.soundSpeed : ℂ) ^ 2) by ring, hsq]
        simp only [ωm]; push_cast; field_simp
      rw [show -(R : ℂ) = ((β : ℂ) / 2) ^ 2 - (ωm : ℂ) ^ 2 by simp only [R, ωm]; push_cast; ring]
      linear_combination hmul
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_quad with hpos | hneg
    · dsimp only [R] at hpos; refine ⟨true, ?_⟩
      rw [pipeTransferPole_def]; simp only [↓reduceIte, one_mul]; linear_combination hpos
    · dsimp only [R] at hneg; refine ⟨false, ?_⟩
      rw [pipeTransferPole_def]; simp only [Bool.false_eq_true, ↓reduceIte]; linear_combination hneg
  · rintro ⟨posSign, rfl⟩
    rw [mul_pow, propFactor_sq]
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, zero_add, pipeTransferPole_mul_seriesImpedance]
    push_cast; field_simp

/-- At every `pipeTransferPole P β posSign m`, $\cosh(\ell \gamma(s)) = 0$. -/
theorem cosh_mul_propFactor_pipeTransferPole (P : PipeParams) (β : ℝ) (posSign : Bool) (m : ℕ) :
    Complex.cosh ((P.length : ℂ) * propFactor P 1 0 β (pipeTransferPole P β posSign m)) = 0 :=
  (cosh_mul_propFactor_eq_zero_iff P β _).mpr ⟨posSign, m, rfl⟩

private lemma mode_freq_sq_pos (P : PipeParams) (m : ℕ) :
    0 < (Real.pi * P.soundSpeed / (2 * P.length)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 := by
  have := Real.pi_pos; have := P.soundSpeed_pos; have := P.length_pos; positivity

/-- Every transfer-matrix pole `pipeTransferPole P β posSign m` is nonzero. -/
theorem pipeTransferPole_ne_zero (P : PipeParams) (β : ℝ) (posSign : Bool) (m : ℕ) :
    pipeTransferPole P β posSign m ≠ 0 := fun h0 ↦ by
  have hmul := pipeTransferPole_mul_seriesImpedance P β posSign m
  rw [h0, zero_mul] at hmul
  exact Complex.ofReal_ne_zero.mpr (mode_freq_sq_pos P m).ne' (neg_eq_zero.mp hmul.symm)

/-- At every transfer-matrix pole `pipeTransferPole P β posSign m`, $z(s) = s + \beta \ne 0$. -/
theorem seriesImpedance_pipeTransferPole_ne_zero (P : PipeParams) (β : ℝ) (posSign : Bool)
    (m : ℕ) : seriesImpedance 1 β (pipeTransferPole P β posSign m) ≠ 0 := fun h0 ↦ by
  have hmul := pipeTransferPole_mul_seriesImpedance P β posSign m
  rw [h0, mul_zero] at hmul
  exact Complex.ofReal_ne_zero.mpr (mode_freq_sq_pos P m).ne' (neg_eq_zero.mp hmul.symm)

/-- At every pole `pipeTransferPole P β posSign m`, $\sinh(\ell \gamma(s)) \ne 0$. -/
theorem sinh_mul_propFactor_pipeTransferPole_ne_zero (P : PipeParams) (β : ℝ) (posSign : Bool)
    (m : ℕ) :
    Complex.sinh ((P.length : ℂ) * propFactor P 1 0 β (pipeTransferPole P β posSign m)) ≠ 0 := by
  intro hsinh
  have hid := Complex.cosh_sq_sub_sinh_sq
    ((P.length : ℂ) * propFactor P 1 0 β (pipeTransferPole P β posSign m))
  rw [cosh_mul_propFactor_pipeTransferPole, hsinh] at hid; norm_num at hid

/-- Whenever $(\beta / 2)^2 \le \left(\frac{\pi \sigma}{2 \ell}\right)^2 (2 m + 1)^2$, the real
part of `pipeTransferPole P β posSign m` equals $-\beta / 2$. -/
theorem re_pipeTransferPole_eq_neg_half_of_le (P : PipeParams) (β : ℝ) (posSign : Bool) (m : ℕ)
    (hle : (β / 2) ^ 2 ≤ (Real.pi * P.soundSpeed / (2 * P.length)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2) :
    (pipeTransferPole P β posSign m).re = -β / 2 := by
  let R : ℝ :=
    (Real.pi * P.soundSpeed / (2 * P.length)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 - (β / 2) ^ 2
  rw [pipeTransferPole_def]
  change (-(β : ℂ) / 2 + (if posSign then (1 : ℂ) else -1) * Complex.I * complexSqrt (R : ℂ)).re =
    -β / 2
  rw [complexSqrt_ofReal_of_nonneg (sub_nonneg.mpr hle)]
  cases posSign <;> simp [neg_div]

/-- Strict left-half-plane stability: whenever $\beta > 0$, every pole $\zeta^{\pm}(m)$ satisfies
$\mathrm{Re}(\zeta^{\pm}(m)) < 0$. -/
theorem re_pipeTransferPole_neg (P : PipeParams) {β : ℝ} (hβ : 0 < β) (posSign : Bool) (m : ℕ) :
    (pipeTransferPole P β posSign m).re < 0 := by
  let ω2 : ℝ := (Real.pi * P.soundSpeed / (2 * P.length)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2
  let R : ℝ := ω2 - (β / 2) ^ 2
  by_cases hle : (β / 2) ^ 2 ≤ ω2
  · rw [re_pipeTransferPole_eq_neg_half_of_le P β posSign m hle]; linarith
  · push Not at hle
    have hω2_pos : 0 < ω2 := mode_freq_sq_pos P m
    have hnegR_pos : 0 < -R := by dsimp [R]; linarith
    have hsqrt_lt : Real.sqrt (-R) < β / 2 :=
      (Real.sqrt_lt' (by linarith : 0 < β / 2)).mpr (by dsimp [R]; linarith)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (-R) := Real.sqrt_nonneg _
    have hsq : (Complex.I * complexSqrt (R : ℂ)) ^ 2 = ((Real.sqrt (-R) : ℝ) : ℂ) ^ 2 := by
      rw [mul_pow, Complex.I_sq, neg_one_mul, complexSqrt_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt hnegR_pos.le]
      push_cast; ring
    have hpole : pipeTransferPole P β posSign m =
        -(β : ℂ) / 2 + (if posSign then (1 : ℂ) else -1) * (Complex.I * complexSqrt (R : ℂ)) := by
      rw [pipeTransferPole_def]; ring
    rw [hpole]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hw | hw <;>
      · rw [hw]; cases posSign <;> simp [neg_div] <;> linarith

/-- If $\beta > 0$, $\cosh(\ell \gamma(\mathrm{i} \omega)) \ne 0$ for every
$\omega \in \mathbb{R}$. -/
theorem cosh_mul_propFactor_imag_ne_zero (P : PipeParams) {β : ℝ} (hβ : 0 < β) (ω : ℝ) :
    Complex.cosh ((P.length : ℂ) * propFactor P 1 0 β (Complex.I * (ω : ℂ))) ≠ 0 := by
  intro hzero
  obtain ⟨posSign, m, hm⟩ := (cosh_mul_propFactor_eq_zero_iff P β _).mp hzero
  have hre := congr_arg Complex.re hm
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im,
    sub_zero] at hre
  exact (re_pipeTransferPole_neg P hβ posSign m).ne hre.symm

/-- Eventually (for all sufficiently large $m \in \mathbb{N}$),
$\mathrm{Re}(\zeta^{\pm}(m)) = -\beta / 2$. -/
theorem eventually_re_pipeTransferPole_eq_neg_half (P : PipeParams) (β : ℝ) (posSign : Bool) :
    ∀ᶠ m : ℕ in Filter.atTop, (pipeTransferPole P β posSign m).re = -β / 2 := by
  let c : ℝ := (Real.pi * P.soundSpeed / (2 * P.length)) ^ 2
  have hc : 0 < c := by
    dsimp [c]; have := Real.pi_pos; have := P.soundSpeed_pos; have := P.length_pos; positivity
  obtain ⟨M, hM⟩ := exists_nat_ge ((β / 2) ^ 2 / c)
  rw [Filter.eventually_atTop]
  refine ⟨M, fun m hm ↦ re_pipeTransferPole_eq_neg_half_of_le P β posSign m ?_⟩
  have h1 : (β / 2) ^ 2 ≤ c * (M : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hM
  have h2 : (m : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact h1.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hc.le).trans
    (mul_le_mul_of_nonneg_left h2 hc.le))

/-- Imaginary-asymptote limit: $\mathrm{Re}(\zeta^{\pm}(m)) \to -\beta / 2$ as $m \to \infty$. -/
theorem tendsto_re_pipeTransferPole (P : PipeParams) (β : ℝ) (posSign : Bool) :
    Filter.Tendsto (fun m : ℕ ↦ (pipeTransferPole P β posSign m).re)
      Filter.atTop (nhds (-β / 2)) :=
  tendsto_const_nhds.congr'
    ((eventually_re_pipeTransferPole_eq_neg_half P β posSign).mono fun _ hm ↦ hm.symm)

/-- Amplitude gain $|G_{ij}(\mathrm{i} \omega)|$ of `pipeTransferMatrix` at frequency $\omega$. -/
noncomputable def transferGainMag (P : PipeParams) (δ α β : ℝ) (i j : Fin 2) (ω : ℝ) : ℝ :=
  ‖pipeTransferMatrix P δ α β (Complex.I * (ω : ℂ)) i j‖
theorem transferGainMag_def (P : PipeParams) (δ α β : ℝ) (i j : Fin 2) (ω : ℝ) :
    transferGainMag P δ α β i j ω = ‖pipeTransferMatrix P δ α β (Complex.I * (ω : ℂ)) i j‖ := rfl
@[simp, grind =] theorem transferGainMag_apply (P : PipeParams) (δ α β : ℝ) (i j : Fin 2) (ω : ℝ) :
    transferGainMag P δ α β i j ω = ‖pipeTransferMatrix P δ α β (Complex.I * (ω : ℂ)) i j‖ := rfl

/-- Phase shift $\angle G_{ij}(\mathrm{i} \omega)$ of `pipeTransferMatrix` at frequency $\omega$. -/
noncomputable def transferGainPhase (P : PipeParams) (δ α β : ℝ) (i j : Fin 2) (ω : ℝ) : ℝ :=
  Complex.arg (pipeTransferMatrix P δ α β (Complex.I * (ω : ℂ)) i j)
theorem transferGainPhase_def (P : PipeParams) (δ α β : ℝ) (i j : Fin 2) (ω : ℝ) :
    transferGainPhase P δ α β i j ω =
      Complex.arg (pipeTransferMatrix P δ α β (Complex.I * (ω : ℂ)) i j) := rfl
@[simp, grind =] theorem transferGainPhase_apply (P : PipeParams) (δ α β : ℝ) (i j : Fin 2)
    (ω : ℝ) : transferGainPhase P δ α β i j ω =
      Complex.arg (pipeTransferMatrix P δ α β (Complex.I * (ω : ℂ)) i j) := rfl

/-- Approximate frequency-response equivalence of two linearized pipeline models over
$(0, \omega_{\max}]$ within amplitude tolerance $\varepsilon_{\mathrm{mag}} \ge 0$ and phase
tolerance $\varepsilon_{\mathrm{phase}} \ge 0$. -/
def AreFreqApproxEquiv (P : PipeParams) (δ₁ α₁ β₁ δ₂ α₂ β₂ ωMax εMag εPhase : ℝ) : Prop :=
  0 < ωMax ∧ 0 ≤ εMag ∧ 0 ≤ εPhase ∧
    ∀ ω ∈ Set.Ioc 0 ωMax, ∀ i j : Fin 2,
      |transferGainMag P δ₁ α₁ β₁ i j ω - transferGainMag P δ₂ α₂ β₂ i j ω| ≤ εMag ∧
      |transferGainPhase P δ₁ α₁ β₁ i j ω - transferGainPhase P δ₂ α₂ β₂ i j ω| ≤ εPhase
theorem areFreqApproxEquiv_def (P : PipeParams) (δ₁ α₁ β₁ δ₂ α₂ β₂ ωMax εMag εPhase : ℝ) :
    AreFreqApproxEquiv P δ₁ α₁ β₁ δ₂ α₂ β₂ ωMax εMag εPhase ↔
      0 < ωMax ∧ 0 ≤ εMag ∧ 0 ≤ εPhase ∧ ∀ ω ∈ Set.Ioc 0 ωMax, ∀ i j : Fin 2,
        |transferGainMag P δ₁ α₁ β₁ i j ω - transferGainMag P δ₂ α₂ β₂ i j ω| ≤ εMag ∧
        |transferGainPhase P δ₁ α₁ β₁ i j ω - transferGainPhase P δ₂ α₂ β₂ i j ω| ≤ εPhase :=
  Iff.rfl
@[simp, grind =] theorem areFreqApproxEquiv_iff (P : PipeParams)
    (δ₁ α₁ β₁ δ₂ α₂ β₂ ωMax εMag εPhase : ℝ) :
    AreFreqApproxEquiv P δ₁ α₁ β₁ δ₂ α₂ β₂ ωMax εMag εPhase ↔
      0 < ωMax ∧ 0 ≤ εMag ∧ 0 ≤ εPhase ∧ ∀ ω ∈ Set.Ioc 0 ωMax, ∀ i j : Fin 2,
        |transferGainMag P δ₁ α₁ β₁ i j ω - transferGainMag P δ₂ α₂ β₂ i j ω| ≤ εMag ∧
        |transferGainPhase P δ₁ α₁ β₁ i j ω - transferGainPhase P δ₂ α₂ β₂ i j ω| ≤ εPhase :=
  Iff.rfl

/-- Reflexivity of `AreFreqApproxEquiv` for $\omega_{\max} > 0$ and nonnegative tolerances. -/
theorem areFreqApproxEquiv_refl (P : PipeParams) (δ α β : ℝ) {ωMax εMag εPhase : ℝ}
    (hω : 0 < ωMax) (hεM : 0 ≤ εMag) (hεP : 0 ≤ εPhase) :
    AreFreqApproxEquiv P δ α β δ α β ωMax εMag εPhase :=
  ⟨hω, hεM, hεP, fun _ _ _ _ ↦ by simp only [sub_self, abs_zero]; exact ⟨hεM, hεP⟩⟩

/-- Symmetry of `AreFreqApproxEquiv`. -/
theorem AreFreqApproxEquiv.symm {P : PipeParams} {δ₁ α₁ β₁ δ₂ α₂ β₂ ωMax εMag εPhase : ℝ}
    (h : AreFreqApproxEquiv P δ₁ α₁ β₁ δ₂ α₂ β₂ ωMax εMag εPhase) :
    AreFreqApproxEquiv P δ₂ α₂ β₂ δ₁ α₁ β₁ ωMax εMag εPhase :=
  ⟨h.1, h.2.1, h.2.2.1, fun ω hω i j ↦ by
    obtain ⟨hm, hp⟩ := h.2.2.2 ω hω i j; rw [abs_sub_comm] at hm hp; exact ⟨hm, hp⟩⟩

/-- Triangle inequality for `AreFreqApproxEquiv` with summed amplitude and phase tolerances. -/
theorem AreFreqApproxEquiv.trans {P : PipeParams}
    {δ₁ α₁ β₁ δ₂ α₂ β₂ δ₃ α₃ β₃ ωMax εMag₁ εPhase₁ εMag₂ εPhase₂ : ℝ}
    (h12 : AreFreqApproxEquiv P δ₁ α₁ β₁ δ₂ α₂ β₂ ωMax εMag₁ εPhase₁)
    (h23 : AreFreqApproxEquiv P δ₂ α₂ β₂ δ₃ α₃ β₃ ωMax εMag₂ εPhase₂) :
    AreFreqApproxEquiv P δ₁ α₁ β₁ δ₃ α₃ β₃ ωMax (εMag₁ + εMag₂) (εPhase₁ + εPhase₂) :=
  ⟨h12.1, add_nonneg h12.2.1 h23.2.1, add_nonneg h12.2.2.1 h23.2.2.1, fun ω hω i j ↦
    ⟨(abs_sub_le _ _ _).trans (add_le_add (h12.2.2.2 ω hω i j).1 (h23.2.2.2 ω hω i j).1),
     (abs_sub_le _ _ _).trans (add_le_add (h12.2.2.2 ω hω i j).2 (h23.2.2.2 ω hω i j).2)⟩⟩

end GasNetwork

end Papers.arxiv_2305_06658
