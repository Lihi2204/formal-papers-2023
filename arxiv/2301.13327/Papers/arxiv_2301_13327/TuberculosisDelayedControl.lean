module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, Helmut Maurer,
   "Optimization Over the Pareto Front of Nonconvex Multi-objective Optimal Control Problems",
   arXiv:2301.13327, https://arxiv.org/abs/2301.13327. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13327.EssentialIntervalAndBisection
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compartmental Tuberculosis Model with State and Control Delays

This module formalizes Section 4.2 (`\label{sec:TB}`, lines 699–1000) of Kaya and Maurer,
*Optimization Over the Pareto Front of Nonconvex Multi-objective Optimal Control Problems*
(`arXiv:2301.13327`):

- **Augmented 6-state delayed TB dynamical system (`\eqref{dynamics}`, `\eqref{R}`,
  `\eqref{initial-condition}`, `\eqref{control-constraint}`, `\eqref{augmented_dyn}`, Table 1)**:
  augmented state vector `x(t) = (S(t), L₁(t), I(t), L₂(t), x₅(t), x₆(t))` in
  `EuclideanSpace ℝ (Fin 6)` with recovered compartment
  `R(t) := N - S(t) - L₁(t) - I(t) - L₂(t)` (`tbRecovered`), two
  box-constrained controls `u(t) = (u₁(t), u₂(t)) ∈ [0, 1]²` (`tbControlConstraint`), fixed
  terminal horizon constraint `t_f = 5` (`tbTermConstraint`), state delay `d_I = 0.1` and
  control delays `d_{u₁} = d_{u₂} = 0.2`, initial history `tbInitState` satisfying
  `R(0) = N / 120` (`tbInitState_recovered`), feasible trajectory set `tbFeasibleSet`
  instantiating `feasibleSet` (`mem_tbFeasibleSet_iff`), and competing Lagrange-to-Mayer
  objectives `φ₁ = x₅(t_f)` and `φ₂ = x₆(t_f)` (`tbObjectives`, `tbMasterObj`).
- **Delayed Pontryagin Hamiltonian and adjoint system (`\eqref{Hamiltonian}`,
  `\eqref{adjoint-equation}`, `\eqref{adjoint-equation-I}`, lines 860–894)**:
  `tbHamiltonian`, equivalence to canonical `Dynamics.pontryaginHamiltonian`
  (`tbHamiltonian_eq_pontryaginHamiltonian`), exact partial derivatives with respect to all state
  and delayed-state variables `S, L₁, I, L₂, x₅, x₆, y₃` (`tbHamiltonian_deriv_S`,
  `tbHamiltonian_deriv_L1`, `tbHamiltonian_deriv_I`, `tbHamiltonian_deriv_L2`,
  `tbHamiltonian_deriv_x₄`, `tbHamiltonian_deriv_x₅`, `tbHamiltonian_deriv_y3`), and constancy
  of costates `λ₅(t) = λ̄₅` and `λ₆(t) = λ̄₆` (`tbAdjoint_five_six_const`).
- **Control switching functions and terminal zero-control property (`\eqref{switching-functions}`,
  `\eqref{control-law}`, lines 895–925)**:
  derivation of `∂H/∂u_k` and `∂H/∂v_k` (`tbHamiltonian_deriv_u₁`, `tbHamiltonian_deriv_u₂`,
  `tbHamiltonian_deriv_v₁`, `tbHamiltonian_deriv_v₂`), switching functions `tbSwitchingFun` and
  their exact representation `∂H/∂u_k [t] + χ_{[0, t_f - d_{u_k}]}(t) ∂H/∂v_k [t + d_{u_k}]`
  (`tbSwitchingFun_one_eq_deriv_add`, `tbSwitchingFun_two_eq_deriv_add`), bang–bang control law
  `tb_control_law_minimizer_iff`, vanishing of optimal controls on the terminal delay interval
  `(t_f - d_{u_k}, t_f]` (`tb_terminal_interval_control_zero`,
  `tb_terminal_interval_control_zero_of_weights`), and unconditional non-degenerate witness
  `exists_tb_control_law_terminal_zero_witness`.

## Main declarations

- `tbRecovered`, `tbDynamics`, `tbInitState`, `tbInitState_recovered`, `tbInitControl`,
  `tbTermConstraint`, `tbControlConstraint`, `tbFeasibleSet`, `mem_tbFeasibleSet_iff`,
  `tbObjectives`, `tbMasterObj`.
- `tbPopN`, `tbRateMu`, `tbRateDelta`, `tbPropPhi`, `tbRateOmega`, `tbRateOmegaR`,
  `tbFactorSigma`, `tbFactorSigmaR`, `tbRateTau0`, `tbRateTau1`, `tbRateTau2`,
  `tbEffEps1`, `tbEffEps2`, `tbHorizonTf`, `tbDelayI`, `tbDelayU1`, `tbDelayU2`,
  `tbWeightA11`, `tbWeightA12`, `tbWeightA21`, `tbWeightA22`.
- `tbHamiltonian`, `tbHamiltonian_eq_pontryaginHamiltonian`, `tbHamiltonian_deriv_S`,
  `tbHamiltonian_deriv_L1`, `tbHamiltonian_deriv_I`, `tbHamiltonian_deriv_L2`,
  `tbHamiltonian_deriv_x₄`, `tbHamiltonian_deriv_x₅`, `tbHamiltonian_deriv_y3`,
  `tbAdjoint_five_six_const`, `tbHamiltonian_deriv_u₁`, `tbHamiltonian_deriv_u₂`,
  `tbHamiltonian_deriv_v₁`, `tbHamiltonian_deriv_v₂`.
- `tbSwitchingFun`, `tbSwitchingFun_one_eq_deriv_add`, `tbSwitchingFun_two_eq_deriv_add`,
  `tbControlLaw`, `tb_control_law_minimizer_iff`, `tb_terminal_interval_control_zero`,
  `tb_terminal_interval_control_zero_of_weights`, `exists_tb_control_law_terminal_zero_witness`,
  `tb_essential_interval_bounds`, `tb_master_objective_eval`.

## Source correspondence

- `optim_over_PF.tex` (`arXiv:2301.13327`, Section 4.2):
  - Compartmental TB dynamics `\eqref{dynamics}`, recovered population `\eqref{R}`, initial
    history `\eqref{initial-condition}`, Table 1 (`\ref{table:parameters}`), control constraints
    `\eqref{control-constraint}`, augmented cost dynamics `\eqref{augmented_dyn}`, and delayed
    feasible set (lines 737–850): `tbRecovered`, `tbDynamics`, `tbInitState`,
    `tbInitState_recovered`, `tbInitControl`, `tbTermConstraint`, `tbControlConstraint`,
    `tbFeasibleSet`, `mem_tbFeasibleSet_iff`, `tbObjectives`, `tbMasterObj`, and Table 1
    parameter constants.
  - Delayed Hamiltonian `\eqref{Hamiltonian}` and adjoint equations `\eqref{adjoint-equation}`–
    `\eqref{adjoint-equation-I}` (lines 860–894): `tbHamiltonian`,
    `tbHamiltonian_eq_pontryaginHamiltonian`, `tbHamiltonian_deriv_S`,
    `tbHamiltonian_deriv_L1`, `tbHamiltonian_deriv_I`, `tbHamiltonian_deriv_L2`,
    `tbHamiltonian_deriv_x₄`, `tbHamiltonian_deriv_x₅`, `tbHamiltonian_deriv_y3`,
    `tbAdjoint_five_six_const`.
  - Switching functions `\eqref{switching-functions}` and control law `\eqref{control-law}`
    (lines 895–925): `tbHamiltonian_deriv_u₁`, `tbHamiltonian_deriv_u₂`,
    `tbHamiltonian_deriv_v₁`, `tbHamiltonian_deriv_v₂`, `tbSwitchingFun`,
    `tbSwitchingFun_one_eq_deriv_add`, `tbSwitchingFun_two_eq_deriv_add`, `tbControlLaw`,
    `tb_control_law_minimizer_iff`, `tb_terminal_interval_control_zero`,
    `tb_terminal_interval_control_zero_of_weights`, `exists_tb_control_law_terminal_zero_witness`.

## Formalization Notes

- None affecting formal statements (minor typographical slips in the prose at line 891 writing
  `∂H/∂I [t + d_I]` instead of `∂H/∂y_3 [t + d_I]` in `\eqref{adjoint-equation-I}`, at line 893
  writing `λ_6^w(t) = λ̄_5^w` instead of `λ̄_6^w`, and at line 975 writing `w_0 = 0.5709` instead
  of `w_0 = 0.5251` are resolved consistently with `\eqref{Hamiltonian}`,
  `\eqref{switching-functions}`, and Table 2).
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2301_13327

/-! ### Published TB model parameter values (Table 1, `\ref{table:parameters}`, lines 783–804) -/

section TBConstants

/-- Total population `N = 30000` (Table 1, line 797). -/
def tbPopN : ℝ := 30000

/-- Natural death and birth rate `μ = 1 / 70` yr⁻¹ (Table 1, line 786). -/
noncomputable def tbRateMu : ℝ := 1 / 70

/-- Rate `δ = 12` yr⁻¹ at which individuals leave early latent stage `L₁` (Table 1, line 787). -/
def tbRateDelta : ℝ := 12

/-- Proportion `ϕ = 0.05` of individuals progressing directly to active TB `I`
(Table 1, line 788). -/
noncomputable def tbPropPhi : ℝ := 5 / 100

/-- Endogenous reactivation rate `ω = 0.0002` yr⁻¹ for persistent latent infections `L₂`
(Table 1, line 789). -/
noncomputable def tbRateOmega : ℝ := 2 / 10000

/-- Endogenous reactivation rate `ω_R = 0.00002` yr⁻¹ for treated individuals `R`
(Table 1, line 790). -/
noncomputable def tbRateOmegaR : ℝ := 2 / 100000

/-- Reinfection reduction factor `σ = 0.25` for `L₂` (Table 1, line 792). -/
noncomputable def tbFactorSigma : ℝ := 25 / 100

/-- Exogenous reinfection rate `σ_R = 0.25` for treated individuals `R` (Table 1, line 793). -/
noncomputable def tbFactorSigmaR : ℝ := 25 / 100

/-- Recovery rate `τ₀ = 2` yr⁻¹ under treatment of active TB `I` (Table 1, line 794). -/
def tbRateTau0 : ℝ := 2

/-- Recovery rate `τ₁ = 2` yr⁻¹ under treatment of early latent `L₁` (Table 1, line 795). -/
def tbRateTau1 : ℝ := 2

/-- Recovery rate `τ₂ = 1` yr⁻¹ under treatment of persistent latent `L₂` (Table 1, line 796). -/
def tbRateTau2 : ℝ := 1

/-- Treatment efficacy `ε₁ = 0.5` for early latent `L₁` (Table 1, line 798). -/
noncomputable def tbEffEps1 : ℝ := 5 / 10

/-- Treatment efficacy `ε₂ = 0.5` for persistent latent `L₂` (Table 1, line 799). -/
noncomputable def tbEffEps2 : ℝ := 5 / 10

/-- Simulation horizon `t_f = 5` years (Table 1, line 800). -/
def tbHorizonTf : ℝ := 5

/-- Diagnosis delay `d_I = 0.1` years in active TB compartment `I` (Table 1, line 801). -/
noncomputable def tbDelayI : ℝ := 1 / 10

/-- Diagnosis and treatment commencement delay `d_{u₁} = 0.2` years for `L₁`
(Table 1, line 802). -/
noncomputable def tbDelayU1 : ℝ := 2 / 10

/-- Prophylactic treatment delay `d_{u₂} = 0.2` years for `L₂` (Table 1, line 803). -/
noncomputable def tbDelayU2 : ℝ := 2 / 10

/-- First objective control weight `a₁₁ = 10` (line 926). -/
def tbWeightA11 : ℝ := 10

/-- First objective control weight `a₁₂ = 10` (line 926). -/
def tbWeightA12 : ℝ := 10

/-- Second objective control weight `a₂₁ = 1000` (line 926). -/
def tbWeightA21 : ℝ := 1000

/-- Second objective control weight `a₂₂ = 1000` (line 926). -/
def tbWeightA22 : ℝ := 1000

end TBConstants

/-! ### Augmented 6-state delayed TB dynamics, initial history, and objectives -/

section TBDynamics

/-- Recovered population `R(t) := N - S(t) - L₁(t) - I(t) - L₂(t)` from the first four components
of the augmented state `x = (S, L₁, I, L₂, x₅, x₆)` (equation `\eqref{R}`, line 762). -/
def tbRecovered (N : ℝ) (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  N - x 0 - x 1 - x 2 - x 3

/-- Augmented 6-dimensional delayed TB dynamics combining `\eqref{dynamics}` (lines 741–750),
`\eqref{R}` (line 762), and the running-cost states `\eqref{augmented_dyn}` (lines 832–833),
evaluated at current state `x`, delayed state `y_I` (`y_I(2) = I(t - d_I)`), current control
`u = (u₁, u₂)`, and delayed controls `v_u1` (`v_u1(0) = u₁(t - d_{u₁})`) and `v_u2`
(`v_u2(1) = u₂(t - d_{u₂})`). -/
noncomputable def tbDynamics
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x y_I : EuclideanSpace ℝ (Fin 6))
    (u v_u1 v_u2 : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 6) :=
  let R := tbRecovered N x
  WithLp.toLp 2 ![
    μ * N - (β / N) * x 2 * x 0 - μ * x 0,
    (β / N) * x 2 * (x 0 + σ * x 3 + σ_R * R) - (δ + τ₁ + ε₁ * v_u1 0 + μ) * x 1,
    ϕ * δ * x 1 + ω * x 3 + ω_R * R - τ₀ * y_I 2 + μ * x 2,
    (1 - ϕ) * δ * x 1 - σ * (β / N) * x 2 * x 3 - (ω + ε₂ * v_u2 1 + τ₂ + μ) * x 3,
    x 2 + x 3 + a₁₁ * u 0 + a₁₂ * u 1,
    x 2 + x 3 + a₂₁ * u 0 + a₂₂ * u 1
  ]

/-- Initial state history `(76 N / 120, 36 N / 120, 5 N / 120, 2 N / 120, 0, 0)` on `[-d_I, 0]`
(equation `\eqref{initial-condition}`, lines 772–773, augmented with `x₅(0) = x₆(0) = 0`). -/
noncomputable def tbInitState (N : ℝ) : ℝ → EuclideanSpace ℝ (Fin 6) :=
  fun _ ↦ WithLp.toLp 2 ![76 * N / 120, 36 * N / 120, 5 * N / 120, 2 * N / 120, 0, 0]

/-- Exact consistency of the initial recovered population `R(0) = N / 120` with the initial
compartment fractions `(76/120, 36/120, 5/120, 2/120)` in `\eqref{initial-condition}` (line 772). -/
theorem tbInitState_recovered (N t : ℝ) :
    tbRecovered N (tbInitState N t) = N / 120 := by
  simp [tbRecovered, tbInitState]
  ring

/-- Initial control history `u_k(t) = 0` for `t ∈ [-d_{u_k}, 0)` (equation
`\eqref{initial-condition}`, line 774). -/
noncomputable def tbInitControl : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![0, 0]

/-- Terminal equality constraint `t - t_f = 0` fixing the simulation horizon at `t_f`
(Table 1, line 800, where `t_f = tbHorizonTf = 5`). -/
def tbTermConstraint
    (t_f : ℝ) (_x₀ _x_f : EuclideanSpace ℝ (Fin 6)) (t : ℝ) : Fin 1 → ℝ :=
  ![t - t_f]

/-- Box control constraints `0 ≤ u_k(t) ≤ 1` (`k = 1, 2`) written as
`(-u₁, u₁ - 1, -u₂, u₂ - 1) ≤ 0` (equation `\eqref{control-constraint}`, line 815). -/
def tbControlConstraint
    (_x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : Fin 4 → ℝ :=
  ![-u 0, u 0 - 1, -u 1, u 1 - 1]

/-- Feasible trajectory set of the delayed tuberculosis optimal control problem parameterized by
the transmission coefficient `β` (Section 4.2, `\eqref{dynamics}`–`\eqref{control-constraint}`,
Table 1, lines 737–850), realized via `feasibleSet` with `d_I = 0.1`,
`d_{u₁} = d_{u₂} = 0.2`, fixed horizon `t_f = 5`, initial histories `(tbInitState tbPopN,
tbInitControl)`, and box control constraints `tbControlConstraint`. -/
noncomputable def tbFeasibleSet (β : ℝ) : Set (Trajectory 6 2) :=
  feasibleSet tbHorizonTf tbDelayI tbDelayU1
    (fun x y_I u v_u _t ↦
      tbDynamics tbPopN β tbRateMu tbRateDelta tbPropPhi tbRateOmega tbRateOmegaR
        tbFactorSigma tbFactorSigmaR tbRateTau0 tbRateTau1 tbRateTau2 tbEffEps1 tbEffEps2
        tbWeightA11 tbWeightA12 tbWeightA21 tbWeightA22 x y_I u v_u v_u)
    (tbInitState tbPopN) tbInitControl (tbTermConstraint tbHorizonTf)
    (fun _ _ _ ↦ Fin.elim0) tbControlConstraint (fun _ _ ↦ Fin.elim0)

/-- Characterization of membership in `tbFeasibleSet β`, simplifying the terminal equality
constraint to `z.2.2 = tbHorizonTf` and the box control constraints to `0 ≤ u_k(t) ≤ 1` a.e.
on `[0, z.2.2]`. -/
theorem mem_tbFeasibleSet_iff {β : ℝ} {z : Trajectory 6 2} :
    z ∈ tbFeasibleSet β ↔
      0 ≤ z.2.2 ∧ z.2.2 ≤ tbHorizonTf ∧
      AbsolutelyContinuousOnInterval z.1 0 z.2.2 ∧
      MemLp (deriv z.1) ⊤ (volume.restrict (Icc 0 z.2.2)) ∧
      ContinuousOn z.1 (Icc (-tbDelayI) z.2.2) ∧
      MemLp z.2.1 ⊤ (volume.restrict (Icc 0 z.2.2)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2),
        HasDerivAt z.1
          (tbDynamics tbPopN β tbRateMu tbRateDelta tbPropPhi tbRateOmega tbRateOmegaR
            tbFactorSigma tbFactorSigmaR tbRateTau0 tbRateTau1 tbRateTau2 tbEffEps1 tbEffEps2
            tbWeightA11 tbWeightA12 tbWeightA21 tbWeightA22
            (z.1 t) (z.1 (t - tbDelayI)) (z.2.1 t) (z.2.1 (t - tbDelayU1))
            (z.2.1 (t - tbDelayU2))) t) ∧
      (∀ t ∈ Icc (-tbDelayI) 0, z.1 t = tbInitState tbPopN t) ∧
      (∀ t ∈ Ico (-tbDelayU1) 0, z.2.1 t = tbInitControl t) ∧
      z.2.2 = tbHorizonTf ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2),
        0 ≤ z.2.1 t 0 ∧ z.2.1 t 0 ≤ 1 ∧ 0 ≤ z.2.1 t 1 ∧ z.2.1 t 1 ≤ 1) := by
  rw [tbFeasibleSet, mem_feasibleSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hterm :
      (∀ k : Fin 1, tbTermConstraint tbHorizonTf (z.1 0) (z.1 z.2.2) z.2.2 k = 0) ↔
        z.2.2 = tbHorizonTf := by
    simp only [Fin.forall_fin_one, tbTermConstraint, Matrix.cons_val_zero, sub_eq_zero]
  have hctrl :
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2),
        ∀ k : Fin 4, tbControlConstraint (z.1 t) (z.2.1 t) t k ≤ 0) ↔
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2),
        0 ≤ z.2.1 t 0 ∧ z.2.1 t 0 ≤ 1 ∧ 0 ≤ z.2.1 t 1 ∧ z.2.1 t 1 ≤ 1) := by
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun t ↦ ?_)
    constructor
    · intro hk
      have h0 : -z.2.1 t 0 ≤ 0 := hk 0
      have h1 : z.2.1 t 0 - 1 ≤ 0 := hk 1
      have h2 : -z.2.1 t 1 ≤ 0 := hk 2
      have h3 : z.2.1 t 1 - 1 ≤ 0 := hk 3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩ k
      fin_cases k
      · exact neg_nonpos.mpr h0
      · exact sub_nonpos.mpr h1
      · exact neg_nonpos.mpr h2
      · exact sub_nonpos.mpr h3
  simp only [hterm, hctrl, IsEmpty.forall_iff]
  exact ⟨fun ⟨ht, _, hc, _⟩ ↦ ⟨ht, hc⟩, fun ⟨ht, hc⟩ ↦ ⟨ht, trivial, hc, fun _ _ ↦ trivial⟩⟩

/-- Competing Mayer objective functionals `φ₁(x(t_f), t_f) = x₅(t_f)` and
`φ₂(x(t_f), t_f) = x₆(t_f)` for the TB optimal control problem (lines 838–839). -/
def tbObjectives : Fin 2 → EuclideanSpace ℝ (Fin 6) → ℝ → ℝ :=
  ![fun x _ ↦ x 4, fun x _ ↦ x 5]

/-- Decision maker's master objective `φ₀ = φ₁² + φ₂²` on the TB Pareto front (line 845). -/
def tbMasterObj (z : Trajectory 6 2) : ℝ :=
  (mayerObj tbObjectives z 0) ^ 2 + (mayerObj tbObjectives z 1) ^ 2

end TBDynamics

/-! ### Delayed Pontryagin Hamiltonian, adjoint constancy, and switching functions -/

section TBHamiltonianAndSwitching

/-- Delayed Pontryagin Hamiltonian `H(x, y₃, λ, u₁, v₁, u₂, v₂)` for the TB optimal control
problem (equation `\eqref{Hamiltonian}`, lines 860–873). -/
noncomputable def tbHamiltonian
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) : ℝ :=
  let R := tbRecovered N x
  lam 0 * (μ * N - (β / N) * x 2 * x 0 - μ * x 0) +
    lam 1 * ((β / N) * x 2 * (x 0 + σ * x 3 + σ_R * R) - (δ + τ₁ + ε₁ * v₁ + μ) * x 1) +
    lam 2 * (ϕ * δ * x 1 + ω * x 3 + ω_R * R - τ₀ * y₃ + μ * x 2) +
    lam 3 * ((1 - ϕ) * δ * x 1 - σ * (β / N) * x 2 * x 3 - (ω + ε₂ * v₂ + τ₂ + μ) * x 3) +
    lam 4 * (x 2 + x 3 + a₁₁ * u₁ + a₁₂ * u₂) +
    lam 5 * (x 2 + x 3 + a₂₁ * u₁ + a₂₂ * u₂)

private lemma tbCons6_0 (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) : ![a₀, a₁, a₂, a₃, a₄, a₅] 0 = a₀ := rfl

private lemma tbCons6_1 (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) : ![a₀, a₁, a₂, a₃, a₄, a₅] 1 = a₁ := rfl

private lemma tbCons6_2 (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) : ![a₀, a₁, a₂, a₃, a₄, a₅] 2 = a₂ := rfl

private lemma tbCons6_3 (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) : ![a₀, a₁, a₂, a₃, a₄, a₅] 3 = a₃ := rfl

private lemma tbCons6_4 (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) : ![a₀, a₁, a₂, a₃, a₄, a₅] 4 = a₄ := rfl

private lemma tbCons6_5 (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) : ![a₀, a₁, a₂, a₃, a₄, a₅] 5 = a₅ := rfl

private lemma tbCons2_0 (a₀ a₁ : ℝ) : ![a₀, a₁] 0 = a₀ := rfl

private lemma tbCons2_1 (a₀ a₁ : ℝ) : ![a₀, a₁] 1 = a₁ := rfl

/-- Equivalence between `tbHamiltonian` and the canonical `Dynamics.pontryaginHamiltonian` with
zero running cost `L = 0` evaluated at `tbDynamics` with delayed state `(0, 0, y₃, 0, 0, 0)`,
current control `(u₁, u₂)`, and delayed controls `(v₁, 0)`, `(0, v₂)`. -/
theorem tbHamiltonian_eq_pontryaginHamiltonian
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      x y₃ lam u₁ v₁ u₂ v₂ =
      Dynamics.pontryaginHamiltonian
        (fun _ x' u' ↦
          tbDynamics N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
            x' (WithLp.toLp 2 ![0, 0, y₃, 0, 0, 0]) u'
            (WithLp.toLp 2 ![v₁, 0]) (WithLp.toLp 2 ![0, v₂]))
        (fun _ _ _ ↦ 0) 0 x lam (WithLp.toLp 2 ![u₁, u₂]) := by
  rw [Dynamics.pontryaginHamiltonian_apply, PiLp.inner_apply]
  simp only [zero_add, Fin.sum_univ_six, RCLike.inner_apply, conj_trivial]
  dsimp only [tbHamiltonian, tbDynamics, tbRecovered]
  simp only [tbCons6_0, tbCons6_1, tbCons6_2, tbCons6_3, tbCons6_4, tbCons6_5,
    tbCons2_0, tbCons2_1]
  ring

private lemma tbHamiltonian_hasDerivAt_linear
    (f : ℝ → ℝ) (c d x₀ : ℝ) (hf : ∀ s : ℝ, f s = c + d * s) :
    HasDerivAt f d x₀ := by
  have heq : f = fun s : ℝ ↦ c + d * s := funext hf
  rw [heq]
  exact ((hasDerivAt_const x₀ c).add ((hasDerivAt_id x₀).const_mul d)).congr_deriv (by ring)

private lemma tbHamiltonian_hasDerivAt_quadratic
    (f : ℝ → ℝ) (c₀ c₁ c₂ x₀ : ℝ) (hf : ∀ s : ℝ, f s = c₀ + c₁ * s + c₂ * (s * s)) :
    HasDerivAt f (c₁ + 2 * c₂ * x₀) x₀ := by
  have heq : f = fun s : ℝ ↦ c₀ + c₁ * s + c₂ * (s * s) := funext hf
  rw [heq]
  exact (((hasDerivAt_const x₀ c₀).add ((hasDerivAt_id x₀).const_mul c₁)).add
    (((hasDerivAt_id x₀).mul (hasDerivAt_id x₀)).const_mul c₂)).congr_deriv
      (by simp only [id_eq]; ring)

/-- Partial derivative `∂H/∂S`, appearing in the adjoint equation `λ̇_S(t) = -∂H/∂S [t]`
(`\eqref{adjoint-equation}`, line 879). -/
theorem tbHamiltonian_deriv_S
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (WithLp.toLp 2 ![s, x 1, x 2, x 3, x 4, x 5]) y₃ lam u₁ v₁ u₂ v₂)
      (-(lam 0 * ((β / N) * x 2 + μ)) + lam 1 * ((β / N) * x 2 * (1 - σ_R)) - lam 2 * ω_R)
      (x 0) :=
  tbHamiltonian_hasDerivAt_linear _
    (tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      (WithLp.toLp 2 ![0, x 1, x 2, x 3, x 4, x 5]) y₃ lam u₁ v₁ u₂ v₂)
    _ (x 0) fun s ↦ by
      dsimp only [tbHamiltonian, tbRecovered]
      simp only [tbCons6_0, tbCons6_1, tbCons6_2, tbCons6_3]
      ring

/-- Partial derivative `∂H/∂L₁`, appearing in the adjoint equation `λ̇_{L₁}(t) = -∂H/∂L₁ [t]`
(`\eqref{adjoint-equation}`, line 880). -/
theorem tbHamiltonian_deriv_L1
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (WithLp.toLp 2 ![x 0, s, x 2, x 3, x 4, x 5]) y₃ lam u₁ v₁ u₂ v₂)
      (-(lam 1 * ((β / N) * x 2 * σ_R + δ + τ₁ + ε₁ * v₁ + μ)) +
        lam 2 * (ϕ * δ - ω_R) + lam 3 * ((1 - ϕ) * δ))
      (x 1) :=
  tbHamiltonian_hasDerivAt_linear _
    (tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      (WithLp.toLp 2 ![x 0, 0, x 2, x 3, x 4, x 5]) y₃ lam u₁ v₁ u₂ v₂)
    _ (x 1) fun s ↦ by
      dsimp only [tbHamiltonian, tbRecovered]
      simp only [tbCons6_0, tbCons6_1, tbCons6_2, tbCons6_3]
      ring

/-- Partial derivative `∂H/∂I`, appearing in the advanced adjoint equation
`λ̇_I(t) = -∂H/∂I [t] - χ_{[0, t_f - d_I]}(t) ∂H/∂y₃ [t + d_I]` (`\eqref{adjoint-equation-I}`,
lines 890–891). -/
theorem tbHamiltonian_deriv_I
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (WithLp.toLp 2 ![x 0, x 1, s, x 3, x 4, x 5]) y₃ lam u₁ v₁ u₂ v₂)
      (-lam 0 * ((β / N) * x 0) +
        lam 1 * ((β / N) * (x 0 + σ * x 3 + σ_R * (tbRecovered N x - x 2))) +
        lam 2 * (μ - ω_R) - lam 3 * (σ * (β / N) * x 3) + lam 4 + lam 5)
      (x 2) := by
  let c₀ :=
    tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      (WithLp.toLp 2 ![x 0, x 1, 0, x 3, x 4, x 5]) y₃ lam u₁ v₁ u₂ v₂
  let c₁ :=
    -lam 0 * ((β / N) * x 0) +
      lam 1 * ((β / N) * (x 0 + σ * x 3 + σ_R * (N - x 0 - x 1 - x 3))) +
      lam 2 * (μ - ω_R) - lam 3 * (σ * (β / N) * x 3) + lam 4 + lam 5
  let c₂ := -(lam 1 * ((β / N) * σ_R))
  refine (tbHamiltonian_hasDerivAt_quadratic _ c₀ c₁ c₂ (x 2) fun s ↦ ?_).congr_deriv ?_
  · dsimp only [c₀, c₁, c₂, tbHamiltonian, tbRecovered]
    simp only [tbCons6_0, tbCons6_1, tbCons6_2, tbCons6_3]
    ring
  · simp only [c₁, c₂, tbRecovered]
    ring

/-- Partial derivative `∂H/∂L₂`, appearing in the adjoint equation `λ̇_{L₂}(t) = -∂H/∂L₂ [t]`
(`\eqref{adjoint-equation}`, line 881). -/
theorem tbHamiltonian_deriv_L2
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (WithLp.toLp 2 ![x 0, x 1, x 2, s, x 4, x 5]) y₃ lam u₁ v₁ u₂ v₂)
      (lam 1 * ((β / N) * x 2 * (σ - σ_R)) + lam 2 * (ω - ω_R) -
        lam 3 * (σ * (β / N) * x 2 + ω + ε₂ * v₂ + τ₂ + μ) + lam 4 + lam 5)
      (x 3) :=
  tbHamiltonian_hasDerivAt_linear _
    (tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      (WithLp.toLp 2 ![x 0, x 1, x 2, 0, x 4, x 5]) y₃ lam u₁ v₁ u₂ v₂)
    _ (x 3) fun s ↦ by
      dsimp only [tbHamiltonian, tbRecovered]
      simp only [tbCons6_0, tbCons6_1, tbCons6_2, tbCons6_3]
      ring

/-- Partial derivative `∂H/∂x₅ = 0`, yielding the adjoint equation `λ̇_{x₅}(t) = 0` (line 884). -/
theorem tbHamiltonian_deriv_x₄
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (WithLp.toLp 2 ![x 0, x 1, x 2, x 3, s, x 5]) y₃ lam u₁ v₁ u₂ v₂)
      0 (x 4) := by
  have heq :
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (WithLp.toLp 2 ![x 0, x 1, x 2, x 3, s, x 5]) y₃ lam u₁ v₁ u₂ v₂) =
        fun _ : ℝ ↦
          tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
            x y₃ lam u₁ v₁ u₂ v₂ := by
    ext s
    simp only [tbHamiltonian, tbRecovered]
    rfl
  rw [heq]
  exact hasDerivAt_const (x 4) _

/-- Partial derivative `∂H/∂x₆ = 0`, yielding the adjoint equation `λ̇_{x₆}(t) = 0` (line 885). -/
theorem tbHamiltonian_deriv_x₅
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (WithLp.toLp 2 ![x 0, x 1, x 2, x 3, x 4, s]) y₃ lam u₁ v₁ u₂ v₂)
      0 (x 5) := by
  have heq :
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (WithLp.toLp 2 ![x 0, x 1, x 2, x 3, x 4, s]) y₃ lam u₁ v₁ u₂ v₂) =
        fun _ : ℝ ↦
          tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
            x y₃ lam u₁ v₁ u₂ v₂ := by
    ext s
    simp only [tbHamiltonian, tbRecovered]
    rfl
  rw [heq]
  exact hasDerivAt_const (x 5) _

/-- Partial derivative `∂H/∂y₃ = -τ₀ λ_I` with respect to the delayed infectious state
`y₃(t) = I(t - d_I)`, appearing at `t + d_I` in the advanced adjoint equation
`\eqref{adjoint-equation-I}` (line 891). -/
theorem tbHamiltonian_deriv_y3
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          x s lam u₁ v₁ u₂ v₂)
      (-τ₀ * lam 2) y₃ :=
  tbHamiltonian_hasDerivAt_linear _
    (tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      x 0 lam u₁ v₁ u₂ v₂)
    _ y₃ fun s ↦ by simp only [tbHamiltonian]; ring

/-- Constancy of the running-cost adjoint variables `λ₅(t) = λ₅(0)` and `λ₆(t) = λ₆(0)` on
`[0, t_f]` from `λ̇₅(t) = 0` and `λ̇₆(t) = 0` (lines 884–885, 893). -/
theorem tbAdjoint_five_six_const
    {lam : ℝ → EuclideanSpace ℝ (Fin 6)} {t_f : ℝ}
    (hdiff₅ : ∀ t ∈ Icc 0 t_f, HasDerivAt (fun s ↦ lam s 4) 0 t)
    (hdiff₆ : ∀ t ∈ Icc 0 t_f, HasDerivAt (fun s ↦ lam s 5) 0 t) :
    ∀ t ∈ Icc 0 t_f, lam t 4 = lam 0 4 ∧ lam t 5 = lam 0 5 := by
  intro t ht
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rfl
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ lam s 4) (fun _ ↦ 0) hpos
        (fun s hs ↦ (hdiff₅ s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hdiff₅ s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      have hnum : lam t 4 - lam 0 4 = 0 := by
        have hmul := congrArg (· * (t - 0)) hslope
        rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hpos).ne'] at hmul
        exact hmul.symm
      exact sub_eq_zero.mp hnum
  · rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rfl
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ lam s 5) (fun _ ↦ 0) hpos
        (fun s hs ↦ (hdiff₆ s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hdiff₆ s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      have hnum : lam t 5 - lam 0 5 = 0 := by
        have hmul := congrArg (· * (t - 0)) hslope
        rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hpos).ne'] at hmul
        exact hmul.symm
      exact sub_eq_zero.mp hnum

/-- Partial derivative `∂H/∂u₁ = a₁₁ λ₅ + a₂₁ λ₆` appearing in `\eqref{switching-functions}`
(lines 898–908). -/
theorem tbHamiltonian_deriv_u₁
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          x y₃ lam s v₁ u₂ v₂)
      (a₁₁ * lam 4 + a₂₁ * lam 5) u₁ :=
  tbHamiltonian_hasDerivAt_linear _
    (tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      x y₃ lam 0 v₁ u₂ v₂)
    _ u₁ fun s ↦ by simp only [tbHamiltonian]; ring

/-- Partial derivative `∂H/∂u₂ = a₁₂ λ₅ + a₂₂ λ₆` appearing in `\eqref{switching-functions}`
(lines 898–908). -/
theorem tbHamiltonian_deriv_u₂
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          x y₃ lam u₁ v₁ s v₂)
      (a₁₂ * lam 4 + a₂₂ * lam 5) u₂ :=
  tbHamiltonian_hasDerivAt_linear _
    (tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      x y₃ lam u₁ v₁ 0 v₂)
    _ u₂ fun s ↦ by simp only [tbHamiltonian]; ring

/-- Partial derivative `∂H/∂v₁ = -ε₁ λ_{L₁} L₁` appearing in `\eqref{switching-functions}`
(lines 898–908). -/
theorem tbHamiltonian_deriv_v₁
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          x y₃ lam u₁ s u₂ v₂)
      (-ε₁ * lam 1 * x 1) v₁ :=
  tbHamiltonian_hasDerivAt_linear _
    (tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      x y₃ lam u₁ 0 u₂ v₂)
    _ v₁ fun s ↦ by simp only [tbHamiltonian]; ring

/-- Partial derivative `∂H/∂v₂ = -ε₂ λ_{L₂} L₂` appearing in `\eqref{switching-functions}`
(lines 898–908). -/
theorem tbHamiltonian_deriv_v₂
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (y₃ : ℝ) (lam : EuclideanSpace ℝ (Fin 6))
    (u₁ v₁ u₂ v₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          x y₃ lam u₁ v₁ u₂ s)
      (-ε₂ * lam 3 * x 3) v₂ :=
  tbHamiltonian_hasDerivAt_linear _
    (tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      x y₃ lam u₁ v₁ u₂ 0)
    _ v₂ fun s ↦ by simp only [tbHamiltonian]; ring

/-- Switching function `σ_k^w(t)` for TB control `u_k` (`k = 1, 2`)
(equation `\eqref{switching-functions}`, lines 901–908). -/
noncomputable def tbSwitchingFun
    (a₁k a₂k ε_k lam₅Bar lam₆Bar d_uk t_f : ℝ)
    (lam_Lk L_k : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ t_f - d_uk then
    a₁k * lam₅Bar + a₂k * lam₆Bar - ε_k * lam_Lk (t + d_uk) * L_k (t + d_uk)
  else
    a₁k * lam₅Bar + a₂k * lam₆Bar

/-- Exact representation of the first switching function `σ₁^w(t)` as
`∂H/∂u₁ [t] + χ_{[0, t_f - d_{u₁}]}(t) ∂H/∂v₁ [t + d_{u₁}]` for `t ≥ 0` whenever
`λ₅(t) = λ̄₅` and `λ₆(t) = λ̄₆` (`\eqref{switching-functions}`, lines 898–908). -/
theorem tbSwitchingFun_one_eq_deriv_add
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (d_u₁ t_f lam₅Bar lam₆Bar : ℝ)
    (x lam : ℝ → EuclideanSpace ℝ (Fin 6))
    (y₃ u₁ v₁ u₂ v₂ : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t)
    (hlam₅ : lam t 4 = lam₅Bar) (hlam₆ : lam t 5 = lam₆Bar) :
    tbSwitchingFun a₁₁ a₂₁ ε₁ lam₅Bar lam₆Bar d_u₁ t_f
        (fun s ↦ lam s 1) (fun s ↦ x s 1) t =
      deriv (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (x t) (y₃ t) (lam t) s (v₁ t) (u₂ t) (v₂ t)) (u₁ t) +
      (Icc 0 (t_f - d_u₁)).indicator (fun r ↦
        deriv (fun s : ℝ ↦
          tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
            (x (r + d_u₁)) (y₃ (r + d_u₁)) (lam (r + d_u₁))
            (u₁ (r + d_u₁)) s (u₂ (r + d_u₁)) (v₂ (r + d_u₁)))
          (v₁ (r + d_u₁))) t := by
  have hu₁ :
      deriv (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (x t) (y₃ t) (lam t) s (v₁ t) (u₂ t) (v₂ t)) (u₁ t) =
        a₁₁ * lam t 4 + a₂₁ * lam t 5 :=
    (tbHamiltonian_deriv_u₁ N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      (x t) (y₃ t) (lam t) (u₁ t) (v₁ t) (u₂ t) (v₂ t)).deriv
  rw [hu₁, hlam₅, hlam₆]
  by_cases hle : t ≤ t_f - d_u₁
  · have hmem : t ∈ Icc 0 (t_f - d_u₁) := ⟨ht, hle⟩
    have hv₁ :
        deriv (fun s : ℝ ↦
          tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
            (x (t + d_u₁)) (y₃ (t + d_u₁)) (lam (t + d_u₁))
            (u₁ (t + d_u₁)) s (u₂ (t + d_u₁)) (v₂ (t + d_u₁)))
          (v₁ (t + d_u₁)) =
          -ε₁ * lam (t + d_u₁) 1 * x (t + d_u₁) 1 :=
      (tbHamiltonian_deriv_v₁ N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
        (x (t + d_u₁)) (y₃ (t + d_u₁)) (lam (t + d_u₁))
        (u₁ (t + d_u₁)) (v₁ (t + d_u₁)) (u₂ (t + d_u₁)) (v₂ (t + d_u₁))).deriv
    simp only [tbSwitchingFun, hle, ↓reduceIte, Set.indicator_of_mem hmem]
    rw [hv₁]
    ring
  · have hnot : t ∉ Icc 0 (t_f - d_u₁) := fun h ↦ hle h.2
    simp only [tbSwitchingFun, hle, ↓reduceIte, Set.indicator_of_notMem hnot, add_zero]

/-- Exact representation of the second switching function `σ₂^w(t)` as
`∂H/∂u₂ [t] + χ_{[0, t_f - d_{u₂}]}(t) ∂H/∂v₂ [t + d_{u₂}]` for `t ≥ 0` whenever
`λ₅(t) = λ̄₅` and `λ₆(t) = λ̄₆` (`\eqref{switching-functions}`, lines 898–908). -/
theorem tbSwitchingFun_two_eq_deriv_add
    (N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂ : ℝ)
    (d_u₂ t_f lam₅Bar lam₆Bar : ℝ)
    (x lam : ℝ → EuclideanSpace ℝ (Fin 6))
    (y₃ u₁ v₁ u₂ v₂ : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t)
    (hlam₅ : lam t 4 = lam₅Bar) (hlam₆ : lam t 5 = lam₆Bar) :
    tbSwitchingFun a₁₂ a₂₂ ε₂ lam₅Bar lam₆Bar d_u₂ t_f
        (fun s ↦ lam s 3) (fun s ↦ x s 3) t =
      deriv (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (x t) (y₃ t) (lam t) (u₁ t) (v₁ t) s (v₂ t)) (u₂ t) +
      (Icc 0 (t_f - d_u₂)).indicator (fun r ↦
        deriv (fun s : ℝ ↦
          tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
            (x (r + d_u₂)) (y₃ (r + d_u₂)) (lam (r + d_u₂))
            (u₁ (r + d_u₂)) (v₁ (r + d_u₂)) (u₂ (r + d_u₂)) s)
          (v₂ (r + d_u₂))) t := by
  have hu₂ :
      deriv (fun s : ℝ ↦
        tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
          (x t) (y₃ t) (lam t) (u₁ t) (v₁ t) s (v₂ t)) (u₂ t) =
        a₁₂ * lam t 4 + a₂₂ * lam t 5 :=
    (tbHamiltonian_deriv_u₂ N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
      (x t) (y₃ t) (lam t) (u₁ t) (v₁ t) (u₂ t) (v₂ t)).deriv
  rw [hu₂, hlam₅, hlam₆]
  by_cases hle : t ≤ t_f - d_u₂
  · have hmem : t ∈ Icc 0 (t_f - d_u₂) := ⟨ht, hle⟩
    have hv₂ :
        deriv (fun s : ℝ ↦
          tbHamiltonian N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
            (x (t + d_u₂)) (y₃ (t + d_u₂)) (lam (t + d_u₂))
            (u₁ (t + d_u₂)) (v₁ (t + d_u₂)) (u₂ (t + d_u₂)) s)
          (v₂ (t + d_u₂)) =
          -ε₂ * lam (t + d_u₂) 3 * x (t + d_u₂) 3 :=
      (tbHamiltonian_deriv_v₂ N β μ δ ϕ ω ω_R σ σ_R τ₀ τ₁ τ₂ ε₁ ε₂ a₁₁ a₁₂ a₂₁ a₂₂
        (x (t + d_u₂)) (y₃ (t + d_u₂)) (lam (t + d_u₂))
        (u₁ (t + d_u₂)) (v₁ (t + d_u₂)) (u₂ (t + d_u₂)) (v₂ (t + d_u₂))).deriv
    simp only [tbSwitchingFun, hle, ↓reduceIte, Set.indicator_of_mem hmem]
    rw [hv₂]
    ring
  · have hnot : t ∉ Icc 0 (t_f - d_u₂) := fun h ↦ hle h.2
    simp only [tbSwitchingFun, hle, ↓reduceIte, Set.indicator_of_notMem hnot, add_zero]

/-- Bang–bang TB control law `u_k^w(t) ∈ {0, 1}` when `σ_k^w(t) ≠ 0`
(equation `\eqref{control-law}`, lines 913–918). -/
noncomputable def tbControlLaw (sigma : ℝ) : ℝ :=
  if 0 < sigma then 0 else 1

/-- **TB Hamiltonian minimization control law (`\eqref{control-law}`, lines 912–918)**:
when `σ ≠ 0`, `v ∈ [0, 1]` minimizes `u ↦ σ * u` over `[0, 1]` if and only if
`v = tbControlLaw σ` (`0` when `σ > 0`, and `1` when `σ < 0`). -/
theorem tb_control_law_minimizer_iff {sigma v : ℝ} (hsigma : sigma ≠ 0) (hv : v ∈ Icc 0 1) :
    IsMinOn (fun u : ℝ ↦ sigma * u) (Icc 0 1) v ↔ v = tbControlLaw sigma := by
  rw [tbControlLaw]
  rcases lt_or_gt_of_ne hsigma with hneg | hpos
  · have hnot : ¬ 0 < sigma := not_lt.mpr hneg.le
    simp only [hnot, ↓reduceIte]
    refine ⟨fun hmin ↦ ?_, fun hEq ↦ ?_⟩
    · have hle : sigma * v ≤ sigma * 1 := hmin ⟨zero_le_one, le_rfl⟩
      have hge : 1 ≤ v := by nlinarith
      exact le_antisymm hv.2 hge
    · subst hEq
      exact isMinOn_iff.mpr fun u hu ↦ by nlinarith [hu.2]
  · simp only [hpos, ↓reduceIte]
    refine ⟨fun hmin ↦ ?_, fun hEq ↦ ?_⟩
    · have hle : sigma * v ≤ sigma * 0 := hmin ⟨le_rfl, zero_le_one⟩
      have hle' : v ≤ 0 := by nlinarith
      exact le_antisymm hle' hv.1
    · subst hEq
      exact isMinOn_iff.mpr fun u hu ↦ by nlinarith [hu.1]

/-- **Terminal zero-control theorem for delayed TB controls (line 922)**:
whenever `0 < a₁k * λ̄₅ + a₂k * λ̄₆` (in particular for positive control weights `a₁k, a₂k > 0`
and nonnegative non-simultaneously-zero cost multipliers `λ̄₅, λ̄₆ ≥ 0`), on the terminal delay
interval `t ∈ (t_f - d_{u_k}, t_f]` the switching function satisfies `σ_k^w(t) > 0` and any
minimizer `u_k ∈ [0, 1]` of `u ↦ σ_k^w(t) * u` equals `0`. -/
theorem tb_terminal_interval_control_zero
    {a₁k a₂k ε_k lam₅Bar lam₆Bar d_uk t_f t u_k : ℝ}
    {lam_Lk L_k : ℝ → ℝ}
    (hpos : 0 < a₁k * lam₅Bar + a₂k * lam₆Bar)
    (ht : t_f - d_uk < t)
    (hu_mem : u_k ∈ Icc 0 1)
    (hu_min : IsMinOn (fun u : ℝ ↦ tbSwitchingFun a₁k a₂k ε_k lam₅Bar lam₆Bar d_uk t_f
      lam_Lk L_k t * u) (Icc 0 1) u_k) :
    u_k = 0 := by
  have hnot : ¬ t ≤ t_f - d_uk := not_le.mpr ht
  have hsig : tbSwitchingFun a₁k a₂k ε_k lam₅Bar lam₆Bar d_uk t_f lam_Lk L_k t =
      a₁k * lam₅Bar + a₂k * lam₆Bar := by
    rw [tbSwitchingFun, ite_eq_right hnot]
  rw [hsig] at hu_min
  rw [tb_control_law_minimizer_iff hpos.ne' hu_mem, tbControlLaw, ite_eq_left hpos] at hu_min
  exact hu_min

/-- **Weight-strengthened terminal zero-control theorem (lines 919–924)**:
for positive control weights `a₁k > 0` and `a₂k > 0` and nonnegative cost multipliers
`λ̄₅, λ̄₆ ≥ 0` with `λ̄₅ + λ̄₆ > 0`, any admissible minimizer `u_k ∈ [0, 1]` of `u ↦ σ_k^w(t) * u`
on the terminal delay interval `t ∈ (t_f - d_{u_k}, t_f]` satisfies `u_k = 0`. -/
theorem tb_terminal_interval_control_zero_of_weights
    {a₁k a₂k ε_k lam₅Bar lam₆Bar d_uk t_f t u_k : ℝ}
    {lam_Lk L_k : ℝ → ℝ}
    (ha₁ : 0 < a₁k) (ha₂ : 0 < a₂k)
    (hlam₅ : 0 ≤ lam₅Bar) (hlam₆ : 0 ≤ lam₆Bar)
    (hlam_pos : 0 < lam₅Bar + lam₆Bar)
    (ht : t_f - d_uk < t)
    (hu_mem : u_k ∈ Icc 0 1)
    (hu_min : IsMinOn (fun u : ℝ ↦ tbSwitchingFun a₁k a₂k ε_k lam₅Bar lam₆Bar d_uk t_f
      lam_Lk L_k t * u) (Icc 0 1) u_k) :
    u_k = 0 := by
  have hpos : 0 < a₁k * lam₅Bar + a₂k * lam₆Bar := by
    by_cases h5 : 0 < lam₅Bar
    · exact add_pos_of_pos_of_nonneg (mul_pos ha₁ h5) (mul_nonneg ha₂.le hlam₆)
    · have h6 : 0 < lam₆Bar := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha₁.le hlam₅) (mul_pos ha₂ h6)
  exact tb_terminal_interval_control_zero hpos ht hu_mem hu_min

/-- **Unconditional non-degenerate witness for `tb_control_law_minimizer_iff`,
`tb_terminal_interval_control_zero`, and `tb_terminal_interval_control_zero_of_weights`**:
using the Table 1 / Section 4.2 parameters `tbWeightA11 = 10`, `tbWeightA21 = 1000`,
`tbEffEps1 = 0.5`, `tbDelayU1 = 0.2`, `tbHorizonTf = 5`, and `λ̄₅ = λ̄₆ = 1 / 2`, both the
terminal zero-control regime (`t = 4.9 ∈ (4.8, 5]`, `σ₁ = 505 > 0`, `u₁ = 0`) and an active
negative-switching regime (`t = 1 ∈ [0, 4.8]`, `σ₁ = -495 < 0`, `u₁ = 1`) are jointly
inhabited with strictly positive `lam_L1` and `L₁`. -/
theorem exists_tb_control_law_terminal_zero_witness :
    ∃ (lam_L1_term lam_L1_neg L1 : ℝ → ℝ) (t_term t_neg : ℝ),
      (∀ t, 0 < lam_L1_term t) ∧ (∀ t, 0 < lam_L1_neg t) ∧ (∀ t, 0 < L1 t) ∧
      0 < tbWeightA11 ∧ 0 < tbWeightA21 ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) < 1 / 2 + 1 / 2 ∧
      tbHorizonTf - tbDelayU1 < t_term ∧ t_term ≤ tbHorizonTf ∧
      (0 : ℝ) ∈ Icc 0 1 ∧
      tbSwitchingFun tbWeightA11 tbWeightA21 tbEffEps1 (1 / 2) (1 / 2)
        tbDelayU1 tbHorizonTf lam_L1_term L1 t_term ≠ 0 ∧
      IsMinOn (fun u : ℝ ↦ tbSwitchingFun tbWeightA11 tbWeightA21 tbEffEps1 (1 / 2) (1 / 2)
        tbDelayU1 tbHorizonTf lam_L1_term L1 t_term * u) (Icc 0 1) 0 ∧
      tbControlLaw (tbSwitchingFun tbWeightA11 tbWeightA21 tbEffEps1 (1 / 2) (1 / 2)
        tbDelayU1 tbHorizonTf lam_L1_term L1 t_term) = 0 ∧
      0 ≤ t_neg ∧ t_neg ≤ tbHorizonTf - tbDelayU1 ∧
      (1 : ℝ) ∈ Icc 0 1 ∧
      tbSwitchingFun tbWeightA11 tbWeightA21 tbEffEps1 (1 / 2) (1 / 2)
        tbDelayU1 tbHorizonTf lam_L1_neg L1 t_neg ≠ 0 ∧
      IsMinOn (fun u : ℝ ↦ tbSwitchingFun tbWeightA11 tbWeightA21 tbEffEps1 (1 / 2) (1 / 2)
        tbDelayU1 tbHorizonTf lam_L1_neg L1 t_neg * u) (Icc 0 1) 1 ∧
      tbControlLaw (tbSwitchingFun tbWeightA11 tbWeightA21 tbEffEps1 (1 / 2) (1 / 2)
        tbDelayU1 tbHorizonTf lam_L1_neg L1 t_neg) = 1 := by
  let lam_L1_term : ℝ → ℝ := fun _ ↦ 1
  let lam_L1_neg : ℝ → ℝ := fun _ ↦ 2000
  let L1 : ℝ → ℝ := fun _ ↦ 1
  have ha₁ : 0 < tbWeightA11 := by norm_num [tbWeightA11]
  have ha₂ : 0 < tbWeightA21 := by norm_num [tbWeightA21]
  have ht_term : tbHorizonTf - tbDelayU1 < (49 / 10 : ℝ) := by
    norm_num [tbHorizonTf, tbDelayU1]
  have ht_term_le : (49 / 10 : ℝ) ≤ tbHorizonTf := by norm_num [tbHorizonTf]
  have hsig_term :
      tbSwitchingFun tbWeightA11 tbWeightA21 tbEffEps1 (1 / 2) (1 / 2)
        tbDelayU1 tbHorizonTf lam_L1_term L1 (49 / 10) = 505 := by
    have hnot : ¬ (49 / 10 : ℝ) ≤ tbHorizonTf - tbDelayU1 := not_le.mpr ht_term
    rw [tbSwitchingFun, ite_eq_right hnot]
    norm_num [tbWeightA11, tbWeightA21]
  have hctrl_term : tbControlLaw 505 = 0 := by
    rw [tbControlLaw, ite_eq_left (by norm_num)]
  have hmin_term :
      IsMinOn (fun u : ℝ ↦ 505 * u) (Icc 0 1) 0 :=
    (tb_control_law_minimizer_iff (by norm_num) ⟨le_rfl, zero_le_one⟩).mpr hctrl_term.symm
  have ht_neg_le : (1 : ℝ) ≤ tbHorizonTf - tbDelayU1 := by
    norm_num [tbHorizonTf, tbDelayU1]
  have hsig_neg :
      tbSwitchingFun tbWeightA11 tbWeightA21 tbEffEps1 (1 / 2) (1 / 2)
        tbDelayU1 tbHorizonTf lam_L1_neg L1 1 = -495 := by
    simp only [tbSwitchingFun, ht_neg_le, ↓reduceIte]
    norm_num [tbWeightA11, tbWeightA21, tbEffEps1, lam_L1_neg, L1]
  have hctrl_neg : tbControlLaw (-495) = 1 := by
    rw [tbControlLaw, ite_eq_right (by norm_num)]
  have hmin_neg :
      IsMinOn (fun u : ℝ ↦ (-495 : ℝ) * u) (Icc 0 1) 1 :=
    (tb_control_law_minimizer_iff (by norm_num) ⟨zero_le_one, le_rfl⟩).mpr hctrl_neg.symm
  refine ⟨lam_L1_term, lam_L1_neg, L1, 49 / 10, 1,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, fun _ ↦ zero_lt_one,
    ha₁, ha₂, by norm_num, by norm_num, by norm_num,
    ht_term, ht_term_le, ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_,
    zero_le_one, ht_neg_le, ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_⟩
  · rw [hsig_term]; norm_num
  · simpa only [hsig_term] using hmin_term
  · rw [hsig_term]; exact hctrl_term
  · rw [hsig_neg]; norm_num
  · simpa only [hsig_neg] using hmin_neg
  · rw [hsig_neg]; exact hctrl_neg

end TBHamiltonianAndSwitching

/-! ### Numerical verification of TB essential interval and master objective -/

section TBNumericalBounds

/-- Exact bounds on the essential interval endpoints `(w₀, w_f)` from `\eqref{w0wf}` at the
reported TB boundary values `(φ₁^{w₀}, φ̄₂) = (28155, 31133)` and
`(φ̄₁, φ₂^{w_f}) = (26459, 35205)` with utopia point `(0, 0)` (lines 930–934). -/
theorem tb_essential_interval_bounds :
    (5251 / 10000 : ℝ) < essentialWeightStart 31133 28155 0 0 ∧
      essentialWeightStart 31133 28155 0 0 < (5252 / 10000 : ℝ) ∧
      (5708 / 10000 : ℝ) < essentialWeightEnd 26459 35205 0 0 ∧
      essentialWeightEnd 26459 35205 0 0 < (5710 / 10000 : ℝ) := by
  rw [essentialWeightStart_def, essentialWeightEnd_def]
  norm_num

/-- Exact evaluation of `φ₁² + φ₂²` and its square root at `(φ₁^{w*}, φ₂^{w*}) = (27255, 31455)`
(lines 938–939: `√(27255² + 31455²) ≈ 41620.33`). -/
theorem tb_master_objective_eval :
    (27255 : ℝ) ^ 2 + 31455 ^ 2 = 1732252050 ∧
      (41620 : ℝ) < Real.sqrt ((27255 : ℝ) ^ 2 + 31455 ^ 2) ∧
      Real.sqrt ((27255 : ℝ) ^ 2 + 31455 ^ 2) < (41621 : ℝ) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

end TBNumericalBounds

end Papers.arxiv_2301_13327
