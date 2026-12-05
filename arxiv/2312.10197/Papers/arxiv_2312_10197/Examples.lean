module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Matt Jacobs, "Optimal
   Transport of Linear Systems over Equilibrium Measures", arXiv:2312.10197 (v1),
   https://arxiv.org/abs/2312.10197v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2312_10197.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Minimum-Energy, Double Integrator, and Linear-Quadratic Examples over Equilibrium Measures

This module formalizes the examples and explicit optimal-control cost characterizations for optimal
transport of linear time-invariant (LTI) systems over equilibrium measures under standard Lean
axioms:

1. **Minimum-energy controllability Gramian and optimal steering control**:
   the unit-horizon forward controllability Gramian `controllabilityGramian01`
   ($W = \int_0^1 e^{(1 - \tau) A} B B^\top e^{(1 - \tau) A^\top}\,d\tau$), its exact congruence
   identity with `Matrix.weightedControllabilityGramian`, symmetry, positive definiteness, and
   invertibility under Kalman controllability, the minimum-energy optimal control law
   `minEnergyOptimalControl`, global optimality `isOptimalControlPair_minEnergyOptimalControl` via
   an $L^2$ Pythagorean decomposition, closed-form quadratic cost formulas on $\mathbb{R}^d$ and on
   `equilibriumSubspace A`, one-dimensional last-coordinate reduction via `lastCoordState`, and a
   counterexample `counterexample_optctrl_sign` to the sign/endpoint-order slip in the displayed
   control formula.
2. **One-dimensional and $n$-dimensional decoupled double integrators and two-disk measures**:
   the one-dimensional double integrator `(doubleIntegrator1DA, doubleIntegrator1DB)` with explicit
   Gramian $\begin{pmatrix} 1/3 & 1/2 \\ 1/2 & 1 \end{pmatrix}$, inverse
   $\begin{pmatrix} 12 & -6 \\ -6 & 4 \end{pmatrix}$, and equilibrium minimum-energy cost
   $12 (q_1 - q_2)^2$; the $n$-dimensional decoupled double integrator
   `(doubleIntegratorNDA n, doubleIntegratorNDB n)` with isometric position embedding
   `doubleIntegratorPosEmbed`, decoupled cost $12 \|q_1 - q_2\|_2^2$, equivalence of Monge optimal
   maps with squared Euclidean optimal transport, and the concrete two-disk initial and target
   probability measures `twoDiskInitialMeasure` and `twoDiskTargetMeasure` together with their
   singular lifted equilibrium measures on $\mathbb{R}^4$.
3. **Linear-quadratic (LQ) running costs and quadratic optimal control cost structure**:
   the linear-quadratic running cost `lqRunningCost`, verification of
   `SatisfiesRunningCostAssumption` whenever $Q \succeq 0$, $R \succ 0$, and
   $Q P_E^\perp x = Q x$, proof of Pomet's quadratic representation
   $c(x, y) = \langle x, D x \rangle - \langle x, E y \rangle + \langle y, F y \rangle$ with
   positive definite $D, F \in \mathbb{R}^{d \times d}$ via Lax–Milgram on the zero-endpoint
   control Hilbert subspace, last-coordinate scalar reductions for general $d$ and $d = 2$, and a
   three-dimensional witness showing that the $(2, 2)$ subscript in the scalar LQ reduction is
   specific to $d = 2$.

## Main declarations

- `Papers.arxiv_2312_10197.controllabilityGramian01`
- `Papers.arxiv_2312_10197.minEnergyOptimalControl`
- `Papers.arxiv_2312_10197.isOptimalControlPair_minEnergyOptimalControl`
- `Papers.arxiv_2312_10197.optimalControlCost_norm_sq_eq`
- `Papers.arxiv_2312_10197.optimalControlCost_norm_sq_of_mem_equilibriumSubspace`
- `Papers.arxiv_2312_10197.lastCoordState`,
  `Papers.arxiv_2312_10197.optimalControlCost_norm_sq_lastCoordState`
- `Papers.arxiv_2312_10197.counterexample_optctrl_sign`
- `Papers.arxiv_2312_10197.doubleIntegrator1DA`, `Papers.arxiv_2312_10197.doubleIntegrator1DB`,
  `Papers.arxiv_2312_10197.optimalControlCost_doubleIntegrator1D_equilibrium`
- `Papers.arxiv_2312_10197.doubleIntegratorNDA`, `Papers.arxiv_2312_10197.doubleIntegratorNDB`,
  `Papers.arxiv_2312_10197.doubleIntegratorPosEmbed`,
  `Papers.arxiv_2312_10197.optimalControlCost_doubleIntegratorND_posEmbed`,
  `Papers.arxiv_2312_10197.isMongeOptimalMap_doubleIntegratorND_iff_sq_norm`
- `Papers.arxiv_2312_10197.twoDiskInitialMeasure`,
  `Papers.arxiv_2312_10197.twoDiskTargetMeasure`,
  `Papers.arxiv_2312_10197.twoDiskInitialEquilibriumMeasure`,
  `Papers.arxiv_2312_10197.twoDiskTargetEquilibriumMeasure`
- `Papers.arxiv_2312_10197.lqRunningCost`,
  `Papers.arxiv_2312_10197.satisfiesRunningCostAssumption_lqRunningCost`,
  `Papers.arxiv_2312_10197.exists_quadratic_representation_lqCost`,
  `Papers.arxiv_2312_10197.optimalControlCost_lqRunningCost_lastCoordState`

## Source correspondence

Formalizes Section 4 (`\label{sec:eg}`, lines 351–503) of
`autosam.tex` (`arXiv:2312.10197v1`):
- Lines 355–393, Eq.: `controllabilityGramian01`, `minEnergyOptimalControl`,
  `isOptimalControlPair_minEnergyOptimalControl`, `optimalControlCost_norm_sq_eq`,
  `optimalControlCost_norm_sq_of_mem_equilibriumSubspace`, `lastCoordState`,
  `optimalControlCost_norm_sq_lastCoordState`.
- Lines 408–428, Eq.: `doubleIntegrator1DA`, `doubleIntegrator1DB`,
  `controllabilityGramian01_doubleIntegrator1D`, `inv_controllabilityGramian01_doubleIntegrator1D`,
  `optimalControlCost_doubleIntegrator1D_equilibrium`, `doubleIntegratorNDA`,
  `doubleIntegratorNDB`, `doubleIntegratorPosEmbed`,
  `optimalControlCost_doubleIntegratorND_posEmbed`,
  `isMongeOptimalMap_doubleIntegratorND_iff_sq_norm`, `counterexample_optctrl_sign`.
- Lines 430–468, Figures `\ref{fig:IniFin}`–`\ref{fig:OT}`: `twoDiskInitialMeasure`,
  `twoDiskTargetMeasure`, `twoDiskInitialEquilibriumMeasure`, `twoDiskTargetEquilibriumMeasure`.
- Lines 471–501: `lqRunningCost`, `satisfiesRunningCostAssumption_lqRunningCost`,
  `exists_quadratic_representation_lqCost`, `optimalControlCost_lqRunningCost_lastCoordState`,
  `optimalControlCost_lqRunningCost_lastCoordState_fin_two`, `counterexample_lq_entry_index_d3`.

## Formalization Notes

1. **Sign and endpoint-order discrepancy in Eq. (`\label{eq:optctrl}`, line 427)**:
   Line 427 displays $u(t) = - B^* e^{A^*(1 - t)} W^{-1} [e^A \mathbf{y} - \mathbf{x}]$. Under the
   dynamics $\dot\gamma = A\gamma + B u$ with $\gamma(0) = \mathbf{x}$, this control drives the
   system at $t = 1$ to $e^A \mathbf{x} + \mathbf{x} - e^A \mathbf{y}$ (which equals
   $2\mathbf{x} - \mathbf{y} \ne \mathbf{y}$ for distinct equilibrium points
   $\mathbf{x}, \mathbf{y} \in E$), proved on the controllable double integrator in
   `counterexample_optctrl_sign`. The exact minimum-energy optimal control steering $\mathbf{x}$
   to $\mathbf{y}$ is $u(t) = B^\top e^{(1 - t) A^\top} W^{-1} (\mathbf{y} - e^A \mathbf{x})$
   (reducing on $\mathbf{x}, \mathbf{y} \in E$ to
   $- B^\top e^{(1 - t) A^\top} W^{-1} (\mathbf{x} - \mathbf{y})$), formalized in
   `minEnergyOptimalControl` and `isOptimalControlPair_minEnergyOptimalControl`.
2. **Minor typographical slips handled at full generality**:
   Line 384 writes $e^{A t} \mathbf{x}$ inside the time-independent value $c(x, y)$ for the unit
   horizon $t = 1$ ($e^A \mathbf{x}$); line 494 writes $R \in \mathbb{R}^{d \times d}$ for the
   control-weight matrix acting on $u(t) \in \mathbb{R}^m$ (formalized for general
   $R \in \mathbb{R}^{m \times m}$); and line 499 writes $D_{22} x^2 - E_{22} x y + F_{22} y^2$
   specializing the $(d, d)$ entry to $d = 2$ (formalized both for general $d$ via index $d - 1$
   and specialized to $d = 2$, together with `counterexample_lq_entry_index_d3` showing that
   $D_{22} \ne D_{33}$ for $d = 3$).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_10197

/-! ### Part 1: Minimum-energy optimal control cost and controllability Gramian -/

/-- Unit-horizon forward controllability Gramian
$W = \int_0^1 e^{(1 - \tau) A} B B^\top e^{(1 - \tau) A^\top}\,d\tau \in \mathbb{R}^{d \times d}$
of the LTI system $(A, B)$. -/
noncomputable def controllabilityGramian01 {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∫ τ in (0 : ℝ)..1,
    NormedSpace.exp ((1 - τ) • A) * B * Bᵀ * NormedSpace.exp ((1 - τ) • Aᵀ)

/-- Defining interval-integral formula for `controllabilityGramian01`. -/
theorem controllabilityGramian01_def {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    controllabilityGramian01 A B =
      ∫ τ in (0 : ℝ)..1,
        NormedSpace.exp ((1 - τ) • A) * B * Bᵀ * NormedSpace.exp ((1 - τ) • Aᵀ) :=
  rfl

private lemma continuous_exp_smul_mat {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • M) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const M s).continuousAt

private lemma continuous_exp_one_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    Continuous fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • M) :=
  (continuous_exp_smul_mat M).comp (continuous_const.sub continuous_id)

private lemma exp_add_smul_mat {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • M) = NormedSpace.exp (s • M) * NormedSpace.exp (t • M) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • M) (t • M) (((Commute.refl M).smul_left s).smul_right t)

private lemma exp_one_sub_eq_exp_mul_exp_neg {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (τ : ℝ) :
    NormedSpace.exp ((1 - τ) • M) = NormedSpace.exp M * NormedSpace.exp ((-τ) • M) := by
  rw [sub_eq_add_neg, exp_add_smul_mat, one_smul]

private lemma exp_one_sub_eq_exp_neg_mul_exp {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (τ : ℝ) :
    NormedSpace.exp ((1 - τ) • M) = NormedSpace.exp ((-τ) • M) * NormedSpace.exp M := by
  have h : 1 - τ = -τ + 1 := by ring
  rw [h, exp_add_smul_mat, one_smul]

private lemma exp_neg_one_mul_exp {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    NormedSpace.exp ((-1 : ℝ) • M) * NormedSpace.exp M = 1 := by
  have h := exp_add_smul_mat M (-1) 1
  simpa [NormedSpace.exp_zero] using h.symm

private lemma exp_mul_exp_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    NormedSpace.exp M * NormedSpace.exp ((-1 : ℝ) • M) = 1 := by
  have h := exp_add_smul_mat M 1 (-1)
  simpa [NormedSpace.exp_zero] using h.symm

private lemma continuous_gramian01_integrand {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    Continuous fun τ : ℝ ↦
      NormedSpace.exp ((1 - τ) • A) * B * Bᵀ * NormedSpace.exp ((1 - τ) • Aᵀ) := by
  have h : Continuous fun τ : ℝ ↦
      NormedSpace.exp ((1 - τ) • A) * (B * Bᵀ) * NormedSpace.exp ((1 - τ) • Aᵀ) :=
    ((continuous_exp_one_sub_smul A).mul continuous_const).mul (continuous_exp_one_sub_smul Aᵀ)
  simpa only [Matrix.mul_assoc] using h

/-- Congruence identity relating `controllabilityGramian01 A B` to
`Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1`:
$W = e^A W_c(A, B; 0, 1) e^{A^\top}$. -/
theorem controllabilityGramian01_eq_exp_mul_weightedControllabilityGramian {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    controllabilityGramian01 A B =
      NormedSpace.exp A *
        Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1 *
        NormedSpace.exp Aᵀ := by
  let conjCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun M ↦ NormedSpace.exp A * M * NormedSpace.exp Aᵀ
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by simp
      cont := (continuous_const.mul continuous_id).mul continuous_const }
  have hint : IntervalIntegrable
      (fun s : ℝ ↦
        (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)))
      volume 0 1 := by
    have hcont : Continuous fun s : ℝ ↦
        NormedSpace.exp ((-s) • A) * (B * Bᵀ) * NormedSpace.exp ((-s) • Aᵀ) :=
      (((continuous_exp_smul_mat A).comp continuous_neg).mul continuous_const).mul
        ((continuous_exp_smul_mat Aᵀ).comp continuous_neg)
    simpa only [one_smul, Matrix.mul_assoc] using hcont.intervalIntegrable (μ := volume) 0 1
  have hcomm := conjCLM.intervalIntegral_comp_comm hint
  rw [controllabilityGramian01_def, Matrix.weightedControllabilityGramian_def]
  change (∫ τ in (0 : ℝ)..1,
    NormedSpace.exp ((1 - τ) • A) * B * Bᵀ * NormedSpace.exp ((1 - τ) • Aᵀ)) =
    conjCLM (∫ s in (0 : ℝ)..1,
      (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)))
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change NormedSpace.exp ((1 - τ) • A) * B * Bᵀ * NormedSpace.exp ((1 - τ) • Aᵀ) =
    NormedSpace.exp A *
      ((1 : ℝ) • (NormedSpace.exp ((-τ) • A) * B * Bᵀ * NormedSpace.exp ((-τ) • Aᵀ))) *
      NormedSpace.exp Aᵀ
  rw [one_smul, exp_one_sub_eq_exp_mul_exp_neg A τ, exp_one_sub_eq_exp_neg_mul_exp Aᵀ τ]
  simp only [Matrix.mul_assoc]

/-- `controllabilityGramian01 A B` is invariant under matrix transposition. -/
@[simp]
theorem transpose_controllabilityGramian01 {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    (controllabilityGramian01 A B)ᵀ = controllabilityGramian01 A B := by
  rw [controllabilityGramian01_eq_exp_mul_weightedControllabilityGramian,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_weightedControllabilityGramian,
    ← Matrix.exp_transpose, ← Matrix.exp_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The unit-horizon forward controllability Gramian `controllabilityGramian01 A B` is symmetric. -/
theorem isSymm_controllabilityGramian01 {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    (controllabilityGramian01 A B).IsSymm :=
  transpose_controllabilityGramian01 A B

/-- Quadratic-form integral identity for `controllabilityGramian01`:
$\xi^\top W \xi = \int_0^1 \|B^\top e^{(1 - \tau) A^\top} \xi\|_2^2\,d\tau$. -/
theorem dotProduct_controllabilityGramian01_mulVec {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) (ξ : Fin d → ℝ) :
    ξ ⬝ᵥ (controllabilityGramian01 A B *ᵥ ξ) =
      ∫ τ in (0 : ℝ)..1,
        ‖WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((1 - τ) • Aᵀ) *ᵥ ξ))‖ ^ 2 := by
  let qCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (LinearMap.mk (AddHom.mk (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ξ ⬝ᵥ (M *ᵥ ξ))
      (fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]))
      (fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul])).toContinuousLinearMap
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • A) * B * Bᵀ * NormedSpace.exp ((1 - τ) • Aᵀ))
      volume 0 1 :=
    (continuous_gramian01_integrand A B).intervalIntegrable (μ := volume) 0 1
  have hcomm := qCLM.intervalIntegral_comp_comm hint
  change qCLM (controllabilityGramian01 A B) = _
  rw [controllabilityGramian01_def, ← hcomm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change ξ ⬝ᵥ ((NormedSpace.exp ((1 - τ) • A) * B * Bᵀ *
      NormedSpace.exp ((1 - τ) • Aᵀ)) *ᵥ ξ) =
    ‖WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((1 - τ) • Aᵀ) *ᵥ ξ))‖ ^ 2
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hdot : (∑ x, (Bᵀ *ᵥ (NormedSpace.exp ((1 - τ) • Aᵀ) *ᵥ ξ)) x *
      (Bᵀ *ᵥ (NormedSpace.exp ((1 - τ) • Aᵀ) *ᵥ ξ)) x) =
      (Bᵀ *ᵥ (NormedSpace.exp ((1 - τ) • Aᵀ) *ᵥ ξ)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp ((1 - τ) • Aᵀ) *ᵥ ξ)) := rfl
  rw [hdot,
    Matrix.mul_assoc (NormedSpace.exp ((1 - τ) • A) * B) Bᵀ (NormedSpace.exp ((1 - τ) • Aᵀ)),
    ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm,
    Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul, ← Matrix.mulVec_mulVec]

/-- `controllabilityGramian01 A B` is positive semidefinite for any matrices $(A, B)$. -/
theorem posSemidef_controllabilityGramian01 {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    (controllabilityGramian01 A B).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isSymm_controllabilityGramian01 A B, fun ξ ↦ ?_⟩
  rw [star_trivial, dotProduct_controllabilityGramian01_mulVec]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- Under Kalman controllability of $(A, B)$, `controllabilityGramian01 A B` is positive
definite. -/
theorem posDef_controllabilityGramian01_of_isControllable {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) :
    (controllabilityGramian01 A B).PosDef := by
  have hWc : (Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1).PosDef :=
    Matrix.posDef_weightedControllabilityGramian_of_isControllable hctrl zero_lt_one
      continuousOn_const (fun _ _ ↦ zero_le_one) ⟨1 / 2, by norm_num, zero_lt_one⟩
  have hinj : Function.Injective fun v : Fin d → ℝ ↦ v ᵥ* NormedSpace.exp A := by
    intro u v huv
    have h1 := congrArg (fun w : Fin d → ℝ ↦ w ᵥ* NormedSpace.exp ((-1 : ℝ) • A)) huv
    simpa only [Matrix.vecMul_vecMul, exp_mul_exp_neg_one, Matrix.vecMul_one] using h1
  have hpd := hWc.mul_mul_conjTranspose_same (B := NormedSpace.exp A) hinj
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose,
    ← controllabilityGramian01_eq_exp_mul_weightedControllabilityGramian] at hpd

/-- $(A, B)$ is Kalman controllable if and only if `controllabilityGramian01 A B` is positive
definite. -/
theorem isControllable_iff_posDef_controllabilityGramian01 {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ} :
    Matrix.IsControllable A B ↔ (controllabilityGramian01 A B).PosDef := by
  refine ⟨posDef_controllabilityGramian01_of_isControllable, fun hpd ↦ ?_⟩
  apply Matrix.isControllable_of_posDef_weightedControllabilityGramian (S := fun _ ↦ 1)
    (a := 0) (b := 1) zero_le_one continuousOn_const
  have hinj : Function.Injective fun v : Fin d → ℝ ↦ v ᵥ* NormedSpace.exp ((-1 : ℝ) • A) := by
    intro u v huv
    have h1 := congrArg (fun w : Fin d → ℝ ↦ w ᵥ* NormedSpace.exp A) huv
    simpa only [Matrix.vecMul_vecMul, exp_neg_one_mul_exp, Matrix.vecMul_one] using h1
  have hWc := hpd.mul_mul_conjTranspose_same (B := NormedSpace.exp ((-1 : ℝ) • A)) hinj
  have heq : NormedSpace.exp ((-1 : ℝ) • A) * controllabilityGramian01 A B *
      (NormedSpace.exp ((-1 : ℝ) • A))ᴴ =
      Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose,
      Matrix.transpose_smul, controllabilityGramian01_eq_exp_mul_weightedControllabilityGramian]
    calc
      NormedSpace.exp ((-1 : ℝ) • A) *
          (NormedSpace.exp A *
            Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1 *
            NormedSpace.exp Aᵀ) *
          NormedSpace.exp ((-1 : ℝ) • Aᵀ) =
          (NormedSpace.exp ((-1 : ℝ) • A) * NormedSpace.exp A) *
            Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1 *
            (NormedSpace.exp Aᵀ * NormedSpace.exp ((-1 : ℝ) • Aᵀ)) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1 := by
        rw [exp_neg_one_mul_exp, exp_mul_exp_neg_one, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at hWc

/-- Under Kalman controllability of $(A, B)$, `controllabilityGramian01 A B` is invertible. -/
theorem isUnit_controllabilityGramian01_of_isControllable {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) :
    IsUnit (controllabilityGramian01 A B) :=
  (posDef_controllabilityGramian01_of_isControllable hctrl).isUnit

/-- Under Kalman controllability of $(A, B)$, the inverse Gramian `(controllabilityGramian01 A B)⁻¹`
is positive definite. -/
theorem posDef_inv_controllabilityGramian01_of_isControllable {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) :
    (controllabilityGramian01 A B)⁻¹.PosDef :=
  (posDef_controllabilityGramian01_of_isControllable hctrl).inv

/-- Under Kalman controllability of $(A, B)$, the inverse Gramian `(controllabilityGramian01 A B)⁻¹`
is invertible. -/
theorem isUnit_inv_controllabilityGramian01_of_isControllable {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) :
    IsUnit (controllabilityGramian01 A B)⁻¹ :=
  (posDef_inv_controllabilityGramian01_of_isControllable hctrl).isUnit

/-- The inverse Gramian `(controllabilityGramian01 A B)⁻¹` is symmetric. -/
@[simp]
theorem transpose_inv_controllabilityGramian01 {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) :
    ((controllabilityGramian01 A B)⁻¹)ᵀ = (controllabilityGramian01 A B)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, transpose_controllabilityGramian01]

/-- Minimum-energy optimal steering control on $[0, 1]$ from $x \in \mathbb{R}^d$ to
$y \in \mathbb{R}^d$ for the LTI system $(A, B)$:
$u(t) = B^\top e^{(1 - t) A^\top} W^{-1} (y - e^A x)$. -/
noncomputable def minEnergyOptimalControl {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ
    ((controllabilityGramian01 A B)⁻¹ *ᵥ (y.ofLp - NormedSpace.exp A *ᵥ x.ofLp))))

/-- Defining formula for `minEnergyOptimalControl`. -/
theorem minEnergyOptimalControl_def {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    minEnergyOptimalControl A B x y t =
      WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ
        ((controllabilityGramian01 A B)⁻¹ *ᵥ (y.ofLp - NormedSpace.exp A *ᵥ x.ofLp)))) :=
  rfl

/-- Coordinate representation of `minEnergyOptimalControl`. -/
@[simp, grind =]
theorem ofLp_minEnergyOptimalControl {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (minEnergyOptimalControl A B x y t).ofLp =
      Bᵀ *ᵥ (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ
        ((controllabilityGramian01 A B)⁻¹ *ᵥ (y.ofLp - NormedSpace.exp A *ᵥ x.ofLp))) :=
  rfl

/-- On equilibrium initial states $x \in E$, `minEnergyOptimalControl A B x y` simplifies to
$u(t) = B^\top e^{(1 - t) A^\top} W^{-1} (y - x) = - B^\top e^{(1 - t) A^\top} W^{-1} (x - y)$. -/
theorem minEnergyOptimalControl_of_mem_equilibriumSubspace {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (B : Matrix (Fin d) (Fin m) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ equilibriumSubspace A)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    minEnergyOptimalControl A B x y t =
      -WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ
        ((controllabilityGramian01 A B)⁻¹ *ᵥ (x.ofLp - y.ofLp)))) := by
  have hexp : NormedSpace.exp A *ᵥ x.ofLp = x.ofLp := by
    simpa [one_smul] using exp_smul_mulVec_of_mem_equilibriumSubspace hx 1
  ext i
  simp only [ofLp_minEnergyOptimalControl, hexp, PiLp.neg_apply]
  have hsub : y.ofLp - x.ofLp = -(x.ofLp - y.ofLp) := (neg_sub x.ofLp y.ofLp).symm
  rw [hsub, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_neg, Pi.neg_apply]

/-- `minEnergyOptimalControl A B x y` is continuous in time $t \in \mathbb{R}$. -/
theorem continuous_minEnergyOptimalControl {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Continuous (minEnergyOptimalControl A B x y) := by
  let η := (controllabilityGramian01 A B)⁻¹ *ᵥ (y.ofLp - NormedSpace.exp A *ᵥ x.ofLp)
  let mulη : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
    (LinearMap.mk₂ ℝ (fun (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) ↦ M *ᵥ w)
      (fun _ _ _ ↦ Matrix.add_mulVec _ _ _) (fun _ _ _ ↦ Matrix.smul_mulVec _ _ _)
      (fun _ _ _ ↦ Matrix.mulVec_add _ _ _) (fun _ _ _ ↦ Matrix.mulVec_smul _ _ _)).flip η
      |>.toContinuousLinearMap
  let toLpCLM : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap
  exact toLpCLM.continuous.comp
    (Bᵀ.mulVecLin.toContinuousLinearMap.continuous.comp
      (mulη.continuous.comp (continuous_exp_one_sub_smul Aᵀ)))

private lemma integral_gramian01_mulVec {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) (ξ : Fin d → ℝ) :
    (∫ t in (0 : ℝ)..1,
      NormedSpace.exp ((1 - t) • A) *ᵥ
        (B *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ ξ)))) =
      controllabilityGramian01 A B *ᵥ ξ := by
  let mulξ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
    (LinearMap.mk₂ ℝ (fun (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) ↦ M *ᵥ w)
      (fun _ _ _ ↦ Matrix.add_mulVec _ _ _) (fun _ _ _ ↦ Matrix.smul_mulVec _ _ _)
      (fun _ _ _ ↦ Matrix.mulVec_add _ _ _) (fun _ _ _ ↦ Matrix.mulVec_smul _ _ _)).flip ξ
      |>.toContinuousLinearMap
  have hcomm := mulξ.intervalIntegral_comp_comm
    ((continuous_gramian01_integrand A B).intervalIntegrable (μ := volume) 0 1)
  change (∫ t in (0 : ℝ)..1, _) = mulξ (controllabilityGramian01 A B)
  rw [controllabilityGramian01_def, ← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change NormedSpace.exp ((1 - t) • A) *ᵥ
      (B *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ ξ))) =
    (NormedSpace.exp ((1 - t) • A) * B * Bᵀ * NormedSpace.exp ((1 - t) • Aᵀ)) *ᵥ ξ
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Under Kalman controllability of $(A, B)$, `minEnergyOptimalControl A B x y` generates an
admissible state-control pair steering $x$ to $y$ on $[0, 1]$. -/
theorem isAdmissiblePair_minEnergyOptimalControl {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (x y : EuclideanSpace ℝ (Fin d)) :
    IsAdmissiblePair A B x y
      (duhamelTrajectory A B x (minEnergyOptimalControl A B x y))
      (minEnergyOptimalControl A B x y) := by
  have hu_cont : ContinuousOn (minEnergyOptimalControl A B x y) (Icc 0 1) :=
    (continuous_minEnergyOptimalControl A B x y).continuousOn
  have hu_lp : MemLp (minEnergyOptimalControl A B x y) 2 (volume.restrict (Ioc 0 1)) :=
    hu_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  refine isAdmissiblePair_duhamelTrajectory A B x y hu_lp ?_
  apply WithLp.ofLp_injective 2
  rw [ofLp_duhamelTrajectory, one_smul]
  set W := controllabilityGramian01 A B
  set δ := y.ofLp - NormedSpace.exp A *ᵥ x.ofLp
  have hdet : IsUnit W.det :=
    (Matrix.isUnit_iff_isUnit_det W).mp (isUnit_controllabilityGramian01_of_isControllable hctrl)
  have hint := integral_gramian01_mulVec A B (W⁻¹ *ᵥ δ)
  simp only [ofLp_minEnergyOptimalControl]
  rw [hint, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hdet, Matrix.one_mulVec,
    add_sub_cancel]

private lemma intervalIntegrable_exp_one_sub_bu {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 (volume.restrict (Ioc 0 1))) :
    IntervalIntegrable
      (fun t : ℝ ↦ NormedSpace.exp ((1 - t) • A) *ᵥ (B *ᵥ (u t).ofLp)) volume 0 1 := by
  have hu1 : IntegrableOn u (Ioc 0 1) volume := hu.integrable one_le_two
  have hu_int : IntervalIntegrable u volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hu1
  have heq : (fun t : ℝ ↦ NormedSpace.exp ((1 - t) • A) *ᵥ (B *ᵥ (u t).ofLp)) =
      ∑ i : Fin d, ∑ j : Fin m, fun t : ℝ ↦
        (NormedSpace.exp ((1 - t) • A) * B) i j • Pi.single i ((u t).ofLp j) := by
    ext t i
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun t : ℝ ↦ (NormedSpace.exp ((1 - t) • A) * B) i j) (uIcc 0 1) := by
    let mulB : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin m) ℝ :=
      (LinearMap.mk (AddHom.mk (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M * B)
        fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ B)
        fun c M ↦ Matrix.smul_mul c M B).toContinuousLinearMap
    have hEntry : Continuous fun M : Matrix (Fin d) (Fin m) ℝ ↦ M i j :=
      (LinearMap.mk (R := ℝ) (AddHom.mk (fun M : Matrix (Fin d) (Fin m) ℝ ↦ M i j) fun _ _ ↦ rfl)
        fun _ _ ↦ rfl).continuous_of_finiteDimensional
    have hcont : Continuous fun t : ℝ ↦ (NormedSpace.exp ((1 - t) • A) * B) i j :=
      hEntry.comp (mulB.continuous.comp (continuous_exp_one_sub_smul A))
    exact hcont.continuousOn
  let projL : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin d → ℝ) :=
    (LinearMap.single ℝ (fun _ : Fin d ↦ ℝ) i).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) j).comp
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap)
  have hfij : IntervalIntegrable
      (fun t : ℝ ↦ Pi.single (M := fun _ : Fin d ↦ ℝ) i ((u t).ofLp j)) volume 0 1 :=
    ⟨projL.integrable_comp hu_int.1, projL.integrable_comp hu_int.2⟩
  exact hfij.continuousOn_smul hMij

private lemma integral_inner_adjoint_control {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ) (ξ : Fin d → ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 (volume.restrict (Ioc 0 1))) :
    (∫ t in (0 : ℝ)..1,
      ⟪WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ ξ)), u t⟫) =
      ξ ⬝ᵥ ∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • A) *ᵥ (B *ᵥ (u t).ofLp) := by
  let dotξ : (Fin d → ℝ) →L[ℝ] ℝ :=
    (LinearMap.mk (AddHom.mk (fun v : Fin d → ℝ ↦ ξ ⬝ᵥ v) (dotProduct_add ξ))
      (fun c v ↦ by simp [dotProduct_smul])).toContinuousLinearMap
  have hbu := intervalIntegrable_exp_one_sub_bu A B hu
  have hcomm := dotξ.intervalIntegral_comp_comm hbu
  change (∫ t in (0 : ℝ)..1, _) = dotξ (∫ t in (0 : ℝ)..1, _)
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h1 := inner_matApply_left B (u t)
    (WithLp.toLp 2 (NormedSpace.exp ((1 - t) • Aᵀ) *ᵥ ξ))
  have h2 := inner_matApply_left (NormedSpace.exp ((1 - t) • A))
    (matApply B (u t)) (WithLp.toLp 2 ξ)
  have hexpT : (NormedSpace.exp ((1 - t) • A))ᵀ = NormedSpace.exp ((1 - t) • Aᵀ) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  rw [real_inner_comm, ← matApply_toLp Bᵀ, ← h1, ← hexpT, ← matApply_toLp, ← h2]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofLp_matApply]
  rfl

/-- Minimum-energy trajectory cost of `minEnergyOptimalControl A B x y` under controllability:
$\int_0^1 \|u^*(t)\|_2^2\,dt = \langle y - e^A x, W^{-1} (y - e^A x) \rangle$. -/
theorem trajectoryCost_minEnergyOptimalControl {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (x y : EuclideanSpace ℝ (Fin d)) :
    trajectoryCost (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ ‖p.2‖ ^ 2)
      (duhamelTrajectory A B x (minEnergyOptimalControl A B x y))
      (minEnergyOptimalControl A B x y) =
      (y.ofLp - NormedSpace.exp A *ᵥ x.ofLp) ⬝ᵥ
        ((controllabilityGramian01 A B)⁻¹ *ᵥ (y.ofLp - NormedSpace.exp A *ᵥ x.ofLp)) := by
  set W := controllabilityGramian01 A B
  set δ := y.ofLp - NormedSpace.exp A *ᵥ x.ofLp
  set η := W⁻¹ *ᵥ δ
  have hdet : IsUnit W.det :=
    (Matrix.isUnit_iff_isUnit_det W).mp (isUnit_controllabilityGramian01_of_isControllable hctrl)
  rw [trajectoryCost_eq_intervalIntegral]
  change (∫ t in (0 : ℝ)..1, ‖minEnergyOptimalControl A B x y t‖ ^ 2) = δ ⬝ᵥ η
  have hquad := (dotProduct_controllabilityGramian01_mulVec A B η).symm
  calc
    (∫ t in (0 : ℝ)..1, ‖minEnergyOptimalControl A B x y t‖ ^ 2) = η ⬝ᵥ (W *ᵥ η) := hquad
    _ = η ⬝ᵥ ((W * W⁻¹) *ᵥ δ) := by rw [Matrix.mulVec_mulVec]
    _ = η ⬝ᵥ δ := by rw [Matrix.mul_nonsing_inv W hdet, Matrix.one_mulVec]
    _ = δ ⬝ᵥ η := dotProduct_comm η δ

/-- Under Kalman controllability of $(A, B)$, `minEnergyOptimalControl A B x y` and its Duhamel
trajectory form a minimum-energy `IsOptimalControlPair` between $x$ and $y$. -/
theorem isOptimalControlPair_minEnergyOptimalControl {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (x y : EuclideanSpace ℝ (Fin d)) :
    IsOptimalControlPair A B
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ ‖p.2‖ ^ 2) x y
      (duhamelTrajectory A B x (minEnergyOptimalControl A B x y))
      (minEnergyOptimalControl A B x y) := by
  set u₀ := minEnergyOptimalControl A B x y
  set γ₀ := duhamelTrajectory A B x u₀
  have hadm₀ := isAdmissiblePair_minEnergyOptimalControl hctrl x y
  have hu₀_lp : MemLp u₀ 2 (volume.restrict (Ioc 0 1)) := hadm₀.2.1
  have hint₀ : IntegrableOn (fun t ↦ ‖u₀ t‖ ^ 2) (Ioc 0 1) volume :=
    (memLp_two_iff_integrable_sq_norm hu₀_lp.aestronglyMeasurable).mp hu₀_lp
  rw [isOptimalControlPair_iff]
  refine ⟨hadm₀, hint₀, fun γ' u' hadm' _ ↦ ?_⟩
  have hu'_lp : MemLp u' 2 (volume.restrict (Ioc 0 1)) := hadm'.2.1
  have hw_lp : MemLp (fun t ↦ u' t - u₀ t) 2 (volume.restrict (Ioc 0 1)) := hu'_lp.sub hu₀_lp
  have hw_sq : IntervalIntegrable (fun t ↦ ‖u' t - u₀ t‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq_norm hw_lp.aestronglyMeasurable).mp hw_lp)
  have hu₀_sq : IntervalIntegrable (fun t ↦ ‖u₀ t‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint₀
  have hinner_int : IntervalIntegrable (fun t ↦ 2 * ⟪u₀ t, u' t - u₀ t⟫) volume 0 1 := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (hu₀_lp.toLp u₀) (hw_lp.toLp fun t ↦ u' t - u₀ t)
    have hcongr : IntegrableOn (fun t ↦ ⟪u₀ t, u' t - u₀ t⟫) (Ioc 0 1) volume := by
      refine h1.congr ?_
      filter_upwards [hu₀_lp.coeFn_toLp, hw_lp.coeFn_toLp] with t ht₀ htw
      rw [ht₀, htw]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hcongr).const_mul 2
  have hend₀ := endpoint_eq_of_isAdmissiblePair hadm₀
  have hend' := endpoint_eq_of_isAdmissiblePair hadm'
  have hdiff_zero :
      (∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((1 - t) • A) *ᵥ (B *ᵥ (u' t - u₀ t).ofLp)) = 0 := by
    have hsub := intervalIntegral.integral_sub
      (intervalIntegrable_exp_one_sub_bu A B hu'_lp)
      (intervalIntegrable_exp_one_sub_bu A B hu₀_lp)
    have hcongr : (∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((1 - t) • A) *ᵥ (B *ᵥ (u' t - u₀ t).ofLp)) =
        (∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • A) *ᵥ (B *ᵥ (u' t).ofLp) -
          NormedSpace.exp ((1 - t) • A) *ᵥ (B *ᵥ (u₀ t).ofLp)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [Matrix.mulVec_sub]
    rw [hcongr, hsub]
    ext i
    have hi₀ := congrFun hend₀ i
    have hi' := congrFun hend' i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi₀ hi' ⊢
    linarith
  have horth : (∫ t in (0 : ℝ)..1, ⟪u₀ t, u' t - u₀ t⟫) = 0 := by
    have hadj := integral_inner_adjoint_control A B
      ((controllabilityGramian01 A B)⁻¹ *ᵥ (y.ofLp - NormedSpace.exp A *ᵥ x.ofLp)) hw_lp
    change (∫ t in (0 : ℝ)..1, ⟪u₀ t, u' t - u₀ t⟫) = _ at hadj
    rw [hadj, hdiff_zero, dotProduct_zero]
  rw [trajectoryCost_eq_intervalIntegral, trajectoryCost_eq_intervalIntegral]
  have hexpand : (∫ t in (0 : ℝ)..1, ‖u' t‖ ^ 2) =
      (∫ t in (0 : ℝ)..1, ‖u₀ t‖ ^ 2) +
        2 * (∫ t in (0 : ℝ)..1, ⟪u₀ t, u' t - u₀ t⟫) +
        ∫ t in (0 : ℝ)..1, ‖u' t - u₀ t‖ ^ 2 := by
    have hpt : ∀ t : ℝ, ‖u' t‖ ^ 2 =
        (‖u₀ t‖ ^ 2 + 2 * ⟪u₀ t, u' t - u₀ t⟫) + ‖u' t - u₀ t‖ ^ 2 := fun t ↦ by
      have hsum : u' t = u₀ t + (u' t - u₀ t) := (add_sub_cancel (u₀ t) (u' t)).symm
      conv_lhs => rw [hsum]
      exact norm_add_sq_real (u₀ t) (u' t - u₀ t)
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hu₀_sq.add hinner_int) hw_sq,
      intervalIntegral.integral_add hu₀_sq hinner_int, intervalIntegral.integral_const_mul]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖u' t - u₀ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  change (∫ t in (0 : ℝ)..1, ‖u₀ t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..1, ‖u' t‖ ^ 2
  linarith

/-- Exact closed-form minimum-energy optimal control cost for a controllable LTI system $(A, B)$:
$c(x, y) = \langle y - e^A x, W^{-1} (y - e^A x) \rangle$. -/
theorem optimalControlCost_norm_sq_eq {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (x y : EuclideanSpace ℝ (Fin d)) :
    optimalControlCost A B
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ ‖p.2‖ ^ 2) x y =
      (y.ofLp - NormedSpace.exp A *ᵥ x.ofLp) ⬝ᵥ
        ((controllabilityGramian01 A B)⁻¹ *ᵥ (y.ofLp - NormedSpace.exp A *ᵥ x.ofLp)) := by
  rw [optimalControlCost_eq_of_isOptimalControlPair
    (isOptimalControlPair_minEnergyOptimalControl hctrl x y),
    trajectoryCost_minEnergyOptimalControl hctrl x y]

/-- On an equilibrium initial state $x \in E$, $e^A x = x$, so the minimum-energy optimal control
cost simplifies to $c(x, y) = \langle y - x, W^{-1} (y - x) \rangle$. -/
theorem optimalControlCost_norm_sq_of_mem_equilibriumSubspace {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ equilibriumSubspace A) (y : EuclideanSpace ℝ (Fin d)) :
    optimalControlCost A B
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ ‖p.2‖ ^ 2) x y =
      (y.ofLp - x.ofLp) ⬝ᵥ ((controllabilityGramian01 A B)⁻¹ *ᵥ (y.ofLp - x.ofLp)) := by
  have hexp : NormedSpace.exp A *ᵥ x.ofLp = x.ofLp := by
    simpa [one_smul] using exp_smul_mulVec_of_mem_equilibriumSubspace hx 1
  rw [optimalControlCost_norm_sq_eq hctrl x y, hexp]

/-- State vector $[0, \dots, 0, s]^\top \in \mathbb{R}^d$ supported in the last coordinate
$d - 1$. -/
noncomputable def lastCoordState (d : ℕ) [NeZero d] (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ s

/-- Defining formula for `lastCoordState`. -/
theorem lastCoordState_def (d : ℕ) [NeZero d] (s : ℝ) :
    lastCoordState d s =
      EuclideanSpace.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ s :=
  rfl

/-- Coordinate representation of `lastCoordState`. -/
@[simp, grind =]
theorem ofLp_lastCoordState (d : ℕ) [NeZero d] (s : ℝ) :
    (lastCoordState d s).ofLp =
      Pi.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ s := by
  simp [lastCoordState_def]

/-- Scalar homogeneity `lastCoordState d s = s • lastCoordState d 1`. -/
theorem lastCoordState_eq_smul_one (d : ℕ) [NeZero d] (s : ℝ) :
    lastCoordState d s = s • lastCoordState d 1 := by
  ext i
  simp [ofLp_lastCoordState, Pi.single_apply]

private lemma single_dotProduct_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i : n) (a b : ℝ) :
    Pi.single i a ⬝ᵥ (M *ᵥ Pi.single i b) = M i i * (a * b) := by
  simp only [dotProduct, Pi.single_apply, Matrix.mulVec]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      ring
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- One-dimensional last-coordinate reduction of the minimum-energy optimal control cost: when
`lastCoordState d 1 ∈ equilibriumSubspace A` and `(A, B)` is controllable,
$c([0,\dots,s_1]^\top, [0,\dots,s_2]^\top) = W^{-1}_{d-1, d-1} (s_1 - s_2)^2$ with
$W^{-1}_{d-1, d-1} > 0$. -/
theorem optimalControlCost_norm_sq_lastCoordState {d m : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    (heq : lastCoordState d 1 ∈ equilibriumSubspace A) (s₁ s₂ : ℝ) :
    let idx : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
    optimalControlCost A B
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ ‖p.2‖ ^ 2)
        (lastCoordState d s₁) (lastCoordState d s₂) =
      (controllabilityGramian01 A B)⁻¹ idx idx * (s₁ - s₂) ^ 2 ∧
      0 < (controllabilityGramian01 A B)⁻¹ idx idx := by
  intro idx
  have hs₁ : lastCoordState d s₁ ∈ equilibriumSubspace A := by
    rw [lastCoordState_eq_smul_one]
    exact Submodule.smul_mem _ s₁ heq
  refine ⟨?_, (posDef_inv_controllabilityGramian01_of_isControllable hctrl).diag_pos⟩
  rw [optimalControlCost_norm_sq_of_mem_equilibriumSubspace hctrl hs₁]
  have hdiff : (lastCoordState d s₂).ofLp - (lastCoordState d s₁).ofLp =
      Pi.single idx (s₂ - s₁) := by
    ext i
    simp only [idx, Pi.sub_apply, ofLp_lastCoordState, Pi.single_apply]
    split_ifs <;> ring
  rw [hdiff, single_dotProduct_mulVec_single]
  ring

end Papers.arxiv_2312_10197
