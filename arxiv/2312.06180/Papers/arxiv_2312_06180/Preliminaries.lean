module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yin, Bayu Jayawardhana, Stephan Trenn,
   "Contraction analysis of time-varying DAE systems via auxiliary ODE systems",
   arXiv:2312.06180 (v1), https://arxiv.org/abs/2312.06180. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06180.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Preliminaries, Variational Reduction, and Auxiliary ODE Systems

Formalizes the reduced variational DAE equations and counterexample of Section II together with
the auxiliary ODE framework, Lemma III.2, the
parameter-sensitivity example, and the weighted auxiliary Jacobian Coppel bound of Section III-B
of Yin, Jayawardhana, and Trenn
(*Contraction analysis of time-varying DAE systems via auxiliary ODE systems*, arXiv:2312.06180v1):

1. **Variational DAE algebraic elimination and reduced ODE**:
   elimination $\nu(t) = -F(t)^{-1} E(t) \xi(t)$ of the algebraic variation
   (`algebraic_eq_of_isVariationalDAESolution`) and derivation of the reduced variational ODE
   $\dot{\xi}(t) = (A(t) - B(t) F(t)^{-1} E(t)) \xi(t)$
   (`hasDerivAt_reducedVariational_of_isVariationalDAESolution`).
2. **Time-varying non-contracting DAE counterexample**:
   the linear time-varying DAE $\dot{w} = -w + e^{-3t} z$, $0 = e^{3t} w + z$
   (`timeVaryingCounterexampleDAE`), whose reduced ODE $\dot{w} = -2w$ is exponentially contractive
   (`hasDerivAt_reduced_timeVaryingCounterexampleDAE`) while the full DAE trajectory
   $w(t) = w_0 e^{-2t}$, $z(t) = -w_0 e^t$ (`isSolution_timeVaryingCounterexampleDAE`) fails to
   contract (`not_isContracting_timeVaryingCounterexampleDAE`).
3. **Auxiliary ODE systems and Lemma III.2**:
   the lifted auxiliary blocks $C(t)$ and $D(t)$ (`auxiliaryBlockC`, `auxiliaryBlockD`), the block
   auxiliary ODE matrix (`auxiliaryODEMatrix`), solutions of the auxiliary ODE
   (`IsAuxiliaryODESolution`), exact exponential decay $\dot{q} = -\gamma q$ of the algebraic
   residual $q(t) = E(t)\xi_\gamma(t) + F(t)\nu_\gamma(t)$
   (`hasDerivAt_residual_of_isAuxiliaryODESolution`,
   `residual_eq_exp_smul_of_isAuxiliaryODESolution`), the coupled reduced-residual ODE
   (`hasDerivAt_reduced_add_residual_of_isAuxiliaryODESolution`), and embedding of variational DAE
   solutions into auxiliary ODE solutions (`isAuxiliaryODESolution_of_isVariationalDAESolution`,
   `variationalDAE_exp_stable_of_auxiliaryODE_exp_stable`).
4. **Parameter-sensitivity illustrative example**:
   the linear DAE $\dot{w} = -2 e^t z$, $0 = e^{-t} w - z$ (`exam3DAE`), its exact DAE trajectory
   (`isSolution_exam3DAE`), non-convergence to zero of the auxiliary ODE at $\gamma = 1$
   (`exam3_auxODE_gamma_one_not_tendsto_zero`), and exponential decay at rate $2$ of the auxiliary
   ODE at $\gamma = 4$ (`exam3_auxODE_gamma_four_exp_decay`).
5. **Weighted auxiliary Jacobian and Coppel inequality decay**:
   the coordinate-transformed auxiliary Jacobian
   $J_M(t) = \dot{M} M^{-1} + M A_{\mathrm{aux}} M^{-1}$ (`weightedAuxiliaryJacobian`), the
   transformed ODE (`hasDerivAt_transformed_of_isAuxiliaryODESolution`), and exponential decay from
   a uniform negative matrix measure bound via Coppel's inequality
   (`auxiliaryODE_exp_decay_of_lpLogNorm_le`).

## Main declarations

* `Papers.arxiv_2312_06180.algebraic_eq_of_isVariationalDAESolution`,
  `Papers.arxiv_2312_06180.hasDerivAt_reducedVariational_of_isVariationalDAESolution`.
* `Papers.arxiv_2312_06180.timeVaryingCounterexampleDAE`,
  `Papers.arxiv_2312_06180.isSolution_timeVaryingCounterexampleDAE`,
  `Papers.arxiv_2312_06180.hasDerivAt_reduced_timeVaryingCounterexampleDAE`,
  `Papers.arxiv_2312_06180.not_isContracting_timeVaryingCounterexampleDAE`.
* `Papers.arxiv_2312_06180.auxiliaryBlockC`,
  `Papers.arxiv_2312_06180.auxiliaryBlockD`,
  `Papers.arxiv_2312_06180.auxiliaryODEMatrix`,
  `Papers.arxiv_2312_06180.IsAuxiliaryODESolution`,
  `Papers.arxiv_2312_06180.hasDerivAt_sumElim_of_isAuxiliaryODESolution`,
  `Papers.arxiv_2312_06180.hasDerivAt_residual_of_isAuxiliaryODESolution`,
  `Papers.arxiv_2312_06180.residual_eq_exp_smul_of_isAuxiliaryODESolution`,
  `Papers.arxiv_2312_06180.hasDerivAt_reduced_add_residual_of_isAuxiliaryODESolution`,
  `Papers.arxiv_2312_06180.isAuxiliaryODESolution_of_isVariationalDAESolution`,
  `Papers.arxiv_2312_06180.variationalDAE_exp_stable_of_auxiliaryODE_exp_stable`.
* `Papers.arxiv_2312_06180.exam3DAE`,
  `Papers.arxiv_2312_06180.isSolution_exam3DAE`,
  `Papers.arxiv_2312_06180.exam3_auxODE_gamma_one_solution`,
  `Papers.arxiv_2312_06180.exam3_auxODE_gamma_one_tendsto`,
  `Papers.arxiv_2312_06180.exam3_auxODE_gamma_one_not_tendsto_zero`,
  `Papers.arxiv_2312_06180.exam3_auxODE_gamma_four_solution`,
  `Papers.arxiv_2312_06180.exam3_auxODE_gamma_four_exp_decay`.
* `Papers.arxiv_2312_06180.weightedAuxiliaryJacobian`,
  `Papers.arxiv_2312_06180.hasDerivAt_transformed_of_isAuxiliaryODESolution`,
  `Papers.arxiv_2312_06180.auxiliaryODE_exp_decay_of_lpLogNorm_le`.

## Source correspondence

* `ieeecolor.tex` (`arXiv:2312.06180v1`):
  - Reduced variational system `\label{eq:re}` (lines 189–192) ↔
    `algebraic_eq_of_isVariationalDAESolution`,
    `hasDerivAt_reducedVariational_of_isVariationalDAESolution`.
  - Counterexample `\label{exam1}` (lines 194–201) ↔
    `timeVaryingCounterexampleDAE`, `isSolution_timeVaryingCounterexampleDAE`,
    `hasDerivAt_reduced_timeVaryingCounterexampleDAE`,
    `not_isContracting_timeVaryingCounterexampleDAE`.
  - Auxiliary ODE `\label{auxode}`,
    `\label{auxode0}` and Lemma III.2 (`\label{lemma1}`, lines 587–622, 666–671, 763–771) ↔
    `auxiliaryBlockC`, `auxiliaryBlockD`, `auxiliaryODEMatrix`, `IsAuxiliaryODESolution`,
    `hasDerivAt_residual_of_isAuxiliaryODESolution`,
    `residual_eq_exp_smul_of_isAuxiliaryODESolution`,
    `hasDerivAt_reduced_add_residual_of_isAuxiliaryODESolution`,
    `isAuxiliaryODESolution_of_isVariationalDAESolution`,
    `variationalDAE_exp_stable_of_auxiliaryODE_exp_stable`.
  - Illustrative example `\label{exam3}`, `\label{exam31}` (lines 628–648) ↔
    `exam3DAE`, `isSolution_exam3DAE`, `exam3_auxODE_gamma_one_solution`,
    `exam3_auxODE_gamma_one_not_tendsto_zero`, `exam3_auxODE_gamma_four_solution`,
    `exam3_auxODE_gamma_four_exp_decay`.
  - Weighted auxiliary Jacobian `\label{j1}` and Coppel inequality decay `\label{auxode01}`,
    `\label{dini21}` (lines 772–876) ↔
    `weightedAuxiliaryJacobian`, `hasDerivAt_transformed_of_isAuxiliaryODESolution`,
    `auxiliaryODE_exp_decay_of_lpLogNorm_le`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2312_06180/Counterexamples.lean` for:
- Total time derivative of $\partial g / \partial z$ printed on line 596; here `dE` and `dF` are
  taken directly as the exact time derivatives `HasDerivAt E (dE t) t` and `HasDerivAt F (dF t) t`
  along the base trajectory.
- Condition-number hypothesis $\|M(t)^{-1}\|_q \|M(t_0)\|_q \le C_M$ in
  `auxiliaryODE_exp_decay_of_lpLogNorm_le` (Theorem III.4, line 867).
-/

public section

namespace Papers.arxiv_2312_06180

open Filter Function MeasureTheory Matrix Set
open scoped ENNReal NNReal Topology

/-! ### 1. Variational DAE algebraic elimination and reduced ODE -/

section VariationalReduction
variable {n m : Type*}

/-- Along any solution $(\xi, \nu)$ of the variational DAE system with invertible algebraic
Jacobian $F(t)$, the algebraic variation satisfies $\nu(t) = -F(t)^{-1} E(t) \xi(t)$ for all
$t \ge t_0$. -/
theorem algebraic_eq_of_isVariationalDAESolution [Fintype n] [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {t₀ : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hsol : IsVariationalDAESolution A B E F t₀ ξ ν)
    (hF : ∀ t ≥ t₀, IsUnit (F t).det) :
    ∀ t ≥ t₀, ν t = -(F t)⁻¹ *ᵥ (E t *ᵥ ξ t) := by
  intro t ht
  have halg : F t *ᵥ ν t = -(E t *ᵥ ξ t) :=
    eq_neg_of_add_eq_zero_right ((isVariationalDAESolution_iff _ _ _ _ _ _ _).mp hsol t ht).2
  have hmul := congrArg ((F t)⁻¹ *ᵥ ·) halg
  rw [mulVec_mulVec, nonsing_inv_mul _ (hF t ht), one_mulVec, mulVec_neg, ← neg_mulVec] at hmul
  exact hmul

/-- Along any solution $(\xi, \nu)$ of the variational DAE system with invertible algebraic
Jacobian $F(t)$, the differential component $\xi$ satisfies the reduced variational ODE
$\dot{\xi}(t) = (A(t) - B(t) F(t)^{-1} E(t)) \xi(t)$ for all $t \ge t_0$. -/
theorem hasDerivAt_reducedVariational_of_isVariationalDAESolution
    [Fintype n] [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {t₀ : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hsol : IsVariationalDAESolution A B E F t₀ ξ ν)
    (hF : ∀ t ≥ t₀, IsUnit (F t).det) :
    ∀ t ≥ t₀, HasDerivAt ξ (reducedVariationalMatrix A B E F t *ᵥ ξ t) t := by
  intro t ht
  have hν := algebraic_eq_of_isVariationalDAESolution hsol hF t ht
  refine ((isVariationalDAESolution_iff _ _ _ _ _ _ _).mp hsol t ht).1.congr_deriv ?_
  rw [hν, reducedVariationalMatrix_apply, sub_mulVec, neg_mulVec, mulVec_neg,
    mulVec_mulVec, mulVec_mulVec, sub_eq_add_neg]

end VariationalReduction

/-! ### 2. Counterexample: contractive reduced system without DAE contraction -/

/-- The scalar time-varying index-1 DAE counterexample
$\dot{w} = -w + e^{-3t} z$, $0 = e^{3t} w + z$, whose reduced ODE $\dot{w} = -2w$ is exponentially
stable while its algebraic component $z(t) = -w_0 e^t$ diverges exponentially. -/
noncomputable def timeVaryingCounterexampleDAE : TimeVaryingDAE (Fin 1) (Fin 1) where
  f t w z := fun _ ↦ -w 0 + Real.exp (-3 * t) * z 0
  g t w z := fun _ ↦ Real.exp (3 * t) * w 0 + z 0

/-- Definitional unfolding of `timeVaryingCounterexampleDAE`. -/
theorem timeVaryingCounterexampleDAE_def :
    timeVaryingCounterexampleDAE =
      { f := fun t w z _ ↦ -w 0 + Real.exp (-3 * t) * z 0
        g := fun t w z _ ↦ Real.exp (3 * t) * w 0 + z 0 } := by rfl

@[simp, grind =]
theorem timeVaryingCounterexampleDAE_f (t : ℝ) (w z : Fin 1 → ℝ) (i : Fin 1) :
    timeVaryingCounterexampleDAE.f t w z i = -w 0 + Real.exp (-3 * t) * z 0 := by rfl

@[simp, grind =]
theorem timeVaryingCounterexampleDAE_g (t : ℝ) (w z : Fin 1 → ℝ) (i : Fin 1) :
    timeVaryingCounterexampleDAE.g t w z i = Real.exp (3 * t) * w 0 + z 0 := by rfl

/-- For every initial value $w_0 \in \mathbb{R}$, the pair $w(t) = w_0 e^{-2t}$,
$z(t) = -w_0 e^t$ is a solution of `timeVaryingCounterexampleDAE` on $[0, \infty)$. -/
theorem isSolution_timeVaryingCounterexampleDAE (w₀ : ℝ) :
    timeVaryingCounterexampleDAE.IsSolution 0
      (fun t _ ↦ w₀ * Real.exp (-2 * t))
      (fun t _ ↦ -w₀ * Real.exp t) := by
  rw [TimeVaryingDAE.isSolution_iff]
  intro t _
  refine ⟨hasDerivAt_pi.mpr fun _ ↦ ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ w₀ * Real.exp (-2 * s))
        (w₀ * (Real.exp (-2 * t) * (-2))) t := by
      simpa using (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).const_mul w₀
    refine hd.congr_deriv ?_
    simp only [timeVaryingCounterexampleDAE_f]
    have hexp : Real.exp (-3 * t) * (-w₀ * Real.exp t) = -w₀ * Real.exp (-2 * t) := by
      calc Real.exp (-3 * t) * (-w₀ * Real.exp t)
        _ = -w₀ * (Real.exp (-3 * t) * Real.exp t) := by ring
        _ = -w₀ * Real.exp (-3 * t + t) := by rw [← Real.exp_add]
        _ = -w₀ * Real.exp (-2 * t) := by ring_nf
    linarith
  · ext i
    simp only [timeVaryingCounterexampleDAE_g, Pi.zero_apply]
    calc Real.exp (3 * t) * (w₀ * Real.exp (-2 * t)) + -w₀ * Real.exp t
      _ = w₀ * (Real.exp (3 * t) * Real.exp (-2 * t)) - w₀ * Real.exp t := by ring
      _ = w₀ * Real.exp (3 * t + -2 * t) - w₀ * Real.exp t := by rw [← Real.exp_add]
      _ = w₀ * Real.exp t - w₀ * Real.exp t := by ring_nf
      _ = 0 := sub_self _

/-- The differential state component $w(t) = w_0 e^{-2t}$ of `timeVaryingCounterexampleDAE`
satisfies the exponentially contractive reduced ODE $\dot{w} = -2w$. -/
theorem hasDerivAt_reduced_timeVaryingCounterexampleDAE (w₀ t : ℝ) :
    HasDerivAt (fun s ↦ w₀ * Real.exp (-2 * s)) (-2 * (w₀ * Real.exp (-2 * t))) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ w₀ * Real.exp (-2 * s))
      (w₀ * (Real.exp (-2 * t) * (-2))) t := by
    simpa using (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).const_mul w₀
  exact hd.congr_deriv (by ring)

/-- Despite having the exponentially contractive reduced system $\dot{w} = -2w$, the time-varying
DAE system `timeVaryingCounterexampleDAE` is **not** contracting on $[0, \infty)$ with respect to
any $\ell^p$ norm ($1 \le p \le \infty$). -/
theorem not_isContracting_timeVaryingCounterexampleDAE (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ timeVaryingCounterexampleDAE.IsContracting p 0 := by
  rw [TimeVaryingDAE.isContracting_iff]
  rintro ⟨c, hc, α, hα, hbound⟩
  let w₁ : ℝ → Fin 1 → ℝ := fun t _ ↦ (1 : ℝ) * Real.exp (-2 * t)
  let z₁ : ℝ → Fin 1 → ℝ := fun t _ ↦ -(1 : ℝ) * Real.exp t
  let w₂ : ℝ → Fin 1 → ℝ := fun t _ ↦ (0 : ℝ) * Real.exp (-2 * t)
  let z₂ : ℝ → Fin 1 → ℝ := fun t _ ↦ -(0 : ℝ) * Real.exp t
  have hsol₁ := isSolution_timeVaryingCounterexampleDAE 1
  have hsol₂ := isSolution_timeVaryingCounterexampleDAE 0
  let x₀ : WithLp p (Fin 1 ⊕ Fin 1 → ℝ) :=
    WithLp.toLp p (Sum.elim (w₁ 0 - w₂ 0) (z₁ 0 - z₂ 0))
  let t : ℝ := max 0 (Real.log (c * ‖x₀‖ + 1))
  have ht₀ : t ≥ 0 := le_max_left 0 _
  have hle := hbound w₁ z₁ w₂ z₂ hsol₁ hsol₂ t ht₀
  have hcoord : Real.exp t ≤
      ‖WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ := by
    have h1 := PiLp.norm_apply_le
      (WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))) (Sum.inr (0 : Fin 1))
    have hval : (WithLp.toLp p (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))).ofLp (Sum.inr 0) =
        -Real.exp t := by
      simp [z₁, z₂]
    rw [hval, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos t)] at h1
    exact h1
  have hexp_le : Real.exp (-α * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hrhs : c * Real.exp (-α * t) * ‖x₀‖ ≤ c * ‖x₀‖ := by
    have hcn : 0 ≤ c * ‖x₀‖ := mul_nonneg hc.le (norm_nonneg x₀)
    nlinarith
  have hlt : c * ‖x₀‖ < Real.exp t := by
    have hpos : 0 < c * ‖x₀‖ + 1 := by positivity
    have hlog : Real.log (c * ‖x₀‖ + 1) ≤ t := le_max_right 0 _
    calc c * ‖x₀‖ < c * ‖x₀‖ + 1 := lt_add_one _
      _ = Real.exp (Real.log (c * ‖x₀‖ + 1)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr hlog
  linarith

/-! ### 3. Auxiliary ODE system and Lemma III.2 -/

section AuxiliaryODE
variable {n m : Type*}

/-- The auxiliary block matrix $C(t) = \gamma E(t) + \dot{E}(t) + E(t) A(t) \in
\mathbb{R}^{m \times n}$ appearing in the lifted auxiliary ODE system. -/
def auxiliaryBlockC [Fintype n] (E dE : ℝ → Matrix m n ℝ) (A : ℝ → Matrix n n ℝ)
    (γ : ℝ) (t : ℝ) : Matrix m n ℝ :=
  γ • E t + dE t + E t * A t

/-- Definitional unfolding of `auxiliaryBlockC`. -/
theorem auxiliaryBlockC_def [Fintype n] (E dE : ℝ → Matrix m n ℝ) (A : ℝ → Matrix n n ℝ)
    (γ : ℝ) :
    auxiliaryBlockC E dE A γ = fun t ↦ γ • E t + dE t + E t * A t := by rfl

@[simp, grind =]
theorem auxiliaryBlockC_apply [Fintype n] (E dE : ℝ → Matrix m n ℝ) (A : ℝ → Matrix n n ℝ)
    (γ : ℝ) (t : ℝ) :
    auxiliaryBlockC E dE A γ t = γ • E t + dE t + E t * A t := by rfl

/-- The auxiliary block matrix $D(t) = \gamma F(t) + \dot{F}(t) + E(t) B(t) \in
\mathbb{R}^{m \times m}$ appearing in the lifted auxiliary ODE system. -/
def auxiliaryBlockD [Fintype n] (F dF : ℝ → Matrix m m ℝ) (E : ℝ → Matrix m n ℝ)
    (B : ℝ → Matrix n m ℝ) (γ : ℝ) (t : ℝ) : Matrix m m ℝ :=
  γ • F t + dF t + E t * B t

/-- Definitional unfolding of `auxiliaryBlockD`. -/
theorem auxiliaryBlockD_def [Fintype n] (F dF : ℝ → Matrix m m ℝ) (E : ℝ → Matrix m n ℝ)
    (B : ℝ → Matrix n m ℝ) (γ : ℝ) :
    auxiliaryBlockD F dF E B γ = fun t ↦ γ • F t + dF t + E t * B t := by rfl

@[simp, grind =]
theorem auxiliaryBlockD_apply [Fintype n] (F dF : ℝ → Matrix m m ℝ) (E : ℝ → Matrix m n ℝ)
    (B : ℝ → Matrix n m ℝ) (γ : ℝ) (t : ℝ) :
    auxiliaryBlockD F dF E B γ t = γ • F t + dF t + E t * B t := by rfl

/-- The block coefficient matrix
$\begin{bmatrix} A(t) & B(t) \\ -F(t)^{-1} C(t) & -F(t)^{-1} D(t) \end{bmatrix}$
of the **auxiliary ODE system** on $\mathbb{R}^n \oplus \mathbb{R}^m$. -/
noncomputable def auxiliaryODEMatrix [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ)
    (γ : ℝ) (t : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (A t) (B t)
    (-(F t)⁻¹ * auxiliaryBlockC E dE A γ t)
    (-(F t)⁻¹ * auxiliaryBlockD F dF E B γ t)

/-- Definitional unfolding of `auxiliaryODEMatrix`. -/
theorem auxiliaryODEMatrix_def [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ) (γ : ℝ) :
    auxiliaryODEMatrix A B E F dE dF γ = fun t ↦
      Matrix.fromBlocks (A t) (B t)
        (-(F t)⁻¹ * auxiliaryBlockC E dE A γ t)
        (-(F t)⁻¹ * auxiliaryBlockD F dF E B γ t) := by rfl

@[simp, grind =]
theorem auxiliaryODEMatrix_apply [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ) (γ : ℝ) (t : ℝ) :
    auxiliaryODEMatrix A B E F dE dF γ t =
      Matrix.fromBlocks (A t) (B t)
        (-(F t)⁻¹ * auxiliaryBlockC E dE A γ t)
        (-(F t)⁻¹ * auxiliaryBlockD F dF E B γ t) := by rfl

/-- A pair of trajectories $(\xi_\gamma, \nu_\gamma)$ is a solution of the **auxiliary ODE
system** $\dot{\xi}_\gamma = A(t)\xi_\gamma + B(t)\nu_\gamma$,
$\dot{\nu}_\gamma = -F(t)^{-1}(C(t)\xi_\gamma + D(t)\nu_\gamma)$ on $[t_0, \infty)$. -/
def IsAuxiliaryODESolution [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ)
    (γ t₀ : ℝ) (ξ : ℝ → n → ℝ) (ν : ℝ → m → ℝ) : Prop :=
  ∀ t ≥ t₀,
    HasDerivAt ξ (A t *ᵥ ξ t + B t *ᵥ ν t) t ∧
    HasDerivAt ν
      (-(F t)⁻¹ *ᵥ (auxiliaryBlockC E dE A γ t *ᵥ ξ t +
        auxiliaryBlockD F dF E B γ t *ᵥ ν t)) t

/-- Definitional unfolding of `IsAuxiliaryODESolution`. -/
theorem isAuxiliaryODESolution_def [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ)
    (γ t₀ : ℝ) (ξ : ℝ → n → ℝ) (ν : ℝ → m → ℝ) :
    IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ ν =
      (∀ t ≥ t₀,
        HasDerivAt ξ (A t *ᵥ ξ t + B t *ᵥ ν t) t ∧
        HasDerivAt ν
          (-(F t)⁻¹ *ᵥ (auxiliaryBlockC E dE A γ t *ᵥ ξ t +
            auxiliaryBlockD F dF E B γ t *ᵥ ν t)) t) := by rfl

@[simp, grind =]
theorem isAuxiliaryODESolution_iff [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ)
    (γ t₀ : ℝ) (ξ : ℝ → n → ℝ) (ν : ℝ → m → ℝ) :
    IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ ν ↔
      ∀ t ≥ t₀,
        HasDerivAt ξ (A t *ᵥ ξ t + B t *ᵥ ν t) t ∧
        HasDerivAt ν
          (-(F t)⁻¹ *ᵥ (auxiliaryBlockC E dE A γ t *ᵥ ξ t +
            auxiliaryBlockD F dF E B γ t *ᵥ ν t)) t := by exact Iff.rfl

private lemma hasDerivAt_mulVec {k l : Type*} [Fintype l]
    {M : ℝ → Matrix k l ℝ} {dM : Matrix k l ℝ} {v : ℝ → l → ℝ} {dv : l → ℝ} {t : ℝ}
    (hM : HasDerivAt M dM t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (dM *ᵥ v t + M t *ᵥ dv) t := by
  rw [hasDerivAt_pi] at hv ⊢
  intro i
  have hM_row := hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i)
  have hsum : HasDerivAt (fun s ↦ ∑ j : l, M s i j * v s j)
      (∑ j : l, (dM i j * v t j + M t i j * dv j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hM_row j).mul (hv j)
  refine hsum.congr_deriv ?_
  simp only [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib]

private lemma hasDerivAt_sumElim {k l : Type*}
    {ξ : ℝ → k → ℝ} {dξ : k → ℝ} {ν : ℝ → l → ℝ} {dν : l → ℝ} {t : ℝ}
    (hξ : HasDerivAt ξ dξ t) (hν : HasDerivAt ν dν t) :
    HasDerivAt (fun s ↦ Sum.elim (ξ s) (ν s)) (Sum.elim dξ dν) t := by
  rw [hasDerivAt_pi] at hξ hν ⊢
  rintro (i | j)
  · simpa using hξ i
  · simpa using hν j

/-- Along any solution $(\xi_\gamma, \nu_\gamma)$ of the auxiliary ODE system, the block state
vector $x(t) = \begin{bmatrix} \xi_\gamma(t) \\ \nu_\gamma(t) \end{bmatrix}$ satisfies
$\dot{x}(t) = A_{\mathrm{aux}}(t) x(t)$ for all $t \ge t_0$. -/
theorem hasDerivAt_sumElim_of_isAuxiliaryODESolution
    [Fintype n] [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {γ t₀ : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hsol : IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ ν) :
    ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ Sum.elim (ξ s) (ν s))
        (auxiliaryODEMatrix A B E F dE dF γ t *ᵥ Sum.elim (ξ t) (ν t)) t := by
  intro t ht
  obtain ⟨hξ, hν⟩ := hsol t ht
  refine (hasDerivAt_sumElim hξ hν).congr_deriv ?_
  rw [auxiliaryODEMatrix_apply, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, ← mulVec_mulVec, ← mulVec_add]

/-- Along any solution $(\xi_\gamma, \nu_\gamma)$ of the auxiliary ODE system with invertible
$F(t)$ and differentiable constraint Jacobians $E(t), F(t)$, the algebraic residual
$q(t) = E(t)\xi_\gamma(t) + F(t)\nu_\gamma(t)$ satisfies the homogeneous linear ODE
$\dot{q}(t) = -\gamma q(t)$ for all $t \ge t_0$. -/
theorem hasDerivAt_residual_of_isAuxiliaryODESolution
    [Fintype n] [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {γ t₀ : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hF : ∀ t ≥ t₀, IsUnit (F t).det)
    (hdE : ∀ t ≥ t₀, HasDerivAt E (dE t) t)
    (hdF : ∀ t ≥ t₀, HasDerivAt F (dF t) t)
    (hsol : IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ ν) :
    ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ E s *ᵥ ξ s + F s *ᵥ ν s)
        (-γ • (E t *ᵥ ξ t + F t *ᵥ ν t)) t := by
  intro t ht
  obtain ⟨hξ, hν⟩ := hsol t ht
  have h1 := hasDerivAt_mulVec (hdE t ht) hξ
  have h2 := hasDerivAt_mulVec (hdF t ht) hν
  refine (h1.add h2).congr_deriv ?_
  have hFF : F t *ᵥ (-(F t)⁻¹ *ᵥ (auxiliaryBlockC E dE A γ t *ᵥ ξ t +
      auxiliaryBlockD F dF E B γ t *ᵥ ν t)) =
      -(auxiliaryBlockC E dE A γ t *ᵥ ξ t + auxiliaryBlockD F dF E B γ t *ᵥ ν t) := by
    rw [neg_mulVec, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (hF t ht), one_mulVec]
  rw [hFF]
  ext i
  simp only [auxiliaryBlockC_apply, auxiliaryBlockD_apply, add_mulVec, smul_mulVec,
    mulVec_add, mulVec_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Along any solution $(\xi_\gamma, \nu_\gamma)$ of the auxiliary ODE system with invertible
$F(t)$ and differentiable constraint Jacobians $E(t), F(t)$, the algebraic residual decays
exponentially as
$E(t)\xi_\gamma(t) + F(t)\nu_\gamma(t) = e^{-\gamma(t - t_0)}(E(t_0)\xi_\gamma(t_0) +
F(t_0)\nu_\gamma(t_0))$ for all $t \ge t_0$. -/
theorem residual_eq_exp_smul_of_isAuxiliaryODESolution
    [Fintype n] [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {γ t₀ : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hF : ∀ t ≥ t₀, IsUnit (F t).det)
    (hdE : ∀ t ≥ t₀, HasDerivAt E (dE t) t)
    (hdF : ∀ t ≥ t₀, HasDerivAt F (dF t) t)
    (hsol : IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ ν) :
    ∀ t ≥ t₀,
      E t *ᵥ ξ t + F t *ᵥ ν t =
        Real.exp (-γ * (t - t₀)) • (E t₀ *ᵥ ξ t₀ + F t₀ *ᵥ ν t₀) := by
  intro t ht
  have hres := hasDerivAt_residual_of_isAuxiliaryODESolution hF hdE hdF hsol
  ext i
  let q : ℝ → ℝ := fun s ↦ (E s *ᵥ ξ s + F s *ᵥ ν s) i
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (γ * (s - t₀)) * q s
  have hΦ_deriv : ∀ s ≥ t₀, HasDerivAt Φ 0 s := fun s hs ↦ by
    have hq_s : HasDerivAt q (-γ * q s) s := by
      simpa [q] using (hasDerivAt_pi.mp (hres s hs)) i
    have hexp_s : HasDerivAt (fun r ↦ Real.exp (γ * (r - t₀)))
        (Real.exp (γ * (s - t₀)) * γ) s := by
      simpa using (((hasDerivAt_id s).sub_const t₀).const_mul γ).exp
    exact (hexp_s.mul hq_s).congr_deriv (by ring)
  have hΦ_eq : Φ t = Φ t₀ := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rfl
    · have hcont : ContinuousOn Φ (Icc t₀ t) := fun s hs ↦
        (hΦ_deriv s hs.1).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Ioo t₀ t, HasDerivAt Φ (deriv Φ s) s := fun s hs ↦ by
        have hd := hΦ_deriv s hs.1.le
        rwa [hd.deriv]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ (deriv Φ) hlt hcont hdiff
      rw [(hΦ_deriv c hc.1.le).deriv, eq_comm, div_eq_zero_iff] at hslope
      rcases hslope with hsub | hne
      · exact sub_eq_zero.mp hsub
      · exact absurd hne (sub_ne_zero.mpr hlt.ne')
  have hΦ₀ : Φ t₀ = q t₀ := by simp [Φ]
  rw [hΦ₀] at hΦ_eq
  simp only [Pi.smul_apply, smul_eq_mul]
  calc q t = Real.exp (-γ * (t - t₀)) * Φ t := by
        dsimp only [Φ]
        rw [← mul_assoc, ← Real.exp_add]
        have : -γ * (t - t₀) + γ * (t - t₀) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
    _ = Real.exp (-γ * (t - t₀)) * q t₀ := by rw [hΦ_eq]

/-- Along any solution $(\xi_\gamma, \nu_\gamma)$ of the auxiliary ODE system with invertible
$F(t)$, the state component $\xi_\gamma$ satisfies the perturbed reduced variational ODE
$\dot{\xi}_\gamma(t) = A_{\mathrm{red}}(t)\xi_\gamma(t) + B(t) F(t)^{-1} q(t)$
driven by the algebraic residual $q(t) = E(t)\xi_\gamma(t) + F(t)\nu_\gamma(t)$. -/
theorem hasDerivAt_reduced_add_residual_of_isAuxiliaryODESolution
    [Fintype n] [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {γ t₀ : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hF : ∀ t ≥ t₀, IsUnit (F t).det)
    (hsol : IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ ν) :
    ∀ t ≥ t₀,
      HasDerivAt ξ
        (reducedVariationalMatrix A B E F t *ᵥ ξ t +
          (B t * (F t)⁻¹) *ᵥ (E t *ᵥ ξ t + F t *ᵥ ν t)) t := by
  intro t ht
  refine (hsol t ht).1.congr_deriv ?_
  rw [reducedVariationalMatrix_apply, sub_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc (B t) (F t)⁻¹ (F t), nonsing_inv_mul _ (hF t ht), Matrix.mul_one]
  abel

/-- **Lemma III.2 (`\label{lemma1}`, variational embedding into the auxiliary ODE)**: every
solution $(\xi, \nu)$ of the variational DAE system with differentiable algebraic component $\nu$,
invertible $F(t)$, and differentiable constraint Jacobians $E(t), F(t)$ is a solution of the
auxiliary ODE system for every $\gamma \in \mathbb{R}$. -/
theorem isAuxiliaryODESolution_of_isVariationalDAESolution
    [Fintype n] [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {t₀ : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hEF : ∀ t ≥ t₀, IsUnit (F t).det ∧ HasDerivAt E (dE t) t ∧ HasDerivAt F (dF t) t)
    (hsol : IsVariationalDAESolution A B E F t₀ ξ ν)
    (hν_diff : ∀ t ≥ t₀, DifferentiableAt ℝ ν t) (γ : ℝ) :
    IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ ν := by
  rw [isVariationalDAESolution_iff] at hsol
  rw [isAuxiliaryODESolution_iff]
  intro t ht
  obtain ⟨hFt, hdEt, hdFt⟩ := hEF t ht
  obtain ⟨hξt, halgt⟩ := hsol t ht
  refine ⟨hξt, ?_⟩
  let q : ℝ → m → ℝ := fun s ↦ E s *ᵥ ξ s + F s *ᵥ ν s
  have hq_deriv : HasDerivAt q
      (dE t *ᵥ ξ t + E t *ᵥ (A t *ᵥ ξ t + B t *ᵥ ν t) +
        (dF t *ᵥ ν t + F t *ᵥ deriv ν t)) t :=
    (hasDerivAt_mulVec hdEt hξt).add (hasDerivAt_mulVec hdFt (hν_diff t ht).hasDerivAt)
  have hq_zero_within : HasDerivWithinAt q 0 (Ici t) t := by
    have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (0 : m → ℝ)) 0 (Ici t) t :=
      hasDerivWithinAt_const t (Ici t) (0 : m → ℝ)
    exact hconst.congr (fun s (hs : s ≥ t) ↦ (hsol s (ht.trans hs)).2) halgt
  have hq_eq_zero :
      dE t *ᵥ ξ t + E t *ᵥ (A t *ᵥ ξ t + B t *ᵥ ν t) +
        (dF t *ᵥ ν t + F t *ᵥ deriv ν t) = 0 :=
    (hq_deriv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
      (hq_zero_within.derivWithin (uniqueDiffWithinAt_Ici t))
  have hF_deriv : F t *ᵥ deriv ν t =
      -(auxiliaryBlockC E dE A γ t *ᵥ ξ t + auxiliaryBlockD F dF E B γ t *ᵥ ν t) := by
    ext i
    have hi := congrFun hq_eq_zero i
    have halgi := congrFun halgt i
    simp only [auxiliaryBlockC_apply, auxiliaryBlockD_apply, add_mulVec, smul_mulVec,
      mulVec_add, mulVec_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at hi halgi ⊢
    linarith [congrArg (γ * ·) halgi]
  have hderiv_eq : deriv ν t =
      -(F t)⁻¹ *ᵥ (auxiliaryBlockC E dE A γ t *ᵥ ξ t +
        auxiliaryBlockD F dF E B γ t *ᵥ ν t) := by
    have hmul := congrArg ((F t)⁻¹ *ᵥ ·) hF_deriv
    rw [mulVec_mulVec, nonsing_inv_mul _ hFt, one_mulVec, mulVec_neg, ← neg_mulVec] at hmul
    exact hmul
  exact hderiv_eq ▸ (hν_diff t ht).hasDerivAt

/-- **Lemma III.2 (`\label{lemma1}`, exponential stability transfer from the auxiliary ODE to the
variational DAE)**: if there exists $\gamma \ge 0$ such that every solution of the auxiliary ODE
system satisfies an exponential decay bound $\|\Xi_\gamma(t)\|_p \le c e^{-\alpha t}
\|\Xi_\gamma(t_0)\|_p$ on $[t_0, \infty)$, then every solution $(\xi, \nu)$ of the variational DAE
system with differentiable algebraic component $\nu$ satisfies the same exponential decay bound. -/
theorem variationalDAE_exp_stable_of_auxiliaryODE_exp_stable
    [Fintype n] [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {p : ℝ≥0∞} {t₀ c α : ℝ}
    (hEF : ∀ t ≥ t₀, IsUnit (F t).det ∧ HasDerivAt E (dE t) t)
    (hdF : ∀ t ≥ t₀, HasDerivAt F (dF t) t)
    (haux : ∃ γ ≥ 0, ∀ ξ_γ ν_γ,
      IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ_γ ν_γ → ∀ t ≥ t₀,
        ‖WithLp.toLp p (Sum.elim (ξ_γ t) (ν_γ t))‖ ≤
          c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (ξ_γ t₀) (ν_γ t₀))‖)
    {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hsol : IsVariationalDAESolution A B E F t₀ ξ ν)
    (hν_diff : ∀ t ≥ t₀, DifferentiableAt ℝ ν t) :
    ∀ t ≥ t₀,
      ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
        c * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖ := by
  obtain ⟨γ, _, hγ⟩ := haux
  have hEF' : ∀ t ≥ t₀, IsUnit (F t).det ∧ HasDerivAt E (dE t) t ∧ HasDerivAt F (dF t) t :=
    fun t ht ↦ ⟨(hEF t ht).1, (hEF t ht).2, hdF t ht⟩
  exact hγ ξ ν (isAuxiliaryODESolution_of_isVariationalDAESolution hEF' hsol hν_diff γ)

end AuxiliaryODE

/-! ### 4. Illustrative example: parameter sensitivity of the auxiliary ODE -/

/-- The scalar time-varying contracting DAE system
$\dot{w} = -2 e^t z$, $0 = e^{-t} w - z$ used to illustrate the sensitivity of the auxiliary ODE
system to the parameter $\gamma$. -/
noncomputable def exam3DAE : TimeVaryingDAE (Fin 1) (Fin 1) where
  f t _ z := fun _ ↦ -2 * Real.exp t * z 0
  g t w z := fun _ ↦ Real.exp (-t) * w 0 - z 0

/-- Definitional unfolding of `exam3DAE`. -/
theorem exam3DAE_def :
    exam3DAE =
      { f := fun t _ z _ ↦ -2 * Real.exp t * z 0
        g := fun t w z _ ↦ Real.exp (-t) * w 0 - z 0 } := by rfl

@[simp, grind =]
theorem exam3DAE_f (t : ℝ) (w z : Fin 1 → ℝ) (i : Fin 1) :
    exam3DAE.f t w z i = -2 * Real.exp t * z 0 := by rfl

@[simp, grind =]
theorem exam3DAE_g (t : ℝ) (w z : Fin 1 → ℝ) (i : Fin 1) :
    exam3DAE.g t w z i = Real.exp (-t) * w 0 - z 0 := by rfl

/-- For every initial state $w_0 \in \mathbb{R}$, the pair $w(t) = w_0 e^{-2t}$,
$z(t) = w_0 e^{-3t}$ is a solution of `exam3DAE` on $[0, \infty)$. -/
theorem isSolution_exam3DAE (w₀ : ℝ) :
    exam3DAE.IsSolution 0
      (fun t _ ↦ w₀ * Real.exp (-2 * t))
      (fun t _ ↦ w₀ * Real.exp (-3 * t)) := by
  rw [TimeVaryingDAE.isSolution_iff]
  intro t _
  refine ⟨hasDerivAt_pi.mpr fun _ ↦ ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ w₀ * Real.exp (-2 * s))
        (w₀ * (Real.exp (-2 * t) * (-2))) t := by
      simpa using (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).const_mul w₀
    refine hd.congr_deriv ?_
    simp only [exam3DAE_f]
    calc w₀ * (Real.exp (-2 * t) * -2)
      _ = -2 * w₀ * Real.exp (t + -3 * t) := by ring_nf
      _ = -2 * Real.exp t * (w₀ * Real.exp (-3 * t)) := by rw [Real.exp_add]; ring
  · ext i
    simp only [exam3DAE_g, Pi.zero_apply]
    calc Real.exp (-t) * (w₀ * Real.exp (-2 * t)) - w₀ * Real.exp (-3 * t)
      _ = w₀ * (Real.exp (-t) * Real.exp (-2 * t)) - w₀ * Real.exp (-3 * t) := by ring
      _ = w₀ * Real.exp (-t + -2 * t) - w₀ * Real.exp (-3 * t) := by rw [← Real.exp_add]
      _ = w₀ * Real.exp (-3 * t) - w₀ * Real.exp (-3 * t) := by ring_nf
      _ = 0 := sub_self _

/-- At $\gamma = 1$, the auxiliary ODE $\dot{w} = -2 e^t z$, $\dot{z} = -3 z$
of `exam3DAE` is solved by $w(t) = z_0 e^{-2t} + w_0 - z_0$, $z(t) = z_0 e^{-3t}$ with initial
value $(w(0), z(0)) = (w_0, z_0)$. -/
theorem exam3_auxODE_gamma_one_solution (w₀ z₀ t : ℝ) :
    HasDerivAt (fun s ↦ z₀ * Real.exp (-2 * s) + w₀ - z₀)
      (-2 * Real.exp t * (z₀ * Real.exp (-3 * t))) t ∧
    HasDerivAt (fun s ↦ z₀ * Real.exp (-3 * s))
      (-3 * (z₀ * Real.exp (-3 * t))) t ∧
    z₀ * Real.exp (-2 * (0 : ℝ)) + w₀ - z₀ = w₀ ∧
    z₀ * Real.exp (-3 * (0 : ℝ)) = z₀ := by
  refine ⟨?_, ?_, by simp, by simp⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ z₀ * Real.exp (-2 * s) + w₀ - z₀)
        (z₀ * (Real.exp (-2 * t) * (-2))) t := by
      simpa using
        (((((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).const_mul z₀).add_const w₀).sub_const z₀
    refine hd.congr_deriv ?_
    calc z₀ * (Real.exp (-2 * t) * -2)
      _ = -2 * z₀ * Real.exp (t + -3 * t) := by ring_nf
      _ = -2 * Real.exp t * (z₀ * Real.exp (-3 * t)) := by rw [Real.exp_add]; ring
  · have hd : HasDerivAt (fun s : ℝ ↦ z₀ * Real.exp (-3 * s))
        (z₀ * (Real.exp (-3 * t) * (-3))) t := by
      simpa using (((hasDerivAt_id t).const_mul (-3 : ℝ)).exp).const_mul z₀
    exact hd.congr_deriv (by ring)

/-- As $t \to \infty$, the state trajectory $w(t) = z_0 e^{-2t} + w_0 - z_0$ of the $\gamma = 1$
auxiliary ODE converges to $w_0 - z_0$. -/
theorem exam3_auxODE_gamma_one_tendsto (w₀ z₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ z₀ * Real.exp (-2 * t) + w₀ - z₀) atTop (𝓝 (w₀ - z₀)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)
  have hmul : Tendsto (fun t : ℝ ↦ z₀ * Real.exp (-2 * t) + w₀ - z₀) atTop
      (𝓝 (z₀ * 0 + w₀ - z₀)) :=
    ((hexp.const_mul z₀).add_const w₀).sub_const z₀
  simpa using hmul

/-- When $w_0 \ne z_0$, the state trajectory $w(t) = z_0 e^{-2t} + w_0 - z_0$ of the $\gamma = 1$
auxiliary ODE does **not** converge to $0$ as $t \to \infty$. -/
theorem exam3_auxODE_gamma_one_not_tendsto_zero {w₀ z₀ : ℝ} (hne : w₀ ≠ z₀) :
    ¬ Tendsto (fun t : ℝ ↦ z₀ * Real.exp (-2 * t) + w₀ - z₀) atTop (𝓝 0) := by
  intro h0
  have heq := tendsto_nhds_unique (exam3_auxODE_gamma_one_tendsto w₀ z₀) h0
  exact hne (sub_eq_zero.mp heq)

/-- At $\gamma = 4$, the auxiliary ODE $\dot{w} = -2 e^t z$, $\dot{z} = 3 e^{-t} w - 6 z$ of
`exam3DAE` is solved by
$w(t) = (3 w_0 - 2 z_0) e^{-2t} - 2 (w_0 - z_0) e^{-3t}$,
$z(t) = (3 w_0 - 2 z_0) e^{-3t} - 3 (w_0 - z_0) e^{-4t}$
with initial value $(w(0), z(0)) = (w_0, z_0)$. -/
theorem exam3_auxODE_gamma_four_solution (w₀ z₀ t : ℝ) :
    let w := fun s : ℝ ↦ (3 * w₀ - 2 * z₀) * Real.exp (-2 * s) - 2 * (w₀ - z₀) * Real.exp (-3 * s)
    let z := fun s : ℝ ↦ (3 * w₀ - 2 * z₀) * Real.exp (-3 * s) - 3 * (w₀ - z₀) * Real.exp (-4 * s)
    HasDerivAt w (-2 * Real.exp t * z t) t ∧
    HasDerivAt z (3 * Real.exp (-t) * w t - 6 * z t) t ∧
    w 0 = w₀ ∧ z 0 = z₀ := by
  dsimp only
  refine ⟨?_, ?_, by simp; ring, by simp; ring⟩
  · have hd₁ : HasDerivAt (fun s : ℝ ↦ (3 * w₀ - 2 * z₀) * Real.exp (-2 * s))
        ((3 * w₀ - 2 * z₀) * (Real.exp (-2 * t) * (-2))) t := by
      simpa using (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).const_mul (3 * w₀ - 2 * z₀)
    have hd₂ : HasDerivAt (fun s : ℝ ↦ 2 * (w₀ - z₀) * Real.exp (-3 * s))
        (2 * (w₀ - z₀) * (Real.exp (-3 * t) * (-3))) t := by
      simpa using (((hasDerivAt_id t).const_mul (-3 : ℝ)).exp).const_mul (2 * (w₀ - z₀))
    refine (hd₁.sub hd₂).congr_deriv ?_
    have he2 : Real.exp (-2 * t) = Real.exp t * Real.exp (-3 * t) := by
      rw [← Real.exp_add]; ring_nf
    have he3 : Real.exp (-3 * t) = Real.exp t * Real.exp (-4 * t) := by
      rw [← Real.exp_add]; ring_nf
    calc (3 * w₀ - 2 * z₀) * (Real.exp (-2 * t) * -2) -
          2 * (w₀ - z₀) * (Real.exp (-3 * t) * -3)
      _ = -2 * (3 * w₀ - 2 * z₀) * (Real.exp t * Real.exp (-3 * t)) +
          6 * (w₀ - z₀) * (Real.exp t * Real.exp (-4 * t)) := by
          rw [← he3, ← he2]; ring
      _ = -2 * Real.exp t *
          ((3 * w₀ - 2 * z₀) * Real.exp (-3 * t) - 3 * (w₀ - z₀) * Real.exp (-4 * t)) := by ring
  · have hd₁ : HasDerivAt (fun s : ℝ ↦ (3 * w₀ - 2 * z₀) * Real.exp (-3 * s))
        ((3 * w₀ - 2 * z₀) * (Real.exp (-3 * t) * (-3))) t := by
      simpa using (((hasDerivAt_id t).const_mul (-3 : ℝ)).exp).const_mul (3 * w₀ - 2 * z₀)
    have hd₂ : HasDerivAt (fun s : ℝ ↦ 3 * (w₀ - z₀) * Real.exp (-4 * s))
        (3 * (w₀ - z₀) * (Real.exp (-4 * t) * (-4))) t := by
      simpa using (((hasDerivAt_id t).const_mul (-4 : ℝ)).exp).const_mul (3 * (w₀ - z₀))
    refine (hd₁.sub hd₂).congr_deriv ?_
    have he1 : Real.exp (-t) * Real.exp (-2 * t) = Real.exp (-3 * t) := by
      rw [← Real.exp_add]; ring_nf
    have he2 : Real.exp (-t) * Real.exp (-3 * t) = Real.exp (-4 * t) := by
      rw [← Real.exp_add]; ring_nf
    calc (3 * w₀ - 2 * z₀) * (Real.exp (-3 * t) * -3) -
          3 * (w₀ - z₀) * (Real.exp (-4 * t) * -4)
      _ = 3 * (3 * w₀ - 2 * z₀) * (Real.exp (-t) * Real.exp (-2 * t)) -
          6 * (w₀ - z₀) * (Real.exp (-t) * Real.exp (-3 * t)) -
          6 * ((3 * w₀ - 2 * z₀) * Real.exp (-3 * t) - 3 * (w₀ - z₀) * Real.exp (-4 * t)) := by
          rw [he1, he2]; ring
      _ = 3 * Real.exp (-t) *
          ((3 * w₀ - 2 * z₀) * Real.exp (-2 * t) - 2 * (w₀ - z₀) * Real.exp (-3 * t)) -
          6 * ((3 * w₀ - 2 * z₀) * Real.exp (-3 * t) - 3 * (w₀ - z₀) * Real.exp (-4 * t)) := by
          ring

/-- At $\gamma = 4$, every trajectory $(w(t), z(t))$ of the auxiliary ODE of `exam3DAE` decays
exponentially to zero at rate $2$:
$|w(t)| + |z(t)| \le 10 (|w_0| + |z_0|) e^{-2t}$ for all $t \ge 0$. -/
theorem exam3_auxODE_gamma_four_exp_decay (w₀ z₀ : ℝ) :
    ∀ t ≥ 0,
      |(3 * w₀ - 2 * z₀) * Real.exp (-2 * t) - 2 * (w₀ - z₀) * Real.exp (-3 * t)| +
        |(3 * w₀ - 2 * z₀) * Real.exp (-3 * t) - 3 * (w₀ - z₀) * Real.exp (-4 * t)| ≤
        10 * (|w₀| + |z₀|) * Real.exp (-2 * t) := by
  intro t ht
  have he4_pos : 0 < Real.exp (-4 * t) := Real.exp_pos _
  have he3_pos : 0 < Real.exp (-3 * t) := Real.exp_pos _
  have he43 : Real.exp (-4 * t) ≤ Real.exp (-3 * t) :=
    Real.exp_le_exp.mpr (by linarith)
  have he32 : Real.exp (-3 * t) ≤ Real.exp (-2 * t) :=
    Real.exp_le_exp.mpr (by linarith)
  have hw_eq : (3 * w₀ - 2 * z₀) * Real.exp (-2 * t) - 2 * (w₀ - z₀) * Real.exp (-3 * t) =
      (3 * Real.exp (-2 * t) - 2 * Real.exp (-3 * t)) * w₀ +
        (-2 * Real.exp (-2 * t) + 2 * Real.exp (-3 * t)) * z₀ := by ring
  have hz_eq : (3 * w₀ - 2 * z₀) * Real.exp (-3 * t) - 3 * (w₀ - z₀) * Real.exp (-4 * t) =
      (3 * Real.exp (-3 * t) - 3 * Real.exp (-4 * t)) * w₀ +
        (-2 * Real.exp (-3 * t) + 3 * Real.exp (-4 * t)) * z₀ := by ring
  have hw_bound :
      |(3 * w₀ - 2 * z₀) * Real.exp (-2 * t) - 2 * (w₀ - z₀) * Real.exp (-3 * t)| ≤
        (3 * |w₀| + 2 * |z₀|) * Real.exp (-2 * t) := by
    rw [hw_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |3 * Real.exp (-2 * t) - 2 * Real.exp (-3 * t)| ≤ 3 * Real.exp (-2 * t) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |-2 * Real.exp (-2 * t) + 2 * Real.exp (-3 * t)| ≤ 2 * Real.exp (-2 * t) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg w₀, abs_nonneg z₀]
  have hz_bound :
      |(3 * w₀ - 2 * z₀) * Real.exp (-3 * t) - 3 * (w₀ - z₀) * Real.exp (-4 * t)| ≤
        (3 * |w₀| + 3 * |z₀|) * Real.exp (-2 * t) := by
    rw [hz_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |3 * Real.exp (-3 * t) - 3 * Real.exp (-4 * t)| ≤ 3 * Real.exp (-2 * t) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |-2 * Real.exp (-3 * t) + 3 * Real.exp (-4 * t)| ≤ 3 * Real.exp (-2 * t) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg w₀, abs_nonneg z₀]
  nlinarith [abs_nonneg w₀, abs_nonneg z₀, Real.exp_pos (-2 * t)]

/-! ### 5. Weighted auxiliary Jacobian $J_M(t)$ and Coppel inequality decay -/

section WeightedAuxiliaryJacobian
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The **weighted auxiliary Jacobian matrix**
$J_M(t) = \dot{M}(t) M(t)^{-1} + M(t) A_{\mathrm{aux}}(t) M(t)^{-1}$ governing the coordinate-
transformed auxiliary ODE system $\dot{\eta}(t) = J_M(t)\eta(t)$ where
$\eta(t) = M(t)\begin{bmatrix} \xi_\gamma(t) \\ \nu_\gamma(t) \end{bmatrix}$. -/
noncomputable def weightedAuxiliaryJacobian
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ)
    (γ : ℝ) (M dM : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ) (t : ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  dM t * (M t)⁻¹ + M t * auxiliaryODEMatrix A B E F dE dF γ t * (M t)⁻¹

/-- Definitional unfolding of `weightedAuxiliaryJacobian`. -/
theorem weightedAuxiliaryJacobian_def
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ)
    (γ : ℝ) (M dM : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    weightedAuxiliaryJacobian A B E F dE dF γ M dM = fun t ↦
      dM t * (M t)⁻¹ + M t * auxiliaryODEMatrix A B E F dE dF γ t * (M t)⁻¹ := by rfl

@[simp, grind =]
theorem weightedAuxiliaryJacobian_apply
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ)
    (γ : ℝ) (M dM : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ) (t : ℝ) :
    weightedAuxiliaryJacobian A B E F dE dF γ M dM t =
      dM t * (M t)⁻¹ + M t * auxiliaryODEMatrix A B E F dE dF γ t * (M t)⁻¹ := by rfl

/-- Under a differentiable invertible coordinate transformation
$\eta(t) = M(t)\begin{bmatrix} \xi_\gamma(t) \\ \nu_\gamma(t) \end{bmatrix}$
on $[t_0, \infty)$, any solution $(\xi_\gamma, \nu_\gamma)$ of the auxiliary ODE system satisfies
the transformed linear ODE $\dot{\eta}(t) = J_M(t)\eta(t)$ for all $t \ge t_0$. -/
theorem hasDerivAt_transformed_of_isAuxiliaryODESolution
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {γ t₀ : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    {M dM : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hsol : IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ ν)
    (hM_unit : ∀ t ≥ t₀, IsUnit (M t).det)
    (hM_deriv : ∀ t ≥ t₀, HasDerivAt M (dM t) t) :
    ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ M s *ᵥ Sum.elim (ξ s) (ν s))
        (weightedAuxiliaryJacobian A B E F dE dF γ M dM t *ᵥ
          (M t *ᵥ Sum.elim (ξ t) (ν t))) t := by
  intro t ht
  have hx := hasDerivAt_sumElim_of_isAuxiliaryODESolution hsol t ht
  refine (hasDerivAt_mulVec (hM_deriv t ht) hx).congr_deriv ?_
  symm
  rw [weightedAuxiliaryJacobian_apply, mulVec_mulVec, add_mul,
    Matrix.mul_assoc (dM t), Matrix.mul_assoc (M t * auxiliaryODEMatrix A B E F dE dF γ t),
    nonsing_inv_mul _ (hM_unit t ht), Matrix.mul_one, Matrix.mul_one,
    add_mulVec, mulVec_mulVec]

/-- **Coppel inequality exponential decay for the auxiliary ODE system**: if $(\xi_\gamma,
\nu_\gamma)$ solves the auxiliary ODE on $[t_0, \infty)$,
$M(t)$ is differentiable and nonsingular on $[t_0, \infty)$ with continuous weighted auxiliary
Jacobian $J_M(t)$, $\mu_q(J_M(t)) \le -\beta$ for all $t \ge t_0$, and
$\|M(t)^{-1}\|_q \|M(t_0)\|_q \le C_M$ for all $t \ge t_0$, then both the transformed trajectory
$\eta(t) = M(t)\begin{bmatrix} \xi_\gamma(t) \\ \nu_\gamma(t) \end{bmatrix}$ and the auxiliary ODE
trajectory $\begin{bmatrix} \xi_\gamma(t) \\ \nu_\gamma(t) \end{bmatrix}$ decay exponentially at
rate $\beta$ on $[t_0, \infty)$. -/
theorem auxiliaryODE_exp_decay_of_lpLogNorm_le
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {γ t₀ β C_M : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    {M dM : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hsol : IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ ν)
    (hM_unit : ∀ t ≥ t₀, IsUnit (M t).det)
    (hM_deriv : ∀ t ≥ t₀, HasDerivAt M (dM t) t)
    (hJ_cont : ContinuousOn (weightedAuxiliaryJacobian A B E F dE dF γ M dM) (Ici t₀))
    (hJ_log : ∀ t ≥ t₀,
      Matrix.lpLogNorm q (weightedAuxiliaryJacobian A B E F dE dF γ M dM t) ≤ -β)
    (hM_cond : ∀ t ≥ t₀,
      ‖Matrix.toLpCLM q (M t)⁻¹‖ * ‖Matrix.toLpCLM q (M t₀)‖ ≤ C_M) :
    ∀ t ≥ t₀,
      ‖WithLp.toLp q (M t *ᵥ Sum.elim (ξ t) (ν t))‖ ≤
        Real.exp (-β * (t - t₀)) * ‖WithLp.toLp q (M t₀ *ᵥ Sum.elim (ξ t₀) (ν t₀))‖ ∧
      ‖WithLp.toLp q (Sum.elim (ξ t) (ν t))‖ ≤
        C_M * Real.exp (-β * (t - t₀)) * ‖WithLp.toLp q (Sum.elim (ξ t₀) (ν t₀))‖ := by
  intro t ht
  let J := weightedAuxiliaryJacobian A B E F dE dF γ M dM
  let A_clm : ℝ → WithLp q (n ⊕ m → ℝ) →L[ℝ] WithLp q (n ⊕ m → ℝ) :=
    fun s ↦ Matrix.toLpCLM q (J s)
  let z : ℝ → WithLp q (n ⊕ m → ℝ) :=
    fun s ↦ WithLp.toLp q (M s *ᵥ Sum.elim (ξ s) (ν s))
  let e := (PiLp.continuousLinearEquiv q ℝ (fun _ : n ⊕ m ↦ ℝ)).symm
  have hz_deriv_all : ∀ s ≥ t₀, HasDerivAt z (A_clm s (z s)) s := fun s hs ↦ by
    have hη := hasDerivAt_transformed_of_isAuxiliaryODESolution hsol hM_unit hM_deriv s hs
    exact (e.hasFDerivAt.comp_hasDerivAt s hη).congr_deriv
      (Matrix.toLpCLM_apply q (J s) (z s)).symm
  have hA_cont : ContinuousOn A_clm (Icc t₀ t) :=
    (Matrix.continuous_toLpCLM q).comp_continuousOn (hJ_cont.mono Icc_subset_Ici_self)
  have hA_meas : AEStronglyMeasurable A_clm (volume.restrict (Icc t₀ t)) :=
    hA_cont.aestronglyMeasurable measurableSet_Icc
  have hA_norm : IntegrableOn (fun s ↦ ‖A_clm s‖) (Icc t₀ t) :=
    (continuous_norm.comp_continuousOn hA_cont).integrableOn_compact isCompact_Icc
  have hz_cont : ContinuousOn z (Icc t₀ t) := fun s hs ↦
    (hz_deriv_all s hs.1).continuousAt.continuousWithinAt
  have hz'_cont : ContinuousOn (fun s ↦ A_clm s (z s)) (Icc t₀ t) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (hA_cont.prodMk hz_cont)
  have hz_ac : AbsolutelyContinuousOnInterval z t₀ t := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (by simpa only [uIcc_of_le ht] using hz_cont) countable_empty
      (fun s hs ↦ hz_deriv_all s ((min_eq_left ht ▸ hs.1.1).le))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (hz'_cont.integrableOn_compact isCompact_Icc))
  have hz_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ t), HasDerivAt z (A_clm s (z s)) s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hz_deriv_all s hs.1
  have hcoppel := ODE.norm_le_mul_exp_integral_logNorm ht hA_meas hA_norm hz_ac hz_ae t
    (right_mem_Icc.mpr ht)
  have hint_le : (∫ s in t₀..t, (A_clm s).logNorm) ≤ -β * (t - t₀) := by
    have hlog_int : IntervalIntegrable (fun s ↦ (A_clm s).logNorm) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (ODE.integrableOn_logNorm hA_meas hA_norm)
    have hmono := intervalIntegral.integral_mono_on ht hlog_int intervalIntegrable_const
      (fun s hs ↦ by
        rw [← Matrix.lpLogNorm_def q (J s)]
        exact hJ_log s hs.1)
    simpa [mul_comm] using hmono
  have hdini2 : ‖z t‖ ≤ Real.exp (-β * (t - t₀)) * ‖z t₀‖ := by
    calc ‖z t‖ ≤ ‖z t₀‖ * Real.exp (∫ s in t₀..t, (A_clm s).logNorm) := hcoppel
      _ ≤ ‖z t₀‖ * Real.exp (-β * (t - t₀)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (norm_nonneg _)
      _ = Real.exp (-β * (t - t₀)) * ‖z t₀‖ := mul_comm _ _
  refine ⟨hdini2, ?_⟩
  let x : ℝ → WithLp q (n ⊕ m → ℝ) := fun s ↦ WithLp.toLp q (Sum.elim (ξ s) (ν s))
  have hzx : ∀ s, z s = Matrix.toLpCLM q (M s) (x s) := fun s ↦
    (Matrix.toLpCLM_apply q (M s) (x s)).symm
  have hxt : x t = Matrix.toLpCLM q (M t)⁻¹ (z t) := by
    rw [hzx t]
    change x t = (Matrix.toLpCLM q (M t)⁻¹ ∘L Matrix.toLpCLM q (M t)) (x t)
    rw [← Matrix.toLpCLM_mul, nonsing_inv_mul _ (hM_unit t ht), Matrix.toLpCLM_one,
      one_apply_eq_self]
  have hzt₀ : ‖z t₀‖ ≤ ‖Matrix.toLpCLM q (M t₀)‖ * ‖x t₀‖ := by
    rw [hzx t₀]
    exact (Matrix.toLpCLM q (M t₀)).le_opNorm (x t₀)
  calc ‖x t‖ = ‖Matrix.toLpCLM q (M t)⁻¹ (z t)‖ := by rw [hxt]
    _ ≤ ‖Matrix.toLpCLM q (M t)⁻¹‖ * ‖z t‖ := (Matrix.toLpCLM q (M t)⁻¹).le_opNorm (z t)
    _ ≤ ‖Matrix.toLpCLM q (M t)⁻¹‖ * (Real.exp (-β * (t - t₀)) * ‖z t₀‖) :=
        mul_le_mul_of_nonneg_left hdini2 (norm_nonneg _)
    _ ≤ ‖Matrix.toLpCLM q (M t)⁻¹‖ *
          (Real.exp (-β * (t - t₀)) * (‖Matrix.toLpCLM q (M t₀)‖ * ‖x t₀‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hzt₀ (Real.exp_nonneg _)) (norm_nonneg _)
    _ = (‖Matrix.toLpCLM q (M t)⁻¹‖ * ‖Matrix.toLpCLM q (M t₀)‖) *
          (Real.exp (-β * (t - t₀)) * ‖x t₀‖) := by ring
    _ ≤ C_M * (Real.exp (-β * (t - t₀)) * ‖x t₀‖) :=
        mul_le_mul_of_nonneg_right (hM_cond t ht)
          (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    _ = C_M * Real.exp (-β * (t - t₀)) * ‖x t₀‖ := by ring

end WeightedAuxiliaryJacobian

end Papers.arxiv_2312_06180
