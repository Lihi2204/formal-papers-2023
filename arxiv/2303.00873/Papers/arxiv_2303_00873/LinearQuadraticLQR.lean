module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Ramadan, Robert R. Bitmead, Ke
   Huang, "State estimation for control: an approach for output-feedback stochastic MPC",
   arXiv:2303.00873 (v1), https://arxiv.org/abs/2303.00873. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00873.LinearQuadratic
public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Unconstrained Finite-Horizon LQR Conditional-Mean Optimality

This module formalizes Corollary 1 in Section 5.1 of Ramadan, Bitmead, and Huang
(`arXiv:2303.00873v1`): when the nominal feedback law is the optimal time-varying linear-quadratic
regulator $u_k = K_k x'_k$ for the unconstrained $N$-horizon quadratic objective with
$Q \succeq 0$, $R \succ 0$, and $Q_N \succeq 0$, the conditional mean $\hat{x}''_0$ globally
minimizes the expected candidacy cost $J_c(x'_0)$.

## Main declarations

- `Papers.«arxiv-2303.00873».lqrOptimalGainTimeVar`: optimal time-varying LQR feedback gain $K_k$.
- `Papers.«arxiv-2303.00873».meanClosedLoopStateTimeVar`,
  `Papers.«arxiv-2303.00873».meanOpenLoopStateTimeVar`,
  `Papers.«arxiv-2303.00873».errClosedLoopStateTimeVar`,
  `Papers.«arxiv-2303.00873».errOpenLoopStateTimeVar`: time-varying linear mean and zero-mean
  error trajectories.
- `Papers.«arxiv-2303.00873».meanTrajCost_conditionalMean_le`: deterministic mean-trajectory cost
  optimality at $x'_0 = \hat{x}''_0$.
- `Papers.«arxiv-2303.00873».candidacyCost_conditionalMean_le_timeVar`: stochastic expected
  candidacy cost optimality at $x'_0 = \hat{x}''_0$.
- `Papers.«arxiv-2303.00873».eq_conditionalMean_of_isMin_timeVar`: uniqueness of the conditional
  mean as minimizer under non-degeneracy of $\{K_k F^k\}_{k < N}$.

## Source correspondence

- `SE4MPC.tex`, Corollary 1
  (`\label{Section:LinearPolyhedron}`, lines 455–457): `lqrOptimalGainTimeVar`,
  `meanTrajCost_conditionalMean_le`, `candidacyCost_conditionalMean_le_timeVar`,
  `eq_conditionalMean_of_isMin_timeVar`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2303_00873

section PrivateHelpers

private lemma symm_quad_add' {n : Type*} [Fintype n] {S : Matrix n n ℝ} (hS : S.IsSymm)
    (a b : n → ℝ) :
    (a + b) ⬝ᵥ (S *ᵥ (a + b)) =
      a ⬝ᵥ (S *ᵥ a) + b ⬝ᵥ (S *ᵥ b) + 2 * (a ⬝ᵥ (S *ᵥ b)) :=
  hS.add_dotProduct_mulVec_add a b

private lemma integrable_mulVec' {Ω m nx : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Fintype m] [Fintype nx] (M : Matrix m nx ℝ) {v : Ω → nx → ℝ} (hv : Integrable v μ) :
    Integrable (fun ω ↦ M *ᵥ v ω) μ :=
  M.mulVecLin.toContinuousLinearMap.integrable_comp hv

private lemma integral_mulVec' {Ω m nx : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [Fintype m] [Fintype nx] (M : Matrix m nx ℝ) {v : Ω → nx → ℝ} (hv : Integrable v μ) :
    ∫ ω, M *ᵥ v ω ∂μ = M *ᵥ ∫ ω, v ω ∂μ :=
  M.mulVecLin.toContinuousLinearMap.integral_comp_comm hv

private noncomputable def dotProductCLM' {nx : Type*} [Fintype nx] (c : nx → ℝ) :
    (nx → ℝ) →L[ℝ] ℝ :=
  ∑ i : nx, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : nx ↦ ℝ) i

private lemma dotProductCLM'_apply {nx : Type*} [Fintype nx] (c x : nx → ℝ) :
    dotProductCLM' c x = c ⬝ᵥ x := by
  simp [dotProductCLM', dotProduct]

private lemma integrable_dotProduct_const' {Ω nx : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Fintype nx] (c : nx → ℝ) {v : Ω → nx → ℝ} (hv : Integrable v μ) :
    Integrable (fun ω ↦ c ⬝ᵥ v ω) μ := by
  simpa [dotProductCLM'_apply] using (dotProductCLM' c).integrable_comp hv

private lemma integral_dotProduct_const' {Ω nx : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Fintype nx] (c : nx → ℝ) {v : Ω → nx → ℝ} (hv : Integrable v μ) :
    ∫ ω, c ⬝ᵥ v ω ∂μ = c ⬝ᵥ ∫ ω, v ω ∂μ := by
  simpa [dotProductCLM'_apply] using (dotProductCLM' c).integral_comp_comm hv

private lemma integral_symm_quad_add' {Ω n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype n] {S : Matrix n n ℝ} (hS : S.IsSymm)
    (m : n → ℝ) {e : Ω → n → ℝ} (he_int : Integrable e μ) (he_mean : ∫ ω, e ω ∂μ = 0)
    (he_quad : Integrable (fun ω ↦ e ω ⬝ᵥ (S *ᵥ e ω)) μ) :
    ∫ ω, (m + e ω) ⬝ᵥ (S *ᵥ (m + e ω)) ∂μ =
      m ⬝ᵥ (S *ᵥ m) + ∫ ω, e ω ⬝ᵥ (S *ᵥ e ω) ∂μ := by
  have hcross_int : Integrable (fun ω ↦ 2 * ((S *ᵥ m) ⬝ᵥ e ω)) μ :=
    (integrable_dotProduct_const' (S *ᵥ m) he_int).const_mul 2
  have hrest_int : Integrable (fun ω ↦ e ω ⬝ᵥ (S *ᵥ e ω) + 2 * ((S *ᵥ m) ⬝ᵥ e ω)) μ :=
    he_quad.add hcross_int
  have hrew : (fun ω ↦ (m + e ω) ⬝ᵥ (S *ᵥ (m + e ω))) =
      fun ω ↦ m ⬝ᵥ (S *ᵥ m) + (e ω ⬝ᵥ (S *ᵥ e ω) + 2 * ((S *ᵥ m) ⬝ᵥ e ω)) := by
    funext ω
    rw [symm_quad_add' hS, hS.dotProduct_mulVec_comm (x := m) (y := e ω),
      dotProduct_comm (e ω) (S *ᵥ m)]
    ring
  rw [hrew, integral_add (integrable_const _) hrest_int,
    integral_add he_quad hcross_int, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_dotProduct_const' (S *ᵥ m) he_int, he_mean,
    dotProduct_zero, mul_zero, add_zero]

end PrivateHelpers

section UnconstrainedLQRCorollary

variable {nx nu : Type*} [Fintype nx] [Fintype nu]

/-- Optimal time-varying linear-quadratic feedback gain $K_k = -(R + G^T P_{N-1-k} G)^{-1}
G^T P_{N-1-k} F$ at step $k < N$ for dynamics $x_{k+1} = F x_k + G u_k$ with $u_k = K_k x_k$. -/
noncomputable def lqrOptimalGainTimeVar [DecidableEq nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ) (N k : ℕ) :
    Matrix nu nx ℝ :=
  -Matrix.lqrGain F G R (Matrix.riccatiIter F G Q R QN (N - 1 - k))

/-- Definitional formula for `lqrOptimalGainTimeVar`. -/
theorem lqrOptimalGainTimeVar_def [DecidableEq nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ) (N k : ℕ) :
    lqrOptimalGainTimeVar F G Q R QN N k =
      -Matrix.lqrGain F G R (Matrix.riccatiIter F G Q R QN (N - 1 - k)) := by
  simp [lqrOptimalGainTimeVar]

/-- Entrywise evaluation of `lqrOptimalGainTimeVar`. -/
@[simp, grind =]
lemma lqrOptimalGainTimeVar_apply [DecidableEq nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (QN : Matrix nx nx ℝ) (N k : ℕ)
    (i : nu) (j : nx) :
    lqrOptimalGainTimeVar F G Q R QN N k i j =
      (-Matrix.lqrGain F G R (Matrix.riccatiIter F G Q R QN (N - 1 - k))) i j := by
  simp [lqrOptimalGainTimeVar]

/-- Mean closed-loop state trajectory $\hat{x}'_k$ under a time-varying feedback gain sequence
$K_k$. -/
def meanClosedLoopStateTimeVar (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (x₀' : nx → ℝ) : ℕ → nx → ℝ
  | 0 => x₀'
  | k + 1 => (F + G * K k) *ᵥ meanClosedLoopStateTimeVar F G K x₀' k

/-- Initial condition for `meanClosedLoopStateTimeVar`. -/
@[simp, grind =]
lemma meanClosedLoopStateTimeVar_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (x₀' : nx → ℝ) :
    meanClosedLoopStateTimeVar F G K x₀' 0 = x₀' := by
  simp [meanClosedLoopStateTimeVar]

/-- One-step recursion for `meanClosedLoopStateTimeVar`. -/
@[simp, grind =]
lemma meanClosedLoopStateTimeVar_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (x₀' : nx → ℝ) (k : ℕ) :
    meanClosedLoopStateTimeVar F G K x₀' (k + 1) =
      (F + G * K k) *ᵥ meanClosedLoopStateTimeVar F G K x₀' k := by
  simp [meanClosedLoopStateTimeVar]

/-- Mean open-loop-controlled state trajectory $\hat{x}''_k$ starting from $\hat{x}''_0$ under
time-varying feedback gain sequence $K_k$. -/
def meanOpenLoopStateTimeVar (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (xHat₀ x₀' : nx → ℝ) : ℕ → nx → ℝ
  | 0 => xHat₀
  | k + 1 =>
      F *ᵥ meanOpenLoopStateTimeVar F G K xHat₀ x₀' k +
        G *ᵥ (K k *ᵥ meanClosedLoopStateTimeVar F G K x₀' k)

/-- Initial condition for `meanOpenLoopStateTimeVar`. -/
@[simp, grind =]
lemma meanOpenLoopStateTimeVar_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (xHat₀ x₀' : nx → ℝ) :
    meanOpenLoopStateTimeVar F G K xHat₀ x₀' 0 = xHat₀ := by
  simp [meanOpenLoopStateTimeVar]

/-- One-step recursion for `meanOpenLoopStateTimeVar`. -/
@[simp, grind =]
lemma meanOpenLoopStateTimeVar_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (xHat₀ x₀' : nx → ℝ) (k : ℕ) :
    meanOpenLoopStateTimeVar F G K xHat₀ x₀' (k + 1) =
      F *ᵥ meanOpenLoopStateTimeVar F G K xHat₀ x₀' k +
        G *ᵥ (K k *ᵥ meanClosedLoopStateTimeVar F G K x₀' k) := by
  simp [meanOpenLoopStateTimeVar]

/-- Time-varying closed-loop trajectory error $\tilde{x}'_k = x'_k - \hat{x}'_k$. -/
def errClosedLoopStateTimeVar (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : ℕ → nx → ℝ) (k : ℕ) : nx → ℝ :=
  causalClosedLoopState (linearDynamics F G) (fun t x ↦ K t *ᵥ x) x₀' w' k -
    meanClosedLoopStateTimeVar F G K x₀' k

/-- Time-varying open-loop-controlled trajectory error $\tilde{x}''_k = x''_k - \hat{x}''_k$. -/
def errOpenLoopStateTimeVar (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (xHat₀ x₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) (k : ℕ) : nx → ℝ :=
  openLoopState (linearDynamics F G)
      (fun t ↦ K t *ᵥ causalClosedLoopState (linearDynamics F G) (fun s x ↦ K s *ᵥ x) x₀' w' t)
      x₀'' w'' k -
    meanOpenLoopStateTimeVar F G K xHat₀ x₀' k

private lemma errClosedLoopStateTimeVar_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : ℕ → nx → ℝ) :
    errClosedLoopStateTimeVar F G K x₀' w' 0 = 0 := by
  simp [errClosedLoopStateTimeVar]

private lemma errClosedLoopStateTimeVar_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : ℕ → nx → ℝ) (k : ℕ) :
    errClosedLoopStateTimeVar F G K x₀' w' (k + 1) =
      (F + G * K k) *ᵥ errClosedLoopStateTimeVar F G K x₀' w' k + w' k := by
  simp only [errClosedLoopStateTimeVar, causalClosedLoopState_succ, linearDynamics_def,
    meanClosedLoopStateTimeVar_succ, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  abel

/-- `errClosedLoopStateTimeVar` is independent of $x'_0$. -/
theorem errClosedLoopStateTimeVar_congr_x₀ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (x₀' y₀' : nx → ℝ) (w' : ℕ → nx → ℝ) (k : ℕ) :
    errClosedLoopStateTimeVar F G K x₀' w' k = errClosedLoopStateTimeVar F G K y₀' w' k := by
  induction k with
  | zero => simp [errClosedLoopStateTimeVar_zero]
  | succ k ih => simp [errClosedLoopStateTimeVar_succ, ih]

private lemma errOpenLoopStateTimeVar_zero (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (xHat₀ x₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) :
    errOpenLoopStateTimeVar F G K xHat₀ x₀' x₀'' w' w'' 0 = x₀'' - xHat₀ := by
  simp [errOpenLoopStateTimeVar]

private lemma errOpenLoopStateTimeVar_succ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (xHat₀ x₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) (k : ℕ) :
    errOpenLoopStateTimeVar F G K xHat₀ x₀' x₀'' w' w'' (k + 1) =
      F *ᵥ errOpenLoopStateTimeVar F G K xHat₀ x₀' x₀'' w' w'' k +
        G *ᵥ (K k *ᵥ errClosedLoopStateTimeVar F G K x₀' w' k) + w'' k := by
  simp only [errOpenLoopStateTimeVar, errClosedLoopStateTimeVar, openLoopState_succ,
    linearDynamics_def, meanOpenLoopStateTimeVar_succ, Matrix.mulVec_sub]
  abel

/-- `errOpenLoopStateTimeVar` is independent of $x'_0$. -/
theorem errOpenLoopStateTimeVar_congr_x₀ (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (xHat₀ x₀' y₀' x₀'' : nx → ℝ) (w' w'' : ℕ → nx → ℝ) (k : ℕ) :
    errOpenLoopStateTimeVar F G K xHat₀ x₀' x₀'' w' w'' k =
      errOpenLoopStateTimeVar F G K xHat₀ y₀' x₀'' w' w'' k := by
  induction k with
  | zero => simp [errOpenLoopStateTimeVar_zero]
  | succ k ih =>
    simp [errOpenLoopStateTimeVar_succ, ih, errClosedLoopStateTimeVar_congr_x₀ F G K x₀' y₀']

private lemma integrable_errClosedLoopStateTimeVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (x₀' : nx → ℝ) {w' : Ω → ℕ → nx → ℝ}
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ) (k : ℕ) :
    Integrable (fun ω ↦ errClosedLoopStateTimeVar F G K x₀' (w' ω) k) μ := by
  induction k with
  | zero =>
    simp only [errClosedLoopStateTimeVar_zero]
    exact integrable_const 0
  | succ k ih =>
    simp only [errClosedLoopStateTimeVar_succ]
    exact (integrable_mulVec' _ ih).add (hw'_int k)

private lemma integral_errClosedLoopStateTimeVar_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (x₀' : nx → ℝ) (w' : Ω → ℕ → nx → ℝ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0) (k : ℕ) :
    ∫ ω, errClosedLoopStateTimeVar F G K x₀' (w' ω) k ∂μ = 0 := by
  induction k with
  | zero => simp [errClosedLoopStateTimeVar_zero]
  | succ k ih =>
    have h1 := integrable_errClosedLoopStateTimeVar μ F G K x₀' hw'_int k
    simp only [errClosedLoopStateTimeVar_succ]
    rw [integral_add (integrable_mulVec' _ h1) (hw'_int k),
      integral_mulVec' _ h1, ih, Matrix.mulVec_zero, hw'_mean k, add_zero]

private lemma integrable_errOpenLoopStateTimeVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (xHat₀ x₀' : nx → ℝ)
    {x₀'' : Ω → nx → ℝ} {w' w'' : Ω → ℕ → nx → ℝ}
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw''_int : ∀ t, Integrable (fun ω ↦ w'' ω t) μ) (k : ℕ) :
    Integrable (fun ω ↦ errOpenLoopStateTimeVar F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k) μ := by
  induction k with
  | zero =>
    simp only [errOpenLoopStateTimeVar_zero]
    exact hx₀''_int.sub (integrable_const _)
  | succ k ih =>
    have h1 := integrable_errClosedLoopStateTimeVar μ F G K x₀' hw'_int k
    have hrew :
        (fun ω ↦ errOpenLoopStateTimeVar F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) (k + 1)) =
        fun ω ↦
          (F *ᵥ errOpenLoopStateTimeVar F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k +
            (G * K k) *ᵥ errClosedLoopStateTimeVar F G K x₀' (w' ω) k) + w'' ω k := by
      funext ω
      rw [errOpenLoopStateTimeVar_succ, Matrix.mulVec_mulVec]
    rw [hrew]
    exact ((integrable_mulVec' F ih).add (integrable_mulVec' (G * K k) h1)).add (hw''_int k)

private lemma integral_errOpenLoopStateTimeVar_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (xHat₀ x₀' : nx → ℝ)
    (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw''_int : ∀ t, Integrable (fun ω ↦ w'' ω t) μ)
    (hx₀''_mean : ∫ ω, x₀'' ω ∂μ = xHat₀)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0)
    (hw''_mean : ∀ t, ∫ ω, w'' ω t ∂μ = 0) (k : ℕ) :
    ∫ ω, errOpenLoopStateTimeVar F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k ∂μ = 0 := by
  induction k with
  | zero =>
    simp only [errOpenLoopStateTimeVar_zero]
    rw [integral_sub hx₀''_int (integrable_const _), hx₀''_mean, integral_const,
      probReal_univ, one_smul, sub_self]
  | succ k ih =>
    have hX := integrable_errOpenLoopStateTimeVar μ F G K xHat₀ x₀' hx₀''_int hw'_int hw''_int k
    have hC := integrable_errClosedLoopStateTimeVar μ F G K x₀' hw'_int k
    have hadd_int : Integrable (fun ω ↦
        F *ᵥ errOpenLoopStateTimeVar F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k +
          (G * K k) *ᵥ errClosedLoopStateTimeVar F G K x₀' (w' ω) k) μ :=
      (integrable_mulVec' F hX).add (integrable_mulVec' (G * K k) hC)
    have hrew :
        (fun ω ↦ errOpenLoopStateTimeVar F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) (k + 1)) =
        fun ω ↦
          (F *ᵥ errOpenLoopStateTimeVar F G K xHat₀ x₀' (x₀'' ω) (w' ω) (w'' ω) k +
            (G * K k) *ᵥ errClosedLoopStateTimeVar F G K x₀' (w' ω) k) + w'' ω k := by
      funext ω
      rw [errOpenLoopStateTimeVar_succ, Matrix.mulVec_mulVec]
    rw [hrew, integral_add hadd_int (hw''_int k),
      integral_add (integrable_mulVec' F hX) (integrable_mulVec' (G * K k) hC),
      integral_mulVec' F hX, ih, Matrix.mulVec_zero,
      integral_mulVec' (G * K k) hC,
      integral_errClosedLoopStateTimeVar_eq_zero μ F G K x₀' w' hw'_int hw'_mean k,
      Matrix.mulVec_zero, hw''_mean k, add_zero, add_zero]

/-- `meanOpenLoopStateTimeVar` equals `Matrix.controlTrajectory` driven by
$u_k = K_k \hat{x}'_k$. -/
theorem meanOpenLoopStateTimeVar_eq_controlTrajectory (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    (K : ℕ → Matrix nu nx ℝ) (xHat₀ x₀' : nx → ℝ) :
    meanOpenLoopStateTimeVar F G K xHat₀ x₀' =
      Matrix.controlTrajectory F G xHat₀
        (fun k ↦ K k *ᵥ meanClosedLoopStateTimeVar F G K x₀' k) := by
  funext k
  induction k with
  | zero => simp [meanOpenLoopStateTimeVar]
  | succ k ih => simp [meanOpenLoopStateTimeVar_succ, Matrix.controlTrajectory_succ, ih]

/-- For $k \le N$ and $x'_0 = \hat{x}''_0$, `meanClosedLoopStateTimeVar` under
`lqrOptimalGainTimeVar` coincides with `Matrix.lqrOptimalTrajectory`. -/
theorem meanClosedLoopStateTimeVar_eq_lqrOptimalTrajectory_of_le [DecidableEq nu]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (QN : Matrix nx nx ℝ) (N : ℕ) (xHat₀ : nx → ℝ) {k : ℕ} (hk : k ≤ N) :
    meanClosedLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) xHat₀ k =
      Matrix.lqrOptimalTrajectory F G Q R QN N xHat₀ k := by
  induction k with
  | zero => simp [meanClosedLoopStateTimeVar]
  | succ k ih =>
    have hlt : k < N := Nat.lt_of_succ_le hk
    rw [meanClosedLoopStateTimeVar_succ, ih (Nat.le_of_lt hlt),
      Matrix.lqrOptimalTrajectory_succ]
    simp only [hlt, ↓reduceIte, lqrOptimalGainTimeVar_def, Matrix.add_mulVec, Matrix.mul_neg,
      Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_neg]

/-- **Deterministic mean-trajectory optimality of the conditional mean**: under the
unconstrained finite-horizon optimal time-varying LQR feedback gain `lqrOptimalGainTimeVar`, the
mean trajectory cost is globally minimized at $x'_0 = \hat{x}''_0$. -/
theorem meanTrajCost_conditionalMean_le [DecidableEq nu] (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {QN : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (N : ℕ) (xHat₀ x₀' : nx → ℝ) :
    trajCost N (quadStageCost Q R QN N)
        (meanOpenLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) xHat₀ xHat₀)
        (fun k ↦ lqrOptimalGainTimeVar F G Q R QN N k *ᵥ
          meanClosedLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) xHat₀ k) ≤
      trajCost N (quadStageCost Q R QN N)
        (meanOpenLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) xHat₀ x₀')
        (fun k ↦ lqrOptimalGainTimeVar F G Q R QN N k *ᵥ
          meanClosedLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) x₀' k) := by
  let K := lqrOptimalGainTimeVar F G Q R QN N
  have hcost : ∀ z : nx → ℝ,
      trajCost N (quadStageCost Q R QN N)
          (meanOpenLoopStateTimeVar F G K xHat₀ z)
          (fun k ↦ K k *ᵥ meanClosedLoopStateTimeVar F G K z k) =
        Matrix.lqrFiniteCost F G Q R QN N xHat₀
          (fun k ↦ K k *ᵥ meanClosedLoopStateTimeVar F G K z k) := by
    intro z
    rw [trajCost_quadStageCost, meanOpenLoopStateTimeVar_eq_controlTrajectory,
      Matrix.lqrFiniteCost_def]
  have hopt :
      Matrix.lqrFiniteCost F G Q R QN N xHat₀
          (fun k ↦ K k *ᵥ meanClosedLoopStateTimeVar F G K xHat₀ k) =
        Matrix.lqrFiniteCost F G Q R QN N xHat₀
          (Matrix.lqrOptimalControl F G Q R QN N xHat₀) := by
    rw [Matrix.lqrFiniteCost_eq_optimal_iff F G hQ hR hQN]
    intro k hk
    rw [Matrix.lqrOptimalControl_of_lt F G Q R QN N xHat₀ hk,
      ← meanClosedLoopStateTimeVar_eq_lqrOptimalTrajectory_of_le
        F G Q R QN N xHat₀ (le_of_lt hk)]
    dsimp only [K]
    rw [lqrOptimalGainTimeVar_def, Matrix.neg_mulVec]
  rw [hcost xHat₀, hcost x₀', hopt]
  exact Matrix.lqrFiniteCost_lqrOptimalControl_le F G hQ hR hQN N xHat₀ _

/-- **Stochastic conditional-mean optimality**: when $Q \succeq 0$, $R \succ 0$, $Q_N \succeq 0$
and the nominal policy is the unconstrained finite-horizon optimal time-varying LQR feedback law
$u_k = K_k x'_k$, the conditional mean $\hat{x}''_0$ globally minimizes the expected candidacy cost
$J_c(x'_0)$ over all $x'_0 \in \mathbb{R}^{n_x}$. -/
theorem candidacyCost_conditionalMean_le_timeVar [DecidableEq nu]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {QN : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (N : ℕ)
    (xHat₀ : nx → ℝ) (x₀'' : Ω → nx → ℝ) (w' w'' : Ω → ℕ → nx → ℝ)
    (hx₀''_int : Integrable x₀'' μ)
    (hw'_int : ∀ t, Integrable (fun ω ↦ w' ω t) μ)
    (hw''_int : ∀ t, Integrable (fun ω ↦ w'' ω t) μ)
    (hx₀''_mean : ∫ ω, x₀'' ω ∂μ = xHat₀)
    (hw'_mean : ∀ t, ∫ ω, w' ω t ∂μ = 0)
    (hw''_mean : ∀ t, ∫ ω, w'' ω t ∂μ = 0)
    (hxErr_quad_int : ∀ k ≤ N,
      Integrable (fun ω ↦
        errOpenLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N)
            xHat₀ 0 (x₀'' ω) (w' ω) (w'' ω) k ⬝ᵥ
          ((if k < N then Q else QN) *ᵥ
            errOpenLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N)
              xHat₀ 0 (x₀'' ω) (w' ω) (w'' ω) k)) μ)
    (huErr_quad_int : ∀ k < N,
      Integrable (fun ω ↦
        (lqrOptimalGainTimeVar F G Q R QN N k *ᵥ
            errClosedLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) 0 (w' ω) k) ⬝ᵥ
          (R *ᵥ (lqrOptimalGainTimeVar F G Q R QN N k *ᵥ
            errClosedLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) 0 (w' ω) k))) μ)
    (x₀' : nx → ℝ) :
    ∫ ω, trajCost N (quadStageCost Q R QN N)
        (openLoopState (linearDynamics F G)
          (fun k ↦ lqrOptimalGainTimeVar F G Q R QN N k *ᵥ
            causalClosedLoopState (linearDynamics F G)
              (fun t x ↦ lqrOptimalGainTimeVar F G Q R QN N t *ᵥ x) xHat₀ (w' ω) k)
          (x₀'' ω) (w'' ω))
        (fun k ↦ lqrOptimalGainTimeVar F G Q R QN N k *ᵥ
          causalClosedLoopState (linearDynamics F G)
            (fun t x ↦ lqrOptimalGainTimeVar F G Q R QN N t *ᵥ x) xHat₀ (w' ω) k) ∂μ ≤
      ∫ ω, trajCost N (quadStageCost Q R QN N)
        (openLoopState (linearDynamics F G)
          (fun k ↦ lqrOptimalGainTimeVar F G Q R QN N k *ᵥ
            causalClosedLoopState (linearDynamics F G)
              (fun t x ↦ lqrOptimalGainTimeVar F G Q R QN N t *ᵥ x) x₀' (w' ω) k)
          (x₀'' ω) (w'' ω))
        (fun k ↦ lqrOptimalGainTimeVar F G Q R QN N k *ᵥ
          causalClosedLoopState (linearDynamics F G)
            (fun t x ↦ lqrOptimalGainTimeVar F G Q R QN N t *ᵥ x) x₀' (w' ω) k) ∂μ := by
  let K := lqrOptimalGainTimeVar F G Q R QN N
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hQNsymm : QN.IsSymm := hQN.isHermitian.isSymm
  let eX : Ω → ℕ → nx → ℝ :=
    fun ω k ↦ errOpenLoopStateTimeVar F G K xHat₀ 0 (x₀'' ω) (w' ω) (w'' ω) k
  let eU : Ω → ℕ → nu → ℝ := fun ω k ↦ K k *ᵥ errClosedLoopStateTimeVar F G K 0 (w' ω) k
  have heX_int : ∀ k, Integrable (fun ω ↦ eX ω k) μ := fun k ↦
    integrable_errOpenLoopStateTimeVar μ F G K xHat₀ 0 hx₀''_int hw'_int hw''_int k
  have heX_mean : ∀ k, ∫ ω, eX ω k ∂μ = 0 := fun k ↦
    integral_errOpenLoopStateTimeVar_eq_zero μ F G K xHat₀ 0 x₀'' w' w''
      hx₀''_int hw'_int hw''_int hx₀''_mean hw'_mean hw''_mean k
  have heU_int : ∀ k, Integrable (fun ω ↦ eU ω k) μ := fun k ↦
    integrable_mulVec' (K k) (integrable_errClosedLoopStateTimeVar μ F G K 0 hw'_int k)
  have heU_mean : ∀ k, ∫ ω, eU ω k ∂μ = 0 := by
    intro k
    rw [integral_mulVec' (K k) (integrable_errClosedLoopStateTimeVar μ F G K 0 hw'_int k),
      integral_errClosedLoopStateTimeVar_eq_zero μ F G K 0 w' hw'_int hw'_mean k,
      Matrix.mulVec_zero]
  have hdecomp : ∀ z : nx → ℝ,
      (∫ ω, trajCost N (quadStageCost Q R QN N)
        (openLoopState (linearDynamics F G)
          (fun k ↦ K k *ᵥ
            causalClosedLoopState (linearDynamics F G) (fun t x ↦ K t *ᵥ x) z (w' ω) k)
          (x₀'' ω) (w'' ω))
        (fun k ↦ K k *ᵥ
          causalClosedLoopState (linearDynamics F G) (fun t x ↦ K t *ᵥ x) z (w' ω) k) ∂μ) =
        trajCost N (quadStageCost Q R QN N)
          (meanOpenLoopStateTimeVar F G K xHat₀ z)
          (fun k ↦ K k *ᵥ meanClosedLoopStateTimeVar F G K z k) +
          ∫ ω, trajCost N (quadStageCost Q R QN N) (eX ω) (eU ω) ∂μ := by
    intro z
    let mX := meanOpenLoopStateTimeVar F G K xHat₀ z
    let mU := fun k ↦ K k *ᵥ meanClosedLoopStateTimeVar F G K z k
    have hstate_eq : ∀ ω k,
        openLoopState (linearDynamics F G)
          (fun t ↦ K t *ᵥ
            causalClosedLoopState (linearDynamics F G) (fun s x ↦ K s *ᵥ x) z (w' ω) t)
          (x₀'' ω) (w'' ω) k = mX k + eX ω k := by
      intro ω k
      have h1 : errOpenLoopStateTimeVar F G K xHat₀ z (x₀'' ω) (w' ω) (w'' ω) k = eX ω k :=
        errOpenLoopStateTimeVar_congr_x₀ F G K xHat₀ z 0 (x₀'' ω) (w' ω) (w'' ω) k
      dsimp only [mX]
      rw [← h1, errOpenLoopStateTimeVar, add_sub_cancel]
    have hctrl_eq : ∀ ω k,
        K k *ᵥ causalClosedLoopState (linearDynamics F G) (fun s x ↦ K s *ᵥ x) z (w' ω) k =
          mU k + eU ω k := by
      intro ω k
      have h1 : errClosedLoopStateTimeVar F G K z (w' ω) k =
          errClosedLoopStateTimeVar F G K 0 (w' ω) k :=
        errClosedLoopStateTimeVar_congr_x₀ F G K z 0 (w' ω) k
      dsimp only [mU, eU]
      rw [← h1, errClosedLoopStateTimeVar, ← Matrix.mulVec_add, add_sub_cancel]
    have hstage_int : ∀ k ∈ Finset.range (N + 1),
        Integrable (fun ω ↦ quadStageCost Q R QN N k (mX k + eX ω k) (mU k + eU ω k)) μ := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hlt : k < N
      · have hrew : (fun ω ↦ quadStageCost Q R QN N k (mX k + eX ω k) (mU k + eU ω k)) =
            fun ω ↦
              (mX k ⬝ᵥ (Q *ᵥ mX k) + (eX ω k ⬝ᵥ (Q *ᵥ eX ω k) + 2 * ((Q *ᵥ mX k) ⬝ᵥ eX ω k))) +
                (mU k ⬝ᵥ (R *ᵥ mU k) +
                  (eU ω k ⬝ᵥ (R *ᵥ eU ω k) + 2 * ((R *ᵥ mU k) ⬝ᵥ eU ω k))) := by
          funext ω
          rw [quadStageCost_of_lt Q R QN N _ _ hlt, symm_quad_add' hQsymm, symm_quad_add' hRsymm,
            hQsymm.dotProduct_mulVec_comm (x := mX k) (y := eX ω k),
            dotProduct_comm (eX ω k) (Q *ᵥ mX k),
            hRsymm.dotProduct_mulVec_comm (x := mU k) (y := eU ω k),
            dotProduct_comm (eU ω k) (R *ᵥ mU k)]
          ring
        have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (Q *ᵥ eX ω k)) μ := by
          simpa [K, eX, hlt] using hxErr_quad_int k hkN
        have hqU : Integrable (fun ω ↦ eU ω k ⬝ᵥ (R *ᵥ eU ω k)) μ := by
          simpa [K, eU] using huErr_quad_int k hlt
        rw [hrew]
        exact ((integrable_const _).add (hqX.add
          ((integrable_dotProduct_const' (Q *ᵥ mX k) (heX_int k)).const_mul 2))).add
          ((integrable_const _).add (hqU.add
            ((integrable_dotProduct_const' (R *ᵥ mU k) (heU_int k)).const_mul 2)))
      · have hrew : (fun ω ↦ quadStageCost Q R QN N k (mX k + eX ω k) (mU k + eU ω k)) =
            fun ω ↦
              mX k ⬝ᵥ (QN *ᵥ mX k) +
                (eX ω k ⬝ᵥ (QN *ᵥ eX ω k) + 2 * ((QN *ᵥ mX k) ⬝ᵥ eX ω k)) := by
          funext ω
          rw [quadStageCost_of_le Q R QN N _ _ (le_of_not_gt hlt), symm_quad_add' hQNsymm,
            hQNsymm.dotProduct_mulVec_comm (x := mX k) (y := eX ω k),
            dotProduct_comm (eX ω k) (QN *ᵥ mX k)]
          ring
        have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (QN *ᵥ eX ω k)) μ := by
          simpa [K, eX, hlt] using hxErr_quad_int k hkN
        rw [hrew]
        exact (integrable_const _).add (hqX.add
          ((integrable_dotProduct_const' (QN *ᵥ mX k) (heX_int k)).const_mul 2))
    have hstage_eq : ∀ k ∈ Finset.range (N + 1),
        (∫ ω, quadStageCost Q R QN N k (mX k + eX ω k) (mU k + eU ω k) ∂μ) =
          quadStageCost Q R QN N k (mX k) (mU k) +
            ∫ ω, quadStageCost Q R QN N k (eX ω k) (eU ω k) ∂μ := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hlt : k < N
      · have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (Q *ᵥ eX ω k)) μ := by
          simpa [K, eX, hlt] using hxErr_quad_int k hkN
        have hqU : Integrable (fun ω ↦ eU ω k ⬝ᵥ (R *ᵥ eU ω k)) μ := by
          simpa [K, eU] using huErr_quad_int k hlt
        have h1 : Integrable (fun ω ↦ (mX k + eX ω k) ⬝ᵥ (Q *ᵥ (mX k + eX ω k))) μ := by
          have hrew : (fun ω ↦ (mX k + eX ω k) ⬝ᵥ (Q *ᵥ (mX k + eX ω k))) =
              fun ω ↦
                mX k ⬝ᵥ (Q *ᵥ mX k) + (eX ω k ⬝ᵥ (Q *ᵥ eX ω k) + 2 * ((Q *ᵥ mX k) ⬝ᵥ eX ω k)) := by
            funext ω
            rw [symm_quad_add' hQsymm, hQsymm.dotProduct_mulVec_comm (x := mX k) (y := eX ω k),
              dotProduct_comm (eX ω k) (Q *ᵥ mX k)]
            ring
          rw [hrew]
          exact (integrable_const _).add (hqX.add
            ((integrable_dotProduct_const' (Q *ᵥ mX k) (heX_int k)).const_mul 2))
        have h2 : Integrable (fun ω ↦ (mU k + eU ω k) ⬝ᵥ (R *ᵥ (mU k + eU ω k))) μ := by
          have hrew : (fun ω ↦ (mU k + eU ω k) ⬝ᵥ (R *ᵥ (mU k + eU ω k))) =
              fun ω ↦
                mU k ⬝ᵥ (R *ᵥ mU k) + (eU ω k ⬝ᵥ (R *ᵥ eU ω k) + 2 * ((R *ᵥ mU k) ⬝ᵥ eU ω k)) := by
            funext ω
            rw [symm_quad_add' hRsymm, hRsymm.dotProduct_mulVec_comm (x := mU k) (y := eU ω k),
              dotProduct_comm (eU ω k) (R *ᵥ mU k)]
            ring
          rw [hrew]
          exact (integrable_const _).add (hqU.add
            ((integrable_dotProduct_const' (R *ᵥ mU k) (heU_int k)).const_mul 2))
        simp only [quadStageCost_of_lt Q R QN N _ _ hlt]
        rw [integral_add h1 h2, integral_add hqX hqU,
          integral_symm_quad_add' hQsymm (mX k) (heX_int k) (heX_mean k) hqX,
          integral_symm_quad_add' hRsymm (mU k) (heU_int k) (heU_mean k) hqU]
        ring
      · have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (QN *ᵥ eX ω k)) μ := by
          simpa [K, eX, hlt] using hxErr_quad_int k hkN
        simp only [quadStageCost_of_le Q R QN N _ _ (le_of_not_gt hlt)]
        exact integral_symm_quad_add' hQNsymm (mX k) (heX_int k) (heX_mean k) hqX
    have herr_stage_int : ∀ k ∈ Finset.range (N + 1),
        Integrable (fun ω ↦ quadStageCost Q R QN N k (eX ω k) (eU ω k)) μ := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hlt : k < N
      · have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (Q *ᵥ eX ω k)) μ := by
          simpa [K, eX, hlt] using hxErr_quad_int k hkN
        have hqU : Integrable (fun ω ↦ eU ω k ⬝ᵥ (R *ᵥ eU ω k)) μ := by
          simpa [K, eU] using huErr_quad_int k hlt
        simp only [quadStageCost_of_lt Q R QN N _ _ hlt]
        exact hqX.add hqU
      · have hqX : Integrable (fun ω ↦ eX ω k ⬝ᵥ (QN *ᵥ eX ω k)) μ := by
          simpa [K, eX, hlt] using hxErr_quad_int k hkN
        simp only [quadStageCost_of_le Q R QN N _ _ (le_of_not_gt hlt)]
        exact hqX
    have hrew_sum :
        (fun ω ↦ trajCost N (quadStageCost Q R QN N)
          (openLoopState (linearDynamics F G)
            (fun t ↦ K t *ᵥ
              causalClosedLoopState (linearDynamics F G) (fun s x ↦ K s *ᵥ x) z (w' ω) t)
            (x₀'' ω) (w'' ω))
          (fun t ↦ K t *ᵥ
            causalClosedLoopState (linearDynamics F G) (fun s x ↦ K s *ᵥ x) z (w' ω) t)) =
        fun ω ↦
          ∑ k ∈ Finset.range (N + 1), quadStageCost Q R QN N k (mX k + eX ω k) (mU k + eU ω k) := by
      funext ω
      rw [trajCost_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hstate_eq ω k, hctrl_eq ω k]
    have hrew_err :
        (fun ω ↦ ∑ k ∈ Finset.range (N + 1), quadStageCost Q R QN N k (eX ω k) (eU ω k)) =
          fun ω ↦ trajCost N (quadStageCost Q R QN N) (eX ω) (eU ω) := by
      funext ω
      rw [trajCost_def]
    rw [hrew_sum, integral_finsetSum (Finset.range (N + 1)) hstage_int,
      Finset.sum_congr rfl hstage_eq, Finset.sum_add_distrib, ← trajCost_def,
      ← integral_finsetSum (Finset.range (N + 1)) herr_stage_int, hrew_err]
  rw [hdecomp xHat₀, hdecomp x₀']
  exact add_le_add_left (meanTrajCost_conditionalMean_le F G hQ hR hQN N xHat₀ x₀') _

/-- **Uniqueness of the conditional mean as unconstrained LQR candidate state**: under the
observability / non-degeneracy condition that no nonzero initial deviation $v \ne 0$ satisfies
$K_k F^k v = 0$ for all $k < N$, any $x'_0$ achieving the minimum mean trajectory cost equals
$\hat{x}''_0$. -/
theorem eq_conditionalMean_of_isMin_timeVar [DecidableEq nx] [DecidableEq nu]
    (F : Matrix nx nx ℝ) (G : Matrix nx nu ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {QN : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (N : ℕ) (xHat₀ x₀' : nx → ℝ)
    (hobs : ∀ v : nx → ℝ,
      (∀ k < N, lqrOptimalGainTimeVar F G Q R QN N k *ᵥ (F ^ k *ᵥ v) = 0) → v = 0)
    (hmin :
      trajCost N (quadStageCost Q R QN N)
          (meanOpenLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) xHat₀ x₀')
          (fun k ↦ lqrOptimalGainTimeVar F G Q R QN N k *ᵥ
            meanClosedLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) x₀' k) ≤
        trajCost N (quadStageCost Q R QN N)
          (meanOpenLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) xHat₀ xHat₀)
          (fun k ↦ lqrOptimalGainTimeVar F G Q R QN N k *ᵥ
            meanClosedLoopStateTimeVar F G (lqrOptimalGainTimeVar F G Q R QN N) xHat₀ k)) :
    x₀' = xHat₀ := by
  let K := lqrOptimalGainTimeVar F G Q R QN N
  have heq_cost :
      Matrix.lqrFiniteCost F G Q R QN N xHat₀
          (fun k ↦ K k *ᵥ meanClosedLoopStateTimeVar F G K x₀' k) =
        Matrix.lqrFiniteCost F G Q R QN N xHat₀
          (Matrix.lqrOptimalControl F G Q R QN N xHat₀) := by
    have hle := meanTrajCost_conditionalMean_le F G hQ hR hQN N xHat₀ x₀'
    have hboth := le_antisymm hmin hle
    have hcost : ∀ z : nx → ℝ,
        trajCost N (quadStageCost Q R QN N)
            (meanOpenLoopStateTimeVar F G K xHat₀ z)
            (fun k ↦ K k *ᵥ meanClosedLoopStateTimeVar F G K z k) =
          Matrix.lqrFiniteCost F G Q R QN N xHat₀
            (fun k ↦ K k *ᵥ meanClosedLoopStateTimeVar F G K z k) := by
      intro z
      rw [trajCost_quadStageCost, meanOpenLoopStateTimeVar_eq_controlTrajectory,
        Matrix.lqrFiniteCost_def]
    have hopt :
        Matrix.lqrFiniteCost F G Q R QN N xHat₀
            (fun k ↦ K k *ᵥ meanClosedLoopStateTimeVar F G K xHat₀ k) =
          Matrix.lqrFiniteCost F G Q R QN N xHat₀
            (Matrix.lqrOptimalControl F G Q R QN N xHat₀) := by
      rw [Matrix.lqrFiniteCost_eq_optimal_iff F G hQ hR hQN]
      intro k hk
      rw [Matrix.lqrOptimalControl_of_lt F G Q R QN N xHat₀ hk,
        ← meanClosedLoopStateTimeVar_eq_lqrOptimalTrajectory_of_le
          F G Q R QN N xHat₀ (le_of_lt hk)]
      dsimp only [K]
      rw [lqrOptimalGainTimeVar_def, Matrix.neg_mulVec]
    rwa [hcost x₀', hcost xHat₀, hopt] at hboth
  have hctrl_eq : ∀ k < N,
      K k *ᵥ meanClosedLoopStateTimeVar F G K x₀' k =
        K k *ᵥ meanClosedLoopStateTimeVar F G K xHat₀ k := by
    have hu := (Matrix.lqrFiniteCost_eq_optimal_iff F G hQ hR hQN N xHat₀ _).mp heq_cost
    intro k hk
    rw [hu k hk, Matrix.lqrOptimalControl_of_lt F G Q R QN N xHat₀ hk,
      ← meanClosedLoopStateTimeVar_eq_lqrOptimalTrajectory_of_le
        F G Q R QN N xHat₀ (le_of_lt hk)]
    dsimp only [K]
    rw [lqrOptimalGainTimeVar_def, Matrix.neg_mulVec]
  have hdiff_traj : ∀ k ≤ N,
      meanClosedLoopStateTimeVar F G K x₀' k - meanClosedLoopStateTimeVar F G K xHat₀ k =
        F ^ k *ᵥ (x₀' - xHat₀) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k < N := Nat.lt_of_succ_le hk
      have hk0 : K k *ᵥ
          (meanClosedLoopStateTimeVar F G K x₀' k -
            meanClosedLoopStateTimeVar F G K xHat₀ k) = 0 := by
        rw [Matrix.mulVec_sub, hctrl_eq k hlt, sub_self]
      rw [meanClosedLoopStateTimeVar_succ, meanClosedLoopStateTimeVar_succ,
        ← Matrix.mulVec_sub, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec (v := meanClosedLoopStateTimeVar F G K x₀' k -
          meanClosedLoopStateTimeVar F G K xHat₀ k),
        hk0, Matrix.mulVec_zero, add_zero, ih (Nat.le_of_lt hlt),
        Matrix.mulVec_mulVec, ← pow_succ']
  have hv0 : x₀' - xHat₀ = 0 := by
    refine hobs (x₀' - xHat₀) fun k hk ↦ ?_
    rw [← hdiff_traj k (le_of_lt hk), Matrix.mulVec_sub, hctrl_eq k hk, sub_self]
  exact sub_eq_zero.mp hv0

end UnconstrainedLQRCorollary

end Papers.arxiv_2303_00873
