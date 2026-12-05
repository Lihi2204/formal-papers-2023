module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Karl H. Johansson,
   "Parameterization-Free Observer Design for Nonlinear Systems: Application to the State
   Estimation of Networked SIR Epidemics", arXiv:2304.03687 (v1),
   https://arxiv.org/abs/2304.03687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Problem Statement, Proposed Observer Form, Error Dynamics, and Lyapunov Stability Lemma

This module formalizes Section 2 and Section 3 of
Muhammad Umar B. Niazi and Karl H. Johansson, *"Parameterization-Free Observer Design for Nonlinear
Systems: Application to the State Estimation of Networked SIR Epidemics"* (`arXiv:2304.03687v1`):

1. **Euclidean vector norm and Rayleigh quotient eigenvalue bounds**:
   - `Papers.arxiv_2304_03687.euclidNorm`: Euclidean $\ell_2$ norm
     $\|v\|_2 = \|(\mathrm{WithLp.toLp}\ 2\ v : \mathrm{EuclideanSpace}\ \mathbb{R}\ n)\|$.
   - `Papers.arxiv_2304_03687.minEigVal`, `Papers.arxiv_2304_03687.maxEigVal`,
     `Papers.arxiv_2304_03687.rayleigh_bounds_of_posDef`,
     `Papers.arxiv_2304_03687.exists_rayleigh_bounds_of_posDef`: spectral Rayleigh quotient bounds
     derived from `Matrix.IsHermitian.eigenvaluesInc_zero_le_rayleighQuotient` and
     `Matrix.IsHermitian.rayleighQuotient_le_eigenvaluesInc_last`.
2. **Problem statement**:
   - Nonlinear plant dynamics $\dot{x} = A x + G f(H x)$ and linear measured output $y = C x$ on
     $[0, \infty)$ (`systemDrift`, `systemOutput`, `IsSystemTrajectory`).
   - Asymptotic detectability (`IsAsymptoticallyDetectableOn`), PBH / Hautus detectability
     (`IsHautusDetectable`, exact rank characterization `isHautusDetectable_iff_rank_eq` for
     $\mathrm{rank}\begin{bmatrix} s I - A \\ C \end{bmatrix} = n_x$ on $\mathbb{C}_{\ge 0}$, and
     implications `isHautusDetectable_of_isContinuousDetectable` and
     `isHautusDetectable_of_isObservable`).
   - Exact detectability-shift decompositions $A \mapsto A + \Delta$ (`systemDrift_shift_block`,
     `systemDrift_shift_id`) and class-$\mathcal{KL}$ error convergence using canonical
     `ODE.IsClassKL` (`\label{eq:KL_ineq}`, `tendsto_euclidNorm_zero_of_kl_bound`).
3. **Proposed observer form, error dynamics, Lemma 1, and Section 3 source discrepancies**:
   - Observer matrices $M = A - L C A - J C$ and $N = I - L C$ (`observerMatrixM`,
     `observerMatrixN`), observer dynamics (`observerEta`,
     `observerEstimate`, `observerDrift`, `IsObserverTrajectory`), and exact
     derivation of the error ODE $\dot{\xi} = M \xi + N G \tilde{f}(\eta, H x)$ on $[0, \infty)$
     (`hasDerivWithinAt_estimationError`, `isErrorTrajectory_of_system_and_observer`).
   - Counterexample `literal_observerDrift_ne_errorDrift_counterexample` documenting the missing
     factor $G$ in literal eq. (3a) (`\label{eq:obs_state}`, line 178).
   - Quadratic Lyapunov energy $V(\xi) = \xi^\top P \xi$ (`quadLyapunov`,
     `hasDerivWithinAt_quadLyapunov_error`), Lemma 1 under repaired uniform
     negative-definite decay (`lyapunov_asymptotic_stability`, `lyapunov_exponential_stability`),
     and counterexample `lyapunov_strict_neg_not_asymptotically_stable_counterexample` showing
     that literal pointwise $\dot{V}(\xi(t)) < 0$ is insufficient for non-autonomous error dynamics.

## Main declarations

- `Papers.arxiv_2304_03687.euclidNorm`, `Papers.arxiv_2304_03687.minEigVal`,
  `Papers.arxiv_2304_03687.maxEigVal`, `Papers.arxiv_2304_03687.rayleigh_bounds_of_posDef`,
  `Papers.arxiv_2304_03687.exists_rayleigh_bounds_of_posDef`.
- `Papers.arxiv_2304_03687.systemDrift`, `Papers.arxiv_2304_03687.systemOutput`,
  `Papers.arxiv_2304_03687.IsSystemTrajectory`,
  `Papers.arxiv_2304_03687.IsAsymptoticallyDetectableOn`,
  `Papers.arxiv_2304_03687.IsHautusDetectable`,
  `Papers.arxiv_2304_03687.isHautusDetectable_iff_rank_eq`,
  `Papers.arxiv_2304_03687.isHautusDetectable_of_isContinuousDetectable`,
  `Papers.arxiv_2304_03687.isHautusDetectable_of_isObservable`,
  `Papers.arxiv_2304_03687.shiftedG₁_def`, `Papers.arxiv_2304_03687.shiftedF₁_def`,
  `Papers.arxiv_2304_03687.shiftedF₂_def`,
  `Papers.arxiv_2304_03687.systemDrift_shift_block`,
  `Papers.arxiv_2304_03687.systemDrift_shift_id`,
  `Papers.arxiv_2304_03687.tendsto_euclidNorm_zero_of_kl_bound`.
- `Papers.arxiv_2304_03687.observerMatrixM`, `Papers.arxiv_2304_03687.observerMatrixN`,
  `Papers.arxiv_2304_03687.observerEta`, `Papers.arxiv_2304_03687.observerEstimate`,
  `Papers.arxiv_2304_03687.observerDrift`, `Papers.arxiv_2304_03687.IsObserverTrajectory`,
  `Papers.arxiv_2304_03687.estimationError`, `Papers.arxiv_2304_03687.tildeF`,
  `Papers.arxiv_2304_03687.errorDrift`, `Papers.arxiv_2304_03687.IsErrorTrajectory`,
  `Papers.arxiv_2304_03687.hasDerivWithinAt_estimationError`,
  `Papers.arxiv_2304_03687.isErrorTrajectory_of_system_and_observer`,
  `Papers.arxiv_2304_03687.literal_observerDrift_ne_errorDrift_counterexample`.
- `Papers.arxiv_2304_03687.quadLyapunov`,
  `Papers.arxiv_2304_03687.hasDerivWithinAt_quadLyapunov`,
  `Papers.arxiv_2304_03687.hasDerivWithinAt_quadLyapunov_error`,
  `Papers.arxiv_2304_03687.lyapunov_asymptotic_stability`,
  `Papers.arxiv_2304_03687.lyapunov_exponential_stability`,
  `Papers.arxiv_2304_03687.lyapunov_strict_neg_not_asymptotically_stable_counterexample`.

## Source correspondence

- `main_31Mar23.tex` (`arXiv:2304.03687v1`):
  - Section 2: `\label{eq:sys}`, lines 145–157, `\label{eq:KL_ineq}`.
  - Section 3: `\label{eq:obs}`, Lemma 1.

## Formalization Notes

See `README.md#formalization-notes`:
1. Equation (3a) (`\label{eq:obs_state}`, line 178) omits the matrix factor $G$ in $N G f(\eta)$
   and line 183 writes $N \in \mathbb{R}^{n_x \times n_f}$ instead of $\mathbb{R}^{n_x \times n_x}$;
   witnessed by `literal_observerDrift_ne_errorDrift_counterexample`.
2. Lemma 1 (`\label{lem:lyap}`, lines 206–216) states pointwise $\dot{V}(\xi(t)) < 0$ (and strict
   $\dot{V} < -\alpha V$) rather than a uniform negative-definite bound $\dot{V} \le -\gamma_3
   \|\xi\|^2$ (and $\dot{V} \le -\alpha V$); witnessed by
   `lyapunov_strict_neg_not_asymptotically_stable_counterexample`.
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2304_03687

/-! ### 1. Euclidean Vector Norm and Rayleigh Quotient Eigenvalue Bounds -/

section EuclidNorm

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The Euclidean $\ell_2$ norm $\|v\|_2 = \|(\mathrm{WithLp.toLp}\ 2\ v :
\mathrm{EuclideanSpace}\ \mathbb{R}\ n)\|$ of a vector $v \in \mathbb{R}^n$. -/
noncomputable def euclidNorm (v : n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖

/-- Definitional unfolding of `euclidNorm`. -/
theorem euclidNorm_def (v : n → ℝ) :
    euclidNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by rfl

/-- The squared Euclidean norm of $v \in \mathbb{R}^n$ equals the dot product $v \cdot v$. -/
@[simp, grind =]
theorem euclidNorm_sq (v : n → ℝ) : (euclidNorm v) ^ 2 = v ⬝ᵥ v := by
  rw [euclidNorm_def, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg (v : n → ℝ) : 0 ≤ euclidNorm v :=
  norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ n)

/-- Explicit square-root formula $\|v\|_2 = \sqrt{v \cdot v}$. -/
theorem euclidNorm_eq_sqrt_dotProduct (v : n → ℝ) :
    euclidNorm v = Real.sqrt (v ⬝ᵥ v) := by
  rw [← euclidNorm_sq v, Real.sqrt_sq (euclidNorm_nonneg v)]

/-- The Euclidean norm of the zero vector is `0`. -/
@[simp, grind =]
theorem euclidNorm_zero : euclidNorm (0 : n → ℝ) = 0 := by
  simp [euclidNorm_def]

/-- Invariance of `euclidNorm` under negation. -/
@[simp, grind =]
theorem euclidNorm_neg (v : n → ℝ) : euclidNorm (-v) = euclidNorm v := by
  change ‖-(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖
  exact norm_neg _

/-- Positive homogeneity of `euclidNorm`. -/
@[simp, grind =]
theorem euclidNorm_smul (c : ℝ) (v : n → ℝ) :
    euclidNorm (c • v) = |c| * euclidNorm v := by
  change ‖c • (WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ =
    |c| * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖
  rw [norm_smul, Real.norm_eq_abs]

/-- Definiteness of `euclidNorm`: $\|v\|_2 = 0 \iff v = 0$. -/
@[simp, grind =]
theorem euclidNorm_eq_zero_iff {v : n → ℝ} : euclidNorm v = 0 ↔ v = 0 := by
  rw [euclidNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by subst h; rfl⟩

/-- Triangle inequality for `euclidNorm`. -/
theorem euclidNorm_add_le (u v : n → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v :=
  norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ n) (WithLp.toLp 2 v)

/-- Symmetry of `euclidNorm` on differences. -/
theorem euclidNorm_sub_comm (u v : n → ℝ) :
    euclidNorm (u - v) = euclidNorm (v - u) := by
  simpa only [neg_sub] using (euclidNorm_neg (u - v)).symm

/-- Quadratic-form identity $\|A v\|_2^2 = v^\top (A^\top A) v$ for any matrix
$A \in \mathbb{R}^{m \times n}$. -/
theorem euclidNorm_mulVec_sq (A : Matrix m n ℝ) (v : n → ℝ) :
    (euclidNorm (A *ᵥ v)) ^ 2 = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
  rw [euclidNorm_sq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, dotProduct_comm]

/-- Convergence of the Euclidean norm $\|ξ(t)\|_2 \to 0$ as $t \to \infty$ is equivalent to
coordinatewise convergence $ξ(t) \to 0$. -/
theorem tendsto_euclidNorm_zero_iff {ξ : ℝ → n → ℝ} :
    Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) ↔ Tendsto ξ atTop (𝓝 0) := by
  have hnorm : Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) ↔
      Tendsto (fun t ↦ (WithLp.toLp 2 (ξ t) : EuclideanSpace ℝ n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.symm
  rw [hnorm]
  let e : EuclideanSpace ℝ n ≃L[ℝ] (n → ℝ) := EuclideanSpace.equiv n ℝ
  exact ⟨fun h ↦ (e.continuous.tendsto 0).comp h,
    fun h ↦ (e.symm.continuous.tendsto 0).comp h⟩

end EuclidNorm

section RayleighBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Minimum eigenvalue $\lambda_{\min}(P)$ of a real symmetric positive definite matrix $P$ on a
nonempty index type $n$, defined via `Matrix.IsHermitian.eigenvaluesInc`. -/
noncomputable def minEigVal [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) : ℝ :=
  hP.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩

/-- Maximum eigenvalue $\lambda_{\max}(P)$ of a real symmetric positive definite matrix $P$ on a
nonempty index type $n$, defined via `Matrix.IsHermitian.eigenvaluesInc`. -/
noncomputable def maxEigVal [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) : ℝ :=
  hP.isHermitian.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional unfolding of `minEigVal`. -/
theorem minEigVal_def [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    minEigVal hP = hP.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by rfl

/-- Definitional unfolding of `maxEigVal`. -/
theorem maxEigVal_def [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    maxEigVal hP =
      hP.isHermitian.eigenvaluesInc
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by rfl

/-- Strict positivity $\lambda_{\min}(P) > 0$ for a positive definite matrix $P$. -/
theorem minEigVal_pos [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    0 < minEigVal hP := by
  rw [minEigVal_def, Matrix.IsHermitian.eigenvaluesInc_def]
  let k : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  have heq : hP.isHermitian.eigenvalues
      (Fintype.equivOfCardEq (Fintype.card_fin _) k.rev) =
      hP.isHermitian.eigenvalues₀ k.rev := by
    simp [Matrix.IsHermitian.eigenvalues]
  rw [← heq]
  exact hP.eigenvalues_pos _

/-- Ordering $\lambda_{\min}(P) \le \lambda_{\max}(P)$ on a nonempty index type $n$. -/
theorem minEigVal_le_maxEigVal [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    minEigVal hP ≤ maxEigVal hP :=
  hP.isHermitian.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- **Spectral Rayleigh quotient bounds** (used in Theorem 4, line 346): for any real symmetric
positive definite matrix $P \in \mathbb{R}^{n \times n}$ on a nonempty finite index type $n$ and
every vector $\xi \in \mathbb{R}^n$,
$$\lambda_{\min}(P) \|\xi\|_2^2 \le \xi^\top P \xi \le \lambda_{\max}(P) \|\xi\|_2^2.$$ -/
theorem rayleigh_bounds_of_posDef [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) (ξ : n → ℝ) :
    minEigVal hP * (euclidNorm ξ) ^ 2 ≤ ξ ⬝ᵥ (P *ᵥ ξ) ∧
      ξ ⬝ᵥ (P *ᵥ ξ) ≤ maxEigVal hP * (euclidNorm ξ) ^ 2 := by
  rw [euclidNorm_sq]
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · exact ⟨(Matrix.le_rayleighQuotient_iff hξ).mp
        (hP.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hξ),
      (Matrix.rayleighQuotient_le_iff hξ).mp
        (hP.isHermitian.rayleighQuotient_le_eigenvaluesInc_last hξ)⟩

end RayleighBounds

section UnconditionalRayleigh

variable {n : Type*} [Fintype n]

/-- Unconditional Rayleigh sandwich bounds on an arbitrary finite index type `n`: for every positive
definite matrix $P \in \mathbb{R}^{n \times n}$, there exist constants $0 < \gamma_1 < \gamma_2$
such that $\gamma_1 \|\xi\|_2^2 \le \xi^\top P \xi \le \gamma_2 \|\xi\|_2^2$ for all
$\xi \in \mathbb{R}^n$. -/
theorem exists_rayleigh_bounds_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ γ₁ < γ₂ ∧ ∀ ξ : n → ℝ,
      γ₁ * (euclidNorm ξ) ^ 2 ≤ ξ ⬝ᵥ (P *ᵥ ξ) ∧
        ξ ⬝ᵥ (P *ᵥ ξ) ≤ γ₂ * (euclidNorm ξ) ^ 2 := by
  classical
  by_cases hne : Nonempty n
  · refine ⟨minEigVal hP, maxEigVal hP + 1, minEigVal_pos hP,
      (minEigVal_le_maxEigVal hP).trans_lt (lt_add_one _), fun ξ ↦ ?_⟩
    have h := rayleigh_bounds_of_posDef hP ξ
    refine ⟨h.1, h.2.trans ?_⟩
    nlinarith [euclidNorm_nonneg ξ]
  · have hempty : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, 2, zero_lt_one, one_lt_two, fun ξ ↦ ?_⟩
    have hξ0 : ξ ⬝ᵥ ξ = 0 := by simp [dotProduct]
    have hP0 : ξ ⬝ᵥ (P *ᵥ ξ) = 0 := by simp [dotProduct]
    rw [euclidNorm_sq, hξ0, hP0, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

end UnconditionalRayleigh

/-! ### 2. Problem Statement: Nonlinear Plant, Detectability, and $\mathcal{KL}$ Functions -/

section ProblemStatement

variable {n_x n_y n_f n_h : Type*}

/-- Linear output measurement map $y = C x$. -/
def systemOutput [Fintype n_x] (C : Matrix n_y n_x ℝ) (x : n_x → ℝ) : n_y → ℝ :=
  C *ᵥ x

/-- Definitional unfolding of `systemOutput`. -/
theorem systemOutput_def [Fintype n_x] (C : Matrix n_y n_x ℝ) (x : n_x → ℝ) :
    systemOutput C x = C *ᵥ x := by rfl

/-- Nonlinear state-space drift vector field $A x + G f(H x)$. -/
def systemDrift [Fintype n_x] [Fintype n_f] (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ)
    (H : Matrix n_h n_x ℝ) (f : (n_h → ℝ) → (n_f → ℝ)) (x : n_x → ℝ) : n_x → ℝ :=
  A *ᵥ x + G *ᵥ f (H *ᵥ x)

/-- Definitional unfolding of `systemDrift`. -/
theorem systemDrift_def [Fintype n_x] [Fintype n_f] (A : Matrix n_x n_x ℝ)
    (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ) (f : (n_h → ℝ) → (n_f → ℝ)) (x : n_x → ℝ) :
    systemDrift A G H f x = A *ᵥ x + G *ᵥ f (H *ᵥ x) := by rfl

/-- Solution trajectory predicate for the nonlinear system $\dot{x}(t) = A x(t) + G f(H x(t))$,
$y(t) = C x(t)$ on $[0, \infty)$ (`\label{eq:sys}`, line 145). Using `HasDerivWithinAt` on
`Ici 0` matches the paper's domain $t \in [0, \infty)$ without requiring values at $t < 0$. -/
def IsSystemTrajectory [Fintype n_x] [Fintype n_f] (A : Matrix n_x n_x ℝ)
    (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ)
    (f : (n_h → ℝ) → (n_f → ℝ)) (x : ℝ → n_x → ℝ) (y : ℝ → n_y → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt x (systemDrift A G H f (x t)) (Ici 0) t ∧
    y t = systemOutput C (x t)

/-- Definitional unfolding of `IsSystemTrajectory`. -/
theorem isSystemTrajectory_iff [Fintype n_x] [Fintype n_f] {A : Matrix n_x n_x ℝ}
    {G : Matrix n_x n_f ℝ} {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} {x : ℝ → n_x → ℝ} {y : ℝ → n_y → ℝ} :
    IsSystemTrajectory A G H C f x y ↔
      ∀ t ≥ 0, HasDerivWithinAt x (systemDrift A G H f (x t)) (Ici 0) t ∧
        y t = systemOutput C (x t) :=
  Iff.rfl

/-- **Asymptotic detectability** of the nonlinear system \eqref{eq:sys} on a state-space subset
$\mathcal{X} \subseteq \mathbb{R}^{n_x}$ (Section 2, line 145): for any pair of trajectories
$(x_a, y_a)$ and $(x_b, y_b)$ evolving in $\mathcal{X}$ on $[0, \infty)$, identical outputs
$y_a(t) = y_b(t)$ for all $t \ge 0$ imply $\lim_{t \to \infty} \|x_a(t) - x_b(t)\|_2 = 0$. -/
def IsAsymptoticallyDetectableOn [Fintype n_x] [Fintype n_f] (A : Matrix n_x n_x ℝ)
    (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ)
    (f : (n_h → ℝ) → (n_f → ℝ)) (Xset : Set (n_x → ℝ)) : Prop :=
  ∀ (x_a x_b : ℝ → n_x → ℝ) (y_a y_b : ℝ → n_y → ℝ),
    IsSystemTrajectory A G H C f x_a y_a →
    IsSystemTrajectory A G H C f x_b y_b →
    (∀ t ≥ 0, x_a t ∈ Xset ∧ x_b t ∈ Xset) →
    (∀ t ≥ 0, y_a t = y_b t) →
    Tendsto (fun t ↦ euclidNorm (x_a t - x_b t)) atTop (𝓝 0)

/-- **PBH / Hautus detectability criterion** for the linear pair $(A, C)$ (Section 2, line 147):
the stacked complex matrix $\begin{bmatrix} s I - A \\ C \end{bmatrix}$ has trivial kernel (and
equivalently full column rank $n_x$, see `isHautusDetectable_iff_rank_eq`) for every $s \in
\mathbb{C}$ with $\mathrm{Re}(s) \ge 0$. -/
def IsHautusDetectable [Fintype n_x] [DecidableEq n_x] (A : Matrix n_x n_x ℝ)
    (C : Matrix n_y n_x ℝ) : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → ∀ v : n_x → ℂ,
    (s • (1 : Matrix n_x n_x ℂ) - A.map (algebraMap ℝ ℂ)) *ᵥ v = 0 →
    (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → v = 0

/-- Definitional unfolding of `IsHautusDetectable`. -/
theorem isHautusDetectable_iff [Fintype n_x] [DecidableEq n_x] {A : Matrix n_x n_x ℝ}
    {C : Matrix n_y n_x ℝ} :
    IsHautusDetectable A C ↔
      ∀ s : ℂ, 0 ≤ s.re → ∀ v : n_x → ℂ,
        (s • (1 : Matrix n_x n_x ℂ) - A.map (algebraMap ℝ ℂ)) *ᵥ v = 0 →
        (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → v = 0 := Iff.rfl

/-- **Exact rank form of PBH / Hautus detectability** (Section 2, line 147):
`IsHautusDetectable A C` holds if and only if
$\mathrm{rank}\begin{bmatrix} s I - A \\ C \end{bmatrix} = n_x$ for all $s \in \mathbb{C}$ with
$\mathrm{Re}(s) \ge 0$. -/
theorem isHautusDetectable_iff_rank_eq [Fintype n_x] [DecidableEq n_x]
    {A : Matrix n_x n_x ℝ} {C : Matrix n_y n_x ℝ} :
    IsHautusDetectable A C ↔
      ∀ s : ℂ, 0 ≤ s.re →
        (Matrix.fromRows (s • (1 : Matrix n_x n_x ℂ) - A.map (algebraMap ℝ ℂ))
          (C.map (algebraMap ℝ ℂ))).rank = Fintype.card n_x := by
  have hker : ∀ (s : ℂ) (v : n_x → ℂ),
      Matrix.fromRows (s • (1 : Matrix n_x n_x ℂ) - A.map (algebraMap ℝ ℂ))
        (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 ↔
      (s • (1 : Matrix n_x n_x ℂ) - A.map (algebraMap ℝ ℂ)) *ᵥ v = 0 ∧
        (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
    intro s v
    rw [Matrix.fromRows_mulVec]
    constructor
    · intro h
      exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
    · rintro ⟨h1, h2⟩
      ext (i | j)
      · exact congrFun h1 i
      · exact congrFun h2 j
  constructor
  · intro h s hs
    set M := Matrix.fromRows (s • (1 : Matrix n_x n_x ℂ) - A.map (algebraMap ℝ ℂ))
      (C.map (algebraMap ℝ ℂ))
    have hinj : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have h0 : M *ᵥ v = 0 := hv
      obtain ⟨h1, h2⟩ := (hker s v).mp h0
      exact h s hs v h1 h2
    have hcard : Module.finrank ℂ (n_x → ℂ) = Fintype.card n_x := by simp
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, hcard]
  · intro h s hs v h1 h2
    set M := Matrix.fromRows (s • (1 : Matrix n_x n_x ℂ) - A.map (algebraMap ℝ ℂ))
      (C.map (algebraMap ℝ ℂ))
    have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hrank : Module.finrank ℂ (LinearMap.range M.mulVecLin) = Fintype.card n_x := h s hs
    have hdom : Module.finrank ℂ (n_x → ℂ) = Fintype.card n_x := by simp
    have hker0 : Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 0 := by omega
    have hbot : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
    have hv : v ∈ LinearMap.ker M.mulVecLin := (hker s v).mpr ⟨h1, h2⟩
    rwa [hbot, Submodule.mem_bot] at hv

/-- Every continuously detectable real matrix pair (`Matrix.IsContinuousDetectable A C`, i.e.,
$\exists L$ with $A + L C$ Hurwitz stable) satisfies `IsHautusDetectable A C`. -/
theorem isHautusDetectable_of_isContinuousDetectable [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    {A : Matrix n_x n_x ℝ} {C : Matrix n_y n_x ℝ} (hdet : Matrix.IsContinuousDetectable A C) :
    IsHautusDetectable A C := by
  obtain ⟨L, hL⟩ := Matrix.isContinuousDetectable_iff.mp hdet
  intro s hs v hsv hCv
  by_contra hv
  have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = s • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsv
    exact hsv.symm
  have hmap : (A + L * C).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) + L.map (algebraMap ℝ ℂ) * C.map (algebraMap ℝ ℂ) := by
    ext i j
    simp [Matrix.mul_apply]
  have heig : ((A + L * C).map (algebraMap ℝ ℂ)) *ᵥ v = s • v := by
    rw [hmap, Matrix.add_mulVec, hAv, ← Matrix.mulVec_mulVec, hCv, Matrix.mulVec_zero, add_zero]
  have h0 : ((A + L * C) + (0 : ℝ) • (1 : Matrix n_x n_x ℝ)).IsHurwitzStable := by
    simpa using hL
  have hlt := (Matrix.isHurwitzStable_add_smul_one_iff (A + L * C) 0).mp h0 s v hv heig
  linarith

/-- Every Kalman-observable pair $(A, C)$ (`Matrix.IsObservable A C`) satisfies the PBH / Hautus
detectability rank condition `IsHautusDetectable A C`. -/
theorem isHautusDetectable_of_isObservable [Fintype n_x] [DecidableEq n_x] [Finite n_y]
    {A : Matrix n_x n_x ℝ} {C : Matrix n_y n_x ℝ} (hobs : Matrix.IsObservable A C) :
    IsHautusDetectable A C := by
  cases nonempty_fintype n_y
  exact isHautusDetectable_of_isContinuousDetectable hobs.isContinuousDetectable

/-- First detectability-shift input matrix $\bar{G} = \begin{bmatrix} G & -\Delta \end{bmatrix}$
(Section 2, line 151). -/
def shiftedG₁ (G : Matrix n_x n_f ℝ) (Δ : Matrix n_x n_x ℝ) :
    Matrix n_x (n_f ⊕ n_x) ℝ :=
  Matrix.fromCols G (-Δ)

/-- Definitional unfolding of `shiftedG₁`. -/
theorem shiftedG₁_def (G : Matrix n_x n_f ℝ) (Δ : Matrix n_x n_x ℝ) :
    shiftedG₁ G Δ = Matrix.fromCols G (-Δ) := by rfl

/-- First detectability-shift nonlinearity $\bar{f}(x) = \begin{bmatrix} f(H x) \\ x \end{bmatrix}$
(Section 2, line 151). -/
def shiftedF₁ [Fintype n_x] (H : Matrix n_h n_x ℝ) (f : (n_h → ℝ) → (n_f → ℝ))
    (x : n_x → ℝ) : n_f ⊕ n_x → ℝ :=
  Sum.elim (f (H *ᵥ x)) x

/-- Definitional unfolding of `shiftedF₁`. -/
theorem shiftedF₁_def [Fintype n_x] (H : Matrix n_h n_x ℝ) (f : (n_h → ℝ) → (n_f → ℝ))
    (x : n_x → ℝ) : shiftedF₁ H f x = Sum.elim (f (H *ᵥ x)) x := by rfl

/-- **First detectability-shift decomposition identity** (Section 2, lines 149–153):
replacing $(A, G, H, f)$ with $(A + \Delta, \begin{bmatrix} G & -\Delta \end{bmatrix}, I_{n_x},
x \mapsto \begin{bmatrix} f(H x) \\ x \end{bmatrix})$ leaves the system vector field unchanged. -/
theorem systemDrift_shift_block [Fintype n_x] [DecidableEq n_x] [Fintype n_f]
    (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ)
    (Δ : Matrix n_x n_x ℝ) (f : (n_h → ℝ) → (n_f → ℝ)) (x : n_x → ℝ) :
    systemDrift (A + Δ) (shiftedG₁ G Δ) (1 : Matrix n_x n_x ℝ) (shiftedF₁ H f) x =
      systemDrift A G H f x := by
  ext i
  simp [systemDrift_def, shiftedG₁_def, shiftedF₁_def, Matrix.add_mulVec, Matrix.mulVec, dotProduct]
  ring

/-- Second detectability-shift nonlinearity $\bar{f}(x) = G f(H x) - \Delta x$
(Section 2, line 155). -/
def shiftedF₂ [Fintype n_x] [Fintype n_f] (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ)
    (Δ : Matrix n_x n_x ℝ) (f : (n_h → ℝ) → (n_f → ℝ)) (x : n_x → ℝ) : n_x → ℝ :=
  G *ᵥ f (H *ᵥ x) - Δ *ᵥ x

/-- Definitional unfolding of `shiftedF₂`. -/
theorem shiftedF₂_def [Fintype n_x] [Fintype n_f] (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ)
    (Δ : Matrix n_x n_x ℝ) (f : (n_h → ℝ) → (n_f → ℝ)) (x : n_x → ℝ) :
    shiftedF₂ G H Δ f x = G *ᵥ f (H *ᵥ x) - Δ *ᵥ x := by rfl

/-- **Second detectability-shift decomposition identity** (Section 2, lines 154–157):
replacing $(A, G, H, f)$ with $(A + \Delta, I_{n_x}, I_{n_x}, x \mapsto G f(H x) - \Delta x)$
leaves the system vector field unchanged. -/
theorem systemDrift_shift_id [Fintype n_x] [DecidableEq n_x] [Fintype n_f]
    (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ)
    (Δ : Matrix n_x n_x ℝ) (f : (n_h → ℝ) → (n_f → ℝ)) (x : n_x → ℝ) :
    systemDrift (A + Δ) (1 : Matrix n_x n_x ℝ) (1 : Matrix n_x n_x ℝ) (shiftedF₂ G H Δ f) x =
      systemDrift A G H f x := by
  ext i
  simp [systemDrift_def, shiftedF₂_def, Matrix.add_mulVec]

/-- **$\mathcal{KL}$-inequality implies asymptotic error convergence** (`\label{eq:KL_ineq}`,
lines 164–168): if $\|\xi(t)\|_2 \le \beta(\|\xi(0)\|_2, t)$ for all $t \ge 0$ where $\beta$ is a
canonical class-$\mathcal{KL}$ function (`ODE.IsClassKL β`), then
$\lim_{t \to \infty} \|\xi(t)\|_2 = 0$ and $\lim_{t \to \infty} \xi(t) = 0$. -/
theorem tendsto_euclidNorm_zero_of_kl_bound [Fintype n_x] {β : ℝ → ℝ → ℝ} (hβ : ODE.IsClassKL β)
    {ξ : ℝ → n_x → ℝ} (hbound : ∀ t ≥ 0, euclidNorm (ξ t) ≤ β (euclidNorm (ξ 0)) t) :
    Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) ∧ Tendsto ξ atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hβ.tendsto_right (euclidNorm_nonneg (ξ 0)))
      (Eventually.of_forall fun t ↦ euclidNorm_nonneg (ξ t))
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbound t ht)
  exact ⟨hlim, tendsto_euclidNorm_zero_iff.mp hlim⟩

end ProblemStatement

/-! ### 3. Proposed Form of the Observer, Error Dynamics, and Lemma 1 -/

section ObserverFormAndError

variable {n_x n_y n_f n_h : Type*}

/-- Observer state matrix $M = A - L C A - J C \in \mathbb{R}^{n_x \times n_x}$
(`\label{eq:matrices_M,N}`, eq. 4). -/
def observerMatrixM [Fintype n_x] [Fintype n_y] (A : Matrix n_x n_x ℝ)
    (C : Matrix n_y n_x ℝ) (J L : Matrix n_x n_y ℝ) : Matrix n_x n_x ℝ :=
  A - L * C * A - J * C

/-- Definitional unfolding of `observerMatrixM`. -/
theorem observerMatrixM_def [Fintype n_x] [Fintype n_y] (A : Matrix n_x n_x ℝ)
    (C : Matrix n_y n_x ℝ) (J L : Matrix n_x n_y ℝ) :
    observerMatrixM A C J L = A - L * C * A - J * C := by rfl

/-- Observer nonlinearity injection matrix $N = I_{n_x} - L C \in \mathbb{R}^{n_x \times n_x}$
(`\label{eq:matrices_M,N}`, eq. 4). -/
def observerMatrixN [DecidableEq n_x] [Fintype n_y] (C : Matrix n_y n_x ℝ)
    (L : Matrix n_x n_y ℝ) : Matrix n_x n_x ℝ :=
  1 - L * C

/-- Definitional unfolding of `observerMatrixN`. -/
theorem observerMatrixN_def [DecidableEq n_x] [Fintype n_y] (C : Matrix n_y n_x ℝ)
    (L : Matrix n_x n_y ℝ) :
    observerMatrixN C L = 1 - L * C := by rfl

/-- Structural factorization $M = N A - J C$ linking `observerMatrixM` and `observerMatrixN`. -/
theorem observerMatrixM_eq_mul_sub [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    (A : Matrix n_x n_x ℝ) (C : Matrix n_y n_x ℝ) (J L : Matrix n_x n_y ℝ) :
    observerMatrixM A C J L = observerMatrixN C L * A - J * C := by
  rw [observerMatrixM_def, observerMatrixN_def, Matrix.sub_mul, Matrix.one_mul]

/-- Innovation-corrected argument $\eta = H \hat{x} + K(y - C \hat{x}) \in \mathbb{R}^{n_h}$
(`\label{eq:obs_eta}`, eq. 3b). -/
def observerEta [Fintype n_x] [Fintype n_y] (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (K : Matrix n_h n_y ℝ) (xHat : n_x → ℝ) (y : n_y → ℝ) : n_h → ℝ :=
  H *ᵥ xHat + K *ᵥ (y - C *ᵥ xHat)

/-- Definitional unfolding of `observerEta`. -/
theorem observerEta_def [Fintype n_x] [Fintype n_y] (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (K : Matrix n_h n_y ℝ) (xHat : n_x → ℝ) (y : n_y → ℝ) :
    observerEta H C K xHat y = H *ᵥ xHat + K *ᵥ (y - C *ᵥ xHat) := by rfl

/-- State estimate readout $\hat{x} = z + L y \in \mathbb{R}^{n_x}$ (`\label{eq:obs_estimate}`,
eq. 3c). -/
def observerEstimate [Fintype n_y] (L : Matrix n_x n_y ℝ) (z : n_x → ℝ)
    (y : n_y → ℝ) : n_x → ℝ :=
  z + L *ᵥ y

/-- Definitional unfolding of `observerEstimate`. -/
theorem observerEstimate_def [Fintype n_y] (L : Matrix n_x n_y ℝ) (z : n_x → ℝ)
    (y : n_y → ℝ) :
    observerEstimate L z y = z + L *ᵥ y := by rfl

/-- Observer internal-state vector field
$\dot{z} = M z + (M L + J) y + N G f(\eta)$ (`\label{eq:obs_state}`, eq. 3a, with the missing
matrix factor $G$ restored so that $\dot{\xi} = M \xi + N G \tilde{f}(\eta, H x)$ holds; see
`literal_observerDrift_ne_errorDrift_counterexample` and `README.md#formalization-notes`). -/
def observerDrift [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ) (K : Matrix n_h n_y ℝ) (L : Matrix n_x n_y ℝ)
    (f : (n_h → ℝ) → (n_f → ℝ)) (z : n_x → ℝ) (y : n_y → ℝ) : n_x → ℝ :=
  let M := observerMatrixM A C J L
  let N := observerMatrixN C L
  let xHat := observerEstimate L z y
  let η := observerEta H C K xHat y
  M *ᵥ z + (M * L + J) *ᵥ y + (N * G) *ᵥ f η

/-- Definitional unfolding of `observerDrift`. -/
theorem observerDrift_def [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ) (K : Matrix n_h n_y ℝ) (L : Matrix n_x n_y ℝ)
    (f : (n_h → ℝ) → (n_f → ℝ)) (z : n_x → ℝ) (y : n_y → ℝ) :
    observerDrift A G H C J K L f z y =
      observerMatrixM A C J L *ᵥ z + (observerMatrixM A C J L * L + J) *ᵥ y +
        (observerMatrixN C L * G) *ᵥ
          f (observerEta H C K (observerEstimate L z y) y) := by rfl

/-- Trajectory predicate for the observer \eqref{eq:obs} on $[0, \infty)$. -/
def IsObserverTrajectory [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ) (K : Matrix n_h n_y ℝ) (L : Matrix n_x n_y ℝ)
    (f : (n_h → ℝ) → (n_f → ℝ)) (y : ℝ → n_y → ℝ) (z xHat : ℝ → n_x → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt z (observerDrift A G H C J K L f (z t) (y t)) (Ici 0) t ∧
    xHat t = observerEstimate L (z t) (y t)

/-- Definitional unfolding of `IsObserverTrajectory`. -/
theorem isObserverTrajectory_iff [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ} {H : Matrix n_h n_x ℝ}
    {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ} {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} {y : ℝ → n_y → ℝ} {z xHat : ℝ → n_x → ℝ} :
    IsObserverTrajectory A G H C J K L f y z xHat ↔
      ∀ t ≥ 0, HasDerivWithinAt z (observerDrift A G H C J K L f (z t) (y t)) (Ici 0) t ∧
        xHat t = observerEstimate L (z t) (y t) := Iff.rfl

/-- Estimation error $\xi = \hat{x} - x \in \mathbb{R}^{n_x}$ (Section 3, line 190). -/
def estimationError (xHat x : n_x → ℝ) : n_x → ℝ :=
  xHat - x

/-- Definitional unfolding of `estimationError`. -/
theorem estimationError_def (xHat x : n_x → ℝ) :
    estimationError xHat x = xHat - x := by rfl

/-- Nonlinear increment $\tilde{f}(\eta, H x) = f(\eta) - f(H x) \in \mathbb{R}^{n_f}$
(`\label{eq:Tilde_f}`, eq. 6). -/
def tildeF (f : (n_h → ℝ) → (n_f → ℝ)) (η Hx : n_h → ℝ) : n_f → ℝ :=
  f η - f Hx

/-- Definitional unfolding of `tildeF`. -/
theorem tildeF_def (f : (n_h → ℝ) → (n_f → ℝ)) (η Hx : n_h → ℝ) :
    tildeF f η Hx = f η - f Hx := by rfl

/-- **Innovation argument difference identity** (Section 5, proof of Theorem 4, line 331):
when $y = C x$, $\eta - H x = (H - K C)(\hat{x} - x) = (H - K C)\xi$. -/
theorem observerEta_sub_mulVec [Fintype n_x] [Fintype n_y] (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (K : Matrix n_h n_y ℝ) (xHat x : n_x → ℝ) :
    observerEta H C K xHat (C *ᵥ x) - H *ᵥ x = (H - K * C) *ᵥ estimationError xHat x := by
  rw [observerEta_def, estimationError_def, Matrix.sub_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_sub, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec x K C,
    ← Matrix.mulVec_mulVec xHat K C]
  abel

/-- Estimation error vector field $M \xi + N G \tilde{f}$ (`\label{eq:error}`, eq. 5). -/
def errorDrift [Fintype n_x] [Fintype n_f] (M : Matrix n_x n_x ℝ) (N : Matrix n_x n_x ℝ)
    (G : Matrix n_x n_f ℝ) (fTilde : n_f → ℝ) (ξ : n_x → ℝ) : n_x → ℝ :=
  M *ᵥ ξ + (N * G) *ᵥ fTilde

/-- Definitional unfolding of `errorDrift`. -/
theorem errorDrift_def [Fintype n_x] [Fintype n_f] (M : Matrix n_x n_x ℝ)
    (N : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (fTilde : n_f → ℝ) (ξ : n_x → ℝ) :
    errorDrift M N G fTilde ξ = M *ᵥ ξ + (N * G) *ᵥ fTilde := by rfl

/-- Trajectory predicate for the estimation error equation
$\dot{\xi}(t) = M \xi(t) + N G \tilde{f}(\eta(t), H x(t))$ on $[0, \infty)$. -/
def IsErrorTrajectory [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ) (K : Matrix n_h n_y ℝ) (L : Matrix n_x n_y ℝ)
    (f : (n_h → ℝ) → (n_f → ℝ)) (x ξ : ℝ → n_x → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt ξ
    (errorDrift (observerMatrixM A C J L) (observerMatrixN C L) G
      (tildeF f (H *ᵥ x t + (H - K * C) *ᵥ ξ t) (H *ᵥ x t)) (ξ t)) (Ici 0) t

/-- Definitional unfolding of `IsErrorTrajectory`. -/
theorem isErrorTrajectory_iff [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ} {H : Matrix n_h n_x ℝ}
    {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ} {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} {x ξ : ℝ → n_x → ℝ} :
    IsErrorTrajectory A G H C J K L f x ξ ↔
      ∀ t ≥ 0, HasDerivWithinAt ξ
        (errorDrift (observerMatrixM A C J L) (observerMatrixN C L) G
          (tildeF f (H *ᵥ x t + (H - K * C) *ᵥ ξ t) (H *ᵥ x t)) (ξ t)) (Ici 0) t := Iff.rfl

private lemma hasDerivWithinAt_mulVec {α β : Type*} [Fintype β] (P : Matrix α β ℝ)
    {x : ℝ → β → ℝ} {x' : β → ℝ} {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun u ↦ P *ᵥ x u) (P *ᵥ x') s t := by
  rw [hasDerivWithinAt_pi] at hx ⊢
  intro i
  have hsum : HasDerivWithinAt (fun u ↦ ∑ j : β, P i j * x u j)
      (∑ j : β, P i j * x' j) s t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ (hx j).const_mul (P i j)
  simpa only [Matrix.mulVec, dotProduct] using hsum

/-- **Derivation of the estimation error differential equation on $[0, \infty)$**
(`\label{eq:error}`, eq. 5): for any system trajectory $(x, y)$ of \eqref{eq:sys} and observer
trajectory $(z, \hat{x})$ of \eqref{eq:obs} on $[0, \infty)$, the estimation error
$\xi(t) = \hat{x}(t) - x(t)$ satisfies $\dot{\xi}(t) = M \xi(t) + N G \tilde{f}(\eta(t), H x(t))$
within $[0, \infty)$ with no auxiliary assumptions for $t < 0$. -/
theorem hasDerivWithinAt_estimationError [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {f : (n_h → ℝ) → (n_f → ℝ)}
    {x z xHat : ℝ → n_x → ℝ} {y : ℝ → n_y → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx : HasDerivWithinAt x (systemDrift A G H f (x t)) (Ici 0) t)
    (hy : ∀ s ≥ 0, y s = systemOutput C (x s))
    (hz : HasDerivWithinAt z (observerDrift A G H C J K L f (z t) (y t)) (Ici 0) t)
    (hxHat : ∀ s ≥ 0, xHat s = observerEstimate L (z s) (y s)) :
    HasDerivWithinAt (fun s ↦ estimationError (xHat s) (x s))
      (errorDrift (observerMatrixM A C J L) (observerMatrixN C L) G
        (tildeF f (observerEta H C K (xHat t) (y t)) (H *ᵥ x t))
        (estimationError (xHat t) (x t))) (Ici 0) t := by
  have hLy : HasDerivWithinAt (fun s ↦ L *ᵥ y s)
      ((L * C) *ᵥ systemDrift A G H f (x t)) (Ici 0) t := by
    refine (hasDerivWithinAt_mulVec (L * C) hx).congr ?_ ?_
    · intro s hs
      rw [hy s hs, systemOutput_def, Matrix.mulVec_mulVec]
    · rw [hy t ht, systemOutput_def, Matrix.mulVec_mulVec]
  have hxHat_deriv : HasDerivWithinAt xHat
      (observerDrift A G H C J K L f (z t) (y t) +
        (L * C) *ᵥ systemDrift A G H f (x t)) (Ici 0) t := by
    refine (hz.add hLy).congr ?_ ?_
    · intro s hs
      rw [hxHat s hs, observerEstimate_def]
      rfl
    · rw [hxHat t ht, observerEstimate_def]
      rfl
  refine (hxHat_deriv.sub hx).congr_deriv ?_
  set M := observerMatrixM A C J L
  set N := observerMatrixN C L
  set f1 := f (observerEta H C K (xHat t) (y t))
  set f0 := f (H *ᵥ x t)
  have h1 : (observerDrift A G H C J K L f (z t) (y t) + (L * C) *ᵥ systemDrift A G H f (x t)) -
      systemDrift A G H f (x t) =
      M *ᵥ z t + (M * L + J) *ᵥ (C *ᵥ x t) + (N * G) *ᵥ f1 +
        (L * C) *ᵥ (A *ᵥ x t + G *ᵥ f0) - (A *ᵥ x t + G *ᵥ f0) := by
    rw [observerDrift_def, ← hxHat t ht, systemDrift_def]
    simp only [hy t ht, systemOutput_def, M, N, f1, f0]
  have h2 : errorDrift M N G (tildeF f (observerEta H C K (xHat t) (y t)) (H *ᵥ x t))
      (estimationError (xHat t) (x t)) =
      M *ᵥ (z t + L *ᵥ (C *ᵥ x t) - x t) + (N * G) *ᵥ (f1 - f0) := by
    rw [errorDrift_def, tildeF_def, estimationError_def]
    change M *ᵥ (xHat t - x t) + (N * G) *ᵥ (f1 - f0) = _
    rw [hxHat t ht, observerEstimate_def, hy t ht, systemOutput_def]
  rw [h1, h2]
  have hlin : (M * L + J) *ᵥ (C *ᵥ x t) + (L * C) *ᵥ (A *ᵥ x t) - A *ᵥ x t =
      M *ᵥ (L *ᵥ (C *ᵥ x t)) - M *ᵥ x t := by
    have hMdef : M = A - L * C * A - J * C := observerMatrixM_def A C J L
    conv_rhs => rhs; rw [hMdef]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec (C *ᵥ x t) M L, Matrix.sub_mulVec,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (x t) (L * C) A,
      ← Matrix.mulVec_mulVec (x t) J C]
    abel
  have hnonlin : (N * G) *ᵥ f1 + (L * C) *ᵥ (G *ᵥ f0) - G *ᵥ f0 = (N * G) *ᵥ (f1 - f0) := by
    rw [Matrix.mulVec_sub]
    have hNG : (N * G) *ᵥ f0 = G *ᵥ f0 - (L * C) *ᵥ (G *ᵥ f0) := by
      have hNdef : N = 1 - L * C := observerMatrixN_def C L
      rw [hNdef, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec f0 (L * C) G]
    rw [hNG]
    abel
  rw [Matrix.mulVec_add (L * C), Matrix.mulVec_sub M, Matrix.mulVec_add M]
  linear_combination hlin + hnonlin

/-- Every pair of system trajectory $(x, y)$ of \eqref{eq:sys} and observer trajectory
$(z, \hat{x})$ of \eqref{eq:obs} on $[0, \infty)$ produces an error trajectory
$\xi(t) = \hat{x}(t) - x(t)$ solving \eqref{eq:error} on $[0, \infty)$. -/
theorem isErrorTrajectory_of_system_and_observer [Fintype n_x] [DecidableEq n_x]
    [Fintype n_y] [Fintype n_f] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {f : (n_h → ℝ) → (n_f → ℝ)}
    {x z xHat : ℝ → n_x → ℝ} {y : ℝ → n_y → ℝ}
    (hsys : IsSystemTrajectory A G H C f x y)
    (hobs : IsObserverTrajectory A G H C J K L f y z xHat) :
    IsErrorTrajectory A G H C J K L f x (fun s ↦ estimationError (xHat s) (x s)) := by
  intro t ht
  have hd := hasDerivWithinAt_estimationError ht (hsys t ht).1 (fun s hs ↦ (hsys s hs).2)
    (hobs t ht).1 (fun s hs ↦ (hobs s hs).2)
  have heta : observerEta H C K (xHat t) (y t) =
      H *ᵥ x t + (H - K * C) *ᵥ estimationError (xHat t) (x t) := by
    rw [(hsys t ht).2, systemOutput_def, ← observerEta_sub_mulVec H C K (xHat t) (x t),
      add_sub_cancel]
  rwa [heta] at hd

/-- **Source Erratum 1 counterexample (`\label{eq:obs_state}`, `main_31Mar23.tex:178`)**:
even when $n_f = n_x$ (here `Fin 2`) and the plant is observable and asymptotically detectable,
the literal observer equation $\dot{z} = M z + (M L + J)y + N f(\eta)$ omitting the matrix factor
$G$ fails to yield the error dynamics $\dot{\xi} = M \xi + N G \tilde{f}(\eta, H x)$ whenever
$G \ne I$. -/
theorem literal_observerDrift_ne_errorDrift_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let G : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let J : Matrix (Fin 2) (Fin 2) ℝ := 0
    let K : Matrix (Fin 2) (Fin 2) ℝ := 0
    let L : Matrix (Fin 2) (Fin 2) ℝ := 0
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ fun _ ↦ 1
    let x₀ : Fin 2 → ℝ := 0
    let z₀ : Fin 2 → ℝ := 0
    let y₀ : Fin 2 → ℝ := systemOutput C x₀
    let xHat₀ : Fin 2 → ℝ := observerEstimate L z₀ y₀
    let η₀ : Fin 2 → ℝ := observerEta H C K xHat₀ y₀
    let M := observerMatrixM A C J L
    let N := observerMatrixN C L
    let literalObserverDrift := M *ᵥ z₀ + (M * L + J) *ᵥ y₀ + N *ᵥ f η₀
    Matrix.IsObservable A C ∧
      IsHautusDetectable A C ∧
      IsAsymptoticallyDetectableOn A G H C f univ ∧
      literalObserverDrift + (L * C) *ᵥ systemDrift A G H f x₀ - systemDrift A G H f x₀ ≠
        errorDrift M N G (tildeF f η₀ (H *ᵥ x₀)) (estimationError xHat₀ x₀) := by
  dsimp only
  have hobs : Matrix.IsObservable (-(1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    simpa using hv 0
  have hdet : IsAsymptoticallyDetectableOn (-(1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ _ ↦ (1 : ℝ)) univ := by
    intro x_a x_b y_a y_b ha hb _ hy
    have heq : ∀ t ≥ 0, x_a t - x_b t = 0 := by
      intro t ht
      have h1 := (ha t ht).2
      have h2 := (hb t ht).2
      have h3 := hy t ht
      rw [h1, h2, systemOutput_def, systemOutput_def, Matrix.one_mulVec, Matrix.one_mulVec] at h3
      rw [h3, sub_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [heq t ht, euclidNorm_zero]
  refine ⟨hobs, isHautusDetectable_of_isObservable hobs, hdet, ?_⟩
  intro h
  have h0 := congrFun h 0
  simp [observerMatrixM_def, observerMatrixN_def, observerEstimate_def, observerEta_def,
    systemOutput_def, systemDrift_def, errorDrift_def, tildeF_def, estimationError_def,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h0
  norm_num at h0

end ObserverFormAndError

section LyapunovLemma

variable {n_x n_f : Type*} [Fintype n_x] [Fintype n_f]

/-- Quadratic Lyapunov function $V(\xi) = \xi^\top P \xi$ (Section 5, proof of Theorem 4,
line 344). -/
def quadLyapunov (P : Matrix n_x n_x ℝ) (ξ : n_x → ℝ) : ℝ :=
  ξ ⬝ᵥ (P *ᵥ ξ)

/-- Definitional unfolding of `quadLyapunov`. -/
theorem quadLyapunov_def (P : Matrix n_x n_x ℝ) (ξ : n_x → ℝ) :
    quadLyapunov P ξ = ξ ⬝ᵥ (P *ᵥ ξ) := by rfl

private lemma transpose_eq_of_isHermitian {n : Type*} {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    Pᵀ = P := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP i) j

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.IsHermitian) (u v : n → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  calc
    u ⬝ᵥ (P *ᵥ v) = (u ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec u P v
    _ = (Pᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ u) ⬝ᵥ v := by rw [transpose_eq_of_isHermitian hP]
    _ = v ⬝ᵥ (P *ᵥ u) := dotProduct_comm _ _

/-- Time derivative of the quadratic Lyapunov function $V(\xi(t)) = \xi(t)^\top P \xi(t)$ within
a set `s` for a symmetric matrix $P$: $\dot{V}(t) = 2 \xi(t)^\top P \dot{\xi}(t)$. -/
theorem hasDerivWithinAt_quadLyapunov {P : Matrix n_x n_x ℝ} (hP : P.IsHermitian)
    {ξ : ℝ → n_x → ℝ} {ξ' : n_x → ℝ} {s : Set ℝ} {t : ℝ} (hξ : HasDerivWithinAt ξ ξ' s t) :
    HasDerivWithinAt (fun u ↦ quadLyapunov P (ξ u)) (2 * (ξ t ⬝ᵥ (P *ᵥ ξ'))) s t := by
  have hPξ : HasDerivWithinAt (fun u ↦ P *ᵥ ξ u) (P *ᵥ ξ') s t :=
    hasDerivWithinAt_mulVec P hξ
  rw [hasDerivWithinAt_pi] at hξ hPξ
  have hsum : HasDerivWithinAt (fun u ↦ ∑ i : n_x, ξ u i * (P *ᵥ ξ u) i)
      (∑ i : n_x, (ξ' i * (P *ᵥ ξ t) i + ξ t i * (P *ᵥ ξ') i)) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hξ i).mul (hPξ i)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i : n_x, ξ' i * (P *ᵥ ξ t) i) = ξ t ⬝ᵥ (P *ᵥ ξ') :=
    dotProduct_mulVec_symm hP ξ' (ξ t)
  have h2 : (∑ i : n_x, ξ t i * (P *ᵥ ξ') i) = ξ t ⬝ᵥ (P *ᵥ ξ') := rfl
  rw [h1, h2]
  ring

/-- Time derivative of $V(\xi(t)) = \xi(t)^\top P \xi(t)$ within a set `s` along the estimation
error equation $\dot{\xi} = M \xi + N G \tilde{f}$ (Section 5, line 350):
$$\dot{V} = \xi^\top (M^\top P + P M)\xi + 2 \xi^\top P N G \tilde{f}.$$ -/
theorem hasDerivWithinAt_quadLyapunov_error {M N P : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    (hP : P.IsHermitian) {ξ : ℝ → n_x → ℝ} {fTilde : n_f → ℝ} {s : Set ℝ} {t : ℝ}
    (hξ : HasDerivWithinAt ξ (errorDrift M N G fTilde (ξ t)) s t) :
    HasDerivWithinAt (fun u ↦ quadLyapunov P (ξ u))
      (ξ t ⬝ᵥ ((Mᵀ * P + P * M) *ᵥ ξ t) + 2 * (ξ t ⬝ᵥ ((P * N * G) *ᵥ fTilde))) s t := by
  refine (hasDerivWithinAt_quadLyapunov hP hξ).congr_deriv ?_
  rw [errorDrift_def, Matrix.mulVec_add, dotProduct_add, Matrix.add_mulVec, dotProduct_add]
  have h1 : ξ t ⬝ᵥ ((Mᵀ * P) *ᵥ ξ t) = ξ t ⬝ᵥ (P *ᵥ (M *ᵥ ξ t)) := by
    rw [← Matrix.mulVec_mulVec (ξ t) Mᵀ P, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
    exact dotProduct_mulVec_symm hP (M *ᵥ ξ t) (ξ t)
  have h2 : ξ t ⬝ᵥ ((P * M) *ᵥ ξ t) = ξ t ⬝ᵥ (P *ᵥ (M *ᵥ ξ t)) := by
    rw [Matrix.mulVec_mulVec]
  have h3 : ξ t ⬝ᵥ (P *ᵥ ((N * G) *ᵥ fTilde)) = ξ t ⬝ᵥ ((P * N * G) *ᵥ fTilde) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, h2, h3]
  ring

/-- **Lemma 1, Part 1 (`\label{lem:lyap}`, uniform global asymptotic stability, repaired)**:
if a Lyapunov function $V : \mathbb{R}^{n_x} \to \mathbb{R}$ satisfies
$\gamma_1 \|\xi\|_2^2 \le V(\xi) \le \gamma_2 \|\xi\|_2^2$ with $0 < \gamma_1 < \gamma_2$ and along
a trajectory $\xi : \mathbb{R} \to \mathbb{R}^{n_x}$ its time derivative within $[0, \infty)$
satisfies $\dot{V}(\xi(t)) \le -\gamma_3 \|\xi(t)\|_2^2$ with $\gamma_3 > 0$, then there exists a
canonical class-$\mathcal{KL}$ function $\beta$ (`ODE.IsClassKL β`) such that
$\|\xi(t)\|_2 \le \beta(\|\xi(0)\|_2, t)$ for all $t \ge 0$, and
$\lim_{t \to \infty} \|\xi(t)\|_2 = 0$. -/
theorem lyapunov_asymptotic_stability {V : (n_x → ℝ) → ℝ} {ξ : ℝ → n_x → ℝ}
    {V' : ℝ → ℝ} {γ₁ γ₂ γ₃ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ < γ₂) (hγ₃ : 0 < γ₃)
    (hbounds : ∀ v : n_x → ℝ, γ₁ * (euclidNorm v) ^ 2 ≤ V v ∧ V v ≤ γ₂ * (euclidNorm v) ^ 2)
    (hVd : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ V (ξ s)) (V' t) (Ici 0) t)
    (hdec : ∀ t ≥ 0, V' t ≤ -γ₃ * (euclidNorm (ξ t)) ^ 2) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      (∀ t ≥ 0, euclidNorm (ξ t) ≤ β (euclidNorm (ξ 0)) t) ∧
      Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ₁₂
  let c : ℝ := Real.sqrt (γ₂ / γ₁)
  let lam : ℝ := γ₃ / (2 * γ₂)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hγ₂ hγ₁)
  have hlam : 0 < lam := div_pos hγ₃ (by positivity)
  have hV_cont : ContinuousOn (fun s ↦ V (ξ s)) (Ici 0) :=
    fun t ht ↦ (hVd t ht).continuousWithinAt
  have hVd_within : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ V (ξ s)) (V' t) (Ici t) t :=
    fun t ht ↦ (hVd t ht).mono (Ici_subset_Ici.mpr ht)
  have hbound : ∀ t ≥ 0, euclidNorm (ξ t) ≤ c * euclidNorm (ξ 0) * Real.exp (-lam * t) := by
    intro t ht
    have hdecay := (ODE.quadraticLyapunov_exp_decay (p := fun s ↦ (WithLp.toLp 2 (ξ s) :
        EuclideanSpace ℝ n_x)) (V := fun s ↦ V (ξ s)) (V' := V') (a := 0)
      hγ₁ hγ₂ hγ₃.le hV_cont hVd_within (fun s _ ↦ (hbounds (ξ s)).1)
      (fun s _ ↦ (hbounds (ξ s)).2) (fun s hs ↦ hdec s hs) ht).2
    simpa [euclidNorm_def, c, lam] using hdecay
  have hKL : ODE.IsClassKL (fun r t ↦ c * r * Real.exp (-lam * t)) :=
    ODE.isClassKL_mul_exp hc hlam
  exact ⟨fun r t ↦ c * r * Real.exp (-lam * t), hKL, hbound,
    (tendsto_euclidNorm_zero_of_kl_bound hKL hbound).1⟩

/-- **Lemma 1, Part 2 (`\label{lem:lyap}`, uniform global exponential stability)**:
if a Lyapunov function $V : \mathbb{R}^{n_x} \to \mathbb{R}$ satisfies
$\gamma_1 \|\xi\|_2^2 \le V(\xi) \le \gamma_2 \|\xi\|_2^2$ with $0 < \gamma_1 < \gamma_2$ and along
a trajectory $\xi : \mathbb{R} \to \mathbb{R}^{n_x}$ its time derivative within $[0, \infty)$
satisfies $\dot{V}(\xi(t)) \le -\alpha V(\xi(t))$ for some $\alpha > 0$, then for
$c_0 = \sqrt{\gamma_2 / \gamma_1} > 0$ and $\lambda = \alpha / 2 > 0$, every $t \ge 0$ satisfies
$V(\xi(t)) \le V(\xi(0)) e^{-\alpha t}$, $\|\xi(t)\|_2 \le c_0 \|\xi(0)\|_2 e^{-\lambda t}$, and
$\lim_{t \to \infty} \|\xi(t)\|_2 = 0$. -/
theorem lyapunov_exponential_stability {V : (n_x → ℝ) → ℝ} {ξ : ℝ → n_x → ℝ}
    {V' : ℝ → ℝ} {γ₁ γ₂ α : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ < γ₂) (hα : 0 < α)
    (hbounds : ∀ v : n_x → ℝ, γ₁ * (euclidNorm v) ^ 2 ≤ V v ∧ V v ≤ γ₂ * (euclidNorm v) ^ 2)
    (hVd : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ V (ξ s)) (V' t) (Ici 0) t)
    (hdec : ∀ t ≥ 0, V' t ≤ -α * V (ξ t)) :
    (∀ t ≥ 0, V (ξ t) ≤ V (ξ 0) * Real.exp (-α * t)) ∧
      (∀ t ≥ 0, euclidNorm (ξ t) ≤
        Real.sqrt (γ₂ / γ₁) * euclidNorm (ξ 0) * Real.exp (-(α / 2) * t)) ∧
      Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ₁₂
  have hV_cont : ContinuousOn (fun s ↦ V (ξ s)) (Ici 0) :=
    fun t ht ↦ (hVd t ht).continuousWithinAt
  have hVd_within : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ V (ξ s)) (V' t) (Ici t) t :=
    fun t ht ↦ (hVd t ht).mono (Ici_subset_Ici.mpr ht)
  have hVt : ∀ t ≥ 0, V (ξ t) ≤ V (ξ 0) * Real.exp (-α * t) := by
    intro t ht
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hVd_within
      (fun s hs ↦ hdec s hs) ht
  have hnorm : ∀ t ≥ 0, euclidNorm (ξ t) ≤
      Real.sqrt (γ₂ / γ₁) * euclidNorm (ξ 0) * Real.exp (-(α / 2) * t) := by
    intro t ht
    have hξ0 : 0 ≤ euclidNorm (ξ 0) := euclidNorm_nonneg (ξ 0)
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : γ₁ * (euclidNorm (ξ t)) ^ 2 ≤
        γ₂ * (euclidNorm (ξ 0)) ^ 2 * Real.exp (-α * t) :=
      (hbounds (ξ t)).1.trans ((hVt t ht).trans
        (mul_le_mul_of_nonneg_right (hbounds (ξ 0)).2 (Real.exp_pos _).le))
    have h2 : (euclidNorm (ξ t)) ^ 2 ≤
        (γ₂ / γ₁) * (euclidNorm (ξ 0)) ^ 2 * Real.exp (-α * t) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hγ₁]
      linarith
    have hsq_exp : (Real.exp (-(α / 2) * t)) ^ 2 = Real.exp (-α * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc
      (euclidNorm (ξ t)) ^ 2 ≤ (γ₂ / γ₁) * (euclidNorm (ξ 0)) ^ 2 * Real.exp (-α * t) := h2
      _ = (Real.sqrt (γ₂ / γ₁) * euclidNorm (ξ 0) * Real.exp (-(α / 2) * t)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hγ₂ hγ₁).le, hsq_exp]
  have hKL : ODE.IsClassKL (fun r t ↦ Real.sqrt (γ₂ / γ₁) * r * Real.exp (-(α / 2) * t)) :=
    ODE.isClassKL_mul_exp (Real.sqrt_pos.mpr (div_pos hγ₂ hγ₁)) (half_pos hα)
  exact ⟨hVt, hnorm, (tendsto_euclidNorm_zero_of_kl_bound hKL hnorm).1⟩

/-- **Source Erratum 2 counterexample (Lemma 1, `main_31Mar23.tex:206–216`)**:
on a concrete 2-dimensional observable and asymptotically detectable plant
$\dot{x}_1 = x_1$, $\dot{x}_2 = -x_2 - x_2 / (1 + x_1^2)$, $y = x$, with observer gains $L = 0$,
$K = 0$, $J = \mathrm{diag}(2, -1)$, the Lyapunov function $V(\xi) = \|\xi\|_2^2$ satisfies
Lemma 1(i) with $\gamma_1 = 1/2 < 2 = \gamma_2$ and literal pointwise negativity Lemma 1(ii)
$\dot{V}(\xi(t)) < 0$ for all $t \ge 0$ along the exact coupled trajectory
$x(t) = (e^t, 0)$, $\xi(t) = (0, \sqrt{(1 + e^{-2t})/2})$, yet $\|\xi(t)\|_2 \ge 1/\sqrt{2}$ for
all $t \ge 0$, so $\xi(t) \not\to 0$ and no class-$\mathcal{KL}$ bound holds. -/
theorem lyapunov_strict_neg_not_asymptotically_stable_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -1]
    let K : Matrix (Fin 2) (Fin 2) ℝ := 0
    let L : Matrix (Fin 2) (Fin 2) ℝ := 0
    let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ -(u 1 / (1 + (u 0) ^ 2))
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp t, 0]
    let y : ℝ → Fin 2 → ℝ := fun t ↦ systemOutput C (x t)
    let ξ : ℝ → Fin 2 → ℝ := fun t ↦ ![0, Real.sqrt ((1 + Real.exp (-2 * t)) / 2)]
    let z : ℝ → Fin 2 → ℝ := fun t ↦ x t + ξ t
    let V : (Fin 2 → ℝ) → ℝ := fun v ↦ (euclidNorm v) ^ 2
    Matrix.IsObservable A C ∧
      IsHautusDetectable A C ∧
      IsAsymptoticallyDetectableOn A G H C f univ ∧
      IsSystemTrajectory A G H C f x y ∧
      IsObserverTrajectory A G H C J K L f y z z ∧
      IsErrorTrajectory A G H C J K L f x ξ ∧
      (∀ v : Fin 2 → ℝ, (1 / 2 : ℝ) * (euclidNorm v) ^ 2 ≤ V v ∧
        V v ≤ (2 : ℝ) * (euclidNorm v) ^ 2) ∧
      (∀ t ≥ 0, ∃ V' : ℝ, HasDerivWithinAt (fun s ↦ V (ξ s)) V' (Ici 0) t ∧ V' < 0) ∧
      ¬ Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) ∧
      ¬ ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ t ≥ 0, euclidNorm (ξ t) ≤ β (euclidNorm (ξ 0)) t := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  set G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  set H : Matrix (Fin 2) (Fin 2) ℝ := 1
  set C : Matrix (Fin 2) (Fin 2) ℝ := 1
  set J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -1]
  set K : Matrix (Fin 2) (Fin 2) ℝ := 0
  set L : Matrix (Fin 2) (Fin 2) ℝ := 0
  set f : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ -(u 1 / (1 + (u 0) ^ 2))
  set x : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp t, 0]
  set y : ℝ → Fin 2 → ℝ := fun t ↦ systemOutput C (x t)
  set ξ : ℝ → Fin 2 → ℝ := fun t ↦ ![0, Real.sqrt ((1 + Real.exp (-2 * t)) / 2)]
  set z : ℝ → Fin 2 → ℝ := fun t ↦ x t + ξ t
  set V : (Fin 2 → ℝ) → ℝ := fun v ↦ (euclidNorm v) ^ 2
  have hobs : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    simpa [C] using hv 0
  have hdet : IsAsymptoticallyDetectableOn A G H C f univ := by
    intro x_a x_b y_a y_b ha hb _ hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h3 := hy t ht
    rw [(ha t ht).2, (hb t ht).2, systemOutput_def, systemOutput_def,
      Matrix.one_mulVec, Matrix.one_mulVec] at h3
    rw [h3, sub_self, euclidNorm_zero]
  have hpos : ∀ t : ℝ, 0 < (1 + Real.exp (-2 * t)) / 2 := fun t ↦ by positivity
  have hξ2_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ Real.sqrt ((1 + Real.exp (-2 * s)) / 2))
        (-(Real.sqrt ((1 + Real.exp (-2 * t)) / 2) / (1 + (Real.exp t) ^ 2))) t := by
    intro t
    have hinner : HasDerivAt (fun s ↦ (1 + Real.exp (-2 * s)) / 2)
        ((-Real.exp (-2 * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      have h2 := h1.exp.const_add (1 : ℝ)
      have h3 := h2.div_const (2 : ℝ)
      refine h3.congr_deriv ?_
      ring
    have hsq : HasDerivAt (fun s ↦ Real.sqrt ((1 + Real.exp (-2 * s)) / 2))
        ((-Real.exp (-2 * t)) * (1 / 2 : ℝ) * ((1 + Real.exp (-2 * t)) / 2) ^ ((1 / 2 : ℝ) - 1))
        t := by
      have hr := hinner.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (hpos t).ne')
      simpa [Real.sqrt_eq_rpow] using hr
    refine hsq.congr_deriv ?_
    have hsr : 0 < Real.sqrt ((1 + Real.exp (-2 * t)) / 2) := Real.sqrt_pos.mpr (hpos t)
    have hrpow : ((1 + Real.exp (-2 * t)) / 2) ^ ((1 / 2 : ℝ) - 1) =
        (Real.sqrt ((1 + Real.exp (-2 * t)) / 2))⁻¹ := by
      have hexp : ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) := by ring
      rw [hexp, Real.rpow_neg (hpos t).le, ← Real.sqrt_eq_rpow]
    have hexp_mul : Real.exp (-2 * t) * (Real.exp t) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      have : -2 * t + (t + t) = 0 := by ring
      rw [this, Real.exp_zero]
    have hsq_eq : (Real.sqrt ((1 + Real.exp (-2 * t)) / 2)) ^ 2 = (1 + Real.exp (-2 * t)) / 2 :=
      Real.sq_sqrt (hpos t).le
    have hden1 : 2 * Real.sqrt ((1 + Real.exp (-2 * t)) / 2) ≠ 0 := by positivity
    have hden2 : 1 + (Real.exp t) ^ 2 ≠ 0 := by positivity
    rw [hrpow]
    have hprod : (-Real.exp (-2 * t)) * (1 / 2 : ℝ) * (Real.sqrt ((1 + Real.exp (-2 * t)) / 2))⁻¹ =
        -(Real.exp (-2 * t)) / (2 * Real.sqrt ((1 + Real.exp (-2 * t)) / 2)) := by
      field_simp
    rw [hprod, div_eq_iff hden1]
    have hkey : (-(Real.sqrt ((1 + Real.exp (-2 * t)) / 2) / (1 + (Real.exp t) ^ 2))) *
        (2 * Real.sqrt ((1 + Real.exp (-2 * t)) / 2)) =
        -(2 * (Real.sqrt ((1 + Real.exp (-2 * t)) / 2)) ^ 2) / (1 + (Real.exp t) ^ 2) := by
      ring
    rw [hkey, hsq_eq, eq_div_iff hden2]
    nlinarith [hexp_mul]
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (systemDrift A G H f (x t)) t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have hd : HasDerivAt (fun s ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
      refine hd.congr_deriv ?_
      simp [systemDrift_def, A, G, H, f, x, Matrix.mulVec, dotProduct]
    · have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
      refine hd.congr_deriv ?_
      simp [systemDrift_def, A, G, H, f, x, Matrix.mulVec, dotProduct]
  have hsys : IsSystemTrajectory A G H C f x y :=
    fun t _ ↦ ⟨(hx_deriv t).hasDerivWithinAt, rfl⟩
  have hξ_deriv : ∀ t : ℝ,
      HasDerivAt ξ (errorDrift (observerMatrixM A C J L) (observerMatrixN C L) G
        (tildeF f (H *ᵥ x t + (H - K * C) *ᵥ ξ t) (H *ᵥ x t)) (ξ t)) t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
      refine hd.congr_deriv ?_
      simp [errorDrift_def, observerMatrixM_def, observerMatrixN_def, tildeF_def,
        A, G, H, C, J, K, L, f, x, ξ, Matrix.mulVec, dotProduct]
    · refine (hξ2_deriv t).congr_deriv ?_
      simp [errorDrift_def, observerMatrixM_def, observerMatrixN_def, tildeF_def,
        A, G, H, C, J, K, L, f, x, ξ, Matrix.mulVec, dotProduct]
  have herr : IsErrorTrajectory A G H C J K L f x ξ :=
    fun t _ ↦ (hξ_deriv t).hasDerivWithinAt
  have hobs_traj : IsObserverTrajectory A G H C J K L f y z z := by
    intro t _
    refine ⟨?_, by simp [observerEstimate_def, L]⟩
    have hz_d : HasDerivAt z
        (systemDrift A G H f (x t) +
          errorDrift (observerMatrixM A C J L) (observerMatrixN C L) G
            (tildeF f (H *ᵥ x t + (H - K * C) *ᵥ ξ t) (H *ᵥ x t)) (ξ t)) t :=
      (hx_deriv t).add (hξ_deriv t)
    refine hz_d.hasDerivWithinAt.congr_deriv ?_
    have hM : observerMatrixM A C J L = A - J := by simp [observerMatrixM_def, C, L]
    have hN : observerMatrixN C L = 1 := by simp [observerMatrixN_def, L]
    simp only [observerDrift_def, systemDrift_def, errorDrift_def, observerEstimate_def,
      observerEta_def, systemOutput_def, tildeF_def, hM, hN, C, H, K, L, y, z,
      Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      sub_zero, add_zero, zero_add, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.mulVec_sub]
    abel
  have hV_eq : ∀ t : ℝ, V (ξ t) = (1 + Real.exp (-2 * t)) / 2 := by
    intro t
    simp only [V, euclidNorm_sq, dotProduct, Fin.sum_univ_two, ξ, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add]
    rw [← sq, Real.sq_sqrt (hpos t).le]
  have hV_neg : ∀ t ≥ 0, ∃ V' : ℝ, HasDerivWithinAt (fun s ↦ V (ξ s)) V' (Ici 0) t ∧ V' < 0 := by
    intro t _
    refine ⟨-Real.exp (-2 * t), ?_, neg_lt_zero.mpr (Real.exp_pos _)⟩
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have h3 : HasDerivAt (fun s ↦ (1 + Real.exp (-2 * s)) / 2) (-Real.exp (-2 * t)) t := by
      refine ((h1.exp.const_add (1 : ℝ)).div_const (2 : ℝ)).congr_deriv ?_
      ring
    have heq : (fun s ↦ V (ξ s)) = fun s ↦ (1 + Real.exp (-2 * s)) / 2 := funext hV_eq
    rw [heq]
    exact h3.hasDerivWithinAt
  have hnorm_ge : ∀ t : ℝ, Real.sqrt (1 / 2) ≤ euclidNorm (ξ t) := by
    intro t
    refine le_of_sq_le_sq ?_ (euclidNorm_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hv := hV_eq t
    dsimp only [V] at hv
    rw [hv]
    linarith [Real.exp_pos (-2 * t)]
  have hnot_lim : ¬ Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) := by
    intro hlim
    have hge : Real.sqrt (1 / 2) ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall hnorm_ge)
    have hgt : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hnot_kl : ¬ ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ t ≥ 0, euclidNorm (ξ t) ≤ β (euclidNorm (ξ 0)) t := by
    rintro ⟨β, hβ, hbound⟩
    exact hnot_lim (tendsto_euclidNorm_zero_of_kl_bound hβ hbound).1
  refine ⟨hobs, isHautusDetectable_of_isObservable hobs, hdet, hsys, hobs_traj, herr,
    fun v ↦ ⟨by nlinarith [euclidNorm_nonneg v], by nlinarith [euclidNorm_nonneg v]⟩,
    hV_neg, hnot_lim, hnot_kl⟩

end LyapunovLemma

end Papers.arxiv_2304_03687
