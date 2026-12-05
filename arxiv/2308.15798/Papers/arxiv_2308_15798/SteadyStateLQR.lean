module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Midhun T. Augustine, "A Note on Linear
   Quadratic Regulator and Kalman Filter", arXiv:2308.15798, https://arxiv.org/abs/2308.15798.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Probability.LinearQuadraticGaussian.Basic

import PaperLib.Optimization.Control.Controllability.Gramian
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Steady-State LQR, Algebraic Riccati Equation, and Deterministic Luenberger Observer

Formalization of Section 2.2 (LQR in steady state) and Section 3 (deterministic Luenberger
observer) of Midhun T. Augustine, *"A Note on Linear Quadratic Regulator and Kalman Filter"*
(`arXiv:2308.15798`), built on canonical `Matrix` LQR, DARE, controllability, and observability
carriers under standard Lean axioms:

1. **Steady-state LTI LQR and Algebraic Riccati Equation (DARE)**:
   equivalence of the Joseph-form DARE and `Matrix.riccatiStep` (`dare_joseph_eq_riccatiStep`),
   observability of `(A, Q^{1/2})` for positive definite `Q` via `CFC.sqrt`
   (`isObservable_sqrt_of_posDef`), existence, uniqueness, positive definiteness, and
   value-iteration convergence of the stabilizing DARE solution under controllability and
   `Q > 0`, `R > 0` (`existsUnique_steadyStateLQR_of_controllable_posDef`) as well as under
   stabilizability and detectability (`existsUnique_steadyStateLQR_of_stabilizable_detectable`),
   and infinite-horizon cost optimality and feedback uniqueness (`infiniteHorizonLQR_optimal_iff`).
2. **Transient-period horizon equivalence and gain-perturbation sensitivity**:
   constant-gain closed-loop trajectories `fixedGainTrajectory` and costs `fixedGainFiniteCost`,
   exact finite-horizon cost equality when the backward Riccati gain settles before the state
   transient decays (`optimalLqr_eq_fixedGain_of_transient_settled`), and a quadratic $\varepsilon$-
   sensitivity bound when the gain error satisfies `‖K_k - K‖ ≤ ε` (`fixedGainFiniteCost_sub_le`).
3. **Concrete $2 \times 2$ LTI LQR benchmark**:
   the system `(exampleLqrA, exampleLqrB, exampleLqrQ, exampleLqrR, exampleLqrX0)` with verified
   controllability (`isControllable_exampleLqr`), positive definiteness, unique stabilizing DARE
   solution (`existsUnique_steadyStateLQR_exampleLqr`), and infinite-horizon optimal cost.
4. **Deterministic Luenberger observer**:
   observer recursion `luenbergerObserverTrajectory`, noiseless estimation error decay
   `luenbergerError_eq_pow_mulVec` and asymptotic convergence `luenbergerObserver_tendsto_zero`,
   observability–controllability duality `luenbergerObserver_duality_controllable`, and disturbed /
   noisy error dynamics `luenbergerError_disturbed_succ`.
-/

public section

open Filter
open scoped Topology Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2308_15798

section PrivateHelpers

open scoped Classical Matrix.Norms.L2Operator in
private lemma cfc_sqrt_isSymm {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    (CFC.sqrt Q).IsSymm :=
  (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Q)).isHermitian.isSymm

open scoped Classical Matrix.Norms.L2Operator in
private lemma cfc_sqrt_transpose_mul_self {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
  conv_lhs => rw [(cfc_sqrt_isSymm Q).eq]
  conv_rhs => rw [← hQ.sqrt_mul_transpose_sqrt, (cfc_sqrt_isSymm Q).eq]

private lemma closedLoop_step_eq {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (v : n → ℝ) :
    A *ᵥ v + B *ᵥ (-(K *ᵥ v)) = (A - B * K) *ᵥ v := by
  rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]

private lemma tendsto_pow_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSchurStable) (v : n → ℝ) :
    Tendsto (fun k : ℕ ↦ (M ^ k) *ᵥ v) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Matrix.zero_mulVec] using
    ((by fun_prop : Continuous fun X : Matrix n n ℝ ↦ X *ᵥ v).tendsto 0).comp
      (Matrix.isSchurStable_iff.mp hM)

private lemma l2Norm_mulVec_le_frobenius {n m : Type*} [Fintype n] [Fintype m]
    (E : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (E *ᵥ x)‖ ≤ ‖E‖ * ‖WithLp.toLp 2 x‖ := by
  have hcol : E * Matrix.replicateCol Unit x = Matrix.replicateCol Unit (E *ᵥ x) := by
    ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  calc ‖WithLp.toLp 2 (E *ᵥ x)‖
      = ‖Matrix.replicateCol Unit (E *ᵥ x)‖ := (Matrix.frobenius_norm_replicateCol _).symm
    _ = ‖E * Matrix.replicateCol Unit x‖ := by rw [hcol]
    _ ≤ ‖E‖ * ‖Matrix.replicateCol Unit x‖ := Matrix.frobenius_norm_mul E _
    _ = ‖E‖ * ‖WithLp.toLp 2 x‖ := by rw [Matrix.frobenius_norm_replicateCol]

private lemma dotProduct_mulVec_le_frobenius_mul_dotProduct {m : Type*} [Fintype m]
    (S : Matrix m m ℝ) (v : m → ℝ) :
    v ⬝ᵥ (S *ᵥ v) ≤ ‖S‖ * (v ⬝ᵥ v) := by
  let w : EuclideanSpace ℝ m := WithLp.toLp 2 v
  let wS : EuclideanSpace ℝ m := WithLp.toLp 2 (S *ᵥ v)
  have hinner : v ⬝ᵥ (S *ᵥ v) = @inner ℝ (EuclideanSpace ℝ m) _ w wS := by
    simp [w, wS, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hnorm_sq : ‖w‖ ^ 2 = v ⬝ᵥ v := by
    simpa [w, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq w
  rw [hinner]
  calc @inner ℝ (EuclideanSpace ℝ m) _ w wS
      ≤ ‖w‖ * ‖wS‖ := real_inner_le_norm w wS
    _ ≤ ‖w‖ * (‖S‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (l2Norm_mulVec_le_frobenius S v) (norm_nonneg w)
    _ = ‖S‖ * ‖w‖ ^ 2 := by ring
    _ = ‖S‖ * (v ⬝ᵥ v) := by rw [hnorm_sq]

private lemma dotProduct_mulVec_self_le_frobenius_sq {n m : Type*} [Fintype n] [Fintype m]
    (E : Matrix m n ℝ) (x : n → ℝ) :
    (E *ᵥ x) ⬝ᵥ (E *ᵥ x) ≤ ‖E‖ ^ 2 * (x ⬝ᵥ x) := by
  let vx : EuclideanSpace ℝ n := WithLp.toLp 2 x
  let vy : EuclideanSpace ℝ m := WithLp.toLp 2 (E *ᵥ x)
  have hnx : ‖vx‖ ^ 2 = x ⬝ᵥ x := by
    simpa [vx, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq vx
  have hny : ‖vy‖ ^ 2 = (E *ᵥ x) ⬝ᵥ (E *ᵥ x) := by
    simpa [vy, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq vy
  have hsq : ‖vy‖ ^ 2 ≤ (‖E‖ * ‖vx‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg vy) (l2Norm_mulVec_le_frobenius E x) 2
  rw [hny, mul_pow, hnx] at hsq
  exact hsq

end PrivateHelpers

/-! ### Section 1: Steady-state LTI LQR and Discrete Algebraic Riccati Equation -/

section SteadyStateDARE

/-- Equivalence between the Joseph-form discrete algebraic Riccati equation (DARE)
$P = Q + K^\top R K + (A - B K)^\top P (A - B K)$ with $K = (R + B^\top P B)^{-1} B^\top P A$
and the Riccati fixed-point equation $\mathcal{T}_{A, B, Q, R}(P) = P$. -/
theorem dare_joseph_eq_riccatiStep {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (let K := Matrix.lqrGain A B R P
     P = Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K)) ↔
      Matrix.riccatiStep A B Q R P = P := by
  dsimp only
  rw [← Matrix.riccatiStep_eq_joseph A B hQ hR hP, eq_comm]

section ObservableAndExistence

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- For positive definite $Q \succ 0$, the symmetric square root $C = Q^{1/2}$ (`CFC.sqrt Q`)
satisfies $C^\top C = Q$ and makes $(A, C)$ observable for any state matrix $A$. -/
theorem isObservable_sqrt_of_posDef (A : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q ∧ Matrix.IsObservable A (CFC.sqrt Q) := by
  have hCTC : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := cfc_sqrt_transpose_mul_self hQ.posSemidef
  refine ⟨hCTC, Matrix.isObservable_iff_forall_eq_zero.mpr fun x hx ↦ ?_⟩
  have hx0 : CFC.sqrt Q *ᵥ x = 0 := by simpa using hx 0
  have hQx : Q *ᵥ x = 0 := by
    rw [← hCTC, ← Matrix.mulVec_mulVec, hx0, Matrix.mulVec_zero]
  exact hQ.mulVec_injective (by simpa using hQx)

/-- **Steady-state LTI LQR under controllability and $Q \succ 0, R \succ 0$**: if $(A, B)$ is
controllable and $Q \succ 0, R \succ 0$, then:
1. There exists a unique stabilizing DARE solution $P$.
2. $P$ is strictly positive definite ($P \succ 0$).
3. Zero-initialized Riccati iteration `Matrix.riccatiIter A B Q R 0` converges entrywise to $P$.
4. $P$ satisfies the Joseph DARE with $K = \mathrm{lqrGain}(A, B, R, P)$ and $A - B K$ is Schur
   stable. -/
theorem existsUnique_steadyStateLQR_of_controllable_posDef (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hctrl : Matrix.IsControllable A B) (hQ : Q.PosDef) (hR : R.PosDef) :
    (∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R P) ∧
      let P := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
      let K := Matrix.lqrGain A B R P
      Matrix.IsStabilizingDARE A B Q R P ∧
        P.PosDef ∧
        Tendsto (Matrix.riccatiIter A B Q R 0) atTop (𝓝 P) ∧
        P = Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) ∧
        (A - B * K).IsSchurStable := by
  obtain ⟨hCTC, hobs⟩ := isObservable_sqrt_of_posDef A hQ
  have hstab : Matrix.IsStabilizable A B := hctrl.isStabilizable
  have hdet : Matrix.IsDetectable A (CFC.sqrt Q) := hobs.isDetectable
  have huniq : ∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R P := by
    simpa only [hCTC] using Matrix.existsUnique_isStabilizingDARE hR hstab hdet
  have hdare : Matrix.IsStabilizingDARE A B Q R
      (Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)) := by
    simpa only [hCTC] using Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hstab hdet
  have hpos : (Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)).PosDef := by
    simpa only [hCTC] using Matrix.posDef_loewnerLim_riccatiIter_of_isObservable hR hstab hobs
  have hlim : Tendsto (Matrix.riccatiIter A B Q R 0) atTop
      (𝓝 (Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0))) :=
    Matrix.tendsto_riccatiIter_zero hQ.posSemidef hR hstab
  obtain ⟨-, hricc, hschur⟩ := Matrix.isStabilizingDARE_iff.mp hdare
  have hjoseph := (dare_joseph_eq_riccatiStep A B hQ.posSemidef hR hpos.posSemidef).mpr hricc
  exact ⟨huniq, hdare, hpos, hlim, hjoseph, hschur⟩

/-- **Steady-state LTI LQR under stabilizability and detectability**: if $(A, B)$ is stabilizable,
$(A, C)$ is detectable, $Q = C^\top C$, and $R \succ 0$, then there exists a unique stabilizing
DARE solution $P = \mathrm{loewnerLim}(\mathrm{riccatiIter}\ A\ B\ Q\ R\ 0)$, zero-initialized
Riccati iteration converges to $P$, $P$ satisfies the Joseph DARE, and $A - B K$ is Schur
stable. -/
theorem existsUnique_steadyStateLQR_of_stabilizable_detectable [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A C) :
    let Q := Cᵀ * C
    (∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R P) ∧
      let P := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
      let K := Matrix.lqrGain A B R P
      Matrix.IsStabilizingDARE A B Q R P ∧
        Tendsto (Matrix.riccatiIter A B Q R 0) atTop (𝓝 P) ∧
        P = Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) ∧
        (A - B * K).IsSchurStable := by
  dsimp only
  have hQ : (Cᵀ * C).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self C
  have huniq := Matrix.existsUnique_isStabilizingDARE hR hstab hdet
  have hdare := Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hstab hdet
  have hlim := Matrix.tendsto_riccatiIter_zero hQ hR hstab
  obtain ⟨hP_psd, hricc, hschur⟩ := Matrix.isStabilizingDARE_iff.mp hdare
  have hjoseph := (dare_joseph_eq_riccatiStep A B hQ hR hP_psd).mpr hricc
  exact ⟨huniq, hdare, hlim, hjoseph, hschur⟩

/-- Square-root corollary of `existsUnique_steadyStateLQR_of_stabilizable_detectable`: when
$Q \succeq 0$, $(A, B)$ is stabilizable, and $(A, Q^{1/2})$ is detectable, the stabilizing DARE
solution exists uniquely and is attained as the limit of zero-initialized Riccati iteration. -/
theorem existsUnique_steadyStateLQR_of_stabilizable_detectable_sqrt
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    (∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R P) ∧
      let P := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
      Matrix.IsStabilizingDARE A B Q R P ∧
        Tendsto (Matrix.riccatiIter A B Q R 0) atTop (𝓝 P) := by
  have hCTC := cfc_sqrt_transpose_mul_self hQ
  obtain ⟨huniq, hdare, hlim, -, -⟩ :=
    existsUnique_steadyStateLQR_of_stabilizable_detectable A B (CFC.sqrt Q) hR hstab hdet
  rw [hCTC] at huniq hdare hlim
  exact ⟨huniq, hdare, hlim⟩

/-- **Infinite-horizon LQR optimality lower bound**: for any stabilizing DARE solution $P$,
any admissible control $u$ driving the state to $0$ with summable quadratic cost satisfies
$x_0^\top P x_0 \le \sum_{k=0}^\infty (x_k^\top Q x_k + u_k^\top R u_k)$. -/
theorem infiniteHorizonLQR_le_tsum_stageCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (hx_lim : Tendsto (Matrix.controlTrajectory A B x₀ u) atTop (𝓝 0))
    (hsum : Summable (fun k : ℕ ↦
      Matrix.controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
        u k ⬝ᵥ (R *ᵥ u k))) :
    x₀ ⬝ᵥ (P *ᵥ x₀) ≤
      ∑' k : ℕ,
        (Matrix.controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
          u k ⬝ᵥ (R *ᵥ u k)) :=
  Matrix.le_tsum_stageCost_of_isStabilizingDARE hR hP hx_lim hsum

/-- **Infinite-horizon LQR optimality and uniqueness**: among admissible controls driving the state
to $0$ with summable stage cost, the infinite-horizon cost attains the optimal value
$x_0^\top P x_0$ if and only if $u_k = -K (A - B K)^k x_0$ for all $k \in \mathbb{N}$, where
$K = (R + B^\top P B)^{-1} B^\top P A$. -/
theorem infiniteHorizonLQR_optimal_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (hx_lim : Tendsto (Matrix.controlTrajectory A B x₀ u) atTop (𝓝 0))
    (hsum : Summable (fun k : ℕ ↦
      Matrix.controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
        u k ⬝ᵥ (R *ᵥ u k))) :
    (∑' k : ℕ,
        (Matrix.controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
          u k ⬝ᵥ (R *ᵥ u k))) = x₀ ⬝ᵥ (P *ᵥ x₀) ↔
      ∀ k : ℕ, u k = -(Matrix.lqrGain A B R P *ᵥ (((A - B * Matrix.lqrGain A B R P) ^ k) *ᵥ x₀)) :=
  Matrix.tsum_stageCost_eq_iff_of_isStabilizingDARE hQ hR hP hx_lim hsum

end ObservableAndExistence

end SteadyStateDARE

/-! ### Section 2: Transient-period horizon equivalence and gain-perturbation sensitivity -/

section TransientHorizonEquivalence

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Closed-loop state trajectory under constant state-feedback gain $K$:
$x_k = (A - B K)^k x_0$. -/
@[expose] def fixedGainTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (k : ℕ) : n → ℝ :=
  ((A - B * K) ^ k) *ᵥ x₀

/-- Definitional formula for `fixedGainTrajectory`. -/
theorem fixedGainTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (k : ℕ) :
    fixedGainTrajectory A B K x₀ k = ((A - B * K) ^ k) *ᵥ x₀ := rfl

/-- At time step $0$, `fixedGainTrajectory` equals the initial state $x_0$. -/
@[simp, grind =]
lemma fixedGainTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) :
    fixedGainTrajectory A B K x₀ 0 = x₀ := by
  simp [fixedGainTrajectory]

/-- One-step recursion for `fixedGainTrajectory`:
$x_{k+1} = (A - B K) x_k$. -/
@[simp, grind =]
lemma fixedGainTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (k : ℕ) :
    fixedGainTrajectory A B K x₀ (k + 1) = (A - B * K) *ᵥ fixedGainTrajectory A B K x₀ k := by
  simp [fixedGainTrajectory, pow_succ', Matrix.mulVec_mulVec]

/-- Along the constant-gain feedback control $u_k = -K (A - B K)^k x_0$,
`Matrix.controlTrajectory` coincides with `fixedGainTrajectory`. -/
theorem controlTrajectory_fixedGain_eq
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    Matrix.controlTrajectory A B x₀ (fun j ↦ -(K *ᵥ fixedGainTrajectory A B K x₀ j)) k =
      fixedGainTrajectory A B K x₀ k :=
  Matrix.controlTrajectory_closedLoop_feedback A B K x₀ k

/-- $N$-step finite-horizon quadratic cost $J_N(K)$ under constant state-feedback control
$u_k = -K x_k$. -/
@[expose] def fixedGainFiniteCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (K : Matrix m n ℝ) (x₀ : n → ℝ) : ℝ :=
  Matrix.lqrFiniteCost A B Q R QN N x₀ (fun k ↦ -(K *ᵥ fixedGainTrajectory A B K x₀ k))

/-- Definitional formula for `fixedGainFiniteCost`. -/
theorem fixedGainFiniteCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (K : Matrix m n ℝ) (x₀ : n → ℝ) :
    fixedGainFiniteCost A B Q R QN N K x₀ =
      Matrix.lqrFiniteCost A B Q R QN N x₀ (fun k ↦ -(K *ᵥ fixedGainTrajectory A B K x₀ k)) :=
  rfl

/-- Explicit sum representation of `fixedGainFiniteCost` along `fixedGainTrajectory`. -/
theorem fixedGainFiniteCost_eq_sum (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (K : Matrix m n ℝ) (x₀ : n → ℝ) :
    fixedGainFiniteCost A B Q R QN N K x₀ =
      (∑ k ∈ Finset.range N,
        (fixedGainTrajectory A B K x₀ k ⬝ᵥ (Q *ᵥ fixedGainTrajectory A B K x₀ k) +
          (-(K *ᵥ fixedGainTrajectory A B K x₀ k)) ⬝ᵥ
            (R *ᵥ (-(K *ᵥ fixedGainTrajectory A B K x₀ k))))) +
        fixedGainTrajectory A B K x₀ N ⬝ᵥ (QN *ᵥ fixedGainTrajectory A B K x₀ N) := by
  rw [fixedGainFiniteCost_def, Matrix.lqrFiniteCost_def]
  simp_rw [controlTrajectory_fixedGain_eq]

/-- **Transient-period horizon equivalence**: if the state transient decays by step $k_x$
($x_k^K = 0$ for all $k \ge k_x$), the backward Riccati gain settles to $K$ on $0 \le k \le k_K$,
and $k_x \le k_K + 1$ with $k_K < N$, then the time-varying optimal finite-horizon LQR trajectory
and total cost coincide identically with the constant-gain trajectory and cost $J_N(K)$. -/
theorem optimalLqr_eq_fixedGain_of_transient_settled [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N k_x k_K : ℕ) (K : Matrix m n ℝ) (x₀ : n → ℝ)
    (hk_order : k_x ≤ k_K + 1) (hkK_lt : k_K < N)
    (hK_settled : ∀ k ≤ k_K,
      Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1 - k)) = K)
    (hx_settled : ∀ k ≥ k_x, fixedGainTrajectory A B K x₀ k = 0) :
    (∀ k ≤ N, Matrix.lqrOptimalTrajectory A B Q R QN N x₀ k =
      fixedGainTrajectory A B K x₀ k) ∧
      Matrix.lqrFiniteCost A B Q R QN N x₀ (Matrix.lqrOptimalControl A B Q R QN N x₀) =
        fixedGainFiniteCost A B Q R QN N K x₀ := by
  have htraj : ∀ k ≤ N,
      Matrix.lqrOptimalTrajectory A B Q R QN N x₀ k = fixedGainTrajectory A B K x₀ k := by
    intro k hkN
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hkN
      have ihk := ih (Nat.le_of_lt hk_lt)
      rw [Matrix.lqrOptimalTrajectory_succ, ite_eq_left_iff.mpr fun h ↦ absurd hk_lt h,
        ihk, fixedGainTrajectory_succ]
      by_cases hkK : k ≤ k_K
      · have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le k_K) hkK_lt
        rw [hK_settled k (hkK.trans (le_refl k_K)), closedLoop_step_eq]
      · have hkx : k_x ≤ k := by omega
        rw [hx_settled k hkx, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero,
          Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero]
  refine ⟨htraj, ?_⟩
  rw [fixedGainFiniteCost_def, Matrix.lqrFiniteCost_def, Matrix.lqrFiniteCost_def]
  simp_rw [Matrix.controlTrajectory_lqrOptimalControl, controlTrajectory_fixedGain_eq]
  rw [htraj N le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < N := Finset.mem_range.mp hk
  rw [htraj k (Nat.le_of_lt hk_lt), Matrix.lqrOptimalControl_of_lt A B Q R QN N x₀ hk_lt,
    htraj k (Nat.le_of_lt hk_lt)]
  by_cases hkK : k ≤ k_K
  · rw [hK_settled k hkK]
  · have hkx : k_x ≤ k := by omega
    simp [hx_settled k hkx]

/-- **$\varepsilon$-approximate gain-perturbation sensitivity bound**: if $Q \succeq 0$,
$R \succ 0$, $Q_N \succeq 0$, the gain deviation satisfies $\|K_k - K\| \le \varepsilon$ (Frobenius
norm) on $0 \le k < N$, and the control Hessian norms satisfy
$\|R + B^\top P^{(N - 1 - k)} B\| \le M_S$, then the suboptimality gap $J_N(K) - J_N^\star$ is
bounded by $\varepsilon^2 M_S \sum_{k=0}^{N-1} \|x_k^K\|^2$. -/
theorem fixedGainFiniteCost_sub_le [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (N : ℕ) (K : Matrix m n ℝ) (x₀ : n → ℝ) {ε M_S : ℝ}
    (hMS_nonneg : 0 ≤ M_S)
    (hK_close : ∀ k < N,
      ‖Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1 - k)) - K‖ ≤ ε)
    (hS_bound : ∀ k < N,
      ‖Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1 - k))‖ ≤ M_S) :
    0 ≤ fixedGainFiniteCost A B Q R QN N K x₀ -
        Matrix.lqrFiniteCost A B Q R QN N x₀ (Matrix.lqrOptimalControl A B Q R QN N x₀) ∧
      fixedGainFiniteCost A B Q R QN N K x₀ -
          Matrix.lqrFiniteCost A B Q R QN N x₀ (Matrix.lqrOptimalControl A B Q R QN N x₀) ≤
        ε ^ 2 * M_S *
          ∑ k ∈ Finset.range N,
            (fixedGainTrajectory A B K x₀ k ⬝ᵥ fixedGainTrajectory A B K x₀ k) := by
  let uK : ℕ → m → ℝ := fun k ↦ -(K *ᵥ fixedGainTrajectory A B K x₀ k)
  have hnonneg :
      0 ≤ fixedGainFiniteCost A B Q R QN N K x₀ -
        Matrix.lqrFiniteCost A B Q R QN N x₀ (Matrix.lqrOptimalControl A B Q R QN N x₀) :=
    sub_nonneg.mpr (Matrix.lqrFiniteCost_lqrOptimalControl_le A B hQ hR hQN N x₀ uK)
  refine ⟨hnonneg, ?_⟩
  have htraj : ∀ k : ℕ,
      Matrix.controlTrajectory A B x₀ uK k = fixedGainTrajectory A B K x₀ k :=
    controlTrajectory_fixedGain_eq A B K x₀
  rw [fixedGainFiniteCost_def,
    Matrix.lqrFiniteCost_eq_completion_of_squares A B hQ hR hQN N x₀ uK,
    Matrix.lqrFiniteCost_lqrOptimalControl A B hQ hR hQN N x₀, add_sub_cancel_left]
  simp_rw [htraj]
  have hterm : ∀ k ∈ Finset.range N,
      (uK k + Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1 - k)) *ᵥ
          fixedGainTrajectory A B K x₀ k) ⬝ᵥ
        (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1 - k)) *ᵥ
          (uK k + Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1 - k)) *ᵥ
            fixedGainTrajectory A B K x₀ k)) ≤
      ε ^ 2 * M_S * (fixedGainTrajectory A B K x₀ k ⬝ᵥ fixedGainTrajectory A B K x₀ k) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    let Kk := Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1 - k))
    let Sk := Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1 - k))
    let xk := fixedGainTrajectory A B K x₀ k
    have hdiff : uK k + Kk *ᵥ xk = (Kk - K) *ᵥ xk := by
      dsimp only [uK]
      rw [Matrix.sub_mulVec, neg_add_eq_sub]
    change (uK k + Kk *ᵥ xk) ⬝ᵥ (Sk *ᵥ (uK k + Kk *ᵥ xk)) ≤ ε ^ 2 * M_S * (xk ⬝ᵥ xk)
    rw [hdiff]
    have h1 := dotProduct_mulVec_le_frobenius_mul_dotProduct Sk ((Kk - K) *ᵥ xk)
    have h2 := dotProduct_mulVec_self_le_frobenius_sq (Kk - K) xk
    have hxk_nn : 0 ≤ xk ⬝ᵥ xk := dotProduct_self_star_nonneg xk
    have hEk_nn : 0 ≤ ((Kk - K) *ᵥ xk) ⬝ᵥ ((Kk - K) *ᵥ xk) := dotProduct_self_star_nonneg _
    have hK_sq : ‖Kk - K‖ ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hK_close k hk_lt) 2
    calc ((Kk - K) *ᵥ xk) ⬝ᵥ (Sk *ᵥ ((Kk - K) *ᵥ xk))
        ≤ ‖Sk‖ * (((Kk - K) *ᵥ xk) ⬝ᵥ ((Kk - K) *ᵥ xk)) := h1
      _ ≤ M_S * (((Kk - K) *ᵥ xk) ⬝ᵥ ((Kk - K) *ᵥ xk)) :=
          mul_le_mul_of_nonneg_right (hS_bound k hk_lt) hEk_nn
      _ ≤ M_S * (‖Kk - K‖ ^ 2 * (xk ⬝ᵥ xk)) :=
          mul_le_mul_of_nonneg_left h2 hMS_nonneg
      _ ≤ M_S * (ε ^ 2 * (xk ⬝ᵥ xk)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_sq hxk_nn) hMS_nonneg
      _ = ε ^ 2 * M_S * (xk ⬝ᵥ xk) := by ring
  calc ∑ k ∈ Finset.range N,
        (uK k + Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1 - k)) *ᵥ
            fixedGainTrajectory A B K x₀ k) ⬝ᵥ
          (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1 - k)) *ᵥ
            (uK k + Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1 - k)) *ᵥ
              fixedGainTrajectory A B K x₀ k))
      ≤ ∑ k ∈ Finset.range N,
          ε ^ 2 * M_S * (fixedGainTrajectory A B K x₀ k ⬝ᵥ fixedGainTrajectory A B K x₀ k) :=
        Finset.sum_le_sum hterm
    _ = ε ^ 2 * M_S *
          ∑ k ∈ Finset.range N,
            (fixedGainTrajectory A B K x₀ k ⬝ᵥ fixedGainTrajectory A B K x₀ k) := by
        rw [← Finset.mul_sum]

end TransientHorizonEquivalence

/-! ### Section 3: Concrete $2 \times 2$ LTI LQR benchmark -/

section ConcreteLQRBenchmark

/-- State transition matrix $A = \begin{bmatrix} 0.5 & 0 \\ -1 & 1.5 \end{bmatrix}$ of the
concrete $2 \times 2$ LTI LQR benchmark. -/
@[expose] def exampleLqrA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0.5
    | 0, 1 => 0
    | 1, 0 => -1
    | 1, 1 => 1.5

/-- Definitional formula for `exampleLqrA`. -/
theorem exampleLqrA_def :
    exampleLqrA = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (0.5 : ℝ)
      | 0, 1 => 0
      | 1, 0 => -1
      | 1, 1 => 1.5 := rfl

/-- Entrywise evaluation of `exampleLqrA`. -/
@[simp, grind =]
lemma exampleLqrA_apply (i j : Fin 2) :
    exampleLqrA i j = match i, j with
      | 0, 0 => (0.5 : ℝ)
      | 0, 1 => 0
      | 1, 0 => -1
      | 1, 1 => 1.5 := rfl

/-- Input matrix $B = \begin{bmatrix} 0.5 \\ 0.1 \end{bmatrix}$ of the concrete $2 \times 2$
LTI LQR benchmark. -/
@[expose] def exampleLqrB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with
    | 0 => 0.5
    | 1 => 0.1

/-- Definitional formula for `exampleLqrB`. -/
theorem exampleLqrB_def :
    exampleLqrB = Matrix.of fun i _ ↦ match i with
      | 0 => (0.5 : ℝ)
      | 1 => 0.1 := rfl

/-- Entrywise evaluation of `exampleLqrB`. -/
@[simp, grind =]
lemma exampleLqrB_apply (i : Fin 2) (j : Fin 1) :
    exampleLqrB i j = match i with
      | 0 => (0.5 : ℝ)
      | 1 => 0.1 := rfl

/-- State weight matrix $Q = I_2$ of the concrete $2 \times 2$ LTI LQR benchmark. -/
@[expose] def exampleLqrQ : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional formula for `exampleLqrQ`. -/
theorem exampleLqrQ_def : exampleLqrQ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Entrywise evaluation of `exampleLqrQ`. -/
@[simp, grind =]
lemma exampleLqrQ_apply (i j : Fin 2) :
    exampleLqrQ i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

/-- Control weight matrix $R = [1] \in M_1(\mathbb{R})$ of the concrete $2 \times 2$ LTI LQR
benchmark. -/
@[expose] def exampleLqrR : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional formula for `exampleLqrR`. -/
theorem exampleLqrR_def : exampleLqrR = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Entrywise evaluation of `exampleLqrR`. -/
@[simp, grind =]
lemma exampleLqrR_apply (i j : Fin 1) :
    exampleLqrR i j = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := rfl

/-- Initial state $x_0 = \begin{bmatrix} 10 \\ 5 \end{bmatrix}$ of the concrete $2 \times 2$ LTI
LQR benchmark. -/
@[expose] def exampleLqrX0 : Fin 2 → ℝ := ![10, 5]

/-- Definitional formula for `exampleLqrX0`. -/
theorem exampleLqrX0_def : exampleLqrX0 = (![10, 5] : Fin 2 → ℝ) := rfl

/-- Coordinate evaluation of `exampleLqrX0`. -/
@[simp, grind =]
lemma exampleLqrX0_apply (i : Fin 2) : exampleLqrX0 i = (![10, 5] : Fin 2 → ℝ) i := rfl

/-- The concrete $2 \times 2$ benchmark pair `(exampleLqrA, exampleLqrB)` is controllable:
$\mathrm{span}\{B e_0, A B e_0\} = \mathbb{R}^2$. -/
theorem isControllable_exampleLqr : Matrix.IsControllable exampleLqrA exampleLqrB := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
  intro x
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hcard, Matrix.reachableSubmoduleUpTo_def]
  have hmem0 : (exampleLqrA ^ 0 * exampleLqrB) *ᵥ ![1.75 * x 0 + 1.25 * x 1] ∈
      ⨆ k ∈ Finset.range 2, LinearMap.range ((exampleLqrA ^ k * exampleLqrB).mulVecLin) :=
    Submodule.mem_iSup_of_mem 0
      (Submodule.mem_iSup_of_mem (by decide) ⟨![1.75 * x 0 + 1.25 * x 1], rfl⟩)
  have hmem1 : (exampleLqrA ^ 1 * exampleLqrB) *ᵥ ![0.5 * x 0 - 2.5 * x 1] ∈
      ⨆ k ∈ Finset.range 2, LinearMap.range ((exampleLqrA ^ k * exampleLqrB).mulVecLin) :=
    Submodule.mem_iSup_of_mem 1
      (Submodule.mem_iSup_of_mem (by decide) ⟨![0.5 * x 0 - 2.5 * x 1], rfl⟩)
  have hsum : (exampleLqrA ^ 0 * exampleLqrB) *ᵥ ![1.75 * x 0 + 1.25 * x 1] +
      (exampleLqrA ^ 1 * exampleLqrB) *ᵥ ![0.5 * x 0 - 2.5 * x 1] = x := by
    ext i
    fin_cases i <;>
      simp [pow_zero, pow_one, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Fin.sum_univ_two] <;>
      ring
  rw [← hsum]
  exact Submodule.add_mem _ hmem0 hmem1

/-- Positive definiteness of $Q = I_2$ in the concrete LQR benchmark. -/
theorem posDef_exampleLqrQ : exampleLqrQ.PosDef := by
  rw [exampleLqrQ_def]; exact Matrix.PosDef.one

/-- Positive definiteness of $R = [1]$ in the concrete LQR benchmark. -/
theorem posDef_exampleLqrR : exampleLqrR.PosDef := by
  rw [exampleLqrR_def]; exact Matrix.PosDef.one

/-- Existence, uniqueness, positive definiteness, and value-iteration convergence of the
stabilizing DARE solution for the concrete $2 \times 2$ benchmark `(exampleLqrA, exampleLqrB,
exampleLqrQ, exampleLqrR)`. -/
theorem existsUnique_steadyStateLQR_exampleLqr :
    (∃! P : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.IsStabilizingDARE exampleLqrA exampleLqrB exampleLqrQ exampleLqrR P) ∧
      let P := Matrix.loewnerLim
        (Matrix.riccatiIter exampleLqrA exampleLqrB exampleLqrQ exampleLqrR 0)
      let K := Matrix.lqrGain exampleLqrA exampleLqrB exampleLqrR P
      Matrix.IsStabilizingDARE exampleLqrA exampleLqrB exampleLqrQ exampleLqrR P ∧
        P.PosDef ∧
        Tendsto (Matrix.riccatiIter exampleLqrA exampleLqrB exampleLqrQ exampleLqrR 0) atTop
          (𝓝 P) ∧
        P = exampleLqrQ + Kᵀ * exampleLqrR * K +
          (exampleLqrA - exampleLqrB * K)ᵀ * P * (exampleLqrA - exampleLqrB * K) ∧
        (exampleLqrA - exampleLqrB * K).IsSchurStable :=
  existsUnique_steadyStateLQR_of_controllable_posDef
    exampleLqrA exampleLqrB isControllable_exampleLqr posDef_exampleLqrQ posDef_exampleLqrR

/-- Infinite-horizon LQR cost evaluation for the concrete $2 \times 2$ benchmark starting at
$x_0 = [10, 5]^\top$. -/
theorem exampleLqr_infiniteHorizon_cost :
    let P := Matrix.loewnerLim
      (Matrix.riccatiIter exampleLqrA exampleLqrB exampleLqrQ exampleLqrR 0)
    let K := Matrix.lqrGain exampleLqrA exampleLqrB exampleLqrR P
    let Astar := exampleLqrA - exampleLqrB * K
    (∑' k : ℕ,
      (((Astar ^ k) *ᵥ exampleLqrX0) ⬝ᵥ (exampleLqrQ *ᵥ ((Astar ^ k) *ᵥ exampleLqrX0)) +
        (-(K *ᵥ ((Astar ^ k) *ᵥ exampleLqrX0))) ⬝ᵥ
          (exampleLqrR *ᵥ (-(K *ᵥ ((Astar ^ k) *ᵥ exampleLqrX0)))))) =
      exampleLqrX0 ⬝ᵥ (P *ᵥ exampleLqrX0) := by
  obtain ⟨-, hdare, -, -, -, -⟩ := existsUnique_steadyStateLQR_exampleLqr
  exact Matrix.tsum_stageCost_of_isStabilizingDARE
    posDef_exampleLqrQ.posSemidef posDef_exampleLqrR hdare exampleLqrX0

end ConcreteLQRBenchmark

/-! ### Section 4: Deterministic Luenberger observer -/

section LuenbergerObserver

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Deterministic Luenberger observer state estimate trajectory $\hat{x}_k$ for the LTI system
$x_{k+1} = A x_k + B u_k$, $y_k = C x_k$:
$\hat{x}_0 = \hat{x}_0$ and $\hat{x}_{k+1} = A \hat{x}_k + B u_k + L (y_k - C \hat{x}_k)$. -/
@[expose] def luenbergerObserverTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xhat₀ : n → ℝ) (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) : ℕ → n → ℝ
  | 0 => xhat₀
  | k + 1 =>
      let xhatk := luenbergerObserverTrajectory A B C L xhat₀ u y k
      A *ᵥ xhatk + B *ᵥ u k + L *ᵥ (y k - C *ᵥ xhatk)

/-- Definitional structural recursion for `luenbergerObserverTrajectory`. -/
theorem luenbergerObserverTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xhat₀ : n → ℝ) (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) :
    luenbergerObserverTrajectory A B C L xhat₀ u y =
      Nat.rec xhat₀ (fun k xhatk ↦ A *ᵥ xhatk + B *ᵥ u k + L *ᵥ (y k - C *ᵥ xhatk)) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    change A *ᵥ luenbergerObserverTrajectory A B C L xhat₀ u y k + B *ᵥ u k +
      L *ᵥ (y k - C *ᵥ luenbergerObserverTrajectory A B C L xhat₀ u y k) = _
    rw [ih]

/-- At time step $0$, `luenbergerObserverTrajectory` equals the initial estimate $\hat{x}_0$. -/
@[simp, grind =]
lemma luenbergerObserverTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xhat₀ : n → ℝ) (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) :
    luenbergerObserverTrajectory A B C L xhat₀ u y 0 = xhat₀ := rfl

/-- One-step recursion for `luenbergerObserverTrajectory`:
$\hat{x}_{k+1} = A \hat{x}_k + B u_k + L (y_k - C \hat{x}_k)$. -/
@[simp, grind =]
lemma luenbergerObserverTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (xhat₀ : n → ℝ) (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (k : ℕ) :
    luenbergerObserverTrajectory A B C L xhat₀ u y (k + 1) =
      A *ᵥ luenbergerObserverTrajectory A B C L xhat₀ u y k + B *ᵥ u k +
        L *ᵥ (y k - C *ᵥ luenbergerObserverTrajectory A B C L xhat₀ u y k) := rfl

/-- One-step noiseless Luenberger estimation error dynamics: for $y_k = C x_k$,
$x_{k+1} - \hat{x}_{k+1} = (A - L C) (x_k - \hat{x}_k)$. -/
theorem luenbergerError_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (x₀ xhat₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    let x := Matrix.controlTrajectory A B x₀ u
    let xhat := luenbergerObserverTrajectory A B C L xhat₀ u (fun j ↦ C *ᵥ x j)
    x (k + 1) - xhat (k + 1) = (A - L * C) *ᵥ (x k - xhat k) := by
  dsimp only
  simp only [Matrix.controlTrajectory_succ, luenbergerObserverTrajectory_succ,
    Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  abel

/-- Closed-form noiseless Luenberger estimation error evolution:
$x_k - \hat{x}_k = (A - L C)^k (x_0 - \hat{x}_0)$. -/
theorem luenbergerError_eq_pow_mulVec [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (x₀ xhat₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    let x := Matrix.controlTrajectory A B x₀ u
    let xhat := luenbergerObserverTrajectory A B C L xhat₀ u (fun j ↦ C *ᵥ x j)
    x k - xhat k = ((A - L * C) ^ k) *ᵥ (x₀ - xhat₀) := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    rw [luenbergerError_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Asymptotic convergence of the deterministic Luenberger observer: whenever $A - L C$ is Schur
stable, the estimation error $x_k - \hat{x}_k$ converges to $0$ as $k \to \infty$. -/
theorem luenbergerObserver_tendsto_zero [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    (hALC : (A - L * C).IsSchurStable) (x₀ xhat₀ : n → ℝ) (u : ℕ → m → ℝ) :
    let x := Matrix.controlTrajectory A B x₀ u
    let xhat := luenbergerObserverTrajectory A B C L xhat₀ u (fun j ↦ C *ᵥ x j)
    Tendsto (fun k : ℕ ↦ x k - xhat k) atTop (𝓝 0) := by
  dsimp only
  simp_rw [luenbergerError_eq_pow_mulVec]
  exact tendsto_pow_mulVec_zero hALC (x₀ - xhat₀)

/-- Observability–controllability pole-placement duality for observer design: $(A, C)$ is
observable if and only if $(A^\top, C^\top)$ is controllable. -/
theorem luenbergerObserver_duality_controllable [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    Matrix.IsObservable A C ↔ Matrix.IsControllable Aᵀ Cᵀ :=
  Matrix.isObservable_iff_isControllable_transpose

/-- Detectability–stabilizability duality for observer design: $(A, C)$ is detectable if and only
if $(A^\top, C^\top)$ is stabilizable. -/
theorem luenbergerObserver_detectable_iff_stabilizable [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    Matrix.IsDetectable A C ↔ Matrix.IsStabilizable Aᵀ Cᵀ :=
  Matrix.isDetectable_iff_isStabilizable_transpose

/-- Discrete-time LTI state trajectory $x_k$ subject to additive process disturbance $d_k$:
$x_0 = x_0$ and $x_{k+1} = A x_k + B u_k + d_k$. -/
@[expose] def disturbedStateTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (d : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => A *ᵥ disturbedStateTrajectory A B x₀ u d k + B *ᵥ u k + d k

/-- Definitional structural recursion for `disturbedStateTrajectory`. -/
theorem disturbedStateTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (d : ℕ → n → ℝ) :
    disturbedStateTrajectory A B x₀ u d =
      Nat.rec x₀ (fun k xk ↦ A *ᵥ xk + B *ᵥ u k + d k) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    change A *ᵥ disturbedStateTrajectory A B x₀ u d k + B *ᵥ u k + d k = _
    rw [ih]

/-- At time step $0$, `disturbedStateTrajectory` equals the initial state $x_0$. -/
@[simp, grind =]
lemma disturbedStateTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (d : ℕ → n → ℝ) :
    disturbedStateTrajectory A B x₀ u d 0 = x₀ := rfl

/-- One-step recursion for `disturbedStateTrajectory`:
$x_{k+1} = A x_k + B u_k + d_k$. -/
@[simp, grind =]
lemma disturbedStateTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (d : ℕ → n → ℝ) (k : ℕ) :
    disturbedStateTrajectory A B x₀ u d (k + 1) =
      A *ᵥ disturbedStateTrajectory A B x₀ u d k + B *ᵥ u k + d k := rfl

/-- One-step Luenberger estimation error dynamics in the presence of process disturbance $d_k$
and measurement noise $v_k$ ($y_k = C x_k + v_k$):
$x_{k+1} - \hat{x}_{k+1} = (A - L C) (x_k - \hat{x}_k) + d_k - L v_k$. -/
theorem luenbergerError_disturbed_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (x₀ xhat₀ : n → ℝ) (u : ℕ → m → ℝ)
    (d : ℕ → n → ℝ) (v : ℕ → p → ℝ) (k : ℕ) :
    let x := disturbedStateTrajectory A B x₀ u d
    let y := fun j ↦ C *ᵥ x j + v j
    let xhat := luenbergerObserverTrajectory A B C L xhat₀ u y
    x (k + 1) - xhat (k + 1) = (A - L * C) *ᵥ (x k - xhat k) + d k - L *ᵥ v k := by
  dsimp only
  simp only [disturbedStateTrajectory_succ, luenbergerObserverTrajectory_succ,
    Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

end LuenbergerObserver

end Papers.arxiv_2308_15798
