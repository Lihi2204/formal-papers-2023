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

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.LinearQuadraticGaussian.Basic

import PaperLib.Optimization.Control.Controllability.Gramian
import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Kalman Filter, Rauch–Tung–Striebel Smoother, and Steady-State Estimator

Formalization of Section 3.2 (discrete-time Kalman filter in both one-stage and two-stage
predict-update forms, Joseph covariance update, optimal filter gain, and variance reduction),
Section 3.3 (Rauch–Tung–Striebel forward-backward Kalman smoother, orthogonal error projection,
and smoothed covariance hierarchy $P_{k|N} \preceq P_{k|k} \preceq P_{k|k-1}$), and Section 3.4
(steady-state Kalman predictor DARE duality and concrete two-state benchmark) from Midhun T.
Augustine, *"A Note on Linear Quadratic Regulator and Kalman Filter"* (`arXiv:2308.15798`).

## Main declarations

- One-stage and two-stage Kalman filter: `oneStageFilterState`, `oneStageFilterCov`,
  `oneStageFilterError_succ`, `oneStageFilterCov_succ`, `oneStageFilter_trace_optimality`,
  `twoStageFilterState_eq_oneStageFilterState`, `twoStageFilterCov_eq_oneStageFilterCov`,
  `posSemidef_predictedCov_sub_filteredCov`, `trace_filteredCov_le_predictedCov`,
  `scalarFilterCov_le_predicted`.
- Rauch–Tung–Striebel smoother: `rtsSmootherGain`, `rtsSmoothedState`, `rtsSmoothedCov`,
  `rtsSmoothedError_eq`, `rtsSmoothedCov_orthogonal_identity`,
  `posSemidef_filteredCov_sub_rtsSmoothedCov`, `posSemidef_rtsSmoothedCov_hierarchy`.
- Steady-state Kalman predictor: `IsSteadyStateKalmanPredictor`,
  `isSteadyStateKalmanPredictor_iff_isStabilizingDARE_transpose`,
  `existsUnique_steadyStateKalmanPredictor`, `exampleKalmanA`, `exampleKalmanB`,
  `exampleKalmanC`, `isObservable_exampleKalman`, `existsUnique_steadyStateKalmanPredictor_example`.

## Source correspondence

- Section 3.2 (Equations (36)–(46), Algorithm 4).
- Section 3.3 (Equations (47)–(53), Algorithm 5).
- Section 3.4 (Equations (54)–(56)).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2308_15798

open ProbabilityTheory

section PrivateHelpers

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

private lemma trace_nonneg_of_posSemidef {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) : 0 ≤ S.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h := posSemidef_quad_nonneg hS (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private lemma trace_le_of_posSemidef_sub {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : (B - A).PosSemidef) : A.trace ≤ B.trace := by
  have htr := trace_nonneg_of_posSemidef h
  rw [Matrix.trace_sub, sub_nonneg] at htr
  exact htr

private lemma rts_backward_ind {N : ℕ} {P : ℕ → Prop} (hge : ∀ k, N ≤ k → P k)
    (hstep : ∀ k, k < N → P (k + 1) → P k) : ∀ k, P k := by
  suffices ∀ d k, N - k = d → P k from fun k ↦ this (N - k) k rfl
  intro d; induction d with
  | zero => intro k hk; exact hge k (Nat.sub_eq_zero_iff_le.mp hk)
  | succ d ih => intro k hk; exact hstep k (by omega) (ih (k + 1) (by omega))

end PrivateHelpers

/-! ### Section 3.2: Kalman Filter (One-Stage, Two-Stage, and Variance Reduction) -/

section KalmanFilter

variable {nx nu nw nz : Type*} [Fintype nx] [Fintype nu] [Fintype nw] [Fintype nz]

/-- One-stage Kalman filter state sequence $\hat{x}_k$ driven by measurements $y_k$ at
epoch $k + 1$ with filter gains $L_k$ (Equation (36)). -/
def oneStageFilterState (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (C : ℕ → Matrix nz nx ℝ) (L : ℕ → Matrix nx nz ℝ)
    (y : ℕ → nz → ℝ) : ℕ → nx → ℝ
  | 0 => m₀
  | k + 1 =>
      let xPred := A k *ᵥ oneStageFilterState m₀ A B u C L y k + B k *ᵥ u k
      xPred + L k *ᵥ (y k - C k *ᵥ xPred)

/-- Definitional recursor formula for `oneStageFilterState`. -/
lemma oneStageFilterState_def (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (C : ℕ → Matrix nz nx ℝ) (L : ℕ → Matrix nx nz ℝ)
    (y : ℕ → nz → ℝ) :
    oneStageFilterState m₀ A B u C L y = Nat.rec m₀ fun k xk ↦
      let xPred := A k *ᵥ xk + B k *ᵥ u k
      xPred + L k *ᵥ (y k - C k *ᵥ xPred) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp [oneStageFilterState, ih]

/-- Initial value `oneStageFilterState ... 0 = m₀`. -/
@[simp, grind =]
lemma oneStageFilterState_zero (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (C : ℕ → Matrix nz nx ℝ) (L : ℕ → Matrix nx nz ℝ)
    (y : ℕ → nz → ℝ) : oneStageFilterState m₀ A B u C L y 0 = m₀ := by
  simp [oneStageFilterState]

/-- One-step recursion for `oneStageFilterState` at step `k + 1` (Equation (36)). -/
@[simp, grind =]
lemma oneStageFilterState_succ (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (C : ℕ → Matrix nz nx ℝ) (L : ℕ → Matrix nx nz ℝ)
    (y : ℕ → nz → ℝ) (k : ℕ) :
    oneStageFilterState m₀ A B u C L y (k + 1) =
      (A k *ᵥ oneStageFilterState m₀ A B u C L y k + B k *ᵥ u k) +
        L k *ᵥ (y k - C k *ᵥ (A k *ᵥ oneStageFilterState m₀ A B u C L y k + B k *ᵥ u k)) := by
  simp [oneStageFilterState]

/-- One-stage Kalman filter covariance recursion $P_k$ for an arbitrary sequence of gains
$L_k$ (Equation (38)). -/
def oneStageFilterCov [DecidableEq nx] (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (L : ℕ → Matrix nx nz ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => P₀
  | k + 1 =>
      let Ppred := A k * oneStageFilterCov P₀ A G Q C R L k * (A k)ᵀ + G k * Q k * (G k)ᵀ
      (1 - L k * C k) * Ppred * (1 - L k * C k)ᵀ + L k * R k * (L k)ᵀ

/-- Initial value `oneStageFilterCov ... 0 = P₀`. -/
@[simp, grind =]
lemma oneStageFilterCov_zero [DecidableEq nx] (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (L : ℕ → Matrix nx nz ℝ) :
    oneStageFilterCov P₀ A G Q C R L 0 = P₀ := by
  simp [oneStageFilterCov]

/-- One-step recursion for `oneStageFilterCov` at step `k + 1` (Equation (38)). -/
@[simp, grind =]
lemma oneStageFilterCov_succ [DecidableEq nx] (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (L : ℕ → Matrix nx nz ℝ) (k : ℕ) :
    oneStageFilterCov P₀ A G Q C R L (k + 1) =
      (1 - L k * C k) *
          (A k * oneStageFilterCov P₀ A G Q C R L k * (A k)ᵀ + G k * Q k * (G k)ᵀ) *
          (1 - L k * C k)ᵀ +
        L k * R k * (L k)ᵀ := by
  simp [oneStageFilterCov]

/-- **One-stage Kalman filter error dynamics (Equation (37))**:
$x_{e,k+1} = (I - L_k C_k)(A_k x_{e,k} + d_k) - L_k v_k$. -/
theorem oneStageFilterError_succ [DecidableEq nx] {Ω : Type*} (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    (C : ℕ → Matrix nz nx ℝ) (L : ℕ → Matrix nx nz ℝ) (x₀ : Ω → nx → ℝ) (m₀ : nx → ℝ)
    (d : ℕ → Ω → nw → ℝ) (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) :
    let x := stateTrajectory A B u G x₀ d
    let y := measurementSeq A B u G C x₀ d v
    let xhat := fun j ↦ oneStageFilterState m₀ A B u C L (fun s ↦ y s ω) j
    x (k + 1) ω - xhat (k + 1) =
      (1 - L k * C k) *ᵥ (A k *ᵥ (x k ω - xhat k) + G k *ᵥ d k ω) - L k *ᵥ v k ω := by
  intro x y xhat
  have hx : x (k + 1) ω = A k *ᵥ x k ω + B k *ᵥ u k + G k *ᵥ d k ω := rfl
  have hy : y k ω = C k *ᵥ x (k + 1) ω + v k ω := rfl
  have hxhat : xhat (k + 1) =
      (A k *ᵥ xhat k + B k *ᵥ u k) +
        L k *ᵥ (y k ω - C k *ᵥ (A k *ᵥ xhat k + B k *ᵥ u k)) :=
    oneStageFilterState_succ m₀ A B u C L (fun s ↦ y s ω) k
  rw [hxhat, hy, hx]
  simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul]
  abel

/-- **Mean-square trace optimality of the Kalman filter gain (Equations (39) & (45))**:
setting $L^\star = P_{\mathrm{pred}} C^\top (C P_{\mathrm{pred}} C^\top + R)^{-1}$ minimizes
$\mathrm{tr}((I - L C) P_{\mathrm{pred}} (I - L C)^\top + L R L^\top)$ over all gains $L$. -/
theorem oneStageFilter_trace_optimality [DecidableEq nx] [DecidableEq nz] (C : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} {Ppred : Matrix nx nx ℝ} (hP : Ppred.PosSemidef) (hR : R.PosDef)
    (L : Matrix nx nz ℝ) :
    (kalmanMeasUpdateCov C R Ppred).trace ≤
      ((1 - L * C) * Ppred * (1 - L * C)ᵀ + L * R * Lᵀ).trace := by
  rw [joseph_completion_of_squares C hP hR L]
  have hS_psd : (kalmanInnovCov C R Ppred).PosSemidef :=
    (posDef_kalmanInnovCov C hP hR).posSemidef
  have hquad_psd :
      ((L - kalmanFilterGain C R Ppred) * kalmanInnovCov C R Ppred *
        (L - kalmanFilterGain C R Ppred)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_psd.mul_mul_conjTranspose_same (L - kalmanFilterGain C R Ppred)
  exact trace_le_of_posSemidef_sub (by simpa using hquad_psd)

/-- **Equivalence of two-stage and one-stage Kalman filter covariances (Equations (38) & (44))**:
under `IsWellPosedStateSpaceCov`, the two-stage `filteredCov` equals `oneStageFilterCov`
evaluated at the sequential Kalman gains `seqKalmanGain`. -/
theorem twoStageFilterCov_eq_oneStageFilterCov [DecidableEq nx] [DecidableEq nz]
    {P₀ : Matrix nx nx ℝ} (A : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    {Q : ℕ → Matrix nw nw ℝ} (C : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    filteredCov P₀ A G Q C R k =
      oneStageFilterCov P₀ A G Q C R (seqKalmanGain P₀ A G Q C R) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hjoseph := kalmanMeasUpdateCov_eq_joseph (C k)
      (posSemidef_predictedCov A G C hCov k) (hCov.2.2 k)
    rw [filteredCov_succ, hjoseph, oneStageFilterCov_succ, ← ih]
    rfl

/-- **Equivalence of two-stage and one-stage Kalman filter state estimates
(Equations (36) & (40))**: `filteredState` coincides with `oneStageFilterState` at
`seqKalmanGain` for all $k \in \mathbb{N}$. -/
theorem twoStageFilterState_eq_oneStageFilterState [DecidableEq nx] [DecidableEq nz]
    (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (y : ℕ → nz → ℝ) (k : ℕ) :
    filteredState m₀ P₀ A B u G Q C R y k =
      oneStageFilterState m₀ A B u C (seqKalmanGain P₀ A G Q C R) y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [filteredState_succ, predictedState_apply,
      seqInnovation_apply, predictedState_apply, ih,
      oneStageFilterState_succ]

/-- **Measurement-update covariance reduction in the Loewner order (Equation (46))**:
$P_{k+1|k} - P_{k+1|k+1} =
P_{k+1|k} C_k^\top (C_k P_{k+1|k} C_k^\top + R_k)^{-1} C_k P_{k+1|k} \succeq 0$. -/
theorem posSemidef_predictedCov_sub_filteredCov [DecidableEq nx] [DecidableEq nz]
    {P₀ : Matrix nx nx ℝ} (A : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    {Q : ℕ → Matrix nw nw ℝ} (C : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    (predictedCov P₀ A G Q C R k -
      filteredCov P₀ A G Q C R (k + 1)).PosSemidef := by
  rw [filteredCov_succ,
    kalmanMeasUpdateCov_eq_sub_quad (C k)
      (posSemidef_predictedCov A G C hCov k) (hCov.2.2 k),
    sub_sub_cancel]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, seqKalmanGain_def, seqInnovCov_def]
    using (posDef_seqInnovCov A G C hCov k).posSemidef.mul_mul_conjTranspose_same
      (seqKalmanGain P₀ A G Q C R k)

/-- **Trace variance reduction across the Kalman measurement update**:
$\mathrm{tr}(P_{k+1|k+1}) \le \mathrm{tr}(P_{k+1|k})$. -/
theorem trace_filteredCov_le_predictedCov [DecidableEq nx] [DecidableEq nz]
    {P₀ : Matrix nx nx ℝ} (A : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    {Q : ℕ → Matrix nw nw ℝ} (C : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    (filteredCov P₀ A G Q C R (k + 1)).trace ≤
      (predictedCov P₀ A G Q C R k).trace :=
  trace_le_of_posSemidef_sub (posSemidef_predictedCov_sub_filteredCov A G C hCov k)

/-- **Scalar Kalman filter variance reduction formula (Section 3.2)**:
for $P_{k|k-1} \ge 0$ and $R_k > 0$,
$P_{k|k} = P_{k|k-1} - \frac{P_{k|k-1}^2 C_k^2}{C_k^2 P_{k|k-1} + R_k} \le P_{k|k-1}$. -/
theorem scalarFilterCov_le_predicted {Ppred C R : ℝ} (hP : 0 ≤ Ppred) (hR : 0 < R) :
    Ppred - Ppred ^ 2 * C ^ 2 / (C ^ 2 * Ppred + R) ≤ Ppred := by
  have hden : 0 < C ^ 2 * Ppred + R := by nlinarith [sq_nonneg C]
  have hnum : 0 ≤ Ppred ^ 2 * C ^ 2 := mul_nonneg (sq_nonneg Ppred) (sq_nonneg C)
  linarith [div_nonneg hnum hden.le]

end KalmanFilter

/-! ### Section 3.3: Rauch–Tung–Striebel (RTS) Kalman Smoother -/

section RauchTungStriebelSmoother

variable {nx nu nw nz : Type*} [Fintype nx] [Fintype nu] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- **Rauch–Tung–Striebel smoother gain** $L_{s_k} = P_{k|k} A_k^\top P_{k+1|k}^{-1}$
(Equation (50)). -/
@[expose] noncomputable def rtsSmootherGain (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (k : ℕ) : Matrix nx nx ℝ :=
  filteredCov P₀ A G Q C R k * (A k)ᵀ *
    (predictedCov P₀ A G Q C R k)⁻¹

/-- Definitional formula for `rtsSmootherGain`. -/
theorem rtsSmootherGain_def (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (k : ℕ) :
    rtsSmootherGain P₀ A G Q C R k =
      filteredCov P₀ A G Q C R k * (A k)ᵀ *
        (predictedCov P₀ A G Q C R k)⁻¹ := rfl

/-- Right-multiplication identity $L_{s_k} P_{k+1|k} = P_{k|k} A_k^\top$ whenever $P_{k+1|k}$
is invertible. -/
theorem rtsSmootherGain_mul_predictedCov (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {k : ℕ}
    (hPred : IsUnit (predictedCov P₀ A G Q C R k)) :
    rtsSmootherGain P₀ A G Q C R k * predictedCov P₀ A G Q C R k =
      filteredCov P₀ A G Q C R k * (A k)ᵀ := by
  rw [rtsSmootherGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPred), Matrix.mul_one]

private noncomputable def rtsSmoothedStateAux (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (y : ℕ → nz → ℝ) : ℕ → ℕ → nx → ℝ
  | 0, k => filteredState m₀ P₀ A B u G Q C R y k
  | d + 1, k =>
      filteredState m₀ P₀ A B u G Q C R y k +
        rtsSmootherGain P₀ A G Q C R k *ᵥ
          (rtsSmoothedStateAux m₀ P₀ A B u G Q C R y d (k + 1) -
            predictedState m₀ P₀ A B u G Q C R y k)

/-- **Rauch–Tung–Striebel smoothed state estimate** $\hat{x}_{k|N}$ (Equation (51),
Algorithm 5), defined by backward recursion from $\hat{x}_{N|N}$ for $k < N$. -/
noncomputable def rtsSmoothedState (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (y : ℕ → nz → ℝ) (N k : ℕ) : nx → ℝ :=
  rtsSmoothedStateAux m₀ P₀ A B u G Q C R y (N - k) k

/-- Terminal boundary condition $\hat{x}_{N|N} = \mathrm{filteredState}(N)$ for $k \ge N$. -/
@[simp, grind =]
lemma rtsSmoothedState_of_ge (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
    (y : ℕ → nz → ℝ) {N k : ℕ} (hk : N ≤ k) :
    rtsSmoothedState m₀ P₀ A B u G Q C R y N k =
      filteredState m₀ P₀ A B u G Q C R y k := by
  simp [rtsSmoothedState, Nat.sub_eq_zero_of_le hk, rtsSmoothedStateAux]

/-- Backward smoothing recursion $\hat{x}_{k|N} = \hat{x}_{k|k} + L_{s_k}(\hat{x}_{k+1|N} -
\hat{x}_{k+1|k})$ for $k < N$ (Equation (51)). -/
theorem rtsSmoothedState_of_lt (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
    (y : ℕ → nz → ℝ) {N k : ℕ} (hk : k < N) :
    rtsSmoothedState m₀ P₀ A B u G Q C R y N k =
      filteredState m₀ P₀ A B u G Q C R y k +
        rtsSmootherGain P₀ A G Q C R k *ᵥ
          (rtsSmoothedState m₀ P₀ A B u G Q C R y N (k + 1) -
            predictedState m₀ P₀ A B u G Q C R y k) := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  simp only [rtsSmoothedState, hsub, rtsSmoothedStateAux]

private noncomputable def rtsSmoothedCovAux (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) : ℕ → ℕ → Matrix nx nx ℝ
  | 0, k => filteredCov P₀ A G Q C R k
  | d + 1, k =>
      let Ls := rtsSmootherGain P₀ A G Q C R k
      filteredCov P₀ A G Q C R k +
        Ls * (rtsSmoothedCovAux P₀ A G Q C R d (k + 1) -
          predictedCov P₀ A G Q C R k) * Lsᵀ

/-- **Rauch–Tung–Striebel smoothed error covariance** $P_{k|N}$ (Equation (53),
Algorithm 5), defined by backward recursion from $P_{N|N}$ for $k < N$. -/
noncomputable def rtsSmoothedCov (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (N k : ℕ) : Matrix nx nx ℝ :=
  rtsSmoothedCovAux P₀ A G Q C R (N - k) k

/-- Terminal boundary condition $P_{N|N} = \mathrm{filteredCov}(N)$ for $k \ge N$. -/
@[simp, grind =]
lemma rtsSmoothedCov_of_ge (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {N k : ℕ} (hk : N ≤ k) :
    rtsSmoothedCov P₀ A G Q C R N k = filteredCov P₀ A G Q C R k := by
  simp [rtsSmoothedCov, Nat.sub_eq_zero_of_le hk, rtsSmoothedCovAux]

/-- Backward smoothing covariance recursion
$P_{k|N} = P_{k|k} + L_{s_k}(P_{k+1|N} - P_{k+1|k}) L_{s_k}^\top$ for $k < N$ (Equation (53)). -/
theorem rtsSmoothedCov_of_lt (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {N k : ℕ} (hk : k < N) :
    rtsSmoothedCov P₀ A G Q C R N k =
      filteredCov P₀ A G Q C R k +
        rtsSmootherGain P₀ A G Q C R k *
          (rtsSmoothedCov P₀ A G Q C R N (k + 1) -
            predictedCov P₀ A G Q C R k) *
          (rtsSmootherGain P₀ A G Q C R k)ᵀ := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  simp only [rtsSmoothedCov, hsub, rtsSmoothedCovAux]

/-- **Smoothed estimation error decomposition (Equation (52))**:
for $k < N$, $x_k - \hat{x}_{k|N} = (x_k - \hat{x}_{k|k}) + L_{s_k}((x_{k+1} - \hat{x}_{k+1|N}) -
(x_{k+1} - \hat{x}_{k+1|k}))$. -/
theorem rtsSmoothedError_eq (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Q : ℕ → Matrix nw nw ℝ) (C : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
    (y : ℕ → nz → ℝ) {N k : ℕ} (hk : k < N) (xk xk1 : nx → ℝ) :
    xk - rtsSmoothedState m₀ P₀ A B u G Q C R y N k =
      (xk - filteredState m₀ P₀ A B u G Q C R y k) +
        rtsSmootherGain P₀ A G Q C R k *ᵥ
          ((xk1 - rtsSmoothedState m₀ P₀ A B u G Q C R y N (k + 1)) -
            (xk1 - predictedState m₀ P₀ A B u G Q C R y k)) := by
  rw [rtsSmoothedState_of_lt m₀ P₀ A B u G Q C R y hk]
  simp only [Matrix.mulVec_sub]
  abel

end RauchTungStriebelSmoother

section RTSOrthogonalDerivation

/-- **Orthogonal-projection derivation of the RTS smoother covariance recursion (Equation (53))**:
given second-order error vectors $e_{k|k}$, $e_{k+1|k} = A_k e_{k|k} + d_k$ (with
$e_{k|k} \perp d_k$), and $e_{k|N} = e_{k|k} + L_s(e_{k+1|N} - e_{k+1|k})$ where both
$e_{k|N}$ and $e_{k+1|N}$ are uncorrelated with the smoothing correction
$\delta_{k+1} = e_{k+1|k} - e_{k+1|N}$, the smoother covariance satisfies
$\mathrm{Cov}(e_{k|N}) = P_{k|k} + L_s(\mathrm{Cov}(e_{k+1|N}) - P_{k+1|k}) L_s^\top$. -/
theorem rtsSmoothedCov_orthogonal_identity {nx : Type*} [Fintype nx] {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (A Ls : Matrix nx nx ℝ) (Pkk Ppred : Matrix nx nx ℝ)
    {ek ekN ek1N dk : Ω → nx → ℝ}
    (hek : ∀ i, MeasureTheory.MemLp (fun ω ↦ ek ω i) 2 P)
    (hek1N : ∀ i, MeasureTheory.MemLp (fun ω ↦ ek1N ω i) 2 P)
    (hdk : ∀ i, MeasureTheory.MemLp (fun ω ↦ dk ω i) 2 P)
    (hPkk : vecCov P ek = Pkk)
    (hPpred : vecCov P (fun ω ↦ A *ᵥ ek ω + dk ω) = Ppred)
    (hN_corr_orth : IsVecUncorrelated P ekN (fun ω ↦ (A *ᵥ ek ω + dk ω) - ek1N ω))
    (h1N_corr_orth : IsVecUncorrelated P ek1N (fun ω ↦ (A *ᵥ ek ω + dk ω) - ek1N ω))
    (herr : ∀ ω, ekN ω = ek ω + Ls *ᵥ (ek1N ω - (A *ᵥ ek ω + dk ω))) :
    vecCov P ekN = Pkk + Ls * (vecCov P ek1N - Ppred) * Lsᵀ := by
  let ek1p : Ω → nx → ℝ := fun ω ↦ A *ᵥ ek ω + dk ω
  let delta : Ω → nx → ℝ := fun ω ↦ ek1p ω - ek1N ω
  have hek1p : ∀ i, MeasureTheory.MemLp (fun ω ↦ ek1p ω i) 2 P :=
    fun i ↦ (memLp_mulVec A hek i).add (hdk i)
  have hdelta : ∀ i, MeasureTheory.MemLp (fun ω ↦ delta ω i) 2 P :=
    fun i ↦ (hek1p i).sub (hek1N i)
  have hekN_lp : ∀ i, MeasureTheory.MemLp (fun ω ↦ ekN ω i) 2 P := by
    intro i
    have hdiff : ∀ j, MeasureTheory.MemLp (fun ω ↦ ek1N ω j - ek1p ω j) 2 P :=
      fun j ↦ (hek1N j).sub (hek1p j)
    have hmul := memLp_mulVec Ls hdiff i
    have hpt : (fun ω ↦ ekN ω i) = fun ω ↦ ek ω i + (Ls *ᵥ (ek1N ω - ek1p ω)) i :=
      funext fun ω ↦ congr_fun (herr ω) i
    rw [hpt]; exact (hek i).add hmul
  have hdecomp1 : (fun ω ↦ ek ω) = fun ω ↦ ekN ω + Ls *ᵥ delta ω := by
    ext ω i
    have h1 := congr_fun (herr ω) i
    simp only [Pi.add_apply, Pi.sub_apply, delta, ek1p, Matrix.mulVec_sub] at h1 ⊢
    linarith
  have hcov1 : Pkk = vecCov P ekN + Ls * vecCov P delta * Lsᵀ := by
    have horth1 := isVecUncorrelated_mulVec_right hekN_lp hdelta hN_corr_orth Ls
    have hadd := vecCov_add_of_isVecUncorrelated hekN_lp (memLp_mulVec Ls hdelta) horth1
    rw [vecCov_mulVec Ls hdelta, ← hdecomp1, hPkk] at hadd
    exact hadd
  have hdecomp2 : (fun ω ↦ ek1p ω) = fun ω ↦ ek1N ω + delta ω := by
    ext ω i; simp [delta]
  have hcov2 : Ppred = vecCov P ek1N + vecCov P delta := by
    have hadd := vecCov_add_of_isVecUncorrelated hek1N hdelta h1N_corr_orth
    rw [← hdecomp2, hPpred] at hadd
    exact hadd
  have hdelta_cov : vecCov P delta = Ppred - vecCov P ek1N := by
    ext i j
    have h2 := congr_fun (congr_fun hcov2 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at h2 ⊢
    linarith
  rw [hdelta_cov] at hcov1
  ext i j
  have h1 := congr_fun (congr_fun hcov1 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul] at h1 ⊢
  linarith

end RTSOrthogonalDerivation

section RauchTungStriebelHierarchy

variable {nx nu nw nz : Type*} [Fintype nx] [Fintype nu] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- **Smoothed-vs-filtered covariance reduction ($P_{k|N} \preceq P_{k|k}$, Section 3.4)**:
for all $k \le N$, $P_{k|k} - P_{k|N} \succeq 0$ in the Loewner semidefinite order. -/
theorem posSemidef_filteredCov_sub_rtsSmoothedCov {P₀ : Matrix nx nx ℝ}
    (A : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ) {Q : ℕ → Matrix nw nw ℝ}
    (C : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Q R) (N k : ℕ) :
    (filteredCov P₀ A G Q C R k - rtsSmoothedCov P₀ A G Q C R N k).PosSemidef := by
  refine rts_backward_ind (N := N)
    (P := fun j ↦ (filteredCov P₀ A G Q C R j - rtsSmoothedCov P₀ A G Q C R N j).PosSemidef)
    (fun j hj ↦ ?_) (fun j hj ih ↦ ?_) k
  · rw [rtsSmoothedCov_of_ge P₀ A G Q C R hj, sub_self]
    exact Matrix.PosSemidef.zero
  · rw [rtsSmoothedCov_of_lt P₀ A G Q C R hj, sub_add_cancel_left]
    have hdiff :
        (predictedCov P₀ A G Q C R j - rtsSmoothedCov P₀ A G Q C R N (j + 1)).PosSemidef := by
      have h1 := posSemidef_predictedCov_sub_filteredCov A G C hCov j
      have hsum := h1.add ih
      have heq : (predictedCov P₀ A G Q C R j - filteredCov P₀ A G Q C R (j + 1)) +
          (filteredCov P₀ A G Q C R (j + 1) - rtsSmoothedCov P₀ A G Q C R N (j + 1)) =
          predictedCov P₀ A G Q C R j - rtsSmoothedCov P₀ A G Q C R N (j + 1) := by abel
      rwa [heq] at hsum
    have hneg :
        -(rtsSmootherGain P₀ A G Q C R j *
            (rtsSmoothedCov P₀ A G Q C R N (j + 1) - predictedCov P₀ A G Q C R j) *
            (rtsSmootherGain P₀ A G Q C R j)ᵀ) =
          rtsSmootherGain P₀ A G Q C R j *
            (predictedCov P₀ A G Q C R j - rtsSmoothedCov P₀ A G Q C R N (j + 1)) *
            (rtsSmootherGain P₀ A G Q C R j)ᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, neg_sub]
    rw [hneg]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiff.mul_mul_conjTranspose_same (rtsSmootherGain P₀ A G Q C R j)

/-- **Full estimator covariance hierarchy ($P_{k+1|N} \preceq P_{k+1|k+1} \preceq P_{k+1|k}$,
Section 3.4)**: the smoothed error covariance is bounded above by the filtered covariance,
which in turn is bounded above by the predicted covariance, with corresponding trace inequalities
$\mathrm{tr}(P_{k+1|N}) \le \mathrm{tr}(P_{k+1|k+1}) \le \mathrm{tr}(P_{k+1|k})$. -/
theorem posSemidef_rtsSmoothedCov_hierarchy {P₀ : Matrix nx nx ℝ} (A : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) {Q : ℕ → Matrix nw nw ℝ} (C : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    (N k : ℕ) :
    (filteredCov P₀ A G Q C R (k + 1) -
        rtsSmoothedCov P₀ A G Q C R N (k + 1)).PosSemidef ∧
      (predictedCov P₀ A G Q C R k -
        filteredCov P₀ A G Q C R (k + 1)).PosSemidef ∧
      (rtsSmoothedCov P₀ A G Q C R N (k + 1)).trace ≤
        (filteredCov P₀ A G Q C R (k + 1)).trace ∧
      (filteredCov P₀ A G Q C R (k + 1)).trace ≤
        (predictedCov P₀ A G Q C R k).trace := by
  have h1 := posSemidef_filteredCov_sub_rtsSmoothedCov A G C hCov N (k + 1)
  have h2 := posSemidef_predictedCov_sub_filteredCov A G C hCov k
  exact ⟨h1, h2, trace_le_of_posSemidef_sub h1, trace_le_of_posSemidef_sub h2⟩

end RauchTungStriebelHierarchy

/-! ### Section 3.4: Steady-State Kalman Predictor and Benchmark System -/

section SteadyStateKalmanPredictor

open scoped MatrixOrder

variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]

/-- Predicate characterizing a **stabilizing steady-state Kalman predictor covariance**
$P \succeq 0$ solving the dual DARE $P = (A - L C) P (A - L C)^\top + Q + L R L^\top$ with
$L = A P C^\top (C P C^\top + R)^{-1}$ and $A - L C$ Schur stable (Equations (54)–(55)). -/
def IsSteadyStateKalmanPredictor (A : Matrix nx nx ℝ) (C : Matrix nz nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) : Prop :=
  let L := predictorKalmanGain A C R P
  P.PosSemidef ∧
    P = (A - L * C) * P * (A - L * C)ᵀ + Q + L * R * Lᵀ ∧
    (A - L * C).IsSchurStable

/-- **Duality between steady-state Kalman predictor and LQR DARE**:
for $Q \succeq 0$ and $R \succ 0$, $P$ is a stabilizing steady-state Kalman predictor covariance
for $(A, C, Q, R)$ if and only if `Matrix.IsStabilizingDARE Aᵀ Cᵀ Q R P` holds. -/
theorem isSteadyStateKalmanPredictor_iff_isStabilizingDARE_transpose (A : Matrix nx nx ℝ)
    (C : Matrix nz nx ℝ) {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (P : Matrix nx nx ℝ) :
    IsSteadyStateKalmanPredictor A C Q R P ↔ Matrix.IsStabilizingDARE Aᵀ Cᵀ Q R P := by
  dsimp only [IsSteadyStateKalmanPredictor]
  rw [Matrix.isStabilizingDARE_iff]
  have hgain_tr (hP : P.PosSemidef) :
      (Matrix.lqrGain Aᵀ Cᵀ R P)ᵀ = predictorKalmanGain A C R P := by
    simp only [Matrix.lqrGain_def, predictorKalmanGain_def, kalmanFilterGain_def,
      Matrix.lqrControlHessian_def, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hS_symm : (R + C * P * Cᵀ)ᵀ = R + C * P * Cᵀ := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        hR.isHermitian.isSymm.eq, hP.isHermitian.isSymm.eq, Matrix.mul_assoc]
    have hS_tr : (R + C * P * Cᵀ)⁻¹ᵀ = (R + C * P * Cᵀ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hS_symm]
    rw [hS_tr, hP.isHermitian.isSymm.eq, add_comm (C * P * Cᵀ) R]
    simp only [Matrix.mul_assoc]
  have hcl_tr (hP : P.PosSemidef) :
      (Aᵀ - Cᵀ * Matrix.lqrGain Aᵀ Cᵀ R P)ᵀ = A - predictorKalmanGain A C R P * C := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, hgain_tr hP]
  have hcl_untr (hP : P.PosSemidef) :
      Aᵀ - Cᵀ * Matrix.lqrGain Aᵀ Cᵀ R P = (A - predictorKalmanGain A C R P * C)ᵀ := by
    rw [← hcl_tr hP, Matrix.transpose_transpose]
  refine ⟨fun ⟨hP, hdare, hstab⟩ ↦ ⟨hP, ?_, ?_⟩, fun ⟨hP, hdare, hstab⟩ ↦ ⟨hP, ?_, ?_⟩⟩
  · rw [Matrix.riccatiStep_eq_joseph Aᵀ Cᵀ hQ hR hP, hcl_tr hP, hcl_untr hP,
      ← Matrix.transpose_transpose (Matrix.lqrGain Aᵀ Cᵀ R P), hgain_tr hP,
      Matrix.transpose_transpose]
    rw [add_comm (Q + predictorKalmanGain A C R P * R * (predictorKalmanGain A C R P)ᵀ),
      ← add_assoc, ← hdare]
  · have htr := hstab.transpose
    rwa [← hcl_tr hP, Matrix.transpose_transpose] at htr
  · rw [Matrix.riccatiStep_eq_joseph Aᵀ Cᵀ hQ hR hP, hcl_tr hP, hcl_untr hP,
      ← Matrix.transpose_transpose (Matrix.lqrGain Aᵀ Cᵀ R P), hgain_tr hP,
      Matrix.transpose_transpose] at hdare
    nth_rw 1 [← hdare]
    rw [add_comm (Q + predictorKalmanGain A C R P * R * (predictorKalmanGain A C R P)ᵀ),
      ← add_assoc]
  · rw [← hcl_tr hP]
    exact hstab.transpose

/-- **Existence, uniqueness, and convergence for the steady-state Kalman predictor
(Section 3.4, Equations (54)–(55))**:
if `(A, C)` is observable, $Q \succ 0$, and $R \succ 0$, then there exists a unique positive
definite solution $P$ to the steady-state Kalman predictor DARE with $A - L C$ Schur stable,
and the zero-initialized Kalman predictor covariance recursion converges entrywise to $P$. -/
theorem existsUnique_steadyStateKalmanPredictor (A : Matrix nx nx ℝ) (C : Matrix nz nx ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ}
    (hobs : Matrix.IsObservable A C) (hQ : Q.PosDef) (hR : R.PosDef) :
    (∃! P : Matrix nx nx ℝ, IsSteadyStateKalmanPredictor A C Q R P) ∧
      ∃ P : Matrix nx nx ℝ, P.PosDef ∧ IsSteadyStateKalmanPredictor A C Q R P ∧
        Filter.Tendsto
          (predictorKalmanCovTV (fun _ ↦ A) (fun _ ↦ C) (fun _ ↦ Q) (fun _ ↦ R) 0)
          Filter.atTop (nhds P) := by
  let Cq : Matrix nx nx ℝ := (CFC.sqrt Q)ᵀ
  have hCq_eq : Cqᵀ * Cq = Q := by
    dsimp only [Cq]
    rw [Matrix.transpose_transpose]
    exact hQ.posSemidef.sqrt_mul_transpose_sqrt
  have hQ_unit : IsUnit Q := Matrix.PosDef.isUnit hQ
  have hCq_unit : IsUnit Cq := by
    have hmul : IsUnit (Cqᵀ * Cq) := by rwa [hCq_eq]
    have hdet : Cqᵀ.det * Cq.det ≠ 0 := by
      rw [← Matrix.det_mul]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hmul).ne_zero
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (right_ne_zero_of_mul hdet))
  have hobsQ : Matrix.IsObservable Aᵀ Cq := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 : (Cq * (Aᵀ ^ 0)) *ᵥ x = 0 := hx 0
    simp only [pow_zero, Matrix.mul_one] at h0
    exact Matrix.mulVec_injective_of_isUnit hCq_unit (by simpa using h0)
  have hctrlAT : Matrix.IsControllable Aᵀ Cᵀ :=
    Matrix.isObservable_iff_isControllable_transpose.mp hobs
  have hstabAT : Matrix.IsStabilizable Aᵀ Cᵀ := hctrlAT.isStabilizable
  have hdetAT : Matrix.IsDetectable Aᵀ Cq := hobsQ.isDetectable
  obtain ⟨Pstar, hPstar_dare, hPstar_uniq⟩ :=
    Matrix.existsUnique_isStabilizingDARE (A := Aᵀ) (B := Cᵀ) (C := Cq) hR hstabAT hdetAT
  rw [hCq_eq] at hPstar_dare hPstar_uniq
  have hlim_eq : Matrix.loewnerLim (Matrix.riccatiIter Aᵀ Cᵀ Q R 0) = Pstar :=
    hPstar_uniq _ (by
      have h := Matrix.isStabilizingDARE_loewnerLim_riccatiIter
        (A := Aᵀ) (B := Cᵀ) (C := Cq) hR hstabAT hdetAT
      rwa [hCq_eq] at h)
  have hPstar_pos : Pstar.PosDef := by
    have hp := Matrix.posDef_loewnerLim_riccatiIter_of_isObservable
      (A := Aᵀ) (B := Cᵀ) (C := Cq) hR hstabAT hobsQ
    rw [hCq_eq, hlim_eq] at hp
    exact hp
  have hPstar_ss : IsSteadyStateKalmanPredictor A C Q R Pstar :=
    (isSteadyStateKalmanPredictor_iff_isStabilizingDARE_transpose A C hQ.posSemidef hR Pstar).mpr
      hPstar_dare
  have hconv : Filter.Tendsto
      (predictorKalmanCovTV (fun _ ↦ A) (fun _ ↦ C) (fun _ ↦ Q) (fun _ ↦ R) 0)
      Filter.atTop (nhds Pstar) := by
    have heq_iter :
        predictorKalmanCovTV (fun _ ↦ A) (fun _ ↦ C) (fun _ ↦ Q) (fun _ ↦ R) 0 =
          Matrix.riccatiIter Aᵀ Cᵀ Q R 0 := by
      funext k; induction k with
      | zero => rfl
      | succ k ih =>
        simp only [predictorKalmanCovTV_succ, Matrix.riccatiIter_succ, ih,
          kalmanCovarianceStep_def, Matrix.riccatiStep_def,
          Matrix.lqrControlHessian_def, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [add_comm (A * (Matrix.riccatiIter Aᵀ Cᵀ Q R 0 k * Aᵀ)) Q,
          add_comm (C * (Matrix.riccatiIter Aᵀ Cᵀ Q R 0 k * Cᵀ)) R]
    rw [heq_iter, ← hlim_eq]
    exact Matrix.tendsto_riccatiIter_zero hQ.posSemidef hR hstabAT
  refine ⟨⟨Pstar, hPstar_ss, fun P hP ↦ hPstar_uniq P
    ((isSteadyStateKalmanPredictor_iff_isStabilizingDARE_transpose A C hQ.posSemidef hR P).mp hP)⟩,
    Pstar, hPstar_pos, hPstar_ss, hconv⟩

/-- System matrix $\mathbf{A}$ of the Section 3.4 two-state benchmark (Equation (56)). -/
def exampleKalmanA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 0.5 | 0, 1 => 0 | 1, 0 => -1 | 1, 1 => 1.5

/-- Input matrix $\mathbf{B}$ of the Section 3.4 two-state benchmark (Equation (56)). -/
def exampleKalmanB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun | 0, 0 => 0.5 | 1, 0 => 0.1

/-- Output matrix $\mathbf{C} = [1 \ \ 0.5]$ of the Section 3.4 two-state benchmark
(Equation (56)). -/
def exampleKalmanC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0.5

/-- **Observability of the Section 3.4 two-state benchmark $(A, C)$**:
$C x = 0$ and $C A x = 0$ force $x = 0$. -/
theorem isObservable_exampleKalman : Matrix.IsObservable exampleKalmanA exampleKalmanC := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := congr_fun (hx 0) 0
  have h1 := congr_fun (hx 1) 0
  simp only [pow_zero, pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    exampleKalmanA, exampleKalmanC, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
    Pi.zero_apply, Fin.isValue] at h0 h1
  norm_num at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

/-- **Instantiation of steady-state Kalman predictor existence, uniqueness, and convergence
on the Section 3.4 two-state benchmark** with $Q = I_2$ and $R = I_1$. -/
theorem existsUnique_steadyStateKalmanPredictor_example :
    (∃! P : Matrix (Fin 2) (Fin 2) ℝ,
        IsSteadyStateKalmanPredictor exampleKalmanA exampleKalmanC 1 1 P) ∧
      ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧
        IsSteadyStateKalmanPredictor exampleKalmanA exampleKalmanC 1 1 P ∧
        Filter.Tendsto
          (predictorKalmanCovTV (fun _ ↦ exampleKalmanA)
            (fun _ ↦ exampleKalmanC) (fun _ ↦ 1) (fun _ ↦ 1) 0)
          Filter.atTop (nhds P) :=
  existsUnique_steadyStateKalmanPredictor exampleKalmanA exampleKalmanC
    isObservable_exampleKalman Matrix.PosDef.one Matrix.PosDef.one

end SteadyStateKalmanPredictor

end Papers.arxiv_2308_15798
