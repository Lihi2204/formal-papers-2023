module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v1, https://arxiv.org/abs/2309.12758v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12758.LongTermStagewise

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# LQR Completion of Squares and DARE Optimal Value Lower Bounds

Formalization of the discrete-time LQR completion-of-squares identities (`\eqref{eq:EJ}`) and
the DARE value-function lower bounds (`\eqref{eq:Vopt_lb}`) of Robert D. McAllister and Peyman
Mohajerin Esfahani, *Distributionally Robust Model Predictive Control: Closed-loop Guarantees
and Scalable Algorithms*, `arXiv:2309.12758v1` (`paper.tex`, `753-768` and `807-817`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».lqrDetResidual`, `lqrDistResidual`, `lqrDistResidualMatrix`,
  `lqrStackedHessian`: deterministic and disturbance LQR feedback residual operators and stacked
  Hessian.
- `Papers.«arxiv-2309.12758».detHorizonCost_eq_dare_completion`,
  `Papers.«arxiv-2309.12758».integral_paramHorizonCost_dare`,
  `Papers.«arxiv-2309.12758».expectedCostL_eq_dare_completion`,
  `Papers.«arxiv-2309.12758».expectedCostL_dare_diff`: deterministic, product-measure, and
  quadratic-trace LQR completion-of-squares identities (`\eqref{eq:EJ}`, `\eqref{eq:L_diff}`).
- `Papers.«arxiv-2309.12758».worstCaseCost_ge_dare_lowerBound`,
  `Papers.«arxiv-2309.12758».optimalValue_ge_dare_lowerBound`: DARE value-function lower bounds
  (`\eqref{eq:Vopt_lb}`).

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v1`):
- Section 4.3 (`753-768`): `lqrDetResidual`, `lqrDistResidual`, `expectedCostL_eq_dare_completion`,
  `worstCaseCost_ge_dare_lowerBound`, `optimalValue_ge_dare_lowerBound`.
- Section 4.3 (`807-817`): `expectedCostL_dare_diff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_12758

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators MatrixOrder

/-! ### 1. LQR Residuals and Completion-of-Squares Identities -/

section LQRCompletion

/-- Deterministic LQR feedback residual
$v(k) - K_f (\mathbf{A} x + \mathbf{B} \mathbf{v})_k$ at stage $k$ (`paper.tex:761`). -/
noncomputable def lqrDetResidual {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : StateSpace n) (v : StackedInput N m) (k : Fin N) : InputSpace m :=
  unstackSeq v k - (dareGain A B R P).toEuclideanLin
    (WithLp.toLp 2 fun r : Fin n ↦
      (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ v.ofLp) (k.castSucc, r))

theorem lqrDetResidual_def {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : StateSpace n) (v : StackedInput N m) (k : Fin N) :
    lqrDetResidual A B R P x v k = unstackSeq v k - (dareGain A B R P).toEuclideanLin
      (WithLp.toLp 2 fun r : Fin n ↦
        (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ v.ofLp) (k.castSucc, r)) := by rfl

@[simp, grind =]
theorem lqrDetResidual_apply {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : StateSpace n) (v : StackedInput N m) (k : Fin N) (r : Fin m) :
    (lqrDetResidual A B R P x v k).ofLp r = v.ofLp (k, r) -
      ((dareGain A B R P).toEuclideanLin (WithLp.toLp 2 fun s : Fin n ↦
        (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ v.ofLp) (k.castSucc, s))).ofLp r := by
  rw [lqrDetResidual_def, PiLp.sub_apply, unstackSeq_apply]

/-- Disturbance-driven LQR feedback residual
$(\mathbf{M}\mathbf{w})_k - K_f x_k^{(0, \mathbf{M}\mathbf{w}, \mathbf{w})}$ at stage $k$
(`paper.tex:762`). -/
noncomputable def lqrDistResidual {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) (w : Fin N → DistSpace q)
    (k : Fin N) : InputSpace m :=
  policyInput (M, 0) w k - (dareGain A B R P).toEuclideanLin
    (openLoopState A B G 0 (policyInput (M, 0) w) w k.castSucc)

theorem lqrDistResidual_def {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) (w : Fin N → DistSpace q) (k : Fin N) :
    lqrDistResidual A B G R P M w k = policyInput (M, 0) w k - (dareGain A B R P).toEuclideanLin
      (openLoopState A B G 0 (policyInput (M, 0) w) w k.castSucc) := by rfl

/-- Matrix $\mathbf{M} - \mathbf{K}_f (\mathbf{B}\mathbf{M} + \mathbf{G})$ representing the
linear disturbance residual map (`paper.tex:762`). -/
noncomputable def lqrDistResidualMatrix {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ :=
  Matrix.of fun (k, r) (j, c) ↦ M (k, r) (j, c) - ∑ s : Fin n,
    dareGain A B R P r s * (stackedB A B N * M + stackedG A G N) (k.castSucc, s) (j, c)

theorem lqrDistResidualMatrix_def {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) :
    lqrDistResidualMatrix A B G R P M = Matrix.of fun (k, r) (j, c) ↦
      M (k, r) (j, c) - ∑ s : Fin n, dareGain A B R P r s *
        (stackedB A B N * M + stackedG A G N) (k.castSucc, s) (j, c) := by rfl

@[simp, grind =]
theorem lqrDistResidualMatrix_apply {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) (k : Fin N) (r : Fin m)
    (j : Fin N) (c : Fin q) :
    lqrDistResidualMatrix A B G R P M (k, r) (j, c) =
      M (k, r) (j, c) - ∑ s : Fin n, dareGain A B R P r s *
        (stackedB A B N * M + stackedG A G N) (k.castSucc, s) (j, c) := by rfl

/-- Block-diagonal stacked LQR control Hessian $\mathbf{S} = I_N \otimes (R + B' P B)$
(`paper.tex:758`). -/
def lqrStackedHessian {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  Matrix.of fun (k, r) (j, c) ↦ if k = j then Matrix.lqrControlHessian B R P r c else 0

theorem lqrStackedHessian_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    lqrStackedHessian B R P N = Matrix.of fun (k, r) (j, c) ↦
      if k = j then Matrix.lqrControlHessian B R P r c else 0 := by rfl

@[simp, grind =]
theorem lqrStackedHessian_apply {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
    (k j : Fin N) (r c : Fin m) :
    lqrStackedHessian B R P N (k, r) (j, c) =
      if k = j then Matrix.lqrControlHessian B R P r c else 0 := by rfl

/-- Any DARE terminal cost assumption implies `Matrix.riccatiStep A B Q R P = P`. -/
theorem DARETerminalCost.riccatiStep_eq {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)}
    (hdare : DARETerminalCost A B G Q R P Z Xf W) : Matrix.riccatiStep A B Q R P = P := by
  rcases (dareTerminalCost_iff).mp hdare with ⟨_, _, hP_eq, _, _, _⟩
  rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  calc Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A)
      = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q := by abel
    _ = P := hP_eq.symm

/-- Matrix multiplication composes Euclidean linear maps. -/
theorem toEuclideanLin_mul_apply {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃] (M₁ : Matrix ι₁ ι₂ ℝ) (M₂ : Matrix ι₂ ι₃ ℝ)
    (v : EuclideanSpace ℝ ι₃) :
    (M₁ * M₂).toEuclideanLin v = M₁.toEuclideanLin (M₂.toEuclideanLin v) := by
  ext r; simp only [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Coordinate expression $|x|_M^2 = x^\top M x$ for the Euclidean quadratic form. -/
theorem quadForm_eq_dotProduct_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : quadForm M x = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  simp only [quadForm_apply, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial, Matrix.toLpLin_apply, dotProduct, mul_comm]

/-- Congruence identity $|L x|_M^2 = \langle x, L^\top M L x \rangle$. -/
theorem quadForm_mul_matrix {d₁ d₂ : ℕ} (L : Matrix (Fin d₁) (Fin d₂) ℝ)
    (M : Matrix (Fin d₁) (Fin d₁) ℝ) (x : EuclideanSpace ℝ (Fin d₂)) :
    quadForm M (L.toEuclideanLin x) = ⟪x, (Lᵀ * M * L).toEuclideanLin x⟫_ℝ := by
  have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint L
  simp only [conjTranspose_eq_transpose_of_trivial] at h1
  rw [quadForm_apply, ← LinearMap.adjoint_inner_right L.toEuclideanLin, ← h1,
    toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- A finite sum of positive semidefinite quadratic forms is nonnegative. -/
theorem sum_quadForm_nonneg {d N : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (f : Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ ∑ k : Fin N, quadForm M (f k) :=
  Finset.sum_nonneg fun k _ ↦ by
    rw [quadForm_eq_dotProduct_mulVec]; exact hM.dotProduct_mulVec_nonneg _

/-- Polarization expansion $|x + y|_M^2 = |x|_M^2 + |y|_M^2 + 2 \langle x, M y \rangle$ for
symmetric $M$. -/
theorem quadForm_add_symmetric {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    quadForm M (x + y) = quadForm M x + quadForm M y + 2 * ⟪x, M.toEuclideanLin y⟫_ℝ := by
  have hsym : M.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hM)
  rw [quadForm_apply, map_add, inner_add_left, inner_add_right, inner_add_right, ← hsym y x,
    real_inner_comm (M.toEuclideanLin y) x]; simp only [quadForm_apply]; ring

private lemma stackSeq_zero {N d : ℕ} : stackSeq (0 : Fin N → EuclideanSpace ℝ (Fin d)) = 0 := by
  ext ⟨j, c⟩; simp [stackSeq_apply]

private lemma stackSeq_add {N d : ℕ} (u v : Fin N → EuclideanSpace ℝ (Fin d)) :
    stackSeq (u + v) = stackSeq u + stackSeq v := by ext ⟨j, c⟩; simp [stackSeq_apply]

private lemma stackSeq_smul {N d : ℕ} (c : ℝ) (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    stackSeq (c • u) = c • stackSeq u := by ext ⟨j, i⟩; simp [stackSeq_apply]

/-- Continuous linear map stacking a finite disturbance sequence into a Euclidean vector. -/
noncomputable def stackSeqCLM (N q : ℕ) : (Fin N → DistSpace q) →L[ℝ] StackedDist N q :=
  LinearMap.toContinuousLinearMap {
    toFun := stackSeq, map_add' := stackSeq_add
    map_smul' := fun c u ↦ by rw [RingHom.id_apply, stackSeq_smul] }

@[simp, grind =]
theorem stackSeqCLM_apply {N q : ℕ} (w : Fin N → DistSpace q) :
    stackSeqCLM N q w = stackSeq w := by rfl

/-- Under zero disturbance, a causal disturbance-feedback policy applies its nominal sequence. -/
theorem policyInput_zero_dist_eq_unstack {m q N : ℕ}
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) (v : StackedInput N m) :
    policyInput (M, v) 0 = unstackSeq v := by
  ext k r
  have hsp := congrArg (fun z : StackedInput N m ↦ z.ofLp (k, r)) (stackSeq_policyInput (M, v) 0)
  rw [stackSeq_apply, stackSeq_zero, map_zero, zero_add] at hsp
  simpa [unstackSeq_apply] using hsp

private lemma openLoopState_add {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (x₁ x₂ : StateSpace n)
    (u₁ u₂ : Fin N → InputSpace m) (w₁ w₂ : Fin N → DistSpace q) (k : Fin (N + 1)) :
    openLoopState A B G (x₁ + x₂) (u₁ + u₂) (w₁ + w₂) k =
      openLoopState A B G x₁ u₁ w₁ k + openLoopState A B G x₂ u₂ w₂ k := by
  induction k using Fin.induction with
  | zero => simp [openLoopState_zero]
  | succ k ih => simp only [openLoopState_castSucc_succ, ih, Pi.add_apply, map_add]; abel

private lemma policyInput_add_decompose {m q N : ℕ} (θ : PolicyParam N m q)
    (w : Fin N → DistSpace q) : policyInput θ w = unstackSeq θ.2 + policyInput (θ.1, 0) w := by
  ext k r
  have h1 := congrArg (fun z : StackedInput N m ↦ z.ofLp (k, r)) (stackSeq_policyInput θ w)
  have h2 := congrArg (fun z : StackedInput N m ↦ z.ofLp (k, r)) (stackSeq_policyInput (θ.1, 0) w)
  simp only [stackSeq_apply, PiLp.add_apply, add_zero] at h1 h2
  rw [Pi.add_apply, PiLp.add_apply, unstackSeq_apply, h1, h2]; ring

private lemma openLoopState_policyInput_decompose {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (w : Fin N → DistSpace q) (k : Fin (N + 1)) :
    openLoopState A B G x (policyInput θ w) w k =
      openLoopState A B G x (unstackSeq θ.2) 0 k +
        openLoopState A B G 0 (policyInput (θ.1, 0) w) w k := by
  have h := openLoopState_add A B G x 0 (unstackSeq θ.2) (policyInput (θ.1, 0) w) 0 w k
  rwa [add_zero, zero_add, ← policyInput_add_decompose] at h

/-- Equivalent expression for `lqrDetResidual` via the zero-disturbance open-loop state
trajectory. -/
theorem lqrDetResidual_eq_openLoopState {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n)
    (v : StackedInput N m) (k : Fin N) :
    lqrDetResidual A B R P x v k = unstackSeq v k - (dareGain A B R P).toEuclideanLin
      (openLoopState A B G x (unstackSeq v) 0 k.castSucc) := by
  rw [lqrDetResidual_def]; congr 2; ext r
  have h0 := openLoopState_eq_stacked A B G x ((0 : Matrix _ _ ℝ), v) 0 k.castSucc r
  rw [policyInput_zero_dist_eq_unstack, stackSeq_zero] at h0
  rw [h0, show (0 : StackedDist N q).ofLp = 0 from rfl, Matrix.mulVec_zero, add_zero]

/-- At stage $k = 0$, `lqrDetResidual` reduces to $v(0) - K_f x$. -/
theorem lqrDetResidual_zero {n m N : ℕ} (hN : 1 ≤ N) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : StateSpace n) (v : StackedInput N m) :
    lqrDetResidual A B R P x v ⟨0, hN⟩ =
      unstackSeq v ⟨0, hN⟩ - (dareGain A B R P).toEuclideanLin x := by
  rw [lqrDetResidual_eq_openLoopState (G := (0 : Matrix (Fin n) (Fin 0) ℝ)),
    show (⟨0, hN⟩ : Fin N).castSucc = 0 from rfl, openLoopState_zero]

/-- Additivity of `lqrDetResidual` in $(x, \mathbf{v})$. -/
theorem lqrDetResidual_add {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x₁ x₂ : StateSpace n) (v₁ v₂ : StackedInput N m) (k : Fin N) :
    lqrDetResidual A B R P (x₁ + x₂) (v₁ + v₂) k =
      lqrDetResidual A B R P x₁ v₁ k + lqrDetResidual A B R P x₂ v₂ k := by
  have hlin : (WithLp.toLp 2 fun s : Fin n ↦
      (stackedA A N *ᵥ (x₁ + x₂).ofLp + stackedB A B N *ᵥ (v₁ + v₂).ofLp) (k.castSucc, s)) =
      (WithLp.toLp 2 fun s ↦ (stackedA A N *ᵥ x₁.ofLp + stackedB A B N *ᵥ v₁.ofLp)
        (k.castSucc, s)) + (WithLp.toLp 2 fun s ↦
        (stackedA A N *ᵥ x₂.ofLp + stackedB A B N *ᵥ v₂.ofLp) (k.castSucc, s)) := by
    ext s; simp [PiLp.add_apply, Matrix.mulVec_add]; ring
  rw [lqrDetResidual_def, lqrDetResidual_def, lqrDetResidual_def, hlin, map_add]
  ext r; simp only [PiLp.sub_apply, PiLp.add_apply, unstackSeq_apply]; ring

/-- Homogeneity of `lqrDetResidual` in $(x, \mathbf{v})$. -/
theorem lqrDetResidual_smul {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x : StateSpace n) (v : StackedInput N m) (k : Fin N) :
    lqrDetResidual A B R P (c • x) (c • v) k = c • lqrDetResidual A B R P x v k := by
  have hlin : (WithLp.toLp 2 fun s : Fin n ↦
      (stackedA A N *ᵥ (c • x).ofLp + stackedB A B N *ᵥ (c • v).ofLp) (k.castSucc, s)) =
      c • (WithLp.toLp 2 fun s : Fin n ↦
        (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ v.ofLp) (k.castSucc, s)) := by
    ext s; simp [PiLp.smul_apply, Matrix.mulVec_smul]; ring
  rw [lqrDetResidual_def, lqrDetResidual_def, hlin, map_smul]
  ext r; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unstackSeq_apply]; ring

/-- Linear representation of `lqrDistResidual` via `lqrDistResidualMatrix`. -/
theorem lqrDistResidual_apply_eq_matrix {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) (w : Fin N → DistSpace q)
    (k : Fin N) (r : Fin m) :
    (lqrDistResidual A B G R P M w k).ofLp r =
      (lqrDistResidualMatrix A B G R P M *ᵥ (stackSeq w).ofLp) (k, r) := by
  rw [lqrDistResidual_def, PiLp.sub_apply]
  have hpi : (policyInput (M, 0) w k).ofLp r = (M *ᵥ (stackSeq w).ofLp) (k, r) := by
    have hsp := congrArg (fun z : StackedInput N m ↦ z.ofLp (k, r)) (stackSeq_policyInput (M, 0) w)
    rw [stackSeq_apply] at hsp; simpa [PiLp.add_apply, Matrix.toLpLin_apply] using hsp
  have hst : ((dareGain A B R P).toEuclideanLin
      (openLoopState A B G 0 (policyInput (M, 0) w) w k.castSucc)).ofLp r =
      ∑ s : Fin n, dareGain A B R P r s *
        ((stackedB A B N * M + stackedG A G N) *ᵥ (stackSeq w).ofLp) (k.castSucc, s) := by
    rw [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]
    change (dareGain A B R P *ᵥ
      (openLoopState A B G 0 (policyInput (M, 0) w) w k.castSucc).ofLp) r = _
    rw [Matrix.mulVec_apply, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (dareGain A B R P r s * ·) ?_
    rw [openLoopState_eq_stacked]
    change (stackedA A N *ᵥ (0 : StateSpace n).ofLp +
        stackedB A B N *ᵥ (0 : StackedInput N m).ofLp +
        (stackedB A B N * M + stackedG A G N) *ᵥ (stackSeq w).ofLp) (k.castSucc, s) = _
    rw [show (0 : StateSpace n).ofLp = 0 from rfl, show (0 : StackedInput N m).ofLp = 0 from rfl,
      Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, zero_add]
  rw [hpi, hst]
  simp only [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, Matrix.row_apply,
    lqrDistResidualMatrix_apply, stackSeq_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring

private noncomputable def lqrDistResidualCLM {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) (k : Fin N) :
    (Fin N → DistSpace q) →L[ℝ] InputSpace m :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w ↦ lqrDistResidual A B G R P M w k
    map_add' := fun w₁ w₂ ↦ by
      ext r; simp only [lqrDistResidual_apply_eq_matrix, PiLp.add_apply,
        show (stackSeq (w₁ + w₂)).ofLp = (stackSeq w₁).ofLp + (stackSeq w₂).ofLp from
          congrArg WithLp.ofLp (stackSeq_add w₁ w₂), Matrix.mulVec_add, Pi.add_apply]
    map_smul' := fun c w ↦ by
      ext r; simp only [lqrDistResidual_apply_eq_matrix, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply, show (stackSeq (c • w)).ofLp = c • (stackSeq w).ofLp from
          congrArg WithLp.ofLp (stackSeq_smul c w), Matrix.mulVec_smul, Pi.smul_apply] }

private lemma lqrDistResidualCLM_apply {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) (k : Fin N) (w : Fin N → DistSpace q) :
    lqrDistResidualCLM A B G R P M k w = lqrDistResidual A B G R P M w k := rfl

/-- Single-step LQR completion-of-squares identity with additive disturbance:
$\ell(x, u) + |A x + B u + G w|_P^2 - |x|_P^2 =
|u - K_f x|_S^2 + |G w|_P^2 + 2 \langle A x + B u, P G w \rangle$. -/
theorem stageCost_add_terminalCost_sub_of_dare {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (hP : P.PosSemidef)
    (hricc : Matrix.riccatiStep A B Q R P = P) (x : StateSpace n) (u : InputSpace m)
    (w : DistSpace q) :
    stageCost Q R x u +
        terminalCost P (A.toEuclideanLin x + B.toEuclideanLin u + G.toEuclideanLin w) -
        terminalCost P x =
      quadForm (Matrix.lqrControlHessian B R P) (u - (dareGain A B R P).toEuclideanLin x) +
        quadForm P (G.toEuclideanLin w) +
        2 * ⟪A.toEuclideanLin x + B.toEuclideanLin u, P.toEuclideanLin (G.toEuclideanLin w)⟫_ℝ := by
  let y : StateSpace n := A.toEuclideanLin x + B.toEuclideanLin u
  have hcomp := Matrix.lqr_step_completion_of_squares A B Q hR hP x.ofLp u.ofLp
  rw [hricc] at hcomp
  have hudiff : (u - (dareGain A B R P).toEuclideanLin x).ofLp =
      u.ofLp + Matrix.lqrGain A B R P *ᵥ x.ofLp := by
    ext r; simp only [PiLp.sub_apply, dareGain_eq_neg_lqrGain, Matrix.toLpLin_apply,
      Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply]; ring
  have hstage : stageCost Q R x u = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := by
    rw [stageCost_apply, ← quadForm_apply, ← quadForm_apply, quadForm_eq_dotProduct_mulVec,
      quadForm_eq_dotProduct_mulVec]
  rw [show A.toEuclideanLin x + B.toEuclideanLin u + G.toEuclideanLin w = y + G.toEuclideanLin w
    from rfl, terminalCost_def, quadForm_add_symmetric hP.isHermitian.isSymm, hstage,
    quadForm_eq_dotProduct_mulVec P y, show y.ofLp = A *ᵥ x.ofLp + B *ᵥ u.ofLp from rfl,
    quadForm_eq_dotProduct_mulVec P x,
    quadForm_eq_dotProduct_mulVec (Matrix.lqrControlHessian B R P), hudiff]
  linarith

private lemma sum_fin_succ_sub_castSucc {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0 := by
  have h1 := Fin.sum_univ_succ f; have h2 := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]; linarith

/-- Deterministic $N$-step LQR completion-of-squares identity (`paper.tex:756`). -/
theorem detHorizonCost_eq_dare_completion {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (hP : P.PosSemidef)
    (hricc : Matrix.riccatiStep A B Q R P = P) (x : StateSpace n) (u : Fin N → InputSpace m)
    (w : Fin N → DistSpace q) :
    detHorizonCost A B G Q R P x u w =
      terminalCost P x +
        ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P)
          (u k - (dareGain A B R P).toEuclideanLin (openLoopState A B G x u w k.castSucc)) +
        ∑ k : Fin N, quadForm P (G.toEuclideanLin (w k)) +
        2 * ∑ k : Fin N,
          ⟪A.toEuclideanLin (openLoopState A B G x u w k.castSucc) + B.toEuclideanLin (u k),
            P.toEuclideanLin (G.toEuclideanLin (w k))⟫_ℝ := by
  let xs := openLoopState A B G x u w
  have hstep (k : Fin N) :
      stageCost Q R (xs k.castSucc) (u k) +
          (terminalCost P (xs k.succ) - terminalCost P (xs k.castSucc)) =
        quadForm (Matrix.lqrControlHessian B R P)
            (u k - (dareGain A B R P).toEuclideanLin (xs k.castSucc)) +
          quadForm P (G.toEuclideanLin (w k)) +
          2 * ⟪A.toEuclideanLin (xs k.castSucc) + B.toEuclideanLin (u k),
            P.toEuclideanLin (G.toEuclideanLin (w k))⟫_ℝ := by
    dsimp only [xs]; rw [openLoopState_castSucc_succ]
    linarith [stageCost_add_terminalCost_sub_of_dare (G := G) hR hP hricc
      (openLoopState A B G x u w k.castSucc) (u k) (w k)]
  have hsum := Finset.sum_congr rfl (s₁ := (Finset.univ : Finset (Fin N))) fun k _ ↦ hstep k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; dsimp only [xs] at hsum
  rw [sum_fin_succ_sub_castSucc (fun k ↦ terminalCost P (openLoopState A B G x u w k)),
    openLoopState_zero] at hsum
  rw [detHorizonCost_def]; linarith

/-- Pointwise DARE completion-of-squares identity for parameterized cost $J(x, \theta, \mathbf{w})$
(`paper.tex:759-763`). -/
theorem paramHorizonCost_eq_dare_completion {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (hP : P.PosSemidef)
    (hricc : Matrix.riccatiStep A B Q R P = P) (x : StateSpace n) (θ : PolicyParam N m q)
    (w : Fin N → DistSpace q) :
    paramHorizonCost A B G Q R P x θ w =
      terminalCost P x +
        ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P) (lqrDetResidual A B R P x θ.2 k) +
        ∑ k : Fin N,
          quadForm (Matrix.lqrControlHessian B R P) (lqrDistResidual A B G R P θ.1 w k) +
        2 * ∑ k : Fin N, ⟪lqrDetResidual A B R P x θ.2 k,
          (Matrix.lqrControlHessian B R P).toEuclideanLin
            (lqrDistResidual A B G R P θ.1 w k)⟫_ℝ +
        ∑ k : Fin N, quadForm P (G.toEuclideanLin (w k)) +
        2 * ∑ k : Fin N,
          ⟪A.toEuclideanLin (openLoopState A B G x (policyInput θ w) w k.castSucc) +
              B.toEuclideanLin (policyInput θ w k),
            P.toEuclideanLin (G.toEuclideanLin (w k))⟫_ℝ := by
  have hS_symm : (Matrix.lqrControlHessian B R P).IsSymm :=
    Matrix.isSymm_lqrControlHessian B hR.isHermitian.isSymm hP.isHermitian.isSymm
  have hres (k : Fin N) :
      policyInput θ w k - (dareGain A B R P).toEuclideanLin
          (openLoopState A B G x (policyInput θ w) w k.castSucc) =
        lqrDetResidual A B R P x θ.2 k + lqrDistResidual A B G R P θ.1 w k := by
    rw [openLoopState_policyInput_decompose, policyInput_add_decompose, map_add,
      lqrDetResidual_eq_openLoopState (G := G), lqrDistResidual_def]
    simp only [Pi.add_apply]; abel
  rw [paramHorizonCost_def, detHorizonCost_eq_dare_completion hR hP hricc]
  simp_rw [hres, quadForm_add_symmetric hS_symm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma paramHorizonCost_zero_dist_eq {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (hP : P.PosSemidef)
    (hricc : Matrix.riccatiStep A B Q R P = P) (x : StateSpace n) (θ : PolicyParam N m q) :
    paramHorizonCost A B G Q R P x θ 0 = terminalCost P x + ∑ k : Fin N,
      quadForm (Matrix.lqrControlHessian B R P) (lqrDetResidual A B R P x θ.2 k) := by
  rw [paramHorizonCost_eq_dare_completion hR hP hricc]
  have hdist0 (k : Fin N) : lqrDistResidual A B G R P θ.1 0 k = 0 :=
    (lqrDistResidualCLM A B G R P θ.1 k).map_zero
  simp [hdist0]

/-- Difference of expected quadratic-trace objectives `\eqref{eq:L_diff}` (`paper.tex:808-812`):
$L(x_1, (\mathbf{M}, \mathbf{v}_1), \mathbf{\Sigma}) -
L(x_2, (\mathbf{M}, \mathbf{v}_2), \mathbf{\Sigma})$ cancels all disturbance terms. -/
theorem expectedCostL_dare_diff {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hcost : PosSemidefCost Q R P) (hR : R.PosDef)
    (hricc : Matrix.riccatiStep A B Q R P = P) (x₁ x₂ : StateSpace n)
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) (v₁ v₂ : StackedInput N m)
    (bfSigma : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    expectedCostL A B G Q R P x₁ (M, v₁) bfSigma -
        expectedCostL A B G Q R P x₂ (M, v₂) bfSigma =
      terminalCost P x₁ - terminalCost P x₂ +
        ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P) (lqrDetResidual A B R P x₁ v₁ k) -
        ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P)
          (lqrDetResidual A B R P x₂ v₂ k) := by
  have hP := (posSemidefCost_iff.mp hcost).2.2
  have hzero (x : StateSpace n) (v : StackedInput N m) :
      ‖(costMatrixHx (m := m) A Q P N).toEuclideanLin x +
          (costMatrixHu A B Q R P N).toEuclideanLin v‖ ^ 2 =
        terminalCost P x + ∑ k : Fin N,
          quadForm (Matrix.lqrControlHessian B R P) (lqrDetResidual A B R P x v k) := by
    have hp := paramHorizonCost_eq_norm_sq (A := A) (B := B) (G := G) hcost x (M, v) 0
    rw [stackSeq_zero, map_zero, add_zero] at hp
    rw [← hp, paramHorizonCost_zero_dist_eq hR hP hricc]
  rw [expectedCostL_def, expectedCostL_def, hzero x₁ v₁, hzero x₂ v₂]; ring

private def prefixMask {q N : ℕ} (k : Fin N) (w : Fin N → DistSpace q) : Fin N → DistSpace q :=
  fun j ↦ if (j : ℕ) < k then w j else 0

private lemma policyInput_eq_prefixMask {m q N : ℕ} {θ : PolicyParam N m q}
    (hθ : θ ∈ causalPolicySpace N m q) (w : Fin N → DistSpace q) (k : Fin N) :
    policyInput θ w k = policyInput θ (prefixMask k w) k := by
  rw [mem_causalPolicySpace_iff] at hθ; ext r
  have h1 := congrArg (fun z : StackedInput N m ↦ z.ofLp (k, r)) (stackSeq_policyInput θ w)
  have h2 := congrArg (fun z : StackedInput N m ↦ z.ofLp (k, r))
    (stackSeq_policyInput θ (prefixMask k w))
  simp only [stackSeq_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct,
    Fintype.sum_prod_type, Matrix.row_apply] at h1 h2
  rw [h1, h2]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hj : (j : ℕ) < k
  · simp [prefixMask, hj]
  · rw [hθ k j (Fin.mk_le_mk.mpr (by omega)) r c, zero_mul, zero_mul]

private lemma openLoopState_eq_prefixMask {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n)
    {θ : PolicyParam N m q} (hθ : θ ∈ causalPolicySpace N m q) (w : Fin N → DistSpace q)
    (k : Fin N) :
    openLoopState A B G x (policyInput θ w) w k.castSucc =
      openLoopState A B G x (policyInput θ (prefixMask k w)) (prefixMask k w) k.castSucc := by
  rw [mem_causalPolicySpace_iff] at hθ; ext r
  rw [openLoopState_eq_stacked, openLoopState_eq_stacked]
  simp only [Pi.add_apply, Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type,
    Matrix.row_apply, stackSeq_apply, Matrix.add_apply, Matrix.mul_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hj : (j : ℕ) < k
  · simp [prefixMask, hj]
  · have hG0 : stackedG A G N (k.castSucc, r) (j, c) = 0 := by
      rw [stackedG_apply]; simp [Fin.val_castSucc, hj]
    have hB0 : ∑ i : Fin N, ∑ s : Fin m,
        stackedB A B N (k.castSucc, r) (i, s) * θ.1 (i, s) (j, c) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hi : (i : ℕ) < k
      · rw [hθ i j (Fin.mk_le_mk.mpr (by omega)) s c, mul_zero]
      · rw [stackedB_apply, ite_eq_right_iff.mpr (by simp [Fin.val_castSucc, hi]), zero_mul]
    rw [hB0, hG0, zero_add, zero_mul, zero_mul]

/-- Product measure of finite-second-moment marginals has finite second moment on the identity. -/
theorem memLp_id_pi_aux {M q : ℕ} {ν : Fin M → Measure (DistSpace q)}
    [∀ i, IsProbabilityMeasure (ν i)] (hlp : ∀ i, MemLp id 2 (ν i)) :
    MemLp (id : (Fin M → DistSpace q) → Fin M → DistSpace q) 2 (Measure.pi ν) := by
  let ι (i : Fin M) := (LinearMap.single ℝ (fun _ : Fin M ↦ DistSpace q) i).toContinuousLinearMap
  rw [show (id : (Fin M → DistSpace q) → Fin M → DistSpace q) = fun ω ↦ ∑ i, ι i (ω i) by
    ext ω j c; simp [ι]]
  refine memLp_finsetSum Finset.univ fun i _ ↦ (ι i).comp_memLp' ?_
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (continuous_apply i).measurable.aemeasurable).mp ((measurePreserving_eval ν i).map_eq ▸ hlp i)

private lemma memLp_stackSeq_pi {q N : ℕ} {ν : Fin N → Measure (DistSpace q)}
    [∀ k, IsProbabilityMeasure (ν k)] (hlp : ∀ k, MemLp id 2 (ν k)) :
    MemLp (stackSeq : (Fin N → DistSpace q) → StackedDist N q) 2 (Measure.pi ν) :=
  (stackSeqCLM N q).comp_memLp' (memLp_id_pi_aux hlp)

private lemma integrable_quadForm_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Matrix (Fin d) (Fin d) ℝ) {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ quadForm M (f ω)) μ := by
  have hcoord (i : Fin d) : MemLp (fun ω ↦ (f ω).ofLp i) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hf
  have hsum (ω : Ω) : quadForm M (f ω) =
      ∑ i : Fin d, ∑ j : Fin d, M i j * ((f ω).ofLp j * (f ω).ofLp i) := by
    simp only [quadForm_apply, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hsum]
  exact MeasureTheory.integrable_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _
    fun j _ ↦ ((hcoord j).integrable_mul (hcoord i)).const_mul _

/-- A linear functional of a zero-mean integrable random vector has zero expectation. -/
theorem integral_const_inner_mat_clm_eq_zero {E : Type*} {d₁ d₂ : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {μ : Measure E} (hInt : Integrable id μ) (hZero : ∫ x, x ∂μ = 0)
    (M : Matrix (Fin d₁) (Fin d₂) ℝ) (L : E →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (c : EuclideanSpace ℝ (Fin d₁)) :
    Integrable (fun x ↦ ⟪c, M.toEuclideanLin (L x)⟫_ℝ) μ ∧
      ∫ x, ⟪c, M.toEuclideanLin (L x)⟫_ℝ ∂μ = 0 := by
  let ML := M.toEuclideanLin.toContinuousLinearMap.comp L
  have hInt' : Integrable (fun x ↦ x) μ := hInt
  have hL : Integrable (fun x ↦ ML x) μ := ML.integrable_comp hInt'
  refine ⟨hL.const_inner c, ?_⟩
  change ∫ x, ⟪c, ML x⟫_ℝ ∂μ = 0
  rw [integral_inner hL, ML.integral_comp_comm hInt', hZero, map_zero, inner_zero_right]

/-- A finite sum of cross inner products with a zero-mean integrable vector has zero expectation. -/
theorem integral_sum_two_mul_inner_clm_eq_zero {E : Type*} {d₁ d₂ N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {μ : Measure E} (hInt : Integrable id μ) (hZero : ∫ x, x ∂μ = 0)
    (M : Matrix (Fin d₁) (Fin d₂) ℝ) (L : Fin N → E →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (c : Fin N → EuclideanSpace ℝ (Fin d₁)) :
    Integrable (fun x ↦ ∑ k : Fin N, 2 * ⟪c k, M.toEuclideanLin (L k x)⟫_ℝ) μ ∧
      ∫ x, ∑ k : Fin N, 2 * ⟪c k, M.toEuclideanLin (L k x)⟫_ℝ ∂μ = 0 := by
  have hc (k : Fin N) := integral_const_inner_mat_clm_eq_zero hInt hZero M (L k) (c k)
  refine ⟨MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hc k).1.const_mul 2, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hc k).1.const_mul 2]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, (hc k).2, mul_zero]

private lemma integral_quadForm_eval_pi {d M : ℕ} (Qmat : Matrix (Fin d) (Fin d) ℝ)
    (ν : Fin M → Measure (EuclideanSpace ℝ (Fin d))) [∀ k, IsProbabilityMeasure (ν k)]
    (hlp : ∀ k, MemLp id 2 (ν k)) (k : Fin M) :
    Integrable (fun w : Fin M → EuclideanSpace ℝ (Fin d) ↦ ⟪w k, Qmat.toEuclideanLin (w k)⟫_ℝ)
        (Measure.pi ν) ∧
      ∫ w, ⟪w k, Qmat.toEuclideanLin (w k)⟫_ℝ ∂(Measure.pi ν) =
        (Qmat * secondMomentMatrix (ν k)).trace := by
  have hq := integral_quadForm_eq_trace_secondMoment Qmat (hlp k)
  have hev := (continuous_apply k).measurable.aemeasurable (μ := Measure.pi ν)
  have hqm : Integrable (fun w ↦ ⟪w, Qmat.toEuclideanLin w⟫_ℝ) ((Measure.pi ν).map (· k)) :=
    (measurePreserving_eval ν k).map_eq.symm ▸ hq.1
  refine ⟨(integrable_map_measure hqm.aestronglyMeasurable hev).mp hqm, ?_⟩
  rw [← integral_map hev hqm.aestronglyMeasurable, (measurePreserving_eval ν k).map_eq, hq.2]

/-- Each open-loop state along a causal affine policy is an affine continuous map of the
disturbance sequence. -/
theorem openLoopState_policyInput_affine {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (k : Fin (N + 1)) :
    ∃ (c : StateSpace n) (L : (Fin N → DistSpace q) →L[ℝ] StateSpace n),
      ∀ w, openLoopState A B G x (policyInput θ w) w k = c + L w := by
  let c : StateSpace n := WithLp.toLp 2 fun r : Fin n ↦
    (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ θ.2.ofLp) (k, r)
  let M_y : Matrix (Fin n) (Fin N × Fin q) ℝ := Matrix.of fun r jc ↦
    (stackedB A B N * θ.1 + stackedG A G N) (k, r) jc
  refine ⟨c, M_y.toEuclideanLin.toContinuousLinearMap.comp (stackSeqCLM N q), fun w ↦ ?_⟩
  ext r; rw [openLoopState_eq_stacked, PiLp.add_apply]
  change _ = c.ofLp r + (M_y.toEuclideanLin (stackSeq w)).ofLp r
  simp only [c, M_y, Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply, Matrix.mulVec_apply,
    dotProduct, Matrix.row_apply, Matrix.of_apply, Pi.add_apply]

private lemma policyInput_affine {m q N : ℕ} (θ : PolicyParam N m q) (k : Fin N) :
    ∃ (c : InputSpace m) (L : (Fin N → DistSpace q) →L[ℝ] InputSpace m),
      ∀ w, policyInput θ w k = c + L w := by
  let c : InputSpace m := unstackSeq θ.2 k
  let M_u : Matrix (Fin m) (Fin N × Fin q) ℝ := Matrix.of fun r jc ↦ θ.1 (k, r) jc
  refine ⟨c, M_u.toEuclideanLin.toContinuousLinearMap.comp (stackSeqCLM N q), fun w ↦ ?_⟩
  ext r
  have hsp := congrArg (fun z : StackedInput N m ↦ z.ofLp (k, r)) (stackSeq_policyInput θ w)
  rw [stackSeq_apply] at hsp; rw [hsp, PiLp.add_apply]
  change (θ.1.toEuclideanLin (stackSeq w)).ofLp (k, r) + θ.2.ofLp (k, r) =
    c.ofLp r + (M_u.toEuclideanLin (stackSeq w)).ofLp r
  simp only [c, unstackSeq_apply, M_u, Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply,
    Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.of_apply]; ring

private lemma pi_eval_zero_mean {q N : ℕ} (ν : Fin N → Measure (DistSpace q))
    [∀ k, IsProbabilityMeasure (ν k)] (hmean : ∀ k, ∫ w, w ∂(ν k) = 0) (k : Fin N) :
    ∫ w : Fin N → DistSpace q, w k ∂(Measure.pi ν) = 0 := by
  have hev := (continuous_apply k).measurable.aemeasurable (μ := Measure.pi ν)
  rw [show (∫ w : Fin N → DistSpace q, w k ∂(Measure.pi ν)) =
      ∫ w, id (w k) ∂(Measure.pi ν) from rfl,
    ← integral_map hev aestronglyMeasurable_id, (measurePreserving_eval ν k).map_eq]
  simp only [id_eq, hmean k]

/-- Product-measure DARE completion-of-squares identity (`paper.tex:756, 760-763`) for any
causal policy $\theta \in \Theta$ and any product probability measure $\mathbb{P} = \prod_k \nu_k$
with zero-mean $L^2$ marginals. -/
theorem integral_paramHorizonCost_dare {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (hP : P.PosSemidef)
    (hricc : Matrix.riccatiStep A B Q R P = P) (x : StateSpace n) {θ : PolicyParam N m q}
    (hθ : θ ∈ causalPolicySpace N m q) (ν : Fin N → Measure (DistSpace q))
    [∀ k, IsProbabilityMeasure (ν k)]
    (hmean : ∀ k, Integrable id (ν k) ∧ ∫ w, w ∂(ν k) = 0) (hlp : ∀ k, MemLp id 2 (ν k)) :
    Integrable (fun w ↦ ∑ k : Fin N,
        quadForm (Matrix.lqrControlHessian B R P) (lqrDistResidual A B G R P θ.1 w k))
        (Measure.pi ν) ∧
      ∫ w, paramHorizonCost A B G Q R P x θ w ∂(Measure.pi ν) =
        terminalCost P x +
          ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P) (lqrDetResidual A B R P x θ.2 k) +
          ∫ w, ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P)
            (lqrDistResidual A B G R P θ.1 w k) ∂(Measure.pi ν) +
          ∑ k : Fin N, (Gᵀ * P * G * secondMomentMatrix (ν k)).trace := by
  let μ := Measure.pi ν; let S := Matrix.lqrControlHessian B R P
  have hlp_id := memLp_id_pi_aux hlp
  have hmean_id : Integrable (id : (Fin N → DistSpace q) → Fin N → DistSpace q) μ ∧
      ∫ w, w ∂μ = 0 := by
    refine ⟨hlp_id.integrable one_le_two, ?_⟩; ext k c
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ DistSpace q)
      k).integral_comp_comm (hlp_id.integrable one_le_two)
    dsimp only [ContinuousLinearMap.proj_apply] at hp
    have he : (∫ w, w ∂μ) k = 0 := hp.symm ▸ pi_eval_zero_mean ν (fun j ↦ (hmean j).2) k
    simp [he]
  have hdist_q_int :
      Integrable (fun w ↦ ∑ k : Fin N, quadForm S (lqrDistResidual A B G R P θ.1 w k)) μ :=
    MeasureTheory.integrable_finsetSum _ fun k _ ↦
      integrable_quadForm_memLp S ((lqrDistResidualCLM A B G R P θ.1 k).comp_memLp' hlp_id)
  have hcross_det_sum := integral_sum_two_mul_inner_clm_eq_zero hmean_id.1 hmean_id.2 S
    (lqrDistResidualCLM A B G R P θ.1) (lqrDetResidual A B R P x θ.2)
  simp_rw [lqrDistResidualCLM_apply, ← Finset.mul_sum] at hcross_det_sum
  have hG_quad_sum :
      Integrable (fun w ↦ ∑ k : Fin N, quadForm P (G.toEuclideanLin (w k))) μ ∧
      ∫ w, ∑ k : Fin N, quadForm P (G.toEuclideanLin (w k)) ∂μ =
        ∑ k : Fin N, (Gᵀ * P * G * secondMomentMatrix (ν k)).trace := by
    have hq (k : Fin N) := integral_quadForm_eval_pi (Gᵀ * P * G) ν hlp k
    simp_rw [← quadForm_mul_matrix G P] at hq
    refine ⟨MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hq k).1, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hq k).1]
    exact Finset.sum_congr rfl fun k _ ↦ (hq k).2
  have hP_symm : P.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  have hGadj : G.toEuclideanLin.adjoint = Gᵀ.toEuclideanLin := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint G).symm
  have hind := ProbabilityTheory.iIndepFun_pi (μ := ν) fun _ ↦ aemeasurable_id
  have hcross_w (k : Fin N) :
      Integrable (fun w ↦ 2 * ⟪A.toEuclideanLin (openLoopState A B G x (policyInput θ w) w
        k.castSucc) + B.toEuclideanLin (policyInput θ w k),
        P.toEuclideanLin (G.toEuclideanLin (w k))⟫_ℝ) μ ∧
      ∫ w, 2 * ⟪A.toEuclideanLin (openLoopState A B G x (policyInput θ w) w k.castSucc) +
        B.toEuclideanLin (policyInput θ w k),
        P.toEuclideanLin (G.toEuclideanLin (w k))⟫_ℝ ∂μ = 0 := by
    let Zk : (Fin N → DistSpace q) → DistSpace q := fun w ↦ (Gᵀ * P).toEuclideanLin
      (A.toEuclideanLin (openLoopState A B G x (policyInput θ w) w k.castSucc) +
        B.toEuclideanLin (policyInput θ w k))
    have hinner_eq (w : Fin N → DistSpace q) :
        2 * ⟪A.toEuclideanLin (openLoopState A B G x (policyInput θ w) w k.castSucc) +
          B.toEuclideanLin (policyInput θ w k),
          P.toEuclideanLin (G.toEuclideanLin (w k))⟫_ℝ = 2 * ⟪Zk w, w k⟫_ℝ := by
      congr 1; dsimp only [Zk]
      rw [← hP_symm _ (G.toEuclideanLin (w k)), ← LinearMap.adjoint_inner_left G.toEuclideanLin,
        hGadj, ← toEuclideanLin_mul_apply, real_inner_comm]
    simp_rw [hinner_eq]
    obtain ⟨c_x, L_x, hx_aff⟩ := openLoopState_policyInput_affine A B G x θ k.castSucc
    obtain ⟨c_u, L_u, hu_aff⟩ := policyInput_affine θ k
    let cZ := (Gᵀ * P).toEuclideanLin (A.toEuclideanLin c_x + B.toEuclideanLin c_u)
    let LZ := (Gᵀ * P).toEuclideanLin.toContinuousLinearMap.comp
      (A.toEuclideanLin.toContinuousLinearMap.comp L_x +
        B.toEuclideanLin.toContinuousLinearMap.comp L_u)
    have hZk_eq (w : Fin N → DistSpace q) : Zk w = cZ + LZ w := by
      dsimp only [Zk, cZ, LZ]; rw [hx_aff, hu_aff]
      simp only [ContinuousLinearMap.comp_apply, add_apply, LinearMap.coe_toContinuousLinearMap']
      simp_rw [map_add]; abel
    have hZk_lp : MemLp Zk 2 μ := (show Zk = fun w ↦ cZ + LZ w from funext hZk_eq) ▸
      (memLp_const cZ).add (LZ.comp_memLp' hlp_id)
    let s : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < k
    let φ : (↥s → DistSpace q) → DistSpace q := fun g ↦
      Zk (fun j ↦ if hj : j ∈ s then g ⟨j, hj⟩ else 0)
    have hφ_cont : Continuous φ := by
      have hφ_eq : φ = fun g ↦ cZ + LZ (fun j ↦ if hj : j ∈ s then g ⟨j, hj⟩ else 0) :=
        funext fun g ↦ hZk_eq _
      rw [hφ_eq]; refine continuous_const.add (LZ.continuous.comp (continuous_pi fun j ↦ ?_))
      split_ifs with hj
      · exact continuous_apply (⟨j, hj⟩ : ↥s)
      · exact continuous_const
    have hZk_mask (w : Fin N → DistSpace q) : Zk w = φ (fun j : ↥s ↦ w j.1) := by
      dsimp only [φ, Zk]
      rw [openLoopState_eq_prefixMask A B G x hθ w k, policyInput_eq_prefixMask hθ w k,
        show prefixMask k w = fun j ↦ if hj : j ∈ s then w j else 0 from
          funext fun j ↦ by ext c; simp [prefixMask, s]]
    have hind_Zk : Zk ⟂ᵢ[μ] (fun w ↦ w k) := by
      have hi := iIndepFun_comp_set hind (fun i ↦ (continuous_apply i).measurable)
        (Finset.disjoint_singleton_right.mpr fun h ↦ by simp [s] at h : Disjoint s {k})
        hφ_cont.measurable (ψ := fun g : ↥({k} : Finset (Fin N)) → DistSpace q ↦
          g ⟨k, Finset.mem_singleton_self k⟩) (continuous_apply _).measurable
      change (fun ω : Fin N → DistSpace q ↦ φ (fun i ↦ ω i.1)) ⟂ᵢ[μ] (fun ω ↦ ω k) at hi
      rwa [← show Zk = fun w ↦ φ (fun j : ↥s ↦ w j.1) from funext hZk_mask] at hi
    have hev := (continuous_apply k).measurable.aemeasurable (μ := μ)
    exact integral_two_mul_inner_eq_zero hZk_lp
      ((memLp_map_measure_iff aestronglyMeasurable_id hev).mp
        ((measurePreserving_eval ν k).map_eq ▸ hlp k))
      ((integrable_map_measure aestronglyMeasurable_id hev).mp
        ((measurePreserving_eval ν k).map_eq ▸ (hmean k).1))
      (pi_eval_zero_mean ν (fun j ↦ (hmean j).2) k) hind_Zk
  have hcross_w_sum :
      Integrable (fun w ↦ 2 * ∑ k : Fin N,
        ⟪A.toEuclideanLin (openLoopState A B G x (policyInput θ w) w k.castSucc) +
          B.toEuclideanLin (policyInput θ w k),
          P.toEuclideanLin (G.toEuclideanLin (w k))⟫_ℝ) μ ∧
      ∫ w, 2 * ∑ k : Fin N,
        ⟪A.toEuclideanLin (openLoopState A B G x (policyInput θ w) w k.castSucc) +
          B.toEuclideanLin (policyInput θ w k),
          P.toEuclideanLin (G.toEuclideanLin (w k))⟫_ℝ ∂μ = 0 := by
    simp_rw [Finset.mul_sum]
    refine ⟨MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hcross_w k).1, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hcross_w k).1]
    exact Finset.sum_eq_zero fun k _ ↦ (hcross_w k).2
  let c0 := terminalCost P x + ∑ k : Fin N, quadForm S (lqrDetResidual A B R P x θ.2 k)
  let f2 : (Fin N → DistSpace q) → ℝ := fun w ↦
    ∑ k : Fin N, quadForm S (lqrDistResidual A B G R P θ.1 w k)
  let f3 : (Fin N → DistSpace q) → ℝ := fun w ↦ 2 * ∑ k : Fin N,
    ⟪lqrDetResidual A B R P x θ.2 k, S.toEuclideanLin (lqrDistResidual A B G R P θ.1 w k)⟫_ℝ
  let f4 : (Fin N → DistSpace q) → ℝ := fun w ↦ ∑ k : Fin N, quadForm P (G.toEuclideanLin (w k))
  let f5 : (Fin N → DistSpace q) → ℝ := fun w ↦ 2 * ∑ k : Fin N,
    ⟪A.toEuclideanLin (openLoopState A B G x (policyInput θ w) w k.castSucc) +
      B.toEuclideanLin (policyInput θ w k), P.toEuclideanLin (G.toEuclideanLin (w k))⟫_ℝ
  refine ⟨hdist_q_int, ?_⟩
  have hpt : paramHorizonCost A B G Q R P x θ = fun w ↦ c0 + f2 w + f3 w + f4 w + f5 w := by
    ext w; rw [paramHorizonCost_eq_dare_completion hR hP hricc]
  have hf1 : Integrable (fun _ : Fin N → DistSpace q ↦ c0) μ := integrable_const c0
  have h4 := integral_add ((hf1.add hdist_q_int).add hcross_det_sum.1 |>.add hG_quad_sum.1)
    hcross_w_sum.1
  have h3 := integral_add ((hf1.add hdist_q_int).add hcross_det_sum.1) hG_quad_sum.1
  have h2 := integral_add (hf1.add hdist_q_int) hcross_det_sum.1
  have h1 := integral_add hf1 hdist_q_int
  have hfc : ∫ _ : Fin N → DistSpace q, c0 ∂μ = c0 := by simp
  rw [hpt]; dsimp only [Pi.add_apply] at h1 h2 h3 h4
  linarith [hcross_det_sum.2, hG_quad_sum.2, hcross_w_sum.2]

private lemma integral_stackSeq_quadForm_pi {q N : ℕ}
    (Qmat : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (ν : Fin N → Measure (DistSpace q))
    [∀ k, IsProbabilityMeasure (ν k)]
    (hmean : ∀ k, Integrable id (ν k) ∧ ∫ w, w ∂(ν k) = 0) (hlp : ∀ k, MemLp id 2 (ν k)) :
    ∫ w, ⟪stackSeq w, Qmat.toEuclideanLin (stackSeq w)⟫_ℝ ∂(Measure.pi ν) =
      (Qmat * blockDiagCov fun k ↦ secondMomentMatrix (ν k)).trace := by
  let μ := Measure.pi ν
  have hind := ProbabilityTheory.iIndepFun_pi (μ := ν) fun _ ↦ aemeasurable_id
  have hcoord (p : Fin N × Fin q) : MemLp (fun w : Fin N → DistSpace q ↦ (stackSeq w).ofLp p) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) p).comp_memLp' (memLp_stackSeq_pi hlp)
  have hint_prod (p₁ p₂ : Fin N × Fin q) : Integrable (fun w : Fin N → DistSpace q ↦
      Qmat p₁ p₂ * ((stackSeq w).ofLp p₂ * (stackSeq w).ofLp p₁)) μ :=
    ((hcoord p₂).integrable_mul (hcoord p₁)).const_mul (Qmat p₁ p₂)
  have hinner_eq (w : Fin N → DistSpace q) : ⟪stackSeq w, Qmat.toEuclideanLin (stackSeq w)⟫_ℝ =
      ∑ p₁ : Fin N × Fin q, ∑ p₂ : Fin N × Fin q,
        Qmat p₁ p₂ * ((stackSeq w).ofLp p₂ * (stackSeq w).ofLp p₁) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by ring
  have hcov (i j : Fin N) (r c : Fin q) :
      ∫ w, (w j).ofLp c * (w i).ofLp r ∂μ =
        blockDiagCov (fun k ↦ secondMomentMatrix (ν k)) (j, c) (i, r) := by
    have hev (k : Fin N) := (continuous_apply k).measurable.aemeasurable (μ := μ)
    rw [blockDiagCov_apply]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, secondMomentMatrix_apply]
      rw [← (measurePreserving_eval ν j).map_eq]
      exact (integral_map (hev j) (((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) r).continuous).measurable).aestronglyMeasurable).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
      have hij_ind : (fun w : Fin N → DistSpace q ↦ (w j).ofLp c) ⟂ᵢ[μ]
          (fun w : Fin N → DistSpace q ↦ (w i).ofLp r) := (hind.indepFun hji).comp
        (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable
      rw [hij_ind.integral_fun_mul_eq_mul_integral
        ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp
          (continuous_apply j).measurable).aestronglyMeasurable
        ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp
          (continuous_apply i).measurable).aestronglyMeasurable]
      have hj_int : Integrable (fun w : Fin N → DistSpace q ↦ w j) μ :=
        (integrable_map_measure aestronglyMeasurable_id (hev j)).mp
          ((measurePreserving_eval ν j).map_eq ▸ (hmean j).1)
      have hj0 := (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm hj_int
      rw [pi_eval_zero_mean ν (fun k ↦ (hmean k).2) j, map_zero] at hj0
      change (∫ w, (EuclideanSpace.proj (𝕜 := ℝ) c) (w j) ∂μ) * _ = 0; rw [hj0, zero_mul]
  simp_rw [hinner_eq]
  rw [MeasureTheory.integral_finsetSum _ fun p₁ _ ↦
    MeasureTheory.integrable_finsetSum _ fun p₂ _ ↦ hint_prod p₁ p₂]
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ⟨i, r⟩ _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun p₂ _ ↦ hint_prod (i, r) p₂]
  refine Finset.sum_congr rfl fun ⟨j, c⟩ _ ↦ ?_
  rw [integral_const_mul]; simp only [stackSeq_apply]; rw [hcov i j r c]

/-- Integral of the disturbance-residual quadratic form equals the matrix trace
$\mathrm{tr}\big((\mathbf{M} - \mathbf{K}_f(\mathbf{B}\mathbf{M}+\mathbf{G}))'
\mathbf{S}(\mathbf{M} - \mathbf{K}_f(\mathbf{B}\mathbf{M}+\mathbf{G})) \mathbf{\Sigma}\big)$. -/
theorem integral_quadForm_lqrDistResidual_pi {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ) (ν : Fin N → Measure (DistSpace q))
    [∀ k, IsProbabilityMeasure (ν k)]
    (hmean : ∀ k, Integrable id (ν k) ∧ ∫ w, w ∂(ν k) = 0) (hlp : ∀ k, MemLp id 2 (ν k)) :
    ∫ w, ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P)
        (lqrDistResidual A B G R P M w k) ∂(Measure.pi ν) =
      (((lqrDistResidualMatrix A B G R P M)ᵀ * lqrStackedHessian B R P N *
          lqrDistResidualMatrix A B G R P M) *
        blockDiagCov fun k ↦ secondMomentMatrix (ν k)).trace := by
  let Mres := lqrDistResidualMatrix A B G R P M; let Sbf := lqrStackedHessian B R P N
  have hstack (w : Fin N → DistSpace q) :
      stackSeq (lqrDistResidual A B G R P M w) = Mres.toEuclideanLin (stackSeq w) := by
    ext ⟨k, r⟩; rw [stackSeq_apply, lqrDistResidual_apply_eq_matrix]; rfl
  have hsum_eq (w : Fin N → DistSpace q) :
      ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P) (lqrDistResidual A B G R P M w k) =
        ⟪stackSeq w, (Mresᵀ * Sbf * Mres).toEuclideanLin (stackSeq w)⟫_ℝ := by
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint Mres
    simp only [conjTranspose_eq_transpose_of_trivial] at h1
    have hquad_bf :
        ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P) (lqrDistResidual A B G R P M w k) =
          ⟪stackSeq (lqrDistResidual A B G R P M w),
            Sbf.toEuclideanLin (stackSeq (lqrDistResidual A B G R P M w))⟫_ℝ := by
      simp only [quadForm_apply, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
        star_trivial, Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
        Fintype.sum_prod_type, stackSeq_apply]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦
        congrArg (· * (lqrDistResidual A B G R P M w k).ofLp r) ?_
      rw [Finset.sum_eq_single k]
      · simp [Sbf]
      · intro j _ hjk; dsimp only [Sbf]
        exact Finset.sum_eq_zero fun c _ ↦ by simp [lqrStackedHessian_apply, hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hquad_bf, hstack w, ← LinearMap.adjoint_inner_right Mres.toEuclideanLin, ← h1,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  simp_rw [hsum_eq]; exact integral_stackSeq_quadForm_pi (Mresᵀ * Sbf * Mres) ν hmean hlp

/-- Expected quadratic-trace DARE completion-of-squares identity `\eqref{eq:EJ}`
(`paper.tex:760-763`) for causal $\theta \in \Theta$ and $d \in \mathcal{D}$. -/
theorem expectedCostL_eq_dare_completion {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {W : Set (DistSpace q)}
    (hcost : PosSemidefCost Q R P) (hR : R.PosDef)
    (hricc : Matrix.riccatiStep A B Q R P = P) {d : AmbiguityParam q}
    (hd : d ∈ compatibleAmbiguityParams W) (x : StateSpace n) {θ : PolicyParam N m q}
    (hθ : θ ∈ causalPolicySpace N m q) {S : Fin N → Matrix (Fin q) (Fin q) ℝ}
    (hS : ∀ k, S k ∈ MeasureTheory.gelbrichCovBall d.2 d.1) :
    expectedCostL A B G Q R P x θ (blockDiagCov S) =
      terminalCost P x +
        ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P) (lqrDetResidual A B R P x θ.2 k) +
        (((lqrDistResidualMatrix A B G R P θ.1)ᵀ * lqrStackedHessian B R P N *
            lqrDistResidualMatrix A B G R P θ.1) * blockDiagCov S).trace +
        ∑ k : Fin N, (Gᵀ * P * G * S k).trace := by
  rcases (mem_compatibleAmbiguityParams_iff).mp hd with ⟨_, _, hreal⟩
  have hP := (posSemidefCost_iff.mp hcost).2.2
  choose ν hν_zm hν_lp hν_cov using fun k ↦ hreal (S k) (hS k)
  have hν_gb (k : Fin N) : ν k ∈ gelbrichAmbiguitySet W d :=
    (mem_gelbrichAmbiguitySet_iff).mpr ⟨hν_zm k, hν_lp k, hν_cov k ▸ hS k⟩
  have : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ ((mem_zeroMeanMeasures_iff).mp (hν_zm k)).1
  have hm (k : Fin N) := ((mem_zeroMeanMeasures_iff).mp (hν_zm k)).2.2
  have hpi := (integral_paramHorizonCost_pi (A := A) (B := B) (G := G) hcost x θ ν hν_gb).2
  have hdare_pi := (integral_paramHorizonCost_dare (A := A) (B := B) (G := G) hR hP hricc x hθ ν
    (fun k ↦ ⟨(hm k).1, (hm k).2⟩) hν_lp).2
  have hres_tr := integral_quadForm_lqrDistResidual_pi A B G R P θ.1 ν
    (fun k ↦ ⟨(hm k).1, (hm k).2⟩) hν_lp
  rw [← show (fun k ↦ secondMomentMatrix (ν k)) = S from funext hν_cov, ← hpi, hdare_pi, hres_tr]

/-- Lower bound from `expectedCostL_eq_dare_completion` by dropping the nonnegative disturbance
residual term. -/
theorem expectedCostL_ge_dare_lowerBound {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {W : Set (DistSpace q)}
    (hcost : PosSemidefCost Q R P) (hR : R.PosDef)
    (hricc : Matrix.riccatiStep A B Q R P = P) {d : AmbiguityParam q}
    (hd : d ∈ compatibleAmbiguityParams W) (x : StateSpace n) {θ : PolicyParam N m q}
    (hθ : θ ∈ causalPolicySpace N m q) {S : Fin N → Matrix (Fin q) (Fin q) ℝ}
    (hS : ∀ k, S k ∈ MeasureTheory.gelbrichCovBall d.2 d.1) :
    terminalCost P x +
        ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P) (lqrDetResidual A B R P x θ.2 k) +
        ∑ k : Fin N, (Gᵀ * P * G * S k).trace ≤
      expectedCostL A B G Q R P x θ (blockDiagCov S) := by
  have heq := expectedCostL_eq_dare_completion (A := A) (B := B) (G := G) hcost hR hricc hd x hθ hS
  rcases (mem_compatibleAmbiguityParams_iff).mp hd with ⟨_, _, hreal⟩
  have hP := (posSemidefCost_iff.mp hcost).2.2
  choose ν hν_zm hν_lp hν_cov using fun k ↦ hreal (S k) (hS k)
  have : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ ((mem_zeroMeanMeasures_iff).mp (hν_zm k)).1
  have hm (k : Fin N) := ((mem_zeroMeanMeasures_iff).mp (hν_zm k)).2.2
  have htr := integral_quadForm_lqrDistResidual_pi A B G R P θ.1 ν
    (fun k ↦ ⟨(hm k).1, (hm k).2⟩) hν_lp
  have hnn : 0 ≤ (((lqrDistResidualMatrix A B G R P θ.1)ᵀ * lqrStackedHessian B R P N *
      lqrDistResidualMatrix A B G R P θ.1) * blockDiagCov S).trace := by
    rw [show S = fun k ↦ secondMomentMatrix (ν k) from (funext hν_cov).symm, ← htr]
    exact integral_nonneg fun w ↦
      sum_quadForm_nonneg (Matrix.posDef_lqrControlHessian B hR hP).posSemidef _
  linarith

end LQRCompletion

/-! ### 2. DARE Value Function Lower Bounds -/

section DARELowerBounds

/-- Worst-case cost lower bound `\eqref{eq:Vopt_lb}` (`paper.tex:765-768`) for any causal policy
$\theta \in \Theta$. -/
theorem worstCaseCost_ge_dare_lowerBound {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} (hcost : PosSemidefCost Q R P)
    (hdare : DARETerminalCost A B G Q R P Z Xf W) {d : AmbiguityParam q}
    (hd : d ∈ compatibleAmbiguityParams W) (x : StateSpace n) {θ : PolicyParam N m q}
    (hθ : θ ∈ causalPolicySpace N m q) :
    terminalCost P x +
        ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P) (lqrDetResidual A B R P x θ.2 k) +
        (N : ℝ) * worstCaseStageTrace G P d ≤
      worstCaseCost A B G Q R P d x θ := by
  have hR := ((dareTerminalCost_iff).mp hdare).1; have hricc := hdare.riccatiStep_eq
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  obtain ⟨S_star, hS_mem, _, hS_eq⟩ :=
    exists_isMaxOn_worstCaseStageTrace G P hd_mem.1 hd_mem.2.1
  let S : Fin N → Matrix (Fin q) (Fin q) ℝ := fun _ ↦ S_star
  have hbfS_mem : blockDiagCov S ∈ horizonGelbrichSet N d :=
    (mem_horizonGelbrichSet_iff).mpr ⟨S, fun _ ↦ hS_mem, rfl⟩
  have hle := expectedCostL_ge_dare_lowerBound (A := A) (B := B) (G := G) hcost hR hricc hd x hθ
    (fun _ ↦ hS_mem)
  have hsum_tr : ∑ _ : Fin N, (Gᵀ * P * G * S_star).trace = (N : ℝ) * worstCaseStageTrace G P d :=
    by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS_eq]
  obtain ⟨_, ⟨_, _, hmax, hmax_eq⟩, _, _⟩ :=
    worstCaseCost_eq_sSup_horizonAmbiguitySet (A := A) (B := B) (G := G) hcost hd x θ
  have hupp : expectedCostL A B G Q R P x θ (blockDiagCov S) ≤
      worstCaseCost A B G Q R P d x θ := hmax_eq ▸ hmax hbfS_mem
  linarith

/-- Optimal value lower bound `\eqref{eq:Vopt_lb}` (`paper.tex:765-768`):
$V_d^0(x) \ge |x|_P^2 + N \delta_d$ for all $d \in \mathcal{D}$ and $x \in \mathcal{X}$. -/
theorem optimalValue_ge_dare_lowerBound {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdare : DARETerminalCost A B G Q R P Z Xf W) {d : AmbiguityParam q}
    (hd : d ∈ compatibleAmbiguityParams W) {x : StateSpace n}
    (hx : x ∈ feasibleSet A B G Z Xf W N) :
    terminalCost P x + (N : ℝ) * worstCaseStageTrace G P d ≤
      optimalValue A B G Q R P Z Xf W N d x := by
  have hR := ((dareTerminalCost_iff).mp hdare).1
  have hP := ((dareTerminalCost_iff).mp hdare).2.1.posSemidef
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := (isLeast_optimalValue hreg hd_mem.1 hd_mem.2.1 hx).1
  have hlb := worstCaseCost_ge_dare_lowerBound hcost hdare hd x
    ((mem_feasiblePolicies_iff).mp hθ_mem).1
  have hnn := sum_quadForm_nonneg (Matrix.posDef_lqrControlHessian B hR hP).posSemidef
    (lqrDetResidual A B R P x θ.2)
  linarith

end DARELowerBounds

end Papers.arxiv_2309_12758
