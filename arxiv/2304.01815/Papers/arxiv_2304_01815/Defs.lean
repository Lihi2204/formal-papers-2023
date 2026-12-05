module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Dimitra Panagou,
   "Consolidated Control Barrier Functions: Synthesis and Online Verification via Adaptation
   under Input Constraints", arXiv:2304.01815, https://arxiv.org/abs/2304.01815. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ZeroingControlBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Definitions for Consolidated Control Barrier Functions (`arXiv:2304.01815`)

Core definitions and API lemmas for Mitchell Black and Dimitra Panagou,
*"Consolidated Control Barrier Functions: Synthesis and Online Verification via Adaptation under
Input Constraints"* (`arXiv:2304.01815`):

1. **Matrix-vector operations, coercivity, and differential operators** (`matMulVec`,
   `IsMatrixLowerBound`, `gradOf`, `hessOf`, `mixedGradT`, `mixedGradX`).
2. **Predictor-corrector interior point optimization** (Section 2.1: `feasibleSet`,
   `strictFeasibleSet`, `logBarrierObj`, `SatisfiesBarrierStrongConvex`, `predictorCorrectorRhs`).
3. **Time-varying control barrier functions** (Section 2.2: `inputBox`, `constraintSafeSet`,
   `completeConstraintSet`, `cbfDeriv`, `IsTimeVaryingCBF`, `cbfControlSet`).
4. **Consolidated CBFs and adaptation law** (Section 3: `IsClassLL`, `consolidatedCBF`,
   `ccbfSafeSet`, `ccbfDeriv`, `ccbfControlSet`, `lieTime`, `lieDrift`, `lieControl`, `phiGradH`,
   `phiGradW`, `ccbfFilterDrift`, `ccbfFilterGain`, `weightConstraint`, `weightFeasibleSet`,
   `weightStrictFeasibleSet`, `weightBarrierObj`, `adaptationMu`, `adaptationNu`, `adaptationLaw`,
   `SatisfiesFilterError`, `SatisfiesFilterErrorLiteral`).
5. **C-CBF-QP control law** (Section 4.1: `ccbfQPObj`, `IsCCBFQPOpt`, `qpConstraint`,
   `qpInputConstraintLiteral`).

## Main declarations

* `Papers.arxiv_2304_01815.matMulVec`, `Papers.arxiv_2304_01815.IsMatrixLowerBound`.
* `Papers.arxiv_2304_01815.feasibleSet`, `Papers.arxiv_2304_01815.strictFeasibleSet`,
  `Papers.arxiv_2304_01815.logBarrierObj`, `Papers.arxiv_2304_01815.predictorCorrectorRhs`.
* `Papers.arxiv_2304_01815.inputBox`, `Papers.arxiv_2304_01815.constraintSafeSet`,
  `Papers.arxiv_2304_01815.completeConstraintSet`, `Papers.arxiv_2304_01815.cbfDeriv`,
  `Papers.arxiv_2304_01815.IsTimeVaryingCBF`, `Papers.arxiv_2304_01815.cbfControlSet`.
* `Papers.arxiv_2304_01815.IsClassLL`, `Papers.arxiv_2304_01815.consolidatedCBF`,
  `Papers.arxiv_2304_01815.ccbfSafeSet`, `Papers.arxiv_2304_01815.ccbfDeriv`,
  `Papers.arxiv_2304_01815.ccbfControlSet`.
* `Papers.arxiv_2304_01815.weightConstraint`, `Papers.arxiv_2304_01815.weightFeasibleSet`,
  `Papers.arxiv_2304_01815.weightBarrierObj`, `Papers.arxiv_2304_01815.adaptationMu`,
  `Papers.arxiv_2304_01815.adaptationNu`, `Papers.arxiv_2304_01815.adaptationLaw`,
  `Papers.arxiv_2304_01815.SatisfiesFilterError`,
  `Papers.arxiv_2304_01815.SatisfiesFilterErrorLiteral`.
* `Papers.arxiv_2304_01815.ccbfQPObj`, `Papers.arxiv_2304_01815.IsCCBFQPOpt`,
  `Papers.arxiv_2304_01815.qpConstraint`,
  `Papers.arxiv_2304_01815.qpInputConstraintLiteral`.
-/

public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2304_01815

/-! ## 1. Matrix-Vector Operations, Coercivity, and Differential Operators -/

section LinearAndCalc

/-- Action of an `r × c` real matrix on a Euclidean vector in `ℝ^c`. -/
noncomputable def matMulVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (v : EuclideanSpace ℝ (Fin c)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

/-- Definitional equality for `matMulVec`. -/
theorem matMulVec_def {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (v : EuclideanSpace ℝ (Fin c)) :
    matMulVec M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by rfl

/-- Coordinate evaluation of `matMulVec`. -/
@[simp] theorem matMulVec_apply {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (v : EuclideanSpace ℝ (Fin c)) (i : Fin r) :
    (matMulVec M v).ofLp i = ∑ j : Fin c, M i j * v.ofLp j := by
  simp [matMulVec, Matrix.mulVec, dotProduct]

/-- `matMulVec` of the zero vector is zero. -/
@[simp] theorem matMulVec_zero {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    matMulVec M 0 = 0 := by
  ext i; simp

/-- `matMulVec` of the identity matrix is the identity map. -/
@[simp] theorem matMulVec_one {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    matMulVec (1 : Matrix (Fin p) (Fin p) ℝ) v = v := by
  ext i; simp [matMulVec]

/-- `matMulVec` distributes over vector addition. -/
@[simp] theorem matMulVec_add {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (u v : EuclideanSpace ℝ (Fin c)) :
    matMulVec M (u + v) = matMulVec M u + matMulVec M v := by
  ext i; simp [mul_add, Finset.sum_add_distrib]

/-- `matMulVec` commutes with negation. -/
@[simp] theorem matMulVec_neg {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (v : EuclideanSpace ℝ (Fin c)) :
    matMulVec M (-v) = -(matMulVec M v) := by
  ext i; simp [Finset.sum_neg_distrib]

/-- `matMulVec` commutes with scalar multiplication. -/
@[simp] theorem matMulVec_smul {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (a : ℝ) (v : EuclideanSpace ℝ (Fin c)) :
    matMulVec M (a • v) = a • matMulVec M v := by
  ext i; simp [Finset.mul_sum, mul_left_comm]

/-- Associativity of matrix multiplication with `matMulVec`. -/
theorem matMulVec_mul {r k c : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin c) ℝ) (v : EuclideanSpace ℝ (Fin c)) :
    matMulVec (A * B) v = matMulVec A (matMulVec B v) := by
  ext i; simp [matMulVec, Matrix.mulVec_mulVec]

/-- Adjoint identity `⟪u, M v⟫ = ⟪Mᵀ u, v⟫` in `EuclideanSpace`. -/
theorem inner_matMulVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (u : EuclideanSpace ℝ (Fin r)) (v : EuclideanSpace ℝ (Fin c)) :
    ⟪u, matMulVec M v⟫_ℝ = ⟪matMulVec Mᵀ u, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    matMulVec_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Coercivity lower bound `M ⪰ a I` (Section 2, `root.tex:154`):
`a * ‖v‖^2 ≤ ⟪v, M v⟫` for all `v ∈ ℝ^p`. -/
def IsMatrixLowerBound {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (a : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin p), a * ‖v‖ ^ 2 ≤ ⟪v, matMulVec M v⟫_ℝ

/-- Unfolding characterization for `IsMatrixLowerBound`. -/
@[simp] theorem isMatrixLowerBound_iff {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} {a : ℝ} :
    IsMatrixLowerBound M a ↔
      ∀ v : EuclideanSpace ℝ (Fin p), a * ‖v‖ ^ 2 ≤ ⟪v, matMulVec M v⟫_ℝ := by
  rfl

/-- Spatial gradient `∇_y f(t, y)` of a time-varying scalar function `f : ℝ → ℝ^p → ℝ`. -/
noncomputable def gradOf {p : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  gradient (f t) y

/-- Definitional equality for `gradOf`. -/
theorem gradOf_def {p : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    gradOf f t y = gradient (f t) y := by rfl

/-- Spatial Hessian matrix `∇_{yy} f(t, y)` represented as a `p × p` real matrix. -/
noncomputable def hessOf {p : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    (fderiv ℝ (fun z ↦ gradient (f t) z) y (EuclideanSpace.single j 1)).ofLp i

/-- Entry evaluation of `hessOf`. -/
@[simp] theorem hessOf_apply {p : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    hessOf f t y i j =
      (fderiv ℝ (fun z ↦ gradient (f t) z) y (EuclideanSpace.single j 1)).ofLp i := by rfl

/-- Mixed time-space derivative `∇_{yt} f(t, y) = ∂/∂t (∇_y f(t, y))`. -/
noncomputable def mixedGradT {p : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  deriv (fun τ ↦ gradient (f τ) y) t

/-- Definitional equality for `mixedGradT`. -/
theorem mixedGradT_def {p : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    mixedGradT f t y = deriv (fun τ ↦ gradient (f τ) y) t := by rfl

/-- Mixed Jacobian `∇_{wx} Φ(t, w, x) ∈ ℝ^{c × n}` of `w`-gradient with respect to `x`. -/
noncomputable def mixedGradX {c n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin c) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (fderiv ℝ (fun y ↦ gradient (fun v ↦ Φ t v y) w) x (EuclideanSpace.single j 1)).ofLp i

/-- Entry evaluation of `mixedGradX`. -/
@[simp] theorem mixedGradX_apply {c n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin c) (j : Fin n) :
    mixedGradX Φ t w x i j =
      (fderiv ℝ (fun y ↦ gradient (fun v ↦ Φ t v y) w) x
        (EuclideanSpace.single j 1)).ofLp i := by rfl

/-- Coordinatewise basis expansion of a continuous linear map on `EuclideanSpace ℝ (Fin p)`. -/
theorem matMulVec_of_fderiv_eq {p q : ℕ}
    (L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (v : EuclideanSpace ℝ (Fin p)) :
    matMulVec (Matrix.of fun i j ↦ (L (EuclideanSpace.single j 1)).ofLp i) v = L v := by
  have hv : v = ∑ j : Fin p, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  ext i
  simp only [matMulVec_apply, Matrix.of_apply, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end LinearAndCalc

/-! ## 2. Predictor-Corrector Interior Point Optimization (Section 2.1) -/

section InteriorPointDefs

/-- Feasible region `𝒴(t) = {y ∈ ℝ^p | ∀ i, c_i(t, y) ≤ 0}` (Section 2.1, `root.tex:166`). -/
def feasibleSet {p q : ℕ} (c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {y | ∀ i : Fin q, c i t y ≤ 0}

/-- Membership characterization for `feasibleSet`. -/
@[simp] theorem mem_feasibleSet_iff {p q : ℕ}
    {c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin p)} :
    y ∈ feasibleSet c t ↔ ∀ i : Fin q, c i t y ≤ 0 := by rfl

/-- Strict feasible region `{y ∈ ℝ^p | ∀ i, c_i(t, y) < 0}`, where the log-barrier is finite. -/
def strictFeasibleSet {p q : ℕ} (c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {y | ∀ i : Fin q, c i t y < 0}

/-- Membership characterization for `strictFeasibleSet`. -/
@[simp] theorem mem_strictFeasibleSet_iff {p q : ℕ}
    {c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ} {t : ℝ} {y : EuclideanSpace ℝ (Fin p)} :
    y ∈ strictFeasibleSet c t ↔ ∀ i : Fin q, c i t y < 0 := by rfl

/-- Strict feasibility implies feasibility. -/
theorem strictFeasibleSet_subset_feasibleSet {p q : ℕ}
    (c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (t : ℝ) :
    strictFeasibleSet c t ⊆ feasibleSet c t := fun _ hy i ↦ (hy i).le

/-- Logarithmic barrier augmented objective
`Ψ(t, y) = J(t, y) - (1 / s) ∑_i log(-c_i(t, y))` (eq. (2), `root.tex:169`). -/
noncomputable def logBarrierObj {p q : ℕ} (J : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (s : ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  J t y - (1 / s) * ∑ i : Fin q, Real.log (-c i t y)

/-- Evaluation lemma for `logBarrierObj`. -/
@[simp] theorem logBarrierObj_apply {p q : ℕ} (J : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (s : ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    logBarrierObj J c s t y = J t y - (1 / s) * ∑ i : Fin q, Real.log (-c i t y) := by rfl

/-- Assumption 1 (`ass.psi_convex`, `root.tex:173-181`): uniform Hessian lower bound
`∇_{yy} Ψ(t, y) ⪰ a I` on the strict feasible interior for all `t ≥ 0`. -/
def SatisfiesBarrierStrongConvex {p q : ℕ} (J : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (s a : ℝ) : Prop :=
  0 < s ∧ 0 < a ∧
    ∀ t ≥ (0 : ℝ), ∀ y ∈ strictFeasibleSet c t,
      IsMatrixLowerBound (hessOf (logBarrierObj J c s) t y) a

/-- Unfolding characterization for `SatisfiesBarrierStrongConvex`. -/
@[simp] theorem satisfiesBarrierStrongConvex_iff {p q : ℕ}
    {J : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ} {s a : ℝ} :
    SatisfiesBarrierStrongConvex J c s a ↔
      0 < s ∧ 0 < a ∧
        ∀ t ≥ (0 : ℝ), ∀ y ∈ strictFeasibleSet c t,
          IsMatrixLowerBound (hessOf (logBarrierObj J c s) t y) a := by rfl

/-- Right-hand side of the predictor-corrector interior point ODE
`ż = -(∇_{zz} Ψ)⁻¹ [P ∇_z Ψ + ∇_{zt} Ψ]` (eq. (3), `root.tex:188`). -/
noncomputable def predictorCorrectorRhs {p : ℕ}
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  -(matMulVec (hessOf Ψ t z)⁻¹ (matMulVec P (gradOf Ψ t z) + mixedGradT Ψ t z))

/-- Evaluation lemma for `predictorCorrectorRhs`. -/
@[simp] theorem predictorCorrectorRhs_apply {p : ℕ}
    (Ψ : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    predictorCorrectorRhs Ψ P t z =
      -(matMulVec (hessOf Ψ t z)⁻¹ (matMulVec P (gradOf Ψ t z) + mixedGradT Ψ t z)) := by rfl

end InteriorPointDefs

/-! ## 3. Constrained Control Design and Time-Varying CBFs (Section 2.2) -/

section ControlBarrierDefs

/-- Symmetric box input constraint set
`𝒰 = {u ∈ ℝ^m | -u_max ≤ u ≤ u_max}` (eq. (5), `root.tex:233`). -/
def inputBox {m : ℕ} (uMax : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ j : Fin m, -uMax j ≤ u.ofLp j ∧ u.ofLp j ≤ uMax j}

/-- Membership characterization for `inputBox`. -/
@[simp] theorem mem_inputBox_iff {m : ℕ} {uMax : Fin m → ℝ} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ inputBox uMax ↔ ∀ j : Fin m, -uMax j ≤ u.ofLp j ∧ u.ofLp j ≤ uMax j := by rfl

/-- Time-varying individual constraint set
`𝒮_i(t) = {x ∈ ℝ^n | h_i(t, x) ≥ 0}` (eq. (6), `root.tex:241`). -/
def constraintSafeSet {n : ℕ} (h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ h t x}

/-- Membership characterization for `constraintSafeSet`. -/
@[simp] theorem mem_constraintSafeSet_iff {n : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constraintSafeSet h t ↔ 0 ≤ h t x := by rfl

/-- Complete constraint set `𝒮(t) = ⋂_{i=1}^c 𝒮_i(t)` (eq. (8), `root.tex:249`). -/
def completeConstraintSet {n c : ℕ} (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ i : Fin c, constraintSafeSet (h i) t

/-- Membership characterization for `completeConstraintSet`. -/
@[simp] theorem mem_completeConstraintSet_iff {n c : ℕ}
    {h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ completeConstraintSet h t ↔ ∀ i : Fin c, 0 ≤ h i t x := by
  simp [completeConstraintSet]

/-- Time-derivative `ḣ(t, x, u) = ∂h/∂t + ∇_x h · (f(x) + g(x) u)` along control-affine
dynamics (eq. (4), `root.tex:229`, and eq. (9), `root.tex:259`). -/
noncomputable def cbfDeriv {n m : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  deriv (fun τ ↦ h τ x) t + ⟪gradient (h t) x, f x + matMulVec (g x) u⟫_ℝ

/-- Evaluation lemma for `cbfDeriv`. -/
@[simp] theorem cbfDeriv_apply {n m : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    cbfDeriv h f g t x u =
      deriv (fun τ ↦ h τ x) t + ⟪gradient (h t) x, f x + matMulVec (g x) u⟫_ℝ := by rfl

/-- Time-varying Control Barrier Function (Definition 1, `def.cbf`, `root.tex:256-261`):
`𝒰` is a nonempty compact admissible input set, `h` is twice continuously differentiable on
`[t₀, ∞) × ℝ^n`, and there exists a locally Lipschitz extended class-`𝒦` function `α` such that
`sup_{u ∈ 𝒰} ḣ(t, x, u) ≥ -α(h(t, x))` for all `t ≥ t₀` and `x ∈ 𝒮(t)`. -/
def IsTimeVaryingCBF {n m : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (t₀ : ℝ) : Prop :=
  U.Nonempty ∧ IsCompact U ∧
    (∀ t ≥ t₀, ∀ x : EuclideanSpace ℝ (Fin n),
      ContDiffAt ℝ 2 (Function.uncurry h) (t, x)) ∧
    ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧ LocallyLipschitz α ∧
      ∀ t ≥ t₀, ∀ x ∈ constraintSafeSet h t,
        -α (h t x) ≤ sSup ((fun u ↦ cbfDeriv h f g t x u) '' U)

/-- Unfolding characterization for `IsTimeVaryingCBF`. -/
@[simp] theorem isTimeVaryingCBF_iff {n m : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {t₀ : ℝ} :
    IsTimeVaryingCBF h f g U t₀ ↔
      U.Nonempty ∧ IsCompact U ∧
        (∀ t ≥ t₀, ∀ x : EuclideanSpace ℝ (Fin n),
          ContDiffAt ℝ 2 (Function.uncurry h) (t, x)) ∧
        ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧ LocallyLipschitz α ∧
          ∀ t ≥ t₀, ∀ x ∈ constraintSafeSet h t,
            -α (h t x) ≤ sSup ((fun u ↦ cbfDeriv h f g t x u) '' U) := by rfl

/-- CBF control set `𝒰_h(t, x, α) = {u ∈ 𝒰 | ḣ(t, x, u) + α(h(t, x)) ≥ 0}`
(eq. (10), `root.tex:264-266`). -/
def cbfControlSet {n m : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ U | 0 ≤ cbfDeriv h f g t x u + α (h t x)}

/-- Membership characterization for `cbfControlSet`. -/
@[simp] theorem mem_cbfControlSet_iff {n m : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {α : ℝ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ cbfControlSet h f g U α t x ↔
      u ∈ U ∧ 0 ≤ cbfDeriv h f g t x u + α (h t x) := by rfl

end ControlBarrierDefs

/-! ## 4. Consolidated CBFs and Parameter Adaptation (Section 3) -/

section ConsolidatedCBFDefs

/-- Class-`ℒℒ` kernel `φ : ℝ → ℝ → ℝ` for consolidated CBF synthesis (Section 2,
`root.tex:155`, and Section 3.1, `root.tex:398`). -/
def IsClassLL (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ r ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ), 0 ≤ φ r s) ∧
  (∀ r ≥ (0 : ℝ), φ r 0 = 1) ∧
  (∀ s ≥ (0 : ℝ), φ 0 s = 1) ∧
  (∀ s > (0 : ℝ), StrictAntiOn (fun r ↦ φ r s) (Ici 0) ∧
    Tendsto (fun r ↦ φ r s) atTop (𝓝 0)) ∧
  (∀ r > (0 : ℝ), StrictAntiOn (fun s ↦ φ r s) (Ici 0) ∧
    Tendsto (fun s ↦ φ r s) atTop (𝓝 0))

/-- Unfolding characterization for `IsClassLL`. -/
@[simp] theorem isClassLL_iff {φ : ℝ → ℝ → ℝ} :
    IsClassLL φ ↔
      (∀ r ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ), 0 ≤ φ r s) ∧
      (∀ r ≥ (0 : ℝ), φ r 0 = 1) ∧
      (∀ s ≥ (0 : ℝ), φ 0 s = 1) ∧
      (∀ s > (0 : ℝ), StrictAntiOn (fun r ↦ φ r s) (Ici 0) ∧
        Tendsto (fun r ↦ φ r s) atTop (𝓝 0)) ∧
      (∀ r > (0 : ℝ), StrictAntiOn (fun s ↦ φ r s) (Ici 0) ∧
        Tendsto (fun s ↦ φ r s) atTop (𝓝 0)) := by rfl

/-- Consolidated CBF candidate
`H(t, w, x) = 1 - ∑_{i=1}^c φ(h_i(t, x), w_i)` (eq. (19), `root.tex:396`). -/
def consolidatedCBF {n c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - ∑ i : Fin c, φ (h i t x) (w.ofLp i)

/-- Evaluation lemma for `consolidatedCBF`. -/
@[simp] theorem consolidatedCBF_apply {n c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    consolidatedCBF φ h t w x = 1 - ∑ i : Fin c, φ (h i t x) (w.ofLp i) := by rfl

/-- Zero super-level set `𝒟(t, w) = {x ∈ ℝ^n | H(t, w, x) ≥ 0}`
(eq. (14), `root.tex:343`). -/
def ccbfSafeSet {n c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ H t w x}

/-- Membership characterization for `ccbfSafeSet`. -/
@[simp] theorem mem_ccbfSafeSet_iff {n c : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {w : EuclideanSpace ℝ (Fin c)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ccbfSafeSet H t w ↔ 0 ≤ H t w x := by rfl

/-- Total time-derivative `Ḣ(t, w, ẇ, x, u)` of a C-CBF candidate
(eq. (15), `root.tex:352`, and Section 3.2, `root.tex:542-546`). -/
noncomputable def ccbfDeriv {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (w wdot : EuclideanSpace ℝ (Fin c))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  deriv (fun τ ↦ H τ w x) t +
    ⟪gradient (fun y ↦ H t w y) x, f x + matMulVec (g x) u⟫_ℝ +
    ⟪gradient (fun v ↦ H t v x) w, wdot⟫_ℝ

/-- Evaluation lemma for `ccbfDeriv`. -/
@[simp] theorem ccbfDeriv_apply {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (w wdot : EuclideanSpace ℝ (Fin c))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ccbfDeriv H f g t w wdot x u =
      deriv (fun τ ↦ H τ w x) t +
        ⟪gradient (fun y ↦ H t w y) x, f x + matMulVec (g x) u⟫_ℝ +
        ⟪gradient (fun v ↦ H t v x) w, wdot⟫_ℝ := by rfl

/-- Control-affine weight adaptation law `ẇ = ω(t, w, x, u) = μ(t, w, x) + ν(t, w, x) u`
(eq. (16), `root.tex:356`, and eq. (27), `root.tex:479`). -/
noncomputable def adaptationLaw {n m c : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin c) :=
  μ t w x + matMulVec (ν t w x) u

/-- Evaluation lemma for `adaptationLaw`. -/
@[simp] theorem adaptationLaw_apply {n m c : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    adaptationLaw μ ν t w x u = μ t w x + matMulVec (ν t w x) u := by rfl

/-- C-CBF control set `𝒰_H(t, w, x, α) = {u ∈ 𝒰 | Ḣ(t, w, ω(t, w, x, u), x, u) + α(H) ≥ 0}`
(eq. (17), `root.tex:362-363`). -/
def ccbfControlSet {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ U | 0 ≤ ccbfDeriv H f g t w (adaptationLaw μ ν t w x u) x u + α (H t w x)}

/-- Membership characterization for `ccbfControlSet`. -/
@[simp] theorem mem_ccbfControlSet_iff {n m c : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c)}
    {ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {α : ℝ → ℝ}
    {t : ℝ} {w : EuclideanSpace ℝ (Fin c)} {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ ccbfControlSet H f g μ ν U α t w x ↔
      u ∈ U ∧ 0 ≤ ccbfDeriv H f g t w (adaptationLaw μ ν t w x u) x u + α (H t w x) := by
  rfl

/-- Vector of partial time derivatives `L_t = [∂h_1/∂t, ..., ∂h_c/∂t]ᵀ` (`root.tex:549`). -/
noncomputable def lieTime {n c : ℕ}
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin c) :=
  WithLp.toLp 2 fun i ↦ deriv (fun τ ↦ h i τ x) t

/-- Coordinate evaluation of `lieTime`. -/
@[simp] theorem lieTime_apply {n c : ℕ}
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin c) :
    (lieTime h t x).ofLp i = deriv (fun τ ↦ h i τ x) t := by rfl

/-- Vector of drift Lie derivatives `L_f = [∇_x h_1 · f(x), ..., ∇_x h_c · f(x)]ᵀ`
(`root.tex:550`). -/
noncomputable def lieDrift {n c : ℕ}
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin c) :=
  WithLp.toLp 2 fun i ↦ ⟪gradient (h i t) x, f x⟫_ℝ

/-- Coordinate evaluation of `lieDrift`. -/
@[simp] theorem lieDrift_apply {n c : ℕ}
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin c) :
    (lieDrift h f t x).ofLp i = ⟪gradient (h i t) x, f x⟫_ℝ := by rfl

/-- C-CBF control matrix `L_g = [∇_x h_1, ..., ∇_x h_c]ᵀ g(x) ∈ ℝ^{c × m}`
(eq. (35), `root.tex:518`). -/
noncomputable def lieControl {n m c : ℕ}
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin c) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪gradient (h i t) x, WithLp.toLp 2 fun k ↦ g x k j⟫_ℝ

/-- Entry evaluation of `lieControl`. -/
@[simp] theorem lieControl_apply {n m c : ℕ}
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin c) (j : Fin m) :
    lieControl h g t x i j = ⟪gradient (h i t) x, WithLp.toLp 2 fun k ↦ g x k j⟫_ℝ := by rfl

/-- Vector `p_h(t, w, x) = [∂φ/∂h_1, ..., ∂φ/∂h_c]ᵀ` (eq. (36), `root.tex:522`). -/
noncomputable def phiGradH {n c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin c) :=
  WithLp.toLp 2 fun i ↦ deriv (fun r ↦ φ r (w.ofLp i)) (h i t x)

/-- Coordinate evaluation of `phiGradH`. -/
@[simp] theorem phiGradH_apply {n c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin c) :
    (phiGradH φ h t w x).ofLp i = deriv (fun r ↦ φ r (w.ofLp i)) (h i t x) := by rfl

/-- Vector `p_w(t, w, x) = [∂φ/∂w_1, ..., ∂φ/∂w_c]ᵀ` (eq. (37), `root.tex:523`). -/
noncomputable def phiGradW {n c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin c) :=
  WithLp.toLp 2 fun i ↦ deriv (fun s ↦ φ (h i t x) s) (w.ofLp i)

/-- Coordinate evaluation of `phiGradW`. -/
@[simp] theorem phiGradW_apply {n c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin c) :
    (phiGradW φ h t w x).ofLp i = deriv (fun s ↦ φ (h i t x) s) (w.ofLp i) := by rfl

/-- Filtered drift term `δ(t, w, x)` in `b_{2c+1}` (eq. (33), `root.tex:508-509`). -/
noncomputable def ccbfFilterDrift {n c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ → ℝ) (μf : ℝ → EuclideanSpace ℝ (Fin c)) (ημ ην : ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ημ + ην - deriv (fun τ ↦ H τ w x) t - ⟪gradient (fun y ↦ H t w y) x, f x⟫_ℝ -
    ⟪gradient (fun v ↦ H t v x) w, μf t⟫_ℝ - α (H t w x)

/-- Evaluation lemma for `ccbfFilterDrift`. -/
@[simp] theorem ccbfFilterDrift_apply {n c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ → ℝ) (μf : ℝ → EuclideanSpace ℝ (Fin c)) (ημ ην : ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    ccbfFilterDrift H f α μf ημ ην t w x =
      ημ + ην - deriv (fun τ ↦ H τ w x) t - ⟪gradient (fun y ↦ H t w y) x, f x⟫_ℝ -
        ⟪gradient (fun v ↦ H t v x) w, μf t⟫_ℝ - α (H t w x) := by rfl

/-- Filtered control-gain vector `q(t, w, x) = L_gᵀ p_h + (ν^f)ᵀ p_w`
(eq. (34), `root.tex:514`). -/
noncomputable def ccbfFilterGain {n m c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (νf : ℝ → Matrix (Fin c) (Fin m) ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  matMulVec (lieControl h g t x)ᵀ (phiGradH φ h t w x) +
    matMulVec (νf t)ᵀ (phiGradW φ h t w x)

/-- Evaluation lemma for `ccbfFilterGain`. -/
@[simp] theorem ccbfFilterGain_apply {n m c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (νf : ℝ → Matrix (Fin c) (Fin m) ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    ccbfFilterGain φ h g νf t w x =
      matMulVec (lieControl h g t x)ᵀ (phiGradH φ h t w x) +
        matMulVec (νf t)ᵀ (phiGradW φ h t w x) := by rfl

/-- The `2c + 1` weight-optimization constraint functions `b_j(t, w, x)`
(eqs. (22), (23), and (32), `root.tex:457, 461, 503`). -/
noncomputable def weightConstraint {n m c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (wMin wMax : ℝ)
    (μf : ℝ → EuclideanSpace ℝ (Fin c)) (νf : ℝ → Matrix (Fin c) (Fin m) ℝ) (ημ ην : ℝ)
    (j : Fin (2 * c + 1)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hj1 : j.1 < c then
    wMin - w.ofLp ⟨j.1, hj1⟩
  else if _ : j.1 < 2 * c then
    w.ofLp ⟨j.1 - c, by omega⟩ - wMax
  else
    ccbfFilterDrift (consolidatedCBF φ h) f α μf ημ ην t w x -
      ∑ k : Fin m, |(ccbfFilterGain φ h g νf t w x).ofLp k| * uMax k

/-- Evaluation of `weightConstraint` on lower weight-bound indices `j < c`. -/
@[simp] theorem weightConstraint_lower {n m c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (wMin wMax : ℝ)
    (μf : ℝ → EuclideanSpace ℝ (Fin c)) (νf : ℝ → Matrix (Fin c) (Fin m) ℝ) (ημ ην : ℝ)
    (i : Fin c) (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην
        ⟨i.1, by omega⟩ t w x = wMin - w.ofLp i := by
  simp [weightConstraint, i.2]

/-- Evaluation of `weightConstraint` on upper weight-bound indices `c ≤ j < 2c`. -/
@[simp] theorem weightConstraint_upper {n m c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (wMin wMax : ℝ)
    (μf : ℝ → EuclideanSpace ℝ (Fin c)) (νf : ℝ → Matrix (Fin c) (Fin m) ℝ) (ημ ην : ℝ)
    (i : Fin c) (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην
        ⟨i.1 + c, by omega⟩ t w x = w.ofLp i - wMax := by
  have h1 : ¬ (i.1 + c < c) := by omega
  have h2 : i.1 + c < 2 * c := by omega
  simp [weightConstraint, h1, h2]

/-- Evaluation of `weightConstraint` on the final C-CBF feasibility index `2c`. -/
@[simp] theorem weightConstraint_ccbf {n m c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (wMin wMax : ℝ)
    (μf : ℝ → EuclideanSpace ℝ (Fin c)) (νf : ℝ → Matrix (Fin c) (Fin m) ℝ) (ημ ην : ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην
        ⟨2 * c, by omega⟩ t w x =
      ccbfFilterDrift (consolidatedCBF φ h) f α μf ημ ην t w x -
        ∑ k : Fin m, |(ccbfFilterGain φ h g νf t w x).ofLp k| * uMax k := by
  have h1 : ¬ (2 * c < c) := by omega
  simp [weightConstraint, h1]

/-- Weight-optimization feasible region `𝒲(t)` along a state trajectory `x(t)`
(eq. (21), `root.tex:453`). -/
noncomputable def weightFeasibleSet {n m c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (wMin wMax : ℝ)
    (μf : ℝ → EuclideanSpace ℝ (Fin c)) (νf : ℝ → Matrix (Fin c) (Fin m) ℝ) (ημ ην : ℝ)
    (xTraj : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : Set (EuclideanSpace ℝ (Fin c)) :=
  feasibleSet (fun j τ w ↦
    weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην j τ w (xTraj τ)) t

/-- Membership characterization for `weightFeasibleSet`. -/
@[simp] theorem mem_weightFeasibleSet_iff {n m c : ℕ} {φ : ℝ → ℝ → ℝ}
    {h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {α : ℝ → ℝ} {uMax : Fin m → ℝ} {wMin wMax : ℝ}
    {μf : ℝ → EuclideanSpace ℝ (Fin c)} {νf : ℝ → Matrix (Fin c) (Fin m) ℝ} {ημ ην : ℝ}
    {xTraj : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} {w : EuclideanSpace ℝ (Fin c)} :
    w ∈ weightFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t ↔
      ∀ j : Fin (2 * c + 1),
        weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην j t w (xTraj t) ≤ 0 := by rfl

/-- Strict weight-optimization feasible region `𝒲°(t)` along a state trajectory `x(t)`. -/
noncomputable def weightStrictFeasibleSet {n m c : ℕ} (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (wMin wMax : ℝ)
    (μf : ℝ → EuclideanSpace ℝ (Fin c)) (νf : ℝ → Matrix (Fin c) (Fin m) ℝ) (ημ ην : ℝ)
    (xTraj : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : Set (EuclideanSpace ℝ (Fin c)) :=
  strictFeasibleSet (fun j τ w ↦
    weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην j τ w (xTraj τ)) t

/-- Membership characterization for `weightStrictFeasibleSet`. -/
@[simp] theorem mem_weightStrictFeasibleSet_iff {n m c : ℕ} {φ : ℝ → ℝ → ℝ}
    {h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {α : ℝ → ℝ} {uMax : Fin m → ℝ} {wMin wMax : ℝ}
    {μf : ℝ → EuclideanSpace ℝ (Fin c)} {νf : ℝ → Matrix (Fin c) (Fin m) ℝ} {ημ ην : ℝ}
    {xTraj : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} {w : EuclideanSpace ℝ (Fin c)} :
    w ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t ↔
      ∀ j : Fin (2 * c + 1),
        weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην j t w (xTraj t) < 0 := by rfl

/-- Weight-adaptation log-barrier objective
`Φ(t, w, x) = J(t, w, x) - (1 / s) ∑_j log(-b_j(t, w, x))` (eq. (26), `root.tex:475`). -/
noncomputable def weightBarrierObj {n m c : ℕ}
    (J : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (wMin wMax : ℝ)
    (μf : ℝ → EuclideanSpace ℝ (Fin c)) (νf : ℝ → Matrix (Fin c) (Fin m) ℝ) (ημ ην s : ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  J t w x - (1 / s) * ∑ j : Fin (2 * c + 1),
    Real.log (-weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην j t w x)

/-- Evaluation lemma for `weightBarrierObj`. -/
@[simp] theorem weightBarrierObj_apply {n m c : ℕ}
    (J : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : ℝ → ℝ → ℝ)
    (h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (wMin wMax : ℝ)
    (μf : ℝ → EuclideanSpace ℝ (Fin c)) (νf : ℝ → Matrix (Fin c) (Fin m) ℝ) (ημ ην s : ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s t w x =
      J t w x - (1 / s) * ∑ j : Fin (2 * c + 1),
        Real.log (-weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην j t w x) := by rfl

/-- Drift component `μ(t, w, x)` of the weight adaptation law (eq. (28), `root.tex:483`). -/
noncomputable def adaptationMu {n c : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin c) (Fin c) ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin c) :=
  -(matMulVec (hessOf (fun τ v ↦ Φ τ v x) t w)⁻¹
    (matMulVec P (gradient (fun v ↦ Φ t v x) w) +
      matMulVec (mixedGradX Φ t w x) (f x) +
      deriv (fun τ ↦ gradient (fun v ↦ Φ τ v x) w) t))

/-- Evaluation lemma for `adaptationMu`. -/
@[simp] theorem adaptationMu_apply {n c : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin c) (Fin c) ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    adaptationMu Φ f P t w x =
      -(matMulVec (hessOf (fun τ v ↦ Φ τ v x) t w)⁻¹
        (matMulVec P (gradient (fun v ↦ Φ t v x) w) +
          matMulVec (mixedGradX Φ t w x) (f x) +
          deriv (fun τ ↦ gradient (fun v ↦ Φ τ v x) w) t)) := by rfl

/-- Control-gain matrix `ν(t, w, x) = -(∇_{ww} Φ)⁻¹ ∇_{wx} Φ g(x)` of the weight adaptation law
(eq. (29), `root.tex:484`). -/
noncomputable def adaptationNu {n m c : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin c) (Fin m) ℝ :=
  -((hessOf (fun τ v ↦ Φ τ v x) t w)⁻¹ * (mixedGradX Φ t w x * g x))

/-- Evaluation lemma for `adaptationNu`. -/
@[simp] theorem adaptationNu_apply {n m c : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    adaptationNu Φ g t w x =
      -((hessOf (fun τ v ↦ Φ τ v x) t w)⁻¹ * (mixedGradX Φ t w x * g x)) := by rfl

/-- Literal Assumption 2 (`ass.filter_errors`, eqs. (30)-(31), `root.tex:487-498`) for a nonempty
compact input constraint set `U`, recorded verbatim for the counterexample in `README.md`
`## Formalization Notes`. -/
def SatisfiesFilterErrorLiteral {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (xTraj : ℝ → EuclideanSpace ℝ (Fin n))
    (wTraj : ℝ → EuclideanSpace ℝ (Fin c))
    (μ μf : ℝ → EuclideanSpace ℝ (Fin c))
    (ν νf : ℝ → Matrix (Fin c) (Fin m) ℝ) (ημ ην : ℝ) : Prop :=
  U.Nonempty ∧ IsCompact U ∧ 0 < ημ ∧ 0 < ην ∧
  (∀ t ≥ (0 : ℝ),
    -ημ ≤ ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), μf t - μ t⟫_ℝ) ∧
  (∀ t ≥ (0 : ℝ),
    -ην ≤
      sSup ((fun u ↦
        ⟪gradient (fun y ↦ H t (wTraj t) y) (xTraj t), matMulVec (g (xTraj t)) u⟫_ℝ +
        ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), matMulVec (νf t) u⟫_ℝ) '' U) -
      sSup ((fun u ↦
        ⟪gradient (fun y ↦ H t (wTraj t) y) (xTraj t), matMulVec (g (xTraj t)) u⟫_ℝ +
        ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), matMulVec (ν t) u⟫_ℝ) '' U))

/-- Unfolding characterization for `SatisfiesFilterErrorLiteral`. -/
@[simp] theorem satisfiesFilterErrorLiteral_iff {n m c : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {xTraj : ℝ → EuclideanSpace ℝ (Fin n)}
    {wTraj : ℝ → EuclideanSpace ℝ (Fin c)}
    {μ μf : ℝ → EuclideanSpace ℝ (Fin c)}
    {ν νf : ℝ → Matrix (Fin c) (Fin m) ℝ} {ημ ην : ℝ} :
    SatisfiesFilterErrorLiteral H g U xTraj wTraj μ μf ν νf ημ ην ↔
      U.Nonempty ∧ IsCompact U ∧ 0 < ημ ∧ 0 < ην ∧
      (∀ t ≥ (0 : ℝ),
        -ημ ≤ ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), μf t - μ t⟫_ℝ) ∧
      (∀ t ≥ (0 : ℝ),
        -ην ≤
          sSup ((fun u ↦
            ⟪gradient (fun y ↦ H t (wTraj t) y) (xTraj t), matMulVec (g (xTraj t)) u⟫_ℝ +
            ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), matMulVec (νf t) u⟫_ℝ) '' U) -
          sSup ((fun u ↦
            ⟪gradient (fun y ↦ H t (wTraj t) y) (xTraj t), matMulVec (g (xTraj t)) u⟫_ℝ +
            ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), matMulVec (ν t) u⟫_ℝ) '' U)) := by
  rfl

/-- Repaired Assumption 2 (`ass.filter_errors`, `root.tex:487-498`; see `README.md`
`## Formalization Notes`) for a nonempty compact input constraint set `U`:
`∂H/∂w · (μ(t) - μ^f(t)) ≥ -η_μ` and `S(t) - S^f(t) ≥ -η_ν`. -/
def SatisfiesFilterError {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (xTraj : ℝ → EuclideanSpace ℝ (Fin n))
    (wTraj : ℝ → EuclideanSpace ℝ (Fin c))
    (μ μf : ℝ → EuclideanSpace ℝ (Fin c))
    (ν νf : ℝ → Matrix (Fin c) (Fin m) ℝ) (ημ ην : ℝ) : Prop :=
  U.Nonempty ∧ IsCompact U ∧ 0 < ημ ∧ 0 < ην ∧
  (∀ t ≥ (0 : ℝ),
    -ημ ≤ ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), μ t - μf t⟫_ℝ) ∧
  (∀ t ≥ (0 : ℝ),
    -ην ≤
      sSup ((fun u ↦
        ⟪gradient (fun y ↦ H t (wTraj t) y) (xTraj t), matMulVec (g (xTraj t)) u⟫_ℝ +
        ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), matMulVec (ν t) u⟫_ℝ) '' U) -
      sSup ((fun u ↦
        ⟪gradient (fun y ↦ H t (wTraj t) y) (xTraj t), matMulVec (g (xTraj t)) u⟫_ℝ +
        ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), matMulVec (νf t) u⟫_ℝ) '' U))

/-- Unfolding characterization for `SatisfiesFilterError`. -/
@[simp] theorem satisfiesFilterError_iff {n m c : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {xTraj : ℝ → EuclideanSpace ℝ (Fin n)}
    {wTraj : ℝ → EuclideanSpace ℝ (Fin c)}
    {μ μf : ℝ → EuclideanSpace ℝ (Fin c)}
    {ν νf : ℝ → Matrix (Fin c) (Fin m) ℝ} {ημ ην : ℝ} :
    SatisfiesFilterError H g U xTraj wTraj μ μf ν νf ημ ην ↔
      U.Nonempty ∧ IsCompact U ∧ 0 < ημ ∧ 0 < ην ∧
      (∀ t ≥ (0 : ℝ),
        -ημ ≤ ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), μ t - μf t⟫_ℝ) ∧
      (∀ t ≥ (0 : ℝ),
        -ην ≤
          sSup ((fun u ↦
            ⟪gradient (fun y ↦ H t (wTraj t) y) (xTraj t), matMulVec (g (xTraj t)) u⟫_ℝ +
            ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), matMulVec (ν t) u⟫_ℝ) '' U) -
          sSup ((fun u ↦
            ⟪gradient (fun y ↦ H t (wTraj t) y) (xTraj t), matMulVec (g (xTraj t)) u⟫_ℝ +
            ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), matMulVec (νf t) u⟫_ℝ) '' U)) := by
  rfl

end ConsolidatedCBFDefs

/-! ## 5. C-CBF-QP Control Law (Section 4.1) -/

section CCBFQPDefs

/-- Quadratic objective `J_u(u_0, u) = (1 / 2) ‖u - u_0‖²` of the C-CBF-QP controller
(Section 4.1, `root.tex:626`). -/
noncomputable def ccbfQPObj {m : ℕ} (u₀ u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2

/-- Evaluation lemma for `ccbfQPObj`. -/
@[simp] theorem ccbfQPObj_apply {m : ℕ} (u₀ u : EuclideanSpace ℝ (Fin m)) :
    ccbfQPObj u₀ u = (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2 := by rfl

/-- Optimality predicate for the C-CBF-QP controller (eq. (38), `root.tex:621`). -/
def IsCCBFQPOpt {m : ℕ} (Ufeas : Set (EuclideanSpace ℝ (Fin m)))
    (u₀ uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  uStar ∈ Ufeas ∧ ∀ u ∈ Ufeas, ccbfQPObj u₀ uStar ≤ ccbfQPObj u₀ u

/-- Unfolding characterization for `IsCCBFQPOpt`. -/
@[simp] theorem isCCBFQPOpt_iff {m : ℕ} {Ufeas : Set (EuclideanSpace ℝ (Fin m))}
    {u₀ uStar : EuclideanSpace ℝ (Fin m)} :
    IsCCBFQPOpt Ufeas u₀ uStar ↔
      uStar ∈ Ufeas ∧ ∀ u ∈ Ufeas, ccbfQPObj u₀ uStar ≤ ccbfQPObj u₀ u := by rfl

/-- Repaired QP constraint functions `d_k` for `k ∈ [2m + 1]` (Section 4.1, `root.tex:634-642`;
see `README.md` `## Formalization Notes`). -/
noncomputable def qpConstraint {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ)
    (k : Fin (2 * m + 1)) (t : ℝ) (w : EuclideanSpace ℝ (Fin c))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if hk1 : k.1 < m then
    -uMax ⟨k.1, hk1⟩ - u.ofLp ⟨k.1, hk1⟩
  else if _ : k.1 < 2 * m then
    u.ofLp ⟨k.1 - m, by omega⟩ - uMax ⟨k.1 - m, by omega⟩
  else
    -α (H t w x) - ccbfDeriv H f g t w (adaptationLaw μ ν t w x u) x u

/-- Evaluation of `qpConstraint` on lower input-bound indices `k < m`. -/
@[simp] theorem qpConstraint_lower {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (i : Fin m) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    qpConstraint H f g μ ν α uMax ⟨i.1, by omega⟩ t w x u = -uMax i - u.ofLp i := by
  simp [qpConstraint, i.2]

/-- Evaluation of `qpConstraint` on upper input-bound indices `m ≤ k < 2m`. -/
@[simp] theorem qpConstraint_upper {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (i : Fin m) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    qpConstraint H f g μ ν α uMax ⟨i.1 + m, by omega⟩ t w x u = u.ofLp i - uMax i := by
  have h1 : ¬ (i.1 + m < m) := by omega
  have h2 : i.1 + m < 2 * m := by omega
  simp [qpConstraint, h1, h2]

/-- Evaluation of `qpConstraint` on the C-CBF constraint index `2m`. -/
@[simp] theorem qpConstraint_ccbf {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    qpConstraint H f g μ ν α uMax ⟨2 * m, by omega⟩ t w x u =
      -α (H t w x) - ccbfDeriv H f g t w (adaptationLaw μ ν t w x u) x u := by
  have h1 : ¬ (2 * m < m) := by omega
  simp [qpConstraint, h1]

/-- Literal input constraint functions from eqs. (39)-(40) (`root.tex:634-635`), recorded for
the counterexample in `README.md` `## Formalization Notes`. -/
def qpInputConstraintLiteral {m : ℕ} (uMax : Fin m → ℝ)
    (k : Fin (2 * m)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if hk : k.1 < m then
    uMax ⟨k.1, hk⟩ - u.ofLp ⟨k.1, hk⟩
  else
    u.ofLp ⟨k.1 - m, by omega⟩ - uMax ⟨k.1 - m, by omega⟩

/-- Evaluation of `qpInputConstraintLiteral` on lower indices `k < m`. -/
@[simp] theorem qpInputConstraintLiteral_lower {m : ℕ} (uMax : Fin m → ℝ)
    (i : Fin m) (u : EuclideanSpace ℝ (Fin m)) :
    qpInputConstraintLiteral uMax ⟨i.1, by omega⟩ u = uMax i - u.ofLp i := by
  simp [qpInputConstraintLiteral, i.2]

/-- Evaluation of `qpInputConstraintLiteral` on upper indices `m ≤ k < 2m`. -/
@[simp] theorem qpInputConstraintLiteral_upper {m : ℕ} (uMax : Fin m → ℝ)
    (i : Fin m) (u : EuclideanSpace ℝ (Fin m)) :
    qpInputConstraintLiteral uMax ⟨i.1 + m, by omega⟩ u = u.ofLp i - uMax i := by
  have h1 : ¬ (i.1 + m < m) := by omega
  simp [qpInputConstraintLiteral, h1]

end CCBFQPDefs

end Papers.arxiv_2304_01815
