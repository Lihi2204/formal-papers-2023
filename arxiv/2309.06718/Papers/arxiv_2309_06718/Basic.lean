module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Immersion and
   Invariance-based Disturbance Observer and Its Application to Safe Control", arXiv:2309.06718
   (v2), https://arxiv.org/abs/2309.06718. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Notation, Control-Affine Background, Classical DOB, and Relative-Degree Preliminaries

Foundational Euclidean vector–matrix calculus, global uniform ultimate boundedness bridges,
control-affine safe-set and disturbance-observer dynamics, nonlinear input/disturbance vector
relative degrees, and disturbance-regularity assumptions for `arXiv:2309.06718v2`, proved under
standard Lean axioms.

## Main declarations

* **Euclidean vector–matrix action, columns, Frobenius bounds, Jacobians, and gradients**:
  `matMulVec`, `matMulVec_def`, `matMulVec_apply`, `matMulVec_zero`, `matMulVec_add`,
  `matMulVec_sub`, `matMulVec_neg`, `matMulVec_smul`, `zero_matMulVec`, `add_matMulVec`,
  `sub_matMulVec`, `neg_matMulVec`, `smul_matMulVec`, `matMulVec_sum`, `sum_matMulVec`,
  `matMulVec_one`, `matMulVec_mul`, `matMulVec_diagonal`, `inner_matMulVec_diagonal`,
  `inner_matMulVec_eq`, `frobenius_norm_sq_eq`, `norm_matMulVec_le`,
  `contDiff_euclidean_norm_sq`, `contDiff_frobenius_norm_sq`, `contDiff_matMulVec_uncurry`,
  `contDiff_matMulVec`, `hasDerivWithinAt_matMulVec`, `hasDerivAt_matMulVec`,
  `matCol`, `matCol_def`, `matCol_apply`, `matMulVec_eq_sum_matCol`, `sum_norm_matCol_sq_eq`,
  `norm_matCol_le`, `contDiff_matCol`,
  `jacobianMat`, `jacobianMat_def`, `jacobianMat_apply`, `matMulVec_jacobianMat_eq_fderiv`,
  `contDiff_jacobianMat`, `hasDerivWithinAt_comp_jacobianMat`, `hasDerivAt_comp_jacobianMat`,
  `gradient_ofLp_eq_fderiv`, `inner_gradient_eq_lieDeriv`, `contDiff_gradient`,
  `hasDerivWithinAt_comp_gradient`, `hasDerivAt_comp_gradient`,
  `exists_affine_nonneg_iff_ne_zero_or_nonneg`, `ereal_iSup_affine_nonneg_iff`.
* **Global uniform ultimate boundedness and Lyapunov comparison bridges**:
  `IsGloballyUUB`, `isGloballyUUB_def`, `isGloballyUUB_iff`,
  `IsUltimatelyBounded`, `isUltimatelyBounded_def`, `isUltimatelyBounded_iff`,
  `le_affine_exp_const_of_hasDerivWithinAt`, `le_affine_exp_const_of_hasDerivWithinAt_Ici`,
  `ge_mul_exp_of_hasDerivWithinAt_add_mul_nonneg`,
  `isGloballyUUB_of_sqrt_exp_bound`, `isGloballyUUB_of_prod_sqrt_exp_bound`.
* **Safe sets, disturbed control-affine systems, nominal CBFs, and classical Chen DOB**:
  `safeSet`, `safeSet_def`, `mem_safeSet_iff`,
  `controlAffineRHS`, `controlAffineRHS_def`,
  `totalDisturbance`, `totalDisturbance_def`, `hasDerivWithinAt_totalDisturbance`,
  `disturbedControlAffineRHS`, `disturbedControlAffineRHS_def`,
  `disturbedControlAffineRHS_eq_add_totalDisturbance`,
  `nominalCBFCondition`, `nominalCBFCondition_def`, `nominalCBFCondition_eq_affine`,
  `IsNominalCBF`, `isNominalCBF_def`, `isNominalCBF_iff`, `isNominalCBF_iff_exists`,
  `mem_safeSet_of_nominalCBF`,
  `chenDOBEstimate`, `chenDOBEstimate_def`, `chenDOBInternalRHS`, `chenDOBInternalRHS_def`,
  `chenDOBError`, `chenDOBError_def`, `hasDerivWithinAt_chenDOBError`.
* **Vector input/disturbance relative degrees and uniform lower relative degree**:
  `HasVectorIRDAt`, `hasVectorIRDAt_def`, `hasVectorIRDAt_iff`,
  `HasVectorDRDAt`, `hasVectorDRDAt_def`, `hasVectorDRDAt_iff`,
  `minVecRelDeg`, `minVecRelDeg_def`, `minVecRelDeg_le`, `le_minVecRelDeg_iff`,
  `minVecRelDeg_lt_iff`, `exists_eq_minVecRelDeg`, `one_le_minVecRelDeg`,
  `HasUniformLowerRelDeg`, `hasUniformLowerRelDeg_def`, `hasUniformLowerRelDeg_iff`,
  `hasUniformLowerRelDeg_one`, `hasUniformLowerRelDeg_of_hasVectorIRDAt`,
  `hasUniformLowerRelDeg_of_hasVectorIRDAt_hasVectorDRDAt`,
  `HasUniformLowerRelDeg.inner_gradient_matMulVec_g_eq_zero`,
  `HasUniformLowerRelDeg.inner_gradient_matMulVec_p_eq_zero`.
* **Bounded-disturbance regularity predicate**:
  `SatisfiesDisturbanceBound`, `satisfiesDisturbanceBound_def`, `satisfiesDisturbanceBound_iff`,
  `SatisfiesDisturbanceBound.of_differentiable`.

## Source correspondence

From `main.tex` (`arXiv:2309.06718v2`):
* Section I, Notation (lines 120–122): Euclidean $2$-norm on `EuclideanSpace ℝ (Fin n)`, Frobenius
  norm on `Matrix (Fin n) (Fin m) ℝ` (`Matrix.Norms.Frobenius`), column extraction `matCol`,
  matrix–vector action `matMulVec`, Jacobian matrix `jacobianMat`, and canonical `gradient`.
* Section II.A (`\label{sec:motivation}`, lines 127–184):
  - Eq. `\label{setc}` (eq. (1)): `safeSet`.
  - Nominal relative-degree-$1$ CBF condition and forward-invariance property (lines 139–145):
    `nominalCBFCondition`, `IsNominalCBF`, `mem_safeSet_of_nominalCBF`,
    `ereal_iSup_affine_nonneg_iff`.
  - Eq. `\label{controlaffine}` (eq. (2)) and eq. `\label{totaldisturb}` (eq. (6)):
    `controlAffineRHS`, `disturbedControlAffineRHS`, `totalDisturbance`,
    `hasDerivWithinAt_totalDisturbance` (feeding eq. `\label{dotz0}`).
  - Eqs. `\label{chendoblaw}`, `\label{eqerror}` (eqs. (3)–(5), lines 160–180):
    `chenDOBEstimate`, `chenDOBInternalRHS`, `chenDOBError`, `hasDerivWithinAt_chenDOBError`.
* Section II.B (`\label{sec:preliminary}`, lines 186–224):
  - Vector IRD $\mathcal{I}$, vector DRD $\mathcal{D}$, minimum relative degrees $r_I = \min
    \mathcal{I}$ and $r_D = \min \mathcal{D}$, and Remark 1 on possibly vanishing decoupling terms
    (lines 189–192, 216–219): `HasVectorIRDAt`, `HasVectorDRDAt`, `minVecRelDeg`,
    `HasUniformLowerRelDeg`, `hasUniformLowerRelDeg_of_hasVectorIRDAt`.
  - Assumption 1 (`\label{assmp:d}`, lines 194–196): `SatisfiesDisturbanceBound`.
* Section III, global UUB definition (`[33, Definition 4.6]`, line 255) and Remark 3 ultimate
  error limit (line 415): `IsGloballyUUB`, `IsUltimatelyBounded`,
  `isGloballyUUB_of_sqrt_exp_bound`, `isGloballyUUB_of_prod_sqrt_exp_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2309_06718

/-! ### 1. Euclidean Vector–Matrix Action, Columns, Frobenius Bounds, Jacobians & Gradients -/

section EuclideanMatrixCalculus

private def matrixEntryCLM {n m : ℕ} (i : Fin n) (j : Fin m) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm A i j)

@[simp]
private lemma matrixEntryCLM_apply {n m : ℕ} (i : Fin n) (j : Fin m)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixEntryCLM i j A = A i j := rfl

private def euclideanProjCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
private lemma euclideanProjCLM_apply {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    euclideanProjCLM i v = v.ofLp i := rfl

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private lemma matrix_eq_sum_smul_single {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    A = ∑ i : Fin n, ∑ j : Fin m, A i j • Matrix.single i j (1 : ℝ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single, ite_and]

private lemma contDiff_euclidean_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {r : ℕ∞ω} {F : E → EuclideanSpace ℝ (Fin n)} :
    ContDiff ℝ r F ↔ ∀ i : Fin n, ContDiff ℝ r (fun x ↦ (F x).ofLp i) := by
  constructor
  · intro hF i
    exact (euclideanProjCLM i).contDiff.comp hF
  · intro hcoord
    have heq : F = fun x ↦ ∑ i : Fin n, (F x).ofLp i • EuclideanSpace.single i (1 : ℝ) :=
      funext fun x ↦ euclideanSpace_eq_sum_single (F x)
    rw [heq]
    exact ContDiff.sum fun i _ ↦ (hcoord i).smul contDiff_const

private lemma contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} :
    ContDiff ℝ r M ↔ ∀ (i : Fin n) (j : Fin m), ContDiff ℝ r (fun x ↦ M x i j) := by
  constructor
  · intro hM i j
    exact (matrixEntryCLM i j).contDiff.comp hM
  · intro hcoord
    have heq : M = fun x ↦ ∑ i : Fin n, ∑ j : Fin m, M x i j • Matrix.single i j (1 : ℝ) :=
      funext fun x ↦ matrix_eq_sum_smul_single (M x)
    rw [heq]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hcoord i j).smul contDiff_const

private lemma hasDerivWithinAt_euclidean_iff {n : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin n)}
    {v' : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt v v' s t ↔
      ∀ i : Fin n, HasDerivWithinAt (fun τ ↦ (v τ).ofLp i) (v'.ofLp i) s t := by
  constructor
  · intro hv i
    exact (euclideanProjCLM i).hasFDerivAt.comp_hasDerivWithinAt t hv
  · intro hcoord
    have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun i _ ↦
      (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_) ?_).congr_deriv
      (euclideanSpace_eq_sum_single v').symm
    · simpa only [Finset.sum_apply] using euclideanSpace_eq_sum_single (v τ)
    · simpa only [Finset.sum_apply] using euclideanSpace_eq_sum_single (v t)

/-- Left action of a real $n \times m$ matrix on `EuclideanSpace ℝ (Fin m)` landing in
`EuclideanSpace ℝ (Fin n)`. -/
def matMulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A *ᵥ v.ofLp)

/-- Definitional unfolding of `matMulVec`. -/
theorem matMulVec_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    matMulVec A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := rfl

@[simp, grind =]
theorem matMulVec_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m))
    (i : Fin n) :
    (matMulVec A v).ofLp i = (A *ᵥ v.ofLp) i := rfl

@[simp, grind =]
theorem matMulVec_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matMulVec A 0 = 0 := by
  ext i
  simp [matMulVec_apply]

theorem matMulVec_add {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    matMulVec A (u + v) = matMulVec A u + matMulVec A v := by
  ext i
  simp [matMulVec_apply, Matrix.mulVec_add]

theorem matMulVec_sub {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    matMulVec A (u - v) = matMulVec A u - matMulVec A v := by
  ext i
  simp [matMulVec_apply, Matrix.mulVec_sub]

@[simp, grind =]
theorem matMulVec_neg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    matMulVec A (-v) = -matMulVec A v := by
  ext i
  change (A *ᵥ (-v.ofLp)) i = -(A *ᵥ v.ofLp) i
  rw [Matrix.mulVec_neg, Pi.neg_apply]

@[simp, grind =]
theorem matMulVec_smul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    matMulVec A (c • v) = c • matMulVec A v := by
  ext i
  simp [matMulVec_apply, Matrix.mulVec_smul]

@[simp, grind =]
theorem zero_matMulVec {n m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    matMulVec (0 : Matrix (Fin n) (Fin m) ℝ) v = 0 := by
  ext i
  simp [matMulVec_apply]

theorem add_matMulVec {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    matMulVec (A + B) v = matMulVec A v + matMulVec B v := by
  ext i
  simp [matMulVec_apply, Matrix.add_mulVec]

theorem sub_matMulVec {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    matMulVec (A - B) v = matMulVec A v - matMulVec B v := by
  ext i
  simp [matMulVec_apply, Matrix.sub_mulVec]

@[simp, grind =]
theorem neg_matMulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    matMulVec (-A) v = -matMulVec A v := by
  ext i
  change ((-A) *ᵥ v.ofLp) i = -(A *ᵥ v.ofLp) i
  rw [Matrix.neg_mulVec, Pi.neg_apply]

@[simp, grind =]
theorem smul_matMulVec {n m : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    matMulVec (c • A) v = c • matMulVec A v := by
  ext i
  change ((c • A) *ᵥ v.ofLp) i = c * (A *ᵥ v.ofLp) i
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- Finite-sum linearity of `matMulVec` in the vector argument. -/
theorem matMulVec_sum {ι : Type*} {n m : ℕ} (s : Finset ι) (A : Matrix (Fin n) (Fin m) ℝ)
    (v : ι → EuclideanSpace ℝ (Fin m)) :
    matMulVec A (∑ k ∈ s, v k) = ∑ k ∈ s, matMulVec A (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, matMulVec_add, ih]

/-- Finite-sum linearity of `matMulVec` in the matrix argument. -/
theorem sum_matMulVec {ι : Type*} {n m : ℕ} (s : Finset ι) (A : ι → Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    matMulVec (∑ k ∈ s, A k) v = ∑ k ∈ s, matMulVec (A k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, add_matMulVec, ih]

@[simp, grind =]
theorem matMulVec_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    matMulVec (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  ext i
  simp [matMulVec_apply]

/-- Associativity of `matMulVec` with matrix multiplication. -/
theorem matMulVec_mul {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    matMulVec (A * B) v = matMulVec A (matMulVec B v) := by
  ext i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Action of a diagonal matrix `Matrix.diagonal d` via `matMulVec`. -/
theorem matMulVec_diagonal {n : ℕ} (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matMulVec (Matrix.diagonal d) v = WithLp.toLp 2 (fun i ↦ d i * v.ofLp i) := by
  ext i
  simp [matMulVec_apply, Matrix.mulVec_diagonal]

/-- Quadratic/bilinear inner product identity for `matMulVec (Matrix.diagonal d)`. -/
theorem inner_matMulVec_diagonal {n : ℕ} (d : Fin n → ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, matMulVec (Matrix.diagonal d) v⟫ = ∑ i : Fin n, d i * (u.ofLp i * v.ofLp i) := by
  rw [PiLp.inner_apply, matMulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Transpose adjointness of `matMulVec` with respect to the Euclidean inner product:
$\langle u, A v \rangle = \langle A^\top u, v \rangle$. -/
theorem inner_matMulVec_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, matMulVec A v⟫ = ⟪matMulVec Aᵀ u, v⟫ := by
  simp only [PiLp.inner_apply, matMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    RCLike.inner_apply, conj_trivial]
  calc ∑ i : Fin n, (∑ j : Fin m, A i j * v.ofLp j) * u.ofLp i
      = ∑ i : Fin n, ∑ j : Fin m, v.ofLp j * (A i j * u.ofLp i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin m, ∑ i : Fin n, v.ofLp j * (A i j * u.ofLp i) := Finset.sum_comm
    _ = ∑ j : Fin m, v.ofLp j * ∑ i : Fin n, A i j * u.ofLp i := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Squared Frobenius norm of a real $n \times m$ matrix as the sum of squared entries. -/
theorem frobenius_norm_sq_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2 := by
  change ‖WithLp.toLp 2 (fun i : Fin n ↦ WithLp.toLp 2 (fun j : Fin m ↦ A i j))‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Submultiplicativity of `matMulVec` with respect to the Frobenius matrix norm and the Euclidean
vector norm: $\|A v\| \le \|A\|_F \|v\|$. -/
theorem norm_matMulVec_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖matMulVec A v‖ ≤ ‖A‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, frobenius_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [matMulVec_apply, Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v.ofLp j)

/-- Smoothness of the squared Euclidean norm composed with a $C^r$ vector-valued map. -/
theorem contDiff_euclidean_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {r : ℕ∞ω} {v : E → EuclideanSpace ℝ (Fin n)} (hv : ContDiff ℝ r v) :
    ContDiff ℝ r (fun x ↦ ‖v x‖ ^ 2) := by
  have heq : (fun x ↦ ‖v x‖ ^ 2) = fun x ↦ ∑ i : Fin n, ((v x).ofLp i) ^ 2 :=
    funext fun x ↦ EuclideanSpace.real_norm_sq_eq (v x)
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ((contDiff_euclidean_iff.mp hv i)).pow 2

/-- Smoothness of the squared Frobenius norm composed with a $C^r$ matrix-valued map. -/
theorem contDiff_frobenius_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} (hM : ContDiff ℝ r M) :
    ContDiff ℝ r (fun x ↦ ‖M x‖ ^ 2) := by
  have heq : (fun x ↦ ‖M x‖ ^ 2) = fun x ↦ ∑ i : Fin n, ∑ j : Fin m, (M x i j) ^ 2 :=
    funext fun x ↦ frobenius_norm_sq_eq (M x)
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ((contDiff_matrix_iff.mp hM i j)).pow 2

/-- Joint smoothness of `matMulVec` on `Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin m)`. -/
theorem contDiff_matMulVec_uncurry {n m : ℕ} (r : ℕ∞ω) :
    ContDiff ℝ r
      (fun p : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin m) ↦ matMulVec p.1 p.2) := by
  rw [contDiff_euclidean_iff]
  intro i
  change ContDiff ℝ r (fun p : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin m) ↦
    ∑ j : Fin m, p.1 i j * (p.2).ofLp j)
  exact ContDiff.sum fun j _ ↦
    ((matrixEntryCLM i j).contDiff.comp contDiff_fst).mul
      ((euclideanProjCLM j).contDiff.comp contDiff_snd)

/-- Smoothness of `matMulVec (M x) (v x)` for $C^r$ maps `M` and `v`. -/
theorem contDiff_matMulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} {v : E → EuclideanSpace ℝ (Fin m)}
    (hM : ContDiff ℝ r M) (hv : ContDiff ℝ r v) :
    ContDiff ℝ r (fun x ↦ matMulVec (M x) (v x)) :=
  (contDiff_matMulVec_uncurry r).comp (hM.prodMk hv)

/-- Product rule for `matMulVec (M τ) (v τ)` along `HasDerivWithinAt` curves. -/
theorem hasDerivWithinAt_matMulVec {n m : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin m) ℝ} {M' : Matrix (Fin n) (Fin m) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin m)} {v' : EuclideanSpace ℝ (Fin m)}
    {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun τ ↦ matMulVec (M τ) (v τ))
      (matMulVec M' (v t) + matMulVec (M t) v') s t := by
  rw [hasDerivWithinAt_euclidean_iff]
  intro i
  have hMi : ∀ j : Fin m, HasDerivWithinAt (fun τ ↦ M τ i j) (M' i j) s t :=
    fun j ↦ (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivWithinAt t hM
  have hvj : ∀ j : Fin m, HasDerivWithinAt (fun τ ↦ (v τ).ofLp j) (v'.ofLp j) s t :=
    hasDerivWithinAt_euclidean_iff.mp hv
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun j _ ↦ (hMi j).mul (hvj j)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_) ?_).congr_deriv ?_
  · simp [matMulVec_apply, Matrix.mulVec, dotProduct]
  · simp [matMulVec_apply, Matrix.mulVec, dotProduct]
  · simp [matMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Product rule for `matMulVec (M τ) (v τ)` along `HasDerivAt` curves. -/
theorem hasDerivAt_matMulVec {n m : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin m) ℝ} {M' : Matrix (Fin n) (Fin m) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin m)} {v' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ matMulVec (M τ) (v τ))
      (matMulVec M' (v t) + matMulVec (M t) v') t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_matMulVec hM.hasDerivWithinAt hv.hasDerivWithinAt)

/-- Extraction of the $j$-th column of `A : Matrix (Fin n) (Fin m) ℝ` as a vector in
`EuclideanSpace ℝ (Fin n)`. -/
def matCol {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ A i j)

/-- Definitional unfolding of `matCol`. -/
theorem matCol_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    matCol A j = WithLp.toLp 2 (fun i ↦ A i j) := rfl

@[simp, grind =]
theorem matCol_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n) :
    (matCol A j).ofLp i = A i j := rfl

/-- Column expansion of `matMulVec`: $A v = \sum_j v_j A_j$. -/
theorem matMulVec_eq_sum_matCol {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    matMulVec A v = ∑ j : Fin m, v.ofLp j • matCol A j := by
  ext i
  simp [matMulVec_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- The sum of squared Euclidean norms of the columns of `A` equals the squared Frobenius norm
`‖A‖ ^ 2`. -/
theorem sum_norm_matCol_sq_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ∑ j : Fin m, ‖matCol A j‖ ^ 2 = ‖A‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, matCol_apply]
  rw [frobenius_norm_sq_eq, Finset.sum_comm]

/-- The Euclidean norm of each column of `A` is bounded by the Frobenius norm `‖A‖`. -/
theorem norm_matCol_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    ‖matCol A j‖ ≤ ‖A‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg A)
  rw [← sum_norm_matCol_sq_eq A]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖matCol A k‖) (Finset.mem_univ j)

/-- Smoothness of column extraction `x ↦ matCol (M x) j` for a $C^r$ matrix-valued map `M`. -/
theorem contDiff_matCol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} (hM : ContDiff ℝ r M) (j : Fin m) :
    ContDiff ℝ r (fun x ↦ matCol (M x) j) := by
  rw [contDiff_euclidean_iff]
  intro i
  exact contDiff_matrix_iff.mp hM i j

/-- Coordinate Jacobian matrix $\frac{\partial F}{\partial x}(x) \in \mathbb{R}^{n \times k}$ of
`F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)`, with $(i, j)$-entry
$(DF(x)[e_j])_i$. -/
def jacobianMat {k n : ℕ} (F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ F x (EuclideanSpace.single j 1)).ofLp i

/-- Definitional unfolding of `jacobianMat`. -/
theorem jacobianMat_def {k n : ℕ} (F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) :
    jacobianMat F x = Matrix.of fun i j ↦ (fderiv ℝ F x (EuclideanSpace.single j 1)).ofLp i :=
  rfl

@[simp, grind =]
theorem jacobianMat_apply {k n : ℕ} (F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin n) (j : Fin k) :
    jacobianMat F x i j = (fderiv ℝ F x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Coordinate formula `(gradient h x).ofLp j = fderiv ℝ h x (EuclideanSpace.single j 1)` for
Mathlib's canonical `gradient` on `EuclideanSpace ℝ (Fin n)`. -/
theorem gradient_ofLp_eq_fderiv {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (gradient h x).ofLp j = fderiv ℝ h x (EuclideanSpace.single j 1) := by
  have hin := inner_gradient_left (𝕜 := ℝ) (f := h) (x := x) (y := EuclideanSpace.single j 1)
  rw [PiLp.inner_apply] at hin
  simpa [Pi.single_apply] using hin

/-- Exact identification between `matMulVec (jacobianMat F x) v` and `fderiv ℝ F x v` (holding
unconditionally since `fderiv ℝ F x` is always linear). -/
theorem matMulVec_jacobianMat_eq_fderiv {k n : ℕ}
    (F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin k)) :
    matMulVec (jacobianMat F x) v = fderiv ℝ F x v := by
  ext i
  conv_rhs => rw [euclideanSpace_eq_sum_single v, map_sum]
  simp [matMulVec_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Identification between the inner product `⟪gradient h x, V x⟫` and the Lie derivative
`Dynamics.lieDeriv V h x`. -/
theorem inner_gradient_eq_lieDeriv {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient h x, V x⟫ = Dynamics.lieDeriv V h x :=
  inner_gradient_left

/-- Regularity of `jacobianMat F`: if `F` is $C^{r + 1}$, then `jacobianMat F` is $C^r$. -/
theorem contDiff_jacobianMat {k n : ℕ} {r : ℕ∞ω}
    {F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ (r + 1) F) :
    ContDiff ℝ r (jacobianMat F) := by
  rw [contDiff_matrix_iff]
  intro i j
  have hfd : ContDiff ℝ r (fun x ↦ fderiv ℝ F x (EuclideanSpace.single j 1)) := by
    rw [← contDiffOn_univ] at hF ⊢
    exact (hF.fderiv_of_isOpen isOpen_univ le_rfl).clm_apply contDiffOn_const
  exact (euclideanProjCLM i).contDiff.comp hfd

/-- Regularity of `gradient h`: if `h` is $C^{r + 1}$, then `gradient h` is $C^r$. -/
theorem contDiff_gradient {n : ℕ} {r : ℕ∞ω} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ (r + 1) h) :
    ContDiff ℝ r (gradient h) := by
  rw [contDiff_euclidean_iff]
  intro j
  rw [funext fun x ↦ gradient_ofLp_eq_fderiv h x j]
  rw [← contDiffOn_univ] at hh ⊢
  exact (hh.fderiv_of_isOpen isOpen_univ le_rfl).clm_apply contDiffOn_const

/-- Chain rule for a scalar map `h` along a `HasDerivWithinAt` trajectory, expressed via
`gradient`. -/
theorem hasDerivWithinAt_comp_gradient {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x' : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (x t)) (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun τ ↦ h (x τ)) ⟪gradient h (x t), x'⟫ s t := by
  rw [inner_gradient_left]
  exact hh.hasFDerivAt.comp_hasDerivWithinAt t hx

/-- Chain rule for a scalar map `h` along a `HasDerivAt` trajectory, expressed via `gradient`. -/
theorem hasDerivAt_comp_gradient {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hh : DifferentiableAt ℝ h (x t)) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun τ ↦ h (x τ)) ⟪gradient h (x t), x'⟫ t := by
  rw [← hasDerivWithinAt_univ] at hx ⊢
  exact hasDerivWithinAt_comp_gradient hh hx

/-- Chain rule for a vector map `F` along a `HasDerivWithinAt` trajectory, expressed via
`jacobianMat`. -/
theorem hasDerivWithinAt_comp_jacobianMat {k n : ℕ}
    {F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin k)} {x' : EuclideanSpace ℝ (Fin k)} {s : Set ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x t)) (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun τ ↦ F (x τ)) (matMulVec (jacobianMat F (x t)) x') s t := by
  rw [matMulVec_jacobianMat_eq_fderiv]
  exact hF.hasFDerivAt.comp_hasDerivWithinAt t hx

/-- Chain rule for a vector map `F` along a `HasDerivAt` trajectory, expressed via
`jacobianMat`. -/
theorem hasDerivAt_comp_jacobianMat {k n : ℕ}
    {F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin k)} {x' : EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x t)) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun τ ↦ F (x τ)) (matMulVec (jacobianMat F (x t)) x') t := by
  rw [← hasDerivWithinAt_univ] at hx ⊢
  exact hasDerivWithinAt_comp_jacobianMat hF hx

/-- Feasibility of a linear inequality `0 ≤ a + ⟪b, u⟫` on `EuclideanSpace ℝ (Fin m)`: a witness
`u` exists if and only if `b ≠ 0` or `0 ≤ a`. -/
theorem exists_affine_nonneg_iff_ne_zero_or_nonneg {m : ℕ} (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (∃ u : EuclideanSpace ℝ (Fin m), 0 ≤ a + ⟪b, u⟫) ↔ b ≠ 0 ∨ 0 ≤ a := by
  constructor
  · rintro ⟨u, hu⟩
    by_cases hb : b = 0
    · subst hb
      simp only [inner_zero_left, add_zero] at hu
      exact Or.inr hu
    · exact Or.inl hb
  · rintro (hb | ha)
    · have hpos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
      refine ⟨((-a) / ‖b‖ ^ 2) • b, ?_⟩
      rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ (-a) hpos.ne']
      linarith
    · exact ⟨0, by simpa using ha⟩

/-- Extended-real supremum characterization of affine feasibility on `EuclideanSpace ℝ (Fin m)`:
`0 ≤ ⨆ u, ((a + ⟪b, u⟫ : ℝ) : EReal)` holds if and only if `∃ u, 0 ≤ a + ⟪b, u⟫`. -/
theorem ereal_iSup_affine_nonneg_iff {m : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    (0 : EReal) ≤ (⨆ u : EuclideanSpace ℝ (Fin m), ((a + ⟪b, u⟫ : ℝ) : EReal)) ↔
      ∃ u : EuclideanSpace ℝ (Fin m), 0 ≤ a + ⟪b, u⟫ := by
  constructor
  · intro hsup
    by_cases hb : b = 0
    · subst hb
      simp only [inner_zero_left, add_zero, iSup_const, EReal.coe_nonneg] at hsup
      exact ⟨0, by simpa using hsup⟩
    · exact (exists_affine_nonneg_iff_ne_zero_or_nonneg a b).mpr (Or.inl hb)
  · rintro ⟨u, hu⟩
    exact le_iSup_of_le u (EReal.coe_nonneg.mpr hu)

end EuclideanMatrixCalculus

/-! ### 2. Global Uniform Ultimate Boundedness & Exponential Envelope Bridges -/

section GlobalUUB

/-- Global uniform ultimate boundedness of a family of error trajectories `err : ι → ℝ → E` with
initial-size functional `initNorm : ι → ℝ`: there exists an ultimate bound `b > 0` such that for
every radius `a > 0`, there exists a settling time `T ≥ 0` with `‖err idx t‖ ≤ b` whenever
`initNorm idx ≤ a` and `t ≥ T`. -/
def IsGloballyUUB {ι E : Type*} [SeminormedAddCommGroup E]
    (initNorm : ι → ℝ) (err : ι → ℝ → E) : Prop :=
  ∃ b > (0 : ℝ), ∀ a > (0 : ℝ), ∃ T ≥ (0 : ℝ),
    ∀ idx : ι, initNorm idx ≤ a → ∀ t ≥ T, ‖err idx t‖ ≤ b

/-- Definitional unfolding of `IsGloballyUUB`. -/
theorem isGloballyUUB_def {ι E : Type*} [SeminormedAddCommGroup E]
    (initNorm : ι → ℝ) (err : ι → ℝ → E) :
    IsGloballyUUB initNorm err =
      (∃ b > (0 : ℝ), ∀ a > (0 : ℝ), ∃ T ≥ (0 : ℝ),
        ∀ idx : ι, initNorm idx ≤ a → ∀ t ≥ T, ‖err idx t‖ ≤ b) := rfl

@[simp, grind =]
theorem isGloballyUUB_iff {ι E : Type*} [SeminormedAddCommGroup E]
    (initNorm : ι → ℝ) (err : ι → ℝ → E) :
    IsGloballyUUB initNorm err ↔
      ∃ b > (0 : ℝ), ∀ a > (0 : ℝ), ∃ T ≥ (0 : ℝ),
        ∀ idx : ι, initNorm idx ≤ a → ∀ t ≥ T, ‖err idx t‖ ≤ b := Iff.rfl

/-- Asymptotic ultimate bound `b` along `Filter.atTop`: for every `ε > 0`, `‖err t‖ ≤ b + ε` holds
eventually as `t → ∞`. -/
def IsUltimatelyBounded {E : Type*} [SeminormedAddCommGroup E]
    (err : ℝ → E) (b : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ t in Filter.atTop, ‖err t‖ ≤ b + ε

/-- Definitional unfolding of `IsUltimatelyBounded`. -/
theorem isUltimatelyBounded_def {E : Type*} [SeminormedAddCommGroup E]
    (err : ℝ → E) (b : ℝ) :
    IsUltimatelyBounded err b = (∀ ε > (0 : ℝ), ∀ᶠ t in Filter.atTop, ‖err t‖ ≤ b + ε) := rfl

@[simp, grind =]
theorem isUltimatelyBounded_iff {E : Type*} [SeminormedAddCommGroup E]
    (err : ℝ → E) (b : ℝ) :
    IsUltimatelyBounded err b ↔ ∀ ε > (0 : ℝ), ∀ᶠ t in Filter.atTop, ‖err t‖ ≤ b + ε := Iff.rfl

/-- Right-derivative affine Lyapunov envelope on `[0, ∞)`: if `V' s ≤ -μ * V s + c` with `0 < μ`
and `0 ≤ c`, then both `V t ≤ (V 0 - c / μ) * exp (-μ * t) + c / μ` and
`V t ≤ V 0 * exp (-μ * t) + c / μ` hold for all `t ≥ 0`. -/
theorem le_affine_exp_const_of_hasDerivWithinAt {V V' : ℝ → ℝ} {μ c : ℝ}
    (hμ : 0 < μ) (hc : 0 ≤ c) (hV : ContinuousOn V (Set.Ici 0))
    (hVd : ∀ s ∈ Set.Ici 0, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hle : ∀ s ∈ Set.Ici 0, V' s ≤ -μ * V s + c) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ (V 0 - c / μ) * Real.exp (-μ * t) + c / μ ∧
      V t ≤ V 0 * Real.exp (-μ * t) + c / μ := by
  have h1 := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ hV hVd hle ht
  have hex : V 0 * Real.exp (-μ * t) + (c / μ) * (1 - Real.exp (-μ * t)) =
      (V 0 - c / μ) * Real.exp (-μ * t) + c / μ := by ring
  rw [hex] at h1
  have hnn : 0 ≤ (c / μ) * Real.exp (-μ * t) :=
    mul_nonneg (div_nonneg hc hμ.le) (Real.exp_nonneg _)
  exact ⟨h1, by linarith⟩

/-- Specialization of `le_affine_exp_const_of_hasDerivWithinAt` when `V` has `HasDerivWithinAt` on
`Set.Ici 0` at every `s ∈ Set.Ici 0` (inferring continuity and right-hand derivatives
automatically). -/
theorem le_affine_exp_const_of_hasDerivWithinAt_Ici {V V' : ℝ → ℝ} {μ c : ℝ}
    (hμ : 0 < μ) (hc : 0 ≤ c)
    (hVd : ∀ s ∈ Set.Ici 0, HasDerivWithinAt V (V' s) (Set.Ici 0) s)
    (hle : ∀ s ∈ Set.Ici 0, V' s ≤ -μ * V s + c) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ (V 0 - c / μ) * Real.exp (-μ * t) + c / μ ∧
      V t ≤ V 0 * Real.exp (-μ * t) + c / μ :=
  le_affine_exp_const_of_hasDerivWithinAt hμ hc
    (fun s hs ↦ (hVd s hs).continuousWithinAt)
    (fun s hs ↦ (hVd s hs).mono (Set.Ici_subset_Ici.mpr hs)) hle ht

/-- Lower exponential comparison for barrier functions on `[0, ∞)`: if `0 ≤ φ' s + γ * φ s` along
`Set.Ici 0`, then `φ 0 * exp (-γ * t) ≤ φ t` for all `t ≥ 0`. -/
theorem ge_mul_exp_of_hasDerivWithinAt_add_mul_nonneg {φ φ' : ℝ → ℝ} {γ : ℝ}
    (hφd : ∀ s ∈ Set.Ici 0, HasDerivWithinAt φ (φ' s) (Set.Ici 0) s)
    (hge : ∀ s ∈ Set.Ici 0, 0 ≤ φ' s + γ * φ s) {t : ℝ} (ht : 0 ≤ t) :
    φ 0 * Real.exp (-γ * t) ≤ φ t := by
  have hneg := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := fun s ↦ -φ s) (V' := fun s ↦ -φ' s) (a := 0) (lam := γ)
    (fun s hs ↦ (hφd s hs).neg.continuousWithinAt)
    (fun s hs ↦ (hφd s hs).neg.mono (Set.Ici_subset_Ici.mpr hs))
    (fun s hs ↦ by linarith [hge s hs]) ht
  rw [sub_zero] at hneg
  linarith

private lemma exp_decay_term_le_one {r a μ t : ℝ} (hr0 : 0 ≤ r) (hra : r ≤ a)
    (ha : 0 < a) (hμ : 0 < μ) (ht : Real.log (a ^ 2) / μ ≤ t) :
    r ^ 2 * Real.exp (-μ * t) ≤ 1 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hr2 : r ^ 2 ≤ a ^ 2 := by nlinarith
  have hlog : Real.log (a ^ 2) ≤ t * μ := (div_le_iff₀ hμ).mp ht
  calc r ^ 2 * Real.exp (-μ * t)
      ≤ a ^ 2 * Real.exp (-μ * t) :=
        mul_le_mul_of_nonneg_right hr2 (Real.exp_nonneg _)
    _ ≤ a ^ 2 * Real.exp (-Real.log (a ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha2.le
    _ = 1 := by rw [Real.exp_neg, Real.exp_log ha2, mul_inv_cancel₀ ha2.ne']

private lemma tendsto_sqrt_exp_add (c μ B : ℝ) (hμ : 0 < μ) :
    Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (c * Real.exp (-μ * t) + B))
      Filter.atTop (𝓝 (Real.sqrt B)) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
  have hinner : Filter.Tendsto (fun t : ℝ ↦ c * Real.exp (-μ * t) + B) Filter.atTop (𝓝 B) := by
    simpa using (hexp.const_mul c).add_const B
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hinner

/-- Square-root exponential envelope bridge: if
`‖err idx t‖ ≤ √(initNorm idx ^ 2 * exp (-μ * t) + B)` for all `t ≥ 0` with `0 < μ`, `0 ≤ B`, and
`0 ≤ initNorm idx`, then `err` is globally UUB and each trajectory is ultimately bounded by
`√B`. -/
theorem isGloballyUUB_of_sqrt_exp_bound {ι E : Type*} [SeminormedAddCommGroup E]
    {initNorm : ι → ℝ} {err : ι → ℝ → E} {μ B : ℝ}
    (hμ : 0 < μ) (hB : 0 ≤ B) (hinit : ∀ idx : ι, 0 ≤ initNorm idx)
    (herr : ∀ (idx : ι), ∀ t ≥ 0,
      ‖err idx t‖ ≤ Real.sqrt (initNorm idx ^ 2 * Real.exp (-μ * t) + B)) :
    IsGloballyUUB initNorm err ∧ ∀ idx : ι, IsUltimatelyBounded (err idx) (Real.sqrt B) := by
  refine ⟨⟨Real.sqrt (B + 1), Real.sqrt_pos.mpr (by linarith), fun a ha ↦ ?_⟩,
    fun idx ε hε ↦ ?_⟩
  · refine ⟨max 0 (Real.log (a ^ 2) / μ), le_max_left _ _, fun idx hidxa t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have hterm : initNorm idx ^ 2 * Real.exp (-μ * t) ≤ 1 :=
      exp_decay_term_le_one (hinit idx) hidxa ha hμ ((le_max_right _ _).trans ht)
    exact (herr idx t ht0).trans (Real.sqrt_le_sqrt (by linarith))
  · have htend := tendsto_sqrt_exp_add (initNorm idx ^ 2) μ B hμ
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ),
      htend.eventually (Iic_mem_nhds (lt_add_of_pos_right (Real.sqrt B) hε))] with t ht0 htle
    exact (herr idx t ht0).trans htle

/-- Product-of-square-roots exponential envelope bridge: if
`‖err idx t‖ ≤ √(initNorm idx ^ 2 * exp (-μ₁ * t) + B₁) * √(initNorm idx ^ 2 * exp (-μ₂ * t) + B₂)`
for all `t ≥ 0` with `0 < μ₁`, `0 < μ₂`, `0 ≤ B₁`, `0 ≤ B₂`, and `0 ≤ initNorm idx`, then `err` is
globally UUB and each trajectory is ultimately bounded by `√(B₁ * B₂)`. -/
theorem isGloballyUUB_of_prod_sqrt_exp_bound {ι E : Type*} [SeminormedAddCommGroup E]
    {initNorm : ι → ℝ} {err : ι → ℝ → E} {μ₁ μ₂ B₁ B₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hinit : ∀ idx : ι, 0 ≤ initNorm idx)
    (herr : ∀ (idx : ι), ∀ t ≥ 0,
      ‖err idx t‖ ≤ Real.sqrt (initNorm idx ^ 2 * Real.exp (-μ₁ * t) + B₁) *
        Real.sqrt (initNorm idx ^ 2 * Real.exp (-μ₂ * t) + B₂)) :
    IsGloballyUUB initNorm err ∧
      ∀ idx : ι, IsUltimatelyBounded (err idx) (Real.sqrt (B₁ * B₂)) := by
  refine ⟨⟨Real.sqrt (B₁ + 1) * Real.sqrt (B₂ + 1),
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith)),
    fun a ha ↦ ?_⟩, fun idx ε hε ↦ ?_⟩
  · let T := max 0 (max (Real.log (a ^ 2) / μ₁) (Real.log (a ^ 2) / μ₂))
    refine ⟨T, le_max_left _ _, fun idx hidxa t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have ht_max : max (Real.log (a ^ 2) / μ₁) (Real.log (a ^ 2) / μ₂) ≤ t :=
      (le_max_right _ _).trans ht
    have h1 : initNorm idx ^ 2 * Real.exp (-μ₁ * t) ≤ 1 :=
      exp_decay_term_le_one (hinit idx) hidxa ha hμ₁ ((le_max_left _ _).trans ht_max)
    have h2 : initNorm idx ^ 2 * Real.exp (-μ₂ * t) ≤ 1 :=
      exp_decay_term_le_one (hinit idx) hidxa ha hμ₂ ((le_max_right _ _).trans ht_max)
    exact (herr idx t ht0).trans (mul_le_mul (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · have htend : Filter.Tendsto
        (fun t : ℝ ↦ Real.sqrt (initNorm idx ^ 2 * Real.exp (-μ₁ * t) + B₁) *
          Real.sqrt (initNorm idx ^ 2 * Real.exp (-μ₂ * t) + B₂))
        Filter.atTop (𝓝 (Real.sqrt (B₁ * B₂))) := by
      rw [Real.sqrt_mul hB₁]
      exact (tendsto_sqrt_exp_add (initNorm idx ^ 2) μ₁ B₁ hμ₁).mul
        (tendsto_sqrt_exp_add (initNorm idx ^ 2) μ₂ B₂ hμ₂)
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ),
      htend.eventually (Iic_mem_nhds (lt_add_of_pos_right (Real.sqrt (B₁ * B₂)) hε))]
      with t ht0 htle
    exact (herr idx t ht0).trans htle

end GlobalUUB

/-! ### 3. Safe Set, Control-Affine Systems, Nominal CBF, and Classical Chen DOB -/

section ControlAffineAndChenDOB

/-- Zero superlevel safe set $\mathcal{C} = \{x \in \mathbb{R}^n : h(x) \ge 0\}$. -/
def safeSet {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ h x}

/-- Definitional unfolding of `safeSet`. -/
theorem safeSet_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    safeSet h = {x | 0 ≤ h x} := rfl

@[simp, grind =]
theorem mem_safeSet_iff {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ safeSet h ↔ 0 ≤ h x := Iff.rfl

/-- Nominal disturbance-free control-affine vector field $f(x) + g(x) u$. -/
def controlAffineRHS {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  f x + matMulVec (g x) u

/-- Definitional unfolding of `controlAffineRHS`. -/
theorem controlAffineRHS_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    controlAffineRHS f g x u = f x + matMulVec (g x) u := rfl

/-- Total matched/unmatched state-dependent disturbance $d(x, t) = p(x) w(t)$. -/
def totalDisturbance {n l : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  matMulVec (p x) (w t)

/-- Definitional unfolding of `totalDisturbance`. -/
theorem totalDisturbance_def {n l : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    totalDisturbance p w x t = matMulVec (p x) (w t) := rfl

/-- Disturbed control-affine vector field $f(x) + g(x) u + p(x) w(t)$. -/
def disturbedControlAffineRHS {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  f x + matMulVec (g x) u + matMulVec (p x) (w t)

/-- Definitional unfolding of `disturbedControlAffineRHS`. -/
theorem disturbedControlAffineRHS_def {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    disturbedControlAffineRHS f g p w x u t =
      f x + matMulVec (g x) u + matMulVec (p x) (w t) := rfl

/-- Decomposition of `disturbedControlAffineRHS` into `controlAffineRHS` plus
`totalDisturbance`. -/
theorem disturbedControlAffineRHS_eq_add_totalDisturbance {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    disturbedControlAffineRHS f g p w x u t =
      controlAffineRHS f g x u + totalDisturbance p w x t := rfl

/-- Time derivative of the total disturbance $d(x(s), s) = p(x(s)) w(s)$ along trajectories
`x` and `w` on `Set.Ici 0`:
$\frac{d}{ds}(p(x) w) = p(x) \dot{w} + \sum_{i=1}^l w_i \frac{\partial p_i}{\partial x}(x)
\dot{x}$. -/
theorem hasDerivWithinAt_totalDisturbance {n l : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} {w' : EuclideanSpace ℝ (Fin l)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hp : DifferentiableAt ℝ p (x t))
    (hx : HasDerivWithinAt x x' (Set.Ici 0) t)
    (hw : HasDerivWithinAt w w' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ totalDisturbance p w (x s) s)
      (matMulVec (p (x t)) w' +
        ∑ i : Fin l, (w t).ofLp i •
          matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t)) x')
      (Set.Ici 0) t := by
  have hcol_diff : ∀ i : Fin l, DifferentiableAt ℝ (fun y ↦ matCol (p y) i) (x t) := by
    intro i
    let colCLM : Matrix (Fin n) (Fin l) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.mkContinuous
        { toFun := fun A ↦ matCol A i
          map_add' := fun _ _ ↦ by ext r; rfl
          map_smul' := fun _ _ ↦ by ext r; rfl }
        1 (fun A ↦ by
          change ‖matCol A i‖ ≤ 1 * ‖A‖
          rw [one_mul]
          exact norm_matCol_le A i)
    exact colCLM.differentiableAt.comp (x t) hp
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun i _ ↦
    ((euclideanProjCLM i).hasFDerivAt.comp_hasDerivWithinAt t hw).smul
      (hasDerivWithinAt_comp_jacobianMat (hcol_diff i) hx)
  have heq_pt : ∀ s : ℝ,
      (∑ i : Fin l, ((euclideanProjCLM i ∘ w) • fun τ ↦ matCol (p (x τ)) i) s) =
        totalDisturbance p w (x s) s := fun s ↦ by
    rw [totalDisturbance_def, matMulVec_eq_sum_matCol]
    rfl
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) ?_).congr_deriv ?_
  · rw [Finset.sum_apply, heq_pt s]
  · rw [Finset.sum_apply, heq_pt t]
  · simp only [Function.comp_apply, euclideanProjCLM_apply]
    rw [Finset.sum_add_distrib, add_comm, ← matMulVec_eq_sum_matCol (p (x t)) w']

/-- Nominal relative-degree-$1$ control barrier expression
$L_f h(x) + \langle \nabla h(x), g(x) u \rangle + \gamma h(x)$. -/
def nominalCBFCondition {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Dynamics.lieDeriv f h x + ⟪gradient h x, matMulVec (g x) u⟫ + γ * h x

/-- Definitional unfolding of `nominalCBFCondition`. -/
theorem nominalCBFCondition_def {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    nominalCBFCondition h f g γ x u =
      Dynamics.lieDeriv f h x + ⟪gradient h x, matMulVec (g x) u⟫ + γ * h x := rfl

/-- Affine-in-$u$ representation of `nominalCBFCondition` via transpose adjointness. -/
theorem nominalCBFCondition_eq_affine {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    nominalCBFCondition h f g γ x u =
      (Dynamics.lieDeriv f h x + γ * h x) + ⟪matMulVec (g x)ᵀ (gradient h x), u⟫ := by
  rw [nominalCBFCondition_def, inner_matMulVec_eq]
  ring

/-- Nominal relative-degree-$1$ zeroing control barrier function condition on $\mathbb{R}^n$:
`0 < γ`, `h` is differentiable, and
$\sup_{u \in \mathbb{R}^m} [L_f h(x) + L_g h(x) u + \gamma h(x)] \ge 0$ (in `EReal`) holds at
every state $x \in \mathbb{R}^n$. -/
def IsNominalCBF {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (γ : ℝ) : Prop :=
  0 < γ ∧ Differentiable ℝ h ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      (0 : EReal) ≤ ⨆ u : EuclideanSpace ℝ (Fin m),
        ((nominalCBFCondition h f g γ x u : ℝ) : EReal)

/-- Definitional unfolding of `IsNominalCBF`. -/
theorem isNominalCBF_def {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (γ : ℝ) :
    IsNominalCBF h f g γ =
      (0 < γ ∧ Differentiable ℝ h ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          (0 : EReal) ≤ ⨆ u : EuclideanSpace ℝ (Fin m),
            ((nominalCBFCondition h f g γ x u : ℝ) : EReal)) := rfl

@[simp, grind =]
theorem isNominalCBF_iff {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (γ : ℝ) :
    IsNominalCBF h f g γ ↔
      0 < γ ∧ Differentiable ℝ h ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          (0 : EReal) ≤ ⨆ u : EuclideanSpace ℝ (Fin m),
            ((nominalCBFCondition h f g γ x u : ℝ) : EReal) := Iff.rfl

/-- Pointwise control-existence characterization of `IsNominalCBF` (eliminating `EReal`). -/
theorem isNominalCBF_iff_exists {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (γ : ℝ) :
    IsNominalCBF h f g γ ↔
      0 < γ ∧ Differentiable ℝ h ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          ∃ u : EuclideanSpace ℝ (Fin m), 0 ≤ nominalCBFCondition h f g γ x u := by
  rw [isNominalCBF_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  simp_rw [nominalCBFCondition_eq_affine]
  exact ereal_iSup_affine_nonneg_iff _ _

/-- Forward invariance of `safeSet h` for the nominal control-affine system
$\dot{x} = f(x) + g(x) u(x)$: any trajectory `x` on `[0, ∞)` starting in `safeSet h` under a
feedback law satisfying `0 ≤ nominalCBFCondition h f g γ (x s) (u (x s))` satisfies
`h (x 0) * exp (-γ * t) ≤ h (x t)` and remains in `safeSet h` for all `t ≥ 0`. -/
theorem mem_safeSet_of_nominalCBF {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {γ : ℝ} {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hh : Differentiable ℝ h)
    (hx : ∀ s ∈ Set.Ici 0,
      HasDerivWithinAt x (controlAffineRHS f g (x s) (u (x s))) (Set.Ici 0) s)
    (hu : ∀ s ∈ Set.Ici 0, 0 ≤ nominalCBFCondition h f g γ (x s) (u (x s)))
    (hx0 : x 0 ∈ safeSet h) {t : ℝ} (ht : 0 ≤ t) :
    h (x 0) * Real.exp (-γ * t) ≤ h (x t) ∧ x t ∈ safeSet h := by
  have hhd : ∀ s ∈ Set.Ici 0,
      HasDerivWithinAt (fun τ ↦ h (x τ))
        (Dynamics.lieDeriv f h (x s) + ⟪gradient h (x s), matMulVec (g (x s)) (u (x s))⟫)
        (Set.Ici 0) s := by
    intro s hs
    have hcomp := hasDerivWithinAt_comp_gradient (hh (x s)) (hx s hs)
    rw [controlAffineRHS_def, inner_add_right, inner_gradient_eq_lieDeriv] at hcomp
    exact hcomp
  have hge : h (x 0) * Real.exp (-γ * t) ≤ h (x t) :=
    ge_mul_exp_of_hasDerivWithinAt_add_mul_nonneg hhd
      (fun s hs ↦ by simpa only [nominalCBFCondition_def] using hu s hs) ht
  refine ⟨hge, mem_safeSet_iff h (x t) |>.mpr ?_⟩
  exact le_trans (mul_nonneg (mem_safeSet_iff h (x 0) |>.mp hx0) (Real.exp_nonneg _)) hge

/-- Classical nonlinear disturbance-observer estimate $\hat{w} = z + q(x)$. -/
def chenDOBEstimate {n k : ℕ}
    (z : EuclideanSpace ℝ (Fin k))
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  z + q x

/-- Definitional unfolding of `chenDOBEstimate`. -/
theorem chenDOBEstimate_def {n k : ℕ}
    (z : EuclideanSpace ℝ (Fin k))
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    chenDOBEstimate z q x = z + q x := rfl

/-- Internal state dynamics of the classical nonlinear disturbance observer:
$\dot{z} = -l(x) p(x) z - l(x)[f(x) + g(x) u + p(x) q(x)]$. -/
def chenDOBInternalRHS {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin k) ℝ)
    (l : EuclideanSpace ℝ (Fin n) → Matrix (Fin k) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  -matMulVec (l x * p x) z -
    matMulVec (l x) (f x + matMulVec (g x) u + matMulVec (p x) (q x))

/-- Definitional unfolding of `chenDOBInternalRHS`. -/
theorem chenDOBInternalRHS_def {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin k) ℝ)
    (l : EuclideanSpace ℝ (Fin n) → Matrix (Fin k) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin k)) :
    chenDOBInternalRHS f g p l q x u z =
      -matMulVec (l x * p x) z -
        matMulVec (l x) (f x + matMulVec (g x) u + matMulVec (p x) (q x)) := rfl

/-- Disturbance estimation error $e_w = w - \hat{w}$ for the classical nonlinear disturbance
observer. -/
def chenDOBError {k : ℕ} (w zHat : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  w - zHat

/-- Definitional unfolding of `chenDOBError`. -/
theorem chenDOBError_def {k : ℕ} (w zHat : EuclideanSpace ℝ (Fin k)) :
    chenDOBError w zHat = w - zHat := rfl

/-- Error dynamics of the classical nonlinear disturbance observer under a constant/slowly varying
disturbance (`HasDerivWithinAt w 0 (Set.Ici 0) t`) and the PDE $\frac{\partial q}{\partial x} = l$:
the estimation error $e_w(s) = w(s) - (z(s) + q(x(s)))$ satisfies
$\dot{e}_w(t) = -l(x(t)) p(x(t)) e_w(t)$. -/
theorem hasDerivWithinAt_chenDOBError {n m k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin k) ℝ}
    {l : EuclideanSpace ℝ (Fin n) → Matrix (Fin k) (Fin n) ℝ}
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {w z : ℝ → EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hq : Differentiable ℝ q) (hpde : ∀ y, jacobianMat q y = l y)
    (hx : HasDerivWithinAt x (disturbedControlAffineRHS f g p w (x t) (u t) t) (Set.Ici 0) t)
    (hz : HasDerivWithinAt z (chenDOBInternalRHS f g p l q (x t) (u t) (z t)) (Set.Ici 0) t)
    (hw : HasDerivWithinAt w 0 (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ chenDOBError (w s) (chenDOBEstimate (z s) q (x s)))
      (-matMulVec (l (x t) * p (x t)) (chenDOBError (w t) (chenDOBEstimate (z t) q (x t))))
      (Set.Ici 0) t := by
  have hqx : HasDerivWithinAt (fun s ↦ q (x s))
      (matMulVec (l (x t)) (disturbedControlAffineRHS f g p w (x t) (u t) t)) (Set.Ici 0) t := by
    simpa only [hpde (x t)] using hasDerivWithinAt_comp_jacobianMat (hq (x t)) hx
  have hhat := hz.add hqx
  refine (hw.sub hhat).congr_deriv ?_
  simp only [chenDOBInternalRHS_def, disturbedControlAffineRHS_def, chenDOBError_def,
    chenDOBEstimate_def, matMulVec_mul, matMulVec_add, matMulVec_sub]
  abel

end ControlAffineAndChenDOB

/-! ### 4. Vector IRD, Vector DRD, Minimum Relative Degrees & Uniform Lower Relative Degree -/

section VectorRelativeDegree

/-- Vector input relative degree $\sigma = (\sigma_1, \dots, \sigma_m)$ at `x₀` for a
multiple-input single-output control-affine system: for each input channel $j$, `1 ≤ σ j`,
$L_{g_j} L_f^k h(x) = 0$ on a neighborhood of `x₀` for all $0 \le k < \sigma_j - 1$, and
$L_{g_j} L_f^{\sigma_j - 1} h(x_0) \ne 0$. -/
def HasVectorIRDAt {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Fin m → ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ j : Fin m, 1 ≤ σ j) ∧
    (∀ j : Fin m, ∀ k < σ j - 1,
      ∀ᶠ x in 𝓝 x₀,
        Dynamics.lieDeriv (fun y ↦ matCol (g y) j) (Dynamics.iteratedLieDeriv f k h) x = 0) ∧
    (∀ j : Fin m,
      Dynamics.lieDeriv (fun y ↦ matCol (g y) j)
        (Dynamics.iteratedLieDeriv f (σ j - 1) h) x₀ ≠ 0)

/-- Definitional unfolding of `HasVectorIRDAt`. -/
theorem hasVectorIRDAt_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Fin m → ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasVectorIRDAt f g h σ x₀ =
      ((∀ j : Fin m, 1 ≤ σ j) ∧
        (∀ j : Fin m, ∀ k < σ j - 1,
          ∀ᶠ x in 𝓝 x₀,
            Dynamics.lieDeriv (fun y ↦ matCol (g y) j) (Dynamics.iteratedLieDeriv f k h) x = 0) ∧
        (∀ j : Fin m,
          Dynamics.lieDeriv (fun y ↦ matCol (g y) j)
            (Dynamics.iteratedLieDeriv f (σ j - 1) h) x₀ ≠ 0)) := rfl

@[simp, grind =]
theorem hasVectorIRDAt_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Fin m → ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasVectorIRDAt f g h σ x₀ ↔
      (∀ j : Fin m, 1 ≤ σ j) ∧
        (∀ j : Fin m, ∀ k < σ j - 1,
          ∀ᶠ x in 𝓝 x₀,
            Dynamics.lieDeriv (fun y ↦ matCol (g y) j) (Dynamics.iteratedLieDeriv f k h) x = 0) ∧
        (∀ j : Fin m,
          Dynamics.lieDeriv (fun y ↦ matCol (g y) j)
            (Dynamics.iteratedLieDeriv f (σ j - 1) h) x₀ ≠ 0) := Iff.rfl

/-- Vector disturbance relative degree $\nu = (\nu_1, \dots, \nu_l)$ at `x₀` with respect to the
columns of the disturbance matrix `p`. -/
def HasVectorDRDAt {n l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : Fin l → ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin l, 1 ≤ ν i) ∧
    (∀ i : Fin l, ∀ k < ν i - 1,
      ∀ᶠ x in 𝓝 x₀,
        Dynamics.lieDeriv (fun y ↦ matCol (p y) i) (Dynamics.iteratedLieDeriv f k h) x = 0) ∧
    (∀ i : Fin l,
      Dynamics.lieDeriv (fun y ↦ matCol (p y) i)
        (Dynamics.iteratedLieDeriv f (ν i - 1) h) x₀ ≠ 0)

/-- Definitional unfolding of `HasVectorDRDAt`. -/
theorem hasVectorDRDAt_def {n l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : Fin l → ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasVectorDRDAt f p h ν x₀ =
      ((∀ i : Fin l, 1 ≤ ν i) ∧
        (∀ i : Fin l, ∀ k < ν i - 1,
          ∀ᶠ x in 𝓝 x₀,
            Dynamics.lieDeriv (fun y ↦ matCol (p y) i) (Dynamics.iteratedLieDeriv f k h) x = 0) ∧
        (∀ i : Fin l,
          Dynamics.lieDeriv (fun y ↦ matCol (p y) i)
            (Dynamics.iteratedLieDeriv f (ν i - 1) h) x₀ ≠ 0)) := rfl

@[simp, grind =]
theorem hasVectorDRDAt_iff {n l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : Fin l → ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasVectorDRDAt f p h ν x₀ ↔
      (∀ i : Fin l, 1 ≤ ν i) ∧
        (∀ i : Fin l, ∀ k < ν i - 1,
          ∀ᶠ x in 𝓝 x₀,
            Dynamics.lieDeriv (fun y ↦ matCol (p y) i) (Dynamics.iteratedLieDeriv f k h) x = 0) ∧
        (∀ i : Fin l,
          Dynamics.lieDeriv (fun y ↦ matCol (p y) i)
            (Dynamics.iteratedLieDeriv f (ν i - 1) h) x₀ ≠ 0) := Iff.rfl

/-- Minimum relative degree $\min_{j \in \mathrm{Fin}\, d} \sigma_j$ over a nonempty channel index
set `Fin d` (`[NeZero d]`). -/
def minVecRelDeg {d : ℕ} [NeZero d] (σ : Fin d → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty σ

/-- Definitional unfolding of `minVecRelDeg`. -/
theorem minVecRelDeg_def {d : ℕ} [NeZero d] (σ : Fin d → ℕ) :
    minVecRelDeg σ = Finset.univ.inf' Finset.univ_nonempty σ := rfl

/-- `minVecRelDeg σ` is bounded above by every channel entry `σ j`. -/
theorem minVecRelDeg_le {d : ℕ} [NeZero d] (σ : Fin d → ℕ) (j : Fin d) :
    minVecRelDeg σ ≤ σ j :=
  Finset.inf'_le σ (Finset.mem_univ j)

@[simp, grind =]
theorem le_minVecRelDeg_iff {d : ℕ} [NeZero d] {r : ℕ} {σ : Fin d → ℕ} :
    r ≤ minVecRelDeg σ ↔ ∀ j : Fin d, r ≤ σ j := by
  simp [minVecRelDeg_def]

@[simp, grind =]
theorem minVecRelDeg_lt_iff {d : ℕ} [NeZero d] {σ : Fin d → ℕ} {r : ℕ} :
    minVecRelDeg σ < r ↔ ∃ j : Fin d, σ j < r := by
  simp [minVecRelDeg_def]

/-- Attainment of `minVecRelDeg σ` at some channel index `j : Fin d`. -/
theorem exists_eq_minVecRelDeg {d : ℕ} [NeZero d] (σ : Fin d → ℕ) :
    ∃ j : Fin d, σ j = minVecRelDeg σ := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty σ
  exact ⟨j, hj.symm⟩

/-- Positivity bound `1 ≤ minVecRelDeg σ` whenever every channel has relative degree at least
`1`. -/
theorem one_le_minVecRelDeg {d : ℕ} [NeZero d] {σ : Fin d → ℕ} (hσ : ∀ j : Fin d, 1 ≤ σ j) :
    1 ≤ minVecRelDeg σ :=
  le_minVecRelDeg_iff.mpr hσ

/-- Uniform lower relative degree $\iota \ge 1$ with respect to both control and disturbance
channels: for every order $k$ with $k + 1 < \iota$, both $L_{g_j} L_f^k h(x) = 0$ and
$L_{p_i} L_f^k h(x) = 0$ hold identically on $\mathbb{R}^n$, without requiring global
nonvanishing of $L_{p_i} L_f^{\iota - 1} h$. -/
def HasUniformLowerRelDeg {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ι : ℕ) : Prop :=
  1 ≤ ι ∧
    (∀ k, k + 1 < ι → ∀ (x : EuclideanSpace ℝ (Fin n)) (j : Fin m),
      Dynamics.lieDeriv (fun y ↦ matCol (g y) j) (Dynamics.iteratedLieDeriv f k h) x = 0) ∧
    (∀ k, k + 1 < ι → ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin l),
      Dynamics.lieDeriv (fun y ↦ matCol (p y) i) (Dynamics.iteratedLieDeriv f k h) x = 0)

/-- Definitional unfolding of `HasUniformLowerRelDeg`. -/
theorem hasUniformLowerRelDeg_def {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ι : ℕ) :
    HasUniformLowerRelDeg f g p h ι =
      (1 ≤ ι ∧
        (∀ k, k + 1 < ι → ∀ (x : EuclideanSpace ℝ (Fin n)) (j : Fin m),
          Dynamics.lieDeriv (fun y ↦ matCol (g y) j) (Dynamics.iteratedLieDeriv f k h) x = 0) ∧
        (∀ k, k + 1 < ι → ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin l),
          Dynamics.lieDeriv (fun y ↦ matCol (p y) i) (Dynamics.iteratedLieDeriv f k h) x = 0)) :=
  rfl

/-- Logical characterization of `HasUniformLowerRelDeg`. -/
theorem hasUniformLowerRelDeg_iff {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (ι : ℕ) :
    HasUniformLowerRelDeg f g p h ι ↔
      1 ≤ ι ∧
        (∀ k, k + 1 < ι → ∀ (x : EuclideanSpace ℝ (Fin n)) (j : Fin m),
          Dynamics.lieDeriv (fun y ↦ matCol (g y) j) (Dynamics.iteratedLieDeriv f k h) x = 0) ∧
        (∀ k, k + 1 < ι → ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin l),
          Dynamics.lieDeriv (fun y ↦ matCol (p y) i) (Dynamics.iteratedLieDeriv f k h) x = 0) :=
  Iff.rfl

/-- `HasUniformLowerRelDeg` at order `1` holds unconditionally for all `f`, `g`, `p`, and `h`. -/
@[simp]
theorem hasUniformLowerRelDeg_one {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasUniformLowerRelDeg f g p h 1 :=
  ⟨le_rfl, fun _ hk ↦ absurd hk (by omega), fun _ hk ↦ absurd hk (by omega)⟩

/-- Global vector IRD with `minVecRelDeg σ = ι` together with vanishing of lower-order disturbance
Lie derivatives implies `HasUniformLowerRelDeg f g p h ι` (allowing `L_{p_i} L_f^{ι - 1} h` to
vanish at singular points). -/
theorem hasUniformLowerRelDeg_of_hasVectorIRDAt {n m l : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {σ : Fin m → ℕ} {ι : ℕ}
    (hIRD : ∀ x : EuclideanSpace ℝ (Fin n), HasVectorIRDAt f g h σ x)
    (hmin : minVecRelDeg σ = ι)
    (hDRD_low : ∀ k, k + 1 < ι → ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin l),
      Dynamics.lieDeriv (fun y ↦ matCol (p y) i) (Dynamics.iteratedLieDeriv f k h) x = 0) :
    HasUniformLowerRelDeg f g p h ι := by
  subst hmin
  refine ⟨one_le_minVecRelDeg (hIRD 0).1, fun k hk x j ↦ ?_, hDRD_low⟩
  have hle : minVecRelDeg σ ≤ σ j := minVecRelDeg_le σ j
  exact ((hIRD x).2.1 j k (by omega)).self_of_nhds

/-- Global vector IRD and vector DRD with `minVecRelDeg σ = ι` and `ι ≤ minVecRelDeg ν` imply
`HasUniformLowerRelDeg f g p h ι`. -/
theorem hasUniformLowerRelDeg_of_hasVectorIRDAt_hasVectorDRDAt {n m l : ℕ}
    [NeZero m] [NeZero l]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {σ : Fin m → ℕ} {ν : Fin l → ℕ} {ι : ℕ}
    (hIRD : ∀ x : EuclideanSpace ℝ (Fin n), HasVectorIRDAt f g h σ x)
    (hDRD : ∀ x : EuclideanSpace ℝ (Fin n), HasVectorDRDAt f p h ν x)
    (hminI : minVecRelDeg σ = ι) (hminD : ι ≤ minVecRelDeg ν) :
    HasUniformLowerRelDeg f g p h ι := by
  refine hasUniformLowerRelDeg_of_hasVectorIRDAt hIRD hminI fun k hk x i ↦ ?_
  have hle : ι ≤ ν i := hminD.trans (minVecRelDeg_le ν i)
  exact ((hDRD x).2.1 i k (by omega)).self_of_nhds

/-- Under `HasUniformLowerRelDeg f g p h ι`, the directional derivative of $L_f^k h$ along
`matMulVec (g x) u` vanishes for every $k$ with $k + 1 < \iota$. -/
theorem HasUniformLowerRelDeg.inner_gradient_matMulVec_g_eq_zero {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {ι k : ℕ}
    (hrel : HasUniformLowerRelDeg f g p h ι) (hk : k + 1 < ι)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪gradient (Dynamics.iteratedLieDeriv f k h) x, matMulVec (g x) u⟫ = 0 := by
  rw [matMulVec_eq_sum_matCol, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_smul_right, inner_gradient_eq_lieDeriv (fun y ↦ matCol (g y) j), hrel.2.1 k hk x j,
    mul_zero]

/-- Under `HasUniformLowerRelDeg f g p h ι`, the directional derivative of $L_f^k h$ along
`matMulVec (p x) w` vanishes for every $k$ with $k + 1 < \iota$. -/
theorem HasUniformLowerRelDeg.inner_gradient_matMulVec_p_eq_zero {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {ι k : ℕ}
    (hrel : HasUniformLowerRelDeg f g p h ι) (hk : k + 1 < ι)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin l)) :
    ⟪gradient (Dynamics.iteratedLieDeriv f k h) x, matMulVec (p x) w⟫ = 0 := by
  rw [matMulVec_eq_sum_matCol, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_right, inner_gradient_eq_lieDeriv (fun y ↦ matCol (p y) i), hrel.2.2 k hk x i,
    mul_zero]

end VectorRelativeDegree

/-! ### 5. Disturbance-Bound Regularity Predicate -/

section DisturbanceBound

/-- Boundedness and differentiability assumption on the external disturbance signal
`w : ℝ → EuclideanSpace ℝ (Fin l)` over `[0, ∞)`: `0 < ω₀`, `0 < ω₁`, `w` is differentiable on
`Set.Ici 0`, `‖w t‖ ≤ ω₀` for all `t ≥ 0`, and `‖derivWithin w (Set.Ici 0) t‖ ≤ ω₁` for all
`t ≥ 0`. -/
def SatisfiesDisturbanceBound {l : ℕ}
    (w : ℝ → EuclideanSpace ℝ (Fin l)) (ω₀ ω₁ : ℝ) : Prop :=
  0 < ω₀ ∧ 0 < ω₁ ∧ DifferentiableOn ℝ w (Set.Ici 0) ∧
    (∀ t ≥ 0, ‖w t‖ ≤ ω₀) ∧ (∀ t ≥ 0, ‖derivWithin w (Set.Ici 0) t‖ ≤ ω₁)

/-- Definitional unfolding of `SatisfiesDisturbanceBound`. -/
theorem satisfiesDisturbanceBound_def {l : ℕ}
    (w : ℝ → EuclideanSpace ℝ (Fin l)) (ω₀ ω₁ : ℝ) :
    SatisfiesDisturbanceBound w ω₀ ω₁ =
      (0 < ω₀ ∧ 0 < ω₁ ∧ DifferentiableOn ℝ w (Set.Ici 0) ∧
        (∀ t ≥ 0, ‖w t‖ ≤ ω₀) ∧ (∀ t ≥ 0, ‖derivWithin w (Set.Ici 0) t‖ ≤ ω₁)) := rfl

/-- Logical characterization of `SatisfiesDisturbanceBound`. -/
@[simp, grind =]
theorem satisfiesDisturbanceBound_iff {l : ℕ}
    (w : ℝ → EuclideanSpace ℝ (Fin l)) (ω₀ ω₁ : ℝ) :
    SatisfiesDisturbanceBound w ω₀ ω₁ ↔
      0 < ω₀ ∧ 0 < ω₁ ∧ DifferentiableOn ℝ w (Set.Ici 0) ∧
        (∀ t ≥ 0, ‖w t‖ ≤ ω₀) ∧ (∀ t ≥ 0, ‖derivWithin w (Set.Ici 0) t‖ ≤ ω₁) := Iff.rfl

/-- Positivity of the amplitude bound `ω₀` in `SatisfiesDisturbanceBound`. -/
theorem SatisfiesDisturbanceBound.omega0_pos {l : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} {ω₀ ω₁ : ℝ}
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) : 0 < ω₀ := hw.1

/-- Positivity of the derivative bound `ω₁` in `SatisfiesDisturbanceBound`. -/
theorem SatisfiesDisturbanceBound.omega1_pos {l : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} {ω₀ ω₁ : ℝ}
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) : 0 < ω₁ := hw.2.1

/-- Differentiability of `w` on `Set.Ici 0` from `SatisfiesDisturbanceBound`. -/
theorem SatisfiesDisturbanceBound.differentiableOn {l : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} {ω₀ ω₁ : ℝ}
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) : DifferentiableOn ℝ w (Set.Ici 0) := hw.2.2.1

/-- Continuity of `w` on `Set.Ici 0` from `SatisfiesDisturbanceBound`. -/
theorem SatisfiesDisturbanceBound.continuousOn {l : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} {ω₀ ω₁ : ℝ}
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) : ContinuousOn w (Set.Ici 0) :=
  hw.differentiableOn.continuousOn

/-- Right-hand differentiability `HasDerivWithinAt w (derivWithin w (Set.Ici 0) t) (Set.Ici 0) t`
for `t ≥ 0` from `SatisfiesDisturbanceBound`. -/
theorem SatisfiesDisturbanceBound.hasDerivWithinAt {l : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} {ω₀ ω₁ : ℝ}
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt w (derivWithin w (Set.Ici 0) t) (Set.Ici 0) t :=
  (hw.differentiableOn t ht).hasDerivWithinAt

/-- Pointwise norm bound `‖w t‖ ≤ ω₀` for `t ≥ 0`. -/
theorem SatisfiesDisturbanceBound.norm_le {l : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} {ω₀ ω₁ : ℝ}
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖w t‖ ≤ ω₀ :=
  hw.2.2.2.1 t ht

/-- Pointwise derivative norm bound `‖derivWithin w (Set.Ici 0) t‖ ≤ ω₁` for `t ≥ 0`. -/
theorem SatisfiesDisturbanceBound.norm_derivWithin_le {l : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} {ω₀ ω₁ : ℝ}
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖derivWithin w (Set.Ici 0) t‖ ≤ ω₁ :=
  hw.2.2.2.2 t ht

/-- Constructor for `SatisfiesDisturbanceBound` from global differentiability `Differentiable ℝ w`
and bounds on `‖w t‖` and `‖deriv w t‖` for `t ≥ 0`. -/
theorem SatisfiesDisturbanceBound.of_differentiable {l : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} {ω₀ ω₁ : ℝ}
    (hω₀ : 0 < ω₀) (hω₁ : 0 < ω₁) (hw : Differentiable ℝ w)
    (hw₀ : ∀ t ≥ 0, ‖w t‖ ≤ ω₀) (hw₁ : ∀ t ≥ 0, ‖deriv w t‖ ≤ ω₁) :
    SatisfiesDisturbanceBound w ω₀ ω₁ := by
  refine ⟨hω₀, hω₁, hw.differentiableOn, hw₀, fun t ht ↦ ?_⟩
  rw [(hw t).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact hw₁ t ht

end DisturbanceBound

end Papers.arxiv_2309_06718
