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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2309_06718.DisturbanceBenchmarks
public import Papers.arxiv_2309_06718.SafeControl
public import Papers.arxiv_2309_06718.Tracking

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section V Planar Nonlinear Benchmark System (Example 1)

Smoothness, right-invertibility, dynamic surface filtering, relative-degree and singularity
analysis, Theorem 1 / Proposition 1 instantiation, universal CBF-QP feasibility, and joint
initial-state satisfiability for Example 1 of `arXiv:2309.06718v2`, proved under standard Lean
axioms.

## Main declarations

* `ex1Drift`, `ex1InputMat`, `ex1DistMat`, `ex1Ref`, `ex1InitState`, `ex1Barrier1`, `ex1Barrier2`.
* `contDiff_ex1Drift`, `contDiff_ex1InputMat`, `contDiff_ex1DistMat`, `contDiff_ex1Barrier1`,
  `contDiff_ex1Barrier2`.
* `ex1InputMat_right_invertible`, `isSmoothRightInverse_ex1InputMat`, `isBoundedReference_ex1Ref`,
  `ex1_isDynamicSurfaceFilter`.
* `ex1DistMat_zero`, `not_hasVectorDRDAt_ex1Barrier1_zero`, `hasUniformLowerRelDeg_ex1Barrier1`,
  `hasUniformLowerRelDeg_ex1Barrier2`, `hasVectorIRDAt_ex1Barrier1`, `hasVectorIRDAt_ex1Barrier2`,
  `hasVectorDRDAt_ex1Barrier1`, `hasVectorDRDAt_ex1Barrier2`.
* `ex1_validIIDOBParams`, `ex1_iidob_globallyUUB`, `ex1_tracking_globallyUUB`,
  `ex1_cbfqp_feasible_barrier1`, `ex1_cbfqp_feasible_barrier2`, `ex1_exists_joint_initial_states`.

## Source correspondence

From `main.tex` (`arXiv:2309.06718v2`), Section V:
* Example 1 (`\label{sim:numericalsystem}`, eq. (29), lines 596–645): `ex1Drift`, `ex1InputMat`,
  `ex1DistMat`, `ex1Ref`, `ex1InitState`, `ex1Barrier1`, `ex1Barrier2`, `ex1_validIIDOBParams`,
  `ex1_iidob_globallyUUB`, `ex1_tracking_globallyUUB`, `ex1_cbfqp_feasible_barrier1`,
  `ex1_cbfqp_feasible_barrier2`, `ex1_exists_joint_initial_states`.

## Formalization Notes

See `DisturbanceBenchmarks.lean` and `README.md#formalization-notes` regarding the repaired
Example 1 disturbance bound `(10, 26)` replacing `(8, 26)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2309_06718

section PrivateHelpers

private def ex1ProjCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp] private lemma ex1ProjCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ex1ProjCLM i x = x.ofLp i := rfl

private def ex1MatrixEntryCLM {n m : ℕ} (i : Fin n) (j : Fin m) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j)

private lemma ex1_euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

private lemma ex1_matrix_eq_sum_smul_single {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    A = ∑ i : Fin n, ∑ j : Fin m, A i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.sum_apply, Matrix.single, ite_and]

private lemma ex1_contDiff_euclidean_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {r : ℕ∞ω} {F : E → EuclideanSpace ℝ (Fin n)} :
    ContDiff ℝ r F ↔ ∀ i : Fin n, ContDiff ℝ r (fun x ↦ (F x).ofLp i) := by
  refine ⟨fun hF i ↦ (ex1ProjCLM i).contDiff.comp hF, fun hcoord ↦ ?_⟩
  rw [funext fun x ↦ ex1_euclideanSpace_eq_sum_single (F x)]
  exact ContDiff.sum fun i _ ↦ (hcoord i).smul contDiff_const

private lemma ex1_contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} :
    ContDiff ℝ r M ↔ ∀ (i : Fin n) (j : Fin m), ContDiff ℝ r (fun x ↦ M x i j) := by
  refine ⟨fun hM i j ↦ (ex1MatrixEntryCLM i j).contDiff.comp hM, fun hcoord ↦ ?_⟩
  rw [funext fun x ↦ ex1_matrix_eq_sum_smul_single (M x)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hcoord i j).smul contDiff_const

private lemma ex1_hasDerivAt_euclidean_iff {n : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin n)}
    {v' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt v v' t ↔ ∀ i : Fin n, HasDerivAt (fun τ ↦ (v τ).ofLp i) (v'.ofLp i) t := by
  refine ⟨fun hv i ↦ (ex1ProjCLM i).hasFDerivAt.comp_hasDerivAt t hv, fun hcoord ↦ ?_⟩
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv
    (ex1_euclideanSpace_eq_sum_single v').symm
  simpa only [Finset.sum_apply] using ex1_euclideanSpace_eq_sum_single (v τ)

private lemma ex1_lieDeriv_ofLp {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    Dynamics.lieDeriv V (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) x = (V x).ofLp i := by
  rw [Dynamics.lieDeriv_def]; change fderiv ℝ (ex1ProjCLM i) x (V x) = _; rw [(ex1ProjCLM i).fderiv]
  rfl

end PrivateHelpers

section PlanarNonlinearExample

/-- Drift vector field $f(x) = [x_2, x_1 x_2]^\top$ on `EuclideanSpace ℝ (Fin 2)`. -/
def ex1Drift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0 * x.ofLp 1]

/-- Definitional unfolding of `ex1Drift`. -/
theorem ex1Drift_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Drift x = WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0 * x.ofLp 1] := rfl

@[simp, grind =] theorem ex1Drift_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (ex1Drift x).ofLp 0 = x.ofLp 1 := rfl
@[simp, grind =] theorem ex1Drift_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (ex1Drift x).ofLp 1 = x.ofLp 0 * x.ofLp 1 := rfl

/-- Input matrix field $g(x) = \mathrm{diag}(1, 1 + \sin^2(x_1))$ on `EuclideanSpace ℝ (Fin 2)`. -/
def ex1InputMat (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 1 + Real.sin (x.ofLp 0) ^ 2]

/-- Definitional unfolding of `ex1InputMat`. -/
theorem ex1InputMat_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex1InputMat x = Matrix.diagonal ![1, 1 + Real.sin (x.ofLp 0) ^ 2] := rfl

@[simp, grind =] theorem ex1InputMat_apply (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ex1InputMat x i j = if i = j then (![(1 : ℝ), 1 + Real.sin (x.ofLp 0) ^ 2] i) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Disturbance coupling matrix $p(x) = [x_1, x_2]^\top \in \mathbb{R}^{2 \times 1}$. -/
def ex1DistMat (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i (_ : Fin 1) ↦ x.ofLp i

/-- Definitional unfolding of `ex1DistMat`. -/
theorem ex1DistMat_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex1DistMat x = Matrix.of fun i (_ : Fin 1) ↦ x.ofLp i := rfl

@[simp, grind =] theorem ex1DistMat_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (j : Fin 1) :
    ex1DistMat x i j = x.ofLp i := rfl

/-- Circular reference trajectory $x_d(t) = [2 \sin t, 2 \cos t]^\top$ in $\mathbb{R}^2$. -/
def ex1Ref (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.sin t, 2 * Real.cos t]

/-- Definitional unfolding of `ex1Ref`. -/
theorem ex1Ref_def (t : ℝ) : ex1Ref t = WithLp.toLp 2 ![2 * Real.sin t, 2 * Real.cos t] := rfl

@[simp, grind =] theorem ex1Ref_apply_zero (t : ℝ) : (ex1Ref t).ofLp 0 = 2 * Real.sin t := rfl
@[simp, grind =] theorem ex1Ref_apply_one (t : ℝ) : (ex1Ref t).ofLp 1 = 2 * Real.cos t := rfl

/-- Initial state $x(0) = [-1/2, -1/2]^\top$ of the planar nonlinear simulation system. -/
def ex1InitState : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -1 / 2]

/-- Definitional unfolding of `ex1InitState`. -/
theorem ex1InitState_def : ex1InitState = WithLp.toLp 2 ![-1 / 2, -1 / 2] := rfl

@[simp, grind =] theorem ex1InitState_apply_zero : ex1InitState.ofLp 0 = -1 / 2 := rfl
@[simp, grind =] theorem ex1InitState_apply_one : ex1InitState.ofLp 1 = -1 / 2 := rfl

/-- First safety barrier function $h_1(x) = x_1 + 1$ defining $\mathcal{C}_1 = \{x_1 \ge -1\}$. -/
def ex1Barrier1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x.ofLp 0 + 1

/-- Definitional unfolding of `ex1Barrier1`. -/
theorem ex1Barrier1_def (x : EuclideanSpace ℝ (Fin 2)) : ex1Barrier1 x = x.ofLp 0 + 1 := rfl

/-- Second safety barrier function $h_2(x) = 1 - x_2$ defining $\mathcal{C}_2 = \{x_2 \le 1\}$. -/
def ex1Barrier2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 - x.ofLp 1

/-- Definitional unfolding of `ex1Barrier2`. -/
theorem ex1Barrier2_def (x : EuclideanSpace ℝ (Fin 2)) : ex1Barrier2 x = 1 - x.ofLp 1 := rfl

/-- Smoothness ($C^\infty$) of `ex1Drift`. -/
theorem contDiff_ex1Drift : ContDiff ℝ ⊤ ex1Drift := by
  rw [ex1_contDiff_euclidean_iff]; intro i; fin_cases i
  · exact (ex1ProjCLM 1).contDiff
  · exact (ex1ProjCLM 0).contDiff.mul (ex1ProjCLM 1).contDiff

/-- Smoothness ($C^\infty$) of `ex1InputMat`. -/
theorem contDiff_ex1InputMat : ContDiff ℝ ⊤ ex1InputMat := by
  rw [ex1_contDiff_matrix_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp only [ex1InputMat_apply, Fin.zero_eta, Fin.isValue,
    ↓reduceIte, Matrix.cons_val_zero]
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.add ((Real.contDiff_sin.comp (ex1ProjCLM 0).contDiff).pow 2)

/-- Smoothness ($C^\infty$) of `ex1DistMat`. -/
theorem contDiff_ex1DistMat : ContDiff ℝ ⊤ ex1DistMat :=
  ex1_contDiff_matrix_iff.mpr fun i _ ↦ (ex1ProjCLM i).contDiff

/-- Smoothness ($C^\infty$) of `ex1Barrier1`. -/
theorem contDiff_ex1Barrier1 : ContDiff ℝ ⊤ ex1Barrier1 :=
  (ex1ProjCLM 0).contDiff.add contDiff_const

/-- Smoothness ($C^\infty$) of `ex1Barrier2`. -/
theorem contDiff_ex1Barrier2 : ContDiff ℝ ⊤ ex1Barrier2 :=
  contDiff_const.sub (ex1ProjCLM 1).contDiff

/-- Pointwise right-invertibility of `ex1InputMat` across all of $\mathbb{R}^2$. -/
theorem ex1InputMat_right_invertible (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℝ, ex1InputMat x * R = 1 := by
  have hpos : 0 < 1 + Real.sin (x.ofLp 0) ^ 2 := by positivity
  refine ⟨Matrix.diagonal ![1, (1 + Real.sin (x.ofLp 0) ^ 2)⁻¹], ?_⟩
  rw [ex1InputMat_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hpos.ne']

/-- Global $C^1$ right inverse of `ex1InputMat` via `Matrix.pinv`. -/
theorem isSmoothRightInverse_ex1InputMat :
    IsSmoothRightInverse ex1InputMat (fun x ↦ (ex1InputMat x).pinv) :=
  isSmoothRightInverse_pinv (contDiff_ex1InputMat.of_le le_top)
    ex1InputMat_right_invertible

/-- `ex1Ref` satisfies `IsBoundedReference` on $[0, \infty)$. -/
theorem isBoundedReference_ex1Ref : IsBoundedReference ex1Ref := by
  have hcd : ContDiff ℝ 2 ex1Ref := ex1_contDiff_euclidean_iff.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const.mul Real.contDiff_sin
    · exact contDiff_const.mul Real.contDiff_cos
  have hd : ∀ t : ℝ, HasDerivAt ex1Ref
      (WithLp.toLp 2 ![2 * Real.cos t, -(2 * Real.sin t)]) t := fun t ↦ by
    rw [ex1_hasDerivAt_euclidean_iff]; intro i; fin_cases i
    · exact (Real.hasDerivAt_sin t).const_mul 2
    · change HasDerivAt (fun τ ↦ 2 * Real.cos τ) (-(2 * Real.sin t)) t
      exact ((Real.hasDerivAt_cos t).const_mul 2).congr_deriv (by ring)
  refine ⟨hcd, ⟨2, fun t _ ↦ ?_⟩, ⟨2, fun t _ ↦ ?_⟩⟩
  · have hsq : ‖ex1Ref t‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ex1Ref_apply_zero, ex1Ref_apply_one]
      linear_combination 4 * Real.sin_sq_add_cos_sq t
    nlinarith [norm_nonneg (ex1Ref t)]
  · rw [(hd t).deriv]
    have hsq : ‖(WithLp.toLp 2 ![2 * Real.cos t, -(2 * Real.sin t)] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination 4 * Real.sin_sq_add_cos_sq t
    nlinarith [norm_nonneg (WithLp.toLp 2 ![2 * Real.cos t, -(2 * Real.sin t)] :
      EuclideanSpace ℝ (Fin 2))]

/-- Dynamic surface filter instantiation with $\varepsilon = \frac{1}{1000}$. -/
theorem ex1_isDynamicSurfaceFilter (ud0 : EuclideanSpace ℝ (Fin 2))
    {ud : ℝ → EuclideanSpace ℝ (Fin 2)} (hud : ContinuousOn ud (Set.Ici 0)) :
    IsDynamicSurfaceFilter (1 / 1000) ud (dynamicSurfaceFiltered (1 / 1000) ud0 ud) :=
  isDynamicSurfaceFilter_dynamicSurfaceFiltered (by norm_num) ud0 hud

/-- Vanishing of the disturbance matrix `ex1DistMat` at the origin $x = 0$. -/
@[simp, grind =] theorem ex1DistMat_zero : ex1DistMat 0 = 0 := by ext i j; simp [ex1DistMat_apply]

/-- At the origin $x = 0$, `ex1Barrier1` fails to possess any vector disturbance relative degree. -/
theorem not_hasVectorDRDAt_ex1Barrier1_zero (ν : Fin 1 → ℕ) :
    ¬ HasVectorDRDAt ex1Drift ex1DistMat ex1Barrier1 ν 0 := by
  intro hDRD; have hne := (hasVectorDRDAt_iff _ _ _ _ _ |>.mp hDRD).2.2 0
  have hcol0 : matCol (ex1DistMat 0) 0 = 0 := by ext i; simp [matCol_apply]
  rw [Dynamics.lieDeriv_def, hcol0, ContinuousLinearMap.map_zero] at hne; exact hne rfl

/-- Uniform lower relative degree $\iota = 1$ for `ex1Barrier1` globally on $\mathbb{R}^2$. -/
theorem hasUniformLowerRelDeg_ex1Barrier1 :
    HasUniformLowerRelDeg ex1Drift ex1InputMat ex1DistMat ex1Barrier1 1 :=
  hasUniformLowerRelDeg_one ex1Drift ex1InputMat ex1DistMat ex1Barrier1

/-- Uniform lower relative degree $\iota = 1$ for `ex1Barrier2` globally on $\mathbb{R}^2$. -/
theorem hasUniformLowerRelDeg_ex1Barrier2 :
    HasUniformLowerRelDeg ex1Drift ex1InputMat ex1DistMat ex1Barrier2 1 :=
  hasUniformLowerRelDeg_one ex1Drift ex1InputMat ex1DistMat ex1Barrier2

private lemma fderiv_ex1Barrier1 (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ex1Barrier1 x v = v.ofLp 0 := by
  have hd : HasFDerivAt ex1Barrier1 (ex1ProjCLM 0) x := (ex1ProjCLM 0).hasFDerivAt.add_const 1
  rw [hd.fderiv]; rfl

private lemma gradient_ex1Barrier1 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ex1Barrier1 x = EuclideanSpace.single 0 1 := by
  ext j; rw [gradient_ofLp_eq_fderiv, fderiv_ex1Barrier1]; fin_cases j <;> simp

private lemma fderiv_ex1Barrier2 (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ex1Barrier2 x v = -v.ofLp 1 := by
  have heq : ex1Barrier2 = fun y ↦ 1 + (-(ex1ProjCLM 1 y)) :=
    funext fun y ↦ sub_eq_add_neg 1 (y.ofLp 1)
  have hd : HasFDerivAt ex1Barrier2 (-ex1ProjCLM 1) x := by
    rw [heq]; exact ((ex1ProjCLM 1).hasFDerivAt (x := x)).neg.const_add 1
  rw [hd.fderiv]; rfl

private lemma gradient_ex1Barrier2 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ex1Barrier2 x = -EuclideanSpace.single 1 1 := by
  ext j; rw [gradient_ofLp_eq_fderiv, fderiv_ex1Barrier2]; fin_cases j <;> simp

/-- Global vector input relative degree $\sigma = [1, 2]$ ($\min \sigma = 1$) of `ex1Barrier1`. -/
theorem hasVectorIRDAt_ex1Barrier1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasVectorIRDAt ex1Drift ex1InputMat ex1Barrier1 ![1, 2] x ∧
      minVecRelDeg (![1, 2] : Fin 2 → ℕ) = 1 := by
  have hmin : minVecRelDeg (![1, 2] : Fin 2 → ℕ) = 1 :=
    le_antisymm (minVecRelDeg_le (![1, 2] : Fin 2 → ℕ) 0)
      (le_minVecRelDeg_iff.mpr fun j ↦ by fin_cases j <;> norm_num)
  have hiter1 : Dynamics.iteratedLieDeriv ex1Drift 1 ex1Barrier1 = fun y ↦ y.ofLp 1 := by
    funext y; rw [Dynamics.iteratedLieDeriv_one, Dynamics.lieDeriv_def, fderiv_ex1Barrier1,
      ex1Drift_apply_zero]
  refine ⟨?_, hmin⟩; rw [hasVectorIRDAt_iff]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j k hk ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j
    · simp at hk
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hk
      obtain rfl : k = 0 := by omega
      exact Filter.Eventually.of_forall fun y ↦ by
        rw [Dynamics.iteratedLieDeriv_zero, Dynamics.lieDeriv_def, fderiv_ex1Barrier1,
          matCol_apply, ex1InputMat_apply]; simp
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Nat.sub_self,
        Dynamics.iteratedLieDeriv_zero, Dynamics.lieDeriv_def, fderiv_ex1Barrier1, matCol_apply,
        ex1InputMat_apply, ↓reduceIte]; exact one_ne_zero
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hiter1,
        ex1_lieDeriv_ofLp, matCol_apply, ex1InputMat_apply, ↓reduceIte]; positivity

/-- Vector input relative degree $\sigma = [2, 1]$ ($\min \sigma = 1$) of `ex1Barrier2` for
$x_2 \ne 0$. -/
theorem hasVectorIRDAt_ex1Barrier2 {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x.ofLp 1 ≠ 0) :
    HasVectorIRDAt ex1Drift ex1InputMat ex1Barrier2 ![2, 1] x ∧
      minVecRelDeg (![2, 1] : Fin 2 → ℕ) = 1 := by
  have hmin : minVecRelDeg (![2, 1] : Fin 2 → ℕ) = 1 :=
    le_antisymm (minVecRelDeg_le (![2, 1] : Fin 2 → ℕ) 1)
      (le_minVecRelDeg_iff.mpr fun j ↦ by fin_cases j <;> norm_num)
  have hiter1 : Dynamics.iteratedLieDeriv ex1Drift 1 ex1Barrier2 =
      fun y ↦ -(y.ofLp 0 * y.ofLp 1) := by
    funext y; rw [Dynamics.iteratedLieDeriv_one, Dynamics.lieDeriv_def, fderiv_ex1Barrier2,
      ex1Drift_apply_one]
  refine ⟨?_, hmin⟩; rw [hasVectorIRDAt_iff]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j k hk ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at hk
      obtain rfl : k = 0 := by omega
      exact Filter.Eventually.of_forall fun y ↦ by
        rw [Dynamics.iteratedLieDeriv_zero, Dynamics.lieDeriv_def, fderiv_ex1Barrier2,
          matCol_apply, ex1InputMat_apply]; simp
    · simp at hk
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hiter1]
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y.ofLp 0 * y.ofLp 1))
          (-((x.ofLp 0 • ex1ProjCLM 1 + x.ofLp 1 • ex1ProjCLM 0))) x :=
        ((ex1ProjCLM 0).hasFDerivAt (x := x) |>.mul
          ((ex1ProjCLM 1).hasFDerivAt (x := x))).neg.congr_fderiv (by ext v; simp)
      rw [Dynamics.lieDeriv_def, hfd.fderiv]; simp [matCol_apply, ex1InputMat_apply, hx1]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.sub_self,
        Dynamics.iteratedLieDeriv_zero, Dynamics.lieDeriv_def, fderiv_ex1Barrier2, matCol_apply,
        ex1InputMat_apply, ↓reduceIte]
      linarith [show 0 < 1 + Real.sin (x.ofLp 0) ^ 2 by positivity]

/-- Vector disturbance relative degree $\nu = [1]$ of `ex1Barrier1` for $x_1 \ne 0$. -/
theorem hasVectorDRDAt_ex1Barrier1 {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x.ofLp 0 ≠ 0) :
    HasVectorDRDAt ex1Drift ex1DistMat ex1Barrier1 ![1] x ∧
      minVecRelDeg (![1] : Fin 1 → ℕ) = 1 := by
  refine ⟨?_, le_antisymm (minVecRelDeg_le (![1] : Fin 1 → ℕ) 0)
    (le_minVecRelDeg_iff.mpr fun i ↦ by fin_cases i; norm_num)⟩
  rw [hasVectorDRDAt_iff]
  refine ⟨fun i ↦ by fin_cases i; norm_num, fun i k hk ↦ by fin_cases i; simp at hk, fun i ↦ ?_⟩
  fin_cases i; simp [Dynamics.lieDeriv_def, fderiv_ex1Barrier1, matCol_apply, hx0]

/-- Vector disturbance relative degree $\nu = [1]$ of `ex1Barrier2` for $x_2 \ne 0$. -/
theorem hasVectorDRDAt_ex1Barrier2 {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x.ofLp 1 ≠ 0) :
    HasVectorDRDAt ex1Drift ex1DistMat ex1Barrier2 ![1] x ∧
      minVecRelDeg (![1] : Fin 1 → ℕ) = 1 := by
  refine ⟨?_, le_antisymm (minVecRelDeg_le (![1] : Fin 1 → ℕ) 0)
    (le_minVecRelDeg_iff.mpr fun i ↦ by fin_cases i; norm_num)⟩
  rw [hasVectorDRDAt_iff]
  refine ⟨fun i ↦ by fin_cases i; norm_num, fun i k hk ↦ by fin_cases i; simp at hk, fun i ↦ ?_⟩
  fin_cases i; simp [Dynamics.lieDeriv_def, fderiv_ex1Barrier2, matCol_apply, hx1]

/-- Exact parameter verification for Example 1 ($\kappa = 88$, $\zeta = 100$) for any $\eta > 0$. -/
theorem ex1_validIIDOBParams {η : ℝ} (hη : 0 < η) :
    iidobKappa 100 (1 / 2) 10 2 = 88 ∧ ValidIIDOBParams (1 / 2) η 10 10 10 100 2 ∧
      1 < iidobKappa 100 (1 / 2) 10 2 ∧ iidobZeta 50 1 (iidobKappa 100 (1 / 2) 10 2) = 100 ∧
      1 / (4 * iidobKappa 100 (1 / 2) 10 2) < (1 : ℝ) ∧
      (50 : ℝ) < 2 * iidobKappa 100 (1 / 2) 10 2 ∧
      (50 : ℝ) < iidobZeta 50 1 (iidobKappa 100 (1 / 2) 10 2) := by
  have hκ : iidobKappa 100 (1 / 2) 10 2 = 88 := by rw [iidobKappa_def]; norm_num
  have hζ : iidobZeta 50 1 88 = 100 := by rw [iidobZeta_def]; norm_num
  refine ⟨hκ, ?_, by linarith, by rw [hκ, hζ], by rw [hκ]; norm_num, by linarith,
    by rw [hκ, hζ]; norm_num⟩
  rw [validIIDOBParams_iff, hκ]; refine ⟨by norm_num, hη, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Instantiation of `iidob_canonical_globallyUUB` on Example 1 with repaired bound `(10, 26)`
for any $\eta > 0$. -/
theorem ex1_iidob_globallyUUB {η : ℝ} (hη : 0 < η) :
    let ψ := iidobPsi ex1Drift ex1InputMat ex1DistMat η 100
    let δ := canonicalHadamardDelta ψ; let κ := iidobKappa 100 (1 / 2) 10 2
    let obsOmega := iidobOmega η 10 26 1; let χ := iidobChi κ 10 10 10
    let Sub := IIDOBTrajectorySubtype ex1Drift ex1InputMat ex1DistMat ex1Disturbance δ
      (1 / 2) η 10 10 10 100
    let zOf (q : Sub) (t : ℝ) :=
      scaledEstError (q.1.2.2.2.2.1 t) (iidobBeta ψ (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
        (totalDisturbance ex1DistMat ex1Disturbance (q.1.1 t) t) (q.1.2.2.2.2.2 t)
    let edOf (q : Sub) (t : ℝ) := disturbanceEstError
      (iidobEstDisturbance ψ (q.1.2.2.2.2.1 t) (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
      (totalDisturbance ex1DistMat ex1Disturbance (q.1.1 t) t)
    let initNorm (q : Sub) : ℝ :=
      Real.sqrt (‖zOf q 0‖ ^ 2 + ‖stateEstError (q.1.1 0) (q.1.2.1 0)‖ ^ 2 +
        q.1.2.2.2.2.2 0 ^ 2)
    IsGloballyUUB (fun q ↦ ‖zOf q 0‖) zOf ∧ IsGloballyUUB initNorm edOf ∧
      ∀ q : Sub,
        IsUltimatelyBounded (edOf q) (Real.sqrt ((obsOmega / κ) * ((2 * obsOmega + 10) / χ))) :=
  iidob_canonical_globallyUUB (ex1_validIIDOBParams hη).2.1 (contDiff_ex1Drift.of_le le_top)
    (contDiff_ex1InputMat.of_le le_top) (contDiff_ex1DistMat.of_le le_top)
    satisfiesDisturbanceBound_ex1Disturbance

/-- Instantiation of `iidob_tracking_canonical_globallyUUB` on Example 1 with `ex1Ref` for any
$\eta > 0$. -/
theorem ex1_tracking_globallyUUB {η : ℝ} (hη : 0 < η) :
    let ψ := iidobPsi ex1Drift ex1InputMat ex1DistMat η 100; let δ := canonicalHadamardDelta ψ
    let gRightInv := fun x ↦ (ex1InputMat x).pinv
    let ϑ := trackingRate 50 (iidobKappa 100 (1 / 2) 10 2) 50
    let obsOmega := iidobOmega η 10 26 1
    let Sub := IIDOBTrackingTrajectorySubtype ex1Drift ex1InputMat gRightInv ex1DistMat
      ex1Disturbance δ ex1Ref (1 / 2) η 10 10 10 100 50 50
    let exOf (q : Sub) (t : ℝ) := trackingStateError (q.1.1 t) (ex1Ref t)
    let zOf (q : Sub) (t : ℝ) := scaledEstError (q.1.2.2.2.2.1 t)
      (iidobBeta ψ (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
      (totalDisturbance ex1DistMat ex1Disturbance (q.1.1 t) t) (q.1.2.2.2.2.2 t)
    let euOf (q : Sub) (t : ℝ) := trackingInputError (q.1.2.2.1 t)
      (trackingDesiredInput gRightInv ex1Drift ex1Ref 50 t (q.1.1 t) (q.1.2.2.2.2.2 t)
        (iidobEstDisturbance ψ (q.1.2.2.2.2.1 t) (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t)))
    let initNorm (q : Sub) : ℝ := Real.sqrt (‖exOf q 0‖ ^ 2 + ‖zOf q 0‖ ^ 2 + ‖euOf q 0‖ ^ 2)
    IsGloballyUUB initNorm exOf ∧
      (∀ q : Sub, IsUltimatelyBounded (exOf q) (Real.sqrt (2 * obsOmega / ϑ))) ∧
      (∀ q : Sub, (∃ Bx : ℝ, ∀ t ≥ 0, ‖q.1.1 t‖ ≤ Bx) ∧
        (∃ Bu : ℝ, ∀ t ≥ 0, ‖q.1.2.2.1 t‖ ≤ Bu)) :=
  iidob_tracking_canonical_globallyUUB (ex1_validIIDOBParams hη).2.1 (ex1_validIIDOBParams hη).2.2.1
    (by norm_num) (by norm_num) (contDiff_ex1Drift.of_le le_top)
    (contDiff_ex1InputMat.of_le le_top) (contDiff_ex1DistMat.of_le le_top)
    ex1InputMat_right_invertible satisfiesDisturbanceBound_ex1Disturbance isBoundedReference_ex1Ref

/-- Universal CBF-QP feasibility (`hfeas`) for `ex1Barrier1` at every state $x \in \mathbb{R}^2$. -/
theorem ex1_cbfqp_feasible_barrier1
    (δ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam : ℕ → ℝ) (c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega : ℝ)
    (xt xHatT ut : EuclideanSpace ℝ (Fin 2)) (rt : ℝ) (dHatT dHatFT : EuclideanSpace ℝ (Fin 2)) :
    (0 : EReal) ≤ ⨆ vCand : EuclideanSpace ℝ (Fin 2),
      ((iidobCBFPsi0 ex1Drift ex1InputMat ex1DistMat ex1Barrier1 δ lam 1
          c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega xt xHatT ut rt dHatT dHatFT +
        ⟪iidobCBFPsi1 ex1Drift ex1InputMat ex1Barrier1 lam 1 ρTilde ζ obsOmega
          xt ut rt dHatFT, vCand⟫ : ℝ) : EReal) := by
  rw [ereal_iSup_affine_nonneg_iff, exists_affine_nonneg_iff_ne_zero_or_nonneg]
  refine Or.inl fun hzero ↦ ?_
  have h0 := congrArg (fun v ↦ v.ofLp 0) hzero
  rw [iidobCBFPsi1_eq, Nat.sub_self, ecbfHierarchy_zero, gradient_ex1Barrier1, matMulVec_apply]
    at h0
  simp [Matrix.mulVec, dotProduct, ex1InputMat_apply] at h0

/-- Universal CBF-QP feasibility (`hfeas`) for `ex1Barrier2` at every state $x \in \mathbb{R}^2$. -/
theorem ex1_cbfqp_feasible_barrier2
    (δ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam : ℕ → ℝ) (c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega : ℝ)
    (xt xHatT ut : EuclideanSpace ℝ (Fin 2)) (rt : ℝ) (dHatT dHatFT : EuclideanSpace ℝ (Fin 2)) :
    (0 : EReal) ≤ ⨆ vCand : EuclideanSpace ℝ (Fin 2),
      ((iidobCBFPsi0 ex1Drift ex1InputMat ex1DistMat ex1Barrier2 δ lam 1
          c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega xt xHatT ut rt dHatT dHatFT +
        ⟪iidobCBFPsi1 ex1Drift ex1InputMat ex1Barrier2 lam 1 ρTilde ζ obsOmega
          xt ut rt dHatFT, vCand⟫ : ℝ) : EReal) := by
  rw [ereal_iSup_affine_nonneg_iff, exists_affine_nonneg_iff_ne_zero_or_nonneg]
  refine Or.inl fun hzero ↦ ?_
  have h1 := congrArg (fun v ↦ v.ofLp 1) hzero
  rw [iidobCBFPsi1_eq, Nat.sub_self, ecbfHierarchy_zero, gradient_ex1Barrier2, matMulVec_apply]
    at h1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
    ex1InputMat_apply, PiLp.neg_apply, PiLp.zero_apply] at h1
  have he10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by simp
  have he11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by simp
  simp only [he10, he11, Fin.isValue, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  linarith [show 0 < 1 + Real.sin (xt.ofLp 0) ^ 2 by positivity]

/-- Joint satisfiability of initial observer, control, and filter conditions at `ex1InitState`
simultaneously for both `ex1Barrier1` and `ex1Barrier2` for any $\eta > 0$. -/
theorem ex1_exists_joint_initial_states {η : ℝ} (hη : 0 < η) :
    let ψ := iidobPsi ex1Drift ex1InputMat ex1DistMat η 100
    let κ := iidobKappa 100 (1 / 2) 10 2; let obsOmega := iidobOmega η 10 26 1
    let ζ := iidobZeta 50 1 κ; let lam : ℕ → ℝ := fun _ ↦ 50
    ∃ (xHat0 u0 ξ0 : EuclideanSpace ℝ (Fin 2)) (r0 : ℝ) (dHatF0 : EuclideanSpace ℝ (Fin 2)),
      1 < r0 ∧ dHatF0 = iidobEstDisturbance ψ ξ0 ex1InitState xHat0 u0 ∧
      (let ef0 := filteringError dHatF0 (iidobEstDisturbance ψ ξ0 ex1InitState xHat0 u0)
       let z0 := scaledEstError ξ0 (iidobBeta ψ ex1InitState xHat0 u0)
         (totalDisturbance ex1DistMat ex1Disturbance ex1InitState 0) r0
       0 < ecbfHierarchy ex1Drift ex1Barrier1 lam 0 ex1InitState - 1 * filterLyapunov ef0 z0 ∧
       0 < ecbfHierarchy ex1Drift ex1Barrier2 lam 0 ex1InitState - 1 * filterLyapunov ef0 z0 ∧
       0 < iidobAugmentedBarrier ex1Drift ex1InputMat ex1Barrier1 lam 1 1 ζ obsOmega
             ex1InitState u0 r0 dHatF0 - (1 / 2) * ‖z0‖ ^ 2 ∧
       0 < iidobAugmentedBarrier ex1Drift ex1InputMat ex1Barrier2 lam 1 1 ζ obsOmega
             ex1InitState u0 r0 dHatF0 - (1 / 2) * ‖z0‖ ^ 2) := by
  intro ψ κ obsOmega ζ lam
  let d0 := totalDisturbance ex1DistMat ex1Disturbance ex1InitState 0
  let M : ℝ := obsOmega + |d0.ofLp 0| + |d0.ofLp 1| + 10
  let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![M, -M]
  let ξ0 : EuclideanSpace ℝ (Fin 2) := d0 - iidobBeta ψ ex1InitState ex1InitState u0
  have hdHat : iidobEstDisturbance ψ ξ0 ex1InitState ex1InitState u0 = d0 := by
    rw [iidobEstDisturbance_def]; dsimp only [ξ0]; abel
  have hz0 : scaledEstError ξ0 (iidobBeta ψ ex1InitState ex1InitState u0) d0 2 = 0 := by
    rw [scaledEstError_def]; dsimp only [ξ0]
    rw [show d0 - iidobBeta ψ ex1InitState ex1InitState u0 +
      iidobBeta ψ ex1InitState ex1InitState u0 - d0 = 0 by abel, smul_zero]
  have hef0 : filteringError d0 (iidobEstDisturbance ψ ξ0 ex1InitState ex1InitState u0) = 0 := by
    rw [filteringError_def, hdHat, sub_self]
  have hVf0 : filterLyapunov (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
    rw [filterLyapunov_def]; simp
  have hζ_val : ζ = 100 := (ex1_validIIDOBParams hη).2.2.2.1
  have hω_nn : 0 ≤ obsOmega := iidobOmega_nonneg hη.le 10 26 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨ex1InitState, u0, ξ0, 2, d0, by norm_num, hdHat.symm, ?_⟩
  rw [hef0, hz0]; dsimp only; rw [hVf0, norm_zero, ecbfHierarchy_zero, ecbfHierarchy_zero]
  refine ⟨by rw [ex1Barrier1_def]; norm_num, by rw [ex1Barrier2_def]; norm_num, ?_, ?_⟩
  · rw [iidobAugmentedBarrier_def, Nat.sub_self, ecbfHierarchy_zero]; dsimp only
    rw [gradient_ex1Barrier1, hζ_val, ex1Barrier1_def, ex1InitState_apply_zero]
    have hnorm1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    have hin : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        ex1Drift ex1InitState + matMulVec (ex1InputMat ex1InitState) u0 + d0⟫ =
        -1 / 2 + M + d0.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [matMulVec_apply, Matrix.mulVec, dotProduct, ex1InputMat_apply, u0]
    rw [hin, hnorm1]; dsimp only [M, lam]
    linarith [neg_abs_le (d0.ofLp 0), abs_nonneg (d0.ofLp 1)]
  · rw [iidobAugmentedBarrier_def, Nat.sub_self, ecbfHierarchy_zero]; dsimp only
    rw [gradient_ex1Barrier2, hζ_val, ex1Barrier2_def, ex1InitState_apply_one]
    have hnorm1 : ‖-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    have hin : ⟪-EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
        ex1Drift ex1InitState + matMulVec (ex1InputMat ex1InitState) u0 + d0⟫ =
        -(1 / 4 - (1 + Real.sin (-1 / 2) ^ 2) * M + d0.ofLp 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.neg_apply, PiLp.add_apply, matMulVec_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, ex1InputMat_apply, u0, ex1InitState_apply_zero, ex1InitState_apply_one,
        ex1Drift_apply_zero, ex1Drift_apply_one, RCLike.inner_apply, conj_trivial]
      have he10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by simp
      have he11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by simp
      simp only [he10, he11, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring
    rw [hin, hnorm1]
    have hsin_mul : M ≤ (1 + Real.sin (-1 / 2) ^ 2) * M :=
      le_mul_of_one_le_left hM_pos.le (by linarith [sq_nonneg (Real.sin (-1 / 2))])
    dsimp only [M, lam] at hsin_mul ⊢
    linarith [le_abs_self (d0.ofLp 1), abs_nonneg (d0.ofLp 0)]

end PlanarNonlinearExample

end Papers.arxiv_2309_06718
