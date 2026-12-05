module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Yuxiao Chen, Heng Yang,
   Marco Pavone, "Verification and Synthesis of Robust Control Barrier Functions: Multilevel
   Polynomial Optimization and Semidefinite Relaxation", arXiv:2303.10081,
   https://arxiv.org/abs/2303.10081. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.LasserreHierarchy
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2303_10081.Formulation

import PaperLib.Optimization.NonlinearProgramming.MFCQ
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Reduction to Single-Level POP and Dual Multiplier Bounds

Formalization of the reduction of hierarchical robust control barrier function (CBF) verification
to a single-level polynomial optimization problem (`arXiv:2303.10081`, Section 2.3) and explicit
bounds on optimal Karush–Kuhn–Tucker (KKT) dual multipliers (Proposition 1 and Appendix A):

1. **Lie derivatives**: `lieDerivDrift` ($L_f b$), `lieDerivControl` ($L_g b$),
   `lieDerivDisturb` ($L_J b$), polynomial counterparts `polyLieDerivDrift`,
   `polyLieDerivControl`, `polyLieDerivDisturb`, and `barrierRate_eq_lieDeriv`.
2. **Closed-form worst-case disturbance**: `worstCaseDisturb` ($\epsilon^\star$) and
   `disturbanceInnerInf_eq_neg_mul_norm` ($\inf_{\|\epsilon\| \le M_\epsilon} \langle w, \epsilon
   \rangle = -M_\epsilon \|w\|$).
3. **KKT reformulation of inner control maximization**: `ControlKKTSet` ($\mathbb{K}$),
   sufficiency `controlInnerSup_eq_of_mem_controlKKTSet`, and necessity
   `exists_mem_controlKKTSet_of_isMaxOn` under Slater's condition and MFCQ.
4. **Lifted single-level POP**: `LiftedVerificationState`, `liftedObj`,
   `isLiftedVerificationFeasible`, `verificationValue_eq_liftedVerificationInf`, and
   `toSemialgebraicPOP` (`Optimization.SumOfSquares.SemialgebraicPOP`).
5. **Bounded KKT dual multipliers**: eigenvalue and coordinate bounds for polytope
   (`polytope_dual_norm_sq_le`, `exists_polytope_dual_uniform_bound`), box
   (`box_dual_coord_sq_le`, `exists_box_dual_uniform_bound`), and ellipsoid
   (`ellipsoid_dual_sq_le`, `exists_ellipsoid_dual_uniform_bound`) control sets.

## Main declarations

* `lieDerivDrift`, `lieDerivControl`, `lieDerivDisturb`, `barrierRate_eq_lieDeriv`,
  `polyLieDerivDrift`, `polyLieDerivControl`, `polyLieDerivDisturb`,
  `eval_polyLieDerivDrift`, `eval_polyLieDerivControl`, `eval_polyLieDerivDisturb`.
* `worstCaseDisturb`, `disturbanceInnerInf_eq_neg_mul_norm`, `infDisturb_barrierRate_eq`.
* `ControlKKTSet`, `controlInnerSup_eq_of_mem_controlKKTSet`,
  `exists_mem_controlKKTSet_of_isMaxOn`, `maxMinBarrierRate_eq_of_mem_controlKKTSet`.
* `LiftedVerificationState`, `liftedObj`, `isLiftedVerificationFeasible`,
  `verificationValue_eq_liftedVerificationInf`, `toSemialgebraicPOP`,
  `toSemialgebraicPOP_popInf_eq`.
* `minEigenvalue`, `IsPolytopeConstraint`, `polytope_dual_norm_sq_le`,
  `exists_polytope_dual_uniform_bound`, `IsBoxConstraint`, `box_dual_coord_sq_le`,
  `exists_box_dual_uniform_bound`, `IsEllipsoidConstraint`, `ellipsoid_dual_sq_le`,
  `exists_ellipsoid_dual_uniform_bound`.

## Source correspondence

* `sections/formulation.tex`:
  `\label{eq:dotbexpand}` (`lieDerivDrift`, `lieDerivControl`, `lieDerivDisturb`,
  `barrierRate_eq_lieDeriv`, `polyLieDerivDrift`, `polyLieDerivControl`, `polyLieDerivDisturb`);
  `\label{eq:developVstepone}`, `\label{eq:developVsteptwo}` (`infDisturb_barrierRate_eq`,
  `maxMinBarrierRate_eq_of_mem_controlKKTSet`); `\label{eq:Vepsstar}` (`worstCaseDisturb`,
  `disturbanceInnerInf_eq_neg_mul_norm`); `\label{eq:kktconds}`, `\label{eq:Vustar}`
  (`ControlKKTSet`, `controlInnerSup_eq_of_mem_controlKKTSet`,
  `exists_mem_controlKKTSet_of_isMaxOn`); `\label{eq:verifypop}`, `\label{eq:standardpop}`
  (`LiftedVerificationState`, `liftedObj`,
  `isLiftedVerificationFeasible`, `verificationValue_eq_liftedVerificationInf`,
  `toSemialgebraicPOP`, `toSemialgebraicPOP_popInf_eq`).
* `sections/relaxation.tex` and
  `sections/appendix.tex`:
  Item (i) (`IsPolytopeConstraint`, `polytope_dual_norm_sq_le`,
  `exists_polytope_dual_uniform_bound`), Item (ii) (`IsBoxConstraint`, `box_dual_coord_sq_le`,
  `exists_box_dual_uniform_bound`), Item (iii) (`IsEllipsoidConstraint`, `ellipsoid_dual_sq_le`,
  `exists_ellipsoid_dual_uniform_bound`).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2303_10081

/-! ## 1. Lie Derivatives Along Control-Affine Uncertain Dynamics -/

section LieDerivatives

/-- Drift Lie derivative $L_f b(x) = \frac{\partial b}{\partial x}(x) f(x)$. -/
@[expose] noncomputable def lieDerivDrift {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ b x (sys.drift x)

/-- Definitional unfolding of `lieDerivDrift`. -/
theorem lieDerivDrift_def {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    lieDerivDrift sys b = fun x ↦ fderiv ℝ b x (sys.drift x) := rfl

/-- Pointwise evaluation of `lieDerivDrift`. -/
@[simp, grind =]
theorem lieDerivDrift_apply {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivDrift sys b x = fderiv ℝ b x (sys.drift x) := rfl

/-- Control Lie derivative vector $L_g b(x) \in \mathbb{R}^m$ with components
$(L_g b(x))_j = \frac{\partial b}{\partial x}(x) g_{\cdot, j}(x)$. -/
@[expose] noncomputable def lieDerivControl {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ fderiv ℝ b x (WithLp.toLp 2 fun i : Fin n ↦ sys.controlMat x i j)

/-- Definitional unfolding of `lieDerivControl`. -/
theorem lieDerivControl_def {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    lieDerivControl sys b = fun x ↦ WithLp.toLp 2 fun j : Fin m ↦
      fderiv ℝ b x (WithLp.toLp 2 fun i : Fin n ↦ sys.controlMat x i j) := rfl

/-- Pointwise evaluation of `lieDerivControl`. -/
@[simp, grind =]
theorem lieDerivControl_apply {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivControl sys b x = WithLp.toLp 2 fun j : Fin m ↦
      fderiv ℝ b x (WithLp.toLp 2 fun i : Fin n ↦ sys.controlMat x i j) := rfl

/-- Disturbance Lie derivative vector $L_J b(x) \in \mathbb{R}^d$ with components
$(L_J b(x))_j = \frac{\partial b}{\partial x}(x) J_{\cdot, j}(x)$. -/
@[expose] noncomputable def lieDerivDisturb {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ fderiv ℝ b x (WithLp.toLp 2 fun i : Fin n ↦ sys.disturbMat x i j)

/-- Definitional unfolding of `lieDerivDisturb`. -/
theorem lieDerivDisturb_def {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    lieDerivDisturb sys b = fun x ↦ WithLp.toLp 2 fun j : Fin d ↦
      fderiv ℝ b x (WithLp.toLp 2 fun i : Fin n ↦ sys.disturbMat x i j) := rfl

/-- Pointwise evaluation of `lieDerivDisturb`. -/
@[simp, grind =]
theorem lieDerivDisturb_apply {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivDisturb sys b x = WithLp.toLp 2 fun j : Fin d ↦
      fderiv ℝ b x (WithLp.toLp 2 fun i : Fin n ↦ sys.disturbMat x i j) := rfl

private lemma fderiv_toLp_mulVec_eq_inner {n k : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    L (WithLp.toLp 2 (Matrix.mulVec M (WithLp.ofLp v))) =
      inner ℝ (WithLp.toLp 2 fun j : Fin k ↦ L (WithLp.toLp 2 fun i : Fin n ↦ M i j)) v := by
  have hvec : WithLp.toLp 2 (Matrix.mulVec M (WithLp.ofLp v)) =
      ∑ j : Fin k, (WithLp.ofLp v j) • WithLp.toLp 2 (fun i : Fin n ↦ M i j) := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hvec, map_sum, PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Affine Lie derivative expansion of $\dot{b}(x)$:
$\dot{b}(x) = L_f b(x) + \langle L_g b(x), u \rangle + \langle L_J b(x), \epsilon \rangle$. -/
theorem barrierRate_eq_lieDeriv {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (ε : EuclideanSpace ℝ (Fin d)) :
    barrierRate sys b x u ε = lieDerivDrift sys b x +
      inner ℝ (lieDerivControl sys b x) u + inner ℝ (lieDerivDisturb sys b x) ε := by
  simp only [barrierRate_apply, ControlAffineUncertainSystem.rhs_apply, map_add,
    lieDerivDrift_apply, lieDerivControl_apply, lieDerivDisturb_apply,
    fderiv_toLp_mulVec_eq_inner]

/-- Continuity of `lieDerivControl` when `b` is $C^1$ and `sys.controlMat` is continuous. -/
theorem continuous_lieDerivControl {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ContDiff ℝ 1 b) (hg : Continuous sys.controlMat) :
    Continuous (lieDerivControl sys b) := by
  have hfderiv : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
  have hcol : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (fun i : Fin n ↦ sys.controlMat x i j)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ ((continuous_apply j).comp ((continuous_apply i).comp hg)))
  exact hfderiv.clm_apply hcol

/-- Polynomial drift Lie derivative $\sum_{i=1}^n \frac{\partial b}{\partial x_i} f_i$. -/
@[expose] noncomputable def polyLieDerivDrift {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.pderiv i bPoly * fPoly i

/-- Definitional unfolding of `polyLieDerivDrift`. -/
theorem polyLieDerivDrift_def {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) :
    polyLieDerivDrift fPoly bPoly = ∑ i : Fin n, MvPolynomial.pderiv i bPoly * fPoly i := rfl

/-- Componentwise formula for `polyLieDerivDrift`. -/
@[simp, grind =]
theorem polyLieDerivDrift_apply {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) :
    polyLieDerivDrift fPoly bPoly = ∑ i : Fin n, MvPolynomial.pderiv i bPoly * fPoly i := rfl

/-- Polynomial control Lie derivative component
$(L_g b)_j = \sum_{i=1}^n \frac{\partial b}{\partial x_i} g_{i, j}$. -/
@[expose] noncomputable def polyLieDerivControl {n m : ℕ}
    (gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) (j : Fin m) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.pderiv i bPoly * gPoly i j

/-- Definitional unfolding of `polyLieDerivControl`. -/
theorem polyLieDerivControl_def {n m : ℕ} (gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) :
    polyLieDerivControl gPoly bPoly =
      fun j ↦ ∑ i : Fin n, MvPolynomial.pderiv i bPoly * gPoly i j := rfl

/-- Componentwise evaluation of `polyLieDerivControl`. -/
@[simp, grind =]
theorem polyLieDerivControl_apply {n m : ℕ} (gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) (j : Fin m) :
    polyLieDerivControl gPoly bPoly j = ∑ i : Fin n, MvPolynomial.pderiv i bPoly * gPoly i j := rfl

/-- Polynomial disturbance Lie derivative component
$(L_J b)_j = \sum_{i=1}^n \frac{\partial b}{\partial x_i} J_{i, j}$. -/
@[expose] noncomputable def polyLieDerivDisturb {n d : ℕ}
    (jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) (j : Fin d) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.pderiv i bPoly * jPoly i j

/-- Definitional unfolding of `polyLieDerivDisturb`. -/
theorem polyLieDerivDisturb_def {n d : ℕ} (jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) :
    polyLieDerivDisturb jPoly bPoly =
      fun j ↦ ∑ i : Fin n, MvPolynomial.pderiv i bPoly * jPoly i j := rfl

/-- Componentwise evaluation of `polyLieDerivDisturb`. -/
@[simp, grind =]
theorem polyLieDerivDisturb_apply {n d : ℕ} (jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) (j : Fin d) :
    polyLieDerivDisturb jPoly bPoly j = ∑ i : Fin n, MvPolynomial.pderiv i bPoly * jPoly i j := rfl

private lemma hasFDerivAt_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp y) p)
      (∑ i : Fin n, (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i p)) •
        (EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [hasFDerivAt_const]
  | add p q hp hq =>
    have hsum :
        (∑ i : Fin n, (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i (p + q))) •
          EuclideanSpace.proj (𝕜 := ℝ) i) =
        (∑ i : Fin n, (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i p)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) +
        (∑ i : Fin n, (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i q)) •
          EuclideanSpace.proj (𝕜 := ℝ) i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [map_add, add_smul]
    rw [hsum]; simpa only [map_add] using hp.fun_add hq
  | mul_X p k ih =>
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.X k))
        (EuclideanSpace.proj (𝕜 := ℝ) k) x := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have hmul := ih.fun_mul hproj
    have hderiv_eq :
        (∑ i : Fin n, (MvPolynomial.eval (WithLp.ofLp x)
            (MvPolynomial.pderiv i (p * MvPolynomial.X k))) • EuclideanSpace.proj (𝕜 := ℝ) i) =
        (MvPolynomial.eval (WithLp.ofLp x) p) • EuclideanSpace.proj (𝕜 := ℝ) k +
          (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.X k)) •
            (∑ i : Fin n, (MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i p)) •
              EuclideanSpace.proj (𝕜 := ℝ) i) := by
      classical
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        Pi.single_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      rw [add_comm]; congr 1
      · have hterm : ∀ i : Fin n,
            ((MvPolynomial.eval (WithLp.ofLp x) p) *
              (MvPolynomial.eval (WithLp.ofLp x) (if k = i then (1 : MvPolynomial (Fin n) ℝ)
                else 0))) • EuclideanSpace.proj (𝕜 := ℝ) i =
            if i = k then (MvPolynomial.eval (WithLp.ofLp x) p) •
              EuclideanSpace.proj (𝕜 := ℝ) k else 0 := fun i ↦
          if hik : i = k then by subst hik; simp else by simp [hik, Ne.symm hik]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp
      · exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
    rw [hderiv_eq]; simpa only [map_mul] using hmul

private lemma fderiv_mvPolynomial_eval_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp y) p) x v =
      ∑ i : Fin n, MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i p) *
        WithLp.ofLp v i := by
  rw [(hasFDerivAt_mvPolynomial_eval p x).fderiv]; simp [smul_eq_mul]

private lemma contDiff_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp y) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p k ih =>
    simpa only [map_mul] using ih.mul
      (by simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff : ContDiff ℝ ⊤ _)

/-- Evaluation of `polyLieDerivDrift` matches `lieDerivDrift`. -/
theorem eval_polyLieDerivDrift {n m d : ℕ} {sys : ControlAffineUncertainSystem n m d}
    {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i x, WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (fPoly i))
    (bPoly : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (WithLp.ofLp x) (polyLieDerivDrift fPoly bPoly) =
      lieDerivDrift sys (fun y ↦ MvPolynomial.eval (WithLp.ofLp y) bPoly) x := by
  simp only [polyLieDerivDrift_apply, map_sum, map_mul, lieDerivDrift_apply,
    fderiv_mvPolynomial_eval_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hf i x]

/-- Evaluation of `polyLieDerivControl` matches `lieDerivControl`. -/
theorem eval_polyLieDerivControl {n m d : ℕ} {sys : ControlAffineUncertainSystem n m d}
    {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    (hg : ∀ i j x, sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (gPoly i j))
    (bPoly : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    MvPolynomial.eval (WithLp.ofLp x) (polyLieDerivControl gPoly bPoly j) =
      WithLp.ofLp (lieDerivControl sys (fun y ↦ MvPolynomial.eval (WithLp.ofLp y) bPoly) x) j := by
  simp only [polyLieDerivControl_apply, map_sum, map_mul, lieDerivControl_apply,
    fderiv_mvPolynomial_eval_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hg i j x]

/-- Evaluation of `polyLieDerivDisturb` matches `lieDerivDisturb`. -/
theorem eval_polyLieDerivDisturb {n m d : ℕ} {sys : ControlAffineUncertainSystem n m d}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ}
    (hJ : ∀ i j x, sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (jPoly i j))
    (bPoly : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin d) :
    MvPolynomial.eval (WithLp.ofLp x) (polyLieDerivDisturb jPoly bPoly j) =
      WithLp.ofLp (lieDerivDisturb sys (fun y ↦ MvPolynomial.eval (WithLp.ofLp y) bPoly) x) j := by
  simp only [polyLieDerivDisturb_apply, map_sum, map_mul, lieDerivDisturb_apply,
    fderiv_mvPolynomial_eval_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hJ i j x]

end LieDerivatives

/-! ## 2. Closed-Form Worst-Case Disturbance $V_\epsilon^\star$ -/

section WorstCaseDisturbance

/-- Worst-case disturbance $\epsilon^\star = -(M_\epsilon / \|w\|) w$ ($0$ when $w = 0$). -/
@[expose] noncomputable def worstCaseDisturb {d : ℕ} (M_ε : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖w‖ = 0 then 0 else -(M_ε / ‖w‖) • w

/-- Definitional unfolding of `worstCaseDisturb`. -/
theorem worstCaseDisturb_def {d : ℕ} (M_ε : ℝ) :
    worstCaseDisturb (d := d) M_ε = fun w ↦ if ‖w‖ = 0 then 0 else -(M_ε / ‖w‖) • w := rfl

/-- Pointwise evaluation of `worstCaseDisturb`. -/
@[simp, grind =]
theorem worstCaseDisturb_apply {d : ℕ} (M_ε : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    worstCaseDisturb M_ε w = if ‖w‖ = 0 then 0 else -(M_ε / ‖w‖) • w := rfl

/-- `worstCaseDisturb M_ε w` belongs to `disturbanceBall d M_ε` whenever `0 ≤ M_ε`. -/
theorem worstCaseDisturb_mem_disturbanceBall {d : ℕ} {M_ε : ℝ} (hM : 0 ≤ M_ε)
    (w : EuclideanSpace ℝ (Fin d)) :
    worstCaseDisturb M_ε w ∈ disturbanceBall d M_ε := by
  rw [mem_disturbanceBall_iff, worstCaseDisturb_apply]
  split_ifs with hw; · simp [hM]
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hM (norm_nonneg w)),
      div_mul_cancel₀ _ hw]

/-- Inner product achieved at `worstCaseDisturb M_ε w`:
$\langle w, \epsilon^\star \rangle = -M_\epsilon \|w\|$. -/
theorem inner_worstCaseDisturb {d : ℕ} (M_ε : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ w (worstCaseDisturb M_ε w) = -M_ε * ‖w‖ := by
  rw [worstCaseDisturb_apply]
  split_ifs with hw; · simp [hw]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hw]

/-- Closed-form worst-case disturbance infimum:
$\inf_{\|\epsilon\| \le M_\epsilon} \langle w, \epsilon \rangle = -M_\epsilon \|w\|$. -/
theorem disturbanceInnerInf_eq_neg_mul_norm {d : ℕ} {M_ε : ℝ} (hM : 0 ≤ M_ε)
    (w : EuclideanSpace ℝ (Fin d)) :
    sInf ((fun ε ↦ inner ℝ w ε) '' disturbanceBall d M_ε) = -M_ε * ‖w‖ := by
  have hlow : ∀ y ∈ (fun ε ↦ inner ℝ w ε) '' disturbanceBall d M_ε, -M_ε * ‖w‖ ≤ y := by
    rintro _ ⟨ε, hε, rfl⟩
    have hcs := (abs_le.mp (abs_real_inner_le_norm w ε)).1
    nlinarith [norm_nonneg w, mem_disturbanceBall_iff.mp hε]
  refine le_antisymm ?_ (le_csInf ((nonempty_disturbanceBall hM).image _) hlow)
  rw [← inner_worstCaseDisturb M_ε w]
  exact csInf_le ⟨-M_ε * ‖w‖, hlow⟩
    ⟨worstCaseDisturb M_ε w, worstCaseDisturb_mem_disturbanceBall hM w, rfl⟩

/-- Inner disturbance minimization of `barrierRate`:
$\inf_{\|\epsilon\| \le M_\epsilon} \dot{b}(x) =
L_f b(x) + \langle L_g b(x), u \rangle - M_\epsilon \|L_J b(x)\|$. -/
theorem infDisturb_barrierRate_eq {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    {M_ε : ℝ} (hM : 0 ≤ M_ε) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    sInf ((fun ε ↦ barrierRate sys b x u ε) '' disturbanceBall d M_ε) =
      lieDerivDrift sys b x + inner ℝ (lieDerivControl sys b x) u -
        M_ε * ‖lieDerivDisturb sys b x‖ := by
  let c : ℝ := lieDerivDrift sys b x + inner ℝ (lieDerivControl sys b x) u
  have himg : ((fun ε ↦ barrierRate sys b x u ε) '' disturbanceBall d M_ε) =
      (OrderIso.addLeft c) '' ((fun ε ↦ inner ℝ (lieDerivDisturb sys b x) ε) ''
        disturbanceBall d M_ε) := by
    ext y; simp only [mem_image, barrierRate_eq_lieDeriv, OrderIso.addLeft_apply, c]
    exact ⟨fun ⟨ε, hε, h⟩ ↦ ⟨_, ⟨ε, hε, rfl⟩, h⟩, fun ⟨_, ⟨ε, hε, rfl⟩, h⟩ ↦ ⟨ε, hε, h⟩⟩
  have hlow : ∀ z ∈ (fun ε ↦ inner ℝ (lieDerivDisturb sys b x) ε) '' disturbanceBall d M_ε,
      -M_ε * ‖lieDerivDisturb sys b x‖ ≤ z := by
    rintro _ ⟨ε, hε, rfl⟩
    have hcs := (abs_le.mp (abs_real_inner_le_norm (lieDerivDisturb sys b x) ε)).1
    nlinarith [norm_nonneg (lieDerivDisturb sys b x), mem_disturbanceBall_iff.mp hε]
  rw [himg, ← (OrderIso.addLeft c).map_csInf' ((nonempty_disturbanceBall hM).image _)
    ⟨-M_ε * ‖lieDerivDisturb sys b x‖, hlow⟩,
    OrderIso.addLeft_apply, disturbanceInnerInf_eq_neg_mul_norm hM]; dsimp only [c]; ring

end WorstCaseDisturbance

/-! ## 3. KKT Reformulation of Optimal Control $V_u^\star$ -/

section ControlKKT

/-- Primal-dual KKT set $\mathbb{K}$ for $\max_{u \in \mathbb{U}} \langle w, u \rangle$ subject
to $c_{u, i}(u) \le 0$: primal feasibility, $\zeta_i \ge 0$, stationarity
$-w + \sum_{i=1}^{l_u} \zeta_i \nabla c_{u, i}(u) = 0$, and $\zeta_i c_{u, i}(u) = 0$. -/
@[expose] noncomputable def ControlKKTSet {m l_u : ℕ} (C : ConvexPolyControlConstraint m l_u)
    (w : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin l_u)) :=
  {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin l_u) |
    (∀ i : Fin l_u, MvPolynomial.eval (WithLp.ofLp p.1) (C.conPoly i) ≤ 0) ∧
    (∀ i : Fin l_u, 0 ≤ WithLp.ofLp p.2 i) ∧
    (-w + ∑ i : Fin l_u, (WithLp.ofLp p.2 i) •
      gradient (fun u : EuclideanSpace ℝ (Fin m) ↦
        MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i)) p.1 = 0) ∧
    (∀ i : Fin l_u, WithLp.ofLp p.2 i * MvPolynomial.eval (WithLp.ofLp p.1) (C.conPoly i) = 0)}

/-- Definitional unfolding of `ControlKKTSet`. -/
theorem controlKKTSet_def {m l_u : ℕ} (C : ConvexPolyControlConstraint m l_u)
    (w : EuclideanSpace ℝ (Fin m)) :
    ControlKKTSet C w =
      {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin l_u) |
        (∀ i : Fin l_u, MvPolynomial.eval (WithLp.ofLp p.1) (C.conPoly i) ≤ 0) ∧
        (∀ i : Fin l_u, 0 ≤ WithLp.ofLp p.2 i) ∧
        (-w + ∑ i : Fin l_u, (WithLp.ofLp p.2 i) •
          gradient (fun u : EuclideanSpace ℝ (Fin m) ↦
            MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i)) p.1 = 0) ∧
        (∀ i : Fin l_u,
          WithLp.ofLp p.2 i * MvPolynomial.eval (WithLp.ofLp p.1) (C.conPoly i) = 0)} := rfl

/-- Membership characterization of `ControlKKTSet`. -/
@[simp, grind =]
theorem mem_controlKKTSet_iff {m l_u : ℕ} {C : ConvexPolyControlConstraint m l_u}
    {w : EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin l_u)} :
    p ∈ ControlKKTSet C w ↔
      (∀ i : Fin l_u, MvPolynomial.eval (WithLp.ofLp p.1) (C.conPoly i) ≤ 0) ∧
      (∀ i : Fin l_u, 0 ≤ WithLp.ofLp p.2 i) ∧
      (-w + ∑ i : Fin l_u, (WithLp.ofLp p.2 i) •
        gradient (fun u : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i)) p.1 = 0) ∧
      (∀ i : Fin l_u,
        WithLp.ofLp p.2 i * MvPolynomial.eval (WithLp.ofLp p.1) (C.conPoly i) = 0) := Iff.rfl

private lemma gradient_mvPolynomial_eval {m : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    gradient (fun y : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp y) p) u =
      WithLp.toLp 2 (fun j : Fin m ↦
        MvPolynomial.eval (WithLp.ofLp u) (MvPolynomial.pderiv j p)) := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_mvPolynomial_eval p u using 1
  ext v; simp [PiLp.inner_apply, smul_eq_mul, mul_comm]

private lemma convexOn_gradient_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_diff : ∀ x, DifferentiableAt ℝ g x) (x y : E) :
    g x + inner ℝ (gradient g x) (y - x) ≤ g y := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_deriv : HasDerivAt γ (y - x) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (y - x); rw [one_smul] at h1; exact h1.const_add x
  have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g x (y - x)) 0 :=
    (by simpa [γ] using (hg_diff x).hasFDerivAt : HasFDerivAt g _ (γ 0)).comp_hasDerivAt 0 hγ_deriv
  have hslope : Tendsto (fun t : ℝ ↦ (g (γ t) - g x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ g x (y - x))) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _; simp [slope_def_field, γ]
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (g (γ t) - g x) / t ≤ g y - g x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : γ t = (1 - t) • x + t • y := by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    have hconv := hg_conv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv; rw [div_le_iff₀ ht.1]; linarith
  have hle : fderiv ℝ g x (y - x) ≤ g y - g x := le_of_tendsto hslope hbound
  have hgrad : inner ℝ (gradient g x) (y - x) = fderiv ℝ g x (y - x) :=
    congr_fun (congr_arg DFunLike.coe
      (((hg_diff x).hasGradientAt.hasFDerivAt).unique (hg_diff x).hasFDerivAt)) (y - x)
  linarith

/-- KKT sufficiency for the inner control maximization: if $(u^\star, \zeta^\star) \in \mathbb{K}$
for convex constraints $c_{u, i}$, then $u^\star \in \mathbb{U}$ and
$\sup_{u \in \mathbb{U}} \langle w, u \rangle = \langle w, u^\star \rangle$. -/
theorem controlInnerSup_eq_of_mem_controlKKTSet {m l_u : ℕ}
    {C : ConvexPolyControlConstraint m l_u} {w : EuclideanSpace ℝ (Fin m)}
    {uStar : EuclideanSpace ℝ (Fin m)} {zetaStar : EuclideanSpace ℝ (Fin l_u)}
    (hkkt : (uStar, zetaStar) ∈ ControlKKTSet C w) :
    uStar ∈ C.controlSet ∧
      sSup ((fun u ↦ inner ℝ w u) '' C.controlSet) = inner ℝ w uStar := by
  rcases mem_controlKKTSet_iff.mp hkkt with ⟨hprim, hdual, hstat, hcomp⟩
  rw [add_eq_zero_iff_neg_eq, neg_neg] at hstat
  have hmax : ∀ u ∈ C.controlSet, inner ℝ w u ≤ inner ℝ w uStar := by
    intro u hu; rw [← sub_nonpos, ← inner_sub_right, hstat, sum_inner]
    calc ∑ i : Fin l_u, inner ℝ ((WithLp.ofLp zetaStar i) •
          gradient (fun y : EuclideanSpace ℝ (Fin m) ↦
            MvPolynomial.eval (WithLp.ofLp y) (C.conPoly i)) uStar) (u - uStar)
        = ∑ i : Fin l_u, WithLp.ofLp zetaStar i *
            inner ℝ (gradient (fun y : EuclideanSpace ℝ (Fin m) ↦
              MvPolynomial.eval (WithLp.ofLp y) (C.conPoly i)) uStar) (u - uStar) :=
            Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
      _ ≤ ∑ i : Fin l_u, WithLp.ofLp zetaStar i *
            (MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) -
              MvPolynomial.eval (WithLp.ofLp uStar) (C.conPoly i)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hconv_i := convexOn_gradient_le (C.isConvex i)
              (fun y ↦ (contDiff_mvPolynomial_eval (C.conPoly i)).differentiable
                (by simp) y) uStar u
            exact mul_le_mul_of_nonneg_left (by linarith) (hdual i)
      _ = (∑ i : Fin l_u, WithLp.ofLp zetaStar i *
            MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i)) -
          (∑ i : Fin l_u, WithLp.ofLp zetaStar i *
            MvPolynomial.eval (WithLp.ofLp uStar) (C.conPoly i)) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ 0 := by
            have h1 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
              mul_nonpos_of_nonneg_of_nonpos (hdual i) (hu i)
            have h2 := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ hcomp i
            linarith
  refine ⟨hprim, le_antisymm ?_ ?_⟩
  · refine csSup_le (C.nonempty_controlSet.image _) ?_; rintro _ ⟨u, hu, rfl⟩; exact hmax u hu
  · exact le_csSup ⟨inner ℝ w uStar, by rintro _ ⟨u, hu, rfl⟩; exact hmax u hu⟩ ⟨uStar, hprim, rfl⟩

/-- KKT necessity under Slater's condition: if $u^\star \in \mathbb{U}$ maximizes
$\langle w, u \rangle$ over $\mathbb{U}$, then there exists $\zeta^\star \in \mathbb{R}^{l_u}$
such that $(u^\star, \zeta^\star) \in \mathbb{K}$. -/
theorem exists_mem_controlKKTSet_of_isMaxOn {m l_u : ℕ}
    {C : ConvexPolyControlConstraint m l_u} {w : EuclideanSpace ℝ (Fin m)}
    {uStar : EuclideanSpace ℝ (Fin m)}
    (huStar : uStar ∈ C.controlSet)
    (hmax : IsMaxOn (fun u ↦ inner ℝ w u) C.controlSet uStar) :
    ∃ zetaStar : EuclideanSpace ℝ (Fin l_u), (uStar, zetaStar) ∈ ControlKKTSet C w := by
  let P : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin m)) Empty (Fin l_u) :=
    { obj := fun u ↦ -inner ℝ w u, eqCon := Empty.elim,
      ineqCon := fun i u ↦ -MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) }
  have hfeas_iff : ∀ u, P.IsFeasible u ↔ u ∈ C.controlSet := fun u ↦ by
    simp [P, Optimization.NonlinearProgram.isFeasible_iff,
      ConvexPolyControlConstraint.mem_controlSet_iff]
  have hmin_global : IsMinOn P.obj P.feasibleSet uStar := by
    intro u hu; simp only [P, neg_le_neg_iff]; exact hmax ((hfeas_iff u).mp hu)
  have hObj_grad : HasGradientAt P.obj (-w) uStar := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) w).hasFDerivAt.neg
  obtain ⟨u₀, hu₀⟩ := C.exists_slater
  have hgrad_ineq : ∀ i : Fin l_u, gradient (P.ineqCon i) uStar =
      -gradient (fun u : EuclideanSpace ℝ (Fin m) ↦
        MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i)) uStar := fun i ↦ by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact (((contDiff_mvPolynomial_eval (C.conPoly i)).differentiable
      (by simp) uStar).hasGradientAt.hasFDerivAt).neg
  have hmfcq : P.HasMFCQ uStar := by
    rw [P.hasMFCQ_iff_gradient]
    refine ⟨linearIndependent_empty_type, u₀ - uStar, fun i ↦ Empty.elim i, fun i hi ↦ ?_⟩
    have hi0 : MvPolynomial.eval (WithLp.ofLp uStar) (C.conPoly i) = 0 := by
      have : P.ineqCon i uStar = 0 := hi; dsimp only [P] at this; linarith
    have hconv_i := convexOn_gradient_le (C.isConvex i)
      (fun y ↦ (contDiff_mvPolynomial_eval (C.conPoly i)).differentiable (by simp) y) uStar u₀
    rw [hgrad_ineq i, inner_neg_left, neg_pos]; have hlt := hu₀ i; linarith
  obtain ⟨_, lam, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
    ((hfeas_iff uStar).mpr huStar) (IsMinOn.isLocalMinOn hmin_global) hObj_grad.differentiableAt
    (fun i ↦ Empty.elim i)
    (fun i ↦ ((contDiff_mvPolynomial_eval (C.conPoly i)).neg.contDiffAt).of_le le_top) hmfcq
  rw [P.isKKTPoint_iff_gradient] at hkkt
  rcases hkkt with ⟨_, hlam_nn, hlam_comp, hlam_stat⟩
  refine ⟨WithLp.toLp 2 lam, mem_controlKKTSet_iff.mpr ⟨huStar, hlam_nn, ?_, ?_⟩⟩
  · simp only [hObj_grad.gradient, hgrad_ineq, smul_neg, Finset.sum_neg_distrib,
      Fintype.sum_empty, sub_zero, sub_neg_eq_add] at hlam_stat; exact hlam_stat
  · intro i; have hc := hlam_comp i; dsimp only [P] at hc; linarith

/-- Evaluation of `maxMinBarrierRate` at any KKT pair $(u^\star, \zeta^\star) \in \mathbb{K}(x)$:
$\sup_{u \in \mathbb{U}} \inf_{\|\epsilon\| \le M_\epsilon} \dot{b}(x) =
L_f b(x) + \langle L_g b(x), u^\star \rangle - M_\epsilon \|L_J b(x)\|$. -/
theorem maxMinBarrierRate_eq_of_mem_controlKKTSet {n m d l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {C : ConvexPolyControlConstraint m l_u}
    {M_ε : ℝ} (hM : 0 ≤ M_ε) {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    {zetaStar : EuclideanSpace ℝ (Fin l_u)}
    (hkkt : (uStar, zetaStar) ∈ ControlKKTSet C (lieDerivControl sys b x)) :
    maxMinBarrierRate sys C.controlSet M_ε b x =
      lieDerivDrift sys b x + inner ℝ (lieDerivControl sys b x) uStar -
        M_ε * ‖lieDerivDisturb sys b x‖ := by
  let c₀ : ℝ := lieDerivDrift sys b x - M_ε * ‖lieDerivDisturb sys b x‖
  have himg : ((fun u ↦ sInf ((fun ε ↦ barrierRate sys b x u ε) '' disturbanceBall d M_ε)) ''
      C.controlSet) =
      (OrderIso.addLeft c₀) '' ((fun u ↦ inner ℝ (lieDerivControl sys b x) u) '' C.controlSet) := by
    ext y; simp only [mem_image, infDisturb_barrierRate_eq sys hM, OrderIso.addLeft_apply, c₀]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨_, ⟨u, hu, rfl⟩, by linarith⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, by linarith⟩⟩
  have hbdd : BddAbove ((fun u ↦ inner ℝ (lieDerivControl sys b x) u) '' C.controlSet) :=
    (C.isCompact_controlSet.image
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id)).bddAbove
  rw [maxMinBarrierRate_apply, himg,
    ← (OrderIso.addLeft c₀).map_csSup' (C.nonempty_controlSet.image _) hbdd,
    OrderIso.addLeft_apply, (controlInnerSup_eq_of_mem_controlKKTSet hkkt).2]; dsimp only [c₀]; ring

end ControlKKT

/-! ## 4. Lifted Single-Level POP -/

section LiftedPOP

/-- Lifted decision vector $y = (x, z, u^\star, \zeta^\star)$ for the single-level POP. -/
@[ext]
structure LiftedVerificationState (n m l_u : ℕ) where
  /-- State vector $x \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Epigraph scalar $z \in \mathbb{R}$ lifting $\|L_J b(x)\|$. -/
  z : ℝ
  /-- Optimal control vector $u^\star \in \mathbb{R}^m$. -/
  uStar : EuclideanSpace ℝ (Fin m)
  /-- KKT dual multiplier vector $\zeta^\star \in \mathbb{R}^{l_u}$. -/
  zetaStar : EuclideanSpace ℝ (Fin l_u)

/-- Lifted objective $L_f b(x) + \langle L_g b(x), u^\star \rangle - M_\epsilon z$. -/
@[expose] noncomputable def liftedObj {n m d l_u : ℕ}
    (sys : ControlAffineUncertainSystem n m d) (M_ε : ℝ)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (y : LiftedVerificationState n m l_u) : ℝ :=
  lieDerivDrift sys b y.x + inner ℝ (lieDerivControl sys b y.x) y.uStar - M_ε * y.z

/-- Definitional unfolding of `liftedObj`. -/
theorem liftedObj_def {n m d l_u : ℕ}
    (sys : ControlAffineUncertainSystem n m d) (M_ε : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    liftedObj (l_u := l_u) sys M_ε b = fun y ↦
      lieDerivDrift sys b y.x + inner ℝ (lieDerivControl sys b y.x) y.uStar - M_ε * y.z := rfl

/-- Pointwise evaluation of `liftedObj`. -/
@[simp, grind =]
theorem liftedObj_apply {n m d l_u : ℕ}
    (sys : ControlAffineUncertainSystem n m d) (M_ε : ℝ)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (y : LiftedVerificationState n m l_u) :
    liftedObj sys M_ε b y =
      lieDerivDrift sys b y.x + inner ℝ (lieDerivControl sys b y.x) y.uStar - M_ε * y.z := rfl

/-- Feasible set predicate for the lifted single-level verification POP:
$z^2 = \|L_J b(x)\|^2$, $b(x) = 0$, and $(u^\star, \zeta^\star) \in \mathbb{K}(x)$. -/
@[expose] def isLiftedVerificationFeasible {n m d l_u : ℕ}
    (sys : ControlAffineUncertainSystem n m d) (C : ConvexPolyControlConstraint m l_u)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (y : LiftedVerificationState n m l_u) : Prop :=
  y.z ^ 2 = ‖lieDerivDisturb sys b y.x‖ ^ 2 ∧ b y.x = 0 ∧
    (y.uStar, y.zetaStar) ∈ ControlKKTSet C (lieDerivControl sys b y.x)

/-- Definitional unfolding of `isLiftedVerificationFeasible`. -/
theorem isLiftedVerificationFeasible_def {n m d l_u : ℕ}
    (sys : ControlAffineUncertainSystem n m d) (C : ConvexPolyControlConstraint m l_u)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (y : LiftedVerificationState n m l_u) :
    isLiftedVerificationFeasible sys C b y =
      (y.z ^ 2 = ‖lieDerivDisturb sys b y.x‖ ^ 2 ∧ b y.x = 0 ∧
        (y.uStar, y.zetaStar) ∈ ControlKKTSet C (lieDerivControl sys b y.x)) := rfl

/-- Characterization of `isLiftedVerificationFeasible`. -/
@[simp, grind =]
theorem isLiftedVerificationFeasible_iff {n m d l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {C : ConvexPolyControlConstraint m l_u}
    {b : EuclideanSpace ℝ (Fin n) → ℝ} {y : LiftedVerificationState n m l_u} :
    isLiftedVerificationFeasible sys C b y ↔
      y.z ^ 2 = ‖lieDerivDisturb sys b y.x‖ ^ 2 ∧ b y.x = 0 ∧
      (y.uStar, y.zetaStar) ∈ ControlKKTSet C (lieDerivControl sys b y.x) := Iff.rfl

private lemma exists_lifted_witness_of_mem_zeroLevelSet {n m d l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {C : ConvexPolyControlConstraint m l_u}
    {M_ε : ℝ} (hM : 0 ≤ M_ε) {b : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ zeroLevelSet b) :
    ∃ y : LiftedVerificationState n m l_u, isLiftedVerificationFeasible sys C b y ∧
      liftedObj sys M_ε b y = maxMinBarrierRate sys C.controlSet M_ε b x := by
  obtain ⟨uStar, huStar, hmax⟩ := C.isCompact_controlSet.exists_isMaxOn C.nonempty_controlSet
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
  obtain ⟨zetaStar, hkkt⟩ :=
    exists_mem_controlKKTSet_of_isMaxOn (w := lieDerivControl sys b x) huStar hmax
  refine ⟨⟨x, ‖lieDerivDisturb sys b x‖, uStar, zetaStar⟩, ⟨rfl, hx, hkkt⟩, ?_⟩
  rw [maxMinBarrierRate_eq_of_mem_controlKKTSet hM hkkt, liftedObj_apply]

private lemma verificationValue_le_of_isLiftedVerificationFeasible {n m d k l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {C : ConvexPolyControlConstraint m l_u}
    {M_ε : ℝ} {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)}
    (hb : ContDiff ℝ 1 (bParam θ)) (hC : IsCompact (safeSet (bParam θ)))
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat)
    (hM : 0 ≤ M_ε) {y : LiftedVerificationState n m l_u}
    (hy : isLiftedVerificationFeasible sys C (bParam θ) y) :
    verificationValue sys C.controlSet M_ε bParam θ ≤ liftedObj sys M_ε (bParam θ) y := by
  let b := bParam θ
  have hΦ := continuous_maxMinBarrierRate hb hsys C.isCompact_controlSet C.nonempty_controlSet hM
  have hbdd_V : BddBelow ((maxMinBarrierRate sys C.controlSet M_ε b) '' zeroLevelSet b) :=
    ((isCompact_zeroLevelSet hC hb.continuous).image hΦ).bddBelow
  rcases isLiftedVerificationFeasible_iff.mp hy with ⟨hz_sq, hbx, hkkt⟩
  have hz_le : y.z ≤ ‖lieDerivDisturb sys b y.x‖ := by
    have hn : 0 ≤ ‖lieDerivDisturb sys b y.x‖ := norm_nonneg _; nlinarith
  have hobj_ge : maxMinBarrierRate sys C.controlSet M_ε b y.x ≤ liftedObj sys M_ε b y := by
    rw [maxMinBarrierRate_eq_of_mem_controlKKTSet hM hkkt, liftedObj_apply]; nlinarith
  exact (csInf_le hbdd_V ⟨y.x, hbx, rfl⟩).trans hobj_ge

/-- Exact reduction of $V(\theta)$ to the lifted single-level verification POP. -/
theorem verificationValue_eq_liftedVerificationInf {n m d k l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {C : ConvexPolyControlConstraint m l_u}
    {M_ε : ℝ} {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)}
    (hb : ContDiff ℝ 1 (bParam θ)) (hC : IsCompact (safeSet (bParam θ)))
    (hne : (zeroLevelSet (bParam θ)).Nonempty) (hM : 0 ≤ M_ε)
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat) :
    verificationValue sys C.controlSet M_ε bParam θ =
      sInf ((liftedObj sys M_ε (bParam θ)) ''
        {y : LiftedVerificationState n m l_u |
          isLiftedVerificationFeasible sys C (bParam θ) y}) := by
  let S_lift := {y : LiftedVerificationState n m l_u |
    isLiftedVerificationFeasible sys C (bParam θ) y}
  have hS_ne : S_lift.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y₀, hy₀, _⟩ := exists_lifted_witness_of_mem_zeroLevelSet (C := C) hM hx₀
    exact ⟨y₀, hy₀⟩
  have hlow_lift : ∀ val ∈ (liftedObj sys M_ε (bParam θ)) '' S_lift,
      verificationValue sys C.controlSet M_ε bParam θ ≤ val :=
    fun _ ⟨y, hy, h⟩ ↦ h ▸ verificationValue_le_of_isLiftedVerificationFeasible hb hC hsys hM hy
  refine le_antisymm (le_csInf (hS_ne.image _) hlow_lift) ?_
  rw [verificationValue_apply]; refine le_csInf (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hy_eq⟩ := exists_lifted_witness_of_mem_zeroLevelSet (C := C) hM hx
  rw [← hy_eq]
  exact csInf_le ⟨verificationValue sys C.controlSet M_ε bParam θ, hlow_lift⟩ ⟨y, hy, rfl⟩

/-- Coordinate type `Fin n ⊕ Unit ⊕ Fin m ⊕ Fin l_u` indexing $y = (x, z, u^\star, \zeta^\star)$. -/
abbrev LiftedVar (n m l_u : ℕ) : Type := Fin n ⊕ Unit ⊕ Fin m ⊕ Fin l_u

/-- Pack a `LiftedVerificationState n m l_u` into a coordinate vector `LiftedVar n m l_u → ℝ`. -/
@[expose] def LiftedVerificationState.toVec {n m l_u : ℕ}
    (y : LiftedVerificationState n m l_u) : LiftedVar n m l_u → ℝ
  | Sum.inl i => WithLp.ofLp y.x i
  | Sum.inr (Sum.inl ()) => y.z
  | Sum.inr (Sum.inr (Sum.inl j)) => WithLp.ofLp y.uStar j
  | Sum.inr (Sum.inr (Sum.inr r)) => WithLp.ofLp y.zetaStar r

/-- Unpack a coordinate vector `LiftedVar n m l_u → ℝ` into `LiftedVerificationState n m l_u`. -/
@[expose] def LiftedVerificationState.ofVec {n m l_u : ℕ}
    (v : LiftedVar n m l_u → ℝ) : LiftedVerificationState n m l_u where
  x := WithLp.toLp 2 fun i ↦ v (Sum.inl i)
  z := v (Sum.inr (Sum.inl ()))
  uStar := WithLp.toLp 2 fun j ↦ v (Sum.inr (Sum.inr (Sum.inl j)))
  zetaStar := WithLp.toLp 2 fun r ↦ v (Sum.inr (Sum.inr (Sum.inr r)))

/-- `ofVec` is a left inverse to `toVec`. -/
@[simp, grind =]
theorem LiftedVerificationState.ofVec_toVec {n m l_u : ℕ} (y : LiftedVerificationState n m l_u) :
    LiftedVerificationState.ofVec y.toVec = y := by ext i <;> rfl

/-- `toVec` is a left inverse to `ofVec`. -/
@[simp, grind =]
theorem LiftedVerificationState.toVec_ofVec {n m l_u : ℕ} (v : LiftedVar n m l_u → ℝ) :
    (LiftedVerificationState.ofVec v).toVec = v := by
  funext idx; rcases idx with i | ⟨⟩ | j | r <;> rfl

private noncomputable def liftStatePoly {n m l_u : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (LiftedVar n m l_u) ℝ := MvPolynomial.rename Sum.inl p

private noncomputable def liftControlPoly {n m l_u : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    MvPolynomial (LiftedVar n m l_u) ℝ :=
  MvPolynomial.rename (fun j ↦ Sum.inr (Sum.inr (Sum.inl j))) p

private lemma eval_liftStatePoly {n m l_u : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (v : LiftedVar n m l_u → ℝ) :
    MvPolynomial.eval v (liftStatePoly (m := m) (l_u := l_u) p) =
      MvPolynomial.eval (WithLp.ofLp (LiftedVerificationState.ofVec v).x) p := by
  simp [liftStatePoly, MvPolynomial.eval_rename, Function.comp_def, LiftedVerificationState.ofVec]

private lemma eval_liftControlPoly {n m l_u : ℕ} (p : MvPolynomial (Fin m) ℝ)
    (v : LiftedVar n m l_u → ℝ) :
    MvPolynomial.eval v (liftControlPoly (n := n) (l_u := l_u) p) =
      MvPolynomial.eval (WithLp.ofLp (LiftedVerificationState.ofVec v).uStar) p := by
  simp [liftControlPoly, MvPolynomial.eval_rename, Function.comp_def, LiftedVerificationState.ofVec]

/-- Standard `SemialgebraicPOP` representation of the lifted verification problem at `bPoly`. -/
noncomputable def toSemialgebraicPOP {n m d l_u : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin n) ℝ)
    (gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ)
    (jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ)
    (C : ConvexPolyControlConstraint m l_u) (M_ε : ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) :
    Optimization.SumOfSquares.SemialgebraicPOP
      (LiftedVar n m l_u) (Unit ⊕ Unit ⊕ Fin m ⊕ Fin l_u) (Fin l_u ⊕ Fin l_u) where
  obj := liftStatePoly (polyLieDerivDrift fPoly bPoly) +
    (∑ j : Fin m, liftStatePoly (polyLieDerivControl gPoly bPoly j) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))) -
    MvPolynomial.C M_ε * MvPolynomial.X (Sum.inr (Sum.inl ()))
  eqCon := Sum.elim
    (fun _ ↦ MvPolynomial.X (Sum.inr (Sum.inl ())) ^ 2 -
      ∑ r : Fin d, liftStatePoly (polyLieDerivDisturb jPoly bPoly r) ^ 2)
    (Sum.elim (fun _ ↦ liftStatePoly bPoly) (Sum.elim
      (fun j ↦ -liftStatePoly (polyLieDerivControl gPoly bPoly j) +
        ∑ r : Fin l_u, MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr r))) *
          liftControlPoly (MvPolynomial.pderiv j (C.conPoly r)))
      (fun r ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr r))) *
        liftControlPoly (C.conPoly r))))
  ineqCon := Sum.elim (fun r ↦ -liftControlPoly (C.conPoly r))
    (fun r ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr r))))

/-- Feasibility equivalence between `toSemialgebraicPOP` and `isLiftedVerificationFeasible`. -/
theorem mem_toSemialgebraicPOP_popFeasibleSet_iff {n m d l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d}
    {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ}
    (hg : ∀ i j x, sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (gPoly i j))
    (hJ : ∀ i j x, sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (jPoly i j))
    (C : ConvexPolyControlConstraint m l_u) (M_ε : ℝ)
    (bPoly : MvPolynomial (Fin n) ℝ) (v : LiftedVar n m l_u → ℝ) :
    v ∈ (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).popFeasibleSet ↔
      isLiftedVerificationFeasible sys C
        (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly)
        (LiftedVerificationState.ofVec v) := by
  let y := LiftedVerificationState.ofVec v
  rw [Optimization.SumOfSquares.SemialgebraicPOP.mem_popFeasibleSet_iff,
    isLiftedVerificationFeasible_iff, mem_controlKKTSet_iff]
  have hz_eq : MvPolynomial.eval v
      ((toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).eqCon (Sum.inl ())) =
      y.z ^ 2 -
        ‖lieDerivDisturb sys (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly) y.x‖ ^ 2 := by
    simp only [toSemialgebraicPOP, Sum.elim_inl, map_sub, map_pow, map_sum, MvPolynomial.eval_X,
      eval_liftStatePoly, eval_polyLieDerivDisturb hJ, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]; rfl
  have hb_eq : MvPolynomial.eval v
      ((toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).eqCon (Sum.inr (Sum.inl ()))) =
      MvPolynomial.eval (WithLp.ofLp y.x) bPoly := by
    simp [toSemialgebraicPOP, eval_liftStatePoly, y]
  have hstat_eq :
      (∀ j : Fin m, MvPolynomial.eval v ((toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).eqCon
        (Sum.inr (Sum.inr (Sum.inl j)))) = 0) ↔
        -lieDerivControl sys (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly) y.x +
          ∑ i : Fin l_u, (WithLp.ofLp y.zetaStar i) •
            gradient (fun u : EuclideanSpace ℝ (Fin m) ↦
              MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i)) y.uStar = 0 := by
    simp only [toSemialgebraicPOP, Sum.elim_inr, Sum.elim_inl, map_add, map_neg, map_sum, map_mul,
      MvPolynomial.eval_X, eval_liftStatePoly, eval_liftControlPoly, eval_polyLieDerivControl hg,
      gradient_mvPolynomial_eval]
    rw [WithLp.ext_iff, funext_iff]; refine forall_congr' fun j ↦ ?_
    simp [y, LiftedVerificationState.ofVec, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
  have hcomp_eq :
      (∀ r : Fin l_u, MvPolynomial.eval v ((toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).eqCon
        (Sum.inr (Sum.inr (Sum.inr r)))) = 0) ↔
        ∀ i : Fin l_u, WithLp.ofLp y.zetaStar i *
          MvPolynomial.eval (WithLp.ofLp y.uStar) (C.conPoly i) = 0 :=
    forall_congr' fun r ↦ by
      simp [toSemialgebraicPOP, eval_liftControlPoly, y, LiftedVerificationState.ofVec]
  have hineq_eq :
      (∀ idx : Fin l_u ⊕ Fin l_u, 0 ≤ MvPolynomial.eval v
        ((toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).ineqCon idx)) ↔
        (∀ i : Fin l_u, MvPolynomial.eval (WithLp.ofLp y.uStar) (C.conPoly i) ≤ 0) ∧
          (∀ i : Fin l_u, 0 ≤ WithLp.ofLp y.zetaStar i) := by
    constructor
    · intro h; refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
      · have hr := h (Sum.inl r)
        simp only [toSemialgebraicPOP, Sum.elim_inl, map_neg, eval_liftControlPoly,
          neg_nonneg] at hr
        exact hr
      · have hr := h (Sum.inr r)
        simp only [toSemialgebraicPOP, Sum.elim_inr, MvPolynomial.eval_X] at hr; exact hr
    · rintro ⟨hprim, hdual⟩ (r | r)
      · simp [toSemialgebraicPOP, eval_liftControlPoly, y, hprim r]
      · simpa [toSemialgebraicPOP, y, LiftedVerificationState.ofVec] using hdual r
  constructor
  · rintro ⟨heq, hineq⟩; obtain ⟨hprim, hdual⟩ := hineq_eq.mp hineq
    refine ⟨sub_eq_zero.mp (hz_eq ▸ heq (Sum.inl ())), hb_eq ▸ heq (Sum.inr (Sum.inl ())),
      hprim, hdual, hstat_eq.mp fun j ↦ heq (Sum.inr (Sum.inr (Sum.inl j))),
      hcomp_eq.mp fun r ↦ heq (Sum.inr (Sum.inr (Sum.inr r)))⟩
  · rintro ⟨hz, hb0, hprim, hdual, hstat, hcomp⟩; refine ⟨?_, hineq_eq.mpr ⟨hprim, hdual⟩⟩
    rintro (⟨⟩ | ⟨⟩ | j | r)
    · rw [hz_eq, hz, sub_self]
    · rw [hb_eq, hb0]
    · exact hstat_eq.mpr hstat j
    · exact hcomp_eq.mpr hcomp r

/-- Exact equality between `(toSemialgebraicPOP ...).popInf` and
`(verificationValue sys C.controlSet M_ε bParam θ : EReal)`. -/
theorem toSemialgebraicPOP_popInf_eq {n m d k l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d}
    {fPoly : Fin n → MvPolynomial (Fin n) ℝ}
    {gPoly : Fin n → Fin m → MvPolynomial (Fin n) ℝ}
    {jPoly : Fin n → Fin d → MvPolynomial (Fin n) ℝ}
    (hf : ∀ i x, WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) (fPoly i))
    (hg : ∀ i j x, sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) (gPoly i j))
    (hJ : ∀ i j x, sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) (jPoly i j))
    {C : ConvexPolyControlConstraint m l_u} {M_ε : ℝ}
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)} {bPoly : MvPolynomial (Fin n) ℝ}
    (hbPoly : ∀ x, bParam θ x = MvPolynomial.eval (WithLp.ofLp x) bPoly) (hM : 0 ≤ M_ε)
    (hC : IsCompact (safeSet (bParam θ))) (hne : (zeroLevelSet (bParam θ)).Nonempty) :
    (toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly).popInf =
      (verificationValue sys C.controlSet M_ε bParam θ : EReal) := by
  have hb_eq_fn : bParam θ = fun x ↦ MvPolynomial.eval (WithLp.ofLp x) bPoly := funext hbPoly
  have hb_cd : ContDiff ℝ 1 (bParam θ) := by
    rw [hb_eq_fn]; exact (contDiff_mvPolynomial_eval bPoly).of_le le_top
  have hpoly : IsPolynomialDynamics sys :=
    ⟨fun i ↦ ⟨fPoly i, hf i⟩, fun i j ↦ ⟨gPoly i j, hg i j⟩, fun i j ↦ ⟨jPoly i j, hJ i j⟩⟩
  have hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat :=
    ⟨hpoly.continuous_drift, hpoly.continuous_controlMat, hpoly.continuous_disturbMat⟩
  rw [verificationValue_eq_liftedVerificationInf hb_cd hC hne hM hsys,
    Optimization.SumOfSquares.SemialgebraicPOP.popInf_def]
  let P := toSemialgebraicPOP fPoly gPoly jPoly C M_ε bPoly
  let S_lift := {y : LiftedVerificationState n m l_u |
    isLiftedVerificationFeasible sys C (bParam θ) y}
  have heval_obj : ∀ v : LiftedVar n m l_u → ℝ,
      MvPolynomial.eval v P.obj =
        liftedObj sys M_ε (bParam θ) (LiftedVerificationState.ofVec v) := by
    intro v; rw [hb_eq_fn]
    simp only [P, toSemialgebraicPOP, map_sub, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, eval_liftStatePoly, eval_polyLieDerivDrift hf,
      eval_polyLieDerivControl hg, liftedObj_apply, PiLp.inner_apply]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [LiftedVerificationState.ofVec, mul_comm]
  have himg : ((fun v : LiftedVar n m l_u → ℝ ↦ (MvPolynomial.eval v P.obj : EReal)) ''
      P.popFeasibleSet) =
      (fun r : ℝ ↦ (r : EReal)) '' ((liftedObj sys M_ε (bParam θ)) '' S_lift) := by
    ext z; simp only [mem_image]; constructor
    · rintro ⟨v, hv, rfl⟩
      have hv_lift : LiftedVerificationState.ofVec v ∈ S_lift := by
        dsimp only [S_lift]; rw [hb_eq_fn]
        exact (mem_toSemialgebraicPOP_popFeasibleSet_iff hg hJ C M_ε bPoly v).mp hv
      exact ⟨liftedObj sys M_ε (bParam θ) (LiftedVerificationState.ofVec v),
        ⟨LiftedVerificationState.ofVec v, hv_lift, rfl⟩, by rw [heval_obj]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy_pop : y.toVec ∈ P.popFeasibleSet := by
        rw [mem_toSemialgebraicPOP_popFeasibleSet_iff hg hJ C M_ε bPoly y.toVec,
          LiftedVerificationState.ofVec_toVec, ← hb_eq_fn]; exact hy
      exact ⟨y.toVec, hy_pop, by rw [heval_obj, LiftedVerificationState.ofVec_toVec]⟩
  rw [himg]
  have hS_ne : S_lift.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y₀, hy₀, _⟩ := exists_lifted_witness_of_mem_zeroLevelSet (C := C) hM hx₀
    exact ⟨y₀, hy₀⟩
  have hbdd_lift : BddBelow ((liftedObj sys M_ε (bParam θ)) '' S_lift) :=
    ⟨verificationValue sys C.controlSet M_ε bParam θ, fun _ ⟨y, hy, h⟩ ↦
      h ▸ verificationValue_le_of_isLiftedVerificationFeasible hb_cd hC hsys hM hy⟩
  have hcoe_le : ((sInf ((liftedObj sys M_ε (bParam θ)) '' S_lift) : ℝ) : EReal) ≤
      sInf ((fun r : ℝ ↦ (r : EReal)) '' ((liftedObj sys M_ε (bParam θ)) '' S_lift)) := by
    refine le_sInf ?_; rintro _ ⟨r, hr, rfl⟩; exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd_lift hr)
  obtain ⟨y₀, hy₀⟩ := hS_ne
  have hr₀ : liftedObj sys M_ε (bParam θ) y₀ ∈ (liftedObj sys M_ε (bParam θ)) '' S_lift :=
    ⟨y₀, hy₀, rfl⟩
  let zInf := sInf ((fun r : ℝ ↦ (r : EReal)) '' ((liftedObj sys M_ε (bParam θ)) '' S_lift))
  have hz_eq_coe : (zInf.toReal : EReal) = zInf :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨_, hr₀, rfl⟩))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hcoe_le)
  refine le_antisymm ?_ hcoe_le; change zInf ≤ _
  rw [← hz_eq_coe, EReal.coe_le_coe_iff]
  refine le_csInf ⟨_, hr₀⟩ fun r hr ↦ ?_
  rw [← EReal.coe_le_coe_iff, hz_eq_coe]; exact sInf_le ⟨r, hr, rfl⟩

end LiftedPOP

/-! ## 5. Bounded KKT Dual Multipliers (Proposition 1 & Appendix A) -/

section BoundedDual

/-- Minimum eigenvalue $\lambda_{\min}(A)$ of a real Hermitian matrix $A$. -/
@[expose] noncomputable def minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty hA.eigenvalues

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    minEigenvalue hA = Finset.inf' Finset.univ Finset.univ_nonempty hA.eigenvalues := rfl

/-- Every eigenvalue of `A` is bounded below by `minEigenvalue hA`. -/
theorem minEigenvalue_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    minEigenvalue hA ≤ hA.eigenvalues i := Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)

/-- The minimum eigenvalue of a positive definite real matrix is strictly positive. -/
theorem minEigenvalue_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < minEigenvalue hA.isHermitian :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hA.eigenvalues_pos i

private lemma hermitian_spectral_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ ι) :
    WithLp.toLp 2 (Matrix.mulVec A (WithLp.ofLp v)) =
      ∑ k : ι, (hA.eigenvalues k * inner ℝ (hA.eigenvectorBasis k) v) • hA.eigenvectorBasis k := by
  let b := hA.eigenvectorBasis
  have hv : v = ∑ k : ι, (inner ℝ (b k) v) • b k := by
    simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr v).symm
  ext i
  have hof : WithLp.ofLp v = ∑ k : ι, (inner ℝ (b k) v) • WithLp.ofLp (b k) := by
    conv_lhs => rw [hv]; simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
  rw [WithLp.ofLp_toLp, hof, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : Matrix.mulVec A (WithLp.ofLp (b k)) i = hA.eigenvalues k * WithLp.ofLp (b k) i :=
    congr_fun (hA.mulVec_eigenvectorBasis k) i
  rw [hmul]; ring

private lemma hermitian_quadForm_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ ι) :
    dotProduct (WithLp.ofLp v) (Matrix.mulVec A (WithLp.ofLp v)) =
      ∑ k : ι, hA.eigenvalues k * (inner ℝ (hA.eigenvectorBasis k) v) ^ 2 := by
  let b := hA.eigenvectorBasis
  have hinner : inner ℝ v (WithLp.toLp 2 (Matrix.mulVec A (WithLp.ofLp v))) =
      dotProduct (WithLp.ofLp v) (Matrix.mulVec A (WithLp.ofLp v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [← hinner, hermitian_spectral_expand hA v, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, real_inner_comm (b k) v]; ring

/-- Rayleigh quotient lower bound: $\lambda_{\min}(A) \|v\|^2 \le v^\top A v$. -/
theorem minEigenvalue_mul_norm_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ ι) :
    minEigenvalue hA * ‖v‖ ^ 2 ≤ dotProduct (WithLp.ofLp v) (Matrix.mulVec A (WithLp.ofLp v)) := by
  let b := hA.eigenvectorBasis
  have hnorm : ‖v‖ ^ 2 = ∑ k : ι, (inner ℝ (b k) v) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right v]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hermitian_quadForm_eq_sum_eigenvalues hA v, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (minEigenvalue_le hA k) (sq_nonneg _)

/-- Positive definite operator norm lower bound: $\lambda_{\min}(W) (v^\top W v) \le \|W v\|^2$. -/
theorem minEigenvalue_mul_quadForm_le_norm_mulVec_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {W : Matrix ι ι ℝ} (hW : W.PosDef) (v : EuclideanSpace ℝ ι) :
    minEigenvalue hW.isHermitian * dotProduct (WithLp.ofLp v) (Matrix.mulVec W (WithLp.ofLp v)) ≤
      ‖WithLp.toLp 2 (Matrix.mulVec W (WithLp.ofLp v))‖ ^ 2 := by
  let b := hW.isHermitian.eigenvectorBasis
  let w := WithLp.toLp 2 (Matrix.mulVec W (WithLp.ofLp v))
  have hw_norm : ‖w‖ ^ 2 =
      ∑ k : ι, (hW.isHermitian.eigenvalues k) ^ 2 * (inner ℝ (b k) v) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right w]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : inner ℝ (b k) w = hW.isHermitian.eigenvalues k * inner ℝ (b k) v := by
      rw [show w = ∑ j : ι, (hW.isHermitian.eigenvalues j * inner ℝ (b j) v) • b j from
        hermitian_spectral_expand hW.isHermitian v, inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
      · intro j _ hjk; rw [inner_smul_right, b.orthonormal.2 (Ne.symm hjk), mul_zero]
      · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
    rw [hk, Real.norm_eq_abs, sq_abs]; ring
  rw [hw_norm, hermitian_quadForm_eq_sum_eigenvalues hW.isHermitian v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq : minEigenvalue hW.isHermitian * hW.isHermitian.eigenvalues k ≤
      (hW.isHermitian.eigenvalues k) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (minEigenvalue_le hW.isHermitian k) (hW.eigenvalues_pos k).le
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (inner ℝ (b k) v))

private lemma exists_norm_sq_bound_on_compact {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] {B : Set α} (hB : IsCompact B) {f : α → E} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ B, ‖f p‖ ^ 2 ≤ M := by
  by_cases hB_ne : B.Nonempty
  · obtain ⟨M, hM⟩ := (hB.image (hf.norm.pow 2)).bddAbove
    exact ⟨max 0 M, le_max_left 0 M, fun p hp ↦ (hM ⟨p, hp, rfl⟩).trans (le_max_right 0 M)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hB_ne
    exact ⟨0, le_rfl, fun p hp ↦ by simp [hB_ne] at hp⟩

/-! ### Proposition 1(i): Polytope Control Set -/

/-- Polytope control constraint $c_{u, i}(u) = \langle w_i, u \rangle + d_i$. -/
@[expose] def IsPolytopeConstraint {m l_u : ℕ} (C : ConvexPolyControlConstraint m l_u)
    (w : Fin l_u → EuclideanSpace ℝ (Fin m)) (dVec : Fin l_u → ℝ) : Prop :=
  ∀ (i : Fin l_u) (u : EuclideanSpace ℝ (Fin m)),
    MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) = inner ℝ (w i) u + dVec i

/-- Definitional unfolding of `IsPolytopeConstraint`. -/
theorem isPolytopeConstraint_def {m l_u : ℕ} (C : ConvexPolyControlConstraint m l_u)
    (w : Fin l_u → EuclideanSpace ℝ (Fin m)) (dVec : Fin l_u → ℝ) :
    IsPolytopeConstraint C w dVec = (∀ (i : Fin l_u) (u : EuclideanSpace ℝ (Fin m)),
      MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) = inner ℝ (w i) u + dVec i) := rfl

/-- Characterization of `IsPolytopeConstraint`. -/
@[simp, grind =]
theorem isPolytopeConstraint_iff {m l_u : ℕ} {C : ConvexPolyControlConstraint m l_u}
    {w : Fin l_u → EuclideanSpace ℝ (Fin m)} {dVec : Fin l_u → ℝ} :
    IsPolytopeConstraint C w dVec ↔ ∀ (i : Fin l_u) (u : EuclideanSpace ℝ (Fin m)),
      MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) = inner ℝ (w i) u + dVec i := Iff.rfl

/-- Gram matrix $W_S^\top W_S \in \mathbb{R}^{S \times S}$ of a subset $S$ of constraint normals. -/
@[expose] noncomputable def polytopeGram {m l_u : ℕ} (w : Fin l_u → EuclideanSpace ℝ (Fin m))
    (S : Finset (Fin l_u)) : Matrix S S ℝ := Matrix.of fun i j ↦ inner ℝ (w i.1) (w j.1)

/-- The Gram matrix $W_S^\top W_S$ of linearly independent normals is positive definite. -/
theorem posDef_polytopeGram {m l_u : ℕ} {w : Fin l_u → EuclideanSpace ℝ (Fin m)}
    {S : Finset (Fin l_u)} (hindep : LinearIndependent ℝ (fun i : S ↦ w i.1)) :
    (polytopeGram w S).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; simp [polytopeGram, real_inner_comm]
  · intro η hη
    have hquad : dotProduct η (Matrix.mulVec (polytopeGram w S) η) =
        ‖∑ i : S, η i • w i.1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, polytopeGram, Matrix.of_apply, inner_sum,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [star_trivial, hquad]
    have hne_vec : ∑ i : S, η i • w i.1 ≠ 0 := fun hzero ↦ hη <| funext fun i ↦
      Fintype.linearIndependent_iff.mp hindep η hzero i
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne_vec)

private lemma gradient_polytope_conPoly {m l_u : ℕ} {C : ConvexPolyControlConstraint m l_u}
    {w : Fin l_u → EuclideanSpace ℝ (Fin m)} {dVec : Fin l_u → ℝ}
    (hpoly : IsPolytopeConstraint C w dVec) (i : Fin l_u) (u : EuclideanSpace ℝ (Fin m)) :
    gradient (fun y : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp y) (C.conPoly i))
      u = w i := by
  have heq : (fun y : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp y) (C.conPoly i)) =
      fun y ↦ inner ℝ (w i) y + dVec i := funext (hpoly i)
  rw [heq]; refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  simpa using ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (w i)).hasFDerivAt.add_const
    (dVec i))

/-- Proposition 1(i) pointwise bound: for $c_{u, i}(u) = \langle w_i, u \rangle + d_i$ with
linearly independent active normals at $(u^\star, \zeta^\star) \in \mathbb{K}$, either
$S = \emptyset$ and $\zeta^\star = 0$ or
$\|\zeta^\star\|^2 \le \|v\|^2 / \lambda_{\min}(W_S^\top W_S)$. -/
theorem polytope_dual_norm_sq_le {m l_u : ℕ} {C : ConvexPolyControlConstraint m l_u}
    {w : Fin l_u → EuclideanSpace ℝ (Fin m)} {dVec : Fin l_u → ℝ}
    (hpoly : IsPolytopeConstraint C w dVec) {v : EuclideanSpace ℝ (Fin m)}
    {uStar : EuclideanSpace ℝ (Fin m)} {zetaStar : EuclideanSpace ℝ (Fin l_u)}
    (hkkt : (uStar, zetaStar) ∈ ControlKKTSet C v)
    (hindep : LinearIndependent ℝ (fun i : {i : Fin l_u // inner ℝ (w i) uStar + dVec i = 0} ↦
      w i.1)) :
    let S := Finset.univ.filter fun i : Fin l_u ↦ inner ℝ (w i) uStar + dVec i = 0
    (S = ∅ ∧ zetaStar = 0) ∨
      (∃ (hne : S.Nonempty),
        have : Nonempty S := hne.to_subtype
        ‖zetaStar‖ ^ 2 ≤ ‖v‖ ^ 2 / minEigenvalue (posDef_polytopeGram
          (hindep.comp (fun j : S ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩)
            (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)))).isHermitian) := by
  classical
  intro S
  rcases mem_controlKKTSet_iff.mp hkkt with ⟨_, _, hstat, hcomp⟩
  have hzeta_zero : ∀ i : Fin l_u, i ∉ S → WithLp.ofLp zetaStar i = 0 := by
    intro i hi
    have hne0 : inner ℝ (w i) uStar + dVec i ≠ 0 := by simpa [S] using hi
    have hc := hcomp i; rw [hpoly i uStar] at hc
    exact (mul_eq_zero.mp hc).resolve_right hne0
  by_cases hS_empty : S = ∅
  · refine Or.inl ⟨hS_empty, ?_⟩; ext i; simp [hzeta_zero i (by simp [hS_empty])]
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    refine Or.inr ⟨hS_ne, ?_⟩
    let _ : Nonempty S := hS_ne.to_subtype
    let hindepS : LinearIndependent ℝ (fun j : S ↦ w j.1) :=
      hindep.comp (fun j : S ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩)
        (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    have hG_pd : (polytopeGram w S).PosDef := posDef_polytopeGram hindepS
    have hlam_pos : 0 < minEigenvalue hG_pd.isHermitian := minEigenvalue_pos hG_pd
    let η : EuclideanSpace ℝ S := WithLp.toLp 2 fun j : S ↦ WithLp.ofLp zetaStar j.1
    have hnorm_eq : ‖zetaStar‖ ^ 2 = ‖η‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, η]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [hzeta_zero i hi]]
      exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun i ↦ (WithLp.ofLp zetaStar i) ^ 2)
    have hv_sum : v = ∑ j : S, WithLp.ofLp zetaStar j.1 • w j.1 := by
      rw [add_eq_zero_iff_neg_eq, neg_neg] at hstat
      simp only [gradient_polytope_conPoly hpoly] at hstat
      rw [hstat, ← Finset.sum_subset (Finset.subset_univ S)
        fun i _ hi ↦ by simp [hzeta_zero i hi]]
      exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun i ↦ WithLp.ofLp zetaStar i • w i)
    have hquad_eq : dotProduct (WithLp.ofLp η) (Matrix.mulVec (polytopeGram w S) (WithLp.ofLp η)) =
        ‖v‖ ^ 2 := by
      rw [hv_sum, ← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, polytopeGram, Matrix.of_apply, η, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; ring
    have hray := minEigenvalue_mul_norm_sq_le hG_pd.isHermitian η
    rw [hquad_eq, ← hnorm_eq] at hray; exact (le_div_iff₀' hlam_pos).mpr hray

/-- Proposition 1(i) uniform bound: under active-constraint linear independence on a polytope,
there exists $M_\zeta \ge 0$ bounding $\|\zeta^\star\|$ over any compact locus $B$. -/
theorem exists_polytope_dual_uniform_bound {n m d k l_u : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {C : ConvexPolyControlConstraint m l_u}
    {w : Fin l_u → EuclideanSpace ℝ (Fin m)} {dVec : Fin l_u → ℝ}
    (hpoly : IsPolytopeConstraint C w dVec)
    (hnondeg : ∀ u ∈ C.controlSet,
      LinearIndependent ℝ (fun i : {i : Fin l_u // inner ℝ (w i) u + dVec i = 0} ↦ w i.1))
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))}
    (hB_comp : IsCompact B)
    (hLg_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      lieDerivControl sys (bParam p.2) p.1)) :
    ∃ M_ζ : ℝ, 0 ≤ M_ζ ∧ ∀ p ∈ B,
      ∀ (uStar : EuclideanSpace ℝ (Fin m)) (zetaStar : EuclideanSpace ℝ (Fin l_u)),
        (uStar, zetaStar) ∈ ControlKKTSet C (lieDerivControl sys (bParam p.2) p.1) →
          ‖zetaStar‖ ≤ M_ζ := by
  classical
  obtain ⟨M_v, hMv_nn, hMv_le⟩ := exists_norm_sq_bound_on_compact hB_comp hLg_cont
  let validSets : Finset (Finset (Fin l_u)) :=
    Finset.univ.filter fun S ↦ ∃ (hne : S.Nonempty), LinearIndependent ℝ (fun j : S ↦ w j.1)
  have hlam_min_all : ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ (S : Finset (Fin l_u)) (hne : S.Nonempty)
        (hindepS : LinearIndependent ℝ (fun j : S ↦ w j.1)),
        let _ : Nonempty S := hne.to_subtype
        lam0 ≤ minEigenvalue (posDef_polytopeGram hindepS).isHermitian := by
    by_cases hvs : validSets.Nonempty
    · let f : Finset (Fin l_u) → ℝ := fun S ↦
        if h : ∃ (hne : S.Nonempty), LinearIndependent ℝ (fun j : S ↦ w j.1) then
          @minEigenvalue S _ _ h.1.to_subtype _ (posDef_polytopeGram h.2).isHermitian
        else 1
      have hfS : ∀ (S : Finset (Fin l_u)) (hne : S.Nonempty)
          (hindepS : LinearIndependent ℝ (fun j : S ↦ w j.1)),
          f S = @minEigenvalue S _ _ hne.to_subtype _ (posDef_polytopeGram hindepS).isHermitian :=
        fun S hne hindepS ↦ by
          dsimp only [f]; split_ifs with h
          · rfl
          · exact absurd ⟨hne, hindepS⟩ h
      refine ⟨validSets.inf' hvs f, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]; intro S hS
        obtain ⟨hne, hindepS⟩ := (Finset.mem_filter.mp hS).2
        rw [hfS S hne hindepS]
        exact @minEigenvalue_pos S _ _ hne.to_subtype _ (posDef_polytopeGram hindepS)
      · intro S hne hindepS
        have hS_mem : S ∈ validSets := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne, hindepS⟩
        have hle := Finset.inf'_le f hS_mem
        rwa [hfS S hne hindepS] at hle
    · refine ⟨1, zero_lt_one, fun S hne hindepS ↦ ?_⟩
      exact absurd ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne, hindepS⟩⟩ hvs
  obtain ⟨lam0, hlam0_pos, hlam0_le⟩ := hlam_min_all
  refine ⟨Real.sqrt (M_v / lam0), Real.sqrt_nonneg _, fun p hp uStar zetaStar hkkt ↦ ?_⟩
  have huStar_mem : uStar ∈ C.controlSet := (controlInnerSup_eq_of_mem_controlKKTSet hkkt).1
  let S := Finset.univ.filter fun i : Fin l_u ↦ inner ℝ (w i) uStar + dVec i = 0
  have hbound := polytope_dual_norm_sq_le hpoly hkkt (hnondeg uStar huStar_mem)
  refine Real.le_sqrt_of_sq_le ?_
  rcases hbound with ⟨_, rfl⟩ | ⟨hne, hdiv⟩
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  · let _ : Nonempty S := hne.to_subtype
    let hindepS : LinearIndependent ℝ (fun j : S ↦ w j.1) :=
      (hnondeg uStar huStar_mem).comp (fun j : S ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩)
        (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    exact hdiv.trans (div_le_div₀ hMv_nn (hMv_le p hp) hlam0_pos (hlam0_le S hne hindepS))

/-! ### Proposition 1(ii): Box Control Set -/

/-- Box control constraint $c_{u, i}(u) = u_i^2 - w_i^2$ with $w_i > 0$ ($i = 1, \dots, m$). -/
@[expose] def IsBoxConstraint {m : ℕ} (C : ConvexPolyControlConstraint m m)
    (w : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 < w i) ∧ ∀ (i : Fin m) (u : EuclideanSpace ℝ (Fin m)),
    MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) = (WithLp.ofLp u i) ^ 2 - (w i) ^ 2

/-- Definitional unfolding of `IsBoxConstraint`. -/
theorem isBoxConstraint_def {m : ℕ} (C : ConvexPolyControlConstraint m m) (w : Fin m → ℝ) :
    IsBoxConstraint C w = ((∀ i : Fin m, 0 < w i) ∧ ∀ (i : Fin m) (u : EuclideanSpace ℝ (Fin m)),
      MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) = (WithLp.ofLp u i) ^ 2 - (w i) ^ 2) := rfl

/-- Characterization of `IsBoxConstraint`. -/
@[simp, grind =]
theorem isBoxConstraint_iff {m : ℕ} {C : ConvexPolyControlConstraint m m} {w : Fin m → ℝ} :
    IsBoxConstraint C w ↔ (∀ i : Fin m, 0 < w i) ∧ ∀ (i : Fin m) (u : EuclideanSpace ℝ (Fin m)),
      MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) = (WithLp.ofLp u i) ^ 2 - (w i) ^ 2 := Iff.rfl

private lemma gradient_box_conPoly {m : ℕ} {C : ConvexPolyControlConstraint m m}
    {w : Fin m → ℝ} (hbox : IsBoxConstraint C w) (i : Fin m)
    (u : EuclideanSpace ℝ (Fin m)) :
    gradient (fun y : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp y) (C.conPoly i))
      u = (2 * WithLp.ofLp u i) • EuclideanSpace.single i (1 : ℝ) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp y) (C.conPoly i)) =
      fun y : EuclideanSpace ℝ (Fin m) ↦ WithLp.ofLp y i * WithLp.ofLp y i - (w i) ^ 2 := by
    funext y; rw [hbox.2 i y, sq]
  rw [heq]; refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ WithLp.ofLp y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) u := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  convert (hproj.mul hproj).sub_const ((w i) ^ 2) using 1
  ext v; simp [PiLp.single_apply, PiLp.inner_apply, smul_eq_mul]; ring

/-- Proposition 1(ii) coordinate bound for box constraints $u_i^2 - w_i^2 \le 0$ ($w_i > 0$):
$(\zeta_i^\star)^2 \le v_i^2 / (4 w_i^2)$ for every $(u^\star, \zeta^\star) \in \mathbb{K}$. -/
theorem box_dual_coord_sq_le {m : ℕ} {C : ConvexPolyControlConstraint m m}
    {w : Fin m → ℝ} (hbox : IsBoxConstraint C w) {v : EuclideanSpace ℝ (Fin m)}
    {uStar zetaStar : EuclideanSpace ℝ (Fin m)}
    (hkkt : (uStar, zetaStar) ∈ ControlKKTSet C v) (i : Fin m) :
    (WithLp.ofLp zetaStar i) ^ 2 ≤ (WithLp.ofLp v i) ^ 2 / (4 * (w i) ^ 2) := by
  rcases mem_controlKKTSet_iff.mp hkkt with ⟨_, _, hstat, hcomp⟩
  have hwi_pos : 0 < w i := hbox.1 i
  have hden_pos : 0 < 4 * (w i) ^ 2 := by positivity
  by_cases hzeta0 : WithLp.ofLp zetaStar i = 0
  · rw [hzeta0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  · have hc := hcomp i; rw [hbox.2 i uStar] at hc
    have hu_sq : (WithLp.ofLp uStar i) ^ 2 = (w i) ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hzeta0)
    rw [add_eq_zero_iff_neg_eq, neg_neg] at hstat
    have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin m) ↦ WithLp.ofLp z i) hstat
    have hcoord_eq : WithLp.ofLp v i = WithLp.ofLp zetaStar i * (2 * WithLp.ofLp uStar i) := by
      simpa [gradient_box_conPoly hbox, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.mem_univ] using hcoord
    rw [le_div_iff₀ hden_pos]
    calc (WithLp.ofLp zetaStar i) ^ 2 * (4 * (w i) ^ 2)
        = (WithLp.ofLp zetaStar i * (2 * WithLp.ofLp uStar i)) ^ 2 := by
            rw [mul_pow, mul_pow, hu_sq]; ring
      _ ≤ (WithLp.ofLp v i) ^ 2 := by rw [hcoord_eq]

/-- Proposition 1(ii) uniform bound: for a box $c_{u, i}(u) = u_i^2 - w_i^2 \le 0$ ($w_i > 0$),
there exists $M_\zeta \ge 0$ bounding $\|\zeta^\star\|$ over any compact locus $B$. -/
theorem exists_box_dual_uniform_bound {n m d k : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {C : ConvexPolyControlConstraint m m}
    {w : Fin m → ℝ} (hbox : IsBoxConstraint C w)
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))} (hB_comp : IsCompact B)
    (hLg_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      lieDerivControl sys (bParam p.2) p.1)) :
    ∃ M_ζ : ℝ, 0 ≤ M_ζ ∧ ∀ p ∈ B,
      ∀ (uStar zetaStar : EuclideanSpace ℝ (Fin m)),
        (uStar, zetaStar) ∈ ControlKKTSet C (lieDerivControl sys (bParam p.2) p.1) →
          ‖zetaStar‖ ≤ M_ζ := by
  obtain ⟨M_v, hMv_nn, hMv_le⟩ := exists_norm_sq_bound_on_compact hB_comp hLg_cont
  let M_sq : ℝ := ∑ i : Fin m, M_v / (4 * (w i) ^ 2)
  refine ⟨Real.sqrt M_sq, Real.sqrt_nonneg _, fun p hp uStar zetaStar hkkt ↦ ?_⟩
  let v := lieDerivControl sys (bParam p.2) p.1
  refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin m, ‖WithLp.ofLp zetaStar i‖ ^ 2
      = ∑ i : Fin m, (WithLp.ofLp zetaStar i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ i : Fin m, (WithLp.ofLp v i) ^ 2 / (4 * (w i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ box_dual_coord_sq_le hbox hkkt i
    _ ≤ ∑ i : Fin m, M_v / (4 * (w i) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_; have hwi : 0 < w i := hbox.1 i
          have hcoord_le : (WithLp.ofLp v i) ^ 2 ≤ M_v := by
            have hle_sum : (WithLp.ofLp v i) ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              have hmem := Finset.single_le_sum (f := fun j : Fin m ↦ ‖WithLp.ofLp v j‖ ^ 2)
                (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
              rwa [Real.norm_eq_abs, sq_abs] at hmem
            exact hle_sum.trans (hMv_le p hp)
          exact div_le_div_of_nonneg_right hcoord_le (by positivity)

/-! ### Proposition 1(iii): Ellipsoid Control Set -/

/-- Ellipsoid control constraint $c_u(u) = u^\top W u - 1 \le 0$ with $W \succ 0$. -/
@[expose] def IsEllipsoidConstraint {m : ℕ} (C : ConvexPolyControlConstraint m 1)
    (W : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  W.PosDef ∧ ∀ u : EuclideanSpace ℝ (Fin m),
    MvPolynomial.eval (WithLp.ofLp u) (C.conPoly 0) =
      dotProduct (WithLp.ofLp u) (Matrix.mulVec W (WithLp.ofLp u)) - 1

/-- Definitional unfolding of `IsEllipsoidConstraint`. -/
theorem isEllipsoidConstraint_def {m : ℕ} (C : ConvexPolyControlConstraint m 1)
    (W : Matrix (Fin m) (Fin m) ℝ) :
    IsEllipsoidConstraint C W = (W.PosDef ∧ ∀ u : EuclideanSpace ℝ (Fin m),
      MvPolynomial.eval (WithLp.ofLp u) (C.conPoly 0) =
        dotProduct (WithLp.ofLp u) (Matrix.mulVec W (WithLp.ofLp u)) - 1) := rfl

/-- Characterization of `IsEllipsoidConstraint`. -/
@[simp, grind =]
theorem isEllipsoidConstraint_iff {m : ℕ} {C : ConvexPolyControlConstraint m 1}
    {W : Matrix (Fin m) (Fin m) ℝ} :
    IsEllipsoidConstraint C W ↔ W.PosDef ∧ ∀ u : EuclideanSpace ℝ (Fin m),
      MvPolynomial.eval (WithLp.ofLp u) (C.conPoly 0) =
        dotProduct (WithLp.ofLp u) (Matrix.mulVec W (WithLp.ofLp u)) - 1 := Iff.rfl

private lemma gradient_ellipsoid_conPoly {m : ℕ} {C : ConvexPolyControlConstraint m 1}
    {W : Matrix (Fin m) (Fin m) ℝ} (hell : IsEllipsoidConstraint C W)
    (u : EuclideanSpace ℝ (Fin m)) :
    gradient (fun y : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp y) (C.conPoly 0))
      u = (2 : ℝ) • WithLp.toLp 2 (Matrix.mulVec W (WithLp.ofLp u)) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp y) (C.conPoly 0)) =
      fun y ↦ dotProduct (WithLp.ofLp y) (Matrix.mulVec W (WithLp.ofLp y)) - 1 := funext hell.2
  rw [heq]; refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
      ((2 : ℝ) • WithLp.toLp 2 (Matrix.mulVec W (WithLp.ofLp u)))
  have hsymm : Wᵀ = W := by simpa [Matrix.IsHermitian] using hell.1.isHermitian
  have hL_apply : ∀ h : EuclideanSpace ℝ (Fin m),
      L h = 2 * dotProduct (WithLp.ofLp u) (Matrix.mulVec W (WithLp.ofLp h)) := by
    intro h; simp only [L, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : WithLp.ofLp ((2 : ℝ) • WithLp.toLp 2 (Matrix.mulVec W (WithLp.ofLp u))) i =
        2 * ∑ j : Fin m, W i j * WithLp.ofLp u j := rfl
    rw [h2, RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hWij : W j i = W i j := congr_fun (congr_fun hsymm i) j
    rw [hWij]; ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hquad_diff : ∀ h : EuclideanSpace ℝ (Fin m),
      (dotProduct (WithLp.ofLp (u + h)) (Matrix.mulVec W (WithLp.ofLp (u + h))) - 1) -
        (dotProduct (WithLp.ofLp u) (Matrix.mulVec W (WithLp.ofLp u)) - 1) - L h =
      dotProduct (WithLp.ofLp h) (Matrix.mulVec W (WithLp.ofLp h)) := by
    intro h
    have hadd : WithLp.ofLp (u + h) = WithLp.ofLp u + WithLp.ofLp h := rfl
    rw [hL_apply h, hadd, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have hcross : dotProduct (WithLp.ofLp h) (Matrix.mulVec W (WithLp.ofLp u)) =
        dotProduct (WithLp.ofLp u) (Matrix.mulVec W (WithLp.ofLp h)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hWij : W j i = W i j := congr_fun (congr_fun hsymm i) j
      rw [hWij]; ring
    linarith
  have hbig : (fun h : EuclideanSpace ℝ (Fin m) ↦
      dotProduct (WithLp.ofLp h) (Matrix.mulVec W (WithLp.ofLp h))) =O[𝓝 0]
      (fun h : EuclideanSpace ℝ (Fin m) ↦ ‖h‖ ^ 2) := by
    let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (Matrix.toEuclideanLin W).toContinuousLinearMap
    refine Asymptotics.IsBigO.of_bound ‖B‖ ?_; filter_upwards with h
    have hdot : dotProduct (WithLp.ofLp h) (Matrix.mulVec W (WithLp.ofLp h)) = inner ℝ h (B h) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    rw [hdot, Real.norm_eq_abs]
    calc |inner ℝ h (B h)| ≤ ‖h‖ * ‖B h‖ := abs_real_inner_le_norm h (B h)
      _ ≤ ‖h‖ * (‖B‖ * ‖h‖) := mul_le_mul_of_nonneg_left (B.le_opNorm h) (norm_nonneg h)
      _ = ‖B‖ * ‖‖h‖ ^ 2‖ := by rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]; ring
  have hlittle_norm : (fun h : EuclideanSpace ℝ (Fin m) ↦ ‖h‖ ^ 2) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ (Fin m) ↦ ‖h‖) := by
    rw [Asymptotics.isLittleO_iff_tendsto'
      (Filter.Eventually.of_forall fun (h : EuclideanSpace ℝ (Fin m)) (hh : ‖h‖ = 0) ↦
        by simp [hh])]
    have hcont : Tendsto (fun h : EuclideanSpace ℝ (Fin m) ↦ ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin m))
    refine hcont.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    by_cases hh : ‖h‖ = 0; · simp [hh]
    · field_simp [hh]
  refine (hbig.trans_isLittleO (Asymptotics.isLittleO_norm_right.mp hlittle_norm)).congr'
    (Filter.Eventually.of_forall fun h ↦ (hquad_diff h).symm)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Proposition 1(iii) bound: for $c_u(u) = u^\top W u - 1 \le 0$ ($W \succ 0$), $\zeta^\star = 0$
when $m = 0$ and $\|\zeta^\star\|^2 \le \|v\|^2 / (4 \lambda_{\min}(W))$ when $0 < m$. -/
theorem ellipsoid_dual_sq_le {m : ℕ} {C : ConvexPolyControlConstraint m 1}
    {W : Matrix (Fin m) (Fin m) ℝ} (hell : IsEllipsoidConstraint C W)
    {v : EuclideanSpace ℝ (Fin m)}
    {uStar : EuclideanSpace ℝ (Fin m)} {zetaStar : EuclideanSpace ℝ (Fin 1)}
    (hkkt : (uStar, zetaStar) ∈ ControlKKTSet C v) :
    (m = 0 ∧ zetaStar = 0) ∨
      (∃ (hm : 0 < m),
        have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        ‖zetaStar‖ ^ 2 ≤ ‖v‖ ^ 2 / (4 * minEigenvalue hell.1.isHermitian)) := by
  rcases mem_controlKKTSet_iff.mp hkkt with ⟨_, _, hstat, hcomp⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine Or.inl ⟨rfl, ?_⟩; have hu0 : uStar = 0 := Subsingleton.elim uStar 0
    have hc := hcomp 0; rw [hell.2 uStar, hu0] at hc
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, zero_sub, mul_neg, mul_one,
      neg_eq_zero] at hc
    ext i; fin_cases i; exact hc
  · refine Or.inr ⟨hm, ?_⟩; let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hlam_pos : 0 < minEigenvalue hell.1.isHermitian := minEigenvalue_pos hell.1
    have hden_pos : 0 < 4 * minEigenvalue hell.1.isHermitian := mul_pos (by norm_num) hlam_pos
    rw [show ‖zetaStar‖ ^ 2 = (WithLp.ofLp zetaStar 0) ^ 2 by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]]
    by_cases hzeta0 : WithLp.ofLp zetaStar 0 = 0
    · rw [hzeta0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · have hc := hcomp 0; rw [hell.2 uStar] at hc
      have hquad1 : dotProduct (WithLp.ofLp uStar) (Matrix.mulVec W (WithLp.ofLp uStar)) = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hzeta0)
      rw [add_eq_zero_iff_neg_eq, neg_neg] at hstat
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        gradient_ellipsoid_conPoly hell] at hstat
      have hv_norm_sq : ‖v‖ ^ 2 = 4 * (WithLp.ofLp zetaStar 0) ^ 2 *
          ‖WithLp.toLp 2 (Matrix.mulVec W (WithLp.ofLp uStar))‖ ^ 2 := by
        rw [hstat, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hop := minEigenvalue_mul_quadForm_le_norm_mulVec_sq hell.1 uStar
      rw [hquad1, mul_one] at hop
      have hop2 : 4 * (WithLp.ofLp zetaStar 0) ^ 2 * minEigenvalue hell.1.isHermitian ≤
          4 * (WithLp.ofLp zetaStar 0) ^ 2 *
            ‖WithLp.toLp 2 (Matrix.mulVec W (WithLp.ofLp uStar))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hop (mul_nonneg (by norm_num) (sq_nonneg _))
      rw [le_div_iff₀ hden_pos, hv_norm_sq]; linarith

/-- Proposition 1(iii) uniform bound: for $c_u(u) = u^\top W u - 1 \le 0$ ($W \succ 0$),
there exists $M_\zeta \ge 0$ bounding $\|\zeta^\star\|$ over any compact locus $B$. -/
theorem exists_ellipsoid_dual_uniform_bound {n m d k : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {C : ConvexPolyControlConstraint m 1}
    {W : Matrix (Fin m) (Fin m) ℝ} (hell : IsEllipsoidConstraint C W)
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))} (hB_comp : IsCompact B)
    (hLg_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      lieDerivControl sys (bParam p.2) p.1)) :
    ∃ M_ζ : ℝ, 0 ≤ M_ζ ∧ ∀ p ∈ B,
      ∀ (uStar : EuclideanSpace ℝ (Fin m)) (zetaStar : EuclideanSpace ℝ (Fin 1)),
        (uStar, zetaStar) ∈ ControlKKTSet C (lieDerivControl sys (bParam p.2) p.1) →
          ‖zetaStar‖ ≤ M_ζ := by
  obtain ⟨M_v, hMv_nn, hMv_le⟩ := exists_norm_sq_bound_on_compact hB_comp hLg_cont
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, le_rfl, fun p _ uStar zetaStar hkkt ↦ ?_⟩
    rcases ellipsoid_dual_sq_le hell hkkt with ⟨_, rfl⟩ | ⟨hm0, _⟩
    · simp
    · omega
  · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hlam_pos : 0 < minEigenvalue hell.1.isHermitian := minEigenvalue_pos hell.1
    have hden_pos : 0 < 4 * minEigenvalue hell.1.isHermitian := mul_pos (by norm_num) hlam_pos
    refine ⟨Real.sqrt (M_v / (4 * minEigenvalue hell.1.isHermitian)),
      Real.sqrt_nonneg _, fun p hp uStar zetaStar hkkt ↦ ?_⟩
    refine Real.le_sqrt_of_sq_le ?_
    rcases ellipsoid_dual_sq_le hell hkkt with ⟨hm0, _⟩ | ⟨_, hbound⟩
    · omega
    · exact hbound.trans (div_le_div_of_nonneg_right (hMv_le p hp) hden_pos.le)

end BoundedDual

end Papers.arxiv_2303_10081
