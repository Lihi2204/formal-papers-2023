module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_06265.RollExtraction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EKF Observer Dynamics, Covariance Tuning, and Appendix A.1 Stability Analysis

Lean 4 formalization of the Extended Kalman Filter (EKF) state-space model, noise-shaping matrix
decomposition, Remark 2 positive definiteness, Section 4.2 measurement and process covariance
tuning, Appendix A.1(a) Uniform Complete Observability (UCO) algebraic coercivity, Appendix
A.1(c) non-equilibrium analysis at $\hat{q} = 0$, and Appendix A.1(d) roll angle error bound from
Nicola Mimmo and Matteo Zanzi, *High-Performance Motorbike Lean Angle Estimation*
(`arXiv:2302.06265`), proved unconditionally under standard Lean axioms.

## Main declarations

- **Section 2 observer & EKF equations**:
  `Papers.«arxiv-2302.06265».observerDrift`, `Papers.«arxiv-2302.06265».observerJacobian`,
  `Papers.«arxiv-2302.06265».hasFDerivAt_observerDrift`,
  `Papers.«arxiv-2302.06265».observerNoiseMatrix1`,
  `Papers.«arxiv-2302.06265».observerNoiseMatrix2`,
  `Papers.«arxiv-2302.06265».observerNoiseMatrix3`,
  `Papers.«arxiv-2302.06265».observerNoiseMatrix`,
  `Papers.«arxiv-2302.06265».observerOutputMatrix`,
  `Papers.«arxiv-2302.06265».riccatiRhs`, `Papers.«arxiv-2302.06265».ekfRhs`.
- **Remark 2 & Section 4.2 EKF covariance tuning**:
  `Papers.«arxiv-2302.06265».observerNoiseMatrix_quadForm_pos`,
  `Papers.«arxiv-2302.06265».singular_quatKinMat_mul_cov`,
  `Papers.«arxiv-2302.06265».tunedMeasCov`, `Papers.«arxiv-2302.06265».tunedMeasCov_quadForm_ge`,
  `Papers.«arxiv-2302.06265».tunedMeasCov_quadForm_le`,
  `Papers.«arxiv-2302.06265».tunedProcCov`, `Papers.«arxiv-2302.06265».tunedProcCov_quadForm_pos`.
- **Appendix A.1(a), A.1(c), A.1(d), and Theorem 1 roll angle error bound**:
  `Papers.«arxiv-2302.06265».ucoObsVec`, `Papers.«arxiv-2302.06265».ucoObsVec_norm_sq_ge`,
  `Papers.«arxiv-2302.06265».observerJacobian_at_zero_quat`,
  `Papers.«arxiv-2302.06265».ekfRhs_zero_quat_snd`,
  `Papers.«arxiv-2302.06265».ekfRhs_zero_quat_singular_of_eq_zero`,
  `Papers.«arxiv-2302.06265».riccatiBlock22_escape_singular`,
  `Papers.«arxiv-2302.06265».rollError_bound_of_quatError_bound`.

## Source correspondence

- Section 2 (`\label{eq:f}`–`\label{eq:hatphi}`, Remark 2, lines 223–330): `observerDrift`,
  `observerJacobian`, `hasFDerivAt_observerDrift`, `observerNoiseMatrix1`, `observerNoiseMatrix2`,
  `observerNoiseMatrix3`, `observerNoiseMatrix`, `observerOutputMatrix`, `riccatiRhs`, `ekfRhs`,
  `observerNoiseMatrix_quadForm_pos`.
- Section 4.2 (`\label{sec:EKFTuning}`, `\label{eq:Rnu}`, lines 863–889):
  `singular_quatKinMat_mul_cov`, `tunedMeasCov`, `tunedMeasCov_quadForm_ge`,
  `tunedMeasCov_quadForm_le`, `tunedProcCov`, `tunedProcCov_quadForm_pos`.
- Section 2 Assumption 4 (`\label{hyp:Pitch}`, line 372), Theorem 1 (`\label{Theorem:DREBounds}`,
  lines 385–392), and Appendix A.1 (`\label{sec:ProofOfTheorem1}`, lines 1236–1271):
  `ucoObsVec`, `ucoObsVec_norm_sq_ge`, `observerJacobian_at_zero_quat`, `ekfRhs_zero_quat_snd`,
  `ekfRhs_zero_quat_singular_of_eq_zero`, `riccatiBlock22_escape_singular`,
  `rollError_bound_of_quatError_bound`.

## Formalization Notes

- Section 2 Remark 2 (line 313): $w_2$ is typeset as $w_2 \in \mathbb{R}$, whereas $g(x)$ has
  $3 + 4 + 3 + 2 = 12$ columns matching $Q \in \mathbb{R}^{12 \times 12}$ (line 283) and the
  block-diagonal covariance $Q = \mathtt{blkdiag}(\mathrm{E}[w_b w_b^\top], \epsilon I_4,
  \mathrm{E}[w_\nu w_\nu^\top] + \mathrm{E}[z_g z_g^\top], \beta_Q^2 I_2)$ (line 878);
  `observerNoiseMatrix` uses the intended 12-dimensional noise index
  `(Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)`.
- Appendix A.1(d) (line 1271): the Jacobian row norm bound is stated as
  $\sqrt{2} / (2 \cos \bar{\theta})$ rather than the true local Lipschitz constant
  $3 \pi / \cos \bar{\theta}$ (gradient norm $2 / \cos \theta$);
  `rollError_bound_of_quatError_bound` uses the repaired bound from `RollExtraction.lean`.
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix

/-! ### Section 2 observer state-space model and EKF equations -/

/-- Observer drift vector field $f(x, t) = \mathtt{col}(0, M(q)(y_g - \bar{b}_g))$ on the
7-dimensional state $x = \mathtt{col}(\bar{b}_g, q) : \mathrm{Fin}\,3 \oplus \mathrm{Fin}\,4 \to
\mathbb{R}$. -/
def observerDrift (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ) : Fin 3 ⊕ Fin 4 → ℝ :=
  Sum.elim (0 : Fin 3 → ℝ)
    (fun i => (quatKinMat (x ∘ Sum.inr) *ᵥ (yg - x ∘ Sum.inl)) i)

theorem observerDrift_def (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ) :
    observerDrift yg x =
      Sum.elim (0 : Fin 3 → ℝ)
        (fun i => (quatKinMat (x ∘ Sum.inr) *ᵥ (yg - x ∘ Sum.inl)) i) := by
  unfold observerDrift; rfl

@[simp]
theorem observerDrift_inl (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ) (i : Fin 3) :
    observerDrift yg x (Sum.inl i) = 0 := by
  unfold observerDrift; rfl

@[simp]
theorem observerDrift_inr (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ) (i : Fin 4) :
    observerDrift yg x (Sum.inr i) = (quatKinMat (x ∘ Sum.inr) *ᵥ (yg - x ∘ Sum.inl)) i := by
  unfold observerDrift; rfl

/-- State Jacobian $A(x, t) = \partial f(x, t) / \partial x = \begin{bmatrix} 0 & 0 \\ -M(q) &
\Omega(y_g - \bar{b}_g) \end{bmatrix}$ of `observerDrift`. -/
def observerJacobian (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ) :
    Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks 0 0 (-quatKinMat (x ∘ Sum.inr)) (omegaQuatMat (yg - x ∘ Sum.inl))

theorem observerJacobian_def (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ) :
    observerJacobian yg x =
      Matrix.fromBlocks 0 0 (-quatKinMat (x ∘ Sum.inr)) (omegaQuatMat (yg - x ∘ Sum.inl)) := by
  unfold observerJacobian; rfl

@[simp]
theorem observerJacobian_apply₁₁ (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ) (i j : Fin 3) :
    observerJacobian yg x (Sum.inl i) (Sum.inl j) = 0 := by
  unfold observerJacobian; rfl

@[simp]
theorem observerJacobian_apply₁₂ (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ)
    (i : Fin 3) (j : Fin 4) :
    observerJacobian yg x (Sum.inl i) (Sum.inr j) = 0 := by
  unfold observerJacobian; rfl

@[simp]
theorem observerJacobian_apply₂₁ (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ)
    (i : Fin 4) (j : Fin 3) :
    observerJacobian yg x (Sum.inr i) (Sum.inl j) = -quatKinMat (x ∘ Sum.inr) i j := by
  unfold observerJacobian; rfl

@[simp]
theorem observerJacobian_apply₂₂ (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ) (i j : Fin 4) :
    observerJacobian yg x (Sum.inr i) (Sum.inr j) = omegaQuatMat (yg - x ∘ Sum.inl) i j := by
  unfold observerJacobian; rfl

/-- Exact Fréchet differentiability of the observer drift $f(\cdot, t)$ with derivative
$A(x, t) = \partial f / \partial x$. -/
theorem hasFDerivAt_observerDrift (yg : Fin 3 → ℝ) (x : Fin 3 ⊕ Fin 4 → ℝ) :
    HasFDerivAt (observerDrift yg)
      (Matrix.toLin' (observerJacobian yg x)).toContinuousLinearMap x := by
  let pr : (Fin 3 ⊕ Fin 4) → (Fin 3 ⊕ Fin 4 → ℝ) →L[ℝ] ℝ := fun k => ContinuousLinearMap.proj k
  let term (r : Fin 4) (j : Fin 3) : (Fin 3 ⊕ Fin 4 → ℝ) →L[ℝ] ℝ :=
    x (Sum.inr r) • (0 - pr (Sum.inl j)) + (yg j - x (Sum.inl j)) • pr (Sum.inr r)
  have hp : ∀ k, HasFDerivAt (fun z : Fin 3 ⊕ Fin 4 → ℝ => z k) (pr k) x :=
    fun k => (pr k).hasFDerivAt
  have hprod : ∀ (r : Fin 4) (j : Fin 3),
      HasFDerivAt (fun z : Fin 3 ⊕ Fin 4 → ℝ => z (Sum.inr r) * (yg j - z (Sum.inl j)))
        (term r j) x :=
    fun r j => (hp (Sum.inr r)).mul ((hasFDerivAt_const (yg j) x).sub (hp (Sum.inl j)))
  have hfun : observerDrift yg = fun z idx =>
      Sum.elim (0 : Fin 3 → ℝ)
        (fun i => (quatKinMat (z ∘ Sum.inr) *ᵥ (yg - z ∘ Sum.inl)) i) idx :=
    funext fun z => observerDrift_def yg z
  let D : (Fin 3 ⊕ Fin 4) → (Fin 3 ⊕ Fin 4 → ℝ) →L[ℝ] ℝ :=
    Sum.elim (fun _ => 0)
      (![((2 : ℝ)⁻¹) • (-term 1 0 - term 2 1 - term 3 2),
        ((2 : ℝ)⁻¹) • (term 0 0 - term 3 1 + term 2 2),
        ((2 : ℝ)⁻¹) • (term 3 0 + term 0 1 - term 1 2),
        ((2 : ℝ)⁻¹) • (-term 2 0 + term 1 1 + term 0 2)])
  have hpi : HasFDerivAt (fun z idx =>
      Sum.elim (0 : Fin 3 → ℝ)
        (fun i => (quatKinMat (z ∘ Sum.inr) *ᵥ (yg - z ∘ Sum.inl)) i) idx)
      (ContinuousLinearMap.pi D) x := by
    rw [hasFDerivAt_pi]
    intro idx
    rcases idx with i | i
    · exact hasFDerivAt_const (0 : ℝ) x
    · fin_cases i
      · refine ((((hprod 1 0).neg.sub (hprod 2 1)).sub (hprod 3 2)).const_smul ((2 : ℝ)⁻¹))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, quatKinMat_apply]; ring
      · refine ((((hprod 0 0).sub (hprod 3 1)).add (hprod 2 2)).const_smul ((2 : ℝ)⁻¹))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, quatKinMat_apply]; ring
      · refine ((((hprod 3 0).add (hprod 0 1)).sub (hprod 1 2)).const_smul ((2 : ℝ)⁻¹))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, quatKinMat_apply]; ring
      · refine ((((hprod 2 0).neg.add (hprod 1 1)).add (hprod 0 2)).const_smul ((2 : ℝ)⁻¹))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, quatKinMat_apply]; ring
  rw [hfun]
  refine hpi.congr_fderiv ?_
  ext dx idx
  rcases idx with i | i
  · simp [D, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  · fin_cases i <;>
      simp [D, term, pr, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_four, quatKinMat_apply, omegaQuatMat_apply] <;>
      ring

/-- First process-noise matrix contribution $g_1(x)$ of Remark 2 arising from linearization of
$\dot{q} = M(q)(y_g - \nu_g)$ with respect to $\nu_g$. -/
def observerNoiseMatrix1 (x : Fin 3 ⊕ Fin 4 → ℝ) :
    Matrix (Fin 3 ⊕ Fin 4) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.of fun i => Sum.elim (-quatKinMat (x ∘ Sum.inr) i) 0)

theorem observerNoiseMatrix1_def (x : Fin 3 ⊕ Fin 4 → ℝ) :
    observerNoiseMatrix1 x =
      Matrix.fromBlocks 0 0 0 (Matrix.of fun i => Sum.elim (-quatKinMat (x ∘ Sum.inr) i) 0) := by
  unfold observerNoiseMatrix1; rfl

@[simp]
theorem observerNoiseMatrix1_apply_inl (x : Fin 3 ⊕ Fin 4 → ℝ)
    (idx : Fin 3 ⊕ Fin 4) (j : Fin 3 ⊕ Fin 4) :
    observerNoiseMatrix1 x idx (Sum.inl j) = 0 := by
  unfold observerNoiseMatrix1
  rcases idx with i | i <;> rfl

/-- Second process-noise matrix contribution $g_2(x) = [I_7 \;\; 0]$ of Remark 2 ensuring
$g(\hat{x}) Q g^\top(\hat{x}) \succ 0$ for every $\hat{x} \in \mathbb{R}^7$. -/
def observerNoiseMatrix2 (_x : Fin 3 ⊕ Fin 4 → ℝ) :
    Matrix (Fin 3 ⊕ Fin 4) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ :=
  Matrix.fromBlocks (Matrix.of fun i => Sum.elim ((1 : Matrix (Fin 3) (Fin 3) ℝ) i) 0) 0
    (Matrix.of fun i => Sum.elim 0 ((1 : Matrix (Fin 4) (Fin 4) ℝ) i)) 0

theorem observerNoiseMatrix2_def (x : Fin 3 ⊕ Fin 4 → ℝ) :
    observerNoiseMatrix2 x =
      Matrix.fromBlocks (Matrix.of fun i => Sum.elim ((1 : Matrix (Fin 3) (Fin 3) ℝ) i) 0) 0
        (Matrix.of fun i => Sum.elim 0 ((1 : Matrix (Fin 4) (Fin 4) ℝ) i)) 0 := by
  unfold observerNoiseMatrix2; rfl

@[simp] theorem observerNoiseMatrix2_apply_inl (x : Fin 3 ⊕ Fin 4 → ℝ) (idx j : Fin 3 ⊕ Fin 4) :
    observerNoiseMatrix2 x idx (Sum.inl j) =
      (1 : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ) idx j := by
  unfold observerNoiseMatrix2
  rcases idx with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-- Third process-noise matrix contribution $g_3(x)$ of Remark 2 improving conditioning near unit
quaternion norm $\|\hat{q}\| \approx 1$. -/
def observerNoiseMatrix3 (x : Fin 3 ⊕ Fin 4 → ℝ) :
    Matrix (Fin 3 ⊕ Fin 4) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.of fun i => Sum.elim 0 (fun (_ : Fin 2) => (x ∘ Sum.inr) i))

theorem observerNoiseMatrix3_def (x : Fin 3 ⊕ Fin 4 → ℝ) :
    observerNoiseMatrix3 x =
      Matrix.fromBlocks 0 0 0
        (Matrix.of fun i => Sum.elim 0 (fun (_ : Fin 2) => (x ∘ Sum.inr) i)) := by
  unfold observerNoiseMatrix3; rfl

@[simp] theorem observerNoiseMatrix3_apply_inl (x : Fin 3 ⊕ Fin 4 → ℝ)
    (idx : Fin 3 ⊕ Fin 4) (j : Fin 3 ⊕ Fin 4) :
    observerNoiseMatrix3 x idx (Sum.inl j) = 0 := by
  unfold observerNoiseMatrix3; rcases idx with i | i <;> rfl

/-- Total process-noise shaping matrix $g(x) = g_1(x) + g_2(x) + g_3(x)$ of Remark 2. -/
def observerNoiseMatrix (x : Fin 3 ⊕ Fin 4 → ℝ) :
    Matrix (Fin 3 ⊕ Fin 4) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ :=
  observerNoiseMatrix1 x + observerNoiseMatrix2 x + observerNoiseMatrix3 x

theorem observerNoiseMatrix_def (x : Fin 3 ⊕ Fin 4 → ℝ) :
    observerNoiseMatrix x =
      observerNoiseMatrix1 x + observerNoiseMatrix2 x + observerNoiseMatrix3 x := by
  unfold observerNoiseMatrix; rfl

@[simp] theorem observerNoiseMatrix_apply_inl (x : Fin 3 ⊕ Fin 4 → ℝ) (idx j : Fin 3 ⊕ Fin 4) :
    observerNoiseMatrix x idx (Sum.inl j) =
      (1 : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ) idx j := by
  simp [observerNoiseMatrix_def]

/-- Linear quaternion measurement output matrix $H = [0 \;\; I_4]$ ($H = \mathrm{fromBlocks}\,0\,1$)
extracting $\hat{q} = H\hat{x}$. -/
def observerOutputMatrix : Matrix (Fin 4) (Fin 3 ⊕ Fin 4) ℝ :=
  Matrix.of fun i => Sum.elim 0 ((1 : Matrix (Fin 4) (Fin 4) ℝ) i)

theorem observerOutputMatrix_def :
    observerOutputMatrix = Matrix.of fun i => Sum.elim 0 ((1 : Matrix (Fin 4) (Fin 4) ℝ) i) := by
  unfold observerOutputMatrix; rfl

@[simp] theorem observerOutputMatrix_apply_inl (i : Fin 4) (j : Fin 3) :
    observerOutputMatrix i (Sum.inl j) = 0 := by
  unfold observerOutputMatrix; rfl

@[simp] theorem observerOutputMatrix_apply_inr (i j : Fin 4) :
    observerOutputMatrix i (Sum.inr j) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  unfold observerOutputMatrix; rfl

@[simp] theorem observerOutputMatrix_mulVec (x : Fin 3 ⊕ Fin 4 → ℝ) :
    observerOutputMatrix *ᵥ x = x ∘ Sum.inr := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Right-hand side of the differential Riccati equation `\eqref{eq:DRE_CF}` for the information
matrix $S(t)$. -/
def riccatiRhs (yg : Fin 3 → ℝ) (lam : ℝ)
    (Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ)
    (Rinv : Matrix (Fin 4) (Fin 4) ℝ) (xHat : Fin 3 ⊕ Fin 4 → ℝ)
    (S : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ) :
    Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ :=
  -(S * observerJacobian yg xHat) - (observerJacobian yg xHat)ᵀ * S -
    lam • (S * observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ * S) +
    observerOutputMatrixᵀ * Rinv * observerOutputMatrix

theorem riccatiRhs_def (yg : Fin 3 → ℝ) (lam : ℝ)
    (Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ)
    (Rinv : Matrix (Fin 4) (Fin 4) ℝ) (xHat : Fin 3 ⊕ Fin 4 → ℝ)
    (S : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ) :
    riccatiRhs yg lam Q Rinv xHat S =
      -(S * observerJacobian yg xHat) - (observerJacobian yg xHat)ᵀ * S -
        lam • (S * observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ * S) +
        observerOutputMatrixᵀ * Rinv * observerOutputMatrix := by
  unfold riccatiRhs; rfl

/-- Right-hand side of the Extended Kalman Filter state equation `\eqref{eq:EKF_CF}` written in
terms of $P = S^{-1}$ and $R^{-1}$. -/
def ekfRhs (yg : Fin 3 → ℝ) (q1 : Fin 4 → ℝ)
    (P : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ)
    (Rinv : Matrix (Fin 4) (Fin 4) ℝ) (xHat : Fin 3 ⊕ Fin 4 → ℝ) :
    Fin 3 ⊕ Fin 4 → ℝ :=
  observerDrift yg xHat +
    (P * observerOutputMatrixᵀ * Rinv) *ᵥ (q1 - observerOutputMatrix *ᵥ xHat)

theorem ekfRhs_def (yg : Fin 3 → ℝ) (q1 : Fin 4 → ℝ)
    (P : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ)
    (Rinv : Matrix (Fin 4) (Fin 4) ℝ) (xHat : Fin 3 ⊕ Fin 4 → ℝ) :
    ekfRhs yg q1 P Rinv xHat =
      observerDrift yg xHat +
        (P * observerOutputMatrixᵀ * Rinv) *ᵥ (q1 - observerOutputMatrix *ᵥ xHat) := by
  unfold ekfRhs; rfl

/-! ### Remark 2 positive definiteness of $g(\hat{x}) Q g^\top(\hat{x})$ -/

/-- Remark 2: because the left $7 \times 7$ block of $g(\hat{x})$ equals $I_7$, the first
`Fin 3 ⊕ Fin 4` block of $g^\top(\hat{x}) v$ equals $v$, so $g(\hat{x}) Q g^\top(\hat{x}) \succ 0$
for every $\hat{x} \in \mathbb{R}^7$ whenever $Q \succ 0$. -/
theorem observerNoiseMatrix_quadForm_pos
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hQ : ∀ u, u ≠ 0 → 0 < u ⬝ᵥ (Q *ᵥ u))
    (xHat : Fin 3 ⊕ Fin 4 → ℝ) {v : Fin 3 ⊕ Fin 4 → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ ((observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) *ᵥ v) := by
  let w := (observerNoiseMatrix xHat)ᵀ *ᵥ v
  have hw_inl : ∀ idx : Fin 3 ⊕ Fin 4, w (Sum.inl idx) = v idx := fun idx => by
    simp [w, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hw_ne : w ≠ 0 := fun hw0 => hv (funext fun idx => by
    rw [← hw_inl idx, hw0]; rfl)
  have hquad : v ⬝ᵥ ((observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) *ᵥ v) =
      w ⬝ᵥ (Q *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hquad]
  exact hQ w hw_ne

/-! ### Section 4.2 EKF covariance tuning -/

/-- The unregularized quaternion measurement covariance $M(q_1) \bar{R}_\Theta M^\top(q_1)$ is
singular with null vector $q_1$. -/
theorem singular_quatKinMat_mul_cov (q1 : Fin 4 → ℝ) (RBar : Matrix (Fin 3) (Fin 3) ℝ) :
    (quatKinMat q1 * RBar * (quatKinMat q1)ᵀ) *ᵥ q1 = 0 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, quatKinMat_transpose_mulVec_self,
    Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Regularized measurement covariance matrix
$R(t) = \beta_R^2 q_1 q_1^\top + M(q_1) \bar{R}_\Theta M^\top(q_1)$ of `\eqref{eq:Rnu}`. -/
def tunedMeasCov (betaR : ℝ) (q1 : Fin 4 → ℝ) (RBar : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (betaR ^ 2) • Matrix.vecMulVec q1 q1 + quatKinMat q1 * RBar * (quatKinMat q1)ᵀ

theorem tunedMeasCov_def (betaR : ℝ) (q1 : Fin 4 → ℝ) (RBar : Matrix (Fin 3) (Fin 3) ℝ) :
    tunedMeasCov betaR q1 RBar =
      (betaR ^ 2) • Matrix.vecMulVec q1 q1 + quatKinMat q1 * RBar * (quatKinMat q1)ᵀ := by
  unfold tunedMeasCov; rfl

/-- Uniform positive definiteness of the regularized measurement covariance `tunedMeasCov`:
when $\|q_1\|_2 = 1$, $\beta_R > 0$, and $\bar{R}_\Theta \succeq \mu_R I_3$ ($\mu_R > 0$),
$R(t) \succeq \min(\beta_R^2, \mu_R / 4) I_4$. -/
theorem tunedMeasCov_quadForm_ge {betaR μR : ℝ} {q1 : Fin 4 → ℝ} {RBar : Matrix (Fin 3) (Fin 3) ℝ}
    (hq1 : q1 ⬝ᵥ q1 = 1) (hbetaR : 0 < betaR) (hμR : 0 < μR)
    (hRBar : ∀ u : Fin 3 → ℝ, μR * (u ⬝ᵥ u) ≤ u ⬝ᵥ (RBar *ᵥ u)) (w : Fin 4 → ℝ) :
    0 < min (betaR ^ 2) (μR / 4) ∧
      min (betaR ^ 2) (μR / 4) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (tunedMeasCov betaR q1 RBar *ᵥ w) := by
  let u : Fin 3 → ℝ := (quatKinMat q1)ᵀ *ᵥ w
  have hu_dot : u ⬝ᵥ u = (1 / 4 : ℝ) * (w ⬝ᵥ w - (q1 ⬝ᵥ w) ^ 2) := by
    have h1 : u ⬝ᵥ u = w ⬝ᵥ ((quatKinMat q1 * (quatKinMat q1)ᵀ) *ᵥ w) := by
      calc u ⬝ᵥ ((quatKinMat q1)ᵀ *ᵥ w)
          = (u ᵥ* (quatKinMat q1)ᵀ) ⬝ᵥ w := Matrix.dotProduct_mulVec u (quatKinMat q1)ᵀ w
        _ = ((quatKinMat q1)ᵀᵀ *ᵥ u) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
        _ = (quatKinMat q1 *ᵥ u) ⬝ᵥ w := by rw [Matrix.transpose_transpose]
        _ = w ⬝ᵥ (quatKinMat q1 *ᵥ u) := dotProduct_comm _ _
        _ = w ⬝ᵥ ((quatKinMat q1 * (quatKinMat q1)ᵀ) *ᵥ w) := by
            dsimp [u]; rw [Matrix.mulVec_mulVec]
    rw [h1, quatKinMat_mul_transpose, hq1, one_smul, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, smul_eq_mul]
    have hv : w ⬝ᵥ (Matrix.vecMulVec q1 q1 *ᵥ w) = (q1 ⬝ᵥ w) ^ 2 := by
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_four]
      ring
    rw [hv]
  have h1 : w ⬝ᵥ (((betaR ^ 2) • Matrix.vecMulVec q1 q1) *ᵥ w) = betaR ^ 2 * (q1 ⬝ᵥ w) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hv : w ⬝ᵥ (Matrix.vecMulVec q1 q1 *ᵥ w) = (q1 ⬝ᵥ w) ^ 2 := by
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_four]
      ring
    rw [hv]
  have h2 : (μR / 4) * (w ⬝ᵥ w - (q1 ⬝ᵥ w) ^ 2) ≤
      w ⬝ᵥ ((quatKinMat q1 * RBar * (quatKinMat q1)ᵀ) *ᵥ w) := by
    have hquad : w ⬝ᵥ ((quatKinMat q1 * RBar * (quatKinMat q1)ᵀ) *ᵥ w) = u ⬝ᵥ (RBar *ᵥ u) := by
      dsimp [u]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hquad]
    have hR := hRBar u
    rw [hu_dot] at hR
    linarith
  have hsplit : w ⬝ᵥ (tunedMeasCov betaR q1 RBar *ᵥ w) =
      w ⬝ᵥ (((betaR ^ 2) • Matrix.vecMulVec q1 q1) *ᵥ w) +
        w ⬝ᵥ ((quatKinMat q1 * RBar * (quatKinMat q1)ᵀ) *ᵥ w) := by
    rw [tunedMeasCov_def, Matrix.add_mulVec, dotProduct_add]
  have hnonneg_perp : 0 ≤ w ⬝ᵥ w - (q1 ⬝ᵥ w) ^ 2 := by
    have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    linarith [hu_dot]
  have hmin1 : min (betaR ^ 2) (μR / 4) * (q1 ⬝ᵥ w) ^ 2 ≤ betaR ^ 2 * (q1 ⬝ᵥ w) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hmin2 : min (betaR ^ 2) (μR / 4) * (w ⬝ᵥ w - (q1 ⬝ᵥ w) ^ 2) ≤
      (μR / 4) * (w ⬝ᵥ w - (q1 ⬝ᵥ w) ^ 2) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hnonneg_perp
  refine ⟨lt_min (sq_pos_of_pos hbetaR) (by positivity), ?_⟩
  linarith [hsplit, h1, h2, hmin1, hmin2]

/-- Uniform quadratic-form upper bound on the regularized measurement covariance `tunedMeasCov`:
when $\|q_1\|_2 = 1$ and $\bar{R}_\Theta \preceq \overline{\mu}_R I_3$,
$R(t) \preceq \max(\beta_R^2, \overline{\mu}_R / 4) I_4$, complementing
`tunedMeasCov_quadForm_ge`. -/
theorem tunedMeasCov_quadForm_le {betaR μRMax : ℝ} {q1 : Fin 4 → ℝ}
    {RBar : Matrix (Fin 3) (Fin 3) ℝ}
    (hq1 : q1 ⬝ᵥ q1 = 1)
    (hRBar : ∀ u : Fin 3 → ℝ, u ⬝ᵥ (RBar *ᵥ u) ≤ μRMax * (u ⬝ᵥ u)) (w : Fin 4 → ℝ) :
    w ⬝ᵥ (tunedMeasCov betaR q1 RBar *ᵥ w) ≤ max (betaR ^ 2) (μRMax / 4) * (w ⬝ᵥ w) := by
  let u : Fin 3 → ℝ := (quatKinMat q1)ᵀ *ᵥ w
  have hu_dot : u ⬝ᵥ u = (1 / 4 : ℝ) * (w ⬝ᵥ w - (q1 ⬝ᵥ w) ^ 2) := by
    have h1 : u ⬝ᵥ u = w ⬝ᵥ ((quatKinMat q1 * (quatKinMat q1)ᵀ) *ᵥ w) := by
      calc u ⬝ᵥ ((quatKinMat q1)ᵀ *ᵥ w)
          = (u ᵥ* (quatKinMat q1)ᵀ) ⬝ᵥ w := Matrix.dotProduct_mulVec u (quatKinMat q1)ᵀ w
        _ = ((quatKinMat q1)ᵀᵀ *ᵥ u) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
        _ = (quatKinMat q1 *ᵥ u) ⬝ᵥ w := by rw [Matrix.transpose_transpose]
        _ = w ⬝ᵥ (quatKinMat q1 *ᵥ u) := dotProduct_comm _ _
        _ = w ⬝ᵥ ((quatKinMat q1 * (quatKinMat q1)ᵀ) *ᵥ w) := by
            dsimp [u]; rw [Matrix.mulVec_mulVec]
    rw [h1, quatKinMat_mul_transpose, hq1, one_smul, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, smul_eq_mul]
    have hv : w ⬝ᵥ (Matrix.vecMulVec q1 q1 *ᵥ w) = (q1 ⬝ᵥ w) ^ 2 := by
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_four]
      ring
    rw [hv]
  have h1 : w ⬝ᵥ (((betaR ^ 2) • Matrix.vecMulVec q1 q1) *ᵥ w) = betaR ^ 2 * (q1 ⬝ᵥ w) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hv : w ⬝ᵥ (Matrix.vecMulVec q1 q1 *ᵥ w) = (q1 ⬝ᵥ w) ^ 2 := by
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_four]
      ring
    rw [hv]
  have h2 : w ⬝ᵥ ((quatKinMat q1 * RBar * (quatKinMat q1)ᵀ) *ᵥ w) ≤
      (μRMax / 4) * (w ⬝ᵥ w - (q1 ⬝ᵥ w) ^ 2) := by
    have hquad : w ⬝ᵥ ((quatKinMat q1 * RBar * (quatKinMat q1)ᵀ) *ᵥ w) = u ⬝ᵥ (RBar *ᵥ u) := by
      dsimp [u]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hquad]
    have hR := hRBar u
    rw [hu_dot] at hR
    linarith
  have hsplit : w ⬝ᵥ (tunedMeasCov betaR q1 RBar *ᵥ w) =
      w ⬝ᵥ (((betaR ^ 2) • Matrix.vecMulVec q1 q1) *ᵥ w) +
        w ⬝ᵥ ((quatKinMat q1 * RBar * (quatKinMat q1)ᵀ) *ᵥ w) := by
    rw [tunedMeasCov_def, Matrix.add_mulVec, dotProduct_add]
  have hnonneg_perp : 0 ≤ w ⬝ᵥ w - (q1 ⬝ᵥ w) ^ 2 := by
    have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    linarith [hu_dot]
  have hmax1 : betaR ^ 2 * (q1 ⬝ᵥ w) ^ 2 ≤ max (betaR ^ 2) (μRMax / 4) * (q1 ⬝ᵥ w) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hmax2 : (μRMax / 4) * (w ⬝ᵥ w - (q1 ⬝ᵥ w) ^ 2) ≤
      max (betaR ^ 2) (μRMax / 4) * (w ⬝ᵥ w - (q1 ⬝ᵥ w) ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg_perp
  linarith [hsplit, h1, h2, hmax1, hmax2]

/-- Block-diagonal tuned process covariance matrix
$Q = \mathtt{blkdiag}(Q_b, \epsilon I_4, Q_\nu + Q_z, \beta_Q^2 I_2)$ of Section 4.2. -/
def tunedProcCov (Qb : Matrix (Fin 3) (Fin 3) ℝ) (eps : ℝ)
    (Qnu Qz : Matrix (Fin 3) (Fin 3) ℝ) (betaQ : ℝ) :
    Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks Qb 0 0 (eps • (1 : Matrix (Fin 4) (Fin 4) ℝ)))
    0
    0
    (Matrix.fromBlocks (Qnu + Qz) 0 0 ((betaQ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))

theorem tunedProcCov_def (Qb : Matrix (Fin 3) (Fin 3) ℝ) (eps : ℝ)
    (Qnu Qz : Matrix (Fin 3) (Fin 3) ℝ) (betaQ : ℝ) :
    tunedProcCov Qb eps Qnu Qz betaQ =
      Matrix.fromBlocks
        (Matrix.fromBlocks Qb 0 0 (eps • (1 : Matrix (Fin 4) (Fin 4) ℝ)))
        0
        0
        (Matrix.fromBlocks (Qnu + Qz) 0 0 ((betaQ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  unfold tunedProcCov; rfl

private lemma dot_self_nonneg {n : Type*} [Fintype n] (u : n → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma dot_self_pos_of_ne_zero {n : Type*} [Fintype n] {u : n → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u := by
  refine lt_of_le_of_ne (dot_self_nonneg u) fun h0 => hu (funext fun i => ?_)
  have hsq : u i ^ 2 ≤ u ⬝ᵥ u := by
    simpa [dotProduct, sq] using
      Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hsq.trans_eq h0.symm) (sq_nonneg _))

/-- Positive definiteness of `tunedProcCov` whenever each diagonal block is positive definite
($Q_b \succ 0$, $\epsilon > 0$, $Q_\nu + Q_z \succ 0$, $\beta_Q > 0$). -/
theorem tunedProcCov_quadForm_pos {Qb Qnu Qz : Matrix (Fin 3) (Fin 3) ℝ} {eps betaQ : ℝ}
    (hQb : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Qb *ᵥ u))
    (heps : 0 < eps)
    (hQnuz : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ ((Qnu + Qz) *ᵥ u))
    (hbetaQ : 0 < betaQ)
    {w : (Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2) → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ (tunedProcCov Qb eps Qnu Qz betaQ *ᵥ w) := by
  let w1 : Fin 3 → ℝ := (w ∘ Sum.inl) ∘ Sum.inl
  let w2 : Fin 4 → ℝ := (w ∘ Sum.inl) ∘ Sum.inr
  let w3 : Fin 3 → ℝ := (w ∘ Sum.inr) ∘ Sum.inl
  let w4 : Fin 2 → ℝ := (w ∘ Sum.inr) ∘ Sum.inr
  have hquad : w ⬝ᵥ (tunedProcCov Qb eps Qnu Qz betaQ *ᵥ w) =
      w1 ⬝ᵥ (Qb *ᵥ w1) + eps * (w2 ⬝ᵥ w2) +
        w3 ⬝ᵥ ((Qnu + Qz) *ᵥ w3) + betaQ ^ 2 * (w4 ⬝ᵥ w4) := by
    simp only [tunedProcCov_def, dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, w1, w2, w3, w4, Function.comp_apply]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_two]
    norm_num
    ring
  have h1_nn : 0 ≤ w1 ⬝ᵥ (Qb *ᵥ w1) := by
    by_cases h : w1 = 0
    · simp [h]
    · exact (hQb w1 h).le
  have h2_nn : 0 ≤ eps * (w2 ⬝ᵥ w2) := mul_nonneg heps.le (dot_self_nonneg w2)
  have h3_nn : 0 ≤ w3 ⬝ᵥ ((Qnu + Qz) *ᵥ w3) := by
    by_cases h : w3 = 0
    · simp [h]
    · exact (hQnuz w3 h).le
  have h4_nn : 0 ≤ betaQ ^ 2 * (w4 ⬝ᵥ w4) := mul_nonneg (sq_nonneg betaQ) (dot_self_nonneg w4)
  rw [hquad]
  by_cases hw1 : w1 ≠ 0
  · linarith [hQb w1 hw1]
  by_cases hw2 : w2 ≠ 0
  · linarith [mul_pos heps (dot_self_pos_of_ne_zero hw2)]
  by_cases hw3 : w3 ≠ 0
  · linarith [hQnuz w3 hw3]
  have hw4 : w4 ≠ 0 := by
    intro h4
    push Not at hw1 hw2 hw3
    apply hw
    ext idx
    rcases idx with (i | i) | (i | i)
    · exact congrFun hw1 i
    · exact congrFun hw2 i
    · exact congrFun hw3 i
    · exact congrFun h4 i
  linarith [mul_pos (sq_pos_of_pos hbetaQ) (dot_self_pos_of_ne_zero hw4)]

/-! ### Appendix A.1(a): Algebraic UCO observability matrix coercivity -/

/-- Stacked first-order observability map $v \mapsto \mathtt{col}(H v,\, H A(\hat{x}, t) v)$
associated with the pair $(A(\hat{x}, t), H)$. -/
def ucoObsVec (yg : Fin 3 → ℝ) (xHat : Fin 3 ⊕ Fin 4 → ℝ) (v : Fin 3 ⊕ Fin 4 → ℝ) :
    Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim (observerOutputMatrix *ᵥ v) ((observerOutputMatrix * observerJacobian yg xHat) *ᵥ v)

theorem ucoObsVec_def (yg : Fin 3 → ℝ) (xHat : Fin 3 ⊕ Fin 4 → ℝ) (v : Fin 3 ⊕ Fin 4 → ℝ) :
    ucoObsVec yg xHat v =
      Sum.elim (observerOutputMatrix *ᵥ v)
        ((observerOutputMatrix * observerJacobian yg xHat) *ᵥ v) := by
  unfold ucoObsVec; rfl

@[simp]
theorem ucoObsVec_inl (yg : Fin 3 → ℝ) (xHat : Fin 3 ⊕ Fin 4 → ℝ) (v : Fin 3 ⊕ Fin 4 → ℝ)
    (i : Fin 4) :
    ucoObsVec yg xHat v (Sum.inl i) = (observerOutputMatrix *ᵥ v) i := by
  unfold ucoObsVec; rfl

@[simp]
theorem ucoObsVec_inr (yg : Fin 3 → ℝ) (xHat : Fin 3 ⊕ Fin 4 → ℝ) (v : Fin 3 ⊕ Fin 4 → ℝ)
    (i : Fin 4) :
    ucoObsVec yg xHat v (Sum.inr i) =
      ((observerOutputMatrix * observerJacobian yg xHat) *ᵥ v) i := by
  unfold ucoObsVec; rfl

/-- Appendix A.1(a): whenever $\|\hat{q}\|_2 \ge q_{\min} > 0$ and
$\|y_g - \hat{\bar{b}}_g\|_2 \le \omega_{\max}$, the stacked observability operator
$\mathcal{O}_1(\hat{x}, t) v = \mathtt{col}(H v,\, H A(\hat{x}, t) v)$ is uniformly coercive with
constant $c(q_{\min}, \omega_{\max}) > 0$ independent of $\hat{x}$ and $y_g$. -/
theorem ucoObsVec_norm_sq_ge {qMin ωMax : ℝ} (hqMin : 0 < qMin) :
    ∃ c > 0, ∀ (yg : Fin 3 → ℝ) (xHat : Fin 3 ⊕ Fin 4 → ℝ),
      qMin ^ 2 ≤ (xHat ∘ Sum.inr) ⬝ᵥ (xHat ∘ Sum.inr) →
      (yg - xHat ∘ Sum.inl) ⬝ᵥ (yg - xHat ∘ Sum.inl) ≤ ωMax ^ 2 →
      ∀ v : Fin 3 ⊕ Fin 4 → ℝ,
        c * (v ⬝ᵥ v) ≤ ucoObsVec yg xHat v ⬝ᵥ ucoObsVec yg xHat v := by
  let α : ℝ := min 1 (2 / (ωMax ^ 2 + 1))
  have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_ω : α * ωMax ^ 2 / 4 ≤ 1 / 2 := by
    have h1 : α * ωMax ^ 2 ≤ (2 / (ωMax ^ 2 + 1)) * ωMax ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ωMax)
    have h2 : (2 / (ωMax ^ 2 + 1)) * ωMax ^ 2 ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ωMax]
    linarith
  refine ⟨min (1 / 2) (α * qMin ^ 2 / 8),
    lt_min (by norm_num) (div_pos (mul_pos hα_pos (sq_pos_of_pos hqMin)) (by norm_num)), ?_⟩
  intro yg xHat hq_ge hω_le v
  let vb : Fin 3 → ℝ := v ∘ Sum.inl
  let vq : Fin 4 → ℝ := v ∘ Sum.inr
  let qHat : Fin 4 → ℝ := xHat ∘ Sum.inr
  let ωHat : Fin 3 → ℝ := yg - xHat ∘ Sum.inl
  let a : Fin 4 → ℝ := quatKinMat qHat *ᵥ vb
  let b : Fin 4 → ℝ := omegaQuatMat ωHat *ᵥ vq
  let u2 : Fin 4 → ℝ := -a + b
  have hv_split : v ⬝ᵥ v = vb ⬝ᵥ vb + vq ⬝ᵥ vq := by
    simp [dotProduct, Fintype.sum_sum_type, vb, vq]
  have hobs2 : (observerOutputMatrix * observerJacobian yg xHat) *ᵥ v = u2 := by
    ext i
    simp [u2, a, b, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply, vb, vq, qHat, ωHat]
  have huco_split : ucoObsVec yg xHat v ⬝ᵥ ucoObsVec yg xHat v = vq ⬝ᵥ vq + u2 ⬝ᵥ u2 := by
    rw [ucoObsVec_def]; simp [dotProduct, Fintype.sum_sum_type, hobs2, vq]
  have htri : a ⬝ᵥ a ≤ 2 * (u2 ⬝ᵥ u2) + 2 * (b ⬝ᵥ b) := by
    have hnn : 0 ≤ (a - (2 : ℝ) • b) ⬝ᵥ (a - (2 : ℝ) • b) := dot_self_nonneg _
    have hid : (a - (2 : ℝ) • b) ⬝ᵥ (a - (2 : ℝ) • b) = 2 * (u2 ⬝ᵥ u2) + 2 * (b ⬝ᵥ b) - a ⬝ᵥ a := by
      simp only [u2, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_four]
      ring
    linarith
  have hM_lower : (qMin ^ 2 / 4) * (vb ⬝ᵥ vb) ≤ a ⬝ᵥ a := by
    dsimp [a]; rw [quatKinMat_mulVec_dot_self]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_ge (by norm_num))
      (dot_self_nonneg vb)
  have hΩ_upper : b ⬝ᵥ b ≤ (ωMax ^ 2 / 4) * (vq ⬝ᵥ vq) := by
    dsimp [b]; rw [← quatKinMat_mulVec_eq_omegaQuatMat_mulVec, quatKinMat_mulVec_dot_self]
    calc ((vq ⬝ᵥ vq) / 4) * (ωHat ⬝ᵥ ωHat)
        ≤ ((vq ⬝ᵥ vq) / 4) * ωMax ^ 2 :=
          mul_le_mul_of_nonneg_left hω_le (div_nonneg (dot_self_nonneg vq) (by norm_num))
      _ = (ωMax ^ 2 / 4) * (vq ⬝ᵥ vq) := by ring
  have hstep1 : α * ((qMin ^ 2 / 8) * (vb ⬝ᵥ vb) - (ωMax ^ 2 / 4) * (vq ⬝ᵥ vq)) ≤ u2 ⬝ᵥ u2 := by
    have h_inner : (qMin ^ 2 / 8) * (vb ⬝ᵥ vb) - (ωMax ^ 2 / 4) * (vq ⬝ᵥ vq) ≤ u2 ⬝ᵥ u2 := by
      linarith [htri, hM_lower, hΩ_upper]
    calc α * ((qMin ^ 2 / 8) * (vb ⬝ᵥ vb) - (ωMax ^ 2 / 4) * (vq ⬝ᵥ vq))
        ≤ α * (u2 ⬝ᵥ u2) := mul_le_mul_of_nonneg_left h_inner hα_pos.le
      _ ≤ 1 * (u2 ⬝ᵥ u2) := mul_le_mul_of_nonneg_right hα_le1 (dot_self_nonneg u2)
      _ = u2 ⬝ᵥ u2 := one_mul _
  have hmin_b : min (1 / 2) (α * qMin ^ 2 / 8) * (vb ⬝ᵥ vb) ≤ (α * qMin ^ 2 / 8) * (vb ⬝ᵥ vb) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (dot_self_nonneg vb)
  have hmin_q : min (1 / 2) (α * qMin ^ 2 / 8) * (vq ⬝ᵥ vq) ≤ (1 / 2) * (vq ⬝ᵥ vq) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (dot_self_nonneg vq)
  have hq_coeff : (1 / 2) * (vq ⬝ᵥ vq) ≤ (1 - α * ωMax ^ 2 / 4) * (vq ⬝ᵥ vq) :=
    mul_le_mul_of_nonneg_right (by linarith [hα_ω]) (dot_self_nonneg vq)
  rw [huco_split, hv_split]
  linarith [hstep1, hmin_b, hmin_q, hq_coeff]

/-! ### Appendix A.1(c): Non-equilibrium at $\hat{q} = 0$ -/

/-- At $x^\star = \mathtt{col}(\bar{b}_g^\star, 0)$, the observer Jacobian is block-diagonal
$A(x^\star, t) = \mathtt{blkdiag}(0, \Omega(y_g - \bar{b}_g^\star))$. -/
theorem observerJacobian_at_zero_quat (yg bStar : Fin 3 → ℝ) :
    observerJacobian yg (Sum.elim bStar 0) =
      Matrix.fromBlocks 0 0 0 (omegaQuatMat (yg - bStar)) := by
  ext idx1 idx2
  rcases idx1 with i | i <;> rcases idx2 with j | j
  · simp
  · simp
  · fin_cases i <;> fin_cases j <;> simp
  · simp

/-- Evaluation of the quaternion block of `ekfRhs` at $x^\star = \mathtt{col}(\bar{b}_g^\star, 0)$
and $P = \begin{bmatrix} P_{11} & P_{12} \\ P_{21} & P_{22} \end{bmatrix}$ yields
$\dot{\hat{q}} = P_{22} R^{-1} q_1$. -/
theorem ekfRhs_zero_quat_snd (yg bStar : Fin 3 → ℝ) (q1 : Fin 4 → ℝ)
    (P11 : Matrix (Fin 3) (Fin 3) ℝ) (P12 : Matrix (Fin 3) (Fin 4) ℝ)
    (P21 : Matrix (Fin 4) (Fin 3) ℝ) (P22 : Matrix (Fin 4) (Fin 4) ℝ)
    (Rinv : Matrix (Fin 4) (Fin 4) ℝ) :
    (ekfRhs yg q1 (Matrix.fromBlocks P11 P12 P21 P22) Rinv (Sum.elim bStar 0)) ∘ Sum.inr =
      (P22 * Rinv) *ᵥ q1 := by
  ext i
  fin_cases i <;>
    simp [ekfRhs_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_three, quatKinMat_apply, Matrix.one_apply]

/-- Consequently, when $\|q_1\|_2 = 1$ and $R^{-1} \succ 0$, $\dot{\hat{q}} = 0$ at $\hat{q} = 0$
forces $P_{22} (R^{-1} q_1) = 0$ with $R^{-1} q_1 \ne 0$, so $P_{22}$ must be singular. -/
theorem ekfRhs_zero_quat_singular_of_eq_zero {yg bStar : Fin 3 → ℝ} {q1 : Fin 4 → ℝ}
    {P11 : Matrix (Fin 3) (Fin 3) ℝ} {P12 : Matrix (Fin 3) (Fin 4) ℝ}
    {P21 : Matrix (Fin 4) (Fin 3) ℝ} {P22 : Matrix (Fin 4) (Fin 4) ℝ}
    {Rinv : Matrix (Fin 4) (Fin 4) ℝ}
    (hq1 : q1 ⬝ᵥ q1 = 1) (hRinv : ∀ u : Fin 4 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Rinv *ᵥ u))
    (heq : (ekfRhs yg q1 (Matrix.fromBlocks P11 P12 P21 P22) Rinv (Sum.elim bStar 0)) ∘
      Sum.inr = 0) :
    P22 *ᵥ (Rinv *ᵥ q1) = 0 ∧ Rinv *ᵥ q1 ≠ 0 := by
  have hq1_ne : q1 ≠ 0 := fun h0 => by simp [h0] at hq1
  have hRq1_ne : Rinv *ᵥ q1 ≠ 0 := fun h0 => by
    have hpos := hRinv q1 hq1_ne
    rw [h0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨?_, hRq1_ne⟩
  rw [Matrix.mulVec_mulVec, ← ekfRhs_zero_quat_snd yg bStar q1 P11 P12 P21 P22 Rinv, heq]

/-- Appendix A.1(c) singular-escape lemma: if $P_{22}(t)$ solves the $4 \times 4$ Riccati
equation $\dot{P}_{22} = X P_{22} + P_{22} X^\top - P_{22} R^{-1} P_{22} + \epsilon I_4$ with
$P_{22}(t_0)^\top = P_{22}(t_0)$ and $\epsilon > 0$, then for every nonzero null vector $u$ of
$P_{22}(t_0)$,
$\frac{d}{dt}\big|_{t=t_0} (u^\top P_{22}(t) u) = \epsilon \|u\|_2^2 > 0$. -/
theorem riccatiBlock22_escape_singular {P22 : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {X Rinv : Matrix (Fin 4) (Fin 4) ℝ} {ε t₀ : ℝ}
    (hP22 : HasDerivAt P22 (X * P22 t₀ + P22 t₀ * Xᵀ - P22 t₀ * Rinv * P22 t₀ + ε • 1) t₀)
    (hPsym : (P22 t₀)ᵀ = P22 t₀) (hε : 0 < ε)
    {u : Fin 4 → ℝ} (hu_ne : u ≠ 0) (hu_ker : P22 t₀ *ᵥ u = 0) :
    HasDerivAt (fun t => u ⬝ᵥ (P22 t *ᵥ u)) (ε * (u ⬝ᵥ u)) t₀ ∧ 0 < ε * (u ⬝ᵥ u) := by
  let projEntry (i j : Fin 4) : (Fin 4 → Fin 4 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) i)
  have hP22' : HasDerivAt (fun t => (P22 t : Fin 4 → Fin 4 → ℝ))
      (X * P22 t₀ + P22 t₀ * Xᵀ - P22 t₀ * Rinv * P22 t₀ + ε • 1) t₀ := hP22
  have hentry : ∀ i j : Fin 4, HasDerivAt (fun t => P22 t i j)
      ((X * P22 t₀ + P22 t₀ * Xᵀ - P22 t₀ * Rinv * P22 t₀ + ε • 1) i j) t₀ :=
    fun i j => (projEntry i j).hasFDerivAt.comp_hasDerivAt t₀ hP22'
  let M' := X * P22 t₀ + P22 t₀ * Xᵀ - P22 t₀ * Rinv * P22 t₀ + ε • 1
  have hquad_deriv : HasDerivAt (fun t => u ⬝ᵥ (P22 t *ᵥ u)) (u ⬝ᵥ (M' *ᵥ u)) t₀ := by
    have hsum : HasDerivAt (∑ i : Fin 4, fun t => u i * (∑ j : Fin 4, P22 t i j * u j))
        (∑ i : Fin 4, u i * (∑ j : Fin 4, M' i j * u j)) t₀ := by
      refine HasDerivAt.sum fun i _ => ?_
      have hinner := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) => (hentry i j).mul_const (u j)
      exact (hinner.const_mul (u i)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [Finset.sum_apply])
    exact hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [Finset.sum_apply, dotProduct, Matrix.mulVec])
  have hval : u ⬝ᵥ (M' *ᵥ u) = ε * (u ⬝ᵥ u) := by
    have ht1 : u ⬝ᵥ ((X * P22 t₀) *ᵥ u) = 0 := by
      rw [← Matrix.mulVec_mulVec, hu_ker, Matrix.mulVec_zero, dotProduct_zero]
    have ht2 : u ⬝ᵥ ((P22 t₀ * Xᵀ) *ᵥ u) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPsym, ← Matrix.mulVec_mulVec, hu_ker, Matrix.mulVec_zero,
        zero_dotProduct]
    have ht3 : u ⬝ᵥ ((P22 t₀ * Rinv * P22 t₀) *ᵥ u) = 0 := by
      rw [← Matrix.mulVec_mulVec, hu_ker, Matrix.mulVec_zero, dotProduct_zero]
    have ht4 : u ⬝ᵥ ((ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ u) = ε * (u ⬝ᵥ u) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    dsimp [M']
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_add, ht1, ht2, ht3, ht4]
    ring
  rw [hval] at hquad_deriv
  exact ⟨hquad_deriv, mul_pos hε (dot_self_pos_of_ne_zero hu_ne)⟩

/-! ### Appendix A.1(d) & Theorem 1: Roll angle error bound from quaternion error bound -/

/-- Appendix A.1(d) & Theorem 1 (Problem 1 resolution): under Assumption 4
($|\theta| \le \bar{\theta} < \pi/2$) and $|\varphi| \le \bar{\varphi} < \pi$, sufficiently small
quaternion estimation error $\|\hat{q} - \bar{h}([\varphi, \theta, \psi])\|_2$ guarantees
$|\hat{\phi} - \phi| < \phi_{\mathrm{bound}}$. -/
theorem rollError_bound_of_quatError_bound {θBar φBar : ℝ} (hθBar0 : 0 ≤ θBar)
    (hθBar : θBar < Real.pi / 2) (hφBar0 : 0 ≤ φBar) (hφBar : φBar < Real.pi) :
    ∃ δ > 0, ∃ L > 0, ∀ φ θ ψ φBound : ℝ, |φ| ≤ φBar → |θ| ≤ θBar →
      ∀ qHat : Fin 4 → ℝ,
        Real.sqrt ((qHat - eulerToQuat ![φ, θ, ψ]) ⬝ᵥ (qHat - eulerToQuat ![φ, θ, ψ])) ≤ δ →
        L * Real.sqrt ((qHat - eulerToQuat ![φ, θ, ψ]) ⬝ᵥ (qHat - eulerToQuat ![φ, θ, ψ])) <
          φBound →
        |quatRollExtract qHat - φ| < φBound := by
  obtain ⟨δ, hδ, L, hL, hbound⟩ := abs_quatRollExtract_sub_le hθBar0 hθBar hφBar0 hφBar
  refine ⟨δ, hδ, L, hL, fun φ θ ψ φBound hφ hθ qHat hdist hlt => ?_⟩
  have hφ_Ioc : φ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [(abs_le.mp hφ).1], by linarith [(abs_le.mp hφ).2]⟩
  have hq_ext : quatRollExtract (eulerToQuat ![φ, θ, ψ]) = φ :=
    quatRollExtract_eulerToQuat hφ_Ioc (hθ.trans_lt hθBar)
  calc |quatRollExtract qHat - φ|
      = |quatRollExtract qHat - quatRollExtract (eulerToQuat ![φ, θ, ψ])| := by rw [hq_ext]
    _ ≤ L * Real.sqrt ((qHat - eulerToQuat ![φ, θ, ψ]) ⬝ᵥ (qHat - eulerToQuat ![φ, θ, ψ])) :=
        hbound φ θ ψ hφ hθ qHat hdist
    _ < φBound := hlt

end

end Papers.arxiv_2302_06265

end
