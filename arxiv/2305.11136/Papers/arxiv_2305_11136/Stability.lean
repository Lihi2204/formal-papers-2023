module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Design of the Impulsive Goodwin's Oscillator: A Case Study",
   arXiv:2305.11136 (v1), https://arxiv.org/abs/2305.11136, DOI:
   https://doi.org/10.1016/j.ifacol.2023.10.368. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2305_11136.OneCycleExistence

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Linearized 1-Cycle Stability, Static Output Feedback Structure, and Jacobian Invariants

This module formalizes the second part of Proposition 1 (Section II-B: the Jacobian $Q'(X)$ of the
impulse-to-impulse map at the fixed point and local asymptotic stability via Schur stability) and
all of Section III-C (Proposition 3 on the static output feedback parameterization
$Q'(X) = \mathrm{e}^{T A} + (F'(z_0) J + \Phi'(z_0) D) C$ with $J > 0$ and $D < 0$, observability
of $(\mathrm{e}^{T A}, C)$, Remark 1 on negative feedback $K \le 0$, zero-slope Schur stability,
Lemma 1 giving the $3 \times 3$ Schur stability criterion of [FGL98], and Proposition 4 giving
closed-form expressions for $\mathrm{tr} Q'(X)$, $\det Q'(X)$, and $M(Q'(X))$) of Medvedev,
Proskurnikov, and Zhusubaliyev (`arXiv:2305.11136v1`).

## Main declarations

- `Papers.arxiv_2305_11136.vecMulOutputRow`, `Papers.arxiv_2305_11136.impulseMapJacobian`,
  `Papers.arxiv_2305_11136.hasFDerivAt_impulseMap_of_fixedPoint`,
  `Papers.arxiv_2305_11136.isDiscreteLocallyAsymptoticallyStable_impulseMap_of_isSchurStable`:
  **Proposition 1, Part 2 (`\label{th:1-cycle}`, eq. (7))**.
- `Papers.arxiv_2305_11136.feedbackVecJ`, `Papers.arxiv_2305_11136.feedbackVecD`,
  `Papers.arxiv_2305_11136.feedbackGainVec`,
  `Papers.arxiv_2305_11136.impulseMapJacobian_eq_exp_add_feedback`,
  `Papers.arxiv_2305_11136.feedbackVecJ_pos`,
  `Papers.arxiv_2305_11136.feedbackVecD_eq_smul_opitzMatrix_nuAux`,
  `Papers.arxiv_2305_11136.feedbackVecD_neg`:
  **Proposition 3 (`\label{th:feedback}`, eqs. (9)–(10))**.
- `Papers.arxiv_2305_11136.isObservable_exp_smul_plantMatrix_outputRow`:
  Kalman observability of $(\mathrm{e}^{T A}, C)$ (Section III-C, line 469).
- `Papers.arxiv_2305_11136.feedbackGainVec_nonpos`,
  `Papers.arxiv_2305_11136.feedbackGainVec_neg`:
  **Remark 1** (lines 473–476) on entrywise non-positivity of $K = F'(z_0) J + \Phi'(z_0) D$.
- `Papers.arxiv_2305_11136.isSchurStable_exp_smul_plantMatrix`,
  `Papers.arxiv_2305_11136.isSchurStable_impulseMapJacobian_zero_slopes`:
  Schur stability of $Q'(X) = \mathrm{e}^{T A}$ when $F'(z_0) = \Phi'(z_0) = 0$ (line 479).
- `Papers.arxiv_2305_11136.principalMinor11`, `Papers.arxiv_2305_11136.principalMinor22`,
  `Papers.arxiv_2305_11136.principalMinor33`, `Papers.arxiv_2305_11136.principalMinorSumM`,
  `Papers.arxiv_2305_11136.isSchurStable_iff_fgl`:
  **Lemma 1 (`\label{lm:Schur}`, Theorem 3.1 of [FGL98])**.
- `Papers.arxiv_2305_11136.trace_impulseMapJacobian`,
  `Papers.arxiv_2305_11136.outputCoord_exp_neg_mulVec_feedbackVecJ`,
  `Papers.arxiv_2305_11136.det_impulseMapJacobian`,
  `Papers.arxiv_2305_11136.psi1Coeff`, `Papers.arxiv_2305_11136.psi2Coeff`,
  `Papers.arxiv_2305_11136.principalMinorSumM_impulseMapJacobian`:
  **Proposition 4**.
-/

@[expose] public section

namespace Papers.arxiv_2305_11136

open Matrix NormedSpace Filter Topology

/-! ### Rank-1 Output Feedback Matrix $v C$ and Commutation of $\mathrm{e}^{T A}$ with $A$ -/

/-- The rank-1 $3 \times 3$ matrix $v C$ formed by a column vector $v \in \mathbb{R}^3$ and the
row vector $C = \begin{bmatrix} 0 & 0 & 1 \end{bmatrix}$ (`outputRow`). -/
def vecMulOutputRow (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ v i * outputRow 0 j

theorem vecMulOutputRow_def (v : Fin 3 → ℝ) :
    vecMulOutputRow v = Matrix.of fun i j ↦ v i * outputRow 0 j :=
  rfl

/-- Entrywise evaluation of `vecMulOutputRow v`: columns $0$ and $1$ are zero, and column $2$ is
$v$. -/
theorem vecMulOutputRow_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    vecMulOutputRow v i 0 = 0 ∧
    vecMulOutputRow v i 1 = 0 ∧
    vecMulOutputRow v i 2 = v i := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [vecMulOutputRow, outputRow_def]

/-- Action of `vecMulOutputRow v` on a vector $\xi \in \mathbb{R}^3$:
$(v C) \xi = (C \xi) v = \xi_2 \cdot v$. -/
theorem vecMulOutputRow_mulVec (v ξ : Fin 3 → ℝ) :
    vecMulOutputRow v *ᵥ ξ = outputCoord ξ • v := by
  ext i
  fin_cases i <;>
    dsimp [vecMulOutputRow, outputRow_def, outputCoord_apply, Matrix.mulVec, dotProduct] <;>
    rw [Fin.sum_univ_three] <;> dsimp <;> ring

/-- Left-multiplication of `vecMulOutputRow v` by a matrix $M$:
$M (v C) = (M v) C$. -/
theorem mul_vecMulOutputRow (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    M * vecMulOutputRow v = vecMulOutputRow (M *ᵥ v) := by
  ext i j
  simp only [vecMulOutputRow, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Commutation of $\mathrm{e}^{T A}$ and $A$ for the Goodwin plant matrix $A$:
$\mathrm{e}^{T A} A = A \mathrm{e}^{T A}$. -/
theorem exp_smul_plantMatrix_mul_plantMatrix {a₁ a₂ a₃ : ℝ} (g₁ g₂ T : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) :
    NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) * plantMatrix a₁ a₂ a₃ g₁ g₂ =
      plantMatrix a₁ a₂ a₃ g₁ g₂ * NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) := by
  rw [exp_smul_plantMatrix_eq_opitzMatrix g₁ g₂ T h₁₂ h₁₃ h₂₃,
    ← opitzMatrix_id g₁ g₂ h₁₂ h₂₃,
    ← opitzMatrix_mul g₁ g₂ _ _ h₁₂ h₁₃ h₂₃,
    ← opitzMatrix_mul g₁ g₂ _ _ h₁₂ h₁₃ h₂₃]
  congr 1
  funext z
  ring

/-! ### Section II-B: Proposition 1, Part 2 (Jacobian $Q'(X)$ and Local Asymptotic Stability) -/

/-- The Jacobian matrix $Q'(X)$ of the impulse-to-impulse map $Q$ at a 1-cycle fixed point $X$
(Proposition 1, eq. (7), line 197):
$$Q'(X) = \mathrm{e}^{T A} + \big(\Phi'(z_0) A X + F'(z_0) \mathrm{e}^{T A} B\big) C.$$ -/
noncomputable def impulseMapJacobian (a₁ a₂ a₃ g₁ g₂ T Φ' F' : ℝ) (X : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) +
    vecMulOutputRow
      (Φ' • (plantMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ X) +
        F' • (NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ inputVec))

theorem impulseMapJacobian_def (a₁ a₂ a₃ g₁ g₂ T Φ' F' : ℝ) (X : Fin 3 → ℝ) :
    impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F' X =
      NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) +
        vecMulOutputRow
          (Φ' • (plantMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ X) +
            F' • (NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ inputVec)) :=
  rfl

/-- **Proposition 1, Jacobian derivation (`\label{th:1-cycle}`, eq. (7),
lines 197–213)**:
if $X$ satisfies the 1-cycle fixed-point relation $X = \mathrm{e}^{T A}(X + \lambda B)$ with
$T = \Phi(z_0)$, $\lambda = F(z_0)$, $z_0 = C X$, and $\Phi, F$ have derivatives $\Phi', F'$ at
$z_0$, then the Fréchet derivative of `impulseMap` at $X$ is multiplication by
`impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F' X`. -/
theorem hasFDerivAt_impulseMap_of_fixedPoint
    {a₁ a₂ a₃ g₁ g₂ Φ' F' : ℝ} {Φ F : ℝ → ℝ} {X : Fin 3 → ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (hΦ : HasDerivAt Φ Φ' (outputCoord X))
    (hF : HasDerivAt F F' (outputCoord X))
    (hfp : X = NormedSpace.exp (Φ (outputCoord X) • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
      (X + F (outputCoord X) • inputVec)) :
    HasFDerivAt (impulseMap a₁ a₂ a₃ g₁ g₂ Φ F)
      (Matrix.mulVecLin
        (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ (Φ (outputCoord X)) Φ' F' X)).toContinuousLinearMap
      X := by
  let A := plantMatrix a₁ a₂ a₃ g₁ g₂
  let T := Φ (outputCoord X)
  let lam := F (outputCoord X)
  let E := NormedSpace.exp (T • A)
  let Jmat := impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F' X
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin Jmat).toContinuousLinearMap
  let proj (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hΦ_fderiv : HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ Φ (outputCoord ξ))
      (Φ' • proj 2) X := by
    simpa [Function.comp_def, outputCoord_apply] using
      HasDerivAt.comp_hasFDerivAt X hΦ (proj 2).hasFDerivAt
  have hF_fderiv : HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ F (outputCoord ξ))
      (F' • proj 2) X := by
    simpa [Function.comp_def, outputCoord_apply] using
      HasDerivAt.comp_hasFDerivAt X hF (proj 2).hasFDerivAt
  have hexp_fderiv (i j : Fin 3) :
      HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ NormedSpace.exp (Φ (outputCoord ξ) • A) i j)
        (((E * A) i j * Φ') • proj 2) X := by
    have hexp_ij : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j) ((E * A) i j) T :=
      Matrix.hasDerivAt_exp_smul_const_apply A T i j
    have hcomp := HasDerivAt.comp_hasFDerivAt X hexp_ij hΦ_fderiv
    simpa [Function.comp_def, smul_smul, mul_comm] using hcomp
  have hvec_fderiv (j : Fin 3) :
      HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ ξ j + F (outputCoord ξ) * inputVec j)
        (proj j + (F' * inputVec j) • proj 2) X := by
    have h1 : HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ ξ j) (proj j) X := (proj j).hasFDerivAt
    have h2 : HasFDerivAt (fun ξ : Fin 3 → ℝ ↦ F (outputCoord ξ) * inputVec j)
        ((F' * inputVec j) • proj 2) X := by
      simpa [smul_smul, mul_comm] using hF_fderiv.mul_const (inputVec j)
    exact h1.add h2
  have hEA_vec : (E * A) *ᵥ (X + lam • inputVec) = A *ᵥ X := by
    rw [exp_smul_plantMatrix_mul_plantMatrix g₁ g₂ T h₁₂ h₁₃ h₂₃,
      ← Matrix.mulVec_mulVec, ← hfp]
  have hL_pi : L = ContinuousLinearMap.pi (fun i ↦ (proj i).comp L) := by
    ext v i
    rfl
  change HasFDerivAt (impulseMap a₁ a₂ a₃ g₁ g₂ Φ F) L X
  rw [hL_pi]
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hterm (j : Fin 3) :
      HasFDerivAt
        (fun ξ : Fin 3 → ℝ ↦
          NormedSpace.exp (Φ (outputCoord ξ) • A) i j * (ξ j + F (outputCoord ξ) * inputVec j))
        ((E i j) • (proj j + (F' * inputVec j) • proj 2) +
          (X j + lam * inputVec j) • (((E * A) i j * Φ') • proj 2)) X :=
    (hexp_fderiv i j).mul (hvec_fderiv j)
  have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm j
  have hfun_eq :
      (fun ξ : Fin 3 → ℝ ↦
        ∑ j ∈ (Finset.univ : Finset (Fin 3)),
          NormedSpace.exp (Φ (outputCoord ξ) • A) i j * (ξ j + F (outputCoord ξ) * inputVec j)) =
      (fun ξ : Fin 3 → ℝ ↦ impulseMap a₁ a₂ a₃ g₁ g₂ Φ F ξ i) := by
    funext ξ
    rfl
  have hL_eq :
      (∑ j ∈ (Finset.univ : Finset (Fin 3)),
        ((E i j) • (proj j + (F' * inputVec j) • proj 2) +
          (X j + lam * inputVec j) • (((E * A) i j * Φ') • proj 2))) =
      (proj i).comp L := by
    ext v
    have hEA_i := congr_fun hEA_vec i
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, proj,
      ContinuousLinearMap.proj_apply, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, Jmat, impulseMapJacobian, Matrix.add_mulVec,
      vecMulOutputRow_mulVec, Pi.add_apply, Pi.smul_apply, outputCoord_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, E, A] at hEA_i ⊢
    rw [← hEA_i]
    ring
  rwa [hfun_eq, hL_eq] at hsum

/-- **Proposition 1, Part 2 (`\label{th:1-cycle}`, line 197)**:
if $X$ is a 1-cycle fixed point of $Q$ (`impulseMap a₁ a₂ a₃ g₁ g₂ Φ F X = X`), $\Phi$ and $F$
are differentiable at $z_0 = C X$ with derivatives $\Phi'$ and $F'$, and the Jacobian matrix
$Q'(X)$ is Schur stable, then $X$ is discrete-time locally asymptotically stable under $Q$. -/
theorem isDiscreteLocallyAsymptoticallyStable_impulseMap_of_isSchurStable
    {a₁ a₂ a₃ g₁ g₂ Φ' F' : ℝ} {Φ F : ℝ → ℝ} {X : Fin 3 → ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (hfp : impulseMap a₁ a₂ a₃ g₁ g₂ Φ F X = X)
    (hΦ : HasDerivAt Φ Φ' (outputCoord X))
    (hF : HasDerivAt F F' (outputCoord X))
    (hSchur : (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ (Φ (outputCoord X)) Φ' F' X).IsSchurStable) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (impulseMap a₁ a₂ a₃ g₁ g₂ Φ F) X :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hfp
    (hasFDerivAt_impulseMap_of_fixedPoint h₁₂ h₁₃ h₂₃ hΦ hF hfp.symm) hSchur

/-! ### Section III-C: Proposition 3 (Static Output Feedback Parameterization of $Q'(X)$) -/

/-- The column vector $J \triangleq \mathrm{e}^{T A} B \in \mathbb{R}^3$ in the feedback
parameterization of $Q'(X)$ (Proposition 3, line 432). -/
noncomputable def feedbackVecJ (a₁ a₂ a₃ g₁ g₂ T : ℝ) : Fin 3 → ℝ :=
  NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ inputVec

theorem feedbackVecJ_def (a₁ a₂ a₃ g₁ g₂ T : ℝ) :
    feedbackVecJ a₁ a₂ a₃ g₁ g₂ T =
      NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ inputVec :=
  rfl

/-- The column vector $D \triangleq A X \in \mathbb{R}^3$ in the feedback parameterization of
$Q'(X)$ (Proposition 3, line 432). -/
def feedbackVecD (a₁ a₂ a₃ g₁ g₂ : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  plantMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ X

theorem feedbackVecD_def (a₁ a₂ a₃ g₁ g₂ : ℝ) (X : Fin 3 → ℝ) :
    feedbackVecD a₁ a₂ a₃ g₁ g₂ X = plantMatrix a₁ a₂ a₃ g₁ g₂ *ᵥ X :=
  rfl

/-- The static output feedback gain vector
$$K \triangleq F'(z_0) J + \Phi'(z_0) D = \begin{bmatrix} J & D \end{bmatrix}
  \begin{bmatrix} F'(z_0) \\ \Phi'(z_0) \end{bmatrix} \in \mathbb{R}^3$$
(eq. (10), lines 462–468). -/
noncomputable def feedbackGainVec (a₁ a₂ a₃ g₁ g₂ T Φ' F' : ℝ) (X : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  F' • feedbackVecJ a₁ a₂ a₃ g₁ g₂ T + Φ' • feedbackVecD a₁ a₂ a₃ g₁ g₂ X

theorem feedbackGainVec_def (a₁ a₂ a₃ g₁ g₂ T Φ' F' : ℝ) (X : Fin 3 → ℝ) :
    feedbackGainVec a₁ a₂ a₃ g₁ g₂ T Φ' F' X =
      F' • feedbackVecJ a₁ a₂ a₃ g₁ g₂ T + Φ' • feedbackVecD a₁ a₂ a₃ g₁ g₂ X :=
  rfl

/-- **Proposition 3, feedback parameterization (`\label{th:feedback}`, eqs. (9)–(10),
lines 428–468)**:
$$Q'(X) = \mathrm{e}^{T A} + \big(F'(z_0) J + \Phi'(z_0) D\big) C = \mathrm{e}^{T A} + K C.$$ -/
theorem impulseMapJacobian_eq_exp_add_feedback (a₁ a₂ a₃ g₁ g₂ T Φ' F' : ℝ) (X : Fin 3 → ℝ) :
    impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F' X =
      NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) +
        vecMulOutputRow (feedbackGainVec a₁ a₂ a₃ g₁ g₂ T Φ' F' X) := by
  rw [impulseMapJacobian, feedbackGainVec, feedbackVecJ, feedbackVecD, add_comm (F' • _)]

/-- Explicit coordinates of $J = \mathrm{e}^{T A} B$ as the first column of $\mathrm{e}^{T A}$
(Proof of Proposition 3, lines 436–438):
$$J = \begin{bmatrix}
  \mathrm{e}^{-a_1 T} \\
  g_1 T \mathrm{e}[-a_1 T, -a_2 T] \\
  g_1 g_2 T^2 \mathrm{e}[-a_1 T, -a_2 T, -a_3 T]
\end{bmatrix}.$$ -/
theorem feedbackVecJ_eq_first_col {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) {T : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (hT : T ≠ 0) :
    feedbackVecJ a₁ a₂ a₃ g₁ g₂ T 0 = Real.exp (-a₁ * T) ∧
    feedbackVecJ a₁ a₂ a₃ g₁ g₂ T 1 = g₁ * T * divDiff1 Real.exp (-a₁ * T) (-a₂ * T) ∧
    feedbackVecJ a₁ a₂ a₃ g₁ g₂ T 2 =
      g₁ * g₂ * T ^ 2 * divDiff2 Real.exp (-a₁ * T) (-a₂ * T) (-a₃ * T) := by
  have hcol (i : Fin 3) :
      feedbackVecJ a₁ a₂ a₃ g₁ g₂ T i =
        NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) i 0 := by
    simp [feedbackVecJ, inputVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol 0, hcol 1, hcol 2, exp_smul_plantMatrix_apply g₁ g₂ h₁₂ h₁₃ h₂₃ hT]
  exact ⟨rfl, rfl, rfl⟩

/-- **Proposition 3, strict positivity of $J = \mathrm{e}^{T A} B$ (`\label{th:feedback}`,
line 432)**:
for pairwise distinct $a_1, a_2, a_3$, $g_1, g_2 > 0$, and $T > 0$, all three entries of
$J = \mathrm{e}^{T A} B$ are strictly positive ($J > 0$). -/
theorem feedbackVecJ_pos {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) :
    0 < feedbackVecJ a₁ a₂ a₃ g₁ g₂ T 0 ∧
    0 < feedbackVecJ a₁ a₂ a₃ g₁ g₂ T 1 ∧
    0 < feedbackVecJ a₁ a₂ a₃ g₁ g₂ T 2 := by
  obtain ⟨h0, h1, h2⟩ := feedbackVecJ_eq_first_col g₁ g₂ h₁₂ h₁₃ h₂₃ hT.ne'
  rw [h0, h1, h2]
  have ht₁₂ : -a₁ * T ≠ -a₂ * T := fun h ↦ h₁₂ (by nlinarith [mul_right_cancel₀ hT.ne' h])
  have ht₁₃ : -a₁ * T ≠ -a₃ * T := fun h ↦ h₁₃ (by nlinarith [mul_right_cancel₀ hT.ne' h])
  have ht₂₃ : -a₂ * T ≠ -a₃ * T := fun h ↦ h₂₃ (by nlinarith [mul_right_cancel₀ hT.ne' h])
  have he1 : 0 < divDiff1 Real.exp (-a₁ * T) (-a₂ * T) := divDiff1_exp_pos ht₁₂
  have he2 : 0 < divDiff2 Real.exp (-a₁ * T) (-a₂ * T) (-a₃ * T) :=
    divDiff2_exp_pos ht₁₂ ht₁₃ ht₂₃
  exact ⟨Real.exp_pos _, by positivity, by positivity⟩

/-- Opitz representation of $D = A X$ at the 1-cycle fixed point
$X = \mathrm{fixedPointVec}(a_1, a_2, a_3, g_1, g_2, T, \lambda)$ in terms of
$\nu(z) = z \mu(z)$ (Proof of Proposition 3, line 446):
$$D = A X = \lambda T^{-1} \nu(T A) B = \begin{bmatrix}
  \lambda T^{-1} \nu(-a_1 T) \\
  \lambda g_1 \nu[-a_1 T, -a_2 T] \\
  \lambda g_1 g_2 T \nu[-a_1 T, -a_2 T, -a_3 T]
\end{bmatrix}.$$ -/
theorem feedbackVecD_eq_smul_opitzMatrix_nuAux {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) {T : ℝ} (lam : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (hT : T ≠ 0) :
    feedbackVecD a₁ a₂ a₃ g₁ g₂ (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) =
      (lam * T⁻¹) • (opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ nuAux (z * T)) *ᵥ inputVec) ∧
    feedbackVecD a₁ a₂ a₃ g₁ g₂ (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) =
      ![lam * T⁻¹ * nuAux (-a₁ * T),
        lam * g₁ * divDiff1 nuAux (-a₁ * T) (-a₂ * T),
        lam * g₁ * g₂ * T * divDiff2 nuAux (-a₁ * T) (-a₂ * T) (-a₃ * T)] := by
  have h1 : feedbackVecD a₁ a₂ a₃ g₁ g₂ (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) =
      (lam * T⁻¹) • (opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ nuAux (z * T)) *ᵥ inputVec) := by
    rw [feedbackVecD, fixedPointVec_eq_smul_opitzMatrix_mulVec a₁ a₂ a₃ g₁ g₂ hT lam,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← opitzMatrix_id g₁ g₂ h₁₂ h₂₃,
      ← opitzMatrix_mul g₁ g₂ _ _ h₁₂ h₁₃ h₂₃]
    have hfun : (fun z ↦ z * muAux (z * T)) = (fun z ↦ T⁻¹ * nuAux (z * T)) := by
      funext z
      dsimp [nuAux_def]
      field_simp
    rw [hfun, opitzMatrix_smul, Matrix.smul_mulVec, smul_smul]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hcancel1 (d : ℝ) :
      lam * T⁻¹ * (g₁ * (T * d) * 1 + nuAux (-a₂ * T) * 0 + 0 * 0) = lam * g₁ * d := by
    field_simp; ring
  have hcancel2 (d d' : ℝ) :
      lam * T⁻¹ * (g₁ * g₂ * (T ^ 2 * d) * 1 + g₂ * d' * 0 + nuAux (-a₃ * T) * 0) =
        lam * g₁ * g₂ * T * d := by
    field_simp; ring
  ext i
  fin_cases i
  · dsimp [opitzMatrix_def, inputVec_def, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three]
    dsimp
    ring
  · dsimp [opitzMatrix_def, inputVec_def, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three, divDiff1_comp_mul_right nuAux hT]
    dsimp
    exact hcancel1 _
  · dsimp [opitzMatrix_def, inputVec_def, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three, divDiff2_comp_mul_right nuAux hT]
    dsimp
    exact hcancel2 _ _

/-- **Proposition 3, strict negativity of $D = A X$ (`\label{th:feedback}`, lines 432–449)**:
for pairwise distinct $a_1, a_2, a_3 > 0$, $g_1, g_2 > 0$, $T > 0$, and $\lambda > 0$, all three
entries of $D = A X$ at $X = \mathrm{fixedPointVec}(a_1, a_2, a_3, g_1, g_2, T, \lambda)$
are strictly negative ($D < 0$). -/
theorem feedbackVecD_neg {a₁ a₂ a₃ g₁ g₂ T lam : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) (hlam : 0 < lam) :
    feedbackVecD a₁ a₂ a₃ g₁ g₂ (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) 0 < 0 ∧
    feedbackVecD a₁ a₂ a₃ g₁ g₂ (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) 1 < 0 ∧
    feedbackVecD a₁ a₂ a₃ g₁ g₂ (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) 2 < 0 := by
  have hD := (feedbackVecD_eq_smul_opitzMatrix_nuAux g₁ g₂ lam h₁₂ h₁₃ h₂₃ hT.ne').2
  rw [hD]
  have hz₁ : -a₁ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha₁) hT
  have hz₂ : -a₂ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha₂) hT
  have hz₃ : -a₃ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha₃) hT
  have ht₁₂ : -a₁ * T ≠ -a₂ * T := fun h ↦ h₁₂ (by nlinarith [mul_right_cancel₀ hT.ne' h])
  have ht₁₃ : -a₁ * T ≠ -a₃ * T := fun h ↦ h₁₃ (by nlinarith [mul_right_cancel₀ hT.ne' h])
  have ht₂₃ : -a₂ * T ≠ -a₃ * T := fun h ↦ h₂₃ (by nlinarith [mul_right_cancel₀ hT.ne' h])
  have hn0 : nuAux (-a₁ * T) < 0 := nuAux_neg_of_neg hz₁
  have hn1 : divDiff1 nuAux (-a₁ * T) (-a₂ * T) < 0 := divDiff1_nuAux_neg ht₁₂ hz₁ hz₂
  have hn2 : divDiff2 nuAux (-a₁ * T) (-a₂ * T) (-a₃ * T) < 0 :=
    divDiff2_nuAux_neg ht₁₂ ht₁₃ ht₂₃ hz₁ hz₂ hz₃
  refine ⟨?_, ?_, ?_⟩
  · dsimp
    exact mul_neg_of_pos_of_neg (by positivity) hn0
  · dsimp
    exact mul_neg_of_pos_of_neg (by positivity) hn1
  · dsimp
    exact mul_neg_of_pos_of_neg (by positivity) hn2

/-! ### Section III-C: Observability of $(\mathrm{e}^{T A}, C)$, Remark 1, and Zero-Slope Case -/

/-- Divided-difference telescope identity used in the observability determinant of
$(\mathrm{e}^{T A}, C)$:
$$f[z_1, z_3] = f[z_2, z_3] - (z_2 - z_1) f[z_1, z_2, z_3].$$ -/
private lemma divDiff1_sub_mul_divDiff2 (f : ℝ → ℝ) {z₁ z₂ z₃ : ℝ}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃) :
    divDiff1 f z₂ z₃ - (z₂ - z₁) * divDiff2 f z₁ z₂ z₃ = divDiff1 f z₁ z₃ := by
  have hd₁₂ : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have hd₁₃ : z₃ - z₁ ≠ 0 := sub_ne_zero.mpr h₁₃.symm
  have hd₂₃ : z₃ - z₂ ≠ 0 := sub_ne_zero.mpr h₂₃.symm
  simp only [divDiff2_def, divDiff1_def]
  field_simp
  ring

/-- **Observability of $(\mathrm{e}^{T A}, C)$ (Section III-C, line 469)**:
for pairwise distinct $a_1, a_2, a_3$, $g_1, g_2 \neq 0$, and $T \neq 0$, the discrete-time pair
$(\mathrm{e}^{T A}, C)$ is Kalman observable (`Matrix.IsObservable`). -/
theorem isObservable_exp_smul_plantMatrix_outputRow {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (hT : T ≠ 0) :
    Matrix.IsObservable (NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂)) outputRow := by
  let E := NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂)
  have hE : E = !![Real.exp (-a₁ * T), 0, 0;
      g₁ * T * divDiff1 Real.exp (-a₁ * T) (-a₂ * T), Real.exp (-a₂ * T), 0;
      g₁ * g₂ * T ^ 2 * divDiff2 Real.exp (-a₁ * T) (-a₂ * T) (-a₃ * T),
      g₂ * T * divDiff1 Real.exp (-a₂ * T) (-a₃ * T), Real.exp (-a₃ * T)] :=
    exp_smul_plantMatrix_apply g₁ g₂ h₁₂ h₁₃ h₂₃ hT
  have h00 : E 0 0 = Real.exp (-a₁ * T) := by rw [hE]; rfl
  have h01 : E 0 1 = 0 := by rw [hE]; rfl
  have h10 : E 1 0 = g₁ * T * divDiff1 Real.exp (-a₁ * T) (-a₂ * T) := by rw [hE]; rfl
  have h11 : E 1 1 = Real.exp (-a₂ * T) := by rw [hE]; rfl
  have h20 : E 2 0 = g₁ * g₂ * T ^ 2 * divDiff2 Real.exp (-a₁ * T) (-a₂ * T) (-a₃ * T) := by
    rw [hE]; rfl
  have h21 : E 2 1 = g₂ * T * divDiff1 Real.exp (-a₂ * T) (-a₃ * T) := by rw [hE]; rfl
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have hk0 : x 2 = 0 := by
    have h0 := congr_fun (hx 0) 0
    simp only [pow_zero, Matrix.mul_one, outputRow_mulVec_zero, outputCoord_apply,
      Pi.zero_apply] at h0
    exact h0
  have hk1 : E 2 0 * x 0 + E 2 1 * x 1 = 0 := by
    have h1 : ((outputRow * E ^ 1) *ᵥ x) 0 = 0 := congr_fun (hx 1) 0
    rw [pow_one, ← Matrix.mulVec_mulVec, outputRow_mulVec_zero, outputCoord_apply] at h1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hk0, mul_zero, add_zero] at h1
    exact h1
  have hk2 : E 2 0 * (E 0 0 * x 0) + E 2 1 * (E 1 0 * x 0 + E 1 1 * x 1) = 0 := by
    have h2 : ((outputRow * E ^ 2) *ᵥ x) 0 = 0 := congr_fun (hx 2) 0
    rw [sq, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      outputRow_mulVec_zero, outputCoord_apply] at h2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h01, hk0, mul_zero, zero_mul,
      add_zero] at h2
    rw [hk1, mul_zero, add_zero] at h2
    exact h2
  have hcomb : (E 2 1 * E 1 0 - E 2 0 * (E 1 1 - E 0 0)) * x 0 = 0 := by
    calc (E 2 1 * E 1 0 - E 2 0 * (E 1 1 - E 0 0)) * x 0
        = (E 2 0 * (E 0 0 * x 0) + E 2 1 * (E 1 0 * x 0 + E 1 1 * x 1)) -
            E 1 1 * (E 2 0 * x 0 + E 2 1 * x 1) := by ring
      _ = 0 - E 1 1 * 0 := by rw [hk2, hk1]
      _ = 0 := by ring
  have ht₁₂ : -a₁ * T ≠ -a₂ * T := fun h ↦ h₁₂ (by nlinarith [mul_right_cancel₀ hT h])
  have ht₁₃ : -a₁ * T ≠ -a₃ * T := fun h ↦ h₁₃ (by nlinarith [mul_right_cancel₀ hT h])
  have ht₂₃ : -a₂ * T ≠ -a₃ * T := fun h ↦ h₂₃ (by nlinarith [mul_right_cancel₀ hT h])
  have hdet_obs : E 2 1 * E 1 0 - E 2 0 * (E 1 1 - E 0 0) =
      g₁ * g₂ * T ^ 2 *
        divDiff1 Real.exp (-a₁ * T) (-a₂ * T) *
        divDiff1 Real.exp (-a₁ * T) (-a₃ * T) := by
    rw [h00, h10, h11, h20, h21]
    have hdiff11 : Real.exp (-a₂ * T) - Real.exp (-a₁ * T) =
        (-a₂ * T - -a₁ * T) * divDiff1 Real.exp (-a₁ * T) (-a₂ * T) := by
      have hd : -a₂ * T - -a₁ * T ≠ 0 := sub_ne_zero.mpr ht₁₂.symm
      rw [divDiff1_def, mul_div_cancel₀ _ hd]
    have htel := divDiff1_sub_mul_divDiff2 Real.exp ht₁₂ ht₁₃ ht₂₃
    calc g₂ * T * divDiff1 Real.exp (-a₂ * T) (-a₃ * T) *
          (g₁ * T * divDiff1 Real.exp (-a₁ * T) (-a₂ * T)) -
        g₁ * g₂ * T ^ 2 * divDiff2 Real.exp (-a₁ * T) (-a₂ * T) (-a₃ * T) *
          (Real.exp (-a₂ * T) - Real.exp (-a₁ * T))
        = g₁ * g₂ * T ^ 2 * divDiff1 Real.exp (-a₁ * T) (-a₂ * T) *
          (divDiff1 Real.exp (-a₂ * T) (-a₃ * T) -
            (-a₂ * T - -a₁ * T) * divDiff2 Real.exp (-a₁ * T) (-a₂ * T) (-a₃ * T)) := by
          rw [hdiff11]; ring
      _ = g₁ * g₂ * T ^ 2 *
          divDiff1 Real.exp (-a₁ * T) (-a₂ * T) *
          divDiff1 Real.exp (-a₁ * T) (-a₃ * T) := by
          rw [htel]
  have hdet_ne : E 2 1 * E 1 0 - E 2 0 * (E 1 1 - E 0 0) ≠ 0 := by
    rw [hdet_obs]
    have he12 : divDiff1 Real.exp (-a₁ * T) (-a₂ * T) ≠ 0 := (divDiff1_exp_pos ht₁₂).ne'
    have he13 : divDiff1 Real.exp (-a₁ * T) (-a₃ * T) ≠ 0 := (divDiff1_exp_pos ht₁₃).ne'
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hg₁ hg₂) (pow_ne_zero 2 hT)) he12) he13
  have hx0 : x 0 = 0 := (mul_eq_zero.mp hcomb).resolve_left hdet_ne
  have hE21_ne : E 2 1 ≠ 0 := by
    rw [h21]
    exact mul_ne_zero (mul_ne_zero hg₂ hT) (divDiff1_exp_pos ht₂₃).ne'
  have hx1 : x 1 = 0 := by
    rw [hx0, mul_zero, zero_add] at hk1
    exact (mul_eq_zero.mp hk1).resolve_left hE21_ne
  ext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hk0

/-- **Remark 1, negative feedback property (Section III-C, lines 473–476)**:
for all feasible modulation slopes $F'(z_0) \le 0$ and $\Phi'(z_0) \ge 0$, the feedback gain
vector $K = F'(z_0) J + \Phi'(z_0) D$ is entrywise non-positive ($K \le 0$). -/
theorem feedbackGainVec_nonpos {a₁ a₂ a₃ g₁ g₂ T Φ' F' lam : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) (hlam : 0 < lam)
    (hF' : F' ≤ 0) (hΦ' : 0 ≤ Φ') (i : Fin 3) :
    feedbackGainVec a₁ a₂ a₃ g₁ g₂ T Φ' F' (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) i ≤ 0 := by
  obtain ⟨hJ0, hJ1, hJ2⟩ := feedbackVecJ_pos h₁₂ h₁₃ h₂₃ hg₁ hg₂ hT
  obtain ⟨hD0, hD1, hD2⟩ := feedbackVecD_neg h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂ hT hlam
  fin_cases i <;> dsimp [feedbackGainVec] <;> nlinarith

/-- Strict negative feedback ($K < 0$ entrywise) whenever $F'(z_0) \le 0$, $\Phi'(z_0) \ge 0$, and
at least one slope is nonzero (Remark 1, lines 473–476). -/
theorem feedbackGainVec_neg {a₁ a₂ a₃ g₁ g₂ T Φ' F' lam : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) (hlam : 0 < lam)
    (hF' : F' ≤ 0) (hΦ' : 0 ≤ Φ') (hstrict : F' < 0 ∨ 0 < Φ') (i : Fin 3) :
    feedbackGainVec a₁ a₂ a₃ g₁ g₂ T Φ' F' (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) i < 0 := by
  obtain ⟨hJ0, hJ1, hJ2⟩ := feedbackVecJ_pos h₁₂ h₁₃ h₂₃ hg₁ hg₂ hT
  obtain ⟨hD0, hD1, hD2⟩ := feedbackVecD_neg h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂ hT hlam
  fin_cases i <;> dsimp [feedbackGainVec] <;> (rcases hstrict with hF_lt | hΦ_gt <;> nlinarith)

/-! ### Section III-C: Lemma 1 ($3 \times 3$ Schur Stability Criterion of [FGL98]) -/

/-- The $(1, 1)$ second-order principal minor $m_{11}(A) = a_{22} a_{33} - a_{23} a_{32}$
(Lemma 1, line 486). -/
def principalMinor11 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := A 1 1 * A 2 2 - A 1 2 * A 2 1

/-- The $(2, 2)$ second-order principal minor $m_{22}(A) = a_{11} a_{33} - a_{31} a_{13}$
(Lemma 1, line 487). -/
def principalMinor22 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := A 0 0 * A 2 2 - A 2 0 * A 0 2

/-- The $(3, 3)$ second-order principal minor $m_{33}(A) = a_{11} a_{22} - a_{21} a_{12}$
(Lemma 1, line 488). -/
def principalMinor33 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := A 0 0 * A 1 1 - A 1 0 * A 0 1

/-- The sum of second-order principal minors
$M(A) = m_{11}(A) + m_{22}(A) + m_{33}(A)$ (Lemma 1, line 483). -/
def principalMinorSumM (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  principalMinor11 A + principalMinor22 A + principalMinor33 A

theorem principalMinorSumM_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    principalMinorSumM A = principalMinor11 A + principalMinor22 A + principalMinor33 A := rfl

/-- Compatibility between the paper's $M(A) = m_{11}(A) + m_{22}(A) + m_{33}(A)$ and the canonical
`Matrix.principalMinorSum A 2`. -/
theorem principalMinorSumM_eq_principalMinorSum_two (A : Matrix (Fin 3) (Fin 3) ℝ) :
    principalMinorSumM A = A.principalMinorSum 2 := by
  rw [Matrix.principalMinorSum_two_fin_three, principalMinorSumM, principalMinor11,
    principalMinor22, principalMinor33]
  ring

/-- **Lemma 1 (`\label{lm:Schur}`, Theorem 3.1 of [FGL98], lines 482–496)**:
a real $3 \times 3$ matrix $A$ is Schur stable if and only if:
1. $|\det A| < 1$,
2. $|\mathrm{tr} A + \det A| < 1 + M(A)$, and
3. $|\mathrm{tr} A \cdot \det A - M(A)| < 1 - (\det A)^2$. -/
theorem isSchurStable_iff_fgl (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.IsSchurStable ↔
      |A.det| < 1 ∧
      |A.trace + A.det| < 1 + principalMinorSumM A ∧
      |A.trace * A.det - principalMinorSumM A| < 1 - A.det ^ 2 := by
  rw [Matrix.isSchurStable_fin_three_iff_jury, ← principalMinorSumM_eq_principalMinorSum_two,
    abs_lt (a := A.trace + A.det), mul_comm A.det A.trace]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h3, ⟨by linarith, by linarith⟩, h4⟩
  · rintro ⟨h3, ⟨h2, h1⟩, h4⟩
    exact ⟨by linarith, by linarith, h3, h4⟩

/-- For pairwise distinct $a_1, a_2, a_3 > 0$ and $T > 0$, the open-loop transition matrix
$\mathrm{e}^{T A}$ is Schur stable (Section III-C, line 479). -/
theorem isSchurStable_exp_smul_plantMatrix {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) {T : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    (NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂)).IsSchurStable := by
  let E := NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂)
  have hE : E = opitzMatrix a₁ a₂ a₃ g₁ g₂ (fun z ↦ Real.exp (z * T)) :=
    exp_smul_plantMatrix_eq_opitzMatrix g₁ g₂ T h₁₂ h₁₃ h₂₃
  let e₁ := Real.exp (-a₁ * T)
  let e₂ := Real.exp (-a₂ * T)
  let e₃ := Real.exp (-a₃ * T)
  have he₁_pos : 0 < e₁ := Real.exp_pos _
  have he₂_pos : 0 < e₂ := Real.exp_pos _
  have he₃_pos : 0 < e₃ := Real.exp_pos _
  have he₁_lt : e₁ < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha₁) hT)
  have he₂_lt : e₂ < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha₂) hT)
  have he₃_lt : e₃ < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha₃) hT)
  have htr : E.trace = e₁ + e₂ + e₃ := trace_exp_smul_plantMatrix g₁ g₂ T h₁₂ h₁₃ h₂₃
  have hdet : E.det = e₁ * e₂ * e₃ := by
    rw [det_exp_smul_plantMatrix g₁ g₂ T h₁₂ h₁₃ h₂₃]
    dsimp [e₁, e₂, e₃]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hM : principalMinorSumM E = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := by
    rw [hE]
    simp only [principalMinorSumM, principalMinor11, principalMinor22, principalMinor33,
      opitzMatrix_def, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
    dsimp [e₁, e₂, e₃]
    ring
  rw [isSchurStable_iff_fgl, htr, hdet, hM]
  have h12_lt : e₁ * e₂ < 1 := by nlinarith
  have h13_lt : e₁ * e₃ < 1 := by nlinarith
  have h23_lt : e₂ * e₃ < 1 := by nlinarith
  have h123_lt : e₁ * e₂ * e₃ < 1 := by nlinarith
  refine ⟨abs_lt.mpr ⟨by linarith [mul_pos (mul_pos he₁_pos he₂_pos) he₃_pos], h123_lt⟩,
    abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
  · have hpos : 0 < (1 + e₁) * (1 + e₂) * (1 + e₃) := by positivity
    linarith
  · have hpos : 0 < (1 - e₁) * (1 - e₂) * (1 - e₃) :=
      mul_pos (mul_pos (sub_pos.mpr he₁_lt) (sub_pos.mpr he₂_lt)) (sub_pos.mpr he₃_lt)
    linarith
  · have hpos : 0 < (1 - e₁ * e₂) * (1 - e₁ * e₃) * (1 - e₂ * e₃) :=
      mul_pos (mul_pos (sub_pos.mpr h12_lt) (sub_pos.mpr h13_lt)) (sub_pos.mpr h23_lt)
    linarith
  · have h1 : 0 < (1 - e₁ * e₂ * e₃) * (1 + e₁ * e₂ * e₃) :=
      mul_pos (sub_pos.mpr h123_lt) (by positivity)
    have h2 : 0 < e₁ * e₂ * (1 - e₃) * (1 + e₃) :=
      mul_pos (mul_pos (mul_pos he₁_pos he₂_pos) (sub_pos.mpr he₃_lt)) (by positivity)
    have h3 : 0 < e₁ * e₃ * (1 - e₂) * (1 + e₂) :=
      mul_pos (mul_pos (mul_pos he₁_pos he₃_pos) (sub_pos.mpr he₂_lt)) (by positivity)
    have h4 : 0 < e₂ * e₃ * (1 - e₁) * (1 + e₁) :=
      mul_pos (mul_pos (mul_pos he₂_pos he₃_pos) (sub_pos.mpr he₁_lt)) (by positivity)
    linarith

/-- Zero-slope Schur stability (Section III-C, line 479): when $F'(z_0) = 0$ and $\Phi'(z_0) = 0$,
the Jacobian $Q'(X) = \mathrm{e}^{T A}$ is Schur stable. -/
theorem isSchurStable_impulseMapJacobian_zero_slopes {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) {T : ℝ}
    (X : Fin 3 → ℝ) (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T 0 0 X).IsSchurStable := by
  have heq : impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T 0 0 X =
      NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂) := by
    ext i j
    simp [impulseMapJacobian, vecMulOutputRow]
  rw [heq]
  exact isSchurStable_exp_smul_plantMatrix g₁ g₂ h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hT

/-! ### Section III-C: Proposition 4 (Trace, Determinant, and Minor Sum of $Q'(X)$) -/

/-- **Proposition 4, trace formula (`\label{th:Jacobian}`, lines 519–521)**:
$$\mathrm{tr} Q'(X) = \mathrm{tr}(\mathrm{e}^{T A}) +
  F'(z_0) J_2 + \Phi'(z_0) D_2.$$ -/
theorem trace_impulseMapJacobian (a₁ a₂ a₃ g₁ g₂ T Φ' F' : ℝ) (X : Fin 3 → ℝ) :
    (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F' X).trace =
      (NormedSpace.exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂)).trace +
        (F' * feedbackVecJ a₁ a₂ a₃ g₁ g₂ T 2 + Φ' * feedbackVecD a₁ a₂ a₃ g₁ g₂ X 2) := by
  rw [impulseMapJacobian_eq_exp_add_feedback, Matrix.trace_add]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    (vecMulOutputRow_apply _ 0).1, (vecMulOutputRow_apply _ 1).2.1,
    (vecMulOutputRow_apply _ 2).2.2, feedbackGainVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cancellation identity $C \mathrm{e}^{-T A} J = C \mathrm{e}^{-T A} \mathrm{e}^{T A} B = C B = 0$
used in the determinant derivation of Proposition 4 (line 509). -/
theorem outputCoord_exp_neg_mulVec_feedbackVecJ (a₁ a₂ a₃ g₁ g₂ T : ℝ) :
    outputCoord
      (NormedSpace.exp ((-T) • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
        feedbackVecJ a₁ a₂ a₃ g₁ g₂ T) = 0 := by
  rw [feedbackVecJ, Matrix.mulVec_mulVec, neg_smul,
    Matrix.exp_neg_mul_exp (T • plantMatrix a₁ a₂ a₃ g₁ g₂), Matrix.one_mulVec]
  exact outputCoord_inputVec

/-- Determinant of a rank-1 column-2 perturbation of the $3 \times 3$ identity matrix:
$\det(I_3 + w C) = 1 + C w = 1 + w_2$. -/
private lemma det_one_add_vecMulOutputRow (w : Fin 3 → ℝ) :
    (1 + vecMulOutputRow w).det = 1 + outputCoord w := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.one_apply, outputCoord_apply,
    (vecMulOutputRow_apply w 0).1, (vecMulOutputRow_apply w 0).2.1, (vecMulOutputRow_apply w 0).2.2,
    (vecMulOutputRow_apply w 1).1, (vecMulOutputRow_apply w 1).2.1, (vecMulOutputRow_apply w 1).2.2,
    (vecMulOutputRow_apply w 2).1, (vecMulOutputRow_apply w 2).2.1, (vecMulOutputRow_apply w 2).2.2]
  norm_num

/-- **Proposition 4, determinant formula (`\label{th:Jacobian}`, lines 503–522)**:
$$\det Q'(X) = \mathrm{e}^{-(a_1 + a_2 + a_3) T}
  \big(1 + C \mathrm{e}^{-T A} A X \Phi'(z_0)\big).$$ -/
theorem det_impulseMapJacobian {a₁ a₂ a₃ : ℝ} (g₁ g₂ T Φ' F' : ℝ) (X : Fin 3 → ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) :
    (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F' X).det =
      Real.exp (-(a₁ + a₂ + a₃) * T) *
        (1 + outputCoord (NormedSpace.exp ((-T) • plantMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
          feedbackVecD a₁ a₂ a₃ g₁ g₂ X) * Φ') := by
  let A := plantMatrix a₁ a₂ a₃ g₁ g₂
  let E := NormedSpace.exp (T • A)
  let Einv := NormedSpace.exp ((-T) • A)
  let K := feedbackGainVec a₁ a₂ a₃ g₁ g₂ T Φ' F' X
  have hEEinv : E * Einv = 1 := by
    change NormedSpace.exp (T • A) * NormedSpace.exp ((-T) • A) = 1
    rw [neg_smul]
    exact Matrix.exp_mul_exp_neg (T • A)
  have hfact : impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F' X =
      E * (1 + vecMulOutputRow (Einv *ᵥ K)) := by
    rw [impulseMapJacobian_eq_exp_add_feedback, Matrix.mul_add, Matrix.mul_one,
      ← mul_vecMulOutputRow, ← Matrix.mul_assoc, hEEinv, Matrix.one_mul]
  rw [hfact, Matrix.det_mul, det_exp_smul_plantMatrix g₁ g₂ T h₁₂ h₁₃ h₂₃,
    det_one_add_vecMulOutputRow]
  congr 1
  dsimp only [K, feedbackGainVec, outputCoord_apply]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hJ0 : (Einv *ᵥ feedbackVecJ a₁ a₂ a₃ g₁ g₂ T) 2 = 0 :=
    outputCoord_exp_neg_mulVec_feedbackVecJ a₁ a₂ a₃ g₁ g₂ T
  rw [hJ0, mul_zero, zero_add, mul_comm]

/-- The linear coefficient functional $\psi(v)$ of Proposition 4 (lines 529–535):
$$\psi(v) = (\mathrm{e}^{-a_1 T} + \mathrm{e}^{-a_2 T}) v_3 -
  g_2 T \big(\mathrm{e}[-a_2 T, -a_3 T] v_2 + g_1 T \mathrm{e}[-a_1 T, -a_2 T, -a_3 T] v_1\big).$$
-/
noncomputable def psiLinearForm (a₁ a₂ a₃ g₁ g₂ T : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (Real.exp (-a₁ * T) + Real.exp (-a₂ * T)) * v 2 -
    g₂ * T *
      (divDiff1 Real.exp (-a₂ * T) (-a₃ * T) * v 1 +
        g₁ * T * divDiff2 Real.exp (-a₁ * T) (-a₂ * T) (-a₃ * T) * v 0)

/-- The coefficient $\psi_1 = \psi(J)$ of $F'(z_0)$ in $M(Q'(X))$ (Proposition 4, lines 529–531). -/
noncomputable def psi1Coeff (a₁ a₂ a₃ g₁ g₂ T : ℝ) : ℝ :=
  psiLinearForm a₁ a₂ a₃ g₁ g₂ T (feedbackVecJ a₁ a₂ a₃ g₁ g₂ T)

theorem psi1Coeff_def (a₁ a₂ a₃ g₁ g₂ T : ℝ) :
    psi1Coeff a₁ a₂ a₃ g₁ g₂ T =
      (Real.exp (-a₁ * T) + Real.exp (-a₂ * T)) * feedbackVecJ a₁ a₂ a₃ g₁ g₂ T 2 -
        g₂ * T *
          (divDiff1 Real.exp (-a₂ * T) (-a₃ * T) * feedbackVecJ a₁ a₂ a₃ g₁ g₂ T 1 +
            g₁ * T * divDiff2 Real.exp (-a₁ * T) (-a₂ * T) (-a₃ * T) *
              feedbackVecJ a₁ a₂ a₃ g₁ g₂ T 0) :=
  rfl

/-- The coefficient $\psi_2 = \psi(D)$ of $\Phi'(z_0)$ in $M(Q'(X))$ (Proposition 4, lines
532–534). -/
noncomputable def psi2Coeff (a₁ a₂ a₃ g₁ g₂ T : ℝ) (X : Fin 3 → ℝ) : ℝ :=
  psiLinearForm a₁ a₂ a₃ g₁ g₂ T (feedbackVecD a₁ a₂ a₃ g₁ g₂ X)

theorem psi2Coeff_def (a₁ a₂ a₃ g₁ g₂ T : ℝ) (X : Fin 3 → ℝ) :
    psi2Coeff a₁ a₂ a₃ g₁ g₂ T X =
      (Real.exp (-a₁ * T) + Real.exp (-a₂ * T)) * feedbackVecD a₁ a₂ a₃ g₁ g₂ X 2 -
        g₂ * T *
          (divDiff1 Real.exp (-a₂ * T) (-a₃ * T) * feedbackVecD a₁ a₂ a₃ g₁ g₂ X 1 +
            g₁ * T * divDiff2 Real.exp (-a₁ * T) (-a₂ * T) (-a₃ * T) *
              feedbackVecD a₁ a₂ a₃ g₁ g₂ X 0) :=
  rfl

/-- **Proposition 4, second-order principal minor sum formula (`\label{th:Jacobian}`,
lines 527–535)**:
$$M(Q'(X)) = \mathrm{e}^{-(a_1 + a_2) T} + \mathrm{e}^{-(a_1 + a_3) T} +
  \mathrm{e}^{-(a_2 + a_3) T} + \psi_1 F'(z_0) + \psi_2 \Phi'(z_0).$$ -/
theorem principalMinorSumM_impulseMapJacobian {a₁ a₂ a₃ : ℝ} (g₁ g₂ : ℝ) {T : ℝ}
    (Φ' F' : ℝ) (X : Fin 3 → ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (hT : T ≠ 0) :
    principalMinorSumM (impulseMapJacobian a₁ a₂ a₃ g₁ g₂ T Φ' F' X) =
      Real.exp (-(a₁ + a₂) * T) + Real.exp (-(a₁ + a₃) * T) + Real.exp (-(a₂ + a₃) * T) +
        (psi1Coeff a₁ a₂ a₃ g₁ g₂ T * F' + psi2Coeff a₁ a₂ a₃ g₁ g₂ T X * Φ') := by
  rw [impulseMapJacobian_eq_exp_add_feedback,
    exp_smul_plantMatrix_apply g₁ g₂ h₁₂ h₁₃ h₂₃ hT]
  simp only [principalMinorSumM, principalMinor11, principalMinor22, principalMinor33,
    Matrix.add_apply, vecMulOutputRow, outputRow_def, of_apply, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons]
  have he12 : Real.exp (-(a₁ + a₂) * T) = Real.exp (-a₁ * T) * Real.exp (-a₂ * T) := by
    rw [← Real.exp_add]; congr 1; ring
  have he13 : Real.exp (-(a₁ + a₃) * T) = Real.exp (-a₁ * T) * Real.exp (-a₃ * T) := by
    rw [← Real.exp_add]; congr 1; ring
  have he23 : Real.exp (-(a₂ + a₃) * T) = Real.exp (-a₂ * T) * Real.exp (-a₃ * T) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he12, he13, he23]
  dsimp only [feedbackGainVec, psi1Coeff, psi2Coeff, psiLinearForm, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

end Papers.arxiv_2305_11136
