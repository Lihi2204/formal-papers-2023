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

public import «Papers».arxiv_2302_06265.PreFilter
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pre-Filter Error Decomposition, Noise Model, and Stochastic Covariance Propagation

Lean 4 formalization of the pre-filter quaternion error decomposition, Lipschitz and uniform
bounds on $\nu_\nu$, the linear sensor noise state-space matrices, the GNSS velocity-error
expectation and covariance propagation (`\eqref{eq:Eve}`, `\eqref{eq:Rv}`, `\eqref{eq:bar_R_vk}`),
the Jacobian $J_\Theta$ of $f_\Theta$ and its uniform bound under Assumption 2, first-order linear
error covariance propagation through $J_{\xi_e}$, $J_\Theta$, and $M(q_1)$, and singularity of the
unregularized quaternion covariance from Nicola Mimmo and Matteo Zanzi,
*High-Performance Motorbike Lean Angle Estimation* (`arXiv:2302.06265`).

## Main declarations

- **Error decomposition & Lipschitz/uniform bounds**:
  `Papers.«arxiv-2302.06265».nuModelMismatch`, `Papers.«arxiv-2302.06265».nuSensorEst`,
  `Papers.«arxiv-2302.06265».nu_eq_nuSensorEst_add_nuModelMismatch`,
  `Papers.«arxiv-2302.06265».abs_nuSensorEst_le_two`,
  `Papers.«arxiv-2302.06265».norm_nuSensorEst_le_two`,
  `Papers.«arxiv-2302.06265».norm_nuSensorEst_le_lip`.
- **Sensor noise model & singular quaternion covariance**:
  `Papers.«arxiv-2302.06265».sensorNoiseA`, `Papers.«arxiv-2302.06265».sensorNoiseB`,
  `Papers.«arxiv-2302.06265».sensorNoiseC`, `Papers.«arxiv-2302.06265».sensorNoiseD`,
  `Papers.«arxiv-2302.06265».sensorNoiseCov`, `Papers.«arxiv-2302.06265».posDef_sensorNoiseCov`,
  `Papers.«arxiv-2302.06265».sensorNoiseA_mulVec`,
  `Papers.«arxiv-2302.06265».sensorNoiseB_mulVec`,
  `Papers.«arxiv-2302.06265».sensorNoiseC_mulVec`,
  `Papers.«arxiv-2302.06265».sensorNoiseD_mulVec`,
  `Papers.«arxiv-2302.06265».sensorNoiseD_mul_cov_mul_transpose`,
  `Papers.«arxiv-2302.06265».vecMean_sensorNoise_gnss`,
  `Papers.«arxiv-2302.06265».vecCov_sensorNoise_gnss`,
  `Papers.«arxiv-2302.06265».nuEstCov`, `Papers.«arxiv-2302.06265».posSemidef_nuEstCov`,
  `Papers.«arxiv-2302.06265».nuEstCov_mulVec_self`,
  `Papers.«arxiv-2302.06265».nuEstCov_det_eq_zero`.
- **Stochastic mean & covariance of GNSS velocity estimation error**:
  `Papers.«arxiv-2302.06265».vecMean_velEstErr`, `Papers.«arxiv-2302.06265».vecMean_velEstErr_eq`,
  `Papers.«arxiv-2302.06265».vecCov_velEstErr_of_isVecUncorrelated`,
  `Papers.«arxiv-2302.06265».vecCov_velEstErr`,
  `Papers.«arxiv-2302.06265».vecCov_velEstErr_of_sensorNoise`,
  `Papers.«arxiv-2302.06265».posSemidef_velEstCov`,
  `Papers.«arxiv-2302.06265».abs_velEstCov_le_sup`,
  `Papers.«arxiv-2302.06265».quadForm_velEstCov_le_sup`,
  `Papers.«arxiv-2302.06265».not_velEstCov_le_rightEndpoint`.
- **Jacobian $J_\Theta$ & first-order linear propagation**:
  `Papers.«arxiv-2302.06265».phiAvNumGrad`, `Papers.«arxiv-2302.06265».phiAvDenGrad`,
  `Papers.«arxiv-2302.06265».fThetaJac`, `Papers.«arxiv-2302.06265».hasFDerivAt_fTheta`,
  `Papers.«arxiv-2302.06265».abs_fThetaJac_le_of_nonBallisticCond`,
  `Papers.«arxiv-2302.06265».vecMean_firstOrder_prop`,
  `Papers.«arxiv-2302.06265».vecCov_firstOrder_prop`,
  `Papers.«arxiv-2302.06265».vecCov_xiEstErr_firstOrder`,
  `Papers.«arxiv-2302.06265».vecCov_thetaEstErr_firstOrder`,
  `Papers.«arxiv-2302.06265».vecCov_quatLinear_eq_nuEstCov`,
  `Papers.«arxiv-2302.06265».not_biasSubtracted_firstOrder_cov`,
  `Papers.«arxiv-2302.06265».not_secondMoment_eq_zero_of_const_bias`.

## Source correspondence

- Section 3.3 (`\label{sec:Rec Err Analysis}`, `\eqref{eq:q_1}`–`\eqref{eq:nu_nu_m}`, lines
  598–635): `nuModelMismatch`, `nuSensorEst`, `nu_eq_nuSensorEst_add_nuModelMismatch`,
  `abs_nuSensorEst_le_two`, `norm_nuSensorEst_le_two`, `norm_nuSensorEst_le_lip`.
- Section 4.1.1 (`\label{eq:GenSensorModel}`, lines 655–686, 696): `sensorNoiseA`, `sensorNoiseB`,
  `sensorNoiseC`, `sensorNoiseD`, `sensorNoiseCov`, `posDef_sensorNoiseCov`, `sensorNoiseA_mulVec`,
  `sensorNoiseB_mulVec`, `sensorNoiseC_mulVec`, `sensorNoiseD_mulVec`,
  `sensorNoiseD_mul_cov_mul_transpose`, `vecMean_sensorNoise_gnss`, `vecCov_sensorNoise_gnss`.
- Section 4.1.2 (`\eqref{eq:Eve}`, `\eqref{eq:Rv}`, `\eqref{eq:bar_R_vk}`, lines 687–785):
  `vecMean_velEstErr`, `vecMean_velEstErr_eq`, `vecCov_velEstErr`,
  `vecCov_velEstErr_of_sensorNoise`, `posSemidef_velEstCov`, `abs_velEstCov_le_sup`,
  `quadForm_velEstCov_le_sup`, `not_velEstCov_le_rightEndpoint`.
- Section 4.1.3–4.1.4 (`\eqref{eq:tildexie}`, `\eqref{eq:Rnu_singular}`, lines 787–861):
  `fThetaJac`, `hasFDerivAt_fTheta`, `abs_fThetaJac_le_of_nonBallisticCond`,
  `vecCov_firstOrder_prop`, `vecCov_xiEstErr_firstOrder`, `vecCov_thetaEstErr_firstOrder`,
  `vecCov_quatLinear_eq_nuEstCov`, `nuEstCov`, `nuEstCov_mulVec_self`, `nuEstCov_det_eq_zero`,
  `not_biasSubtracted_firstOrder_cov`, `not_secondMoment_eq_zero_of_const_bias`.

## Formalization Notes

- Section 4.1.2 Eq. (27) (`\eqref{eq:bar_R_vk}`, lines 771–776, 872): the source claims
  $\bar{R}_{vk} = R_v((k+1)\tau)$ upper-bounds $R_v(t)$ on $[k\tau, (k+1)\tau)$. This fails in
  Loewner order (`not_velEstCov_le_rightEndpoint` gives $n = 3$, $\tau = 1$, $R_{\nu_s} = R^{-1} =
  I_3$, $x = \mathtt{col}(e_0, -e_0)$ with $x^\top R_v(0) x = 9/2 > 3/2 = x^\top R_v(1) x$);
  `abs_velEstCov_le_sup` and `quadForm_velEstCov_le_sup` prove the repaired uniform upper bounds
  across $[0, \tau]$.
- Section 4.1.3–4.1.4 (lines 804, 851, 855): lines 804 and 851 write
  $R_{\xi_e} \approx J_{\xi_e} R_v J_{\xi_e}^\top -
  \mathrm{E}[\tilde{\xi}_e]\mathrm{E}[\tilde{\xi}_e^\top]$
  and $R_\Theta \approx J_\Theta \mathtt{blkdiag}(R_{\nu_a}, R_{\xi_e}, 0) J_\Theta^\top -
  \mathrm{E}^2[\tilde{\Theta}_{\mathrm{av}}]$, double-subtracting the mean outer product from
  already centered covariances (`not_biasSubtracted_firstOrder_cov` exhibits a negative diagonal
  $-1 < 0$ on a deterministic vector); line 855 writes $\mathrm{E}[\tilde{\mathtt{g}}^2] = 0$
  where centered variance $\mathrm{Var}(\tilde{\mathtt{g}}) = 0$ is meant
  (`not_secondMoment_eq_zero_of_const_bias` refutes it for any constant $\tilde{\mathtt{g}} \ne 0$).
  `vecCov_xiEstErr_firstOrder` and `vecCov_thetaEstErr_firstOrder` prove the repaired centered
  covariance identities.
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix
open MeasureTheory ProbabilityTheory

/-! ### Error decomposition and Lipschitz/uniform bounds (Section 3.3) -/

/-- Model-mismatch quaternion error $\nu_{\mathrm{m}}(t) =
\bar{h}(f_\Theta(a(t), \xi_e(t), \mathtt{g})) - q(t)$ due to non-coordinated motion. -/
def nuModelMismatch (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) (q : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  eulerToQuat (fTheta a ξe gMag) - q

theorem nuModelMismatch_def (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) (q : Fin 4 → ℝ) :
    nuModelMismatch a ξe gMag q = eulerToQuat (fTheta a ξe gMag) - q := by
  unfold nuModelMismatch; rfl

@[simp]
theorem nuModelMismatch_apply (a : Fin 3 → ℝ) (ξe : Fin 6 → ℝ) (gMag : ℝ) (q : Fin 4 → ℝ)
    (i : Fin 4) :
    nuModelMismatch a ξe gMag q i = (eulerToQuat (fTheta a ξe gMag) - q) i := by
  unfold nuModelMismatch; rfl

/-- Sensor- and pre-filter-induced quaternion error $\nu_\nu(t, \nu_a, \tilde{\xi}_e,
\tilde{\mathtt{g}}) = \bar{h}(f_\Theta(y_a, \hat{\xi}_e, \hat{\mathtt{g}})) -
\bar{h}(f_\Theta(y_a - \nu_a, \hat{\xi}_e - \tilde{\xi}_e, \hat{\mathtt{g}} - \tilde{\mathtt{g}}))$.
-/
def nuSensorEst (ya nuA : Fin 3 → ℝ) (xiEHat xiETilde : Fin 6 → ℝ) (gHat gTilde : ℝ) :
    Fin 4 → ℝ :=
  eulerToQuat (fTheta ya xiEHat gHat) -
    eulerToQuat (fTheta (ya - nuA) (xiEHat - xiETilde) (gHat - gTilde))

theorem nuSensorEst_def (ya nuA : Fin 3 → ℝ) (xiEHat xiETilde : Fin 6 → ℝ) (gHat gTilde : ℝ) :
    nuSensorEst ya nuA xiEHat xiETilde gHat gTilde =
      eulerToQuat (fTheta ya xiEHat gHat) -
        eulerToQuat (fTheta (ya - nuA) (xiEHat - xiETilde) (gHat - gTilde)) := by
  unfold nuSensorEst; rfl

@[simp]
theorem nuSensorEst_apply (ya nuA : Fin 3 → ℝ) (xiEHat xiETilde : Fin 6 → ℝ) (gHat gTilde : ℝ)
    (i : Fin 4) :
    nuSensorEst ya nuA xiEHat xiETilde gHat gTilde i =
      (eulerToQuat (fTheta ya xiEHat gHat) -
        eulerToQuat (fTheta (ya - nuA) (xiEHat - xiETilde) (gHat - gTilde))) i := by
  unfold nuSensorEst; rfl

/-- Exact error decomposition $\nu = q_1 - q = \nu_\nu(t, \nu_a, \tilde{\xi}_e, \tilde{\mathtt{g}})
+ \nu_{\mathrm{m}}(t)$. -/
theorem nu_eq_nuSensorEst_add_nuModelMismatch {a ya nuA : Fin 3 → ℝ}
    {xiE xiEHat xiETilde : Fin 6 → ℝ} {gMag gHat gTilde : ℝ} (q : Fin 4 → ℝ)
    (hya : ya - nuA = a) (hxi : xiEHat - xiETilde = xiE) (hg : gHat - gTilde = gMag) :
    eulerToQuat (fTheta ya xiEHat gHat) - q =
      nuSensorEst ya nuA xiEHat xiETilde gHat gTilde + nuModelMismatch a xiE gMag q := by
  rw [nuSensorEst_def, nuModelMismatch_def, hya, hxi, hg, sub_add_sub_cancel]

/-- Uniform componentwise bound $|\nu_\nu|_i \le 2$ following from unit-norm quaternion
parameterization. -/
theorem abs_nuSensorEst_le_two (ya nuA : Fin 3 → ℝ) (xiEHat xiETilde : Fin 6 → ℝ)
    (gHat gTilde : ℝ) (i : Fin 4) :
    |nuSensorEst ya nuA xiEHat xiETilde gHat gTilde i| ≤ 2 := by
  rw [nuSensorEst_apply, Pi.sub_apply]
  have h1 := abs_eulerToQuat_le_one (fTheta ya xiEHat gHat) i
  have h2 := abs_eulerToQuat_le_one (fTheta (ya - nuA) (xiEHat - xiETilde) (gHat - gTilde)) i
  exact (abs_sub _ _).trans (by linarith)

/-- Uniform $\ell^\infty$ norm bound $\|\nu_\nu\|_\infty \le 2$ (Section 3.3, line 635). -/
theorem norm_nuSensorEst_le_two (ya nuA : Fin 3 → ℝ) (xiEHat xiETilde : Fin 6 → ℝ)
    (gHat gTilde : ℝ) :
    ‖nuSensorEst ya nuA xiEHat xiETilde gHat gTilde‖ ≤ 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
    simpa [Real.norm_eq_abs] using abs_nuSensorEst_le_two ya nuA xiEHat xiETilde gHat gTilde i

/-- Global $\frac{3}{2}$-Lipschitz bound on the sensor/pre-filter quaternion error $\nu_\nu$ in
terms of the Euler estimate perturbation (Section 3.3, line 635). -/
theorem norm_nuSensorEst_le_lip (ya nuA : Fin 3 → ℝ) (xiEHat xiETilde : Fin 6 → ℝ)
    (gHat gTilde : ℝ) :
    ‖nuSensorEst ya nuA xiEHat xiETilde gHat gTilde‖ ≤
      (3 / 2 : ℝ) *
        ‖fTheta ya xiEHat gHat - fTheta (ya - nuA) (xiEHat - xiETilde) (gHat - gTilde)‖ := by
  rw [nuSensorEst_def, ← dist_eq_norm, ← dist_eq_norm]
  simpa using lipschitzWith_eulerToQuat.dist_le_mul
    (fTheta ya xiEHat gHat) (fTheta (ya - nuA) (xiEHat - xiETilde) (gHat - gTilde))

/-! ### Linear sensor noise state-space model and singular quaternion covariance -/

/-- Sensor noise state matrix $A_\# = \begin{bmatrix} 0 & 0 \\ 0 & -\tau_\#^{-1} \end{bmatrix}
\otimes I_3 \in \mathbb{R}^{6 \times 6}$. -/
def sensorNoiseA (τ : ℝ) : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  Matrix.kroneckerMap (· * ·) (Matrix.of ![![0, 0], ![0, -τ⁻¹]]) 1

theorem sensorNoiseA_def (τ : ℝ) :
    sensorNoiseA τ = Matrix.kroneckerMap (· * ·) (Matrix.of ![![0, 0], ![0, -τ⁻¹]]) 1 := by
  unfold sensorNoiseA; rfl

@[simp]
theorem sensorNoiseA_apply (τ : ℝ) (p q : Fin 2 × Fin 3) :
    sensorNoiseA τ p q =
      ![![0, 0], ![0, -τ⁻¹]] p.1 q.1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) p.2 q.2 := by
  unfold sensorNoiseA; rfl

/-- Sensor noise input matrix $B_\# = \begin{bmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \end{bmatrix}
\otimes I_3 \in \mathbb{R}^{6 \times 9}$. -/
def sensorNoiseB : Matrix (Fin 2 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.kroneckerMap (· * ·) (Matrix.of ![![1, 0, 0], ![0, 1, 0]]) 1

theorem sensorNoiseB_def :
    sensorNoiseB = Matrix.kroneckerMap (· * ·) (Matrix.of ![![1, 0, 0], ![0, 1, 0]]) 1 := by
  unfold sensorNoiseB; rfl

@[simp]
theorem sensorNoiseB_apply (p : Fin 2 × Fin 3) (q : Fin 3 × Fin 3) :
    sensorNoiseB p q =
      ![![1, 0, 0], ![0, 1, 0]] p.1 q.1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) p.2 q.2 := by
  unfold sensorNoiseB; rfl

/-- Sensor noise output matrix $C_\# = \begin{bmatrix} 1 & 1 \end{bmatrix} \otimes I_3 \in
\mathbb{R}^{3 \times 6}$. -/
def sensorNoiseC : Matrix (Fin 1 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  Matrix.kroneckerMap (· * ·) (Matrix.of ![![1, 1]]) 1

theorem sensorNoiseC_def :
    sensorNoiseC = Matrix.kroneckerMap (· * ·) (Matrix.of ![![1, 1]]) 1 := by
  unfold sensorNoiseC; rfl

@[simp]
theorem sensorNoiseC_apply (p : Fin 1 × Fin 3) (q : Fin 2 × Fin 3) :
    sensorNoiseC p q = ![![1, 1]] p.1 q.1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) p.2 q.2 := by
  unfold sensorNoiseC; rfl

/-- Sensor noise feedthrough matrix $D_\# = \begin{bmatrix} 0 & 0 & 1 \end{bmatrix} \otimes I_3
\in \mathbb{R}^{3 \times 9}$. -/
def sensorNoiseD : Matrix (Fin 1 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.kroneckerMap (· * ·) (Matrix.of ![![0, 0, 1]]) 1

theorem sensorNoiseD_def :
    sensorNoiseD = Matrix.kroneckerMap (· * ·) (Matrix.of ![![0, 0, 1]]) 1 := by
  unfold sensorNoiseD; rfl

@[simp]
theorem sensorNoiseD_apply (p : Fin 1 × Fin 3) (q : Fin 3 × Fin 3) :
    sensorNoiseD p q = ![![0, 0, 1]] p.1 q.1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) p.2 q.2 := by
  unfold sensorNoiseD; rfl

/-- Block-diagonal 3-channel white-noise spectral covariance
$R_\# = \mathtt{blkdiag}(R_1, R_2, R_3) \in \mathbb{R}^{9 \times 9}$ (Section 4.1.1, line 684). -/
def sensorNoiseCov (R1 R2 R3 : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then ![R1, R2, R3] p.1 p.2 q.2 else 0

theorem sensorNoiseCov_def (R1 R2 R3 : Matrix (Fin 3) (Fin 3) ℝ) :
    sensorNoiseCov R1 R2 R3 =
      Matrix.of fun p q => if p.1 = q.1 then ![R1, R2, R3] p.1 p.2 q.2 else 0 := by
  unfold sensorNoiseCov; rfl

@[simp]
theorem sensorNoiseCov_apply (R1 R2 R3 : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3 × Fin 3) :
    sensorNoiseCov R1 R2 R3 p q =
      if p.1 = q.1 then ![R1, R2, R3] p.1 p.2 q.2 else 0 := by
  unfold sensorNoiseCov; rfl

/-- Positive definiteness of $R_\# = \mathtt{blkdiag}(R_1, R_2, R_3)$ whenever each $3 \times 3$
channel block satisfies $R_1, R_2, R_3 \succ 0$ (Section 4.1.1, line 684). -/
theorem posDef_sensorNoiseCov {R1 R2 R3 : Matrix (Fin 3) (Fin 3) ℝ}
    (hR1 : R1.PosDef) (hR2 : R2.PosDef) (hR3 : R3.PosDef) :
    (sensorNoiseCov R1 R2 R3).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, sensorNoiseCov_apply]
    rcases eq_or_ne p.1 q.1 with h | h
    · rcases q with ⟨q1, q2⟩
      dsimp only at h ⊢
      simp only [h, ↓reduceIte]
      fin_cases q1
      · exact hR1.isHermitian.apply p.2 q2
      · exact hR2.isHermitian.apply p.2 q2
      · exact hR3.isHermitian.apply p.2 q2
    · simp [h, Ne.symm h]
  · have hquad : star x ⬝ᵥ (sensorNoiseCov R1 R2 R3 *ᵥ x) =
        (fun j => x (0, j)) ⬝ᵥ (R1 *ᵥ fun j => x (0, j)) +
        (fun j => x (1, j)) ⬝ᵥ (R2 *ᵥ fun j => x (1, j)) +
        (fun j => x (2, j)) ⬝ᵥ (R3 *ᵥ fun j => x (2, j)) := by
      have hsum : star x ⬝ᵥ (sensorNoiseCov R1 R2 R3 *ᵥ x) =
          ∑ i : Fin 3, (fun j => x (i, j)) ⬝ᵥ (![R1, R2, R3] i *ᵥ fun j => x (i, j)) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
          sensorNoiseCov_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [Finset.sum_comm]
        simp
      rw [hsum, Fin.sum_univ_three]
      rfl
    have hnn1 : 0 ≤ (fun j => x (0, j)) ⬝ᵥ (R1 *ᵥ fun j => x (0, j)) := by
      simpa [star_trivial] using hR1.posSemidef.dotProduct_mulVec_nonneg (fun j => x (0, j))
    have hnn2 : 0 ≤ (fun j => x (1, j)) ⬝ᵥ (R2 *ᵥ fun j => x (1, j)) := by
      simpa [star_trivial] using hR2.posSemidef.dotProduct_mulVec_nonneg (fun j => x (1, j))
    have hnn3 : 0 ≤ (fun j => x (2, j)) ⬝ᵥ (R3 *ᵥ fun j => x (2, j)) := by
      simpa [star_trivial] using hR3.posSemidef.dotProduct_mulVec_nonneg (fun j => x (2, j))
    rw [hquad]
    by_cases h0 : (fun j => x (0, j)) ≠ 0
    · have hp0 : 0 < (fun j => x (0, j)) ⬝ᵥ (R1 *ᵥ fun j => x (0, j)) := by
        simpa [star_trivial] using hR1.dotProduct_mulVec_pos h0
      linarith
    by_cases h1 : (fun j => x (1, j)) ≠ 0
    · have hp1 : 0 < (fun j => x (1, j)) ⬝ᵥ (R2 *ᵥ fun j => x (1, j)) := by
        simpa [star_trivial] using hR2.dotProduct_mulVec_pos h1
      linarith
    have h2 : (fun j => x (2, j)) ≠ 0 := by
      intro h2'
      push Not at h0 h1
      apply hx
      ext ⟨i, j⟩
      fin_cases i
      · exact congrFun h0 j
      · exact congrFun h1 j
      · exact congrFun h2' j
    have hp2 : 0 < (fun j => x (2, j)) ⬝ᵥ (R3 *ᵥ fun j => x (2, j)) := by
      simpa [star_trivial] using hR3.dotProduct_mulVec_pos h2
    linarith

theorem sensorNoiseA_mulVec (τ : ℝ) (b : Fin 2 × Fin 3 → ℝ) (j : Fin 3) :
    (sensorNoiseA τ *ᵥ b) (0, j) = 0 ∧ (sensorNoiseA τ *ᵥ b) (1, j) = -τ⁻¹ * b (1, j) := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, sensorNoiseA_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    fin_cases j <;> simp

theorem sensorNoiseB_mulVec (w : Fin 3 × Fin 3 → ℝ) (j : Fin 3) :
    (sensorNoiseB *ᵥ w) (0, j) = w (0, j) ∧ (sensorNoiseB *ᵥ w) (1, j) = w (1, j) := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      sensorNoiseB_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    fin_cases j <;> simp

theorem sensorNoiseC_mulVec (b : Fin 2 × Fin 3 → ℝ) (j : Fin 3) :
    (sensorNoiseC *ᵥ b) (0, j) = b (0, j) + b (1, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, sensorNoiseC_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  fin_cases j <;> simp

theorem sensorNoiseD_mulVec (w : Fin 3 × Fin 3 → ℝ) (j : Fin 3) :
    (sensorNoiseD *ᵥ w) (0, j) = w (2, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    sensorNoiseD_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  fin_cases j <;> simp

/-- Feedthrough covariance identity $D_\# R_\# D_\#^\top = R_{\nu_s}$ (Section 4.1.2, line 696):
for any block-diagonal $R_\# = \mathtt{blkdiag}(R_1, R_2, R_3)$,
`sensorNoiseD * sensorNoiseCov R1 R2 R3 * sensorNoiseDᵀ` equals $I_1 \otimes R_3$. -/
theorem sensorNoiseD_mul_cov_mul_transpose (R1 R2 R3 : Matrix (Fin 3) (Fin 3) ℝ) :
    sensorNoiseD * sensorNoiseCov R1 R2 R3 * sensorNoiseDᵀ =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 1) (Fin 1) ℝ) R3 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁; fin_cases i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    sensorNoiseD_apply, sensorNoiseCov_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  fin_cases j₁ <;> fin_cases j₂ <;> simp

/-- GNSS sensor-noise mean and covariance from `\eqref{eq:GenSensorModel}` (Section 4.1.1,
lines 684–696): with $b_s \equiv 0$, zero-mean $w_s$, and $\mathrm{Cov}(w_s) =
\mathtt{blkdiag}(R_1, R_2, R_3)$, the output $\nu_s = C_s b_s + D_s w_s$ has mean $0$ and
covariance $D_s R_s D_s^\top = I_1 \otimes R_3$. -/
theorem vecMean_sensorNoise_gnss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {wS : Ω → Fin 3 × Fin 3 → ℝ}
    (hwS : ∀ i, Integrable (fun ω => wS ω i) P)
    (hmean : vecMean P wS = 0) :
    vecMean P (fun ω => sensorNoiseC *ᵥ (0 : Fin 2 × Fin 3 → ℝ) + sensorNoiseD *ᵥ wS ω) = 0 := by
  have hfun : (fun ω => sensorNoiseC *ᵥ (0 : Fin 2 × Fin 3 → ℝ) + sensorNoiseD *ᵥ wS ω) =
      fun ω => sensorNoiseD *ᵥ wS ω := by
    ext ω ⟨i, j⟩; simp [Matrix.mulVec_zero]
  rw [hfun, vecMean_mulVec sensorNoiseD hwS, hmean, Matrix.mulVec_zero]

theorem vecCov_sensorNoise_gnss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {wS : Ω → Fin 3 × Fin 3 → ℝ}
    (R1 R2 R3 : Matrix (Fin 3) (Fin 3) ℝ)
    (hwS : ∀ i, MemLp (fun ω => wS ω i) 2 P)
    (hcov : vecCov P wS = sensorNoiseCov R1 R2 R3) :
    vecCov P (fun ω => sensorNoiseC *ᵥ (0 : Fin 2 × Fin 3 → ℝ) + sensorNoiseD *ᵥ wS ω) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 1) (Fin 1) ℝ) R3 := by
  have hfun : (fun ω => sensorNoiseC *ᵥ (0 : Fin 2 × Fin 3 → ℝ) + sensorNoiseD *ᵥ wS ω) =
      fun ω => sensorNoiseD *ᵥ wS ω := by
    ext ω ⟨i, j⟩; simp [Matrix.mulVec_zero]
  rw [hfun, vecCov_mulVec sensorNoiseD hwS, hcov, sensorNoiseD_mul_cov_mul_transpose]

/-- Quaternion pseudo-measurement covariance $M(q_1) R_\Theta M^\top(q_1) \in
\mathbb{R}^{4 \times 4}$. -/
def nuEstCov (q1 : Fin 4 → ℝ) (RTheta : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  quatKinMat q1 * RTheta * (quatKinMat q1)ᵀ

theorem nuEstCov_def (q1 : Fin 4 → ℝ) (RTheta : Matrix (Fin 3) (Fin 3) ℝ) :
    nuEstCov q1 RTheta = quatKinMat q1 * RTheta * (quatKinMat q1)ᵀ := by
  unfold nuEstCov; rfl

@[simp]
theorem nuEstCov_apply (q1 : Fin 4 → ℝ) (RTheta : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 4) :
    nuEstCov q1 RTheta i j = (quatKinMat q1 * RTheta * (quatKinMat q1)ᵀ) i j := by
  unfold nuEstCov; rfl

/-- Positive semidefiniteness of `nuEstCov q1 RTheta` whenever $R_\Theta \succeq 0$. -/
theorem posSemidef_nuEstCov (q1 : Fin 4 → ℝ) {RTheta : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : RTheta.PosSemidef) :
    (nuEstCov q1 RTheta).PosSemidef := by
  rw [nuEstCov_def]
  simpa using hR.mul_mul_conjTranspose_same (quatKinMat q1)

/-- The quaternion error covariance $M(q_1) R_\Theta M^\top(q_1)$ annihilates $q_1$ because
$M^\top(q_1) q_1 = 0$. -/
theorem nuEstCov_mulVec_self (q1 : Fin 4 → ℝ) (RTheta : Matrix (Fin 3) (Fin 3) ℝ) :
    nuEstCov q1 RTheta *ᵥ q1 = 0 := by
  rw [nuEstCov_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    quatKinMat_transpose_mulVec_self, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Singularity of the quaternion error covariance matrix $M(q_1) R_\Theta M^\top(q_1)$,
motivating the $\beta_R^2(t) q_1(t) q_1^\top(t)$ regularization in the EKF measurement noise
covariance. -/
theorem nuEstCov_det_eq_zero (q1 : Fin 4 → ℝ) (RTheta : Matrix (Fin 3) (Fin 3) ℝ) :
    (nuEstCov q1 RTheta).det = 0 := by
  by_cases hq1 : q1 = 0
  · subst hq1
    have hM0 : quatKinMat 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [quatKinMat_apply]
    simp [nuEstCov_def, hM0]
  · exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨q1, hq1, nuEstCov_mulVec_self q1 RTheta⟩

/-! ### Stochastic mean and covariance of GNSS velocity estimation error (Section 4.1.2) -/

private lemma integrable_mulVec {Ω ι ι' : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (A : Matrix ι' ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, Integrable (fun ω => X ω i) P) (i' : ι') :
    Integrable (fun ω => (A *ᵥ X ω) i') P := by
  simpa [Matrix.mulVec, dotProduct] using
    integrable_finsetSum Finset.univ fun i _ => (hX i).const_mul (A i' i)

private lemma vecCov_neg {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ι → ℝ) :
    vecCov P (fun ω => -X ω) = vecCov P X := by
  ext i j; simp [vecCov_apply]

private lemma isVecUncorrelated_of_vecCov_eq_zero_right {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (X : Ω → ι → ℝ) {Y : Ω → κ → ℝ}
    (hY : ∀ j, MemLp (fun ω => Y ω j) 2 P) (hcov : vecCov P Y = 0) :
    IsVecUncorrelated P X Y := by
  intro i j
  have hj0 : cov[fun ω => Y ω j, fun ω => Y ω j; P] = 0 := by
    simpa [vecCov_apply] using congrFun (congrFun hcov j) j
  have hsq_int : Integrable (fun ω => (Y ω j - P[fun ω => Y ω j]) *
      (Y ω j - P[fun ω => Y ω j])) P :=
    ((hY j).sub (memLp_const _)).integrable_mul ((hY j).sub (memLp_const _))
  have hae : (fun ω => (Y ω j - P[fun ω => Y ω j]) * (Y ω j - P[fun ω => Y ω j])) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) hsq_int).mp hj0
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  have hzero : Y ω j - P[fun ω => Y ω j] = 0 := mul_self_eq_zero.mp hω
  simp [hzero]

/-- Expectation of the GNSS velocity and acceleration estimation error (`\eqref{eq:Eve}`):
when $\mathrm{E}[\nu_k] = 0$, $\mathrm{E}[\Phi(\tilde{t}) K_s (\nu_k - \tilde{u}_k) +
\tilde{u}_e] = -\Phi(\tilde{t}) K_s \mathrm{E}[\tilde{u}_k] + \mathrm{E}[\tilde{u}_e]$. -/
theorem vecMean_velEstErr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (tTilde : ℝ) (Ks : Matrix (Fin 3 × Fin 3) (Fin n × Fin 3) ℝ)
    {nuK uTildeK : Ω → Fin n × Fin 3 → ℝ} {uTildeE : Ω → Fin 2 × Fin 3 → ℝ}
    (hnuK : ∀ i, Integrable (fun ω => nuK ω i) P)
    (huK : ∀ i, Integrable (fun ω => uTildeK ω i) P)
    (huE : ∀ i, Integrable (fun ω => uTildeE ω i) P)
    (hmean : vecMean P nuK = 0) :
    vecMean P (fun ω => gnssBasisMat tTilde *ᵥ (Ks *ᵥ (nuK ω - uTildeK ω)) + uTildeE ω) =
      -(gnssBasisMat tTilde *ᵥ (Ks *ᵥ vecMean P uTildeK)) + vecMean P uTildeE := by
  have hdiff : ∀ i, Integrable (fun ω => (nuK ω - uTildeK ω) i) P :=
    fun i => (hnuK i).sub (huK i)
  have hKs : ∀ i, Integrable (fun ω => (Ks *ᵥ (nuK ω - uTildeK ω)) i) P :=
    integrable_mulVec Ks hdiff
  have hPhi : ∀ i, Integrable (fun ω => (gnssBasisMat tTilde *ᵥ (Ks *ᵥ (nuK ω - uTildeK ω))) i) P :=
    integrable_mulVec (gnssBasisMat tTilde) hKs
  rw [vecMean_add hPhi huE, vecMean_mulVec (gnssBasisMat tTilde) hKs,
    vecMean_mulVec Ks hdiff, vecMean_sub hnuK huK, hmean, zero_sub,
    Matrix.mulVec_neg, Matrix.mulVec_neg]

/-- Expectation `\eqref{eq:Eve}` expressed directly on $\hat{v}_e - v_e$ via `velEstErr_eq`. -/
theorem vecMean_velEstErr_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {Rinv : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Rinv *ᵥ u))
    (tTilde : ℝ) (ζk : Ω → Fin 3 × Fin 3 → ℝ)
    {uTildeK nuK : Ω → Fin n × Fin 3 → ℝ} {uTildeE : Ω → Fin 2 × Fin 3 → ℝ}
    (hnuK : ∀ i, Integrable (fun ω => nuK ω i) P)
    (huK : ∀ i, Integrable (fun ω => uTildeK ω i) P)
    (huE : ∀ i, Integrable (fun ω => uTildeE ω i) P)
    (hmean : vecMean P nuK = 0) :
    let Ks := gnssGainMatrix n τ Rinv
    let yk := fun ω => gnssDesignMatrix n τ *ᵥ ζk ω - uTildeK ω + nuK ω
    let veHat := fun ω => gnssBasisMat tTilde *ᵥ (Ks *ᵥ yk ω)
    let ve := fun ω => gnssBasisMat tTilde *ᵥ ζk ω - uTildeE ω
    vecMean P (fun ω => veHat ω - ve ω) =
      -(gnssBasisMat tTilde *ᵥ (Ks *ᵥ vecMean P uTildeK)) + vecMean P uTildeE := by
  intro Ks yk veHat ve
  have hfun : (fun ω => veHat ω - ve ω) =
      fun ω => gnssBasisMat tTilde *ᵥ (Ks *ᵥ (nuK ω - uTildeK ω)) + uTildeE ω :=
    funext fun ω => velEstErr_eq hn hτ hR tTilde (ζk ω) (uTildeK ω) (nuK ω) (uTildeE ω)
  rw [hfun]
  exact vecMean_velEstErr tTilde Ks hnuK huK huE hmean

/-- Covariance propagation of the velocity estimation error under pairwise uncorrelated noise and
polynomial approximation errors. -/
theorem vecCov_velEstErr_of_isVecUncorrelated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {n : ℕ} (tTilde : ℝ) (Ks : Matrix (Fin 3 × Fin 3) (Fin n × Fin 3) ℝ)
    {nuK uTildeK : Ω → Fin n × Fin 3 → ℝ} {uTildeE : Ω → Fin 2 × Fin 3 → ℝ}
    (hnuK : ∀ i, MemLp (fun ω => nuK ω i) 2 P)
    (huK : ∀ i, MemLp (fun ω => uTildeK ω i) 2 P)
    (huE : ∀ i, MemLp (fun ω => uTildeE ω i) 2 P)
    (huncNuUK : IsVecUncorrelated P nuK uTildeK)
    (huncNuUE : IsVecUncorrelated P nuK uTildeE)
    (huncUKUE : IsVecUncorrelated P uTildeK uTildeE) :
    vecCov P (fun ω => gnssBasisMat tTilde *ᵥ (Ks *ᵥ (nuK ω - uTildeK ω)) + uTildeE ω) =
      gnssBasisMat tTilde * Ks * (vecCov P nuK + vecCov P uTildeK) * Ksᵀ *
        (gnssBasisMat tTilde)ᵀ + vecCov P uTildeE := by
  have hneg_uK : ∀ i, MemLp (fun ω => (-uTildeK ω) i) 2 P := fun i => (huK i).neg
  have hdiff : ∀ i, MemLp (fun ω => (nuK ω - uTildeK ω) i) 2 P := fun i => (hnuK i).sub (huK i)
  have hKs : ∀ i, MemLp (fun ω => (Ks *ᵥ (nuK ω - uTildeK ω)) i) 2 P := memLp_mulVec Ks hdiff
  have hPhi : ∀ i, MemLp (fun ω => (gnssBasisMat tTilde *ᵥ (Ks *ᵥ (nuK ω - uTildeK ω))) i) 2 P :=
    memLp_mulVec (gnssBasisMat tTilde) hKs
  have hunc_diff_uE : IsVecUncorrelated P (fun ω => nuK ω - uTildeK ω) uTildeE :=
    isVecUncorrelated_sub_left hnuK huK huE huncNuUE huncUKUE
  have hunc_Phi_uE :
      IsVecUncorrelated P (fun ω => gnssBasisMat tTilde *ᵥ (Ks *ᵥ (nuK ω - uTildeK ω))) uTildeE :=
    isVecUncorrelated_mulVec_left hKs huE
      (isVecUncorrelated_mulVec_left hdiff huE hunc_diff_uE Ks) (gnssBasisMat tTilde)
  have hcov_diff : vecCov P (fun ω => nuK ω - uTildeK ω) = vecCov P nuK + vecCov P uTildeK := by
    have heq : (fun ω => nuK ω - uTildeK ω) = fun ω => nuK ω + -uTildeK ω :=
      funext fun ω => sub_eq_add_neg _ _
    rw [heq, vecCov_add_of_isVecUncorrelated hnuK hneg_uK (isVecUncorrelated_neg_right huncNuUK),
      vecCov_neg]
  rw [vecCov_add_of_isVecUncorrelated hPhi huE hunc_Phi_uE,
    vecCov_mulVec (gnssBasisMat tTilde) hKs, vecCov_mulVec Ks hdiff, hcov_diff]
  simp only [Matrix.mul_assoc]

/-- Velocity and acceleration estimation error covariance (`\eqref{eq:Rv}`): when $\nu_k$ has
covariance $I_n \otimes R_{\nu_s}$ and model errors have zero covariance,
$\mathrm{Cov}_P(\hat{v}_e - v_e) = R_v(t) = \Phi(\tilde{t}) K_s (I_n \otimes R_{\nu_s}) K_s^\top
\Phi^\top(\tilde{t})$. -/
theorem vecCov_velEstErr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {Rnu Rinv : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Rinv *ᵥ u))
    (tTilde : ℝ) (ζk : Ω → Fin 3 × Fin 3 → ℝ)
    {uTildeK nuK : Ω → Fin n × Fin 3 → ℝ} {uTildeE : Ω → Fin 2 × Fin 3 → ℝ}
    (hnuK : ∀ i, MemLp (fun ω => nuK ω i) 2 P)
    (huK : ∀ i, MemLp (fun ω => uTildeK ω i) 2 P)
    (huE : ∀ i, MemLp (fun ω => uTildeE ω i) 2 P)
    (hcovNu : vecCov P nuK = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rnu)
    (hcovUK : vecCov P uTildeK = 0)
    (hcovUE : vecCov P uTildeE = 0) :
    let Ks := gnssGainMatrix n τ Rinv
    let yk := fun ω => gnssDesignMatrix n τ *ᵥ ζk ω - uTildeK ω + nuK ω
    let veHat := fun ω => gnssBasisMat tTilde *ᵥ (Ks *ᵥ yk ω)
    let ve := fun ω => gnssBasisMat tTilde *ᵥ ζk ω - uTildeE ω
    vecCov P (fun ω => veHat ω - ve ω) = velEstCov n τ tTilde Rnu Rinv := by
  intro Ks yk veHat ve
  have hfun : (fun ω => veHat ω - ve ω) =
      fun ω => gnssBasisMat tTilde *ᵥ (Ks *ᵥ (nuK ω - uTildeK ω)) + uTildeE ω :=
    funext fun ω => velEstErr_eq hn hτ hR tTilde (ζk ω) (uTildeK ω) (nuK ω) (uTildeE ω)
  rw [hfun, vecCov_velEstErr_of_isVecUncorrelated tTilde Ks hnuK huK huE
    (isVecUncorrelated_of_vecCov_eq_zero_right nuK huK hcovUK)
    (isVecUncorrelated_of_vecCov_eq_zero_right nuK huE hcovUE)
    (isVecUncorrelated_of_vecCov_eq_zero_right uTildeK huE hcovUE),
    hcovNu, hcovUK, hcovUE, add_zero, add_zero, velEstCov_def]

private lemma posSemidef_kronecker_one (n : ℕ) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R.PosSemidef) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) R).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rcases eq_or_ne p.1 q.1 with h | h
    · simp only [h, ↓reduceIte, one_mul]; exact (hR.isHermitian.apply q.2 p.2).symm
    · simp [h, Ne.symm h]
  · have heq : star z ⬝ᵥ
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) R *ᵥ z) =
        ∑ i : Fin n, star (fun j => z (i, j)) ⬝ᵥ (R *ᵥ fun j => z (i, j)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1; rw [Finset.sum_comm]; simp
    rw [heq]
    exact Finset.sum_nonneg fun i _ => hR.dotProduct_mulVec_nonneg (fun j => z (i, j))

/-- Positive semidefiniteness of `velEstCov` whenever $R_{\nu_s} \succeq 0$. -/
theorem posSemidef_velEstCov (n : ℕ) (τ tTilde : ℝ) {Rnu : Matrix (Fin 3) (Fin 3) ℝ}
    (hRnu : Rnu.PosSemidef) (Rinv : Matrix (Fin 3) (Fin 3) ℝ) :
    (velEstCov n τ tTilde Rnu Rinv).PosSemidef := by
  rw [velEstCov_def]
  have hmul : gnssBasisMat tTilde * gnssGainMatrix n τ Rinv *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rnu *
      (gnssGainMatrix n τ Rinv)ᵀ * (gnssBasisMat tTilde)ᵀ =
      (gnssBasisMat tTilde * gnssGainMatrix n τ Rinv) *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rnu *
        (gnssBasisMat tTilde * gnssGainMatrix n τ Rinv)ᴴ := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul]
  exact (posSemidef_kronecker_one n hRnu).mul_mul_conjTranspose_same _

/-- Uniform entrywise bound on `velEstCov` across $\tilde{t} \in [0, \tau]$ (Section 4.1.2, line
771). -/
theorem abs_velEstCov_le_sup {n : ℕ} {τ tTilde : ℝ} (ht : tTilde ∈ Set.Icc 0 τ)
    (Rnu Rinv : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 2 × Fin 3) :
    let M := gnssGainMatrix n τ Rinv *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rnu * (gnssGainMatrix n τ Rinv)ᵀ
    |(velEstCov n τ tTilde Rnu Rinv) p q| ≤
      (max 1 (max (2 * τ) (τ ^ 2))) ^ 2 *
        ∑ a : Fin 3 × Fin 3, ∑ b : Fin 3 × Fin 3, |M a b| := by
  intro M
  set B := max 1 (max (2 * τ) (τ ^ 2))
  have hB0 : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hfac : velEstCov n τ tTilde Rnu Rinv =
      gnssBasisMat tTilde * M * (gnssBasisMat tTilde)ᵀ := by
    rw [velEstCov_def]; simp [M, Matrix.mul_assoc]
  have hent : velEstCov n τ tTilde Rnu Rinv p q =
      ∑ a : Fin 3 × Fin 3, ∑ b : Fin 3 × Fin 3,
        gnssBasisMat tTilde p a * M a b * gnssBasisMat tTilde q b := by
    rw [hfac]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hent]
  calc |∑ a, ∑ b, gnssBasisMat tTilde p a * M a b * gnssBasisMat tTilde q b|
      ≤ ∑ a, |∑ b, gnssBasisMat tTilde p a * M a b * gnssBasisMat tTilde q b| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |gnssBasisMat tTilde p a * M a b * gnssBasisMat tTilde q b| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, B ^ 2 * |M a b| := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        have ha := abs_gnssBasisMat_le ht p a
        have hb := abs_gnssBasisMat_le ht q b
        calc |gnssBasisMat tTilde p a| * |M a b| * |gnssBasisMat tTilde q b|
            ≤ B * |M a b| * B :=
              mul_le_mul (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hb
                (abs_nonneg _) (mul_nonneg hB0 (abs_nonneg _))
          _ = B ^ 2 * |M a b| := by ring
    _ = B ^ 2 * ∑ a, ∑ b, |M a b| := by simp_rw [← Finset.mul_sum]

/-- Uniform quadratic-form upper bound on `velEstCov` across $\tilde{t} \in [0, \tau]$
(`\eqref{eq:bar_R_vk}` / line 771 boundedness). -/
theorem quadForm_velEstCov_le_sup {n : ℕ} {τ tTilde : ℝ} (ht : tTilde ∈ Set.Icc 0 τ)
    (Rnu Rinv : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 2 × Fin 3 → ℝ) :
    let M := gnssGainMatrix n τ Rinv *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rnu * (gnssGainMatrix n τ Rinv)ᵀ
    x ⬝ᵥ (velEstCov n τ tTilde Rnu Rinv *ᵥ x) ≤
      (6 * (max 1 (max (2 * τ) (τ ^ 2))) ^ 2 *
        ∑ a : Fin 3 × Fin 3, ∑ b : Fin 3 × Fin 3, |M a b|) * (x ⬝ᵥ x) := by
  intro M
  set B := max 1 (max (2 * τ) (τ ^ 2))
  set y := (gnssBasisMat tTilde)ᵀ *ᵥ x
  have hfac : velEstCov n τ tTilde Rnu Rinv =
      gnssBasisMat tTilde * M * (gnssBasisMat tTilde)ᵀ := by
    rw [velEstCov_def]; simp [M, Matrix.mul_assoc]
  have hy_quad : x ⬝ᵥ (velEstCov n τ tTilde Rnu Rinv *ᵥ x) = y ⬝ᵥ (M *ᵥ y) := by
    rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hy_sq : ∀ a : Fin 3 × Fin 3, y a ^ 2 ≤ 6 * B ^ 2 * (x ⬝ᵥ x) := fun a => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 × Fin 3))
      (fun p => gnssBasisMat tTilde p a) x
    have hphi : ∑ p : Fin 2 × Fin 3, gnssBasisMat tTilde p a ^ 2 ≤ 6 * B ^ 2 := by
      have hcard : (Finset.univ : Finset (Fin 2 × Fin 3)).card = 6 := by decide
      calc ∑ p : Fin 2 × Fin 3, gnssBasisMat tTilde p a ^ 2
          ≤ ∑ _ : Fin 2 × Fin 3, B ^ 2 := Finset.sum_le_sum fun p _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_gnssBasisMat_le ht p a) 2
        _ = 6 * B ^ 2 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    have hxx : 0 ≤ ∑ p : Fin 2 × Fin 3, x p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg (x p)
    calc y a ^ 2 = (∑ p : Fin 2 × Fin 3, gnssBasisMat tTilde p a * x p) ^ 2 := by
          simp [y, Matrix.mulVec, dotProduct]
      _ ≤ (∑ p, gnssBasisMat tTilde p a ^ 2) * (∑ p, x p ^ 2) := hcs
      _ ≤ (6 * B ^ 2) * (∑ p, x p ^ 2) := mul_le_mul_of_nonneg_right hphi hxx
      _ = 6 * B ^ 2 * (x ⬝ᵥ x) := by simp [dotProduct, sq, mul_assoc]
  have hsum : y ⬝ᵥ (M *ᵥ y) = ∑ a, ∑ b, y a * M a b * y b := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hy_quad, hsum]
  calc ∑ a, ∑ b, y a * M a b * y b
      ≤ ∑ a, ∑ b, |y a * M a b * y b| := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => le_abs_self _
    _ ≤ ∑ a, ∑ b, |M a b| * (6 * B ^ 2 * (x ⬝ᵥ x)) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        have hprod : |y a| * |y b| ≤ 6 * B ^ 2 * (x ⬝ᵥ x) := by
          have h1 : |y a| * |y b| ≤ (y a ^ 2 + y b ^ 2) / 2 := by
            nlinarith [sq_nonneg (|y a| - |y b|), sq_abs (y a), sq_abs (y b)]
          linarith [hy_sq a, hy_sq b]
        calc |y a| * |M a b| * |y b| = |M a b| * (|y a| * |y b|) := by ring
          _ ≤ |M a b| * (6 * B ^ 2 * (x ⬝ᵥ x)) :=
              mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = (6 * B ^ 2 * ∑ a, ∑ b, |M a b|) * (x ⬝ᵥ x) := by
        simp_rw [← Finset.sum_mul]; ring

/-- Counterexample refuting Eq. (27) (`\eqref{eq:bar_R_vk}`, Section 4.1.2 lines 771–776):
the right-endpoint covariance $\bar{R}_{vk} = R_v((k+1)\tau)$ fails to upper-bound $R_v(t)$
across $[k\tau, (k+1)\tau)$ in Loewner order. For $n = 3$, $\tau = 1$,
$R_{\nu_s} = R^{-1} = I_3$, and $x = \mathtt{col}(e_0, -e_0)$, we have
$x^\top R_v(0) x = 9/2 > 3/2 = x^\top R_v(1) x$. -/
theorem not_velEstCov_le_rightEndpoint :
    let R : Matrix (Fin 3) (Fin 3) ℝ := 1
    let x : Fin 2 × Fin 3 → ℝ := fun p => if p = (0, 0) then 1 else if p = (1, 0) then -1 else 0
    x ⬝ᵥ (velEstCov 3 1 0 R R *ᵥ x) = 9 / 2 ∧
    x ⬝ᵥ (velEstCov 3 1 1 R R *ᵥ x) = 3 / 2 ∧
    ¬ (velEstCov 3 1 1 R R - velEstCov 3 1 0 R R).PosSemidef ∧
    ¬ ∀ tTilde ∈ Set.Ico (0 : ℝ) 1, ∀ z : Fin 2 × Fin 3 → ℝ,
        z ⬝ᵥ (velEstCov 3 1 tTilde R R *ᵥ z) ≤ z ⬝ᵥ (velEstCov 3 1 1 R R *ᵥ z) := by
  intro R x
  have hI : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 3) (Fin 3) ℝ) R = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [R, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases ha : a = c <;> by_cases hb : b = d <;> simp [ha, hb]
  let N := gnssNormalMatrix 3 1 R
  have hN_symm : Nᵀ = N := by
    simp only [N, gnssNormalMatrix_def, hI, Matrix.mul_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hR_pos : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (R *ᵥ u) :=
    fun u hu => Matrix.PosDef.one.dotProduct_mulVec_pos hu
  have hN_det : IsUnit N.det := gnssNormalMatrix_isUnit_det le_rfl one_ne_zero hR_pos
  have hKK : gnssGainMatrix 3 1 R *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 3) (Fin 3) ℝ) R *
      (gnssGainMatrix 3 1 R)ᵀ = N⁻¹ := by
    have hK_eq : gnssGainMatrix 3 1 R = N⁻¹ * (gnssDesignMatrix 3 1)ᵀ := by
      rw [gnssGainMatrix_def, hI, Matrix.mul_one]
    have hCC : (gnssDesignMatrix 3 1)ᵀ * gnssDesignMatrix 3 1 = N := by
      simp [N, gnssNormalMatrix_def, hI]
    rw [hK_eq, hI, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hN_symm, Matrix.mul_assoc,
      ← Matrix.mul_assoc (gnssDesignMatrix 3 1)ᵀ (gnssDesignMatrix 3 1) N⁻¹, hCC,
      ← Matrix.mul_assoc N⁻¹ N N⁻¹, Matrix.nonsing_inv_mul _ hN_det, Matrix.one_mul]
  have hquad_eval : ∀ (t : ℝ) (u : Fin 3 × Fin 3 → ℝ),
      N *ᵥ u = (gnssBasisMat t)ᵀ *ᵥ x →
      x ⬝ᵥ (velEstCov 3 1 t R R *ᵥ x) = ((gnssBasisMat t)ᵀ *ᵥ x) ⬝ᵥ u := by
    intro t u hu
    have hvel : velEstCov 3 1 t R R = gnssBasisMat t * N⁻¹ * (gnssBasisMat t)ᵀ := by
      calc velEstCov 3 1 t R R
          = gnssBasisMat t * (gnssGainMatrix 3 1 R *
              Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 3) (Fin 3) ℝ) R *
              (gnssGainMatrix 3 1 R)ᵀ) * (gnssBasisMat t)ᵀ := by
            rw [velEstCov_def]; simp only [Matrix.mul_assoc]
        _ = gnssBasisMat t * N⁻¹ * (gnssBasisMat t)ᵀ := by rw [hKK]
    have hNu : N⁻¹ *ᵥ ((gnssBasisMat t)ᵀ *ᵥ x) = u := by
      rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN_det, Matrix.one_mulVec]
    rw [hvel, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hNu]
  let u0 : Fin 3 × Fin 3 → ℝ := fun p =>
    if p.2 = 0 then ![-(5 / 2 : ℝ), -5, -(1 / 2)] p.1 else 0
  let u1 : Fin 3 × Fin 3 → ℝ := fun p =>
    if p.2 = 0 then ![-(1 : ℝ), -(3 / 2), 1 / 2] p.1 else 0
  have hu0 : N *ᵥ u0 = (gnssBasisMat 0)ᵀ *ᵥ x := by
    ext ⟨k, j⟩
    fin_cases j
    · fin_cases k <;>
      · simp [N, gnssNormalMatrix_def, hI, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, u0, x]
        norm_num
    · fin_cases k <;>
        simp [N, gnssNormalMatrix_def, hI, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, u0, x]
    · fin_cases k <;>
        simp [N, gnssNormalMatrix_def, hI, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, u0, x]
  have hu1 : N *ᵥ u1 = (gnssBasisMat 1)ᵀ *ᵥ x := by
    ext ⟨k, j⟩
    fin_cases j
    · fin_cases k <;>
      · simp [N, gnssNormalMatrix_def, hI, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, u1, x]
        norm_num
    · fin_cases k <;>
        simp [N, gnssNormalMatrix_def, hI, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, u1, x]
    · fin_cases k <;>
        simp [N, gnssNormalMatrix_def, hI, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three, u1, x]
  have hval0 : x ⬝ᵥ (velEstCov 3 1 0 R R *ᵥ x) = 9 / 2 := by
    rw [hquad_eval 0 u0 hu0]
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      u0, x]
    norm_num
  have hval1 : x ⬝ᵥ (velEstCov 3 1 1 R R *ᵥ x) = 3 / 2 := by
    rw [hquad_eval 1 u1 hu1]
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      u1, x]
    norm_num
  have hnot_psd : ¬ (velEstCov 3 1 1 R R - velEstCov 3 1 0 R R).PosSemidef := by
    intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hval1, hval0] at hnn
    linarith
  have hnot_all : ¬ ∀ tTilde ∈ Set.Ico (0 : ℝ) 1, ∀ z : Fin 2 × Fin 3 → ℝ,
      z ⬝ᵥ (velEstCov 3 1 tTilde R R *ᵥ z) ≤ z ⬝ᵥ (velEstCov 3 1 1 R R *ᵥ z) := by
    intro h
    have h0 := h 0 ⟨le_rfl, zero_lt_one⟩ x
    linarith
  exact ⟨hval0, hval1, hnot_psd, hnot_all⟩

/-! ### First-order linear error propagation (Section 4.1.3–4.1.4) -/

/-- General linear expectation propagation $\mathrm{E}[J X] = J \mathrm{E}[X]$. -/
theorem vecMean_firstOrder_prop {Ω ι ι' : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (J : Matrix ι' ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, Integrable (fun ω => X ω i) P) :
    vecMean P (fun ω => J *ᵥ X ω) = J *ᵥ vecMean P X :=
  vecMean_mulVec J hX

/-- General first-order linear covariance propagation $\mathrm{Cov}_P(J X) =
J\,\mathrm{Cov}_P(X)\,J^\top$. -/
theorem vecCov_firstOrder_prop {Ω ι ι' : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (J : Matrix ι' ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) :
    vecCov P (fun ω => J *ᵥ X ω) = J * vecCov P X * Jᵀ :=
  vecCov_mulVec J hX

/-- First-order covariance propagation of $\tilde{v}_e$ through $J_{\xi_e}$ (Section 4.1.3,
`\eqref{eq:tildexie}`): $R_{\xi_e} = J_{\xi_e} R_v J_{\xi_e}^\top$. -/
theorem vecCov_xiEstErr_firstOrder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {n : ℕ} (hn : 3 ≤ n) {τ : ℝ} (hτ : τ ≠ 0)
    {Rnu Rinv : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ u : Fin 3 → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Rinv *ᵥ u))
    (tTilde : ℝ) (JXi : Matrix (Fin 6) (Fin 2 × Fin 3) ℝ)
    (ζk : Ω → Fin 3 × Fin 3 → ℝ)
    {uTildeK nuK : Ω → Fin n × Fin 3 → ℝ} {uTildeE : Ω → Fin 2 × Fin 3 → ℝ}
    (hnuK : ∀ i, MemLp (fun ω => nuK ω i) 2 P)
    (huK : ∀ i, MemLp (fun ω => uTildeK ω i) 2 P)
    (huE : ∀ i, MemLp (fun ω => uTildeE ω i) 2 P)
    (hcovNu : vecCov P nuK = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) Rnu)
    (hcovUK : vecCov P uTildeK = 0)
    (hcovUE : vecCov P uTildeE = 0) :
    let Ks := gnssGainMatrix n τ Rinv
    let yk := fun ω => gnssDesignMatrix n τ *ᵥ ζk ω - uTildeK ω + nuK ω
    let veHat := fun ω => gnssBasisMat tTilde *ᵥ (Ks *ᵥ yk ω)
    let ve := fun ω => gnssBasisMat tTilde *ᵥ ζk ω - uTildeE ω
    vecCov P (fun ω => JXi *ᵥ (veHat ω - ve ω)) = JXi * velEstCov n τ tTilde Rnu Rinv * JXiᵀ := by
  intro Ks yk veHat ve
  have hve_mem : ∀ i, MemLp (fun ω => (veHat ω - ve ω) i) 2 P := fun i => by
    have hfun : (fun ω => (veHat ω - ve ω) i) =
        fun ω => (gnssBasisMat tTilde *ᵥ (Ks *ᵥ (nuK ω - uTildeK ω)) + uTildeE ω) i :=
      funext fun ω => congrFun (velEstErr_eq hn hτ hR tTilde (ζk ω) (uTildeK ω) (nuK ω)
        (uTildeE ω)) i
    rw [hfun]
    have hdiff : ∀ j, MemLp (fun ω => (nuK ω - uTildeK ω) j) 2 P := fun j => (hnuK j).sub (huK j)
    exact (memLp_mulVec (gnssBasisMat tTilde) (memLp_mulVec Ks hdiff) i).add (huE i)
  rw [vecCov_firstOrder_prop JXi hve_mem,
    vecCov_velEstErr hn hτ hR tTilde ζk hnuK huK huE hcovNu hcovUK hcovUE]

/-- First-order Euler estimation error covariance $R_\Theta = J_\Theta \,
\mathtt{blkdiag}(R_{\nu_a}, R_{\xi_e}, 0)\, J_\Theta^\top$ (Section 4.1.4). -/
theorem vecCov_thetaEstErr_firstOrder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (JTheta : Matrix (Fin 3) ((Fin 3 ⊕ Fin 6) ⊕ Unit) ℝ)
    {nuA : Ω → Fin 3 → ℝ} {xiETilde : Ω → Fin 6 → ℝ} (gTilde : ℝ)
    (hnuA : ∀ i, MemLp (fun ω => nuA ω i) 2 P)
    (hxiE : ∀ i, MemLp (fun ω => xiETilde ω i) 2 P)
    (hunc : IsVecUncorrelated P nuA xiETilde) :
    vecCov P (fun ω => JTheta *ᵥ Sum.elim (Sum.elim (nuA ω) (xiETilde ω)) (fun _ => gTilde)) =
      JTheta *
        Matrix.fromBlocks
          (Matrix.fromBlocks (vecCov P nuA) 0 0 (vecCov P xiETilde)) 0 0 0 *
        JThetaᵀ := by
  let Z : Ω → (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ :=
    fun ω => Sum.elim (Sum.elim (nuA ω) (xiETilde ω)) (fun _ => gTilde)
  have hZ : ∀ idx, MemLp (fun ω => Z ω idx) 2 P := by
    rintro ((i | i) | u)
    · exact hnuA i
    · exact hxiE i
    · exact memLp_const gTilde
  have hcovZ : vecCov P Z =
      Matrix.fromBlocks (Matrix.fromBlocks (vecCov P nuA) 0 0 (vecCov P xiETilde)) 0 0 0 := by
    ext idx1 idx2
    rcases idx1 with (i | i) | u <;> rcases idx2 with (j | j) | v
    · rfl
    · simp only [vecCov_apply, Z, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact hunc i j
    · simp [vecCov_apply, Z]
    · simp only [vecCov_apply, Z, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hunc.symm i j
    · rfl
    · simp [vecCov_apply, Z]
    · simp [vecCov_apply, Z]
    · simp [vecCov_apply, Z]
    · simp [vecCov_apply, Z]
  rw [vecCov_firstOrder_prop JTheta hZ, hcovZ]

/-- First-order quaternion pseudo-measurement covariance (`\eqref{eq:Rnu_singular}`, line 859):
$\mathrm{Cov}_P(M(q_1) \tilde{\Theta}) = M(q_1) R_\Theta M^\top(q_1) = \mathrm{nuEstCov}(q_1,
R_\Theta)$. -/
theorem vecCov_quatLinear_eq_nuEstCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (q1 : Fin 4 → ℝ) {thetaTilde : Ω → Fin 3 → ℝ}
    (htheta : ∀ i, MemLp (fun ω => thetaTilde ω i) 2 P) :
    vecCov P (fun ω => quatKinMat q1 *ᵥ thetaTilde ω) = nuEstCov q1 (vecCov P thetaTilde) := by
  rw [vecCov_firstOrder_prop (quatKinMat q1) htheta, nuEstCov_def]

/-- Counterexample refuting the bias-subtracted first-order covariance formulas on lines 804
and 851 (Sections 4.1.3–4.1.4): for a nonzero deterministic perturbation (`P = Measure.dirac ()`),
$J \mathrm{Cov}(X) J^\top - \mathrm{E}[JX]\mathrm{E}[JX]^\top$ has a negative diagonal entry
$-1 < 0$ (hence is not positive semidefinite and differs from $\mathrm{Cov}(JX) = 0$) in both
the `Fin 6` `JXi` case (line 804) and the `Fin 3` `JTheta` case (line 851). -/
theorem not_biasSubtracted_firstOrder_cov :
    let P : Measure Unit := Measure.dirac ()
    let vTilde : Unit → Fin 2 × Fin 3 → ℝ := fun _ p => if p = (0, 0) then 1 else 0
    let JXi : Matrix (Fin 6) (Fin 2 × Fin 3) ℝ :=
      Matrix.of fun i p => if i = 0 ∧ p = (0, 0) then 1 else 0
    let BXi := JXi * vecCov P vTilde * JXiᵀ -
      Matrix.vecMulVec (vecMean P (fun ω => JXi *ᵥ vTilde ω))
        (vecMean P (fun ω => JXi *ᵥ vTilde ω))
    let nuA : Unit → Fin 3 → ℝ := fun _ i => if i = 0 then 1 else 0
    let xiETilde : Unit → Fin 6 → ℝ := fun _ => 0
    let z : Unit → (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ :=
      fun ω => Sum.elim (Sum.elim (nuA ω) (xiETilde ω)) (fun _ => 0)
    let JTheta : Matrix (Fin 3) ((Fin 3 ⊕ Fin 6) ⊕ Unit) ℝ :=
      Matrix.of fun i col => if i = 0 ∧ col = Sum.inl (Sum.inl 0) then 1 else 0
    let BTheta := JTheta *
      Matrix.fromBlocks (Matrix.fromBlocks (vecCov P nuA) 0 0 (vecCov P xiETilde)) 0 0 0 *
      JThetaᵀ -
      Matrix.vecMulVec (vecMean P (fun ω => JTheta *ᵥ z ω))
        (vecMean P (fun ω => JTheta *ᵥ z ω))
    (BXi 0 0 = -1 ∧ ¬ BXi.PosSemidef ∧ BXi ≠ vecCov P (fun ω => JXi *ᵥ vTilde ω)) ∧
    (BTheta 0 0 = -1 ∧ ¬ BTheta.PosSemidef ∧ BTheta ≠ vecCov P (fun ω => JTheta *ᵥ z ω)) := by
  intro P vTilde JXi BXi nuA xiETilde z JTheta BTheta
  have hvecCov_v : vecCov P vTilde = 0 := vecCov_const P _
  have hvecCov_nuA : vecCov P nuA = 0 := vecCov_const P _
  have hvecCov_xi : vecCov P xiETilde = 0 := vecCov_const P (0 : Fin 6 → ℝ)
  have hmean_xi : vecMean P (fun ω => JXi *ᵥ vTilde ω) = fun i => if i = 0 then 1 else 0 := by
    rw [show (fun ω => JXi *ᵥ vTilde ω) = (fun _ => JXi *ᵥ vTilde ()) from rfl, vecMean_const]
    ext i; fin_cases i <;> simp [JXi, vTilde, Matrix.mulVec, dotProduct]
  have hmean_th : vecMean P (fun ω => JTheta *ᵥ z ω) = fun i => if i = 0 then 1 else 0 := by
    rw [show (fun ω => JTheta *ᵥ z ω) = (fun _ => JTheta *ᵥ z ()) from rfl, vecMean_const]
    ext i; fin_cases i <;> simp [JTheta, z, nuA, xiETilde, Matrix.mulVec, dotProduct]
  have hBXi00 : BXi 0 0 = -1 := by
    simp [BXi, hvecCov_v, hmean_xi, Matrix.vecMulVec_apply]
  have hBTh00 : BTheta 0 0 = -1 := by
    have hblk0 :
        Matrix.fromBlocks (Matrix.fromBlocks (vecCov P nuA) 0 0 (vecCov P xiETilde)) 0 0
          (0 : Matrix Unit Unit ℝ) = 0 := by
      ext ((i | i) | u) ((j | j) | v) <;>
        simp [hvecCov_nuA, hvecCov_xi]
    simp [BTheta, hblk0, hmean_th, Matrix.vecMulVec_apply]
  have hnot_psd_xi : ¬ BXi.PosSemidef := by
    intro hpsd
    let e0 : Fin 6 → ℝ := fun i => if i = 0 then 1 else 0
    have hnn := hpsd.dotProduct_mulVec_nonneg e0
    have hdot : star e0 ⬝ᵥ (BXi *ᵥ e0) = -1 := by
      simp [BXi, hvecCov_v, hmean_xi, e0, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    linarith
  have hnot_psd_th : ¬ BTheta.PosSemidef := by
    intro hpsd
    let e0 : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    have hnn := hpsd.dotProduct_mulVec_nonneg e0
    have hblk0 :
        Matrix.fromBlocks (Matrix.fromBlocks (vecCov P nuA) 0 0 (vecCov P xiETilde)) 0 0
          (0 : Matrix Unit Unit ℝ) = 0 := by
      ext ((i | i) | u) ((j | j) | v) <;>
        simp [hvecCov_nuA, hvecCov_xi]
    have hdot : star e0 ⬝ᵥ (BTheta *ᵥ e0) = -1 := by
      simp [BTheta, hblk0, hmean_th, e0, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    linarith
  have hBXi_ne : BXi ≠ vecCov P (fun ω => JXi *ᵥ vTilde ω) := by
    intro heq
    have h00 : BXi 0 0 = (vecCov P (fun ω => JXi *ᵥ vTilde ω)) 0 0 := congrFun (congrFun heq 0) 0
    have hcov0 : vecCov P (fun ω => JXi *ᵥ vTilde ω) = 0 := by
      rw [show (fun ω => JXi *ᵥ vTilde ω) = (fun _ => JXi *ᵥ vTilde ()) from rfl, vecCov_const]
    rw [hBXi00, hcov0, Matrix.zero_apply] at h00
    norm_num at h00
  have hBTh_ne : BTheta ≠ vecCov P (fun ω => JTheta *ᵥ z ω) := by
    intro heq
    have h00 : BTheta 0 0 = (vecCov P (fun ω => JTheta *ᵥ z ω)) 0 0 := congrFun (congrFun heq 0) 0
    have hcov0 : vecCov P (fun ω => JTheta *ᵥ z ω) = 0 := by
      rw [show (fun ω => JTheta *ᵥ z ω) = (fun _ => JTheta *ᵥ z ()) from rfl, vecCov_const]
    rw [hBTh00, hcov0, Matrix.zero_apply] at h00
    norm_num at h00
  exact ⟨⟨hBXi00, hnot_psd_xi, hBXi_ne⟩, ⟨hBTh00, hnot_psd_th, hBTh_ne⟩⟩

/-- Counterexample refuting `\mathrm{E}[\tilde{\mathtt{g}}^2] = 0` on line 855 (Section 4.1.4):
for any constant bias $\tilde{\mathtt{g}} \ne 0$ on a probability space, the uncentered second
moment equals $\tilde{\mathtt{g}}^2 > 0$, whereas the centered variance vanishes (matching the
trailing $0$ block of `vecCov_thetaEstErr_firstOrder`). -/
theorem not_secondMoment_eq_zero_of_const_bias {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {gTilde : ℝ} (hg : gTilde ≠ 0) :
    (∫ _ : Ω, gTilde ^ 2 ∂P = gTilde ^ 2 ∧ ∫ _ : Ω, gTilde ^ 2 ∂P ≠ 0) ∧
    cov[fun _ : Ω => gTilde, fun _ : Ω => gTilde; P] = 0 := by
  refine ⟨⟨?_, ?_⟩, covariance_const_left gTilde⟩
  · simp [integral_const]
  · simp [integral_const, hg]

/-! ### Exact Jacobian $J_\Theta$ and uniform bound (Section 4.1.4) -/

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  refine ((hf.mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
  ext dx
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
  field_simp [hg0]; ring

/-- Gradient of the numerator `phiAvNum` of $\phi_{\mathrm{av}}(a, \xi_e, \mathtt{g})$ with
respect to $(a, \xi_e, \mathtt{g})$. -/
def phiAvNumGrad (z : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ) :
    (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ :=
  let a : Fin 3 → ℝ := fun j => z (Sum.inl (Sum.inl j))
  let ξe : Fin 6 → ℝ := fun j => z (Sum.inl (Sum.inr j))
  let gMag : ℝ := z (Sum.inr ())
  let c : ℝ := gMag * Real.cos (ξe 1) - ξe 0 * ξe 4
  Sum.elim
    (Sum.elim
      ![0, c, -(ξe 0 * ξe 5 * Real.cos (ξe 1))]
      ![-(ξe 4 * a 1 + ξe 5 * a 2 * Real.cos (ξe 1)),
        -((gMag * a 1 - ξe 0 * ξe 5 * a 2) * Real.sin (ξe 1)),
        0, 0, -(ξe 0 * a 1), -(ξe 0 * a 2 * Real.cos (ξe 1))])
    (fun _ => a 1 * Real.cos (ξe 1))

theorem phiAvNumGrad_def (z : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ) :
    phiAvNumGrad z =
      let a : Fin 3 → ℝ := fun j => z (Sum.inl (Sum.inl j))
      let ξe : Fin 6 → ℝ := fun j => z (Sum.inl (Sum.inr j))
      let gMag : ℝ := z (Sum.inr ())
      let c : ℝ := gMag * Real.cos (ξe 1) - ξe 0 * ξe 4
      Sum.elim
        (Sum.elim
          ![0, c, -(ξe 0 * ξe 5 * Real.cos (ξe 1))]
          ![-(ξe 4 * a 1 + ξe 5 * a 2 * Real.cos (ξe 1)),
            -((gMag * a 1 - ξe 0 * ξe 5 * a 2) * Real.sin (ξe 1)),
            0, 0, -(ξe 0 * a 1), -(ξe 0 * a 2 * Real.cos (ξe 1))])
        (fun _ => a 1 * Real.cos (ξe 1)) := by
  unfold phiAvNumGrad; rfl

/-- Gradient of the denominator `phiAvDen` of $\phi_{\mathrm{av}}(a, \xi_e, \mathtt{g})$ with
respect to $(a, \xi_e, \mathtt{g})$. -/
def phiAvDenGrad (z : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ) :
    (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ :=
  let a : Fin 3 → ℝ := fun j => z (Sum.inl (Sum.inl j))
  let ξe : Fin 6 → ℝ := fun j => z (Sum.inl (Sum.inr j))
  let gMag : ℝ := z (Sum.inr ())
  let c : ℝ := gMag * Real.cos (ξe 1) - ξe 0 * ξe 4
  Sum.elim
    (Sum.elim
      ![0, ξe 0 * ξe 5 * Real.cos (ξe 1), c]
      ![-(ξe 4 * a 2) + ξe 5 * a 1 * Real.cos (ξe 1),
        -((gMag * a 2 + ξe 0 * ξe 5 * a 1) * Real.sin (ξe 1)),
        0, 0, -(ξe 0 * a 2), ξe 0 * a 1 * Real.cos (ξe 1)])
    (fun _ => a 2 * Real.cos (ξe 1))

theorem phiAvDenGrad_def (z : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ) :
    phiAvDenGrad z =
      let a : Fin 3 → ℝ := fun j => z (Sum.inl (Sum.inl j))
      let ξe : Fin 6 → ℝ := fun j => z (Sum.inl (Sum.inr j))
      let gMag : ℝ := z (Sum.inr ())
      let c : ℝ := gMag * Real.cos (ξe 1) - ξe 0 * ξe 4
      Sum.elim
        (Sum.elim
          ![0, ξe 0 * ξe 5 * Real.cos (ξe 1), c]
          ![-(ξe 4 * a 2) + ξe 5 * a 1 * Real.cos (ξe 1),
            -((gMag * a 2 + ξe 0 * ξe 5 * a 1) * Real.sin (ξe 1)),
            0, 0, -(ξe 0 * a 2), ξe 0 * a 1 * Real.cos (ξe 1)])
        (fun _ => a 2 * Real.cos (ξe 1)) := by
  unfold phiAvDenGrad; rfl

/-- Jacobian matrix $J_\Theta(z) = \partial f_\Theta(a, \xi_e, \mathtt{g}) /
\partial \mathtt{col}(a, \xi_e, \mathtt{g}) \in \mathbb{R}^{3 \times 10}$ of Section 4.1.4. -/
def fThetaJac (z : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ) :
    Matrix (Fin 3) ((Fin 3 ⊕ Fin 6) ⊕ Unit) ℝ :=
  let a : Fin 3 → ℝ := fun j => z (Sum.inl (Sum.inl j))
  let ξe : Fin 6 → ℝ := fun j => z (Sum.inl (Sum.inr j))
  let gMag : ℝ := z (Sum.inr ())
  let nVal : ℝ := phiAvNum a ξe gMag
  let dVal : ℝ := phiAvDen a ξe gMag
  let r2 : ℝ := nVal ^ 2 + dVal ^ 2
  Matrix.of fun i col =>
    match i with
    | 0 => (dVal * phiAvNumGrad z col - nVal * phiAvDenGrad z col) / r2
    | 1 => if col = Sum.inl (Sum.inr 1) then 1 else 0
    | 2 => if col = Sum.inl (Sum.inr 2) then 1 else 0

theorem fThetaJac_def (z : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ) : fThetaJac z =
    let a : Fin 3 → ℝ := fun j => z (Sum.inl (Sum.inl j))
    let ξe : Fin 6 → ℝ := fun j => z (Sum.inl (Sum.inr j))
    let gMag : ℝ := z (Sum.inr ())
    let nVal : ℝ := phiAvNum a ξe gMag
    let dVal : ℝ := phiAvDen a ξe gMag
    let r2 : ℝ := nVal ^ 2 + dVal ^ 2
    Matrix.of fun i col =>
      match i with
      | 0 => (dVal * phiAvNumGrad z col - nVal * phiAvDenGrad z col) / r2
      | 1 => if col = Sum.inl (Sum.inr 1) then 1 else 0
      | 2 => if col = Sum.inl (Sum.inr 2) then 1 else 0 := by
  unfold fThetaJac; rfl

@[simp]
theorem fThetaJac_apply (z : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ) (i : Fin 3)
    (col : (Fin 3 ⊕ Fin 6) ⊕ Unit) :
    fThetaJac z i col =
      let a : Fin 3 → ℝ := fun j => z (Sum.inl (Sum.inl j))
      let ξe : Fin 6 → ℝ := fun j => z (Sum.inl (Sum.inr j))
      let gMag : ℝ := z (Sum.inr ())
      let nVal : ℝ := phiAvNum a ξe gMag
      let dVal : ℝ := phiAvDen a ξe gMag
      let r2 : ℝ := nVal ^ 2 + dVal ^ 2
      match i with
      | 0 => (dVal * phiAvNumGrad z col - nVal * phiAvDenGrad z col) / r2
      | 1 => if col = Sum.inl (Sum.inr 1) then 1 else 0
      | 2 => if col = Sum.inl (Sum.inr 2) then 1 else 0 := by
  unfold fThetaJac; rfl

/-- Exact Fréchet differentiability of `fTheta` with respect to $(a, \xi_e, \mathtt{g})$ whenever
`phiAvDen a ξe gMag ≠ 0`, with derivative `fThetaJac z`. -/
theorem hasFDerivAt_fTheta {z : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ}
    (hden : phiAvDen (fun j => z (Sum.inl (Sum.inl j)))
      (fun j => z (Sum.inl (Sum.inr j))) (z (Sum.inr ())) ≠ 0) :
    HasFDerivAt
      (fun w : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ =>
        fTheta (fun j => w (Sum.inl (Sum.inl j)))
          (fun j => w (Sum.inl (Sum.inr j))) (w (Sum.inr ())))
      (Matrix.toLin' (fThetaJac z)).toContinuousLinearMap z := by
  let pr : ((Fin 3 ⊕ Fin 6) ⊕ Unit) → (((Fin 3 ⊕ Fin 6) ⊕ Unit) → ℝ) →L[ℝ] ℝ :=
    fun k => ContinuousLinearMap.proj k
  have hp : ∀ k, HasFDerivAt (fun w : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ => w k) (pr k) z :=
    fun k => (pr k).hasFDerivAt
  let pa1 := hp (Sum.inl (Sum.inl 1))
  let pa2 := hp (Sum.inl (Sum.inl 2))
  let pv := hp (Sum.inl (Sum.inr 0))
  let pγ := hp (Sum.inl (Sum.inr 1))
  let pχ := hp (Sum.inl (Sum.inr 2))
  let pγDot := hp (Sum.inl (Sum.inr 4))
  let pχDot := hp (Sum.inl (Sum.inr 5))
  let pg := hp (Sum.inr ())
  have hcosγ : HasFDerivAt (fun w : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ =>
      Real.cos (w (Sum.inl (Sum.inr 1))))
      ((-Real.sin (z (Sum.inl (Sum.inr 1)))) • pr (Sum.inl (Sum.inr 1))) z :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt z pγ
  have hc_d := (pg.mul hcosγ).sub (pv.mul pγDot)
  have hnum_d := (hc_d.mul pa1).sub (((pv.mul pχDot).mul pa2).mul hcosγ)
  have hden_d := (hc_d.mul pa2).add (((pv.mul pχDot).mul pa1).mul hcosγ)
  have hquot_d := hasFDerivAt_div_real hnum_d hden_d
    (by simpa only [phiAvDen_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] using hden)
  have harctan_d := (Real.hasStrictDerivAt_arctan _).hasDerivAt.comp_hasFDerivAt z hquot_d
  let numF' :=
    ((z (Sum.inr ()) * Real.cos (z (Sum.inl (Sum.inr 1))) -
      z (Sum.inl (Sum.inr 0)) * z (Sum.inl (Sum.inr 4))) • pr (Sum.inl (Sum.inl 1)) +
      z (Sum.inl (Sum.inl 1)) •
        ((z (Sum.inr ()) • ((-Real.sin (z (Sum.inl (Sum.inr 1)))) • pr (Sum.inl (Sum.inr 1))) +
          Real.cos (z (Sum.inl (Sum.inr 1))) • pr (Sum.inr ())) -
          (z (Sum.inl (Sum.inr 0)) • pr (Sum.inl (Sum.inr 4)) +
            z (Sum.inl (Sum.inr 4)) • pr (Sum.inl (Sum.inr 0))))) -
    ((z (Sum.inl (Sum.inr 0)) * z (Sum.inl (Sum.inr 5)) * z (Sum.inl (Sum.inl 2))) •
      ((-Real.sin (z (Sum.inl (Sum.inr 1)))) • pr (Sum.inl (Sum.inr 1))) +
      Real.cos (z (Sum.inl (Sum.inr 1))) •
        ((z (Sum.inl (Sum.inr 0)) * z (Sum.inl (Sum.inr 5))) • pr (Sum.inl (Sum.inl 2)) +
          z (Sum.inl (Sum.inl 2)) •
            (z (Sum.inl (Sum.inr 0)) • pr (Sum.inl (Sum.inr 5)) +
              z (Sum.inl (Sum.inr 5)) • pr (Sum.inl (Sum.inr 0)))))
  let denF' :=
    ((z (Sum.inr ()) * Real.cos (z (Sum.inl (Sum.inr 1))) -
      z (Sum.inl (Sum.inr 0)) * z (Sum.inl (Sum.inr 4))) • pr (Sum.inl (Sum.inl 2)) +
      z (Sum.inl (Sum.inl 2)) •
        ((z (Sum.inr ()) • ((-Real.sin (z (Sum.inl (Sum.inr 1)))) • pr (Sum.inl (Sum.inr 1))) +
          Real.cos (z (Sum.inl (Sum.inr 1))) • pr (Sum.inr ())) -
          (z (Sum.inl (Sum.inr 0)) • pr (Sum.inl (Sum.inr 4)) +
            z (Sum.inl (Sum.inr 4)) • pr (Sum.inl (Sum.inr 0))))) +
    ((z (Sum.inl (Sum.inr 0)) * z (Sum.inl (Sum.inr 5)) * z (Sum.inl (Sum.inl 1))) •
      ((-Real.sin (z (Sum.inl (Sum.inr 1)))) • pr (Sum.inl (Sum.inr 1))) +
      Real.cos (z (Sum.inl (Sum.inr 1))) •
        ((z (Sum.inl (Sum.inr 0)) * z (Sum.inl (Sum.inr 5))) • pr (Sum.inl (Sum.inl 1)) +
          z (Sum.inl (Sum.inl 1)) •
            (z (Sum.inl (Sum.inr 0)) • pr (Sum.inl (Sum.inr 5)) +
              z (Sum.inl (Sum.inr 5)) • pr (Sum.inl (Sum.inr 0)))))
  have hnum_sum : ∀ dx : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ,
      numF' dx = ∑ col : (Fin 3 ⊕ Fin 6) ⊕ Unit, phiAvNumGrad z col * dx col := fun dx => by
    simp only [numF', phiAvNumGrad, sub_apply, add_apply, smul_apply, smul_eq_mul, pr,
      ContinuousLinearMap.proj_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_six,
      Fintype.sum_unique, PUnit.default_eq_unit, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hden_sum : ∀ dx : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ,
      denF' dx = ∑ col : (Fin 3 ⊕ Fin 6) ⊕ Unit, phiAvDenGrad z col * dx col := fun dx => by
    simp only [denF', phiAvDenGrad, sub_apply, add_apply, smul_apply, smul_eq_mul, pr,
      ContinuousLinearMap.proj_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_six,
      Fintype.sum_unique, PUnit.default_eq_unit, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  let nVal := phiAvNum (fun j => z (Sum.inl (Sum.inl j)))
    (fun j => z (Sum.inl (Sum.inr j))) (z (Sum.inr ()))
  let dVal := phiAvDen (fun j => z (Sum.inl (Sum.inl j)))
    (fun j => z (Sum.inl (Sum.inr j))) (z (Sum.inr ()))
  have hd_ne : dVal ≠ 0 := hden
  let rows : Fin 3 → ((Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ) →L[ℝ] ℝ :=
    fun i => ∑ col, fThetaJac z i col • pr col
  have hpi : HasFDerivAt
      (fun w : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ =>
        fTheta (fun j => w (Sum.inl (Sum.inl j)))
          (fun j => w (Sum.inl (Sum.inr j))) (w (Sum.inr ())))
      (ContinuousLinearMap.pi rows) z := by
    have hfun : (fun w : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ =>
        fTheta (fun j => w (Sum.inl (Sum.inl j)))
          (fun j => w (Sum.inl (Sum.inr j))) (w (Sum.inr ()))) =
        fun w i =>
          ![phiAv (fun j => w (Sum.inl (Sum.inl j)))
              (fun j => w (Sum.inl (Sum.inr j))) (w (Sum.inr ())),
            w (Sum.inl (Sum.inr 1)), w (Sum.inl (Sum.inr 2))] i := by
      ext w i; simp [fTheta_def]
    rw [hfun, hasFDerivAt_pi]
    intro i
    fin_cases i
    · refine harctan_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        simp [phiAv_def, phiAvNum_def, phiAvDen_def]) |>.congr_fderiv ?_
      ext dx
      simp only [smul_apply, sub_apply, smul_eq_mul, rows, fThetaJac_apply, pr,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply]
      have hLHS :
          (1 / (1 + (nVal / dVal) ^ 2)) * ((dVal ^ 2)⁻¹ * (dVal * numF' dx - nVal * denF' dx)) =
            ∑ col, (dVal * phiAvNumGrad z col - nVal * phiAvDenGrad z col) /
              (nVal ^ 2 + dVal ^ 2) * dx col := by
        rw [hnum_sum dx, hden_sum dx, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ => ?_
        have hr2_ne : nVal ^ 2 + dVal ^ 2 ≠ 0 := by positivity [hd_ne]
        field_simp [hd_ne, hr2_ne]; ring
      simpa only [nVal, dVal, phiAvNum_def, phiAvDen_def, numF', denF', pr,
        sub_apply, add_apply, smul_apply, smul_eq_mul,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply] using hLHS
    · refine pγ.congr_fderiv ?_
      ext dx; simp [rows, pr, fThetaJac_apply]
    · refine pχ.congr_fderiv ?_
      ext dx; simp [rows, pr, fThetaJac_apply]
  refine hpi.congr_fderiv ?_
  ext dx i
  simp [rows, pr, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Uniform entrywise bound on $J_\Theta$ under `NonBallisticCond` (Assumption 2, Section 4.1.4
line 855): whenever $\phi_{\mathrm{av,den}}(a, \xi_e, \mathtt{g}) > \underline{a} > 0$, $\|a\| \le
\overline{a}$, $\|\xi_e\| \le \overline{\xi}$, and $|\mathtt{g}| \le \overline{g}$, every entry
of `fThetaJac z` is uniformly bounded. -/
theorem abs_fThetaJac_le_of_nonBallisticCond {z : (Fin 3 ⊕ Fin 6) ⊕ Unit → ℝ}
    {aMin aMax xiMax gMax : ℝ} (haMin : 0 < aMin)
    (hNB : NonBallisticCond (fun j => z (Sum.inl (Sum.inl j)))
      (fun j => z (Sum.inl (Sum.inr j))) (z (Sum.inr ())) aMin)
    (haMax : ‖fun j : Fin 3 => z (Sum.inl (Sum.inl j))‖ ≤ aMax)
    (hxiMax : ‖fun j : Fin 6 => z (Sum.inl (Sum.inr j))‖ ≤ xiMax)
    (hgMax : |z (Sum.inr ())| ≤ gMax)
    (i : Fin 3) (col : (Fin 3 ⊕ Fin 6) ⊕ Unit) :
    let B := (gMax + xiMax ^ 2) + (gMax + xiMax ^ 2 + 2 * xiMax + 1) * aMax
    |fThetaJac z i col| ≤ max 1 (2 * B / aMin) := by
  intro B
  let a : Fin 3 → ℝ := fun j => z (Sum.inl (Sum.inl j))
  let ξe : Fin 6 → ℝ := fun j => z (Sum.inl (Sum.inr j))
  let gMag : ℝ := z (Sum.inr ())
  have ha_nn : 0 ≤ aMax := (norm_nonneg a).trans haMax
  have hxi_nn : 0 ≤ xiMax := (norm_nonneg ξe).trans hxiMax
  have hg_nn : 0 ≤ gMax := (abs_nonneg gMag).trans hgMax
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have ha_bnd : ∀ j : Fin 3, |a j| ≤ aMax := fun j =>
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm a j) haMax
  have hxi_bnd : ∀ j : Fin 6, |ξe j| ≤ xiMax := fun j =>
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ξe j) hxiMax
  have hc_bnd : |gMag * Real.cos (ξe 1) - ξe 0 * ξe 4| ≤ gMax + xiMax ^ 2 := by
    calc |gMag * Real.cos (ξe 1) - ξe 0 * ξe 4|
        ≤ |gMag * Real.cos (ξe 1)| + |ξe 0 * ξe 4| := abs_sub _ _
      _ = |gMag| * |Real.cos (ξe 1)| + |ξe 0| * |ξe 4| := by simp only [abs_mul]
      _ ≤ gMax * 1 + xiMax * xiMax :=
          add_le_add (mul_le_mul hgMax (Real.abs_cos_le_one _) (abs_nonneg _) hg_nn)
            (mul_le_mul (hxi_bnd 0) (hxi_bnd 4) (abs_nonneg _) hxi_nn)
      _ = gMax + xiMax ^ 2 := by ring
  have hnum_grad : |phiAvNumGrad z col| ≤ B := by
    have ha1 := ha_bnd 1; have ha2 := ha_bnd 2
    have h0 := hxi_bnd 0; have h4 := hxi_bnd 4; have h5 := hxi_bnd 5
    have hcos := Real.abs_cos_le_one (ξe 1)
    have hsin := Real.abs_sin_le_one (ξe 1)
    rcases col with (j | j) | ⟨⟩
    · fin_cases j
      · change |(0 : ℝ)| ≤ B; simpa only [abs_zero] using hB_nn
      · change |gMag * Real.cos (ξe 1) - ξe 0 * ξe 4| ≤ B
        exact hc_bnd.trans (by dsimp [B]; nlinarith)
      · change |-(ξe 0 * ξe 5 * Real.cos (ξe 1))| ≤ B
        rw [abs_neg, abs_mul, abs_mul]
        calc |ξe 0| * |ξe 5| * |Real.cos (ξe 1)| ≤ xiMax * xiMax * 1 :=
              mul_le_mul (mul_le_mul h0 h5 (abs_nonneg _) hxi_nn) hcos
                (abs_nonneg _) (by positivity)
          _ ≤ B := by dsimp [B]; nlinarith
    · fin_cases j
      · change |-(ξe 4 * a 1 + ξe 5 * a 2 * Real.cos (ξe 1))| ≤ B
        rw [abs_neg]
        calc |ξe 4 * a 1 + ξe 5 * a 2 * Real.cos (ξe 1)|
            ≤ |ξe 4| * |a 1| + |ξe 5| * |a 2| * |Real.cos (ξe 1)| :=
              (abs_add_le _ _).trans (by simp only [abs_mul]; rfl)
          _ ≤ xiMax * aMax + xiMax * aMax * 1 :=
              add_le_add (mul_le_mul h4 ha1 (abs_nonneg _) hxi_nn)
                (mul_le_mul (mul_le_mul h5 ha2 (abs_nonneg _) hxi_nn) hcos (abs_nonneg _)
                  (by positivity))
          _ ≤ B := by dsimp [B]; nlinarith
      · change |-((gMag * a 1 - ξe 0 * ξe 5 * a 2) * Real.sin (ξe 1))| ≤ B
        rw [abs_neg, abs_mul]
        calc |gMag * a 1 - ξe 0 * ξe 5 * a 2| * |Real.sin (ξe 1)|
            ≤ (|gMag| * |a 1| + |ξe 0| * |ξe 5| * |a 2|) * |Real.sin (ξe 1)| :=
              mul_le_mul_of_nonneg_right
                ((abs_sub _ _).trans (by simp only [abs_mul]; rfl)) (abs_nonneg _)
          _ ≤ (gMax * aMax + xiMax * xiMax * aMax) * 1 :=
              mul_le_mul (add_le_add (mul_le_mul hgMax ha1 (abs_nonneg _) hg_nn)
                (mul_le_mul (mul_le_mul h0 h5 (abs_nonneg _) hxi_nn) ha2 (abs_nonneg _)
                  (by positivity))) hsin (abs_nonneg _) (by positivity)
          _ ≤ B := by dsimp [B]; nlinarith
      · change |(0 : ℝ)| ≤ B; simpa only [abs_zero] using hB_nn
      · change |(0 : ℝ)| ≤ B; simpa only [abs_zero] using hB_nn
      · change |-(ξe 0 * a 1)| ≤ B
        rw [abs_neg, abs_mul]
        calc |ξe 0| * |a 1| ≤ xiMax * aMax := mul_le_mul h0 ha1 (abs_nonneg _) hxi_nn
          _ ≤ B := by dsimp [B]; nlinarith
      · change |-(ξe 0 * a 2 * Real.cos (ξe 1))| ≤ B
        rw [abs_neg, abs_mul, abs_mul]
        calc |ξe 0| * |a 2| * |Real.cos (ξe 1)| ≤ xiMax * aMax * 1 :=
              mul_le_mul (mul_le_mul h0 ha2 (abs_nonneg _) hxi_nn) hcos
                (abs_nonneg _) (by positivity)
          _ ≤ B := by dsimp [B]; nlinarith
    · simp only [phiAvNumGrad, Sum.elim_inr, abs_mul]
      calc |a 1| * |Real.cos (ξe 1)| ≤ aMax * 1 := mul_le_mul ha1 hcos (abs_nonneg _) ha_nn
        _ ≤ B := by dsimp [B]; nlinarith
  have hden_grad : |phiAvDenGrad z col| ≤ B := by
    have ha1 := ha_bnd 1; have ha2 := ha_bnd 2
    have h0 := hxi_bnd 0; have h4 := hxi_bnd 4; have h5 := hxi_bnd 5
    have hcos := Real.abs_cos_le_one (ξe 1)
    have hsin := Real.abs_sin_le_one (ξe 1)
    rcases col with (j | j) | ⟨⟩
    · fin_cases j
      · change |(0 : ℝ)| ≤ B; simpa only [abs_zero] using hB_nn
      · change |ξe 0 * ξe 5 * Real.cos (ξe 1)| ≤ B
        rw [abs_mul, abs_mul]
        calc |ξe 0| * |ξe 5| * |Real.cos (ξe 1)| ≤ xiMax * xiMax * 1 :=
              mul_le_mul (mul_le_mul h0 h5 (abs_nonneg _) hxi_nn) hcos
                (abs_nonneg _) (by positivity)
          _ ≤ B := by dsimp [B]; nlinarith
      · change |gMag * Real.cos (ξe 1) - ξe 0 * ξe 4| ≤ B
        exact hc_bnd.trans (by dsimp [B]; nlinarith)
    · fin_cases j
      · change |-(ξe 4 * a 2) + ξe 5 * a 1 * Real.cos (ξe 1)| ≤ B
        calc |-(ξe 4 * a 2) + ξe 5 * a 1 * Real.cos (ξe 1)|
            ≤ |ξe 4| * |a 2| + |ξe 5| * |a 1| * |Real.cos (ξe 1)| :=
              (abs_add_le _ _).trans (by simp only [abs_neg, abs_mul]; rfl)
          _ ≤ xiMax * aMax + xiMax * aMax * 1 :=
              add_le_add (mul_le_mul h4 ha2 (abs_nonneg _) hxi_nn)
                (mul_le_mul (mul_le_mul h5 ha1 (abs_nonneg _) hxi_nn) hcos (abs_nonneg _)
                  (by positivity))
          _ ≤ B := by dsimp [B]; nlinarith
      · change |-((gMag * a 2 + ξe 0 * ξe 5 * a 1) * Real.sin (ξe 1))| ≤ B
        rw [abs_neg, abs_mul]
        calc |gMag * a 2 + ξe 0 * ξe 5 * a 1| * |Real.sin (ξe 1)|
            ≤ (|gMag| * |a 2| + |ξe 0| * |ξe 5| * |a 1|) * |Real.sin (ξe 1)| :=
              mul_le_mul_of_nonneg_right
                ((abs_add_le _ _).trans (by simp only [abs_mul]; rfl)) (abs_nonneg _)
          _ ≤ (gMax * aMax + xiMax * xiMax * aMax) * 1 :=
              mul_le_mul (add_le_add (mul_le_mul hgMax ha2 (abs_nonneg _) hg_nn)
                (mul_le_mul (mul_le_mul h0 h5 (abs_nonneg _) hxi_nn) ha1 (abs_nonneg _)
                  (by positivity))) hsin (abs_nonneg _) (by positivity)
          _ ≤ B := by dsimp [B]; nlinarith
      · change |(0 : ℝ)| ≤ B; simpa only [abs_zero] using hB_nn
      · change |(0 : ℝ)| ≤ B; simpa only [abs_zero] using hB_nn
      · change |-(ξe 0 * a 2)| ≤ B
        rw [abs_neg, abs_mul]
        calc |ξe 0| * |a 2| ≤ xiMax * aMax := mul_le_mul h0 ha2 (abs_nonneg _) hxi_nn
          _ ≤ B := by dsimp [B]; nlinarith
      · change |ξe 0 * a 1 * Real.cos (ξe 1)| ≤ B
        rw [abs_mul, abs_mul]
        calc |ξe 0| * |a 1| * |Real.cos (ξe 1)| ≤ xiMax * aMax * 1 :=
              mul_le_mul (mul_le_mul h0 ha1 (abs_nonneg _) hxi_nn) hcos
                (abs_nonneg _) (by positivity)
          _ ≤ B := by dsimp [B]; nlinarith
    · simp only [phiAvDenGrad, Sum.elim_inr, abs_mul]
      calc |a 2| * |Real.cos (ξe 1)| ≤ aMax * 1 := mul_le_mul ha2 hcos (abs_nonneg _) ha_nn
        _ ≤ B := by dsimp [B]; nlinarith
  fin_cases i
  · simp only [fThetaJac_apply]
    let nVal := phiAvNum a ξe gMag
    let dVal := phiAvDen a ξe gMag
    let rad := Real.sqrt (nVal ^ 2 + dVal ^ 2)
    have hd_pos : aMin < dVal := (nonBallisticCond_iff a ξe gMag aMin).mp hNB
    have hd0 : 0 < dVal := haMin.trans hd_pos
    have hr_ge : aMin < rad := by
      have ha2_lt : aMin ^ 2 < nVal ^ 2 + dVal ^ 2 := by
        nlinarith [sq_nonneg nVal, haMin, hd_pos]
      exact (Real.sqrt_sq haMin.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) ha2_lt)
    have hr_pos : 0 < rad := haMin.trans hr_ge
    have hr2 : rad ^ 2 = nVal ^ 2 + dVal ^ 2 := Real.sq_sqrt (by positivity)
    have hn_le : |nVal| ≤ rad := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg dVal])
    have hd_le : |dVal| ≤ rad := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg nVal])
    have hnum_le : |dVal * phiAvNumGrad z col - nVal * phiAvDenGrad z col| ≤ 2 * rad * B := by
      calc _ ≤ |dVal * phiAvNumGrad z col| + |nVal * phiAvDenGrad z col| := abs_sub _ _
        _ = |dVal| * |phiAvNumGrad z col| + |nVal| * |phiAvDenGrad z col| := by
            simp only [abs_mul]
        _ ≤ rad * B + rad * B :=
            add_le_add (mul_le_mul hd_le hnum_grad (abs_nonneg _) hr_pos.le)
              (mul_le_mul hn_le hden_grad (abs_nonneg _) hr_pos.le)
        _ = 2 * rad * B := by ring
    have hr2_pos : 0 < nVal ^ 2 + dVal ^ 2 := by positivity
    have hdiv : |(dVal * phiAvNumGrad z col - nVal * phiAvDenGrad z col) / (nVal ^ 2 + dVal ^ 2)| ≤
        2 * B / aMin := by
      rw [abs_div, abs_of_pos hr2_pos, ← hr2]
      calc |dVal * phiAvNumGrad z col - nVal * phiAvDenGrad z col| / rad ^ 2
          ≤ (2 * rad * B) / rad ^ 2 := div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = 2 * B / rad := by field_simp [hr_pos.ne']
        _ ≤ 2 * B / aMin := div_le_div_of_nonneg_left (by positivity) haMin hr_ge.le
    exact hdiv.trans (le_max_right _ _)
  · simp only [fThetaJac_apply]
    split_ifs
    · simpa only [abs_one] using le_max_left (1 : ℝ) (2 * B / aMin)
    · simpa only [abs_zero] using zero_le_one.trans (le_max_left (1 : ℝ) (2 * B / aMin))
  · simp only [fThetaJac_apply]
    split_ifs
    · simpa only [abs_one] using le_max_left (1 : ℝ) (2 * B / aMin)
    · simpa only [abs_zero] using zero_le_one.trans (le_max_left (1 : ℝ) (2 * B / aMin))

end

end Papers.arxiv_2302_06265

end
