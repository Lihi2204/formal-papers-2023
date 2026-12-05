module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Yongxin Chen, "Data-Driven
   Adversarial Online Control for Unknown Linear Systems", arXiv:2308.08138 (v1),
   https://arxiv.org/abs/2308.08138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08138.Definitions
public import Papers.arxiv_2308_08138.LStepRepresentation
public import Papers.arxiv_2308_08138.TrajectoryEstimation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum

/-!
# Output-Feedback Adversarial Online Control, Corollary 1, Non-Vacuity, and Counterexamples

This module formalizes Section 6 and Appendix B (`\label{subsec: alg yt}`) of `arXiv:2308.08138v1`,
alongside a joint intended-domain non-vacuity witness and compiling counterexamples for literal
discrepancies in the source text:

1. **Output-feedback LTI dynamics, observed accumulated disturbance, and ODAC**: output-feedback
   matrices `OutputLTIMatrices`, noisy output trajectory `noisyOutputTrajectory`, literal observed
   accumulated disturbance `obsAccDisturbance` (`obsAccDisturbance_eq_mulVec_add`,
   `euclideanVecNorm_obsAccDisturbance_le`, `noisyOutput_eq_cleanOutput_add_obsAccDisturbance`),
   index-shifted observed accumulated disturbance `obsAccDisturbanceShifted`
   (`obsAccDisturbanceShifted_eq_mulVec_add`,
   `noisyOutput_eq_cleanOutput_add_obsAccDisturbanceShifted`), Observed Disturbance-Action
   Controller `odacControl`, reference classes `odacTrajectorySet` and `odacShiftedTrajectorySet`,
   and Algorithm 5 (`etcODACPolicy`).
2. **Input-output behavioral Hankel characterization (Corollary 1)**:
   `clean_output_trajectory_iff_blockHankel` (`\label{coro: Hankel_y}`).
3. **Latent-state reduction**: `output_reduces_to_latent_lti` reducing output-feedback dynamics to a
   $p$-dimensional LTI system whenever $C A = \bar{A} C$ with $(1, \rho)$-stable $\bar{A}$.
4. **Joint non-vacuity and literal-statement counterexamples**:
   `exists_intended_domain_lti_witness`, `exists_lemma_previous_work_converse_counterexample`,
   `exists_lemma_hhatH_bound_counterexample`,
   `exists_output_single_row_hankel_counterexample`,
   `exists_output_no_latent_factorization_counterexample`, and
   `exists_output_eq24_timevarying_noise_counterexample`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Matrix Optimization
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Output-Feedback LTI Dynamics, Observed Accumulated Disturbance, and ODAC -/

section OutputFeedbackDynamics

/-- Output-feedback discrete-time LTI matrices $(A, B, C)$ extending `LTIMatrices n m` with
observation matrix $C \in \mathbb{R}^{p \times n}$ for $y_t = C x_t + e_t$. -/
@[ext]
structure OutputLTIMatrices (n m p : ℕ) extends LTIMatrices n m where
  /-- Observation matrix $C \in \mathbb{R}^{p \times n}$. -/
  C : Matrix (Fin p) (Fin n) ℝ

/-- Noisy output trajectory $y_t = C x_t + e_t$ driven by state disturbance $w$ and measurement
disturbance $e$ from initial state $x_0 \in \mathbb{R}^n$. -/
def noisyOutputTrajectory {n m p : ℕ} (outSys : OutputLTIMatrices n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) (t : ℕ) : Fin p → ℝ :=
  outSys.C *ᵥ noisyTrajectory outSys.toLTIMatrices x₀ u w t + e t

/-- Defining formula for `noisyOutputTrajectory`. -/
theorem noisyOutputTrajectory_def {n m p : ℕ} (outSys : OutputLTIMatrices n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) (t : ℕ) :
    noisyOutputTrajectory outSys x₀ u w e t =
      outSys.C *ᵥ noisyTrajectory outSys.toLTIMatrices x₀ u w t + e t := rfl

@[simp, grind =]
lemma noisyOutputTrajectory_zero {n m p : ℕ} (outSys : OutputLTIMatrices n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) :
    noisyOutputTrajectory outSys x₀ u w e 0 = outSys.C *ᵥ x₀ + e 0 := rfl

/-- Observed accumulated disturbance
$\mathbf{w}_t^o = e_t + \sum_{i=0}^t C A^i w_{t-i}$. -/
def obsAccDisturbance {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) (t : ℕ) : Fin p → ℝ :=
  e t + ∑ i ∈ Finset.range (t + 1), (outSys.C * outSys.A ^ i) *ᵥ w (t - i)

/-- Defining formula for `obsAccDisturbance`. -/
theorem obsAccDisturbance_def {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) (t : ℕ) :
    obsAccDisturbance outSys w e t =
      e t + ∑ i ∈ Finset.range (t + 1), (outSys.C * outSys.A ^ i) *ᵥ w (t - i) := rfl

/-- Identity $\mathbf{w}_t^o = C \mathbf{w}_t + e_t$ relating observed and state accumulated
disturbances. -/
theorem obsAccDisturbance_eq_mulVec_add {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) (t : ℕ) :
    obsAccDisturbance outSys w e t = outSys.C *ᵥ accDisturbance outSys.A w t + e t := by
  rw [obsAccDisturbance_def, accDisturbance_def, ← mulVecLin_apply, map_sum outSys.C.mulVecLin,
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVecLin_apply, mulVec_mulVec]

/-- Uniform $\ell^2$-norm bound $\|\mathbf{w}_t^o\|_2 \le \frac{(\|C\| + 1 - \rho)\varepsilon}
{1 - \rho}$ under $(1, \rho)$-exponential stability and $\varepsilon$-bounded disturbances. -/
theorem euclideanVecNorm_obsAccDisturbance_le {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    {w : ℕ → Fin n → ℝ} {e : ℕ → Fin p → ℝ} {ρ ε : ℝ}
    (hA : ExpStable outSys.A 1 ρ) (hw : IsBoundedDisturbance w ε)
    (he : IsBoundedDisturbance e ε) (t : ℕ) :
    euclideanVecNorm (obsAccDisturbance outSys w e t) ≤
      (‖outSys.C‖ + 1 - ρ) * ε / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have h1ρ_ne : 1 - ρ ≠ 0 := ne_of_gt h1ρ
  rw [obsAccDisturbance_eq_mulVec_add]
  calc euclideanVecNorm (outSys.C *ᵥ accDisturbance outSys.A w t + e t)
      ≤ euclideanVecNorm (outSys.C *ᵥ accDisturbance outSys.A w t) +
          euclideanVecNorm (e t) := euclideanVecNorm_add_le _ _
    _ ≤ ‖outSys.C‖ * euclideanVecNorm (accDisturbance outSys.A w t) + ε :=
        add_le_add (euclideanVecNorm_mulVec_le _ _) (he.2 t)
    _ ≤ ‖outSys.C‖ * (ε / (1 - ρ)) + ε :=
        add_le_add (mul_le_mul_of_nonneg_left
          (euclideanVecNorm_accDisturbance_le hA hw t) (norm_nonneg _)) le_rfl
    _ = (‖outSys.C‖ + 1 - ρ) * ε / (1 - ρ) := by
        field_simp [h1ρ_ne]
        ring

/-- Output decomposition $y_{t+1} = C x_{t+1}^c + \mathbf{w}_t^o + (e_{t+1} - e_t)$ for a
zero-initialized noisy output trajectory. -/
theorem noisyOutput_eq_cleanOutput_add_obsAccDisturbance {n m p : ℕ}
    (outSys : OutputLTIMatrices n m p) (u : ℕ → Fin m → ℝ)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) (t : ℕ) :
    noisyOutputTrajectory outSys 0 u w e (t + 1) =
      outSys.C *ᵥ controlTrajectory outSys.A outSys.B 0 u (t + 1) +
        obsAccDisturbance outSys w e t + (e (t + 1) - e t) := by
  rw [noisyOutputTrajectory_def, noisyState_eq_cleanState_add_accDisturbance, mulVec_add,
    obsAccDisturbance_eq_mulVec_add]
  abel

/-- Exact output decomposition $y_{t+1} = C x_{t+1}^c + \mathbf{w}_t^o$ when consecutive
measurement disturbances coincide ($e_{t+1} = e_t$). -/
theorem noisyOutput_eq_cleanOutput_add_obsAccDisturbance_of_eq {n m p : ℕ}
    (outSys : OutputLTIMatrices n m p) (u : ℕ → Fin m → ℝ)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) {t : ℕ} (he : e (t + 1) = e t) :
    noisyOutputTrajectory outSys 0 u w e (t + 1) =
      outSys.C *ᵥ controlTrajectory outSys.A outSys.B 0 u (t + 1) +
        obsAccDisturbance outSys w e t := by
  rw [noisyOutput_eq_cleanOutput_add_obsAccDisturbance, he, sub_self, add_zero]

/-- Index-shifted observed accumulated disturbance
$\tilde{\mathbf{w}}_t^o = e_{t+1} + \sum_{i=0}^t C A^i w_{t-i}$, aligning the measurement noise
index with $y_{t+1} = C x_{t+1} + e_{t+1}$. -/
def obsAccDisturbanceShifted {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) (t : ℕ) : Fin p → ℝ :=
  e (t + 1) + ∑ i ∈ Finset.range (t + 1), (outSys.C * outSys.A ^ i) *ᵥ w (t - i)

/-- Defining formula for `obsAccDisturbanceShifted`. -/
theorem obsAccDisturbanceShifted_def {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) (t : ℕ) :
    obsAccDisturbanceShifted outSys w e t =
      e (t + 1) + ∑ i ∈ Finset.range (t + 1), (outSys.C * outSys.A ^ i) *ᵥ w (t - i) := rfl

/-- Identity $\tilde{\mathbf{w}}_t^o = C \mathbf{w}_t + e_{t+1}$ relating the index-shifted
observed and state accumulated disturbances. -/
theorem obsAccDisturbanceShifted_eq_mulVec_add {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) (t : ℕ) :
    obsAccDisturbanceShifted outSys w e t =
      outSys.C *ᵥ accDisturbance outSys.A w t + e (t + 1) := by
  rw [obsAccDisturbanceShifted_def, accDisturbance_def, ← mulVecLin_apply,
    map_sum outSys.C.mulVecLin, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVecLin_apply, mulVec_mulVec]

/-- Exact output decomposition $y_{t+1} = C x_{t+1}^c + \tilde{\mathbf{w}}_t^o$ (repaired
Eq. `(24)`) for arbitrary time-varying measurement noise $e$ from a zero initial state. -/
theorem noisyOutput_eq_cleanOutput_add_obsAccDisturbanceShifted {n m p : ℕ}
    (outSys : OutputLTIMatrices n m p) (u : ℕ → Fin m → ℝ)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ) (t : ℕ) :
    noisyOutputTrajectory outSys 0 u w e (t + 1) =
      outSys.C *ᵥ controlTrajectory outSys.A outSys.B 0 u (t + 1) +
        obsAccDisturbanceShifted outSys w e t := by
  rw [noisyOutputTrajectory_def, noisyState_eq_cleanState_add_accDisturbance, mulVec_add,
    obsAccDisturbanceShifted_eq_mulVec_add, add_assoc]

/-- Observed Disturbance-Action Controller (ODAC)
$u_t^{(\mathrm{ODAC})} = \sum_{i=1}^L M^{(i)} \mathbf{w}_{t-i}^o$ with $\mathbf{w}_s^o = 0$ for
$s < 0$. -/
def odacControl {m p L : ℕ} (M : Fin L → Matrix (Fin m) (Fin p) ℝ)
    (obsAccW : ℕ → Fin p → ℝ) (t : ℕ) : Fin m → ℝ :=
  ∑ i : Fin L, M i *ᵥ histVec obsAccW t (i.1 + 1)

@[simp]
lemma odacControl_eq_adacPolicyControl {m p L : ℕ} (M : Fin L → Matrix (Fin m) (Fin p) ℝ)
    (obsAccW : ℕ → Fin p → ℝ) (t : ℕ) :
    odacControl M obsAccW t = adacPolicyControl M obsAccW t := rfl

/-- Zero-initialized output trajectory $y_t(\mathbf{M} \mid \{\mathbf{w}_t^o\})$ driven by
`odacControl M obsAccW`, state disturbance `w`, and measurement noise `e`. -/
def odacPolicyOutput {n m p L : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (M : Fin L → Matrix (Fin m) (Fin p) ℝ) (obsAccW : ℕ → Fin p → ℝ) : ℕ → Fin p → ℝ :=
  noisyOutputTrajectory outSys 0 (odacControl M obsAccW) w e

/-- Definitional formula for `odacPolicyOutput`. -/
theorem odacPolicyOutput_def {n m p L : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (M : Fin L → Matrix (Fin m) (Fin p) ℝ) (obsAccW : ℕ → Fin p → ℝ) :
    odacPolicyOutput outSys w e M obsAccW =
      noisyOutputTrajectory outSys 0 (odacControl M obsAccW) w e := rfl

/-- Reference ODAC trajectory class $\Pi^{\mathrm{ODAC}}$ induced by controller set $\mathbb{M}$
and observed accumulated disturbances $\mathbf{w}_t^o$. -/
def odacTrajectorySet {n m p L : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)) :
    Set ((ℕ → Fin m → ℝ) × (ℕ → Fin p → ℝ)) :=
  { traj | ∃ M ∈ Mset,
      traj = (odacControl M (obsAccDisturbance outSys w e),
              odacPolicyOutput outSys w e M (obsAccDisturbance outSys w e)) }

/-- Definitional formula for `odacTrajectorySet`. -/
theorem odacTrajectorySet_def {n m p L : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)) :
    odacTrajectorySet outSys w e Mset =
      { traj | ∃ M ∈ Mset,
          traj = (odacControl M (obsAccDisturbance outSys w e),
                  odacPolicyOutput outSys w e M (obsAccDisturbance outSys w e)) } := rfl

/-- Reference ODAC trajectory class $\tilde{\Pi}^{\mathrm{ODAC}}$ induced by controller set
$\mathbb{M}$ and index-shifted observed accumulated disturbances $\tilde{\mathbf{w}}_t^o$. -/
def odacShiftedTrajectorySet {n m p L : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)) :
    Set ((ℕ → Fin m → ℝ) × (ℕ → Fin p → ℝ)) :=
  { traj | ∃ M ∈ Mset,
      traj = (odacControl M (obsAccDisturbanceShifted outSys w e),
              odacPolicyOutput outSys w e M (obsAccDisturbanceShifted outSys w e)) }

/-- Definitional formula for `odacShiftedTrajectorySet`. -/
theorem odacShiftedTrajectorySet_def {n m p L : ℕ} (outSys : OutputLTIMatrices n m p)
    (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)) :
    odacShiftedTrajectorySet outSys w e Mset =
      { traj | ∃ M ∈ Mset,
          traj = (odacControl M (obsAccDisturbanceShifted outSys w e),
                  odacPolicyOutput outSys w e M (obsAccDisturbanceShifted outSys w e)) } := rfl

/-- One-step history update `(x, y, u, obsAccW, M)` for Stage 2 of Algorithm 5 (`etcODACPolicy`). -/
noncomputable def cleanTrajODACStep {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (c : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (yData : ℕ → Fin p → ℝ) (t : ℕ)
    (hist : (ℕ → Fin n → ℝ) × (ℕ → Fin p → ℝ) × (ℕ → Fin m → ℝ) × (ℕ → Fin p → ℝ) ×
      (Fin L → Matrix (Fin m) (Fin p) ℝ)) :
    (ℕ → Fin n → ℝ) × (ℕ → Fin p → ℝ) × (ℕ → Fin m → ℝ) × (ℕ → Fin p → ℝ) ×
      (Fin L → Matrix (Fin m) (Fin p) ℝ) :=
  let M_t := hist.2.2.2.2
  let u_t := odacControl M_t hist.2.2.2.1 t
  let u_next := Function.update hist.2.2.1 t u_t
  let x_tp1 := outSys.A *ᵥ hist.1 t + outSys.B *ᵥ u_t + w t
  let x_next := Function.update hist.1 (t + 1) x_tp1
  let y_tp1 := outSys.C *ᵥ x_tp1 + e (t + 1)
  let y_next := Function.update hist.2.1 (t + 1) y_tp1
  let w_t := accNoiseAlg L N hL uData yData (uStepWindow L u_next t)
    (histVec y_next (t + 1) (L - 1)) y_tp1 (histVec hist.2.2.2.1 t (L - 1))
  let w_next := Function.update hist.2.2.2.1 t w_t
  let iso := controllerVecEquiv L m p
  let hproj := convexControllerImage_props hM
  let f_t : EuclideanSpace ℝ (Fin L × Fin m × Fin p) → ℝ := fun v ↦
    c t (odacControl (iso.symm v) w_next t)
      (piTrajAlg L N hL uData yData w_next (iso.symm v) t)
  let g_t := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin L × Fin m × Fin p))).symm
    (fderiv ℝ f_t (iso M_t))
  let stepSize := 2 * (L : ℝ) * D / (G * Real.sqrt T)
  let M_tp1 := iso.symm (GameTheory.hilbertProjection (iso '' Mset) hproj.1 hproj.2.1.isComplete
    hproj.2.2 (iso M_t - stepSize • g_t))
  (x_next, y_next, u_next, w_next, M_tp1)

/-- Definitional formula for `cleanTrajODACStep`. -/
theorem cleanTrajODACStep_def {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (c : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (yData : ℕ → Fin p → ℝ) (t : ℕ)
    (hist : (ℕ → Fin n → ℝ) × (ℕ → Fin p → ℝ) × (ℕ → Fin m → ℝ) × (ℕ → Fin p → ℝ) ×
      (Fin L → Matrix (Fin m) (Fin p) ℝ)) :
    cleanTrajODACStep outSys c w e T L N hL hM G uData yData t hist =
      let M_t := hist.2.2.2.2
      let u_t := odacControl M_t hist.2.2.2.1 t
      let u_next := Function.update hist.2.2.1 t u_t
      let x_tp1 := outSys.A *ᵥ hist.1 t + outSys.B *ᵥ u_t + w t
      let x_next := Function.update hist.1 (t + 1) x_tp1
      let y_tp1 := outSys.C *ᵥ x_tp1 + e (t + 1)
      let y_next := Function.update hist.2.1 (t + 1) y_tp1
      let w_t := accNoiseAlg L N hL uData yData (uStepWindow L u_next t)
        (histVec y_next (t + 1) (L - 1)) y_tp1 (histVec hist.2.2.2.1 t (L - 1))
      let w_next := Function.update hist.2.2.2.1 t w_t
      let iso := controllerVecEquiv L m p
      let hproj := convexControllerImage_props hM
      let f_t : EuclideanSpace ℝ (Fin L × Fin m × Fin p) → ℝ := fun v ↦
        c t (odacControl (iso.symm v) w_next t)
          (piTrajAlg L N hL uData yData w_next (iso.symm v) t)
      let g_t := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin L × Fin m × Fin p))).symm
        (fderiv ℝ f_t (iso M_t))
      let stepSize := 2 * (L : ℝ) * D / (G * Real.sqrt T)
      let M_tp1 := iso.symm (GameTheory.hilbertProjection (iso '' Mset) hproj.1
        hproj.2.1.isComplete hproj.2.2 (iso M_t - stepSize • g_t))
      (x_next, y_next, u_next, w_next, M_tp1) := rfl

/-- Prefix history `(x, y, u, obsAccW, M_t)` after `t` steps of Stage 2 of Algorithm 5. -/
noncomputable def cleanTrajODACHistory {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (c : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (yData : ℕ → Fin p → ℝ) :
    ℕ → (ℕ → Fin n → ℝ) × (ℕ → Fin p → ℝ) × (ℕ → Fin m → ℝ) × (ℕ → Fin p → ℝ) ×
      (Fin L → Matrix (Fin m) (Fin p) ℝ)
  | 0 => (0, Function.update 0 0 (e 0), 0, 0, 0)
  | t + 1 => cleanTrajODACStep outSys c w e T L N hL hM G uData yData t
      (cleanTrajODACHistory outSys c w e T L N hL hM G uData yData t)

@[simp]
lemma cleanTrajODACHistory_zero {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (c : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (yData : ℕ → Fin p → ℝ) :
    cleanTrajODACHistory outSys c w e T L N hL hM G uData yData 0 =
      (0, Function.update (0 : ℕ → Fin p → ℝ) 0 (e 0), 0, 0, 0) := rfl

@[simp]
lemma cleanTrajODACHistory_succ {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (c : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (yData : ℕ → Fin p → ℝ) (t : ℕ) :
    cleanTrajODACHistory outSys c w e T L N hL hM G uData yData (t + 1) =
      cleanTrajODACStep outSys c w e T L N hL hM G uData yData t
        (cleanTrajODACHistory outSys c w e T L N hL hM G uData yData t) := rfl

/-- Stage 2 adaptive ODAC policy driven by clean output trajectory data `(uData, yData)`. -/
noncomputable def cleanTrajODACPolicy {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (c : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (yData : ℕ → Fin p → ℝ) (t : ℕ) : Fin m → ℝ :=
  (cleanTrajODACHistory outSys c w e T L N hL hM G uData yData (t + 1)).2.2.1 t

/-- Definitional formula for `cleanTrajODACPolicy`. -/
theorem cleanTrajODACPolicy_def {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (c : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (yData : ℕ → Fin p → ℝ) (t : ℕ) :
    cleanTrajODACPolicy outSys c w e T L N hL hM G uData yData t =
      (cleanTrajODACHistory outSys c w e T L N hL hM G uData yData (t + 1)).2.2.1 t := rfl

/-- Algorithm 5 ($\mathcal{A}_y$): Explore-Then-Commit data-driven adaptive ODAC policy playing
$I_0$ length-$N$ exploration rollouts for $t < N I_0$ and deploying `cleanTrajODACPolicy` with
estimated clean output trajectory $(u^d, \hat{y}^d)$ for $t \ge N I_0$. -/
noncomputable def etcODACPolicy {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (c : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (T I₀ L N : ℕ) (hL : 0 < L) (hN : 0 < N)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uRollouts : Fin I₀ → ℕ → Fin m → ℝ) (yRollouts : Fin I₀ → ℕ → Fin p → ℝ)
    (uData : ℕ → Fin m → ℝ) (t : ℕ) : Fin m → ℝ :=
  if ht : t < N * I₀ then
    have hk : t / N < I₀ := (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [Nat.mul_comm] using ht)
    uRollouts ⟨t / N, hk⟩ (t % N)
  else
    let yHatData := estimatedCleanTrajectory N I₀ yRollouts uRollouts uData
    let cShift : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ := fun s ↦ c (N * I₀ + s)
    let wShift : ℕ → Fin n → ℝ := fun s ↦ w (N * I₀ + s)
    let eShift : ℕ → Fin p → ℝ := fun s ↦ e (N * I₀ + s)
    cleanTrajODACPolicy outSys cShift wShift eShift T L N hL hM G uData yHatData (t - N * I₀)

/-- Definitional formula for `etcODACPolicy`. -/
theorem etcODACPolicy_def {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    (c : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ) (w : ℕ → Fin n → ℝ) (e : ℕ → Fin p → ℝ)
    (T I₀ L N : ℕ) (hL : 0 < L) (hN : 0 < N)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin p) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uRollouts : Fin I₀ → ℕ → Fin m → ℝ) (yRollouts : Fin I₀ → ℕ → Fin p → ℝ)
    (uData : ℕ → Fin m → ℝ) (t : ℕ) :
    etcODACPolicy outSys c w e T I₀ L N hL hN hM G uRollouts yRollouts uData t =
      if ht : t < N * I₀ then
        have hk : t / N < I₀ := (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [Nat.mul_comm] using ht)
        uRollouts ⟨t / N, hk⟩ (t % N)
      else
        let yHatData := estimatedCleanTrajectory N I₀ yRollouts uRollouts uData
        let cShift : ℕ → (Fin m → ℝ) → (Fin p → ℝ) → ℝ := fun s ↦ c (N * I₀ + s)
        let wShift : ℕ → Fin n → ℝ := fun s ↦ w (N * I₀ + s)
        let eShift : ℕ → Fin p → ℝ := fun s ↦ e (N * I₀ + s)
        cleanTrajODACPolicy outSys cShift wShift eShift T L N hL hM G
          uData yHatData (t - N * I₀) := rfl

end OutputFeedbackDynamics

/-! ### 2. Corollary 1: Input-Output Behavioral Hankel Characterization -/

section OutputBehavioralLemma

/-- Corollary 1 (`\label{coro: Hankel_y}`): given a clean input-output trajectory
$(u^d, y^d)$ of $(A, B, C)$ with $u^d$ persistently exciting of order $L + 2n$, a length-$L$
pair $(\hat{u}, \hat{y})$ is a noise-free input-output trajectory of $(A, B, C)$ if and only if
it lies in the column space of $\begin{bmatrix} H_L(u^d) \\ H_L(y^d) \end{bmatrix}$. -/
theorem clean_output_trajectory_iff_blockHankel {n m p L N : ℕ}
    {outSys : OutputLTIMatrices n m p} {ρ : ℝ}
    (hab : IsControllableStable outSys.toLTIMatrices ρ)
    (hL : 0 < L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ} {yData : ℕ → Fin p → ℝ}
    (hclean : Matrix.IsCleanLTITrajectory outSys.A outSys.B N uData xData)
    (hyData : ∀ t < N, yData t = outSys.C *ᵥ xData t)
    (hpe : Matrix.IsSeqPersistentlyExciting (L + 2 * n) N uData)
    (uHat : Fin L → Fin m → ℝ) (yHat : Fin L → Fin p → ℝ) :
    (∃ xHat : Fin L → Fin n → ℝ,
      (∀ k : Fin (L - 1),
        xHat (k.succ.cast (Nat.sub_add_cancel hL)) =
          outSys.A *ᵥ xHat (k.castSucc.cast (Nat.sub_add_cancel hL)) +
            outSys.B *ᵥ uHat (k.castSucc.cast (Nat.sub_add_cancel hL))) ∧
      ∀ k : Fin L, yHat k = outSys.C *ᵥ xHat k) ↔
    ∃ α : Fin (N - L + 1) → ℝ,
      Matrix.seqBlockHankel L N uData *ᵥ α = Function.uncurry uHat ∧
      Matrix.seqBlockHankel L N yData *ᵥ α = Function.uncurry yHat := by
  have hpe1 : Matrix.IsSeqPersistentlyExciting (L + Fintype.card (Fin n)) N uData := by
    rw [Fintype.card_fin]
    exact isPersistentlyExciting_of_le hpe (by omega)
  have hN1 : L + Fintype.card (Fin n) ≤ N := by rw [Fintype.card_fin]; omega
  exact Matrix.isCleanLTIOutputTrajectory_iff_exists_blockHankel_mulVec
    hab.1 hclean hyData hL hN1 hpe1 uHat yHat

end OutputBehavioralLemma

/-! ### 3. Output-to-State LTI Reduction -/

section OutputToLatentLTI

/-- Exact reduction of output-feedback LTI dynamics to a $p$-dimensional latent-state LTI
system when $C A = \bar{A} C$ for a $(1, \rho)$-exponentially stable matrix
$\bar{A} \in \mathbb{R}^{p \times p}$ (such as when $C$ is left-invertible or $\ker(C)$ is
$A$-invariant). Under effective disturbance $w^{\mathrm{eff}}_t = C w_t + e_{t+1} - \bar{A} e_t$:
1. $y_{t+1} = \bar{A} y_t + (C B) u_t + w^{\mathrm{eff}}_t$ and
   $y_t = \mathrm{noisyTrajectory}(\langle \bar{A}, C B \rangle, e_0, u, w^{\mathrm{eff}}, t)$,
2. $\|w^{\mathrm{eff}}_t\|_2 \le (\|C\| + 1 + \rho)\varepsilon$,
3. $\mathrm{accDisturbance}(\bar{A}, w^{\mathrm{eff}}, t) + \bar{A}^{t+1} e_0 =
   C \mathbf{w}_t + e_{t+1}$, and for $w^{\mathrm{obs}}_0 = C w_0 + e_0$,
   $w^{\mathrm{obs}}_{t+1} = C w_{t+1} + e_{t+1} - \bar{A} e_t$,
   $\mathbf{w}_t^o = \mathrm{accDisturbance}(\bar{A}, w^{\mathrm{obs}}, t)$. -/
theorem output_reduces_to_latent_lti {n m p : ℕ} (outSys : OutputLTIMatrices n m p)
    {A_bar : Matrix (Fin p) (Fin p) ℝ} {w : ℕ → Fin n → ℝ} {e : ℕ → Fin p → ℝ} {ρ ε : ℝ}
    (hCA : outSys.C * outSys.A = A_bar * outSys.C)
    (hA_bar : ExpStable A_bar 1 ρ)
    (hw : IsBoundedDisturbance w ε) (he : IsBoundedDisturbance e ε)
    (u : ℕ → Fin m → ℝ) :
    let w_eff : ℕ → Fin p → ℝ := fun t ↦ outSys.C *ᵥ w t + e (t + 1) - A_bar *ᵥ e t
    let w_obs : ℕ → Fin p → ℝ := Nat.rec (outSys.C *ᵥ w 0 + e 0)
      (fun t _ ↦ outSys.C *ᵥ w (t + 1) + e (t + 1) - A_bar *ᵥ e t)
    (∀ t : ℕ,
      noisyOutputTrajectory outSys 0 u w e (t + 1) =
        A_bar *ᵥ noisyOutputTrajectory outSys 0 u w e t +
          (outSys.C * outSys.B) *ᵥ u t + w_eff t) ∧
    (∀ t : ℕ,
      noisyOutputTrajectory outSys 0 u w e t =
        noisyTrajectory ⟨A_bar, outSys.C * outSys.B⟩ (e 0) u w_eff t) ∧
    IsBoundedDisturbance w_eff ((‖outSys.C‖ + 1 + ρ) * ε) ∧
    (∀ t : ℕ,
      accDisturbance A_bar w_eff t + (A_bar ^ (t + 1)) *ᵥ e 0 =
        outSys.C *ᵥ accDisturbance outSys.A w t + e (t + 1)) ∧
    (∀ t : ℕ, obsAccDisturbance outSys w e t = accDisturbance A_bar w_obs t) := by
  dsimp only
  set w_eff : ℕ → Fin p → ℝ := fun t ↦ outSys.C *ᵥ w t + e (t + 1) - A_bar *ᵥ e t
  set w_obs : ℕ → Fin p → ℝ := Nat.rec (outSys.C *ᵥ w 0 + e 0)
    (fun t _ ↦ outSys.C *ᵥ w (t + 1) + e (t + 1) - A_bar *ᵥ e t)
  have hstep : ∀ t : ℕ,
      noisyOutputTrajectory outSys 0 u w e (t + 1) =
        A_bar *ᵥ noisyOutputTrajectory outSys 0 u w e t +
          (outSys.C * outSys.B) *ᵥ u t + w_eff t := by
    intro t
    have h1 : outSys.C *ᵥ (outSys.A *ᵥ noisyTrajectory outSys.toLTIMatrices 0 u w t) =
        A_bar *ᵥ (outSys.C *ᵥ noisyTrajectory outSys.toLTIMatrices 0 u w t) := by
      calc outSys.C *ᵥ (outSys.A *ᵥ noisyTrajectory outSys.toLTIMatrices 0 u w t)
          = (outSys.C * outSys.A) *ᵥ noisyTrajectory outSys.toLTIMatrices 0 u w t :=
              mulVec_mulVec _ outSys.C outSys.A
        _ = (A_bar * outSys.C) *ᵥ noisyTrajectory outSys.toLTIMatrices 0 u w t := by rw [hCA]
        _ = A_bar *ᵥ (outSys.C *ᵥ noisyTrajectory outSys.toLTIMatrices 0 u w t) :=
              (mulVec_mulVec _ A_bar outSys.C).symm
    have h2 : outSys.C *ᵥ (outSys.B *ᵥ u t) = (outSys.C * outSys.B) *ᵥ u t :=
      mulVec_mulVec (u t) outSys.C outSys.B
    rw [noisyOutputTrajectory_def, noisyTrajectory_succ, noisyOutputTrajectory_def,
      mulVec_add, mulVec_add, mulVec_add, h1, h2]
    dsimp only [w_eff]
    abel
  refine ⟨hstep, ?_, ?_, ?_, ?_⟩
  · intro t
    induction t with
    | zero => simp [noisyOutputTrajectory_zero, noisyTrajectory_zero]
    | succ t ih => rw [hstep t, ih, noisyTrajectory_succ]
  · refine ⟨mul_nonneg (by linarith [norm_nonneg outSys.C, hA_bar.rho_pos]) hw.1, fun t ↦ ?_⟩
    have hA_norm : ‖A_bar‖ ≤ ρ := by simpa using hA_bar.norm_pow_le_one 1
    calc euclideanVecNorm (w_eff t)
        ≤ euclideanVecNorm (outSys.C *ᵥ w t + e (t + 1)) +
            euclideanVecNorm (A_bar *ᵥ e t) := euclideanVecNorm_sub_le _ _
      _ ≤ (euclideanVecNorm (outSys.C *ᵥ w t) + euclideanVecNorm (e (t + 1))) +
            ‖A_bar‖ * euclideanVecNorm (e t) :=
          add_le_add (euclideanVecNorm_add_le _ _) (euclideanVecNorm_mulVec_le _ _)
      _ ≤ (‖outSys.C‖ * ε + ε) + ρ * ε :=
          add_le_add
            (add_le_add
              (le_trans (euclideanVecNorm_mulVec_le _ _)
                (mul_le_mul_of_nonneg_left (hw.2 t) (norm_nonneg _)))
              (he.2 (t + 1)))
            (mul_le_mul hA_norm (he.2 t) (euclideanVecNorm_nonneg _) (le_of_lt hA_bar.rho_pos))
      _ = (‖outSys.C‖ + 1 + ρ) * ε := by ring
  · intro t
    induction t with
    | zero =>
      simp only [accDisturbance_zero, zero_add, pow_one, w_eff]
      abel
    | succ t ih =>
      have hcomm : outSys.C *ᵥ (outSys.A *ᵥ accDisturbance outSys.A w t) =
          A_bar *ᵥ (outSys.C *ᵥ accDisturbance outSys.A w t) := by
        calc outSys.C *ᵥ (outSys.A *ᵥ accDisturbance outSys.A w t)
            = (outSys.C * outSys.A) *ᵥ accDisturbance outSys.A w t :=
                mulVec_mulVec _ outSys.C outSys.A
          _ = (A_bar * outSys.C) *ᵥ accDisturbance outSys.A w t := by rw [hCA]
          _ = A_bar *ᵥ (outSys.C *ᵥ accDisturbance outSys.A w t) :=
                (mulVec_mulVec _ A_bar outSys.C).symm
      rw [accDisturbance_succ, accDisturbance_succ, mulVec_add, hcomm]
      have hih : A_bar *ᵥ accDisturbance A_bar w_eff t + (A_bar ^ (t + 2)) *ᵥ e 0 =
          A_bar *ᵥ (outSys.C *ᵥ accDisturbance outSys.A w t) + A_bar *ᵥ e (t + 1) := by
        have h1 := congr_arg (fun v ↦ A_bar *ᵥ v) ih
        simp only [mulVec_add] at h1
        rw [mulVec_mulVec, ← pow_succ'] at h1
        exact h1
      calc A_bar *ᵥ accDisturbance A_bar w_eff t + w_eff (t + 1) + (A_bar ^ (t + 2)) *ᵥ e 0
          = (A_bar *ᵥ accDisturbance A_bar w_eff t + (A_bar ^ (t + 2)) *ᵥ e 0) +
              w_eff (t + 1) := by abel
        _ = (A_bar *ᵥ (outSys.C *ᵥ accDisturbance outSys.A w t) + A_bar *ᵥ e (t + 1)) +
              w_eff (t + 1) := by rw [hih]
        _ = A_bar *ᵥ (outSys.C *ᵥ accDisturbance outSys.A w t) + outSys.C *ᵥ w (t + 1) +
              e (t + 2) := by
            dsimp only [w_eff]
            abel
  · intro t
    induction t with
    | zero =>
      rw [obsAccDisturbance_eq_mulVec_add, accDisturbance_zero, accDisturbance_zero]
      rfl
    | succ t ih =>
      have hcomm : outSys.C *ᵥ (outSys.A *ᵥ accDisturbance outSys.A w t) =
          A_bar *ᵥ (outSys.C *ᵥ accDisturbance outSys.A w t) := by
        calc outSys.C *ᵥ (outSys.A *ᵥ accDisturbance outSys.A w t)
            = (outSys.C * outSys.A) *ᵥ accDisturbance outSys.A w t :=
                mulVec_mulVec _ outSys.C outSys.A
          _ = (A_bar * outSys.C) *ᵥ accDisturbance outSys.A w t := by rw [hCA]
          _ = A_bar *ᵥ (outSys.C *ᵥ accDisturbance outSys.A w t) :=
                (mulVec_mulVec _ A_bar outSys.C).symm
      rw [obsAccDisturbance_eq_mulVec_add, accDisturbance_succ, accDisturbance_succ, ← ih,
        obsAccDisturbance_eq_mulVec_add, mulVec_add, mulVec_add, hcomm]
      dsimp only [w_obs]
      abel

end OutputToLatentLTI

/-! ### 4. Joint Intended-Domain Non-Vacuity and Literal Counterexamples -/

section NonVacuityAndCounterexamples

private noncomputable def shift2StateMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 / 2; 0, 0]

private def shift2InputMat : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; 1]

private lemma shift2StateMat_sq : shift2StateMat ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shift2StateMat, sq, Matrix.mul_apply]

private lemma l2_opNorm_shift2StateMat_le : ‖shift2StateMat‖ ≤ 1 / 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hsq : ‖((toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
      LinearMap.toContinuousLinearMap) shift2StateMat x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
    have hnorm : ‖((toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
        LinearMap.toContinuousLinearMap) shift2StateMat x‖ ^ 2 =
        ∑ i : Fin 2, ‖(shift2StateMat *ᵥ x.ofLp) i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (shift2StateMat *ᵥ x.ofLp))
    rw [hnorm, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, shift2StateMat, mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
      sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma isControllableStable_shift2 :
    IsControllableStable ⟨shift2StateMat, shift2InputMat⟩ (1 / 2) := by
  refine ⟨?_, ⟨zero_lt_one, by norm_num, by norm_num, fun k hk ↦ ?_⟩⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    have hb0 : (shift2StateMat ^ 0 * shift2InputMat) *ᵥ ![1] = ![0, 1] := by
      ext i; fin_cases i <;> simp [shift2StateMat, shift2InputMat, mulVec, dotProduct]
    have hb1 : (shift2StateMat ^ 1 * shift2InputMat) *ᵥ ![2] = ![1, 0] := by
      ext i; fin_cases i <;> simp [shift2StateMat, shift2InputMat, mulVec, dotProduct]
    have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    rw [hv]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ (v 0) (hb1 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 1 ![2]))
      (Submodule.smul_mem _ (v 1) (hb0 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 0 ![1]))
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · simpa using l2_opNorm_shift2StateMat_le
    · have hk_eq : k = (k - 2) + 2 := by omega
      rw [hk_eq, pow_add, shift2StateMat_sq, mul_zero, norm_zero]
      positivity

private noncomputable def huberStageCost (_t : ℕ) (u : Fin 1 → ℝ) (_x : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (1 + (u 0) ^ 2) - 1)

private lemma isAdversarialConvexCost_huber : IsAdversarialConvexCost huberStageCost 1 := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)
  let coord0 : E →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.ofLp (Sum.inl 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let coord0CLM : E →L[ℝ] ℝ := coord0.toContinuousLinearMap
  have hcoord0_le : ‖coord0CLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [one_mul]
    calc ‖coord0CLM p‖ = |p.ofLp (Sum.inl 0)| := Real.norm_eq_abs _
      _ ≤ ‖p‖ := PiLp.norm_apply_le p (Sum.inl 0)
  let psi : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s ^ 2) - 1
  have hpsi_conv : ConvexOn ℝ Set.univ psi := by
    refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
    have hpos1 : 0 < Real.sqrt (1 + s₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hpos2 : 0 < Real.sqrt (1 + s₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hpos12 : 0 < Real.sqrt (1 + (a * s₁ + b * s₂) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq_le : (Real.sqrt (1 + (a * s₁ + b * s₂) ^ 2)) ^ 2 ≤
        (a * Real.sqrt (1 + s₁ ^ 2) + b * Real.sqrt (1 + s₂ ^ 2)) ^ 2 := by
      have hs1 : (Real.sqrt (1 + s₁ ^ 2)) ^ 2 = 1 + s₁ ^ 2 := Real.sq_sqrt (by positivity)
      have hs2 : (Real.sqrt (1 + s₂ ^ 2)) ^ 2 = 1 + s₂ ^ 2 := Real.sq_sqrt (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      conv_rhs => rw [add_sq, mul_pow, mul_pow, hs1, hs2]
      have hcs : (a * b) * (2 * (1 + s₁ * s₂)) ≤
          (a * b) * (2 * (Real.sqrt (1 + s₁ ^ 2) * Real.sqrt (1 + s₂ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          (mul_nonneg ha hb)
        have h1 : (1 + s₁ * s₂) ^ 2 ≤
            (Real.sqrt (1 + s₁ ^ 2) * Real.sqrt (1 + s₂ ^ 2)) ^ 2 := by
          rw [mul_pow, hs1, hs2]
          nlinarith [sq_nonneg (s₁ - s₂)]
        exact le_of_sq_le_sq h1 (by positivity)
      have hab_sq : a ^ 2 + b ^ 2 + 2 * (a * b) = 1 := by
        calc a ^ 2 + b ^ 2 + 2 * (a * b) = (a + b) ^ 2 := by ring
          _ = 1 := by rw [hab, one_pow]
      nlinarith [sq_nonneg a, sq_nonneg b]
    have hle : Real.sqrt (1 + (a * s₁ + b * s₂) ^ 2) ≤
        a * Real.sqrt (1 + s₁ ^ 2) + b * Real.sqrt (1 + s₂ ^ 2) :=
      le_of_sq_le_sq hsq_le (by positivity)
    dsimp only [psi, smul_eq_mul]
    linarith
  have hpsi_deriv : ∀ s : ℝ, HasDerivAt psi (s / Real.sqrt (1 + s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_id s).pow 2).const_add (1 : ℝ)
    have h2 : HasDerivAt psi ((2 * s) / (2 * Real.sqrt (1 + s ^ 2))) s :=
      (h1.sqrt (by positivity)).sub_const (1 : ℝ)
    convert h2 using 1
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1 + s ^ 2)]
  have hpsi_diff : Differentiable ℝ psi := fun s ↦ (hpsi_deriv s).differentiableAt
  refine ⟨zero_lt_one, fun t u x ↦ ?_, fun t ↦ ⟨?_, ?_, ?_⟩⟩
  · have hge1 : Real.sqrt 1 ≤ Real.sqrt (1 + (u 0) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg (u 0)])
    rw [Real.sqrt_one] at hge1
    dsimp only [huberStageCost]
    linarith
  · have hEq : (fun z : E ↦
        huberStageCost t (fun j ↦ z.ofLp (Sum.inl j)) (fun i ↦ z.ofLp (Sum.inr i))) =
        (1 / 2 : ℝ) • (psi ∘ coord0) := rfl
    rw [hEq]
    exact (hpsi_conv.comp_linearMap coord0).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · exact (hpsi_diff.comp coord0CLM.differentiable).const_mul (1 / 2 : ℝ)
  · intro p
    have hd : HasFDerivAt (fun q : E ↦ (1 / 2 : ℝ) * psi (coord0CLM q))
        ((1 / 2 : ℝ) • ((coord0CLM p / Real.sqrt (1 + (coord0CLM p) ^ 2)) • coord0CLM)) p :=
      ((hpsi_deriv (coord0CLM p)).comp_hasFDerivAt p coord0CLM.hasFDerivAt).const_mul (1 / 2 : ℝ)
    change ‖fderiv ℝ (fun q : E ↦ (1 / 2 : ℝ) * psi (coord0CLM q)) p‖ ≤ 1
    rw [hd.fderiv, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hs_le : |coord0CLM p| / Real.sqrt (1 + (coord0CLM p) ^ 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    calc (1 / 2 : ℝ) * ((|coord0CLM p| / Real.sqrt (1 + (coord0CLM p) ^ 2)) * ‖coord0CLM‖)
        ≤ (1 / 2 : ℝ) * (1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hs_le hcoord0_le (norm_nonneg _) zero_le_one) (by norm_num)
      _ ≤ 1 := by norm_num

private noncomputable def impulseStageDisturbance (t : ℕ) : Fin 2 → ℝ :=
  if t = 0 then ![1 / 4, 0] else 0

private def impulsePEControl (t : ℕ) (_ : Fin 1) : ℝ :=
  if t = 8 then 1 else 0

private def ballControllerSet5 : Set (Fin 5 → Matrix (Fin 1) (Fin 2) ℝ) :=
  { M | ∀ i : Fin 5, ‖M i‖ ≤ 1 }

/-- Joint intended-domain non-vacuity witness: the controllable $(1, 1/2)$-exponentially stable
two-state shift system $A = \begin{bmatrix} 0 & 1/2 \\ 0 & 0 \end{bmatrix}$,
$B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$ with smooth convex globally Lipschitz pseudo-Huber
cost, bounded disturbance, horizon regime $(L, N, T) = (5, 20, 90)$, persistently exciting clean
trajectory of order $L + 2n = 9$, and closed convex operator-norm-bounded controller set
$\mathbb{M}$ simultaneously satisfies all standing assumptions of the paper. -/
theorem exists_intended_domain_lti_witness :
    ∃ (lti : LTIMatrices 2 1) (ρ ε G D : ℝ) (L N T : ℕ)
      (w : ℕ → Fin 2 → ℝ) (c : ℕ → (Fin 1 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (uData : ℕ → Fin 1 → ℝ) (xData : ℕ → Fin 2 → ℝ)
      (Mset : Set (Fin L → Matrix (Fin 1) (Fin 2) ℝ)),
      IsControllableStable lti ρ ∧
      IsBoundedDisturbance w ε ∧
      IsAdversarialConvexCost c G ∧
      IsConvexControllerSet L Mset D ∧
      IsHorizonRegime 1 2 L N T ∧
      Matrix.IsCleanLTITrajectory lti.A lti.B N uData xData ∧
      Matrix.IsSeqPersistentlyExciting (L + 2 * 2) N uData := by
  refine ⟨⟨shift2StateMat, shift2InputMat⟩, 1 / 2, 1 / 4, 1, 1, 5, 20, 90,
    impulseStageDisturbance, huberStageCost, impulsePEControl,
    controlTrajectory shift2StateMat shift2InputMat 0 impulsePEControl,
    ballControllerSet5, ?_, ?_, isAdversarialConvexCost_huber, ?_, ?_,
    Matrix.isCleanLTITrajectory_controlTrajectory _ _ 20 0 impulsePEControl, ?_⟩
  · exact isControllableStable_shift2
  · refine ⟨by norm_num, fun t ↦ ?_⟩
    by_cases ht : t = 0
    · subst ht
      have hsq : euclideanVecNorm (impulseStageDisturbance 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, impulseStageDisturbance]
      exact (sq_le_sq₀ (euclideanVecNorm_nonneg _) (by norm_num)).mp hsq
    · simp [impulseStageDisturbance, ht]
  · refine ⟨⟨0, fun i ↦ by simp⟩, ?_, ?_, zero_lt_one, fun M hM i ↦ hM i⟩
    · have heq : ballControllerSet5 = ⋂ i : Fin 5, { M | ‖M i‖ ≤ 1 } := by
        ext M; simp [ballControllerSet5]
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le (continuous_norm.comp (continuous_apply i))
        continuous_const
    · intro M₁ hM₁ M₂ hM₂ a b ha hb hab i
      calc ‖(a • M₁ + b • M₂) i‖ = ‖a • M₁ i + b • M₂ i‖ := rfl
        _ ≤ ‖a • M₁ i‖ + ‖b • M₂ i‖ := norm_add_le _ _
        _ = a * ‖M₁ i‖ + b * ‖M₂ i‖ := by
            simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hM₁ i) ha)
            (mul_le_mul_of_nonneg_left (hM₂ i) hb)
        _ = 1 := by linarith
  · refine ⟨by decide, ?_, by decide, ?_⟩
    · rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        norm_num at hsum
        linarith
      have hpow : (90 : ℝ) ≤ (Real.exp 1) ^ 5 := by
        calc (90 : ℝ) ≤ (5 / 2 : ℝ) ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
      rw [← Real.exp_nat_mul] at hpow
      simpa using hpow
    · have hpow3 : ((20 : ℝ)) ^ 3 < ((90 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by
        have h90 : ((90 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (90 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((90 : ℝ) ^ ((2 : ℝ) / 3)) 3,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (90 : ℝ) 2]
          norm_num
        rw [h90]
        norm_num
      by_contra hle
      push Not at hle
      have hcube : ((90 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ ((20 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 3
      linarith
  · intro y
    refine ⟨fun j ↦ y (⟨8 - j.1, by omega⟩, 0), ?_⟩
    ext ⟨k, i⟩
    fin_cases i
    simp only [mulVec, dotProduct, seqBlockHankel_apply, impulsePEControl, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_eq_single ⟨8 - k.1, by omega⟩]
    · simp [show (8 - k.1) + k.1 = 8 by omega, show 8 - (8 - k.1) = k.1 by omega]
    · intro j _ hj
      have hjLt := j.isLt
      have hkLt := k.isLt
      dsimp at hjLt hkLt
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj
    · intro h
      exact (h (Finset.mem_univ _)).elim

/-- Literal-statement counterexample for Lemma 1 (`\label{lemma: previous work}`): on a controllable
$(1, 1/2)$-stable system with persistently exciting clean data $(u^d, x^d)$, the single-row
Hankel equation `\eqref{eq: lemma1 eq1}` alone holds for $x_2 \ne A x_1 + B u_1 + w_1$,
confirming that the multi-row condition `\eqref{eq: lemma1 eq2}` is necessary for trajectory
equivalence. -/
theorem exists_lemma_previous_work_converse_counterexample :
    ∃ (lti : LTIMatrices 2 1) (ρ ε : ℝ) (L N : ℕ) (hL : 0 < L)
      (w : ℕ → Fin 2 → ℝ) (uData : ℕ → Fin 1 → ℝ) (xData : ℕ → Fin 2 → ℝ)
      (u : ℕ → Fin 1 → ℝ) (x : ℕ → Fin 2 → ℝ) (α : Fin (N - L + 1) → ℝ),
      IsControllableStable lti ρ ∧
      IsBoundedDisturbance w ε ∧
      L + 2 * 2 ≤ N ∧
      Matrix.IsCleanLTITrajectory lti.A lti.B N uData xData ∧
      Matrix.IsSeqPersistentlyExciting (L + 2 * 2) N uData ∧
      x 0 = 0 ∧
      hankelStackedUI L N hL uData xData *ᵥ α =
        stackedPredictorInput (fun i : Fin L ↦ u (i.1 + 1)) (x 1) (accDisturbance lti.A w 0) ∧
      x 2 ≠ lti.A *ᵥ x 1 + lti.B *ᵥ u 1 + w 1 := by
  let lti : LTIMatrices 2 1 := ⟨shift2StateMat, shift2InputMat⟩
  let xData := controlTrajectory shift2StateMat shift2InputMat 0 impulsePEControl
  have hpe : Matrix.IsSeqPersistentlyExciting (4 + 2 * 2) 17 impulsePEControl := by
    intro y
    refine ⟨fun j ↦ if h : 1 ≤ j.1 ∧ j.1 ≤ 8 then y (⟨8 - j.1, by omega⟩, 0) else 0, ?_⟩
    ext ⟨k, i⟩
    fin_cases i
    have hkLt := k.isLt
    dsimp at hkLt
    simp only [mulVec, dotProduct, seqBlockHankel_apply, impulsePEControl, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_eq_single ⟨8 - k.1, by omega⟩]
    · have hcond : 1 ≤ 8 - k.1 ∧ 8 - k.1 ≤ 8 := by omega
      simp [hcond, show (8 - k.1) + k.1 = 8 by omega, show 8 - (8 - k.1) = k.1 by omega]
    · intro j _ hj
      have hjLt := j.isLt
      dsimp at hjLt
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hclean : Matrix.IsCleanLTITrajectory lti.A lti.B 17 impulsePEControl xData :=
    Matrix.isCleanLTITrajectory_controlTrajectory _ _ 17 0 impulsePEControl
  obtain ⟨α, hstack, _⟩ := exists_blockHankel_sol_of_trajectory
    (w := (0 : ℕ → Fin 2 → ℝ))
    isControllableStable_shift2 (by decide : 0 < 4) (by decide)
    hclean hpe (u := 0) (x := (0 : ℕ → Fin 2 → ℝ)) (fun _ ↦ by simp)
  let xBad : ℕ → Fin 2 → ℝ := fun t ↦ if t = 2 then ![1, 0] else 0
  refine ⟨lti, 1 / 2, 0, 4, 17, by decide, 0, impulsePEControl, xData, 0, xBad, α,
    isControllableStable_shift2, ⟨le_rfl, fun _ ↦ by simp⟩, by decide, hclean, hpe, rfl, ?_, ?_⟩
  · dsimp only [xBad]
    exact hstack
  · intro hbad
    have h0 := congr_fun hbad 0
    simp [xBad] at h0

private lemma dotProduct_transpose_mul_col_eq_zero {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) (B : Matrix r r ℝ) (idx : r) (k : c → ℝ) (hk : M *ᵥ k = 0) :
    dotProduct (fun j ↦ (Mᵀ * B) j idx) k = 0 := by
  have h1 : dotProduct (fun j ↦ (Mᵀ * B) j idx) k =
      dotProduct (M *ᵥ k) (fun a ↦ B a idx) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, hk, zero_dotProduct]

private def peSign8 : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => -1
  | 4 => 1
  | 5 => -1
  | 6 => -1
  | 7 => 1
  | _ => 0

private noncomputable def peSphereControl8 (t : ℕ) : Fin 1 → ℝ :=
  ![(1 / Real.sqrt 8) * peSign8 t]

private lemma peSphereControl8_pe4 :
    Matrix.IsSeqPersistentlyExciting 4 8 peSphereControl8 := by
  intro y
  let y0 := y (⟨0, by decide⟩, 0)
  let y1 := y (⟨1, by decide⟩, 0)
  let y2 := y (⟨2, by decide⟩, 0)
  let y3 := y (⟨3, by decide⟩, 0)
  let c : Fin 5 → ℝ := fun j ↦
    match j.1 with
    | 0 => Real.sqrt 8 * ((y1 + y2) / 2)
    | 1 => Real.sqrt 8 * ((y0 - y2) / 2)
    | 2 => Real.sqrt 8 * ((y0 - y1 - y2 - y3) / 2)
    | 3 => Real.sqrt 8 * (-(y2 + y3) / 2)
    | _ => 0
  refine ⟨c, ?_⟩
  ext ⟨k, i⟩
  fin_cases i
  have h8ne : Real.sqrt 8 ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne'
  fin_cases k <;>
    (simp only [mulVec, dotProduct, seqBlockHankel_apply, peSphereControl8, peSign8, c]
     rw [Fin.sum_univ_five]
     simp
     field_simp [h8ne]
     dsimp [y0, y1, y2, y3]
     ring)

/-- Literal-statement counterexample for Lemma 5 (`\label{lemma: H-hatH}`): on a controllable
$(1, 1/2)$-stable system satisfying ALL standing assumptions ($2n \le L$, $(m+n+1)L \le N$,
$x_0^d = 0$, $\|u_t^d\|_2 = 1/\sqrt{N}$ for all $t < N$, $u^d$ persistently exciting of order
$L + 2n$, and $\delta_d = \|\hat{x}^d - x^d\|_2 = 1/2 \le 1/2$), $\|\hat{H} - H\|$ exceeds
$((3h - N + 1)(8h^3 - 4h^2 + 1) - h)\delta_d$ because $C_H$ omits $\sigma_{\min}(H_{ux})^{-1}$
factors. -/
theorem exists_lemma_hhatH_bound_counterexample :
    ∃ (lti : LTIMatrices 1 1) (ρ : ℝ) (L N : ℕ) (hL : 0 < L)
      (uData xData xHatData : ℕ → Fin 1 → ℝ) (δ_d : ℝ),
      IsControllableStable lti ρ ∧
      2 * 1 ≤ L ∧
      (1 + 1 + 1) * L ≤ N ∧
      xData 0 = 0 ∧
      (∀ t < N, euclideanVecNorm (uData t) = 1 / Real.sqrt N) ∧
      Matrix.IsCleanLTITrajectory lti.A lti.B N uData xData ∧
      Matrix.IsSeqPersistentlyExciting (L + 2 * 1) N uData ∧
      Function.Surjective (hankelStackedUI L N hL uData xData).mulVec ∧
      δ_d = euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ∧
      0 < δ_d ∧ δ_d ≤ 1 / 2 ∧
      let h : ℝ := (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ)
      let cH : ℝ := (3 * h - (N : ℝ) + 1) * (8 * h ^ 3 - 4 * h ^ 2 + 1) - h
      cH * δ_d < ‖hankelPredictor L N hL uData xHatData - hankelPredictor L N hL uData xData‖ := by
  let η : ℝ := 1 / 100000000
  let A1 : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 2]
  let B1 : Matrix (Fin 1) (Fin 1) ℝ := !![η]
  let lti : LTIMatrices 1 1 := ⟨A1, B1⟩
  have hA1_norm : ‖A1‖ = 1 / 2 := by
    have hdiag : A1 = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [A1]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    simp only [pi_norm_const, Real.norm_eq_abs]
    norm_num
  have hB1_norm : ‖B1‖ = η := by
    have hdiag : B1 = Matrix.diagonal (fun _ : Fin 1 ↦ η) := by
      ext i j; fin_cases i; fin_cases j; simp [B1]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    simp only [pi_norm_const, Real.norm_eq_abs, η]
    norm_num
  have hab : IsControllableStable lti (1 / 2) := by
    refine ⟨?_, ⟨zero_lt_one, by norm_num, by norm_num, fun k hk ↦ ?_⟩⟩
    · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro v
      have hb0 : (A1 ^ 0 * B1) *ᵥ ![100000000] = ![1] := by
        ext i; fin_cases i; simp [A1, B1, η, mulVec, dotProduct]
      have hv : v = v 0 • ![1] := by ext i; fin_cases i; simp
      rw [hv]
      exact Submodule.smul_mem _ (v 0) (hb0 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 0 _)
    · calc ‖A1 ^ k‖ ≤ ‖A1‖ ^ k := norm_pow_le' _ hk
        _ = 1 * (1 / 2 : ℝ) ^ k := by rw [hA1_norm, one_mul]
  let xData := controlTrajectory A1 B1 0 peSphereControl8
  have hclean : Matrix.IsCleanLTITrajectory lti.A lti.B 8 peSphereControl8 xData :=
    Matrix.isCleanLTITrajectory_controlTrajectory A1 B1 8 0 peSphereControl8
  let Hux := hankelStackedUI 2 8 (by decide) peSphereControl8 xData
  have hP : IsUnit (Hux * Huxᵀ) :=
    isUnit_hankelStackedUI_mul_transpose hab (by decide : 0 < 2) (by decide) hclean
      peSphereControl8_pe4
  let R := Huxᵀ * (Hux * Huxᵀ)⁻¹
  have hHuxR : Hux * R = 1 := by
    dsimp only [R]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)]
  let r₃ : Fin 7 → ℝ := fun j ↦ R j (Sum.inr 0)
  have hr₃_dot : ∑ j : Fin 7, xData j.1 0 * r₃ j = 1 := by
    have h1 := congr_fun (congr_fun hHuxR (Sum.inr 0)) (Sum.inr 0)
    simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte, Hux, hankelStackedUI_apply_inr] at h1
    exact h1
  have hr₃_row1 : ∑ j : Fin 7, peSphereControl8 j.1 0 * r₃ j = 0 := by
    have h1 := congr_fun (congr_fun hHuxR (Sum.inl (⟨0, by decide⟩, 0))) (Sum.inr 0)
    simp only [Matrix.mul_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
      Hux, hankelStackedUI_apply_inl] at h1
    exact h1
  have hr₃_row2 : ∑ j : Fin 7, peSphereControl8 (j.1 + 1) 0 * r₃ j = 0 := by
    have h1 := congr_fun (congr_fun hHuxR (Sum.inl (⟨1, by decide⟩, 0))) (Sum.inr 0)
    simp only [Matrix.mul_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
      Hux, hankelStackedUI_apply_inl] at h1
    exact h1
  have hxVals :
      xData 0 0 = 0 ∧ xData 1 0 = η * (1 / Real.sqrt 8) ∧
      xData 2 0 = (3 / 2) * η * (1 / Real.sqrt 8) ∧
      xData 3 0 = (7 / 4) * η * (1 / Real.sqrt 8) ∧
      xData 4 0 = (-1 / 8) * η * (1 / Real.sqrt 8) ∧
      xData 5 0 = (15 / 16) * η * (1 / Real.sqrt 8) ∧
      xData 6 0 = (-17 / 32) * η * (1 / Real.sqrt 8) := by
    have h0 : xData 0 0 = 0 := by simp [xData, controlTrajectory_zero]
    have h1 : xData 1 0 = η * (1 / Real.sqrt 8) := by
      simp [xData, controlTrajectory_succ, A1, B1, peSphereControl8, peSign8]; ring
    have h2 : xData 2 0 = (3 / 2) * η * (1 / Real.sqrt 8) := by
      simp [xData, controlTrajectory_succ, A1, B1, peSphereControl8, peSign8, Matrix.vecHead]; ring
    have h3 : xData 3 0 = (7 / 4) * η * (1 / Real.sqrt 8) := by
      simp [xData, controlTrajectory_succ, A1, B1, peSphereControl8, peSign8, Matrix.vecHead]; ring
    have h4 : xData 4 0 = (-1 / 8) * η * (1 / Real.sqrt 8) := by
      simp [xData, controlTrajectory_succ, A1, B1, peSphereControl8, peSign8, Matrix.vecHead]; ring
    have h5 : xData 5 0 = (15 / 16) * η * (1 / Real.sqrt 8) := by
      simp [xData, controlTrajectory_succ, A1, B1, peSphereControl8, peSign8, Matrix.vecHead]; ring
    have h6 : xData 6 0 = (-17 / 32) * η * (1 / Real.sqrt 8) := by
      simp [xData, controlTrajectory_succ, A1, B1, peSphereControl8, peSign8, Matrix.vecHead]; ring
    exact ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have h0v : xData (0 : Fin 7).1 0 = 0 := hxVals.1
  have h1v : xData (1 : Fin 7).1 0 = η * (1 / Real.sqrt 8) := hxVals.2.1
  have h2v : xData (2 : Fin 7).1 0 = (3 / 2) * η * (1 / Real.sqrt 8) := hxVals.2.2.1
  have h3v : xData (3 : Fin 7).1 0 = (7 / 4) * η * (1 / Real.sqrt 8) := hxVals.2.2.2.1
  have h4v : xData (4 : Fin 7).1 0 = (-1 / 8) * η * (1 / Real.sqrt 8) := hxVals.2.2.2.2.1
  have h5v : xData (5 : Fin 7).1 0 = (15 / 16) * η * (1 / Real.sqrt 8) := hxVals.2.2.2.2.2.1
  have h6v : xData (6 : Fin 7).1 0 = (-17 / 32) * η * (1 / Real.sqrt 8) := hxVals.2.2.2.2.2.2
  have hsqrt8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt8_ge : (1 : ℝ) ≤ Real.sqrt 8 := by
    have h1 : Real.sqrt 1 ≤ Real.sqrt 8 := Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_one] at h1
  have hr₃_6_abs : (120000 : ℝ) ≤ |r₃ 6| := by
    have hlin1 : r₃ 0 + r₃ 1 + r₃ 2 - r₃ 3 + r₃ 4 - r₃ 5 - r₃ 6 = 0 := by
      rw [Fin.sum_univ_seven] at hr₃_row1
      have hrow1' :
          (1 / Real.sqrt 8) * r₃ 0 + (1 / Real.sqrt 8) * r₃ 1 + (1 / Real.sqrt 8) * r₃ 2 +
          (-(1 / Real.sqrt 8)) * r₃ 3 + (1 / Real.sqrt 8) * r₃ 4 + (-(1 / Real.sqrt 8)) * r₃ 5 +
          (-(1 / Real.sqrt 8)) * r₃ 6 = 0 := by
        simpa [peSphereControl8, peSign8] using hr₃_row1
      have hmul := congr_arg (Real.sqrt 8 * ·) hrow1'
      field_simp [hsqrt8_pos.ne'] at hmul
      linarith only [hmul]
    have hlin2 : r₃ 0 + r₃ 1 - r₃ 2 + r₃ 3 - r₃ 4 - r₃ 5 + r₃ 6 = 0 := by
      rw [Fin.sum_univ_seven] at hr₃_row2
      have hrow2' :
          (1 / Real.sqrt 8) * r₃ 0 + (1 / Real.sqrt 8) * r₃ 1 + (-(1 / Real.sqrt 8)) * r₃ 2 +
          (1 / Real.sqrt 8) * r₃ 3 + (-(1 / Real.sqrt 8)) * r₃ 4 + (-(1 / Real.sqrt 8)) * r₃ 5 +
          (1 / Real.sqrt 8) * r₃ 6 = 0 := by
        simpa [peSphereControl8, peSign8] using hr₃_row2
      have hmul := congr_arg (Real.sqrt 8 * ·) hrow2'
      field_simp [hsqrt8_pos.ne'] at hmul
      linarith only [hmul]
    have hker1 : 21 * r₃ 1 + 62 * r₃ 4 + 21 * r₃ 5 + 62 * r₃ 6 = 0 := by
      let k₁ : Fin 7 → ℝ := ![0, 21, 0, 0, 62, 21, 62]
      have hk1_null : Hux *ᵥ k₁ = 0 := by
        ext idx
        rcases idx with ⟨r, i⟩ | i
        · fin_cases r <;> fin_cases i <;>
            (simp only [Hux, hankelStackedUI_apply_inl, mulVec, dotProduct, peSphereControl8,
              peSign8, k₁]; rw [Fin.sum_univ_seven]; simp)
        · fin_cases i
          simp only [Hux, hankelStackedUI_apply_inr, mulVec, dotProduct, k₁, Fin.zero_eta]
          rw [Fin.sum_univ_seven, h0v, h1v, h2v, h3v, h4v, h5v, h6v]
          simp; ring
      have horth : dotProduct r₃ k₁ = 0 :=
        dotProduct_transpose_mul_col_eq_zero Hux (Hux * Huxᵀ)⁻¹ (Sum.inr 0) k₁ hk1_null
      simp only [dotProduct, Fin.sum_univ_seven, k₁, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at horth
      linarith
    have hker2 : -52 * r₃ 1 + 31 * r₃ 2 + 31 * r₃ 3 - 52 * r₃ 5 = 0 := by
      let k₂ : Fin 7 → ℝ := ![0, -52, 31, 31, 0, -52, 0]
      have hk2_null : Hux *ᵥ k₂ = 0 := by
        ext idx
        rcases idx with ⟨r, i⟩ | i
        · fin_cases r <;> fin_cases i <;>
            (simp only [Hux, hankelStackedUI_apply_inl, mulVec, dotProduct, peSphereControl8,
              peSign8, k₂]; rw [Fin.sum_univ_seven]; simp)
        · fin_cases i
          simp only [Hux, hankelStackedUI_apply_inr, mulVec, dotProduct, k₂, Fin.zero_eta]
          rw [Fin.sum_univ_seven, h0v, h1v, h2v, h3v, h4v, h5v, h6v]
          simp; ring
      have horth : dotProduct r₃ k₂ = 0 :=
        dotProduct_transpose_mul_col_eq_zero Hux (Hux * Huxᵀ)⁻¹ (Sum.inr 0) k₂ hk2_null
      simp only [dotProduct, Fin.sum_univ_seven, k₂, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at horth
      linarith
    have hker3 : -26 * r₃ 1 + 31 * r₃ 3 + 31 * r₃ 4 - 26 * r₃ 5 = 0 := by
      let k₃ : Fin 7 → ℝ := ![0, -26, 0, 31, 31, -26, 0]
      have hk3_null : Hux *ᵥ k₃ = 0 := by
        ext idx
        rcases idx with ⟨r, i⟩ | i
        · fin_cases r <;> fin_cases i <;>
            (simp only [Hux, hankelStackedUI_apply_inl, mulVec, dotProduct, peSphereControl8,
              peSign8, k₃]; rw [Fin.sum_univ_seven]; simp)
        · fin_cases i
          simp only [Hux, hankelStackedUI_apply_inr, mulVec, dotProduct, k₃, Fin.zero_eta]
          rw [Fin.sum_univ_seven, h0v, h1v, h2v, h3v, h4v, h5v, h6v]
          simp; ring
      have horth : dotProduct r₃ k₃ = 0 :=
        dotProduct_transpose_mul_col_eq_zero Hux (Hux * Huxᵀ)⁻¹ (Sum.inr 0) k₃ hk3_null
      simp only [dotProduct, Fin.sum_univ_seven, k₃, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at horth
      linarith
    have hker4 : r₃ 0 - 3 * r₃ 1 + r₃ 2 + 2 * r₃ 3 + r₃ 4 - 2 * r₃ 5 = 0 := by
      let k₄ : Fin 7 → ℝ := ![1, -3, 1, 2, 1, -2, 0]
      have hk4_null : Hux *ᵥ k₄ = 0 := by
        ext idx
        rcases idx with ⟨r, i⟩ | i
        · fin_cases r <;> fin_cases i <;>
            (simp only [Hux, hankelStackedUI_apply_inl, mulVec, dotProduct, peSphereControl8,
              peSign8, k₄]; rw [Fin.sum_univ_seven]; simp; ring)
        · fin_cases i
          simp only [Hux, hankelStackedUI_apply_inr, mulVec, dotProduct, k₄, Fin.zero_eta]
          rw [Fin.sum_univ_seven, h0v, h1v, h2v, h3v, h4v, h5v, h6v]
          simp; ring
      have horth : dotProduct r₃ k₄ = 0 :=
        dotProduct_transpose_mul_col_eq_zero Hux (Hux * Huxᵀ)⁻¹ (Sum.inr 0) k₄ hk4_null
      simp only [dotProduct, Fin.sum_univ_seven, k₄, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at horth
      linarith
    rw [Fin.sum_univ_seven, h0v, h1v, h2v, h3v, h4v, h5v, h6v] at hr₃_dot
    have hmulDot := congr_arg (Real.sqrt 8 * ·) hr₃_dot
    dsimp only [η] at hmulDot
    field_simp [hsqrt8_pos.ne'] at hmulDot
    have habs6 : 120000 ≤ r₃ 6 ∨ r₃ 6 ≤ -120000 := by
      by_contra hnot
      push Not at hnot
      linarith only [hlin1, hlin2, hker1, hker2, hker3, hker4, hmulDot, hsqrt8_ge, hnot.1, hnot.2]
    rcases habs6 with hpos | hneg
    · exact hpos.trans (le_abs_self _)
    · exact (by linarith : (120000 : ℝ) ≤ -r₃ 6).trans (neg_le_abs _)
  let xHatData : ℕ → Fin 1 → ℝ := fun t ↦ if t = 7 then xData 7 + ![1 / 2] else xData t
  have hHux_same : hankelStackedUI 2 8 (by decide) peSphereControl8 xHatData = Hux := by
    ext idx j
    rcases idx with p | i
    · rfl
    · simp [Hux, xHatData, j.2.ne]
  refine ⟨lti, 1 / 2, 2, 8, by decide, peSphereControl8, xData, xHatData, 1 / 2,
    hab, by decide, by decide, rfl, ?_, hclean, peSphereControl8_pe4, ?_, ?_,
    by norm_num, le_rfl, ?_⟩
  · intro t ht
    have hsq : euclideanVecNorm (peSphereControl8 t) ^ 2 = (1 / Real.sqrt 8) ^ 2 := by
      rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, peSphereControl8, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
      interval_cases t <;> simp [peSign8]
    exact (sq_eq_sq₀ (euclideanVecNorm_nonneg _) (by positivity)).mp hsq
  · intro y
    refine ⟨R *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec, hHuxR, Matrix.one_mulVec]
  · have hsq :
        euclideanVecNorm (stackTraj 8 xHatData - stackTraj 8 xData) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply, stackTraj_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, Fin.sum_univ_one]
      rw [Fin.sum_univ_eight]
      simp [xHatData, Matrix.vecHead]
    exact ((sq_eq_sq₀ (by norm_num) (euclideanVecNorm_nonneg _)).mp hsq.symm)
  · dsimp only
    rw [hB1_norm]
    have hh_lt : (8 : ℝ) + 8 * η / (1 - 1 / 2) < 9 := by dsimp [η]; norm_num
    have hh_gt : (8 : ℝ) < (8 : ℝ) + 8 * η / (1 - 1 / 2) := by dsimp [η]; norm_num
    set h : ℝ := (8 : ℝ) + 8 * η / (1 - 1 / 2)
    have hcH_lt : ((3 * h - 8 + 1) * (8 * h ^ 3 - 4 * h ^ 2 + 1) - h) * (1 / 2) < 60000 := by
      have h1 : 0 < 3 * h - 8 + 1 := by linarith only [hh_gt]
      have h2 : 3 * h - 8 + 1 < 20 := by linarith only [hh_lt]
      have h3 : 8 * h ^ 3 - 4 * h ^ 2 + 1 < 6000 := by nlinarith only [hh_lt, hh_gt]
      have h4 : 0 < 8 * h ^ 3 - 4 * h ^ 2 + 1 := by nlinarith only [hh_gt]
      nlinarith only [h1, h2, h3, h4]
    have hentry :
        (hankelPredictor 2 8 (by decide) peSphereControl8 xHatData -
          hankelPredictor 2 8 (by decide) peSphereControl8 xData)
          0 (Sum.inr 0) = (1 / 2) * r₃ 6 := by
      have hpred1 : hankelPredictor 2 8 (by decide) peSphereControl8 xHatData =
          Matrix.blockHankelRow 2 8 xHatData ⟨1, by decide⟩ * R := by
        change Matrix.blockHankelRow 2 8 xHatData ⟨1, by decide⟩ *
          (hankelStackedUI 2 8 (by decide) peSphereControl8 xHatData)ᵀ *
          ((hankelStackedUI 2 8 (by decide) peSphereControl8 xHatData) *
            (hankelStackedUI 2 8 (by decide) peSphereControl8 xHatData)ᵀ)⁻¹ = _
        rw [hHux_same, Matrix.mul_assoc]
      have hpred2 : hankelPredictor 2 8 (by decide) peSphereControl8 xData =
          Matrix.blockHankelRow 2 8 xData ⟨1, by decide⟩ * R := by
        change Matrix.blockHankelRow 2 8 xData ⟨1, by decide⟩ * Huxᵀ * (Hux * Huxᵀ)⁻¹ = _
        rw [Matrix.mul_assoc]
      rw [hpred1, hpred2, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.sum_sub_distrib, Fin.sum_univ_seven]
      simp [blockHankelRow_apply, xHatData, Matrix.vecHead]
      ring
    have hnorm_ge : (1 / 2 : ℝ) * |r₃ 6| ≤
        ‖hankelPredictor 2 8 (by decide) peSphereControl8 xHatData -
          hankelPredictor 2 8 (by decide) peSphereControl8 xData‖ := by
      have h1 := Matrix.norm_apply_le_l2_opNorm
        (hankelPredictor 2 8 (by decide) peSphereControl8 xHatData -
          hankelPredictor 2 8 (by decide) peSphereControl8 xData)
        0 (Sum.inr 0)
      rw [hentry, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      exact h1
    linarith only [hcH_lt, hnorm_ge, hr₃_6_abs]

private noncomputable def diag2StateMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 0; 0, 1 / 4]

private def diag2InputMat : Matrix (Fin 2) (Fin 1) ℝ :=
  !![(1 : ℝ); 1]

private def diag2OutputMat : Matrix (Fin 1) (Fin 2) ℝ :=
  !![(1 : ℝ), 1]

private lemma isControllableStable_diag2 :
    IsControllableStable ⟨diag2StateMat, diag2InputMat⟩ (1 / 2) := by
  refine ⟨?_, ⟨zero_lt_one, by norm_num, by norm_num, fun k hk ↦ ?_⟩⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    have hb0 : (diag2StateMat ^ 0 * diag2InputMat) *ᵥ ![1] = ![1, 1] := by
      ext i; fin_cases i <;> simp [diag2StateMat, diag2InputMat, mulVec, dotProduct]
    have hb1 : (diag2StateMat ^ 1 * diag2InputMat) *ᵥ ![4] = ![2, 1] := by
      ext i; fin_cases i <;>
        simp [diag2StateMat, diag2InputMat, mulVec, dotProduct]; norm_num
    have hv : v = (v 0 - v 1) • ![2, 1] + (2 * v 1 - v 0) • ![1, 1] := by
      ext i; fin_cases i <;> simp <;> ring
    rw [hv]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ (v 0 - v 1)
        (hb1 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 1 ![4]))
      (Submodule.smul_mem _ (2 * v 1 - v 0)
        (hb0 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 0 ![1]))
  · have hA_norm : ‖diag2StateMat‖ ≤ 1 / 2 := by
      have hdiag : diag2StateMat = Matrix.diagonal ![(1 / 2 : ℝ), 1 / 4] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [diag2StateMat]
      rw [hdiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; fin_cases i <;> simp; norm_num
    calc ‖diag2StateMat ^ k‖ ≤ ‖diag2StateMat‖ ^ k := norm_pow_le' _ hk
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) hA_norm k
      _ = 1 * (1 / 2 : ℝ) ^ k := (one_mul _).symm

private lemma isHorizonRegime_diag2 : IsHorizonRegime 1 2 5 20 148 := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (1957 / 720 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 7
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have hpow : (148 : ℝ) ≤ (Real.exp 1) ^ 5 := by
      calc (148 : ℝ) ≤ (1957 / 720 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
    rw [← Real.exp_nat_mul] at hpow
    simpa using hpow
  · have hpow3 : ((20 : ℝ)) ^ 3 < ((148 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by
      have h148 : ((148 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (148 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((148 : ℝ) ^ ((2 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (148 : ℝ) 2]
        norm_num
      rw [h148]
      norm_num
    by_contra hle
    push Not at hle
    have hcube : ((148 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ ((20 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 3
    linarith

private lemma controlTrajectory_diag2_init (t : ℕ) :
    controlTrajectory diag2StateMat diag2InputMat ![1, -1] 0 t =
      ![(1 / 2 : ℝ) ^ t, -((1 / 4 : ℝ) ^ t)] := by
  induction t with
  | zero => ext i; fin_cases i <;> simp [controlTrajectory_zero]
  | succ t ih =>
    ext i
    rw [controlTrajectory_succ, ih]
    fin_cases i <;> simp [diag2StateMat, diag2InputMat, pow_succ'] <;> ring

private lemma controlTrajectory_diag2_zero (t : ℕ) :
    controlTrajectory diag2StateMat diag2InputMat 0 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [controlTrajectory_succ, ih]; simp

private lemma diag2Output_init_apply (t : ℕ) :
    (diag2OutputMat *ᵥ controlTrajectory diag2StateMat diag2InputMat ![1, -1] 0 t) 0 =
      (1 / 2 : ℝ) ^ t - (1 / 4 : ℝ) ^ t := by
  rw [controlTrajectory_diag2_init]
  simp [diag2OutputMat, mulVec, dotProduct]
  ring

private lemma diag2Output_init_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (diag2OutputMat *ᵥ controlTrajectory diag2StateMat diag2InputMat ![1, -1] 0 k) ≠ 0 := by
  intro hEq
  have h0 := congr_fun hEq 0
  rw [diag2Output_init_apply] at h0
  have hlt : (1 / 4 : ℝ) ^ k < (1 / 2 : ℝ) ^ k :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  simp only [Pi.zero_apply] at h0
  linarith

/-- Counterexample for Section 6 output-feedback single-row initialization
(`\label{coro: Hankel_y}` / `\label{alg: yt}`): on the non-nilpotent controllable
$(1, 1/2)$-stable two-state diagonal system $A = \mathrm{diag}(1/2, 1/4)$,
$B = [1, 1]^\top$, $C = [1, 1]$ satisfying the full standing horizon regime
`IsHorizonRegime 1 2 5 20 148` (in particular $2n \le L$), two clean input-output
trajectories share identical $(u_{0:N-1}, y_0)$ yet satisfy $y_1(k) \ne y_2(k)$ for every
$1 \le k < N$ (in particular $y_1(L - 1) \ne y_2(L - 1)$). -/
theorem exists_output_single_row_hankel_counterexample :
    ∃ (outSys : OutputLTIMatrices 2 1 1) (ρ : ℝ) (L N T : ℕ)
      (u : ℕ → Fin 1 → ℝ) (x₁ x₂ : ℕ → Fin 2 → ℝ) (y₁ y₂ : ℕ → Fin 1 → ℝ),
      IsControllableStable outSys.toLTIMatrices ρ ∧
      IsHorizonRegime 1 2 L N T ∧
      Matrix.IsCleanLTITrajectory outSys.A outSys.B N u x₁ ∧
      Matrix.IsCleanLTITrajectory outSys.A outSys.B N u x₂ ∧
      (∀ t < N, y₁ t = outSys.C *ᵥ x₁ t) ∧
      (∀ t < N, y₂ t = outSys.C *ᵥ x₂ t) ∧
      y₁ 0 = y₂ 0 ∧
      (∀ k, 1 ≤ k → k < N → y₁ k ≠ y₂ k) ∧
      y₁ (L - 1) ≠ y₂ (L - 1) := by
  let outSys : OutputLTIMatrices 2 1 1 :=
    { toLTIMatrices := ⟨diag2StateMat, diag2InputMat⟩, C := diag2OutputMat }
  let x₁ := controlTrajectory diag2StateMat diag2InputMat ![1, -1] 0
  let x₂ := controlTrajectory diag2StateMat diag2InputMat 0 0
  have hy₂ : ∀ t : ℕ, diag2OutputMat *ᵥ x₂ t = 0 := fun t ↦ by
    simp [x₂, controlTrajectory_diag2_zero]
  refine ⟨outSys, 1 / 2, 5, 20, 148, 0, x₁, x₂,
    fun t ↦ diag2OutputMat *ᵥ x₁ t, fun t ↦ diag2OutputMat *ᵥ x₂ t,
    isControllableStable_diag2, isHorizonRegime_diag2,
    Matrix.isCleanLTITrajectory_controlTrajectory _ _ 20 ![1, -1] 0,
    Matrix.isCleanLTITrajectory_controlTrajectory _ _ 20 0 0,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    change (diag2OutputMat *ᵥ x₁ 0) 0 = (diag2OutputMat *ᵥ x₂ 0) 0
    rw [hy₂ 0, diag2Output_init_apply 0]
    norm_num
  · intro k hk _
    dsimp only
    rw [hy₂ k]
    exact diag2Output_init_ne_zero hk
  · dsimp only
    rw [hy₂ (5 - 1)]
    exact diag2Output_init_ne_zero (by decide)

/-- Structural obstruction for general output-feedback LTI systems (`\label{thm: output result}`):
on the non-nilpotent controllable $(1, 1/2)$-stable system $A = \mathrm{diag}(1/2, 1/4)$,
$B = [1, 1]^\top$, $C = [1, 1]$ admitting a valid horizon regime `IsHorizonRegime 1 2 L N T`,
there is no latent output transition $\bar{A} \in \mathbb{R}^{1 \times 1}$ satisfying
$C A = \bar{A} C$, and for every horizon $L \ge 2$ no $(L - 1)$-step output predictor
$(H_1, H_2)$ can reproduce clean length-$L$ input-output trajectories from $(u_{0:L-2}, y_0)$. -/
theorem exists_output_no_latent_factorization_counterexample :
    ∃ (outSys : OutputLTIMatrices 2 1 1) (ρ : ℝ),
      IsControllableStable outSys.toLTIMatrices ρ ∧
      (∃ L N T : ℕ, IsHorizonRegime 1 2 L N T) ∧
      (∀ A_bar : Matrix (Fin 1) (Fin 1) ℝ, outSys.C * outSys.A ≠ A_bar * outSys.C) ∧
      ∀ L : ℕ, 2 ≤ L →
        ∀ (H₁ : Matrix (Fin 1) (Fin (L - 1) × Fin 1) ℝ) (H₂ : Matrix (Fin 1) (Fin 1) ℝ),
          ∃ (u : ℕ → Fin 1 → ℝ) (x : ℕ → Fin 2 → ℝ),
            Matrix.IsCleanLTITrajectory outSys.A outSys.B L u x ∧
            outSys.C *ᵥ x (L - 1) ≠
              H₂ *ᵥ (outSys.C *ᵥ x 0) + H₁ *ᵥ (fun p ↦ u p.1.1 p.2) := by
  let outSys : OutputLTIMatrices 2 1 1 :=
    { toLTIMatrices := ⟨diag2StateMat, diag2InputMat⟩, C := diag2OutputMat }
  refine ⟨outSys, 1 / 2, isControllableStable_diag2, ⟨5, 20, 148, isHorizonRegime_diag2⟩, ?_, ?_⟩
  · intro A_bar hEq
    have h00 := congr_fun (congr_fun hEq 0) 0
    have h01 := congr_fun (congr_fun hEq 0) 1
    simp only [outSys, diag2OutputMat, diag2StateMat, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h00 h01
    linarith
  · intro L hL H₁ H₂
    let x := controlTrajectory diag2StateMat diag2InputMat ![1, -1] 0
    refine ⟨0, x, Matrix.isCleanLTITrajectory_controlTrajectory _ _ L ![1, -1] 0, ?_⟩
    have hx0 : outSys.C *ᵥ x 0 = 0 := by
      ext i
      fin_cases i
      change (diag2OutputMat *ᵥ x 0) 0 = 0
      rw [diag2Output_init_apply 0]
      norm_num
    have hu0 : (fun p : Fin (L - 1) × Fin 1 ↦ (0 : ℕ → Fin 1 → ℝ) p.1.1 p.2) = 0 := rfl
    rw [hx0, hu0, mulVec_zero, mulVec_zero, add_zero]
    exact diag2Output_init_ne_zero (by omega)

/-- Structural obstruction for Eq. `(24)` (`paper.tex:582`) under time-varying measurement noise:
even when $C = I_1$ ($C A = A C$), an $\varepsilon$-bounded measurement noise sequence
$e_0 = \varepsilon, e_1 = -\varepsilon$ ($\varepsilon > 0$) violates
$y_1 = C B u_0 + \mathbf{w}_0^o$. -/
theorem exists_output_eq24_timevarying_noise_counterexample :
    ∃ (outSys : OutputLTIMatrices 1 1 1) (ρ ε : ℝ)
      (u : ℕ → Fin 1 → ℝ) (w : ℕ → Fin 1 → ℝ) (e : ℕ → Fin 1 → ℝ),
      IsControllableStable outSys.toLTIMatrices ρ ∧
      outSys.C * outSys.A = outSys.A * outSys.C ∧
      IsBoundedDisturbance w ε ∧
      IsBoundedDisturbance e ε ∧
      noisyOutputTrajectory outSys 0 u w e 1 ≠
        outSys.C *ᵥ (outSys.B *ᵥ u 0) + obsAccDisturbance outSys w e 0 := by
  let outSys : OutputLTIMatrices 1 1 1 :=
    { toLTIMatrices := ⟨!![1 / 2], !![1]⟩, C := !![1] }
  let e : ℕ → Fin 1 → ℝ := fun t ↦ if t = 0 then ![1] else ![-1]
  have hab : IsControllableStable outSys.toLTIMatrices (1 / 2) := by
    refine ⟨?_, ⟨zero_lt_one, by norm_num, by norm_num, fun k hk ↦ ?_⟩⟩
    · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro v
      have hb0 : (outSys.A ^ 0 * outSys.B) *ᵥ ![1] = ![1] := by
        ext i; fin_cases i; simp [outSys, mulVec, dotProduct]
      have hv : v = v 0 • ![1] := by ext i; fin_cases i; simp
      rw [hv]
      exact Submodule.smul_mem _ (v 0) (hb0 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 0 ![1])
    · have hA1 : ‖outSys.A‖ = 1 / 2 := by
        have hdiag : outSys.A = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
          ext i j; fin_cases i; fin_cases j; simp [outSys]
        rw [hdiag, Matrix.l2_opNorm_diagonal]
        simp only [pi_norm_const, Real.norm_eq_abs]; norm_num
      calc ‖outSys.A ^ k‖ ≤ ‖outSys.A‖ ^ k := norm_pow_le' _ hk
        _ = 1 * (1 / 2 : ℝ) ^ k := by rw [hA1, one_mul]
  refine ⟨outSys, 1 / 2, 1, 0, 0, e, hab,
    by ext i j; fin_cases i; fin_cases j; simp [outSys],
    ⟨zero_le_one, fun _ ↦ by simp⟩,
    ⟨zero_le_one, fun t ↦ ?_⟩, ?_⟩
  · have hsq : euclideanVecNorm (e t) ^ 2 = 1 ^ 2 := by
      rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
      by_cases ht : t = 0 <;> simp [e, ht]
    exact ((sq_eq_sq₀ (euclideanVecNorm_nonneg _) zero_le_one).mp hsq).le
  · intro hEq
    have h0 := congr_fun hEq 0
    simp [noisyOutputTrajectory_def, obsAccDisturbance_def, noisyTrajectory_succ,
      noisyTrajectory_zero, outSys, e] at h0
    norm_num at h0

end NonVacuityAndCounterexamples

end Papers.arxiv_2308_08138
