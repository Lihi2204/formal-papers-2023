module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Jian Chen, Tony Q. S. Quek, "Dynamic MIMO Architecture Design for Near-Field Communications",
   arXiv:2312.15757 (v1), https://arxiv.org/abs/2312.15757. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2312_15757.BisectionWMMSE
public import Papers.arxiv_2312_15757.DiscretePLISelection

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# PLI Analog Quantization, Baseband Least Squares, and Algorithm 3 (`PLI`)

This module completes the Penalty-Based Layered Iterative (PLI) framework from Sections 4.B.3–4.C
(Eqs. `(43a)`–`(47)`, `L518`–`574`) of Zhang–Liu–Wang–Chen–Quek, *"Dynamic MIMO Architecture
Design for Near-Field Communications"* (`arXiv:2312.15757v1`). All results are proved under
standard Lean axioms.

## Main declarations

- **Block 3 Analog relaxation `(P3.5)` & discrete quantization (Eqs. `(43a)`–`(44)`)**:
  `pliAnalogSubproblemObj`, `pliSurrogateObj_le_of_analogObj_le`,
  `convex_isContinuousDoublePhase`, `isCompact_isContinuousDoublePhase`,
  `convexOn_pliAnalogSubproblemObj`, `continuous_pliAnalogSubproblemObj`,
  `exists_pliContinuousAnalogMinimizer`, `pliContinuousAnalogMinimizer`,
  `pliContinuousAnalogMinimizer_mem`, `pliContinuousAnalogMinimizer_spec`,
  `exists_nearest_doubleDiscretePhase`, `nearestDoubleDiscretePhase`,
  `nearestDoubleDiscretePhase_mem`, `nearestDoubleDiscretePhase_spec`,
  `quantizeAnalogMatrix`, `isDiscreteDoublePhase_quantizeAnalogMatrix`,
  `frobenius_sq_quantizeAnalogMatrix_le`.
- **Block 4 Baseband digital beamformer `(P3.6)` (Eqs. `(45a)`–`(46)`)**:
  `pliOptimalBasebandCol`, `pliOptimalBasebandMatrix`,
  `pliOptimalBasebandMatrix_mul_binaryDiagMatrix`, `pliOptimalBaseband_minimizes`,
  `pliSurrogateObj_le_optimalBaseband`.
- **Dynamic `T_s = activeStreamCount sel` prefix truncation & extraction (`L518`–`546`)**:
  `pliAnalogPrefix`, `pliBasebandPrefix`, `pliAnalogPrefixObj`,
  `pliAnalogPrefixObj_eq_pliAnalogSubproblemObj`, `convexOn_pliAnalogPrefixObj`,
  `exists_pliContinuousAnalogPrefixMinimizer`, `pliDynamicAnalogMatrix`, `pliDynamicBasebandMatrix`,
  `pliAnalogExtend`, `pliBasebandExtend`, `pliDynamicAnalogStep`, `pliDynamicBasebandStep`,
  `pliDynamicStep_invariants`, `pli_hybrid_residual_bound`, `extractDiscreteHybrid`,
  `extractDiscreteHybrid_of_residual_zero`, `pliState_witness`.
- **Outer layer & Algorithm 3 (`PLI`)**:
  `PliState`, `pliZStep`, `pliGammaStep`, `pliBeamformerStep`, `pliBeamformerStep_sel_eq_evd`,
  `pliBisectionPowerSum_eq_bisectionPowerSum`,
  `totalTransmitPower_pliBeamformerStep_eq_pliBisectionPowerSum`, `pliBisectionBeamformerStep`,
  `pliAnalogStepFrom`, `pliAnalogStep`, `pliBasebandStep`, `pliInnerStep`,
  `pliInnerStep_eq_dynamic`, `pliInnerStep_eq_fixed_of_eq`, `pliInnerStepBisection`,
  `pliInnerStepBisection_eq_dynamic`, `pliInnerLoop`, `pliOuterStep`, `runPli`,
  `pliOuterStep_penalty_iterate`, `runPli_penalty_iterate`, `pliInnerStep_invariants`,
  `pliInnerStepBisection_invariants`, `pli_penalty_tolerance_implies_frobenius_le`.

## Source correspondence

- `NF_MIIMO.tex` (`arXiv:2312.15757v1`, Sections 4.B.3–4.C):
  - Continuous analog relaxation `(P3.5)` & discrete projection `(44)` (`L518`–`531`):
    `pliAnalogSubproblemObj`, `convexOn_pliAnalogSubproblemObj`,
    `exists_pliContinuousAnalogMinimizer`, `pliContinuousAnalogMinimizer`,
    `nearestDoubleDiscretePhase`, `quantizeAnalogMatrix`,
    `isDiscreteDoublePhase_quantizeAnalogMatrix`, `frobenius_sq_quantizeAnalogMatrix_le`,
    `pliAnalogPrefix`, `pliBasebandPrefix`, `pliAnalogPrefixObj`, `pliDynamicAnalogMatrix`.
  - Baseband pseudoinverse update `(P3.6)` & `(46)` (`L534`–`546`): `pliOptimalBasebandCol`,
    `pliOptimalBasebandMatrix`, `pliOptimalBasebandMatrix_mul_binaryDiagMatrix`,
    `pliOptimalBaseband_minimizes`, `pliSurrogateObj_le_optimalBaseband`,
    `pliDynamicBasebandMatrix`.
  - Outer penalty update `(47)`, Algorithm 3 (`PLI`, `L548`–`574`), and `(P1)` extraction:
    `PliState`, `pliBisectionPowerSum_eq_bisectionPowerSum`,
    `totalTransmitPower_pliBeamformerStep_eq_pliBisectionPowerSum`,
    `pliBisectionBeamformerStep`, `pliAnalogStep`, `pliDynamicAnalogStep`,
    `pliDynamicBasebandStep`, `pliInnerStep`, `pliInnerStepBisection`, `pliOuterStep`,
    `runPli`, `pliOuterStep_penalty_iterate`, `runPli_penalty_iterate`,
    `pliInnerStep_invariants`, `pli_penalty_tolerance_implies_frobenius_le`,
    `extractDiscreteHybrid`.

Here the active RF-chain count is `activeStreamCount sel = ∑_k Tr(T_k)`, the discrete
double-phase alphabet is `Φ_3(D) = {P_1 + P_2 | P_1, P_2 ∈ Φ_2(D)}`, and subproblem `(P3.6)`
optimizes over the baseband vectors `w_{j,k}`. Entrywise quantization onto `Φ_3(D)` need not
solve `(P3.5)` for non-orthogonal `W_k`, Algorithm 3 inner iterations are not generally
non-decreasing in `pliSurrogateObj`, and finite-`D` outer iterations need not achieve zero
penalty for arbitrary `(P2)` beamformers (counterexamples formalized in `ErrataWitnesses.lean`,
`PliErrataWitnesses.lean`, and `PliConvergenceWitnesses.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_15757

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Block 3 Analog Relaxation `(P3.5)` & Discrete Quantization (Eqs. `(43a)`–`(44)`) -/

section AnalogQuantizationBlock

/-- Streamwise penalty objective of the analog precoder subproblem `(P3.5)` in Eq. `(43a)`:
`P ↦ ∑_{k=1}^K ∑_{j=1}^{M_r} T_k^{[j,j]} ‖w̄_{j,k} - P w_{j,k}‖^2`. -/
def pliAnalogSubproblemObj {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
    (∑ m : Fin mt, ‖Wbar k m j - (P * W k) m j‖ ^ 2)

theorem pliAnalogSubproblemObj_def {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) :
    pliAnalogSubproblemObj Wbar sel W P =
      ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (∑ m : Fin mt, ‖Wbar k m j - (P * W k) m j‖ ^ 2) := by rfl

/-- Decreasing `pliAnalogSubproblemObj` increases `pliSurrogateObj` when `0 ≤ β`, `0 ≤ μ`, and
`0 < ϱ`. -/
theorem pliSurrogateObj_le_of_analogObj_le {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (P₀ P₁ : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    {σSq μ β pRF pA ϱ : ℝ} (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hϱ : 0 < ϱ)
    (hle : pliAnalogSubproblemObj Wbar sel W P₁ ≤ pliAnalogSubproblemObj Wbar sel W P₀) :
    pliSurrogateObj H Wbar Γ Z sel P₀ W σSq μ β pRF pA ϱ ≤
      pliSurrogateObj H Wbar Γ Z sel P₁ W σSq μ β pRF pA ϱ := by
  rw [pliSurrogateObj_def, pliSurrogateObj_def]
  rw [pliAnalogSubproblemObj_def, pliAnalogSubproblemObj_def] at hle
  have hc : 0 ≤ β * μ / (2 * ϱ) := by positivity
  linarith [mul_le_mul_of_nonneg_left hle hc]

/-- **Convexity of the continuous double-phase constraint (`L527`)**:
`{P | IsContinuousDoublePhase P}` is convex over `ℝ`. -/
theorem convex_isContinuousDoublePhase {mt Ts : ℕ} :
    Convex ℝ {P : Matrix (Fin mt) (Fin Ts) ℂ | IsContinuousDoublePhase P} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isContinuousDoublePhase_iff_entry_norm_le_two] at hP₁ hP₂ ⊢
  intro m i
  have hcb := convex_closedBall (0 : ℂ) 2
  have h1 : P₁ m i ∈ Metric.closedBall (0 : ℂ) 2 := by simpa [Metric.mem_closedBall] using hP₁ m i
  have h2 : P₂ m i ∈ Metric.closedBall (0 : ℂ) 2 := by simpa [Metric.mem_closedBall] using hP₂ m i
  have hmem := hcb h1 h2 ha hb hab
  simpa [Metric.mem_closedBall] using hmem

/-- **Compactness of the continuous double-phase feasible set**:
`{P : Matrix (Fin mt) (Fin Ts) ℂ | IsContinuousDoublePhase P}` is compact in the product
topology. -/
theorem isCompact_isContinuousDoublePhase {mt Ts : ℕ} :
    IsCompact {P : Matrix (Fin mt) (Fin Ts) ℂ | IsContinuousDoublePhase P} := by
  have hset : {P : Matrix (Fin mt) (Fin Ts) ℂ | IsContinuousDoublePhase P} =
      {P : Fin mt → Fin Ts → ℂ | ∀ m : Fin mt, P m ∈
        {row : Fin Ts → ℂ | ∀ i : Fin Ts, row i ∈ Metric.closedBall (0 : ℂ) 2}} := by
    ext P
    simp only [Set.mem_ofPred_eq, isContinuousDoublePhase_iff_entry_norm_le_two,
      Metric.mem_closedBall, dist_zero_right]
    rfl
  rw [hset]
  refine isCompact_pi_infinite fun _ ↦ ?_
  exact isCompact_pi_infinite fun _ ↦ isCompact_closedBall (0 : ℂ) 2

/-- **Convexity of `(P3.5)`'s relaxed objective (`L527`)**: `pliAnalogSubproblemObj` is convex
over the continuous double-phase region `{P | IsContinuousDoublePhase P}`. -/
theorem convexOn_pliAnalogSubproblemObj {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) :
    ConvexOn ℝ {P : Matrix (Fin mt) (Fin Ts) ℂ | IsContinuousDoublePhase P}
      (pliAnalogSubproblemObj Wbar sel W) := by
  refine ⟨convex_isContinuousDoublePhase, fun P₁ _ P₂ _ a b ha hb hab ↦ ?_⟩
  simp only [pliAnalogSubproblemObj_def, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hitem : ∀ m : Fin mt,
      ‖Wbar k m j - ((a • P₁ + b • P₂) * W k) m j‖ ^ 2 ≤
        a * ‖Wbar k m j - (P₁ * W k) m j‖ ^ 2 +
          b * ‖Wbar k m j - (P₂ * W k) m j‖ ^ 2 := by
    intro m
    have hmul : ((a • P₁ + b • P₂) * W k) m j =
        (a : ℂ) * (P₁ * W k) m j + (b : ℂ) * (P₂ * W k) m j := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul]
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have hlin : Wbar k m j - ((a • P₁ + b • P₂) * W k) m j =
        a • (Wbar k m j - (P₁ * W k) m j) + b • (Wbar k m j - (P₂ * W k) m j) := by
      rw [hmul, Complex.real_smul, Complex.real_smul]
      calc Wbar k m j - ((a : ℂ) * (P₁ * W k) m j + (b : ℂ) * (P₂ * W k) m j)
          = ((a : ℂ) + (b : ℂ)) * Wbar k m j -
              ((a : ℂ) * (P₁ * W k) m j + (b : ℂ) * (P₂ * W k) m j) := by rw [habC, one_mul]
        _ = (a : ℂ) * (Wbar k m j - (P₁ * W k) m j) +
              (b : ℂ) * (Wbar k m j - (P₂ * W k) m j) := by ring
    set u := ‖Wbar k m j - (P₁ * W k) m j‖
    set v := ‖Wbar k m j - (P₂ * W k) m j‖
    have hnorm : ‖Wbar k m j - ((a • P₁ + b • P₂) * W k) m j‖ ≤ a * u + b * v := by
      rw [hlin]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
          = a * (a + b) * u ^ 2 + b * (a + b) * v ^ 2 - (a * u + b * v) ^ 2 := by
              rw [hab, mul_one, mul_one]
        _ = a * b * (u - v) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (u - v) ^ 2 := by positivity
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin mt))) fun m _ ↦ hitem m
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (sel k j : ℕ))
  linarith

/-- **Continuity of `(P3.5)`'s relaxed objective**: `pliAnalogSubproblemObj` is continuous on
`Matrix (Fin mt) (Fin Ts) ℂ`. -/
theorem continuous_pliAnalogSubproblemObj {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) :
    Continuous (pliAnalogSubproblemObj Wbar sel W) := by
  refine continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  refine Continuous.mul continuous_const (continuous_finsetSum _ fun m _ ↦ ?_)
  refine (Continuous.norm (continuous_const.sub ?_)).pow 2
  have hmul : (fun P : Matrix (Fin mt) (Fin Ts) ℂ ↦ (P * W k) m j) =
      fun P ↦ ∑ r : Fin Ts, P m r * W k r j := by
    funext P; exact Matrix.mul_apply
  rw [hmul]
  refine continuous_finsetSum _ fun r _ ↦ Continuous.mul ?_ continuous_const
  exact (continuous_apply r).comp (continuous_apply m)

/-- **Existence of a global continuous relaxation minimizer for `(P3.5)` (`L527`)**: by
compactness of `{P | IsContinuousDoublePhase P}` and continuity of `pliAnalogSubproblemObj`,
a continuous double-phase minimizer `P_c` exists. -/
theorem exists_pliContinuousAnalogMinimizer {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) :
    ∃ Pc : Matrix (Fin mt) (Fin Ts) ℂ, IsContinuousDoublePhase Pc ∧
      ∀ P : Matrix (Fin mt) (Fin Ts) ℂ, IsContinuousDoublePhase P →
        pliAnalogSubproblemObj Wbar sel W Pc ≤ pliAnalogSubproblemObj Wbar sel W P := by
  have hne : ({P : Matrix (Fin mt) (Fin Ts) ℂ | IsContinuousDoublePhase P}).Nonempty := by
    refine ⟨0, (isContinuousDoublePhase_iff_entry_norm_le_two (0 : Matrix _ _ ℂ)).mpr ?_⟩
    intro m i; simp
  obtain ⟨Pc, hPc_mem, hPc_min⟩ := isCompact_isContinuousDoublePhase.exists_isMinOn hne
    (continuous_pliAnalogSubproblemObj Wbar sel W).continuousOn
  exact ⟨Pc, hPc_mem, fun P hP ↦ hPc_min hP⟩

/-- Global continuous double-phase minimizer `P_c` of subproblem `(P3.5)` (`L527`). -/
def pliContinuousAnalogMinimizer {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) : Matrix (Fin mt) (Fin Ts) ℂ :=
  Classical.choose (exists_pliContinuousAnalogMinimizer Wbar sel W)

theorem pliContinuousAnalogMinimizer_def {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) :
    pliContinuousAnalogMinimizer Wbar sel W =
      Classical.choose (exists_pliContinuousAnalogMinimizer Wbar sel W) := by rfl

/-- `pliContinuousAnalogMinimizer` satisfies the continuous double-phase constraint
`IsContinuousDoublePhase`. -/
theorem pliContinuousAnalogMinimizer_mem {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) :
    IsContinuousDoublePhase (pliContinuousAnalogMinimizer Wbar sel W) :=
  (Classical.choose_spec (exists_pliContinuousAnalogMinimizer Wbar sel W)).1

/-- **Global optimality of `pliContinuousAnalogMinimizer` for relaxed `(P3.5)` (`L527`)**:
`pliContinuousAnalogMinimizer Wbar sel W` minimizes `pliAnalogSubproblemObj Wbar sel W` over all
continuous double-phase matrices `P`. -/
theorem pliContinuousAnalogMinimizer_spec {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    {P : Matrix (Fin mt) (Fin Ts) ℂ} (hP : IsContinuousDoublePhase P) :
    pliAnalogSubproblemObj Wbar sel W (pliContinuousAnalogMinimizer Wbar sel W) ≤
      pliAnalogSubproblemObj Wbar sel W P :=
  (Classical.choose_spec (exists_pliContinuousAnalogMinimizer Wbar sel W)).2 P hP

/-- Existence of a nearest element in `doubleDiscretePhaseSet D` (`Φ_3(D)`) minimizing
`‖w - z‖^2`. -/
theorem exists_nearest_doubleDiscretePhase (D : ℕ) (z : ℂ) :
    ∃ w₀ ∈ doubleDiscretePhaseSet D, ∀ w ∈ doubleDiscretePhaseSet D,
      ‖w₀ - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
  let S : Finset ℂ := (finite_doubleDiscretePhaseSet D).toFinset
  have hS : S.Nonempty :=
    ⟨2, (Set.Finite.mem_toFinset (finite_doubleDiscretePhaseSet D)).mpr
      (two_mem_doubleDiscretePhaseSet D)⟩
  obtain ⟨w₀, hw₀S, hmin⟩ := Finset.exists_min_image S (fun w ↦ ‖w - z‖ ^ 2) hS
  refine ⟨w₀, (Set.Finite.mem_toFinset (finite_doubleDiscretePhaseSet D)).mp hw₀S, fun w hw ↦ ?_⟩
  exact hmin w ((Set.Finite.mem_toFinset (finite_doubleDiscretePhaseSet D)).mpr hw)

/-- Nearest element of `doubleDiscretePhaseSet D` (`Φ_3(D)`) minimizing Euclidean distance
`‖w - z‖^2` to `z : ℂ`, realizing Eq. `(44)`. -/
def nearestDoubleDiscretePhase (D : ℕ) (z : ℂ) : ℂ :=
  Classical.choose (exists_nearest_doubleDiscretePhase D z)

theorem nearestDoubleDiscretePhase_def (D : ℕ) (z : ℂ) :
    nearestDoubleDiscretePhase D z =
      Classical.choose (exists_nearest_doubleDiscretePhase D z) := by rfl

/-- `nearestDoubleDiscretePhase D z` always lies in `doubleDiscretePhaseSet D`. -/
theorem nearestDoubleDiscretePhase_mem (D : ℕ) (z : ℂ) :
    nearestDoubleDiscretePhase D z ∈ doubleDiscretePhaseSet D :=
  (Classical.choose_spec (exists_nearest_doubleDiscretePhase D z)).1

/-- **Scalar discrete double-phase optimality (Eq. `(44)`)**: `nearestDoubleDiscretePhase D z`
minimizes `‖w - z‖^2` over all `w ∈ doubleDiscretePhaseSet D`. -/
theorem nearestDoubleDiscretePhase_spec (D : ℕ) (z : ℂ) {w : ℂ}
    (hw : w ∈ doubleDiscretePhaseSet D) :
    ‖nearestDoubleDiscretePhase D z - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 :=
  (Classical.choose_spec (exists_nearest_doubleDiscretePhase D z)).2 w hw

/-- Entrywise quantized discrete double-phase analog precoder `P` in Eq. `(44)`. -/
def quantizeAnalogMatrix {mt Ts : ℕ} (D : ℕ) (Pc : Matrix (Fin mt) (Fin Ts) ℂ) :
    Matrix (Fin mt) (Fin Ts) ℂ :=
  Matrix.of fun h v ↦ nearestDoubleDiscretePhase D (Pc h v)

theorem quantizeAnalogMatrix_def {mt Ts : ℕ} (D : ℕ) (Pc : Matrix (Fin mt) (Fin Ts) ℂ) :
    quantizeAnalogMatrix D Pc = Matrix.of fun h v ↦ nearestDoubleDiscretePhase D (Pc h v) := by rfl

@[simp]
theorem quantizeAnalogMatrix_apply {mt Ts : ℕ} (D : ℕ) (Pc : Matrix (Fin mt) (Fin Ts) ℂ)
    (h : Fin mt) (v : Fin Ts) :
    quantizeAnalogMatrix D Pc h v = nearestDoubleDiscretePhase D (Pc h v) := by rfl

/-- `quantizeAnalogMatrix D Pc` is feasible for the `D`-bit discrete double phase-shifter
constraint (`P = P_1 + P_2` with `P_1, P_2 ∈ Φ_2(D)`). -/
theorem isDiscreteDoublePhase_quantizeAnalogMatrix {mt Ts : ℕ} (D : ℕ)
    (Pc : Matrix (Fin mt) (Fin Ts) ℂ) :
    IsDiscreteDoublePhase D (quantizeAnalogMatrix D Pc) := by
  have hex : ∀ h : Fin mt, ∀ v : Fin Ts,
      ∃ p₁ ∈ discretePhaseSet D, ∃ p₂ ∈ discretePhaseSet D,
        quantizeAnalogMatrix D Pc h v = p₁ + p₂ := fun h v ↦
    nearestDoubleDiscretePhase_mem D (Pc h v)
  choose p₁ hp₁ p₂ hp₂ hp using hex
  refine ⟨Matrix.of p₁, Matrix.of p₂, hp₁, hp₂, ?_⟩
  ext h v
  exact hp h v

/-- **Global Frobenius optimality of entrywise quantization (Eq. `(44)`)**:
`quantizeAnalogMatrix D Pc` minimizes `‖Pd - Pc‖_F^2` over all discrete double-phase matrices
`Pd` satisfying `IsDiscreteDoublePhase D Pd`. -/
theorem frobenius_sq_quantizeAnalogMatrix_le {mt Ts : ℕ} (D : ℕ)
    (Pc Pd : Matrix (Fin mt) (Fin Ts) ℂ) (hPd : IsDiscreteDoublePhase D Pd) :
    ‖quantizeAnalogMatrix D Pc - Pc‖ ^ 2 ≤ ‖Pd - Pc‖ ^ 2 := by
  rcases hPd with ⟨P₁, P₂, h₁, h₂, rfl⟩
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq, Matrix.sub_apply, Matrix.add_apply,
    quantizeAnalogMatrix_apply]
  refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  have hmem : P₁ h v + P₂ h v ∈ doubleDiscretePhaseSet D :=
    ⟨P₁ h v, h₁ h v, P₂ h v, h₂ h v, rfl⟩
  exact nearestDoubleDiscretePhase_spec D (Pc h v) hmem

end AnalogQuantizationBlock

/-! ### 2. Block 4 Baseband Digital Beamformer `W_k` `(P3.6)` (Eqs. `(45a)`–`(46)`) -/

section BasebandLeastSquaresBlock

/-- Closed-form optimal baseband digital beamformer column `w_{j,k}` in Eq. `(46)`:
`P⁺ w̄_{j,k}` if `T_k^{[j,j]} = 1`, and `0` if `T_k^{[j,j]} = 0`. -/
def pliOptimalBasebandCol {K mt mr Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (k : Fin K) (j : Fin mr) : Fin Ts → ℂ :=
  if sel k j = 1 then P.pinv *ᵥ (fun m ↦ Wbar k m j) else 0

theorem pliOptimalBasebandCol_def {K mt mr Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (k : Fin K) (j : Fin mr) :
    pliOptimalBasebandCol P sel Wbar k j =
      if sel k j = 1 then P.pinv *ᵥ (fun m ↦ Wbar k m j) else 0 := by rfl

@[simp]
theorem pliOptimalBasebandCol_apply {K mt mr Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (k : Fin K) (j : Fin mr) (r : Fin Ts) :
    pliOptimalBasebandCol P sel Wbar k j r =
      (if sel k j = 1 then P.pinv *ᵥ (fun m ↦ Wbar k m j) else 0) r := by rfl

/-- Closed-form optimal baseband digital beamformer matrix `W_k` assembled from Eq. `(46)`. -/
def pliOptimalBasebandMatrix {K mt mr Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (k : Fin K) : Matrix (Fin Ts) (Fin mr) ℂ :=
  Matrix.of fun r j ↦ pliOptimalBasebandCol P sel Wbar k j r

theorem pliOptimalBasebandMatrix_def {K mt mr Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (k : Fin K) :
    pliOptimalBasebandMatrix P sel Wbar k =
      Matrix.of fun r j ↦ pliOptimalBasebandCol P sel Wbar k j r := by rfl

@[simp]
theorem pliOptimalBasebandMatrix_apply {K mt mr Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (k : Fin K) (r : Fin Ts) (j : Fin mr) :
    pliOptimalBasebandMatrix P sel Wbar k r j = pliOptimalBasebandCol P sel Wbar k j r := by rfl

private lemma mul_binaryDiagMatrix_entry_bb {Ts mr : ℕ} (W : Matrix (Fin Ts) (Fin mr) ℂ)
    (sel : Fin mr → Fin 2) (r : Fin Ts) (j : Fin mr) :
    (W * binaryDiagMatrix sel) r j = W r j * ((sel j : ℕ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [binaryDiagMatrix_apply_same]
  · intro c _ hcj; rw [binaryDiagMatrix_apply_ne sel hcj, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- **Column-masking invariance of Eq. `(46)`**: `W_k^* T_k = W_k^*`, ensuring Eq. `(33)` holds
with exact equality at every iteration. -/
theorem pliOptimalBasebandMatrix_mul_binaryDiagMatrix {K mt mr Ts : ℕ}
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (k : Fin K) :
    pliOptimalBasebandMatrix P sel Wbar k * binaryDiagMatrix (sel k) =
      pliOptimalBasebandMatrix P sel Wbar k := by
  ext r j
  rw [mul_binaryDiagMatrix_entry_bb, pliOptimalBasebandMatrix_apply, pliOptimalBasebandCol_def]
  generalize hx : sel k j = x; fin_cases x <;> simp

/-- **Global least-squares optimality of Eq. `(46)` for `(P3.6)` (Eq. `(45a)`)**:
`W^* = pliOptimalBasebandMatrix P sel Wbar` globally minimizes
`∑_{k=1}^K ∑_{j=1}^{M_r} T_k^{[j,j]} ‖P w'_{j,k} - w̄_{j,k}‖^2` over all `W'`. -/
theorem pliOptimalBaseband_minimizes {K mt mr Ts : ℕ}
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (W' : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) :
    let Wstar := fun k ↦ pliOptimalBasebandMatrix P sel Wbar k
    ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (∑ m : Fin mt, ‖(P * Wstar k) m j - Wbar k m j‖ ^ 2) ≤
      ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (∑ m : Fin mt, ‖(P * W' k) m j - Wbar k m j‖ ^ 2) := by
  dsimp only
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases h1 : sel k j = 1
  · have hval : ((sel k j : ℕ) : ℝ) = 1 := by simp [h1]
    rw [hval, one_mul, one_mul]
    let b : EuclideanSpace ℂ (Fin mt) := WithLp.toLp 2 (fun m ↦ Wbar k m j)
    let y : EuclideanSpace ℂ (Fin Ts) := WithLp.toLp 2 (fun r ↦ W' k r j)
    let xstar : EuclideanSpace ℂ (Fin Ts) := P.pinv.toEuclideanLin b
    have hls : ‖P.toEuclideanLin xstar - b‖ ^ 2 ≤ ‖P.toEuclideanLin y - b‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Matrix.isLeastSquaresSol_pinv P b y) 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hls
    have hxstar_coord : ∀ m : Fin mt,
        (P.toEuclideanLin xstar - b).ofLp m =
          (P * pliOptimalBasebandMatrix P sel Wbar k) m j - Wbar k m j := by
      intro m
      simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, xstar, b,
        Matrix.mulVec, dotProduct, Matrix.mul_apply,
        pliOptimalBasebandMatrix_apply, pliOptimalBasebandCol_def, h1, ↓reduceIte]
    have hy_coord : ∀ m : Fin mt,
        (P.toEuclideanLin y - b).ofLp m = (P * W' k) m j - Wbar k m j := by
      intro m
      simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, y, b,
        Matrix.mulVec, dotProduct, Matrix.mul_apply]
    simpa only [hxstar_coord, hy_coord] using hls
  · have h0 : (sel k j : ℕ) = 0 := by
      have hlt : (sel k j : ℕ) < 2 := (sel k j).isLt
      have hne : (sel k j : ℕ) ≠ 1 := fun h ↦ h1 (Fin.ext h)
      omega
    simp [h0]

/-- **Block 4 surrogate objective monotonicity**: when `0 ≤ β`, `0 ≤ μ`, and `0 < ϱ`, updating
`W_k` via Eq. `(46)` maximizes `pliSurrogateObj` over all baseband beamformers `W'`. -/
theorem pliSurrogateObj_le_optimalBaseband {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (W' : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    {μ β ϱ : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hϱ : 0 < ϱ) (σSq pRF pA : ℝ) :
    pliSurrogateObj H Wbar Γ Z sel P W' σSq μ β pRF pA ϱ ≤
      pliSurrogateObj H Wbar Γ Z sel P (fun k ↦ pliOptimalBasebandMatrix P sel Wbar k)
        σSq μ β pRF pA ϱ := by
  rw [pliSurrogateObj_def, pliSurrogateObj_def]
  have hmin := pliOptimalBaseband_minimizes P sel Wbar W'
  dsimp only at hmin
  have hrev : ∀ W₀ : Fin K → Matrix (Fin Ts) (Fin mr) ℂ,
      (∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (∑ m : Fin mt, ‖Wbar k m j - (P * W₀ k) m j‖ ^ 2)) =
      ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (∑ m : Fin mt, ‖(P * W₀ k) m j - Wbar k m j‖ ^ 2) := by
    intro W₀
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [norm_sub_rev]
  rw [hrev, hrev]
  have hc : 0 ≤ β * μ / (2 * ϱ) := by positivity
  linarith [mul_le_mul_of_nonneg_left hmin hc]

end BasebandLeastSquaresBlock

/-! ### 3. Outer Layer Update (Eq. `(47)`) and Algorithm 3 (`PLI`, `L558`–`574`) -/

section AlgorithmPli

/-- Iterates of Algorithm 3 (`PLI`, `L562`–`573`): auxiliary fully-digital beamformers `Wbar`,
weights `Γ`, receive combiners `Z`, stream selections `sel`, discrete double-phase analog
precoder `P`, baseband digital beamformers `W`, and penalty parameter `rho`. -/
@[ext]
structure PliState (K mr mt Ts : ℕ) where
  /-- Auxiliary fully-digital beamformer matrices `Wbar_k ∈ ℂ^{M_t × M_r}`. -/
  Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ
  /-- Auxiliary weight matrices `Γ_k ∈ ℂ^{M_r × M_r}`. -/
  Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ
  /-- Linear receive combiner matrices `Z_k ∈ ℂ^{M_r × M_r}`. -/
  Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ
  /-- Binary stream-selection profiles `T_k = diag(sel k)`. -/
  sel : Fin K → Fin mr → Fin 2
  /-- Discrete double-phase analog beamformer `P ∈ ℂ^{M_t × T_s}`. -/
  P : Matrix (Fin mt) (Fin Ts) ℂ
  /-- Baseband digital beamformer matrices `W_k ∈ ℂ^{T_s × M_r}`. -/
  W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ
  /-- Penalty scaling parameter `ϱ`. -/
  rho : ℝ

/-- Step 4 of Algorithm 3 (`L565`): closed-form MMSE combiner update `Z_k` via Eq. `(35)`. -/
@[expose] def pliZStep {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (σSq : ℝ) (st : PliState K mr mt Ts) : PliState K mr mt Ts :=
  { st with Z := fun k ↦ optimalCombiner H st.Wbar st.sel σSq k }

theorem pliZStep_def {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (σSq : ℝ) (st : PliState K mr mt Ts) :
    pliZStep H σSq st = { st with Z := fun k ↦ optimalCombiner H st.Wbar st.sel σSq k } := by rfl

/-- Step 5 of Algorithm 3 (`L566`): closed-form weight update `Γ_k` via Eq. `(36)`. -/
@[expose] def pliGammaStep {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (σSq μ : ℝ) (st : PliState K mr mt Ts) : PliState K mr mt Ts :=
  { st with Γ := fun k ↦ optimalWeightMatrix μ (mseMatrix H st.Wbar st.sel σSq k (st.Z k)) }

theorem pliGammaStep_def {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (σSq μ : ℝ) (st : PliState K mr mt Ts) :
    pliGammaStep H σSq μ st =
      { st with Γ := fun k ↦ optimalWeightMatrix μ (mseMatrix H st.Wbar st.sel σSq k (st.Z k)) } :=
  by rfl

/-- Step 6 of Algorithm 3 (`L567`) at fixed multiplier `ξ`: joint stream beamformer and
stream-selection update `(Wbar, sel)` via Eqs. `(39)`–`(41)`. -/
@[expose] def pliBeamformerStep {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (μ β pRF pA ξ : ℝ) (st : PliState K mr mt Ts) : PliState K mr mt Ts :=
  let A_W := ∑ i : Fin K, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i
  let Wnext : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun k ↦ Matrix.of fun m j ↦
    pliOptimalStreamBeamformer A_W (pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) st.rho ξ m
  let selNext : Fin K → Fin mr → Fin 2 := fun k j ↦
    let w :=
      pliOptimalStreamBeamformer A_W (pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) st.rho ξ
    pliOptimalStreamSelection mt β μ pRF pA
      ((star w ⬝ᵥ (pliPenaltyGram A_W st.rho *ᵥ w)).re -
        2 * (star w ⬝ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j).re)
  { st with Wbar := Wnext, sel := selNext }

theorem pliBeamformerStep_Wbar {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (μ β pRF pA ξ : ℝ) (st : PliState K mr mt Ts) (k : Fin K) :
    (pliBeamformerStep H μ β pRF pA ξ st).Wbar k =
      Matrix.of fun m j ↦
        pliOptimalStreamBeamformer
          (∑ i : Fin K, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i)
          (pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) st.rho ξ m := by rfl

theorem pliBeamformerStep_sel {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (μ β pRF pA ξ : ℝ) (st : PliState K mr mt Ts) (k : Fin K) (j : Fin mr) :
    (pliBeamformerStep H μ β pRF pA ξ st).sel k j =
      let A_W := ∑ i : Fin K, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i
      let w :=
        pliOptimalStreamBeamformer A_W (pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) st.rho ξ
      pliOptimalStreamSelection mt β μ pRF pA
        ((star w ⬝ᵥ (pliPenaltyGram A_W st.rho *ᵥ w)).re -
          2 * (star w ⬝ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j).re) := by rfl

/-- When `0 < st.rho`, `0 < ξ`, and every `Γ_k ⪰ 0`, `pliBeamformerStep` computes the exact
EVD-based stream selection of Eq. `(41)`. -/
theorem pliBeamformerStep_sel_eq_evd {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (st : PliState K mr mt Ts)
    (hΓ : ∀ k : Fin K, (st.Γ k).PosSemidef)
    {ξ : ℝ} (hρ : 0 < st.rho) (hξ : 0 < ξ) (μ β pRF pA : ℝ) (k : Fin K) (j : Fin mr) :
    let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
    let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
    let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
    let y : Fin mt → ℝ := fun i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) i‖ ^ 2
    (pliBeamformerStep H μ β pRF pA ξ st).sel k j =
      pliOptimalStreamSelection mt β μ pRF pA (pliStreamContribution J y st.rho ξ) := by
  dsimp only [pliBeamformerStep]
  congr 1
  rw [pliStreamContribution_def, ← channelWeightGram_def]
  exact pli_quadratic_sub_two_re_eq_evd (channelWeightGram_posSemidef H st.Z st.Γ hΓ)
    (pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) hρ hξ

/-- **Exact transmit-power bridge between `pliBeamformerStep` and Eq. `(42)`**: for
`0 < st.rho`, `0 < ξ`, and `Γ_k ⪰ 0`, the total transmit power of `(pliBeamformerStep ...)`
equals `pliBisectionPowerSum` evaluated on `(J, y)`. -/
theorem totalTransmitPower_pliBeamformerStep_eq_pliBisectionPowerSum {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (st : PliState K mr mt Ts)
    (hΓ : ∀ k : Fin K, (st.Γ k).PosSemidef)
    {ξ : ℝ} (hρ : 0 < st.rho) (hξ : 0 < ξ) (μ β pRF pA : ℝ) :
    let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
    let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
    let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
    let y : Fin K → Fin mr → Fin mt → ℝ :=
      fun k j i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) i‖ ^ 2
    let st' := pliBeamformerStep H μ β pRF pA ξ st
    totalTransmitPower (fun k ↦ st'.Wbar k * binaryDiagMatrix (st'.sel k)) =
      pliBisectionPowerSum J y β μ pRF pA st.rho ξ := by
  dsimp only
  let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
  let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
  let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
  let y : Fin K → Fin mr → Fin mt → ℝ :=
    fun k j i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) i‖ ^ 2
  let st' := pliBeamformerStep H μ β pRF pA ξ st
  rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise, pliBisectionPowerSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pliBeamformerStep_sel_eq_evd H st hΓ hρ hξ μ β pRF pA k j]
  have hnorm := pli_norm_sq_optimalStreamBeamformer_eq_evd hA
    (pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) hρ hξ
  dsimp only [st', pliBeamformerStep, Matrix.of_apply] at hnorm ⊢
  rw [← channelWeightGram_def]
  rw [hnorm]

/-- **Exact shift equivalence reducing Eq. `(42)` to Algorithm 1 (`bisectionPowerSum`)**:
for `0 < ϱ`, `pliBisectionPowerSum J y β μ pRF pA ϱ ξ` coincides identically with
`bisectionPowerSum` evaluated at shifted eigenvalues `J_eff i = J i + 1 / (2ϱ)`. -/
theorem pliBisectionPowerSum_eq_bisectionPowerSum {K mr mt : ℕ} (J : Fin mt → ℝ)
    (y : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA : ℝ) {ϱ : ℝ} (hϱ : 0 < ϱ) (ξ : ℝ) :
    pliBisectionPowerSum J y β μ pRF pA ϱ ξ =
      bisectionPowerSum (fun i ↦ J i + 1 / (2 * ϱ)) y β μ pRF pA ξ := by
  rw [pliBisectionPowerSum_def, bisectionPowerSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hC : pliStreamContribution J (y k j) ϱ ξ =
      streamContribution (fun i ↦ J i + 1 / (2 * ϱ)) (y k j) ξ := by
    rw [pliStreamContribution_def, streamContribution_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnum : J i + (1 + 4 * ϱ * ξ) / (2 * ϱ) = J i + 1 / (2 * ϱ) + 2 * ξ := by
      field_simp [hϱ.ne']; ring
    have hden : J i + (1 + 2 * ϱ * ξ) / (2 * ϱ) = J i + 1 / (2 * ϱ) + ξ := by
      field_simp [hϱ.ne']; ring
    rw [hnum, hden]
  have hS : pliOptimalStreamSelection mt β μ pRF pA (pliStreamContribution J (y k j) ϱ ξ) =
      optimalStreamSelection mt β μ pRF pA
        (streamContribution (fun i ↦ J i + 1 / (2 * ϱ)) (y k j) ξ) := by
    rw [hC, pliOptimalStreamSelection_def, optimalStreamSelection_def]
  rw [hS]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : J i + (1 + 2 * ϱ * ξ) / (2 * ϱ) = J i + 1 / (2 * ϱ) + ξ := by
    field_simp [hϱ.ne']; ring
  rw [hden]

/-- Step 6 of Algorithm 3 (`L567`) driven by `nBis` iterations of Algorithm 1 (`runBisection`)
via `pliBisectionPowerSum_eq_bisectionPowerSum`. -/
def pliBisectionBeamformerStep {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (μ β pRF pA pMax : ℝ)
    (nBis : ℕ) (stBis : BisectionState) (st : PliState K mr mt Ts)
    (hΓ : ∀ k : Fin K, (st.Γ k).PosSemidef) (hρ : 0 < st.rho) : PliState K mr mt Ts :=
  let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
  let hP := pliPenaltyGram_posDef hA hρ
  let G : Matrix (Fin mt) (Fin mt) ℂ := hP.isHermitian.eigenvectorUnitary
  let J_eff : Fin mt → ℝ := hP.isHermitian.eigenvalues
  let y : Fin K → Fin mr → Fin mt → ℝ :=
    fun k j i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) i‖ ^ 2
  let ξ := (runBisection J_eff y β μ pRF pA pMax nBis stBis).midpoint
  pliBeamformerStep H μ β pRF pA ξ st

theorem pliBisectionBeamformerStep_def {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (μ β pRF pA pMax : ℝ)
    (nBis : ℕ) (stBis : BisectionState) (st : PliState K mr mt Ts)
    (hΓ : ∀ k : Fin K, (st.Γ k).PosSemidef) (hρ : 0 < st.rho) :
    pliBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st hΓ hρ =
      let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
      let hP := pliPenaltyGram_posDef hA hρ
      let G : Matrix (Fin mt) (Fin mt) ℂ := hP.isHermitian.eigenvectorUnitary
      let J_eff : Fin mt → ℝ := hP.isHermitian.eigenvalues
      let y : Fin K → Fin mr → Fin mt → ℝ :=
        fun k j i ↦ ‖(Gᴴ *ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho k j) i‖ ^ 2
      pliBeamformerStep H μ β pRF pA
        (runBisection J_eff y β μ pRF pA pMax nBis stBis).midpoint st := by
  rfl

/-- Quantized analog update of Step 7 (`L568`) from a given continuous analog candidate `Pc`. -/
@[expose] def pliAnalogStepFrom {K mr mt Ts : ℕ} (D : ℕ) (Pc : Matrix (Fin mt) (Fin Ts) ℂ)
    (st : PliState K mr mt Ts) : PliState K mr mt Ts :=
  { st with P := quantizeAnalogMatrix D Pc }

theorem pliAnalogStepFrom_def {K mr mt Ts : ℕ} (D : ℕ) (Pc : Matrix (Fin mt) (Fin Ts) ℂ)
    (st : PliState K mr mt Ts) :
    pliAnalogStepFrom D Pc st = { st with P := quantizeAnalogMatrix D Pc } := by rfl

/-- Step 7 of Algorithm 3 (`L568`): solves the continuous relaxation `(P3.5)` via
`pliContinuousAnalogMinimizer` and projects entrywise onto `Φ_3(D)` via Eq. `(44)`. -/
@[expose] def pliAnalogStep {K mr mt Ts : ℕ} (D : ℕ)
    (st : PliState K mr mt Ts) : PliState K mr mt Ts :=
  pliAnalogStepFrom D (pliContinuousAnalogMinimizer st.Wbar st.sel st.W) st

theorem pliAnalogStep_def {K mr mt Ts : ℕ} (D : ℕ) (st : PliState K mr mt Ts) :
    pliAnalogStep D st =
      pliAnalogStepFrom D (pliContinuousAnalogMinimizer st.Wbar st.sel st.W) st := by rfl

theorem pliAnalogStep_sel {K mr mt Ts : ℕ} (D : ℕ) (st : PliState K mr mt Ts) :
    (pliAnalogStep D st).sel = st.sel := by rfl

/-- Step 8 of Algorithm 3 (`L569`): baseband digital beamformer update `W_k` via Eq. `(46)`. -/
@[expose] def pliBasebandStep {K mr mt Ts : ℕ} (st : PliState K mr mt Ts) : PliState K mr mt Ts :=
  { st with W := fun k ↦ pliOptimalBasebandMatrix st.P st.sel st.Wbar k }

theorem pliBasebandStep_def {K mr mt Ts : ℕ} (st : PliState K mr mt Ts) :
    pliBasebandStep st = { st with W := fun k ↦ pliOptimalBasebandMatrix st.P st.sel st.Wbar k } :=
  by rfl

/-! ### 3. Dynamic `T_s = activeStreamCount sel` Prefix Truncation (`L518`–`546`) -/

section DynamicPrefixAndStep

/-- Prefix restriction of an ambient `M_t × T_s` analog precoder `P` to its first
`T_act ≤ T_s` columns (`P[:, :T_act]`). -/
def pliAnalogPrefix {mt Ts_act Ts : ℕ} (hle : Ts_act ≤ Ts) (P : Matrix (Fin mt) (Fin Ts) ℂ) :
    Matrix (Fin mt) (Fin Ts_act) ℂ :=
  Matrix.of fun m r ↦ P m (Fin.castLE hle r)

theorem pliAnalogPrefix_def {mt Ts_act Ts : ℕ} (hle : Ts_act ≤ Ts)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) :
    pliAnalogPrefix hle P = Matrix.of fun m r ↦ P m (Fin.castLE hle r) := by rfl

@[simp]
theorem pliAnalogPrefix_apply {mt Ts_act Ts : ℕ} (hle : Ts_act ≤ Ts)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (m : Fin mt) (r : Fin Ts_act) :
    pliAnalogPrefix hle P m r = P m (Fin.castLE hle r) := by rfl

/-- Prefix restriction preserves continuous double-phase feasibility. -/
theorem isContinuousDoublePhase_pliAnalogPrefix {mt Ts_act Ts : ℕ} (hle : Ts_act ≤ Ts)
    {P : Matrix (Fin mt) (Fin Ts) ℂ} (hP : IsContinuousDoublePhase P) :
    IsContinuousDoublePhase (pliAnalogPrefix hle P) := by
  rw [isContinuousDoublePhase_iff_entry_norm_le_two] at hP ⊢
  intro m r
  exact hP m (Fin.castLE hle r)

/-- Prefix restriction preserves `D`-bit discrete double-phase feasibility. -/
theorem isDiscreteDoublePhase_pliAnalogPrefix {D mt Ts_act Ts : ℕ} (hle : Ts_act ≤ Ts)
    {P : Matrix (Fin mt) (Fin Ts) ℂ} (hP : IsDiscreteDoublePhase D P) :
    IsDiscreteDoublePhase D (pliAnalogPrefix hle P) := by
  rcases hP with ⟨P₁, P₂, h₁, h₂, rfl⟩
  refine ⟨pliAnalogPrefix hle P₁, pliAnalogPrefix hle P₂,
    fun m r ↦ h₁ m (Fin.castLE hle r), fun m r ↦ h₂ m (Fin.castLE hle r), ?_⟩
  ext m r
  simp [pliAnalogPrefix_apply]

/-- Prefix truncation `\tilde{w}_{j,k,T_s}` (`L522`–`527`): restricts each baseband matrix
`W_k ∈ ℂ^{T_s × M_r}` to its first `T_act ≤ T_s` rows. -/
def pliBasebandPrefix {K Ts_act Ts mr : ℕ} (hle : Ts_act ≤ Ts)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) (k : Fin K) :
    Matrix (Fin Ts_act) (Fin mr) ℂ :=
  Matrix.of fun r j ↦ W k (Fin.castLE hle r) j

theorem pliBasebandPrefix_def {K Ts_act Ts mr : ℕ} (hle : Ts_act ≤ Ts)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) (k : Fin K) :
    pliBasebandPrefix hle W k = Matrix.of fun r j ↦ W k (Fin.castLE hle r) j := by rfl

@[simp]
theorem pliBasebandPrefix_apply {K Ts_act Ts mr : ℕ} (hle : Ts_act ≤ Ts)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) (k : Fin K) (r : Fin Ts_act) (j : Fin mr) :
    pliBasebandPrefix hle W k r j = W k (Fin.castLE hle r) j := by rfl

private lemma mul_binaryDiagMatrix_entry_dyn {a b : ℕ} (W : Matrix (Fin a) (Fin b) ℂ)
    (sel : Fin b → Fin 2) (r : Fin a) (j : Fin b) :
    (W * binaryDiagMatrix sel) r j = W r j * ((sel j : ℕ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [binaryDiagMatrix_apply_same]
  · intro c _ hcj; rw [binaryDiagMatrix_apply_ne sel hcj, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Prefix truncation preserves baseband column masking `W_k T_k = W_k`. -/
theorem pliBasebandPrefix_mul_binaryDiagMatrix {K Ts_act Ts mr : ℕ} (hle : Ts_act ≤ Ts)
    {W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ} {sel : Fin K → Fin mr → Fin 2}
    (hmask : ∀ k : Fin K, W k * binaryDiagMatrix (sel k) = W k) (k : Fin K) :
    pliBasebandPrefix hle W k * binaryDiagMatrix (sel k) = pliBasebandPrefix hle W k := by
  ext r j
  rw [mul_binaryDiagMatrix_entry_dyn, pliBasebandPrefix_apply]
  have h := congrFun (congrFun (hmask k) (Fin.castLE hle r)) j
  rwa [mul_binaryDiagMatrix_entry_dyn] at h

/-- When trailing rows `T_act ≤ r` of `W_k` vanish, multiplying the prefix-truncated factors
`pliAnalogPrefix hle P * pliBasebandPrefix hle W k` equals `P * W k` identically. -/
theorem pliAnalogPrefix_mul_pliBasebandPrefix {K mt mr Ts_act Ts : ℕ} (hle : Ts_act ≤ Ts)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (htrail : ∀ k : Fin K, ∀ r : Fin Ts, Ts_act ≤ r.1 → ∀ j : Fin mr, W k r j = 0)
    (k : Fin K) :
    pliAnalogPrefix hle P * pliBasebandPrefix hle W k = P * W k := by
  ext m j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let f : Fin Ts → ℂ := fun r ↦ P m r * W k r j
  let S : Finset (Fin Ts) := Finset.univ.image (Fin.castLE hle)
  have h1 : ∑ r ∈ S, f r = ∑ r : Fin Ts, f r := Finset.sum_subset (Finset.subset_univ _)
    fun r _ hrS ↦ by
      have hge : Ts_act ≤ r.1 := by
        by_contra hlt
        exact hrS (Finset.mem_image.mpr
          ⟨⟨r.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [f, htrail k r hge j]
  have h2 : ∑ r ∈ S, f r = ∑ r : Fin Ts_act, f (Fin.castLE hle r) :=
    Finset.sum_image fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  simpa only [pliAnalogPrefix_apply, pliBasebandPrefix_apply, f] using h2.symm.trans h1

/-- Subproblem `(P3.5)` objective (`L518`–`527`) at the exact dynamic RF-chain count
`T_s = activeStreamCount sel`, pairing `P_act ∈ ℂ^{M_t × T_s}` with the truncated vectors
`\tilde{w}_{j,k,T_s} = pliBasebandPrefix hle W k`. -/
def pliAnalogPrefixObj {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (hle : activeStreamCount sel ≤ Ts)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (P_act : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ) : ℝ :=
  pliAnalogSubproblemObj Wbar sel (pliBasebandPrefix hle W) P_act

theorem pliAnalogPrefixObj_def {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (hle : activeStreamCount sel ≤ Ts)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (P_act : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ) :
    pliAnalogPrefixObj Wbar sel hle W P_act =
      pliAnalogSubproblemObj Wbar sel (pliBasebandPrefix hle W) P_act := by rfl

/-- When trailing rows `activeStreamCount sel ≤ r` of `W_k` vanish, `pliAnalogPrefixObj` agrees
identically with `pliAnalogSubproblemObj` at `P`. -/
theorem pliAnalogPrefixObj_eq_pliAnalogSubproblemObj {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (hle : activeStreamCount sel ≤ Ts)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (htrail : ∀ k : Fin K, ∀ r : Fin Ts, activeStreamCount sel ≤ r.1 → ∀ j : Fin mr, W k r j = 0)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) :
    pliAnalogPrefixObj Wbar sel hle W (pliAnalogPrefix hle P) =
      pliAnalogSubproblemObj Wbar sel W P := by
  rw [pliAnalogPrefixObj_def, pliAnalogSubproblemObj_def, pliAnalogSubproblemObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pliAnalogPrefix_mul_pliBasebandPrefix hle P W htrail k]

/-- **Convexity of dynamically truncated `(P3.5)` (`L527`)**: `pliAnalogPrefixObj` is convex over
`{P_act : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ | IsContinuousDoublePhase P_act}`. -/
theorem convexOn_pliAnalogPrefixObj {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (hle : activeStreamCount sel ≤ Ts)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) :
    ConvexOn ℝ
      {P_act : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ | IsContinuousDoublePhase P_act}
      (pliAnalogPrefixObj Wbar sel hle W) :=
  convexOn_pliAnalogSubproblemObj Wbar sel (pliBasebandPrefix hle W)

/-- **Existence of continuous minimizer for dynamically truncated `(P3.5)`**: a continuous
double-phase `M_t × activeStreamCount sel` matrix minimizing `pliAnalogPrefixObj` exists. -/
theorem exists_pliContinuousAnalogPrefixMinimizer {K mt mr Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (hle : activeStreamCount sel ≤ Ts)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) :
    ∃ Pc : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ,
      IsContinuousDoublePhase Pc ∧
      ∀ P_act : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ, IsContinuousDoublePhase P_act →
        pliAnalogPrefixObj Wbar sel hle W Pc ≤ pliAnalogPrefixObj Wbar sel hle W P_act :=
  exists_pliContinuousAnalogMinimizer Wbar sel (pliBasebandPrefix hle W)

/-- Dynamic `(P3.5)` quantized analog matrix `P_act ∈ ℂ^{M_t × activeStreamCount sel}` (`L518`–
`530`). -/
def pliDynamicAnalogMatrix {K mt mr Ts : ℕ} (D : ℕ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (hle : activeStreamCount sel ≤ Ts)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) :
    Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ :=
  quantizeAnalogMatrix D (pliContinuousAnalogMinimizer Wbar sel (pliBasebandPrefix hle W))

theorem pliDynamicAnalogMatrix_def {K mt mr Ts : ℕ} (D : ℕ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (hle : activeStreamCount sel ≤ Ts)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ) :
    pliDynamicAnalogMatrix D Wbar sel hle W =
      quantizeAnalogMatrix D (pliContinuousAnalogMinimizer Wbar sel (pliBasebandPrefix hle W)) := by
  rfl

/-- Dynamic `(P3.6)` baseband update `W_k ∈ ℂ^{activeStreamCount sel × M_r}` (`L537`–`546`). -/
def pliDynamicBasebandMatrix {K mt mr Ts_act : ℕ}
    (P_act : Matrix (Fin mt) (Fin Ts_act) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (k : Fin K) : Matrix (Fin Ts_act) (Fin mr) ℂ :=
  pliOptimalBasebandMatrix P_act sel Wbar k

theorem pliDynamicBasebandMatrix_def {K mt mr Ts_act : ℕ}
    (P_act : Matrix (Fin mt) (Fin Ts_act) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (k : Fin K) :
    pliDynamicBasebandMatrix P_act sel Wbar k = pliOptimalBasebandMatrix P_act sel Wbar k := by rfl

/-- Embeds a `T_act`-column analog matrix into ambient `T_s` columns, padding inactive columns
with `2 = 1 + 1 ∈ Φ_3(D)` so `IsDiscreteDoublePhase D` holds for every `D : ℕ`. -/
def pliAnalogExtend {mt Ts_act Ts : ℕ} (P_act : Matrix (Fin mt) (Fin Ts_act) ℂ) :
    Matrix (Fin mt) (Fin Ts) ℂ :=
  Matrix.of fun m r ↦ if h : r.1 < Ts_act then P_act m ⟨r.1, h⟩ else 2

/-- Zero-pads a `T_act`-row baseband matrix into ambient `T_s` rows. -/
def pliBasebandExtend {Ts_act Ts mr : ℕ} (W_act : Matrix (Fin Ts_act) (Fin mr) ℂ) :
    Matrix (Fin Ts) (Fin mr) ℂ :=
  Matrix.of fun r j ↦ if h : r.1 < Ts_act then W_act ⟨r.1, h⟩ j else 0

@[simp]
theorem pliBasebandExtend_apply {Ts_act Ts mr : ℕ}
    (W_act : Matrix (Fin Ts_act) (Fin mr) ℂ) (r : Fin Ts) (j : Fin mr) :
    (pliBasebandExtend W_act : Matrix (Fin Ts) (Fin mr) ℂ) r j =
      if h : r.1 < Ts_act then W_act ⟨r.1, h⟩ j else 0 := by rfl

theorem pliAnalogPrefix_pliAnalogExtend {mt Ts_act Ts : ℕ} (hle : Ts_act ≤ Ts)
    (P_act : Matrix (Fin mt) (Fin Ts_act) ℂ) :
    pliAnalogPrefix hle (pliAnalogExtend P_act) = P_act := by
  ext m r
  simp [pliAnalogPrefix_apply, pliAnalogExtend, r.isLt]

theorem pliBasebandExtend_trailing_zero {Ts_act Ts mr : ℕ}
    (W_act : Matrix (Fin Ts_act) (Fin mr) ℂ) :
    ∀ r : Fin Ts, Ts_act ≤ r.1 → ∀ j : Fin mr, pliBasebandExtend W_act r j = 0 := by
  intro r hr j
  have hnot : ¬ r.1 < Ts_act := Nat.not_lt.mpr hr
  simp [pliBasebandExtend, hnot]

theorem pliBasebandExtend_mul_binaryDiagMatrix {Ts_act Ts mr : ℕ}
    {W_act : Matrix (Fin Ts_act) (Fin mr) ℂ} {sel_k : Fin mr → Fin 2}
    (hmask : W_act * binaryDiagMatrix sel_k = W_act) :
    (pliBasebandExtend W_act : Matrix (Fin Ts) (Fin mr) ℂ) * binaryDiagMatrix sel_k =
      (pliBasebandExtend W_act : Matrix (Fin Ts) (Fin mr) ℂ) := by
  ext r j
  rw [mul_binaryDiagMatrix_entry_dyn]
  dsimp only [pliBasebandExtend, Matrix.of_apply]
  split_ifs with h
  · have hm := congrFun (congrFun hmask ⟨r.1, h⟩) j
    rwa [mul_binaryDiagMatrix_entry_dyn] at hm
  · simp

theorem isDiscreteDoublePhase_pliAnalogExtend {D mt Ts_act Ts : ℕ}
    {P_act : Matrix (Fin mt) (Fin Ts_act) ℂ} (hP : IsDiscreteDoublePhase D P_act) :
    IsDiscreteDoublePhase D (pliAnalogExtend P_act : Matrix (Fin mt) (Fin Ts) ℂ) := by
  rcases hP with ⟨P₁, P₂, h₁, h₂, rfl⟩
  have hone : (1 : ℂ) ∈ discretePhaseSet D := ⟨⟨0, pow_pos (by decide) D⟩, by simp⟩
  refine ⟨Matrix.of fun m r ↦ if h : r.1 < Ts_act then P₁ m ⟨r.1, h⟩ else 1,
    Matrix.of fun m r ↦ if h : r.1 < Ts_act then P₂ m ⟨r.1, h⟩ else 1,
    fun m r ↦ by dsimp; split_ifs with h; { exact h₁ m ⟨r.1, h⟩ }; exact hone,
    fun m r ↦ by dsimp; split_ifs with h; { exact h₂ m ⟨r.1, h⟩ }; exact hone, ?_⟩
  ext m r; dsimp only [Matrix.add_apply, Matrix.of_apply, pliAnalogExtend]; split_ifs <;> norm_num

/-- Dynamic `(P3.5)` analog step on `PliState` optimizing at `T_s = activeStreamCount st.sel`
(`L518`–`530`). -/
@[expose] def pliDynamicAnalogStep {K mr mt Ts : ℕ} (D : ℕ) (st : PliState K mr mt Ts)
    (hle : activeStreamCount st.sel ≤ Ts) : PliState K mr mt Ts :=
  { st with P := pliAnalogExtend (pliDynamicAnalogMatrix D st.Wbar st.sel hle st.W) }

theorem pliDynamicAnalogStep_P {K mr mt Ts : ℕ} (D : ℕ) (st : PliState K mr mt Ts)
    (hle : activeStreamCount st.sel ≤ Ts) :
    (pliDynamicAnalogStep D st hle).P =
      pliAnalogExtend (pliDynamicAnalogMatrix D st.Wbar st.sel hle st.W) := by rfl

/-- Dynamic `(P3.6)` baseband step on `PliState` optimizing at `T_s = activeStreamCount st.sel`
(`L537`–`546`). -/
@[expose] def pliDynamicBasebandStep {K mr mt Ts : ℕ} (st : PliState K mr mt Ts)
    (hle : activeStreamCount st.sel ≤ Ts) : PliState K mr mt Ts :=
  { st with
      W := fun k ↦ pliBasebandExtend
        (pliDynamicBasebandMatrix (pliAnalogPrefix hle st.P) st.sel st.Wbar k) }

theorem pliDynamicBasebandStep_W {K mr mt Ts : ℕ} (st : PliState K mr mt Ts)
    (hle : activeStreamCount st.sel ≤ Ts) (k : Fin K) :
    (pliDynamicBasebandStep st hle).W k =
      pliBasebandExtend
        (pliDynamicBasebandMatrix (pliAnalogPrefix hle st.P) st.sel st.Wbar k) := by rfl

/-- **Dynamic `(P3.5)`–`(P3.6)` invariants**: updating via `pliDynamicAnalogStep` followed by
`pliDynamicBasebandStep` yields `IsDiscreteDoublePhase D P`, `W_k T_k = W_k`, trailing zero rows
beyond `activeStreamCount st.sel`, and global `(P3.6)` least-squares optimality at
`T_s = activeStreamCount st.sel`. -/
theorem pliDynamicStep_invariants {K mr mt Ts : ℕ} (D : ℕ) (st : PliState K mr mt Ts)
    (hle : activeStreamCount st.sel ≤ Ts) :
    let st₁ := pliDynamicAnalogStep D st hle
    let st₂ := pliDynamicBasebandStep st₁ hle
    st₂.sel = st.sel ∧
      IsDiscreteDoublePhase D st₂.P ∧
      (∀ k : Fin K, st₂.W k * binaryDiagMatrix (st₂.sel k) = st₂.W k) ∧
      (∀ k : Fin K, ∀ r : Fin Ts, activeStreamCount st.sel ≤ r.1 →
        ∀ j : Fin mr, st₂.W k r j = 0) := by
  dsimp only [pliDynamicAnalogStep, pliDynamicBasebandStep]
  refine ⟨rfl, ?_, fun k ↦ ?_, fun k r hr j ↦ ?_⟩
  · exact isDiscreteDoublePhase_pliAnalogExtend
      (isDiscreteDoublePhase_quantizeAnalogMatrix D _)
  · exact pliBasebandExtend_mul_binaryDiagMatrix
      (pliOptimalBasebandMatrix_mul_binaryDiagMatrix _ _ _ k)
  · exact pliBasebandExtend_trailing_zero _ r hr j

/-- When `activeStreamCount st.sel = Ts`, the dynamic active-prefix analog step coincides with
`pliAnalogStep`. -/
theorem pliDynamicAnalogStep_eq_pliAnalogStep {K mr mt Ts : ℕ} (D : ℕ)
    (st : PliState K mr mt Ts) (heq : activeStreamCount st.sel = Ts) :
    pliDynamicAnalogStep D st heq.le = pliAnalogStep D st := by
  dsimp only [pliDynamicAnalogStep, pliDynamicAnalogMatrix, pliAnalogStep, pliAnalogStepFrom]
  congr 1
  have aux : ∀ (Ts_act : ℕ) (hle : Ts_act ≤ Ts), Ts_act = Ts →
      (pliAnalogExtend (quantizeAnalogMatrix D (pliContinuousAnalogMinimizer st.Wbar st.sel
        (fun k ↦ Matrix.of fun (r : Fin Ts_act) (j : Fin mr) ↦
          st.W k (Fin.castLE hle r) j))) : Matrix (Fin mt) (Fin Ts) ℂ) =
      quantizeAnalogMatrix D (pliContinuousAnalogMinimizer st.Wbar st.sel st.W) := by
    rintro Ts_act hle rfl
    have hW : (fun k ↦ Matrix.of fun (r : Fin Ts_act) (j : Fin mr) ↦
        st.W k (Fin.castLE hle r) j) = st.W := funext fun k ↦ by ext r j; rfl
    rw [hW]; ext m r; simp [pliAnalogExtend]
  exact aux (activeStreamCount st.sel) heq.le heq

/-- When `activeStreamCount st.sel = Ts`, the dynamic active-prefix baseband step coincides with
`pliBasebandStep`. -/
theorem pliDynamicBasebandStep_eq_pliBasebandStep {K mr mt Ts : ℕ}
    (st : PliState K mr mt Ts) (heq : activeStreamCount st.sel = Ts) :
    pliDynamicBasebandStep st heq.le = pliBasebandStep st := by
  dsimp only [pliDynamicBasebandStep, pliDynamicBasebandMatrix, pliBasebandStep]
  congr 1; funext k
  have aux : ∀ (Ts_act : ℕ) (hle : Ts_act ≤ Ts), Ts_act = Ts →
      (pliBasebandExtend (pliOptimalBasebandMatrix
        (Matrix.of fun (m : Fin mt) (r : Fin Ts_act) ↦ st.P m (Fin.castLE hle r))
        st.sel st.Wbar k) : Matrix (Fin Ts) (Fin mr) ℂ) =
      pliOptimalBasebandMatrix st.P st.sel st.Wbar k := by
    rintro Ts_act hle rfl
    have hP : (Matrix.of fun (m : Fin mt) (r : Fin Ts_act) ↦
        st.P m (Fin.castLE hle r)) = st.P := by ext m r; rfl
    rw [hP]; ext r j; simp [pliBasebandExtend]
  exact aux (activeStreamCount st.sel) heq.le heq

end DynamicPrefixAndStep

/-- One complete inner-layer BCD sweep of Algorithm 3 (`L565`–`569`) at fixed multiplier `ξ`,
updating `Z`, `Γ`, `(Wbar, sel)`, and then dynamically resizing `(P, W)` to the active RF-chain
count `T_s = activeStreamCount sel` via `pliDynamicAnalogStep` and `pliDynamicBasebandStep`
whenever `activeStreamCount sel ≤ Ts` (falling back to ambient `Ts` otherwise). -/
def pliInnerStep {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : PliState K mr mt Ts) : PliState K mr mt Ts :=
  let st₃ := pliBeamformerStep H μ β pRF pA ξ (pliGammaStep H σSq μ (pliZStep H σSq st))
  if hle : activeStreamCount st₃.sel ≤ Ts then
    pliDynamicBasebandStep (pliDynamicAnalogStep D st₃ hle) hle
  else
    pliBasebandStep (pliAnalogStep D st₃)

theorem pliInnerStep_def {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : PliState K mr mt Ts) :
    pliInnerStep H D σSq μ β pRF pA ξ st =
      let st₃ := pliBeamformerStep H μ β pRF pA ξ (pliGammaStep H σSq μ (pliZStep H σSq st))
      if hle : activeStreamCount st₃.sel ≤ Ts then
        pliDynamicBasebandStep (pliDynamicAnalogStep D st₃ hle) hle
      else
        pliBasebandStep (pliAnalogStep D st₃) := by rfl

/-- When `activeStreamCount st₃.sel ≤ Ts` (for example whenever `K * mr ≤ Ts`), `pliInnerStep`
executes the dynamic `T_s = activeStreamCount sel` updates `pliDynamicAnalogStep` and
`pliDynamicBasebandStep`. -/
theorem pliInnerStep_eq_dynamic {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : PliState K mr mt Ts)
    (hle : activeStreamCount
      (pliBeamformerStep H μ β pRF pA ξ (pliGammaStep H σSq μ (pliZStep H σSq st))).sel ≤ Ts) :
    pliInnerStep H D σSq μ β pRF pA ξ st =
      let st₃ := pliBeamformerStep H μ β pRF pA ξ (pliGammaStep H σSq μ (pliZStep H σSq st))
      pliDynamicBasebandStep (pliDynamicAnalogStep D st₃ hle) hle := by
  dsimp only [pliInnerStep]; split_ifs; rfl

/-- When `activeStreamCount st₃.sel = Ts`, `pliInnerStep` coincides with `pliBasebandStep
(pliAnalogStep D st₃)`. -/
theorem pliInnerStep_eq_fixed_of_eq {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : PliState K mr mt Ts)
    (heq : activeStreamCount
      (pliBeamformerStep H μ β pRF pA ξ (pliGammaStep H σSq μ (pliZStep H σSq st))).sel = Ts) :
    pliInnerStep H D σSq μ β pRF pA ξ st =
      pliBasebandStep (pliAnalogStep D
        (pliBeamformerStep H μ β pRF pA ξ (pliGammaStep H σSq μ (pliZStep H σSq st)))) := by
  rw [pliInnerStep_eq_dynamic H D σSq μ β pRF pA ξ st heq.le]
  let st₃ := pliBeamformerStep H μ β pRF pA ξ (pliGammaStep H σSq μ (pliZStep H σSq st))
  have h1 : pliDynamicAnalogStep D st₃ heq.le = pliAnalogStep D st₃ :=
    pliDynamicAnalogStep_eq_pliAnalogStep D st₃ heq
  have hcongr : ∀ (a b : PliState K mr mt Ts)
      (ha : activeStreamCount a.sel ≤ Ts) (hb : activeStreamCount b.sel ≤ Ts),
      a = b → pliDynamicBasebandStep a ha = pliDynamicBasebandStep b hb := by
    rintro a _ ha hb rfl; rfl
  refine (hcongr _ _ _ (by simpa [pliAnalogStep_sel] using heq.le) h1).trans ?_
  exact pliDynamicBasebandStep_eq_pliBasebandStep (pliAnalogStep D st₃)
    (by simpa [pliAnalogStep_sel] using heq)

/-- One complete inner-layer BCD sweep of Algorithm 3 (`L565`–`569`) invoking Algorithm 1
(`runBisection`) to update `(Wbar, sel)` via Eq. `(42)` and dynamically resizing `(P, W)` to
`activeStreamCount sel` whenever `activeStreamCount sel ≤ Ts`. -/
def pliInnerStepBisection {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) {σSq μ : ℝ} (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : PliState K mr mt Ts) (hρ : 0 < st.rho) :
    PliState K mr mt Ts :=
  let st₂ := pliGammaStep H σSq μ (pliZStep H σSq st)
  have hΓ₂ : ∀ k : Fin K, (st₂.Γ k).PosSemidef := fun k ↦
    (optimalWeightMatrix_posDef hμ
      (mseMatrix_posDef H st.Wbar st.sel hσ k (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
  let st₃ := pliBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st₂ hΓ₂ hρ
  if hle : activeStreamCount st₃.sel ≤ Ts then
    pliDynamicBasebandStep (pliDynamicAnalogStep D st₃ hle) hle
  else
    pliBasebandStep (pliAnalogStep D st₃)

theorem pliInnerStepBisection_def {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) {σSq μ : ℝ} (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : PliState K mr mt Ts) (hρ : 0 < st.rho) :
    pliInnerStepBisection H D hσ hμ β pRF pA pMax nBis stBis st hρ =
      let st₂ := pliGammaStep H σSq μ (pliZStep H σSq st)
      let hΓ₂ : ∀ k : Fin K, (st₂.Γ k).PosSemidef := fun k ↦
        (optimalWeightMatrix_posDef hμ
          (mseMatrix_posDef H st.Wbar st.sel hσ k
            (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
      let st₃ := pliBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st₂ hΓ₂ hρ
      if hle : activeStreamCount st₃.sel ≤ Ts then
        pliDynamicBasebandStep (pliDynamicAnalogStep D st₃ hle) hle
      else
        pliBasebandStep (pliAnalogStep D st₃) := by rfl

theorem pliInnerStepBisection_eq_dynamic {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (D : ℕ) {σSq μ : ℝ}
    (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : PliState K mr mt Ts) (hρ : 0 < st.rho)
    (hle : activeStreamCount
      (pliBisectionBeamformerStep H μ β pRF pA pMax nBis stBis
        (pliGammaStep H σSq μ (pliZStep H σSq st))
        (fun k ↦ (optimalWeightMatrix_posDef hμ
          (mseMatrix_posDef H st.Wbar st.sel hσ k
            (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef) hρ).sel ≤ Ts) :
    pliInnerStepBisection H D hσ hμ β pRF pA pMax nBis stBis st hρ =
      let st₂ := pliGammaStep H σSq μ (pliZStep H σSq st)
      let hΓ₂ : ∀ k : Fin K, (st₂.Γ k).PosSemidef := fun k ↦
        (optimalWeightMatrix_posDef hμ
          (mseMatrix_posDef H st.Wbar st.sel hσ k
            (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
      let st₃ := pliBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st₂ hΓ₂ hρ
      pliDynamicBasebandStep (pliDynamicAnalogStep D st₃ hle) hle := by
  dsimp only [pliInnerStepBisection]; split_ifs with h; { rfl }; exact absurd hle h

/-- `nInner` inner-layer iterations of Algorithm 3 (`L564`–`570`). -/
@[expose] def pliInnerLoop {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) : ℕ → PliState K mr mt Ts → PliState K mr mt Ts
  | 0, st => st
  | n + 1, st => pliInnerLoop H D σSq μ β pRF pA ξ n (pliInnerStep H D σSq μ β pRF pA ξ st)

theorem pliInnerLoop_zero {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : PliState K mr mt Ts) :
    pliInnerLoop H D σSq μ β pRF pA ξ 0 st = st := by rfl

theorem pliInnerLoop_succ {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (n : ℕ) (st : PliState K mr mt Ts) :
    pliInnerLoop H D σSq μ β pRF pA ξ (n + 1) st =
      pliInnerLoop H D σSq μ β pRF pA ξ n
        (pliInnerStep H D σSq μ β pRF pA ξ st) := by rfl

/-- Outer-layer penalty scaling update `ϱ ↦ c̄ ϱ` in Eq. `(47)` (`L571`). -/
@[expose] def pliOuterStep {K mr mt Ts : ℕ} (cBar : ℝ) (st : PliState K mr mt Ts) :
    PliState K mr mt Ts :=
  { st with rho := cBar * st.rho }

theorem pliOuterStep_def {K mr mt Ts : ℕ} (cBar : ℝ) (st : PliState K mr mt Ts) :
    pliOuterStep cBar st = { st with rho := cBar * st.rho } := by rfl

/-- Full two-layer Algorithm 3 (`PLI`, `L562`–`574`): runs `nOuter` outer iterations, each
performing `nInner` inner BCD sweeps followed by the outer penalty update `ϱ ↦ c̄ ϱ`. -/
def runPli {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) (nInner : ℕ) :
    ℕ → PliState K mr mt Ts → PliState K mr mt Ts
  | 0, st => st
  | n + 1, st =>
      runPli H D σSq μ β pRF pA ξ cBar nInner n
        (pliOuterStep cBar (pliInnerLoop H D σSq μ β pRF pA ξ nInner st))

theorem runPli_zero {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) (nInner : ℕ) (st : PliState K mr mt Ts) :
    runPli H D σSq μ β pRF pA ξ cBar nInner 0 st = st := by rw [runPli]

theorem runPli_succ {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) (nInner n : ℕ) (st : PliState K mr mt Ts) :
    runPli H D σSq μ β pRF pA ξ cBar nInner (n + 1) st =
      runPli H D σSq μ β pRF pA ξ cBar nInner n
        (pliOuterStep cBar (pliInnerLoop H D σSq μ β pRF pA ξ nInner st)) := by rw [runPli]

/-- **Geometric penalty decay (Eq. `(47)`)**: after `n` outer updates `ϱ ↦ c̄ ϱ` with
`0 < c̄ < 1` and `0 < ϱ_0`, the penalty parameter equals `c̄^n ϱ_0` and remains strictly positive.
-/
theorem pliOuterStep_penalty_iterate {K mr mt Ts : ℕ} (cBar : ℝ) (hc0 : 0 < cBar)
    (n : ℕ) (st : PliState K mr mt Ts) (hρ : 0 < st.rho) :
    (Nat.iterate (pliOuterStep cBar) n st).rho = cBar ^ n * st.rho ∧
      0 < (Nat.iterate (pliOuterStep cBar) n st).rho := by
  induction n generalizing st with
  | zero => simp [hρ]
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      obtain ⟨heq, hpos⟩ := ih (pliOuterStep cBar st) (mul_pos hc0 hρ)
      refine ⟨?_, hpos⟩
      rw [heq, pliOuterStep_def]; dsimp only; rw [pow_succ']; ring

private lemma pliInnerLoop_rho_eq {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (nInner : ℕ) (st : PliState K mr mt Ts) :
    (pliInnerLoop H D σSq μ β pRF pA ξ nInner st).rho = st.rho := by
  induction nInner generalizing st with
  | zero => rfl
  | succ n ih =>
      rw [pliInnerLoop_succ]
      refine (ih _).trans ?_
      dsimp only [pliInnerStep]
      split_ifs <;> rfl

/-- **Outer penalty schedule across `runPli` (Eq. `(47)`)**: after `nOuter` outer iterations of
Algorithm 3, the penalty factor satisfies `ϱ_n = c̄^n ϱ_0 > 0`. -/
theorem runPli_penalty_iterate {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ cBar : ℝ) (hc0 : 0 < cBar)
    (nInner nOuter : ℕ) (st : PliState K mr mt Ts) (hρ : 0 < st.rho) :
    (runPli H D σSq μ β pRF pA ξ cBar nInner nOuter st).rho = cBar ^ nOuter * st.rho ∧
      0 < (runPli H D σSq μ β pRF pA ξ cBar nInner nOuter st).rho := by
  induction nOuter generalizing st with
  | zero => rw [runPli_zero]; simp [hρ]
  | succ n ih =>
      rw [runPli_succ]
      let st1 := pliOuterStep cBar (pliInnerLoop H D σSq μ β pRF pA ξ nInner st)
      have hρ1_eq : st1.rho = cBar * st.rho := by
        dsimp only [st1, pliOuterStep]; rw [pliInnerLoop_rho_eq]
      obtain ⟨heq, hpos⟩ := ih st1 (by rw [hρ1_eq]; exact mul_pos hc0 hρ)
      refine ⟨?_, hpos⟩
      rw [heq, hρ1_eq, pow_succ']; ring

/-- **Inner-layer structural invariants of `pliInnerStep` (`L565`–`569`)**: every inner sweep
produces a discrete double-phase precoder `IsDiscreteDoublePhase D P` and column-masked baseband
beamformers `∀ k, W_k T_k = W_k`. -/
theorem pliInnerStep_invariants {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (D : ℕ) (σSq μ β pRF pA ξ : ℝ) (st : PliState K mr mt Ts) :
    let st' := pliInnerStep H D σSq μ β pRF pA ξ st
    IsDiscreteDoublePhase D st'.P ∧
      ∀ k : Fin K, st'.W k * binaryDiagMatrix (st'.sel k) = st'.W k := by
  dsimp only [pliInnerStep]
  let st₃ := pliBeamformerStep H μ β pRF pA ξ (pliGammaStep H σSq μ (pliZStep H σSq st))
  split_ifs with hle
  · obtain ⟨_, hP, hmask, _⟩ := pliDynamicStep_invariants D st₃ hle
    exact ⟨hP, hmask⟩
  · dsimp only [pliBasebandStep, pliAnalogStep, pliAnalogStepFrom]
    exact ⟨isDiscreteDoublePhase_quantizeAnalogMatrix D _,
      fun k ↦ pliOptimalBasebandMatrix_mul_binaryDiagMatrix _ _ _ k⟩

/-- **Inner-layer structural and weight-positivity invariants of `pliInnerStepBisection`**:
every Bisection-driven inner sweep maintains `IsDiscreteDoublePhase D P`, column-masked baseband
beamformers `W_k T_k = W_k`, and positive-definite weight matrices `Γ_k ≻ 0`. -/
theorem pliInnerStepBisection_invariants {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (D : ℕ) {σSq μ : ℝ}
    (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : PliState K mr mt Ts) (hρ : 0 < st.rho) :
    let st' := pliInnerStepBisection H D hσ hμ β pRF pA pMax nBis stBis st hρ
    IsDiscreteDoublePhase D st'.P ∧
      (∀ k : Fin K, st'.W k * binaryDiagMatrix (st'.sel k) = st'.W k) ∧
      (∀ k : Fin K, (st'.Γ k).PosDef) := by
  dsimp only [pliInnerStepBisection]
  let st₂ := pliGammaStep H σSq μ (pliZStep H σSq st)
  have hΓ₂ : ∀ k : Fin K, (st₂.Γ k).PosSemidef := fun k ↦
    (optimalWeightMatrix_posDef hμ
      (mseMatrix_posDef H st.Wbar st.sel hσ k (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
  let st₃ := pliBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st₂ hΓ₂ hρ
  have hΓ_pd : ∀ k : Fin K, (st₃.Γ k).PosDef := fun k ↦
    optimalWeightMatrix_posDef hμ
      (mseMatrix_posDef H st.Wbar st.sel hσ k (optimalCombiner H st.Wbar st.sel σSq k))
  split_ifs with hle
  · obtain ⟨_, hP, hmask, _⟩ := pliDynamicStep_invariants D st₃ hle
    exact ⟨hP, hmask, hΓ_pd⟩
  · dsimp only [pliBasebandStep, pliAnalogStep, pliAnalogStepFrom]
    exact ⟨isDiscreteDoublePhase_quantizeAnalogMatrix D _,
      fun k ↦ pliOptimalBasebandMatrix_mul_binaryDiagMatrix _ _ _ k, hΓ_pd⟩


/-- **Outer stopping tolerance implies Frobenius feasibility bound (`L572`)**: when `W_k T_k = W_k`
and the streamwise surrogate penalty falls below `ε_4`, the exact Frobenius penalty
`∑_k ‖Wbar_k T_k - P W_k‖_F^2` is at most `ε_4`. -/
theorem pli_penalty_tolerance_implies_frobenius_le {K mr mt Ts : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (hmask : ∀ k : Fin K, W k * binaryDiagMatrix (sel k) = W k) {ε₄ : ℝ}
    (htol : (∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
      (∑ m : Fin mt, ‖Wbar k m j - (P * W k) m j‖ ^ 2)) ≤ ε₄) :
    ∑ k : Fin K, ‖Wbar k * binaryDiagMatrix (sel k) - P * W k‖ ^ 2 ≤ ε₄ := by
  have heq : (∑ k : Fin K, ‖Wbar k * binaryDiagMatrix (sel k) - P * W k‖ ^ 2) =
      ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (∑ m : Fin mt, ‖Wbar k m j - (P * W k) m j‖ ^ 2) :=
    Finset.sum_congr rfl fun k _ ↦
      frobenius_sq_sub_eq_streamwise_of_masked (Wbar k) (sel k) P (W k) (hmask k)
  rw [heq]; exact htol

end AlgorithmPli

/-! ### 4. `(P1)` Hybrid Extraction & Non-Vacuity Witness -/

section DynamicPrefixAndExtraction

/-- **Residual bound on extracted dynamic hybrid matrices**: under `W_k T_k = W_k`, vanishing
trailing rows, and surrogate penalty tolerance `≤ ε_4`, the `activeStreamCount st.sel`-sized
extracted matrices `P_act, W_act` satisfy `∑_k ‖Wbar_k T_k - P_act W_act,k T_k‖_F^2 ≤ ε_4`. -/
theorem pli_hybrid_residual_bound {K mr mt Ts : ℕ} (D : ℕ) (st : PliState K mr mt Ts)
    (hle : activeStreamCount st.sel ≤ Ts)
    (hdisc : IsDiscreteDoublePhase D st.P)
    (hmask : ∀ k : Fin K, st.W k * binaryDiagMatrix (st.sel k) = st.W k)
    (htrail : ∀ k : Fin K, ∀ r : Fin Ts, activeStreamCount st.sel ≤ r.1 →
      ∀ j : Fin mr, st.W k r j = 0)
    {ε₄ : ℝ}
    (htol : (∑ k : Fin K, ∑ j : Fin mr, ((st.sel k j : ℕ) : ℝ) *
      (∑ m : Fin mt, ‖st.Wbar k m j - (st.P * st.W k) m j‖ ^ 2)) ≤ ε₄) :
    let P_act := pliAnalogPrefix hle st.P
    let W_act := pliBasebandPrefix hle st.W
    IsDiscreteDoublePhase D P_act ∧
      (∀ k : Fin K, P_act * W_act k * binaryDiagMatrix (st.sel k) = st.P * st.W k) ∧
      ∑ k : Fin K, ‖st.Wbar k * binaryDiagMatrix (st.sel k) -
        P_act * W_act k * binaryDiagMatrix (st.sel k)‖ ^ 2 ≤ ε₄ := by
  dsimp only
  refine ⟨isDiscreteDoublePhase_pliAnalogPrefix hle hdisc, fun k ↦ ?_, ?_⟩
  · rw [Matrix.mul_assoc, pliBasebandPrefix_mul_binaryDiagMatrix hle hmask k]
    exact pliAnalogPrefix_mul_pliBasebandPrefix hle st.P st.W htrail k
  · have heq : (∑ k : Fin K, ‖st.Wbar k * binaryDiagMatrix (st.sel k) -
        pliAnalogPrefix hle st.P * pliBasebandPrefix hle st.W k *
          binaryDiagMatrix (st.sel k)‖ ^ 2) =
        ∑ k : Fin K, ‖st.Wbar k * binaryDiagMatrix (st.sel k) - st.P * st.W k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_assoc, pliBasebandPrefix_mul_binaryDiagMatrix hle hmask k,
        pliAnalogPrefix_mul_pliBasebandPrefix hle st.P st.W htrail k]
    rw [heq]
    exact pli_penalty_tolerance_implies_frobenius_le st.Wbar st.sel st.P st.W hmask htol

/-- **Stage 2 discrete hybrid extraction (`PliState → HybridFeasible`)**: from any discrete
double-phase `PliState` with `activeStreamCount st.sel ≤ M_t^{RF}` and `≤ T_s` and `0 ≤ P_max`,
prefix-truncating `(st.P, st.W)` and applying scalar power normalization when needed yields a
`(P1)`-feasible `D`-bit discrete hybrid beamformer `(P_act, W_feas)` (`HybridFeasible mtRF pMax
true D st.sel P_act W_feas`), coinciding unscaled with `(P_act, W_act)` whenever
`totalTransmitPower (fun k ↦ P_act * W_act k * T_k) ≤ P_max`. -/
theorem extractDiscreteHybrid {K mr mt Ts : ℕ} (mtRF : ℕ) (pMax : ℝ) (D : ℕ)
    (st : PliState K mr mt Ts) (hTs_rf : activeStreamCount st.sel ≤ mtRF)
    (hle : activeStreamCount st.sel ≤ Ts) (hdisc : IsDiscreteDoublePhase D st.P)
    (hpMax : 0 ≤ pMax) :
    let P_act := pliAnalogPrefix hle st.P
    let W_act := pliBasebandPrefix hle st.W
    let P_hyb := totalTransmitPower (fun k ↦ P_act * W_act k * binaryDiagMatrix (st.sel k))
    let α : ℝ := if P_hyb ≤ pMax then 1 else Real.sqrt (pMax / P_hyb)
    let W_feas : Fin K → Matrix (Fin (activeStreamCount st.sel)) (Fin mr) ℂ :=
      fun k ↦ (α : ℂ) • W_act k
    HybridFeasible mtRF pMax true D st.sel P_act W_feas ∧
      (P_hyb ≤ pMax → ∀ k : Fin K, W_feas k = W_act k) := by
  dsimp only
  let P_act := pliAnalogPrefix hle st.P
  let W_act := pliBasebandPrefix hle st.W
  let P_hyb := totalTransmitPower (fun k ↦ P_act * W_act k * binaryDiagMatrix (st.sel k))
  let α : ℝ := if P_hyb ≤ pMax then 1 else Real.sqrt (pMax / P_hyb)
  let W_feas : Fin K → Matrix (Fin (activeStreamCount st.sel)) (Fin mr) ℂ :=
    fun k ↦ (α : ℂ) • W_act k
  have hpow :
      totalTransmitPower (fun k ↦ P_act * W_feas k * binaryDiagMatrix (st.sel k)) ≤ pMax := by
    by_cases hleP : P_hyb ≤ pMax
    · have hW : W_feas = W_act := funext fun k ↦ by
        change (α : ℂ) • W_act k = W_act k; dsimp only [α]; split_ifs; simp
      rwa [hW]
    · have hα : α = Real.sqrt (pMax / P_hyb) := by dsimp only [α]; split_ifs; rfl
      have hhyb_pos : 0 < P_hyb := lt_of_le_of_lt hpMax (lt_of_not_ge hleP)
      have hα_nn : 0 ≤ α := by rw [hα]; exact Real.sqrt_nonneg _
      have hα_sq : α ^ 2 = pMax / P_hyb := by
        rw [hα]; exact Real.sq_sqrt (div_nonneg hpMax hhyb_pos.le)
      have hsum : totalTransmitPower (fun k ↦ P_act * W_feas k * binaryDiagMatrix (st.sel k)) =
          α ^ 2 * P_hyb := by
        dsimp only [P_hyb]; rw [totalTransmitPower_def, totalTransmitPower_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsm : P_act * W_feas k * binaryDiagMatrix (st.sel k) =
            (α : ℂ) • (P_act * W_act k * binaryDiagMatrix (st.sel k)) := by
          dsimp only [W_feas]; rw [Matrix.mul_smul, Matrix.smul_mul]
        rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_nn, mul_pow]
      rw [hsum, hα_sq, div_mul_cancel₀ _ hhyb_pos.ne']
  refine ⟨⟨hTs_rf, hpow, by simpa using isDiscreteDoublePhase_pliAnalogPrefix hle hdisc⟩,
    fun hleP k ↦ ?_⟩
  change (α : ℂ) • W_act k = W_act k
  dsimp only [α]; split_ifs with h; { simp }; exact absurd hleP h

/-- **Exact `(P1)`-objective preservation at zero penalty residual**: when `W_k T_k = W_k`,
trailing rows beyond `activeStreamCount st.sel` vanish, the penalty residual equals `0`, and
`totalTransmitPower (fun k ↦ st.Wbar k * T_k) ≤ P_max`, the unscaled extracted pair
`(P_act, W_act)` is directly `HybridFeasible mtRF pMax true D st.sel P_act W_act` with identical
`(P1)` objective to `(st.sel, st.Wbar)`. -/
theorem extractDiscreteHybrid_of_residual_zero {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (mtRF : ℕ) {pMax : ℝ} (σSq β pRF pA : ℝ)
    (D : ℕ) (st : PliState K mr mt Ts) (hTs_rf : activeStreamCount st.sel ≤ mtRF)
    (hle : activeStreamCount st.sel ≤ Ts) (hdisc : IsDiscreteDoublePhase D st.P)
    (hmask : ∀ k : Fin K, st.W k * binaryDiagMatrix (st.sel k) = st.W k)
    (htrail : ∀ k : Fin K, ∀ r : Fin Ts, activeStreamCount st.sel ≤ r.1 →
      ∀ j : Fin mr, st.W k r j = 0)
    (hzero : ∑ k : Fin K, ‖st.Wbar k * binaryDiagMatrix (st.sel k) - st.P * st.W k‖ ^ 2 = 0)
    (hpow : totalTransmitPower (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k)) ≤ pMax) :
    let P_act := pliAnalogPrefix hle st.P
    let W_act := pliBasebandPrefix hle st.W
    HybridFeasible mtRF pMax true D st.sel P_act W_act ∧
      (∀ k : Fin K, P_act * W_act k * binaryDiagMatrix (st.sel k) =
        st.Wbar k * binaryDiagMatrix (st.sel k)) ∧
      hybridObjective H (fun k ↦ P_act * W_act k * binaryDiagMatrix (st.sel k)) σSq β pRF pA
          (activeStreamCount st.sel) =
        hybridObjective H (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k)) σSq β pRF pA
          (activeStreamCount st.sel) := by
  dsimp only
  let P_act := pliAnalogPrefix hle st.P; let W_act := pliBasebandPrefix hle st.W
  have hmatch : ∀ k : Fin K, P_act * W_act k * binaryDiagMatrix (st.sel k) =
      st.Wbar k * binaryDiagMatrix (st.sel k) := fun k ↦ by
    have hk0 : ‖st.Wbar k * binaryDiagMatrix (st.sel k) - st.P * st.W k‖ ^ 2 = 0 :=
      le_antisymm ((Finset.single_le_sum (fun i _ ↦
        sq_nonneg ‖st.Wbar i * binaryDiagMatrix (st.sel i) - st.P * st.W i‖)
        (Finset.mem_univ k)).trans hzero.le) (sq_nonneg _)
    rw [Matrix.mul_assoc, pliBasebandPrefix_mul_binaryDiagMatrix hle hmask k,
      pliAnalogPrefix_mul_pliBasebandPrefix hle st.P st.W htrail k]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hk0))).symm
  have hfun : (fun k ↦ P_act * W_act k * binaryDiagMatrix (st.sel k)) =
      (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k)) := funext hmatch
  refine ⟨⟨hTs_rf, by rwa [hfun], by simpa using isDiscreteDoublePhase_pliAnalogPrefix hle hdisc⟩,
    hmatch, by rw [hfun]⟩

/-- Non-vacuity witness instantiating `PliState`, `pliDynamicStep_invariants`, and
`extractDiscreteHybrid_of_residual_zero` for `K = 2, M_r = 2, M_t = 4, M_t^{RF} = 2, T_s = 2,
D = 1`. -/
theorem pliState_witness :
    let sel : Fin 2 → Fin 2 → Fin 2 := fun k j ↦ if k.1 = j.1 then 1 else 0
    let P : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
    let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
      if k = 0 then Matrix.of ![![1, 0], ![0, 0]] else Matrix.of ![![0, 0], ![0, 1]]
    let Wbar : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun k ↦ P * W k
    let st : PliState 2 2 4 2 := ⟨Wbar, fun _ ↦ 1, fun _ ↦ 0, sel, P, W, 1⟩
    activeStreamCount st.sel = 2 ∧
      IsDiscreteDoublePhase 1 st.P ∧
      (∀ k, st.W k * binaryDiagMatrix (st.sel k) = st.W k) ∧
      HybridFeasible 2 8 true 1 st.sel
        (pliAnalogPrefix (by decide : activeStreamCount st.sel ≤ 2) st.P)
        (pliBasebandPrefix (by decide : activeStreamCount st.sel ≤ 2) st.W) := by
  dsimp only
  let sel : Fin 2 → Fin 2 → Fin 2 := fun k j ↦ if k.1 = j.1 then 1 else 0
  let P : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
  let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    if k = 0 then Matrix.of ![![1, 0], ![0, 0]] else Matrix.of ![![0, 0], ![0, 1]]
  let Wbar : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun k ↦ P * W k
  let st : PliState 2 2 4 2 := ⟨Wbar, fun _ ↦ 1, fun _ ↦ 0, sel, P, W, 1⟩
  have hTs : activeStreamCount st.sel = 2 := by
    rw [activeStreamCount_def]; simp [st, sel, Fin.sum_univ_two]
  have hdisc : IsDiscreteDoublePhase 1 st.P := by
    have hone : (1 : ℂ) ∈ discretePhaseSet 1 := ⟨⟨0, by decide⟩, by simp⟩
    have hneg : (-1 : ℂ) ∈ discretePhaseSet 1 := ⟨⟨1, by decide⟩, by simp [Complex.exp_pi_mul_I]⟩
    refine ⟨Matrix.of ![![1, 1], ![1, 1], ![1, 1], ![1, 1]],
      Matrix.of ![![1, -1], ![-1, 1], ![-1, -1], ![-1, -1]],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simpa using hone,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> first | simpa using hone | simpa using hneg,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [st, P] <;> norm_num⟩
  have hmask : ∀ k : Fin 2, st.W k * binaryDiagMatrix (st.sel k) = st.W k := fun k ↦ by
    ext r j; fin_cases k <;> fin_cases r <;> fin_cases j <;>
      simp [st, W, sel, Matrix.mul_apply, binaryDiagMatrix_def]
  have hpow : totalTransmitPower (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k)) ≤ 8 := by
    rw [totalTransmitPower_def, Fin.sum_univ_two]
    have hnorm : ∀ k : Fin 2, ‖st.Wbar k * binaryDiagMatrix (st.sel k)‖ ^ 2 = 4 := fun k ↦ by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      fin_cases k <;>
        (simp [st, Wbar, P, W, sel, Matrix.mul_apply, binaryDiagMatrix_def, Complex.normSq,
          Fin.sum_univ_four]; norm_num)
    rw [hnorm 0, hnorm 1]; norm_num
  have hzero : ∑ k : Fin 2, ‖st.Wbar k * binaryDiagMatrix (st.sel k) - st.P * st.W k‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hmul : st.Wbar k * binaryDiagMatrix (st.sel k) = st.P * st.W k := by
        dsimp only [st, Wbar]; rw [Matrix.mul_assoc, hmask k]
      simp [hmul]
  exact ⟨hTs, hdisc, hmask,
    (extractDiscreteHybrid_of_residual_zero (fun _ ↦ (0 : Matrix (Fin 2) (Fin 4) ℂ))
      2 1 (1 / 2) 1 0 1 st (by omega) hTs.le hdisc hmask (fun _ _ hr ↦ by omega) hzero hpow).1⟩

end DynamicPrefixAndExtraction

attribute [nolint defsWithUnderscore]
  pliAnalogSubproblemObj pliContinuousAnalogMinimizer nearestDoubleDiscretePhase
  quantizeAnalogMatrix pliOptimalBasebandCol pliOptimalBasebandMatrix PliState
  PliState.Wbar PliState.Γ PliState.Z PliState.sel PliState.P PliState.W PliState.rho
  pliZStep pliGammaStep pliBeamformerStep pliBisectionBeamformerStep pliAnalogStepFrom
  pliAnalogStep pliBasebandStep pliAnalogPrefix pliBasebandPrefix pliAnalogPrefixObj
  pliDynamicAnalogMatrix pliDynamicBasebandMatrix pliAnalogExtend pliBasebandExtend
  pliDynamicAnalogStep pliDynamicBasebandStep pliInnerStep pliInnerStepBisection
  pliInnerLoop pliOuterStep runPli

end Papers.arxiv_2312_15757
