module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v3), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2307_15350.SEM

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation

/-!
# Prediction Risks, Gram-Matrix Decompositions, and Out-of-Sample Envelopes

Formalization of the Section 3 risk and Gram-matrix functionals, quadratic risk expansion,
SEM risk decomposition, and Gram-matrix definiteness results in Kennerberg and Wit (2023),
*Optimal worst-risk minimization in structural equation models with random coefficients*
(`arXiv:2307.15350v3`).

## Main declarations

- **Weights and risk/Gram functionals**: `unitSphereWeights`, `weightedShift`, `predRisk`,
  `covSecondMoment`, `crossMoment`, `riskPlus`, `riskDelta`, `gramPlus`, `gramDelta`,
  `crossPlus`, `crossDelta`, `worstRiskSup`, `worstRiskMinimizers`, `semRiskVec`,
  `IsOutOfSampleShift`, `outOfSampleRisks`.
- **Decompositions and definiteness**: `predRisk_eq_quadForm`, `sem_predRisk_decomp`,
  `sem_gramDelta_posSemidef`, `sem_weightedGramDelta_posSemidef`,
  `sem_gramPlus_sub_gramDelta_posSemidef`, `sem_gramPlus_add_smul_gramDelta_posDef`,
  `sem_one_add_smul_sub_posDef`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v3`), Section 3
(lines 341–473):
- `unitSphereWeights`, `weightedShift`, `predRisk`, `covSecondMoment`, `crossMoment`,
  `riskPlus`, `riskDelta`, `gramPlus`, `gramDelta`, `crossPlus`, `crossDelta`,
  `worstRiskSup`, `worstRiskMinimizers`, `semRiskVec`, `IsOutOfSampleShift`, `outOfSampleRisks`.
- Risk quadratic form and SEM decompositions: `predRisk_eq_quadForm`, `sem_predRisk_decomp`.
- Gram-matrix PSD and positive-definiteness results (used in Theorem 1 Part 1):
  `sem_gramDelta_posSemidef`, `sem_weightedGramDelta_posSemidef`,
  `sem_gramPlus_sub_gramDelta_posSemidef`, `sem_gramPlus_add_smul_gramDelta_posDef`,
  `sem_one_add_smul_sub_posDef`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal

section RiskDefs

variable {Ω : Type*} {p k : ℕ}

/-- Compact weight sphere $\mathcal{W} = \{w \in \mathbb{R}^k : \sum_{i=1}^k w_i^2 = 1\}$. -/
@[expose]
def unitSphereWeights (k : ℕ) : Set (Fin k → ℝ) := {w | ∑ i : Fin k, w i ^ 2 = 1}

lemma unitSphereWeights_def (k : ℕ) :
    unitSphereWeights k = {w : Fin k → ℝ | ∑ i : Fin k, w i ^ 2 = 1} := (rfl)

@[simp]
lemma mem_unitSphereWeights_iff {w : Fin k → ℝ} :
    w ∈ unitSphereWeights k ↔ ∑ i : Fin k, w i ^ 2 = 1 := (Iff.rfl)

lemma single_one_mem_unitSphereWeights (i₀ : Fin k) :
    Pi.single i₀ (1 : ℝ) ∈ unitSphereWeights k := by
  rw [mem_unitSphereWeights_iff, Finset.sum_eq_single i₀
    (fun j _ hj ↦ by simp [hj]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp

lemma isCompact_unitSphereWeights (k : ℕ) : IsCompact (unitSphereWeights k) := by
  have hclosed : IsClosed (unitSphereWeights k) := by
    change IsClosed {w : Fin k → ℝ | ∑ i : Fin k, w i ^ 2 = 1}
    exact isClosed_eq (by fun_prop) continuous_const
  have hsub : unitSphereWeights k ⊆ Metric.closedBall (0 : Fin k → ℝ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs]
    have hsq : w i ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)).trans_eq hw
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact (isCompact_closedBall (0 : Fin k → ℝ) 1).of_isClosed_subset hclosed hsub

/-- Weighted shift vector $A_w(\omega) = \sum_{i=1}^k w_i A_i(\omega)$. -/
def weightedShift (A : Fin k → Ω → Fin (p + 1) → ℝ) (w : Fin k → ℝ) (ω : Ω) :
    Fin (p + 1) → ℝ := ∑ i : Fin k, w i • A i ω

lemma weightedShift_def (A : Fin k → Ω → Fin (p + 1) → ℝ) (w : Fin k → ℝ) (ω : Ω) :
    weightedShift A w ω = ∑ i : Fin k, w i • A i ω := (rfl)

@[simp, grind =]
lemma weightedShift_apply (A : Fin k → Ω → Fin (p + 1) → ℝ) (w : Fin k → ℝ) (ω : Ω)
    (r : Fin (p + 1)) :
    weightedShift A w ω r = ∑ i : Fin k, w i * A i ω r := by
  simp [weightedShift, Finset.sum_apply, smul_eq_mul]

/-- Linear prediction risk $R(\beta) = \mathbb{E}[(Y - \beta \cdot X)^2]$. -/
noncomputable def predRisk [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    (X : Ω → Fin p → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∫ ω, (Y ω - β ⬝ᵥ X ω) ^ 2 ∂μ

lemma predRisk_def [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) (X : Ω → Fin p → ℝ)
    (β : Fin p → ℝ) : predRisk μ Y X β = ∫ ω, (Y ω - β ⬝ᵥ X ω) ^ 2 ∂μ := (rfl)

/-- Covariate uncentered second-moment matrix $\mathbb{E}[X X^\top] \in \mathbb{R}^{p \times p}$.
-/
noncomputable def covSecondMoment [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, X ω i * X ω j ∂μ

lemma covSecondMoment_def [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ) :
    covSecondMoment μ X = Matrix.of fun i j ↦ ∫ ω, X ω i * X ω j ∂μ := (rfl)

@[simp, grind =]
lemma covSecondMoment_apply [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ)
    (i j : Fin p) : covSecondMoment μ X i j = ∫ ω, X ω i * X ω j ∂μ := (rfl)

/-- Cross-moment vector $\mathbb{E}[X Y] \in \mathbb{R}^p$. -/
noncomputable def crossMoment [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ)
    (Y : Ω → ℝ) : Fin p → ℝ := fun i ↦ ∫ ω, X ω i * Y ω ∂μ

lemma crossMoment_def [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ) (Y : Ω → ℝ) :
    crossMoment μ X Y = fun i ↦ ∫ ω, X ω i * Y ω ∂μ := (rfl)

@[simp, grind =]
lemma crossMoment_apply [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin p → ℝ) (Y : Ω → ℝ)
    (i : Fin p) : crossMoment μ X Y i = ∫ ω, X ω i * Y ω ∂μ := (rfl)

/-- Plus-risk functional $R^w_+(\beta) = \sum_{i=1}^k w_i^2 R_i(\beta) + R_0(\beta)$. -/
def riskPlus (w : Fin k → ℝ) (R₀ : (Fin p → ℝ) → ℝ) (R : Fin k → (Fin p → ℝ) → ℝ)
    (β : Fin p → ℝ) : ℝ := (∑ i : Fin k, w i ^ 2 * R i β) + R₀ β

lemma riskPlus_def (w : Fin k → ℝ) (R₀ : (Fin p → ℝ) → ℝ) (R : Fin k → (Fin p → ℝ) → ℝ)
    (β : Fin p → ℝ) : riskPlus w R₀ R β = (∑ i : Fin k, w i ^ 2 * R i β) + R₀ β := (rfl)

/-- Difference-risk functional $R^w_\Delta(\beta) = \sum_{i=1}^k w_i^2 R_i(\beta) - R_0(\beta)$.
-/
def riskDelta (w : Fin k → ℝ) (R₀ : (Fin p → ℝ) → ℝ) (R : Fin k → (Fin p → ℝ) → ℝ)
    (β : Fin p → ℝ) : ℝ := (∑ i : Fin k, w i ^ 2 * R i β) - R₀ β

lemma riskDelta_def (w : Fin k → ℝ) (R₀ : (Fin p → ℝ) → ℝ) (R : Fin k → (Fin p → ℝ) → ℝ)
    (β : Fin p → ℝ) : riskDelta w R₀ R β = (∑ i : Fin k, w i ^ 2 * R i β) - R₀ β := (rfl)

/-- Plus-Gram matrix $G_+ = \mathbb{E}[(X^O)^\top X^O] + \sum_{i=1}^k w_i^2
\mathbb{E}[(X^{A_i})^\top X^{A_i}]$. -/
noncomputable def gramPlus [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin k → ℝ)
    (X₀ : Ω → Fin p → ℝ) (X : Fin k → Ω → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  covSecondMoment μ X₀ + ∑ i : Fin k, (w i ^ 2) • covSecondMoment μ (X i)

lemma gramPlus_def [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin k → ℝ) (X₀ : Ω → Fin p → ℝ)
    (X : Fin k → Ω → Fin p → ℝ) :
    gramPlus μ w X₀ X = covSecondMoment μ X₀ + ∑ i : Fin k, (w i ^ 2) • covSecondMoment μ (X i) :=
  (rfl)

/-- Difference-Gram matrix $G_\Delta = \sum_{i=1}^k w_i^2 \mathbb{E}[(X^{A_i})^\top X^{A_i}] -
\mathbb{E}[(X^O)^\top X^O]$. -/
noncomputable def gramDelta [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin k → ℝ)
    (X₀ : Ω → Fin p → ℝ) (X : Fin k → Ω → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (∑ i : Fin k, (w i ^ 2) • covSecondMoment μ (X i)) - covSecondMoment μ X₀

lemma gramDelta_def [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin k → ℝ) (X₀ : Ω → Fin p → ℝ)
    (X : Fin k → Ω → Fin p → ℝ) :
    gramDelta μ w X₀ X =
      (∑ i : Fin k, (w i ^ 2) • covSecondMoment μ (X i)) - covSecondMoment μ X₀ := (rfl)

/-- Plus cross-moment vector $Z_+ = \mathbb{E}[X^O Y^O] + \sum_{i=1}^k w_i^2
\mathbb{E}[X^{A_i} Y^{A_i}]$. -/
noncomputable def crossPlus [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin k → ℝ)
    (X₀ : Ω → Fin p → ℝ) (Y₀ : Ω → ℝ) (X : Fin k → Ω → Fin p → ℝ) (Y : Fin k → Ω → ℝ) :
    Fin p → ℝ :=
  crossMoment μ X₀ Y₀ + ∑ i : Fin k, (w i ^ 2) • crossMoment μ (X i) (Y i)

lemma crossPlus_def [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin k → ℝ) (X₀ : Ω → Fin p → ℝ)
    (Y₀ : Ω → ℝ) (X : Fin k → Ω → Fin p → ℝ) (Y : Fin k → Ω → ℝ) :
    crossPlus μ w X₀ Y₀ X Y =
      crossMoment μ X₀ Y₀ + ∑ i : Fin k, (w i ^ 2) • crossMoment μ (X i) (Y i) := (rfl)

/-- Difference cross-moment vector $Z_\Delta = \sum_{i=1}^k w_i^2 \mathbb{E}[X^{A_i} Y^{A_i}] -
\mathbb{E}[X^O Y^O]$. -/
noncomputable def crossDelta [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin k → ℝ)
    (X₀ : Ω → Fin p → ℝ) (Y₀ : Ω → ℝ) (X : Fin k → Ω → Fin p → ℝ) (Y : Fin k → Ω → ℝ) :
    Fin p → ℝ :=
  (∑ i : Fin k, (w i ^ 2) • crossMoment μ (X i) (Y i)) - crossMoment μ X₀ Y₀

lemma crossDelta_def [MeasurableSpace Ω] (μ : Measure Ω) (w : Fin k → ℝ) (X₀ : Ω → Fin p → ℝ)
    (Y₀ : Ω → ℝ) (X : Fin k → Ω → Fin p → ℝ) (Y : Fin k → Ω → ℝ) :
    crossDelta μ w X₀ Y₀ X Y =
      (∑ i : Fin k, (w i ^ 2) • crossMoment μ (X i) (Y i)) - crossMoment μ X₀ Y₀ := (rfl)

/-- Closed-form worst-risk envelope $(1 + \tau) \max_{1 \le i \le k} R_i(\beta) -
\tau R_0(\beta)$. -/
def worstRiskSup (τ : ℝ) (R₀ : (Fin p → ℝ) → ℝ) (R : Fin k → (Fin p → ℝ) → ℝ) (hk : 0 < k)
    (β : Fin p → ℝ) : ℝ :=
  (1 + τ) * (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ R i β) - τ * R₀ β

lemma worstRiskSup_def (τ : ℝ) (R₀ : (Fin p → ℝ) → ℝ) (R : Fin k → (Fin p → ℝ) → ℝ)
    (hk : 0 < k) (β : Fin p → ℝ) :
    worstRiskSup τ R₀ R hk β =
      (1 + τ) * (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ R i β) - τ * R₀ β := (rfl)

/-- Set of worst-risk minimizers $\mathcal{B}_\gamma = \arg\min_{\beta \in \mathbb{R}^p}
\mathrm{worstRiskSup}\,\tau\,R_0\,R\,\beta$. -/
def worstRiskMinimizers (τ : ℝ) (R₀ : (Fin p → ℝ) → ℝ) (R : Fin k → (Fin p → ℝ) → ℝ)
    (hk : 0 < k) : Set (Fin p → ℝ) :=
  {β | IsMinOn (worstRiskSup τ R₀ R hk) Set.univ β}

lemma worstRiskMinimizers_def (τ : ℝ) (R₀ : (Fin p → ℝ) → ℝ) (R : Fin k → (Fin p → ℝ) → ℝ)
    (hk : 0 < k) :
    worstRiskMinimizers τ R₀ R hk = {β | IsMinOn (worstRiskSup τ R₀ R hk) Set.univ β} := (rfl)

lemma mem_worstRiskMinimizers_iff (τ : ℝ) (R₀ : (Fin p → ℝ) → ℝ) (R : Fin k → (Fin p → ℝ) → ℝ)
    (hk : 0 < k) (β : Fin p → ℝ) :
    β ∈ worstRiskMinimizers τ R₀ R hk ↔
      ∀ β', worstRiskSup τ R₀ R hk β ≤ worstRiskSup τ R₀ R hk β' := by
  simp [worstRiskMinimizers, isMinOn_univ_iff]

/-- Row vector $v(\omega) = (-1, \beta) (I - B(\omega))^{-1}$ appearing in $Y^A - \beta \cdot X^A
= - v(\omega) \cdot (\varepsilon_A(\omega) + A(\omega))$. -/
noncomputable def semRiskVec (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (β : Fin p → ℝ) (ω : Ω) : Fin (p + 1) → ℝ :=
  Fin.cons (-1 : ℝ) β ᵥ* (1 - B ω)⁻¹

lemma semRiskVec_def (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (β : Fin p → ℝ) (ω : Ω) : semRiskVec B β ω = Fin.cons (-1 : ℝ) β ᵥ* (1 - B ω)⁻¹ := (rfl)

private lemma measurable_matrix_inv {n : ℕ} :
    Measurable (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  rw [show (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun M ↦ M.det⁻¹ • M.adjugate from funext fun M ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  change Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.det⁻¹ * M.adjugate i j
  exact (Continuous.matrix_det continuous_id).measurable.inv.mul
    ((Continuous.matrix_adjugate continuous_id).measurable.eval_matrix (i := i) (j := j))

private lemma measurable_vecMul_matrix_inv {n : ℕ} (u : Fin n → ℝ) :
    Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦ u ᵥ* (1 - M)⁻¹ := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.measurable_sum _ fun i _ ↦ measurable_const.mul ?_
  exact (measurable_matrix_inv.comp (continuous_const.sub continuous_id).measurable).eval_matrix

lemma measurable_semRiskVec (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (β : Fin p → ℝ) :
    Measurable[sigmaMatrix B] (semRiskVec B β) :=
  (measurable_vecMul_matrix_inv (Fin.cons (-1 : ℝ) β)).comp (measurable_sigmaMatrix B)

lemma semRiskVec_dotProduct_add_sq (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (ε A : Ω → Fin (p + 1) → ℝ) (β : Fin p → ℝ) (ω : Ω) :
    (semTarget (semSolution B ε A) ω - β ⬝ᵥ semCovariate (semSolution B ε A) ω) ^ 2 =
      (semRiskVec B β ω ⬝ᵥ (ε ω + A ω)) ^ 2 := by
  have hneg : semRiskVec B β ω ⬝ᵥ (ε ω + A ω) =
      -(semTarget (semSolution B ε A) ω - β ⬝ᵥ semCovariate (semSolution B ε A) ω) := by
    rw [semRiskVec_def, ← Matrix.dotProduct_mulVec, ← semSolution_def]
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, semTarget_apply,
      semCovariate_apply]; ring
  rw [hneg, neg_sq]

/-- Admissible out-of-sample shift-noise pairs $(A', \varepsilon')$ in $C^\gamma(B)$ on
$(\Omega, \mu)$. -/
@[expose]
def IsOutOfSampleShift [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (ε₀ : Ω → Fin (p + 1) → ℝ)
    (A_env : Fin k → Ω → Fin (p + 1) → ℝ) (γ : ℝ)
    (A' ε' : Ω → Fin (p + 1) → ℝ) : Prop :=
  (∀ r, MemLp (fun ω ↦ A' ω r) 2 μ) ∧
  (∀ r, MemLp (fun ω ↦ ε' ω r) 2 μ) ∧
  IdentDistrib (fun ω ↦ (B ω, ε' ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ ∧
  (∀ r s, μ[fun ω ↦ ε' ω r * A' ω s | sigmaMatrix B] =ᵐ[μ] 0) ∧
  ∃ w ∈ unitSphereWeights k, InShiftSpaceDir μ (sigmaMatrix B) γ (weightedShift A_env w) A'

lemma isOutOfSampleShift_def [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (ε₀ : Ω → Fin (p + 1) → ℝ)
    (A_env : Fin k → Ω → Fin (p + 1) → ℝ) (γ : ℝ)
    (A' ε' : Ω → Fin (p + 1) → ℝ) :
    IsOutOfSampleShift μ B ε₀ A_env γ A' ε' ↔
      (∀ r, MemLp (fun ω ↦ A' ω r) 2 μ) ∧
      (∀ r, MemLp (fun ω ↦ ε' ω r) 2 μ) ∧
      IdentDistrib (fun ω ↦ (B ω, ε' ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ ∧
      (∀ r s, μ[fun ω ↦ ε' ω r * A' ω s | sigmaMatrix B] =ᵐ[μ] 0) ∧
      ∃ w ∈ unitSphereWeights k, InShiftSpaceDir μ (sigmaMatrix B) γ (weightedShift A_env w) A' :=
  (Iff.rfl)

/-- Set of out-of-sample prediction risks $\{R_{A'}(\beta) : (A', \varepsilon') \in C^\gamma(B)\}$
on $(\Omega, \mu)$. -/
@[expose]
def outOfSampleRisks [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (ε₀ : Ω → Fin (p + 1) → ℝ)
    (A_env : Fin k → Ω → Fin (p + 1) → ℝ) (γ : ℝ) (β : Fin p → ℝ) : Set ℝ :=
  {r | ∃ A' ε', IsOutOfSampleShift μ B ε₀ A_env γ A' ε' ∧
    r = predRisk μ (semTarget (semSolution B ε' A')) (semCovariate (semSolution B ε' A')) β}

lemma outOfSampleRisks_def [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (ε₀ : Ω → Fin (p + 1) → ℝ)
    (A_env : Fin k → Ω → Fin (p + 1) → ℝ) (γ : ℝ) (β : Fin p → ℝ) :
    outOfSampleRisks μ B ε₀ A_env γ β =
      {r | ∃ A' ε', IsOutOfSampleShift μ B ε₀ A_env γ A' ε' ∧
        r = predRisk μ (semTarget (semSolution B ε' A')) (semCovariate (semSolution B ε' A')) β} :=
  (rfl)

end RiskDefs

section RiskAndGramDecomp

variable {Ω : Type*} {p k : ℕ}

private lemma integrable_coord_mul' [MeasurableSpace Ω] {μ : Measure Ω}
    {A₁ A₂ : Ω → Fin (p + 1) → ℝ}
    (hA₁ : ∀ i, MemLp (fun ω ↦ A₁ ω i) 2 μ) (hA₂ : ∀ i, MemLp (fun ω ↦ A₂ ω i) 2 μ)
    (i j : Fin (p + 1)) : Integrable (fun ω ↦ A₁ ω i * A₂ ω j) μ :=
  (hA₁ i).integrable_mul (hA₂ j)

private lemma aemeasurable_vec_of_memLp' [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → Fin (p + 1) → ℝ} (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 μ) : AEMeasurable A μ :=
  aemeasurable_pi_iff.mpr fun i ↦ (hA i).aestronglyMeasurable.aemeasurable

private lemma dotProduct_covSecondMoment_mulVec [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Fin p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (u : Fin p → ℝ) :
    u ⬝ᵥ (covSecondMoment μ X *ᵥ u) = ∫ ω, (u ⬝ᵥ X ω) ^ 2 ∂μ := by
  have hpt (ω : Ω) : (u ⬝ᵥ X ω) ^ 2 =
      ∑ q : Fin p × Fin p, (u q.1 * u q.2) * (X ω q.1 * X ω q.2) := by
    simp only [Fintype.sum_prod_type, dotProduct, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  symm
  simp_rw [hpt]
  have hint (q : Fin p × Fin p) : Integrable (fun ω ↦ (u q.1 * u q.2) * (X ω q.1 * X ω q.2)) μ :=
    ((hX q.1).integrable_mul (hX q.2)).const_mul _
  rw [integral_finsetSum _ fun q _ ↦ hint q]
  simp_rw [integral_const_mul, Fintype.sum_prod_type]
  simp only [dotProduct, Matrix.mulVec, covSecondMoment_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic expansion of the linear prediction risk:
$R(\beta) = \beta^\top \mathbb{E}[X X^\top] \beta - 2 \mathbb{E}[X Y]^\top \beta +
\mathbb{E}[Y^2]$. -/
theorem predRisk_eq_quadForm [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {X : Ω → Fin p → ℝ} (hY : MemLp Y 2 μ) (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (β : Fin p → ℝ) :
    predRisk μ Y X β =
      β ⬝ᵥ (covSecondMoment μ X *ᵥ β) - 2 * (crossMoment μ X Y ⬝ᵥ β) + ∫ ω, (Y ω) ^ 2 ∂μ := by
  have hXdot : MemLp (fun ω ↦ β ⬝ᵥ X ω) 2 μ := by
    simp only [dotProduct]; exact memLp_finsetSum _ fun i _ ↦ (hX i).const_mul (β i)
  have hpt (ω : Ω) : (Y ω - β ⬝ᵥ X ω) ^ 2 =
      ((β ⬝ᵥ X ω) ^ 2 - 2 * (β ⬝ᵥ X ω * Y ω)) + (Y ω) ^ 2 := by ring
  have hterm2 : ∫ ω, 2 * (β ⬝ᵥ X ω * Y ω) ∂μ = 2 * (crossMoment μ X Y ⬝ᵥ β) := by
    have hp (ω : Ω) : 2 * (β ⬝ᵥ X ω * Y ω) = ∑ i : Fin p, 2 * β i * (X ω i * Y ω) := by
      simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hp]
    have hint (i : Fin p) : Integrable (fun ω ↦ 2 * β i * (X ω i * Y ω)) μ :=
      ((hX i).integrable_mul hY).const_mul _
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    simp_rw [integral_const_mul]
    simp only [dotProduct, crossMoment_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [predRisk_def]; simp_rw [hpt]
  rw [integral_add (f := fun ω ↦ (β ⬝ᵥ X ω) ^ 2 - 2 * (β ⬝ᵥ X ω * Y ω))
      (g := fun ω ↦ (Y ω) ^ 2)
      ((hXdot.integrable_sq).sub ((hXdot.integrable_mul hY).const_mul 2)) hY.integrable_sq,
    integral_sub (f := fun ω ↦ (β ⬝ᵥ X ω) ^ 2) (g := fun ω ↦ 2 * (β ⬝ᵥ X ω * Y ω))
      hXdot.integrable_sq ((hXdot.integrable_mul hY).const_mul 2),
    dotProduct_covSecondMoment_mulVec hX β, hterm2]

private noncomputable def truncVec (v : Ω → Fin (p + 1) → ℝ) (N : ℕ) (ω : Ω) :
    Fin (p + 1) → ℝ :=
  if ∀ i, |v ω i| ≤ (N : ℝ) then v ω else 0

private lemma measurableSet_truncBox {m : MeasurableSpace Ω} (v : Ω → Fin (p + 1) → ℝ)
    (hv : Measurable[m] v) (N : ℕ) : MeasurableSet[m] {ω | ∀ i, |v ω i| ≤ (N : ℝ)} := by
  rw [show {ω | ∀ i : Fin (p + 1), |v ω i| ≤ (N : ℝ)} =
      ⋂ i : Fin (p + 1), {ω | |v ω i| ≤ (N : ℝ)} by ext; simp]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hv))
      measurable_const

private lemma stronglyMeasurable_truncVec {m : MeasurableSpace Ω} {v : Ω → Fin (p + 1) → ℝ}
    (hv : Measurable[m] v) (N : ℕ) (i : Fin (p + 1)) :
    StronglyMeasurable[m] (fun ω ↦ truncVec v N ω i) := by
  have hfn : (fun ω ↦ truncVec v N ω i) =
      Set.indicator {ω | ∀ j, |v ω j| ≤ (N : ℝ)} (fun ω ↦ v ω i) := by
    funext ω; by_cases h : ∀ j, |v ω j| ≤ (N : ℝ) <;> simp [truncVec, h]
  rw [hfn]
  exact ((measurable_pi_apply i).comp hv).stronglyMeasurable.indicator
    (measurableSet_truncBox v hv N)

private lemma truncVec_mul_bound (v : Ω → Fin (p + 1) → ℝ) (N : ℕ) (r s : Fin (p + 1)) (ω : Ω) :
    ‖truncVec v N ω r * truncVec v N ω s‖ ≤ (N : ℝ) * (N : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul]
  by_cases h : ∀ j, |v ω j| ≤ (N : ℝ)
  · exact mul_le_mul (by simp [truncVec, h]) (by simp [truncVec, h])
      (abs_nonneg _) (Nat.cast_nonneg N)
  · have hzero : truncVec v N ω = 0 := ite_eq_right h
    simp only [hzero, Pi.zero_apply, mul_zero, abs_zero]
    positivity

private lemma integrable_truncVec_mul_coord {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (hm : m ≤ m₀) {μ : Measure Ω} {v f g : Ω → Fin (p + 1) → ℝ} (hv : Measurable[m] v)
    (hf : ∀ r, MemLp (fun ω ↦ f ω r) 2 μ) (hg : ∀ r, MemLp (fun ω ↦ g ω r) 2 μ)
    (N : ℕ) (r s : Fin (p + 1)) :
    Integrable (fun ω ↦ (truncVec v N ω r * truncVec v N ω s) * (f ω r * g ω s)) μ := by
  have hsm : AEStronglyMeasurable (fun ω ↦ truncVec v N ω r * truncVec v N ω s) μ :=
    ((stronglyMeasurable_truncVec hv N r).mono hm).aestronglyMeasurable.mul
      ((stronglyMeasurable_truncVec hv N s).mono hm).aestronglyMeasurable
  exact (integrable_coord_mul' hf hg r s).bdd_mul hsm
    (Eventually.of_forall (truncVec_mul_bound v N r s))

private lemma condExp_truncVec_mul_coord {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ] {v f g : Ω → Fin (p + 1) → ℝ}
    (hv : Measurable[m] v) (hf : ∀ r, MemLp (fun ω ↦ f ω r) 2 μ)
    (hg : ∀ r, MemLp (fun ω ↦ g ω r) 2 μ) (N : ℕ) (r s : Fin (p + 1)) :
    μ[fun ω ↦ (truncVec v N ω r * truncVec v N ω s) * (f ω r * g ω s) | m] =ᵐ[μ]
      fun ω ↦ (truncVec v N ω r * truncVec v N ω s) * μ[fun ω' ↦ f ω' r * g ω' s | m] ω :=
  condExp_stronglyMeasurable_mul_of_bound hm
    ((stronglyMeasurable_truncVec hv N r).mul (stronglyMeasurable_truncVec hv N s))
    (integrable_coord_mul' hf hg r s) ((N : ℝ) * (N : ℝ))
    (Eventually.of_forall (truncVec_mul_bound v N r s))

private lemma integral_dotProduct_mul_dotProduct_eq_zero_of_condExp
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) {μ : Measure Ω}
    [IsFiniteMeasure μ] {v f g : Ω → Fin (p + 1) → ℝ} (hv : Measurable[m] v)
    (hf : ∀ r, MemLp (fun ω ↦ f ω r) 2 μ) (hg : ∀ r, MemLp (fun ω ↦ g ω r) 2 μ)
    (hvf : MemLp (fun ω ↦ v ω ⬝ᵥ f ω) 2 μ) (hvg : MemLp (fun ω ↦ v ω ⬝ᵥ g ω) 2 μ)
    (hce : ∀ r s, μ[fun ω ↦ f ω r * g ω s | m] =ᵐ[μ] 0) :
    ∫ ω, (v ω ⬝ᵥ f ω) * (v ω ⬝ᵥ g ω) ∂μ = 0 := by
  have hint_prod : Integrable (fun ω ↦ (v ω ⬝ᵥ f ω) * (v ω ⬝ᵥ g ω)) μ := hvf.integrable_mul hvg
  have hintN (N : ℕ) : ∫ ω, (truncVec v N ω ⬝ᵥ f ω) * (truncVec v N ω ⬝ᵥ g ω) ∂μ = 0 := by
    have hterm (q : Fin (p + 1) × Fin (p + 1)) :
        ∫ ω, (truncVec v N ω q.1 * truncVec v N ω q.2) * (f ω q.1 * g ω q.2) ∂μ = 0 := by
      rw [← integral_condExp hm,
        integral_congr_ae (condExp_truncVec_mul_coord hm hv hf hg N q.1 q.2)]
      have h0 : (fun ω ↦ (truncVec v N ω q.1 * truncVec v N ω q.2) *
          μ[fun ω' ↦ f ω' q.1 * g ω' q.2 | m] ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        (hce q.1 q.2).mono fun ω hω ↦ by simp only [Pi.zero_apply] at hω; simp [hω]
      rw [integral_congr_ae h0, integral_zero]
    have hpt (ω : Ω) : (truncVec v N ω ⬝ᵥ f ω) * (truncVec v N ω ⬝ᵥ g ω) =
        ∑ q : Fin (p + 1) × Fin (p + 1),
          (truncVec v N ω q.1 * truncVec v N ω q.2) * (f ω q.1 * g ω q.2) := by
      simp only [Fintype.sum_prod_type, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun (q : Fin (p + 1) × Fin (p + 1)) _ ↦
      integrable_truncVec_mul_coord hm hv hf hg N q.1 q.2]
    simp [hterm]
  let F : ℕ → Ω → ℝ := fun N ω ↦ (truncVec v N ω ⬝ᵥ f ω) * (truncVec v N ω ⬝ᵥ g ω)
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) μ := by
    have hrew : F N = Set.indicator {ω | ∀ i, |v ω i| ≤ (N : ℝ)}
        (fun ω ↦ (v ω ⬝ᵥ f ω) * (v ω ⬝ᵥ g ω)) := by
      funext ω; by_cases h : ∀ i, |v ω i| ≤ (N : ℝ) <;> simp [F, truncVec, h]
    rw [hrew]; exact hint_prod.aestronglyMeasurable.indicator (hm _ (measurableSet_truncBox v hv N))
  have hF_bound (N : ℕ) : ∀ᵐ ω ∂μ, ‖F N ω‖ ≤ ‖(v ω ⬝ᵥ f ω) * (v ω ⬝ᵥ g ω)‖ :=
    Eventually.of_forall fun ω ↦ by
      by_cases h : ∀ i, |v ω i| ≤ (N : ℝ)
      · simp [F, truncVec, h]
      · have hz : truncVec v N ω = 0 := ite_eq_right h
        rw [show F N ω = 0 by simp [F, hz], norm_zero]
        exact norm_nonneg _
  have hF_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ F N ω) atTop (nhds ((v ω ⬝ᵥ f ω) * (v ω ⬝ᵥ g ω))) :=
    Eventually.of_forall fun ω ↦ by
      obtain ⟨M, hM⟩ := Finset.univ.exists_max_image (fun i ↦ |v ω i|) Finset.univ_nonempty
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge |v ω M|
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have hall : ∀ i, |v ω i| ≤ (N : ℝ) := fun i ↦
        (hM.2 i (Finset.mem_univ i)).trans (hN₀.trans (Nat.cast_le.mpr hN))
      simp [F, truncVec, hall]
  have hlim := tendsto_integral_of_dominated_convergence
    (fun ω ↦ ‖(v ω ⬝ᵥ f ω) * (v ω ⬝ᵥ g ω)‖) hF_meas hint_prod.norm hF_bound hF_lim
  simp_rw [show ∀ N, ∫ ω, F N ω ∂μ = 0 from hintN] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma integral_dotProduct_add_sq_of_condExp
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) {μ : Measure Ω}
    [IsFiniteMeasure μ] {v ε A : Ω → Fin (p + 1) → ℝ} (hv : Measurable[m] v)
    (hε_comp : ∀ r, MemLp (fun ω ↦ ε ω r) 2 μ) (hA_comp : ∀ r, MemLp (fun ω ↦ A ω r) 2 μ)
    (hvε : MemLp (fun ω ↦ v ω ⬝ᵥ ε ω) 2 μ) (hvA : MemLp (fun ω ↦ v ω ⬝ᵥ A ω) 2 μ)
    (hce : ∀ r s, μ[fun ω ↦ ε ω r * A ω s | m] =ᵐ[μ] 0) :
    ∫ ω, (v ω ⬝ᵥ (ε ω + A ω)) ^ 2 ∂μ =
      ∫ ω, (v ω ⬝ᵥ ε ω) ^ 2 ∂μ + ∫ ω, (v ω ⬝ᵥ A ω) ^ 2 ∂μ := by
  have hcross := integral_dotProduct_mul_dotProduct_eq_zero_of_condExp hm hv hε_comp hA_comp hvε hvA
    hce
  have hpt : (fun ω ↦ (v ω ⬝ᵥ (ε ω + A ω)) ^ 2) =
      (fun ω ↦ (v ω ⬝ᵥ ε ω) ^ 2 + 2 * (v ω ⬝ᵥ ε ω * v ω ⬝ᵥ A ω) + (v ω ⬝ᵥ A ω) ^ 2) := by
    funext ω; simp only [dotProduct_add]; ring
  rw [hpt, integral_add (f := fun ω ↦ (v ω ⬝ᵥ ε ω) ^ 2 + 2 * (v ω ⬝ᵥ ε ω * v ω ⬝ᵥ A ω))
      (g := fun ω ↦ (v ω ⬝ᵥ A ω) ^ 2)
      (hvε.integrable_sq.add ((hvε.integrable_mul hvA).const_mul 2)) hvA.integrable_sq,
    integral_add (f := fun ω ↦ (v ω ⬝ᵥ ε ω) ^ 2)
      (g := fun ω ↦ 2 * (v ω ⬝ᵥ ε ω * v ω ⬝ᵥ A ω))
      hvε.integrable_sq ((hvε.integrable_mul hvA).const_mul 2),
    integral_const_mul, hcross, mul_zero, add_zero]

private lemma memLp_and_integral_dotProduct_sq_le_of_inShiftSpace
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) {μ : Measure Ω}
    [IsFiniteMeasure μ] {v A_w A : Ω → Fin (p + 1) → ℝ} (hv : Measurable[m] v)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hAw : ∀ r, MemLp (fun ω ↦ A_w ω r) 2 μ) (hA : ∀ r, MemLp (fun ω ↦ A ω r) 2 μ)
    (hvAw : MemLp (fun ω ↦ v ω ⬝ᵥ A_w ω) 2 μ) (hshift : InShiftSpaceDir μ m γ A_w A) :
    MemLp (fun ω ↦ v ω ⬝ᵥ A ω) 2 μ ∧
      ∫ ω, (v ω ⬝ᵥ A ω) ^ 2 ∂μ ≤ γ * ∫ ω, (v ω ⬝ᵥ A_w ω) ^ 2 ∂μ := by
  have hint_sq (N : ℕ) (X : Ω → Fin (p + 1) → ℝ) (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 μ) :
      Integrable (fun ω ↦ (truncVec v N ω ⬝ᵥ X ω) ^ 2) μ := by
    have hpt (ω : Ω) : (truncVec v N ω ⬝ᵥ X ω) ^ 2 =
        ∑ q : Fin (p + 1) × Fin (p + 1),
          (truncVec v N ω q.1 * truncVec v N ω q.2) * (X ω q.1 * X ω q.2) := by
      simp only [Fintype.sum_prod_type, dotProduct, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpt]
    exact integrable_finsetSum _ fun q _ ↦ integrable_truncVec_mul_coord hm hv hX hX N q.1 q.2
  have hce_quad (N : ℕ) (X : Ω → Fin (p + 1) → ℝ) (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 μ) :
      μ[fun ω ↦ (truncVec v N ω ⬝ᵥ X ω) ^ 2 | m] =ᵐ[μ]
        fun ω ↦ truncVec v N ω ⬝ᵥ condSecondMoment μ m X ω *ᵥ truncVec v N ω := by
    have hpt : (fun ω ↦ (truncVec v N ω ⬝ᵥ X ω) ^ 2) =
        ∑ q : Fin (p + 1) × Fin (p + 1),
          fun ω ↦ (truncVec v N ω q.1 * truncVec v N ω q.2) * (X ω q.1 * X ω q.2) := by
      funext ω; simp only [Finset.sum_apply, Fintype.sum_prod_type, dotProduct, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    have hsum := condExp_finsetSum (μ := μ) (m := m) (s := Finset.univ)
      (fun (q : Fin (p + 1) × Fin (p + 1)) _ ↦ integrable_truncVec_mul_coord hm hv hX hX N q.1 q.2)
    filter_upwards [hsum, ae_all_iff.mpr fun q : Fin (p + 1) × Fin (p + 1) ↦
      condExp_truncVec_mul_coord hm hv hX hX N q.1 q.2] with ω hω hp
    rw [hω]; simp only [Finset.sum_apply, Fintype.sum_prod_type, dotProduct, Matrix.mulVec,
      condSecondMoment_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hp (i, j)]; ring
  have hboundN (N : ℕ) :
      ∫ ω, (truncVec v N ω ⬝ᵥ A ω) ^ 2 ∂μ ≤ γ * ∫ ω, (v ω ⬝ᵥ A_w ω) ^ 2 ∂μ := by
    have hle_ae : ∀ᵐ ω ∂μ,
        μ[fun ω' ↦ (truncVec v N ω' ⬝ᵥ A ω') ^ 2 | m] ω ≤
          γ * μ[fun ω' ↦ (truncVec v N ω' ⬝ᵥ A_w ω') ^ 2 | m] ω := by
      filter_upwards [hshift, hce_quad N A hA, hce_quad N A_w hAw] with ω hpsd hAω hAwω
      rw [hAω, hAwω]
      have hnn := hpsd.dotProduct_mulVec_nonneg (truncVec v N ω)
      simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg] at hnn
      exact hnn
    have hint_le := integral_mono_ae integrable_condExp (integrable_condExp.const_mul γ) hle_ae
    rw [integral_const_mul, integral_condExp hm, integral_condExp hm] at hint_le
    refine hint_le.trans (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hvAw.integrable_sq
      (Eventually.of_forall fun ω ↦ by
        by_cases h : ∀ i, |v ω i| ≤ (N : ℝ) <;> simp [truncVec, h, sq_nonneg])) hγ)
  have hmA := aemeasurable_vec_of_memLp' hA; let A' := hmA.mk A
  have hAA' : A =ᵐ[μ] A' := hmA.ae_eq_mk
  have hm_vA' : Measurable fun ω ↦ (v ω ⬝ᵥ A' ω) ^ 2 :=
    (Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp (hv.mono hm le_rfl)).mul
      ((measurable_pi_apply i).comp hmA.measurable_mk)).pow_const 2
  have hvA_asm : AEStronglyMeasurable (fun ω ↦ v ω ⬝ᵥ A ω) μ := by
    rw [show (fun ω ↦ v ω ⬝ᵥ A ω) = ∑ i : Fin (p + 1), fun ω ↦ v ω i * A ω i from
      funext fun ω ↦ by simp [dotProduct]]
    exact Finset.aestronglyMeasurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp (hv.mono hm le_rfl)).aestronglyMeasurable.mul
        (hA i).aestronglyMeasurable
  let gN : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal ((truncVec v N ω ⬝ᵥ A' ω) ^ 2)
  have hgN_meas (N : ℕ) : Measurable (gN N) := by
    have hrew : gN N = Set.indicator {ω | ∀ i, |v ω i| ≤ (N : ℝ)}
        (fun ω ↦ ENNReal.ofReal ((v ω ⬝ᵥ A' ω) ^ 2)) := by
      funext ω; by_cases h : ∀ i, |v ω i| ≤ (N : ℝ) <;> simp [gN, truncVec, h]
    rw [hrew]; exact hm_vA'.ennreal_ofReal.indicator (hm _ (measurableSet_truncBox v hv N))
  have hgN_mono : Monotone gN := fun M N hMN ω ↦ by
    by_cases hM : ∀ i, |v ω i| ≤ (M : ℝ)
    · have hN : ∀ i, |v ω i| ≤ (N : ℝ) := fun i ↦ (hM i).trans (Nat.cast_le.mpr hMN)
      simp [gN, truncVec, hM, hN]
    · simp [gN, truncVec, hM]
  have hgN_sup : (fun ω ↦ ⨆ N, gN N ω) = fun ω ↦ ENNReal.ofReal ((v ω ⬝ᵥ A' ω) ^ 2) := by
    funext ω
    obtain ⟨M, hM⟩ := Finset.univ.exists_max_image (fun i ↦ |v ω i|) Finset.univ_nonempty
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge |v ω M|
    refine le_antisymm (iSup_le fun N ↦ ?_) (le_iSup_of_le N₀ ?_)
    · by_cases h : ∀ i, |v ω i| ≤ (N : ℝ) <;> simp [gN, truncVec, h]
    · have hall : ∀ i, |v ω i| ≤ (N₀ : ℝ) := fun i ↦ (hM.2 i (Finset.mem_univ i)).trans hN₀
      simp [gN, truncVec, hall]
  have h_lint : ∫⁻ ω, ENNReal.ofReal ((v ω ⬝ᵥ A ω) ^ 2) ∂μ ≤
      ENNReal.ofReal (γ * ∫ ω, (v ω ⬝ᵥ A_w ω) ^ 2 ∂μ) := by
    have h_ae_vA : (fun ω ↦ ENNReal.ofReal ((v ω ⬝ᵥ A ω) ^ 2)) =ᵐ[μ]
        fun ω ↦ ENNReal.ofReal ((v ω ⬝ᵥ A' ω) ^ 2) :=
      hAA'.mono fun ω hω ↦ by simp only; rw [hω]
    rw [lintegral_congr_ae h_ae_vA, ← hgN_sup]
    change ∫⁻ ω, ⨆ N, gN N ω ∂μ ≤ _
    rw [lintegral_iSup hgN_meas hgN_mono]
    refine iSup_le fun N ↦ ?_
    have hcN : (fun ω ↦ gN N ω) =ᵐ[μ] fun ω ↦ ENNReal.ofReal ((truncVec v N ω ⬝ᵥ A ω) ^ 2) :=
      hAA'.symm.mono fun ω hω ↦ by simp only [gN]; rw [hω]
    rw [lintegral_congr_ae hcN, ← ofReal_integral_eq_lintegral_ofReal (hint_sq N A hA)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hboundN N)
  have hint_A_sq : Integrable (fun ω ↦ (v ω ⬝ᵥ A ω) ^ 2) μ := by
    refine ⟨hvA_asm.pow 2, ?_⟩
    rw [HasFiniteIntegral, show (fun ω ↦ ‖(v ω ⬝ᵥ A ω) ^ 2‖ₑ) =
        fun ω ↦ ENNReal.ofReal ((v ω ⬝ᵥ A ω) ^ 2) from
      funext fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
    exact h_lint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hvA_asm).mpr hint_A_sq, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ (integral_nonneg fun _ ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_A_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact h_lint

/-- **SEM prediction-risk decomposition**: when $\mathbb{E}[\varepsilon_A A^\top \mid B] = 0$ a.s.
and $v \cdot \varepsilon_A \stackrel{d}{=} v \cdot \varepsilon_O$,
$R_A(\beta) = R_O(\beta) + \mathbb{E}[(v \cdot A)^2]$. -/
theorem sem_predRisk_decomp [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ ε_A A : Ω → Fin (p + 1) → ℝ} (β : Fin p → ℝ)
    (hεA_comp : ∀ r, MemLp (fun ω ↦ ε_A ω r) 2 μ) (hA_comp : ∀ r, MemLp (fun ω ↦ A ω r) 2 μ)
    (hεA : MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ ε_A ω) 2 μ)
    (hA : MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ A ω) 2 μ)
    (hlaw : IdentDistrib (fun ω ↦ semRiskVec B β ω ⬝ᵥ ε_A ω)
      (fun ω ↦ semRiskVec B β ω ⬝ᵥ ε₀ ω) μ μ)
    (hce : ∀ r s, μ[fun ω ↦ ε_A ω r * A ω s | sigmaMatrix B] =ᵐ[μ] 0) :
    predRisk μ (semTarget (semSolution B ε_A A)) (semCovariate (semSolution B ε_A A)) β =
      predRisk μ (semTarget (semSolution B ε₀ 0)) (semCovariate (semSolution B ε₀ 0)) β +
        ∫ ω, (semRiskVec B β ω ⬝ᵥ A ω) ^ 2 ∂μ := by
  have hlaw_sq : ∫ ω, (semRiskVec B β ω ⬝ᵥ ε_A ω) ^ 2 ∂μ =
      ∫ ω, (semRiskVec B β ω ⬝ᵥ ε₀ ω) ^ 2 ∂μ := by
    simpa only [Function.comp_def, id_eq] using (hlaw.comp (measurable_id.pow_const 2)).integral_eq
  rw [predRisk_def, integral_congr_ae (Eventually.of_forall fun ω ↦
      semRiskVec_dotProduct_add_sq B ε_A A β ω),
    integral_dotProduct_add_sq_of_condExp (sigmaMatrix_le hB) (measurable_semRiskVec B β)
      hεA_comp hA_comp hεA hA hce,
    hlaw_sq, predRisk_def]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [semRiskVec_dotProduct_add_sq B ε₀ 0 β ω, Pi.zero_def, add_zero])

/-- Positive semidefiniteness of the covariate second-moment matrix difference
$G_\Delta^A = \mathbb{E}[X^A (X^A)^\top] - \mathbb{E}[X^O (X^O)^\top]$. -/
theorem sem_gramDelta_posSemidef [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ ε A : Ω → Fin (p + 1) → ℝ}
    (hε_comp : ∀ r, MemLp (fun ω ↦ ε ω r) 2 μ) (hA_comp : ∀ r, MemLp (fun ω ↦ A ω r) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hX : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε A) ω j) 2 μ)
    (hlaw : IdentDistrib (fun ω ↦ (B ω, ε ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hce : ∀ r s, μ[fun ω ↦ ε ω r * A ω s | sigmaMatrix B] =ᵐ[μ] 0) :
    (covSecondMoment μ (semCovariate (semSolution B ε A)) -
      covSecondMoment μ (semCovariate (semSolution B ε₀ 0))).PosSemidef := by
  have isSymm_cov (X : Ω → Fin p → ℝ) : (covSecondMoment μ X).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, covSecondMoment_apply]
    rw [show (fun ω ↦ X ω j * X ω i) = fun ω ↦ X ω i * X ω j from funext fun _ ↦ mul_comm _ _]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ((isSymm_cov _).sub (isSymm_cov _))) fun u ↦ ?_
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
  let u' : Fin (p + 1) → ℝ := Fin.cons (0 : ℝ) u
  let vu : Ω → Fin (p + 1) → ℝ := fun ω ↦ u' ᵥ* (1 - B ω)⁻¹
  have hvu_meas : Measurable[sigmaMatrix B] vu :=
    (measurable_vecMul_matrix_inv u').comp (measurable_sigmaMatrix B)
  have hudot (ε' A' : Ω → Fin (p + 1) → ℝ) (ω : Ω) :
      u ⬝ᵥ semCovariate (semSolution B ε' A') ω = vu ω ⬝ᵥ (ε' ω + A' ω) := by
    rw [show vu ω ⬝ᵥ (ε' ω + A' ω) = u' ⬝ᵥ semSolution B ε' A' ω by
      simp [vu, ← Matrix.dotProduct_mulVec, semSolution_def, Matrix.mulVec_add, dotProduct_add]]
    simp [u', dotProduct, Fin.sum_univ_succ, semCovariate_apply]
  have hvε₀ : MemLp (fun ω ↦ vu ω ⬝ᵥ ε₀ ω) 2 μ := by
    rw [show (fun ω ↦ vu ω ⬝ᵥ ε₀ ω) = fun ω ↦ u ⬝ᵥ semCovariate (semSolution B ε₀ 0) ω from
      funext fun ω ↦ by rw [hudot ε₀ 0 ω]; simp]
    exact memLp_finsetSum _ fun j _ ↦ (hX₀ j).const_mul (u j)
  have hlaw_vu : IdentDistrib (fun ω ↦ vu ω ⬝ᵥ ε ω) (fun ω ↦ vu ω ⬝ᵥ ε₀ ω) μ μ := by
    let ψ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ × (Fin (p + 1) → ℝ) → ℝ :=
      fun z ↦ (u' ᵥ* (1 - z.1)⁻¹) ⬝ᵥ z.2
    have hψ : Measurable ψ := Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp ((measurable_vecMul_matrix_inv u').comp measurable_fst)).mul
        ((measurable_pi_apply i).comp measurable_snd)
    exact hlaw.comp hψ
  have hvε : MemLp (fun ω ↦ vu ω ⬝ᵥ ε ω) 2 μ := hlaw_vu.symm.memLp_snd hvε₀
  have hvεA : MemLp (fun ω ↦ vu ω ⬝ᵥ (ε ω + A ω)) 2 μ := by
    rw [show (fun ω ↦ vu ω ⬝ᵥ (ε ω + A ω)) = fun ω ↦ u ⬝ᵥ semCovariate (semSolution B ε A) ω from
      funext fun ω ↦ (hudot ε A ω).symm]
    exact memLp_finsetSum _ fun j _ ↦ (hX j).const_mul (u j)
  have hvA : MemLp (fun ω ↦ vu ω ⬝ᵥ A ω) 2 μ := by
    rw [show (fun ω ↦ vu ω ⬝ᵥ A ω) = fun ω ↦ vu ω ⬝ᵥ (ε ω + A ω) - vu ω ⬝ᵥ ε ω from
      funext fun ω ↦ by rw [dotProduct_add]; ring]
    exact hvεA.sub hvε
  have hlaw_sq : ∫ ω, (vu ω ⬝ᵥ ε ω) ^ 2 ∂μ = ∫ ω, (vu ω ⬝ᵥ ε₀ ω) ^ 2 ∂μ := by
    simpa only [Function.comp_def, id_eq] using
      (hlaw_vu.comp (measurable_id.pow_const 2)).integral_eq
  rw [dotProduct_covSecondMoment_mulVec hX₀ u, dotProduct_covSecondMoment_mulVec hX u,
    show (fun ω ↦ (u ⬝ᵥ semCovariate (semSolution B ε A) ω) ^ 2) =
      fun ω ↦ (vu ω ⬝ᵥ (ε ω + A ω)) ^ 2 from funext fun ω ↦ by rw [hudot],
    show (fun ω ↦ (u ⬝ᵥ semCovariate (semSolution B ε₀ 0) ω) ^ 2) =
      fun ω ↦ (vu ω ⬝ᵥ ε₀ ω) ^ 2 from funext fun ω ↦ by rw [hudot]; simp,
    integral_dotProduct_add_sq_of_condExp (sigmaMatrix_le hB) hvu_meas hε_comp hA_comp hvε hvA hce,
    hlaw_sq]
  linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (vu ω ⬝ᵥ A ω)]

/-- Positive semidefiniteness of the weighted difference-Gram matrix $G_\Delta^w$ for
$w \in \mathcal{W}$. -/
theorem sem_weightedGramDelta_posSemidef [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε₀ : Ω → Fin (p + 1) → ℝ} {ε_env A_env : Fin k → Ω → Fin (p + 1) → ℝ}
    (hε_comp : ∀ i r, MemLp (fun ω ↦ ε_env i ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ)
    (hX : ∀ i j, MemLp (fun ω ↦ semCovariate (semSolution B (ε_env i) (A_env i)) ω j) 2 μ)
    (hlaw : ∀ i, IdentDistrib (fun ω ↦ (B ω, ε_env i ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ)
    (hce : ∀ i r s, μ[fun ω ↦ ε_env i ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    {w : Fin k → ℝ} (hw : w ∈ unitSphereWeights k) :
    (gramDelta μ w (semCovariate (semSolution B ε₀ 0))
      (fun i ↦ semCovariate (semSolution B (ε_env i) (A_env i)))).PosSemidef := by
  rw [show gramDelta μ w (semCovariate (semSolution B ε₀ 0))
      (fun i ↦ semCovariate (semSolution B (ε_env i) (A_env i))) =
      ∑ i : Fin k, (w i ^ 2) •
        (covSecondMoment μ (semCovariate (semSolution B (ε_env i) (A_env i))) -
          covSecondMoment μ (semCovariate (semSolution B ε₀ 0))) by
    rw [gramDelta_def, Finset.sum_congr rfl fun i _ ↦ smul_sub _ _ _, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hw, one_smul]]
  exact Matrix.posSemidef_sum Finset.univ fun i _ ↦
    (sem_gramDelta_posSemidef hB (hε_comp i) (hA_comp i) hX₀ (hX i) (hlaw i) (hce i)).smul
      (sq_nonneg (w i))

lemma posSemidef_covSecondMoment [MeasurableSpace Ω] (μ : Measure Ω) {X : Ω → Fin p → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ) : (covSecondMoment μ X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr ?_)
    fun u ↦ ?_
  · ext i j; simp only [Matrix.transpose_apply, covSecondMoment_apply]
    rw [show (fun ω ↦ X ω j * X ω i) = fun ω ↦ X ω i * X ω j from funext fun _ ↦ mul_comm _ _]
  · simp only [star_trivial]; rw [dotProduct_covSecondMoment_mulVec hX u]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Positive semidefiniteness of $G_+ - G_\Delta = 2 \mathbb{E}[(X^O)^\top X^O]$. -/
theorem sem_gramPlus_sub_gramDelta_posSemidef [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Fin k → ℝ) (X₀ : Ω → Fin p → ℝ) (X : Fin k → Ω → Fin p → ℝ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ X₀ ω j) 2 μ) :
    (gramPlus μ w X₀ X - gramDelta μ w X₀ X).PosSemidef := by
  have heq : gramPlus μ w X₀ X - gramDelta μ w X₀ X = (2 : ℝ) • covSecondMoment μ X₀ := by
    rw [gramPlus_def, gramDelta_def]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [heq]; exact (posSemidef_covSecondMoment μ hX₀).smul (by norm_num)

/-- When $G^i_\Delta$ is positive definite and $\gamma \ge 0$,
$G^i_+ + \gamma G^i_\Delta$ is positive definite. -/
theorem sem_gramPlus_add_smul_gramDelta_posDef [MeasurableSpace Ω] (μ : Measure Ω)
    (X₀ X₁ : Ω → Fin p → ℝ) (hX₀ : ∀ j, MemLp (fun ω ↦ X₀ ω j) 2 μ)
    (hΔ : (covSecondMoment μ X₁ - covSecondMoment μ X₀).PosDef) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((covSecondMoment μ X₀ + covSecondMoment μ X₁) +
      γ • (covSecondMoment μ X₁ - covSecondMoment μ X₀)).PosDef := by
  have heq : (covSecondMoment μ X₀ + covSecondMoment μ X₁) +
      γ • (covSecondMoment μ X₁ - covSecondMoment μ X₀) =
      (2 : ℝ) • covSecondMoment μ X₀ + (1 + γ) • (covSecondMoment μ X₁ - covSecondMoment μ X₀) := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [heq]
  exact Matrix.PosDef.posSemidef_add ((posSemidef_covSecondMoment μ hX₀).smul (by norm_num))
    (hΔ.smul (by linarith))

/-- When $G^i_\Delta = G^i - G^O$ is positive definite and $\tau \ge -1/2$,
$(1 + \tau) G^i - \tau G^O$ is positive definite. -/
theorem sem_one_add_smul_sub_posDef [MeasurableSpace Ω] (μ : Measure Ω)
    (X₀ X₁ : Ω → Fin p → ℝ) (hX₀ : ∀ j, MemLp (fun ω ↦ X₀ ω j) 2 μ)
    (hΔ : (covSecondMoment μ X₁ - covSecondMoment μ X₀).PosDef) {τ : ℝ} (hτ : -1 / 2 ≤ τ) :
    ((1 + τ) • covSecondMoment μ X₁ - τ • covSecondMoment μ X₀).PosDef := by
  have heq : (1 + τ) • covSecondMoment μ X₁ - τ • covSecondMoment μ X₀ =
      covSecondMoment μ X₀ + (1 + τ) • (covSecondMoment μ X₁ - covSecondMoment μ X₀) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [heq]
  exact Matrix.PosDef.posSemidef_add (posSemidef_covSecondMoment μ hX₀) (hΔ.smul (by linarith))

lemma identDistrib_semRiskVec_dotProduct [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} {ε₀ ε' : Ω → Fin (p + 1) → ℝ}
    (β : Fin p → ℝ)
    (hlaw : IdentDistrib (fun ω ↦ (B ω, ε' ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ) :
    IdentDistrib (fun ω ↦ semRiskVec B β ω ⬝ᵥ ε' ω)
      (fun ω ↦ semRiskVec B β ω ⬝ᵥ ε₀ ω) μ μ :=
  hlaw.comp (Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp
      ((measurable_vecMul_matrix_inv (Fin.cons (-1 : ℝ) β)).comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd))

lemma memLp_semRiskVec_dotProduct_eps₀ [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} {ε₀ : Ω → Fin (p + 1) → ℝ} (β : Fin p → ℝ)
    (hY₀ : MemLp (semTarget (semSolution B ε₀ 0)) 2 μ)
    (hX₀ : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε₀ 0) ω j) 2 μ) :
    MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ ε₀ ω) 2 μ := by
  rw [show (fun ω ↦ semRiskVec B β ω ⬝ᵥ ε₀ ω) = fun ω ↦
      -(semTarget (semSolution B ε₀ 0) ω - β ⬝ᵥ semCovariate (semSolution B ε₀ 0) ω) from
    funext fun ω ↦ by
      rw [semRiskVec_def, ← Matrix.dotProduct_mulVec]
      have hsol : semSolution B ε₀ 0 ω = (1 - B ω)⁻¹ *ᵥ ε₀ ω := by simp [semSolution_def]
      rw [← hsol]
      simp [dotProduct, Fin.sum_univ_succ, semTarget_apply, semCovariate_apply]; ring]
  exact (hY₀.sub (memLp_finsetSum _ fun j _ ↦ (hX₀ j).const_mul (β j))).neg

lemma memLp_semRiskVec_dotProduct_env [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} {ε₀ ε A : Ω → Fin (p + 1) → ℝ}
    (β : Fin p → ℝ) (hvε₀ : MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ ε₀ ω) 2 μ)
    (hY : MemLp (semTarget (semSolution B ε A)) 2 μ)
    (hX : ∀ j, MemLp (fun ω ↦ semCovariate (semSolution B ε A) ω j) 2 μ)
    (hlaw : IdentDistrib (fun ω ↦ (B ω, ε ω)) (fun ω ↦ (B ω, ε₀ ω)) μ μ) :
    MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ ε ω) 2 μ ∧
      MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ A ω) 2 μ := by
  have hvε := (identDistrib_semRiskVec_dotProduct β hlaw).symm.memLp_snd hvε₀
  have hsum_mem : MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ (ε ω + A ω)) 2 μ := by
    rw [show (fun ω ↦ semRiskVec B β ω ⬝ᵥ (ε ω + A ω)) = fun ω ↦
        -(semTarget (semSolution B ε A) ω - β ⬝ᵥ semCovariate (semSolution B ε A) ω) from
      funext fun ω ↦ by
        rw [semRiskVec_def, ← Matrix.dotProduct_mulVec, ← semSolution_def]
        simp [dotProduct, Fin.sum_univ_succ, semTarget_apply, semCovariate_apply]; ring]
    exact (hY.sub (memLp_finsetSum _ fun j _ ↦ (hX j).const_mul (β j))).neg
  refine ⟨hvε, ?_⟩
  rw [show (fun ω ↦ semRiskVec B β ω ⬝ᵥ A ω) =
      fun ω ↦ semRiskVec B β ω ⬝ᵥ (ε ω + A ω) - semRiskVec B β ω ⬝ᵥ ε ω from
    funext fun ω ↦ by rw [dotProduct_add]; ring]
  exact hsum_mem.sub hvε

lemma memLp_semRiskVec_dotProduct_weightedShift [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    {A_env : Fin k → Ω → Fin (p + 1) → ℝ} {β : Fin p → ℝ}
    (hvA : ∀ i, MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ A_env i ω) 2 μ) (w : Fin k → ℝ) :
    MemLp (fun ω ↦ semRiskVec B β ω ⬝ᵥ weightedShift A_env w ω) 2 μ := by
  rw [show (fun ω ↦ semRiskVec B β ω ⬝ᵥ weightedShift A_env w ω) =
      fun ω ↦ ∑ i : Fin k, w i * (semRiskVec B β ω ⬝ᵥ A_env i ω) from
    funext fun ω ↦ by
      simp only [weightedShift_def, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring]
  exact memLp_finsetSum _ fun i _ ↦ (hvA i).const_mul (w i)

lemma memLp_weightedShift_coord [MeasurableSpace Ω] {μ : Measure Ω}
    {A_env : Fin k → Ω → Fin (p + 1) → ℝ}
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ) (w : Fin k → ℝ) (r : Fin (p + 1)) :
    MemLp (fun ω ↦ weightedShift A_env w ω r) 2 μ := by
  simp_rw [weightedShift_apply]; exact memLp_finsetSum _ fun i _ ↦ (hA_comp i r).const_mul (w i)

lemma condExp_eps_mul_weightedShift_ae_zero [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    {ε₀ : Ω → Fin (p + 1) → ℝ} {A_env : Fin k → Ω → Fin (p + 1) → ℝ}
    (hε₀_comp : ∀ r, MemLp (fun ω ↦ ε₀ ω r) 2 μ)
    (hA_comp : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hε₀A : ∀ i r s, μ[fun ω ↦ ε₀ ω r * A_env i ω s | sigmaMatrix B] =ᵐ[μ] 0)
    (w : Fin k → ℝ) (r s : Fin (p + 1)) :
    μ[fun ω ↦ ε₀ ω r * weightedShift A_env w ω s | sigmaMatrix B] =ᵐ[μ] 0 := by
  rw [show (fun ω ↦ ε₀ ω r * weightedShift A_env w ω s) =
      ∑ i : Fin k, (w i) • fun ω ↦ ε₀ ω r * A_env i ω s from funext fun ω ↦ by
    simp only [weightedShift_apply, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring]
  have hsum := condExp_finsetSum (μ := μ) (m := sigmaMatrix B) (s := Finset.univ)
    (fun i _ ↦ (integrable_coord_mul' hε₀_comp (hA_comp i) r s).smul (w i))
  have hsmul (i : Fin k) := condExp_smul (μ := μ) (w i) (fun ω ↦ ε₀ ω r * A_env i ω s)
    (sigmaMatrix B)
  filter_upwards [hsum, ae_all_iff.mpr hsmul, ae_all_iff.mpr fun i ↦ hε₀A i r s] with ω h1 h2 h3
  rw [h1]; simp only [Finset.sum_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    have h2i := h2 i; simp only [Pi.smul_apply, smul_eq_mul] at h2i
    rw [h2i, h3 i, Pi.zero_apply, mul_zero]

lemma integral_dotProduct_weightedShift_sq [MeasurableSpace Ω] {μ : Measure Ω}
    {v : Ω → Fin (p + 1) → ℝ} {A_env : Fin k → Ω → Fin (p + 1) → ℝ}
    (hvA : ∀ i, MemLp (fun ω ↦ v ω ⬝ᵥ A_env i ω) 2 μ) (w : Fin k → ℝ) :
    ∫ ω, (v ω ⬝ᵥ weightedShift A_env w ω) ^ 2 ∂μ =
      ∑ i : Fin k, ∑ j : Fin k, (w i * w j) *
        ∫ ω, (v ω ⬝ᵥ A_env i ω) * (v ω ⬝ᵥ A_env j ω) ∂μ := by
  have hpt (ω : Ω) : (v ω ⬝ᵥ weightedShift A_env w ω) ^ 2 =
      ∑ q : Fin k × Fin k, (w q.1 * w q.2) *
        ((v ω ⬝ᵥ A_env q.1 ω) * (v ω ⬝ᵥ A_env q.2 ω)) := by
    have hl : v ω ⬝ᵥ weightedShift A_env w ω = ∑ i : Fin k, w i * (v ω ⬝ᵥ A_env i ω) := by
      simp only [weightedShift_def, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hl, sq, Finset.sum_mul]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt]
  have hint (q : Fin k × Fin k) :
      Integrable (fun ω ↦ (w q.1 * w q.2) * (v ω ⬝ᵥ A_env q.1 ω * v ω ⬝ᵥ A_env q.2 ω)) μ :=
    ((hvA q.1).integrable_mul (hvA q.2)).const_mul _
  rw [integral_finsetSum _ fun q _ ↦ hint q]
  simp_rw [integral_const_mul, Fintype.sum_prod_type]

lemma memLp_and_integral_dotProduct_sq_le [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {v A_w A : Ω → Fin (p + 1) → ℝ} (hv : Measurable[sigmaMatrix B] v)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hAw : ∀ r, MemLp (fun ω ↦ A_w ω r) 2 μ) (hA : ∀ r, MemLp (fun ω ↦ A ω r) 2 μ)
    (hvAw : MemLp (fun ω ↦ v ω ⬝ᵥ A_w ω) 2 μ)
    (hshift : InShiftSpaceDir μ (sigmaMatrix B) γ A_w A) :
    MemLp (fun ω ↦ v ω ⬝ᵥ A ω) 2 μ ∧
      ∫ ω, (v ω ⬝ᵥ A ω) ^ 2 ∂μ ≤ γ * ∫ ω, (v ω ⬝ᵥ A_w ω) ^ 2 ∂μ :=
  memLp_and_integral_dotProduct_sq_le_of_inShiftSpace (sigmaMatrix_le hB) hv hγ hAw hA hvAw hshift

lemma integral_dotProduct_mul_eq_zero_of_condExp [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {v f g : Ω → Fin (p + 1) → ℝ} (hv : Measurable[sigmaMatrix B] v)
    (hf : ∀ r, MemLp (fun ω ↦ f ω r) 2 μ) (hg : ∀ r, MemLp (fun ω ↦ g ω r) 2 μ)
    (hvf : MemLp (fun ω ↦ v ω ⬝ᵥ f ω) 2 μ) (hvg : MemLp (fun ω ↦ v ω ⬝ᵥ g ω) 2 μ)
    (hce : ∀ r s, μ[fun ω ↦ f ω r * g ω s | sigmaMatrix B] =ᵐ[μ] 0) :
    ∫ ω, (v ω ⬝ᵥ f ω) * (v ω ⬝ᵥ g ω) ∂μ = 0 :=
  integral_dotProduct_mul_dotProduct_eq_zero_of_condExp (sigmaMatrix_le hB) hv hf hg hvf hvg hce

end RiskAndGramDecomp

end Papers.arxiv_2307_15350
