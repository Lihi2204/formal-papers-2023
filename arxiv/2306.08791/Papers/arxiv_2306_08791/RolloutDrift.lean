module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2306_08791.AlgorithmOne

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Rollout Model and Quadratic Lyapunov Drift Analysis

Formalizes the stochastic i.i.d. rollout trajectories of Algorithm 1, the rollout history
filtration and quadratic Lyapunov function, the problem-dependent constants `D_1, D_2, D_3`
(`eqn:d1d2d3`), filtration/history independence, the conditional and unconditional quadratic
Lyapunov drift upper bounds (`lemma:drf_prf` and `eqn:ageq0_2`), and the rollout-expectation
virtual-queue stability bound (`lemma:mrtstb`) from Section 4.2 and Appendix D of
`arXiv:2306.08791v3` (`main_v3.tex`, lines 379–465, 517–525,
1234–1241, 1259–1272).

## Main declarations

- `Papers.«arxiv-2306.08791».xSampOfWSeq`, `Papers.«arxiv-2306.08791».ωSampOfWSeq`,
  `Papers.«arxiv-2306.08791».rolloutOmegaVal`
- `Papers.«arxiv-2306.08791».algo1RolloutHist`,
  `Papers.«arxiv-2306.08791».algo1RolloutFiltration`,
  `Papers.«arxiv-2306.08791».algo1Lyapunov`
- `Papers.«arxiv-2306.08791».algo1RolloutQ`, `Papers.«arxiv-2306.08791».algo1RolloutGamma`,
  `Papers.«arxiv-2306.08791».algo1RolloutXVec`
- `Papers.«arxiv-2306.08791».algo1D1`, `Papers.«arxiv-2306.08791».algo1D2`,
  `Papers.«arxiv-2306.08791».algo1D3`
- `Papers.«arxiv-2306.08791».algo1RolloutFiltration_le`,
  `Papers.«arxiv-2306.08791».measurable_algo1RolloutQ_filtration`,
  `Papers.«arxiv-2306.08791».measurable_algo1RolloutGamma_succ_filtration`
- `Papers.«arxiv-2306.08791».integral_rollout_indep_step`
- `Papers.«arxiv-2306.08791».mergedMoment_mem_boxSet_of_mem_achievableSet`
- `Papers.«arxiv-2306.08791».condLyapunovDrift_ae_le`,
  `Papers.«arxiv-2306.08791».lyapunovDrift_xVec_le`,
  `Papers.«arxiv-2306.08791».lyapunovDrift_le`,
  `Papers.«arxiv-2306.08791».max_avg_expected_algo1RolloutGamma_sub_XVec_le`

## Source correspondence

- `main_v3.tex` Section 4.2 (`\label{eqn:d1d2d3}`, `\label{lemma:drf_prf}`, `\label{eqn:ageq0_2}`,
  `\label{lemma:mrtstb}`, lines 379–465, 517–525) and Appendices D (`\label{app:drf_prf}`,
  lines 1234–1241) and F (`\label{app:mrtstb}`, lines 1259–1272).
-/

public section

namespace Papers.arxiv_2306_08791

open MeasureTheory ProbabilityTheory Finset

/-! ### 1. Stochastic i.i.d. Rollout Model -/

/-- Sampled private reward vector `X_A(s + 1)` at rollout step `s`. -/
def xSampOfWSeq {n : ℕ} {ΩT : Type*} (P : ResourcePartition n)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) (ω : ΩT) (j : P.A) : ℝ := WSeq s j.1 ω

theorem xSampOfWSeq_def {n : ℕ} {ΩT : Type*} (P : ResourcePartition n)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) (ω : ΩT) (j : P.A) :
    xSampOfWSeq P WSeq s ω j = WSeq s j.1 ω := (rfl)

/-- Deterministic worst-case weight map turning a reward sample `w : Fin n → ℝ` into `Ω_k`. -/
noncomputable def rolloutOmegaVal {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (w : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k ∈ P.A then 1 else if k ∈ P.B then w k else condMeanReward P μ W z k

theorem rolloutOmegaVal_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (w : Fin n → ℝ) (k : Fin n) :
    rolloutOmegaVal P μ W z w k =
      if k ∈ P.A then 1 else if k ∈ P.B then w k else condMeanReward P μ W z k := (rfl)

/-- Sampled worst-case weight vector `Ω(s + 1)` at rollout step `s`. -/
noncomputable def ωSampOfWSeq {n : ℕ} {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) (ω : ΩT) (k : Fin n) : ℝ :=
  if k ∈ P.A then 1 else if k ∈ P.B then WSeq s k ω else condMeanReward P μ W z k

theorem ωSampOfWSeq_def {n : ℕ} {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) (ω : ΩT) (k : Fin n) :
    ωSampOfWSeq P μ W z WSeq s ω k =
      if k ∈ P.A then 1 else if k ∈ P.B then WSeq s k ω else condMeanReward P μ W z k := (rfl)

@[simp] theorem rolloutOmegaVal_wSeq {n : ℕ} {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) (ω : ΩT) (k : Fin n) :
    rolloutOmegaVal P μ W z (fun j ↦ WSeq s j ω) k = ωSampOfWSeq P μ W z WSeq s ω k := by
  rw [rolloutOmegaVal_def, ωSampOfWSeq_def]

/-- Rollout history up to zero-based step `s`, collecting past private reward realizations
`X(0), ..., X(s - 1)` and worst-case weights `Ω(0), ..., Ω(s)`. -/
noncomputable def algo1RolloutHist {n : ℕ} {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) (ω : ΩT) :
    (Fin s → P.A → ℝ) × (Fin (s + 1) → Fin n → ℝ) :=
  (fun τ ↦ xSampOfWSeq P WSeq τ.1 ω, fun τ ↦ ωSampOfWSeq P μ W z WSeq τ.1 ω)

theorem algo1RolloutHist_def {n : ℕ} {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) (ω : ΩT) :
    algo1RolloutHist P μ W z WSeq s ω =
      (fun τ ↦ xSampOfWSeq P WSeq τ.1 ω, fun τ ↦ ωSampOfWSeq P μ W z WSeq τ.1 ω) := (rfl)

/-- History `σ`-algebra at zero-based step `s`, generated by `algo1RolloutHist`. -/
@[instance_reducible]
noncomputable def algo1RolloutFiltration {n : ℕ} {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) : MeasurableSpace ΩT :=
  MeasurableSpace.comap (algo1RolloutHist P μ W z WSeq s) inferInstance

theorem algo1RolloutFiltration_def {n : ℕ} {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) :
    algo1RolloutFiltration P μ W z WSeq s =
      MeasurableSpace.comap (algo1RolloutHist P μ W z WSeq s) inferInstance := (rfl)

section RolloutDefs
variable {n : ℕ} [NeZero n] {Ω ΩT : Type*} [MeasurableSpace Ω]
  (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
  {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (WSeq : ℕ → Fin n → ΩT → ℝ)

/-- Virtual queue iterate `Q(s + 1)` of Algorithm 1 along rollout trajectory `WSeq`. -/
noncomputable def algo1RolloutQ (s : ℕ) (ω : ΩT) : Fin n → ℝ :=
  algo1Q P (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) V α (condMeanReward P μ W z)
    (fun t ↦ xSampOfWSeq P WSeq t ω) (fun t ↦ ωSampOfWSeq P μ W z WSeq t ω) s

/-- Auxiliary primal iterate `γ(s)` of Algorithm 1 along rollout trajectory `WSeq`. -/
noncomputable def algo1RolloutGamma (s : ℕ) (ω : ΩT) : Fin n → ℝ :=
  algo1Gamma P (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) V α (condMeanReward P μ W z)
    (fun t ↦ xSampOfWSeq P WSeq t ω) (fun t ↦ ωSampOfWSeq P μ W z WSeq t ω) s

/-- Realized indicator/reward vector `x(s + 1)` of Algorithm 1 along rollout trajectory `WSeq`. -/
noncomputable def algo1RolloutXVec (s : ℕ) (ω : ΩT) : Fin n → ℝ :=
  algo1XVec P (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) V α (condMeanReward P μ W z)
    (fun t ↦ xSampOfWSeq P WSeq t ω) (fun t ↦ ωSampOfWSeq P μ W z WSeq t ω) s

/-- Quadratic Lyapunov function `(1 / 2) ∑_j Q_j(s)^2` along rollout trajectory `WSeq`. -/
noncomputable def algo1Lyapunov (s : ℕ) (ω : ΩT) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin n, algo1RolloutQ P μ hW hz V α WSeq s ω j ^ 2

theorem algo1RolloutQ_def (s : ℕ) (ω : ΩT) : algo1RolloutQ P μ hW hz V α WSeq s ω =
    algo1Q P (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) V α (condMeanReward P μ W z)
      (fun t ↦ xSampOfWSeq P WSeq t ω) (fun t ↦ ωSampOfWSeq P μ W z WSeq t ω) s := (rfl)

theorem algo1RolloutGamma_def (s : ℕ) (ω : ΩT) : algo1RolloutGamma P μ hW hz V α WSeq s ω =
    algo1Gamma P (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) V α (condMeanReward P μ W z)
      (fun t ↦ xSampOfWSeq P WSeq t ω) (fun t ↦ ωSampOfWSeq P μ W z WSeq t ω) s := (rfl)

theorem algo1RolloutXVec_def (s : ℕ) (ω : ΩT) : algo1RolloutXVec P μ hW hz V α WSeq s ω =
    algo1XVec P (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) V α (condMeanReward P μ W z)
      (fun t ↦ xSampOfWSeq P WSeq t ω) (fun t ↦ ωSampOfWSeq P μ W z WSeq t ω) s := (rfl)

theorem algo1Lyapunov_def (s : ℕ) (ω : ΩT) : algo1Lyapunov P μ hW hz V α WSeq s ω =
    (1 / 2 : ℝ) * ∑ j : Fin n, algo1RolloutQ P μ hW hz V α WSeq s ω j ^ 2 := (rfl)

@[simp] theorem algo1RolloutQ_zero (ω : ΩT) : algo1RolloutQ P μ hW hz V α WSeq 0 ω = 0 := by
  rw [algo1RolloutQ_def, algo1Q_zero]

@[simp] theorem algo1RolloutGamma_zero (ω : ΩT) : algo1RolloutGamma P μ hW hz V α WSeq 0 ω = 0 := by
  rw [algo1RolloutGamma_def, algo1Gamma_zero]

@[simp] theorem algo1Lyapunov_zero (ω : ΩT) : algo1Lyapunov P μ hW hz V α WSeq 0 ω = 0 := by
  simp [algo1Lyapunov_def]

/-- Nonnegativity of the quadratic Lyapunov function along any rollout trajectory. -/
theorem algo1Lyapunov_nonneg (s : ℕ) (ω : ΩT) :
    0 ≤ algo1Lyapunov P μ hW hz V α WSeq s ω := by
  rw [algo1Lyapunov_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of the virtual queue along any rollout trajectory. -/
theorem algo1RolloutQ_nonneg (s : ℕ) (ω : ΩT) (j : Fin n) :
    0 ≤ algo1RolloutQ P μ hW hz V α WSeq s ω j := algo1Q_nonneg P _ _ V α _ _ _ s j

/-- Every rollout primal iterate `algo1RolloutGamma` belongs to `boxSet P μ W z`. -/
theorem algo1RolloutGamma_mem_boxSet (s : ℕ) (ω : ΩT) :
    algo1RolloutGamma P μ hW hz V α WSeq s ω ∈ boxSet P μ W z :=
  mem_boxSet_iff _ _ _ _ |>.mpr
    (mem_coordBox_iff.mp (algo1Gamma_mem_coordBox P _ _ V α _ _ _ s))

end RolloutDefs

/-! ### 2. Constants `algo1D1`, `algo1D2`, `algo1D3` (`eqn:d1d2d3`) -/

section Constants
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)

/-- Problem-dependent quadratic drift constant
`D_1 = (n - |A|) + (1 / 2) ∑_{j ∈ A} (E_j^2 + E[W_j^2])`. -/
noncomputable def algo1D1 : ℝ := ((n - P.A.card : ℕ) : ℝ) +
  (1 / 2 : ℝ) * ∑ j ∈ P.A, (condMeanReward P μ W z j ^ 2 + ∫ ω, W j ω ^ 2 ∂μ)

/-- Problem-dependent subgradient bound constant
`D_2 = 4|A| + E[‖Ω‖_2^2 | Z = z] + ∑_{j ∈ A^c} 4 E_j^2`. -/
noncomputable def algo1D2 : ℝ := 4 * (P.A.card : ℝ) +
  (∫ ω, ∑ j : Fin n, worstCaseOmega P μ W z j ω ^ 2 ∂μ) +
  ∑ j ∈ P.Ac, 4 * condMeanReward P μ W z j ^ 2

/-- Problem-dependent box-diameter constant `D_3 = (n - |A|) + ∑_{j ∈ A} E_j^2`. -/
noncomputable def algo1D3 : ℝ :=
  ((n - P.A.card : ℕ) : ℝ) + ∑ j ∈ P.A, condMeanReward P μ W z j ^ 2

theorem algo1D1_def : algo1D1 P μ W z = ((n - P.A.card : ℕ) : ℝ) +
    (1 / 2 : ℝ) * ∑ j ∈ P.A, (condMeanReward P μ W z j ^ 2 + ∫ ω, W j ω ^ 2 ∂μ) := (rfl)

theorem algo1D2_def : algo1D2 P μ W z = 4 * (P.A.card : ℝ) +
    (∫ ω, ∑ j : Fin n, worstCaseOmega P μ W z j ω ^ 2 ∂μ) +
    ∑ j ∈ P.Ac, 4 * condMeanReward P μ W z j ^ 2 := (rfl)

theorem algo1D3_def : algo1D3 P μ W z =
    ((n - P.A.card : ℕ) : ℝ) + ∑ j ∈ P.A, condMeanReward P μ W z j ^ 2 := (rfl)

/-- Nonnegativity of `algo1D1`. -/
theorem algo1D1_nonneg : 0 ≤ algo1D1 P μ W z := by
  rw [algo1D1_def]; have h1 : 0 ≤ ((n - P.A.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ j ∈ P.A, (condMeanReward P μ W z j ^ 2 + ∫ ω, W j ω ^ 2 ∂μ) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  positivity

/-- Nonnegativity of `algo1D2`. -/
theorem algo1D2_nonneg : 0 ≤ algo1D2 P μ W z := by
  rw [algo1D2_def]
  have h1 : 0 ≤ ∫ ω, ∑ j : Fin n, worstCaseOmega P μ W z j ω ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ j ∈ P.Ac, 4 * condMeanReward P μ W z j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  positivity

/-- Nonnegativity of `algo1D3`. -/
theorem algo1D3_nonneg : 0 ≤ algo1D3 P μ W z := by
  rw [algo1D3_def]; have h1 : 0 ≤ ((n - P.A.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ j ∈ P.A, condMeanReward P μ W z j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

end Constants

/-! ### 3. Measurability, Integrability, and Filtration Properties of the Rollout -/

private lemma integrable_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hfm : Measurable f) (hgi : Integrable g μ)
    (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ g ω) : Integrable f μ :=
  hgi.mono' hfm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact hle ω)

private lemma integrable_of_sq_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hfm : Measurable f) (hfsq : Integrable (fun ω ↦ f ω ^ 2) μ) : Integrable f μ :=
  ((integrable_const (1 : ℝ)).add hfsq).mono' hfm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f ω| - 1), abs_nonneg (f ω), sq_abs (f ω)])

private lemma integral_map_eq_of_eq {n : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} {X₁ : α → Fin n → ℝ} {X₂ : β → Fin n → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hmap : μ₁.map X₁ = μ₂.map X₂)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ a, Φ (X₁ a) ∂μ₁ = ∫ b, Φ (X₂ b) ∂μ₂ := by
  rw [← integral_map (μ := μ₁) hX₁.aemeasurable hΦ.aestronglyMeasurable,
    ← integral_map (μ := μ₂) hX₂.aemeasurable hΦ.aestronglyMeasurable, hmap]

/-- Coordinatewise measurability of `rolloutOmegaVal`. -/
theorem measurable_rolloutOmegaVal {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) (k : Fin n) :
    Measurable (fun w : Fin n → ℝ ↦ rolloutOmegaVal P μ W z w k) := by
  simp only [rolloutOmegaVal_def]; split_ifs <;>
    [exact measurable_const; exact measurable_pi_apply k; exact measurable_const]

/-- Pointwise nonnegativity of `ωSampOfWSeq` under nonnegative rewards and observations. -/
theorem ωSampOfWSeq_nonneg {n : ℕ} {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) {WSeq : ℕ → Fin n → ΩT → ℝ}
    (hWSeq : ∀ s k ω, 0 ≤ WSeq s k ω) (s : ℕ) (ω : ΩT) (k : Fin n) :
    0 ≤ ωSampOfWSeq P μ W z WSeq s ω k := by
  rw [ωSampOfWSeq_def]; split_ifs <;>
    [exact zero_le_one; exact hWSeq s k ω; exact condMeanReward_nonneg P μ hW hz k]

/-- Coordinatewise measurability of `ωSampOfWSeq`. -/
theorem measurable_ωSampOfWSeq {n : ℕ} {Ω ΩT : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩT]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (z : P.AB → ℝ)
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (s : ℕ) (k : Fin n) : Measurable (ωSampOfWSeq P μ W z WSeq s · k) := by
  simp only [ωSampOfWSeq_def]; split_ifs <;>
    [exact measurable_const; exact hWSeq_meas s k; exact measurable_const]

/-- Coordinatewise box bounds `0 ≤ γ_j ≤ u_j` for `algo1RolloutGamma`. -/
theorem algo1RolloutGamma_bounds {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) (ω : ΩT) (j : Fin n) :
    0 ≤ algo1RolloutGamma P μ hW hz V α WSeq s ω j ∧
      algo1RolloutGamma P μ hW hz V α WSeq s ω j ≤ boxUpper P μ W z j :=
  (mem_boxSet_iff P μ W z).mp (algo1RolloutGamma_mem_boxSet P μ hW hz V α WSeq s ω) j

/-- Expresses `algo1RolloutXVec` directly via `actionXVec` and `thresholdStrategy`. -/
theorem algo1RolloutXVec_eq_actionXVec {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) (ω : ΩT) (j : Fin n) :
    algo1RolloutXVec P μ hW hz V α WSeq s ω j = actionXVec P (xSampOfWSeq P WSeq s ω)
      (thresholdStrategy P (algo1RolloutQ P μ hW hz V α WSeq s ω) 0
        (xSampOfWSeq P WSeq s ω) 0) j := by
  rw [algo1RolloutXVec_def, algo1XVec_def, algo1Action_eq_thresholdStrategy,
    algo1RolloutQ_def]

/-- Partition sum identity for an indicator expression taking `a j` on `P.A` and `b` on `P.Ac`. -/
theorem sum_indicator_A_Ac {n : ℕ} (P : ResourcePartition n) (a : Fin n → ℝ) (b : ℝ) :
    (∑ j : Fin n, if j ∈ P.A then a j else b) = ((n - P.A.card : ℕ) : ℝ) * b + ∑ j ∈ P.A, a j := by
  rw [P.sum_eq_sum_A_add_sum_Ac (fun j ↦ if j ∈ P.A then a j else b), add_comm]
  have hcard : P.Ac.card = n - P.A.card := by have := P.card_A_add_card_Ac; omega
  refine congr_arg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ (P.mem_Ac_iff.mp hj h).elim,
      Finset.sum_const, nsmul_eq_mul, hcard]
  · exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ (h hj).elim

private lemma measurable_actionXVec_strategy {n : ℕ} {P : ResourcePartition n}
    (gA : StrategyA P) (z : P.AB → ℝ) (j : Fin n) :
    Measurable (fun uw : ℝ × (Fin n → ℝ) ↦
      actionXVec P (fun i : P.A ↦ uw.2 i.1) (gA uw.1 (fun i : P.A ↦ uw.2 i.1) z) j) := by
  have hA : Measurable (fun uw : ℝ × (Fin n → ℝ) ↦ fun i : P.A ↦ uw.2 i.1) :=
    Measurable.of_eval fun i : P.A ↦ (measurable_pi_apply i.1).comp measurable_snd
  have hg := gA.measurable_toFun.comp (measurable_fst.prodMk
    (hA.prodMk (measurable_const : Measurable fun _ : ℝ × (Fin n → ℝ) ↦ z)))
  simp only [actionXVec_def]; by_cases hj : j ∈ P.A
  · simp only [hj, ↓reduceDIte]; exact ((measurable_pi_apply (⟨j, hj⟩ : P.A)).comp hA).mul
      (Measurable.ite (hg (measurableSet_singleton j)) measurable_const measurable_const)
  · simp only [hj, ↓reduceDIte]
    exact Measurable.ite (hg (measurableSet_singleton j)) measurable_const measurable_const

/-- Joint measurability of `(Q, w) ↦ thresholdStrategy P Q 0 (w|_A) 0` on `(Fin n → ℝ)²`. -/
theorem measurable_thresholdAction_pi {n : ℕ} [NeZero n] (P : ResourcePartition n) :
    Measurable (fun qw : (Fin n → ℝ) × (Fin n → ℝ) ↦
      thresholdStrategy P qw.1 0 (fun i : P.A ↦ qw.2 i.1) 0) := by
  simp only [thresholdStrategy_apply]; refine measurable_argMaxFin _ fun k ↦ ?_
  by_cases hk : k ∈ P.A
  · simp only [thresholdWeight_of_mem_A _ _ _ hk]
    exact ((measurable_pi_apply k).comp measurable_fst).mul
      ((measurable_pi_apply k).comp measurable_snd)
  · simp only [thresholdWeight_of_notMem_A _ _ _ hk]
    exact (measurable_pi_apply k).comp measurable_fst

private lemma integrable_WSeq_and_integral_eq {n : ℕ} {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] {μ : Measure Ω}
    {μT : Measure ΩT} [IsProbabilityMeasure μT] {W : Fin n → Ω → ℝ}
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (s : ℕ) (k : Fin n) :
    Integrable (WSeq s k) μT ∧ Integrable (fun ω ↦ WSeq s k ω ^ 2) μT ∧
      (∫ ω, WSeq s k ω ^ 2 ∂μT = ∫ ω, W k ω ^ 2 ∂μ) := by
  have hXm := Measurable.of_eval hW_meas; have hXsm := Measurable.of_eval (hWSeq_meas s)
  have hsq_m : Measurable (fun w : Fin n → ℝ ↦ w k ^ 2) := (measurable_pi_apply k).pow_const 2
  have hsq_s : Integrable (fun ω ↦ WSeq s k ω ^ 2) μT :=
    (integrable_map_measure hsq_m.aestronglyMeasurable hXsm.aemeasurable).1 (hWSeq_ident s ▸
      (integrable_map_measure hsq_m.aestronglyMeasurable hXm.aemeasurable).2 (hW_sq k))
  exact ⟨integrable_of_sq_integrable (hWSeq_meas s k) hsq_s, hsq_s,
    integral_map_eq_of_eq hXsm hXm (hWSeq_ident s) hsq_m⟩

/-- Coordinatewise integrability of `ωSampOfWSeq` under square-integrable rewards. -/
theorem integrable_ωSampOfWSeq {n : ℕ} {Ω ΩT : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩT]
    (P : ResourcePartition n) {μ : Measure Ω}
    {μT : Measure ΩT} [IsProbabilityMeasure μT] {W : Fin n → Ω → ℝ}
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (z : P.AB → ℝ) (s : ℕ) (k : Fin n) : Integrable (ωSampOfWSeq P μ W z WSeq s · k) μT := by
  simp only [ωSampOfWSeq_def]; split_ifs
  · exact integrable_const _
  · exact (integrable_WSeq_and_integral_eq hW_meas hW_sq hWSeq_meas hWSeq_ident s k).1
  · exact integrable_const _

/-- Integrability and law-invariance of `∑_j ωSampOfWSeq ... j ^ 2`. -/
theorem integrable_and_integral_sum_ωSampOfWSeq_sq {n : ℕ} {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n)
    {μ : Measure Ω} {μT : Measure ΩT} [IsProbabilityMeasure μT]
    {W : Fin n → Ω → ℝ} (hW_meas : ∀ k, Measurable (W k))
    (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (z : P.AB → ℝ) (s : ℕ) :
    Integrable (fun ω ↦ ∑ j : Fin n, ωSampOfWSeq P μ W z WSeq s ω j ^ 2) μT ∧
      (∫ ω, ∑ j : Fin n, ωSampOfWSeq P μ W z WSeq s ω j ^ 2 ∂μT) =
        ∫ ω, ∑ j : Fin n, worstCaseOmega P μ W z j ω ^ 2 ∂μ := by
  refine ⟨integrable_finsetSum _ fun j _ ↦ ?_, ?_⟩
  · simp only [ωSampOfWSeq_def]; split_ifs
    · exact integrable_const _
    · exact (integrable_WSeq_and_integral_eq hW_meas hW_sq hWSeq_meas hWSeq_ident s j).2.1
    · exact integrable_const _
  · let Φ : (Fin n → ℝ) → ℝ := fun w ↦ ∑ j : Fin n, rolloutOmegaVal P μ W z w j ^ 2
    have hΦm : Measurable Φ :=
      Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_rolloutOmegaVal P μ W z j).pow_const 2
    exact (integral_map_eq_of_eq (Measurable.of_eval (hWSeq_meas s))
      (Measurable.of_eval hW_meas) (hWSeq_ident s) hΦm).trans
      (integral_congr_ae (ae_of_all _ fun ω ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [rolloutOmegaVal_def, worstCaseOmega_def]))

/-- Law-invariance of `∫ max_k (y_k Ω_k(s+1))` under identically distributed rollout steps. -/
theorem integral_sup_ωSampOfWSeq_eq {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n)
    {μ : Measure Ω} {μT : Measure ΩT}
    {W : Fin n → Ω → ℝ} (hW_meas : ∀ k, Measurable (W k))
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (z : P.AB → ℝ) (s : ℕ) (y : Fin n → ℝ) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin n ↦ y k * ωSampOfWSeq P μ W z WSeq s ω k) ∂μT) =
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * y j) ∂μ := by
  let Φ : (Fin n → ℝ) → ℝ := fun w ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ y k * rolloutOmegaVal P μ W z w k
  have hΦm : Measurable Φ := by
    convert Finset.measurable_sup' Finset.univ_nonempty
      (f := fun k (w : Fin n → ℝ) ↦ y k * rolloutOmegaVal P μ W z w k)
      (fun k _ ↦ measurable_const.mul (measurable_rolloutOmegaVal P μ W z k)) using 1
    ext w; simp [Φ, Finset.sup'_apply]
  exact (integral_map_eq_of_eq (Measurable.of_eval (hWSeq_meas s))
    (Measurable.of_eval hW_meas) (hWSeq_ident s) hΦm).trans
    (integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [Φ]; congr 1; ext j; rw [mul_comm, rolloutOmegaVal_def, worstCaseOmega_def]))

private abbrev RolloutStep (n : ℕ) := ℝ × (Fin n → ℝ)
private def stepRV {n : ℕ} {ΩT : Type*} (WSeq : ℕ → Fin n → ΩT → ℝ)
    (UASeq : ℕ → ΩT → ℝ) (s : ℕ) (ω : ΩT) : RolloutStep n := (UASeq s ω, fun k ↦ WSeq s k ω)
private def histRV {n : ℕ} {ΩT : Type*} (WSeq : ℕ → Fin n → ΩT → ℝ)
    (UASeq : ℕ → ΩT → ℝ) (s : ℕ) (ω : ΩT) : Finset.range s → RolloutStep n :=
  fun t ↦ stepRV WSeq UASeq t.1 ω

private lemma measurable_stepRV {n : ℕ} {ΩT : Type*} [MeasurableSpace ΩT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} {UASeq : ℕ → ΩT → ℝ}
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hUASeq_meas : ∀ s, Measurable (UASeq s))
    (s : ℕ) : Measurable (stepRV WSeq UASeq s) :=
  (hUASeq_meas s).prodMk (Measurable.of_eval (hWSeq_meas s))

private lemma indepFun_stepRV_histRV {n : ℕ} {ΩT : Type*} [MeasurableSpace ΩT]
    {μT : Measure ΩT} {WSeq : ℕ → Fin n → ΩT → ℝ} {UASeq : ℕ → ΩT → ℝ}
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hUASeq_meas : ∀ s, Measurable (UASeq s))
    (hRollout_indep : iIndepFun (fun s ω ↦ (UASeq s ω, fun k : Fin n ↦ WSeq s k ω)) μT)
    (s : ℕ) : IndepFun (stepRV WSeq UASeq s) (histRV WSeq UASeq s) μT := by
  have h := (hRollout_indep.indepFun_finset {s} (Finset.range s)
    (Finset.disjoint_singleton_left.mpr (by simp))
    (measurable_stepRV hWSeq_meas hUASeq_meas)).comp
    (measurable_pi_apply (⟨s, Finset.mem_singleton_self s⟩ : ({s} : Finset ℕ))) measurable_id
  exact h

private noncomputable def histAlgo1 {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ) :
    ∀ s : ℕ, (Finset.range s → RolloutStep n) → (Fin n → ℝ) × (Fin n → ℝ)
  | 0, _ => (0, 0)
  | s + 1, h =>
    let prev := histAlgo1 P μ hW hz V α s fun t ↦
      h ⟨t.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp t.2))⟩
    let stepS := h ⟨s, Finset.self_mem_range_succ s⟩
    let xS : P.A → ℝ := fun j ↦ stepS.2 j.1
    let gNext := p3Sol (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) α V prev.1
      (onlineSubgrad P (condMeanReward P μ W z) (rolloutOmegaVal P μ W z stepS.2) prev.2) prev.2
    let xCur := actionXVec P xS (thresholdStrategy P prev.1 0 xS 0)
    (fun j ↦ max (prev.1 j + gNext j - xCur j) 0, gNext)

private lemma histAlgo1_eq_rollout {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) (WSeq : ℕ → Fin n → ΩT → ℝ) (UASeq : ℕ → ΩT → ℝ) (s : ℕ) (ω : ΩT) :
    histAlgo1 P μ hW hz V α s (histRV WSeq UASeq s ω) =
      (algo1RolloutQ P μ hW hz V α WSeq s ω, algo1RolloutGamma P μ hW hz V α WSeq s ω) := by
  induction s with
  | zero => simp only [histAlgo1, algo1RolloutQ_zero, algo1RolloutGamma_zero]
  | succ s ih =>
    have hprev : (histAlgo1 P μ hW hz V α s fun t ↦
        histRV WSeq UASeq (s + 1) ω
          ⟨t.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp t.2))⟩) =
        (algo1RolloutQ P μ hW hz V α WSeq s ω, algo1RolloutGamma P μ hW hz V α WSeq s ω) := ih
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · simp only [histAlgo1, hprev, algo1RolloutQ_def, algo1Q_succ, algo1Gamma_succ, algo1XVec_def]
      rw [algo1Action_eq_thresholdStrategy _ _ _ _ _ _ _ _ _ 0 0]; rfl
    · simp only [histAlgo1, hprev, algo1RolloutGamma_def, algo1Gamma_succ]; rfl

private lemma measurable_thresholdAction_A {n : ℕ} [NeZero n] (P : ResourcePartition n) :
    Measurable (fun qx : (Fin n → ℝ) × (P.A → ℝ) ↦ thresholdStrategy P qx.1 0 qx.2 0) := by
  simp only [thresholdStrategy_apply]; refine measurable_argMaxFin _ fun k ↦ ?_
  by_cases hk : k ∈ P.A
  · simp only [thresholdWeight_of_mem_A _ _ _ hk]
    exact ((measurable_pi_apply k).comp measurable_fst).mul
      ((measurable_pi_apply (⟨k, hk⟩ : P.A)).comp measurable_snd)
  · simp only [thresholdWeight_of_notMem_A _ _ _ hk]
    exact (measurable_pi_apply k).comp measurable_fst

private lemma measurable_actionXVec_A {n : ℕ} [NeZero n] (P : ResourcePartition n) :
    Measurable (fun qx : (Fin n → ℝ) × (P.A → ℝ) ↦
      actionXVec P qx.2 (thresholdStrategy P qx.1 0 qx.2 0)) := by
  have hact := measurable_thresholdAction_A P
  refine Measurable.of_eval fun j ↦ ?_; simp only [actionXVec_def]; by_cases hj : j ∈ P.A
  · simp only [hj, ↓reduceDIte]
    exact ((measurable_pi_apply (⟨j, hj⟩ : P.A)).comp measurable_snd).mul
      (Measurable.ite (hact (measurableSet_singleton j)) measurable_const measurable_const)
  · simp only [hj, ↓reduceDIte]
    exact Measurable.ite (hact (measurableSet_singleton j)) measurable_const measurable_const

private lemma measurable_p3Sol_onlineSubgrad {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      p3Sol (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) α V p.1
        (onlineSubgrad P (condMeanReward P μ W z) p.2.1 p.2.2) p.2.2) := by
  have hq : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1) := measurable_fst
  have hω : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hγ : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  have harg : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      argMaxFin fun k : Fin n ↦ p.2.2 k * p.2.1 k) :=
    measurable_argMaxFin _ fun k ↦
      ((measurable_pi_apply k).comp hγ).mul ((measurable_pi_apply k).comp hω)
  refine Measurable.of_eval fun j ↦ ?_; simp only [p3Sol_def, Set.coe_projIcc]
  refine measurable_const.max (measurable_const.min ?_)
  have hsubg : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      onlineSubgrad P (condMeanReward P μ W z) p.2.1 p.2.2 j) := by
    simp only [onlineSubgrad_def]
    exact measurable_const.sub ((measurable_const.mul
      (Measurable.ite (harg (measurableSet_singleton j)) measurable_const measurable_const)).mul
        ((measurable_pi_apply j).comp hω))
  exact ((measurable_pi_apply j).comp hγ).sub
    (((measurable_const.mul hsubg).add ((measurable_pi_apply j).comp hq)).div_const _)

private lemma measurable_histAlgo1 {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (s : ℕ) :
    Measurable (histAlgo1 P μ hW hz V α s) := by
  induction s with
  | zero => exact measurable_const
  | succ s ih =>
    have hprev : Measurable (fun h : Finset.range (s + 1) → RolloutStep n ↦
        histAlgo1 P μ hW hz V α s fun t ↦
          h ⟨t.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp t.2))⟩) :=
      ih.comp (Measurable.of_eval fun t : Finset.range s ↦
        measurable_pi_apply (⟨t.1, Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp t.2))⟩ : Finset.range (s + 1)))
    have hprevQ := measurable_fst.comp hprev; have hprevG := measurable_snd.comp hprev
    have hstepS : Measurable (fun h : Finset.range (s + 1) → RolloutStep n ↦
        (h ⟨s, Finset.self_mem_range_succ s⟩).2) :=
      measurable_snd.comp
        (measurable_pi_apply (⟨s, Finset.self_mem_range_succ s⟩ : Finset.range (s + 1)))
    have hxS : Measurable (fun h : Finset.range (s + 1) → RolloutStep n ↦
        fun j : P.A ↦ (h ⟨s, Finset.self_mem_range_succ s⟩).2 j.1) :=
      Measurable.of_eval fun j ↦ (measurable_pi_apply j.1).comp hstepS
    have hωS : Measurable (fun (h : Finset.range (s + 1) → RolloutStep n) (k : Fin n) ↦
        rolloutOmegaVal P μ W z (h ⟨s, Finset.self_mem_range_succ s⟩).2 k) :=
      Measurable.of_eval fun k ↦ (measurable_rolloutOmegaVal P μ W z k).comp hstepS
    have hgNext := (measurable_p3Sol_onlineSubgrad P μ hW hz V α).comp
      (hprevQ.prodMk (hωS.prodMk hprevG))
    have hxCur := (measurable_actionXVec_A P).comp (hprevQ.prodMk hxS)
    refine Measurable.prodMk (Measurable.of_eval fun j ↦ ?_) hgNext
    exact (((measurable_pi_apply j).comp hprevQ).add ((measurable_pi_apply j).comp hgNext)).sub
      ((measurable_pi_apply j).comp hxCur) |>.max measurable_const

/-- Measurability of the rollout queue `algo1RolloutQ` and primal iterate `algo1RolloutGamma`. -/
theorem measurable_algo1RolloutQ_gamma {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (s : ℕ) :
    Measurable (algo1RolloutQ P μ hW hz V α WSeq s) ∧
      Measurable (algo1RolloutGamma P μ hW hz V α WSeq s) := by
  let U0 : ℕ → ΩT → ℝ := fun _ _ ↦ 0
  have hcomp := (measurable_histAlgo1 P μ hW hz V α s).comp
    (Measurable.of_eval fun t : Finset.range s ↦
      measurable_stepRV (UASeq := U0) hWSeq_meas (fun _ ↦ measurable_const) t.1)
  have h1 : algo1RolloutQ P μ hW hz V α WSeq s = fun ω ↦
      (histAlgo1 P μ hW hz V α s (histRV WSeq U0 s ω)).1 := by ext ω; rw [histAlgo1_eq_rollout]
  have h2 : algo1RolloutGamma P μ hW hz V α WSeq s = fun ω ↦
      (histAlgo1 P μ hW hz V α s (histRV WSeq U0 s ω)).2 := by ext ω; rw [histAlgo1_eq_rollout]
  exact ⟨h1 ▸ measurable_fst.comp hcomp, h2 ▸ measurable_snd.comp hcomp⟩

/-- The rollout history filtration at step `s` is a sub-`σ`-algebra of the ambient
`σ`-algebra on `ΩT`. -/
theorem algo1RolloutFiltration_le {n : ℕ} {Ω ΩT : Type*}
    [MeasurableSpace Ω] [mΩT : MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    (W : Fin n → Ω → ℝ) (z : P.AB → ℝ) {WSeq : ℕ → Fin n → ΩT → ℝ}
    (hWSeq_meas : ∀ t k, Measurable (WSeq t k)) (s : ℕ) :
    algo1RolloutFiltration P μ W z WSeq s ≤ mΩT := by
  rw [algo1RolloutFiltration_def]
  refine Measurable.comap_le (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun τ ↦ Measurable.of_eval fun j ↦ hWSeq_meas τ.1 j.1
  · exact Measurable.of_eval fun τ ↦ Measurable.of_eval fun k ↦
      measurable_ωSampOfWSeq P μ W z hWSeq_meas τ.1 k

private noncomputable def algo1StateFromHist {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ) :
    ∀ s : ℕ, (Fin s → P.A → ℝ) × (Fin s → Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)
  | 0, _ => (0, 0)
  | s + 1, h =>
    let prev := algo1StateFromHist P μ hW hz V α s
      (fun τ ↦ h.1 ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩, fun τ ↦ h.2 ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩)
    let xS := h.1 ⟨s, Nat.lt_succ_self s⟩
    let ωS := h.2 ⟨s, Nat.lt_succ_self s⟩
    let gNext := p3Sol (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) α V prev.1
      (onlineSubgrad P (condMeanReward P μ W z) ωS prev.2) prev.2
    let xCur := actionXVec P xS (thresholdStrategy P prev.1 0 xS 0)
    (fun j ↦ max (prev.1 j + gNext j - xCur j) 0, gNext)

private lemma algo1StateFromHist_eq_rollout {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) (ω : ΩT) :
    algo1StateFromHist P μ hW hz V α s
        (fun τ : Fin s ↦ xSampOfWSeq P WSeq τ.1 ω,
         fun τ : Fin s ↦ ωSampOfWSeq P μ W z WSeq τ.1 ω) =
      (algo1RolloutQ P μ hW hz V α WSeq s ω, algo1RolloutGamma P μ hW hz V α WSeq s ω) := by
  induction s with
  | zero => simp only [algo1StateFromHist, algo1RolloutQ_zero, algo1RolloutGamma_zero]
  | succ s ih =>
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · simp only [algo1StateFromHist, ih, algo1RolloutQ_def, algo1Q_succ, algo1Gamma_succ,
        algo1XVec_def]
      rw [algo1Action_eq_thresholdStrategy _ _ _ _ _ _ _ _ _ 0 0]; rfl
    · simp only [algo1StateFromHist, ih, algo1RolloutGamma_def, algo1Gamma_succ]; rfl

private lemma measurable_algo1StateFromHist {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (s : ℕ) :
    Measurable (algo1StateFromHist P μ hW hz V α s) := by
  induction s with
  | zero => exact measurable_const
  | succ s ih =>
    have hprev : Measurable (fun h : (Fin (s + 1) → P.A → ℝ) × (Fin (s + 1) → Fin n → ℝ) ↦
        algo1StateFromHist P μ hW hz V α s
          (fun τ ↦ h.1 ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩,
           fun τ ↦ h.2 ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩)) :=
      ih.comp ((Measurable.of_eval fun τ : Fin s ↦
          (measurable_pi_apply (⟨τ.1, Nat.lt_succ_of_lt τ.2⟩ : Fin (s + 1))).comp
            measurable_fst).prodMk
        (Measurable.of_eval fun τ : Fin s ↦
          (measurable_pi_apply (⟨τ.1, Nat.lt_succ_of_lt τ.2⟩ : Fin (s + 1))).comp
            measurable_snd))
    have hxS : Measurable (fun h : (Fin (s + 1) → P.A → ℝ) × (Fin (s + 1) → Fin n → ℝ) ↦
        h.1 ⟨s, Nat.lt_succ_self s⟩) :=
      (measurable_pi_apply (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1))).comp measurable_fst
    have hωS : Measurable (fun h : (Fin (s + 1) → P.A → ℝ) × (Fin (s + 1) → Fin n → ℝ) ↦
        h.2 ⟨s, Nat.lt_succ_self s⟩) :=
      (measurable_pi_apply (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1))).comp measurable_snd
    have hgNext := (measurable_p3Sol_onlineSubgrad P μ hW hz V α).comp
      ((measurable_fst.comp hprev).prodMk (hωS.prodMk (measurable_snd.comp hprev)))
    have hxCur := (measurable_actionXVec_A P).comp ((measurable_fst.comp hprev).prodMk hxS)
    refine Measurable.prodMk (Measurable.of_eval fun j ↦ ?_) hgNext
    exact (((measurable_pi_apply j).comp (measurable_fst.comp hprev)).add
      ((measurable_pi_apply j).comp hgNext)).sub
      ((measurable_pi_apply j).comp hxCur) |>.max measurable_const

private lemma measurable_algo1StatePrefix {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (s : ℕ) :
    Measurable (fun h : (Fin s → P.A → ℝ) × (Fin (s + 1) → Fin n → ℝ) ↦
      algo1StateFromHist P μ hW hz V α s
        (h.1, fun τ ↦ h.2 ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩)) :=
  (measurable_algo1StateFromHist P μ hW hz V α s).comp
    (measurable_fst.prodMk (Measurable.of_eval fun τ : Fin s ↦
      (measurable_pi_apply (⟨τ.1, Nat.lt_succ_of_lt τ.2⟩ : Fin (s + 1))).comp measurable_snd))

/-- The virtual queue `algo1RolloutQ ... s` is measurable with respect to the step-`s`
rollout history filtration. -/
theorem measurable_algo1RolloutQ_filtration {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) :
    Measurable[algo1RolloutFiltration P μ W z WSeq s]
      (algo1RolloutQ P μ hW hz V α WSeq s) := by
  let Φ : (Fin s → P.A → ℝ) × (Fin (s + 1) → Fin n → ℝ) → Fin n → ℝ := fun h ↦
    (algo1StateFromHist P μ hW hz V α s
      (h.1, fun τ ↦ h.2 ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩)).1
  have hΦ : Measurable Φ := measurable_fst.comp (measurable_algo1StatePrefix P μ hW hz V α s)
  have heq : algo1RolloutQ P μ hW hz V α WSeq s = Φ ∘ algo1RolloutHist P μ W z WSeq s := by
    ext ω j
    simp only [Φ, Function.comp_apply, algo1RolloutHist_def, algo1StateFromHist_eq_rollout]
  rw [heq, algo1RolloutFiltration_def]
  exact hΦ.comp (measurable_iff_comap_le.mpr le_rfl)

/-- The primal iterate `algo1RolloutGamma ... (s + 1)` is measurable with respect to the
step-`s` rollout history filtration. -/
theorem measurable_algo1RolloutGamma_succ_filtration {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) (WSeq : ℕ → Fin n → ΩT → ℝ) (s : ℕ) :
    Measurable[algo1RolloutFiltration P μ W z WSeq s]
      (algo1RolloutGamma P μ hW hz V α WSeq (s + 1)) := by
  let st : (Fin s → P.A → ℝ) × (Fin (s + 1) → Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) := fun h ↦
    algo1StateFromHist P μ hW hz V α s (h.1, fun τ ↦ h.2 ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩)
  let Φ : (Fin s → P.A → ℝ) × (Fin (s + 1) → Fin n → ℝ) → Fin n → ℝ := fun h ↦
    p3Sol (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) α V (st h).1
      (onlineSubgrad P (condMeanReward P μ W z) (h.2 ⟨s, Nat.lt_succ_self s⟩) (st h).2) (st h).2
  have hst : Measurable st := measurable_algo1StatePrefix P μ hW hz V α s
  have hΦ : Measurable Φ := (measurable_p3Sol_onlineSubgrad P μ hW hz V α).comp
    ((measurable_fst.comp hst).prodMk
      (((measurable_pi_apply (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1))).comp measurable_snd).prodMk
        (measurable_snd.comp hst)))
  have heq : algo1RolloutGamma P μ hW hz V α WSeq (s + 1) =
      Φ ∘ algo1RolloutHist P μ W z WSeq s := by
    ext ω j
    simp only [Φ, st, Function.comp_apply, algo1RolloutHist_def, algo1StateFromHist_eq_rollout,
      algo1RolloutGamma_def, algo1Gamma_succ, algo1RolloutQ_def]
  rw [heq, algo1RolloutFiltration_def]
  exact hΦ.comp (measurable_iff_comap_le.mpr le_rfl)

private lemma algo1RolloutQ_le_mul {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (j : Fin n) (ω : ΩT) (s : ℕ) :
    algo1RolloutQ P μ hW hz V α WSeq s ω j ≤ (s : ℝ) * boxUpper P μ W z j := by
  have hgrow := algo1Q_succ_le_add P (boxUpper P μ W z) (boxUpper_nonneg P μ hW hz) V α
    (condMeanReward P μ W z) (fun t ↦ xSampOfWSeq P WSeq t ω)
    (fun t ↦ ωSampOfWSeq P μ W z WSeq t ω) (fun t k ↦ hWSeq_nonneg t k.1 ω)
  induction s with
  | zero => simp
  | succ s ih =>
    rw [algo1RolloutQ_def] at ih ⊢; have h1 := hgrow s j; rw [Nat.cast_add, Nat.cast_one]; linarith

/-- Integrability of `algo1RolloutQ` and its square under any finite rollout measure. -/
theorem integrable_algo1RolloutQ_and_sq {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) {μT : Measure ΩT} [IsFiniteMeasure μT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω) (s : ℕ) (j : Fin n) :
    Integrable (fun ω ↦ algo1RolloutQ P μ hW hz V α WSeq s ω j) μT ∧
      Integrable (fun ω ↦ algo1RolloutQ P μ hW hz V α WSeq s ω j ^ 2) μT := by
  have hm := (measurable_pi_apply j).comp (measurable_algo1RolloutQ_gamma P μ hW hz V α
    hWSeq_meas s).1
  refine ⟨integrable_of_nonneg_le hm (integrable_const ((s : ℝ) * boxUpper P μ W z j))
      (fun ω ↦ algo1RolloutQ_nonneg P μ hW hz V α WSeq s ω j)
      (fun ω ↦ algo1RolloutQ_le_mul P μ hW hz V α hWSeq_nonneg j ω s),
    integrable_of_nonneg_le (hm.pow_const 2)
      (integrable_const (((s : ℝ) * boxUpper P μ W z j) ^ 2)) (fun _ ↦ sq_nonneg _)
      (fun ω ↦ pow_le_pow_left₀ (algo1RolloutQ_nonneg P μ hW hz V α WSeq s ω j)
        (algo1RolloutQ_le_mul P μ hW hz V α hWSeq_nonneg j ω s) 2)⟩

/-- Integrability of `algo1RolloutGamma` under any finite rollout measure. -/
theorem integrable_algo1RolloutGamma {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) {μT : Measure ΩT} [IsFiniteMeasure μT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (s : ℕ) (j : Fin n) : Integrable (fun ω ↦ algo1RolloutGamma P μ hW hz V α WSeq s ω j) μT :=
  integrable_of_nonneg_le ((measurable_pi_apply j).comp
      (measurable_algo1RolloutQ_gamma P μ hW hz V α hWSeq_meas s).2)
    (integrable_const (boxUpper P μ W z j))
    (fun ω ↦ (algo1RolloutGamma_bounds P μ hW hz V α WSeq s ω j).1)
    (fun ω ↦ (algo1RolloutGamma_bounds P μ hW hz V α WSeq s ω j).2)

private lemma integrable_rollout_actionXVec {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n)
    {μ : Measure Ω} {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    {μT : Measure ΩT} [IsProbabilityMeasure μT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    {act : ΩT → Fin n} (hactm : Measurable act) (s : ℕ) (j : Fin n) :
    Integrable (fun ω ↦ actionXVec P (xSampOfWSeq P WSeq s ω) (act ω) j) μT ∧
      Integrable (fun ω ↦ algo1RolloutQ P μ hW hz V α WSeq s ω j *
        actionXVec P (xSampOfWSeq P WSeq s ω) (act ω) j) μT := by
  have hQm := (measurable_pi_apply j).comp (measurable_algo1RolloutQ_gamma P μ hW hz V α
    hWSeq_meas s).1
  have hxm : Measurable (fun ω ↦ actionXVec P (xSampOfWSeq P WSeq s ω) (act ω) j) := by
    simp only [actionXVec_def, xSampOfWSeq_def]; by_cases hj : j ∈ P.A
    · simp only [hj, ↓reduceDIte]; exact (hWSeq_meas s j).mul
        (Measurable.ite (hactm (measurableSet_singleton j)) measurable_const measurable_const)
    · simp only [hj, ↓reduceDIte]
      exact Measurable.ite (hactm (measurableSet_singleton j)) measurable_const measurable_const
  let boundX : ΩT → ℝ := if j ∈ P.A then WSeq s j else fun _ ↦ 1
  have hboundX_int : Integrable boundX μT := by
    dsimp only [boundX]; split_ifs
    · exact (integrable_WSeq_and_integral_eq hW_meas hW_sq hWSeq_meas hWSeq_ident s j).1
    · exact integrable_const 1
  have hx_bd : ∀ ω, 0 ≤ actionXVec P (xSampOfWSeq P WSeq s ω) (act ω) j ∧
      actionXVec P (xSampOfWSeq P WSeq s ω) (act ω) j ≤ boundX ω := fun ω ↦ by
    refine ⟨actionXVec_nonneg P (fun k ↦ hWSeq_nonneg s k.1 ω) _ j, ?_⟩
    simp only [actionXVec_def, xSampOfWSeq_def, boundX]
    by_cases hj : j ∈ P.A <;> simp only [hj, ↓reduceDIte, ↓reduceIte]
    · split_ifs <;> linarith [hWSeq_nonneg s j ω]
    · split_ifs <;> norm_num
  have hx_int := integrable_of_nonneg_le hxm hboundX_int (fun ω ↦ (hx_bd ω).1) (fun ω ↦ (hx_bd ω).2)
  exact ⟨hx_int, integrable_of_nonneg_le (hQm.mul hxm)
    (hx_int.const_mul ((s : ℝ) * boxUpper P μ W z j))
    (fun ω ↦ mul_nonneg (algo1RolloutQ_nonneg P μ hW hz V α WSeq s ω j) (hx_bd ω).1)
    (fun ω ↦ mul_le_mul_of_nonneg_right
      (algo1RolloutQ_le_mul P μ hW hz V α hWSeq_nonneg j ω s) (hx_bd ω).1)⟩

/-- Integrability of `algo1RolloutGamma`, `algo1RolloutXVec`, and their products with
`algo1RolloutQ`. -/
theorem integrable_algo1RolloutGamma_and_XVec {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n)
    {μ : Measure Ω} {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    {μT : Measure ΩT} [IsProbabilityMeasure μT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} (hWSeq_meas : ∀ s k, Measurable (WSeq s k))
    (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (s : ℕ) (j : Fin n) :
    Integrable (fun ω ↦ algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j) μT ∧
      Integrable (fun ω ↦ algo1RolloutXVec P μ hW hz V α WSeq s ω j) μT ∧
      Integrable (fun ω ↦ algo1RolloutQ P μ hW hz V α WSeq s ω j *
        algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j) μT ∧
      Integrable (fun ω ↦ algo1RolloutQ P μ hW hz V α WSeq s ω j *
        algo1RolloutXVec P μ hW hz V α WSeq s ω j) μT := by
  have hQm := (measurable_pi_apply j).comp (measurable_algo1RolloutQ_gamma P μ hW hz V α
    hWSeq_meas s).1
  have hγm := (measurable_pi_apply j).comp (measurable_algo1RolloutQ_gamma P μ hW hz V α
    hWSeq_meas (s + 1)).2
  have hQint := (integrable_algo1RolloutQ_and_sq P μ hW hz V α (μT := μT)
    hWSeq_meas hWSeq_nonneg s j).1
  have hactm := (measurable_thresholdAction_pi P).comp
    ((measurable_algo1RolloutQ_gamma P μ hW hz V α hWSeq_meas s).1.prodMk
      (Measurable.of_eval (hWSeq_meas s)))
  have hx := integrable_rollout_actionXVec P hW hW_meas hW_sq hz V α hWSeq_meas hWSeq_nonneg
    hWSeq_ident hactm s j
  have hx1 : Integrable (fun ω ↦ algo1RolloutXVec P μ hW hz V α WSeq s ω j) μT := by
    simp only [algo1RolloutXVec_eq_actionXVec]; exact hx.1
  have hx2 : Integrable (fun ω ↦ algo1RolloutQ P μ hW hz V α WSeq s ω j *
      algo1RolloutXVec P μ hW hz V α WSeq s ω j) μT := by
    simp only [algo1RolloutXVec_eq_actionXVec]; exact hx.2
  have hQγ := integrable_of_nonneg_le (hQm.mul hγm) (hQint.const_mul (boxUpper P μ W z j))
    (fun ω ↦ mul_nonneg (algo1RolloutQ_nonneg P μ hW hz V α WSeq s ω j)
      (algo1RolloutGamma_bounds P μ hW hz V α WSeq (s + 1) ω j).1)
    (fun ω ↦ by
      rw [mul_comm (boxUpper P μ W z j)]
      exact mul_le_mul_of_nonneg_left
        (algo1RolloutGamma_bounds P μ hW hz V α WSeq (s + 1) ω j).2
        (algo1RolloutQ_nonneg P μ hW hz V α WSeq s ω j))
  exact ⟨integrable_algo1RolloutGamma P μ hW hz V α hWSeq_meas (s + 1) j, hx1, hQγ, hx2⟩

/-- Tower/Fubini disintegration of any integrable functional `Ψ (Q(s), γ(s)) (W(s))` using
independence of step `s` from the history before `s`. -/
theorem integral_rollout_indep_step {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (V α : ℝ) {μT : Measure ΩT} [IsProbabilityMeasure μT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} {UASeq : ℕ → ΩT → ℝ}
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hUASeq_meas : ∀ s, Measurable (UASeq s))
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (hRollout_indep : iIndepFun (fun s ω ↦ (UASeq s ω, fun k : Fin n ↦ WSeq s k ω)) μT)
    {Ψ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hΨm : Measurable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦ Ψ p.1 p.2))
    (s : ℕ)
    (hΨi : Integrable (fun ω ↦ Ψ (algo1RolloutQ P μ hW hz V α WSeq s ω,
      algo1RolloutGamma P μ hW hz V α WSeq s ω) (fun k ↦ WSeq s k ω)) μT) :
    (∫ ω, Ψ (algo1RolloutQ P μ hW hz V α WSeq s ω,
        algo1RolloutGamma P μ hW hz V α WSeq s ω) (fun k ↦ WSeq s k ω) ∂μT) =
      (∫ ω, (∫ ω', Ψ (algo1RolloutQ P μ hW hz V α WSeq s ω,
        algo1RolloutGamma P μ hW hz V α WSeq s ω) (fun k ↦ W k ω') ∂μ) ∂μT) ∧
    Integrable (fun ω ↦ ∫ ω', Ψ (algo1RolloutQ P μ hW hz V α WSeq s ω,
      algo1RolloutGamma P μ hW hz V α WSeq s ω) (fun k ↦ W k ω') ∂μ) μT := by
  let H : ΩT → (Fin n → ℝ) × (Fin n → ℝ) := fun ω ↦
    (algo1RolloutQ P μ hW hz V α WSeq s ω, algo1RolloutGamma P μ hW hz V α WSeq s ω)
  have hHm := (measurable_algo1RolloutQ_gamma P μ hW hz V α hWSeq_meas s).1.prodMk
    (measurable_algo1RolloutQ_gamma P μ hW hz V α hWSeq_meas s).2
  have hXsm := Measurable.of_eval (hWSeq_meas s); have hXm := Measurable.of_eval hW_meas
  have hind : IndepFun H (fun ω (k : Fin n) ↦ WSeq s k ω) μT := by
    have heq : histAlgo1 P μ hW hz V α s ∘ histRV WSeq UASeq s = H :=
      funext fun ω ↦ by simp only [Function.comp_apply, histAlgo1_eq_rollout, H]
    have h := (indepFun_stepRV_histRV hWSeq_meas hUASeq_meas hRollout_indep s).symm.comp
      (measurable_histAlgo1 P μ hW hz V α s) measurable_snd
    rwa [heq] at h
  have hprod : μT.map (fun ω ↦ (H ω, fun k ↦ WSeq s k ω)) =
      (μT.map H).prod (μ.map fun ω k ↦ W k ω) := by
    rw [hind.map_prod_eq_prod_map_map hHm.aemeasurable hXsm.aemeasurable, hWSeq_ident s]
  have hΨ_prod : Integrable (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦ Ψ p.1 p.2)
      ((μT.map H).prod (μ.map fun ω k ↦ W k ω)) := by
    rw [← hprod]
    exact (integrable_map_measure hΨm.aestronglyMeasurable (hHm.prodMk hXsm).aemeasurable).2 hΨi
  have hinner : ∀ qg, (∫ w, Ψ qg w ∂(μ.map fun ω' k ↦ W k ω')) =
      ∫ ω', Ψ qg (fun k ↦ W k ω') ∂μ := fun qg ↦
    integral_map (μ := μ) hXm.aemeasurable
      (hΨm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hint_pl := hΨ_prod.integral_prod_left
  have hint_l : Integrable (fun ω ↦ ∫ ω', Ψ (H ω) (fun k ↦ W k ω') ∂μ) μT := by
    have h1 := (integrable_map_measure hint_pl.aestronglyMeasurable hHm.aemeasurable).1 hint_pl
    simpa only [Function.comp_def, hinner] using h1
  refine ⟨?_, hint_l⟩
  have hmap1 := integral_map (μ := μT) (hHm.prodMk hXsm).aemeasurable hΨm.aestronglyMeasurable
  have hmap2 := integral_map (μ := μT) hHm.aemeasurable hint_pl.aestronglyMeasurable
  calc ∫ ω, Ψ (H ω) (fun k ↦ WSeq s k ω) ∂μT
      = ∫ p, Ψ p.1 p.2 ∂((μT.map H).prod (μ.map fun ω k ↦ W k ω)) := by rw [← hmap1, ← hprod]
    _ = ∫ qg, (∫ w, Ψ qg w ∂(μ.map fun ω' k ↦ W k ω')) ∂(μT.map H) := integral_prod _ hΨ_prod
    _ = ∫ ω, (∫ ω', Ψ (H ω) (fun k ↦ W k ω') ∂μ) ∂μT := by
        simpa only [Function.comp_def, hinner] using hmap2

/-! ### 4. Achievable Box Inclusion and Quadratic Lyapunov Drift (`lemma:drf_prf`) -/

/-- Every achievable moment vector `mergedMoment P qStar pStar` lies in `boxSet P μ W z`. -/
theorem mergedMoment_mem_boxSet_of_mem_achievableSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) (hW_int : ∀ k, Integrable (W k) μ)
    {UA : Ω → ℝ} {z : P.AB → ℝ}
    {qp : (P.A → ℝ) × (Fin n → ℝ)} (hqp : qp ∈ achievableSet P μ W UA z) :
    mergedMoment P qp.1 qp.2 ∈ boxSet P μ W z := by
  rw [mem_achievableSet_iff] at hqp; obtain ⟨gStar, hpStar, hqStar⟩ := hqp
  rw [mem_boxSet_iff]; intro j; by_cases hj : j ∈ P.A
  · rw [mergedMoment_of_mem_A _ _ _ hj, boxUpper_of_mem_A _ _ _ _ hj, hqStar ⟨j, hj⟩,
      rewardMassA_def, condMeanReward_of_notMem_AB _ _ _ _
        (Finset.disjoint_left.mp P.disjoint_AAB hj)]
    refine ⟨integral_nonneg fun ω ↦ mul_nonneg (hW j ω) (by split_ifs <;> norm_num),
      integral_mono_of_nonneg (ae_of_all _ fun ω ↦ mul_nonneg (hW j ω) (by split_ifs <;> norm_num))
        (hW_int j) (ae_of_all _ fun ω ↦ by
          by_cases h : gStar (UA ω) (fun i : P.A ↦ W i.1 ω) z = j <;> simp [h, hW j ω])⟩
  · rw [mergedMoment_of_notMem_A _ _ _ hj, boxUpper_of_notMem_A _ _ _ _ hj, hpStar j, probA_def]
    refine ⟨integral_nonneg fun _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    calc ∫ ω, (if gStar (UA ω) (fun i : P.A ↦ W i.1 ω) z = j then (1 : ℝ) else 0) ∂μ
        ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ by dsimp only; split_ifs <;> norm_num) (integrable_const 1)
          (ae_of_all _ fun _ ↦ by dsimp only; split_ifs <;> norm_num)
      _ = 1 := by simp

private lemma integral_rollout_actionXVec_eq_strategyMoment {n : ℕ} {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} {UA : Ω → ℝ}
    (hUA_unif : IsUniformUnit μ UA) (hUA_indep : IndepFun UA (fun ω (k : Fin n) ↦ W k ω) μ)
    (hUA_meas : Measurable UA) (hW_meas : ∀ k, Measurable (W k))
    {μT : Measure ΩT} [IsProbabilityMeasure μT]
    {WSeq : ℕ → Fin n → ΩT → ℝ} {UASeq : ℕ → ΩT → ℝ}
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hUASeq_meas : ∀ s, Measurable (UASeq s))
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (hUASeq_unif : ∀ s, IsUniformUnit μT (UASeq s))
    (hStep_indep : ∀ s, IndepFun (UASeq s) (fun ω (k : Fin n) ↦ WSeq s k ω) μT)
    (gA : StrategyA P) (z : P.AB → ℝ) (s : ℕ) (j : Fin n) :
    (∫ ω, actionXVec P (xSampOfWSeq P WSeq s ω)
      (gA (UASeq s ω) (xSampOfWSeq P WSeq s ω) z) j ∂μT) = strategyMoment P μ W UA gA z j := by
  have hXm := Measurable.of_eval hW_meas; have hXsm := Measurable.of_eval (hWSeq_meas s)
  have hlaw : μT.map (fun ω ↦ (UASeq s ω, fun k : Fin n ↦ WSeq s k ω)) =
      μ.map (fun ω ↦ (UA ω, fun k : Fin n ↦ W k ω)) := by
    rw [(hStep_indep s).map_prod_eq_prod_map_map (hUASeq_meas s).aemeasurable hXsm.aemeasurable,
      hUA_indep.map_prod_eq_prod_map_map hUA_meas.aemeasurable hXm.aemeasurable,
      isUniformUnit_iff.mp (hUASeq_unif s), isUniformUnit_iff.mp hUA_unif, hWSeq_ident s]
  have hΨm := measurable_actionXVec_strategy gA z j
  have h1 := integral_map (μ := μT) ((hUASeq_meas s).prodMk hXsm).aemeasurable
    hΨm.aestronglyMeasurable
  have h2 := integral_map (μ := μ) (hUA_meas.prodMk hXm).aemeasurable hΨm.aestronglyMeasurable
  have h12 : (∫ ω, actionXVec P (xSampOfWSeq P WSeq s ω)
      (gA (UASeq s ω) (xSampOfWSeq P WSeq s ω) z) j ∂μT) =
      ∫ ω, actionXVec P (fun i : P.A ↦ W i.1 ω) (gA (UA ω) (fun i : P.A ↦ W i.1 ω) z) j ∂μ := by
    have hfun : (fun ω ↦ actionXVec P (xSampOfWSeq P WSeq s ω)
        (gA (UASeq s ω) (xSampOfWSeq P WSeq s ω) z) j) =
        fun ω ↦ actionXVec P (fun i : P.A ↦ WSeq s i.1 ω)
          (gA (UASeq s ω) (fun i : P.A ↦ WSeq s i.1 ω) z) j := rfl
    rw [hfun]; exact h1.symm.trans (hlaw ▸ h2)
  rw [h12]; by_cases hj : j ∈ P.A
  · rw [strategyMoment_of_mem_A _ _ _ _ _ _ hj, rewardMassA_def]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ actionXVec_of_mem_A P _ _ hj)
  · rw [strategyMoment_of_notMem_A _ _ _ _ _ _ hj, probA_def]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ actionXVec_of_notMem_A P _ _ hj)

private lemma algo1Lyapunov_coord_drift_pt {n : ℕ} [NeZero n] {Ω ΩT : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ) (WSeq : ℕ → Fin n → ΩT → ℝ)
    (hWSeq_nonneg : ∀ t k ω, 0 ≤ WSeq t k ω) (s : ℕ) (j : Fin n) (ω : ΩT) :
    (1 / 2 : ℝ) * algo1RolloutQ P μ hW hz V α WSeq (s + 1) ω j ^ 2 -
        (1 / 2 : ℝ) * algo1RolloutQ P μ hW hz V α WSeq s ω j ^ 2 ≤
      algo1RolloutQ P μ hW hz V α WSeq s ω j *
          (algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j -
            algo1RolloutXVec P μ hW hz V α WSeq s ω j) +
        (1 / 2 : ℝ) * (if j ∈ P.A then condMeanReward P μ W z j ^ 2 + WSeq s j ω ^ 2 else 2) := by
  let Q := algo1RolloutQ P μ hW hz V α WSeq
  let γ := algo1RolloutGamma P μ hW hz V α WSeq
  let x := algo1RolloutXVec P μ hW hz V α WSeq
  have hq_succ : Q (s + 1) ω j = max (Q s ω j + γ (s + 1) ω j - x s ω j) 0 := by
    dsimp only [Q, γ, x]; rw [algo1RolloutQ_def, algo1Q_succ]; rfl
  have hmax_sq : Q (s + 1) ω j ^ 2 ≤ (Q s ω j + γ (s + 1) ω j - x s ω j) ^ 2 := by
    rw [hq_succ]; rcases le_total (Q s ω j + γ (s + 1) ω j - x s ω j) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (Q s ω j + γ (s + 1) ω j - x s ω j)]
    · rw [max_eq_left h]
  have hγ_box := algo1RolloutGamma_bounds P μ hW hz V α WSeq (s + 1) ω j
  have hx_nn : 0 ≤ x s ω j := by
    dsimp only [x]; rw [algo1RolloutXVec_eq_actionXVec]
    exact actionXVec_nonneg P (fun k ↦ hWSeq_nonneg s k.1 ω) _ j
  have hdiff_sq : (γ (s + 1) ω j - x s ω j) ^ 2 ≤ γ (s + 1) ω j ^ 2 + x s ω j ^ 2 := by
    nlinarith [mul_nonneg hγ_box.1 hx_nn]
  have hγ_sq : γ (s + 1) ω j ^ 2 ≤ if j ∈ P.A then condMeanReward P μ W z j ^ 2 else 1 := by
    by_cases hj : j ∈ P.A
    · simp only [hj, ↓reduceIte]
      exact pow_le_pow_left₀ hγ_box.1 (boxUpper_of_mem_A P μ W z hj ▸ hγ_box.2) 2
    · simp only [hj, ↓reduceIte]
      have hle := boxUpper_of_notMem_A P μ W z hj ▸ hγ_box.2; nlinarith [hγ_box.1]
  have hx_sq : x s ω j ^ 2 ≤ if j ∈ P.A then WSeq s j ω ^ 2 else 1 := by
    simp only [x, algo1RolloutXVec_eq_actionXVec, actionXVec_def, xSampOfWSeq_def]
    by_cases hj : j ∈ P.A <;> simp only [hj, ↓reduceDIte, ↓reduceIte]
    · split_ifs <;> nlinarith [sq_nonneg (WSeq s j ω)]
    · split_ifs <;> norm_num
  by_cases hj : j ∈ P.A <;> simp only [hj, ↓reduceIte] at hγ_sq hx_sq ⊢ <;>
    linarith [show (Q s ω j + γ (s + 1) ω j - x s ω j) ^ 2 - Q s ω j ^ 2 =
      2 * (Q s ω j * (γ (s + 1) ω j - x s ω j)) + (γ (s + 1) ω j - x s ω j) ^ 2 by ring]

/-- Conditional quadratic Lyapunov drift bound given the step-`s` rollout history filtration. -/
theorem condLyapunovDrift_ae_le {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [mΩT : MeasurableSpace ΩT]
    (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (μT : Measure ΩT) [IsProbabilityMeasure μT]
    (WSeq : ℕ → Fin n → ΩT → ℝ)
    (hWSeq_meas : ∀ t k, Measurable (WSeq t k)) (hWSeq_nonneg : ∀ t k ω, 0 ≤ WSeq t k ω)
    (hWSeq_ident : ∀ t,
      μT.map (fun ω (k : Fin n) ↦ WSeq t k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (s : ℕ)
    (hHist_indep : IndepFun (xSampOfWSeq P WSeq s) (algo1RolloutHist P μ W z WSeq s) μT) :
    μT[fun ω ↦ algo1Lyapunov P μ hW hz V α WSeq (s + 1) ω -
        algo1Lyapunov P μ hW hz V α WSeq s ω |
      algo1RolloutFiltration P μ W z WSeq s] ≤ᵐ[μT]
      fun ω ↦ algo1D1 P μ W z +
        ∑ j : Fin n, algo1RolloutQ P μ hW hz V α WSeq s ω j *
          (algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j -
            μT[fun ω' ↦ algo1RolloutXVec P μ hW hz V α WSeq s ω' j |
              algo1RolloutFiltration P μ W z WSeq s] ω) := by
  have hℱ : algo1RolloutFiltration P μ W z WSeq s ≤ mΩT :=
    algo1RolloutFiltration_le P μ W z hWSeq_meas s
  let Q := algo1RolloutQ P μ hW hz V α WSeq
  let γ := algo1RolloutGamma P μ hW hz V α WSeq
  let x := algo1RolloutXVec P μ hW hz V α WSeq
  have hQsq_s := fun j ↦
    (integrable_algo1RolloutQ_and_sq P μ hW hz V α (μT := μT) hWSeq_meas hWSeq_nonneg s j).2
  have hQsq_s1 := fun j ↦
    (integrable_algo1RolloutQ_and_sq P μ hW hz V α (μT := μT) hWSeq_meas hWSeq_nonneg (s + 1) j).2
  have hGamma_x := fun j ↦ integrable_algo1RolloutGamma_and_XVec P hW hW_meas hW_sq hz V α
    hWSeq_meas hWSeq_nonneg hWSeq_ident s j
  have hx_int : ∀ j, Integrable (fun ω ↦ x s ω j) μT := fun j ↦ (hGamma_x j).2.1
  have hQγ_int : ∀ j, Integrable (fun ω ↦ Q s ω j * γ (s + 1) ω j) μT := fun j ↦ (hGamma_x j).2.2.1
  have hQx_int : ∀ j, Integrable (fun ω ↦ Q s ω j * x s ω j) μT := fun j ↦ (hGamma_x j).2.2.2
  have hW_id := fun j ↦ integrable_WSeq_and_integral_eq hW_meas hW_sq hWSeq_meas hWSeq_ident s j
  have hL_int : Integrable (fun ω ↦ algo1Lyapunov P μ hW hz V α WSeq (s + 1) ω -
      algo1Lyapunov P μ hW hz V α WSeq s ω) μT := by
    simp only [algo1Lyapunov_def]
    exact ((integrable_finsetSum _ fun j _ ↦ hQsq_s1 j).const_mul _).sub
      ((integrable_finsetSum _ fun j _ ↦ hQsq_s j).const_mul _)
  let cD : ℝ := ((n - P.A.card : ℕ) : ℝ) + (1 / 2 : ℝ) * ∑ j ∈ P.A, condMeanReward P μ W z j ^ 2
  let rhs : ΩT → ℝ := fun ω ↦
    ((∑ j : Fin n, Q s ω j * γ (s + 1) ω j) - ∑ j : Fin n, Q s ω j * x s ω j) +
      (cD + (1 / 2 : ℝ) * ∑ j ∈ P.A, WSeq s j ω ^ 2)
  have hpt_sum : ∀ ω : ΩT, algo1Lyapunov P μ hW hz V α WSeq (s + 1) ω -
      algo1Lyapunov P μ hW hz V α WSeq s ω ≤ rhs ω := fun ω ↦ by
    have hsum_j := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      algo1Lyapunov_coord_drift_pt P μ hW hz V α WSeq hWSeq_nonneg s j ω
    have hL_eq : ∑ j : Fin n, ((1 / 2 : ℝ) * Q (s + 1) ω j ^ 2 - (1 / 2 : ℝ) * Q s ω j ^ 2) =
        algo1Lyapunov P μ hW hz V α WSeq (s + 1) ω -
          algo1Lyapunov P μ hW hz V α WSeq s ω := by
      simp only [algo1Lyapunov_def, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    have hR_eq : ∑ j : Fin n, (Q s ω j * (γ (s + 1) ω j - x s ω j) + (1 / 2 : ℝ) *
          (if j ∈ P.A then condMeanReward P μ W z j ^ 2 + WSeq s j ω ^ 2 else 2)) = rhs ω := by
      simp_rw [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_indicator_A_Ac P _ 2, Finset.sum_add_distrib]
      dsimp only [rhs, cD]; ring
    linarith
  have hQγ_sum : Integrable (fun ω ↦ ∑ j : Fin n, Q s ω j * γ (s + 1) ω j) μT :=
    integrable_finsetSum _ fun j _ ↦ hQγ_int j
  have hQx_sum : Integrable (fun ω ↦ ∑ j : Fin n, Q s ω j * x s ω j) μT :=
    integrable_finsetSum _ fun j _ ↦ hQx_int j
  have hWsq_sum : Integrable (fun ω ↦ (1 / 2 : ℝ) * ∑ j ∈ P.A, WSeq s j ω ^ 2) μT :=
    (integrable_finsetSum P.A fun j _ ↦ (hW_id j).2.1).const_mul _
  have hrhs_int : Integrable rhs μT :=
    (hQγ_sum.sub hQx_sum).add ((integrable_const cD).add hWsq_sum)
  have hle_ce := condExp_mono (m := algo1RolloutFiltration P μ W z WSeq s)
    hL_int hrhs_int (ae_of_all _ hpt_sum)
  have hQ_sm : ∀ j : Fin n,
      StronglyMeasurable[algo1RolloutFiltration P μ W z WSeq s] (fun ω ↦ Q s ω j) := fun j ↦
    ((measurable_pi_apply j).comp
      (measurable_algo1RolloutQ_filtration P μ hW hz V α WSeq s)).stronglyMeasurable
  have hγ_sm : ∀ j : Fin n,
      StronglyMeasurable[algo1RolloutFiltration P μ W z WSeq s] (fun ω ↦ γ (s + 1) ω j) := fun j ↦
    ((measurable_pi_apply j).comp
      (measurable_algo1RolloutGamma_succ_filtration P μ hW hz V α WSeq s)).stronglyMeasurable
  have h_add := condExp_add (hQγ_sum.sub hQx_sum) ((integrable_const cD).add hWsq_sum)
    (algo1RolloutFiltration P μ W z WSeq s)
  have h_sub := condExp_sub hQγ_sum hQx_sum (algo1RolloutFiltration P μ W z WSeq s)
  have h_Qγ_sum_ce : μT[fun ω ↦ ∑ j : Fin n, Q s ω j * γ (s + 1) ω j |
      algo1RolloutFiltration P μ W z WSeq s] =ᵐ[μT]
      ∑ j : Fin n, μT[fun ω ↦ Q s ω j * γ (s + 1) ω j |
        algo1RolloutFiltration P μ W z WSeq s] := by
    rw [show (fun ω ↦ ∑ j : Fin n, Q s ω j * γ (s + 1) ω j) =
        ∑ j : Fin n, fun ω ↦ Q s ω j * γ (s + 1) ω j from
      funext fun ω ↦ by simp only [Finset.sum_apply]]
    exact condExp_finsetSum (s := Finset.univ) (fun j _ ↦ hQγ_int j)
      (algo1RolloutFiltration P μ W z WSeq s)
  have h_Qγ_each : ∀ j : Fin n,
      μT[fun ω ↦ Q s ω j * γ (s + 1) ω j | algo1RolloutFiltration P μ W z WSeq s] =
        fun ω ↦ Q s ω j * γ (s + 1) ω j := fun j ↦
    condExp_of_stronglyMeasurable hℱ ((hQ_sm j).mul (hγ_sm j)) (hQγ_int j)
  have h_Qx_sum_ce : μT[fun ω ↦ ∑ j : Fin n, Q s ω j * x s ω j |
      algo1RolloutFiltration P μ W z WSeq s] =ᵐ[μT]
      ∑ j : Fin n, μT[fun ω ↦ Q s ω j * x s ω j | algo1RolloutFiltration P μ W z WSeq s] := by
    rw [show (fun ω ↦ ∑ j : Fin n, Q s ω j * x s ω j) =
        ∑ j : Fin n, fun ω ↦ Q s ω j * x s ω j from
      funext fun ω ↦ by simp only [Finset.sum_apply]]
    exact condExp_finsetSum (s := Finset.univ) (fun j _ ↦ hQx_int j)
      (algo1RolloutFiltration P μ W z WSeq s)
  have h_Qx_ae : ∀ᵐ ω ∂μT, ∀ j : Fin n,
      μT[fun ω' ↦ Q s ω' j * x s ω' j | algo1RolloutFiltration P μ W z WSeq s] ω =
        Q s ω j * μT[fun ω' ↦ x s ω' j | algo1RolloutFiltration P μ W z WSeq s] ω :=
    ae_all_iff.mpr fun j ↦
      condExp_mul_of_stronglyMeasurable_left (hQ_sm j) (hQx_int j) (hx_int j)
  have h_cD_W := condExp_add (integrable_const cD) hWsq_sum
    (algo1RolloutFiltration P μ W z WSeq s)
  have h_cD_ce : μT[fun _ : ΩT ↦ cD | algo1RolloutFiltration P μ W z WSeq s] = fun _ ↦ cD :=
    condExp_const hℱ cD
  have h_W_smul : μT[fun ω ↦ (1 / 2 : ℝ) * ∑ j ∈ P.A, WSeq s j ω ^ 2 |
      algo1RolloutFiltration P μ W z WSeq s] =ᵐ[μT]
      (1 / 2 : ℝ) • μT[fun ω ↦ ∑ j ∈ P.A, WSeq s j ω ^ 2 |
        algo1RolloutFiltration P μ W z WSeq s] :=
    condExp_smul (1 / 2 : ℝ) (fun ω ↦ ∑ j ∈ P.A, WSeq s j ω ^ 2)
      (algo1RolloutFiltration P μ W z WSeq s)
  have h_W_sum_ce : μT[fun ω ↦ ∑ j ∈ P.A, WSeq s j ω ^ 2 |
      algo1RolloutFiltration P μ W z WSeq s] =ᵐ[μT]
      ∑ j ∈ P.A, μT[fun ω ↦ WSeq s j ω ^ 2 | algo1RolloutFiltration P μ W z WSeq s] := by
    rw [show (fun ω ↦ ∑ j ∈ P.A, WSeq s j ω ^ 2) = ∑ j ∈ P.A, fun ω ↦ WSeq s j ω ^ 2 from
      funext fun ω ↦ by simp only [Finset.sum_apply]]
    exact condExp_finsetSum (s := P.A) (fun j _ ↦ (hW_id j).2.1)
      (algo1RolloutFiltration P μ W z WSeq s)
  have h_W_ae : ∀ᵐ ω ∂μT, ∀ j : Fin n, j ∈ P.A →
      μT[fun ω' ↦ WSeq s j ω' ^ 2 | algo1RolloutFiltration P μ W z WSeq s] ω =
        ∫ ω', W j ω' ^ 2 ∂μ :=
    ae_all_iff.mpr fun j ↦ by
      by_cases hj : j ∈ P.A
      · have hm₁ : MeasurableSpace.comap (fun ω ↦ WSeq s j ω ^ 2) inferInstance ≤ mΩT :=
          ((hWSeq_meas s j).pow_const 2).comap_le
        have hf_sm :
            StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ WSeq s j ω ^ 2) inferInstance]
              (fun ω ↦ WSeq s j ω ^ 2) :=
          (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
        have hind_j : IndepFun (fun ω ↦ WSeq s j ω ^ 2) (algo1RolloutHist P μ W z WSeq s) μT := by
          have heq : (fun ω ↦ WSeq s j ω ^ 2) =
              (fun v : P.A → ℝ ↦ v ⟨j, hj⟩ ^ 2) ∘ xSampOfWSeq P WSeq s := by
            ext ω; simp [xSampOfWSeq_def]
          rw [heq]
          exact hHist_indep.comp ((measurable_pi_apply (⟨j, hj⟩ : P.A)).pow_const 2) measurable_id
        have hind_m := (IndepFun_iff_Indep _ _ _).mp hind_j
        rw [← algo1RolloutFiltration_def] at hind_m
        filter_upwards [condExp_indep_eq hm₁ hℱ hf_sm hind_m] with ω hω _
        rw [hω, (hW_id j).2.2]
      · exact ae_of_all _ fun _ h ↦ absurd h hj
  filter_upwards [hle_ce, h_add, h_sub, h_Qγ_sum_ce, h_Qx_sum_ce, h_Qx_ae, h_cD_W, h_W_smul,
    h_W_sum_ce, h_W_ae] with ω hle h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h3' : ∑ j : Fin n, μT[fun ω' ↦ Q s ω' j * γ (s + 1) ω' j |
      algo1RolloutFiltration P μ W z WSeq s] ω =
      ∑ j : Fin n, Q s ω j * γ (s + 1) ω j :=
    Finset.sum_congr rfl fun j _ ↦ congrFun (h_Qγ_each j) ω
  have h5' : ∑ j : Fin n, μT[fun ω' ↦ Q s ω' j * x s ω' j |
      algo1RolloutFiltration P μ W z WSeq s] ω =
      ∑ j : Fin n, Q s ω j * μT[fun ω' ↦ x s ω' j |
        algo1RolloutFiltration P μ W z WSeq s] ω :=
    Finset.sum_congr rfl fun j _ ↦ h5 j
  have h9' : ∑ j ∈ P.A, μT[fun ω' ↦ WSeq s j ω' ^ 2 |
      algo1RolloutFiltration P μ W z WSeq s] ω =
      ∑ j ∈ P.A, ∫ ω', W j ω' ^ 2 ∂μ :=
    Finset.sum_congr rfl fun j hj ↦ h9 j hj
  have hcD_val : μT[fun _ : ΩT ↦ cD | algo1RolloutFiltration P μ W z WSeq s] ω = cD :=
    congrFun h_cD_ce ω
  have hrhs_eval : μT[rhs | algo1RolloutFiltration P μ W z WSeq s] ω =
      ((∑ j : Fin n, Q s ω j * γ (s + 1) ω j) -
        ∑ j : Fin n, Q s ω j * μT[fun ω' ↦ x s ω' j |
          algo1RolloutFiltration P μ W z WSeq s] ω) +
      (cD + (1 / 2 : ℝ) * ∑ j ∈ P.A, ∫ ω', W j ω' ^ 2 ∂μ) := by
    have h1' : μT[rhs | algo1RolloutFiltration P μ W z WSeq s] ω = _ := h1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      at h1' h2 h3 h4 h6 h7 h8
    rw [h1', h2, h3, h3', h4, h5', h6, hcD_val, h7, h8, h9']
  have hsum_sub : ∑ j : Fin n, Q s ω j *
      (γ (s + 1) ω j - μT[fun ω' ↦ x s ω' j | algo1RolloutFiltration P μ W z WSeq s] ω) =
      (∑ j : Fin n, Q s ω j * γ (s + 1) ω j) -
        ∑ j : Fin n, Q s ω j * μT[fun ω' ↦ x s ω' j |
          algo1RolloutFiltration P μ W z WSeq s] ω := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
  have hD1_eq : cD + (1 / 2 : ℝ) * ∑ j ∈ P.A, ∫ ω', W j ω' ^ 2 ∂μ = algo1D1 P μ W z := by
    dsimp only [cD]; rw [algo1D1_def, Finset.sum_add_distrib]; ring
  dsimp only [Q, γ, x] at hle hrhs_eval hsum_sub ⊢
  linarith

/-- Unconditional expected one-step quadratic Lyapunov drift bound in terms of the realized
vector `algo1RolloutXVec`. -/
theorem lyapunovDrift_xVec_le {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT]
    (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (μT : Measure ΩT) [IsProbabilityMeasure μT]
    (WSeq : ℕ → Fin n → ΩT → ℝ)
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (s : ℕ) :
    (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, algo1RolloutQ P μ hW hz V α WSeq (s + 1) ω j ^ 2 ∂μT -
        (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, algo1RolloutQ P μ hW hz V α WSeq s ω j ^ 2 ∂μT ≤
      algo1D1 P μ W z +
        ∑ j : Fin n, ∫ ω, algo1RolloutQ P μ hW hz V α WSeq s ω j *
          (algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j -
            algo1RolloutXVec P μ hW hz V α WSeq s ω j) ∂μT := by
  let Q := algo1RolloutQ P μ hW hz V α WSeq
  let γ := algo1RolloutGamma P μ hW hz V α WSeq
  let x := algo1RolloutXVec P μ hW hz V α WSeq
  have hQsq_s := fun j ↦
    (integrable_algo1RolloutQ_and_sq P μ hW hz V α (μT := μT) hWSeq_meas hWSeq_nonneg s j).2
  have hQsq_s1 := fun j ↦
    (integrable_algo1RolloutQ_and_sq P μ hW hz V α (μT := μT) hWSeq_meas hWSeq_nonneg (s + 1) j).2
  have hQγ := fun j ↦ (integrable_algo1RolloutGamma_and_XVec P hW hW_meas hW_sq hz V α
    hWSeq_meas hWSeq_nonneg hWSeq_ident s j).2.2.1
  have hQx := fun j ↦ (integrable_algo1RolloutGamma_and_XVec P hW hW_meas hW_sq hz V α
    hWSeq_meas hWSeq_nonneg hWSeq_ident s j).2.2.2
  have hsum_int : ∀ j : Fin n,
      (1 / 2 : ℝ) * (∫ ω, Q (s + 1) ω j ^ 2 ∂μT) - (1 / 2 : ℝ) * (∫ ω, Q s ω j ^ 2 ∂μT) ≤
        (∫ ω, Q s ω j * (γ (s + 1) ω j - x s ω j) ∂μT) + (1 / 2 : ℝ) * (if j ∈ P.A then
          condMeanReward P μ W z j ^ 2 + ∫ ω, W j ω ^ 2 ∂μ else 2) := fun j ↦ by
    have hW_id := integrable_WSeq_and_integral_eq hW_meas hW_sq hWSeq_meas hWSeq_ident s j
    have h1 : Integrable (fun ω ↦ Q s ω j * (γ (s + 1) ω j - x s ω j)) μT := by
      have hsub : (fun ω ↦ Q s ω j * (γ (s + 1) ω j - x s ω j)) =
          (fun ω ↦ Q s ω j * γ (s + 1) ω j) - fun ω ↦ Q s ω j * x s ω j :=
        funext fun ω ↦ mul_sub _ _ _
      rw [hsub]; exact Integrable.sub (hQγ j) (hQx j)
    have h2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (if j ∈ P.A then
        condMeanReward P μ W z j ^ 2 + WSeq s j ω ^ 2 else 2)) μT := by
      by_cases hj : j ∈ P.A
      · simp only [hj, ↓reduceIte]; exact ((integrable_const _).add hW_id.2.1).const_mul _
      · simp only [hj, ↓reduceIte]; exact integrable_const _
    have hmono := integral_mono (Integrable.sub ((hQsq_s1 j).const_mul (1 / 2 : ℝ))
      ((hQsq_s j).const_mul (1 / 2 : ℝ))) (Integrable.add h1 h2)
      (algo1Lyapunov_coord_drift_pt P μ hW hz V α WSeq hWSeq_nonneg s j)
    change (∫ ω, ((1 / 2 : ℝ) * Q (s + 1) ω j ^ 2 - (1 / 2 : ℝ) * Q s ω j ^ 2) ∂μT) ≤
      ∫ ω, (Q s ω j * (γ (s + 1) ω j - x s ω j) +
        (1 / 2 : ℝ) * (if j ∈ P.A then condMeanReward P μ W z j ^ 2 + WSeq s j ω ^ 2 else 2))
        ∂μT at hmono
    rw [integral_sub ((hQsq_s1 j).const_mul _) ((hQsq_s j).const_mul _),
      integral_const_mul, integral_const_mul, integral_add h1 h2] at hmono
    refine hmono.trans_eq ?_; congr 1; by_cases hj : j ∈ P.A
    · simp only [hj, ↓reduceIte, integral_const_mul]
      rw [integral_add (integrable_const _) hW_id.2.1, integral_const, probReal_univ,
        one_smul, hW_id.2.2]
    · simp only [hj, ↓reduceIte, integral_const, probReal_univ, one_smul]
  calc (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, Q (s + 1) ω j ^ 2 ∂μT -
        (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, Q s ω j ^ 2 ∂μT
      = ∑ j : Fin n, ((1 / 2 : ℝ) * ∫ ω, Q (s + 1) ω j ^ 2 ∂μT -
          (1 / 2 : ℝ) * ∫ ω, Q s ω j ^ 2 ∂μT) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ j : Fin n, ((∫ ω, Q s ω j * (γ (s + 1) ω j - x s ω j) ∂μT) +
          (1 / 2 : ℝ) * (if j ∈ P.A then
            condMeanReward P μ W z j ^ 2 + ∫ ω, W j ω ^ 2 ∂μ else 2)) :=
        Finset.sum_le_sum fun j _ ↦ hsum_int j
    _ = algo1D1 P μ W z + ∑ j : Fin n, ∫ ω, Q s ω j * (γ (s + 1) ω j - x s ω j) ∂μT := by
        rw [Finset.sum_add_distrib, add_comm, ← Finset.mul_sum,
          sum_indicator_A_Ac P _ 2, algo1D1_def]; ring

/-- Expected one-step quadratic Lyapunov drift bound relative to any achievable target moment pair
`(qStar, pStar) ∈ achievableSet P μ W UA z`. -/
theorem lyapunovDrift_le {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {UA : Ω → ℝ} (hUA_unif : IsUniformUnit μ UA)
    (hUA_indep : IndepFun UA (fun ω (j : Fin n) ↦ W j ω) μ) (hUA_meas : Measurable UA)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (μT : Measure ΩT) [IsProbabilityMeasure μT]
    (WSeq : ℕ → Fin n → ΩT → ℝ) (UASeq : ℕ → ΩT → ℝ)
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hUASeq_meas : ∀ s, Measurable (UASeq s))
    (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    (hUASeq_unif : ∀ s, IsUniformUnit μT (UASeq s))
    (hRollout_indep : iIndepFun (fun s ω ↦ (UASeq s ω, fun k : Fin n ↦ WSeq s k ω)) μT)
    (hStep_indep : ∀ s, IndepFun (UASeq s) (fun ω (k : Fin n) ↦ WSeq s k ω) μT)
    {qpStar : (P.A → ℝ) × (Fin n → ℝ)}
    (hqpStar : qpStar ∈ achievableSet P μ W UA z) (s : ℕ) :
    (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, algo1RolloutQ P μ hW hz V α WSeq (s + 1) ω j ^ 2 ∂μT -
        (1 / 2 : ℝ) * ∑ j : Fin n, ∫ ω, algo1RolloutQ P μ hW hz V α WSeq s ω j ^ 2 ∂μT ≤
      algo1D1 P μ W z +
        ∑ j : Fin n, ∫ ω, algo1RolloutQ P μ hW hz V α WSeq s ω j *
          (algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j -
            mergedMoment P qpStar.1 qpStar.2 j) ∂μT := by
  let Q := algo1RolloutQ P μ hW hz V α WSeq; let γ := algo1RolloutGamma P μ hW hz V α WSeq
  let x := algo1RolloutXVec P μ hW hz V α WSeq; let yStar := mergedMoment P qpStar.1 qpStar.2
  rw [mem_achievableSet_iff] at hqpStar; obtain ⟨gStar, hpStar, hqStar⟩ := hqpStar
  have hyStar_eq : yStar = strategyMoment P μ W UA gStar z := by
    ext j; by_cases hj : j ∈ P.A
    · rw [strategyMoment_of_mem_A _ _ _ _ _ _ hj]
      exact (mergedMoment_of_mem_A P qpStar.1 qpStar.2 hj).trans (hqStar ⟨j, hj⟩)
    · rw [strategyMoment_of_notMem_A _ _ _ _ _ _ hj]
      exact (mergedMoment_of_notMem_A P qpStar.1 qpStar.2 hj).trans (hpStar j)
  have hQ_s := fun j ↦
    (integrable_algo1RolloutQ_and_sq P μ hW hz V α (μT := μT) hWSeq_meas hWSeq_nonneg s j).1
  have hQγ := fun j ↦ (integrable_algo1RolloutGamma_and_XVec P hW hW_meas hW_sq hz V α
    hWSeq_meas hWSeq_nonneg hWSeq_ident s j).2.2.1
  have hQx := fun j ↦ (integrable_algo1RolloutGamma_and_XVec P hW hW_meas hW_sq hz V α
    hWSeq_meas hWSeq_nonneg hWSeq_ident s j).2.2.2
  have hdrf_x := lyapunovDrift_xVec_le P μ hW hW_meas hW_sq hz V α μT WSeq
    hWSeq_meas hWSeq_nonneg hWSeq_ident s
  let actStar : ΩT → Fin n := fun ω ↦ gStar (UASeq s ω) (xSampOfWSeq P WSeq s ω) z
  have hactStar_m : Measurable actStar := gStar.measurable_toFun.comp
    ((hUASeq_meas s).prodMk ((Measurable.of_eval fun i : P.A ↦ hWSeq_meas s i.1).prodMk
      (measurable_const : Measurable fun _ : ΩT ↦ z)))
  let xStar : ΩT → Fin n → ℝ := fun ω ↦ actionXVec P (xSampOfWSeq P WSeq s ω) (actStar ω)
  have hxStar_indep : ∀ j : Fin n, IndepFun (fun ω ↦ Q s ω j) (fun ω ↦ xStar ω j) μT := fun j ↦ by
    have hq_eq : (fun ω ↦ (histAlgo1 P μ hW hz V α s (histRV WSeq UASeq s ω)).1 j) =
        fun ω ↦ Q s ω j := by ext ω; rw [histAlgo1_eq_rollout]
    have h : IndepFun (fun ω ↦ (histAlgo1 P μ hW hz V α s (histRV WSeq UASeq s ω)).1 j)
        (fun ω ↦ xStar ω j) μT :=
      (indepFun_stepRV_histRV hWSeq_meas hUASeq_meas hRollout_indep s).symm.comp
        ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_histAlgo1 P μ hW hz V α s)))
        (measurable_actionXVec_strategy gStar z j)
    rwa [hq_eq] at h
  have hxStar_int := fun j ↦ integrable_rollout_actionXVec P hW hW_meas hW_sq hz V α
    hWSeq_meas hWSeq_nonneg hWSeq_ident hactStar_m s j
  have hQy_le_Qx : ∑ j : Fin n, ∫ ω, Q s ω j * yStar j ∂μT ≤
      ∑ j : Fin n, ∫ ω, Q s ω j * x s ω j ∂μT := by
    have heq_y : ∑ j : Fin n, ∫ ω, Q s ω j * yStar j ∂μT =
        ∑ j : Fin n, ∫ ω, Q s ω j * xStar ω j ∂μT := Finset.sum_congr rfl fun j _ ↦ by
      rw [(hxStar_indep j).integral_fun_mul_eq_mul_integral
        (hQ_s j).aestronglyMeasurable (hxStar_int j).1.aestronglyMeasurable,
        integral_rollout_actionXVec_eq_strategyMoment P hUA_unif hUA_indep hUA_meas hW_meas
          hWSeq_meas hUASeq_meas hWSeq_ident hUASeq_unif hStep_indep gStar z s j,
        ← hyStar_eq, integral_mul_const]
    rw [heq_y, ← integral_finsetSum _ fun j _ ↦ (hxStar_int j).2,
      ← integral_finsetSum _ fun j _ ↦ hQx j]
    refine integral_mono (integrable_finsetSum _ fun j _ ↦ (hxStar_int j).2)
      (integrable_finsetSum _ fun j _ ↦ hQx j) fun ω ↦ ?_
    simp_rw [algo1RolloutXVec_eq_actionXVec]
    exact sum_mul_actionXVec_le_thresholdStrategy P (Q s ω) 0 (xSampOfWSeq P WSeq s ω) 0 (actStar ω)
  have hsub_le : ∑ j : Fin n, ∫ ω, Q s ω j * (γ (s + 1) ω j - x s ω j) ∂μT ≤
      ∑ j : Fin n, ∫ ω, Q s ω j * (γ (s + 1) ω j - yStar j) ∂μT := by
    have h1 : ∀ f : ΩT → Fin n → ℝ, (∀ j, Integrable (fun ω ↦ Q s ω j * f ω j) μT) →
        ∑ j : Fin n, ∫ ω, Q s ω j * (γ (s + 1) ω j - f ω j) ∂μT =
        (∑ j : Fin n, ∫ ω, Q s ω j * γ (s + 1) ω j ∂μT) -
          ∑ j : Fin n, ∫ ω, Q s ω j * f ω j ∂μT := fun f hf ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [mul_sub]; exact integral_sub (hQγ j) (hf j)
    rw [h1 (x s) hQx, h1 (fun _ ↦ yStar) (fun j ↦ (hQ_s j).mul_const _)]; linarith
  linarith

/-- Rollout-expectation virtual-queue stability bound: for `0 < T` and every resource `j`, the
positive part of the time-averaged expected gap `γ(s + 1) - x(s)` over `0 ≤ s < T - 1` is at most
`E[Q_j(T - 1)] / T`. -/
theorem max_avg_expected_algo1RolloutGamma_sub_XVec_le {n : ℕ} [NeZero n] {Ω ΩT : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩT] (P : ResourcePartition n) (μ : Measure Ω)
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hW_meas : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (V α : ℝ)
    (μT : Measure ΩT) [IsProbabilityMeasure μT]
    (WSeq : ℕ → Fin n → ΩT → ℝ)
    (hWSeq_meas : ∀ s k, Measurable (WSeq s k)) (hWSeq_nonneg : ∀ s k ω, 0 ≤ WSeq s k ω)
    (hWSeq_ident : ∀ s,
      μT.map (fun ω (k : Fin n) ↦ WSeq s k ω) = μ.map (fun ω (k : Fin n) ↦ W k ω))
    {T : ℕ} (hT : 0 < T) (j : Fin n) :
    max ((1 / (T : ℝ)) * ∑ s ∈ Finset.range (T - 1),
        ∫ ω, (algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j -
          algo1RolloutXVec P μ hW hz V α WSeq s ω j) ∂μT) 0 ≤
      (∫ ω, algo1RolloutQ P μ hW hz V α WSeq (T - 1) ω j ∂μT) / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hint_s : ∀ s : ℕ, Integrable (fun ω ↦ algo1RolloutGamma P μ hW hz V α WSeq (s + 1) ω j -
      algo1RolloutXVec P μ hW hz V α WSeq s ω j) μT := fun s ↦ by
    have hi := integrable_algo1RolloutGamma_and_XVec P hW hW_meas hW_sq hz V α
      hWSeq_meas hWSeq_nonneg hWSeq_ident s j
    exact hi.1.sub hi.2.1
  have hint_diff := (integrable_finsetSum (Finset.range (T - 1)) fun s _ ↦ hint_s s).const_mul
    (1 / (T : ℝ))
  have hint_Q := (integrable_algo1RolloutQ_and_sq P μ hW hz V α (μT := μT)
    hWSeq_meas hWSeq_nonneg (T - 1) j).1.div_const (T : ℝ)
  refine max_le ?_ (div_nonneg
    (integral_nonneg fun ω ↦ algo1RolloutQ_nonneg P μ hW hz V α WSeq (T - 1) ω j) hT_pos.le)
  rw [← integral_finsetSum (Finset.range (T - 1)) fun s _ ↦ hint_s s, ← integral_const_mul,
    ← integral_div]
  refine integral_mono hint_diff hint_Q fun ω ↦ ?_
  simp only [algo1RolloutGamma_def, algo1RolloutXVec_def, algo1RolloutQ_def]
  exact (le_max_left _ 0).trans (max_avg_algo1Gamma_sub_algo1XVec_le P (boxUpper P μ W z)
    (boxUpper_nonneg P μ hW hz) V α (condMeanReward P μ W z)
    (fun t ↦ xSampOfWSeq P WSeq t ω) (fun t ↦ ωSampOfWSeq P μ W z WSeq t ω) hT j)

end Papers.arxiv_2306_08791
