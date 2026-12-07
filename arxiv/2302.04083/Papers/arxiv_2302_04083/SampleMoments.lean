module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v2), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2302_04083.Assumptions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Expectation Functionals, Joint Measurability, and Second-Moment Integrability

Expectation functionals along stochastic `DFedSAM-MGS` rollouts together with joint measurability
and `MemLp · 2 μ` second-moment bounds for mini-batch gradients, sharpness-aware perturbations,
inner local SAM iterates, and communication-round iterates in `arXiv:2302.04083v2`
(*Improving the Model Consistency of Decentralized Federated Learning*).

## Main declarations

* `Papers.arxiv_2302_04083.consensusMSE`, `Papers.arxiv_2302_04083.localIterMSE`,
  `Papers.arxiv_2302_04083.perturbedLocalIterMSE`,
  `Papers.arxiv_2302_04083.clientRoundMSE`,
  `Papers.arxiv_2302_04083.expectedGradNormSq`,
  `Papers.arxiv_2302_04083.expectedGlobalObj`: expectation functionals along stochastic
  `DFedSAM-MGS` rollouts.
* `Papers.arxiv_2302_04083.measurable_uncurry_sampleGrad`,
  `Papers.arxiv_2302_04083.measurable_samPerturbation`,
  `Papers.arxiv_2302_04083.measurable_uncurry_perturbedSampleGrad`,
  `Papers.arxiv_2302_04083.measurable_dfedSAMMGSRun`,
  `Papers.arxiv_2302_04083.measurable_localSAMIter`: joint measurability of stochastic gradients,
  SAM perturbations, and rollout iterates.
* `Papers.arxiv_2302_04083.memLp_sampleGrad_comp`,
  `Papers.arxiv_2302_04083.memLp_perturbedSampleGrad_comp`,
  `Papers.arxiv_2302_04083.memLp_dfedSAMMGSRun`,
  `Papers.arxiv_2302_04083.memLp_localSAMIter`,
  `Papers.arxiv_2302_04083.memLp_avgModel_dfedSAMMGSRun`,
  `Papers.arxiv_2302_04083.integrable_globalObj_avgModel`: `L²` integrability of rollout
  iterates and `L¹` integrability of the expected global objective.

## Source correspondence

From `main.tex` (`arXiv:2302.04083v2`):

* Expectation quantities in Theorem `\label{th:conve_DFedSAM}` (`main.tex:382-407`) and Lemmas
  `\label{y_x_delta}`, `\label{bounded_e_x_MG}` (`main.tex:799-999`):
  `consensusMSE`, `localIterMSE`, `perturbedLocalIterMSE`, `clientRoundMSE`, `expectedGradNormSq`,
  `expectedGlobalObj`, and measurability / integrability infrastructure ensuring every expectation
  is well-defined rather than a zero-default Bochner integral.

## Formalization notes

None in this module; see `Papers/arxiv_2302_04083/README.md` (`## Formalization Notes`) for
statement discrepancies in the convergence analysis.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped Matrix RealInnerProductSpace BigOperators

/-! ### 1. Expectation functionals for `DFedSAM-MGS` rollouts -/

section ExpectationQuantities

variable {m d : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ω]

/-- Expected mean-square consensus error `(1 / m) ∑_i E ‖x^t(i) - x̄^t‖^2`. -/
def consensusMSE (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, ‖dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i -
      avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω)‖ ^ 2 ∂μ

/-- Defining equation for `consensusMSE`. -/
theorem consensusMSE_def (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    consensusMSE μ W F η ρ K Q ξ x₀ t =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i -
          avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω)‖ ^ 2 ∂μ := by rfl

/-- Expected local-iterate drift `(1 / m) ∑_i E ‖y^{t,k}(i) - x^t(i)‖^2`. -/
def localIterMSE (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t k : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, ‖localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
        (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k -
      dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i‖ ^ 2 ∂μ

/-- Defining equation for `localIterMSE`. -/
theorem localIterMSE_def (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t k : ℕ) :
    localIterMSE μ W F η ρ K Q ξ x₀ t k =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
            (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k -
          dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i‖ ^ 2 ∂μ := by rfl

/-- Expected perturbed local-iterate drift `(1 / m) ∑_i E ‖(y^{t,k}(i) + δ_{i,k}) - x^t(i)‖^2`. -/
def perturbedLocalIterMSE (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t k : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, ‖(localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
          (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k +
        samPerturbation ρ (sampleGrad F i
          (localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
            (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k) (ξ t k i ω))) -
      dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i‖ ^ 2 ∂μ

/-- Defining equation for `perturbedLocalIterMSE`. -/
theorem perturbedLocalIterMSE_def (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t k : ℕ) :
    perturbedLocalIterMSE μ W F η ρ K Q ξ x₀ t k =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖(localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
              (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k +
            samPerturbation ρ (sampleGrad F i
              (localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
                (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k) (ξ t k i ω))) -
          dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i‖ ^ 2 ∂μ := by rfl

/-- Expected full-round client update energy `(1 / m) ∑_i E ‖z^t(i) - x^t(i)‖^2`. -/
def clientRoundMSE (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ ω, ‖localSAMOut F η ρ K (fun r τ j ↦ ξ r τ j ω)
        (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i -
      dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i‖ ^ 2 ∂μ

/-- Defining equation for `clientRoundMSE`. -/
theorem clientRoundMSE_def (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    clientRoundMSE μ W F η ρ K Q ξ x₀ t =
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖localSAMOut F η ρ K (fun r τ j ↦ ξ r τ j ω)
            (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i -
          dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i‖ ^ 2 ∂μ := by rfl

/-- Expected squared global gradient norm `E ‖∇ f(x̄^t)‖^2`. -/
def expectedGradNormSq [MeasurableSpace Ξ] (μ : Measure Ω) (𝒟 : Fin m → Measure Ξ)
    (W : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (K Q : ℕ) (ξ : ℕ → ℕ → Fin m → Ω → Ξ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∫ ω, ‖gradient (globalObj 𝒟 F) (avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω))‖ ^ 2 ∂μ

/-- Defining equation for `expectedGradNormSq`. -/
theorem expectedGradNormSq_def [MeasurableSpace Ξ] (μ : Measure Ω) (𝒟 : Fin m → Measure Ξ)
    (W : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (K Q : ℕ) (ξ : ℕ → ℕ → Fin m → Ω → Ξ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t =
      ∫ ω, ‖gradient (globalObj 𝒟 F)
        (avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω))‖ ^ 2 ∂μ := by rfl

/-- Expected global objective value `E[f(x̄^t)]`. -/
def expectedGlobalObj [MeasurableSpace Ξ] (μ : Measure Ω) (𝒟 : Fin m → Measure Ξ)
    (W : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (K Q : ℕ) (ξ : ℕ → ℕ → Fin m → Ω → Ξ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∫ ω, globalObj 𝒟 F (avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω)) ∂μ

/-- Defining equation for `expectedGlobalObj`. -/
theorem expectedGlobalObj_def [MeasurableSpace Ξ] (μ : Measure Ω) (𝒟 : Fin m → Measure Ξ)
    (W : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (K Q : ℕ) (ξ : ℕ → ℕ → Fin m → Ω → Ξ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ t =
      ∫ ω, globalObj 𝒟 F (avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω)) ∂μ := by rfl

/-- The full-round client update energy equals `localIterMSE` at inner step `K`. -/
theorem clientRoundMSE_eq_localIterMSE (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    clientRoundMSE μ W F η ρ K Q ξ x₀ t = localIterMSE μ W F η ρ K Q ξ x₀ t K := by
  simp [clientRoundMSE_def, localIterMSE_def]

/-- Under consensus initialization `IsConsensusInit x₀`, the initial consensus MSE vanishes. -/
theorem consensusMSE_zero_of_isConsensusInit (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) {x₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hinit : IsConsensusInit x₀) :
    consensusMSE μ W F η ρ K Q ξ x₀ 0 = 0 := by
  simp [consensusMSE_def, isConsensusInit_iff.mp hinit]

/-- At round `0`, `expectedGlobalObj` under a probability measure equals
`globalObj 𝒟 F (avgModel x₀)`. -/
theorem expectedGlobalObj_zero [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒟 : Fin m → Measure Ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    expectedGlobalObj μ 𝒟 W F η ρ K Q ξ x₀ 0 = globalObj 𝒟 F (avgModel x₀) := by
  simp [expectedGlobalObj_def]

/-- At round `0`, `expectedGradNormSq` under a probability measure equals
`‖gradient (globalObj 𝒟 F) (avgModel x₀)‖ ^ 2`. -/
theorem expectedGradNormSq_zero [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒟 : Fin m → Measure Ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ 0 =
      ‖gradient (globalObj 𝒟 F) (avgModel x₀)‖ ^ 2 := by
  simp [expectedGradNormSq_def]

/-- `consensusMSE` is nonnegative. -/
theorem consensusMSE_nonneg (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 ≤ consensusMSE μ W F η ρ K Q ξ x₀ t := by
  rw [consensusMSE_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- `localIterMSE` is nonnegative. -/
theorem localIterMSE_nonneg (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t k : ℕ) :
    0 ≤ localIterMSE μ W F η ρ K Q ξ x₀ t k := by
  rw [localIterMSE_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- `perturbedLocalIterMSE` is nonnegative. -/
theorem perturbedLocalIterMSE_nonneg (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t k : ℕ) :
    0 ≤ perturbedLocalIterMSE μ W F η ρ K Q ξ x₀ t k := by
  rw [perturbedLocalIterMSE_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- `clientRoundMSE` is nonnegative. -/
theorem clientRoundMSE_nonneg (μ : Measure Ω) (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 ≤ clientRoundMSE μ W F η ρ K Q ξ x₀ t := by
  rw [clientRoundMSE_eq_localIterMSE]
  exact localIterMSE_nonneg ..

/-- `expectedGradNormSq` is nonnegative. -/
theorem expectedGradNormSq_nonneg [MeasurableSpace Ξ] (μ : Measure Ω) (𝒟 : Fin m → Measure Ξ)
    (W : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (K Q : ℕ) (ξ : ℕ → ℕ → Fin m → Ω → Ξ)
    (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 ≤ expectedGradNormSq μ 𝒟 W F η ρ K Q ξ x₀ t := by
  rw [expectedGradNormSq_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end ExpectationQuantities

/-! ### 2. Joint measurability and second-moment bounds -/

section MeasurabilityAndMoments

variable {m d : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]

private theorem measurable_sampleGrad_fixed {𝒟 : Fin m → Measure Ξ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (sampleGrad F i x) := by
  rw [isSampleLipschitzSmooth_iff] at hs
  rw [hasBoundedVariance_iff] at hv
  have hcoord : ∀ r : Fin d, Measurable (fun z ↦ (sampleGrad F i x z).ofLp r) := by
    intro r
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single r (1 : ℝ)
    let g : ℕ → Ξ → ℝ := fun n z ↦
      ((n : ℝ) + 1) * (F i (x + ((n : ℝ) + 1)⁻¹ • e) z - F i x z)
    have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦
      measurable_const.mul ((hv.2.2.1 i _).sub (hv.2.2.1 i x))
    have htend : ∀ z : Ξ, Tendsto (fun n : ℕ ↦ g n z) atTop
        (𝓝 ((sampleGrad F i x z).ofLp r)) := by
      intro z
      have hdiff : HasFDerivAt (fun y ↦ F i y z)
          (innerSL ℝ (sampleGrad F i x z)) (x + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero, sampleGrad_def]
        exact ((hs.2.1 i z x).hasGradientAt).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      have hslope := (hdiff.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
      have hval : (innerSL ℝ (sampleGrad F i x z)) e = (sampleGrad F i x z).ofLp r := by
        simp [e, EuclideanSpace.inner_single_right]
      rw [hval] at hslope
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)⟩
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [g, Function.comp_def, smul_eq_mul] using hslope.comp hseq
    exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr htend)
  have hpi : Measurable (fun z (r : Fin d) ↦ (sampleGrad F i x z).ofLp r) :=
    Measurable.of_eval hcoord
  have heq : sampleGrad F i x =
      WithLp.toLp 2 ∘ (fun z (r : Fin d) ↦ (sampleGrad F i x z).ofLp r) := by
    funext z; rfl
  rw [heq]
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hpi

/-- Joint measurability of `(x, z) ↦ ∇_x F_i(x; z)` under samplewise `L`-smoothness and
sample measurability. -/
theorem measurable_uncurry_sampleGrad {𝒟 : Fin m → Measure Ξ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g) (i : Fin m) :
    Measurable (Function.uncurry (sampleGrad F i)) := by
  have hs' := isSampleLipschitzSmooth_iff.mp hs
  refine measurable_uncurry_of_continuous_of_measurable (fun z ↦ ?_)
    (fun x ↦ measurable_sampleGrad_fixed hs hv i x)
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hs'.1]
  exact hs'.2.2 i z x y

/-- Measurability of the SAM perturbation map `g ↦ samPerturbation ρ g`. -/
theorem measurable_samPerturbation (ρ : ℝ) :
    Measurable (samPerturbation (d := d) ρ) := by
  have h : samPerturbation (d := d) ρ = fun g ↦ (ρ / ‖g‖) • g :=
    funext fun g ↦ samPerturbation_def ρ g
  rw [h]
  exact (measurable_const.div continuous_norm.measurable).smul measurable_id

/-- Joint measurability of `(y, z) ↦ perturbedSampleGrad F ρ i y z`. -/
theorem measurable_uncurry_perturbedSampleGrad {𝒟 : Fin m → Measure Ξ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (ρ : ℝ) (i : Fin m) :
    Measurable (Function.uncurry (perturbedSampleGrad F ρ i)) := by
  have hsg := measurable_uncurry_sampleGrad hs hv i
  have hpert : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦
      (p.1 + samPerturbation ρ (sampleGrad F i p.1 p.2), p.2)) :=
    (measurable_fst.add ((measurable_samPerturbation ρ).comp hsg)).prodMk measurable_snd
  have heq : Function.uncurry (perturbedSampleGrad F ρ i) =
      Function.uncurry (sampleGrad F i) ∘
        fun p : EuclideanSpace ℝ (Fin d) × Ξ ↦
          (p.1 + samPerturbation ρ (sampleGrad F i p.1 p.2), p.2) :=
    funext fun ⟨y, z⟩ ↦ perturbedSampleGrad_def F ρ i y z
  rw [heq]
  exact hsg.comp hpert

omit [MeasurableSpace Ξ] in
/-- Samplewise `L`-smoothness bounds the difference between the perturbed SAM gradient and the
unperturbed mini-batch gradient by `L * ρ`. -/
theorem norm_perturbedSampleGrad_sub_sampleGrad_le
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L ρ : ℝ}
    (hs : IsSampleLipschitzSmooth F L) (hρ : 0 ≤ ρ)
    (i : Fin m) (y : EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    ‖perturbedSampleGrad F ρ i y z - sampleGrad F i y z‖ ≤ L * ρ := by
  rw [isSampleLipschitzSmooth_iff] at hs
  rw [perturbedSampleGrad_def]
  calc ‖sampleGrad F i (y + samPerturbation ρ (sampleGrad F i y z)) z - sampleGrad F i y z‖
      ≤ L * ‖(y + samPerturbation ρ (sampleGrad F i y z)) - y‖ := hs.2.2 i z _ y
    _ = L * ‖samPerturbation ρ (sampleGrad F i y z)‖ := by rw [add_sub_cancel_left]
    _ ≤ L * ρ := mul_le_mul_of_nonneg_left (norm_samPerturbation_le hρ _) hs.1

/-- Square-integrability `MemLp · 2 μ` of `ω ↦ sampleGrad F i (Y ω) (ξ t k i ω)` for any measurable
square-integrable random iterate `Y`. -/
theorem memLp_sampleGrad_comp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hYm : Measurable Y) (hYL2 : MemLp Y 2 μ) (t k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦ sampleGrad F i (Y ω) (ξ t k i ω)) 2 μ := by
  have hs' := isSampleLipschitzSmooth_iff.mp hs
  have hv' := hasBoundedVariance_iff.mp hv
  have hξ' := isIIDSampleSchedule_iff.mp hξ
  have h0m : Measurable (fun ω ↦ sampleGrad F i 0 (ξ t k i ω) - gradient (localObj 𝒟 F i) 0) :=
    ((measurable_sampleGrad_fixed hs hv i 0).sub measurable_const).comp (hξ'.1 t k i)
  have hint_sq_D := (hv'.2.2.2.2.2.2.1 i 0).1
  rw [← hξ'.2.1 t k i] at hint_sq_D
  have h0 : MemLp (fun ω ↦ sampleGrad F i 0 (ξ t k i ω)) 2 μ := by
    have hdiff := (memLp_two_iff_integrable_sq_norm h0m.aestronglyMeasurable).mpr
      ((integrable_map_measure hint_sq_D.aestronglyMeasurable
        (hξ'.1 t k i).aemeasurable).mp hint_sq_D)
    have hadd := hdiff.add (memLp_const (gradient (localObj 𝒟 F i) 0))
    have heq : (fun ω ↦ sampleGrad F i 0 (ξ t k i ω)) =
        (fun ω ↦ sampleGrad F i 0 (ξ t k i ω) - gradient (localObj 𝒟 F i) 0) +
          fun _ ↦ gradient (localObj 𝒟 F i) 0 := funext fun ω ↦ by simp [Pi.add_apply]
    rwa [heq]
  have hdiff_m : Measurable (fun ω ↦ sampleGrad F i (Y ω) (ξ t k i ω) -
      sampleGrad F i 0 (ξ t k i ω)) :=
    ((measurable_uncurry_sampleGrad hs hv i).comp (hYm.prodMk (hξ'.1 t k i))).sub
      ((measurable_sampleGrad_fixed hs hv i 0).comp (hξ'.1 t k i))
  have hdiff_L2 : MemLp (fun ω ↦ sampleGrad F i (Y ω) (ξ t k i ω) -
      sampleGrad F i 0 (ξ t k i ω)) 2 μ :=
    (hYL2.norm.const_mul L).mono' hdiff_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [sub_zero] using hs'.2.2 i (ξ t k i ω) (Y ω) 0)
  have hadd := hdiff_L2.add h0
  have heq : (fun ω ↦ sampleGrad F i (Y ω) (ξ t k i ω)) =
      (fun ω ↦ sampleGrad F i (Y ω) (ξ t k i ω) - sampleGrad F i 0 (ξ t k i ω)) +
        fun ω ↦ sampleGrad F i 0 (ξ t k i ω) := funext fun ω ↦ by simp [Pi.add_apply]
  rwa [heq]

/-- Square-integrability `MemLp · 2 μ` of `ω ↦ perturbedSampleGrad F ρ i (Y ω) (ξ t k i ω)` for any
measurable square-integrable random iterate `Y`. -/
theorem memLp_perturbedSampleGrad_comp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    (ρ : ℝ) {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hYm : Measurable Y) (hYL2 : MemLp Y 2 μ) (t k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦ perturbedSampleGrad F ρ i (Y ω) (ξ t k i ω)) 2 μ := by
  have hs' := isSampleLipschitzSmooth_iff.mp hs
  have hξ' := isIIDSampleSchedule_iff.mp hξ
  have hsg := memLp_sampleGrad_comp hs hv hξ hYm hYL2 t k i
  have hpm := (measurable_uncurry_perturbedSampleGrad hs hv ρ i).comp (hYm.prodMk (hξ'.1 t k i))
  have hsm := (measurable_uncurry_sampleGrad hs hv i).comp (hYm.prodMk (hξ'.1 t k i))
  have hdiff_L2 : MemLp (fun ω ↦ perturbedSampleGrad F ρ i (Y ω) (ξ t k i ω) -
      sampleGrad F i (Y ω) (ξ t k i ω)) 2 μ := by
    refine MemLp.of_bound (hpm.sub hsm).aestronglyMeasurable (L * |ρ|)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [perturbedSampleGrad_def]
    calc ‖sampleGrad F i (Y ω + samPerturbation ρ (sampleGrad F i (Y ω) (ξ t k i ω)))
            (ξ t k i ω) - sampleGrad F i (Y ω) (ξ t k i ω)‖
        ≤ L * ‖samPerturbation ρ (sampleGrad F i (Y ω) (ξ t k i ω))‖ := by
          simpa [add_sub_cancel_left] using hs'.2.2 i (ξ t k i ω)
            (Y ω + samPerturbation ρ (sampleGrad F i (Y ω) (ξ t k i ω))) (Y ω)
      _ ≤ L * |ρ| := by
          refine mul_le_mul_of_nonneg_left ?_ hs'.1
          rw [samPerturbation_def, norm_smul, Real.norm_eq_abs, abs_div, abs_norm]
          by_cases hg : sampleGrad F i (Y ω) (ξ t k i ω) = 0
          · simp [hg]
          · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg)]
  have hadd := hdiff_L2.add hsg
  have heq : (fun ω ↦ perturbedSampleGrad F ρ i (Y ω) (ξ t k i ω)) =
      (fun ω ↦ perturbedSampleGrad F ρ i (Y ω) (ξ t k i ω) - sampleGrad F i (Y ω) (ξ t k i ω)) +
        fun ω ↦ sampleGrad F i (Y ω) (ξ t k i ω) := funext fun ω ↦ by simp [Pi.add_apply]
  rwa [heq]

private theorem measurable_memLp_localSAMIter_aux {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (η ρ : ℝ) (t : ℕ)
    {X : Ω → Fin m → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, Measurable (fun ω ↦ X ω i)) (hXL2 : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (i : Fin m) (k : ℕ) :
    Measurable (fun ω ↦ localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (X ω) t i k) ∧
      MemLp (fun ω ↦ localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (X ω) t i k) 2 μ := by
  have hξ' := isIIDSampleSchedule_iff.mp hξ
  induction k with
  | zero => simpa [localSAMIter_zero] using And.intro (hXm i) (hXL2 i)
  | succ k ih =>
    have hpm := (measurable_uncurry_perturbedSampleGrad hs hv ρ i).comp (ih.1.prodMk (hξ'.1 t k i))
    have hpL2 := memLp_perturbedSampleGrad_comp ρ hs hv hξ ih.1 ih.2 t k i
    have heq : (fun ω ↦ localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (X ω) t i (k + 1)) =
        fun ω ↦ localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (X ω) t i k -
          η • perturbedSampleGrad F ρ i
            (localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω) (X ω) t i k) (ξ t k i ω) :=
      funext fun ω ↦ by rw [localSAMIter_succ, localSAMStep_def]
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact ih.1.sub ((measurable_const : Measurable (fun _ : Ω ↦ η)).smul hpm)
    · rw [heq]
      exact ih.2.sub (hpL2.const_smul η)

private theorem measurable_memLp_dfedSAMMGSRun_aux {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (∀ i, Measurable (fun ω ↦ dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i)) ∧
      (∀ i, MemLp (fun ω ↦ dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i) 2 μ) := by
  induction t with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp [dfedSAMMGSRun_apply, dfedSAMMGSTraj_zero]
    · simpa [dfedSAMMGSRun_apply, dfedSAMMGSTraj_zero] using (memLp_const (x₀ i))
  | succ t ih =>
    have hloc := fun l ↦
      measurable_memLp_localSAMIter_aux hs hv hξ η ρ t ih.1 ih.2 l K
    have hfn : ∀ i, (fun ω ↦ dfedSAMMGSRun W F η ρ K Q ξ x₀ (t + 1) ω i) =
        fun ω ↦ ∑ l : Fin m, (W ^ Q) i l •
          localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
            (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t l K := fun i ↦ funext fun ω ↦ by
      simp [dfedSAMMGSRun_apply, dfedSAMMGSTraj_succ, multiGossipIter_eq_pow_sum, localSAMOut_apply]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hfn i]
      exact Finset.measurable_sum Finset.univ fun l _ ↦
        (measurable_const : Measurable (fun _ : Ω ↦ (W ^ Q) i l)).smul (hloc l).1
    · rw [hfn i]
      exact memLp_finsetSum Finset.univ fun l _ ↦ ((hloc l).2).const_smul ((W ^ Q) i l)

/-- Measurability of the `DFedSAM-MGS` round iterate `ω ↦ x^t(ω)(i)`. -/
theorem measurable_dfedSAMMGSRun {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin m) :
    Measurable (fun ω ↦ dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i) :=
  (measurable_memLp_dfedSAMMGSRun_aux hs hv hξ W η ρ K Q x₀ t).1 i

/-- Square-integrability `MemLp · 2 μ` of the `DFedSAM-MGS` round iterate `ω ↦ x^t(ω)(i)`. -/
theorem memLp_dfedSAMMGSRun {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin m) :
    MemLp (fun ω ↦ dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i) 2 μ :=
  (measurable_memLp_dfedSAMMGSRun_aux hs hv hξ W η ρ K Q x₀ t).2 i

/-- Measurability of the inner local SAM iterate `ω ↦ y^{t,k}(ω)(i)`. -/
theorem measurable_localSAMIter {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin m) (k : ℕ) :
    Measurable (fun ω ↦ localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
      (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k) :=
  (measurable_memLp_localSAMIter_aux hs hv hξ η ρ t
    (measurable_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t)
    (memLp_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t) i k).1

/-- Square-integrability `MemLp · 2 μ` of the inner local SAM iterate `ω ↦ y^{t,k}(ω)(i)`. -/
theorem memLp_localSAMIter {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin m) (k : ℕ) :
    MemLp (fun ω ↦ localSAMIter F η ρ (fun r τ j ↦ ξ r τ j ω)
      (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω) t i k) 2 μ :=
  (measurable_memLp_localSAMIter_aux hs hv hξ η ρ t
    (measurable_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t)
    (memLp_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t) i k).2

/-- Square-integrability `MemLp · 2 μ` of the client-averaged rollout model `ω ↦ x̄^t(ω)`. -/
theorem memLp_avgModel_dfedSAMMGSRun {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    MemLp (fun ω ↦ avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω)) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ i : Fin m, dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ memLp_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t i
  have hfn : (fun ω ↦ avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω)) =
      fun ω ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω i :=
    funext fun ω ↦ avgModel_apply _
  rw [hfn]
  exact hsum.const_smul (m : ℝ)⁻¹

/-- Post-composition of a square-integrable random vector with a Lipschitz map remains in
`L²(μ)`. -/
theorem memLp_lipschitz_comp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 μ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    MemLp (fun ω ↦ g (Y ω)) 2 μ := by
  have hcont : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]
    exact hg x y
  have hmeas : AEStronglyMeasurable (fun ω ↦ g (Y ω) - g 0) μ :=
    (hcont.sub continuous_const).comp_aestronglyMeasurable hY.aestronglyMeasurable
  have hdiff : MemLp (fun ω ↦ g (Y ω) - g 0) 2 μ :=
    (hY.norm.const_mul L).mono' hmeas
      (Eventually.of_forall fun ω ↦ by simpa [sub_zero] using hg (Y ω) 0)
  have hadd := hdiff.add (memLp_const (g 0))
  have heq : (fun ω ↦ g (Y ω)) = (fun ω ↦ g (Y ω) - g 0) + fun _ ↦ g 0 :=
    funext fun ω ↦ by simp [Pi.add_apply]
  rwa [heq]

/-- Integrability of `ω ↦ globalObj 𝒟 F (avgModel (x^t(ω)))` along `DFedSAM-MGS` rollouts. -/
theorem integrable_globalObj_avgModel {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Fin m → Measure Ξ} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ_l σ_g : ℝ}
    {ξ : ℕ → ℕ → Fin m → Ω → Ξ}
    (hs : IsSampleLipschitzSmooth F L) (hv : HasBoundedVariance 𝒟 F σ_l σ_g)
    (hξ : IsIIDSampleSchedule μ 𝒟 ξ) (W : Matrix (Fin m) (Fin m) ℝ)
    (η ρ : ℝ) (K Q : ℕ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ globalObj 𝒟 F (avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω))) μ := by
  have hsm := (isLipschitzSmooth_localObj_of_sample hs hv).avgFun_hasLipschitzGrad
  have hX := memLp_avgModel_dfedSAMMGSRun hs hv hξ W η ρ K Q x₀ t
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ globalObj 𝒟 F (avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω))) μ := by
    rw [globalObj_def]
    exact hsm.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  let g0 := gradient (globalObj 𝒟 F) 0
  have hbound : Integrable (fun ω ↦ (|globalObj 𝒟 F 0| + ‖g0‖ ^ 2 / 2) + (1 / 2 + L / 2) *
      ‖avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω)‖ ^ 2) μ :=
    (integrable_const _).add ((hX.integrable_norm_pow (by decide)).const_mul _)
  refine hbound.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  let u : EuclideanSpace ℝ (Fin d) := avgModel (dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω)
  let val : ℝ := globalObj 𝒟 F u
  let val0 : ℝ := globalObj 𝒟 F 0
  have habs := hsm.abs_sub_sub_inner_le 0 u
  rw [← globalObj_def] at habs
  have habs' : |val - val0 - ⟪g0, u⟫| ≤ L / 2 * ‖u‖ ^ 2 := by
    simpa [val, val0, g0, sub_zero] using habs
  rw [abs_le] at habs'
  have h1 : |val| ≤ |val0| + |⟪g0, u⟫| + L / 2 * ‖u‖ ^ 2 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;>
      linarith [habs'.1, habs'.2, le_abs_self val0, neg_abs_le val0,
        le_abs_self ⟪g0, u⟫, neg_abs_le ⟪g0, u⟫]
  have h2 : |⟪g0, u⟫| ≤ ‖g0‖ ^ 2 / 2 + ‖u‖ ^ 2 / 2 := by
    have hcs := abs_real_inner_le_norm g0 u
    have hsq : 0 ≤ (‖g0‖ - ‖u‖) ^ 2 := sq_nonneg _
    nlinarith
  rw [Real.norm_eq_abs]
  change |val| ≤ |val0| + ‖g0‖ ^ 2 / 2 + (1 / 2 + L / 2) * ‖u‖ ^ 2
  nlinarith

end MeasurabilityAndMoments

end Papers.arxiv_2302_04083
