module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Crapis, Ciamac C. Moallemi, Shouqiao
   Wang, "Optimal Dynamic Fees for Blockchain Resources", arXiv:2309.12735v1,
   https://arxiv.org/abs/2309.12735v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12735.TargetLossAndEigen
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Filtration-Adapted Target-Loss and Eigenresource Optimal Policies (Theorems 1 and 3)

Full stochastic-process formalization of Theorems 1 and 3 from Crapis, Moallemi, and Wang (2023),
*Optimal Dynamic Fees for Blockchain Resources*, using a discrete-time filtration
`I : Filtration ℕ m0`, conditional expectations `P[· | I k]`, the class of $I_k$-adapted pricing
policies, endogenous state-observation dynamics (`demandStep`, `sensitivityStep`,
`eigenSensitivityStep`, and `observedDemand`), and long-term average cost optimality as
$K \to \infty$ (Problem Eq. (5) under Assumption 1 and Assumption 3).

## Main definitions

- `Papers.arxiv_2309_12735.IsPolicyAdapted`: $I_k$-adaptedness condition
  `∀ k, StronglyMeasurable[I k] (p (k + 1))`.
- `Papers.arxiv_2309_12735.obsDemandProcess`,
  `Papers.arxiv_2309_12735.expectedFiniteHorizonTargetAvgCost`: endogenous observed demand
  $y_k = d_k + B_k p_k + \epsilon_k^y$ and expected $K$-block average target loss.
- `Papers.arxiv_2309_12735.condExpGramMatrix`,
  `Papers.arxiv_2309_12735.condExpTargetCross`,
  `Papers.arxiv_2309_12735.condExpOptimalTargetLossPrice`,
  `Papers.arxiv_2309_12735.optimalTargetLossPolicy`: conditional-expectation Theorem 1 policy.
- `Papers.arxiv_2309_12735.condExpOptimalEigenPrice`,
  `Papers.arxiv_2309_12735.optimalEigenPolicy`: conditional-expectation Theorem 3 policy.

## Main results

- `Papers.arxiv_2309_12735.isPolicyAdapted_optimalTargetLossPolicy`,
  `Papers.arxiv_2309_12735.condExp_targetStageLoss_completion_of_squares`,
  `Papers.arxiv_2309_12735.condExp_targetStageLoss_optimal_le`,
  `Papers.arxiv_2309_12735.theorem_1_finiteHorizon_avg_le`,
  `Papers.arxiv_2309_12735.theorem_1_tendsto_longTermAvgCost_le`,
  `Papers.arxiv_2309_12735.theorem_1_stateSpace_finiteHorizon_avg_le`,
  `Papers.arxiv_2309_12735.theorem_1_stateSpace_tendsto_longTermAvgCost_le`:
  Theorem 1 (`optimal-policy.tex`, ).
- `Papers.arxiv_2309_12735.isPolicyAdapted_optimalEigenPolicy`,
  `Papers.arxiv_2309_12735.condExpGramMatrix_eigenSensitivityMatrix_ae`,
  `Papers.arxiv_2309_12735.condExpTargetCross_eigenSensitivityMatrix_ae`,
  `Papers.arxiv_2309_12735.condExpOptimalTargetLossPrice_eigenSensitivityMatrix_ae`,
  `Papers.arxiv_2309_12735.eigenPrice_condExpOptimalTargetLossPrice_eigenSensitivityMatrix_ae`,
  `Papers.arxiv_2309_12735.theorem_3_eigen_finiteHorizon_avg_le`,
  `Papers.arxiv_2309_12735.theorem_3_eigen_tendsto_longTermAvgCost_le`:
  Theorem 3 (`resource-design.tex`, ).
- `Papers.arxiv_2309_12735.exists_stochastic_targetLoss_eigen_filtration_witness`:
  non-vacuity witness on `Bool × Bool` with strictly increasing filtration `I 0 < I 1`.

## References

- D. Crapis, C. C. Moallemi, and S. Wang, *Optimal Dynamic Fees for Blockchain Resources*,
  arXiv:2309.12735v1 (2023), Sections 2–4 and Appendix A.
-/

public section

namespace Papers.arxiv_2309_12735

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### Private Measurability and Algebraic Helpers -/

section PrivateHelpers

private theorem stronglyMeasurable_pi_of_coord {Ω ι : Type*} [m : MeasurableSpace Ω] [Finite ι]
    {f : Ω → ι → ℝ} (hf : ∀ i, StronglyMeasurable[m] (fun ω ↦ f ω i)) :
    StronglyMeasurable[m] f :=
  (measurable_pi_iff.mpr fun i ↦ (hf i).measurable).stronglyMeasurable

private theorem stronglyMeasurable_coord {Ω ι : Type*} {m : MeasurableSpace Ω}
    {f : Ω → ι → ℝ} (hf : StronglyMeasurable[m] f) (i : ι) :
    StronglyMeasurable[m] (fun ω ↦ f ω i) :=
  (continuous_apply i).comp_stronglyMeasurable hf

private theorem measurable_matrix_det {Ω ι : Type*} [m : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, Measurable (fun ω ↦ M ω i j)) :
    Measurable (fun ω ↦ (M ω).det) := by
  simp_rw [Matrix.det_apply]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    (Finset.measurable_prod Finset.univ fun i _ ↦ hM (σ i) i).const_smul _

private theorem measurable_matrix_inv_entry {Ω ι : Type*} [m : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, Measurable (fun ω ↦ M ω i j)) (i j : ι) :
    Measurable (fun ω ↦ (M ω)⁻¹ i j) := by
  have hdet : Measurable (fun ω ↦ Ring.inverse (M ω).det) := by
    simp_rw [Ring.inverse_eq_inv']
    exact (measurable_matrix_det hM).inv
  have hadj : Measurable (fun ω ↦ (M ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact measurable_const
    · simp only [Matrix.updateRow_ne hr]; exact hM r c
  have hprod : Measurable ((fun ω ↦ Ring.inverse (M ω).det) * fun ω ↦ (M ω).adjugate i j) :=
    hdet.mul hadj
  convert hprod using 1

private theorem stronglyMeasurable_matrix_inv_mulVec {Ω ι : Type*} [m : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {M : Ω → Matrix ι ι ℝ} {v : Ω → ι → ℝ}
    (hM : ∀ i j, StronglyMeasurable[m] (fun ω ↦ M ω i j))
    (hv : ∀ i, StronglyMeasurable[m] (fun ω ↦ v ω i)) :
    StronglyMeasurable[m] (fun ω ↦ (M ω)⁻¹ *ᵥ v ω) := by
  refine stronglyMeasurable_pi_of_coord fun i ↦ ?_
  have hcoord : Measurable (fun ω ↦ ((M ω)⁻¹ *ᵥ v ω) i) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hmul : Measurable ((fun ω ↦ (M ω)⁻¹ i j) * fun ω ↦ v ω j) :=
      (measurable_matrix_inv_entry (fun r c ↦ (hM r c).measurable) i j).mul (hv j).measurable
    convert hmul using 1
  exact hcoord.stronglyMeasurable

private theorem stronglyMeasurable_mulVec_const {Ω ι : Type*} [m : MeasurableSpace Ω]
    [Fintype ι] (V : Matrix ι ι ℝ) {v : Ω → ι → ℝ}
    (hv : ∀ i, StronglyMeasurable[m] (fun ω ↦ v ω i)) :
    StronglyMeasurable[m] (fun ω ↦ V *ᵥ v ω) := by
  refine stronglyMeasurable_pi_of_coord fun i ↦ ?_
  have hcoord : Measurable (fun ω ↦ (V *ᵥ v ω) i) := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ (hv j).measurable.const_mul (V i j)
  exact hcoord.stronglyMeasurable

private theorem integrable_transpose_mulVec_noise {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {B : Ω → Matrix ι ι ℝ} {εy : Ω → ι → ℝ}
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P) (i : ι) :
    Integrable (fun ω ↦ ((B ω)ᵀ *ᵥ εy ω) i) P := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact integrable_finsetSum Finset.univ fun k _ ↦ (hB k i).integrable_mul (hε k)

private theorem targetStageLoss_observedDemand_decomp {ι : Type*} [Fintype ι]
    (d₀ : ι → ℝ) (B₀ : Matrix ι ι ℝ) (ε₀ t p pStar : ι → ℝ) :
    targetStageLoss (observedDemand d₀ B₀ p ε₀) t =
      targetStageLoss (observedDemand d₀ B₀ pStar ε₀) t +
        vecNormSq (B₀ *ᵥ (p - pStar)) +
        2 * ((observedDemand d₀ B₀ pStar ε₀ - t) ⬝ᵥ (B₀ *ᵥ (p - pStar))) := by
  simp only [targetStageLoss_apply, observedDemand_apply, vecNormSq_apply, dotProduct,
    Matrix.mulVec_sub, Pi.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem cross_term_pointwise {ι : Type*} [Fintype ι]
    (d₀ : ι → ℝ) (B₀ : Matrix ι ι ℝ) (ε₀ t pStar Δ : ι → ℝ) :
    (observedDemand d₀ B₀ pStar ε₀ - t) ⬝ᵥ (B₀ *ᵥ Δ) =
      (∑ i : ι, ∑ j : ι, (Δ i * pStar j) * ((B₀ᵀ * B₀) i j)) -
        (∑ i : ι, Δ i * ((B₀ᵀ *ᵥ (t - d₀)) i)) +
        (∑ i : ι, Δ i * ((B₀ᵀ *ᵥ ε₀) i)) := by
  have h1 : (observedDemand d₀ B₀ pStar ε₀ - t) ⬝ᵥ (B₀ *ᵥ Δ) =
      (B₀ᵀ *ᵥ (observedDemand d₀ B₀ pStar ε₀ - t)) ⬝ᵥ Δ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : B₀ᵀ *ᵥ (observedDemand d₀ B₀ pStar ε₀ - t) =
      (B₀ᵀ * B₀) *ᵥ pStar - B₀ᵀ *ᵥ (t - d₀) + B₀ᵀ *ᵥ ε₀ := by
    have hvec : observedDemand d₀ B₀ pStar ε₀ - t = B₀ *ᵥ pStar - (t - d₀) + ε₀ := by
      ext k; simp only [observedDemand_apply, Pi.sub_apply, Pi.add_apply]; ring
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [h1, h2, add_dotProduct, sub_dotProduct]
  congr 1
  · congr 1
    · simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem orth_diag_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    {d2 : ι → ℝ} (hne : ∀ i, d2 i ≠ 0) :
    (V * Matrix.diagonal d2 * Vᵀ) * (V * Matrix.diagonal (fun i ↦ (d2 i)⁻¹) * Vᵀ) = 1 ∧
      (V * Matrix.diagonal (fun i ↦ (d2 i)⁻¹) * Vᵀ) * (V * Matrix.diagonal d2 * Vᵀ) = 1 := by
  have hd1 : Matrix.diagonal d2 * Matrix.diagonal (fun i ↦ (d2 i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i ↦ d2 i * (d2 i)⁻¹) = fun _ ↦ 1 from funext fun i ↦ mul_inv_cancel₀ (hne i),
      Matrix.diagonal_one]
  have hd2 : Matrix.diagonal (fun i ↦ (d2 i)⁻¹) * Matrix.diagonal d2 = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i ↦ (d2 i)⁻¹ * d2 i) = fun _ ↦ 1 from funext fun i ↦ inv_mul_cancel₀ (hne i),
      Matrix.diagonal_one]
  constructor
  · calc
      V * Matrix.diagonal d2 * Vᵀ * (V * Matrix.diagonal (fun i ↦ (d2 i)⁻¹) * Vᵀ) =
          V * (Matrix.diagonal d2 * ((Vᵀ * V) * Matrix.diagonal (fun i ↦ (d2 i)⁻¹))) * Vᵀ := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVtV, Matrix.one_mul, hd1, Matrix.mul_one, hVVt]
  · calc
      V * Matrix.diagonal (fun i ↦ (d2 i)⁻¹) * Vᵀ * (V * Matrix.diagonal d2 * Vᵀ) =
          V * (Matrix.diagonal (fun i ↦ (d2 i)⁻¹) * ((Vᵀ * V) * Matrix.diagonal d2)) * Vᵀ := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVtV, Matrix.one_mul, hd2, Matrix.mul_one, hVVt]

end PrivateHelpers

/-! ### Section 1: Adapted Policies, Endogenous Observed Demand, and State Processes -/

section AdaptedPoliciesAndProcesses

/-- Policy adaptedness constraint (`optimal-policy.tex` line 67; `resource-design.tex` line 64):
for every block $k \ge 0$, the price vector $p_{k+1}$ is $I_k$-strongly measurable. -/
def IsPolicyAdapted {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    (I : Filtration ℕ m0) (p : ℕ → Ω → ι → ℝ) : Prop :=
  ∀ k, StronglyMeasurable[I k] (p (k + 1))

/-- Any deterministic policy sequence is $I$-adapted for every filtration `I`. -/
theorem isPolicyAdapted_const {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    (I : Filtration ℕ m0) (c : ℕ → ι → ℝ) :
    IsPolicyAdapted I (fun k _ ↦ c k) :=
  fun _ ↦ stronglyMeasurable_const

/-- Endogenous observed block resource demand process
$y_k(\omega) = d_k(\omega) + B_k(\omega) p_k(\omega) + \epsilon_k^y(\omega)$
(`model.tex` Eq. (2), ). -/
def obsDemandProcess {Ω ι : Type*} [Fintype ι]
    (d : ℕ → Ω → ι → ℝ) (B : ℕ → Ω → Matrix ι ι ℝ)
    (εy : ℕ → Ω → ι → ℝ) (p : ℕ → Ω → ι → ℝ) (k : ℕ) (ω : Ω) : ι → ℝ :=
  observedDemand (d k ω) (B k ω) (p k ω) (εy k ω)

/-- Evaluation of `obsDemandProcess` at block `k` and sample `ω`. -/
@[simp, grind =] lemma obsDemandProcess_apply {Ω ι : Type*} [Fintype ι]
    (d : ℕ → Ω → ι → ℝ) (B : ℕ → Ω → Matrix ι ι ℝ)
    (εy : ℕ → Ω → ι → ℝ) (p : ℕ → Ω → ι → ℝ) (k : ℕ) (ω : Ω) :
    obsDemandProcess d B εy p k ω = observedDemand (d k ω) (B k ω) (p k ω) (εy k ω) := by rfl

/-- Expected finite-horizon average target loss
$\mathbf{E}\left[\frac{1}{K} \sum_{k=1}^K \|y_k - t\|_2^2\right]$ for Problem Eq. (5) under
Assumption 1 ($\lambda = 0$), coupled endogenously to `obsDemandProcess`. -/
noncomputable def expectedFiniteHorizonTargetAvgCost {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (d : ℕ → Ω → ι → ℝ) (B : ℕ → Ω → Matrix ι ι ℝ)
    (εy : ℕ → Ω → ι → ℝ) (t : ι → ℝ) (p : ℕ → Ω → ι → ℝ) (K : ℕ) : ℝ :=
  ∫ ω, finiteHorizonAvgCost 0 t
    (fun k ↦ obsDemandProcess d B εy p k ω) (fun k ↦ p k ω) K ∂P

/-- Zero-horizon expected average target loss vanishes. -/
@[simp] theorem expectedFiniteHorizonTargetAvgCost_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) (d : ℕ → Ω → ι → ℝ) (B : ℕ → Ω → Matrix ι ι ℝ)
    (εy : ℕ → Ω → ι → ℝ) (t : ι → ℝ) (p : ℕ → Ω → ι → ℝ) :
    expectedFiniteHorizonTargetAvgCost P d B εy t p 0 = 0 := by
  simp [expectedFiniteHorizonTargetAvgCost]

/-- Integrability of $\|d + B p + \epsilon^y - t\|_2^2$ under finite second moments. -/
theorem integrable_targetStageLoss_observedDemand {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    {d : Ω → ι → ℝ} {B : Ω → Matrix ι ι ℝ} {p εy : Ω → ι → ℝ}
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hBp : ∀ i, MemLp (fun ω ↦ (B ω *ᵥ p ω) i) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P) (t : ι → ℝ) :
    Integrable (fun ω ↦ targetStageLoss (observedDemand (d ω) (B ω) (p ω) (εy ω)) t) P := by
  simp only [targetStageLoss_apply, observedDemand_apply]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hi : MemLp (fun ω ↦ d ω i + (B ω *ᵥ p ω) i + εy ω i - t i) 2 P :=
    (((hd i).add (hBp i)).add (hε i)).sub (memLp_const (t i))
  simpa only [Pi.mul_def] using hi.integrable_mul hi

/-- Under stagewise integrability, `expectedFiniteHorizonTargetAvgCost` equals the average of
the single-stage expected target losses. -/
theorem expectedFiniteHorizonTargetAvgCost_eq_avg_sum {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) (d : ℕ → Ω → ι → ℝ) (B : ℕ → Ω → Matrix ι ι ℝ)
    (εy : ℕ → Ω → ι → ℝ) (t : ι → ℝ) (p : ℕ → Ω → ι → ℝ) (K : ℕ)
    (hInt : ∀ k < K,
      Integrable (fun ω ↦ targetStageLoss (obsDemandProcess d B εy p (k + 1) ω) t) P) :
    expectedFiniteHorizonTargetAvgCost P d B εy t p K =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, targetStageLoss (obsDemandProcess d B εy p (k + 1) ω) t ∂P := by
  unfold expectedFiniteHorizonTargetAvgCost
  simp_rw [finiteHorizonAvgCost_zero_lambda, finiteHorizonTargetLoss_def]
  rw [integral_const_mul,
    integral_finsetSum (Finset.range K) fun k hk ↦ hInt k (Finset.mem_range.mp hk)]

/-- Almost-everywhere equal policies yield identical expected finite-horizon average target
costs. -/
theorem expectedFiniteHorizonTargetAvgCost_congr_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {d : ℕ → Ω → ι → ℝ} {B : ℕ → Ω → Matrix ι ι ℝ}
    {εy : ℕ → Ω → ι → ℝ} {t : ι → ℝ} {p₁ p₂ : ℕ → Ω → ι → ℝ}
    (hp : ∀ k, p₁ (k + 1) =ᵐ[P] p₂ (k + 1)) (K : ℕ) :
    expectedFiniteHorizonTargetAvgCost P d B εy t p₁ K =
      expectedFiniteHorizonTargetAvgCost P d B εy t p₂ K := by
  unfold expectedFiniteHorizonTargetAvgCost
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hp] with ω hω
  simp only [finiteHorizonAvgCost_zero_lambda, finiteHorizonTargetLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by simp only [obsDemandProcess_apply, hω k]

/-- Any demand process satisfying `demandStep` preserves coordinatewise $L^2(P)$ integrability
from its initial state $d_0$ and shock sequence $\epsilon^d$. -/
theorem memLp_of_demandStep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    {Ad : Matrix ι ι ℝ} {μd : ι → ℝ} {d εd : ℕ → Ω → ι → ℝ}
    (hd_dyn : ∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω))
    (hd₀ : ∀ i, MemLp (fun ω ↦ d 0 ω i) 2 P)
    (hεd : ∀ k i, MemLp (fun ω ↦ εd k ω i) 2 P) :
    ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P := by
  intro k
  induction k with
  | zero => exact hd₀
  | succ k ih =>
    intro i
    have hfun : (fun ω ↦ d (k + 1) ω i) =
        fun ω ↦ ((1 - Ad) *ᵥ μd) i + (Ad *ᵥ d k ω) i + εd k ω i :=
      funext fun ω ↦ by rw [hd_dyn k ω, demandStep_apply]
    rw [hfun]
    exact ((memLp_const _).add (memLp_mulVec Ad ih i)).add (hεd k i)

/-- Any sensitivity matrix process satisfying `sensitivityStep` preserves entrywise $L^2(P)$
integrability from its initial state $B_0$ and shock sequence $\epsilon^B$. -/
theorem memLp_of_sensitivityStep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    {AB : Matrix (ι × ι) (ι × ι) ℝ} {μB : ι × ι → ℝ}
    {B : ℕ → Ω → Matrix ι ι ℝ} {εB : ℕ → Ω → ι × ι → ℝ}
    (hB_dyn : ∀ k ω, B (k + 1) ω = sensitivityStep AB μB (B k ω) (εB k ω))
    (hB₀ : ∀ i j, MemLp (fun ω ↦ B 0 ω i j) 2 P)
    (hεB : ∀ k p, MemLp (fun ω ↦ εB k ω p) 2 P) :
    ∀ k i j, MemLp (fun ω ↦ B k ω i j) 2 P := by
  intro k
  induction k with
  | zero => exact hB₀
  | succ k ih =>
    have hvec : ∀ p : ι × ι, MemLp (fun ω ↦ matVec (B k ω) p) 2 P :=
      fun p ↦ by simpa only [matVec_apply] using ih p.2 p.1
    intro i j
    have hfun : (fun ω ↦ B (k + 1) ω i j) =
        fun ω ↦ ((1 - AB) *ᵥ μB) (j, i) + (AB *ᵥ matVec (B k ω)) (j, i) + εB k ω (j, i) :=
      funext fun ω ↦ by rw [hB_dyn k ω, sensitivityStep_apply, sensitivityVecStep_apply]
    rw [hfun]
    exact ((memLp_const _).add (memLp_mulVec AB hvec (j, i))).add (hεB k (j, i))

/-- Any eigenprice-sensitivity process satisfying `eigenSensitivityStep` preserves coordinatewise
$L^2(P)$ integrability from its initial state $\delta_0$ and shock sequence $\epsilon^\delta$. -/
theorem memLp_of_eigenSensitivityStep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    {Aδ : Matrix ι ι ℝ} {μδ : ι → ℝ} {δ εδ : ℕ → Ω → ι → ℝ}
    (hδ_dyn : ∀ k ω, δ (k + 1) ω = eigenSensitivityStep Aδ μδ (δ k ω) (εδ k ω))
    (hδ₀ : ∀ i, MemLp (fun ω ↦ δ 0 ω i) 2 P)
    (hεδ : ∀ k i, MemLp (fun ω ↦ εδ k ω i) 2 P) :
    ∀ k i, MemLp (fun ω ↦ δ k ω i) 2 P :=
  memLp_of_demandStep
    (fun k ω ↦ by rw [hδ_dyn k ω, eigenSensitivityStep_def, ← demandStep_def]) hδ₀ hεδ

/-- Entrywise $L^2(P)$ integrability of `eigenSensitivityMatrix U V (δ ω)`. -/
theorem memLp_eigenSensitivityMatrix {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} (U V : Matrix ι ι ℝ) {δ : Ω → ι → ℝ}
    (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P) (i j : ι) :
    MemLp (fun ω ↦ eigenSensitivityMatrix U V (δ ω) i j) 2 P := by
  have hfun : (fun ω ↦ eigenSensitivityMatrix U V (δ ω) i j) =
      fun ω ↦ ∑ k : ι, (U i k * V j k) * δ ω k := by
    ext ω
    rw [eigenSensitivityMatrix_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  rw [hfun]
  exact memLp_finsetSum Finset.univ fun k _ ↦ (hδ k).const_mul (U i k * V j k)

end AdaptedPoliciesAndProcesses

/-! ### Section 2: Conditional-Expectation Theorem 1 -/

section CondExpTheorem1

/-- Conditional expected sensitivity Gram matrix $\mathbf{E}[B^\intercal B \mid m](\omega)$
(`optimal-policy.tex` Theorem 1, , line 99). -/
noncomputable def condExpGramMatrix {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι]
    (P : Measure[m0] Ω) (m : MeasurableSpace Ω) (B : Ω → Matrix ι ι ℝ) (ω : Ω) : Matrix ι ι ℝ :=
  fun i j ↦ (P[fun ω' ↦ ((B ω')ᵀ * B ω') i j | m]) ω

/-- Entry `(i, j)` of `condExpGramMatrix P m B ω`. -/
@[simp, grind =] lemma condExpGramMatrix_apply {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι]
    (P : Measure[m0] Ω) (m : MeasurableSpace Ω) (B : Ω → Matrix ι ι ℝ) (ω : Ω) (i j : ι) :
    condExpGramMatrix P m B ω i j = (P[fun ω' ↦ ((B ω')ᵀ * B ω') i j | m]) ω := by rfl

/-- Conditional expected target-deviation cross-term vector
$\mathbf{E}[B^\intercal (t - d) \mid m](\omega)$ (`optimal-policy.tex` Theorem 1, line 99). -/
noncomputable def condExpTargetCross {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι]
    (P : Measure[m0] Ω) (m : MeasurableSpace Ω) (B : Ω → Matrix ι ι ℝ)
    (d : Ω → ι → ℝ) (t : ι → ℝ) (ω : Ω) : ι → ℝ :=
  fun i ↦ (P[fun ω' ↦ ((B ω')ᵀ *ᵥ (t - d ω')) i | m]) ω

/-- Coordinate `i` of `condExpTargetCross P m B d t ω`. -/
@[simp, grind =] lemma condExpTargetCross_apply {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι]
    (P : Measure[m0] Ω) (m : MeasurableSpace Ω) (B : Ω → Matrix ι ι ℝ)
    (d : Ω → ι → ℝ) (t : ι → ℝ) (ω : Ω) (i : ι) :
    condExpTargetCross P m B d t ω i = (P[fun ω' ↦ ((B ω')ᵀ *ᵥ (t - d ω')) i | m]) ω := by rfl

/-- Conditional-expectation Theorem 1 optimal target-loss pricing rule
$p^*(\omega) = [\mathbf{E}(B^\intercal B \mid m)(\omega)]^{-1}
  \mathbf{E}(B^\intercal (t - d) \mid m)(\omega)$ (`optimal-policy.tex` line 99). -/
noncomputable def condExpOptimalTargetLossPrice {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (P : Measure[m0] Ω) (m : MeasurableSpace Ω)
    (B : Ω → Matrix ι ι ℝ) (d : Ω → ι → ℝ) (t : ι → ℝ) (ω : Ω) : ι → ℝ :=
  (condExpGramMatrix P m B ω)⁻¹ *ᵥ condExpTargetCross P m B d t ω

/-- Evaluation of `condExpOptimalTargetLossPrice P m B d t` at `ω`. -/
@[simp, grind =] lemma condExpOptimalTargetLossPrice_apply {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (P : Measure[m0] Ω) (m : MeasurableSpace Ω)
    (B : Ω → Matrix ι ι ℝ) (d : Ω → ι → ℝ) (t : ι → ℝ) (ω : Ω) :
    condExpOptimalTargetLossPrice P m B d t ω =
      (condExpGramMatrix P m B ω)⁻¹ *ᵥ condExpTargetCross P m B d t ω := by rfl

/-- `condExpOptimalTargetLossPrice P m B d t` is $m$-strongly measurable. -/
theorem stronglyMeasurable_condExpOptimalTargetLossPrice {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (P : Measure[m0] Ω) (m : MeasurableSpace Ω)
    (B : Ω → Matrix ι ι ℝ) (d : Ω → ι → ℝ) (t : ι → ℝ) :
    StronglyMeasurable[m] (condExpOptimalTargetLossPrice P m B d t) :=
  @stronglyMeasurable_matrix_inv_mulVec Ω ι m _ _ _ _
    (fun _ _ ↦ stronglyMeasurable_condExp) (fun _ ↦ stronglyMeasurable_condExp)

/-- Dynamic fee policy induced by Theorem 1 (`optimal-policy.tex` Theorem 1, line 99). -/
noncomputable def optimalTargetLossPolicy {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (P : Measure[m0] Ω) (I : Filtration ℕ m0)
    (B : ℕ → Ω → Matrix ι ι ℝ) (d : ℕ → Ω → ι → ℝ)
    (t : ι → ℝ) (p₀ : Ω → ι → ℝ) : ℕ → Ω → ι → ℝ
  | 0 => p₀
  | k + 1 => condExpOptimalTargetLossPrice P (I k) (B (k + 1)) (d (k + 1)) t

/-- Initial price of `optimalTargetLossPolicy`. -/
@[simp, grind =] lemma optimalTargetLossPolicy_zero {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (P : Measure[m0] Ω) (I : Filtration ℕ m0)
    (B : ℕ → Ω → Matrix ι ι ℝ) (d : ℕ → Ω → ι → ℝ) (t : ι → ℝ) (p₀ : Ω → ι → ℝ) :
    optimalTargetLossPolicy P I B d t p₀ 0 = p₀ := by rfl

/-- Step `k + 1` of `optimalTargetLossPolicy`. -/
@[simp, grind =] lemma optimalTargetLossPolicy_succ {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (P : Measure[m0] Ω) (I : Filtration ℕ m0)
    (B : ℕ → Ω → Matrix ι ι ℝ) (d : ℕ → Ω → ι → ℝ) (t : ι → ℝ) (p₀ : Ω → ι → ℝ) (k : ℕ) :
    optimalTargetLossPolicy P I B d t p₀ (k + 1) =
      condExpOptimalTargetLossPrice P (I k) (B (k + 1)) (d (k + 1)) t := by rfl

/-- The Theorem 1 pricing policy `optimalTargetLossPolicy` is $I$-adapted. -/
theorem isPolicyAdapted_optimalTargetLossPolicy {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (P : Measure[m0] Ω) (I : Filtration ℕ m0)
    (B : ℕ → Ω → Matrix ι ι ℝ) (d : ℕ → Ω → ι → ℝ) (t : ι → ℝ) (p₀ : Ω → ι → ℝ) :
    IsPolicyAdapted I (optimalTargetLossPolicy P I B d t p₀) :=
  fun k ↦ stronglyMeasurable_condExpOptimalTargetLossPrice P (I k) (B (k + 1)) (d (k + 1)) t

/-- Almost-everywhere normal equation
$\mathbf{E}[B^\intercal B \mid m]\,p^* = \mathbf{E}[B^\intercal (t - d) \mid m]$. -/
theorem condExpGramMatrix_mulVec_optimal_ae {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {B : Ω → Matrix ι ι ℝ} (d : Ω → ι → ℝ) (t : ι → ℝ)
    (hG : ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P m B ω)) :
    ∀ᵐ ω ∂P,
      condExpGramMatrix P m B ω *ᵥ condExpOptimalTargetLossPrice P m B d t ω =
        condExpTargetCross P m B d t ω := by
  filter_upwards [hG] with ω hω
  rw [condExpOptimalTargetLossPrice_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((condExpGramMatrix P m B ω).isUnit_iff_isUnit_det.mp hω),
    Matrix.one_mulVec]

/-- Truncated cross-term orthogonality for a bounded $m$-measurable cutoff $\chi$. -/
private theorem integral_truncated_cross_term_eq_zero {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {d : Ω → ι → ℝ} {B : Ω → Matrix ι ι ℝ} {εy : Ω → ι → ℝ} {t : ι → ℝ}
    {p : Ω → ι → ℝ} {χ : Ω → ℝ} {C : ℝ}
    (hp_meas : StronglyMeasurable[m] p) (hχ_meas : StronglyMeasurable[m] χ)
    (hχ_Δ : ∀ i ω, ‖χ ω * (p ω - condExpOptimalTargetLossPrice P m B d t ω) i‖ ≤ C)
    (hχ_Δp : ∀ i j ω, ‖χ ω * (p ω - condExpOptimalTargetLossPrice P m B d t ω) i *
        condExpOptimalTargetLossPrice P m B d t ω j‖ ≤ C * C)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P)
    (hBε : ∀ i, P[fun ω ↦ ((B ω)ᵀ *ᵥ εy ω) i | m] =ᵐ[P] 0)
    (hG : ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P m B ω)) :
    ∫ ω, χ ω * ((observedDemand (d ω) (B ω)
        (condExpOptimalTargetLossPrice P m B d t ω) (εy ω) - t) ⬝ᵥ
      (B ω *ᵥ (p ω - condExpOptimalTargetLossPrice P m B d t ω))) ∂P = 0 := by
  set pStar := condExpOptimalTargetLossPrice P m B d t
  set Δ : Ω → ι → ℝ := fun ω ↦ p ω - pStar ω
  have hpStar_meas : StronglyMeasurable[m] pStar :=
    stronglyMeasurable_condExpOptimalTargetLossPrice P m B d t
  have hsm_Δ : ∀ i, StronglyMeasurable[m] (fun ω ↦ χ ω * Δ ω i) :=
    fun i ↦ hχ_meas.mul (stronglyMeasurable_coord (hp_meas.sub hpStar_meas) i)
  have hsm_Δp : ∀ i j, StronglyMeasurable[m] (fun ω ↦ χ ω * Δ ω i * pStar ω j) :=
    fun i j ↦ (hsm_Δ i).mul (stronglyMeasurable_coord hpStar_meas j)
  have hint1 : ∀ i j, Integrable (fun ω ↦ (χ ω * Δ ω i * pStar ω j) * ((B ω)ᵀ * B ω) i j) P :=
    fun i j ↦ (integrable_transpose_mul_entry hB i j).bdd_mul
      ((hsm_Δp i j).mono hm).aestronglyMeasurable (Filter.Eventually.of_forall (hχ_Δp i j))
  have hint2 : ∀ i, Integrable (fun ω ↦ (χ ω * Δ ω i) * ((B ω)ᵀ *ᵥ (t - d ω)) i) P :=
    fun i ↦ (integrable_transpose_mulVec_sub hB hd t i).bdd_mul
      ((hsm_Δ i).mono hm).aestronglyMeasurable (Filter.Eventually.of_forall (hχ_Δ i))
  have hint3 : ∀ i, Integrable (fun ω ↦ (χ ω * Δ ω i) * ((B ω)ᵀ *ᵥ εy ω) i) P :=
    fun i ↦ (integrable_transpose_mulVec_noise hB hε i).bdd_mul
      ((hsm_Δ i).mono hm).aestronglyMeasurable (Filter.Eventually.of_forall (hχ_Δ i))
  have hint1_ce : ∀ i j,
      Integrable (fun ω ↦ (χ ω * Δ ω i * pStar ω j) * condExpGramMatrix P m B ω i j) P :=
    fun i j ↦ integrable_condExp.bdd_mul
      ((hsm_Δp i j).mono hm).aestronglyMeasurable (Filter.Eventually.of_forall (hχ_Δp i j))
  have hint2_ce : ∀ i,
      Integrable (fun ω ↦ (χ ω * Δ ω i) * condExpTargetCross P m B d t ω i) P :=
    fun i ↦ integrable_condExp.bdd_mul
      ((hsm_Δ i).mono hm).aestronglyMeasurable (Filter.Eventually.of_forall (hχ_Δ i))
  have hpt : (fun ω ↦ χ ω * ((observedDemand (d ω) (B ω) (pStar ω) (εy ω) - t) ⬝ᵥ
      (B ω *ᵥ Δ ω))) =
      fun ω ↦
        (∑ i : ι, ∑ j : ι, (χ ω * Δ ω i * pStar ω j) * ((B ω)ᵀ * B ω) i j) -
          (∑ i : ι, (χ ω * Δ ω i) * ((B ω)ᵀ *ᵥ (t - d ω)) i) +
          (∑ i : ι, (χ ω * Δ ω i) * ((B ω)ᵀ *ᵥ εy ω) i) := by
    ext ω
    rw [cross_term_pointwise]
    simp only [mul_add, mul_sub, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hs1 := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint1 i j
  have hs2 := integrable_finsetSum Finset.univ fun i _ ↦ hint2 i
  have hs3 := integrable_finsetSum Finset.univ fun i _ ↦ hint3 i
  have hs1_ce := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint1_ce i j
  have hs2_ce := integrable_finsetSum Finset.univ fun i _ ↦ hint2_ce i
  have hs12 : Integrable
      (fun ω ↦ (∑ i : ι, ∑ j : ι, (χ ω * Δ ω i * pStar ω j) * ((B ω)ᵀ * B ω) i j) -
        ∑ i : ι, (χ ω * Δ ω i) * ((B ω)ᵀ *ᵥ (t - d ω)) i) P :=
    by simpa only [Pi.sub_def] using hs1.sub hs2
  rw [hpt, integral_add hs12 hs3, integral_sub hs1 hs2,
    integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint1 i j),
    integral_finsetSum Finset.univ (fun i _ ↦ hint2 i),
    integral_finsetSum Finset.univ (fun i _ ↦ hint3 i)]
  have h3 : ∑ i : ι, ∫ ω, (χ ω * Δ ω i) * ((B ω)ᵀ *ᵥ εy ω) i ∂P = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← integral_condExp hm]
    have hpo := condExp_mul_of_stronglyMeasurable_left (hsm_Δ i) (hint3 i)
      (integrable_transpose_mulVec_noise hB hε i)
    have h0 : P[fun ω ↦ (χ ω * Δ ω i) * ((B ω)ᵀ *ᵥ εy ω) i | m] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hpo, hBε i] with ω hω1 hω0
      simp only [Pi.mul_def, Pi.mul_apply, Pi.zero_apply] at hω1 hω0
      rw [hω1, hω0, mul_zero]
    rw [integral_congr_ae h0, integral_zero]
  have h1 :
      (∑ i : ι, ∫ ω, ∑ j : ι, (χ ω * Δ ω i * pStar ω j) * ((B ω)ᵀ * B ω) i j ∂P) =
        ∫ ω, ∑ i : ι, ∑ j : ι,
          (χ ω * Δ ω i * pStar ω j) * condExpGramMatrix P m B ω i j ∂P := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint1_ce i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint1 i j,
      integral_finsetSum Finset.univ fun j _ ↦ hint1_ce i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_condExp hm]
    exact integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left (hsm_Δp i j) (hint1 i j)
        (integrable_transpose_mul_entry hB i j))
  have h2 :
      (∑ i : ι, ∫ ω, (χ ω * Δ ω i) * ((B ω)ᵀ *ᵥ (t - d ω)) i ∂P) =
        ∫ ω, ∑ i : ι, (χ ω * Δ ω i) * condExpTargetCross P m B d t ω i ∂P := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint2_ce i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_condExp hm]
    exact integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left (hsm_Δ i) (hint2 i)
        (integrable_transpose_mulVec_sub hB hd t i))
  rw [h3, add_zero, h1, h2, ← integral_sub hs1_ce hs2_ce]
  have hzero_ae :
      (fun ω ↦
        (∑ i : ι, ∑ j : ι, (χ ω * Δ ω i * pStar ω j) * condExpGramMatrix P m B ω i j) -
          ∑ i : ι, (χ ω * Δ ω i) * condExpTargetCross P m B d t ω i) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [condExpGramMatrix_mulVec_optimal_ae d t hG] with ω hω
    have hcomb :
        (∑ i : ι, ∑ j : ι, (χ ω * Δ ω i * pStar ω j) * condExpGramMatrix P m B ω i j) -
          ∑ i : ι, (χ ω * Δ ω i) * condExpTargetCross P m B d t ω i =
          ∑ i : ι, (χ ω * Δ ω i) *
            ((condExpGramMatrix P m B ω *ᵥ pStar ω) i - condExpTargetCross P m B d t ω i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomb, hω]
    simp
  rw [integral_congr_ae hzero_ae, integral_zero]

/-- Conditional-expectation orthogonality identity proved by $m$-measurable truncation and
dominated convergence without boundedness assumptions on $p$ or $p^*$. -/
private theorem integral_cross_term_eq_zero {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {d : Ω → ι → ℝ} {B : Ω → Matrix ι ι ℝ} {εy : Ω → ι → ℝ} {t : ι → ℝ} {p : Ω → ι → ℝ}
    (hp_meas : StronglyMeasurable[m] p)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P)
    (hBp : ∀ i, MemLp (fun ω ↦ (B ω *ᵥ p ω) i) 2 P)
    (hBpStar : ∀ i, MemLp
      (fun ω ↦ (B ω *ᵥ condExpOptimalTargetLossPrice P m B d t ω) i) 2 P)
    (hBε : ∀ i, P[fun ω ↦ ((B ω)ᵀ *ᵥ εy ω) i | m] =ᵐ[P] 0)
    (hG : ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P m B ω)) :
    ∫ ω, (observedDemand (d ω) (B ω) (condExpOptimalTargetLossPrice P m B d t ω) (εy ω) - t) ⬝ᵥ
      (B ω *ᵥ (p ω - condExpOptimalTargetLossPrice P m B d t ω)) ∂P = 0 := by
  set pStar := condExpOptimalTargetLossPrice P m B d t
  set Δ : Ω → ι → ℝ := fun ω ↦ p ω - pStar ω
  have hpStar_meas : StronglyMeasurable[m] pStar :=
    stronglyMeasurable_condExpOptimalTargetLossPrice P m B d t
  have hΔ_meas : StronglyMeasurable[m] Δ := hp_meas.sub hpStar_meas
  set f : Ω → ℝ := fun ω ↦
    (observedDemand (d ω) (B ω) (pStar ω) (εy ω) - t) ⬝ᵥ (B ω *ᵥ Δ ω)
  have hf_int : Integrable f P := by
    have hres : ∀ i, MemLp (fun ω ↦ (observedDemand (d ω) (B ω) (pStar ω) (εy ω) - t) i) 2 P :=
      fun i ↦ by
        simpa only [Pi.sub_def, Pi.add_def, Pi.sub_apply, observedDemand_apply] using
          (((hd i).add (hBpStar i)).add (hε i)).sub (memLp_const (t i))
    have hBΔ : ∀ i, MemLp (fun ω ↦ (B ω *ᵥ Δ ω) i) 2 P := fun i ↦ by
      have hEq : (fun ω ↦ (B ω *ᵥ Δ ω) i) = fun ω ↦ (B ω *ᵥ p ω) i - (B ω *ᵥ pStar ω) i :=
        funext fun ω ↦ by simp [Δ, Matrix.mulVec_sub]
      rw [hEq]
      exact (hBp i).sub (hBpStar i)
    exact integrable_finsetSum Finset.univ fun i _ ↦
      by simpa only [Pi.mul_def] using (hres i).integrable_mul (hBΔ i)
  let E : ℕ → Set Ω := fun n ↦
    (⋂ i : ι, {ω | |Δ ω i| ≤ (n : ℝ)}) ∩ (⋂ i : ι, {ω | |pStar ω i| ≤ (n : ℝ)})
  have hE_meas : ∀ n, MeasurableSet[m] (E n) := fun n ↦
    (MeasurableSet.iInter fun i ↦
      @measurableSet_le _ _ _ _ _ m _ _ _ _ _
        (stronglyMeasurable_coord hΔ_meas i).norm.measurable measurable_const).inter
    (MeasurableSet.iInter fun i ↦
      @measurableSet_le _ _ _ _ _ m _ _ _ _ _
        (stronglyMeasurable_coord hpStar_meas i).norm.measurable measurable_const)
  let χ : ℕ → Ω → ℝ := fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ))
  have hχ_meas : ∀ n, StronglyMeasurable[m] (χ n) :=
    fun n ↦ stronglyMeasurable_const.indicator (hE_meas n)
  have hstep_zero : ∀ n, ∫ ω, χ n ω * f ω ∂P = 0 := fun n ↦
    integral_truncated_cross_term_eq_zero hm hp_meas (hχ_meas n)
      (fun i ω ↦ by
        change ‖χ n ω * Δ ω i‖ ≤ (n : ℝ)
        by_cases hω : ω ∈ E n
        · rw [show χ n ω = 1 by simp [χ, hω], one_mul, Real.norm_eq_abs]
          exact Set.mem_iInter.mp hω.1 i
        · simp [χ, hω])
      (fun i j ω ↦ by
        change ‖χ n ω * Δ ω i * pStar ω j‖ ≤ (n : ℝ) * (n : ℝ)
        by_cases hω : ω ∈ E n
        · rw [show χ n ω = 1 by simp [χ, hω], one_mul, norm_mul, Real.norm_eq_abs,
            Real.norm_eq_abs]
          exact mul_le_mul (Set.mem_iInter.mp hω.1 i) (Set.mem_iInter.mp hω.2 j)
            (abs_nonneg _) (Nat.cast_nonneg n)
        · simp only [χ, Set.indicator_of_notMem hω, zero_mul, norm_zero]; positivity)
      hd hB hε hBε hG
  have hlim : Tendsto (fun n ↦ ∫ ω, χ n ω * f ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖)
      (fun n ↦ ((hχ_meas n).mono hm).aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      hf_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [norm_mul]
        have h1 : ‖χ n ω‖ ≤ 1 := by by_cases hω : ω ∈ E n <;> simp [χ, hω]
        calc ‖χ n ω‖ * ‖f ω‖ ≤ 1 * ‖f ω‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖f ω‖ := one_mul _)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge ((∑ i : ι, |Δ ω i|) + ∑ i : ι, |pStar ω i|)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hmem : ω ∈ E n := ⟨Set.mem_iInter.mpr fun i ↦ by
      change |Δ ω i| ≤ (n : ℝ)
      have h1 : |Δ ω i| ≤ ∑ j : ι, |Δ ω j| :=
        Finset.single_le_sum (f := fun j ↦ |Δ ω j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j : ι, |pStar ω j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      linarith [Nat.cast_le (α := ℝ).mpr hn],
      Set.mem_iInter.mpr fun i ↦ by
      change |pStar ω i| ≤ (n : ℝ)
      have h1 : |pStar ω i| ≤ ∑ j : ι, |pStar ω j| :=
        Finset.single_le_sum (f := fun j ↦ |pStar ω j|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j : ι, |Δ ω j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      linarith [Nat.cast_le (α := ℝ).mpr hn]⟩
    simp [χ, hmem]
  exact tendsto_nhds_unique hlim (by simpa only [hstep_zero] using tendsto_const_nhds)

/-- **Single-stage conditional-expectation completion of squares (Theorem 1 core)**:
$$\mathbf{E}[\|d + B p^* + \epsilon^y - t\|_2^2] + \mathbf{E}[\|B(p - p^*)\|_2^2]
  = \mathbf{E}[\|d + B p + \epsilon^y - t\|_2^2]$$
for every $m$-strongly measurable square-integrable pricing action $p$. -/
theorem condExp_targetStageLoss_completion_of_squares {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {d : Ω → ι → ℝ} {B : Ω → Matrix ι ι ℝ} {εy : Ω → ι → ℝ} {t : ι → ℝ} {p : Ω → ι → ℝ}
    (hp_meas : StronglyMeasurable[m] p)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P)
    (hBp : ∀ i, MemLp (fun ω ↦ (B ω *ᵥ p ω) i) 2 P)
    (hBpStar : ∀ i, MemLp
      (fun ω ↦ (B ω *ᵥ condExpOptimalTargetLossPrice P m B d t ω) i) 2 P)
    (hBε : ∀ i, P[fun ω ↦ ((B ω)ᵀ *ᵥ εy ω) i | m] =ᵐ[P] 0)
    (hG : ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P m B ω)) :
    (∫ ω, targetStageLoss
        (observedDemand (d ω) (B ω) (condExpOptimalTargetLossPrice P m B d t ω) (εy ω)) t ∂P) +
      (∫ ω, vecNormSq (B ω *ᵥ (p ω - condExpOptimalTargetLossPrice P m B d t ω)) ∂P) =
      ∫ ω, targetStageLoss (observedDemand (d ω) (B ω) (p ω) (εy ω)) t ∂P := by
  set pStar := condExpOptimalTargetLossPrice P m B d t
  have hint_star :
      Integrable (fun ω ↦ targetStageLoss (observedDemand (d ω) (B ω) (pStar ω) (εy ω)) t) P :=
    integrable_targetStageLoss_observedDemand hd hBpStar hε t
  have hBΔ : ∀ i, MemLp (fun ω ↦ (B ω *ᵥ (p ω - pStar ω)) i) 2 P := fun i ↦ by
    have hEq : (fun ω ↦ (B ω *ᵥ (p ω - pStar ω)) i) =
        fun ω ↦ (B ω *ᵥ p ω) i - (B ω *ᵥ pStar ω) i :=
      funext fun ω ↦ by simp [Matrix.mulVec_sub]
    rw [hEq]
    exact (hBp i).sub (hBpStar i)
  have hint_quad : Integrable (fun ω ↦ vecNormSq (B ω *ᵥ (p ω - pStar ω))) P := by
    simp only [vecNormSq_apply]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      by simpa only [Pi.mul_def] using (hBΔ i).integrable_mul (hBΔ i)
  have hint_cross :
      Integrable (fun ω ↦
        (observedDemand (d ω) (B ω) (pStar ω) (εy ω) - t) ⬝ᵥ (B ω *ᵥ (p ω - pStar ω))) P := by
    have hres : ∀ i, MemLp (fun ω ↦ (observedDemand (d ω) (B ω) (pStar ω) (εy ω) - t) i) 2 P :=
      fun i ↦ by
        simpa only [Pi.sub_def, Pi.add_def, Pi.sub_apply, observedDemand_apply] using
          (((hd i).add (hBpStar i)).add (hε i)).sub (memLp_const (t i))
    exact integrable_finsetSum Finset.univ fun i _ ↦
      by simpa only [Pi.mul_def] using (hres i).integrable_mul (hBΔ i)
  have hcross_zero := integral_cross_term_eq_zero hm hp_meas hd hB hε hBp hBpStar hBε hG
  have hdecomp :
      (fun ω ↦ targetStageLoss (observedDemand (d ω) (B ω) (p ω) (εy ω)) t) =
        fun ω ↦
          (targetStageLoss (observedDemand (d ω) (B ω) (pStar ω) (εy ω)) t +
            vecNormSq (B ω *ᵥ (p ω - pStar ω))) +
            2 * ((observedDemand (d ω) (B ω) (pStar ω) (εy ω) - t) ⬝ᵥ
              (B ω *ᵥ (p ω - pStar ω))) :=
    funext fun ω ↦ targetStageLoss_observedDemand_decomp _ _ _ _ _ (pStar ω)
  have hint_sq :
      Integrable (fun ω ↦
        targetStageLoss (observedDemand (d ω) (B ω) (pStar ω) (εy ω)) t +
          vecNormSq (B ω *ᵥ (p ω - pStar ω))) P :=
    by simpa only [Pi.add_def] using hint_star.add hint_quad
  symm
  rw [hdecomp, integral_add hint_sq (hint_cross.const_mul 2),
    integral_add hint_star hint_quad, integral_const_mul, hcross_zero, mul_zero, add_zero]

/-- **Single-stage conditional-expectation optimality (Theorem 1)**:
`condExpOptimalTargetLossPrice` minimizes the expected single-block target deviation loss over
all $m$-strongly measurable square-integrable pricing actions $p$. -/
theorem condExp_targetStageLoss_optimal_le {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {d : Ω → ι → ℝ} {B : Ω → Matrix ι ι ℝ} {εy : Ω → ι → ℝ} {t : ι → ℝ} {p : Ω → ι → ℝ}
    (hp_meas : StronglyMeasurable[m] p)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hB : ∀ i j, MemLp (fun ω ↦ B ω i j) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ εy ω i) 2 P)
    (hBp : ∀ i, MemLp (fun ω ↦ (B ω *ᵥ p ω) i) 2 P)
    (hBpStar : ∀ i, MemLp
      (fun ω ↦ (B ω *ᵥ condExpOptimalTargetLossPrice P m B d t ω) i) 2 P)
    (hBε : ∀ i, P[fun ω ↦ ((B ω)ᵀ *ᵥ εy ω) i | m] =ᵐ[P] 0)
    (hG : ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P m B ω)) :
    ∫ ω, targetStageLoss
        (observedDemand (d ω) (B ω) (condExpOptimalTargetLossPrice P m B d t ω) (εy ω)) t ∂P ≤
      ∫ ω, targetStageLoss (observedDemand (d ω) (B ω) (p ω) (εy ω)) t ∂P := by
  rw [← condExp_targetStageLoss_completion_of_squares hm hp_meas hd hB hε hBp hBpStar hBε hG]
  have hnn : 0 ≤ ∫ ω, vecNormSq
      (B ω *ᵥ (p ω - condExpOptimalTargetLossPrice P m B d t ω)) ∂P :=
    integral_nonneg fun ω ↦ vecNormSq_nonneg _
  linarith

/-- **Theorem 1 (, Finite-Horizon Optimality over $I$-Adapted Policies)**:
for every horizon $K$ and every $I$-adapted square-integrable policy $p$,
`optimalTargetLossPolicy` minimizes `expectedFiniteHorizonTargetAvgCost`
(`optimal-policy.tex` Eq. (5) and Theorem 1; `appendix-a-proofs.tex` lines 5–13). -/
theorem theorem_1_finiteHorizon_avg_le {Ω ι : Type*} [m0 : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] (I : Filtration ℕ m0)
    {d : ℕ → Ω → ι → ℝ} {B : ℕ → Ω → Matrix ι ι ℝ} {εy : ℕ → Ω → ι → ℝ}
    {t : ι → ℝ} {p₀ : Ω → ι → ℝ} {p : ℕ → Ω → ι → ℝ}
    (hp_adapt : IsPolicyAdapted I p)
    (hd : ∀ k i, MemLp (fun ω ↦ d (k + 1) ω i) 2 P)
    (hB : ∀ k i j, MemLp (fun ω ↦ B (k + 1) ω i j) 2 P)
    (hε : ∀ k i, MemLp (fun ω ↦ εy (k + 1) ω i) 2 P)
    (hBp : ∀ k i, MemLp (fun ω ↦ (B (k + 1) ω *ᵥ p (k + 1) ω) i) 2 P)
    (hBpStar : ∀ k i, MemLp
      (fun ω ↦ (B (k + 1) ω *ᵥ optimalTargetLossPolicy P I B d t p₀ (k + 1) ω) i) 2 P)
    (hBε : ∀ k i, P[fun ω ↦ ((B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) i | I k] =ᵐ[P] 0)
    (hG : ∀ k, ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P (I k) (B (k + 1)) ω))
    (K : ℕ) :
    expectedFiniteHorizonTargetAvgCost P d B εy t (optimalTargetLossPolicy P I B d t p₀) K ≤
      expectedFiniteHorizonTargetAvgCost P d B εy t p K := by
  have hint_star : ∀ k < K, Integrable (fun ω ↦
      targetStageLoss
        (obsDemandProcess d B εy (optimalTargetLossPolicy P I B d t p₀) (k + 1) ω) t) P :=
    fun k _ ↦ integrable_targetStageLoss_observedDemand (hd k) (hBpStar k) (hε k) t
  have hint_p : ∀ k < K, Integrable (fun ω ↦
      targetStageLoss (obsDemandProcess d B εy p (k + 1) ω) t) P :=
    fun k _ ↦ integrable_targetStageLoss_observedDemand (hd k) (hBp k) (hε k) t
  rw [expectedFiniteHorizonTargetAvgCost_eq_avg_sum P d B εy t _ K hint_star,
    expectedFiniteHorizonTargetAvgCost_eq_avg_sum P d B εy t p K hint_p]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.mpr (Nat.cast_nonneg K))
  simpa only [obsDemandProcess_apply, optimalTargetLossPolicy_succ] using
    condExp_targetStageLoss_optimal_le (I.le k) (hp_adapt k) (hd k) (hB k) (hε k)
      (hBp k) (hBpStar k) (hBε k) (hG k)

/-- **Theorem 1 (, Infinite-Horizon Problem (5) Optimality)**:
taking $K \to \infty$, `optimalTargetLossPolicy` achieves long-term average cost $J^* \le J$
against every $I$-adapted square-integrable policy $p$. -/
theorem theorem_1_tendsto_longTermAvgCost_le {Ω ι : Type*} [m0 : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] (I : Filtration ℕ m0)
    {d : ℕ → Ω → ι → ℝ} {B : ℕ → Ω → Matrix ι ι ℝ} {εy : ℕ → Ω → ι → ℝ}
    {t : ι → ℝ} {p₀ : Ω → ι → ℝ} {p : ℕ → Ω → ι → ℝ} {JStar J : ℝ}
    (hp_adapt : IsPolicyAdapted I p)
    (hd : ∀ k i, MemLp (fun ω ↦ d (k + 1) ω i) 2 P)
    (hB : ∀ k i j, MemLp (fun ω ↦ B (k + 1) ω i j) 2 P)
    (hε : ∀ k i, MemLp (fun ω ↦ εy (k + 1) ω i) 2 P)
    (hBp : ∀ k i, MemLp (fun ω ↦ (B (k + 1) ω *ᵥ p (k + 1) ω) i) 2 P)
    (hBpStar : ∀ k i, MemLp
      (fun ω ↦ (B (k + 1) ω *ᵥ optimalTargetLossPolicy P I B d t p₀ (k + 1) ω) i) 2 P)
    (hBε : ∀ k i, P[fun ω ↦ ((B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) i | I k] =ᵐ[P] 0)
    (hG : ∀ k, ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P (I k) (B (k + 1)) ω))
    (hLimStar : Tendsto
      (expectedFiniteHorizonTargetAvgCost P d B εy t (optimalTargetLossPolicy P I B d t p₀))
      atTop (𝓝 JStar))
    (hLim : Tendsto (expectedFiniteHorizonTargetAvgCost P d B εy t p) atTop (𝓝 J)) :
    JStar ≤ J :=
  le_of_tendsto_of_tendsto hLimStar hLim (Filter.Eventually.of_forall fun K ↦
    theorem_1_finiteHorizon_avg_le I hp_adapt hd hB hε hBp hBpStar hBε hG K)

/-- **Theorem 1 (, Section 2 State-Space Finite-Horizon Optimality)**:
explicitly coupled to `demandStep` (Eq. (1)) and `sensitivityStep` (Eq. (3)). -/
theorem theorem_1_stateSpace_finiteHorizon_avg_le {Ω ι : Type*} [m0 : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] (I : Filtration ℕ m0)
    {Ad : Matrix ι ι ℝ} {μd : ι → ℝ}
    {AB : Matrix (ι × ι) (ι × ι) ℝ} {μB : ι × ι → ℝ}
    {d εd : ℕ → Ω → ι → ℝ} {B : ℕ → Ω → Matrix ι ι ℝ} {εB : ℕ → Ω → ι × ι → ℝ}
    {εy : ℕ → Ω → ι → ℝ} {t : ι → ℝ} {p₀ : Ω → ι → ℝ} {p : ℕ → Ω → ι → ℝ}
    (hd_dyn : ∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω))
    (hB_dyn : ∀ k ω, B (k + 1) ω = sensitivityStep AB μB (B k ω) (εB k ω))
    (hp_adapt : IsPolicyAdapted I p)
    (hd₀ : ∀ i, MemLp (fun ω ↦ d 0 ω i) 2 P)
    (hεd : ∀ k i, MemLp (fun ω ↦ εd k ω i) 2 P)
    (hB₀ : ∀ i j, MemLp (fun ω ↦ B 0 ω i j) 2 P)
    (hεB : ∀ k q, MemLp (fun ω ↦ εB k ω q) 2 P)
    (hεy : ∀ k i, MemLp (fun ω ↦ εy (k + 1) ω i) 2 P)
    (hBp : ∀ k i, MemLp (fun ω ↦ (B (k + 1) ω *ᵥ p (k + 1) ω) i) 2 P)
    (hBpStar : ∀ k i, MemLp
      (fun ω ↦ (B (k + 1) ω *ᵥ optimalTargetLossPolicy P I B d t p₀ (k + 1) ω) i) 2 P)
    (hBε : ∀ k i, P[fun ω ↦ ((B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) i | I k] =ᵐ[P] 0)
    (hG : ∀ k, ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P (I k) (B (k + 1)) ω)) (K : ℕ) :
    expectedFiniteHorizonTargetAvgCost P d B εy t (optimalTargetLossPolicy P I B d t p₀) K ≤
      expectedFiniteHorizonTargetAvgCost P d B εy t p K :=
  theorem_1_finiteHorizon_avg_le I hp_adapt
    (fun k ↦ memLp_of_demandStep hd_dyn hd₀ hεd (k + 1))
    (fun k ↦ memLp_of_sensitivityStep hB_dyn hB₀ hεB (k + 1))
    hεy hBp hBpStar hBε hG K

/-- **Theorem 1 (, Section 2 State-Space Infinite-Horizon Optimality)**:
full $\lim_{K \to \infty}$ Problem (5) optimality explicitly coupled to Section 2 Eqs. (1)–(3). -/
theorem theorem_1_stateSpace_tendsto_longTermAvgCost_le {Ω ι : Type*} [m0 : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] (I : Filtration ℕ m0)
    {Ad : Matrix ι ι ℝ} {μd : ι → ℝ}
    {AB : Matrix (ι × ι) (ι × ι) ℝ} {μB : ι × ι → ℝ}
    {d εd : ℕ → Ω → ι → ℝ} {B : ℕ → Ω → Matrix ι ι ℝ} {εB : ℕ → Ω → ι × ι → ℝ}
    {εy : ℕ → Ω → ι → ℝ} {t : ι → ℝ} {p₀ : Ω → ι → ℝ} {p : ℕ → Ω → ι → ℝ} {JStar J : ℝ}
    (hd_dyn : ∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω))
    (hB_dyn : ∀ k ω, B (k + 1) ω = sensitivityStep AB μB (B k ω) (εB k ω))
    (hp_adapt : IsPolicyAdapted I p)
    (hd₀ : ∀ i, MemLp (fun ω ↦ d 0 ω i) 2 P)
    (hεd : ∀ k i, MemLp (fun ω ↦ εd k ω i) 2 P)
    (hB₀ : ∀ i j, MemLp (fun ω ↦ B 0 ω i j) 2 P)
    (hεB : ∀ k q, MemLp (fun ω ↦ εB k ω q) 2 P)
    (hεy : ∀ k i, MemLp (fun ω ↦ εy (k + 1) ω i) 2 P)
    (hBp : ∀ k i, MemLp (fun ω ↦ (B (k + 1) ω *ᵥ p (k + 1) ω) i) 2 P)
    (hBpStar : ∀ k i, MemLp
      (fun ω ↦ (B (k + 1) ω *ᵥ optimalTargetLossPolicy P I B d t p₀ (k + 1) ω) i) 2 P)
    (hBε : ∀ k i, P[fun ω ↦ ((B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) i | I k] =ᵐ[P] 0)
    (hG : ∀ k, ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P (I k) (B (k + 1)) ω))
    (hLimStar : Tendsto
      (expectedFiniteHorizonTargetAvgCost P d B εy t (optimalTargetLossPolicy P I B d t p₀))
      atTop (𝓝 JStar))
    (hLim : Tendsto (expectedFiniteHorizonTargetAvgCost P d B εy t p) atTop (𝓝 J)) :
    JStar ≤ J :=
  theorem_1_tendsto_longTermAvgCost_le I hp_adapt
    (fun k ↦ memLp_of_demandStep hd_dyn hd₀ hεd (k + 1))
    (fun k ↦ memLp_of_sensitivityStep hB_dyn hB₀ hεB (k + 1))
    hεy hBp hBpStar hBε hG hLimStar hLim

end CondExpTheorem1

/-! ### Section 3: Conditional-Expectation Theorem 3 -/

section CondExpTheorem3

/-- Conditional-expectation separable optimal eigenprice
$\tilde{p}_i^*(\omega) = \frac{\mathbf{E}[\delta_i(\tilde{t}_i - \tilde{d}_i) \mid m](\omega)}
  {\mathbf{E}[\delta_i^2 \mid m](\omega)}$ (`resource-design.tex` Theorem 3, line 70). -/
noncomputable def condExpOptimalEigenPrice {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure[m0] Ω) (m : MeasurableSpace Ω)
    (δ dTilde : Ω → ι → ℝ) (tTilde : ι → ℝ) (ω : Ω) : ι → ℝ :=
  fun i ↦ (P[fun ω' ↦ δ ω' i * (tTilde i - dTilde ω' i) | m]) ω /
    (P[fun ω' ↦ (δ ω' i) ^ 2 | m]) ω

/-- Coordinate `i` of `condExpOptimalEigenPrice P m δ dTilde tTilde ω`. -/
@[simp, grind =] lemma condExpOptimalEigenPrice_apply {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure[m0] Ω) (m : MeasurableSpace Ω)
    (δ dTilde : Ω → ι → ℝ) (tTilde : ι → ℝ) (ω : Ω) (i : ι) :
    condExpOptimalEigenPrice P m δ dTilde tTilde ω i =
      (P[fun ω' ↦ δ ω' i * (tTilde i - dTilde ω' i) | m]) ω /
        (P[fun ω' ↦ (δ ω' i) ^ 2 | m]) ω := by rfl

/-- Dynamic fee policy induced by Theorem 3 (`resource-design.tex` Theorem 3, lines 68–71). -/
noncomputable def optimalEigenPolicy {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι]
    (P : Measure[m0] Ω) (I : Filtration ℕ m0) (U V : Matrix ι ι ℝ)
    (δ d : ℕ → Ω → ι → ℝ) (t : ι → ℝ) (p₀ : Ω → ι → ℝ) : ℕ → Ω → ι → ℝ
  | 0 => p₀
  | k + 1 => fun ω ↦
      V *ᵥ condExpOptimalEigenPrice P (I k) (δ (k + 1))
        (fun ω' ↦ eigenDemand U (d (k + 1) ω')) (eigenTarget U t) ω

/-- Initial price of `optimalEigenPolicy`. -/
@[simp, grind =] lemma optimalEigenPolicy_zero {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι]
    (P : Measure[m0] Ω) (I : Filtration ℕ m0) (U V : Matrix ι ι ℝ)
    (δ d : ℕ → Ω → ι → ℝ) (t : ι → ℝ) (p₀ : Ω → ι → ℝ) :
    optimalEigenPolicy P I U V δ d t p₀ 0 = p₀ := by rfl

/-- Step `k + 1` of `optimalEigenPolicy`. -/
@[simp, grind =] lemma optimalEigenPolicy_succ {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι]
    (P : Measure[m0] Ω) (I : Filtration ℕ m0) (U V : Matrix ι ι ℝ)
    (δ d : ℕ → Ω → ι → ℝ) (t : ι → ℝ) (p₀ : Ω → ι → ℝ) (k : ℕ) :
    optimalEigenPolicy P I U V δ d t p₀ (k + 1) = fun ω ↦
      V *ᵥ condExpOptimalEigenPrice P (I k) (δ (k + 1))
        (fun ω' ↦ eigenDemand U (d (k + 1) ω')) (eigenTarget U t) ω := by rfl

/-- The Theorem 3 separable eigenresource policy `optimalEigenPolicy` is $I$-adapted. -/
theorem isPolicyAdapted_optimalEigenPolicy {Ω ι : Type*} {m0 : MeasurableSpace Ω} [Fintype ι]
    (P : Measure[m0] Ω) (I : Filtration ℕ m0) (U V : Matrix ι ι ℝ)
    (δ d : ℕ → Ω → ι → ℝ) (t : ι → ℝ) (p₀ : Ω → ι → ℝ) :
    IsPolicyAdapted I (optimalEigenPolicy P I U V δ d t p₀) := fun k ↦
  @stronglyMeasurable_mulVec_const Ω ι (I k) _ V _ fun _ ↦
    (stronglyMeasurable_condExp.measurable.div
      stronglyMeasurable_condExp.measurable).stronglyMeasurable

/-- Almost-everywhere Gram matrix diagonalization under Assumption 3
(`appendix-a-proofs.tex` lines 93–94). -/
theorem condExpGramMatrix_eigenSensitivityMatrix_ae {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (V : Matrix ι ι ℝ)
    {δ : Ω → ι → ℝ} (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P) :
    condExpGramMatrix P m (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) =ᵐ[P]
      fun ω ↦ V * Matrix.diagonal (fun i ↦ (P[fun ω' ↦ (δ ω' i) ^ 2 | m]) ω) * Vᵀ := by
  have hint_sq : ∀ k : ι, Integrable (fun ω ↦ (δ ω k) ^ 2) P :=
    fun k ↦ by simpa only [Pi.mul_def, sq] using (hδ k).integrable_mul (hδ k)
  have hentry : ∀ p : ι × ι,
      (fun ω ↦ condExpGramMatrix P m (fun ω' ↦ eigenSensitivityMatrix U V (δ ω')) ω p.1 p.2)
        =ᵐ[P]
      fun ω ↦ (V * Matrix.diagonal (fun k ↦ (P[fun ω' ↦ (δ ω' k) ^ 2 | m]) ω) * Vᵀ) p.1 p.2 := by
    rintro ⟨i, j⟩
    have hpt : (fun ω ↦ ((eigenSensitivityMatrix U V (δ ω))ᵀ *
        eigenSensitivityMatrix U V (δ ω)) i j) =
        ∑ k : ι, (V i k * V j k) • (fun ω ↦ (δ ω k) ^ 2) := by
      ext ω
      rw [transpose_mul_eigenSensitivityMatrix hU V (δ ω), Matrix.mul_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsum :
        P[fun ω ↦ ((eigenSensitivityMatrix U V (δ ω))ᵀ *
            eigenSensitivityMatrix U V (δ ω)) i j | m] =ᵐ[P]
          ∑ k : ι, P[(V i k * V j k) • (fun ω ↦ (δ ω k) ^ 2) | m] := by
      rw [hpt]; exact condExp_finsetSum (fun k _ ↦ (hint_sq k).smul (V i k * V j k)) m
    have hall : ∀ᵐ ω ∂P, ∀ k : ι,
        P[(V i k * V j k) • (fun ω' ↦ (δ ω' k) ^ 2) | m] ω =
          (V i k * V j k) * P[fun ω' ↦ (δ ω' k) ^ 2 | m] ω :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [condExp_smul (V i k * V j k) (fun ω ↦ (δ ω k) ^ 2) m] with ω hω
        simpa only [Pi.smul_apply, smul_eq_mul] using hω
    filter_upwards [hsum, hall] with ω hω1 hω2
    rw [condExpGramMatrix_apply, hω1, Finset.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [hω2 k, Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  filter_upwards [ae_all_iff.mpr hentry] with ω hω
  ext i j; exact hω (i, j)

/-- Almost-everywhere cross-term factorization under Assumption 3
(`appendix-a-proofs.tex` lines 93–94). -/
theorem condExpTargetCross_eigenSensitivityMatrix_ae {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] (U V : Matrix ι ι ℝ) {δ d : Ω → ι → ℝ}
    (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P) (t : ι → ℝ) :
    condExpTargetCross P m (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) d t =ᵐ[P]
      fun ω ↦ V *ᵥ fun k ↦
        (P[fun ω' ↦ δ ω' k * (eigenTarget U t k - eigenDemand U (d ω') k) | m]) ω := by
  have hint : ∀ k : ι,
      Integrable (fun ω ↦ δ ω k * (eigenTarget U t k - eigenDemand U (d ω) k)) P := fun k ↦ by
    simpa only [Pi.mul_def, Pi.sub_apply, eigenDemand_apply] using
      (hδ k).integrable_mul ((memLp_const (eigenTarget U t k)).sub (memLp_mulVec Uᵀ hd k))
  have hcoord : ∀ j : ι,
      (fun ω ↦ condExpTargetCross P m (fun ω' ↦ eigenSensitivityMatrix U V (δ ω')) d t ω j)
        =ᵐ[P]
      fun ω ↦ (V *ᵥ fun k ↦
        (P[fun ω' ↦ δ ω' k * (eigenTarget U t k - eigenDemand U (d ω') k) | m]) ω) j := by
    intro j
    have hpt : (fun ω ↦ ((eigenSensitivityMatrix U V (δ ω))ᵀ *ᵥ (t - d ω)) j) =
        ∑ k : ι, (V j k) •
          (fun ω ↦ δ ω k * (eigenTarget U t k - eigenDemand U (d ω) k)) := by
      ext ω
      have hmul : (eigenSensitivityMatrix U V (δ ω))ᵀ *ᵥ (t - d ω) =
          V *ᵥ (Matrix.diagonal (δ ω) *ᵥ (Uᵀ *ᵥ (t - d ω))) := by
        simp only [eigenSensitivityMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mulVec_mulVec]
      rw [congr_fun hmul j, Matrix.mulVec, dotProduct, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_diagonal, Matrix.mulVec_sub, Pi.sub_apply, ← eigenTarget_def,
        ← eigenDemand_def, Pi.smul_apply, smul_eq_mul]
    have hsum :
        P[fun ω ↦ ((eigenSensitivityMatrix U V (δ ω))ᵀ *ᵥ (t - d ω)) j | m] =ᵐ[P]
          ∑ k : ι, P[(V j k) •
            (fun ω ↦ δ ω k * (eigenTarget U t k - eigenDemand U (d ω) k)) | m] := by
      rw [hpt]; exact condExp_finsetSum (fun k _ ↦ (hint k).smul (V j k)) m
    have hall : ∀ᵐ ω ∂P, ∀ k : ι,
        P[(V j k) • (fun ω' ↦ δ ω' k * (eigenTarget U t k - eigenDemand U (d ω') k)) | m] ω =
          V j k * P[fun ω' ↦ δ ω' k * (eigenTarget U t k - eigenDemand U (d ω') k) | m] ω :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [condExp_smul (V j k)
          (fun ω' ↦ δ ω' k * (eigenTarget U t k - eigenDemand U (d ω') k)) m] with ω hω
        simpa only [Pi.smul_apply, smul_eq_mul] using hω
    filter_upwards [hsum, hall] with ω hω1 hω2
    rw [condExpTargetCross_apply, hω1, Finset.sum_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ hω2 k
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  ext j; exact hω j

/-- Almost-everywhere invertibility of `condExpGramMatrix` under Assumption 3. -/
theorem isUnit_condExpGramMatrix_eigenSensitivityMatrix_ae {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {U V : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    {δ : Ω → ι → ℝ} (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P)
    (hδ_ne : ∀ i, ∀ᵐ ω ∂P, (P[fun ω' ↦ (δ ω' i) ^ 2 | m]) ω ≠ 0) :
    ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P m (fun ω' ↦ eigenSensitivityMatrix U V (δ ω')) ω) := by
  filter_upwards [condExpGramMatrix_eigenSensitivityMatrix_ae hU V hδ,
    ae_all_iff.mpr hδ_ne] with ω hG hne
  rw [hG]
  exact isUnit_iff_exists.mpr ⟨_, orth_diag_mul_inv hVtV hVVt hne⟩

/-- Explicit a.e. inverse formula
$(\mathbf{E}[B^\intercal B \mid m])^{-1} =
  V\,\mathrm{diag}((\mathbf{E}[\delta_i^2 \mid m])^{-1})\,V^\intercal$
under Assumption 3 (`appendix-a-proofs.tex` lines 93–94). -/
theorem inv_condExpGramMatrix_eigenSensitivityMatrix_ae {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {U V : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    {δ : Ω → ι → ℝ} (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P)
    (hδ_ne : ∀ i, ∀ᵐ ω ∂P, (P[fun ω' ↦ (δ ω' i) ^ 2 | m]) ω ≠ 0) :
    (fun ω ↦ (condExpGramMatrix P m (fun ω' ↦ eigenSensitivityMatrix U V (δ ω')) ω)⁻¹) =ᵐ[P]
      fun ω ↦ V * Matrix.diagonal (fun i ↦ ((P[fun ω' ↦ (δ ω' i) ^ 2 | m]) ω)⁻¹) * Vᵀ := by
  filter_upwards [condExpGramMatrix_eigenSensitivityMatrix_ae hU V hδ,
    ae_all_iff.mpr hδ_ne] with ω hG hne
  rw [hG]
  exact Matrix.inv_eq_right_inv (orth_diag_mul_inv hVtV hVVt hne).1

/-- Almost-everywhere equivalence $p^* = V \tilde{p}^*$ between Theorem 1 and Theorem 3
(`resource-design.tex` Theorem 3, line 68; `appendix-a-proofs.tex` lines 90–95). -/
theorem condExpOptimalTargetLossPrice_eigenSensitivityMatrix_ae {Ω ι : Type*}
    {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    {U V : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    {δ d : Ω → ι → ℝ} (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hδ_ne : ∀ i, ∀ᵐ ω ∂P, (P[fun ω' ↦ (δ ω' i) ^ 2 | m]) ω ≠ 0) (t : ι → ℝ) :
    condExpOptimalTargetLossPrice P m (fun ω ↦ eigenSensitivityMatrix U V (δ ω)) d t =ᵐ[P]
      fun ω ↦ V *ᵥ condExpOptimalEigenPrice P m δ
        (fun ω' ↦ eigenDemand U (d ω')) (eigenTarget U t) ω := by
  filter_upwards [inv_condExpGramMatrix_eigenSensitivityMatrix_ae hU hVtV hVVt hδ hδ_ne,
    condExpTargetCross_eigenSensitivityMatrix_ae U V hδ hd t] with ω hinv hcross
  rw [condExpOptimalTargetLossPrice_apply, hinv, hcross, Matrix.mulVec_mulVec]
  have hV :
      (V * Matrix.diagonal (fun i ↦ ((P[fun ω' ↦ (δ ω' i) ^ 2 | m]) ω)⁻¹) * Vᵀ) * V =
        V * Matrix.diagonal (fun i ↦ ((P[fun ω' ↦ (δ ω' i) ^ 2 | m]) ω)⁻¹) := by
    rw [Matrix.mul_assoc, hVtV, Matrix.mul_one]
  rw [hV, ← Matrix.mulVec_mulVec]
  congr 1; ext i
  rw [Matrix.mulVec_diagonal, condExpOptimalEigenPrice_apply, div_eq_inv_mul]

/-- Almost-everywhere eigenprice characterization $\tilde{p}^* = V^\intercal p^*$
(`resource-design.tex` Theorem 3, line 70; `appendix-a-proofs.tex` lines 96–98). -/
theorem eigenPrice_condExpOptimalTargetLossPrice_eigenSensitivityMatrix_ae {Ω ι : Type*}
    {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    {U V : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    {δ d : Ω → ι → ℝ} (hδ : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P)
    (hd : ∀ i, MemLp (fun ω ↦ d ω i) 2 P)
    (hδ_ne : ∀ i, ∀ᵐ ω ∂P, (P[fun ω' ↦ (δ ω' i) ^ 2 | m]) ω ≠ 0) (t : ι → ℝ) :
    (fun ω ↦ eigenPrice V
      (condExpOptimalTargetLossPrice P m (fun ω' ↦ eigenSensitivityMatrix U V (δ ω')) d t ω))
      =ᵐ[P]
    condExpOptimalEigenPrice P m δ (fun ω' ↦ eigenDemand U (d ω')) (eigenTarget U t) := by
  filter_upwards [condExpOptimalTargetLossPrice_eigenSensitivityMatrix_ae
      hU hVtV hVVt hδ hd hδ_ne t] with ω hω
  rw [hω, eigenPrice_def, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]

/-- **Theorem 3 (, Finite-Horizon Optimality Coupled to Assumption 3)**:
under Assumption 1 ($\lambda = 0$) and Assumption 3
($B_k = U\,\mathrm{diag}(\delta_k)\,V^\intercal$, `eigenSensitivityStep`, and `demandStep`),
`optimalEigenPolicy` minimizes `expectedFiniteHorizonTargetAvgCost` over all $I$-adapted
square-integrable policies $p$. -/
theorem theorem_3_eigen_finiteHorizon_avg_le {Ω ι : Type*} [m0 : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] (I : Filtration ℕ m0)
    {U V Ad Aδ : Matrix ι ι ℝ} {μd μδ : ι → ℝ}
    {d εd δ εδ εy : ℕ → Ω → ι → ℝ} {B : ℕ → Ω → Matrix ι ι ℝ}
    {t : ι → ℝ} {p₀ : Ω → ι → ℝ} {p : ℕ → Ω → ι → ℝ}
    (hU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    (hB_eigen : ∀ k ω, B k ω = eigenSensitivityMatrix U V (δ k ω))
    (hδ_dyn : ∀ k ω, δ (k + 1) ω = eigenSensitivityStep Aδ μδ (δ k ω) (εδ k ω))
    (hd_dyn : ∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω))
    (hp_adapt : IsPolicyAdapted I p)
    (hd₀ : ∀ i, MemLp (fun ω ↦ d 0 ω i) 2 P)
    (hεd : ∀ k i, MemLp (fun ω ↦ εd k ω i) 2 P)
    (hδ₀ : ∀ i, MemLp (fun ω ↦ δ 0 ω i) 2 P)
    (hεδ : ∀ k i, MemLp (fun ω ↦ εδ k ω i) 2 P)
    (hεy : ∀ k i, MemLp (fun ω ↦ εy (k + 1) ω i) 2 P)
    (hBp : ∀ k i, MemLp (fun ω ↦ (B (k + 1) ω *ᵥ p (k + 1) ω) i) 2 P)
    (hBpEigen : ∀ k i, MemLp
      (fun ω ↦ (B (k + 1) ω *ᵥ optimalEigenPolicy P I U V δ d t p₀ (k + 1) ω) i) 2 P)
    (hBε : ∀ k i, P[fun ω ↦ ((B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) i | I k] =ᵐ[P] 0)
    (hδ_ne : ∀ k i, ∀ᵐ ω ∂P, (P[fun ω' ↦ (δ (k + 1) ω' i) ^ 2 | I k]) ω ≠ 0) (K : ℕ) :
    expectedFiniteHorizonTargetAvgCost P d B εy t (optimalEigenPolicy P I U V δ d t p₀) K ≤
      expectedFiniteHorizonTargetAvgCost P d B εy t p K := by
  have hd_lp := fun k ↦ memLp_of_demandStep hd_dyn hd₀ hεd (k + 1)
  have hδ_lp := fun k ↦ memLp_of_eigenSensitivityStep hδ_dyn hδ₀ hεδ (k + 1)
  have hB_eq : ∀ k, B (k + 1) = fun ω ↦ eigenSensitivityMatrix U V (δ (k + 1) ω) :=
    fun k ↦ funext fun ω ↦ hB_eigen (k + 1) ω
  have hB_lp : ∀ k i j, MemLp (fun ω ↦ B (k + 1) ω i j) 2 P :=
    fun k i j ↦ by rw [hB_eq k]; exact memLp_eigenSensitivityMatrix U V (hδ_lp k) i j
  have hG : ∀ k, ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P (I k) (B (k + 1)) ω) := fun k ↦ by
    rw [hB_eq k]
    exact isUnit_condExpGramMatrix_eigenSensitivityMatrix_ae hU hVtV hVVt (hδ_lp k) (hδ_ne k)
  have hp_ae : ∀ k,
      optimalTargetLossPolicy P I B d t p₀ (k + 1) =ᵐ[P]
        optimalEigenPolicy P I U V δ d t p₀ (k + 1) := fun k ↦ by
    simp only [optimalTargetLossPolicy_succ, optimalEigenPolicy_succ, hB_eq k]
    exact condExpOptimalTargetLossPrice_eigenSensitivityMatrix_ae
      hU hVtV hVVt (hδ_lp k) (hd_lp k) (hδ_ne k) t
  have hBpStar : ∀ k i, MemLp
      (fun ω ↦ (B (k + 1) ω *ᵥ optimalTargetLossPolicy P I B d t p₀ (k + 1) ω) i) 2 P :=
    fun k i ↦ (hBpEigen k i).ae_eq (by filter_upwards [hp_ae k] with ω hω; rw [hω])
  rw [← expectedFiniteHorizonTargetAvgCost_congr_ae hp_ae K]
  exact theorem_1_finiteHorizon_avg_le I hp_adapt hd_lp hB_lp hεy hBp hBpStar hBε hG K

/-- **Theorem 3 (, Full Infinite-Horizon Problem (5) Optimality under
Assumption 3)**: taking $K \to \infty$, `optimalEigenPolicy` achieves long-term average cost
$J^* \le J$ over all $I$-adapted square-integrable policies $p$. -/
theorem theorem_3_eigen_tendsto_longTermAvgCost_le {Ω ι : Type*} [m0 : MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] (I : Filtration ℕ m0)
    {U V Ad Aδ : Matrix ι ι ℝ} {μd μδ : ι → ℝ}
    {d εd δ εδ εy : ℕ → Ω → ι → ℝ} {B : ℕ → Ω → Matrix ι ι ℝ}
    {t : ι → ℝ} {p₀ : Ω → ι → ℝ} {p : ℕ → Ω → ι → ℝ} {JStar J : ℝ}
    (hU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    (hB_eigen : ∀ k ω, B k ω = eigenSensitivityMatrix U V (δ k ω))
    (hδ_dyn : ∀ k ω, δ (k + 1) ω = eigenSensitivityStep Aδ μδ (δ k ω) (εδ k ω))
    (hd_dyn : ∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω))
    (hp_adapt : IsPolicyAdapted I p)
    (hd₀ : ∀ i, MemLp (fun ω ↦ d 0 ω i) 2 P)
    (hεd : ∀ k i, MemLp (fun ω ↦ εd k ω i) 2 P)
    (hδ₀ : ∀ i, MemLp (fun ω ↦ δ 0 ω i) 2 P)
    (hεδ : ∀ k i, MemLp (fun ω ↦ εδ k ω i) 2 P)
    (hεy : ∀ k i, MemLp (fun ω ↦ εy (k + 1) ω i) 2 P)
    (hBp : ∀ k i, MemLp (fun ω ↦ (B (k + 1) ω *ᵥ p (k + 1) ω) i) 2 P)
    (hBpEigen : ∀ k i, MemLp
      (fun ω ↦ (B (k + 1) ω *ᵥ optimalEigenPolicy P I U V δ d t p₀ (k + 1) ω) i) 2 P)
    (hBε : ∀ k i, P[fun ω ↦ ((B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) i | I k] =ᵐ[P] 0)
    (hδ_ne : ∀ k i, ∀ᵐ ω ∂P, (P[fun ω' ↦ (δ (k + 1) ω' i) ^ 2 | I k]) ω ≠ 0)
    (hLimStar : Tendsto
      (expectedFiniteHorizonTargetAvgCost P d B εy t (optimalEigenPolicy P I U V δ d t p₀))
      atTop (𝓝 JStar))
    (hLim : Tendsto (expectedFiniteHorizonTargetAvgCost P d B εy t p) atTop (𝓝 J)) :
    JStar ≤ J :=
  le_of_tendsto_of_tendsto hLimStar hLim (Filter.Eventually.of_forall fun K ↦
    theorem_3_eigen_finiteHorizon_avg_le I hU hVtV hVVt hB_eigen hδ_dyn hd_dyn
      hp_adapt hd₀ hεd hδ₀ hεδ hεy hBp hBpEigen hBε hδ_ne K)

end CondExpTheorem3

/-! ### Section 4: Non-Trivial Filtration Non-Vacuity Witness -/

section NonVacuityWitness

private noncomputable def uniformBoolProd : Measure (Bool × Bool) :=
  (1 / 4 : ENNReal) •
    (Measure.dirac (true, true) + Measure.dirac (true, false) +
      Measure.dirac (false, true) + Measure.dirac (false, false))

private theorem isProbabilityMeasure_uniformBoolProd : IsProbabilityMeasure uniformBoolProd := by
  refine ⟨?_⟩
  simp only [uniformBoolProd, smul_apply, add_apply, Measure.dirac_apply,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private theorem ae_iff_forall_uniformBoolProd {q : Bool × Bool → Prop} :
    (∀ᵐ ω ∂uniformBoolProd, q ω) ↔ ∀ ω, q ω := by
  refine ⟨fun h ω ↦ ?_, Filter.Eventually.of_forall⟩
  by_contra hq
  have hzero : uniformBoolProd {ω} = 0 :=
    measure_mono_null (fun x hx ↦ by simpa [Set.mem_singleton_iff.mp hx] using hq) (ae_iff.mp h)
  rcases ω with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;>
    simp [uniformBoolProd, smul_apply, add_apply] at hzero

private theorem setIntegral_uniformBoolProd (s : Set (Bool × Bool)) (f : Bool × Bool → ℝ) :
    ∫ ω in s, f ω ∂uniformBoolProd =
      (1 / 4 : ℝ) * (s.indicator f (true, true) + s.indicator f (true, false) +
        s.indicator f (false, true) + s.indicator f (false, false)) := by
  rw [← integral_indicator (MeasurableSet.of_discrete (s := s))]
  simp only [uniformBoolProd, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]

private theorem condExp_comap_fst_uniformBoolProd (f : Bool × Bool → ℝ) :
    ∀ ω : Bool × Bool,
      (uniformBoolProd[f | MeasurableSpace.comap Prod.fst inferInstance]) ω =
        (1 / 2 : ℝ) * (f (ω.1, true) + f (ω.1, false)) := by
  have : IsProbabilityMeasure uniformBoolProd := isProbabilityMeasure_uniformBoolProd
  let m₁ : MeasurableSpace (Bool × Bool) := MeasurableSpace.comap Prod.fst inferInstance
  let g : Bool × Bool → ℝ := fun ω ↦ (1 / 2 : ℝ) * (f (ω.1, true) + f (ω.1, false))
  have h1 : Measurable (fun b : Bool ↦ (1 / 2 : ℝ) * (f (b, true) + f (b, false))) :=
    measurable_of_finite _
  have h2 : @Measurable (Bool × Bool) Bool m₁ inferInstance Prod.fst :=
    Measurable.of_comap_le le_rfl
  have hg_meas : StronglyMeasurable[m₁] g := (h1.comp h2).stronglyMeasurable
  have hae : g =ᵐ[uniformBoolProd] uniformBoolProd[f | m₁] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
      hg_meas.aestronglyMeasurable
    rcases hs with ⟨u, _, rfl⟩
    rw [setIntegral_uniformBoolProd, setIntegral_uniformBoolProd]
    by_cases ht : true ∈ u <;> by_cases hf : false ∈ u <;>
      simp [g, Set.indicator, ht, hf] <;> ring
  exact fun ω ↦ (ae_iff_forall_uniformBoolProd.mp hae ω).symm

private theorem comap_fst_lt_top_boolProd :
    (MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance) <
      (inferInstance : MeasurableSpace (Bool × Bool)) := by
  refine lt_of_le_of_ne measurable_fst.comap_le fun heq ↦ ?_
  have hmeas : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance]
      ({(true, true)} : Set (Bool × Bool)) := by
    rw [heq]; exact MeasurableSet.of_discrete
  rcases hmeas with ⟨u, _, hu⟩
  have htf : (true, false) ∈ ({(true, true)} : Set (Bool × Bool)) := by
    rw [← hu]
    change true ∈ u
    have hmem : (true, true) ∈ Prod.fst ⁻¹' u := by rw [hu]; rfl
    exact hmem
  simp at htf

/-- Concrete non-vacuity witness on `Bool × Bool` with uniform probability measure and strictly
increasing filtration `I 0 < I 1`, showing joint satisfiability of ALL hypotheses of Theorems 1
and 3 with non-identity orthogonal $U, V \ne I$, non-constant dynamics via `demandStep` and
`eigenSensitivityStep`, non-constant $I_0$-adapted step-1 policy, global infinite-horizon
optimality, and strict cost improvement $J^* < J_{\mathrm{subopt}}$. -/
theorem exists_stochastic_targetLoss_eigen_filtration_witness :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (I : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)))
      (U V Ad Aδ : Matrix (Fin 2) (Fin 2) ℝ) (μd μδ t : Fin 2 → ℝ)
      (d εd δ εδ εy : ℕ → Bool × Bool → Fin 2 → ℝ)
      (B : ℕ → Bool × Bool → Matrix (Fin 2) (Fin 2) ℝ)
      (p₀ : Bool × Bool → Fin 2 → ℝ)
      (pSubopt : ℕ → Bool × Bool → Fin 2 → ℝ) (JStar JSubopt : ℝ),
      I 0 < I 1 ∧ U ≠ 1 ∧ V ≠ 1 ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (∀ k ω, B k ω = eigenSensitivityMatrix U V (δ k ω)) ∧
      (∀ k ω, δ (k + 1) ω = eigenSensitivityStep Aδ μδ (δ k ω) (εδ k ω)) ∧
      (∀ k ω, d (k + 1) ω = demandStep Ad μd (d k ω) (εd k ω)) ∧
      (∃ ω₁ ω₂, δ 1 ω₁ ≠ δ 1 ω₂) ∧ (∃ ω₁ ω₂, d 1 ω₁ ≠ d 1 ω₂) ∧
      IsPolicyAdapted I (optimalEigenPolicy P I U V δ d t p₀) ∧
      (∃ ω₁ ω₂, optimalEigenPolicy P I U V δ d t p₀ 1 ω₁ ≠
        optimalEigenPolicy P I U V δ d t p₀ 1 ω₂) ∧
      IsPolicyAdapted I pSubopt ∧
      (∀ k, ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P (I k) (B (k + 1)) ω)) ∧
      (∀ k i, ∀ᵐ ω ∂P, (P[fun ω' ↦ (δ (k + 1) ω' i) ^ 2 | I k]) ω ≠ 0) ∧
      (∀ k i, P[fun ω ↦ ((B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) i | I k] =ᵐ[P] 0) ∧
      Tendsto
        (expectedFiniteHorizonTargetAvgCost P d B εy t (optimalEigenPolicy P I U V δ d t p₀))
        atTop (𝓝 JStar) ∧
      Tendsto (expectedFiniteHorizonTargetAvgCost P d B εy t pSubopt) atTop (𝓝 JSubopt) ∧
      JStar < JSubopt ∧
      (∀ (p : ℕ → Bool × Bool → Fin 2 → ℝ) (J : ℝ),
        IsPolicyAdapted I p →
        Tendsto (expectedFiniteHorizonTargetAvgCost P d B εy t p) atTop (𝓝 J) → JStar ≤ J) := by
  let P : Measure (Bool × Bool) := uniformBoolProd
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformBoolProd
  let I : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) :=
    { seq := fun k ↦ match k with
        | 0 => MeasurableSpace.comap Prod.fst inferInstance
        | _ + 1 => inferInstance
      mono' := fun a b hab ↦ by
        cases a with
        | zero =>
          cases b with
          | zero => exact le_rfl
          | succ _ => exact measurable_fst.comap_le
        | succ _ =>
          cases b with
          | zero => omega
          | succ _ => exact le_rfl
      le' := fun k ↦ by
        cases k with
        | zero => exact measurable_fst.comap_le
        | succ _ => exact le_rfl }
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hQ_ne : Q ≠ 1 := fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; simp [Q] at h00
  have hQT : Qᵀ = Q := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hQQ : Q * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hQtQ : Qᵀ * Q = 1 := by rw [hQT, hQQ]
  have hQQt : Q * Qᵀ = 1 := by rw [hQT, hQQ]
  let μd : Fin 2 → ℝ := fun _ ↦ 10
  let μδ : Fin 2 → ℝ := fun _ ↦ -2
  let t : Fin 2 → ℝ := fun _ ↦ 6
  let εd : ℕ → Bool × Bool → Fin 2 → ℝ :=
    fun _ ω i ↦ if ω.1 then (if i = 0 then 2 else 0) else 0
  let εδ : ℕ → Bool × Bool → Fin 2 → ℝ :=
    fun _ ω i ↦ if ω.1 then (if i = 0 then -1 else 0)
      else (if ω.2 then (if i = 0 then 1 else 0) else 0)
  let d : ℕ → Bool × Bool → Fin 2 → ℝ :=
    fun k ω ↦ meanRevertingTrajectory 0 μd μd (fun j ↦ εd j ω) k
  let δ : ℕ → Bool × Bool → Fin 2 → ℝ :=
    fun k ω ↦ meanRevertingTrajectory 0 μδ μδ (fun j ↦ εδ j ω) k
  let B : ℕ → Bool × Bool → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ω ↦ eigenSensitivityMatrix Q Q (δ k ω)
  let εy : ℕ → Bool × Bool → Fin 2 → ℝ := fun _ _ ↦ 0
  let p₀ : Bool × Bool → Fin 2 → ℝ := fun _ ↦ 0
  let pSubopt : ℕ → Bool × Bool → Fin 2 → ℝ := fun _ _ ↦ 0
  have hδ_dyn : ∀ k ω, δ (k + 1) ω = eigenSensitivityStep 0 μδ (δ k ω) (εδ k ω) :=
    fun k ω ↦ by rw [eigenSensitivityStep_def]; exact meanRevertingTrajectory_succ ..
  have hd_dyn : ∀ k ω, d (k + 1) ω = demandStep 0 μd (d k ω) (εd k ω) :=
    fun k ω ↦ by rw [demandStep_def]; exact meanRevertingTrajectory_succ ..
  have hδ_val : ∀ k ω i, δ (k + 1) ω i = μδ i + εδ k ω i := fun k ω i ↦ by
    rw [hδ_dyn, eigenSensitivityStep_apply, sub_zero, Matrix.one_mulVec, Matrix.zero_mulVec,
      Pi.zero_apply, add_zero]
  have hd_val : ∀ k ω i, d (k + 1) ω i = μd i + εd k ω i := fun k ω i ↦ by
    rw [hd_dyn, demandStep_apply, sub_zero, Matrix.one_mulVec, Matrix.zero_mulVec,
      Pi.zero_apply, add_zero]
  have hδ_sq_ne : ∀ k ω i, (δ (k + 1) ω i) ^ 2 ≠ 0 := fun k ω i ↦ by
    rw [hδ_val]; rcases ω with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> fin_cases i <;> simp [μδ, εδ] <;> norm_num
  have hδ_ne : ∀ k i, ∀ᵐ ω ∂P, (P[fun ω' ↦ (δ (k + 1) ω' i) ^ 2 | I k]) ω ≠ 0 := by
    intro k i; rw [ae_iff_forall_uniformBoolProd]; intro ω
    cases k with
    | zero =>
      change (uniformBoolProd[fun ω' ↦ (δ 1 ω' i) ^ 2 |
        MeasurableSpace.comap Prod.fst inferInstance]) ω ≠ 0
      rw [condExp_comap_fst_uniformBoolProd]
      rcases ω with ⟨b₁, _⟩
      cases b₁ <;> fin_cases i <;> simp [hδ_val, μδ, εδ] <;> norm_num
    | succ k =>
      have hce : P[fun ω' ↦ (δ (k + 2) ω' i) ^ 2 | I (k + 1)] = fun ω' ↦ (δ (k + 2) ω' i) ^ 2 :=
        condExp_of_stronglyMeasurable le_rfl (measurable_of_finite _).stronglyMeasurable
          Integrable.of_finite
      rw [hce]
      exact hδ_sq_ne (k + 1) ω i
  have hG : ∀ k, ∀ᵐ ω ∂P, IsUnit (condExpGramMatrix P (I k) (B (k + 1)) ω) :=
    fun k ↦ isUnit_condExpGramMatrix_eigenSensitivityMatrix_ae hQtQ hQtQ hQQt
      (fun _ ↦ MemLp.of_discrete) (hδ_ne k)
  have hBε : ∀ k i, P[fun ω ↦ ((B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) i | I k] =ᵐ[P] 0 := fun k i ↦ by
    have h0 : (fun ω ↦ ((B (k + 1) ω)ᵀ *ᵥ εy (k + 1) ω) i) = 0 :=
      funext fun ω ↦ by simp [εy]
    rw [h0, condExp_zero]
  have hpStar_nonconst : ∃ ω₁ ω₂,
      optimalEigenPolicy P I Q Q δ d t p₀ 1 ω₁ ≠ optimalEigenPolicy P I Q Q δ d t p₀ 1 ω₂ := by
    refine ⟨(true, true), (false, true), fun h ↦ ?_⟩
    have h0 := congr_fun h 0
    simp only [optimalEigenPolicy_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      condExpOptimalEigenPrice_apply] at h0
    have he1 : ∀ f : Bool × Bool → ℝ, ∀ ω : Bool × Bool,
        (P[f | I 0]) ω = (1 / 2 : ℝ) * (f (ω.1, true) + f (ω.1, false)) :=
      condExp_comap_fst_uniformBoolProd
    simp only [he1, eigenTarget_apply, eigenDemand_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Q, Matrix.transpose_apply, hδ_val, hd_val, μδ, εδ, μd, εd, t] at h0
    norm_num at h0
  have hpStar_zero_succ : ∀ k ω,
      targetStageLoss
        (obsDemandProcess d B εy (optimalEigenPolicy P I Q Q δ d t p₀) (k + 2) ω) t = 0 := by
    intro k ω
    rw [obsDemandProcess_apply, ← targetStageLoss_eigenDemand hQQt,
      eigenDemand_observedDemand hQtQ]
    simp only [optimalEigenPolicy_succ, eigenPrice_def, Matrix.mulVec_mulVec, hQtQ,
      Matrix.one_mulVec, targetStageLoss_apply, Pi.add_apply, Matrix.mulVec_diagonal,
      eigenDemand_apply, εy, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : δ (k + 2) ω i ≠ 0 := fun h0 ↦ hδ_sq_ne (k + 1) ω i (by rw [h0]; norm_num)
    have hce :
        condExpOptimalEigenPrice P (I (k + 1)) (δ (k + 2))
          (fun ω' ↦ eigenDemand Q (d (k + 2) ω')) (eigenTarget Q t) ω i =
          (eigenTarget Q t i - eigenDemand Q (d (k + 2) ω) i) / δ (k + 2) ω i := by
      simp only [condExpOptimalEigenPrice_apply]
      have hnum :
          P[fun ω' ↦ δ (k + 2) ω' i *
              (eigenTarget Q t i - eigenDemand Q (d (k + 2) ω') i) | I (k + 1)] =
            fun ω' ↦ δ (k + 2) ω' i * (eigenTarget Q t i - eigenDemand Q (d (k + 2) ω') i) :=
        condExp_of_stronglyMeasurable le_rfl (measurable_of_finite _).stronglyMeasurable
          Integrable.of_finite
      have hden :
          P[fun ω' ↦ (δ (k + 2) ω' i) ^ 2 | I (k + 1)] = fun ω' ↦ (δ (k + 2) ω' i) ^ 2 :=
        condExp_of_stronglyMeasurable le_rfl (measurable_of_finite _).stronglyMeasurable
          Integrable.of_finite
      rw [hnum, hden]
      dsimp only
      rw [sq]
      field_simp [hne]
    rw [hce, mul_div_cancel₀ _ hne, eigenDemand_apply]
    ring
  have hLimStar : Tendsto
      (expectedFiniteHorizonTargetAvgCost P d B εy t (optimalEigenPolicy P I Q Q δ d t p₀))
      atTop (𝓝 (0 : ℝ)) := by
    let c₀ : ℝ := ∫ ω,
      targetStageLoss (obsDemandProcess d B εy (optimalEigenPolicy P I Q Q δ d t p₀) 1 ω) t ∂P
    have hEq : ∀ K : ℕ,
        expectedFiniteHorizonTargetAvgCost P d B εy t
          (optimalEigenPolicy P I Q Q δ d t p₀) (K + 1) = (((K + 1 : ℕ) : ℝ))⁻¹ * c₀ := by
      intro K
      rw [expectedFiniteHorizonTargetAvgCost_eq_avg_sum P d B εy t _ (K + 1)
        (fun _ _ ↦ Integrable.of_finite)]
      congr 1
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by
        simp_rw [hpStar_zero_succ k]; exact integral_zero _ _, zero_add]
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simp_rw [hEq]
    simpa only [Function.comp_apply, zero_mul] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
        (tendsto_add_atTop_nat 1)).mul_const c₀
  have hLimSub : Tendsto
      (expectedFiniteHorizonTargetAvgCost P d B εy t pSubopt) atTop (𝓝 (42 : ℝ)) := by
    have hstage : ∀ k,
        ∫ ω, targetStageLoss (obsDemandProcess d B εy pSubopt (k + 1) ω) t ∂P = 42 := fun k ↦ by
      change ∫ ω, targetStageLoss (obsDemandProcess d B εy pSubopt (k + 1) ω) t ∂uniformBoolProd =
        42
      rw [← setIntegral_univ, setIntegral_uniformBoolProd]
      simp only [Set.indicator_univ, obsDemandProcess_apply, observedDemand_apply, pSubopt,
        Matrix.mulVec_zero, εy, Pi.zero_apply, add_zero, targetStageLoss_apply, Fin.sum_univ_two,
        hd_val, μd, εd, t]
      norm_num
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine tendsto_const_nhds.congr fun K ↦ (Eq.symm ?_)
    rw [expectedFiniteHorizonTargetAvgCost_eq_avg_sum P d B εy t pSubopt (K + 1)
      (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [hstage]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)), one_mul]
  refine ⟨P, hP, I, Q, Q, 0, 0, μd, μδ, t, d, εd, δ, εδ, εy, B, p₀, pSubopt, 0, 42,
    comap_fst_lt_top_boolProd, hQ_ne, hQ_ne, hQtQ, hQQt, hQtQ, hQQt,
    fun _ _ ↦ rfl, hδ_dyn, hd_dyn,
    ⟨(true, true), (false, true), fun h ↦ by
      have h0 := congr_fun h 0; simp [hδ_val, μδ, εδ] at h0; norm_num at h0⟩,
    ⟨(true, true), (false, true), fun h ↦ by
      have h0 := congr_fun h 0; simp [hd_val, μd, εd] at h0⟩,
    isPolicyAdapted_optimalEigenPolicy P I Q Q δ d t p₀, hpStar_nonconst,
    isPolicyAdapted_const I (fun _ ↦ 0), hG, hδ_ne, hBε, hLimStar, hLimSub, by norm_num,
    fun p J hp_adapt hLim ↦ theorem_3_eigen_tendsto_longTermAvgCost_le I hQtQ hQtQ hQQt
      (fun _ _ ↦ rfl) hδ_dyn hd_dyn hp_adapt
      (fun _ ↦ MemLp.of_discrete) (fun _ _ ↦ MemLp.of_discrete)
      (fun _ ↦ MemLp.of_discrete) (fun _ _ ↦ MemLp.of_discrete)
      (fun _ _ ↦ MemLp.of_discrete) (fun _ _ ↦ MemLp.of_discrete)
      (fun _ _ ↦ MemLp.of_discrete) hBε hδ_ne hLimStar hLim⟩

end NonVacuityWitness

end Papers.arxiv_2309_12735
