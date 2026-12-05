module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.ValueConvergence
public import Mathlib.MeasureTheory.Measure.DiracProba

import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Section 4.2: Marginal Flow Accumulation to Optimal Infinite-Population Solutions

Formalizes Section 4.2 of Bayraktar and Kara (`arXiv:2309.11744`, SICON 2024,
DOI `10.1137/23m1603649`) under standard Lean axioms:

1. **Marginal laws and cost rewrites**: `finiteStateActionEmpLaw`, `finiteStateActionLaw` ($P_t^N$),
   `finiteStateLaw`, `stateLawOfJointLaw` ($\bar{P}$), `stateLawOfJointLaw_finiteStateActionLaw`,
   `finiteStateLaw_zero`, and `finiteHorizonCost_eq_sum_integral_finiteStateActionLaw`.
2. **One-step dynamics**: `integral_finiteStateLaw_succ_eq`.
3. **Diagonal extraction and weak accumulation**: `exists_strictMono_tendsto_diagonal`,
   `exists_subseq_tendsto_finiteStateActionLaw`, `stateLawOfJointLaw_succ_eq_bind`,
   `stateLawOfJointLaw_succ_apply`, `stateLawOfJointLaw_zero_eq_dirac`, `zero_eq_dirac_of_ofMarkov`.
4. **Section 4.2 Theorem 6**: `accumulates_to_infOptimalFlow_of_acoe`,
   `accumulates_to_infOptimalFlow_of_acoe_ofMarkov`, and
   `exists_optimal_policy_accumulates_to_infOptimalFlow`.

## Source correspondence

- Section 4.2 (`\label{accum}`, Theorem 6 `\label{accu}`): all marginal
  law definitions, dynamics, weak accumulation, consistency, and optimality theorems below.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace WassersteinBorel

scoped instance instBorelSpaceWassersteinSpaceOne
    {Y : Type*} [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    BorelSpace (TauCeti.WassersteinSpace 1 Y) :=
  borelSpace_wassersteinSpace_one

end WassersteinBorel

open scoped WassersteinBorel

private lemma isProbabilityMeasure_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance

/-! ### 1. Finite-Population Marginal Laws and Cost Rewrites -/

section StateLaw

variable {U X : Type*} [MetricSpace U] [MetricSpace X] [MeasurableSpace U] [MeasurableSpace X]
  [BorelSpace X]

/-- Induced state law $\bar{P}(A) := P(\{\Theta : \Theta(U, \cdot) \in A\})$ via `sndMarginal`. -/
def stateLawOfJointLaw (P : ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))) :
    ProbabilityMeasure (TauCeti.WassersteinSpace 1 X) :=
  P.map sndMarginal

/-- Definitional formula for `stateLawOfJointLaw`. -/
theorem stateLawOfJointLaw_def (P : ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))) :
    stateLawOfJointLaw P = P.map sndMarginal := by rfl

/-- Underlying measure of `stateLawOfJointLaw`. -/
@[simp, grind =]
theorem coe_stateLawOfJointLaw (P : ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))) :
    ((stateLawOfJointLaw P : ProbabilityMeasure (TauCeti.WassersteinSpace 1 X)) :
      Measure (TauCeti.WassersteinSpace 1 X)) =
      (P : Measure (TauCeti.WassersteinSpace 1 (U × X))).map sndMarginal :=
  ProbabilityMeasure.toMeasure_map P

/-- Set evaluation $\bar{P}(A) = P(\{\Theta : \mathrm{sndMarginal}\,\Theta \in A\})$. -/
theorem stateLawOfJointLaw_apply (P : ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X)))
    {A : Set (TauCeti.WassersteinSpace 1 X)} (hA : MeasurableSet A) :
    stateLawOfJointLaw P A = P (sndMarginal ⁻¹' A) :=
  ProbabilityMeasure.map_apply P measurable_sndMarginal.aemeasurable hA

/-- Continuity of `stateLawOfJointLaw` in the topology of weak convergence. -/
theorem continuous_stateLawOfJointLaw [PolishSpace U] [BorelSpace U] [PolishSpace X] :
    Continuous (stateLawOfJointLaw (U := U) (X := X)) := by
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  exact ProbabilityMeasure.continuous_map (continuous_sndMarginal (U := U) (X := X))

end StateLaw

section MarginalLaws

variable {X U W W₀ : Type*}
  [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
  [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))

/-- Marginal law of `(ω t).2` in `↥(empiricalSimplex N 1 (U × X))` under policy `π` from `μ₀`. -/
def finiteStateActionEmpLaw {N : ℕ} [NeZero N]
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)))
    (μ₀ : ↥(empiricalSimplex N 1 X)) (t : ℕ) :
    ProbabilityMeasure ↥(empiricalSimplex N 1 (U × X)) :=
  ⟨(policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π μ₀).map (fun ω ↦ (ω t).2),
    isProbabilityMeasure_map' (measurable_snd.comp (measurable_pi_apply t))⟩

/-- Underlying measure of `finiteStateActionEmpLaw`. -/
@[simp, grind =]
theorem coe_finiteStateActionEmpLaw {N : ℕ} [NeZero N]
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)))
    (μ₀ : ↥(empiricalSimplex N 1 X)) (t : ℕ) :
    ((finiteStateActionEmpLaw Pw P0 f hf π μ₀ t :
        ProbabilityMeasure ↥(empiricalSimplex N 1 (U × X))) :
      Measure ↥(empiricalSimplex N 1 (U × X))) =
      (policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π μ₀).map (fun ω ↦ (ω t).2) := by
  rfl

/-- Marginal law $P_t^N \in \mathcal{P}(\mathcal{P}_1(U \times X))$ of the $N$-agent empirical
state-action distribution at time `t` under `π` starting from `μ₀`. -/
def finiteStateActionLaw {N : ℕ} [NeZero N]
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)))
    (μ₀ : ↥(empiricalSimplex N 1 X)) (t : ℕ) :
    ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X)) :=
  (finiteStateActionEmpLaw Pw P0 f hf π μ₀ t).map Subtype.val

/-- Definitional formula for `finiteStateActionLaw`. -/
theorem finiteStateActionLaw_def {N : ℕ} [NeZero N]
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)))
    (μ₀ : ↥(empiricalSimplex N 1 X)) (t : ℕ) :
    finiteStateActionLaw Pw P0 f hf π μ₀ t =
      (finiteStateActionEmpLaw Pw P0 f hf π μ₀ t).map Subtype.val := by rfl

/-- Underlying measure of `finiteStateActionLaw`. -/
@[simp, grind =]
theorem coe_finiteStateActionLaw {N : ℕ} [NeZero N]
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)))
    (μ₀ : ↥(empiricalSimplex N 1 X)) (t : ℕ) :
    ((finiteStateActionLaw Pw P0 f hf π μ₀ t :
        ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))) :
      Measure (TauCeti.WassersteinSpace 1 (U × X))) =
      (policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π μ₀).map (fun ω ↦ (ω t).2.1) := by
  rw [finiteStateActionLaw_def, ProbabilityMeasure.toMeasure_map, coe_finiteStateActionEmpLaw]
  have h2 : Measurable (fun ω : ℕ → ↥(empiricalSimplex N 1 X) ×
      ↥(empiricalSimplex N 1 (U × X)) ↦ (ω t).2) := measurable_snd.comp (measurable_pi_apply t)
  exact Measure.map_map measurable_subtype_coe h2

/-- Marginal law of `(ω t).1.1` in `TauCeti.WassersteinSpace 1 X` at time `t`. -/
def finiteStateLaw {N : ℕ} [NeZero N]
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)))
    (μ₀ : ↥(empiricalSimplex N 1 X)) (t : ℕ) :
    ProbabilityMeasure (TauCeti.WassersteinSpace 1 X) :=
  ⟨(policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π μ₀).map (fun ω ↦ (ω t).1.1),
    isProbabilityMeasure_map'
      (measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply t)))⟩

/-- Underlying measure of `finiteStateLaw`. -/
@[simp, grind =]
theorem coe_finiteStateLaw {N : ℕ} [NeZero N]
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)))
    (μ₀ : ↥(empiricalSimplex N 1 X)) (t : ℕ) :
    ((finiteStateLaw Pw P0 f hf π μ₀ t : ProbabilityMeasure (TauCeti.WassersteinSpace 1 X)) :
      Measure (TauCeti.WassersteinSpace 1 X)) =
      (policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π μ₀).map (fun ω ↦ (ω t).1.1) := by
  rfl

/-- Under admissible `π`, `stateLawOfJointLaw (finiteStateActionLaw ... t)` equals
`finiteStateLaw ... t`. -/
theorem stateLawOfJointLaw_finiteStateActionLaw {N : ℕ} [NeZero N]
    {π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))}
    (hπ : IsAdmissiblePolicy (finiteAdmissibleActions (U := U) N) π)
    (μ₀ : ↥(empiricalSimplex N 1 X)) (t : ℕ) :
    stateLawOfJointLaw (finiteStateActionLaw Pw P0 f hf π μ₀ t) =
      finiteStateLaw Pw P0 f hf π μ₀ t := by
  apply ProbabilityMeasure.toMeasure_injective
  have hm : Measurable (fun ω : ℕ → ↥(empiricalSimplex N 1 X) ×
      ↥(empiricalSimplex N 1 (U × X)) ↦ (ω t).2.1) :=
    measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply t))
  rw [coe_stateLawOfJointLaw, coe_finiteStateActionLaw, coe_finiteStateLaw,
    Measure.map_map measurable_sndMarginal hm]
  exact Measure.map_congr ((ae_mem_graph_policyTrajMeasure
    (measurableSet_graph_finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
    hπ μ₀ t).mono fun ω hω ↦ mem_finiteAdmissibleActions_iff.1 hω)

/-- At time `t = 0`, `finiteStateLaw` equals `diracProba μ₀.1`. -/
theorem finiteStateLaw_zero {N : ℕ} [NeZero N]
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)))
    (μ₀ : ↥(empiricalSimplex N 1 X)) :
    finiteStateLaw Pw P0 f hf π μ₀ 0 = diracProba μ₀.1 := by
  apply ProbabilityMeasure.toMeasure_injective
  have h0 : Measurable (fun ω : ℕ → ↥(empiricalSimplex N 1 X) ×
      ↥(empiricalSimplex N 1 (U × X)) ↦ (ω 0).1) := measurable_fst.comp (measurable_pi_apply 0)
  have h0' : (fun ω : ℕ → ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)) ↦
      (ω 0).1.1) = Subtype.val ∘ fun ω ↦ (ω 0).1 := by rfl
  rw [coe_finiteStateLaw, h0', ← Measure.map_map measurable_subtype_coe h0,
    map_eval_zero_fst_policyTrajMeasure, Measure.map_dirac' measurable_subtype_coe μ₀]
  rfl

/-- At `t = 0` under admissible `π`, `stateLawOfJointLaw (finiteStateActionLaw ... 0)` equals
`diracProba μ₀.1`. -/
theorem stateLawOfJointLaw_finiteStateActionLaw_zero {N : ℕ} [NeZero N]
    {π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))}
    (hπ : IsAdmissiblePolicy (finiteAdmissibleActions (U := U) N) π)
    (μ₀ : ↥(empiricalSimplex N 1 X)) :
    stateLawOfJointLaw (finiteStateActionLaw Pw P0 f hf π μ₀ 0) = diracProba μ₀.1 := by
  rw [stateLawOfJointLaw_finiteStateActionLaw Pw P0 f hf hπ μ₀ 0,
    finiteStateLaw_zero Pw P0 f hf π μ₀]

/-- Single-stage expected cost rewrite in terms of `finiteStateActionLaw`. -/
theorem integral_finiteStageCost_eq_integral_finiteStateActionLaw [CompactSpace X] [CompactSpace U]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) {N : ℕ} [NeZero N]
    {π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))}
    (hπ : IsAdmissiblePolicy (finiteAdmissibleActions (U := U) N) π)
    (μ₀ : ↥(empiricalSimplex N 1 X)) (t : ℕ) :
    ∫ ω, finiteStageCost N c (ω t).1 (ω t).2
        ∂(policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π μ₀) =
      ∫ Θ, stageCost c (sndMarginal Θ) Θ
        ∂(finiteStateActionLaw Pw P0 f hf π μ₀ t :
          Measure (TauCeti.WassersteinSpace 1 (U × X))) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have : StandardBorelSpace U := standardBorel_of_polish
  have hcongr : ∫ ω, finiteStageCost N c (ω t).1 (ω t).2
        ∂(policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π μ₀) =
      ∫ ω, stageCost c (sndMarginal (ω t).2.1) (ω t).2.1
        ∂(policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π μ₀) :=
    integral_congr_ae ((ae_mem_graph_policyTrajMeasure
      (measurableSet_graph_finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
      hπ μ₀ t).mono fun ω hω ↦ by
        dsimp only; rw [finiteStageCost_apply, mem_finiteAdmissibleActions_iff.1 hω])
  have hcont : Continuous (fun Θ : TauCeti.WassersteinSpace 1 (U × X) ↦
      stageCost c (sndMarginal Θ) Θ) :=
    (continuous_stageCost hLip).comp
      ((continuous_sndMarginal (U := U) (X := X)).prodMk continuous_id)
  have hm : Measurable (fun ω : ℕ → ↥(empiricalSimplex N 1 X) ×
      ↥(empiricalSimplex N 1 (U × X)) ↦ (ω t).2.1) :=
    measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply t))
  rw [hcongr, coe_finiteStateActionLaw,
    integral_map hm.aemeasurable hcont.measurable.aestronglyMeasurable]

/-- Finite-horizon cost rewrite:
$J_T^N(\mu_0, \pi) = \sum_{t=0}^{T-1} \int k(\Theta_2, \Theta)\,P_t^N(d\Theta)$. -/
theorem finiteHorizonCost_eq_sum_integral_finiteStateActionLaw [CompactSpace X] [CompactSpace U]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) {N : ℕ} [NeZero N]
    {π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))}
    (hπ : IsAdmissiblePolicy (finiteAdmissibleActions (U := U) N) π)
    (T : ℕ) (μ₀ : ↥(empiricalSimplex N 1 X)) :
    finiteHorizonCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) π T μ₀ =
      ∑ t ∈ Finset.range T, ∫ Θ, stageCost c (sndMarginal Θ) Θ
        ∂(finiteStateActionLaw Pw P0 f hf π μ₀ t :
          Measure (TauCeti.WassersteinSpace 1 (U × X))) := by
  rw [finiteHorizonCost_def]
  exact Finset.sum_congr rfl fun t _ ↦
    integral_finiteStageCost_eq_integral_finiteStateActionLaw Pw P0 f hf hLip hπ μ₀ t

/-! ### 2. One-Step Finite-Population Dynamics -/

/-- **Eq.**: for every bounded continuous `φ : P₁(X) →ᵇ ℝ`, admissible `π`,
and `t : ℕ`, $\int \varphi(\mu_1)\,\bar{P}_{t+1}^N(d\mu_1) =
\int (\int \varphi(\mu_1)\,\eta^N(d\mu_1 \mid \Theta_2, \Theta))\,P_t^N(d\Theta)$. -/
theorem integral_finiteStateLaw_succ_eq {N : ℕ} [NeZero N]
    {π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))}
    (hπ : IsAdmissiblePolicy (finiteAdmissibleActions (U := U) N) π)
    (μ₀ : ↥(empiricalSimplex N 1 X)) (t : ℕ) (φ : TauCeti.WassersteinSpace 1 X →ᵇ ℝ) :
    ∫ μ₁, φ μ₁ ∂(finiteStateLaw Pw P0 f hf π μ₀ (t + 1) :
        Measure (TauCeti.WassersteinSpace 1 X)) =
      ∫ ΘN, (∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf
          (⟨sndMarginal ΘN.1, sndMarginal_mem_empiricalSimplex ΘN.2⟩, ΘN))
        ∂(finiteStateActionEmpLaw Pw P0 f hf π μ₀ t :
          Measure ↥(empiricalSimplex N 1 (U × X))) := by
  have : BorelSpace ↥(empiricalSimplex N 1 X) := Subtype.borelSpace _
  let ψ : ↥(empiricalSimplex N 1 X) → ℝ := fun ν ↦ φ ν.1
  have hψ_meas : Measurable ψ := (φ.continuous.comp continuous_subtype_val).measurable
  have hsucc := integral_succ_fst_policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π μ₀ t
    hψ_meas (fun ν ↦ by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm ν.1)
  have hae_eq := (ae_mem_graph_policyTrajMeasure (measurableSet_graph_finiteAdmissibleActions N)
    (finiteTransitionKernel Pw P0 f hf) hπ μ₀ t).mono fun ω hω ↦ congrArg
      (fun ν : ↥(empiricalSimplex N 1 X) ↦
        ∫ μ₁, ψ μ₁ ∂finiteTransitionKernel Pw P0 f hf (ν, (ω t).2))
      (Subtype.ext (mem_finiteAdmissibleActions_iff.1 hω).symm :
        (ω t).1 = ⟨sndMarginal (ω t).2.1, sndMarginal_mem_empiricalSimplex (ω t).2.2⟩)
  have hker_meas : Measurable (fun ΘN : ↥(empiricalSimplex N 1 (U × X)) ↦
      ∫ μ₁, ψ μ₁ ∂finiteTransitionKernel Pw P0 f hf
        (⟨sndMarginal ΘN.1, sndMarginal_mem_empiricalSimplex ΘN.2⟩, ΘN)) :=
    hψ_meas.stronglyMeasurable.integral_kernel.measurable.comp
      (((measurable_sndMarginal.comp measurable_subtype_coe).subtype_mk).prodMk measurable_id)
  have hm1 : Measurable (fun ω : ℕ → ↥(empiricalSimplex N 1 X) ×
      ↥(empiricalSimplex N 1 (U × X)) ↦ (ω (t + 1)).1.1) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply (t + 1)))
  have hm2 : Measurable (fun ω : ℕ → ↥(empiricalSimplex N 1 X) ×
      ↥(empiricalSimplex N 1 (U × X)) ↦ (ω t).2) := measurable_snd.comp (measurable_pi_apply t)
  rw [coe_finiteStateLaw,
    integral_map hm1.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  change ∫ ω, ψ (ω (t + 1)).1 ∂(policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π μ₀) = _
  rw [hsucc, integral_congr_ae hae_eq, coe_finiteStateActionEmpLaw,
    integral_map hm2.aemeasurable hker_meas.aestronglyMeasurable]

end MarginalLaws

/-! ### 3. Cantor Diagonal Extraction and Weak Accumulation -/

section DiagonalAndAccumulation

/-- **General Cantor diagonal subsequence extraction** into any compact first-countable space. -/
theorem exists_strictMono_tendsto_diagonal {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [FirstCountableTopology α] (u : ℕ → ℕ → α) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → α),
      StrictMono φ ∧ ∀ t : ℕ, Tendsto (fun k ↦ u (φ k) t) atTop (𝓝 (x t)) := by
  obtain ⟨x, -, φ, hφ, hlim⟩ := isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (fun t ↦ u n t))
  exact ⟨φ, x, hφ, fun t ↦ (continuous_apply t).continuousAt.tendsto.comp hlim⟩

/-- Weak-topology compactness of `ProbabilityMeasure (TauCeti.WassersteinSpace 1 Y)`. -/
theorem compactSpace_probabilityMeasure_wassersteinSpace_one {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    CompactSpace (ProbabilityMeasure (TauCeti.WassersteinSpace 1 Y)) :=
  have : CompactSpace (TauCeti.WassersteinSpace 1 Y) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  inferInstance

/-- First-countability of `ProbabilityMeasure (TauCeti.WassersteinSpace 1 Y)` via metrizability of
the Lévy–Prokhorov metric. -/
theorem firstCountableTopology_probabilityMeasure_wassersteinSpace_one {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    FirstCountableTopology (ProbabilityMeasure (TauCeti.WassersteinSpace 1 Y)) :=
  have : PolishSpace (TauCeti.WassersteinSpace 1 Y) := polishSpace_wassersteinSpace_one
  inferInstance

variable {X U W W₀ : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
  [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))

/-- Simultaneous subsequence weak accumulation of `finiteStateActionLaw` at all times `t : ℕ`. -/
theorem exists_subseq_tendsto_finiteStateActionLaw {r : ℕ → ℕ}
    (πs : ∀ n : ℕ, HistoryPolicy ↥(empiricalSimplex (r n + 1) 1 X)
      ↥(empiricalSimplex (r n + 1) 1 (U × X)))
    (μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)) :
    ∃ (φ : ℕ → ℕ) (P : ℕ → ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))),
      StrictMono φ ∧
      ∀ t : ℕ, Tendsto (fun k ↦ finiteStateActionLaw Pw P0 f hf (πs (φ k)) (μs (φ k)) t)
        atTop (𝓝 (P t)) := by
  have := compactSpace_probabilityMeasure_wassersteinSpace_one (Y := U × X)
  have := firstCountableTopology_probabilityMeasure_wassersteinSpace_one (Y := U × X)
  exact exists_strictMono_tendsto_diagonal fun n t ↦
    finiteStateActionLaw Pw P0 f hf (πs n) (μs n) t

/-- **Dynamic consistency of accumulation flows (kernel bind form)**:
$\bar{P}_{t+1} = \int \eta^\infty(\cdot \mid \Theta_2, \Theta)\,P_t(d\Theta)$. -/
theorem stateLawOfJointLaw_succ_eq_bind [Nonempty X]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {πs : ∀ n : ℕ, HistoryPolicy ↥(empiricalSimplex (r n + 1) 1 X)
      ↥(empiricalSimplex (r n + 1) 1 (U × X))}
    (hπs : ∀ n, IsAdmissiblePolicy (finiteAdmissibleActions (U := U) (r n + 1)) (πs n))
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)}
    {P : ℕ → ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))} {t : ℕ}
    (ht : Tendsto (fun n ↦ finiteStateActionLaw Pw P0 f hf (πs n) (μs n) t) atTop (𝓝 (P t)))
    (hsucc : Tendsto (fun n ↦ finiteStateActionLaw Pw P0 f hf (πs n) (μs n) (t + 1))
      atTop (𝓝 (P (t + 1)))) :
    (stateLawOfJointLaw (P (t + 1)) : Measure (TauCeti.WassersteinSpace 1 X)) =
      (P t : Measure (TauCeti.WassersteinSpace 1 (U × X))).bind
        (fun Θ ↦ infTransitionKernel Pw P0 f hf (sndMarginal Θ, Θ)) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have : StandardBorelSpace U := standardBorel_of_polish
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  let κ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 (U × X))
      (TauCeti.WassersteinSpace 1 X) :=
    (infTransitionKernel Pw P0 f hf).comap (fun Θ ↦ (sndMarginal Θ, Θ))
      (measurable_sndMarginal.prodMk measurable_id)
  have hmBind_eq : (P t : Measure _).bind ⇑κ =
      (κ ∘ₖ ProbabilityTheory.Kernel.const Unit (P t : Measure _)) () :=
    Measure.comp_eq_comp_const_apply
  have hmBind_prob : IsProbabilityMeasure ((P t : Measure _).bind ⇑κ) := by
    rw [hmBind_eq]; infer_instance
  let Q : ProbabilityMeasure (TauCeti.WassersteinSpace 1 X) := ⟨_, hmBind_prob⟩
  suffices hQ : stateLawOfJointLaw (P (t + 1)) = Q from congrArg ProbabilityMeasure.toMeasure hQ
  refine ProbabilityMeasure.eq_of_forall_integral_eq fun φ ↦ ?_
  have hL := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (((continuous_stateLawOfJointLaw (U := U) (X := X)).continuousAt.tendsto.comp hsucc).congr
      fun n ↦ stateLawOfJointLaw_finiteStateActionLaw Pw P0 f hf (hπs n) (μs n) _) φ
  let G_bcf : TauCeti.WassersteinSpace 1 (U × X) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun Θ ↦ ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (sndMarginal Θ, Θ),
      (continuous_integral_infTransitionKernel Pw P0 hf hLip φ.continuous).comp
        ((continuous_sndMarginal (U := U) (X := X)).prodMk continuous_id)⟩
  have hG_lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ht G_bcf
  have hdiff_zero : Tendsto (fun n ↦
      (∫ μ₁, φ μ₁ ∂(finiteStateLaw Pw P0 f hf (πs n) (μs n) (t + 1) : Measure _)) -
        ∫ Θ, G_bcf Θ ∂(finiteStateActionLaw Pw P0 f hf (πs n) (μs n) t : Measure _))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := tendstoUniformly_integral_finiteTransitionKernel_of_continuous Pw P0 f hf
      hLip φ (ε := ε / 2) (by positivity)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hr.eventually (eventually_ge_atTop N₀))
    refine ⟨M₀, fun n hn ↦ ?_⟩
    let emp : Measure ↥(empiricalSimplex (r n + 1) 1 (U × X)) :=
      (finiteStateActionEmpLaw Pw P0 f hf (πs n) (μs n) t : Measure _)
    have : IsProbabilityMeasure emp := (finiteStateActionEmpLaw Pw P0 f hf (πs n) (μs n) t).prop
    have : BorelSpace ↥(empiricalSimplex (r n + 1) 1 X) := Subtype.borelSpace _
    have hm1 : Measurable (fun ΘN : ↥(empiricalSimplex (r n + 1) 1 (U × X)) ↦
        ∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf
          (⟨sndMarginal ΘN.1, sndMarginal_mem_empiricalSimplex ΘN.2⟩, ΘN)) :=
      ((φ.continuous.comp continuous_subtype_val).measurable.stronglyMeasurable.integral_kernel
        ).measurable.comp
        (((measurable_sndMarginal.comp measurable_subtype_coe).subtype_mk).prodMk measurable_id)
    have h_int1 : Integrable _ emp := Integrable.of_bound hm1.aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun _ ↦ by
        simpa [Real.norm_eq_abs] using abs_integral_le_of_bound _ fun μ₁ ↦ by
          simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm μ₁.1)
    have h_int2 : Integrable (fun ΘN : ↥(empiricalSimplex (r n + 1) 1 (U × X)) ↦ G_bcf ΘN.1) emp :=
      Integrable.of_bound
        (G_bcf.continuous.comp continuous_subtype_val).measurable.aestronglyMeasurable ‖G_bcf‖
        (Eventually.of_forall fun ΘN ↦ G_bcf.norm_coe_le_norm ΘN.1)
    rw [Real.dist_eq, sub_zero, integral_finiteStateLaw_succ_eq Pw P0 f hf (hπs n) (μs n) t φ,
      finiteStateActionLaw_def, ProbabilityMeasure.toMeasure_map,
      integral_map measurable_subtype_coe.aemeasurable
        G_bcf.continuous.measurable.aestronglyMeasurable]
    change |∫ ΘN, _ ∂emp - ∫ ΘN, G_bcf ΘN.1 ∂emp| < ε
    rw [← integral_sub h_int1 h_int2]
    refine lt_of_le_of_lt (abs_integral_le_integral_abs.trans ?_) (half_lt_self hε)
    have hle := integral_mono (h_int1.sub h_int2).abs (integrable_const (ε / 2))
      fun ΘN ↦ (hN₀ (r n) (hM₀ n hn) ΘN).le
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have hR_lim : Tendsto (fun n ↦ ∫ μ₁, φ μ₁ ∂(finiteStateLaw Pw P0 f hf (πs n) (μs n) (t + 1) :
      Measure _)) atTop (𝓝 (∫ Θ, G_bcf Θ ∂(P t : Measure _))) := by
    simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hG_lim
  have h_rhs : ∫ μ₁, φ μ₁ ∂(Q : Measure _) = ∫ Θ, G_bcf Θ ∂(P t : Measure _) := by
    change ∫ μ₁, φ μ₁ ∂((P t : Measure _).bind ⇑κ) = _
    rw [hmBind_eq, ProbabilityTheory.Kernel.integral_comp (φ.integrable _)]
    simp only [ProbabilityTheory.Kernel.const_apply]; rfl
  exact (tendsto_nhds_unique hL hR_lim).trans h_rhs.symm

/-- **Dynamic consistency of accumulation flows (setwise form)**:
$\bar{P}_{t+1}(A) = \int \eta^\infty(A \mid \Theta_2, \Theta)\,P_t(d\Theta)$. -/
theorem stateLawOfJointLaw_succ_apply [Nonempty X]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {πs : ∀ n : ℕ, HistoryPolicy ↥(empiricalSimplex (r n + 1) 1 X)
      ↥(empiricalSimplex (r n + 1) 1 (U × X))}
    (hπs : ∀ n, IsAdmissiblePolicy (finiteAdmissibleActions (U := U) (r n + 1)) (πs n))
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)}
    {P : ℕ → ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))} {t : ℕ}
    (ht : Tendsto (fun n ↦ finiteStateActionLaw Pw P0 f hf (πs n) (μs n) t) atTop (𝓝 (P t)))
    (hsucc : Tendsto (fun n ↦ finiteStateActionLaw Pw P0 f hf (πs n) (μs n) (t + 1))
      atTop (𝓝 (P (t + 1))))
    {A : Set (TauCeti.WassersteinSpace 1 X)} (hA : MeasurableSet A) :
    (stateLawOfJointLaw (P (t + 1)) : Measure (TauCeti.WassersteinSpace 1 X)) A =
      ∫⁻ Θ, infTransitionKernel Pw P0 f hf (sndMarginal Θ, Θ) A
        ∂(P t : Measure (TauCeti.WassersteinSpace 1 (U × X))) :=
  (congrArg (fun m : Measure (TauCeti.WassersteinSpace 1 X) ↦ m A)
    (stateLawOfJointLaw_succ_eq_bind Pw P0 f hf hLip hr hπs ht hsucc)).trans
    (Measure.bind_apply hA
      ((infTransitionKernel Pw P0 f hf).measurable.comp
        (measurable_sndMarginal.prodMk measurable_id)).aemeasurable)

/-- Initial state marginal consistency: `stateLawOfJointLaw P₀ = diracProba μ`. -/
theorem stateLawOfJointLaw_zero_eq_dirac {r : ℕ → ℕ}
    {πs : ∀ n : ℕ, HistoryPolicy ↥(empiricalSimplex (r n + 1) 1 X)
      ↥(empiricalSimplex (r n + 1) 1 (U × X))}
    (hπs : ∀ n, IsAdmissiblePolicy (finiteAdmissibleActions (U := U) (r n + 1)) (πs n))
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ))
    {P₀ : ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))}
    (hP₀ : Tendsto (fun n ↦ finiteStateActionLaw Pw P0 f hf (πs n) (μs n) 0) atTop (𝓝 P₀)) :
    stateLawOfJointLaw P₀ = diracProba μ := by
  have : PolishSpace (TauCeti.WassersteinSpace 1 X) := polishSpace_wassersteinSpace_one
  have : T2Space (ProbabilityMeasure (TauCeti.WassersteinSpace 1 X)) := inferInstance
  exact tendsto_nhds_unique
    ((continuous_stateLawOfJointLaw (U := U) (X := X)).continuousAt.tendsto.comp hP₀)
    ((continuous_diracProba.continuousAt.tendsto.comp hμs).congr fun n ↦
      (stateLawOfJointLaw_finiteStateActionLaw_zero Pw P0 f hf (hπs n) (μs n)).symm)

/-- Under stationary deterministic Markov policies `HistoryPolicy.ofMarkov (gN n) (hgN n)` and
`μs n → μ`, any weak limit `P₀` at `t = 0` is `diracProba Θ₀` for some
`Θ₀ ∈ infAdmissibleActions μ`. -/
theorem zero_eq_dirac_of_ofMarkov {r : ℕ → ℕ}
    (gN : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X) → ↥(empiricalSimplex (r n + 1) 1 (U × X)))
    (hgN : ∀ n, Measurable (gN n))
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hgN_mem : ∀ n, gN n (μs n) ∈ finiteAdmissibleActions (U := U) (r n + 1) (μs n))
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ))
    {P₀ : ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))}
    (hP₀ : Tendsto (fun n ↦
        finiteStateActionLaw Pw P0 f hf (HistoryPolicy.ofMarkov (gN n) (hgN n)) (μs n) 0)
      atTop (𝓝 P₀)) :
    ∃ Θ₀ ∈ infAdmissibleActions (U := U) μ, P₀ = diracProba Θ₀ := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have : StandardBorelSpace U := standardBorel_of_polish
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : T2Space (TauCeti.WassersteinSpace 1 X) :=
    T2Space.of_injective_continuous TauCeti.WassersteinSpace.toProbabilityMeasure_injective
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
  have : PolishSpace (TauCeti.WassersteinSpace 1 (U × X)) := polishSpace_wassersteinSpace_one
  have : T2Space (ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))) := inferInstance
  have hlaw_dirac : ∀ n,
      finiteStateActionLaw Pw P0 f hf (HistoryPolicy.ofMarkov (gN n) (hgN n)) (μs n) 0 =
        diracProba (gN n (μs n)).1 := fun n ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    have hcomp : (fun ω : ℕ → ↥(empiricalSimplex (r n + 1) 1 X) ×
          ↥(empiricalSimplex (r n + 1) 1 (U × X)) ↦ (ω 0).2.1) =
        (Subtype.val ∘ Prod.snd) ∘ fun ω ↦ ω 0 := by rfl
    rw [coe_finiteStateActionLaw, hcomp,
      ← Measure.map_map (measurable_subtype_coe.comp measurable_snd) (measurable_pi_apply 0),
      map_eval_zero_policyTrajMeasure, policyInitMeasure_def, HistoryPolicy.ofMarkov_init,
      ProbabilityTheory.Kernel.deterministic_apply (hgN n) (μs n), Measure.dirac_prod_dirac,
      Measure.map_dirac' (measurable_subtype_coe.comp measurable_snd) (μs n, gN n (μs n))]
    rfl
  obtain ⟨Θ₀, -, ψ, hψ_mono, hΘ₀_lim⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (gN n (μs n)).1)
  have hsnd_eq : sndMarginal Θ₀ = μ := tendsto_nhds_unique
    ((continuous_sndMarginal (U := U) (X := X)).continuousAt.tendsto.comp hΘ₀_lim)
    ((hμs.comp hψ_mono.tendsto_atTop).congr fun k ↦
      (mem_finiteAdmissibleActions_iff.1 (hgN_mem (ψ k))).symm)
  exact ⟨Θ₀, mem_infAdmissibleActions_iff.2 hsnd_eq, tendsto_nhds_unique
    ((hP₀.comp hψ_mono.tendsto_atTop).congr fun k ↦ hlaw_dirac (ψ k))
    (continuous_diracProba.continuousAt.tendsto.comp hΘ₀_lim)⟩

end DiagonalAndAccumulation

/-! ### 4. Section 4.2 Theorem 6: Accumulation to Optimal Flows -/

section OptimalFlowAccumulation

variable {X U W W₀ : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
  [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}

/-- **Section 4.2 Theorem 6 (`\label{accu}`, general ACOE-optimal policy form)**: for `r n → ∞`,
admissible `πs n` with uniform $O(1/T)$ finite-horizon ACOE bound, and `μs n → μ` in `W₁`, any weak
accumulation flow `P` of `finiteStateActionLaw` is dynamically consistent, satisfies
`stateLawOfJointLaw (P 0) = diracProba μ`, obeys the $O(1/T)$ Cesàro bound with
`2 * unifRelValBound X Kf Kc`, and achieves `optAverageCost ... μ`. -/
theorem accumulates_to_infOptimalFlow_of_acoe
    (hLip : LipschitzRegularity f c Kf Kc) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {πs : ∀ n : ℕ, HistoryPolicy ↥(empiricalSimplex (r n + 1) 1 X)
      ↥(empiricalSimplex (r n + 1) 1 (U × X))}
    (hπs : ∀ n, IsAdmissiblePolicy (finiteAdmissibleActions (U := U) (r n + 1)) (πs n))
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ))
    (h_acoe : ∀ n (T : ℕ), 0 < T →
      |(T : ℝ)⁻¹ * finiteHorizonCost (finiteTransitionKernel Pw P0 f hf)
            (finiteStageCost (r n + 1) c) (πs n) T (μs n) -
          optAverageCost (finiteAdmissibleActions (U := U) (r n + 1))
            (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) (μs n)| ≤
        2 * unifRelValBound X Kf Kc / (T : ℝ))
    {P : ℕ → ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))}
    (hP : ∀ t : ℕ,
      Tendsto (fun n ↦ finiteStateActionLaw Pw P0 f hf (πs n) (μs n) t) atTop (𝓝 (P t))) :
    (∀ t : ℕ,
      (stateLawOfJointLaw (P (t + 1)) : Measure (TauCeti.WassersteinSpace 1 X)) =
        (P t : Measure (TauCeti.WassersteinSpace 1 (U × X))).bind
          (fun Θ ↦ infTransitionKernel Pw P0 f hf (sndMarginal Θ, Θ))) ∧
    stateLawOfJointLaw (P 0) = diracProba μ ∧
    (∀ T : ℕ, 0 < T →
      |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ Θ, stageCost c (sndMarginal Θ) Θ
            ∂(P t : Measure (TauCeti.WassersteinSpace 1 (U × X))) -
        optAverageCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) μ| ≤
        2 * unifRelValBound X Kf Kc / (T : ℝ)) ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ Θ, stageCost c (sndMarginal Θ) Θ
          ∂(P t : Measure (TauCeti.WassersteinSpace 1 (U × X))))
      atTop (𝓝 (optAverageCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) μ)) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have : StandardBorelSpace U := standardBorel_of_polish
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have h_cesaro_le : ∀ T : ℕ, 0 < T →
      |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ Θ, stageCost c (sndMarginal Θ) Θ
            ∂(P t : Measure (TauCeti.WassersteinSpace 1 (U × X))) -
        optAverageCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) μ| ≤
        2 * unifRelValBound X Kf Kc / (T : ℝ) := by
    intro T hT
    let k_bcf : TauCeti.WassersteinSpace 1 (U × X) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun Θ ↦ stageCost c (sndMarginal Θ) Θ,
        (continuous_stageCost hLip).comp
          ((continuous_sndMarginal (U := U) (X := X)).prodMk continuous_id)⟩
    have h_sum_lim : Tendsto (fun n ↦ (T : ℝ)⁻¹ * finiteHorizonCost
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) (πs n) T (μs n))
        atTop (𝓝 ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ Θ, stageCost c (sndMarginal Θ) Θ
          ∂(P t : Measure (TauCeti.WassersteinSpace 1 (U × X))))) :=
      ((tendsto_finsetSum (Finset.range T) fun t _ ↦
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hP t) k_bcf).const_mul
          (T : ℝ)⁻¹).congr fun n ↦ (congrArg ((T : ℝ)⁻¹ * ·)
        (finiteHorizonCost_eq_sum_integral_finiteStateActionLaw Pw P0 f hf hLip
          (hπs n) T (μs n))).symm
    exact le_of_tendsto
      (h_sum_lim.sub (tendsto_optAverageCost_finite_of_tendsto Pw P0 f hf hLip hr μs μ)).abs
      (Eventually.of_forall fun n ↦ h_acoe n T hT)
  have h_tend_opt : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ Θ, stageCost c (sndMarginal Θ) Θ
          ∂(P t : Measure (TauCeti.WassersteinSpace 1 (U × X))))
      atTop (𝓝 (optAverageCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩)
      ((tendsto_const_nhds (x := 2 * unifRelValBound X Kf Kc)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Real.norm_eq_abs] using h_cesaro_le T hT
  exact ⟨fun t ↦ stateLawOfJointLaw_succ_eq_bind Pw P0 f hf hLip hr hπs (hP t) (hP (t + 1)),
    stateLawOfJointLaw_zero_eq_dirac Pw P0 f hf hπs hμs (hP 0), h_cesaro_le, h_tend_opt⟩

/-- **Section 4.2 Theorem 6 (`\label{accu}`, stationary deterministic Markov form)**:
strengthens `accumulates_to_infOptimalFlow_of_acoe` with `P 0 = diracProba Θ₀` for some
`Θ₀ ∈ infAdmissibleActions μ`. -/
theorem accumulates_to_infOptimalFlow_of_acoe_ofMarkov
    (hLip : LipschitzRegularity f c Kf Kc) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (gN : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X) → ↥(empiricalSimplex (r n + 1) 1 (U × X)))
    (hgN : ∀ n, Measurable (gN n))
    (hgN_adm : ∀ n (ν : ↥(empiricalSimplex (r n + 1) 1 X)),
      gN n ν ∈ finiteAdmissibleActions (U := U) (r n + 1) ν)
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ))
    (h_acoe : ∀ n (T : ℕ), 0 < T →
      |(T : ℝ)⁻¹ * finiteHorizonCost (finiteTransitionKernel Pw P0 f hf)
            (finiteStageCost (r n + 1) c) (HistoryPolicy.ofMarkov (gN n) (hgN n)) T (μs n) -
          optAverageCost (finiteAdmissibleActions (U := U) (r n + 1))
            (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (r n + 1) c) (μs n)| ≤
        2 * unifRelValBound X Kf Kc / (T : ℝ))
    {P : ℕ → ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X))}
    (hP : ∀ t : ℕ, Tendsto (fun n ↦
        finiteStateActionLaw Pw P0 f hf (HistoryPolicy.ofMarkov (gN n) (hgN n)) (μs n) t)
      atTop (𝓝 (P t))) :
    (∀ t : ℕ,
      (stateLawOfJointLaw (P (t + 1)) : Measure (TauCeti.WassersteinSpace 1 X)) =
        (P t : Measure (TauCeti.WassersteinSpace 1 (U × X))).bind
          (fun Θ ↦ infTransitionKernel Pw P0 f hf (sndMarginal Θ, Θ))) ∧
    (∃ Θ₀ ∈ infAdmissibleActions (U := U) μ, P 0 = diracProba Θ₀) ∧
    stateLawOfJointLaw (P 0) = diracProba μ ∧
    (∀ T : ℕ, 0 < T →
      |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ Θ, stageCost c (sndMarginal Θ) Θ
            ∂(P t : Measure (TauCeti.WassersteinSpace 1 (U × X))) -
        optAverageCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) μ| ≤
        2 * unifRelValBound X Kf Kc / (T : ℝ)) ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ Θ, stageCost c (sndMarginal Θ) Θ
          ∂(P t : Measure (TauCeti.WassersteinSpace 1 (U × X))))
      atTop (𝓝 (optAverageCost (infAdmissibleActions (U := U))
        (infTransitionKernel Pw P0 f hf) (stageCost c) μ)) := by
  have hπs : ∀ n, IsAdmissiblePolicy (finiteAdmissibleActions (U := U) (r n + 1))
      (HistoryPolicy.ofMarkov (gN n) (hgN n)) := fun n ↦
    isAdmissiblePolicy_ofMarkov_of_measurableSet (fun ν ↦ (measurable_const.prodMk measurable_id)
      (measurableSet_graph_finiteAdmissibleActions (r n + 1))) (hgN n) (hgN_adm n)
  obtain ⟨h_dyn, h_init, h_ces, h_opt⟩ :=
    accumulates_to_infOptimalFlow_of_acoe Pw P0 f hf hLip hr hπs hμs h_acoe hP
  exact ⟨h_dyn, zero_eq_dirac_of_ofMarkov Pw P0 f hf gN hgN (fun n ↦ hgN_adm n (μs n)) hμs (hP 0),
    h_init, h_ces, h_opt⟩

/-- **Section 4.2 Theorem 6**: for every $\mu \in \mathcal{P}_1(X)$, there exist
empirical approximations $\mu^N \to \mu$ and optimal stationary deterministic Markov policies $g^N$
whose flows $P_t^N$ admit a weakly convergent subsequence to a dynamically consistent optimal
infinite-population flow achieving $K_\infty^*(\mu)$. -/
theorem exists_optimal_policy_accumulates_to_infOptimalFlow
    (hLip : LipschitzRegularity f c Kf Kc) (μ : TauCeti.WassersteinSpace 1 X) :
    ∃ (μs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X))
      (gN : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X) → ↥(empiricalSimplex (n + 1) 1 (U × X)))
      (hgN : ∀ n, Measurable (gN n)) (φ : ℕ → ℕ)
      (P : ℕ → ProbabilityMeasure (TauCeti.WassersteinSpace 1 (U × X)))
      (Θ₀ : TauCeti.WassersteinSpace 1 (U × X)),
      Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ) ∧ StrictMono φ ∧
      (∀ n ν, gN n ν ∈ finiteAdmissibleActions (U := U) (n + 1) ν) ∧
      (∀ n ν, averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c)
          (HistoryPolicy.ofMarkov (gN n) (hgN n)) ν =
        optAverageCost (finiteAdmissibleActions (U := U) (n + 1))
          (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) ν) ∧
      (∀ t : ℕ, Tendsto (fun k ↦ finiteStateActionLaw Pw P0 f hf
          (HistoryPolicy.ofMarkov (gN (φ k)) (hgN (φ k))) (μs (φ k)) t) atTop (𝓝 (P t))) ∧
      (∀ t : ℕ,
        (stateLawOfJointLaw (P (t + 1)) : Measure (TauCeti.WassersteinSpace 1 X)) =
          (P t : Measure (TauCeti.WassersteinSpace 1 (U × X))).bind
            (fun Θ ↦ infTransitionKernel Pw P0 f hf (sndMarginal Θ, Θ))) ∧
      Θ₀ ∈ infAdmissibleActions (U := U) μ ∧ P 0 = diracProba Θ₀ ∧
      stateLawOfJointLaw (P 0) = diracProba μ ∧
      (∀ T : ℕ, 0 < T →
        |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ Θ, stageCost c (sndMarginal Θ) Θ
              ∂(P t : Measure (TauCeti.WassersteinSpace 1 (U × X))) -
          optAverageCost (infAdmissibleActions (U := U))
            (infTransitionKernel Pw P0 f hf) (stageCost c) μ| ≤
          2 * unifRelValBound X Kf Kc / (T : ℝ)) ∧
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ Θ, stageCost c (sndMarginal Θ) Θ
            ∂(P t : Measure (TauCeti.WassersteinSpace 1 (U × X))))
        atTop (𝓝 (optAverageCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) μ)) := by
  have : PolishSpace X := inferInstance
  obtain ⟨μs, hμs⟩ := exists_tendsto_empiricalSimplex_one μ
  choose jN hN gN hgN _ hN_bdd hN_acoe hgN_mem hgN_min _ hjN_opt hjN_avg using
    fun n : ℕ ↦ exists_vanishingDiscount_acoe_finite Pw P0 f hf hLip (n + 1)
  let πs : ∀ n : ℕ, _ := fun n ↦ HistoryPolicy.ofMarkov (gN n) (hgN n)
  obtain ⟨φ, P, hφ_mono, hP⟩ :=
    exists_subseq_tendsto_finiteStateActionLaw Pw P0 f hf (r := id) πs μs
  have h_acoe_bound : ∀ k (T : ℕ), 0 < T →
      |(T : ℝ)⁻¹ * finiteHorizonCost (finiteTransitionKernel Pw P0 f hf)
            (finiteStageCost (φ k + 1) c) (πs (φ k)) T (μs (φ k)) -
          optAverageCost (finiteAdmissibleActions (U := U) (φ k + 1))
            (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (φ k + 1) c) (μs (φ k))| ≤
        2 * unifRelValBound X Kf Kc / (T : ℝ) := by
    intro k T hT
    have : PolishSpace ↥(empiricalSimplex (φ k + 1) 1 X) := polishSpace_empiricalSimplex_one _
    have : PolishSpace ↥(empiricalSimplex (φ k + 1) 1 (U × X)) := polishSpace_empiricalSimplex_one _
    have : BorelSpace ↥(empiricalSimplex (φ k + 1) 1 X) := Subtype.borelSpace _
    have : BorelSpace ↥(empiricalSimplex (φ k + 1) 1 (U × X)) := Subtype.borelSpace _
    have : BorelSpace (↥(empiricalSimplex (φ k + 1) 1 X) ×
        ↥(empiricalSimplex (φ k + 1) 1 (U × X))) := inferInstance
    obtain ⟨Ck, -, hk_bdd⟩ := exists_abs_finiteStageCost_le (φ k + 1) hLip
    have hk_meas : Measurable (Function.uncurry
        (finiteStageCost (U := U) (X := X) (φ k + 1) c)) :=
      ((continuous_finiteStageCost (φ k + 1) hLip).congr fun ⟨_, _⟩ ↦ rfl).measurable
    have hs := acoe_finiteHorizon_sandwich
      (measurableSet_graph_finiteAdmissibleActions (φ k + 1))
      (finiteTransitionKernel Pw P0 f hf) hk_meas hk_bdd (hN (φ k)).continuous.measurable
      (hN_bdd (φ k)) (hN_acoe (φ k)) (hgN (φ k)) (hgN_mem (φ k)) (hgN_min (φ k)) hT (μs (φ k))
    rw [hjN_opt (φ k) (μs (φ k)), ← div_eq_inv_mul]
    exact abs_le.2 ⟨hs.1.trans hs.2.1, hs.2.2⟩
  obtain ⟨h_dyn, ⟨Θ₀, hΘ₀_mem, hP0⟩, h_init, h_ces, h_opt⟩ :=
    accumulates_to_infOptimalFlow_of_acoe_ofMarkov Pw P0 f hf hLip hφ_mono.tendsto_atTop
      (fun k ↦ gN (φ k)) (fun k ↦ hgN (φ k)) (fun k ↦ hgN_mem (φ k))
      (hμs.comp hφ_mono.tendsto_atTop) h_acoe_bound hP
  exact ⟨μs, gN, hgN, φ, P, Θ₀, hμs, hφ_mono, hgN_mem, fun n ν ↦ by rw [hjN_avg n ν, hjN_opt n ν],
    hP, h_dyn, hΘ₀_mem, hP0, h_init, h_ces, h_opt⟩

end OptimalFlowAccumulation

end Papers.arxiv_2309_11744
