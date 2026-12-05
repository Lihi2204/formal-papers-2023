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
public import Papers.arxiv_2309_11744.TeamMDPEquivalence

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Symmetric Policy Disintegration and Uniform Empirical $W_1$ Concentration

This module bridges the infinite-population optimal policy and its finite-population symmetric
agent-level realization for Section 4.3 of Bayraktar and Kara
(`arXiv:2309.11744`, SICON 2024, DOI `10.1137/23m1603649`) under standard Lean axioms:

1. **Kernel disintegration (`exists_symDisintKernel_of_measurable`, `exists_symDiscountedKernel`)**:
   Every Borel measurable selector $g : \mathcal{P}_1(X) \to \mathcal{P}_1(U \times X)$ with
   $g(\mu) \in U(\mu)$ disintegrates as $g(\mu)(du, dx) = \gamma(du \mid \mu, x)\,\mu(dx)$ via
   `ProbabilityTheory.Kernel.condKernel`. In particular, for $0 \le \beta < 1$, an optimal
   $\beta$-discounted infinite-population selector `gβ` admits such a Markov kernel `γ`.
2. **Exact empirical expectation and stage-cost identities**:
   `integral_symEmpPolicyKernel_eq`, `integral_finiteStageCost_symEmpPolicyKernel_eq`, and
   `integral_teamStageCost_symTeamKernel_eq`.
3. **Uniform $L^1$-$W_1$ concentration (`tendstoUniformly_integral_dist_symEmpPolicyKernel`)**:
   Combining Popoviciu's variance bound, independence across agents (`variance_sum_pi`),
   Arzelà–Ascoli compactness of $1$-Lipschitz potentials vanishing at a base point, and
   Kantorovich–Rubinstein duality yields
   $\sup_{\mu^N \in \mathcal{P}_N(X)} \mathbb{E}[W_1(\Theta^N, g(\mu^N))] \to 0$ as $N \to \infty$.
4. **Symmetric team-vs-MDP trajectory equivalence**:
   `map_policyTrajMeasure_symTeamKernel`, `finiteHorizonCost_symTeamKernel`,
   `discountedCost_symTeamKernel`, and `averageCost_symTeamKernel`.

## Source correspondence

- Section 4.3 (`\label{sym_pol_sec}`, symmetric disintegration
  $g_\beta(\mu^N) = \gamma \otimes \mu^N$):
  `exists_symDisintKernel_of_measurable`, `exists_symDiscountedKernel`,
  `integral_finiteStageCost_symEmpPolicyKernel_eq`,
  `tendstoUniformly_integral_dist_symEmpPolicyKernel`, `discountedCost_symTeamKernel`, and
  `averageCost_symTeamKernel`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section Helpers

private abbrev EmpS' (N : ℕ) [NeZero N] (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] := ↥(empiricalSimplex N 1 X)

private abbrev EmpJ' (N : ℕ) [NeZero N] (X U : Type*) [MetricSpace X] [MeasurableSpace X]
    [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace (U × X)] :=
  ↥(empiricalSimplex N 1 (U × X))

private lemma empBorelOne (N : ℕ) [NeZero N] {Y : Type*} [MetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] : BorelSpace ↥(empiricalSimplex N 1 Y) :=
  have : BorelSpace (TauCeti.WassersteinSpace 1 Y) := borelSpace_wassersteinSpace_one
  Subtype.borelSpace _

private lemma isProbabilityMeasure_of_coe' {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) : IsProbabilityMeasure (μ : Measure α) :=
  inferInstance

private lemma integral_empiricalMeasureToWassersteinSpace_eq {N : ℕ} [NeZero N] {Y : Type*}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (y : Fin N → Y) (ψ : Y → ℝ) :
    ∫ z, ψ z ∂(((empiricalMeasureToWassersteinSpace 1 y : ProbabilityMeasure Y) : Measure Y)) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ψ (y i) := by
  have : T1Space Y := inferInstance
  have : MeasurableSingletonClass Y := inferInstance
  have hNtop : ((N : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne N))
  rw [coe_empiricalMeasureToWassersteinSpace,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable ψ (((N : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (y i)) := fun i _ ↦
    (integrable_dirac (eNorm_lt_top)).smul_measure hNtop
  rw [integral_finsetSum_measure hint]
  simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]
  rw [← Finset.mul_sum]

private lemma integrable_bcf_measure {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (φ : Y →ᵇ ℝ) :
    Integrable φ μ :=
  Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
    (Eventually.of_forall fun y ↦ φ.norm_coe_le_norm y)

end Helpers

/-! ### 1. Disintegration of Admissible Infinite-Population Policies -/

section Disintegration

variable {X U : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]

/-- **Kernel disintegration**: every Borel measurable selector
`g : P₁(X) → P₁(U × X)` satisfying `g μ ∈ infAdmissibleActions μ` admits a Markov kernel
`γ : Kernel (P₁(X) × X) U` disintegrating `g μ` as `γ (μ, ·) ⊗ μ` for bounded continuous test
functions `φ : U × X →ᵇ ℝ`. -/
theorem exists_symDisintKernel_of_measurable
    {g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    (hg : Measurable g) (hg_mem : ∀ μ, g μ ∈ infAdmissibleActions (U := U) μ) :
    ∃ (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U),
      ProbabilityTheory.IsMarkovKernel γ ∧
      ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
        ∫ z : U × X, φ z ∂((g μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
          ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
            ∂((μ : ProbabilityMeasure X) : Measure X) := by
  have : StandardBorelSpace U := standardBorel_of_polish
  let κ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X) (X × U) :=
    { toFun := fun μ ↦ (((g μ : ProbabilityMeasure (U × X)) : Measure (U × X))).map Prod.swap
      measurable' := (Measure.measurable_map _ measurable_swap).comp
        ((measurable_subtype_coe.comp
          TauCeti.WassersteinSpace.measurable_toProbabilityMeasure).comp hg) }
  have hκ_mk : IsMarkovKernel κ := ⟨fun μ ↦ by
    have : IsProbabilityMeasure ((g μ : ProbabilityMeasure (U × X)) : Measure (U × X)) :=
      isProbabilityMeasure_of_coe' _
    exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance⟩
  have hκ_apply : ∀ μ, κ μ =
      (((g μ : ProbabilityMeasure (U × X)) : Measure (U × X))).map Prod.swap := fun _ ↦ rfl
  have hκ_fst : ∀ μ, κ.fst μ = ((μ : ProbabilityMeasure X) : Measure X) := fun μ ↦ by
    rw [Kernel.fst_apply, hκ_apply μ, Measure.map_map measurable_fst measurable_swap]
    have hsnd : (Prod.fst ∘ Prod.swap : U × X → X) = Prod.snd := rfl
    rw [hsnd, ← ProbabilityMeasure.toMeasure_map, ← coe_sndMarginal (g μ),
      mem_infAdmissibleActions_iff.1 (hg_mem μ)]
  refine ⟨κ.condKernel, inferInstance, fun μ φ ↦ ?_⟩
  have h_int : Integrable (fun p : X × U ↦ φ p.swap) (κ μ) := by
    have : IsProbabilityMeasure (κ μ) := hκ_mk.isProbabilityMeasure μ
    exact Integrable.of_bound
      ((φ.continuous.comp continuous_swap).measurable.aestronglyMeasurable) ‖φ‖
      (Eventually.of_forall fun p ↦ φ.norm_coe_le_norm p.swap)
  have h_dis := ProbabilityTheory.integral_condKernel (κ := κ) μ h_int
  rw [hκ_fst μ] at h_dis
  have h_rhs : ∫ p : X × U, φ p.swap ∂(κ μ) =
      ∫ z : U × X, φ z ∂((g μ : ProbabilityMeasure (U × X)) : Measure (U × X)) := by
    rw [hκ_apply μ]
    exact integral_map measurable_swap.aemeasurable
      (φ.continuous.comp continuous_swap).measurable.aestronglyMeasurable
  exact h_rhs.symm.trans h_dis.symm

/-- **Optimal $\beta$-discounted symmetric policy disintegration**: for `0 ≤ β < 1` under
`LipschitzRegularity`, there exist an optimal Borel measurable selector
`gβ : P₁(X) → P₁(U × X)` and a Markov kernel `γ : Kernel (P₁(X) × X) U` disintegrating `gβ μ`
as `γ (μ, ·) ⊗ μ`. -/
theorem exists_symDiscountedKernel {W W₀ : Type*} [MeasurableSpace W] (Pw : Measure W)
    [IsProbabilityMeasure Pw] [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ (gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X))
      (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U),
      Measurable gβ ∧ ProbabilityTheory.IsMarkovKernel γ ∧
      (∀ μ, gβ μ ∈ infAdmissibleActions (U := U) μ) ∧
      (∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
        stageCost c μ (gβ μ) +
          β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
            (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
            ∂infTransitionKernel Pw P0 f hf (μ, gβ μ)) ∧
      (∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
        ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
          ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
            ∂((μ : ProbabilityMeasure X) : Measure X)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have hk_cont : Continuous (Function.uncurry (stageCost (U := U) (X := X) c)) :=
    (continuous_stageCost hLip).congr fun ⟨_, _⟩ ↦ rfl
  obtain ⟨gβ, hgβ, hgβ_mem, hgβ_min⟩ := exists_measurable_selector_optDiscountedBCF
    (infAdmissibleActions (U := U)) (infTransitionKernel Pw P0 f hf) (stageCost c) hk_cont
    (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv)
    isContinuousCorrespondence_infAdmissibleActions hβ₀ hβ₁
  obtain ⟨γ, hγ_mk, hγ_dis⟩ := exists_symDisintKernel_of_measurable hgβ hgβ_mem
  have hopt_eq : ∀ ν,
      optDiscountedCost (infAdmissibleActions (U := U)) (infTransitionKernel Pw P0 f hf)
          (stageCost c) β ν =
        optDiscountedBCF (infAdmissibleActions (U := U)) (infTransitionKernel Pw P0 f hf)
          (stageCost c) hk_cont
          (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv)
          isContinuousCorrespondence_infAdmissibleActions β ν := fun ν ↦
    optDiscountedCost_eq_optDiscountedBCF isContinuousCorrespondence_infAdmissibleActions
      measurableSet_graph_infAdmissibleActions (infTransitionKernel Pw P0 f hf) hk_cont
      (fun _ hv ↦ continuous_integral_infTransitionKernel Pw P0 hf hLip hv) hβ₀ hβ₁ ν
  refine ⟨gβ, γ, hgβ, hγ_mk, hgβ_mem, fun μ ↦ ?_, hγ_dis⟩
  simpa only [← hopt_eq] using hgβ_min μ

end Disintegration

/-! ### 2. Exact Empirical Expectation and Stage-Cost Identities -/

section StageCostIdentity

variable {X U : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Exact one-step linear expectation identity under `symEmpPolicyKernel`:
$\mathbb{E}_{\mu^N}[\int \varphi\,d\Theta^N] = \int \varphi\,dg(\mu^N)$ for every
`φ : U × X →ᵇ ℝ`. -/
theorem integral_symEmpPolicyKernel_eq {N : ℕ} [NeZero N]
    {g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    {γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U}
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((g μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (μN : ↥(empiricalSimplex N 1 X)) (φ : U × X →ᵇ ℝ) :
    ∫ ΘN : ↥(empiricalSimplex N 1 (U × X)),
        (∫ z : U × X, φ z ∂((ΘN.1 : ProbabilityMeasure (U × X)) : Measure (U × X)))
        ∂(symEmpPolicyKernel N γ μN) =
      ∫ z : U × X, φ z ∂((g μN.1 : ProbabilityMeasure (U × X)) : Measure (U × X)) := by
  have : BorelSpace (U × X) := inferInstance
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := empBorelOne N
  have hcont_int : Continuous (fun ΘN : ↥(empiricalSimplex N 1 (U × X)) ↦
      ∫ z : U × X, φ z ∂((ΘN.1 : ProbabilityMeasure (U × X)) : Measure (U × X))) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).comp
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp continuous_subtype_val)
  let x := empiricalRep N μN
  have hmap_meas : Measurable (empJointMap (U := U) N x) := measurable_empJointMap N x
  rw [← symEmpPolicyKernel_apply_eq_of_realizes N γ
      (empiricalMeasureToWassersteinSpace_empiricalRep N μN),
    integral_map hmap_meas.aemeasurable hcont_int.measurable.aestronglyMeasurable]
  simp_rw [coe_empJointMap,
    fun u : Fin N → U ↦ integral_empiricalMeasureToWassersteinSpace_eq (fun i ↦ (u i, x i)) φ]
  have hsym : symTeamKernel N γ x = Measure.pi fun i : Fin N ↦ γ (μN.1, x i) := by
    rw [symTeamKernel_apply, empiricalMeasureToWassersteinSpace_empiricalRep N μN]
  have h_pi_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun u : Fin N → U ↦ φ (u i, x i)) (Measure.pi fun j ↦ γ (μN.1, x j)) :=
    fun i _ ↦ Integrable.of_bound
      ((φ.continuous.comp ((continuous_apply i).prodMk continuous_const)).measurable
        |>.aestronglyMeasurable) ‖φ‖ (Eventually.of_forall fun u ↦ φ.norm_coe_le_norm (u i, x i))
  have h_eval : ∀ i : Fin N,
      ∫ u : Fin N → U, φ (u i, x i) ∂(Measure.pi fun j ↦ γ (μN.1, x j)) =
        ∫ u_i : U, φ (u_i, x i) ∂(γ (μN.1, x i)) := fun i ↦ by
    have hmp := measurePreserving_eval (fun j : Fin N ↦ γ (μN.1, x j)) i
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
      ((φ.continuous.comp (continuous_id.prodMk continuous_const)).measurable
        |>.aestronglyMeasurable)]
  rw [hsym, integral_const_mul, integral_finsetSum Finset.univ h_pi_int]
  simp_rw [h_eval]
  rw [← integral_empiricalMeasureToWassersteinSpace_eq x
      (fun y : X ↦ ∫ u : U, φ (u, y) ∂(γ (μN.1, y))),
    empiricalMeasureToWassersteinSpace_empiricalRep N μN, ← hγ_dis μN.1 φ]

/-- Exact stage-cost expectation identity:
$\int k^N(\mu^N, \Theta^N)\,\mathrm{symEmpPolicyKernel}_N(\gamma)(\mu^N)(d\Theta^N) =
k(\mu^N, g(\mu^N))$. -/
theorem integral_finiteStageCost_symEmpPolicyKernel_eq {N : ℕ} [NeZero N]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Continuous (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    {γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U}
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((g μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (μN : ↥(empiricalSimplex N 1 X)) :
    ∫ ΘN : ↥(empiricalSimplex N 1 (U × X)), finiteStageCost N c μN ΘN
        ∂(symEmpPolicyKernel N γ μN) =
      stageCost c μN.1 (g μN.1) := by
  let φ : U × X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z : U × X ↦ c z.2 z.1 μN.1,
      hc.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))⟩
  have hcost_eq : (fun ΘN : ↥(empiricalSimplex N 1 (U × X)) ↦ finiteStageCost N c μN ΘN) =
      fun ΘN ↦ ∫ z : U × X, φ z ∂((ΘN.1 : ProbabilityMeasure (U × X)) : Measure (U × X)) :=
    funext fun ΘN ↦ by simp only [finiteStageCost_apply, stageCost_apply]; rfl
  have hinf_eq : stageCost c μN.1 (g μN.1) =
      ∫ z : U × X, φ z ∂((g μN.1 : ProbabilityMeasure (U × X)) : Measure (U × X)) := by
    simp only [stageCost_apply]; rfl
  rw [hcost_eq, hinf_eq]
  exact integral_symEmpPolicyKernel_eq hγ_dis μN φ

/-- Exact agent-level stage-cost expectation identity for `symTeamKernel N γ`. -/
theorem integral_teamStageCost_symTeamKernel_eq {N : ℕ} [NeZero N]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Continuous (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    {γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U}
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((g μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (x : Fin N → X) :
    ∫ u : Fin N → U, teamStageCost N c x u ∂(symTeamKernel N γ x) =
      stageCost c (empStateMap N x).1 (g (empStateMap N x).1) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := empBorelOne N
  let φ : U × X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z : U × X ↦ c z.2 z.1 (empStateMap N x).1,
      hc.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))⟩
  have hcost_eq : (fun u : Fin N → U ↦ teamStageCost N c x u) = fun u ↦
      finiteStageCost N c (empStateMap N x) (empJointMap N x u) :=
    funext fun u ↦ teamStageCost_eq_finiteStageCost N c x u
  have hcont_int : Continuous (fun ΘN : ↥(empiricalSimplex N 1 (U × X)) ↦
      ∫ z : U × X, φ z ∂((ΘN.1 : ProbabilityMeasure (U × X)) : Measure (U × X))) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).comp
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp continuous_subtype_val)
  have hcont_cost : Continuous (fun ΘN : ↥(empiricalSimplex N 1 (U × X)) ↦
      finiteStageCost N c (empStateMap N x) ΘN) := by
    refine hcont_int.congr fun ΘN ↦ ?_
    simp only [finiteStageCost_apply, stageCost_apply]; rfl
  rw [hcost_eq, ← integral_map (measurable_empJointMap N x).aemeasurable
      hcont_cost.measurable.aestronglyMeasurable,
    symEmpPolicyKernel_apply_eq_of_realizes N γ (coe_empStateMap N x).symm]
  exact integral_finiteStageCost_symEmpPolicyKernel_eq hc hγ_dis (empStateMap N x)

end StageCostIdentity

/-! ### 3. Uniform Empirical $L^1$-$W_1$ Concentration -/

section UniformConcentration

private lemma am_gm_abs_le {t a : ℝ} (ht : 0 < t) : |a| ≤ t / 2 + a ^ 2 / (2 * t) := by
  have hsq : 0 ≤ (t - |a|) ^ 2 := sq_nonneg _
  have h2t : 0 < 2 * t := by positivity
  have hid : t / 2 + a ^ 2 / (2 * t) - |a| = (t - |a|) ^ 2 / (2 * t) := by
    have hsqa : |a| ^ 2 = a ^ 2 := sq_abs a
    field_simp [h2t.ne']
    linarith [hsqa]
  linarith [div_nonneg hsq h2t.le]

private lemma variance_empMean_le {N : ℕ} [NeZero N] {X U : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    {γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U}
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((g μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    (μN : ↥(empiricalSimplex N 1 X)) (ψ : U × X →ᵇ ℝ)
    {D : ℝ} (hD : ∀ z : U × X, ψ z ∈ Set.Icc (-D) D) :
    ∫ ΘN : ↥(empiricalSimplex N 1 (U × X)),
        (∫ z, ψ z ∂((ΘN.1 : ProbabilityMeasure (U × X)) : Measure (U × X)) -
          ∫ z, ψ z ∂((g μN.1 : ProbabilityMeasure (U × X)) : Measure (U × X))) ^ 2
        ∂(symEmpPolicyKernel N γ μN) ≤ D ^ 2 / (N : ℝ) := by
  have : BorelSpace (U × X) := inferInstance
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := empBorelOne N
  let x := empiricalRep N μN
  let ν : Fin N → Measure U := fun i ↦ γ (μN.1, x i)
  let P : Measure (Fin N → U) := Measure.pi ν
  let f_emp : (Fin N → U) → ℝ := fun u ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ψ (u i, x i)
  let F_ker : ↥(empiricalSimplex N 1 (U × X)) → ℝ := fun ΘN ↦
    (∫ z, ψ z ∂((ΘN.1 : ProbabilityMeasure (U × X)) : Measure (U × X)) -
      ∫ z, ψ z ∂((g μN.1 : ProbabilityMeasure (U × X)) : Measure (U × X))) ^ 2
  have hF_cont : Continuous F_ker :=
    (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ).comp
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp continuous_subtype_val)).sub
        continuous_const).pow 2
  have hmap_meas : Measurable (empJointMap (U := U) N x) := measurable_empJointMap N x
  have hsym : symTeamKernel N γ x = P := by
    rw [symTeamKernel_apply, empiricalMeasureToWassersteinSpace_empiricalRep N μN]
  have hcont_int : Continuous (fun ΘN : ↥(empiricalSimplex N 1 (U × X)) ↦
      ∫ z : U × X, ψ z ∂((ΘN.1 : ProbabilityMeasure (U × X)) : Measure (U × X))) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ).comp
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp continuous_subtype_val)
  have hmean : ∫ u : Fin N → U, f_emp u ∂P =
      ∫ z, ψ z ∂((g μN.1 : ProbabilityMeasure (U × X)) : Measure (U × X)) := by
    have heq : ∫ ΘN, (∫ z, ψ z ∂((ΘN.1 : ProbabilityMeasure (U × X)) : Measure (U × X)))
          ∂(symEmpPolicyKernel N γ μN) = ∫ u : Fin N → U, f_emp u ∂P := by
      rw [← symEmpPolicyKernel_apply_eq_of_realizes N γ
          (empiricalMeasureToWassersteinSpace_empiricalRep N μN),
        integral_map hmap_meas.aemeasurable hcont_int.measurable.aestronglyMeasurable, hsym]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [coe_empJointMap]
      exact integral_empiricalMeasureToWassersteinSpace_eq (fun i ↦ (u i, x i)) ψ
    exact heq.symm.trans (integral_symEmpPolicyKernel_eq hγ_dis μN ψ)
  have hf_meas : Measurable f_emp := Measurable.const_mul
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (ψ.continuous.comp ((continuous_apply i).prodMk continuous_const)).measurable) _
  have h_eq_var : ∫ ΘN, F_ker ΘN ∂(symEmpPolicyKernel N γ μN) = variance f_emp P := by
    rw [← symEmpPolicyKernel_apply_eq_of_realizes N γ
        (empiricalMeasureToWassersteinSpace_empiricalRep N μN),
      integral_map hmap_meas.aemeasurable hF_cont.measurable.aestronglyMeasurable, hsym,
      variance_eq_integral hf_meas.aemeasurable, hmean]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [F_ker, f_emp]
    rw [coe_empJointMap, integral_empiricalMeasureToWassersteinSpace_eq (fun i ↦ (u i, x i)) ψ]
  rw [h_eq_var]
  have h_mul : variance f_emp P =
      (N : ℝ)⁻¹ ^ 2 * variance (fun u : Fin N → U ↦ ∑ i : Fin N, ψ (u i, x i)) P := by
    simpa only [f_emp] using
      variance_const_mul (N : ℝ)⁻¹ (fun u : Fin N → U ↦ ∑ i, ψ (u i, x i)) P
  have hmemLp : ∀ i : Fin N, MemLp (fun u : U ↦ ψ (u, x i)) 2 (ν i) := fun i ↦ by
    have hcont_i : Continuous (fun u : U ↦ ψ (u, x i)) :=
      ψ.continuous.comp (continuous_id.prodMk continuous_const)
    exact MemLp.of_bound hcont_i.measurable.aestronglyMeasurable ‖ψ‖
      (Eventually.of_forall fun u ↦ ψ.norm_coe_le_norm (u, x i))
  have hvar_sum : variance (fun u : Fin N → U ↦ ∑ i : Fin N, ψ (u i, x i)) P =
      ∑ i : Fin N, variance (fun u : U ↦ ψ (u, x i)) (ν i) := by
    have h_eq_sum : (fun u : Fin N → U ↦ ∑ i : Fin N, ψ (u i, x i)) =
        ∑ i : Fin N, fun u : Fin N → U ↦ ψ (u i, x i) := by
      funext u; simp only [Finset.sum_apply]
    rw [h_eq_sum]
    exact @ProbabilityTheory.variance_sum_pi (Fin N) _ (fun _ ↦ U) _ ν
      (fun i ↦ inferInstance) (fun i u ↦ ψ (u, x i)) hmemLp
  have hvar_i : ∀ i : Fin N, variance (fun u : U ↦ ψ (u, x i)) (ν i) ≤ D ^ 2 := fun i ↦ by
    have hcont_i : Continuous (fun u : U ↦ ψ (u, x i)) :=
      ψ.continuous.comp (continuous_id.prodMk continuous_const)
    refine (variance_le_sq_of_bounded (Eventually.of_forall fun u ↦ hD (u, x i))
      hcont_i.measurable.aemeasurable).trans_eq ?_
    ring
  rw [h_mul, hvar_sum]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  calc (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, variance (fun u : U ↦ ψ (u, x i)) (ν i)
      ≤ (N : ℝ)⁻¹ ^ 2 * ∑ _i : Fin N, D ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hvar_i i) (sq_nonneg _)
    _ = (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * D ^ 2) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = D ^ 2 / (N : ℝ) := by field_simp [hNpos.ne']

/-- **Uniform $L^1$-$W_1$ concentration of `symEmpPolicyKernel`**: for any disintegrated policy
`(g, γ)` satisfying `hγ_dis`, $\sup_{\mu^N \in \mathcal{P}_N(X)}
\int W_1(\Theta^N, g(\mu^N))\,\mathrm{symEmpPolicyKernel}_N(\gamma)(\mu^N)(d\Theta^N) \to 0$ as
$N \to \infty$. -/
theorem tendstoUniformly_integral_dist_symEmpPolicyKernel {X U : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    {g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
    {γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U}
    [ProbabilityTheory.IsMarkovKernel γ]
    (hγ_dis : ∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
      ∫ z : U × X, φ z ∂((g μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
        ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
          ∂((μ : ProbabilityMeasure X) : Measure X))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (μN : ↥(empiricalSimplex (n + 1) 1 X)),
      ∫ ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X)), dist ΘN.1 (g μN.1)
          ∂(symEmpPolicyKernel (n + 1) γ μN) < ε := by
  have : BorelSpace (U × X) := inferInstance
  have : PolishSpace (U × X) := inferInstance
  have : StandardBorelSpace (U × X) := standardBorel_of_polish
  let y₀ : U × X := Classical.arbitrary (U × X)
  let D : ℝ := Metric.diam (Set.univ : Set (U × X))
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  let S : Set (U × X →ᵇ ℝ) := {φ : U × X →ᵇ ℝ | LipschitzWith 1 φ ∧ φ y₀ = 0}
  have hS_bdd : ∀ φ ∈ S, ∀ z : U × X, φ z ∈ Set.Icc (-D) D := fun φ hφ z ↦ by
    rw [Set.mem_Icc, ← abs_le, ← sub_zero (φ z), ← Real.dist_eq, ← hφ.2]
    calc dist (φ z) (φ y₀) ≤ (1 : ℝ≥0) * dist z y₀ := hφ.1.dist_le_mul z y₀
      _ = dist z y₀ := by simp
      _ ≤ D := Metric.dist_le_diam_of_mem isCompact_univ.isBounded
          (Set.mem_univ z) (Set.mem_univ y₀)
  have hS_comp : IsCompact (closure S) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-D) D) isCompact_Icc S
      (fun φ z hφ ↦ hS_bdd φ hφ z) ?_
    refine Metric.equicontinuous_of_continuity_modulus id tendsto_id _ ?_
    rintro z₁ z₂ ⟨φ, hφ⟩
    simpa using hφ.1.dist_le_mul z₁ z₂
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hS_comp (by positivity : 0 < ε / 4)
  let F_fin : Finset (U × X →ᵇ ℝ) := hF_fin.toFinset
  have hW1_cover : ∀ Θ₁ Θ₂ : TauCeti.WassersteinSpace 1 (U × X),
      dist Θ₁ Θ₂ ≤
        (∑ ψ ∈ F_fin, |∫ z, ψ z ∂((Θ₁ : ProbabilityMeasure (U × X)) : Measure (U × X)) -
          ∫ z, ψ z ∂((Θ₂ : ProbabilityMeasure (U × X)) : Measure (U × X))|) + ε / 2 := by
    intro Θ₁ Θ₂
    let m₁ : Measure (U × X) := ((Θ₁ : ProbabilityMeasure (U × X)) : Measure (U × X))
    let m₂ : Measure (U × X) := ((Θ₂ : ProbabilityMeasure (U × X)) : Measure (U × X))
    have : IsProbabilityMeasure m₁ := isProbabilityMeasure_of_coe' _
    have : IsProbabilityMeasure m₂ := isProbabilityMeasure_of_coe' _
    have hfin : edist Θ₁ Θ₂ ≠ ∞ := by
      rw [TauCeti.WassersteinSpace.edist_def]
      exact TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist Θ₁ Θ₂
    have hed : edist Θ₁ Θ₂ ≤ ENNReal.ofReal
        ((∑ ψ ∈ F_fin, |∫ z, ψ z ∂m₁ - ∫ z, ψ z ∂m₂|) + ε / 2) := by
      rw [TauCeti.WassersteinSpace.edist_def,
        TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero Θ₁.hasFiniteMoment
          Θ₂.hasFiniteMoment y₀]
      refine iSup_le fun f ↦ iSup_le fun hf_lip ↦ iSup_le fun hf_zero ↦ ENNReal.ofReal_le_ofReal ?_
      let f_bcf : U × X →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨f, hf_lip.continuous⟩
      have hf_mem : f_bcf ∈ S := ⟨hf_lip, hf_zero⟩
      obtain ⟨ψ, hψ_F, hψ_ball⟩ := Set.mem_iUnion₂.1 (hF_cov hf_mem)
      have hψ_fin : ψ ∈ F_fin := hF_fin.mem_toFinset.2 hψ_F
      have hf_int₁ : Integrable f_bcf m₁ := integrable_bcf_measure m₁ f_bcf
      have hf_int₂ : Integrable f_bcf m₂ := integrable_bcf_measure m₂ f_bcf
      have hψ_int₁ : Integrable ψ m₁ := integrable_bcf_measure m₁ ψ
      have hψ_int₂ : Integrable ψ m₂ := integrable_bcf_measure m₂ ψ
      have hdiff1 : |∫ z, f_bcf z ∂m₁ - ∫ z, ψ z ∂m₁| ≤ ε / 4 := by
        rw [← integral_sub hf_int₁ hψ_int₁]
        exact abs_integral_le_of_bound m₁ fun z ↦
          ((BoundedContinuousFunction.dist_coe_le_dist z).trans_lt (Metric.mem_ball.1 hψ_ball)).le
      have hdiff2 : |∫ z, ψ z ∂m₂ - ∫ z, f_bcf z ∂m₂| ≤ ε / 4 := by
        rw [← integral_sub hψ_int₂ hf_int₂]
        exact abs_integral_le_of_bound m₂ fun z ↦ by
          rw [← Real.dist_eq, dist_comm]
          exact ((BoundedContinuousFunction.dist_coe_le_dist z).trans_lt
            (Metric.mem_ball.1 hψ_ball)).le
      have hψ_le : |∫ z, ψ z ∂m₁ - ∫ z, ψ z ∂m₂| ≤
          ∑ ψ' ∈ F_fin, |∫ z, ψ' z ∂m₁ - ∫ z, ψ' z ∂m₂| :=
        Finset.single_le_sum (f := fun ψ' ↦ |∫ z, ψ' z ∂m₁ - ∫ z, ψ' z ∂m₂|)
          (fun _ _ ↦ abs_nonneg _) hψ_fin
      have hsplit : ∫ z, f z ∂m₁ - ∫ z, f z ∂m₂ =
          (∫ z, f_bcf z ∂m₁ - ∫ z, ψ z ∂m₁) + (∫ z, ψ z ∂m₁ - ∫ z, ψ z ∂m₂) +
            (∫ z, ψ z ∂m₂ - ∫ z, f_bcf z ∂m₂) := by
        change ∫ z, f_bcf z ∂m₁ - ∫ z, f_bcf z ∂m₂ = _; ring
      calc ∫ z, f z ∂m₁ - ∫ z, f z ∂m₂
          ≤ |∫ z, f z ∂m₁ - ∫ z, f z ∂m₂| := le_abs_self _
        _ ≤ |∫ z, f_bcf z ∂m₁ - ∫ z, ψ z ∂m₁| + |∫ z, ψ z ∂m₁ - ∫ z, ψ z ∂m₂| +
              |∫ z, ψ z ∂m₂ - ∫ z, f_bcf z ∂m₂| := by
            rw [hsplit]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (∑ ψ' ∈ F_fin, |∫ z, ψ' z ∂m₁ - ∫ z, ψ' z ∂m₂|) + ε / 2 := by linarith
    rw [dist_edist]
    exact ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)) hed
  let t : ℝ := ε / (2 * ((F_fin.card : ℝ) + 1))
  have ht_pos : 0 < t := by positivity
  have ht_sum : (F_fin.card : ℝ) * (t / 2) < ε / 4 := by
    have hden : 0 < (F_fin.card : ℝ) + 1 := by positivity
    calc (F_fin.card : ℝ) * (t / 2)
        = (F_fin.card : ℝ) / ((F_fin.card : ℝ) + 1) * (ε / 4) := by
          dsimp only [t]; field_simp [hden.ne']; ring
      _ < 1 * (ε / 4) := mul_lt_mul_of_pos_right ((div_lt_one hden).2 (by linarith)) (by positivity)
      _ = ε / 4 := one_mul _
  have h_tend_tail : Tendsto (fun n : ℕ ↦ (F_fin.card : ℝ) * (D ^ 2 / (2 * (n + 1 : ℝ) * t)))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ ((F_fin.card : ℝ) * D ^ 2 / (2 * t)) / (n + 1 : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    refine hdiv.congr fun n ↦ by field_simp [ht_pos.ne']
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h_tend_tail.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < ε / 4)))
  refine ⟨N₀, fun n hn μN ↦ ?_⟩
  have htail_lt : (F_fin.card : ℝ) * (D ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) * t)) < ε / 4 := by
    simpa [Nat.cast_add, Nat.cast_one] using hN₀ n hn
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : BorelSpace ↥(empiricalSimplex (n + 1) 1 (U × X)) := empBorelOne (n + 1)
  let P_ker : Measure ↥(empiricalSimplex (n + 1) 1 (U × X)) := symEmpPolicyKernel (n + 1) γ μN
  let diff_fn : (U × X →ᵇ ℝ) → ↥(empiricalSimplex (n + 1) 1 (U × X)) → ℝ := fun ψ ΘN ↦
    |∫ z, ψ z ∂((ΘN.1 : ProbabilityMeasure (U × X)) : Measure (U × X)) -
      ∫ z, ψ z ∂((g μN.1 : ProbabilityMeasure (U × X)) : Measure (U × X))|
  have hdiff_cont : ∀ ψ : U × X →ᵇ ℝ, Continuous (diff_fn ψ) := fun ψ ↦
    (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ).comp
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp continuous_subtype_val)).sub
        continuous_const).abs
  have hdiff_bdd : ∀ (ψ : U × X →ᵇ ℝ) (ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X))),
      |diff_fn ψ ΘN| ≤ 2 * ‖ψ‖ := fun ψ ΘN ↦ by
    rw [abs_abs]
    refine (abs_sub _ _).trans ?_
    have hm₁ := abs_integral_le_of_bound ((ΘN.1 : ProbabilityMeasure (U × X)) : Measure _)
      fun z ↦ by simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm z
    have hm₂ := abs_integral_le_of_bound ((g μN.1 : ProbabilityMeasure (U × X)) : Measure _)
      fun z ↦ by simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm z
    linarith
  have hdiff_int : ∀ ψ : U × X →ᵇ ℝ, Integrable (diff_fn ψ) P_ker := fun ψ ↦
    Integrable.of_bound (hdiff_cont ψ).measurable.aestronglyMeasurable (2 * ‖ψ‖)
      (Eventually.of_forall fun ΘN ↦ by simpa [Real.norm_eq_abs] using hdiff_bdd ψ ΘN)
  let DW : ℝ := Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 (U × X)))
  have hdist_cont : Continuous (fun ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X)) ↦
      dist ΘN.1 (g μN.1)) := continuous_subtype_val.dist continuous_const
  have hdist_int : Integrable (fun ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X)) ↦
      dist ΘN.1 (g μN.1)) P_ker :=
    Integrable.of_bound hdist_cont.measurable.aestronglyMeasurable DW
      (Eventually.of_forall fun ΘN ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
        exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded
          (Set.mem_univ ΘN.1) (Set.mem_univ (g μN.1)))
  have hsum_int : Integrable (fun ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X)) ↦
      (∑ ψ ∈ F_fin, diff_fn ψ ΘN) + ε / 2) P_ker :=
    (integrable_finsetSum F_fin fun ψ _ ↦ hdiff_int ψ).add (integrable_const _)
  have h_le_sum : ∫ ΘN, dist ΘN.1 (g μN.1) ∂P_ker ≤
      (∑ ψ ∈ F_fin, ∫ ΘN, diff_fn ψ ΘN ∂P_ker) + ε / 2 := by
    refine (integral_mono hdist_int hsum_int fun ΘN ↦ hW1_cover ΘN.1 (g μN.1)).trans_eq ?_
    rw [integral_add (integrable_finsetSum F_fin fun ψ _ ↦ hdiff_int ψ) (integrable_const _),
      integral_finsetSum F_fin fun ψ _ ↦ hdiff_int ψ, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have h_psi_le : ∀ ψ ∈ F_fin,
      ∫ ΘN, diff_fn ψ ΘN ∂P_ker ≤ t / 2 + D ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) * t) := by
    intro ψ hψ
    have hψ_S : ψ ∈ S := hF_sub (hF_fin.mem_toFinset.1 hψ)
    have hvar := variance_empMean_le hγ_dis μN ψ (hS_bdd ψ hψ_S)
    have hsq_cont : Continuous (fun ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X)) ↦
        (diff_fn ψ ΘN) ^ 2) := (hdiff_cont ψ).pow 2
    have hsq_int : Integrable (fun ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X)) ↦
        (diff_fn ψ ΘN) ^ 2) P_ker :=
      Integrable.of_bound hsq_cont.measurable.aestronglyMeasurable ((2 * ‖ψ‖) ^ 2)
        (Eventually.of_forall fun ΘN ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |diff_fn ψ ΘN| ≤ 2 * ‖ψ‖ := by
            simpa only [abs_abs] using hdiff_bdd ψ ΘN
          exact sq_le_sq.2 (h1.trans (le_abs_self _)))
    have h_int_le := integral_mono (hdiff_int ψ) ((integrable_const (t / 2)).add
      (hsq_int.div_const (2 * t))) fun ΘN ↦ by
        have ham := am_gm_abs_le ht_pos (a := ∫ z, ψ z ∂((ΘN.1 : ProbabilityMeasure (U × X)) :
          Measure (U × X)) - ∫ z, ψ z ∂((g μN.1 : ProbabilityMeasure (U × X)) : Measure (U × X)))
        simpa only [diff_fn, Pi.add_apply, sq_abs] using ham
    change ∫ ΘN, diff_fn ψ ΘN ∂P_ker ≤
      ∫ ΘN, (t / 2 + diff_fn ψ ΘN ^ 2 / (2 * t)) ∂P_ker at h_int_le
    rw [integral_add (integrable_const _) (hsq_int.div_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_div] at h_int_le
    have hvar' : ∫ ΘN, (diff_fn ψ ΘN) ^ 2 ∂P_ker ≤ D ^ 2 / ((n + 1 : ℕ) : ℝ) := by
      simpa only [diff_fn, sq_abs] using hvar
    have hdiv_le : (∫ ΘN, (diff_fn ψ ΘN) ^ 2 ∂P_ker) / (2 * t) ≤
        D ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) * t) :=
      (div_le_div_of_nonneg_right hvar' (by positivity)).trans_eq (by ring)
    linarith
  calc ∫ ΘN, dist ΘN.1 (g μN.1) ∂P_ker
      ≤ (∑ ψ ∈ F_fin, ∫ ΘN, diff_fn ψ ΘN ∂P_ker) + ε / 2 := h_le_sum
    _ ≤ (∑ _ψ ∈ F_fin, (t / 2 + D ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) * t))) + ε / 2 :=
        add_le_add (Finset.sum_le_sum fun ψ hψ ↦ h_psi_le ψ hψ) le_rfl
    _ = (F_fin.card : ℝ) * (t / 2) +
          (F_fin.card : ℝ) * (D ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) * t)) + ε / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ < ε / 4 + ε / 4 + ε / 2 := by linarith
    _ = ε := by ring

end UniformConcentration

/-! ### 4. Symmetric Team-vs-MDP Trajectory and Cost Equivalence -/

section SymmetricEquivalence

private abbrev symProjPair (N : ℕ) [NeZero N] {X U : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology X] (p : (Fin N → X) × (Fin N → U)) : EmpS' N X × EmpJ' N X U :=
  (empStateMap N p.1, empJointMap N p.1 p.2)

private lemma measurable_symProjPair (N : ℕ) [NeZero N] {X U : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology X] : Measurable (symProjPair (X := X) (U := U) N) :=
  ((measurable_empStateMap N).comp measurable_fst).prodMk (measurable_empJointMap_uncurry N)

private abbrev symTrajMap (N : ℕ) [NeZero N] {X U : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology X] (ω : ℕ → (Fin N → X) × (Fin N → U)) (t : ℕ) :
    EmpS' N X × EmpJ' N X U :=
  symProjPair N (ω t)

private lemma measurable_symTrajMap (N : ℕ) [NeZero N] {X U : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology X] : Measurable (symTrajMap (X := X) (U := U) N) :=
  measurable_pi_iff.2 fun t ↦ (measurable_symProjPair N).comp (measurable_pi_apply t)

private abbrev symProjLe (N : ℕ) [NeZero N] {X U : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology X] (k : ℕ) (h : Finset.Iic k → (Fin N → X) × (Fin N → U))
    (t : Finset.Iic k) : EmpS' N X × EmpJ' N X U :=
  symProjPair N (h t)

private lemma measurable_symProjLe (N : ℕ) [NeZero N] {X U : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology X] (k : ℕ) : Measurable (symProjLe (X := X) (U := U) N k) :=
  measurable_pi_iff.2 fun t ↦ (measurable_symProjPair N).comp (measurable_pi_apply t)

private lemma eq_of_map_frestrictLe_eq' {Y : Type*} [MeasurableSpace Y] {μ ν : Measure (ℕ → Y)}
    [IsProbabilityMeasure ν] (h : ∀ n, μ.map (Preorder.frestrictLe n) =
      ν.map (Preorder.frestrictLe n)) : μ = ν :=
  ((isProjectiveLimit_nat_iff (fun _ _ hJI ↦ (Measure.map_map (Finset.measurable_restrict₂ hJI)
    (Finset.measurable_restrict _)).symm) μ).2 h).unique fun _ ↦ rfl

private def consLe' {Y : Type*} (n : ℕ) (p : (Finset.Iic n → Y) × Y) : Finset.Iic (n + 1) → Y :=
  fun i ↦ if hi : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.2 hi⟩ else p.2

private lemma measurable_consLe' {Y : Type*} [MeasurableSpace Y] (n : ℕ) :
    Measurable (consLe' (Y := Y) n) := measurable_pi_iff.2 fun i ↦ by
  dsimp only [consLe']; split_ifs
  exacts [(measurable_pi_apply _).comp measurable_fst, measurable_snd]

private lemma map_frestrictLe_zero' {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℕ → Y)) :
    μ.map (Preorder.frestrictLe (π := fun _ ↦ Y) 0) =
      (μ.map (fun ω ↦ ω 0)).map (fun (y : Y) (_ : Finset.Iic 0) ↦ y) := by
  have he : Measurable (fun (y : Y) (_ : Finset.Iic 0) ↦ y) :=
    measurable_pi_iff.2 fun _ ↦ measurable_id
  symm; rw [Measure.map_map he (measurable_pi_apply 0)]; congr 1; funext ω ⟨i, hi⟩
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hi); rfl

private lemma map_frestrictLe_succ' {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℕ → Y)) (k : ℕ) :
    μ.map (Preorder.frestrictLe (π := fun _ ↦ Y) (k + 1)) =
      (μ.map (fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1)))).map (consLe' k) := by
  rw [Measure.map_map (measurable_consLe' k) ((Preorder.measurable_frestrictLe k).prodMk
    (measurable_pi_apply (k + 1)))]; congr 1; funext ω ⟨i, hi⟩
  simp only [Function.comp_apply, Preorder.frestrictLe_apply, consLe']; split_ifs with h
  exacts [rfl, by obtain rfl : i = k + 1 := Nat.le_antisymm (Finset.mem_Iic.1 hi) (by omega); rfl]

private lemma map_compProd_eq_compProd' {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁]
    [SFinite μ₂] (κ₁ : Kernel α γ) (κ₂ : Kernel β δ) [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂]
    {φ : α → β} {ψ : γ → δ} (hφ : Measurable φ) (hψ : Measurable ψ) (hμ : μ₁.map φ = μ₂)
    (hκ : ∀ a, (κ₁ a).map ψ = κ₂ (φ a)) : (μ₁ ⊗ₘ κ₁).map (Prod.map φ ψ) = μ₂ ⊗ₘ κ₂ := by
  ext T hT; rw [Measure.map_apply (hφ.prodMap hψ) hT, Measure.compProd_apply ((hφ.prodMap hψ) hT),
    Measure.compProd_apply hT, ← hμ, lintegral_map (Kernel.measurable_kernel_prodMk_left hT) hφ]
  exact lintegral_congr fun a ↦ by rw [show Prod.mk a ⁻¹' (Prod.map φ ψ ⁻¹' T) = ψ ⁻¹'
    (Prod.mk (φ a) ⁻¹' T) from rfl, ← Measure.map_apply hψ (measurable_prodMk_left hT), hκ a]

private lemma map_frestrictLe_policyTrajMeasure' {Z A : Type*} [MeasurableSpace Z]
    [MeasurableSpace A] (η : Kernel (Z × A) Z) [IsMarkovKernel η] (π : HistoryPolicy Z A)
    (z₀ : Z) (k : ℕ) : (policyTrajMeasure η π z₀).map (Preorder.frestrictLe k) ⊗ₘ
      policyStepKernel η π k = (policyTrajMeasure η π z₀).map (fun ω ↦
        (Preorder.frestrictLe k ω, ω (k + 1))) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ ↦ Z × A)
    (μ₀ := policyInitMeasure π z₀) (κ := policyStepKernel η π) (a := k)
  rwa [← policyTrajMeasure_def] at h

variable {N : ℕ} [NeZero N] {X U W W₀ : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] [MeasurableSpace W₀] (Pw : Measure W) [IsProbabilityMeasure Pw]
  (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))

/-- **Trajectory pushforward equivalence for symmetric kernels**: pushing the `N`-agent vector
trajectory law under `symTeamKernel N γ` forward along `(x_t, u_t) ↦ (empStateMap N x_t,
empJointMap N x_t u_t)` equals the finite-population MDP trajectory law under
`symEmpPolicyKernel N γ`. -/
theorem map_policyTrajMeasure_symTeamKernel
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (x₀ : Fin N → X) :
    (policyTrajMeasure (vectorKernel Pw P0 f hf) (HistoryPolicy.ofKernel (symTeamKernel N γ)) x₀
        ).map (fun ω t ↦ (empStateMap N (ω t).1, empJointMap N (ω t).1 (ω t).2)) =
      policyTrajMeasure (finiteTransitionKernel Pw P0 f hf)
        (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)) (empStateMap N x₀) := by
  let P_team := policyTrajMeasure (vectorKernel Pw P0 f hf)
    (HistoryPolicy.ofKernel (symTeamKernel N γ)) x₀
  let P_mdp := policyTrajMeasure (finiteTransitionKernel Pw P0 f hf)
    (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)) (empStateMap N x₀)
  refine eq_of_map_frestrictLe_eq' (Nat.rec ?_ fun k ih ↦ ?_)
  · rw [map_frestrictLe_zero', map_frestrictLe_zero' P_mdp]
    have h0 : (P_team.map (symTrajMap N)).map (fun ω ↦ ω 0) = P_mdp.map (fun ω ↦ ω 0) := by
      rw [Measure.map_map (measurable_pi_apply 0) (measurable_symTrajMap N),
        show (fun ω ↦ ω 0) ∘ symTrajMap N = symProjPair N ∘ (fun ω ↦ ω 0) from rfl,
        ← Measure.map_map (measurable_symProjPair N) (measurable_pi_apply 0),
        map_eval_zero_policyTrajMeasure, map_eval_zero_policyTrajMeasure,
        policyInitMeasure_def, policyInitMeasure_def, HistoryPolicy.ofKernel_init,
        HistoryPolicy.ofKernel_init, Measure.dirac_prod, Measure.dirac_prod,
        Measure.map_map (measurable_symProjPair N) measurable_prodMk_left,
        ← symEmpPolicyKernel_apply_eq_of_realizes N γ (coe_empStateMap N x₀).symm,
        Measure.map_map measurable_prodMk_left (measurable_empJointMap N x₀)]
      rfl
    rw [h0]
  · rw [map_frestrictLe_succ', map_frestrictLe_succ' P_mdp k]
    have hs : (P_team.map (symTrajMap N)).map (fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))) =
        P_mdp.map (fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))) := by
      rw [Measure.map_map ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1)))
          (measurable_symTrajMap N),
        show (fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))) ∘ symTrajMap N =
          Prod.map (symProjLe N k) (symProjPair N) ∘
            (fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))) from rfl,
        ← Measure.map_map ((measurable_symProjLe N k).prodMap (measurable_symProjPair N))
          ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))),
        ← map_frestrictLe_policyTrajMeasure' (vectorKernel Pw P0 f hf)
          (HistoryPolicy.ofKernel (symTeamKernel N γ)) x₀ k,
        ← map_frestrictLe_policyTrajMeasure' (finiteTransitionKernel Pw P0 f hf)
          (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)) (empStateMap N x₀) k]
      refine map_compProd_eq_compProd' _ _ (measurable_symProjLe N k) (measurable_symProjPair N)
        (by rw [← ih, Measure.map_map (Preorder.measurable_frestrictLe k) (measurable_symTrajMap N),
            Measure.map_map (measurable_symProjLe N k) (Preorder.measurable_frestrictLe k)]; rfl)
        fun h ↦ ?_
      ext S hS
      rw [Measure.map_apply (measurable_symProjPair N) hS, policyStepKernel_def,
        policyStepKernel_def, Kernel.compProd_apply ((measurable_symProjPair N) hS),
        Kernel.compProd_apply hS, Kernel.comap_apply, Kernel.comap_apply]
      have hker (x' : Fin N → X) :
          ((HistoryPolicy.ofKernel (symTeamKernel N γ)).step k (h, x'))
            (Prod.mk x' ⁻¹' (symProjPair N ⁻¹' S)) =
          ((HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)).step k
            (symProjLe N k h, empStateMap N x')) (Prod.mk (empStateMap N x') ⁻¹' S) := by
        simp only [HistoryPolicy.ofKernel_step, Kernel.comap_apply]
        rw [← symEmpPolicyKernel_apply_eq_of_realizes N γ (coe_empStateMap N x').symm,
          Measure.map_apply (measurable_empJointMap N x') (measurable_prodMk_left hS)]
        rfl
      simp_rw [hker]
      let last := h ⟨k, Finset.mem_Iic.2 le_rfl⟩
      rw [show symProjLe N k h ⟨k, Finset.mem_Iic.2 le_rfl⟩ =
          (empStateMap N last.1, empJointMap N last.1 last.2) from rfl,
        ← finiteTransitionKernel_map_eq Pw P0 f hf last.1 last.2]
      exact (lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := ((HistoryPolicy.ofKernel
        (symEmpPolicyKernel N γ)).step k).comap (Prod.mk (symProjLe N k h))
          (measurable_const.prodMk measurable_id)) hS) (measurable_empStateMap N)).symm
    rw [hs]

private lemma integral_sym_stageCost_eq
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ]
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    (x₀ : Fin N → X) (t : ℕ) :
    ∫ ω, teamStageCost N c (ω t).1 (ω t).2 ∂(policyTrajMeasure (vectorKernel Pw P0 f hf)
        (HistoryPolicy.ofKernel (symTeamKernel N γ)) x₀) =
      ∫ ω, finiteStageCost N c (ω t).1 (ω t).2 ∂(policyTrajMeasure
        (finiteTransitionKernel Pw P0 f hf) (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ))
          (empStateMap N x₀)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have hcost : Measurable (Function.uncurry (finiteStageCost (U := U) (X := X) N c)) := by
    rw [show Function.uncurry (finiteStageCost (U := U) (X := X) N c) = fun p ↦ (N : ℝ)⁻¹ *
        ∑ i : Fin N, c (empiricalRep N p.2 i).2 (empiricalRep N p.2 i).1 p.1.1 by
      funext ⟨μ', Θ⟩; rw [Function.uncurry_apply_pair, finiteStageCost_apply,
        ← empiricalMeasureToWassersteinSpace_empiricalRep N Θ]
      exact stageCost_empiricalMeasure c μ'.1 (fun i ↦ (empiricalRep N Θ i).1) _]
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
    have hi : Measurable (fun p : EmpS' N X × EmpJ' N X U ↦ empiricalRep N p.2 i) :=
      (measurable_pi_apply i).comp ((measurable_empiricalRep (Y := U × X) N).comp measurable_snd)
    exact hc.comp ((measurable_snd.comp hi).prodMk ((measurable_fst.comp hi).prodMk
      (measurable_subtype_coe.comp measurable_fst)))
  have hcost_t : Measurable (fun ω : ℕ → EmpS' N X × EmpJ' N X U ↦
      finiteStageCost N c (ω t).1 (ω t).2) := hcost.comp (measurable_pi_apply t)
  rw [← map_policyTrajMeasure_symTeamKernel Pw P0 f hf γ x₀,
    integral_map (measurable_symTrajMap N).aemeasurable hcost_t.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    teamStageCost_eq_finiteStageCost N c (ω t).1 (ω t).2)

/-- Exact finite-horizon cost equality between `symTeamKernel N γ` and `symEmpPolicyKernel N γ`. -/
theorem finiteHorizonCost_symTeamKernel
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (T : ℕ) (x₀ : Fin N → X) :
    finiteHorizonCost (vectorKernel Pw P0 f hf) (teamStageCost N c)
        (HistoryPolicy.ofKernel (symTeamKernel N γ)) T x₀ =
      finiteHorizonCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)) T (empStateMap N x₀) := by
  rw [finiteHorizonCost_def, finiteHorizonCost_def]
  exact Finset.sum_congr rfl fun t _ ↦ integral_sym_stageCost_eq Pw P0 f hf γ hc x₀ t

/-- Exact discounted cost equality between `symTeamKernel N γ` and `symEmpPolicyKernel N γ`. -/
theorem discountedCost_symTeamKernel
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (β : ℝ) (x₀ : Fin N → X) :
    discountedCost (vectorKernel Pw P0 f hf) (teamStageCost N c)
        (HistoryPolicy.ofKernel (symTeamKernel N γ)) β x₀ =
      discountedCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)) β (empStateMap N x₀) := by
  rw [discountedCost_def, discountedCost_def]
  exact tsum_congr fun t ↦ congrArg (β ^ t * ·) (integral_sym_stageCost_eq Pw P0 f hf γ hc x₀ t)

/-- Exact average cost equality between `symTeamKernel N γ` and `symEmpPolicyKernel N γ`. -/
theorem averageCost_symTeamKernel
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (x₀ : Fin N → X) :
    averageCost (vectorKernel Pw P0 f hf) (teamStageCost N c)
        (HistoryPolicy.ofKernel (symTeamKernel N γ)) x₀ =
      averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)) (empStateMap N x₀) := by
  simp only [averageCost_def, finiteHorizonCost_symTeamKernel Pw P0 f hf hc γ]

end SymmetricEquivalence

end Papers.arxiv_2309_11744
