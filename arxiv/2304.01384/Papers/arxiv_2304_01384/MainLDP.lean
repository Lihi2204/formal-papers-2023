module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.AuxiliaryAndRemarks
public import Papers.arxiv_2304_01384.ControlledCostConvergence
public import Papers.arxiv_2304_01384.Examples
public import TauCeti.Probability.LargeDeviations.Contraction

/-!
# Main Large Deviation Principles and Example Corollaries (Theorem 2.3, Example 2.5, Section 8)

This module synthesizes the Laplace upper bound (`LaplaceUpperBoundTheorem`), rate-function
compactness (`LevelSetCompactness`), and Laplace lower bound (`ControlledCostConvergence`) to
establish **Theorem 2.3** and its concrete applications in Budhiraja–
Waterbury–Zoubouloglou, *Large deviations for empirical measures of self-interacting Markov chains*
(`arXiv:2304.01384`).

## Main results

- **Theorem 2.3 (`\label{thm:ldp1}`, Section 2)**:
  - `simc_ldp_upperBound`: large deviation upper bound under Assumption 2.1 (`IsKernelLipschitz G`
    and `IsCompatibleAdjacency G A`) with good rate function `simcRate G hG A`.
  - `simc_ldp`, `simc_ldp_add_one`: full large deviation principle (`TauCeti.Probability.HasLDP`)
    on `ProbabilityMeasure S` at speeds `n⁻¹` and `(n + 1)⁻¹` under Assumption 2.2
    (`IsRegularSelfInteractingModel G A x₀ P X`).
  - `simc_laplacePrinciple`, `simc_laplacePrinciple_add_one`: full Laplace principle
    (`ProbabilityTheory.HasLaplacePrinciple`) at speeds `n⁻¹` and `(n + 1)⁻¹`.
- **Example 2.5 (`\label{ex:qsd}`, Section 2)**:
  - `example25_qsd_ldp`: LDP for Aldous–Flannery–Palacios quasi-stationary empirical measures.
- **Section 8 Examples 1–5**:
  - `example1_markov_ldp`: Donsker–Varadhan LDP for irreducible Markov chains with `staticRate`.
  - `example2_polyaUrn_ldp`: LDP for generalized Pólya urn chains.
  - `example3_stateIndepUrn_ldp`: LDP for state-independent reinforced urn chains.
  - `example4_genQsd_ldp`, `example4_personalizedPageRank_ldp`: LDPs for generalized QSD chains and
    Personalized PageRank chains.
  - `example5_edgeReinforced_edge_ldp`, `example5_edgeReinforced_vertex_ldp`: LDPs for the
    edge-reinforced random walk on directed edges and (via the contraction principle
    `TauCeti.Probability.HasLDP.map` and `edgeFirstVertexMap`) on vertices.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

/-! ### 1. Main Theorem 2.3 (Large Deviation Upper Bound, Full LDP, and Laplace Principle) -/

section MainTheorem23

variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- **Theorem 2.3 (Upper Bound, Assumption 2.1)**: under Lipschitz regularity `IsKernelLipschitz G`
and compatible adjacency `IsCompatibleAdjacency G A`, `simcRate G hG A` is a good rate function and
the empirical measures satisfy the closed-set LDP upper bound at speed `n⁻¹`. -/
theorem simc_ldp_upperBound {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} (hG : ∀ m, IsStochasticMatrix (G m))
    (hLip : IsKernelLipschitz G) {A : Matrix S S ℝ} (hA : IsCompatibleAdjacency G A)
    {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain G x₀ P X) :
    IsGoodRateFunction (simcRate G hG A) ∧
      ∀ F : Set (ProbabilityMeasure S), IsClosed F →
        limsup (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) *
          ENNReal.log (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n) F)) atTop ≤
          -((⨅ m ∈ F, simcRate G hG A m : ℝ≥0∞) : EReal) := by
  let _ : PseudoMetricSpace (ProbabilityMeasure S) :=
    (probSimplexHomeomorph S).isInducing.comapPseudoMetricSpace
  have hgood : IsGoodRateFunction (simcRate G hG A) := isGoodRateFunction_simcRate hG hLip A
  have hup := hasLaplaceUpperBound_simc hG hLip hA hX
  refine ⟨hgood, fun F hF ↦ ?_⟩
  have hε_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < (n : ℝ≥0)⁻¹ :=
    (eventually_ge_atTop 1).mono fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hμ_univ : ∀ᶠ n : ℕ in atTop,
      P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n) Set.univ ≤ 1 :=
    Eventually.of_forall fun n ↦ by
      have _ : IsProbabilityMeasure (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_empiricalMeasure n fun i _ ↦ hX.measurable_step i).aemeasurable).mpr
          inferInstance
      exact prob_le_one
  exact hup.limsup_mul_log_closed_le hε_pos hμ_univ hgood hF

/-- **Theorem 2.3 (`\label{thm:ldp1}`, speed `n⁻¹`)**: under Assumption 2.2
(`IsRegularSelfInteractingModel G A x₀ P X`), the empirical measures
$L^{n+1} = \frac{1}{n+1} \sum_{i=0}^n \delta_{X_i}$ satisfy the full large deviation principle on
$\mathcal{P}(S)$ with good rate function `simcRate G hreg.1 A` at speed `n⁻¹`. -/
theorem simc_ldp [Nonempty S] {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hreg : IsRegularSelfInteractingModel G A x₀ P X) :
    IsGoodRateFunction (simcRate G hreg.1 A) ∧
      HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hreg.1 A) := by
  let _ : PseudoMetricSpace (ProbabilityMeasure S) :=
    (probSimplexHomeomorph S).isInducing.comapPseudoMetricSpace
  have hLipG : IsKernelLipschitz G := ⟨Fintype.card S, hreg.2.2.1.hasKernelLipschitz_card hreg.1⟩
  have hgood : IsGoodRateFunction (simcRate G hreg.1 A) :=
    isGoodRateFunction_simcRate hreg.1 hLipG A
  have hup := hasLaplaceUpperBound_simc hreg.1 hLipG hreg.2.2.2.1.2.2.1 hreg.2.1
  have hlow := hasLaplaceLowerBound_simc hreg
  have hε_tend : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hε_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < (n : ℝ≥0)⁻¹ :=
    (eventually_ge_atTop 1).mono fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hμ_univ : ∀ᶠ n : ℕ in atTop,
      P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n) Set.univ ≤ 1 :=
    Eventually.of_forall fun n ↦ by
      have _ : IsProbabilityMeasure (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_empiricalMeasure n fun i _ ↦ hreg.2.1.measurable_step i).aemeasurable).mpr
          inferInstance
      exact prob_le_one
  exact ⟨hgood, hasLDP_of_hasLaplaceUpperBound_of_hasLipschitzLaplaceLowerBound
    hε_tend hε_pos hμ_univ hgood hup hlow.hasLipschitzLaplaceLowerBound⟩

/-- **Theorem 2.3 (`\label{thm:ldp1}`, speed `(n + 1)⁻¹`)**: equivalent speed-shifted LDP matching
the normalization denominator $n + 1$ of $L^{n+1}$. -/
theorem simc_ldp_add_one [Nonempty S] {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hreg : IsRegularSelfInteractingModel G A x₀ P X) :
    IsGoodRateFunction (simcRate G hreg.1 A) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hreg.1 A) :=
  ⟨(simc_ldp hreg).1,
    (hasLDP_inv_iff_add_one_inv
      (μ := fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n))
      (I := simcRate G hreg.1 A)).mp (simc_ldp hreg).2⟩

/-- **Theorem 2.3 (Laplace Principle, speed `n⁻¹`)**: `L^{n+1}` satisfies `HasLaplacePrinciple`
with good rate function `simcRate G hreg.1 A` under Assumption 2.2. -/
theorem simc_laplacePrinciple [Nonempty S] {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hreg : IsRegularSelfInteractingModel G A x₀ P X) :
    HasLaplacePrinciple atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hreg.1 A) := by
  have hε_tend : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hε_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < (n : ℝ≥0)⁻¹ :=
    (eventually_ge_atTop 1).mono fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr hn)
  have _ : ∀ n : ℕ, IsProbabilityMeasure (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff
      (measurable_empiricalMeasure n fun i _ ↦ hreg.2.1.measurable_step i).aemeasurable).mpr
      inferInstance
  exact hasLaplacePrinciple_prob_of_hasLDP hε_tend hε_pos (simc_ldp hreg).2

/-- **Theorem 2.3 (Laplace Principle, speed `(n + 1)⁻¹`)**: `L^{n+1}` satisfies
`HasLaplacePrinciple` with good rate function `simcRate G hreg.1 A` at speed `(n + 1)⁻¹`. -/
theorem simc_laplacePrinciple_add_one [Nonempty S] {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hreg : IsRegularSelfInteractingModel G A x₀ P X) :
    HasLaplacePrinciple atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) (simcRate G hreg.1 A) := by
  have hε1_tend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hε1_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ :=
    Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity)
  have _ : ∀ n : ℕ, IsProbabilityMeasure (P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n)) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff
      (measurable_empiricalMeasure n fun i _ ↦ hreg.2.1.measurable_step i).aemeasurable).mpr
      inferInstance
  exact hasLaplacePrinciple_prob_of_hasLDP hε1_tend hε1_pos (simc_ldp_add_one hreg).2

end MainTheorem23

/-! ### 2. Example 2.5 and Section 8 Example LDPs -/

section ExamplesLDP

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- **Example 2.5 (`\label{ex:qsd}`, Section 2)**: large deviation principle for the empirical
measures of the Aldous–Flannery–Palacios quasi-stationary distribution SIMC `qsdSimcKernel P` when
`subKernel P` is irreducible. -/
theorem example25_qsd_ldp {Ω : Type*} [MeasurableSpace Ω]
    {P : Matrix (Option S) (Option S) ℝ} (hP : IsStochasticMatrix P)
    (hirr : (subKernel P).IsIrreducible) {x₀ : S} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → S} (hX : IsSelfInteractingChain (qsdSimcKernel P) x₀ μ X) :
    let hG := isStochasticMatrix_qsdSimcKernel hP
    IsGoodRateFunction (simcRate (qsdSimcKernel P) hG (qsdAdjacency P)) ∧
      HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ μ.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n))
        (simcRate (qsdSimcKernel P) hG (qsdAdjacency P)) :=
  simc_ldp (isRegularSelfInteractingModel_qsdSimcKernel hP hirr hX)

/-- **Section 8, Example 1**: classical Donsker–Varadhan LDP for an
irreducible finite-state Markov chain with transition matrix `P₀`, recovering the static rate
function `staticRate (constSimcKernel P₀)`. -/
theorem example1_markov_ldp {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Matrix S S ℝ} (hP₀ : IsStochasticMatrix P₀) (hirr : P₀.IsIrreducible) {x₀ : S}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (constSimcKernel P₀) x₀ P X) :
    let hG : ∀ _m, IsStochasticMatrix (constSimcKernel P₀ _m) := fun _ ↦ hP₀
    IsGoodRateFunction (staticRate (constSimcKernel P₀) hG) ∧
      HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n))
        (staticRate (constSimcKernel P₀) hG) := by
  have hreg := isRegularSelfInteractingModel_constSimcKernel hP₀ hirr hX
  have hldp := simc_ldp hreg
  have hrate : simcRate (constSimcKernel P₀) hreg.1 (matrixPosAdjacency P₀) =
      staticRate (constSimcKernel P₀) (fun _ ↦ hP₀) :=
    funext (simcRate_constSimcKernel_eq_staticRate hP₀)
  rwa [hrate] at hldp

/-- **Section 8, Example 2**: large deviation principle for the empirical
measures of a generalized Pólya urn self-interacting chain `polyaUrnKernel M`. -/
theorem example2_polyaUrn_ldp {Ω : Type*} [MeasurableSpace Ω]
    {A : Matrix S S ℝ} (hA_adj : IsAdjacencyMatrix A) (hA_irr : A.IsIrreducible)
    {M : S → Matrix S S ℝ} (hM : ∀ z, IsStochasticMatrix (M z))
    (hsupp : ∀ z x y, 0 < M z x y ↔ (x, y) ∈ posSupport A) {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (polyaUrnKernel M) x₀ P X) :
    let hG := isStochasticMatrix_polyaUrnKernel hM
    IsGoodRateFunction (simcRate (polyaUrnKernel M) hG A) ∧
      HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n))
        (simcRate (polyaUrnKernel M) hG A) :=
  simc_ldp (isRegularSelfInteractingModel_polyaUrnKernel hA_adj hA_irr hM hsupp hX)

/-- **Section 8, Example 3**: large deviation principle for the
empirical measures of a state-independent reinforced urn chain `stateIndepUrnKernel M` when `M` is
irreducible. -/
theorem example3_stateIndepUrn_ldp {Ω : Type*} [MeasurableSpace Ω]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (hirr : M.IsIrreducible) {x₀ : S}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (stateIndepUrnKernel M) x₀ P X) :
    let hG := isStochasticMatrix_stateIndepUrnKernel hM
    IsGoodRateFunction (simcRate (stateIndepUrnKernel M) hG (allOnesAdjacency S)) ∧
      HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n))
        (simcRate (stateIndepUrnKernel M) hG (allOnesAdjacency S)) :=
  simc_ldp (isRegularSelfInteractingModel_stateIndepUrnKernel hM hirr hX)

/-- **Section 8, Example 4a**: large deviation principle for the
generalized QSD self-interacting Markov chain `genQsdKernel P M`. -/
theorem example4_genQsd_ldp {Ω : Type*} [MeasurableSpace Ω]
    {P : Matrix (Option S) (Option S) ℝ} (hP : IsStochasticMatrix P)
    (hirrP : (subKernel P).IsIrreducible) {M : S → Matrix S S ℝ}
    (hM : ∀ x, IsStochasticMatrix (M x)) (hirrM : ∀ x, (M x).IsIrreducible) {x₀ : S}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (genQsdKernel P M) x₀ μ X) :
    let hG := isStochasticMatrix_genQsdKernel hP hM
    IsGoodRateFunction (simcRate (genQsdKernel P M) hG (qsdAdjacency P)) ∧
      HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ μ.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n))
        (simcRate (genQsdKernel P M) hG (qsdAdjacency P)) :=
  simc_ldp (isRegularSelfInteractingModel_genQsdKernel hP hirrP hM hirrM hX)

/-- **Section 8, Example 4b (`\label{subsec:gen_qsd}`, Personalized PageRank)**: large deviation
principle for the Personalized PageRank SIMC `personalizedPageRankKernel V_links α θ q M`. -/
theorem example4_personalizedPageRank_ldp {Ω : Type*} [MeasurableSpace Ω]
    {V_links : Matrix S S ℝ} (hV_nn : ∀ x y, 0 ≤ V_links x y)
    (hdeg : ∀ x, 0 < webOutDegree V_links x) {α : S → ℝ} (hα : ∀ x, 0 < α x ∧ α x < 1)
    {θ : ℝ} (hθ : 0 < θ ∧ θ ≤ 1) {q : ProbabilityMeasure S} (hq : IsStrictlyPositiveProb q)
    {M : S → Matrix S S ℝ} (hM : ∀ x, IsStochasticMatrix (M x))
    (hirrM : ∀ x, (M x).IsIrreducible) {x₀ : S} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (personalizedPageRankKernel V_links α θ q M) x₀ μ X) :
    let hG : ∀ m, IsStochasticMatrix (personalizedPageRankKernel V_links α θ q M m) := fun m ↦ by
      rw [personalizedPageRankKernel_eq_genQsdKernel]
      exact isStochasticMatrix_genQsdKernel (isStochasticMatrix_pprOptionMatrix hV_nn hdeg hα hθ q)
        hM m
    IsGoodRateFunction (simcRate (personalizedPageRankKernel V_links α θ q M) hG
        (allOnesAdjacency S)) ∧
      HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ μ.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n))
        (simcRate (personalizedPageRankKernel V_links α θ q M) hG (allOnesAdjacency S)) :=
  simc_ldp
    (isRegularSelfInteractingModel_personalizedPageRankKernel hV_nn hdeg hα hθ hq hM hirrM hX)

/-- **Section 8, Example 5a (`\label{subsec:errw}`, directed-edge empirical measure)**: LDP for the
empirical measures of the directed-edge process $Z_n = (X_n, X_{n+1})$ of an edge-reinforced
random walk on a connected finite nontrivial simple graph with reinforcement parameter
$\delta \in (0, 1)$. -/
theorem example5_edgeReinforced_edge_ldp {V Ω : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω] {G_graph : SimpleGraph V} [DecidableRel G_graph.Adj]
    (hconn : G_graph.Connected) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {z₀ : DirectedEdge G_graph} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → DirectedEdge G_graph}
    (hZ : IsSelfInteractingChain (edgeReinforcedKernel G_graph δ) z₀ P Z) :
    have : Nonempty (DirectedEdge G_graph) := nonempty_directedEdge_of_connected hconn
    let hG := isStochasticMatrix_edgeReinforcedKernel G_graph hδ₀ hδ₁
    IsGoodRateFunction (simcRate (edgeReinforcedKernel G_graph δ) hG (edgeLineAdjacency G_graph)) ∧
      HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ Z i ω) n))
        (simcRate (edgeReinforcedKernel G_graph δ) hG (edgeLineAdjacency G_graph)) := by
  have : Nonempty (DirectedEdge G_graph) := nonempty_directedEdge_of_connected hconn
  exact simc_ldp (isRegularSelfInteractingModel_edgeReinforcedKernel hconn hδ₀ hδ₁ hZ)

/-- **Section 8, Example 5b (`\label{subsec:errw}`, vertex empirical measure)**: via the contraction
principle (`TauCeti.Probability.HasLDP.map`) applied to `edgeFirstVertexMap`, the vertex empirical
measures $L^{n+1, X}$ of the edge-reinforced random walk satisfy the LDP with good contracted rate
function `contractedRate edgeFirstVertexMap (simcRate ...)`. -/
theorem example5_edgeReinforced_vertex_ldp {V Ω : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω] {G_graph : SimpleGraph V} [DecidableRel G_graph.Adj]
    (hconn : G_graph.Connected) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {z₀ : DirectedEdge G_graph} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → V} {Z : ℕ → Ω → DirectedEdge G_graph}
    (hZX : ∀ i ω, (Z i ω).1.1 = X i ω)
    (hZ : IsSelfInteractingChain (edgeReinforcedKernel G_graph δ) z₀ P Z) :
    have : Nonempty (DirectedEdge G_graph) := nonempty_directedEdge_of_connected hconn
    let hG := isStochasticMatrix_edgeReinforcedKernel G_graph hδ₀ hδ₁
    let I_edge := simcRate (edgeReinforcedKernel G_graph δ) hG (edgeLineAdjacency G_graph)
    IsGoodRateFunction (contractedRate (edgeFirstVertexMap (G_graph := G_graph)) I_edge) ∧
      HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
        (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n))
        (contractedRate (edgeFirstVertexMap (G_graph := G_graph)) I_edge) := by
  have : Nonempty (DirectedEdge G_graph) := nonempty_directedEdge_of_connected hconn
  obtain ⟨hgood_edge, hldp_edge⟩ := example5_edgeReinforced_edge_ldp hconn hδ₀ hδ₁ hZ
  have hcont : Continuous (edgeFirstVertexMap (G_graph := G_graph)) :=
    continuous_edgeFirstVertexMap
  have hgood_vtx : IsGoodRateFunction
      (contractedRate (edgeFirstVertexMap (G_graph := G_graph))
        (simcRate (edgeReinforcedKernel G_graph δ)
          (isStochasticMatrix_edgeReinforcedKernel G_graph hδ₀ hδ₁)
          (edgeLineAdjacency G_graph))) :=
    hgood_edge.contractedRate hcont
  have hldp_map := hldp_edge.map hgood_edge hcont
  have hmeas_emp : ∀ n : ℕ, Measurable fun ω : Ω ↦ empiricalMeasure (fun i ↦ Z i ω) n :=
    fun n ↦ measurable_empiricalMeasure n fun i _ ↦ hZ.measurable_step i
  have hmap_eq : ∀ n : ℕ,
      (P.map (fun ω ↦ empiricalMeasure (fun i ↦ Z i ω) n)).map
          (edgeFirstVertexMap (G_graph := G_graph)) =
        P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n) := fun n ↦ by
    rw [Measure.map_map hcont.measurable (hmeas_emp n)]
    congr 1; funext ω
    exact edgeFirstVertexMap_empiricalMeasure (fun i ↦ X i ω) (fun i ↦ Z i ω)
      (fun i ↦ hZX i ω) n
  have hldp_vtx : HasLDP atTop (fun n : ℕ ↦ (n : ℝ≥0)⁻¹)
      (fun n ↦ P.map (fun ω ↦ empiricalMeasure (fun i ↦ X i ω) n))
      (contractedRate (edgeFirstVertexMap (G_graph := G_graph))
        (simcRate (edgeReinforcedKernel G_graph δ)
          (isStochasticMatrix_edgeReinforcedKernel G_graph hδ₀ hδ₁)
          (edgeLineAdjacency G_graph))) := by
    simpa [hmap_eq] using hldp_map
  exact ⟨hgood_vtx, hldp_vtx⟩

end ExamplesLDP

end Papers.arxiv_2304_01384
