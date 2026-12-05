module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samarth Gupta, Saurabh Amin, "Uncertainty Informed Optimal Resource Allocation with Gaussian
Process based Bayesian Inference", arXiv:2307.00032 (v1), https://arxiv.org/abs/2307.00032.
Original paper copyright (c) 2023 Samarth Gupta, Saurabh Amin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Wasserstein Scenario Reduction, $k$-Means Equivalence, and Onset Augmentation

This module formalizes the tractable scenario-set construction of Samarth Gupta and Saurabh Amin,
*Uncertainty Informed Optimal Resource Allocation with Gaussian Process based Bayesian Inference*
(`arXiv:2307.00032v1`):

1. **Discrete scenario distribution families and type-$l$ Wasserstein transportation LP**:
   uniform $n$-scenario empirical distributions `uniformScenarioDistribs`,
   at-most-$m$-scenario discrete target distributions `discreteScenarioDistribs`
   (with exact $m$-atom zero-weight padding equivalence
   `mem_discreteScenarioDistribs_iff_exact`), and exact linear-programming
   attainment of the type-$l$ Wasserstein distance ($l \ge 1$) over discrete coupling matrices
   (`wassersteinEDist_toReal_le_of_isDiscreteCoupling`,
   `exists_isDiscreteCoupling_wassersteinEDist_toReal_eq`,
   `wassersteinEDist_toReal_eq_sInf_isDiscreteCoupling`).
2. **Continuous-support scenario reduction and exact $k$-means clustering equivalence**:
   the scenario-reduction value `scenarioReductionCost`, empirical cluster
   centroids `clusterCentroid`, cluster probabilities
   `clusterProb`, and reduced target distributions
   `clusterReducedMeasure`; upper bounds via deterministic cluster couplings
   (`wassersteinEDist_two_clusterReducedMeasure_sq_le`), Voronoi reassignment
   lower bounds (`partitionWCSS_voronoiCluster_le_wassersteinEDist_two_sq`,
   `exists_voronoiCluster_partitionWCSS_le_of_mem_discreteScenarioDistribs`),
   exact attainment and quadratic $k$-means equivalence on convex parameter domains
   (`scenarioReductionCost_two_sq_eq_min_partitionWCSS`), coordinate-box
   specialization (`parameterBox`, `convex_parameterBox`,
   `scenarioReductionCost_two_sq_eq_min_partitionWCSS_box`), Lloyd one-step
   monotone improvement (`partitionWCSS_clusterCentroid_lloydStep_le`,
   `wassersteinEDist_two_clusterReducedMeasure_lloydStep_le`), and a nonconvex
   sharpness counterexample (`scenarioReductionCost_two_sq_nonconvex_gt`).
3. **Product scenario-set augmentation for pandemic onset uncertainty**:
   finite onset-grid cardinalities (`card_onsetGrid`,
   `card_augmentedScenarios`), rescaled product weights
   `augmentedScenarioProb`, weight-vector preservation
   (`isWeightVec_augmentedScenarioProb`), marginal recovery
   (`sum_augmentedScenarioProb_snd`), and measure marginalization
   (`fst_finiteProbMeasure_augmentedScenarioProb`).

## Main declarations

- `uniformScenarioDistribs`, `discreteScenarioDistribs`,
  `mem_discreteScenarioDistribs_iff_exact`,
  `uniformScenarioDistribs_subset_discreteScenarioDistribs`.
- `wassersteinEDist_toReal_le_of_isDiscreteCoupling`,
  `exists_isDiscreteCoupling_wassersteinEDist_toReal_eq`,
  `wassersteinEDist_toReal_eq_sInf_isDiscreteCoupling`.
- `scenarioReductionCost`, `clusterCentroid`,
  `clusterCentroid_eq_inv_card_smul_sum`, `clusterProb`, `clusterReducedMeasure`.
- `isWeightVec_clusterProb`, `clusterCentroid_mem_of_convex`,
  `clusterReducedMeasure_mem_discreteScenarioDistribs`,
  `wassersteinEDist_two_clusterReducedMeasure_sq_le`.
- `partitionWCSS_voronoiCluster_le_wassersteinEDist_two_sq`,
  `exists_voronoiCluster_partitionWCSS_le_of_mem_discreteScenarioDistribs`,
  `scenarioReductionCost_two_sq_eq_min_partitionWCSS`.
- `parameterBox`, `convex_parameterBox`,
  `scenarioReductionCost_two_sq_eq_min_partitionWCSS_box`,
  `partitionWCSS_clusterCentroid_lloydStep_le`,
  `wassersteinEDist_two_clusterReducedMeasure_lloydStep_le`,
  `scenarioReductionCost_two_sq_nonconvex_gt`.
- `augmentedScenarioProb`, `card_onsetGrid`, `card_augmentedScenarios`,
  `sum_augmentedScenarioProb_snd`, `isWeightVec_augmentedScenarioProb`,
  `fst_finiteProbMeasure_augmentedScenarioProb`.

## Source correspondence

- `scenario_reduction.tex`, Section 4 (`sec:sce_reduction`):
  - `eq:wass_dist` (type-$l$ Wasserstein min-cost transportation LP for $l \ge 1$):
    `wassersteinEDist_toReal_le_of_isDiscreteCoupling`,
    `exists_isDiscreteCoupling_wassersteinEDist_toReal_eq`,
    `wassersteinEDist_toReal_eq_sInf_isDiscreteCoupling`.
  - Lines 20–30 and `eq:sc_reduction` ($\mathcal{P}_u(\mathcal{R}, n)$,
    $\mathcal{P}(\mathcal{R}, m)$, coordinate parameter bounds $\mathcal{R}$, and
    $\mathcal{CSR}(\hat{\mathbb{P}}, m)$): `uniformScenarioDistribs`,
    `discreteScenarioDistribs`, `mem_discreteScenarioDistribs_iff_exact`,
    `uniformScenarioDistribs_subset_discreteScenarioDistribs`, `parameterBox`,
    `convex_parameterBox`, `scenarioReductionCost`.
  - Lines 34–55, `eq:target_Q`, and `eq:def_Omega` (exact equivalence of
    type-$2$ scenario reduction with $k$-means clustering, empirical cluster centroids and
    weights, and Lloyd one-step descent): `clusterCentroid`,
    `clusterCentroid_eq_inv_card_smul_sum`, `clusterProb`, `clusterReducedMeasure`,
    `isWeightVec_clusterProb`, `clusterCentroid_mem_of_convex`,
    `clusterReducedMeasure_mem_discreteScenarioDistribs`,
    `wassersteinEDist_two_clusterReducedMeasure_sq_le`,
    `partitionWCSS_voronoiCluster_le_wassersteinEDist_two_sq`,
    `exists_voronoiCluster_partitionWCSS_le_of_mem_discreteScenarioDistribs`,
    `scenarioReductionCost_two_sq_eq_min_partitionWCSS`,
    `scenarioReductionCost_two_sq_eq_min_partitionWCSS_box`,
    `partitionWCSS_clusterCentroid_lloydStep_le`,
    `wassersteinEDist_two_clusterReducedMeasure_lloydStep_le`,
    `scenarioReductionCost_two_sq_nonconvex_gt`.
- `supplement_icml.tex`, Section 4, lines 44–52 (product scenario-set augmentation
  $\Omega_{\mathrm{final}} = \Omega \times \Omega_{c_2}$ with $|\Omega_{c_2}| = m^{\mathbb{K}}$
  and probability rescaling by $1 / m^{\mathbb{K}}$): `augmentedScenarioProb`, `card_onsetGrid`,
  `card_augmentedScenarios`, `sum_augmentedScenarioProb_snd`,
  `isWeightVec_augmentedScenarioProb`, `fst_finiteProbMeasure_augmentedScenarioProb`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2307_00032

/-! ### 1. Discrete scenario distribution families and type-$l$ Wasserstein LP -/

section ScenarioFamilies

private lemma sum_fin_dite_lt {M : Type*} [AddCommMonoid M] {m' m : ℕ} (hm : m' ≤ m)
    (g : Fin m' → M) :
    (∑ j : Fin m, if h : j.1 < m' then g ⟨j.1, h⟩ else 0) = ∑ i : Fin m', g i := by
  let emb : Fin m' ↪ Fin m := Fin.castLEEmb hm
  have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [emb]
  · intro j _ hj
    have hnot : ¬ j.1 < m' := by
      intro hlt
      exact hj (Finset.mem_map.2 ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

variable {ι : Type*}

/-- The family of uniform empirical probability distributions supported on `n ≥ 1` scenario points
in `R ⊆ EuclideanSpace ℝ ι`, assigning weight `1 / n` to each scenario index `i : Fin n`. -/
def uniformScenarioDistribs (R : Set (EuclideanSpace ℝ ι)) (n : ℕ) :
    Set (Measure (EuclideanSpace ℝ ι)) :=
  {P | 1 ≤ n ∧ ∃ ξ : Fin n → EuclideanSpace ℝ ι,
    (∀ i, ξ i ∈ R) ∧ P = uniformProbMeasure ξ}

/-- Definitional equation for `uniformScenarioDistribs`. -/
theorem uniformScenarioDistribs_def (R : Set (EuclideanSpace ℝ ι)) (n : ℕ) :
    uniformScenarioDistribs R n =
      {P | 1 ≤ n ∧ ∃ ξ : Fin n → EuclideanSpace ℝ ι,
        (∀ i, ξ i ∈ R) ∧ P = uniformProbMeasure ξ} :=
  rfl

@[simp, grind =]
theorem mem_uniformScenarioDistribs_iff {R : Set (EuclideanSpace ℝ ι)} {n : ℕ}
    {P : Measure (EuclideanSpace ℝ ι)} :
    P ∈ uniformScenarioDistribs R n ↔
      1 ≤ n ∧ ∃ ξ : Fin n → EuclideanSpace ℝ ι,
        (∀ i, ξ i ∈ R) ∧ P = uniformProbMeasure ξ :=
  Iff.rfl

/-- Every uniform scenario distribution on `n ≥ 1` scenarios in `R` belongs to
`uniformScenarioDistribs R n`. -/
theorem uniformProbMeasure_mem_uniformScenarioDistribs {R : Set (EuclideanSpace ℝ ι)} {n : ℕ}
    (hn : 1 ≤ n) {ξ : Fin n → EuclideanSpace ℝ ι} (hξ : ∀ i, ξ i ∈ R) :
    uniformProbMeasure ξ ∈ uniformScenarioDistribs R n :=
  ⟨hn, ξ, hξ, rfl⟩

/-- Every measure in `uniformScenarioDistribs R n` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_uniformScenarioDistribs {R : Set (EuclideanSpace ℝ ι)}
    {n : ℕ} {P : Measure (EuclideanSpace ℝ ι)} (hP : P ∈ uniformScenarioDistribs R n) :
    IsProbabilityMeasure P := by
  obtain ⟨hn, ξ, -, rfl⟩ := hP
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact isProbabilityMeasure_uniformProbMeasure ξ

/-- The family of discrete probability distributions supported on at most `m` scenario points in
`R ⊆ EuclideanSpace ℝ ι`. -/
def discreteScenarioDistribs (R : Set (EuclideanSpace ℝ ι)) (m : ℕ) :
    Set (Measure (EuclideanSpace ℝ ι)) :=
  {Q | ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ m ∧
    ∃ (q : Fin m' → ℝ) (ζ : Fin m' → EuclideanSpace ℝ ι),
      IsWeightVec q ∧ (∀ j, ζ j ∈ R) ∧ Q = finiteProbMeasure ζ q}

/-- Definitional equation for `discreteScenarioDistribs`. -/
theorem discreteScenarioDistribs_def (R : Set (EuclideanSpace ℝ ι)) (m : ℕ) :
    discreteScenarioDistribs R m =
      {Q | ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ m ∧
        ∃ (q : Fin m' → ℝ) (ζ : Fin m' → EuclideanSpace ℝ ι),
          IsWeightVec q ∧ (∀ j, ζ j ∈ R) ∧ Q = finiteProbMeasure ζ q} :=
  rfl

@[simp, grind =]
theorem mem_discreteScenarioDistribs_iff {R : Set (EuclideanSpace ℝ ι)} {m : ℕ}
    {Q : Measure (EuclideanSpace ℝ ι)} :
    Q ∈ discreteScenarioDistribs R m ↔
      ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ m ∧
        ∃ (q : Fin m' → ℝ) (ζ : Fin m' → EuclideanSpace ℝ ι),
          IsWeightVec q ∧ (∀ j, ζ j ∈ R) ∧ Q = finiteProbMeasure ζ q :=
  Iff.rfl

/-- Every measure in `discreteScenarioDistribs R m` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_discreteScenarioDistribs {R : Set (EuclideanSpace ℝ ι)}
    {m : ℕ} {Q : Measure (EuclideanSpace ℝ ι)} (hQ : Q ∈ discreteScenarioDistribs R m) :
    IsProbabilityMeasure Q := by
  obtain ⟨_, _, _, q, ζ, hq, -, rfl⟩ := hQ
  exact isProbabilityMeasure_finiteProbMeasure ζ hq

/-- Every uniform `n`-scenario distribution on `R` is a discrete scenario distribution with at
most `n` scenarios. -/
theorem uniformScenarioDistribs_subset_discreteScenarioDistribs
    (R : Set (EuclideanSpace ℝ ι)) (n : ℕ) :
    uniformScenarioDistribs R n ⊆ discreteScenarioDistribs R n := by
  rintro P ⟨hn, ξ, hξ, rfl⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨n, hn, le_rfl, fun _ ↦ (Fintype.card (Fin n) : ℝ)⁻¹, ξ,
    isWeightVec_uniform, hξ, uniformProbMeasure_def ξ⟩

/-- When `R` is nonempty and `1 ≤ m`, a measure belongs to
`discreteScenarioDistribs R m` (at most `m` scenarios) if and only if it can be
represented using an `m`-indexed weight vector `q : Fin m → ℝ` and support map
`ζ : Fin m → EuclideanSpace ℝ ι` in `R`, obtained by padding unused coordinates with zero-weight
atoms at a point of `R`. -/
theorem mem_discreteScenarioDistribs_iff_exact {R : Set (EuclideanSpace ℝ ι)} (hR : R.Nonempty)
    {m : ℕ} (hm : 1 ≤ m) {Q : Measure (EuclideanSpace ℝ ι)} :
    Q ∈ discreteScenarioDistribs R m ↔
      ∃ (q : Fin m → ℝ) (ζ : Fin m → EuclideanSpace ℝ ι),
        IsWeightVec q ∧ (∀ j, ζ j ∈ R) ∧ Q = finiteProbMeasure ζ q := by
  constructor
  · rintro ⟨m', -, hm'm, q', ζ', hq', hζ', rfl⟩
    obtain ⟨r₀, hr₀⟩ := hR
    let q : Fin m → ℝ := fun j ↦ if h : j.1 < m' then q' ⟨j.1, h⟩ else 0
    let ζ : Fin m → EuclideanSpace ℝ ι := fun j ↦ if h : j.1 < m' then ζ' ⟨j.1, h⟩ else r₀
    refine ⟨q, ζ, ?_, ?_, ?_⟩
    · rw [isWeightVec_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp only [q]
        split_ifs with h
        · exact hq'.nonneg ⟨j.1, h⟩
        · exact le_rfl
      · exact (sum_fin_dite_lt hm'm q').trans hq'.sum_eq_one
    · intro j
      dsimp only [ζ]
      split_ifs with h
      · exact hζ' ⟨j.1, h⟩
      · exact hr₀
    · rw [finiteProbMeasure_def, finiteProbMeasure_def]
      have hterm : ∀ j : Fin m,
          ENNReal.ofReal (q j) • Measure.dirac (ζ j) =
            if h : j.1 < m' then
              ENNReal.ofReal (q' ⟨j.1, h⟩) • Measure.dirac (ζ' ⟨j.1, h⟩)
            else 0 := by
        intro j
        dsimp only [q, ζ]
        split_ifs with h <;> simp
      simp_rw [hterm]
      exact (sum_fin_dite_lt hm'm
        (fun i : Fin m' ↦ ENNReal.ofReal (q' i) • Measure.dirac (ζ' i))).symm
  · rintro ⟨q, ζ, hq, hζ, hQ⟩
    exact ⟨m, hm, le_rfl, q, ζ, hq, hζ, hQ⟩

variable [Fintype ι]

private lemma sum_ofReal_mul_edist_rpow_eq {n m : ℕ} {l : ℝ} (hl : 0 < l)
    (ξ : Fin n → EuclideanSpace ℝ ι) (ζ : Fin m → EuclideanSpace ℝ ι)
    {π : Fin n → Fin m → ℝ} (hπ : ∀ i j, 0 ≤ π i j) :
    (∑ i, ∑ j, ENNReal.ofReal (π i j) * edist (ξ i) (ζ j) ^ (ENNReal.ofReal l).toReal) =
      ENNReal.ofReal (∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l) := by
  rw [ENNReal.toReal_ofReal hl.le]
  have hterm_nn : ∀ (i : Fin n) (j : Fin m), 0 ≤ π i j * ‖ξ i - ζ j‖ ^ l :=
    fun i j ↦ mul_nonneg (hπ i j) (Real.rpow_nonneg (norm_nonneg _) l)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hterm_nn i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hl.le,
    ← ENNReal.ofReal_mul (hπ i j)]

/-- **Transportation LP upper bound for type-$l$ Wasserstein distance.** For `1 ≤ l`, every
discrete coupling matrix `π` between `p` and `q` bounds the real type-$l$ Wasserstein distance
between `finiteProbMeasure ξ p` and `finiteProbMeasure ζ q` from above by
`(∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l) ^ (1 / l)`. -/
theorem wassersteinEDist_toReal_le_of_isDiscreteCoupling {n m : ℕ} {l : ℝ} (hl : 1 ≤ l)
    (ξ : Fin n → EuclideanSpace ℝ ι) (ζ : Fin m → EuclideanSpace ℝ ι)
    {p : Fin n → ℝ} {q : Fin m → ℝ} {π : Fin n → Fin m → ℝ}
    (hπ : IsDiscreteCoupling p q π) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal l)
      (finiteProbMeasure ξ p) (finiteProbMeasure ζ q)).toReal ≤
      (∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l) ^ (1 / l) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hp0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl0).ne'
  have hle := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    hp0 ENNReal.ofReal_ne_top ξ ζ hπ
  rw [sum_ofReal_mul_edist_rpow_eq hl0 ξ ζ hπ.nonneg, ENNReal.toReal_ofReal hl0.le] at hle
  have hsum_nn : 0 ≤ ∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hπ.nonneg i j) (Real.rpow_nonneg (norm_nonneg _) l)
  have hroot := ENNReal.rpow_le_rpow hle (by positivity : 0 ≤ 1 / l)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hl0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hsum_nn (by positivity : 0 ≤ 1 / l)] at hroot
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hroot).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hsum_nn _))

/-- **Exact LP attainment of the type-$l$ Wasserstein distance.** For `1 ≤ l` and weight vectors
`p : Fin n → ℝ` and `q : Fin m → ℝ`, there exists an optimal discrete coupling matrix `π`
minimizing `(∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l) ^ (1 / l)` over the transportation polytope
`{π | IsDiscreteCoupling p q π}` and attaining the real type-$l$ Wasserstein distance between
`finiteProbMeasure ξ p` and `finiteProbMeasure ζ q`. -/
theorem exists_isDiscreteCoupling_wassersteinEDist_toReal_eq {n m : ℕ} {l : ℝ} (hl : 1 ≤ l)
    (ξ : Fin n → EuclideanSpace ℝ ι) (ζ : Fin m → EuclideanSpace ℝ ι)
    {p : Fin n → ℝ} {q : Fin m → ℝ} (hp : IsWeightVec p) (hq : IsWeightVec q) :
    ∃ π : Fin n → Fin m → ℝ,
      IsDiscreteCoupling p q π ∧
      IsMinOn
        (fun π' : Fin n → Fin m → ℝ ↦ (∑ i, ∑ j, π' i j * ‖ξ i - ζ j‖ ^ l) ^ (1 / l))
        {π' | IsDiscreteCoupling p q π'} π ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal l)
        (finiteProbMeasure ξ p) (finiteProbMeasure ζ q)).toReal =
        (∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l) ^ (1 / l) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hp0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl0).ne'
  obtain ⟨π, hπ, heq⟩ := exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    hp0 ENNReal.ofReal_ne_top ξ ζ hp hq
  rw [sum_ofReal_mul_edist_rpow_eq hl0 ξ ζ hπ.nonneg, ENNReal.toReal_ofReal hl0.le] at heq
  have hsum_nn : 0 ≤ ∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hπ.nonneg i j) (Real.rpow_nonneg (norm_nonneg _) l)
  have hroot := congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / l)) heq
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hl0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hsum_nn (by positivity : 0 ≤ 1 / l)] at hroot
  have hval : (TauCeti.wassersteinEDist (ENNReal.ofReal l)
      (finiteProbMeasure ξ p) (finiteProbMeasure ζ q)).toReal =
      (∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l) ^ (1 / l) := by
    rw [hroot, ENNReal.toReal_ofReal (Real.rpow_nonneg hsum_nn _)]
  refine ⟨π, hπ, isMinOn_iff.2 fun π' hπ' ↦ ?_, hval⟩
  rw [← hval]
  exact wassersteinEDist_toReal_le_of_isDiscreteCoupling hl ξ ζ hπ'

/-- **Infimum LP formula for the type-$l$ Wasserstein distance.** For `1 ≤ l` and weight vectors
`p` and `q`, the real type-$l$ Wasserstein distance between `finiteProbMeasure ξ p` and
`finiteProbMeasure ζ q` equals the infimum of `(∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l) ^ (1 / l)`
over `IsDiscreteCoupling p q π`. -/
theorem wassersteinEDist_toReal_eq_sInf_isDiscreteCoupling {n m : ℕ} {l : ℝ} (hl : 1 ≤ l)
    (ξ : Fin n → EuclideanSpace ℝ ι) (ζ : Fin m → EuclideanSpace ℝ ι)
    {p : Fin n → ℝ} {q : Fin m → ℝ} (hp : IsWeightVec p) (hq : IsWeightVec q) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal l)
      (finiteProbMeasure ξ p) (finiteProbMeasure ζ q)).toReal =
      sInf ((fun π : Fin n → Fin m → ℝ ↦
          (∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l) ^ (1 / l)) ''
        {π | IsDiscreteCoupling p q π}) := by
  obtain ⟨π, hπ, hmin, hval⟩ :=
    exists_isDiscreteCoupling_wassersteinEDist_toReal_eq hl ξ ζ hp hq
  rw [hval]
  have hleast : IsLeast
      ((fun π' : Fin n → Fin m → ℝ ↦ (∑ i, ∑ j, π' i j * ‖ξ i - ζ j‖ ^ l) ^ (1 / l)) ''
        {π' | IsDiscreteCoupling p q π'})
      ((∑ i, ∑ j, π i j * ‖ξ i - ζ j‖ ^ l) ^ (1 / l)) :=
    ⟨⟨π, hπ, rfl⟩, by rintro _ ⟨π', hπ', rfl⟩; exact isMinOn_iff.1 hmin π' hπ'⟩
  exact hleast.csInf_eq.symm

end ScenarioFamilies

/-! ### 2. Continuous-support scenario reduction and exact $k$-means equivalence -/

section ScenarioReduction

variable {ι : Type*} [Fintype ι]

/-- Optimal continuous-support type-$l$ Wasserstein scenario-reduction cost from `P` to at-most-`m`
discrete scenario distributions supported in `R`. -/
def scenarioReductionCost (l : ℝ) (R : Set (EuclideanSpace ℝ ι)) (m : ℕ)
    (P : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  sInf ((fun Q ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal l) P Q).toReal) ''
    discreteScenarioDistribs R m)

/-- Definitional equation for `scenarioReductionCost`. -/
theorem scenarioReductionCost_def (l : ℝ) (R : Set (EuclideanSpace ℝ ι)) (m : ℕ)
    (P : Measure (EuclideanSpace ℝ ι)) :
    scenarioReductionCost l R m P =
      sInf ((fun Q ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal l) P Q).toReal) ''
        discreteScenarioDistribs R m) :=
  rfl

/-- Nonnegativity of `scenarioReductionCost`. -/
theorem scenarioReductionCost_nonneg (l : ℝ) (R : Set (EuclideanSpace ℝ ι)) (m : ℕ)
    (P : Measure (EuclideanSpace ℝ ι)) :
    0 ≤ scenarioReductionCost l R m P := by
  rw [scenarioReductionCost_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨Q, -, rfl⟩
  exact ENNReal.toReal_nonneg

/-- Any candidate discrete distribution `Q ∈ discreteScenarioDistribs R m` bounds
`scenarioReductionCost` from above. -/
theorem scenarioReductionCost_le_of_mem (l : ℝ) {R : Set (EuclideanSpace ℝ ι)} {m : ℕ}
    (P : Measure (EuclideanSpace ℝ ι)) {Q : Measure (EuclideanSpace ℝ ι)}
    (hQ : Q ∈ discreteScenarioDistribs R m) :
    scenarioReductionCost l R m P ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal l) P Q).toReal := by
  rw [scenarioReductionCost_def]
  refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
  rintro _ ⟨Q', -, rfl⟩
  exact ENNReal.toReal_nonneg

/-- Empirical centroid of a scenario cluster `s : Finset (Fin n)` with fallback location `r₀`
used only when `s = ∅` (where the cluster probability weight vanishes). -/
def clusterCentroid {n : ℕ} (ξ : Fin n → EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ ι)
    (s : Finset (Fin n)) : EuclideanSpace ℝ ι :=
  if s.Nonempty then s.centroid ℝ ξ else r₀

/-- Definitional equation for `clusterCentroid`. -/
theorem clusterCentroid_def {n : ℕ} (ξ : Fin n → EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ ι)
    (s : Finset (Fin n)) :
    clusterCentroid ξ r₀ s = if s.Nonempty then s.centroid ℝ ξ else r₀ := rfl

@[simp, grind =]
theorem clusterCentroid_empty {n : ℕ} (ξ : Fin n → EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ ι) :
    clusterCentroid ξ r₀ ∅ = r₀ := by simp [clusterCentroid_def]

/-- On a nonempty cluster `s`, `clusterCentroid` agrees with
`Finset.centroid ℝ`. -/
theorem clusterCentroid_of_nonempty {n : ℕ} (ξ : Fin n → EuclideanSpace ℝ ι)
    (r₀ : EuclideanSpace ℝ ι) {s : Finset (Fin n)} (hs : s.Nonempty) :
    clusterCentroid ξ r₀ s = s.centroid ℝ ξ := by simp [clusterCentroid_def, hs]

/-- On any nonempty cluster `s`, `clusterCentroid ξ r₀ s` equals the arithmetic
mean `((s.card : ℝ)⁻¹) • ∑ i ∈ s, ξ i`. -/
theorem clusterCentroid_eq_inv_card_smul_sum {n : ℕ} (ξ : Fin n → EuclideanSpace ℝ ι)
    (r₀ : EuclideanSpace ℝ ι) {s : Finset (Fin n)} (hs : s.Nonempty) :
    clusterCentroid ξ r₀ s = (s.card : ℝ)⁻¹ • ∑ i ∈ s, ξ i := by
  rw [clusterCentroid_of_nonempty ξ r₀ hs]
  simpa only [vsub_eq_sub, sub_zero] using s.centroid_vsub_eq_smul_sum_vsub ℝ (p := ξ) hs 0

/-- Empirical probability weight `|K j| / n` assigned to the `j`-th scenario cluster. -/
def clusterProb (n : ℕ) {k : ℕ} (K : Fin k → Finset (Fin n)) (j : Fin k) : ℝ :=
  ((K j).card : ℝ) / (n : ℝ)

/-- Definitional equation for `clusterProb`. -/
theorem clusterProb_def (n : ℕ) {k : ℕ} (K : Fin k → Finset (Fin n)) :
    clusterProb n K = fun j ↦ ((K j).card : ℝ) / (n : ℝ) := rfl

@[simp, grind =]
theorem clusterProb_apply (n : ℕ) {k : ℕ} (K : Fin k → Finset (Fin n)) (j : Fin k) :
    clusterProb n K j = ((K j).card : ℝ) / (n : ℝ) := rfl

/-- Reduced discrete scenario distribution induced by a cluster family `K : Fin k → Finset (Fin n)`
with cluster centroids `clusterCentroid ξ r₀ (K j)` and weights `clusterProb n K j`. -/
def clusterReducedMeasure {n k : ℕ} (ξ : Fin n → EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ ι)
    (K : Fin k → Finset (Fin n)) : Measure (EuclideanSpace ℝ ι) :=
  finiteProbMeasure (fun j ↦ clusterCentroid ξ r₀ (K j)) (clusterProb n K)

/-- Definitional equation for `clusterReducedMeasure`. -/
theorem clusterReducedMeasure_def {n k : ℕ} (ξ : Fin n → EuclideanSpace ℝ ι)
    (r₀ : EuclideanSpace ℝ ι) (K : Fin k → Finset (Fin n)) :
    clusterReducedMeasure ξ r₀ K =
      finiteProbMeasure (fun j ↦ clusterCentroid ξ r₀ (K j)) (clusterProb n K) := rfl

/-- Replacing `Finset.centroid` by `clusterCentroid` leaves `partitionWCSS`
unchanged, since empty clusters contribute zero within-cluster sum of squares. -/
theorem partitionWCSS_clusterCentroid_eq {α : Type*} {n : ℕ} (C : Finset α)
    (K : α → Finset (Fin n)) (ξ : Fin n → EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ ι) :
    partitionWCSS C K ξ (fun j ↦ clusterCentroid ξ r₀ (K j)) =
      partitionWCSS C K ξ (fun j ↦ (K j).centroid ℝ ξ) := by
  simp only [partitionWCSS_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (K j).Nonempty
  · rw [clusterCentroid_of_nonempty ξ r₀ hj]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hj, clusterWCSS_empty, clusterWCSS_empty]

/-- For `1 ≤ n` and any cluster partition `K` of `Fin n`, `clusterProb n K` is a
valid weight vector. -/
theorem isWeightVec_clusterProb {n k : ℕ} (hn : 1 ≤ n) {K : Fin k → Finset (Fin n)}
    (hK : IsClusterPartition Finset.univ Finset.univ K) :
    IsWeightVec (clusterProb n K) := by
  rw [isWeightVec_iff]
  refine ⟨fun j ↦ by rw [clusterProb_apply]; positivity, ?_⟩
  simp only [clusterProb_apply, ← Finset.sum_div, ← Nat.cast_sum]
  have hsum : ∑ j : Fin k, (K j).card = n := by
    simpa [Finset.card_univ, Fintype.card_fin] using hK.card_sum
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hn)
  rw [hsum, div_self hn0]

/-- If `R` is convex and contains `r₀` and every scenario `ξ i`, then every cluster centroid
`clusterCentroid ξ r₀ s` belongs to `R`. -/
theorem clusterCentroid_mem_of_convex {n : ℕ} {R : Set (EuclideanSpace ℝ ι)} (hR : Convex ℝ R)
    {ξ : Fin n → EuclideanSpace ℝ ι} (hξ : ∀ i, ξ i ∈ R) {r₀ : EuclideanSpace ℝ ι}
    (hr₀ : r₀ ∈ R) (s : Finset (Fin n)) :
    clusterCentroid ξ r₀ s ∈ R := by
  by_cases hs : s.Nonempty
  · rw [clusterCentroid_of_nonempty ξ r₀ hs, s.centroid_eq_centerMass hs ξ]
    refine hR.centerMass_mem (fun i _ ↦ ?_) ?_ (fun i _ ↦ hξ i)
    · rw [Finset.centroidWeights_apply]
      positivity
    · rw [s.sum_centroidWeights_eq_one_of_nonempty ℝ hs]
      exact zero_lt_one
  · rw [Finset.not_nonempty_iff_eq_empty.1 hs, clusterCentroid_empty]
    exact hr₀

/-- For `1 ≤ n`, `1 ≤ k`, a convex parameter domain `R` containing all scenarios `ξ i`, and any
`k`-cluster partition `K` of `Fin n`, the cluster-reduced measure belongs to
`discreteScenarioDistribs R k`. -/
theorem clusterReducedMeasure_mem_discreteScenarioDistribs {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {R : Set (EuclideanSpace ℝ ι)} (hR : Convex ℝ R) {ξ : Fin n → EuclideanSpace ℝ ι}
    (hξ : ∀ i, ξ i ∈ R) {K : Fin k → Finset (Fin n)}
    (hK : IsClusterPartition Finset.univ Finset.univ K) :
    clusterReducedMeasure ξ (ξ ⟨0, hn⟩) K ∈ discreteScenarioDistribs R k :=
  ⟨k, hk, le_rfl, clusterProb n K, fun j ↦ clusterCentroid ξ (ξ ⟨0, hn⟩) (K j),
    isWeightVec_clusterProb hn hK,
    fun j ↦ clusterCentroid_mem_of_convex hR hξ (hξ ⟨0, hn⟩) (K j),
    clusterReducedMeasure_def ξ (ξ ⟨0, hn⟩) K⟩

/-- **Deterministic cluster-coupling Wasserstein upper bound.** For any cluster partition `K` of
`Fin n`, routing mass `1 / n` from each scenario `i` to the unique cluster `j` containing `i`
bounds `W₂(uniformProbMeasure ξ, clusterReducedMeasure ξ r₀ K)²` from above by
`(1 / n) * partitionWCSS`. -/
theorem wassersteinEDist_two_clusterReducedMeasure_sq_le {n k : ℕ}
    (ξ : Fin n → EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ ι) {K : Fin k → Finset (Fin n)}
    (hK : IsClusterPartition Finset.univ Finset.univ K) :
    (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) (clusterReducedMeasure ξ r₀ K)).toReal ^ 2 ≤
      (1 / (n : ℝ)) *
        partitionWCSS Finset.univ K ξ (fun j ↦ clusterCentroid ξ r₀ (K j)) := by
  let π : Fin n → Fin k → ℝ := fun i j ↦ if i ∈ K j then 1 / (n : ℝ) else 0
  have hπ : IsDiscreteCoupling (fun _ : Fin n ↦ (Fintype.card (Fin n) : ℝ)⁻¹)
      (clusterProb n K) π := by
    rw [isDiscreteCoupling_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [π]
      split_ifs
      · positivity
      · exact le_rfl
    · obtain ⟨j₀, ⟨-, hij₀⟩, hj₀_uniq⟩ := hK.existsUnique_mem_of_mem (Finset.mem_univ i)
      rw [Finset.sum_eq_single j₀]
      · simp [π, hij₀, Fintype.card_fin, one_div]
      · intro j _ hjne
        have hnot : i ∉ K j := fun hij ↦ hjne (hj₀_uniq j ⟨Finset.mem_univ j, hij⟩)
        simp [π, hnot]
      · intro hj₀
        exact absurd (Finset.mem_univ j₀) hj₀
    · have hfilt : (∑ i : Fin n, π i j) = ∑ i ∈ K j, (1 / (n : ℝ)) := by
        simp only [π, ← Finset.sum_filter]
        congr 1
        ext i
        simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div, clusterProb_apply]
  rw [uniformProbMeasure_def, clusterReducedMeasure_def]
  refine (wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling
    ξ (fun j ↦ clusterCentroid ξ r₀ (K j)) hπ).trans_eq ?_
  rw [Finset.sum_comm, partitionWCSS_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : (∑ i : Fin n, π i j * dist (ξ i) (clusterCentroid ξ r₀ (K j)) ^ 2) =
      ∑ i ∈ K j, (1 / (n : ℝ)) * ‖ξ i - clusterCentroid ξ r₀ (K j)‖ ^ 2 := by
    have hite : ∀ i : Fin n, π i j * dist (ξ i) (clusterCentroid ξ r₀ (K j)) ^ 2 =
        if i ∈ K j then (1 / (n : ℝ)) * ‖ξ i - clusterCentroid ξ r₀ (K j)‖ ^ 2 else 0 := by
      intro i
      dsimp only [π]
      split_ifs <;> simp [dist_eq_norm]
    simp_rw [hite, ← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [hinner, ← Finset.mul_sum, clusterWCSS_apply]

/-- **Voronoi lower bound for any `k`-atom target measure.** Given `1 ≤ n`, a `k`-atom discrete
probability measure `finiteProbMeasure ζ q`, and a nearest-neighbor assignment `a : Fin n → Fin k`
for `ζ`, the Voronoi partition `K = voronoiCluster Finset.univ a` satisfies both the centroid
optimality inequality and the lower bound
`(1 / n) * partitionWCSS Finset.univ K ξ ζ ≤ W₂(uniformProbMeasure ξ, finiteProbMeasure ζ q)²`. -/
theorem partitionWCSS_voronoiCluster_le_wassersteinEDist_two_sq {n k : ℕ} (hn : 1 ≤ n)
    (ξ : Fin n → EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ ι)
    (ζ : Fin k → EuclideanSpace ℝ ι) {q : Fin k → ℝ} (hq : IsWeightVec q)
    {a : Fin n → Fin k} (ha : ∀ i j, ‖ξ i - ζ (a i)‖ ≤ ‖ξ i - ζ j‖) :
    (1 / (n : ℝ)) *
        partitionWCSS Finset.univ (voronoiCluster Finset.univ a) ξ
          (fun j ↦ clusterCentroid ξ r₀ (voronoiCluster Finset.univ a j)) ≤
      (1 / (n : ℝ)) * partitionWCSS Finset.univ (voronoiCluster Finset.univ a) ξ ζ ∧
    (1 / (n : ℝ)) * partitionWCSS Finset.univ (voronoiCluster Finset.univ a) ξ ζ ≤
      (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) (finiteProbMeasure ζ q)).toReal ^ 2 := by
  let K : Fin k → Finset (Fin n) := voronoiCluster Finset.univ a
  have hK : IsClusterPartition Finset.univ Finset.univ K :=
    isClusterPartition_voronoiCluster fun i _ ↦ Finset.mem_univ (a i)
  refine ⟨?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [partitionWCSS_clusterCentroid_eq]
    exact partitionWCSS_centroid_le Finset.univ K ξ ζ
  · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hw : IsWeightVec (fun _ : Fin n ↦ (Fintype.card (Fin n) : ℝ)⁻¹) := isWeightVec_uniform
    rw [uniformProbMeasure_def]
    obtain ⟨π, hπ, heq⟩ := exists_isDiscreteCoupling_wassersteinDist_two_sq_eq ξ ζ hw hq
    rw [heq]
    have hvor_sum : partitionWCSS Finset.univ K ξ ζ = ∑ i : Fin n, ‖ξ i - ζ (a i)‖ ^ 2 := by
      calc
        partitionWCSS Finset.univ K ξ ζ
            = ∑ j : Fin k, ∑ i ∈ K j, ‖ξ i - ζ j‖ ^ 2 := by
                simp [partitionWCSS_apply, clusterWCSS_apply]
        _ = ∑ j : Fin k, ∑ i ∈ K j, ‖ξ i - ζ (a i)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
              have hai : a i = j := (mem_voronoiCluster_iff Finset.univ a j i).1 hi |>.2
              rw [hai]
        _ = ∑ i : Fin n, ‖ξ i - ζ (a i)‖ ^ 2 := (hK.sum_biUnion _).symm
    rw [hvor_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : (1 / (n : ℝ)) * ‖ξ i - ζ (a i)‖ ^ 2 =
        ∑ j : Fin k, π i j * ‖ξ i - ζ (a i)‖ ^ 2 := by
      rw [← Finset.sum_mul, hπ.sum_snd i, Fintype.card_fin, one_div]
    rw [hrow]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (ξ i - ζ (a i)), norm_nonneg (ξ i - ζ j)]) (ha i j))
      (hπ.nonneg i j)

/-- **Voronoi lower bound over `discreteScenarioDistribs R k`.** For `1 ≤ n`, `1 ≤ k`, `R.Nonempty`,
and any target distribution `Q ∈ discreteScenarioDistribs R k`, there exist `ζ : Fin k →
EuclideanSpace ℝ ι` in `R` and a nearest-neighbor assignment `a : Fin n → Fin k` whose Voronoi
partition `K = voronoiCluster Finset.univ a` satisfies
`(1 / n) * partitionWCSS(K, clusterCentroid) ≤ (1 / n) * partitionWCSS(K, ζ) ≤ W₂(P̂, Q)²`. -/
theorem exists_voronoiCluster_partitionWCSS_le_of_mem_discreteScenarioDistribs
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {R : Set (EuclideanSpace ℝ ι)} (hR : R.Nonempty)
    (ξ : Fin n → EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ ι)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ : Q ∈ discreteScenarioDistribs R k) :
    ∃ (ζ : Fin k → EuclideanSpace ℝ ι) (a : Fin n → Fin k),
      (∀ j, ζ j ∈ R) ∧
      (∀ i j, ‖ξ i - ζ (a i)‖ ≤ ‖ξ i - ζ j‖) ∧
      IsClusterPartition Finset.univ Finset.univ (voronoiCluster Finset.univ a) ∧
      (1 / (n : ℝ)) *
          partitionWCSS Finset.univ (voronoiCluster Finset.univ a) ξ
            (fun j ↦ clusterCentroid ξ r₀ (voronoiCluster Finset.univ a j)) ≤
        (1 / (n : ℝ)) * partitionWCSS Finset.univ (voronoiCluster Finset.univ a) ξ ζ ∧
      (1 / (n : ℝ)) * partitionWCSS Finset.univ (voronoiCluster Finset.univ a) ξ ζ ≤
        (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) Q).toReal ^ 2 := by
  obtain ⟨q, ζ, hq, hζ, rfl⟩ := (mem_discreteScenarioDistribs_iff_exact hR hk).1 hQ
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hex_a : ∀ i : Fin n, ∃ j₀ : Fin k, ∀ j : Fin k, ‖ξ i - ζ j₀‖ ≤ ‖ξ i - ζ j‖ := by
    intro i
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j : Fin k ↦ ‖ξ i - ζ j‖) hk_ne
    exact ⟨j₀, fun j ↦ hj₀ j (Finset.mem_univ j)⟩
  choose a ha using hex_a
  have hbounds := partitionWCSS_voronoiCluster_le_wassersteinEDist_two_sq hn ξ r₀ ζ hq ha
  exact ⟨ζ, a, hζ, ha, isClusterPartition_voronoiCluster fun i _ ↦ Finset.mem_univ (a i),
    hbounds.1, hbounds.2⟩

/-- **Exact equivalence of type-$2$ scenario reduction and $k$-means clustering.** For `1 ≤ n`,
`1 ≤ k`, a convex parameter domain `R ⊆ EuclideanSpace ℝ ι`, and empirical scenarios
`ξ : Fin n → EuclideanSpace ℝ ι` in `R`, there exists an optimal `k`-cluster partition `Kstar`
minimizing `partitionWCSS`, its empirical cluster-reduced distribution
`clusterReducedMeasure ξ (ξ ⟨0, hn⟩) Kstar` belongs to `discreteScenarioDistribs R k` and attains
`scenarioReductionCost 2 R k (uniformProbMeasure ξ)`, and the squared scenario-reduction cost
equals `(1 / n) * partitionWCSS` at `Kstar`. -/
theorem scenarioReductionCost_two_sq_eq_min_partitionWCSS {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {R : Set (EuclideanSpace ℝ ι)} (hR : Convex ℝ R)
    {ξ : Fin n → EuclideanSpace ℝ ι} (hξ : ∀ i, ξ i ∈ R) :
    ∃ Kstar : Fin k → Finset (Fin n),
      IsClusterPartition Finset.univ Finset.univ Kstar ∧
      IsMinOn
        (fun K : Fin k → Finset (Fin n) ↦
          partitionWCSS Finset.univ K ξ (fun j ↦ clusterCentroid ξ (ξ ⟨0, hn⟩) (K j)))
        {K | IsClusterPartition Finset.univ Finset.univ K} Kstar ∧
      clusterReducedMeasure ξ (ξ ⟨0, hn⟩) Kstar ∈ discreteScenarioDistribs R k ∧
      (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ)
          (clusterReducedMeasure ξ (ξ ⟨0, hn⟩) Kstar)).toReal =
        scenarioReductionCost 2 R k (uniformProbMeasure ξ) ∧
      scenarioReductionCost 2 R k (uniformProbMeasure ξ) ^ 2 =
        (1 / (n : ℝ)) *
          partitionWCSS Finset.univ Kstar ξ (fun j ↦ clusterCentroid ξ (ξ ⟨0, hn⟩) (Kstar j)) := by
  classical
  let obj : (Fin k → Finset (Fin n)) → ℝ :=
    fun K ↦ partitionWCSS Finset.univ K ξ (fun j ↦ clusterCentroid ξ (ξ ⟨0, hn⟩) (K j))
  let parts : Finset (Fin k → Finset (Fin n)) :=
    Finset.univ.filter fun K ↦ IsClusterPartition Finset.univ Finset.univ K
  have hK₀ : voronoiCluster Finset.univ (fun _ : Fin n ↦ (⟨0, hk⟩ : Fin k)) ∈ parts := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _⟩
  obtain ⟨Kstar, hKstar_mem, hKstar_min⟩ := Finset.exists_min_image parts obj ⟨_, hK₀⟩
  have hKstar : IsClusterPartition Finset.univ Finset.univ Kstar :=
    (Finset.mem_filter.1 hKstar_mem).2
  have hmin : IsMinOn obj {K | IsClusterPartition Finset.univ Finset.univ K} Kstar :=
    isMinOn_iff.2 fun K hK ↦ hKstar_min K (Finset.mem_filter.2 ⟨Finset.mem_univ K, hK⟩)
  let Qstar : Measure (EuclideanSpace ℝ ι) := clusterReducedMeasure ξ (ξ ⟨0, hn⟩) Kstar
  have hQstar_mem : Qstar ∈ discreteScenarioDistribs R k :=
    clusterReducedMeasure_mem_discreteScenarioDistribs hn hk hR hξ hKstar
  have hR_ne : R.Nonempty := ⟨ξ ⟨0, hn⟩, hξ ⟨0, hn⟩⟩
  have hupper : (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) Qstar).toReal ^ 2 ≤
      (1 / (n : ℝ)) * obj Kstar :=
    wassersteinEDist_two_clusterReducedMeasure_sq_le ξ (ξ ⟨0, hn⟩) hKstar
  have hlower_all : ∀ Q ∈ discreteScenarioDistribs R k,
      (1 / (n : ℝ)) * obj Kstar ≤
        (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) Q).toReal ^ 2 := by
    intro Q hQ
    obtain ⟨ζ, a, -, -, hKa, hle1, hle2⟩ :=
      exists_voronoiCluster_partitionWCSS_le_of_mem_discreteScenarioDistribs
        hn hk hR_ne ξ (ξ ⟨0, hn⟩) hQ
    have hmin_a : (1 / (n : ℝ)) * obj Kstar ≤
        (1 / (n : ℝ)) * obj (voronoiCluster Finset.univ a) :=
      mul_le_mul_of_nonneg_left (isMinOn_iff.1 hmin _ hKa) (by positivity)
    exact hmin_a.trans (hle1.trans hle2)
  have hQstar_sq : (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) Qstar).toReal ^ 2 =
      (1 / (n : ℝ)) * obj Kstar :=
    le_antisymm hupper (hlower_all Qstar hQstar_mem)
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hcost_eq : (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) Qstar).toReal =
      scenarioReductionCost 2 R k (uniformProbMeasure ξ) := by
    rw [scenarioReductionCost_def, h2]
    have hleast : IsLeast
        ((fun Q ↦ (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) Q).toReal) ''
          discreteScenarioDistribs R k)
        (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) Qstar).toReal := by
      refine ⟨⟨Qstar, hQstar_mem, rfl⟩, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have hsq_le : (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) Qstar).toReal ^ 2 ≤
          (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ) Q).toReal ^ 2 :=
        hQstar_sq.trans_le (hlower_all Q hQ)
      exact (abs_le_of_sq_le_sq' hsq_le ENNReal.toReal_nonneg).2
    exact hleast.csInf_eq.symm
  exact ⟨Kstar, hKstar, hmin, hQstar_mem, hcost_eq, hcost_eq ▸ hQstar_sq⟩

end ScenarioReduction

/-! ### 3. Coordinate boxes, Lloyd descent bridge, and nonconvexity sharpness -/

section BoxAndLloyd

variable {ι : Type*}

/-- Coordinate box `{x : EuclideanSpace ℝ ι | ∀ i, lb i ≤ x i ∧ x i ≤ ub i}` determined by
componentwise lower bounds `lb` and upper bounds `ub` on epidemiological model parameters. -/
def parameterBox (lb ub : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, lb i ≤ x i ∧ x i ≤ ub i}

/-- Definitional equation for `parameterBox`. -/
theorem parameterBox_def (lb ub : ι → ℝ) :
    parameterBox lb ub = {x : EuclideanSpace ℝ ι | ∀ i, lb i ≤ x i ∧ x i ≤ ub i} :=
  rfl

@[simp, grind =]
theorem mem_parameterBox_iff {lb ub : ι → ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ parameterBox lb ub ↔ ∀ i, lb i ≤ x i ∧ x i ≤ ub i :=
  Iff.rfl

/-- Every coordinate box `{x : EuclideanSpace ℝ ι | ∀ i, lb i ≤ x i ∧ x i ≤ ub i}` is convex over
`ℝ`. -/
theorem convex_parameterBox (lb ub : ι → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ ι | ∀ i, lb i ≤ x i ∧ x i ≤ ub i} := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨hxl, hxu⟩ := hx i
  obtain ⟨hyl, hyu⟩ := hy i
  constructor
  · calc
      lb i = (a + b) * lb i := by rw [hab, one_mul]
      _ = a * lb i + b * lb i := add_mul a b (lb i)
      _ ≤ a * x i + b * y i :=
            add_le_add (mul_le_mul_of_nonneg_left hxl ha) (mul_le_mul_of_nonneg_left hyl hb)
  · calc
      a * x i + b * y i
          ≤ a * ub i + b * ub i :=
            add_le_add (mul_le_mul_of_nonneg_left hxu ha) (mul_le_mul_of_nonneg_left hyu hb)
      _ = (a + b) * ub i := (add_mul a b (ub i)).symm
      _ = ub i := by rw [hab, one_mul]

variable [Fintype ι]

/-- Specialization of `scenarioReductionCost_two_sq_eq_min_partitionWCSS` to
componentwise bounded parameter boxes `{x | ∀ i, lb i ≤ x i ∧ x i ≤ ub i}`. -/
theorem scenarioReductionCost_two_sq_eq_min_partitionWCSS_box {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (lb ub : ι → ℝ) {ξ : Fin n → EuclideanSpace ℝ ι}
    (hξ : ∀ i l, lb l ≤ ξ i l ∧ ξ i l ≤ ub l) :
    ∃ Kstar : Fin k → Finset (Fin n),
      IsClusterPartition Finset.univ Finset.univ Kstar ∧
      IsMinOn
        (fun K : Fin k → Finset (Fin n) ↦
          partitionWCSS Finset.univ K ξ (fun j ↦ clusterCentroid ξ (ξ ⟨0, hn⟩) (K j)))
        {K | IsClusterPartition Finset.univ Finset.univ K} Kstar ∧
      clusterReducedMeasure ξ (ξ ⟨0, hn⟩) Kstar ∈
        discreteScenarioDistribs (parameterBox lb ub) k ∧
      (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ)
          (clusterReducedMeasure ξ (ξ ⟨0, hn⟩) Kstar)).toReal =
        scenarioReductionCost 2 (parameterBox lb ub) k (uniformProbMeasure ξ) ∧
      scenarioReductionCost 2 (parameterBox lb ub) k (uniformProbMeasure ξ) ^ 2 =
        (1 / (n : ℝ)) *
          partitionWCSS Finset.univ Kstar ξ (fun j ↦ clusterCentroid ξ (ξ ⟨0, hn⟩) (Kstar j)) :=
  scenarioReductionCost_two_sq_eq_min_partitionWCSS hn hk (convex_parameterBox lb ub) hξ

/-- **Lloyd one-step monotone descent on `clusterCentroid` partition WCSS.** Reassigning each
scenario `i : Fin n` to a nearest current cluster representative via `assign : Fin n → Fin k` and
updating representatives to `clusterCentroid` monotonically decreases (never increases)
`(1 / n) * partitionWCSS`. -/
theorem partitionWCSS_clusterCentroid_lloydStep_le {n k : ℕ}
    (ξ : Fin n → EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ ι)
    {K : Fin k → Finset (Fin n)} (hK : IsClusterPartition Finset.univ Finset.univ K)
    (μ : Fin k → EuclideanSpace ℝ ι) {assign : Fin n → Fin k}
    (hvor : ∀ i j, ‖ξ i - μ (assign i)‖ ≤ ‖ξ i - μ j‖) :
    (1 / (n : ℝ)) *
        partitionWCSS Finset.univ (voronoiCluster Finset.univ assign) ξ
          (fun j ↦ clusterCentroid ξ r₀ (voronoiCluster Finset.univ assign j)) ≤
      (1 / (n : ℝ)) * partitionWCSS Finset.univ K ξ μ := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [partitionWCSS_clusterCentroid_eq]
  exact partitionWCSS_lloydStep_le hK (fun i _ ↦ Finset.mem_univ (assign i)) ξ μ
    (fun i _ j _ ↦ hvor i j)

/-- **Lloyd one-step quadratic Wasserstein upper bound.** After one Lloyd iteration from a cluster
partition `K` (nearest-centroid Voronoi assignment `assign` followed by centroid update), the
squared `W₂` distance of the updated reduced measure is bounded above by the previous normalized
`partitionWCSS`. -/
theorem wassersteinEDist_two_clusterReducedMeasure_lloydStep_le {n k : ℕ}
    (ξ : Fin n → EuclideanSpace ℝ ι) (r₀ : EuclideanSpace ℝ ι)
    {K : Fin k → Finset (Fin n)} (hK : IsClusterPartition Finset.univ Finset.univ K)
    {assign : Fin n → Fin k}
    (hvor : ∀ i j,
      ‖ξ i - clusterCentroid ξ r₀ (K (assign i))‖ ≤ ‖ξ i - clusterCentroid ξ r₀ (K j)‖) :
    (TauCeti.wassersteinEDist 2 (uniformProbMeasure ξ)
        (clusterReducedMeasure ξ r₀ (voronoiCluster Finset.univ assign))).toReal ^ 2 ≤
      (1 / (n : ℝ)) *
        partitionWCSS Finset.univ K ξ (fun j ↦ clusterCentroid ξ r₀ (K j)) := by
  have hV : IsClusterPartition Finset.univ Finset.univ (voronoiCluster Finset.univ assign) :=
    isClusterPartition_voronoiCluster fun i _ ↦ Finset.mem_univ (assign i)
  exact (wassersteinEDist_two_clusterReducedMeasure_sq_le ξ r₀ hV).trans
    (partitionWCSS_clusterCentroid_lloydStep_le ξ r₀ hK
      (fun j ↦ clusterCentroid ξ r₀ (K j)) hvor)

end BoxAndLloyd

section NonconvexSharpness

/-- **Sharpness of convexity in $k$-means scenario reduction.** On the nonconvex two-point domain
`R = {WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]} ⊆ EuclideanSpace ℝ (Fin 1)` with uniform empirical
scenarios `ξ = ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]` and `k = 1`, the squared type-$2$
scenario-reduction cost equals `2`, strictly exceeding the unconstrained `1`-means normalized WCSS
value `1` because the Euclidean centroid `WithLp.toLp 2 ![1]` lies outside `R`. -/
theorem scenarioReductionCost_two_sq_nonconvex_gt :
    let z0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(0 : ℝ)]
    let z2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
    let R : Set (EuclideanSpace ℝ (Fin 1)) := {z0, z2}
    let ξ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![z0, z2]
    let K₁ : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
    IsClusterPartition Finset.univ Finset.univ K₁ ∧
      (1 / (2 : ℝ)) *
          partitionWCSS Finset.univ K₁ ξ (fun j ↦ clusterCentroid ξ (ξ 0) (K₁ j)) = 1 ∧
      scenarioReductionCost 2 R 1 (uniformProbMeasure ξ) ^ 2 = 2 ∧
      (1 / (2 : ℝ)) *
          partitionWCSS Finset.univ K₁ ξ (fun j ↦ clusterCentroid ξ (ξ 0) (K₁ j)) <
        scenarioReductionCost 2 R 1 (uniformProbMeasure ξ) ^ 2 := by
  intro z0 z2 R ξ K₁
  let z1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  have hK₁ : IsClusterPartition Finset.univ Finset.univ K₁ := by
    rw [isClusterPartition_iff]
    exact ⟨by ext i; simp [K₁], fun a _ b _ hne ↦ absurd (Subsingleton.elim a b) hne⟩
  have hdist_02 : dist z0 z2 ^ 2 = 4 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp [z0, z2]
    norm_num
  have hdist_20 : dist z2 z0 ^ 2 = 4 := by
    rw [dist_comm]
    exact hdist_02
  have hcent : clusterCentroid ξ (ξ 0) (K₁ 0) = z1 := by
    have hne : (K₁ 0).Nonempty := Finset.univ_nonempty
    rw [clusterCentroid_eq_inv_card_smul_sum ξ (ξ 0) hne]
    ext l
    fin_cases l
    simp [K₁, Fin.sum_univ_two, ξ, z0, z1, z2]
  have hwcss : (1 / (2 : ℝ)) *
      partitionWCSS Finset.univ K₁ ξ (fun j ↦ clusterCentroid ξ (ξ 0) (K₁ j)) = 1 := by
    rw [partitionWCSS_apply, Fintype.sum_unique, Fin.default_eq_zero, hcent,
      clusterWCSS_apply, show K₁ 0 = Finset.univ from rfl, Fin.sum_univ_two,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [ξ, z0, z1, z2]
    norm_num
  have hQ_val : ∀ Q ∈ discreteScenarioDistribs R 1,
      (TauCeti.wassersteinEDist (ENNReal.ofReal 2) (uniformProbMeasure ξ) Q).toReal =
        Real.sqrt 2 := by
    intro Q hQ
    have hR_ne : R.Nonempty := ⟨z0, by simp [R]⟩
    obtain ⟨q, ζ, hq, hζ, rfl⟩ := (mem_discreteScenarioDistribs_iff_exact hR_ne le_rfl).1 hQ
    have hw : IsWeightVec (fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) := isWeightVec_uniform
    have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [h2, uniformProbMeasure_def]
    obtain ⟨π, hπ, heq⟩ := exists_isDiscreteCoupling_wassersteinDist_two_sq_eq ξ ζ hw hq
    have hπ0 : π 0 0 = 2⁻¹ := by
      have hs := hπ.sum_snd 0
      simpa [Fintype.sum_unique, Fin.default_eq_zero, Fintype.card_fin] using hs
    have hπ1 : π 1 0 = 2⁻¹ := by
      have hs := hπ.sum_snd 1
      simpa [Fintype.sum_unique, Fin.default_eq_zero, Fintype.card_fin] using hs
    have hsq2 : (TauCeti.wassersteinEDist 2
        (finiteProbMeasure ξ (fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹))
        (finiteProbMeasure ζ q)).toReal ^ 2 = 2 := by
      rw [heq, Fin.sum_univ_two, Fintype.sum_unique, Fintype.sum_unique, Fin.default_eq_zero,
        hπ0, hπ1]
      have hζ0 : ζ 0 = z0 ∨ ζ 0 = z2 := by simpa [R] using hζ 0
      rcases hζ0 with h0 | h2'
      · rw [h0]
        simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, hdist_20]
        norm_num
      · rw [h2']
        simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, hdist_02]
        norm_num
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hsq2]
  have hQ0_mem : finiteProbMeasure (fun _ : Fin 1 ↦ z0) (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
      discreteScenarioDistribs R 1 := by
    refine ⟨1, le_rfl, le_rfl, fun _ ↦ 1, fun _ ↦ z0, ?_, fun _ ↦ by simp [R], rfl⟩
    rw [isWeightVec_iff]
    exact ⟨fun _ ↦ zero_le_one, by simp⟩
  have hcost_sqrt : scenarioReductionCost 2 R 1 (uniformProbMeasure ξ) = Real.sqrt 2 := by
    rw [scenarioReductionCost_def]
    refine IsLeast.csInf_eq ⟨⟨_, hQ0_mem, hQ_val _ hQ0_mem⟩, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact (hQ_val Q hQ).ge
  have hcost_sq : scenarioReductionCost 2 R 1 (uniformProbMeasure ξ) ^ 2 = 2 := by
    rw [hcost_sqrt, Real.sq_sqrt (by positivity)]
  exact ⟨hK₁, hwcss, hcost_sq, by linarith⟩

end NonconvexSharpness

/-! ### 4. Product scenario-set augmentation for sub-population onset parameter $c_2^k$ -/

section OnsetAugmentation

/-- Cardinality of the product onset-parameter grid `κ → Fin m` across sub-populations `κ` with
`m` candidate onset values per sub-population. -/
theorem card_onsetGrid (κ : Type*) [DecidableEq κ] [Fintype κ] (m : ℕ) :
    Fintype.card (κ → Fin m) = m ^ Fintype.card κ := by
  simp

/-- Cardinality of the augmented scenario index type `Ω × (κ → Fin m)` obtained by pairing a base
scenario set `Ω` with `m` onset values across each sub-population in `κ`. -/
theorem card_augmentedScenarios (Ω κ : Type*) [Fintype Ω] [DecidableEq κ] [Fintype κ] (m : ℕ) :
    Fintype.card (Ω × (κ → Fin m)) = Fintype.card Ω * m ^ Fintype.card κ := by
  simp

/-- Rescaled scenario probability `p ωc.1 / m ^ |κ|` on the product scenario space
`Ω × (κ → Fin m)`. -/
def augmentedScenarioProb {Ω κ : Type*} [Fintype κ] (m : ℕ) (p : Ω → ℝ)
    (ωc : Ω × (κ → Fin m)) : ℝ :=
  p ωc.1 / (m : ℝ) ^ Fintype.card κ

/-- Definitional equation for `augmentedScenarioProb`. -/
theorem augmentedScenarioProb_def {Ω κ : Type*} [Fintype κ] (m : ℕ) (p : Ω → ℝ) :
    augmentedScenarioProb (κ := κ) m p = fun ωc ↦ p ωc.1 / (m : ℝ) ^ Fintype.card κ :=
  rfl

@[simp, grind =]
theorem augmentedScenarioProb_apply {Ω κ : Type*} [Fintype κ] (m : ℕ) (p : Ω → ℝ)
    (ωc : Ω × (κ → Fin m)) :
    augmentedScenarioProb m p ωc = p ωc.1 / (m : ℝ) ^ Fintype.card κ :=
  rfl

/-- **Marginal probability recovery.** Summing `augmentedScenarioProb m p (ω, c)`
over all sub-population onset configurations `c : κ → Fin m` (`1 ≤ m`) recovers the base scenario
probability `p ω`. -/
theorem sum_augmentedScenarioProb_snd {Ω κ : Type*} [DecidableEq κ] [Fintype κ] {m : ℕ}
    (hm : 1 ≤ m) (p : Ω → ℝ) (ω : Ω) :
    ∑ c : κ → Fin m, augmentedScenarioProb m p (ω, c) = p ω := by
  have hm0 : (m : ℝ) ^ Fintype.card κ ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hm))
  simp only [augmentedScenarioProb_apply, Finset.sum_const, Finset.card_univ, card_onsetGrid,
    nsmul_eq_mul, Nat.cast_pow]
  exact mul_div_cancel₀ (p ω) hm0

/-- For `1 ≤ m` and any base weight vector `p : Ω → ℝ`, the rescaled product probability vector
`augmentedScenarioProb m p` is a valid weight vector on `Ω × (κ → Fin m)`. -/
theorem isWeightVec_augmentedScenarioProb {Ω κ : Type*} [Fintype Ω] [DecidableEq κ] [Fintype κ]
    {m : ℕ} (hm : 1 ≤ m) {p : Ω → ℝ} (hp : IsWeightVec p) :
    IsWeightVec (augmentedScenarioProb (κ := κ) m p) := by
  rw [isWeightVec_iff]
  refine ⟨fun ωc ↦ div_nonneg (hp.nonneg ωc.1) (by positivity), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [sum_augmentedScenarioProb_snd hm p]
  exact hp.sum_eq_one

/-- First-marginal consistency on finite probability measures: pushing forward the augmented
product scenario measure along `Prod.fst` recovers `finiteProbMeasure ξ p`. -/
theorem fst_finiteProbMeasure_augmentedScenarioProb {Ω κ X Y : Type*} [Fintype Ω] [DecidableEq κ]
    [Fintype κ] [MeasurableSpace X] [MeasurableSpace Y] {m : ℕ} (hm : 1 ≤ m)
    (ξ : Ω → X) (γ : (κ → Fin m) → Y) {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) :
    (finiteProbMeasure (fun ωc : Ω × (κ → Fin m) ↦ (ξ ωc.1, γ ωc.2))
      (augmentedScenarioProb m p)).fst = finiteProbMeasure ξ p := by
  rw [Measure.fst, map_finiteProbMeasure _ _ measurable_fst, finiteProbMeasure_def,
    finiteProbMeasure_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [Function.comp_apply, ← Finset.sum_smul]
  have hnn : ∀ c : κ → Fin m, 0 ≤ augmentedScenarioProb m p (ω, c) :=
    fun _ ↦ div_nonneg (hp ω) (by positivity)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hnn c), sum_augmentedScenarioProb_snd hm p ω]

end OnsetAugmentation

end Papers.arxiv_2307_00032
