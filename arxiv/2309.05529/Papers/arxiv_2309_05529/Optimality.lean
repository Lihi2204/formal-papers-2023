module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassandra Bird, Daniel Williamson, Sabina
   Leonelli, "On the meaning of uncertainty for ethical AI: philosophy and practice",
   arXiv:2309.05529 (v1), https://arxiv.org/abs/2309.05529v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05529.PosteriorBelief
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Optimality, Adjusted Variance, and Covariance Elicitation for Ensemble PBA

Formalization of temporal orthogonal decompositions, $\mathcal{M}$-open Posterior Belief Assessment
(PBA) optimality, adjusted variance and resolved uncertainty bounds, iterative positive-definite
prior covariance elicitation, and a joint three-class Hilbert-space ensemble realization from Bird,
Williamson, and Leonelli, *"On the meaning of uncertainty for ethical AI: philosophy and practice"*
(`arXiv:2309.05529v1`). All results in this module are proved under standard Lean axioms.

## Main declarations

* **Temporal subspace measurability and orthogonal decompositions**:
  * `Papers.arxiv_2309_05529.sampleMeanVec_aiEstimate_mem_subspace`,
    `Papers.arxiv_2309_05529.pbaClassUpdate_mem_subspace`,
    `Papers.arxiv_2309_05529.pbaAssessment_mem_subspace`: membership of class sample means,
    updated class means, and the two-stage PBA in a time-$t$ observable subspace $V_t \subseteq H$.
  * `Papers.arxiv_2309_05529.sub_eq_sub_subspacePrevision_add`,
    `Papers.arxiv_2309_05529.vecInner_sub_subspacePrevision_aiEstimate`,
    `Papers.arxiv_2309_05529.vecNormSq_sub_aiEstimate_eq_add_subspacePrevision`,
    `Papers.arxiv_2309_05529.varMatrix_sub_aiEstimate_eq_add_subspacePrevision`,
    `Papers.arxiv_2309_05529.vecInner_sub_subspacePrevision_pbaAssessment`,
    `Papers.arxiv_2309_05529.vecNormSq_sub_pbaAssessment_eq_add_subspacePrevision`,
    `Papers.arxiv_2309_05529.varMatrix_sub_pbaAssessment_eq_add_subspacePrevision`: orthogonal
    splitting of individual-system and PBA residuals through primitive time-$t$ expectation
    `subspacePrevision V_t X`.
* **Quadratic optimality relative to truth and $\mathcal{M}$-open true belief**:
  * `Papers.arxiv_2309_05529.vecNormSq_sub_adjustedExpectation_le_iff_pbaAssessment`,
    `Papers.arxiv_2309_05529.vecNormSq_sub_pbaAssessment_le_aiEstimate`,
    `Papers.arxiv_2309_05529.norm_sq_sub_pbaAssessment_le_aiEstimate`: equivalence of direct and
    sample-mean PBA error comparisons and unconditional quadratic optimality against every observed
    AI estimate.
  * `Papers.arxiv_2309_05529.pba_mOpen_iff_step1`,
    `Papers.arxiv_2309_05529.pba_mOpen_iff_step2`,
    `Papers.arxiv_2309_05529.pba_mOpen_iff_step3`,
    `Papers.arxiv_2309_05529.pba_mOpen_equivalence_chain`,
    `Papers.arxiv_2309_05529.vecNormSq_subspacePrevision_sub_pbaAssessment_le_aiEstimate`,
    `Papers.arxiv_2309_05529.norm_sq_subspacePrevision_sub_pbaAssessment_le_aiEstimate`:
    four-step $\mathcal{M}$-open equivalence chain and unconditional closeness of `pbaAssessment`
    to `subspacePrevision V_t X`.
* **Adjusted variance, Loewner sandwich, and resolved uncertainty**:
  * `Papers.arxiv_2309_05529.adjustedVariance_pbaClassUpdate_eq_sampleMeanVec`,
    `Papers.arxiv_2309_05529.adjustedVariance_pbaClassUpdate_eq_aiEstimateVec`,
    `Papers.arxiv_2309_05529.adjustedVariance_pbaClassUpdate_eq_blockRowMatrix_add`: equivalence
    and structural decomposition of $\mathrm{Var}_{\mathcal{Z}}(X)$.
  * `adjustedVariance_pbaClassUpdate_sub_varMatrix_discrepancy_posSemidef`,
    `Papers.arxiv_2309_05529.varMatrix_sub_adjustedVariance_pbaClassUpdate_posSemidef`,
    `Papers.arxiv_2309_05529.resolvedUncertainty`,
    `Papers.arxiv_2309_05529.maxResolvableUncertainty`,
    `Papers.arxiv_2309_05529.resolvedUncertainty_bounds`: Loewner variance bounds and diagonal
    proportion bounds $0 \le \mathrm{RU}_r \le \mathrm{MRU}_r \le 1$.
* **Iterative covariance elicitation and three-class ensemble realization**:
  * `Papers.arxiv_2309_05529.kadaneBlock`, `Papers.arxiv_2309_05529.kadaneBlock_posDef`,
    `Papers.arxiv_2309_05529.corrMatrix`, `Papers.arxiv_2309_05529.rescaleCorrelation`,
    `Papers.arxiv_2309_05529.rescaleCorrelation_posDef`,
    `Papers.arxiv_2309_05529.rescaleCorrelation_diag`,
    `Papers.arxiv_2309_05529.londonSouthEastCov`,
    `Papers.arxiv_2309_05529.posDef_londonSouthEastCov`: Kadane block covariance update,
    marginal-variance correlation rescaling, and worked London–South East covariance verification.
  * `Papers.arxiv_2309_05529.exists_three_class_pba_optimality_witness`: joint realization on a
    three-class Hilbert ensemble with sample counts $(1, 2, 1)$ and a proper closed subspace
    $V_t \subsetneq H$ exhibiting strict $\mathcal{M}$-open risk improvement and
    $0 < \mathrm{RU}_r < \mathrm{MRU}_r < 1$.

## Source correspondence

From `MainText.tex`:

* Section 2.3 (`\eqref{orthog1}`, `\eqref{orthog2}`, lines 185–195) and Section 3.1
  (`\eqref{orthog}`, lines 208–214): `sampleMeanVec_aiEstimate_mem_subspace`,
  `pbaClassUpdate_mem_subspace`,
  `pbaAssessment_mem_subspace`, `adjustedExpectation_aiEstimateVec_mem_subspace`,
  `sub_eq_sub_subspacePrevision_add`, `vecInner_sub_subspacePrevision_aiEstimate`,
  `norm_sq_sub_aiEstimate_eq_add_subspacePrevision`,
  `vecNormSq_sub_aiEstimate_eq_add_subspacePrevision`,
  `varMatrix_sub_aiEstimate_eq_add_subspacePrevision`,
  `vecInner_sub_subspacePrevision_pbaAssessment`,
  `norm_sq_sub_pbaAssessment_eq_add_subspacePrevision`,
  `vecNormSq_sub_pbaAssessment_eq_add_subspacePrevision`,
  `varMatrix_sub_pbaAssessment_eq_add_subspacePrevision`.
* Theorem 3.1(i) (, `\eqref{i1}`–`\eqref{i2}`, lines 256–269):
  `vecNormSq_sub_adjustedExpectation_aiEstimateVec_le_aiEstimate`,
  `norm_sq_sub_adjustedExpectation_aiEstimateVec_le_aiEstimate`,
  `vecNormSq_sub_adjustedExpectation_le_iff_pbaAssessment`,
  `norm_sq_sub_adjustedExpectation_le_iff_pbaAssessment`,
  `vecNormSq_sub_pbaAssessment_le_aiEstimate`,
  `norm_sq_sub_pbaAssessment_le_aiEstimate`.
* Theorem 3.1(ii) (, `\eqref{ii1}`–`\eqref{ii4}`, lines 259, 270–282):
  `pba_mOpen_iff_step1`, `pba_mOpen_iff_step2`, `pba_mOpen_iff_step3`,
  `pba_mOpen_equivalence_chain`,
  `vecNormSq_subspacePrevision_sub_pbaAssessment_le_aiEstimate`,
  `norm_sq_subspacePrevision_sub_pbaAssessment_le_aiEstimate`.
* Section 4.4 (`\eqref{adjvar}`, Table , lines 489–518):
  `adjustedVariance_pbaClassUpdate_eq_sampleMeanVec`,
  `adjustedVariance_pbaClassUpdate_eq_aiEstimateVec`,
  `adjustedVariance_pbaClassUpdate_eq_blockRowMatrix_add`,
  `adjustedVariance_pbaClassUpdate_sub_varMatrix_discrepancy_posSemidef`,
  `varMatrix_sub_adjustedVariance_pbaClassUpdate_posSemidef`,
  `varMatrix_discrepancy_le_adjustedVariance_pbaClassUpdate`,
  `adjustedVariance_pbaClassUpdate_le_varMatrix`,
  `resolvedUncertainty`, `maxResolvableUncertainty`,
  `resolvedUncertainty_nonneg`, `resolvedUncertainty_le_maxResolvableUncertainty`,
  `maxResolvableUncertainty_le_one`, `resolvedUncertainty_bounds`.
* Appendix C (`\eqref{iter}`, lines 721–744): `kadaneBlock`, `kadaneBlock_posDef`, `corrMatrix`,
  `rescaleCorrelation`, `rescaleCorrelation_eq_diagonal_mul_corrMatrix`,
  `rescaleCorrelation_posDef`, `rescaleCorrelation_diag`, `londonSouthEastCov`,
  `kadaneBlock_london_southEast_eq`, `posDef_londonSouthEastCov`.

## Formalization Notes

None.
-/

public section

open ProbabilityTheory Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2309_05529

/-! ### 1. Temporal subspace measurability and orthogonal decompositions -/

section TemporalDecompositions

variable {H ι ρ : Type*} {κ : ι → Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every coordinate of `sampleMeanVec (aiEstimate μ R)` belongs to a subspace `V_t` containing all
individual ensemble estimates `aiEstimate μ R a b s`. -/
theorem sampleMeanVec_aiEstimate_mem_subspace [∀ a, Fintype (κ a)]
    {V_t : Submodule ℝ H} {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) (q : ι × ρ) :
    sampleMeanVec (aiEstimate μ R) q ∈ V_t := by
  rw [sampleMeanVec_apply, classSampleMean_apply]
  exact V_t.smul_mem _ (V_t.sum_mem fun b _ ↦ hZV q.1 b q.2)

/-- Every coordinate of `pbaClassUpdate u μ R` belongs to `V_t` whenever `u ∈ V_t` and all
individual ensemble estimates belong to `V_t`. -/
theorem pbaClassUpdate_mem_subspace
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ a, Fintype (κ a)]
    {V_t : Submodule ℝ H} {u : H} (huV : u ∈ V_t)
    {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) (q : ι × ρ) :
    pbaClassUpdate u μ R q ∈ V_t := by
  rw [pbaClassUpdate_def]
  exact adjustedExpectation_mem_subspace huV (sampleMeanVec_aiEstimate_mem_subspace hZV)
    (classMeanVec μ) q

/-- Every coordinate of `pbaAssessment u μ R X` belongs to `V_t` whenever `u ∈ V_t` and all
individual ensemble estimates belong to `V_t`. -/
theorem pbaAssessment_mem_subspace {τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ a, Fintype (κ a)]
    {V_t : Submodule ℝ H} {u : H} (huV : u ∈ V_t)
    {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) (X : τ → H) (t : τ) :
    pbaAssessment u μ R X t ∈ V_t := by
  rw [pbaAssessment_def]
  exact adjustedExpectation_mem_subspace huV (pbaClassUpdate_mem_subspace huV hZV) X t

/-- Every coordinate of `adjustedExpectation u (aiEstimateVec μ R) X` belongs to `V_t` whenever
`u ∈ V_t` and all individual ensemble estimates belong to `V_t`. -/
theorem adjustedExpectation_aiEstimateVec_mem_subspace {τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    {V_t : Submodule ℝ H} {u : H} (huV : u ∈ V_t)
    {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) (X : τ → H) (t : τ) :
    adjustedExpectation u (aiEstimateVec μ R) X t ∈ V_t := by
  refine adjustedExpectation_mem_subspace (Z := aiEstimateVec μ R) huV (fun p ↦ ?_) X t
  rw [aiEstimateVec_apply]
  exact hZV p.1.1 p.1.2 p.2

/-- General additive residual splitting `X - W = (X - subspacePrevision V_t X) +
(subspacePrevision V_t X - W)` through time-$t$ subspace prevision. -/
theorem sub_eq_sub_subspacePrevision_add (V_t : Submodule ℝ H) [V_t.HasOrthogonalProjection]
    (X W : ρ → H) :
    X - W = (X - subspacePrevision V_t X) + (subspacePrevision V_t X - W) := by
  ext r
  simp only [Pi.sub_apply, Pi.add_apply, sub_add_sub_cancel]

/-- Orthogonality in `vecInner` between the unresolvable residual `X - subspacePrevision V_t X`
and `subspacePrevision V_t X - aiEstimate μ R i j`. -/
theorem vecInner_sub_subspacePrevision_aiEstimate [Fintype ρ]
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection]
    (X : ρ → H) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) (i : ι) (j : κ i) :
    vecInner (X - subspacePrevision V_t X) (subspacePrevision V_t X - aiEstimate μ R i j) = 0 :=
  vecInner_sub_subspacePrevision X (fun r ↦ hZV i j r)

/-- Coordinatewise Pythagorean error decomposition for an individual AI estimate
`aiEstimate μ R i j` through `subspacePrevision V_t X`. -/
theorem norm_sq_sub_aiEstimate_eq_add_subspacePrevision
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection]
    (X : ρ → H) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) (i : ι) (j : κ i) (r : ρ) :
    ‖X r - aiEstimate μ R i j r‖ ^ 2 =
      ‖X r - subspacePrevision V_t X r‖ ^ 2 +
        ‖subspacePrevision V_t X r - aiEstimate μ R i j r‖ ^ 2 :=
  norm_sq_sub_eq_add_subspacePrevision X (hZV i j r)

/-- Collection-level Pythagorean `vecNormSq` decomposition for an individual AI estimate
`aiEstimate μ R i j` through `subspacePrevision V_t X`. -/
theorem vecNormSq_sub_aiEstimate_eq_add_subspacePrevision [Fintype ρ]
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection]
    (X : ρ → H) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) (i : ι) (j : κ i) :
    vecNormSq (X - aiEstimate μ R i j) =
      vecNormSq (X - subspacePrevision V_t X) +
        vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j) :=
  vecNormSq_sub_eq_add_subspacePrevision X (fun r ↦ hZV i j r)

/-- Variance-matrix orthogonal decomposition for `X - aiEstimate μ R i j` through
`subspacePrevision V_t X`. -/
theorem varMatrix_sub_aiEstimate_eq_add_subspacePrevision
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection] {u : H} (huV : u ∈ V_t)
    (X : ρ → H) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) (i : ι) (j : κ i) :
    varMatrix u (X - aiEstimate μ R i j) =
      varMatrix u (X - subspacePrevision V_t X) +
        varMatrix u (subspacePrevision V_t X - aiEstimate μ R i j) :=
  varMatrix_sub_eq_add_subspacePrevision huV X (fun r ↦ hZV i j r)

/-- Orthogonality in `vecInner` between `X - subspacePrevision V_t X` and
`subspacePrevision V_t X - pbaAssessment u μ R X`. -/
theorem vecInner_sub_subspacePrevision_pbaAssessment
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ a, Fintype (κ a)]
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection] {u : H} (huV : u ∈ V_t)
    (X : ρ → H) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) :
    vecInner (X - subspacePrevision V_t X) (subspacePrevision V_t X - pbaAssessment u μ R X) = 0 :=
  vecInner_sub_subspacePrevision X (pbaAssessment_mem_subspace huV hZV X)

/-- Coordinatewise Pythagorean error decomposition for `pbaAssessment u μ R X` through
`subspacePrevision V_t X`. -/
theorem norm_sq_sub_pbaAssessment_eq_add_subspacePrevision
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ a, Fintype (κ a)]
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection] {u : H} (huV : u ∈ V_t)
    (X : ρ → H) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) (r : ρ) :
    ‖X r - pbaAssessment u μ R X r‖ ^ 2 =
      ‖X r - subspacePrevision V_t X r‖ ^ 2 +
        ‖subspacePrevision V_t X r - pbaAssessment u μ R X r‖ ^ 2 :=
  norm_sq_sub_eq_add_subspacePrevision X (pbaAssessment_mem_subspace huV hZV X r)

/-- Collection-level Pythagorean `vecNormSq` decomposition for `pbaAssessment u μ R X` through
`subspacePrevision V_t X`. -/
theorem vecNormSq_sub_pbaAssessment_eq_add_subspacePrevision
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ a, Fintype (κ a)]
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection] {u : H} (huV : u ∈ V_t)
    (X : ρ → H) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) :
    vecNormSq (X - pbaAssessment u μ R X) =
      vecNormSq (X - subspacePrevision V_t X) +
        vecNormSq (subspacePrevision V_t X - pbaAssessment u μ R X) :=
  vecNormSq_sub_eq_add_subspacePrevision X (pbaAssessment_mem_subspace huV hZV X)

/-- Variance-matrix orthogonal decomposition for `X - pbaAssessment u μ R X` through
`subspacePrevision V_t X`. -/
theorem varMatrix_sub_pbaAssessment_eq_add_subspacePrevision
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ a, Fintype (κ a)]
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection] {u : H} (huV : u ∈ V_t)
    (X : ρ → H) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t) :
    varMatrix u (X - pbaAssessment u μ R X) =
      varMatrix u (X - subspacePrevision V_t X) +
        varMatrix u (subspacePrevision V_t X - pbaAssessment u μ R X) :=
  varMatrix_sub_eq_add_subspacePrevision huV X (pbaAssessment_mem_subspace huV hZV X)

end TemporalDecompositions

/-! ### 2. Quadratic optimality of PBA relative to truth and $\mathcal{M}$-open true belief -/

section Optimality

variable {H ι ρ : Type*} {κ : ι → Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma adjustedExpectation_unit_apply {ν τ : Type*} [Fintype ν] [DecidableEq ν]
    (u : H) (Z : ν → H) (X : τ → H) (r : τ) :
    adjustedExpectation u Z (fun _ : Unit ↦ X r) () = adjustedExpectation u Z X r := by
  have hcov : ∀ k : ν,
      (covMatrix u (fun _ : Unit ↦ X r) Z * (varMatrix u Z).covariancePseudoInverse) () k =
        (covMatrix u X Z * (varMatrix u Z).covariancePseudoInverse) r k := by
    intro k
    simp [Matrix.mul_apply, covMatrix_apply]
  simp [adjustedExpectation_apply, matAction_apply, hcov]

private lemma norm_sq_sub_adjustedExpectation_apply_le {ν τ : Type*} [Fintype ν] [DecidableEq ν]
    {u : H} (hu : ‖u‖ = 1) (Z : ν → H) (X : τ → H) (r : τ) (c : ℝ) (m : ν → ℝ) :
    ‖X r - adjustedExpectation u Z X r‖ ^ 2 ≤ ‖X r - (c • u + ∑ k : ν, m k • Z k)‖ ^ 2 := by
  let M : Matrix Unit ν ℝ := Matrix.of fun _ k ↦ m k
  have hle := vecNormSq_sub_adjustedExpectation_le hu Z (fun _ : Unit ↦ X r) (fun _ ↦ c) M
  simpa only [vecNormSq_def, Fintype.univ_ofSubsingleton, Finset.sum_singleton, Pi.sub_apply,
    adjustedExpectation_unit_apply, matAction_apply, M, Matrix.of_apply] using hle

private noncomputable def memberProjMatrix
    [DecidableEq ι] [DecidableEq ρ] [∀ a, DecidableEq (κ a)]
    (i : ι) (j : κ i) : Matrix ρ ((Σ a, κ a) × ρ) ℝ :=
  Matrix.of fun r p ↦ if p = (⟨i, j⟩, r) then 1 else 0

private lemma matAction_memberProjMatrix
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (i : ι) (j : κ i) :
    matAction (memberProjMatrix (κ := κ) i j) (aiEstimateVec μ R) = aiEstimate μ R i j := by
  ext r
  rw [matAction_apply, Finset.sum_eq_single (⟨i, j⟩, r)]
  · simp [memberProjMatrix]
  · intro p _ hp
    simp [memberProjMatrix, hp]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Direct ensemble adjustment `adjustedExpectation u (aiEstimateVec μ R) X` has `vecNormSq` error
at most that of any individual AI estimate `aiEstimate μ R i j`. -/
theorem vecNormSq_sub_adjustedExpectation_aiEstimateVec_le_aiEstimate
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    {u : H} (hu : ‖u‖ = 1) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H)
    (X : ρ → H) (i : ι) (j : κ i) :
    vecNormSq (X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
      vecNormSq (X - aiEstimate μ R i j) := by
  have hle := vecNormSq_sub_adjustedExpectation_le hu (aiEstimateVec μ R) X 0
    (memberProjMatrix (κ := κ) i j)
  have hrhs : (fun r ↦ (0 : ρ → ℝ) r • u +
      matAction (memberProjMatrix (κ := κ) i j) (aiEstimateVec μ R) r) = aiEstimate μ R i j := by
    ext r
    rw [Pi.zero_apply, zero_smul, zero_add,
      congrFun (matAction_memberProjMatrix μ R i j) r]
  rwa [hrhs] at hle

/-- Coordinatewise quadratic optimality of `adjustedExpectation u (aiEstimateVec μ R) X` against
any individual AI estimate `aiEstimate μ R i j`. -/
theorem norm_sq_sub_adjustedExpectation_aiEstimateVec_le_aiEstimate
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    {u : H} (hu : ‖u‖ = 1) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H)
    (X : ρ → H) (i : ι) (j : κ i) (r : ρ) :
    ‖X r - adjustedExpectation u (aiEstimateVec μ R) X r‖ ^ 2 ≤
      ‖X r - aiEstimate μ R i j r‖ ^ 2 := by
  have hle := norm_sq_sub_adjustedExpectation_apply_le hu (aiEstimateVec μ R) X r 0
    (fun p ↦ if p = (⟨i, j⟩, r) then 1 else 0)
  have hsum : (0 : ℝ) • u +
      (∑ p : (Σ a, κ a) × ρ,
        (if p = (⟨i, j⟩, r) then (1 : ℝ) else 0) • aiEstimateVec μ R p) =
      aiEstimate μ R i j r := by
    rw [zero_smul, zero_add, Finset.sum_eq_single (⟨i, j⟩, r)]
    · simp
    · intro p _ hp
      simp [hp]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rwa [hsum] at hle

/-- Equivalence between `vecNormSq` optimality of direct ensemble adjustment
`adjustedExpectation u (aiEstimateVec μ R) X` and two-stage `pbaAssessment u μ R X` relative to
any individual AI estimate `aiEstimate μ R i j`. -/
theorem vecNormSq_sub_adjustedExpectation_le_iff_pbaAssessment
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Nonempty (κ a)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (i : ι) (j : κ i) :
    vecNormSq (X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
        vecNormSq (X - aiEstimate μ R i j) ↔
      vecNormSq (X - pbaAssessment u μ R X) ≤ vecNormSq (X - aiEstimate μ R i j) := by
  rw [pbaAssessment_eq_adjustedExpectation_aiEstimateVec hu hR hU hX]

/-- Coordinatewise equivalence between squared-norm optimality of
`adjustedExpectation u (aiEstimateVec μ R) X` and `pbaAssessment u μ R X`. -/
theorem norm_sq_sub_adjustedExpectation_le_iff_pbaAssessment
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Nonempty (κ a)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (i : ι) (j : κ i) (r : ρ) :
    ‖X r - adjustedExpectation u (aiEstimateVec μ R) X r‖ ^ 2 ≤
        ‖X r - aiEstimate μ R i j r‖ ^ 2 ↔
      ‖X r - pbaAssessment u μ R X r‖ ^ 2 ≤ ‖X r - aiEstimate μ R i j r‖ ^ 2 := by
  rw [pbaAssessment_eq_adjustedExpectation_aiEstimateVec hu hR hU hX]

/-- Unconditional `vecNormSq` optimality of the two-stage Posterior Belief Assessment
`pbaAssessment u μ R X` relative to `X` against every observed AI estimate `aiEstimate μ R i j`. -/
theorem vecNormSq_sub_pbaAssessment_le_aiEstimate
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, Nonempty (κ a)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (i : ι) (j : κ i) :
    vecNormSq (X - pbaAssessment u μ R X) ≤ vecNormSq (X - aiEstimate μ R i j) := by
  classical
  exact (vecNormSq_sub_adjustedExpectation_le_iff_pbaAssessment hu hR hU hX i j).mp
    (vecNormSq_sub_adjustedExpectation_aiEstimateVec_le_aiEstimate hu μ R X i j)

/-- Unconditional coordinatewise squared-norm optimality of `pbaAssessment u μ R X r` relative to
`X r` against every observed AI estimate `aiEstimate μ R i j r`. -/
theorem norm_sq_sub_pbaAssessment_le_aiEstimate
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, Nonempty (κ a)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (i : ι) (j : κ i) (r : ρ) :
    ‖X r - pbaAssessment u μ R X r‖ ^ 2 ≤ ‖X r - aiEstimate μ R i j r‖ ^ 2 := by
  classical
  exact (norm_sq_sub_adjustedExpectation_le_iff_pbaAssessment hu hR hU hX i j r).mp
    (norm_sq_sub_adjustedExpectation_aiEstimateVec_le_aiEstimate hu μ R X i j r)

/-- First equivalence step of the $\mathcal{M}$-open optimality proof: decomposing both sides of
the truth-distance inequality around `subspacePrevision V_t X`. -/
theorem pba_mOpen_iff_step1
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection] {u : H} (huV : u ∈ V_t)
    {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t)
    (X : ρ → H) (i : ι) (j : κ i) :
    vecNormSq (X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
        vecNormSq (X - aiEstimate μ R i j) ↔
      vecNormSq (X - subspacePrevision V_t X) +
          vecNormSq (subspacePrevision V_t X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
        vecNormSq (X - subspacePrevision V_t X) +
          vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j) := by
  rw [vecNormSq_sub_eq_add_subspacePrevision X
      (adjustedExpectation_aiEstimateVec_mem_subspace huV hZV X),
    vecNormSq_sub_aiEstimate_eq_add_subspacePrevision X hZV i j]

/-- Second equivalence step of the $\mathcal{M}$-open optimality proof: cancelling the common
unresolvable time-$t$ uncertainty `vecNormSq (X - subspacePrevision V_t X)`. -/
theorem pba_mOpen_iff_step2
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (V_t : Submodule ℝ H) [V_t.HasOrthogonalProjection] (u : H)
    (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H)
    (X : ρ → H) (i : ι) (j : κ i) :
    vecNormSq (X - subspacePrevision V_t X) +
        vecNormSq (subspacePrevision V_t X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
      vecNormSq (X - subspacePrevision V_t X) +
        vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j) ↔
      vecNormSq (subspacePrevision V_t X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
        vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j) :=
  add_le_add_iff_left (vecNormSq (X - subspacePrevision V_t X))

/-- Third equivalence step of the $\mathcal{M}$-open optimality proof: replacing direct ensemble
adjustment `adjustedExpectation u (aiEstimateVec μ R) X` with `pbaAssessment u μ R X` via
sample-mean sufficiency. -/
theorem pba_mOpen_iff_step3
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Nonempty (κ a)]
    (V_t : Submodule ℝ H) [V_t.HasOrthogonalProjection]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (i : ι) (j : κ i) :
    vecNormSq (subspacePrevision V_t X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
        vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j) ↔
      vecNormSq (subspacePrevision V_t X - pbaAssessment u μ R X) ≤
        vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j) := by
  rw [pbaAssessment_eq_adjustedExpectation_aiEstimateVec hu hR hU hX]

/-- Complete four-stage $\mathcal{M}$-open equivalence chain linking distance to truth `X` with
distance to primitive time-$t$ expectation `subspacePrevision V_t X`. -/
theorem pba_mOpen_equivalence_chain
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Nonempty (κ a)]
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection]
    {u : H} (hu : ‖u‖ = 1) (huV : u ∈ V_t)
    {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t)
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (i : ι) (j : κ i) :
    (vecNormSq (X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
        vecNormSq (X - aiEstimate μ R i j) ↔
      vecNormSq (X - subspacePrevision V_t X) +
          vecNormSq (subspacePrevision V_t X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
        vecNormSq (X - subspacePrevision V_t X) +
          vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j)) ∧
    (vecNormSq (X - subspacePrevision V_t X) +
          vecNormSq (subspacePrevision V_t X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
        vecNormSq (X - subspacePrevision V_t X) +
          vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j) ↔
      vecNormSq (subspacePrevision V_t X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
        vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j)) ∧
    (vecNormSq (subspacePrevision V_t X - adjustedExpectation u (aiEstimateVec μ R) X) ≤
        vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j) ↔
      vecNormSq (subspacePrevision V_t X - pbaAssessment u μ R X) ≤
        vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j)) :=
  ⟨pba_mOpen_iff_step1 huV hZV X i j,
   pba_mOpen_iff_step2 V_t u μ R X i j,
   pba_mOpen_iff_step3 V_t hu hR hU hX i j⟩

/-- Unconditional $\mathcal{M}$-open `vecNormSq` optimality: `pbaAssessment u μ R X` is at least as
close to primitive time-$t$ belief `subspacePrevision V_t X` as any individual AI estimate
`aiEstimate μ R i j`. -/
theorem vecNormSq_subspacePrevision_sub_pbaAssessment_le_aiEstimate
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, Nonempty (κ a)]
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection]
    {u : H} (hu : ‖u‖ = 1) (huV : u ∈ V_t)
    {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t)
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (i : ι) (j : κ i) :
    vecNormSq (subspacePrevision V_t X - pbaAssessment u μ R X) ≤
      vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j) := by
  classical
  obtain ⟨h1, h2, h3⟩ := pba_mOpen_equivalence_chain hu huV hZV hR hU hX i j
  exact h3.mp (h2.mp (h1.mp
    (vecNormSq_sub_adjustedExpectation_aiEstimateVec_le_aiEstimate hu μ R X i j)))

/-- Unconditional coordinatewise $\mathcal{M}$-open optimality: for every coordinate `r : ρ`,
`pbaAssessment u μ R X r` is at least as close to `subspacePrevision V_t X r` as any individual AI
estimate `aiEstimate μ R i j r`. -/
theorem norm_sq_subspacePrevision_sub_pbaAssessment_le_aiEstimate
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ a, Fintype (κ a)] [∀ a, Nonempty (κ a)]
    {V_t : Submodule ℝ H} [V_t.HasOrthogonalProjection]
    {u : H} (hu : ‖u‖ = 1) (huV : u ∈ V_t)
    {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hZV : ∀ a b s, aiEstimate μ R a b s ∈ V_t)
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (i : ι) (j : κ i) (r : ρ) :
    ‖subspacePrevision V_t X r - pbaAssessment u μ R X r‖ ^ 2 ≤
      ‖subspacePrevision V_t X r - aiEstimate μ R i j r‖ ^ 2 := by
  have hle := norm_sq_sub_pbaAssessment_le_aiEstimate hu hR hU hX i j r
  rw [norm_sq_sub_pbaAssessment_eq_add_subspacePrevision huV X hZV r,
    norm_sq_sub_aiEstimate_eq_add_subspacePrevision X hZV i j r] at hle
  exact (add_le_add_iff_left _).mp hle

end Optimality

/-! ### 3. Adjusted variance, Loewner sandwich, and resolved uncertainty -/

section AdjustedVarianceAndUncertainty

variable {H ι ρ : Type*} {κ : ι → Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Adjusted variance of `X` given `pbaClassUpdate u μ R` agrees with single-stage adjusted
variance given `sampleMeanVec (aiEstimate μ R)`. -/
theorem adjustedVariance_pbaClassUpdate_eq_sampleMeanVec
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    adjustedVariance u (pbaClassUpdate u μ R) X =
      adjustedVariance u (sampleMeanVec (aiEstimate μ R)) X := by
  rw [← varMatrix_sub_adjustedExpectation_eq hu (pbaClassUpdate u μ R) X, ← pbaAssessment_def,
    pbaAssessment_eq_adjustedExpectation_sampleMeanVec hu hU hX,
    varMatrix_sub_adjustedExpectation_eq hu (sampleMeanVec (aiEstimate μ R)) X]

/-- Adjusted variance of `X` given `pbaClassUpdate u μ R` agrees with full-ensemble adjusted
variance given `aiEstimateVec μ R`. -/
theorem adjustedVariance_pbaClassUpdate_eq_aiEstimateVec
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    adjustedVariance u (pbaClassUpdate u μ R) X =
      adjustedVariance u (aiEstimateVec μ R) X := by
  rw [← varMatrix_sub_adjustedExpectation_eq hu (pbaClassUpdate u μ R) X, ← pbaAssessment_def,
    pbaAssessment_eq_adjustedExpectation_aiEstimateVec hu hR hU hX,
    varMatrix_sub_adjustedExpectation_eq hu (aiEstimateVec μ R) X]

/-- Structural decomposition of the PBA adjusted variance into propagated class-mean adjusted
variance plus unresolvable discrepancy variance `varMatrix u U`. -/
theorem adjustedVariance_pbaClassUpdate_eq_blockRowMatrix_add
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    adjustedVariance u (pbaClassUpdate u μ R) X =
      blockRowMatrix A *
          adjustedVariance u (sampleMeanVec (aiEstimate μ R)) (classMeanVec μ) *
          (blockRowMatrix A)ᵀ +
        varMatrix u U := by
  obtain ⟨hUμ, hUR⟩ := (isUncorrelatedDiscrepancy_iff u μ R U).mp hU
  let Zbar := sampleMeanVec (aiEstimate μ R)
  let D := classMeanVec μ - pbaClassUpdate u μ R
  have hU_μvec : covMatrix u U (classMeanVec μ) = 0 := by
    ext r p
    simpa only [covMatrix_apply, classMeanVec_apply, Matrix.zero_apply] using
      congrFun (congrFun (hUμ p.1) r) p.2
  have hU_Zbar : covMatrix u U Zbar = 0 := by
    ext r q
    have hsum : center u (Zbar q) =
        (Fintype.card (κ q.1) : ℝ)⁻¹ •
          ∑ j : κ q.1, (center u (μ q.1 q.2) + center u (R q.1 j q.2)) := by
      dsimp only [Zbar]
      rw [sampleMeanVec_apply, classSampleMean_apply, center_smul]
      congr 1
      simp only [aiEstimate_apply, center_def, prevision_sum, prevision_add]
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_smul]
      abel
    rw [covMatrix_apply, hsum, inner_smul_right, inner_sum, Matrix.zero_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    have h1 := congrFun (congrFun (hUμ q.1) r) q.2
    have h2 := congrFun (congrFun (hUR q.1 j) r) q.2
    simp only [covMatrix_apply, Matrix.zero_apply] at h1 h2
    rw [inner_add_right, h1, h2, add_zero]
  have hUD : covMatrix u U D = 0 := by
    dsimp only [D]
    rw [pbaClassUpdate_def, covMatrix_sub_right, covMatrix_right_adjustedExpectation hu,
      hU_μvec, hU_Zbar, Matrix.zero_mul, Matrix.zero_mul, sub_self]
  have hsplit : X - pbaAssessment u μ R X = matAction (blockRowMatrix A) D + vecCenter u U := by
    ext r
    have hD : matAction (blockRowMatrix A) D r =
        matAction (blockRowMatrix A) (classMeanVec μ) r -
          matAction (blockRowMatrix A) (pbaClassUpdate u μ R) r :=
      congrFun (matAction_sub_right (blockRowMatrix A) (classMeanVec μ)
        (pbaClassUpdate u μ R)) r
    rw [Pi.sub_apply, pbaAssessment_eq_matAction_pbaClassUpdate_add hu hU hX, hX,
      Pi.add_apply, Pi.add_apply, Pi.add_apply, vecCenter_apply, center_def, hD]
    abel
  have hcov_center : covMatrix u (matAction (blockRowMatrix A) D) (vecCenter u U) = 0 := by
    rw [covMatrix_vecCenter_right hu, covMatrix_matAction_left, ← covMatrix_transpose u U D,
      hUD, Matrix.transpose_zero, Matrix.mul_zero]
  have hvar_center : varMatrix u (vecCenter u U) = varMatrix u U := by
    rw [varMatrix_def, covMatrix_vecCenter_left hu, covMatrix_vecCenter_right hu, ← varMatrix_def]
  rw [← varMatrix_sub_adjustedExpectation_eq hu (pbaClassUpdate u μ R) X, ← pbaAssessment_def,
    hsplit, varMatrix_add_of_covMatrix_eq_zero u hcov_center, varMatrix_matAction, hvar_center]
  dsimp only [D]
  rw [pbaClassUpdate_def, varMatrix_sub_adjustedExpectation_eq hu Zbar (classMeanVec μ)]

/-- Positive semidefiniteness of `adjustedVariance u (pbaClassUpdate u μ R) X - varMatrix u U`,
showing that model discrepancy variance forms a lower bound on residual uncertainty. -/
theorem adjustedVariance_pbaClassUpdate_sub_varMatrix_discrepancy_posSemidef
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    (adjustedVariance u (pbaClassUpdate u μ R) X - varMatrix u U).PosSemidef := by
  rw [adjustedVariance_pbaClassUpdate_eq_blockRowMatrix_add hu hU hX, add_sub_cancel_right]
  have hpsd := (adjustedVariance_posSemidef u (sampleMeanVec (aiEstimate μ R))
    (classMeanVec μ)).mul_mul_conjTranspose_same (blockRowMatrix A)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd

/-- Positive semidefiniteness of `varMatrix u X - adjustedVariance u (pbaClassUpdate u μ R) X`. -/
theorem varMatrix_sub_adjustedVariance_pbaClassUpdate_posSemidef
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (X : ρ → H) :
    (varMatrix u X - adjustedVariance u (pbaClassUpdate u μ R) X).PosSemidef :=
  varMatrix_sub_adjustedVariance_posSemidef u (pbaClassUpdate u μ R) X

/-- Loewner lower bound `varMatrix u U ≤ adjustedVariance u (pbaClassUpdate u μ R) X`. -/
theorem varMatrix_discrepancy_le_adjustedVariance_pbaClassUpdate
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    varMatrix u U ≤ adjustedVariance u (pbaClassUpdate u μ R) X :=
  Matrix.le_iff.mpr (adjustedVariance_pbaClassUpdate_sub_varMatrix_discrepancy_posSemidef hu hU hX)

/-- Loewner upper bound `adjustedVariance u (pbaClassUpdate u μ R) X ≤ varMatrix u X`. -/
theorem adjustedVariance_pbaClassUpdate_le_varMatrix
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (X : ρ → H) :
    adjustedVariance u (pbaClassUpdate u μ R) X ≤ varMatrix u X :=
  Matrix.le_iff.mpr (varMatrix_sub_adjustedVariance_pbaClassUpdate_posSemidef u μ R X)

/-- Proportion of prior marginal variance in coordinate `r` resolved by the Posterior Belief
Assessment: `1 - adjustedVariance u (pbaClassUpdate u μ R) X r r / varMatrix u X r r`. -/
noncomputable def resolvedUncertainty
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (X : ρ → H) : ρ → ℝ :=
  fun r ↦ 1 - adjustedVariance u (pbaClassUpdate u μ R) X r r / varMatrix u X r r

/-- Unfolding equation for `resolvedUncertainty`. -/
theorem resolvedUncertainty_def
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (X : ρ → H) :
    resolvedUncertainty u μ R X =
      fun r ↦ 1 - adjustedVariance u (pbaClassUpdate u μ R) X r r / varMatrix u X r r := by
  rfl

/-- Coordinate evaluation of `resolvedUncertainty`. -/
@[simp, grind =]
theorem resolvedUncertainty_apply
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (X : ρ → H) (r : ρ) :
    resolvedUncertainty u μ R X r =
      1 - adjustedVariance u (pbaClassUpdate u μ R) X r r / varMatrix u X r r := by
  rfl

/-- Maximum proportion of prior marginal variance in coordinate `r` resolvable by observing models
from the ensemble classes: `1 - varMatrix u U r r / varMatrix u X r r`. -/
noncomputable def maxResolvableUncertainty (u : H) (U X : ρ → H) : ρ → ℝ :=
  fun r ↦ 1 - varMatrix u U r r / varMatrix u X r r

/-- Unfolding equation for `maxResolvableUncertainty`. -/
theorem maxResolvableUncertainty_def (u : H) (U X : ρ → H) :
    maxResolvableUncertainty u U X = fun r ↦ 1 - varMatrix u U r r / varMatrix u X r r := by
  rfl

/-- Coordinate evaluation of `maxResolvableUncertainty`. -/
@[simp, grind =]
theorem maxResolvableUncertainty_apply (u : H) (U X : ρ → H) (r : ρ) :
    maxResolvableUncertainty u U X r = 1 - varMatrix u U r r / varMatrix u X r r := by
  rfl

/-- Nonnegativity of `resolvedUncertainty u μ R X r` whenever `0 < varMatrix u X r r`. -/
theorem resolvedUncertainty_nonneg
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) {X : ρ → H} {r : ρ}
    (hpos : 0 < varMatrix u X r r) :
    0 ≤ resolvedUncertainty u μ R X r := by
  rw [resolvedUncertainty_apply, sub_nonneg, div_le_one hpos]
  exact adjustedVariance_diag_le u (pbaClassUpdate u μ R) X r

/-- `resolvedUncertainty` never exceeds `maxResolvableUncertainty` whenever `0 < varMatrix u X r r`
and model discrepancy orthogonality holds. -/
theorem resolvedUncertainty_le_maxResolvableUncertainty
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H} {r : ρ}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (hpos : 0 < varMatrix u X r r) :
    resolvedUncertainty u μ R X r ≤ maxResolvableUncertainty u U X r := by
  have hdiag : 0 ≤ (adjustedVariance u (pbaClassUpdate u μ R) X - varMatrix u U) r r :=
    (adjustedVariance_pbaClassUpdate_sub_varMatrix_discrepancy_posSemidef hu hU hX).diag_nonneg
  rw [Matrix.sub_apply, sub_nonneg] at hdiag
  rw [resolvedUncertainty_apply, maxResolvableUncertainty_apply]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hdiag hpos.le) 1

/-- Upper bound `maxResolvableUncertainty u U X r ≤ 1` whenever `0 < varMatrix u X r r`. -/
theorem maxResolvableUncertainty_le_one (u : H) (U : ρ → H) {X : ρ → H} {r : ρ}
    (hpos : 0 < varMatrix u X r r) :
    maxResolvableUncertainty u U X r ≤ 1 := by
  rw [maxResolvableUncertainty_apply, sub_le_self_iff]
  exact div_nonneg (varMatrix_posSemidef u U).diag_nonneg hpos.le

/-- Combined proportion sandwich `0 ≤ resolvedUncertainty ≤ maxResolvableUncertainty ≤ 1` whenever
`0 < varMatrix u X r r`. -/
theorem resolvedUncertainty_bounds
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H} {r : ρ}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U)
    (hpos : 0 < varMatrix u X r r) :
    0 ≤ resolvedUncertainty u μ R X r ∧
      resolvedUncertainty u μ R X r ≤ maxResolvableUncertainty u U X r ∧
      maxResolvableUncertainty u U X r ≤ 1 :=
  ⟨resolvedUncertainty_nonneg u μ R hpos,
   resolvedUncertainty_le_maxResolvableUncertainty hu hU hX hpos,
   maxResolvableUncertainty_le_one u U hpos⟩

end AdjustedVarianceAndUncertainty

/-! ### 4. Iterative positive-definite covariance elicitation and marginal rescaling -/

section KadaneElicitation

/-- Iterative covariance block matrix extending `U : Matrix m m ℝ` by regression vector `g : m → ℝ`
and conditional variance `v : ℝ` with marginal variance `v + g ⬝ᵥ (U *ᵥ g)`. -/
def kadaneBlock {m : Type*} [Fintype m] (U : Matrix m m ℝ) (g : m → ℝ) (v : ℝ) :
    Matrix (m ⊕ Unit) (m ⊕ Unit) ℝ :=
  Matrix.fromBlocks U (Matrix.of fun i _ ↦ (U *ᵥ g) i) (Matrix.of fun _ j ↦ (U *ᵥ g) j)
    (Matrix.of fun _ _ ↦ v + g ⬝ᵥ (U *ᵥ g))

/-- Unfolding equation for `kadaneBlock`. -/
theorem kadaneBlock_def {m : Type*} [Fintype m] (U : Matrix m m ℝ) (g : m → ℝ) (v : ℝ) :
    kadaneBlock U g v =
      Matrix.fromBlocks U (Matrix.of fun i _ ↦ (U *ᵥ g) i) (Matrix.of fun _ j ↦ (U *ᵥ g) j)
        (Matrix.of fun _ _ ↦ v + g ⬝ᵥ (U *ᵥ g)) := by
  rfl

/-- Positive definiteness of `kadaneBlock U g v` whenever `U` is positive definite and the
conditional variance `v` is strictly positive. -/
theorem kadaneBlock_posDef {m : Type*} [Fintype m] {U : Matrix m m ℝ} {g : m → ℝ} {v : ℝ}
    (hU : U.PosDef) (hv : 0 < v) :
    (kadaneBlock U g v).PosDef := by
  have hUsymm : Uᵀ = U := hU.isHermitian.eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · ext (i | ⟨⟩) (j | ⟨⟩)
    · simpa [kadaneBlock] using congrFun (congrFun hUsymm i) j
    · simp [kadaneBlock]
    · simp [kadaneBlock]
    · simp [kadaneBlock]
  · let x : m → ℝ := z ∘ Sum.inl
    let t : ℝ := z (Sum.inr ())
    have hz_eq : z = Sum.elim x (fun _ : Unit ↦ t) := by
      ext (i | ⟨⟩) <;> rfl
    have hsymm_quad : g ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ (U *ᵥ g) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUsymm, dotProduct_comm]
    have hquad : star z ⬝ᵥ (kadaneBlock U g v *ᵥ z) =
        star (x + t • g) ⬝ᵥ (U *ᵥ (x + t • g)) + t ^ 2 * v := by
      rw [hz_eq, kadaneBlock_def, Matrix.fromBlocks_mulVec]
      have hcol : (Matrix.of fun i (_ : Unit) ↦ (U *ᵥ g) i) *ᵥ (fun _ : Unit ↦ t) =
          t • (U *ᵥ g) := by
        ext i
        simp [Matrix.mulVec, dotProduct, mul_comm]
      have hrow : (Matrix.of fun (_ : Unit) j ↦ (U *ᵥ g) j) *ᵥ x =
          fun _ : Unit ↦ (U *ᵥ g) ⬝ᵥ x := by
        ext ⟨⟩
        simp [Matrix.mulVec, dotProduct]
      have hbot : (Matrix.of fun _ _ : Unit ↦ v + g ⬝ᵥ (U *ᵥ g)) *ᵥ (fun _ : Unit ↦ t) =
          fun _ : Unit ↦ (v + g ⬝ᵥ (U *ᵥ g)) * t := by
        ext ⟨⟩
        simp [Matrix.mulVec, dotProduct]
      have hsum_dot (u₁ v₁ : m → ℝ) (u₂ v₂ : Unit → ℝ) :
          Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ () * v₂ () := by
        simp [dotProduct, Fintype.sum_sum_type]
      rw [star_trivial, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr,
        hcol, hrow, hbot, hsum_dot]
      simp only [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm_quad,
        dotProduct_comm (U *ᵥ g) x]
      ring
    rw [hquad]
    by_cases ht : t = 0
    · have hx : x ≠ 0 := by
        intro hx0
        apply hz
        rw [hz_eq, hx0, ht]
        ext (i | ⟨⟩) <;> rfl
      rw [ht, zero_smul, add_zero, sq, zero_mul, zero_mul, add_zero]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hU).2 hx
    · have hnonneg : 0 ≤ star (x + t • g) ⬝ᵥ (U *ᵥ (x + t • g)) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hU.posSemidef).2 (x + t • g)
      have htpos : 0 < t ^ 2 * v := mul_pos (sq_pos_of_ne_zero ht) hv
      linarith

/-- Underlying correlation matrix associated with covariance matrix `U`, normalizing entry `(i, j)`
by `Real.sqrt (U i i) * Real.sqrt (U j j)`. -/
noncomputable def corrMatrix {m : Type*} (U : Matrix m m ℝ) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ U i j / (Real.sqrt (U i i) * Real.sqrt (U j j))

/-- Unfolding equation for `corrMatrix`. -/
theorem corrMatrix_def {m : Type*} (U : Matrix m m ℝ) :
    corrMatrix U = Matrix.of fun i j ↦ U i j / (Real.sqrt (U i i) * Real.sqrt (U j j)) := by
  rfl

/-- Entrywise evaluation of `corrMatrix`. -/
@[simp, grind =]
theorem corrMatrix_apply {m : Type*} (U : Matrix m m ℝ) (i j : m) :
    corrMatrix U i j = U i j / (Real.sqrt (U i i) * Real.sqrt (U j j)) := by
  rfl

/-- Covariance matrix obtained by rescaling the correlation structure of `U` to prescribed marginal
standard deviations `σ : m → ℝ`. -/
noncomputable def rescaleCorrelation {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℝ) (σ : m → ℝ) : Matrix m m ℝ :=
  Matrix.diagonal (fun i ↦ σ i / Real.sqrt (U i i)) * U *
    Matrix.diagonal (fun i ↦ σ i / Real.sqrt (U i i))

/-- Unfolding equation for `rescaleCorrelation`. -/
theorem rescaleCorrelation_def {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℝ) (σ : m → ℝ) :
    rescaleCorrelation U σ =
      Matrix.diagonal (fun i ↦ σ i / Real.sqrt (U i i)) * U *
        Matrix.diagonal (fun i ↦ σ i / Real.sqrt (U i i)) := by
  rfl

/-- Entrywise evaluation of `rescaleCorrelation`. -/
@[simp, grind =]
theorem rescaleCorrelation_apply {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℝ) (σ : m → ℝ) (i j : m) :
    rescaleCorrelation U σ i j =
      (σ i / Real.sqrt (U i i)) * U i j * (σ j / Real.sqrt (U j j)) := by
  simp [rescaleCorrelation_def, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]

/-- `rescaleCorrelation U σ` coincides with sandwiching `corrMatrix U` by `Matrix.diagonal σ`
whenever `U` has strictly positive diagonal variances. -/
theorem rescaleCorrelation_eq_diagonal_mul_corrMatrix {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} (hU : ∀ i, 0 < U i i) (σ : m → ℝ) :
    rescaleCorrelation U σ = Matrix.diagonal σ * corrMatrix U * Matrix.diagonal σ := by
  ext i j
  have hi : Real.sqrt (U i i) ≠ 0 := (Real.sqrt_pos.mpr (hU i)).ne'
  have hj : Real.sqrt (U j j) ≠ 0 := (Real.sqrt_pos.mpr (hU j)).ne'
  simp only [rescaleCorrelation_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, corrMatrix_apply]
  field_simp [hi, hj]

/-- Positive definiteness is preserved under marginal-variance correlation rescaling by strictly
positive standard deviations `σ`. -/
theorem rescaleCorrelation_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} {σ : m → ℝ} (hU : U.PosDef) (hσ : ∀ i, 0 < σ i) :
    (rescaleCorrelation U σ).PosDef := by
  let d : m → ℝ := fun i ↦ σ i / Real.sqrt (U i i)
  have hd_pos : ∀ i, 0 < d i := fun i ↦
    div_pos (hσ i) (Real.sqrt_pos.mpr (hU.diag_pos))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [rescaleCorrelation_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, star_trivial, hU.isHermitian.eq,
      Matrix.mul_assoc]
  · have hdx : Matrix.diagonal d *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      ext i
      have hi := congrFun h0 i
      rw [Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (hd_pos i).ne'
    have hquad : star x ⬝ᵥ (rescaleCorrelation U σ *ᵥ x) =
        star (Matrix.diagonal d *ᵥ x) ⬝ᵥ (U *ᵥ (Matrix.diagonal d *ᵥ x)) := by
      rw [rescaleCorrelation_def, star_trivial, star_trivial, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.diagonal_transpose]
    rw [hquad]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hU).2 hdx

/-- Diagonal entries of `rescaleCorrelation U σ` equal the target marginal variances `σ i ^ 2`
whenever `U` is positive definite. -/
theorem rescaleCorrelation_diag {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} (hU : U.PosDef) (σ : m → ℝ) (i : m) :
    rescaleCorrelation U σ i i = σ i ^ 2 := by
  have hii : 0 < U i i := hU.diag_pos
  have hsq : Real.sqrt (U i i) * Real.sqrt (U i i) = U i i := Real.mul_self_sqrt hii.le
  rw [rescaleCorrelation_apply]
  calc (σ i / Real.sqrt (U i i)) * U i i * (σ i / Real.sqrt (U i i))
      = σ i ^ 2 * (U i i / (Real.sqrt (U i i) * Real.sqrt (U i i))) := by ring
    _ = σ i ^ 2 * (U i i / U i i) := by rw [hsq]
    _ = σ i ^ 2 := by rw [div_self hii.ne', mul_one]

/-- Worked $2 \times 2$ London and South East prior covariance matrix elicited from $U_1 = 40000$,
$g_2 = 0.2$, and conditional variance $5625$. -/
def londonSouthEastCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(40000 : ℝ), 8000], ![8000, 7225]]

/-- Unfolding equation for `londonSouthEastCov`. -/
theorem londonSouthEastCov_def :
    londonSouthEastCov = Matrix.of ![![(40000 : ℝ), 8000], ![8000, 7225]] := by
  rfl

/-- Canonical bijection identifying `Fin 1 ⊕ Unit` with `Fin 2`. -/
def finOneSumUnitEquiv : Fin 1 ⊕ Unit ≃ Fin 2 where
  toFun
    | Sum.inl _ => 0
    | Sum.inr () => 1
  invFun
    | ⟨0, _⟩ => Sum.inl 0
    | ⟨1, _⟩ => Sum.inr ()
  left_inv
    | Sum.inl ⟨0, _⟩ => rfl
    | Sum.inr () => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Reindexing `kadaneBlock !![40000] ![0.2] 5625` to `Fin 2` yields `londonSouthEastCov`. -/
theorem kadaneBlock_london_southEast_eq :
    Matrix.reindex finOneSumUnitEquiv finOneSumUnitEquiv
        (kadaneBlock (Matrix.of ![![(40000 : ℝ)]]) ![(0.2 : ℝ)] 5625) =
      londonSouthEastCov := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [finOneSumUnitEquiv, kadaneBlock_def, londonSouthEastCov_def,
      Matrix.mulVec, dotProduct] <;>
    norm_num

/-- Positive definiteness of the worked London–South East covariance matrix `londonSouthEastCov`. -/
theorem posDef_londonSouthEastCov : londonSouthEastCov.PosDef := by
  have hU1 : (Matrix.of ![![(40000 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.of_apply]
    change 0 < x 0 * (40000 * x 0)
    nlinarith
  have hblk : (kadaneBlock (Matrix.of ![![(40000 : ℝ)]]) ![(0.2 : ℝ)] 5625).PosDef :=
    kadaneBlock_posDef hU1 (by norm_num)
  rw [← kadaneBlock_london_southEast_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [finOneSumUnitEquiv, kadaneBlock_def]
  · let z : Fin 1 ⊕ Unit → ℝ := y ∘ finOneSumUnitEquiv
    have hz : z ≠ 0 := fun h0 ↦ hy (funext fun i ↦ by
      have hi := congrFun h0 (finOneSumUnitEquiv.symm i)
      simpa [z] using hi)
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hblk).2 hz
    have heq : star y ⬝ᵥ (Matrix.reindex finOneSumUnitEquiv finOneSumUnitEquiv
        (kadaneBlock (Matrix.of ![![(40000 : ℝ)]]) ![(0.2 : ℝ)] 5625) *ᵥ y) =
        star z ⬝ᵥ (kadaneBlock (Matrix.of ![![(40000 : ℝ)]]) ![(0.2 : ℝ)] 5625 *ᵥ z) := by
      simp [z, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fintype.sum_sum_type,
        finOneSumUnitEquiv]
    rwa [heq]

end KadaneElicitation

/-! ### 5. Joint three-class Hilbert-space ensemble realization -/

section NonVacuityWitness

private abbrev witnessSampleIdx (i : Fin 3) : Type :=
  Fin (if i = 1 then 2 else 1)

private instance instNeZeroWitnessSampleCount (i : Fin 3) :
    NeZero (if i = 1 then 2 else 1) := by
  fin_cases i <;> exact ⟨by decide⟩

private abbrev witnessBasisIdx : Type :=
  Unit ⊕ (Fin 3 × Fin 2) ⊕ ((Σ i : Fin 3, witnessSampleIdx i) × Fin 2) ⊕ Fin 2

private abbrev witnessHilbert : Type :=
  EuclideanSpace ℝ witnessBasisIdx

private noncomputable def witnessBasis (b : witnessBasisIdx) : witnessHilbert :=
  EuclideanSpace.single b 1

private lemma witnessBasis_norm : ∀ b : witnessBasisIdx, ‖witnessBasis b‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := witnessBasisIdx)).1

private lemma witnessBasis_inner (a b : witnessBasisIdx) :
    ⟪witnessBasis a, witnessBasis b⟫_ℝ = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), real_inner_self_eq_norm_sq,
      witnessBasis_norm a, one_pow]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hab h)]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := witnessBasisIdx)).2 hab

private lemma witnessBasis_inner_of_ne {a b : witnessBasisIdx} (h : a ≠ b) :
    ⟪witnessBasis a, witnessBasis b⟫_ℝ = 0 := by
  rw [witnessBasis_inner, ite_eq_right_iff.mpr fun hab ↦ False.elim (h hab)]

private lemma witnessBasis_inner_self (a : witnessBasisIdx) :
    ⟪witnessBasis a, witnessBasis a⟫_ℝ = 1 := by
  rw [witnessBasis_inner, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

private noncomputable def witnessUnit : witnessHilbert :=
  witnessBasis (Sum.inl ())

private noncomputable def witnessMu (i : Fin 3) (r : Fin 2) : witnessHilbert :=
  witnessBasis (Sum.inr (Sum.inl (i, r)))

private noncomputable def witnessRes (i : Fin 3) (j : witnessSampleIdx i) (r : Fin 2) :
    witnessHilbert :=
  witnessBasis (Sum.inr (Sum.inr (Sum.inl (⟨i, j⟩, r))))

private noncomputable def witnessDiscrepancy (r : Fin 2) : witnessHilbert :=
  witnessBasis (Sum.inr (Sum.inr (Sum.inr r)))

private def witnessA : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ 1

private noncomputable def witnessTarget : Fin 2 → witnessHilbert :=
  matAction (blockRowMatrix witnessA) (classMeanVec witnessMu) + witnessDiscrepancy

private noncomputable def witnessSubspace : Submodule ℝ witnessHilbert :=
  (ℝ ∙ witnessDiscrepancy 0)ᗮ

private lemma witnessPrevision_basis_inr {b : (Fin 3 × Fin 2) ⊕
    ((Σ i : Fin 3, witnessSampleIdx i) × Fin 2) ⊕ Fin 2} :
    prevision witnessUnit (witnessBasis (Sum.inr b)) = 0 := by
  rw [prevision_def, witnessUnit, witnessBasis_inner_of_ne Sum.inr_ne_inl]

private lemma witnessCenter_basis_inr {b : (Fin 3 × Fin 2) ⊕
    ((Σ i : Fin 3, witnessSampleIdx i) × Fin 2) ⊕ Fin 2} :
    center witnessUnit (witnessBasis (Sum.inr b)) = witnessBasis (Sum.inr b) := by
  rw [center_def, witnessPrevision_basis_inr, zero_smul, sub_zero]

private lemma witnessIsCoExchangeable :
    IsCoExchangeableResidual witnessUnit witnessMu witnessRes := by
  rw [isCoExchangeableResidual_iff]
  refine ⟨fun i j ↦ ?_, fun k i j ↦ ?_, fun i₁ j₁ i₂ j₂ hne ↦ ?_, fun i j₁ j₂ ↦ ?_⟩
  · ext r
    rw [vecPrevision_apply, witnessRes, witnessPrevision_basis_inr, Pi.zero_apply]
  · ext r s
    rw [covMatrix_apply, witnessMu, witnessRes, witnessCenter_basis_inr, witnessCenter_basis_inr,
      witnessBasis_inner_of_ne (by simp), Matrix.zero_apply]
  · ext r s
    have hneq : ((⟨i₁, j₁⟩ : Σ a, witnessSampleIdx a), r) ≠ (⟨i₂, j₂⟩, s) :=
      fun h ↦ hne (congrArg Prod.fst h)
    rw [covMatrix_apply, witnessRes, witnessRes, witnessCenter_basis_inr, witnessCenter_basis_inr,
      witnessBasis_inner_of_ne (by simp [hneq]), Matrix.zero_apply]
  · ext r s
    simp only [varMatrix_apply, witnessRes, witnessCenter_basis_inr, witnessBasis_inner]
    by_cases hrs : r = s <;> simp [hrs]

private lemma witnessIsUncorrelated :
    IsUncorrelatedDiscrepancy witnessUnit witnessMu witnessRes witnessDiscrepancy := by
  rw [isUncorrelatedDiscrepancy_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · ext r s
    rw [covMatrix_apply, witnessDiscrepancy, witnessMu, witnessCenter_basis_inr,
      witnessCenter_basis_inr, witnessBasis_inner_of_ne (by simp), Matrix.zero_apply]
  · ext r s
    rw [covMatrix_apply, witnessDiscrepancy, witnessRes, witnessCenter_basis_inr,
      witnessCenter_basis_inr, witnessBasis_inner_of_ne (by simp), Matrix.zero_apply]

private lemma witnessVarClassMeanVec :
    varMatrix witnessUnit (classMeanVec witnessMu) = 1 := by
  ext p q
  simp only [varMatrix_apply, classMeanVec_apply, witnessMu, witnessCenter_basis_inr,
    witnessBasis_inner, Matrix.one_apply]
  by_cases hpq : p = q <;> simp [hpq]

private lemma witnessVarDiscrepancy :
    varMatrix witnessUnit witnessDiscrepancy = 1 := by
  ext r s
  simp only [varMatrix_apply, witnessDiscrepancy, witnessCenter_basis_inr,
    witnessBasis_inner, Matrix.one_apply]
  by_cases hrs : r = s <;> simp [hrs]

private lemma witnessVarTarget :
    varMatrix witnessUnit witnessTarget = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hX : witnessTarget =
      matAction (blockRowMatrix witnessA) (classMeanVec witnessMu) + witnessDiscrepancy := rfl
  rw [varMatrix_eq_blockRowMatrix_mul_varMatrix_add witnessIsUncorrelated hX,
    witnessVarClassMeanVec, witnessVarDiscrepancy, Matrix.mul_one]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, witnessA] <;>
    norm_num

private lemma witnessCenter_classSampleMean (i : Fin 3) (r : Fin 2) :
    center witnessUnit (classSampleMean (aiEstimate witnessMu witnessRes) i r) =
      witnessMu i r +
        (Fintype.card (witnessSampleIdx i) : ℝ)⁻¹ •
          ∑ j : witnessSampleIdx i, witnessRes i j r := by
  have hn : (Fintype.card (witnessSampleIdx i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [classSampleMean_apply, aiEstimate_apply, witnessMu, witnessRes, center_def,
    prevision_smul, prevision_sum, prevision_add, witnessPrevision_basis_inr, add_zero,
    Finset.sum_const_zero, mul_zero, zero_smul, sub_zero, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn, one_smul]

private lemma witnessVarSampleMeanVec :
    varMatrix witnessUnit (sampleMeanVec (aiEstimate witnessMu witnessRes)) =
      Matrix.diagonal (fun q : Fin 3 × Fin 2 ↦ if q.1 = 1 then (3 / 2 : ℝ) else 2) := by
  ext ⟨i, r⟩ ⟨k, s⟩
  rw [varMatrix_apply, sampleMeanVec_apply, sampleMeanVec_apply, ← covMatrix_apply]
  by_cases hik : i = k
  · subst hik
    let j0 : witnessSampleIdx i := 0
    have hvarR : varMatrix witnessUnit (witnessRes i j0) = 1 := by
      ext a b
      simp only [varMatrix_apply, witnessRes, witnessCenter_basis_inr, witnessBasis_inner,
        Matrix.one_apply]
      by_cases hab : a = b <;> simp [hab]
    have hvarμ : varMatrix witnessUnit (witnessMu i) = 1 := by
      ext a b
      simp only [varMatrix_apply, witnessMu, witnessCenter_basis_inr, witnessBasis_inner,
        Matrix.one_apply]
      by_cases hab : a = b <;> simp [hab]
    change varMatrix witnessUnit (classSampleMean (aiEstimate witnessMu witnessRes) i) r s = _
    rw [varMatrix_classSampleMean witnessIsCoExchangeable i j0, hvarμ, hvarR]
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      simp [witnessSampleIdx] <;>
      norm_num
  · have hne_pq : (i, r) ≠ (k, s) := fun h ↦ hik (congrArg Prod.fst h)
    rw [covMatrix_apply, witnessCenter_classSampleMean, witnessCenter_classSampleMean,
      Matrix.diagonal_apply_ne _ hne_pq]
    have hμ_μ : ⟪witnessMu i r, witnessMu k s⟫_ℝ = 0 := by
      rw [witnessMu, witnessMu, witnessBasis_inner_of_ne (by simp [hik])]
    have hμ_R : ∀ l : witnessSampleIdx k, ⟪witnessMu i r, witnessRes k l s⟫_ℝ = 0 := fun l ↦ by
      rw [witnessMu, witnessRes, witnessBasis_inner_of_ne (by simp)]
    have hR_μ : ∀ j : witnessSampleIdx i, ⟪witnessRes i j r, witnessMu k s⟫_ℝ = 0 := fun j ↦ by
      rw [witnessRes, witnessMu, witnessBasis_inner_of_ne (by simp)]
    have hR_R : ∀ (j : witnessSampleIdx i) (l : witnessSampleIdx k),
        ⟪witnessRes i j r, witnessRes k l s⟫_ℝ = 0 := fun j l ↦ by
      have hne_sig : ((⟨i, j⟩ : Σ a, witnessSampleIdx a), r) ≠ (⟨k, l⟩, s) :=
        fun h ↦ hik (congrArg Sigma.fst (congrArg Prod.fst h))
      rw [witnessRes, witnessRes, witnessBasis_inner_of_ne (by simp [hne_sig])]
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      sum_inner, inner_sum, hμ_μ, hμ_R, hR_μ, hR_R]

private lemma witnessAdjustedVarianceTarget :
    adjustedVariance witnessUnit (pbaClassUpdate witnessUnit witnessMu witnessRes) witnessTarget =
      (7 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let Zbar := sampleMeanVec (aiEstimate witnessMu witnessRes)
  let dinv : Fin 3 × Fin 2 → ℝ := fun q ↦ if q.1 = 1 then (2 / 3 : ℝ) else 1 / 2
  have hpinv : (varMatrix witnessUnit Zbar).covariancePseudoInverse = Matrix.diagonal dinv := by
    refine (Matrix.eq_covariancePseudoInverse_of_penrose (varMatrix_posSemidef witnessUnit Zbar)
      ?_ ?_ ?_ ?_).symm
    · rw [witnessVarSampleMeanVec, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext ⟨i, r⟩ ⟨k, s⟩
      fin_cases i <;> fin_cases k <;> fin_cases r <;> fin_cases s <;>
        simp [dinv]
    · rw [witnessVarSampleMeanVec, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext ⟨i, r⟩ ⟨k, s⟩
      fin_cases i <;> fin_cases k <;> fin_cases r <;> fin_cases s <;>
        simp [dinv]
    · rw [witnessVarSampleMeanVec, Matrix.IsHermitian, Matrix.conjTranspose_mul,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose, star_trivial, star_trivial,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext p q
      by_cases hpq : p = q <;> simp [hpq, mul_comm]
    · rw [witnessVarSampleMeanVec, Matrix.IsHermitian, Matrix.conjTranspose_mul,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose, star_trivial, star_trivial,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext p q
      by_cases hpq : p = q <;> simp [hpq, mul_comm]
  have hcov_μZ : covMatrix witnessUnit (classMeanVec witnessMu) Zbar = 1 := by
    ext p q
    dsimp only [Zbar]
    rw [covMatrix_apply, Matrix.one_apply, classMeanVec_apply, sampleMeanVec_apply,
      witnessCenter_classSampleMean, witnessMu, witnessCenter_basis_inr, inner_add_right,
      inner_smul_right, inner_sum]
    have hres0 : (∑ j : witnessSampleIdx q.1,
        ⟪witnessBasis (Sum.inr (Sum.inl p)), witnessRes q.1 j q.2⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [witnessRes, witnessBasis_inner_of_ne (by simp)]
    rw [hres0, mul_zero, add_zero, witnessMu, witnessBasis_inner]
    by_cases hpq : p = q <;> simp [hpq]
  have hadj_μ : adjustedVariance witnessUnit Zbar (classMeanVec witnessMu) =
      Matrix.diagonal (fun q : Fin 3 × Fin 2 ↦ 1 - dinv q) := by
    rw [adjustedVariance_def, witnessVarClassMeanVec, ← covMatrix_transpose witnessUnit
      (classMeanVec witnessMu) Zbar, hcov_μZ, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, hpinv]
    ext p q
    by_cases hpq : p = q <;> simp [hpq]
  have hu : ‖witnessUnit‖ = 1 := witnessBasis_norm (Sum.inl ())
  have hX : witnessTarget =
      matAction (blockRowMatrix witnessA) (classMeanVec witnessMu) + witnessDiscrepancy := rfl
  rw [adjustedVariance_pbaClassUpdate_eq_blockRowMatrix_add hu witnessIsUncorrelated hX,
    hadj_μ, witnessVarDiscrepancy]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      witnessA, dinv, Matrix.diagonal_apply] <;>
    norm_num

private lemma witnessTarget_apply (r : Fin 2) :
    witnessTarget r = witnessMu 0 r + witnessMu 1 r + witnessMu 2 r + witnessDiscrepancy r := by
  rw [witnessTarget, Pi.add_apply, matAction_blockRowMatrix, Finset.sum_apply,
    Fin.sum_univ_three]
  have h1 : ∀ i : Fin 3, matAction (witnessA i) (witnessMu i) r = witnessMu i r := fun i ↦ by
    rw [witnessA, matAction_one]
  simp only [h1, add_assoc]

private lemma witnessSubspace_mem_unit : witnessUnit ∈ witnessSubspace := by
  rw [witnessSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left, witnessUnit,
    witnessDiscrepancy, witnessBasis_inner_of_ne Sum.inl_ne_inr]

private lemma witnessSubspace_mem_mu (i : Fin 3) (r : Fin 2) :
    witnessMu i r ∈ witnessSubspace := by
  rw [witnessSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left, witnessMu,
    witnessDiscrepancy, witnessBasis_inner_of_ne (by simp)]

private lemma witnessSubspace_mem_aiEstimate (a : Fin 3) (b : witnessSampleIdx a) (s : Fin 2) :
    aiEstimate witnessMu witnessRes a b s ∈ witnessSubspace := by
  rw [aiEstimate_apply]
  refine witnessSubspace.add_mem (witnessSubspace_mem_mu a s) ?_
  rw [witnessSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left, witnessRes,
    witnessDiscrepancy, witnessBasis_inner_of_ne (by simp)]

private lemma witnessSubspace_lt_top : witnessSubspace < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem : witnessDiscrepancy 0 ∈ witnessSubspace := htop ▸ Submodule.mem_top
  rw [witnessSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left, witnessDiscrepancy,
    witnessBasis_inner_self] at hmem
  exact one_ne_zero hmem

private lemma witnessUnresolvableNormSq :
    vecNormSq (witnessTarget - subspacePrevision witnessSubspace witnessTarget) = 1 := by
  let S0 : witnessHilbert := witnessMu 0 0 + witnessMu 1 0 + witnessMu 2 0
  have hS0_mem : S0 ∈ witnessSubspace :=
    witnessSubspace.add_mem
      (witnessSubspace.add_mem (witnessSubspace_mem_mu 0 0) (witnessSubspace_mem_mu 1 0))
      (witnessSubspace_mem_mu 2 0)
  have hproj_U0 : witnessSubspace.starProjection (witnessDiscrepancy 0) = 0 := by
    let p := witnessSubspace.starProjection (witnessDiscrepancy 0)
    have hp_mem : p ∈ witnessSubspace := witnessSubspace.starProjection_apply_mem _
    have hp_orth : ⟪p, witnessDiscrepancy 0⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp hp_mem
    have hp_self : ⟪p, p⟫_ℝ = 0 := by
      have h1 := witnessSubspace.inner_starProjection_left_eq_right p (witnessDiscrepancy 0)
      rw [witnessSubspace.starProjection_eq_self_iff.mpr hp_mem, hp_orth] at h1
      exact h1.symm
    exact inner_self_eq_zero.mp hp_self
  have hproj0 : witnessSubspace.starProjection (witnessTarget 0) = S0 := by
    rw [witnessTarget_apply 0, show witnessMu 0 0 + witnessMu 1 0 + witnessMu 2 0 +
        witnessDiscrepancy 0 = S0 + witnessDiscrepancy 0 by rfl, map_add,
      witnessSubspace.starProjection_eq_self_iff.mpr hS0_mem, hproj_U0, add_zero]
  have hU1_mem : witnessDiscrepancy 1 ∈ witnessSubspace := by
    rw [witnessSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left, witnessDiscrepancy,
      witnessDiscrepancy, witnessBasis_inner_of_ne (by decide)]
  have hT1_mem : witnessTarget 1 ∈ witnessSubspace := by
    rw [witnessTarget_apply 1]
    exact witnessSubspace.add_mem
      (witnessSubspace.add_mem
        (witnessSubspace.add_mem (witnessSubspace_mem_mu 0 1) (witnessSubspace_mem_mu 1 1))
        (witnessSubspace_mem_mu 2 1))
      hU1_mem
  have hproj1 : witnessSubspace.starProjection (witnessTarget 1) = witnessTarget 1 :=
    witnessSubspace.starProjection_eq_self_iff.mpr hT1_mem
  have hdiff0 : witnessTarget 0 - subspacePrevision witnessSubspace witnessTarget 0 =
      witnessDiscrepancy 0 := by
    rw [subspacePrevision_apply, hproj0, witnessTarget_apply 0]
    dsimp only [S0]
    abel
  have hdiff1 : witnessTarget 1 - subspacePrevision witnessSubspace witnessTarget 1 = 0 := by
    rw [subspacePrevision_apply, hproj1, sub_self]
  rw [vecNormSq_def, Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply, hdiff0, hdiff1,
    witnessDiscrepancy, witnessBasis_norm, norm_zero]
  norm_num

private lemma witnessAiEstimateErrorNormSq (i : Fin 3) (j : witnessSampleIdx i) :
    vecNormSq (witnessTarget - aiEstimate witnessMu witnessRes i j) = 8 := by
  have hcoord : ∀ r : Fin 2, ‖witnessTarget r - aiEstimate witnessMu witnessRes i j r‖ ^ 2 = 4 := by
    intro r
    match i, j with
    | ⟨0, _⟩, j =>
      change ‖witnessTarget r - aiEstimate witnessMu witnessRes 0 j r‖ ^ 2 = 4
      rw [← real_inner_self_eq_norm_sq, witnessTarget_apply r, aiEstimate_apply]
      have hsub : witnessMu 0 r + witnessMu 1 r + witnessMu 2 r + witnessDiscrepancy r -
          (witnessMu 0 r + witnessRes 0 j r) =
          (witnessMu 1 r + witnessMu 2 r) + (witnessDiscrepancy r - witnessRes 0 j r) := by abel
      rw [hsub]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        witnessMu, witnessDiscrepancy, witnessRes, witnessBasis_inner]
      simp
      norm_num
    | ⟨1, _⟩, j =>
      change ‖witnessTarget r - aiEstimate witnessMu witnessRes 1 j r‖ ^ 2 = 4
      rw [← real_inner_self_eq_norm_sq, witnessTarget_apply r, aiEstimate_apply]
      have hsub : witnessMu 0 r + witnessMu 1 r + witnessMu 2 r + witnessDiscrepancy r -
          (witnessMu 1 r + witnessRes 1 j r) =
          (witnessMu 0 r + witnessMu 2 r) + (witnessDiscrepancy r - witnessRes 1 j r) := by abel
      rw [hsub]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        witnessMu, witnessDiscrepancy, witnessRes, witnessBasis_inner]
      simp
      norm_num
    | ⟨2, _⟩, j =>
      change ‖witnessTarget r - aiEstimate witnessMu witnessRes 2 j r‖ ^ 2 = 4
      rw [← real_inner_self_eq_norm_sq, witnessTarget_apply r, aiEstimate_apply]
      have hsub : witnessMu 0 r + witnessMu 1 r + witnessMu 2 r + witnessDiscrepancy r -
          (witnessMu 2 r + witnessRes 2 j r) =
          (witnessMu 0 r + witnessMu 1 r) + (witnessDiscrepancy r - witnessRes 2 j r) := by abel
      rw [hsub]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        witnessMu, witnessDiscrepancy, witnessRes, witnessBasis_inner]
      simp
      norm_num
  rw [vecNormSq_def, Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply, hcoord 0, hcoord 1]
  norm_num

/-- Joint realization on a genuine three-class Hilbert-space ensemble (`Fin 3`, sample sizes
`1, 2, 1`, two-dimensional target `Fin 2`, and a proper closed subspace `V_t < ⊤`) satisfying all
co-exchangeability, discrepancy-orthogonality, and time-$t$ measurability assumptions simultaneously
with strict $\mathcal{M}$-open risk improvement over every individual AI system, strictly positive
unresolvable time-$t$ uncertainty, and `0 < RU < MRU < 1`. -/
theorem exists_three_class_pba_optimality_witness :
    ∃ (κ : Fin 3 → Type) (_ : ∀ i, Fintype (κ i)) (_ : ∀ i, DecidableEq (κ i))
      (_ : ∀ i, Nonempty (κ i)) (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (V_t : Submodule ℝ H) (_ : V_t.HasOrthogonalProjection)
      (u : H) (μ : Fin 3 → Fin 2 → H) (R : (i : Fin 3) → κ i → Fin 2 → H)
      (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (U X : Fin 2 → H),
      Fintype.card (κ 0) = 1 ∧ Fintype.card (κ 1) = 2 ∧ Fintype.card (κ 2) = 1 ∧
      ‖u‖ = 1 ∧ u ∈ V_t ∧ V_t < ⊤ ∧
      (∀ a b s, aiEstimate μ R a b s ∈ V_t) ∧
      IsCoExchangeableResidual u μ R ∧
      IsUncorrelatedDiscrepancy u μ R U ∧
      X = matAction (blockRowMatrix A) (classMeanVec μ) + U ∧
      0 < vecNormSq (X - subspacePrevision V_t X) ∧
      (∀ i j, vecNormSq (subspacePrevision V_t X - pbaAssessment u μ R X) <
        vecNormSq (subspacePrevision V_t X - aiEstimate μ R i j)) ∧
      (∀ r : Fin 2, 0 < resolvedUncertainty u μ R X r ∧
        resolvedUncertainty u μ R X r < maxResolvableUncertainty u U X r ∧
        maxResolvableUncertainty u U X r < 1) := by
  refine ⟨witnessSampleIdx, inferInstance, inferInstance, inferInstance,
    witnessHilbert, inferInstance, inferInstance, witnessSubspace, inferInstance,
    witnessUnit, witnessMu, witnessRes, witnessA, witnessDiscrepancy, witnessTarget,
    by decide, by decide, by decide,
    witnessBasis_norm (Sum.inl ()), witnessSubspace_mem_unit, witnessSubspace_lt_top,
    witnessSubspace_mem_aiEstimate, witnessIsCoExchangeable, witnessIsUncorrelated, rfl,
    ?_, ?_, ?_⟩
  · rw [witnessUnresolvableNormSq]
    norm_num
  · intro i j
    have hu : ‖witnessUnit‖ = 1 := witnessBasis_norm (Sum.inl ())
    have hpba_tot : vecNormSq (witnessTarget -
        pbaAssessment witnessUnit witnessMu witnessRes witnessTarget) = 14 / 3 := by
      rw [pbaAssessment_def, vecNormSq_sub_adjustedExpectation_eq_trace hu,
        witnessAdjustedVarianceTarget]
      simp [Matrix.trace]
      norm_num
    have hpba_split := vecNormSq_sub_pbaAssessment_eq_add_subspacePrevision
      witnessSubspace_mem_unit witnessTarget witnessSubspace_mem_aiEstimate
    have hai_split := vecNormSq_sub_aiEstimate_eq_add_subspacePrevision
      witnessTarget witnessSubspace_mem_aiEstimate i j
    rw [hpba_tot, witnessUnresolvableNormSq] at hpba_split
    rw [witnessAiEstimateErrorNormSq i j, witnessUnresolvableNormSq] at hai_split
    linarith
  · intro r
    have hRU : resolvedUncertainty witnessUnit witnessMu witnessRes witnessTarget r = 5 / 12 := by
      rw [resolvedUncertainty_apply, witnessAdjustedVarianceTarget, witnessVarTarget]
      fin_cases r <;> norm_num
    have hMRU :
        maxResolvableUncertainty witnessUnit witnessDiscrepancy witnessTarget r = 3 / 4 := by
      rw [maxResolvableUncertainty_apply, witnessVarDiscrepancy, witnessVarTarget]
      fin_cases r <;> norm_num
    rw [hRU, hMRU]
    norm_num

end NonVacuityWitness

end Papers.arxiv_2309_05529
