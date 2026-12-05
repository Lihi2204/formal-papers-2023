module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.Defs
public import Papers.arxiv_2305_04852.Auxiliary

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Type I Error Control and DAG Multiple-Testing Validity for Isotonic Subgroup Selection

This module formalizes conditional and marginal local `p`-value validity, familywise error rate
(FWER) control for iterative leaf-budget DAG testing (`rISS`), equivalence of `rISS` with the
fixed-sequence procedure (`rFS`) in dimension one when `p`-values agree on ties, and conditional
as well as marginal Type I error control for the isotonic subgroup selection rule
`issSelectionSet` across both monotone (`classMon`) and upper-superlevel (`classUpp`) regression
laws for Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».measurable_regFun`,
  `Papers.«arxiv-2305.04852».measurableSet_superLevelSet_regFun`,
  `Papers.«arxiv-2305.04852».classMon_subset_classUpp`:
  Borel measurability of the conditional regression function and inclusion of `classMon` in
  `classUpp`.
* `Papers.«arxiv-2305.04852».condSampleMeasure_pHat_le_le`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pHat_le_le_of_mem_Ioc`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pHat_le_le_of_mem_classUpp`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_pHat_le_le_of_mem_classMon`,
  `Papers.«arxiv-2305.04852».sampleMeasure_pHat_le_le`,
  `Papers.«arxiv-2305.04852».sampleMeasure_pHat_le_le_of_mem_classMon`:
  conditional and marginal super-uniformity of the local martingale `p`-value `pHat`.
* `Papers.«arxiv-2305.04852».hypothesisGraph`,
  `Papers.«arxiv-2305.04852».trueNullIndices`,
  `Papers.«arxiv-2305.04852».isGLower_trueNullIndices`,
  `Papers.«arxiv-2305.04852».ControlsFWEROnDAG`,
  `Papers.«arxiv-2305.04852».rISSStep_rISS`,
  `Papers.«arxiv-2305.04852».rISSBudget_lt_of_notMem_rISS`,
  `Papers.«arxiv-2305.04852».rISSStep_mono_of_isGUpper`,
  `Papers.«arxiv-2305.04852».subset_rISS_of_isGUpper_le_div`,
  `Papers.«arxiv-2305.04852».controlsFWEROnDAG_rISS`:
  logical inclusion digraph on null hypotheses, FWER control on polyforest-weighted DAGs,
  fixed-point and step-monotonicity properties of `rISS`, and FWER validity of `rISS`.
* `Papers.«arxiv-2305.04852».mem_rISS_inducedWeightedDAG_dim_one_iff`,
  `Papers.«arxiv-2305.04852».rISS_eq_rFS_of_eq_on_ties`,
  `Papers.«arxiv-2305.04852».rISS_pHat_eq_rFS_dim_one`:
  exact equivalence between `rISS` on the univariate induced weighted DAG and the fixed-sequence
  procedure `rFS` whenever `p`-values are positive and agree on tied covariates.
* `condSampleMeasure_issSelectionSet_subset_superLevelSet_ge_of_mem_classUpp`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_issSelectionSet_subset_superLevelSet_ge`,
  `Papers.«arxiv-2305.04852».sampleMeasure_issSelectionSet_subset_superLevelSet_ge_of_mem_classUpp`,
  `Papers.«arxiv-2305.04852».sampleMeasure_issSelectionSet_subset_superLevelSet_ge`,
  `Papers.«arxiv-2305.04852».issSelectionSet_mem_typeIControlSets_classUpp`,
  `Papers.«arxiv-2305.04852».issSelectionSet_mem_typeIControlSets_classMon`,
  `Papers.«arxiv-2305.04852».issSelectionSet_mem_upperHullControlSets_classUpp`,
  `Papers.«arxiv-2305.04852».issSelectionSet_mem_upperHullControlSets_classMon`,
  `Papers.«arxiv-2305.04852».exists_nondegenerate_gaussian_mem_classMon`:
  conditional and marginal Type I error control of `issSelectionSet`, membership in
  `typeIControlSets` and `upperHullControlSets`, and non-degenerate Gaussian regression witness.

## Source correspondence

* Section 3.1 (`ISS.tex` lines 552–618):
  - Lemma 5 (`\label{lemma:validLocalPValStouffer}`, lines 559–560):
    `condSampleMeasure_pHat_le_le_of_mem_classMon`, `sampleMeasure_pHat_le_le_of_mem_classMon`.
  - Logical hypothesis graph and true-null lower sets (`ISS.tex` lines 593–596):
    `hypothesisGraph`, `trueNullIndices`, `isGLower_trueNullIndices`,
    `isGUpper_sdiff_trueNullIndices`.
  - Definition 5 (`\label{def:FWER_control_DAG}`, lines 599–601): `ControlsFWEROnDAG`.
  - Lemma 6 (`\label{lemma:sparseMG_valid}`, lines 602–604): `controlsFWEROnDAG_rISS`.
  - Theorem 1 (`\label{thm:validSelectionSet}`, lines 606–610) and `classUpp` extension
    (lines 612–618): `condSampleMeasure_issSelectionSet_subset_superLevelSet_ge`,
    `condSampleMeasure_issSelectionSet_subset_superLevelSet_ge_of_mem_classUpp`,
    `issSelectionSet_mem_typeIControlSets_classMon`,
    `issSelectionSet_mem_typeIControlSets_classUpp`,
    `issSelectionSet_mem_upperHullControlSets_classMon`,
    `issSelectionSet_mem_upperHullControlSets_classUpp`.
* Section 3.2 (`ISS.tex` line 657):
  - Univariate fixed-sequence equivalence of `rISS` and `rFS`:
    `mem_rISS_inducedWeightedDAG_dim_one_iff`, `rISS_eq_rFS_of_eq_on_ties`,
    `rISS_pHat_eq_rFS_dim_one`.
* Appendix A.1 (`ISS.tex` lines 1013–1109):
  - Lemma 14 (`\label{lemma:validLocalPValStoufferGeneralised}`, lines 1016–1039):
    `condSampleMeasure_pHat_le_le`, `condSampleMeasure_pHat_le_le_of_mem_Ioc`.
  - Proof of Lemma 6 (`ISS.tex` lines 1046–1094): `rISSStep_mono_of_isGUpper`,
    `controlsFWEROnDAG_rISS`.
  - Proof of Theorem 1 (`ISS.tex` lines 1096–1108):
    `condSampleMeasure_issSelectionSet_subset_superLevelSet_ge_of_mem_classUpp`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

/-! ### Section 1: Conditional and Marginal Local `p`-Value Validity -/

/-- The conditional regression function `x ↦ ∫ y, y ∂(P.cond x)` is Borel measurable for every
`P : CovariateResponseLaw d`. -/
lemma measurable_regFun {d : ℕ} (P : CovariateResponseLaw d) : Measurable P.regFun := by
  have heq : P.regFun = fun x ↦ ∫ y, y ∂(P.cond x) := funext (CovariateResponseLaw.regFun_def P)
  rw [heq]
  exact stronglyMeasurable_id.integral_kernel.measurable

/-- The `\tau`-superlevel set `\mathcal{X}_\tau(\eta)` of `P.regFun` is Borel measurable. -/
lemma measurableSet_superLevelSet_regFun {d : ℕ} (P : CovariateResponseLaw d) (τ : ℝ) :
    MeasurableSet (superLevelSet τ P.regFun) := by
  rw [superLevelSet_def]
  exact measurableSet_le measurable_const (measurable_regFun P)

/-- Every monotone `\sigma`-sub-Gaussian law belongs to `classUpp d τ σ` at every threshold `τ`. -/
lemma classMon_subset_classUpp {d : ℕ} (τ σ : ℝ) :
    classMon d σ ⊆ classUpp d τ σ := fun _ hP ↦ by
  rw [classMon_eq_iInter_classUpp] at hP
  exact Set.mem_iInter.mp hP τ

/-- Extending a finite mutually independent family `f : {j : ℕ // j < K} → Ω → ℝ` by `0` for
indices `j ≥ K` preserves mutual independence. -/
private lemma iIndepFun_nat_of_lt_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (K : ℕ) {f : {j : ℕ // j < K} → Ω → ℝ} (hf : iIndepFun f μ) :
    iIndepFun (fun j ω ↦ if hj : j < K then f ⟨j, hj⟩ ω else 0) μ := by
  classical
  let Z : ℕ → Ω → ℝ := fun j ω ↦ if hj : j < K then f ⟨j, hj⟩ ω else 0
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  by_cases hex : ∃ j ∈ S, ¬(j < K) ∧ (0 : ℝ) ∉ sets j
  · obtain ⟨j₀, hj₀S, hj₀K, h0not⟩ := hex
    have hpre0 : Z j₀ ⁻¹' sets j₀ = ∅ := by
      ext ω
      simp [Z, hj₀K, h0not]
    have hinter0 : (⋂ j ∈ S, Z j ⁻¹' sets j) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      have hmem := Set.mem_iInter₂.mp hω j₀ hj₀S
      rwa [hpre0] at hmem
    rw [hinter0, measure_empty,
      Finset.prod_eq_zero hj₀S (by rw [hpre0, measure_empty])]
  · push Not at hex
    let T : Finset {j : ℕ // j < K} := S.subtype (· < K)
    have hinter_eq : (⋂ j ∈ S, Z j ⁻¹' sets j) = ⋂ q ∈ T, f q ⁻¹' sets q.1 := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_subtype, T]
      constructor
      · intro h q hqS
        simpa [Z, q.2] using h q.1 hqS
      · intro h j hjS
        by_cases hjK : j < K
        · simpa [Z, hjK] using h ⟨j, hjK⟩ hjS
        · simp [Z, hjK, hex j hjS (Nat.le_of_not_lt hjK)]
    rw [hinter_eq,
      hf.measure_inter_preimage_eq_mul T (sets := fun q ↦ sets q.1)
        (fun q hq ↦ hs q.1 (Finset.mem_subtype.mp hq))]
    have hsub_prod : (∏ q ∈ T, μ (f q ⁻¹' sets q.1)) =
        ∏ j ∈ S.filter (· < K), μ (Z j ⁻¹' sets j) := by
      refine Finset.prod_bij (fun q _ ↦ q.1)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hq, q.2⟩)
        (fun a _ b _ hab ↦ Subtype.ext hab)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp hj).1, rfl⟩)
        fun q _ ↦ ?_
      have hZ : Z q.1 = f q := by ext ω; simp [Z, q.2]
      rw [hZ]
    rw [hsub_prod]
    have hrest : ∏ j ∈ S.filter (fun j ↦ ¬(j < K)), μ (Z j ⁻¹' sets j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have huniv : Z j ⁻¹' sets j = Set.univ := by
        ext ω
        simp [Z, hj.2, hex j hj.1 (Nat.le_of_not_lt hj.2)]
      rw [huniv, measure_univ]
    have hsplit := Finset.prod_filter_mul_prod_filter_not S (· < K)
      (fun j ↦ μ (Z j ⁻¹' sets j))
    rw [hrest, mul_one] at hsplit
    simpa only [Z] using hsplit

/-- Prefix list-sum upper bound comparing `((L.take k).map g).sum` with indexed sums. -/
private lemma list_sum_map_take_le_sum_range {α : Type*} (L : List α) (g : α → ℝ) (f : ℕ → ℝ)
    {k : ℕ} (hk : k ≤ L.length)
    (hle : ∀ (j : ℕ) (hj : j < L.length), j < k → g (L[j]'hj) ≤ f j) :
    ((L.take k).map g).sum ≤ ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < L.length := Nat.lt_of_succ_le hk
    rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, Finset.sum_range_succ]
    exact add_le_add (ih hk_lt.le fun j hj hjk ↦ hle j hj (Nat.lt_succ_of_lt hjk))
      (hle k hk_lt (Nat.lt_succ_self k))

/-- Conditional local `p`-value validity under dominated regression bound: if `σ > 0`, `P` is a
joint probability law whose centered conditional responses `y - P.regFun z` are `σ^2`-sub-Gaussian
under `P.cond z` for all `z`, and `P.regFun z ≤ τ` whenever `z ≤ x`, then for every covariate
realization `X` and `α ∈ (0, 1)`, `(P.condSampleMeasure X).real {𝒟 | pHat x σ τ 𝒟 ≤ α} ≤ α`. -/
theorem condSampleMeasure_pHat_le_le {d n : ℕ} (x : Fin d → ℝ) {σ τ α : ℝ}
    (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P)
    (hsubG : ∀ z : Fin d → ℝ,
      HasSubgaussianMGF (fun y : ℝ ↦ y - P.regFun z) ⟨σ ^ 2, sq_nonneg σ⟩ (P.cond z))
    (hle : ∀ z : Fin d → ℝ, z ≤ x → P.regFun z ≤ τ)
    (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pHat x σ τ 𝒟 ≤ α} ≤ α := by
  let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
    fun i ↦ hP.isProbabilityMeasure_cond (X i)
  let μY : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ P.cond (X i)
  let _ : IsProbabilityMeasure μY := inferInstance
  have hmeas_E : MeasurableSet {𝒟 : Sample d n | pHat x σ τ 𝒟 ≤ α} :=
    measurableSet_le (measurable_pHat x σ τ) measurable_const
  rw [P.condSampleMeasure_real_apply X hmeas_E]
  change μY.real {y : Fin n → ℝ | pHat x σ τ (fun i ↦ (X i, y i)) ≤ α} ≤ α
  by_cases h0 : lowerCount x X = 0
  · have hemp : {y : Fin n → ℝ | pHat x σ τ (fun i ↦ (X i, y i)) ≤ α} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [pHat_of_lowerCount_eq_zero (by simpa [sampleCovariates_mk] using h0)]
      exact not_le.mpr hα.2
    rw [hemp, measureReal_empty]
    exact hα.1.le
  · let L : List (Fin n) := orderedLowerIndex x X
    let W : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ (y i - P.regFun (X i)) / σ
    let Z : ℕ → (Fin n → ℝ) → ℝ :=
      fun j y ↦ if hj : j < L.length then W (L[j]'hj) y else 0
    have hW_indep : iIndepFun W μY :=
      iIndepFun_pi fun i ↦ (((measurable_id.sub measurable_const).div_const σ).aemeasurable)
    have hidx_inj : Function.Injective (fun q : {j : ℕ // j < L.length} ↦ L[q.1]'q.2) :=
      fun a b hab ↦ Subtype.ext ((nodup_orderedLowerIndex x X).getElem_inj_iff.mp hab)
    have hZ_indep : iIndepFun Z μY :=
      iIndepFun_nat_of_lt_zero L.length (hW_indep.precomp hidx_inj)
    have hZ_subG : ∀ j : ℕ, HasSubgaussianMGF (Z j) 1 μY := fun j ↦ by
      by_cases hj : j < L.length
      · let i₀ : Fin n := L[j]'hj
        have hZ_eq : Z j = (fun u : ℝ ↦ σ⁻¹ * (u - P.regFun (X i₀))) ∘ Function.eval i₀ := by
          ext y
          simp [Z, hj, W, i₀, div_eq_inv_mul]
        rw [hZ_eq]
        have h1 : HasSubgaussianMGF (fun u : ℝ ↦ σ⁻¹ * (u - P.regFun (X i₀))) 1
            (P.cond (X i₀)) := by
          convert (hsubG (X i₀)).const_mul σ⁻¹ using 2
          ext
          change (1 : ℝ) = σ⁻¹ ^ 2 * σ ^ 2
          rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')]
        have hmp := (measurePreserving_eval (fun i : Fin n ↦ P.cond (X i)) i₀).map_eq
        exact HasSubgaussianMGF.of_map (measurable_pi_apply i₀).aemeasurable
          (by simpa only [μY, hmp] using h1)
      · have hZ_zero : Z j = fun _ ↦ 0 := by ext y; simp [Z, hj]
        rw [hZ_zero]
        refine ⟨fun _ ↦ by simp, fun t ↦ ?_⟩
        simp only [mgf, mul_zero, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
          mul_one]
        exact Real.one_le_exp (by positivity)
    have hsub_event : {y : Fin n → ℝ | pHat x σ τ (fun i ↦ (X i, y i)) ≤ α} ⊆
        {y : Fin n → ℝ | ∃ k : ℕ, 1 ≤ k ∧ issLILBoundary α k ≤ ∑ j ∈ Finset.range k, Z j y} := by
      intro y hy
      rw [Set.mem_ofPred_eq, pHat_le_iff_exists_issLILBoundary_le hα.1 hα.2,
        sampleCovariates_mk] at hy
      obtain ⟨k, hk_mem, hk_ge⟩ := hy
      obtain ⟨hk1, hk_le⟩ := Finset.mem_Icc.mp hk_mem
      have hk_len : k ≤ L.length := by simpa only [L, length_orderedLowerIndex] using hk_le
      refine ⟨k, hk1, hk_ge.trans ?_⟩
      rw [martingaleSum_eq_listSum, sampleCovariates_mk]
      refine list_sum_map_take_le_sum_range L (fun i ↦ (y i - τ) / σ) (fun j ↦ Z j y) hk_len
        fun j hj _ ↦ ?_
      have hX_le : X (L[j]'hj) ≤ x := mem_orderedLowerIndex.mp (List.getElem_mem hj)
      have hreg_le : P.regFun (X (L[j]'hj)) ≤ τ := hle (X (L[j]'hj)) hX_le
      simp only [Z, hj, ↓reduceDIte, W]
      exact div_le_div_of_nonneg_right (by linarith) hσ.le
    exact (measureReal_mono hsub_event).trans (howard_uniform_bound_lil hZ_indep hZ_subG hα)

/-- Extension of `condSampleMeasure_pHat_le_le` to all thresholds `α ∈ (0, 1]`. -/
theorem condSampleMeasure_pHat_le_le_of_mem_Ioc {d n : ℕ} (x : Fin d → ℝ) {σ τ α : ℝ}
    (hσ : 0 < σ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P)
    (hsubG : ∀ z : Fin d → ℝ,
      HasSubgaussianMGF (fun y : ℝ ↦ y - P.regFun z) ⟨σ ^ 2, sq_nonneg σ⟩ (P.cond z))
    (hle : ∀ z : Fin d → ℝ, z ≤ x → P.regFun z ≤ τ)
    (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pHat x σ τ 𝒟 ≤ α} ≤ α := by
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · let _ := hP.isProbabilityMeasure_condSampleMeasure X
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · exact condSampleMeasure_pHat_le_le x hσ ⟨hα.1, hlt⟩ hP hsubG hle X

/-- Marginal local `p`-value validity under `P.sampleMeasure n` for `α ∈ (0, 1]`. -/
theorem sampleMeasure_pHat_le_le {d n : ℕ} (x : Fin d → ℝ) {σ τ α : ℝ}
    (hσ : 0 < σ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P)
    (hsubG : ∀ z : Fin d → ℝ,
      HasSubgaussianMGF (fun y : ℝ ↦ y - P.regFun z) ⟨σ ^ 2, sq_nonneg σ⟩ (P.cond z))
    (hle : ∀ z : Fin d → ℝ, z ≤ x → P.regFun z ≤ τ) :
    (P.sampleMeasure n).real {𝒟 : Sample d n | pHat x σ τ 𝒟 ≤ α} ≤ α :=
  hP.sampleMeasure_real_le_of_condSampleMeasure_le
    (measurableSet_le (measurable_pHat x σ τ) measurable_const)
    (Eventually.of_forall fun X ↦ condSampleMeasure_pHat_le_le_of_mem_Ioc x hσ hα hP hsubG hle X)

/-- Conditional local `p`-value validity for `P ∈ classUpp d τ σ` at any null point `P.regFun x < τ`
and `α ∈ (0, 1]`. -/
theorem condSampleMeasure_pHat_le_le_of_mem_classUpp_Ioc {d n : ℕ} (x : Fin d → ℝ) {σ τ α : ℝ}
    (hσ : 0 < σ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) {P : CovariateResponseLaw d}
    (hP : P ∈ classUpp d τ σ) (hη : P.regFun x < τ) (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pHat x σ τ 𝒟 ≤ α} ≤ α := by
  obtain ⟨hprob, hupp, hsubG⟩ := mem_classUpp_iff.mp hP
  refine condSampleMeasure_pHat_le_le_of_mem_Ioc x hσ hα hprob hsubG (fun z hzx ↦ ?_) X
  by_contra hgt
  push Not at hgt
  exact hη.not_ge (mem_superLevelSet_iff.mp (hupp hzx (mem_superLevelSet_iff.mpr hgt.le)))

/-- Conditional local `p`-value validity for `P ∈ classUpp d τ σ` at any null point `P.regFun x < τ`
and `α ∈ (0, 1)`. -/
theorem condSampleMeasure_pHat_le_le_of_mem_classUpp {d n : ℕ} (x : Fin d → ℝ) {σ τ α : ℝ}
    (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {P : CovariateResponseLaw d}
    (hP : P ∈ classUpp d τ σ) (hη : P.regFun x < τ) (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pHat x σ τ 𝒟 ≤ α} ≤ α :=
  condSampleMeasure_pHat_le_le_of_mem_classUpp_Ioc x hσ ⟨hα.1, hα.2.le⟩ hP hη X

/-- Conditional local `p`-value validity for `P ∈ classMon d σ` whenever `P.regFun x < τ` and
`α ∈ (0, 1)`: `(P.condSampleMeasure X).real {𝒟 | pHat x σ τ 𝒟 ≤ α} ≤ α`. -/
theorem condSampleMeasure_pHat_le_le_of_mem_classMon {d n : ℕ} (x : Fin d → ℝ) {σ τ α : ℝ}
    (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {P : CovariateResponseLaw d}
    (hP : P ∈ classMon d σ) (hη : P.regFun x < τ) (X : Fin n → (Fin d → ℝ)) :
    (P.condSampleMeasure X).real {𝒟 : Sample d n | pHat x σ τ 𝒟 ≤ α} ≤ α :=
  condSampleMeasure_pHat_le_le_of_mem_classUpp x hσ hα (classMon_subset_classUpp τ σ hP) hη X

/-- Marginal local `p`-value validity for `P ∈ classMon d σ` whenever `P.regFun x ≤ τ` and
`α ∈ (0, 1]`. -/
theorem sampleMeasure_pHat_le_le_of_mem_classMon {d n : ℕ} (x : Fin d → ℝ) {σ τ α : ℝ}
    (hσ : 0 < σ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) {P : CovariateResponseLaw d}
    (hP : P ∈ classMon d σ) (hη : P.regFun x ≤ τ) :
    (P.sampleMeasure n).real {𝒟 : Sample d n | pHat x σ τ 𝒟 ≤ α} ≤ α := by
  obtain ⟨hprob, hmono, hsubG⟩ := mem_classMon_iff.mp hP
  exact sampleMeasure_pHat_le_le x hσ hα hprob hsubG fun _ hzx ↦ (hmono hzx).trans hη

/-! ### Section 2: Logical Hypothesis Digraphs, FWER Control on DAGs & Validity of `rISS` -/

/-- Directed graph `G_0 = ([m], E_0)` encoding all logical inclusion relationships
`E_0 = {(i_0, i_1) ∈ [m]^2 : H i_0 ⊆ H i_1}` among null hypotheses `H : Fin m → Set _`. -/
noncomputable def hypothesisGraph {m : ℕ}
    (H : Fin m → Set (Measure (Fin m → ℝ))) : WeightedDigraph m where
  edges := by classical exact Finset.univ.filter fun e ↦ H e.1 ⊆ H e.2
  weight := fun _ ↦ 0

lemma hypothesisGraph_def {m : ℕ} (H : Fin m → Set (Measure (Fin m → ℝ))) :
    hypothesisGraph H =
      ⟨@Finset.filter (Fin m × Fin m) (fun e ↦ H e.1 ⊆ H e.2)
        (Classical.decPred _) Finset.univ, fun _ ↦ 0⟩ := by
  classical
  ext e
  · simp [hypothesisGraph]
  · rfl

@[simp]
lemma mem_hypothesisGraph_edges_iff {m : ℕ} {H : Fin m → Set (Measure (Fin m → ℝ))}
    {e : Fin m × Fin m} :
    e ∈ (hypothesisGraph H).edges ↔ H e.1 ⊆ H e.2 := by
  classical simp [hypothesisGraph]

@[simp]
lemma hypothesisGraph_weight {m : ℕ} (H : Fin m → Set (Measure (Fin m → ℝ)))
    (e : Fin m × Fin m) :
    (hypothesisGraph H).weight e = 0 := by rfl

/-- True null index set `I_0(Q) = {i ∈ [m] : Q ∈ H i}` of a distribution `Q`. -/
noncomputable def trueNullIndices {m : ℕ}
    (H : Fin m → Set (Measure (Fin m → ℝ))) (Q : Measure (Fin m → ℝ)) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ Q ∈ H i

lemma trueNullIndices_def {m : ℕ} (H : Fin m → Set (Measure (Fin m → ℝ)))
    (Q : Measure (Fin m → ℝ)) :
    trueNullIndices H Q =
      @Finset.filter (Fin m) (fun i ↦ Q ∈ H i) (Classical.decPred _) Finset.univ := by
  classical ext i; simp [trueNullIndices]

@[simp]
lemma mem_trueNullIndices_iff {m : ℕ} {H : Fin m → Set (Measure (Fin m → ℝ))}
    {Q : Measure (Fin m → ℝ)} {i : Fin m} :
    i ∈ trueNullIndices H Q ↔ Q ∈ H i := by
  classical simp [trueNullIndices]

private lemma subset_of_mem_ancestors_hypothesisGraph {m : ℕ}
    {H : Fin m → Set (Measure (Fin m → ℝ))} {j i : Fin m}
    (hi : i ∈ (hypothesisGraph H).ancestors j) : H i ⊆ H j := by
  obtain ⟨k, hk⟩ := WeightedDigraph.mem_ancestors_iff_exists_step.mp hi
  clear hi
  induction k generalizing i with
  | zero =>
    rw [WeightedDigraph.ancestorsStep_zero, WeightedDigraph.mem_parents_iff,
      mem_hypothesisGraph_edges_iff] at hk
    exact hk
  | succ k ih =>
    obtain ⟨u, hu, hiu⟩ := WeightedDigraph.mem_ancestorsStep_succ_iff.mp hk
    have hiu' : H i ⊆ H u :=
      mem_hypothesisGraph_edges_iff.mp (WeightedDigraph.mem_parents_iff.mp hiu)
    exact hiu'.trans (ih hu)

/-- For every distribution `Q`, the true null index set `trueNullIndices H Q` is a
`hypothesisGraph H`-lower set. -/
lemma isGLower_trueNullIndices {m : ℕ} (H : Fin m → Set (Measure (Fin m → ℝ)))
    (Q : Measure (Fin m → ℝ)) :
    IsGLower (hypothesisGraph H) (trueNullIndices H Q) := by
  rw [isGLower_def]
  intro i hi j hji
  rw [mem_trueNullIndices_iff] at hi ⊢
  rw [WeightedDigraph.mem_descendants_iff] at hji
  exact subset_of_mem_ancestors_hypothesisGraph hji hi

/-- Complementary false-null index set `Finset.univ \ trueNullIndices H Q` is a
`hypothesisGraph H`-upper set. -/
lemma isGUpper_sdiff_trueNullIndices {m : ℕ} (H : Fin m → Set (Measure (Fin m → ℝ)))
    (Q : Measure (Fin m → ℝ)) :
    IsGUpper (hypothesisGraph H) (Finset.univ \ trueNullIndices H Q) := by
  rw [isGUpper_def, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  exact isGLower_trueNullIndices H Q

/-- Familywise error rate (FWER) control for a DAG testing procedure `R` on `[m]`: for any family
`Qset` of probability distributions supported on `(0, 1]^m`, any collection of null hypotheses
`H i ⊆ {Q ∈ Qset | ∀ t ∈ (0, 1], Q.real {p | p i ≤ t} ≤ t}`, and any `hypothesisGraph H`-consistent
polyforest-weighted DAG `G'`, the probability of rejecting at least one true null hypothesis in
`trueNullIndices H Q` under `Q` is at most `α` for all `α ∈ (0, 1)` and `Q ∈ Qset`. -/
def ControlsFWEROnDAG {m : ℕ} (R : DAGTestingProcedure m) : Prop :=
  ∀ (Qset : Set (Measure (Fin m → ℝ))),
    (∀ Q ∈ Qset, IsProbabilityMeasure Q ∧ ∀ᵐ p ∂Q, ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1) →
    ∀ (H : Fin m → Set (Measure (Fin m → ℝ))),
      (∀ i : Fin m, H i ⊆ {Q ∈ Qset | ∀ t ∈ Set.Ioc (0 : ℝ) 1, Q.real {p | p i ≤ t} ≤ t}) →
      ∀ (G' : WeightedDigraph m),
        IsPolyforestWeightedDAG G' →
        G'.edges ⊆ (hypothesisGraph H).edges →
        ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Q ∈ Qset,
          Q.real {p : Fin m → ℝ | (R α G' p ∩ trueNullIndices H Q).Nonempty} ≤ α

lemma controlsFWEROnDAG_def {m : ℕ} (R : DAGTestingProcedure m) :
    ControlsFWEROnDAG R ↔
      ∀ (Qset : Set (Measure (Fin m → ℝ))),
        (∀ Q ∈ Qset, IsProbabilityMeasure Q ∧ ∀ᵐ p ∂Q, ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1) →
        ∀ (H : Fin m → Set (Measure (Fin m → ℝ))),
          (∀ i : Fin m, H i ⊆ {Q ∈ Qset | ∀ t ∈ Set.Ioc (0 : ℝ) 1, Q.real {p | p i ≤ t} ≤ t}) →
          ∀ (G' : WeightedDigraph m),
            IsPolyforestWeightedDAG G' →
            G'.edges ⊆ (hypothesisGraph H).edges →
            ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Q ∈ Qset,
              Q.real {p : Fin m → ℝ | (R α G' p ∩ trueNullIndices H Q).Nonempty} ≤ α := by
  rfl

private lemma rISSBudget_of_mem {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (R : Finset (Fin m))
    {i : Fin m} (hiR : i ∉ R) (hpar : G.unitSubgraph.parents i ⊆ R)
    (hne : (G.unitSubgraph.leaves \ R).Nonempty) :
    rISSBudget α G R i =
      (((insert i (G.unitSubgraph.descendants i)) ∩ (G.unitSubgraph.leaves \ R)).card : ℝ) *
        α / ((G.unitSubgraph.leaves \ R).card : ℝ) := by
  rw [rISSBudget_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiR, hpar⟩, hne⟩)

private lemma rISSBudget_of_not_cand {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (R : Finset (Fin m))
    {i : Fin m} (hnot : ¬(i ∉ R ∧ G.unitSubgraph.parents i ⊆ R)) :
    rISSBudget α G R i = 0 := by
  rw [rISSBudget_def]
  dsimp only
  split_ifs with h
  · exact False.elim (hnot (Finset.mem_filter.mp h.1).2)
  · rfl

/-- After `m` iterations on `Fin m`, `rISS α G p` is a fixed point of `rISSStep α G p`. -/
lemma rISSStep_rISS {m : ℕ} (α : ℝ) (G : WeightedDigraph m) (p : Fin m → ℝ) :
    rISSStep α G p (rISS α G p) = rISS α G p := by
  rw [rISS_def]
  let f := rISSStep α G p
  change f (f^[m] ∅) = f^[m] ∅
  by_cases hstab : ∃ k < m, f (f^[k] ∅) = f^[k] ∅
  · obtain ⟨k, hkm, hk⟩ := hstab
    have hfix : ∀ d : ℕ, f^[k + d] ∅ = f^[k] ∅ := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply', ih, hk]
    have hm_eq : f^[m] ∅ = f^[k] ∅ := by
      simpa [show k + (m - k) = m by omega] using hfix (m - k)
    rw [hm_eq, hk]
  · push Not at hstab
    have hcard : ∀ k ≤ m, k ≤ (f^[k] ∅).card := fun k hk_le ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : k < m := Nat.lt_of_succ_le hk_le
        have hss : f^[k] ∅ ⊂ f (f^[k] ∅) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨subset_rISSStep α G p _, Ne.symm (hstab k hlt)⟩
        rw [Function.iterate_succ_apply']
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hlt.le) (Finset.card_lt_card hss))
    have huniv : f^[m] ∅ = Finset.univ :=
      Finset.eq_univ_of_card _
        (le_antisymm (Finset.card_le_univ _) ((Fintype.card_fin m).symm ▸ hcard m le_rfl))
    rw [huniv]
    exact Finset.Subset.antisymm (Finset.subset_univ _) (subset_rISSStep α G p Finset.univ)

/-- Every unrejected hypothesis `i ∉ rISS α G p` has `p`-value strictly exceeding its terminal
`rISS` budget. -/
lemma rISSBudget_lt_of_notMem_rISS {m : ℕ} {α : ℝ} {G : WeightedDigraph m} {p : Fin m → ℝ}
    {i : Fin m} (hi : i ∉ rISS α G p) :
    rISSBudget α G (rISS α G p) i < p i := by
  classical
  by_contra hle
  push Not at hle
  have hmem : i ∈ rISSStep α G p (rISS α G p) := by
    rw [rISSStep_eq_union]
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩))
  rw [rISSStep_rISS] at hmem
  exact hi hmem

/-- Single-step monotonicity of `rISSStep` on `G`-upper sets whenever `0 < α`, all `p`-values are
strictly positive, and `G.unitSubgraph` is acyclic. -/
theorem rISSStep_mono_of_isGUpper {m : ℕ} {α : ℝ} {G : WeightedDigraph m} {p : Fin m → ℝ}
    (hα : 0 < α) (hp_pos : ∀ i : Fin m, 0 < p i) (hF : IsDAG G.unitSubgraph)
    {I₁ I₂ : Finset (Fin m)} (hI₂ : IsGUpper G I₂) (hsub : I₁ ⊆ I₂) :
    rISSStep α G p I₁ ⊆ rISSStep α G p I₂ := by
  classical
  let F := G.unitSubgraph
  have hF_sub : F.edges ⊆ G.edges := G.unitSubgraph_edges_subset
  have hI₂_lowF : IsGLower F (Finset.univ \ I₂) :=
    ((isGUpper_def G I₂).mp hI₂).mono_edges hF_sub
  have hstep_sub : ∀ u : Fin m, p u ≤ rISSBudget α G I₁ u → u ∈ rISSStep α G p I₂ := by
    intro u hpu
    by_cases huI₂ : u ∈ I₂
    · exact subset_rISSStep α G p I₂ huI₂
    · have hbud_pos : 0 < rISSBudget α G I₁ u := (hp_pos u).trans_le hpu
      rw [rISSBudget_def] at hbud_pos
      dsimp only at hbud_pos
      split_ifs at hbud_pos with hcond₁
      swap
      · exact False.elim (lt_irrefl (0 : ℝ) hbud_pos)
      obtain ⟨hu_cand₁, hSL₁_ne⟩ := hcond₁
      rw [Finset.mem_filter] at hu_cand₁
      have hu_sdiff₂ : u ∈ Finset.univ \ I₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huI₂⟩
      have hSL₂_ne : (F.leaves \ I₂).Nonempty := by
        have hne := hF.leaves_inter_nonempty_of_isGLower hI₂_lowF ⟨u, hu_sdiff₂⟩
        rwa [show F.leaves ∩ (Finset.univ \ I₂) = F.leaves \ I₂ by ext x; simp] at hne
      have hcone_disj₂ : ∀ v ∈ insert u (F.descendants u), v ∉ I₂ := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvu
        · exact huI₂
        · exact (Finset.mem_sdiff.mp ((isGLower_def _ _).mp hI₂_lowF u hu_sdiff₂ hvu)).2
      have hnum_eq : (insert u (F.descendants u)) ∩ (F.leaves \ I₁) =
          (insert u (F.descendants u)) ∩ (F.leaves \ I₂) := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨hv1, hvL, _⟩ ↦ ⟨hv1, hvL, hcone_disj₂ v hv1⟩,
          fun ⟨hv1, hvL, hv2⟩ ↦ ⟨hv1, hvL, fun hvI₁ ↦ hv2 (hsub hvI₁)⟩⟩
      have hden_le : ((F.leaves \ I₂).card : ℝ) ≤ ((F.leaves \ I₁).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl hsub)
      have hSL₂_pos : (0 : ℝ) < ((F.leaves \ I₂).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hSL₂_ne
      have hbud_le : rISSBudget α G I₁ u ≤ rISSBudget α G I₂ u := by
        rw [rISSBudget_of_mem α G I₁ hu_cand₁.2.1 hu_cand₁.2.2 hSL₁_ne,
          rISSBudget_of_mem α G I₂ huI₂ (hu_cand₁.2.2.trans hsub) hSL₂_ne, hnum_eq]
        exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hα.le) hSL₂_pos hden_le
      rw [rISSStep_eq_union]
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpu.trans hbud_le⟩))
  have hI₂_step_upp : IsGUpper G (rISSStep α G p I₂) := isGUpper_rISSStep hI₂
  intro i hi
  rw [rISSStep_eq_union] at hi
  dsimp only at hi
  rcases Finset.mem_union.mp hi with hi_left | hi_anc
  · rcases Finset.mem_union.mp hi_left with hiI₁ | hi_step
    · exact subset_rISSStep α G p I₂ (hsub hiI₁)
    · exact hstep_sub i (Finset.mem_filter.mp hi_step).2
  · obtain ⟨u, hu_step, hiu⟩ := Finset.mem_biUnion.mp hi_anc
    exact isGUpper_iff.mp hI₂_step_upp u (hstep_sub u (Finset.mem_filter.mp hu_step).2) hiu

/-- Any `G.unitSubgraph`-upper subset `I₁` on which every hypothesis has `p`-value at most `α / m`
is completely rejected by `rISS α G p`. -/
theorem subset_rISS_of_isGUpper_le_div {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {G : WeightedDigraph m} (hF : IsDAG G.unitSubgraph) {p : Fin m → ℝ}
    {I₁ : Finset (Fin m)} (hI₁ : IsGUpper G.unitSubgraph I₁)
    (hp : ∀ i ∈ I₁, p i ≤ α / (m : ℝ)) :
    I₁ ⊆ rISS α G p := by
  classical
  let R := rISS α G p
  let F := G.unitSubgraph
  by_contra hnot
  have hne : (I₁ \ R).Nonempty := Finset.sdiff_nonempty.mpr hnot
  obtain ⟨c, hc_mem, hc_src⟩ := hF.exists_source_in_finset hne
  obtain ⟨hcI₁, hcR⟩ := Finset.mem_sdiff.mp hc_mem
  have hpar_sub : F.parents c ⊆ R := by
    intro u hu
    have huI₁ : u ∈ I₁ := isGUpper_iff.mp hI₁ c hcI₁ (F.parents_subset_ancestors c hu)
    by_contra huR
    exact hc_src u (Finset.mem_sdiff.mpr ⟨huI₁, huR⟩) (F.parents_subset_ancestors c hu)
  have hR_uppF : IsGUpper F R :=
    (isGUpper_rISS α G p).mono_edges G.unitSubgraph_edges_subset
  have hR_lowF : IsGLower F (Finset.univ \ R) := (isGUpper_def F R).mp hR_uppF
  have hc_sdiff : c ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcR⟩
  have hcone_notR : ∀ v ∈ insert c (F.descendants c), v ∉ R := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvc
    · exact hcR
    · exact (Finset.mem_sdiff.mp ((isGLower_def _ _).mp hR_lowF c hc_sdiff hvc)).2
  obtain ⟨l, hl⟩ := hF.insert_descendants_inter_leaves_nonempty c
  obtain ⟨hl_cone, hl_leaf⟩ := Finset.mem_inter.mp hl
  have hl_SL : l ∈ F.leaves \ R := Finset.mem_sdiff.mpr ⟨hl_leaf, hcone_notR l hl_cone⟩
  have hnum_ge : (1 : ℝ) ≤ (((insert c (F.descendants c)) ∩ (F.leaves \ R)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨l, Finset.mem_inter.mpr ⟨hl_cone, hl_SL⟩⟩
  have hSL_pos : (0 : ℝ) < ((F.leaves \ R).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨l, hl_SL⟩
  have hSL_le : ((F.leaves \ R).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (F.leaves \ R)).trans_eq (Fintype.card_fin m)
  have hbud_ge : α / (m : ℝ) ≤ rISSBudget α G R c := by
    rw [rISSBudget_of_mem α G R hcR hpar_sub ⟨l, hl_SL⟩]
    calc α / (m : ℝ)
        ≤ α / ((F.leaves \ R).card : ℝ) := div_le_div_of_nonneg_left hα hSL_pos hSL_le
      _ = 1 * α / ((F.leaves \ R).card : ℝ) := by ring
      _ ≤ (((insert c (F.descendants c)) ∩ (F.leaves \ R)).card : ℝ) * α /
            ((F.leaves \ R).card : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_ge hα) hSL_pos.le
  exact (rISSBudget_lt_of_notMem_rISS hcR).not_ge ((hp c hcI₁).trans hbud_ge)

/-- The iterative leaf-budget DAG testing procedure `rISS` controls the familywise error rate on
all polyforest-weighted DAGs. -/
theorem controlsFWEROnDAG_rISS {m : ℕ} : ControlsFWEROnDAG (rISS (m := m)) := by
  classical
  rw [controlsFWEROnDAG_def]
  intro Qset hQset H hH G' hG' hcons α hα Q hQ
  obtain ⟨hQ_prob, hp_ae⟩ := hQset Q hQ
  let _ : IsProbabilityMeasure Q := hQ_prob
  let I₀ := trueNullIndices H Q
  by_cases hI₀_empty : I₀ = ∅
  · have hemp : {p : Fin m → ℝ | (rISS α G' p ∩ I₀).Nonempty} = ∅ := by
      ext p; simp [hI₀_empty]
    rw [hemp, measureReal_empty]
    exact hα.1.le
  · have hI₀_ne : I₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI₀_empty
    let F := G'.unitSubgraph
    have hF_poly : IsPolyforest F := hG'.isPolyforest_unitSubgraph
    have hF_dag : IsDAG F := (isPolyforest_def F).mp hF_poly |>.1
    have hI₀_lowG' : IsGLower G' I₀ := (isGLower_trueNullIndices H Q).mono_edges hcons
    have hI₀c_uppG' : IsGUpper G' (Finset.univ \ I₀) := by
      rw [isGUpper_def, Finset.sdiff_sdiff_eq_self (Finset.subset_univ I₀)]
      exact hI₀_lowG'
    have hI₀_lowF : IsGLower F I₀ := hI₀_lowG'.mono_edges G'.unitSubgraph_edges_subset
    have hI₀c_uppF : IsGUpper F (Finset.univ \ I₀) :=
      hI₀c_uppG'.mono_edges G'.unitSubgraph_edges_subset
    let E_pos : Set (Fin m → ℝ) := {p : Fin m → ℝ | ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1}
    have hE_pos_meas : MeasurableSet E_pos := by
      have heq : E_pos = ⋂ i : Fin m,
          ({p : Fin m → ℝ | 0 < p i} ∩ {p : Fin m → ℝ | p i ≤ 1}) := by
        ext p; simp [E_pos, Set.mem_Ioc]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
          (measurableSet_le (measurable_pi_apply i) measurable_const)
    have hE_compl_zero : Q E_posᶜ = 0 := ae_iff.mp hp_ae
    let A : Set (Fin m → ℝ) := {p : Fin m → ℝ | (rISS α G' p ∩ I₀).Nonempty}
    have hA_eq_inter : Q A = Q (A ∩ E_pos) := by
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc Q A = Q (A ∩ E_pos) + Q (A \ E_pos) := (measure_inter_add_sdiff A hE_pos_meas).symm
        _ ≤ Q (A ∩ E_pos) + Q E_posᶜ :=
          add_le_add_right (measure_mono (sdiff_subset_compl A E_pos)) _
        _ = Q (A ∩ E_pos) := by rw [hE_compl_zero, add_zero]
    have hA_sub : A ∩ E_pos ⊆
        ⋃ i ∈ I₀, ({p : Fin m → ℝ | p i ≤ rISSBudget α G' (Finset.univ \ I₀) i} ∩ E_pos) := by
      rintro p ⟨hpA, hpE⟩
      have hp_pos : ∀ i : Fin m, 0 < p i := fun i ↦ (hpE i).1
      by_contra hnone
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, hpE, and_true,
        not_exists, not_le] at hnone
      have hfix_I₀c : rISSStep α G' p (Finset.univ \ I₀) = Finset.univ \ I₀ := by
        refine Finset.Subset.antisymm ?_ (subset_rISSStep α G' p _)
        have hstep_empty : (Finset.univ.filter
            fun i ↦ p i ≤ rISSBudget α G' (Finset.univ \ I₀) i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          rw [Finset.mem_filter] at hi
          by_cases hiI₀ : i ∈ I₀
          · exact (hnone i hiI₀).not_ge hi.2
          · have hbud0 : rISSBudget α G' (Finset.univ \ I₀) i = 0 :=
              rISSBudget_of_not_cand α G' (Finset.univ \ I₀)
                (fun hc ↦ hc.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiI₀⟩))
            rw [hbud0] at hi
            exact (hp_pos i).not_ge hi.2
        rw [rISSStep_eq_union]
        dsimp only
        simp [hstep_empty]
      have hind : ∀ k : ℕ, (rISSStep α G' p)^[k] ∅ ⊆ Finset.univ \ I₀ := fun k ↦ by
        induction k with
        | zero => exact Finset.empty_subset _
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact (rISSStep_mono_of_isGUpper hα.1 hp_pos hF_dag hI₀c_uppG' ih).trans_eq hfix_I₀c
      obtain ⟨u, hu⟩ := hpA
      obtain ⟨huR, huI₀⟩ := Finset.mem_inter.mp hu
      rw [rISS_def] at huR
      exact (Finset.mem_sdiff.mp (hind m huR)).2 huI₀
    have hQA_le : Q.real A ≤
        ∑ i ∈ I₀, Q.real
          ({p : Fin m → ℝ | p i ≤ rISSBudget α G' (Finset.univ \ I₀) i} ∩ E_pos) := by
      have hreal_eq : Q.real A = Q.real (A ∩ E_pos) := by simp only [Measure.real, hA_eq_inter]
      rw [hreal_eq]
      exact (measureReal_mono hA_sub (measure_ne_top Q _)).trans
        (measureReal_biUnion_finset_le I₀ _)
    let S_L := F.leaves \ (Finset.univ \ I₀)
    have hSL_eq : S_L = F.leaves ∩ I₀ := by
      ext x; simp [S_L]
    have hSL_ne : S_L.Nonempty := by
      rw [hSL_eq]
      exact hF_dag.leaves_inter_nonempty_of_isGLower hI₀_lowF hI₀_ne
    have hSL_pos : (0 : ℝ) < (S_L.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hSL_ne
    let S_C := Finset.univ.filter
      fun j ↦ j ∉ Finset.univ \ I₀ ∧ F.parents j ⊆ Finset.univ \ I₀
    have hSC_sub : S_C ⊆ I₀ := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2.1
      by_contra hni
      exact hi' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩)
    have hterm_le : ∀ i ∈ I₀,
        Q.real ({p : Fin m → ℝ | p i ≤ rISSBudget α G' (Finset.univ \ I₀) i} ∩ E_pos) ≤
          rISSBudget α G' (Finset.univ \ I₀) i := by
      intro i hiI₀
      let β := rISSBudget α G' (Finset.univ \ I₀) i
      by_cases hiSC : i ∈ S_C
      · have hcone_sub_I₀ : insert i (F.descendants i) ⊆ I₀ := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hvi
          · exact hiI₀
          · exact (isGLower_def _ _).mp hI₀_lowF i hiI₀ hvi
        obtain ⟨l, hl⟩ := hF_dag.insert_descendants_inter_leaves_nonempty i
        obtain ⟨hl_cone, hl_leaf⟩ := Finset.mem_inter.mp hl
        have hl_SL : l ∈ S_L := by
          rw [hSL_eq]
          exact Finset.mem_inter.mpr ⟨hl_leaf, hcone_sub_I₀ hl_cone⟩
        have hnum_pos : (0 : ℝ) < (((insert i (F.descendants i)) ∩ S_L).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨l, Finset.mem_inter.mpr ⟨hl_cone, hl_SL⟩⟩
        have hnum_le : (((insert i (F.descendants i)) ∩ S_L).card : ℝ) ≤ (S_L.card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        have hiSC' := (Finset.mem_filter.mp hiSC).2
        have hβ_eq : β = (((insert i (F.descendants i)) ∩ S_L).card : ℝ) * α / (S_L.card : ℝ) :=
          rISSBudget_of_mem α G' (Finset.univ \ I₀) hiSC'.1 hiSC'.2 hSL_ne
        have hβ_pos : 0 < β := by rw [hβ_eq]; exact div_pos (mul_pos hnum_pos hα.1) hSL_pos
        have hβ_le_α : β ≤ α := by
          rw [hβ_eq, div_le_iff₀ hSL_pos, mul_comm]
          exact mul_le_mul_of_nonneg_left hnum_le hα.1.le
        have hQ_Hi : Q ∈ H i := mem_trueNullIndices_iff.mp hiI₀
        exact (measureReal_mono Set.inter_subset_left).trans
          ((hH i hQ_Hi).2 β ⟨hβ_pos, hβ_le_α.trans hα.2.le⟩)
      · have hβ_zero : rISSBudget α G' (Finset.univ \ I₀) i = 0 :=
          rISSBudget_of_not_cand α G' (Finset.univ \ I₀)
            (fun hc ↦ hiSC (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩))
        have hemp_i :
            ({p : Fin m → ℝ | p i ≤ rISSBudget α G' (Finset.univ \ I₀) i} ∩ E_pos) = ∅ := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hβ_zero, Set.mem_empty_iff_false,
            iff_false, not_and]
          exact fun hple hpE ↦ ((hpE i).1).not_ge hple
        rw [hemp_i, measureReal_empty, hβ_zero]
    have hsum_bud_le : ∑ i ∈ I₀, rISSBudget α G' (Finset.univ \ I₀) i ≤ α := by
      have hsum_eq : ∑ i ∈ I₀, rISSBudget α G' (Finset.univ \ I₀) i =
          ∑ i ∈ S_C, (((insert i (F.descendants i)) ∩ S_L).card : ℝ) * α / (S_L.card : ℝ) := by
        rw [← Finset.sum_subset hSC_sub]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := (Finset.mem_filter.mp hi).2
          exact rISSBudget_of_mem α G' (Finset.univ \ I₀) hi'.1 hi'.2 hSL_ne
        · intro i _ hiSC
          exact rISSBudget_of_not_cand α G' (Finset.univ \ I₀)
            (fun hc ↦ hiSC (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩))
      have hanti := antichain_candidates_of_isGUpper hI₀c_uppF
      have hdisj : (S_C : Set (Fin m)).PairwiseDisjoint
          (fun i ↦ (insert i (F.descendants i)) ∩ S_L) := by
        intro a ha b hb hab
        exact (hF_poly.disjoint_insert_descendants_of_antichain hanti ha hb hab).mono
          Finset.inter_subset_left Finset.inter_subset_left
      have hcard_sum : ∑ i ∈ S_C, ((insert i (F.descendants i)) ∩ S_L).card ≤ S_L.card := by
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_card
          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
      have hcard_sum_real :
          (∑ i ∈ S_C, (((insert i (F.descendants i)) ∩ S_L).card : ℝ)) ≤ (S_L.card : ℝ) := by
        exact_mod_cast hcard_sum
      rw [hsum_eq, ← Finset.sum_div, ← Finset.sum_mul, div_le_iff₀ hSL_pos, mul_comm α]
      exact mul_le_mul_of_nonneg_right hcard_sum_real hα.1.le
    exact hQA_le.trans ((Finset.sum_le_sum hterm_le).trans hsum_bud_le)

/-! ### Section 3: Univariate Fixed-Sequence Equivalence (`rISS` vs. `rFS`) -/

private lemma covLexLt_dim_one_iff {m : ℕ} {X : Fin m → (Fin 1 → ℝ)} {a b : Fin m} :
    covLexLt X a b ↔ X a 0 < X b 0 ∨ (X a 0 = X b 0 ∧ a < b) := by
  rw [covLexLt_def]
  constructor
  · rintro (⟨hle, hne⟩ | ⟨heq, hab⟩)
    · refine Or.inl (lt_of_le_of_ne (hle 0) fun h0 ↦ hne ?_)
      ext c; fin_cases c; exact h0
    · exact Or.inr ⟨congrFun heq 0, hab⟩
  · rintro (hlt | ⟨heq0, hab⟩)
    · exact Or.inl ⟨fun c ↦ by fin_cases c; exact hlt.le, fun h ↦ hlt.ne (congrFun h 0)⟩
    · exact Or.inr ⟨by ext c; fin_cases c; exact heq0, hab⟩

private lemma covLexLt_dim_one_trichotomy {m : ℕ} (X : Fin m → (Fin 1 → ℝ)) (a b : Fin m) :
    a = b ∨ covLexLt X a b ∨ covLexLt X b a := by
  simp only [covLexLt_dim_one_iff]
  rcases lt_trichotomy (X a 0) (X b 0) with hlt | heq | hgt
  · exact Or.inr (Or.inl (Or.inl hlt))
  · rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inr (Or.inl (Or.inr ⟨heq, hab⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hba⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private lemma unitSubgraph_inducedWeightedDAG_ancestors_dim_one {m : ℕ}
    (X : Fin m → (Fin 1 → ℝ)) (i : Fin m) :
    (inducedWeightedDAG X).unitSubgraph.ancestors i = (inducedDAG X).ancestors i := by
  have hedges : (inducedWeightedDAG X).unitSubgraph.edges = (inducedDAG X).edges := by
    rw [unitSubgraph_inducedWeightedDAG_edges, ← inducedPolyforest_edges,
      inducedPolyforest_eq_inducedDAG_dim_one, inducedDAG_edges]
  exact Finset.Subset.antisymm
    (WeightedDigraph.ancestors_mono_edges hedges.le i)
    (WeightedDigraph.ancestors_mono_edges hedges.ge i)

/-- In dimension `d = 1`, for any vector `p` of strictly positive `p`-values, `rISS` on
`inducedWeightedDAG X` rejects `j` if and only if `p k ≤ α` for `k = j` and every `k` strictly
above `j` in `covLexLt X`. -/
theorem mem_rISS_inducedWeightedDAG_dim_one_iff {m : ℕ} (α : ℝ) (X : Fin m → (Fin 1 → ℝ))
    {p : Fin m → ℝ} (hp_pos : ∀ i : Fin m, 0 < p i) {j : Fin m} :
    j ∈ rISS α (inducedWeightedDAG X) p ↔
      ∀ k : Fin m, (k = j ∨ covLexLt X j k) → p k ≤ α := by
  classical
  let G := inducedWeightedDAG X
  let F := G.unitSubgraph
  have hedges_FG : F.edges = G.edges := by
    rw [unitSubgraph_inducedWeightedDAG_edges, ← inducedPolyforest_edges,
      inducedPolyforest_eq_inducedDAG_dim_one, inducedDAG_edges, inducedWeightedDAG_edges]
  have hF_anc : ∀ i : Fin m, F.ancestors i = (inducedDAG X).ancestors i :=
    unitSubgraph_inducedWeightedDAG_ancestors_dim_one X
  have hF_desc : ∀ i u : Fin m, u ∈ F.descendants i ↔ covLexLt X u i := fun i u ↦ by
    rw [WeightedDigraph.mem_descendants_iff, hF_anc, ancestors_inducedDAG_iff_covLexLt]
  have hF_dag : IsDAG F :=
    ((isPolyforest_def F).mp
      (isPolyforestWeightedDAG_inducedWeightedDAG X).isPolyforest_unitSubgraph).1
  let T : Finset (Fin m) :=
    Finset.univ.filter fun u ↦ ∀ k : Fin m, (k = u ∨ covLexLt X u k) → p k ≤ α
  have hT_uppG : IsGUpper G T := by
    rw [isGUpper_iff]
    intro u hu v hvu
    rw [inducedWeightedDAG_ancestors, ancestors_inducedDAG_iff_covLexLt] at hvu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ v, fun k hkv ↦ hu.2 k (Or.inr ?_)⟩
    rcases hkv with rfl | hvk
    · exact hvu
    · exact covLexLt_trans hvu hvk
  suffices hR_eq : rISS α G p = T by
    rw [hR_eq, Finset.mem_filter]
    simp
  refine Finset.Subset.antisymm ?_ ?_
  · rw [rISS_def]
    suffices ∀ t : ℕ, (rISSStep α G p)^[t] ∅ ⊆ T ∧ IsGUpper G ((rISSStep α G p)^[t] ∅) from
      (this m).1
    intro t
    induction t with
    | zero => exact ⟨Finset.empty_subset T, by simp [isGUpper_iff]⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, isGUpper_rISSStep ih.2⟩
      let Rt := (rISSStep α G p)^[t] ∅
      have hstep_T : ∀ u : Fin m, p u ≤ rISSBudget α G Rt u → u ∈ T := by
        intro u hpu
        have hbud_pos : 0 < rISSBudget α G Rt u := (hp_pos u).trans_le hpu
        rw [rISSBudget_def] at hbud_pos
        dsimp only at hbud_pos
        split_ifs at hbud_pos with hc
        swap
        · exact False.elim (lt_irrefl (0 : ℝ) hbud_pos)
        obtain ⟨hu_cand, hSL_ne⟩ := hc
        have hu_cand' := (Finset.mem_filter.mp hu_cand).2
        have hpar_Rt : F.parents u ⊆ Rt := hu_cand'.2
        have hSL_pos : (0 : ℝ) < ((F.leaves \ Rt).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hSL_ne
        have hα_pos : 0 < α := by
          by_contra hα_le
          push Not at hα_le
          have hnonpos : (((insert u (F.descendants u)) ∩ (F.leaves \ Rt)).card : ℝ) * α /
              ((F.leaves \ Rt).card : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hα_le) hSL_pos.le
          exact hbud_pos.not_ge hnonpos
        have hnum_le : (((insert u (F.descendants u)) ∩ (F.leaves \ Rt)).card : ℝ) ≤
            ((F.leaves \ Rt).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        have hbud_le_α : rISSBudget α G Rt u ≤ α := by
          rw [rISSBudget_of_mem α G Rt hu_cand'.1 hpar_Rt hSL_ne, div_le_iff₀ hSL_pos, mul_comm]
          exact mul_le_mul_of_nonneg_left hnum_le hα_pos.le
        have hpu_α : p u ≤ α := hpu.trans hbud_le_α
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun k hku ↦ ?_⟩
        rcases hku with rfl | huk
        · exact hpu_α
        · have hk_ancF : k ∈ F.ancestors u := by
            rw [hF_anc, ancestors_inducedDAG_iff_covLexLt]
            exact huk
          have hk_T : k ∈ T := by
            rcases WeightedDigraph.mem_ancestors_iff_parent_or_exists.mp hk_ancF with
              hk_par | ⟨v, hv_par, hkv⟩
            · exact ih.1 (hpar_Rt hk_par)
            · have hv_Rt : v ∈ Rt := hpar_Rt hv_par
              have hkv_G : k ∈ G.ancestors v := by
                rw [inducedWeightedDAG_ancestors, ← hF_anc]
                exact hkv
              exact ih.1 (isGUpper_iff.mp ih.2 v hv_Rt hkv_G)
          exact (Finset.mem_filter.mp hk_T).2 k (Or.inl rfl)
      intro w hw
      rw [rISSStep_eq_union] at hw
      dsimp only at hw
      rcases Finset.mem_union.mp hw with hw_left | hw_anc
      · rcases Finset.mem_union.mp hw_left with hw_Rt | hw_I
        · exact ih.1 hw_Rt
        · exact hstep_T w (Finset.mem_filter.mp hw_I).2
      · obtain ⟨u, hu_I, hwu⟩ := Finset.mem_biUnion.mp hw_anc
        exact isGUpper_iff.mp hT_uppG u (hstep_T u (Finset.mem_filter.mp hu_I).2) hwu
  · let R := rISS α G p
    by_contra hnot
    obtain ⟨c, hc_mem, hc_src⟩ := hF_dag.exists_source_in_finset (Finset.sdiff_nonempty.mpr hnot)
    obtain ⟨hcT, hcR⟩ := Finset.mem_sdiff.mp hc_mem
    have hT_uppF : IsGUpper F T := hT_uppG.mono_edges hedges_FG.le
    have hpar_R : F.parents c ⊆ R := by
      intro u hu
      have huT : u ∈ T := isGUpper_iff.mp hT_uppF c hcT (F.parents_subset_ancestors c hu)
      by_contra huR
      exact hc_src u (Finset.mem_sdiff.mpr ⟨huT, huR⟩) (F.parents_subset_ancestors c hu)
    obtain ⟨l₀, _, hl₀_sink⟩ := hF_dag.exists_sink_in_finset ⟨c, Finset.mem_univ c⟩
    have hl₀_min : ∀ v : Fin m, v = l₀ ∨ covLexLt X l₀ v := fun v ↦ by
      rcases covLexLt_dim_one_trichotomy X v l₀ with rfl | hvl | hlv
      · exact Or.inl rfl
      · exact False.elim (hl₀_sink v (Finset.mem_univ v) ((hF_desc l₀ v).mpr hvl))
      · exact Or.inr hlv
    have hleaves_eq : F.leaves = {l₀} := by
      ext v
      simp only [WeightedDigraph.mem_leaves_iff, Finset.mem_singleton]
      constructor
      · intro hv_empty
        rcases hl₀_min v with hv | hlv
        · exact hv
        · exfalso
          have hv_anc : v ∈ F.ancestors l₀ := by
            rw [hF_anc, ancestors_inducedDAG_iff_covLexLt]; exact hlv
          obtain ⟨k, hk⟩ := WeightedDigraph.mem_ancestors_iff_exists_step.mp hv_anc
          rcases k with _ | k
          · rw [WeightedDigraph.ancestorsStep_zero] at hk
            exact Finset.eq_empty_iff_forall_notMem.mp hv_empty l₀
              (WeightedDigraph.mem_children_iff.mpr (WeightedDigraph.mem_parents_iff.mp hk))
          · obtain ⟨w, _, hvw⟩ := WeightedDigraph.ancestorsStep_split
              (show v ∈ F.ancestorsStep (k + 0 + 1) l₀ by simpa using hk)
            rw [WeightedDigraph.ancestorsStep_zero] at hvw
            exact Finset.eq_empty_iff_forall_notMem.mp hv_empty w
              (WeightedDigraph.mem_children_iff.mpr (WeightedDigraph.mem_parents_iff.mp hvw))
      · intro hv
        rw [hv]
        exact Finset.eq_empty_iff_forall_notMem.mpr
          fun w hw ↦ hl₀_sink w (Finset.mem_univ w) (F.children_subset_descendants l₀ hw)
    have hl₀_notR : l₀ ∉ R := by
      intro hl₀R
      rcases hl₀_min c with hcl | hlc
      · exact hcR (hcl.symm ▸ hl₀R)
      · have hc_anc : c ∈ G.ancestors l₀ := by
          rw [inducedWeightedDAG_ancestors, ancestors_inducedDAG_iff_covLexLt]; exact hlc
        exact hcR (isGUpper_iff.mp (isGUpper_rISS α G p) l₀ hl₀R hc_anc)
    have hSL_eq : F.leaves \ R = {l₀} := by
      rw [hleaves_eq]
      ext v; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hl₀_notR⟩⟩
    have hnum_eq : (insert c (F.descendants c)) ∩ (F.leaves \ R) = {l₀} := by
      rw [hSL_eq]
      ext v; simp only [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun h ↦ h.2, fun hv ↦ ⟨?_, hv⟩⟩
      rw [hv]
      rcases hl₀_min c with hcl | hlc
      · rw [hcl]; exact Finset.mem_insert_self l₀ _
      · exact Finset.mem_insert_of_mem ((hF_desc c l₀).mpr hlc)
    have hbud_eq : rISSBudget α G R c = α := by
      rw [rISSBudget_of_mem α G R hcR hpar_R
        (by rw [hSL_eq]; exact Finset.singleton_nonempty l₀)]
      change (((insert c (F.descendants c)) ∩ (F.leaves \ R)).card : ℝ) * α /
        ((F.leaves \ R).card : ℝ) = α
      rw [hnum_eq, hSL_eq, Finset.card_singleton]
      ring
    have hpc_le : p c ≤ α := (Finset.mem_filter.mp hcT).2 c (Or.inl rfl)
    exact (rISSBudget_lt_of_notMem_rISS hcR).not_ge (hpc_le.trans_eq hbud_eq.symm)

/-- In dimension `d = 1`, whenever `p`-values are strictly positive and equal at equal covariate
points, `rISS` on `inducedWeightedDAG X` coincides identically with the fixed-sequence procedure
`rFS`. -/
theorem rISS_eq_rFS_of_eq_on_ties {m : ℕ} (α : ℝ) {X : Fin m → (Fin 1 → ℝ)} {p : Fin m → ℝ}
    (hp_pos : ∀ i : Fin m, 0 < p i) (hp_tie : ∀ j k : Fin m, X j = X k → p j = p k) :
    rISS α (inducedWeightedDAG X) p = rFS α (fun i ↦ X i 0) p := by
  ext j
  rw [mem_rISS_inducedWeightedDAG_dim_one_iff α X hp_pos, mem_rFS_iff]
  constructor
  · intro h k hk
    rcases hk with hlt | ⟨heq0, _⟩
    · exact h k (Or.inr (covLexLt_dim_one_iff.mpr (Or.inl hlt)))
    · have hX_eq : X k = X j := by ext c; fin_cases c; exact heq0
      rw [hp_tie k j hX_eq]
      exact h j (Or.inl rfl)
  · intro h k hk
    rcases hk with rfl | hlex
    · exact h k (Or.inr ⟨rfl, le_rfl⟩)
    · rcases covLexLt_dim_one_iff.mp hlex with hlt | ⟨heq0, _⟩
      · exact h k (Or.inl hlt)
      · have hX_eq : X k = X j := by ext c; fin_cases c; exact heq0.symm
        rw [hp_tie k j hX_eq]
        exact h j (Or.inr ⟨rfl, le_rfl⟩)

/-- Specialization of `rISS_eq_rFS_of_eq_on_ties` to the local martingale `p`-values `pHat`, which
are unconditionally strictly positive and depend on index `j` only through the covariate point
`(𝒟 (Fin.castLE hm j)).1`. -/
theorem rISS_pHat_eq_rFS_dim_one {n m : ℕ} (hm : m ≤ n) (σ τ α : ℝ) (𝒟 : Sample 1 n) :
    rISS α (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
      (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟) =
    rFS α (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1 0)
      (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟) :=
  rISS_eq_rFS_of_eq_on_ties α
    (fun j ↦ pHat_pos ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟)
    (fun _ _ hX ↦ by rw [hX])

/-! ### Section 4: Conditional and Marginal Type I Error Control of `issSelectionSet` -/

/-- Whenever `superLevelSet τ P.regFun` is an upper set, the Type I non-error event
`{𝒟 | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun}` is Borel measurable. -/
lemma measurableSet_issSelectionSet_subset_superLevelSet {d n m : ℕ} (σ τ α : ℝ) (hm : m ≤ n)
    {P : CovariateResponseLaw d} (hU : IsUpperSet (superLevelSet τ P.regFun)) :
    MeasurableSet {𝒟 : Sample d n | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun} := by
  have heq : {𝒟 : Sample d n | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun} =
      ⋃ S : Finset (Fin m),
        ({𝒟 : Sample d n |
          rISS α (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
            (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟) = S} ∩
          ⋂ i ∈ S, {𝒟 : Sample d n | τ ≤ P.regFun ((𝒟 (Fin.castLE hm i)).1)}) := by
    ext 𝒟
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hsub
      refine ⟨_, rfl, fun i hi ↦ ?_⟩
      exact mem_superLevelSet_iff.mp
        (hsub (mem_issSelectionSet_iff.mpr ⟨i, hi, le_rfl⟩))
    · rintro ⟨S, hS, hall⟩ x hx
      rw [mem_issSelectionSet_iff, hS] at hx
      obtain ⟨i, hiS, hix⟩ := hx
      exact hU hix (mem_superLevelSet_iff.mpr (hall i hiS))
  rw [heq]
  refine MeasurableSet.iUnion fun S ↦
    (measurableSet_rISS_subsample_eq σ τ α hm S).inter
      (MeasurableSet.biInter S.countable_toSet fun i _ ↦ ?_)
  exact measurableSet_le measurable_const
    ((measurable_regFun P).comp (measurable_fst.comp (measurable_pi_apply (Fin.castLE hm i))))

/-- Conditional Type I error control of `issSelectionSet` over `classUpp d τ σ`: for any `m ≤ n`,
`σ > 0`, `α ∈ (0, 1)`, `P ∈ classUpp d τ σ`, and covariate sample `X`,
`1 - α ≤ (P.condSampleMeasure X).real {𝒟 | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun}`.
-/
theorem condSampleMeasure_issSelectionSet_subset_superLevelSet_ge_of_mem_classUpp
    {d n m : ℕ} (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classUpp d τ σ) (X : Fin n → (Fin d → ℝ)) :
    1 - α ≤ (P.condSampleMeasure X).real
      {𝒟 : Sample d n | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun} := by
  classical
  obtain ⟨hP_prob, hP_upp, _⟩ := mem_classUpp_iff.mp hP
  let _ := hP_prob.isProbabilityMeasure_condSampleMeasure X
  let X_sub : Fin m → (Fin d → ℝ) := fun j ↦ X (Fin.castLE hm j)
  let fp : Sample d n → (Fin m → ℝ) := fun 𝒟 j ↦ pHat (X_sub j) σ τ 𝒟
  have hfp_meas : Measurable fp :=
    measurable_pi_iff.mpr fun j ↦ measurable_pHat (X_sub j) σ τ
  let Qset : Set (Measure (Fin m → ℝ)) :=
    {Q | ∃ P' ∈ classUpp d τ σ, Q = (P'.condSampleMeasure X).map fp}
  let H_star : Fin m → Set (CovariateResponseLaw d) :=
    fun i ↦ {P' ∈ classUpp d τ σ | P'.regFun (X_sub i) < τ}
  let H : Fin m → Set (Measure (Fin m → ℝ)) :=
    fun i ↦ {Q | ∃ P' ∈ H_star i, Q = (P'.condSampleMeasure X).map fp}
  have hQset_valid :
      ∀ Q ∈ Qset, IsProbabilityMeasure Q ∧ ∀ᵐ p ∂Q, ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1 := by
    rintro _ ⟨P', hP', rfl⟩
    let _ := (mem_classUpp_iff.mp hP').1.isProbabilityMeasure_condSampleMeasure X
    refine ⟨(Measure.isProbabilityMeasure_map_iff hfp_meas.aemeasurable).mpr inferInstance, ?_⟩
    have hE_meas : MeasurableSet {p : Fin m → ℝ | ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1} := by
      have heq : {p : Fin m → ℝ | ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1} =
          ⋂ i : Fin m, ({p : Fin m → ℝ | 0 < p i} ∩ {p : Fin m → ℝ | p i ≤ 1}) := by
        ext p; simp [Set.mem_Ioc]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
          (measurableSet_le (measurable_pi_apply i) measurable_const)
    rw [ae_iff]
    change (P'.condSampleMeasure X).map fp
        {p : Fin m → ℝ | ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1}ᶜ = 0
    rw [Measure.map_apply hfp_meas hE_meas.compl]
    have hpre_empty : fp ⁻¹' {p : Fin m → ℝ | ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1}ᶜ = ∅ := by
      ext 𝒟
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_not]
      intro i
      exact pHat_mem_Ioc (X_sub i) σ τ 𝒟
    rw [hpre_empty, measure_empty]
  have hH_valid :
      ∀ i : Fin m, H i ⊆ {Q ∈ Qset | ∀ t ∈ Set.Ioc (0 : ℝ) 1, Q.real {p | p i ≤ t} ≤ t} := by
    rintro i _ ⟨P', ⟨hP'_upp, hP'_lt⟩, rfl⟩
    refine ⟨⟨P', hP'_upp, rfl⟩, fun t ht ↦ ?_⟩
    have ht_meas : MeasurableSet {p : Fin m → ℝ | p i ≤ t} :=
      measurableSet_le (measurable_pi_apply i) measurable_const
    rw [map_measureReal_apply hfp_meas ht_meas]
    exact condSampleMeasure_pHat_le_le_of_mem_classUpp_Ioc (X_sub i) hσ ht hP'_upp hP'_lt X
  let G' := inducedWeightedDAG X_sub
  have hG'_cons : G'.edges ⊆ (hypothesisGraph H).edges := by
    intro e he
    rw [inducedWeightedDAG_edges] at he
    have hle_X : X_sub e.2 ≤ X_sub e.1 := covLexLt_le (mem_inducedEdges_iff.mp he).1
    rw [mem_hypothesisGraph_edges_iff]
    rintro _ ⟨P', ⟨hP'_upp, hP'_lt⟩, rfl⟩
    refine ⟨P', ⟨hP'_upp, ?_⟩, rfl⟩
    by_contra hge
    push Not at hge
    exact hP'_lt.not_ge (mem_superLevelSet_iff.mp
      ((mem_classUpp_iff.mp hP'_upp).2.1 hle_X (mem_superLevelSet_iff.mpr hge)))
  let Q₀ : Measure (Fin m → ℝ) := (P.condSampleMeasure X).map fp
  have hQ₀_mem : Q₀ ∈ Qset := ⟨P, hP, rfl⟩
  have hfwer := controlsFWEROnDAG_rISS Qset hQset_valid H hH_valid G'
    (isPolyforestWeightedDAG_inducedWeightedDAG X_sub) hG'_cons α hα Q₀ hQ₀_mem
  let E_err : Set (Fin m → ℝ) :=
    {p : Fin m → ℝ | (rISS α G' p ∩ trueNullIndices H Q₀).Nonempty}
  have hE_err_meas : MeasurableSet E_err := by
    have heq : E_err = ⋃ S : Finset (Fin m),
        ({p : Fin m → ℝ | rISS α G' p = S} ∩
          {_p : Fin m → ℝ | (S ∩ trueNullIndices H Q₀).Nonempty}) := by
      ext p; simp [E_err]
    rw [heq]
    refine MeasurableSet.iUnion fun S ↦ ?_
    refine (?_ : MeasurableSet {p : Fin m → ℝ | rISS α G' p = S}).inter (MeasurableSet.const _)
    simp_rw [rISS_def]
    suffices ∀ (k : ℕ) (T : Finset (Fin m)),
        MeasurableSet {p : Fin m → ℝ | (rISSStep α G' p)^[k] ∅ = T} from this m S
    intro k
    induction k with
    | zero => intro T; exact MeasurableSet.const (∅ = T)
    | succ k ih =>
      intro T
      have hunion : {p : Fin m → ℝ | (rISSStep α G' p)^[k + 1] ∅ = T} =
          ⋃ R_prev : Finset (Fin m),
            ({p : Fin m → ℝ | (rISSStep α G' p)^[k] ∅ = R_prev} ∩
              ⋃ I₀_s : Finset (Fin m),
                ((⋂ i : Fin m, {p : Fin m → ℝ | i ∈ I₀_s ↔ p i ≤ rISSBudget α G' R_prev i}) ∩
                  {_p : Fin m → ℝ |
                    (if I₀_s = ∅ then R_prev else R_prev ∪ I₀_s ∪ I₀_s.biUnion G'.ancestors) =
                      T})) := by
        ext p
        simp only [Function.iterate_succ_apply', Set.mem_ofPred_eq, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_iInter, rISSStep_def]
        constructor
        · intro h
          let R_prev := (rISSStep α G' p)^[k] ∅
          refine ⟨R_prev, rfl, Finset.univ.filter (fun i ↦ p i ≤ rISSBudget α G' R_prev i),
            fun i ↦ by simp, h⟩
        · rintro ⟨R_prev, hR_prev, I₀_s, hI₀_s, hT⟩
          subst hR_prev
          have hfilt : @Finset.filter (Fin m)
              (fun i ↦ p i ≤ rISSBudget α G' ((rISSStep α G' p)^[k] ∅) i)
              (Classical.decPred _) Finset.univ = I₀_s := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hI₀_s i]
          rw [hfilt]
          exact hT
      rw [hunion]
      refine MeasurableSet.iUnion fun R_prev ↦ (ih R_prev).inter (MeasurableSet.iUnion fun I₀_s ↦
        (MeasurableSet.iInter fun i ↦ ?_).inter (MeasurableSet.const _))
      have hle_m : MeasurableSet {p : Fin m → ℝ | p i ≤ rISSBudget α G' R_prev i} :=
        measurableSet_le (measurable_pi_apply i) measurable_const
      by_cases hi : i ∈ I₀_s
      · simpa only [hi, true_iff] using hle_m
      · have hset : {p : Fin m → ℝ | i ∈ I₀_s ↔ p i ≤ rISSBudget α G' R_prev i} =
            ({p : Fin m → ℝ | p i ≤ rISSBudget α G' R_prev i})ᶜ := by ext p; simp [hi]
        rw [hset]; exact hle_m.compl
  have hpull_err : (P.condSampleMeasure X).real (fp ⁻¹' E_err) ≤ α := by
    rwa [← map_measureReal_apply hfp_meas hE_err_meas]
  have hsub_meas : MeasurableSet
      {𝒟 : Sample d n | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun} :=
    measurableSet_issSelectionSet_subset_superLevelSet σ τ α hm hP_upp
  have hcompl_le :
      (P.condSampleMeasure X).real
        ({𝒟 : Sample d n | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun})ᶜ ≤
      (P.condSampleMeasure X).real (fp ⁻¹' E_err) := by
    let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
      fun i ↦ hP_prob.isProbabilityMeasure_cond (X i)
    rw [P.condSampleMeasure_real_apply X hsub_meas.compl,
      P.condSampleMeasure_real_apply X (hE_err_meas.preimage hfp_meas)]
    refine measureReal_mono fun y hy ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hy ⊢
    let 𝒟_y : Sample d n := fun i ↦ (X i, y i)
    have hnot_sub : ¬(issSelectionSet σ τ α hm 𝒟_y ⊆ superLevelSet τ P.regFun) := hy
    rw [Set.not_subset] at hnot_sub
    obtain ⟨z, hz_mem, hz_not⟩ := hnot_sub
    rw [mem_issSelectionSet_iff] at hz_mem
    obtain ⟨i, hi_rISS, hXi_le_z⟩ := hz_mem
    have hXi_lt : P.regFun (X_sub i) < τ := by
      by_contra hge
      push Not at hge
      exact hz_not (hP_upp hXi_le_z (mem_superLevelSet_iff.mpr hge))
    have hi_null : i ∈ trueNullIndices H Q₀ :=
      mem_trueNullIndices_iff.mpr ⟨P, ⟨hP, hXi_lt⟩, rfl⟩
    exact ⟨i, Finset.mem_inter.mpr ⟨by simpa [G', fp, 𝒟_y, X_sub] using hi_rISS, hi_null⟩⟩
  have hprob_compl := probReal_compl_eq_one_sub
    (μ := P.condSampleMeasure X) hsub_meas
  linarith [hcompl_le.trans hpull_err]

/-- Conditional Type I error control of `issSelectionSet` over `classMon d σ`: for any `m ≤ n`,
`σ > 0`, `α ∈ (0, 1)`, `P ∈ classMon d σ`, and covariate sample `X`,
`1 - α ≤ (P.condSampleMeasure X).real {𝒟 | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun}`.
-/
theorem condSampleMeasure_issSelectionSet_subset_superLevelSet_ge
    {d n m : ℕ} (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classMon d σ) (X : Fin n → (Fin d → ℝ)) :
    1 - α ≤ (P.condSampleMeasure X).real
      {𝒟 : Sample d n | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun} :=
  condSampleMeasure_issSelectionSet_subset_superLevelSet_ge_of_mem_classUpp hm hσ hα
    (classMon_subset_classUpp τ σ hP) X

/-- Marginal Type I error control of `issSelectionSet` over `classUpp d τ σ`. -/
theorem sampleMeasure_issSelectionSet_subset_superLevelSet_ge_of_mem_classUpp
    {d n m : ℕ} (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classUpp d τ σ) :
    1 - α ≤ (P.sampleMeasure n).real
      {𝒟 : Sample d n | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun} := by
  obtain ⟨hP_prob, hP_upp, _⟩ := mem_classUpp_iff.mp hP
  exact hP_prob.sampleMeasure_real_ge_of_condSampleMeasure_ge
    (measurableSet_issSelectionSet_subset_superLevelSet σ τ α hm hP_upp)
    (Eventually.of_forall fun X ↦
      condSampleMeasure_issSelectionSet_subset_superLevelSet_ge_of_mem_classUpp hm hσ hα hP X)

/-- Marginal Type I error control of `issSelectionSet` over `classMon d σ`. -/
theorem sampleMeasure_issSelectionSet_subset_superLevelSet_ge
    {d n m : ℕ} (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {P : CovariateResponseLaw d} (hP : P ∈ classMon d σ) :
    1 - α ≤ (P.sampleMeasure n).real
      {𝒟 : Sample d n | issSelectionSet σ τ α hm 𝒟 ⊆ superLevelSet τ P.regFun} :=
  sampleMeasure_issSelectionSet_subset_superLevelSet_ge_of_mem_classUpp hm hσ hα
    (classMon_subset_classUpp τ σ hP)

/-- Membership of `issSelectionSet σ τ α hm` in `typeIControlSets n τ α (classUpp d τ σ)`. -/
theorem issSelectionSet_mem_typeIControlSets_classUpp
    {d n m : ℕ} (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    issSelectionSet (d := d) (n := n) (m := m) σ τ α hm ∈
      typeIControlSets n τ α (classUpp d τ σ) :=
  mem_typeIControlSets_iff.mpr
    ⟨isBorelSelectionRule_issSelectionSet σ τ α hm,
      fun _ hP ↦ sampleMeasure_issSelectionSet_subset_superLevelSet_ge_of_mem_classUpp hm hσ hα hP⟩

/-- Membership of `issSelectionSet σ τ α hm` in `typeIControlSets n τ α (classMon d σ)`. -/
theorem issSelectionSet_mem_typeIControlSets_classMon
    {d n m : ℕ} (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    issSelectionSet (d := d) (n := n) (m := m) σ τ α hm ∈
      typeIControlSets n τ α (classMon d σ) :=
  typeIControlSets_antitone τ α (classMon_subset_classUpp τ σ)
    (issSelectionSet_mem_typeIControlSets_classUpp hm hσ hα)

/-- Membership of `issSelectionSet σ τ α hm` in
`upperHullControlSets n m hm τ α (classUpp d τ σ)`. -/
theorem issSelectionSet_mem_upperHullControlSets_classUpp
    {d n m : ℕ} (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    issSelectionSet (d := d) (n := n) (m := m) σ τ α hm ∈
      upperHullControlSets n m hm τ α (classUpp d τ σ) :=
  mem_upperHullControlSets_iff.mpr
    ⟨issSelectionSet_mem_typeIControlSets_classUpp hm hσ hα,
      fun _ _ ↦ Eventually.of_forall fun 𝒟 ↦ ⟨_, issSelectionSet_def σ τ α hm 𝒟⟩⟩

/-- Membership of `issSelectionSet σ τ α hm` in
`upperHullControlSets n m hm τ α (classMon d σ)`. -/
theorem issSelectionSet_mem_upperHullControlSets_classMon
    {d n m : ℕ} (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    issSelectionSet (d := d) (n := n) (m := m) σ τ α hm ∈
      upperHullControlSets n m hm τ α (classMon d σ) :=
  mem_upperHullControlSets_iff.mpr
    ⟨issSelectionSet_mem_typeIControlSets_classMon hm hσ hα,
      fun _ _ ↦ Eventually.of_forall fun 𝒟 ↦ ⟨_, issSelectionSet_def σ τ α hm 𝒟⟩⟩

/-- Non-degenerate Gaussian regression witness in `classMon d σ`: for every `d ≥ 1` and parameters
`σ τ : ℝ`, there exists a standard-normal-covariate Gaussian linear regression law
`P ∈ classMon d σ` whose regression function `P.regFun x = ∑ j, x j` strictly separates the null
region `{x | P.regFun x < τ}` from the nonempty target superlevel set `superLevelSet τ P.regFun`. -/
theorem exists_nondegenerate_gaussian_mem_classMon {d : ℕ} (hd : 1 ≤ d) (σ τ : ℝ) :
    ∃ P ∈ classMon d σ,
      P.marginal = (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ∧
      (∀ x : Fin d → ℝ, P.regFun x = ∑ j : Fin d, x j) ∧
      {x : Fin d → ℝ | P.regFun x < τ}.Nonempty ∧
      (superLevelSet τ P.regFun).Nonempty := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let η : (Fin d → ℝ) → ℝ := fun x ↦ ∑ j : Fin d, x j
  have hη_meas : Measurable η :=
    Finset.measurable_fun_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  let κ : Kernel (Fin d → ℝ) ℝ :=
    ⟨fun x ↦ gaussianReal (η x) v,
      measurable_gaussianReal.comp (hη_meas.prodMk measurable_const)⟩
  have hκ_apply : ∀ x : Fin d → ℝ, κ x = gaussianReal (η x) v := fun _ ↦ rfl
  have hκ_markov : IsMarkovKernel κ := ⟨fun x ↦ by rw [hκ_apply]; infer_instance⟩
  let P : CovariateResponseLaw d :=
    ⟨Measure.pi fun _ : Fin d ↦ gaussianReal 0 1, κ⟩
  have hreg : ∀ x : Fin d → ℝ, P.regFun x = η x := fun x ↦ by
    rw [CovariateResponseLaw.regFun_def, hκ_apply, integral_id_gaussianReal]
  refine ⟨P, mem_classMon_iff.mpr ⟨(isJointProbLaw_def P).mpr ⟨inferInstance, hκ_markov⟩, ?_,
      fun x ↦ ?_⟩, rfl, hreg, ?_, ?_⟩
  · intro x y hxy
    rw [hreg x, hreg y]
    exact Finset.sum_le_sum fun j _ ↦ hxy j
  · rw [hreg x, hκ_apply]
    have hlaw : HasLaw (fun y : ℝ ↦ y - η x) (gaussianReal 0 v) (gaussianReal (η x) v) := by
      simpa [sub_self] using
        (gaussianReal_sub_const (X := id) (μ := η x) (v := v)
          ⟨measurable_id.aemeasurable, by simp⟩ (η x))
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [← mgf_pos_iff, mgf_gaussianReal hlaw t]
      exact Real.exp_pos _
    · rw [mgf_gaussianReal hlaw t]
      simp [v]
  · let j₀ : Fin d := ⟨0, hd⟩
    refine ⟨Function.update 0 j₀ (τ - 1), ?_⟩
    rw [Set.mem_ofPred_eq, hreg]
    simp [η, Finset.sum_update_of_mem (Finset.mem_univ j₀)]
  · let j₀ : Fin d := ⟨0, hd⟩
    refine ⟨Function.update 0 j₀ (τ + 1), ?_⟩
    rw [mem_superLevelSet_iff, hreg]
    simp [η, Finset.sum_update_of_mem (Finset.mem_univ j₀)]

end Papers.arxiv_2305_04852
