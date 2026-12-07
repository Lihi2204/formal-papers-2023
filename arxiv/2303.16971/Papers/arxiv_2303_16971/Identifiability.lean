module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Tasche, "Sparse joint shift in
   multinomial classification", arXiv:2303.16971 (v3), https://arxiv.org/abs/2303.16971, DOI:
   https://doi.org/10.3934/fods.2024012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2303_16971.Characterization
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.CondVar

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Identifiability, Binary Conditional Variance, and Sufficiency under Sparse Joint Shift

Formalizes identifiability, the binary conditional-variance rank characterization, statistical
sufficiency, and inheritance of conditional distribution invariance for sparse joint shift (SJS)
from Dirk Tasche, *Sparse joint shift in multinomial classification* (`arXiv:2303.16971v3`).

## Main declarations

* `Papers.arxiv_2303_16971.condExpMatrix` and `condExpBayesMatrix`: conditional expectation and
  Bayes-quotient random matrices.
* `Papers.arxiv_2303_16971.condLExp_total_law`, `condExp_total_law`, and
  `condExp_total_law_eq_mulVec`: law of total conditional expectation.
* `Papers.arxiv_2303_16971.identifiability_trim_eq`, `identifiability`, and
  `identifiability_of_condExpBayesMatrix`: target-measure identifiability.
* `Papers.arxiv_2303_16971.IsCrispClassifier`,
  `condExpBayesMatrix_rank_eq_two_ae_iff_condVar_pos`,
  `prob_condExpBayesMatrix_rank_eq_two_pos_iff`, and
  `prob_condExpMatrix_rank_eq_two_eq_one_iff_of_bot`: crisp classifiers and binary
  conditional-variance rank identities.
* `Papers.arxiv_2303_16971.isStatSufficient_labelSigma_iff`,
  `isStatSufficient_iff_condExp_sup_labelSigma`, `isStatSufficient_iff_condLExp_cond_eq`,
  `isStatSufficient_iff_condExp_cond_eq`, and
  `condExpBayesMatrix_rank_le_one_of_isStatSufficient`: statistical sufficiency.
* `Papers.arxiv_2303_16971.IsStatSufficient.condDistInvariant_and_target_sufficient`:
  inheritance of conditional distribution invariance and target sufficiency.

## Source correspondence

* `SparseJointShift.tex` (`arXiv:2303.16971v3`): Section 4.2 and Appendix B.

## Formalization Notes

In Lemma 4.8 (`\label{le:binary}`, `arXiv:2303.16971v3`), for general `G ≠ ⊥`, `\label{eq:binary}`
is equivalent to `0 < P[rank R = 2]` (`prob_condExpBayesMatrix_rank_eq_two_pos_iff`); the `= 1`
equivalence holds when `G = ⊥` (`prob_condExpMatrix_rank_eq_two_eq_one_iff_of_bot`), while
`P[rank R = 2] = 1 → P[P[A_1 | H] = P[A_1 | G]] < 1` holds for all `G ≤ H`
(`README.md#formalization-notes`). -/

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Matrix ProbabilityTheory
namespace Papers.arxiv_2303_16971

local notation:max "indR" "(" s ")" => Set.indicator s (fun _ ↦ (1 : ℝ))
local notation:max "indE" "(" s ")" => Set.indicator s (fun _ ↦ (1 : ℝ≥0∞))
variable {Ω : Type*}
private lemma sigmaFinite_trim {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    [IsFiniteMeasure μ] : @SigmaFinite Ω m (μ.trim hm) :=
  @IsFiniteMeasure.toSigmaFinite Ω m _ (isFiniteMeasure_trim hm)
private lemma indE_eq_ofReal (s : Set Ω) : indE(s) = fun ω ↦ ENNReal.ofReal (indR(s) ω) := by
  ext ω; by_cases hω : ω ∈ s <;> simp [hω]
private lemma mul_indR (s : Set Ω) (f : Ω → ℝ) : f * indR(s) = s.indicator f := by
  ext ω; by_cases hω : ω ∈ s <;> simp [hω]
/-- Random matrix `R(μ, G, n)` of class-conditional expectations. -/
noncomputable def condExpMatrix {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    (G : MeasurableSpace Ω) {n ℓ : ℕ} (A : Fin ℓ → Set Ω) (X : Fin n → Ω → ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin ℓ) ℝ := Matrix.of fun i j ↦ (μ[|A j])[X i | G] ω
lemma condExpMatrix_def {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω) (G : MeasurableSpace Ω)
    {n ℓ : ℕ} (A : Fin ℓ → Set Ω) (X : Fin n → Ω → ℝ) (ω : Ω) :
    condExpMatrix μ G A X ω = Matrix.of fun i j ↦ (μ[|A j])[X i | G] ω := by rfl
@[simp] lemma condExpMatrix_apply {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    (G : MeasurableSpace Ω) {n ℓ : ℕ} (A : Fin ℓ → Set Ω) (X : Fin n → Ω → ℝ) (ω : Ω)
    (i : Fin n) (j : Fin ℓ) : condExpMatrix μ G A X ω i j = (μ[|A j])[X i | G] ω := by rfl
/-- Bayes-quotient matrix `μ[1_{A j} X i | G] / μ[1_{A j} | G]`. -/
noncomputable def condExpBayesMatrix {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    (G : MeasurableSpace Ω) {n ℓ : ℕ} (A : Fin ℓ → Set Ω) (X : Fin n → Ω → ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin ℓ) ℝ := Matrix.of fun i j ↦
  μ[(A j).indicator (X i) | G] ω / μ[(A j).indicator (fun _ ↦ (1 : ℝ)) | G] ω
lemma condExpBayesMatrix_def {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω) (G : MeasurableSpace Ω)
    {n ℓ : ℕ} (A : Fin ℓ → Set Ω) (X : Fin n → Ω → ℝ) (ω : Ω) :
    condExpBayesMatrix μ G A X ω = Matrix.of fun i j ↦
      μ[(A j).indicator (X i) | G] ω / μ[(A j).indicator (fun _ ↦ (1 : ℝ)) | G] ω := by rfl
@[simp] lemma condExpBayesMatrix_apply {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    (G : MeasurableSpace Ω) {n ℓ : ℕ} (A : Fin ℓ → Set Ω) (X : Fin n → Ω → ℝ) (ω : Ω)
    (i : Fin n) (j : Fin ℓ) : condExpBayesMatrix μ G A X ω i j =
      μ[(A j).indicator (X i) | G] ω / μ[(A j).indicator (fun _ ↦ (1 : ℝ)) | G] ω := by rfl
/-- `condExpMatrix μ G A X` is `G`-measurable. -/
theorem measurable_condExpMatrix {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    (G : MeasurableSpace Ω) {n ℓ : ℕ} (A : Fin ℓ → Set Ω) (X : Fin n → Ω → ℝ) :
    Measurable[G] (condExpMatrix μ G A X) :=
  Matrix.measurable_iff.2 fun _ _ ↦ stronglyMeasurable_condExp.measurable
/-- `condExpMatrix μ G A X` is `G`-strongly measurable. -/
theorem stronglyMeasurable_condExpMatrix {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    (G : MeasurableSpace Ω) {n ℓ : ℕ} (A : Fin ℓ → Set Ω) (X : Fin n → Ω → ℝ) :
    StronglyMeasurable[G] (condExpMatrix μ G A X) := by
  have hm : Measurable[G] (fun ω (i : Fin n) (j : Fin ℓ) ↦ (μ[|A j])[X i | G] ω) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ stronglyMeasurable_condExp.measurable
  exact continuous_id.matrixOf.comp_stronglyMeasurable hm.stronglyMeasurable
/-- `condExpBayesMatrix μ G A X` is `G`-measurable. -/
theorem measurable_condExpBayesMatrix {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    (G : MeasurableSpace Ω) {n ℓ : ℕ} (A : Fin ℓ → Set Ω) (X : Fin n → Ω → ℝ) :
    Measurable[G] (condExpBayesMatrix μ G A X) := Matrix.measurable_iff.2 fun _ _ ↦
  stronglyMeasurable_condExp.measurable.div stronglyMeasurable_condExp.measurable
/-- `condExpBayesMatrix μ G A X` is `G`-strongly measurable. -/
theorem stronglyMeasurable_condExpBayesMatrix {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    (G : MeasurableSpace Ω) {n ℓ : ℕ} (A : Fin ℓ → Set Ω) (X : Fin n → Ω → ℝ) :
    StronglyMeasurable[G] (condExpBayesMatrix μ G A X) := by
  have hm : Measurable[G] (fun ω (i : Fin n) (j : Fin ℓ) ↦
      μ[(A j).indicator (X i) | G] ω / μ[indR(A j) | G] ω) := measurable_pi_iff.2 fun _ ↦
    measurable_pi_iff.2 fun _ ↦
      stronglyMeasurable_condExp.measurable.div stronglyMeasurable_condExp.measurable
  exact continuous_id.matrixOf.comp_stronglyMeasurable hm.stronglyMeasurable

private lemma measurable_matrix_rank {n ℓ : ℕ} :
    Measurable (Matrix.rank : Matrix (Fin n) (Fin ℓ) ℝ → ℕ) := by
  have hle : ∀ p : ℕ, MeasurableSet {M : Matrix (Fin n) (Fin ℓ) ℝ | p ≤ M.rank} := fun p ↦ by
    have h_eq : {M : Matrix (Fin n) (Fin ℓ) ℝ | p ≤ M.rank} =
        ⋃ (r : Fin p ↪ Fin n) (c : Fin p ↪ Fin ℓ), {M | (M.submatrix r c).det ≠ 0} := by
      ext M; simp [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    rw [h_eq]; exact MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun c ↦
      (((Continuous.matrix_det continuous_id).measurable.comp (Matrix.measurable_iff.2 fun _ _ ↦
        Matrix.measurable_apply)) (measurableSet_singleton 0)).compl
  intro s _; have hs : Matrix.rank ⁻¹' s = ⋃ k ∈ s, ({M : Matrix (Fin n) (Fin ℓ) ℝ | k ≤ M.rank} \
      {M : Matrix (Fin n) (Fin ℓ) ℝ | k + 1 ≤ M.rank}) := by
    ext M; simp only [mem_preimage, mem_iUnion, mem_sdiff, mem_ofPred_eq, not_le,
      Nat.lt_add_one_iff]
    exact ⟨fun h ↦ ⟨M.rank, h, le_rfl, le_rfl⟩, fun ⟨k, hk, h1, h2⟩ ↦ le_antisymm h2 h1 ▸ hk⟩
  rw [hs]; exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ (hle k).diff (hle (k + 1))
private lemma condExp_indicator_bounds {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s) :
    (0 ≤ᵐ[μ] μ[indR(s) | m]) ∧ (μ[indR(s) | m] ≤ᵐ[μ] (fun _ ↦ (1 : ℝ))) :=
  ⟨condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
    (condExp_mono ((integrable_const (1 : ℝ)).indicator hs) (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω])).trans_eq
      (Filter.EventuallyEq.of_eq (condExp_const (μ := μ) hm (1 : ℝ)))⟩
private lemma measure_inter_condExp_le_zero_eq_zero {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s) :
    μ (s ∩ {ω | μ[indR(s) | m] ω ≤ 0}) = 0 := by
  let E0 : Set Ω := {ω | μ[indR(s) | m] ω ≤ 0}; have hE0 : MeasurableSet[m] E0 :=
    measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have h_int : ∫ ω in E0, μ[indR(s) | m] ω ∂μ = 0 :=
    le_antisymm (setIntegral_nonpos (hm _ hE0) fun _ hω ↦ hω)
      (setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae (condExp_indicator_bounds hm μ hs).1))
  rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hs) hE0,
    setIntegral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
    Set.inter_comm E0 s, measureReal_def] at h_int
  exact (ENNReal.toReal_eq_zero_iff _).1 h_int |>.resolve_right (measure_ne_top μ _)

/-- Column `j` of `condExpBayesMatrix` agrees `μ[|A j]`-a.s. with column `j` of `condExpMatrix`. -/
theorem condExpBayesMatrix_col_ae_eq_condExpMatrix {m₀ G : MeasurableSpace Ω} (hG : G ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {n ℓ : ℕ} {A : Fin ℓ → Set Ω} {X : Fin n → Ω → ℝ}
    {j : Fin ℓ} (hAj : MeasurableSet[m₀] (A j)) (hAj0 : μ (A j) ≠ 0)
    (hX : ∀ i, Integrable (X i) μ) :
    ∀ᵐ ω ∂μ[|A j], ∀ i : Fin n, condExpBayesMatrix μ G A X ω i j = condExpMatrix μ G A X ω i j :=
  ae_all_iff.2 fun i ↦ (cond_condExp_ae_eq_div hG μ hAj hAj0 (hX i)).symm
/-- Whenever `0 < μ[1_{A j} | G]` `μ`-a.e., `condExpBayesMatrix` and `condExpMatrix` agree a.e. -/
theorem condExpBayesMatrix_ae_eq_condExpMatrix {m₀ G : MeasurableSpace Ω} (hG : G ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {n ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) {X : Fin n → Ω → ℝ} (hX : ∀ i, Integrable (X i) μ)
    (hpos : ∀ j, ∀ᵐ ω ∂μ, 0 < μ[(A j).indicator (fun _ ↦ (1 : ℝ)) | G] ω) :
    condExpBayesMatrix μ G A X =ᵐ[μ] condExpMatrix μ G A X := by
  have hentry : ∀ (i : Fin n) (j : Fin ℓ),
      ∀ᵐ ω ∂μ, condExpBayesMatrix μ G A X ω i j = condExpMatrix μ G A X ω i j := fun i j ↦ by
    by_cases hAj0 : μ (A j) = 0
    · have hce0 : μ[indR(A j) | G] =ᵐ[μ] 0 := (condExp_congr_ae (indicator_ae_eq_zero.2
        (measure_mono_null Set.inter_subset_left hAj0))).trans
        (Filter.EventuallyEq.of_eq (condExp_zero (μ := μ) (m := G)))
      filter_upwards [hpos j, hce0] with ω hlt hz using absurd (hz.trans (Pi.zero_apply ω)) hlt.ne'
    · have hrest := ae_restrict_pos_condExp_of_ae_cond hG μ (hAm j)
        ((stronglyMeasurable_condExp.div stronglyMeasurable_condExp).measurableSet_eq_fun
          stronglyMeasurable_condExp) ((cond_condExp_ae_eq_div hG μ (hAm j) hAj0 (hX i)).symm)
      have hE : MeasurableSet[m₀] {ω | 0 < μ[indR(A j) | G] ω} :=
        hG _ (measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable)
      filter_upwards [(ae_restrict_iff' hE).1 hrest, hpos j] with _ hω hp using hω hp
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hentry i j] with _ hω
  exact Matrix.ext fun i j ↦ hω i j

/-- Law of total conditional Lebesgue expectation. -/
theorem condLExp_total_law {m₀ G : MeasurableSpace Ω} (hG : G ≤ m₀) (μ : Measure[m₀] Ω)
    [IsFiniteMeasure μ] {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ j, MeasurableSet[m₀] (A j))
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ j, A j) = Set.univ) (X : Ω → ℝ≥0∞) :
    μ⁻[X | G] =ᵐ[μ] fun ω ↦ ∑ j : Fin ℓ,
      (μ[|A j])⁻[X | G] ω * μ⁻[(A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) | G] ω := by
  have hm_le : G ⊔ labelSigma A ≤ m₀ := sup_le hG (labelSigma_le hAm)
  have := sigmaFinite_trim hm_le μ; have := sigmaFinite_trim hG μ
  have h_bayes := condLExp_congr_ae (mΩ := G)
    (generalized_bayes_condLExp μ G hG hAm hdisj huniv (X := X))
  let term : Fin ℓ → Ω → ℝ≥0∞ := fun j ↦ (μ[|A j])⁻[X | G] * indE(A j)
  have h_rw : (fun ω ↦ ∑ j : Fin ℓ, (A j).indicator (fun ω' ↦ (μ[|A j])⁻[X | G] ω') ω) =
      ∑ j ∈ (Finset.univ : Finset (Fin ℓ)), term j := by
    ext ω; simp only [Finset.sum_apply, term, Pi.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hω : ω ∈ A j <;> simp [hω]
  rw [h_rw] at h_bayes
  filter_upwards [(TauCeti.MeasureTheory.condLExp_condLExp_of_le (P := μ) (X := X)
      (le_sup_left : G ≤ G ⊔ labelSigma A) hm_le).symm, h_bayes,
    condLExp_finsetSum (P := μ) G Finset.univ (X := term) fun j ↦
      ((measurable_condLExp' G (μ[|A j]) X).mul (measurable_const.indicator (hAm j))).aemeasurable,
    ae_all_iff.2 fun j ↦ TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hG
      (measurable_condLExp G (μ[|A j]) X) (measurable_const.indicator (hAm j)).aemeasurable] with
    _ ht hb hs hp
  rw [ht, hb, hs]; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hp j
private lemma integrable_indicator_condExp_cond {m₀ : MeasurableSpace Ω} (G : MeasurableSpace Ω)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m₀] s) (Y : Ω → ℝ) :
    Integrable ((μ[|s])[Y | G] * indR(s)) μ := by
  rw [mul_indR, integrable_indicator_iff hs]; change Integrable _ (μ.restrict s)
  by_cases hs0 : μ s = 0
  · rw [Measure.restrict_eq_zero.2 hs0]; exact integrable_zero_measure
  · have hsm : (μ s) • μ[|s] = μ.restrict s := by
      change (μ s) • ((μ s)⁻¹ • μ.restrict s) = μ.restrict s
      rw [smul_smul, ENNReal.mul_inv_cancel hs0 (measure_ne_top μ s), one_smul]
    rw [← hsm]; exact (integrable_condExp (μ := μ[|s]) (m := G) (f := Y)).smul_measure
      (measure_ne_top μ s)
/-- Scalar integrable law of total conditional expectation. -/
theorem condExp_total_law {m₀ G : MeasurableSpace Ω} (hG : G ≤ m₀) (μ : Measure[m₀] Ω)
    [IsFiniteMeasure μ] {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ j, MeasurableSet[m₀] (A j))
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ j, A j) = Set.univ)
    {Y : Ω → ℝ} (hY : Integrable Y μ) : μ[Y | G] =ᵐ[μ] fun ω ↦ ∑ j : Fin ℓ,
      (μ[|A j])[Y | G] ω * μ[(A j).indicator (fun _ ↦ (1 : ℝ)) | G] ω := by
  have hm_le : G ⊔ labelSigma A ≤ m₀ := sup_le hG (labelSigma_le hAm)
  have h_bayes := condExp_congr_ae (m := G) (generalized_bayes_condExp μ G hG hAm hdisj huniv hY)
  let term : Fin ℓ → Ω → ℝ := fun j ↦ (μ[|A j])[Y | G] * indR(A j)
  have h_rw : (fun ω ↦ ∑ j : Fin ℓ, (A j).indicator (fun ω' ↦ (μ[|A j])[Y | G] ω') ω) =
      ∑ j ∈ (Finset.univ : Finset (Fin ℓ)), term j := by
    ext ω; simp only [Finset.sum_apply, term]; exact Finset.sum_congr rfl fun j _ ↦
      (congr_fun (mul_indR (A j) ((μ[|A j])[Y | G])) ω).symm
  rw [h_rw] at h_bayes; filter_upwards [(condExp_condExp_of_le (μ := μ) (f := Y)
      (le_sup_left : G ≤ G ⊔ labelSigma A) hm_le).symm, h_bayes,
    condExp_finsetSum (μ := μ) (s := Finset.univ) (f := term)
      (fun j _ ↦ integrable_indicator_condExp_cond G μ (hAm j) Y) G,
    ae_all_iff.2 fun j ↦ condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_condExp (m := G) (μ := μ[|A j]) (f := Y))
      (integrable_indicator_condExp_cond G μ (hAm j) Y)
      ((integrable_const (1 : ℝ)).indicator (hAm j))] with _ ht hb hs hp
  rw [ht, hb, hs]; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hp j
/-- Matrix-vector total conditional expectation (`\label{eq:matrix}` of `\label{le:total}`). -/
theorem condExp_total_law_eq_mulVec {m₀ G : MeasurableSpace Ω} (hG : G ≤ m₀) (μ : Measure[m₀] Ω)
    [IsFiniteMeasure μ] {n ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ j, MeasurableSet[m₀] (A j))
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ j, A j) = Set.univ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Integrable (X i) μ) :
    (fun ω i ↦ μ[X i | G] ω) =ᵐ[μ] fun ω ↦ condExpMatrix μ G A X ω *ᵥ
      fun j ↦ μ[(A j).indicator (fun _ ↦ (1 : ℝ)) | G] ω := by
  filter_upwards [ae_all_iff.2 fun i ↦ condExp_total_law hG μ hAm hdisj huniv (hX i)] with _ hω
  ext i; simpa [Matrix.mulVec, dotProduct] using hω i

private lemma ae_eq_ac {m m₀ : MeasurableSpace Ω} {β : Type*} [MeasurableSpace β] [MeasurableEq β]
    (hm : m ≤ m₀) {P Q : Measure[m₀] Ω} (hac : Q.trim hm ≪ P.trim hm) {f g : Ω → β}
    (h : f =ᵐ[P] g) (hf : Measurable[m] f) (hg : Measurable[m] g) : f =ᵐ[Q] g :=
  ae_ac_transfer_of_measurable hm hac hf hg h
private lemma cond_trim_ac_of_sup_ac_single {m₀ H : MeasurableSpace Ω} (hH : H ≤ m₀)
    {P Q' : Measure[m₀] Ω} [IsFiniteMeasure P] {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j))
    (hac : Q'.trim (sup_le hH (labelSigma_le hAm)) ≪ P.trim (sup_le hH (labelSigma_le hAm)))
    (j : Fin ℓ) : (Q'[|A j]).trim hH ≪ (P[|A j]).trim hH := by
  have hsup : H ⊔ labelSigma A ≤ m₀ := sup_le hH (labelSigma_le hAm); intro s hPs
  obtain ⟨t, hst, htm, ht0⟩ := @exists_measurable_superset_of_null Ω H ((P[|A j]).trim hH) s hPs
  rw [trim_measurableSet_eq hH htm, cond_apply (hAm j)] at ht0; have ht_inter : P (A j ∩ t) = 0 :=
    (mul_eq_zero.1 ht0).resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top P (A j)))
  have hAt : MeasurableSet[H ⊔ labelSigma A] (A j ∩ t) :=
    ((le_sup_right : labelSigma A ≤ H ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem j)).inter
      ((le_sup_left : H ≤ H ⊔ labelSigma A) _ htm)
  rw [← trim_measurableSet_eq hsup hAt] at ht_inter; have hQt := hac ht_inter
  rw [trim_measurableSet_eq hsup hAt] at hQt; refine measure_mono_null hst ?_
  rw [trim_measurableSet_eq hH htm, cond_apply (hAm j), hQt, mul_zero]
private lemma condLExp_eq_of_trim_withDensity {m₀ G H : MeasurableSpace Ω} (hGH : G ≤ H)
    (hH : H ≤ m₀) {μ₁ μ₂ : Measure[m₀] Ω} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω → ℝ≥0∞} (hfm : Measurable[G] f) (hfd : μ₂.trim hH = (μ₁.trim hH).withDensity f)
    {Y : Ω → ℝ≥0∞} (hYm : Measurable[H] Y) : μ₂⁻[Y | G] =ᵐ[μ₂] μ₁⁻[Y | G] := by
  have hG : G ≤ m₀ := hGH.trans hH; have := sigmaFinite_trim hG μ₁; have := sigmaFinite_trim hG μ₂
  let Z : Ω → ℝ≥0∞ := μ₁⁻[Y | G]; have hZm_G : Measurable[G] Z := measurable_condLExp G μ₁ Y
  have hZm_H : Measurable[H] Z := hZm_G.mono hGH le_rfl; have hfm_H := hfm.mono hGH le_rfl
  refine (ae_eq_condLExp hG μ₂ Y hZm_G fun s hs ↦ ?_).symm; have hsH := hGH s hs
  calc ∫⁻ ω in s, Z ω ∂μ₂
    _ = ∫⁻ ω in s, (f * Z) ω ∂μ₁ := by
        rw [← setLIntegral_trim hH hZm_H hsH, hfd, @setLIntegral_withDensity_eq_lintegral_mul₀ Ω H
          (μ₁.trim hH) f hfm_H.aemeasurable Z hZm_H.aemeasurable s hsH,
          setLIntegral_trim hH (hfm_H.mul hZm_H) hsH]
    _ = ∫⁻ ω in s, (f * Y) ω ∂μ₁ := TauCeti.MeasureTheory.setLIntegral_mul_condLExp hG
        (hYm.mono hH le_rfl).aemeasurable hfm hs
    _ = ∫⁻ ω in s, Y ω ∂μ₂ := by
        rw [← setLIntegral_trim hH (hfm_H.mul hYm) hsH,
          ← @setLIntegral_withDensity_eq_lintegral_mul₀ Ω H (μ₁.trim hH) f hfm_H.aemeasurable Y
            hYm.aemeasurable s hsH, ← hfd, setLIntegral_trim hH hYm hsH]
private lemma condLExp_class_term_eq_of_sjs {m₀ F' G H : MeasurableSpace Ω} (hF'G : F' ≤ G)
    (hGH : G ≤ H) (hH : H ≤ m₀) {P Q' : Measure[m₀] Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q'] {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ j, MeasurableSet[m₀] (A j))
    (hP_pos : ∀ j, P (A j) ≠ 0)
    (hQ'_ac : Q'.trim (sup_le hH (labelSigma_le hAm)) ≪ P.trim (sup_le hH (labelSigma_le hAm)))
    (hSJS' : IsSparseJointShift P Q' F' H A) {X : Fin ℓ → Ω → ℝ} (hXm : ∀ i, Measurable[H] (X i))
    (hXnn : ∀ i ω, 0 ≤ X i ω) (hXint : ∀ i, Integrable (X i) P) (i j : Fin ℓ) :
    (fun ω ↦ (Q'[|A j])⁻[fun ω' ↦ ENNReal.ofReal (X i ω') | G] ω * Q'⁻[indE(A j) | G] ω) =ᵐ[Q']
      fun ω ↦ ENNReal.ofReal (condExpMatrix P G A X ω i j * Q'[indR(A j) | G] ω) := by
  have hG : G ≤ m₀ := hGH.trans hH; have hF'H : F' ≤ H := ((isSparseJointShift_def P Q' F' H A).1
    hSJS').1; have hF'm₀ : F' ≤ m₀ := hF'H.trans hH
  have hQ'_ind_enn : Q'⁻[indE(A j) | G] =ᵐ[Q'] fun ω ↦ ENNReal.ofReal (Q'[indR(A j) | G] ω) := by
    rw [indE_eq_ofReal]; exact condLExp_ofReal (μ := Q') G
      ((integrable_const (1 : ℝ)).indicator (hAm j))
      (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hQ'_ind_nn := (condExp_indicator_bounds hG Q' (hAm j)).1; by_cases hQ'j : Q' (A j) = 0
  · have hce0 : Q'[indR(A j) | G] =ᵐ[Q'] 0 := (condExp_congr_ae (indicator_ae_eq_zero.2
      (measure_mono_null Set.inter_subset_left hQ'j))).trans
      (Filter.EventuallyEq.of_eq (condExp_zero (μ := Q') (m := G)))
    filter_upwards [hQ'_ind_enn, hce0] with _ henn h0 using by simp [henn, h0]
  · have : @IsProbabilityMeasure Ω m₀ P[|A j] := cond_isProbabilityMeasure (hP_pos j)
    have : @IsProbabilityMeasure Ω m₀ Q'[|A j] := cond_isProbabilityMeasure hQ'j
    have hac_H := cond_trim_ac_of_sup_ac_single hH hAm hQ'_ac j
    have hac_G_cond := ac_trim_of_le hGH hH hac_H
    have : @IsProbabilityMeasure Ω H ((P[|A j]).trim hH) := isProbabilityMeasure_trim hH P[|A j]
    have : @IsProbabilityMeasure Ω H ((Q'[|A j]).trim hH) := isProbabilityMeasure_trim hH Q'[|A j]
    obtain ⟨fd, hfdm, hfd⟩ := (exists_condExp_density_iff_condExp_eq hF'H hac_H).2 fun s hs ↦ by
      have hs₀ : MeasurableSet[m₀] s := hH s hs
      have h_m₀ := (ae_eq_condExp_indicator_iff_common_version hF'm₀ (ac_trim_of_le hF'H hH hac_H)
        hs₀).2 (((isSparseJointShift_def P Q' F' H A).1 hSJS').2 j s hs)
      have hQ_tr := condExp_trim_ae_eq hF'H hH Q'[|A j] (measurable_const.indicator hs)
        ((integrable_const (1 : ℝ)).indicator hs₀)
      have hm_tr : ∀ μ : Measure[H] Ω,
          Measurable[H] (MeasureTheory.condExp (m₀ := H) F' μ indR(s)) := fun μ ↦
        ((stronglyMeasurable_condExp (m := F') (m₀ := H) (μ := μ)).mono hF'H).measurable
      have hP_tr := ae_eq_ac hH hac_H (condExp_trim_ae_eq hF'H hH P[|A j]
        (measurable_const.indicator hs) ((integrable_const (1 : ℝ)).indicator hs₀))
        (hm_tr ((P[|A j]).trim hH))
        ((stronglyMeasurable_condExp (m := F') (m₀ := m₀) (μ := P[|A j])).mono hF'H).measurable
      exact ae_eq_trim_of_measurable hH (hm_tr ((Q'[|A j]).trim hH)) (hm_tr ((P[|A j]).trim hH))
        ((hQ_tr.and (h_m₀.and hP_tr)).mono fun _ ⟨h1, h2, h3⟩ ↦ h1.trans (h2.trans h3.symm))
    let X_enn : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (X i ω)
    have hX_int_cond : Integrable (X i) P[|A j] :=
      (hXint i).integrableOn.integrable.smul_measure (ENNReal.inv_ne_top.2 (hP_pos j))
    have h_on_pos := ae_restrict_pos_condExp_of_ae_cond hG Q' (hAm j)
      (hp := (measurableSet_eq_fun (measurable_condLExp G Q'[|A j] X_enn)
        stronglyMeasurable_condExp.measurable.ennreal_ofReal).inter
        ((@stronglyMeasurable_const Ω ℝ G _ 0).measurableSet_le stronglyMeasurable_condExp))
      (((condLExp_eq_of_trim_withDensity hGH hH (hfdm.mono hF'G le_rfl) hfd
          (hXm i).ennreal_ofReal).trans (ae_eq_ac hG hac_G_cond
          (condLExp_ofReal (μ := P[|A j]) G hX_int_cond (Filter.Eventually.of_forall (hXnn i)))
          (measurable_condLExp G P[|A j] X_enn)
          stronglyMeasurable_condExp.measurable.ennreal_ofReal)).and
        (ae_prop_ac_transfer hG hac_G_cond
          ((@stronglyMeasurable_const Ω ℝ G _ 0).measurableSet_le stronglyMeasurable_condExp)
          (condExp_nonneg (Filter.Eventually.of_forall (hXnn i)))))
    have hE_pos : MeasurableSet[m₀] {ω | 0 < Q'[indR(A j) | G] ω} :=
      hG _ (measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable)
    filter_upwards [hQ'_ind_enn, hQ'_ind_nn, (ae_restrict_iff' hE_pos).1 h_on_pos] with
      ω henn hnn hpos_imp
    by_cases hpos : 0 < Q'[indR(A j) | G] ω
    · obtain ⟨heq, hRnn⟩ := hpos_imp hpos
      rw [heq, henn, ← ENNReal.ofReal_mul hRnn, condExpMatrix_apply]
    · simp [henn, le_antisymm (not_lt.1 hpos) hnn]
private lemma condLExp_eq_of_trim_eq {m₀ G H : MeasurableSpace Ω} (hGH : G ≤ H) (hH : H ≤ m₀)
    {Q Q' : Measure[m₀] Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (hQQ'_H : Q'.trim hH = Q.trim hH) {Y : Ω → ℝ≥0∞} (hYm : Measurable[H] Y) :
    Q'⁻[Y | G] =ᵐ[Q] Q⁻[Y | G] := by
  have hG : G ≤ m₀ := hGH.trans hH; have := sigmaFinite_trim hG Q; have := sigmaFinite_trim hG Q'
  have hZm_G : Measurable[G] (Q'⁻[Y | G]) := measurable_condLExp G Q' Y
  have hZm_H : Measurable[H] (Q'⁻[Y | G]) := hZm_G.mono hGH le_rfl
  refine ae_eq_condLExp hG Q Y hZm_G fun s hs ↦ ?_; have hsH : MeasurableSet[H] s := hGH s hs
  rw [← setLIntegral_trim hH hZm_H hsH, ← hQQ'_H, setLIntegral_trim hH hZm_H hsH,
    setLIntegral_condLExp hG Q' Y hs, ← setLIntegral_trim hH hYm hsH, hQQ'_H,
    setLIntegral_trim hH hYm hsH]

/-- Trimmed-measure SJS identifiability on `σ(H ∪ A)` under full rank of
`condExpMatrix P (F ⊔ F') A X`. -/
theorem identifiability_trim_eq {m₀ : MeasurableSpace Ω} {P Q Q' : Measure[m₀] Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    {F F' H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hPQ : IsAbsContSetting m₀ P Q H A)
    (hQQ'_H : Q'.trim hPQ.sub_sigma = Q.trim hPQ.sub_sigma)
    (hQ'_ac : Q'.trim hPQ.toIsClassificationSetting.sup_le ≪
      P.trim hPQ.toIsClassificationSetting.sup_le)
    (hSJS : IsSparseJointShift P Q F H A) (hSJS' : IsSparseJointShift P Q' F' H A)
    {X : Fin ℓ → Ω → ℝ} (hXm : ∀ i, Measurable[H] (X i)) (hXnn : ∀ i ω, 0 ≤ X i ω)
    (hXint : ∀ i, Integrable (X i) P)
    (hrank : P {ω | (condExpMatrix P (F ⊔ F') A X ω).rank = ℓ} = 1) :
    Q'.trim hPQ.toIsClassificationSetting.sup_le = Q.trim hPQ.toIsClassificationSetting.sup_le := by
  let G : MeasurableSpace Ω := F ⊔ F'
  have hGH : G ≤ H := sup_le (((isSparseJointShift_def P Q F H A).1 hSJS).1)
    (((isSparseJointShift_def P Q' F' H A).1 hSJS').1)
  have hH : H ≤ m₀ := hPQ.sub_sigma; have hG : G ≤ m₀ := hGH.trans hH
  have hQQ'_G : Q'.trim hG = Q.trim hG := by
    rw [← trim_trim (hm₁₂ := hGH) (hm₂ := hH), hQQ'_H, trim_trim]
  have hac_Q_Q'_G : Q.trim hG ≪ Q'.trim hG := by rw [hQQ'_G]
  have hac_Q'_Q_G : Q'.trim hG ≪ Q.trim hG := by rw [hQQ'_G]
  have hac_Q_Q'_H : Q.trim hH ≪ Q'.trim hH := by rw [hQQ'_H]
  have h_term_nn : ∀ (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ],
      (μ.trim hPQ.toIsClassificationSetting.sup_le ≪ P.trim hPQ.toIsClassificationSetting.sup_le) →
      ∀ i j : Fin ℓ, ∀ᵐ ω ∂μ, 0 ≤ condExpMatrix P G A X ω i j * μ[indR(A j) | G] ω := by
    intro μ _ hμ_ac i j
    have hμ_ac_G := ac_trim_of_le (hGH.trans le_sup_left) hPQ.toIsClassificationSetting.sup_le hμ_ac
    have hR_nn_Ppos := ae_restrict_pos_condExp_of_ae_cond hG P (hPQ.measurable_class j)
      ((@stronglyMeasurable_const Ω ℝ G _ 0).measurableSet_le stronglyMeasurable_condExp)
      (condExp_nonneg (Filter.Eventually.of_forall (hXnn i)))
    have hE_P : MeasurableSet[G] {ω | 0 < P[indR(A j) | G] ω} :=
      measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
    have hR_imp_μ : ∀ᵐ ω ∂μ, 0 < P[indR(A j) | G] ω → 0 ≤ condExpMatrix P G A X ω i j :=
      (ae_prop_ac_transfer hG hμ_ac_G (hE_P.compl.union
        ((@stronglyMeasurable_const Ω ℝ G _ 0).measurableSet_le stronglyMeasurable_condExp))
        (((ae_restrict_iff' (hG _ hE_P)).1 hR_nn_Ppos).mono fun _ hω ↦
          Classical.or_iff_not_imp_left.2 fun hnp ↦ hω (not_not.1 hnp))).mono
        fun _ hω hp ↦ by rw [condExpMatrix_apply]; exact hω.resolve_left (not_not.2 hp)
    let E0 : Set Ω := {ω | P[indR(A j) | G] ω ≤ 0}; have hE0_G : MeasurableSet[G] E0 :=
      measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
    have hP_E0 := measure_inter_condExp_le_zero_eq_zero hG P (hPQ.measurable_class j)
    have hAE0_sup : MeasurableSet[H ⊔ labelSigma A] (A j ∩ E0) :=
      ((le_sup_right : labelSigma A ≤ H ⊔ labelSigma A) _ (measurableSet_labelSigma_of_mem j)).inter
        ((le_sup_left : H ≤ H ⊔ labelSigma A) _ (hGH _ hE0_G))
    have hμ_E0 : μ (A j ∩ E0) = 0 := by
      rw [← trim_measurableSet_eq hPQ.toIsClassificationSetting.sup_le hAE0_sup] at hP_E0 ⊢
      exact hμ_ac hP_E0
    have hμ_int0 : ∫ ω in E0, μ[indR(A j) | G] ω ∂μ = 0 := by
      rw [setIntegral_condExp hG ((integrable_const (1 : ℝ)).indicator (hPQ.measurable_class j))
        hE0_G, setIntegral_indicator (hPQ.measurable_class j), setIntegral_const, smul_eq_mul,
        mul_one, Set.inter_comm E0 (A j), measureReal_def, hμ_E0, ENNReal.toReal_zero]
    have hμ_nn := (condExp_indicator_bounds hG μ (hPQ.measurable_class j)).1
    have hμ_zero_on_E0 := (ae_restrict_iff' (hG _ hE0_G)).1 ((integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae hμ_nn) integrable_condExp.integrableOn).1 hμ_int0)
    filter_upwards [hR_imp_μ, hμ_nn, hμ_zero_on_E0] with ω hRω hμω h0ω
    by_cases hp : 0 < P[indR(A j) | G] ω
    · exact mul_nonneg (hRω hp) hμω
    · simp [h0ω (not_lt.1 hp)]
  let sumR (μ : Measure[m₀] Ω) (i : Fin ℓ) (ω : Ω) : ℝ :=
    ∑ j : Fin ℓ, condExpMatrix P G A X ω i j * μ[indR(A j) | G] ω
  have hsumR_m : ∀ (μ : Measure[m₀] Ω) (i : Fin ℓ), Measurable[G] (sumR μ i) := fun μ i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_condExpMatrix P G A X).eval_matrix (i := i) (j := j)).mul
        (stronglyMeasurable_condExp (m := G) (μ := μ)).measurable
  have h_tot_of : ∀ (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ] (F₀ : MeasurableSpace Ω),
      F₀ ≤ G → (μ.trim hPQ.toIsClassificationSetting.sup_le ≪
        P.trim hPQ.toIsClassificationSetting.sup_le) → IsSparseJointShift P μ F₀ H A →
      ∀ i : Fin ℓ, μ⁻[fun ω ↦ ENNReal.ofReal (X i ω) | G] =ᵐ[μ]
        fun ω ↦ ENNReal.ofReal (sumR μ i ω) := fun μ _ F₀ hF₀G hμ_ac hμ_sjs i ↦
    (condLExp_total_law hG μ hPQ.measurable_class hPQ.pairwise_disjoint hPQ.iUnion_eq_univ _).trans
      (by
        filter_upwards [ae_all_iff.2 fun j ↦ condLExp_class_term_eq_of_sjs hF₀G hGH hH
          hPQ.measurable_class hPQ.pos_source_ne_zero hμ_ac hμ_sjs hXm hXnn hXint i j,
          ae_all_iff.2 fun j ↦ h_term_nn μ hμ_ac i j] with _ hterm hnn
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn j])
  have h_mulVec_eq : ∀ i : Fin ℓ, sumR Q' i =ᵐ[Q] sumR Q i := fun i ↦ by
    let X_enn : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (X i ω)
    have hQ'_tot_Q := ae_eq_ac hG hac_Q_Q'_G (h_tot_of Q' F' le_sup_right hQ'_ac hSJS' i)
      (measurable_condLExp G Q' X_enn) (hsumR_m Q' i).ennreal_ofReal
    have h_sum_Q'_nn : ∀ᵐ ω ∂Q, 0 ≤ sumR Q' i ω := ae_prop_ac_transfer hG hac_Q_Q'_G
      (measurableSet_le measurable_const (hsumR_m Q' i))
      ((ae_all_iff.2 fun j ↦ h_term_nn Q' hQ'_ac i j).mono fun _ hω ↦
        Finset.sum_nonneg fun j _ ↦ hω j)
    have h_sum_Q_nn : ∀ᵐ ω ∂Q, 0 ≤ sumR Q i ω :=
      (ae_all_iff.2 fun j ↦ h_term_nn Q hPQ.ac_sup i j).mono fun _ hω ↦
        Finset.sum_nonneg fun j _ ↦ hω j
    filter_upwards [hQ'_tot_Q, condLExp_eq_of_trim_eq hGH hH hQQ'_H (hXm i).ennreal_ofReal,
      h_tot_of Q F le_sup_left hPQ.ac_sup hSJS i, h_sum_Q'_nn, h_sum_Q_nn] with _ hq' heq hq h1 h2
    exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).1 (hq'.symm.trans (heq.trans hq))
  have hrank_meas : MeasurableSet[G] {ω | (condExpMatrix P G A X ω).rank = ℓ} :=
    (measurable_matrix_rank.comp (measurable_condExpMatrix P G A X)) (measurableSet_singleton ℓ)
  have hrank_Q : ∀ᵐ ω ∂Q, (condExpMatrix P G A X ω).rank = ℓ :=
    ae_prop_ac_transfer hG (ac_trim_of_le hGH hH hPQ.ac_H) hrank_meas
      (ae_iff.2 ((prob_compl_eq_zero_iff (hG _ hrank_meas)).2 hrank))
  have hQ'_G_eq_Q : ∀ j : Fin ℓ, Q'[indR(A j) | G] =ᵐ[Q] Q[indR(A j) | G] := by
    have h_vec : ∀ᵐ ω ∂Q, ∀ j : Fin ℓ, Q'[indR(A j) | G] ω = Q[indR(A j) | G] ω := by
      filter_upwards [hrank_Q, ae_all_iff.2 h_mulVec_eq] with ω hrk hmv
      have hinj : Function.Injective (condExpMatrix P G A X ω).mulVec :=
        (Matrix.rank_eq_card_iff_mulVec_injective (condExpMatrix P G A X ω)).1 (by simpa using hrk)
      exact congr_fun (hinj (funext fun i ↦ by simpa [Matrix.mulVec, dotProduct, sumR] using hmv i))
    exact fun j ↦ h_vec.mono fun _ hω ↦ hω j
  have hQ'_G_eq_Q' : ∀ j : Fin ℓ, Q'[indR(A j) | G] =ᵐ[Q'] Q[indR(A j) | G] := fun j ↦
    ae_eq_ac hG hac_Q'_Q_G (hQ'_G_eq_Q j) stronglyMeasurable_condExp.measurable
      stronglyMeasurable_condExp.measurable
  have hQ'_prior_eq : ∀ j : Fin ℓ, Q' (A j) = Q (A j) := fun j ↦ by
    have h_ind : ∀ (μ : Measure[m₀] Ω) [IsFiniteMeasure μ],
        μ.real (A j) = ∫ ω, μ[indR(A j) | G] ω ∂μ := fun μ _ ↦ by
      rw [integral_condExp hG, integral_indicator (hPQ.measurable_class j),
        setIntegral_const, smul_eq_mul, mul_one]
    have hsm_QG : StronglyMeasurable[G] (Q[indR(A j) | G]) := stronglyMeasurable_condExp
    have hreal : Q'.real (A j) = Q.real (A j) := by
      rw [h_ind Q', integral_congr_ae (hQ'_G_eq_Q' j), integral_trim (μ := Q') hG hsm_QG,
        hQQ'_G, ← integral_trim (μ := Q) hG hsm_QG, ← h_ind Q]
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  have hPQ' : IsAbsContSetting m₀ P Q' H A := { hPQ.toIsClassificationSetting with
    pos_target := fun j ↦ (hQ'_prior_eq j).symm ▸ hPQ.pos_target j, ac_sup := hQ'_ac }
  have hSJS_G := hSJS.mono_features hPQ le_sup_left hGH
  have hSJS'_G := hSJS'.mono_features hPQ' le_sup_right hGH
  let corrTerm : Fin ℓ → Ω → ℝ := fun j ω ↦
    Q[indR(A j) | G] ω / P[indR(A j) | G] ω * P[indR(A j) | H] ω
  let corrRhs : Fin ℓ → Ω → ℝ := fun i ω ↦ corrTerm i ω / ∑ j : Fin ℓ, corrTerm j ω
  have hterm_m : ∀ j : Fin ℓ, Measurable[H] (corrTerm j) := fun j ↦
    (((stronglyMeasurable_condExp (m := G) (μ := Q)).mono hGH).measurable.div
      ((stronglyMeasurable_condExp (m := G) (μ := P)).mono hGH).measurable).mul
      (stronglyMeasurable_condExp (m := H) (μ := P)).measurable
  have hpost_eq : ∀ i : Fin ℓ, Q'[indR(A i) | H] =ᵐ[Q] Q[indR(A i) | H] := fun i ↦ by
    have hcorrQ' : Q'[indR(A i) | H] =ᵐ[Q'] corrRhs i := by
      filter_upwards [hSJS'_G.condExp_posterior_eq hPQ' i, ae_all_iff.2 hQ'_G_eq_Q'] with _ hq' hall
      dsimp only [corrRhs, corrTerm]; rw [hq', hall i]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hall j]
    exact (ae_eq_ac hH hac_Q_Q'_H hcorrQ' stronglyMeasurable_condExp.measurable
      ((hterm_m i).div (Finset.measurable_sum Finset.univ fun j _ ↦ hterm_m j))).trans
      (hSJS_G.condExp_posterior_eq hPQ i).symm
  refine @Measure.ext Ω (H ⊔ labelSigma A) _ _ fun M hM ↦ ?_
  rw [trim_measurableSet_eq hPQ.toIsClassificationSetting.sup_le hM,
    trim_measurableSet_eq hPQ.toIsClassificationSetting.sup_le hM]
  obtain ⟨Hi, hHi, rfl⟩ :=
    (sup_labelSigma_measurableSet_iff H hPQ.pairwise_disjoint hPQ.iUnion_eq_univ M).1 hM
  have hdisj_AHi : Pairwise (Disjoint on fun i ↦ A i ∩ Hi i) :=
    fun i j hij ↦ (hPQ.pairwise_disjoint hij).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas_AHi : ∀ i, MeasurableSet[m₀] (A i ∩ Hi i) :=
    fun i ↦ (hPQ.measurable_class i).inter (hH _ (hHi i))
  rw [measure_iUnion hdisj_AHi hmeas_AHi, measure_iUnion hdisj_AHi hmeas_AHi]; refine tsum_congr ?_
  intro i; have hsm_Q'H : StronglyMeasurable[H] (Q'[indR(A i) | H]) := stronglyMeasurable_condExp
  have h_set_ind : ∀ (μ : Measure[m₀] Ω) [IsFiniteMeasure μ],
      μ.real (Hi i ∩ A i) = ∫ ω in Hi i, μ[indR(A i) | H] ω ∂μ := fun μ _ ↦ by
    rw [setIntegral_condExp hH ((integrable_const (1 : ℝ)).indicator (hPQ.measurable_class i))
      (hHi i), setIntegral_indicator (hPQ.measurable_class i), setIntegral_const, smul_eq_mul,
      mul_one]
  have hreal_i : Q'.real (Hi i ∩ A i) = Q.real (Hi i ∩ A i) := by
    rw [h_set_ind Q', setIntegral_trim (μ := Q') hH hsm_Q'H (hHi i), hQQ'_H,
      ← setIntegral_trim (μ := Q) hH hsm_Q'H (hHi i),
      setIntegral_congr_ae (hH _ (hHi i)) ((hpost_eq i).mono fun _ h _ ↦ h), ← h_set_ind Q]
  rw [Set.inter_comm (A i) (Hi i)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal_i
/-- SJS identifiability: `Q' M = Q M` for all
`M ∈ σ(H ∪ A)` when `condExpMatrix P (F ⊔ F') A X` has full rank `P`-almost surely. -/
theorem identifiability {m₀ : MeasurableSpace Ω} {P Q Q' : Measure[m₀] Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    {F F' H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hPQ : IsAbsContSetting m₀ P Q H A)
    (hQQ'_H : Q'.trim hPQ.sub_sigma = Q.trim hPQ.sub_sigma)
    (hQ'_ac : Q'.trim hPQ.toIsClassificationSetting.sup_le ≪
      P.trim hPQ.toIsClassificationSetting.sup_le)
    (hSJS : IsSparseJointShift P Q F H A) (hSJS' : IsSparseJointShift P Q' F' H A)
    {X : Fin ℓ → Ω → ℝ} (hXm : ∀ i, Measurable[H] (X i)) (hXnn : ∀ i ω, 0 ≤ X i ω)
    (hXint : ∀ i, Integrable (X i) P)
    (hrank : P {ω | (condExpMatrix P (F ⊔ F') A X ω).rank = ℓ} = 1)
    (M : Set Ω) (hM : MeasurableSet[H ⊔ labelSigma A] M) : Q' M = Q M := by
  have htrim := identifiability_trim_eq hPQ hQQ'_H hQ'_ac hSJS hSJS' hXm hXnn hXint hrank
  rw [← trim_measurableSet_eq hPQ.toIsClassificationSetting.sup_le hM,
    ← trim_measurableSet_eq hPQ.toIsClassificationSetting.sup_le hM, htrim]
/-- SJS identifiability phrased using `condExpBayesMatrix`. -/
theorem identifiability_of_condExpBayesMatrix {m₀ : MeasurableSpace Ω} {P Q Q' : Measure[m₀] Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    {F F' H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hPQ : IsAbsContSetting m₀ P Q H A)
    (hQQ'_H : Q'.trim hPQ.sub_sigma = Q.trim hPQ.sub_sigma)
    (hQ'_ac : Q'.trim hPQ.toIsClassificationSetting.sup_le ≪
      P.trim hPQ.toIsClassificationSetting.sup_le)
    (hSJS : IsSparseJointShift P Q F H A) (hSJS' : IsSparseJointShift P Q' F' H A)
    {X : Fin ℓ → Ω → ℝ} (hXm : ∀ i, Measurable[H] (X i)) (hXnn : ∀ i ω, 0 ≤ X i ω)
    (hXint : ∀ i, Integrable (X i) P)
    (hrank : P {ω | (condExpBayesMatrix P (F ⊔ F') A X ω).rank = ℓ} = 1)
    (M : Set Ω) (hM : MeasurableSet[H ⊔ labelSigma A] M) : Q' M = Q M := by
  let G : MeasurableSpace Ω := F ⊔ F'
  have hG : G ≤ m₀ := (sup_le (((isSparseJointShift_def P Q F H A).1 hSJS).1)
    (((isSparseJointShift_def P Q' F' H A).1 hSJS').1)).trans hPQ.sub_sigma
  have hrank_meas : MeasurableSet[m₀] {ω | (condExpBayesMatrix P G A X ω).rank = ℓ} :=
    hG _ ((measurable_matrix_rank.comp (measurable_condExpBayesMatrix P G A X))
      (measurableSet_singleton ℓ))
  have hrank_ae : ∀ᵐ ω ∂P, (condExpBayesMatrix P G A X ω).rank = ℓ :=
    ae_iff.2 ((prob_compl_eq_zero_iff hrank_meas).2 hrank)
  have hpos : ∀ j : Fin ℓ, ∀ᵐ ω ∂P, 0 < P[indR(A j) | G] ω := fun j ↦ by
    filter_upwards [hrank_ae, (condExp_indicator_bounds hG P (hPQ.measurable_class j)).1] with
      ω hrk hnnω
    refine lt_of_le_of_ne hnnω fun h0 ↦ ?_
    have hinj : Function.Injective (condExpBayesMatrix P G A X ω).mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective (condExpBayesMatrix P G A X ω)).1
        (by simpa using hrk)
    have hmul0 : condExpBayesMatrix P G A X ω *ᵥ Pi.single j (1 : ℝ) =
        condExpBayesMatrix P G A X ω *ᵥ 0 := by ext i; simp [h0.symm]
    have h10 := congr_fun (hinj hmul0) j; simp at h10
  have hmat_eq := condExpBayesMatrix_ae_eq_condExpMatrix hG P hPQ.measurable_class hXint hpos
  have hrank_cond : P {ω | (condExpMatrix P (F ⊔ F') A X ω).rank = ℓ} = 1 :=
    (measure_congr (hmat_eq.symm.mono fun x hω ↦ show ((condExpMatrix P (F ⊔ F') A X x).rank = ℓ) ↔
      ((condExpBayesMatrix P (F ⊔ F') A X x).rank = ℓ) from by rw [hω])).trans hrank
  exact identifiability hPQ hQQ'_H hQ'_ac hSJS hSJS' hXm hXnn hXint hrank_cond M hM

/-- Hard (crisp) multinomial classifier `C : Fin ℓ → Set Ω`. -/
structure IsCrispClassifier (H : MeasurableSpace Ω) {ℓ : ℕ} (C : Fin ℓ → Set Ω) : Prop where
  /-- Each prediction region `C i` belongs to `H`. -/
  measurable_pred : ∀ i, MeasurableSet[H] (C i)
  /-- Distinct prediction regions are disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on C)
  /-- The prediction regions partition `Ω`. -/
  iUnion_eq_univ : (⋃ i, C i) = Set.univ
lemma isCrispClassifier_iff (H : MeasurableSpace Ω) {ℓ : ℕ} (C : Fin ℓ → Set Ω) :
    IsCrispClassifier H C ↔
      (∀ i, MeasurableSet[H] (C i)) ∧ Pairwise (Disjoint on C) ∧ (⋃ i, C i) = Set.univ :=
  ⟨fun h ↦ ⟨h.measurable_pred, h.pairwise_disjoint, h.iUnion_eq_univ⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma rank_eq_iff_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.rank = n ↔ M.det ≠ 0 := by
  simpa [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det] using
    Matrix.rank_eq_card_iff_mulVec_injective M
private lemma binary_indicator_add_eq_one {A : Fin 2 → Set Ω}
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ j, A j) = Set.univ) (ω : Ω) :
    indR(A 0) ω + indR(A 1) ω = 1 := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (huniv ▸ mem_univ ω); fin_cases j
  · change ω ∈ A 0 at hj; rw [indicator_of_mem hj, indicator_of_notMem
      (fun h1 ↦ (hdisj (by decide : (0 : Fin 2) ≠ 1)).le_bot ⟨hj, h1⟩), add_zero]
  · change ω ∈ A 1 at hj; rw [indicator_of_notMem
      (fun h0 ↦ (hdisj (by decide : (0 : Fin 2) ≠ 1)).le_bot ⟨h0, hj⟩), indicator_of_mem hj,
      zero_add]
private lemma memLp_condExp_indicator {m₀ H : MeasurableSpace Ω} (hH : H ≤ m₀)
    (P : Measure[m₀] Ω) [IsFiniteMeasure P] {s : Set Ω} (hs : MeasurableSet[m₀] s) (p : ℝ≥0∞) :
    MemLp (P[indR(s) | H]) p P := by
  obtain ⟨hnn, hle1⟩ := condExp_indicator_bounds hH P hs
  refine MemLp.of_bound (stronglyMeasurable_condExp.mono hH).aestronglyMeasurable 1 ?_
  filter_upwards [hnn, hle1] with _ h0 h1; rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
private lemma binary_condExp_indicator_mul_posterior {m₀ G H : MeasurableSpace Ω}
    (hGH : G ≤ H) (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsFiniteMeasure P]
    {A : Fin 2 → Set Ω} (hAm : ∀ j, MeasurableSet[m₀] (A j)) (i j : Fin 2) :
    let X : Fin 2 → Ω → ℝ := fun k ↦ P[indR(A k) | H]
    P[(A j).indicator (X i) | G] =ᵐ[P] P[fun ω ↦ X i ω * X j ω | G] := by
  intro X; have hprod_eq : (A j).indicator (X i) = X i * indR(A j) := (mul_indR (A j) (X i)).symm
  exact (condExp_condExp_of_le (μ := P) (f := (A j).indicator (X i)) hGH hH).symm.trans
    (condExp_congr_ae (hprod_eq ▸ condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
      (hprod_eq ▸ (integrable_condExp : Integrable (X i) P).indicator (hAm j))
      ((integrable_const (1 : ℝ)).indicator (hAm j))))
private lemma binary_bayes_numerator_det_ae_eq_condVar {m₀ G H : MeasurableSpace Ω} (hGH : G ≤ H)
    (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {A : Fin 2 → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ j, A j) = Set.univ) : let X : Fin 2 → Ω → ℝ := fun k ↦ P[indR(A k) | H]
    (fun ω ↦ P[(A 0).indicator (X 0) | G] ω * P[(A 1).indicator (X 1) | G] ω -
        P[(A 1).indicator (X 0) | G] ω * P[(A 0).indicator (X 1) | G] ω) =ᵐ[P] Var[X 0; P | G] ∧
      (∀ᵐ ω ∂P, 0 ≤ Var[X 0; P | G] ω ∧ Var[X 0; P | G] ω ≤ P[indR(A 0) | G] ω *
        P[indR(A 1) | G] ω) := by
  intro X; have hG : G ≤ m₀ := hGH.trans hH; let pG : Fin 2 → Ω → ℝ := fun k ↦ P[indR(A k) | G]
  have hX0_L2 : MemLp (X 0) 2 P := memLp_condExp_indicator hH P (hAm 0) 2
  have hX0_int : Integrable (X 0) P := integrable_condExp
  have hX0_sq_int : Integrable ((X 0) ^ 2) P := hX0_L2.integrable_sq
  have h_ind_sum : indR(A 0) + indR(A 1) = fun _ ↦ (1 : ℝ) :=
    funext (binary_indicator_add_eq_one hdisj huniv)
  have hX_sum : X 0 + X 1 =ᵐ[P] (fun _ ↦ (1 : ℝ)) :=
    (condExp_add ((integrable_const (1 : ℝ)).indicator (hAm 0))
      ((integrable_const (1 : ℝ)).indicator (hAm 1)) H (μ := P)).symm.trans
      (by rw [h_ind_sum, condExp_const (μ := P) hH (1 : ℝ)])
  have hp_sum : pG 0 + pG 1 =ᵐ[P] (fun _ ↦ (1 : ℝ)) :=
    (condExp_add ((integrable_const (1 : ℝ)).indicator (hAm 0))
      ((integrable_const (1 : ℝ)).indicator (hAm 1)) G (μ := P)).symm.trans
      (by rw [h_ind_sum, condExp_const (μ := P) hG (1 : ℝ)])
  have hp0_eq : P[X 0 | G] =ᵐ[P] pG 0 := condExp_condExp_of_le hGH hH
  have hN00 : P[(A 0).indicator (X 0) | G] =ᵐ[P] P[(X 0) ^ 2 | G] :=
    (binary_condExp_indicator_mul_posterior hGH hH P hAm 0 0).trans
      (condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ (sq (X 0 ω)).symm))
  have hN01 : P[(A 1).indicator (X 0) | G] =ᵐ[P] pG 0 - P[(X 0) ^ 2 | G] := by
    have hmul : (fun ω ↦ X 0 ω * X 1 ω) =ᵐ[P] X 0 - (X 0) ^ 2 := hX_sum.mono fun ω hω ↦ by
      dsimp only [Pi.sub_apply, Pi.pow_apply]
      have hX1 : X 1 ω = 1 - X 0 ω := by linarith [Pi.add_apply (X 0) (X 1) ω, hω]
      rw [hX1]; ring
    exact (binary_condExp_indicator_mul_posterior hGH hH P hAm 0 1).trans ((condExp_congr_ae
      hmul).trans ((condExp_sub hX0_int hX0_sq_int G).trans (hp0_eq.sub Filter.EventuallyEq.rfl)))
  have hN10 : P[(A 0).indicator (X 1) | G] =ᵐ[P] pG 0 - P[(X 0) ^ 2 | G] :=
    (binary_condExp_indicator_mul_posterior hGH hH P hAm 1 0).trans
      ((condExp_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).trans
        ((binary_condExp_indicator_mul_posterior hGH hH P hAm 0 1).symm.trans hN01))
  have hN11 : P[(A 1).indicator (X 1) | G] =ᵐ[P] fun ω ↦ 1 - 2 * pG 0 ω + P[(X 0) ^ 2 | G] ω := by
    have hsq : (fun ω ↦ X 1 ω * X 1 ω) =ᵐ[P] ((fun _ ↦ (1 : ℝ)) - (2 : ℝ) • X 0) + (X 0) ^ 2 :=
      hX_sum.mono fun ω hω ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
        have hX1 : X 1 ω = 1 - X 0 ω := by linarith [Pi.add_apply (X 0) (X 1) ω, hω]
        rw [hX1]; ring
    have h2X_int : Integrable ((2 : ℝ) • X 0) P := hX0_int.smul 2
    refine (binary_condExp_indicator_mul_posterior hGH hH P hAm 1 1).trans
      ((condExp_congr_ae hsq).trans ?_)
    filter_upwards [condExp_add ((integrable_const (1 : ℝ)).sub h2X_int) hX0_sq_int G,
      condExp_sub (integrable_const (1 : ℝ)) h2X_int G, condExp_smul (2 : ℝ) (X 0) G, hp0_eq] with
      _ ha hs hm hp0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      condExp_const (μ := P) hG (1 : ℝ)] at ha hs hm; rw [ha, hs, hm, hp0]
  have hvar := condVar_ae_eq_condExp_sq_sub_sq_condExp hG hX0_L2
  have hvar_nn : 0 ≤ᵐ[P] Var[X 0; P | G] :=
    condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  obtain ⟨hX0_nn, hX0_le1⟩ := condExp_indicator_bounds hH P (hAm 0)
  have hsq_le : P[(X 0) ^ 2 | G] ≤ᵐ[P] P[X 0 | G] :=
    condExp_mono hX0_sq_int hX0_int ((hX0_nn.and hX0_le1).mono fun ω ⟨h0, h1⟩ ↦ by
      have h0' : 0 ≤ X 0 ω := h0; have h1' : X 0 ω ≤ 1 := h1; change (X 0 ω) ^ 2 ≤ X 0 ω; nlinarith)
  refine ⟨?_, ?_⟩
  · filter_upwards [hN00, hN01, hN10, hN11, hvar, hp0_eq] with _ h00 h01 h10 h11 hv hp0
    simp only [Pi.sub_apply, Pi.pow_apply] at h01 h10 hv; rw [h00, h01, h10, h11, hv, hp0]; ring
  · filter_upwards [hvar_nn, hvar, hsq_le, hp0_eq, hp_sum] with ω hvnn hv hsq hp0 hpsum
    refine ⟨hvnn, ?_⟩; simp only [Pi.sub_apply, Pi.pow_apply, Pi.add_apply] at hv hpsum
    have hp1 : pG 1 ω = 1 - pG 0 ω := by linarith
    change Var[X 0; P | G] ω ≤ pG 0 ω * pG 1 ω; rw [hv, hp0, hp1]; rw [hp0] at hsq; nlinarith

/-- Determinant formula in the binary posterior case. -/
theorem det_condExpBayesMatrix_two_eq_condVar_div {m₀ G H : MeasurableSpace Ω} (hGH : G ≤ H)
    (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {A : Fin 2 → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ j, A j) = Set.univ) :
    let X : Fin 2 → Ω → ℝ := fun i ↦ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H]
    (fun ω ↦ (condExpBayesMatrix P G A X ω).det) =ᵐ[P] fun ω ↦ Var[X 0; P | G] ω /
      (P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | G] ω *
        P[(A 1).indicator (fun _ ↦ (1 : ℝ)) | G] ω) := by
  intro X
  filter_upwards [(binary_bayes_numerator_det_ae_eq_condVar hGH hH P hAm hdisj huniv).1] with ω hω
  rw [Matrix.det_fin_two]; simp only [condExpBayesMatrix_apply]
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (P[indR(A 1) | G] ω) (P[indR(A 0) | G] ω),
    ← sub_div]; exact congrArg (· / _) hω
/-- Pointwise a.e. binary rank characterization: `rank R = 2` iff `0 < Var[P[A₀ | H]; P | G]`. -/
theorem condExpBayesMatrix_rank_eq_two_ae_iff_condVar_pos {m₀ G H : MeasurableSpace Ω}
    (hGH : G ≤ H) (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {A : Fin 2 → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ j, A j) = Set.univ) :
    let X : Fin 2 → Ω → ℝ := fun i ↦ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H]
    ∀ᵐ ω ∂P, (condExpBayesMatrix P G A X ω).rank = 2 ↔ 0 < Var[X 0; P | G] ω := by
  intro X; filter_upwards [det_condExpBayesMatrix_two_eq_condVar_div hGH hH P hAm hdisj huniv,
    (binary_bayes_numerator_det_ae_eq_condVar hGH hH P hAm hdisj huniv).2] with ω hdetω ⟨hvnn, hvle⟩
  have hdetω' : (condExpBayesMatrix P G A X ω).det =
      Var[X 0; P | G] ω / (P[indR(A 0) | G] ω * P[indR(A 1) | G] ω) := hdetω
  rw [rank_eq_iff_det_ne_zero, hdetω']
  exact ⟨fun hne ↦ lt_of_le_of_ne hvnn fun h0 ↦ hne (by rw [← h0, zero_div]),
    fun hvpos ↦ div_ne_zero hvpos.ne' (hvpos.trans_le hvle).ne'⟩
/-- `condExpMatrix` counterpart of `condExpBayesMatrix_rank_eq_two_ae_iff_condVar_pos`. -/
theorem condExpMatrix_rank_eq_two_ae_iff_condVar_pos {m₀ G H : MeasurableSpace Ω}
    (hGH : G ≤ H) (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {A : Fin 2 → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ j, A j) = Set.univ)
    (hpos : ∀ j, ∀ᵐ ω ∂P, 0 < P[(A j).indicator (fun _ ↦ (1 : ℝ)) | G] ω) :
    let X : Fin 2 → Ω → ℝ := fun i ↦ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H]
    ∀ᵐ ω ∂P, (condExpMatrix P G A X ω).rank = 2 ↔ 0 < Var[X 0; P | G] ω := by
  intro X; filter_upwards [condExpBayesMatrix_ae_eq_condExpMatrix (X := X) (hGH.trans hH) P hAm
      (fun _ ↦ integrable_condExp) hpos,
    condExpBayesMatrix_rank_eq_two_ae_iff_condVar_pos hGH hH P hAm hdisj huniv] with _ hm hrk
  rwa [← hm]
/-- Sharp general-`G` probability characterization:
`0 < P[rank R = 2]` iff `P[P[A_1 | H] = P[A_1 | G]] < 1`. -/
theorem prob_condExpBayesMatrix_rank_eq_two_pos_iff {m₀ G H : MeasurableSpace Ω}
    (hGH : G ≤ H) (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {A : Fin 2 → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ j, A j) = Set.univ) :
    let X : Fin 2 → Ω → ℝ := fun i ↦ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H]
    0 < P {ω | (condExpBayesMatrix P G A X ω).rank = 2} ↔
      P {ω | X 0 ω = P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | G] ω} < 1 := by
  intro X; have hG : G ≤ m₀ := hGH.trans hH; have := sigmaFinite_trim hG P
  have hX0_L2 : MemLp (X 0) 2 P := memLp_condExp_indicator hH P (hAm 0) 2
  have hsq_int : Integrable (fun ω ↦ (X 0 ω - P[X 0 | G] ω) ^ 2) P :=
    (hX0_L2.sub (hX0_L2.condExp (m := G) one_le_two)).integrable_sq
  have hp0_eq : P[X 0 | G] =ᵐ[P] P[indR(A 0) | G] := condExp_condExp_of_le hGH hH
  have hmeas_eq : MeasurableSet[m₀] {ω | X 0 ω = P[indR(A 0) | G] ω} :=
    hH _ (stronglyMeasurable_condExp.measurableSet_eq_fun (stronglyMeasurable_condExp.mono hGH))
  have hvar_nn : 0 ≤ᵐ[P] Var[X 0; P | G] :=
    condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hmeas_var : P {ω | (condExpBayesMatrix P G A X ω).rank = 2} =
      P {ω | 0 < Var[X 0; P | G] ω} :=
    measure_congr (condExpBayesMatrix_rank_eq_two_ae_iff_condVar_pos hGH hH P hAm hdisj huniv)
  rw [hmeas_var, pos_iff_ne_zero, ne_eq]
  have h_var0_iff : P {ω | 0 < Var[X 0; P | G] ω} = 0 ↔ ∀ᵐ ω ∂P, X 0 ω = P[indR(A 0) | G] ω := by
    have h1 : P {ω | 0 < Var[X 0; P | G] ω} = 0 ↔ Var[X 0; P | G] =ᵐ[P] 0 :=
      ⟨fun h0 ↦ (hvar_nn.and (ae_iff.2 (by simpa using h0))).mono fun _ ⟨hnn, hnp⟩ ↦
          le_antisymm (not_lt.1 hnp) hnn,
        fun hae0 ↦ measure_mono_null (fun _ hlt ↦ hlt.ne') hae0⟩
    have h_int_eq : ∫ ω, Var[X 0; P | G] ω ∂P = ∫ ω, (X 0 ω - P[X 0 | G] ω) ^ 2 ∂P := by
      simpa using setIntegral_condVar (hm := hG) hsq_int (@MeasurableSet.univ Ω G)
    rw [h1, (integral_eq_zero_iff_of_nonneg_ae hvar_nn integrable_condVar).symm, h_int_eq,
      integral_eq_zero_iff_of_nonneg_ae (f := fun ω ↦ (X 0 ω - P[X 0 | G] ω) ^ 2)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int]
    exact ⟨fun hsq0 ↦ (hsq0.and hp0_eq).mono fun _ ⟨hs, hp0⟩ ↦
        (sub_eq_zero.1 (sq_eq_zero_iff.1 hs)).trans hp0,
      fun heq ↦ (heq.and hp0_eq).mono fun ω ⟨hx, hp0⟩ ↦ by
        change (X 0 ω - P[X 0 | G] ω) ^ 2 = (0 : Ω → ℝ) ω
        rw [Pi.zero_apply, sub_eq_zero.2 (hx.trans hp0.symm), zero_pow two_ne_zero]⟩
  rw [h_var0_iff]; exact ⟨fun hnot ↦ lt_of_le_of_ne prob_le_one fun h1 ↦
      hnot (ae_iff.2 ((prob_compl_eq_zero_iff hmeas_eq).2 h1)),
    fun hlt1 hae ↦ hlt1.ne ((prob_compl_eq_zero_iff hmeas_eq).1 (ae_iff.1 hae))⟩
/-- `condExpMatrix` version of `prob_condExpBayesMatrix_rank_eq_two_pos_iff`. -/
theorem prob_condExpMatrix_rank_eq_two_pos_iff {m₀ G H : MeasurableSpace Ω}
    (hGH : G ≤ H) (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {A : Fin 2 → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ j, A j) = Set.univ)
    (hpos : ∀ j, ∀ᵐ ω ∂P, 0 < P[(A j).indicator (fun _ ↦ (1 : ℝ)) | G] ω) :
    let X : Fin 2 → Ω → ℝ := fun i ↦ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H]
    0 < P {ω | (condExpMatrix P G A X ω).rank = 2} ↔
      P {ω | X 0 ω = P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | G] ω} < 1 := by
  intro X; have hmat := condExpBayesMatrix_ae_eq_condExpMatrix (X := X) (hGH.trans hH) P hAm
    (fun _ ↦ integrable_condExp) hpos
  have hmeas_mat : P {ω | (condExpMatrix P G A X ω).rank = 2} =
      P {ω | (condExpBayesMatrix P G A X ω).rank = 2} :=
    measure_congr (hmat.symm.mono fun x hω ↦
      show ((condExpMatrix P G A X x).rank = 2) ↔ ((condExpBayesMatrix P G A X x).rank = 2) from
        by rw [hω])
  rw [hmeas_mat]; exact prob_condExpBayesMatrix_rank_eq_two_pos_iff hGH hH P hAm hdisj huniv
/-- Exact `P[rank R = 2] = 1` equivalence for `\label{le:binary}` when `G = ⊥`. -/
theorem prob_condExpMatrix_rank_eq_two_eq_one_iff_of_bot {m₀ H : MeasurableSpace Ω}
    (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {A : Fin 2 → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ j, A j) = Set.univ) (hA_pos : ∀ j, 0 < P (A j)) :
    let X : Fin 2 → Ω → ℝ := fun i ↦ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H]
    P {ω | (condExpMatrix P ⊥ A X ω).rank = 2} = 1 ↔
      P {ω | X 0 ω = P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | ⊥] ω} < 1 := by
  intro X; have hpos_bot : ∀ j : Fin 2, ∀ᵐ ω ∂P, 0 < P[indR(A j) | ⊥] ω := fun j ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rw [condExp_bot (μ := P) indR(A j)]; dsimp only
      rw [integral_indicator (hAm j), setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      exact ENNReal.toReal_pos (hA_pos j).ne' (measure_ne_top P (A j))
  have hS_bot : MeasurableSet[⊥] {ω | (condExpMatrix P ⊥ A X ω).rank = 2} :=
    (measurable_matrix_rank.comp (measurable_condExpMatrix P ⊥ A X)) (measurableSet_singleton 2)
  have h01 : P {ω | (condExpMatrix P ⊥ A X ω).rank = 2} = 1 ↔
      0 < P {ω | (condExpMatrix P ⊥ A X ω).rank = 2} := by
    rcases MeasurableSpace.measurableSet_bot_iff.1 hS_bot with h_emp | h_univ <;> simp [*]
  rw [h01]; exact prob_condExpMatrix_rank_eq_two_pos_iff bot_le hH P hAm hdisj huniv hpos_bot
/-- Forward implication of `\label{le:binary}` using `condExpBayesMatrix`. -/
theorem prob_condExpBayesMatrix_rank_eq_two_eq_one_imp {m₀ G H : MeasurableSpace Ω}
    (hGH : G ≤ H) (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {A : Fin 2 → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ j, A j) = Set.univ) :
    let X : Fin 2 → Ω → ℝ := fun i ↦ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H]
    P {ω | (condExpBayesMatrix P G A X ω).rank = 2} = 1 →
      P {ω | X 0 ω = P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | G] ω} < 1 :=
  fun hrk1 ↦ (prob_condExpBayesMatrix_rank_eq_two_pos_iff hGH hH P hAm hdisj huniv).1
    (hrk1 ▸ zero_lt_one)
/-- Forward implication of `\label{le:binary}` using `condExpMatrix`. -/
theorem prob_condExpMatrix_rank_eq_two_eq_one_imp {m₀ G H : MeasurableSpace Ω}
    (hGH : G ≤ H) (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {A : Fin 2 → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ j, A j) = Set.univ)
    (hpos : ∀ j, ∀ᵐ ω ∂P, 0 < P[(A j).indicator (fun _ ↦ (1 : ℝ)) | G] ω) :
    let X : Fin 2 → Ω → ℝ := fun i ↦ P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H]
    P {ω | (condExpMatrix P G A X ω).rank = 2} = 1 →
      P {ω | X 0 ω = P[(A 0).indicator (fun _ ↦ (1 : ℝ)) | G] ω} < 1 :=
  fun hrk1 ↦ (prob_condExpMatrix_rank_eq_two_pos_iff hGH hH P hAm hdisj huniv hpos).1
    (hrk1 ▸ zero_lt_one)

/-- Statistical sufficiency wrt `labelSigma A` iff class-wise posterior invariance
(`\label{pr:sufficiency}` (i)). -/
theorem isStatSufficient_labelSigma_iff {m₀ F H : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    [IsFiniteMeasure P] {ℓ : ℕ} {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i))
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ i, A i) = Set.univ) :
    IsStatSufficient P F H (labelSigma A) ↔ F ≤ H ∧ ∀ i : Fin ℓ,
      P[(A i).indicator (fun _ ↦ (1 : ℝ)) | H] =ᵐ[P] P[(A i).indicator (fun _ ↦ (1 : ℝ)) | F] := by
  classical
  rw [isStatSufficient_def]; refine and_congr_right fun _ ↦
    ⟨fun h i ↦ h (A i) (measurableSet_labelSigma_of_mem i), fun hi s hs ↦ ?_⟩
  obtain ⟨I, rfl⟩ := (labelSigma_measurableSet_iff_exists_subset hdisj huniv s).1 hs
  let J : Finset (Fin ℓ) := Finset.univ.filter (· ∈ I)
  have hind_eq : indR(⋃ i ∈ I, A i) = ∑ i ∈ J, indR(A i) := by
    ext ω; simp only [Finset.sum_apply]; by_cases hω : ω ∈ ⋃ i ∈ I, A i
    · obtain ⟨i, hiI, hωAi⟩ := mem_iUnion₂.1 hω; rw [Set.indicator_of_mem hω, Finset.sum_eq_single i
        (fun k _ hki ↦ Set.indicator_of_notMem (fun hωAk ↦ (hdisj hki).le_bot ⟨hωAk, hωAi⟩) _)
        (fun h ↦ absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hiI⟩) h),
        Set.indicator_of_mem hωAi]
    · rw [Set.indicator_of_notMem hω]; refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
      exact Set.indicator_of_notMem
        (fun hωAk ↦ hω (mem_iUnion₂.2 ⟨k, (Finset.mem_filter.1 hk).2, hωAk⟩)) _
  rw [hind_eq]; filter_upwards [condExp_finsetSum (μ := P) (s := J)
      (fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hAm i)) H,
    condExp_finsetSum (μ := P) (s := J) (fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hAm i)) F,
    ae_all_iff.2 hi] with _ hH hF hce
  rw [hH, hF]; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ hce i
private lemma condExp_indicator_eq_mul_of_isStatSufficient {m₀ F H : MeasurableSpace Ω}
    (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsFiniteMeasure P] {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hSuff : IsStatSufficient P F H (labelSigma A))
    {X : Ω → ℝ} (hXm : Measurable[H] X) (hXint : Integrable X P) (j : Fin ℓ) :
    P[(A j).indicator X | F] =ᵐ[P] fun ω ↦ P[X | F] ω * P[indR(A j) | F] ω := by
  obtain ⟨hFH, hSuff_ce⟩ := (isStatSufficient_def P F H (labelSigma A)).1 hSuff
  have hind_eq : (A j).indicator X = X * indR(A j) := (mul_indR (A j) X).symm
  obtain ⟨hp_nn, hp_le1⟩ := condExp_indicator_bounds (hFH.trans hH) P (hAm j)
  have hprodF_int : Integrable (fun ω ↦ X ω * P[indR(A j) | F] ω) P := by
    refine hXint.mono ((hXm.mono hH le_rfl).stronglyMeasurable.mul
      (stronglyMeasurable_condExp.mono (hFH.trans hH))).aestronglyMeasurable ?_
    filter_upwards [hp_nn, hp_le1] with _ h0 h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have h_stepH : P[(A j).indicator X | H] =ᵐ[P] fun ω ↦ X ω * P[indR(A j) | F] ω := by
    rw [hind_eq]; refine (condExp_mul_of_stronglyMeasurable_left hXm.stronglyMeasurable
      (hind_eq ▸ hXint.indicator (hAm j)) ((integrable_const (1 : ℝ)).indicator (hAm j))).trans ?_
    filter_upwards [hSuff_ce (A j) (measurableSet_labelSigma_of_mem j)] with _ hω
    simp [Pi.mul_apply, hω]
  exact (condExp_condExp_of_le (μ := P) (f := (A j).indicator X) hFH hH).symm.trans
    ((condExp_congr_ae h_stepH).trans
      (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hprodF_int hXint))
private lemma condExp_cond_eq_of_isStatSufficient {m₀ F H : MeasurableSpace Ω} (hH : H ≤ m₀)
    (P : Measure[m₀] Ω) [IsFiniteMeasure P] {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hSuff : IsStatSufficient P F H (labelSigma A))
    {X : Ω → ℝ} (hXm : Measurable[H] X) (hXint : Integrable X P) {i : Fin ℓ}
    (hAi0 : P (A i) ≠ 0) : (P[|A i])[X | F] =ᵐ[P[|A i]] P[X | F] := by
  have hFm₀ : F ≤ m₀ := (((isStatSufficient_def P F H (labelSigma A)).1 hSuff).1).trans hH
  have h_div := cond_condExp_ae_eq_div hFm₀ P (hAm i) hAi0 hXint
  have h_num := cond_absolutelyContinuous (s := A i)
    (condExp_indicator_eq_mul_of_isStatSufficient hH P hAm hSuff hXm hXint i)
  have hP_E0 : P (A i ∩ {ω | P[indR(A i) | F] ω = 0}) = 0 :=
    measure_mono_null (Set.inter_subset_inter_right _ fun _ h0 ↦ le_of_eq h0)
      (measure_inter_condExp_le_zero_eq_zero hFm₀ P (hAm i))
  have hden_ne0 : ∀ᵐ ω ∂P[|A i], P[indR(A i) | F] ω ≠ 0 := by
    have hset : {ω | ¬P[indR(A i) | F] ω ≠ 0} = {ω | P[indR(A i) | F] ω = 0} := by ext ω; simp
    rw [ae_iff]; change P[|A i] {ω | ¬P[indR(A i) | F] ω ≠ 0} = 0
    rw [hset, cond_apply (hAm i), hP_E0, mul_zero]
  filter_upwards [h_div, h_num, hden_ne0] with _ hdiv hnum hne
  rw [hdiv, hnum, mul_div_cancel_right₀ _ hne]
private lemma condExp_sup_labelSigma_eq_of_cond_ae_eq {m₀ F : MeasurableSpace Ω} (hFm₀ : F ≤ m₀)
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hAm : ∀ i, MeasurableSet[m₀] (A i)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ i, A i) = Set.univ) {s : Set Ω} (hs₀ : MeasurableSet[m₀] s) {g : Ω → ℝ}
    (hcond : ∀ i : Fin ℓ, μ (A i) ≠ 0 → (μ[|A i])[indR(s) | F] =ᵐ[μ[|A i]] g) :
    μ[indR(s) | F ⊔ labelSigma A] =ᵐ[μ] g := by
  have h_each : ∀ i : Fin ℓ, (A i).indicator (fun ω' ↦ (μ[|A i])[indR(s) | F] ω') =ᵐ[μ]
      (A i).indicator g := fun i ↦ by
    by_cases hAi0 : μ (A i) = 0
    · exact (indicator_ae_eq_zero.2 (measure_mono_null Set.inter_subset_left hAi0)).trans
        (indicator_ae_eq_zero.2 (measure_mono_null Set.inter_subset_left hAi0)).symm
    · have h_null : μ (A i ∩ {ω | (μ[|A i])[indR(s) | F] ω ≠ g ω}) = 0 := by
        rw [← cond_mul_eq_inter (hAm i), ae_iff.1 (hcond i hAi0), zero_mul]
      refine ae_iff.2 (measure_mono_null (fun ω hne ↦ ?_) h_null); by_cases hω : ω ∈ A i
      · exact ⟨hω, fun heq ↦ hne (by simp [hω, heq])⟩
      · exact absurd (by simp [hω]) hne
  filter_upwards [generalized_bayes_condExp_indicator μ F hFm₀ hAm hdisj huniv hs₀,
    ae_all_iff.2 h_each] with ω hb he
  rw [hb, Finset.sum_congr rfl fun i _ ↦ he i]; obtain ⟨i, hi⟩ := mem_iUnion.1 (huniv ▸ mem_univ ω)
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ i) h)).trans (Set.indicator_of_mem hi _)
  exact Set.indicator_of_notMem (fun hj ↦ (hdisj hji).le_bot ⟨hj, hi⟩) _
/-- Equivalence of `F`-sufficiency wrt `labelSigma A` with `P[s | F ⊔ A] =ᵐ[P] P[s | F]`
for all `s ∈ H`. -/
theorem isStatSufficient_iff_condExp_sup_labelSigma {m₀ F H : MeasurableSpace Ω}
    (hFH : F ≤ H) (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {ℓ : ℕ}
    {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ i, A i) = Set.univ) : IsStatSufficient P F H (labelSigma A) ↔
      ∀ s : Set Ω, MeasurableSet[H] s → P[s.indicator (fun _ ↦ (1 : ℝ)) | F ⊔ labelSigma A] =ᵐ[P]
        P[s.indicator (fun _ ↦ (1 : ℝ)) | F] := by
  have hFm₀ : F ≤ m₀ := hFH.trans hH; have hFA_le := sup_le hFm₀ (labelSigma_le hAm); constructor
  · exact fun hSuff s hs ↦ condExp_sup_labelSigma_eq_of_cond_ae_eq hFm₀ P hAm hdisj huniv
      (hH s hs) fun i hAi0 ↦ condExp_cond_eq_of_isStatSufficient hH P hAm hSuff
        (measurable_const.indicator hs) ((integrable_const (1 : ℝ)).indicator (hH s hs)) hAi0
  · intro h_sup; rw [isStatSufficient_def]; refine ⟨hFH, fun a ha ↦ ?_⟩
    have ha₀ : MeasurableSet[m₀] a := (labelSigma_le hAm) a ha
    have ha_FA : MeasurableSet[F ⊔ labelSigma A] a :=
      (le_sup_right : labelSigma A ≤ F ⊔ labelSigma A) a ha
    refine (ae_eq_condExp_of_forall_setIntegral_eq hH ((integrable_const (1 : ℝ)).indicator ha₀)
      (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
      ((stronglyMeasurable_condExp (m := F) (μ := P)
        (f := indR(a))).mono hFH).aestronglyMeasurable).symm
    intro s hs _; have hs₀ : MeasurableSet[m₀] s := hH s hs
    have h_ind_s : ∀ f : Ω → ℝ, ∫ ω in s, f ω ∂P = ∫ ω, indR(s) ω * f ω ∂P := fun f ↦ by
      rw [← integral_indicator hs₀]; exact integral_congr_ae
        (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω])
    have hind_r : ∀ (t : Set Ω), MeasurableSet[m₀] t → ∀ (f : Ω → ℝ), Integrable f P →
        Integrable (f * indR(t)) P := fun t ht f hf ↦ (hf.indicator ht).congr
      (Filter.Eventually.of_forall fun ω ↦ congr_fun (mul_indR t f).symm ω)
    have hind_l : ∀ (t : Set Ω), MeasurableSet[m₀] t → ∀ (f : Ω → ℝ), Integrable f P →
        Integrable (indR(t) * f) P := fun t ht f hf ↦ (hind_r t ht f hf).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    let fS := P[indR(s) | F]; let fS_FA := P[indR(s) | F ⊔ labelSigma A]; let fA := P[indR(a) | F]
    rw [h_ind_s, h_ind_s]
    calc ∫ ω, indR(s) ω * fA ω ∂P
      _ = ∫ ω, fS ω * fA ω ∂P := by
          rw [← integral_condExp (m := F) (μ := P) hFm₀]
          exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
            stronglyMeasurable_condExp (hind_l s hs₀ fA integrable_condExp)
            ((integrable_const (1 : ℝ)).indicator hs₀))
      _ = ∫ ω, fS ω * indR(a) ω ∂P := by
          rw [← integral_condExp (m := F) (μ := P) hFm₀ (f := fun ω ↦ fS ω * indR(a) ω)]
          exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
            stronglyMeasurable_condExp (hind_r a ha₀ fS integrable_condExp)
            ((integrable_const (1 : ℝ)).indicator ha₀)).symm
      _ = ∫ ω, fS_FA ω * indR(a) ω ∂P :=
          integral_congr_ae ((h_sup s hs).symm.mono fun _ hω ↦ by dsimp only [fS, fS_FA]; rw [hω])
      _ = ∫ ω, indR(s) ω * indR(a) ω ∂P := by
          rw [← integral_condExp (m := F ⊔ labelSigma A) (μ := P) hFA_le
            (f := fun ω ↦ indR(s) ω * indR(a) ω)]
          exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
            (stronglyMeasurable_const.indicator ha_FA)
            (hind_r a ha₀ _ ((integrable_const (1 : ℝ)).indicator hs₀))
            ((integrable_const (1 : ℝ)).indicator hs₀)).symm
/-- Equivalence of `F`-sufficiency wrt `labelSigma A` with class-conditional invariance
`P_i⁻[X | F] =ᵐ[P_i] P⁻[X | F]` for `X : Ω → ℝ≥0∞`. -/
theorem isStatSufficient_iff_condLExp_cond_eq {m₀ F H : MeasurableSpace Ω}
    (hFH : F ≤ H) (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {ℓ : ℕ}
    {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ i, A i) = Set.univ) (hA_pos : ∀ i, 0 < P (A i)) :
    IsStatSufficient P F H (labelSigma A) ↔ ∀ (i : Fin ℓ) (X : Ω → ℝ≥0∞), Measurable[H] X →
      (P[|A i])⁻[X | F] =ᵐ[P[|A i]] P⁻[X | F] := by
  have hFm₀ : F ≤ m₀ := hFH.trans hH; have := sigmaFinite_trim hFm₀ P; have := sigmaFinite_trim hH P
  have hnn : ∀ (t : Set Ω) (ω : Ω), 0 ≤ indR(t) ω :=
    fun t ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  constructor
  · intro hSuff i X hXm; obtain ⟨_, hSuff_ce⟩ := (isStatSufficient_def P F H (labelSigma A)).1 hSuff
    let indA : Ω → ℝ≥0∞ := indE(A i)
    have hAi_enn : P⁻[indA | H] =ᵐ[P] P⁻[indA | F] := by
      dsimp only [indA]; rw [indE_eq_ofReal]; filter_upwards [condLExp_ofReal (μ := P) H
          ((integrable_const (1 : ℝ)).indicator (hAm i)) (Filter.Eventually.of_forall (hnn (A i))),
        condLExp_ofReal (μ := P) F ((integrable_const (1 : ℝ)).indicator (hAm i))
          (Filter.Eventually.of_forall (hnn (A i))),
        hSuff_ce (A i) (measurableSet_labelSigma_of_mem i)] with _ e1 e2 hce using by
          simp [e1, e2, hce]
    have h_num_eq : P⁻[(A i).indicator X | F] =ᵐ[P] fun ω ↦ P⁻[X | F] ω * P⁻[indA | F] ω := by
      have hind_mul : (A i).indicator X = X * indA := by
        ext ω; by_cases hω : ω ∈ A i <;> simp [indA, hω]
      rw [hind_mul]; have h_sub : P⁻[X * indA | H] =ᵐ[P] P⁻[indA | F] * X := by
        filter_upwards [TauCeti.MeasureTheory.condLExp_mul_of_measurable_left (P := P)
          hH hXm (measurable_const.indicator (hAm i)).aemeasurable, hAi_enn] with ω hp he
        change P⁻[X * indA | H] ω = P⁻[indA | F] ω * X ω
        rw [hp]; dsimp only [Pi.mul_apply]; rw [he, mul_comm]
      filter_upwards [(TauCeti.MeasureTheory.condLExp_condLExp_of_le (P := P)
          (X := X * indA) hFH hH).symm, condLExp_congr_ae (mΩ := F) h_sub,
        TauCeti.MeasureTheory.condLExp_mul_of_measurable_left (P := P) hFm₀
          (measurable_condLExp F P indA) (hXm.mono hH le_rfl).aemeasurable] with _ ht hs hf
      rw [ht, hs]; simpa [Pi.mul_apply, mul_comm] using hf
    let w : Ω → ℝ≥0∞ := (A i).indicator (fun _ ↦ (P (A i))⁻¹)
    have hw_eq : w = (fun _ ↦ (P (A i))⁻¹) * indA := by
      ext ω; by_cases hω : ω ∈ A i <;> simp [w, indA, hω]
    have hw_ce : P⁻[w | F] =ᵐ[P[|A i]] fun ω ↦ (P (A i))⁻¹ * P⁻[indA | F] ω :=
      cond_absolutelyContinuous (s := A i) (hw_eq ▸
        TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hFm₀ measurable_const
          (measurable_const.indicator (hAm i)).aemeasurable)
    have hw_ne0 : ∀ᵐ ω ∂P[|A i], P⁻[w | F] ω ≠ 0 := by
      rw [cond_eq_withDensity_inv P (hAm i)]
      exact TauCeti.MeasureTheory.condLExp_ne_zero_withDensity hFm₀
    have hden_ne_top : ∀ᵐ ω ∂P[|A i], P⁻[indA | F] ω ≠ ∞ := cond_absolutelyContinuous (s := A i)
      (condLExp_ne_top (by
        rw [lintegral_indicator (hAm i), setLIntegral_const, one_mul]
        exact measure_ne_top P (A i)))
    filter_upwards [cond_condLExp_ae_eq_div hFm₀ P (hAm i) (hA_pos i).ne' (hXm.mono hH le_rfl),
      cond_absolutelyContinuous (s := A i) h_num_eq, hw_ce, hw_ne0, hden_ne_top] with
        ω hdiv hnum hwce hw0 hdtop
    have hd0 : P⁻[indA | F] ω ≠ 0 := fun h0 ↦ hw0 (by simp [hwce, h0])
    rw [hdiv, hnum, ENNReal.mul_div_cancel_right hd0 hdtop]
  · intro h_cond; rw [isStatSufficient_iff_condExp_sup_labelSigma hFH hH P hAm hdisj huniv]
    intro s hs; have hs₀ : MeasurableSet[m₀] s := hH s hs
    refine condExp_sup_labelSigma_eq_of_cond_ae_eq hFm₀ P hAm hdisj huniv hs₀ fun i hAi0 ↦ ?_
    have : @IsProbabilityMeasure Ω m₀ P[|A i] := cond_isProbabilityMeasure hAi0
    have h_enn := h_cond i indE(s) (measurable_const.indicator hs); rw [indE_eq_ofReal] at h_enn
    filter_upwards [h_enn, condLExp_ofReal (μ := P[|A i]) F
        ((integrable_const (1 : ℝ)).indicator hs₀) (Filter.Eventually.of_forall (hnn s)),
      cond_absolutelyContinuous (s := A i) (condLExp_ofReal (μ := P) F
        ((integrable_const (1 : ℝ)).indicator hs₀) (Filter.Eventually.of_forall (hnn s))),
      (condExp_indicator_bounds hFm₀ P[|A i] hs₀).1,
      cond_absolutelyContinuous (s := A i) (condExp_indicator_bounds hFm₀ P hs₀).1] with
        _ he e1 e2 n1 n2
    exact (ENNReal.ofReal_eq_ofReal_iff n1 n2).1 (e1.symm.trans (he.trans e2))
/-- Integrable real-valued characterization of `F`-sufficiency wrt `labelSigma A` via
class-conditional expectations `(P[|A i])[X | F] =ᵐ[P[|A i]] P[X | F]`.
-/
theorem isStatSufficient_iff_condExp_cond_eq {m₀ F H : MeasurableSpace Ω}
    (hFH : F ≤ H) (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {ℓ : ℕ}
    {A : Fin ℓ → Set Ω} (hAm : ∀ i, MeasurableSet[m₀] (A i)) (hdisj : Pairwise (Disjoint on A))
    (huniv : (⋃ i, A i) = Set.univ) (hA_pos : ∀ i, 0 < P (A i)) :
    IsStatSufficient P F H (labelSigma A) ↔
      ∀ (i : Fin ℓ) (X : Ω → ℝ), Measurable[H] X → Integrable X P →
        (P[|A i])[X | F] =ᵐ[P[|A i]] P[X | F] :=
  ⟨fun hSuff i _ hXm hXint ↦ condExp_cond_eq_of_isStatSufficient hH P hAm hSuff hXm hXint
      (hA_pos i).ne',
    fun h_real ↦ (isStatSufficient_iff_condExp_sup_labelSigma hFH hH P hAm hdisj huniv).2
      fun s hs ↦ condExp_sup_labelSigma_eq_of_cond_ae_eq (hFH.trans hH) P hAm hdisj huniv (hH s hs)
        fun i _ ↦ h_real i indR(s) (measurable_const.indicator hs)
          ((integrable_const (1 : ℝ)).indicator (hH s hs))⟩
/-- Under sufficiency of `G` for `H` wrt `labelSigma A`, `condExpBayesMatrix` has rank `≤ 1` a.s. -/
theorem condExpBayesMatrix_rank_le_one_of_isStatSufficient {m₀ G H : MeasurableSpace Ω}
    (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {n ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hSuff : IsStatSufficient P G H (labelSigma A))
    {X : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable[H] (X i)) (hXint : ∀ i, Integrable (X i) P) :
    ∀ᵐ ω ∂P, (condExpBayesMatrix P G A X ω).rank ≤ 1 := by
  classical
  have hnum := fun (i : Fin n) (j : Fin ℓ) ↦
    condExp_indicator_eq_mul_of_isStatSufficient hH P hAm hSuff (hXm i) (hXint i) j
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hnum i j] with ω hω
  let w : Fin n → ℝ := fun i ↦ P[X i | G] ω
  let v : Fin ℓ → ℝ := fun j ↦ if P[indR(A j) | G] ω = 0 then 0 else 1
  have hmat : condExpBayesMatrix P G A X ω = Matrix.vecMulVec w v := by
    ext i j; simp only [condExpBayesMatrix_apply, Matrix.vecMulVec_apply, hω i j, w, v]
    by_cases h0 : P[indR(A j) | G] ω = 0
    · simp [h0]
    · simp [h0, mul_div_cancel_right₀ _ h0]
  rw [hmat]; exact Matrix.rank_vecMulVec_le w v
/-- `condExpMatrix` counterpart of `condExpBayesMatrix_rank_le_one_of_isStatSufficient`. -/
theorem condExpMatrix_rank_le_one_of_isStatSufficient {m₀ G H : MeasurableSpace Ω}
    (hH : H ≤ m₀) (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {n ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hAm : ∀ j, MeasurableSet[m₀] (A j)) (hSuff : IsStatSufficient P G H (labelSigma A))
    {X : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable[H] (X i)) (hXint : ∀ i, Integrable (X i) P)
    (hpos : ∀ j, ∀ᵐ ω ∂P, 0 < P[(A j).indicator (fun _ ↦ (1 : ℝ)) | G] ω) :
    ∀ᵐ ω ∂P, (condExpMatrix P G A X ω).rank ≤ 1 := by
  have hGH : G ≤ H := ((isStatSufficient_def P G H (labelSigma A)).1 hSuff).1
  filter_upwards [condExpBayesMatrix_ae_eq_condExpMatrix (hGH.trans hH) P hAm hXint hpos,
    condExpBayesMatrix_rank_le_one_of_isStatSufficient hH P hAm hSuff hXm hXint] with _ hm hrk
  rwa [← hm]
/-- Source sufficiency plus `(F, H)`-sparse joint shift implies `F`-conditional distribution
invariance and target sufficiency. -/
theorem IsStatSufficient.condDistInvariant_and_target_sufficient {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F H : MeasurableSpace Ω} {ℓ : ℕ} {A : Fin ℓ → Set Ω}
    (hSuff : IsStatSufficient P F H (labelSigma A)) (h : IsAbsContSetting m₀ P Q H A)
    (hSJS : IsSparseJointShift P Q F H A) :
    IsCondDistInvariant P Q F H ∧ IsStatSufficient Q F H (labelSigma A) := by
  have hFH : F ≤ H := ((isStatSufficient_def P F H (labelSigma A)).1 hSuff).1
  have hFm₀ : F ≤ m₀ := hFH.trans h.sub_sigma
  have hFA_le : F ⊔ labelSigma A ≤ m₀ := sup_le hFm₀ (labelSigma_le h.measurable_class)
  have hac_F : Q.trim hFm₀ ≪ P.trim hFm₀ := ac_trim_of_le hFH h.sub_sigma h.ac_H
  have hSuff_cond := (isStatSufficient_iff_condExp_cond_eq hFH h.sub_sigma P h.measurable_class
    h.pairwise_disjoint h.iUnion_eq_univ h.pos_source).1 hSuff
  have hSJS_cond := (isSparseJointShift_iff_cond_condExp_eq hFH h).1 hSJS
  have hQ_sup_eq_P : ∀ s : Set Ω, MeasurableSet[H] s →
      Q[indR(s) | F ⊔ labelSigma A] =ᵐ[Q] P[indR(s) | F] := fun s hs ↦ by
    have hs₀ : MeasurableSet[m₀] s := h.sub_sigma s hs
    refine condExp_sup_labelSigma_eq_of_cond_ae_eq hFm₀ Q h.measurable_class h.pairwise_disjoint
      h.iUnion_eq_univ hs₀ fun i _ ↦ (hSJS_cond i s hs).trans ?_
    exact ae_ac_transfer_of_measurable hFm₀
      (ac_trim_of_le hFH h.sub_sigma (cond_trim_ac_of_sup_ac h i))
      stronglyMeasurable_condExp.measurable stronglyMeasurable_condExp.measurable
      (hSuff_cond i indR(s) (measurable_const.indicator hs)
        ((integrable_const (1 : ℝ)).indicator hs₀))
  have hQ_F_eq_P : ∀ s : Set Ω, MeasurableSet[H] s → Q[indR(s) | F] =ᵐ[Q] P[indR(s) | F] :=
    fun s hs ↦ by
      obtain ⟨hnn_P, hle1_P⟩ := condExp_indicator_bounds hFm₀ P (h.sub_sigma s hs)
      have hPF_int_Q : Integrable (P[indR(s) | F]) Q :=
        (MemLp.of_bound (p := 1) (stronglyMeasurable_condExp.mono hFm₀).aestronglyMeasurable 1
          (ae_prop_ac_transfer hFm₀ hac_F (stronglyMeasurable_condExp.norm.measurableSet_le
            (@stronglyMeasurable_const Ω ℝ F _ 1)) ((hnn_P.and hle1_P).mono fun _ ⟨h0, h1⟩ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1))).integrable le_rfl
      exact (condExp_condExp_of_le (μ := Q) (f := indR(s))
        (le_sup_left : F ≤ F ⊔ labelSigma A) hFA_le).symm.trans ((condExp_congr_ae
        (hQ_sup_eq_P s hs)).trans (Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable hFm₀ stronglyMeasurable_condExp hPF_int_Q)))
  exact ⟨(isCondDistInvariant_def P Q F H).2 ⟨hFH, fun s hs ↦
      (ae_eq_condExp_indicator_iff_common_version hFm₀ hac_F (h.sub_sigma s hs)).1
        (hQ_F_eq_P s hs)⟩,
    (isStatSufficient_iff_condExp_sup_labelSigma hFH h.sub_sigma Q h.measurable_class
      h.pairwise_disjoint h.iUnion_eq_univ).2 fun s hs ↦
      (hQ_sup_eq_P s hs).trans (hQ_F_eq_P s hs).symm⟩

end Papers.arxiv_2303_16971
