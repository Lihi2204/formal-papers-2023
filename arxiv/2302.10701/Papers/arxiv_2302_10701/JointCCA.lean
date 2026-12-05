module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanzhi Chen, Weihao Sun, Yingzhen Li,
   Adrian Weller, "Scalable Infomin Learning", arXiv:2302.10701 (v1),
   https://arxiv.org/abs/2302.10701v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2302_10701.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Joint CCA Upper Bound and Polynomial Slice Approximation

Formalization of Theorem 2, bounded activation moment guarantees, canonical correlation
bilinear forms, and discrete-time trajectory invariants from Yanzhi Chen, Weihao Sun, Yingzhen Li,
and Adrian Weller, *"Scalable Infomin Learning"* (`arXiv:2302.10701v1`, `sections/methodology.tex`,
Eqs. (4)–(7), Theorem 2, and Algorithms 1–2):

1. **Bounded Activation Moment Guarantees (`abs_tanh_le_one`, `memLp_jointPolyFeature_tanh`)**:
   Because `Real.tanh` maps `ℝ` into `[-1, 1]`, all `K`-order polynomial slice features
   `σ(inner ℝ (Θ i) (Z ω))^k` and their linear combinations belong to `L²(μ)` under any finite
   measure `μ` without moment assumptions on `Z` or `T`.
2. **Joint CCA Upper Bound (`theorem_two_joint_cca_upper_bound`)**:
   Every individual slice pair `(i, j)` and `K`-order polynomial pair `(h_i, g_j)` embeds into
   the concatenated feature space `Fin S × Fin (K + 1) → ℝ` via block-sparse weight injection
   (`blockEmbedWeights`), yielding
   `empiricalPolySlicedRenyiCorr σ K Θ Φ Z T μ ≤ jointSlicedRenyiCorr σ K Θ Φ Z T μ`
   and therefore
   `jointSlicedRenyiCorr σ K Θ Φ Z T μ ≤ ε → empiricalPolySlicedRenyiCorr σ K Θ Φ Z T μ ≤ ε`.
3. **Cross-Covariance Matrix Bilinear Form (`covariance_jointPolyFeature_eq_dotProduct`)**:
   Expresses the covariance and variance of concatenated polynomial slice features via
   `ProbabilityTheory.crossCovMatrix`, formalizing the analytic CCA eigendecomposition objective.
4. **Iterative Learning Trajectory Laws (`advInfominRun_succ`, `sliceInfominRun_succ`)**:
   Exact step recurrences for Algorithm 1 (Adversarial Infomin Learning) and Algorithm 2
   (Slice Infomin Learning).

## Main declarations

* `Papers.arxiv_2302_10701.abs_tanh_le_one`: uniform bound `|Real.tanh x| ≤ 1`.
* `Papers.arxiv_2302_10701.memLp_jointPolyFeature`,
  `Papers.arxiv_2302_10701.memLp_jointPolyFeature_tanh`: `L²(μ)` integrability of concatenated
  polynomial slice features.
* `Papers.arxiv_2302_10701.blockEmbedWeights`,
  `Papers.arxiv_2302_10701.jointPolyFeature_blockEmbedWeights`: block injection of single-slice
  polynomial weights into joint CCA weights.
* `Papers.arxiv_2302_10701.empiricalPolySlicedRenyiCorr_le_jointSlicedRenyiCorr`,
  `Papers.arxiv_2302_10701.theorem_two_joint_cca_upper_bound`: Theorem 2 upper-bound domination.
* `Papers.arxiv_2302_10701.jointFeatureVec`,
  `Papers.arxiv_2302_10701.covariance_jointPolyFeature_eq_dotProduct`: matrix cross-covariance
  representation of the joint CCA correlation numerator and denominator.

## Source correspondence

* `sections/methodology.tex` (Eqs. (4)–(7), Theorem 2, Algorithms 1–2):
  `abs_tanh_le_one`, `memLp_jointPolyFeature_tanh`, `blockEmbedWeights`,
  `empiricalPolySlicedRenyiCorr_le_jointSlicedRenyiCorr`, `theorem_two_joint_cca_upper_bound`,
  `covariance_jointPolyFeature_eq_dotProduct`, `advInfominRun_succ`, `sliceInfominRun_succ`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped MeasureTheory ProbabilityTheory Matrix

namespace Papers.arxiv_2302_10701

section Helpers

private lemma memLp_finset_sum_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (f := f a) (g := fun ω ↦ ∑ i ∈ s, f i ω)
      (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end Helpers

/-! ### 1. Bounded Activation and Polynomial Feature `L²` Guarantees -/

section BoundedActivation

/-- `Real.tanh` is uniformly bounded in `[-1, 1]`, i.e., `|Real.tanh x| ≤ 1` for all `x : ℝ`. -/
theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, (Real.tanh_lt_one x).le⟩
  have hneg := Real.tanh_lt_one (-x)
  rw [Real.tanh_neg] at hneg
  linarith

/-- Any monomial feature `σ(inner ℝ θ z)^k` of a `[-1, 1]`-bounded function `σ` satisfies
`|slicePolyFeature σ θ z k| ≤ 1`. -/
theorem abs_slicePolyFeature_le_one {D : ℕ} {σ : ℝ → ℝ} (hσ : ∀ a : ℝ, |σ a| ≤ 1)
    (θ z : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    |slicePolyFeature σ θ z k| ≤ 1 := by
  rw [slicePolyFeature_def, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hσ _)

/-- Every monomial slice feature `ω ↦ slicePolyFeature σ θ (Z ω) k` belongs to `L²(μ)` under any
finite measure `μ` when `σ` is measurable and bounded by `1`. -/
theorem memLp_slicePolyFeature {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {D : ℕ} {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ a : ℝ, |σ a| ≤ 1) {Z : Ω → EuclideanSpace ℝ (Fin D)} (hZ : AEMeasurable Z μ)
    (θ : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    MemLp (fun ω ↦ slicePolyFeature σ θ (Z ω) k) 2 μ := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin D) ↦ slicePolyFeature σ θ x k) :=
    (hσ_meas.comp (Continuous.measurable (continuous_const.inner continuous_id))).pow_const k
  refine MemLp.of_bound (hmeas.comp_aemeasurable hZ).aestronglyMeasurable 1
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_slicePolyFeature_le_one hσ_bdd θ (Z ω) k

/-- Every `K`-order polynomial slice evaluation `ω ↦ evalSlicePoly σ K w (inner ℝ θ (Z ω))`
belongs to `L²(μ)` under any finite measure `μ` when `σ` is measurable and bounded by `1`. -/
theorem memLp_evalSlicePoly {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {D : ℕ} {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ a : ℝ, |σ a| ≤ 1) {Z : Ω → EuclideanSpace ℝ (Fin D)} (hZ : AEMeasurable Z μ)
    (K : ℕ) (θ : EuclideanSpace ℝ (Fin D)) (w : Fin (K + 1) → ℝ) :
    MemLp (fun ω ↦ evalSlicePoly σ K w (inner ℝ θ (Z ω))) 2 μ := by
  refine memLp_finset_sum_aux Finset.univ
    (fun k ω ↦ w k * slicePolyFeature σ θ (Z ω) k) fun k _ ↦ ?_
  exact (memLp_slicePolyFeature hσ_meas hσ_bdd hZ θ k).const_mul (w k)

/-- Every concatenated joint polynomial feature `ω ↦ jointPolyFeature σ K Θ w (Z ω)` belongs to
`L²(μ)` under any finite measure `μ` when `σ` is measurable and bounded by `1`. -/
theorem memLp_jointPolyFeature {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {D S : ℕ} {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ a : ℝ, |σ a| ≤ 1) {Z : Ω → EuclideanSpace ℝ (Fin D)} (hZ : AEMeasurable Z μ)
    (K : ℕ) (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (w : Fin S × Fin (K + 1) → ℝ) :
    MemLp (fun ω ↦ jointPolyFeature σ K Θ w (Z ω)) 2 μ := by
  refine memLp_finset_sum_aux Finset.univ
    (fun i ω ↦ ∑ k : Fin (K + 1), w (i, k) * slicePolyFeature σ (Θ i) (Z ω) k) fun i _ ↦ ?_
  refine memLp_finset_sum_aux Finset.univ
    (fun k ω ↦ w (i, k) * slicePolyFeature σ (Θ i) (Z ω) k) fun k _ ↦ ?_
  exact (memLp_slicePolyFeature hσ_meas hσ_bdd hZ (Θ i) k).const_mul (w (i, k))

private lemma continuous_tanh_aux : Continuous Real.tanh := by
  have heq : Real.tanh = fun x : ℝ ↦
      (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
    funext Real.tanh_eq
  rw [heq]
  exact (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div
    (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg))
    fun x ↦ (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne'

/-- Specialization of `memLp_jointPolyFeature` to the hyperbolic tangent activation `Real.tanh`. -/
theorem memLp_jointPolyFeature_tanh {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {D S : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin D)} (hZ : AEMeasurable Z μ)
    (K : ℕ) (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (w : Fin S × Fin (K + 1) → ℝ) :
    MemLp (fun ω ↦ jointPolyFeature Real.tanh K Θ w (Z ω)) 2 μ :=
  memLp_jointPolyFeature continuous_tanh_aux.measurable abs_tanh_le_one hZ K Θ w

end BoundedActivation

/-! ### 2. Block Weight Embedding and Theorem 2 (Joint CCA Upper Bound) -/

section TheoremTwo

/-- Embeds a single-slice polynomial weight vector `w : Fin (K + 1) → ℝ` into the `i`-th block
of the concatenated weight space `Fin S × Fin (K + 1) → ℝ`, setting all other blocks to `0`. -/
@[expose] def blockEmbedWeights (S K : ℕ) (i : Fin S) (w : Fin (K + 1) → ℝ) :
    Fin S × Fin (K + 1) → ℝ :=
  fun p ↦ if p.1 = i then w p.2 else 0

/-- Evaluating `jointPolyFeature` on `blockEmbedWeights S K i w` reproduces the single-slice
polynomial `evalSlicePoly σ K w (inner ℝ (Θ i) z)`. -/
theorem jointPolyFeature_blockEmbedWeights {D S : ℕ} (σ : ℝ → ℝ) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (i : Fin S) (w : Fin (K + 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    jointPolyFeature σ K Θ (blockEmbedWeights S K i w) z =
      evalSlicePoly σ K w (inner ℝ (Θ i) z) := by
  rw [jointPolyFeature_def, evalSlicePoly_def]
  rw [Finset.sum_eq_single i]
  · simp [blockEmbedWeights, slicePolyFeature_def]
  · intro i' _ hi'
    simp [blockEmbedWeights, hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every correlation in the joint CCA objective set is bounded above by `1`. -/
theorem bddAbove_jointSlicedRenyiCorrSet {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {D d S : ℕ} {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ a : ℝ, |σ a| ≤ 1) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (Φ : Fin S → EuclideanSpace ℝ (Fin d))
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ) :
    BddAbove { r : ℝ | ∃ (w v : Fin S × Fin (K + 1) → ℝ),
      r = pearsonCorr
        (fun ω ↦ jointPolyFeature σ K Θ w (Z ω))
        (fun ω ↦ jointPolyFeature σ K Φ v (T ω)) μ } := by
  refine ⟨1, ?_⟩
  rintro r ⟨w, v, rfl⟩
  have hwZ := memLp_jointPolyFeature hσ_meas hσ_bdd hZ K Θ w
  have hvT := memLp_jointPolyFeature hσ_meas hσ_bdd hT K Φ v
  exact (abs_le.mp (abs_pearsonCorr_le_one hwZ hvT)).2

/-- **Domination of Pairwise Polynomial Sliced Correlation by Joint CCA Correlation**:
For any `K`-order polynomial approximation with bounded measurable activation `σ`, the supremum
over individual slice pairs `(i, j)` and single-slice polynomials is at most the joint CCA
objective `jointSlicedRenyiCorr σ K Θ Φ Z T μ`. -/
theorem empiricalPolySlicedRenyiCorr_le_jointSlicedRenyiCorr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {D d S : ℕ} {σ : ℝ → ℝ}
    (hσ_meas : Measurable σ) (hσ_bdd : ∀ a : ℝ, |σ a| ≤ 1) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (Φ : Fin S → EuclideanSpace ℝ (Fin d))
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ) :
    empiricalPolySlicedRenyiCorr σ K Θ Φ Z T μ ≤ jointSlicedRenyiCorr σ K Θ Φ Z T μ := by
  by_cases hS : Nonempty (Fin S)
  · obtain ⟨i₀⟩ := hS
    have hne : { r : ℝ | ∃ (i j : Fin S) (w v : Fin (K + 1) → ℝ),
        r = pearsonCorr
          (fun ω ↦ evalSlicePoly σ K w (inner ℝ (Θ i) (Z ω)))
          (fun ω ↦ evalSlicePoly σ K v (inner ℝ (Φ j) (T ω))) μ }.Nonempty :=
      ⟨_, i₀, i₀, 0, 0, rfl⟩
    refine csSup_le hne ?_
    rintro r ⟨i, j, w, v, rfl⟩
    refine le_csSup (bddAbove_jointSlicedRenyiCorrSet hσ_meas hσ_bdd K Θ Φ hZ hT) ?_
    refine ⟨blockEmbedWeights S K i w, blockEmbedWeights S K j v, ?_⟩
    have heqZ : (fun ω ↦ jointPolyFeature σ K Θ (blockEmbedWeights S K i w) (Z ω)) =
        fun ω ↦ evalSlicePoly σ K w (inner ℝ (Θ i) (Z ω)) := by
      ext ω
      exact jointPolyFeature_blockEmbedWeights σ K Θ i w (Z ω)
    have heqT : (fun ω ↦ jointPolyFeature σ K Φ (blockEmbedWeights S K j v) (T ω)) =
        fun ω ↦ evalSlicePoly σ K v (inner ℝ (Φ j) (T ω)) := by
      ext ω
      exact jointPolyFeature_blockEmbedWeights σ K Φ j v (T ω)
    rw [heqZ, heqT]
  · have hemp : { r : ℝ | ∃ (i j : Fin S) (w v : Fin (K + 1) → ℝ),
        r = pearsonCorr
          (fun ω ↦ evalSlicePoly σ K w (inner ℝ (Θ i) (Z ω)))
          (fun ω ↦ evalSlicePoly σ K v (inner ℝ (Φ j) (T ω))) μ } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i
      exact False.elim (hS ⟨i⟩)
    rw [empiricalPolySlicedRenyiCorr_def, hemp, Real.sSup_empty]
    have h0_mem : (0 : ℝ) ∈ { r : ℝ | ∃ (w v : Fin S × Fin (K + 1) → ℝ),
        r = pearsonCorr
          (fun ω ↦ jointPolyFeature σ K Θ w (Z ω))
          (fun ω ↦ jointPolyFeature σ K Φ v (T ω)) μ } := by
      refine ⟨0, 0, ?_⟩
      have h0Z : (fun ω ↦ jointPolyFeature σ K Θ 0 (Z ω)) = 0 := by
        ext ω
        simp [jointPolyFeature_def]
      rw [h0Z, pearsonCorr_zero_left]
    exact le_csSup (bddAbove_jointSlicedRenyiCorrSet hσ_meas hσ_bdd K Θ Φ hZ hT) h0_mem

/-- **Joint CCA Upper Bound on Pairwise Polynomial Sliced Correlation**:
Given sampled slice families `Θ = {θ_i}_{i=1}^S` and `Φ = {φ_j}_{j=1}^S` and `K`-order
polynomials in `σ`, if the joint CCA objective satisfies `jointSlicedRenyiCorr σ K Θ Φ Z T μ ≤ ε`,
then every individual slice pair `(i, j)` and `K`-order polynomial pair `(h_i, g_j)` satisfies
`empiricalPolySlicedRenyiCorr σ K Θ Φ Z T μ ≤ ε`. -/
theorem theorem_two_joint_cca_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {D d S : ℕ} {σ : ℝ → ℝ}
    (hσ_meas : Measurable σ) (hσ_bdd : ∀ a : ℝ, |σ a| ≤ 1) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (Φ : Fin S → EuclideanSpace ℝ (Fin d))
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ) {ε : ℝ}
    (hjoint : jointSlicedRenyiCorr σ K Θ Φ Z T μ ≤ ε) :
    empiricalPolySlicedRenyiCorr σ K Θ Φ Z T μ ≤ ε :=
  (empiricalPolySlicedRenyiCorr_le_jointSlicedRenyiCorr hσ_meas hσ_bdd K Θ Φ hZ hT).trans hjoint

end TheoremTwo

/-! ### 3. Cross-Covariance Bilinear Form for Analytic CCA -/

section BilinearCCA

/-- Concatenated feature vector `Z' ∈ EuclideanSpace ℝ (Fin S × Fin (K + 1))` stacking
`[1, σ(θ_iᵀ z), …, σ(θ_iᵀ z)^K]` across all `i : Fin S`. -/
@[expose] def jointFeatureVec {D S : ℕ} (σ : ℝ → ℝ) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (z : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin S × Fin (K + 1)) :=
  WithLp.toLp 2 (fun p : Fin S × Fin (K + 1) ↦ slicePolyFeature σ (Θ p.1) z p.2)

/-- `jointPolyFeature σ K Θ w z` equals the dot product `w ⬝ᵥ (jointFeatureVec σ K Θ z).ofLp`. -/
theorem jointPolyFeature_eq_dotProduct {D S : ℕ} (σ : ℝ → ℝ) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (w : Fin S × Fin (K + 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    jointPolyFeature σ K Θ w z = w ⬝ᵥ (jointFeatureVec σ K Θ z).ofLp := by
  rw [jointPolyFeature_def, dotProduct, Fintype.sum_prod_type]
  rfl

/-- Bilinear expansion of covariance between two linear combinations of concatenated polynomial
slice features in terms of `ProbabilityTheory.crossCovMatrix`. -/
theorem covariance_jointPolyFeature_eq_dotProduct {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D d S : ℕ} {σ : ℝ → ℝ}
    (hσ_meas : Measurable σ) (hσ_bdd : ∀ a : ℝ, |σ a| ≤ 1) (K : ℕ)
    (Θ : Fin S → EuclideanSpace ℝ (Fin D)) (Φ : Fin S → EuclideanSpace ℝ (Fin d))
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ)
    (w v : Fin S × Fin (K + 1) → ℝ) :
    cov[fun ω ↦ jointPolyFeature σ K Θ w (Z ω),
        fun ω ↦ jointPolyFeature σ K Φ v (T ω); μ] =
      w ⬝ᵥ (crossCovMatrix μ (fun ω ↦ jointFeatureVec σ K Θ (Z ω))
        (fun ω ↦ jointFeatureVec σ K Φ (T ω)) *ᵥ v) := by
  have hint_prod : ∀ (p : Fin S × Fin (K + 1)) (q : Fin S × Fin (K + 1)),
      Integrable (fun ω ↦
        ((jointFeatureVec σ K Θ (Z ω)).ofLp p - μ[fun ω' ↦ (jointFeatureVec σ K Θ (Z ω')).ofLp p]) *
        ((jointFeatureVec σ K Φ (T ω)).ofLp q - μ[fun ω' ↦ (jointFeatureVec σ K Φ (T ω')).ofLp q]))
        μ := by
    intro p q
    have hp : MemLp (fun ω ↦ (jointFeatureVec σ K Θ (Z ω)).ofLp p) 2 μ :=
      memLp_slicePolyFeature hσ_meas hσ_bdd hZ (Θ p.1) p.2
    have hq : MemLp (fun ω ↦ (jointFeatureVec σ K Φ (T ω)).ofLp q) 2 μ :=
      memLp_slicePolyFeature hσ_meas hσ_bdd hT (Φ q.1) q.2
    exact (hp.sub (memLp_const _)).integrable_mul (hq.sub (memLp_const _))
  have hmeanZ : μ[fun ω ↦ jointPolyFeature σ K Θ w (Z ω)] =
      ∑ p : Fin S × Fin (K + 1), w p * μ[fun ω ↦ (jointFeatureVec σ K Θ (Z ω)).ofLp p] := by
    have heq : (fun ω ↦ jointPolyFeature σ K Θ w (Z ω)) =
        fun ω ↦ ∑ p : Fin S × Fin (K + 1), w p * (jointFeatureVec σ K Θ (Z ω)).ofLp p := by
      ext ω
      simp [jointPolyFeature_eq_dotProduct, dotProduct]
    rw [heq, integral_finset_sum_aux]
    · refine Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _
    · intro p _
      exact ((memLp_slicePolyFeature hσ_meas hσ_bdd hZ (Θ p.1) p.2).integrable
        one_le_two).const_mul (w p)
  have hmeanT : μ[fun ω ↦ jointPolyFeature σ K Φ v (T ω)] =
      ∑ q : Fin S × Fin (K + 1), v q * μ[fun ω ↦ (jointFeatureVec σ K Φ (T ω)).ofLp q] := by
    have heq : (fun ω ↦ jointPolyFeature σ K Φ v (T ω)) =
        fun ω ↦ ∑ q : Fin S × Fin (K + 1), v q * (jointFeatureVec σ K Φ (T ω)).ofLp q := by
      ext ω
      simp [jointPolyFeature_eq_dotProduct, dotProduct]
    rw [heq, integral_finset_sum_aux]
    · refine Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
    · intro q _
      exact ((memLp_slicePolyFeature hσ_meas hσ_bdd hT (Φ q.1) q.2).integrable
        one_le_two).const_mul (v q)
  rw [covariance, hmeanZ, hmeanT]
  have hpoint : ∀ ω,
      (jointPolyFeature σ K Θ w (Z ω) -
          ∑ p, w p * μ[fun ω' ↦ (jointFeatureVec σ K Θ (Z ω')).ofLp p]) *
        (jointPolyFeature σ K Φ v (T ω) -
          ∑ q, v q * μ[fun ω' ↦ (jointFeatureVec σ K Φ (T ω')).ofLp q]) =
      ∑ p : Fin S × Fin (K + 1), ∑ q : Fin S × Fin (K + 1),
        (w p * v q) *
          (((jointFeatureVec σ K Θ (Z ω)).ofLp p -
              μ[fun ω' ↦ (jointFeatureVec σ K Θ (Z ω')).ofLp p]) *
            ((jointFeatureVec σ K Φ (T ω)).ofLp q -
              μ[fun ω' ↦ (jointFeatureVec σ K Φ (T ω')).ofLp q])) := by
    intro ω
    simp only [jointPolyFeature_eq_dotProduct, dotProduct, ← Finset.sum_sub_distrib,
      ← mul_sub, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  simp_rw [hpoint]
  rw [integral_finset_sum_aux]
  · simp only [dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finset_sum_aux]
    · simp only [Matrix.mulVec, dotProduct, crossCovMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_const_mul, covariance]
      ring
    · intro q _
      exact (hint_prod p q).const_mul (w p * v q)
  · intro p _
    refine integrable_finset_sum_aux Finset.univ
      (fun q ω ↦ (w p * v q) *
        (((jointFeatureVec σ K Θ (Z ω)).ofLp p -
            μ[fun ω' ↦ (jointFeatureVec σ K Θ (Z ω')).ofLp p]) *
          ((jointFeatureVec σ K Φ (T ω)).ofLp q -
            μ[fun ω' ↦ (jointFeatureVec σ K Φ (T ω')).ofLp q])))
      fun q _ ↦ (hint_prod p q).const_mul (w p * v q)

end BilinearCCA

/-! ### 4. Algorithm 1 and Algorithm 2 Trajectory Identities -/

section Algorithms

/-- Zero-iteration base case for `advInfominRun`. -/
@[simp]
theorem advInfominRun_zero {Enc Adv : Type*}
    (advStep : Enc → Adv → Adv) (encStep : Adv → Enc → Enc)
    (L₂ : ℕ) (enc₀ : Enc) (adv₀ : Adv) :
    advInfominRun advStep encStep 0 L₂ enc₀ adv₀ = (enc₀, adv₀) :=
  rfl

/-- One-step recurrence for `advInfominRun`. -/
theorem advInfominRun_succ {Enc Adv : Type*}
    (advStep : Enc → Adv → Adv) (encStep : Adv → Enc → Enc)
    (L₁ L₂ : ℕ) (enc₀ : Enc) (adv₀ : Adv) :
    advInfominRun advStep encStep (L₁ + 1) L₂ enc₀ adv₀ =
      let st := advInfominRun advStep encStep L₁ L₂ enc₀ adv₀
      let adv' := Nat.iterate (advStep st.1) L₂ st.2
      (encStep adv' st.1, adv') :=
  Function.iterate_succ_apply' _ L₁ (enc₀, adv₀)

/-- Zero-iteration base case for `sliceInfominRun`. -/
@[simp]
theorem sliceInfominRun_zero {Enc Weights : Type*}
    (ccaSolve : ℕ → Enc → Weights) (encStep : ℕ → Weights → Enc → Enc)
    (enc₀ : Enc) :
    sliceInfominRun ccaSolve encStep 0 enc₀ = enc₀ :=
  rfl

/-- One-step recurrence for `sliceInfominRun`. -/
theorem sliceInfominRun_succ {Enc Weights : Type*}
    (ccaSolve : ℕ → Enc → Weights) (encStep : ℕ → Weights → Enc → Enc)
    (L : ℕ) (enc₀ : Enc) :
    sliceInfominRun ccaSolve encStep (L + 1) enc₀ =
      let enc := sliceInfominRun ccaSolve encStep L enc₀
      encStep L (ccaSolve L enc) enc := by
  simp [sliceInfominRun_def, List.range_succ]

end Algorithms

end Papers.arxiv_2302_10701
