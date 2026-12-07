module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.DirichletProcess
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_10083.AbsolutelyContinuous
public import Papers.arxiv_2305_10083.GeneralRepresentation

import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.DeFinetti.Theorem
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Exchangeability.ConditionallyIID.Map
import TauCeti.Probability.Exchangeability.Map

/-!
# Directing Cluster Mixtures, Dirichlet Marginal Laws, and DP Mixture Representation

This module formalizes the directing-measure limit theory and hierarchical Dirichlet process
mixture representation in Sariev and Savov (`arXiv:2305.10083v4`) for exchangeable measure-valued
Pólya urn sequences (MVPS) under $\nu$-almost-everywhere absolute continuity of the replacement
kernel:
1. Almost-sure cluster-mixture representation $\tilde{P} = \sum_{k=0}^\infty \tilde{P}(D_k)\,
   \nu(\cdot \mid D_k)$ when `normalizeKernel R` agrees $\nu$-a.e. with `partitionCondMeasure ν D`.
2. Dirichlet-process law $\tilde{P}^* \sim \mathrm{DP}(\frac{\theta}{m}, \nu^*)$ and
   finite-dimensional Dirichlet marginals under balanced mass $R_x(\mathbb{X}) = m > 0$
   ($\nu$-a.e.), both for strictly positive cell parameters via
   `TauCeti.Probability.dirichletMeasure` and unconditionally for arbitrary distinct cell indices
   via `degenerateDirichletMeasure` (and positive-mass-cell `dirichletMeasure` restriction plus
   almost-sure vanishing on null cells).
3. Hierarchical Dirichlet process cluster-label mixture model for $(X_n, \xi_n, \tilde{P}^*)$
   and diffuse continuous-space non-vacuity witness on $(\mathbb{R}, \mathcal{N}(0, 1))$.

## Main declarations

- `Papers.arxiv_2305_10083.IsMVPS.ae_directing_eq_sum_cond_of_partition`:
  almost-sure cluster-mixture decomposition $\tilde{P} = \sum_{k=0}^\infty \tilde{P}(D_k)\,
  \nu(\cdot \mid D_k)$.
- `Papers.arxiv_2305_10083.directingLabelMeasure`,
  `Papers.arxiv_2305_10083.degenerateDirichletMeasure`,
  `Papers.arxiv_2305_10083.IsMVPS.isDirichletProcess_map_partitionLabel_directing`,
  `Papers.arxiv_2305_10083.IsMVPS.hasLaw_directing_partition_fin_snoc_pos_dirichletMeasure`,
  `Papers.arxiv_2305_10083.IsMVPS.hasLaw_directing_partition_fin_snoc_degenerateDirichletMeasure`,
  `Papers.arxiv_2305_10083.IsMVPS.hasLaw_directing_partition_fin_snoc_dirichletMeasure`,
  `Papers.arxiv_2305_10083.IsMVPS.hasLaw_directing_partition_fin_dirichletMeasure_of_compl_null`:
  cluster-label Dirichlet process and finite-dimensional Dirichlet marginals.
- `IsMVPS.exists_partition_directing_eq_and_tv_and_dirichlet_of_ae_absolutelyContinuous`,
  `IsMVPS.exists_partition_directing_and_degenerateDirichlet_of_ae_ac`,
  `Papers.arxiv_2305_10083.IsMVPS.exists_dirichletProcessMixture_of_ae_absolutelyContinuous`,
  `Papers.arxiv_2305_10083.exists_gaussian_twoCluster_mvps_dirichletProcessMixture`:
  combined partition limit theorem, three-level hierarchical Dirichlet process mixture
  representation, and diffuse Gaussian non-vacuity witness.

## Source correspondence

- Equation (3.4), Theorem 3.13, and lines 329–357 in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`).

## Formalization Notes

- Distinctness of the chosen cell indices $k : \mathrm{Fin}\,j \to \mathbb{N}$
  (`Function.Injective k`) is explicit so that the cells $(D_{k_1}, \dots, D_{k_j},
  \bigcap_{i=1}^j D_{k_i}^c)$ form a disjoint partition of $\mathbb{X}$.
- `TauCeti.Probability.dirichletMeasure` is totalized to `0` when any concentration parameter is
  nonpositive; `degenerateDirichletMeasure` extends it to nonnegative parameter vectors with at
  least one positive entry by concentrating zero-parameter coordinates at `0`, yielding an unsplit
  Theorem 3.13 marginal law without positivity restrictions on cell masses.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_10083

open TauCeti.Probability

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

/-! ### 1. Almost-Sure Cluster-Mixture Representation of $\tilde{P}$ -/

private lemma cond_apply_partition_cell (ν : Measure 𝕏) [IsFiniteMeasure ν] {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) {j : ℕ} (hj : 0 < ν (D j)) (k : ℕ) :
    ProbabilityTheory.cond ν (D j) (D k) = if k = j then 1 else 0 := by
  rw [ProbabilityTheory.cond_apply (hD.measurableSet j)]
  by_cases hkj : k = j
  · subst hkj; rw [Set.inter_self, ENNReal.inv_mul_cancel hj.ne' (measure_ne_top ν (D k)),
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · rw [Set.disjoint_iff_inter_eq_empty.mp (hD.pairwise_disjoint (Ne.symm hkj)),
      measure_empty, mul_zero, ite_eq_right_iff.mpr fun h ↦ (hkj h).elim]

private lemma summable_and_tsum_abs_measureReal_sub_le_two_mul_tvSupDist
    (μ₁ μ₂ : Measure 𝕏) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {D : ℕ → Set 𝕏}
    (hDm : ∀ k, MeasurableSet (D k)) (hdisj : Pairwise (Disjoint on D)) :
    Summable (fun k ↦ |μ₁.real (D k) - μ₂.real (D k)|) ∧
      (∑' k, |μ₁.real (D k) - μ₂.real (D k)|) ≤ 2 * tvSupDist μ₁ μ₂ := by
  classical
  have hpart (t : Finset ℕ) (η₁ η₂ : Measure 𝕏) [IsFiniteMeasure η₁] [IsFiniteMeasure η₂] :
      ∑ k ∈ t, (η₁.real (D k) - η₂.real (D k)) ≤ tvSupDist η₁ η₂ := by
    rw [Finset.sum_sub_distrib,
      ← measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun k _ ↦ hDm k),
      ← measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun k _ ↦ hDm k)]
    exact (le_abs_self _).trans
      (abs_measureReal_sub_le_tvSupDist (t.measurableSet_biUnion fun k _ ↦ hDm k))
  have hfin (s : Finset ℕ) :
      ∑ k ∈ s, |μ₁.real (D k) - μ₂.real (D k)| ≤ 2 * tvSupDist μ₁ μ₂ := by
    let p : ℕ → Prop := fun k ↦ μ₂.real (D k) ≤ μ₁.real (D k)
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    have h₁ : ∑ k ∈ s.filter p, |μ₁.real (D k) - μ₂.real (D k)| ≤ tvSupDist μ₁ μ₂ := by
      rw [Finset.sum_congr rfl fun k hk ↦
        abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hk).2)]
      exact hpart _ μ₁ μ₂
    have h₂ : ∑ k ∈ s.filter (fun k ↦ ¬ p k),
        |μ₁.real (D k) - μ₂.real (D k)| ≤ tvSupDist μ₁ μ₂ := by
      rw [Finset.sum_congr rfl fun k hk ↦ by
          rw [abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hk).2)), neg_sub],
        tvSupDist_comm μ₁ μ₂]
      exact hpart _ μ₂ μ₁
    linarith
  have hsum := summable_of_sum_le (fun _ ↦ abs_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private lemma cond_real_mem_Icc_and_ofReal (ν : Measure 𝕏) [IsFiniteMeasure ν]
    {s : Set 𝕏} (hs : MeasurableSet s) (B : Set 𝕏) :
    (ProbabilityTheory.cond ν s).real B ∈ Icc (0 : ℝ) 1 ∧
      ENNReal.ofReal ((ProbabilityTheory.cond ν s).real B) = ProbabilityTheory.cond ν s B := by
  by_cases h0 : ν s = 0
  · have hz : ProbabilityTheory.cond ν s B = 0 := by
      rw [ProbabilityTheory.cond_apply hs, measure_mono_null inter_subset_left h0, mul_zero]
    simp [measureReal_def, hz]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond ν s) :=
      ProbabilityTheory.cond_isProbabilityMeasure h0
    exact ⟨⟨measureReal_nonneg, measureReal_le_one⟩, ENNReal.ofReal_toReal (measure_ne_top _ B)⟩

private lemma measure_apply_eq_ofReal_tsum_cond {μ ν : Measure 𝕏} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D) (B : Set 𝕏) :
    Summable (fun k ↦ μ.real (D k) * (ProbabilityTheory.cond ν (D k)).real B) ∧
      ENNReal.ofReal (∑' k, μ.real (D k) * (ProbabilityTheory.cond ν (D k)).real B) =
        ∑' k, μ (D k) * ProbabilityTheory.cond ν (D k) B := by
  have hc (k : ℕ) := cond_real_mem_Icc_and_ofReal ν (hD.measurableSet k) B
  have hsumD : Summable fun k ↦ μ.real (D k) := summable_of_sum_le (fun _ ↦ measureReal_nonneg)
    fun s ↦ by
      rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hD.pairwise_disjoint hij)
        (fun k _ ↦ hD.measurableSet k)]
      exact measureReal_mono (subset_univ _)
  have hsum := hsumD.of_nonneg_of_le (fun k ↦ mul_nonneg measureReal_nonneg (hc k).1.1)
    (fun k ↦ mul_le_of_le_one_right measureReal_nonneg (hc k).1.2)
  refine ⟨hsum, ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg measureReal_nonneg (hc k).1.1) hsum]
  exact tsum_congr fun k ↦ by
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ (D k)), (hc k).2]

/-- **Almost-sure cluster-mixture decomposition of the predictive distributions** along $D$. -/
theorem IsMVPS.ae_mvpsPredictiveKernel_eq_sum_cond_of_partition
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, mvpsPredictiveKernel θ ν R n (prefixTuple X n ω) =
      Measure.sum fun k ↦
        mvpsPredictiveKernel θ ν R n (prefixTuple X n ω) (D k) •
          ProbabilityTheory.cond ν (D k) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hae_ν := hRD.and (hD.ae_exists_mem_and_measure_pos ν)
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_of_ae_map (h.measurable_coord i).aemeasurable
    (by rwa [h.map_coord_eq_of_exchangeable hexch i])] with ω hω n
  have hR_sum (i : Fin n) (B : Set 𝕏) :
      R (X i.1 ω) B = ∑' k, R (X i.1 ω) (D k) * ProbabilityTheory.cond ν (D k) B := by
    obtain ⟨hnorm_i, ki, hx_ki, hpos_ki⟩ := hω i.1
    have hRi (E : Set 𝕏) : R (X i.1 ω) E =
        R (X i.1 ω) Set.univ * ProbabilityTheory.cond ν (D ki) E := by
      have h1 := DFunLike.congr_fun
        ((h.isReplacementKernel.smul_normalizeKernel (X i.1 ω)).symm.trans
          (by rw [hnorm_i, partitionCondMeasure_of_mem ν hD hx_ki])) E
      rwa [smul_apply, smul_eq_mul] at h1
    have hterm (k : ℕ) : R (X i.1 ω) (D k) * ProbabilityTheory.cond ν (D k) B =
        if k = ki then R (X i.1 ω) B else 0 := by
      rw [hRi (D k), cond_apply_partition_cell ν hD hpos_ki k]
      by_cases hkj : k = ki
      · subst hkj; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one, hRi B]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hkj h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hkj h).elim, mul_zero, zero_mul]
    simp_rw [hterm, tsum_ite_eq]
  ext B hB; rw [Measure.sum_apply _ hB]
  simp only [smul_apply, smul_eq_mul, mvpsPredictiveKernel_apply, prefixTuple_apply]
  rw [show ν B = ∑' k, ν (D k) * ProbabilityTheory.cond ν (D k) B by
      simpa [Measure.sum_apply _ hB, smul_apply, smul_eq_mul] using
        congrArg (· B) (measure_eq_sum_cond_of_partition ν hD),
    Finset.sum_congr rfl fun i _ ↦ hR_sum i B, ← ENNReal.tsum_mul_left,
    ← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable),
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k ↦ by
    rw [← Finset.sum_mul, ← mul_assoc (ENNReal.ofReal θ), ← add_mul, ← mul_assoc]

/-- **Almost-sure real cluster-mixture evaluation of $\tilde{P}$** across all measurable sets. -/
theorem IsMVPS.ae_directing_real_eq_tsum_cond_of_partition [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) :
    ∀ᵐ ω ∂P, ∀ A : Set 𝕏, MeasurableSet A → (P_tilde ω : Measure 𝕏).real A =
      ∑' k, (P_tilde ω : Measure 𝕏).real (D k) * (ProbabilityTheory.cond ν (D k)).real A := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have _ : ∀ n, IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
    h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν
  filter_upwards [h.ae_mvpsPredictiveKernel_eq_sum_cond_of_partition hexch hD hRD,
    h.ae_tendsto_tvSupDist_mvpsPredictiveKernel_of_exchangeable hexch hdir]
    with ω hpred_sum htv A hA
  let μ (n : ℕ) : Measure 𝕏 := mvpsPredictiveKernel θ ν R n (prefixTuple X n ω)
  let Q : Measure 𝕏 := (P_tilde ω : Measure 𝕏)
  let c (k : ℕ) : ℝ := (ProbabilityTheory.cond ν (D k)).real A
  have hc (k : ℕ) := (cond_real_mem_Icc_and_ofReal ν (hD.measurableSet k) A).1
  have hpred_real (n : ℕ) : (μ n).real A = ∑' k, (μ n).real (D k) * c k := by
    obtain ⟨_, hof⟩ := measure_apply_eq_ofReal_tsum_cond (μ := μ n) (ν := ν) hD A
    have hsum_eq : (μ n) A = ENNReal.ofReal (∑' k, (μ n).real (D k) * c k) := by
      conv_lhs => dsimp only [μ]; rw [hpred_sum n, Measure.sum_apply _ hA]
      simpa only [μ, smul_apply, smul_eq_mul] using hof.symm
    rw [measureReal_def, hsum_eq,
      ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg measureReal_nonneg (hc k).1)]
  refine tendsto_nhds_unique (tendsto_measureReal_of_tendsto_tvSupDist htv hA) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using htv.const_mul 2)
  rw [Real.norm_eq_abs, hpred_real n]
  obtain ⟨hsum_μ, _⟩ := measure_apply_eq_ofReal_tsum_cond (μ := μ n) (ν := ν) hD A
  obtain ⟨hsum_Q, _⟩ := measure_apply_eq_ofReal_tsum_cond (μ := Q) (ν := ν) hD A
  obtain ⟨hsum_diff, hle_tv⟩ := summable_and_tsum_abs_measureReal_sub_le_two_mul_tvSupDist
    (μ n) Q hD.measurableSet hD.pairwise_disjoint
  have hterm_le (k : ℕ) :
      |(μ n).real (D k) * c k - Q.real (D k) * c k| ≤ |(μ n).real (D k) - Q.real (D k)| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (hc k).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hc k).2
  have hsum_abs := hsum_diff.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
  have hnorm_le := norm_tsum_le_tsum_norm
    (show Summable fun k ↦ ‖(μ n).real (D k) * c k - Q.real (D k) * c k‖ by
      simpa only [Real.norm_eq_abs] using hsum_abs)
  simp only [Real.norm_eq_abs] at hnorm_le; rw [← hsum_μ.tsum_sub hsum_Q]
  exact hnorm_le.trans ((hsum_abs.tsum_le_tsum hterm_le hsum_diff).trans hle_tv)

/-- **Almost-sure cluster-mixture representation of $\tilde{P}$**:
$\tilde{P}_\omega = \sum_{k=0}^\infty \tilde{P}_\omega(D_k)\,\nu(\cdot \mid D_k)$ almost surely. -/
theorem IsMVPS.ae_directing_eq_sum_cond_of_partition [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) :
    ∀ᵐ ω ∂P, (P_tilde ω : Measure 𝕏) =
      Measure.sum fun k ↦ (P_tilde ω : Measure 𝕏) (D k) • ProbabilityTheory.cond ν (D k) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  filter_upwards [h.ae_directing_real_eq_tsum_cond_of_partition hexch hdir hD hRD] with ω hω
  ext A hA; rw [Measure.sum_apply _ hA,
    ← ENNReal.ofReal_toReal (measure_ne_top (P_tilde ω : Measure 𝕏) A), ← measureReal_def,
    hω A hA, (measure_apply_eq_ofReal_tsum_cond (μ := (P_tilde ω : Measure 𝕏)) (ν := ν) hD A).2]
  simp only [smul_apply, smul_eq_mul]

/-! ### 2. Cluster-Label Dirichlet Process and Finite-Dimensional Dirichlet Marginals -/

/-- Cluster-label probability measure $Q^* = \sum_{k=0}^\infty Q(D_k)\,\delta_k$ on $\mathbb{N}$. -/
def directingLabelMeasure (D : ℕ → Set 𝕏) (hD : IsCountableMeasurablePartition D)
    (Q : ProbabilityMeasure 𝕏) : ProbabilityMeasure ℕ := Q.map (partitionLabel D hD)

/-- Unapplied unfolding formula for `directingLabelMeasure`. -/
lemma directingLabelMeasure_def (D : ℕ → Set 𝕏) (hD : IsCountableMeasurablePartition D) :
    directingLabelMeasure D hD = fun Q ↦ Q.map (partitionLabel D hD) := by rfl

/-- Coercion of `directingLabelMeasure` to `Measure ℕ`. -/
@[simp, grind =]
lemma coe_directingLabelMeasure (D : ℕ → Set 𝕏) (hD : IsCountableMeasurablePartition D)
    (Q : ProbabilityMeasure 𝕏) :
    ((directingLabelMeasure D hD Q : ProbabilityMeasure ℕ) : Measure ℕ) =
      (Q : Measure 𝕏).map (partitionLabel D hD) := by rfl

/-- Atomic expansion $\sum_{k=0}^\infty Q(D_k)\,\delta_k$ of `directingLabelMeasure`. -/
theorem coe_directingLabelMeasure_eq_sum_dirac (D : ℕ → Set 𝕏)
    (hD : IsCountableMeasurablePartition D) (Q : ProbabilityMeasure 𝕏) :
    ((directingLabelMeasure D hD Q : ProbabilityMeasure ℕ) : Measure ℕ) =
      Measure.sum fun k ↦ (Q : Measure 𝕏) (D k) • Measure.dirac k := by
  rw [coe_directingLabelMeasure, map_partitionLabel_eq_sum_dirac _ hD]

/-- Singleton evaluation of `directingLabelMeasure`. -/
@[grind =]
lemma directingLabelMeasure_apply_singleton (D : ℕ → Set 𝕏)
    (hD : IsCountableMeasurablePartition D) (Q : ProbabilityMeasure 𝕏) (k : ℕ) :
    ((directingLabelMeasure D hD Q : ProbabilityMeasure ℕ) : Measure ℕ) {k} =
      (Q : Measure 𝕏) (D k) := by
  rw [coe_directingLabelMeasure,
    Measure.map_apply (measurable_partitionLabel hD) (measurableSet_singleton k),
    preimage_partitionLabel_singleton]

/-- Giry measurability of `directingLabelMeasure D hD`. -/
@[fun_prop]
theorem measurable_directingLabelMeasure {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) : Measurable (directingLabelMeasure D hD) :=
  TauCeti.MeasureTheory.measurable_probabilityMeasure_map (measurable_partitionLabel hD)

/-- **Dirichlet-process law of the cluster-label directing random measure $\tilde{P}^*$**:
under $R_x(\mathbb{X}) = m > 0$ ($\nu$-a.e.) and
`normalizeKernel R x = partitionCondMeasure ν D x` ($\nu$-a.e.),
$\tilde{P}^* \sim \mathrm{DP}(\frac{\theta}{m} \nu^*)$. -/
theorem IsMVPS.isDirichletProcess_map_partitionLabel_directing [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) :
    IsDirichletProcess P (fun ω ↦ (P_tilde ω : Measure 𝕏).map (partitionLabel D hD))
      (ENNReal.ofReal (θ / m) • ν.map (partitionLabel D hD)) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  let α : ℝ := θ / m
  have hα_pos : 0 < α := div_pos h.theta_pos hm_pos
  let α_meas : Measure 𝕏 := ENNReal.ofReal α • ν
  have hα0 : α_meas Set.univ ≠ 0 := by simp [α_meas, (ENNReal.ofReal_pos.mpr hα_pos).ne']
  have hαfin : α_meas Set.univ < ∞ := by simp [α_meas, ENNReal.ofReal_lt_top]
  let π₀ := sethuramanSampleLaw α_meas
  have hLm : Measurable (partitionLabel D hD) := measurable_partitionLabel hD
  have hDP_seth := (isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin).map hLm
  rw [Measure.map_smul (ENNReal.ofReal α) hLm.aemeasurable] at hDP_seth
  have _ : IsProbabilityMeasure (betaMeasure 1 α) := isProbabilityMeasureBeta one_pos hα_pos
  have hsnd : MeasurePreserving Prod.snd π₀ (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    ⟨measurable_snd, by
      have h1 : α_meas.real Set.univ = α := by
        simp [α_meas, measureReal_def, ENNReal.toReal_ofReal hα_pos.le]
      have h2 : (α_meas Set.univ)⁻¹ • α_meas = ν := by
        ext; simp [α_meas, smul_apply, smul_eq_mul,
          ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hα_pos).ne' ENNReal.ofReal_ne_top]
      dsimp only [π₀]; rw [sethuramanSampleLaw_def, h1, h2, Measure.map_snd_prod,
        measure_univ, one_smul]⟩
  have hae_atoms : ∀ᵐ p ∂π₀, ∀ j : ℕ,
      normalizeKernel R (p.2 j) = partitionCondMeasure ν D (p.2 j) ∧
        ∃ k, p.2 j ∈ D k ∧ 0 < ν (D k) := ae_all_iff.mpr fun j ↦ by
    have hZl := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) j).comp_hasLaw hsnd.hasLaw
    exact ae_of_ae_map hZl.aemeasurable
      (by rw [hZl.map_eq]; exact hRD.and (hD.ae_exists_mem_and_measure_pos ν))
  have hae_eq :
      (fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦ (sethuramanMeasure p.1 p.2).map (partitionLabel D hD))
        =ᵐ[π₀] fun p ↦
          (kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2).map (partitionLabel D hD) := by
    filter_upwards [hae_atoms] with p hp; refine Measure.ext_of_singleton fun r ↦ ?_
    rw [Measure.map_apply hLm (measurableSet_singleton r),
      Measure.map_apply hLm (measurableSet_singleton r), preimage_partitionLabel_singleton,
      sethuramanMeasure_apply _ _ (hD.measurableSet r),
      kernelStickBreakingMeasure_apply _ _ _ (hD.measurableSet r)]
    refine tsum_congr fun j ↦ congrArg (_ * ·) ?_
    obtain ⟨hnorm_j, kj, hmem_kj, hpos_kj⟩ := hp j
    rw [hnorm_j, partitionCondMeasure_of_mem ν hD hmem_kj, cond_apply_partition_cell ν hD hpos_kj r]
    by_cases hr : p.2 j ∈ D r
    · rw [Set.indicator_of_mem hr, Pi.one_apply,
        ite_eq_left_iff.mpr fun hne ↦ (hne (hD.eq_of_mem hr hmem_kj)).elim]
    · rw [Set.indicator_of_notMem hr,
        ite_eq_right_iff.mpr fun (heq : r = kj) ↦ (hr (heq ▸ hmem_kj)).elim]
  have hm_map := Measure.measurable_map (partitionLabel D hD) hLm
  exact (hDP_seth.congr (hm_map.comp (measurable_kernelStickBreakingMeasure (normalizeKernel R)))
    hae_eq).of_identDistrib (hm_map.comp (measurable_subtype_coe.comp hdir.measurable_directing))
      ((h.identDistrib_directing_normalizeKernel_stickBreaking_of_exchangeable
        hexch hm_pos hm hdir).symm.comp hm_map)

section DegenerateDirichlet

/-- Zero-extension map from the positive-parameter subtype `{i : ι // 0 < a i}` to `ι` in
`EuclideanSpace ℝ`. -/
def dirichletZeroExtend {ι : Type*} (a : ι → ℝ) :
    EuclideanSpace ℝ {i : ι // 0 < a i} → EuclideanSpace ℝ ι := by
  classical
  exact fun y ↦ (EuclideanSpace.equiv ι ℝ).symm fun i ↦ if hi : 0 < a i then y ⟨i, hi⟩ else 0

lemma measurable_dirichletZeroExtend {ι : Type*} [Countable ι] (a : ι → ℝ) :
    Measurable (dirichletZeroExtend a) := by
  classical
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp ?_
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : 0 < a i
  · simp only [dite_eq_left hi]
    exact (PiLp.continuous_apply 2 (fun _ : {i : ι // 0 < a i} ↦ ℝ) ⟨i, hi⟩).measurable
  · simp only [dite_eq_right hi]
    exact measurable_const

/-- **Extended (possibly degenerate) Dirichlet distribution** on `EuclideanSpace ℝ ι` for a
nonnegative concentration vector `a : ι → ℝ` with at least one strictly positive coordinate:
coordinates with `a i = 0` are concentrated at `0` almost surely, while the strictly positive
coordinates `{i : ι // 0 < a i}` follow `TauCeti.Probability.dirichletMeasure`. When
`∀ i, 0 < a i`, this equals `TauCeti.Probability.dirichletMeasure a`. -/
def degenerateDirichletMeasure {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Measure (EuclideanSpace ℝ ι) := by
  classical
  exact if (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i) then
    (dirichletMeasure fun i : {i : ι // 0 < a i} ↦ a i).map (dirichletZeroExtend a)
  else 0

theorem degenerateDirichletMeasure_eq_dirichletMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    degenerateDirichletMeasure a = dirichletMeasure a := by
  classical
  have hvalid : (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i) :=
    ⟨fun i ↦ (ha i).le, ⟨Classical.arbitrary ι, ha _⟩⟩
  rw [degenerateDirichletMeasure, ite_eq_left hvalid]
  let e : {i : ι // 0 < a i} ≃ ι :=
    ⟨Subtype.val, fun i ↦ ⟨i, ha i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfn : dirichletZeroExtend a = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e := by
    ext y i
    simp [dirichletZeroExtend, e, dite_eq_left (ha i),
      LinearIsometryEquiv.piLpCongrLeft_apply]
  have hparam : (fun i : {i : ι // 0 < a i} ↦ a i) ∘ e.symm = a := by
    ext i; rfl
  rw [hfn, map_reindex_dirichletMeasure, hparam]

theorem isProbabilityMeasure_degenerateDirichletMeasure {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) (hpos : ∃ i, 0 < a i) :
    IsProbabilityMeasure (degenerateDirichletMeasure a) := by
  classical
  rw [degenerateDirichletMeasure, ite_eq_left ⟨h0, hpos⟩]
  obtain ⟨i₀, hi₀⟩ := hpos
  have : Nonempty {i : ι // 0 < a i} := ⟨⟨i₀, hi₀⟩⟩
  have : IsProbabilityMeasure (dirichletMeasure fun i : {i : ι // 0 < a i} ↦ a i) :=
    isProbabilityMeasure_dirichletMeasure fun i ↦ i.2
  exact ⟨by rw [Measure.map_apply (measurable_dirichletZeroExtend a) .univ,
    Set.preimage_univ, measure_univ]⟩

theorem ae_apply_eq_zero_of_eq_zero_degenerateDirichletMeasure {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) (hpos : ∃ i, 0 < a i) {i : ι} (hi : a i = 0) :
    ∀ᵐ x ∂degenerateDirichletMeasure a, x i = 0 := by
  classical
  rw [degenerateDirichletMeasure, ite_eq_left ⟨h0, hpos⟩]
  refine ae_map_iff (measurable_dirichletZeroExtend a).aemeasurable
    (MeasurableSet.singleton (0 : ℝ) |>.preimage
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable) |>.mpr ?_
  filter_upwards with y
  simp [dirichletZeroExtend, hi]

end DegenerateDirichlet

/-- **Unsplit finite-dimensional Dirichlet marginal law of $\tilde{P}$ via positive-mass cells**:
for every injective $k : \mathrm{Fin}\,j \to \mathbb{N}$ (without assuming positivity of
$\nu(D_{k_i})$ or $\nu(\bigcap_{i=1}^j D_{k_i}^c)$), every $\nu$-null cell in
$(D_{k_0}, \dots, D_{k_{j-1}}, \bigcap_{i=1}^j D_{k_i}^c)$ has $\tilde{P}$-mass $0$ almost
surely, and the vector of strictly positive cells follows `TauCeti.Probability.dirichletMeasure`. -/
theorem IsMVPS.hasLaw_directing_partition_fin_snoc_pos_dirichletMeasure [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x)
    {j : ℕ} {k : Fin j → ℕ} (hk : Function.Injective k) :
    let w : Fin (j + 1) → ℝ :=
      Fin.snoc (fun i : Fin j ↦ (θ / m) * ν.real (D (k i)))
        ((θ / m) * ν.real (⋂ i : Fin j, (D (k i))ᶜ))
    let f : Ω → Fin (j + 1) → ℝ := fun ω ↦
      Fin.snoc (fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)))
        ((P_tilde ω : Measure 𝕏).real (⋂ i : Fin j, (D (k i))ᶜ))
    (∀ idx : Fin (j + 1), w idx = 0 → ∀ᵐ ω ∂P, f ω idx = 0) ∧
      HasLaw (fun ω ↦ (EuclideanSpace.equiv {idx : Fin (j + 1) // 0 < w idx} ℝ).symm
          fun p ↦ f ω p.1)
        (dirichletMeasure fun p : {idx : Fin (j + 1) // 0 < w idx} ↦ w p.1) P := by
  classical
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hα_pos : 0 < θ / m := div_pos h.theta_pos hm_pos
  have hDP := h.isDirichletProcess_map_partitionLabel_directing hexch hm_pos hm hdir hD hRD
  have hLm : Measurable (partitionLabel D hD) := measurable_partitionLabel hD
  let C_ℕ : Set ℕ := ⋂ i : Fin j, ({k i} : Set ℕ)ᶜ
  let A : Fin (j + 1) → Set ℕ :=
    Fin.snoc (α := fun _ ↦ Set ℕ) (fun i : Fin j ↦ ({k i} : Set ℕ)) C_ℕ
  have hA_disj : Pairwise (Disjoint on A) := fun u v ↦ by
    refine Fin.lastCases ?_ (fun i₁ ↦ ?_) u <;> refine Fin.lastCases ?_ (fun i₂ ↦ ?_) v <;>
      intro huv
    · exact (huv rfl).elim
    · simp only [Function.onFun, A, Fin.snoc_last, Fin.snoc_castSucc]
      exact Set.disjoint_singleton_right.mpr fun hm ↦
        (Set.mem_compl_singleton_iff.mp (mem_iInter.mp hm i₂)) rfl
    · simp only [Function.onFun, A, Fin.snoc_last, Fin.snoc_castSucc]
      exact Set.disjoint_singleton_left.mpr fun hm ↦
        (Set.mem_compl_singleton_iff.mp (mem_iInter.mp hm i₁)) rfl
    · simp only [Function.onFun, A, Fin.snoc_castSucc]
      exact Set.disjoint_singleton.mpr fun heq ↦ huv (congrArg Fin.castSucc (hk heq))
  have hA_univ : (⋃ idx : Fin (j + 1), A idx) = Set.univ := by
    ext n; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hex : ∃ i : Fin j, n = k i
    · obtain ⟨i, rfl⟩ := hex; exact ⟨i.castSucc, by simp [A]⟩
    · push Not at hex; exact ⟨Fin.last j, by simp [A, C_ℕ, hex]⟩
  have hpre_C : partitionLabel D hD ⁻¹' C_ℕ = ⋂ i : Fin j, (D (k i))ᶜ := by
    simp only [C_ℕ, preimage_iInter, preimage_compl, preimage_partitionLabel_singleton]
  have hmap_eval (μ : Measure 𝕏) (idx : Fin (j + 1)) :
      (μ.map (partitionLabel D hD)).real (A idx) =
        Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin j ↦ μ.real (D (k i)))
          (μ.real (⋂ i : Fin j, (D (k i))ᶜ)) idx := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) idx <;>
      simp [A, map_measureReal_apply hLm .of_discrete, hpre_C]
  let α_ℕ : Measure ℕ := ENNReal.ofReal (θ / m) • ν.map (partitionLabel D hD)
  have : IsFiniteMeasure α_ℕ := hDP.isFiniteMeasure_base
  let w : Fin (j + 1) → ℝ :=
    Fin.snoc (fun i : Fin j ↦ (θ / m) * ν.real (D (k i)))
      ((θ / m) * ν.real (⋂ i : Fin j, (D (k i))ᶜ))
  have hα_eval (idx : Fin (j + 1)) : α_ℕ.real (A idx) = w idx := by
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hα_pos.le, ← measureReal_def, hmap_eval ν idx]
    refine Fin.lastCases ?_ (fun i ↦ ?_) idx <;> simp [w]
  have hw_nonneg : ∀ idx, 0 ≤ w idx := fun idx ↦ by
    rw [← hα_eval idx]; exact measureReal_nonneg
  have hsum_w : ∑ idx : Fin (j + 1), w idx = θ / m := by
    have hsum_A : ∑ idx : Fin (j + 1), α_ℕ (A idx) = α_ℕ Set.univ := by
      rw [← hA_univ, measure_iUnion hA_disj fun _ ↦ .of_discrete, tsum_fintype]
    have hsum_real : ∑ idx : Fin (j + 1), α_ℕ.real (A idx) = α_ℕ.real Set.univ := by
      simp_rw [measureReal_def]
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), hsum_A]
    simp_rw [hα_eval] at hsum_real
    rw [hsum_real]
    simp [α_ℕ, measureReal_def, ENNReal.toReal_ofReal hα_pos.le]
  have hex_pos : ∃ idx : Fin (j + 1), 0 < w idx := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ idx : Fin (j + 1), w idx ≤ 0 := Finset.sum_nonpos fun idx _ ↦ hnone idx
    linarith
  obtain ⟨idx₀_val, hidx₀_pos⟩ := hex_pos
  let I_pos := {idx : Fin (j + 1) // 0 < w idx}
  let idx₀ : I_pos := ⟨idx₀_val, hidx₀_pos⟩
  have : Nonempty I_pos := ⟨idx₀⟩
  have hnull_A : ∀ q : Fin (j + 1), w q = 0 → α_ℕ (A q) = 0 := fun q hq ↦ by
    rw [← hα_eval q, measureReal_def] at hq
    by_contra hne
    exact (ENNReal.toReal_pos hne (measure_ne_top α_ℕ (A q))).ne' hq
  have hae_zero : ∀ q : Fin (j + 1), w q = 0 →
      ∀ᵐ ω ∂P, Fin.snoc (α := fun _ ↦ ℝ)
        (fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)))
        ((P_tilde ω : Measure 𝕏).real (⋂ i : Fin j, (D (k i))ᶜ)) q = 0 := by
    intro q hq
    have hae_Aq := hDP.ae_apply_eq_zero .of_discrete (hnull_A q hq)
    filter_upwards [hae_Aq] with ω hω
    rw [← hmap_eval (P_tilde ω : Measure 𝕏) q, measureReal_def, hω, ENNReal.toReal_zero]
  refine ⟨hae_zero, ?_⟩
  let nullUnion : Set ℕ := ⋃ (q : Fin (j + 1)) (_ : w q = 0), A q
  have hα_nullUnion : α_ℕ nullUnion = 0 :=
    (measure_iUnion_null_iff).mpr fun q ↦ (measure_iUnion_null_iff).mpr fun hq ↦ hnull_A q hq
  let B : I_pos → Set ℕ := fun p ↦ if p = idx₀ then A p.1 ∪ nullUnion else A p.1
  have hB_disj : Pairwise (Disjoint on B) := fun p₁ p₂ hpne ↦ by
    dsimp only [Function.onFun, B]
    have hp12 : p₁.1 ≠ p₂.1 := fun heq ↦ hpne (Subtype.ext heq)
    have hdisj_null : ∀ p : I_pos, Disjoint (A p.1) nullUnion := fun p ↦
      Set.disjoint_iUnion₂_right.mpr fun q hq ↦ hA_disj (fun heq ↦ p.2.ne' (heq ▸ hq))
    split_ifs with h1 h2
    · exact (hpne (h1.trans h2.symm)).elim
    · exact Disjoint.union_left (hA_disj hp12) (hdisj_null p₂).symm
    · exact Disjoint.union_right (hA_disj hp12) (hdisj_null p₁)
    · exact hA_disj hp12
  have hB_univ : (⋃ p : I_pos, B p) = Set.univ := by
    ext n; simp only [mem_iUnion, mem_univ, iff_true]
    have hn : n ∈ ⋃ q : Fin (j + 1), A q := hA_univ.symm ▸ mem_univ n
    obtain ⟨q, hnq⟩ := mem_iUnion.mp hn
    by_cases hq : 0 < w q
    · refine ⟨⟨q, hq⟩, ?_⟩
      dsimp only [B]; split_ifs <;> simp [hnq]
    · have hq0 : w q = 0 := le_antisymm (not_lt.mp hq) (hw_nonneg q)
      refine ⟨idx₀, ?_⟩
      dsimp only [B]; rw [ite_eq_left rfl]
      exact Or.inr (mem_iUnion₂.mpr ⟨q, hq0, hnq⟩)
  have hB_eq (μ : Measure ℕ) (hnull : μ nullUnion = 0) (p : I_pos) : μ (B p) = μ (A p.1) := by
    dsimp only [B]; split_ifs
    · exact le_antisymm ((measure_union_le _ _).trans (by simp [hnull]))
        (measure_mono subset_union_left)
    · rfl
  have hα_B_real (p : I_pos) : α_ℕ.real (B p) = w p.1 := by
    rw [measureReal_def, hB_eq α_ℕ hα_nullUnion p, ← measureReal_def, hα_eval p.1]
  have hlaw_B := hDP.hasLaw_partition (fun _ ↦ .of_discrete) hB_disj hB_univ fun p ↦ by
    rw [hα_B_real p]; exact p.2
  have hae_nullUnion : ∀ᵐ ω ∂P,
      ((P_tilde ω : Measure 𝕏).map (partitionLabel D hD)) nullUnion = 0 :=
    hDP.ae_apply_eq_zero .of_discrete hα_nullUnion
  have hm_target : Measurable fun ω ↦ (EuclideanSpace.equiv I_pos ℝ).symm
      fun p : I_pos ↦ Fin.snoc (α := fun _ ↦ ℝ)
        (fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)))
        ((P_tilde ω : Measure 𝕏).real (⋂ i : Fin j, (D (k i))ᶜ)) p.1 := by
    refine (EuclideanSpace.equiv I_pos ℝ).symm.continuous.measurable.comp ?_
    refine Measurable.of_eval fun p ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) p.1
    · simp only [Fin.snoc_last]
      exact ENNReal.measurable_toReal.comp <|
        (Measure.measurable_coe (.iInter fun i ↦ (hD.measurableSet (k i)).compl)).comp
          (measurable_subtype_coe.comp hdir.measurable_directing)
    · simp only [Fin.snoc_castSucc]
      exact ENNReal.measurable_toReal.comp <|
        (Measure.measurable_coe (hD.measurableSet (k i))).comp
          (measurable_subtype_coe.comp hdir.measurable_directing)
  have hae_vec :
      (fun ω ↦ (EuclideanSpace.equiv I_pos ℝ).symm fun p : I_pos ↦
        ((P_tilde ω : Measure 𝕏).map (partitionLabel D hD)).real (B p)) =ᵐ[P]
      fun ω ↦ (EuclideanSpace.equiv I_pos ℝ).symm fun p : I_pos ↦
        Fin.snoc (α := fun _ ↦ ℝ)
          (fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)))
          ((P_tilde ω : Measure 𝕏).real (⋂ i : Fin j, (D (k i))ᶜ)) p.1 := by
    filter_upwards [hae_nullUnion] with ω hω
    congr 1; ext p
    rw [measureReal_def, hB_eq _ hω p, ← measureReal_def, hmap_eval (P_tilde ω : Measure 𝕏) p.1]
  refine ⟨hm_target.aemeasurable, ?_⟩
  have hmap_eq := (Measure.map_congr hae_vec).symm.trans hlaw_B.map_eq
  rwa [funext hα_B_real] at hmap_eq

/-- **Theorem 3.13 (unsplit Dirichlet marginal law on arbitrary distinct cell indices)**:
for any injective $k : \mathrm{Fin}\,j \to \mathbb{N}$ (with no positivity hypotheses on
$\nu(D_{k_i})$ or $\nu(\bigcap_{i=1}^j D_{k_i}^c)$), the $(j + 1)$-tuple
$(\tilde{P}(D_{k_1}), \dots, \tilde{P}(D_{k_j}), \tilde{P}(\bigcap_{i=1}^j D_{k_i}^c))$ follows
`degenerateDirichletMeasure` with parameters
$(\frac{\theta}{m}\nu(D_{k_1}), \dots, \frac{\theta}{m}\nu(D_{k_j}),
\frac{\theta}{m}\nu(\bigcap_{i=1}^j D_{k_i}^c))$. -/
theorem IsMVPS.hasLaw_directing_partition_fin_snoc_degenerateDirichletMeasure
    [StandardBorelSpace 𝕏] {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏}
    {R : Kernel 𝕏 𝕏} (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x)
    {j : ℕ} {k : Fin j → ℕ} (hk : Function.Injective k) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.equiv (Fin (j + 1)) ℝ).symm
        (Fin.snoc (fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)))
          ((P_tilde ω : Measure 𝕏).real (⋂ i : Fin j, (D (k i))ᶜ))))
      (degenerateDirichletMeasure
        (Fin.snoc (fun i : Fin j ↦ (θ / m) * ν.real (D (k i)))
          ((θ / m) * ν.real (⋂ i : Fin j, (D (k i))ᶜ)))) P := by
  classical
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hα_pos : 0 < θ / m := div_pos h.theta_pos hm_pos
  let w : Fin (j + 1) → ℝ :=
    Fin.snoc (fun i : Fin j ↦ (θ / m) * ν.real (D (k i)))
      ((θ / m) * ν.real (⋂ i : Fin j, (D (k i))ᶜ))
  let f : Ω → Fin (j + 1) → ℝ := fun ω ↦
    Fin.snoc (fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)))
      ((P_tilde ω : Measure 𝕏).real (⋂ i : Fin j, (D (k i))ᶜ))
  obtain ⟨hzero, hlaw_pos⟩ :=
    h.hasLaw_directing_partition_fin_snoc_pos_dirichletMeasure hexch hm_pos hm hdir hD hRD hk
  have hw0 : ∀ idx : Fin (j + 1), 0 ≤ w idx := fun idx ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) idx
    · simpa [w] using mul_nonneg hα_pos.le measureReal_nonneg
    · simpa [w] using mul_nonneg hα_pos.le measureReal_nonneg
  have hex_pos : ∃ idx : Fin (j + 1), 0 < w idx := by
    by_contra hnone
    push Not at hnone
    have hD_null : ∀ i : Fin j, ν (D (k i)) = 0 := fun i ↦ by
      have hwi : w i.castSucc ≤ 0 := hnone i.castSucc
      have hwi' : (θ / m) * ν.real (D (k i)) ≤ 0 := by simpa [w] using hwi
      have hreal0 : ν.real (D (k i)) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hwi' hα_pos) measureReal_nonneg
      rw [measureReal_def] at hreal0
      by_contra hne
      exact (ENNReal.toReal_pos hne (measure_ne_top ν _)).ne' hreal0
    have hC_null : ν (⋂ i : Fin j, (D (k i))ᶜ) = 0 := by
      have hwc : w (Fin.last j) ≤ 0 := hnone (Fin.last j)
      have hwc' : (θ / m) * ν.real (⋂ i : Fin j, (D (k i))ᶜ) ≤ 0 := by simpa [w] using hwc
      have hreal0 : ν.real (⋂ i : Fin j, (D (k i))ᶜ) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hwc' hα_pos) measureReal_nonneg
      rw [measureReal_def] at hreal0
      by_contra hne
      exact (ENNReal.toReal_pos hne (measure_ne_top ν _)).ne' hreal0
    have huniv : (⋃ i : Fin j, D (k i)) ∪ (⋂ i : Fin j, (D (k i))ᶜ) = Set.univ := by
      ext x; simp [or_iff_not_imp_left]
    have h0_univ : ν Set.univ = 0 := by
      rw [← huniv]
      exact measure_mono_null Set.Subset.rfl
        (measure_union_null ((measure_iUnion_null_iff).mpr hD_null) hC_null)
    exact absurd h0_univ (by simp)
  have hae_null_all : ∀ᵐ ω ∂P, ∀ idx : Fin (j + 1), ¬ 0 < w idx → f ω idx = 0 := by
    rw [ae_all_iff]
    intro idx
    by_cases hpos_idx : 0 < w idx
    · exact Eventually.of_forall fun _ hnot ↦ (hnot hpos_idx).elim
    · have h0_idx : w idx = 0 := le_antisymm (not_lt.mp hpos_idx) (hw0 idx)
      filter_upwards [hzero idx h0_idx] with ω hω _
      exact hω
  have hae_eq :
      (fun ω ↦ dirichletZeroExtend w ((EuclideanSpace.equiv {idx : Fin (j + 1) // 0 < w idx} ℝ).symm
        fun p ↦ f ω p.1)) =ᵐ[P]
      fun ω ↦ (EuclideanSpace.equiv (Fin (j + 1)) ℝ).symm (f ω) := by
    filter_upwards [hae_null_all] with ω hω
    ext idx
    simp only [dirichletZeroExtend]
    change (if hi : 0 < w idx then _ else 0) = f ω idx
    split_ifs with hpos_idx
    · rfl
    · exact (hω idx hpos_idx).symm
  have hm_full : Measurable fun ω ↦ (EuclideanSpace.equiv (Fin (j + 1)) ℝ).symm (f ω) := by
    refine (EuclideanSpace.equiv (Fin (j + 1)) ℝ).symm.continuous.measurable.comp ?_
    refine Measurable.of_eval fun idx ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) idx
    · simp only [f, Fin.snoc_last]
      exact ENNReal.measurable_toReal.comp <|
        (Measure.measurable_coe (.iInter fun i ↦ (hD.measurableSet (k i)).compl)).comp
          (measurable_subtype_coe.comp hdir.measurable_directing)
    · simp only [f, Fin.snoc_castSucc]
      exact ENNReal.measurable_toReal.comp <|
        (Measure.measurable_coe (hD.measurableSet (k i))).comp
          (measurable_subtype_coe.comp hdir.measurable_directing)
  have hm_pos_vec : Measurable fun ω ↦
      (EuclideanSpace.equiv {idx : Fin (j + 1) // 0 < w idx} ℝ).symm fun p ↦ f ω p.1 := by
    refine (EuclideanSpace.equiv {idx : Fin (j + 1) // 0 < w idx} ℝ).symm.continuous.measurable.comp
      ?_
    refine Measurable.of_eval fun p ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) p.1
    · simp only [f, Fin.snoc_last]
      exact ENNReal.measurable_toReal.comp <|
        (Measure.measurable_coe (.iInter fun i ↦ (hD.measurableSet (k i)).compl)).comp
          (measurable_subtype_coe.comp hdir.measurable_directing)
    · simp only [f, Fin.snoc_castSucc]
      exact ENNReal.measurable_toReal.comp <|
        (Measure.measurable_coe (hD.measurableSet (k i))).comp
          (measurable_subtype_coe.comp hdir.measurable_directing)
  have hmap_ext : P.map (fun ω ↦ dirichletZeroExtend w
      ((EuclideanSpace.equiv {idx : Fin (j + 1) // 0 < w idx} ℝ).symm fun p ↦ f ω p.1)) =
      (dirichletMeasure fun p : {idx : Fin (j + 1) // 0 < w idx} ↦ w p.1).map
        (dirichletZeroExtend w) := by
    change P.map (dirichletZeroExtend w ∘ fun ω ↦
      (EuclideanSpace.equiv {idx : Fin (j + 1) // 0 < w idx} ℝ).symm fun p ↦ f ω p.1) = _
    rw [← Measure.map_map (measurable_dirichletZeroExtend w) hm_pos_vec, hlaw_pos.map_eq]
  refine ⟨hm_full.aemeasurable, ?_⟩
  have hmap := (Measure.map_congr hae_eq).symm.trans hmap_ext
  rw [degenerateDirichletMeasure, ite_eq_left ⟨hw0, hex_pos⟩]
  exact hmap

/-- **$(j + 1)$-dimensional Dirichlet marginal law of $\tilde{P}$ on partition cells**:
for injective $k : \mathrm{Fin}\,j \to \mathbb{N}$ with $\nu(D_{k_i}) > 0$ and
$\nu(\bigcap_{i=1}^j D_{k_i}^c) > 0$,
$(\tilde{P}(D_{k_1}), \dots, \tilde{P}(D_{k_j}), \tilde{P}(\bigcap_{i=1}^j D_{k_i}^c))$ follows
the corresponding $(j + 1)$-dimensional Dirichlet distribution. -/
theorem IsMVPS.hasLaw_directing_partition_fin_snoc_dirichletMeasure [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x)
    {j : ℕ} {k : Fin j → ℕ} (hk : Function.Injective k)
    (hpos : ∀ i : Fin j, 0 < ν.real (D (k i)))
    (hpos_compl : 0 < ν.real (⋂ i : Fin j, (D (k i))ᶜ)) :
    HasLaw
      (fun ω ↦ (EuclideanSpace.equiv (Fin (j + 1)) ℝ).symm
        (Fin.snoc (fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)))
          ((P_tilde ω : Measure 𝕏).real (⋂ i : Fin j, (D (k i))ᶜ))))
      (dirichletMeasure
        (Fin.snoc (fun i : Fin j ↦ (θ / m) * ν.real (D (k i)))
          ((θ / m) * ν.real (⋂ i : Fin j, (D (k i))ᶜ)))) P := by
  have hα_pos : 0 < θ / m := div_pos h.theta_pos hm_pos
  have hlaw := h.hasLaw_directing_partition_fin_snoc_degenerateDirichletMeasure
    hexch hm_pos hm hdir hD hRD hk
  rwa [degenerateDirichletMeasure_eq_dirichletMeasure (Fin.lastCases
    (by simpa using mul_pos hα_pos hpos_compl)
    (fun i ↦ by simpa using mul_pos hα_pos (hpos i)))] at hlaw

/-- **Exhaustive $j$-cell Dirichlet marginal companion** when $\nu(\bigcap_{i=1}^j D_{k_i}^c) = 0$:
$\tilde{P}(\bigcap_{i=1}^j D_{k_i}^c) = 0$ almost surely and
$(\tilde{P}(D_{k_1}), \dots, \tilde{P}(D_{k_j})) \sim
\mathrm{Dirichlet}(\frac{\theta}{m}\nu(D_{k_1}), \dots, \frac{\theta}{m}\nu(D_{k_j}))$. -/
theorem IsMVPS.hasLaw_directing_partition_fin_dirichletMeasure_of_compl_null
    [StandardBorelSpace 𝕏] {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏}
    {R : Kernel 𝕏 𝕏} (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x)
    {j : ℕ} [NeZero j] {k : Fin j → ℕ} (hk : Function.Injective k)
    (hpos : ∀ i : Fin j, 0 < ν.real (D (k i))) (hnull : ν (⋂ i : Fin j, (D (k i))ᶜ) = 0) :
    (∀ᵐ ω ∂P, (P_tilde ω : Measure 𝕏) (⋂ i : Fin j, (D (k i))ᶜ) = 0) ∧
      HasLaw
        (fun ω ↦ (EuclideanSpace.equiv (Fin j) ℝ).symm
          fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)))
        (dirichletMeasure fun i : Fin j ↦ (θ / m) * ν.real (D (k i))) P := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hα_pos : 0 < θ / m := div_pos h.theta_pos hm_pos
  have hDP := h.isDirichletProcess_map_partitionLabel_directing hexch hm_pos hm hdir hD hRD
  have hLm : Measurable (partitionLabel D hD) := measurable_partitionLabel hD
  let C_ℕ : Set ℕ := ⋂ i : Fin j, ({k i} : Set ℕ)ᶜ
  have hpre_C : partitionLabel D hD ⁻¹' C_ℕ = ⋂ i : Fin j, (D (k i))ᶜ := by
    simp only [C_ℕ, preimage_iInter, preimage_compl, preimage_partitionLabel_singleton]
  let α_ℕ : Measure ℕ := ENNReal.ofReal (θ / m) • ν.map (partitionLabel D hD)
  have hα_C0 : α_ℕ C_ℕ = 0 := by simp [α_ℕ, Measure.map_apply hLm .of_discrete, hpre_C, hnull]
  have hae_C0_ℕ : ∀ᵐ ω ∂P, ((P_tilde ω : Measure 𝕏).map (partitionLabel D hD)) C_ℕ = 0 :=
    hDP.ae_apply_eq_zero .of_discrete hα_C0
  have hae_C0 : ∀ᵐ ω ∂P, (P_tilde ω : Measure 𝕏) (⋂ i : Fin j, (D (k i))ᶜ) = 0 :=
    hae_C0_ℕ.mono fun ω hω ↦ by rwa [Measure.map_apply hLm .of_discrete, hpre_C] at hω
  let A : Fin j → Set ℕ := fun i ↦ if i = 0 then {k i} ∪ C_ℕ else {k i}
  have hnotC (r : Fin j) : k r ∉ C_ℕ := fun hm ↦
    (Set.mem_compl_singleton_iff.mp (mem_iInter.mp hm r)) rfl
  have hA_disj : Pairwise (Disjoint on A) := fun u v huv ↦ by
    have hne : k u ≠ k v := hk.ne huv
    dsimp only [Function.onFun, A]
    by_cases hu : u = 0 <;> by_cases hv : v = 0
    · exact (huv (hu.trans hv.symm)).elim
    · subst hu; simp [hv, hne.symm, hnotC v]
    · subst hv; simp [hu, hne, hnotC u]
    · simp [hu, hv, hne]
  have hA_univ : (⋃ i : Fin j, A i) = Set.univ := by
    ext n; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hex : ∃ i : Fin j, n = k i
    · obtain ⟨i, rfl⟩ := hex; refine ⟨i, ?_⟩; dsimp only [A]; split_ifs <;> simp
    · push Not at hex; exact ⟨0, by simp [A, C_ℕ, hex]⟩
  have hA_eq (μ : Measure ℕ) (h0 : μ C_ℕ = 0) (i : Fin j) : μ (A i) = μ {k i} := by
    dsimp only [A]; split_ifs
    · exact le_antisymm ((measure_union_le _ _).trans (by simp [h0]))
        (measure_mono subset_union_left)
    · rfl
  have hα_real (i : Fin j) : α_ℕ.real (A i) = (θ / m) * ν.real (D (k i)) := by
    rw [measureReal_def, hA_eq α_ℕ hα_C0 i, smul_apply, smul_eq_mul,
      Measure.map_apply hLm .of_discrete, preimage_partitionLabel_singleton,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_pos.le, ← measureReal_def]
  have hlaw_A := hDP.hasLaw_partition_fin (fun _ ↦ .of_discrete) hA_disj hA_univ
    fun i ↦ by rw [hα_real i]; exact mul_pos hα_pos (hpos i)
  have hm_target : Measurable fun ω ↦ (EuclideanSpace.equiv (Fin j) ℝ).symm
      fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)) :=
    (EuclideanSpace.equiv (Fin j) ℝ).symm.continuous.measurable.comp <|
      Measurable.of_eval fun i ↦ ENNReal.measurable_toReal.comp <|
        (Measure.measurable_coe (hD.measurableSet (k i))).comp
          (measurable_subtype_coe.comp hdir.measurable_directing)
  have hae_vec :
      (fun ω ↦ (EuclideanSpace.equiv (Fin j) ℝ).symm fun i : Fin j ↦
        ((P_tilde ω : Measure 𝕏).map (partitionLabel D hD)).real (A i)) =ᵐ[P]
      fun ω ↦ (EuclideanSpace.equiv (Fin j) ℝ).symm
        fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)) := by
    filter_upwards [hae_C0_ℕ] with ω hω; congr 1; ext i
    rw [measureReal_def, hA_eq _ hω i, Measure.map_apply hLm .of_discrete,
      preimage_partitionLabel_singleton, ← measureReal_def]
  refine ⟨hae_C0, hm_target.aemeasurable, ?_⟩
  have hmap_eq := (Measure.map_congr hae_vec).symm.trans hlaw_A.map_eq
  dsimp only [α_ℕ] at hα_real; rwa [funext hα_real] at hmap_eq

/-- **Limit theorem for exchangeable MVPSs under $\nu$-almost-everywhere absolute continuity**:
when $R_x \ll \nu$ ($\nu$-a.e.), there exists a countable measurable partition $D$ realizing the
directing cluster mixture, almost-sure `tvSupDist` convergence, and (under balance
$R_x(\mathbb{X}) = m > 0$) the $\mathrm{DP}(\frac{\theta}{m}, \nu^*)$ and Dirichlet marginal
laws. -/
theorem IsMVPS.exists_partition_directing_eq_and_tv_and_dirichlet_of_ae_absolutelyContinuous
    [StandardBorelSpace 𝕏] {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    {R : Kernel 𝕏 𝕏} (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    (hac : ∀ᵐ x ∂ν, R x ≪ ν) :
    ∃ (D : ℕ → Set 𝕏) (hD : IsCountableMeasurablePartition D),
      (∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) ∧
      (∀ᵐ ω ∂P, (P_tilde ω : Measure 𝕏) =
        Measure.sum fun k ↦ (P_tilde ω : Measure 𝕏) (D k) • ProbabilityTheory.cond ν (D k)) ∧
      (∀ᵐ ω ∂P, Tendsto
        (fun n ↦ tvSupDist (mvpsPredictiveKernel θ ν R n (prefixTuple X n ω))
          (P_tilde ω : Measure 𝕏)) atTop (nhds 0)) ∧
      (∀ m : ℝ, 0 < m → (∀ᵐ x ∂ν, (R x).real Set.univ = m) →
        IsDirichletProcess P (fun ω ↦ (P_tilde ω : Measure 𝕏).map (partitionLabel D hD))
          (ENNReal.ofReal (θ / m) • ν.map (partitionLabel D hD)) ∧
        ∀ (j : ℕ) (k : Fin j → ℕ), Function.Injective k →
          (∀ i : Fin j, 0 < ν.real (D (k i))) → 0 < ν.real (⋂ i : Fin j, (D (k i))ᶜ) →
          HasLaw
            (fun ω ↦ (EuclideanSpace.equiv (Fin (j + 1)) ℝ).symm
              (Fin.snoc (fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)))
                ((P_tilde ω : Measure 𝕏).real (⋂ i : Fin j, (D (k i))ᶜ))))
            (dirichletMeasure
              (Fin.snoc (fun i : Fin j ↦ (θ / m) * ν.real (D (k i)))
                ((θ / m) * ν.real (⋂ i : Fin j, (D (k i))ᶜ)))) P) := by
  obtain ⟨D, hD, hRD, _⟩ :=
    h.exists_partition_of_exchangeable_of_ae_absolutelyContinuous hexch hac
  exact ⟨D, hD, hRD, h.ae_directing_eq_sum_cond_of_partition hexch hdir hD hRD,
    h.ae_tendsto_tvSupDist_mvpsPredictiveKernel_of_exchangeable hexch hdir, fun m hm_pos hm ↦
      ⟨h.isDirichletProcess_map_partitionLabel_directing hexch hm_pos hm hdir hD hRD,
        fun _ _ hk hp hpc ↦ h.hasLaw_directing_partition_fin_snoc_dirichletMeasure
          hexch hm_pos hm hdir hD hRD hk hp hpc⟩⟩

/-- **Unsplit limit theorem for exchangeable MVPSs under $\nu$-almost-everywhere absolute
continuity (Theorem 3.13)**: removes the positive-cell-mass hypotheses using
`degenerateDirichletMeasure`. -/
theorem IsMVPS.exists_partition_directing_and_degenerateDirichlet_of_ae_ac
    [StandardBorelSpace 𝕏] {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    {R : Kernel 𝕏 𝕏} (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    (hac : ∀ᵐ x ∂ν, R x ≪ ν) :
    ∃ (D : ℕ → Set 𝕏) (hD : IsCountableMeasurablePartition D),
      (∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) ∧
      (∀ᵐ ω ∂P, (P_tilde ω : Measure 𝕏) =
        Measure.sum fun k ↦ (P_tilde ω : Measure 𝕏) (D k) • ProbabilityTheory.cond ν (D k)) ∧
      (∀ᵐ ω ∂P, Tendsto
        (fun n ↦ tvSupDist (mvpsPredictiveKernel θ ν R n (prefixTuple X n ω))
          (P_tilde ω : Measure 𝕏)) atTop (nhds 0)) ∧
      (∀ m : ℝ, 0 < m → (∀ᵐ x ∂ν, (R x).real Set.univ = m) →
        IsDirichletProcess P (fun ω ↦ (P_tilde ω : Measure 𝕏).map (partitionLabel D hD))
          (ENNReal.ofReal (θ / m) • ν.map (partitionLabel D hD)) ∧
        ∀ (j : ℕ) (k : Fin j → ℕ), Function.Injective k →
          HasLaw
            (fun ω ↦ (EuclideanSpace.equiv (Fin (j + 1)) ℝ).symm
              (Fin.snoc (fun i : Fin j ↦ (P_tilde ω : Measure 𝕏).real (D (k i)))
                ((P_tilde ω : Measure 𝕏).real (⋂ i : Fin j, (D (k i))ᶜ))))
            (degenerateDirichletMeasure
              (Fin.snoc (fun i : Fin j ↦ (θ / m) * ν.real (D (k i)))
                ((θ / m) * ν.real (⋂ i : Fin j, (D (k i))ᶜ)))) P) := by
  obtain ⟨D, hD, hRD, _⟩ :=
    h.exists_partition_of_exchangeable_of_ae_absolutelyContinuous hexch hac
  exact ⟨D, hD, hRD, h.ae_directing_eq_sum_cond_of_partition hexch hdir hD hRD,
    h.ae_tendsto_tvSupDist_mvpsPredictiveKernel_of_exchangeable hexch hdir, fun m hm_pos hm ↦
      ⟨h.isDirichletProcess_map_partitionLabel_directing hexch hm_pos hm hdir hD hRD,
        fun _ _ hk ↦ h.hasLaw_directing_partition_fin_snoc_degenerateDirichletMeasure
          hexch hm_pos hm hdir hD hRD hk⟩⟩


/-! ### 3. Hierarchical Dirichlet Process Cluster-Label Mixture Model -/

/-- Cluster emission kernel sending $k$ to $\nu(\cdot \mid D_k)$ whenever $\nu(D_k) \ne 0$ and
defaulting to $\nu$ on $\nu$-null cells. -/
def partitionClusterKernel (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (_hD : IsCountableMeasurablePartition D) : Kernel ℕ 𝕏 where
  toFun k := by classical exact if ν (D k) ≠ 0 then ProbabilityTheory.cond ν (D k) else ν
  measurable' := measurable_of_countable _

/-- Unapplied unfolding formula for `partitionClusterKernel`. -/
lemma partitionClusterKernel_def (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) : (partitionClusterKernel ν hD : ℕ → Measure 𝕏) =
      fun k ↦ by classical exact if ν (D k) ≠ 0 then ProbabilityTheory.cond ν (D k) else ν := by
  rfl

/-- Evaluation of `partitionClusterKernel` on a cell $D_k$ of nonzero $\nu$-measure. -/
@[simp, grind =]
lemma partitionClusterKernel_of_ne_zero (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) {k : ℕ} (hνk : ν (D k) ≠ 0) :
    partitionClusterKernel ν hD k = ProbabilityTheory.cond ν (D k) := by
  classical change (if ν (D k) ≠ 0 then ProbabilityTheory.cond ν (D k) else ν) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hνk).elim

/-- Evaluation of `partitionClusterKernel` on a $\nu$-null cell $D_k$. -/
@[simp, grind =]
lemma partitionClusterKernel_of_eq_zero (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) {k : ℕ} (hνk : ν (D k) = 0) :
    partitionClusterKernel ν hD k = ν := by
  classical change (if ν (D k) ≠ 0 then ProbabilityTheory.cond ν (D k) else ν) = _
  exact ite_eq_right_iff.mpr fun hne ↦ (hne hνk).elim

/-- `partitionClusterKernel ν hD` is a Markov kernel whenever $\nu$ is a probability measure. -/
instance isMarkovKernel_partitionClusterKernel (ν : Measure 𝕏) [IsProbabilityMeasure ν]
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D) :
    IsMarkovKernel (partitionClusterKernel ν hD) := ⟨fun k ↦ by
  by_cases hνk : ν (D k) = 0
  · rw [partitionClusterKernel_of_eq_zero ν hD hνk]; infer_instance
  · rw [partitionClusterKernel_of_ne_zero ν hD hνk]
    exact ProbabilityTheory.cond_isProbabilityMeasure hνk⟩

/-- Finite-horizon cluster product kernel $\bigotimes_{i=0}^{N-1} \nu(\cdot \mid D_{k_i})$. -/
def clusterTupleKernel (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) (N : ℕ) : Kernel (Fin N → ℕ) (Fin N → 𝕏) where
  toFun ks := Measure.pi fun i : Fin N ↦ partitionClusterKernel ν hD (ks i)
  measurable' := measurable_of_countable _

/-- Unapplied unfolding formula for `clusterTupleKernel`. -/
lemma clusterTupleKernel_def (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) (N : ℕ) :
    (clusterTupleKernel ν hD N : (Fin N → ℕ) → Measure (Fin N → 𝕏)) =
      fun ks ↦ Measure.pi fun i : Fin N ↦ partitionClusterKernel ν hD (ks i) := by rfl

/-- Evaluation of `clusterTupleKernel` on a label tuple `ks`. -/
@[simp, grind =]
lemma clusterTupleKernel_apply (ν : Measure 𝕏) {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D) (N : ℕ) (ks : Fin N → ℕ) :
    clusterTupleKernel ν hD N ks =
      Measure.pi fun i : Fin N ↦ partitionClusterKernel ν hD (ks i) := by rfl

/-- `clusterTupleKernel ν hD N` is a Markov kernel whenever $\nu$ is a probability measure. -/
instance isMarkovKernel_clusterTupleKernel (ν : Measure 𝕏) [IsProbabilityMeasure ν]
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D) (N : ℕ) :
    IsMarkovKernel (clusterTupleKernel ν hD N) :=
  ⟨fun ks ↦ by rw [clusterTupleKernel_apply]; infer_instance⟩

/-- Almost-sure positive base mass of every observed cluster cell $D_{\xi_n}$. -/
theorem IsMVPS.ae_measure_pos_of_partitionLabel
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < ν (D (partitionLabel D hD (X n ω))) ∧
      partitionClusterKernel ν hD (partitionLabel D hD (X n ω)) =
        ProbabilityTheory.cond ν (D (partitionLabel D hD (X n ω))) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hae_ν : ∀ᵐ x ∂ν, 0 < ν (D (partitionLabel D hD x)) :=
    (hD.ae_exists_mem_and_measure_pos ν).mono fun x ⟨k, hxk, hpos⟩ ↦ by
      rwa [(partitionLabel_eq_iff_mem hD x k).mpr hxk]
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_of_ae_map (h.measurable_coord n).aemeasurable
    (by rwa [h.map_coord_eq_of_exchangeable hexch n])] with ω hω n
  exact ⟨hω n, partitionClusterKernel_of_ne_zero ν hD (hω n).ne'⟩

/-- **Exchangeability of the cluster-label sequence** $\xi_n$. -/
theorem IsMVPS.exchangeable_partitionLabel
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D) :
    Exchangeable P (fun n ω ↦ partitionLabel D hD (X n ω)) :=
  hexch.map_values (measurable_partitionLabel hD) fun n ↦ (h.measurable_coord n).aemeasurable

/-- **Conditional i.i.d. law of the cluster labels**: $\xi_n \mid \tilde{P}^* \sim \tilde{P}^*$. -/
theorem IsMVPS.conditionallyIIDWith_partitionLabel
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (_h : IsMVPS P X θ ν R) {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D) :
    ConditionallyIIDWith P (fun n ω ↦ partitionLabel D hD (X n ω))
      (fun ω ↦ directingLabelMeasure D hD (P_tilde ω)) :=
  hdir.map_values (measurable_partitionLabel hD)

/-- **Blackwell–MacQueen Pólya-sequence structure of the cluster labels**:
under $R_x(\mathbb{X}) = m > 0$ ($\nu$-a.e.) and
`normalizeKernel R x = partitionCondMeasure ν D x` ($\nu$-a.e.), $\xi$ is an
$\mathrm{MVPS}(\theta / m, \nu^*, \mathrm{Kernel.id})$. -/
theorem IsMVPS.isMVPS_partitionLabel_polya [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) :
    IsMVPS P (fun n ω ↦ partitionLabel D hD (X n ω))
      (θ / m) (ν.map (partitionLabel D hD)) Kernel.id := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hLm : Measurable (partitionLabel D hD) := measurable_partitionLabel hD
  have : IsProbabilityMeasure (ν.map (partitionLabel D hD)) := ⟨by simp [Measure.map_apply hLm]⟩
  obtain ⟨P_tilde, hdir⟩ :=
    (deFinetti (fun n ↦ (h.measurable_coord n).aemeasurable) hexch).exists_directing
  have hDP : IsDirichletProcess P (fun ω ↦ (directingLabelMeasure D hD (P_tilde ω) : Measure ℕ))
      (ENNReal.ofReal (θ / m) • ν.map (partitionLabel D hD)) := by
    simpa only [coe_directingLabelMeasure] using
      h.isDirichletProcess_map_partitionLabel_directing hexch hm_pos hm hdir hD hRD
  exact isMVPS_polya_of_isDirichletProcess_of_conditionallyIIDWith (div_pos h.theta_pos hm_pos)
    hDP (hdir.map_values hLm) (fun n ↦ hLm.comp (h.measurable_coord n))

private lemma ae_directing_inter_cell_eq_mul_partitionClusterKernel
    {P : Measure Ω} {ν : Measure 𝕏} {P_tilde : Ω → ProbabilityMeasure 𝕏} {D : ℕ → Set 𝕏}
    (hD : IsCountableMeasurablePartition D)
    (hae_sum : ∀ᵐ ω ∂P, (P_tilde ω : Measure 𝕏) =
      Measure.sum fun r ↦ (P_tilde ω : Measure 𝕏) (D r) • ProbabilityTheory.cond ν (D r)) :
    ∀ᵐ ω ∂P, ∀ (k : ℕ) {B : Set 𝕏}, MeasurableSet B →
      (P_tilde ω : Measure 𝕏) (D k ∩ B) =
        (P_tilde ω : Measure 𝕏) (D k) * partitionClusterKernel ν hD k B := by
  filter_upwards [hae_sum] with ω hω k B hB
  have hcond_eq (C : Set 𝕏) (hC : MeasurableSet C) :
      (P_tilde ω : Measure 𝕏) (D k ∩ C) =
        (P_tilde ω : Measure 𝕏) (D k) * ProbabilityTheory.cond ν (D k) C := by
    conv_lhs => rw [hω, Measure.sum_apply _ ((hD.measurableSet k).inter hC)]
    have hterm (r : ℕ) :
        ((P_tilde ω : Measure 𝕏) (D r) • ProbabilityTheory.cond ν (D r)) (D k ∩ C) =
          if r = k then (P_tilde ω : Measure 𝕏) (D k) * ProbabilityTheory.cond ν (D k) C
          else 0 := by
      rw [smul_apply, smul_eq_mul, ProbabilityTheory.cond_apply (hD.measurableSet r)]
      by_cases hrk : r = k
      · subst hrk; rw [← Set.inter_assoc, Set.inter_self,
          ← ProbabilityTheory.cond_apply (hD.measurableSet r),
          ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
      · rw [Set.disjoint_iff_inter_eq_empty.mp
            ((hD.pairwise_disjoint hrk).mono_right inter_subset_left),
          measure_empty, mul_zero, mul_zero, ite_eq_right_iff.mpr fun heq ↦ (hrk heq).elim]
    simp_rw [hterm, tsum_ite_eq]
  by_cases hνk : ν (D k) = 0
  · have h0 : ProbabilityTheory.cond ν (D k) Set.univ = 0 := by
      rw [ProbabilityTheory.cond_apply (hD.measurableSet k),
        measure_mono_null inter_subset_left hνk, mul_zero]
    have hQ0 : (P_tilde ω : Measure 𝕏) (D k) = 0 := by simpa [h0] using hcond_eq Set.univ .univ
    rw [hcond_eq B hB, hQ0, zero_mul, zero_mul]
  · rw [hcond_eq B hB, partitionClusterKernel_of_ne_zero ν hD hνk]

private lemma measure_directingLabel_inter_block
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} (hX : ∀ n, Measurable (X n))
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    {m : ℕ} {idx : Fin m → ℕ} (hidx : Function.Injective idx)
    {T : Set (ProbabilityMeasure ℕ)} (hT : MeasurableSet T)
    {C : Fin m → Set 𝕏} (hC : ∀ i, MeasurableSet (C i)) :
    P (((fun ω ↦ directingLabelMeasure D hD (P_tilde ω)) ⁻¹' T) ∩
        ⋂ i : Fin m, X (idx i) ⁻¹' C i) =
      ∫⁻ ω in (fun ω ↦ directingLabelMeasure D hD (P_tilde ω)) ⁻¹' T,
        (∏ i : Fin m, (P_tilde ω : Measure 𝕏) (C i)) ∂P := by
  let T₀ : Set (ProbabilityMeasure 𝕏) := directingLabelMeasure D hD ⁻¹' T
  have hT₀ : MeasurableSet T₀ := measurable_directingLabelMeasure hD hT
  have hm_pair : Measurable fun ω ↦ (P_tilde ω, fun i : Fin m ↦ X (idx i) ω) :=
    hdir.measurable_directing.prodMk (Measurable.of_eval fun i ↦ hX (idx i))
  have hrect : MeasurableSet (T₀ ×ˢ Set.univ.pi C) := hT₀.prod (MeasurableSet.univ_pi hC)
  have hdis := congrArg (· (T₀ ×ˢ Set.univ.pi C)) (hdir.jointLaw_eq_disintegration idx hidx)
  rw [Measure.map_apply hm_pair hrect, Measure.bind_apply hrect
    (TauCeti.MeasureTheory.measurable_dirac_prod_probabilityMeasure_pi_const_toMeasure
      P_tilde hdir.measurable_directing).aemeasurable] at hdis
  have hpre : (fun ω ↦ (P_tilde ω, fun i : Fin m ↦ X (idx i) ω)) ⁻¹' (T₀ ×ˢ Set.univ.pi C) =
      (P_tilde ⁻¹' T₀) ∩ ⋂ i : Fin m, X (idx i) ⁻¹' C i := by ext ω; simp
  change P ((P_tilde ⁻¹' T₀) ∩ ⋂ i : Fin m, X (idx i) ⁻¹' C i) =
    ∫⁻ ω in P_tilde ⁻¹' T₀, (∏ i : Fin m, (P_tilde ω : Measure 𝕏) (C i)) ∂P
  rw [← hpre, hdis, ← lintegral_indicator (hdir.measurable_directing hT₀)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Measure.prod_prod, Measure.dirac_apply' (P_tilde ω) hT₀,
    ProbabilityMeasure.toMeasure_pi, Measure.pi_pi]
  by_cases hmem : P_tilde ω ∈ T₀ <;> simp [hmem]

private lemma hasCondDistrib_block_given_partitionLabel_and_directing [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x)
    {N : ℕ} {idx : Fin N → ℕ} (hidx : Function.Injective idx) :
    HasCondDistrib (fun ω (i : Fin N) ↦ X (idx i) ω)
      (fun ω ↦ ((fun i : Fin N ↦ partitionLabel D hD (X (idx i) ω)),
        directingLabelMeasure D hD (P_tilde ω)))
      ((clusterTupleKernel ν hD N).prodMkRight (ProbabilityMeasure ℕ)) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  let Y : Ω → Fin N → 𝕏 := fun ω i ↦ X (idx i) ω
  let Z : Ω → (Fin N → ℕ) × ProbabilityMeasure ℕ :=
    fun ω ↦ ((fun i : Fin N ↦ partitionLabel D hD (X (idx i) ω)),
      directingLabelMeasure D hD (P_tilde ω))
  have hZm : Measurable Z :=
    (Measurable.of_eval fun i ↦ (measurable_partitionLabel hD).comp
      (h.measurable_coord (idx i))).prodMk
      ((measurable_directingLabelMeasure hD).comp hdir.measurable_directing)
  have hpair_m : Measurable fun ω ↦ (Z ω, Y ω) :=
    hZm.prodMk (Measurable.of_eval fun i ↦ h.measurable_coord (idx i))
  have hae_inter := ae_directing_inter_cell_eq_mul_partitionClusterKernel hD
    (h.ae_directing_eq_sum_cond_of_partition hexch hdir hD hRD)
  let μ₁ := P.map (fun ω ↦ (Z ω, Y ω))
  let μ₂ := (P.map Z) ⊗ₘ ((clusterTupleKernel ν hD N).prodMkRight (ProbabilityMeasure ℕ))
  have : IsProbabilityMeasure (P.map Z) := ⟨by simp [Measure.map_apply hZm]⟩
  have : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Measure.map_apply hpair_m]⟩
  have : IsProbabilityMeasure μ₂ := inferInstance
  refine ⟨hpair_m.aemeasurable, Measure.ext_prod fun {S W} hS hW ↦ ?_⟩
  have hrect_pi {B : Fin N → Set 𝕏} (hB : ∀ i, MeasurableSet (B i)) :
      μ₁ (S ×ˢ Set.univ.pi B) = μ₂ (S ×ˢ Set.univ.pi B) := by
    have hBW : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB
    have hcell (ks : Fin N → ℕ) {T : Set (ProbabilityMeasure ℕ)} (hT : MeasurableSet T) :
        μ₁ (({ks} ×ˢ T) ×ˢ Set.univ.pi B) = μ₂ (({ks} ×ˢ T) ×ˢ Set.univ.pi B) := by
      have hrectZ : MeasurableSet ({ks} ×ˢ T : Set ((Fin N → ℕ) × ProbabilityMeasure ℕ)) :=
        (measurableSet_singleton ks).prod hT
      have hξ_iff (ω : Ω) : (fun i : Fin N ↦ partitionLabel D hD (X (idx i) ω)) = ks ↔
          ∀ i : Fin N, X (idx i) ω ∈ D (ks i) := by simp [funext_iff]
      dsimp only [μ₁, μ₂]
      rw [Measure.map_apply hpair_m (hrectZ.prod hBW), Measure.compProd_apply_prod hrectZ hBW,
        setLIntegral_congr_fun
          (g := fun _ ↦ ∏ i : Fin N, partitionClusterKernel ν hD (ks i) (B i)) hrectZ
          (fun z hz ↦ by rw [Kernel.prodMkRight_apply', hz.1, clusterTupleKernel_apply,
            Measure.pi_pi]),
        setLIntegral_const, mul_comm, Measure.map_apply hZm hrectZ,
        show (fun ω ↦ (Z ω, Y ω)) ⁻¹' (({ks} ×ˢ T) ×ˢ Set.univ.pi B) =
          ((fun ω ↦ directingLabelMeasure D hD (P_tilde ω)) ⁻¹' T) ∩
            ⋂ i : Fin N, X (idx i) ⁻¹' (D (ks i) ∩ B i) by
          ext ω; simp [Z, Y, hξ_iff, forall_and]; tauto,
        show Z ⁻¹' ({ks} ×ˢ T) = ((fun ω ↦ directingLabelMeasure D hD (P_tilde ω)) ⁻¹' T) ∩
            ⋂ i : Fin N, X (idx i) ⁻¹' D (ks i) by ext ω; simp [Z, hξ_iff, and_comm],
        measure_directingLabel_inter_block h.measurable_coord hdir hD hidx hT
          (fun i ↦ (hD.measurableSet (ks i)).inter (hB i)),
        measure_directingLabel_inter_block h.measurable_coord hdir hD hidx hT
          (fun i ↦ hD.measurableSet (ks i))]
      have hae_prod :
          (fun ω ↦ ∏ i : Fin N, (P_tilde ω : Measure 𝕏) (D (ks i) ∩ B i)) =ᵐ[P.restrict
            ((fun ω ↦ directingLabelMeasure D hD (P_tilde ω)) ⁻¹' T)]
          fun ω ↦ (∏ i : Fin N, (P_tilde ω : Measure 𝕏) (D (ks i))) *
            (∏ i : Fin N, partitionClusterKernel ν hD (ks i) (B i)) :=
        ae_restrict_of_ae <| hae_inter.mono fun ω hω ↦ by
          dsimp only
          rw [Finset.prod_congr rfl fun i _ ↦ hω (ks i) (hB i), Finset.prod_mul_distrib]
      have hm_prod_D : Measurable fun a : Ω ↦ ∏ i : Fin N, (P_tilde a : Measure 𝕏) (D (ks i)) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (Measure.measurable_coe (hD.measurableSet (ks i))).comp
            (measurable_subtype_coe.comp hdir.measurable_directing)
      rw [lintegral_congr_ae hae_prod, lintegral_mul_const _ hm_prod_D]
    let Sks (ks : Fin N → ℕ) : Set (ProbabilityMeasure ℕ) := Prod.mk ks ⁻¹' S
    have hSks (ks : Fin N → ℕ) : MeasurableSet (Sks ks) := measurable_prodMk_left hS
    have hdisj :
        Pairwise (Disjoint on fun ks : Fin N → ℕ ↦ (({ks} ×ˢ Sks ks) ×ˢ Set.univ.pi B)) :=
      fun u v huv ↦ Set.disjoint_left.mpr fun ⟨⟨_, _⟩, _⟩ h1 h2 ↦ huv (h1.1.1.symm.trans h2.1.1)
    have hm_SW (ks : Fin N → ℕ) : MeasurableSet (({ks} ×ˢ Sks ks) ×ˢ Set.univ.pi B) :=
      ((measurableSet_singleton ks).prod (hSks ks)).prod hBW
    rw [show S ×ˢ Set.univ.pi B = ⋃ ks : Fin N → ℕ, (({ks} ×ˢ Sks ks) ×ˢ Set.univ.pi B) by
        ext ⟨⟨ks, Q⟩, ys⟩; simp [Sks],
      measure_iUnion hdisj hm_SW, measure_iUnion hdisj hm_SW]
    exact tsum_congr fun ks ↦ hcell ks (hSks ks)
  let ν₁ : Measure (Fin N → 𝕏) := (μ₁.restrict (S ×ˢ Set.univ)).map Prod.snd
  let ν₂ : Measure (Fin N → 𝕏) := (μ₂.restrict (S ×ˢ Set.univ)).map Prod.snd
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ _
  have hν_apply (μ : Measure (((Fin N → ℕ) × ProbabilityMeasure ℕ) × (Fin N → 𝕏)))
      {U : Set (Fin N → 𝕏)} (hU : MeasurableSet U) :
      ((μ.restrict (S ×ˢ Set.univ)).map Prod.snd) U = μ (S ×ˢ U) := by
    rw [Measure.map_apply measurable_snd hU, Measure.restrict_apply (measurable_snd hU)]
    congr 1; ext ⟨z, ys⟩; simp [and_comm]
  have hν_eq : ν₁ = ν₂ := ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi
    (fun _ ⟨B, hB, hU⟩ ↦ by
      subst hU; rw [hν_apply μ₁ (MeasurableSet.univ_pi fun i ↦ hB i trivial),
        hν_apply μ₂ (MeasurableSet.univ_pi fun i ↦ hB i trivial)]
      exact hrect_pi fun i ↦ hB i trivial)
    (by rw [hν_apply μ₁ .univ, hν_apply μ₂ .univ,
          show (Set.univ : Set (Fin N → 𝕏)) = Set.univ.pi fun _ ↦ Set.univ by simp]
        exact hrect_pi fun _ ↦ .univ)
  have hW_eq := congrArg (· W) hν_eq
  rwa [hν_apply μ₁ hW, hν_apply μ₂ hW] at hW_eq

/-- **Finite-horizon conditionally independent emission law in the DP cluster mixture model**:
$(X_0, \dots, X_{N-1}) \mid ((\xi_0, \dots, \xi_{N-1}), \tilde{P}^*)$ follows
`(clusterTupleKernel ν hD N).prodMkRight _`. -/
theorem IsMVPS.hasCondDistrib_prefixTuple_given_partitionLabel_and_directing
    [StandardBorelSpace 𝕏] {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    {R : Kernel 𝕏 𝕏} (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) (N : ℕ) :
    HasCondDistrib (prefixTuple X N)
      (fun ω ↦ (prefixTuple (fun n ω' ↦ partitionLabel D hD (X n ω')) N ω,
        directingLabelMeasure D hD (P_tilde ω)))
      ((clusterTupleKernel ν hD N).prodMkRight (ProbabilityMeasure ℕ)) P := by
  simp_rw [prefixTuple_def]
  exact hasCondDistrib_block_given_partitionLabel_and_directing
    h hexch hdir hD hRD Fin.val_injective

/-- **Single-coordinate emission conditional distribution in the DP cluster mixture model**:
$X_n \mid (\xi_n, \tilde{P}^*) \sim \nu(\cdot \mid D_{\xi_n})$ for every $n \in \mathbb{N}$. -/
theorem IsMVPS.hasCondDistrib_coord_given_partitionLabel_and_directing [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    {D : ℕ → Set 𝕏} (hD : IsCountableMeasurablePartition D)
    (hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) (n : ℕ) :
    HasCondDistrib (X n)
      (fun ω ↦ (partitionLabel D hD (X n ω), directingLabelMeasure D hD (P_tilde ω)))
      ((partitionClusterKernel ν hD).prodMkRight (ProbabilityMeasure ℕ)) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  let e : ((Fin 1 → ℕ) × ProbabilityMeasure ℕ) ≃ᵐ (ℕ × ProbabilityMeasure ℕ) :=
    (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℕ).prodCongr (.refl _)
  have h1 := ((hasCondDistrib_block_given_partitionLabel_and_directing h hexch hdir hD hRD
    (idx := fun _ : Fin 1 ↦ n) (Function.injective_of_subsingleton _)).comp_left
    (measurable_pi_apply (0 : Fin 1))).measurableEquiv_comp_right e
  have hκ_eq :
      (((clusterTupleKernel ν hD 1).prodMkRight (ProbabilityMeasure ℕ)).map
        (Function.eval (0 : Fin 1))).comap e.symm e.symm.measurable =
        (partitionClusterKernel ν hD).prodMkRight (ProbabilityMeasure ℕ) := by
    ext ⟨k, Q⟩ B hB
    rw [Kernel.comap_apply, Kernel.map_apply _ (measurable_pi_apply 0),
      Kernel.prodMkRight_apply, clusterTupleKernel_apply, Kernel.prodMkRight_apply]
    exact congrArg (· B)
      (measurePreserving_eval (fun _ : Fin 1 ↦ partitionClusterKernel ν hD k) 0).map_eq
  rwa [hκ_eq] at h1

/-- **Existence of the Dirichlet process mixture representation under absolute continuity**:
every balanced exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ ($R_x(\mathbb{X}) = m > 0$ for
$\nu$-a.e. $x$) with $R_x \ll \nu$ ($\nu$-a.e.) admits a countable measurable partition $D$
realizing all three levels of the Dirichlet process mixture model. -/
theorem IsMVPS.exists_dirichletProcessMixture_of_ae_absolutelyContinuous [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde)
    (hac : ∀ᵐ x ∂ν, R x ≪ ν) :
    ∃ (D : ℕ → Set 𝕏) (hD : IsCountableMeasurablePartition D),
      (∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x) ∧
      IsDirichletProcess P (fun ω ↦ (directingLabelMeasure D hD (P_tilde ω) : Measure ℕ))
        (ENNReal.ofReal (θ / m) • ν.map (partitionLabel D hD)) ∧
      ConditionallyIIDWith P (fun n ω ↦ partitionLabel D hD (X n ω))
        (fun ω ↦ directingLabelMeasure D hD (P_tilde ω)) ∧
      IsMVPS P (fun n ω ↦ partitionLabel D hD (X n ω))
        (θ / m) (ν.map (partitionLabel D hD)) Kernel.id ∧
      (∀ n : ℕ, HasCondDistrib (X n)
        (fun ω ↦ (partitionLabel D hD (X n ω), directingLabelMeasure D hD (P_tilde ω)))
        ((partitionClusterKernel ν hD).prodMkRight (ProbabilityMeasure ℕ)) P) ∧
      (∀ N : ℕ, HasCondDistrib (prefixTuple X N)
        (fun ω ↦ (prefixTuple (fun n ω' ↦ partitionLabel D hD (X n ω')) N ω,
          directingLabelMeasure D hD (P_tilde ω)))
        ((clusterTupleKernel ν hD N).prodMkRight (ProbabilityMeasure ℕ)) P) := by
  obtain ⟨D, hD, hRD, _⟩ :=
    h.exists_partition_of_exchangeable_of_ae_absolutelyContinuous hexch hac
  have hDP : IsDirichletProcess P (fun ω ↦ (directingLabelMeasure D hD (P_tilde ω) : Measure ℕ))
      (ENNReal.ofReal (θ / m) • ν.map (partitionLabel D hD)) := by
    simpa only [coe_directingLabelMeasure] using
      h.isDirichletProcess_map_partitionLabel_directing hexch hm_pos hm hdir hD hRD
  exact ⟨D, hD, hRD, hDP, h.conditionallyIIDWith_partitionLabel hdir hD,
    h.isMVPS_partitionLabel_polya hexch hm_pos hm hD hRD,
    h.hasCondDistrib_coord_given_partitionLabel_and_directing hexch hdir hD hRD,
    h.hasCondDistrib_prefixTuple_given_partitionLabel_and_directing hexch hdir hD hRD⟩

/-! ### 4. Concrete Diffuse Continuous-Space Non-Vacuity Witness on $\mathbb{R}$ -/

/-- Two-cell partition of $\mathbb{R}$ into $(-\infty, 0)$, $[0, \infty)$, and empty tail cells. -/
def realHalfLinePartition : ℕ → Set ℝ
  | 0 => Set.Iio 0 | 1 => Set.Ici 0 | _ + 2 => ∅

/-- Zero-th cell of `realHalfLinePartition`. -/
@[simp] lemma realHalfLinePartition_zero : realHalfLinePartition 0 = Set.Iio 0 := by rfl

/-- First cell of `realHalfLinePartition`. -/
@[simp] lemma realHalfLinePartition_one : realHalfLinePartition 1 = Set.Ici 0 := by rfl

/-- Tail cells of `realHalfLinePartition`. -/
@[simp] lemma realHalfLinePartition_add_two (k : ℕ) :
    realHalfLinePartition (k + 2) = ∅ := by rfl

/-- `realHalfLinePartition` is a countable measurable partition of $\mathbb{R}$. -/
theorem isCountableMeasurablePartition_realHalfLinePartition :
    IsCountableMeasurablePartition realHalfLinePartition := by
  rw [isCountableMeasurablePartition_iff]
  refine ⟨fun | 0 => measurableSet_Iio | 1 => measurableSet_Ici | _ + 2 => .empty, ?_, ?_⟩
  · intro i j hij; match i, j with
    | 0, 0 | 1, 1 => exact (hij rfl).elim
    | 0, 1 => exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2
    | 1, 0 => exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1
    | _ + 2, _ => exact empty_disjoint _
    | _, _ + 2 => exact disjoint_empty _
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    exact if hx : x < 0 then ⟨0, hx⟩ else ⟨1, not_lt.mp hx⟩

private lemma gaussianReal_std_real_halfLine :
    (gaussianReal 0 1).real (Set.Iio 0) = 1 / 2 ∧ (gaussianReal 0 1).real (Set.Ici 0) = 1 / 2 := by
  let ν : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  have hIio : ν.real (Set.Iio 0) = ν.real (Set.Ioi 0) := by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Iio 0))
      (show ν.map (fun x : ℝ ↦ -x) = ν by simpa [ν] using gaussianReal_map_neg (μ := 0) (v := 1))
    rw [map_measureReal_apply measurable_neg measurableSet_Iio,
      show (fun x : ℝ ↦ -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 by ext x; simp] at h1
    exact h1.symm
  have hIci : ν.real (Set.Ici 0) = ν.real (Set.Ioi 0) := by
    rw [show Set.Ici (0 : ℝ) = ({0} : Set ℝ) ∪ Set.Ioi 0 by ext x; simp [le_iff_eq_or_lt],
      measureReal_union (Set.disjoint_singleton_left.mpr (lt_irrefl 0)) measurableSet_Ioi,
      show ν.real ({0} : Set ℝ) = 0 by simp [measureReal_def, measure_singleton], zero_add]
  have hsum : ν.real (Set.Iio 0) + ν.real (Set.Ici 0) = 1 := by
    rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2)
      measurableSet_Ici, Set.Iio_union_Ici, probReal_univ]
  constructor <;> linarith

/-- **Intended-domain non-vacuity check on $(\mathbb{R}, \mathcal{N}(0, 1))$**:
`mvpsTrajLaw 2 ν R` realizes a diffuse, exchangeable, non-i.i.d. $\mathrm{MVPS}$ with $R_x \ll \nu$
satisfying the cluster-mixture directing identity, $\mathrm{Dirichlet}(1, 1)$ marginal law, and
hierarchical Dirichlet process mixture model. -/
theorem exists_gaussian_twoCluster_mvps_dirichletProcessMixture :
    let ν : Measure ℝ := gaussianReal 0 1
    let D := realHalfLinePartition
    let hD := isCountableMeasurablePartition_realHalfLinePartition
    ∃ (R : Kernel ℝ ℝ) (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ)
      (P_tilde : (ℕ → ℝ) → ProbabilityMeasure ℝ),
      NullSingletonClass ν ∧ IsMVPS P X 2 ν R ∧ Exchangeable P X ∧ ¬ iIndepFun X P ∧
      (∀ x : ℝ, (R x).real Set.univ = 1 ∧ R x ≪ ν ∧ R x = partitionCondMeasure ν D x) ∧
      ConditionallyIIDWith P X P_tilde ∧
      (∀ᵐ ω ∂P, (P_tilde ω : Measure ℝ) =
        Measure.sum fun k ↦ (P_tilde ω : Measure ℝ) (D k) • ProbabilityTheory.cond ν (D k)) ∧
      HasLaw
        (fun ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
          (Fin.snoc (fun _ : Fin 1 ↦ (P_tilde ω : Measure ℝ).real (Set.Iio 0))
            ((P_tilde ω : Measure ℝ).real (Set.Ici 0))))
        (dirichletMeasure ![1, 1]) P ∧
      IsDirichletProcess P (fun ω ↦ (directingLabelMeasure D hD (P_tilde ω) : Measure ℕ))
        (ENNReal.ofReal 2 • ν.map (partitionLabel D hD)) ∧
      (∀ N : ℕ, HasCondDistrib (prefixTuple X N)
        (fun ω ↦ (prefixTuple (fun n ω' ↦ partitionLabel D hD (X n ω')) N ω,
          directingLabelMeasure D hD (P_tilde ω)))
        ((clusterTupleKernel ν hD N).prodMkRight (ProbabilityMeasure ℕ)) P) := by
  let ν : Measure ℝ := gaussianReal 0 1
  let D := realHalfLinePartition
  let hD := isCountableMeasurablePartition_realHalfLinePartition
  have hdiff : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  have ⟨hIio_half, hIci_half⟩ : ν.real (Set.Iio 0) = 1 / 2 ∧ ν.real (Set.Ici 0) = 1 / 2 :=
    gaussianReal_std_real_halfLine
  have hne {s : Set ℝ} (hs : 0 < ν.real s) : ν s ≠ 0 :=
    fun h0 ↦ by simp [measureReal_def, h0] at hs
  have hν_D0_ne : ν (D 0) ≠ 0 := hne (by change 0 < ν.real (Set.Iio 0); linarith)
  have hν_D1_ne : ν (D 1) ≠ 0 := hne (by change 0 < ν.real (Set.Ici 0); linarith)
  let R : Kernel ℝ ℝ :=
    (partitionClusterKernel ν hD).comap (partitionLabel D hD) (measurable_partitionLabel hD)
  have hR_eval (x : ℝ) : R x = partitionCondMeasure ν D x ∧ R x ≪ ν := by
    dsimp only [R]; rw [Kernel.comap_apply]
    by_cases hx : x < 0
    · have hx0 : x ∈ D 0 := hx
      rw [(partitionLabel_eq_iff_mem hD x 0).mpr hx0,
        partitionClusterKernel_of_ne_zero ν hD hν_D0_ne, partitionCondMeasure_of_mem ν hD hx0]
      exact ⟨rfl, ProbabilityTheory.cond_absolutelyContinuous⟩
    · have hx1 : x ∈ D 1 := not_lt.mp hx
      rw [(partitionLabel_eq_iff_mem hD x 1).mpr hx1,
        partitionClusterKernel_of_ne_zero ν hD hν_D1_ne, partitionCondMeasure_of_mem ν hD hx1]
      exact ⟨rfl, ProbabilityTheory.cond_absolutelyContinuous⟩
  let P : Measure (ℕ → ℝ) := mvpsTrajLaw 2 ν R
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hMVPS : IsMVPS P X 2 ν R :=
    isMVPS_mvpsTrajLaw (by norm_num : (0 : ℝ) < 2) ν (isReplacementKernel_of_isMarkovKernel R)
  have : IsProbabilityMeasure P := hMVPS.isProbabilityMeasure_P
  have hRD : ∀ᵐ x ∂ν, normalizeKernel R x = partitionCondMeasure ν D x :=
    Eventually.of_forall fun x ↦ by rw [normalizeKernel_eq_self, (hR_eval x).1]
  have hm_one : ∀ᵐ x ∂ν, (R x).real Set.univ = 1 := Eventually.of_forall fun _ ↦ probReal_univ
  have hexch : Exchangeable P X :=
    hMVPS.exchangeable_of_isBalanced_of_partition
      (isBalancedKernel_iff.mpr ⟨1, one_pos, hm_one⟩) hD hRD
  have hnot_iid : ¬ iIndepFun X P := fun hind ↦ by
    have hae_nu : ∀ᵐ x ∂ν, normalizeKernel R x = ν := hMVPS.iIndepFun_and_identDistrib_iff.mp
      ⟨hind, fun i j ↦ ⟨(hMVPS.measurable_coord i).aemeasurable,
        (hMVPS.measurable_coord j).aemeasurable,
        (hMVPS.map_coord_eq_of_exchangeable hexch i).trans
          (hMVPS.map_coord_eq_of_exchangeable hexch j).symm⟩⟩
    obtain ⟨x₀, hx₀, hx₀_eq⟩ : ∃ x < (0 : ℝ), normalizeKernel R x = ν := by
      by_contra! hall
      exact hν_D0_ne (measure_mono_null (fun x (hx : x < 0) ↦ hall x hx) (ae_iff.mp hae_nu))
    rw [normalizeKernel_eq_self, (hR_eval x₀).1,
      partitionCondMeasure_of_mem ν hD (show x₀ ∈ D 0 from hx₀)] at hx₀_eq
    have h0_Ici := congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Ici 0)) hx₀_eq
    rw [measureReal_def, ProbabilityTheory.cond_apply (hD.measurableSet 0),
      Set.disjoint_iff_inter_eq_empty.mp
        (Set.disjoint_left.mpr fun _ (h1 : _ < 0) (h2 : 0 ≤ _) ↦ not_le_of_gt h1 h2),
      measure_empty, mul_zero, ENNReal.toReal_zero, hIci_half] at h0_Ici
    norm_num at h0_Ici
  obtain ⟨P_tilde, hdir⟩ :=
    (deFinetti (fun n ↦ (hMVPS.measurable_coord n).aemeasurable) hexch).exists_directing
  have hcompl_eq : (⋂ _ : Fin 1, (Set.Iio (0 : ℝ))ᶜ) = Set.Ici (0 : ℝ) := by ext x; simp
  have hlaw_snoc := hMVPS.hasLaw_directing_partition_fin_snoc_dirichletMeasure
    hexch one_pos hm_one hdir hD hRD (k := fun _ : Fin 1 ↦ 0)
    (Function.injective_of_subsingleton _)
    (fun _ ↦ by change 0 < ν.real (Set.Iio 0); linarith)
    (by change 0 < ν.real (⋂ _ : Fin 1, (Set.Iio (0 : ℝ))ᶜ); rw [hcompl_eq]; linarith)
  have hparam_eq :
      Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ (2 / 1 : ℝ) * ν.real (Set.Iio 0))
        ((2 / 1 : ℝ) * ν.real (Set.Ici 0)) = ![1, 1] := by
    ext i; fin_cases i
    · change (2 / 1 : ℝ) * ν.real (Set.Iio 0) = 1; rw [hIio_half]; norm_num
    · change Fin.snoc (α := fun _ ↦ ℝ) _ _ (Fin.last 1) = 1
      rw [Fin.snoc_last, hIci_half]; norm_num
  have hD0_eq : realHalfLinePartition 0 = Set.Iio (0 : ℝ) := rfl
  have hlaw_dir : HasLaw
      (fun ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (Fin.snoc (fun _ : Fin 1 ↦ (P_tilde ω : Measure ℝ).real (Set.Iio 0))
          ((P_tilde ω : Measure ℝ).real (Set.Ici 0))))
      (dirichletMeasure ![1, 1]) P := by
    rw [hD0_eq, hcompl_eq, hparam_eq] at hlaw_snoc; exact hlaw_snoc
  have hDP_star :
      IsDirichletProcess P (fun ω ↦ (directingLabelMeasure D hD (P_tilde ω) : Measure ℕ))
        (ENNReal.ofReal 2 • ν.map (partitionLabel D hD)) := by
    simpa only [coe_directingLabelMeasure, div_one] using
      hMVPS.isDirichletProcess_map_partitionLabel_directing hexch one_pos hm_one hdir hD hRD
  exact ⟨R, P, X, P_tilde, hdiff, hMVPS, hexch, hnot_iid,
    fun x ↦ ⟨probReal_univ, (hR_eval x).2, (hR_eval x).1⟩,
    hdir, hMVPS.ae_directing_eq_sum_cond_of_partition hexch hdir hD hRD, hlaw_dir, hDP_star,
    hMVPS.hasCondDistrib_prefixTuple_given_partitionLabel_and_directing hexch hdir hD hRD⟩

end Papers.arxiv_2305_10083
