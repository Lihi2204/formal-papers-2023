module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cholaquidis, Leonardo Moreno, and Beatriz Pateiro-López, "On standardness: estimation of
the standardness constant and decidability aspects" (earlier version: "On standardness and the
non-estimability of certain functionals of a set"), arXiv:2306.16295,
https://arxiv.org/abs/2306.16295. Original paper copyright (c) 2023-2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_16295/README.md. -/

public import Papers.arxiv_2306_16295.TVMetricBaire

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Nowhere Continuity and Non-Estimability of Support Regularity and Standardness

Formalization of Theorem 4 (`thstnoesti`, Section 6 and Appendix B) of Cholaquidis, Moreno, and
Pateiro-López, *On standardness: estimation of the standardness constant and decidability aspects*
(`arXiv:2306.16295`, `arxiv_13_09_24.tex`):

- Nowhere continuity in total variation and consequent non-estimability (in probability and almost
  surely) of the regular-closed support indicator $\beta(\nu)$ and support-standardness indicator
  $\gamma(\nu)$ in $\mathbb{R}^d$ ($d \ge 1$).
- One-dimensional segment witness (`isProbabilityMeasure_restrict_Icc_dim_one` and
  `regularClosedFunctional_and_standardnessFunctional_uniform_Icc_dim_one`) documenting why the
  segment perturbation in Appendix B requires replacement in dimension $d = 1$.

## Main declarations

- `Papers.arxiv_2306_16295.not_continuousAt_regularClosedFunctional`,
  `Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_regularClosedFunctional`,
  `Papers.arxiv_2306_16295.not_isASConsistentlyEstimableOn_regularClosedFunctional`.
- `Papers.arxiv_2306_16295.not_continuousAt_standardnessFunctional`,
  `Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_standardnessFunctional`,
  `Papers.arxiv_2306_16295.not_isASConsistentlyEstimableOn_standardnessFunctional`.
- `Papers.arxiv_2306_16295.isProbabilityMeasure_restrict_Icc_dim_one`,
  `regularClosedFunctional_and_standardnessFunctional_uniform_Icc_dim_one`.

## Source correspondence

From `arxiv_13_09_24.tex` (Section 6, lines 581–585, and Appendix B,
lines 797–813):
- `thstnoesti` (lines 581–582 & 797–812):
  `Papers.arxiv_2306_16295.not_continuousAt_regularClosedFunctional`,
  `Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_regularClosedFunctional`,
  `Papers.arxiv_2306_16295.not_isASConsistentlyEstimableOn_regularClosedFunctional`,
  `Papers.arxiv_2306_16295.not_continuousAt_standardnessFunctional`,
  `Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_standardnessFunctional`,
  `Papers.arxiv_2306_16295.not_isASConsistentlyEstimableOn_standardnessFunctional`.

## Formalization Notes

In the proof of `thstnoesti` (lines 800 & 811 of `arXiv:2306.16295v2`), replacing mass on a small
ball by a uniform distribution on a line segment yields $\beta = 0$ and $\gamma = 0$ only for
$d \ge 2$; in dimension $d = 1$ a nondegenerate segment is a closed ball with $\beta = 1$ and
$\gamma = 1$ (`regularClosedFunctional_and_standardnessFunctional_uniform_Icc_dim_one`).
Replacing the segment by an isolated point mass for $\beta$ and by a geometrically weighted
convergent atomic sequence for $\gamma$ establishes nowhere total-variation continuity for all
$d \ge 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16295

open EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Nowhere Continuity and Non-Estimability of $\beta$ and $\gamma$ -/

section RegularClosedAndStandardNonEstimable

private def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}

private lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have heq : unitCube d =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm ''
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitCube, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩ i; exact hy i⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous

private def cubeCyl (d : ℕ) [NeZero d] (F : Set ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  unitCube d ∩ {x | x.ofLp 0 ∈ F}

private lemma measurableSet_cubeCyl {d : ℕ} [NeZero d] {F : Set ℝ} (hF : MeasurableSet F) :
    MeasurableSet (cubeCyl d F) :=
  (isCompact_unitCube d).isClosed.measurableSet.inter
    ((PiLp.continuous_apply 2 _ 0).measurable hF)

private lemma volume_cubeCyl {d : ℕ} [NeZero d] {F : Set ℝ} (hFm : MeasurableSet F)
    (hFsub : F ⊆ Set.Icc (0 : ℝ) 1) :
    volume (cubeCyl d F) = volume F := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).map_eq,
    Measure.map_apply (PiLp.volume_preserving_toLp (Fin d)).measurable
      (measurableSet_cubeCyl hFm)]
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' cubeCyl d F =
      Set.univ.pi (fun i : Fin d ↦ if i = 0 then F else Set.Icc (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_preimage, cubeCyl, unitCube, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_univ_pi]
    refine ⟨fun ⟨hy1, hy0⟩ i ↦ ?_, fun hy ↦ ⟨fun i ↦ ?_, by simpa using hy 0⟩⟩
    · split_ifs with hi
      · exact hi ▸ hy0
      · exact hy1 i
    · by_cases hi : i = 0
      · subst hi; exact hFsub (by simpa using hy 0)
      · simpa [hi] using hy i
  rw [hpre, volume_pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin d))]
  have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin d),
      volume (if i = 0 then F else Set.Icc (0 : ℝ) 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [Finset.ne_of_mem_erase hi, Real.volume_Icc]
  simp [hrest]

private def stdBasisZero (d : ℕ) [NeZero d] : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single 0 1

private lemma norm_stdBasisZero (d : ℕ) [NeZero d] : ‖stdBasisZero d‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 0

private lemma tsum_inv_two_pow_succ_eq_one : ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm
  rw [hsub]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

private def surgicalMeasure {X : Type*} [MeasurableSpace X] (ν : Measure X) (B : Set X)
    (η : ℝ) (μ : Measure X) : Measure X :=
  ENNReal.ofReal (1 - η) • ν.restrict Bᶜ +
    ENNReal.ofReal (ν.real B + η * (1 - ν.real B)) • μ

private lemma measureReal_le_one_of_prob {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (B : Set X) : ν.real B ≤ 1 := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

private lemma surgicalWeight_pos {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (B : Set X) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    0 < ν.real B + η * (1 - ν.real B) := by
  have h0 : 0 ≤ ν.real B := measureReal_nonneg
  have h1 : ν.real B ≤ 1 := measureReal_le_one_of_prob ν B
  nlinarith

private lemma isProbabilityMeasure_surgicalMeasure {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {B : Set X} (hB : MeasurableSet B)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (surgicalMeasure ν B η μ) := by
  refine ⟨?_⟩
  have hw0 : 0 ≤ ν.real B + η * (1 - ν.real B) := (surgicalWeight_pos ν B hη0 hη1).le
  rw [surgicalMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, measure_univ, mul_one,
    ← ofReal_measureReal (measure_ne_top ν Bᶜ), measureReal_compl hB, probReal_univ,
    ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (mul_nonneg (by linarith)
      (sub_nonneg.mpr (measureReal_le_one_of_prob ν B))) hw0]
  have hsum : (1 - η) * (1 - ν.real B) + (ν.real B + η * (1 - ν.real B)) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

private lemma tvDist_surgicalMeasure_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {B : Set X} (hB : MeasurableSet B)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (μ : Measure X) [IsProbabilityMeasure μ] :
    tvDist (surgicalMeasure ν B η μ) ν ≤ 2 * (ν.real B + η) := by
  let ξ := surgicalMeasure ν B η μ
  have _ : IsProbabilityMeasure ξ := isProbabilityMeasure_surgicalMeasure ν hB hη0 hη1 μ
  have hetv : etvDist ξ ν ≤ 2 * ENNReal.ofReal (ν.real B + η) := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
    dsimp [ξ, surgicalMeasure]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply hA]
    have h1 : ENNReal.ofReal (1 - η) * ν (A ∩ Bᶜ) ≤ ν A :=
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr (by linarith)) zero_le).trans
        (by rw [one_mul]; exact measure_mono Set.inter_subset_left)
    have h2 : ENNReal.ofReal (ν.real B + η * (1 - ν.real B)) * μ A ≤
        ENNReal.ofReal (ν.real B + η) := by
      have hw_le : ν.real B + η * (1 - ν.real B) ≤ ν.real B + η := by
        nlinarith [measureReal_nonneg (μ := ν) (s := B)]
      calc ENNReal.ofReal (ν.real B + η * (1 - ν.real B)) * μ A
          ≤ ENNReal.ofReal (ν.real B + η) * 1 :=
            mul_le_mul (ENNReal.ofReal_le_ofReal hw_le) prob_le_one zero_le zero_le
        _ = ENNReal.ofReal (ν.real B + η) := mul_one _
    exact add_le_add h1 h2
  have hfin : 2 * ENNReal.ofReal (ν.real B + η) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  have htr := ENNReal.toReal_mono hfin hetv
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (add_nonneg measureReal_nonneg hη0.le), ← tvDist] at htr

private lemma support_surgicalMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (B : Set X)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (μ : Measure X) :
    (surgicalMeasure ν B η μ).support = (ν.restrict Bᶜ).support ∪ μ.support := by
  have hc1 : ENNReal.ofReal (1 - η) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hc2 : ENNReal.ofReal (ν.real B + η * (1 - ν.real B)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (surgicalWeight_pos ν B hη0 hη1)).ne'
  rw [surgicalMeasure, Measure.support_add, Measure.support_smul_measure _ _ hc1,
    Measure.support_smul_measure _ _ hc2]

private lemma exists_ball_measureReal_lt {d : ℕ} [NeZero d]
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : EuclideanSpace ℝ (Fin d), ∃ r > 0, ν.real (Metric.ball z r) < δ := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  let pt : ℕ → E := fun k ↦ (k : ℝ) • stdBasisZero d
  have hpt_inj : Function.Injective pt := fun k₁ k₂ h ↦ by
    have hsub : ((k₁ : ℝ) - (k₂ : ℝ)) • stdBasisZero d = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr h
    have hn := congrArg norm hsub
    rw [norm_smul, norm_stdBasisZero, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero,
      sub_eq_zero] at hn
    exact Nat.cast_injective hn
  have hsum_le : ∑ k ∈ Finset.range N, ν.real {pt k} ≤ 1 := by
    have heq : ∑ k ∈ Finset.range N, ν {pt k} = ν (⋃ k ∈ Finset.range N, {pt k}) :=
      (measure_biUnion_finset
        (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr (hpt_inj.ne hne))
        (fun _ _ ↦ isClosed_singleton.measurableSet)).symm
    have hle_enn : ∑ k ∈ Finset.range N, ν {pt k} ≤ 1 :=
      heq.trans_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle_enn
    rwa [ENNReal.toReal_one, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ν _] at htr
  have hex_k : ∃ k ∈ Finset.range N, ν.real {pt k} < δ / 2 := by
    by_contra! hall
    have hgt : 1 < (N : ℝ) * (δ / 2) := by
      have := (div_lt_iff₀ hδ).mp hN; linarith
    have hge : (N : ℝ) * (δ / 2) ≤ ∑ k ∈ Finset.range N, ν.real {pt k} := by
      simpa using Finset.sum_le_sum hall
    linarith
  obtain ⟨k₀, _, hk₀⟩ := hex_k
  let z := pt k₀
  let Bn : ℕ → Set E := fun n ↦ Metric.ball z (1 / ((n : ℝ) + 1))
  have hB_anti : Antitone Bn := fun a b hab ↦
    Metric.ball_subset_ball
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1))
  have hB_inter : (⋂ n : ℕ, Bn n) = {z} := by
    ext y
    simp only [Bn, Set.mem_iInter, Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy n ↦ by subst hy; rw [dist_self]; positivity⟩
    by_contra hne
    have hpos : 0 < dist y z := dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / dist y z)
    have hlt := hy n
    have hgt : 1 < dist y z * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hpos).mp hn; nlinarith
    have hle : dist y z * ((n : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hlt
    linarith
  have htend_enn : Tendsto (fun n ↦ ν (Bn n)) atTop (𝓝 (ν {z})) := by
    rw [← hB_inter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
      hB_anti ⟨0, measure_ne_top ν _⟩
  have htend_real : Tendsto (fun n ↦ ν.real (Bn n)) atTop (𝓝 (ν.real {z})) :=
    (ENNReal.continuousAt_toReal (measure_ne_top ν {z})).tendsto.comp htend_enn
  obtain ⟨n, hn⟩ := (htend_real.eventually (gt_mem_nhds hk₀)).exists
  exact ⟨z, 1 / ((n : ℝ) + 1), by positivity, hn.trans (half_lt_self hδ)⟩

private def fullSupportMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun k : ℕ ↦
    ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) •
      ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1)))⁻¹ •
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1)))

private lemma isProbabilityMeasure_fullSupportMeasure (d : ℕ) :
    IsProbabilityMeasure (fullSupportMeasure d) := by
  refine ⟨?_⟩
  rw [fullSupportMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (k : ℕ) :
      (((2 : ℝ≥0∞)⁻¹) ^ (k + 1) •
        ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1)))⁻¹ •
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1))))
        Set.univ = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
    let Bk := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1)
    have hpos : 0 < volume Bk := Metric.measure_ball_pos volume 0 (by positivity)
    have hlt : volume Bk < ⊤ := measure_ball_lt_top
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, ENNReal.inv_mul_cancel hpos.ne' hlt.ne, mul_one]
  simp_rw [hterm]
  exact tsum_inv_two_pow_succ_eq_one

private lemma isOpenPosMeasure_fullSupportMeasure (d : ℕ) :
    (fullSupportMeasure d).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  let Bk := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1)
  have hxB : x ∈ Bk := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hpos_inter : 0 < volume (U ∩ Bk) :=
    (hU.inter Metric.isOpen_ball).measure_pos volume ⟨x, hx, hxB⟩
  have hinv_pos : 0 < (volume Bk)⁻¹ := ENNReal.inv_pos.mpr measure_ball_lt_top.ne
  have hk_pos : 0 < ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * ((volume Bk)⁻¹ * volume (U ∩ Bk)) :=
    ENNReal.mul_pos (pow_ne_zero _ (by simp)) (ENNReal.mul_pos hinv_pos.ne' hpos_inter.ne').ne'
  rw [fullSupportMeasure, Measure.sum_apply _ hU.measurableSet]
  refine (hk_pos.trans_le ?_).ne'
  refine (le_tsum (fun j : ℕ ↦
    (((2 : ℝ≥0∞)⁻¹) ^ (j + 1) •
      ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1)))⁻¹ •
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1)))) U) k).trans_eq'
    ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply hU.measurableSet]

private lemma support_dirac_euclidean {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    (Measure.dirac z).support = {z} := by
  have hm : MeasurableSet {a : EuclideanSpace ℝ (Fin d) | a ∉ ({z} : Set _)} :=
    isClosed_singleton.measurableSet.compl
  have hae : ∀ᵐ x ∂(Measure.dirac z), x ∈ ({z} : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [ae_iff, Measure.dirac_apply' _ hm]
    exact Set.indicator_of_notMem (by simp) _
  have hsub : (Measure.dirac z).support ⊆ {z} :=
    Measure.support_subset_of_isClosed isClosed_singleton hae
  obtain ⟨w, hw⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero (Measure.dirac z))
  have hwz : w = z := hsub hw
  ext y
  exact ⟨fun hy ↦ hsub hy, fun hy ↦ ((Set.mem_singleton_iff.mp hy).trans hwz.symm) ▸ hw⟩

private lemma exists_tvDist_lt_regularClosedFunctional_eq_one {d : ℕ}
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      tvDist (ξ : Measure (EuclideanSpace ℝ (Fin d)))
        (ν : Measure (EuclideanSpace ℝ (Fin d))) < ε ∧ regularClosedFunctional d ξ = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := (ν : Measure E).support
  have hS_ne : S.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero (ν : Measure E))
  let U : Set E := ⋃ x ∈ S, Metric.ball x 1
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hSU : S ⊆ U := fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self zero_lt_one)
  let L := fullSupportMeasure d
  have _ : IsProbabilityMeasure L := isProbabilityMeasure_fullSupportMeasure d
  have _ : L.IsOpenPosMeasure := isOpenPosMeasure_fullSupportMeasure d
  have hLU_pos : 0 < L U := hU_open.measure_pos L (hS_ne.mono hSU)
  have hLU_top : L U ≠ ∞ := measure_ne_top L U
  let μ : Measure E := (L U)⁻¹ • L.restrict U
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ENNReal.inv_mul_cancel hLU_pos.ne' hLU_top]⟩
  have hμ_supp : μ.support = closure U := by
    rw [Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr hLU_top),
      Measure.support_restrict_of_isOpen L hU_open]
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ξm := surgicalMeasure (ν : Measure E) ∅ η μ
  have hξ_prob : IsProbabilityMeasure ξm :=
    isProbabilityMeasure_surgicalMeasure (ν : Measure E) MeasurableSet.empty hη0 hη1 μ
  let ξ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨ξm, hξ_prob⟩
  refine ⟨ξ, ?_, ?_⟩
  · calc tvDist ξm (ν : Measure E)
        ≤ 2 * ((ν : Measure E).real ∅ + η) :=
          tvDist_surgicalMeasure_le (ν : Measure E) MeasurableSet.empty hη0 hη1 μ
      _ = 2 * η := by simp
      _ ≤ 2 * (ε / 4) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two
      _ < ε := by linarith
  · rw [regularClosedFunctional_eq_one_iff]
    change ξm.support = closure (interior ξm.support)
    have hξ_supp : ξm.support = closure U := by
      rw [support_surgicalMeasure (ν : Measure E) ∅ hη0 hη1 μ, Set.compl_empty,
        Measure.restrict_univ, hμ_supp]
      exact Set.union_eq_right.mpr (hSU.trans subset_closure)
    rw [hξ_supp]
    exact le_antisymm (closure_mono (interior_maximal subset_closure hU_open))
      ((closure_mono interior_subset).trans isClosed_closure.closure_eq.subset)

private lemma exists_tvDist_lt_regularClosedFunctional_eq_zero {d : ℕ} [NeZero d]
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      tvDist (ξ : Measure (EuclideanSpace ℝ (Fin d)))
        (ν : Measure (EuclideanSpace ℝ (Fin d))) < ε ∧ regularClosedFunctional d ξ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨z, r, hr, hBr⟩ := exists_ball_measureReal_lt (ν : Measure E) (half_pos (half_pos hε))
  let B := Metric.ball z r
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ξm := surgicalMeasure (ν : Measure E) B η (Measure.dirac z)
  have hξ_prob : IsProbabilityMeasure ξm :=
    isProbabilityMeasure_surgicalMeasure (ν : Measure E)
      Metric.isOpen_ball.measurableSet hη0 hη1 _
  let ξ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨ξm, hξ_prob⟩
  refine ⟨ξ, ?_, ?_⟩
  · calc tvDist ξm (ν : Measure E)
        ≤ 2 * ((ν : Measure E).real B + η) :=
          tvDist_surgicalMeasure_le (ν : Measure E) Metric.isOpen_ball.measurableSet hη0 hη1 _
      _ < 2 * (ε / 2 / 2 + ε / 4) := by
          have := min_le_left (ε / 4) (1 / 2)
          linarith
      _ = ε := by ring
  · classical
    rw [regularClosedFunctional_def]
    split_ifs with hreg
    · exfalso
      change ξm.support = closure (interior ξm.support) at hreg
      have hξ_supp : ξm.support = ((ν : Measure E).restrict Bᶜ).support ∪ {z} := by
        rw [support_surgicalMeasure (ν : Measure E) B hη0 hη1 _, support_dirac_euclidean]
      have hz_supp : z ∈ ξm.support := by rw [hξ_supp]; exact Or.inr rfl
      have hrest_sub : ((ν : Measure E).restrict Bᶜ).support ⊆ Bᶜ :=
        Measure.support_restrict_subset.trans
          (Set.inter_subset_left.trans Metric.isOpen_ball.isClosed_compl.closure_eq.subset)
      have hinter_eq : ξm.support ∩ B = {z} := by
        ext y
        rw [hξ_supp, Set.union_inter_distrib_right]
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
        refine ⟨?_, fun hy ↦ Or.inr ⟨hy, hy.symm ▸ Metric.mem_ball_self hr⟩⟩
        rintro (⟨hy1, hy2⟩ | ⟨hy, _⟩)
        · exact absurd hy2 (hrest_sub hy1)
        · exact hy
      rw [hreg] at hz_supp
      obtain ⟨w, hwB, hwInt⟩ :=
        mem_closure_iff.mp hz_supp B Metric.isOpen_ball (Metric.mem_ball_self hr)
      obtain ⟨δ, hδ, hball_sub⟩ :=
        Metric.isOpen_iff.mp (Metric.isOpen_ball.inter isOpen_interior) w ⟨hwB, hwInt⟩
      have hsub_z : Metric.ball w δ ⊆ {z} := fun y hy ↦ by
        have hy' := hball_sub hy
        exact hinter_eq ▸ ⟨interior_subset hy'.2, hy'.1⟩
      have hw_eq : w = z := Set.mem_singleton_iff.mp (hsub_z (Metric.mem_ball_self hδ))
      let w' : E := w + (δ / 2) • stdBasisZero d
      have hw'_mem : w' ∈ Metric.ball w δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_stdBasisZero,
          mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      have hw'_eq : w' = z := Set.mem_singleton_iff.mp (hsub_z hw'_mem)
      have h0 : (δ / 2) • stdBasisZero d = 0 := by
        have := hw'_eq.trans hw_eq.symm
        simpa [w'] using this
      have hn0 := congrArg norm h0
      rw [norm_smul, norm_stdBasisZero, mul_one, norm_zero, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ)] at hn0
      linarith
    · rfl

private lemma exists_tvDist_lt_standardnessFunctional_eq_zero {d : ℕ} [NeZero d]
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      tvDist (ξ : Measure (EuclideanSpace ℝ (Fin d)))
        (ν : Measure (EuclideanSpace ℝ (Fin d))) < ε ∧ standardnessFunctional d ξ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨z, r, hr, hBr⟩ := exists_ball_measureReal_lt (ν : Measure E) (half_pos (half_pos hε))
  let B := Metric.ball z r
  let zk : ℕ → E := fun k ↦ z + (r / (2 * ((k : ℝ) + 1))) • stdBasisZero d
  let μ : Measure E := Measure.sum fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) • Measure.dirac (zk k)
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact tsum_inv_two_pow_succ_eq_one⟩
  have hz_μ : z ∈ μ.support := by
    rw [Measure.support_eq_forall_isOpen]
    intro U hzU hU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    obtain ⟨k, hk⟩ := exists_nat_gt (r / δ)
    have hzk_B : zk k ∈ U := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_stdBasisZero,
        mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ).mp hk
      nlinarith
    rw [Measure.sum_apply _ hU.measurableSet]
    refine lt_of_lt_of_le
      (ENNReal.pow_pos (ENNReal.inv_pos.mpr (ENNReal.ofNat_ne_top (n := 2))) (k + 1)) ?_
    calc ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)
        = (((2 : ℝ≥0∞)⁻¹) ^ (k + 1) • Measure.dirac (zk k)) U := by
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hzk_B, mul_one]
      _ ≤ ∑' j : ℕ, (((2 : ℝ≥0∞)⁻¹) ^ (j + 1) • Measure.dirac (zk j)) U :=
          le_tsum (fun j : ℕ ↦ (((2 : ℝ≥0∞)⁻¹) ^ (j + 1) • Measure.dirac (zk j)) U) k
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ξm := surgicalMeasure (ν : Measure E) B η μ
  have hξ_prob : IsProbabilityMeasure ξm :=
    isProbabilityMeasure_surgicalMeasure (ν : Measure E)
      Metric.isOpen_ball.measurableSet hη0 hη1 μ
  let ξ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨ξm, hξ_prob⟩
  refine ⟨ξ, ?_, ?_⟩
  · calc tvDist ξm (ν : Measure E)
        ≤ 2 * ((ν : Measure E).real B + η) :=
          tvDist_surgicalMeasure_le (ν : Measure E) Metric.isOpen_ball.measurableSet hη0 hη1 μ
      _ < 2 * (ε / 2 / 2 + ε / 4) := by
          have := min_le_left (ε / 4) (1 / 2)
          linarith
      _ = ε := by ring
  · classical
    rw [standardnessFunctional_def]
    split_ifs with hstd
    · exfalso
      change IsStandardWith ξm.support ξm at hstd
      rw [isStandardWith_iff_measureReal] at hstd
      obtain ⟨_, lam, hlam, δ, hδ, hstd_ineq⟩ := hstd
      have hz_ξ : z ∈ ξm.support := by
        rw [support_surgicalMeasure (ν : Measure E) B hη0 hη1 μ]
        exact Or.inr hz_μ
      let ρ : ℕ → ℝ := fun m ↦ r / (2 * ((m : ℝ) + 1) + 1)
      have hξ_le (m : ℕ) : ξm.real (Metric.closedBall z (ρ m) ∩ ξm.support) ≤
          ((2 : ℝ)⁻¹) ^ (m + 1) := by
        have hρ_pos : 0 < ρ m := by dsimp [ρ]; positivity
        have hρ_lt_r : ρ m < r := div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hsub_B : Metric.closedBall z (ρ m) ⊆ B :=
          Metric.closedBall_subset_ball hρ_lt_r
        have hrest0 : ((ν : Measure E).restrict Bᶜ) (Metric.closedBall z (ρ m)) = 0 := by
          rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
            Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left hsub_B),
            measure_empty]
        let f : ℕ → ℝ≥0∞ := fun k ↦
          (((2 : ℝ≥0∞)⁻¹) ^ (k + 1) • Measure.dirac (zk k)) (Metric.closedBall z (ρ m))
        have hf_zero : ∀ k ∈ Finset.range (m + 1), f k = 0 := fun k hk ↦ by
          have hk_le : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hnot : zk k ∉ Metric.closedBall z (ρ m) := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              norm_stdBasisZero, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity), not_le]
            exact div_lt_div_of_pos_left hr (by positivity) (by linarith)
          dsimp [f]
          rw [smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet,
            Set.indicator_of_notMem hnot, mul_zero]
        have hμ_le : μ (Metric.closedBall z (ρ m)) ≤ ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
          rw [Measure.sum_apply _ Metric.isClosed_closedBall.measurableSet]
          change ∑' k : ℕ, f k ≤ ((2 : ℝ≥0∞)⁻¹) ^ (m + 1)
          rw [((CompleteLattice.summable
            (f := fun k ↦ f (k + (m + 1)))).hasSum.sum_range_add).tsum_eq,
            Finset.sum_eq_zero hf_zero, zero_add]
          calc ∑' k : ℕ, f (k + (m + 1))
              ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
                refine tsum_le_tsum fun k ↦ ?_
                dsimp [f]
                rw [smul_apply, smul_eq_mul, show k + (m + 1) + 1 = (m + 1) + (k + 1) by omega,
                  pow_add]
                exact (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans_eq (mul_one _)
            _ = ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
                rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_succ_eq_one, mul_one]
        have hw_le1 : (ν : Measure E).real B + η * (1 - (ν : Measure E).real B) ≤ 1 := by
          nlinarith [measureReal_le_one_of_prob (ν : Measure E) B]
        have hξ_enn : ξm (Metric.closedBall z (ρ m)) ≤ ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
          dsimp [ξm]
          rw [surgicalMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
            hrest0, mul_zero, zero_add]
          exact (mul_le_mul (ENNReal.ofReal_le_one.mpr hw_le1) hμ_le zero_le
            zero_le).trans_eq (one_mul _)
        have htr := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) hξ_enn
        rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def] at htr
        exact (measureReal_mono Set.inter_subset_left (measure_ne_top _ _)).trans htr
      let c₀ : ℝ := δ * ((r / 3) ^ d * unitBallVol d)
      have hc₀ : 0 < c₀ := mul_pos hδ (mul_pos (pow_pos (by positivity) d) (unitBallVol_pos d))
      have htend0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
        (tendsto_pow_const_div_const_pow_of_one_lt d one_lt_two).comp (tendsto_add_atTop_nat 1)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend0.eventually (gt_mem_nhds hc₀))
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (r / lam)
      let m := max N₁ N₂
      have hρ_lam : ρ m ≤ lam := by
        dsimp [ρ]
        rw [div_le_iff₀ (by positivity)]
        have hN₂_lt : r / lam < (m : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast le_max_right N₁ N₂)
        have := (div_lt_iff₀ hlam).mp hN₂_lt
        nlinarith
      have hlow := hstd_ineq z hz_ξ (ρ m) (by dsimp [ρ]; positivity) hρ_lam
      have hρ_ge : r / (3 * ((m : ℝ) + 1)) ≤ ρ m := by
        dsimp [ρ]
        exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
      have hlow2 : c₀ / (((m + 1 : ℕ) : ℝ) ^ d) ≤ ((2 : ℝ)⁻¹) ^ (m + 1) := by
        have hstep : c₀ / (((m + 1 : ℕ) : ℝ) ^ d) =
            δ * ((r / (3 * ((m : ℝ) + 1))) ^ d * unitBallVol d) := by
          dsimp [c₀]; push_cast; rw [div_pow, div_pow, mul_pow]; ring
        rw [hstep]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hρ_ge d)
            (unitBallVol_pos d).le) hδ.le).trans (hlow.trans (hξ_le m))
      have hmul : c₀ ≤ ((m + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (m + 1) := by
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ d := by positivity
        have h1 := (div_le_iff₀ hm_pos).mp hlow2
        rwa [inv_pow, inv_eq_one_div, one_div_mul_eq_div] at h1
      have hlt : ((m + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (m + 1) < c₀ := hN₁ m (le_max_left N₁ N₂)
      linarith
    · rfl

private lemma exists_tvDist_lt_standardnessFunctional_eq_one {d : ℕ} [NeZero d]
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      tvDist (ξ : Measure (EuclideanSpace ℝ (Fin d)))
        (ν : Measure (EuclideanSpace ℝ (Fin d))) < ε ∧ standardnessFunctional d ξ = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := (ν : Measure E).support
  obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero (ν : Measure E))
  let Cn : ℕ → Set E := fun n ↦ (S ∩ Metric.closedBall (0 : E) n)ᶜ
  have hC_anti : Antitone Cn := fun a b hab ↦
    Set.compl_subset_compl.mpr
      (Set.inter_subset_inter_right S (Metric.closedBall_subset_closedBall (by exact_mod_cast hab)))
  have hC_inter : (⋂ n : ℕ, Cn n) = Sᶜ := by
    ext y
    simp only [Cn, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, not_and]
    refine ⟨fun hy hyS ↦ ?_, fun hy n hyS ↦ False.elim (hy hyS)⟩
    exact hy ⌈‖y‖⌉₊ hyS (by simpa using Nat.le_ceil ‖y‖)
  have htend_enn : Tendsto (fun n ↦ (ν : Measure E) (Cn n)) atTop (𝓝 0) := by
    have h0 : (ν : Measure E) (⋂ n : ℕ, Cn n) = 0 := by
      rw [hC_inter]; exact Measure.measure_compl_support
    rw [← h0]
    exact tendsto_measure_iInter_atTop
      (fun _ ↦ (Measure.isClosed_support.inter
        Metric.isClosed_closedBall).measurableSet.compl.nullMeasurableSet)
      hC_anti ⟨0, measure_ne_top _ _⟩
  have htend_real : Tendsto (fun n ↦ (ν : Measure E).real (Cn n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htend_real.eventually (gt_mem_nhds (half_pos (half_pos hε))))
  let n := max N₀ ⌈‖x₀‖⌉₊
  let K : Set E := S ∩ Metric.closedBall (0 : E) n
  have hK_closed : IsClosed K := Measure.isClosed_support.inter Metric.isClosed_closedBall
  have hx₀K : x₀ ∈ K := ⟨hx₀, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Nat.le_ceil ‖x₀‖).trans (by exact_mod_cast le_max_right N₀ ⌈‖x₀‖⌉₊)⟩
  have hKc_lt : (ν : Measure E).real Kᶜ < ε / 2 / 2 := hN₀ n (le_max_left N₀ ⌈‖x₀‖⌉₊)
  let U₀ : Set E := ⋃ x ∈ K, Metric.ball x 1
  have hU₀_open : IsOpen U₀ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hKU₀ : K ⊆ U₀ := fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self zero_lt_one)
  have hU₀_sub : U₀ ⊆ Metric.ball (0 : E) ((n : ℝ) + 1) := by
    intro y hy
    obtain ⟨x, hxK, hyx⟩ := Set.mem_iUnion₂.mp hy
    rw [Metric.mem_ball, dist_zero_right]
    have hx_le : ‖x‖ ≤ n := by simpa [Metric.mem_closedBall] using hxK.2
    have hyx_lt : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hyx
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - x) x
    linarith
  have hvol_pos : 0 < volume U₀ := hU₀_open.measure_pos volume ⟨x₀, hKU₀ hx₀K⟩
  have hvol_top : volume U₀ ≠ ⊤ := ((measure_mono hU₀_sub).trans_lt measure_ball_lt_top).ne
  let μ : Measure E := (volume U₀)⁻¹ • volume.restrict U₀
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ENNReal.inv_mul_cancel hvol_pos.ne' hvol_top]⟩
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ξm := surgicalMeasure (ν : Measure E) Kᶜ η μ
  have hξ_prob : IsProbabilityMeasure ξm :=
    isProbabilityMeasure_surgicalMeasure (ν : Measure E)
      hK_closed.measurableSet.compl hη0 hη1 μ
  let ξ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨ξm, hξ_prob⟩
  refine ⟨ξ, ?_, ?_⟩
  · calc tvDist ξm (ν : Measure E)
        ≤ 2 * ((ν : Measure E).real Kᶜ + η) :=
          tvDist_surgicalMeasure_le (ν : Measure E) hK_closed.measurableSet.compl hη0 hη1 μ
      _ < 2 * (ε / 2 / 2 + ε / 4) := by
          have := min_le_left (ε / 4) (1 / 2)
          linarith
      _ = ε := by ring
  · rw [standardnessFunctional_eq_one_iff]
    change IsStandardWith ξm.support ξm
    have hμ_supp : μ.support = closure U₀ := by
      rw [Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr hvol_top),
        Measure.support_restrict_of_isOpen volume hU₀_open]
    have hξ_supp : ξm.support = closure U₀ := by
      rw [support_surgicalMeasure (ν : Measure E) Kᶜ hη0 hη1 μ, compl_compl, hμ_supp]
      refine Set.union_eq_right.mpr ?_
      exact Measure.support_restrict_subset.trans
        (Set.inter_subset_left.trans
          (hK_closed.closure_eq.subset.trans (hKU₀.trans subset_closure)))
    rw [hξ_supp, isStandardWith_iff]
    let w : ℝ := (ν : Measure E).real Kᶜ + η * (1 - (ν : Measure E).real Kᶜ)
    have hw_pos : 0 < w := surgicalWeight_pos (ν : Measure E) Kᶜ hη0 hη1
    have hv_real_pos : 0 < volume.real U₀ := ENNReal.toReal_pos hvol_pos.ne' hvol_top
    let δ : ℝ := w * (volume.real U₀)⁻¹ * ((8 : ℝ)⁻¹) ^ d
    refine ⟨isClosed_closure.measurableSet, 1, zero_lt_one, δ, by positivity,
      fun z hz ρ hρ0 hρ1 ↦ ?_⟩
    obtain ⟨y, hyU, hzy⟩ := Metric.mem_closure_iff.mp hz (ρ / 4) (by positivity)
    obtain ⟨x, _, hyx⟩ := Set.mem_iUnion₂.mp hyU
    let c : E := y + (ρ / 4) • (x - y)
    have hsub_ball : Metric.closedBall c (ρ / 8) ⊆ Metric.closedBall z ρ ∩ U₀ := by
      intro u hu
      have huc : ‖u - c‖ ≤ ρ / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hyx_lt : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hyx
      have hyz_lt : ‖y - z‖ < ρ / 4 := by
        rw [norm_sub_rev]; simpa [dist_eq_norm] using hzy
      have hcx : ‖c - x‖ ≤ 1 - ρ / 4 := by
        have heq : c - x = (1 - ρ / 4) • (y - x) := by dsimp [c]; module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        nlinarith
      have hcy : ‖c - y‖ ≤ ρ / 4 := by
        have heq : c - y = (ρ / 4) • (x - y) := by dsimp [c]; abel
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_sub_rev]
        nlinarith
      refine ⟨?_, Set.mem_iUnion₂.mpr ⟨x, ‹x ∈ K›, ?_⟩⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖u - z‖ ≤ ‖u - c‖ + ‖c - y‖ + ‖y - z‖ := by
          calc ‖u - z‖ = ‖(u - c) + (c - y) + (y - z)‖ := by congr 1; abel
            _ ≤ ‖(u - c) + (c - y)‖ + ‖y - z‖ := norm_add_le _ _
            _ ≤ ‖u - c‖ + ‖c - y‖ + ‖y - z‖ := add_le_add_left (norm_add_le _ _) _
        linarith
      · rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖u - x‖ ≤ ‖u - c‖ + ‖c - x‖ := by
          simpa using norm_add_le (u - c) (c - x)
        linarith
    have hvol_inv : (volume U₀)⁻¹ = ENNReal.ofReal ((volume.real U₀)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hv_real_pos, ofReal_measureReal hvol_top]
    calc ENNReal.ofReal δ * volume (Metric.closedBall z ρ)
        = ENNReal.ofReal w * ((volume U₀)⁻¹ * volume (Metric.closedBall c (ρ / 8))) := by
          rw [volume_closedBall_euclidean z hρ0.le,
            volume_closedBall_euclidean c (by positivity), hvol_inv,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hv_real_pos.le),
            ← ENNReal.ofReal_mul hw_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [δ]; rw [div_eq_mul_inv, mul_pow]; ring
      _ = ENNReal.ofReal w * μ (Metric.closedBall c (ρ / 8)) := by
          rw [smul_apply, smul_eq_mul,
            Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
            Set.inter_eq_left.mpr (hsub_ball.trans Set.inter_subset_right)]
      _ ≤ ξm (Metric.closedBall c (ρ / 8)) := by
          dsimp [ξm]
          rw [surgicalMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
          exact le_add_self
      _ ≤ ξm (Metric.closedBall z ρ ∩ closure U₀) :=
          measure_mono (hsub_ball.trans (Set.inter_subset_inter_right _ subset_closure))

private lemma not_continuousAt_of_exists_zero_one {X : Type*} [MeasurableSpace X]
    {φ : ProbabilityMeasure X → ℝ}
    (h0 : ∀ ν : ProbabilityMeasure X, ∀ ε > 0,
      ∃ ξ : ProbabilityMeasure X, tvDist (ξ : Measure X) (ν : Measure X) < ε ∧ φ ξ = 0)
    (h1 : ∀ ν : ProbabilityMeasure X, ∀ ε > 0,
      ∃ ξ : ProbabilityMeasure X, tvDist (ξ : Measure X) (ν : Measure X) < ε ∧ φ ξ = 1)
    (ν : TVProbabilityMeasure X) :
    ¬ ContinuousAt (fun μ : TVProbabilityMeasure X ↦ φ μ.toProbabilityMeasure) ν := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by positivity)
  obtain ⟨ξ₀, hξ₀_tv, hξ₀_val⟩ := h0 ν.toProbabilityMeasure δ hδ
  obtain ⟨ξ₁, hξ₁_tv, hξ₁_val⟩ := h1 ν.toProbabilityMeasure δ hδ
  have hb₀ := hball (x := TVProbabilityMeasure.ofProbabilityMeasure ξ₀) hξ₀_tv
  have hb₁ := hball (x := TVProbabilityMeasure.ofProbabilityMeasure ξ₁) hξ₁_tv
  rw [TVProbabilityMeasure.toProbabilityMeasure_ofProbabilityMeasure, Real.dist_eq,
    hξ₀_val] at hb₀
  rw [TVProbabilityMeasure.toProbabilityMeasure_ofProbabilityMeasure, Real.dist_eq,
    hξ₁_val] at hb₁
  have htri : (1 : ℝ) ≤ |1 - φ ν.toProbabilityMeasure| + |0 - φ ν.toProbabilityMeasure| := by
    have := abs_sub_le (1 : ℝ) (φ ν.toProbabilityMeasure) 0
    simpa [abs_sub_comm (φ ν.toProbabilityMeasure) 0] using this
  linarith

/-- In any Euclidean dimension $d \ge 1$, the regular-closed support indicator functional
$\beta(\nu)$ (`regularClosedFunctional d`) is discontinuous at every point of
`TVProbabilityMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem not_continuousAt_regularClosedFunctional (d : ℕ) [NeZero d]
    (ν : TVProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    ¬ ContinuousAt
        (fun μ : TVProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ↦
          regularClosedFunctional d μ.toProbabilityMeasure)
        ν :=
  not_continuousAt_of_exists_zero_one
    (fun μ _ ↦ exists_tvDist_lt_regularClosedFunctional_eq_zero μ)
    (fun μ _ ↦ exists_tvDist_lt_regularClosedFunctional_eq_one μ) ν

/-- In any Euclidean dimension $d \ge 1$, the regular-closed support indicator functional
$\beta(\nu)$ (`regularClosedFunctional d`) cannot be consistently estimated in probability on the
space of Borel probability measures from i.i.d. observations. -/
theorem not_isConsistentlyEstimableOn_regularClosedFunctional (d : ℕ) [NeZero d] :
    ¬ IsConsistentlyEstimableOn
        (Set.univ : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
        (regularClosedFunctional d) := by
  refine not_isConsistentlyEstimableOn_univ_of_tv_discontinuous ⟨1, zero_le_one, fun ν ↦ ?_⟩
    (not_continuousAt_regularClosedFunctional d)
  classical
  rw [regularClosedFunctional_def]
  split_ifs <;> norm_num

/-- Almost-sure corollary: in any Euclidean dimension $d \ge 1$, the regular-closed support
indicator functional $\beta(\nu)$ (`regularClosedFunctional d`) cannot be almost-surely
consistently estimated from an infinite i.i.d. sequence. -/
theorem not_isASConsistentlyEstimableOn_regularClosedFunctional (d : ℕ) [NeZero d] :
    ¬ IsASConsistentlyEstimableOn
        (Set.univ : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
        (regularClosedFunctional d) :=
  fun h ↦ not_isConsistentlyEstimableOn_regularClosedFunctional d h.isConsistentlyEstimableOn

/-- In any Euclidean dimension $d \ge 1$, the support-standardness indicator functional
$\gamma(\nu)$ (`standardnessFunctional d`) is discontinuous at every point of
`TVProbabilityMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem not_continuousAt_standardnessFunctional (d : ℕ) [NeZero d]
    (ν : TVProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    ¬ ContinuousAt
        (fun μ : TVProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ↦
          standardnessFunctional d μ.toProbabilityMeasure)
        ν :=
  not_continuousAt_of_exists_zero_one
    (fun μ _ ↦ exists_tvDist_lt_standardnessFunctional_eq_zero μ)
    (fun μ _ ↦ exists_tvDist_lt_standardnessFunctional_eq_one μ) ν

/-- In any Euclidean dimension $d \ge 1$, the support-standardness indicator functional
$\gamma(\nu)$ (`standardnessFunctional d`) cannot be consistently estimated in probability on the
space of Borel probability measures from i.i.d. observations. -/
theorem not_isConsistentlyEstimableOn_standardnessFunctional (d : ℕ) [NeZero d] :
    ¬ IsConsistentlyEstimableOn
        (Set.univ : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
        (standardnessFunctional d) := by
  refine not_isConsistentlyEstimableOn_univ_of_tv_discontinuous ⟨1, zero_le_one, fun ν ↦ ?_⟩
    (not_continuousAt_standardnessFunctional d)
  classical
  rw [standardnessFunctional_def]
  split_ifs <;> norm_num

/-- Almost-sure corollary: in any Euclidean dimension $d \ge 1$, the support-standardness
indicator functional $\gamma(\nu)$ (`standardnessFunctional d`) cannot be almost-surely
consistently estimated from an infinite i.i.d. sequence. -/
theorem not_isASConsistentlyEstimableOn_standardnessFunctional (d : ℕ) [NeZero d] :
    ¬ IsASConsistentlyEstimableOn
        (Set.univ : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
        (standardnessFunctional d) :=
  fun h ↦ not_isConsistentlyEstimableOn_standardnessFunctional d h.isConsistentlyEstimableOn

/-- On `EuclideanSpace ℝ (Fin 1)`, restricting Lebesgue measure to the unit coordinate interval
$\{x \mid x_0 \in [0, 1]\}$ yields a Borel probability measure. -/
theorem isProbabilityMeasure_restrict_Icc_dim_one :
    IsProbabilityMeasure
      (volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}) := by
  refine ⟨?_⟩
  have heq : {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} =
      cubeCyl 1 (Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [cubeCyl, unitCube, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨fun i ↦ by rwa [Subsingleton.elim i 0], hx⟩, fun hx ↦ hx.2⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, heq,
    volume_cubeCyl isClosed_Icc.measurableSet Subset.rfl, Real.volume_Icc]
  simp

/-- In dimension $d = 1$, the unit coordinate interval $\{x \mid x_0 \in [0, 1]\}$ coincides with
the Euclidean line segment `segment ℝ 0 (EuclideanSpace.single 0 1)`, and the uniform probability
measure on it has topological support equal to that segment while satisfying both
`regularClosedFunctional 1 = 1` and `standardnessFunctional 1 = 1`. -/
theorem regularClosedFunctional_and_standardnessFunctional_uniform_Icc_dim_one :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
    let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
      ⟨volume.restrict S, isProbabilityMeasure_restrict_Icc_dim_one⟩
    S = segment ℝ 0 (EuclideanSpace.single 0 1) ∧
      (ν : Measure (EuclideanSpace ℝ (Fin 1))).support = S ∧
      regularClosedFunctional 1 ν = 1 ∧
      standardnessFunctional 1 ν = 1 := by
  intro S ν
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let c : E₁ := EuclideanSpace.single 0 (1 / 2)
  have hnorm_one (y : E₁) : ‖y‖ = |y.ofLp 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  have hsub0 (x : E₁) : (x - c).ofLp 0 = x.ofLp 0 - 1 / 2 := rfl
  have hS_ball : S = Metric.closedBall c (1 / 2) := by
    ext x
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm_one, hsub0, abs_le]
    dsimp [S]
    simp only [Set.mem_Icc]
    constructor <;> intro hx <;> constructor <;> linarith
  have hU_eq : Metric.ball c (1 / 2) = cubeCyl 1 (Set.Ioo (0 : ℝ) 1) := by
    ext x
    rw [Metric.mem_ball, dist_eq_norm, hnorm_one, hsub0, abs_lt]
    dsimp [cubeCyl, unitCube]
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioo]
    change -(1 / 2) < x.ofLp 0 - 1 / 2 ∧ x.ofLp 0 - 1 / 2 < 1 / 2 ↔
      (∀ i : Fin 1, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1) ∧ 0 < x.ofLp 0 ∧ x.ofLp 0 < 1
    refine ⟨fun hx ↦ ⟨fun i ↦ ?_, by linarith, by linarith⟩,
      fun ⟨_, hx⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [Subsingleton.elim i 0]; constructor <;> linarith
  have hvol_U : volume (Metric.ball c (1 / 2)) = 1 := by
    rw [hU_eq, volume_cubeCyl measurableSet_Ioo Set.Ioo_subset_Icc_self, Real.volume_Ioo]
    simp
  have hvol_S : volume S = 1 := by
    have := isProbabilityMeasure_restrict_Icc_dim_one.measure_univ
    rwa [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at this
  have hrest_eq : volume.restrict S = volume.restrict (Metric.ball c (1 / 2)) := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    have h1 : volume (S \ Metric.ball c (1 / 2)) = 0 := by
      rw [measure_sdiff (hS_ball ▸ Metric.ball_subset_closedBall)
        Metric.isOpen_ball.measurableSet.nullMeasurableSet
        (by rw [hvol_U]; exact ENNReal.one_ne_top),
        hvol_S, hvol_U, tsub_self]
    have h2 : volume (Metric.ball c (1 / 2) \ S) = 0 := by
      rw [Set.sdiff_eq_empty.mpr (hS_ball ▸ Metric.ball_subset_closedBall), measure_empty]
    exact ⟨h1, h2⟩
  have hsupp : (ν : Measure E₁).support = S := by
    change (volume.restrict S).support = S
    rw [hrest_eq, Measure.support_restrict_of_isOpen volume Metric.isOpen_ball,
      closure_ball c (by norm_num), ← hS_ball]
  have hseg : S = segment ℝ 0 (EuclideanSpace.single 0 1) := by
    ext x
    rw [segment_eq_image]
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, smul_zero, zero_add]
    refine ⟨fun hx ↦ ⟨x.ofLp 0, hx, ?_⟩, ?_⟩
    · ext i
      rw [Subsingleton.elim i 0]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
        mul_one]
    · rintro ⟨θ, hθ, rfl⟩
      simpa only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
        mul_one] using hθ
  refine ⟨hseg, hsupp, ?_, ?_⟩
  · rw [regularClosedFunctional_eq_one_iff, hsupp, hS_ball]
    refine le_antisymm ?_
      ((closure_mono interior_subset).trans Metric.isClosed_closedBall.closure_eq.subset)
    calc Metric.closedBall c (1 / 2)
        = closure (Metric.ball c (1 / 2)) := (closure_ball c (by norm_num)).symm
      _ ⊆ closure (interior (Metric.closedBall c (1 / 2))) :=
          closure_mono (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  · rw [standardnessFunctional_eq_one_iff, hsupp, isStandardWith_iff]
    refine ⟨hS_ball ▸ Metric.isClosed_closedBall.measurableSet, 1, zero_lt_one, 4⁻¹,
      by positivity, fun z hz ρ hρ0 hρ1 ↦ ?_⟩
    have hzc : ‖c - z‖ ≤ 1 / 2 := by
      rw [norm_sub_rev]
      simpa [hS_ball, Metric.mem_closedBall, dist_eq_norm] using hz
    let m : E₁ := z + (ρ / 2) • (c - z)
    have hsub_m : Metric.closedBall m (ρ / 4) ⊆ Metric.closedBall z ρ ∩ S := by
      intro u hu
      have hum : ‖u - m‖ ≤ ρ / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hmc : ‖m - c‖ ≤ 1 / 2 - ρ / 4 := by
        have heq : m - c = (1 - ρ / 2) • (z - c) := by dsimp [m]; module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_sub_rev]
        nlinarith
      have hmz : ‖m - z‖ ≤ ρ / 4 := by
        have heq : m - z = (ρ / 2) • (c - z) := by dsimp [m]; abel
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖u - z‖ ≤ ‖u - m‖ + ‖m - z‖ := by simpa using norm_add_le (u - m) (m - z)
        linarith
      · rw [hS_ball, Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖u - c‖ ≤ ‖u - m‖ + ‖m - c‖ := by simpa using norm_add_le (u - m) (m - c)
        linarith
    calc ENNReal.ofReal (4 : ℝ)⁻¹ * volume (Metric.closedBall z ρ)
        = volume (Metric.closedBall m (ρ / 4)) := by
          rw [volume_closedBall_euclidean z hρ0.le,
            volume_closedBall_euclidean m (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ volume (Metric.closedBall z ρ ∩ S) := measure_mono hsub_m
      _ = (ν : Measure E₁) (Metric.closedBall z ρ ∩ S) := by
          change _ = (volume.restrict S) (Metric.closedBall z ρ ∩ S)
          rw [Measure.restrict_apply
            (Metric.isClosed_closedBall.measurableSet.inter
              (hS_ball ▸ Metric.isClosed_closedBall.measurableSet)),
            Set.inter_assoc, Set.inter_self]

end RegularClosedAndStandardNonEstimable

end Papers.arxiv_2306_16295
