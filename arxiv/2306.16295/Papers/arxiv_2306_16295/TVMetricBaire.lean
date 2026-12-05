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

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2306_16295.Defs

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import PaperLib.Probability.SteinMethod.MultivariatePoisson
import PaperLib.Topology.Baire.BaireClassOne
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Total-Variation Metric Completeness and Baire Continuity Criterion

Formalization of the total-variation metric space on Borel probability measures and Lemma 1
(`lemaux`, Section 6 and Appendix B) of Cholaquidis, Moreno, and Pateiro-López, *On standardness:
estimation of the standardness constant and decidability aspects* (`arXiv:2306.16295`,
`arxiv_13_09_24.tex`):

- Total-variation metric wrapper `Papers.arxiv_2306_16295.TVProbabilityMeasure` on Borel
  probability measures together with its `MetricSpace` and `CompleteSpace` instances.
- Baire-category generic continuity criterion for consistently estimable bounded functionals on
  complete metric families of probability measures whose metric dominates total-variation distance
  (`Papers.arxiv_2306_16295.dense_continuousAt_of_isConsistentlyEstimableOn`,
  and nowhere-continuous obstruction corollaries).

## Main declarations

- `Papers.arxiv_2306_16295.TVProbabilityMeasure`,
  `Papers.arxiv_2306_16295.TVProbabilityMeasure.ofProbabilityMeasure`,
  `Papers.arxiv_2306_16295.TVProbabilityMeasure.instMetricSpace`,
  `Papers.arxiv_2306_16295.TVProbabilityMeasure.instCompleteSpace`.
- `Papers.arxiv_2306_16295.dense_continuousAt_of_isConsistentlyEstimableOn`,
  `Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_of_forall_not_continuousAt`,
  `Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_univ_of_tv_discontinuous`.

## Source correspondence

From `arxiv_13_09_24.tex` (Section 6, lines 545–573, and Appendix B,
lines 763–784):
- Total-variation metric completeness on $\mathcal{M}$ (line 545):
  `Papers.arxiv_2306_16295.TVProbabilityMeasure`,
  `Papers.arxiv_2306_16295.TVProbabilityMeasure.instMetricSpace`,
  `Papers.arxiv_2306_16295.TVProbabilityMeasure.instCompleteSpace`.
- `lemaux` (lines 571–573 & 767–784):
  `Papers.arxiv_2306_16295.dense_continuousAt_of_isConsistentlyEstimableOn`,
  `Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_of_forall_not_continuousAt`,
  `Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_univ_of_tv_discontinuous`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16295

open EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Total-Variation Metric Space on Probability Measures -/

/-- Thin wrapper around `MeasureTheory.ProbabilityMeasure X` equipping Borel probability measures
with the total-variation metric `tvDist` in place of the weak-convergence topology. -/
@[ext]
structure TVProbabilityMeasure (X : Type*) [MeasurableSpace X] where
  /-- The underlying Borel probability measure on `X`. -/
  toProbabilityMeasure : ProbabilityMeasure X

namespace TVProbabilityMeasure

section MetricAndComplete

variable {X : Type*} [MeasurableSpace X]

/-- Wrap a `ProbabilityMeasure X` into `TVProbabilityMeasure X`. -/
def ofProbabilityMeasure (μ : ProbabilityMeasure X) : TVProbabilityMeasure X := ⟨μ⟩

/-- Definitional unfolding of `TVProbabilityMeasure.ofProbabilityMeasure`. -/
theorem ofProbabilityMeasure_def (μ : ProbabilityMeasure X) :
    ofProbabilityMeasure μ = ⟨μ⟩ := rfl

/-- Extracting `toProbabilityMeasure` after `ofProbabilityMeasure` is the identity. -/
@[simp, grind =]
theorem toProbabilityMeasure_ofProbabilityMeasure (μ : ProbabilityMeasure X) :
    (ofProbabilityMeasure μ).toProbabilityMeasure = μ := rfl

/-- Wrapping `toProbabilityMeasure` via `ofProbabilityMeasure` is the identity. -/
@[simp, grind =]
theorem ofProbabilityMeasure_toProbabilityMeasure (μ : TVProbabilityMeasure X) :
    ofProbabilityMeasure μ.toProbabilityMeasure = μ := rfl

/-- `TVProbabilityMeasure X` is a metric space under `MeasureTheory.tvDist`. -/
instance instMetricSpace : MetricSpace (TVProbabilityMeasure X) where
  dist μ ν := tvDist (μ.toProbabilityMeasure : Measure X) (ν.toProbabilityMeasure : Measure X)
  dist_self μ := tvDist_self _
  dist_comm μ ν := tvDist_comm _ _
  dist_triangle μ ν ξ := tvDist_triangle _ _ _
  eq_of_dist_eq_zero {μ ν} h :=
    TVProbabilityMeasure.ext (ProbabilityMeasure.toMeasure_injective (tvDist_eq_zero_iff.mp h))

/-- Explicit formula for `dist` on `TVProbabilityMeasure X`. -/
theorem dist_def (μ ν : TVProbabilityMeasure X) :
    dist μ ν = tvDist (μ.toProbabilityMeasure : Measure X) (ν.toProbabilityMeasure : Measure X) :=
  rfl

/-- Distance between wrapped probability measures in `TVProbabilityMeasure X` equals `tvDist`. -/
@[simp]
theorem dist_ofProbabilityMeasure (μ ν : ProbabilityMeasure X) :
    dist (ofProbabilityMeasure μ) (ofProbabilityMeasure ν) =
      tvDist (μ : Measure X) (ν : Measure X) :=
  rfl

private def toRadonSignedMeasure (μ : TVProbabilityMeasure X) : RadonSignedMeasure X :=
  RadonSignedMeasure.ofMeasure (μ.toProbabilityMeasure : Measure X)

private lemma dist_toRadonSignedMeasure (μ ν : TVProbabilityMeasure X) :
    dist (toRadonSignedMeasure μ) (toRadonSignedMeasure ν) = dist μ ν := by
  let P : Measure X := μ.toProbabilityMeasure
  let Q : Measure X := ν.toProbabilityMeasure
  let σ : SignedMeasure X := P.toSignedMeasure - Q.toSignedMeasure
  have hsub : (toRadonSignedMeasure μ - toRadonSignedMeasure ν).toSignedMeasure = σ := by
    rw [RadonSignedMeasure.toSignedMeasure_sub, toRadonSignedMeasure, toRadonSignedMeasure,
      RadonSignedMeasure.ofMeasure_def, RadonSignedMeasure.ofMeasure_def,
      RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
      RadonSignedMeasure.toSignedMeasure_ofSignedMeasure]
  rw [dist_eq_norm, RadonSignedMeasure.norm_def, hsub, SignedMeasure.radonNorm_def,
    SignedMeasure.totalVariation, measureReal_add_apply, dist_def, tvDist,
    etvDist_eq_posPart_univ_add_negPart_univ,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def]

private lemma isometry_toRadonSignedMeasure : Isometry (toRadonSignedMeasure (X := X)) :=
  Isometry.of_dist_eq dist_toRadonSignedMeasure

private lemma range_toRadonSignedMeasure :
    Set.range (toRadonSignedMeasure (X := X)) =
      {s : RadonSignedMeasure X | 0 ≤ s ∧ s Set.univ = 1} := by
  ext s
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨μ, rfl⟩
    exact ⟨RadonSignedMeasure.ofMeasure_nonneg _,
      (RadonSignedMeasure.ofMeasure_apply MeasurableSet.univ).trans probReal_univ⟩
  · rintro ⟨hs0, hs1⟩
    let P : Measure X := s.toSignedMeasure.toJordanDecomposition.posPart
    have hneg0 : s.toSignedMeasure.toJordanDecomposition.negPart = 0 :=
      RadonSignedMeasure.negPart_eq_zero_of_nonneg hs0
    have hs_eq : RadonSignedMeasure.ofMeasure P = s := by
      have h1 := s.posPart_sub_negPart
      have hneg_r : s.negPart = 0 := by
        ext A hA
        change s.negPart A = 0
        rw [RadonSignedMeasure.negPart_def, RadonSignedMeasure.ofMeasure_apply hA, hneg0]
        simp
      rw [hneg_r, sub_zero, RadonSignedMeasure.posPart_def] at h1
      exact h1
    have hP_prob : IsProbabilityMeasure P := by
      refine ⟨?_⟩
      have hreal : P.real Set.univ = 1 := by
        rw [← RadonSignedMeasure.ofMeasure_apply MeasurableSet.univ, hs_eq, hs1]
      have hof := congrArg ENNReal.ofReal hreal
      rwa [ofReal_measureReal (measure_ne_top P Set.univ), ENNReal.ofReal_one] at hof
    exact ⟨⟨⟨P, hP_prob⟩⟩, hs_eq⟩

private lemma continuous_eval_radonSignedMeasure (A : Set X) :
    Continuous (fun s : RadonSignedMeasure X ↦ s A) := by
  refine (LipschitzWith.mk_one fun s₁ s₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, ← RadonSignedMeasure.sub_apply]
  exact RadonSignedMeasure.abs_apply_le_norm (s₁ - s₂) A

private lemma isClosed_range_toRadonSignedMeasure :
    IsClosed (Set.range (toRadonSignedMeasure (X := X))) := by
  rw [range_toRadonSignedMeasure]
  have h1 : IsClosed {s : RadonSignedMeasure X | 0 ≤ s} := by
    have heq : {s : RadonSignedMeasure X | 0 ≤ s} =
        ⋂ (A : Set X) (_ : MeasurableSet A), {s : RadonSignedMeasure X | 0 ≤ s A} := by
      ext s
      simp [RadonSignedMeasure.nonneg_iff]
    rw [heq]
    exact isClosed_iInter fun A ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_eval_radonSignedMeasure (X := X) A)
  have h2 : IsClosed {s : RadonSignedMeasure X | s Set.univ = 1} :=
    isClosed_eq (continuous_eval_radonSignedMeasure (X := X) Set.univ) continuous_const
  exact h1.inter h2

/-- The space of Borel probability measures equipped with the total-variation metric is complete. -/
instance instCompleteSpace : CompleteSpace (TVProbabilityMeasure X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ toRadonSignedMeasure (u n)) :=
    isometry_toRadonSignedMeasure.lipschitzWith.uniformContinuous.comp_cauchySeq hu
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hu'
  have hsmem : s ∈ Set.range (toRadonSignedMeasure (X := X)) :=
    isClosed_range_toRadonSignedMeasure.mem_of_tendsto hs
      (Eventually.of_forall fun n ↦ Set.mem_range_self (u n))
  obtain ⟨μ, rfl⟩ := hsmem
  refine ⟨μ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hs ε hε] with n hn
  rwa [dist_toRadonSignedMeasure] at hn

end MetricAndComplete

end TVProbabilityMeasure

/-! ### 2. Baire-Category Generic Continuity Criterion for Consistent Estimability -/

section BaireCriterion

private lemma abs_integral_sub_le_mul_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : Ω → ℝ} (hf : Measurable f) {K : ℝ} (hfb : ∀ x, |f x| ≤ K) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ K * tvDist P Q := by
  let σ : SignedMeasure Ω := P.toSignedMeasure - Q.toSignedMeasure
  have hbound : ∀ x, ‖f x‖ ≤ K := fun x ↦ by rw [Real.norm_eq_abs]; exact hfb x
  have hfP : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable K (.of_forall hbound)
  have hfQ : Integrable f Q := Integrable.of_bound hf.aestronglyMeasurable K (.of_forall hbound)
  have hfσ : σ.Integrable f := Integrable.of_bound hf.aestronglyMeasurable K (.of_forall hbound)
  have hsplit : ∫ x, f x ∂P - ∫ x, f x ∂Q =
      ∫ x, f x ∂σ.toJordanDecomposition.posPart - ∫ x, f x ∂σ.toJordanDecomposition.negPart := by
    rw [← VectorMeasure.integral_mul_toSignedMeasure_sub hfP hfQ,
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hfσ]
  have hpos : ‖∫ x, f x ∂σ.toJordanDecomposition.posPart‖ ≤
      K * σ.toJordanDecomposition.posPart.real Set.univ :=
    norm_integral_le_of_norm_le_const (.of_forall hbound)
  have hneg : ‖∫ x, f x ∂σ.toJordanDecomposition.negPart‖ ≤
      K * σ.toJordanDecomposition.negPart.real Set.univ :=
    norm_integral_le_of_norm_le_const (.of_forall hbound)
  have htv : σ.toJordanDecomposition.posPart.real Set.univ +
      σ.toJordanDecomposition.negPart.real Set.univ = tvDist P Q := by
    rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
      ← measureReal_def]
  rw [hsplit, ← Real.norm_eq_abs]
  calc ‖∫ x, f x ∂σ.toJordanDecomposition.posPart - ∫ x, f x ∂σ.toJordanDecomposition.negPart‖
      ≤ ‖∫ x, f x ∂σ.toJordanDecomposition.posPart‖ +
          ‖∫ x, f x ∂σ.toJordanDecomposition.negPart‖ := norm_sub_le _ _
    _ ≤ K * σ.toJordanDecomposition.posPart.real Set.univ +
          K * σ.toJordanDecomposition.negPart.real Set.univ := add_le_add hpos hneg
    _ = K * tvDist P Q := by rw [← mul_add, htv]

private lemma abs_clamp_le {K : ℝ} (hK0 : 0 ≤ K) (y : ℝ) :
    |max (-K) (min K y)| ≤ K := by
  refine abs_le.mpr ⟨le_max_left (-K) (min K y), max_le (by linarith) (min_le_left K y)⟩

private lemma abs_clamp_sub_le {K a : ℝ} (ha : |a| ≤ K) (y : ℝ) :
    |max (-K) (min K y) - a| ≤ |y - a| := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  rcases le_total K y with hKy | hyK
  · rw [min_eq_left hKy, max_eq_right (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hyK]
    rcases le_total (-K) y with hKny | hyKn
    · rw [max_eq_right hKny]
    · rw [max_eq_left hyKn, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

/-- If a bounded functional $\phi$ on a complete metric subset $\mathcal{B}$ of Borel probability
measures (whose metric dominates total-variation distance up to a constant $c$) is consistently
estimable from i.i.d. samples, then its continuity locus is dense in $\mathcal{B}$. -/
theorem dense_continuousAt_of_isConsistentlyEstimableOn {X : Type*} [MeasurableSpace X]
    {B : Set (ProbabilityMeasure X)} [MetricSpace B] [CompleteSpace B] {c : ℝ}
    (htv : ∀ μ ν : B, tvDist (μ.1 : Measure X) (ν.1 : Measure X) ≤ c * dist μ ν)
    {φ : ProbabilityMeasure X → ℝ} (hbdd : ∃ K ≥ 0, ∀ ν ∈ B, |φ ν| ≤ K)
    (hest : IsConsistentlyEstimableOn B φ) :
    Dense {ν : B | ContinuousAt (fun μ : B ↦ φ μ.1) ν} := by
  obtain ⟨K, hK0, hK⟩ := hbdd
  rw [isConsistentlyEstimableOn_iff] at hest
  obtain ⟨T, hTm, hTcons⟩ := hest
  let S : (n : ℕ) → (Fin n → X) → ℝ := fun n x ↦ max (-K) (min K (T n x))
  have hSm (n : ℕ) : Measurable (S n) :=
    measurable_const.max (measurable_const.min (hTm n))
  have hSb (n : ℕ) (x : Fin n → X) : |S n x| ≤ K := abs_clamp_le hK0 (T n x)
  let φSeq : ℕ → B → ℝ := fun n μ ↦
    ∫ x, S n x ∂(Measure.pi fun _ : Fin n ↦ (μ.1 : Measure X))
  have hcont (n : ℕ) : Continuous (φSeq n) := by
    let c' : ℝ := max c 0
    have hc'0 : 0 ≤ c' := le_max_right c 0
    let L : ℝ≥0 := ⟨K * (n : ℝ) * c', by positivity⟩
    refine (LipschitzWith.of_dist_le_mul (K := L) fun μ ν ↦ ?_).continuous
    rw [Real.dist_eq]
    calc |φSeq n μ - φSeq n ν|
        ≤ K * tvDist (Measure.pi fun _ : Fin n ↦ (μ.1 : Measure X))
            (Measure.pi fun _ : Fin n ↦ (ν.1 : Measure X)) :=
          abs_integral_sub_le_mul_tvDist _ _ (hSm n) (hSb n)
      _ ≤ K * ∑ _ : Fin n, tvDist (μ.1 : Measure X) (ν.1 : Measure X) :=
          mul_le_mul_of_nonneg_left (tvDist_pi_le _ _) hK0
      _ = K * ((n : ℝ) * tvDist (μ.1 : Measure X) (ν.1 : Measure X)) := by simp
      _ ≤ K * ((n : ℝ) * (c' * dist μ ν)) := by
          gcongr
          exact (htv μ ν).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) dist_nonneg)
      _ = (L : ℝ) * dist μ ν := by
          change _ = (K * (n : ℝ) * c') * dist μ ν
          ring
  have htend (μ : B) : Tendsto (fun n ↦ φSeq n μ) atTop (𝓝 (φ μ.1)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hε : 0 < δ / 2 := half_pos hδ
    have hφb : |φ μ.1| ≤ K := hK μ.1 μ.2
    have hlim : Tendsto (fun n ↦ δ / 2 + 2 * K *
        (Measure.pi fun _ : Fin n ↦ (μ.1 : Measure X)).real
          {x : Fin n → X | δ / 2 ≤ |T n x - φ μ.1|}) atTop (𝓝 (δ / 2 + 2 * K * 0)) :=
      tendsto_const_nhds.add ((hTcons μ.1 μ.2 (δ / 2) hε).const_mul (2 * K))
    rw [mul_zero, add_zero] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_lt_self hδ)))
    refine ⟨N, fun n hn ↦ ?_⟩
    let Pn : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ (μ.1 : Measure X)
    let En : Set (Fin n → X) := {x | δ / 2 ≤ |T n x - φ μ.1|}
    have hEn : MeasurableSet En :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((hTm n).sub measurable_const))
    have hSn_int : Integrable (S n) Pn :=
      Integrable.of_bound (hSm n).aestronglyMeasurable K
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hSb n x)
    have hdiff_eq : φSeq n μ - φ μ.1 = ∫ x, (S n x - φ μ.1) ∂Pn := by
      rw [integral_sub hSn_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hpt (x : Fin n → X) :
        |S n x - φ μ.1| ≤ δ / 2 + 2 * K * En.indicator (fun _ ↦ (1 : ℝ)) x := by
      by_cases hx : x ∈ En
      · rw [Set.indicator_of_mem hx, mul_one]
        have htri : |S n x - φ μ.1| ≤ |S n x| + |φ μ.1| := abs_sub _ _
        linarith [hSb n x]
      · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
        have hlt : |T n x - φ μ.1| < δ / 2 := not_le.mp hx
        exact (abs_clamp_sub_le hφb (T n x)).trans hlt.le
    have h1_int : Integrable (En.indicator (1 : (Fin n → X) → ℝ)) Pn :=
      (integrable_const (1 : ℝ)).indicator hEn
    have hdom_int :
        Integrable (fun x ↦ δ / 2 + 2 * K * En.indicator (1 : (Fin n → X) → ℝ) x) Pn :=
      (integrable_const _).add (h1_int.const_mul (2 * K))
    have hint_le : |φSeq n μ - φ μ.1| ≤ δ / 2 + 2 * K * Pn.real En := by
      rw [hdiff_eq]
      calc |∫ x, (S n x - φ μ.1) ∂Pn|
          ≤ ∫ x, |S n x - φ μ.1| ∂Pn := abs_integral_le_integral_abs
        _ ≤ ∫ x, (δ / 2 + 2 * K * En.indicator (1 : (Fin n → X) → ℝ) x) ∂Pn :=
            integral_mono (hSn_int.sub (integrable_const _)).abs hdom_int hpt
        _ = δ / 2 + 2 * K * Pn.real En := by
            rw [integral_add (integrable_const _) (h1_int.const_mul (2 * K)),
              integral_const, probReal_univ, one_smul, integral_const_mul,
              integral_indicator_one hEn]
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hint_le (hN n hn)
  have hbaire : IsBaireClassOne (fun μ : B ↦ φ μ.1) :=
    isBaireClassOne_iff.mpr ⟨φSeq, hcont, htend⟩
  exact hbaire.dense_setOf_continuousAt

/-- If $\mathcal{B}$ is a nonempty complete metric family of Borel probability measures whose metric
dominates total-variation distance and a bounded functional $\phi$ is discontinuous at every point
of $\mathcal{B}$, then $\phi$ is not consistently estimable on $\mathcal{B}$. -/
theorem not_isConsistentlyEstimableOn_of_forall_not_continuousAt {X : Type*} [MeasurableSpace X]
    {B : Set (ProbabilityMeasure X)} (hB : B.Nonempty) [MetricSpace B] [CompleteSpace B] {c : ℝ}
    (htv : ∀ μ ν : B, tvDist (μ.1 : Measure X) (ν.1 : Measure X) ≤ c * dist μ ν)
    {φ : ProbabilityMeasure X → ℝ} (hbdd : ∃ K ≥ 0, ∀ ν ∈ B, |φ ν| ≤ K)
    (hdisc : ∀ ν : B, ¬ ContinuousAt (fun μ : B ↦ φ μ.1) ν) :
    ¬ IsConsistentlyEstimableOn B φ := by
  intro hest
  have : Nonempty B := hB.to_subtype
  obtain ⟨ν, hν⟩ :=
    (dense_continuousAt_of_isConsistentlyEstimableOn htv hbdd hest).nonempty
  exact hdisc ν hν

/-- Specialization to the full space of Borel probability measures on a nonempty measurable space
`X`: any bounded functional $\phi$ that is nowhere continuous on `TVProbabilityMeasure X` cannot be
consistently estimated on `Set.univ`. -/
theorem not_isConsistentlyEstimableOn_univ_of_tv_discontinuous {X : Type*} [MeasurableSpace X]
    [Nonempty X] {φ : ProbabilityMeasure X → ℝ}
    (hbdd : ∃ K ≥ 0, ∀ ν : ProbabilityMeasure X, |φ ν| ≤ K)
    (hdisc : ∀ ν : TVProbabilityMeasure X,
      ¬ ContinuousAt (fun μ : TVProbabilityMeasure X ↦ φ μ.toProbabilityMeasure) ν) :
    ¬ IsConsistentlyEstimableOn (Set.univ : Set (ProbabilityMeasure X)) φ := by
  let B : Set (ProbabilityMeasure X) := Set.univ
  let e : B ≃ TVProbabilityMeasure X :=
    { toFun := fun μ ↦ TVProbabilityMeasure.ofProbabilityMeasure μ.1
      invFun := fun ν ↦ ⟨ν.toProbabilityMeasure, Set.mem_univ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : MetricSpace B := MetricSpace.induced e e.injective inferInstance
  have hiso : Isometry e := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hiso_symm : Isometry e.symm := Isometry.of_dist_eq fun _ _ ↦ rfl
  have _ : CompleteSpace B :=
    (completeSpace_congr hiso.isUniformEmbedding).mpr inferInstance
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hBne : B.Nonempty := ⟨⟨Measure.dirac x₀, inferInstance⟩, Set.mem_univ _⟩
  obtain ⟨K, hK0, hK⟩ := hbdd
  refine not_isConsistentlyEstimableOn_of_forall_not_continuousAt (B := B) hBne (c := 1)
    (fun μ ν ↦ by rw [one_mul]; exact le_rfl) ⟨K, hK0, fun ν _ ↦ hK ν⟩ (fun ν hcont ↦ ?_)
  have hc' : ContinuousAt (fun μ : TVProbabilityMeasure X ↦ φ μ.toProbabilityMeasure) (e ν) :=
    ContinuousAt.comp (g := fun μ : B ↦ φ μ.1) (f := e.symm)
      (by simpa using hcont) (hiso_symm.continuous.continuousAt (x := e ν))
  exact hdisc (e ν) hc'

end BaireCriterion

end Papers.arxiv_2306_16295
