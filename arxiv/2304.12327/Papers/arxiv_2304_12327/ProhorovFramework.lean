module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.DiracCombination
public import PaperLib.Probability.WeakConvergence.MultivariateCdf
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Prohorov Metric Framework

Formalization of the Prohorov metric framework on spaces of Borel probability measures,
multivariate cumulative distribution function characterization of weak convergence, Dirac point
masses and metric/topological equivalences, rational-weight Dirac mixtures on dense subsets,
real-simplex compactness, and Carathéodory measurable selection of maximizers over compact
metrizable spaces.

## Main declarations

- **Prohorov metric and weak convergence**:
  `Papers.arxiv_2304_12327.prohorovDist`, `Papers.arxiv_2304_12327.prohorovDist_def`,
  `Papers.arxiv_2304_12327.prohorovDist_nonneg`, `Papers.arxiv_2304_12327.prohorovDist_le_one`,
  `Papers.arxiv_2304_12327.prohorovDist_self`, `Papers.arxiv_2304_12327.prohorovDist_comm`,
  `Papers.arxiv_2304_12327.prohorovDist_triangle`,
  `Papers.arxiv_2304_12327.prohorovDist_eq_sInf`,
  `Papers.arxiv_2304_12327.prohorovDist_eq_zero_iff`,
  `Papers.arxiv_2304_12327.prohorovDist_le_of_forall_le`,
  `Papers.arxiv_2304_12327.tendsto_prohorovDist_iff_tendsto_filter`,
  `Papers.arxiv_2304_12327.tendsto_prohorovDist_iff_tendsto`.
- **Multivariate CDF characterization**:
  `Papers.arxiv_2304_12327.paramCdf`, `Papers.arxiv_2304_12327.paramCdf_def`,
  `Papers.arxiv_2304_12327.paramCdf_nonneg`, `Papers.arxiv_2304_12327.paramCdf_le_one`,
  `Papers.arxiv_2304_12327.paramCdf_mono`, `Papers.arxiv_2304_12327.paramCdf_eq_measureReal`,
  `Papers.arxiv_2304_12327.paramCdfPi`, `Papers.arxiv_2304_12327.paramCdfPi_def`,
  `Papers.arxiv_2304_12327.paramCdfPi_eq_measureReal`,
  `Papers.arxiv_2304_12327.tendsto_map_subtypeVal_iff`,
  `Papers.arxiv_2304_12327.tendsto_prohorovDist_iff_tendsto_paramCdf`,
  `Papers.arxiv_2304_12327.tendsto_prohorovDist_iff_tendsto_paramCdfPi`.
- **Dirac measures and topological/metric equivalences**:
  `Papers.arxiv_2304_12327.diracProb`, `Papers.arxiv_2304_12327.diracProb_def`,
  `Papers.arxiv_2304_12327.toMeasure_diracProb`, `Papers.arxiv_2304_12327.diracProb_apply`,
  `Papers.arxiv_2304_12327.injective_diracProb`, `Papers.arxiv_2304_12327.continuous_diracProb`,
  `Papers.arxiv_2304_12327.prohorovDist_dirac_dirac`,
  `Papers.arxiv_2304_12327.cauchySeq_diracProb_iff`,
  `Papers.arxiv_2304_12327.cauchySeq_diracProb_iff_forall_lt`,
  `Papers.arxiv_2304_12327.separableSpace_probabilityMeasure_iff`,
  `Papers.arxiv_2304_12327.completeSpace_levyProkhorov_iff`,
  `Papers.arxiv_2304_12327.cauchySeq_prohorovDist_convergent_iff_completeSpace`,
  `Papers.arxiv_2304_12327.compactSpace_probabilityMeasure_iff`,
  `Papers.arxiv_2304_12327.exists_subseq_tendsto_prohorovDist`.
- **Real simplex and rational Dirac mixtures**:
  `Papers.arxiv_2304_12327.realSimplex`, `Papers.arxiv_2304_12327.realSimplex_def`,
  `Papers.arxiv_2304_12327.mem_realSimplex_iff`, `Papers.arxiv_2304_12327.isClosed_realSimplex`,
  `Papers.arxiv_2304_12327.isCompact_realSimplex`, `Papers.arxiv_2304_12327.convex_realSimplex`,
  `Papers.arxiv_2304_12327.nonempty_realSimplex`, `Papers.arxiv_2304_12327.diracMixture`,
  `Papers.arxiv_2304_12327.diracMixture_def`, `Papers.arxiv_2304_12327.toMeasure_diracMixture`,
  `Papers.arxiv_2304_12327.diracMixture_apply`, `Papers.arxiv_2304_12327.integral_diracMixture`,
  `Papers.arxiv_2304_12327.integral_diracMixture_of_continuous`,
  `Papers.arxiv_2304_12327.continuous_diracMixture_weights`,
  `Papers.arxiv_2304_12327.diracMixtureSet`,
  `Papers.arxiv_2304_12327.isCompact_diracMixtureSet`,
  `Papers.arxiv_2304_12327.nonempty_diracMixtureSet`,
  `Papers.arxiv_2304_12327.rationalDiracMixtures`,
  `Papers.arxiv_2304_12327.rationalDiracMixtures_def`,
  `Papers.arxiv_2304_12327.prefixRationalDiracMixtures`,
  `Papers.arxiv_2304_12327.prefixRationalDiracMixtures_def`,
  `Papers.arxiv_2304_12327.prefixDiracMixtures`,
  `Papers.arxiv_2304_12327.prefixDiracMixtures_def`,
  `Papers.arxiv_2304_12327.dense_rationalDiracMixtures`,
  `Papers.arxiv_2304_12327.exists_tendsto_rationalDiracMixture_prefix`.
- **Carathéodory measurable maximizer**:
  `Papers.arxiv_2304_12327.exists_measurable_argmax_of_compact`,
  `Papers.arxiv_2304_12327.exists_measurable_argmax_of_isCompact`,
  `Papers.arxiv_2304_12327.exists_measurable_argmax_probabilityMeasure`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{sec:2}`, lines
233–274), real-simplex compactness (`\ref{eq.PhatnmNM}`, line 434), and Section 4 measurable
selection (`\label{sec:4}`, lines 355–363):

- Lines 245–250 (Prohorov metric $\rho$ on $\mathcal{P}(Q)$): `prohorovDist`, `prohorovDist_nonneg`,
  `prohorovDist_le_one`, `prohorovDist_self`, `prohorovDist_comm`, `prohorovDist_triangle`,
  `prohorovDist_eq_zero_iff`, `prohorovDist_eq_sInf`, `tendsto_prohorovDist_iff_tendsto`.
- Line 252 (multivariate CDF $F_X$ on $Q \subseteq \mathbb{R}^{n_q}$): `paramCdf`, `paramCdfPi`,
  `paramCdf_eq_measureReal`, `tendsto_prohorovDist_iff_tendsto_paramCdf`,
  `tendsto_prohorovDist_iff_tendsto_paramCdfPi`.
- Lines 254–264 (Dirac measures $\delta_q$, $\rho(\delta_{q_1}, \delta_{q_2}) = \min\{d, 1\}$,
  and separability/completeness/compactness of $\mathcal{P}(Q)$): `diracProb`,
  `prohorovDist_dirac_dirac`, `cauchySeq_diracProb_iff`, `separableSpace_probabilityMeasure_iff`,
  `completeSpace_levyProkhorov_iff`, `compactSpace_probabilityMeasure_iff`.
- Lines 265–274 (`\ref{eq.Ptilde}`, rational Dirac mixtures $\tilde{\mathcal{P}}_d(Q)$,
  $\mathcal{P}_M(Q)$) and line 434 (`\ref{eq.PhatnmNM}`, simplex $\widetilde{\mathbb{R}^M}$):
  `realSimplex`, `isCompact_realSimplex`, `nonempty_realSimplex`, `diracMixture`,
  `integral_diracMixture`, `continuous_diracMixture_weights`, `rationalDiracMixtures`,
  `prefixRationalDiracMixtures`, `dense_rationalDiracMixtures`,
  `exists_tendsto_rationalDiracMixture_prefix`.
- Section 4 (`\label{sec:4}`, lines 355–363) measurable argmax selection:
  `exists_measurable_argmax_of_compact`, `exists_measurable_argmax_probabilityMeasure`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2304_12327

/-! ### Prohorov Metric and Weak Convergence -/

section ProhorovMetric

/-- The Prohorov distance between two Borel probability measures on a pseudometric space `Q`. -/
@[expose] noncomputable def prohorovDist {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    (P₁ P₂ : MeasureTheory.ProbabilityMeasure Q) : ℝ :=
  MeasureTheory.levyProkhorovDist (P₁ : MeasureTheory.Measure Q) (P₂ : MeasureTheory.Measure Q)

/-- Definitional unfolding of `prohorovDist`. -/
theorem prohorovDist_def {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    (P₁ P₂ : MeasureTheory.ProbabilityMeasure Q) :
    prohorovDist P₁ P₂ =
      MeasureTheory.levyProkhorovDist
        (P₁ : MeasureTheory.Measure Q) (P₂ : MeasureTheory.Measure Q) := rfl

/-- The Prohorov distance is always nonnegative. -/
theorem prohorovDist_nonneg {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    (P₁ P₂ : MeasureTheory.ProbabilityMeasure Q) : 0 ≤ prohorovDist P₁ P₂ :=
  ENNReal.toReal_nonneg

/-- The Prohorov distance between any two probability measures is at most `1`. -/
theorem prohorovDist_le_one {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    (P₁ P₂ : MeasureTheory.ProbabilityMeasure Q) : prohorovDist P₁ P₂ ≤ 1 := by
  have hle := levyProkhorovEDist_le_max_measure_univ (P₁ : Measure Q) (P₂ : Measure Q)
  rw [measure_univ, measure_univ, max_self] at hle
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- The Prohorov distance from a probability measure to itself is `0`. -/
@[simp] theorem prohorovDist_self {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    (P : MeasureTheory.ProbabilityMeasure Q) : prohorovDist P P = 0 :=
  levyProkhorovDist_self _

/-- The Prohorov distance is symmetric. -/
theorem prohorovDist_comm {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    (P₁ P₂ : MeasureTheory.ProbabilityMeasure Q) : prohorovDist P₁ P₂ = prohorovDist P₂ P₁ :=
  levyProkhorovDist_comm _ _

/-- The Prohorov distance satisfies the triangle inequality when open sets are measurable. -/
theorem prohorovDist_triangle {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    [OpensMeasurableSpace Q] (P₁ P₂ P₃ : MeasureTheory.ProbabilityMeasure Q) :
    prohorovDist P₁ P₃ ≤ prohorovDist P₁ P₂ + prohorovDist P₂ P₃ :=
  levyProkhorovDist_triangle _ _ _

/-- On a metric Borel space, the Prohorov distance vanishes if and only if the two probability
measures coincide. -/
@[simp] theorem prohorovDist_eq_zero_iff {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] (P₁ P₂ : MeasureTheory.ProbabilityMeasure Q) :
    prohorovDist P₁ P₂ = 0 ↔ P₁ = P₂ := by
  change dist (LevyProkhorov.ofMeasure P₁) (LevyProkhorov.ofMeasure P₂) = 0 ↔ P₁ = P₂
  rw [dist_eq_zero]
  exact ⟨fun h ↦ congrArg LevyProkhorov.toMeasure h, fun h ↦ congrArg LevyProkhorov.ofMeasure h⟩

/-- One-sided thickening upper bound for `prohorovDist` between probability measures. -/
theorem prohorovDist_le_of_forall_le {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    [OpensMeasurableSpace Q] (P₁ P₂ : MeasureTheory.ProbabilityMeasure Q) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ε : ℝ, ∀ E : Set Q, δ < ε → MeasurableSet E →
      (P₁ : MeasureTheory.Measure Q) E ≤
        (P₂ : MeasureTheory.Measure Q) (Metric.thickening ε E) + ENNReal.ofReal ε) :
    prohorovDist P₁ P₂ ≤ δ :=
  levyProkhorovDist_le_of_forall_le _ _ hδ h

/-- Infimum characterization of `prohorovDist` over positive tolerances `ε > 0` satisfying the
symmetric `ε`-thickening inequalities on all measurable sets. -/
theorem prohorovDist_eq_sInf {Q : Type*} [PseudoMetricSpace Q] [MeasurableSpace Q]
    (P₁ P₂ : MeasureTheory.ProbabilityMeasure Q) :
    prohorovDist P₁ P₂ =
      sInf {ε : ℝ | 0 < ε ∧ ∀ E : Set Q, MeasurableSet E →
        (P₂ : MeasureTheory.Measure Q) E ≤
          (P₁ : MeasureTheory.Measure Q) (Metric.thickening ε E) + ENNReal.ofReal ε ∧
        (P₁ : MeasureTheory.Measure Q) E ≤
          (P₂ : MeasureTheory.Measure Q) (Metric.thickening ε E) + ENNReal.ofReal ε} := by
  let S : Set ℝ := {ε : ℝ | 0 < ε ∧ ∀ E : Set Q, MeasurableSet E →
    (P₂ : Measure Q) E ≤ (P₁ : Measure Q) (Metric.thickening ε E) + ENNReal.ofReal ε ∧
    (P₁ : Measure Q) E ≤ (P₂ : Measure Q) (Metric.thickening ε E) + ENNReal.ofReal ε}
  have hS_ne : S.Nonempty := ⟨2, zero_lt_two, fun E _ ↦ ⟨
    (prob_le_one.trans (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2)).trans le_add_self,
    (prob_le_one.trans (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2)).trans le_add_self⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne fun ε hε ↦ ?_
    have hedist : levyProkhorovEDist (P₁ : Measure Q) (P₂ : Measure Q) ≤ ENNReal.ofReal ε := by
      refine sInf_le fun B hB ↦ ?_
      rw [ENNReal.toReal_ofReal hε.1.le]; exact ⟨(hε.2 B hB).2, (hε.2 B hB).1⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hedist).trans_eq
      (ENNReal.toReal_ofReal hε.1.le)
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := prohorovDist P₁ P₂ + δ
    have hε_pos : 0 < ε := add_pos_of_nonneg_of_pos (prohorovDist_nonneg P₁ P₂) hδ
    have hedist_lt : levyProkhorovEDist (P₁ : Measure Q) (P₂ : Measure Q) < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)]
      exact ENNReal.ofReal_lt_ofReal_iff hε_pos |>.mpr (lt_add_of_pos_right _ hδ)
    refine csInf_le ⟨0, fun _ hε ↦ hε.1.le⟩ ⟨hε_pos, fun E hE ↦ ?_⟩
    have h1 := left_measure_le_of_levyProkhorovEDist_lt hedist_lt hE
    have h2 := right_measure_le_of_levyProkhorovEDist_lt hedist_lt hE
    rw [ENNReal.toReal_ofReal hε_pos.le] at h1 h2; exact ⟨h2, h1⟩

/-- Along any filter `l`, `prohorovDist (P i) P₀ → 0` is equivalent to weak convergence
`P i → P₀` in `ProbabilityMeasure Q` on a separable metric Borel space. -/
theorem tendsto_prohorovDist_iff_tendsto_filter {Q ι : Type*} [MetricSpace Q] [SeparableSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {l : Filter ι}
    {P : ι → MeasureTheory.ProbabilityMeasure Q} {P₀ : MeasureTheory.ProbabilityMeasure Q} :
    Filter.Tendsto (fun i ↦ prohorovDist (P i) P₀) l (nhds 0) ↔
      Filter.Tendsto P l (nhds P₀) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Q)
  have heq : (fun i ↦ prohorovDist (P i) P₀) = (fun i ↦ dist (e (P i)) (e P₀)) := rfl
  rw [heq, ← tendsto_iff_dist_tendsto_zero]
  exact ⟨fun h ↦ by
      simpa only [Function.comp_def, e.symm_apply_apply] using
        (e.symm.continuous.tendsto (e P₀)).comp h,
    fun h ↦ (e.continuous.tendsto P₀).comp h⟩

/-- Sequential convergence in `prohorovDist` is equivalent to weak convergence in
`ProbabilityMeasure Q` on a separable metric Borel space. -/
theorem tendsto_prohorovDist_iff_tendsto {Q : Type*} [MetricSpace Q] [SeparableSpace Q]
    [MeasurableSpace Q] [BorelSpace Q]
    {P : ℕ → MeasureTheory.ProbabilityMeasure Q} {P₀ : MeasureTheory.ProbabilityMeasure Q} :
    Filter.Tendsto (fun n ↦ prohorovDist (P n) P₀) Filter.atTop (nhds 0) ↔
      Filter.Tendsto P Filter.atTop (nhds P₀) :=
  tendsto_prohorovDist_iff_tendsto_filter

end ProhorovMetric

/-! ### Multivariate Cumulative Distribution Function Characterization -/

section MultivariateCdf

/-- The joint cumulative distribution function of the canonical random vector `q ↦ q` under a
Borel probability measure `P` on `Q ⊆ EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def paramCdf {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (P : MeasureTheory.ProbabilityMeasure Q) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.multivariateCdf
    ((P.map Subtype.val : MeasureTheory.ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) x

/-- Definitional unfolding of `paramCdf`. -/
theorem paramCdf_def {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (P : MeasureTheory.ProbabilityMeasure Q) (x : EuclideanSpace ℝ (Fin d)) :
    paramCdf P x =
      ProbabilityTheory.multivariateCdf
        ((P.map Subtype.val : MeasureTheory.ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) x := rfl

/-- Evaluation of `paramCdf P x` as the `P`-probability of `{q : Q | ∀ i, q.1 i ≤ x i}`. -/
theorem paramCdf_eq_measureReal {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (P : MeasureTheory.ProbabilityMeasure Q) (x : EuclideanSpace ℝ (Fin d)) :
    paramCdf P x = (P : MeasureTheory.Measure Q).real {q : Q | ∀ i, q.1 i ≤ x i} := by
  rw [paramCdf_def, ProbabilityMeasure.toMeasure_map,
    multivariateCdf_map continuous_subtype_val.aemeasurable]

/-- `paramCdf P x` is always nonnegative. -/
theorem paramCdf_nonneg {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (P : MeasureTheory.ProbabilityMeasure Q) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ paramCdf P x := multivariateCdf_nonneg _ x

/-- `paramCdf P x` is always at most `1`. -/
theorem paramCdf_le_one {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (P : MeasureTheory.ProbabilityMeasure Q) (x : EuclideanSpace ℝ (Fin d)) :
    paramCdf P x ≤ 1 := multivariateCdf_le_one _ x

/-- `paramCdf P` is coordinatewise monotone nondecreasing. -/
theorem paramCdf_mono {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (P : MeasureTheory.ProbabilityMeasure Q) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : ∀ i, x i ≤ y i) : paramCdf P x ≤ paramCdf P y := multivariateCdf_mono _ hxy

/-- Coordinate-tuple (`Fin d → ℝ`) version of `paramCdf`. -/
@[expose] noncomputable def paramCdfPi {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (P : MeasureTheory.ProbabilityMeasure Q) (x : Fin d → ℝ) : ℝ :=
  paramCdf P (WithLp.toLp 2 x)

/-- Definitional unfolding of `paramCdfPi`. -/
theorem paramCdfPi_def {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (P : MeasureTheory.ProbabilityMeasure Q) (x : Fin d → ℝ) :
    paramCdfPi P x = paramCdf P (WithLp.toLp 2 x) := rfl

/-- Evaluation of `paramCdfPi P x` as the `P`-probability of `{q : Q | ∀ i, q.1 i ≤ x i}`. -/
theorem paramCdfPi_eq_measureReal {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (P : MeasureTheory.ProbabilityMeasure Q) (x : Fin d → ℝ) :
    paramCdfPi P x = (P : MeasureTheory.Measure Q).real {q : Q | ∀ i, q.1 i ≤ x i} := by
  rw [paramCdfPi_def, paramCdf_eq_measureReal]

/-- Weak convergence of probability measures on a subset `Q ⊆ E` along any countably generated
filter is equivalent to weak convergence of their pushforwards along `Q → E`. -/
theorem tendsto_map_subtypeVal_iff {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] {Q : Set E} {l : Filter ι}
    [l.IsCountablyGenerated]
    {P : ι → MeasureTheory.ProbabilityMeasure Q} {P₀ : MeasureTheory.ProbabilityMeasure Q} :
    Filter.Tendsto P l (nhds P₀) ↔
      Filter.Tendsto (fun i ↦ (P i).map Subtype.val) l (nhds (P₀.map Subtype.val)) := by
  constructor
  · intro h
    exact ((ProbabilityMeasure.continuous_map_of_measurable
      continuous_subtype_val measurable_subtype_coe).tendsto P₀).comp h
  · intro hmap
    refine MeasureTheory.tendsto_of_forall_isOpen_le_liminf' fun U hU ↦ ?_
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    have heq (μ : ProbabilityMeasure Q) :
        ((μ.map Subtype.val : ProbabilityMeasure E) : Measure E) V =
          (μ : Measure Q) (Subtype.val ⁻¹' V) := by
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply measurable_subtype_coe hV.measurableSet]
    simpa only [heq] using ProbabilityMeasure.le_liminf_measure_open_of_tendsto hmap hV

/-- On any subset `Q ⊆ EuclideanSpace ℝ (Fin d)`, sequential Prohorov convergence `P M → P₀` is
equivalent to pointwise convergence of `paramCdf (P M) x → paramCdf P₀ x` at all continuity
points `x` of `paramCdf P₀`. -/
theorem tendsto_prohorovDist_iff_tendsto_paramCdf {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    {P : ℕ → MeasureTheory.ProbabilityMeasure Q} {P₀ : MeasureTheory.ProbabilityMeasure Q} :
    Filter.Tendsto (fun M ↦ prohorovDist (P M) P₀) Filter.atTop (nhds 0) ↔
      ∀ x : EuclideanSpace ℝ (Fin d), ContinuousAt (paramCdf P₀) x →
        Filter.Tendsto (fun M ↦ paramCdf (P M) x) Filter.atTop (nhds (paramCdf P₀ x)) := by
  rw [tendsto_prohorovDist_iff_tendsto, tendsto_map_subtypeVal_iff,
    ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_multivariateCdf]; rfl

/-- Coordinate-tuple (`Fin d → ℝ`) characterization of sequential Prohorov convergence on
`Q ⊆ EuclideanSpace ℝ (Fin d)` via pointwise convergence of `paramCdfPi` at continuity points. -/
theorem tendsto_prohorovDist_iff_tendsto_paramCdfPi {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    {P : ℕ → MeasureTheory.ProbabilityMeasure Q} {P₀ : MeasureTheory.ProbabilityMeasure Q} :
    Filter.Tendsto (fun M ↦ prohorovDist (P M) P₀) Filter.atTop (nhds 0) ↔
      ∀ x : Fin d → ℝ, ContinuousAt (paramCdfPi P₀) x →
        Filter.Tendsto (fun M ↦ paramCdfPi (P M) x) Filter.atTop (nhds (paramCdfPi P₀ x)) := by
  rw [tendsto_prohorovDist_iff_tendsto_paramCdf]
  let e : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph
  have hcont_iff (x : Fin d → ℝ) :
      ContinuousAt (paramCdfPi P₀) x ↔ ContinuousAt (paramCdf P₀) (WithLp.toLp 2 x) :=
    ⟨fun hx ↦ by
      rw [show paramCdf P₀ = paramCdfPi P₀ ∘ e.symm from funext fun _ ↦ rfl]
      exact hx.comp e.symm.continuous.continuousAt,
     fun hy ↦ by
      rw [show paramCdfPi P₀ = paramCdf P₀ ∘ e from funext fun _ ↦ rfl]
      exact hy.comp e.continuous.continuousAt⟩
  refine ⟨fun h x hx ↦ h (WithLp.toLp 2 x) ((hcont_iff x).mp hx), fun h y hy ↦ ?_⟩
  have heq : y = WithLp.toLp 2 (WithLp.ofLp y) := rfl
  rw [heq] at hy ⊢; exact h (WithLp.ofLp y) ((hcont_iff (WithLp.ofLp y)).mpr hy)

end MultivariateCdf

/-! ### Dirac Measures and Topological / Metric Equivalences -/

section DiracAndEquivalences

/-- The Dirac point-mass probability measure at `q : Q`. -/
@[expose] noncomputable def diracProb {Q : Type*} [MeasurableSpace Q] (q : Q) :
    MeasureTheory.ProbabilityMeasure Q :=
  ⟨MeasureTheory.Measure.dirac q, MeasureTheory.Measure.dirac.isProbabilityMeasure⟩

/-- Definitional unfolding of `diracProb`. -/
theorem diracProb_def {Q : Type*} [MeasurableSpace Q] (q : Q) :
    diracProb q =
      ⟨MeasureTheory.Measure.dirac q, MeasureTheory.Measure.dirac.isProbabilityMeasure⟩ := rfl

/-- Coercion of `diracProb q` to `Measure Q` equals `Measure.dirac q`. -/
@[simp, grind =] theorem toMeasure_diracProb {Q : Type*} [MeasurableSpace Q] (q : Q) :
    (diracProb q : MeasureTheory.Measure Q) = MeasureTheory.Measure.dirac q := rfl

/-- Evaluation of `diracProb q` on a measurable set `E`. -/
theorem diracProb_apply {Q : Type*} [MeasurableSpace Q] (q : Q) {E : Set Q} (hE : MeasurableSet E) :
    (diracProb q : MeasureTheory.Measure Q) E = E.indicator 1 q := Measure.dirac_apply' q hE

/-- The Dirac map `q ↦ diracProb q` is injective whenever measurable sets separate points. -/
theorem injective_diracProb {Q : Type*} [MeasurableSpace Q] [MeasurableSpace.SeparatesPoints Q] :
    Function.Injective (diracProb (Q := Q)) := injective_diracProba

/-- The Dirac map `q ↦ diracProb q` is weakly continuous when open sets are measurable. -/
theorem continuous_diracProb {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q]
    [OpensMeasurableSpace Q] : Continuous (diracProb (Q := Q)) := continuous_diracProba

/-- Exact Prohorov distance between two Dirac probability measures:
`prohorovDist (diracProb q₁) (diracProb q₂) = min (dist q₁ q₂) 1`. -/
theorem prohorovDist_dirac_dirac {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (q₁ q₂ : Q) :
    prohorovDist (diracProb q₁) (diracProb q₂) = min (dist q₁ q₂) 1 := by
  refine le_antisymm ?_ ?_
  · refine prohorovDist_le_of_forall_le (diracProb q₁) (diracProb q₂)
      (le_min dist_nonneg zero_le_one) fun ε E hε hE ↦ ?_
    simp only [toMeasure_diracProb, Measure.dirac_apply' _ hE]
    by_cases hq₁ : q₁ ∈ E
    · rw [Set.indicator_of_mem hq₁, Pi.one_apply]
      by_cases hε1 : 1 < ε
      · exact le_add_of_le_right (ENNReal.one_le_ofReal.mpr hε1.le)
      · have hd : dist q₂ q₁ < ε := by
          rw [dist_comm]
          rcases min_cases (dist q₁ q₂) 1 with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · exact hmin ▸ hε
          · linarith
        rw [Measure.dirac_apply_of_mem (Metric.mem_thickening_iff.mpr ⟨q₁, hq₁, hd⟩)]
        exact le_self_add
    · rw [Set.indicator_of_notMem hq₁]; exact bot_le
  · by_contra hlt; push Not at hlt
    have hnonneg := prohorovDist_nonneg (diracProb q₁) (diracProb q₂)
    let c' : ℝ := (prohorovDist (diracProb q₁) (diracProb q₂) + min (dist q₁ q₂) 1) / 2
    have hc'_pos : 0 < c' := by dsimp only [c']; linarith
    have hc'_gt : prohorovDist (diracProb q₁) (diracProb q₂) < c' := by dsimp only [c']; linarith
    have hc'_lt : c' < min (dist q₁ q₂) 1 := by dsimp only [c']; linarith
    have hedist_lt :
        levyProkhorovEDist (Measure.dirac q₁) (Measure.dirac q₂) < ENNReal.ofReal c' := by
      rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)]
      exact (ENNReal.ofReal_lt_ofReal_iff hc'_pos).mpr hc'_gt
    have hbound :=
      left_measure_le_of_levyProkhorovEDist_lt hedist_lt (measurableSet_singleton q₁)
    rw [ENNReal.toReal_ofReal hc'_pos.le, Measure.dirac_apply_of_mem (mem_singleton q₁)] at hbound
    have hnot_mem : q₂ ∉ Metric.thickening c' ({q₁} : Set Q) := fun hmem ↦ by
      obtain ⟨z, hz, hdist⟩ := Metric.mem_thickening_iff.mp hmem
      rw [mem_singleton_iff.mp hz, dist_comm] at hdist
      exact not_lt_of_ge (min_le_left (dist q₁ q₂) 1) (hdist.trans hc'_lt)
    rw [Measure.dirac_apply' _ Metric.isOpen_thickening.measurableSet,
      Set.indicator_of_notMem hnot_mem, zero_add] at hbound
    exact not_lt_of_ge (ENNReal.one_le_ofReal.mp hbound)
      (hc'_lt.trans_le (min_le_right (dist q₁ q₂) 1))

/-- Explicit `ε`-`N` characterization of Cauchy sequences of Dirac measures in `prohorovDist`. -/
theorem cauchySeq_diracProb_iff_forall_lt {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] {q : ℕ → Q} :
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      prohorovDist (diracProb (q m)) (diracProb (q n)) < ε) ↔ CauchySeq q := by
  rw [Metric.cauchySeq_iff]; constructor
  · intro h ε hε; obtain ⟨N, hN⟩ := h (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn; rw [prohorovDist_dirac_dirac] at hlt
    rcases min_cases (dist (q m) (q n)) 1 with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact (hmin ▸ hlt).trans_le (min_le_left _ _)
    · linarith [hmin ▸ hlt, min_le_right ε (1 / 2 : ℝ)]
  · intro h ε hε; obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [prohorovDist_dirac_dirac]; exact (min_le_left _ _).trans_lt (hN m hm n hn)

/-- A sequence of Dirac measures is Cauchy in `LevyProkhorov (ProbabilityMeasure Q)` if and only
if the underlying sequence of points in `Q` is Cauchy. -/
theorem cauchySeq_diracProb_iff {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {q : ℕ → Q} :
    CauchySeq (fun n ↦ MeasureTheory.LevyProkhorov.ofMeasure (diracProb (q n))) ↔ CauchySeq q := by
  rw [Metric.cauchySeq_iff]; exact cauchySeq_diracProb_iff_forall_lt

/-- Hat-shaped bounded continuous tent function `x ↦ max 0 (1 - (n + 1) * dist x q)` on `Q`. -/
private noncomputable def tentBCF {Q : Type*} [PseudoMetricSpace Q] (q : Q) (n : ℕ) : Q →ᵇ ℝ where
  toFun x := max (0 : ℝ) (1 - ((n : ℝ) + 1) * dist x q)
  continuous_toFun := by fun_prop
  map_bounded' := by
    refine ⟨1, fun x y ↦ ?_⟩
    have hmem (z : Q) : max (0 : ℝ) (1 - ((n : ℝ) + 1) * dist z q) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one
        (by linarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * dist z q by positivity])⟩
    exact Real.dist_le_of_mem_Icc_01 (hmem x) (hmem y)

/-- `ProbabilityMeasure Q` is separable in the weak topology if and only if `Q` is separable. -/
theorem separableSpace_probabilityMeasure_iff {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] :
    SeparableSpace (MeasureTheory.ProbabilityMeasure Q) ↔ SeparableSpace Q := by
  constructor
  · intro _
    rcases isEmpty_or_nonempty Q with _ | ⟨⟨q₀⟩⟩
    · infer_instance
    · classical
      obtain ⟨D, hD_count, hD_dense⟩ :=
        TopologicalSpace.exists_countable_dense (ProbabilityMeasure Q)
      let P_cand : D × ℕ → Prop := fun p ↦
        ∃ q : Q, (1 / 2 : ℝ) < ∫ x, tentBCF q p.2 x ∂(p.1.1 : Measure Q)
      let pick : D × ℕ → Q := fun p ↦ if h : P_cand p then h.choose else q₀
      have : Countable D := hD_count.to_subtype
      refine ⟨⟨Set.range pick, Set.countable_range pick, Metric.dense_iff.mpr fun q δ hδ ↦ ?_⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2n_lt : 2 / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ hn_pos]; have h1 : 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn; nlinarith
      let U : Set (ProbabilityMeasure Q) := {μ | (1 / 2 : ℝ) < ∫ x, tentBCF q n x ∂(μ : Measure Q)}
      have hq_mem : diracProb q ∈ U := by
        change (1 / 2 : ℝ) < ∫ x, tentBCF q n x ∂(Measure.dirac q)
        rw [integral_dirac]
        simp only [tentBCF, BoundedContinuousFunction.coe_mk, dist_self, mul_zero, sub_zero]
        norm_num
      obtain ⟨μ, hμU, hμD⟩ := hD_dense.inter_open_nonempty U
        (isOpen_lt continuous_const
          (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (tentBCF q n)))
        ⟨diracProb q, hq_mem⟩
      let p : D × ℕ := (⟨μ, hμD⟩, n); have hp : P_cand p := ⟨q, hμU⟩
      have hpick_int : (1 / 2 : ℝ) < ∫ x, tentBCF (pick p) n x ∂(μ : Measure Q) := by
        rw [show pick p = hp.choose by simp only [pick, hp, ↓reduceDIte]]; exact hp.choose_spec
      refine ⟨pick p, Metric.mem_ball.mpr ?_, mem_range_self p⟩
      by_contra hge; push Not at hge
      have hsum_le : ∀ x : Q, tentBCF q n x + tentBCF (pick p) n x ≤ 1 := fun x ↦ by
        simp only [tentBCF, BoundedContinuousFunction.coe_mk]
        have htri : 2 ≤ ((n : ℝ) + 1) * dist x q + ((n : ℝ) + 1) * dist x (pick p) := by
          have h1 : 2 ≤ ((n : ℝ) + 1) * dist (pick p) q := by
            rw [mul_comm]; exact (div_le_iff₀ hn_pos).mp (h2n_lt.le.trans hge)
          have h2 : dist (pick p) q ≤ dist x (pick p) + dist x q :=
            dist_comm x (pick p) ▸ dist_triangle (pick p) x q
          nlinarith
        have hle1 (z : Q) : max (0 : ℝ) (1 - ((n : ℝ) + 1) * dist x z) ≤ 1 :=
          max_le zero_le_one (by linarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * dist x z by positivity])
        by_cases hxq : 1 ≤ ((n : ℝ) + 1) * dist x q
        · rw [max_eq_left (by linarith), zero_add]; exact hle1 (pick p)
        · push Not at hxq
          rw [max_eq_left (by linarith : 1 - ((n : ℝ) + 1) * dist x (pick p) ≤ 0), add_zero]
          exact hle1 q
      have hint_le :
          (∫ x, tentBCF q n x ∂(μ : Measure Q)) +
            (∫ x, tentBCF (pick p) n x ∂(μ : Measure Q)) ≤ 1 := by
        rw [← integral_add ((tentBCF q n).integrable _) ((tentBCF (pick p) n).integrable _)]
        calc ∫ x, (tentBCF q n x + tentBCF (pick p) n x) ∂(μ : Measure Q)
            ≤ ∫ _ : Q, (1 : ℝ) ∂(μ : Measure Q) :=
              integral_mono (((tentBCF q n).integrable _).add ((tentBCF (pick p) n).integrable _))
                (integrable_const (1 : ℝ)) hsum_le
          _ = 1 := by simp
      linarith [show (1 / 2 : ℝ) < ∫ x, tentBCF q n x ∂(μ : Measure Q) from hμU]
  · intro _; exact ProbabilityMeasure.instSeparableSpaceOfOpensMeasurableSpace Q

/-- Second-countability of a metric space whose universe is totally bounded. -/
private lemma secondCountable_of_totallyBounded_metric {Q : Type*} [MetricSpace Q]
    (htb : TotallyBounded (Set.univ : Set Q)) : SecondCountableTopology Q := by
  refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb ε hε
  exact ⟨t, ht_fin.countable, fun x ↦ let ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    ⟨y, hyt, (Metric.mem_ball.mp hxy).le⟩⟩

/-- Second-countability of a compact metric space. -/
private lemma secondCountable_of_compact_metric {Q : Type*} [MetricSpace Q] [CompactSpace Q] :
    SecondCountableTopology Q :=
  secondCountable_of_totallyBounded_metric isCompact_univ.totallyBounded

/-- Uniform small-complement closed-ball cover along a Cauchy sequence in
`LevyProkhorov (ProbabilityMeasure Q)`. -/
private lemma exists_closedBall_compl_le_of_cauchySeq_lp {Q : Type*} [MetricSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {u : ℕ → LevyProkhorov (ProbabilityMeasure Q)}
    (hu : CauchySeq u) {x : ℕ → Q} (hx : DenseRange x) {εr : ℝ} (hεr_pos : 0 < εr) (m : ℕ) :
    ∃ R : ℕ, ∀ n : ℕ,
      ((u n).toMeasure : Measure Q)
        (⋃ k ≤ R, Metric.closedBall (x k) ((1 / 2 : ℝ) ^ (m + 1)))ᶜ ≤
          ENNReal.ofReal (εr * (1 / 2 : ℝ) ^ (m + 1)) := by
  let P : ℕ → ProbabilityMeasure Q := fun n ↦ (u n).toMeasure
  let r1 : ℝ := (1 / 2 : ℝ) ^ (m + 1)
  let r2 : ℝ := (1 / 2 : ℝ) ^ (m + 2)
  let η : ℝ := min r2 (εr * r2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨Nm, hNm⟩ := Metric.cauchySeq_iff.mp hu η hη_pos
  have hR_each : ∀ j : Fin (Nm + 1), ∃ R : ℕ,
      (P j : Measure Q) (⋃ k ≤ R, Metric.ball (x k) r2)ᶜ ≤ ENNReal.ofReal η := fun j ↦ by
    have hiInter : (⋂ R : ℕ, (⋃ k ≤ R, Metric.ball (x k) r2)ᶜ) = ∅ := by
      rw [← compl_iUnion]
      suffices h_eq : (⋃ R : ℕ, ⋃ k ≤ R, Metric.ball (x k) r2) = Set.univ by rw [h_eq, compl_univ]
      refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
      obtain ⟨k, hk⟩ := hx.exists_dist_lt z (by positivity : 0 < r2)
      exact mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨k, le_rfl, by simpa [dist_comm] using hk⟩⟩
    have htend := tendsto_measure_iInter_atTop
      (s := fun R ↦ (⋃ k ≤ R, Metric.ball (x k) r2)ᶜ)
      (fun R ↦ (isOpen_iUnion fun (k : ℕ) ↦ isOpen_iUnion fun (_ : k ≤ R) ↦
        Metric.isOpen_ball).measurableSet.compl.nullMeasurableSet)
      (fun R₁ R₂ hR ↦ compl_subset_compl.mpr
        (iUnion₂_mono' fun k (hk : k ≤ R₁) ↦ ⟨k, hk.trans hR, Subset.rfl⟩))
      ⟨0, measure_ne_top (P j : Measure Q) _⟩
    rw [hiInter, measure_empty] at htend
    obtain ⟨R, hR⟩ := (tendsto_atTop_nhds.mp htend)
      (Set.Iio (ENNReal.ofReal η)) (ENNReal.ofReal_pos.mpr hη_pos) isOpen_Iio
    exact ⟨R, (hR R le_rfl).le⟩
  choose R_of hR_of using hR_each
  let Rm : ℕ := Finset.univ.sup R_of
  let Am : Set Q := ⋃ k ≤ Rm, Metric.ball (x k) r2
  let Fm : Set Q := ⋃ k ≤ Rm, Metric.closedBall (x k) r1
  have hr2_le_r1 : r2 ≤ r1 := by
    change (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (m + 1)
    rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]
  have hsum_r2 : r2 + r2 = r1 := by
    change (1 / 2 : ℝ) ^ (m + 2) + (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ (m + 1)
    rw [pow_succ]; ring
  have hthick_sub : Metric.thickening η Fmᶜ ⊆ Amᶜ := fun z hz hzA ↦ by
    obtain ⟨y, hyFc, hyz⟩ := Metric.mem_thickening_iff.mp hz
    rcases mem_iUnion₂.mp hzA with ⟨k, hkR, hzk⟩
    apply hyFc; refine mem_iUnion₂.mpr ⟨k, hkR, Metric.mem_closedBall.mpr ?_⟩
    have hyz' : dist y z < r2 := by rw [dist_comm]; exact hyz.trans_le (min_le_left _ _)
    linarith [dist_triangle y z (x k), Metric.mem_ball.mp hzk]
  have hP_Am : ∀ j ≤ Nm, (P j : Measure Q) Amᶜ ≤ ENNReal.ofReal η := fun j hj ↦ by
    let j' : Fin (Nm + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (measure_mono (compl_subset_compl.mpr (iUnion₂_mono' fun k (hk : k ≤ R_of j') ↦
      ⟨k, hk.trans (Finset.le_sup (f := R_of) (Finset.mem_univ j')), Subset.rfl⟩))).trans (hR_of j')
  refine ⟨Rm, fun n ↦ ?_⟩
  by_cases hn : n ≤ Nm
  · calc (P n : Measure Q) Fmᶜ ≤ (P n : Measure Q) Amᶜ := measure_mono (compl_subset_compl.mpr
          (iUnion₂_mono fun k _ ↦ Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall hr2_le_r1)))
      _ ≤ ENNReal.ofReal η := hP_Am n hn
      _ ≤ ENNReal.ofReal (εr * r1) := by gcongr; have : η ≤ εr * r2 := min_le_right _ _; nlinarith
  · have hdist_lt : dist (u Nm) (u n) < η := hNm Nm le_rfl n (Nat.le_of_not_ge hn)
    have hedist_lt :
        levyProkhorovEDist (P Nm : Measure Q) (P n : Measure Q) < ENNReal.ofReal η := by
      rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist] at hdist_lt
      exact (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).mpr hdist_lt
    have hright := right_measure_le_of_levyProkhorovEDist_lt (B := Fmᶜ) hedist_lt
      ((Set.finite_le_nat Rm).isClosed_biUnion
        fun _ _ ↦ Metric.isClosed_closedBall).measurableSet.compl
    rw [ENNReal.toReal_ofReal hη_pos.le] at hright
    calc (P n : Measure Q) Fmᶜ
        ≤ (P Nm : Measure Q) (Metric.thickening η Fmᶜ) + ENNReal.ofReal η := hright
      _ ≤ (P Nm : Measure Q) Amᶜ + ENNReal.ofReal η := add_le_add (measure_mono hthick_sub) le_rfl
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add (hP_Am Nm le_rfl) le_rfl
      _ = ENNReal.ofReal (η + η) := (ENNReal.ofReal_add hη_pos.le hη_pos.le).symm
      _ ≤ ENNReal.ofReal (εr * r1) := by
        gcongr; have hle : η ≤ εr * r2 := min_le_right _ _; rw [← hsum_r2, mul_add]; linarith

/-- Any Cauchy sequence in `LevyProkhorov (ProbabilityMeasure Q)` over a complete separable
metric Borel space is tight. -/
private lemma isTightMeasureSet_range_of_cauchySeq_lp {Q : Type*} [MetricSpace Q]
    [CompleteSpace Q] [SeparableSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {u : ℕ → LevyProkhorov (ProbabilityMeasure Q)} (hu : CauchySeq u) :
    IsTightMeasureSet
      {((μ : ProbabilityMeasure Q) : Measure Q) | μ ∈ range fun n ↦ (u n).toMeasure} := by
  let P : ℕ → ProbabilityMeasure Q := fun n ↦ (u n).toMeasure
  have : Nonempty Q := (P 0).nonempty
  let x : ℕ → Q := TopologicalSpace.denseSeq Q
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε_pos
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨∅, isCompact_empty, ?_⟩; rintro _ ⟨μ, -, rfl⟩; simpa using hε1
  · obtain ⟨εnn, hεnn_pos, hεnn_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε_pos
    have hεr_pos : 0 < (εnn : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hεnn_pos)
    let r1 : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 1)
    choose R hR_bound using
      exists_closedBall_compl_le_of_cauchySeq_lp hu (TopologicalSpace.denseRange_denseSeq Q) hεr_pos
    let K : Set Q := ⋂ m : ℕ, ⋃ k ≤ R m, Metric.closedBall (x k) (r1 m)
    have hK_tb : TotallyBounded K := by
      rw [Metric.totallyBounded_iff]; intro δ hδ
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
      refine ⟨x '' Set.Iic (R m), (Set.finite_Iic (R m)).image x, fun z hz ↦ ?_⟩
      rcases mem_iUnion₂.mp (mem_iInter.mp hz m) with ⟨k, hkR, hzk⟩
      refine mem_iUnion₂.mpr ⟨x k, ⟨k, hkR, rfl⟩, Metric.mem_ball.mpr ?_⟩
      have hle : r1 m ≤ (1 / 2 : ℝ) ^ m := by
        change (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m
        rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
      exact (Metric.mem_closedBall.mp hzk).trans_lt (hle.trans_lt hm)
    refine ⟨K, hK_tb.isCompact_of_isClosed (isClosed_iInter fun m ↦
      (Set.finite_le_nat (R m)).isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall), ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [show Kᶜ = ⋃ m : ℕ, (⋃ k ≤ R m, Metric.closedBall (x k) (r1 m))ᶜ from compl_iInter _]
    have hterm (m : ℕ) : ENNReal.ofReal ((εnn : ℝ) * r1 m) =
        ENNReal.ofReal (εnn : ℝ) * (1 / 2 : ℝ≥0∞) ^ (m + 1) := by
      rw [ENNReal.ofReal_mul hεr_pos.le, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    calc (P n : Measure Q) (⋃ m : ℕ, (⋃ k ≤ R m, Metric.closedBall (x k) (r1 m))ᶜ)
        ≤ ∑' m : ℕ, (P n : Measure Q) (⋃ k ≤ R m, Metric.closedBall (x k) (r1 m))ᶜ :=
          measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((εnn : ℝ) * r1 m) := by gcongr with m; exact hR_bound m n
      _ = ENNReal.ofReal (εnn : ℝ) * ∑' m : ℕ, ((1 / 2 : ℝ≥0∞) ^ (m + 1)) := by
          simp_rw [hterm, ENNReal.tsum_mul_left]
      _ = (εnn : ℝ≥0∞) := by
          rw [ENNReal.tsum_geometric_add_one, one_div, ← ENNReal.inv_two_add_inv_two,
            ENNReal.add_sub_cancel_right (by simp), ENNReal.mul_inv_cancel (by simp) (by simp),
            mul_one, ENNReal.ofReal_coe_nnreal]
      _ ≤ ε := hεnn_lt.le

/-- `LevyProkhorov (ProbabilityMeasure Q)` is a complete metric space if and only if `Q` is
complete. -/
theorem completeSpace_levyProkhorov_iff {Q : Type*} [MetricSpace Q] [SeparableSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] :
    CompleteSpace (MeasureTheory.LevyProkhorov (MeasureTheory.ProbabilityMeasure Q)) ↔
      CompleteSpace Q := by
  constructor
  · intro _
    refine Metric.complete_of_cauchySeq_tendsto fun q hq ↦ ?_
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_diracProb_iff.mpr hq)
    let P : ProbabilityMeasure Q := L.toMeasure
    have hP : Tendsto (fun n ↦ diracProb (q n)) atTop (𝓝 P) :=
      ((LevyProkhorov.probabilityMeasureHomeomorph (Ω := Q)).symm.continuous.tendsto L).comp hL
    choose N hN using fun k : ℕ ↦ Metric.cauchySeq_iff.mp hq (1 / ((k : ℝ) + 1)) (by positivity)
    let B : ℕ → Set Q := fun k ↦ Metric.closedBall (q (N k)) (1 / ((k : ℝ) + 1))
    have hPB_one : ∀ k : ℕ, (P : Measure Q) (B k) = 1 := fun k ↦ by
      refine le_antisymm prob_le_one ?_
      have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP
        (F := B k) Metric.isClosed_closedBall
      have htend : Tendsto (fun n ↦ (diracProb (q n) : Measure Q) (B k)) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop (N k)] with n hn
          exact (Measure.dirac_apply_of_mem
            (Metric.mem_closedBall.mpr (hN k n hn (N k) le_rfl).le)).symm)
      rwa [htend.limsup_eq] at hlim
    have hinter_ne : (⋂ k : ℕ, B k).Nonempty := by
      refine MeasureTheory.nonempty_of_measure_ne_zero (μ := (P : Measure Q)) fun hzero ↦ ?_
      have hcompl_zero : (P : Measure Q) (⋂ k : ℕ, B k)ᶜ = 0 := by
        rw [compl_iInter]; refine measure_iUnion_null fun (k : ℕ) ↦ ?_
        rw [measure_compl Metric.isClosed_closedBall.measurableSet (measure_ne_top _ _),
          measure_univ, hPB_one k, tsub_self]
      have huniv := measure_compl (μ := (P : Measure Q)) (s := ⋂ k : ℕ, B k)
        (MeasurableSet.iInter fun (_ : ℕ) ↦ Metric.isClosed_closedBall.measurableSet)
        (measure_ne_top (P : Measure Q) _)
      rw [hzero, hcompl_zero, measure_univ, tsub_zero] at huniv; exact one_ne_zero huniv.symm
    obtain ⟨q₀, hq₀⟩ := hinter_ne
    refine ⟨q₀, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have h2k_lt : 2 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk; nlinarith
    refine ⟨N k, fun n hn ↦ ?_⟩
    have h1 : dist (q n) (q (N k)) < 1 / ((k : ℝ) + 1) := hN k n hn (N k) le_rfl
    have h2 : dist (q (N k)) q₀ ≤ 1 / ((k : ℝ) + 1) := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (mem_iInter.mp hq₀ k)
    calc dist (q n) q₀ ≤ dist (q n) (q (N k)) + dist (q (N k)) q₀ := dist_triangle _ _ _
      _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_lt_add_of_lt_of_le h1 h2
      _ = 2 / ((k : ℝ) + 1) := by ring
      _ < ε := h2k_lt
  · intro _
    let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Q)
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    let P : ℕ → ProbabilityMeasure Q := fun n ↦ (u n).toMeasure
    have hcomp_img : IsCompact (e '' closure (range P)) :=
      (isCompact_closure_of_isTightMeasureSet
        (isTightMeasureSet_range_of_cauchySeq_lp hu)).image e.continuous
    have hsub : closure (range u) ⊆ e '' closure (range P) := closure_minimal (by
      rintro _ ⟨n, rfl⟩; exact ⟨P n, subset_closure (mem_range_self n), e.apply_symm_apply (u n)⟩)
      hcomp_img.isClosed
    obtain ⟨L, -, φ, hφ_mono, hφ_lim⟩ :=
      (hcomp_img.of_isClosed_subset isClosed_closure hsub).isSeqCompact
        (fun n ↦ subset_closure (mem_range_self n))
    exact ⟨L, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop hφ_lim⟩

/-- Sequential Cauchy convergence in `prohorovDist` holds for every `prohorovDist`-Cauchy
sequence in `ProbabilityMeasure Q` if and only if `Q` is complete. -/
theorem cauchySeq_prohorovDist_convergent_iff_completeSpace {Q : Type*} [MetricSpace Q]
    [SeparableSpace Q] [MeasurableSpace Q] [BorelSpace Q] :
    (∀ P : ℕ → MeasureTheory.ProbabilityMeasure Q,
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, prohorovDist (P m) (P n) < ε) →
        ∃ P₀ : MeasureTheory.ProbabilityMeasure Q,
          Filter.Tendsto (fun n ↦ prohorovDist (P n) P₀) Filter.atTop (nhds 0)) ↔
      CompleteSpace Q := by
  rw [← completeSpace_levyProkhorov_iff]; constructor
  · intro h; refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨P₀, hP₀⟩ := h (fun n ↦ (u n).toMeasure) (Metric.cauchySeq_iff.mp hu)
    exact ⟨LevyProkhorov.ofMeasure P₀, tendsto_iff_dist_tendsto_zero.mpr hP₀⟩
  · intro _ P hP
    have hc : CauchySeq (fun n ↦ LevyProkhorov.ofMeasure (P n)) := Metric.cauchySeq_iff.mpr hP
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨L.toMeasure, tendsto_iff_dist_tendsto_zero.mp hL⟩

/-- `ProbabilityMeasure Q` is compact in the weak topology if and only if `Q` is compact. -/
theorem compactSpace_probabilityMeasure_iff {Q : Type*} [MetricSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] :
    CompactSpace (MeasureTheory.ProbabilityMeasure Q) ↔ CompactSpace Q := by
  constructor
  · intro _
    rcases isEmpty_or_nonempty Q with _ | ⟨⟨q₀⟩⟩
    · infer_instance
    · have htb : TotallyBounded (Set.univ : Set Q) := by
        by_contra hnot_tb; rw [Metric.totallyBounded_iff] at hnot_tb; push Not at hnot_tb
        obtain ⟨ε, hε, hno_fin⟩ := hnot_tb
        classical
        have hstep : ∀ L : List Q, ∃ z : Q, ∀ y ∈ L, ε ≤ dist z y := fun L ↦ by
          obtain ⟨z, -, hz⟩ := Set.not_subset.mp (hno_fin L.toFinset L.toFinset.finite_toSet)
          refine ⟨z, fun y hy ↦ ?_⟩; by_contra hlt; push Not at hlt
          exact hz (mem_iUnion₂.mpr ⟨y, List.mem_toFinset.mpr hy, Metric.mem_ball.mpr hlt⟩)
        let f : ℕ → List Q := fun n ↦ Nat.iterate (fun L ↦ L ++ [(hstep L).choose]) n []
        have hf_len : ∀ n : ℕ, (f n).length = n := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ih => dsimp only [f]; rw [Function.iterate_succ_apply']; simpa [f] using ih
        have hf_pair : ∀ n : ℕ, (f n).Pairwise (fun x y ↦ ε ≤ dist x y) := fun n ↦ by
          induction n with
          | zero => simp [f]
          | succ n ih =>
            rw [show f (n + 1) = f n ++ [(hstep (f n)).choose] from
              Function.iterate_succ_apply' _ n []]
            exact List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _,
              fun x hx _ hy ↦ List.mem_singleton.mp hy ▸
                by rw [dist_comm]; exact (hstep (f n)).choose_spec x hx⟩
        have hf_get : ∀ m n : ℕ, (hm : m < n) →
            (f n)[m]'(by rw [hf_len]; exact hm) =
              (f m.succ)[m]'(by rw [hf_len]; exact Nat.lt_succ_self m) := fun m n hm ↦ by
          induction n with
          | zero => omega
          | succ n ih =>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
            · simp only [show f (n + 1) = f n ++ [(hstep (f n)).choose] from
                Function.iterate_succ_apply' _ n []]
              rw [List.getElem_append_left (by rw [hf_len]; exact hlt)]; exact ih hlt
            · rfl
        let q : ℕ → Q := fun n ↦ (f (n + 1))[n]'(by rw [hf_len]; exact Nat.lt_succ_self n)
        have hq_sep : ∀ i j : ℕ, i ≠ j → ε ≤ dist (q i) (q j) := fun i j hij ↦ by
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · simpa only [q, hf_get i (j + 1) (by omega)] using List.pairwise_iff_getElem.mp
              (hf_pair (j + 1)) i j (by rw [hf_len]; omega) (by rw [hf_len]; omega) hlt
          · exact absurd rfl hij
          · rw [dist_comm]
            simpa only [q, hf_get j (i + 1) (by omega)] using List.pairwise_iff_getElem.mp
              (hf_pair (i + 1)) j i (by rw [hf_len]; omega) (by rw [hf_len]; omega) hgt
        have hrange_closed : IsClosed (Set.range q) := by
          rw [← closure_subset_iff_isClosed]; intro z hz
          obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (half_pos hε)
          by_cases hzk : z = q k
          · exact ⟨k, hzk.symm⟩
          · obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp hz _
              (lt_min (dist_pos.mpr hzk) (half_pos hε))
            have hjk : j ≠ k := fun heq ↦ lt_irrefl _ (heq ▸ hj |>.trans_le (min_le_left _ _))
            have htri := dist_triangle (q j) z (q k); rw [dist_comm (q j) z] at htri
            exact absurd (hq_sep j k hjk)
              (not_le.mpr (by linarith [hj.trans_le (min_le_right _ _)]))
        let 𝒰 : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
        obtain ⟨P, -, hP⟩ := isCompact_univ.ultrafilter_le_nhds
          (𝒰.map (fun n ↦ diracProb (q n))) (by simp)
        have hP_tendsto : Tendsto (fun n ↦ diracProb (q n)) 𝒰 (𝓝 P) := hP
        have hsingle_zero : ∀ k : ℕ, (P : Measure Q) {q k} = 0 := fun k ↦ by
          refine nonpos_iff_eq_zero.mp ?_
          have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP_tendsto
            (G := Metric.ball (q k) (ε / 2)) Metric.isOpen_ball
          have htend :
              Tendsto (fun n ↦ (diracProb (q n) : Measure Q) (Metric.ball (q k) (ε / 2)))
                𝒰 (𝓝 0) := tendsto_const_nhds.congr' (by
            filter_upwards [Ultrafilter.of_le Filter.atTop (Ioi_mem_atTop k)] with n hn
            have hnot : q n ∉ Metric.ball (q k) (ε / 2) := fun hmem ↦
              not_lt_of_ge (hq_sep n k (ne_of_gt hn))
                ((Metric.mem_ball.mp hmem).trans (half_lt_self hε))
            rw [toMeasure_diracProb, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
              Set.indicator_of_notMem hnot])
          rw [htend.liminf_eq] at hlim
          exact (measure_mono
            (Set.singleton_subset_iff.mpr (Metric.mem_ball_self (half_pos hε)))).trans hlim
        have hrange_one : 1 ≤ (P : Measure Q) (Set.range q) := by
          have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP_tendsto
            (F := Set.range q) hrange_closed
          have htend : Tendsto (fun n ↦ (diracProb (q n) : Measure Q) (Set.range q)) 𝒰 (𝓝 1) :=
            tendsto_const_nhds.congr'
              (Eventually.of_forall fun n ↦ (Measure.dirac_apply_of_mem (mem_range_self n)).symm)
          rwa [htend.limsup_eq] at hlim
        rw [Set.range_eq_iUnion, measure_iUnion_null hsingle_zero] at hrange_one
        exact not_le_of_gt zero_lt_one hrange_one
      have : SecondCountableTopology Q := secondCountable_of_totallyBounded_metric htb
      have : SeparableSpace Q := TopologicalSpace.SecondCountableTopology.to_separableSpace
      have : CompactSpace (LevyProkhorov (ProbabilityMeasure Q)) :=
        (LevyProkhorov.probabilityMeasureHomeomorph (Ω := Q)).compactSpace
      have : CompleteSpace (LevyProkhorov (ProbabilityMeasure Q)) :=
        completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
      have : CompleteSpace Q := completeSpace_levyProkhorov_iff.mp inferInstance
      exact isCompact_univ_iff.mp (htb.isCompact_of_isClosed isClosed_univ)
  · intro _; infer_instance

/-- Every sequence in `ProbabilityMeasure Q` over a compact metric Borel space `Q` admits a
subsequence converging in `prohorovDist`. -/
theorem exists_subseq_tendsto_prohorovDist {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (P : ℕ → MeasureTheory.ProbabilityMeasure Q) :
    ∃ P₀ : MeasureTheory.ProbabilityMeasure Q, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (fun k ↦ prohorovDist (P (φ k)) P₀) Filter.atTop (nhds 0) := by
  have : SecondCountableTopology Q := secondCountable_of_compact_metric
  have : SeparableSpace Q := TopologicalSpace.SecondCountableTopology.to_separableSpace
  have : MetrizableSpace (ProbabilityMeasure Q) :=
    MeasureTheory.instMetrizableSpaceProbabilityMeasure Q
  obtain ⟨P₀, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ mem_univ (P n))
  exact ⟨P₀, φ, hφ_mono, tendsto_prohorovDist_iff_tendsto.mpr hφ_lim⟩

end DiracAndEquivalences

/-! ### Real Simplex and Rational Dirac Mixtures -/

section RealSimplexAndMixtures

/-- The `(M - 1)`-dimensional real probability simplex in `Fin M → ℝ`. -/
@[expose] def realSimplex (M : ℕ) : Set (Fin M → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

/-- Definitional unfolding of `realSimplex`. -/
theorem realSimplex_def (M : ℕ) :
    realSimplex M = {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1} :=
  rfl

/-- Membership characterization for `realSimplex M`. -/
@[simp, grind =] theorem mem_realSimplex_iff {M : ℕ} {p : Fin M → ℝ} :
    p ∈ realSimplex M ↔ (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 := Iff.rfl

/-- `realSimplex M` is closed in `Fin M → ℝ`. -/
theorem isClosed_realSimplex (M : ℕ) : IsClosed (realSimplex M) := by
  have heq : realSimplex M = (⋂ j : Fin M, {p : Fin M → ℝ | 0 ≤ p j}) ∩
      {p : Fin M → ℝ | ∑ j : Fin M, p j = 1} := by ext p; simp
  have hsum : Continuous (fun p : Fin M → ℝ ↦ ∑ j : Fin M, p j) := by
    have h (s : Finset (Fin M)) : Continuous (fun p : Fin M → ℝ ↦ ∑ j ∈ s, p j) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        exact ((continuous_apply a).add ih).congr fun p ↦ (Finset.sum_insert ha).symm
    exact h Finset.univ
  rw [heq]; exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_eq hsum continuous_const)

/-- `realSimplex M` is compact in `Fin M → ℝ`. -/
theorem isCompact_realSimplex (M : ℕ) : IsCompact (realSimplex M) := by
  have hsub : realSimplex M ⊆ Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc (0 : ℝ) 1) :=
    fun p hp j _ ↦ ⟨hp.1 j, hp.2 ▸ Finset.single_le_sum (fun i _ ↦ hp.1 i) (Finset.mem_univ j)⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_realSimplex M) hsub

/-- `realSimplex M` is convex over `ℝ`. -/
theorem convex_realSimplex (M : ℕ) : Convex ℝ (realSimplex M) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hp.1 j)) (mul_nonneg hb (hq.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]; linarith

/-- `realSimplex M` is nonempty whenever `0 < M`. -/
theorem nonempty_realSimplex {M : ℕ} (hM : 0 < M) : (realSimplex M).Nonempty := by
  classical
  let j₀ : Fin M := ⟨0, hM⟩
  refine ⟨Pi.single j₀ 1, fun j ↦ ?_, by simp⟩
  by_cases hj : j = j₀
  · subst hj; simp
  · simp [hj]

/-- Finite convex combination of Dirac measures at `nodes : Fin M → Q` with simplex weights
`p ∈ realSimplex M`, packaged as a `ProbabilityMeasure Q`. -/
@[expose] noncomputable def diracMixture {Q : Type*} [MeasurableSpace Q] {M : ℕ}
    (nodes : Fin M → Q) (p : Fin M → ℝ) (hp : p ∈ realSimplex M) :
    MeasureTheory.ProbabilityMeasure Q :=
  ⟨MeasureTheory.weightedDiracSum nodes p,
    MeasureTheory.isProbabilityMeasure_weightedDiracSum nodes hp.1 hp.2⟩

/-- Definitional unfolding of `diracMixture`. -/
theorem diracMixture_def {Q : Type*} [MeasurableSpace Q] {M : ℕ}
    (nodes : Fin M → Q) (p : Fin M → ℝ) (hp : p ∈ realSimplex M) :
    diracMixture nodes p hp =
      ⟨MeasureTheory.weightedDiracSum nodes p,
        MeasureTheory.isProbabilityMeasure_weightedDiracSum nodes hp.1 hp.2⟩ := rfl

/-- Coercion of `diracMixture nodes p hp` to `Measure Q` equals `weightedDiracSum nodes p`. -/
@[simp, grind =] theorem toMeasure_diracMixture {Q : Type*} [MeasurableSpace Q] {M : ℕ}
    (nodes : Fin M → Q) (p : Fin M → ℝ) (hp : p ∈ realSimplex M) :
    (diracMixture nodes p hp : MeasureTheory.Measure Q) =
      MeasureTheory.weightedDiracSum nodes p := rfl

/-- Evaluation of `diracMixture nodes p hp` on a measurable set `A`. -/
theorem diracMixture_apply {Q : Type*} [MeasurableSpace Q] {M : ℕ}
    (nodes : Fin M → Q) (p : Fin M → ℝ) (hp : p ∈ realSimplex M)
    {A : Set Q} (hA : MeasurableSet A) :
    (diracMixture nodes p hp : MeasureTheory.Measure Q) A =
      ∑ j : Fin M, ENNReal.ofReal (p j) * A.indicator 1 (nodes j) :=
  MeasureTheory.weightedDiracSum_apply nodes p hA

/-- Bochner integral of a strongly measurable function against `diracMixture`. -/
theorem integral_diracMixture {Q E : Type*} [MeasurableSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {M : ℕ}
    (nodes : Fin M → Q) (p : Fin M → ℝ) (hp : p ∈ realSimplex M)
    {f : Q → E} (hf : StronglyMeasurable f) :
    ∫ q, f q ∂(diracMixture nodes p hp) = ∑ j : Fin M, p j • f (nodes j) :=
  MeasureTheory.integral_weightedDiracSum_of_nonneg' nodes hp.1 hf

/-- Bochner integral of a continuous function against `diracMixture` when open sets are
measurable. -/
theorem integral_diracMixture_of_continuous {Q E : Type*} [TopologicalSpace Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopologyEither Q E] {M : ℕ}
    (nodes : Fin M → Q) (p : Fin M → ℝ) (hp : p ∈ realSimplex M)
    {f : Q → E} (hf : Continuous f) :
    ∫ q, f q ∂(diracMixture nodes p hp) = ∑ j : Fin M, p j • f (nodes j) :=
  integral_diracMixture nodes p hp hf.stronglyMeasurable

/-- The weight-to-measure map `p ↦ diracMixture nodes p.1 p.2` on `realSimplex M` is weakly
continuous. -/
theorem continuous_diracMixture_weights {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] {M : ℕ} (nodes : Fin M → Q) :
    Continuous (fun p : realSimplex M ↦ diracMixture nodes p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro p₀
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have heq (p : realSimplex M) :
      ∫ q, f q ∂(diracMixture nodes p.1 p.2 : Measure Q) = ∑ j : Fin M, p.1 j * f (nodes j) := by
    simpa [smul_eq_mul] using integral_diracMixture_of_continuous nodes p.1 p.2 f.continuous
  simp_rw [heq]
  have hcont : Continuous (fun p : realSimplex M ↦ ∑ j : Fin M, p.1 j * f (nodes j)) := by
    have h (s : Finset (Fin M)) :
        Continuous (fun p : realSimplex M ↦ ∑ j ∈ s, p.1 j * f (nodes j)) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have h1 := (((continuous_apply a).comp continuous_subtype_val).mul
          (continuous_const : Continuous fun _ : realSimplex M ↦ f (nodes a))).add ih
        exact h1.congr fun p ↦ by simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply,
          Finset.sum_insert ha]
    exact h Finset.univ
  exact hcont.continuousAt

/-- The set of all probability measures supported on `nodes : Fin M → Q` with weights in
`realSimplex M`. -/
@[expose] noncomputable def diracMixtureSet {Q : Type*} [MeasurableSpace Q] {M : ℕ}
    (nodes : Fin M → Q) : Set (MeasureTheory.ProbabilityMeasure Q) :=
  Set.range (fun p : realSimplex M ↦ diracMixture nodes p.1 p.2)

/-- `diracMixtureSet nodes` is weakly compact in `ProbabilityMeasure Q`. -/
theorem isCompact_diracMixtureSet {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] {M : ℕ} (nodes : Fin M → Q) : IsCompact (diracMixtureSet nodes) := by
  have : CompactSpace (realSimplex M) := isCompact_iff_compactSpace.mp (isCompact_realSimplex M)
  exact isCompact_range (continuous_diracMixture_weights nodes)

/-- `diracMixtureSet nodes` is nonempty whenever `0 < M`. -/
theorem nonempty_diracMixtureSet {Q : Type*} [MeasurableSpace Q] {M : ℕ}
    (nodes : Fin M → Q) (hM : 0 < M) : (diracMixtureSet nodes).Nonempty :=
  let ⟨p, hp⟩ := nonempty_realSimplex hM; ⟨diracMixture nodes p hp, ⟨⟨p, hp⟩, rfl⟩⟩

/-- The set of finite convex combinations of Dirac measures at nodes in `Q_d` with rational
weights summing to `1`. -/
@[expose] def rationalDiracMixtures {Q : Type*} [MeasurableSpace Q] (Q_d : Set Q) :
    Set (MeasureTheory.ProbabilityMeasure Q) :=
  {P | ∃ (M : ℕ) (nodes : Fin M → Q) (r : Fin M → ℚ)
    (hp : (fun j ↦ (r j : ℝ)) ∈ realSimplex M),
    (∀ j, nodes j ∈ Q_d) ∧ P = diracMixture nodes (fun j ↦ (r j : ℝ)) hp}

/-- Definitional unfolding of `rationalDiracMixtures`. -/
theorem rationalDiracMixtures_def {Q : Type*} [MeasurableSpace Q] (Q_d : Set Q) :
    rationalDiracMixtures Q_d =
      {P | ∃ (M : ℕ) (nodes : Fin M → Q) (r : Fin M → ℚ)
        (hp : (fun j ↦ (r j : ℝ)) ∈ realSimplex M),
        (∀ j, nodes j ∈ Q_d) ∧ P = diracMixture nodes (fun j ↦ (r j : ℝ)) hp} := rfl

/-- The set of rational-weight Dirac mixtures supported on the first `M` nodes of a sequence
`q_seq : ℕ → Q`. -/
@[expose] def prefixRationalDiracMixtures {Q : Type*} [MeasurableSpace Q]
    (q_seq : ℕ → Q) (M : ℕ) : Set (MeasureTheory.ProbabilityMeasure Q) :=
  {P | ∃ (r : Fin M → ℚ) (hp : (fun j ↦ (r j : ℝ)) ∈ realSimplex M),
    P = diracMixture (fun j : Fin M ↦ q_seq j.1) (fun j ↦ (r j : ℝ)) hp}

/-- Definitional unfolding of `prefixRationalDiracMixtures`. -/
theorem prefixRationalDiracMixtures_def {Q : Type*} [MeasurableSpace Q]
    (q_seq : ℕ → Q) (M : ℕ) :
    prefixRationalDiracMixtures q_seq M =
      {P | ∃ (r : Fin M → ℚ) (hp : (fun j ↦ (r j : ℝ)) ∈ realSimplex M),
        P = diracMixture (fun j : Fin M ↦ q_seq j.1) (fun j ↦ (r j : ℝ)) hp} := rfl

/-- Every measure in `prefixRationalDiracMixtures q_seq M` belongs to
`rationalDiracMixtures (Set.range q_seq)`. -/
theorem prefixRationalDiracMixtures_subset_rationalDiracMixtures {Q : Type*} [MeasurableSpace Q]
    (q_seq : ℕ → Q) (M : ℕ) :
    prefixRationalDiracMixtures q_seq M ⊆ rationalDiracMixtures (Set.range q_seq) :=
  fun _ ⟨r, hp, hP⟩ ↦ ⟨M, fun j : Fin M ↦ q_seq j.1, r, hp, fun j ↦ mem_range_self j.1, hP⟩

/-- The set of real-weight Dirac mixtures supported on the first `M` nodes of a sequence
`q_seq : ℕ → Q`. -/
@[expose] noncomputable def prefixDiracMixtures {Q : Type*} [MeasurableSpace Q]
    (q_seq : ℕ → Q) (M : ℕ) : Set (MeasureTheory.ProbabilityMeasure Q) :=
  diracMixtureSet (fun j : Fin M ↦ q_seq j.1)

/-- Definitional unfolding of `prefixDiracMixtures`. -/
theorem prefixDiracMixtures_def {Q : Type*} [MeasurableSpace Q] (q_seq : ℕ → Q) (M : ℕ) :
    prefixDiracMixtures q_seq M = diracMixtureSet (fun j : Fin M ↦ q_seq j.1) := rfl

/-- Every measure in `prefixRationalDiracMixtures q_seq M` belongs to
`prefixDiracMixtures q_seq M`. -/
theorem prefixRationalDiracMixtures_subset_prefixDiracMixtures {Q : Type*} [MeasurableSpace Q]
    (q_seq : ℕ → Q) (M : ℕ) :
    prefixRationalDiracMixtures q_seq M ⊆ prefixDiracMixtures q_seq M :=
  fun _ ⟨r, hp, hP⟩ ↦ ⟨⟨fun j ↦ (r j : ℝ), hp⟩, hP.symm⟩

/-- Quantitative prefix rational Dirac approximation: given a dense sequence `q_seq : ℕ → Q` and
any `ε > 0`, for all sufficiently large `M` there exists a rational Dirac mixture supported on
`{q_seq 0, ..., q_seq (M - 1)}` within Prohorov distance `< ε` of `P`. -/
private lemma exists_prefixRationalDiracMixture_prohorovDist_lt {Q : Type*} [MetricSpace Q]
    [SeparableSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {q_seq : ℕ → Q} (hq : DenseRange q_seq) (P : MeasureTheory.ProbabilityMeasure Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ M : ℕ, K₀ ≤ M →
      ∃ P_M ∈ prefixRationalDiracMixtures q_seq M, prohorovDist P_M P < ε := by
  classical
  let r : ℝ := min ε 1
  have hr_pos : 0 < r := lt_min hε zero_lt_one
  have hr4_pos : 0 < r / 4 := by positivity
  obtain ⟨E, hE_meas, hE_bdd, hE_diam, hE_cov, hE_disj⟩ :=
    SeparableSpace.exists_measurable_partition_diam_le Q hr4_pos
  have hexhaust := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
    (μ := (P : Measure Q)) (fun n ↦ (hE_meas n).nullMeasurableSet) hE_disj
  obtain ⟨N, hN⟩ := (tendsto_atTop_nhds.mp hexhaust)
    (Set.Iio (ENNReal.ofReal (r / 4))) (ENNReal.ofReal_pos.mpr hr4_pos) isOpen_Iio
  have hrew : (⋃ i, ⋃ (_ : N ≤ i), E i) = (⋃ i, ⋃ (_ : i < N), E i)ᶜ := by
    simpa only [mem_Iio, compl_Iio, mem_Ici] using
      (biUnion_compl_eq_of_pairwise_disjoint_of_iUnion_eq_univ hE_cov hE_disj (Set.Iio N)).symm
  have hN_tail : (P : Measure Q) (⋃ j ∈ Set.Iio N, E j)ᶜ < ENNReal.ofReal (r / 4) := by
    simpa only [Function.comp_apply, mem_Iio, ← hrew] using hN N le_rfl
  let idx : ℕ → ℕ := fun n ↦
    if hn : (E n).Nonempty then (hq.exists_dist_lt hn.choose hr4_pos).choose else 0
  have hidx_dist : ∀ n : ℕ, ∀ z ∈ E n, dist z (q_seq (idx n)) < r / 2 := fun n z hz ↦ by
    have hn : (E n).Nonempty := ⟨z, hz⟩
    rw [show idx n = (hq.exists_dist_lt hn.choose hr4_pos).choose by
      simp only [idx, hn, ↓reduceDIte]]
    have h1 := (Metric.dist_le_diam_of_mem (hE_bdd n) hz hn.choose_spec).trans (hE_diam n)
    have h2 := (hq.exists_dist_lt hn.choose hr4_pos).choose_spec
    linarith [dist_triangle z hn.choose (q_seq (hq.exists_dist_lt hn.choose hr4_pos).choose)]
  let K₀ : ℕ := max 1 (Finset.sup (Finset.range N) (fun n ↦ idx n + 1))
  refine ⟨K₀, le_max_left _ _, fun M hMK ↦ ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hMK)
  have hidx_lt : ∀ n < N, idx n < M := fun n hn ↦ by
    have h1 := (Finset.le_sup (f := fun k ↦ idx k + 1) (Finset.mem_range.mpr hn)).trans
      (le_max_right 1 _); omega
  let A : Fin M → Set Q := fun j ↦ ⋃ n ∈ (Finset.range N).filter (fun n ↦ idx n = j.1), E n
  have hA_meas : ∀ j : Fin M, MeasurableSet (A j) := fun j ↦
    MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hE_meas n
  have hA_disj : Pairwise fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂) := fun j₁ j₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; intro z hz₁ hz₂
    rcases mem_iUnion₂.mp hz₁ with ⟨n₁, hn₁, hzE₁⟩
    rcases mem_iUnion₂.mp hz₂ with ⟨n₂, hn₂, hzE₂⟩
    by_cases hn_eq : n₁ = n₂
    · subst hn_eq; exact hne (Fin.ext ((Finset.mem_filter.mp hn₁).2.symm.trans
        (Finset.mem_filter.mp hn₂).2))
    · exact Set.disjoint_left.mp (hE_disj hn_eq) hzE₁ hzE₂
  have hA_union : (⋃ j : Fin M, A j) = ⋃ n ∈ Set.Iio N, E n := by
    ext z; simp only [A, mem_iUnion, Finset.mem_filter, Finset.mem_range, mem_Iio]
    exact ⟨fun ⟨_, n, ⟨hn, _⟩, hz⟩ ↦ ⟨n, hn, hz⟩,
      fun ⟨n, hn, hz⟩ ↦ ⟨⟨idx n, hidx_lt n hn⟩, n, ⟨hn, rfl⟩, hz⟩⟩
  have hA_dist : ∀ j : Fin M, ∀ z ∈ A j, dist z (q_seq j.1) < r / 2 := fun j z hz ↦ by
    rcases mem_iUnion₂.mp hz with ⟨n, hn, hzE⟩
    rw [← (Finset.mem_filter.mp hn).2]; exact hidx_dist n z hzE
  let D : ℕ := Nat.floor (4 * (M : ℝ) / r) + 1
  have hD_pos_nat : 0 < D := Nat.succ_pos _
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos_nat
  have hMD_le : (M : ℝ) / (D : ℝ) ≤ r / 4 := by
    rw [div_le_div_iff₀ hD_pos (by positivity)]
    have h1 : 4 * (M : ℝ) / r < (D : ℝ) := by
      dsimp only [D]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : 4 * (M : ℝ) < (D : ℝ) * r := (div_lt_iff₀ hr_pos).mp h1; linarith
  let w : Fin M → ℕ := fun j ↦ Nat.floor ((D : ℝ) * (P (A j) : ℝ))
  have hw_sum_le : ∑ j : Fin M, w j ≤ D := by
    have hreal : (∑ j : Fin M, (w j : ℝ)) ≤ (D : ℝ) := by
      calc ∑ j : Fin M, (w j : ℝ)
          ≤ ∑ j : Fin M, (D : ℝ) * (P : Measure Q).real (A j) := Finset.sum_le_sum fun j _ ↦ by
            rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]; exact Nat.floor_le (by positivity)
        _ = (D : ℝ) * (P : Measure Q).real (⋃ j : Fin M, A j) := by
            rw [← Finset.mul_sum,
              measureReal_iUnion_fintype hA_disj hA_meas (h' := fun i ↦ measure_ne_top _ _)]
        _ ≤ (D : ℝ) * 1 := by
            gcongr; rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
            exact_mod_cast P.apply_le_one _
        _ = (D : ℝ) := mul_one _
    exact_mod_cast hreal
  let w_rem : ℕ := D - ∑ j : Fin M, w j
  let j₀ : Fin M := ⟨0, hM_pos⟩
  let num : Fin M → ℕ := fun j ↦ if j = j₀ then w j + w_rem else w j
  have hnum_sum : ∑ j : Fin M, num j = D := by
    rw [← Finset.add_sum_erase Finset.univ num (Finset.mem_univ j₀)]
    have herase : ∑ j ∈ Finset.univ.erase j₀, num j = ∑ j ∈ Finset.univ.erase j₀, w j :=
      Finset.sum_congr rfl fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
    have hw_split : ∑ j : Fin M, w j = w j₀ + ∑ j ∈ Finset.univ.erase j₀, w j :=
      (Finset.add_sum_erase Finset.univ w (Finset.mem_univ j₀)).symm
    dsimp only [num, w_rem]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, herase, hw_split]; omega
  let ratW : Fin M → ℚ := fun j ↦ (num j : ℚ) / (D : ℚ)
  have hrat_mem : (fun j ↦ (ratW j : ℝ)) ∈ realSimplex M := by
    refine ⟨fun j ↦ by dsimp only [ratW]; push_cast; positivity, ?_⟩
    have hsum_q : ∑ j : Fin M, ratW j = 1 := by
      dsimp only [ratW]; rw [← Finset.sum_div, ← Nat.cast_sum, hnum_sum]
      exact div_self (Nat.cast_ne_zero.mpr hD_pos_nat.ne')
    simpa only [Rat.cast_sum, Rat.cast_one] using congrArg (fun q : ℚ ↦ (q : ℝ)) hsum_q
  let P_M : ProbabilityMeasure Q :=
    diracMixture (fun j : Fin M ↦ q_seq j.1) (fun j ↦ (ratW j : ℝ)) hrat_mem
  refine ⟨P_M, ⟨ratW, hrat_mem, rfl⟩, ?_⟩
  rw [prohorovDist_comm]
  refine lt_of_le_of_lt
    (prohorovDist_le_of_forall_le P P_M (δ := 3 * r / 4) (by positivity) fun δ B hδ hB ↦ ?_)
    (by linarith [min_le_left ε 1] : 3 * r / 4 < ε)
  let J : Finset (Fin M) := Finset.univ.filter fun j ↦ (B ∩ A j).Nonempty
  have hJ_mem : ∀ j ∈ J, q_seq j.1 ∈ Metric.thickening δ B := fun j hj ↦ by
    obtain ⟨z, hzB, hzA⟩ := (Finset.mem_filter.mp hj).2
    exact Metric.mem_thickening_iff.mpr ⟨z, hzB, by rw [dist_comm]; linarith [hA_dist j z hzA]⟩
  have hPM_ge :
      (∑ j ∈ J, ENNReal.ofReal ((w j : ℝ) / (D : ℝ))) ≤
        (P_M : Measure Q) (Metric.thickening δ B) := by
    rw [diracMixture_apply _ _ _ Metric.isOpen_thickening.measurableSet]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ J))
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Set.indicator_of_mem (hJ_mem j hj), Pi.one_apply, mul_one]
    dsimp only [ratW]; push_cast
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hD_pos.le)
    exact_mod_cast (show w j ≤ num j by
      dsimp only [num]; split_ifs <;> [exact Nat.le_add_right _ _; exact le_rfl])
  have hPB_cover : B ⊆ (⋃ j ∈ J, A j) ∪ (⋃ n ∈ Set.Iio N, E n)ᶜ := fun z hzB ↦ by
    by_cases hz_in : z ∈ ⋃ n ∈ Set.Iio N, E n
    · rw [← hA_union] at hz_in; rcases mem_iUnion.mp hz_in with ⟨j, hzA⟩
      exact Or.inl (mem_iUnion₂.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨z, hzB, hzA⟩⟩, hzA⟩)
    · exact Or.inr hz_in
  have hPJ_le :
      (P : Measure Q) (⋃ j ∈ J, A j) ≤
        (∑ j ∈ J, ENNReal.ofReal ((w j : ℝ) / (D : ℝ))) + ENNReal.ofReal (r / 4) := by
    have hreal : (P : Measure Q).real (⋃ j ∈ J, A j) ≤
        (∑ j ∈ J, (w j : ℝ) / (D : ℝ)) + r / 4 := by
      calc (P : Measure Q).real (⋃ j ∈ J, A j)
          ≤ ∑ j ∈ J, (P : Measure Q).real (A j) := measureReal_biUnion_finset_le J _
        _ ≤ ∑ j ∈ J, (((w j : ℝ) + 1) / (D : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
            rw [le_div_iff₀ hD_pos, mul_comm, ProbabilityMeasure.measureReal_eq_coe_coeFn]
            exact (Nat.lt_floor_add_one _).le
        _ = (∑ j ∈ J, (w j : ℝ) / (D : ℝ)) + (J.card : ℝ) / (D : ℝ) := by
            simp_rw [add_div]
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (∑ j ∈ J, (w j : ℝ) / (D : ℝ)) + (M : ℝ) / (D : ℝ) := by
            gcongr; exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin M)
        _ ≤ (∑ j ∈ J, (w j : ℝ) / (D : ℝ)) + r / 4 := by linarith
    have hofReal := ENNReal.ofReal_le_ofReal hreal
    rw [ofReal_measureReal (measure_ne_top (P : Measure Q) _),
      ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity) hr4_pos.le,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity] at hofReal
    exact hofReal
  calc (P : Measure Q) B
      ≤ (P : Measure Q) (⋃ j ∈ J, A j) + (P : Measure Q) (⋃ n ∈ Set.Iio N, E n)ᶜ :=
        (measure_mono hPB_cover).trans (measure_union_le _ _)
    _ ≤ ((∑ j ∈ J, ENNReal.ofReal ((w j : ℝ) / (D : ℝ))) + ENNReal.ofReal (r / 4)) +
          ENNReal.ofReal (r / 4) := add_le_add hPJ_le hN_tail.le
    _ ≤ (P_M : Measure Q) (Metric.thickening δ B) +
          (ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4)) := by
        rw [add_assoc]; exact add_le_add hPM_ge le_rfl
    _ ≤ (P_M : Measure Q) (Metric.thickening δ B) + ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add hr4_pos.le hr4_pos.le]; gcongr; linarith

/-- On a separable metric Borel space `Q`, the set `rationalDiracMixtures Q_d` of rational-weight
Dirac mixtures supported on any dense subset `Q_d ⊆ Q` is dense in `ProbabilityMeasure Q`. -/
theorem dense_rationalDiracMixtures {Q : Type*} [MetricSpace Q] [SeparableSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {Q_d : Set Q} (hQ_d : Dense Q_d) :
    Dense (rationalDiracMixtures Q_d) := by
  rw [dense_iff_inter_open]; intro U hU ⟨P, hPU⟩
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Q)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (e.isOpenMap U hU) (e P) (mem_image_of_mem e hPU)
  have : Nonempty Q := P.nonempty
  have : Nonempty Q_d := hQ_d.nonempty.to_subtype
  have : SecondCountableTopology Q := UniformSpace.secondCountable_of_separable Q
  have : SeparableSpace Q_d := TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Q_d
  let q_seq : ℕ → Q := fun n ↦ (u n).1
  have hq_dense : DenseRange q_seq := Metric.denseRange_iff.mpr fun x δ hδ ↦ by
    obtain ⟨y, hyQ, hyx⟩ := Metric.mem_closure_iff.mp (hQ_d x) (δ / 2) (half_pos hδ)
    obtain ⟨n, hn⟩ := hu.exists_dist_lt ⟨y, hyQ⟩ (half_pos hδ)
    have hyn : dist y (q_seq n) < δ / 2 := hn
    exact ⟨n, (dist_triangle x y (q_seq n)).trans_lt ((add_lt_add hyx hyn).trans_eq (add_halves δ))⟩
  obtain ⟨K₀, -, hK₀⟩ := exists_prefixRationalDiracMixture_prohorovDist_lt hq_dense P hε
  obtain ⟨P_M, hP_M_mem, hdist⟩ := hK₀ K₀ le_rfl
  have hdist_lp : dist (e P_M) (e P) < ε := hdist
  obtain ⟨P', hP'U, hP'eq⟩ := hball (Metric.mem_ball.mpr hdist_lp)
  rcases hP_M_mem with ⟨r, hp, rfl⟩
  refine ⟨diracMixture _ _ hp, e.injective hP'eq ▸ hP'U,
    ⟨K₀, fun j : Fin K₀ ↦ q_seq j.1, r, hp, fun j ↦ (u (j : ℕ)).2, rfl⟩⟩

/-- Auxiliary monotone step index `k_of M` tracking the largest `k` with `K' k ≤ M`. -/
private def stepIdx (K' : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | M + 1 => if K' (stepIdx K' M + 1) ≤ M + 1 then stepIdx K' M + 1 else stepIdx K' M

/-- Given a dense sequence `q_seq : ℕ → Q` and a Borel probability measure `P` on a separable
metric Borel space `Q`, there exists a sequence `P_seq : ℕ → ProbabilityMeasure Q` such that
`P_seq M ∈ prefixRationalDiracMixtures q_seq M` for every `M ≥ 1` and
`prohorovDist (P_seq M) P → 0` as `M → ∞`. -/
theorem exists_tendsto_rationalDiracMixture_prefix {Q : Type*} [MetricSpace Q] [SeparableSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {q_seq : ℕ → Q} (hq : DenseRange q_seq)
    (P : MeasureTheory.ProbabilityMeasure Q) :
    ∃ P_seq : ℕ → MeasureTheory.ProbabilityMeasure Q,
      (∀ M : ℕ, 0 < M → P_seq M ∈ prefixRationalDiracMixtures q_seq M) ∧
      Filter.Tendsto (fun M ↦ prohorovDist (P_seq M) P) Filter.atTop (nhds 0) := by
  obtain ⟨K, hK⟩ := Classical.axiomOfChoice fun k : ℕ ↦
    exists_prefixRationalDiracMixture_prohorovDist_lt hq P (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  let K' : ℕ → ℕ := Nat.rec (K 0) (fun k prev ↦ max (prev + 1) (K (k + 1)))
  have hK'_mono : StrictMono K' := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hK_le : ∀ k : ℕ, K k ≤ K' k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  have hk_mono : Monotone (stepIdx K') := monotone_nat_of_le_succ fun M ↦ by
    simp only [stepIdx]; split_ifs <;> omega
  have hk_zero : ∀ M < K' 0, stepIdx K' M = 0 := fun M ↦ by
    induction M with
    | zero => intro _; rfl
    | succ M ih =>
      intro hM; simp only [stepIdx]; split_ifs with hle
      · rw [ih (Nat.lt_of_succ_lt hM)] at hle
        exact absurd (hle.trans_lt hM) (not_lt_of_ge (hK'_mono (Nat.lt_succ_self 0)).le)
      · exact ih (Nat.lt_of_succ_lt hM)
  have hk_le : ∀ M : ℕ, K' 0 ≤ M → K' (stepIdx K' M) ≤ M := fun M ↦ by
    induction M with
    | zero => intro h0; simp only [stepIdx]; exact h0
    | succ M ih =>
      intro hM; simp only [stepIdx]; split_ifs with hstep
      · exact hstep
      · by_cases h0 : K' 0 ≤ M
        · exact (ih h0).trans (Nat.le_succ M)
        · rw [hk_zero M (not_le.mp h0)]; exact hM
  have hk_ge : ∀ k₀ : ℕ, k₀ ≤ stepIdx K' (K' k₀) := fun k₀ ↦ by
    induction k₀ with
    | zero => exact Nat.zero_le _
    | succ k₀ ih =>
      have hlt : K' k₀ < K' (k₀ + 1) := hK'_mono (Nat.lt_succ_self k₀)
      obtain ⟨M, hM_eq⟩ := Nat.exists_eq_succ_of_ne_zero (lt_of_le_of_lt (Nat.zero_le _) hlt).ne'
      have h1 : k₀ ≤ stepIdx K' M := ih.trans (hk_mono (by
        rw [Nat.succ_eq_add_one] at hM_eq; omega))
      rw [hM_eq]; simp only [stepIdx]; split_ifs with hstep
      · omega
      · by_contra hlt2; have heq : stepIdx K' M = k₀ := by omega
        rw [heq] at hstep; exact hstep (hM_eq ▸ le_rfl)
  let r₀ (M : ℕ) : Fin M → ℚ := fun j ↦ @ite ℚ (j.1 = 0) (Nat.decEq j.1 0) 1 0
  have hr₀ (M : ℕ) (hM : 0 < M) : (fun j ↦ (r₀ M j : ℝ)) ∈ realSimplex M :=
    ⟨fun j ↦ by dsimp only [r₀]; split_ifs <;> norm_num, by
      rw [Finset.sum_eq_single ⟨0, hM⟩]
      · simp [r₀]
      · intro j _ hj; simp [r₀, Fin.val_ne_of_ne hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem⟩
  let P_seq : ℕ → ProbabilityMeasure Q := fun M ↦
    match Nat.decLe (K' 0) M with
    | isTrue hMK => ((hK (stepIdx K' M)).2 M ((hK_le _).trans (hk_le M hMK))).choose
    | isFalse _ =>
      match Nat.decLe 1 M with
      | isTrue hM0 => diracMixture (fun j : Fin M ↦ q_seq j.1) (fun j ↦ (r₀ M j : ℝ)) (hr₀ M hM0)
      | isFalse _ => P
  refine ⟨P_seq, fun M hM ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · dsimp only [P_seq]
    cases hdec : Nat.decLe (K' 0) M with
    | isFalse hMK =>
      cases hdec0 : Nat.decLe 1 M with
      | isFalse hM0 => exact absurd hM hM0
      | isTrue hM0 => exact ⟨r₀ M, hr₀ M hM0, rfl⟩
    | isTrue hMK =>
      exact ((hK (stepIdx K' M)).2 M ((hK_le _).trans (hk_le M hMK))).choose_spec.1
  · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
    have hk₀_lt : 1 / ((k₀ : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (k₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hk₀; nlinarith
    refine ⟨K' k₀, fun M hM ↦ ?_⟩
    have hMK : K' 0 ≤ M := (hK'_mono.monotone (Nat.zero_le k₀)).trans hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (prohorovDist_nonneg _ _)]
    dsimp only [P_seq]
    cases hdec : Nat.decLe (K' 0) M with
    | isFalse hMK' => exact absurd hMK hMK'
    | isTrue hMK' =>
      have hle_k : (k₀ : ℝ) ≤ (stepIdx K' M : ℝ) :=
        Nat.cast_le.mpr ((hk_ge k₀).trans (hk_mono hM))
      exact (((hK (stepIdx K' M)).2 M ((hK_le _).trans (hk_le M hMK'))).choose_spec.2).trans
        ((by gcongr : 1 / ((stepIdx K' M : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1)).trans_lt hk₀_lt)

end RealSimplexAndMixtures

/-! ### Carathéodory Measurable Maximizer -/

section CaratheodoryArgmax

/-- **Carathéodory measurable argmax selection**: if `Θ` is a nonempty compact metrizable Borel
space and `F : Ω → Θ → ℝ` is continuous in `θ` for each `ω` and measurable in `ω` for each `θ`,
then there exists a measurable selector `θ_hat : Ω → Θ` maximizing `F ω` pointwise. -/
theorem exists_measurable_argmax_of_compact {Ω Θ : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Θ] [CompactSpace Θ] [MetrizableSpace Θ] [Nonempty Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (F : Ω → Θ → ℝ) (hcont : ∀ ω, Continuous (F ω)) (hmeas : ∀ θ, Measurable (fun ω ↦ F ω θ)) :
    ∃ θ_hat : Ω → Θ, Measurable θ_hat ∧ ∀ ω θ, F ω θ ≤ F ω (θ_hat ω) := by
  let _ : MetricSpace Θ := TopologicalSpace.metrizableSpaceMetric Θ
  have : CompleteSpace Θ := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have : SecondCountableTopology Θ := secondCountable_of_compact_metric
  have : SeparableSpace Θ := TopologicalSpace.SecondCountableTopology.to_separableSpace
  have : PolishSpace Θ := PolishSpace.mk
  let q : ℕ → Θ := TopologicalSpace.denseSeq Θ
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq Θ
  let M : Ω → ℝ := fun ω ↦ ⨆ n : ℕ, F ω (q n)
  have hbdd (ω : Ω) : BddAbove (Set.range fun n : ℕ ↦ F ω (q n)) :=
    (isCompact_range (hcont ω)).bddAbove.mono (Set.range_comp_subset_range q (F ω))
  have hM_max (ω : Ω) : ∃ θ₀ : Θ, F ω θ₀ = M ω ∧ ∀ θ : Θ, F ω θ ≤ M ω := by
    have hle_M (θ : Θ) : F ω θ ≤ M ω := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp (hcont ω).continuousAt ε hε
      obtain ⟨n, hn⟩ := hq.exists_dist_lt θ hδ
      have hdiff := abs_lt.mp (Real.dist_eq _ _ ▸ hδ_cont (by simpa [dist_comm] using hn))
      linarith [le_ciSup (hbdd ω) n]
    obtain ⟨θ₀, -, hθ₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hcont ω).continuousOn
    exact ⟨θ₀, le_antisymm (hle_M θ₀) (ciSup_le fun n ↦ hθ₀ (mem_univ _)), hle_M⟩
  let Φ : Ω → Set Θ := fun ω ↦ {θ : Θ | F ω θ = M ω}
  have hΦ_ne : ∀ ω, (Φ ω).Nonempty := fun ω ↦ let ⟨θ₀, h1, _⟩ := hM_max ω; ⟨θ₀, h1⟩
  have h_closed_meas : ∀ K : Set Θ, IsClosed K →
      MeasurableSet {ω : Ω | ∃ θ ∈ K, F ω θ = M ω} := fun K hK ↦ by
    let I (m : ℕ) := {n : ℕ // q n ∈ Metric.thickening (1 / ((m : ℝ) + 1)) K}
    have (m : ℕ) : Countable (I m) := Subtype.countable
    rw [show {ω : Ω | ∃ θ ∈ K, F ω θ = M ω} =
        ⋂ m : ℕ, ⋃ n : I m, {ω : Ω | M ω - 1 / ((m : ℝ) + 1) < F ω (q n.1)} from by
      ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]; constructor
      · rintro ⟨θ, hθK, hFθ⟩ m
        have hr : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp (hcont ω).continuousAt _ hr
        obtain ⟨n, hn⟩ := hq.exists_dist_lt θ (lt_min hδ hr)
        refine ⟨⟨n, Metric.mem_thickening_iff.mpr
          ⟨θ, hθK, by rw [dist_comm]; exact hn.trans_le (min_le_right _ _)⟩⟩, ?_⟩
        have hdiff := abs_lt.mp (Real.dist_eq _ _ ▸
          hδ_cont (by rw [dist_comm]; exact hn.trans_le (min_le_left _ _)))
        linarith
      · intro hall; choose n_of hn_of using hall
        choose y hyK hy_dist using fun m : ℕ ↦ Metric.mem_thickening_iff.mp (n_of m).2
        obtain ⟨θ₀, hθ₀K, φ, hφ_mono, hφ_lim⟩ :=
          (isCompact_univ.of_isClosed_subset hK (subset_univ K)).tendsto_subseq hyK
        have hq_lim : Tendsto (fun k ↦ q (n_of (φ k)).1) atTop (𝓝 θ₀) := by
          rw [Metric.tendsto_atTop] at hφ_lim ⊢; intro ε hε
          obtain ⟨k₁, hk₁⟩ := hφ_lim (ε / 2) (half_pos hε)
          obtain ⟨k₂, hk₂⟩ := exists_nat_gt (2 / ε)
          refine ⟨max k₁ k₂, fun k hk ↦ ?_⟩
          have h1 : dist (y (φ k)) θ₀ < ε / 2 := hk₁ k ((le_max_left _ _).trans hk)
          have h2 : 1 / (((φ k : ℕ) : ℝ) + 1) < ε / 2 := by
            rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
            have hle : (k₂ : ℝ) ≤ (φ k : ℝ) :=
              Nat.cast_le.mpr (le_trans (le_max_right k₁ k₂) (le_trans hk (hφ_mono.id_le k)))
            have hgt : 2 < (k₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hk₂; nlinarith
          exact (dist_triangle _ (y (φ k)) θ₀).trans_lt
            ((add_lt_add ((hy_dist (φ k)).trans h2) h1).trans_eq (add_halves ε))
        refine ⟨θ₀, hθ₀K, tendsto_nhds_unique ((hcont ω).continuousAt.tendsto.comp hq_lim) ?_⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun k ↦ M ω - 1 / (((φ k : ℕ) : ℝ) + 1))
          (f := fun k ↦ F ω (q (n_of (φ k)).1)) (h := fun _ ↦ M ω) ?_ tendsto_const_nhds
          (fun k ↦ (hn_of (φ k)).le) (fun k ↦ le_ciSup (hbdd ω) (n_of (φ k)).1)
        simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := M ω)).sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n : I m ↦
      measurableSet_lt ((Measurable.iSup fun n ↦ hmeas (q n)).sub measurable_const) (hmeas (q n.1))
  have hΦ_eff : MeasureTheory.IsEffrosMeasurable Φ := by
    intro U hU; by_cases hU_univ : U = Set.univ
    · subst hU_univ; rw [show SetValuedMap.preimage Φ Set.univ = Set.univ from
        Set.eq_univ_of_forall fun ω ↦ by simpa using hΦ_ne ω]; exact MeasurableSet.univ
    · have hUc_ne : Uᶜ.Nonempty := nonempty_compl.mpr hU_univ
      let K : ℕ → Set Θ := fun k ↦ {θ : Θ | 1 / ((k : ℝ) + 1) ≤ Metric.infDist θ Uᶜ}
      have hU_eq : U = ⋃ k : ℕ, K k := by
        ext θ; simp only [K, mem_iUnion, mem_ofPred_eq]; constructor
        · intro hθU
          have hpos : 0 < Metric.infDist θ Uᶜ := by
            rw [← hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne]; exact not_not_intro hθU
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / Metric.infDist θ Uᶜ)
          refine ⟨k, ?_⟩; rw [div_le_iff₀ (by positivity)]
          have h1 : 1 < (k : ℝ) * Metric.infDist θ Uᶜ := (div_lt_iff₀ hpos).mp hk; nlinarith
        · rintro ⟨k, hk⟩; by_contra hθUc
          rw [Metric.infDist_zero_of_mem hθUc] at hk; exact not_lt_of_ge hk (by positivity)
      rw [show SetValuedMap.preimage Φ U = ⋃ k : ℕ, {ω : Ω | ∃ θ ∈ K k, F ω θ = M ω} from by
        ext ω; simp only [SetValuedMap.mem_preimage_iff, hU_eq, Set.inter_iUnion,
          Set.nonempty_iUnion, mem_iUnion, mem_ofPred_eq, Φ]
        exact exists_congr fun k ↦ ⟨fun ⟨θ, h1, h2⟩ ↦ ⟨θ, h2, h1⟩, fun ⟨θ, h1, h2⟩ ↦ ⟨θ, h2, h1⟩⟩]
      exact MeasurableSet.iUnion fun k ↦ h_closed_meas (K k)
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))
  obtain ⟨θ_hat, hθ_meas, hθ_mem⟩ :=
    MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable hΦ_ne
      (fun ω ↦ isClosed_eq (hcont ω) continuous_const) hΦ_eff
  exact ⟨θ_hat, hθ_meas, fun ω θ ↦
    let ⟨_, _, hmax⟩ := hM_max ω; (hmax θ).trans_eq (hθ_mem ω).symm⟩

/-- Subset form of `exists_measurable_argmax_of_compact` for a nonempty compact subset `K ⊆ Θ`
of a metrizable Borel space `Θ`. -/
theorem exists_measurable_argmax_of_isCompact {Ω Θ : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Θ] [MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {K : Set Θ} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (F : Ω → Θ → ℝ) (hcont : ∀ ω, ContinuousOn (F ω) K)
    (hmeas : ∀ θ ∈ K, Measurable (fun ω ↦ F ω θ)) :
    ∃ θ_hat : Ω → Θ, Measurable θ_hat ∧ (∀ ω, θ_hat ω ∈ K) ∧
      ∀ ω, ∀ θ ∈ K, F ω θ ≤ F ω (θ_hat ω) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty K := hK_ne.to_subtype
  obtain ⟨g, hg_meas, hg_max⟩ := exists_measurable_argmax_of_compact
    (fun ω (θ : K) ↦ F ω θ.1) (fun ω ↦ (hcont ω).domRestrict) (fun θ ↦ hmeas θ.1 θ.2)
  exact ⟨fun ω ↦ (g ω).1, measurable_subtype_coe.comp hg_meas,
    fun ω ↦ (g ω).2, fun ω θ hθ ↦ hg_max ω ⟨θ, hθ⟩⟩

/-- Specialized Carathéodory measurable argmax selection over `ProbabilityMeasure Q` for a
nonempty compact metric Borel space `Q`. -/
theorem exists_measurable_argmax_probabilityMeasure {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [CompactSpace Q] [Nonempty Q] [MeasurableSpace Q] [BorelSpace Q]
    (F : Ω → MeasureTheory.ProbabilityMeasure Q → ℝ) (hcont : ∀ ω, Continuous (F ω))
    (hmeas : ∀ P : MeasureTheory.ProbabilityMeasure Q, Measurable (fun ω ↦ F ω P)) :
    ∃ P_hat : Ω → MeasureTheory.ProbabilityMeasure Q,
      Measurable P_hat ∧ ∀ ω P, F ω P ≤ F ω (P_hat ω) := by
  have : SecondCountableTopology Q := secondCountable_of_compact_metric
  have : SeparableSpace Q := TopologicalSpace.SecondCountableTopology.to_separableSpace
  have : MetrizableSpace (ProbabilityMeasure Q) :=
    MeasureTheory.instMetrizableSpaceProbabilityMeasure Q
  have : Nonempty (ProbabilityMeasure Q) := ⟨diracProb (Classical.arbitrary Q)⟩
  have : SecondCountableTopology (ProbabilityMeasure Q) :=
    ProbabilityMeasure.instSecondCountableTopologyOfOpensMeasurableSpace Q
  have : BorelSpace (ProbabilityMeasure Q) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  exact exists_measurable_argmax_of_compact F hcont hmeas
end CaratheodoryArgmax
end Papers.arxiv_2304_12327
