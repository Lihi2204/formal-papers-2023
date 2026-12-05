module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "Prohorov Metric-Based Nonparametric Estimation of the Distribution of Random
   Parameters in Abstract Parabolic Systems with Application to the Transdermal Transport of
   Alcohol", arXiv:2304.11806 (v1), https://arxiv.org/abs/2304.11806. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Prohorov Metric Framework and Discrete-Time Statistical Model

Formalizes Section 2 and Corollary 1 (`\label{Cor:comp}`) of Asserian, Luczak, and Rosen
(`arXiv:2304.11806v1`):
- The Dirac embedding `diracProb : Q → LevyProkhorov (ProbabilityMeasure Q)` and exact formula
  `dist (diracProb q₁) (diracProb q₂) = min (dist q₁ q₂) 1`.
- Equivalence of compactness (`\label{Cor:comp}`) between a separable metric space `(Q, d)` and
  its space of Borel probability measures `(LevyProkhorov (ProbabilityMeasure Q), ρ)`.
- Countable dense rational-weight finite Dirac combinations `rationalDiracMeasures`
  (`\tilde{\mathcal{P}}_d(Q)`) and compact finite-node real probability simplices
  `simplexMeasures` (`\mathcal{P}_M(Q)`).
- The multi-subject discrete-time forward model (`\label{sec:2}`), aggregate expectation output
  `\bar{y}_{k,i}(P)`, noisy observation model (`\label{eq.6}`), and least-squares objective
  functionals `J_{n_i}`, `J_{\bm{n},m}`, and `J_{n,m}`.

## Main declarations

* `Papers.«arxiv-2304.11806».diracProb`: Dirac probability measure in `LevyProkhorov`.
* `Papers.«arxiv-2304.11806».dist_diracProb`: Exact Prohorov distance between Dirac measures.
* `Papers.«arxiv-2304.11806».compactSpace_iff_compactSpace_levyProkhorov`: Compactness equivalence
  (`\label{Cor:comp}`).
* `Papers.«arxiv-2304.11806».finiteDiracProb`: Finite convex combination of Dirac measures.
* `Papers.«arxiv-2304.11806».rationalDiracMeasures`: Countable dense rational Dirac combinations.
* `Papers.«arxiv-2304.11806».simplexMeasures`: Compact real probability simplex on the first `M`
  nodes.
* `Papers.«arxiv-2304.11806».discreteState` / `discreteOutput` / `expectedOutput`: Multi-subject
  discrete-time model and aggregate expectation.
* `Papers.«arxiv-2304.11806».subjectLoss` / `aggregateLoss` / `uniformGridLoss`: Nonlinear
  least-squares objective functionals.

## Source correspondence

* Section 2 (`\label{sec:2}`, lines 195–264) and Corollary 1 (`\label{Cor:comp}`, lines 513–516)
  of `main.tex` (`arXiv:2304.11806v1`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Function

namespace Papers.arxiv_2304_11806

section ProhorovGeometry

variable {Q : Type*} [MeasurableSpace Q]

/-- The Dirac probability measure at `q : Q` viewed in `LevyProkhorov (ProbabilityMeasure Q)`. -/
@[expose] def diracProb (q : Q) : LevyProkhorov (ProbabilityMeasure Q) :=
  LevyProkhorov.ofMeasure ⟨Measure.dirac q, Measure.dirac.isProbabilityMeasure⟩

@[simp]
theorem toMeasure_diracProb (q : Q) :
    ((diracProb q).toMeasure : Measure Q) = Measure.dirac q := rfl

private lemma coe_sum_nnreal_eq_one {M : ℕ} (w : Fin M → ℝ≥0) (hw : ∑ j, w j = 1) :
    ∑ j : Fin M, (w j : ℝ≥0∞) = 1 := by
  exact_mod_cast hw

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure Q)
    (B : Set Q) : (∑ j ∈ s, μ j) B = ∑ j ∈ s, μ j B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- Finite convex combination of Dirac measures `∑ j, w j • δ_{nodes j}` in
`LevyProkhorov (ProbabilityMeasure Q)`. -/
@[expose] def finiteDiracProb {M : ℕ} (nodes : Fin M → Q) (w : Fin M → ℝ≥0)
    (hw : ∑ j, w j = 1) : LevyProkhorov (ProbabilityMeasure Q) :=
  LevyProkhorov.ofMeasure
    ⟨∑ j, (w j : ℝ≥0∞) • Measure.dirac (nodes j),
     ⟨by simp [coe_sum_nnreal_eq_one w hw]⟩⟩

@[simp]
theorem toMeasure_finiteDiracProb {M : ℕ} (nodes : Fin M → Q) (w : Fin M → ℝ≥0)
    (hw : ∑ j, w j = 1) :
    ((finiteDiracProb nodes w hw).toMeasure : Measure Q) =
      ∑ j, (w j : ℝ≥0∞) • Measure.dirac (nodes j) := rfl

/-- Integral of a measurable function against `finiteDiracProb`. -/
theorem integral_finiteDiracProb [MeasurableSingletonClass Q] {M : ℕ} (nodes : Fin M → Q)
    (w : Fin M → ℝ≥0) (hw : ∑ j, w j = 1) {f : Q → ℝ} (hf : Measurable f) :
    ∫ q, f q ∂((finiteDiracProb nodes w hw).toMeasure : Measure Q) =
      ∑ j, (w j : ℝ) * f (nodes j) := by
  simp only [toMeasure_finiteDiracProb]
  rw [integral_finsetSum_measure (fun j _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' f (nodes j) hf.stronglyMeasurable,
    ENNReal.coe_toReal, smul_eq_mul]

section MetricProperties

variable [MetricSpace Q] [BorelSpace Q]

/-- Exact Prohorov distance between two Dirac probability measures:
`ρ(δ_{q₁}, δ_{q₂}) = min(d(q₁, q₂), 1)`. -/
theorem dist_diracProb (q₁ q₂ : Q) :
    dist (diracProb q₁) (diracProb q₂) = min (dist q₁ q₂) 1 := by
  rw [LevyProkhorov.dist_probabilityMeasure_def]
  simp only [toMeasure_diracProb]
  apply le_antisymm
  · apply le_min
    · apply levyProkhorovDist_le_of_forall_le _ _ dist_nonneg
      intro ε B hε hB
      by_cases hq₁ : q₁ ∈ B
      · have hq₂ : q₂ ∈ thickening ε B := by
          rw [mem_thickening_iff]
          exact ⟨q₁, hq₁, by rwa [dist_comm]⟩
        simp [Measure.dirac_apply' _ hB, hq₁,
          Measure.dirac_apply' _ isOpen_thickening.measurableSet, hq₂]
      · simp [Measure.dirac_apply' _ hB, hq₁]
    · apply ENNReal.toReal_le_of_le_ofReal zero_le_one
      simpa using levyProkhorovEDist_le_max_measure_univ (Measure.dirac q₁) (Measure.dirac q₂)
  · by_cases h1 : 1 ≤ levyProkhorovDist (Measure.dirac q₁) (Measure.dirac q₂)
    · exact (min_le_right _ _).trans h1
    push Not at h1
    apply le_trans (min_le_left _ _)
    apply le_of_forall_pos_le_add
    intro δ hδ
    set r := levyProkhorovDist (Measure.dirac q₁) (Measure.dirac q₂)
    set ε := min (r + δ) ((r + 1) / 2)
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hε_gt : r < ε := lt_min (by linarith) (by linarith)
    have hε_lt_one : ε < 1 := (min_le_right _ _).trans_lt (by linarith)
    have hε_pos : 0 < ε := hr_nn.trans_lt hε_gt
    have hed : levyProkhorovEDist (Measure.dirac q₁) (Measure.dirac q₂) < ENNReal.ofReal ε := by
      have hfin := levyProkhorovEDist_ne_top (Measure.dirac q₁) (Measure.dirac q₂)
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_nn).2 hε_gt
    have hmeas := left_measure_le_of_levyProkhorovEDist_lt hed (measurableSet_singleton q₁)
    rw [ENNReal.toReal_ofReal hε_pos.le] at hmeas
    simp only [Measure.dirac_apply' _ (measurableSet_singleton q₁), mem_singleton_iff,
      indicator_of_mem] at hmeas
    by_cases hq₂ : q₂ ∈ thickening ε {q₁}
    · rw [mem_thickening_iff] at hq₂
      rcases hq₂ with ⟨x, hx, hdist⟩
      rw [mem_singleton_iff] at hx
      subst hx
      rw [dist_comm] at hdist
      exact hdist.le.trans (min_le_left _ _)
    · exfalso
      simp only [Measure.dirac_apply' _ isOpen_thickening.measurableSet,
        indicator_of_notMem hq₂, zero_add] at hmeas
      have hlt1 : ENNReal.ofReal ε < 1 :=
        ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε_pos.le).2 hε_lt_one
      exact lt_irrefl _ (hmeas.trans_lt hlt1)

/-- Continuity of the Dirac embedding `q ↦ δ_q` into `LevyProkhorov (ProbabilityMeasure Q)`. -/
theorem continuous_diracProb : Continuous (diracProb (Q := Q)) := by
  rw [Metric.continuous_iff]
  intro q ε hε
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun q' hq' ↦ ?_⟩
  rw [dist_diracProb]
  exact (min_le_left _ _).trans_lt (hq'.trans_le (min_le_left _ _))

/-- A sequence `(qₙ)` in `Q` is Cauchy if and only if `(δ_{qₙ})` is Cauchy in Prohorov metric. -/
theorem cauchySeq_iff_cauchySeq_diracProb (q : ℕ → Q) :
    CauchySeq q ↔ CauchySeq (diracProb ∘ q) := by
  rw [Metric.cauchySeq_iff, Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simp only [Function.comp_apply, dist_diracProb]
    exact (min_le_left _ _).trans_lt ((hN m hm n hn).trans_le (min_le_left _ _))
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd := hN m hm n hn
    simp only [Function.comp_apply, dist_diracProb] at hd
    have hlt_half : min (dist (q m) (q n)) 1 < 1 / 2 := hd.trans_le (min_le_right _ _)
    have heq : min (dist (q m) (q n)) 1 = dist (q m) (q n) := by
      apply min_eq_left
      by_contra hnot
      push Not at hnot
      have : min (dist (q m) (q n)) 1 = 1 := min_eq_right hnot.le
      linarith
    rw [heq] at hd
    exact hd.trans_le (min_le_left _ _)

/-- **Corollary 1 (`\label{Cor:comp}`)**: For a separable metric space `(Q, d)`, `Q` is compact
if and only if `(LevyProkhorov (ProbabilityMeasure Q), ρ)` is compact. -/
theorem compactSpace_iff_compactSpace_levyProkhorov [SeparableSpace Q] :
    CompactSpace Q ↔ CompactSpace (LevyProkhorov (ProbabilityMeasure Q)) := by
  constructor
  · intro _
    exact LevyProkhorov.probabilityMeasureHomeomorph.compactSpace
  · intro _
    have hclosed : IsClosed (range (diracProb (Q := Q))) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u P hu hlim
      choose q hq using hu
      have hlim_q : Tendsto (diracProb ∘ q) atTop (𝓝 P) := by
        have : (diracProb ∘ q) = u := funext hq
        rwa [this]
      have hcauchy_q : CauchySeq q :=
        (cauchySeq_iff_cauchySeq_diracProb q).mpr hlim_q.cauchySeq
      rw [Metric.cauchySeq_iff] at hcauchy_q
      have hseq : ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ l ≥ K, dist (q k) (q l) < (1 / 2 : ℝ) ^ (m + 1) :=
        fun m ↦ hcauchy_q ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)
      choose K hK using hseq
      let B : ℕ → Set Q := fun m ↦ Metric.closedBall (q (K m)) ((1 / 2 : ℝ) ^ m)
      have hP_ball : ∀ m : ℕ, (P.toMeasure : Measure Q) (B m) = 1 := by
        intro m
        apply le_antisymm prob_le_one
        apply ENNReal.le_of_forall_pos_le_add
        intro ε hε _
        have hε_real : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
        set r := min ((ε : ℝ) / 2) ((1 / 2 : ℝ) ^ (m + 1))
        have hr_pos : 0 < r := lt_min (half_pos hε_real) (by positivity)
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_q r hr_pos
        set k := max N (K m)
        have hdist_P : levyProkhorovEDist (Measure.dirac (q k)) P.toMeasure < ENNReal.ofReal r := by
          have hk := hN k (le_max_left _ _)
          simp only [Function.comp_apply, LevyProkhorov.dist_probabilityMeasure_def,
            toMeasure_diracProb] at hk
          have hfin := levyProkhorovEDist_ne_top (Measure.dirac (q k)) P.toMeasure
          rw [← ENNReal.ofReal_toReal hfin]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hk
        have hmeas :=
          left_measure_le_of_levyProkhorovEDist_lt hdist_P (measurableSet_singleton (q k))
        simp only [Measure.dirac_apply' _ (measurableSet_singleton (q k)), mem_singleton_iff,
          indicator_of_mem, ENNReal.toReal_ofReal hr_pos.le] at hmeas
        have hsub : thickening r {q k} ⊆ B m := by
          intro x hx
          rw [mem_thickening_iff] at hx
          rcases hx with ⟨y, hy, hxy⟩
          rw [mem_singleton_iff] at hy
          subst hy
          simp only [B, Metric.mem_closedBall]
          calc dist x (q (K m)) ≤ dist x (q k) + dist (q k) (q (K m)) := dist_triangle _ _ _
            _ ≤ r + (1 / 2 : ℝ) ^ (m + 1) :=
              add_le_add hxy.le (hK m k (le_max_right _ _) (K m) le_rfl).le
            _ ≤ (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) := by gcongr; exact min_le_right _ _
            _ = (1 / 2 : ℝ) ^ m := by ring
        have hr_le : ENNReal.ofReal r ≤ (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by linarith))
        exact hmeas.trans (add_le_add (measure_mono hsub) hr_le)
      have hP_iInter : (P.toMeasure : Measure Q) (⋂ m : ℕ, B m) = 1 := by
        have hcompl_zero : (P.toMeasure : Measure Q) (⋂ m : ℕ, B m)ᶜ = 0 := by
          rw [compl_iInter, measure_iUnion_null_iff (ι := ℕ)]
          intro m
          rw [prob_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet, hP_ball m, tsub_self]
        have hB_meas : MeasurableSet (⋂ m : ℕ, B m) :=
          MeasurableSet.iInter fun m ↦ Metric.isClosed_closedBall.measurableSet
        have hsum := prob_add_prob_compl (μ := (P.toMeasure : Measure Q)) hB_meas
        rw [hcompl_zero, add_zero] at hsum
        exact hsum
      have hne : (⋂ m : ℕ, B m).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        rw [hempty, measure_empty] at hP_iInter
        exact zero_ne_one hP_iInter
      rcases hne with ⟨q_lim, hq_lim⟩
      rw [mem_iInter] at hq_lim
      have hq_tendsto : Tendsto q atTop (𝓝 q_lim) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨K m, fun k hk ↦ ?_⟩
        have hb1 : dist (q (K m)) q_lim ≤ (1 / 2 : ℝ) ^ m := by
          rw [dist_comm]
          exact Metric.mem_closedBall.mp (hq_lim m)
        have hb2 : dist (q k) (q (K m)) < (1 / 2 : ℝ) ^ (m + 1) := hK m k hk (K m) le_rfl
        have hpow_le : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
        calc dist (q k) q_lim ≤ dist (q k) (q (K m)) + dist (q (K m)) q_lim := dist_triangle _ _ _
          _ < (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ m := add_lt_add_of_lt_of_le hb2 hb1
          _ ≤ (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m := by gcongr
          _ = 2 * (1 / 2 : ℝ) ^ m := by ring
          _ < ε := by linarith
      refine ⟨q_lim, ?_⟩
      exact tendsto_nhds_unique (continuous_diracProb.continuousAt.tendsto.comp hq_tendsto) hlim_q
    have hcomp_range : IsCompact (range (diracProb (Q := Q))) := hclosed.isCompact
    have hind : IsInducing (diracProb (Q := Q)) := by
      refine IsUniformInducing.isInducing (Metric.isUniformInducing_iff.2 ⟨?_, ?_⟩)
      · rw [Metric.uniformContinuous_iff]
        intro ε hε
        refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun {q₁ q₂} hq ↦ ?_⟩
        rw [dist_diracProb]
        exact (min_le_left _ _).trans_lt (hq.trans_le (min_le_left _ _))
      · intro ε hε
        refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun {q₁ q₂} hq ↦ ?_⟩
        rw [dist_diracProb] at hq
        have hlt_half : min (dist q₁ q₂) 1 < 1 / 2 := hq.trans_le (min_le_right _ _)
        have heq : min (dist q₁ q₂) 1 = dist q₁ q₂ := by
          apply min_eq_left
          by_contra hnot
          push Not at hnot
          have : min (dist q₁ q₂) 1 = 1 := min_eq_right hnot.le
          linarith
        rw [heq] at hq
        exact hq.trans_le (min_le_left _ _)
    rw [← isCompact_univ_iff]
    have huniv : (univ : Set Q) = diracProb ⁻¹' (range (diracProb (Q := Q))) := by
      ext q; simp
    rw [huniv]
    exact hind.isCompact_preimage' hcomp_range Subset.rfl

/-- Perturbing finite Dirac weights by `∑ j |w₁ j - w₂ j| ≤ δ` shifts the Lévy–Prokhorov distance
by at most `δ`. -/
theorem dist_finiteDiracProb_le {M : ℕ} (nodes : Fin M → Q)
    (w₁ w₂ : Fin M → ℝ≥0) (hw₁ : ∑ j, w₁ j = 1) (hw₂ : ∑ j, w₂ j = 1) :
    dist (finiteDiracProb nodes w₁ hw₁) (finiteDiracProb nodes w₂ hw₂) ≤
      ∑ j, |(w₁ j : ℝ) - (w₂ j : ℝ)| := by
  rw [LevyProkhorov.dist_probabilityMeasure_def]
  have hnn : 0 ≤ ∑ j, |(w₁ j : ℝ) - (w₂ j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  apply levyProkhorovDist_le_of_forall_le _ _ hnn
  intro ε B hε hB
  simp only [toMeasure_finiteDiracProb, finset_sum_measure_apply, smul_apply, smul_eq_mul]
  have hε_pos : 0 < ε := hnn.trans_lt hε
  calc ∑ j, (w₁ j : ℝ≥0∞) * Measure.dirac (nodes j) B
      ≤ ∑ j, ((w₂ j : ℝ≥0∞) + ENNReal.ofReal |(w₁ j : ℝ) - (w₂ j : ℝ)|) *
          Measure.dirac (nodes j) (thickening ε B) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : nodes j ∈ B
        · have hj' : nodes j ∈ thickening ε B := self_subset_thickening hε_pos B hj
          simp only [Measure.dirac_apply' _ hB, indicator_of_mem hj,
            Measure.dirac_apply' _ isOpen_thickening.measurableSet, indicator_of_mem hj']
          have hreal : (w₁ j : ℝ) ≤ (w₂ j : ℝ) + |(w₁ j : ℝ) - (w₂ j : ℝ)| := by
            linarith [le_abs_self ((w₁ j : ℝ) - (w₂ j : ℝ))]
          have henn := ENNReal.ofReal_le_ofReal hreal
          rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add NNReal.zero_le_coe (abs_nonneg _),
            ENNReal.ofReal_coe_nnreal] at henn
          simpa using henn
        · simp [Measure.dirac_apply' _ hB, hj]
    _ = ∑ j, (w₂ j : ℝ≥0∞) * Measure.dirac (nodes j) (thickening ε B) +
          ∑ j, ENNReal.ofReal |(w₁ j : ℝ) - (w₂ j : ℝ)| *
            Measure.dirac (nodes j) (thickening ε B) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ add_mul _ _ _
    _ ≤ ∑ j, (w₂ j : ℝ≥0∞) * Measure.dirac (nodes j) (thickening ε B) +
          ∑ j, ENNReal.ofReal |(w₁ j : ℝ) - (w₂ j : ℝ)| := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
        exact mul_le_of_le_one_right' prob_le_one
    _ ≤ ∑ j, (w₂ j : ℝ≥0∞) * Measure.dirac (nodes j) (thickening ε B) + ENNReal.ofReal ε := by
        refine add_le_add le_rfl ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hε.le

end MetricProperties

section DiscreteSubsets

private def ratToNNReal (r : ℚ) (hr : 0 ≤ r) : ℝ≥0 :=
  ⟨(r : ℝ), Rat.cast_nonneg.2 hr⟩

private lemma ratToNNReal_sum_eq_one {M : ℕ} (w : Fin M → ℚ) (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) : ∑ j, ratToNNReal (w j) (hw0 j) = 1 := by
  rw [← NNReal.coe_inj, NNReal.coe_sum]
  change ∑ j : Fin M, ((w j : ℚ) : ℝ) = (1 : ℝ)
  exact_mod_cast hw1

/-- Rational-weight finite Dirac combinations `\tilde{\mathcal{P}}_d(Q)` supported on
prefixes of a sequence `qSeq : ℕ → Q` (`main.tex:238-241`). -/
@[expose] def rationalDiracMeasures (qSeq : ℕ → Q) : Set (LevyProkhorov (ProbabilityMeasure Q)) :=
  {P | ∃ (M : ℕ) (w : Fin M → ℚ) (hw0 : ∀ j, 0 ≤ w j), (∑ j, w j = 1) ∧
    ∃ (hw_nn : ∑ j, (⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩ : ℝ≥0) = 1),
      P = finiteDiracProb (fun j : Fin M ↦ qSeq j.val)
        (fun j ↦ (⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩ : ℝ≥0))
        hw_nn}

@[simp]
theorem mem_rationalDiracMeasures_iff (qSeq : ℕ → Q)
    (P : LevyProkhorov (ProbabilityMeasure Q)) :
    P ∈ rationalDiracMeasures qSeq ↔
      ∃ (M : ℕ) (w : Fin M → ℚ) (hw0 : ∀ j, 0 ≤ w j), (∑ j, w j = 1) ∧
        ∃ (hw_nn : ∑ j, (⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩ : ℝ≥0) = 1),
          P = finiteDiracProb (fun j : Fin M ↦ qSeq j.val)
            (fun j ↦ (⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩ : ℝ≥0))
            hw_nn :=
  Iff.rfl

/-- `\tilde{\mathcal{P}}_d(Q)` is countable. -/
theorem countable_rationalDiracMeasures (qSeq : ℕ → Q) :
    (rationalDiracMeasures qSeq).Countable := by
  let f : (Σ M : ℕ, Fin M → ℚ) → LevyProkhorov (ProbabilityMeasure Q) := fun ⟨M, w⟩ ↦
    if h : (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 then
      finiteDiracProb (fun j : Fin M ↦ qSeq j.val)
        (fun j ↦ (⟨(w j : ℝ), Rat.cast_nonneg.2 (h.1 j)⟩ : ℝ≥0))
        (ratToNNReal_sum_eq_one w h.1 h.2)
    else diracProb (qSeq 0)
  have hsub : rationalDiracMeasures qSeq ⊆ range f := by
    rintro P ⟨M, w, hw0, hw1, _, rfl⟩
    refine ⟨⟨M, w⟩, ?_⟩
    simp [f, hw0, hw1]
  exact (Set.countable_range f).mono hsub

/-- Real-weight finite Dirac simplex `\mathcal{P}_M(Q)` supported on `{qSeq 0, ..., qSeq (M - 1)}`
(`main.tex:244`, `578`). -/
@[expose] def simplexMeasures (qSeq : ℕ → Q) (M : ℕ) : Set (LevyProkhorov (ProbabilityMeasure Q)) :=
  {P | ∃ (w : Fin M → ℝ≥0) (hw : ∑ j, w j = 1),
    P = finiteDiracProb (fun j : Fin M ↦ qSeq j.val) w hw}

@[simp]
theorem mem_simplexMeasures_iff (qSeq : ℕ → Q) (M : ℕ)
    (P : LevyProkhorov (ProbabilityMeasure Q)) :
    P ∈ simplexMeasures qSeq M ↔
      ∃ (w : Fin M → ℝ≥0) (hw : ∑ j, w j = 1),
        P = finiteDiracProb (fun j : Fin M ↦ qSeq j.val) w hw :=
  Iff.rfl

/-- Nestedness `\mathcal{P}_{M₁}(Q) ⊆ \mathcal{P}_{M₂}(Q)` for `M₁ ≤ M₂`. -/
theorem simplexMeasures_mono (qSeq : ℕ → Q) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    simplexMeasures qSeq M₁ ⊆ simplexMeasures qSeq M₂ := by
  rintro P ⟨w, hw, rfl⟩
  let emb : Fin M₁ ↪ Fin M₂ := Fin.castLEEmb hM
  let w' : Fin M₂ → ℝ≥0 := fun j ↦ if hj : j.val < M₁ then w ⟨j.val, hj⟩ else 0
  have hw'_emb : ∀ i : Fin M₁, w' (emb i) = w i := fun i ↦ by
    simp [w', emb, i.isLt]
  have hw'_out : ∀ j : Fin M₂, j ∉ Finset.univ.map emb → w' j = 0 := by
    intro j hj
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Fin.castLEEmb_apply] at hj
    have hnot : ¬ j.val < M₁ := fun hlt ↦ hj ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
    simp [w', hnot]
  have hw'_sum : ∑ j : Fin M₂, w' j = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
      (fun j _ hj ↦ hw'_out j hj), Finset.sum_map]
    simp [hw'_emb, hw]
  refine ⟨w', hw'_sum, ?_⟩
  apply LevyProkhorov.toMeasure_injective
  apply ProbabilityMeasure.toMeasure_injective
  simp only [toMeasure_finiteDiracProb]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
    (fun j _ hj ↦ by simp [hw'_out j hj]), Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change w i • Measure.dirac (qSeq i.val) = w' (emb i) • Measure.dirac (qSeq (emb i).val)
  rw [hw'_emb i]
  rfl

/-- `\mathcal{P}_M(Q)` is compact in `(LevyProkhorov (ProbabilityMeasure Q), ρ)`. -/
theorem isCompact_simplexMeasures [MetricSpace Q] [BorelSpace Q] (qSeq : ℕ → Q) (M : ℕ) :
    IsCompact (simplexMeasures qSeq M) := by
  by_cases hM : M = 0
  · subst hM
    have hempty : simplexMeasures qSeq 0 = ∅ := by
      ext P
      simp [simplexMeasures]
    rw [hempty]
    exact isCompact_empty
  let S : Set (Fin M → Icc (0 : ℝ≥0) 1) :=
    {u | ∑ j : Fin M, (u j : ℝ≥0) = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq (by fun_prop) continuous_const
  have hS_comp : IsCompact S := hS_closed.isCompact
  let φ : S → LevyProkhorov (ProbabilityMeasure Q) := fun u ↦
    finiteDiracProb (fun j : Fin M ↦ qSeq j.val) (fun j ↦ (u.1 j : ℝ≥0)) u.2
  have hcont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro u ε hε
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
    refine ⟨ε / (2 * M), div_pos hε (by positivity), fun v hv ↦ ?_⟩
    refine (dist_finiteDiracProb_le _ _ _ _ _).trans_lt ?_
    calc ∑ j : Fin M, |((v.1 j : ℝ≥0) : ℝ) - ((u.1 j : ℝ≥0) : ℝ)|
        ≤ ∑ _j : Fin M, (ε / (2 * M)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← NNReal.dist_eq]
          have hsub : dist (v.1 j) (u.1 j) ≤ dist v.1 u.1 := dist_le_pi_dist v.1 u.1 j
          exact (hsub.trans_lt hv).le
      _ = (M : ℝ) * (ε / (2 * M)) := by simp
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have himg : simplexMeasures qSeq M = range φ := by
    ext P
    simp only [simplexMeasures, mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw_le : ∀ j, w j ≤ 1 := fun j ↦
        (Finset.single_le_sum (f := w) (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans hw.le
      refine ⟨⟨fun j ↦ ⟨w j, zero_le, hw_le j⟩, hw⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨fun j ↦ (u.1 j : ℝ≥0), u.2, rfl⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  rw [himg]
  exact isCompact_range hcont

/-- Every element of `rationalDiracMeasures qSeq` belongs to `simplexMeasures qSeq M` for some
`M`. -/
theorem rationalDiracMeasures_subset_iUnion_simplexMeasures (qSeq : ℕ → Q) :
    rationalDiracMeasures qSeq ⊆ ⋃ M : ℕ, simplexMeasures qSeq M := by
  rintro P ⟨M, w, hw0, hw1, hw_nn, rfl⟩
  rw [mem_iUnion]
  exact ⟨M, fun j ↦ ⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩, hw_nn, rfl⟩

/-- Rational simplex approximation of real simplex weights in `ℓ¹`. -/
private theorem exists_rat_simplex_approx {M : ℕ} [NeZero M] (w : Fin M → ℝ≥0)
    (hw : ∑ j, w j = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : Fin M → ℚ), (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧
      ∑ j, |(q j : ℝ) - (w j : ℝ)| < δ := by
  set δ' := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le_one : δ' ≤ 1 := min_le_right _ _
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hstep : δ' / (8 * M) < δ' / (4 * M) := by gcongr; norm_num
  have happrox : ∀ j : Fin M, ∃ r : ℚ, 0 ≤ r ∧ |(r : ℝ) - (w j : ℝ)| < δ' / (4 * M) := by
    intro j
    have hwj : (0 : ℝ) ≤ (w j : ℝ) := (w j).coe_nonneg
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 ((w j : ℝ) - δ' / (8 * M)) <
        (w j : ℝ) + δ' / (8 * M) by
      apply max_lt
      · linarith [show 0 < δ' / (8 * M) by positivity]
      · linarith [show 0 < δ' / (8 * M) by positivity])
    have hr0 : (0 : ℝ) ≤ r := (le_max_left _ _).trans hr1.le
    refine ⟨r, Rat.cast_nonneg.1 hr0, ?_⟩
    rw [abs_lt]
    have hlt1 : (w j : ℝ) - δ' / (8 * M) < r := (le_max_right _ _).trans_lt hr1
    constructor <;> linarith
  choose r hr0 hr_dist using happrox
  let S : ℚ := ∑ j : Fin M, r j
  have hsum_lt : ∑ j : Fin M, |(r j : ℝ) - (w j : ℝ)| < δ' / 4 := by
    calc ∑ j : Fin M, |(r j : ℝ) - (w j : ℝ)|
        < ∑ _j : Fin M, (δ' / (4 * M)) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          fun j _ ↦ hr_dist j
      _ = (M : ℝ) * (δ' / (4 * M)) := by simp
      _ = δ' / 4 := by field_simp
  have hw_real_sum : ∑ j : Fin M, (w j : ℝ) = 1 := by exact_mod_cast hw
  have hS_diff : |(S : ℝ) - 1| ≤ ∑ j : Fin M, |(r j : ℝ) - (w j : ℝ)| := by
    rw [← hw_real_sum]
    push_cast [S]
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hS_gt_half : (1 / 2 : ℝ) < (S : ℝ) := by
    linarith [(abs_sub_lt_iff.mp (hS_diff.trans_lt hsum_lt)).2]
  have hS_real_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hS_pos : 0 < S := Rat.cast_pos.1 hS_real_pos
  let q : Fin M → ℚ := fun j ↦ r j / S
  refine ⟨q, fun j ↦ div_nonneg (hr0 j) hS_pos.le, ?_, ?_⟩
  · simp only [q, ← Finset.sum_div, S]
    exact div_self hS_pos.ne'
  · have hterm : ∀ j : Fin M, |(q j : ℝ) - (w j : ℝ)| ≤
        2 * (|(r j : ℝ) - (w j : ℝ)| + |(S : ℝ) - 1| * (w j : ℝ)) := by
      intro j
      have hwj : (0 : ℝ) ≤ (w j : ℝ) := (w j).coe_nonneg
      have hq_cast : (q j : ℝ) = (r j : ℝ) / (S : ℝ) := Rat.cast_div _ _
      rw [hq_cast]
      have hid : (r j : ℝ) / (S : ℝ) - (w j : ℝ) =
          ((r j : ℝ) - (w j : ℝ) + (1 - (S : ℝ)) * (w j : ℝ)) / (S : ℝ) := by
        field_simp [hS_real_pos.ne']
        ring
      rw [hid, abs_div, abs_of_pos hS_real_pos]
      have hnum : |(r j : ℝ) - (w j : ℝ) + (1 - (S : ℝ)) * (w j : ℝ)| ≤
          |(r j : ℝ) - (w j : ℝ)| + |(S : ℝ) - 1| * (w j : ℝ) := by
        calc |(r j : ℝ) - (w j : ℝ) + (1 - (S : ℝ)) * (w j : ℝ)|
            ≤ |(r j : ℝ) - (w j : ℝ)| + |(1 - (S : ℝ)) * (w j : ℝ)| := abs_add_le _ _
          _ = |(r j : ℝ) - (w j : ℝ)| + |(S : ℝ) - 1| * (w j : ℝ) := by
              rw [abs_mul, abs_sub_comm 1 (S : ℝ), abs_of_nonneg hwj]
      rw [div_le_iff₀ hS_real_pos]
      have hmul : 1 * (|(r j : ℝ) - (w j : ℝ)| + |(S : ℝ) - 1| * (w j : ℝ)) ≤
          (2 * (S : ℝ)) * (|(r j : ℝ) - (w j : ℝ)| + |(S : ℝ) - 1| * (w j : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc ∑ j : Fin M, |(q j : ℝ) - (w j : ℝ)|
        ≤ ∑ j : Fin M, 2 * (|(r j : ℝ) - (w j : ℝ)| + |(S : ℝ) - 1| * (w j : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 2 * ((∑ j : Fin M, |(r j : ℝ) - (w j : ℝ)|) +
            |(S : ℝ) - 1| * (∑ j : Fin M, (w j : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * ((∑ j : Fin M, |(r j : ℝ) - (w j : ℝ)|) + |(S : ℝ) - 1|) := by
          rw [hw_real_sum, mul_one]
      _ ≤ 2 * ((∑ j : Fin M, |(r j : ℝ) - (w j : ℝ)|) +
            (∑ j : Fin M, |(r j : ℝ) - (w j : ℝ)|)) := by gcongr
      _ < 2 * (δ' / 4 + δ' / 4) := by linarith
      _ = δ' := by ring
      _ ≤ δ := min_le_left _ _

/-- Density of `⋃ M, simplexMeasures qSeq M` when `qSeq` has dense range in `Q`. -/
theorem dense_iUnion_simplexMeasures [MetricSpace Q] [BorelSpace Q]
    {qSeq : ℕ → Q} (hq : DenseRange qSeq) :
    Dense (⋃ M : ℕ, simplexMeasures qSeq M) := by
  rw [Metric.dense_iff]
  intro P ε hε
  set r := ε / 4
  have hr_pos : 0 < r := by positivity
  let A : ℕ → Set Q := disjointed fun k ↦ Metric.ball (qSeq k) r
  have hA_meas : ∀ k, MeasurableSet (A k) :=
    MeasurableSet.disjointed fun _ ↦ Metric.isOpen_ball.measurableSet
  have hA_disj : Pairwise (Disjoint on A) := disjoint_disjointed _
  have hA_cover : ⋃ k : ℕ, A k = univ := by
    rw [iUnion_disjointed]
    exact hq.iUnion_uniformity_ball (Metric.dist_mem_uniformity hr_pos)
  have htend : Tendsto (fun M : ℕ ↦ (P.toMeasure : Measure Q) (⋃ k ≥ M, A k))
      atTop (𝓝 0) :=
    tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
      (fun k ↦ (hA_meas k).nullMeasurableSet) hA_disj
  have hev := (tendsto_order.mp htend).2 (ENNReal.ofReal r) (ENNReal.ofReal_pos.2 hr_pos)
  rw [eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  set M := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail : (P.toMeasure : Measure Q) (⋃ k ≥ M, A k) < ENNReal.ofReal r :=
    hM₀ M (le_max_left _ _)
  let tailMass : ℝ≥0 := ((P.toMeasure : Measure Q) (⋃ k ≥ M, A k)).toNNReal
  let w0 : Fin M → ℝ≥0 := fun j ↦
    if j.val = 0 then ((P.toMeasure : Measure Q) (A 0)).toNNReal + tailMass
    else ((P.toMeasure : Measure Q) (A j.val)).toNNReal
  have hw0_sum : ∑ j : Fin M, w0 j = 1 := by
    have huniv_split : (univ : Set Q) = (⋃ j : Fin M, A j.val) ∪ (⋃ k ≥ M, A k) := by
      rw [← hA_cover]
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hkM : k < M
        · exact Or.inl ⟨⟨k, hkM⟩, hk⟩
        · exact Or.inr ⟨k, Nat.le_of_not_lt hkM, hk⟩
      · rintro (⟨j, hj⟩ | ⟨k, _, hk⟩)
        · exact ⟨j.val, hj⟩
        · exact ⟨k, hk⟩
    have hdisj_split : Disjoint (⋃ j : Fin M, A j.val) (⋃ k ≥ M, A k) := by
      rw [disjoint_iUnion_left]
      intro j
      rw [disjoint_iUnion₂_right]
      intro k hk
      exact hA_disj (by omega)
    have hmeas_union : MeasurableSet (⋃ k ≥ M, A k) :=
      MeasurableSet.biUnion (to_countable _) fun k _ ↦ hA_meas k
    have h1 : (P.toMeasure : Measure Q) univ =
        (∑ j : Fin M, (P.toMeasure : Measure Q) (A j.val)) +
          (P.toMeasure : Measure Q) (⋃ k ≥ M, A k) := by
      rw [huniv_split, measure_union hdisj_split hmeas_union,
        measure_iUnion (ι := Fin M)
          (fun i j hij ↦ hA_disj (fun h : i.val = j.val ↦ hij (Fin.ext h)))
          (fun j ↦ hA_meas j.val), tsum_fintype]
    have h2 : ∑ j : Fin M, w0 j =
        (∑ j : Fin M, ((P.toMeasure : Measure Q) (A j.val)).toNNReal) + tailMass := by
      have hsplit : ∑ j : Fin M, w0 j =
          ∑ j : Fin M, (((P.toMeasure : Measure Q) (A j.val)).toNNReal +
            if j.val = 0 then tailMass else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [w0]
        split_ifs with hj0
        · simp [hj0]
        · simp
      rw [hsplit, Finset.sum_add_distrib]
      congr 1
      have h0 : (⟨0, hM_pos⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, hM_pos⟩]
      · simp
      · intro j _ hj
        have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [this]
      · intro hnot; exact absurd h0 hnot
    rw [← ENNReal.coe_inj]
    push_cast [h2]
    simp only [ENNReal.coe_toNNReal (measure_ne_top _ _), tailMass]
    rw [← h1]
    exact measure_univ
  set P_approx := finiteDiracProb (fun j : Fin M ↦ qSeq j.val) w0 hw0_sum
  have hP_approx_mem : P_approx ∈ ⋃ k : ℕ, simplexMeasures qSeq k :=
    mem_iUnion.2 ⟨M, w0, hw0_sum, rfl⟩
  refine ⟨P_approx, ?_, hP_approx_mem⟩
  rw [Metric.mem_ball, dist_comm, LevyProkhorov.dist_probabilityMeasure_def]
  apply lt_of_le_of_lt _ (show 2 * r < ε by dsimp [r]; linarith)
  apply levyProkhorovDist_le_of_forall_le _ _ (by positivity)
  intro δ B hδ hB
  have hδ_pos : 0 < δ := (by positivity : (0 : ℝ) ≤ 2 * r).trans_lt hδ
  have hB_split : B ⊆ (⋃ j : Fin M, B ∩ A j.val) ∪ (⋃ k ≥ M, A k) := by
    intro x hx
    have hx_univ : x ∈ ⋃ k : ℕ, A k := hA_cover.symm ▸ mem_univ x
    rw [mem_iUnion] at hx_univ
    rcases hx_univ with ⟨k, hk⟩
    by_cases hkM : k < M
    · exact Or.inl (mem_iUnion.2 ⟨⟨k, hkM⟩, hx, hk⟩)
    · exact Or.inr (mem_iUnion_of_mem k (mem_iUnion_of_mem (Nat.le_of_not_lt hkM) hk))
  have hB_le : (P.toMeasure : Measure Q) B ≤
      (∑ j : Fin M, (P.toMeasure : Measure Q) (B ∩ A j.val)) +
        (P.toMeasure : Measure Q) (⋃ k ≥ M, A k) := by
    calc (P.toMeasure : Measure Q) B
        ≤ (P.toMeasure : Measure Q) ((⋃ j : Fin M, B ∩ A j.val) ∪ (⋃ k ≥ M, A k)) :=
          measure_mono hB_split
      _ ≤ (P.toMeasure : Measure Q) (⋃ j : Fin M, B ∩ A j.val) +
            (P.toMeasure : Measure Q) (⋃ k ≥ M, A k) := measure_union_le _ _
      _ = (∑ j : Fin M, (P.toMeasure : Measure Q) (B ∩ A j.val)) +
            (P.toMeasure : Measure Q) (⋃ k ≥ M, A k) := by
          rw [measure_iUnion (ι := Fin M)
            (fun i j hij ↦ (hA_disj (fun h : i.val = j.val ↦ hij (Fin.ext h))).mono
              inter_subset_right inter_subset_right) (fun j ↦ hB.inter (hA_meas j.val)),
            tsum_fintype]
  have hterm : ∀ j : Fin M, (P.toMeasure : Measure Q) (B ∩ A j.val) ≤
      ((P.toMeasure : Measure Q) (A j.val)) *
        Measure.dirac (qSeq j.val) (thickening δ B) := by
    intro j
    by_cases hne : (B ∩ A j.val).Nonempty
    · rcases hne with ⟨x, hxB, hxA⟩
      have hx_ball : x ∈ Metric.ball (qSeq j.val) r :=
        disjointed_subset (fun k ↦ Metric.ball (qSeq k) r) j.val hxA
      have hq_thick : qSeq j.val ∈ thickening δ B := by
        rw [mem_thickening_iff]
        refine ⟨x, hxB, ?_⟩
        rw [Metric.mem_ball, dist_comm] at hx_ball
        linarith
      rw [Measure.dirac_apply' _ isOpen_thickening.measurableSet,
        Set.indicator_of_mem hq_thick, Pi.one_apply, mul_one]
      exact measure_mono inter_subset_right
    · rw [not_nonempty_iff_eq_empty] at hne
      simp [hne]
  calc (P.toMeasure : Measure Q) B
      ≤ (∑ j : Fin M, ((P.toMeasure : Measure Q) (A j.val)) *
          Measure.dirac (qSeq j.val) (thickening δ B)) +
          (P.toMeasure : Measure Q) (⋃ k ≥ M, A k) :=
        hB_le.trans (add_le_add (Finset.sum_le_sum fun j _ ↦ hterm j) le_rfl)
    _ ≤ (∑ j : Fin M, (w0 j : ℝ≥0∞) *
          Measure.dirac (qSeq j.val) (thickening δ B)) + ENNReal.ofReal δ := by
        have htail_le : (P.toMeasure : Measure Q) (⋃ k ≥ M, A k) ≤ ENNReal.ofReal δ :=
          htail.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
        refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) htail_le
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        dsimp [w0]
        split_ifs with hj0
        · rw [hj0, ENNReal.coe_add, ENNReal.coe_toNNReal (measure_ne_top _ _)]
          exact le_self_add
        · rw [ENNReal.coe_toNNReal (measure_ne_top _ _)]
    _ = (P_approx.toMeasure : Measure Q) (thickening δ B) + ENNReal.ofReal δ := by
        simp only [P_approx, toMeasure_finiteDiracProb, finset_sum_measure_apply, smul_apply,
          smul_eq_mul]

/-- Density of the countable rational-weight Dirac family `\tilde{\mathcal{P}}_d(Q)` in
`(LevyProkhorov (ProbabilityMeasure Q), ρ)` when `qSeq` has dense range (`main.tex:238-241`). -/
theorem dense_rationalDiracMeasures [MetricSpace Q] [BorelSpace Q]
    {qSeq : ℕ → Q} (hq : DenseRange qSeq) :
    Dense (rationalDiracMeasures qSeq) := by
  rw [Metric.dense_iff]
  intro P ε hε
  obtain ⟨P_real, hP_mem, hP_ball⟩ := Metric.dense_iff.mp (dense_iUnion_simplexMeasures hq) P
    (ε / 2) (half_pos hε)
  rw [mem_iUnion] at hP_ball
  rcases hP_ball with ⟨M, w, hw, rfl⟩
  have hM_ne : NeZero M := ⟨by
    rintro rfl
    simp at hw⟩
  obtain ⟨q, hq0, hq1, hsum_lt⟩ := exists_rat_simplex_approx w hw (half_pos hε)
  set P_rat := finiteDiracProb (fun j : Fin M ↦ qSeq j.val)
    (fun j ↦ ratToNNReal (q j) (hq0 j))
    (ratToNNReal_sum_eq_one q hq0 hq1)
  have hP_rat_mem : P_rat ∈ rationalDiracMeasures qSeq :=
    ⟨M, q, hq0, hq1, ratToNNReal_sum_eq_one q hq0 hq1, rfl⟩
  refine ⟨P_rat, ?_, hP_rat_mem⟩
  rw [Metric.mem_ball] at hP_mem ⊢
  calc dist P_rat P
      ≤ dist P_rat (finiteDiracProb (fun j : Fin M ↦ qSeq j.val) w hw) +
        dist (finiteDiracProb (fun j : Fin M ↦ qSeq j.val) w hw) P :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
        add_lt_add ((dist_finiteDiracProb_le _ _ _ _ _).trans_lt hsum_lt) hP_mem
    _ = ε := add_halves ε

end DiscreteSubsets

end ProhorovGeometry

section StatisticalModel

variable {H Q : Type*}

/-- Multi-subject discrete-time state recursion (`main.tex:197-198`):
`x_{k,i} = g_{k-1}(x_{k-1,i}, u_{k-1,i}; q)` with `x_{0,i} = φ_{0,i}`. -/
@[expose] def discreteState {ν : ℕ} (g : ℕ → H → (Fin ν → ℝ) → Q → H)
    (x₀ : H) (u : ℕ → Fin ν → ℝ) (q : Q) : ℕ → H
  | 0 => x₀
  | k + 1 => g k (discreteState g x₀ u q k) (u k) q

@[simp]
theorem discreteState_zero {ν : ℕ} (g : ℕ → H → (Fin ν → ℝ) → Q → H)
    (x₀ : H) (u : ℕ → Fin ν → ℝ) (q : Q) :
    discreteState g x₀ u q 0 = x₀ := rfl

@[simp]
theorem discreteState_succ {ν : ℕ} (g : ℕ → H → (Fin ν → ℝ) → Q → H)
    (x₀ : H) (u : ℕ → Fin ν → ℝ) (q : Q) (k : ℕ) :
    discreteState g x₀ u q (k + 1) = g k (discreteState g x₀ u q k) (u k) q := rfl

/-- Multi-subject discrete-time scalar output (`main.tex:202`):
`y_{k,i}(q) = h_k(x_{k,i}(q), φ_{0,i}, u_{k,i}; q)`. -/
@[expose] def discreteOutput {ν : ℕ} (g : ℕ → H → (Fin ν → ℝ) → Q → H)
    (h : ℕ → H → H → (Fin ν → ℝ) → Q → ℝ)
    (x₀ : H) (u : ℕ → Fin ν → ℝ) (k : ℕ) (q : Q) : ℝ :=
  h k (discreteState g x₀ u q k) x₀ (u k) q

@[simp]
theorem discreteOutput_apply {ν : ℕ} (g : ℕ → H → (Fin ν → ℝ) → Q → H)
    (h : ℕ → H → H → (Fin ν → ℝ) → Q → ℝ)
    (x₀ : H) (u : ℕ → Fin ν → ℝ) (k : ℕ) (q : Q) :
    discreteOutput g h x₀ u k q = h k (discreteState g x₀ u q k) x₀ (u k) q := rfl

/-- Aggregate population mean output (`main.tex:212`):
`\bar{y}_{k,i}(P) = \int_Q y_{k,i}(q) \, dP(q)`. -/
@[expose] def expectedOutput [MeasurableSpace Q] (y : Q → ℝ)
    (P : LevyProkhorov (ProbabilityMeasure Q)) : ℝ :=
  ∫ q, y q ∂(P.toMeasure : Measure Q)

@[simp]
theorem expectedOutput_apply [MeasurableSpace Q] (y : Q → ℝ)
    (P : LevyProkhorov (ProbabilityMeasure Q)) :
    expectedOutput y P = ∫ q, y q ∂(P.toMeasure : Measure Q) := rfl

/-- Noisy statistical observation model (`\label{eq.6}`, `main.tex:208`):
`Y_{k,i}(ω) = \bar{y}_{k,i}(P₀) + e_{k,i}(ω)`. -/
@[expose] def noisyObservation {Ω : Type*} (yBar₀ : ℝ) (e : Ω → ℝ) (ω : Ω) : ℝ :=
  yBar₀ + e ω

@[simp]
theorem noisyObservation_apply {Ω : Type*} (yBar₀ : ℝ) (e : Ω → ℝ) (ω : Ω) :
    noisyObservation yBar₀ e ω = yBar₀ + e ω := rfl

/-- Single-subject least-squares objective `J_{n_i}(y_i; P)` (`main.tex:274`). -/
@[expose] def subjectLoss [MeasurableSpace Q] {nᵢ : ℕ} (yData : Fin nᵢ → ℝ)
    (yBar : Fin nᵢ → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (P : LevyProkhorov (ProbabilityMeasure Q)) : ℝ :=
  ∑ k : Fin nᵢ, (yData k - yBar k P) ^ 2

@[simp]
theorem subjectLoss_apply [MeasurableSpace Q] {nᵢ : ℕ} (yData : Fin nᵢ → ℝ)
    (yBar : Fin nᵢ → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (P : LevyProkhorov (ProbabilityMeasure Q)) :
    subjectLoss yData yBar P = ∑ k : Fin nᵢ, (yData k - yBar k P) ^ 2 := rfl

/-- Multi-subject variable-length least-squares objective `J_{\bm{n},m}(y; P)` (`main.tex:248`,
`278`). -/
@[expose] def aggregateLoss [MeasurableSpace Q] {m : ℕ} {n : Fin m → ℕ}
    (yData : ∀ i : Fin m, Fin (n i) → ℝ)
    (yBar : ∀ i : Fin m, Fin (n i) → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (P : LevyProkhorov (ProbabilityMeasure Q)) : ℝ :=
  ∑ i : Fin m, subjectLoss (yData i) (yBar i) P

@[simp]
theorem aggregateLoss_apply [MeasurableSpace Q] {m : ℕ} {n : Fin m → ℕ}
    (yData : ∀ i : Fin m, Fin (n i) → ℝ)
    (yBar : ∀ i : Fin m, Fin (n i) → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (P : LevyProkhorov (ProbabilityMeasure Q)) :
    aggregateLoss yData yBar P = ∑ i : Fin m, subjectLoss (yData i) (yBar i) P := rfl

/-- Padded uniform-grid least-squares objective `J_{n,m}(Y; P)` (`main.tex:316`). -/
@[expose] def uniformGridLoss [MeasurableSpace Q] {m n : ℕ}
    (yData : Fin m → Fin n → ℝ)
    (yBar : Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (P : LevyProkhorov (ProbabilityMeasure Q)) : ℝ :=
  ∑ i : Fin m, ∑ k : Fin n, (yData i k - yBar i k P) ^ 2

@[simp]
theorem uniformGridLoss_apply [MeasurableSpace Q] {m n : ℕ}
    (yData : Fin m → Fin n → ℝ)
    (yBar : Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (P : LevyProkhorov (ProbabilityMeasure Q)) :
    uniformGridLoss yData yBar P = ∑ i : Fin m, ∑ k : Fin n, (yData i k - yBar i k P) ^ 2 := rfl

end StatisticalModel

end Papers.arxiv_2304_11806
