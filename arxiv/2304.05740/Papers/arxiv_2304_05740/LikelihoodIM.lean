module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin,
   "Possibility-theoretic statistical inference offers performance and probativeness
   assurances", arXiv:2304.05740, https://arxiv.org/abs/2304.05740, DOI:
   https://doi.org/10.1016/j.ijar.2023.109060. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.InferentialModel.Extension
public import PaperLib.Statistics.InferentialModel.FalseConfidence

import Mathlib.MeasureTheory.Measure.Real

/-!
# Likelihood-Driven Inferential Models, Consonance, and Strong Validity

Formalization of Section 2 (`S:background`: `SS:two` and `SS:ims`) of Cella and Martin,
*Possibility-theoretic statistical inference offers performance and probativeness assurances*
(`arXiv:2304.05740`):

1. **False confidence of precise posterior assignments** (`false_confidence_singleton_compl`,
   `false_confidence_singleton_compl_hasFalseConfidence`): for any data-dependent posterior
   probability distribution $Q_y$ assigning zero mass to $\{\theta\}$ $P_\theta$-almost
   everywhere, the false hypothesis $H = \{\theta\}^c$ satisfies $\theta \notin H$ and
   $P_\theta^{\mathrm{r}}\{Q_Y(H) > \tau\} = 1 > \rho$ for all $(\rho, \tau) \in (0, 1)^2$.
2. **Bounded and strongly calibrated contours** (`IsBoundedContour`,
   `IsStronglyCalibratedContour`, `isStronglyCalibratedContour_scoreContour`): unit-valued contours
   and frequentist strong calibration via `ProbabilityTheory.scoreContour`.
3. **Relative likelihood and likelihood-driven possibility contour** (`IsMLE`,
   `relativeLikelihood`, `likelihoodContour`, `isPossibilityContour_likelihoodContour`):
   $R(y, \theta) = L_y(\theta) / L_y(\hat{\theta}_y)$ and
   $\pi_y(\theta) = P_\theta^{\mathrm{r}}\{R(Y, \theta) \le R(y, \theta)\}$, attaining $1$ at
   $\hat{\theta}_y$ and forming a `ProbabilityTheory.IsPossibilityContour`.
4. **Necessity–possibility measure pair, ordering, consonance, and Zadeh marginalization**
   (`imUpperPossibility`, `imLowerPossibility`, `imLowerPossibility_le_imUpperPossibility`,
   `imLowerPossibility_eq_zero_of_imUpperPossibility_lt_one`,
   `imUpperPossibility_eq_one_of_imLowerPossibility_pos`, `marginalLikelihoodContour`,
   `marginalUpperPossibility`, `marginalLowerPossibility`).
5. **Strong validity of the likelihood-driven IM** (`im_strong_validity`,
   `isStronglyCalibratedContour_likelihoodContour`):
   $\sup_{\theta \in \mathbb{T}} P_\theta^{\mathrm{r}}\{\pi_Y(\theta) \le \alpha\} \le \alpha$ for
   all $\alpha \in [0, 1]$.

## Main declarations

- `Papers.arxiv_2304_05740.false_confidence_singleton_compl`,
  `Papers.arxiv_2304_05740.false_confidence_closedBall_compl`,
  `Papers.arxiv_2304_05740.false_confidence_counterexample_dirac`: false confidence phenomenon
  for precise posterior probability assignments and necessity of the atomless-at-$\theta$
  assumption (Section 2.1, line 226).
- `Papers.arxiv_2304_05740.IsBoundedContour`,
  `Papers.arxiv_2304_05740.IsStronglyCalibratedContour`: bounded and strongly calibrated
  contour predicates.
- `Papers.arxiv_2304_05740.IsMLE`, `Papers.arxiv_2304_05740.relativeLikelihood`,
  `Papers.arxiv_2304_05740.likelihoodContour`,
  `Papers.arxiv_2304_05740.isPossibilityContour_likelihoodContour`: relative likelihood and
  likelihood-driven possibility contour (Section 2.2, Eq. (1)).
- `Papers.arxiv_2304_05740.imUpperPossibility`, `Papers.arxiv_2304_05740.imLowerPossibility`,
  `Papers.arxiv_2304_05740.imLowerPossibility_le_imUpperPossibility`,
  `Papers.arxiv_2304_05740.imLowerPossibility_eq_zero_of_imUpperPossibility_lt_one`,
  `Papers.arxiv_2304_05740.imUpperPossibility_eq_one_of_imLowerPossibility_pos`: necessity–
  possibility measure pair, dominance ordering, and zero–one consonance constraints (Section 2.2,
  Eqs. (2)–(4)).
- `Papers.arxiv_2304_05740.marginalLikelihoodContour`,
  `Papers.arxiv_2304_05740.marginalUpperPossibility`,
  `Papers.arxiv_2304_05740.marginalLowerPossibility`,
  `Papers.arxiv_2304_05740.marginalPossibility_eq_preimage`: Zadeh extension contour and
  marginal IM capacities for features $\Phi = f(\Theta)$ (Section 2.2, Eq. (5)).
- `Papers.arxiv_2304_05740.im_strong_validity`,
  `Papers.arxiv_2304_05740.isStronglyCalibratedContour_likelihoodContour`: strong validity of the
  likelihood-driven IM (Theorem 1, Eq. (6)).

## Source correspondence

- `extended3.tex` Section 2: false confidence display (line 226), relative likelihood
  (line 262), Eq. (1) (lines 264–267), Eq. (2) (lines 269–272), Eq. (3) (lines 274–277),
  Eq. (4) (lines 281–284), Eq. (5) (lines 300–305), and Theorem 1 / Eq. (6) (lines 312–319).

## Formalization Notes

- **Section 2.1 (`extended3.tex:225–226`)**: The cited False Confidence Theorem assumes a
  diffuse/continuous posterior assigning zero mass to $\{\theta\}$ $P_\theta$-almost everywhere
  (`∀ᵐ y ∂(P θ), (Q y) {θ} = 0`), which is left implicit in `extended3.tex:226`. Without this
  condition, a point-mass posterior $Q_y = \delta_\theta$ trivially assigns $Q_y(H) = 0$ to
  every false assertion $H \not\ni \theta$ (`false_confidence_counterexample_dirac`). Both the
  singleton-complement form (`false_confidence_singleton_compl`) and the metric closed-ball
  complement form (`false_confidence_closedBall_compl`) are formalized.
-/

public section

namespace Papers.arxiv_2304_05740

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section TwoTheoryFalseConfidence

/-- **False Confidence of Precise Posterior Assignments (Section 2.1)**: if a data-dependent
probability measure $Q_y$ on $\mathbb{T}$ assigns zero mass to $\{\theta\}$ $P_\theta$-almost
everywhere, then for every $(\rho, \tau) \in (0, 1)^2$ the false assertion $H = \{\theta\}^c$
satisfies $\theta \notin H$ and $P_\theta^{\mathrm{r}}\{Q_Y(H) > \tau\} = 1 > \rho$. -/
theorem false_confidence_singleton_compl {Sample Param : Type*} [MeasurableSpace Sample]
    [MeasurableSpace Param] (P : Param → Measure Sample) (Q : Sample → Measure Param)
    [∀ θ, IsProbabilityMeasure (P θ)] [∀ y, IsProbabilityMeasure (Q y)]
    (θ : Param) (hnull : ∀ᵐ y ∂(P θ), (Q y) {θ} = 0)
    {ρ τ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ H : Set Param, θ ∉ H ∧ ρ < (P θ).real {y : Sample | τ < (Q y).real H} := by
  refine ⟨{θ}ᶜ, notMem_compl_iff.mpr (mem_singleton θ), ?_⟩
  let α : ℝ := (1 - τ) / 2
  have hα : α ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [α]; linarith [hτ.2], by dsimp only [α]; linarith [hτ.1]⟩
  have h1 : (P θ).real {y : Sample | 1 - α ≤ (Q y).real {θ}ᶜ} = 1 :=
    measureReal_compl_singleton_ge_eq_one_of_ae_singleton_eq_zero hnull hα
  have hsub : {y : Sample | 1 - α ≤ (Q y).real {θ}ᶜ} ⊆ {y : Sample | τ < (Q y).real {θ}ᶜ} :=
    fun y hy ↦ by
      change 1 - α ≤ (Q y).real {θ}ᶜ at hy
      change τ < (Q y).real {θ}ᶜ
      dsimp only [α] at hy
      linarith [hτ.2]
  have hge1 : 1 ≤ (P θ).real {y : Sample | τ < (Q y).real {θ}ᶜ} :=
    h1 ▸ measureReal_mono hsub
  have heq1 : (P θ).real {y : Sample | τ < (Q y).real {θ}ᶜ} = 1 :=
    le_antisymm measureReal_le_one hge1
  rw [heq1]
  exact hρ.2

/-- Exact `ProbabilityTheory.HasFalseConfidenceAt` witness for `{θ}ᶜ` under a precise posterior
assigning `P_θ`-a.s. zero mass to `{θ}`. -/
theorem false_confidence_singleton_compl_hasFalseConfidence {Sample Param : Type*}
    [MeasurableSpace Sample] [MeasurableSpace Param]
    (P : Param → Measure Sample) (Q : Sample → Measure Param)
    [∀ θ, IsProbabilityMeasure (P θ)] [∀ y, IsProbabilityMeasure (Q y)]
    (θ : Param) (hnull : ∀ᵐ y ∂(P θ), (Q y) {θ} = 0) :
    HasFalseConfidenceAt P (fun y H ↦ (Q y).real H) {θ}ᶜ θ :=
  hasFalseConfidenceAt_compl_singleton_of_ae_singleton_eq_zero hnull

/-- **False Confidence on Metric Closed-Ball Complements (Section 2.1, line 226)**: on a metric
parameter space whose open sets are measurable, if $Q_y(\{\theta\}) = 0$ $P_\theta$-almost
everywhere, then for every $(\rho, \tau) \in (0, 1)^2$ there exists $r > 0$ such that the false
open set $H = (\overline{B}_r(\theta))^c$ satisfies $\theta \notin H$ and
$P_\theta^{\mathrm{r}}\{Q_Y(H) > \tau\} > \rho$. -/
theorem false_confidence_closedBall_compl {Sample Param : Type*} [MeasurableSpace Sample]
    [MetricSpace Param] [MeasurableSpace Param] [OpensMeasurableSpace Param]
    (P : Param → Measure Sample) (Q : Sample → Measure Param)
    [∀ θ, IsProbabilityMeasure (P θ)] [∀ y, IsProbabilityMeasure (Q y)]
    (θ : Param) (hnull : ∀ᵐ y ∂(P θ), (Q y) {θ} = 0)
    {ρ τ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ IsOpen (Metric.closedBall θ r)ᶜ ∧ θ ∉ (Metric.closedBall θ r)ᶜ ∧
      ρ < (P θ).real {y : Sample | τ < (Q y).real (Metric.closedBall θ r)ᶜ} := by
  let B : ℕ → Set Param := fun n ↦ Metric.closedBall θ (1 / ((n : ℝ) + 1))
  have hB_anti : Antitone B := fun m n hmn ↦
    Metric.closedBall_subset_closedBall
      (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦ Metric.isClosed_closedBall.measurableSet
  let E : ℕ → Set Sample := fun n ↦ {y : Sample | τ < (Q y).real (B n)ᶜ}
  have hE_mono : Monotone E := fun m n hmn y hy ↦
    mem_ofPred_eq.mpr <| (mem_ofPred_eq.mp hy).trans_le <|
      measureReal_mono (compl_subset_compl.mpr (hB_anti hmn))
  have hInter : (⋂ n : ℕ, B n) = {θ} := by
    ext x
    simp only [B, mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
    constructor
    · intro hx
      refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (hx n).trans (by linarith)
    · rintro rfl n; simp only [dist_self, one_div, inv_nonneg]; positivity
  have hae_union : ∀ᵐ y ∂(P θ), y ∈ ⋃ n : ℕ, E n := by
    filter_upwards [hnull] with y hy0
    have hlim_zero : Filter.Tendsto (fun n ↦ (Q y).real (B n)) Filter.atTop (nhds 0) := by
      have hlim_enn := tendsto_measure_iInter_atTop
        (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti ⟨0, measure_ne_top (Q y) _⟩
      rw [hInter, hy0] at hlim_enn
      simp only [measureReal_def]
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
    have hlim_one : Filter.Tendsto (fun n ↦ (Q y).real (B n)ᶜ) Filter.atTop (nhds 1) := by
      have heq : (fun n ↦ (Q y).real (B n)ᶜ) = fun n ↦ 1 - (Q y).real (B n) :=
        funext fun n ↦ probReal_compl_eq_one_sub (hB_meas n)
      rw [heq]
      simpa using tendsto_const_nhds.sub hlim_zero
    obtain ⟨n, hn⟩ := (hlim_one.eventually (eventually_gt_nhds hτ.2)).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hunion1 : (P θ).real (⋃ n : ℕ, E n) = 1 := by
    have hge : (1 : ℝ≥0∞) ≤ (P θ) (⋃ n : ℕ, E n) := by
      have hU := measure_union_le (μ := P θ) (⋃ n : ℕ, E n) (⋃ n : ℕ, E n)ᶜ
      rw [union_compl_self, measure_univ, show (P θ) (⋃ n : ℕ, E n)ᶜ = 0 from ae_iff.mp hae_union,
        add_zero] at hU
      exact hU
    rw [measureReal_def]
    exact le_antisymm measureReal_le_one
      (by simpa using ENNReal.toReal_mono (measure_ne_top _ _) hge)
  have hlim_E : Filter.Tendsto (fun n ↦ (P θ).real (E n)) Filter.atTop (nhds 1) := by
    rw [← hunion1]
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top (P θ) _)).comp
      (tendsto_measure_iUnion_atTop hE_mono)
  obtain ⟨n, hn⟩ := (hlim_E.eventually (eventually_gt_nhds hρ.2)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, Metric.isClosed_closedBall.isOpen_compl,
    fun hmem ↦ hmem (Metric.mem_closedBall_self (by positivity)), hn⟩

/-- **Necessity of the Atomless-at-$\theta$ Condition (Section 2.1, line 226)**: without an
atomless/null-singleton hypothesis on $Q_y$ at $\theta$, the false-confidence display fails, as
witnessed by the point-mass posterior $Q_y = \delta_\theta$. -/
theorem false_confidence_counterexample_dirac {Sample Param : Type*} [MeasurableSpace Sample]
    [MeasurableSpace Param] [MeasurableSingletonClass Param]
    (P : Param → Measure Sample)
    (θ : Param) {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) :
    let Q : Sample → Measure Param := fun _ ↦ Measure.dirac θ
    ¬ ∃ H : Set Param, θ ∉ H ∧ ρ < (P θ).real {y : Sample | τ < (Q y).real H} := by
  intro Q ⟨H, hθH, hprob⟩
  have hzero : ∀ y : Sample, (Q y).real H = 0 := fun y ↦ by
    have hle : (Q y).real H ≤ (Q y).real {θ}ᶜ :=
      measureReal_mono (Set.subset_compl_singleton_iff.mpr hθH)
    have hcompl : (Q y).real {θ}ᶜ = 0 := by
      simp [Q, measureReal_def, Measure.dirac_apply' _ (MeasurableSet.singleton θ).compl]
    exact le_antisymm (hle.trans_eq hcompl) measureReal_nonneg
  have hemp : {y : Sample | τ < (Q y).real H} = ∅ := by
    ext y; simp [hzero y, hτ]
  rw [hemp, measureReal_empty] at hprob
  linarith

end TwoTheoryFalseConfidence

section ContourCalibrationAPI

/-- A contour $\pi : \mathbb{T} \to \mathbb{R}$ is bounded if $0 \le \pi(\theta) \le 1$ for all
$\theta \in \mathbb{T}$. -/
def IsBoundedContour {Param : Type*} (π : Param → ℝ) : Prop :=
  ∀ θ : Param, 0 ≤ π θ ∧ π θ ≤ 1

/-- Definitional unfolding of `IsBoundedContour`. -/
lemma isBoundedContour_def {Param : Type*} (π : Param → ℝ) :
    IsBoundedContour π = ∀ θ : Param, 0 ≤ π θ ∧ π θ ≤ 1 := by rfl

/-- Characterization of `IsBoundedContour`. -/
@[simp] lemma isBoundedContour_iff {Param : Type*} {π : Param → ℝ} :
    IsBoundedContour π ↔ ∀ θ : Param, 0 ≤ π θ ∧ π θ ≤ 1 := by rfl

/-- Lower bound $0 \le \pi(\theta)$ for a bounded contour. -/
lemma IsBoundedContour.nonneg {Param : Type*} {π : Param → ℝ} (hπ : IsBoundedContour π)
    (θ : Param) : 0 ≤ π θ :=
  (hπ θ).1

/-- Upper bound $\pi(\theta) \le 1$ for a bounded contour. -/
lemma IsBoundedContour.le_one {Param : Type*} {π : Param → ℝ} (hπ : IsBoundedContour π)
    (θ : Param) : π θ ≤ 1 :=
  (hπ θ).2

/-- Membership $\pi(\theta) \in [0, 1]$ for a bounded contour. -/
lemma IsBoundedContour.mem_Icc {Param : Type*} {π : Param → ℝ} (hπ : IsBoundedContour π)
    (θ : Param) : π θ ∈ Icc (0 : ℝ) 1 :=
  hπ θ

/-- Range of a bounded contour is bounded above by $1$. -/
lemma IsBoundedContour.bddAbove_range {Param : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) : BddAbove (range π) :=
  ⟨1, by rintro _ ⟨θ, rfl⟩; exact hπ.le_one θ⟩

/-- Image of any parameter subset under a bounded contour is bounded above by $1$. -/
lemma IsBoundedContour.bddAbove_image {Param : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) (H : Set Param) : BddAbove (π '' H) :=
  bddAbove_image_of_bddAbove_range hπ.bddAbove_range H

/-- Pointwise dominance $\pi(\theta) \le \Pi_\pi(H)$ for $\theta \in H$. -/
lemma IsBoundedContour.le_possibilityMeasure {Param : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) {θ : Param} {H : Set Param} (hθ : θ ∈ H) :
    π θ ≤ possibilityMeasure π H :=
  apply_le_possibilityMeasure (hπ.bddAbove_image H) hθ

/-- Sublevel equivalence $\Pi_\pi(H) \le \alpha \iff \forall \theta \in H,\, \pi(\theta) \le
\alpha$ for $\alpha \ge 0$. -/
theorem IsBoundedContour.possibilityMeasure_le_iff {Param : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) (H : Set Param) {α : ℝ} (hα : 0 ≤ α) :
    possibilityMeasure π H ≤ α ↔ ∀ θ ∈ H, π θ ≤ α :=
  ProbabilityTheory.possibilityMeasure_le_iff hπ.bddAbove_range hα

/-- Dual necessity superlevel equivalence $1 - \alpha \le 1 - \Pi_\pi(H^c) \iff \forall \theta
\notin H,\, \pi(\theta) \le \alpha$ for $\alpha \ge 0$. -/
theorem IsBoundedContour.one_sub_le_conjugate_iff {Param : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) (H : Set Param) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ conjugateCapacity (possibilityMeasure π) H ↔ ∀ θ ∉ H, π θ ≤ α := by
  rw [conjugateCapacity_apply, sub_le_sub_iff_left]
  exact hπ.possibilityMeasure_le_iff Hᶜ hα

/-- Every `ProbabilityTheory.IsPossibilityContour` is bounded. -/
lemma isBoundedContour_of_isPossibilityContour {Param : Type*} {π : Param → ℝ}
    (hπ : IsPossibilityContour π) : IsBoundedContour π :=
  fun θ ↦ ⟨hπ.nonneg θ, hπ.le_one θ⟩

/-- A bounded contour attaining $1$ at a mode $\theta_0$ is a possibility contour. -/
lemma IsBoundedContour.isPossibilityContour_of_eq_one {Param : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) {θ₀ : Param} (hθ₀ : π θ₀ = 1) : IsPossibilityContour π :=
  isPossibilityContour_of_exists_eq_one hπ ⟨θ₀, hθ₀⟩

/-- A bounded contour exceeding every threshold $c < 1$ somewhere is a possibility contour. -/
lemma IsBoundedContour.isPossibilityContour_of_forall_lt_exists {Param : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) (h : ∀ c < (1 : ℝ), ∃ θ : Param, c < π θ) :
    IsPossibilityContour π := by
  obtain ⟨θ₀, _⟩ := h 0 zero_lt_one
  have : Nonempty Param := ⟨θ₀⟩
  refine ⟨hπ, le_antisymm
    (csSup_le (range_nonempty π) (by rintro _ ⟨θ, rfl⟩; exact hπ.le_one θ)) ?_⟩
  by_contra! hlt
  obtain ⟨θ, hθ⟩ := h _ hlt
  exact hθ.not_ge (le_csSup hπ.bddAbove_range (mem_range_self θ))

/-- A contour family $\pi_y(\theta)$ is strongly calibrated under $(P_\theta)$ if each $\pi_y$
is bounded and $P_\theta^{\mathrm{r}}\{Y \mid \pi_Y(\theta) \le \alpha\} \le \alpha$ for all
$\alpha \in [0, 1]$ and $\theta \in \mathbb{T}$. -/
def IsStronglyCalibratedContour {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (π : Sample → Param → ℝ) : Prop :=
  (∀ y : Sample, IsBoundedContour (π y)) ∧
    ∀ α ∈ Icc (0 : ℝ) 1, ∀ θ : Param, (P θ).real {y : Sample | π y θ ≤ α} ≤ α

/-- Definitional unfolding of `IsStronglyCalibratedContour`. -/
lemma isStronglyCalibratedContour_def {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (π : Sample → Param → ℝ) :
    IsStronglyCalibratedContour P π = ((∀ y : Sample, IsBoundedContour (π y)) ∧
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ θ : Param, (P θ).real {y : Sample | π y θ ≤ α} ≤ α) := by rfl

/-- Characterization of `IsStronglyCalibratedContour`. -/
@[simp] lemma isStronglyCalibratedContour_iff {Sample Param : Type*} [MeasurableSpace Sample]
    {P : Param → Measure Sample} {π : Sample → Param → ℝ} :
    IsStronglyCalibratedContour P π ↔ (∀ y : Sample, IsBoundedContour (π y)) ∧
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ θ : Param, (P θ).real {y : Sample | π y θ ≤ α} ≤ α := by
  rfl

/-- Every sample slice $\pi_y$ of a strongly calibrated contour family is bounded. -/
lemma IsStronglyCalibratedContour.isBoundedContour {Sample Param : Type*} [MeasurableSpace Sample]
    {P : Param → Measure Sample} {π : Sample → Param → ℝ}
    (h : IsStronglyCalibratedContour P π) (y : Sample) : IsBoundedContour (π y) :=
  h.1 y

/-- Strong calibration bound $P_\theta^{\mathrm{r}}\{Y \mid \pi_Y(\theta) \le \alpha\} \le \alpha$
for $\alpha \in [0, 1]$. -/
lemma IsStronglyCalibratedContour.measureReal_le {Sample Param : Type*} [MeasurableSpace Sample]
    {P : Param → Measure Sample} {π : Sample → Param → ℝ}
    (h : IsStronglyCalibratedContour P π) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (θ : Param) :
    (P θ).real {y : Sample | π y θ ≤ α} ≤ α :=
  h.2 α hα θ

/-- Strong calibration of `ProbabilityTheory.scoreContour P S` under probability sampling
measures and $P_\theta$-a.e. measurable scores $y \mapsto S(y, \theta)$. -/
theorem isStronglyCalibratedContour_scoreContour {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (S : Sample → Param → ℝ) (hS : ∀ θ : Param, AEMeasurable (fun y ↦ S y θ) (P θ)) :
    IsStronglyCalibratedContour P (scoreContour P S) :=
  ⟨fun y θ ↦ ⟨scoreContour_nonneg P S y θ, scoreContour_le_one P S y θ⟩,
    fun _ hα θ ↦ measureReal_scoreContour_le P S θ (hS θ) hα.1⟩

end ContourCalibrationAPI

section LikelihoodIMConstruction

/-- A parameter value $\hat{\theta}_y \in \mathbb{T}$ is a maximum likelihood estimator for
likelihood function $L_y : \mathbb{T} \to \mathbb{R}$ at data $y$ if $L_y(\hat{\theta}_y) > 0$
and $0 \le L_y(\theta) \le L_y(\hat{\theta}_y)$ for all $\theta \in \mathbb{T}$. -/
def IsMLE {Sample Param : Type*} (L : Sample → Param → ℝ) (y : Sample) (θhat : Param) : Prop :=
  0 < L y θhat ∧ ∀ θ : Param, 0 ≤ L y θ ∧ L y θ ≤ L y θhat

/-- Definitional unfolding of `IsMLE`. -/
lemma isMLE_def {Sample Param : Type*} (L : Sample → Param → ℝ) (y : Sample) (θhat : Param) :
    IsMLE L y θhat = (0 < L y θhat ∧ ∀ θ : Param, 0 ≤ L y θ ∧ L y θ ≤ L y θhat) := by rfl

/-- Characterization of `IsMLE`. -/
@[simp] lemma isMLE_iff {Sample Param : Type*} {L : Sample → Param → ℝ} {y : Sample}
    {θhat : Param} :
    IsMLE L y θhat ↔ 0 < L y θhat ∧ ∀ θ : Param, 0 ≤ L y θ ∧ L y θ ≤ L y θhat := by rfl

/-- Relative likelihood $R(y, \theta) = L_y(\theta) / L_y(\hat{\theta}_y)$ anchored at an
estimator map $\hat{\theta} : \mathrm{Sample} \to \mathrm{Param}$ (Section 2.2, line 262). -/
noncomputable def relativeLikelihood {Sample Param : Type*} (L : Sample → Param → ℝ)
    (θhat : Sample → Param) (y : Sample) (θ : Param) : ℝ :=
  L y θ / L y (θhat y)

/-- Definitional unfolding of `relativeLikelihood`. -/
lemma relativeLikelihood_def {Sample Param : Type*} (L : Sample → Param → ℝ)
    (θhat : Sample → Param) (y : Sample) (θ : Param) :
    relativeLikelihood L θhat y θ = L y θ / L y (θhat y) := by rfl

/-- Nonnegativity of relative likelihood when $\hat{\theta}_y$ is an MLE. -/
lemma relativeLikelihood_nonneg {Sample Param : Type*} {L : Sample → Param → ℝ}
    {θhat : Sample → Param} {y : Sample} (hmle : IsMLE L y (θhat y)) (θ : Param) :
    0 ≤ relativeLikelihood L θhat y θ :=
  div_nonneg (hmle.2 θ).1 hmle.1.le

/-- Unit upper bound $R(y, \theta) \le 1$ when $\hat{\theta}_y$ is an MLE. -/
lemma relativeLikelihood_le_one {Sample Param : Type*} {L : Sample → Param → ℝ}
    {θhat : Sample → Param} {y : Sample} (hmle : IsMLE L y (θhat y)) (θ : Param) :
    relativeLikelihood L θhat y θ ≤ 1 :=
  (div_le_one hmle.1).mpr (hmle.2 θ).2

/-- Relative likelihood equals $1$ at the MLE $\hat{\theta}_y$. -/
lemma relativeLikelihood_mle_eq_one {Sample Param : Type*} {L : Sample → Param → ℝ}
    {θhat : Sample → Param} {y : Sample} (hmle : IsMLE L y (θhat y)) :
    relativeLikelihood L θhat y (θhat y) = 1 :=
  div_self hmle.1.ne'

/-- Likelihood-driven IM possibility contour $\pi_y(\theta) = P_\theta^{\mathrm{r}}\{R(Y, \theta)
\le R(y, \theta)\}$ expressed via `ProbabilityTheory.scoreContour` (Section 2.2, Eq. (1)). -/
noncomputable def likelihoodContour {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (L : Sample → Param → ℝ) (θhat : Sample → Param)
    (y : Sample) (θ : Param) : ℝ :=
  scoreContour P (relativeLikelihood L θhat) y θ

/-- Definitional unfolding of `likelihoodContour`. -/
lemma likelihoodContour_def {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (L : Sample → Param → ℝ) (θhat : Sample → Param)
    (y : Sample) (θ : Param) :
    likelihoodContour P L θhat y θ =
      (P θ).real {Y : Sample | relativeLikelihood L θhat Y θ ≤ relativeLikelihood L θhat y θ} :=
  by rw [likelihoodContour, scoreContour_def]

/-- `likelihoodContour` expressed via `ProbabilityTheory.scoreContour`. -/
lemma likelihoodContour_eq_scoreContour {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (L : Sample → Param → ℝ) (θhat : Sample → Param)
    (y : Sample) (θ : Param) :
    likelihoodContour P L θhat y θ = scoreContour P (relativeLikelihood L θhat) y θ := by rfl

/-- Under probability sampling measures, `likelihoodContour` is a bounded contour for every $y$. -/
lemma isBoundedContour_likelihoodContour {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (L : Sample → Param → ℝ) (θhat : Sample → Param) (y : Sample) :
    IsBoundedContour (likelihoodContour P L θhat y) :=
  fun θ ↦ ⟨scoreContour_nonneg P (relativeLikelihood L θhat) y θ,
    scoreContour_le_one P (relativeLikelihood L θhat) y θ⟩

/-- At the MLE $\hat{\theta}_y$, when `hmle` holds $P_{\hat{\theta}_y}$-almost surely, the
likelihood contour attains $1$: $\pi_y(\hat{\theta}_y) = 1$. -/
theorem likelihoodContour_eq_one_of_ae_mle {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (L : Sample → Param → ℝ) (θhat : Sample → Param)
    {y : Sample} (hy : IsMLE L y (θhat y))
    (hae : ∀ᵐ Y ∂(P (θhat y)), IsMLE L Y (θhat Y)) :
    likelihoodContour P L θhat y (θhat y) = 1 := by
  rw [likelihoodContour_eq_scoreContour,
    scoreContour_eq_one_of_ae_le P (relativeLikelihood L θhat) y]
  filter_upwards [hae] with Y hY
  rw [relativeLikelihood_mle_eq_one hy]
  exact relativeLikelihood_le_one hY (θhat y)

/-- At the MLE $\hat{\theta}_y$, the likelihood contour attains $1$: $\pi_y(\hat{\theta}_y) = 1$
(Section 2.2, line 268). -/
theorem likelihoodContour_mle_eq_one {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (L : Sample → Param → ℝ) (θhat : Sample → Param)
    (hmle : ∀ Y : Sample, IsMLE L Y (θhat Y)) (y : Sample) :
    likelihoodContour P L θhat y (θhat y) = 1 :=
  likelihoodContour_eq_one_of_ae_mle P L θhat (hmle y) (Filter.Eventually.of_forall hmle)

/-- The likelihood-driven contour $\pi_y$ is a `ProbabilityTheory.IsPossibilityContour` for every
sample $y$ (Section 2.2, line 268). -/
theorem isPossibilityContour_likelihoodContour {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (L : Sample → Param → ℝ) (θhat : Sample → Param)
    (hmle : ∀ Y : Sample, IsMLE L Y (θhat Y)) (y : Sample) :
    IsPossibilityContour (likelihoodContour P L θhat y) :=
  (isBoundedContour_likelihoodContour P L θhat y).isPossibilityContour_of_eq_one
    (likelihoodContour_mle_eq_one P L θhat hmle y)

/-- Upper possibility measure $\overline{\Pi}_y(H) = \sup_{\theta \in H} \pi_y(\theta)$
associated with a contour $\pi_y$ (Section 2.2, Eq. (2)). -/
noncomputable def imUpperPossibility {Param : Type*} (π : Param → ℝ) (H : Set Param) : ℝ :=
  possibilityMeasure π H

/-- Definitional unfolding of `imUpperPossibility`. -/
lemma imUpperPossibility_def {Param : Type*} (π : Param → ℝ) (H : Set Param) :
    imUpperPossibility π H = possibilityMeasure π H := by rfl

/-- Pointwise evaluation of `imUpperPossibility`. -/
@[simp] lemma imUpperPossibility_apply {Param : Type*} (π : Param → ℝ) (H : Set Param) :
    imUpperPossibility π H = possibilityMeasure π H := by rfl

/-- Lower possibility (necessity) measure $\underline{\Pi}_y(H) = 1 - \overline{\Pi}_y(H^c)$
associated with a contour $\pi_y$ (Section 2.2, Eq. (2)). -/
noncomputable def imLowerPossibility {Param : Type*} (π : Param → ℝ) (H : Set Param) : ℝ :=
  conjugateCapacity (possibilityMeasure π) H

/-- Definitional unfolding of `imLowerPossibility`. -/
lemma imLowerPossibility_def {Param : Type*} (π : Param → ℝ) (H : Set Param) :
    imLowerPossibility π H = conjugateCapacity (possibilityMeasure π) H := by rfl

/-- Evaluation of `imLowerPossibility` as `1 - imUpperPossibility π Hᶜ`. -/
lemma imLowerPossibility_eq_one_sub {Param : Type*} (π : Param → ℝ) (H : Set Param) :
    imLowerPossibility π H = 1 - imUpperPossibility π Hᶜ := by
  rw [imLowerPossibility_def, conjugateCapacity_apply, imUpperPossibility_apply]

/-- Nonnegativity of `imLowerPossibility` for contours bounded above by $1$. -/
lemma imLowerPossibility_nonneg {Param : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) (H : Set Param) :
    0 ≤ imLowerPossibility π H := by
  rw [imLowerPossibility_eq_one_sub, imUpperPossibility_apply]
  exact sub_nonneg.mpr (possibilityMeasure_le_one hπ.le_one Hᶜ)

/-- Unit upper bound `imLowerPossibility π H ≤ 1` for nonnegative contours. -/
lemma imLowerPossibility_le_one {Param : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) (H : Set Param) :
    imLowerPossibility π H ≤ 1 := by
  rw [imLowerPossibility_eq_one_sub, imUpperPossibility_apply]
  exact sub_le_self 1 (possibilityMeasure_nonneg hπ.nonneg Hᶜ)

/-- **Ordering between Lower and Upper Possibility (Eq. (3))**: for any
`ProbabilityTheory.IsPossibilityContour` $\pi_y$ and any hypothesis $H \subseteq \mathbb{T}$,
$\underline{\Pi}_y(H) \le \overline{\Pi}_y(H)$. -/
theorem imLowerPossibility_le_imUpperPossibility {Param : Type*} {π : Param → ℝ}
    (hπ : IsPossibilityContour π) (H : Set Param) :
    imLowerPossibility π H ≤ imUpperPossibility π H :=
  hπ.conjugateCapacity_possibilityMeasure_le H

/-- **Zero–One Consonance Constraint I (Eq. (4))**: if
$\overline{\Pi}_y(H) < 1$, then $\underline{\Pi}_y(H) = 0$. -/
theorem imLowerPossibility_eq_zero_of_imUpperPossibility_lt_one {Param : Type*} {π : Param → ℝ}
    (hπ : IsPossibilityContour π) {H : Set Param} (hH : imUpperPossibility π H < 1) :
    imLowerPossibility π H = 0 := by
  have hmax := max_possibilityMeasure_compl_eq_one hπ H
  rw [imUpperPossibility_apply] at hH
  have hcompl : possibilityMeasure π Hᶜ = 1 := by
    rcases le_total (possibilityMeasure π H) (possibilityMeasure π Hᶜ) with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      linarith
  rw [imLowerPossibility_eq_one_sub, imUpperPossibility_apply, hcompl, sub_self]

/-- **Zero–One Consonance Constraint II (Eq. (4))**: if
$\underline{\Pi}_y(H) > 0$, then $\overline{\Pi}_y(H) = 1$. -/
theorem imUpperPossibility_eq_one_of_imLowerPossibility_pos {Param : Type*} {π : Param → ℝ}
    (hπ : IsPossibilityContour π) {H : Set Param} (hH : 0 < imLowerPossibility π H) :
    imUpperPossibility π H = 1 := by
  refine le_antisymm (possibilityMeasure_le_one hπ.le_one H) ?_
  by_contra! hlt
  have h0 := imLowerPossibility_eq_zero_of_imUpperPossibility_lt_one hπ hlt
  linarith

/-- Marginal possibility contour $\pi_y^f(\phi) = \sup_{\theta : f(\theta) = \phi} \pi_y(\theta)$
for a feature $\Phi = f(\Theta)$ via Zadeh's extension principle (Section 2.2, Eq. (5)). -/
noncomputable def marginalLikelihoodContour {Param Feat : Type*} (π : Param → ℝ)
    (f : Param → Feat) (φ : Feat) : ℝ :=
  marginalContour π f φ

/-- Definitional unfolding of `marginalLikelihoodContour`. -/
lemma marginalLikelihoodContour_def {Param Feat : Type*} (π : Param → ℝ) (f : Param → Feat)
    (φ : Feat) : marginalLikelihoodContour π f φ = marginalContour π f φ := by rfl

/-- Evaluation of `marginalLikelihoodContour` via `ProbabilityTheory.marginalContour`. -/
@[simp] lemma marginalLikelihoodContour_apply {Param Feat : Type*} (π : Param → ℝ)
    (f : Param → Feat) (φ : Feat) :
    marginalLikelihoodContour π f φ = marginalContour π f φ := by rfl

/-- Marginalization preserves the bounded contour property. -/
lemma isBoundedContour_marginalLikelihoodContour {Param Feat : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) (f : Param → Feat) :
    IsBoundedContour (marginalLikelihoodContour π f) := by
  intro ψ
  rw [marginalLikelihoodContour_apply, marginalContour_apply]
  exact ⟨possibilityMeasure_nonneg hπ.nonneg _, possibilityMeasure_le_one hπ.le_one _⟩

/-- Marginalization preserves `ProbabilityTheory.IsPossibilityContour`. -/
theorem isPossibilityContour_marginalLikelihoodContour {Param Feat : Type*} {π : Param → ℝ}
    (hπ : IsPossibilityContour π) (f : Param → Feat) :
    IsPossibilityContour (marginalLikelihoodContour π f) := by
  have heq : marginalLikelihoodContour π f = marginalContour π f := by
    ext ψ; exact marginalLikelihoodContour_apply π f ψ
  rw [heq]
  exact hπ.marginalContour f

/-- Marginal upper possibility $\overline{\Pi}_y^f(K) = \sup_{\phi \in K} \pi_y^f(\phi)$
(Section 2.2, line 305). -/
noncomputable def marginalUpperPossibility {Param Feat : Type*} (π : Param → ℝ)
    (f : Param → Feat) (K : Set Feat) : ℝ :=
  possibilityMeasure (marginalLikelihoodContour π f) K

/-- Definitional unfolding of `marginalUpperPossibility`. -/
lemma marginalUpperPossibility_def {Param Feat : Type*} (π : Param → ℝ) (f : Param → Feat)
    (K : Set Feat) :
    marginalUpperPossibility π f K = possibilityMeasure (marginalLikelihoodContour π f) K := by rfl

/-- Marginal lower possibility $\underline{\Pi}_y^f(K) = 1 - \overline{\Pi}_y^f(K^c)$
(Section 2.2, line 305). -/
noncomputable def marginalLowerPossibility {Param Feat : Type*} (π : Param → ℝ)
    (f : Param → Feat) (K : Set Feat) : ℝ :=
  conjugateCapacity (possibilityMeasure (marginalLikelihoodContour π f)) K

/-- Definitional unfolding of `marginalLowerPossibility`. -/
lemma marginalLowerPossibility_def {Param Feat : Type*} (π : Param → ℝ) (f : Param → Feat)
    (K : Set Feat) :
    marginalLowerPossibility π f K =
      conjugateCapacity (possibilityMeasure (marginalLikelihoodContour π f)) K := by rfl

/-- Zadeh extension pushforward identities for `marginalUpperPossibility` and
`marginalLowerPossibility` (Section 2.2, lines 300–305). -/
theorem marginalPossibility_eq_preimage {Param Feat : Type*} {π : Param → ℝ}
    (hπ : IsBoundedContour π) (f : Param → Feat) (K : Set Feat) :
    marginalUpperPossibility π f K = imUpperPossibility π (f ⁻¹' K) ∧
      marginalLowerPossibility π f K = imLowerPossibility π (f ⁻¹' K) := by
  have heq : marginalLikelihoodContour π f = marginalContour π f := by
    ext ψ; exact marginalLikelihoodContour_apply π f ψ
  rw [marginalUpperPossibility_def, marginalLowerPossibility_def, heq,
    imUpperPossibility_def, imLowerPossibility_def]
  exact ⟨possibilityMeasure_marginalContour hπ.nonneg hπ.bddAbove_range f K,
    conjugateCapacity_possibilityMeasure_marginalContour hπ.nonneg hπ.bddAbove_range f K⟩

/-- Marginalized strong calibration bound along a feature map $f : \mathbb{T} \to \Phi$. -/
theorem IsStronglyCalibratedContour.measureReal_marginalContour_le {Sample Param Feat : Type*}
    [MeasurableSpace Sample] {P : Param → Measure Sample} {π : Sample → Param → ℝ}
    (h : IsStronglyCalibratedContour P π) (f : Param → Feat) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (θ : Param) [IsFiniteMeasure (P θ)] :
    (P θ).real {y : Sample | marginalLikelihoodContour (π y) f (f θ) ≤ α} ≤ α := by
  have hsub : {y : Sample | marginalLikelihoodContour (π y) f (f θ) ≤ α} ⊆
      {y : Sample | π y θ ≤ α} := by
    intro y hy
    have hle := le_marginalContour_apply (h.isBoundedContour y).bddAbove_range f θ
    exact hle.trans hy
  exact (measureReal_mono hsub (measure_ne_top (P θ) _)).trans (h.measureReal_le hα θ)

/-- Pulling back the marginalized contour along $f$ preserves strong calibration under finite
sampling measures. -/
theorem IsStronglyCalibratedContour.comp_marginalContour {Sample Param Feat : Type*}
    [MeasurableSpace Sample] {P : Param → Measure Sample} {π : Sample → Param → ℝ}
    (h : IsStronglyCalibratedContour P π) (f : Param → Feat) [∀ θ, IsFiniteMeasure (P θ)] :
    IsStronglyCalibratedContour P (fun y θ ↦ marginalLikelihoodContour (π y) f (f θ)) :=
  ⟨fun y ↦ fun θ ↦ isBoundedContour_marginalLikelihoodContour (h.isBoundedContour y) f (f θ),
    fun _ hα θ ↦ h.measureReal_marginalContour_le f hα θ⟩

/-- **Theorem 1 (Strong Contour Calibration)**: under probability sampling measures $(P_\theta)$
and $P_\theta$-a.e. measurable relative likelihoods, the likelihood-driven IM contour is strongly
calibrated. -/
theorem isStronglyCalibratedContour_likelihoodContour {Sample Param : Type*}
    [MeasurableSpace Sample] (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (L : Sample → Param → ℝ) (θhat : Sample → Param)
    (hmeas : ∀ θ : Param, AEMeasurable (fun y ↦ relativeLikelihood L θhat y θ) (P θ)) :
    IsStronglyCalibratedContour P (likelihoodContour P L θhat) :=
  isStronglyCalibratedContour_scoreContour P (relativeLikelihood L θhat) hmeas

/-- **Theorem 1 (Eq. (6))**: the likelihood-driven IM
for $\Theta$ satisfies strong validity
$$\sup_{\Theta \in \mathbb{T}} P_\Theta\{\pi_Y(\Theta) \le \alpha\} \le \alpha,
\qquad \alpha \in [0, 1],$$
expressed both pointwise in $\Theta \in \mathbb{T}$ and as a supremum over $\mathbb{T}$. -/
theorem im_strong_validity {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (L : Sample → Param → ℝ) (θhat : Sample → Param)
    (hmeas : ∀ θ : Param, AEMeasurable (fun y ↦ relativeLikelihood L θhat y θ) (P θ))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ θ : Param, (P θ).real {Y : Sample | likelihoodContour P L θhat Y θ ≤ α} ≤ α) ∧
      (⨆ θ : Param, (P θ).real {Y : Sample | likelihoodContour P L θhat Y θ ≤ α}) ≤ α := by
  have hcal := isStronglyCalibratedContour_likelihoodContour P L θhat hmeas
  refine ⟨fun θ ↦ hcal.measureReal_le hα θ, ?_⟩
  rcases isEmpty_or_nonempty Param with hemp | hne
  · rw [iSup_of_empty', Real.sSup_empty]
    exact hα.1
  · exact ciSup_le fun θ ↦ hcal.measureReal_le hα θ

end LikelihoodIMConstruction

end Papers.arxiv_2304_05740
