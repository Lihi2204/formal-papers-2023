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

public import Papers.arxiv_2304_05740.LikelihoodIM
public import PaperLib.Statistics.InferentialModel.Calibration

import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Performance and Probativeness Assurances of Possibility-Theoretic IMs

Formalization of Section 3 (`S:ps`: `SS:perf` Performance and `SS:prob` Probativeness) of Cella
and Martin, *Possibility-theoretic statistical inference offers performance and probativeness
assurances* (`arXiv:2304.05740`):

1. **Frequentist performance guarantees** (`cor1_typeI_error`, `imConfidenceSet`,
   `cor1_confidence_set`, `cor1_likelihoodIM`, `cor1_marginal_performance`):
   - **Corollary 1(a) (`\label{cor1}`, Eq. `\label{eq:valid.up}`)**: rejecting $H$ iff
     $\overline{\Pi}_Y(H) \le \alpha$ controls Type I error at level $\alpha \in [0, 1]$:
     $\sup_{\Theta \in H} P_\Theta^{\mathrm{r}}\{\overline{\Pi}_Y(H) \le \alpha\} \le \alpha$.
   - **Corollary 1(b)**: $C_\alpha(Y) = \{\theta : \pi_Y(\theta) > \alpha\}$
     achieves coverage $\ge 1 - \alpha$ (`IsConfidenceRegion`) without measurability assumptions.
   - **Feature marginalization inheritance** (line 366): tests and confidence sets for
     $\Phi = f(\Theta)$ inherit the exact error-rate and coverage guarantees.
   - **Confidence distribution comparison** (`confidence_distribution_halfLine_control`,
     `confidence_distribution_rightHalfLine_control`,
     `confidence_distribution_interval_counterexample`, lines 368–370): monotone scalar confidence
     distributions control Type I error on half-lines, yet fail on bounded intervals such as
     $[0, 1/4]$ in the uniform location model, whereas IMs control error for all $H$.
2. **Probativeness and uniform post-selection validity** (`hypothesis_wise_necessity_bound`,
   `cor2_uniform_event_eq`, `cor2_uniform_validity_upper`, `cor2_uniform_validity_lower`,
   `cor2_probing_family`, `cor2_data_dependent_probing`, `cor2_likelihoodIM`):
   - **Dual hypothesis-wise necessity bound** (Eq. `\label{eq:valid.lo}`):
     $\sup_{\Theta \notin H} P_\Theta^{\mathrm{r}}\{\underline{\Pi}_Y(H) \ge 1 - \alpha\} \le
     \alpha$ for all $\alpha \in [0, 1]$ and $H \subseteq \mathbb{T}$.
   - **Corollary 2 (`\label{cor2}`, Eq. `\label{eq:uniform}`)**: simultaneous uniform validity
     over all true hypotheses $H \ni \Theta$ and equivalently over all false hypotheses
     $H \not\ni \Theta$, extending to sub-hypothesis families $\{A_r\} \subseteq H^c$ and
     arbitrary data-dependent selection rules $H(Y) \subseteq \mathbb{T}$ (lines 432–435).

## Main declarations

- `Papers.arxiv_2304_05740.cor1_typeI_error`, `Papers.arxiv_2304_05740.imConfidenceSet`,
  `Papers.arxiv_2304_05740.cor1_confidence_set`, `Papers.arxiv_2304_05740.cor1_likelihoodIM`:
  Corollary 1 frequentist Type I error control and $(1 - \alpha)$-confidence set validity.
- `Papers.arxiv_2304_05740.cor1_marginal_performance`: inheritance of hypothesis test error
  control and confidence set coverage under arbitrary feature maps $\Phi = f(\Theta)$.
- `Papers.arxiv_2304_05740.confidence_distribution_halfLine_control`,
  `Papers.arxiv_2304_05740.confidence_distribution_rightHalfLine_control`,
  `Papers.arxiv_2304_05740.confidence_distribution_interval_counterexample`: half-line Type I
  error control for confidence distributions and counterexample on bounded intervals.
- `Papers.arxiv_2304_05740.hypothesis_wise_necessity_bound`,
  `Papers.arxiv_2304_05740.cor2_uniform_event_eq`,
  `Papers.arxiv_2304_05740.cor2_uniform_validity_upper`,
  `Papers.arxiv_2304_05740.cor2_uniform_validity_lower`: dual necessity bound and Corollary 2
  uniform validity over all true and all false assertions simultaneously.
- `Papers.arxiv_2304_05740.cor2_probing_family`,
  `Papers.arxiv_2304_05740.cor2_data_dependent_probing`,
  `Papers.arxiv_2304_05740.cor2_likelihoodIM`: simultaneous sub-hypothesis probing error
  control and validity under arbitrary data-dependent probing rules.

## Source correspondence

- `extended3.tex` Section 3: Corollary 1 `\label{cor1}` and `\label{eq:valid.up}` (lines 343–362),
  feature marginalization inheritance (line 366), confidence distribution comparison (lines
  368–370), probing and Dempster "don't know" gap (lines 396–401), `\label{eq:valid.lo}` (lines
  407–410), Corollary 2 `\label{cor2}` and `\label{eq:uniform}` (lines 413–428), and union /
  sub-hypothesis probing / data-dependent selection guarantees (lines 430–435).

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2304_05740

open MeasureTheory ProbabilityTheory Set

private lemma iSup_le_of_forall {Param : Type*} {f : Param → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hf : ∀ θ : Param, f θ ≤ α) : (⨆ θ : Param, f θ) ≤ α := by
  rcases isEmpty_or_nonempty Param with _ | _
  · rw [iSup_of_empty', Real.sSup_empty]
    exact hα
  · exact ciSup_le hf

private lemma iSup_mem_le_of_forall {Param : Type*} {H : Set Param} {f : Param → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hf : ∀ θ ∈ H, f θ ≤ α) : (⨆ θ ∈ H, f θ) ≤ α :=
  iSup_le_of_forall hα fun θ ↦ by
    by_cases hθ : θ ∈ H
    · have _ : Nonempty (θ ∈ H) := ⟨hθ⟩
      exact ciSup_le (hf θ)
    · have _ : IsEmpty (θ ∈ H) := ⟨hθ⟩
      rw [iSup_of_empty', Real.sSup_empty]
      exact hα

section PerformanceProperties

/-- Pointwise dominance $P_\theta^{\mathrm{r}}\{\overline{\Pi}_Y(H) \le \alpha\} \le
P_\theta^{\mathrm{r}}\{\pi_Y(\theta) \le \alpha\}$ for $\theta \in H$ (first inequality of
Eq. `\label{eq:valid.up}`, line 359). -/
lemma measureReal_imUpperPossibility_le_contour {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Sample → Param → ℝ} (hπ : ∀ y : Sample, IsBoundedContour (π y))
    {H : Set Param} {θ : Param} (hθ : θ ∈ H) (α : ℝ) :
    (P θ).real {Y : Sample | imUpperPossibility (π Y) H ≤ α} ≤
      (P θ).real {Y : Sample | π Y θ ≤ α} := by
  have hsub : {Y : Sample | imUpperPossibility (π Y) H ≤ α} ⊆ {Y : Sample | π Y θ ≤ α} :=
    fun Y hY ↦ by
      rw [mem_ofPred_eq, imUpperPossibility_apply] at hY
      exact ((hπ Y).le_possibilityMeasure hθ).trans hY
  exact measureReal_mono hsub

/-- **Corollary 1(a) (`\label{cor1}`, Eq. `\label{eq:valid.up}`)**: for a strongly calibrated
contour family $(\pi_y)$ under $(P_\theta)$, any hypothesis $H \subseteq \mathbb{T}$, and
$\alpha \in [0, 1]$, the test rejecting $H$ iff $\overline{\Pi}_Y(H) \le \alpha$ has Type I error
probability at most $\alpha$ both pointwise in $\Theta \in H$ and in supremum over $H$. -/
theorem cor1_typeI_error {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Sample → Param → ℝ} (hcal : IsStronglyCalibratedContour P π)
    (H : Set Param) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ θ ∈ H, (P θ).real {Y : Sample | imUpperPossibility (π Y) H ≤ α} ≤ α) ∧
      (⨆ θ ∈ H, (P θ).real {Y : Sample | imUpperPossibility (π Y) H ≤ α}) ≤ α := by
  have hpt : ∀ θ ∈ H, (P θ).real {Y : Sample | imUpperPossibility (π Y) H ≤ α} ≤ α :=
    fun θ hθ ↦ (measureReal_imUpperPossibility_le_contour P hcal.isBoundedContour hθ α).trans
      (hcal.measureReal_le hα θ)
  exact ⟨hpt, iSup_mem_le_of_forall hα.1 hpt⟩

/-- Subtype-indexed supremum form of Corollary 1(a) over $\{ \theta \in \mathbb{T} \mid \theta \in
H \}$. -/
theorem cor1_typeI_error_subtype {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Sample → Param → ℝ} (hcal : IsStronglyCalibratedContour P π)
    (H : Set Param) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (⨆ θ : H, (P θ).real {Y : Sample | imUpperPossibility (π Y) H ≤ α}) ≤ α :=
  iSup_le_of_forall hα.1 fun θ ↦ (cor1_typeI_error P hcal H hα).1 θ.1 θ.2

/-- The level-$\alpha$ IM confidence set $C_\alpha(y) = \{\theta \in \mathbb{T} \mid
\pi_y(\theta) > \alpha\}$ (Corollary 1(b), line 349). -/
def imConfidenceSet {Sample Param : Type*} (π : Sample → Param → ℝ) (α : ℝ) (y : Sample) :
    Set Param :=
  {θ : Param | α < π y θ}

/-- Definitional unfolding of `imConfidenceSet`. -/
lemma imConfidenceSet_def {Sample Param : Type*} (π : Sample → Param → ℝ) (α : ℝ) (y : Sample) :
    imConfidenceSet π α y = {θ : Param | α < π y θ} := by rfl

/-- Membership characterization $\theta \in C_\alpha(y) \iff \alpha < \pi_y(\theta)$. -/
@[simp] lemma mem_imConfidenceSet_iff {Sample Param : Type*} {π : Sample → Param → ℝ}
    {α : ℝ} {y : Sample} {θ : Param} :
    θ ∈ imConfidenceSet π α y ↔ α < π y θ := by rfl

/-- Antitonicity of `imConfidenceSet π α y` in the level $\alpha$. -/
lemma imConfidenceSet_anti {Sample Param : Type*} (π : Sample → Param → ℝ) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) (y : Sample) :
    imConfidenceSet π α₂ y ⊆ imConfidenceSet π α₁ y :=
  fun _ hθ ↦ lt_of_le_of_lt hα (mem_imConfidenceSet_iff.mp hθ)

private lemma measureReal_compl_ge_of_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Set Ω) {α : ℝ} (hE : P.real Eᶜ ≤ α) :
    1 - α ≤ P.real E := by
  have huniv : (1 : ℝ) ≤ P.real E + P.real Eᶜ := by
    calc (1 : ℝ) = P.real (E ∪ Eᶜ) := by rw [union_compl_self, probReal_univ]
      _ ≤ P.real E + P.real Eᶜ := measureReal_union_le E Eᶜ
  linarith

/-- **Corollary 1(b) (`\label{cor1}`, line 349)**: for a strongly calibrated contour family
$(\pi_y)$ under $(P_\theta)$ and $\alpha \in [0, 1]$, the set $C_\alpha(Y) = \{\theta \mid
\pi_Y(\theta) > \alpha\}$ has non-coverage probability at most $\alpha$ uniformly over $\Theta$
and forms a $100(1 - \alpha)\%$ confidence region (`IsConfidenceRegion`). -/
theorem cor1_confidence_set {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Sample → Param → ℝ} (hcal : IsStronglyCalibratedContour P π)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (⨆ θ : Param, (P θ).real {Y : Sample | θ ∉ imConfidenceSet π α Y}) ≤ α ∧
      IsConfidenceRegion P univ (imConfidenceSet π α) α := by
  have hnot : ∀ θ : Param,
      {Y : Sample | θ ∉ imConfidenceSet π α Y} = {Y : Sample | π Y θ ≤ α} := by
    intro θ; ext Y; simp [mem_imConfidenceSet_iff, not_lt]
  have hnoncov : ∀ θ : Param, (P θ).real {Y : Sample | θ ∉ imConfidenceSet π α Y} ≤ α :=
    fun θ ↦ by rw [hnot θ]; exact hcal.measureReal_le hα θ
  refine ⟨iSup_le_of_forall hα.1 hnoncov, ?_⟩
  rw [isConfidenceRegion_iff]
  refine ⟨fun _ ↦ subset_univ _, fun θ _ ↦ ?_⟩
  have hcompl : {Y : Sample | θ ∈ imConfidenceSet π α Y}ᶜ =
      {Y : Sample | θ ∉ imConfidenceSet π α Y} := by ext Y; simp
  refine measureReal_compl_ge_of_measureReal_le (P θ) _ ?_
  rw [hcompl]
  exact hnoncov θ

/-- **Corollary 1 for the Likelihood-Driven IM**: specialization of Corollary
1(a) and 1(b) to the likelihood-driven contour $\pi_Y(\theta) =
P_\theta^{\mathrm{r}}\{R(Y', \theta) \le R(Y, \theta)\}$ when $y \mapsto R(y, \theta)$ is
$P_\theta$-almost everywhere measurable for each $\theta$. -/
theorem cor1_likelihoodIM {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (L : Sample → Param → ℝ) (θhat : Sample → Param)
    (hmeas : ∀ θ : Param, AEMeasurable (fun y : Sample ↦ relativeLikelihood L θhat y θ) (P θ))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ H : Set Param,
        (∀ θ ∈ H, (P θ).real {Y : Sample |
          imUpperPossibility (likelihoodContour P L θhat Y) H ≤ α} ≤ α) ∧
        (⨆ θ ∈ H, (P θ).real {Y : Sample |
          imUpperPossibility (likelihoodContour P L θhat Y) H ≤ α}) ≤ α) ∧
      ((⨆ θ : Param, (P θ).real {Y : Sample |
        θ ∉ imConfidenceSet (likelihoodContour P L θhat) α Y}) ≤ α ∧
        IsConfidenceRegion P univ (imConfidenceSet (likelihoodContour P L θhat) α) α) := by
  have hcal := isStronglyCalibratedContour_likelihoodContour P L θhat hmeas
  exact ⟨fun H ↦ cor1_typeI_error P hcal H hα, cor1_confidence_set P hcal hα⟩

/-- **Feature Marginalization Performance Inheritance (Section 3.1, line 366)**: for any feature
map $f : \mathbb{T} \to \Phi$ and marginal contour $\pi_y^f(\phi) = \sup_{\theta : f(\theta) =
\phi} \pi_y(\theta)$, the marginal test rejecting $K$ iff $\overline{\Pi}_Y^f(K) \le \alpha$
controls Type I error at level $\alpha$, the dual necessity rule controls false-assertion support
at level $\alpha$, and the feature confidence set $C_\alpha^f(Y) = \{\phi \mid \pi_Y^f(\phi) >
\alpha\}$ achieves frequentist coverage at least $1 - \alpha$. -/
theorem cor1_marginal_performance {Sample Param Feat : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Sample → Param → ℝ} (hcal : IsStronglyCalibratedContour P π)
    (f : Param → Feat) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ (K : Set Feat) (θ : Param), f θ ∈ K →
        (P θ).real {Y : Sample | marginalUpperPossibility (π Y) f K ≤ α} ≤ α) ∧
      (∀ (K : Set Feat) (θ : Param), f θ ∉ K →
        (P θ).real {Y : Sample | 1 - α ≤ marginalLowerPossibility (π Y) f K} ≤ α) ∧
      (⨆ θ : Param, (P θ).real {Y : Sample |
        f θ ∉ imConfidenceSet (fun z ↦ marginalLikelihoodContour (π z) f) α Y}) ≤ α ∧
      IsConfidenceRegion P univ
        (fun Y ↦ f ⁻¹' imConfidenceSet (fun z ↦ marginalLikelihoodContour (π z) f) α Y) α := by
  have hup : ∀ (K : Set Feat) (θ : Param), f θ ∈ K →
      (P θ).real {Y : Sample | marginalUpperPossibility (π Y) f K ≤ α} ≤ α := fun K θ hfθ ↦ by
    have heq : {Y : Sample | marginalUpperPossibility (π Y) f K ≤ α} =
        {Y : Sample | imUpperPossibility (π Y) (f ⁻¹' K) ≤ α} := by
      ext Y; simp only [mem_ofPred_eq,
        (marginalPossibility_eq_preimage (hcal.isBoundedContour Y) f K).1]
    rw [heq]; exact (cor1_typeI_error P hcal (f ⁻¹' K) hα).1 θ hfθ
  have hlo : ∀ (K : Set Feat) (θ : Param), f θ ∉ K →
      (P θ).real {Y : Sample | 1 - α ≤ marginalLowerPossibility (π Y) f K} ≤ α := fun K θ hfθ ↦ by
    have heq : {Y : Sample | 1 - α ≤ marginalLowerPossibility (π Y) f K} =
        {Y : Sample | imUpperPossibility (π Y) (f ⁻¹' Kᶜ) ≤ α} := by
      ext Y; simp only [mem_ofPred_eq,
        (marginalPossibility_eq_preimage (hcal.isBoundedContour Y) f K).2,
        imLowerPossibility_eq_one_sub, sub_le_sub_iff_left, preimage_compl]
    rw [heq]; exact (cor1_typeI_error P hcal (f ⁻¹' Kᶜ) hα).1 θ hfθ
  have hconf_raw := cor1_confidence_set P (hcal.comp_marginalContour f) hα
  have hnot_eq : ∀ θ : Param,
      {Y : Sample | f θ ∉ imConfidenceSet (fun z ↦ marginalLikelihoodContour (π z) f) α Y} =
        {Y : Sample |
          θ ∉ imConfidenceSet (fun z ϑ ↦ marginalLikelihoodContour (π z) f (f ϑ)) α Y} :=
    fun θ ↦ by ext Y; simp [mem_imConfidenceSet_iff]
  have hmem_eq : ∀ θ : Param,
      {Y : Sample |
          θ ∈ f ⁻¹' imConfidenceSet (fun z ↦ marginalLikelihoodContour (π z) f) α Y} =
        {Y : Sample |
          θ ∈ imConfidenceSet (fun z ϑ ↦ marginalLikelihoodContour (π z) f (f ϑ)) α Y} :=
    fun θ ↦ by ext Y; simp [mem_imConfidenceSet_iff]
  refine ⟨hup, hlo, ?_, ?_⟩
  · simp_rw [hnot_eq]; exact hconf_raw.1
  · rw [isConfidenceRegion_iff]
    refine ⟨fun _ ↦ subset_univ _, fun θ _ ↦ ?_⟩
    rw [hmem_eq θ]; exact hconf_raw.2.measureReal_mem_ge (mem_univ θ)

/-- **Confidence Distribution Half-Line Control (Section 3.1, lines 368–370)**: for a scalar
parameter with a linear order, a monotone confidence distribution $G_y(\theta)$ satisfying
$P_\theta^{\mathrm{r}}\{G_Y(\theta) \le \alpha\} \le \alpha$ controls Type I error on left
half-line hypotheses $H = (-\infty, \theta_0]$ (unlike IMs, which control error for arbitrary
subsets $H \subseteq \mathbb{T}$ in `cor1_typeI_error`). -/
theorem confidence_distribution_halfLine_control {Sample Param : Type*} [MeasurableSpace Sample]
    [LinearOrder Param] (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (G : Sample → Param → ℝ) (hmono : ∀ y : Sample, Monotone (G y))
    {α : ℝ} (hcal : ∀ θ : Param, (P θ).real {Y : Sample | G Y θ ≤ α} ≤ α)
    (θ₀ : Param) :
    ∀ θ ∈ Iic θ₀, (P θ).real {Y : Sample | G Y θ₀ ≤ α} ≤ α := by
  intro θ hθ
  have hsub : {Y : Sample | G Y θ₀ ≤ α} ⊆ {Y : Sample | G Y θ ≤ α} :=
    fun Y hY ↦ (hmono Y hθ).trans hY
  exact (measureReal_mono hsub).trans (hcal θ)

/-- **Confidence Distribution Right-Half-Line Control (Section 3.1, lines 368–370)**: for a scalar
parameter with a linear order, if $G_y(\theta)$ is monotone in $\theta$ and its dual tail
$1 - G_Y(\theta)$ satisfies $P_\theta^{\mathrm{r}}\{1 - G_Y(\theta) \le \alpha\} \le \alpha$,
then rejecting $H = [\theta_0, \infty)$ when $1 - G_Y(\theta_0) \le \alpha$ controls Type I error
on right half-line hypotheses $H = [\theta_0, \infty)$. -/
theorem confidence_distribution_rightHalfLine_control {Sample Param : Type*}
    [MeasurableSpace Sample] [LinearOrder Param] (P : Param → Measure Sample)
    [∀ θ, IsProbabilityMeasure (P θ)] (G : Sample → Param → ℝ)
    (hmono : ∀ y : Sample, Monotone (G y)) {α : ℝ}
    (hcal : ∀ θ : Param, (P θ).real {Y : Sample | 1 - G Y θ ≤ α} ≤ α) (θ₀ : Param) :
    ∀ θ ∈ Ici θ₀, (P θ).real {Y : Sample | 1 - G Y θ₀ ≤ α} ≤ α := by
  intro θ hθ
  have hsub : {Y : Sample | 1 - G Y θ₀ ≤ α} ⊆ {Y : Sample | 1 - G Y θ ≤ α} :=
    fun Y hY ↦ by
      change 1 - G Y θ₀ ≤ α at hY
      change 1 - G Y θ ≤ α
      linarith [hmono Y hθ]
  exact (measureReal_mono hsub).trans (hcal θ)

/-- **Bounded-Interval Counterexample for Confidence Distributions (Section 3.1, lines 368–370)**:
for the uniform location model $P_\theta = \mathrm{Unif}(\theta, \theta + 1)$ and confidence
distribution $Q_y = \mathrm{Unif}(y - 1, y)$ with CDF $G_y(\theta) = F_{Q_y}(\theta)$, each
$G_y$ is monotone and satisfies both left- and right-tail calibration at every $\alpha \in [0, 1]$,
yet on the bounded interval $H = [0, 1/4]$ containing $\theta = 0$, the posterior-mass rejection
rule $Q_Y(H) \le 1/4$ has Type I error probability $1 > 1/4$. -/
theorem confidence_distribution_interval_counterexample :
    ∃ (P Q : ℝ → Measure ℝ) (G : ℝ → ℝ → ℝ),
      (∀ θ : ℝ, IsProbabilityMeasure (P θ)) ∧
      (∀ y : ℝ, IsProbabilityMeasure (Q y)) ∧
      (∀ y θ : ℝ, G y θ = cdf (Q y) θ) ∧
      (∀ y : ℝ, Monotone (G y)) ∧
      (∀ θ : ℝ, ∀ α ∈ Icc (0 : ℝ) 1, (P θ).real {Y : ℝ | G Y θ ≤ α} ≤ α) ∧
      (∀ θ : ℝ, ∀ α ∈ Icc (0 : ℝ) 1, (P θ).real {Y : ℝ | 1 - G Y θ ≤ α} ≤ α) ∧
      let H : Set ℝ := Icc 0 (1 / 4)
      (0 : ℝ) ∈ H ∧
        (P 0).real {Y : ℝ | (Q Y).real H ≤ 1 / 4} = 1 ∧
        (1 / 4 : ℝ) < (P 0).real {Y : ℝ | (Q Y).real H ≤ 1 / 4} := by
  let P : ℝ → Measure ℝ := fun θ ↦ TauCeti.Probability.uniformMeasure θ (θ + 1)
  let Q : ℝ → Measure ℝ := fun y ↦ TauCeti.Probability.uniformMeasure (y - 1) y
  let G : ℝ → ℝ → ℝ := fun y θ ↦ cdf (Q y) θ
  have hP : ∀ θ : ℝ, IsProbabilityMeasure (P θ) :=
    fun θ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hQ : ∀ y : ℝ, IsProbabilityMeasure (Q y) :=
    fun y ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hG_eval : ∀ {Y θ : ℝ}, θ < Y → Y < θ + 1 → G Y θ = θ + 1 - Y := fun {Y θ} h1 h2 ↦ by
    have hcdf := TauCeti.Probability.cdf_uniformMeasure (by linarith : Y - 1 < Y) θ
    change cdf (Q Y) θ = θ + 1 - Y
    rw [show Q Y = TauCeti.Probability.uniformMeasure (Y - 1) Y from rfl, hcdf]
    split_ifs with h1' h2'
    · exfalso; linarith
    · exfalso; linarith
    · ring
  have hG_zero : ∀ {Y θ : ℝ}, θ + 1 ≤ Y → G Y θ = 0 := fun {Y θ} h ↦ by
    have hcdf := TauCeti.Probability.cdf_uniformMeasure (by linarith : Y - 1 < Y) θ
    change cdf (Q Y) θ = 0
    rw [show Q Y = TauCeti.Probability.uniformMeasure (Y - 1) Y from rfl, hcdf,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (by linarith : θ ≤ Y - 1) hnot]
  have hvol_le : ∀ (θ a b : ℝ) (S : Set ℝ), a ≤ b → S ∩ Ioc θ (θ + 1) ⊆ Icc a b →
      (P θ).real S ≤ b - a := fun θ a b S hab hsub ↦ by
    rw [measureReal_def, show P θ = TauCeti.Probability.uniformMeasure θ (θ + 1) from rfl,
      TauCeti.Probability.uniformMeasure_apply]
    have hlen : (ENNReal.ofReal (θ + 1 - θ))⁻¹ = 1 := by norm_num
    rw [hlen, one_mul]
    have hle : volume (S ∩ Ioc θ (θ + 1)) ≤ ENNReal.ofReal (b - a) :=
      (measure_mono hsub).trans (by rw [Real.volume_Icc])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      (by rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)])
  have hcal_left : ∀ θ : ℝ, ∀ α ∈ Icc (0 : ℝ) 1, (P θ).real {Y : ℝ | G Y θ ≤ α} ≤ α := by
    intro θ α hα
    have hle := hvol_le θ (θ + 1 - α) (θ + 1) {Y : ℝ | G Y θ ≤ α} (by linarith [hα.1]) (by
      rintro Y ⟨hYS, hθY, hYθ1⟩
      refine ⟨?_, hYθ1⟩
      by_contra! hlt
      have hGeq : G Y θ = θ + 1 - Y := hG_eval hθY (by linarith [hα.1])
      change G Y θ ≤ α at hYS
      linarith)
    linarith
  have hcal_right :
      ∀ θ : ℝ, ∀ α ∈ Icc (0 : ℝ) 1, (P θ).real {Y : ℝ | 1 - G Y θ ≤ α} ≤ α := by
    intro θ α hα
    have hle := hvol_le θ θ (θ + α) {Y : ℝ | 1 - G Y θ ≤ α} (by linarith [hα.1]) (by
      rintro Y ⟨hYS, hθY, hYθ1⟩
      refine ⟨hθY.le, ?_⟩
      change 1 - G Y θ ≤ α at hYS
      rcases lt_or_eq_of_le hYθ1 with hlt | rfl
      · rw [hG_eval hθY hlt] at hYS; linarith
      · rw [hG_zero le_rfl] at hYS; linarith)
    linarith
  refine ⟨P, Q, G, hP, hQ, fun _ _ ↦ rfl, fun y ↦ monotone_cdf (Q y), hcal_left, hcal_right, ?_⟩
  let H : Set ℝ := Icc 0 (1 / 4)
  have hQ_le : ∀ Y : ℝ, (Q Y).real H ≤ 1 / 4 := fun Y ↦ by
    rw [measureReal_def, show Q Y = TauCeti.Probability.uniformMeasure (Y - 1) Y from rfl,
      TauCeti.Probability.uniformMeasure_apply]
    have hlen : (ENNReal.ofReal (Y - (Y - 1)))⁻¹ = 1 := by
      rw [show Y - (Y - 1) = 1 by ring]; norm_num
    rw [hlen, one_mul]
    have hle : volume (H ∩ Ioc (Y - 1) Y) ≤ ENNReal.ofReal (1 / 4 : ℝ) :=
      (measure_mono inter_subset_left).trans (by rw [Real.volume_Icc]; norm_num)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by norm_num)
  have huniv : {Y : ℝ | (Q Y).real H ≤ 1 / 4} = univ := eq_univ_of_forall hQ_le
  have hprob0 : IsProbabilityMeasure (P 0) := hP 0
  have h1 : (P 0).real {Y : ℝ | (Q Y).real H ≤ 1 / 4} = 1 := by
    rw [huniv, probReal_univ]
  exact ⟨⟨le_rfl, by norm_num⟩, h1, by rw [h1]; norm_num⟩

end PerformanceProperties

section ProbativenessProperties

/-- When a possibility contour assigns $\overline{\Pi}_\pi(H) < 1$, the complementary hypothesis
attains full upper possibility $\overline{\Pi}_\pi(H^c) = 1$ (Section 3.2, line 396). -/
theorem imUpperPossibility_compl_eq_one_of_imUpperPossibility_lt_one {Param : Type*}
    {π : Param → ℝ} (hπ : IsPossibilityContour π) {H : Set Param}
    (hH : imUpperPossibility π H < 1) :
    imUpperPossibility π Hᶜ = 1 := by
  have hmax := max_possibilityMeasure_compl_eq_one hπ H
  rw [imUpperPossibility_apply] at hH ⊢
  rcases le_total (possibilityMeasure π H) (possibilityMeasure π Hᶜ) with h | h
  · rwa [max_eq_right h] at hmax
  · rw [max_eq_left h] at hmax; linarith

/-- **Dempster's "Don't Know" Probability Characterization (Section 3.2, line 400)**: under a
possibility contour $\pi$, the epistemic gap $\overline{\Pi}_\pi(A) - \underline{\Pi}_\pi(A)$
equals $1$ if and only if both $A$ and $A^c$ receive zero necessity support
($\underline{\Pi}_\pi(A) = 0$ and $\underline{\Pi}_\pi(A^c) = 0$). -/
theorem imDontKnow_eq_one_iff {Param : Type*} {π : Param → ℝ} (hπ : IsPossibilityContour π)
    (A : Set Param) :
    imUpperPossibility π A - imLowerPossibility π A = 1 ↔
      imLowerPossibility π A = 0 ∧ imLowerPossibility π Aᶜ = 0 := by
  have hbd := isBoundedContour_of_isPossibilityContour hπ
  have hupA : imUpperPossibility π A = 1 - imLowerPossibility π Aᶜ := by
    rw [imLowerPossibility_eq_one_sub, compl_compl]; ring
  have hloA_nonneg : 0 ≤ imLowerPossibility π A := imLowerPossibility_nonneg hbd A
  have hloAc_nonneg : 0 ≤ imLowerPossibility π Aᶜ := imLowerPossibility_nonneg hbd Aᶜ
  constructor
  · intro hgap; refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2⟩; linarith

/-- Duality equivalence $\{Y \mid 1 - \alpha \le \underline{\Pi}_{\pi_Y}(H)\} =
\{Y \mid \overline{\Pi}_{\pi_Y}(H^c) \le \alpha\}$ (Section 3.2, line 406). -/
lemma setOf_one_sub_le_imLowerPossibility_eq {Sample Param : Type*} (π : Sample → Param → ℝ)
    (H : Set Param) (α : ℝ) :
    {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) H} =
      {Y : Sample | imUpperPossibility (π Y) Hᶜ ≤ α} := by
  ext Y
  simp only [mem_ofPred_eq, imLowerPossibility_eq_one_sub, sub_le_sub_iff_left]

/-- **Dual Hypothesis-Wise Necessity Bound (Eq. `\label{eq:valid.lo}`, lines 407–410)**: for any
$H \subseteq \mathbb{T}$, $\theta \notin H$, and $\alpha \in [0, 1]$,
$\sup_{\Theta \notin H} P_\Theta^{\mathrm{r}}\{\underline{\Pi}_Y(H) \ge 1 - \alpha\} \le \alpha$.
-/
theorem hypothesis_wise_necessity_bound {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Sample → Param → ℝ} (hcal : IsStronglyCalibratedContour P π)
    (H : Set Param) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ θ ∉ H, (P θ).real {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) H} ≤ α) ∧
      (⨆ θ ∈ Hᶜ, (P θ).real {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) H}) ≤ α := by
  rw [setOf_one_sub_le_imLowerPossibility_eq]
  exact cor1_typeI_error P hcal Hᶜ hα

/-- Existential-to-union event identity for true hypotheses $H \ni \theta$ (line 431). -/
lemma setOf_exists_imUpperPossibility_le_eq {Sample Param : Type*} (π : Sample → Param → ℝ)
    (θ : Param) (α : ℝ) :
    {Y : Sample | ∃ H : Set Param, θ ∈ H ∧ imUpperPossibility (π Y) H ≤ α} =
      ⋃ (H : Set Param) (_ : θ ∈ H), {Y : Sample | imUpperPossibility (π Y) H ≤ α} := by
  ext Y; simp

/-- Existential-to-union event identity for false hypotheses $H \not\ni \theta$ (line 421). -/
lemma setOf_exists_one_sub_le_imLowerPossibility_eq {Sample Param : Type*} (π : Sample → Param → ℝ)
    (θ : Param) (α : ℝ) :
    {Y : Sample | ∃ H : Set Param, θ ∉ H ∧ 1 - α ≤ imLowerPossibility (π Y) H} =
      ⋃ (H : Set Param) (_ : θ ∉ H), {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) H} := by
  ext Y; simp

/-- **Corollary 2 Upper/Lower Event Equivalence (lines 420–421)**: the event that some true
hypothesis $H \ni \theta$ receives upper possibility $\overline{\Pi}_{\pi_Y}(H) \le \alpha$
coincides with the event that some false hypothesis $H \not\ni \theta$ receives lower possibility
$\underline{\Pi}_{\pi_Y}(H) \ge 1 - \alpha$. -/
theorem cor2_uniform_event_eq {Sample Param : Type*} (π : Sample → Param → ℝ)
    (θ : Param) (α : ℝ) :
    {Y : Sample | ∃ H : Set Param, θ ∈ H ∧ imUpperPossibility (π Y) H ≤ α} =
      {Y : Sample | ∃ H : Set Param, θ ∉ H ∧ 1 - α ≤ imLowerPossibility (π Y) H} := by
  ext Y
  constructor
  · rintro ⟨H, hθ, hup⟩
    refine ⟨Hᶜ, not_not.mpr hθ, ?_⟩
    rwa [imLowerPossibility_eq_one_sub, compl_compl, sub_le_sub_iff_left]
  · rintro ⟨H, hθ, hlo⟩
    rw [imLowerPossibility_eq_one_sub, sub_le_sub_iff_left] at hlo
    exact ⟨Hᶜ, hθ, hlo⟩

/-- For bounded contour slices $\pi_y$, the event that some true hypothesis $H \ni \theta$ has
upper possibility at most $\alpha$ equals $\{Y \mid \pi_Y(\theta) \le \alpha\}$ (line 427). -/
lemma setOf_exists_imUpperPossibility_le_eq_contour {Sample Param : Type*}
    {π : Sample → Param → ℝ} (hπ : ∀ y : Sample, IsBoundedContour (π y))
    (θ : Param) (α : ℝ) :
    {Y : Sample | ∃ H : Set Param, θ ∈ H ∧ imUpperPossibility (π Y) H ≤ α} =
      {Y : Sample | π Y θ ≤ α} := by
  simp_rw [imUpperPossibility_apply]
  exact setOf_exists_mem_and_possibilityMeasure_le (fun y ↦ (hπ y).bddAbove_range) θ α

/-- **Corollary 2 (`\label{cor2}`, Eq. `\label{eq:uniform}`, lines 413–419)**: uniform validity of
the upper possibility measure simultaneously over all true hypotheses $H \ni \Theta$:
$$\sup_{\Theta \in \mathbb{T}} P_\Theta^{\mathrm{r}}\Bigl(\bigcup_{H \ni \Theta}
\{\overline{\Pi}_Y(H) \le \alpha\}\Bigr) \le \alpha, \qquad \alpha \in [0, 1].$$ -/
theorem cor2_uniform_validity_upper {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) {π : Sample → Param → ℝ}
    (hcal : IsStronglyCalibratedContour P π) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ θ : Param, (P θ).real (⋃ (H : Set Param) (_ : θ ∈ H),
        {Y : Sample | imUpperPossibility (π Y) H ≤ α}) ≤ α) ∧
      (⨆ θ : Param, (P θ).real (⋃ (H : Set Param) (_ : θ ∈ H),
        {Y : Sample | imUpperPossibility (π Y) H ≤ α})) ≤ α := by
  have hpt : ∀ θ : Param, (P θ).real (⋃ (H : Set Param) (_ : θ ∈ H),
      {Y : Sample | imUpperPossibility (π Y) H ≤ α}) ≤ α := fun θ ↦ by
    rw [← setOf_exists_imUpperPossibility_le_eq,
      setOf_exists_imUpperPossibility_le_eq_contour hcal.isBoundedContour]
    exact hcal.measureReal_le hα θ
  exact ⟨hpt, iSup_le_of_forall hα.1 hpt⟩

/-- **Corollary 2 (`\label{cor2}`, line 421)**: equivalent uniform validity of the lower
possibility (necessity) measure simultaneously over all false hypotheses $H \not\ni \Theta$:
$$\sup_{\Theta \in \mathbb{T}} P_\Theta^{\mathrm{r}}\Bigl(\bigcup_{H \not\ni \Theta}
\{\underline{\Pi}_Y(H) \ge 1 - \alpha\}\Bigr) \le \alpha, \qquad \alpha \in [0, 1].$$ -/
theorem cor2_uniform_validity_lower {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) {π : Sample → Param → ℝ}
    (hcal : IsStronglyCalibratedContour P π) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ θ : Param, (P θ).real (⋃ (H : Set Param) (_ : θ ∉ H),
        {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) H}) ≤ α) ∧
      (⨆ θ : Param, (P θ).real (⋃ (H : Set Param) (_ : θ ∉ H),
        {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) H})) ≤ α := by
  have heq : ∀ θ : Param,
      (⋃ (H : Set Param) (_ : θ ∉ H), {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) H}) =
        ⋃ (H : Set Param) (_ : θ ∈ H), {Y : Sample | imUpperPossibility (π Y) H ≤ α} :=
    fun θ ↦ by
      rw [← setOf_exists_one_sub_le_imLowerPossibility_eq, ← cor2_uniform_event_eq,
        setOf_exists_imUpperPossibility_le_eq]
  simp_rw [heq]
  exact cor2_uniform_validity_upper P hcal hα

/-- **Sub-Hypothesis Probing Family Validity (Section 3.2, lines 432–434)**: given a null
hypothesis $H \subseteq \mathbb{T}$ and an arbitrary indexed family of sub-hypotheses
$\{A_r\}_{r \in \iota}$ contained in $H^c$, for every $\Theta \in H$ the probability that
either $\overline{\Pi}_Y(H) \le \alpha$ or $\underline{\Pi}_Y(A_r) \ge 1 - \alpha$ for some $r$ is
at most $\alpha$. -/
theorem cor2_probing_family {Sample Param ι : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Sample → Param → ℝ} (hcal : IsStronglyCalibratedContour P π)
    (H : Set Param) (A : ι → Set Param) (hA : ∀ r : ι, A r ⊆ Hᶜ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ θ ∈ H, (P θ).real ({Y : Sample | imUpperPossibility (π Y) H ≤ α} ∪
        ⋃ r : ι, {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) (A r)}) ≤ α) ∧
      (⨆ θ ∈ H, (P θ).real ({Y : Sample | imUpperPossibility (π Y) H ≤ α} ∪
        ⋃ r : ι, {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) (A r)})) ≤ α := by
  have hpt : ∀ θ ∈ H, (P θ).real ({Y : Sample | imUpperPossibility (π Y) H ≤ α} ∪
      ⋃ r : ι, {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) (A r)}) ≤ α := by
    intro θ hθ
    have hsub : ({Y : Sample | imUpperPossibility (π Y) H ≤ α} ∪
        ⋃ r : ι, {Y : Sample | 1 - α ≤ imLowerPossibility (π Y) (A r)}) ⊆
        {Y : Sample | π Y θ ≤ α} := by
      intro Y hY
      rcases hY with hup | hlo
      · rw [mem_ofPred_eq, imUpperPossibility_apply] at hup
        exact ((hcal.isBoundedContour Y).le_possibilityMeasure hθ).trans hup
      · obtain ⟨r, hr⟩ := mem_iUnion.mp hlo
        have hnmem : θ ∉ A r := fun hmem ↦ hA r hmem hθ
        rw [mem_ofPred_eq, imLowerPossibility_def] at hr
        exact ((hcal.isBoundedContour Y).one_sub_le_conjugate_iff (A r) hα.1).mp
          hr θ hnmem
    exact (measureReal_mono hsub).trans (hcal.measureReal_le hα θ)
  exact ⟨hpt, iSup_mem_le_of_forall hα.1 hpt⟩

/-- **Arbitrary Data-Dependent Probing Selection Validity (Section 3.2, line 435)**: for any
data-dependent hypothesis selection rule $\mathrm{sel} : \mathrm{Sample} \to
\mathcal{P}(\mathbb{T})$ (with no measurability or pre-specification restrictions), the
probability under $P_\Theta$ that the IM either rejects a true selected hypothesis
($\Theta \in \mathrm{sel}(Y)$ and $\overline{\Pi}_Y(\mathrm{sel}(Y)) \le \alpha$) or strongly
supports a false selected hypothesis ($\Theta \notin \mathrm{sel}(Y)$ and
$\underline{\Pi}_Y(\mathrm{sel}(Y)) \ge 1 - \alpha$) is at most $\alpha$, uniformly over
$\Theta \in \mathbb{T}$. -/
theorem cor2_data_dependent_probing {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Sample → Param → ℝ} (hcal : IsStronglyCalibratedContour P π)
    (sel : Sample → Set Param) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ θ : Param, (P θ).real {Y : Sample |
        (θ ∈ sel Y ∧ imUpperPossibility (π Y) (sel Y) ≤ α) ∨
          (θ ∉ sel Y ∧ 1 - α ≤ imLowerPossibility (π Y) (sel Y))} ≤ α) ∧
      (⨆ θ : Param, (P θ).real {Y : Sample |
        (θ ∈ sel Y ∧ imUpperPossibility (π Y) (sel Y) ≤ α) ∨
          (θ ∉ sel Y ∧ 1 - α ≤ imLowerPossibility (π Y) (sel Y))}) ≤ α := by
  have hpt : ∀ θ : Param, (P θ).real {Y : Sample |
      (θ ∈ sel Y ∧ imUpperPossibility (π Y) (sel Y) ≤ α) ∨
        (θ ∉ sel Y ∧ 1 - α ≤ imLowerPossibility (π Y) (sel Y))} ≤ α := by
    intro θ
    have hsub : {Y : Sample |
        (θ ∈ sel Y ∧ imUpperPossibility (π Y) (sel Y) ≤ α) ∨
          (θ ∉ sel Y ∧ 1 - α ≤ imLowerPossibility (π Y) (sel Y))} ⊆
        {Y : Sample | π Y θ ≤ α} := by
      intro Y hY
      rcases hY with ⟨hmem, hup⟩ | ⟨hnmem, hlo⟩
      · rw [imUpperPossibility_apply] at hup
        exact ((hcal.isBoundedContour Y).le_possibilityMeasure hmem).trans hup
      · rw [imLowerPossibility_def] at hlo
        exact ((hcal.isBoundedContour Y).one_sub_le_conjugate_iff (sel Y) hα.1).mp
          hlo θ hnmem
    exact (measureReal_mono hsub).trans (hcal.measureReal_le hα θ)
  exact ⟨hpt, iSup_le_of_forall hα.1 hpt⟩

/-- **Corollary 2 for the Likelihood-Driven IM**: uniform validity over all true
and false assertions and arbitrary data-dependent probing rules for the likelihood-driven IM
contour $\pi_Y = \mathrm{likelihoodContour}\; P\; L\; \hat{\theta}$. -/
theorem cor2_likelihoodIM {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (L : Sample → Param → ℝ) (θhat : Sample → Param)
    (hmeas : ∀ θ : Param, AEMeasurable (fun y : Sample ↦ relativeLikelihood L θhat y θ) (P θ))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ((⨆ θ : Param, (P θ).real (⋃ (H : Set Param) (_ : θ ∈ H),
        {Y : Sample | imUpperPossibility (likelihoodContour P L θhat Y) H ≤ α})) ≤ α) ∧
      ((⨆ θ : Param, (P θ).real (⋃ (H : Set Param) (_ : θ ∉ H),
        {Y : Sample | 1 - α ≤ imLowerPossibility (likelihoodContour P L θhat Y) H})) ≤ α) ∧
      (∀ sel : Sample → Set Param,
        (⨆ θ : Param, (P θ).real {Y : Sample |
          (θ ∈ sel Y ∧ imUpperPossibility (likelihoodContour P L θhat Y) (sel Y) ≤ α) ∨
            (θ ∉ sel Y ∧ 1 - α ≤ imLowerPossibility (likelihoodContour P L θhat Y) (sel Y))}) ≤
          α) := by
  have hcal := isStronglyCalibratedContour_likelihoodContour P L θhat hmeas
  exact ⟨(cor2_uniform_validity_upper P hcal hα).2,
    (cor2_uniform_validity_lower P hcal hα).2,
    fun sel ↦ (cor2_data_dependent_probing P hcal sel hα).2⟩

end ProbativenessProperties

end Papers.arxiv_2304_05740
