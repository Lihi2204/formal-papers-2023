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

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Comparison with Mayo's Severity and Test-Based Inferential Models

Formalization of Section 4 (lines 451–625) and Appendix A (lines 912–967) of Cella and Martin,
*Possibility-theoretic statistical inference offers performance and probativeness assurances*
(`arXiv:2304.05740`):

1. **P-Value Functions** (`pvalLeft`, `pvalRight`, Eq. (10)): left- and right-sided p-value
   functions bounded in $[0, 1]$ via `ProbabilityTheory.scoreContour`, with strong calibration of
   `pvalLeft` for $P_\theta$-a.e. measurable scores.
2. **Mayo's Severity Measure** (`mayoSeverityGt`, `mayoSeverityLe`, Eq. (11)):
   - Case 1 ($\{\Theta > \theta\}$): $\inf_{\vartheta \le \theta} P_\vartheta^{\mathrm{r}}
     \{S(Y, \theta) < S(y, \theta)\} = 1 - \sup_{\vartheta \le \theta} P_\vartheta^{\mathrm{r}}
     \{S(Y, \theta) \ge S(y, \theta)\} = 1 - \pval_y^{\le}(\theta)$, antitone in $\theta$.
   - Case 2 ($\{\Theta \le \theta\}$): $\inf_{\vartheta > \theta} P_\vartheta^{\mathrm{r}}
     \{S(Y, \theta) > S(y, \theta)\} = 1 - \sup_{\vartheta > \theta} P_\vartheta^{\mathrm{r}}
     \{S(Y, \theta) \le S(y, \theta)\} = 1 - \pval_y^{\ge}(\theta)$, monotone in $\theta$.
3. **Test-Based IMs** (`testContour`, Eqs. (13)–(14)): size-to-calibration bounds, possibility
   contour property under unrejected parameters, and agreement with `likelihoodContour`,
   `pvalLeft`, and location-shift tests.
4. **IMs vs. Mayo's Severity** (Section 4.3): Case 1 exact agreement, Case 2 strict dominance, and
   impossibility of uniform nonzero support on supersets of $H_0$ under uniform probing error
   control.

## Main declarations

- `Papers.arxiv_2304_05740.pvalLeft`, `Papers.arxiv_2304_05740.pvalRight`,
  `Papers.arxiv_2304_05740.isStronglyCalibratedContour_pvalLeft`: one-sided p-value contours.
- `Papers.arxiv_2304_05740.mayoSeverityGt`, `Papers.arxiv_2304_05740.mayoSeverityLe`,
  `Papers.arxiv_2304_05740.mayoSeverityGt_eq_one_sub_sSup`,
  `Papers.arxiv_2304_05740.mayoSeverityGt_eq_one_sub_pvalLeft`,
  `Papers.arxiv_2304_05740.mayoSeverityGt_anti`,
  `Papers.arxiv_2304_05740.mayoSeverityLe_eq_one_sub_sSup`,
  `Papers.arxiv_2304_05740.mayoSeverityLe_eq_one_sub_pvalRight`,
  `Papers.arxiv_2304_05740.mayoSeverityLe_mono`: Mayo's severity curves and representations.
- `Papers.arxiv_2304_05740.testContour`,
  `Papers.arxiv_2304_05740.testContour_measureReal_lt_le_of_size`,
  `Papers.arxiv_2304_05740.isStronglyCalibratedContour_testContour_of_size`,
  `Papers.arxiv_2304_05740.isPossibilityContour_testContour_of_unrejected`,
  `Papers.arxiv_2304_05740.testContour_eq_likelihoodContour`,
  `Papers.arxiv_2304_05740.testContour_eq_pvalLeft`,
  `Papers.arxiv_2304_05740.location_shift_testContour_eq_pvalLeft`: test-based IMs.
- `Papers.arxiv_2304_05740.im_vs_severity_case1`,
  `Papers.arxiv_2304_05740.im_vs_severity_case2`,
  `Papers.arxiv_2304_05740.im_vs_severity_case2_strict`,
  `Papers.arxiv_2304_05740.uniform_probing_forbids_superset_support`,
  `Papers.arxiv_2304_05740.uniform_probing_forbids_superset_support_on_nonrejected`,
  `Papers.arxiv_2304_05740.testIM_uniform_probing_and_zero_superset_support`:
  IM–severity comparison.

## Source correspondence

- `extended3.tex` Section 4 (lines 451–625): Eq. (10), Eq. (11) (lines 501–503), Cases 1–2
  (lines 515–529), Eq. (12) (lines 557–560), monotone capacities (lines 562–564), Case 1–2
  comparison (lines 570–575), and uniform probing discussion (lines 580–586).
- `extended3.tex` Appendix A (lines 912–967): Eq. (13) (lines 923–926), Eq. (14) (lines 931–934),
  likelihood-ratio agreement (lines 944–950), and location-shift test (lines 956–962; note
  line 959 prints $\theta_0 + s_\alpha$ for $\theta + s_\alpha$ as stated in line 958).

## Formalization Notes

- **Appendix A.1 (`extended3.tex:931–937`)**: `testContour` adopts the $[0, 1]$-lattice infimum
  `sInf (insert 1 {α ∈ Icc 0 1 | δ α θ y})`, returning $1$ on an empty rejection set so that
  `isPossibilityContour_testContour_of_unrejected` holds directly under
  `∀ α ∈ Icc 0 1, ¬ δ α θ₀ y` and `testContour_measureReal_lt_le_of_size` needs no nonemptiness
  guard.
- **Section 4.3 (`extended3.tex:580–586`)**: Uniform probing error control forbids assigning
  uniformly high support to supersets $H \supseteq H_0$ across high-probability events such as
  non-rejection regions (`uniform_probing_forbids_superset_support_on_nonrejected`). However, the
  literal prose claim that *every* probing scheme rejecting $H_0$ at $\pval_y^\le(\theta_0) \le
  \alpha$ and controlling overall probing error must assign support $0$ to all $H \supseteq H_0$
  whenever $\pval_y^\le(\theta_0)$ is not small is disproved in
  `NormalMeanExample.probing_uniqueness_counterexample` via a strongly calibrated hybrid contour.
- **Appendix A.3 (`extended3.tex:959`)**: Prints $\theta_0 + s_\alpha$ for $\theta + s_\alpha$.
-/

public section

namespace Papers.arxiv_2304_05740

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

section PValueFunctions

/-- Left-sided p-value function $\pval_y^{\le}(\theta) = P_\theta^{\mathrm{r}}\{S(Y, \theta) \ge
S(y, \theta)\}$ associated with a test statistic $S(Y, \theta)$ where large values indicate
incompatibility with $H_0 : \Theta \le \theta$ (Section 4.1, Eq. (10)). -/
noncomputable def pvalLeft {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param) : ℝ :=
  (P θ).real {Y : Sample | S y θ ≤ S Y θ}

/-- Definitional unfolding of `pvalLeft`. -/
lemma pvalLeft_def {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param) :
    pvalLeft P S y θ = (P θ).real {Y : Sample | S y θ ≤ S Y θ} := by rfl

/-- `pvalLeft` expressed as `ProbabilityTheory.scoreContour` with negated statistic $-S$. -/
lemma pvalLeft_eq_scoreContour {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param) :
    pvalLeft P S y θ = scoreContour P (fun Y ϑ ↦ -S Y ϑ) y θ := by
  rw [pvalLeft_def, scoreContour_def]
  congr 1 with Y
  simp [neg_le_neg_iff]

/-- Nonnegativity of `pvalLeft`. -/
lemma pvalLeft_nonneg {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param) :
    0 ≤ pvalLeft P S y θ :=
  pvalLeft_eq_scoreContour P S y θ ▸ scoreContour_nonneg P (fun Y ϑ ↦ -S Y ϑ) y θ

/-- Unit upper bound $\pval_y^{\le}(\theta) \le 1$ under a probability measure $P_\theta$. -/
lemma pvalLeft_le_one {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param)
    [IsProbabilityMeasure (P θ)] :
    pvalLeft P S y θ ≤ 1 :=
  pvalLeft_eq_scoreContour P S y θ ▸ scoreContour_le_one P (fun Y ϑ ↦ -S Y ϑ) y θ

/-- Membership $\pval_y^{\le}(\theta) \in [0, 1]$ under a probability measure $P_\theta$. -/
lemma pvalLeft_mem_Icc {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param)
    [IsProbabilityMeasure (P θ)] :
    pvalLeft P S y θ ∈ Icc (0 : ℝ) 1 :=
  ⟨pvalLeft_nonneg P S y θ, pvalLeft_le_one P S y θ⟩

/-- Under probability sampling measures, `pvalLeft P S y` is a bounded contour. -/
lemma isBoundedContour_pvalLeft {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (S : Sample → Param → ℝ) (y : Sample) :
    IsBoundedContour (pvalLeft P S y) :=
  isBoundedContour_iff.mpr fun θ ↦ pvalLeft_mem_Icc P S y θ

/-- Strong calibration of `pvalLeft P S` when $Y \mapsto S(Y, \theta)$ is $P_\theta$-a.e.
measurable for every $\theta$. -/
theorem isStronglyCalibratedContour_pvalLeft {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (S : Sample → Param → ℝ) (hS : ∀ θ : Param, AEMeasurable (fun y ↦ S y θ) (P θ)) :
    IsStronglyCalibratedContour P (pvalLeft P S) := by
  have heq : pvalLeft P S = scoreContour P (fun Y ϑ ↦ -S Y ϑ) := by
    ext y θ; exact pvalLeft_eq_scoreContour P S y θ
  rw [heq]
  exact isStronglyCalibratedContour_scoreContour P (fun Y ϑ ↦ -S Y ϑ) fun θ ↦ (hS θ).neg

/-- Right-sided p-value function $\pval_y^{\ge}(\theta) = P_\theta^{\mathrm{r}}\{S(Y, \theta) \le
S(y, \theta)\}$ associated with a right-sided null hypothesis $\Theta \ge \theta$
(Section 4.2, Eq. (11), line 528). -/
noncomputable def pvalRight {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param) : ℝ :=
  (P θ).real {Y : Sample | S Y θ ≤ S y θ}

/-- Definitional unfolding of `pvalRight`. -/
lemma pvalRight_def {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param) :
    pvalRight P S y θ = (P θ).real {Y : Sample | S Y θ ≤ S y θ} := by rfl

/-- `pvalRight` coincides with `ProbabilityTheory.scoreContour P S`. -/
lemma pvalRight_eq_scoreContour {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param) :
    pvalRight P S y θ = scoreContour P S y θ := by
  rw [pvalRight_def, scoreContour_def]

/-- Nonnegativity of `pvalRight`. -/
lemma pvalRight_nonneg {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param) :
    0 ≤ pvalRight P S y θ :=
  pvalRight_eq_scoreContour P S y θ ▸ scoreContour_nonneg P S y θ

/-- Unit upper bound $\pval_y^{\ge}(\theta) \le 1$ under a probability measure $P_\theta$. -/
lemma pvalRight_le_one {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param)
    [IsProbabilityMeasure (P θ)] :
    pvalRight P S y θ ≤ 1 :=
  pvalRight_eq_scoreContour P S y θ ▸ scoreContour_le_one P S y θ

/-- Membership $\pval_y^{\ge}(\theta) \in [0, 1]$ under a probability measure $P_\theta$. -/
lemma pvalRight_mem_Icc {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (S : Sample → Param → ℝ) (y : Sample) (θ : Param)
    [IsProbabilityMeasure (P θ)] :
    pvalRight P S y θ ∈ Icc (0 : ℝ) 1 :=
  ⟨pvalRight_nonneg P S y θ, pvalRight_le_one P S y θ⟩

/-- Under probability sampling measures, `pvalRight P S y` is a bounded contour. -/
lemma isBoundedContour_pvalRight {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) [∀ θ, IsProbabilityMeasure (P θ)]
    (S : Sample → Param → ℝ) (y : Sample) :
    IsBoundedContour (pvalRight P S y) :=
  isBoundedContour_iff.mpr fun θ ↦ pvalRight_mem_Icc P S y θ

end PValueFunctions

section MayoSeverity

private lemma sInf_one_sub_image_eq_one_sub_sSup {ι : Type*} {s : Set ι} (hs : s.Nonempty)
    {f : ι → ℝ} (hbdd : BddAbove (f '' s)) :
    sInf ((fun i ↦ 1 - f i) '' s) = 1 - sSup (f '' s) := by
  obtain ⟨M, hM⟩ := hbdd
  have hbddInf : BddBelow ((fun i ↦ 1 - f i) '' s) :=
    ⟨1 - M, by rintro _ ⟨i, hi, rfl⟩; exact sub_le_sub_left (hM ⟨i, hi, rfl⟩) 1⟩
  refine le_antisymm ?_ (le_csInf (hs.image _) <| by
    rintro _ ⟨i, hi, rfl⟩; exact sub_le_sub_left (le_csSup ⟨M, hM⟩ ⟨i, hi, rfl⟩) 1)
  have hsup : sSup (f '' s) ≤ 1 - sInf ((fun i ↦ 1 - f i) '' s) :=
    csSup_le (hs.image f) <| by
      rintro _ ⟨i, hi, rfl⟩
      linarith [csInf_le hbddInf ⟨i, hi, rfl⟩]
  linarith

/-- Mayo's severity measure for probing subsets $\{\Theta > \theta\}$ of the alternative
(Section 4.2, Case 1, Eq. (11), line 516):
$$\sev_y(\{\Theta > \theta\}) = \inf_{\vartheta \le \theta}
P_\vartheta^{\mathrm{r}}\{S(Y, \theta) < S(y, \theta)\}.$$ -/
noncomputable def mayoSeverityGt {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ) : ℝ :=
  sInf ((fun ϑ ↦ (P ϑ).real {Y : Sample | S Y θ < S y θ}) '' Iic θ)

/-- Definitional unfolding of `mayoSeverityGt`. -/
lemma mayoSeverityGt_def {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ) :
    mayoSeverityGt P S y θ =
      sInf ((fun ϑ ↦ (P ϑ).real {Y : Sample | S Y θ < S y θ}) '' Iic θ) := by rfl

/-- Nonnegativity of `mayoSeverityGt`. -/
lemma mayoSeverityGt_nonneg {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ) :
    0 ≤ mayoSeverityGt P S y θ := by
  rw [mayoSeverityGt_def]
  exact Real.sInf_nonneg <| by rintro _ ⟨ϑ, -, rfl⟩; exact measureReal_nonneg

/-- Unit upper bound $\sev_y(\{\Theta > \theta\}) \le 1$ under probability measures. -/
lemma mayoSeverityGt_le_one {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ) :
    mayoSeverityGt P S y θ ≤ 1 := by
  rw [mayoSeverityGt_def]
  have hbdd : BddBelow ((fun ϑ ↦ (P ϑ).real {Y : Sample | S Y θ < S y θ}) '' Iic θ) :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; exact measureReal_nonneg⟩
  exact (csInf_le hbdd ⟨θ, le_rfl, rfl⟩).trans measureReal_le_one

/-- **Case 1 Complement-Supremum Representation (Section 4.2, line 517)**:
$\sev_y(\{\Theta > \theta\}) = 1 - \sup_{\vartheta \le \theta}
P_\vartheta^{\mathrm{r}}\{S(Y, \theta) \ge S(y, \theta)\}$. -/
theorem mayoSeverityGt_eq_one_sub_sSup {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ)
    (hmeas : ∀ ϑ ∈ Iic θ, MeasurableSet {Y : Sample | S y θ ≤ S Y θ}) :
    mayoSeverityGt P S y θ =
      1 - sSup ((fun ϑ ↦ (P ϑ).real {Y | S y θ ≤ S Y θ}) '' Iic θ) := by
  have hset : {Y : Sample | S Y θ < S y θ} = {Y : Sample | S y θ ≤ S Y θ}ᶜ := by ext Y; simp
  have hcongr : (fun ϑ ↦ (P ϑ).real {Y : Sample | S Y θ < S y θ}) '' Iic θ =
      (fun ϑ ↦ 1 - (P ϑ).real {Y : Sample | S y θ ≤ S Y θ}) '' Iic θ :=
    Set.image_congr fun ϑ hϑ ↦ by rw [hset, probReal_compl_eq_one_sub (hmeas ϑ hϑ)]
  rw [mayoSeverityGt_def, hcongr]
  exact sInf_one_sub_image_eq_one_sub_sSup ⟨θ, le_rfl⟩
    ⟨1, by rintro _ ⟨_, -, rfl⟩; exact measureReal_le_one⟩

/-- **Case 1 Severity Representation (Section 4.2, lines 515–518)**: when
$\vartheta \mapsto P_\vartheta^{\mathrm{r}}\{S(Y, \theta) \ge S(y, \theta)\}$ attains its
supremum over $\vartheta \le \theta$ at the boundary $\theta$, Mayo's severity for
$\{\Theta > \theta\}$ equals $1 - \pval_y^{\le}(\theta)$. -/
theorem mayoSeverityGt_eq_one_sub_pvalLeft {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ)
    (hmeas : ∀ ϑ ∈ Iic θ, MeasurableSet {Y : Sample | S y θ ≤ S Y θ})
    (hmono : ∀ ϑ ∈ Iic θ, (P ϑ).real {Y : Sample | S y θ ≤ S Y θ} ≤ pvalLeft P S y θ) :
    mayoSeverityGt P S y θ = 1 - pvalLeft P S y θ := by
  rw [mayoSeverityGt_eq_one_sub_sSup P S y θ hmeas]
  congr 1
  have hbdd : BddAbove ((fun ϑ ↦ (P ϑ).real {Y : Sample | S y θ ≤ S Y θ}) '' Iic θ) :=
    ⟨1, by rintro _ ⟨_, -, rfl⟩; exact measureReal_le_one⟩
  refine le_antisymm (csSup_le ⟨_, θ, le_rfl, rfl⟩ <| by rintro _ ⟨ϑ, hϑ, rfl⟩; exact hmono ϑ hϑ)
    (le_csSup hbdd ⟨θ, le_rfl, ?_⟩)
  dsimp only
  rw [pvalLeft_def]

/-- Corollary of `mayoSeverityGt_eq_one_sub_pvalLeft` when the tail event
$\{S(Y, \vartheta) \ge S(y, \vartheta)\}$ is invariant in $\vartheta \le \theta$ (as for a
location-shift statistic $S(Y, \vartheta) = T(Y) - \vartheta$) and $\pval_y^{\le}$ is
stochastically monotone on $(-\infty, \theta]$. -/
theorem mayoSeverityGt_eq_one_sub_pvalLeft_of_invariant {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ)
    (hmeas : ∀ ϑ ∈ Iic θ, MeasurableSet {Y : Sample | S y θ ≤ S Y θ})
    (hinv : ∀ ϑ ∈ Iic θ, {Y : Sample | S y θ ≤ S Y θ} = {Y : Sample | S y ϑ ≤ S Y ϑ})
    (hmono : ∀ ϑ ∈ Iic θ, pvalLeft P S y ϑ ≤ pvalLeft P S y θ) :
    mayoSeverityGt P S y θ = 1 - pvalLeft P S y θ :=
  mayoSeverityGt_eq_one_sub_pvalLeft P S y θ hmeas fun ϑ hϑ ↦
    (hinv ϑ hϑ).symm ▸ hmono ϑ hϑ

/-- Pointwise antitonicity of `mayoSeverityGt` when `mayoSeverityGt = 1 - pvalLeft` and
`pvalLeft` increases from $\theta_1$ to $\theta_2$ (Section 4.2, line 520). -/
lemma mayoSeverityGt_anti_of_eq {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) (S : Sample → ℝ → ℝ) (y : Sample) {θ₁ θ₂ : ℝ}
    (h₁ : mayoSeverityGt P S y θ₁ = 1 - pvalLeft P S y θ₁)
    (h₂ : mayoSeverityGt P S y θ₂ = 1 - pvalLeft P S y θ₂)
    (hpval : pvalLeft P S y θ₁ ≤ pvalLeft P S y θ₂) :
    mayoSeverityGt P S y θ₂ ≤ mayoSeverityGt P S y θ₁ := by
  rw [h₁, h₂]; exact sub_le_sub_left hpval 1

/-- Global antitonicity (`Antitone`) of $\theta \mapsto \sev_y(\{\Theta > \theta\})$ when
$\theta \mapsto \pval_y^{\le}(\theta)$ is monotone increasing (Section 4.2, line 520:
"bolder claims are given less support from the data"). -/
theorem mayoSeverityGt_anti {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample)
    (hmeas : ∀ θ : ℝ, ∀ ϑ ∈ Iic θ, MeasurableSet {Y : Sample | S y θ ≤ S Y θ})
    (hstoch : ∀ θ : ℝ, ∀ ϑ ∈ Iic θ, (P ϑ).real {Y : Sample | S y θ ≤ S Y θ} ≤ pvalLeft P S y θ)
    (hmono : Monotone (pvalLeft P S y)) :
    Antitone (mayoSeverityGt P S y) :=
  fun θ₁ θ₂ hθ ↦ mayoSeverityGt_anti_of_eq P S y
    (mayoSeverityGt_eq_one_sub_pvalLeft P S y θ₁ (hmeas θ₁) (hstoch θ₁))
    (mayoSeverityGt_eq_one_sub_pvalLeft P S y θ₂ (hmeas θ₂) (hstoch θ₂))
    (hmono hθ)

/-- Mayo's severity measure for probing supersets $\{\Theta \le \theta\}$ of the null
(Section 4.2, Case 2, Eq. (11), line 526):
$$\sev_y(\{\Theta \le \theta\}) = \inf_{\vartheta > \theta}
P_\vartheta^{\mathrm{r}}\{S(Y, \theta) > S(y, \theta)\}.$$ -/
noncomputable def mayoSeverityLe {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ) : ℝ :=
  sInf ((fun ϑ ↦ (P ϑ).real {Y : Sample | S y θ < S Y θ}) '' Ioi θ)

/-- Definitional unfolding of `mayoSeverityLe`. -/
lemma mayoSeverityLe_def {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ) :
    mayoSeverityLe P S y θ =
      sInf ((fun ϑ ↦ (P ϑ).real {Y : Sample | S y θ < S Y θ}) '' Ioi θ) := by rfl

/-- Nonnegativity of `mayoSeverityLe`. -/
lemma mayoSeverityLe_nonneg {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ) :
    0 ≤ mayoSeverityLe P S y θ := by
  rw [mayoSeverityLe_def]
  exact Real.sInf_nonneg <| by rintro _ ⟨ϑ, -, rfl⟩; exact measureReal_nonneg

/-- Unit upper bound $\sev_y(\{\Theta \le \theta\}) \le 1$ under probability measures. -/
lemma mayoSeverityLe_le_one {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ) :
    mayoSeverityLe P S y θ ≤ 1 := by
  rw [mayoSeverityLe_def]
  have hbdd : BddBelow ((fun ϑ ↦ (P ϑ).real {Y : Sample | S y θ < S Y θ}) '' Ioi θ) :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; exact measureReal_nonneg⟩
  exact (csInf_le hbdd ⟨θ + 1, lt_add_one θ, rfl⟩).trans measureReal_le_one

/-- **Case 2 Complement-Supremum Representation (Section 4.2, line 527)**:
$\sev_y(\{\Theta \le \theta\}) = 1 - \sup_{\vartheta > \theta}
P_\vartheta^{\mathrm{r}}\{S(Y, \theta) \le S(y, \theta)\}$. -/
theorem mayoSeverityLe_eq_one_sub_sSup {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ)
    (hmeas : ∀ ϑ ∈ Ioi θ, MeasurableSet {Y : Sample | S Y θ ≤ S y θ}) :
    mayoSeverityLe P S y θ =
      1 - sSup ((fun ϑ ↦ (P ϑ).real {Y | S Y θ ≤ S y θ}) '' Ioi θ) := by
  have hset : {Y : Sample | S y θ < S Y θ} = {Y : Sample | S Y θ ≤ S y θ}ᶜ := by ext Y; simp
  have hcongr : (fun ϑ ↦ (P ϑ).real {Y : Sample | S y θ < S Y θ}) '' Ioi θ =
      (fun ϑ ↦ 1 - (P ϑ).real {Y : Sample | S Y θ ≤ S y θ}) '' Ioi θ :=
    Set.image_congr fun ϑ hϑ ↦ by rw [hset, probReal_compl_eq_one_sub (hmeas ϑ hϑ)]
  rw [mayoSeverityLe_def, hcongr]
  exact sInf_one_sub_image_eq_one_sub_sSup ⟨θ + 1, lt_add_one θ⟩
    ⟨1, by rintro _ ⟨_, -, rfl⟩; exact measureReal_le_one⟩

/-- **Case 2 Severity Representation (Section 4.2, lines 525–528)**: when
$\vartheta \mapsto P_\vartheta^{\mathrm{r}}\{S(Y, \theta) \le S(y, \theta)\}$ is bounded above on
$(\theta, \infty)$ by $\pval_y^{\ge}(\theta)$ and converges to $\pval_y^{\ge}(\theta)$ as
$\vartheta \downarrow \theta$, Mayo's severity for $\{\Theta \le \theta\}$ equals
$1 - \pval_y^{\ge}(\theta)$. -/
theorem mayoSeverityLe_eq_one_sub_pvalRight {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ)
    (hmeas : ∀ ϑ ∈ Ioi θ, MeasurableSet {Y : Sample | S Y θ ≤ S y θ})
    (hmono : ∀ ϑ ∈ Ioi θ, (P ϑ).real {Y : Sample | S Y θ ≤ S y θ} ≤ pvalRight P S y θ)
    (htend : Tendsto (fun ϑ ↦ (P ϑ).real {Y : Sample | S Y θ ≤ S y θ})
      (nhdsWithin θ (Ioi θ)) (nhds (pvalRight P S y θ))) :
    mayoSeverityLe P S y θ = 1 - pvalRight P S y θ := by
  rw [mayoSeverityLe_eq_one_sub_sSup P S y θ hmeas]
  congr 1
  have hbdd : BddAbove ((fun ϑ ↦ (P ϑ).real {Y : Sample | S Y θ ≤ S y θ}) '' Ioi θ) :=
    ⟨1, by rintro _ ⟨_, -, rfl⟩; exact measureReal_le_one⟩
  refine le_antisymm
    (csSup_le ⟨_, θ + 1, lt_add_one θ, rfl⟩ <| by rintro _ ⟨ϑ, hϑ, rfl⟩; exact hmono ϑ hϑ) ?_
  have hev : ∀ᶠ ϑ in nhdsWithin θ (Ioi θ),
      (P ϑ).real {Y : Sample | S Y θ ≤ S y θ} ≤
        sSup ((fun ϑ' ↦ (P ϑ').real {Y : Sample | S Y θ ≤ S y θ}) '' Ioi θ) := by
    filter_upwards [self_mem_nhdsWithin] with ϑ hϑ
    exact le_csSup hbdd ⟨ϑ, hϑ, rfl⟩
  exact le_of_tendsto htend hev

/-- Pointwise monotonicity of `mayoSeverityLe` when `mayoSeverityLe = 1 - pvalRight` and
`pvalRight` decreases from $\theta_1$ to $\theta_2$ (Section 4.2, line 530). -/
lemma mayoSeverityLe_mono_of_eq {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) (S : Sample → ℝ → ℝ) (y : Sample) {θ₁ θ₂ : ℝ}
    (h₁ : mayoSeverityLe P S y θ₁ = 1 - pvalRight P S y θ₁)
    (h₂ : mayoSeverityLe P S y θ₂ = 1 - pvalRight P S y θ₂)
    (hpval : pvalRight P S y θ₂ ≤ pvalRight P S y θ₁) :
    mayoSeverityLe P S y θ₁ ≤ mayoSeverityLe P S y θ₂ := by
  rw [h₁, h₂]; exact sub_le_sub_left hpval 1

/-- Global monotonicity (`Monotone`) of $\theta \mapsto \sev_y(\{\Theta \le \theta\})$ when
$\theta \mapsto \pval_y^{\ge}(\theta)$ is antitone (Section 4.2, line 530: "less-bold claims
are more strongly supported by the data"). -/
theorem mayoSeverityLe_mono {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample)
    (hmeas : ∀ θ : ℝ, ∀ ϑ ∈ Ioi θ, MeasurableSet {Y : Sample | S Y θ ≤ S y θ})
    (hstoch : ∀ θ : ℝ, ∀ ϑ ∈ Ioi θ, (P ϑ).real {Y : Sample | S Y θ ≤ S y θ} ≤ pvalRight P S y θ)
    (htend : ∀ θ : ℝ, Tendsto (fun ϑ ↦ (P ϑ).real {Y : Sample | S Y θ ≤ S y θ})
      (nhdsWithin θ (Ioi θ)) (nhds (pvalRight P S y θ)))
    (hanti : Antitone (pvalRight P S y)) :
    Monotone (mayoSeverityLe P S y) :=
  fun θ₁ θ₂ hθ ↦ mayoSeverityLe_mono_of_eq P S y
    (mayoSeverityLe_eq_one_sub_pvalRight P S y θ₁ (hmeas θ₁) (hstoch θ₁) (htend θ₁))
    (mayoSeverityLe_eq_one_sub_pvalRight P S y θ₂ (hmeas θ₂) (hstoch θ₂) (htend θ₂))
    (hanti hθ)

end MayoSeverity

section TestBasedIM

/-- Procedure-driven IM possibility contour induced by a family of hypothesis tests
$\{\delta_\alpha^\theta : \alpha \in [0, 1], \theta \in \mathbb{T}\}$ (Appendix A.1, Eq. (14),
lines 931–937), using the $[0, 1]$-lattice infimum so that an empty rejection set evaluates to
$1$:
$$\pi_y(\theta) = \inf\bigl(\{1\} \cup \{\alpha \in [0, 1] : \delta_\alpha^\theta(y) = 1\}\bigr).$$
-/
noncomputable def testContour {Sample Param : Type*}
    (δ : ℝ → Param → Sample → Prop) (y : Sample) (θ : Param) : ℝ :=
  sInf (insert (1 : ℝ) {α ∈ Icc (0 : ℝ) 1 | δ α θ y})

/-- Definitional unfolding of `testContour`. -/
lemma testContour_def {Sample Param : Type*}
    (δ : ℝ → Param → Sample → Prop) (y : Sample) (θ : Param) :
    testContour δ y θ = sInf (insert (1 : ℝ) {α ∈ Icc (0 : ℝ) 1 | δ α θ y}) := by rfl

/-- When `δ α θ y` is false for all `α ∈ [0, 1)`, `testContour δ y θ = 1`. -/
lemma testContour_eq_one_of_forall_not {Sample Param : Type*}
    (δ : ℝ → Param → Sample → Prop) (y : Sample) (θ : Param)
    (hnot : ∀ α ∈ Ico (0 : ℝ) 1, ¬ δ α θ y) :
    testContour δ y θ = 1 := by
  rw [testContour_def]
  refine le_antisymm (csInf_le ⟨0, fun x hx ↦ ?_⟩ (mem_insert _ _))
    (le_csInf ⟨1, mem_insert _ _⟩ ?_)
  · rcases mem_insert_iff.mp hx with rfl | hmem
    · exact zero_le_one
    · exact hmem.1.1
  · intro α hα
    rcases mem_insert_iff.mp hα with rfl | hmem
    · exact le_rfl
    · by_contra! hlt
      exact hnot α ⟨hmem.1.1, hlt⟩ hmem.2

/-- Nonnegativity of `testContour`. -/
lemma testContour_nonneg {Sample Param : Type*}
    (δ : ℝ → Param → Sample → Prop) (y : Sample) (θ : Param) :
    0 ≤ testContour δ y θ := by
  rw [testContour_def]
  refine Real.sInf_nonneg fun x hx ↦ ?_
  rcases mem_insert_iff.mp hx with rfl | hmem
  · exact zero_le_one
  · exact hmem.1.1

/-- Unit upper bound `testContour δ y θ ≤ 1`. -/
lemma testContour_le_one {Sample Param : Type*}
    (δ : ℝ → Param → Sample → Prop) (y : Sample) (θ : Param) :
    testContour δ y θ ≤ 1 := by
  rw [testContour_def]
  refine csInf_le ⟨0, fun x hx ↦ ?_⟩ (mem_insert _ _)
  rcases mem_insert_iff.mp hx with rfl | hmem
  · exact zero_le_one
  · exact hmem.1.1

/-- `testContour δ y` is always a bounded contour taking values in $[0, 1]$. -/
lemma isBoundedContour_testContour {Sample Param : Type*}
    (δ : ℝ → Param → Sample → Prop) (y : Sample) :
    IsBoundedContour (testContour δ y) :=
  isBoundedContour_iff.mpr fun θ ↦ ⟨testContour_nonneg δ y θ, testContour_le_one δ y θ⟩

/-- **Attained Significance Level Lemma (Appendix A.1, Eq. (14))**: if for a given $(y, \theta)$
and $p \in [0, 1]$ the test rejects at level $\alpha \in [0, 1]$ if and only if $p \le \alpha$,
then $\pi_y(\theta) = p$. -/
theorem testContour_eq_of_iff_le {Sample Param : Type*}
    (δ : ℝ → Param → Sample → Prop) (y : Sample) (θ : Param) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hiff : ∀ α ∈ Icc (0 : ℝ) 1, δ α θ y ↔ p ≤ α) :
    testContour δ y θ = p := by
  rw [testContour_def]
  have hp_mem : p ∈ insert (1 : ℝ) {α ∈ Icc (0 : ℝ) 1 | δ α θ y} :=
    mem_insert_of_mem _ ⟨hp, (hiff p hp).mpr le_rfl⟩
  have hbdd : BddBelow (insert (1 : ℝ) {α ∈ Icc (0 : ℝ) 1 | δ α θ y}) :=
    ⟨p, fun α hα ↦ by
      rcases mem_insert_iff.mp hα with rfl | hmem
      · exact hp.2
      · exact (hiff α hmem.1).mp hmem.2⟩
  exact le_antisymm (csInf_le hbdd hp_mem) (le_csInf ⟨p, hp_mem⟩ fun α hα ↦ by
    rcases mem_insert_iff.mp hα with rfl | hmem
    · exact hp.2
    · exact (hiff α hmem.1).mp hmem.2)

/-- Strict-threshold variant of `testContour_eq_of_iff_le`: if $p \in [0, 1)$ and the test
rejects at level $\alpha \in [0, 1]$ if and only if $p < \alpha$, then $\pi_y(\theta) = p$. -/
theorem testContour_eq_of_iff_lt {Sample Param : Type*}
    (δ : ℝ → Param → Sample → Prop) (y : Sample) (θ : Param) {p : ℝ}
    (hp : p ∈ Ico (0 : ℝ) 1) (hiff : ∀ α ∈ Icc (0 : ℝ) 1, δ α θ y ↔ p < α) :
    testContour δ y θ = p := by
  rw [testContour_def]
  have hbdd : BddBelow (insert (1 : ℝ) {α ∈ Icc (0 : ℝ) 1 | δ α θ y}) :=
    ⟨p, fun α hα ↦ by
      rcases mem_insert_iff.mp hα with rfl | hmem
      · exact hp.2.le
      · exact ((hiff α hmem.1).mp hmem.2).le⟩
  refine le_antisymm ?_ (le_csInf ⟨1, mem_insert _ _⟩ fun α hα ↦ ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set α₀ := min (p + ε) 1
    have hα₀_Icc : α₀ ∈ Icc (0 : ℝ) 1 := ⟨le_min (by linarith [hp.1]) zero_le_one, min_le_right _ _⟩
    have hα₀_mem : α₀ ∈ insert (1 : ℝ) {α ∈ Icc (0 : ℝ) 1 | δ α θ y} :=
      mem_insert_of_mem _ ⟨hα₀_Icc, (hiff α₀ hα₀_Icc).mpr (lt_min (by linarith) hp.2)⟩
    exact (csInf_le hbdd hα₀_mem).trans (min_le_left _ _)
  · rcases mem_insert_iff.mp hα with rfl | hmem
    · exact hp.2.le
    · exact ((hiff α hmem.1).mp hmem.2).le

/-- **Size-to-Calibration Strict Level Bound (Appendix A.1, Eq. (13), lines 923–926)**: if a
monotone test family controls Type I error at every level $\alpha \in [0, 1]$, then for every
$\alpha \in (0, 1)$, $P_\theta^{\mathrm{r}}\{\pi_Y(\theta) < \alpha\} \le \alpha$. -/
theorem testContour_measureReal_lt_le_of_size {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (δ : ℝ → Param → Sample → Prop) (θ : Param)
    [IsFiniteMeasure (P θ)]
    (hsize : ∀ α ∈ Icc (0 : ℝ) 1, (P θ).real {Y : Sample | δ α θ Y} ≤ α)
    (hmono : ∀ α β Y, α ≤ β → δ α θ Y → δ β θ Y)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (P θ).real {Y : Sample | testContour δ Y θ < α} ≤ α := by
  have hsub : {Y : Sample | testContour δ Y θ < α} ⊆ {Y : Sample | δ α θ Y} := by
    intro Y hY
    rw [mem_ofPred_eq, testContour_def] at hY
    have hS_ne : (insert (1 : ℝ) {β ∈ Icc (0 : ℝ) 1 | δ β θ Y}).Nonempty := ⟨1, mem_insert _ _⟩
    have hS_bdd : BddBelow (insert (1 : ℝ) {β ∈ Icc (0 : ℝ) 1 | δ β θ Y}) :=
      ⟨0, fun x hx ↦ by
        rcases mem_insert_iff.mp hx with rfl | hmem
        · exact zero_le_one
        · exact hmem.1.1⟩
    obtain ⟨β, hβ, hβα⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hY
    rcases mem_insert_iff.mp hβ with rfl | hmem
    · exact absurd (hβα.trans hα.2) (lt_irrefl 1)
    · exact hmono β α Y hβα.le hmem.2
  exact (measureReal_mono hsub).trans (hsize α ⟨hα.1.le, hα.2.le⟩)

/-- **Size-to-Strong-Calibration Theorem (Appendix A.1, Eq. (13), lines 923–926)**: if a test
family controls Type I error at every level $\alpha \in [0, 1]$ and satisfies
$\pi_Y(\theta) \le \alpha \implies \delta_\alpha^\theta(Y)$ for $\alpha \in [0, 1)$, then
`testContour δ` is strongly calibrated. -/
theorem isStronglyCalibratedContour_testContour_of_size {Sample Param : Type*}
    [MeasurableSpace Sample] (P : Param → Measure Sample) (δ : ℝ → Param → Sample → Prop)
    [∀ θ, IsProbabilityMeasure (P θ)]
    (hsize : ∀ θ : Param, ∀ α ∈ Icc (0 : ℝ) 1, (P θ).real {Y : Sample | δ α θ Y} ≤ α)
    (hclosed : ∀ Y θ, ∀ α ∈ Ico (0 : ℝ) 1, testContour δ Y θ ≤ α → δ α θ Y) :
    IsStronglyCalibratedContour P (testContour δ) := by
  refine isStronglyCalibratedContour_iff.mpr
    ⟨fun y ↦ isBoundedContour_testContour δ y, fun α hα θ ↦ ?_⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · exact measureReal_le_one
  · have hsub : {Y : Sample | testContour δ Y θ ≤ α} ⊆ {Y : Sample | δ α θ Y} :=
      fun Y hY ↦ hclosed Y θ α ⟨hα.1, hα_lt⟩ hY
    exact (measureReal_mono hsub).trans (hsize θ α hα)

/-- **Possibility Contour Property of the Test-Based Contour (Appendix A.1, lines 937–938)**:
if for data $y$ there exists $\theta_0$ whose hypothesis $H_{\theta_0}$ is never rejected at any
level $\alpha \in [0, 1)$, then $\pi_y(\theta_0) = 1$ and $\pi_y$ is a
`ProbabilityTheory.IsPossibilityContour`. -/
theorem isPossibilityContour_testContour_of_unrejected_lt_one {Sample Param : Type*}
    (δ : ℝ → Param → Sample → Prop) (y : Sample) {θ₀ : Param}
    (hunrej : ∀ α ∈ Ico (0 : ℝ) 1, ¬ δ α θ₀ y) :
    IsPossibilityContour (testContour δ y) :=
  (isBoundedContour_testContour δ y).isPossibilityContour_of_eq_one
    (testContour_eq_one_of_forall_not δ y θ₀ hunrej)

/-- **Possibility Contour Property of the Test-Based Contour (Appendix A.1, line 937)**:
if for data $y$ there exists $\theta_0$ whose hypothesis $H_{\theta_0}$ is never rejected at any
level $\alpha \in [0, 1]$ ($\delta_\alpha^{\theta_0}(y) = 0$ for all $\alpha \in [0, 1]$), then
$\pi_y(\theta_0) = 1$ and $\pi_y$ is a `ProbabilityTheory.IsPossibilityContour`. -/
theorem isPossibilityContour_testContour_of_unrejected {Sample Param : Type*}
    (δ : ℝ → Param → Sample → Prop) (y : Sample) {θ₀ : Param}
    (hunrej : ∀ α ∈ Icc (0 : ℝ) 1, ¬ δ α θ₀ y) :
    IsPossibilityContour (testContour δ y) :=
  isPossibilityContour_testContour_of_unrejected_lt_one δ y
    fun α hα ↦ hunrej α ⟨hα.1, hα.2.le⟩

/-- **Appendix A.2 Agreement Theorem (lines 944–950)**: when the test family rejects
$H_\theta = \{\theta\}$ at level $\alpha \in [0, 1]$ if and only if
$\pi_y(\theta) \le \alpha$ for the likelihood-driven contour $\pi_y(\theta)$, the
test-based contour agrees identically with `likelihoodContour`. -/
theorem testContour_eq_likelihoodContour {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample) (L : Sample → Param → ℝ) (θhat : Sample → Param)
    (δ : ℝ → Param → Sample → Prop) (y : Sample) (θ : Param) [IsProbabilityMeasure (P θ)]
    (hiff : ∀ α ∈ Icc (0 : ℝ) 1, δ α θ y ↔ likelihoodContour P L θhat y θ ≤ α) :
    testContour δ y θ = likelihoodContour P L θhat y θ := by
  refine testContour_eq_of_iff_le δ y θ ?_ hiff
  rw [likelihoodContour_eq_scoreContour]
  exact ⟨scoreContour_nonneg P (relativeLikelihood L θhat) y θ,
    scoreContour_le_one P (relativeLikelihood L θhat) y θ⟩

/-- Explicit likelihood-ratio test form of Appendix A.2 (lines 945–950): when
$\delta_\alpha^\theta(y) = 1\{R(y, \theta) \le c_\alpha(\theta)\}$ and the critical values
$c_\alpha(\theta)$ satisfy $R(y, \theta) \le c_\alpha(\theta) \iff \pi_y(\theta) \le \alpha$
for all $\alpha \in [0, 1]$, the test-based contour recovers `likelihoodContour`. -/
theorem testContour_likelihoodRatio_eq_likelihoodContour {Sample Param : Type*}
    [MeasurableSpace Sample] (P : Param → Measure Sample)
    (L : Sample → Param → ℝ) (θhat : Sample → Param) (c : ℝ → Param → ℝ)
    (y : Sample) (θ : Param) [IsProbabilityMeasure (P θ)]
    (hcrit : ∀ α ∈ Icc (0 : ℝ) 1,
      relativeLikelihood L θhat y θ ≤ c α θ ↔ likelihoodContour P L θhat y θ ≤ α) :
    testContour (fun α ϑ Y ↦ relativeLikelihood L θhat Y ϑ ≤ c α ϑ) y θ =
      likelihoodContour P L θhat y θ :=
  testContour_eq_likelihoodContour P L θhat
    (fun α ϑ Y ↦ relativeLikelihood L θhat Y ϑ ≤ c α ϑ) y θ hcrit

/-- **Appendix A.3 Mayo Simplification (Eq. (12), lines 956–962)**:
when a family of tests of left-sided hypotheses $H_\theta = (-\infty, \theta]$ rejects at
level $\alpha \in [0, 1]$ if and only if $\pval_y^{\le}(\theta) \le \alpha$, the test-based IM
contour equals the left-sided p-value function $\pval_y^{\le}(\theta)$. -/
theorem testContour_eq_pvalLeft {Sample Param : Type*} [MeasurableSpace Sample]
    (P : Param → Measure Sample)
    (S : Sample → Param → ℝ) (δ : ℝ → Param → Sample → Prop) (y : Sample) (θ : Param)
    [IsProbabilityMeasure (P θ)]
    (hiff : ∀ α ∈ Icc (0 : ℝ) 1, δ α θ y ↔ pvalLeft P S y θ ≤ α) :
    testContour δ y θ = pvalLeft P S y θ :=
  testContour_eq_of_iff_le δ y θ (pvalLeft_mem_Icc P S y θ) hiff

/-- Location-shift family of one-sided tests $\delta_\alpha^\theta(y) = 1\{S(y, 0) > \theta +
s_\alpha\}$ for $H_\theta = (-\infty, \theta]$ (with $\alpha = 1$ always rejecting and
$\alpha = 0$ never rejecting; Appendix A.3, Eq. (12), lines 958–960). -/
def locationShiftTest {Sample : Type*} (S : Sample → ℝ → ℝ) (s : ℝ → ℝ)
    (α θ : ℝ) (y : Sample) : Prop :=
  α = 1 ∨ (α ∈ Ioo (0 : ℝ) 1 ∧ θ + s α < S y 0)

/-- Definitional unfolding of `locationShiftTest`. -/
lemma locationShiftTest_def {Sample : Type*} (S : Sample → ℝ → ℝ) (s : ℝ → ℝ)
    (α θ : ℝ) (y : Sample) :
    locationShiftTest S s α θ y = (α = 1 ∨ (α ∈ Ioo (0 : ℝ) 1 ∧ θ + s α < S y 0)) := by rfl

/-- Characterization of `locationShiftTest`. -/
@[simp] lemma locationShiftTest_iff {Sample : Type*} {S : Sample → ℝ → ℝ} {s : ℝ → ℝ}
    {α θ : ℝ} {y : Sample} :
    locationShiftTest S s α θ y ↔ α = 1 ∨ (α ∈ Ioo (0 : ℝ) 1 ∧ θ + s α < S y 0) := by rfl

/-- **Explicit Location-Shift Derivation of Eq. (12) (Appendix A.3,
lines 958–962)**: for a location-shift test statistic $S(Y, \theta) = S(Y, 0) - \theta$ whose
null distribution under $P_\theta$ has continuous strictly increasing CDF $F : \mathbb{R} \to
(0, 1)$ with $(1 - \alpha)$-quantiles $s_\alpha$ ($F(s_\alpha) = 1 - \alpha$ for
$\alpha \in (0, 1)$), the location-shift test contour equals $\pval_y^{\le}(\theta)$. -/
theorem location_shift_testContour_eq_pvalLeft {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) (S : Sample → ℝ → ℝ) (F s : ℝ → ℝ) (y : Sample) (θ : ℝ)
    (hshift : ∀ Y : Sample, ∀ ϑ : ℝ, S Y ϑ = S Y 0 - ϑ)
    (hF_range : ∀ t : ℝ, F t ∈ Ioo (0 : ℝ) 1)
    (hF_mono : StrictMono F)
    (htail : ∀ t : ℝ, (P θ).real {Y : Sample | t ≤ S Y θ} = 1 - F t)
    (hquant : ∀ α ∈ Ioo (0 : ℝ) 1, F (s α) = 1 - α) :
    testContour (locationShiftTest S s) y θ = pvalLeft P S y θ := by
  have hpval : pvalLeft P S y θ = 1 - F (S y 0 - θ) := by
    rw [pvalLeft_def, htail (S y θ), hshift y θ]
  have hpval_mem : pvalLeft P S y θ ∈ Ico (0 : ℝ) 1 := by
    rw [hpval]
    have hF := hF_range (S y 0 - θ)
    exact ⟨by linarith [hF.2], by linarith [hF.1]⟩
  refine testContour_eq_of_iff_lt (locationShiftTest S s) y θ hpval_mem fun α hα ↦ ?_
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp [hpval_mem.1]
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · simp [hpval_mem.2]
    · have hα_ioo : α ∈ Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
      rw [locationShiftTest_iff, hpval]
      constructor
      · rintro (rfl | ⟨-, hgt⟩)
        · exact (lt_irrefl 1 hα1).elim
        · have hFlt : F (s α) < F (S y 0 - θ) := hF_mono (by linarith)
          rw [hquant α hα_ioo] at hFlt
          linarith
      · intro hlt
        right
        refine ⟨hα_ioo, ?_⟩
        have hFlt : F (s α) < F (S y 0 - θ) := by rw [hquant α hα_ioo]; linarith
        linarith [hF_mono.lt_iff_lt.mp hFlt]

end TestBasedIM

section IMVersusSeverity

/-- **Left-Sided Monotone Contour Upper Possibility on $(-\infty, \theta]$ (Section 4.3,
line 562)**: for any monotone increasing bounded contour $\pi : \mathbb{R} \to [0, 1]$,
$\overline{\Pi}_y(\{\Theta \le \theta\}) = \pi(\theta)$. -/
theorem imUpperPossibility_Iic_of_monotone {π : ℝ → ℝ}
    (hmono : Monotone π) (hbdd : IsBoundedContour π) (θ : ℝ) :
    imUpperPossibility π (Iic θ) = π θ := by
  rw [imUpperPossibility_def, possibilityMeasure_apply]
  exact le_antisymm
    (csSup_le ⟨π θ, θ, le_rfl, rfl⟩ <| by rintro _ ⟨ϑ, hϑ, rfl⟩; exact hmono hϑ)
    (le_csSup (hbdd.bddAbove_image (Iic θ)) ⟨θ, le_rfl, rfl⟩)

/-- **Left-Sided Monotone Contour Upper Possibility on $(\theta, \infty)$ (Section 4.3,
line 562)**: for any monotone increasing bounded contour $\pi : \mathbb{R} \to [0, 1]$ with
$\sup_{\vartheta \in \mathbb{R}} \pi(\vartheta) = 1$,
$\overline{\Pi}_y(\{\Theta > \theta\}) = 1$. -/
theorem imUpperPossibility_Ioi_of_monotone {π : ℝ → ℝ}
    (hmono : Monotone π) (hbdd : IsBoundedContour π) (hsup : sSup (range π) = 1) (θ : ℝ) :
    imUpperPossibility π (Ioi θ) = 1 := by
  rw [imUpperPossibility_def]
  refine le_antisymm (possibilityMeasure_le_one hbdd.le_one (Ioi θ)) ?_
  rw [← hsup]
  refine csSup_le (range_nonempty π) <| by
    rintro _ ⟨ϑ, rfl⟩
    rcases le_or_gt ϑ θ with hle | hgt
    · exact (hmono (hle.trans (lt_add_one θ).le)).trans
        (hbdd.le_possibilityMeasure (θ := θ + 1) (lt_add_one θ))
    · exact hbdd.le_possibilityMeasure (θ := ϑ) hgt

/-- **Left-Sided Monotone Contour Lower Possibility on $(-\infty, \theta]$ (Section 4.3,
line 564)**: $\underline{\Pi}_y(\{\Theta \le \theta\}) = 0$. -/
theorem imLowerPossibility_Iic_of_monotone {π : ℝ → ℝ}
    (hmono : Monotone π) (hbdd : IsBoundedContour π) (hsup : sSup (range π) = 1) (θ : ℝ) :
    imLowerPossibility π (Iic θ) = 0 := by
  rw [imLowerPossibility_eq_one_sub, compl_Iic,
    imUpperPossibility_Ioi_of_monotone hmono hbdd hsup θ, sub_self]

/-- **Left-Sided Monotone Contour Lower Possibility on $(\theta, \infty)$ (Section 4.3,
line 564)**: $\underline{\Pi}_y(\{\Theta > \theta\}) = 1 - \pi(\theta)$. -/
theorem imLowerPossibility_Ioi_of_monotone {π : ℝ → ℝ}
    (hmono : Monotone π) (hbdd : IsBoundedContour π) (θ : ℝ) :
    imLowerPossibility π (Ioi θ) = 1 - π θ := by
  rw [imLowerPossibility_eq_one_sub, compl_Ioi,
    imUpperPossibility_Iic_of_monotone hmono hbdd θ]

/-- **Case 1 Exact Agreement between Mayo's Severity and IM Lower Possibility (Section 4.3,
line 570)**: when probing subsets $\{\Theta > \theta\}$ of the alternative,
$$\sev_y(\{\Theta > \theta\}) = 1 - \pval_y^{\le}(\theta) =
\underline{\Pi}_y(\{\Theta > \theta\}).$$ -/
theorem im_vs_severity_case1 {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ)
    (hmeas : ∀ ϑ ∈ Iic θ, MeasurableSet {Y : Sample | S y θ ≤ S Y θ})
    (hstoch : ∀ ϑ ∈ Iic θ, (P ϑ).real {Y : Sample | S y θ ≤ S Y θ} ≤ pvalLeft P S y θ)
    (hmono : Monotone (pvalLeft P S y)) :
    mayoSeverityGt P S y θ = imLowerPossibility (pvalLeft P S y) (Ioi θ) := by
  rw [mayoSeverityGt_eq_one_sub_pvalLeft P S y θ hmeas hstoch,
    imLowerPossibility_Ioi_of_monotone hmono (isBoundedContour_pvalLeft P S y) θ]

/-- **Case 2 Divergence and Dominance (Section 4.3, line 575)**: when probing supersets
$\{\Theta \le \theta\}$ of the null, the left-sided test IM assigns zero support
$\underline{\Pi}_y(\{\Theta \le \theta\}) = 0 \le \sev_y(\{\Theta \le \theta\})$. -/
theorem im_vs_severity_case2 {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ)
    (hmono : Monotone (pvalLeft P S y))
    (hsup : sSup (range (pvalLeft P S y)) = 1) :
    imLowerPossibility (pvalLeft P S y) (Iic θ) = 0 ∧
      0 ≤ mayoSeverityLe P S y θ :=
  ⟨imLowerPossibility_Iic_of_monotone hmono (isBoundedContour_pvalLeft P S y) hsup θ,
    mayoSeverityLe_nonneg P S y θ⟩

/-- **Strict Dominance in Case 2 (Section 4.3, line 575)**: whenever $\pval_y^{\ge}(\theta) < 1$
and $\sev_y(\{\Theta \le \theta\}) = 1 - \pval_y^{\ge}(\theta)$, Mayo's severity strictly
exceeds the IM lower possibility:
$$\sev_y(\{\Theta \le \theta\}) = 1 - \pval_y^{\ge}(\theta) > 0 =
\underline{\Pi}_y(\{\Theta \le \theta\}).$$ -/
theorem im_vs_severity_case2_strict {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (y : Sample) (θ : ℝ)
    (hmono : Monotone (pvalLeft P S y))
    (hsup : sSup (range (pvalLeft P S y)) = 1)
    (hmeas : ∀ ϑ ∈ Ioi θ, MeasurableSet {Y : Sample | S Y θ ≤ S y θ})
    (hstoch : ∀ ϑ ∈ Ioi θ, (P ϑ).real {Y : Sample | S Y θ ≤ S y θ} ≤ pvalRight P S y θ)
    (htend : Tendsto (fun ϑ ↦ (P ϑ).real {Y : Sample | S Y θ ≤ S y θ})
      (nhdsWithin θ (Ioi θ)) (nhds (pvalRight P S y θ)))
    (hpval : pvalRight P S y θ < 1) :
    imLowerPossibility (pvalLeft P S y) (Iic θ) = 0 ∧
      0 < mayoSeverityLe P S y θ := by
  refine ⟨imLowerPossibility_Iic_of_monotone hmono (isBoundedContour_pvalLeft P S y) hsup θ, ?_⟩
  rw [mayoSeverityLe_eq_one_sub_pvalRight P S y θ hmeas hstoch htend]
  linarith

/-- **Necessity of Zero Support on Supersets of $H_0$ under Uniform Probing Control
(Section 4.3, lines 580–586)**: if a data-dependent support functional $\mathrm{supp}(Y, H)$
controls the uniform false-assertion probing error rate at level $\alpha \in [0, 1]$ across all
$\vartheta \in \mathbb{R}$, then on any event $E$ of $P_\vartheta$-probability strictly greater
than $\alpha$ (for any $\vartheta > \theta$), $\mathrm{supp}$ cannot assign support at least
$1 - \alpha$ to the superset $\{\Theta \le \theta\}$ uniformly on $E$. -/
theorem uniform_probing_forbids_superset_support {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (supp : Sample → Set ℝ → ℝ)
    (hvalid : ∀ ϑ : ℝ, ∀ α ∈ Icc (0 : ℝ) 1,
      (P ϑ).real (⋃ (H : Set ℝ) (_ : ϑ ∉ H), {Y : Sample | 1 - α ≤ supp Y H}) ≤ α)
    {θ ϑ α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hθϑ : θ < ϑ)
    {E : Set Sample} (hE_prob : α < (P ϑ).real E) :
    ¬ ∀ Y ∈ E, 1 - α ≤ supp Y (Iic θ) := by
  intro hsupp
  have hsub : E ⊆ ⋃ (H : Set ℝ) (_ : ϑ ∉ H), {Y : Sample | 1 - α ≤ supp Y H} :=
    fun Y hY ↦ mem_iUnion.mpr ⟨Iic θ, mem_iUnion.mpr ⟨not_le.mpr hθϑ, hsupp Y hY⟩⟩
  have hle : (P ϑ).real E ≤ α :=
    (measureReal_mono hsub (measure_ne_top (P ϑ) _)).trans (hvalid ϑ α hα)
  linarith

/-- **Non-Rejection Event Form of `uniform_probing_forbids_superset_support` (Section 4.3,
lines 580–586)**: under uniform probing error control, whenever $\vartheta > \theta$ makes the
non-rejection event $E_{\theta_0} = \{Y \mid \alpha_0 < \pval_Y^{\le}(\theta_0)\}$ have
$P_\vartheta$-probability strictly exceeding $\alpha$, no probing scheme can assign support
at least $1 - \alpha$ to $\{\Theta \le \theta\}$ across all $Y \in E_{\theta_0}$. -/
theorem uniform_probing_forbids_superset_support_on_nonrejected {Sample : Type*}
    [MeasurableSpace Sample] (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (supp : Sample → Set ℝ → ℝ)
    (hvalid : ∀ ϑ : ℝ, ∀ α ∈ Icc (0 : ℝ) 1,
      (P ϑ).real (⋃ (H : Set ℝ) (_ : ϑ ∉ H), {Y : Sample | 1 - α ≤ supp Y H}) ≤ α)
    {θ₀ θ ϑ α₀ α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hθϑ : θ < ϑ)
    (hE_prob : α < (P ϑ).real {Y : Sample | α₀ < pvalLeft P S Y θ₀}) :
    ¬ ∀ Y : Sample, α₀ < pvalLeft P S Y θ₀ → 1 - α ≤ supp Y (Iic θ) :=
  uniform_probing_forbids_superset_support P supp hvalid hα hθϑ hE_prob

/-- **Test-Based IM Achieves Uniform Probing Control and Zero Superset Support (Section 4.3,
lines 580–588)**: when $Y \mapsto S(Y, \theta)$ is $P_\theta$-a.e. measurable, the test-based
IM lower possibility $H \mapsto \underline{\Pi}_Y(H)$ derived from $\pval_Y^{\le}$ satisfies
uniform false-assertion probing validity at every level $\alpha \in [0, 1]$ and assigns zero
support to every superset $\{\Theta \le \theta\}$ whenever $\theta \mapsto \pval_y^{\le}(\theta)$
is monotone increasing with supremum $1$. -/
theorem testIM_uniform_probing_and_zero_superset_support {Sample : Type*} [MeasurableSpace Sample]
    (P : ℝ → Measure Sample) [∀ ϑ, IsProbabilityMeasure (P ϑ)]
    (S : Sample → ℝ → ℝ) (hS : ∀ ϑ : ℝ, AEMeasurable (fun Y ↦ S Y ϑ) (P ϑ)) :
    (∀ ϑ : ℝ, ∀ α ∈ Icc (0 : ℝ) 1,
      (P ϑ).real (⋃ (H : Set ℝ) (_ : ϑ ∉ H),
        {Y : Sample | 1 - α ≤ imLowerPossibility (pvalLeft P S Y) H}) ≤ α) ∧
      (∀ y : Sample, Monotone (pvalLeft P S y) → sSup (range (pvalLeft P S y)) = 1 →
        ∀ θ : ℝ, imLowerPossibility (pvalLeft P S y) (Iic θ) = 0) := by
  have hcal := isStronglyCalibratedContour_pvalLeft P S hS
  refine ⟨fun ϑ α hα ↦ ?_, fun y hmono hsup θ ↦
    imLowerPossibility_Iic_of_monotone hmono (isBoundedContour_pvalLeft P S y) hsup θ⟩
  have hsub : (⋃ (H : Set ℝ) (_ : ϑ ∉ H),
      {Y : Sample | 1 - α ≤ imLowerPossibility (pvalLeft P S Y) H}) ⊆
      {Y : Sample | pvalLeft P S Y ϑ ≤ α} := by
    intro Y hY
    obtain ⟨H, hY⟩ := mem_iUnion.mp hY
    obtain ⟨hϑ, hlo⟩ := mem_iUnion.mp hY
    rw [mem_ofPred_eq, imLowerPossibility_def] at hlo
    exact ((isBoundedContour_pvalLeft P S Y).one_sub_le_conjugate_iff H hα.1).mp hlo ϑ hϑ
  exact (measureReal_mono hsub).trans (hcal.measureReal_le hα ϑ)

end IMVersusSeverity

end Papers.arxiv_2304_05740
