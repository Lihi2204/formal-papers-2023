module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luai Al-Labadi, Ayman Alzaatreh, Michael
   Evans, "How to Measure Evidence and Its Strength: Bayes Factors or Relative Belief Ratios?",
   arXiv:2301.08994, https://arxiv.org/abs/2301.08994v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.ConditionalProbability

/-!
# Foundations of Statistical Evidence: Bayes Factors and Relative Belief Ratios

This module formalizes the foundational definitions, characterizations, algebraic identities,
monotonicity properties, and calibration counterexamples from `arXiv:2301.08994` (Luai Al-Labadi,
Ayman Alzaatreh, and Michael Evans, *How to Measure Statistical Evidence and Its Strength: Bayes
Factors or Relative Belief Ratios?*) under standard Lean axioms on `MeasureTheory.Measure` and
`ProbabilityTheory.Kernel` carriers.

## Main declarations

- **Principle of evidence**:
  - `Papers.arxiv_2301_08994.hasEvidenceInFavor`, `hasEvidenceAgainst`,
    `hasNoEvidenceEitherWay`: comparisons between posterior and prior event probabilities, with
    Markov-kernel specializations (`kernelHasEvidenceInFavor`, `kernelHasEvidenceAgainst`,
    `kernelHasNoEvidenceEitherWay`) and conditional-probability specializations
    (`condHasEvidenceInFavor`, `condHasEvidenceAgainst`, `condHasNoEvidenceEitherWay`).
- **Bayes factors and relative belief ratios**:
  - `Papers.arxiv_2301_08994.bayesFactor`, `bayesFactorENNReal`, `kernelBayesFactor`,
    `condBayesFactor`: ratio of posterior odds to prior odds in `ℝ` and in `ℝ≥0∞` (capturing the
    full `[0, ∞]` range including certainty `post A = 1`).
  - `Papers.arxiv_2301_08994.relativeBeliefRatio`, `relativeBeliefRatioENNReal`,
    `kernelRelativeBeliefRatio`, `condRelativeBeliefRatio`, `condRelativeBeliefRatio_comm`,
    `condRelativeBeliefRatio_eq_one_iff_indepSet`: ratio of posterior to prior probability,
    symmetry, and statistical-independence characterization.
- **Valid measures of evidence and discrete prior predictive formulas**:
  - `Papers.arxiv_2301_08994.hasEvidenceInFavor_iff_one_lt_bayesFactor`,
    `hasEvidenceInFavor_iff_one_lt_bayesFactorENNReal`,
    `hasEvidenceInFavor_iff_one_lt_relativeBeliefRatio`: trichotomy characterizations of the
    principle of evidence.
  - `Papers.arxiv_2301_08994.isValidEvidenceMeasure`, `beliefDifference`, `logBayesFactor`,
    `logRelativeBeliefRatio`, `isValidEvidenceMeasure_comp_strictMonoOn`: valid evidence measures
    with cut-offs and preservation under strictly increasing transformations.
  - `Papers.arxiv_2301_08994.discreteMeasure`, `discretePredictive`, `discreteCondPredictive`,
    `discretePosterior`, `bayesFactor_discretePosterior_eq_div`,
    `relativeBeliefRatio_discretePosterior_eq_div`: counting-measure prior predictive identities.
- **Simplicity, domination, and non-invertibility**:
  - `Papers.arxiv_2301_08994.bayesFactor_eq_div_relativeBeliefRatio`,
    `bayesFactorENNReal_eq_div_relativeBeliefRatioENNReal`: Bayes factor as the ratio of
    complementary relative belief ratios.
  - `Papers.arxiv_2301_08994.one_lt_relativeBeliefRatio_iff_compl_lt_one`,
    `relativeBeliefRatio_lt_bayesFactor_of_hasEvidenceInFavor`,
    `bayesFactor_le_relativeBeliefRatio_of_hasEvidenceAgainst`,
    `exists_bool_same_bayesFactor_ne_relativeBeliefRatio`: complementary evidence equivalence,
    domination inequalities, and non-invertibility.
- **Incoherence / non-monotonicity and Prosecutor's Fallacy**:
  - `Papers.arxiv_2301_08994.condRelativeBeliefRatio_lt_iff_sdiff_lt`,
    `condRelativeBeliefRatio_subset_decomp`,
    `condRelativeBeliefRatio_lt_one_iff_of_one_lt`, `incoherenceExampleMeasure`: subpopulation
    evidence reversals and concrete `Fin 4` probability-space witness.
  - `Papers.arxiv_2301_08994.prosecutorUniformMeasure`,
    `condRelativeBeliefRatio_prosecutorUniformMeasure`,
    `condBayesFactor_prosecutorUniformMeasure`,
    `prosecutor_jeffreys_decisive_hundred_thousand`, `prosecutor_jeffreys_million`,
    `exists_prosecutor_bayesFactor_gt_of_fixed_posterior`,
    `exists_prosecutor_same_bayesFactor_lt_posterior`: Prosecutor's Fallacy closed forms and
    refutation of universal Bayes factor strength scales.

## Source correspondence

- Section 1 (Principle of Evidence, Bayes factor, relative belief ratio, valid measures of
  evidence, Proposition 1, discrete predictive formulas and ):
  `hasEvidenceInFavor`, `bayesFactor`, `bayesFactorENNReal`, `relativeBeliefRatio`,
  `condRelativeBeliefRatio_eq_one_iff_indepSet`, `hasEvidenceInFavor_iff_one_lt_bayesFactor`,
  `hasEvidenceInFavor_iff_one_lt_bayesFactorENNReal`, `isValidEvidenceMeasure`,
  `bayesFactor_discretePosterior_eq_div`, `relativeBeliefRatio_discretePosterior_eq_div`.
- Section 2.1 (Simplicity, Proposition 2, complementary evidence, domination, non-invertibility):
  `bayesFactor_eq_div_relativeBeliefRatio`, `one_lt_relativeBeliefRatio_iff_compl_lt_one`,
  `relativeBeliefRatio_lt_bayesFactor_of_hasEvidenceInFavor`,
  `exists_bool_same_bayesFactor_ne_relativeBeliefRatio`.
- Section 3.1 (Incoherence, Proposition 10, Example 3.1.1, Proposition 11 and ;
  note that the compiled text of Proposition 11 writes "Under the conditions of Proposition 12" as
  a harmless cross-reference typo for the hypotheses of Proposition 10):
  `condRelativeBeliefRatio_lt_iff_sdiff_lt`, `condRelativeBeliefRatio_subset_decomp`,
  `condRelativeBeliefRatio_lt_one_iff_of_one_lt`, `incoherenceExampleMeasure`.
- Section 3.2 (Example 3.2.1, Prosecutor's Fallacy and Jeffreys' Table ):
  `prosecutorUniformMeasure`, `condRelativeBeliefRatio_prosecutorUniformMeasure`,
  `condBayesFactor_prosecutorUniformMeasure`, `prosecutor_jeffreys_decisive_hundred_thousand`,
  `prosecutor_jeffreys_million`, `exists_prosecutor_bayesFactor_gt_of_fixed_posterior`,
  `exists_prosecutor_same_bayesFactor_lt_posterior`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2301_08994

/-! ### Principle of Evidence -/

section PrincipleOfEvidence

variable {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- Statistical evidence in favor of `A`: posterior probability strictly exceeds prior probability.
-/
def hasEvidenceInFavor (prior post : Measure Θ) (A : Set Θ) : Prop := prior.real A < post.real A

/-- Statistical evidence against `A`: posterior probability is strictly less than prior
probability. -/
def hasEvidenceAgainst (prior post : Measure Θ) (A : Set Θ) : Prop := post.real A < prior.real A

/-- No statistical evidence either way for `A`: posterior and prior probabilities coincide. -/
def hasNoEvidenceEitherWay (prior post : Measure Θ) (A : Set Θ) : Prop :=
  post.real A = prior.real A

theorem hasEvidenceInFavor_def (prior post : Measure Θ) (A : Set Θ) :
    hasEvidenceInFavor prior post A ↔ prior.real A < post.real A := by rfl

theorem hasEvidenceAgainst_def (prior post : Measure Θ) (A : Set Θ) :
    hasEvidenceAgainst prior post A ↔ post.real A < prior.real A := by rfl

theorem hasNoEvidenceEitherWay_def (prior post : Measure Θ) (A : Set Θ) :
    hasNoEvidenceEitherWay prior post A ↔ post.real A = prior.real A := by rfl

@[simp, grind =]
theorem hasEvidenceInFavor_iff {prior post : Measure Θ} {A : Set Θ} :
    hasEvidenceInFavor prior post A ↔ prior.real A < post.real A := by rfl

@[simp, grind =]
theorem hasEvidenceAgainst_iff {prior post : Measure Θ} {A : Set Θ} :
    hasEvidenceAgainst prior post A ↔ post.real A < prior.real A := by rfl

@[simp, grind =]
theorem hasNoEvidenceEitherWay_iff {prior post : Measure Θ} {A : Set Θ} :
    hasNoEvidenceEitherWay prior post A ↔ post.real A = prior.real A := by rfl

/-- Trichotomy of the principle of evidence for any prior, posterior, and event. -/
theorem hasEvidence_trichotomy (prior post : Measure Θ) (A : Set Θ) :
    hasEvidenceInFavor prior post A ∨ hasNoEvidenceEitherWay prior post A ∨
      hasEvidenceAgainst prior post A := by
  simp only [hasEvidenceInFavor_iff, hasNoEvidenceEitherWay_iff, hasEvidenceAgainst_iff]
  rcases lt_trichotomy (prior.real A) (post.real A) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h)

/-- For probability measures and measurable `A`, evidence in favor of `Aᶜ` is equivalent to
evidence against `A`. -/
theorem hasEvidenceInFavor_compl_iff {prior post : Measure Θ} [IsProbabilityMeasure prior]
    [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A) :
    hasEvidenceInFavor prior post Aᶜ ↔ hasEvidenceAgainst prior post A := by
  simp only [hasEvidenceInFavor_iff, hasEvidenceAgainst_iff, probReal_compl_eq_one_sub hA]
  constructor <;> intro h <;> linarith

/-- For probability measures and measurable `A`, evidence against `Aᶜ` is equivalent to evidence in
favor of `A`. -/
theorem hasEvidenceAgainst_compl_iff {prior post : Measure Θ} [IsProbabilityMeasure prior]
    [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A) :
    hasEvidenceAgainst prior post Aᶜ ↔ hasEvidenceInFavor prior post A := by
  simp only [hasEvidenceInFavor_iff, hasEvidenceAgainst_iff, probReal_compl_eq_one_sub hA]
  constructor <;> intro h <;> linarith

/-- For probability measures and measurable `A`, no evidence either way for `Aᶜ` is equivalent to
no evidence either way for `A`. -/
theorem hasNoEvidenceEitherWay_compl_iff {prior post : Measure Θ} [IsProbabilityMeasure prior]
    [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A) :
    hasNoEvidenceEitherWay prior post Aᶜ ↔ hasNoEvidenceEitherWay prior post A := by
  simp only [hasNoEvidenceEitherWay_iff, probReal_compl_eq_one_sub hA]
  constructor <;> intro h <;> linarith

/-- Evidence in favor of `A` after observing `x` under sampling kernel `κ` and prior `prior`. -/
def kernelHasEvidenceInFavor (κ : Kernel Θ 𝒳) (prior : Measure Θ) [IsFiniteMeasure prior]
    [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ) (x : 𝒳) : Prop :=
  hasEvidenceInFavor prior ((κ†prior) x) A

/-- Evidence against `A` after observing `x` under sampling kernel `κ` and prior `prior`. -/
def kernelHasEvidenceAgainst (κ : Kernel Θ 𝒳) (prior : Measure Θ) [IsFiniteMeasure prior]
    [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ) (x : 𝒳) : Prop :=
  hasEvidenceAgainst prior ((κ†prior) x) A

/-- No evidence either way for `A` after observing `x` under sampling kernel `κ` and prior `prior`.
-/
def kernelHasNoEvidenceEitherWay (κ : Kernel Θ 𝒳) (prior : Measure Θ) [IsFiniteMeasure prior]
    [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ) (x : 𝒳) : Prop :=
  hasNoEvidenceEitherWay prior ((κ†prior) x) A

theorem kernelHasEvidenceInFavor_def (κ : Kernel Θ 𝒳) (prior : Measure Θ) [IsFiniteMeasure prior]
    [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ) (x : 𝒳) :
    kernelHasEvidenceInFavor κ prior A x ↔ prior.real A < ((κ†prior) x).real A := by rfl

theorem kernelHasEvidenceAgainst_def (κ : Kernel Θ 𝒳) (prior : Measure Θ) [IsFiniteMeasure prior]
    [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ) (x : 𝒳) :
    kernelHasEvidenceAgainst κ prior A x ↔ ((κ†prior) x).real A < prior.real A := by rfl

theorem kernelHasNoEvidenceEitherWay_def (κ : Kernel Θ 𝒳) (prior : Measure Θ)
    [IsFiniteMeasure prior] [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ)
    (x : 𝒳) :
    kernelHasNoEvidenceEitherWay κ prior A x ↔ ((κ†prior) x).real A = prior.real A := by rfl

@[simp, grind =]
theorem kernelHasEvidenceInFavor_iff (κ : Kernel Θ 𝒳) (prior : Measure Θ) [IsFiniteMeasure prior]
    [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ) (x : 𝒳) :
    kernelHasEvidenceInFavor κ prior A x ↔ prior.real A < ((κ†prior) x).real A := by rfl

@[simp, grind =]
theorem kernelHasEvidenceAgainst_iff (κ : Kernel Θ 𝒳) (prior : Measure Θ) [IsFiniteMeasure prior]
    [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ) (x : 𝒳) :
    kernelHasEvidenceAgainst κ prior A x ↔ ((κ†prior) x).real A < prior.real A := by rfl

@[simp, grind =]
theorem kernelHasNoEvidenceEitherWay_iff (κ : Kernel Θ 𝒳) (prior : Measure Θ)
    [IsFiniteMeasure prior] [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ)
    (x : 𝒳) :
    kernelHasNoEvidenceEitherWay κ prior A x ↔ ((κ†prior) x).real A = prior.real A := by rfl

/-- Evidence in favor of `A` upon conditioning a measure `P` on an observed event `C`. -/
def condHasEvidenceInFavor (P : Measure Ω) (A C : Set Ω) : Prop := hasEvidenceInFavor P P[|C] A

/-- Evidence against `A` upon conditioning a measure `P` on an observed event `C`. -/
def condHasEvidenceAgainst (P : Measure Ω) (A C : Set Ω) : Prop := hasEvidenceAgainst P P[|C] A

/-- No evidence either way for `A` upon conditioning a measure `P` on an observed event `C`. -/
def condHasNoEvidenceEitherWay (P : Measure Ω) (A C : Set Ω) : Prop :=
  hasNoEvidenceEitherWay P P[|C] A

theorem condHasEvidenceInFavor_def (P : Measure Ω) (A C : Set Ω) :
    condHasEvidenceInFavor P A C ↔ P.real A < P[|C].real A := by rfl

theorem condHasEvidenceAgainst_def (P : Measure Ω) (A C : Set Ω) :
    condHasEvidenceAgainst P A C ↔ P[|C].real A < P.real A := by rfl

theorem condHasNoEvidenceEitherWay_def (P : Measure Ω) (A C : Set Ω) :
    condHasNoEvidenceEitherWay P A C ↔ P[|C].real A = P.real A := by rfl

@[simp, grind =]
theorem condHasEvidenceInFavor_iff {P : Measure Ω} {A C : Set Ω} :
    condHasEvidenceInFavor P A C ↔ P.real A < P[|C].real A := by rfl

@[simp, grind =]
theorem condHasEvidenceAgainst_iff {P : Measure Ω} {A C : Set Ω} :
    condHasEvidenceAgainst P A C ↔ P[|C].real A < P.real A := by rfl

@[simp, grind =]
theorem condHasNoEvidenceEitherWay_iff {P : Measure Ω} {A C : Set Ω} :
    condHasNoEvidenceEitherWay P A C ↔ P[|C].real A = P.real A := by rfl

end PrincipleOfEvidence

/-! ### Bayes Factor and Relative Belief Ratio -/

section Definitions

variable {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- Real-valued Bayes factor `(post.real A / post.real Aᶜ) / (prior.real A / prior.real Aᶜ)` in
favor of `A` (meaningful when `0 < prior.real A`, `0 < prior.real Aᶜ`, and `0 < post.real Aᶜ`). -/
noncomputable def bayesFactor (prior post : Measure Θ) (A : Set Θ) : ℝ :=
  (post.real A / post.real Aᶜ) / (prior.real A / prior.real Aᶜ)

/-- Extended nonnegative real Bayes factor `(post A / post Aᶜ) / (prior A / prior Aᶜ)` in `ℝ≥0∞`,
evaluating to `⊤` when `post A > 0` and `post Aᶜ = 0`. -/
noncomputable def bayesFactorENNReal (prior post : Measure Θ) (A : Set Θ) : ℝ≥0∞ :=
  (post A / post Aᶜ) / (prior A / prior Aᶜ)

/-- Bayes factor in favor of `A` after observing `x` under sampling kernel `κ` and prior `prior`.
-/
noncomputable def kernelBayesFactor (κ : Kernel Θ 𝒳) (prior : Measure Θ) [IsFiniteMeasure prior]
    [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ) (x : 𝒳) : ℝ :=
  bayesFactor prior ((κ†prior) x) A

/-- Conditional Bayes factor in favor of `A` given `C` under measure `P`. -/
noncomputable def condBayesFactor (P : Measure Ω) (A C : Set Ω) : ℝ := bayesFactor P P[|C] A

theorem bayesFactor_def (prior post : Measure Θ) (A : Set Θ) :
    bayesFactor prior post A = (post.real A / post.real Aᶜ) / (prior.real A / prior.real Aᶜ) := by
  rfl

@[simp, grind =]
theorem bayesFactor_apply (prior post : Measure Θ) (A : Set Θ) :
    bayesFactor prior post A = (post.real A / post.real Aᶜ) / (prior.real A / prior.real Aᶜ) := by
  rfl

theorem bayesFactorENNReal_def (prior post : Measure Θ) (A : Set Θ) :
    bayesFactorENNReal prior post A = (post A / post Aᶜ) / (prior A / prior Aᶜ) := by rfl

@[simp, grind =]
theorem bayesFactorENNReal_apply (prior post : Measure Θ) (A : Set Θ) :
    bayesFactorENNReal prior post A = (post A / post Aᶜ) / (prior A / prior Aᶜ) := by rfl

theorem kernelBayesFactor_def (κ : Kernel Θ 𝒳) (prior : Measure Θ) [IsFiniteMeasure prior]
    [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ) (x : 𝒳) :
    kernelBayesFactor κ prior A x = bayesFactor prior ((κ†prior) x) A := by rfl

@[simp, grind =]
theorem kernelBayesFactor_apply (κ : Kernel Θ 𝒳) (prior : Measure Θ) [IsFiniteMeasure prior]
    [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ) (x : 𝒳) :
    kernelBayesFactor κ prior A x =
      (((κ†prior) x).real A / ((κ†prior) x).real Aᶜ) / (prior.real A / prior.real Aᶜ) := by rfl

theorem condBayesFactor_def (P : Measure Ω) (A C : Set Ω) :
    condBayesFactor P A C = bayesFactor P P[|C] A := by rfl

@[simp, grind =]
theorem condBayesFactor_apply (P : Measure Ω) (A C : Set Ω) :
    condBayesFactor P A C = (P[|C].real A / P[|C].real Aᶜ) / (P.real A / P.real Aᶜ) := by rfl

/-- The Bayes factor of `Aᶜ` is the reciprocal of the Bayes factor of `A`. -/
theorem bayesFactor_compl (prior post : Measure Θ) (A : Set Θ) :
    bayesFactor prior post Aᶜ = (bayesFactor prior post A)⁻¹ := by
  simp only [bayesFactor_apply, compl_compl, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Relative belief ratio `post.real A / prior.real A` in favor of `A`. -/
noncomputable def relativeBeliefRatio (prior post : Measure Θ) (A : Set Θ) : ℝ :=
  post.real A / prior.real A

/-- Extended nonnegative real relative belief ratio `post A / prior A` in `ℝ≥0∞`. -/
noncomputable def relativeBeliefRatioENNReal (prior post : Measure Θ) (A : Set Θ) : ℝ≥0∞ :=
  post A / prior A

/-- Relative belief ratio in favor of `A` after observing `x` under sampling kernel `κ` and prior
`prior`. -/
noncomputable def kernelRelativeBeliefRatio (κ : Kernel Θ 𝒳) (prior : Measure Θ)
    [IsFiniteMeasure prior] [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ)
    (x : 𝒳) : ℝ :=
  relativeBeliefRatio prior ((κ†prior) x) A

/-- Conditional relative belief ratio `P[|C].real A / P.real A` of `A` given `C`. -/
noncomputable def condRelativeBeliefRatio (P : Measure Ω) (A C : Set Ω) : ℝ :=
  P[|C].real A / P.real A

theorem relativeBeliefRatio_def (prior post : Measure Θ) (A : Set Θ) :
    relativeBeliefRatio prior post A = post.real A / prior.real A := by rfl

@[simp, grind =]
theorem relativeBeliefRatio_apply (prior post : Measure Θ) (A : Set Θ) :
    relativeBeliefRatio prior post A = post.real A / prior.real A := by rfl

theorem relativeBeliefRatioENNReal_def (prior post : Measure Θ) (A : Set Θ) :
    relativeBeliefRatioENNReal prior post A = post A / prior A := by rfl

@[simp, grind =]
theorem relativeBeliefRatioENNReal_apply (prior post : Measure Θ) (A : Set Θ) :
    relativeBeliefRatioENNReal prior post A = post A / prior A := by rfl

theorem kernelRelativeBeliefRatio_def (κ : Kernel Θ 𝒳) (prior : Measure Θ)
    [IsFiniteMeasure prior] [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ)
    (x : 𝒳) :
    kernelRelativeBeliefRatio κ prior A x = relativeBeliefRatio prior ((κ†prior) x) A := by rfl

@[simp, grind =]
theorem kernelRelativeBeliefRatio_apply (κ : Kernel Θ 𝒳) (prior : Measure Θ)
    [IsFiniteMeasure prior] [IsFiniteKernel κ] [StandardBorelSpace Θ] [Nonempty Θ] (A : Set Θ)
    (x : 𝒳) :
    kernelRelativeBeliefRatio κ prior A x = ((κ†prior) x).real A / prior.real A := by rfl

theorem condRelativeBeliefRatio_def (P : Measure Ω) (A C : Set Ω) :
    condRelativeBeliefRatio P A C = P[|C].real A / P.real A := by rfl

theorem condRelativeBeliefRatio_eq_relativeBeliefRatio (P : Measure Ω) (A C : Set Ω) :
    condRelativeBeliefRatio P A C = relativeBeliefRatio P P[|C] A := by rfl

@[simp, grind =]
theorem condRelativeBeliefRatio_apply (P : Measure Ω) (A C : Set Ω) :
    condRelativeBeliefRatio P A C = P[|C].real A / P.real A := by rfl

/-- On finite measures with finite positive odds, `ENNReal.ofReal` maps `bayesFactor` to
`bayesFactorENNReal`. -/
theorem ofReal_bayesFactor {prior post : Measure Θ} [IsFiniteMeasure prior] [IsFiniteMeasure post]
    {A : Set Θ} (hpA : 0 < prior.real A) (hpAc : 0 < prior.real Aᶜ) (hpostAc : 0 < post.real Aᶜ) :
    ENNReal.ofReal (bayesFactor prior post A) = bayesFactorENNReal prior post A := by
  have hodds_pos : 0 < prior.real A / prior.real Aᶜ := div_pos hpA hpAc
  rw [bayesFactor_apply, bayesFactorENNReal_apply, ENNReal.ofReal_div_of_pos hodds_pos,
    ENNReal.ofReal_div_of_pos hpostAc, ENNReal.ofReal_div_of_pos hpAc, ofReal_measureReal,
    ofReal_measureReal, ofReal_measureReal, ofReal_measureReal]

/-- On finite measures with positive prior probability, `ENNReal.ofReal` maps
`relativeBeliefRatio` to `relativeBeliefRatioENNReal`. -/
theorem ofReal_relativeBeliefRatio {prior post : Measure Θ} [IsFiniteMeasure prior]
    [IsFiniteMeasure post] {A : Set Θ} (hpA : 0 < prior.real A) :
    ENNReal.ofReal (relativeBeliefRatio prior post A) =
      relativeBeliefRatioENNReal prior post A := by
  rw [relativeBeliefRatio_apply, relativeBeliefRatioENNReal_apply, ENNReal.ofReal_div_of_pos hpA,
    ofReal_measureReal, ofReal_measureReal]

/-- Symmetric intersection formula `P.real (A ∩ C) / (P.real A * P.real C)` for
`condRelativeBeliefRatio` when `C` is measurable. -/
theorem condRelativeBeliefRatio_eq_div_mul (P : Measure Ω) {A C : Set Ω} (hC : MeasurableSet C) :
    condRelativeBeliefRatio P A C = P.real (A ∩ C) / (P.real A * P.real C) := by
  rw [condRelativeBeliefRatio_apply, ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply' hC, ENNReal.toReal_inv, ← Measure.real, ← div_eq_inv_mul, div_div,
    mul_comm]

/-- Symmetry of the conditional relative belief ratio across measurable events `A` and `C`. -/
theorem condRelativeBeliefRatio_comm (P : Measure Ω) {A C : Set Ω} (hA : MeasurableSet A)
    (hC : MeasurableSet C) :
    condRelativeBeliefRatio P A C = condRelativeBeliefRatio P C A := by
  rw [condRelativeBeliefRatio_eq_div_mul P hC, condRelativeBeliefRatio_eq_div_mul P hA,
    Set.inter_comm, mul_comm]

/-- For positive-measure events with `C` measurable, `condRelativeBeliefRatio P A C = 1` iff
`P.real (A ∩ C) = P.real A * P.real C`. -/
theorem condRelativeBeliefRatio_eq_one_iff_measureReal_inter {P : Measure Ω} {A C : Set Ω}
    (hC : MeasurableSet C) (hPA : 0 < P.real A) (hPC : 0 < P.real C) :
    condRelativeBeliefRatio P A C = 1 ↔ P.real (A ∩ C) = P.real A * P.real C := by
  rw [condRelativeBeliefRatio_eq_div_mul P hC, div_eq_one_iff_eq (mul_pos hPA hPC).ne']

/-- Under a probability measure `P`, for measurable positive-probability events `A` and `C`,
`condRelativeBeliefRatio P A C = 1` iff `IndepSet A C P`. -/
theorem condRelativeBeliefRatio_eq_one_iff_indepSet {P : Measure Ω} [IsProbabilityMeasure P]
    {A C : Set Ω} (hA : MeasurableSet A) (hC : MeasurableSet C) (hPA : 0 < P.real A)
    (hPC : 0 < P.real C) :
    condRelativeBeliefRatio P A C = 1 ↔ IndepSet A C P := by
  rw [condRelativeBeliefRatio_eq_one_iff_measureReal_inter hC hPA hPC,
    indepSet_iff_measure_inter_eq_mul hA hC P]
  constructor
  · intro h
    have h' := congrArg ENNReal.ofReal h
    rwa [ofReal_measureReal, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
      ofReal_measureReal] at h'
  · intro h
    have h' := congrArg ENNReal.toReal h
    simpa [Measure.real, ENNReal.toReal_mul] using h'

end Definitions

/-! ### Characterizations of the Principle of Evidence and Valid Evidence Measures -/

section Proposition1AndValidMeasures

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

private lemma measureReal_le_one_of_prob {μ : Measure Θ} [IsProbabilityMeasure μ] (s : Set Θ) :
    μ.real s ≤ 1 := by simp

private lemma bayesFactorENNReal_eq_top_of_probReal_eq_one {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp1 : prior.real A < 1) (hpost_eq : post.real A = 1) :
    bayesFactorENNReal prior post A = ⊤ := by
  have hpAc : 0 < prior.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  have hpostAc : post Aᶜ = 0 := (measureReal_eq_zero_iff).mp <| by
    rw [probReal_compl_eq_one_sub hA, hpost_eq, sub_self]
  have hpostA_ne : post A ≠ 0 := by rw [← measureReal_ne_zero_iff, hpost_eq]; exact one_ne_zero
  have hpAc_ne : prior Aᶜ ≠ 0 := (measureReal_ne_zero_iff).mp hpAc.ne'
  have hodds_top : prior A / prior Aᶜ ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top prior A) hpAc_ne
  rw [bayesFactorENNReal_apply, hpostAc, ENNReal.div_zero hpostA_ne, ENNReal.div_eq_inv_mul,
    ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hodds_top)]

/-- When `0 < prior.real A`, evidence in favor of `A` holds iff
`1 < relativeBeliefRatio prior post A`. -/
theorem hasEvidenceInFavor_iff_one_lt_relativeBeliefRatio {prior post : Measure Θ} {A : Set Θ}
    (hp : 0 < prior.real A) :
    hasEvidenceInFavor prior post A ↔ 1 < relativeBeliefRatio prior post A := by
  rw [hasEvidenceInFavor_iff, relativeBeliefRatio_apply, one_lt_div hp]

/-- When `0 < prior.real A`, evidence against `A` holds iff
`relativeBeliefRatio prior post A < 1`. -/
theorem hasEvidenceAgainst_iff_relativeBeliefRatio_lt_one {prior post : Measure Θ} {A : Set Θ}
    (hp : 0 < prior.real A) :
    hasEvidenceAgainst prior post A ↔ relativeBeliefRatio prior post A < 1 := by
  rw [hasEvidenceAgainst_iff, relativeBeliefRatio_apply, div_lt_one hp]

/-- When `0 < prior.real A`, no evidence either way holds iff
`relativeBeliefRatio prior post A = 1`. -/
theorem hasNoEvidenceEitherWay_iff_relativeBeliefRatio_eq_one {prior post : Measure Θ} {A : Set Θ}
    (hp : 0 < prior.real A) :
    hasNoEvidenceEitherWay prior post A ↔ relativeBeliefRatio prior post A = 1 := by
  rw [hasNoEvidenceEitherWay_iff, relativeBeliefRatio_apply, div_eq_one_iff_eq hp.ne']

/-- For probability measures and measurable `A` with `0 < prior.real A < 1` and `post.real A < 1`,
evidence in favor of `A` holds iff `1 < bayesFactor prior post A`. -/
theorem hasEvidenceInFavor_iff_one_lt_bayesFactor {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) (hpost1 : post.real A < 1) :
    hasEvidenceInFavor prior post A ↔ 1 < bayesFactor prior post A := by
  rw [hasEvidenceInFavor_iff, bayesFactor_apply, probReal_compl_eq_one_sub hA,
    probReal_compl_eq_one_sub hA]
  have hpc : 0 < 1 - prior.real A := sub_pos.mpr hp1
  have hpostc : 0 < 1 - post.real A := sub_pos.mpr hpost1
  rw [one_lt_div (div_pos hp0 hpc), div_lt_div_iff₀ hpc hpostc]
  constructor <;> intro h <;> nlinarith

/-- For probability measures and measurable `A` with `0 < prior.real A < 1` and `post.real A < 1`,
evidence against `A` holds iff `bayesFactor prior post A < 1`. -/
theorem hasEvidenceAgainst_iff_bayesFactor_lt_one {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) (hpost1 : post.real A < 1) :
    hasEvidenceAgainst prior post A ↔ bayesFactor prior post A < 1 := by
  rw [hasEvidenceAgainst_iff, bayesFactor_apply, probReal_compl_eq_one_sub hA,
    probReal_compl_eq_one_sub hA]
  have hpc : 0 < 1 - prior.real A := sub_pos.mpr hp1
  have hpostc : 0 < 1 - post.real A := sub_pos.mpr hpost1
  rw [div_lt_one (div_pos hp0 hpc), div_lt_div_iff₀ hpostc hpc]
  constructor <;> intro h <;> nlinarith

/-- For probability measures and measurable `A` with `0 < prior.real A < 1`, no evidence either way
holds iff `bayesFactor prior post A = 1`. -/
theorem hasNoEvidenceEitherWay_iff_bayesFactor_eq_one {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) :
    hasNoEvidenceEitherWay prior post A ↔ bayesFactor prior post A = 1 := by
  rw [hasNoEvidenceEitherWay_iff, bayesFactor_apply, probReal_compl_eq_one_sub hA,
    probReal_compl_eq_one_sub hA]
  have hpc : 0 < 1 - prior.real A := sub_pos.mpr hp1
  have hodds : 0 < prior.real A / (1 - prior.real A) := div_pos hp0 hpc
  rw [div_eq_one_iff_eq hodds.ne']
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  rcases eq_or_lt_of_le (measureReal_le_one_of_prob (μ := post) A) with h1 | hlt
  · simp [h1] at h; linarith [hodds]
  · rw [div_eq_div_iff (sub_pos.mpr hlt).ne' hpc.ne'] at h; nlinarith

/-- Unconditional extended-real characterization: for any probability measures `prior` and `post`
(including `post A = 1`) and measurable `A` with `0 < prior.real A < 1`, evidence in favor of `A`
holds iff `1 < bayesFactorENNReal prior post A`. -/
theorem hasEvidenceInFavor_iff_one_lt_bayesFactorENNReal {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) :
    hasEvidenceInFavor prior post A ↔ 1 < bayesFactorENNReal prior post A := by
  rcases eq_or_lt_of_le (measureReal_le_one_of_prob (μ := post) A) with hpost_eq | hpost_lt
  · rw [hasEvidenceInFavor_iff, hpost_eq,
      bayesFactorENNReal_eq_top_of_probReal_eq_one hA hp1 hpost_eq]
    exact ⟨fun _ ↦ ENNReal.one_lt_top, fun _ ↦ hp1⟩
  · have hpAc : 0 < prior.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
    have hpostAc : 0 < post.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
    rw [hasEvidenceInFavor_iff_one_lt_bayesFactor hA hp0 hp1 hpost_lt,
      ← ofReal_bayesFactor hp0 hpAc hpostAc]
    refine ⟨fun h ↦ by simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans h)).mpr h,
      fun h ↦ ?_⟩
    by_contra hle; push Not at hle
    exact not_lt_of_ge (by simpa using ENNReal.ofReal_le_ofReal hle) h

/-- Unconditional extended-real characterization: for any probability measures `prior` and `post`
(including `post A = 1`) and measurable `A` with `0 < prior.real A < 1`, evidence against `A` holds
iff `bayesFactorENNReal prior post A < 1`. -/
theorem hasEvidenceAgainst_iff_bayesFactorENNReal_lt_one {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) :
    hasEvidenceAgainst prior post A ↔ bayesFactorENNReal prior post A < 1 := by
  rcases eq_or_lt_of_le (measureReal_le_one_of_prob (μ := post) A) with hpost_eq | hpost_lt
  · rw [hasEvidenceAgainst_iff, hpost_eq,
      bayesFactorENNReal_eq_top_of_probReal_eq_one hA hp1 hpost_eq]
    exact ⟨fun h ↦ absurd (hp1.trans h) (lt_irrefl _), fun h ↦ absurd h not_top_lt⟩
  · have hpAc : 0 < prior.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
    have hpostAc : 0 < post.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
    rw [hasEvidenceAgainst_iff_bayesFactor_lt_one hA hp0 hp1 hpost_lt,
      ← ofReal_bayesFactor hp0 hpAc hpostAc]
    refine ⟨fun h ↦ by simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr h, fun h ↦ ?_⟩
    by_contra hge; push Not at hge
    exact not_lt_of_ge (by simpa using ENNReal.ofReal_le_ofReal hge) h

/-- Unconditional extended-real characterization: for any probability measures `prior` and `post`
(including `post A = 1`) and measurable `A` with `0 < prior.real A < 1`, no evidence either way
holds iff `bayesFactorENNReal prior post A = 1`. -/
theorem hasNoEvidenceEitherWay_iff_bayesFactorENNReal_eq_one {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) :
    hasNoEvidenceEitherWay prior post A ↔ bayesFactorENNReal prior post A = 1 := by
  rcases eq_or_lt_of_le (measureReal_le_one_of_prob (μ := post) A) with hpost_eq | hpost_lt
  · rw [hasNoEvidenceEitherWay_iff, hpost_eq,
      bayesFactorENNReal_eq_top_of_probReal_eq_one hA hp1 hpost_eq]
    exact ⟨fun h ↦ absurd h hp1.ne', fun h ↦ absurd h ENNReal.top_ne_one⟩
  · have hpAc : 0 < prior.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
    have hpostAc : 0 < post.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
    rw [hasNoEvidenceEitherWay_iff_bayesFactor_eq_one hA hp0 hp1,
      ← ofReal_bayesFactor hp0 hpAc hpostAc]
    refine ⟨fun h ↦ by rw [h, ENNReal.ofReal_one], fun h ↦ ?_⟩
    have hbf_nn : 0 ≤ bayesFactor prior post A := by rw [bayesFactor_apply]; positivity
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal hbf_nn, ENNReal.toReal_one] at h'

/-- Under a probability measure `P`, for measurable `A` and `C` with `0 < P.real A < 1` and
`0 < P.real C`, `condBayesFactor P A C = 1` iff `IndepSet A C P`. -/
theorem condBayesFactor_eq_one_iff_indepSet {P : Measure Ω} [IsProbabilityMeasure P] {A C : Set Ω}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hPA0 : 0 < P.real A) (hPA1 : P.real A < 1)
    (hPC : 0 < P.real C) :
    condBayesFactor P A C = 1 ↔ IndepSet A C P := by
  have : IsProbabilityMeasure P[|C] :=
    ProbabilityTheory.cond_isProbabilityMeasure ((measureReal_ne_zero_iff).mp hPC.ne')
  rw [condBayesFactor_def, ← hasNoEvidenceEitherWay_iff_bayesFactor_eq_one hA hPA0 hPA1,
    hasNoEvidenceEitherWay_iff_relativeBeliefRatio_eq_one hPA0,
    ← condRelativeBeliefRatio_eq_relativeBeliefRatio,
    condRelativeBeliefRatio_eq_one_iff_indepSet hA hC hPA0 hPC]

/-- An evidence functional `M` is a valid measure of statistical evidence with cut-off `c` on
`dom` if it characterizes evidence in favor (`c < M`), evidence against (`M < c`), and no evidence
either way (`M = c`) across all `(prior, post, A)` satisfying `dom`. -/
def isValidEvidenceMeasure (M : Measure Θ → Measure Θ → Set Θ → ℝ) (c : ℝ)
    (dom : Measure Θ → Measure Θ → Set Θ → Prop) : Prop :=
  ∀ prior post A, dom prior post A →
    (hasEvidenceInFavor prior post A ↔ c < M prior post A) ∧
    (hasEvidenceAgainst prior post A ↔ M prior post A < c) ∧
    (hasNoEvidenceEitherWay prior post A ↔ M prior post A = c)

theorem isValidEvidenceMeasure_def (M : Measure Θ → Measure Θ → Set Θ → ℝ) (c : ℝ)
    (dom : Measure Θ → Measure Θ → Set Θ → Prop) :
    isValidEvidenceMeasure M c dom ↔
      ∀ prior post A, dom prior post A →
        (hasEvidenceInFavor prior post A ↔ c < M prior post A) ∧
        (hasEvidenceAgainst prior post A ↔ M prior post A < c) ∧
        (hasNoEvidenceEitherWay prior post A ↔ M prior post A = c) := by rfl

@[simp, grind =]
theorem isValidEvidenceMeasure_iff {M : Measure Θ → Measure Θ → Set Θ → ℝ} {c : ℝ}
    {dom : Measure Θ → Measure Θ → Set Θ → Prop} :
    isValidEvidenceMeasure M c dom ↔
      ∀ prior post A, dom prior post A →
        (hasEvidenceInFavor prior post A ↔ c < M prior post A) ∧
        (hasEvidenceAgainst prior post A ↔ M prior post A < c) ∧
        (hasNoEvidenceEitherWay prior post A ↔ M prior post A = c) := by rfl

/-- Difference `post.real A - prior.real A` between posterior and prior probabilities. -/
noncomputable def beliefDifference (prior post : Measure Θ) (A : Set Θ) : ℝ :=
  post.real A - prior.real A

theorem beliefDifference_def (prior post : Measure Θ) (A : Set Θ) :
    beliefDifference prior post A = post.real A - prior.real A := by rfl

@[simp, grind =]
theorem beliefDifference_apply (prior post : Measure Θ) (A : Set Θ) :
    beliefDifference prior post A = post.real A - prior.real A := by rfl

/-- Log-Bayes factor `Real.log (bayesFactor prior post A)` (meaningful when `0 < post.real A < 1`
and `0 < prior.real A < 1`). -/
noncomputable def logBayesFactor (prior post : Measure Θ) (A : Set Θ) : ℝ :=
  Real.log (bayesFactor prior post A)

/-- Log-relative belief ratio `Real.log (relativeBeliefRatio prior post A)` (meaningful when
`0 < post.real A` and `0 < prior.real A`). -/
noncomputable def logRelativeBeliefRatio (prior post : Measure Θ) (A : Set Θ) : ℝ :=
  Real.log (relativeBeliefRatio prior post A)

theorem logBayesFactor_def (prior post : Measure Θ) (A : Set Θ) :
    logBayesFactor prior post A = Real.log (bayesFactor prior post A) := by rfl

@[simp, grind =]
theorem logBayesFactor_apply (prior post : Measure Θ) (A : Set Θ) :
    logBayesFactor prior post A = Real.log (bayesFactor prior post A) := by rfl

theorem logRelativeBeliefRatio_def (prior post : Measure Θ) (A : Set Θ) :
    logRelativeBeliefRatio prior post A = Real.log (relativeBeliefRatio prior post A) := by rfl

@[simp, grind =]
theorem logRelativeBeliefRatio_apply (prior post : Measure Θ) (A : Set Θ) :
    logRelativeBeliefRatio prior post A = Real.log (relativeBeliefRatio prior post A) := by rfl

/-- `relativeBeliefRatio` is a valid measure of evidence with cut-off `1` when `0 < prior.real A`.
-/
theorem isValidEvidenceMeasure_relativeBeliefRatio :
    isValidEvidenceMeasure (Θ := Θ) relativeBeliefRatio 1 (fun prior _ A ↦ 0 < prior.real A) :=
  fun _ _ _ hp ↦ ⟨hasEvidenceInFavor_iff_one_lt_relativeBeliefRatio hp,
    hasEvidenceAgainst_iff_relativeBeliefRatio_lt_one hp,
    hasNoEvidenceEitherWay_iff_relativeBeliefRatio_eq_one hp⟩

/-- `bayesFactor` is a valid measure of evidence with cut-off `1` on probability measures when
`A` is measurable, `0 < prior.real A < 1`, and `post.real A < 1`. -/
theorem isValidEvidenceMeasure_bayesFactor :
    isValidEvidenceMeasure (Θ := Θ) bayesFactor 1
      (fun prior post A ↦ IsProbabilityMeasure prior ∧ IsProbabilityMeasure post ∧
        MeasurableSet A ∧ 0 < prior.real A ∧ prior.real A < 1 ∧ post.real A < 1) := by
  rintro prior post A ⟨hpr, hpost, hA, hp0, hp1, hpost1⟩
  exact ⟨hasEvidenceInFavor_iff_one_lt_bayesFactor hA hp0 hp1 hpost1,
    hasEvidenceAgainst_iff_bayesFactor_lt_one hA hp0 hp1 hpost1,
    hasNoEvidenceEitherWay_iff_bayesFactor_eq_one hA hp0 hp1⟩

/-- `beliefDifference` is unconditionally a valid measure of evidence with cut-off `0`. -/
theorem isValidEvidenceMeasure_beliefDifference :
    isValidEvidenceMeasure (Θ := Θ) beliefDifference 0 (fun _ _ _ ↦ True) := by
  intro prior post A _
  simp [beliefDifference_apply, sub_pos, sub_neg, sub_eq_zero]

/-- Strictly increasing transformations on `S` preserve valid measures of evidence, mapping
cut-off `c ∈ S` to `g c`. -/
theorem isValidEvidenceMeasure_comp_strictMonoOn {M : Measure Θ → Measure Θ → Set Θ → ℝ} {c : ℝ}
    {dom : Measure Θ → Measure Θ → Set Θ → Prop} {g : ℝ → ℝ} {S : Set ℝ}
    (hM : isValidEvidenceMeasure M c dom) (hc : c ∈ S)
    (hS : ∀ prior post A, dom prior post A → M prior post A ∈ S) (hg : StrictMonoOn g S) :
    isValidEvidenceMeasure (fun prior post A ↦ g (M prior post A)) (g c) dom := by
  intro prior post A hdom
  obtain ⟨hfav, hag, hno⟩ := hM prior post A hdom
  have hm : M prior post A ∈ S := hS prior post A hdom
  exact ⟨hfav.trans (hg.lt_iff_lt hc hm).symm, hag.trans (hg.lt_iff_lt hm hc).symm,
    hno.trans (hg.injOn.eq_iff hm hc).symm⟩

/-- `logBayesFactor` is a valid measure of evidence with cut-off `0` on probability measures when
`0 < prior.real A < 1` and `0 < post.real A < 1`. -/
theorem isValidEvidenceMeasure_logBayesFactor :
    isValidEvidenceMeasure (Θ := Θ) logBayesFactor 0
      (fun prior post A ↦ IsProbabilityMeasure prior ∧ IsProbabilityMeasure post ∧
        MeasurableSet A ∧ 0 < prior.real A ∧ prior.real A < 1 ∧
        0 < post.real A ∧ post.real A < 1) := by
  have hlog := isValidEvidenceMeasure_comp_strictMonoOn (M := bayesFactor (Θ := Θ)) (c := 1)
    (dom := fun prior post A ↦ IsProbabilityMeasure prior ∧ IsProbabilityMeasure post ∧
      MeasurableSet A ∧ 0 < prior.real A ∧ prior.real A < 1 ∧ 0 < post.real A ∧ post.real A < 1)
    (g := Real.log) (S := Set.Ioi 0)
    (fun prior post A ⟨hpr, hpost, hA, hp0, hp1, _, hpost1⟩ ↦
      isValidEvidenceMeasure_bayesFactor prior post A ⟨hpr, hpost, hA, hp0, hp1, hpost1⟩)
    zero_lt_one
    (fun prior post A ⟨hpr, hpost, hA, hp0, hp1, hpost0, hpost1⟩ ↦ by
      rw [Set.mem_Ioi, bayesFactor_apply, probReal_compl_eq_one_sub hA,
        probReal_compl_eq_one_sub hA]
      have hpc : 0 < 1 - prior.real A := sub_pos.mpr hp1
      have hpostc : 0 < 1 - post.real A := sub_pos.mpr hpost1
      positivity)
    Real.strictMonoOn_log
  simpa [logBayesFactor_def, Real.log_one] using hlog

/-- `logRelativeBeliefRatio` is a valid measure of evidence with cut-off `0` whenever
`0 < prior.real A` and `0 < post.real A`. -/
theorem isValidEvidenceMeasure_logRelativeBeliefRatio :
    isValidEvidenceMeasure (Θ := Θ) logRelativeBeliefRatio 0
      (fun prior post A ↦ 0 < prior.real A ∧ 0 < post.real A) := by
  have hlog := isValidEvidenceMeasure_comp_strictMonoOn
    (M := relativeBeliefRatio (Θ := Θ)) (c := 1)
    (dom := fun prior post A ↦ 0 < prior.real A ∧ 0 < post.real A)
    (g := Real.log) (S := Set.Ioi 0)
    (fun prior post A ⟨hp0, _⟩ ↦ isValidEvidenceMeasure_relativeBeliefRatio prior post A hp0)
    zero_lt_one (fun _ _ _ ⟨hp0, hpost0⟩ ↦ div_pos hpost0 hp0) Real.strictMonoOn_log
  simpa [logRelativeBeliefRatio_def, Real.log_one] using hlog

end Proposition1AndValidMeasures

/-! ### Discrete Counting-Measure Prior Predictive Formulas -/

section DiscretePredictiveDefs

variable {Θ 𝒳 : Type*}

/-- Full discrete prior predictive density `m(x) = ∑' θ, π θ * f θ x`. -/
noncomputable def discretePredictive (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ∑' θ, π θ * f θ x

/-- Conditional discrete prior predictive density `m(x | A)` given `θ ∈ A`. -/
noncomputable def discreteCondPredictive (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (A : Set Θ) (x : 𝒳) : ℝ :=
  (∑' θ, A.indicator (fun θ ↦ π θ * f θ x) θ) / (∑' θ, A.indicator π θ)

theorem discretePredictive_def (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    discretePredictive π f x = ∑' θ, π θ * f θ x := by rfl

@[simp, grind =]
theorem discretePredictive_apply (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    discretePredictive π f x = ∑' θ, π θ * f θ x := by rfl

theorem discreteCondPredictive_def (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (A : Set Θ) (x : 𝒳) :
    discreteCondPredictive π f A x =
      (∑' θ, A.indicator (fun θ ↦ π θ * f θ x) θ) / (∑' θ, A.indicator π θ) := by rfl

@[simp, grind =]
theorem discreteCondPredictive_apply (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (A : Set Θ) (x : 𝒳) :
    discreteCondPredictive π f A x =
      (∑' θ, A.indicator (fun θ ↦ π θ * f θ x) θ) / (∑' θ, A.indicator π θ) := by rfl

/-- On a finite parameter space, `discretePredictive` reduces to a finite sum. -/
theorem discretePredictive_fintype [Fintype Θ] (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    discretePredictive π f x = ∑ θ, π θ * f θ x := by
  rw [discretePredictive_apply, tsum_fintype]

end DiscretePredictiveDefs

section DiscreteMeasureDefs

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ]

/-- Measure on `Θ` with nonnegative real density `π` relative to counting measure. -/
noncomputable def discreteMeasure (π : Θ → ℝ) : Measure Θ :=
  Measure.count.withDensity (fun θ ↦ ENNReal.ofReal (π θ))

/-- Discrete posterior measure on `Θ` given `x` with counting-measure mass
`θ ↦ π θ * f θ x / discretePredictive π f x`. -/
noncomputable def discretePosterior (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) : Measure Θ :=
  discreteMeasure (fun θ ↦ π θ * f θ x / discretePredictive π f x)

theorem discreteMeasure_def (π : Θ → ℝ) :
    discreteMeasure π = Measure.count.withDensity (fun θ ↦ ENNReal.ofReal (π θ)) := by rfl

theorem discretePosterior_def (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    discretePosterior π f x =
      discreteMeasure (fun θ ↦ π θ * f θ x / discretePredictive π f x) := by rfl

end DiscreteMeasureDefs

section DiscretePredictiveLemmas

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]

/-- Real mass of `discreteMeasure π` on a measurable set `A` equals `∑' θ, A.indicator π θ`. -/
theorem discreteMeasure_real_apply {π : Θ → ℝ} {A : Set Θ} (hA : MeasurableSet A)
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_sum : Summable π) :
    (discreteMeasure π).real A = ∑' θ, A.indicator π θ := by
  have hind_nn : ∀ θ, 0 ≤ A.indicator π θ := fun θ ↦ Set.indicator_apply_nonneg fun _ ↦ hπ_nn θ
  have hmeas : discreteMeasure π A = ENNReal.ofReal (∑' θ, A.indicator π θ) := by
    rw [discreteMeasure_def, withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_count]
    have hpt : (fun θ ↦ A.indicator (fun θ ↦ ENNReal.ofReal (π θ)) θ) =
        fun θ ↦ ENNReal.ofReal (A.indicator π θ) := by
      ext θ; by_cases hθ : θ ∈ A <;> simp [hθ]
    rw [hpt, ← ENNReal.ofReal_tsum_of_nonneg hind_nn (hπ_sum.indicator A)]
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (tsum_nonneg hind_nn)]

/-- `discreteMeasure π` is a probability measure when `π ≥ 0` is summable with `∑' θ, π θ = 1`. -/
theorem isProbabilityMeasure_discreteMeasure {π : Θ → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_sum : Summable π) (hπ1 : ∑' θ, π θ = 1) :
    IsProbabilityMeasure (discreteMeasure π) := by
  constructor
  rw [discreteMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg hπ_nn hπ_sum, hπ1, ENNReal.ofReal_one]

/-- `discretePosterior π f x` is a probability measure when `discretePredictive π f x > 0`. -/
theorem isProbabilityMeasure_discretePosterior {π : Θ → ℝ} {f : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hf_nn : ∀ θ, 0 ≤ f θ x)
    (hpf_sum : Summable (fun θ ↦ π θ * f θ x)) (hm : 0 < discretePredictive π f x) :
    IsProbabilityMeasure (discretePosterior π f x) := by
  refine isProbabilityMeasure_discreteMeasure
    (fun θ ↦ div_nonneg (mul_nonneg (hπ_nn θ) (hf_nn θ)) hm.le) (hpf_sum.div_const _) ?_
  rw [tsum_div_const, ← discretePredictive_apply, div_self hm.ne']

/-- Posterior probability of a measurable event `A` under `discretePosterior π f x`. -/
theorem discretePosterior_real_apply {π : Θ → ℝ} {f : Θ → 𝒳 → ℝ} {A : Set Θ} {x : 𝒳}
    (hA : MeasurableSet A) (hπ_nn : ∀ θ, 0 ≤ π θ) (hf_nn : ∀ θ, 0 ≤ f θ x)
    (hpf_sum : Summable (fun θ ↦ π θ * f θ x)) (hm : 0 < discretePredictive π f x) :
    (discretePosterior π f x).real A =
      (∑' θ, A.indicator (fun θ ↦ π θ * f θ x) θ) / discretePredictive π f x := by
  rw [discretePosterior_def, discreteMeasure_real_apply hA
    (fun θ ↦ div_nonneg (mul_nonneg (hπ_nn θ) (hf_nn θ)) hm.le) (hpf_sum.div_const _)]
  have hpt : A.indicator (fun θ ↦ π θ * f θ x / discretePredictive π f x) =
      fun θ ↦ A.indicator (fun θ ↦ π θ * f θ x) θ / discretePredictive π f x := by
    ext θ; by_cases hθ : θ ∈ A <;> simp [hθ]
  rw [hpt, tsum_div_const]

omit [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
private lemma discretePredictive_pos_of_compl_pos {π : Θ → ℝ} {f : Θ → 𝒳 → ℝ} {A : Set Θ} {x : 𝒳}
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hf_nn : ∀ θ, 0 ≤ f θ x)
    (hpf_sum : Summable (fun θ ↦ π θ * f θ x))
    (hSAc : 0 < ∑' θ, Aᶜ.indicator (fun θ ↦ π θ * f θ x) θ) :
    0 < discretePredictive π f x := by
  refine lt_of_lt_of_le hSAc ?_
  rw [discretePredictive_apply]
  exact Summable.tsum_le_tsum
    (fun θ ↦ by by_cases hθ : θ ∈ Aᶜ <;> simp [hθ, mul_nonneg (hπ_nn θ) (hf_nn θ)])
    (hpf_sum.indicator Aᶜ) hpf_sum

/-- Discrete Bayes factor formula in terms of weighted likelihood sums and prior probability `p`.
-/
theorem bayesFactor_discretePosterior_eq_weighted_sum {π : Θ → ℝ} {f : Θ → 𝒳 → ℝ} {A : Set Θ}
    {x : 𝒳} (hA : MeasurableSet A) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_sum : Summable π)
    (hπ1 : ∑' θ, π θ = 1) (hf_nn : ∀ θ, 0 ≤ f θ x)
    (hpf_sum : Summable (fun θ ↦ π θ * f θ x))
    (hSAc : 0 < ∑' θ, Aᶜ.indicator (fun θ ↦ π θ * f θ x) θ) :
    bayesFactor (discreteMeasure π) (discretePosterior π f x) A =
      ((∑' θ, A.indicator (fun θ ↦ π θ * f θ x) θ) /
        (∑' θ, Aᶜ.indicator (fun θ ↦ π θ * f θ x) θ)) *
        ((1 - (discreteMeasure π).real A) / (discreteMeasure π).real A) := by
  have : IsProbabilityMeasure (discreteMeasure π) :=
    isProbabilityMeasure_discreteMeasure hπ_nn hπ_sum hπ1
  have hm := discretePredictive_pos_of_compl_pos hπ_nn hf_nn hpf_sum hSAc
  rw [bayesFactor_apply, discretePosterior_real_apply hA hπ_nn hf_nn hpf_sum hm,
    discretePosterior_real_apply hA.compl hπ_nn hf_nn hpf_sum hm, probReal_compl_eq_one_sub hA,
    div_div_div_cancel_right₀ hm.ne', div_eq_mul_inv, inv_div]

/-- Discrete Bayes factor as the ratio `m(x | A) / m(x | Aᶜ)` of conditional prior predictive
densities. -/
theorem bayesFactor_discretePosterior_eq_div {π : Θ → ℝ} {f : Θ → 𝒳 → ℝ} {A : Set Θ} {x : 𝒳}
    (hA : MeasurableSet A) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_sum : Summable π)
    (hf_nn : ∀ θ, 0 ≤ f θ x) (hpf_sum : Summable (fun θ ↦ π θ * f θ x))
    (hpA : 0 < ∑' θ, A.indicator π θ) (hpAc : 0 < ∑' θ, Aᶜ.indicator π θ)
    (hmAc : 0 < discreteCondPredictive π f Aᶜ x) :
    bayesFactor (discreteMeasure π) (discretePosterior π f x) A =
      discreteCondPredictive π f A x / discreteCondPredictive π f Aᶜ x := by
  have hSAc : 0 < ∑' θ, Aᶜ.indicator (fun θ ↦ π θ * f θ x) θ :=
    (div_pos_iff_of_pos_right hpAc).mp (by rwa [discreteCondPredictive_apply] at hmAc)
  have hm := discretePredictive_pos_of_compl_pos hπ_nn hf_nn hpf_sum hSAc
  rw [bayesFactor_apply, discretePosterior_real_apply hA hπ_nn hf_nn hpf_sum hm,
    discretePosterior_real_apply hA.compl hπ_nn hf_nn hpf_sum hm,
    discreteMeasure_real_apply hA hπ_nn hπ_sum, discreteMeasure_real_apply hA.compl hπ_nn hπ_sum,
    discreteCondPredictive_apply, discreteCondPredictive_apply, div_div_div_cancel_right₀ hm.ne']
  field_simp [hpA.ne', hpAc.ne', hSAc.ne']

/-- Discrete relative belief ratio as `m(x | A) / m(x)`, the conditional prior predictive density
given `A` divided by the full prior predictive density. -/
theorem relativeBeliefRatio_discretePosterior_eq_div {π : Θ → ℝ} {f : Θ → 𝒳 → ℝ} {A : Set Θ}
    {x : 𝒳} (hA : MeasurableSet A) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_sum : Summable π)
    (hf_nn : ∀ θ, 0 ≤ f θ x) (hpf_sum : Summable (fun θ ↦ π θ * f θ x))
    (hm : 0 < discretePredictive π f x) :
    relativeBeliefRatio (discreteMeasure π) (discretePosterior π f x) A =
      discreteCondPredictive π f A x / discretePredictive π f x := by
  rw [relativeBeliefRatio_apply, discretePosterior_real_apply hA hπ_nn hf_nn hpf_sum hm,
    discreteMeasure_real_apply hA hπ_nn hπ_sum, discreteCondPredictive_apply, div_right_comm]

end DiscretePredictiveLemmas

/-! ### Simplicity, Complementary Evidence, Domination, and Non-Invertibility -/

section SimplicityAndProposition2

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Algebraic decomposition `BF(A) = RB(A) / RB(Aᶜ)`. -/
theorem bayesFactor_eq_div_relativeBeliefRatio (prior post : Measure Θ) (A : Set Θ) :
    bayesFactor prior post A =
      relativeBeliefRatio prior post A / relativeBeliefRatio prior post Aᶜ := by
  simp only [bayesFactor_apply, relativeBeliefRatio_apply]
  exact div_div_div_comm (post.real A) (post.real Aᶜ) (prior.real A) (prior.real Aᶜ)

/-- Extended-real decomposition `bayesFactorENNReal prior post A = RB(A) / RB(Aᶜ)` across `[0, ∞]`
for probability measures `prior`, `post` and measurable `A` with `0 < prior.real A < 1`. -/
theorem bayesFactorENNReal_eq_div_relativeBeliefRatioENNReal {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) :
    bayesFactorENNReal prior post A =
      relativeBeliefRatioENNReal prior post A / relativeBeliefRatioENNReal prior post Aᶜ := by
  have hpAc : 0 < prior.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  rcases eq_or_ne (post Aᶜ) 0 with hpostAc0 | hpostAc_ne
  · have hpostA1 : post A = 1 := by
      have hsum := prob_add_prob_compl (μ := post) hA; rwa [hpostAc0, add_zero] at hsum
    have hpost_eq : post.real A = 1 := by simp [Measure.real, hpostA1]
    have hrb_ne : (1 : ℝ≥0∞) / prior A ≠ 0 :=
      ENNReal.div_ne_zero.mpr ⟨one_ne_zero, measure_ne_top prior A⟩
    rw [bayesFactorENNReal_eq_top_of_probReal_eq_one hA hp1 hpost_eq,
      relativeBeliefRatioENNReal_apply, relativeBeliefRatioENNReal_apply, hpostAc0, hpostA1,
      ENNReal.zero_div, ENNReal.div_zero hrb_ne]
  · have hpostAc_real : 0 < post.real Aᶜ :=
      ENNReal.toReal_pos hpostAc_ne (measure_ne_top post Aᶜ)
    have hrbc_pos : 0 < relativeBeliefRatio prior post Aᶜ := by
      rw [relativeBeliefRatio_apply]; exact div_pos hpostAc_real hpAc
    rw [← ofReal_bayesFactor hp0 hpAc hpostAc_real, bayesFactor_eq_div_relativeBeliefRatio,
      ENNReal.ofReal_div_of_pos hrbc_pos, ofReal_relativeBeliefRatio hp0,
      ofReal_relativeBeliefRatio hpAc]

/-- For probability measures and measurable `A` with `0 < prior.real A < 1`, `1 < RB(A)` iff
`RB(Aᶜ) < 1`. -/
theorem one_lt_relativeBeliefRatio_iff_compl_lt_one {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) :
    1 < relativeBeliefRatio prior post A ↔ relativeBeliefRatio prior post Aᶜ < 1 := by
  have hpAc : 0 < prior.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  rw [← hasEvidenceInFavor_iff_one_lt_relativeBeliefRatio hp0,
    ← hasEvidenceAgainst_iff_relativeBeliefRatio_lt_one hpAc, hasEvidenceAgainst_compl_iff hA]

/-- For probability measures and measurable `A` with `0 < prior.real A < 1`, `RB(A) < 1` iff
`1 < RB(Aᶜ)`. -/
theorem relativeBeliefRatio_lt_one_iff_one_lt_compl {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) :
    relativeBeliefRatio prior post A < 1 ↔ 1 < relativeBeliefRatio prior post Aᶜ := by
  have hpAc : 0 < prior.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  rw [← hasEvidenceAgainst_iff_relativeBeliefRatio_lt_one hp0,
    ← hasEvidenceInFavor_iff_one_lt_relativeBeliefRatio hpAc, hasEvidenceInFavor_compl_iff hA]

/-- For probability measures and measurable `A` with `0 < prior.real A < 1`, `RB(A) = 1` iff
`RB(Aᶜ) = 1`. -/
theorem relativeBeliefRatio_eq_one_iff_compl_eq_one {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) :
    relativeBeliefRatio prior post A = 1 ↔ relativeBeliefRatio prior post Aᶜ = 1 := by
  have hpAc : 0 < prior.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  rw [← hasNoEvidenceEitherWay_iff_relativeBeliefRatio_eq_one hp0,
    ← hasNoEvidenceEitherWay_iff_relativeBeliefRatio_eq_one hpAc,
    hasNoEvidenceEitherWay_compl_iff hA]

/-- When there is evidence in favor of `A` and `post.real A < 1`, `RB(A) < BF(A)`. -/
theorem relativeBeliefRatio_lt_bayesFactor_of_hasEvidenceInFavor {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) (hpost1 : post.real A < 1)
    (hfav : hasEvidenceInFavor prior post A) :
    relativeBeliefRatio prior post A < bayesFactor prior post A := by
  have hrb1 : 1 < relativeBeliefRatio prior post A :=
    (hasEvidenceInFavor_iff_one_lt_relativeBeliefRatio hp0).mp hfav
  have hrbc_lt : relativeBeliefRatio prior post Aᶜ < 1 :=
    (one_lt_relativeBeliefRatio_iff_compl_lt_one hA hp0 hp1).mp hrb1
  have hpAc : 0 < prior.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  have hpostAc : 0 < post.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
  have hrbc_pos : 0 < relativeBeliefRatio prior post Aᶜ := by
    rw [relativeBeliefRatio_apply]; exact div_pos hpostAc hpAc
  rw [bayesFactor_eq_div_relativeBeliefRatio, lt_div_iff₀ hrbc_pos]
  nlinarith

/-- When `1 ≤ relativeBeliefRatio prior post A` and `post.real A < 1`, `RB(A) ≤ BF(A)`. -/
theorem relativeBeliefRatio_le_bayesFactor_of_one_le {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) (hpost1 : post.real A < 1)
    (hle : 1 ≤ relativeBeliefRatio prior post A) :
    relativeBeliefRatio prior post A ≤ bayesFactor prior post A := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hbf1 := (hasNoEvidenceEitherWay_iff_bayesFactor_eq_one hA hp0 hp1).mp
      ((hasNoEvidenceEitherWay_iff_relativeBeliefRatio_eq_one hp0).mpr heq.symm)
    linarith
  · exact (relativeBeliefRatio_lt_bayesFactor_of_hasEvidenceInFavor hA hp0 hp1 hpost1
      ((hasEvidenceInFavor_iff_one_lt_relativeBeliefRatio hp0).mpr hlt)).le

/-- Unconditional extended-real domination: for any probability measures `prior` and `post`
(including `post A = 1`), if there is evidence in favor of `A`, then
`relativeBeliefRatioENNReal prior post A < bayesFactorENNReal prior post A`. -/
theorem relativeBeliefRatioENNReal_lt_bayesFactorENNReal_of_hasEvidenceInFavor
    {prior post : Measure Θ} [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ}
    (hA : MeasurableSet A) (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1)
    (hfav : hasEvidenceInFavor prior post A) :
    relativeBeliefRatioENNReal prior post A < bayesFactorENNReal prior post A := by
  rcases eq_or_lt_of_le (measureReal_le_one_of_prob (μ := post) A) with hpost_eq | hpost_lt
  · rw [bayesFactorENNReal_eq_top_of_probReal_eq_one hA hp1 hpost_eq]
    exact (ENNReal.div_ne_top (measure_ne_top post A)
      ((measureReal_ne_zero_iff).mp hp0.ne')).lt_top
  · have hpAc : 0 < prior.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
    have hpostAc : 0 < post.real Aᶜ := by rw [probReal_compl_eq_one_sub hA]; linarith
    have hlt := relativeBeliefRatio_lt_bayesFactor_of_hasEvidenceInFavor hA hp0 hp1 hpost_lt hfav
    have hbf_pos : 0 < bayesFactor prior post A := by
      have hrb_nn : 0 ≤ relativeBeliefRatio prior post A := by
        rw [relativeBeliefRatio_apply]; exact div_nonneg measureReal_nonneg hp0.le
      linarith
    rw [← ofReal_relativeBeliefRatio hp0, ← ofReal_bayesFactor hp0 hpAc hpostAc]
    exact (ENNReal.ofReal_lt_ofReal_iff hbf_pos).mpr hlt

/-- When there is evidence against `A`,
`bayesFactor prior post A ≤ relativeBeliefRatio prior post A`. -/
theorem bayesFactor_le_relativeBeliefRatio_of_hasEvidenceAgainst {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) (hag : hasEvidenceAgainst prior post A) :
    bayesFactor prior post A ≤ relativeBeliefRatio prior post A := by
  have hrbc_gt : 1 < relativeBeliefRatio prior post Aᶜ :=
    (relativeBeliefRatio_lt_one_iff_one_lt_compl hA hp0 hp1).mp
      ((hasEvidenceAgainst_iff_relativeBeliefRatio_lt_one hp0).mp hag)
  rw [bayesFactor_eq_div_relativeBeliefRatio]
  exact div_le_self (div_nonneg measureReal_nonneg hp0.le) hrbc_gt.le

/-- When there is evidence against `A` and `0 < post.real A`, `BF(A) < RB(A)`. -/
theorem bayesFactor_lt_relativeBeliefRatio_of_hasEvidenceAgainst {prior post : Measure Θ}
    [IsProbabilityMeasure prior] [IsProbabilityMeasure post] {A : Set Θ} (hA : MeasurableSet A)
    (hp0 : 0 < prior.real A) (hp1 : prior.real A < 1) (hpost0 : 0 < post.real A)
    (hag : hasEvidenceAgainst prior post A) :
    bayesFactor prior post A < relativeBeliefRatio prior post A := by
  have hrbc_gt : 1 < relativeBeliefRatio prior post Aᶜ :=
    (relativeBeliefRatio_lt_one_iff_one_lt_compl hA hp0 hp1).mp
      ((hasEvidenceAgainst_iff_relativeBeliefRatio_lt_one hp0).mp hag)
  rw [bayesFactor_eq_div_relativeBeliefRatio]
  exact div_lt_self (div_pos hpost0 hp0) hrbc_gt

private noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private theorem isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  constructor
  simp only [bernoulliBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
    add_sub_cancel, ENNReal.ofReal_one]

private theorem bernoulliBoolMeasure_real_true {p : ℝ} (hp0 : 0 ≤ p) :
    (bernoulliBoolMeasure p).real {true} = p := by
  simp [bernoulliBoolMeasure, Measure.real, ENNReal.toReal_ofReal hp0]

/-- Two pairs `(prior₁, post₁)` and `(prior₂, post₂)` of probability measures on `Bool` with
interior probabilities on `{true}` have equal Bayes factors (`= 2`) yet distinct relative belief
ratios (`3 / 2` vs `4 / 3`), proving `relativeBeliefRatio` is not a function of `bayesFactor`
alone. -/
theorem exists_bool_same_bayesFactor_ne_relativeBeliefRatio :
    ∃ (prior₁ post₁ prior₂ post₂ : Measure Bool),
      IsProbabilityMeasure prior₁ ∧ IsProbabilityMeasure post₁ ∧
      IsProbabilityMeasure prior₂ ∧ IsProbabilityMeasure post₂ ∧
      0 < prior₁.real {true} ∧ prior₁.real {true} < 1 ∧
      0 < post₁.real {true} ∧ post₁.real {true} < 1 ∧
      0 < prior₂.real {true} ∧ prior₂.real {true} < 1 ∧
      0 < post₂.real {true} ∧ post₂.real {true} < 1 ∧
      bayesFactor prior₁ post₁ {true} = bayesFactor prior₂ post₂ {true} ∧
      relativeBeliefRatio prior₁ post₁ {true} ≠ relativeBeliefRatio prior₂ post₂ {true} := by
  refine ⟨bernoulliBoolMeasure (1 / 3), bernoulliBoolMeasure (1 / 2),
    bernoulliBoolMeasure (1 / 2), bernoulliBoolMeasure (2 / 3), ?_⟩
  have hpr₁ := isProbabilityMeasure_bernoulliBoolMeasure (p := 1 / 3) (by norm_num) (by norm_num)
  have hpost₁ := isProbabilityMeasure_bernoulliBoolMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hpost₂ := isProbabilityMeasure_bernoulliBoolMeasure (p := 2 / 3) (by norm_num) (by norm_num)
  refine ⟨hpr₁, hpost₁, hpost₁, hpost₂, ?_⟩
  simp only [bayesFactor_apply, relativeBeliefRatio_apply,
    probReal_compl_eq_one_sub (measurableSet_singleton true),
    bernoulliBoolMeasure_real_true (by norm_num : (0 : ℝ) ≤ 1 / 3),
    bernoulliBoolMeasure_real_true (by norm_num : (0 : ℝ) ≤ 1 / 2),
    bernoulliBoolMeasure_real_true (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  norm_num

end SimplicityAndProposition2

/-! ### Incoherence and Subpopulation Non-Monotonicity -/

section Incoherence

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma cond_subset_weights {P : Measure Ω} {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (hPA : 0 < P.real A) (hPBA : 0 < P.real (B \ A))
    (hB_fin : P B ≠ ⊤) :
    P[|B].real A + P[|B].real (B \ A) = 1 ∧ 0 < P[|B].real A ∧ 0 < P[|B].real (B \ A) := by
  have hPB : P.real B = P.real A + P.real (B \ A) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hAB]
    exact measureReal_union disjoint_sdiff_self_right (hB.diff hA)
      (measure_ne_top_of_subset hAB hB_fin) (measure_ne_top_of_subset Set.sdiff_subset hB_fin)
  have hPB_pos : 0 < P.real B := by linarith
  have hwA : P[|B].real A = P.real A / P.real B := ProbabilityTheory.cond_real_of_subset hA hAB
  have hwBA : P[|B].real (B \ A) = P.real (B \ A) / P.real B :=
    ProbabilityTheory.cond_real_of_subset (hB.diff hA) Set.sdiff_subset
  rw [hwA, hwBA]
  exact ⟨by rw [← add_div, ← hPB, div_self hPB_pos.ne'], div_pos hPA hPB_pos, div_pos hPBA hPB_pos⟩

/-- Convex-combination decomposition: when `A ⊆ B` are measurable with `0 < P.real A`,
`0 < P.real (B \ A)`, and `0 < P.real C` for measurable `C`, `RB(B | C)` is the `P[|B]`-weighted
combination `RB(A | C) * P[|B].real A + RB(B \ A | C) * P[|B].real (B \ A)`. -/
theorem condRelativeBeliefRatio_subset_decomp {P : Measure Ω} [IsProbabilityMeasure P]
    {A B C : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAB : A ⊆ B) (hPA : 0 < P.real A) (hPBA : 0 < P.real (B \ A)) (hPC : 0 < P.real C) :
    condRelativeBeliefRatio P B C =
      condRelativeBeliefRatio P A C * P[|B].real A +
        condRelativeBeliefRatio P (B \ A) C * P[|B].real (B \ A) := by
  classical
  have hPB : 0 < P.real B := by
    rw [← Set.union_sdiff_cancel hAB, measureReal_union disjoint_sdiff_self_right (hB.diff hA)]
    linarith
  have hinter : B ∩ C = (A ∩ C) ∪ ((B \ A) ∩ C) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
    exact ⟨fun ⟨hωB, hωC⟩ ↦ if hωA : ω ∈ A then Or.inl ⟨hωA, hωC⟩ else Or.inr ⟨⟨hωB, hωA⟩, hωC⟩,
      fun h ↦ h.elim (fun ⟨hωA, hωC⟩ ↦ ⟨hAB hωA, hωC⟩) (fun ⟨⟨hωB, _⟩, hωC⟩ ↦ ⟨hωB, hωC⟩)⟩
  have hdisj : Disjoint (A ∩ C) ((B \ A) ∩ C) :=
    disjoint_sdiff_self_right.mono Set.inter_subset_left Set.inter_subset_left
  rw [condRelativeBeliefRatio_eq_div_mul P hC, condRelativeBeliefRatio_eq_div_mul P hC,
    condRelativeBeliefRatio_eq_div_mul P hC, ProbabilityTheory.cond_real_of_subset hA hAB,
    ProbabilityTheory.cond_real_of_subset (hB.diff hA) Set.sdiff_subset, hinter,
    measureReal_union hdisj ((hB.diff hA).inter hC)]
  field_simp [hPA.ne', hPBA.ne', hPB.ne', hPC.ne']

/-- When `A ⊆ B` are measurable events and `A`, `B \ A`, and `C` have positive probability,
`RB(B | C) < RB(A | C)` iff `RB(B \ A | C) < RB(A | C)`. -/
theorem condRelativeBeliefRatio_lt_iff_sdiff_lt {P : Measure Ω} [IsProbabilityMeasure P]
    {A B C : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAB : A ⊆ B) (hPA : 0 < P.real A) (hPBA : 0 < P.real (B \ A)) (hPC : 0 < P.real C) :
    condRelativeBeliefRatio P B C < condRelativeBeliefRatio P A C ↔
      condRelativeBeliefRatio P (B \ A) C < condRelativeBeliefRatio P A C := by
  obtain ⟨hw_sum, _, hwBA_pos⟩ := cond_subset_weights hA hB hAB hPA hPBA (measure_ne_top P B)
  have hwA_eq : P[|B].real A = 1 - P[|B].real (B \ A) := by linarith
  rw [condRelativeBeliefRatio_subset_decomp hA hB hC hAB hPA hPBA hPC, hwA_eq]
  constructor
  · intro h
    have hmul :
        (condRelativeBeliefRatio P (B \ A) C - condRelativeBeliefRatio P A C) *
          P[|B].real (B \ A) < 0 := by linarith
    exact sub_neg.mp (neg_of_mul_neg_left hmul hwBA_pos.le)
  · intro h
    have hmul :
        (condRelativeBeliefRatio P (B \ A) C - condRelativeBeliefRatio P A C) *
          P[|B].real (B \ A) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr h) hwBA_pos
    linarith

/-- Characterization of simultaneous evidence in favor of `A ⊆ B` (`1 < RB(A | C)`) and evidence
against `B` (`RB(B | C) < 1`): `RB(B | C) < 1` iff `RB(B \ A | C) < 1` and
`P[|B].real A < (1 - RB(B \ A | C)) / (RB(A | C) - RB(B \ A | C))`. -/
theorem condRelativeBeliefRatio_lt_one_iff_of_one_lt {P : Measure Ω} [IsProbabilityMeasure P]
    {A B C : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAB : A ⊆ B) (hPA : 0 < P.real A) (hPBA : 0 < P.real (B \ A)) (hPC : 0 < P.real C)
    (hRBA : 1 < condRelativeBeliefRatio P A C) :
    condRelativeBeliefRatio P B C < 1 ↔
      condRelativeBeliefRatio P (B \ A) C < 1 ∧
        P[|B].real A <
          (1 - condRelativeBeliefRatio P (B \ A) C) /
            (condRelativeBeliefRatio P A C - condRelativeBeliefRatio P (B \ A) C) := by
  obtain ⟨hw_sum, hwA_pos, hwBA_pos⟩ := cond_subset_weights hA hB hAB hPA hPBA (measure_ne_top P B)
  rw [condRelativeBeliefRatio_subset_decomp hA hB hC hAB hPA hPBA hPC]
  constructor
  · intro hlt
    have hrBA_lt : condRelativeBeliefRatio P (B \ A) C < 1 := by
      by_contra hge; push Not at hge; nlinarith
    refine ⟨hrBA_lt, (lt_div_iff₀ (by linarith)).mpr (by nlinarith)⟩
  · rintro ⟨hrBA_lt, hw_lt⟩
    have hmul := (lt_div_iff₀ (by linarith)).mp hw_lt
    nlinarith

/-- Four-outcome probability measure on `Fin 4` modeling vaccinated graduates over 20 (`0`, mass
`1/10`), vaccinated non-graduates over 20 (`1`, mass `1/10`), unvaccinated non-graduates over 20
(`2`, mass `6/10`), and vaccinated individuals not over 20 (`3`, mass `2/10`). -/
noncomputable def incoherenceExampleMeasure : Measure (Fin 4) :=
  ENNReal.ofReal (1 / 10) • Measure.dirac 0 + ENNReal.ofReal (1 / 10) • Measure.dirac 1 +
    ENNReal.ofReal (6 / 10) • Measure.dirac 2 + ENNReal.ofReal (2 / 10) • Measure.dirac 3

/-- `incoherenceExampleMeasure` is a probability measure on `Fin 4`. -/
instance instIsProbabilityMeasureIncoherenceExample :
    IsProbabilityMeasure incoherenceExampleMeasure := by
  constructor
  simp only [incoherenceExampleMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem incoherenceExampleMeasure_real (S : Set (Fin 4)) [DecidablePred (· ∈ S)] :
    incoherenceExampleMeasure.real S =
      (if (0 : Fin 4) ∈ S then (1 / 10 : ℝ) else 0) +
      (if (1 : Fin 4) ∈ S then (1 / 10 : ℝ) else 0) +
      (if (2 : Fin 4) ∈ S then (6 / 10 : ℝ) else 0) +
      (if (3 : Fin 4) ∈ S then (2 / 10 : ℝ) else 0) := by
  have hval : incoherenceExampleMeasure S =
      ENNReal.ofReal (1 / 10) * (if (0 : Fin 4) ∈ S then 1 else 0) +
      ENNReal.ofReal (1 / 10) * (if (1 : Fin 4) ∈ S then 1 else 0) +
      ENNReal.ofReal (6 / 10) * (if (2 : Fin 4) ∈ S then 1 else 0) +
      ENNReal.ofReal (2 / 10) * (if (3 : Fin 4) ∈ S then 1 else 0) := by
    simp [incoherenceExampleMeasure, Set.indicator_apply]
  rw [Measure.real, hval]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul]
  have h0 : (ENNReal.ofReal (1 / 10)).toReal = 1 / 10 := ENNReal.toReal_ofReal (by norm_num)
  have h6 : (ENNReal.ofReal (6 / 10)).toReal = 6 / 10 := ENNReal.toReal_ofReal (by norm_num)
  have h2 : (ENNReal.ofReal (2 / 10)).toReal = 2 / 10 := ENNReal.toReal_ofReal (by norm_num)
  simp only [h0, h6, h2]
  split_ifs <;> simp

/-- Concrete subpopulation reversal witness on `Fin 4`: with `A = {0}`, `B = {0, 1, 2}`, and
`C = {0, 1, 3}`, all standing positivity hypotheses hold, `A ⊆ B`, `RB(A | C) = 5 / 2 > 1`, and
`RB(B | C) = 5 / 8 < 1` (with the same reversal `BF(A | C) > 1 > BF(B | C)`). -/
theorem incoherenceExampleMeasure_reversal :
    let P := incoherenceExampleMeasure
    let A : Set (Fin 4) := {0}
    let B : Set (Fin 4) := {0, 1, 2}
    let C : Set (Fin 4) := {0, 1, 3}
    A ⊆ B ∧ 0 < P.real A ∧ 0 < P.real (B \ A) ∧ 0 < P.real C ∧
      condRelativeBeliefRatio P A C = 5 / 2 ∧ condRelativeBeliefRatio P (B \ A) C = 5 / 14 ∧
      condRelativeBeliefRatio P B C = 5 / 8 ∧ 1 < condRelativeBeliefRatio P A C ∧
      condRelativeBeliefRatio P B C < 1 ∧ 1 < condBayesFactor P A C ∧
      condBayesFactor P B C < 1 := by
  classical
  dsimp only
  have hC_meas : MeasurableSet ({0, 1, 3} : Set (Fin 4)) := MeasurableSet.of_discrete
  have hPA : incoherenceExampleMeasure.real {0} = 1 / 10 := by
    rw [incoherenceExampleMeasure_real]; norm_num
  have hPB : incoherenceExampleMeasure.real {0, 1, 2} = 8 / 10 := by
    rw [incoherenceExampleMeasure_real]; norm_num [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hPBA : incoherenceExampleMeasure.real ({0, 1, 2} \ {0}) = 7 / 10 := by
    rw [incoherenceExampleMeasure_real]
    norm_num [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hPC : incoherenceExampleMeasure.real {0, 1, 3} = 4 / 10 := by
    rw [incoherenceExampleMeasure_real]; norm_num [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hrA : condRelativeBeliefRatio incoherenceExampleMeasure {0} {0, 1, 3} = 5 / 2 := by
    rw [condRelativeBeliefRatio_eq_div_mul _ hC_meas, hPA, hPC, incoherenceExampleMeasure_real]
    norm_num [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hrBA :
      condRelativeBeliefRatio incoherenceExampleMeasure ({0, 1, 2} \ {0}) {0, 1, 3} = 5 / 14 := by
    rw [condRelativeBeliefRatio_eq_div_mul _ hC_meas, hPBA, hPC, incoherenceExampleMeasure_real]
    norm_num [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hrB : condRelativeBeliefRatio incoherenceExampleMeasure {0, 1, 2} {0, 1, 3} = 5 / 8 := by
    rw [condRelativeBeliefRatio_eq_div_mul _ hC_meas, hPB, hPC, incoherenceExampleMeasure_real]
    norm_num [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have : IsProbabilityMeasure (incoherenceExampleMeasure[|{0, 1, 3}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (by rw [← measureReal_ne_zero_iff, hPC]; norm_num)
  have hcondA_lt1 : incoherenceExampleMeasure[|{0, 1, 3}].real {0} < 1 := by
    have hdiv := hrA; rw [condRelativeBeliefRatio_apply, hPA] at hdiv; linarith
  have hcondB_lt1 : incoherenceExampleMeasure[|{0, 1, 3}].real {0, 1, 2} < 1 := by
    have hdiv := hrB; rw [condRelativeBeliefRatio_apply, hPB] at hdiv; linarith
  have hbfA : 1 < condBayesFactor incoherenceExampleMeasure {0} {0, 1, 3} := by
    rw [condBayesFactor_def, ← hasEvidenceInFavor_iff_one_lt_bayesFactor MeasurableSet.of_discrete
      (by linarith) (by linarith) hcondA_lt1,
      hasEvidenceInFavor_iff_one_lt_relativeBeliefRatio (by linarith),
      ← condRelativeBeliefRatio_eq_relativeBeliefRatio, hrA]; norm_num
  have hbfB : condBayesFactor incoherenceExampleMeasure {0, 1, 2} {0, 1, 3} < 1 := by
    rw [condBayesFactor_def, ← hasEvidenceAgainst_iff_bayesFactor_lt_one MeasurableSet.of_discrete
      (by linarith) (by linarith) hcondB_lt1,
      hasEvidenceAgainst_iff_relativeBeliefRatio_lt_one (by linarith),
      ← condRelativeBeliefRatio_eq_relativeBeliefRatio, hrB]; norm_num
  exact ⟨by intro x hx; simp only [Set.mem_singleton_iff] at hx; simp [hx],
    by linarith, by linarith, by linarith, hrA, hrBA, hrB, by linarith, by linarith, hbfA, hbfB⟩

end Incoherence

/-! ### Prosecutor's Fallacy and Absence of a Universal Bayes Factor Strength Scale -/

section ProsecutorsFallacy

/-- Uniform probability distribution on a finite population `Fin N` of size `N`. -/
noncomputable def prosecutorUniformMeasure (N : ℕ) : Measure (Fin N) :=
  ProbabilityTheory.uniformOn Set.univ

theorem prosecutorUniformMeasure_def (N : ℕ) :
    prosecutorUniformMeasure N = ProbabilityTheory.uniformOn Set.univ := by rfl

/-- Whenever `0 < N`, `prosecutorUniformMeasure N` is a probability measure on `Fin N`. -/
theorem isProbabilityMeasure_prosecutorUniformMeasure {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (prosecutorUniformMeasure N) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [prosecutorUniformMeasure_def]; infer_instance

/-- Under `prosecutorUniformMeasure N`, a trait subset `T` of size `m` has probability `m / N`. -/
theorem prosecutorUniformMeasure_real_finset {N m : ℕ} (T : Finset (Fin N)) (hcard : T.card = m) :
    (prosecutorUniformMeasure N).real (T : Set (Fin N)) = (m : ℝ) / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Finset.eq_empty_of_isEmpty T]
  · have hm : prosecutorUniformMeasure N (T : Set (Fin N)) = (m : ℝ≥0∞) / (N : ℝ≥0∞) := by
      rw [prosecutorUniformMeasure_def, ← Finset.coe_univ, uniformOn_apply_finset,
        Finset.univ_inter, hcard, Finset.card_univ, Fintype.card_fin]
    rw [Measure.real, hm, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Under `prosecutorUniformMeasure N`, each singleton `{g}` has prior probability `1 / N`. -/
theorem prosecutorUniformMeasure_real_singleton {N : ℕ} (g : Fin N) :
    (prosecutorUniformMeasure N).real ({g} : Set (Fin N)) = 1 / (N : ℝ) := by
  simpa using prosecutorUniformMeasure_real_finset ({g} : Finset (Fin N)) (Finset.card_singleton g)

/-- Conditional probability `P(T | {g}) = 1` of possessing trait `T` given guilt when `g ∈ T`. -/
theorem cond_prosecutorUniformMeasure_trait_given_guilty {N : ℕ} (g : Fin N)
    (T : Finset (Fin N)) (hg : g ∈ T) :
    (prosecutorUniformMeasure N)[|({g} : Set (Fin N))].real (T : Set (Fin N)) = 1 := by
  have hsub : ({g} : Set (Fin N)) ⊆ (T : Set (Fin N)) := by
    intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact hg
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply' (measurableSet_singleton g), Set.inter_eq_right.mpr hsub,
    ENNReal.toReal_inv, ← Measure.real, prosecutorUniformMeasure_real_singleton g]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.pos.ne'
  field_simp [hN_ne]

/-- Posterior probability of guilt `P({g} | T) = 1 / m` given trait `T` of size `m` containing `g`.
-/
theorem cond_prosecutorUniformMeasure_guilty_given_trait {N m : ℕ} (g : Fin N)
    (T : Finset (Fin N)) (hg : g ∈ T) (hcard : T.card = m) :
    (prosecutorUniformMeasure N)[|(T : Set (Fin N))].real ({g} : Set (Fin N)) = 1 / (m : ℝ) := by
  have hm_pos : 0 < m := by rw [← hcard]; exact Finset.card_pos.mpr ⟨g, hg⟩
  have hsub : ({g} : Set (Fin N)) ⊆ (T : Set (Fin N)) := by
    intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact hg
  rw [ProbabilityTheory.cond_real_of_subset (measurableSet_singleton g) hsub,
    prosecutorUniformMeasure_real_singleton g, prosecutorUniformMeasure_real_finset T hcard]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.pos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  field_simp [hN_ne, hm_ne]

/-- Relative belief ratio `RB({g} | T) = N / m` of guilt given trait `T` of size `m`. -/
theorem condRelativeBeliefRatio_prosecutorUniformMeasure {N m : ℕ} (g : Fin N)
    (T : Finset (Fin N)) (hg : g ∈ T) (hcard : T.card = m) :
    condRelativeBeliefRatio (prosecutorUniformMeasure N) {g} (T : Set (Fin N)) =
      (N : ℝ) / (m : ℝ) := by
  have hm_pos : 0 < m := by rw [← hcard]; exact Finset.card_pos.mpr ⟨g, hg⟩
  rw [condRelativeBeliefRatio_apply,
    cond_prosecutorUniformMeasure_guilty_given_trait g T hg hcard,
    prosecutorUniformMeasure_real_singleton g]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.pos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  field_simp [hN_ne, hm_ne]

/-- Bayes factor `BF({g} | T) = (N - 1) / (m - 1)` of guilt given trait `T` of size `m > 1`. -/
theorem condBayesFactor_prosecutorUniformMeasure {N m : ℕ} (g : Fin N) (T : Finset (Fin N))
    (hg : g ∈ T) (hcard : T.card = m) (hm : 1 < m) :
    condBayesFactor (prosecutorUniformMeasure N) {g} (T : Set (Fin N)) =
      ((N : ℝ) - 1) / ((m : ℝ) - 1) := by
  have hm_le_N : m ≤ N := by
    have hle : T.card ≤ Fintype.card (Fin N) := Finset.card_le_univ T
    simpa [hcard] using hle
  have hN1 : 1 < N := lt_of_lt_of_le hm hm_le_N
  have hN0 : 0 < N := zero_lt_one.trans hN1
  have : IsProbabilityMeasure (prosecutorUniformMeasure N) :=
    isProbabilityMeasure_prosecutorUniformMeasure hN0
  have hPT_ne : prosecutorUniformMeasure N (T : Set (Fin N)) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, prosecutorUniformMeasure_real_finset T hcard]
    exact (div_pos (Nat.cast_pos.mpr (zero_lt_one.trans hm)) (Nat.cast_pos.mpr hN0)).ne'
  have : IsProbabilityMeasure ((prosecutorUniformMeasure N)[|(T : Set (Fin N))]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hPT_ne
  have hg_meas : MeasurableSet ({g} : Set (Fin N)) := measurableSet_singleton g
  rw [condBayesFactor_apply, probReal_compl_eq_one_sub hg_meas, probReal_compl_eq_one_sub hg_meas,
    cond_prosecutorUniformMeasure_guilty_given_trait g T hg hcard,
    prosecutorUniformMeasure_real_singleton g]
  have hm_r : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm
  have hN_r : (1 : ℝ) < N := Nat.one_lt_cast.mpr hN1
  field_simp [show (m : ℝ) ≠ 0 by linarith, show (N : ℝ) ≠ 0 by linarith,
    show (m : ℝ) - 1 ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith]

/-- Whenever `1 < m < N`, possessing the trait yields `1 < RB({g} | T) < BF({g} | T)`. -/
theorem one_lt_prosecutor_evidence_and_bayesFactor_gt {N m : ℕ} (g : Fin N) (T : Finset (Fin N))
    (hg : g ∈ T) (hcard : T.card = m) (hm : 1 < m) (hN : m < N) :
    1 < condRelativeBeliefRatio (prosecutorUniformMeasure N) {g} (T : Set (Fin N)) ∧
      condRelativeBeliefRatio (prosecutorUniformMeasure N) {g} (T : Set (Fin N)) <
        condBayesFactor (prosecutorUniformMeasure N) {g} (T : Set (Fin N)) := by
  rw [condRelativeBeliefRatio_prosecutorUniformMeasure g T hg hcard,
    condBayesFactor_prosecutorUniformMeasure g T hg hcard hm]
  have hm_r : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm
  have hN_r : (m : ℝ) < N := Nat.cast_lt.mpr hN
  refine ⟨(one_lt_div (by linarith)).mpr hN_r, ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem exists_prosecutor_instance {N m : ℕ} (hm : 1 ≤ m) (hN : m < N) :
    ∃ (g : Fin N) (T : Finset (Fin N)), g ∈ T ∧ T.card = m :=
  ⟨⟨0, by omega⟩, Finset.Iio ⟨m, hN⟩, by simp only [Finset.mem_Iio, Fin.mk_lt_mk]; omega, by simp⟩

/-- Numerical calibration example (`N = 100000`, `m = 1000`): `BF > 100` ("decisive" on Jeffreys'
scale) while the posterior probability of guilt is `1 / 1000`. -/
theorem prosecutor_jeffreys_decisive_hundred_thousand :
    ∃ (g : Fin 100000) (T : Finset (Fin 100000)),
      g ∈ T ∧ T.card = 1000 ∧
      (prosecutorUniformMeasure 100000)[|(T : Set (Fin 100000))].real {g} = 1 / 1000 ∧
      100 < condBayesFactor (prosecutorUniformMeasure 100000) {g} (T : Set (Fin 100000)) := by
  obtain ⟨g, T, hg, hcard⟩ := exists_prosecutor_instance (N := 100000) (m := 1000)
    (by norm_num) (by norm_num)
  refine ⟨g, T, hg, hcard, ?_, ?_⟩
  · simpa using cond_prosecutorUniformMeasure_guilty_given_trait g T hg hcard
  · rw [condBayesFactor_prosecutorUniformMeasure g T hg hcard (by norm_num)]; norm_num

/-- Numerical calibration example (`N = 1000000`, `m = 1000`): `BF > 1000` while the posterior
probability of guilt remains `1 / 1000`. -/
theorem prosecutor_jeffreys_million :
    ∃ (g : Fin 1000000) (T : Finset (Fin 1000000)),
      g ∈ T ∧ T.card = 1000 ∧
      (prosecutorUniformMeasure 1000000)[|(T : Set (Fin 1000000))].real {g} = 1 / 1000 ∧
      1000 < condBayesFactor (prosecutorUniformMeasure 1000000) {g} (T : Set (Fin 1000000)) := by
  obtain ⟨g, T, hg, hcard⟩ := exists_prosecutor_instance (N := 1000000) (m := 1000)
    (by norm_num) (by norm_num)
  refine ⟨g, T, hg, hcard, ?_, ?_⟩
  · simpa using cond_prosecutorUniformMeasure_guilty_given_trait g T hg hcard
  · rw [condBayesFactor_prosecutorUniformMeasure g T hg hcard (by norm_num)]; norm_num

/-- For any fixed `m ≥ 2` and any arbitrarily large real threshold `M`, there exists `N > m` with
`condBayesFactor > M` while the posterior probability of guilt stays fixed at `1 / m`. -/
theorem exists_prosecutor_bayesFactor_gt_of_fixed_posterior {m : ℕ} (hm : 2 ≤ m) (M : ℝ) :
    ∃ N > m, ∃ (g : Fin N) (T : Finset (Fin N)),
      g ∈ T ∧ T.card = m ∧
      (prosecutorUniformMeasure N)[|(T : Set (Fin N))].real {g} = 1 / (m : ℝ) ∧
      M < condBayesFactor (prosecutorUniformMeasure N) {g} (T : Set (Fin N)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max M 1 * ((m : ℝ) - 1) + 1)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; linarith
  have hKm : m < K := by
    have h1 : 1 ≤ max M 1 := le_max_right M 1
    exact Nat.cast_lt.mp (lt_of_le_of_lt (by nlinarith) hK)
  obtain ⟨g, T, hg, hcard⟩ := exists_prosecutor_instance (by omega : 1 ≤ m) hKm
  refine ⟨K, hKm, g, T, hg, hcard,
    cond_prosecutorUniformMeasure_guilty_given_trait g T hg hcard, ?_⟩
  rw [condBayesFactor_prosecutorUniformMeasure g T hg hcard (by omega), lt_div_iff₀ hm1_pos]
  have hM : M ≤ max M 1 := le_max_left M 1
  nlinarith

/-- Refutation of a universal Bayes factor strength scale: for every integer `B ≥ 2` and every
`ε > 0`, there exist two Prosecutor's Fallacy contexts having the exact same Bayes factor `B`, yet
the second has posterior guilt probability `1 / 2` while the first has posterior guilt probability
strictly below `ε`. -/
theorem exists_prosecutor_same_bayesFactor_lt_posterior {B : ℕ} (hB : 2 ≤ B) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N₁ m₁ : ℕ) (g₁ : Fin N₁) (T₁ : Finset (Fin N₁))
      (N₂ m₂ : ℕ) (g₂ : Fin N₂) (T₂ : Finset (Fin N₂)),
      1 < m₁ ∧ m₁ < N₁ ∧ g₁ ∈ T₁ ∧ T₁.card = m₁ ∧
      1 < m₂ ∧ m₂ < N₂ ∧ g₂ ∈ T₂ ∧ T₂.card = m₂ ∧
      condBayesFactor (prosecutorUniformMeasure N₁) {g₁} (T₁ : Set (Fin N₁)) = B ∧
      condBayesFactor (prosecutorUniformMeasure N₂) {g₂} (T₂ : Set (Fin N₂)) = B ∧
      (prosecutorUniformMeasure N₁)[|(T₁ : Set (Fin N₁))].real {g₁} < ε ∧
      (prosecutorUniformMeasure N₂)[|(T₂ : Set (Fin N₂))].real {g₂} = 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let m₁ : ℕ := max (k + 1) 3
  let N₁ : ℕ := B * (m₁ - 1) + 1
  have hm₁_ge3 : 3 ≤ m₁ := le_max_right (k + 1) 3
  have hm₁_gt1 : 1 < m₁ := by omega
  have hN₁_gt : m₁ < N₁ := by
    have hmul : 2 * (m₁ - 1) ≤ B * (m₁ - 1) := Nat.mul_le_mul_right (m₁ - 1) hB
    dsimp only [N₁]
    omega
  have hN₂_gt : 2 < B + 1 := by omega
  obtain ⟨g₁, T₁, hg₁, hcard₁⟩ := exists_prosecutor_instance (by omega : 1 ≤ m₁) hN₁_gt
  obtain ⟨g₂, T₂, hg₂, hcard₂⟩ := exists_prosecutor_instance (by decide : 1 ≤ 2) hN₂_gt
  refine ⟨N₁, m₁, g₁, T₁, B + 1, 2, g₂, T₂, hm₁_gt1, hN₁_gt, hg₁, hcard₁,
    by decide, hN₂_gt, hg₂, hcard₂, ?_, ?_, ?_, ?_⟩
  · rw [condBayesFactor_prosecutorUniformMeasure g₁ T₁ hg₁ hcard₁ hm₁_gt1]
    have hN₁_cast : (N₁ : ℝ) - 1 = (B : ℝ) * ((m₁ : ℝ) - 1) := by
      have hm1_le : 1 ≤ m₁ := by omega
      have hsub : ((m₁ - 1 : ℕ) : ℝ) = (m₁ : ℝ) - 1 := by simp [Nat.cast_sub hm1_le]
      dsimp only [N₁]; push_cast; rw [hsub]; ring
    have hm₁_ne : (m₁ : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ m₁ := Nat.ofNat_le_cast.mpr hm₁_ge3; linarith
    rw [hN₁_cast, mul_div_cancel_right₀ _ hm₁_ne]
  · rw [condBayesFactor_prosecutorUniformMeasure g₂ T₂ hg₂ hcard₂ (by decide)]
    push_cast; ring
  · rw [cond_prosecutorUniformMeasure_guilty_given_trait g₁ T₁ hg₁ hcard₁]
    have hk_cast : (k : ℝ) + 1 ≤ m₁ := by exact_mod_cast (le_max_left (k + 1) 3)
    exact (one_div_le_one_div_of_le (by positivity) hk_cast).trans_lt hk
  · simpa using cond_prosecutorUniformMeasure_guilty_given_trait g₂ T₂ hg₂ hcard₂

end ProsecutorsFallacy

end Papers.arxiv_2301_08994
