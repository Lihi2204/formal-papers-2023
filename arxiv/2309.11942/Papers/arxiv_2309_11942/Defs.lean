module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose M. Peña, "On the Probability of
   Immunity", arXiv:2309.11942 (v1), https://arxiv.org/abs/2309.11942v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Principal-Stratum Identities for the Probability of Immunity

This module sets up the binary potential-outcomes model of Jose M. Peña, *On the Probability of
Immunity* (`arXiv:2309.11942v1`, Section 1): a binary exposure $X \in \{x, x'\}$ (`Bool`), binary
potential outcomes $Y_x, Y_{x'} \in \{y, y'\}$ (`Y true`, `Y false`), counterfactual consistency
via `ProbabilityTheory.realizedOutcome`, the four principal-stratum response types (immune, doomed,
benefited, harmed), observational, interventional, and conditional probabilities, and the
fundamental algebraic relations connecting `ATE` with $p(\text{immunity})$, $p(\text{benefit})$,
and $p(\text{harm})$.

## Main declarations

- `Papers.arxiv_2309_11942.immuneSet`, `Papers.arxiv_2309_11942.doomedSet`,
  `Papers.arxiv_2309_11942.benefitedSet`, `Papers.arxiv_2309_11942.harmedSet`:
  principal-stratum events on a sample space `Ω`.
- `Papers.arxiv_2309_11942.probImmunity`, `Papers.arxiv_2309_11942.probDoom`,
  `Papers.arxiv_2309_11942.probBenefit`, `Papers.arxiv_2309_11942.probHarm`: probabilities of
  the four response types under a measure `μ`.
- `Papers.arxiv_2309_11942.probYx`, `Papers.arxiv_2309_11942.probYxp`,
  `Papers.arxiv_2309_11942.probObsX`, `Papers.arxiv_2309_11942.probObsY`,
  `Papers.arxiv_2309_11942.probJoint`, `Papers.arxiv_2309_11942.condProb`,
  `Papers.arxiv_2309_11942.condEventProb`: interventional, observational, and conditional
  probabilities.
- `Papers.arxiv_2309_11942.probYx_eq_probImmunity_add_probBenefit`,
  `Papers.arxiv_2309_11942.probYxp_eq_probImmunity_add_probHarm`,
  `Papers.arxiv_2309_11942.ate_eq_probBenefit_sub_probHarm`: core Section 1 identities.

## Source correspondence

Source: `main.tex` (`arXiv:2309.11942v1`, Section 1).

- Section 1 (`main.tex:69-70`): `immuneSet`, `doomedSet`, `benefitedSet`, `harmedSet`,
  `probImmunity`, `probDoom`, `probBenefit`, `probHarm`.
- `\label{eq:MandP}` (`main.tex:72-75`): `ate_eq_probBenefit_sub_probHarm`,
  `probBenefit_eq_ate_of_probHarm_eq_zero`, `ate_eq_avgTreatmentEffect_indicator`.
- `\label{eq:pyx}` and `\label{eq:pyxp}` (`main.tex:81-87`):
  `probYx_eq_probImmunity_add_probBenefit`, `probYxp_eq_probImmunity_add_probHarm`,
  `probBenefit_eq_probYx_of_probImmunity_eq_zero`,
  `probHarm_eq_probYxp_of_probImmunity_eq_zero`, `probImmunity_eq_zero_of_probYxp_eq_zero`.

## Formalization Notes

None.
-/

open MeasureTheory Set

namespace Papers.arxiv_2309_11942

public section

section ResponseTypeSets

variable {Ω : Type*}

/-- The immune stratum `{ω | Y true ω = true ∧ Y false ω = true}` ($y_x \land y_{x'}$): units
that exhibit the positive outcome whether exposed or unexposed. -/
def immuneSet (Y : Bool → Ω → Bool) : Set Ω :=
  {ω | Y true ω = true ∧ Y false ω = true}

/-- Definitional equality for `immuneSet`. -/
theorem immuneSet_def (Y : Bool → Ω → Bool) :
    immuneSet Y = {ω | Y true ω = true ∧ Y false ω = true} := by
  simp only [immuneSet]

/-- Membership characterization for `immuneSet`. -/
@[simp, grind =] theorem mem_immuneSet_iff {Y : Bool → Ω → Bool} {ω : Ω} :
    ω ∈ immuneSet Y ↔ Y true ω = true ∧ Y false ω = true := by
  simp only [immuneSet, Set.mem_ofPred_eq]

/-- The doomed stratum `{ω | Y true ω = false ∧ Y false ω = false}` ($y'_x \land y'_{x'}$): units
that exhibit the negative outcome whether exposed or unexposed. -/
def doomedSet (Y : Bool → Ω → Bool) : Set Ω :=
  {ω | Y true ω = false ∧ Y false ω = false}

/-- Definitional equality for `doomedSet`. -/
theorem doomedSet_def (Y : Bool → Ω → Bool) :
    doomedSet Y = {ω | Y true ω = false ∧ Y false ω = false} := by
  simp only [doomedSet]

/-- Membership characterization for `doomedSet`. -/
@[simp, grind =] theorem mem_doomedSet_iff {Y : Bool → Ω → Bool} {ω : Ω} :
    ω ∈ doomedSet Y ↔ Y true ω = false ∧ Y false ω = false := by
  simp only [doomedSet, Set.mem_ofPred_eq]

/-- The benefited stratum `{ω | Y true ω = true ∧ Y false ω = false}` ($y_x \land y'_{x'}$): units
that exhibit the positive outcome if and only if exposed. -/
def benefitedSet (Y : Bool → Ω → Bool) : Set Ω :=
  {ω | Y true ω = true ∧ Y false ω = false}

/-- Definitional equality for `benefitedSet`. -/
theorem benefitedSet_def (Y : Bool → Ω → Bool) :
    benefitedSet Y = {ω | Y true ω = true ∧ Y false ω = false} := by
  simp only [benefitedSet]

/-- Membership characterization for `benefitedSet`. -/
@[simp, grind =] theorem mem_benefitedSet_iff {Y : Bool → Ω → Bool} {ω : Ω} :
    ω ∈ benefitedSet Y ↔ Y true ω = true ∧ Y false ω = false := by
  simp only [benefitedSet, Set.mem_ofPred_eq]

/-- The harmed stratum `{ω | Y true ω = false ∧ Y false ω = true}` ($y'_x \land y_{x'}$): units
that exhibit the positive outcome if and only if unexposed. -/
def harmedSet (Y : Bool → Ω → Bool) : Set Ω :=
  {ω | Y true ω = false ∧ Y false ω = true}

/-- Definitional equality for `harmedSet`. -/
theorem harmedSet_def (Y : Bool → Ω → Bool) :
    harmedSet Y = {ω | Y true ω = false ∧ Y false ω = true} := by
  simp only [harmedSet]

/-- Membership characterization for `harmedSet`. -/
@[simp, grind =] theorem mem_harmedSet_iff {Y : Bool → Ω → Bool} {ω : Ω} :
    ω ∈ harmedSet Y ↔ Y true ω = false ∧ Y false ω = true := by
  simp only [harmedSet, Set.mem_ofPred_eq]

/-- `immuneSet` and `benefitedSet` are disjoint. -/
theorem disjoint_immuneSet_benefitedSet (Y : Bool → Ω → Bool) :
    Disjoint (immuneSet Y) (benefitedSet Y) := by
  rw [Set.disjoint_left]; intro ω h1 h2; simp_all

/-- `immuneSet` and `harmedSet` are disjoint. -/
theorem disjoint_immuneSet_harmedSet (Y : Bool → Ω → Bool) :
    Disjoint (immuneSet Y) (harmedSet Y) := by
  rw [Set.disjoint_left]; intro ω h1 h2; simp_all

/-- `immuneSet` and `doomedSet` are disjoint. -/
theorem disjoint_immuneSet_doomedSet (Y : Bool → Ω → Bool) :
    Disjoint (immuneSet Y) (doomedSet Y) := by
  rw [Set.disjoint_left]; intro ω h1 h2; simp_all

/-- `benefitedSet` and `harmedSet` are disjoint. -/
theorem disjoint_benefitedSet_harmedSet (Y : Bool → Ω → Bool) :
    Disjoint (benefitedSet Y) (harmedSet Y) := by
  rw [Set.disjoint_left]; intro ω h1 h2; simp_all

/-- `benefitedSet` and `doomedSet` are disjoint. -/
theorem disjoint_benefitedSet_doomedSet (Y : Bool → Ω → Bool) :
    Disjoint (benefitedSet Y) (doomedSet Y) := by
  rw [Set.disjoint_left]; intro ω h1 h2; simp_all

/-- `harmedSet` and `doomedSet` are disjoint. -/
theorem disjoint_harmedSet_doomedSet (Y : Bool → Ω → Bool) :
    Disjoint (harmedSet Y) (doomedSet Y) := by
  rw [Set.disjoint_left]; intro ω h1 h2; simp_all

/-- The four response types partition the sample space `Ω`. -/
theorem responseTypes_union_eq_univ (Y : Bool → Ω → Bool) :
    immuneSet Y ∪ doomedSet Y ∪ benefitedSet Y ∪ harmedSet Y = univ := by
  ext ω; cases h1 : Y true ω <;> cases h0 : Y false ω <;> simp [h1, h0]

/-- `{ω | Y true ω = true}` decomposes into `immuneSet Y ∪ benefitedSet Y`. -/
theorem setOf_Y_true_eq_union (Y : Bool → Ω → Bool) :
    {ω | Y true ω = true} = immuneSet Y ∪ benefitedSet Y := by
  ext ω; cases h1 : Y true ω <;> cases h0 : Y false ω <;> simp [h1, h0]

/-- `{ω | Y false ω = true}` decomposes into `immuneSet Y ∪ harmedSet Y`. -/
theorem setOf_Y_false_eq_union (Y : Bool → Ω → Bool) :
    {ω | Y false ω = true} = immuneSet Y ∪ harmedSet Y := by
  ext ω; cases h1 : Y true ω <;> cases h0 : Y false ω <;> simp [h1, h0]

/-- `{ω | Y true ω = false}` decomposes into `doomedSet Y ∪ harmedSet Y`. -/
theorem setOf_Y_true_false_eq_union (Y : Bool → Ω → Bool) :
    {ω | Y true ω = false} = doomedSet Y ∪ harmedSet Y := by
  ext ω; cases h1 : Y true ω <;> cases h0 : Y false ω <;> simp [h1, h0]

/-- `{ω | Y false ω = false}` decomposes into `doomedSet Y ∪ benefitedSet Y`. -/
theorem setOf_Y_false_false_eq_union (Y : Bool → Ω → Bool) :
    {ω | Y false ω = false} = doomedSet Y ∪ benefitedSet Y := by
  ext ω; cases h1 : Y true ω <;> cases h0 : Y false ω <;> simp [h1, h0]

end ResponseTypeSets

section ConsistencySets

variable {Ω : Type*}

/-- Under counterfactual consistency (`Yobs = realizedOutcome X Y`), `benefitedSet Y` is covered
by `{ω | X ω = true ∧ Yobs ω = true} ∪ {ω | X ω = false ∧ Yobs ω = false}`. -/
theorem benefitedSet_subset_obsJoint (X : Ω → Bool) (Y : Bool → Ω → Bool) :
    benefitedSet Y ⊆
      {ω | X ω = true ∧ ProbabilityTheory.realizedOutcome X Y ω = true} ∪
        {ω | X ω = false ∧ ProbabilityTheory.realizedOutcome X Y ω = false} := by
  intro ω hω
  rw [mem_benefitedSet_iff] at hω
  cases hX : X ω
  · exact Or.inr ⟨hX, by simp [ProbabilityTheory.realizedOutcome_apply, hX, hω.2]⟩
  · exact Or.inl ⟨hX, by simp [ProbabilityTheory.realizedOutcome_apply, hX, hω.1]⟩

/-- Under counterfactual consistency, `harmedSet Y` is covered by
`{ω | X ω = true ∧ Yobs ω = false} ∪ {ω | X ω = false ∧ Yobs ω = true}`. -/
theorem harmedSet_subset_obsJoint (X : Ω → Bool) (Y : Bool → Ω → Bool) :
    harmedSet Y ⊆
      {ω | X ω = true ∧ ProbabilityTheory.realizedOutcome X Y ω = false} ∪
        {ω | X ω = false ∧ ProbabilityTheory.realizedOutcome X Y ω = true} := by
  intro ω hω
  rw [mem_harmedSet_iff] at hω
  cases hX : X ω
  · exact Or.inr ⟨hX, by simp [ProbabilityTheory.realizedOutcome_apply, hX, hω.2]⟩
  · exact Or.inl ⟨hX, by simp [ProbabilityTheory.realizedOutcome_apply, hX, hω.1]⟩

/-- Under counterfactual consistency, every immune unit exhibits `realizedOutcome X Y ω = true`. -/
theorem immuneSet_subset_realizedOutcome_true (X : Ω → Bool) (Y : Bool → Ω → Bool) :
    immuneSet Y ⊆ {ω | ProbabilityTheory.realizedOutcome X Y ω = true} := by
  intro ω hω
  rw [mem_immuneSet_iff] at hω
  cases hX : X ω <;> simp [ProbabilityTheory.realizedOutcome_apply, hX, hω.1, hω.2]

/-- Under counterfactual consistency, `{ω | realizedOutcome X Y ω = true}` is covered by
`benefitedSet Y ∪ {ω | Y false ω = true}`. -/
theorem setOf_realizedOutcome_true_subset_benefited_union_Yxp (X : Ω → Bool)
    (Y : Bool → Ω → Bool) :
    {ω | ProbabilityTheory.realizedOutcome X Y ω = true} ⊆
      benefitedSet Y ∪ {ω | Y false ω = true} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq, ProbabilityTheory.realizedOutcome_apply] at hω
  cases hX : X ω
  · exact Or.inr (by simpa [hX] using hω)
  · cases h0 : Y false ω
    · exact Or.inl (mem_benefitedSet_iff.mpr ⟨by simpa [hX] using hω, h0⟩)
    · exact Or.inr h0

end ConsistencySets

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of `immuneSet Y` from measurability of `Y true` and `Y false`. -/
theorem measurableSet_immuneSet {Y : Bool → Ω → Bool}
    (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) :
    MeasurableSet (immuneSet Y) := by
  rw [immuneSet_def]
  exact (h1 (measurableSet_singleton true)).inter (h0 (measurableSet_singleton true))

/-- Measurability of `doomedSet Y` from measurability of `Y true` and `Y false`. -/
theorem measurableSet_doomedSet {Y : Bool → Ω → Bool}
    (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) :
    MeasurableSet (doomedSet Y) := by
  rw [doomedSet_def]
  exact (h1 (measurableSet_singleton false)).inter (h0 (measurableSet_singleton false))

/-- Measurability of `benefitedSet Y` from measurability of `Y true` and `Y false`. -/
theorem measurableSet_benefitedSet {Y : Bool → Ω → Bool}
    (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) :
    MeasurableSet (benefitedSet Y) := by
  rw [benefitedSet_def]
  exact (h1 (measurableSet_singleton true)).inter (h0 (measurableSet_singleton false))

/-- Measurability of `harmedSet Y` from measurability of `Y true` and `Y false`. -/
theorem measurableSet_harmedSet {Y : Bool → Ω → Bool}
    (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) :
    MeasurableSet (harmedSet Y) := by
  rw [harmedSet_def]
  exact (h1 (measurableSet_singleton false)).inter (h0 (measurableSet_singleton true))

end Measurability

section Probabilities

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Probability of immunity $p(\text{immunity}) = P(Y_x = y, Y_{x'} = y)$. -/
noncomputable def probImmunity (Y : Bool → Ω → Bool) (μ : Measure Ω) : ℝ :=
  μ.real (immuneSet Y)

/-- Definitional equality for `probImmunity`. -/
theorem probImmunity_def (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probImmunity Y μ = μ.real (immuneSet Y) := by
  simp only [probImmunity]

/-- Probability of doom $p(\text{doom}) = P(Y_x = y', Y_{x'} = y')$. -/
noncomputable def probDoom (Y : Bool → Ω → Bool) (μ : Measure Ω) : ℝ :=
  μ.real (doomedSet Y)

/-- Definitional equality for `probDoom`. -/
theorem probDoom_def (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probDoom Y μ = μ.real (doomedSet Y) := by
  simp only [probDoom]

/-- Probability of benefit $p(\text{benefit}) = P(Y_x = y, Y_{x'} = y')$. -/
noncomputable def probBenefit (Y : Bool → Ω → Bool) (μ : Measure Ω) : ℝ :=
  μ.real (benefitedSet Y)

/-- Definitional equality for `probBenefit`. -/
theorem probBenefit_def (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probBenefit Y μ = μ.real (benefitedSet Y) := by
  simp only [probBenefit]

/-- Probability of harm $p(\text{harm}) = P(Y_x = y', Y_{x'} = y)$. -/
noncomputable def probHarm (Y : Bool → Ω → Bool) (μ : Measure Ω) : ℝ :=
  μ.real (harmedSet Y)

/-- Definitional equality for `probHarm`. -/
theorem probHarm_def (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probHarm Y μ = μ.real (harmedSet Y) := by
  simp only [probHarm]

/-- Interventional probability $p(y_x) = P(Y_x = y)$. -/
noncomputable def probYx (Y : Bool → Ω → Bool) (μ : Measure Ω) : ℝ :=
  μ.real {ω | Y true ω = true}

/-- Definitional equality for `probYx`. -/
theorem probYx_def (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probYx Y μ = μ.real {ω | Y true ω = true} := by
  simp only [probYx]

/-- Interventional probability $p(y_{x'}) = P(Y_{x'} = y)$. -/
noncomputable def probYxp (Y : Bool → Ω → Bool) (μ : Measure Ω) : ℝ :=
  μ.real {ω | Y false ω = true}

/-- Definitional equality for `probYxp`. -/
theorem probYxp_def (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probYxp Y μ = μ.real {ω | Y false ω = true} := by
  simp only [probYxp]

/-- Observational marginal probability $p(X = a)$. -/
noncomputable def probObsX (X : Ω → Bool) (a : Bool) (μ : Measure Ω) : ℝ :=
  μ.real {ω | X ω = a}

/-- Definitional equality for `probObsX`. -/
theorem probObsX_def (X : Ω → Bool) (a : Bool) (μ : Measure Ω) :
    probObsX X a μ = μ.real {ω | X ω = a} := by
  simp only [probObsX]

/-- Observational marginal probability $p(Y = b)$. -/
noncomputable def probObsY (Yobs : Ω → Bool) (b : Bool) (μ : Measure Ω) : ℝ :=
  μ.real {ω | Yobs ω = b}

/-- Definitional equality for `probObsY`. -/
theorem probObsY_def (Yobs : Ω → Bool) (b : Bool) (μ : Measure Ω) :
    probObsY Yobs b μ = μ.real {ω | Yobs ω = b} := by
  simp only [probObsY]

/-- Observational joint probability $p(X = a, Y = b)$. -/
noncomputable def probJoint (X Yobs : Ω → Bool) (a b : Bool) (μ : Measure Ω) : ℝ :=
  μ.real {ω | X ω = a ∧ Yobs ω = b}

/-- Definitional equality for `probJoint`. -/
theorem probJoint_def (X Yobs : Ω → Bool) (a b : Bool) (μ : Measure Ω) :
    probJoint X Yobs a b μ = μ.real {ω | X ω = a ∧ Yobs ω = b} := by
  simp only [probJoint]

/-- Conditional event probability $P(A \mid B) = \mu_{\mathbb{R}}(A \cap B) / \mu_{\mathbb{R}}(B)$
(evaluating to `0` when $\mu_{\mathbb{R}}(B) = 0$). -/
noncomputable def condEventProb (A B : Set Ω) (μ : Measure Ω) : ℝ :=
  μ.real (A ∩ B) / μ.real B

/-- Definitional equality for `condEventProb`. -/
theorem condEventProb_def (A B : Set Ω) (μ : Measure Ω) :
    condEventProb A B μ = μ.real (A ∩ B) / μ.real B := by
  simp only [condEventProb]

/-- Observational conditional probability $p(Y = b \mid X = a) = p(X = a, Y = b) / p(X = a)$
(evaluating to `0` when $p(X = a) = 0$). -/
noncomputable def condProb (Yobs X : Ω → Bool) (b a : Bool) (μ : Measure Ω) : ℝ :=
  probJoint X Yobs a b μ / probObsX X a μ

/-- Definitional equality for `condProb`. -/
theorem condProb_def (Yobs X : Ω → Bool) (b a : Bool) (μ : Measure Ω) :
    condProb Yobs X b a μ = probJoint X Yobs a b μ / probObsX X a μ := by
  simp only [condProb]

/-- Bridge expressing `condProb Yobs X b a μ` via `condEventProb`. -/
theorem condProb_eq_condEventProb (Yobs X : Ω → Bool) (b a : Bool) (μ : Measure Ω) :
    condProb Yobs X b a μ =
      condEventProb {ω | Yobs ω = b} {ω | X ω = a} μ := by
  rw [condProb_def, condEventProb_def, probJoint_def, probObsX_def]
  have hset : {ω | Yobs ω = b} ∩ {ω | X ω = a} = {ω | X ω = a ∧ Yobs ω = b} := by
    ext ω; simp [and_comm]
  rw [hset]

/-- Nonnegativity of `probImmunity`. -/
theorem probImmunity_nonneg (Y : Bool → Ω → Bool) (μ : Measure Ω) : 0 ≤ probImmunity Y μ := by
  rw [probImmunity_def]; exact measureReal_nonneg

/-- Nonnegativity of `probDoom`. -/
theorem probDoom_nonneg (Y : Bool → Ω → Bool) (μ : Measure Ω) : 0 ≤ probDoom Y μ := by
  rw [probDoom_def]; exact measureReal_nonneg

/-- Nonnegativity of `probBenefit`. -/
theorem probBenefit_nonneg (Y : Bool → Ω → Bool) (μ : Measure Ω) : 0 ≤ probBenefit Y μ := by
  rw [probBenefit_def]; exact measureReal_nonneg

/-- Nonnegativity of `probHarm`. -/
theorem probHarm_nonneg (Y : Bool → Ω → Bool) (μ : Measure Ω) : 0 ≤ probHarm Y μ := by
  rw [probHarm_def]; exact measureReal_nonneg

/-- Nonnegativity of `probYx`. -/
theorem probYx_nonneg (Y : Bool → Ω → Bool) (μ : Measure Ω) : 0 ≤ probYx Y μ := by
  rw [probYx_def]; exact measureReal_nonneg

/-- Nonnegativity of `probYxp`. -/
theorem probYxp_nonneg (Y : Bool → Ω → Bool) (μ : Measure Ω) : 0 ≤ probYxp Y μ := by
  rw [probYxp_def]; exact measureReal_nonneg

/-- Nonnegativity of `probObsX`. -/
theorem probObsX_nonneg (X : Ω → Bool) (a : Bool) (μ : Measure Ω) : 0 ≤ probObsX X a μ := by
  rw [probObsX_def]; exact measureReal_nonneg

/-- Nonnegativity of `probObsY`. -/
theorem probObsY_nonneg (Yobs : Ω → Bool) (b : Bool) (μ : Measure Ω) : 0 ≤ probObsY Yobs b μ := by
  rw [probObsY_def]; exact measureReal_nonneg

/-- Nonnegativity of `probJoint`. -/
theorem probJoint_nonneg (X Yobs : Ω → Bool) (a b : Bool) (μ : Measure Ω) :
    0 ≤ probJoint X Yobs a b μ := by
  rw [probJoint_def]; exact measureReal_nonneg

/-- Nonnegativity of `condEventProb`. -/
theorem condEventProb_nonneg (A B : Set Ω) (μ : Measure Ω) : 0 ≤ condEventProb A B μ := by
  rw [condEventProb_def]; exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- Nonnegativity of `condProb`. -/
theorem condProb_nonneg (Yobs X : Ω → Bool) (b a : Bool) (μ : Measure Ω) :
    0 ≤ condProb Yobs X b a μ := by
  rw [condProb_def]; exact div_nonneg (probJoint_nonneg X Yobs a b μ) (probObsX_nonneg X a μ)

private theorem measureReal_le_one_of_prob (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Set Ω) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

/-- Upper bound `probImmunity Y μ ≤ 1` under a probability measure. -/
theorem probImmunity_le_one (Y : Bool → Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    probImmunity Y μ ≤ 1 := by
  rw [probImmunity_def]; exact measureReal_le_one_of_prob μ _

/-- Upper bound `probBenefit Y μ ≤ 1` under a probability measure. -/
theorem probBenefit_le_one (Y : Bool → Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    probBenefit Y μ ≤ 1 := by
  rw [probBenefit_def]; exact measureReal_le_one_of_prob μ _

/-- Upper bound `probYx Y μ ≤ 1` under a probability measure. -/
theorem probYx_le_one (Y : Bool → Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    probYx Y μ ≤ 1 := by
  rw [probYx_def]; exact measureReal_le_one_of_prob μ _

/-- Upper bound `probYxp Y μ ≤ 1` under a probability measure. -/
theorem probYxp_le_one (Y : Bool → Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    probYxp Y μ ≤ 1 := by
  rw [probYxp_def]; exact measureReal_le_one_of_prob μ _

/-- Upper bound `probObsX X a μ ≤ 1` under a probability measure. -/
theorem probObsX_le_one (X : Ω → Bool) (a : Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    probObsX X a μ ≤ 1 := by
  rw [probObsX_def]; exact measureReal_le_one_of_prob μ _

/-- Upper bound `probObsY Yobs b μ ≤ 1` under a probability measure. -/
theorem probObsY_le_one (Yobs : Ω → Bool) (b : Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    probObsY Yobs b μ ≤ 1 := by
  rw [probObsY_def]; exact measureReal_le_one_of_prob μ _

/-- Upper bound `condEventProb A B μ ≤ 1` under a finite measure. -/
theorem condEventProb_le_one (A B : Set Ω) (μ : Measure Ω) [IsFiniteMeasure μ] :
    condEventProb A B μ ≤ 1 := by
  rw [condEventProb_def]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := B)) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    exact measureReal_mono Set.inter_subset_right

/-- Upper bound `condProb Yobs X b a μ ≤ 1` under a finite measure. -/
theorem condProb_le_one (Yobs X : Ω → Bool) (b a : Bool) (μ : Measure Ω)
    [IsFiniteMeasure μ] : condProb Yobs X b a μ ≤ 1 := by
  rw [condProb_eq_condEventProb]; exact condEventProb_le_one _ _ μ

/-- Multiplication identity `condEventProb A B μ * μ.real B = μ.real (A ∩ B)` when `μ.real B ≠ 0`.
-/
theorem condEventProb_mul (A B : Set Ω) (μ : Measure Ω) (hB : μ.real B ≠ 0) :
    condEventProb A B μ * μ.real B = μ.real (A ∩ B) := by
  rw [condEventProb_def, div_mul_cancel₀ _ hB]

/-- Multiplication identity `condProb Yobs X b a μ * probObsX X a μ = probJoint X Yobs a b μ`
when `probObsX X a μ ≠ 0`. -/
theorem condProb_mul_probObsX (Yobs X : Ω → Bool) (b a : Bool) (μ : Measure Ω)
    (hX : probObsX X a μ ≠ 0) :
    condProb Yobs X b a μ * probObsX X a μ = probJoint X Yobs a b μ := by
  rw [condProb_def, div_mul_cancel₀ _ hX]

/-- Complement identity `probObsX X true μ + probObsX X false μ = 1`. -/
theorem probObsX_true_add_false {X : Ω → Bool} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Measurable X) : probObsX X true μ + probObsX X false μ = 1 := by
  rw [probObsX_def, probObsX_def]
  have hcomp : {ω | X ω = false} = {ω | X ω = true}ᶜ := by ext ω; cases X ω <;> simp
  have hm : MeasurableSet {ω | X ω = true} := hX (measurableSet_singleton true)
  rw [hcomp, probReal_compl_eq_one_sub hm]
  ring

/-- Complement identity `probObsY Yobs true μ + probObsY Yobs false μ = 1`. -/
theorem probObsY_true_add_false {Yobs : Ω → Bool} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : Measurable Yobs) : probObsY Yobs true μ + probObsY Yobs false μ = 1 := by
  rw [probObsY_def, probObsY_def]
  have hcomp : {ω | Yobs ω = false} = {ω | Yobs ω = true}ᶜ := by ext ω; cases Yobs ω <;> simp
  have hm : MeasurableSet {ω | Yobs ω = true} := hY (measurableSet_singleton true)
  rw [hcomp, probReal_compl_eq_one_sub hm]
  ring

/-- Marginalization over `X`:
`probObsY Yobs b μ = probJoint X Yobs true b μ + probJoint X Yobs false b μ`. -/
theorem probObsY_eq_probJoint_add {X Yobs : Ω → Bool} (b : Bool) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hY : Measurable Yobs) :
    probObsY Yobs b μ = probJoint X Yobs true b μ + probJoint X Yobs false b μ := by
  rw [probObsY_def, probJoint_def, probJoint_def]
  have hu : {ω | Yobs ω = b} =
      {ω | X ω = true ∧ Yobs ω = b} ∪ {ω | X ω = false ∧ Yobs ω = b} := by
    ext ω; cases hXω : X ω <;> simp [hXω]
  have hd : Disjoint {ω | X ω = true ∧ Yobs ω = b} {ω | X ω = false ∧ Yobs ω = b} := by
    rw [Set.disjoint_left]; intro ω h1 h2; simp_all
  have hm : MeasurableSet {ω | X ω = false ∧ Yobs ω = b} :=
    (hX (measurableSet_singleton false)).inter (hY (measurableSet_singleton b))
  rw [hu, measureReal_union hd hm]

/-- Marginalization over `Yobs`:
`probObsX X a μ = probJoint X Yobs a true μ + probJoint X Yobs a false μ`. -/
theorem probObsX_eq_probJoint_add {X Yobs : Ω → Bool} (a : Bool) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hY : Measurable Yobs) :
    probObsX X a μ = probJoint X Yobs a true μ + probJoint X Yobs a false μ := by
  rw [probObsX_def, probJoint_def, probJoint_def]
  have hu : {ω | X ω = a} =
      {ω | X ω = a ∧ Yobs ω = true} ∪ {ω | X ω = a ∧ Yobs ω = false} := by
    ext ω; cases hYω : Yobs ω <;> simp [hYω]
  have hd : Disjoint {ω | X ω = a ∧ Yobs ω = true} {ω | X ω = a ∧ Yobs ω = false} := by
    rw [Set.disjoint_left]; intro ω h1 h2; simp_all
  have hm : MeasurableSet {ω | X ω = a ∧ Yobs ω = false} :=
    (hX (measurableSet_singleton a)).inter (hY (measurableSet_singleton false))
  rw [hu, measureReal_union hd hm]

/-- Total observational probability identity:
$p(x, y) + p(x, y') + p(x', y) + p(x', y') = 1$. -/
theorem probJoint_sum_eq_one {X Yobs : Ω → Bool} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Yobs) :
    probJoint X Yobs true true μ + probJoint X Yobs true false μ +
      probJoint X Yobs false true μ + probJoint X Yobs false false μ = 1 := by
  have h1 := probObsX_eq_probJoint_add (X := X) (Yobs := Yobs) true (μ := μ) hX hY
  have h0 := probObsX_eq_probJoint_add (X := X) (Yobs := Yobs) false (μ := μ) hX hY
  have hX1 := probObsX_true_add_false (X := X) (μ := μ) hX
  linarith

/-- Conditional complement identity `condProb Yobs X true a μ + condProb Yobs X false a μ = 1`
when `probObsX X a μ ≠ 0`. -/
theorem condProb_true_add_false {X Yobs : Ω → Bool} (a : Bool) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hY : Measurable Yobs)
    (ha : probObsX X a μ ≠ 0) :
    condProb Yobs X true a μ + condProb Yobs X false a μ = 1 := by
  rw [condProb_def, condProb_def, ← add_div,
    ← probObsX_eq_probJoint_add a hX hY, div_self ha]

/-- Decomposition of the interventional probability under exposure: under a finite measure and
measurable potential outcomes, $p(y_x) = p(\text{immunity}) + p(\text{benefit})$. -/
theorem probYx_eq_probImmunity_add_probBenefit {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) :
    probYx Y μ = probImmunity Y μ + probBenefit Y μ := by
  rw [probYx_def, probImmunity_def, probBenefit_def, setOf_Y_true_eq_union]
  exact measureReal_union (disjoint_immuneSet_benefitedSet Y) (measurableSet_benefitedSet h1 h0)

/-- Decomposition of the interventional probability without exposure: under a finite measure and
measurable potential outcomes, $p(y_{x'}) = p(\text{immunity}) + p(\text{harm})$. -/
theorem probYxp_eq_probImmunity_add_probHarm {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) :
    probYxp Y μ = probImmunity Y μ + probHarm Y μ := by
  rw [probYxp_def, probImmunity_def, probHarm_def, setOf_Y_false_eq_union]
  exact measureReal_union (disjoint_immuneSet_harmedSet Y) (measurableSet_harmedSet h1 h0)

/-- Complementary interventional probability $P(Y_x = y') = 1 - p(y_x)$. -/
theorem measureReal_Y_true_eq_false {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h1 : Measurable (Y true)) :
    μ.real {ω | Y true ω = false} = 1 - probYx Y μ := by
  have hcomp : {ω | Y true ω = false} = {ω | Y true ω = true}ᶜ := by
    ext ω; cases Y true ω <;> simp
  have hm : MeasurableSet {ω | Y true ω = true} := h1 (measurableSet_singleton true)
  rw [hcomp, probReal_compl_eq_one_sub hm, probYx_def]

/-- Complementary interventional probability $P(Y_{x'} = y') = 1 - p(y_{x'})$. -/
theorem measureReal_Y_false_eq_false {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h0 : Measurable (Y false)) :
    μ.real {ω | Y false ω = false} = 1 - probYxp Y μ := by
  have hcomp : {ω | Y false ω = false} = {ω | Y false ω = true}ᶜ := by
    ext ω; cases Y false ω <;> simp
  have hm : MeasurableSet {ω | Y false ω = true} := h0 (measurableSet_singleton true)
  rw [hcomp, probReal_compl_eq_one_sub hm, probYxp_def]

/-- The probabilities of the four principal strata sum to `1`. -/
theorem probImmunity_add_probDoom_add_probBenefit_add_probHarm {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) :
    probImmunity Y μ + probDoom Y μ + probBenefit Y μ + probHarm Y μ = 1 := by
  have h2 : μ.real {ω | Y true ω = false} = probDoom Y μ + probHarm Y μ := by
    rw [probDoom_def, probHarm_def, setOf_Y_true_false_eq_union]
    exact measureReal_union (disjoint_harmedSet_doomedSet Y).symm (measurableSet_harmedSet h1 h0)
  have h1' := probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0
  have h3 := measureReal_Y_true_eq_false (μ := μ) h1
  linarith

/-- Decomposition of the average treatment effect under a finite measure and measurable potential
outcomes: $\mathrm{ATE} = p(y_x) - p(y_{x'}) = p(\text{benefit}) - p(\text{harm})$. -/
theorem ate_eq_probBenefit_sub_probHarm {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) :
    probYx Y μ - probYxp Y μ = probBenefit Y μ - probHarm Y μ := by
  rw [probYx_eq_probImmunity_add_probBenefit h1 h0, probYxp_eq_probImmunity_add_probHarm h1 h0]
  ring

/-- Connection between `probYx Y μ - probYxp Y μ` and `ProbabilityTheory.avgTreatmentEffect`
of the binary indicator outcomes `fun a ω ↦ if Y a ω then (1 : ℝ) else 0`. -/
theorem ate_eq_avgTreatmentEffect_indicator {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) :
    probYx Y μ - probYxp Y μ =
      ProbabilityTheory.avgTreatmentEffect (fun a ω ↦ if Y a ω then (1 : ℝ) else 0) μ := by
  have hs1 : MeasurableSet {ω | Y true ω = true} := h1 (measurableSet_singleton true)
  have hs0 : MeasurableSet {ω | Y false ω = true} := h0 (measurableSet_singleton true)
  have hf1 : (fun ω ↦ if Y true ω then (1 : ℝ) else 0) =
      {ω | Y true ω = true}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    cases h : Y true ω <;> simp [Set.mem_ofPred_eq, h]
  have hf0 : (fun ω ↦ if Y false ω then (1 : ℝ) else 0) =
      {ω | Y false ω = true}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    cases h : Y false ω <;> simp [Set.mem_ofPred_eq, h]
  rw [ProbabilityTheory.avgTreatmentEffect_eq_sub
      (by rw [hf0]; exact (integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator hs0)
      (by rw [hf1]; exact (integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator hs1),
    hf1, hf0, integral_indicator_const 1 hs1, integral_indicator_const 1 hs0,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one, probYx_def, probYxp_def]

/-- Under monotonicity ($p(\text{harm}) = 0$), $p(\text{benefit}) = \mathrm{ATE}$. -/
theorem probBenefit_eq_ate_of_probHarm_eq_zero {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hharm : probHarm Y μ = 0) :
    probBenefit Y μ = probYx Y μ - probYxp Y μ := by
  linarith [ate_eq_probBenefit_sub_probHarm (μ := μ) h1 h0]

/-- Under non-immunity ($p(\text{immunity}) = 0$), $p(\text{benefit}) = p(y_x)$. -/
theorem probBenefit_eq_probYx_of_probImmunity_eq_zero {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (himm : probImmunity Y μ = 0) :
    probBenefit Y μ = probYx Y μ := by
  linarith [probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0]

/-- Under non-immunity ($p(\text{immunity}) = 0$), $p(\text{harm}) = p(y_{x'})$. -/
theorem probHarm_eq_probYxp_of_probImmunity_eq_zero {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (himm : probImmunity Y μ = 0) :
    probHarm Y μ = probYxp Y μ := by
  linarith [probYxp_eq_probImmunity_add_probHarm (μ := μ) h1 h0]

/-- If $p(y_{x'}) = 0$, then non-immunity $p(\text{immunity}) = 0$ holds automatically. -/
theorem probImmunity_eq_zero_of_probYxp_eq_zero {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hyxp : probYxp Y μ = 0) :
    probImmunity Y μ = 0 := by
  linarith [probYxp_eq_probImmunity_add_probHarm (μ := μ) h1 h0, probImmunity_nonneg Y μ,
    probHarm_nonneg Y μ]

end Probabilities

end

end Papers.arxiv_2309_11942
