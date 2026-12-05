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

public import Papers.arxiv_2309_11942.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditions for Non-Immunity, Epsilon-Bounded Immunity, and Doom Duality

Formalization of Sections 2, 2.1, 2.2, and Section 5 $p(\text{doom})$ duality of Jose M. Peña,
*On the Probability of Immunity* (`arXiv:2309.11942v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_11942.tianPearlBenefitLower`,
  `Papers.arxiv_2309_11942.tianPearlBenefitUpper`: Tian--Pearl bounds on $p(\text{benefit})$
  (proved in `tianPearlBenefitLower_le_probBenefit`, `probBenefit_le_tianPearlBenefitUpper`).
- `Papers.arxiv_2309_11942.immunityLower`, `Papers.arxiv_2309_11942.immunityUpper`: sharp
  bounds on $p(\text{immunity})$ (`immunityLower_le_probImmunity`,
  `probImmunity_le_immunityUpper`).
- `Papers.arxiv_2309_11942.NonImmunitySufficient`,
  `Papers.arxiv_2309_11942.NonImmunityNecessary`,
  `Papers.arxiv_2309_11942.EpsImmunitySufficient`,
  `Papers.arxiv_2309_11942.EpsImmunityNecessary`: sufficient and necessary conditions for
  $p(\text{immunity}) = 0$ and $p(\text{immunity}) \le \epsilon$.
- `Papers.arxiv_2309_11942.epsBenefitLower`, `Papers.arxiv_2309_11942.tianPearlHarmLower`,
  `Papers.arxiv_2309_11942.tianPearlHarmUpper`, `Papers.arxiv_2309_11942.epsHarmLower`:
  $\epsilon$-tightened benefit and harm bounds and strictness/validity characterizations.
- `Papers.arxiv_2309_11942.doomLower`, `Papers.arxiv_2309_11942.doomUpper`,
  `Papers.arxiv_2309_11942.NonDoomSufficient`, `Papers.arxiv_2309_11942.NonDoomNecessary`,
  `Papers.arxiv_2309_11942.EpsDoomSufficient`, `Papers.arxiv_2309_11942.EpsDoomNecessary`,
  `Papers.arxiv_2309_11942.doomEpsHarmLower`: dual $p(\text{doom})$ bounds, conditions, and
  $\epsilon$-bounded harm lower bound.
- `Papers.arxiv_2309_11942.nonVacuity_nonImmunity_bounds`,
  `Papers.arxiv_2309_11942.nonVacuity_epsBenefitLower_strict`: finite non-vacuity witnesses on
  `Bool × Bool`.

## Source correspondence (`main.tex`)

- `\label{eq:TianandPearl}` (`92-110`): `tianPearlBenefitLower`, `tianPearlBenefitUpper`,
  `tianPearlBenefitLower_le_probBenefit`, `probBenefit_le_tianPearlBenefitUpper`.
- `\label{eq:pi}` (`112-133`): `immunityLower`, `immunityUpper`, `immunityLower_le_probImmunity`,
  `probImmunity_le_immunityUpper`, `immunityLower_le_immunityUpper`.
- `\label{eq:sufficient}`--`\label{eq:necessarye}` (`135-158`): `NonImmunitySufficient`,
  `NonImmunityNecessary`, `EpsImmunitySufficient`, `EpsImmunityNecessary`, and main theorems.
- `\label{sec:ebbh}`--`\label{eq:pbe}` (`159-187`) & Section 5 (`461`): `epsBenefitLower`,
  tightening/validity, `swapTreatment`/`swapObsX` harm bounds, and `negOutcome`/`negObsY`
  duality for $p(\text{doom})$.

## Formalization Notes

None.
-/

open MeasureTheory Set

namespace Papers.arxiv_2309_11942

public section

section ImmunityBounds

variable {Ω : Type*} [MeasurableSpace Ω]

-- ### Tian-Pearl (2000) Bounds on p(benefit)

/-- Tian--Pearl (2000) lower bound on $p(\text{benefit})$ formed from the interventional
probabilities $p(y_x)$, $p(y_{x'})$ and the observational outcome probability $p(y)$. -/
noncomputable def tianPearlBenefitLower (Yobs : Ω → Bool) (Y : Bool → Ω → Bool)
    (μ : Measure Ω) : ℝ :=
  max 0 (max (probYx Y μ - probYxp Y μ)
    (max (probObsY Yobs true μ - probYxp Y μ) (probYx Y μ - probObsY Yobs true μ)))
/-- Definitional equality for `tianPearlBenefitLower`. -/
theorem tianPearlBenefitLower_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    tianPearlBenefitLower Yobs Y μ = max 0 (max (probYx Y μ - probYxp Y μ)
      (max (probObsY Yobs true μ - probYxp Y μ) (probYx Y μ - probObsY Yobs true μ))) := by
  simp only [tianPearlBenefitLower]

/-- Tian--Pearl (2000) upper bound on $p(\text{benefit})$ formed from $p(y_x)$, $p(y_{x'})$,
and the joint observational probabilities $p(X = a, Y = b)$. -/
noncomputable def tianPearlBenefitUpper (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool)
    (μ : Measure Ω) : ℝ :=
  min (probYx Y μ) (min (1 - probYxp Y μ)
    (min (probJoint X Yobs true true μ + probJoint X Yobs false false μ)
      (probYx Y μ - probYxp Y μ + probJoint X Yobs true false μ +
        probJoint X Yobs false true μ)))
/-- Definitional equality for `tianPearlBenefitUpper`. -/
theorem tianPearlBenefitUpper_def (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    tianPearlBenefitUpper X Yobs Y μ = min (probYx Y μ) (min (1 - probYxp Y μ)
      (min (probJoint X Yobs true true μ + probJoint X Yobs false false μ)
        (probYx Y μ - probYxp Y μ + probJoint X Yobs true false μ +
          probJoint X Yobs false true μ))) := by simp only [tianPearlBenefitUpper]

/-- Tian--Pearl (2000) lower bound on $p(\text{benefit})$: under a finite measure, measurable
potential outcomes, and counterfactual consistency,
`tianPearlBenefitLower Yobs Y μ ≤ probBenefit Y μ`. -/
theorem tianPearlBenefitLower_le_probBenefit {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    tianPearlBenefitLower Yobs Y μ ≤ probBenefit Y μ := by
  have himm_obs : probImmunity Y μ ≤ probObsY Yobs true μ := by
    rw [probImmunity_def, probObsY_def, funext hcons]
    exact measureReal_mono (immuneSet_subset_realizedOutcome_true X Y)
  have hobs_ben : probObsY Yobs true μ ≤ probBenefit Y μ + probYxp Y μ := by
    rw [probObsY_def, probBenefit_def, probYxp_def, funext hcons]
    exact (measureReal_mono (setOf_realizedOutcome_true_subset_benefited_union_Yxp X Y)).trans
      (measureReal_union_le _ _)
  have hyx := probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0
  have hate := ate_eq_probBenefit_sub_probHarm (μ := μ) h1 h0; have hharm := probHarm_nonneg Y μ
  rw [tianPearlBenefitLower_def]
  refine max_le (probBenefit_nonneg Y μ) (max_le (by linarith) (max_le ?_ ?_)) <;> linarith

/-- Tian--Pearl (2000) upper bound on $p(\text{benefit})$: under a probability measure, measurable
potential outcomes, and counterfactual consistency,
`probBenefit Y μ ≤ tianPearlBenefitUpper X Yobs Y μ`. -/
theorem probBenefit_le_tianPearlBenefitUpper {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    probBenefit Y μ ≤ tianPearlBenefitUpper X Yobs Y μ := by
  have hben_j :
      probBenefit Y μ ≤ probJoint X Yobs true true μ + probJoint X Yobs false false μ := by
    rw [probBenefit_def, probJoint_def, probJoint_def, funext hcons]
    exact (measureReal_mono <| benefitedSet_subset_obsJoint X Y).trans (measureReal_union_le _ _)
  have hharm_j :
      probHarm Y μ ≤ probJoint X Yobs true false μ + probJoint X Yobs false true μ := by
    rw [probHarm_def, probJoint_def, probJoint_def, funext hcons]
    exact (measureReal_mono <| harmedSet_subset_obsJoint X Y).trans (measureReal_union_le _ _)
  have hyx := probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0
  have hyxp := probYxp_eq_probImmunity_add_probHarm (μ := μ) h1 h0
  have hsum := probImmunity_add_probDoom_add_probBenefit_add_probHarm (μ := μ) h1 h0
  have hate := ate_eq_probBenefit_sub_probHarm (μ := μ) h1 h0
  have himm := probImmunity_nonneg Y μ; have hdoom := probDoom_nonneg Y μ
  rw [tianPearlBenefitUpper_def]
  refine le_min (by linarith) (le_min (by linarith) (le_min hben_j (by linarith)))

/-- Compatibility of the Tian--Pearl (2000) bounds under a probability measure, measurable
potential outcomes, and counterfactual consistency:
`tianPearlBenefitLower Yobs Y μ ≤ tianPearlBenefitUpper X Yobs Y μ`. -/
theorem tianPearlBenefitLower_le_tianPearlBenefitUpper {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    tianPearlBenefitLower Yobs Y μ ≤ tianPearlBenefitUpper X Yobs Y μ :=
  (tianPearlBenefitLower_le_probBenefit h1 h0 hcons).trans
    (probBenefit_le_tianPearlBenefitUpper h1 h0 hcons)

-- ### Bounds on p(immunity)

/-- Lower bound on $p(\text{immunity})$ expressed in terms of $p(y_x)$, $p(y_{x'})$, and the
joint observational probabilities $p(X = a, Y = b)$. -/
noncomputable def immunityLower (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool)
    (μ : Measure Ω) : ℝ :=
  max 0 (max (probYx Y μ - (1 - probYxp Y μ))
    (max (probYx Y μ - probJoint X Yobs true true μ - probJoint X Yobs false false μ)
      (probYxp Y μ - probJoint X Yobs true false μ - probJoint X Yobs false true μ)))
/-- Definitional equality for `immunityLower`. -/
theorem immunityLower_def (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    immunityLower X Yobs Y μ = max 0 (max (probYx Y μ - (1 - probYxp Y μ))
      (max (probYx Y μ - probJoint X Yobs true true μ - probJoint X Yobs false false μ)
        (probYxp Y μ - probJoint X Yobs true false μ - probJoint X Yobs false true μ))) := by
  simp only [immunityLower]

/-- Upper bound on $p(\text{immunity})$ expressed as the minimum of $p(y_x)$, $p(y_{x'})$,
$p(y_x) - p(y) + p(y_{x'})$, and $p(y)$. -/
noncomputable def immunityUpper (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) : ℝ :=
  min (probYx Y μ) (min (probYxp Y μ)
    (min (probYx Y μ - probObsY Yobs true μ + probYxp Y μ) (probObsY Yobs true μ)))
/-- Definitional equality for `immunityUpper`. -/
theorem immunityUpper_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    immunityUpper Yobs Y μ = min (probYx Y μ) (min (probYxp Y μ)
      (min (probYx Y μ - probObsY Yobs true μ + probYxp Y μ) (probObsY Yobs true μ))) := by
  simp only [immunityUpper]

/-- Lower bound on $p(\text{immunity})$: under a probability measure, measurable potential
outcomes, and counterfactual consistency, `immunityLower X Yobs Y μ ≤ probImmunity Y μ`. -/
theorem immunityLower_le_probImmunity {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    immunityLower X Yobs Y μ ≤ probImmunity Y μ := by
  have hyx := probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0
  have hU := probBenefit_le_tianPearlBenefitUpper (μ := μ) h1 h0 hcons
  rw [tianPearlBenefitUpper_def, le_min_iff, le_min_iff, le_min_iff] at hU
  rcases hU with ⟨_, _, _, _⟩; rw [immunityLower_def]
  refine max_le (probImmunity_nonneg Y μ) (max_le (by linarith) (max_le ?_ ?_)) <;> linarith

/-- Upper bound on $p(\text{immunity})$: under a finite measure, measurable potential outcomes,
and counterfactual consistency, `probImmunity Y μ ≤ immunityUpper Yobs Y μ`. -/
theorem probImmunity_le_immunityUpper {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    probImmunity Y μ ≤ immunityUpper Yobs Y μ := by
  have hyx := probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0
  have hL := tianPearlBenefitLower_le_probBenefit (μ := μ) h1 h0 hcons
  rw [tianPearlBenefitLower_def, max_le_iff, max_le_iff, max_le_iff] at hL
  rcases hL with ⟨_, _, _, _⟩; rw [immunityUpper_def]
  refine le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))

/-- Compatibility of immunity bounds: `immunityLower X Yobs Y μ ≤ immunityUpper Yobs Y μ`. -/
theorem immunityLower_le_immunityUpper {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    immunityLower X Yobs Y μ ≤ immunityUpper Yobs Y μ :=
  (immunityLower_le_probImmunity h1 h0 hcons).trans (probImmunity_le_immunityUpper h1 h0 hcons)

-- ### Non-Immunity and Epsilon-Bounded Immunity Conditions

/-- Sufficient condition for non-immunity ($p(\text{immunity}) = 0$): at least one of $p(y_x)$,
$p(y_{x'})$, or $p(y)$ vanishes, or $p(y_x) + p(y_{x'}) = p(y)$. -/
def NonImmunitySufficient (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) : Prop :=
  probYx Y μ = 0 ∨ probYxp Y μ = 0 ∨
    probYx Y μ + probYxp Y μ = probObsY Yobs true μ ∨ probObsY Yobs true μ = 0
/-- Definitional equality for `NonImmunitySufficient`. -/
theorem nonImmunitySufficient_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    NonImmunitySufficient Yobs Y μ = (probYx Y μ = 0 ∨ probYxp Y μ = 0 ∨
      probYx Y μ + probYxp Y μ = probObsY Yobs true μ ∨ probObsY Yobs true μ = 0) := by
  simp only [NonImmunitySufficient]
/-- Characterization of `NonImmunitySufficient`. -/
@[simp, grind =] theorem nonImmunitySufficient_iff {Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} : NonImmunitySufficient Yobs Y μ ↔ probYx Y μ = 0 ∨ probYxp Y μ = 0 ∨
      probYx Y μ + probYxp Y μ = probObsY Yobs true μ ∨ probObsY Yobs true μ = 0 := by
  simp only [NonImmunitySufficient]

/-- Necessary condition for non-immunity ($p(\text{immunity}) = 0$): $p(y_x) + p(y_{x'}) \le 1$,
$p(y_x) \le p(x, y) + p(x', y')$, and $p(y_{x'}) \le p(x, y') + p(x', y)$. -/
def NonImmunityNecessary (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) : Prop :=
  probYx Y μ + probYxp Y μ ≤ 1 ∧
    probYx Y μ ≤ probJoint X Yobs true true μ + probJoint X Yobs false false μ ∧
    probYxp Y μ ≤ probJoint X Yobs true false μ + probJoint X Yobs false true μ
/-- Definitional equality for `NonImmunityNecessary`. -/
theorem nonImmunityNecessary_def (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    NonImmunityNecessary X Yobs Y μ = (probYx Y μ + probYxp Y μ ≤ 1 ∧
      probYx Y μ ≤ probJoint X Yobs true true μ + probJoint X Yobs false false μ ∧
      probYxp Y μ ≤ probJoint X Yobs true false μ + probJoint X Yobs false true μ) := by
  simp only [NonImmunityNecessary]
/-- Characterization of `NonImmunityNecessary`. -/
@[simp, grind =] theorem nonImmunityNecessary_iff {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} : NonImmunityNecessary X Yobs Y μ ↔ probYx Y μ + probYxp Y μ ≤ 1 ∧
      probYx Y μ ≤ probJoint X Yobs true true μ + probJoint X Yobs false false μ ∧
      probYxp Y μ ≤ probJoint X Yobs true false μ + probJoint X Yobs false true μ := by
  simp only [NonImmunityNecessary]

/-- Under a finite measure, measurable potential outcomes, and counterfactual consistency,
`NonImmunitySufficient Yobs Y μ` implies $p(\text{immunity}) = 0$. -/
theorem probImmunity_eq_zero_of_sufficient {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (hsuff : NonImmunitySufficient Yobs Y μ) : probImmunity Y μ = 0 := by
  have h2 := probImmunity_le_immunityUpper (μ := μ) h1 h0 hcons
  rw [immunityUpper_def, le_min_iff, le_min_iff, le_min_iff] at h2
  rw [nonImmunitySufficient_iff] at hsuff
  rcases hsuff with h | h | h | h <;> linarith [probImmunity_nonneg Y μ]

/-- Under a probability measure, measurable potential outcomes, and counterfactual consistency,
$p(\text{immunity}) = 0$ implies `NonImmunityNecessary X Yobs Y μ`. -/
theorem necessary_of_probImmunity_eq_zero {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (himm : probImmunity Y μ = 0) : NonImmunityNecessary X Yobs Y μ := by
  have hlow := immunityLower_le_probImmunity (μ := μ) h1 h0 hcons
  rw [immunityLower_def, himm, max_le_iff, max_le_iff, max_le_iff] at hlow
  rw [nonImmunityNecessary_iff]; exact ⟨by linarith, by linarith, by linarith⟩

/-- Sufficient condition for $\epsilon$-bounded immunity ($p(\text{immunity}) \le \epsilon$):
at least one of $p(y_x)$, $p(y_{x'})$, $p(y_x) + p(y_{x'}) - p(y)$, or $p(y)$ is at most
$\epsilon$. -/
def EpsImmunitySufficient (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ)
    (μ : Measure Ω) : Prop :=
  probYx Y μ ≤ ε ∨ probYxp Y μ ≤ ε ∨
    probYx Y μ + probYxp Y μ ≤ probObsY Yobs true μ + ε ∨ probObsY Yobs true μ ≤ ε
/-- Definitional equality for `EpsImmunitySufficient`. -/
theorem epsImmunitySufficient_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ)
    (μ : Measure Ω) : EpsImmunitySufficient Yobs Y ε μ = (probYx Y μ ≤ ε ∨ probYxp Y μ ≤ ε ∨
      probYx Y μ + probYxp Y μ ≤ probObsY Yobs true μ + ε ∨ probObsY Yobs true μ ≤ ε) := by
  simp only [EpsImmunitySufficient]
/-- Characterization of `EpsImmunitySufficient`. -/
@[simp, grind =] theorem epsImmunitySufficient_iff {Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {ε : ℝ} {μ : Measure Ω} : EpsImmunitySufficient Yobs Y ε μ ↔
      probYx Y μ ≤ ε ∨ probYxp Y μ ≤ ε ∨
        probYx Y μ + probYxp Y μ ≤ probObsY Yobs true μ + ε ∨ probObsY Yobs true μ ≤ ε := by
  simp only [EpsImmunitySufficient]

/-- Necessary condition for $\epsilon$-bounded immunity ($p(\text{immunity}) \le \epsilon$):
$p(y_x) + p(y_{x'}) \le 1 + \epsilon$, $p(y_x) \le p(x, y) + p(x', y') + \epsilon$, and
$p(y_{x'}) \le p(x, y') + p(x', y) + \epsilon$. -/
def EpsImmunityNecessary (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ)
    (μ : Measure Ω) : Prop :=
  probYx Y μ + probYxp Y μ ≤ 1 + ε ∧
    probYx Y μ ≤ probJoint X Yobs true true μ + probJoint X Yobs false false μ + ε ∧
    probYxp Y μ ≤ probJoint X Yobs true false μ + probJoint X Yobs false true μ + ε
/-- Definitional equality for `EpsImmunityNecessary`. -/
theorem epsImmunityNecessary_def (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ)
    (μ : Measure Ω) : EpsImmunityNecessary X Yobs Y ε μ =
      (probYx Y μ + probYxp Y μ ≤ 1 + ε ∧
        probYx Y μ ≤ probJoint X Yobs true true μ + probJoint X Yobs false false μ + ε ∧
        probYxp Y μ ≤ probJoint X Yobs true false μ + probJoint X Yobs false true μ + ε) := by
  simp only [EpsImmunityNecessary]
/-- Characterization of `EpsImmunityNecessary`. -/
@[simp, grind =] theorem epsImmunityNecessary_iff {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {ε : ℝ} {μ : Measure Ω} : EpsImmunityNecessary X Yobs Y ε μ ↔
      probYx Y μ + probYxp Y μ ≤ 1 + ε ∧
        probYx Y μ ≤ probJoint X Yobs true true μ + probJoint X Yobs false false μ + ε ∧
        probYxp Y μ ≤ probJoint X Yobs true false μ + probJoint X Yobs false true μ + ε := by
  simp only [EpsImmunityNecessary]

/-- Under a finite measure, measurable potential outcomes, and counterfactual consistency,
`EpsImmunitySufficient Yobs Y ε μ` implies $p(\text{immunity}) \le \epsilon$. -/
theorem probImmunity_le_of_eps_sufficient {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool} {ε : ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (hsuff : EpsImmunitySufficient Yobs Y ε μ) : probImmunity Y μ ≤ ε := by
  have hup := probImmunity_le_immunityUpper (μ := μ) h1 h0 hcons
  rw [immunityUpper_def, le_min_iff, le_min_iff, le_min_iff] at hup
  rw [epsImmunitySufficient_iff] at hsuff
  rcases hsuff with h | h | h | h <;> linarith [probImmunity_nonneg Y μ]

/-- Under a probability measure, measurable potential outcomes, and counterfactual consistency,
$p(\text{immunity}) \le \epsilon$ implies `EpsImmunityNecessary X Yobs Y ε μ`. -/
theorem eps_necessary_of_probImmunity_le {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool} {ε : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (himm : probImmunity Y μ ≤ ε) : EpsImmunityNecessary X Yobs Y ε μ := by
  have hlow := (immunityLower_le_probImmunity (μ := μ) h1 h0 hcons).trans himm
  rw [immunityLower_def, max_le_iff, max_le_iff, max_le_iff] at hlow
  rw [epsImmunityNecessary_iff]; exact ⟨by linarith, by linarith, by linarith⟩

end ImmunityBounds

section Transforms

variable {Ω : Type*}

/-- Treatment swap $x \leftrightarrow x'$ on potential outcomes: `fun a ↦ Y (!a)`. -/
def swapTreatment (Y : Bool → Ω → Bool) : Bool → Ω → Bool := fun a ↦ Y (!a)
/-- Definitional equality for `swapTreatment`. -/
theorem swapTreatment_def (Y : Bool → Ω → Bool) : swapTreatment Y = fun a ↦ Y (!a) := by
  ext a ω; simp only [swapTreatment]
/-- Pointwise evaluation of `swapTreatment`. -/
@[simp, grind =] theorem swapTreatment_apply (Y : Bool → Ω → Bool) (a : Bool) (ω : Ω) :
    swapTreatment Y a ω = Y (!a) ω := by simp only [swapTreatment]

/-- Exposure swap $x \leftrightarrow x'$ on observed treatment: `fun ω ↦ !(X ω)`. -/
def swapObsX (X : Ω → Bool) : Ω → Bool := fun ω ↦ !(X ω)
/-- Definitional equality for `swapObsX`. -/
theorem swapObsX_def (X : Ω → Bool) : swapObsX X = fun ω ↦ !(X ω) := by
  ext ω; simp only [swapObsX]
/-- Pointwise evaluation of `swapObsX`. -/
@[simp, grind =] theorem swapObsX_apply (X : Ω → Bool) (ω : Ω) :
    swapObsX X ω = !(X ω) := by simp only [swapObsX]

/-- Counterfactual consistency is preserved under swapping `(X, Y)`. -/
theorem realizedOutcome_swap (X : Ω → Bool) (Y : Bool → Ω → Bool) (ω : Ω) :
    ProbabilityTheory.realizedOutcome (swapObsX X) (swapTreatment Y) ω =
      ProbabilityTheory.realizedOutcome X Y ω := by
  simp [ProbabilityTheory.realizedOutcome_apply]

private lemma swap_hcons {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome (swapObsX X) (swapTreatment Y) ω :=
  fun ω ↦ (hcons ω).trans (realizedOutcome_swap X Y ω).symm

/-- Outcome negation $y \leftrightarrow y'$ on potential outcomes: `!(Y a ω)`. -/
def negOutcome (Y : Bool → Ω → Bool) : Bool → Ω → Bool := fun a ω ↦ !(Y a ω)
/-- Definitional equality for `negOutcome`. -/
theorem negOutcome_def (Y : Bool → Ω → Bool) : negOutcome Y = fun a ω ↦ !(Y a ω) := by
  ext a ω; simp only [negOutcome]
/-- Pointwise evaluation of `negOutcome`. -/
@[simp, grind =] theorem negOutcome_apply (Y : Bool → Ω → Bool) (a : Bool) (ω : Ω) :
    negOutcome Y a ω = !(Y a ω) := by simp only [negOutcome]

/-- Outcome negation $y \leftrightarrow y'$ on observed outcomes: `!(Yobs ω)`. -/
def negObsY (Yobs : Ω → Bool) : Ω → Bool := fun ω ↦ !(Yobs ω)
/-- Definitional equality for `negObsY`. -/
theorem negObsY_def (Yobs : Ω → Bool) : negObsY Yobs = fun ω ↦ !(Yobs ω) := by
  ext ω; simp only [negObsY]
/-- Pointwise evaluation of `negObsY`. -/
@[simp, grind =] theorem negObsY_apply (Yobs : Ω → Bool) (ω : Ω) :
    negObsY Yobs ω = !(Yobs ω) := by simp only [negObsY]

/-- Counterfactual consistency is preserved under negating outcomes. -/
theorem realizedOutcome_neg (X : Ω → Bool) (Y : Bool → Ω → Bool) (ω : Ω) :
    ProbabilityTheory.realizedOutcome X (negOutcome Y) ω =
      !(ProbabilityTheory.realizedOutcome X Y ω) := by
  simp [ProbabilityTheory.realizedOutcome_apply]

private lemma neg_hcons {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    ∀ ω, negObsY Yobs ω = ProbabilityTheory.realizedOutcome X (negOutcome Y) ω :=
  fun ω ↦ by rw [negObsY_apply, realizedOutcome_neg, hcons]

end Transforms

section EpsAndDoomDuality

variable {Ω : Type*} [MeasurableSpace Ω]

-- ### Epsilon-Bounds on Benefit and Harm

/-- Under a finite measure, measurable potential outcomes, and $p(\text{immunity}) \le \epsilon$,
the benefit probability satisfies $p(y_x) - \epsilon \le p(\text{benefit})$. -/
theorem probYx_sub_le_probBenefit {Y : Bool → Ω → Bool} {ε : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (himm : probImmunity Y μ ≤ ε) : probYx Y μ - ε ≤ probBenefit Y μ := by
  linarith [probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0]

/-- Under a finite measure and measurable potential outcomes, nonnegativity of
$p(\text{immunity})$ yields $p(\text{benefit}) \le p(y_x)$. -/
theorem probBenefit_le_probYx {Y : Bool → Ω → Bool} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) : probBenefit Y μ ≤ probYx Y μ := by
  linarith [probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0, probImmunity_nonneg Y μ]

/-- $\epsilon$-tightened lower bound on $p(\text{benefit})$, defined as
`max (tianPearlBenefitLower Yobs Y μ) (probYx Y μ - ε)`. -/
noncomputable def epsBenefitLower (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ)
    (μ : Measure Ω) : ℝ := max (tianPearlBenefitLower Yobs Y μ) (probYx Y μ - ε)
/-- Definitional equality for `epsBenefitLower`. -/
theorem epsBenefitLower_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ) (μ : Measure Ω) :
    epsBenefitLower Yobs Y ε μ = max (tianPearlBenefitLower Yobs Y μ) (probYx Y μ - ε) := by
  simp only [epsBenefitLower]

/-- Under a finite measure, measurable potential outcomes, counterfactual consistency, and
$p(\text{immunity}) \le \epsilon$, `epsBenefitLower Yobs Y ε μ ≤ probBenefit Y μ`. -/
theorem epsBenefitLower_le_probBenefit {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool} {ε : ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (himm : probImmunity Y μ ≤ ε) : epsBenefitLower Yobs Y ε μ ≤ probBenefit Y μ :=
  max_le (tianPearlBenefitLower_le_probBenefit h1 h0 hcons) (probYx_sub_le_probBenefit h1 h0 himm)

/-- The $\epsilon$-tightened lower bound `epsBenefitLower Yobs Y ε μ` strictly improves on
`tianPearlBenefitLower Yobs Y μ` iff `tianPearlBenefitLower Yobs Y μ < probYx Y μ - ε`. -/
theorem tianPearlBenefitLower_lt_epsBenefitLower_iff {Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {ε : ℝ} {μ : Measure Ω} : tianPearlBenefitLower Yobs Y μ < epsBenefitLower Yobs Y ε μ ↔
      tianPearlBenefitLower Yobs Y μ < probYx Y μ - ε := by
  rw [epsBenefitLower_def, lt_max_iff]; exact ⟨fun h ↦ h.resolve_left (lt_irrefl _), Or.inr⟩

/-- Exact characterization of strict tightening:
`tianPearlBenefitLower Yobs Y μ < epsBenefitLower Yobs Y ε μ ↔ ε < immunityUpper Yobs Y μ`. -/
theorem tianPearlBenefitLower_lt_epsBenefitLower_iff_lt_immunityUpper {Yobs : Ω → Bool}
    {Y : Bool → Ω → Bool} {ε : ℝ} {μ : Measure Ω} :
    tianPearlBenefitLower Yobs Y μ < epsBenefitLower Yobs Y ε μ ↔ ε < immunityUpper Yobs Y μ := by
  rw [tianPearlBenefitLower_lt_epsBenefitLower_iff, tianPearlBenefitLower_def, immunityUpper_def]
  simp only [max_lt_iff, lt_min_iff]
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Strict tightening of the $\epsilon$-lower bound implies $\epsilon < \min(p(y_{x'}), p(y))$,
as well as $\epsilon < p(y_x)$ and $\epsilon < p(y_x) + p(y_{x'}) - p(y)$. -/
theorem lt_min_probYxp_probObsY_of_tianPearlBenefitLower_lt_epsBenefitLower {Yobs : Ω → Bool}
    {Y : Bool → Ω → Bool} {ε : ℝ} {μ : Measure Ω}
    (hlt : tianPearlBenefitLower Yobs Y μ < epsBenefitLower Yobs Y ε μ) :
    ε < min (probYxp Y μ) (probObsY Yobs true μ) ∧
      ε < probYx Y μ ∧ ε < probYx Y μ + probYxp Y μ - probObsY Yobs true μ := by
  have h := tianPearlBenefitLower_lt_epsBenefitLower_iff_lt_immunityUpper.mp hlt
  rw [immunityUpper_def, lt_min_iff, lt_min_iff, lt_min_iff] at h
  exact ⟨lt_min h.2.1 h.2.2.2, h.1, by linarith [h.2.2.1]⟩

/-- Compatibility characterization: under a probability measure, measurable potential outcomes,
and counterfactual consistency, `epsBenefitLower Yobs Y ε μ ≤ tianPearlBenefitUpper X Yobs Y μ`
holds iff `0 ≤ ε ∧ EpsImmunityNecessary X Yobs Y ε μ`. -/
theorem epsBenefitLower_le_tianPearlBenefitUpper_iff {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {ε : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    epsBenefitLower Yobs Y ε μ ≤ tianPearlBenefitUpper X Yobs Y μ ↔
      0 ≤ ε ∧ EpsImmunityNecessary X Yobs Y ε μ := by
  rw [epsBenefitLower_def, max_le_iff,
    and_iff_right (tianPearlBenefitLower_le_tianPearlBenefitUpper h1 h0 hcons),
    tianPearlBenefitUpper_def, epsImmunityNecessary_iff]
  simp only [le_min_iff]
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Swapping $x \leftrightarrow x'$ preserves `probImmunity`. -/
theorem probImmunity_swapTreatment (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probImmunity (swapTreatment Y) μ = probImmunity Y μ := by
  rw [probImmunity_def, probImmunity_def]; congr 1; ext ω; simp [and_comm]

/-- Swapping $x \leftrightarrow x'$ maps `probBenefit` to `probHarm`. -/
theorem probBenefit_swapTreatment_eq_probHarm (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probBenefit (swapTreatment Y) μ = probHarm Y μ := by
  rw [probBenefit_def, probHarm_def]; congr 1; ext ω; simp [and_comm]

/-- Swapping $x \leftrightarrow x'$ maps `probHarm` to `probBenefit`. -/
theorem probHarm_swapTreatment_eq_probBenefit (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probHarm (swapTreatment Y) μ = probBenefit Y μ := by
  rw [probHarm_def, probBenefit_def]; congr 1; ext ω; simp [and_comm]

/-- Under `swapTreatment`, `probYx` becomes `probYxp`. -/
theorem probYx_swapTreatment (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probYx (swapTreatment Y) μ = probYxp Y μ := by
  rw [probYx_def, probYxp_def]; simp

/-- Under `swapTreatment`, `probYxp` becomes `probYx`. -/
theorem probYxp_swapTreatment (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probYxp (swapTreatment Y) μ = probYx Y μ := by
  rw [probYxp_def, probYx_def]; simp

/-- Under `swapObsX`, `probJoint` negates the treatment argument `a`. -/
theorem probJoint_swapObsX (X Yobs : Ω → Bool) (a b : Bool) (μ : Measure Ω) :
    probJoint (swapObsX X) Yobs a b μ = probJoint X Yobs (!a) b μ := by
  rw [probJoint_def, probJoint_def]; congr 1; ext ω; simp [Bool.not_eq_eq_eq_not]

/-- Tian--Pearl lower bound on $p(\text{harm})$, obtained by swapping $x \leftrightarrow x'$. -/
noncomputable def tianPearlHarmLower (Yobs : Ω → Bool) (Y : Bool → Ω → Bool)
    (μ : Measure Ω) : ℝ := tianPearlBenefitLower Yobs (swapTreatment Y) μ
/-- Definitional equality for `tianPearlHarmLower`. -/
theorem tianPearlHarmLower_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    tianPearlHarmLower Yobs Y μ = tianPearlBenefitLower Yobs (swapTreatment Y) μ := by
  simp only [tianPearlHarmLower]

/-- Tian--Pearl upper bound on $p(\text{harm})$, obtained by swapping $x \leftrightarrow x'$. -/
noncomputable def tianPearlHarmUpper (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool)
    (μ : Measure Ω) : ℝ := tianPearlBenefitUpper (swapObsX X) Yobs (swapTreatment Y) μ
/-- Definitional equality for `tianPearlHarmUpper`. -/
theorem tianPearlHarmUpper_def (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    tianPearlHarmUpper X Yobs Y μ = tianPearlBenefitUpper (swapObsX X) Yobs (swapTreatment Y) μ
    := by simp only [tianPearlHarmUpper]

/-- $\epsilon$-tightened lower bound on $p(\text{harm})$ via $x \leftrightarrow x'$ swap. -/
noncomputable def epsHarmLower (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ)
    (μ : Measure Ω) : ℝ := epsBenefitLower Yobs (swapTreatment Y) ε μ
/-- Definitional equality for `epsHarmLower`. -/
theorem epsHarmLower_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ) (μ : Measure Ω) :
    epsHarmLower Yobs Y ε μ = epsBenefitLower Yobs (swapTreatment Y) ε μ := by
  simp only [epsHarmLower]

/-- Tian--Pearl lower bound on $p(\text{harm})$ via `(swapObsX X, swapTreatment Y)`. -/
theorem tianPearlHarmLower_le_probHarm {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    tianPearlHarmLower Yobs Y μ ≤ probHarm Y μ := by
  rw [tianPearlHarmLower_def, ← probBenefit_swapTreatment_eq_probHarm]
  exact tianPearlBenefitLower_le_probBenefit (X := swapObsX X) h0 h1 (swap_hcons hcons)

/-- $\epsilon$-lower bound on $p(\text{harm})$ under $p(\text{immunity}) \le \epsilon$. -/
theorem epsHarmLower_le_probHarm {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool} {ε : ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (himm : probImmunity Y μ ≤ ε) : epsHarmLower Yobs Y ε μ ≤ probHarm Y μ := by
  rw [epsHarmLower_def, ← probBenefit_swapTreatment_eq_probHarm]
  exact epsBenefitLower_le_probBenefit (X := swapObsX X) h0 h1 (swap_hcons hcons)
    (by rw [probImmunity_swapTreatment]; exact himm)

/-- Tian--Pearl upper bound on $p(\text{harm})$ via `(swapObsX X, swapTreatment Y)`. -/
theorem probHarm_le_tianPearlHarmUpper {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    probHarm Y μ ≤ tianPearlHarmUpper X Yobs Y μ := by
  rw [tianPearlHarmUpper_def, ← probBenefit_swapTreatment_eq_probHarm]
  exact probBenefit_le_tianPearlBenefitUpper (X := swapObsX X) h0 h1 (swap_hcons hcons)

/-- Validity characterization for the $\epsilon$-bounds on $p(\text{harm})$. -/
theorem epsHarmLower_le_tianPearlHarmUpper_iff {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {ε : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    epsHarmLower Yobs Y ε μ ≤ tianPearlHarmUpper X Yobs Y μ ↔
      0 ≤ ε ∧ EpsImmunityNecessary X Yobs Y ε μ := by
  rw [epsHarmLower_def, tianPearlHarmUpper_def,
    epsBenefitLower_le_tianPearlBenefitUpper_iff (X := swapObsX X) h0 h1 (swap_hcons hcons)]
  simp only [epsImmunityNecessary_iff, probYx_swapTreatment, probYxp_swapTreatment,
    probJoint_swapObsX, Bool.not_true, Bool.not_false]
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by assumption, by linarith, by linarith, by linarith⟩,
    fun ⟨_, _, _, _⟩ ↦ ⟨by assumption, by linarith, by linarith, by linarith⟩⟩

-- ### Duality for p(doom)

private theorem measurable_negOutcome {Y : Bool → Ω → Bool} {a : Bool} (h : Measurable (Y a)) :
    Measurable (negOutcome Y a) := by
  change Measurable (fun ω ↦ !(Y a ω)); exact measurable_from_top.comp h

/-- Outcome-negation duality: `probImmunity (negOutcome Y) μ = probDoom Y μ`. -/
theorem probImmunity_negOutcome_eq_probDoom (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probImmunity (negOutcome Y) μ = probDoom Y μ := by
  rw [probImmunity_def, probDoom_def]; congr 1; ext ω; simp

/-- Outcome-negation duality: `probBenefit (negOutcome Y) μ = probHarm Y μ`. -/
theorem probBenefit_negOutcome_eq_probHarm (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probBenefit (negOutcome Y) μ = probHarm Y μ := by
  rw [probBenefit_def, probHarm_def]; congr 1; ext ω; simp

/-- Outcome-negation duality: `probHarm (negOutcome Y) μ = probBenefit Y μ`. -/
theorem probHarm_negOutcome_eq_probBenefit (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    probHarm (negOutcome Y) μ = probBenefit Y μ := by
  rw [probHarm_def, probBenefit_def]; congr 1; ext ω; simp

/-- Under `negOutcome`, `probYx` equals `1 - probYx Y μ`. -/
theorem probYx_negOutcome {Y : Bool → Ω → Bool} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h1 : Measurable (Y true)) : probYx (negOutcome Y) μ = 1 - probYx Y μ := by
  rw [probYx_def, ← measureReal_Y_true_eq_false (μ := μ) h1]; congr 1; ext ω; simp

/-- Under `negOutcome`, `probYxp` equals `1 - probYxp Y μ`. -/
theorem probYxp_negOutcome {Y : Bool → Ω → Bool} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h0 : Measurable (Y false)) : probYxp (negOutcome Y) μ = 1 - probYxp Y μ := by
  rw [probYxp_def, ← measureReal_Y_false_eq_false (μ := μ) h0]; congr 1; ext ω; simp

/-- Under `negObsY`, `probJoint` negates the outcome argument `b`. -/
theorem probJoint_negObsY (X Yobs : Ω → Bool) (a b : Bool) (μ : Measure Ω) :
    probJoint X (negObsY Yobs) a b μ = probJoint X Yobs a (!b) μ := by
  rw [probJoint_def, probJoint_def]; congr 1; ext ω; simp [Bool.not_eq_eq_eq_not]

/-- Lower bound on $p(\text{doom})$ obtained by outcome-negation duality
$y \leftrightarrow y'$. -/
noncomputable def doomLower (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) : ℝ :=
  immunityLower X (negObsY Yobs) (negOutcome Y) μ
/-- Definitional equality for `doomLower`. -/
theorem doomLower_def (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    doomLower X Yobs Y μ = immunityLower X (negObsY Yobs) (negOutcome Y) μ := by
  simp only [doomLower]

/-- Explicit formula for `doomLower` under measurability and probability measure. -/
theorem doomLower_eq {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) :
    doomLower X Yobs Y μ = max 0 (max (1 - probYx Y μ - probYxp Y μ)
      (max (1 - probYx Y μ - probJoint X Yobs true false μ - probJoint X Yobs false true μ)
        (1 - probYxp Y μ - probJoint X Yobs true true μ - probJoint X Yobs false false μ))) := by
  rw [doomLower_def, immunityLower_def, probYx_negOutcome h1, probYxp_negOutcome h0,
    probJoint_negObsY, probJoint_negObsY, probJoint_negObsY, probJoint_negObsY]
  simp only [Bool.not_true, Bool.not_false]; ring_nf

/-- Upper bound on $p(\text{doom})$ obtained by outcome-negation duality
$y \leftrightarrow y'$. -/
noncomputable def doomUpper (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) : ℝ :=
  immunityUpper (negObsY Yobs) (negOutcome Y) μ
/-- Definitional equality for `doomUpper`. -/
theorem doomUpper_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    doomUpper Yobs Y μ = immunityUpper (negObsY Yobs) (negOutcome Y) μ := by simp only [doomUpper]

/-- Under a probability measure, measurable potential outcomes, and counterfactual consistency,
`doomLower X Yobs Y μ ≤ probDoom Y μ`. -/
theorem doomLower_le_probDoom {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    doomLower X Yobs Y μ ≤ probDoom Y μ := by
  rw [doomLower_def, ← probImmunity_negOutcome_eq_probDoom]
  exact immunityLower_le_probImmunity (measurable_negOutcome h1) (measurable_negOutcome h0)
    (neg_hcons hcons)

/-- Under a finite measure, measurable potential outcomes, and counterfactual consistency,
`probDoom Y μ ≤ doomUpper Yobs Y μ`. -/
theorem probDoom_le_doomUpper {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) :
    probDoom Y μ ≤ doomUpper Yobs Y μ := by
  rw [doomUpper_def, ← probImmunity_negOutcome_eq_probDoom]
  exact probImmunity_le_immunityUpper (measurable_negOutcome h1) (measurable_negOutcome h0)
    (neg_hcons hcons)

/-- Dual sufficient condition for $p(\text{doom}) = 0$. -/
def NonDoomSufficient (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) : Prop :=
  NonImmunitySufficient (negObsY Yobs) (negOutcome Y) μ
/-- Definitional equality for `NonDoomSufficient`. -/
theorem nonDoomSufficient_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    NonDoomSufficient Yobs Y μ = NonImmunitySufficient (negObsY Yobs) (negOutcome Y) μ := by
  simp only [NonDoomSufficient]
/-- Characterization of `NonDoomSufficient`. -/
@[simp, grind =] theorem nonDoomSufficient_iff {Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} : NonDoomSufficient Yobs Y μ ↔ probYx (negOutcome Y) μ = 0 ∨
      probYxp (negOutcome Y) μ = 0 ∨ probYx (negOutcome Y) μ + probYxp (negOutcome Y) μ =
        probObsY (negObsY Yobs) true μ ∨ probObsY (negObsY Yobs) true μ = 0 := by
  simp only [NonDoomSufficient, nonImmunitySufficient_iff]

/-- Dual necessary condition for $p(\text{doom}) = 0$. -/
def NonDoomNecessary (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) : Prop :=
  NonImmunityNecessary X (negObsY Yobs) (negOutcome Y) μ
/-- Definitional equality for `NonDoomNecessary`. -/
theorem nonDoomNecessary_def (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (μ : Measure Ω) :
    NonDoomNecessary X Yobs Y μ = NonImmunityNecessary X (negObsY Yobs) (negOutcome Y) μ := by
  simp only [NonDoomNecessary]
/-- Characterization of `NonDoomNecessary`. -/
@[simp, grind =] theorem nonDoomNecessary_iff {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} : NonDoomNecessary X Yobs Y μ ↔
      probYx (negOutcome Y) μ + probYxp (negOutcome Y) μ ≤ 1 ∧
      probYx (negOutcome Y) μ ≤
        probJoint X (negObsY Yobs) true true μ + probJoint X (negObsY Yobs) false false μ ∧
      probYxp (negOutcome Y) μ ≤ probJoint X (negObsY Yobs) true false μ +
        probJoint X (negObsY Yobs) false true μ := by
  simp only [NonDoomNecessary, nonImmunityNecessary_iff]

/-- Sufficiency of `NonDoomSufficient` for $p(\text{doom}) = 0$. -/
theorem probDoom_eq_zero_of_sufficient {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (hsuff : NonDoomSufficient Yobs Y μ) : probDoom Y μ = 0 := by
  rw [← probImmunity_negOutcome_eq_probDoom]
  exact probImmunity_eq_zero_of_sufficient (measurable_negOutcome h1) (measurable_negOutcome h0)
    (neg_hcons hcons) (nonDoomSufficient_def Yobs Y μ ▸ hsuff)

/-- Necessity of `NonDoomNecessary` for $p(\text{doom}) = 0$. -/
theorem necessary_of_probDoom_eq_zero {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (hdoom : probDoom Y μ = 0) : NonDoomNecessary X Yobs Y μ := by
  rw [nonDoomNecessary_def]
  exact necessary_of_probImmunity_eq_zero (measurable_negOutcome h1) (measurable_negOutcome h0)
    (neg_hcons hcons) (by rw [probImmunity_negOutcome_eq_probDoom]; exact hdoom)

/-- Dual sufficient condition for $p(\text{doom}) \le \epsilon$. -/
def EpsDoomSufficient (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ) (μ : Measure Ω) : Prop :=
  EpsImmunitySufficient (negObsY Yobs) (negOutcome Y) ε μ
/-- Definitional equality for `EpsDoomSufficient`. -/
theorem epsDoomSufficient_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ) (μ : Measure Ω) :
    EpsDoomSufficient Yobs Y ε μ = EpsImmunitySufficient (negObsY Yobs) (negOutcome Y) ε μ := by
  simp only [EpsDoomSufficient]
/-- Characterization of `EpsDoomSufficient`. -/
@[simp, grind =] theorem epsDoomSufficient_iff {Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {ε : ℝ} {μ : Measure Ω} : EpsDoomSufficient Yobs Y ε μ ↔
      probYx (negOutcome Y) μ ≤ ε ∨ probYxp (negOutcome Y) μ ≤ ε ∨
      probYx (negOutcome Y) μ + probYxp (negOutcome Y) μ ≤
        probObsY (negObsY Yobs) true μ + ε ∨ probObsY (negObsY Yobs) true μ ≤ ε := by
  simp only [EpsDoomSufficient, epsImmunitySufficient_iff]

/-- Dual necessary condition for $p(\text{doom}) \le \epsilon$. -/
def EpsDoomNecessary (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ)
    (μ : Measure Ω) : Prop := EpsImmunityNecessary X (negObsY Yobs) (negOutcome Y) ε μ
/-- Definitional equality for `EpsDoomNecessary`. -/
theorem epsDoomNecessary_def (X Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ) (μ : Measure Ω) :
    EpsDoomNecessary X Yobs Y ε μ = EpsImmunityNecessary X (negObsY Yobs) (negOutcome Y) ε μ := by
  simp only [EpsDoomNecessary]
/-- Characterization of `EpsDoomNecessary`. -/
@[simp, grind =] theorem epsDoomNecessary_iff {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool}
    {ε : ℝ} {μ : Measure Ω} : EpsDoomNecessary X Yobs Y ε μ ↔
      probYx (negOutcome Y) μ + probYxp (negOutcome Y) μ ≤ 1 + ε ∧
      probYx (negOutcome Y) μ ≤ probJoint X (negObsY Yobs) true true μ +
        probJoint X (negObsY Yobs) false false μ + ε ∧
      probYxp (negOutcome Y) μ ≤ probJoint X (negObsY Yobs) true false μ +
        probJoint X (negObsY Yobs) false true μ + ε := by
  simp only [EpsDoomNecessary, epsImmunityNecessary_iff]

/-- Sufficiency of `EpsDoomSufficient` for $p(\text{doom}) \le \epsilon$. -/
theorem probDoom_le_of_eps_sufficient {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool} {ε : ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h1 : Measurable (Y true)) (h0 : Measurable (Y false))
    (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (hsuff : EpsDoomSufficient Yobs Y ε μ) : probDoom Y μ ≤ ε := by
  rw [← probImmunity_negOutcome_eq_probDoom]
  exact probImmunity_le_of_eps_sufficient (measurable_negOutcome h1) (measurable_negOutcome h0)
    (neg_hcons hcons) (epsDoomSufficient_def Yobs Y ε μ ▸ hsuff)

/-- Necessity of `EpsDoomNecessary` for $p(\text{doom}) \le \epsilon$. -/
theorem eps_necessary_of_probDoom_le {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool} {ε : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (hdoom : probDoom Y μ ≤ ε) : EpsDoomNecessary X Yobs Y ε μ := by
  rw [epsDoomNecessary_def]
  exact eps_necessary_of_probImmunity_le (measurable_negOutcome h1) (measurable_negOutcome h0)
    (neg_hcons hcons) (by rw [probImmunity_negOutcome_eq_probDoom]; exact hdoom)

/-- $\epsilon$-tightened lower bound on $p(\text{harm})$ under $p(\text{doom}) \le \epsilon$. -/
noncomputable def doomEpsHarmLower (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ)
    (μ : Measure Ω) : ℝ := max (tianPearlHarmLower Yobs Y μ) (1 - probYx Y μ - ε)
/-- Definitional equality for `doomEpsHarmLower`. -/
theorem doomEpsHarmLower_def (Yobs : Ω → Bool) (Y : Bool → Ω → Bool) (ε : ℝ) (μ : Measure Ω) :
    doomEpsHarmLower Yobs Y ε μ = max (tianPearlHarmLower Yobs Y μ) (1 - probYx Y μ - ε) := by
  simp only [doomEpsHarmLower]

/-- Under a probability measure, measurable potential outcomes, counterfactual consistency, and
$p(\text{doom}) \le \epsilon$, `doomEpsHarmLower Yobs Y ε μ ≤ probHarm Y μ`. -/
theorem doomEpsHarmLower_le_probHarm {X Yobs : Ω → Bool} {Y : Bool → Ω → Bool} {ε : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h1 : Measurable (Y true))
    (h0 : Measurable (Y false)) (hcons : ∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω)
    (hdoom : probDoom Y μ ≤ ε) : doomEpsHarmLower Yobs Y ε μ ≤ probHarm Y μ := by
  rw [doomEpsHarmLower_def]
  have hsum := probImmunity_add_probDoom_add_probBenefit_add_probHarm (μ := μ) h1 h0
  have hyx := probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0
  exact max_le (tianPearlHarmLower_le_probHarm h1 h0 hcons) (by linarith)

end EpsAndDoomDuality

section NonVacuity

private noncomputable def uniformBoolPairMeasure : Measure (Bool × Bool) :=
  ((4 : ENNReal)⁻¹) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false))

private lemma uniformBoolPairMeasure_isProb : IsProbabilityMeasure uniformBoolPairMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolPairMeasure, smul_apply, add_apply, measure_univ, smul_eq_mul]
  calc (4 : ENNReal)⁻¹ * (1 + 1 + 1 + 1) = (4 : ENNReal)⁻¹ * 4 := by ring
    _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma uniformBoolPairMeasure_real (p : Bool × Bool → Prop) [DecidablePred p] :
    uniformBoolPairMeasure.real {ω | p ω} =
      ((if p (true, true) then (1 : ℝ) else 0) + (if p (true, false) then 1 else 0) +
        (if p (false, true) then 1 else 0) + (if p (false, false) then 1 else 0)) / 4 := by
  rw [uniformBoolPairMeasure, measureReal_ennreal_smul_apply, measureReal_def, add_apply,
    add_apply, add_apply, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [← measureReal_def, Measure.dirac_real_apply, Set.indicator_apply,
    Set.mem_ofPred_eq, Pi.one_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring

private def witnessX : Bool × Bool → Bool := fun p ↦ !(p.1 == p.2)
private def witnessY : Bool → Bool × Bool → Bool := fun a p ↦ if a then p.1 else p.2

/-- Non-vacuity witness on `Bool × Bool`: a consistent probability model in which all four
principal-stratum probabilities are strictly positive and
`probImmunity Y μ < immunityUpper Yobs Y μ`. -/
theorem nonVacuity_nonImmunity_bounds :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X Yobs : Bool × Bool → Bool) (Y : Bool → Bool × Bool → Bool),
      Measurable X ∧ Measurable (Y true) ∧ Measurable (Y false) ∧
      (∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) ∧
      0 < probImmunity Y μ ∧ 0 < probDoom Y μ ∧ 0 < probBenefit Y μ ∧ 0 < probHarm Y μ ∧
      probImmunity Y μ < immunityUpper Yobs Y μ := by
  refine ⟨uniformBoolPairMeasure, uniformBoolPairMeasure_isProb, witnessX,
    ProbabilityTheory.realizedOutcome witnessX witnessY, witnessY, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, fun _ ↦ rfl, ?_⟩
  simp only [probImmunity_def, probDoom_def, probBenefit_def, probHarm_def, immunityUpper_def,
    probYx_def, probYxp_def, probObsY_def, immuneSet_def, doomedSet_def, benefitedSet_def,
    harmedSet_def, uniformBoolPairMeasure_real, ProbabilityTheory.realizedOutcome_apply,
    witnessX, witnessY]; norm_num

/-- Non-vacuity witness on `Bool × Bool` for strict tightening of the $\epsilon$-lower bound on
$p(\text{benefit})$: a consistent probability model with $p(\text{immunity}) \le \epsilon$,
`tianPearlBenefitLower Yobs Y μ < epsBenefitLower Yobs Y ε μ ≤ probBenefit Y μ`, and
$\epsilon < \min(p(y_{x'}), p(y))$. -/
theorem nonVacuity_epsBenefitLower_strict :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X Yobs : Bool × Bool → Bool) (Y : Bool → Bool × Bool → Bool) (ε : ℝ),
      Measurable X ∧ Measurable (Y true) ∧ Measurable (Y false) ∧
      (∀ ω, Yobs ω = ProbabilityTheory.realizedOutcome X Y ω) ∧
      probImmunity Y μ ≤ ε ∧ tianPearlBenefitLower Yobs Y μ < epsBenefitLower Yobs Y ε μ ∧
      epsBenefitLower Yobs Y ε μ ≤ probBenefit Y μ ∧
      ε < min (probYxp Y μ) (probObsY Yobs true μ) := by
  refine ⟨uniformBoolPairMeasure, uniformBoolPairMeasure_isProb, witnessX,
    ProbabilityTheory.realizedOutcome witnessX witnessY, witnessY, (1 / 4 : ℝ),
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete, fun _ ↦ rfl, ?_⟩
  simp only [probImmunity_def, epsBenefitLower_def, tianPearlBenefitLower_def, probBenefit_def,
    probYx_def, probYxp_def, probObsY_def, immuneSet_def, benefitedSet_def,
    uniformBoolPairMeasure_real, ProbabilityTheory.realizedOutcome_apply, witnessX, witnessY]
  norm_num

end NonVacuity

end

end Papers.arxiv_2309_11942
