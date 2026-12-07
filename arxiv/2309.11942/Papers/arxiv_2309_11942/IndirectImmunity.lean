module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose M. Peña, "On the Probability of
   Immunity", arXiv:2309.11942 (v2), https://arxiv.org/abs/2309.11942v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11942.IndirectMediation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Indirect Benefit, Indirect Harm, and Monotonicity Conditions

Formalizes the indirect benefit/harm conditions and $\epsilon$-bounds (Section 3,
`main.tex:299-317`), Section 5 `p(harm)` extension (`main.tex:461`), and a 16-point joint
non-vacuity witness for Jose M. Peña, *On the Probability of Immunity* (`arXiv:2309.11942v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_11942.indirectBenefit_eq_frontdoor_of_nonImmunity`,
  `Papers.arxiv_2309_11942.indirectHarm_eq_frontdoor_of_nonImmunity`,
  `Papers.arxiv_2309_11942.indirect_eps_immunity_sufficient`,
  `Papers.arxiv_2309_11942.indirect_nonImmunity_sufficient`,
  `Papers.arxiv_2309_11942.indirect_eps_immunity_necessary`,
  `Papers.arxiv_2309_11942.indirect_nonImmunity_necessary`,
  `Papers.arxiv_2309_11942.indirect_eps_benefit_bounds`,
  `Papers.arxiv_2309_11942.indirect_eps_harm_bounds`
- `Papers.arxiv_2309_11942.indirect_eq_MandP`,
  `Papers.arxiv_2309_11942.indirectBenefit_eq_frontdoor_sub_of_monotonicity`,
  `Papers.arxiv_2309_11942.indirectHarm_bounds`,
  `Papers.arxiv_2309_11942.indirect_eps_harm_sufficient`,
  `Papers.arxiv_2309_11942.indirect_monotonicity_sufficient`,
  `Papers.arxiv_2309_11942.indirect_eps_harm_necessary`,
  `Papers.arxiv_2309_11942.indirect_monotonicity_necessary`,
  `Papers.arxiv_2309_11942.indirectBenefit_bounds_of_eps_harm`
- `Papers.arxiv_2309_11942.exists_frontdoor_mediation_witness`

## Source correspondence

Source: `main.tex` (`arXiv:2309.11942v2`, Sections 3 and 5).

- Indirect benefit/harm and conditions (`main.tex:299-317`):
  `indirectBenefit_eq_frontdoor_of_nonImmunity`,
  `indirectHarm_eq_frontdoor_of_nonImmunity`, `indirect_eps_immunity_sufficient`,
  `indirect_nonImmunity_sufficient`, `indirect_eps_immunity_necessary`,
  `indirect_nonImmunity_necessary`, `indirect_eps_benefit_bounds`, `indirect_eps_harm_bounds`.
- Section 5 `p(harm)` extension (`main.tex:461`): `indirect_eq_MandP`,
  `indirectBenefit_eq_frontdoor_sub_of_monotonicity`, `indirectHarm_bounds`,
  `indirect_eps_harm_sufficient`, `indirect_monotonicity_sufficient`,
  `indirect_eps_harm_necessary`, `indirect_monotonicity_necessary`,
  `indirectBenefit_bounds_of_eps_harm`.
- Joint non-vacuity witness instantiating `IsBayesianInverse`, front-door identification,
  $G$-adjustment, and positive principal strata: `exists_frontdoor_mediation_witness`.

## Formalization Notes

None.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2309_11942
public section

/-! ### 1. Indirect Benefit, Indirect Harm, Conditions, and $\epsilon$-Bounds -/
section IndirectBenefitAndHarm
variable {Ω 𝒵 : Type*} [MeasurableSpace Ω] [Fintype 𝒵] {μ : Measure Ω}
  {X : Ω → Bool} {Z : Ω → 𝒵} {Yobs : Ω → Bool} {Y_H : Bool → Ω → Bool}

private theorem tianPearl_bounds [IsProbabilityMeasure μ] (X' : Ω → Bool) {Y : Bool → Ω → Bool}
    (h1 : Measurable (Y true)) (h0 : Measurable (Y false)) : let R := realizedOutcome X' Y
    (0 ≤ probImmunity Y μ ∧ probYx Y μ + probYxp Y μ - 1 ≤ probImmunity Y μ ∧
      probYx Y μ - probJoint X' R true true μ - probJoint X' R false false μ ≤ probImmunity Y μ ∧
      probYxp Y μ - probJoint X' R true false μ - probJoint X' R false true μ ≤ probImmunity Y μ ∧
      probImmunity Y μ ≤ probYx Y μ ∧ probImmunity Y μ ≤ probYxp Y μ ∧
      probImmunity Y μ ≤ probYx Y μ - probObsY R true μ + probYxp Y μ ∧
      probImmunity Y μ ≤ probObsY R true μ) ∧
    (0 ≤ probBenefit Y μ ∧ probYx Y μ - probYxp Y μ ≤ probBenefit Y μ ∧
      probObsY R true μ - probYxp Y μ ≤ probBenefit Y μ ∧
      probYx Y μ - probObsY R true μ ≤ probBenefit Y μ ∧
      probBenefit Y μ ≤ probYx Y μ ∧ probBenefit Y μ ≤ 1 - probYxp Y μ ∧
      probBenefit Y μ ≤ probJoint X' R true true μ + probJoint X' R false false μ ∧
      probBenefit Y μ ≤ probYx Y μ - probYxp Y μ +
        probJoint X' R true false μ + probJoint X' R false true μ) := by
  have h1' := probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0
  have h0' := probYxp_eq_probImmunity_add_probHarm (μ := μ) h1 h0
  have hsum := probImmunity_add_probDoom_add_probBenefit_add_probHarm (μ := μ) h1 h0
  have hben : probBenefit Y μ ≤ probJoint X' (realizedOutcome X' Y) true true μ +
      probJoint X' (realizedOutcome X' Y) false false μ := by
    rw [probBenefit_def, probJoint_def, probJoint_def]
    exact (measureReal_mono (benefitedSet_subset_obsJoint X' Y)).trans (measureReal_union_le _ _)
  have hharm : probHarm Y μ ≤ probJoint X' (realizedOutcome X' Y) true false μ +
      probJoint X' (realizedOutcome X' Y) false true μ := by
    rw [probHarm_def, probJoint_def, probJoint_def]
    exact (measureReal_mono (harmedSet_subset_obsJoint X' Y)).trans (measureReal_union_le _ _)
  have himm : probImmunity Y μ ≤ probObsY (realizedOutcome X' Y) true μ := by
    rw [probImmunity_def, probObsY_def]
    exact measureReal_mono (immuneSet_subset_realizedOutcome_true X' Y)
  have hobs : probObsY (realizedOutcome X' Y) true μ ≤ probBenefit Y μ + probYxp Y μ := by
    rw [probObsY_def, probBenefit_def, probYxp_def]; exact (measureReal_mono
      (setOf_realizedOutcome_true_subset_benefited_union_Yxp X' Y)).trans (measureReal_union_le _ _)
  have hi := probImmunity_nonneg Y μ; have hd := probDoom_nonneg Y μ
  have hb := probBenefit_nonneg Y μ; have hh := probHarm_nonneg Y μ
  exact ⟨⟨hi, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, himm⟩,
    ⟨hb, by linarith, by linarith, by linarith, by linarith, by linarith, hben, by linarith⟩⟩

private theorem swap_benefit_eq_harm (μ : Measure Ω) (X : Ω → Bool) (Y : Bool → Ω → Bool) :
    let X' : Ω → Bool := fun ω ↦ !X ω; let Y' : Bool → Ω → Bool := fun b ↦ Y (!b)
    let R := realizedOutcome X Y
    realizedOutcome X' Y' = R ∧ probBenefit Y' μ = probHarm Y μ ∧
    probHarm Y' μ = probBenefit Y μ ∧ probYx Y' μ = probYxp Y μ ∧ probYxp Y' μ = probYx Y μ ∧
    probJoint X' R true true μ = probJoint X R false true μ ∧
    probJoint X' R false false μ = probJoint X R true false μ ∧
    probJoint X' R true false μ = probJoint X R false false μ ∧
    probJoint X' R false true μ = probJoint X R true true μ := by
  intro X' Y'; refine ⟨by ext ω; simp [X', Y', realizedOutcome_apply], ?_, ?_, ?_, ?_, ?_⟩
  · rw [probBenefit_def, probHarm_def, show benefitedSet Y' = harmedSet Y by
      ext ω; simp [Y', mem_benefitedSet_iff, mem_harmedSet_iff, and_comm]]
  · rw [probHarm_def, probBenefit_def, show harmedSet Y' = benefitedSet Y by
      ext ω; simp [Y', mem_benefitedSet_iff, mem_harmedSet_iff, and_comm]]
  · rw [probYx_def, probYxp_def]; rfl
  · rw [probYxp_def, probYx_def]; rfl
  · simp only [probJoint_def, X', Bool.not_eq_true', Bool.not_eq_false', and_self]

private theorem harm_tianPearl_bounds [IsProbabilityMeasure μ] (h1 : Measurable (Y_H true))
    (h0 : Measurable (Y_H false)) (hCons : Yobs = realizedOutcome X Y_H)
    (hFD1 : probYx Y_H μ = frontdoorProb μ X Z Yobs true)
    (hFD0 : probYxp Y_H μ = frontdoorProb μ X Z Yobs false) :
    (0 ≤ probHarm Y_H μ ∧
      frontdoorProb μ X Z Yobs false - frontdoorProb μ X Z Yobs true ≤ probHarm Y_H μ ∧
      probObsY Yobs true μ - frontdoorProb μ X Z Yobs true ≤ probHarm Y_H μ ∧
      frontdoorProb μ X Z Yobs false - probObsY Yobs true μ ≤ probHarm Y_H μ) ∧
    (probHarm Y_H μ ≤ frontdoorProb μ X Z Yobs false ∧
      probHarm Y_H μ ≤ 1 - frontdoorProb μ X Z Yobs true ∧
      probHarm Y_H μ ≤ probJoint X Yobs false true μ + probJoint X Yobs true false μ ∧
      probHarm Y_H μ ≤ frontdoorProb μ X Z Yobs false - frontdoorProb μ X Z Yobs true +
        probJoint X Yobs false false μ + probJoint X Yobs true true μ) := by
  subst hCons; have hsw := swap_benefit_eq_harm μ X Y_H
  have hb := (tianPearl_bounds (μ := μ) (fun ω ↦ !X ω) (Y := fun b ↦ Y_H (!b)) h0 h1).2
  dsimp only at hsw; rw [hsw.1, hsw.2.1, hsw.2.2.2.1, hsw.2.2.2.2.1, hsw.2.2.2.2.2.1,
    hsw.2.2.2.2.2.2.1, hsw.2.2.2.2.2.2.2.1, hsw.2.2.2.2.2.2.2.2, hFD1, hFD0] at hb
  exact ⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩, hb.2.2.2.2⟩

/-- For a finite measure `μ` with measurable `Y_H`, under non-immunity $q(\text{immunity}) = 0$
and front-door identification $q(y_x) = \mathrm{FD}(\mathrm{true})$, indirect benefit equals
$IB = q(\text{benefit}) = \mathrm{FD}(\mathrm{true})$. -/
theorem indirectBenefit_eq_frontdoor_of_nonImmunity [IsFiniteMeasure μ]
    (h1 : Measurable (Y_H true)) (h0 : Measurable (Y_H false))
    (hFD : probYx Y_H μ = frontdoorProb μ X Z Yobs true) (himm : probImmunity Y_H μ = 0) :
    probBenefit Y_H μ = frontdoorProb μ X Z Yobs true :=
  (probBenefit_eq_probYx_of_probImmunity_eq_zero h1 h0 himm).trans hFD
/-- For a finite measure `μ` with measurable `Y_H`, under non-immunity $q(\text{immunity}) = 0$
and front-door identification $q(y_{x'}) = \mathrm{FD}(\mathrm{false})$, indirect harm equals
$IH = q(\text{harm}) = \mathrm{FD}(\mathrm{false})$. -/
theorem indirectHarm_eq_frontdoor_of_nonImmunity [IsFiniteMeasure μ]
    (h1 : Measurable (Y_H true)) (h0 : Measurable (Y_H false))
    (hFD : probYxp Y_H μ = frontdoorProb μ X Z Yobs false) (himm : probImmunity Y_H μ = 0) :
    probHarm Y_H μ = frontdoorProb μ X Z Yobs false :=
  (probHarm_eq_probYxp_of_probImmunity_eq_zero h1 h0 himm).trans hFD

section FrontDoorBounds
variable [instProb : IsProbabilityMeasure μ] (h1 : Measurable (Y_H true))
  (h0 : Measurable (Y_H false)) (hCons : Yobs = realizedOutcome X Y_H)
  (hFD1 : probYx Y_H μ = frontdoorProb μ X Z Yobs true)
  (hFD0 : probYxp Y_H μ = frontdoorProb μ X Z Yobs false)
include instProb h1 h0 hCons hFD1 hFD0

/-- Sufficient condition for $\epsilon$-bounded indirect immunity $q(\text{immunity}) \le \epsilon$
on $H$ when `μ` is a probability measure with consistency and front-door identification: it holds
if $\mathrm{FD}(\mathrm{true}) \le \epsilon$, $\mathrm{FD}(\mathrm{false}) \le \epsilon$,
$\mathrm{FD}(\mathrm{true}) + \mathrm{FD}(\mathrm{false}) \le p(y) + \epsilon$, or
$p(y) \le \epsilon$. -/
theorem indirect_eps_immunity_sufficient (ε : ℝ)
    (hSuf : frontdoorProb μ X Z Yobs true ≤ ε ∨ frontdoorProb μ X Z Yobs false ≤ ε ∨
      frontdoorProb μ X Z Yobs true + frontdoorProb μ X Z Yobs false ≤ probObsY Yobs true μ + ε ∨
      probObsY Yobs true μ ≤ ε) : probImmunity Y_H μ ≤ ε := by
  subst hCons; have hb := (tianPearl_bounds (μ := μ) X h1 h0).1
  rw [hFD1, hFD0] at hb; rcases hSuf with h | h | h | h <;> linarith
/-- Sufficient condition for indirect non-immunity $q(\text{immunity}) = 0$ on $H$ when `μ` is a
probability measure with consistency and front-door identification: it holds if
$\mathrm{FD}(\mathrm{true}) = 0$, $\mathrm{FD}(\mathrm{false}) = 0$,
$\mathrm{FD}(\mathrm{true}) + \mathrm{FD}(\mathrm{false}) = p(y)$, or $p(y) = 0$. -/
theorem indirect_nonImmunity_sufficient
    (hSuf : frontdoorProb μ X Z Yobs true = 0 ∨ frontdoorProb μ X Z Yobs false = 0 ∨
      frontdoorProb μ X Z Yobs true + frontdoorProb μ X Z Yobs false = probObsY Yobs true μ ∨
      probObsY Yobs true μ = 0) : probImmunity Y_H μ = 0 :=
  le_antisymm (indirect_eps_immunity_sufficient h1 h0 hCons hFD1 hFD0 0 <| by
    rcases hSuf with h | h | h | h
    exacts [Or.inl h.le, Or.inr (.inl h.le), Or.inr (.inr (.inl (by linarith))),
      Or.inr (.inr (.inr h.le))]) (probImmunity_nonneg Y_H μ)
/-- Necessary condition for $\epsilon$-bounded indirect immunity $q(\text{immunity}) \le \epsilon$
on $H$ when `μ` is a probability measure with consistency and front-door identification:
$\mathrm{FD}(\mathrm{true}) + \mathrm{FD}(\mathrm{false}) \le 1 + \epsilon$,
$\mathrm{FD}(\mathrm{true}) \le p(x, y) + p(x', y') + \epsilon$, and
$\mathrm{FD}(\mathrm{false}) \le p(x, y') + p(x', y) + \epsilon$. -/
theorem indirect_eps_immunity_necessary (ε : ℝ) (himm : probImmunity Y_H μ ≤ ε) :
    frontdoorProb μ X Z Yobs true + frontdoorProb μ X Z Yobs false ≤ 1 + ε ∧
    frontdoorProb μ X Z Yobs true ≤ probJoint X Yobs true true μ + probJoint X Yobs false false μ
      + ε ∧ frontdoorProb μ X Z Yobs false ≤
      probJoint X Yobs true false μ + probJoint X Yobs false true μ + ε := by
  subst hCons; have hb := (tianPearl_bounds (μ := μ) X h1 h0).1
  rw [hFD1, hFD0] at hb; exact ⟨by linarith, by linarith, by linarith⟩
/-- Necessary condition for indirect non-immunity $q(\text{immunity}) = 0$ on $H$ when `μ` is a
probability measure with consistency and front-door identification:
$\mathrm{FD}(\mathrm{true}) + \mathrm{FD}(\mathrm{false}) \le 1$,
$\mathrm{FD}(\mathrm{true}) \le p(x, y) + p(x', y')$, and
$\mathrm{FD}(\mathrm{false}) \le p(x, y') + p(x', y)$. -/
theorem indirect_nonImmunity_necessary (himm : probImmunity Y_H μ = 0) :
    frontdoorProb μ X Z Yobs true + frontdoorProb μ X Z Yobs false ≤ 1 ∧
    frontdoorProb μ X Z Yobs true ≤ probJoint X Yobs true true μ + probJoint X Yobs false false μ
      ∧ frontdoorProb μ X Z Yobs false ≤
      probJoint X Yobs true false μ + probJoint X Yobs false true μ := by
  simpa only [add_zero] using indirect_eps_immunity_necessary h1 h0 hCons hFD1 hFD0 0 himm.le
/-- Tightened Tian--Pearl bounds on indirect benefit $IB = q(\text{benefit})$ under front-door
identification and $\epsilon$-bounded indirect immunity $q(\text{immunity}) \le \epsilon$ on a
probability space. -/
theorem indirect_eps_benefit_bounds (ε : ℝ) (himm : probImmunity Y_H μ ≤ ε) :
    let fd1 := frontdoorProb μ X Z Yobs true; let fd0 := frontdoorProb μ X Z Yobs false
    let pY := probObsY Yobs true μ
    max 0 (max (fd1 - fd0) (max (pY - fd0) (max (fd1 - pY) (fd1 - ε)))) ≤ probBenefit Y_H μ ∧
    probBenefit Y_H μ ≤ min fd1 (min (1 - fd0)
      (min (probJoint X Yobs true true μ + probJoint X Yobs false false μ)
        (fd1 - fd0 + probJoint X Yobs true false μ + probJoint X Yobs false true μ))) := by
  subst hCons; have hb := (tianPearl_bounds (μ := μ) X h1 h0).2
  have h1' := probYx_eq_probImmunity_add_probBenefit (μ := μ) h1 h0
  rw [hFD1] at h1'; rw [hFD1, hFD0] at hb; simp only [max_le_iff, le_min_iff]
  exact ⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, by linarith⟩, hb.2.2.2.2⟩
/-- Tightened Tian--Pearl bounds on indirect harm $IH = q(\text{harm})$ under front-door
identification and $\epsilon$-bounded indirect immunity $q(\text{immunity}) \le \epsilon$ on a
probability space. -/
theorem indirect_eps_harm_bounds (ε : ℝ) (himm : probImmunity Y_H μ ≤ ε) :
    let fd1 := frontdoorProb μ X Z Yobs true; let fd0 := frontdoorProb μ X Z Yobs false
    let pY := probObsY Yobs true μ
    max 0 (max (fd0 - fd1) (max (pY - fd1) (max (fd0 - pY) (fd0 - ε)))) ≤ probHarm Y_H μ ∧
    probHarm Y_H μ ≤ min fd0 (min (1 - fd1)
      (min (probJoint X Yobs false true μ + probJoint X Yobs true false μ)
        (fd0 - fd1 + probJoint X Yobs false false μ + probJoint X Yobs true true μ))) := by
  have hb := harm_tianPearl_bounds h1 h0 hCons hFD1 hFD0
  have h0' := probYxp_eq_probImmunity_add_probHarm (μ := μ) h1 h0
  rw [hFD0] at h0'; simp only [max_le_iff, le_min_iff]
  exact ⟨⟨hb.1.1, hb.1.2.1, hb.1.2.2.1, hb.1.2.2.2, by linarith⟩, hb.2⟩
end FrontDoorBounds
end IndirectBenefitAndHarm

/-! ### 2. Indirect $p(\text{harm})$ Extension -/
section IndirectHarmExtension
variable {Ω 𝒵 : Type*} [MeasurableSpace Ω] [Fintype 𝒵] {μ : Measure Ω}
  {X : Ω → Bool} {Z : Ω → 𝒵} {Yobs : Ω → Bool} {Y_H : Bool → Ω → Bool}

/-- Front-door causal-effect decomposition on $H$ for a finite measure `μ`:
$IB - IH = \mathrm{FD}(\mathrm{true}) - \mathrm{FD}(\mathrm{false})$. -/
theorem indirect_eq_MandP [IsFiniteMeasure μ] (h1 : Measurable (Y_H true))
    (h0 : Measurable (Y_H false)) (hFD1 : probYx Y_H μ = frontdoorProb μ X Z Yobs true)
    (hFD0 : probYxp Y_H μ = frontdoorProb μ X Z Yobs false) : probBenefit Y_H μ - probHarm Y_H μ =
      frontdoorProb μ X Z Yobs true - frontdoorProb μ X Z Yobs false := by
  rw [← hFD1, ← hFD0, ate_eq_probBenefit_sub_probHarm h1 h0]
/-- Under indirect monotonicity ($q(\text{harm}) = 0$) and front-door identification on $H$
for a finite measure `μ`, $IB = \mathrm{FD}(\mathrm{true}) - \mathrm{FD}(\mathrm{false})$. -/
theorem indirectBenefit_eq_frontdoor_sub_of_monotonicity [IsFiniteMeasure μ]
    (h1 : Measurable (Y_H true)) (h0 : Measurable (Y_H false))
    (hFD1 : probYx Y_H μ = frontdoorProb μ X Z Yobs true)
    (hFD0 : probYxp Y_H μ = frontdoorProb μ X Z Yobs false) (hharm : probHarm Y_H μ = 0) :
    probBenefit Y_H μ = frontdoorProb μ X Z Yobs true - frontdoorProb μ X Z Yobs false := by
  linarith [indirect_eq_MandP h1 h0 hFD1 hFD0]

section IndirectHarmBounds
variable [instProb : IsProbabilityMeasure μ] (h1 : Measurable (Y_H true))
  (h0 : Measurable (Y_H false)) (hCons : Yobs = realizedOutcome X Y_H)
  (hFD1 : probYx Y_H μ = frontdoorProb μ X Z Yobs true)
  (hFD0 : probYxp Y_H μ = frontdoorProb μ X Z Yobs false)
include instProb h1 h0 hCons hFD1 hFD0

/-- Tian--Pearl / Mueller--Pearl bounds on indirect harm $IH = q(\text{harm})$ under front-door
identification on $H$ for a probability measure `μ`. -/
theorem indirectHarm_bounds :
    let fd1 := frontdoorProb μ X Z Yobs true; let fd0 := frontdoorProb μ X Z Yobs false
    let pY := probObsY Yobs true μ
    max 0 (max (fd0 - fd1) (max (pY - fd1) (fd0 - pY))) ≤ probHarm Y_H μ ∧
    probHarm Y_H μ ≤ min fd0 (min (1 - fd1)
      (min (probJoint X Yobs false true μ + probJoint X Yobs true false μ)
        (fd0 - fd1 + probJoint X Yobs false false μ + probJoint X Yobs true true μ))) := by
  simpa only [max_le_iff, le_min_iff] using harm_tianPearl_bounds h1 h0 hCons hFD1 hFD0
/-- Sufficient condition for $\epsilon$-bounded indirect harm $q(\text{harm}) \le \epsilon$ on
$H$: it holds if $\mathrm{FD}(\mathrm{false}) \le \epsilon$,
$1 - \mathrm{FD}(\mathrm{true}) \le \epsilon$,
$\mathrm{FD}(\mathrm{false}) - \mathrm{FD}(\mathrm{true}) + p(x', y') + p(x, y) \le \epsilon$,
or $p(x', y) + p(x, y') \le \epsilon$. -/
theorem indirect_eps_harm_sufficient (ε : ℝ)
    (hSuf : frontdoorProb μ X Z Yobs false ≤ ε ∨ 1 - frontdoorProb μ X Z Yobs true ≤ ε ∨
      frontdoorProb μ X Z Yobs false - frontdoorProb μ X Z Yobs true +
        probJoint X Yobs false false μ + probJoint X Yobs true true μ ≤ ε ∨
      probJoint X Yobs false true μ + probJoint X Yobs true false μ ≤ ε) :
    probHarm Y_H μ ≤ ε := by
  have hb := (indirectHarm_bounds h1 h0 hCons hFD1 hFD0).2
  simp only [le_min_iff] at hb; rcases hSuf with h | h | h | h <;> linarith
/-- Sufficient condition for indirect monotonicity $q(\text{harm}) = 0$ on $H$: it holds if
$\mathrm{FD}(\mathrm{false}) = 0$, $\mathrm{FD}(\mathrm{true}) = 1$,
$\mathrm{FD}(\mathrm{true}) - \mathrm{FD}(\mathrm{false}) = p(x, y) + p(x', y')$, or
$p(x', y) + p(x, y') = 0$. -/
theorem indirect_monotonicity_sufficient
    (hSuf : frontdoorProb μ X Z Yobs false = 0 ∨ frontdoorProb μ X Z Yobs true = 1 ∨
      frontdoorProb μ X Z Yobs true - frontdoorProb μ X Z Yobs false =
        probJoint X Yobs true true μ + probJoint X Yobs false false μ ∨
      probJoint X Yobs false true μ + probJoint X Yobs true false μ = 0) :
    probHarm Y_H μ = 0 :=
  le_antisymm (indirect_eps_harm_sufficient h1 h0 hCons hFD1 hFD0 0 <| by
    rcases hSuf with h | h | h | h; exacts [Or.inl h.le, Or.inr (.inl (by linarith)),
      Or.inr (.inr (.inl (by linarith))), Or.inr (.inr (.inr h.le))]) (probHarm_nonneg Y_H μ)
/-- Necessary condition for $\epsilon$-bounded indirect harm $q(\text{harm}) \le \epsilon$ on
$H$: $\mathrm{FD}(\mathrm{false}) - \mathrm{FD}(\mathrm{true}) \le \epsilon$,
$p(y) - \mathrm{FD}(\mathrm{true}) \le \epsilon$, and
$\mathrm{FD}(\mathrm{false}) - p(y) \le \epsilon$. -/
theorem indirect_eps_harm_necessary (ε : ℝ) (hharm : probHarm Y_H μ ≤ ε) :
    frontdoorProb μ X Z Yobs false - frontdoorProb μ X Z Yobs true ≤ ε ∧
    probObsY Yobs true μ - frontdoorProb μ X Z Yobs true ≤ ε ∧
    frontdoorProb μ X Z Yobs false - probObsY Yobs true μ ≤ ε := by
  have hb := (indirectHarm_bounds h1 h0 hCons hFD1 hFD0).1
  simp only [max_le_iff] at hb; exact ⟨by linarith, by linarith, by linarith⟩
/-- Necessary condition for indirect monotonicity $q(\text{harm}) = 0$ on $H$:
$\mathrm{FD}(\mathrm{false}) \le \mathrm{FD}(\mathrm{true})$,
$p(y) \le \mathrm{FD}(\mathrm{true})$, and $\mathrm{FD}(\mathrm{false}) \le p(y)$. -/
theorem indirect_monotonicity_necessary (hharm : probHarm Y_H μ = 0) :
    frontdoorProb μ X Z Yobs false ≤ frontdoorProb μ X Z Yobs true ∧
    probObsY Yobs true μ ≤ frontdoorProb μ X Z Yobs true ∧
    frontdoorProb μ X Z Yobs false ≤ probObsY Yobs true μ := by
  have h := indirect_eps_harm_necessary h1 h0 hCons hFD1 hFD0 0 hharm.le
  exact ⟨by linarith, by linarith, by linarith⟩
/-- Tightened bounds on indirect benefit $IB = q(\text{benefit})$ under front-door
identification and $\epsilon$-bounded indirect harm $q(\text{harm}) \le \epsilon$, adding the
upper bound $\mathrm{FD}(\mathrm{true}) - \mathrm{FD}(\mathrm{false}) + \epsilon$. -/
theorem indirectBenefit_bounds_of_eps_harm (ε : ℝ) (hharm : probHarm Y_H μ ≤ ε) :
    let fd1 := frontdoorProb μ X Z Yobs true; let fd0 := frontdoorProb μ X Z Yobs false
    let pY := probObsY Yobs true μ
    max 0 (max (fd1 - fd0) (max (pY - fd0) (fd1 - pY))) ≤ probBenefit Y_H μ ∧
    probBenefit Y_H μ ≤ min fd1 (min (1 - fd0)
      (min (probJoint X Yobs true true μ + probJoint X Yobs false false μ)
        (min (fd1 - fd0 + probJoint X Yobs true false μ + probJoint X Yobs false true μ)
          (fd1 - fd0 + ε)))) := by
  subst hCons; have hb := (tianPearl_bounds (μ := μ) X h1 h0).2
  have hmp := indirect_eq_MandP h1 h0 hFD1 hFD0; rw [hFD1, hFD0] at hb
  simp only [max_le_iff, le_min_iff]
  exact ⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩,
    ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2, by linarith⟩⟩
end IndirectHarmBounds
end IndirectHarmExtension

/-! ### 3. Joint Non-Vacuity Witness -/
section NonVacuityWitness

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert i s hi ih => simp [Finset.sum_insert hi, ih]
private theorem compProd_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (μ : Measure α) [SFinite μ] (κ : Kernel α β)
    [IsSFiniteKernel κ] (a : α) (b : β) : (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  rw [show ({(a, b)} : Set (α × β)) = {a} ×ˢ {b} by ext ⟨_, _⟩; simp,
    Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' a (κ.measurable_coe (measurableSet_singleton b)), smul_eq_mul]
private theorem measure_eq_of_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ a : α, μ {a} = ν {a}) : μ = ν := by
  classical
  ext s _; let t : Finset α := (toFinite s).toFinset
  have hd : (t : Set α).PairwiseDisjoint (fun a ↦ ({a} : Set α)) := fun _ _ _ _ ↦
    disjoint_singleton.mpr
  rw [show s = ⋃ a ∈ t, ({a} : Set α) by ext x; simp [t], measure_biUnion_finset hd
    fun _ _ ↦ measurableSet_singleton _, measure_biUnion_finset hd
    fun _ _ ↦ measurableSet_singleton _]; exact Finset.sum_congr rfl fun a _ ↦ h a

private noncomputable def witPU (u : Bool) : ℝ := if u then 3 / 4 else 1 / 4
private noncomputable def witPXU (u x : Bool) : ℝ :=
  if u then (if x then 4 / 5 else 1 / 5) else (if x then 1 / 5 else 4 / 5)
private noncomputable def witPZX (a z : Bool) : ℝ := if a == z then 2 / 3 else 1 / 3
private noncomputable def witPY (u z y : Bool) : ℝ := match u, z with
  | true, true => if y then 1 else 0 | false, false => if y then 0 else 1 | _, _ => 1 / 2
private noncomputable def witPMF (p : (Bool × Bool) × (Bool × Bool)) : ℝ :=
  witPU p.1.1 * witPXU p.1.1 p.1.2 * (if p.2.1 then 2 / 3 else 1 / 3) * (1 / 2)
private noncomputable def witMeasure : Measure ((Bool × Bool) × (Bool × Bool)) :=
  discretePMFMeasure witPMF
private noncomputable def witPriorU : Measure Bool := discretePMFMeasure witPU
private noncomputable def witKernelX : Kernel Bool Bool := discreteMarkovKernel witPXU
private noncomputable def witKernelZ : Kernel Bool Bool := discreteMarkovKernel witPZX
private noncomputable def witKernelY : Kernel (Bool × Bool) Bool :=
  discreteMarkovKernel fun uz y ↦ witPY uz.1 uz.2 y

private lemma witPMF_nonneg (p : (Bool × Bool) × (Bool × Bool)) : 0 ≤ witPMF p := by
  rcases p with ⟨⟨_ | _, _ | _⟩, ⟨_ | _, _ | _⟩⟩ <;> norm_num [witPMF, witPU, witPXU]
private lemma witPMF_sum : ∑ p : (Bool × Bool) × (Bool × Bool), witPMF p = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, witPMF, witPU, witPXU]; norm_num
private lemma witMeasure_isProb : IsProbabilityMeasure witMeasure :=
  isProbabilityMeasure_discretePMFMeasure witPMF_nonneg witPMF_sum
private lemma wit_nn : (∀ u, 0 ≤ witPU u) ∧ (∀ u x, 0 ≤ witPXU u x) ∧
    (∀ a z, 0 ≤ witPZX a z) ∧ (∀ u z y, 0 ≤ witPY u z y) :=
  ⟨fun u ↦ by cases u <;> norm_num [witPU], fun u x ↦ by
    cases u <;> cases x <;> norm_num [witPXU], fun a z ↦ by
    cases a <;> cases z <;> norm_num [witPZX], fun u z y ↦ by
    cases u <;> cases z <;> cases y <;> norm_num [witPY]⟩
private lemma wit_kern_insts : IsProbabilityMeasure witPriorU ∧ IsMarkovKernel witKernelX ∧
    IsMarkovKernel witKernelZ ∧ IsMarkovKernel witKernelY :=
  ⟨isProbabilityMeasure_discretePMFMeasure wit_nn.1 (by simp [witPU]; norm_num),
    isMarkovKernel_discreteMarkovKernel wit_nn.2.1 fun u ↦ by
      cases u <;> simp [witPXU] <;> norm_num,
    isMarkovKernel_discreteMarkovKernel wit_nn.2.2.1 fun a ↦ by
      cases a <;> simp [witPZX] <;> norm_num,
    isMarkovKernel_discreteMarkovKernel (fun uz y ↦ wit_nn.2.2.2 uz.1 uz.2 y) fun p ↦ by
      rcases p with ⟨_ | _, _ | _⟩ <;> simp [witPY]⟩
private lemma witMeasure_real_set (s : Set ((Bool × Bool) × (Bool × Bool))) :
    witMeasure.real s = ∑ p : (Bool × Bool) × (Bool × Bool), s.indicator witPMF p := by
  classical
  rw [Measure.real, witMeasure, discretePMFMeasure_def, measure_finset_sum_apply]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by rw [Set.indicator_apply]; split_ifs <;> simp)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ s <;> simp [hp, ENNReal.toReal_ofReal (witPMF_nonneg p)]

/-- **Joint non-vacuity witness** on a 16-point product space instantiating $G$/$H$ equivalence,
`IsBayesianInverse`, front-door identification, $G$-adjustment, and positive principal strata. -/
theorem exists_frontdoor_mediation_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X U Z Yobs : Ω → Bool) (Y_H : Bool → Ω → Bool), Yobs = realizedOutcome X Y_H ∧
      (∀ a, probObsX X a μ ≠ 0) ∧ (∀ x z, μ.real {ω | X ω = x ∧ Z ω = z} ≠ 0) ∧
      (∀ u, μ.real {ω | X ω = true ∧ U ω = u} ≠ 0) ∧
      probYx Y_H μ = frontdoorProb μ X Z Yobs true ∧
      probYxp Y_H μ = frontdoorProb μ X Z Yobs false ∧ probYx Y_H μ - probYxp Y_H μ = 1 / 6 ∧
      ∑ u : Bool, condEventProb {ω | Yobs ω = true} {ω | X ω = true ∧ U ω = u} μ *
        μ.real {ω | U ω = u} = frontdoorProb μ X Z Yobs true ∧ 0 < probImmunity Y_H μ ∧
      0 < probBenefit Y_H μ ∧ 0 < probHarm Y_H μ ∧ 0 < probDoom Y_H μ := by
  classical
  let Ω := (Bool × Bool) × (Bool × Bool)
  have := witMeasure_isProb; have ⟨_, _, _, _⟩ := wit_kern_insts
  have hLiftM : IsMarkovKernel (liftOutcomeKernel witKernelY) := by
    rw [liftOutcomeKernel_def]; infer_instance
  let U : Ω → Bool := fun ω ↦ ω.1.1; let X : Ω → Bool := fun ω ↦ ω.1.2
  let Zp : Bool → Ω → Bool := fun a ω ↦ if a then ω.2.1 else !ω.2.1
  let Z : Ω → Bool := fun ω ↦ Zp (X ω) ω
  let Y_H : Bool → Ω → Bool := fun a ω ↦ if Zp a ω then (U ω || ω.2.2) else (U ω && ω.2.2)
  let Yobs : Ω → Bool := realizedOutcome X Y_H
  have hJ_sing u x z y : (((witPriorU ⊗ₘ witKernelX) ⊗ₘ witKernelZ.prodMkLeft Bool) ⊗ₘ
      liftOutcomeKernel witKernelY) {(((u, x), z), y)} =
      witPriorU {u} * witKernelX u {x} * witKernelZ x {z} * witKernelY (u, z) {y} := by
    rw [compProd_singleton, compProd_singleton, compProd_singleton,
      Kernel.prodMkLeft_apply, liftOutcomeKernel_apply]
  have hJoint : witMeasure.map (fun ω ↦ (((U ω, X ω), Z ω), Yobs ω)) =
      ((witPriorU ⊗ₘ witKernelX) ⊗ₘ witKernelZ.prodMkLeft Bool) ⊗ₘ
        liftOutcomeKernel witKernelY := by
    refine measure_eq_of_singleton_eq fun (((u, x), z), y) ↦ ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), ← Measure.real,
      witMeasure_real_set, hJ_sing]
    simp_rw [ENNReal.toReal_mul, Fintype.sum_prod_type, Fintype.sum_bool, Set.indicator_apply,
      mem_preimage, mem_singleton_iff, witPriorU, witKernelX, witKernelZ, witKernelY,
      discreteMarkovKernel_apply, discretePMFMeasure_singleton]
    cases u <;> cases x <;> cases z <;> cases y <;> simp [Ω, U, X, Z, Zp, Yobs, Y_H,
      realizedOutcome_apply, witPMF, witPU, witPXU, witPZX, witPY, ENNReal.toReal_ofReal'] <;>
      norm_num
  have hInterv a :
      witMeasure.map (Y_H a) = latentFrontdoorLaw witPriorU witKernelZ witKernelY a :=
    measure_eq_of_singleton_eq fun y ↦ by
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), ← Measure.real,
        witMeasure_real_set, latentFrontdoorLaw_apply _ _ _ _ (measurableSet_singleton y)]
      simp_rw [lintegral_fintype]
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (measure_ne_top _ _)]
      simp_rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top
        (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_mul, Fintype.sum_prod_type,
        Fintype.sum_bool, Set.indicator_apply, mem_preimage, mem_singleton_iff, witPriorU,
        witKernelZ, witKernelY, discreteMarkovKernel_apply, discretePMFMeasure_singleton]
      cases a <;> cases y <;> simp [Ω, U, Zp, Y_H, witPMF, witPU, witPXU, witPZX, witPY,
        ENNReal.toReal_ofReal'] <;> norm_num
  have hpt : ∀ p : Ω, 0 < witMeasure.real {p} := fun ⟨⟨u, x⟩, ⟨zc, _⟩⟩ ↦ by
    rw [Measure.real, witMeasure, discretePMFMeasure_singleton,
      ENNReal.toReal_ofReal (witPMF_nonneg _)]
    cases u <;> cases x <;> cases zc <;> norm_num [witPMF, witPU, witPXU]
  have hpos S p (hp : p ∈ S) : 0 < witMeasure.real S :=
    lt_of_lt_of_le (hpt p) (measureReal_mono (singleton_subset_iff.mpr hp))
  have hPosX a : probObsX X a witMeasure ≠ 0 :=
    probObsX_def X a witMeasure ▸ (hpos _ ((true, a), (true, true)) rfl).ne'
  have hPosXZ x z : witMeasure.real {ω | X ω = x ∧ Z ω = z} ≠ 0 :=
    (hpos _ ((true, x), (if x then z else !z, true))
      (by cases x <;> cases z <;> exact ⟨rfl, rfl⟩)).ne'
  have hPosXU u : witMeasure.real {ω | X ω = true ∧ U ω = u} ≠ 0 :=
    (hpos {ω | X ω = true ∧ U ω = u} ((u, true), (true, true)) ⟨rfl, rfl⟩).ne'
  have hFD a : witMeasure.real {ω | Y_H a ω = true} = frontdoorProb witMeasure X Z Yobs a :=
    q_interventional_eq_frontdoorProb Y_H Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete Measurable.of_discrete (fun _ ↦ Measurable.of_discrete)
      (isBayesianInverse_posterior witPriorU witKernelX) hJoint a (hInterv a) (hPosX a)
      fun xdot z _ _ ↦ hPosXZ xdot z
  have hTE : probYx Y_H witMeasure - probYxp Y_H witMeasure = 1 / 6 := by
    rw [probYx_def, probYxp_def, witMeasure_real_set, witMeasure_real_set]
    simp [Fintype.sum_prod_type, Set.indicator_apply, Ω, U, Zp, Y_H, witPMF, witPU, witPXU]
    norm_num
  obtain ⟨pX, pUX, hpX_nn, hpX_sum, hpUX_nn, hpUX_sum, _, hGF, _⟩ :=
    exists_gFactorization_of_hFactorization witPU witPXU witPZX witPY wit_nn.1
      (by simp [witPU]; norm_num) wit_nn.2.1 fun u ↦ by cases u <;> simp [witPXU] <;> norm_num
  have hG_eq x u z y : witMeasure.real {ω | X ω = x ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = y} =
      gFactorizedProb pX pUX witPZX witPY x u z y := by
    rw [Measure.real, show {ω | X ω = x ∧ U ω = u ∧ Z ω = z ∧ Yobs ω = y} = (fun ω : Ω ↦
        (((U ω, X ω), Z ω), Yobs ω)) ⁻¹' {(((u, x), z), y)} by
        ext ω; simp [and_left_comm, and_assoc],
      ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hJoint,
      hJ_sing u x z y, hGF x u z y, hFactorizedProb_apply]
    simp [witPriorU, witKernelX, witKernelZ, witKernelY, ENNReal.toReal_ofReal (wit_nn.1 u),
      ENNReal.toReal_ofReal (wit_nn.2.1 u x), ENNReal.toReal_ofReal (wit_nn.2.2.1 x z),
      ENNReal.toReal_ofReal (wit_nn.2.2.2 u z y)]
  refine ⟨Ω, inferInstance, witMeasure, witMeasure_isProb, X, U, Z, Yobs, Y_H, rfl, hPosX, hPosXZ,
    hPosXU, by rw [probYx_def, hFD true], by rw [probYxp_def, hFD false], hTE, ?_, ?_, ?_, ?_, ?_⟩
  · exact gAdjustment_eq_frontdoorProb Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete Measurable.of_discrete hpX_nn hpX_sum hpUX_nn hpUX_sum
      (fun x ↦ by cases x <;> simp [witPZX] <;> norm_num) (fun u z ↦ by
        rcases u with _ | _ <;> rcases z with _ | _ <;> simp [witPY])
      hG_eq true (hPosX true) (fun u _ ↦ hPosXU u) fun xdot z _ _ ↦ hPosXZ xdot z
  · rw [probImmunity_def]; exact hpos _ ((true, true), (true, true)) (by simp [Ω, U, Zp, Y_H])
  · rw [probBenefit_def]; exact hpos _ ((false, true), (true, true)) (by simp [Ω, U, Zp, Y_H])
  · rw [probHarm_def]; exact hpos _ ((false, true), (false, true)) (by simp [Ω, U, Zp, Y_H])
  · rw [probDoom_def]; exact hpos _ ((false, true), (true, false)) (by simp [Ω, U, Zp, Y_H])
end NonVacuityWitness
end
end Papers.arxiv_2309_11942
