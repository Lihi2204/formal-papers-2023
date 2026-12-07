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

public import Papers.arxiv_2309_11942.Defs
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Sensitivity Analysis of Immunity Under Unmeasured Confounding

Formalizes Section 4 of Jose M. Peña, *On the Probability of Immunity* (`arXiv:2309.11942v2`,
`main.tex:342-445`), under standard Lean axioms. Both discrete categorical confounders (`saMinY`,
`saMaxY`) and general measurable or continuous confounders (`saCondProbU`, `saEssMinY`,
`saEssMaxY`) are formalized, using marginal conditional unconfoundedness $X \perp Y_a \mid U$
(`CondIndepFun`).

## Main declarations

- `Papers.arxiv_2309_11942.probYx_eq_condProb_Y_mul_add`,
  `Papers.arxiv_2309_11942.probYx_eq_probJoint_add_condProb`,
  `Papers.arxiv_2309_11942.probYx_eq_condProb_mul_add` (and `probYxp_*` counterparts):
  counterfactual and conditional decompositions under consistency.
- `Papers.arxiv_2309_11942.condIndepFun_of_isUnconfounded`,
  `Papers.arxiv_2309_11942.condEventProb_Y_eq_condEventProb_U_of_condIndepFun`,
  `Papers.arxiv_2309_11942.condEventProb_Y_eq_condEventProb_Yobs_of_condIndepFun`,
  `Papers.arxiv_2309_11942.saMinY_le_condProb_Y_of_condIndepFun`,
  `Papers.arxiv_2309_11942.condProb_Y_le_saMaxY_of_condIndepFun`,
  `Papers.arxiv_2309_11942.saImmunity_bounds_of_condIndepFun`: marginal conditional
  unconfoundedness $X \perp Y_a \mid U$ and discrete sensitivity bounds.
- `Papers.arxiv_2309_11942.saMaxY`, `Papers.arxiv_2309_11942.saMinY`,
  `Papers.arxiv_2309_11942.saMinY_le_condProb_le_saMaxY`,
  `Papers.arxiv_2309_11942.saCondProbU`, `Papers.arxiv_2309_11942.saEssMaxY`,
  `Papers.arxiv_2309_11942.saEssMinY`,
  `Papers.arxiv_2309_11942.saEssMinY_le_condProb_le_saEssMaxY`,
  `Papers.arxiv_2309_11942.saEssMinY_le_condProb_Y_of_condIndepFun`,
  `Papers.arxiv_2309_11942.condProb_Y_le_saEssMaxY_of_condIndepFun`,
  `Papers.arxiv_2309_11942.saImmunity_ess_bounds_of_condIndepFun`,
  `Papers.arxiv_2309_11942.saEssMinY_eq_saMinY`, `Papers.arxiv_2309_11942.saEssMaxY_eq_saMaxY`:
  discrete and general measurable-space (continuous-confounder) sensitivity parameters, possible
  regions, and finite-discrete equivalence bridges.
- `Papers.arxiv_2309_11942.saImmunityLower`, `Papers.arxiv_2309_11942.saImmunityUpper`,
  `Papers.arxiv_2309_11942.saImmunityLower_le_probImmunity`,
  `Papers.arxiv_2309_11942.probImmunity_le_saImmunityUpper`: sensitivity bounds on
  $p(\text{immunity})$.
- `Papers.arxiv_2309_11942.saImmunityLower_pos_iff`,
  `Papers.arxiv_2309_11942.saImmunityLower_pos_iff_condProb`,
  `Papers.arxiv_2309_11942.saImmunityUpper_lt_probObsY_iff`,
  `Papers.arxiv_2309_11942.saImmunityUpper_lt_probObsY_iff_condProb`,
  `Papers.arxiv_2309_11942.saImmunityUpper_lt_probObsY_iff_possibleRegion`,
  `Papers.arxiv_2309_11942.exists_saImmunityUpper_lt_probObsY_iff`: sharp informative-region
  characterizations.
- `Papers.arxiv_2309_11942.sensitivity_nonvacuity_witness`,
  `Papers.arxiv_2309_11942.refute_lower_informative_region_boundary`,
  `Papers.arxiv_2309_11942.refute_upper_informative_eq_possible_region`,
  `Papers.arxiv_2309_11942.refute_upper_always_informative`: discrete non-vacuity witness and
  standard-Lean-axioms counterexamples (see `Examples.lean` for
  `sensitivity_continuous_confounder_witness`).

## Source correspondence

Source: `main.tex` (`arXiv:2309.11942v2`, Section 4, `main.tex:342-445`).

- Marginal conditional unconfoundedness, continuous-confounder generalization, and sensitivity
  parameters (`main.tex:357` footnote, `main.tex:361-385`):
  `condEventProb_Y_eq_condEventProb_Yobs_of_condIndepFun`, `saMaxY`, `saMinY`, `saEssMaxY`,
  `saEssMinY`, `probYx_sa_bounds`, `probYxp_sa_bounds`.
- Sensitivity bounds on $p(\text{immunity})$ (Eq. (12), `main.tex:388-405`):
  `saImmunityLower`, `saImmunityUpper`, `saImmunityLower_le_probImmunity`,
  `probImmunity_le_saImmunityUpper`, `saImmunity_bounds_of_condIndepFun`,
  `saImmunity_ess_bounds_of_condIndepFun`.
- Possible regions (Eq. (13), `main.tex:409`): `saMinY_le_condProb_le_saMaxY`,
  `saEssMinY_le_condProb_le_saEssMaxY`.
- Informative regions (`main.tex:413-438`): `saImmunityLower_pos_iff`,
  `saImmunityLower_pos_iff_condProb`, `saImmunityUpper_lt_probObsY_iff`,
  `saImmunityUpper_lt_probObsY_iff_condProb`, `saImmunityUpper_lt_probObsY_iff_possibleRegion`,
  `exists_saImmunityUpper_lt_probObsY_iff`.

## Formalization Notes

Boundary and quantifier-scope discrepancies (`main.tex:427`, `main.tex:437`), refuted under standard
Lean axioms by `refute_lower_informative_region_boundary`,
`refute_upper_informative_eq_possible_region`, and `refute_upper_always_informative`, and repaired
by `saImmunityLower_pos_iff_condProb`, `saImmunityUpper_lt_probObsY_iff_condProb`, and
`exists_saImmunityUpper_lt_probObsY_iff`. See `README.md#formalization-notes`.
-/

open MeasureTheory Set ProbabilityTheory

namespace Papers.arxiv_2309_11942

public section

section CounterfactualDecomposition

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private theorem probJoint_le_probObsX (X Yobs : Ω → Bool) (a b : Bool) (μ : Measure Ω)
    [IsFiniteMeasure μ] : probJoint X Yobs a b μ ≤ probObsX X a μ := by
  rw [probJoint_def, probObsX_def]; exact measureReal_mono fun _ h ↦ h.1
private theorem condProb_mul_obsX (X Yobs : Ω → Bool) (b a : Bool) (μ : Measure Ω)
    [IsFiniteMeasure μ] : condProb Yobs X b a μ * probObsX X a μ = probJoint X Yobs a b μ := by
  by_cases ha : probObsX X a μ = 0
  · linarith [probJoint_le_probObsX X Yobs a b μ, probJoint_nonneg X Yobs a b μ,
      show condProb Yobs X b a μ * probObsX X a μ = 0 by rw [ha, mul_zero]]
  · exact condProb_mul_probObsX Yobs X b a μ ha
private theorem prob_eq_cf (X : Ω → Bool) (Y : Bool → Ω → Bool) (a : Bool) (μ : Measure Ω)
    [IsFiniteMeasure μ] (hX : Measurable X) (hYa : Measurable (Y a)) :
    μ.real {ω | Y a ω = true} = probJoint X (Y a) a true μ +
      condProb (Y a) X true (!a) μ * probObsX X (!a) μ := by
  rw [probJoint_def, condProb_mul_obsX, probJoint_def]
  have hu : {ω | Y a ω = true} =
      {ω | X ω = a ∧ Y a ω = true} ∪ {ω | X ω = !a ∧ Y a ω = true} := by
    ext ω; cases hXa : X ω <;> cases a <;> simp [hXa]
  have hd : Disjoint {ω | X ω = a ∧ Y a ω = true} {ω | X ω = !a ∧ Y a ω = true} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by have h := h1.1.symm.trans h2.1; cases a <;> simp at h
  rw [hu, measureReal_union hd
    ((hX (measurableSet_singleton (!a))).inter (hYa (measurableSet_singleton true)))]
private theorem joint_real (X : Ω → Bool) (Y : Bool → Ω → Bool) {Yobs : Ω → Bool} (a : Bool)
    (μ : Measure Ω) (hcons : Yobs = realizedOutcome X Y) :
    probJoint X Yobs a true μ = probJoint X (Y a) a true μ := by
  rw [probJoint_def, probJoint_def]
  exact congrArg μ.real
    (Set.ext fun _ ↦ and_congr_right fun h ↦ by rw [hcons, realizedOutcome_apply, h])

/-- Law of total probability for $p(y_x)$ under a finite measure and measurable $X, Y_x$:
$p(y_x) = p(y_x \mid x) p(x) + p(y_x \mid x') p(x')$. -/
theorem probYx_eq_condProb_Y_mul_add {X : Ω → Bool} {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hY₁ : Measurable (Y true)) : probYx Y μ =
      condProb (Y true) X true true μ * probObsX X true μ +
        condProb (Y true) X true false μ * probObsX X false μ := by
  rw [probYx_def, prob_eq_cf X Y true μ hX hY₁, Bool.not_true, ← condProb_mul_obsX]

/-- Decomposition of $p(y_x)$ under a finite measure, measurable $X, Y_x$, and counterfactual
consistency: $p(y_x) = p(x, y) + p(y_x \mid x') p(x')$. -/
theorem probYx_eq_probJoint_add_condProb {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hY₁ : Measurable (Y true))
    (hcons : Yobs = realizedOutcome X Y) : probYx Y μ =
      probJoint X Yobs true true μ + condProb (Y true) X true false μ * probObsX X false μ := by
  rw [probYx_def, prob_eq_cf X Y true μ hX hY₁, joint_real X Y true μ hcons, Bool.not_true]

/-- Conditional decomposition of $p(y_x)$ under a finite measure, measurable $X, Y_x$, and
counterfactual consistency: $p(y_x) = p(y \mid x) p(x) + p(y_x \mid x') p(x')$. -/
theorem probYx_eq_condProb_mul_add {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hY₁ : Measurable (Y true))
    (hcons : Yobs = realizedOutcome X Y) : probYx Y μ = condProb Yobs X true true μ *
      probObsX X true μ + condProb (Y true) X true false μ * probObsX X false μ := by
  rw [probYx_eq_probJoint_add_condProb hX hY₁ hcons, ← condProb_mul_obsX]

/-- First decomposition $p(y_{x'}) = p(y_{x'} \mid x') p(x') + p(y_{x'} \mid x) p(x)$. -/
theorem probYxp_eq_condProb_Y_mul_add {X : Ω → Bool} {Y : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hY₀ : Measurable (Y false)) : probYxp Y μ =
      condProb (Y false) X true false μ * probObsX X false μ +
        condProb (Y false) X true true μ * probObsX X true μ := by
  rw [probYxp_def, prob_eq_cf X Y false μ hX hY₀, Bool.not_false, ← condProb_mul_obsX]

/-- Decomposition $p(y_{x'}) = p(x', y) + p(y_{x'} \mid x) p(x)$. -/
theorem probYxp_eq_probJoint_add_condProb {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hY₀ : Measurable (Y false))
    (hcons : Yobs = realizedOutcome X Y) : probYxp Y μ =
      probJoint X Yobs false true μ + condProb (Y false) X true true μ * probObsX X true μ := by
  rw [probYxp_def, prob_eq_cf X Y false μ hX hY₀, joint_real X Y false μ hcons, Bool.not_false]

/-- Conditional decomposition $p(y_{x'}) = p(y \mid x') p(x') + p(y_{x'} \mid x) p(x)$. -/
theorem probYxp_eq_condProb_mul_add {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hY₀ : Measurable (Y false))
    (hcons : Yobs = realizedOutcome X Y) : probYxp Y μ = condProb Yobs X true false μ *
      probObsX X false μ + condProb (Y false) X true true μ * probObsX X true μ := by
  rw [probYxp_eq_probJoint_add_condProb hX hY₀ hcons, ← condProb_mul_obsX]

private theorem condEventProb_eq_of_condIndep_stratum {𝒰 : Type*} [MeasurableSpace 𝒰]
    [MeasurableSingletonClass 𝒰] {U : Ω → 𝒰} {μ : Measure Ω} [IsFiniteMeasure μ] (u : 𝒰)
    (hU : Measurable U) {tF tH : Set Ω} (htF : MeasurableSet tF) (htH : MeasurableSet tH)
    (hCI : μ[(tF ∩ tH).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap U inferInstance] =ᵐ[μ]
      μ[tF.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap U inferInstance] *
        μ[tH.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap U inferInstance])
    (hpos : μ.real (tF ∩ {ω | U ω = u}) ≠ 0) :
    condEventProb tH (tF ∩ {ω | U ω = u}) μ = condEventProb tH {ω | U ω = u} μ := by
  let sG : Set Ω := {ω | U ω = u}
  have hsG_mG : MeasurableSet[MeasurableSpace.comap U inferInstance] sG :=
    ⟨{u}, measurableSet_singleton u, rfl⟩
  have hsG_mΩ : MeasurableSet sG := hU.comap_le _ hsG_mG
  have hsG_pos : μ.real sG ≠ 0 := fun h0 ↦ hpos <| le_antisymm
    (h0 ▸ measureReal_mono Set.inter_subset_right) measureReal_nonneg
  obtain ⟨gF, _, hgF⟩ := (stronglyMeasurable_condExp : StronglyMeasurable[MeasurableSpace.comap U
    inferInstance] (μ[tF.indicator (fun _ ↦ (1 : ℝ)) | _])).exists_eq_measurable_comp
  obtain ⟨gH, _, hgH⟩ := (stronglyMeasurable_condExp : StronglyMeasurable[MeasurableSpace.comap U
    inferInstance] (μ[tH.indicator (fun _ ↦ (1 : ℝ)) | _])).exists_eq_measurable_comp
  have setInt (S : Set Ω) (hS : MeasurableSet S) :
      ∫ ω in sG, μ[S.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap U inferInstance] ω ∂μ =
        μ.real (S ∩ sG) := by
    rw [setIntegral_condExp hU.comap_le (Integrable.indicator (μ := μ) (integrable_const 1) hS)
      hsG_mG, setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have fval (S : Set Ω) (hS : MeasurableSet S) (g : 𝒰 → ℝ)
      (hg : μ[S.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap U inferInstance] = g ∘ U) :
      g u = μ.real (S ∩ sG) / μ.real sG := by
    have h1 := setInt S hS
    rw [setIntegral_congr_fun hsG_mΩ fun _ (hω : U _ = u) ↦ by rw [hg, Function.comp_apply, hω],
      setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact eq_div_of_mul_eq hsG_pos h1
  have hprod : μ.real ((tF ∩ tH) ∩ sG) = μ.real sG * (gF u * gH u) := by
    rw [← setInt (tF ∩ tH) (htF.inter htH), setIntegral_congr_ae hsG_mΩ
        (hCI.mono fun _ hω _ ↦ hω), setIntegral_congr_fun (g := fun _ ↦ gF u * gH u) hsG_mΩ
        fun _ (hω : U _ = u) ↦ by simp only [Pi.mul_apply, hgF, hgH, Function.comp_apply, hω],
      setIntegral_const, smul_eq_mul]
  rw [fval tF htF gF hgF, fval tH htH gH hgH] at hprod; dsimp only [sG] at hsG_pos hprod
  rw [condEventProb_def, condEventProb_def, show tH ∩ (tF ∩ {ω | U ω = u}) =
    tF ∩ tH ∩ {ω | U ω = u} by ext; simp [and_left_comm, and_assoc], hprod]; field_simp

/-- Joint conditional unconfoundedness `(Y false, Y true) ⊥ X | U` implies marginal conditional
unconfoundedness $X \perp Y_a \mid U$ for each arm `a : Bool`. -/
theorem condIndepFun_of_isUnconfounded {𝒰 : Type*} [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    {X : Ω → Bool} {Y : Bool → Ω → Bool} {U : Ω → 𝒰} {μ : Measure Ω} [IsFiniteMeasure μ]
    (a : Bool) (hU : Measurable U)
    (hUnc : IsUnconfounded X (Y false) (Y true) (MeasurableSpace.comap U inferInstance)
      hU.comap_le μ) :
    X ⟂ᵢ[U, hU; μ] Y a := by
  rw [condIndepFun_iff_condIndep]
  refine condIndep_of_condIndep_of_le_right (isUnconfounded_iff.mp hUnc) ?_
  have hfac : Y a = (fun p : Bool × Bool ↦ if a then p.2 else p.1) ∘
      (fun ω ↦ (Y false ω, Y true ω)) := by
    ext ω; cases a <;> rfl
  rw [hfac, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le

/-- Under marginal conditional unconfoundedness $X \perp Y_a \mid U$, conditioning $Y_a = y$ on
$(X = b, U = u)$ reduces to conditioning on $U = u$ alone. -/
theorem condEventProb_Y_eq_condEventProb_U_of_condIndepFun {𝒰 : Type*} [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {U : Ω → 𝒰} {μ : Measure Ω} [IsFiniteMeasure μ] (a b : Bool) (u : 𝒰) (hX : Measurable X)
    (hYa : Measurable (Y a)) (hU : Measurable U) (hCI : X ⟂ᵢ[U, hU; μ] Y a)
    (hpos : μ.real {ω | X ω = b ∧ U ω = u} ≠ 0) :
    condEventProb {ω | Y a ω = true} {ω | X ω = b ∧ U ω = u} μ =
      condEventProb {ω | Y a ω = true} {ω | U ω = u} μ :=
  condEventProb_eq_of_condIndep_stratum u hU (hX (measurableSet_singleton b))
    (hYa (measurableSet_singleton true))
    ((condIndepFun_iff _ hU.comap_le X (Y a) hX hYa μ).mp hCI _ _
      ⟨{b}, measurableSet_singleton b, rfl⟩ ⟨{true}, measurableSet_singleton true, rfl⟩) hpos

/-- Under joint conditional unconfoundedness `(Y₀, Y₁) ⊥ X | U`, conditioning $Y_a = y$ on
$(X = b, U = u)$ reduces to conditioning on $U = u$ alone. -/
theorem condEventProb_Y_eq_condEventProb_U_of_isUnconfounded {𝒰 : Type*} [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {U : Ω → 𝒰} {μ : Measure Ω} [IsFiniteMeasure μ] (a b : Bool) (u : 𝒰) (hX : Measurable X)
    (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true)) (hU : Measurable U)
    (hUnc : IsUnconfounded X (Y false) (Y true) (MeasurableSpace.comap U inferInstance)
      hU.comap_le μ) (hpos : μ.real {ω | X ω = b ∧ U ω = u} ≠ 0) :
    condEventProb {ω | Y a ω = true} {ω | X ω = b ∧ U ω = u} μ =
      condEventProb {ω | Y a ω = true} {ω | U ω = u} μ :=
  condEventProb_Y_eq_condEventProb_U_of_condIndepFun a b u hX (by cases a <;> assumption) hU
    (condIndepFun_of_isUnconfounded a hU hUnc) hpos

/-- Under marginal conditional unconfoundedness $X \perp Y_a \mid U$, counterfactual consistency,
and positivity of strata $(X = b, U = u)$ and $(X = a, U = u)$,
$p(Y_a = y \mid X = b, U = u) = p(Y = y \mid X = a, U = u)$. -/
theorem condEventProb_Y_eq_condEventProb_Yobs_of_condIndepFun {𝒰 : Type*} [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} {U : Ω → 𝒰} {μ : Measure Ω} [IsFiniteMeasure μ] (a b : Bool) (u : 𝒰)
    (hX : Measurable X) (hYa : Measurable (Y a)) (hU : Measurable U)
    (hcons : Yobs = realizedOutcome X Y) (hCI : X ⟂ᵢ[U, hU; μ] Y a)
    (hb : μ.real {ω | X ω = b ∧ U ω = u} ≠ 0) (ha : μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) :
    condEventProb {ω | Y a ω = true} {ω | X ω = b ∧ U ω = u} μ =
      condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ := by
  rw [condEventProb_Y_eq_condEventProb_U_of_condIndepFun a b u hX hYa hU hCI hb,
    ← condEventProb_Y_eq_condEventProb_U_of_condIndepFun a a u hX hYa hU hCI ha,
    condEventProb_def, condEventProb_def]
  exact congrArg (fun S ↦ μ.real S / _) (Set.ext fun _ ↦ and_congr_left fun h ↦ by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcons, realizedOutcome_apply, h.1])

/-- Under joint conditional unconfoundedness `(Y₀, Y₁) ⊥ X | U`, counterfactual consistency, and
positivity of strata $(X = b, U = u)$ and $(X = a, U = u)$,
$p(Y_a = y \mid X = b, U = u) = p(Y = y \mid X = a, U = u)$. -/
theorem condEventProb_Y_eq_condEventProb_Yobs_of_isUnconfounded {𝒰 : Type*} [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} {U : Ω → 𝒰} {μ : Measure Ω} [IsFiniteMeasure μ] (a b : Bool) (u : 𝒰)
    (hX : Measurable X) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hU : Measurable U) (hcons : Yobs = realizedOutcome X Y) (hUnc : IsUnconfounded X (Y false)
      (Y true) (MeasurableSpace.comap U inferInstance) hU.comap_le μ)
    (hb : μ.real {ω | X ω = b ∧ U ω = u} ≠ 0) (ha : μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) :
    condEventProb {ω | Y a ω = true} {ω | X ω = b ∧ U ω = u} μ =
      condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ :=
  condEventProb_Y_eq_condEventProb_Yobs_of_condIndepFun a b u hX (by cases a <;> assumption) hU
    hcons (condIndepFun_of_isUnconfounded a hU hUnc) hb ha

/-- Upper sensitivity parameter $M_a = \sup_u p(y \mid a, u)$, taking the supremum over
confounder values $u$ with $p(X = a, U = u) > 0$. -/
noncomputable def saMaxY {𝒰 : Type*} (X Yobs : Ω → Bool) (U : Ω → 𝒰) (a : Bool)
    (μ : Measure Ω) : ℝ :=
  sSup {r | ∃ u : 𝒰, 0 < μ.real {ω | X ω = a ∧ U ω = u} ∧
    r = condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ}

/-- Definitional equality for `saMaxY`. -/
theorem saMaxY_def {𝒰 : Type*} (X Yobs : Ω → Bool) (U : Ω → 𝒰) (a : Bool) (μ : Measure Ω) :
    saMaxY X Yobs U a μ = sSup {r | ∃ u : 𝒰, 0 < μ.real {ω | X ω = a ∧ U ω = u} ∧
      r = condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ} := by simp only [saMaxY]

/-- Lower sensitivity parameter $m_a = \inf_u p(y \mid a, u)$, taking the infimum over
confounder values $u$ with $p(X = a, U = u) > 0$. -/
noncomputable def saMinY {𝒰 : Type*} (X Yobs : Ω → Bool) (U : Ω → 𝒰) (a : Bool)
    (μ : Measure Ω) : ℝ :=
  sInf {r | ∃ u : 𝒰, 0 < μ.real {ω | X ω = a ∧ U ω = u} ∧
    r = condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ}

/-- Definitional equality for `saMinY`. -/
theorem saMinY_def {𝒰 : Type*} (X Yobs : Ω → Bool) (U : Ω → 𝒰) (a : Bool) (μ : Measure Ω) :
    saMinY X Yobs U a μ = sInf {r | ∃ u : 𝒰, 0 < μ.real {ω | X ω = a ∧ U ω = u} ∧
      r = condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ} := by simp only [saMinY]

/-- Nonnegativity `0 ≤ saMinY X Yobs U a μ`. -/
theorem saMinY_nonneg {𝒰 : Type*} (X Yobs : Ω → Bool) (U : Ω → 𝒰) (a : Bool) (μ : Measure Ω) :
    0 ≤ saMinY X Yobs U a μ := by
  rw [saMinY_def]; exact Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ condEventProb_nonneg _ _ μ

/-- Upper bound `saMaxY X Yobs U a μ ≤ 1` under a finite measure. -/
theorem saMaxY_le_one {𝒰 : Type*} (X Yobs : Ω → Bool) (U : Ω → 𝒰) (a : Bool) (μ : Measure Ω)
    [IsFiniteMeasure μ] : saMaxY X Yobs U a μ ≤ 1 := by
  rw [saMaxY_def]
  exact Real.sSup_le (fun _ ⟨_, _, hr⟩ ↦ hr ▸ condEventProb_le_one _ _ μ) zero_le_one

private theorem measureReal_eq_sum_U {𝒰 : Type*} [Fintype 𝒰] [MeasurableSpace 𝒰]
    [MeasurableSingletonClass 𝒰] (U : Ω → 𝒰) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hU : Measurable U) (S : Set Ω) (hS : MeasurableSet S) :
    μ.real S = ∑ u : 𝒰, μ.real (S ∩ {ω | U ω = u}) := by
  have hd : (↑(Finset.univ : Finset 𝒰) : Set 𝒰).PairwiseDisjoint (fun u ↦ S ∩ {ω | U ω = u}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  conv_lhs => rw [show S = ⋃ u ∈ (Finset.univ : Finset 𝒰), (S ∩ {ω | U ω = u}) by ext; simp,
    measureReal_def, measure_biUnion_finset hd
      fun u _ ↦ hS.inter (hU (measurableSet_singleton u)),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  rfl

private theorem saMinY_mul_le_probJoint_le_saMaxY_mul {𝒰 : Type*} [Finite 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X Yobs Y' : Ω → Bool} {U : Ω → 𝒰}
    (a b : Bool) {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hY' : Measurable Y')
    (hU : Measurable U) (hce : ∀ u : 𝒰, μ.real {ω | X ω = b ∧ U ω = u} ≠ 0 →
      0 < μ.real {ω | X ω = a ∧ U ω = u} ∧ condEventProb {ω | Y' ω = true}
        {ω | X ω = b ∧ U ω = u} μ = condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ) :
    saMinY X Yobs U a μ * probObsX X b μ ≤ probJoint X Y' b true μ ∧
      probJoint X Y' b true μ ≤ saMaxY X Yobs U a μ * probObsX X b μ := by
  have := Fintype.ofFinite 𝒰
  rw [probObsX_def, probJoint_def,
    measureReal_eq_sum_U U μ hU {ω | X ω = b} (hX (measurableSet_singleton b)),
    measureReal_eq_sum_U U μ hU {ω | X ω = b ∧ Y' ω = true}
      ((hX (measurableSet_singleton b)).inter (hY' (measurableSet_singleton true))),
    Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun u _ ↦ ?_, Finset.sum_le_sum fun u _ ↦ ?_⟩ <;>
  · rw [congrArg μ.real (by ext; simp [and_left_comm, and_assoc] :
        {ω | X ω = b ∧ Y' ω = true} ∩ {ω | U ω = u} =
          {ω | Y' ω = true} ∩ {ω | X ω = b ∧ U ω = u})]
    by_cases h0 : μ.real {ω | X ω = b ∧ U ω = u} = 0
    · simp [show ({ω | X ω = b} ∩ {ω | U ω = u}) = {ω | X ω = b ∧ U ω = u} from rfl, h0,
        le_antisymm (h0 ▸ measureReal_mono Set.inter_subset_right) measureReal_nonneg]
    · obtain ⟨hua, heq⟩ := hce u h0
      rw [show ({ω | X ω = b} ∩ {ω | U ω = u}) = {ω | X ω = b ∧ U ω = u} from rfl,
        (condEventProb_mul {ω | Y' ω = true} {ω | X ω = b ∧ U ω = u} μ h0).symm, heq]
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      first
      | (rw [saMinY_def]; exact csInf_le ⟨0, fun _ ⟨_, _, r⟩ ↦ r ▸ condEventProb_nonneg _ _ μ⟩
          ⟨u, hua, rfl⟩)
      | (rw [saMaxY_def]; exact le_csSup ⟨1, fun _ ⟨_, _, r⟩ ↦ r ▸ condEventProb_le_one _ _ μ⟩
          ⟨u, hua, rfl⟩)

private theorem saBounds_condProb_Y_of_condIndepFun {𝒰 : Type*} [StandardBorelSpace Ω] [Finite 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} {U : Ω → 𝒰} (a b : Bool) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : Measurable X) (hYa : Measurable (Y a)) (hU : Measurable U)
    (hcons : Yobs = realizedOutcome X Y) (hCI : X ⟂ᵢ[U, hU; μ] Y a) (hb : 0 < probObsX X b μ)
    (hpos : ∀ u : 𝒰, μ.real {ω | X ω = b ∧ U ω = u} ≠ 0 → μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) :
    saMinY X Yobs U a μ ≤ condProb (Y a) X true b μ ∧
      condProb (Y a) X true b μ ≤ saMaxY X Yobs U a μ := by
  have hbd := saMinY_mul_le_probJoint_le_saMaxY_mul (X := X) (Yobs := Yobs) (Y' := Y a) (U := U)
    a b hX hYa hU fun u hu ↦
      ⟨lt_of_le_of_ne measureReal_nonneg (Ne.symm (hpos u hu)),
        condEventProb_Y_eq_condEventProb_Yobs_of_condIndepFun a b u hX hYa hU hcons hCI hu
          (hpos u hu)⟩
  rw [condProb_def, le_div_iff₀ hb, div_le_iff₀ hb]; exact hbd

/-- Lower confounder bound under finite confounder alphabet, marginal conditional unconfoundedness
$X \perp Y_a \mid U$, counterfactual consistency, and stratum positivity:
$m_a \le p(Y_a = y \mid X = b)$. -/
theorem saMinY_le_condProb_Y_of_condIndepFun {𝒰 : Type*} [StandardBorelSpace Ω] [Finite 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} {U : Ω → 𝒰} (a b : Bool) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : Measurable X) (hYa : Measurable (Y a)) (hU : Measurable U)
    (hcons : Yobs = realizedOutcome X Y) (hCI : X ⟂ᵢ[U, hU; μ] Y a) (hb : 0 < probObsX X b μ)
    (hpos : ∀ u : 𝒰, μ.real {ω | X ω = b ∧ U ω = u} ≠ 0 → μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) :
    saMinY X Yobs U a μ ≤ condProb (Y a) X true b μ :=
  (saBounds_condProb_Y_of_condIndepFun a b hX hYa hU hcons hCI hb hpos).1

/-- Upper confounder bound under finite confounder alphabet, marginal conditional unconfoundedness
$X \perp Y_a \mid U$, counterfactual consistency, and stratum positivity:
$p(Y_a = y \mid X = b) \le M_a$. -/
theorem condProb_Y_le_saMaxY_of_condIndepFun {𝒰 : Type*} [StandardBorelSpace Ω] [Finite 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} {U : Ω → 𝒰} (a b : Bool) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : Measurable X) (hYa : Measurable (Y a)) (hU : Measurable U)
    (hcons : Yobs = realizedOutcome X Y) (hCI : X ⟂ᵢ[U, hU; μ] Y a) (hb : 0 < probObsX X b μ)
    (hpos : ∀ u : 𝒰, μ.real {ω | X ω = b ∧ U ω = u} ≠ 0 → μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) :
    condProb (Y a) X true b μ ≤ saMaxY X Yobs U a μ :=
  (saBounds_condProb_Y_of_condIndepFun a b hX hYa hU hcons hCI hb hpos).2

/-- Lower confounder bound under finite confounder alphabet, joint conditional unconfoundedness
`(Y₀, Y₁) ⊥ X | U`, counterfactual consistency, and stratum positivity:
$m_a \le p(Y_a = y \mid X = b)$. -/
theorem saMinY_le_condProb_Y_of_isUnconfounded {𝒰 : Type*} [StandardBorelSpace Ω] [Finite 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} {U : Ω → 𝒰} (a b : Bool) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : Measurable X) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hU : Measurable U) (hcons : Yobs = realizedOutcome X Y) (hUnc : IsUnconfounded X (Y false)
      (Y true) (MeasurableSpace.comap U inferInstance) hU.comap_le μ) (hb : 0 < probObsX X b μ)
    (hpos : ∀ u : 𝒰, μ.real {ω | X ω = b ∧ U ω = u} ≠ 0 → μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) :
    saMinY X Yobs U a μ ≤ condProb (Y a) X true b μ :=
  saMinY_le_condProb_Y_of_condIndepFun a b hX (by cases a <;> assumption) hU hcons
    (condIndepFun_of_isUnconfounded a hU hUnc) hb hpos

/-- Upper confounder bound under finite confounder alphabet, joint conditional unconfoundedness
`(Y₀, Y₁) ⊥ X | U`, counterfactual consistency, and stratum positivity:
$p(Y_a = y \mid X = b) \le M_a$. -/
theorem condProb_Y_le_saMaxY_of_isUnconfounded {𝒰 : Type*} [StandardBorelSpace Ω] [Finite 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} {U : Ω → 𝒰} (a b : Bool) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : Measurable X) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hU : Measurable U) (hcons : Yobs = realizedOutcome X Y) (hUnc : IsUnconfounded X (Y false)
      (Y true) (MeasurableSpace.comap U inferInstance) hU.comap_le μ) (hb : 0 < probObsX X b μ)
    (hpos : ∀ u : 𝒰, μ.real {ω | X ω = b ∧ U ω = u} ≠ 0 → μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) :
    condProb (Y a) X true b μ ≤ saMaxY X Yobs U a μ :=
  condProb_Y_le_saMaxY_of_condIndepFun a b hX (by cases a <;> assumption) hU hcons
    (condIndepFun_of_isUnconfounded a hU hUnc) hb hpos

/-- Sensitivity bounds on $p(y_x)$ under a finite measure, measurable $X, Y_x$, and
counterfactual consistency: if $m_x \le p(y_x \mid x') \le M_x$, then
$p(x, y) + p(x') m_x \le p(y_x) \le p(x, y) + p(x') M_x$. -/
theorem probYx_sa_bounds {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hY₁ : Measurable (Y true))
    (hcons : Yobs = realizedOutcome X Y) {mx Mx : ℝ} (hmx : mx ≤ condProb (Y true) X true false μ)
    (hMx : condProb (Y true) X true false μ ≤ Mx) :
    probJoint X Yobs true true μ + probObsX X false μ * mx ≤ probYx Y μ ∧
      probYx Y μ ≤ probJoint X Yobs true true μ + probObsX X false μ * Mx := by
  rw [probYx_eq_probJoint_add_condProb hX hY₁ hcons]; have h0 := probObsX_nonneg X false μ
  exact ⟨by nlinarith, by nlinarith⟩

/-- Sensitivity bounds on $p(y_{x'})$ under a finite measure, measurable $X, Y_{x'}$, and
counterfactual consistency: if $m_{x'} \le p(y_{x'} \mid x) \le M_{x'}$, then
$p(x', y) + p(x) m_{x'} \le p(y_{x'}) \le p(x', y) + p(x) M_{x'}$. -/
theorem probYxp_sa_bounds {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hY₀ : Measurable (Y false))
    (hcons : Yobs = realizedOutcome X Y) {mxp Mxp : ℝ}
    (hmxp : mxp ≤ condProb (Y false) X true true μ)
    (hMxp : condProb (Y false) X true true μ ≤ Mxp) :
    probJoint X Yobs false true μ + probObsX X true μ * mxp ≤ probYxp Y μ ∧
      probYxp Y μ ≤ probJoint X Yobs false true μ + probObsX X true μ * Mxp := by
  rw [probYxp_eq_probJoint_add_condProb hX hY₀ hcons]; have h0 := probObsX_nonneg X true μ
  exact ⟨by nlinarith, by nlinarith⟩

end CounterfactualDecomposition

section SensitivityBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sensitivity lower bound on $p(\text{immunity})$ parameterized by lower counterfactual
conditional bounds $(m_x, m_{x'})$ and observational probabilities. -/
noncomputable def saImmunityLower (X Yobs : Ω → Bool) (mx mxp : ℝ) (μ : Measure Ω) : ℝ :=
  max 0 (max (probObsX X false μ * mx + probObsX X true μ * mxp - probObsY Yobs false μ)
    (max (probObsX X false μ * mx - probJoint X Yobs false false μ)
      (probObsX X true μ * mxp - probJoint X Yobs true false μ)))

/-- Definitional equality for `saImmunityLower`. -/
theorem saImmunityLower_def (X Yobs : Ω → Bool) (mx mxp : ℝ) (μ : Measure Ω) :
    saImmunityLower X Yobs mx mxp μ =
      max 0 (max (probObsX X false μ * mx + probObsX X true μ * mxp - probObsY Yobs false μ)
        (max (probObsX X false μ * mx - probJoint X Yobs false false μ)
          (probObsX X true μ * mxp - probJoint X Yobs true false μ))) := by
  simp only [saImmunityLower]

/-- Sensitivity upper bound on $p(\text{immunity})$ parameterized by upper counterfactual
conditional bounds $(M_x, M_{x'})$ and observational probabilities. -/
noncomputable def saImmunityUpper (X Yobs : Ω → Bool) (Mx Mxp : ℝ) (μ : Measure Ω) : ℝ :=
  min (probJoint X Yobs true true μ + probObsX X false μ * Mx)
    (min (probJoint X Yobs false true μ + probObsX X true μ * Mxp)
      (min (probObsX X false μ * Mx + probObsX X true μ * Mxp) (probObsY Yobs true μ)))

/-- Definitional equality for `saImmunityUpper`. -/
theorem saImmunityUpper_def (X Yobs : Ω → Bool) (Mx Mxp : ℝ) (μ : Measure Ω) :
    saImmunityUpper X Yobs Mx Mxp μ =
      min (probJoint X Yobs true true μ + probObsX X false μ * Mx)
        (min (probJoint X Yobs false true μ + probObsX X true μ * Mxp)
          (min (probObsX X false μ * Mx + probObsX X true μ * Mxp) (probObsY Yobs true μ))) := by
  simp only [saImmunityUpper]

/-- Nonnegativity `0 ≤ saImmunityLower X Yobs mx mxp μ`. -/
theorem saImmunityLower_nonneg (X Yobs : Ω → Bool) (mx mxp : ℝ) (μ : Measure Ω) :
    0 ≤ saImmunityLower X Yobs mx mxp μ := by rw [saImmunityLower_def]; exact le_max_left _ _

/-- Upper bound `saImmunityUpper X Yobs Mx Mxp μ ≤ probObsY Yobs true μ`. -/
theorem saImmunityUpper_le_probObsY (X Yobs : Ω → Bool) (Mx Mxp : ℝ) (μ : Measure Ω) :
    saImmunityUpper X Yobs Mx Mxp μ ≤ probObsY Yobs true μ := by
  rw [saImmunityUpper_def]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Lower sensitivity bound on $p(\text{immunity})$: under a probability measure, measurable
$(X, Y)$, counterfactual consistency, $m_x \le p(y_x \mid x')$, and $m_{x'} \le p(y_{x'} \mid x)$,
`saImmunityLower X Yobs mx mxp μ ≤ probImmunity Y μ`. -/
theorem saImmunityLower_le_probImmunity {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : Measurable X) (hY₀ : Measurable (Y false))
    (hY₁ : Measurable (Y true)) (hcons : Yobs = realizedOutcome X Y) {mx mxp : ℝ}
    (hmx : mx ≤ condProb (Y true) X true false μ)
    (hmxp : mxp ≤ condProb (Y false) X true true μ) :
    saImmunityLower X Yobs mx mxp μ ≤ probImmunity Y μ := by
  have hYobs : Measurable Yobs := hcons ▸ hX.realizedOutcome hY₀ hY₁
  have hcov {b d : Bool} {S : Set Ω}
      (hS : S ⊆ {ω | X ω = true ∧ Yobs ω = b} ∪ {ω | X ω = false ∧ Yobs ω = d}) :
      μ.real S ≤ probJoint X Yobs true b μ + probJoint X Yobs false d μ := by
    rw [probJoint_def, probJoint_def]
    exact (measureReal_mono hS).trans_eq (measureReal_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by simpa [h1.1] using h2.1)
      ((hX (measurableSet_singleton false)).inter (hYobs (measurableSet_singleton d))))
  have hben := hcov (hcons ▸ benefitedSet_subset_obsJoint X Y)
  have hharm := hcov (hcons ▸ harmedSet_subset_obsJoint X Y)
  rw [saImmunityLower_def]; refine max_le (probImmunity_nonneg Y μ) (max_le ?_ (max_le ?_ ?_)) <;>
    linarith [probImmunity_add_probDoom_add_probBenefit_add_probHarm (μ := μ) hY₁ hY₀,
      probYx_eq_probImmunity_add_probBenefit (μ := μ) hY₁ hY₀, probDoom_nonneg Y μ,
      probYxp_eq_probImmunity_add_probHarm (μ := μ) hY₁ hY₀,
      probBenefit_def Y μ, probHarm_def Y μ,
      (probYx_sa_bounds hX hY₁ hcons hmx le_rfl).1,
      (probYxp_sa_bounds hX hY₀ hcons hmxp le_rfl).1,
      probJoint_sum_eq_one (X := X) (Yobs := Yobs) (μ := μ) hX hYobs,
      probObsY_eq_probJoint_add (X := X) (Yobs := Yobs) false (μ := μ) hX hYobs]

/-- Upper sensitivity bound on $p(\text{immunity})$: under a finite measure, measurable $(X, Y)$,
counterfactual consistency, $p(y_x \mid x') \le M_x$, and $p(y_{x'} \mid x) \le M_{x'}$,
`probImmunity Y μ ≤ saImmunityUpper X Yobs Mx Mxp μ`. -/
theorem probImmunity_le_saImmunityUpper {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hY₀ : Measurable (Y false))
    (hY₁ : Measurable (Y true)) (hcons : Yobs = realizedOutcome X Y) {Mx Mxp : ℝ}
    (hMx : condProb (Y true) X true false μ ≤ Mx)
    (hMxp : condProb (Y false) X true true μ ≤ Mxp) :
    probImmunity Y μ ≤ saImmunityUpper X Yobs Mx Mxp μ := by
  have hYobs : Measurable Yobs := hcons ▸ hX.realizedOutcome hY₀ hY₁
  have hobs_le : probObsY Yobs true μ ≤ probBenefit Y μ + probYxp Y μ := by
    rw [probObsY_def, probBenefit_def, probYxp_def]
    exact (measureReal_mono (hcons ▸
      setOf_realizedOutcome_true_subset_benefited_union_Yxp X Y)).trans (measureReal_union_le _ _)
  have himm_le : probImmunity Y μ ≤ probObsY Yobs true μ := by
    rw [probImmunity_def, probObsY_def]
    exact measureReal_mono (hcons ▸ immuneSet_subset_realizedOutcome_true X Y)
  rw [saImmunityUpper_def]; refine le_min ?_ (le_min ?_ (le_min ?_ ?_)) <;>
    linarith [probYx_eq_probImmunity_add_probBenefit (μ := μ) hY₁ hY₀,
      probYxp_eq_probImmunity_add_probHarm (μ := μ) hY₁ hY₀,
      probBenefit_nonneg Y μ, probHarm_nonneg Y μ,
      (probYx_sa_bounds hX hY₁ hcons le_rfl hMx).2,
      (probYxp_sa_bounds hX hY₀ hcons le_rfl hMxp).2,
      probObsY_eq_probJoint_add (X := X) (Yobs := Yobs) true (μ := μ) hX hYobs]

/-- Sensitivity bounds for $p(\text{immunity})$ specialized to `(saMinY, saMaxY)` under a
probability measure on a finite confounder alphabet, marginal conditional unconfoundedness
$X \perp Y_a \mid U$, counterfactual consistency, and stratum positivity. -/
theorem saImmunity_bounds_of_condIndepFun {𝒰 : Type*} [StandardBorelSpace Ω] [Finite 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} {U : Ω → 𝒰} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : Measurable X)
    (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true)) (hU : Measurable U)
    (hcons : Yobs = realizedOutcome X Y) (hCI : ∀ a, X ⟂ᵢ[U, hU; μ] Y a)
    (hXt : 0 < probObsX X true μ) (hXf : 0 < probObsX X false μ)
    (hpos : ∀ a u, μ.real {ω | X ω = !a ∧ U ω = u} ≠ 0 → μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) :
    saImmunityLower X Yobs (saMinY X Yobs U true μ) (saMinY X Yobs U false μ) μ ≤
        probImmunity Y μ ∧
      probImmunity Y μ ≤
        saImmunityUpper X Yobs (saMaxY X Yobs U true μ) (saMaxY X Yobs U false μ) μ :=
  ⟨saImmunityLower_le_probImmunity hX hY₀ hY₁ hcons
      (saMinY_le_condProb_Y_of_condIndepFun true false hX hY₁ hU hcons (hCI true) hXf (hpos true))
      (saMinY_le_condProb_Y_of_condIndepFun false true hX hY₀ hU hcons (hCI false) hXt
        (hpos false)),
    probImmunity_le_saImmunityUpper hX hY₀ hY₁ hcons
      (condProb_Y_le_saMaxY_of_condIndepFun true false hX hY₁ hU hcons (hCI true) hXf (hpos true))
      (condProb_Y_le_saMaxY_of_condIndepFun false true hX hY₀ hU hcons (hCI false) hXt
        (hpos false))⟩

/-- Sensitivity bounds for $p(\text{immunity})$ specialized to `(saMinY, saMaxY)` under a
probability measure on a finite confounder alphabet, joint conditional unconfoundedness
`(Y₀, Y₁) ⊥ X | U`, counterfactual consistency, and stratum positivity. -/
theorem saImmunity_bounds_of_isUnconfounded {𝒰 : Type*} [StandardBorelSpace Ω] [Finite 𝒰]
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool}
    {Yobs : Ω → Bool} {U : Ω → 𝒰} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : Measurable X)
    (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true)) (hU : Measurable U)
    (hcons : Yobs = realizedOutcome X Y) (hUnc : IsUnconfounded X (Y false) (Y true)
      (MeasurableSpace.comap U inferInstance) hU.comap_le μ)
    (hXt : 0 < probObsX X true μ) (hXf : 0 < probObsX X false μ)
    (hpos : ∀ a u, μ.real {ω | X ω = !a ∧ U ω = u} ≠ 0 → μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) :
    saImmunityLower X Yobs (saMinY X Yobs U true μ) (saMinY X Yobs U false μ) μ ≤
        probImmunity Y μ ∧
      probImmunity Y μ ≤
        saImmunityUpper X Yobs (saMaxY X Yobs U true μ) (saMaxY X Yobs U false μ) μ :=
  saImmunity_bounds_of_condIndepFun hX hY₀ hY₁ hU hcons
    (fun a ↦ condIndepFun_of_isUnconfounded a hU hUnc) hXt hXf hpos

/-- Possible-region bounds for sensitivity parameters over a finite confounder alphabet under a
finite measure, measurable $(X, Y_{\mathrm{obs}}, U)$, and $p(X = a) > 0$:
$0 \le m_a \le p(y \mid a) \le M_a \le 1$. -/
theorem saMinY_le_condProb_le_saMaxY {𝒰 : Type*} [Finite 𝒰] [MeasurableSpace 𝒰]
    [MeasurableSingletonClass 𝒰] {X Yobs : Ω → Bool} {U : Ω → 𝒰} (a : Bool) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs) (hU : Measurable U)
    (ha : 0 < probObsX X a μ) :
    0 ≤ saMinY X Yobs U a μ ∧ saMinY X Yobs U a μ ≤ condProb Yobs X true a μ ∧
      condProb Yobs X true a μ ≤ saMaxY X Yobs U a μ ∧ saMaxY X Yobs U a μ ≤ 1 := by
  have hbd := saMinY_mul_le_probJoint_le_saMaxY_mul (X := X) (Yobs := Yobs) (Y' := Yobs) (U := U)
    a a (μ := μ) hX hYobs hU fun _ hu ↦ ⟨lt_of_le_of_ne measureReal_nonneg (Ne.symm hu), rfl⟩
  rw [condProb_def, le_div_iff₀ ha, div_le_iff₀ ha]
  exact ⟨saMinY_nonneg X Yobs U a μ, hbd.1, hbd.2, saMaxY_le_one X Yobs U a μ⟩

end SensitivityBounds

section GeneralConfounderSensitivity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Radon--Nikodym conditional outcome probability $p(y \mid a, u)$ on a general measurable
confounder space `𝒰`, defined as the `.toReal` Radon--Nikodym derivative of
`(μ.restrict {ω | X ω = a ∧ Yobs ω = true}).map U` with respect to
`(μ.restrict {ω | X ω = a}).map U`. -/
noncomputable def saCondProbU {𝒰 : Type*} [MeasurableSpace 𝒰] (X Yobs : Ω → Bool)
    (U : Ω → 𝒰) (a : Bool) (μ : Measure Ω) (u : 𝒰) : ℝ :=
  (((μ.restrict {ω | X ω = a ∧ Yobs ω = true}).map U).rnDeriv
    ((μ.restrict {ω | X ω = a}).map U) u).toReal

/-- Definitional equality for `saCondProbU`. -/
theorem saCondProbU_def {𝒰 : Type*} [MeasurableSpace 𝒰] (X Yobs : Ω → Bool) (U : Ω → 𝒰)
    (a : Bool) (μ : Measure Ω) (u : 𝒰) :
    saCondProbU X Yobs U a μ u =
      (((μ.restrict {ω | X ω = a ∧ Yobs ω = true}).map U).rnDeriv
        ((μ.restrict {ω | X ω = a}).map U) u).toReal := by simp only [saCondProbU]

/-- General upper sensitivity parameter $M_a = \mathrm{ess\,sup}_u\, p(y \mid a, u)$ with
respect to the arm-`a` confounder law `(μ.restrict {ω | X ω = a}).map U`, vanishing when
`probObsX X a μ = 0`. -/
noncomputable def saEssMaxY {𝒰 : Type*} [MeasurableSpace 𝒰] (X Yobs : Ω → Bool) (U : Ω → 𝒰)
    (a : Bool) (μ : Measure Ω) : ℝ :=
  if probObsX X a μ = 0 then 0 else
    essSup (saCondProbU X Yobs U a μ) ((μ.restrict {ω | X ω = a}).map U)

/-- Definitional equality for `saEssMaxY`. -/
theorem saEssMaxY_def {𝒰 : Type*} [MeasurableSpace 𝒰] (X Yobs : Ω → Bool) (U : Ω → 𝒰)
    (a : Bool) (μ : Measure Ω) : saEssMaxY X Yobs U a μ = if probObsX X a μ = 0 then 0 else
      essSup (saCondProbU X Yobs U a μ) ((μ.restrict {ω | X ω = a}).map U) := by
  simp only [saEssMaxY]

/-- General lower sensitivity parameter $m_a = \mathrm{ess\,inf}_u\, p(y \mid a, u)$ with
respect to the arm-`a` confounder law `(μ.restrict {ω | X ω = a}).map U`, vanishing when
`probObsX X a μ = 0`. -/
noncomputable def saEssMinY {𝒰 : Type*} [MeasurableSpace 𝒰] (X Yobs : Ω → Bool) (U : Ω → 𝒰)
    (a : Bool) (μ : Measure Ω) : ℝ :=
  if probObsX X a μ = 0 then 0 else
    essInf (saCondProbU X Yobs U a μ) ((μ.restrict {ω | X ω = a}).map U)

/-- Definitional equality for `saEssMinY`. -/
theorem saEssMinY_def {𝒰 : Type*} [MeasurableSpace 𝒰] (X Yobs : Ω → Bool) (U : Ω → 𝒰)
    (a : Bool) (μ : Measure Ω) : saEssMinY X Yobs U a μ = if probObsX X a μ = 0 then 0 else
      essInf (saCondProbU X Yobs U a μ) ((μ.restrict {ω | X ω = a}).map U) := by
  simp only [saEssMinY]

private theorem map_restrict_outcome_le_arm {𝒰 : Type*} [MeasurableSpace 𝒰]
    (X Yobs : Ω → Bool) (U : Ω → 𝒰) (hU : Measurable U) (a : Bool) (μ : Measure Ω) :
    (μ.restrict {ω | X ω = a ∧ Yobs ω = true}).map U ≤ (μ.restrict {ω | X ω = a}).map U :=
  Measure.map_mono (Measure.restrict_mono (s := {ω | X ω = a ∧ Yobs ω = true})
    (s' := {ω | X ω = a}) (fun _ h ↦ h.1) le_rfl) hU

private theorem map_restrict_arm_ne_zero {𝒰 : Type*} [MeasurableSpace 𝒰] {X : Ω → Bool}
    {U : Ω → 𝒰} (a : Bool) {μ : Measure Ω} (hU : Measurable U)
    (ha : probObsX X a μ ≠ 0) : (μ.restrict {ω | X ω = a}).map U ≠ 0 := by
  intro h0; apply ha
  rw [probObsX_def, Measure.real,
    show μ {ω | X ω = a} = ((μ.restrict {ω | X ω = a}).map U) Set.univ by
      rw [Measure.map_apply hU .univ, Set.preimage_univ, Measure.restrict_apply .univ,
        Set.univ_inter], h0]; simp

private theorem saCondProbU_ae_le_one {𝒰 : Type*} [MeasurableSpace 𝒰] (X Yobs : Ω → Bool)
    (U : Ω → 𝒰) (hU : Measurable U) (a : Bool) (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∀ᵐ u ∂((μ.restrict {ω | X ω = a}).map U), saCondProbU X Yobs U a μ u ≤ 1 :=
  (Measure.rnDeriv_le_one_of_le (map_restrict_outcome_le_arm X Yobs U hU a μ)).mono fun _ hu ↦
    (ENNReal.toReal_mono ENNReal.one_ne_top hu).trans_eq ENNReal.toReal_one

private theorem saEssMinY_ae_le {𝒰 : Type*} [MeasurableSpace 𝒰] {X Yobs : Ω → Bool}
    {U : Ω → 𝒰} (a : Bool) {μ : Measure Ω} (hU : Measurable U)
    (ha : probObsX X a μ ≠ 0) : ∀ᵐ u ∂((μ.restrict {ω | X ω = a}).map U),
      saEssMinY X Yobs U a μ ≤ saCondProbU X Yobs U a μ u := by
  have : NeZero ((μ.restrict {ω | X ω = a}).map U) := ⟨map_restrict_arm_ne_zero a hU ha⟩
  simp only [saEssMinY_def, ha, ↓reduceIte]
  exact ae_essInf_le (Filter.isBoundedUnder_of_eventually_ge
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg))

private theorem ae_le_saEssMaxY {𝒰 : Type*} [MeasurableSpace 𝒰] {X Yobs : Ω → Bool}
    {U : Ω → 𝒰} (a : Bool) {μ : Measure Ω} [IsFiniteMeasure μ] (hU : Measurable U)
    (ha : probObsX X a μ ≠ 0) : ∀ᵐ u ∂((μ.restrict {ω | X ω = a}).map U),
      saCondProbU X Yobs U a μ u ≤ saEssMaxY X Yobs U a μ := by
  have : NeZero ((μ.restrict {ω | X ω = a}).map U) := ⟨map_restrict_arm_ne_zero a hU ha⟩
  simp only [saEssMaxY_def, ha, ↓reduceIte]
  exact ae_le_essSup
    (Filter.isBoundedUnder_of_eventually_le (saCondProbU_ae_le_one X Yobs U hU a μ))

/-- Nonnegativity `0 ≤ saEssMinY X Yobs U a μ` on any measurable confounder space. -/
theorem saEssMinY_nonneg {𝒰 : Type*} [MeasurableSpace 𝒰] {X Yobs : Ω → Bool} {U : Ω → 𝒰}
    (a : Bool) {μ : Measure Ω} [IsFiniteMeasure μ] (hU : Measurable U) :
    0 ≤ saEssMinY X Yobs U a μ := by
  by_cases ha : probObsX X a μ = 0
  · simp [saEssMinY_def, ha]
  · have : NeZero ((μ.restrict {ω | X ω = a}).map U) := ⟨map_restrict_arm_ne_zero a hU ha⟩
    simp only [saEssMinY_def, ha, ↓reduceIte]
    exact le_essInf_of_ae_le 0 (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (Filter.isCoboundedUnder_ge_of_eventually_le _ (saCondProbU_ae_le_one X Yobs U hU a μ))

/-- Upper bound `saEssMaxY X Yobs U a μ ≤ 1` on any measurable confounder space. -/
theorem saEssMaxY_le_one {𝒰 : Type*} [MeasurableSpace 𝒰] {X Yobs : Ω → Bool} {U : Ω → 𝒰}
    (a : Bool) {μ : Measure Ω} [IsFiniteMeasure μ] (hU : Measurable U) :
    saEssMaxY X Yobs U a μ ≤ 1 := by
  by_cases ha : probObsX X a μ = 0
  · simp [saEssMaxY_def, ha]
  · have : NeZero ((μ.restrict {ω | X ω = a}).map U) := ⟨map_restrict_arm_ne_zero a hU ha⟩
    simp only [saEssMaxY_def, ha, ↓reduceIte]
    exact essSup_le_of_ae_le 1 (saCondProbU_ae_le_one X Yobs U hU a μ)
      (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ ENNReal.toReal_nonneg)

private theorem setIntegral_saCondProbU {𝒰 : Type*} [MeasurableSpace 𝒰] (X Yobs : Ω → Bool)
    (U : Ω → 𝒰) (a : Bool) (μ : Measure Ω) [IsFiniteMeasure μ] (hU : Measurable U) (S : Set 𝒰) :
    ∫ u in S, saCondProbU X Yobs U a μ u ∂((μ.restrict {ω | X ω = a}).map U) =
      ((μ.restrict {ω | X ω = a ∧ Yobs ω = true}).map U).real S := by
  simpa [saCondProbU_def] using Measure.setIntegral_toReal_rnDeriv
    (Measure.absolutelyContinuous_of_le (map_restrict_outcome_le_arm X Yobs U hU a μ)) S

/-- Possible-region bounds on an arbitrary measurable confounder space under a finite measure,
measurable $U$, and $p(X = a) > 0$: $0 \le m_a \le p(y \mid a) \le M_a \le 1$. -/
theorem saEssMinY_le_condProb_le_saEssMaxY {𝒰 : Type*} [MeasurableSpace 𝒰]
    {X Yobs : Ω → Bool} {U : Ω → 𝒰} (a : Bool) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hU : Measurable U) (ha : 0 < probObsX X a μ) :
    0 ≤ saEssMinY X Yobs U a μ ∧ saEssMinY X Yobs U a μ ≤ condProb Yobs X true a μ ∧
      condProb Yobs X true a μ ≤ saEssMaxY X Yobs U a μ ∧ saEssMaxY X Yobs U a μ ≤ 1 := by
  let νa := (μ.restrict {ω | X ω = a}).map U
  have hInt : Integrable (saCondProbU X Yobs U a μ) νa :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
  have hν_univ : νa.real Set.univ = probObsX X a μ := by
    rw [probObsX_def, Measure.real, Measure.real, Measure.map_apply hU .univ, Set.preimage_univ,
      Measure.restrict_apply .univ, Set.univ_inter]
  have hint_eq : ∫ u, saCondProbU X Yobs U a μ u ∂νa = probJoint X Yobs a true μ := by
    rw [← setIntegral_univ, setIntegral_saCondProbU X Yobs U a μ hU Set.univ, probJoint_def,
      Measure.real, Measure.real, Measure.map_apply hU .univ, Set.preimage_univ,
      Measure.restrict_apply .univ, Set.univ_inter]
  have hlo : saEssMinY X Yobs U a μ * probObsX X a μ ≤ probJoint X Yobs a true μ := by
    rw [← hint_eq, ← hν_univ, mul_comm, ← smul_eq_mul, ← integral_const (saEssMinY X Yobs U a μ)]
    exact integral_mono_ae (integrable_const _) hInt (saEssMinY_ae_le a hU ha.ne')
  have hhi : probJoint X Yobs a true μ ≤ saEssMaxY X Yobs U a μ * probObsX X a μ := by
    rw [← hint_eq, ← hν_univ, mul_comm, ← smul_eq_mul, ← integral_const (saEssMaxY X Yobs U a μ)]
    exact integral_mono_ae hInt (integrable_const _) (ae_le_saEssMaxY a hU ha.ne')
  rw [condProb_def, le_div_iff₀ ha, div_le_iff₀ ha]
  exact ⟨saEssMinY_nonneg a hU, hlo, hhi, saEssMaxY_le_one a hU⟩

private theorem condExp_indicator_bounds {𝒰 : Type*} [MeasurableSpace 𝒰] {U : Ω → 𝒰}
    (hU : Measurable U) {μ : Measure Ω} [IsFiniteMeasure μ] {S : Set Ω} (hS : MeasurableSet S) :
    (0 : Ω → ℝ) ≤ᵐ[μ] μ[S.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap U inferInstance] ∧
      μ[S.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap U inferInstance] ≤ᵐ[μ] (1 : Ω → ℝ) :=
  ⟨condExp_nonneg (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) _),
    (condExp_mono (Integrable.indicator (integrable_const 1) hS) (integrable_const 1)
      (.of_forall fun ω ↦ by by_cases h : ω ∈ S <;> simp [h])).trans
      (.of_forall fun _ ↦ by rw [condExp_const hU.comap_le (1 : ℝ)]; rfl)⟩

private theorem setIntegral_arm_condExp_eq {𝒰 : Type*} [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    {X : Ω → Bool} {Y : Bool → Ω → Bool} {U : Ω → 𝒰} (a c : Bool) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hYa : Measurable (Y a)) (hU : Measurable U)
    (hCI : X ⟂ᵢ[U, hU; μ] Y a) {pY : 𝒰 → ℝ} (hpY_m : Measurable pY)
    (hpY_eq : μ[{ω | Y a ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap U inferInstance] = pY ∘ U)
    (S : Set 𝒰) (hS : MeasurableSet S) :
    ∫ u in S, pY u ∂((μ.restrict {ω | X ω = c}).map U) =
      μ.real (({ω | X ω = c} ∩ {ω | Y a ω = true}) ∩ U ⁻¹' S) := by
  let tC : Set Ω := {ω | X ω = c}; let tY : Set Ω := {ω | Y a ω = true}
  have htC : MeasurableSet tC := hX (measurableSet_singleton c)
  have htY : MeasurableSet tY := hYa (measurableSet_singleton true)
  have hus : MeasurableSet (U ⁻¹' S) := hU hS
  have hpY_U_sm : StronglyMeasurable[MeasurableSpace.comap U inferInstance] (pY ∘ U) :=
    (hpY_m.comp (comap_measurable U)).stronglyMeasurable
  obtain ⟨h0, h1⟩ := condExp_indicator_bounds (μ := μ) hU htY
  have hpY_eq' : μ[tY.indicator (fun _ ↦ (1 : ℝ)) | _] = pY ∘ U := hpY_eq
  have hpY_U_bd : ∀ᵐ ω ∂μ, ‖(pY ∘ U) ω‖ ≤ 1 := by
    filter_upwards [h0, h1] with ω hω0 hω1
    rw [hpY_eq'] at hω0 hω1
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [show (0 : ℝ) ≤ (pY ∘ U) ω from hω0],
      by simpa using hω1⟩
  have hpull := condExp_stronglyMeasurable_mul_of_bound hU.comap_le hpY_U_sm
    (Integrable.indicator (integrable_const 1) htC) 1 hpY_U_bd
  have hci := (condIndepFun_iff _ hU.comap_le X (Y a) hX hYa μ).mp hCI tC tY
    ⟨{c}, measurableSet_singleton c, rfl⟩ ⟨{true}, measurableSet_singleton true, rfl⟩
  have hind_prod : Integrable ((pY ∘ U) * tC.indicator (fun _ ↦ (1 : ℝ))) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((hpY_U_sm.mono hU.comap_le).aestronglyMeasurable).mul
        ((measurable_const.indicator htC).aestronglyMeasurable)) ?_
    filter_upwards [hpY_U_bd] with ω hω
    rw [Pi.mul_apply, norm_mul]
    calc ‖(pY ∘ U) ω‖ * ‖tC.indicator (fun _ ↦ (1 : ℝ)) ω‖
        ≤ 1 * 1 := mul_le_mul hω (by by_cases h : ω ∈ tC <;> simp [h]) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  calc ∫ u in S, pY u ∂((μ.restrict tC).map U)
      = ∫ ω in U ⁻¹' S, pY (U ω) ∂(μ.restrict tC) :=
          setIntegral_map hS hpY_m.aestronglyMeasurable hU.aemeasurable
    _ = ∫ ω in U ⁻¹' S ∩ tC, (pY ∘ U) ω ∂μ := by rw [← Measure.restrict_restrict hus]; rfl
    _ = ∫ ω in U ⁻¹' S, ((pY ∘ U) * tC.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
          rw [← setIntegral_indicator htC]
          exact setIntegral_congr_fun hus fun ω _ ↦ by
            by_cases h : ω ∈ tC <;> simp [h, Pi.mul_apply]
    _ = ∫ ω in U ⁻¹' S, μ[(pY ∘ U) * tC.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap U inferInstance] ω ∂μ :=
          (setIntegral_condExp hU.comap_le hind_prod ⟨S, hS, rfl⟩).symm
    _ = ∫ ω in U ⁻¹' S, (μ[tC.indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap U inferInstance] *
          μ[tY.indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap U inferInstance]) ω ∂μ :=
          setIntegral_congr_ae hus (hpull.mono fun ω hω _ ↦ by
            rw [hω]; simp only [Pi.mul_apply, hpY_eq', mul_comm])
    _ = ∫ ω in U ⁻¹' S, μ[(tC ∩ tY).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap U inferInstance] ω ∂μ :=
          setIntegral_congr_ae hus (hci.mono fun _ h _ ↦ h.symm)
    _ = ∫ ω in U ⁻¹' S, (tC ∩ tY).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
          setIntegral_condExp hU.comap_le
            (Integrable.indicator (integrable_const 1) (htC.inter htY)) ⟨S, hS, rfl⟩
    _ = μ.real ((tC ∩ tY) ∩ U ⁻¹' S) := by
          rw [setIntegral_indicator (htC.inter htY), setIntegral_const, smul_eq_mul, mul_one,
            Set.inter_comm]

private theorem saBounds_condProb_Y_ess_of_condIndepFun {𝒰 : Type*} [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool} {U : Ω → 𝒰}
    (a b : Bool) {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X)
    (hYa : Measurable (Y a)) (hU : Measurable U) (hcons : Yobs = realizedOutcome X Y)
    (hCI : X ⟂ᵢ[U, hU; μ] Y a) (hb : 0 < probObsX X b μ)
    (hOverlap : (μ.restrict {ω | X ω = b}).map U ≪ (μ.restrict {ω | X ω = a}).map U) :
    saEssMinY X Yobs U a μ ≤ condProb (Y a) X true b μ ∧
      condProb (Y a) X true b μ ≤ saEssMaxY X Yobs U a μ := by
  let νa := (μ.restrict {ω | X ω = a}).map U; let νb := (μ.restrict {ω | X ω = b}).map U
  have hνb_ne : νb ≠ 0 := map_restrict_arm_ne_zero b hU hb.ne'
  have hνa_ne : νa ≠ 0 := fun h0 ↦
    hνb_ne (Measure.absolutelyContinuous_zero_iff.mp (h0 ▸ hOverlap))
  have ha_pos : probObsX X a μ ≠ 0 := fun h0 ↦ hνa_ne <| Measure.ext fun S hS ↦ by
    rw [Measure.map_apply hU hS, Measure.restrict_apply (hU hS)]
    have hμ0 : μ {ω | X ω = a} = 0 := by
      simpa [probObsX_def, Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using h0
    exact measure_mono_null Set.inter_subset_right hμ0
  obtain ⟨pY, hpY_m, hpY_eq⟩ := (stronglyMeasurable_condExp :
    StronglyMeasurable[MeasurableSpace.comap U inferInstance]
      (μ[{ω | Y a ω = true}.indicator (fun _ ↦ (1 : ℝ)) | _])).exists_eq_measurable_comp
  obtain ⟨h0, h1⟩ := condExp_indicator_bounds (μ := μ) hU (hYa (.singleton true))
  have hpY_eq' : μ[(Y a ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) | _] = pY ∘ U := hpY_eq
  have hpY_bd_ae : ∀ᵐ u ∂(μ.map U), ‖pY u‖ ≤ 1 :=
    (ae_map_iff hU.aemeasurable (measurableSet_le hpY_m.measurable.norm measurable_const)).mpr <| by
      filter_upwards [h0, h1] with ω hω0 hω1
      rw [hpY_eq'] at hω0 hω1
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [show (0 : ℝ) ≤ pY (U ω) from hω0],
        by simpa using hω1⟩
  have hpY_int_a : Integrable pY νa := Integrable.mono' (integrable_const (1 : ℝ))
    hpY_m.aestronglyMeasurable
    (Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self hU) hpY_bd_ae)
  have hpY_int_b : Integrable pY νb := Integrable.mono' (integrable_const (1 : ℝ))
    hpY_m.aestronglyMeasurable
    (Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self hU) hpY_bd_ae)
  have hf_int_a : Integrable (saCondProbU X Yobs U a μ) νa :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
  have hf_eq_pY_a : saCondProbU X Yobs U a μ =ᵐ[νa] pY := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ pY hf_int_a hpY_int_a fun S hS _ ↦ ?_
    rw [setIntegral_saCondProbU X Yobs U a μ hU S,
      setIntegral_arm_condExp_eq a a hX hYa hU hCI hpY_m.measurable hpY_eq S hS,
      Measure.real, Measure.real, Measure.map_apply hU hS, Measure.restrict_apply (hU hS)]
    congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hu, hx, hy⟩ ↦ ⟨⟨hx, by rwa [hcons, realizedOutcome_apply, hx] at hy⟩, hu⟩,
      fun ⟨⟨hx, hy⟩, hu⟩ ↦ ⟨hu, hx, by rwa [hcons, realizedOutcome_apply, hx]⟩⟩
  have hjoint_b : probJoint X (Y a) b true μ = ∫ u, pY u ∂νb := by
    have hS := setIntegral_arm_condExp_eq a b hX hYa hU hCI hpY_m.measurable hpY_eq .univ .univ
    rw [setIntegral_univ] at hS; rw [hS, probJoint_def, Measure.real, Measure.real]
    congr 2; ext ω; simp
  have hf_eq_pY_b : saCondProbU X Yobs U a μ =ᵐ[νb] pY := hOverlap hf_eq_pY_a
  have hνb_univ : νb.real Set.univ = probObsX X b μ := by
    rw [probObsX_def, Measure.real, Measure.real, Measure.map_apply hU .univ, Set.preimage_univ,
      Measure.restrict_apply .univ, Set.univ_inter]
  have hlo : saEssMinY X Yobs U a μ * probObsX X b μ ≤ probJoint X (Y a) b true μ := by
    rw [hjoint_b, ← hνb_univ, mul_comm, ← smul_eq_mul, ← integral_const (saEssMinY X Yobs U a μ)]
    refine integral_mono_ae (integrable_const _) hpY_int_b ?_
    filter_upwards [hf_eq_pY_b, hOverlap (saEssMinY_ae_le a hU ha_pos)] with _ heq hu
    exact hu.trans_eq heq
  have hhi : probJoint X (Y a) b true μ ≤ saEssMaxY X Yobs U a μ * probObsX X b μ := by
    rw [hjoint_b, ← hνb_univ, mul_comm, ← smul_eq_mul, ← integral_const (saEssMaxY X Yobs U a μ)]
    refine integral_mono_ae hpY_int_b (integrable_const _) ?_
    filter_upwards [hf_eq_pY_b, hOverlap (ae_le_saEssMaxY a hU ha_pos)] with _ heq hu
    exact heq.symm.trans_le hu
  rw [condProb_def, le_div_iff₀ hb, div_le_iff₀ hb]; exact ⟨hlo, hhi⟩

/-- Lower confounder bound on an arbitrary measurable confounder space `𝒰` under marginal
conditional unconfoundedness $X \perp Y_a \mid U$, counterfactual consistency, and confounder-law
overlap: $m_a \le p(Y_a = y \mid X = b)$. -/
theorem saEssMinY_le_condProb_Y_of_condIndepFun {𝒰 : Type*} [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool} {U : Ω → 𝒰}
    (a b : Bool) {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X)
    (hYa : Measurable (Y a)) (hU : Measurable U) (hcons : Yobs = realizedOutcome X Y)
    (hCI : X ⟂ᵢ[U, hU; μ] Y a) (hb : 0 < probObsX X b μ)
    (hOverlap : (μ.restrict {ω | X ω = b}).map U ≪ (μ.restrict {ω | X ω = a}).map U) :
    saEssMinY X Yobs U a μ ≤ condProb (Y a) X true b μ :=
  (saBounds_condProb_Y_ess_of_condIndepFun a b hX hYa hU hcons hCI hb hOverlap).1

/-- Upper confounder bound on an arbitrary measurable confounder space `𝒰` under marginal
conditional unconfoundedness $X \perp Y_a \mid U$, counterfactual consistency, and confounder-law
overlap: $p(Y_a = y \mid X = b) \le M_a$. -/
theorem condProb_Y_le_saEssMaxY_of_condIndepFun {𝒰 : Type*} [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool} {U : Ω → 𝒰}
    (a b : Bool) {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X)
    (hYa : Measurable (Y a)) (hU : Measurable U) (hcons : Yobs = realizedOutcome X Y)
    (hCI : X ⟂ᵢ[U, hU; μ] Y a) (hb : 0 < probObsX X b μ)
    (hOverlap : (μ.restrict {ω | X ω = b}).map U ≪ (μ.restrict {ω | X ω = a}).map U) :
    condProb (Y a) X true b μ ≤ saEssMaxY X Yobs U a μ :=
  (saBounds_condProb_Y_ess_of_condIndepFun a b hX hYa hU hcons hCI hb hOverlap).2

/-- Sensitivity bounds for $p(\text{immunity})$ on an arbitrary measurable (including continuous)
confounder space `𝒰`, under marginal conditional unconfoundedness $X \perp Y_a \mid U$,
consistency, and mutual overlap between the arm-conditioned confounder laws. -/
theorem saImmunity_ess_bounds_of_condIndepFun {𝒰 : Type*} [StandardBorelSpace Ω]
    [MeasurableSpace 𝒰] {X : Ω → Bool} {Y : Bool → Ω → Bool} {Yobs : Ω → Bool} {U : Ω → 𝒰}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : Measurable X) (hY₀ : Measurable (Y false))
    (hY₁ : Measurable (Y true)) (hU : Measurable U) (hcons : Yobs = realizedOutcome X Y)
    (hCI : ∀ a, X ⟂ᵢ[U, hU; μ] Y a) (hXt : 0 < probObsX X true μ) (hXf : 0 < probObsX X false μ)
    (hOverlap : ∀ a, (μ.restrict {ω | X ω = !a}).map U ≪ (μ.restrict {ω | X ω = a}).map U) :
    saImmunityLower X Yobs (saEssMinY X Yobs U true μ) (saEssMinY X Yobs U false μ) μ ≤
        probImmunity Y μ ∧
      probImmunity Y μ ≤
        saImmunityUpper X Yobs (saEssMaxY X Yobs U true μ) (saEssMaxY X Yobs U false μ) μ :=
  ⟨saImmunityLower_le_probImmunity hX hY₀ hY₁ hcons
      (saEssMinY_le_condProb_Y_of_condIndepFun _ _ hX hY₁ hU hcons (hCI _) hXf (hOverlap _))
      (saEssMinY_le_condProb_Y_of_condIndepFun _ _ hX hY₀ hU hcons (hCI _) hXt (hOverlap _)),
    probImmunity_le_saImmunityUpper hX hY₀ hY₁ hcons
      (condProb_Y_le_saEssMaxY_of_condIndepFun _ _ hX hY₁ hU hcons (hCI _) hXf (hOverlap _))
      (condProb_Y_le_saEssMaxY_of_condIndepFun _ _ hX hY₀ hU hcons (hCI _) hXt (hOverlap _))⟩

/-- On a finite discrete confounder alphabet, pointwise stratum positivity implies absolute
continuity between the arm-conditioned confounder laws. -/
theorem map_restrict_absolutelyContinuous_of_pos {𝒰 : Type*} [Finite 𝒰] [MeasurableSpace 𝒰]
    [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {U : Ω → 𝒰} (a b : Bool) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hU : Measurable U)
    (hpos : ∀ u : 𝒰, μ.real {ω | X ω = b ∧ U ω = u} ≠ 0 → μ.real {ω | X ω = a ∧ U ω = u} ≠ 0) :
    (μ.restrict {ω | X ω = b}).map U ≪ (μ.restrict {ω | X ω = a}).map U := by
  have := Fintype.ofFinite 𝒰
  intro S hSa
  have hSb0 : ∀ u ∈ S, ((μ.restrict {ω | X ω = b}).map U) {u} = 0 := by
    intro u hu; by_contra hne
    have hna := hpos u fun hb0 ↦ hne <| by
      rw [Measure.map_apply hU (measurableSet_singleton u),
        Measure.restrict_apply (hU .of_discrete),
        show U ⁻¹' {u} ∩ {ω | X ω = b} = {ω | X ω = b ∧ U ω = u} by ext; simp [and_comm]]
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using hb0
    have hS0 : ((μ.restrict {ω | X ω = a}).map U) {u} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hu) hSa
    rw [Measure.map_apply hU (measurableSet_singleton u),
      Measure.restrict_apply (hU .of_discrete),
      show U ⁻¹' {u} ∩ {ω | X ω = a} = {ω | X ω = a ∧ U ω = u} by ext; simp [and_comm]] at hS0
    exact hna (by simp [Measure.real, hS0])
  rw [← Set.biUnion_of_singleton S]; have := Set.toFinite S
  refine le_antisymm ?_ zero_le
  calc ((μ.restrict {ω | X ω = b}).map U) (⋃ u ∈ S, {u})
      ≤ ∑' u : S, ((μ.restrict {ω | X ω = b}).map U) {u.1} := by
          rw [Set.biUnion_eq_iUnion]; exact measure_iUnion_le _
    _ = 0 := by simp [hSb0]

private theorem saCondProbU_eq_condEventProb_of_finite {𝒰 : Type*}
    [MeasurableSpace 𝒰] [MeasurableSingletonClass 𝒰] {X Yobs : Ω → Bool} {U : Ω → 𝒰}
    (a : Bool) {μ : Measure Ω} [IsFiniteMeasure μ] (hU : Measurable U) {u : 𝒰}
    (hu : 0 < μ.real {ω | X ω = a ∧ U ω = u}) :
    saCondProbU X Yobs U a μ u =
      condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ := by
  have hνu : ((μ.restrict {ω | X ω = a}).map U).real {u} = μ.real {ω | X ω = a ∧ U ω = u} := by
    rw [Measure.real, Measure.real, Measure.map_apply hU (measurableSet_singleton u),
      Measure.restrict_apply (hU (measurableSet_singleton u))]
    congr 2; ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
  have hρu : ((μ.restrict {ω | X ω = a ∧ Yobs ω = true}).map U).real {u} =
      μ.real ({ω | Yobs ω = true} ∩ {ω | X ω = a ∧ U ω = u}) := by
    rw [Measure.real, Measure.real, Measure.map_apply hU (measurableSet_singleton u),
      Measure.restrict_apply (hU (measurableSet_singleton u))]
    congr 2; ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
  have hint := setIntegral_saCondProbU X Yobs U a μ hU {u}
  rw [integral_singleton, smul_eq_mul, hνu, hρu] at hint
  rw [condEventProb_def, eq_div_iff hu.ne', mul_comm, hint]

private theorem ae_pos_of_finite_nuArm {𝒰 : Type*} [Finite 𝒰] [MeasurableSpace 𝒰]
    [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {U : Ω → 𝒰} (a : Bool) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hU : Measurable U) :
    ∀ᵐ u ∂((μ.restrict {ω | X ω = a}).map U), 0 < μ.real {ω | X ω = a ∧ U ω = u} := by
  have := Fintype.ofFinite 𝒰; rw [ae_iff]
  have hsub : {u : 𝒰 | ¬ (0 < μ.real {ω | X ω = a ∧ U ω = u})} ⊆
      ⋃ u ∈ Finset.univ.filter (fun u ↦ μ.real {ω | X ω = a ∧ U ω = u} = 0), {u} := by
    intro u hu; simp only [Set.mem_ofPred_eq, not_lt] at hu
    simp [le_antisymm hu measureReal_nonneg]
  refine le_antisymm ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_))
    zero_le
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rw [Measure.map_apply hU (measurableSet_singleton u),
    Measure.restrict_apply (hU (measurableSet_singleton u)),
    show U ⁻¹' {u} ∩ {ω | X ω = a} = {ω | X ω = a ∧ U ω = u} by ext; simp [and_comm]]
  simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using hu

private theorem nuArm_singleton_pos {𝒰 : Type*} [MeasurableSpace 𝒰]
    [MeasurableSingletonClass 𝒰] {X : Ω → Bool} {U : Ω → 𝒰} (a : Bool) {μ : Measure Ω}
    (hU : Measurable U) {u : 𝒰} (hu : 0 < μ.real {ω | X ω = a ∧ U ω = u}) :
    0 < ((μ.restrict {ω | X ω = a}).map U) {u} := by
  rw [Measure.map_apply hU (measurableSet_singleton u),
    Measure.restrict_apply (hU (measurableSet_singleton u)),
    show U ⁻¹' {u} ∩ {ω | X ω = a} = {ω | X ω = a ∧ U ω = u} by ext; simp [and_comm]]
  exact (ENNReal.toReal_pos_iff.mp hu).1

/-- On a finite discrete confounder alphabet with `0 < probObsX X a μ`, `saEssMinY` agrees with
the discrete infimum `saMinY`. -/
theorem saEssMinY_eq_saMinY {𝒰 : Type*} [Finite 𝒰] [MeasurableSpace 𝒰]
    [MeasurableSingletonClass 𝒰] {X Yobs : Ω → Bool} {U : Ω → 𝒰} (a : Bool) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hU : Measurable U) (ha : 0 < probObsX X a μ) :
    saEssMinY X Yobs U a μ = saMinY X Yobs U a μ := by
  have := Fintype.ofFinite 𝒰
  have : NeZero ((μ.restrict {ω | X ω = a}).map U) := ⟨map_restrict_arm_ne_zero a hU ha.ne'⟩
  have hb : BddBelow {r | ∃ u : 𝒰, 0 < μ.real {ω | X ω = a ∧ U ω = u} ∧
      r = condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ} :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ condEventProb_nonneg _ _ μ⟩
  refine le_antisymm ?_ ?_
  · rw [saMinY_def]; refine le_csInf ?_ ?_
    · obtain ⟨u, hu⟩ := (ae_pos_of_finite_nuArm a (μ := μ) hU (X := X)).exists
      exact ⟨_, u, hu, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [← saCondProbU_eq_condEventProb_of_finite a hU hu]
      have hbad : (μ.restrict {ω | X ω = a}).map U
          {v | saCondProbU X Yobs U a μ v < saEssMinY X Yobs U a μ} = 0 := by
        simpa [ae_iff, not_le] using saEssMinY_ae_le a hU ha.ne' (Yobs := Yobs)
      by_contra hlt; rw [not_le] at hlt
      exact (nuArm_singleton_pos a hU hu).ne' <| le_antisymm
        ((measure_mono (Set.singleton_subset_iff.mpr hlt)).trans_eq hbad) zero_le
  · simp only [saEssMinY_def, ha.ne', ↓reduceIte]
    refine le_essInf_of_ae_le (saMinY X Yobs U a μ) ?_
      (Filter.isCoboundedUnder_ge_of_eventually_le _ (saCondProbU_ae_le_one X Yobs U hU a μ))
    filter_upwards [ae_pos_of_finite_nuArm a hU] with u hu
    rw [saCondProbU_eq_condEventProb_of_finite a hU hu, saMinY_def]; exact csInf_le hb ⟨u, hu, rfl⟩

/-- On a finite discrete confounder alphabet with `0 < probObsX X a μ`, `saEssMaxY` agrees with
the discrete supremum `saMaxY`. -/
theorem saEssMaxY_eq_saMaxY {𝒰 : Type*} [Finite 𝒰] [MeasurableSpace 𝒰]
    [MeasurableSingletonClass 𝒰] {X Yobs : Ω → Bool} {U : Ω → 𝒰} (a : Bool) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hU : Measurable U) (ha : 0 < probObsX X a μ) :
    saEssMaxY X Yobs U a μ = saMaxY X Yobs U a μ := by
  have := Fintype.ofFinite 𝒰
  have : NeZero ((μ.restrict {ω | X ω = a}).map U) := ⟨map_restrict_arm_ne_zero a hU ha.ne'⟩
  have hb : BddAbove {r | ∃ u : 𝒰, 0 < μ.real {ω | X ω = a ∧ U ω = u} ∧
      r = condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ} :=
    ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ condEventProb_le_one _ _ μ⟩
  refine le_antisymm ?_ ?_
  · simp only [saEssMaxY_def, ha.ne', ↓reduceIte]
    refine essSup_le_of_ae_le (saMaxY X Yobs U a μ) ?_
      (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ ENNReal.toReal_nonneg)
    filter_upwards [ae_pos_of_finite_nuArm a hU] with u hu
    rw [saCondProbU_eq_condEventProb_of_finite a hU hu, saMaxY_def]; exact le_csSup hb ⟨u, hu, rfl⟩
  · rw [saMaxY_def]; refine csSup_le ?_ ?_
    · obtain ⟨u, hu⟩ := (ae_pos_of_finite_nuArm a (μ := μ) hU (X := X)).exists
      exact ⟨_, u, hu, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [← saCondProbU_eq_condEventProb_of_finite a hU hu]
      have hbad : (μ.restrict {ω | X ω = a}).map U
          {v | saEssMaxY X Yobs U a μ < saCondProbU X Yobs U a μ v} = 0 := by
        simpa [ae_iff, not_le] using ae_le_saEssMaxY a hU ha.ne' (Yobs := Yobs)
      by_contra hlt; rw [not_le] at hlt
      exact (nuArm_singleton_pos a hU hu).ne' <| le_antisymm
        ((measure_mono (Set.singleton_subset_iff.mpr hlt)).trans_eq hbad) zero_le

end GeneralConfounderSensitivity

section InformativeRegions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lower-bound informative criterion under a finite measure and measurable $(X, Yobs)$:
`0 < saImmunityLower X Yobs mx mxp μ` holds iff $p(x') m_x - p(x', y') > 0$ or
$p(x) m_{x'} - p(x, y') > 0$. -/
theorem saImmunityLower_pos_iff {X Yobs : Ω → Bool} {mx mxp : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs) :
    0 < saImmunityLower X Yobs mx mxp μ ↔
      0 < probObsX X false μ * mx - probJoint X Yobs false false μ ∨
        0 < probObsX X true μ * mxp - probJoint X Yobs true false μ := by
  rw [saImmunityLower_def]; simp only [lt_max_iff, lt_self_iff_false, false_or]
  refine ⟨?_, fun h ↦ h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)⟩
  rintro (h | h | h)
  · by_contra hno; rw [not_or, not_lt, not_lt] at hno
    linarith [probObsY_eq_probJoint_add (X := X) (Yobs := Yobs) false (μ := μ) hX hYobs]
  exacts [Or.inl h, Or.inr h]

/-- Sharp lower informative region: under a finite measure, measurable $(X, Yobs)$, positive
treatment probabilities $p(x), p(x') > 0$, $m_x \le p(y \mid x)$, and $m_{x'} \le p(y \mid x')$,
`0 < saImmunityLower X Yobs mx mxp μ` iff $p(y' \mid x') < m_x \le p(y \mid x)$ or
$p(y' \mid x) < m_{x'} \le p(y \mid x')$. -/
theorem saImmunityLower_pos_iff_condProb {X Yobs : Ω → Bool} {mx mxp : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs)
    (hXt : 0 < probObsX X true μ) (hXf : 0 < probObsX X false μ)
    (hmx : mx ≤ condProb Yobs X true true μ) (hmxp : mxp ≤ condProb Yobs X true false μ) :
    0 < saImmunityLower X Yobs mx mxp μ ↔
      (condProb Yobs X false false μ < mx ∧ mx ≤ condProb Yobs X true true μ) ∨
        (condProb Yobs X false true μ < mxp ∧ mxp ≤ condProb Yobs X true false μ) := by
  simp only [saImmunityLower_pos_iff hX hYobs, hmx, hmxp, and_true]
  rw [condProb_def, condProb_def, div_lt_iff₀ hXf, div_lt_iff₀ hXt]
  exact or_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)

/-- Under a finite measure and measurable $(X, Yobs)$, the sensitivity lower bound vanishes at
the left endpoint $(m_x, m_{x'}) = (0, p(y' \mid x))$. -/
theorem saImmunityLower_eq_zero_at_left_endpoint {X Yobs : Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs) :
    saImmunityLower X Yobs 0 (condProb Yobs X false true μ) μ = 0 := by
  have := condProb_mul_obsX X Yobs false true μ
  have := probObsY_eq_probJoint_add (X := X) (Yobs := Yobs) false (μ := μ) hX hYobs
  have := probJoint_nonneg X Yobs false false μ
  refine le_antisymm ?_ (saImmunityLower_nonneg _ _ _ _ _)
  rw [saImmunityLower_def]; refine max_le le_rfl (max_le ?_ (max_le ?_ ?_)) <;> nlinarith

/-- Under a finite measure, $p(x) > 0$, and $p(y' \mid x) < p(y \mid x')$, the sensitivity
lower bound is strictly positive at the right endpoint $(m_x, m_{x'}) = (0, p(y \mid x'))$. -/
theorem saImmunityLower_pos_at_right_endpoint {X Yobs : Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hXt : 0 < probObsX X true μ)
    (hlt : condProb Yobs X false true μ < condProb Yobs X true false μ) :
    0 < saImmunityLower X Yobs 0 (condProb Yobs X true false μ) μ := by
  have := condProb_mul_obsX X Yobs false true μ; rw [saImmunityLower_def]
  exact lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_right (by nlinarith)))

/-- Upper-bound informative criterion under a finite measure and measurable $(X, Yobs)$:
`saImmunityUpper X Yobs Mx Mxp μ < probObsY Yobs true μ` iff $p(x, y) + p(x') M_x < p(y)$ or
$p(x', y) + p(x) M_{x'} < p(y)$. -/
theorem saImmunityUpper_lt_probObsY_iff {X Yobs : Ω → Bool} {Mx Mxp : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs) :
    saImmunityUpper X Yobs Mx Mxp μ < probObsY Yobs true μ ↔
      probJoint X Yobs true true μ + probObsX X false μ * Mx < probObsY Yobs true μ ∨
        probJoint X Yobs false true μ + probObsX X true μ * Mxp < probObsY Yobs true μ := by
  rw [saImmunityUpper_def]; simp only [min_lt_iff, lt_self_iff_false, or_false]
  refine ⟨?_, fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl)⟩
  rintro (h | h | h)
  · exact Or.inl h
  · exact Or.inr h
  · by_contra hno; rw [not_or, not_lt, not_lt] at hno
    linarith [probObsY_eq_probJoint_add (X := X) (Yobs := Yobs) true (μ := μ) hX hYobs]

/-- Sharp pointwise upper informative criterion under a finite measure, measurable $(X, Yobs)$,
and positive treatment probabilities $p(x), p(x') > 0$:
`saImmunityUpper X Yobs Mx Mxp μ < probObsY Yobs true μ` iff
$M_x < p(y \mid x')$ or $M_{x'} < p(y \mid x)$. -/
theorem saImmunityUpper_lt_probObsY_iff_condProb {X Yobs : Ω → Bool} {Mx Mxp : ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs)
    (hXt : 0 < probObsX X true μ) (hXf : 0 < probObsX X false μ) :
    saImmunityUpper X Yobs Mx Mxp μ < probObsY Yobs true μ ↔
      Mx < condProb Yobs X true false μ ∨ Mxp < condProb Yobs X true true μ := by
  rw [saImmunityUpper_lt_probObsY_iff hX hYobs,
    probObsY_eq_probJoint_add (X := X) (Yobs := Yobs) true (μ := μ) hX hYobs,
    condProb_def, condProb_def, lt_div_iff₀ hXf, lt_div_iff₀ hXt]
  exact or_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)

/-- Sharp pointwise upper informative region under a finite measure, measurable $(X, Yobs)$,
$p(x), p(x') > 0$, $p(y \mid x) \le M_x$, and $p(y \mid x') \le M_{x'}$:
`saImmunityUpper X Yobs Mx Mxp μ < probObsY Yobs true μ` iff
$p(y \mid x) \le M_x < p(y \mid x')$ or $p(y \mid x') \le M_{x'} < p(y \mid x)$. -/
theorem saImmunityUpper_lt_probObsY_iff_possibleRegion {X Yobs : Ω → Bool} {Mx Mxp : ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs)
    (hXt : 0 < probObsX X true μ) (hXf : 0 < probObsX X false μ)
    (hMx : condProb Yobs X true true μ ≤ Mx) (hMxp : condProb Yobs X true false μ ≤ Mxp) :
    saImmunityUpper X Yobs Mx Mxp μ < probObsY Yobs true μ ↔
      (condProb Yobs X true true μ ≤ Mx ∧ Mx < condProb Yobs X true false μ) ∨
        (condProb Yobs X true false μ ≤ Mxp ∧ Mxp < condProb Yobs X true true μ) := by
  rw [saImmunityUpper_lt_probObsY_iff_condProb hX hYobs hXt hXf]; simp only [hMx, hMxp, true_and]

/-- Existential upper informative characterization under a finite measure, measurable $(X, Yobs)$,
and $p(x), p(x') > 0$: there exists $(M_x, M_{x'}) \in [p(y \mid x), 1] \times [p(y \mid x'), 1]$
with `saImmunityUpper X Yobs Mx Mxp μ < probObsY Yobs true μ` iff
$p(y \mid x) \ne p(y \mid x')$. -/
theorem exists_saImmunityUpper_lt_probObsY_iff {X Yobs : Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs)
    (hXt : 0 < probObsX X true μ) (hXf : 0 < probObsX X false μ) :
    (∃ Mx Mxp, condProb Yobs X true true μ ≤ Mx ∧ Mx ≤ 1 ∧
        condProb Yobs X true false μ ≤ Mxp ∧ Mxp ≤ 1 ∧
        saImmunityUpper X Yobs Mx Mxp μ < probObsY Yobs true μ) ↔
      condProb Yobs X true true μ ≠ condProb Yobs X true false μ := by
  have hiff (Mx Mxp) :=
    saImmunityUpper_lt_probObsY_iff_condProb (Mx := Mx) (Mxp := Mxp) hX hYobs hXt hXf
  refine ⟨fun ⟨_, _, hMx, _, hMxp, _, hlt⟩ heq ↦ by
      rcases (hiff _ _).mp hlt with h | h <;> linarith, fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, 1, le_rfl, condProb_le_one _ _ _ _ μ, condProb_le_one _ _ _ _ μ, le_rfl,
      (hiff _ _).mpr (Or.inl h)⟩
  · exact ⟨1, _, condProb_le_one _ _ _ _ μ, le_rfl, le_rfl, condProb_le_one _ _ _ _ μ,
      (hiff _ _).mpr (Or.inr h)⟩

/-- Under a finite measure, measurable $(X, Yobs)$, and $p(x), p(x') > 0$, at
$(M_x, M_{x'}) = (1, 1)$ one always has `saImmunityUpper X Yobs 1 1 μ = probObsY Yobs true μ`
(in particular even when $p(y \mid x) \ne p(y \mid x')$). -/
theorem saImmunityUpper_one_one_eq_probObsY {X Yobs : Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs)
    (hXt : 0 < probObsX X true μ) (hXf : 0 < probObsX X false μ) :
    saImmunityUpper X Yobs 1 1 μ = probObsY Yobs true μ := by
  refine le_antisymm (saImmunityUpper_le_probObsY _ _ _ _ _) (not_lt.mp fun hlt ↦ ?_)
  rcases (saImmunityUpper_lt_probObsY_iff_condProb hX hYobs hXt hXf).mp hlt with h | h <;>
    linarith [condProb_le_one Yobs X true false μ, condProb_le_one Yobs X true true μ]

/-- Under a finite measure, measurable $(X, Yobs)$, and $p(x), p(x') > 0$, when
$p(y \mid x) = p(y \mid x')$, `saImmunityUpper X Yobs Mx Mxp μ = probObsY Yobs true μ` for all
$M_x \ge p(y \mid x)$ and $M_{x'} \ge p(y \mid x')$. -/
theorem saImmunityUpper_eq_probObsY_of_condProb_eq {X Yobs : Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : Measurable X) (hYobs : Measurable Yobs)
    (hXt : 0 < probObsX X true μ) (hXf : 0 < probObsX X false μ)
    (heq : condProb Yobs X true true μ = condProb Yobs X true false μ) {Mx Mxp : ℝ}
    (hMx : condProb Yobs X true true μ ≤ Mx) (hMxp : condProb Yobs X true false μ ≤ Mxp) :
    saImmunityUpper X Yobs Mx Mxp μ = probObsY Yobs true μ := by
  refine le_antisymm (saImmunityUpper_le_probObsY _ _ _ _ _) (not_lt.mp fun hlt ↦ ?_)
  rcases (saImmunityUpper_lt_probObsY_iff_condProb hX hYobs hXt hXf).mp hlt with h | h <;>
    linarith

end InformativeRegions

section WitnessesAndCounterexamples

open scoped ENNReal NNReal

private noncomputable def bool3Measure (w : Bool × Bool × Bool → ℝ≥0) :
    Measure (Bool × Bool × Bool) := Measure.sum fun p ↦ (w p : ℝ≥0∞) • Measure.dirac p
private theorem bool3Measure_apply (w : Bool × Bool × Bool → ℝ≥0)
    (S : Set (Bool × Bool × Bool)) :
    bool3Measure w S = ∑ p : Bool × Bool × Bool, S.indicator (fun p ↦ (w p : ℝ≥0∞)) p := by
  classical
  rw [bool3Measure, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    by_cases h : p ∈ S <;> simp [h]
private instance instIsFiniteMeasureBool3Measure (w : Bool × Bool × Bool → ℝ≥0) :
    IsFiniteMeasure (bool3Measure w) :=
  ⟨by rw [bool3Measure_apply]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩
private theorem isProbabilityMeasure_bool3Measure {w : Bool × Bool × Bool → ℝ≥0}
    (hw : ∑ p : Bool × Bool × Bool, (w p : ℝ) = 1) : IsProbabilityMeasure (bool3Measure w) :=
  ⟨by rw [bool3Measure_apply, ← ENNReal.toReal_eq_one_iff,
    ENNReal.toReal_sum fun _ _ ↦ by simp]; simpa using hw⟩
private theorem bool3Measure_real (w : Bool × Bool × Bool → ℝ≥0)
    (S : Set (Bool × Bool × Bool)) :
    (bool3Measure w).real S =
      ∑ p : Bool × Bool × Bool, S.indicator (fun p ↦ (w p : ℝ)) p := by
  classical
  rw [measureReal_def, bool3Measure_apply,
    ENNReal.toReal_sum fun p _ ↦ by by_cases h : p ∈ S <;> simp [h]]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : p ∈ S <;> simp [h]
private theorem integral_bool3Measure (w : Bool × Bool × Bool → ℝ≥0)
    (f : Bool × Bool × Bool → ℝ) :
    ∫ p, f p ∂(bool3Measure w) = ∑ p : Bool × Bool × Bool, (w p : ℝ) * f p := by
  rw [integral_fintype (f := f) Integrable.of_finite]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [bool3Measure_real, Finset.sum_eq_single p] <;> simp_all [smul_eq_mul]
private def X3 : Bool × Bool × Bool → Bool := fun p ↦ p.2.1
private def U3 : Bool × Bool × Bool → Bool := Prod.fst
private def UB3 : Bool × Bool × Bool → Bool × Bool := fun p ↦ (p.1, p.2.2)

private theorem bool3_isUnconfounded {wU : Bool → ℝ≥0} {wX wB : Bool → Bool → ℝ≥0}
    (hwX : ∀ u, ∑ x : Bool, (wX u x : ℝ) = 1) {Y : Bool → Bool × Bool × Bool → Bool}
    (hYind : ∀ a u x₁ x₂ b, Y a (u, x₁, b) = Y a (u, x₂, b)) :
    let w : Bool × Bool × Bool → ℝ≥0 := fun p ↦ wU p.1 * wX p.1 p.2.1 * wB p.1 p.2.2
    IsUnconfounded X3 (Y false) (Y true) (MeasurableSpace.comap U3 inferInstance)
      Measurable.of_discrete.comap_le (bool3Measure w) := by
  intro w; let μ := bool3Measure w
  have hmU_UB : MeasurableSpace.comap U3 inferInstance ≤
      MeasurableSpace.comap UB3 inferInstance := by
    rw [show U3 = Prod.fst ∘ UB3 from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hY_le : MeasurableSpace.comap (fun p ↦ (Y false p, Y true p)) inferInstance ≤
      MeasurableSpace.comap UB3 inferInstance := by
    rw [show (fun p ↦ (Y false p, Y true p)) = (fun q : Bool × Bool ↦
        (Y false (q.1, true, q.2), Y true (q.1, true, q.2))) ∘ UB3 from funext fun p ↦
      Prod.ext (hYind _ _ _ _ _) (hYind _ _ _ _ _), ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  rw [isUnconfounded_iff]; refine condIndep_of_condIndep_of_le_right (CondIndep.symm ?_) hY_le
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq Measurable.of_discrete.comap_le
    Measurable.of_discrete.comap_le Measurable.of_discrete.comap_le ?_
  rintro H ⟨A, _, rfl⟩
  classical
  let g' : Bool → ℝ := fun u ↦ ∑ x : Bool, (wX u x : ℝ) * if x ∈ A then 1 else 0
  let g : Bool × Bool × Bool → ℝ := fun p ↦ g' p.1
  have hg_m : Measurable[MeasurableSpace.comap U3 inferInstance] g :=
    (Measurable.of_discrete (f := g')).comp (comap_measurable U3)
  have h1 : g =ᵐ[μ] μ[(X3 ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap UB3 inferInstance] := by
    refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
      Measurable.of_discrete Integrable.of_finite Integrable.of_finite
      (hg_m.mono hmU_UB le_rfl).stronglyMeasurable.aestronglyMeasurable fun ⟨u, b⟩ ↦ ?_
    rw [← integral_indicator MeasurableSet.of_discrete,
      ← integral_indicator MeasurableSet.of_discrete,
      integral_bool3Measure, integral_bool3Measure]
    have hxu := hwX u; simp only [Fintype.sum_bool] at hxu
    cases u <;> cases b <;>
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Set.indicator_apply, Set.mem_preimage,
        Set.mem_singleton_iff, Prod.mk.injEq, X3, UB3, w, NNReal.coe_mul, g,
        Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, ite_false, ite_true,
        add_zero, zero_add, mul_zero]
      calc _ = (wU _ : ℝ) * (wB _ _ : ℝ) * g' _ *
          ((wX _ true : ℝ) + (wX _ false : ℝ)) := by ring
        _ = _ := by rw [hxu, mul_one]; simp only [g', Fintype.sum_bool]; ring
  have h2 : μ[(X3 ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap U3 inferInstance] =ᵐ[μ] g :=
    (condExp_condExp_of_le (μ := μ) hmU_UB Measurable.of_discrete.comap_le).symm.trans <| by
      have hc := condExp_congr_ae (m := MeasurableSpace.comap U3 inferInstance) h1.symm
      rwa [condExp_of_stronglyMeasurable Measurable.of_discrete.comap_le hg_m.stronglyMeasurable
        Integrable.of_finite] at hc
  rw [sup_of_le_left hmU_UB]; exact h1.symm.trans h2.symm

private theorem saMin_saMax_bool3 {X Yobs U : Bool × Bool × Bool → Bool} (a : Bool)
    {μ : Measure (Bool × Bool × Bool)} [IsFiniteMeasure μ]
    (hpos : ∀ u, 0 < μ.real {ω | X ω = a ∧ U ω = u}) {r0 r1 : ℝ}
    (h0 : condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = false} μ = r0)
    (h1 : condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = true} μ = r1) :
    saMinY X Yobs U a μ = min r0 r1 ∧ saMaxY X Yobs U a μ = max r0 r1 := by
  have hmem (u) : condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = u} μ ∈
      {r | ∃ v : Bool, 0 < μ.real {ω | X ω = a ∧ U ω = v} ∧
        r = condEventProb {ω | Yobs ω = true} {ω | X ω = a ∧ U ω = v} μ} := ⟨u, hpos u, rfl⟩
  refine ⟨le_antisymm (le_min (h0 ▸ ?_) (h1 ▸ ?_)) (le_csInf ⟨_, hmem false⟩ ?_),
    le_antisymm (csSup_le ⟨_, hmem false⟩ ?_) (max_le (h0 ▸ ?_) (h1 ▸ ?_))⟩
  all_goals first
    | (intro _ ⟨u, _, hr⟩; cases u <;> simp [hr, h0, h1])
    | (rw [saMinY_def]; exact csInf_le ⟨0, fun _ ⟨_, _, r⟩ ↦ r ▸ condEventProb_nonneg _ _ _⟩
        (hmem _))
    | (rw [saMaxY_def]; exact le_csSup ⟨1, fun _ ⟨_, _, r⟩ ↦ r ▸ condEventProb_le_one _ _ _⟩
        (hmem _))

private noncomputable def wX1 : Bool → Bool → ℝ≥0 := fun u x ↦
  if u then (if x then 3 / 4 else 1 / 4) else (if x then 1 / 4 else 3 / 4)
private noncomputable def wB1 : Bool → Bool → ℝ≥0 := fun u b ↦
  if u then 1 / 2 else (if b then 3 / 4 else 1 / 4)
private noncomputable def μ1 : Measure (Bool × Bool × Bool) :=
  bool3Measure fun p ↦ (1 / 2 : ℝ≥0) * wX1 p.1 p.2.1 * wB1 p.1 p.2.2
private def Y1 : Bool → Bool × Bool × Bool → Bool :=
  fun a p ↦ if p.1 then (if a then true else p.2.2) else p.2.2
private instance instProbMeasureμ1 : IsProbabilityMeasure μ1 := isProbabilityMeasure_bool3Measure
  (by simp only [Fintype.sum_prod_type, Fintype.sum_bool, wX1, wB1]; norm_num)
private theorem isUnconfounded_μ1 : IsUnconfounded X3 (Y1 false) (Y1 true)
    (MeasurableSpace.comap U3 inferInstance) Measurable.of_discrete.comap_le μ1 :=
  bool3_isUnconfounded (wU := fun _ ↦ 1 / 2) (wX := wX1) (wB := wB1) (Y := Y1)
    (fun u ↦ by cases u <;> simp [wX1] <;> norm_num) (fun _ _ _ _ _ ↦ rfl)
private theorem μ1_values : probObsX X3 true μ1 = 1 / 2 ∧ probObsX X3 false μ1 = 1 / 2 ∧
    probJoint X3 (realizedOutcome X3 Y1) true true μ1 = 15 / 32 ∧
    probJoint X3 (realizedOutcome X3 Y1) true false μ1 = 1 / 32 ∧
    probJoint X3 (realizedOutcome X3 Y1) false true μ1 = 11 / 32 ∧
    probJoint X3 (realizedOutcome X3 Y1) false false μ1 = 5 / 32 ∧
    probObsY (realizedOutcome X3 Y1) true μ1 = 13 / 16 ∧
    probObsY (realizedOutcome X3 Y1) false μ1 = 3 / 16 ∧ probImmunity Y1 μ1 = 5 / 8 := by
  simp only [probObsX_def, probJoint_def, probObsY_def, probImmunity_def, immuneSet_def,
    bool3Measure_real, Set.indicator_apply, Set.mem_ofPred_eq, Fintype.sum_prod_type,
    Fintype.sum_bool, X3, Y1, realizedOutcome_apply, wX1, wB1, μ1]; norm_num
private theorem μ1_pos (a u : Bool) : 0 < μ1.real {ω | X3 ω = a ∧ U3 ω = u} := by
  rw [μ1, bool3Measure_real]; cases a <;> cases u <;>
    simp [Set.indicator_apply, Fintype.sum_prod_type, X3, U3, wX1, wB1] <;> norm_num

/-- Non-vacuity witness on `Bool × Bool × Bool`: a consistent, conditionally unconfounded
probability space with full stratum positivity in which `0 < saImmunityLower`,
`saImmunityLower ≤ probImmunity Y μ ≤ saImmunityUpper`, and
`saImmunityUpper < probObsY Yobs true μ` for `(saMinY, saMaxY)`. -/
theorem sensitivity_nonvacuity_witness :
    ∃ (μ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X U : Bool × Bool × Bool → Bool) (Y : Bool → Bool × Bool × Bool → Bool)
      (Yobs : Bool × Bool × Bool → Bool) (hU : Measurable U), Measurable X ∧
      Measurable (Y false) ∧ Measurable (Y true) ∧ Yobs = realizedOutcome X Y ∧
      (∀ a u, 0 < μ.real {ω | X ω = a ∧ U ω = u}) ∧ IsUnconfounded X (Y false) (Y true)
        (MeasurableSpace.comap U inferInstance) hU.comap_le μ ∧
      0 < saImmunityLower X Yobs (saMinY X Yobs U true μ) (saMinY X Yobs U false μ) μ ∧
      saImmunityLower X Yobs (saMinY X Yobs U true μ) (saMinY X Yobs U false μ) μ ≤
        probImmunity Y μ ∧ probImmunity Y μ ≤
        saImmunityUpper X Yobs (saMaxY X Yobs U true μ) (saMaxY X Yobs U false μ) μ ∧
      saImmunityUpper X Yobs (saMaxY X Yobs U true μ) (saMaxY X Yobs U false μ) μ <
        probObsY Yobs true μ := by
  obtain ⟨hXt, hXf, h11, h10, h01, h00, hY, hYf, hImm⟩ := μ1_values
  have hstr (a u : Bool) : condEventProb {ω | realizedOutcome X3 Y1 ω = true}
      {ω | X3 ω = a ∧ U3 ω = u} μ1 =
      if a then (if u then 1 else 3 / 4) else (if u then 1 / 2 else 3 / 4) := by
    rw [condEventProb_def, μ1, bool3Measure_real, bool3Measure_real]; cases a <;> cases u <;>
      simp [Set.indicator_apply, Fintype.sum_prod_type, X3, U3, Y1, realizedOutcome_apply,
        wX1, wB1] <;> norm_num
  have hT := saMin_saMax_bool3 true (μ1_pos true) (hstr true false) (hstr true true)
  have hF := saMin_saMax_bool3 false (μ1_pos false) (hstr false false) (hstr false true)
  refine ⟨μ1, instProbMeasureμ1, X3, U3, Y1, realizedOutcome X3 Y1, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete, rfl, μ1_pos,
    isUnconfounded_μ1, by rw [hT.1, hT.2, hF.1, hF.2, saImmunityLower_def,
      saImmunityUpper_def, hXt, hXf, h11, h10, h01, h00, hY, hYf, hImm]; norm_num⟩

/-- Counterexample on `Bool × Bool × Bool`: on a consistent, conditionally unconfounded
probability space with full stratum positivity and $p(y' \mid x) < p(y \mid x')$, the
half-open condition $p(y' \mid x) \le m_{x'} < p(y \mid x')$ fails at both endpoints when
characterizing `0 < saImmunityLower X Yobs 0 mxp μ`. -/
theorem refute_lower_informative_region_boundary :
    ∃ (μ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X U : Bool × Bool × Bool → Bool) (Y : Bool → Bool × Bool × Bool → Bool)
      (Yobs : Bool × Bool × Bool → Bool) (hU : Measurable U), Measurable X ∧
      Measurable (Y false) ∧ Measurable (Y true) ∧ Yobs = realizedOutcome X Y ∧
      (∀ a u, 0 < μ.real {ω | X ω = a ∧ U ω = u}) ∧ IsUnconfounded X (Y false) (Y true)
        (MeasurableSpace.comap U inferInstance) hU.comap_le μ ∧
      condProb Yobs X false true μ < condProb Yobs X true false μ ∧
      (∃ mxp, condProb Yobs X false true μ ≤ mxp ∧ mxp < condProb Yobs X true false μ ∧
        saImmunityLower X Yobs 0 mxp μ = 0) ∧
      (∃ mxp, ¬ (condProb Yobs X false true μ ≤ mxp ∧ mxp < condProb Yobs X true false μ) ∧
        0 ≤ mxp ∧ mxp ≤ condProb Yobs X true false μ ∧ 0 < saImmunityLower X Yobs 0 mxp μ) := by
  obtain ⟨hXt, hXf, _, h10, h01, _, _, _, _⟩ := μ1_values
  have hlt : condProb (realizedOutcome X3 Y1) X3 false true μ1 <
      condProb (realizedOutcome X3 Y1) X3 true false μ1 := by
    rw [condProb_def, condProb_def, h10, h01, hXt, hXf]; norm_num
  refine ⟨μ1, instProbMeasureμ1, X3, U3, Y1, realizedOutcome X3 Y1, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete, rfl, μ1_pos,
    isUnconfounded_μ1, hlt, ⟨_, le_rfl, hlt,
      saImmunityLower_eq_zero_at_left_endpoint Measurable.of_discrete Measurable.of_discrete⟩,
    ⟨_, fun h ↦ lt_irrefl _ h.2, condProb_nonneg _ _ _ _ μ1, le_rfl,
      saImmunityLower_pos_at_right_endpoint (by rw [hXt]; norm_num) hlt⟩⟩

/-- Counterexample on `Bool × Bool × Bool`: on a consistent, conditionally unconfounded
probability space with full stratum positivity and $p(y \mid x) \ne p(y \mid x')$, there exist
$(M_x, M_{x'}) \in [p(y \mid x), 1] \times [p(y \mid x'), 1]$ such that
`saImmunityUpper X Yobs Mx Mxp μ = probObsY Yobs true μ`. -/
theorem refute_upper_informative_eq_possible_region :
    ∃ (μ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X U : Bool × Bool × Bool → Bool) (Y : Bool → Bool × Bool × Bool → Bool)
      (Yobs : Bool × Bool × Bool → Bool) (hU : Measurable U), Measurable X ∧
      Measurable (Y false) ∧ Measurable (Y true) ∧ Yobs = realizedOutcome X Y ∧
      (∀ a u, 0 < μ.real {ω | X ω = a ∧ U ω = u}) ∧ IsUnconfounded X (Y false) (Y true)
        (MeasurableSpace.comap U inferInstance) hU.comap_le μ ∧
      condProb Yobs X true true μ ≠ condProb Yobs X true false μ ∧
      ∃ Mx Mxp, condProb Yobs X true true μ ≤ Mx ∧ Mx ≤ 1 ∧
        condProb Yobs X true false μ ≤ Mxp ∧ Mxp ≤ 1 ∧
        saImmunityUpper X Yobs Mx Mxp μ = probObsY Yobs true μ := by
  obtain ⟨hXt, hXf, h11, _, h01, _, _, _, _⟩ := μ1_values
  refine ⟨μ1, instProbMeasureμ1, X3, U3, Y1, realizedOutcome X3 Y1, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete, rfl, μ1_pos,
    isUnconfounded_μ1, by rw [condProb_def, condProb_def, h11, h01, hXt, hXf]; norm_num,
    1, 1, condProb_le_one _ _ _ _ μ1, le_rfl, condProb_le_one _ _ _ _ μ1, le_rfl,
    saImmunityUpper_one_one_eq_probObsY Measurable.of_discrete Measurable.of_discrete
      (by rw [hXt]; norm_num) (by rw [hXf]; norm_num)⟩

/-- Counterexample on `Bool × Bool × Bool`: on a consistent, conditionally unconfounded
probability space with full stratum positivity and $p(y \mid x) = p(y \mid x')$, every
$(M_x, M_{x'})$ with $p(y \mid x) \le M_x$ and $p(y \mid x') \le M_{x'}$ satisfies
`saImmunityUpper X Yobs Mx Mxp μ = probObsY Yobs true μ`. -/
theorem refute_upper_always_informative :
    ∃ (μ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X U : Bool × Bool × Bool → Bool) (Y : Bool → Bool × Bool × Bool → Bool)
      (Yobs : Bool × Bool × Bool → Bool) (hU : Measurable U), Measurable X ∧
      Measurable (Y false) ∧ Measurable (Y true) ∧ Yobs = realizedOutcome X Y ∧
      (∀ a u, 0 < μ.real {ω | X ω = a ∧ U ω = u}) ∧ IsUnconfounded X (Y false) (Y true)
        (MeasurableSpace.comap U inferInstance) hU.comap_le μ ∧
      condProb Yobs X true true μ = condProb Yobs X true false μ ∧
      ∀ Mx Mxp, condProb Yobs X true true μ ≤ Mx → condProb Yobs X true false μ ≤ Mxp →
        saImmunityUpper X Yobs Mx Mxp μ = probObsY Yobs true μ := by
  let w2 : Bool × Bool × Bool → ℝ≥0 := fun _ ↦ (1 / 2 : ℝ≥0) * (1 / 2) * (1 / 2)
  let μ2 := bool3Measure w2
  let Y2 : Bool → Bool × Bool × Bool → Bool := fun a p ↦ if a then p.2.2 else xor p.1 p.2.2
  have hvals : probObsX X3 true μ2 = 1 / 2 ∧ probObsX X3 false μ2 = 1 / 2 ∧
      probJoint X3 (realizedOutcome X3 Y2) true true μ2 = 1 / 4 ∧
      probJoint X3 (realizedOutcome X3 Y2) false true μ2 = 1 / 4 := by
    simp [probObsX_def, probJoint_def, bool3Measure_real, Set.indicator_apply,
      Fintype.sum_prod_type, X3, Y2, realizedOutcome_apply, w2, μ2]; norm_num
  have heq : condProb (realizedOutcome X3 Y2) X3 true true μ2 =
      condProb (realizedOutcome X3 Y2) X3 true false μ2 := by
    rw [condProb_def, condProb_def, hvals.2.2.1, hvals.2.2.2, hvals.1, hvals.2.1]
  refine ⟨μ2, isProbabilityMeasure_bool3Measure (by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, w2]; norm_num),
    X3, U3, Y2, realizedOutcome X3 Y2, Measurable.of_discrete, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, rfl, fun a u ↦ by
      rw [bool3Measure_real]; cases a <;> cases u <;>
        simp [Set.indicator_apply, Fintype.sum_prod_type, X3, U3, w2],
    bool3_isUnconfounded (wU := fun _ ↦ 1 / 2) (wX := fun _ _ ↦ 1 / 2) (wB := fun _ _ ↦ 1 / 2)
      (Y := Y2) (fun _ ↦ by simp) (fun _ _ _ _ _ ↦ rfl),
    heq, fun Mx Mxp hMx hMxp ↦ saImmunityUpper_eq_probObsY_of_condProb_eq Measurable.of_discrete
      Measurable.of_discrete (by rw [hvals.1]; norm_num) (by rw [hvals.2.1]; norm_num)
      heq hMx hMxp⟩

end WitnessesAndCounterexamples

end

end Papers.arxiv_2309_11942
