module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Vasilis Tsilidis, "A novel comparison framework for epidemiological strategies applied to
   age-based restrictions versus horizontal lockdowns", arXiv:2312.01517,
   https://arxiv.org/abs/2312.01517. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01517.Strategy
public import Papers.arxiv_2312_01517.Comparison
public import Papers.arxiv_2312_01517.SveairModel
public import Papers.arxiv_2312_01517.SveairAnalysis
public import Papers.arxiv_2312_01517.CohortStrategy
public import Papers.arxiv_2312_01517.SarsParameters

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Cohort Comparison, Continuity, and SARS-CoV-2 Instantiation

Formalization of the analytical comparison theory (Section 3.4) of Bitsouni, Gialelis, and
Tsilidis, *A novel comparison framework for epidemiological strategies applied to age-based
restrictions versus horizontal lockdowns* (`arXiv:2312.01517`), proved under standard Lean axioms.

## Main declarations

* Cohort basic reproductive number and dominance: `cohortR0`, `cohortR0_def`,
  `cohortR0_eq_sveairMeasure`, `cohortR0_empty_empty`, `cohortR0_one_one`, `cohortR0_univ_empty`,
  `cohortR0_nonneg`, `cohortR0_mono_a`, `cohortR0_mono_b`, `cohortR0_antitone_cohorts`,
  `achievesGrade_cohortPair_mono`, `epidemiologicalCoverage_cohortPair_mono`, and dominance
  corollaries (`sixteen_dominance_younger_contact`, `sixteen_dominance_younger_testing`,
  `sixteen_dominance_cohort2_contact`, `sixteen_dominance_cohort2_testing`).
* Continuity and achievability-locus equivalence: `continuousAt_cohortR0`, `continuousOn_cohortR0`,
  `tendsto_cohortR0_diag_one`, `isPreconnected_image_cohortPairSubstrategy`,
  `achievesGrade_iff_matchesGrade_cohortPair`, `comparisonTable_eq_exactComparisonTable_sixteen`.
* Intended-domain SARS-CoV-2 instantiation and separation of comparison rules:
  `sarsFiveCohortPartition`, `sarsFiveCohortPartition_lifespan`,
  `sars_joint_intended_domain_nonvacuity`, `sarsBaselineEpidemic`,
  `sarsBaseline_isGradedStrategy_nonvacuity`, `sarsCutoff_cohortR0_row10_gt`, and
  `sars_erratum2_literal_vs_achieves`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2312_01517

/-! ### 1. Cohort Scale Properties, `cohortR0`, and Dominance -/

/-- When the contact scale factor is `1`, `contactScale` is identically `1`. -/
@[simp] theorem contactScale_one {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) (θ : ℝ) :
    contactScale Δ W 1 θ = 1 := by
  by_cases h : θ ∈ cohortUnion Δ W
  · exact contactScale_of_mem h
  · exact contactScale_of_not_mem h

/-- When the infectious-period factor is `1`, `removalScale` is identically `1`. -/
@[simp] theorem removalScale_one {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) (θ : ℝ) :
    removalScale Δ W 1 θ = 1 := by
  by_cases h : θ ∈ cohortUnion Δ W
  · rw [removalScale_of_mem h, div_one]
  · exact removalScale_of_not_mem h

/-- Unit scaling `(a, b) = (1, 1)` leaves any SVEAIR epidemic unchanged. -/
@[simp] theorem applyCohortScale_one_one {n : ℕ} (P : SveairEpidemic) (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) : applyCohortScale P Δ Wβ Wγ 1 1 = P := by
  rw [applyCohortScale_def]; simp

/-- Measurability of `contactScale Δ W a`. -/
theorem measurable_contactScale {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) (a : ℝ) :
    Measurable (contactScale Δ W a) := by
  classical
  rw [show contactScale Δ W a = fun θ ↦ if θ ∈ cohortUnion Δ W then a else 1 from
    funext (contactScale_def Δ W a)]
  exact Measurable.ite (measurableSet_cohortUnion Δ W) measurable_const measurable_const

/-- Measurability of `removalScale Δ W b`. -/
theorem measurable_removalScale {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) (b : ℝ) :
    Measurable (removalScale Δ W b) := by
  classical
  rw [show removalScale Δ W b = fun θ ↦ if θ ∈ cohortUnion Δ W then 1 / b else 1 from
    funext (removalScale_def Δ W b)]
  exact Measurable.ite (measurableSet_cohortUnion Δ W) measurable_const measurable_const

/-- Monotonicity of `contactScale` with respect to the contact factor `a`. -/
theorem contactScale_mono_a {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) {a₁ a₂ : ℝ}
    (ha : a₁ ≤ a₂) (θ : ℝ) : contactScale Δ W a₁ θ ≤ contactScale Δ W a₂ θ := by
  by_cases h : θ ∈ cohortUnion Δ W
  · rw [contactScale_of_mem h, contactScale_of_mem h]; exact ha
  · rw [contactScale_of_not_mem h, contactScale_of_not_mem h]

/-- Antitonicity of `removalScale` with respect to the infectious-period factor `b > 0`. -/
theorem removalScale_anti_b {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (θ : ℝ) : removalScale Δ W b₂ θ ≤ removalScale Δ W b₁ θ := by
  by_cases h : θ ∈ cohortUnion Δ W
  · rw [removalScale_of_mem h, removalScale_of_mem h]; exact one_div_le_one_div_of_le hb₁ hb
  · rw [removalScale_of_not_mem h, removalScale_of_not_mem h]

/-- Antitonicity of `contactScale` under cohort enlargement when `a ≤ 1`. -/
theorem contactScale_anti_cohort {n : ℕ} (Δ : AgePartition n) {W₁ W₂ : Finset (Fin n)}
    (hW : W₁ ⊆ W₂) {a : ℝ} (ha : a ≤ 1) (θ : ℝ) :
    contactScale Δ W₂ a θ ≤ contactScale Δ W₁ a θ := by
  by_cases h1 : θ ∈ cohortUnion Δ W₁
  · rw [contactScale_of_mem (cohortUnion_mono Δ hW h1), contactScale_of_mem h1]
  · rw [contactScale_of_not_mem h1]
    by_cases h2 : θ ∈ cohortUnion Δ W₂
    · rw [contactScale_of_mem h2]; exact ha
    · rw [contactScale_of_not_mem h2]

/-- Monotonicity of `removalScale` under cohort enlargement when `0 < b ≤ 1`. -/
theorem removalScale_mono_cohort {n : ℕ} (Δ : AgePartition n) {W₁ W₂ : Finset (Fin n)}
    (hW : W₁ ⊆ W₂) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (θ : ℝ) :
    removalScale Δ W₁ b θ ≤ removalScale Δ W₂ b θ := by
  by_cases h1 : θ ∈ cohortUnion Δ W₁
  · rw [removalScale_of_mem h1, removalScale_of_mem (cohortUnion_mono Δ hW h1)]
  · rw [removalScale_of_not_mem h1]
    by_cases h2 : θ ∈ cohortUnion Δ W₂
    · rw [removalScale_of_mem h2]; exact (one_le_div hb0).mpr hb1
    · rw [removalScale_of_not_mem h2]

private theorem norm_contactScale_le {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) (a θ : ℝ) :
    ‖contactScale Δ W a θ‖ ≤ max |a| 1 := by
  rw [Real.norm_eq_abs]; by_cases h : θ ∈ cohortUnion Δ W
  · rw [contactScale_of_mem h]; exact le_max_left _ _
  · rw [contactScale_of_not_mem h, abs_one]; exact le_max_right _ _

private theorem norm_removalScale_le {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n)) (b θ : ℝ) :
    ‖removalScale Δ W b θ‖ ≤ max |1 / b| 1 := by
  rw [Real.norm_eq_abs]; by_cases h : θ ∈ cohortUnion Δ W
  · rw [removalScale_of_mem h]; exact le_max_left _ _
  · rw [removalScale_of_not_mem h, abs_one]; exact le_max_right _ _

private theorem integrableOn_contactScale_mul {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n))
    (a : ℝ) {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    IntegrableOn (fun s ↦ contactScale Δ W a s * f s) (Set.Ioi 0) :=
  hf.bdd_mul (measurable_contactScale Δ W a).aestronglyMeasurable
    (ae_of_all _ fun s ↦ norm_contactScale_le Δ W a s)

private theorem intervalIntegrable_removalScale_mul_add {n : ℕ} (P : SveairEpidemic)
    (Δ : AgePartition n) (W : Finset (Fin n)) (b : ℝ) {T : ℝ}
    (hi : IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T) :
    IntervalIntegrable (fun τ ↦ removalScale Δ W b τ * P.γI τ + P.μ) volume 0 T := by
  have hi_γ : IntervalIntegrable P.γI volume 0 T := by
    simpa using hi.sub (intervalIntegrable_const (c := P.μ))
  exact (intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hi_γ).bdd_mul
    (measurable_removalScale Δ W b).aestronglyMeasurable
    (ae_of_all _ fun τ ↦ norm_removalScale_le Δ W b τ))).add intervalIntegrable_const

private theorem survivalI_continuousOn_Ioi (P : SveairEpidemic)
    (hi : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T) :
    ContinuousOn (survivalI P) (Set.Ioi 0) := fun s hs ↦ by
  have hs1 : 0 ≤ s + 1 := by linarith [hs.out]
  have hc := intervalIntegral.continuousOn_primitive_interval' (hi (s + 1) hs1) left_mem_uIcc
  rw [uIcc_of_le hs1] at hc
  have h_exp : ContinuousOn (survivalI P) (Set.Icc 0 (s + 1)) :=
    (show survivalI P = _ from funext (survivalI_def P)) ▸
      Real.continuous_exp.comp_continuousOn hc.neg
  exact (h_exp.continuousAt (Icc_mem_nhds hs.out (by linarith))).continuousWithinAt

private theorem integrableOn_βI_mul_survivalI_mono {P : SveairEpidemic}
    (hP : IsNonnegSveairEpidemic P) {γI₁ γI₂ : ℝ → ℝ}
    (hγ_le : ∀ τ ∈ Set.Ioi 0, γI₂ τ ≤ γI₁ τ)
    (hi₁ : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ γI₁ τ + P.μ) volume 0 T)
    (hi₂ : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ γI₂ τ + P.μ) volume 0 T)
    (hiI₂ : IntegrableOn (fun s ↦ P.βI s * survivalI (P.withRates P.βA P.βI γI₂) s) (Set.Ioi 0)) :
    IntegrableOn (fun s ↦ P.βI s * survivalI (P.withRates P.βA P.βI γI₁) s) (Set.Ioi 0) := by
  let Q₁ := P.withRates P.βA P.βI γI₁
  let Q₂ := P.withRates P.βA P.βI γI₂
  have hc₁ := survivalI_continuousOn_Ioi Q₁ (fun T hT ↦ by simpa [Q₁] using hi₁ T hT)
  have hc₂ := survivalI_continuousOn_Ioi Q₂ (fun T hT ↦ by simpa [Q₂] using hi₂ T hT)
  have hmβ : AEStronglyMeasurable P.βI (volume.restrict (Set.Ioi 0)) := by
    rw [show P.βI = fun s ↦ (P.βI s * survivalI Q₂ s) * (survivalI Q₂ s)⁻¹ from
      funext fun s ↦ (mul_inv_cancel_right₀ (survivalI_pos Q₂ s).ne' (P.βI s)).symm]
    exact hiI₂.aestronglyMeasurable.mul
      ((hc₂.inv₀ fun s _ ↦ (survivalI_pos Q₂ s).ne').aestronglyMeasurable measurableSet_Ioi)
  refine hiI₂.mono' (hmβ.mul (hc₁.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hsurv : survivalI Q₁ s ≤ survivalI Q₂ s := by
    rw [show Q₁ = Q₂.withRates Q₂.βA Q₂.βI γI₁ by simp [Q₁, Q₂]]
    exact survivalI_antitone_removal Q₂ (fun τ hτ ↦ by simpa [Q₂] using hγ_le τ hτ) hs.out.le
      (by simpa [Q₂] using hi₂ s hs.out.le) (by simpa [Q₂] using hi₁ s hs.out.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hP.βI_nonneg s) (survivalI_pos Q₁ s).le)]
  exact mul_le_mul_of_nonneg_left hsurv (hP.βI_nonneg s)

private theorem integrableOn_cohort_βI_mul_survivalI {n : ℕ} {P : SveairEpidemic}
    (hP : IsNonnegSveairEpidemic P) (Δ : AgePartition n) (Wβ Wγ : Finset (Fin n)) (a : ℝ) {b : ℝ}
    (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    (hi_γ : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T)
    (hiI : IntegrableOn (fun s ↦ P.βI s * survivalI P s) (Set.Ioi 0)) :
    IntegrableOn (fun s ↦ P.βI s * survivalI (applyCohortScale P Δ Wβ Wγ a b) s) (Set.Ioi 0) := by
  have hsurv : survivalI (applyCohortScale P Δ Wβ Wγ a b) =
      survivalI (P.withRates P.βA P.βI (fun τ ↦ removalScale Δ Wγ b τ * P.γI τ)) := by
    ext s; simp [survivalI_def, applyCohortScale_def]
  rw [hsurv]
  exact integrableOn_βI_mul_survivalI_mono hP (γI₂ := P.γI)
    (fun τ _ ↦ by
      have hr : 1 ≤ removalScale Δ Wγ b τ := by
        simpa only [removalScale_empty] using
          removalScale_mono_cohort Δ (Finset.empty_subset Wγ) hb.1 hb.2 τ
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (hP.γI_nonneg τ))
    (fun T hT ↦ intervalIntegrable_removalScale_mul_add P Δ Wγ b (hi_γ T hT)) hi_γ
    (by rw [SveairEpidemic.withRates_self]; exact hiI)

/-- Basic reproductive number `R₀` evaluated on the cohort-scaled SVEAIR epidemic
`applyCohortScale P Δ Wβ Wγ a b`. -/
def cohortR0 {n : ℕ} (P : SveairEpidemic) (Δ : AgePartition n) (Wβ Wγ : Finset (Fin n))
    (a b : ℝ) : ℝ :=
  sveairR0 (applyCohortScale P Δ Wβ Wγ a b)

/-- Definitional formula for `cohortR0`. -/
theorem cohortR0_def {n : ℕ} (P : SveairEpidemic) (Δ : AgePartition n) (Wβ Wγ : Finset (Fin n))
    (a b : ℝ) : cohortR0 P Δ Wβ Wγ a b = sveairR0 (applyCohortScale P Δ Wβ Wγ a b) := by rfl

/-- For `P` supported on `lifespan Δ`, `cohortR0` agrees with `sveairMeasure` applied to the
corresponding cohort strategic scale product. -/
theorem cohortR0_eq_sveairMeasure {n : ℕ} (P : SveairEpidemic) (Δ : AgePartition n)
    (h0 : 0 < Δ.pts (Fin.last n)) (Wβ Wγ : Finset (Fin n)) (a b : ℝ)
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0) :
    cohortR0 P Δ Wβ Wγ a b =
      sveairMeasure Δ h0 P.N₀
        (scaleProduct (cohortStrategicScale Δ Wβ Wγ a b) (epidemicRefRateMap Δ P))
        (epidemicOtherParamMap Δ P) := by
  rw [cohortR0_def, sveairMeasure_scaleProduct_ref Δ h0 P Wβ Wγ a b hsupp]

/-- With empty intervention cohorts `(∅, ∅)`, `cohortR0` equals the baseline `sveairR0 P`. -/
@[simp] theorem cohortR0_empty_empty {n : ℕ} (P : SveairEpidemic) (Δ : AgePartition n)
    (a b : ℝ) : cohortR0 P Δ ∅ ∅ a b = sveairR0 P := by
  rw [cohortR0_def, applyCohortScale_empty_empty]

/-- At unit intervention parameters `(a, b) = (1, 1)`, `cohortR0` equals `sveairR0 P`. -/
@[simp] theorem cohortR0_one_one {n : ℕ} (P : SveairEpidemic) (Δ : AgePartition n)
    (Wβ Wγ : Finset (Fin n)) : cohortR0 P Δ Wβ Wγ 1 1 = sveairR0 P := by
  rw [cohortR0_def, applyCohortScale_one_one]

/-- When `(β_A, β_I)` vanish outside `lifespan Δ`, uniform contact scaling `(Finset.univ, ∅)`
scales `cohortR0` linearly by `a`. -/
theorem cohortR0_univ_empty {n : ℕ} (P : SveairEpidemic) (Δ : AgePartition n) (a b : ℝ)
    (hsupp : ∀ θ ∉ lifespan Δ, P.βA θ = 0 ∧ P.βI θ = 0) :
    cohortR0 P Δ Finset.univ ∅ a b = a * sveairR0 P := by
  rw [cohortR0_def, applyCohortScale_def]
  have hcongr : P.withRates (fun θ ↦ contactScale Δ Finset.univ a θ * P.βA θ)
      (fun θ ↦ contactScale Δ Finset.univ a θ * P.βI θ)
      (fun θ ↦ removalScale Δ ∅ b θ * P.γI θ) =
      P.withRates (fun θ ↦ a * P.βA θ) (fun θ ↦ a * P.βI θ) P.γI := by
    congr 1
    · ext θ; by_cases h : θ ∈ lifespan Δ
      · rw [contactScale_univ h]
      · rw [(hsupp θ h).1, mul_zero, mul_zero]
    · ext θ; by_cases h : θ ∈ lifespan Δ
      · rw [contactScale_univ h]
      · rw [(hsupp θ h).2, mul_zero, mul_zero]
    · ext θ; simp
  rw [hcongr, sveairR0_scale_transmission]

/-- Nonnegativity of `cohortR0` for an admissible epidemic and `0 ≤ a`, `0 < b`. -/
theorem cohortR0_nonneg {n : ℕ} {P : SveairEpidemic} (hP : IsNonnegSveairEpidemic P)
    (Δ : AgePartition n) (Wβ Wγ : Finset (Fin n)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ cohortR0 P Δ Wβ Wγ a b :=
  sveairR0_nonneg _ (hP.applyCohortScale Δ Wβ Wγ ha hb)

/-- Monotonicity of `cohortR0` with respect to the contact scaling parameter `a`. -/
theorem cohortR0_mono_a {n : ℕ} (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    (Δ : AgePartition n) (Wβ Wγ : Finset (Fin n)) {a₁ a₂ b : ℝ}
    (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb : 0 < b)
    (hiA : IntegrableOn (fun s ↦ P.βA s * survivalA P s) (Set.Ioi 0))
    (hiI : IntegrableOn (fun s ↦ P.βI s *
      survivalI (applyCohortScale P Δ Wβ Wγ a₁ b) s) (Set.Ioi 0)) :
    cohortR0 P Δ Wβ Wγ a₁ b ≤ cohortR0 P Δ Wβ Wγ a₂ b := by
  let Q₁ := applyCohortScale P Δ Wβ Wγ a₁ b
  have hQ₂ : applyCohortScale P Δ Wβ Wγ a₂ b =
      Q₁.withRates (fun s ↦ contactScale Δ Wβ a₂ s * P.βA s)
        (fun s ↦ contactScale Δ Wβ a₂ s * P.βI s) Q₁.γI := by simp [Q₁, applyCohortScale_def]
  rw [cohortR0_def, cohortR0_def, hQ₂]
  refine sveairR0_mono_transmission Q₁ (hP.applyCohortScale Δ Wβ Wγ ha₁ hb) (fun s _ ↦ by
    simp only [Q₁, applyCohortScale_def, SveairEpidemic.withRates_βA, SveairEpidemic.withRates_βI]
    exact ⟨mul_le_mul_of_nonneg_right (contactScale_mono_a Δ Wβ ha s) (hP.βA_nonneg s),
      mul_le_mul_of_nonneg_right (contactScale_mono_a Δ Wβ ha s) (hP.βI_nonneg s)⟩)
    (by simpa only [Q₁, applyCohortScale_def, SveairEpidemic.withRates_βA, survivalA_withRates,
      mul_assoc] using integrableOn_contactScale_mul Δ Wβ a₁ hiA)
    (by simpa only [Q₁, applyCohortScale_def, survivalA_withRates, mul_assoc] using
      integrableOn_contactScale_mul Δ Wβ a₂ hiA)
    (by simpa only [Q₁, applyCohortScale_def, SveairEpidemic.withRates_βI, mul_assoc] using
      integrableOn_contactScale_mul Δ Wβ a₁ hiI)
    (by simpa only [Q₁, mul_assoc] using integrableOn_contactScale_mul Δ Wβ a₂ hiI)

/-- Monotonicity of `cohortR0` with respect to the infectious-period scaling parameter `b`. -/
theorem cohortR0_mono_b {n : ℕ} (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    (Δ : AgePartition n) (Wβ Wγ : Finset (Fin n)) {a b₁ b₂ : ℝ}
    (ha : 0 ≤ a) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hi_γ : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T)
    (hiI₂ : IntegrableOn (fun s ↦ P.βI s *
      survivalI (applyCohortScale P Δ Wβ Wγ a b₂) s) (Set.Ioi 0)) :
    cohortR0 P Δ Wβ Wγ a b₁ ≤ cohortR0 P Δ Wβ Wγ a b₂ := by
  let Q₂ := applyCohortScale P Δ Wβ Wγ a b₂
  have hQ₁ : applyCohortScale P Δ Wβ Wγ a b₁ =
      Q₂.withRates Q₂.βA Q₂.βI (fun τ ↦ removalScale Δ Wγ b₁ τ * P.γI τ) := by
    simp [Q₂, applyCohortScale_def]
  have hQ₂_βI : Q₂.βI = fun s ↦ contactScale Δ Wβ a s * P.βI s := by simp [Q₂, applyCohortScale_def]
  have hsurv : ∀ b, survivalI (applyCohortScale P Δ Wβ Wγ a b) =
      survivalI (P.withRates P.βA P.βI (fun τ ↦ removalScale Δ Wγ b τ * P.γI τ)) := fun b ↦ by
    ext s; simp [survivalI_def, applyCohortScale_def]
  have hiI₁ : IntegrableOn (fun s ↦ P.βI s *
      survivalI (applyCohortScale P Δ Wβ Wγ a b₁) s) (Set.Ioi 0) := by
    rw [hsurv]
    exact integrableOn_βI_mul_survivalI_mono hP
      (fun τ _ ↦ mul_le_mul_of_nonneg_right (removalScale_anti_b Δ Wγ hb₁ hb τ) (hP.γI_nonneg τ))
      (fun T hT ↦ intervalIntegrable_removalScale_mul_add P Δ Wγ b₁ (hi_γ T hT))
      (fun T hT ↦ intervalIntegrable_removalScale_mul_add P Δ Wγ b₂ (hi_γ T hT))
      (by rwa [← hsurv b₂])
  rw [cohortR0_def, cohortR0_def, hQ₁]
  refine sveairR0_antitone_removal Q₂ (hP.applyCohortScale Δ Wβ Wγ ha (hb₁.trans_le hb))
    (fun s _ ↦ by
      simp only [Q₂, applyCohortScale_def, SveairEpidemic.withRates_γI]
      exact mul_le_mul_of_nonneg_right (removalScale_anti_b Δ Wγ hb₁ hb s) (hP.γI_nonneg s))
    (fun s hs ↦ by
      simpa only [Q₂, applyCohortScale_def, SveairEpidemic.withRates_γI,
        SveairEpidemic.withRates_μ] using
        intervalIntegrable_removalScale_mul_add P Δ Wγ b₂ (hi_γ s hs))
    (fun s hs ↦ by
      simpa only [Q₂, applyCohortScale_def, SveairEpidemic.withRates_μ] using
        intervalIntegrable_removalScale_mul_add P Δ Wγ b₁ (hi_γ s hs))
    (by rw [← hQ₁]; simpa only [hQ₂_βI, mul_assoc] using integrableOn_contactScale_mul Δ Wβ a hiI₁)
    (by simpa only [hQ₂_βI, mul_assoc] using integrableOn_contactScale_mul Δ Wβ a hiI₂)

/-- Antitonicity of `cohortR0` under enlarging the intervention cohorts `Wβ₁ ⊆ Wβ₂` and
`Wγ₁ ⊆ Wγ₂` for `a ∈ [0, 1]` and `b ∈ (0, 1]`. -/
theorem cohortR0_antitone_cohorts {n : ℕ} (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    (Δ : AgePartition n) {Wβ₁ Wβ₂ Wγ₁ Wγ₂ : Finset (Fin n)} (hβ : Wβ₁ ⊆ Wβ₂) (hγ : Wγ₁ ⊆ Wγ₂)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    (hi_γ : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T)
    (hiA : IntegrableOn (fun s ↦ P.βA s * survivalA P s) (Set.Ioi 0))
    (hiI : IntegrableOn (fun s ↦ P.βI s * survivalI P s) (Set.Ioi 0)) :
    cohortR0 P Δ Wβ₂ Wγ₂ a b ≤ cohortR0 P Δ Wβ₁ Wγ₁ a b := by
  let Q₁ := applyCohortScale P Δ Wβ₁ Wγ₁ a b
  let Qm := applyCohortScale P Δ Wβ₂ Wγ₁ a b
  let Q₂ := applyCohortScale P Δ Wβ₂ Wγ₂ a b
  have hQm := hP.applyCohortScale Δ Wβ₂ Wγ₁ ha.1 hb.1
  have hQm_βI : Qm.βI = fun s ↦ contactScale Δ Wβ₂ a s * P.βI s := by
    simp [Qm, applyCohortScale_def]
  have hiI₁ := integrableOn_cohort_βI_mul_survivalI hP Δ Wβ₂ Wγ₁ a hb hi_γ hiI
  have hiI₂ := integrableOn_cohort_βI_mul_survivalI hP Δ Wβ₂ Wγ₂ a hb hi_γ hiI
  have hstep1 : sveairR0 Qm ≤ sveairR0 Q₁ := by
    rw [show Q₁ = Qm.withRates (fun s ↦ contactScale Δ Wβ₁ a s * P.βA s)
      (fun s ↦ contactScale Δ Wβ₁ a s * P.βI s) Qm.γI by simp [Q₁, Qm, applyCohortScale_def]]
    refine sveairR0_mono_transmission Qm hQm (fun s _ ↦ by
      simp only [Qm, applyCohortScale_def, SveairEpidemic.withRates_βA, SveairEpidemic.withRates_βI]
      exact ⟨mul_le_mul_of_nonneg_right (contactScale_anti_cohort Δ hβ ha.2 s) (hP.βA_nonneg s),
        mul_le_mul_of_nonneg_right (contactScale_anti_cohort Δ hβ ha.2 s) (hP.βI_nonneg s)⟩)
      (by simpa only [Qm, applyCohortScale_def, SveairEpidemic.withRates_βA, survivalA_withRates,
        mul_assoc] using integrableOn_contactScale_mul Δ Wβ₂ a hiA)
      (by simpa only [Qm, applyCohortScale_def, survivalA_withRates, mul_assoc] using
        integrableOn_contactScale_mul Δ Wβ₁ a hiA)
      (by simpa only [hQm_βI, mul_assoc] using integrableOn_contactScale_mul Δ Wβ₂ a hiI₁)
      (by simpa only [mul_assoc] using integrableOn_contactScale_mul Δ Wβ₁ a hiI₁)
  have hstep2 : sveairR0 Q₂ ≤ sveairR0 Qm := by
    have hQ₂ : Q₂ = Qm.withRates Qm.βA Qm.βI (fun τ ↦ removalScale Δ Wγ₂ b τ * P.γI τ) := by
      simp [Q₂, Qm, applyCohortScale_def]
    rw [hQ₂]
    refine sveairR0_antitone_removal Qm hQm (fun s _ ↦ by
      simp only [Qm, applyCohortScale_def, SveairEpidemic.withRates_γI]
      exact mul_le_mul_of_nonneg_right (removalScale_mono_cohort Δ hγ hb.1 hb.2 s) (hP.γI_nonneg s))
      (fun s hs ↦ by
        simpa only [Qm, applyCohortScale_def, SveairEpidemic.withRates_γI,
          SveairEpidemic.withRates_μ] using
          intervalIntegrable_removalScale_mul_add P Δ Wγ₁ b (hi_γ s hs))
      (fun s hs ↦ by
        simpa only [Qm, applyCohortScale_def, SveairEpidemic.withRates_μ] using
          intervalIntegrable_removalScale_mul_add P Δ Wγ₂ b (hi_γ s hs))
      (by rw [← hQ₂]; simpa only [hQm_βI, mul_assoc] using
        integrableOn_contactScale_mul Δ Wβ₂ a hiI₂)
      (by simpa only [hQm_βI, mul_assoc] using integrableOn_contactScale_mul Δ Wβ₂ a hiI₁)
  rw [cohortR0_def, cohortR0_def]; exact hstep2.trans hstep1

/-- Cohort dominance for `AchievesGrade`: enlarging the targeted cohorts `Wβ₁ ⊆ Wβ₂` and
`Wγ₁ ⊆ Wγ₂` preserves grade achievability. -/
theorem achievesGrade_cohortPair_mono {n : ℕ} (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P)
    (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n))
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0)
    (hi_γ : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T)
    (hiA : IntegrableOn (fun s ↦ P.βA s * survivalA P s) (Set.Ioi 0))
    (hiI : IntegrableOn (fun s ↦ P.βI s * survivalI P s) (Set.Ioi 0))
    {Wβ₁ Wβ₂ Wγ₁ Wγ₂ : Finset (Fin n)} (hβ : Wβ₁ ⊆ Wβ₂) (hγ : Wγ₁ ⊆ Wγ₂) {g : ℝ}
    (h : AchievesGrade (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (cohortPairSubstrategy Δ (epidemicRefRateMap Δ P) Wβ₁ Wγ₁) g) :
    AchievesGrade (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (cohortPairSubstrategy Δ (epidemicRefRateMap Δ P) Wβ₂ Wγ₂) g := by
  refine achievesGrade_mono_pointwise (fun y hy ↦ ?_) h
  rcases (mem_cohortPairSubstrategy_iff Δ _ Wβ₁ Wγ₁ y).mp hy with ⟨a, ha, b, hb, rfl⟩
  refine ⟨scaleProduct (cohortStrategicScale Δ Wβ₂ Wγ₂ a b) (epidemicRefRateMap Δ P),
    (mem_cohortPairSubstrategy_iff Δ _ Wβ₂ Wγ₂ _).mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
  rw [← cohortR0_eq_sveairMeasure P Δ h0 Wβ₂ Wγ₂ a b hsupp,
    ← cohortR0_eq_sveairMeasure P Δ h0 Wβ₁ Wγ₁ a b hsupp]
  exact cohortR0_antitone_cohorts P hP Δ hβ hγ (Ico_subset_Icc_self ha) (Ioo_subset_Ioc_self hb)
    hi_γ hiA hiI

/-- Cohort dominance for `epidemiologicalCoverage`: if row `i₂` enlarges both intervention cohorts
of row `i₁`, then row `i₂` has at least the epidemiological coverage of row `i₁`. -/
theorem epidemiologicalCoverage_cohortPair_mono {n ℓ k : ℕ} (P : SveairEpidemic)
    (hP : IsNonnegSveairEpidemic P) (Δ : AgePartition n) (h0 : 0 < Δ.pts (Fin.last n))
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0)
    (hi_γ : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T)
    (hiA : IntegrableOn (fun s ↦ P.βA s * survivalA P s) (Set.Ioi 0))
    (hiI : IntegrableOn (fun s ↦ P.βI s * survivalI P s) (Set.Ioi 0))
    (S₂ : Fin ℓ → Set (RateMap (cohortDomain Δ) 2 1)) (G : Fin k → ℝ)
    {i₁ i₂ : Fin ℓ} {Wβ₁ Wβ₂ Wγ₁ Wγ₂ : Finset (Fin n)}
    (hi₁ : S₂ i₁ = cohortPairSubstrategy Δ (epidemicRefRateMap Δ P) Wβ₁ Wγ₁)
    (hi₂ : S₂ i₂ = cohortPairSubstrategy Δ (epidemicRefRateMap Δ P) Wβ₂ Wγ₂)
    (hβ : Wβ₁ ⊆ Wβ₂) (hγ : Wγ₁ ⊆ Wγ₂) :
    epidemiologicalCoverage
        (comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P) S₂ G) i₁ ≤
      epidemiologicalCoverage
        (comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P) S₂ G) i₂ := by
  classical
  rw [epidemiologicalCoverage_def, epidemiologicalCoverage_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  rw [rowPassCount_def, rowPassCount_def]
  refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have h1 := (Finset.mem_filter.mp hj).2
  rw [comparisonTable_apply, hi₂]; rw [comparisonTable_apply, hi₁] at h1
  exact achievesGrade_cohortPair_mono P hP Δ h0 hsupp hi_γ hiA hiI hβ hγ h1

section SixteenDominance

variable {k : ℕ} (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) (Δ : AgePartition 5)
  (h0 : 0 < Δ.pts (Fin.last 5))
  (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
    P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0)
  (hi_γ : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T)
  (hiA : IntegrableOn (fun s ↦ P.βA s * survivalA P s) (Set.Ioi 0))
  (hiI : IntegrableOn (fun s ↦ P.βI s * survivalI P s) (Set.Ioi 0)) (G : Fin k → ℝ)

include hP hsupp hi_γ hiA hiI

/-- Dominance corollary for the sixteen age-based substrategies: targeting a single younger cohort
(`{0}`, `{1}`, or `{2}`) for contact reduction while testing `{3, 4}` (rows `2, 4, 6`) is dominated
by targeting all three younger cohorts `{0, 1, 2}` (row `0`). -/
theorem sixteen_dominance_younger_contact {i : Fin 16} (hi : i ∈ ({2, 4, 6} : Finset (Fin 16))) :
    epidemiologicalCoverage (comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (sixteenAgeBasedSubstrategies Δ (epidemicRefRateMap Δ P)) G) i ≤
    epidemiologicalCoverage (comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (sixteenAgeBasedSubstrategies Δ (epidemicRefRateMap Δ P)) G) 0 :=
  epidemiologicalCoverage_cohortPair_mono P hP Δ h0 hsupp hi_γ hiA hiI _ G
    (sixteenAgeBasedSubstrategies_apply Δ _ i) (sixteenAgeBasedSubstrategies_apply Δ _ 0)
    (by simp only [sixteenCohortPairs_apply]; fin_cases i <;> simp at hi <;> decide)
    (by simp only [sixteenCohortPairs_apply]; fin_cases i <;> simp at hi <;> decide)

/-- Dominance corollary for the sixteen age-based substrategies: targeting a single younger cohort
(`{0}`, `{1}`, or `{2}`) for testing while reducing contacts of `{3, 4}` (rows `3, 5, 7`) is
dominated by testing all three younger cohorts `{0, 1, 2}` (row `1`). -/
theorem sixteen_dominance_younger_testing {i : Fin 16} (hi : i ∈ ({3, 5, 7} : Finset (Fin 16))) :
    epidemiologicalCoverage (comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (sixteenAgeBasedSubstrategies Δ (epidemicRefRateMap Δ P)) G) i ≤
    epidemiologicalCoverage (comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (sixteenAgeBasedSubstrategies Δ (epidemicRefRateMap Δ P)) G) 1 :=
  epidemiologicalCoverage_cohortPair_mono P hP Δ h0 hsupp hi_γ hiA hiI _ G
    (sixteenAgeBasedSubstrategies_apply Δ _ i) (sixteenAgeBasedSubstrategies_apply Δ _ 1)
    (by simp only [sixteenCohortPairs_apply]; fin_cases i <;> simp at hi <;> decide)
    (by simp only [sixteenCohortPairs_apply]; fin_cases i <;> simp at hi <;> decide)

/-- Dominance corollary for the sixteen age-based substrategies: reducing contacts of cohort `1`
while testing `{3}` or `{4}` (rows `12, 14`) is dominated by testing `{3, 4}` (row `4`). -/
theorem sixteen_dominance_cohort2_contact {i : Fin 16} (hi : i ∈ ({12, 14} : Finset (Fin 16))) :
    epidemiologicalCoverage (comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (sixteenAgeBasedSubstrategies Δ (epidemicRefRateMap Δ P)) G) i ≤
    epidemiologicalCoverage (comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (sixteenAgeBasedSubstrategies Δ (epidemicRefRateMap Δ P)) G) 4 :=
  epidemiologicalCoverage_cohortPair_mono P hP Δ h0 hsupp hi_γ hiA hiI _ G
    (sixteenAgeBasedSubstrategies_apply Δ _ i) (sixteenAgeBasedSubstrategies_apply Δ _ 4)
    (by simp only [sixteenCohortPairs_apply]; fin_cases i <;> simp at hi <;> decide)
    (by simp only [sixteenCohortPairs_apply]; fin_cases i <;> simp at hi <;> decide)

/-- Dominance corollary for the sixteen age-based substrategies: testing cohort `1` while reducing
contacts of `{3}` or `{4}` (rows `13, 15`) is dominated by reducing contacts of `{3, 4}` (row `5`).
-/
theorem sixteen_dominance_cohort2_testing {i : Fin 16} (hi : i ∈ ({13, 15} : Finset (Fin 16))) :
    epidemiologicalCoverage (comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (sixteenAgeBasedSubstrategies Δ (epidemicRefRateMap Δ P)) G) i ≤
    epidemiologicalCoverage (comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (sixteenAgeBasedSubstrategies Δ (epidemicRefRateMap Δ P)) G) 5 :=
  epidemiologicalCoverage_cohortPair_mono P hP Δ h0 hsupp hi_γ hiA hiI _ G
    (sixteenAgeBasedSubstrategies_apply Δ _ i) (sixteenAgeBasedSubstrategies_apply Δ _ 5)
    (by simp only [sixteenCohortPairs_apply]; fin_cases i <;> simp at hi <;> decide)
    (by simp only [sixteenCohortPairs_apply]; fin_cases i <;> simp at hi <;> decide)

end SixteenDominance

/-! ### 2. Continuity and Achievability-Locus Equivalence (`≤` ↔ `=`) -/

private theorem continuousAt_contactScale_mul {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n))
    (p₀ : ℝ × ℝ) (f : ℝ → ℝ) (s : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ contactScale Δ W p.1 s * f s) p₀ := by
  by_cases hs : s ∈ cohortUnion Δ W
  · rw [show (fun p : ℝ × ℝ ↦ contactScale Δ W p.1 s * f s) = fun p ↦ p.1 * f s from
      funext fun p ↦ by rw [contactScale_of_mem hs]]
    exact continuous_fst.continuousAt.mul continuousAt_const
  · rw [show (fun p : ℝ × ℝ ↦ contactScale Δ W p.1 s * f s) = fun _ ↦ 1 * f s from
      funext fun p ↦ by rw [contactScale_of_not_mem hs]]
    exact continuousAt_const

private theorem norm_contactScale_mul_le {n : ℕ} (Δ : AgePartition n) (W : Finset (Fin n))
    {a c : ℝ} (ha : |a| ≤ c) {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ f s) (s : ℝ) :
    ‖contactScale Δ W a s * f s‖ ≤ max c 1 * f s := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf s)]
  have h1 := norm_contactScale_le Δ W a s; rw [Real.norm_eq_abs] at h1
  exact mul_le_mul_of_nonneg_right (h1.trans (max_le_max ha le_rfl)) (hf s)

section ContinuityEquivalence

variable {n : ℕ} (P : SveairEpidemic) (hP : IsNonnegSveairEpidemic P) (Δ : AgePartition n)
  (hA_int : ∀ T, 0 ≤ T →
    IntervalIntegrable (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) volume 0 T)
  (hI_int : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T)
  (hβA_int : IntegrableOn P.βA (Set.Ioi 0)) (hβI_int : IntegrableOn P.βI (Set.Ioi 0))

include hP hA_int hI_int hβA_int hβI_int

/-- Continuity of `(a, b) ↦ cohortR0 P Δ Wβ Wγ a b` at any point `(a₀, b₀)` with `0 < b₀`. -/
theorem continuousAt_cohortR0 (Wβ Wγ : Finset (Fin n)) {p₀ : ℝ × ℝ} (hb₀ : 0 < p₀.2) :
    ContinuousAt (fun p : ℝ × ℝ ↦ cohortR0 P Δ Wβ Wγ p.1 p.2) p₀ := by
  rw [show (fun p : ℝ × ℝ ↦ cohortR0 P Δ Wβ Wγ p.1 p.2) =
      fun p : ℝ × ℝ ↦ sveairR0 (P.withRates (fun s ↦ contactScale Δ Wβ p.1 s * P.βA s)
        (fun s ↦ contactScale Δ Wβ p.1 s * P.βI s)
        (fun τ ↦ removalScale Δ Wγ p.2 τ * P.γI τ)) from
      funext fun p ↦ by rw [cohortR0_def, applyCohortScale_def]]
  let Ca : ℝ := max (|p₀.1| + 1) 1; let Cb : ℝ := max (2 / p₀.2) 1
  have h_ev_a : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, |p.1| ≤ |p₀.1| + 1 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith) : Set.Ioo (p₀.1 - 1) (p₀.1 + 1) ∈ 𝓝 p₀.1)]
      with p hp
    exact abs_le.mpr ⟨by linarith [hp.1, neg_abs_le p₀.1], by linarith [hp.2, le_abs_self p₀.1]⟩
  have h_ev_b : ∀ᶠ p : ℝ × ℝ in 𝓝 p₀, p₀.2 / 2 < p.2 :=
    continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  refine sveairR0_continuous_of_dominated P hP p₀
    (fun p s ↦ contactScale Δ Wβ p.1 s * P.βA s) (fun p s ↦ contactScale Δ Wβ p.1 s * P.βI s)
    (fun p τ ↦ removalScale Δ Wγ p.2 τ * P.γI τ) (fun s ↦ Ca * P.βA s) (fun s ↦ Ca * P.βI s)
    hA_int (Filter.Eventually.of_forall fun p T hT ↦
      intervalIntegrable_removalScale_mul_add P Δ Wγ p.2 (hI_int T hT))
    (by filter_upwards [h_ev_b] with p hp τ
        exact mul_nonneg (removalScale_pos Δ Wγ (by linarith) τ).le (hP.γI_nonneg τ))
    (fun s hs ↦ ⟨fun τ ↦ Cb * P.γI τ + P.μ,
      (((by simpa using (hI_int s hs.le).sub (intervalIntegrable_const (c := P.μ)) :
        IntervalIntegrable P.γI volume 0 s).const_mul Cb).add intervalIntegrable_const),
      by
        filter_upwards [h_ev_b] with p hp
        refine ae_of_all _ fun τ _ ↦ ?_
        have hb_pos : 0 < p.2 := by linarith
        have hr_le : removalScale Δ Wγ p.2 τ ≤ Cb := by
          by_cases hτ : τ ∈ cohortUnion Δ Wγ
          · rw [removalScale_of_mem hτ]
            exact ((div_le_div_iff₀ hb_pos hb₀).mpr (by linarith)).trans (le_max_left _ _)
          · rw [removalScale_of_not_mem hτ]; exact le_max_right _ _
        rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg
          (mul_nonneg (removalScale_pos Δ Wγ hb_pos τ).le (hP.γI_nonneg τ)) hP.μ_nonneg)]
        exact add_le_add (mul_le_mul_of_nonneg_right hr_le (hP.γI_nonneg τ)) le_rfl⟩)
    (fun _ _ ↦ ae_of_all _ fun τ _ ↦ by
      by_cases hτ : τ ∈ cohortUnion Δ Wγ
      · rw [show (fun p : ℝ × ℝ ↦ removalScale Δ Wγ p.2 τ * P.γI τ) =
            fun p ↦ (1 / p.2) * P.γI τ from funext fun p ↦ by rw [removalScale_of_mem hτ]]
        exact (continuousAt_const.div continuous_snd.continuousAt hb₀.ne').mul continuousAt_const
      · rw [show (fun p : ℝ × ℝ ↦ removalScale Δ Wγ p.2 τ * P.γI τ) = fun _ ↦ 1 * P.γI τ from
            funext fun p ↦ by rw [removalScale_of_not_mem hτ]]
        exact continuousAt_const)
    (Filter.Eventually.of_forall fun p ↦
      (measurable_contactScale Δ Wβ p.1).aestronglyMeasurable.mul hβA_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦
      (measurable_contactScale Δ Wβ p.1).aestronglyMeasurable.mul hβI_int.aestronglyMeasurable)
    (hβA_int.const_mul Ca) (hβI_int.const_mul Ca)
    (by filter_upwards [h_ev_a] with p hp
        exact ae_of_all _ fun s ↦ norm_contactScale_mul_le Δ Wβ hp hP.βA_nonneg s)
    (by filter_upwards [h_ev_a] with p hp
        exact ae_of_all _ fun s ↦ norm_contactScale_mul_le Δ Wβ hp hP.βI_nonneg s)
    (ae_of_all _ fun s ↦ continuousAt_contactScale_mul Δ Wβ p₀ P.βA s)
    (ae_of_all _ fun s ↦ continuousAt_contactScale_mul Δ Wβ p₀ P.βI s)

/-- Joint continuity of `(a, b) ↦ cohortR0 P Δ Wβ Wγ a b` on `[0, 1] × (0, 1]`. -/
theorem continuousOn_cohortR0 (Wβ Wγ : Finset (Fin n)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ cohortR0 P Δ Wβ Wγ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) :=
  fun _ hp ↦ (continuousAt_cohortR0 P hP Δ hA_int hI_int hβA_int hβI_int Wβ Wγ
    hp.2.1).continuousWithinAt

/-- Left-hand diagonal limit `t → 1⁻` of `cohortR0 P Δ Wβ Wγ t t` recovers `sveairR0 P`. -/
theorem tendsto_cohortR0_diag_one (Wβ Wγ : Finset (Fin n)) :
    Tendsto (fun t : ℝ ↦ cohortR0 P Δ Wβ Wγ t t) (𝓝[<] 1) (𝓝 (sveairR0 P)) := by
  have hcont := continuousAt_cohortR0 P hP Δ hA_int hI_int hβA_int hβI_int Wβ Wγ
    (p₀ := (1, 1)) zero_lt_one
  have hdiag : ContinuousAt (fun t : ℝ ↦ cohortR0 P Δ Wβ Wγ t t) 1 :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ cohortR0 P Δ Wβ Wγ p.1 p.2)
      (f := fun t : ℝ ↦ (t, t)) hcont (continuous_id.prodMk continuous_id).continuousAt
  simpa only [cohortR0_one_one] using hdiag.tendsto.mono_left nhdsWithin_le_nhds

/-- The `sveairMeasure`-image of every `cohortPairSubstrategy` is preconnected. -/
theorem isPreconnected_image_cohortPairSubstrategy (h0 : 0 < Δ.pts (Fin.last n))
    (Wβ Wγ : Finset (Fin n))
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0) :
    IsPreconnected
      ((fun y ↦ sveairMeasure Δ h0 P.N₀ y (epidemicOtherParamMap Δ P)) ''
        cohortPairSubstrategy Δ (epidemicRefRateMap Δ P) Wβ Wγ) := by
  have himg : (fun y ↦ sveairMeasure Δ h0 P.N₀ y (epidemicOtherParamMap Δ P)) ''
        cohortPairSubstrategy Δ (epidemicRefRateMap Δ P) Wβ Wγ =
      (fun p : ℝ × ℝ ↦ cohortR0 P Δ Wβ Wγ p.1 p.2) '' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    ext r; simp only [Set.mem_image, mem_cohortPairSubstrategy_iff, Set.mem_prod]
    exact ⟨fun ⟨_, ⟨a, ha, b, hb, rfl⟩, hr⟩ ↦
        ⟨(a, b), ⟨ha, hb⟩, (cohortR0_eq_sveairMeasure P Δ h0 Wβ Wγ a b hsupp).trans hr⟩,
      fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hr⟩ ↦ ⟨_, ⟨a, ha, b, hb, rfl⟩,
        (cohortR0_eq_sveairMeasure P Δ h0 Wβ Wγ a b hsupp).symm.trans hr⟩⟩
  rw [himg]
  exact ((convex_Ico (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1)).isPreconnected.image _
    ((continuousOn_cohortR0 P hP Δ hA_int hI_int hβA_int hβI_int Wβ Wγ).mono
      (Set.prod_mono Ico_subset_Icc_self Ioo_subset_Ioc_self))

private theorem exists_diag_witness_gt_of_lt (h0 : 0 < Δ.pts (Fin.last n))
    (Wβ Wγ : Finset (Fin n))
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0)
    {g : ℝ} (hg : g < sveairR0 P) :
    ∃ y ∈ cohortPairSubstrategy Δ (epidemicRefRateMap Δ P) Wβ Wγ,
      g ≤ sveairMeasure Δ h0 P.N₀ y (epidemicOtherParamMap Δ P) := by
  obtain ⟨t, ht_gt, ht_mem⟩ :=
    (((tendsto_cohortR0_diag_one P hP Δ hA_int hI_int hβA_int hβI_int Wβ Wγ).eventually
      (Ioi_mem_nhds hg)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  refine ⟨scaleProduct (cohortStrategicScale Δ Wβ Wγ t t) (epidemicRefRateMap Δ P),
    (mem_cohortPairSubstrategy_iff Δ _ Wβ Wγ _).mpr ⟨t, Ioo_subset_Ico_self ht_mem, t, ht_mem, rfl⟩,
    ?_⟩
  rw [← cohortR0_eq_sveairMeasure P Δ h0 Wβ Wγ t t hsupp]; exact ht_gt.le

/-- Achievability-locus equivalence: for any grade `g < sveairR0 P`, `AchievesGrade` (`≤ g`)
coincides with `MatchesGrade` (`= g`) on `cohortPairSubstrategy`. -/
theorem achievesGrade_iff_matchesGrade_cohortPair (h0 : 0 < Δ.pts (Fin.last n))
    (Wβ Wγ : Finset (Fin n))
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0)
    {g : ℝ} (hg : g < sveairR0 P) :
    AchievesGrade (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (cohortPairSubstrategy Δ (epidemicRefRateMap Δ P) Wβ Wγ) g ↔
    MatchesGrade (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (cohortPairSubstrategy Δ (epidemicRefRateMap Δ P) Wβ Wγ) g :=
  achievesGrade_iff_matchesGrade_of_isPreconnected
    (isPreconnected_image_cohortPairSubstrategy P hP Δ hA_int hI_int hβA_int hβI_int h0 Wβ Wγ hsupp)
    (exists_diag_witness_gt_of_lt P hP Δ hA_int hI_int hβA_int hβI_int h0 Wβ Wγ hsupp hg)

end ContinuityEquivalence

/-- Exact coincidence of `comparisonTable` (`≤`) and `exactComparisonTable` (`=`) for the sixteen
age-based substrategies against `lockdownGrades (sveairR0 P)` when `0 < sveairR0 P`. -/
theorem comparisonTable_eq_exactComparisonTable_sixteen (P : SveairEpidemic)
    (hP : IsNonnegSveairEpidemic P) (Δ : AgePartition 5) (h0 : 0 < Δ.pts (Fin.last 5))
    (hsupp : ∀ θ ∉ lifespan Δ, P.k θ = 0 ∧ P.q θ = 0 ∧ P.ξ θ = 0 ∧ P.χ θ = 0 ∧
      P.γA θ = 0 ∧ P.βA θ = 0 ∧ P.βI θ = 0 ∧ P.γI θ = 0)
    (hA_int : ∀ T, 0 ≤ T →
      IntervalIntegrable (fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) volume 0 T)
    (hI_int : ∀ T, 0 ≤ T → IntervalIntegrable (fun τ ↦ P.γI τ + P.μ) volume 0 T)
    (hβA_int : IntegrableOn P.βA (Set.Ioi 0)) (hβI_int : IntegrableOn P.βI (Set.Ioi 0))
    (hR : 0 < sveairR0 P) :
    comparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (sixteenAgeBasedSubstrategies Δ (epidemicRefRateMap Δ P)) (lockdownGrades (sveairR0 P)) =
    exactComparisonTable (sveairMeasure Δ h0 P.N₀) (epidemicOtherParamMap Δ P)
      (sixteenAgeBasedSubstrategies Δ (epidemicRefRateMap Δ P)) (lockdownGrades (sveairR0 P)) :=
  comparisonTable_eq_exactComparisonTable
    (fun i ↦ by
      rw [sixteenAgeBasedSubstrategies_apply]
      exact isPreconnected_image_cohortPairSubstrategy P hP Δ hA_int hI_int hβA_int hβI_int h0
        (sixteenCohortPairs i).1 (sixteenCohortPairs i).2 hsupp)
    (fun i j ↦ by
      rw [sixteenAgeBasedSubstrategies_apply]
      exact exists_diag_witness_gt_of_lt P hP Δ hA_int hI_int hβA_int hβI_int h0
        (sixteenCohortPairs i).1 (sixteenCohortPairs i).2 hsupp (lockdownGrades_lt_base hR j))

/-! ### 3. Joint Intended-Domain Instantiation on SARS-CoV-2 Parameters -/

/-- Day-scaled five-cohort partition `360 * {0, 6, 18, 24, 65, 90}` for SARS-CoV-2 simulations. -/
def sarsFiveCohortPartition : AgePartition 5 :=
  scaledFiveCohortPartition 360 (by norm_num)

/-- Definitional characterization of `sarsFiveCohortPartition`. -/
theorem sarsFiveCohortPartition_def :
    sarsFiveCohortPartition = scaledFiveCohortPartition 360 (by norm_num) := by rfl

/-- Lifespan of `sarsFiveCohortPartition` equals `[0, sarsLifespanDays)`. -/
theorem sarsFiveCohortPartition_lifespan :
    lifespan sarsFiveCohortPartition = Set.Ico 0 sarsLifespanDays := by
  rw [sarsFiveCohortPartition_def, scaledFiveCohortPartition_lifespan, sarsLifespanDays_def]
  ring_nf

private theorem sarsCutoff_hsupp :
    ∀ θ ∉ lifespan sarsFiveCohortPartition,
      sarsCutoffEpidemic.k θ = 0 ∧ sarsCutoffEpidemic.q θ = 0 ∧ sarsCutoffEpidemic.ξ θ = 0 ∧
        sarsCutoffEpidemic.χ θ = 0 ∧ sarsCutoffEpidemic.γA θ = 0 ∧ sarsCutoffEpidemic.βA θ = 0 ∧
        sarsCutoffEpidemic.βI θ = 0 ∧ sarsCutoffEpidemic.γI θ = 0 := fun θ hθ ↦ by
  rw [sarsFiveCohortPartition_lifespan] at hθ
  obtain ⟨hk, hq, hχ, hβA, hβI, hγA, hγI, hξ⟩ := sarsCutoffEpidemic_zero_outside_lifespan hθ
  exact ⟨hk, hq, hξ, hχ, hγA, hβA, hβI, hγI⟩

/-- Joint intended-domain instantiation on `sarsCutoffEpidemic` with the exact piecewise
SARS-CoV-2 parameters and day-scaled five-cohort partition: admissibility, componentwise
nonvanishing, strict positivity of `R₀`, horizontal lockdown strategy and gradation, age-basedness
of all sixteen substrategies, exact `≤`/`=` comparison-table coincidence, social-coverage
monotonicity, and double-counting coverage identities hold simultaneously. -/
theorem sars_joint_intended_domain_nonvacuity :
    let Δ := sarsFiveCohortPartition
    let h0 := Δ.pts_last_pos (by norm_num)
    let P := sarsCutoffEpidemic
    let z₀ := epidemicRefRateMap Δ P
    let δ := epidemicOtherParamMap Δ P
    let R₀ := sveairMeasure Δ h0 P.N₀
    let S₁ := horizontalLockdownSubstrategy Δ z₀
    let G := lockdownGrades (R₀ z₀ δ)
    let S₂ := sixteenAgeBasedSubstrategies Δ z₀
    let T := comparisonTable R₀ δ S₂ G
    IsNonnegSveairEpidemic P ∧ ComponentwiseNonzero z₀ ∧ 0 < R₀ z₀ δ ∧
      IsStrategy NonnegRateRange z₀ S₁ ∧ Set.InjOn (fun y ↦ R₀ y δ) S₁ ∧
      IsGradation R₀ δ S₁ G ∧
      (∀ i : Fin 16, (S₂ i).Nonempty ∧ S₂ i ⊆ ageBasedSubstrategy Δ z₀ ∧
        IsCoordBased z₀ (S₂ i) 1) ∧
      T = exactComparisonTable R₀ δ S₂ G ∧ Monotone (socialCoverage T) ∧
      (∑ i : Fin 16, epidemiologicalCoverage T i) / 16 = totalCoverage T ∧
      (∑ j : Fin 3, socialCoverage T j) / 3 = totalCoverage T := by
  dsimp only
  let Δ := sarsFiveCohortPartition; let h0 := Δ.pts_last_pos (by norm_num)
  let P := sarsCutoffEpidemic; let z₀ := epidemicRefRateMap Δ P
  let δ := epidemicOtherParamMap Δ P; let R₀ := sveairMeasure Δ h0 P.N₀
  have hP := isNonnegSveairEpidemic_sarsCutoffEpidemic
  have hcnz : ComponentwiseNonzero z₀ := (componentwiseNonzero_epidemicRefRateMap_iff Δ P).mpr
    fun θ hθ ↦ by
      rw [sarsFiveCohortPartition_lifespan] at hθ
      obtain ⟨h1, h2, h3⟩ := sarsCutoffEpidemic_rates_pos_on_lifespan hθ
      exact ⟨h1.ne', h2.ne', h3.ne'⟩
  have hR_eq : R₀ z₀ δ = sveairR0 P := sveairMeasure_ref Δ h0 P sarsCutoff_hsupp
  have hR_pos : 0 < R₀ z₀ δ := hR_eq ▸ sveairR0_sarsCutoffEpidemic_pos
  refine ⟨hP, hcnz, hR_pos,
    isStrategy_nonnegRateRange_horizontalLockdownSubstrategy Δ
      (epidemicRefRateMap_mem_nonnegRateRange Δ hP),
    injOn_sveairMeasure_horizontalLockdown Δ h0 P.N₀ hR_pos,
    isGradation_lockdownGrades Δ h0 P.N₀ hR_pos,
    fun i ↦ ⟨sixteenAgeBasedSubstrategies_nonempty Δ z₀ i,
      sixteenAgeBasedSubstrategies_subset_ageBased Δ z₀ i,
      sixteenAgeBasedSubstrategies_isCoordBased Δ hcnz i⟩,
    ?_, socialCoverage_comparisonTable_mono (strictMono_lockdownGrades hR_pos).monotone,
    (by
      simpa only [Nat.cast_ofNat] using totalCoverage_eq_avg_epidemiologicalCoverage
        (comparisonTable R₀ δ (sixteenAgeBasedSubstrategies Δ z₀) (lockdownGrades (R₀ z₀ δ)))),
    (by
      simpa only [Nat.cast_ofNat] using totalCoverage_eq_avg_socialCoverage
        (comparisonTable R₀ δ (sixteenAgeBasedSubstrategies Δ z₀) (lockdownGrades (R₀ z₀ δ))))⟩
  rw [show lockdownGrades (R₀ z₀ δ) = lockdownGrades (sveairR0 P) by rw [hR_eq]]
  exact comparisonTable_eq_exactComparisonTable_sixteen P hP Δ h0 sarsCutoff_hsupp
    (fun T _ ↦ intervalIntegrable_sarsCutoff_A_hazard T)
    (fun T _ ↦ intervalIntegrable_sarsCutoff_I_hazard T)
    integrableOn_sarsCutoff_βA integrableOn_sarsCutoff_βI sveairR0_sarsCutoffEpidemic_pos

/-- Lifespan-truncated SARS-CoV-2 baseline epidemic using the under-30 reference values
`k = 1 / 4` and `χ = 1 / 5` uniformly on `[0, sarsLifespanDays)`. -/
def sarsBaselineEpidemic : SveairEpidemic :=
  { N₀ := sarsN₀, μ := sarsMu, p := sarsVaccRate, ε := sarsVaccEff, ζ := sarsImmunityRate
    k := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then 1 / 4 else 0
    q := sarsReferenceAsympProp
    χ := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then 1 / 5 else 0
    βA := sarsTransmissionA sarsReferenceContact
    βI := sarsTransmissionI sarsReferenceContact
    γA := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaA else 0
    γI := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaI else 0
    ξ := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsAsympRecovProp else 0 }

/-- Definitional characterization of `sarsBaselineEpidemic`. -/
theorem sarsBaselineEpidemic_def :
    sarsBaselineEpidemic =
      { N₀ := sarsN₀, μ := sarsMu, p := sarsVaccRate, ε := sarsVaccEff, ζ := sarsImmunityRate
        k := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then 1 / 4 else 0
        q := sarsReferenceAsympProp
        χ := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then 1 / 5 else 0
        βA := sarsTransmissionA sarsReferenceContact
        βI := sarsTransmissionI sarsReferenceContact
        γA := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaA else 0
        γI := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsGammaI else 0
        ξ := fun θ ↦ if θ ∈ Set.Ico 0 sarsLifespanDays then sarsAsympRecovProp else 0 } := by rfl

/-- Constant auxiliary parameter vector for `sarsBaselineEpidemic` on `cohortDomain`. -/
def sarsBaselineOtherParamVec : Fin 9 → ℝ :=
  ![sarsMu, sarsVaccRate, sarsVaccEff, sarsImmunityRate, 1 / 4, 1 / 3, sarsAsympRecovProp,
    1 / 5, sarsGammaA]

/-- Definitional characterization of `sarsBaselineOtherParamVec`. -/
theorem sarsBaselineOtherParamVec_def :
    sarsBaselineOtherParamVec =
      ![sarsMu, sarsVaccRate, sarsVaccEff, sarsImmunityRate, 1 / 4, 1 / 3, sarsAsympRecovProp,
        1 / 5, sarsGammaA] := by rfl

/-- Epidemiological admissibility of `sarsBaselineEpidemic`. -/
theorem isNonnegSveairEpidemic_sarsBaselineEpidemic :
    IsNonnegSveairEpidemic sarsBaselineEpidemic := by
  rw [sarsBaselineEpidemic_def, isNonnegSveairEpidemic_iff]; dsimp only
  refine ⟨sarsN₀_pos.le, sarsMu_pos, sarsVaccRate_pos.le, sarsVaccEff_nonneg, sarsVaccEff_le_one,
    sarsImmunityRate_pos.le, fun _ ↦ by split_ifs <;> norm_num, sarsReferenceAsympProp_bounds,
    fun _ ↦ by split_ifs <;> norm_num,
    fun _ ↦ by split_ifs; exacts [⟨sarsAsympRecovProp_nonneg, sarsAsympRecovProp_le_one⟩,
      ⟨le_rfl, zero_le_one⟩],
    fun _ ↦ by split_ifs; exacts [sarsGammaA_pos.le, le_rfl],
    fun _ ↦ by split_ifs; exacts [sarsGammaI_pos.le, le_rfl],
    fun s ↦ sarsTransmissionA_nonneg (sarsReferenceContact_nonneg s),
    fun s ↦ sarsTransmissionI_nonneg (sarsReferenceContact_nonneg s)⟩

private theorem sarsBaseline_hsupp :
    ∀ θ ∉ lifespan sarsFiveCohortPartition,
      sarsBaselineEpidemic.k θ = 0 ∧ sarsBaselineEpidemic.q θ = 0 ∧
        sarsBaselineEpidemic.ξ θ = 0 ∧ sarsBaselineEpidemic.χ θ = 0 ∧
        sarsBaselineEpidemic.γA θ = 0 ∧ sarsBaselineEpidemic.βA θ = 0 ∧
        sarsBaselineEpidemic.βI θ = 0 ∧ sarsBaselineEpidemic.γI θ = 0 := fun θ hθ ↦ by
  rw [sarsFiveCohortPartition_lifespan] at hθ; rw [sarsBaselineEpidemic_def]
  simp [hθ, sarsTransmissionA_def, sarsTransmissionI_def, transmissionRate_def]

private theorem intervalIntegrable_unit_bd {h : ℝ → ℝ} (hm : Measurable h)
    (hbd : ∀ τ, 0 ≤ h τ ∧ h τ ≤ 1) (T : ℝ) : IntervalIntegrable h volume 0 T :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable
    (ae_of_all _ fun τ ↦ by
      dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_nonneg (hbd τ).1]
      exact (hbd τ).2)

private theorem intervalIntegrable_sarsBaseline_E_hazard (T : ℝ) :
    IntervalIntegrable (fun τ ↦ sarsBaselineEpidemic.k τ + sarsBaselineEpidemic.μ) volume 0 T := by
  rw [sarsBaselineEpidemic_def]; dsimp only
  refine intervalIntegrable_unit_bd
    ((Measurable.ite measurableSet_Ico measurable_const measurable_const).add measurable_const)
    (fun _ ↦ ?_) T
  simp only [Pi.add_apply]
  split_ifs <;> exact ⟨by linarith [sarsMu_pos],
    by linarith [show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]⟩

private theorem intervalIntegrable_sarsBaseline_A_hazard (T : ℝ) :
    IntervalIntegrable
      (fun τ ↦ sarsBaselineEpidemic.γA τ * sarsBaselineEpidemic.ξ τ +
        sarsBaselineEpidemic.χ τ * (1 - sarsBaselineEpidemic.ξ τ) + sarsBaselineEpidemic.μ)
      volume 0 T := by
  rw [sarsBaselineEpidemic_def]; dsimp only
  refine intervalIntegrable_unit_bd
    ((((Measurable.ite measurableSet_Ico measurable_const measurable_const).mul
      (Measurable.ite measurableSet_Ico measurable_const measurable_const)).add
      ((Measurable.ite measurableSet_Ico measurable_const measurable_const).mul
        (measurable_const.sub
          (Measurable.ite measurableSet_Ico measurable_const measurable_const)))).add
      measurable_const)
    (fun _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, sarsGammaA_def, sarsAsympRecovProp_def]
      split_ifs <;> exact ⟨by linarith [sarsMu_pos],
        by linarith [show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]⟩) T

private theorem measurable_exp_neg_int {h : ℝ → ℝ} (hi : ∀ T, IntervalIntegrable h volume 0 T) :
    Measurable fun s ↦ Real.exp (- ∫ τ in (0 : ℝ)..s, h τ) :=
  (Real.continuous_exp.comp (intervalIntegral.continuous_primitive
    (fun a b ↦ (hi a).symm.trans (hi b)) 0).neg).measurable

private theorem exp_neg_int_ge_of_le_one {h : ℝ → ℝ} (hi : ∀ T, IntervalIntegrable h volume 0 T)
    (h1 : ∀ τ, h τ ≤ 1) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (-1) ≤ Real.exp (- ∫ τ in (0 : ℝ)..s, h τ) :=
  Real.exp_le_exp.mpr (neg_le_neg ((by
    simpa using intervalIntegral.integral_mono_on hs.1.le (hi s) intervalIntegrable_const
      fun τ _ ↦ h1 τ : ∫ τ in (0 : ℝ)..s, h τ ≤ s).trans hs.2.le))

private theorem pos_setIntegral_Ioi_of_Ioo {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    (hfnn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, c ≤ f s) : 0 < ∫ s in Set.Ioi (0 : ℝ), f s := by
  have h1 : c ≤ ∫ s in Set.Ioo (0 : ℝ) 1, f s := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo (0 : ℝ) 1) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    simpa [Real.volume_Ioo] using
      setIntegral_mono_on hconst (hf.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo hbd
  have h2 : ∫ s in Set.Ioo (0 : ℝ) 1, f s ≤ ∫ s in Set.Ioi (0 : ℝ), f s :=
    setIntegral_mono_set hf (ae_restrict_of_forall_mem measurableSet_Ioi hfnn)
      (Filter.Eventually.of_forall Ioo_subset_Ioi_self)
  linarith

/-- Strict positivity of `sveairR0` for `sarsBaselineEpidemic`. -/
theorem sveairR0_sarsBaselineEpidemic_pos : 0 < sveairR0 sarsBaselineEpidemic := by
  have hP := isNonnegSveairEpidemic_sarsBaselineEpidemic
  have hE_int : IntegrableOn
      (fun s ↦ sarsBaselineEpidemic.k s * sarsBaselineEpidemic.q s *
        survivalE sarsBaselineEpidemic s) (Set.Ioi 0) := by
    have hmS : Measurable (survivalE sarsBaselineEpidemic) :=
      (show survivalE sarsBaselineEpidemic = _ from funext (survivalE_def _)) ▸
        measurable_exp_neg_int intervalIntegrable_sarsBaseline_E_hazard
    have hmk : Measurable sarsBaselineEpidemic.k := by
      rw [sarsBaselineEpidemic_def]; dsimp only
      exact Measurable.ite measurableSet_Ico measurable_const measurable_const
    have hmq : Measurable sarsBaselineEpidemic.q := by
      rw [sarsBaselineEpidemic_def]; exact measurable_sarsReferenceAsympProp
    have hdom : IntegrableOn ((Set.Ico 0 sarsLifespanDays).indicator (fun _ : ℝ ↦ (1 : ℝ)))
        (Set.Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (hs := measure_Ico_lt_top.ne))).integrableOn
    refine hdom.mono' ((hmk.mul hmq).mul hmS).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hP.k_nonneg s) (hP.q_nonneg s))
      (survivalE_pos _ s).le)]
    by_cases hmem : s ∈ Set.Ico 0 sarsLifespanDays
    · rw [Set.indicator_of_mem hmem]
      exact (mul_le_of_le_one_right (mul_nonneg (hP.k_nonneg s) (hP.q_nonneg s))
        (survivalE_le_one _ hP hs.out.le (intervalIntegrable_sarsBaseline_E_hazard s))).trans
        (by rw [sarsBaselineEpidemic_def]; simp [hmem]; norm_num)
    · rw [Set.indicator_of_notMem hmem, sarsBaselineEpidemic_def]; simp [hmem]
  have hA_int : IntegrableOn
      (fun s ↦ sarsBaselineEpidemic.βA s * survivalA sarsBaselineEpidemic s) (Set.Ioi 0) := by
    have hmS : Measurable (survivalA sarsBaselineEpidemic) :=
      (show survivalA sarsBaselineEpidemic = _ from funext (survivalA_def _)) ▸
        measurable_exp_neg_int intervalIntegrable_sarsBaseline_A_hazard
    have hβA_int : IntegrableOn sarsBaselineEpidemic.βA (Set.Ioi 0) :=
      (show sarsBaselineEpidemic.βA = sarsCutoffEpidemic.βA by
        rw [sarsBaselineEpidemic_def, sarsCutoffEpidemic_def]) ▸ integrableOn_sarsCutoff_βA
    refine hβA_int.mono' (hβA_int.aestronglyMeasurable.mul hmS.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.βA_nonneg s), abs_of_pos (survivalA_pos _ s)]
    exact mul_le_of_le_one_right (hP.βA_nonneg s)
      (survivalA_le_one _ hP hs.out.le (intervalIntegrable_sarsBaseline_A_hazard s))
  have hfrac : 0 < fracEtoA sarsBaselineEpidemic := by
    rw [fracEtoA_def]
    refine pos_setIntegral_Ioi_of_Ioo hE_int
      (fun s _ ↦ mul_nonneg (mul_nonneg (hP.k_nonneg s) (hP.q_nonneg s)) (survivalE_pos _ s).le)
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 4 * (1 / 3)) (Real.exp_pos (-1))) fun s hs ↦ ?_
    have hl : s ∈ Set.Ico 0 sarsLifespanDays :=
      ⟨hs.1.le, hs.2.trans (by rw [sarsLifespanDays_def]; norm_num)⟩
    rw [show sarsBaselineEpidemic.k s * sarsBaselineEpidemic.q s = 1 / 4 * (1 / 3) by
      rw [sarsBaselineEpidemic_def]; simp [hl], survivalE_def]
    exact mul_le_mul_of_nonneg_left (exp_neg_int_ge_of_le_one
      intervalIntegrable_sarsBaseline_E_hazard (fun _ ↦ by
        rw [sarsBaselineEpidemic_def]; dsimp only
        split_ifs <;> linarith [show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]) hs)
      (by norm_num)
  have htrans : 0 < transA sarsBaselineEpidemic := by
    rw [transA_def]
    have hc := sarsTransmissionA_pos (c := fun _ ↦ 10) (θ := 0) (by norm_num)
    refine pos_setIntegral_Ioi_of_Ioo hA_int
      (fun s _ ↦ mul_nonneg (hP.βA_nonneg s) (survivalA_pos _ s).le)
      (mul_pos hc (Real.exp_pos (-1))) fun s hs ↦ ?_
    have hl : s ∈ Set.Ico 0 sarsLifespanDays :=
      ⟨hs.1.le, hs.2.trans (by rw [sarsLifespanDays_def]; norm_num)⟩
    rw [show sarsBaselineEpidemic.βA s = sarsTransmissionA (fun _ ↦ 10) 0 by
      rw [sarsBaselineEpidemic_def]; simp [hl, sarsTransmissionA_def], survivalA_def]
    exact mul_le_mul_of_nonneg_left (exp_neg_int_ge_of_le_one
      intervalIntegrable_sarsBaseline_A_hazard (fun _ ↦ by
        rw [sarsBaselineEpidemic_def]; dsimp only
        simp only [sarsGammaA_def, sarsAsympRecovProp_def]
        split_ifs <;> linarith [show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]) hs) hc.le
  exact sveairR0_pos hP (by rw [sarsBaselineEpidemic_def]; exact sarsN₀_pos)
    (Or.inl (by rw [sveairRA_def]; exact mul_pos hfrac htrans))

/-- Full `IsGradedStrategy` intended-domain instantiation on `sarsBaselineEpidemic` (including
`IsGradable` over all maps taking values in `{sarsBaselineOtherParamVec}`), jointly with all
sixteen age-based substrategies and exact `comparisonTable = exactComparisonTable`. -/
theorem sarsBaseline_isGradedStrategy_nonvacuity :
    let Δ := sarsFiveCohortPartition
    let h0 := Δ.pts_last_pos (by norm_num)
    let P := sarsBaselineEpidemic
    let z₀ := epidemicRefRateMap Δ P
    let δ := epidemicOtherParamMap Δ P
    let R₀ := sveairMeasure Δ h0 P.N₀
    let S₁ := horizontalLockdownSubstrategy Δ z₀
    let G := lockdownGrades (R₀ z₀ δ)
    let S₂ := sixteenAgeBasedSubstrategies Δ z₀
    IsNonnegSveairEpidemic P ∧
      IsGradedStrategy R₀ NonnegRateRange {sarsBaselineOtherParamVec} z₀ S₁ δ G ∧
      (∀ i : Fin 16, (S₂ i).Nonempty ∧ S₂ i ⊆ ageBasedSubstrategy Δ z₀ ∧
        IsCoordBased z₀ (S₂ i) 1) ∧
      comparisonTable R₀ δ S₂ G = exactComparisonTable R₀ δ S₂ G := by
  dsimp only
  let Δ := sarsFiveCohortPartition; let h0 := Δ.pts_last_pos (by norm_num)
  let P := sarsBaselineEpidemic; let z₀ := epidemicRefRateMap Δ P
  let δ := epidemicOtherParamMap Δ P; let R₀ := sveairMeasure Δ h0 P.N₀
  have hP := isNonnegSveairEpidemic_sarsBaselineEpidemic
  have hδ_mem : ∀ x, δ x ∈ ({sarsBaselineOtherParamVec} : Set (Fin 9 → ℝ)) := fun x ↦ by
    have hx : x.1 1 ∈ Set.Ico 0 sarsLifespanDays :=
      sarsFiveCohortPartition_lifespan ▸ ((mem_cohortDomain_iff Δ).mp x.2).2
    rw [Set.mem_singleton_iff, sarsBaselineOtherParamVec_def]
    simp only [δ, epidemicOtherParamMap_apply, P, sarsBaselineEpidemic_def, hx, ↓reduceIte,
      sarsReferenceAsympProp_of_mem]
  have hcnz : ComponentwiseNonzero z₀ := (componentwiseNonzero_epidemicRefRateMap_iff Δ P).mpr
    fun θ hθ ↦ by
      rw [sarsFiveCohortPartition_lifespan] at hθ
      have h1 := sarsCutoffEpidemic_rates_pos_on_lifespan hθ
      simp only [P, sarsBaselineEpidemic_def]; simp only [sarsCutoffEpidemic_def] at h1
      exact ⟨h1.1.ne', h1.2.1.ne', h1.2.2.ne'⟩
  have hR_eq : R₀ z₀ δ = sveairR0 P := sveairMeasure_ref Δ h0 P sarsBaseline_hsupp
  have hz₀_pos : ∀ δ', (∀ x, δ' x ∈ ({sarsBaselineOtherParamVec} : Set (Fin 9 → ℝ))) →
      0 < R₀ z₀ δ' := fun δ' hδ' ↦ by
    have heq : δ' = δ := funext fun x ↦
      (Set.mem_singleton_iff.mp (hδ' x)).trans (Set.mem_singleton_iff.mp (hδ_mem x)).symm
    rw [heq, hR_eq]; exact sveairR0_sarsBaselineEpidemic_pos
  refine ⟨hP,
    isGradedStrategy_nonnegRateRange_horizontalLockdown Δ h0 P.N₀ {sarsBaselineOtherParamVec} hcnz
      (epidemicRefRateMap_mem_nonnegRateRange Δ hP) hz₀_pos hδ_mem,
    fun i ↦ ⟨sixteenAgeBasedSubstrategies_nonempty Δ z₀ i,
      sixteenAgeBasedSubstrategies_subset_ageBased Δ z₀ i,
      sixteenAgeBasedSubstrategies_isCoordBased Δ hcnz i⟩, ?_⟩
  rw [show lockdownGrades (R₀ z₀ δ) = lockdownGrades (sveairR0 P) by rw [hR_eq]]
  exact comparisonTable_eq_exactComparisonTable_sixteen P hP Δ h0 sarsBaseline_hsupp
    (fun T _ ↦ intervalIntegrable_sarsBaseline_A_hazard T)
    (fun T _ ↦ by
      simpa only [P, sarsBaselineEpidemic_def, sarsCutoffEpidemic_def] using
        intervalIntegrable_sarsCutoff_I_hazard T)
    ((show P.βA = sarsCutoffEpidemic.βA by simp [P, sarsBaselineEpidemic_def,
      sarsCutoffEpidemic_def]) ▸ integrableOn_sarsCutoff_βA)
    ((show P.βI = sarsCutoffEpidemic.βI by simp [P, sarsBaselineEpidemic_def,
      sarsCutoffEpidemic_def]) ▸ integrableOn_sarsCutoff_βI)
    sveairR0_sarsBaselineEpidemic_pos

/-! ### 4. Concrete Intended-Domain Separation of Literal `≥` vs Repaired `≤` Comparison Rules -/

private theorem exp_tail_bound : 4 * (32400 * Real.exp (-135)) < Real.exp (-1) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ 18 ≤ Real.exp 18 := by
    calc (2 : ℝ) ^ 18 ≤ (Real.exp 1) ^ 18 := pow_le_pow_left₀ (by norm_num) h2 18
      _ = Real.exp ((18 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 18).symm
      _ = Real.exp 18 := by norm_num
  have h134 : (129600 : ℝ) < Real.exp 134 := by
    have := Real.exp_le_exp.mpr (by norm_num : (18 : ℝ) ≤ 134)
    have : (129600 : ℝ) < (2 : ℝ) ^ 18 := by norm_num
    linarith
  have hmul := mul_lt_mul_of_pos_right h134 (Real.exp_pos (-135))
  have hexp : Real.exp 134 * Real.exp (-135) = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  linarith

private theorem four_fifths_mul_integral_lt_first_cohort {h β : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hh_int : ∀ T : ℝ, IntervalIntegrable h volume 0 T)
    (hh_bd : ∀ τ ∈ Set.Ico (0 : ℝ) sarsLifespanDays, 1 / 16 ≤ h τ ∧ h τ ≤ 1)
    (hβ_on : ∀ s ∈ Set.Ico (0 : ℝ) sarsLifespanDays, β s = c)
    (hβ_off : ∀ s ∉ Set.Ico (0 : ℝ) sarsLifespanDays, β s = 0)
    (hf_int : IntegrableOn (fun s ↦ β s * Real.exp (- ∫ τ in (0 : ℝ)..s, h τ)) (Set.Ioi 0)) :
    (4 / 5) * (∫ s in Set.Ioi (0 : ℝ), β s * Real.exp (- ∫ τ in (0 : ℝ)..s, h τ)) <
      ∫ s in Set.Ioo (0 : ℝ) 2160, β s * Real.exp (- ∫ τ in (0 : ℝ)..s, h τ) := by
  let f : ℝ → ℝ := fun s ↦ β s * Real.exp (- ∫ τ in (0 : ℝ)..s, h τ)
  have hf_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f s := fun s _ ↦ by
    by_cases hs : s ∈ Set.Ico (0 : ℝ) sarsLifespanDays
    · exact mul_nonneg (by rw [hβ_on s hs]; exact hc.le) (Real.exp_pos _).le
    · rw [show f s = 0 by simp [f, hβ_off s hs]]
  have hsub_ici : Set.Ici (2160 : ℝ) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx
  have hsub_ico : Set.Ico (2160 : ℝ) sarsLifespanDays ⊆ Set.Ioi 0 :=
    fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
  have hsub_top : Set.Ici sarsLifespanDays ⊆ Set.Ioi 0 :=
    fun _ hx ↦ lt_of_lt_of_le sarsLifespanDays_pos hx
  have h_int_split :
      ∫ s in Set.Ioi (0 : ℝ), f s =
        (∫ s in Set.Ioo (0 : ℝ) 2160, f s) + (∫ s in Set.Ico 2160 sarsLifespanDays, f s) := by
    have hsp1 : Set.Ioi (0 : ℝ) = Set.Ioo 0 2160 ∪ Set.Ici 2160 := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun hx ↦ (lt_or_ge x 2160).imp (fun h ↦ ⟨hx, h⟩) id,
        fun h ↦ h.elim (·.1) (lt_of_lt_of_le (by norm_num))⟩
    have hsp2 : Set.Ici (2160 : ℝ) = Set.Ico 2160 sarsLifespanDays ∪ Set.Ici sarsLifespanDays := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
      exact ⟨fun hx ↦ (lt_or_ge x sarsLifespanDays).imp (fun h ↦ ⟨hx, h⟩) id,
        fun h ↦ h.elim (·.1) (le_trans (by rw [sarsLifespanDays_def]; norm_num))⟩
    have h1 : ∫ s in Set.Ioi (0 : ℝ), f s =
        (∫ s in Set.Ioo (0 : ℝ) 2160, f s) + (∫ s in Set.Ici (2160 : ℝ), f s) := by
      rw [hsp1]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2)
        measurableSet_Ici (hf_int.mono_set Ioo_subset_Ioi_self) (hf_int.mono_set hsub_ici)
    have h2 : ∫ s in Set.Ici (2160 : ℝ), f s =
        (∫ s in Set.Ico 2160 sarsLifespanDays, f s) + (∫ s in Set.Ici sarsLifespanDays, f s) := by
      rw [hsp2]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2)
        measurableSet_Ici (hf_int.mono_set hsub_ico) (hf_int.mono_set hsub_top)
    have h3 : ∫ s in Set.Ici sarsLifespanDays, f s = 0 := setIntegral_eq_zero_of_forall_eq_zero
      fun s hs ↦ by simp [f, hβ_off s (fun hm ↦ not_le_of_gt hm.2 hs)]
    rw [h1, h2, h3, add_zero]
  have h_head : c * Real.exp (-1) ≤ ∫ s in Set.Ioo (0 : ℝ) 2160, f s := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ c * Real.exp (-1)) (Set.Ioo (0 : ℝ) 1) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have h_Ioo1 : c * Real.exp (-1) ≤ ∫ s in Set.Ioo (0 : ℝ) 1, f s := by
      simpa [Real.volume_Ioo] using setIntegral_mono_on hconst
        (hf_int.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun s hs ↦ by
          have hl : s ∈ Set.Ico (0 : ℝ) sarsLifespanDays :=
            ⟨hs.1.le, hs.2.trans (by rw [sarsLifespanDays_def]; norm_num)⟩
          have hle := intervalIntegral.integral_mono_on hs.1.le (hh_int s) intervalIntegrable_const
            fun τ hτ ↦ (hh_bd τ ⟨hτ.1, hτ.2.trans_lt hl.2⟩).2
          simp only [hβ_on s hl]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
            ((by simpa using hle : ∫ τ in (0 : ℝ)..s, h τ ≤ s).trans hs.2.le))) hc.le
    exact h_Ioo1.trans (setIntegral_mono_set (hf_int.mono_set Ioo_subset_Ioi_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hf_nn s hs.1)
      (Filter.Eventually.of_forall fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩))
  have h_tail : ∫ s in Set.Ico (2160 : ℝ) sarsLifespanDays, f s ≤
      c * (32400 * Real.exp (-135)) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ c * Real.exp (-135))
        (Set.Ico (2160 : ℝ) sarsLifespanDays) := integrableOn_const (hs := measure_Ico_lt_top.ne)
    have h1 := setIntegral_mono_on (hf_int.mono_set hsub_ico) hconst measurableSet_Ico fun s hs ↦ by
      have hl : s ∈ Set.Ico (0 : ℝ) sarsLifespanDays := ⟨le_trans (by norm_num) hs.1, hs.2⟩
      have hge := intervalIntegral.integral_mono_on hl.1 intervalIntegrable_const (hh_int s)
        fun τ hτ ↦ (hh_bd τ ⟨hτ.1, hτ.2.trans_lt hl.2⟩).1
      have hge' : s * (1 / 16 : ℝ) ≤ ∫ τ in (0 : ℝ)..s, h τ := by
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hge
      simp only [hβ_on s hl]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (by linarith [hs.1, hge']))) hc.le
    have h2 : ∫ _ in Set.Ico (2160 : ℝ) sarsLifespanDays, c * Real.exp (-135) =
        (sarsLifespanDays - 2160) * (c * Real.exp (-135)) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le
        (by rw [sarsLifespanDays_def]; norm_num)]
    have hd : sarsLifespanDays - 2160 ≤ 32400 := by rw [sarsLifespanDays_def]; norm_num
    have h3 : (sarsLifespanDays - 2160) * (c * Real.exp (-135)) ≤
        c * (32400 * Real.exp (-135)) := by nlinarith [mul_pos hc (Real.exp_pos (-135))]
    exact h1.trans (h2.le.trans h3)
  have h4 := mul_lt_mul_of_pos_left exp_tail_bound hc
  rw [h_int_split]; linarith

/-- For the SARS-CoV-2 reference epidemic `sarsCutoffEpidemic`, row `10` (`Wβ = {3}`, `Wγ = {4}`)
cannot reduce `cohortR0` to or below `(4 / 5) * sveairR0 sarsCutoffEpidemic` for any
`(a, b) ∈ [0, 1) × (0, 1)`. -/
theorem sarsCutoff_cohortR0_row10_gt {a b : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    (4 / 5) * sveairR0 sarsCutoffEpidemic <
      cohortR0 sarsCutoffEpidemic sarsFiveCohortPartition {3} {4} a b := by
  let P := sarsCutoffEpidemic; let Δ := sarsFiveCohortPartition
  let Q := applyCohortScale P Δ {3} {4} a b
  have hP := isNonnegSveairEpidemic_sarsCutoffEpidemic
  have hQ := hP.applyCohortScale Δ {3} {4} ha.1 hb.1
  have h_not : ∀ (j₀ : Fin 5), 2160 ≤ Δ.pts j₀.castSucc →
      ∀ s ∈ Set.Ico (0 : ℝ) 2160, s ∉ cohortUnion Δ {j₀} := fun j₀ hj₀ s hs hmem ↦ by
    rcases (mem_cohortUnion_iff Δ {j₀}).mp hmem with ⟨j, hj, hj_mem⟩
    rw [Finset.mem_singleton.mp hj, cohortInterval_def] at hj_mem; linarith [hs.2, hj_mem.1]
  have h_not3 := h_not 3 (by simp [Δ, sarsFiveCohortPartition_def]; norm_num)
  have h_not4 := h_not 4 (by simp [Δ, sarsFiveCohortPartition_def]; norm_num)
  have hQ_intA : IntegrableOn (fun s ↦ Q.βA s * survivalA Q s) (Set.Ioi 0) := by
    simpa only [Q, applyCohortScale_def, SveairEpidemic.withRates_βA, survivalA_withRates,
      mul_assoc] using
      integrableOn_contactScale_mul Δ {3} a integrableOn_sarsCutoff_βA_mul_survivalA
  have hQ_intI : IntegrableOn (fun s ↦ Q.βI s * survivalI Q s) (Set.Ioi 0) := by
    have hQ_βI : Q.βI = fun s ↦ contactScale Δ {3} a s * P.βI s := by
      simp [Q, applyCohortScale_def]
    simpa only [hQ_βI, mul_assoc] using integrableOn_contactScale_mul Δ {3} a
      (integrableOn_cohort_βI_mul_survivalI hP Δ {3} {4} a (Ioo_subset_Ioc_self hb)
        (fun T _ ↦ intervalIntegrable_sarsCutoff_I_hazard T)
        integrableOn_sarsCutoff_βI_mul_survivalI)
  have htransA_ge : ∫ s in Set.Ioo (0 : ℝ) 2160, P.βA s * survivalA P s ≤ transA Q := by
    rw [transA_def, show ∫ s in Set.Ioo (0 : ℝ) 2160, P.βA s * survivalA P s =
        ∫ s in Set.Ioo (0 : ℝ) 2160, Q.βA s * survivalA Q s from
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        simp only [Q, applyCohortScale_def, SveairEpidemic.withRates_βA, survivalA_withRates,
          contactScale_of_not_mem (h_not3 s ⟨hs.1.le, hs.2⟩), one_mul]]
    exact setIntegral_mono_set hQ_intA (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
      mul_nonneg (hQ.βA_nonneg s) (survivalA_pos Q s).le)
      (Filter.Eventually.of_forall Ioo_subset_Ioi_self)
  have htransI_ge : ∫ s in Set.Ioo (0 : ℝ) 2160, P.βI s * survivalI P s ≤ transI Q := by
    rw [transI_def, show ∫ s in Set.Ioo (0 : ℝ) 2160, P.βI s * survivalI P s =
        ∫ s in Set.Ioo (0 : ℝ) 2160, Q.βI s * survivalI Q s from
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        have hsurv : survivalI Q s = survivalI P s := by
          rw [survivalI_def, survivalI_def]; congr 2
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [uIcc_of_le hs.1.le] at hτ
          simp only [Q, applyCohortScale_def, SveairEpidemic.withRates_γI,
            SveairEpidemic.withRates_μ,
            removalScale_of_not_mem (h_not4 τ ⟨hτ.1, hτ.2.trans_lt hs.2⟩), one_mul]
        have hβI : Q.βI s = P.βI s := by
          simp only [Q, applyCohortScale_def, SveairEpidemic.withRates_βI,
            contactScale_of_not_mem (h_not3 s ⟨hs.1.le, hs.2⟩), one_mul]
        rw [hβI, hsurv]]
    exact setIntegral_mono_set hQ_intI (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
      mul_nonneg (hQ.βI_nonneg s) (survivalI_pos Q s).le)
      (Filter.Eventually.of_forall Ioo_subset_Ioi_self)
  have hA_lt : (4 / 5) * transA P < transA Q := by
    have hlt := four_fifths_mul_integral_lt_first_cohort
      (h := fun τ ↦ P.γA τ * P.ξ τ + P.χ τ * (1 - P.ξ τ) + P.μ) (β := P.βA)
      (sarsTransmissionA_pos (c := fun _ ↦ 10) (θ := 0) (by norm_num))
      intervalIntegrable_sarsCutoff_A_hazard
      (fun τ hτ ↦ by
        simp only [P, sarsCutoffEpidemic_γA_apply, sarsCutoffEpidemic_ξ_apply,
          sarsCutoffEpidemic_χ_apply, sarsCutoffEpidemic_μ, hτ, ↓reduceIte, sarsGammaA_def,
          sarsAsympRecovProp_def]
        exact ⟨by linarith [sarsChi_pos τ, sarsMu_pos],
          by linarith [sarsChi_le τ, show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]⟩)
      (fun s hs ↦ by simp [P, hs, sarsTransmissionA_def])
      (fun s hs ↦ by simp [P, hs, sarsTransmissionA_def, transmissionRate_def])
      (by simpa only [survivalA_def] using integrableOn_sarsCutoff_βA_mul_survivalA)
    exact (show (4 / 5) * transA P < ∫ s in Set.Ioo (0 : ℝ) 2160, P.βA s * survivalA P s by
      rw [transA_def]; simpa only [survivalA_def] using hlt).trans_le htransA_ge
  have hI_lt : (4 / 5) * transI P < transI Q := by
    have hlt := four_fifths_mul_integral_lt_first_cohort
      (h := fun τ ↦ P.γI τ + P.μ) (β := P.βI)
      (sarsTransmissionI_pos (c := fun _ ↦ 10) (θ := 0) (by norm_num))
      intervalIntegrable_sarsCutoff_I_hazard
      (fun τ hτ ↦ by
        simp only [P, sarsCutoffEpidemic_γI_apply, sarsCutoffEpidemic_μ, hτ, ↓reduceIte,
          sarsGammaI_def]
        exact ⟨by linarith [sarsMu_pos],
          by linarith [show sarsMu ≤ 1 / 100 from by rw [sarsMu_def]; norm_num]⟩)
      (fun s hs ↦ by simp [P, hs, sarsTransmissionI_def])
      (fun s hs ↦ by simp [P, hs, sarsTransmissionI_def, transmissionRate_def])
      (by simpa only [survivalI_def] using integrableOn_sarsCutoff_βI_mul_survivalI)
    exact (show (4 / 5) * transI P < ∫ s in Set.Ioo (0 : ℝ) 2160, P.βI s * survivalI P s by
      rw [transI_def]; simpa only [survivalI_def] using hlt).trans_le htransI_ge
  have hRA : (4 / 5) * sveairRA P < sveairRA Q := by
    rw [sveairRA_def, sveairRA_def, show fracEtoA Q = fracEtoA P by simp [Q, applyCohortScale_def]]
    linarith [mul_lt_mul_of_pos_left hA_lt fracEtoA_sarsCutoff_pos]
  have hRI : (4 / 5) * sveairRI P ≤ sveairRI Q := by
    rw [sveairRI_def, sveairRI_def, show fracEtoA Q = fracEtoA P by simp [Q, applyCohortScale_def],
      show fracEtoIDirect Q = fracEtoIDirect P by simp [Q, applyCohortScale_def],
      show fracAtoI Q = fracAtoI P by simp [Q, applyCohortScale_def]]
    have hw := add_nonneg (fracEtoIDirect_nonneg P hP)
      (mul_nonneg (fracEtoA_nonneg P hP) (fracAtoI_nonneg P hP))
    linarith [mul_le_mul_of_nonneg_left hI_lt.le hw]
  have hdfe_eq : (Q.μ * Q.N₀ / (Q.p + Q.μ)) * (1 + Q.p * (1 - Q.ε) / (Q.ζ * Q.ε + Q.μ)) =
      (P.μ * P.N₀ / (P.p + P.μ)) * (1 + P.p * (1 - P.ε) / (P.ζ * P.ε + P.μ)) := by
    simp [Q, applyCohortScale_def]
  have hdfe := dfe_effectiveSusceptible_pos hP (by simp [sarsN₀_pos])
  rw [cohortR0_def, show applyCohortScale P Δ {3} {4} a b = Q from rfl,
    sveairR0_def, sveairR0_def, hdfe_eq]
  linarith [mul_lt_mul_of_pos_left (by linarith : (4 / 5) * (sveairRA P + sveairRI P) <
    sveairRA Q + sveairRI Q) hdfe]

/-- Intended-domain separation between the repaired epidemiological comparison table (`≤`) and the
literal comparison table (`≥`) on `sarsCutoffEpidemic`: under `comparisonTable`, row `10` passes no
grades (`epidemiologicalCoverage = 0`, `socialCoverage < 1`, `totalCoverage < 1`), whereas under
`literalComparisonTable`, every cell passes and all epidemiological, social, and total coverages
equal `1`. -/
theorem sars_erratum2_literal_vs_achieves :
    let Δ := sarsFiveCohortPartition
    let h0 := Δ.pts_last_pos (by norm_num)
    let P := sarsCutoffEpidemic
    let z₀ := epidemicRefRateMap Δ P
    let δ := epidemicOtherParamMap Δ P
    let R₀ := sveairMeasure Δ h0 P.N₀
    let G := lockdownGrades (R₀ z₀ δ)
    let S₂ := sixteenAgeBasedSubstrategies Δ z₀
    let T := comparisonTable R₀ δ S₂ G
    let T_lit := literalComparisonTable R₀ δ S₂ G
    (∀ j : Fin 3, ¬ T 10 j) ∧ epidemiologicalCoverage T 10 = 0 ∧
      (∀ j : Fin 3, socialCoverage T j < 1) ∧ totalCoverage T < 1 ∧
      (∀ i : Fin 16, ∀ j : Fin 3, T_lit i j) ∧
      (∀ i : Fin 16, epidemiologicalCoverage T_lit i = 1) ∧
      (∀ j : Fin 3, socialCoverage T_lit j = 1) ∧ totalCoverage T_lit = 1 := by
  dsimp only
  let Δ := sarsFiveCohortPartition; let h0 := Δ.pts_last_pos (by norm_num)
  let P := sarsCutoffEpidemic; let z₀ := epidemicRefRateMap Δ P
  let δ := epidemicOtherParamMap Δ P; let R₀ := sveairMeasure Δ h0 P.N₀
  let G := lockdownGrades (R₀ z₀ δ); let S₂ := sixteenAgeBasedSubstrategies Δ z₀
  let T := comparisonTable R₀ δ S₂ G
  have hP := isNonnegSveairEpidemic_sarsCutoffEpidemic
  have hR_eq : R₀ z₀ δ = sveairR0 P := sveairMeasure_ref Δ h0 P sarsCutoff_hsupp
  have hR_pos := sveairR0_sarsCutoffEpidemic_pos
  have hnot10 : ∀ j : Fin 3, ¬ T 10 j := fun j hj ↦ by
    simp only [T, comparisonTable_apply, achievesGrade_iff, S₂,
      mem_sixteenAgeBasedSubstrategies_iff] at hj
    rcases hj with ⟨_, ⟨a, ha, b, hb, rfl⟩, hle⟩
    have h10 : sixteenCohortPairs 10 = ({3}, {4}) := by
      simp only [sixteenCohortPairs_apply]; decide
    rw [h10] at hle
    have heq := cohortR0_eq_sveairMeasure P Δ h0 {3} {4} a b sarsCutoff_hsupp
    have hgt := sarsCutoff_cohortR0_row10_gt ha hb
    have hG_le : G j ≤ (4 / 5) * sveairR0 P := by
      simp only [G, lockdownGrades_apply, hR_eq]
      exact mul_le_mul_of_nonneg_right (by fin_cases j <;> norm_num) hR_pos.le
    linarith
  have hlit_ge : ∀ i : Fin 16, ∀ j : Fin 3, ∃ y ∈ S₂ i, G j ≤ R₀ y δ := fun i j ↦ by
    rw [show S₂ i = cohortPairSubstrategy Δ z₀ (sixteenCohortPairs i).1 (sixteenCohortPairs i).2
      from sixteenAgeBasedSubstrategies_apply Δ z₀ i]
    exact exists_diag_witness_gt_of_lt P hP Δ
      (fun T _ ↦ intervalIntegrable_sarsCutoff_A_hazard T)
      (fun T _ ↦ intervalIntegrable_sarsCutoff_I_hazard T)
      integrableOn_sarsCutoff_βA integrableOn_sarsCutoff_βI h0
      (sixteenCohortPairs i).1 (sixteenCohortPairs i).2 sarsCutoff_hsupp
      (by simp only [G, hR_eq]; exact lockdownGrades_lt_base hR_pos j)
  obtain ⟨hlit_epi, hlit_soc, hlit_tot⟩ :=
    literalComparisonTable_all_true_of_ge (by norm_num : 0 < 16) (by norm_num : 0 < 3) hlit_ge
  exact ⟨hnot10,
    (epidemiologicalCoverage_eq_zero_iff (by norm_num : 0 < 3) T 10).mpr hnot10,
    fun j ↦ lt_of_le_of_ne (socialCoverage_le_one T j) fun heq ↦
      hnot10 j ((socialCoverage_eq_one_iff (by norm_num : 0 < 16) T j).mp heq 10),
    lt_of_le_of_ne (totalCoverage_le_one T) fun heq ↦
      hnot10 0 ((totalCoverage_eq_one_iff (by norm_num : 0 < 16) (by norm_num : 0 < 3) T).mp heq
        10 0),
    fun i j ↦ (literalComparisonTable_apply R₀ δ S₂ G i j).mpr
      ((exceedsGrade_iff R₀ δ (S₂ i) (G j)).mpr (hlit_ge i j)),
    hlit_epi, hlit_soc, hlit_tot⟩

end Papers.arxiv_2312_01517
