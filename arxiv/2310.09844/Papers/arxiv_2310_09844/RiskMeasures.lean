module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, Miguel A. Lejeune,
   "Risk-Adaptive Local Decision Rules", arXiv:2310.09844, https://arxiv.org/abs/2310.09844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Risk Measures, Constancy, Continuity, and Examples

This module develops risk measure properties and concrete examples for *Risk-Adaptive Local
Decision Rules* (`arXiv:2310.09844`, Royset and Lejeune,
`RoysetLejeune_decisionrules_revision2a.tex`, submitted 2023-10-15): risk constancy
(`IsRiskConstancy`, `IsRealRiskConstancy`), continuity of monetary risk measures on finite spaces,
cash-translation equivariance from convexity and constancy (Rockafellar–Uryasev 2013, eq. (3.7)),
and coherence/monotonicity/constancy/continuity properties for expectation, worst-case,
superquantile (`finCVaR`), quantile (`finVaR`), mean-variance, and mean-standard-deviation risks.

## Main declarations

- `Papers.arxiv_2310_09844.IsRiskConstancy`, `Papers.arxiv_2310_09844.IsRealRiskConstancy`,
  `Papers.arxiv_2310_09844.prob_eq_const_iff`: risk constancy predicates and full-support
  characterization of almost-sure constancy.
- `Papers.arxiv_2310_09844.lipschitzWith_of_isMonetaryRiskMeasure`,
  `Papers.arxiv_2310_09844.continuous_of_isMonetaryRiskMeasure`: `1`-Lipschitzness and continuity
  of monetary risk measures on finite probability spaces.
- `Papers.arxiv_2310_09844.map_add_smul_of_convexOn_constancy`,
  `Papers.arxiv_2310_09844.isConvexRiskMeasure_of_monotone_convexOn_constancy`: cash-translation
  equivariance deduced from global convexity and constancy.
- `Papers.arxiv_2310_09844.expectationRisk`, `Papers.arxiv_2310_09844.worstCaseRisk`,
  `Papers.arxiv_2310_09844.meanVarianceRisk`, `Papers.arxiv_2310_09844.meanStdRisk`,
  `Papers.arxiv_2310_09844.isCoherentRiskMeasure_finCVaR`,
  `Papers.arxiv_2310_09844.isMonetaryRiskMeasure_finVaR`: standard examples and their
  monotonicity, convexity, coherence, constancy, and continuity properties.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2310_09844

section ConstancyAndContinuity

/-- Risk constancy property for an extended-real functional `R : (Ω → ℝ) → EReal`: every
deterministic constant `c` has risk `(c : EReal)`. -/
def IsRiskConstancy {Ω : Type*} (R : (Ω → ℝ) → EReal) : Prop :=
  ∀ c : ℝ, R (fun _ ↦ c) = (c : EReal)

/-- Unfolding formula for `IsRiskConstancy`. -/
lemma isRiskConstancy_def {Ω : Type*} (R : (Ω → ℝ) → EReal) :
    IsRiskConstancy R = (∀ c : ℝ, R (fun _ ↦ c) = (c : EReal)) :=
  rfl

/-- Equivalence characterization of `IsRiskConstancy`. -/
@[simp, grind =]
lemma isRiskConstancy_iff {Ω : Type*} {R : (Ω → ℝ) → EReal} :
    IsRiskConstancy R ↔ ∀ c : ℝ, R (fun _ ↦ c) = (c : EReal) :=
  Iff.rfl

/-- Risk constancy property for a real-valued functional `R : (Ω → ℝ) → ℝ`: every
deterministic constant `c` has risk `c`. -/
def IsRealRiskConstancy {Ω : Type*} (R : (Ω → ℝ) → ℝ) : Prop :=
  ∀ c : ℝ, R (fun _ ↦ c) = c

/-- Unfolding formula for `IsRealRiskConstancy`. -/
lemma isRealRiskConstancy_def {Ω : Type*} (R : (Ω → ℝ) → ℝ) :
    IsRealRiskConstancy R = (∀ c : ℝ, R (fun _ ↦ c) = c) :=
  rfl

/-- Equivalence characterization of `IsRealRiskConstancy`. -/
@[simp, grind =]
lemma isRealRiskConstancy_iff {Ω : Type*} {R : (Ω → ℝ) → ℝ} :
    IsRealRiskConstancy R ↔ ∀ c : ℝ, R (fun _ ↦ c) = c :=
  Iff.rfl

/-- On a finite probability space with strictly positive weights `0 < P ω`, `prob{η = c} = 1` holds
iff `η` equals the constant `c` everywhere. -/
lemma prob_eq_const_iff {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : IsProbDist P)
    (hP_pos : ∀ ω, 0 < P ω) (η : Ω → ℝ) (c : ℝ) :
    (∑ ω : Ω, if η ω = c then P ω else 0) = 1 ↔ ∀ ω, η ω = c := by
  classical
  constructor
  · intro hsum ω
    by_contra hne
    have hdiff : ∑ ω' : Ω, (P ω' - if η ω' = c then P ω' else 0) = 0 := by
      rw [Finset.sum_sub_distrib, hP.sum_eq_one, hsum, sub_self]
    have hnn : ∀ ω' ∈ (Finset.univ : Finset Ω),
        0 ≤ P ω' - if η ω' = c then P ω' else 0 := fun ω' _ ↦ by
      split_ifs <;> linarith [hP.nonneg ω']
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff ω (Finset.mem_univ ω)
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), sub_zero] at h0
    exact (hP_pos ω).ne' h0
  · intro h
    simp [h, hP.sum_eq_one]

/-- Any monetary risk measure relative to `1 : Ω → ℝ` with `R 0 = 0` satisfies risk constancy. -/
lemma isRealRiskConstancy_of_isMonetaryRiskMeasure {Ω : Type*} {R : (Ω → ℝ) → ℝ}
    (hR : IsMonetaryRiskMeasure (1 : Ω → ℝ) R) (h0 : R 0 = 0) : IsRealRiskConstancy R := by
  intro c
  have hc : (fun _ : Ω ↦ c) = c • (1 : Ω → ℝ) := by ext ω; simp
  rw [hc, hR.map_smul_unit c, h0, zero_add]

/-- Every monetary risk measure relative to `1 : Ω → ℝ` on a finite space `Ω` is `1`-Lipschitz
with respect to the supremum norm. -/
lemma lipschitzWith_of_isMonetaryRiskMeasure {Ω : Type*} [Fintype Ω] {R : (Ω → ℝ) → ℝ}
    (hR : IsMonetaryRiskMeasure (1 : Ω → ℝ) R) : LipschitzWith 1 R := by
  refine LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  refine hR.abs_sub_le_of_sub_le (fun ω ↦ ?_) (fun ω ↦ ?_)
  · have h : dist (η₁ ω) (η₂ ω) ≤ dist η₁ η₂ := dist_le_pi_dist η₁ η₂ ω
    rw [Real.dist_eq] at h
    simpa only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      (le_abs_self _).trans h
  · have h : dist (η₂ ω) (η₁ ω) ≤ dist η₂ η₁ := dist_le_pi_dist η₂ η₁ ω
    rw [Real.dist_eq, dist_comm η₂ η₁] at h
    simpa only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      (le_abs_self _).trans h

/-- Every monetary risk measure relative to `1 : Ω → ℝ` on a finite space `Ω` is continuous. -/
lemma continuous_of_isMonetaryRiskMeasure {Ω : Type*} [Finite Ω] {R : (Ω → ℝ) → ℝ}
    (hR : IsMonetaryRiskMeasure (1 : Ω → ℝ) R) : Continuous R := by
  let _ := Fintype.ofFinite Ω
  exact (lipschitzWith_of_isMonetaryRiskMeasure hR).continuous

/-- Elementary convexity lemma (Rockafellar–Uryasev 2013, eq. (3.7)): any real-valued convex
functional `R : E → ℝ` satisfying `R (c • u) = c` for all `c : ℝ` is cash-translation equivariant,
`R (x + c • u) = R x + c`. -/
theorem map_add_smul_of_convexOn_constancy {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u : E} {R : E → ℝ} (hconv : ConvexOn ℝ Set.univ R) (hconst : ∀ c : ℝ, R (c • u) = c)
    (x : E) (c : ℝ) : R (x + c • u) = R x + c := by
  have hle : ∀ y : E, ∀ d : ℝ, R (y + d • u) ≤ R y + d := by
    intro y d
    by_contra! hlt
    set gap := R (y + d • u) - (R y + d)
    have hgap : 0 < gap := sub_pos.mpr hlt
    set M := max (R ((2 : ℝ) • y) - 2 * R y) 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set t := min (1 / 4 : ℝ) (gap / (2 * M))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hgap (mul_pos two_pos hM))
    have ht_half : t < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have h1t : 0 < 1 - t := by linarith
    have hcomb1 : y + d • u = (1 - t) • ((1 - t)⁻¹ • y) + t • ((d / t) • u) := by
      rw [smul_smul, mul_inv_cancel₀ h1t.ne', one_smul, smul_smul, mul_div_cancel₀ _ ht0.ne']
    have hstep1 : R (y + d • u) ≤ (1 - t) * R ((1 - t)⁻¹ • y) + t * R ((d / t) • u) := by
      rw [hcomb1]
      simpa only [smul_eq_mul] using
        hconv.2 (mem_univ ((1 - t)⁻¹ • y)) (mem_univ ((d / t) • u)) h1t.le ht0.le (by linarith)
    have ht_mul : R ((d / t) • u) = d / t := hconst (d / t)
    have h1_lt : 1 < (1 - t)⁻¹ := (one_lt_inv₀ h1t).mpr (by linarith)
    have hinv_lt : (1 - t)⁻¹ < 2 := (inv_lt_iff_one_lt_mul₀ h1t).mpr (by linarith)
    have ha : 0 ≤ 2 - (1 - t)⁻¹ := by linarith
    have hb : 0 ≤ (1 - t)⁻¹ - 1 := by linarith
    have hcomb2 : (1 - t)⁻¹ • y =
        (2 - (1 - t)⁻¹) • ((1 : ℝ) • y) + ((1 - t)⁻¹ - 1) • ((2 : ℝ) • y) := by
      rw [one_smul, smul_smul, ← add_smul]
      congr 1
      ring
    have hstep2 : R ((1 - t)⁻¹ • y) ≤
        (2 - (1 - t)⁻¹) * R y + ((1 - t)⁻¹ - 1) * R ((2 : ℝ) • y) := by
      rw [hcomb2]
      simpa only [one_smul, smul_eq_mul] using
        hconv.2 (mem_univ ((1 : ℝ) • y)) (mem_univ ((2 : ℝ) • y)) ha hb (by ring)
    have hprod1 : (1 - t) * (2 - (1 - t)⁻¹) = 1 - 2 * t := by
      field_simp [h1t.ne']; ring
    have hprod2 : (1 - t) * ((1 - t)⁻¹ - 1) = t := by
      field_simp [h1t.ne']; ring
    have hbound : R (y + d • u) ≤ R y + d + t * (R ((2 : ℝ) • y) - 2 * R y) := by
      calc R (y + d • u)
          ≤ (1 - t) * R ((1 - t)⁻¹ • y) + t * R ((d / t) • u) := hstep1
        _ ≤ (1 - t) * ((2 - (1 - t)⁻¹) * R y + ((1 - t)⁻¹ - 1) * R ((2 : ℝ) • y)) +
              t * (d / t) := by
            rw [ht_mul]
            linarith [mul_le_mul_of_nonneg_left hstep2 h1t.le]
        _ = (1 - 2 * t) * R y + t * R ((2 : ℝ) • y) + d := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, hprod1, hprod2, mul_div_cancel₀ _ ht0.ne']
        _ = R y + d + t * (R ((2 : ℝ) • y) - 2 * R y) := by ring
    have hterm : t * (R ((2 : ℝ) • y) - 2 * R y) ≤ t * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ht0.le
    have htM : t * M ≤ gap / 2 := by
      have hmin : t ≤ gap / (2 * M) := min_le_right _ _
      calc t * M ≤ (gap / (2 * M)) * M := mul_le_mul_of_nonneg_right hmin hM.le
        _ = gap / 2 := by field_simp [hM.ne']
    linarith
  refine le_antisymm (hle x c) ?_
  have hrev := hle (x + c • u) (-c)
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at hrev
  linarith

/-- Any monotone, real-valued, convex functional `R : E → ℝ` satisfying `R (c • u) = c` for all
`c : ℝ` is a convex risk measure in the sense of `ProbabilityTheory.IsConvexRiskMeasure`. -/
theorem isConvexRiskMeasure_of_monotone_convexOn_constancy
    {E : Type*} [AddCommGroup E] [Module ℝ E] [Preorder E] {u : E} {R : E → ℝ}
    (hmono : Monotone R) (hconv : ConvexOn ℝ Set.univ R) (hconst : ∀ c : ℝ, R (c • u) = c) :
    IsConvexRiskMeasure u R := by
  rw [isConvexRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  exact ⟨⟨hmono, map_add_smul_of_convexOn_constancy hconv hconst⟩, hconv⟩

end ConstancyAndContinuity

section StandardExamples

/-- Expectation risk measure on a finite probability space. -/
def expectationRisk {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (η : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P ω * η ω

/-- Unfolding formula for `expectationRisk`. -/
lemma expectationRisk_def {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (η : Ω → ℝ) :
    expectationRisk P η = ∑ ω : Ω, P ω * η ω :=
  rfl

/-- Evaluation formula for `expectationRisk`. -/
@[simp, grind =]
lemma expectationRisk_apply {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (η : Ω → ℝ) :
    expectationRisk P η = ∑ ω : Ω, P ω * η ω :=
  rfl

/-- `expectationRisk P` is a coherent risk measure when `IsProbDist P`. -/
lemma isCoherentRiskMeasure_expectationRisk {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
    (hP : IsProbDist P) : IsCoherentRiskMeasure (1 : Ω → ℝ) (expectationRisk P) := by
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun η₁ η₂ hη ↦ Finset.sum_le_sum fun ω _ ↦
      mul_le_mul_of_nonneg_left (hη ω) (hP.nonneg ω), fun η c ↦ ?_⟩, fun c _ η ↦ ?_,
    fun η₁ η₂ ↦ ?_⟩
  · simp only [expectationRisk_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP.sum_eq_one, one_mul]
  · simp only [expectationRisk_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ by ring
  · simp only [expectationRisk_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, le_rfl]

/-- Continuity of `expectationRisk P`. -/
lemma continuous_expectationRisk {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) :
    Continuous (expectationRisk P) := by
  rw [show expectationRisk P = fun η ↦ ∑ ω : Ω, P ω * η ω from funext (expectationRisk_apply P)]
  fun_prop

/-- Worst-case risk measure on a nonempty finite space `Ω`. -/
def worstCaseRisk {Ω : Type*} [Fintype Ω] [Nonempty Ω] (η : Ω → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty η

/-- Unfolding formula for `worstCaseRisk`. -/
lemma worstCaseRisk_def {Ω : Type*} [Fintype Ω] [Nonempty Ω] (η : Ω → ℝ) :
    worstCaseRisk η = Finset.univ.sup' Finset.univ_nonempty η :=
  rfl

/-- Evaluation formula for `worstCaseRisk`. -/
@[simp, grind =]
lemma worstCaseRisk_apply {Ω : Type*} [Fintype Ω] [Nonempty Ω] (η : Ω → ℝ) :
    worstCaseRisk η = Finset.univ.sup' Finset.univ_nonempty η :=
  rfl

/-- `worstCaseRisk η ≤ t` iff `η ω ≤ t` for all `ω : Ω`. -/
lemma worstCaseRisk_le_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] {η : Ω → ℝ} {t : ℝ} :
    worstCaseRisk η ≤ t ↔ ∀ ω, η ω ≤ t := by
  rw [worstCaseRisk_apply, Finset.sup'_le_iff]
  exact ⟨fun h ω ↦ h ω (Finset.mem_univ ω), fun h ω _ ↦ h ω⟩

/-- `worstCaseRisk` is a coherent risk measure on `Ω → ℝ`. -/
lemma isCoherentRiskMeasure_worstCaseRisk {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    IsCoherentRiskMeasure (1 : Ω → ℝ) (worstCaseRisk (Ω := Ω)) := by
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun η₁ η₂ hη ↦ ?_, fun η c ↦ ?_⟩, fun c hc η ↦ ?_, fun η₁ η₂ ↦ ?_⟩
  · exact worstCaseRisk_le_iff.mpr fun ω ↦ (hη ω).trans (Finset.le_sup' η₂ (Finset.mem_univ ω))
  · refine le_antisymm ?_ ?_
    · refine worstCaseRisk_le_iff.mpr fun ω ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      gcongr
      exact Finset.le_sup' η (Finset.mem_univ ω)
    · obtain ⟨ω, _, hω⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty η
      have h1 : (η + c • (1 : Ω → ℝ)) ω ≤ worstCaseRisk (η + c • 1) :=
        Finset.le_sup' (η + c • (1 : Ω → ℝ)) (Finset.mem_univ ω)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← hω] at h1
      exact h1
  · refine le_antisymm ?_ ?_
    · exact worstCaseRisk_le_iff.mpr fun ω ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' η (Finset.mem_univ ω)) hc
    · obtain ⟨ω, _, hω⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty η
      have h1 : (c • η) ω ≤ worstCaseRisk (c • η) :=
        Finset.le_sup' (c • η) (Finset.mem_univ ω)
      simp only [Pi.smul_apply, smul_eq_mul, ← hω] at h1
      exact h1
  · exact worstCaseRisk_le_iff.mpr fun ω ↦ add_le_add
      (Finset.le_sup' η₁ (Finset.mem_univ ω)) (Finset.le_sup' η₂ (Finset.mem_univ ω))

/-- Continuity of `worstCaseRisk` on a nonempty finite space `Ω`. -/
lemma continuous_worstCaseRisk {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    Continuous (worstCaseRisk (Ω := Ω)) :=
  continuous_of_isMonetaryRiskMeasure isCoherentRiskMeasure_worstCaseRisk.isMonetaryRiskMeasure

/-- Risk constancy of `worstCaseRisk` on a nonempty finite space `Ω`. -/
lemma isRealRiskConstancy_worstCaseRisk {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    IsRealRiskConstancy (worstCaseRisk (Ω := Ω)) := fun c ↦ by
  have hc : (fun _ : Ω ↦ c) = c • (1 : Ω → ℝ) := by ext ω; simp
  rw [hc]
  exact isCoherentRiskMeasure_worstCaseRisk.map_smul_unit c

/-- The discrete superquantile risk measure `finCVaR P α` is coherent for every level `α : ℝ`. -/
lemma isCoherentRiskMeasure_finCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Ω → ℝ}
    (hP : IsProbDist P) (α : ℝ) : IsCoherentRiskMeasure (1 : Ω → ℝ) (finCVaR P α) := by
  by_cases h0 : α ≤ 0
  · have hfn : finCVaR P α = expectationRisk P := by
      ext η
      rw [finCVaR_of_nonpos P h0 η, expectationRisk_apply]
    exact hfn ▸ isCoherentRiskMeasure_expectationRisk hP
  · by_cases h1 : 1 ≤ α
    · have hfn : finCVaR P α = worstCaseRisk := by
        ext η
        rw [finCVaR_of_one_le P h1 η, worstCaseRisk_apply]
      exact hfn ▸ isCoherentRiskMeasure_worstCaseRisk
    · have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩
      let instMS : MeasurableSpace Ω := ⊤
      have instMSC : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
      let instPM : IsProbabilityMeasure hP.toPMF.toMeasure :=
        PMF.toMeasure.isProbabilityMeasure hP.toPMF
      have hcongr : ∀ Z : Ω → ℝ, finCVaR P α Z = rvExpectedShortfall hP.toPMF.toMeasure α Z :=
        fun Z ↦ finCVaR_eq_rvExpectedShortfall hP hα Z
      rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
      refine ⟨⟨fun Z₁ Z₂ hZ ↦ ?_, fun Z c ↦ ?_⟩, fun c hc Z ↦ ?_, fun Z₁ Z₂ ↦ ?_⟩
      · rw [hcongr Z₁, hcongr Z₂]
        exact rvExpectedShortfall_mono_ae hα Integrable.of_finite Integrable.of_finite
          (ae_of_all _ hZ)
      · rw [hcongr (Z + c • 1), hcongr Z]
        have hsum : Z + c • (1 : Ω → ℝ) = fun ω ↦ Z ω + c := by ext ω; simp
        rw [hsum]
        exact rvExpectedShortfall_add_const hα Integrable.of_finite c
      · rw [hcongr (c • Z), hcongr Z]
        exact rvExpectedShortfall_const_smul_of_nonneg hα Integrable.of_finite hc
      · rw [hcongr (Z₁ + Z₂), hcongr Z₁, hcongr Z₂]
        exact rvExpectedShortfall_add_le hα Integrable.of_finite Integrable.of_finite

/-- The discrete superquantile risk measure `finCVaR P α` is convex for every `α : ℝ`. -/
lemma isConvexRiskMeasure_finCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Ω → ℝ}
    (hP : IsProbDist P) (α : ℝ) : IsConvexRiskMeasure (1 : Ω → ℝ) (finCVaR P α) :=
  (isCoherentRiskMeasure_finCVaR hP α).isConvexRiskMeasure

/-- Risk constancy of `finCVaR P α` for every `α : ℝ`. -/
lemma isRealRiskConstancy_finCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Ω → ℝ}
    (hP : IsProbDist P) (α : ℝ) : IsRealRiskConstancy (finCVaR P α) := fun c ↦ by
  have hc : (fun _ : Ω ↦ c) = c • (1 : Ω → ℝ) := by ext ω; simp
  rw [hc]
  exact (isCoherentRiskMeasure_finCVaR hP α).map_smul_unit c

/-- Continuity of `finCVaR P α` for every `α : ℝ`. -/
lemma continuous_finCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Ω → ℝ}
    (hP : IsProbDist P) (α : ℝ) : Continuous (finCVaR P α) :=
  continuous_of_isMonetaryRiskMeasure (isCoherentRiskMeasure_finCVaR hP α).isMonetaryRiskMeasure

/-- The discrete quantile (`VaR`) risk measure `finVaR P α` is monetary for `α ∈ (0, 1]`. -/
lemma isMonetaryRiskMeasure_finVaR {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
    (hP : IsProbDist P) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsMonetaryRiskMeasure (1 : Ω → ℝ) (finVaR P α) := by
  rw [isMonetaryRiskMeasure_iff]
  refine ⟨fun Z₁ Z₂ hZ ↦ ?_, fun Z c ↦ ?_⟩
  · obtain ⟨ω₂, _, hZ₂⟩ := exists_pos_eq_finVaR hP hα Z₂
    rw [finVaR_def, finVaR_def]
    refine csInf_le_csInf ⟨Z₂ ω₂ - (Z₂ ω₂ - finVaR P α Z₁), ?_⟩ ?_ ?_
    · rw [sub_sub_cancel]
      intro η hη
      have hα_le : α ≤ finCdf P Z₁ η := hη
      refine le_of_not_gt fun hlt ↦ ?_
      have hlt_mass := sum_lt_finVaR_lt hP hα Z₁
      have hcdf_le : finCdf P Z₁ η ≤ ∑ ω : Ω, {ω | Z₁ ω < finVaR P α Z₁}.indicator P ω := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        by_cases h1 : Z₁ ω ≤ η
        · rw [Set.indicator_of_mem (show ω ∈ {ω | Z₁ ω ≤ η} from h1),
            Set.indicator_of_mem (show ω ∈ {ω | Z₁ ω < finVaR P α Z₁} from h1.trans_lt hlt)]
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z₁ ω ≤ η} from h1)]
          exact Set.indicator_nonneg (fun _ _ ↦ hP.nonneg _) _
      linarith [hα_le, hcdf_le, hlt_mass]
    · exact ⟨Z₂ ω₂, hZ₂ ▸ le_finCdf_finVaR hP hα Z₂⟩
    · intro η hη
      have hα_le : α ≤ finCdf P Z₂ η := hη
      exact hα_le.trans (Finset.sum_le_sum fun ω _ ↦ by
        by_cases h2 : Z₂ ω ≤ η
        · rw [Set.indicator_of_mem (show ω ∈ {ω | Z₂ ω ≤ η} from h2),
            Set.indicator_of_mem (show ω ∈ {ω | Z₁ ω ≤ η} from (hZ ω).trans h2)]
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z₂ ω ≤ η} from h2)]
          exact Set.indicator_nonneg (fun _ _ ↦ hP.nonneg _) _)
  · have hsum : Z + c • (1 : Ω → ℝ) = fun ω ↦ c + Z ω := by ext ω; simp [add_comm]
    rw [hsum, finVaR_const_add hP hα c Z, add_comm]

/-- Continuity of `finVaR P α` for `α ∈ (0, 1]`. -/
lemma continuous_finVaR {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
    (hP : IsProbDist P) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    Continuous (finVaR P α) :=
  continuous_of_isMonetaryRiskMeasure (isMonetaryRiskMeasure_finVaR hP hα)

/-- Risk constancy of `finVaR P α` for `α ∈ (0, 1]`. -/
lemma isRealRiskConstancy_finVaR {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
    (hP : IsProbDist P) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsRealRiskConstancy (finVaR P α) := by
  have hm := isMonetaryRiskMeasure_finVaR hP hα
  refine isRealRiskConstancy_of_isMonetaryRiskMeasure hm ?_
  obtain ⟨ω₀, _, h0⟩ := exists_pos_eq_finVaR hP hα (0 : Ω → ℝ)
  exact h0.symm

/-- Non-convexity witness for `finVaR` on `Fin 3` under uniform probabilities at level `1 / 2`. -/
lemma not_isConvexRiskMeasure_finVaR_fin3 :
    let P : Fin 3 → ℝ := fun _ ↦ 1 / 3
    IsProbDist P ∧ ¬ IsConvexRiskMeasure (1 : Fin 3 → ℝ) (finVaR P (1 / 2)) := by
  intro P
  have hP : IsProbDist P := ⟨fun _ ↦ by norm_num, by simp [P]⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hP, fun hconv ↦ ?_⟩
  have hlt : finVaR P (1 / 2) (Set.indicator {0} 1) +
      finVaR P (1 / 2) (Set.indicator {1} 1) <
      finVaR P (1 / 2) (Set.indicator {0} 1 + Set.indicator {1} 1) := by
    have heq : ∀ Z : Fin 3 → ℝ, finVaR P (1 / 2) Z =
        rvValueAtRisk (uniformOn (Set.univ : Set (Fin 3))) (1 / 2) Z := by
      intro Z
      have hpmf : hP.toPMF.toMeasure = uniformOn (Set.univ : Set (Fin 3)) := by
        ext s _
        rw [PMF.toMeasure_apply_fintype]
        have hU : uniformOn (Set.univ : Set (Fin 3)) s =
            ∑ i : Fin 3, s.indicator (fun _ ↦ (1 / 3 : ENNReal)) i := by
          rw [uniformOn_univ, Fintype.card_fin]
          have hs : Measure.count s = ∑ i : Fin 3, s.indicator (fun _ ↦ (1 : ENNReal)) i := by
            classical
            have hfilt : s.toFinite.toFinset = Finset.univ.filter (· ∈ s) := by ext i; simp
            rw [Measure.count_apply_finite s s.toFinite, hfilt, Finset.card_eq_sum_ones,
              Nat.cast_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ s <;> simp [hi]
          rw [hs, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ s <;> simp [hi, div_eq_mul_inv]
        rw [hU]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ s
        · simp [hi, P]
        · simp [hi]
      rw [finVaR_eq_rvValueAtRisk hP ⟨by norm_num, by norm_num⟩ Z, hpmf]
    rw [heq, heq, heq]
    exact rvValueAtRisk_add_gt_uniformOn_fin3
  have hc := hconv.convexOn.2 (mem_univ (Set.indicator {0} 1)) (mem_univ (Set.indicator {1} 1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq_half : ∀ Z : Fin 3 → ℝ,
      finVaR P (1 / 2) ((1 / 2 : ℝ) • Z) = (1 / 2 : ℝ) * finVaR P (1 / 2) Z := by
    intro Z
    let S : Set ℝ := {η : ℝ | 1 / 2 ≤ finCdf P Z η}
    have hset : {η : ℝ | 1 / 2 ≤ finCdf P ((1 / 2 : ℝ) • Z) η} =
        (fun η ↦ (1 / 2 : ℝ) * η) '' S := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_image, S, finCdf_apply]
      constructor
      · intro h
        refine ⟨2 * η, ?_, by ring⟩
        have heq_sum : ∑ i : Fin 3, {i | Z i ≤ 2 * η}.indicator P i =
            ∑ i : Fin 3, {i | ((1 / 2 : ℝ) • Z) i ≤ η}.indicator P i :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : Z i ≤ 2 * η
            · rw [Set.indicator_of_mem (show i ∈ {i | Z i ≤ 2 * η} from hi),
                Set.indicator_of_mem (Set.mem_ofPred_eq.mpr (by
                  simp only [Pi.smul_apply, smul_eq_mul]; linarith))]
            · rw [Set.indicator_of_notMem (show i ∉ {i | Z i ≤ 2 * η} from hi),
                Set.indicator_of_notMem (fun hmem ↦ by
                  have hm : ((1 / 2 : ℝ) • Z) i ≤ η := hmem
                  simp only [Pi.smul_apply, smul_eq_mul] at hm
                  linarith)]
        exact heq_sum ▸ h
      · rintro ⟨η', hη', rfl⟩
        have heq_sum : ∑ i : Fin 3, {i | ((1 / 2 : ℝ) • Z) i ≤ 1 / 2 * η'}.indicator P i =
            ∑ i : Fin 3, {i | Z i ≤ η'}.indicator P i :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : Z i ≤ η'
            · rw [Set.indicator_of_mem (show i ∈ {i | Z i ≤ η'} from hi),
                Set.indicator_of_mem (Set.mem_ofPred_eq.mpr (by
                  simp only [Pi.smul_apply, smul_eq_mul]; linarith))]
            · rw [Set.indicator_of_notMem (show i ∉ {i | Z i ≤ η'} from hi),
                Set.indicator_of_notMem (fun hmem ↦ by
                  have hm : ((1 / 2 : ℝ) • Z) i ≤ 1 / 2 * η' := hmem
                  simp only [Pi.smul_apply, smul_eq_mul] at hm
                  linarith)]
        exact heq_sum ▸ hη'
    have hmem : finVaR P (1 / 2) Z ∈ S := le_finCdf_finVaR hP hhalf Z
    have hbdd : ∀ η ∈ S, finVaR P (1 / 2) Z ≤ η := by
      intro η hη
      by_contra! hlt'
      have hlt_mass := sum_lt_finVaR_lt hP hhalf Z
      have hcdf_le : finCdf P Z η ≤ ∑ ω, {ω | Z ω < finVaR P (1 / 2) Z}.indicator P ω :=
        Finset.sum_le_sum fun ω _ ↦ by
          by_cases h1 : Z ω ≤ η
          · rw [Set.indicator_of_mem (show ω ∈ {ω | Z ω ≤ η} from h1),
              Set.indicator_of_mem (show ω ∈ {ω | Z ω < finVaR P (1 / 2) Z} from h1.trans_lt hlt')]
          · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z ω ≤ η} from h1)]
            exact Set.indicator_nonneg (fun ω' _ ↦ hP.nonneg ω') ω
      have hη' : 1 / 2 ≤ finCdf P Z η := hη
      linarith [hη', hcdf_le, hlt_mass]
    rw [finVaR_def, hset]
    refine le_antisymm ?_ ?_
    · exact csInf_le
        ⟨(1 / 2 : ℝ) * finVaR P (1 / 2) Z, by rintro _ ⟨η, hη, rfl⟩; linarith [hbdd η hη]⟩
        ⟨finVaR P (1 / 2) Z, hmem, rfl⟩
    · refine le_csInf ⟨(1 / 2 : ℝ) * finVaR P (1 / 2) Z, finVaR P (1 / 2) Z, hmem, rfl⟩ ?_
      rintro _ ⟨η, hη, rfl⟩
      linarith [hbdd η hη]
  rw [← smul_add, heq_half, smul_eq_mul, smul_eq_mul] at hc
  linarith

/-- Mean-variance risk functional `𝔼[η] + λ · Var(η)` on a finite probability space. -/
def meanVarianceRisk {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (lam : ℝ) (η : Ω → ℝ) : ℝ :=
  expectationRisk P η + lam * ∑ ω : Ω, P ω * (η ω - expectationRisk P η) ^ 2

/-- Unfolding formula for `meanVarianceRisk`. -/
lemma meanVarianceRisk_def {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (lam : ℝ) (η : Ω → ℝ) :
    meanVarianceRisk P lam η =
      expectationRisk P η + lam * ∑ ω : Ω, P ω * (η ω - expectationRisk P η) ^ 2 :=
  rfl

/-- Evaluation formula for `meanVarianceRisk`. -/
@[simp, grind =]
lemma meanVarianceRisk_apply {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (lam : ℝ) (η : Ω → ℝ) :
    meanVarianceRisk P lam η =
      expectationRisk P η + lam * ∑ ω : Ω, P ω * (η ω - expectationRisk P η) ^ 2 :=
  rfl

/-- `meanVarianceRisk P lam` satisfies risk constancy when `IsProbDist P`. -/
lemma isRealRiskConstancy_meanVarianceRisk {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
    (hP : IsProbDist P) (lam : ℝ) : IsRealRiskConstancy (meanVarianceRisk P lam) := fun c ↦ by
  have hexp : expectationRisk P (fun _ ↦ c) = c := by
    rw [expectationRisk_apply, ← Finset.sum_mul, hP.sum_eq_one, one_mul]
  rw [meanVarianceRisk_apply, hexp]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- Continuity of `meanVarianceRisk P lam`. -/
lemma continuous_meanVarianceRisk {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (lam : ℝ) :
    Continuous (meanVarianceRisk P lam) := by
  have hexp : Continuous (expectationRisk P) := continuous_expectationRisk P
  rw [show meanVarianceRisk P lam =
      fun η ↦ expectationRisk P η + lam * ∑ ω : Ω, P ω * (η ω - expectationRisk P η) ^ 2
    from funext (meanVarianceRisk_apply P lam)]
  fun_prop

/-- For every `0 < lam`, `meanVarianceRisk` fails monotonicity on `Fin 2`. -/
lemma not_monotone_meanVarianceRisk {lam : ℝ} (hlam : 0 < lam) :
    ∃ (P : Fin 2 → ℝ), IsProbDist P ∧ ¬ Monotone (meanVarianceRisk P lam) := by
  let P : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP : IsProbDist P := ⟨fun _ ↦ by norm_num, by simp [P]⟩
  refine ⟨P, hP, fun hmono ↦ ?_⟩
  let c : ℝ := 4 / lam
  let η₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then -c else 0
  let η₂ : Fin 2 → ℝ := fun _ ↦ 0
  have hle : η₁ ≤ η₂ := fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, η₁, η₂, Left.neg_nonpos_iff]
      dsimp only [c]
      positivity
    · simp only [Fin.reduceFinMk, Fin.isValue, η₁, η₂]
      split_ifs with h
      · exact absurd h (by decide)
      · exact le_rfl
  have h12 := hmono hle
  have hR₂ : meanVarianceRisk P lam η₂ = 0 := by simp [η₂]
  have hexp₁ : expectationRisk P η₁ = -c / 2 := by
    rw [expectationRisk_apply, Fin.sum_univ_two]
    simp [P, η₁]; ring
  have hR₁ : meanVarianceRisk P lam η₁ = 2 / lam := by
    rw [meanVarianceRisk_apply, hexp₁, Fin.sum_univ_two]
    simp only [P, η₁, ↓reduceIte, Fin.isValue, one_ne_zero]
    have hcalc : (1 / 2 : ℝ) * (-c - -c / 2) ^ 2 + (1 / 2 : ℝ) * (0 - -c / 2) ^ 2 = c ^ 2 / 4 := by
      ring
    rw [hcalc]
    simp only [c]
    field_simp [hlam.ne']
    ring
  rw [hR₁, hR₂] at h12
  have hpos : 0 < 2 / lam := div_pos two_pos hlam
  linarith

/-- Mean-standard-deviation risk functional `𝔼[η] + λ · √Var(η)` on a finite probability
space. -/
def meanStdRisk {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (lam : ℝ) (η : Ω → ℝ) : ℝ :=
  expectationRisk P η + lam * Real.sqrt (∑ ω : Ω, P ω * (η ω - expectationRisk P η) ^ 2)

/-- Unfolding formula for `meanStdRisk`. -/
lemma meanStdRisk_def {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (lam : ℝ) (η : Ω → ℝ) :
    meanStdRisk P lam η =
      expectationRisk P η + lam * Real.sqrt (∑ ω : Ω, P ω * (η ω - expectationRisk P η) ^ 2) :=
  rfl

/-- Evaluation formula for `meanStdRisk`. -/
@[simp, grind =]
lemma meanStdRisk_apply {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (lam : ℝ) (η : Ω → ℝ) :
    meanStdRisk P lam η =
      expectationRisk P η + lam * Real.sqrt (∑ ω : Ω, P ω * (η ω - expectationRisk P η) ^ 2) :=
  rfl

/-- `meanStdRisk P lam` satisfies risk constancy when `IsProbDist P`. -/
lemma isRealRiskConstancy_meanStdRisk {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
    (hP : IsProbDist P) (lam : ℝ) : IsRealRiskConstancy (meanStdRisk P lam) := fun c ↦ by
  have hexp : expectationRisk P (fun _ ↦ c) = c := by
    rw [expectationRisk_apply, ← Finset.sum_mul, hP.sum_eq_one, one_mul]
  rw [meanStdRisk_apply, hexp]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, Real.sqrt_zero, add_zero]

/-- Continuity of `meanStdRisk P lam`. -/
lemma continuous_meanStdRisk {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (lam : ℝ) :
    Continuous (meanStdRisk P lam) := by
  have hexp : Continuous (expectationRisk P) := continuous_expectationRisk P
  rw [show meanStdRisk P lam =
      fun η ↦ expectationRisk P η +
        lam * Real.sqrt (∑ ω : Ω, P ω * (η ω - expectationRisk P η) ^ 2)
    from funext (meanStdRisk_apply P lam)]
  fun_prop

/-- For every `0 < lam`, `meanStdRisk` fails monotonicity on `Fin 2`. -/
lemma not_monotone_meanStdRisk {lam : ℝ} (hlam : 0 < lam) :
    ∃ (P : Fin 2 → ℝ), IsProbDist P ∧ ¬ Monotone (meanStdRisk P lam) := by
  let p : ℝ := min (1 / 2 : ℝ) (lam ^ 2 / (2 * (1 + lam ^ 2)))
  have hp_pos : 0 < p := lt_min (by norm_num) (div_pos (sq_pos_of_pos hlam) (by positivity))
  have hp_le : p ≤ 1 / 2 := min_le_left _ _
  have hp_lt : p < lam ^ 2 * (1 - p) := by
    have h1 : p ≤ lam ^ 2 / (2 * (1 + lam ^ 2)) := min_le_right _ _
    have h2 : 1 / 2 ≤ 1 - p := by linarith
    have h3 : p * (1 + lam ^ 2) ≤ lam ^ 2 / 2 := by
      calc p * (1 + lam ^ 2) ≤ (lam ^ 2 / (2 * (1 + lam ^ 2))) * (1 + lam ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = lam ^ 2 / 2 := by field_simp
    have h4 : p < lam ^ 2 * (1 - p) := by
      have hp2 : p * (1 + lam ^ 2) < lam ^ 2 := by linarith [sq_pos_of_pos hlam]
      linarith
    exact h4
  let P : Fin 2 → ℝ := fun i ↦ if i = 0 then p else 1 - p
  have hP : IsProbDist P := ⟨fun i ↦ by fin_cases i <;> simp [P] <;> linarith, by
    rw [Fin.sum_univ_two]; simp [P]⟩
  refine ⟨P, hP, fun hmono ↦ ?_⟩
  let η₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
  let η₂ : Fin 2 → ℝ := fun _ ↦ 0
  have hle : η₁ ≤ η₂ := fun i ↦ by fin_cases i <;> simp [η₁, η₂]
  have h12 := hmono hle
  have hR₂ : meanStdRisk P lam η₂ = 0 := by simp [η₂]
  have hexp₁ : expectationRisk P η₁ = -p := by
    rw [expectationRisk_apply, Fin.sum_univ_two]; simp [P, η₁]
  have hvar₁ : ∑ ω : Fin 2, P ω * (η₁ ω - expectationRisk P η₁) ^ 2 = p * (1 - p) := by
    rw [Fin.sum_univ_two, hexp₁]; simp [P, η₁]; ring
  have hR₁ : meanStdRisk P lam η₁ = -p + lam * Real.sqrt (p * (1 - p)) := by
    rw [meanStdRisk_apply, hvar₁, hexp₁]
  rw [hR₁, hR₂] at h12
  have hsqrt : p < lam * Real.sqrt (p * (1 - p)) := by
    have hsq : p ^ 2 < (lam * Real.sqrt (p * (1 - p))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hp_pos.le (by linarith))]
      nlinarith [mul_lt_mul_of_pos_left hp_lt hp_pos]
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hlam.le (Real.sqrt_nonneg _)) hsq
  linarith

end StandardExamples

end Papers.arxiv_2310_09844

end
