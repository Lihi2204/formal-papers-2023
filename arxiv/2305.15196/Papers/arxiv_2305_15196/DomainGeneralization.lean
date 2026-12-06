module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonhun Lee, Myeongho Jeon, Myungjoo Kang,
   Kyunghyun Park, "Feature-aligned N-BEATS with Sinkhorn divergence", arXiv:2305.15196 (v1),
   https://arxiv.org/abs/2305.15196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.IntegralProbabilityMetric.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Hypothesis-Class Divergences, Domain Risk, and Simplex Marginal Mixtures

This module formalizes the hypothesis-class divergences `d_H` and `d_{H̃}`, their identification
with `2 * MeasureTheory.ipmDist` on indicator hypothesis classes, expected `L¹` domain risk,
convex-hull marginal mixtures over the standard simplex
`Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ ⇑t.weights)`, attainment of minimum
divergence mixture weights and source-hull measures, and the covariate-conditional labeling
discrepancy from Section 2 of Joonhun Lee, Myeongho Jeon, Myungjoo Kang, and Kyunghyun Park,
*Feature-aligned N-BEATS with Sinkhorn divergence* (`arXiv:2305.15196v1`).

## Main declarations

* `Papers.arxiv_2305_15196.tildeHypothesisSet`,
  `Papers.arxiv_2305_15196.indicatorHypothesisSet`,
  `Papers.arxiv_2305_15196.hDivergence`, `Papers.arxiv_2305_15196.tildeHDivergence`,
  `Papers.arxiv_2305_15196.hDivergence_eq_two_mul_ipmDist`,
  `Papers.arxiv_2305_15196.tildeHDivergence_eq_two_mul_ipmDist`: thresholded pairwise-difference
  and indicator hypothesis classes, divergences `d_H`, `d_{H̃}`, and their IPM bridge.
* `Papers.arxiv_2305_15196.domainRisk`, `Papers.arxiv_2305_15196.domainRisk_eq_joint_integral`:
  expected `L¹` risk under marginal and deterministic-labeling joint measures.
* `Papers.arxiv_2305_15196.mixtureMarginal`, `Papers.arxiv_2305_15196.sourceMarginalHull`,
  `Papers.arxiv_2305_15196.isProbabilityMeasure_mixtureMarginal`,
  `Papers.arxiv_2305_15196.integral_mixtureMarginal`,
  `Papers.arxiv_2305_15196.exists_isMinOn_hDivergence_stdSimplex`,
  `Papers.arxiv_2305_15196.exists_isMinOn_tildeHDivergence_stdSimplex`,
  `Papers.arxiv_2305_15196.exists_isMinOn_hDivergence_sourceMarginalHull`,
  `Papers.arxiv_2305_15196.exists_isMinOn_tildeHDivergence_sourceMarginalHull`: convex-hull
  marginal mixtures over `Δ_K` and attainment of minimum divergence weights and measures.
* `Papers.arxiv_2305_15196.lambdaDiscrepancy`, `Papers.arxiv_2305_15196.offDiagSourcePairs`:
  covariate-conditional labeling discrepancy `λ_{(ℙ^T_𝒳, ℙ^*_𝒳)}` and off-diagonal source pairs.

## Source correspondence

From `iclr2024_final.tex` (`arXiv:2305.15196v1`):
* Section 2 (lines 148–153): `tildeHypothesisSet`, `indicatorHypothesisSet`,
  `hDivergence`, `tildeHDivergence`, `hDivergence_eq_two_mul_ipmDist`,
  `tildeHDivergence_eq_two_mul_ipmDist`, `domainRisk`, `domainRisk_eq_joint_integral`.
* Proposition 2.1 (lines 154–161): `mixtureMarginal`, `sourceMarginalHull`,
  `exists_isMinOn_hDivergence_stdSimplex`, `exists_isMinOn_tildeHDivergence_stdSimplex`,
  `exists_isMinOn_hDivergence_sourceMarginalHull`,
  `exists_isMinOn_tildeHDivergence_sourceMarginalHull`, `lambdaDiscrepancy`, `offDiagSourcePairs`.

## Formalization notes

None for the definitions and optimal-weight existence theorems in this file; see
`Papers.arxiv_2305_15196.DomainRiskBound` and `Papers.arxiv_2305_15196.DomainCounterexamples`
for the repaired multi-source risk bound and counterexamples for Proposition 2.1.
-/

public section

namespace Papers.arxiv_2305_15196

open MeasureTheory BigOperators Convexity

/-! ### Thresholded pairwise-difference hypotheses and `H`-divergences -/

/-- Thresholded pairwise-difference hypothesis set
`{x ↦ sign(|h(x) - h'(x)| - t) | h, h' ∈ H, t ∈ [0, 1]}` associated with a hypothesis class `H` on
`ℝ^α`. -/
@[nolint defsWithUnderscore]
def tildeHypothesisSet {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ)) :
    Set (EuclideanSpace ℝ (Fin α) → ℝ) :=
  {g | ∃ h ∈ H, ∃ h' ∈ H, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    g = fun x ↦ Real.sign (|h x - h' x| - t)}

theorem tildeHypothesisSet_def {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ)) :
    tildeHypothesisSet H =
      {g | ∃ h ∈ H, ∃ h' ∈ H, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        g = fun x ↦ Real.sign (|h x - h' x| - t)} := by rfl

@[simp]
theorem mem_tildeHypothesisSet_iff {α : ℕ} {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    {g : EuclideanSpace ℝ (Fin α) → ℝ} :
    g ∈ tildeHypothesisSet H ↔
      ∃ h ∈ H, ∃ h' ∈ H, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        g = fun x ↦ Real.sign (|h x - h' x| - t) := by rfl

private lemma measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma measurable_abs_sub {X : Type*} [MeasurableSpace X] {u v : X → ℝ}
    (hu : Measurable u) (hv : Measurable v) : Measurable fun x ↦ |u x - v x| :=
  continuous_abs.measurable.comp (hu.sub hv)

/-- Every function in `tildeHypothesisSet H` is Borel measurable whenever every hypothesis in `H`
is Borel measurable. -/
theorem measurable_of_mem_tildeHypothesisSet {α : ℕ} {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    (hH : ∀ h ∈ H, Measurable h) {g : EuclideanSpace ℝ (Fin α) → ℝ}
    (hg : g ∈ tildeHypothesisSet H) : Measurable g := by
  rcases hg with ⟨h, hh, h', hh', t, _, rfl⟩
  exact measurable_real_sign.comp ((measurable_abs_sub (hH h hh) (hH h' hh')).sub measurable_const)

/-- Hypothesis-class divergence
`d_H(μ, ν) = 2 sup_{h ∈ H} |∫ 1_{h(x)=1} dμ(x) - ∫ 1_{h(x)=1} dν(x)|` between two measures `μ`
and `ν` on `ℝ^α`. -/
@[nolint defsWithUnderscore]
noncomputable def hDivergence {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) : ℝ :=
  2 * sSup ((fun h ↦
    |(∫ x, ({x | h x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator
        (1 : EuclideanSpace ℝ (Fin α) → ℝ) x ∂μ) -
      ∫ x, ({x | h x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator
        (1 : EuclideanSpace ℝ (Fin α) → ℝ) x ∂ν|) '' H)

theorem hDivergence_def {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) :
    hDivergence H μ ν =
      2 * sSup ((fun h ↦
        |(∫ x, ({x | h x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator
            (1 : EuclideanSpace ℝ (Fin α) → ℝ) x ∂μ) -
          ∫ x, ({x | h x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator
            (1 : EuclideanSpace ℝ (Fin α) → ℝ) x ∂ν|) '' H) := by rfl

/-- Thresholded pairwise-difference divergence `d_{H̃}(μ, ν) = d_{tildeHypothesisSet H}(μ, ν)`
between two measures `μ` and `ν` on `ℝ^α`. -/
@[nolint defsWithUnderscore]
noncomputable def tildeHDivergence {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) : ℝ :=
  hDivergence (tildeHypothesisSet H) μ ν

theorem tildeHDivergence_def {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) :
    tildeHDivergence H μ ν = hDivergence (tildeHypothesisSet H) μ ν := by rfl

/-- Indicator hypothesis class `{x ↦ 1_{h(x)=1} | h ∈ H}` on `ℝ^α` associated with `H`. -/
@[nolint defsWithUnderscore]
noncomputable def indicatorHypothesisSet {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ)) :
    Set (EuclideanSpace ℝ (Fin α) → ℝ) :=
  (fun h : EuclideanSpace ℝ (Fin α) → ℝ ↦
    ({x | h x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator
      (1 : EuclideanSpace ℝ (Fin α) → ℝ)) '' H

theorem indicatorHypothesisSet_def {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ)) :
    indicatorHypothesisSet H =
      (fun h : EuclideanSpace ℝ (Fin α) → ℝ ↦
        ({x | h x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator
          (1 : EuclideanSpace ℝ (Fin α) → ℝ)) '' H := by rfl

@[simp]
theorem mem_indicatorHypothesisSet_iff {α : ℕ} {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    {g : EuclideanSpace ℝ (Fin α) → ℝ} :
    g ∈ indicatorHypothesisSet H ↔
      ∃ h ∈ H,
        ({x | h x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator
          (1 : EuclideanSpace ℝ (Fin α) → ℝ) = g := by rfl

private noncomputable abbrev eventInd {α : ℕ} (h : EuclideanSpace ℝ (Fin α) → ℝ) :
    EuclideanSpace ℝ (Fin α) → ℝ :=
  ({x | h x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator (1 : EuclideanSpace ℝ (Fin α) → ℝ)

private lemma eventInd_mem_Icc {α : ℕ} (h : EuclideanSpace ℝ (Fin α) → ℝ)
    (x : EuclideanSpace ℝ (Fin α)) : eventInd h x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : h x = 1 <;> simp [eventInd, hx]

private lemma integrable_of_measurable_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ϕ : X → ℝ} (hϕ : Measurable ϕ) (B : ℝ) (hB : ∀ x, ‖ϕ x‖ ≤ B) :
    Integrable ϕ μ :=
  Integrable.of_bound hϕ.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

private lemma eventInd_norm_le_one {α : ℕ} (h : EuclideanSpace ℝ (Fin α) → ℝ)
    (x : EuclideanSpace ℝ (Fin α)) : ‖eventInd h x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (eventInd_mem_Icc h x).1]
  exact (eventInd_mem_Icc h x).2

private lemma integrable_eventInd {α : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin α)))
    [IsFiniteMeasure μ] {h : EuclideanSpace ℝ (Fin α) → ℝ} (hh : Measurable h) :
    Integrable (eventInd h) μ :=
  integrable_of_measurable_bdd (measurable_one.indicator (hh (measurableSet_singleton 1))) 1
    (eventInd_norm_le_one h)

private lemma abs_integral_eventInd_le {α : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin α)))
    [IsFiniteMeasure ρ] {h : EuclideanSpace ℝ (Fin α) → ℝ} (hh : Measurable h) :
    |∫ x, eventInd h x ∂ρ| ≤ (ρ Set.univ).toReal := by
  have h1 : |∫ x, eventInd h x ∂ρ| ≤ ∫ x, ‖eventInd h x‖ ∂ρ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (eventInd h)
  refine h1.trans ((integral_mono (integrable_eventInd ρ hh).norm (integrable_const (1 : ℝ))
    (eventInd_norm_le_one h)).trans_eq ?_)
  rw [integral_const, smul_eq_mul, Measure.real_def, mul_one]

private lemma integral_eventInd_mem_Icc {α : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin α)))
    [IsProbabilityMeasure μ] (h : EuclideanSpace ℝ (Fin α) → ℝ) :
    (∫ x, eventInd h x ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun x ↦ (eventInd_mem_Icc h x).1, ?_⟩
  by_cases hi : Integrable (eventInd h) μ
  · exact (integral_mono hi (integrable_const (1 : ℝ)) fun x ↦ (eventInd_mem_Icc h x).2).trans_eq
      (by simp)
  · rw [integral_undef hi]; exact zero_le_one

private lemma abs_integral_eventInd_sub_le_one {α : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : EuclideanSpace ℝ (Fin α) → ℝ) :
    |(∫ x, eventInd h x ∂μ) - ∫ x, eventInd h x ∂ν| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(integral_eventInd_mem_Icc μ h).1, (integral_eventInd_mem_Icc ν h).2],
    by linarith [(integral_eventInd_mem_Icc μ h).2, (integral_eventInd_mem_Icc ν h).1]⟩

private lemma bddAbove_hDivergence_image {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove ((fun h ↦ |(∫ x, eventInd h x ∂μ) - ∫ x, eventInd h x ∂ν|) '' H) :=
  ⟨1, by rintro _ ⟨h, _, rfl⟩; exact abs_integral_eventInd_sub_le_one μ ν h⟩

/-- For a class `H` of Borel-measurable hypotheses and finite measures `μ`, `ν` on `ℝ^α`,
`hDivergence H μ ν` equals `2 * MeasureTheory.ipmDist (indicatorHypothesisSet H) μ ν`. -/
theorem hDivergence_eq_two_mul_ipmDist {α : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)} (hH : ∀ h ∈ H, Measurable h)
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hDivergence H μ ν = 2 * MeasureTheory.ipmDist (indicatorHypothesisSet H) μ ν := by
  rw [hDivergence_def]
  congr 1
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp [indicatorHypothesisSet]
  · set S : Set ℝ := (fun h ↦ |(∫ x, eventInd h x ∂μ) - ∫ x, eventInd h x ∂ν|) '' H
    have hbdd : BddAbove S := ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, by
      rintro _ ⟨h, hh, rfl⟩
      exact (abs_sub _ _).trans
        (add_le_add (abs_integral_eventInd_le μ (hH h hh)) (abs_integral_eventInd_le ν (hH h hh)))⟩
    have hed_le : ipmEDist (indicatorHypothesisSet H) μ ν ≤ ENNReal.ofReal (sSup S) :=
      ipmEDist_le_ofReal (by rintro _ ⟨h, hh, rfl⟩; exact ⟨integrable_eventInd μ (hH h hh),
        integrable_eventInd ν (hH h hh), le_csSup hbdd ⟨h, hh, rfl⟩⟩)
    have hfin : ipmEDist (indicatorHypothesisSet H) μ ν ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hed_le
    refine le_antisymm (csSup_le (hne.image _) ?_)
      (ipmDist_le (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) ?_)
    · rintro _ ⟨h, hh, rfl⟩
      exact abs_integral_sub_le_ipmDist (Set.mem_image_of_mem _ hh)
        (integrable_eventInd μ (hH h hh))
        (integrable_eventInd ν (hH h hh)) hfin
    · rintro _ ⟨h, hh, rfl⟩
      exact ⟨integrable_eventInd μ (hH h hh), integrable_eventInd ν (hH h hh),
        le_csSup hbdd ⟨h, hh, rfl⟩⟩

/-- For a class `H` of Borel-measurable hypotheses and finite measures `μ`, `ν` on `ℝ^α`,
`tildeHDivergence H μ ν` equals
`2 * MeasureTheory.ipmDist (indicatorHypothesisSet (tildeHypothesisSet H)) μ ν`. -/
theorem tildeHDivergence_eq_two_mul_ipmDist {α : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)} (hH : ∀ h ∈ H, Measurable h)
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tildeHDivergence H μ ν =
      2 * MeasureTheory.ipmDist (indicatorHypothesisSet (tildeHypothesisSet H)) μ ν := by
  rw [tildeHDivergence_def]
  exact hDivergence_eq_two_mul_ipmDist (fun _ hg ↦ measurable_of_mem_tildeHypothesisSet hH hg) μ ν

/-- Whenever every `g ∈ G` induces equal `{x | g x = 1}` indicator integrals under `μ` and `ν`,
the hypothesis-class divergence `hDivergence G μ ν` vanishes. -/
theorem hDivergence_eq_zero_of_forall_eq {α : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin α) → ℝ)} {μ ν : Measure (EuclideanSpace ℝ (Fin α))}
    (h_eq : ∀ g ∈ G,
      (∫ x, ({x | g x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator
          (1 : EuclideanSpace ℝ (Fin α) → ℝ) x ∂μ) =
        ∫ x, ({x | g x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator
          (1 : EuclideanSpace ℝ (Fin α) → ℝ) x ∂ν) :
    hDivergence G μ ν = 0 := by
  rw [hDivergence_def]
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  · have himg : ((fun g ↦ |(∫ x, eventInd g x ∂μ) - ∫ x, eventInd g x ∂ν|) '' G) = {0} := by
      ext v; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨g, hg, rfl⟩; rw [h_eq g hg, sub_self, abs_zero],
        fun hv ↦ ⟨hne.some, hne.some_mem, by subst hv; rw [h_eq _ hne.some_mem, sub_self,
          abs_zero]⟩⟩
    change 2 * sSup ((fun g ↦ |(∫ x, eventInd g x ∂μ) - ∫ x, eventInd g x ∂ν|) '' G) = 0
    rw [himg, csSup_singleton, mul_zero]

/-- Symmetry of the hypothesis-class divergence `hDivergence`. -/
theorem hDivergence_symm {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) :
    hDivergence H μ ν = hDivergence H ν μ := by
  rw [hDivergence_def, hDivergence_def]
  congr 2; ext y; simp only [Set.mem_image]
  exact exists_congr fun h ↦ and_congr_right fun _ ↦ by rw [abs_sub_comm]

/-- Self-divergence vanishes: `hDivergence H μ μ = 0`. -/
@[simp]
theorem hDivergence_self {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ : Measure (EuclideanSpace ℝ (Fin α))) :
    hDivergence H μ μ = 0 :=
  hDivergence_eq_zero_of_forall_eq fun _ _ ↦ rfl

/-- Nonnegativity of `hDivergence H μ ν`. -/
theorem hDivergence_nonneg {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) :
    0 ≤ hDivergence H μ ν := by
  rw [hDivergence_def]
  exact mul_nonneg zero_le_two (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))

/-- Nonnegativity of `tildeHDivergence H μ ν`. -/
theorem tildeHDivergence_nonneg {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) :
    0 ≤ tildeHDivergence H μ ν :=
  hDivergence_nonneg (tildeHypothesisSet H) μ ν

/-- For probability measures `μ` and `ν`, `hDivergence H μ ν ≤ 2`. -/
theorem hDivergence_le_two {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ν : Measure (EuclideanSpace ℝ (Fin α))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hDivergence H μ ν ≤ 2 := by
  rw [hDivergence_def]
  have hle : sSup ((fun h ↦ |(∫ x, eventInd h x ∂μ) - ∫ x, eventInd h x ∂ν|) '' H) ≤ 1 :=
    Real.sSup_le (by rintro _ ⟨h, _, rfl⟩; exact abs_integral_eventInd_sub_le_one μ ν h) zero_le_one
  linarith

/-- Triangle inequality for `hDivergence` across probability measures `μ`, `ρ`, and `ν`. -/
theorem hDivergence_triangle {α : ℕ} (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
    (μ ρ ν : Measure (EuclideanSpace ℝ (Fin α)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    hDivergence H μ ν ≤ hDivergence H μ ρ + hDivergence H ρ ν := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp [hDivergence_def]
  · rw [hDivergence_def, hDivergence_def, hDivergence_def]
    have hsup :
        sSup ((fun h ↦ |(∫ x, eventInd h x ∂μ) - ∫ x, eventInd h x ∂ν|) '' H) ≤
          sSup ((fun h ↦ |(∫ x, eventInd h x ∂μ) - ∫ x, eventInd h x ∂ρ|) '' H) +
            sSup ((fun h ↦ |(∫ x, eventInd h x ∂ρ) - ∫ x, eventInd h x ∂ν|) '' H) :=
      csSup_le (hne.image _) (by
        rintro _ ⟨h, hh, rfl⟩
        exact (abs_sub_le _ _ _).trans (add_le_add
          (le_csSup (bddAbove_hDivergence_image H μ ρ) ⟨h, hh, rfl⟩)
          (le_csSup (bddAbove_hDivergence_image H ρ ν) ⟨h, hh, rfl⟩)))
    linarith

/-! ### Expected `L¹` risk, convex-hull marginal mixtures, and optimal simplex weights -/

/-- Expected `L¹` risk `∫ |h(x) - f(x)| dμ(x)` of a hypothesis `h` relative to a labeling function
`f` under a marginal measure `μ` on `ℝ^α`. -/
@[nolint defsWithUnderscore]
noncomputable def domainRisk {α : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin α)))
    (f h : EuclideanSpace ℝ (Fin α) → ℝ) : ℝ :=
  ∫ x, |h x - f x| ∂μ

theorem domainRisk_def {α : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin α)))
    (f h : EuclideanSpace ℝ (Fin α) → ℝ) :
    domainRisk μ f h = ∫ x, |h x - f x| ∂μ := by
  rfl

/-- Under deterministic `i`-th output labeling `z.2 i = f z.1` `P`-almost everywhere, the marginal
risk `domainRisk P.fst f h` coincides with the joint integral `∫ z, |h z.1 - z.2 i| ∂P`. -/
theorem domainRisk_eq_joint_integral {α β : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) (i : Fin β)
    {f h : EuclideanSpace ℝ (Fin α) → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hlabel : ∀ᵐ z ∂P, z.2 i = f z.1) :
    domainRisk P.fst f h = ∫ z, |h z.1 - z.2 i| ∂P := by
  rw [domainRisk_def, Measure.fst]
  rw [integral_map_of_stronglyMeasurable measurable_fst
    (measurable_abs_sub hh hf).stronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hlabel] with z hz
  simp [hz]

/-- Convex-combination marginal measure `∑_{k=1}^K π_k ℙ^k_𝒳` on `ℝ^α` induced by `K` source joint
measures `P` and weight vector `π : Fin K → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def mixtureMarginal {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (π : Fin K → ℝ) : Measure (EuclideanSpace ℝ (Fin α)) :=
  ∑ k : Fin K, ENNReal.ofReal (π k) • (P k).fst

theorem mixtureMarginal_def {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (π : Fin K → ℝ) :
    mixtureMarginal P π = ∑ k : Fin K, ENNReal.ofReal (π k) • (P k).fst := by
  rfl

/-- Convex hull `Λ = {∑_{k=1}^K π_k ℙ^k_𝒳 | π ∈ Δ_K}` of the `K` source marginal distributions on
`ℝ^α` indexed over the standard simplex. -/
@[nolint defsWithUnderscore]
noncomputable def sourceMarginalHull {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) :
    Set (Measure (EuclideanSpace ℝ (Fin α))) :=
  mixtureMarginal P '' Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)

theorem sourceMarginalHull_def {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))) :
    sourceMarginalHull P =
      mixtureMarginal P '' Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ) := by
  rfl

@[simp]
theorem mem_sourceMarginalHull_iff {α β K : ℕ}
    {P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))}
    {μ : Measure (EuclideanSpace ℝ (Fin α))} :
    μ ∈ sourceMarginalHull P ↔
      ∃ π ∈ Set.range (fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)),
        mixtureMarginal P π = μ := by
  rfl

private lemma measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (ν : ι → Measure X) (E : Set X) :
    (∑ i ∈ s, ν i) E = ∑ i ∈ s, ν i E := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

/-- When each `P k` is a probability measure and `π` lies in the standard simplex, the
convex-combination marginal `mixtureMarginal P π` is a probability measure on `ℝ^α`. -/
theorem isProbabilityMeasure_mixtureMarginal {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] {π : Fin K → ℝ}
    (hπ : π ∈ Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) :
    IsProbabilityMeasure (mixtureMarginal P π) := by
  obtain ⟨hπ_nonneg, hπ_sum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ
  refine ⟨?_⟩
  rw [mixtureMarginal_def, measure_finset_sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hπ_nonneg k, hπ_sum, ENNReal.ofReal_one]

private lemma integral_finset_sum_smul_measure {α K : ℕ}
    (s : Finset (Fin K)) (c : Fin K → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin α))) [∀ k, IsFiniteMeasure (ν k)]
    {ϕ : EuclideanSpace ℝ (Fin α) → ℝ} (hϕ : Measurable ϕ) (B : ℝ) (hB : ∀ x, ‖ϕ x‖ ≤ B) :
    (∫ x, ϕ x ∂(∑ k ∈ s, ENNReal.ofReal (c k) • ν k)) =
      ∑ k ∈ s, c k * ∫ x, ϕ x ∂(ν k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hfin_a : IsFiniteMeasure (ENNReal.ofReal (c a) • ν a) := ⟨by
      rw [smul_apply,
        smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hfin_t : IsFiniteMeasure (∑ k ∈ t, ENNReal.ofReal (c k) • ν k) := ⟨by
      rw [measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun k _ ↦ by
        rw [smul_apply,
          smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    rw [integral_add_measure (integrable_of_measurable_bdd hϕ B hB)
      (integrable_of_measurable_bdd hϕ B hB), integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (hc a (Finset.mem_cons_self a t)),
      ih fun k hk ↦ hc k (Finset.mem_cons_of_mem hk)]

/-- Integral of a bounded Borel-measurable function `ϕ` against `mixtureMarginal P π` for simplex
weights `π` decomposes as `∑ k, π k * ∫ x, ϕ x ∂(P k).fst`. -/
theorem integral_mixtureMarginal {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] {π : Fin K → ℝ}
    (hπ : π ∈ Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))
    {ϕ : EuclideanSpace ℝ (Fin α) → ℝ} (hϕ : Measurable ϕ) (B : ℝ) (hB : ∀ x, ‖ϕ x‖ ≤ B) :
    (∫ x, ϕ x ∂(mixtureMarginal P π)) = ∑ k : Fin K, π k * ∫ x, ϕ x ∂(P k).fst := by
  obtain ⟨hπ_nonneg, _⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ
  exact integral_finset_sum_smul_measure Finset.univ π (fun k _ ↦ hπ_nonneg k)
    (fun k ↦ (P k).fst) hϕ B hB

private lemma hDivergence_mixtureMarginal_le {α β K : ℕ}
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)}
    (hH : ∀ h ∈ H, Measurable h) {π π' : Fin K → ℝ}
    (hπ : π ∈ Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))
    (hπ' : π' ∈ Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) :
    hDivergence H (mixtureMarginal P π) (mixtureMarginal P π') ≤
      2 * ∑ k : Fin K, |π k - π' k| := by
  rw [hDivergence_def]
  have hsup :
      sSup ((fun h ↦ |(∫ x, eventInd h x ∂(mixtureMarginal P π)) -
          ∫ x, eventInd h x ∂(mixtureMarginal P π')|) '' H) ≤
        ∑ k : Fin K, |π k - π' k| := by
    refine Real.sSup_le ?_ (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
    rintro _ ⟨h, hh, rfl⟩
    dsimp only
    have hmeas : Measurable (eventInd h) :=
      measurable_one.indicator ((hH h hh) (measurableSet_singleton 1))
    rw [integral_mixtureMarginal P hπ hmeas 1 (eventInd_norm_le_one h),
      integral_mixtureMarginal P hπ' hmeas 1 (eventInd_norm_le_one h), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← sub_mul, abs_mul]
    have hk := integral_eventInd_mem_Icc (P k).fst h
    exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg hk.1]; exact hk.2)
  linarith

/-- For `K ≥ 1` and a class `H` of Borel-measurable hypotheses, the target-to-mixture divergence
`π ↦ hDivergence H PT.fst (mixtureMarginal P π)` attains a minimum on the standard simplex. -/
theorem exists_isMinOn_hDivergence_stdSimplex {α β K : ℕ} (hK : 1 ≤ K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure PT]
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)} (hH : ∀ h ∈ H, Measurable h) :
    ∃ πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)),
      IsMinOn (fun π ↦ hDivergence H PT.fst (mixtureMarginal P π))
        (Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) πStar := by
  have hne_idx : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  refine (isCompact_range
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).continuous).exists_isMinOn
    (Set.range_nonempty _) (Metric.continuousOn_iff.mpr fun π hπ ε hε ↦ ?_)
  refine ⟨ε / (2 * (K : ℝ) + 1), div_pos hε (by positivity), fun π' hπ' hdist ↦ ?_⟩
  have hprob_π := isProbabilityMeasure_mixtureMarginal P hπ
  have hprob_π' := isProbabilityMeasure_mixtureMarginal P hπ'
  have htri₁ := hDivergence_triangle H PT.fst (mixtureMarginal P π) (mixtureMarginal P π')
  have htri₂ := hDivergence_triangle H PT.fst (mixtureMarginal P π') (mixtureMarginal P π)
  rw [hDivergence_symm H (mixtureMarginal P π') (mixtureMarginal P π)] at htri₂
  rw [Real.dist_eq]
  have habs :
      |hDivergence H PT.fst (mixtureMarginal P π') -
          hDivergence H PT.fst (mixtureMarginal P π)| ≤
        hDivergence H (mixtureMarginal P π) (mixtureMarginal P π') :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : 2 * ∑ k : Fin K, |π k - π' k| ≤ 2 * (K : ℝ) * dist π' π := by
    have h1 : ∑ k : Fin K, |π k - π' k| ≤ (K : ℝ) * dist π' π := by
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
        (abs_sub_comm (π k) (π' k)).trans_le (dist_le_pi_dist π' π k)
    linarith
  have h1 : (2 * (K : ℝ) + 1) * dist π' π < ε := (lt_div_iff₀' (by positivity)).mp hdist
  have hdist_nonneg : 0 ≤ dist π' π := dist_nonneg
  linarith [habs.trans ((hDivergence_mixtureMarginal_le P hH hπ hπ').trans hsum)]

/-- For `K ≥ 1` and a class `H` of Borel-measurable hypotheses, the thresholded divergence
`π ↦ tildeHDivergence H PT.fst (mixtureMarginal P π)` attains a minimum on the standard
simplex. -/
theorem exists_isMinOn_tildeHDivergence_stdSimplex {α β K : ℕ} (hK : 1 ≤ K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure PT]
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)} (hH : ∀ h ∈ H, Measurable h) :
    ∃ πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)),
      IsMinOn (fun π ↦ tildeHDivergence H PT.fst (mixtureMarginal P π))
        (Set.range fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) πStar :=
  exists_isMinOn_hDivergence_stdSimplex hK P PT fun _ hg ↦
    measurable_of_mem_tildeHypothesisSet hH hg

/-- For `K ≥ 1` and a class `H` of Borel-measurable hypotheses, the target-to-source-hull
divergence `μ ↦ hDivergence H PT.fst μ` attains its minimum over `sourceMarginalHull P` at
`mixtureMarginal P πStar` for some weight vector `πStar` in the standard simplex. -/
theorem exists_isMinOn_hDivergence_sourceMarginalHull {α β K : ℕ} (hK : 1 ≤ K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure PT]
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)} (hH : ∀ h ∈ H, Measurable h) :
    ∃ πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)),
      IsMinOn (fun μ ↦ hDivergence H PT.fst μ) (sourceMarginalHull P)
        (mixtureMarginal P πStar) := by
  obtain ⟨πStar, hπStar, hmin⟩ := exists_isMinOn_hDivergence_stdSimplex hK P PT hH
  exact ⟨πStar, hπStar, by rintro _ ⟨π, hπ, rfl⟩; exact hmin hπ⟩

/-- For `K ≥ 1` and a class `H` of Borel-measurable hypotheses, the thresholded
target-to-source-hull divergence `μ ↦ tildeHDivergence H PT.fst μ` attains its minimum over
`sourceMarginalHull P` at `mixtureMarginal P πStar` for some weight vector `πStar` in the
standard simplex. -/
theorem exists_isMinOn_tildeHDivergence_sourceMarginalHull {α β K : ℕ} (hK : 1 ≤ K)
    (P : Fin K → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
    [∀ k, IsProbabilityMeasure (P k)] [IsProbabilityMeasure PT]
    {H : Set (EuclideanSpace ℝ (Fin α) → ℝ)} (hH : ∀ h ∈ H, Measurable h) :
    ∃ πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)),
      IsMinOn (fun μ ↦ tildeHDivergence H PT.fst μ) (sourceMarginalHull P)
        (mixtureMarginal P πStar) :=
  exists_isMinOn_hDivergence_sourceMarginalHull hK P PT fun _ hg ↦
    measurable_of_mem_tildeHypothesisSet hH hg

/-- Covariate-conditional labeling discrepancy
`λ_{(μT, μStar)} = min(∫ |∑_k π_k f^k(x) - f^T(x)| dμT, ∫ |∑_k π_k f^k(x) - f^T(x)| dμStar)`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaDiscrepancy {α K : ℕ}
    (μT μStar : Measure (EuclideanSpace ℝ (Fin α))) (π : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin α) → ℝ) (fT : EuclideanSpace ℝ (Fin α) → ℝ) : ℝ :=
  min (∫ x, |(∑ k : Fin K, π k * f k x) - fT x| ∂μT)
    (∫ x, |(∑ k : Fin K, π k * f k x) - fT x| ∂μStar)

theorem lambdaDiscrepancy_def {α K : ℕ}
    (μT μStar : Measure (EuclideanSpace ℝ (Fin α))) (π : Fin K → ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin α) → ℝ) (fT : EuclideanSpace ℝ (Fin α) → ℝ) :
    lambdaDiscrepancy μT μStar π f fT =
      min (∫ x, |(∑ k : Fin K, π k * f k x) - fT x| ∂μT)
        (∫ x, |(∑ k : Fin K, π k * f k x) - fT x| ∂μStar) := by
  rfl

/-- Off-diagonal index pairs `{(i, j) ∈ Fin K × Fin K | i ≠ j}` across `K` source domains. -/
@[nolint defsWithUnderscore]
def offDiagSourcePairs (K : ℕ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

@[simp]
theorem mem_offDiagSourcePairs_iff {K : ℕ} {p : Fin K × Fin K} :
    p ∈ offDiagSourcePairs K ↔ p.1 ≠ p.2 := by
  simp [offDiagSourcePairs]

/-- For `K ≥ 2`, the off-diagonal source pair set `offDiagSourcePairs K` is nonempty. -/
theorem offDiagSourcePairs_nonempty {K : ℕ} (hK : 2 ≤ K) :
    (offDiagSourcePairs K).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_offDiagSourcePairs_iff.mpr fun h ↦ by
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h; omega⟩

end Papers.arxiv_2305_15196
