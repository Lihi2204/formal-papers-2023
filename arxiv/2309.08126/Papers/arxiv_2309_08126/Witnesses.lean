module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxun Li, Yanni Xiao, "Analysis of a
   stochastic SIR model with media effects", arXiv:2309.08126 (v1),
   https://arxiv.org/abs/2309.08126v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08126.GlobalExistence
public import Papers.arxiv_2309_08126.Extinction
public import Papers.arxiv_2309_08126.Persistence

import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Process.Filtration.NullAugmentation
import TauCeti.Probability.Independence.Completion

/-!
# Non-Vacuity Witnesses for the Stochastic SIR Model with Media Effects

This module constructs an explicit non-trivial filtered Wiener space satisfying null-set
completeness at `t = 0` (`hnull0`) together with concrete rational parameter regimes verifying that
all hypotheses of Theorems 2.1, 2.3, 2.4, 2.5, 2.7, Corollary 2.2, and Remarks 1–2 of Li and Xiao
(`arXiv:2309.08126v1`) hold jointly on genuine non-degenerate domain objects.

## Main declarations

* `Papers.arxiv_2309_08126.exists_nullAugmented_filtered_brownian`
* `Papers.arxiv_2309_08126.paramsSmallNoiseExtinction`
* `Papers.arxiv_2309_08126.paramsLargeNoiseExtinction`
* `Papers.arxiv_2309_08126.paramsWeakPersistence`
* `Papers.arxiv_2309_08126.paramsMeanPersistence`
* `Papers.arxiv_2309_08126.witness_global_and_small_noise_extinction`
* `Papers.arxiv_2309_08126.witness_large_noise_extinction`
* `Papers.arxiv_2309_08126.witness_weak_persistence`
* `Papers.arxiv_2309_08126.witness_mean_persistence`

## Source correspondence

* `LiXiao0131.tex` (`arXiv:2309.08126v1`, Sections 2–3):
  joint hypothesis satisfaction and non-vacuity checks for Theorem 2.1, Corollary 2.2,
  Theorem 2.3, Theorem 2.4, Theorem 2.5, and Theorem 2.7.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2309_08126

section NonVacuityWitnesses

/-- **Canonical null-augmented Wiener space**: there exists a non-trivial probability space
`(Ω, mΩ, P)`, a filtration `ℱ` containing all `P`-null sets at `t = 0`, and a continuous
`ℱ`-Brownian motion `B`. -/
theorem exists_nullAugmented_filtered_brownian :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      IsFilteredPreBrownianReal ℱ B P ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) ∧
      (∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s) := by
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let B₀ : ℝ≥0 → Ω₀ → ℝ := gluedWienerProcess
  have hm₀ : ∀ t : ℝ≥0, StronglyMeasurable (B₀ t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ₀ : Filtration ℝ≥0 _ := Filtration.natural B₀ hm₀
  have hB₀ : IsFilteredPreBrownianReal ℱ₀ B₀ P₀ :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm₀
  let Ω := NullMeasurableSpace Ω₀ P₀
  let P : Measure Ω := P₀.completion
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) := ℱ₀.nullAugment P₀
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ B₀ t ω
  have hadapt : Adapted ℱ B := fun t ↦
    (hB₀.adapted t).mono (ℱ₀.le_nullAugment P₀ t) le_rfl
  have hB_meas (u : ℝ≥0) : Measurable (B u) := (hadapt u).mono (ℱ.le u) le_rfl
  have hB₀_meas (u : ℝ≥0) : Measurable (B₀ u) := (hB₀.adapted u).mono (ℱ₀.le u) le_rfl
  have : IsProbabilityMeasure P := ⟨@measure_univ Ω₀ MeasurableSpace.pi P₀ _⟩
  have hB : IsFilteredPreBrownianReal ℱ B P :=
    hadapt.isFilteredPreBrownianReal (.of_forall gluedWienerProcess_zero)
      (fun s t hst ↦
        { aemeasurable := ((hB_meas t).sub (hB_meas s)).aemeasurable
          map_eq := by
            ext E hE
            have hmap0 : Measure.map (B₀ t - B₀ s) P₀ E = gaussianReal 0 (t - s) E :=
              DFunLike.congr_fun (hasLaw_sub_gluedWienerProcess hst).map_eq E
            rw [Measure.map_apply ((hB₀_meas t).sub (hB₀_meas s)) hE] at hmap0
            rw [Measure.map_apply ((hB_meas t).sub (hB_meas s)) hE]
            exact hmap0 })
      (fun s t hst ↦ by
        dsimp only [ℱ]
        rw [ℱ₀.nullAugment_apply P₀ s]
        exact indep_completion_iff.mpr (hB₀.indep_sub hst).eventuallyMeasurableSpace_right)
  have hnt : Nontrivial Ω := by
    refine ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ ?_⟩⟩
    have h01 : (0 : ℝ) = 1 := congrArg (fun x : Ω ↦ (x 0) 0) h
    norm_num at h01
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hnt, hB,
    .of_forall continuous_gluedWienerProcess, fun s hs ↦ ?_⟩
  exact ℱ₀.measurableSet_nullAugment_of_null P₀ 0 hs

/-- Concrete rational parameter tuple in the small-noise extinction regime (`R₀ˢ < 1` and
`σ² < μ β / Λ`): `Λ = 2`, `μ = 1`, `β = 1`, `γ = 1`, `α = 1`, `σ = 1/2`. -/
def paramsSmallNoiseExtinction : StochasticSIRParams where
  Λ := 2
  μ := 1
  β := 1
  γ := 1
  α := 1
  σ := 1 / 2
  hΛ := by norm_num
  hμ := by norm_num
  hβ := by norm_num
  hγ := by norm_num
  hα := by norm_num
  hσ := by norm_num

/-- Concrete rational parameter tuple in the large-noise extinction regime
(`σ² > β² / (2 (μ + γ))`): `Λ = 2`, `μ = 1`, `β = 1`, `γ = 1`, `α = 1`, `σ = 1`. -/
def paramsLargeNoiseExtinction : StochasticSIRParams where
  Λ := 2
  μ := 1
  β := 1
  γ := 1
  α := 1
  σ := 1
  hΛ := by norm_num
  hμ := by norm_num
  hβ := by norm_num
  hγ := by norm_num
  hα := by norm_num
  hσ := by norm_num

/-- Concrete rational parameter tuple in the weak persistence regime (`R₀ˢ > 1`):
`Λ = 2`, `μ = 1`, `β = 2`, `γ = 1`, `α = 1`, `σ = 1/2`. -/
def paramsWeakPersistence : StochasticSIRParams where
  Λ := 2
  μ := 1
  β := 2
  γ := 1
  α := 1
  σ := 1 / 2
  hΛ := by norm_num
  hμ := by norm_num
  hβ := by norm_num
  hγ := by norm_num
  hα := by norm_num
  hσ := by norm_num

/-- Concrete rational parameter tuple in the persistence-in-the-mean regime
(`R₀ˢ > 1 + α β Λ² / (4 μ² (μ + γ))`):
`Λ = 2`, `μ = 1`, `β = 4`, `γ = 1`, `α = 1/10`, `σ = 1/2`. -/
def paramsMeanPersistence : StochasticSIRParams where
  Λ := 2
  μ := 1
  β := 4
  γ := 1
  α := 1 / 10
  σ := 1 / 2
  hΛ := by norm_num
  hμ := by norm_num
  hβ := by norm_num
  hγ := by norm_num
  hα := by norm_num
  hσ := by norm_num

/-- **Joint non-vacuity witness for Theorems 2.1 & 2.3 and Corollary 2.2**: on the canonical
null-augmented Wiener space with `paramsSmallNoiseExtinction` and `(S₀, I₀, R₀) = (1/2, 1/4, 1/4)`,
there exists a pathwise-unique global positive strong solution remaining in `Γ` almost surely and
decaying exponentially to extinction at rate `(μ + γ) (R₀ˢ - 1) = -1/2 < 0`. -/
theorem witness_global_and_small_noise_extinction :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B S I R : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      IsStochasticSIRSolution ℱ B P paramsSmallNoiseExtinction (1 / 2) (1 / 4) (1 / 4) S I R ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ paramsSmallNoiseExtinction.invariantSimplex) ∧
      ∀ᵐ ω ∂P,
        limsup (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal ω)) atTop ≤
          (paramsSmallNoiseExtinction.μ + paramsSmallNoiseExtinction.γ) *
            (paramsSmallNoiseExtinction.stochasticR0 - 1) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, B, hnt, hB, hcB, hnull0⟩ := exists_nullAugmented_filtered_brownian
  have h0 : ((1 : ℝ) / 2, (1 : ℝ) / 4, (1 : ℝ) / 4) ∈
      paramsSmallNoiseExtinction.invariantSimplex := by
    rw [paramsSmallNoiseExtinction.mem_invariantSimplex_iff]
    dsimp [paramsSmallNoiseExtinction]
    norm_num
  have hR : paramsSmallNoiseExtinction.stochasticR0 < 1 := by
    rw [paramsSmallNoiseExtinction.stochasticR0_def]
    dsimp [paramsSmallNoiseExtinction]
    norm_num
  have hnoise : paramsSmallNoiseExtinction.σ ^ 2 <
      paramsSmallNoiseExtinction.μ * paramsSmallNoiseExtinction.β /
        paramsSmallNoiseExtinction.Λ := by
    dsimp [paramsSmallNoiseExtinction]
    norm_num
  obtain ⟨S, I, R, hsol, hinv, _⟩ :=
    cor_invariant_simplex hB hcB hnull0 paramsSmallNoiseExtinction h0
  have hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant :=
    hinv.mono fun ω hω t ↦ (hω t).1
  obtain ⟨_, hext⟩ := hsol.thm_extinction_small_noise h0 hpos hR hnoise
  exact ⟨Ω, mΩ, P, hP, ℱ, B, S, I, R, hnt, hsol, hinv, hext.mono fun ω hω ↦ hω.1⟩

/-- **Joint non-vacuity witness for Theorem 2.4**: on the canonical null-augmented Wiener space
with `paramsLargeNoiseExtinction` and `(S₀, I₀, R₀) = (1/2, 1/4, 1/4)`, the unique global
solution decays exponentially to extinction under large noise. -/
theorem witness_large_noise_extinction :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B S I R : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      IsStochasticSIRSolution ℱ B P paramsLargeNoiseExtinction (1 / 2) (1 / 4) (1 / 4) S I R ∧
      ∀ᵐ ω ∂P,
        limsup (fun t : ℝ ↦ (1 / t) * Real.log (I t.toNNReal ω)) atTop ≤
          paramsLargeNoiseExtinction.β ^ 2 / (2 * paramsLargeNoiseExtinction.σ ^ 2) -
            paramsLargeNoiseExtinction.μ - paramsLargeNoiseExtinction.γ := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, B, hnt, hB, hcB, hnull0⟩ := exists_nullAugmented_filtered_brownian
  have h0 : ((1 : ℝ) / 2, (1 : ℝ) / 4, (1 : ℝ) / 4) ∈
      paramsLargeNoiseExtinction.invariantSimplex := by
    rw [paramsLargeNoiseExtinction.mem_invariantSimplex_iff]
    dsimp [paramsLargeNoiseExtinction]
    norm_num
  have hnoise : paramsLargeNoiseExtinction.σ ^ 2 >
      paramsLargeNoiseExtinction.β ^ 2 /
        (2 * (paramsLargeNoiseExtinction.μ + paramsLargeNoiseExtinction.γ)) := by
    dsimp [paramsLargeNoiseExtinction]
    norm_num
  obtain ⟨S, I, R, hsol, hpos, _⟩ :=
    thm_global_positive_solution hB hcB hnull0 paramsLargeNoiseExtinction
      ⟨h0.1.1, h0.1.2.1, h0.1.2.2⟩
  obtain ⟨_, hext⟩ := hsol.thm_extinction_large_noise h0 hpos hnoise
  exact ⟨Ω, mΩ, P, hP, ℱ, B, S, I, R, hnt, hsol, hext.mono fun ω hω ↦ hω.1⟩

/-- **Joint non-vacuity witness for Theorem 2.5**: on the canonical null-augmented Wiener space
with `paramsWeakPersistence` (`R₀ˢ = 7/4 > 1`) and `(S₀, I₀, R₀) = (1/2, 1/4, 1/4)`, the unique
global solution exhibits weak persistence almost surely. -/
theorem witness_weak_persistence :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B S I R : ℝ≥0 → Ω → ℝ) (hR : 1 < paramsWeakPersistence.stochasticR0),
      Nontrivial Ω ∧
      IsStochasticSIRSolution ℱ B P paramsWeakPersistence (1 / 2) (1 / 4) (1 / 4) S I R ∧
      ∀ᵐ ω ∂P,
        (1 + paramsWeakPersistence.γ / paramsWeakPersistence.μ)⁻¹ *
            paramsWeakPersistence.persistenceRootXi hR ≤
          limsup (fun t : ℝ ↦ I t.toNNReal ω) atTop := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, B, hnt, hB, hcB, hnull0⟩ := exists_nullAugmented_filtered_brownian
  have h0 : ((1 : ℝ) / 2, (1 : ℝ) / 4, (1 : ℝ) / 4) ∈
      paramsWeakPersistence.invariantSimplex := by
    rw [paramsWeakPersistence.mem_invariantSimplex_iff]
    dsimp [paramsWeakPersistence]
    norm_num
  have hR : 1 < paramsWeakPersistence.stochasticR0 := by
    rw [paramsWeakPersistence.stochasticR0_def]
    dsimp [paramsWeakPersistence]
    norm_num
  obtain ⟨S, I, R, hsol, hpos, _⟩ :=
    thm_global_positive_solution hB hcB hnull0 paramsWeakPersistence ⟨h0.1.1, h0.1.2.1, h0.1.2.2⟩
  obtain ⟨_, hpersI⟩ := hsol.thm_weak_persistence h0 hpos hR
  exact ⟨Ω, mΩ, P, hP, ℱ, B, S, I, R, hR, hnt, hsol, hpersI⟩

/-- **Joint non-vacuity witness for Theorem 2.7**: on the canonical null-augmented Wiener space
with `paramsMeanPersistence` (`R₀ˢ = 15/4 > 6/5`) and `(S₀, I₀, R₀) = (1/2, 1/4, 1/4)`, the
unique global solution is persistent in the mean almost surely. -/
theorem witness_mean_persistence :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B S I R : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      IsStochasticSIRSolution ℱ B P paramsMeanPersistence (1 / 2) (1 / 4) (1 / 4) S I R ∧
      ∀ᵐ ω ∂P,
        (paramsMeanPersistence.μ / paramsMeanPersistence.β) *
          (paramsMeanPersistence.stochasticR0 - 1 -
            (paramsMeanPersistence.α * paramsMeanPersistence.β *
              paramsMeanPersistence.Λ ^ 2) /
            (4 * paramsMeanPersistence.μ ^ 2 *
              (paramsMeanPersistence.μ + paramsMeanPersistence.γ))) <
        liminf (fun t : ℝ ↦ timeAvg (fun s ↦ I s.toNNReal ω) t) atTop := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, B, hnt, hB, hcB, hnull0⟩ := exists_nullAugmented_filtered_brownian
  have h0 : ((1 : ℝ) / 2, (1 : ℝ) / 4, (1 : ℝ) / 4) ∈
      paramsMeanPersistence.invariantSimplex := by
    rw [paramsMeanPersistence.mem_invariantSimplex_iff]
    dsimp [paramsMeanPersistence]
    norm_num
  have hR : 1 + (paramsMeanPersistence.α * paramsMeanPersistence.β *
      paramsMeanPersistence.Λ ^ 2) /
      (4 * paramsMeanPersistence.μ ^ 2 *
        (paramsMeanPersistence.μ + paramsMeanPersistence.γ)) <
      paramsMeanPersistence.stochasticR0 := by
    rw [paramsMeanPersistence.stochasticR0_def]
    dsimp [paramsMeanPersistence]
    norm_num
  obtain ⟨S, I, R, hsol, hpos, _⟩ :=
    thm_global_positive_solution hB hcB hnull0 paramsMeanPersistence ⟨h0.1.1, h0.1.2.1, h0.1.2.2⟩
  obtain ⟨_, hmean⟩ := hsol.thm_mean_persistence h0 hpos hR
  exact ⟨Ω, mΩ, P, hP, ℱ, B, S, I, R, hnt, hsol, hmean⟩

end NonVacuityWitnesses

end Papers.arxiv_2309_08126

end
