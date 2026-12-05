module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ubl, Benjamin D. Robinson, Matthew
   T. Hale, "Anomaly Search Over Many Sequences With Switching Costs", arXiv:2303.09647 (v1),
   https://arxiv.org/abs/2303.09647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09647.Defs
public import Papers.arxiv_2303_09647.StageSequential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.CoveringHittingTimes.MeanHitting

/-!
# Multi-Stream Mixture Law and Geometric Search Stopping Time

Bayesian mixture law `streamMixtureMeasure`, geometric stopping-law theory for
`firstTargetIdx` and `streamsVisited`, and prefix-filtration stopped-sum helpers in
Matthew Ubl, Benjamin D. Robinson, and Matthew T. Hale, *Anomaly Search Over Many Sequences With
Switching Costs* (`arXiv:2303.09647v1`), proved under standard Lean axioms on canonical
`MeasureTheory.Measure` and `ProbabilityTheory` carriers.

## Main results

* `streamMixtureMeasure` API: `isProbabilityMeasure_streamMixtureMeasure`,
  `map_snd_streamMixtureMeasure`, marginal and joint evaluations on hypothesis and trajectory
  events, and prior-weighted Lebesgue and Bochner integral identities
  (`lintegral_streamMixtureMeasure_snd`, `integral_streamMixtureMeasure_snd`).
* Geometric stopping law of `firstTargetIdx` and `streamsVisited`: pointwise characterizations
  (`le_firstTargetIdx_iff`, `firstTargetIdx_eq_coe_iff`), measurability, geometric tail law
  (`measure_le_firstTargetIdx`, `measureReal_le_firstTargetIdx`), almost-sure finiteness
  (`ae_ne_top_firstTargetIdx`), `L¹` integrability, expectations `(1 - p) / p` and `1 / p`, and
  specialization to `expectedStreamsFromRates π α β` (`main.tex` lines 287–290, Eq. 9).
* Prefix-filtration and stopped-sum helpers:
  `measurableSet_le_firstTargetIdx_prefixFiltration`, `integrable_and_integral_stopped_sum`, and
  `aestronglyMeasurable_stopped_prefix_sum`.

## Source correspondence

* Multi-stream Bayesian mixture model: `main.tex` lines 199–205.
* Expected number of streams visited `E[k_τ] = 1 / ((1 - π) α + π (1 - β))`: `main.tex` lines
  287–290 (`[label=eqn:switchesalphabeta]`).
-/

public section

namespace Papers.arxiv_2303_09647

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### Shared single-stage coordinate-stream and `WithTop ℕ` helpers -/

section StageStreamHelpers

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

private lemma stageStatistic_comp_stream (μ₀ μ₁ : Measure 𝒳) (Y : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    stageStatistic μ₀ μ₁ Y n ω =
      stageStatistic μ₀ μ₁ (fun m (s : ℕ → 𝒳) ↦ s m) n (fun m ↦ Y m ω) := by
  rw [stageStatistic_eq_sum_range, stageStatistic_eq_sum_range]

/-- Coordinate-stream factorization of `stageStoppingTime`. -/
theorem stageStoppingTime_comp_stream (μ₀ μ₁ : Measure 𝒳) (Y : ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) :
    stageStoppingTime μ₀ μ₁ Y γL γU ω =
      stageStoppingTime μ₀ μ₁ (fun m (s : ℕ → 𝒳) ↦ s m) γL γU (fun m ↦ Y m ω) := by
  rw [stageStoppingTime_def, stageStoppingTime_def]
  congr 3
  ext j
  simp only [stageStatistic_eq_sum_range]

private lemma stoppedValue_stageStatistic_comp_stream (μ₀ μ₁ : Measure 𝒳) (Y : ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) :
    stoppedValue (stageStatistic μ₀ μ₁ Y) (stageStoppingTime μ₀ μ₁ Y γL γU) ω =
      stoppedValue (stageStatistic μ₀ μ₁ (fun m (s : ℕ → 𝒳) ↦ s m))
        (stageStoppingTime μ₀ μ₁ (fun m (s : ℕ → 𝒳) ↦ s m) γL γU) (fun m ↦ Y m ω) := by
  change stageStatistic μ₀ μ₁ Y (stageStoppingTime μ₀ μ₁ Y γL γU ω).untopA ω = _
  rw [stageStoppingTime_comp_stream μ₀ μ₁ Y γL γU ω,
    stageStatistic_comp_stream μ₀ μ₁ Y _ ω]
  rfl

/-- Preimage of the canonical coordinate-stream target event equals `stageTargetEvent`. -/
theorem preimage_stageTargetEvent_coordStream (μ₀ μ₁ : Measure 𝒳) (Y : ℕ → Ω → 𝒳)
    (γL γU : ℝ) :
    (fun ω m ↦ Y m ω) ⁻¹' stageTargetEvent μ₀ μ₁ (fun m (s : ℕ → 𝒳) ↦ s m) γL γU =
      stageTargetEvent μ₀ μ₁ Y γL γU := by
  ext ω
  rw [mem_preimage, mem_stageTargetEvent_iff, mem_stageTargetEvent_iff,
    stageStoppingTime_comp_stream μ₀ μ₁ Y γL γU ω,
    stoppedValue_stageStatistic_comp_stream μ₀ μ₁ Y γL γU ω]

/-- Preimage of the canonical coordinate-stream nominal event equals `stageNominalEvent`. -/
theorem preimage_stageNominalEvent_coordStream (μ₀ μ₁ : Measure 𝒳) (Y : ℕ → Ω → 𝒳)
    (γL γU : ℝ) :
    (fun ω m ↦ Y m ω) ⁻¹' stageNominalEvent μ₀ μ₁ (fun m (s : ℕ → 𝒳) ↦ s m) γL γU =
      stageNominalEvent μ₀ μ₁ Y γL γU := by
  ext ω
  rw [mem_preimage, mem_stageNominalEvent_iff, mem_stageNominalEvent_iff,
    stageStoppingTime_comp_stream μ₀ μ₁ Y γL γU ω,
    stoppedValue_stageStatistic_comp_stream μ₀ μ₁ Y γL γU ω]

private lemma measurable_withTop_nat_of_le [MeasurableSpace Ω] {τ : Ω → WithTop ℕ}
    (h : ∀ m : ℕ, MeasurableSet {ω | τ ω ≤ (m : WithTop ℕ)}) :
    Measurable τ := by
  refine measurable_to_countable fun ω₀ ↦ ?_
  by_cases htop : τ ω₀ = ⊤
  · rw [htop]
    have heq : τ ⁻¹' {⊤} = (⋃ m : ℕ, {ω | τ ω ≤ (m : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        not_exists]
      refine ⟨fun htop' m hle ↦ (htop' ▸ hle).not_gt (WithTop.coe_lt_top m), fun hall ↦ ?_⟩
      by_contra hne
      lift τ ω to ℕ using hne with m hm
      exact hall m le_rfl
    rw [heq]
    exact (MeasurableSet.iUnion h).compl
  · lift τ ω₀ to ℕ using htop with m hm
    cases m with
    | zero =>
      have heq : τ ⁻¹' {((0 : ℕ) : WithTop ℕ)} = {ω | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} := by
        ext ω
        exact ⟨fun h0 ↦ h0.le, fun hle ↦ le_antisymm hle (bot_le : (0 : WithTop ℕ) ≤ _)⟩
      change MeasurableSet (τ ⁻¹' {((0 : ℕ) : WithTop ℕ)})
      rw [heq]
      exact h 0
    | succ k =>
      have heq : τ ⁻¹' {((k + 1 : ℕ) : WithTop ℕ)} =
          {ω | τ ω ≤ ((k + 1 : ℕ) : WithTop ℕ)} \ {ω | τ ω ≤ (k : WithTop ℕ)} := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
        refine ⟨fun h1 ↦ ⟨h1.le, fun hle ↦ ?_⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
        · rw [h1] at hle
          exact (Nat.lt_succ_self k).not_ge (Nat.cast_le.mp hle)
        · have hne : τ ω ≠ ⊤ := fun htop' ↦ (htop' ▸ hle).not_gt (WithTop.coe_lt_top _)
          lift τ ω to ℕ using hne with j hj
          have hj1 : j ≤ k + 1 := Nat.cast_le.mp hle
          have hj2 : ¬ j ≤ k := fun hjk ↦ hnot (Nat.cast_le.mpr hjk)
          exact congrArg Nat.cast (by omega)
      change MeasurableSet (τ ⁻¹' {((k + 1 : ℕ) : WithTop ℕ)})
      rw [heq]
      exact (h (k + 1)).diff (h k)

/-- Almost-sure finiteness of a measurable `WithTop ℕ`-valued random variable with finite
`ℝ≥0∞`-expectation. -/
theorem ae_ne_top_of_lintegral_toENNReal_ne_top [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    (hfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
  have hmeas_to : Measurable (fun t : WithTop ℕ ↦ ENat.toENNReal t) :=
    measurable_of_countable _
  filter_upwards [ae_lt_top (hmeas_to.comp hτ) hfin] with ω hω htop
  exact hω.ne ((congrArg ENat.toENNReal htop).trans ENat.toENNReal_top)

/-- Bochner integrability and exact expectation of `((τ ω).untopA : ℝ)` for a measurable
`WithTop ℕ`-valued variable with finite `ℝ≥0∞`-expectation. -/
theorem integrable_and_integral_untopA_of_lintegral_ne_top [MeasurableSpace Ω]
    {P : Measure Ω} {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    (hfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P ∧
      ∫ ω, ((τ ω).untopA : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  have hae : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := ae_ne_top_of_lintegral_toENNReal_ne_top hτ hfin
  have hmeas_real : Measurable (fun ω ↦ ((τ ω).untopA : ℝ)) :=
    measurable_from_nat.comp hτ.untopA
  have hae_enn : (fun ω ↦ ‖((τ ω).untopA : ℝ)‖ₑ) =ᵐ[P] fun ω ↦ ENat.toENNReal (τ ω) := by
    filter_upwards [hae] with ω hω
    lift τ ω to ℕ using hω with k
    change ‖(k : ℝ)‖ₑ = ENat.toENNReal (k : ENat)
    rw [Real.eNorm_of_nonneg (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENat.toENNReal_coe]
  have hint : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P := by
    refine ⟨hmeas_real.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae hae_enn]
    exact hfin.lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hmeas_real.aestronglyMeasurable]
  have hae_ofReal : (fun ω ↦ ENNReal.ofReal ((τ ω).untopA : ℝ)) =ᵐ[P]
      fun ω ↦ ENat.toENNReal (τ ω) := by
    filter_upwards [hae] with ω hω
    lift τ ω to ℕ using hω with k
    change ENNReal.ofReal (k : ℝ) = ENat.toENNReal (k : ENat)
    rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
  rw [lintegral_congr_ae hae_ofReal]

end StageStreamHelpers

/-! ### Bayesian single-stream mixture measure `streamMixtureMeasure` -/

section StreamMixtureMeasure

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- When `μ₀` and `μ₁` are probability measures and `π ∈ [0, 1]`, the single-stream Bayesian
mixture `streamMixtureMeasure μ₀ μ₁ π` is a probability measure on `Bool × (ℕ → 𝒳)`. -/
theorem isProbabilityMeasure_streamMixtureMeasure (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (streamMixtureMeasure μ₀ μ₁ π) := by
  refine ⟨?_⟩
  rw [streamMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hπ.2) hπ.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Second-coordinate marginal of `streamMixtureMeasure μ₀ μ₁ π` as a convex combination of
`Measure.infinitePi (fun _ ↦ μ₀)` and `Measure.infinitePi (fun _ ↦ μ₁)`. -/
theorem map_snd_streamMixtureMeasure (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (π : ℝ) :
    (streamMixtureMeasure μ₀ μ₁ π).map Prod.snd =
      ENNReal.ofReal (1 - π) • (Measure.infinitePi fun _ : ℕ ↦ μ₀) +
        ENNReal.ofReal π • (Measure.infinitePi fun _ : ℕ ↦ μ₁) := by
  have hsnd : ∀ (b : Bool) (ν : Measure (ℕ → 𝒳)) [IsProbabilityMeasure ν],
      ((Measure.dirac b).prod ν).map Prod.snd = ν := by
    intro b ν _
    rw [Measure.dirac_prod, Measure.map_map measurable_snd measurable_prodMk_left]
    exact Measure.map_id
  rw [streamMixtureMeasure_def, Measure.map_add _ _ measurable_snd,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable, hsnd, hsnd]

/-- Measure assigned by `streamMixtureMeasure μ₀ μ₁ π` to `{p | p.1 = true}`. -/
theorem streamMixtureMeasure_fst_eq_true (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (π : ℝ) :
    streamMixtureMeasure μ₀ μ₁ π {p | p.1 = true} = ENNReal.ofReal π := by
  have hset : ({p : Bool × (ℕ → 𝒳) | p.1 = true}) = ({true} : Set Bool) ×ˢ Set.univ := by
    ext ⟨b, s⟩
    simp
  rw [hset, streamMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.prod_prod, Measure.prod_prod]
  simp

/-- Real-valued probability assigned by `streamMixtureMeasure μ₀ μ₁ π` to `{p | p.1 = true}`. -/
theorem measureReal_streamMixtureMeasure_fst_eq_true (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : 0 ≤ π) :
    (streamMixtureMeasure μ₀ μ₁ π).real {p | p.1 = true} = π := by
  rw [Measure.real, streamMixtureMeasure_fst_eq_true, ENNReal.toReal_ofReal hπ]

/-- Measure assigned by `streamMixtureMeasure μ₀ μ₁ π` to `{p | p.1 = false}`. -/
theorem streamMixtureMeasure_fst_eq_false (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (π : ℝ) :
    streamMixtureMeasure μ₀ μ₁ π {p | p.1 = false} = ENNReal.ofReal (1 - π) := by
  have hset : ({p : Bool × (ℕ → 𝒳) | p.1 = false}) = ({false} : Set Bool) ×ˢ Set.univ := by
    ext ⟨b, s⟩
    simp
  rw [hset, streamMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.prod_prod, Measure.prod_prod]
  simp

/-- Real-valued probability assigned by `streamMixtureMeasure μ₀ μ₁ π` to `{p | p.1 = false}`. -/
theorem measureReal_streamMixtureMeasure_fst_eq_false (μ₀ μ₁ : Measure 𝒳)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ≤ 1) :
    (streamMixtureMeasure μ₀ μ₁ π).real {p | p.1 = false} = 1 - π := by
  rw [Measure.real, streamMixtureMeasure_fst_eq_false, ENNReal.toReal_ofReal (sub_nonneg.mpr hπ)]

/-- Marginal measure assigned by `streamMixtureMeasure μ₀ μ₁ π` to `{p | p.2 ∈ E}`. -/
theorem streamMixtureMeasure_snd_mem (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (π : ℝ) (E : Set (ℕ → 𝒳)) :
    streamMixtureMeasure μ₀ μ₁ π {p | p.2 ∈ E} =
      ENNReal.ofReal (1 - π) * (Measure.infinitePi fun _ : ℕ ↦ μ₀) E +
        ENNReal.ofReal π * (Measure.infinitePi fun _ : ℕ ↦ μ₁) E := by
  have hset : ({p : Bool × (ℕ → 𝒳) | p.2 ∈ E}) = (Set.univ : Set Bool) ×ˢ E := by
    ext ⟨b, s⟩
    simp
  rw [hset, streamMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.prod_prod, Measure.prod_prod]
  simp

/-- Real-valued marginal probability assigned by `streamMixtureMeasure μ₀ μ₁ π` to `{p | p.2 ∈ E}`,
expressed via `priorExpectation`. -/
theorem measureReal_streamMixtureMeasure_snd_mem (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) (E : Set (ℕ → 𝒳)) :
    (streamMixtureMeasure μ₀ μ₁ π).real {p | p.2 ∈ E} =
      priorExpectation π ((Measure.infinitePi fun _ : ℕ ↦ μ₀).real E)
        ((Measure.infinitePi fun _ : ℕ ↦ μ₁).real E) := by
  rw [Measure.real, streamMixtureMeasure_snd_mem,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hπ.2),
    ENNReal.toReal_ofReal hπ.1, priorExpectation_def]
  simp only [Measure.real]
  ring

/-- Joint measure assigned by `streamMixtureMeasure μ₀ μ₁ π` to `{p | p.2 ∈ E ∧ p.1 = false}`. -/
theorem streamMixtureMeasure_snd_mem_and_fst_eq_false (μ₀ μ₁ : Measure 𝒳)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (π : ℝ) (E : Set (ℕ → 𝒳)) :
    streamMixtureMeasure μ₀ μ₁ π {p | p.2 ∈ E ∧ p.1 = false} =
      ENNReal.ofReal (1 - π) * (Measure.infinitePi fun _ : ℕ ↦ μ₀) E := by
  have hset : ({p : Bool × (ℕ → 𝒳) | p.2 ∈ E ∧ p.1 = false}) = ({false} : Set Bool) ×ˢ E := by
    ext ⟨b, s⟩
    simp [and_comm]
  rw [hset, streamMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.prod_prod, Measure.prod_prod]
  simp

/-- Real-valued joint probability assigned by `streamMixtureMeasure μ₀ μ₁ π` to
`{p | p.2 ∈ E ∧ p.1 = false}`. -/
theorem measureReal_streamMixtureMeasure_snd_mem_and_fst_eq_false (μ₀ μ₁ : Measure 𝒳)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ≤ 1)
    (E : Set (ℕ → 𝒳)) :
    (streamMixtureMeasure μ₀ μ₁ π).real {p | p.2 ∈ E ∧ p.1 = false} =
      (1 - π) * (Measure.infinitePi fun _ : ℕ ↦ μ₀).real E := by
  rw [Measure.real, streamMixtureMeasure_snd_mem_and_fst_eq_false, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hπ)]
  rfl

/-- Real-valued joint probability assigned by `streamMixtureMeasure μ₀ μ₁ π` to
`{p | p.2 ∈ E ∧ p.1 = true}`. -/
theorem measureReal_streamMixtureMeasure_snd_mem_and_fst_eq_true (μ₀ μ₁ : Measure 𝒳)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : 0 ≤ π)
    (E : Set (ℕ → 𝒳)) :
    (streamMixtureMeasure μ₀ μ₁ π).real {p | p.2 ∈ E ∧ p.1 = true} =
      π * (Measure.infinitePi fun _ : ℕ ↦ μ₁).real E := by
  have hset : ({p : Bool × (ℕ → 𝒳) | p.2 ∈ E ∧ p.1 = true}) = ({true} : Set Bool) ×ˢ E := by
    ext ⟨b, s⟩
    simp [and_comm]
  rw [Measure.real, hset, streamMixtureMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.prod_prod, Measure.prod_prod]
  simp [Measure.real, ENNReal.toReal_ofReal hπ]

/-- Lebesgue integral of a measurable trajectory functional `fun p ↦ g p.2` under
`streamMixtureMeasure μ₀ μ₁ π`. -/
theorem lintegral_streamMixtureMeasure_snd (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (π : ℝ) {g : (ℕ → 𝒳) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p.2 ∂streamMixtureMeasure μ₀ μ₁ π =
      ENNReal.ofReal (1 - π) * ∫⁻ s, g s ∂(Measure.infinitePi fun _ : ℕ ↦ μ₀) +
        ENNReal.ofReal π * ∫⁻ s, g s ∂(Measure.infinitePi fun _ : ℕ ↦ μ₁) := by
  rw [← lintegral_map hg measurable_snd, map_snd_streamMixtureMeasure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]

/-- Bochner integrability of `fun p ↦ g p.2` under `streamMixtureMeasure μ₀ μ₁ π`. -/
theorem integrable_streamMixtureMeasure_snd (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (π : ℝ) {g : (ℕ → 𝒳) → ℝ}
    (hg₀ : Integrable g (Measure.infinitePi fun _ : ℕ ↦ μ₀))
    (hg₁ : Integrable g (Measure.infinitePi fun _ : ℕ ↦ μ₁)) :
    Integrable (fun p ↦ g p.2) (streamMixtureMeasure μ₀ μ₁ π) := by
  have hint_map : Integrable g ((streamMixtureMeasure μ₀ μ₁ π).map Prod.snd) := by
    rw [map_snd_streamMixtureMeasure]
    exact (hg₀.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hg₁.smul_measure ENNReal.ofReal_ne_top)
  exact (integrable_map_measure hint_map.aestronglyMeasurable measurable_snd.aemeasurable).mp
    hint_map

/-- Bochner integral of `fun p ↦ g p.2` under `streamMixtureMeasure μ₀ μ₁ π`, expressed via
`priorExpectation`. -/
theorem integral_streamMixtureMeasure_snd (μ₀ μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) {g : (ℕ → 𝒳) → ℝ}
    (hg₀ : Integrable g (Measure.infinitePi fun _ : ℕ ↦ μ₀))
    (hg₁ : Integrable g (Measure.infinitePi fun _ : ℕ ↦ μ₁)) :
    ∫ p, g p.2 ∂streamMixtureMeasure μ₀ μ₁ π =
      priorExpectation π (∫ s, g s ∂(Measure.infinitePi fun _ : ℕ ↦ μ₀))
        (∫ s, g s ∂(Measure.infinitePi fun _ : ℕ ↦ μ₁)) := by
  have hint₀ := hg₀.smul_measure (c := ENNReal.ofReal (1 - π)) ENNReal.ofReal_ne_top
  have hint₁ := hg₁.smul_measure (c := ENNReal.ofReal π) ENNReal.ofReal_ne_top
  have hint_map : Integrable g ((streamMixtureMeasure μ₀ μ₁ π).map Prod.snd) := by
    rw [map_snd_streamMixtureMeasure]
    exact hint₀.add_measure hint₁
  rw [← integral_map measurable_snd.aemeasurable hint_map.aestronglyMeasurable,
    map_snd_streamMixtureMeasure, integral_add_measure hint₀ hint₁, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hπ.2),
    ENNReal.toReal_ofReal hπ.1, smul_eq_mul, smul_eq_mul, priorExpectation_def]
  ring

end StreamMixtureMeasure

/-! ### Geometric stopping law of `firstTargetIdx` and `streamsVisited` -/

section GeometricStoppingLaw

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

/-- Pointwise characterization of `(m : WithTop ℕ) ≤ firstTargetIdx`: none of the first `m`
streams `j < m` is declared a target. -/
theorem le_firstTargetIdx_iff {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳}
    {γL γU : ℝ} {ω : Ω} {m : ℕ} :
    (m : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω ↔
      ∀ j < m, ω ∉ stageTargetEvent μ₀ μ₁ (X j) γL γU := by
  rw [firstTargetIdx_def, le_sInf_iff]
  constructor
  · intro h j hjm hj
    exact not_le_of_gt hjm (Nat.cast_le.mp (h (j : WithTop ℕ) ⟨j, hj, rfl⟩))
  · rintro h _ ⟨k, hk, rfl⟩
    refine Nat.cast_le.mpr ?_
    by_contra hlt
    exact h k (not_le.mp hlt) hk

/-- Pointwise characterization of `firstTargetIdx = (k : WithTop ℕ)`: stream `k` is declared a
target and every earlier stream `j < k` is not declared a target. -/
theorem firstTargetIdx_eq_coe_iff {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳}
    {γL γU : ℝ} {ω : Ω} {k : ℕ} :
    firstTargetIdx μ₀ μ₁ X γL γU ω = (k : WithTop ℕ) ↔
      (∀ j < k, ω ∉ stageTargetEvent μ₀ μ₁ (X j) γL γU) ∧
        ω ∈ stageTargetEvent μ₀ μ₁ (X k) γL γU := by
  classical
  constructor
  · intro heq
    refine ⟨le_firstTargetIdx_iff.mp (heq ▸ le_rfl), ?_⟩
    have hS : {j : ℕ | ω ∈ stageTargetEvent μ₀ μ₁ (X j) γL γU}.Nonempty := by
      by_contra hemp
      rw [firstTargetIdx_def, Set.not_nonempty_iff_eq_empty.mp hemp, image_empty, sInf_empty]
        at heq
      exact WithTop.top_ne_coe heq
    have hinf : firstTargetIdx μ₀ μ₁ X γL γU ω =
        ((sInf {j : ℕ | ω ∈ stageTargetEvent μ₀ μ₁ (X j) γL γU} : ℕ) : WithTop ℕ) := by
      rw [firstTargetIdx_def]
      refine le_antisymm (sInf_le ⟨_, Nat.sInf_mem hS, rfl⟩) (le_sInf ?_)
      rintro _ ⟨j, hj, rfl⟩
      exact Nat.cast_le.mpr (Nat.sInf_le hj)
    have hkeq : sInf {j : ℕ | ω ∈ stageTargetEvent μ₀ μ₁ (X j) γL γU} = k :=
      Nat.cast_inj.mp (hinf.symm.trans heq)
    exact hkeq ▸ Nat.sInf_mem hS
  · rintro ⟨hprev, hk⟩
    refine le_antisymm ?_ (le_firstTargetIdx_iff.mpr hprev)
    rw [firstTargetIdx_def]
    exact sInf_le ⟨k, hk, rfl⟩

/-- Measurability of `firstTargetIdx` when all observations `X k n` are measurable. -/
theorem measurable_firstTargetIdx [MeasurableSpace Ω] {μ₀ μ₁ : Measure 𝒳}
    {X : ℕ → ℕ → Ω → 𝒳} (hX : ∀ k n, Measurable (X k n)) (γL γU : ℝ) :
    Measurable (firstTargetIdx μ₀ μ₁ X γL γU) := by
  refine measurable_withTop_nat_of_le fun m ↦ ?_
  have heq : {ω | firstTargetIdx μ₀ μ₁ X γL γU ω ≤ (m : WithTop ℕ)} =
      ({ω | ((m + 1 : ℕ) : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff]
    cases firstTargetIdx μ₀ μ₁ X γL γU ω with
    | top =>
      exact ⟨fun h ↦ absurd h (not_le_of_gt (WithTop.coe_lt_top m)),
        fun h ↦ absurd le_top h⟩
    | coe k =>
      change (k : WithTop ℕ) ≤ (m : WithTop ℕ) ↔ ¬ ((m + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ)
      simp only [Nat.cast_le]
      omega
  have hge : {ω | ((m + 1 : ℕ) : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω} =
      ⋂ j ∈ Finset.range (m + 1), (stageTargetEvent μ₀ μ₁ (X j) γL γU)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, le_firstTargetIdx_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
  rw [heq, hge]
  exact (Finset.measurableSet_biInter _ fun j _ ↦
    (measurableSet_stageTargetEvent μ₀ μ₁ (hX j) γL γU).compl).compl

/-- Measurability of `streamsVisited` when all observations `X k n` are measurable. -/
theorem measurable_streamsVisited [MeasurableSpace Ω] {μ₀ μ₁ : Measure 𝒳}
    {X : ℕ → ℕ → Ω → 𝒳} (hX : ∀ k n, Measurable (X k n)) (γL γU : ℝ) :
    Measurable (streamsVisited μ₀ μ₁ X γL γU) := by
  have heq : streamsVisited μ₀ μ₁ X γL γU =
      (fun t : WithTop ℕ ↦ t + 1) ∘ firstTargetIdx μ₀ μ₁ X γL γU := by
    ext ω
    exact streamsVisited_def μ₀ μ₁ X γL γU ω
  rw [heq]
  exact (measurable_of_countable _).comp (measurable_firstTargetIdx hX γL γU)

/-- `ℝ≥0∞`-valued geometric tail law of `firstTargetIdx` for mutually independent streams with
constant target-declaration probability across stages. -/
theorem measure_le_firstTargetIdx [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (m : ℕ) :
    P {ω | (m : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω} =
      (ENNReal.ofReal (1 - P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))) ^ m := by
  have hset : {ω | (m : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω} =
      ⋂ j ∈ Finset.range m, (stageTargetEvent μ₀ μ₁ (X j) γL γU)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, le_firstTargetIdx_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
  rw [hset, hindep.meas_biInter]
  · calc
      ∏ j ∈ Finset.range m, P (stageTargetEvent μ₀ μ₁ (X j) γL γU)ᶜ
        = ∏ _j ∈ Finset.range m,
            ENNReal.ofReal (1 - P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hmeas : MeasurableSet (stageTargetEvent μ₀ μ₁ (X j) γL γU) :=
            measurableSet_stageTargetEvent μ₀ μ₁ (hX j) γL γU
          have huniv : P.real Set.univ = 1 := by simp [Measure.real]
          rw [← ofReal_measureReal, measureReal_compl hmeas, huniv, hp j]
      _ = (ENNReal.ofReal (1 - P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))) ^ m := by
          simp
  · intro j _
    rw [← preimage_stageTargetEvent_coordStream]
    exact ⟨(stageTargetEvent μ₀ μ₁ (fun m (s : ℕ → 𝒳) ↦ s m) γL γU)ᶜ,
      (measurableSet_stageTargetEvent μ₀ μ₁ (fun n ↦ measurable_pi_apply n) γL γU).compl, rfl⟩

/-- Real-valued geometric tail probability `P(firstTargetIdx ≥ m) = (1 - p)^m` for mutually
independent streams with constant stage target-declaration probability `p`. -/
theorem measureReal_le_firstTargetIdx [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (m : ℕ) :
    P.real {ω | (m : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω} =
      (1 - P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) ^ m := by
  have hp_le : P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU) ≤ 1 := measureReal_le_one
  rw [Measure.real, measure_le_firstTargetIdx hX hindep hp m,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr hp_le),
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp_le) m)]

/-- `ℝ≥0∞` Lebesgue expectation of `firstTargetIdx` under positive stage target probability `p`. -/
theorem lintegral_firstTargetIdx_eq [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) :
    ∫⁻ ω, ENat.toENNReal (firstTargetIdx μ₀ μ₁ X γL γU ω) ∂P =
      ENNReal.ofReal
        ((1 - P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) /
          P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) := by
  set p := P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)
  have hp_le : p ≤ 1 := measureReal_le_one
  rw [MeasureTheory.lintegral_toENNReal_eq_tsum_measure_ge_succ P
    (measurable_firstTargetIdx hX γL γU)]
  simp_rw [measure_le_firstTargetIdx hX hindep hp]
  rw [ENNReal.tsum_geometric_add_one]
  have h1 : 1 - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
    have hadd : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
      rw [← ENNReal.ofReal_add hp_pos.le (sub_nonneg.mpr hp_le), add_sub_cancel,
        ENNReal.ofReal_one]
    exact ENNReal.sub_eq_of_eq_add ENNReal.ofReal_ne_top hadd.symm
  rw [h1, ← ENNReal.ofReal_inv_of_pos hp_pos,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hp_le), div_eq_mul_inv]

/-- `ℝ≥0∞` Lebesgue expectation of `streamsVisited` under positive stage target probability `p`. -/
theorem lintegral_streamsVisited_eq [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) :
    ∫⁻ ω, ENat.toENNReal (streamsVisited μ₀ μ₁ X γL γU ω) ∂P =
      ENNReal.ofReal (1 / P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) := by
  set p := P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)
  have hp_le : p ≤ 1 := measureReal_le_one
  rw [MeasureTheory.lintegral_toENNReal_eq_tsum_measure_ge_succ P
    (measurable_streamsVisited hX γL γU)]
  have hshift : ∀ k : ℕ,
      {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ streamsVisited μ₀ μ₁ X γL γU ω} =
        {ω | (k : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω} := by
    intro k
    ext ω
    simp only [mem_ofPred_eq, streamsVisited_def]
    cases firstTargetIdx μ₀ μ₁ X γL γU ω with
    | top => exact ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩
    | coe m =>
      change ((k + 1 : ℕ) : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ) ↔
        (k : WithTop ℕ) ≤ (m : WithTop ℕ)
      simp only [Nat.cast_le]
      omega
  simp_rw [hshift, measure_le_firstTargetIdx hX hindep hp]
  rw [ENNReal.tsum_geometric]
  have h1 : 1 - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
    have hadd : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
      rw [← ENNReal.ofReal_add hp_pos.le (sub_nonneg.mpr hp_le), add_sub_cancel,
        ENNReal.ofReal_one]
    exact ENNReal.sub_eq_of_eq_add ENNReal.ofReal_ne_top hadd.symm
  rw [h1, ← ENNReal.ofReal_inv_of_pos hp_pos, one_div]

/-- Almost-sure finiteness of `firstTargetIdx` whenever `0 < p`. -/
theorem ae_ne_top_firstTargetIdx [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) :
    ∀ᵐ ω ∂P, firstTargetIdx μ₀ μ₁ X γL γU ω ≠ ⊤ := by
  refine ae_ne_top_of_lintegral_toENNReal_ne_top (measurable_firstTargetIdx hX γL γU) ?_
  rw [lintegral_firstTargetIdx_eq hX hindep hp hp_pos]
  exact ENNReal.ofReal_ne_top

/-- `L¹(P)` integrability of `(firstTargetIdx ...).untopA` whenever `0 < p`. -/
theorem integrable_untopA_firstTargetIdx [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) :
    Integrable (fun ω ↦ ((firstTargetIdx μ₀ μ₁ X γL γU ω).untopA : ℝ)) P := by
  refine (integrable_and_integral_untopA_of_lintegral_ne_top
    (measurable_firstTargetIdx hX γL γU) ?_).1
  rw [lintegral_firstTargetIdx_eq hX hindep hp hp_pos]
  exact ENNReal.ofReal_ne_top

/-- `L¹(P)` integrability of `(streamsVisited ...).untopA` whenever `0 < p`. -/
theorem integrable_untopA_streamsVisited [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) :
    Integrable (fun ω ↦ ((streamsVisited μ₀ μ₁ X γL γU ω).untopA : ℝ)) P := by
  refine (integrable_and_integral_untopA_of_lintegral_ne_top
    (measurable_streamsVisited hX γL γU) ?_).1
  rw [lintegral_streamsVisited_eq hX hindep hp hp_pos]
  exact ENNReal.ofReal_ne_top

/-- Expected number of stream switches `E[firstTargetIdx] = (1 - p) / p` whenever `0 < p`. -/
theorem integral_firstTargetIdx_eq [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) :
    ∫ ω, ((firstTargetIdx μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P =
      (1 - P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) /
        P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU) := by
  have hfin : ∫⁻ ω, ENat.toENNReal (firstTargetIdx μ₀ μ₁ X γL γU ω) ∂P ≠ ⊤ := by
    rw [lintegral_firstTargetIdx_eq hX hindep hp hp_pos]
    exact ENNReal.ofReal_ne_top
  rw [(integrable_and_integral_untopA_of_lintegral_ne_top
    (measurable_firstTargetIdx hX γL γU) hfin).2,
    lintegral_firstTargetIdx_eq hX hindep hp hp_pos,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr measureReal_le_one) hp_pos.le)]

/-- Expected number of streams visited `E[streamsVisited] = 1 / p` whenever `0 < p`. -/
theorem integral_streamsVisited_eq [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ}
    (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω n ↦ X k n ω) P)
    (hp : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU))
    (hp_pos : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU)) :
    ∫ ω, ((streamsVisited μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P =
      1 / P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU) := by
  have hfin : ∫⁻ ω, ENat.toENNReal (streamsVisited μ₀ μ₁ X γL γU ω) ∂P ≠ ⊤ := by
    rw [lintegral_streamsVisited_eq hX hindep hp hp_pos]
    exact ENNReal.ofReal_ne_top
  rw [(integrable_and_integral_untopA_of_lintegral_ne_top
    (measurable_streamsVisited hX γL γU) hfin).2,
    lintegral_streamsVisited_eq hX hindep hp hp_pos,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hp_pos.le)]

/-- Single-stream target-declaration probability `(1 - π) α + π (1 - β)` when `(H k, X k)` has
marginal law `streamMixtureMeasure μ₀ μ₁ π` and target stages terminate almost surely. -/
theorem measureReal_stageTargetEvent_of_map_streamMixtureMeasure [MeasurableSpace Ω]
    {P : Measure Ω} {μ₀ μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {H : ℕ → Ω → Bool} {X : ℕ → ℕ → Ω → 𝒳} {π γL γU : ℝ}
    (hH : ∀ k, Measurable (H k)) (hX : ∀ k n, Measurable (X k n))
    (hmap : ∀ k, P.map (fun ω ↦ (H k ω, fun n ↦ X k n ω)) = streamMixtureMeasure μ₀ μ₁ π)
    (hπ : π ∈ Set.Icc 0 1) (hLU : γL ≤ γU)
    (hstop₁ : ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ ↦ μ₁),
      stageStoppingTime μ₀ μ₁ (fun n (s' : ℕ → 𝒳) ↦ s' n) γL γU s ≠ ⊤)
    (k : ℕ) :
    P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      (1 - π) * stageFPR (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₀ μ₁
          (fun n (s : ℕ → 𝒳) ↦ s n) γL γU +
        π * (1 - stageFNR (Measure.infinitePi fun _ : ℕ ↦ μ₁) μ₀ μ₁
          (fun n (s : ℕ → 𝒳) ↦ s n) γL γU) := by
  have hZ : Measurable (fun ω ↦ (H k ω, fun n ↦ X k n ω)) :=
    (hH k).prodMk (measurable_pi_iff.mpr (hX k))
  have hE : MeasurableSet ({p : Bool × (ℕ → 𝒳) |
      p.2 ∈ stageTargetEvent μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU}) :=
    measurable_snd (measurableSet_stageTargetEvent μ₀ μ₁ (fun n ↦ measurable_pi_apply n) γL γU)
  have hpre : (fun ω ↦ (H k ω, fun n ↦ X k n ω)) ⁻¹'
      {p : Bool × (ℕ → 𝒳) | p.2 ∈ stageTargetEvent μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU} =
      stageTargetEvent μ₀ μ₁ (X k) γL γU := by
    rw [← preimage_stageTargetEvent_coordStream (Y := X k)]
    rfl
  have hval : (streamMixtureMeasure μ₀ μ₁ π).real
      {p : Bool × (ℕ → 𝒳) | p.2 ∈ stageTargetEvent μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU} =
      P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) := by
    rw [← hmap k, map_measureReal_apply hZ hE, hpre]
  rw [← hval, measureReal_streamMixtureMeasure_snd_mem μ₀ μ₁ hπ,
    one_sub_stageFNR_eq (fun n ↦ measurable_pi_apply n) hLU hstop₁,
    priorExpectation_def, stageFPR_def]
  ring

/-- Exact expected number of streams visited
`E[k_τ] = 1 / ((1 - π) α + π (1 - β)) = expectedStreamsFromRates π α β` for independent streams
with marginal law `streamMixtureMeasure μ₀ μ₁ π`. -/
theorem integral_streamsVisited_eq_expectedStreamsFromRates [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ₀ μ₁ : Measure 𝒳}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {H : ℕ → Ω → Bool} {X : ℕ → ℕ → Ω → 𝒳} {π γL γU : ℝ}
    (hH : ∀ k, Measurable (H k)) (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω ↦ (H k ω, fun n ↦ X k n ω)) P)
    (hmap : ∀ k, P.map (fun ω ↦ (H k ω, fun n ↦ X k n ω)) = streamMixtureMeasure μ₀ μ₁ π)
    (hπ : π ∈ Set.Icc 0 1) (hLU : γL ≤ γU)
    (hstop₁ : ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ ↦ μ₁),
      stageStoppingTime μ₀ μ₁ (fun n (s' : ℕ → 𝒳) ↦ s' n) γL γU s ≠ ⊤)
    (hpos : 0 < (1 - π) * stageFPR (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₀ μ₁
          (fun n (s : ℕ → 𝒳) ↦ s n) γL γU +
        π * (1 - stageFNR (Measure.infinitePi fun _ : ℕ ↦ μ₁) μ₀ μ₁
          (fun n (s : ℕ → 𝒳) ↦ s n) γL γU)) :
    ∫ ω, ((streamsVisited μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P =
      expectedStreamsFromRates π
        (stageFPR (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU)
        (stageFNR (Measure.infinitePi fun _ : ℕ ↦ μ₁) μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU) := by
  have hindepX : iIndepFun (fun k ω n ↦ X k n ω) P :=
    hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hp_val := measureReal_stageTargetEvent_of_map_streamMixtureMeasure
    hH hX hmap hπ hLU hstop₁
  have hp_eq : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU) := fun k ↦ (hp_val k).trans (hp_val 0).symm
  have hp0 : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU) := (hp_val 0).symm ▸ hpos
  rw [integral_streamsVisited_eq hX hindepX hp_eq hp0, hp_val 0, expectedStreamsFromRates_def]

/-- Exact expected number of stream switches
`E[k_τ - 1] = expectedStreamsFromRates π α β - 1` for independent streams with marginal law
`streamMixtureMeasure μ₀ μ₁ π`. -/
theorem integral_firstTargetIdx_eq_expectedStreamsFromRates_sub_one [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ₀ μ₁ : Measure 𝒳}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {H : ℕ → Ω → Bool} {X : ℕ → ℕ → Ω → 𝒳} {π γL γU : ℝ}
    (hH : ∀ k, Measurable (H k)) (hX : ∀ k n, Measurable (X k n))
    (hindep : iIndepFun (fun k ω ↦ (H k ω, fun n ↦ X k n ω)) P)
    (hmap : ∀ k, P.map (fun ω ↦ (H k ω, fun n ↦ X k n ω)) = streamMixtureMeasure μ₀ μ₁ π)
    (hπ : π ∈ Set.Icc 0 1) (hLU : γL ≤ γU)
    (hstop₁ : ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ ↦ μ₁),
      stageStoppingTime μ₀ μ₁ (fun n (s' : ℕ → 𝒳) ↦ s' n) γL γU s ≠ ⊤)
    (hpos : 0 < (1 - π) * stageFPR (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₀ μ₁
          (fun n (s : ℕ → 𝒳) ↦ s n) γL γU +
        π * (1 - stageFNR (Measure.infinitePi fun _ : ℕ ↦ μ₁) μ₀ μ₁
          (fun n (s : ℕ → 𝒳) ↦ s n) γL γU)) :
    ∫ ω, ((firstTargetIdx μ₀ μ₁ X γL γU ω).untopA : ℝ) ∂P =
      expectedStreamsFromRates π
        (stageFPR (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU)
        (stageFNR (Measure.infinitePi fun _ : ℕ ↦ μ₁) μ₀ μ₁ (fun n (s : ℕ → 𝒳) ↦ s n) γL γU) -
        1 := by
  have hindepX : iIndepFun (fun k ω n ↦ X k n ω) P :=
    hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hp_val := measureReal_stageTargetEvent_of_map_streamMixtureMeasure
    hH hX hmap hπ hLU hstop₁
  have hp_eq : ∀ k, P.real (stageTargetEvent μ₀ μ₁ (X k) γL γU) =
      P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU) := fun k ↦ (hp_val k).trans (hp_val 0).symm
  have hp0 : 0 < P.real (stageTargetEvent μ₀ μ₁ (X 0) γL γU) := (hp_val 0).symm ▸ hpos
  rw [integral_firstTargetIdx_eq hX hindepX hp_eq hp0, hp_val 0, expectedStreamsFromRates_def]
  have hne : (1 - π) * stageFPR (Measure.infinitePi fun _ : ℕ ↦ μ₀) μ₀ μ₁
        (fun n (s : ℕ → 𝒳) ↦ s n) γL γU +
      π * (1 - stageFNR (Measure.infinitePi fun _ : ℕ ↦ μ₁) μ₀ μ₁
        (fun n (s : ℕ → 𝒳) ↦ s n) γL γU) ≠ 0 := hpos.ne'
  field_simp [hne]

end GeometricStoppingLaw

/-! ### Prefix-filtration stopped-sum helpers and ENNReal Wald identity -/

section PrefixStoppedHelpers

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- The event `{k ≤ firstTargetIdx}` lies in the `k`-th prefix σ-algebra `prefixFiltration`. -/
theorem measurableSet_le_firstTargetIdx_prefixFiltration {μ₀ μ₁ : Measure 𝒳}
    {X : ℕ → ℕ → Ω → 𝒳} (hX : ∀ k n, Measurable (X k n)) (γL γU : ℝ) (k : ℕ) :
    MeasurableSet[prefixFiltration (fun j ω n ↦ X j n ω)
      (fun j ↦ measurable_pi_iff.mpr (hX j)) k]
      {ω | (k : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω} := by
  let h𝒴 : ∀ j, Measurable (fun ω n ↦ X j n ω) := fun j ↦ measurable_pi_iff.mpr (hX j)
  have hset : {ω | (k : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω} =
      ⋂ j ∈ Finset.range k, (stageTargetEvent μ₀ μ₁ (X j) γL γU)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, le_firstTargetIdx_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
  rw [hset]
  refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
  rw [← preimage_stageTargetEvent_coordStream (Y := X j)]
  exact (measurable_prefixFiltration_of_lt _ h𝒴 (Finset.mem_range.mp hj))
    (measurableSet_stageTargetEvent μ₀ μ₁ (fun n ↦ measurable_pi_apply n) γL γU).compl

/-- Measurability and `L¹`-expectation identity for an almost-everywhere finite stopped sum
`∑' k, (A k).indicator (Z k)` where `(A k).indicator 1` is independent of `Z k`. -/
theorem integrable_and_integral_stopped_sum {P : Measure Ω}
    {A : ℕ → Set Ω} {Z : ℕ → Ω → ℝ} {S : Ω → ℝ}
    (hA_meas : ∀ k, MeasurableSet (A k))
    (hZ_int : ∀ k, Integrable (Z k) P)
    (hindep_ind : ∀ k, (A k).indicator (1 : Ω → ℝ) ⟂ᵢ[P] Z k)
    (hsum_prob : Summable fun k ↦ P.real (A k))
    (hbdd_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∫ ω, ‖Z k ω‖ ∂P ≤ C)
    (hae_eq : S =ᵐ[P] fun ω ↦ ∑' k : ℕ, (A k).indicator (Z k) ω)
    (hS_meas : AEStronglyMeasurable S P) :
    Integrable S P ∧ ∫ ω, S ω ∂P = ∑' k : ℕ, P.real (A k) * ∫ ω, Z k ω ∂P := by
  let F : ℕ → Ω → ℝ := fun k ω ↦ (A k).indicator (Z k) ω
  have hF_int : ∀ k, Integrable (F k) P := fun k ↦ (hZ_int k).indicator (hA_meas k)
  have hF_prod : ∀ k ω, F k ω = (A k).indicator (1 : Ω → ℝ) ω * Z k ω := by
    intro k ω
    by_cases hω : ω ∈ A k
    · change (A k).indicator (Z k) ω = _
      rw [indicator_of_mem hω, indicator_of_mem hω, Pi.one_apply, one_mul]
    · change (A k).indicator (Z k) ω = _
      rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  have hF_norm_prod : ∀ k ω, ‖F k ω‖ = (A k).indicator (1 : Ω → ℝ) ω * ‖Z k ω‖ := by
    intro k ω
    by_cases hω : ω ∈ A k
    · change ‖(A k).indicator (Z k) ω‖ = _
      rw [indicator_of_mem hω, indicator_of_mem hω, Pi.one_apply, one_mul]
    · change ‖(A k).indicator (Z k) ω‖ = _
      rw [indicator_of_notMem hω, indicator_of_notMem hω, norm_zero, zero_mul]
  have hF_norm_eq : ∀ k, ∫ ω, ‖F k ω‖ ∂P = P.real (A k) * ∫ ω, ‖Z k ω‖ ∂P := by
    intro k
    simp_rw [hF_norm_prod k]
    have hind_norm : (A k).indicator (1 : Ω → ℝ) ⟂ᵢ[P] (fun ω ↦ ‖Z k ω‖) :=
      (hindep_ind k).comp measurable_id measurable_norm
    rw [hind_norm.integral_fun_mul_eq_mul_integral
      (measurable_const.indicator (hA_meas k)).aestronglyMeasurable
      (hZ_int k).norm.aestronglyMeasurable, integral_indicator_one (hA_meas k)]
  have hF_int_eq : ∀ k, ∫ ω, F k ω ∂P = P.real (A k) * ∫ ω, Z k ω ∂P := by
    intro k
    simp_rw [hF_prod k]
    rw [(hindep_ind k).integral_fun_mul_eq_mul_integral
      (measurable_const.indicator (hA_meas k)).aestronglyMeasurable
      (hZ_int k).aestronglyMeasurable, integral_indicator_one (hA_meas k)]
  rcases hbdd_norm with ⟨C, _, hC⟩
  have hF_sum : Summable fun k ↦ ∫ ω, ‖F k ω‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (hsum_prob.mul_right C)
    rw [hF_norm_eq k]
    exact mul_le_mul_of_nonneg_left (hC k) measureReal_nonneg
  have htsum_enorm_lt : ∑' k, ∫⁻ ω, ‖F k ω‖ₑ ∂P < ⊤ := by
    have heq : (fun k ↦ ∫⁻ ω, ‖F k ω‖ₑ ∂P) =
        fun k ↦ ENNReal.ofReal (∫ ω, ‖F k ω‖ ∂P) := by
      ext k
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_lt_top
  have hS_int : Integrable S P := by
    refine ⟨hS_meas, ?_⟩
    have hae_enorm : (fun ω ↦ ‖S ω‖ₑ) =ᵐ[P] fun ω ↦ ‖∑' k, F k ω‖ₑ :=
      hae_eq.mono fun ω hω ↦ congrArg eNorm hω
    rw [HasFiniteIntegral, lintegral_congr_ae hae_enorm]
    calc
      ∫⁻ ω, ‖∑' k, F k ω‖ₑ ∂P ≤ ∫⁻ ω, ∑' k, ‖F k ω‖ₑ ∂P :=
        lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' k, ∫⁻ ω, ‖F k ω‖ₑ ∂P :=
        lintegral_tsum fun k ↦ (hF_int k).1.eNorm
      _ < ⊤ := htsum_enorm_lt
  refine ⟨hS_int, ?_⟩
  rw [integral_congr_ae hae_eq, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr hF_int_eq

/-- `AEStronglyMeasurable` criterion for a finite-prefix stopped sum `∑ k < τ, Z k` via
pointwise convergence of finite indicator partial sums. -/
theorem aestronglyMeasurable_stopped_prefix_sum {P : Measure Ω} {τ : Ω → WithTop ℕ}
    {A : ℕ → Set Ω} {Z : ℕ → Ω → ℝ} {S : Ω → ℝ}
    (hA_meas : ∀ k, MeasurableSet (A k))
    (hZ_meas : ∀ k, AEStronglyMeasurable (Z k) P)
    (hae_first : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hS : ∀ ω, τ ω ≠ ⊤ → S ω = ∑ k ∈ Finset.range (τ ω).untopA, Z k ω)
    (hA_iff : ∀ ω (K : ℕ), τ ω = (K : WithTop ℕ) → ∀ k, ω ∈ A k ↔ k < K) :
    AEStronglyMeasurable S P := by
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun N ↦ ∑ k ∈ Finset.range N, (A k).indicator (Z k))
    (fun N ↦ Finset.aestronglyMeasurable_sum (Finset.range N) fun k _ ↦
      (hZ_meas k).indicator (hA_meas k)) ?_
  filter_upwards [hae_first] with ω hK
  lift τ ω to ℕ using hK with K hK_eq
  have hSω : S ω = ∑ k ∈ Finset.range K, Z k ω := by
    have heq := hS ω (hK_eq ▸ WithTop.coe_ne_top)
    rwa [← hK_eq] at heq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop K] with N hNK
  simp only [Finset.sum_apply]
  rw [hSω, ← Finset.sum_subset (Finset.range_mono hNK)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (indicator_of_mem ((hA_iff ω K hK_eq.symm k).mpr (Finset.mem_range.mp hk)) _).symm
  · intro k _ hknot
    exact indicator_of_notMem
      (mt (hA_iff ω K hK_eq.symm k).mp (Finset.mem_range.not.mp hknot)) _

end PrefixStoppedHelpers

end Papers.arxiv_2303_09647
