module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Levine, Vittoria Silvestri,
   "Universality Conjectures for Activated Random Walk", arXiv:2306.01698,
   https://arxiv.org/abs/2306.01698, DOI: https://doi.org/10.1214/24-ps25. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.FlatInstructionStream
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.ThresholdSharpness
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2306_01698.PointAndMultipleSources

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Stationary Ergodic Initial Laws and Subcritical Poisson Sprinkling for Activated Random Walk

Formalization of Section 4 of Lionel Levine and Vittoria Silvestri,
*Universality Conjectures for Activated Random Walk* (`arXiv:2306.01698v1`,
`universality-conjectures-ARW_arxiv_v1.tex`), on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers. Internal reductions, Poisson-sprinkling ergodicity, thermodynamic stabilization coupling,
and uniqueness of the subcritical limit measure are proved under standard Lean axioms; results
depending on Rolla–Sidoravicius–Zindy threshold sharpness (`rsz_thresholdDensity_universality`,
`existsUnique_rsz_thresholdDensity`, `ae_fixatesLocallyState_of_lt_criticalDensity`,
`ae_fixatesLocallyState_poissonSprinkle`, `ae_eventually_box_terminalBoolConfig_poissonSprinkle`,
`IsSubcriticalUniversalLimit.unique`, `existsUnique_subcriticalUniversalLimit_iff`, and
`exists_d2_stationaryErgodic_witness`) invoke the registered `ThresholdSharpness` pillars
(`rolla_sidoravicius_zindy_criticalDensity_bounds` and
`rolla_sidoravicius_zindy_subcritical_fixatesLocally`) in addition to standard Lean axioms.

## Main declarations

- **Universality and uniqueness of the threshold density `ζ_c`**:
  `rsz_thresholdDensity_universality`, `existsUnique_rsz_thresholdDensity`.
- **Stationary ergodic `ARWState` laws and independent Poisson sprinkling**:
  `IsErgodicARWStateLawOfDensity`, `isErgodicARWStateLawOfDensity_zero`,
  `isErgodicARWStateLawOfDensity_sleepy`, `isErgodicARWStateLawOfDensity_of_nat`,
  `poissonSprinkleFieldLaw`, `sprinkleARWConfig`, `particleCount_sprinkleARWConfig`,
  `sprinkleARWConfig_le_initConfig`.
- **Infinite-volume `ARWState` stabilization and subcritical Poisson sprinkling**:
  `infiniteStateMoveOdometer`, `infiniteStateMoveOdometer_initConfig`,
  `infiniteStateMoveOdometer_le_particleCount`, `FixatesLocallyState`,
  `fixatesLocallyState_initConfig_iff`, `ae_fixatesLocallyState_of_lt_criticalDensity`,
  `ae_fixatesLocallyState_poissonSprinkle`.
- **Terminal sleeping configurations and thermodynamic box stabilization**:
  `stateTerminalSleepInd`, `stateTerminalSleepInd_initConfig`, `stateTerminalSleepBool`,
  `stateTerminalSleepBool_initConfig`, `exists_box_terminalBoolConfig_eq_of_fixatesLocallyState`,
  `ae_eventually_box_terminalBoolConfig_poissonSprinkle`, `subcriticalSprinkledLaw`.
- **Universal limit of subcritical measures and witness**:
  `IsSubcriticalUniversalLimit`, `IsSubcriticalUniversalLimit.unique`,
  `UniversalSubcriticalLimitProp`, `existsUnique_subcriticalUniversalLimit_iff`,
  `exists_d2_stationaryErgodic_witness`.

## Source correspondence

- **Section 4**:
  - `\label{t.RSZ}` (lines 356–359): `rsz_thresholdDensity_universality` and
    `existsUnique_rsz_thresholdDensity`.
  - Section 4.1 prose stabilization under Poisson sprinkling (lines 361–367):
    `IsErgodicARWStateLawOfDensity`, `poissonSprinkleFieldLaw`, `sprinkleARWConfig`,
    `infiniteStateMoveOdometer`, `FixatesLocallyState`,
    `ae_fixatesLocallyState_of_lt_criticalDensity`, `ae_fixatesLocallyState_poissonSprinkle`,
    `stateTerminalSleepInd`, `stateTerminalSleepBool`,
    `exists_box_terminalBoolConfig_eq_of_fixatesLocallyState`,
    `ae_eventually_box_terminalBoolConfig_poissonSprinkle`, and `subcriticalSprinkledLaw`.
  - `\label{c.subcritical}` (lines 368–376): `IsSubcriticalUniversalLimit`,
    `IsSubcriticalUniversalLimit.unique`, `UniversalSubcriticalLimitProp`, and
    `existsUnique_subcriticalUniversalLimit_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_01698

open ProbabilityTheory PaperLib.ProbabilityTheory MeasureTheory Filter Topology Set
open scoped ENNReal

/-! ### 1. Universality and uniqueness of the threshold density `ζ_c` -/

/-- **Rolla–Sidoravicius–Zindy universality of the threshold density `ζ_c`**:
for every dimension `d ≥ 1` and positive sleep rate `lam > 0`, `arwCriticalDensity d lam ∈ (0, 1]`
separates almost-sure local fixation below `ζ_c` from almost-sure failure of local fixation above
`ζ_c` across all `ℤ^d`-ergodic initial laws of finite mean density `ζ`. -/
theorem rsz_thresholdDensity_universality (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    0 < arwCriticalDensity d lam ∧ arwCriticalDensity d lam ≤ 1 ∧
      ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ), IsErgodicInitialLawOfDensity d ν ζ →
        (ζ < arwCriticalDensity d lam →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) ∧
        (arwCriticalDensity d lam < ζ →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2) := by
  rcases rolla_sidoravicius_zindy_criticalDensity_bounds d hlam with ⟨hpos, hle⟩
  exact ⟨hpos, hle, fun ν ζ hν ↦
    ⟨rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam hν,
      rolla_sidoravicius_zindy_supercritical_not_fixatesLocally d hlam hν⟩⟩

/-- **Existence and uniqueness of the RSZ threshold density**: for `d ≥ 1` and
`lam > 0`, there is a unique real threshold `z_c` separating subcritical almost-sure local fixation
from supercritical almost-sure non-fixation across all `ℤ^d`-ergodic initial laws. -/
theorem existsUnique_rsz_thresholdDensity (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    ∃! z_c : ℝ,
      ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ), IsErgodicInitialLawOfDensity d ν ζ →
        (ζ < z_c →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) ∧
        (z_c < ζ →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), ¬ FixatesLocally d q.1 q.2) := by
  refine ⟨arwCriticalDensity d lam, (rsz_thresholdDensity_universality d hlam).2.2, fun z_c hz ↦ ?_⟩
  exact eq_arwCriticalDensity_of_ergodic_dichotomy d hlam
    (fun ν ζ hν hlt ↦ (hz ν ζ hν).1 hlt)
    (fun ν ζ hν hgt ↦ (hz ν ζ hν).2 hgt)

/-! ### 2. Stationary ergodic `ARWState` laws and independent Poisson sprinkling -/

/-- A stationary `ℤ^d`-ergodic law `ν₀` on `(Fin d → ℤ) → ARWState` (configurations in
`(ℕ ∪ {s})^{ℤ^d}`) of finite mean particle density `ζ₀ : ℝ`. -/
def IsErgodicARWStateLawOfDensity (d : ℕ) (ν₀ : Measure ((Fin d → ℤ) → ARWState))
    (ζ₀ : ℝ) : Prop :=
  IsErgodicLatticeShift d ν₀ ∧
    Integrable (fun η : (Fin d → ℤ) → ARWState ↦ ((η 0).particleCount : ℝ)) ν₀ ∧
    ∫ η, ((η 0).particleCount : ℝ) ∂ν₀ = ζ₀

/-- Definitional expansion of `IsErgodicARWStateLawOfDensity`. -/
theorem isErgodicARWStateLawOfDensity_def (d : ℕ) (ν₀ : Measure ((Fin d → ℤ) → ARWState))
    (ζ₀ : ℝ) :
    IsErgodicARWStateLawOfDensity d ν₀ ζ₀ =
      (IsErgodicLatticeShift d ν₀ ∧
        Integrable (fun η : (Fin d → ℤ) → ARWState ↦ ((η 0).particleCount : ℝ)) ν₀ ∧
        ∫ η, ((η 0).particleCount : ℝ) ∂ν₀ = ζ₀) := by rfl

/-- Logical characterization of `IsErgodicARWStateLawOfDensity`. -/
@[simp]
theorem isErgodicARWStateLawOfDensity_iff (d : ℕ) (ν₀ : Measure ((Fin d → ℤ) → ARWState))
    (ζ₀ : ℝ) :
    IsErgodicARWStateLawOfDensity d ν₀ ζ₀ ↔
      IsErgodicLatticeShift d ν₀ ∧
        Integrable (fun η : (Fin d → ℤ) → ARWState ↦ ((η 0).particleCount : ℝ)) ν₀ ∧
        ∫ η, ((η 0).particleCount : ℝ) ∂ν₀ = ζ₀ := by exact Iff.rfl

/-- The mean particle density `ζ₀` of any `IsErgodicARWStateLawOfDensity` is nonnegative. -/
theorem IsErgodicARWStateLawOfDensity.density_nonneg {d : ℕ}
    {ν₀ : Measure ((Fin d → ℤ) → ARWState)} {ζ₀ : ℝ}
    (hν₀ : IsErgodicARWStateLawOfDensity d ν₀ ζ₀) : 0 ≤ ζ₀ :=
  hν₀.2.2 ▸ integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- The Dirac mass on the empty configuration `fun _ ↦ ARWState.zero` is a stationary ergodic
`ARWState` law of density `0`. -/
theorem isErgodicARWStateLawOfDensity_zero (d : ℕ) :
    IsErgodicARWStateLawOfDensity d (Measure.dirac (fun _ : Fin d → ℤ ↦ ARWState.zero)) 0 := by
  refine ⟨isErgodicLatticeShift_dirac_const d ARWState.zero, integrable_dirac (by simp), ?_⟩
  rw [integral_dirac' (fun η : (Fin d → ℤ) → ARWState ↦ ((η 0).particleCount : ℝ))
    (fun _ ↦ ARWState.zero)
    ((Measurable.of_discrete (f := fun s : ARWState ↦ (s.particleCount : ℝ))).comp
      (measurable_pi_apply 0)).stronglyMeasurable]
  simp

/-- The Dirac mass on the all-sleeping configuration `fun _ ↦ ARWState.sleepy` is a stationary
ergodic `ARWState` law of density `1`. -/
theorem isErgodicARWStateLawOfDensity_sleepy (d : ℕ) :
    IsErgodicARWStateLawOfDensity d (Measure.dirac (fun _ : Fin d → ℤ ↦ ARWState.sleepy)) 1 := by
  refine ⟨isErgodicLatticeShift_dirac_const d ARWState.sleepy, integrable_dirac (by simp), ?_⟩
  rw [integral_dirac' (fun η : (Fin d → ℤ) → ARWState ↦ ((η 0).particleCount : ℝ))
    (fun _ ↦ ARWState.sleepy)
    ((Measurable.of_discrete (f := fun s : ARWState ↦ (s.particleCount : ℝ))).comp
      (measurable_pi_apply 0)).stronglyMeasurable]
  simp

private lemma isProbabilityMeasure_map_of_measurable' {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measurable_initConfig_lattice (d : ℕ) :
    Measurable (initConfig (V := Fin d → ℤ)) :=
  measurable_pi_iff.mpr fun x ↦
    (Measurable.of_discrete (f := ARWState.ofNat)).comp (measurable_pi_apply x)

/-- Pushing forward any all-active ergodic initial law `ν` of density `ζ` along `initConfig` yields
an `IsErgodicARWStateLawOfDensity` of the same density `ζ`. -/
theorem isErgodicARWStateLawOfDensity_of_nat {d : ℕ} {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) :
    IsErgodicARWStateLawOfDensity d (ν.map initConfig) ζ := by
  have _ := hν.1.isProbabilityMeasure
  have hm_init := measurable_initConfig_lattice d
  have _ := isProbabilityMeasure_map_of_measurable' ν hm_init
  have hshift_comm (h : Fin d → ℤ) :
      latticeShift h ∘ initConfig (V := Fin d → ℤ) = initConfig ∘ latticeShift h := rfl
  have hinv : IsLatticeShiftInvariant d (ν.map initConfig) := fun h ↦
    ⟨measurable_latticeShift h, by
      rw [Measure.map_map (measurable_latticeShift h) hm_init, hshift_comm h,
        ← Measure.map_map hm_init (measurable_latticeShift h),
        (hν.1.isLatticeShiftInvariant h).map_eq]⟩
  have herg : IsErgodicLatticeShift d (ν.map initConfig) := by
    refine ⟨inferInstance, hinv, fun s hs hs_inv ↦ ?_⟩
    rw [Measure.map_apply hm_init hs]
    exact hν.1.measure_eq_zero_or_one (hm_init hs) fun h ↦ by
      rw [← Set.preimage_comp, ← hshift_comm h, Set.preimage_comp, hs_inv h]
  let fState : ((Fin d → ℤ) → ARWState) → ℝ := fun η ↦ ((η 0).particleCount : ℝ)
  have hf_meas : StronglyMeasurable fState :=
    ((Measurable.of_discrete (f := fun s : ARWState ↦ (s.particleCount : ℝ))).comp
      (measurable_pi_apply (0 : Fin d → ℤ))).stronglyMeasurable
  have hcomp : fState ∘ initConfig = fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ) := by
    ext η; simp [fState]
  refine ⟨herg, (integrable_map_measure hf_meas.aestronglyMeasurable hm_init.aemeasurable).mpr
    (hcomp.symm ▸ hν.2.1), ?_⟩
  rw [integral_map hm_init.aemeasurable hf_meas.aestronglyMeasurable]
  simpa [fState] using hν.2.2

/-- Product law on `(Fin d → ℤ) → ℕ` of independent Poisson random variables `(ξ_t(x))_{x ∈ ℤ^d}`
with common rate `Real.toNNReal t`. -/
noncomputable def poissonSprinkleFieldLaw (d : ℕ) (t : ℝ) : Measure ((Fin d → ℤ) → ℕ) :=
  Measure.infinitePi fun _ : Fin d → ℤ ↦ ProbabilityTheory.poissonMeasure (Real.toNNReal t)

/-- Definitional expansion of `poissonSprinkleFieldLaw`. -/
theorem poissonSprinkleFieldLaw_def (d : ℕ) (t : ℝ) :
    poissonSprinkleFieldLaw d t =
      Measure.infinitePi fun _ : Fin d → ℤ ↦
        ProbabilityTheory.poissonMeasure (Real.toNNReal t) := by rfl

/-- `poissonSprinkleFieldLaw d t` is a probability measure on `(Fin d → ℤ) → ℕ`. -/
instance instIsProbabilityMeasurePoissonSprinkleFieldLaw (d : ℕ) (t : ℝ) :
    IsProbabilityMeasure (poissonSprinkleFieldLaw d t) := by
  rw [poissonSprinkleFieldLaw_def]; infer_instance

/-- Site-wise addition `η₀ + ξ` of `ξ x` active particles to an `ARWState` configuration `η₀`. -/
def sprinkleARWConfig {V : Type*} (η₀ : V → ARWState) (ξ : V → ℕ) : V → ARWState :=
  fun x ↦ (ARWState.addActive)^[ξ x] (η₀ x)

/-- Definitional expansion of `sprinkleARWConfig`. -/
theorem sprinkleARWConfig_def {V : Type*} (η₀ : V → ARWState) (ξ : V → ℕ) :
    sprinkleARWConfig η₀ ξ = fun x ↦ (ARWState.addActive)^[ξ x] (η₀ x) := by rfl

/-- Pointwise evaluation of `sprinkleARWConfig`. -/
@[simp]
theorem sprinkleARWConfig_apply {V : Type*} (η₀ : V → ARWState) (ξ : V → ℕ) (x : V) :
    sprinkleARWConfig η₀ ξ x = (ARWState.addActive)^[ξ x] (η₀ x) := by rfl

/-- Adding `ξ x` active particles increases the total particle count at `x` by `ξ x`. -/
theorem particleCount_sprinkleARWConfig {V : Type*} (η₀ : V → ARWState) (ξ : V → ℕ) (x : V) :
    (sprinkleARWConfig η₀ ξ x).particleCount = (η₀ x).particleCount + ξ x := by
  simp only [sprinkleARWConfig_apply]
  generalize ξ x = k
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ARWState.particleCount_addActive, ih]; omega

private lemma addActive_ofNat_eq (m : ℕ) :
    (ARWState.ofNat m).addActive = ARWState.ofNat (m + 1) := by
  cases m <;> rfl

/-- Every sprinkled state `sprinkleARWConfig η₀ ξ x` is bounded above in the `ARWState` order by the
all-active configuration with site-wise particle count `(η₀ x).particleCount + ξ x`. -/
theorem sprinkleARWConfig_le_initConfig {V : Type*} (η₀ : V → ARWState) (ξ : V → ℕ) (x : V) :
    sprinkleARWConfig η₀ ξ x ≤ initConfig (fun z ↦ (η₀ z).particleCount + ξ z) x := by
  simp only [sprinkleARWConfig_apply, initConfig_apply]
  generalize ξ x = k
  induction k with
  | zero => simpa using arwState_le_ofNat_particleCount (η₀ x)
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc, ← addActive_ofNat_eq]
    exact ARWState.addActive_mono ih

private lemma measurable_sprinkleARWConfig (d : ℕ) :
    Measurable (fun q : (((Fin d → ℤ) → ARWState) × ((Fin d → ℤ) → ℕ)) ↦
      sprinkleARWConfig q.1 q.2) := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  change Measurable ((fun p : ARWState × ℕ ↦ (ARWState.addActive)^[p.2] p.1) ∘
    fun q : (((Fin d → ℤ) → ARWState) × ((Fin d → ℤ) → ℕ)) ↦ (q.1 x, q.2 x))
  exact Measurable.of_discrete.comp
    (((measurable_pi_apply x).comp measurable_fst).prodMk
      ((measurable_pi_apply x).comp measurable_snd))

/-! ### 3. Infinite-volume `ARWState` stabilization and Poisson sprinkling -/

/-- Infinite-volume movement odometer on `ℤ^d` starting from an arbitrary `ARWState` configuration
`η : (Fin d → ℤ) → ARWState`. -/
noncomputable def infiniteStateMoveOdometer (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) : ℕ∞ :=
  ⨆ N : ℕ, leastActionMoveOdometer (latticeBox d N) η ω x

/-- Definitional expansion of `infiniteStateMoveOdometer`. -/
theorem infiniteStateMoveOdometer_def (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteStateMoveOdometer d η ω x =
      ⨆ N : ℕ, leastActionMoveOdometer (latticeBox d N) η ω x := by rfl

/-- Compatibility of `infiniteStateMoveOdometer` with `infiniteMoveOdometer` on all-active initial
configurations `initConfig η₀`. -/
@[simp]
theorem infiniteStateMoveOdometer_initConfig (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteStateMoveOdometer d (initConfig η₀) ω x = infiniteMoveOdometer d η₀ ω x := by rfl

/-- Monotonicity of `infiniteStateMoveOdometer` in the initial `ARWState` configuration. -/
theorem infiniteStateMoveOdometer_mono {d : ℕ} {η₁ η₂ : (Fin d → ℤ) → ARWState} (h : η₁ ≤ η₂)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteStateMoveOdometer d η₁ ω x ≤ infiniteStateMoveOdometer d η₂ ω x :=
  iSup_mono fun _ ↦ leastActionMoveOdometer_mono Finset.Subset.rfl
    (restrictConfig_mono Finset.Subset.rfl h) ω x

/-- Domination of `infiniteStateMoveOdometer` by the all-active movement odometer with matching
site-wise particle counts. -/
theorem infiniteStateMoveOdometer_le_particleCount (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteStateMoveOdometer d η ω x ≤
      infiniteMoveOdometer d (fun z ↦ (η z).particleCount) ω x :=
  infiniteStateMoveOdometer_mono (fun z ↦ arwState_le_ofNat_particleCount (η z)) ω x

private def extendFinsetStateConfig {d : ℕ} (Λ : Finset (Fin d → ℤ)) (f : ↥Λ → ARWState) :
    (Fin d → ℤ) → ARWState :=
  fun z ↦ if hz : z ∈ Λ then f ⟨z, hz⟩ else .zero

private lemma isLegalSeq_congr_state {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    {η₁ η₂ : (Fin d → ℤ) → ARWState} (h : ∀ z ∈ Λ, η₁ z = η₂ z)
    (ω : ARWStack (Fin d → ℤ)) (α : List (Fin d → ℤ)) :
    IsLegalSeq Λ ω η₁ α ↔ IsLegalSeq Λ ω η₂ α := by
  have hr : restrictConfig Λ η₁ = restrictConfig Λ η₂ := by
    ext z; by_cases hz : z ∈ Λ <;> simp [restrictConfig_apply, hz, h]
  rw [← isLegalSeq_restrictConfig Λ ω η₁ α, hr, isLegalSeq_restrictConfig]

private lemma measurable_leastActionMoveOdometer_state_prod {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
      leastActionMoveOdometer Λ q.1 q.2 x) := fun s _ ↦ by
  rw [show (fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
      leastActionMoveOdometer Λ q.1 q.2 x) ⁻¹' s =
      ⋃ f : ↥Λ → ARWState,
        ((fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦ Λ.restrict q.1) ⁻¹' {f}) ∩
          ((fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
            leastActionMoveOdometer Λ (extendFinsetStateConfig Λ f) q.2 x) ⁻¹' s) by
    ext ⟨η, ω⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨Λ.restrict η, rfl, ?_⟩, fun ⟨f, hf, hs⟩ ↦ ?_⟩
    · have hdep : ∀ z ∈ Λ, extendFinsetStateConfig Λ (Λ.restrict η) z = η z := fun z hz ↦ by
        simp [extendFinsetStateConfig, Finset.restrict, hz]
      have heq : leastActionMoveOdometer Λ (extendFinsetStateConfig Λ (Λ.restrict η)) ω x =
          leastActionMoveOdometer Λ η ω x := by
        simp only [leastActionMoveOdometer_def, isLegalSeq_congr_state hdep]
      rwa [heq]
    · have hdep : ∀ z ∈ Λ, extendFinsetStateConfig Λ f z = η z := fun z hz ↦ by
        simp [extendFinsetStateConfig, hz, ← hf, Finset.restrict]
      have heq : leastActionMoveOdometer Λ (extendFinsetStateConfig Λ f) ω x =
          leastActionMoveOdometer Λ η ω x := by
        simp only [leastActionMoveOdometer_def, isLegalSeq_congr_state hdep]
      rwa [← heq]]
  exact MeasurableSet.iUnion fun f ↦
    (((Finset.measurable_restrict Λ).comp measurable_fst) (measurableSet_singleton f)).inter
      (((measurable_leastActionMoveOdometer Λ (extendFinsetStateConfig Λ f) x).comp measurable_snd)
        MeasurableSet.of_discrete)

private lemma measurable_iSup_enat_state {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℕ∞}
    (hf : ∀ n, Measurable (f n)) : Measurable (fun ω ↦ ⨆ n, f n ω) := by
  intro s _
  have hle (k : ℕ) : MeasurableSet {ω | (k : ℕ∞) ≤ ⨆ n, f n ω} := by
    have heq : {ω | (k : ℕ∞) ≤ ⨆ n, f n ω} = ⋃ n : ℕ, {ω | (k : ℕ∞) ≤ f n ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hk ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans (le_iSup (fun m ↦ f m ω) n)⟩
      cases k with
      | zero => exact ⟨0, bot_le⟩
      | succ m =>
        by_contra hno; push Not at hno
        have hbd : (⨆ n, f n ω) ≤ (m : ℕ∞) := iSup_le fun n ↦ by
          have hlt := hno n
          cases hv : f n ω with
          | top => rw [hv] at hlt; exact absurd hlt (not_lt.mpr le_top)
          | coe r =>
            rw [hv, ENat.natCast_lt_natCast] at hlt
            exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp hlt)
        exact absurd (ENat.natCast_le_natCast.mp (hk.trans hbd)) (by omega)
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      hf n (MeasurableSet.of_discrete : MeasurableSet {a | (k : ℕ∞) ≤ a})
  have hsing : ∀ a : ℕ∞, MeasurableSet {ω | (⨆ n, f n ω) = a} := fun a ↦ match a with
    | ⊤ => by
      have heq : {ω | (⨆ n, f n ω) = ⊤} = ⋂ k : ℕ, {ω | (k : ℕ∞) ≤ ⨆ n, f n ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun ht k ↦ ht ▸ le_top, fun hall ↦ by
          cases hv : ⨆ n, f n ω with
          | top => rfl
          | coe m =>
            have hm := hall (m + 1)
            rw [hv, ENat.natCast_le_natCast] at hm; omega⟩
      rw [heq]; exact MeasurableSet.iInter hle
    | (m : ℕ) => by
      have heq : {ω | (⨆ n, f n ω) = (m : ℕ∞)} =
          {ω | (m : ℕ∞) ≤ ⨆ n, f n ω} \ {ω | ((m + 1 : ℕ) : ℕ∞) ≤ ⨆ n, f n ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
        cases hv : ⨆ n, f n ω with
        | top => simp
        | coe r =>
          simp only [ENat.natCast_inj, ENat.natCast_le_natCast, ENat.natCast_lt_natCast]
          omega
      rw [heq]; exact (hle m).diff (hle (m + 1))
  rw [show (fun ω ↦ ⨆ n, f n ω) ⁻¹' s = ⋃ a : {a // a ∈ s}, {ω | (⨆ n, f n ω) = a.1} by
    ext ω; simp]
  exact MeasurableSet.iUnion fun a ↦ hsing a.1

/-- Joint measurability of `infiniteStateMoveOdometer` on
`((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ)`. -/
@[fun_prop]
theorem measurable_infiniteStateMoveOdometer (d : ℕ) (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
      infiniteStateMoveOdometer d q.1 q.2 x) :=
  measurable_iSup_enat_state fun N ↦
    measurable_leastActionMoveOdometer_state_prod (latticeBox d N) x

/-- Local fixation (stabilization) of an infinite-volume `ARWState` configuration `η` under `ω`:
every lattice site executes finitely many movement steps across all finite-box stabilizations. -/
def FixatesLocallyState (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) : Prop :=
  ∀ x : Fin d → ℤ, infiniteStateMoveOdometer d η ω x < ⊤

/-- Definitional expansion of `FixatesLocallyState`. -/
theorem fixatesLocallyState_def (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) :
    FixatesLocallyState d η ω = ∀ x : Fin d → ℤ, infiniteStateMoveOdometer d η ω x < ⊤ := by rfl

/-- Logical characterization of `FixatesLocallyState`. -/
@[simp]
theorem fixatesLocallyState_iff (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) :
    FixatesLocallyState d η ω ↔ ∀ x : Fin d → ℤ, infiniteStateMoveOdometer d η ω x < ⊤ := by
  exact Iff.rfl

/-- Compatibility of `FixatesLocallyState` with `FixatesLocally` on all-active configurations. -/
theorem fixatesLocallyState_initConfig_iff (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) :
    FixatesLocallyState d (initConfig η₀) ω ↔ FixatesLocally d η₀ ω := by exact Iff.rfl

/-- Measurability of the local-fixation event `{q | FixatesLocallyState d q.1 q.2}`. -/
theorem measurableSet_fixatesLocallyState (d : ℕ) :
    MeasurableSet {q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) |
      FixatesLocallyState d q.1 q.2} := by
  have heq : {q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) |
      FixatesLocallyState d q.1 q.2} =
      ⋂ x : Fin d → ℤ,
        (fun q ↦ infiniteStateMoveOdometer d q.1 q.2 x) ⁻¹' ({⊤} : Set ℕ∞)ᶜ := by
    ext q; simp [lt_top_iff_ne_top]
  rw [heq]
  exact MeasurableSet.iInter fun x ↦
    (measurable_infiniteStateMoveOdometer d x) (MeasurableSet.singleton (⊤ : ℕ∞)).compl

private lemma fixatesLocallyState_of_fixatesLocally_particleCount {d : ℕ}
    {η : (Fin d → ℤ) → ARWState} {ω : ARWStack (Fin d → ℤ)}
    (h : FixatesLocally d (fun z ↦ (η z).particleCount) ω) :
    FixatesLocallyState d η ω :=
  fun x ↦ lt_of_le_of_lt (infiniteStateMoveOdometer_le_particleCount d η ω x) (h x)

private lemma isErgodicInitialLawOfDensity_particleCount {d : ℕ}
    {ν₀ : Measure ((Fin d → ℤ) → ARWState)} {ζ₀ : ℝ}
    (hν₀ : IsErgodicARWStateLawOfDensity d ν₀ ζ₀) :
    IsErgodicInitialLawOfDensity d
      (ν₀.map (fun (η : (Fin d → ℤ) → ARWState) x ↦ (η x).particleCount)) ζ₀ := by
  have _ := hν₀.1.isProbabilityMeasure
  let Φ : ((Fin d → ℤ) → ARWState) → ((Fin d → ℤ) → ℕ) := fun η x ↦ (η x).particleCount
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun x ↦
      (Measurable.of_discrete (f := ARWState.particleCount)).comp (measurable_pi_apply x)
  have _ := isProbabilityMeasure_map_of_measurable' ν₀ hΦ_meas
  have hΦ_comm (h : Fin d → ℤ) : latticeShift h ∘ Φ = Φ ∘ latticeShift h := rfl
  have hinv : IsLatticeShiftInvariant d (ν₀.map Φ) := fun h ↦
    ⟨measurable_latticeShift h, by
      rw [Measure.map_map (measurable_latticeShift h) hΦ_meas, hΦ_comm h,
        ← Measure.map_map hΦ_meas (measurable_latticeShift h),
        (hν₀.1.isLatticeShiftInvariant h).map_eq]⟩
  have herg : IsErgodicLatticeShift d (ν₀.map Φ) := by
    refine ⟨inferInstance, hinv, fun s hs hs_inv ↦ ?_⟩
    rw [Measure.map_apply hΦ_meas hs]
    exact hν₀.1.measure_eq_zero_or_one (hΦ_meas hs) fun h ↦ by
      rw [← Set.preimage_comp, ← hΦ_comm h, Set.preimage_comp, hs_inv h]
  have hm_eval0 : Measurable (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_pi_apply 0)
  have hcomp : (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ∘ Φ =
      fun η : (Fin d → ℤ) → ARWState ↦ ((η 0).particleCount : ℝ) := rfl
  refine ⟨herg, (integrable_map_measure hm_eval0.stronglyMeasurable.aestronglyMeasurable
    hΦ_meas.aemeasurable).mpr (hcomp.symm ▸ hν₀.2.1), ?_⟩
  rw [integral_map hΦ_meas.aemeasurable hm_eval0.stronglyMeasurable.aestronglyMeasurable]
  exact hν₀.2.2

/-- Subcritical stabilization of stationary ergodic `ARWState` configurations: for `d ≥ 1`,
`lam > 0`, and any `IsErgodicARWStateLawOfDensity d ν₀ ζ₀` with `ζ₀ < arwCriticalDensity d lam`,
the configuration fixates locally almost surely. -/
theorem ae_fixatesLocallyState_of_lt_criticalDensity (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam)
    {ν₀ : Measure ((Fin d → ℤ) → ARWState)} {ζ₀ : ℝ}
    (hν₀ : IsErgodicARWStateLawOfDensity d ν₀ ζ₀) (hζ₀ : ζ₀ < arwCriticalDensity d lam) :
    ∀ᵐ q ∂ν₀.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocallyState d q.1 q.2 := by
  have _ := hν₀.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let Φ : ((Fin d → ℤ) → ARWState) → ((Fin d → ℤ) → ℕ) := fun η x ↦ (η x).particleCount
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun x ↦
      (Measurable.of_discrete (f := ARWState.particleCount)).comp (measurable_pi_apply x)
  have _ := isProbabilityMeasure_map_of_measurable' ν₀ hΦ_meas
  have hfix_nat := rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam
    (isErgodicInitialLawOfDensity_particleCount hν₀) hζ₀
  have hmap_prod : (ν₀.prod (arwStackMeasure (latticeNeighbors d) lam)).map
      (Prod.map Φ id) = (ν₀.map Φ).prod (arwStackMeasure (latticeNeighbors d) lam) := by
    rw [← Measure.map_prod_map _ _ hΦ_meas measurable_id, Measure.map_id]
  have hfix_pull : ∀ᵐ q ∂ν₀.prod (arwStackMeasure (latticeNeighbors d) lam),
      FixatesLocally d (Φ q.1) q.2 := by
    have hqmp : QuasiMeasurePreserving (Prod.map Φ (id : ARWStack (Fin d → ℤ) → _))
        (ν₀.prod (arwStackMeasure (latticeNeighbors d) lam))
        ((ν₀.map Φ).prod (arwStackMeasure (latticeNeighbors d) lam)) :=
      ⟨(hΦ_meas.prodMap measurable_id).aemeasurable, by rw [hmap_prod]⟩
    exact hqmp.ae hfix_nat
  exact hfix_pull.mono fun q hq ↦ fixatesLocallyState_of_fixatesLocally_particleCount hq

private lemma isErgodicInitialLawOfDensity_particleCount_add_poisson (d : ℕ) [NeZero d]
    {ν₀ : Measure ((Fin d → ℤ) → ARWState)} {ζ₀ t : ℝ}
    (hν₀ : IsErgodicARWStateLawOfDensity d ν₀ ζ₀) (ht₀ : 0 ≤ t) :
    let P₀ := ν₀.prod (poissonSprinkleFieldLaw d t)
    let Ψ : (((Fin d → ℤ) → ARWState) × ((Fin d → ℤ) → ℕ)) → ((Fin d → ℤ) → ℕ) :=
      fun q x ↦ (q.1 x).particleCount + q.2 x
    IsErgodicInitialLawOfDensity d (P₀.map Ψ) (ζ₀ + t) := by
  intro P₀ Ψ
  have _ := hν₀.1.isProbabilityMeasure
  let r : NNReal := Real.toNNReal t
  have hΨ_meas : Measurable Ψ :=
    measurable_pi_iff.mpr fun x ↦
      ((Measurable.of_discrete (f := ARWState.particleCount)).comp
        ((measurable_pi_apply x).comp measurable_fst)).add
        ((measurable_pi_apply x).comp measurable_snd)
  have _ := isProbabilityMeasure_map_of_measurable' P₀ hΨ_meas
  have hΨ_comm (h : Fin d → ℤ) : latticeShift h ∘ Ψ = Ψ ∘ prodLatticeShift h := rfl
  have hmp_prod (h : Fin d → ℤ) : MeasurePreserving (prodLatticeShift h) P₀ P₀ :=
    measurePreserving_prodLatticeShift hν₀.1.isLatticeShiftInvariant
      (measurePreserving_latticeShift_infinitePi (poissonMeasure r)) h
  have hinv : IsLatticeShiftInvariant d (P₀.map Ψ) := fun h ↦
    ⟨measurable_latticeShift h, by
      rw [Measure.map_map (measurable_latticeShift h) hΨ_meas, hΨ_comm h,
        ← Measure.map_map hΨ_meas (measurable_prodLatticeShift h), (hmp_prod h).map_eq]⟩
  have herg : IsErgodicLatticeShift d (P₀.map Ψ) := by
    refine ⟨inferInstance, hinv, fun s hs hs_inv ↦ ?_⟩
    rw [Measure.map_apply hΨ_meas hs]
    exact prod_infinitePi_ergodic_zero_one hν₀.1 (poissonMeasure r) (hΨ_meas hs) fun h ↦ by
      rw [← Set.preimage_comp, ← hΨ_comm h, Set.preimage_comp, hs_inv h]
  have hpoiss_int0 : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hm_eval0 : Measurable (fun ξ : (Fin d → ℤ) → ℕ ↦ (ξ 0 : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_pi_apply 0)
  have hmap_eval0 : (poissonSprinkleFieldLaw d t).map (fun ξ : (Fin d → ℤ) → ℕ ↦ ξ 0) =
      poissonMeasure r :=
    Measure.infinitePi_map_eval (fun _ : Fin d → ℤ ↦ poissonMeasure r) 0
  have hspr_int : Integrable (fun ξ : (Fin d → ℤ) → ℕ ↦ (ξ 0 : ℝ))
      (poissonSprinkleFieldLaw d t) := by
    have hcomp : (fun ξ : (Fin d → ℤ) → ℕ ↦ (ξ 0 : ℝ)) =
        (fun n : ℕ ↦ (n : ℝ)) ∘ fun ξ : (Fin d → ℤ) → ℕ ↦ ξ 0 := rfl
    rw [hcomp]
    exact (integrable_map_measure (Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable)
      (measurable_pi_apply 0).aemeasurable).mp (hmap_eval0.symm ▸ hpoiss_int0)
  have hspr_mean : (∫ ξ, (ξ 0 : ℝ) ∂poissonSprinkleFieldLaw d t) = t := by
    have h1 := integral_map (μ := poissonSprinkleFieldLaw d t) (measurable_pi_apply 0).aemeasurable
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).stronglyMeasurable.aestronglyMeasurable
    rw [hmap_eval0] at h1
    calc ∫ ξ, (ξ 0 : ℝ) ∂poissonSprinkleFieldLaw d t
      _ = ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r := h1.symm
      _ = (r : ℝ) := TauCeti.Probability.integral_natCast_poissonMeasure r
      _ = t := Real.coe_toNNReal t ht₀
  have hmp_fst : MeasurePreserving Prod.fst P₀ ν₀ := measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd P₀ (poissonSprinkleFieldLaw d t) :=
    measurePreserving_snd
  have hint_fst : Integrable (fun q : (((Fin d → ℤ) → ARWState) × ((Fin d → ℤ) → ℕ)) ↦
      ((q.1 0).particleCount : ℝ)) P₀ :=
    hmp_fst.integrable_comp_of_integrable hν₀.2.1
  have hint_snd : Integrable (fun q : (((Fin d → ℤ) → ARWState) × ((Fin d → ℤ) → ℕ)) ↦
      (q.2 0 : ℝ)) P₀ :=
    hmp_snd.integrable_comp_of_integrable hspr_int
  have hsum_eq : (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ∘ Ψ =
      fun q : (((Fin d → ℤ) → ARWState) × ((Fin d → ℤ) → ℕ)) ↦
        ((q.1 0).particleCount : ℝ) + (q.2 0 : ℝ) := by
    ext q; simp [Ψ]
  refine ⟨herg, (integrable_map_measure hm_eval0.stronglyMeasurable.aestronglyMeasurable
    hΨ_meas.aemeasurable).mpr (hsum_eq.symm ▸ hint_fst.add hint_snd), ?_⟩
  rw [integral_map hΨ_meas.aemeasurable hm_eval0.stronglyMeasurable.aestronglyMeasurable]
  change ∫ q, (((q.1 0).particleCount + q.2 0 : ℕ) : ℝ) ∂P₀ = ζ₀ + t
  simp_rw [Nat.cast_add]
  have hf1_m : StronglyMeasurable (fun η : (Fin d → ℤ) → ARWState ↦ ((η 0).particleCount : ℝ)) :=
    ((Measurable.of_discrete (f := fun s : ARWState ↦ (s.particleCount : ℝ))).comp
      (measurable_pi_apply (0 : Fin d → ℤ))).stronglyMeasurable
  have hf2_m : StronglyMeasurable (fun ξ : (Fin d → ℤ) → ℕ ↦ (ξ 0 : ℝ)) :=
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_pi_apply (0 : Fin d → ℤ))).stronglyMeasurable
  have hi1 : ∫ q, ((q.1 0).particleCount : ℝ) ∂P₀ = ζ₀ := by
    have hm := integral_map_of_stronglyMeasurable (μ := P₀) hmp_fst.measurable hf1_m
    rw [hmp_fst.map_eq, hν₀.2.2] at hm
    exact hm.symm
  have hi2 : ∫ q, (q.2 0 : ℝ) ∂P₀ = t := by
    have hm := integral_map_of_stronglyMeasurable (μ := P₀) hmp_snd.measurable hf2_m
    rw [hmp_snd.map_eq, hspr_mean] at hm
    exact hm.symm
  rw [integral_add hint_fst hint_snd, hi1, hi2]

/-- **Almost-sure stabilization under subcritical Poisson sprinkling** (Section 4.1, lines 365–366):
for `d ≥ 1`, `lam > 0`, a stationary ergodic `ARWState` law `ν₀` of density `ζ₀`, and independent
Poisson sprinkling of rate `0 ≤ t < arwCriticalDensity d lam - ζ₀`, the sprinkled configuration
`η₀ + ξ_t` fixates locally with probability `1`. -/
theorem ae_fixatesLocallyState_poissonSprinkle (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam)
    {ν₀ : Measure ((Fin d → ℤ) → ARWState)} {ζ₀ t : ℝ}
    (hν₀ : IsErgodicARWStateLawOfDensity d ν₀ ζ₀)
    (ht₀ : 0 ≤ t) (ht : t < arwCriticalDensity d lam - ζ₀) :
    ∀ᵐ p ∂(ν₀.prod (poissonSprinkleFieldLaw d t)).prod
        (arwStackMeasure (latticeNeighbors d) lam),
      FixatesLocallyState d (sprinkleARWConfig p.1.1 p.1.2) p.2 := by
  have _ := hν₀.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let P₀ := ν₀.prod (poissonSprinkleFieldLaw d t)
  let Ψ : (((Fin d → ℤ) → ARWState) × ((Fin d → ℤ) → ℕ)) → ((Fin d → ℤ) → ℕ) :=
    fun q x ↦ (q.1 x).particleCount + q.2 x
  have hΨ_meas : Measurable Ψ :=
    measurable_pi_iff.mpr fun x ↦
      ((Measurable.of_discrete (f := ARWState.particleCount)).comp
        ((measurable_pi_apply x).comp measurable_fst)).add
        ((measurable_pi_apply x).comp measurable_snd)
  have _ := isProbabilityMeasure_map_of_measurable' P₀ hΨ_meas
  have hsum_erg := isErgodicInitialLawOfDensity_particleCount_add_poisson d hν₀ ht₀
  have hfix_nat := rolla_sidoravicius_zindy_subcritical_fixatesLocally d hlam hsum_erg (by linarith)
  have hmap_prod : (P₀.prod (arwStackMeasure (latticeNeighbors d) lam)).map (Prod.map Ψ id) =
      (P₀.map Ψ).prod (arwStackMeasure (latticeNeighbors d) lam) := by
    rw [← Measure.map_prod_map _ _ hΨ_meas measurable_id, Measure.map_id]
  have hqmp : QuasiMeasurePreserving (Prod.map Ψ (id : ARWStack (Fin d → ℤ) → _))
      (P₀.prod (arwStackMeasure (latticeNeighbors d) lam))
      ((P₀.map Ψ).prod (arwStackMeasure (latticeNeighbors d) lam)) :=
    ⟨(hΨ_meas.prodMap measurable_id).aemeasurable, by rw [hmap_prod]⟩
  refine (hqmp.ae hfix_nat).mono fun p hp x ↦ ?_
  have hmono : infiniteStateMoveOdometer d (sprinkleARWConfig p.1.1 p.1.2) p.2 x ≤
      infiniteMoveOdometer d (Ψ p.1) p.2 x :=
    infiniteStateMoveOdometer_mono (fun z ↦ sprinkleARWConfig_le_initConfig p.1.1 p.1.2 z) p.2 x
  exact lt_of_le_of_lt hmono (hp x)

/-! ### 4. Terminal sleeping configurations and thermodynamic box stabilization -/

/-- Terminal sleeping particle count at site `x` for an infinite-volume `ARWState` configuration `η`
under instruction stack `ω`, given by site-wise mass balance. -/
noncomputable def stateTerminalSleepInd (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) : ℕ :=
  (η x).particleCount +
    (∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (infiniteStateMoveOdometer d η ω y).toNat) -
    (infiniteStateMoveOdometer d η ω x).toNat

/-- Definitional expansion of `stateTerminalSleepInd`. -/
theorem stateTerminalSleepInd_def (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    stateTerminalSleepInd d η ω x =
      (η x).particleCount +
        (∑ y ∈ latticeNeighbors d x,
          stepCount ω.move y x (infiniteStateMoveOdometer d η ω y).toNat) -
        (infiniteStateMoveOdometer d η ω x).toNat := by rfl

/-- On all-active configurations `initConfig η₀`, `stateTerminalSleepInd` agrees with
`terminalSleepInd`. -/
@[simp]
theorem stateTerminalSleepInd_initConfig (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    stateTerminalSleepInd d (initConfig η₀) ω x = terminalSleepInd d η₀ ω x := by
  simp [stateTerminalSleepInd_def, terminalSleepInd_def]

/-- Joint measurability of `stateTerminalSleepInd` on
`((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ)`. -/
@[fun_prop]
theorem measurable_stateTerminalSleepInd (d : ℕ) (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
      stateTerminalSleepInd d q.1 q.2 x) := by
  have hm_eta : Measurable (fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
      (q.1 x).particleCount) :=
    (Measurable.of_discrete (f := ARWState.particleCount)).comp
      ((measurable_pi_apply x).comp measurable_fst)
  have hm_mo (y : Fin d → ℤ) :
      Measurable (fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
        (infiniteStateMoveOdometer d q.1 q.2 y).toNat) :=
    Measurable.of_discrete.comp (measurable_infiniteStateMoveOdometer d y)
  have hm_sc (y : Fin d → ℤ) :
      Measurable (fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
        stepCount q.2.move y x (infiniteStateMoveOdometer d q.1 q.2 y).toNat) := by
    intro s _
    have hpre : (fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
        stepCount q.2.move y x (infiniteStateMoveOdometer d q.1 q.2 y).toNat) ⁻¹' s =
        ⋃ m : ℕ, ((fun q ↦ (infiniteStateMoveOdometer d q.1 q.2 y).toNat) ⁻¹' {m}) ∩
          ((fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
            stepCount q.2.move y x m) ⁻¹' s) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ ↦ hm ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦ (hm_mo y (measurableSet_singleton m)).inter
      (((measurable_stepCount y x m).comp measurable_snd) MeasurableSet.of_discrete)
  have hfun : (fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
      stateTerminalSleepInd d q.1 q.2 x) =
      fun q ↦ (q.1 x).particleCount +
        (∑ y ∈ latticeNeighbors d x,
          stepCount q.2.move y x (infiniteStateMoveOdometer d q.1 q.2 y).toNat) -
        (infiniteStateMoveOdometer d q.1 q.2 x).toNat :=
    funext fun q ↦ stateTerminalSleepInd_def d q.1 q.2 x
  rw [hfun]
  exact (hm_eta.add (Finset.measurable_sum _ fun y _ ↦ hm_sc y)).sub (hm_mo x)

/-- Terminal Boolean sleeping configuration in `{0, s}^{ℤ^d}` (`(Fin d → ℤ) → Bool`) obtained by
stabilizing `η : (Fin d → ℤ) → ARWState` under `ω`. -/
noncomputable def stateTerminalSleepBool (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) : (Fin d → ℤ) → Bool :=
  fun x ↦ decide (stateTerminalSleepInd d η ω x = 1)

/-- Definitional expansion of `stateTerminalSleepBool`. -/
theorem stateTerminalSleepBool_def (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) :
    stateTerminalSleepBool d η ω = fun x ↦ decide (stateTerminalSleepInd d η ω x = 1) := by rfl

/-- Pointwise evaluation of `stateTerminalSleepBool`. -/
@[simp]
theorem stateTerminalSleepBool_apply (d : ℕ) (η : (Fin d → ℤ) → ARWState)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    stateTerminalSleepBool d η ω x = decide (stateTerminalSleepInd d η ω x = 1) := by rfl

/-- Compatibility of `stateTerminalSleepBool` with `terminalSleepInd` on all-active configurations
`initConfig η₀`. -/
theorem stateTerminalSleepBool_initConfig (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    stateTerminalSleepBool d (initConfig η₀) ω x = decide (terminalSleepInd d η₀ ω x = 1) := by
  simp

/-- Joint measurability of `stateTerminalSleepBool` on
`((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ)`. -/
@[fun_prop]
theorem measurable_stateTerminalSleepBool (d : ℕ) :
    Measurable (fun q : ((Fin d → ℤ) → ARWState) × ARWStack (Fin d → ℤ) ↦
      stateTerminalSleepBool d q.1 q.2) :=
  measurable_pi_iff.mpr fun x ↦
    (Measurable.of_discrete (f := fun k : ℕ ↦ decide (k = 1))).comp
      (measurable_stateTerminalSleepInd d x)

private lemma state_toppleOn_mass_balance {V : Type*} [DecidableEq V] {Λ : Finset V}
    {ω : ARWStack V} {η : V → ARWState} {α : List V} (hα : IsLegalSeq Λ ω η α) {x : V}
    (hx : x ∈ Λ) :
    (η x).particleCount + ∑ y ∈ Λ, stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom α y)) =
      (toppleOn Λ ω η α x).particleCount + blockIndex (ω.sleep x) (wordOdom α x) := by
  induction α with
  | nil => simp [restrictConfig_apply, hx]
  | cons w α ih =>
    rcases hα with ⟨hα', hwΛ, hwact⟩
    have hprev := ih hα'
    cases hι : flatInstr (ω.move w) (ω.sleep w) (wordOdom α w) with
    | sleep =>
      have hbi (y : V) : blockIndex (ω.sleep y) (wordOdom (w :: α) y) =
          blockIndex (ω.sleep y) (wordOdom α y) := if h : w = y then
        h ▸ wordOdom_cons_self w α ▸ blockIndex_succ_of_flatInstr_sleep hι else
        by rw [wordOdom_cons_of_ne h]
      simp_rw [hbi]
      rw [toppleOn_cons, restrictConfig_apply, ite_eq_left hx, hι, applyInstr_sleep,
        particleCount_sleepTrans]
      exact hprev
    | move v =>
      have hv := ((flatInstr_eq_move_iff (ω.move w) (ω.sleep w) (wordOdom α w) v).mp hι).2
      have hbw : blockIndex (ω.sleep w) (wordOdom (w :: α) w) =
          blockIndex (ω.sleep w) (wordOdom α w) + 1 :=
        wordOdom_cons_self w α ▸ blockIndex_succ_of_flatInstr_move hι
      have hsum : ∑ y ∈ Λ, stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom (w :: α) y)) =
          (∑ y ∈ Λ, stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom α y))) +
            if v = x then 1 else 0 := by
        rw [Finset.sum_congr rfl fun y _ ↦ (by
          by_cases h : y = w
          · subst h; rw [hbw, stepCount_succ, hv, ite_eq_left rfl]
          · rw [wordOdom_cons_of_ne (Ne.symm h), ite_eq_right h, add_zero] :
            stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom (w :: α) y)) =
              stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom α y)) +
                if y = w then (if v = x then 1 else 0) else 0),
          Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [hwΛ]
      rw [hsum, toppleOn_cons, restrictConfig_apply, ite_eq_left hx, hι, applyInstr_move]
      by_cases hwx : x = w <;> by_cases hvx : v = x
      · subst hwx hvx; rw [hbw, ite_eq_left rfl, moveTrans_self_of_isActive hwact]; omega
      · subst hwx; rw [hbw, ite_eq_right hvx, moveTrans_apply_self (Ne.symm hvx),
          ARWState.particleCount_subActive hwact]
        rcases ARWState.isActive_iff_exists.mp hwact with ⟨n, hn⟩
        simp [hn] at hprev ⊢; omega
      · subst hvx; rw [wordOdom_cons_of_ne (Ne.symm hwx), ite_eq_left rfl,
          moveTrans_apply_target (Ne.symm hwx), ARWState.particleCount_addActive]
        omega
      · rw [wordOdom_cons_of_ne (Ne.symm hwx), ite_eq_right hvx,
          moveTrans_apply_of_ne hwx (Ne.symm hvx)]
        omega

private lemma exists_leastActionMoveOdometer_eq_of_lt_top {d : ℕ} {η : (Fin d → ℤ) → ARWState}
    {ω : ARWStack (Fin d → ℤ)} {x : Fin d → ℤ}
    (hfin : infiniteStateMoveOdometer d η ω x < ⊤) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      leastActionMoveOdometer (latticeBox d N) η ω x = infiniteStateMoveOdometer d η ω x := by
  generalize hUdef : (infiniteStateMoveOdometer d η ω x).toNat = U
  have hU : infiniteStateMoveOdometer d η ω x = (U : ℕ∞) :=
    hUdef ▸ (ENat.natCast_toNat hfin.ne).symm
  cases U with
  | zero =>
    exact ⟨0, fun N _ ↦ le_antisymm
      (le_iSup (fun n ↦ leastActionMoveOdometer (latticeBox d n) η ω x) N)
      (by rw [hU]; exact zero_le)⟩
  | succ u =>
    have hex : ∃ N₀ : ℕ, ((u + 1 : ℕ) : ℕ∞) ≤
        leastActionMoveOdometer (latticeBox d N₀) η ω x := by
      by_contra hno; push Not at hno
      have hle : infiniteStateMoveOdometer d η ω x ≤ (u : ℕ∞) := iSup_le fun N ↦ by
        have hlt := hno N
        cases hv : leastActionMoveOdometer (latticeBox d N) η ω x with
        | top => rw [hv] at hlt; exact absurd hlt (not_lt.mpr le_top)
        | coe m =>
          rw [hv, ENat.natCast_lt_natCast] at hlt
          exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp hlt)
      rw [hU, ENat.natCast_le_natCast] at hle; omega
    rcases hex with ⟨N₀, hN₀⟩
    exact ⟨N₀, fun N hN ↦ le_antisymm
      (le_iSup (fun n ↦ leastActionMoveOdometer (latticeBox d n) η ω x) N)
      (by
        rw [hU]
        exact hN₀.trans (leastActionMoveOdometer_mono (latticeBox_mono hN)
          (restrictConfig_mono (latticeBox_mono hN) le_rfl) ω x))⟩

private lemma stabilizesOn_of_moveOdometer_lt_top {V : Type*} [DecidableEq V] {Λ : Finset V}
    {ω : ARWStack V} {η : V → ARWState}
    (hfin : ∀ x ∈ Λ, leastActionMoveOdometer Λ η ω x < ⊤) :
    StabilizesOn Λ ω η := by
  rw [stabilizesOn_iff_forall_leastActionFlatOdometer_lt_top]
  intro x hx
  let M := (leastActionMoveOdometer Λ η ω x).toNat
  have hM : leastActionMoveOdometer Λ η ω x = (M : ℕ∞) := (ENat.natCast_toNat (hfin x hx).ne).symm
  have hbd : leastActionFlatOdometer Λ η ω x ≤ (blockStart (ω.sleep x) (M + 1) : ℕ∞) :=
    iSup₂_le fun α hα ↦ by
      have hbi : blockIndex (ω.sleep x) (wordOdom α x) ≤ M := ENat.natCast_le_natCast.mp <| by
        rw [← hM]
        exact le_iSup₂ (f := fun β _ ↦ (blockIndex (ω.sleep x) (wordOdom β x) : ℕ∞)) α hα
      exact ENat.natCast_le_natCast.mpr (le_trans
        (Nat.le_of_lt (lt_blockStart_blockIndex_succ (ω.sleep x) (wordOdom α x)))
        ((blockStart_strictMono (ω.sleep x)).monotone (Nat.succ_le_succ hbi)))
  exact lt_of_le_of_lt hbd (ENat.natCast_lt_top _)

/-- **Thermodynamic box-stabilization coupling for `ARWState` configurations**: whenever `ω`
takes nearest-neighbor steps and `(η, ω)` fixates locally, for every finite window `V ⊂ ℤ^d` there
is a radius `N₀` such that for all `N ≥ N₀` the finite-box terminal Boolean configuration on
`latticeBox d N` agrees identically on `V` with `stateTerminalSleepBool d η ω`. -/
theorem exists_box_terminalBoolConfig_eq_of_fixatesLocallyState {d : ℕ}
    {η : (Fin d → ℤ) → ARWState} {ω : ARWStack (Fin d → ℤ)}
    (hadj : ∀ x : Fin d → ℤ, ∀ k : ℕ, ω.move x k ∈ latticeNeighbors d x)
    (hfix : FixatesLocallyState d η ω) (V : Finset (Fin d → ℤ)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      StabilizesOn (latticeBox d N) ω η ∧
        ∀ x : V, ∀ (hx : x.1 ∈ latticeBox d N),
          terminalBoolConfig (latticeBox d N) η ω ⟨x.1, hx⟩ =
            stateTerminalSleepBool d η ω x.1 := by
  choose M_of hM_of using fun z : Fin d → ℤ ↦ exists_leastActionMoveOdometer_eq_of_lt_top (hfix z)
  let Vnb : Finset (Fin d → ℤ) := V ∪ V.biUnion (latticeNeighbors d)
  let R_V : ℕ := V.sup siteInfNorm + 1
  let N₀ : ℕ := max R_V (Vnb.sup M_of)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hstab : StabilizesOn (latticeBox d N) ω η := by
    refine stabilizesOn_of_moveOdometer_lt_top fun z _ ↦ ?_
    exact lt_of_le_of_lt
      (le_iSup (fun n ↦ leastActionMoveOdometer (latticeBox d n) η ω z) N) (hfix z)
  refine ⟨hstab, fun x hxN ↦ ?_⟩
  have hR_V : siteInfNorm x.1 + 1 ≤ N :=
    (Nat.add_le_add_right (Finset.le_sup (f := siteInfNorm) x.2) 1).trans
      ((le_max_left R_V _).trans hN)
  have hnbN : ∀ y ∈ latticeNeighbors d x.1, y ∈ latticeBox d N := fun y hy ↦ by
    rw [mem_latticeBox_iff]
    have hle := siteInfNorm_le_add_one_of_mem_latticeNeighbors hy
    omega
  have hx_eq : leastActionMoveOdometer (latticeBox d N) η ω x.1 =
      infiniteStateMoveOdometer d η ω x.1 :=
    hM_of x.1 N (((Finset.le_sup (f := M_of)
      (Finset.mem_union_left _ x.2)).trans (le_max_right _ _)).trans hN)
  have hy_eq : ∀ y ∈ latticeNeighbors d x.1,
      leastActionMoveOdometer (latticeBox d N) η ω y = infiniteStateMoveOdometer d η ω y :=
    fun y hy ↦ hM_of y N (((Finset.le_sup (f := M_of)
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x.1, x.2, hy⟩))).trans
      (le_max_right _ _)).trans hN)
  rcases hstab with ⟨β, hβ⟩
  have hmb := state_toppleOn_mass_balance hβ.1 hxN
  have hfilt : (latticeBox d N).filter (fun y ↦ x.1 ∈ latticeNeighbors d y) =
      latticeNeighbors d x.1 := by
    ext y; simp only [Finset.mem_filter, latticeNeighbors_symm]
    exact ⟨fun h ↦ h.2, fun hy ↦ ⟨hnbN y (latticeNeighbors_symm.mp hy), hy⟩⟩
  have hsum_filt :
      ∑ y ∈ latticeBox d N, stepCount ω.move y x.1 (blockIndex (ω.sleep y) (wordOdom β y)) =
      ∑ y ∈ latticeNeighbors d x.1,
        stepCount ω.move y x.1 (infiniteStateMoveOdometer d η ω y).toNat := by
    have hsub :
        ∑ y ∈ (latticeBox d N).filter (fun y ↦ x.1 ∈ latticeNeighbors d y),
          stepCount ω.move y x.1 (blockIndex (ω.sleep y) (wordOdom β y)) =
        ∑ y ∈ latticeBox d N,
          stepCount ω.move y x.1 (blockIndex (ω.sleep y) (wordOdom β y)) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun y hyΛ hnot ↦
        stepCount_eq_zero_of_forall_ne ω.move fun k _ heq ↦
          hnot (Finset.mem_filter.mpr ⟨hyΛ, heq ▸ hadj y k⟩)
    rw [← hsub, hfilt]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hmo_y : blockIndex (ω.sleep y) (wordOdom β y) =
        (infiniteStateMoveOdometer d η ω y).toNat := by
      have h1 := (leastActionMoveOdometer_eq_of_isStabilizingSeq hβ y).symm.trans (hy_eq y hy)
      simpa using congrArg ENat.toNat h1
    rw [hmo_y]
  have hmo_x : blockIndex (ω.sleep x.1) (wordOdom β x.1) =
      (infiniteStateMoveOdometer d η ω x.1).toNat := by
    have h1 := (leastActionMoveOdometer_eq_of_isStabilizingSeq hβ x.1).symm.trans hx_eq
    simpa using congrArg ENat.toNat h1
  have hpc_eq : (toppleOn (latticeBox d N) ω η β x.1).particleCount =
      stateTerminalSleepInd d η ω x.1 := by
    rw [stateTerminalSleepInd_def]; omega
  have hsc_eq : (terminalStateConfig (latticeBox d N) η ω x.1).sleepCount =
      stateTerminalSleepInd d η ω x.1 := by
    rw [terminalStateConfig_eq_of_isStabilizingSeq hβ, ← hpc_eq]
    have hna : ¬ (toppleOn (latticeBox d N) ω η β x.1).IsActive := hβ.2 x.1 hxN
    cases hs : toppleOn (latticeBox d N) ω η β x.1 with
    | zero => simp
    | sleepy => simp
    | active n => exact (hna (hs ▸ ARWState.isActive_active_prop n)).elim
  simp [terminalBoolConfig_apply, stateTerminalSleepBool_apply, hsc_eq]

/-- Almost-sure thermodynamic box stabilization for subcritical Poisson sprinkling: for `d ≥ 1`,
`lam > 0`, `IsErgodicARWStateLawOfDensity d ν₀ ζ₀`, `0 ≤ t < arwCriticalDensity d lam - ζ₀`, and
any finite window `V ⊂ ℤ^d`, almost surely there exists `N₀` beyond which `terminalBoolConfig` on
`latticeBox d N` agrees identically on `V` with `stateTerminalSleepBool`. -/
theorem ae_eventually_box_terminalBoolConfig_poissonSprinkle (d : ℕ) [NeZero d] {lam : ℝ}
    (hlam : 0 < lam) {ν₀ : Measure ((Fin d → ℤ) → ARWState)} {ζ₀ t : ℝ}
    (hν₀ : IsErgodicARWStateLawOfDensity d ν₀ ζ₀)
    (ht₀ : 0 ≤ t) (ht : t < arwCriticalDensity d lam - ζ₀) (V : Finset (Fin d → ℤ)) :
    ∀ᵐ p ∂(ν₀.prod (poissonSprinkleFieldLaw d t)).prod
        (arwStackMeasure (latticeNeighbors d) lam),
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        StabilizesOn (latticeBox d N) p.2 (sprinkleARWConfig p.1.1 p.1.2) ∧
          ∀ x : V, ∀ (hx : x.1 ∈ latticeBox d N),
            terminalBoolConfig (latticeBox d N) (sprinkleARWConfig p.1.1 p.1.2) p.2 ⟨x.1, hx⟩ =
              stateTerminalSleepBool d (sprinkleARWConfig p.1.1 p.1.2) p.2 x.1 := by
  have _ := hν₀.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have hadj_prod : ∀ᵐ p ∂(ν₀.prod (poissonSprinkleFieldLaw d t)).prod
      (arwStackMeasure (latticeNeighbors d) lam),
      ∀ x : Fin d → ℤ, ∀ k : ℕ, p.2.move x k ∈ latticeNeighbors d x :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd)
      (ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam)
  filter_upwards [hadj_prod, ae_fixatesLocallyState_poissonSprinkle d hlam hν₀ ht₀ ht] with
    p hp_adj hp_fix
  exact exists_box_terminalBoolConfig_eq_of_fixatesLocallyState hp_adj hp_fix V

/-- Law `μ_t` on `(Fin d → ℤ) → Bool` of the ARW stabilization `Stab(η₀ + ξ_t)` at sleep rate
`lam`, where `η₀ ~ ν₀` and `ξ_t ~ poissonSprinkleFieldLaw d t` are independent of the instruction
stack. -/
noncomputable def subcriticalSprinkledLaw (d : ℕ) (lam : ℝ)
    (ν₀ : Measure ((Fin d → ℤ) → ARWState)) (t : ℝ) : Measure ((Fin d → ℤ) → Bool) :=
  ((ν₀.prod (poissonSprinkleFieldLaw d t)).prod
    (arwStackMeasure (latticeNeighbors d) lam)).map
    (fun p ↦ stateTerminalSleepBool d (sprinkleARWConfig p.1.1 p.1.2) p.2)

/-- Definitional expansion of `subcriticalSprinkledLaw`. -/
theorem subcriticalSprinkledLaw_def (d : ℕ) (lam : ℝ)
    (ν₀ : Measure ((Fin d → ℤ) → ARWState)) (t : ℝ) :
    subcriticalSprinkledLaw d lam ν₀ t =
      ((ν₀.prod (poissonSprinkleFieldLaw d t)).prod
        (arwStackMeasure (latticeNeighbors d) lam)).map
        (fun p ↦ stateTerminalSleepBool d (sprinkleARWConfig p.1.1 p.1.2) p.2) := by rfl

/-- In dimension `d ≥ 1`, `subcriticalSprinkledLaw d lam ν₀ t` is a probability measure whenever
`ν₀` is a probability measure. -/
instance instIsProbabilityMeasureSubcriticalSprinkledLaw (d : ℕ) [NeZero d] (lam : ℝ)
    (ν₀ : Measure ((Fin d → ℤ) → ARWState)) [IsProbabilityMeasure ν₀] (t : ℝ) :
    IsProbabilityMeasure (subcriticalSprinkledLaw d lam ν₀ t) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  rw [subcriticalSprinkledLaw_def]
  exact isProbabilityMeasure_map_of_measurable' _
    ((measurable_stateTerminalSleepBool d).comp
      (((measurable_sprinkleARWConfig d).comp measurable_fst).prodMk measurable_snd))

/-- Explicit theorem form of `instIsProbabilityMeasureSubcriticalSprinkledLaw`. -/
theorem isProbabilityMeasure_subcriticalSprinkledLaw (d : ℕ) [NeZero d] (lam : ℝ)
    (ν₀ : Measure ((Fin d → ℤ) → ARWState)) [IsProbabilityMeasure ν₀] (t : ℝ) :
    IsProbabilityMeasure (subcriticalSprinkledLaw d lam ν₀ t) := inferInstance

/-! ### 5. Universal limit of subcritical measures -/

/-- Predicate stating that `μ` is a probability measure on `{0, s}^{ℤ^d}` (`(Fin d → ℤ) → Bool`),
supported almost surely on configurations of asymptotic site density `arwCriticalDensity d lam`,
which is the cylinderwise `t ↑ ζ_c - ζ₀` limit of `subcriticalSprinkledLaw d lam ν₀ t` for every
stationary ergodic initial `ARWState` law `ν₀` of subcritical density `ζ₀ < ζ_c`. -/
def IsSubcriticalUniversalLimit (d : ℕ) (lam : ℝ)
    (μ : Measure ((Fin d → ℤ) → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ᵐ η ∂μ, HasAsymptoticSiteDensity d η (arwCriticalDensity d lam)) ∧
    ∀ (ν₀ : Measure ((Fin d → ℤ) → ARWState)) (ζ₀ : ℝ),
      IsErgodicARWStateLawOfDensity d ν₀ ζ₀ →
      ζ₀ < arwCriticalDensity d lam →
      ∀ (V : Finset (Fin d → ℤ)) (ξ : V → Bool),
        Tendsto (fun t : ℝ ↦ (configMarginal (subcriticalSprinkledLaw d lam ν₀ t) V).real {ξ})
          (nhdsWithin (arwCriticalDensity d lam - ζ₀)
            (Set.Iio (arwCriticalDensity d lam - ζ₀)))
          (𝓝 ((configMarginal μ V).real {ξ}))

/-- Definitional expansion of `IsSubcriticalUniversalLimit`. -/
theorem isSubcriticalUniversalLimit_def (d : ℕ) (lam : ℝ)
    (μ : Measure ((Fin d → ℤ) → Bool)) :
    IsSubcriticalUniversalLimit d lam μ =
      (IsProbabilityMeasure μ ∧
        (∀ᵐ η ∂μ, HasAsymptoticSiteDensity d η (arwCriticalDensity d lam)) ∧
        ∀ (ν₀ : Measure ((Fin d → ℤ) → ARWState)) (ζ₀ : ℝ),
          IsErgodicARWStateLawOfDensity d ν₀ ζ₀ →
          ζ₀ < arwCriticalDensity d lam →
          ∀ (V : Finset (Fin d → ℤ)) (ξ : V → Bool),
            Tendsto (fun t : ℝ ↦
                (configMarginal (subcriticalSprinkledLaw d lam ν₀ t) V).real {ξ})
              (nhdsWithin (arwCriticalDensity d lam - ζ₀)
                (Set.Iio (arwCriticalDensity d lam - ζ₀)))
              (𝓝 ((configMarginal μ V).real {ξ}))) := by rfl

private lemma measure_eq_of_forall_singleton_finite' {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {μ ν : Measure X} (h : ∀ x : X, μ {x} = ν {x}) : μ = ν := by
  ext S _; have hS : S = ⋃ x ∈ S.toFinite.toFinset, ({x} : Set X) := by ext x; simp
  rw [hS,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete),
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  exact Finset.sum_congr rfl fun x _ ↦ h x

/-- **Uniqueness of the universal subcritical limit measure**: in
dimension `d ≥ 1` at positive sleep rate `lam > 0`, at most one measure `μ` can satisfy
`IsSubcriticalUniversalLimit d lam μ`. -/
theorem IsSubcriticalUniversalLimit.unique {d : ℕ} [NeZero d] {lam : ℝ} (hlam : 0 < lam)
    {μ₁ μ₂ : Measure ((Fin d → ℤ) → Bool)}
    (h₁ : IsSubcriticalUniversalLimit d lam μ₁) (h₂ : IsSubcriticalUniversalLimit d lam μ₂) :
    μ₁ = μ₂ := by
  have _ : IsProbabilityMeasure μ₁ := h₁.1
  have _ : IsProbabilityMeasure μ₂ := h₂.1
  have hc_pos : 0 < arwCriticalDensity d lam :=
    (rolla_sidoravicius_zindy_criticalDensity_bounds d hlam).1
  let ν₀ : Measure ((Fin d → ℤ) → ARWState) := Measure.dirac (fun _ ↦ ARWState.zero)
  have hν₀ : IsErgodicARWStateLawOfDensity d ν₀ 0 := isErgodicARWStateLawOfDensity_zero d
  let P : ∀ V : Finset (Fin d → ℤ), Measure (∀ _ : V, Bool) := fun V ↦ configMarginal μ₁ V
  have hP_lim₁ : IsProjectiveLimit (α := fun _ : Fin d → ℤ ↦ Bool) μ₁ P :=
    fun V ↦ (configMarginal_def μ₁ V).symm
  have hP_lim₂ : IsProjectiveLimit (α := fun _ : Fin d → ℤ ↦ Bool) μ₂ P := by
    intro V; rw [← configMarginal_def]
    refine measure_eq_of_forall_singleton_finite' fun ξ ↦ ?_
    have hreal := tendsto_nhds_unique
      (h₂.2.2 ν₀ 0 hν₀ hc_pos V ξ) (h₁.2.2 ν₀ 0 hν₀ hc_pos V ξ)
    change configMarginal μ₂ V {ξ} = configMarginal μ₁ V {ξ}
    rw [← ENNReal.ofReal_toReal (measure_ne_top (configMarginal μ₂ V) {ξ}),
      ← ENNReal.ofReal_toReal (measure_ne_top (configMarginal μ₁ V) {ξ})]
    exact congrArg ENNReal.ofReal hreal
  exact hP_lim₁.unique hP_lim₂

/-- **Universal limit of subcritical measures** (`\label{c.subcritical}`, lines 368–376): existence
of a limiting probability measure `μ` on `{0, s}^{ℤ^d}` of asymptotic density `ζ_c` to which the
sprinkled stabilization laws `μ_t` converge as `t ↑ ζ_c - ζ₀`, independently of `ν₀`. -/
def UniversalSubcriticalLimitProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ μ : Measure ((Fin d → ℤ) → Bool), IsSubcriticalUniversalLimit d lam μ

/-- Definitional expansion of `UniversalSubcriticalLimitProp`. -/
theorem universalSubcriticalLimitProp_def (d : ℕ) (lam : ℝ) :
    UniversalSubcriticalLimitProp d lam =
      ∃ μ : Measure ((Fin d → ℤ) → Bool), IsSubcriticalUniversalLimit d lam μ := by rfl

/-- Logical characterization of `UniversalSubcriticalLimitProp`. -/
@[simp]
theorem universalSubcriticalLimitProp_iff (d : ℕ) (lam : ℝ) :
    UniversalSubcriticalLimitProp d lam ↔
      ∃ μ : Measure ((Fin d → ℤ) → Bool), IsSubcriticalUniversalLimit d lam μ := by exact Iff.rfl

/-- For `d ≥ 1` and `lam > 0`, `UniversalSubcriticalLimitProp d lam` is equivalent to unique
existence of `μ` satisfying `IsSubcriticalUniversalLimit d lam μ`. -/
theorem existsUnique_subcriticalUniversalLimit_iff (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    UniversalSubcriticalLimitProp d lam ↔
      ∃! μ : Measure ((Fin d → ℤ) → Bool), IsSubcriticalUniversalLimit d lam μ :=
  ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ, hμ, fun _ hμ' ↦ hμ'.unique hlam hμ⟩, fun ⟨μ, hμ, _⟩ ↦ ⟨μ, hμ⟩⟩

/-- **Joint intended-domain non-vacuity witness** on `ℤ^2` at sleep rate `lam = 1`: starting from
the empty configuration law `ν₀ = δ_0` (`ζ₀ = 0`) with Poisson sprinkling at rate
`t = arwCriticalDensity 2 1 / 2`, all hypotheses of `ae_fixatesLocallyState_poissonSprinkle` hold
jointly, yielding almost-sure local fixation, finite-box thermodynamic coupling on `{0}`, and a
genuine probability law `subcriticalSprinkledLaw 2 1 ν₀ t`. -/
theorem exists_d2_stationaryErgodic_witness :
    let ν₀ : Measure ((Fin 2 → ℤ) → ARWState) := Measure.dirac (fun _ ↦ ARWState.zero)
    let t : ℝ := arwCriticalDensity 2 1 / 2
    IsErgodicARWStateLawOfDensity 2 ν₀ 0 ∧
      0 < arwCriticalDensity 2 1 ∧
      0 ≤ t ∧ t < arwCriticalDensity 2 1 - 0 ∧
      IsProbabilityMeasure (subcriticalSprinkledLaw 2 1 ν₀ t) ∧
      (∀ᵐ p ∂(ν₀.prod (poissonSprinkleFieldLaw 2 t)).prod
          (arwStackMeasure (latticeNeighbors 2) 1),
        FixatesLocallyState 2 (sprinkleARWConfig p.1.1 p.1.2) p.2) ∧
      (∀ᵐ p ∂(ν₀.prod (poissonSprinkleFieldLaw 2 t)).prod
          (arwStackMeasure (latticeNeighbors 2) 1),
        ∃ N₀ : ℕ, ∀ N ≥ N₀,
          StabilizesOn (latticeBox 2 N) p.2 (sprinkleARWConfig p.1.1 p.1.2) ∧
            ∀ x : ({(0 : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)),
              ∀ (hx : x.1 ∈ latticeBox 2 N),
                terminalBoolConfig (latticeBox 2 N) (sprinkleARWConfig p.1.1 p.1.2) p.2
                    ⟨x.1, hx⟩ =
                  stateTerminalSleepBool 2 (sprinkleARWConfig p.1.1 p.1.2) p.2 x.1) := by
  have hν₀ : IsErgodicARWStateLawOfDensity 2
      (Measure.dirac (fun _ : Fin 2 → ℤ ↦ ARWState.zero)) 0 :=
    isErgodicARWStateLawOfDensity_zero 2
  have hc_pos : 0 < arwCriticalDensity 2 1 :=
    (rolla_sidoravicius_zindy_criticalDensity_bounds 2 one_pos).1
  have ht₀ : 0 ≤ arwCriticalDensity 2 1 / 2 := (half_pos hc_pos).le
  have ht_lt : arwCriticalDensity 2 1 / 2 < arwCriticalDensity 2 1 - 0 := by linarith
  have _ : IsProbabilityMeasure (Measure.dirac (fun _ : Fin 2 → ℤ ↦ ARWState.zero)) :=
    hν₀.1.isProbabilityMeasure
  exact ⟨hν₀, hc_pos, ht₀, ht_lt,
    isProbabilityMeasure_subcriticalSprinkledLaw 2 1 _ (arwCriticalDensity 2 1 / 2),
    ae_fixatesLocallyState_poissonSprinkle 2 one_pos hν₀ ht₀ ht_lt,
    ae_eventually_box_terminalBoolConfig_poissonSprinkle 2 one_pos hν₀ ht₀ ht_lt {0}⟩

end Papers.arxiv_2306_01698
