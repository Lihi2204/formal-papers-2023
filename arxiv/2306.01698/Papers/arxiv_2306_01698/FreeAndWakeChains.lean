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

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.ConservativeStabilization
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.FlatInstructionStream
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.ThresholdSharpness
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.UniformOn

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Free and Wake Markov Chains for Activated Random Walk

Formalization of Sections 6–7 of Lionel Levine &
Vittoria Silvestri, *Universality Conjectures for Activated Random Walk* (`arXiv:2306.01698v1`,
`universality-conjectures-ARW_arxiv_v1.tex`) on canonical carriers under standard Lean axioms.

## Main declarations
- **Section 6**: `freeConfigCount`, `boolToFreeARW`, `freeAddActive`,
  `freeTerminalBool`, `FreeChainSample`, `freeChainSampleMeasure`, `freeChainTrajectory`,
  `ae_freeChainTrajectory_count_eq`, `freeStepWalkCount`, `ae_freeStepWalkCount_card_eq_top`,
  `freeStepWalkExceeds`, `freeThresholdTime`, `ae_freeThresholdTime_le_card`, `torusFreeChainLaw`,
  `torusFreeChainLaw_eq_average_torusSleepLaw`, `IsSuperlinear`, `FreeThresholdConcentrationProp`,
  `freeThresholdConcentrationProp_iff_add_two`, `FreeSlowFastTransitionProp`.
- **Section 7**: `FixedCountConfig`, `wakeOperator`, `wakeMatrix`,
  `wakeMatrix_entry_pos`, `isStochasticMatrix_wakeMatrix`, `isPrimitive_wakeMatrix`,
  `existsUnique_stationary_wakeMatrix`, `wakeStationaryVec`, `isProbDist_wakeStationaryVec`,
  `isStationaryMeasure_wakeStationaryVec`, `wakeStationaryLaw`,
  `wakeStationaryLaw_eq_mixture_torusSleepLaw`, `FreeWakeTvEquivalenceProp`,
  `DenseStabilizedIndistinguishableProp`, `freeWakeTvEquivalence_of_denseIndistinguishable`,
  `stateMixingTime`, `WakeSlowFastMixingProp`, `wakeFastMixing_of_denseIndistinguishable`,
  `wakeMatrix_mixingTime_eq_one_of_denseIndistinguishable`, `exists_nontrivial_freeAndWake_witness`.

## Source correspondence & errata
- **Section 6 (`\label{s:freechain}`, lines 534–564)**: free chain dynamics, `|φ_k| = |φ_0| + k`,
  walk counts `U_k`, `τ_f(V)`, Abelian mixture, `\label{q.slowfast}`.
- **Section 7 (`\label{s:wakechain}`, lines 566–607)**: wake operator, primitivity/stationarity of
  `wakeMatrix`, `\label{c.dense} → \label{c.freewake}`, and `\label{c.dense} → t_mix = 1`.
- **Source discrepancies**: None.
-/

public section

namespace Papers.arxiv_2306_01698

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped BigOperators Matrix ENNReal

private lemma measure_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (μ : ι → Measure Ω) (t : Set Ω) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma isProbabilityMeasure_ofReal_sum {E K : Type*} [MeasurableSpace E] [Fintype K]
    (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hws : ∑ k, w k = 1) (ρ : K → Measure E)
    [∀ k, IsProbabilityMeasure (ρ k)] :
    IsProbabilityMeasure (∑ k : K, ENNReal.ofReal (w k) • ρ k) := ⟨by
  simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw k, hws, ENNReal.ofReal_one]⟩

private lemma measureReal_ofReal_sum {E K : Type*} [MeasurableSpace E] [Fintype K]
    (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (ρ : K → Measure E) [∀ k, IsFiniteMeasure (ρ k)]
    (B : Set E) : (∑ k : K, ENNReal.ofReal (w k) • ρ k).real B = ∑ k : K, w k * (ρ k).real B := by
  simp only [Measure.real_def, measure_finset_sum_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw k)]

private lemma isProbabilityMeasure_uniformOn_univ (V : Type*) [Finite V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set V)) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-! ### 1. Finite-graph configurations and single-step free ARW operators -/

section FreeBasics

/-- Number of sleeping particles (`true` sites) in a Boolean configuration `φ : V → Bool`. -/
@[expose] def freeConfigCount {V : Type*} [Fintype V] (φ : V → Bool) : ℕ :=
  (Finset.univ.filter fun x : V ↦ φ x = true).card
/-- Definitional expansion of `freeConfigCount`. -/
theorem freeConfigCount_def {V : Type*} [Fintype V] (φ : V → Bool) :
    freeConfigCount φ = (Finset.univ.filter fun x : V ↦ φ x = true).card := rfl
/-- The all-empty Boolean configuration has `freeConfigCount = 0`. -/
@[simp] theorem freeConfigCount_false {V : Type*} [Fintype V] :
    freeConfigCount (fun _ : V ↦ false) = 0 := by simp [freeConfigCount_def]
/-- The all-sleeping Boolean configuration has `freeConfigCount = Fintype.card V`. -/
@[simp] theorem freeConfigCount_true {V : Type*} [Fintype V] :
    freeConfigCount (fun _ : V ↦ true) = Fintype.card V := by simp [freeConfigCount_def]
/-- `freeConfigCount φ` is bounded above by `Fintype.card V`. -/
theorem freeConfigCount_le_card {V : Type*} [Fintype V] (φ : V → Bool) :
    freeConfigCount φ ≤ Fintype.card V :=
  freeConfigCount_def φ ▸ (Finset.card_filter_le _ _).trans_eq Finset.card_univ
/-- Embed a Boolean sleeping configuration `φ : V → Bool` into `V → ARWState`. -/
@[expose] def boolToFreeARW {V : Type*} (φ : V → Bool) : V → ARWState :=
  fun x ↦ if φ x then .sleepy else .zero
/-- Pointwise evaluation of `boolToFreeARW`. -/
@[simp] theorem boolToFreeARW_apply {V : Type*} (φ : V → Bool) (x : V) :
    boolToFreeARW φ x = if φ x then .sleepy else .zero := rfl
/-- `boolToFreeARW φ` coincides with `boolToARWConfig Finset.univ` on the lifted configuration. -/
theorem boolToFreeARW_eq_boolToARWConfig {V : Type*} [Fintype V] [DecidableEq V] (φ : V → Bool) :
    boolToFreeARW φ = boolToARWConfig Finset.univ (fun x ↦ φ x.1) := by
  ext x; simp [boolToARWConfig_apply]
private lemma sum_particleCount_boolToFreeARW {V : Type*} [Fintype V] (φ : V → Bool) :
    ∑ x : V, (boolToFreeARW φ x).particleCount = freeConfigCount φ := by
  rw [freeConfigCount_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by cases h : φ x <;> simp [h]
/-- Add one active particle at site `v` to `boolToFreeARW φ`. -/
@[expose] def freeAddActive {V : Type*} [DecidableEq V] (v : V) (φ : V → Bool) : V → ARWState :=
  Function.update (boolToFreeARW φ) v ((boolToFreeARW φ v).addActive)
/-- Pointwise evaluation of `freeAddActive`. -/
@[simp] theorem freeAddActive_apply {V : Type*} [DecidableEq V] (v : V) (φ : V → Bool) (x : V) :
    freeAddActive v φ x =
      Function.update (boolToFreeARW φ) v ((boolToFreeARW φ v).addActive) x := rfl
/-- `freeAddActive` coincides with `wiredAddActive Finset.univ` on the lifted configuration. -/
theorem freeAddActive_eq_wiredAddActive {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (φ : V → Bool) : freeAddActive v φ = wiredAddActive Finset.univ v (fun x ↦ φ x.1) := by
  ext x; simp [freeAddActive_apply, wiredAddActive_apply, boolToFreeARW_eq_boolToARWConfig]
private lemma sum_particleCount_freeAddActive {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (φ : V → Bool) :
    ∑ x : V, (freeAddActive v φ x).particleCount = freeConfigCount φ + 1 := by
  rw [← sum_particleCount_boolToFreeARW φ, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ (fun x ↦ (boolToFreeARW φ x).particleCount)
      (Finset.mem_univ v), Finset.sum_congr rfl fun x hx ↦ by
      rw [freeAddActive_apply, Function.update_of_ne (Finset.mem_erase.mp hx).1],
    freeAddActive_apply, Function.update_self, ARWState.particleCount_addActive]; omega
/-- Terminal Boolean sleeping configuration on `V` from initial `η₀` under stack `ω`. -/
@[expose] noncomputable def freeTerminalBool {V : Type*} [Fintype V] [DecidableEq V]
    (η₀ : V → ARWState) (ω : ARWStack V) : V → Bool :=
  fun x ↦ terminalBoolConfig Finset.univ η₀ ω ⟨x, Finset.mem_univ x⟩
/-- Pointwise evaluation of `freeTerminalBool`. -/
@[simp] theorem freeTerminalBool_apply {V : Type*} [Fintype V] [DecidableEq V]
    (η₀ : V → ARWState) (ω : ARWStack V) (x : V) :
    freeTerminalBool η₀ ω x = terminalBoolConfig Finset.univ η₀ ω ⟨x, Finset.mem_univ x⟩ := rfl
/-- Measurability of `freeTerminalBool η₀` on `ARWStack V`. -/
@[fun_prop] theorem measurable_freeTerminalBool {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (η₀ : V → ARWState) :
    Measurable (freeTerminalBool η₀) :=
  measurable_pi_iff.mpr fun x ↦ (measurable_pi_apply (X := fun _ : (Finset.univ : Finset V) ↦ Bool)
    ⟨x, Finset.mem_univ x⟩).comp (measurable_terminalBoolConfig Finset.univ η₀)
private lemma freeTerminalBool_initConfig_eq_decide_sleepField {V : Type*} [Fintype V]
    [DecidableEq V] (η : V → ℕ) (ω : ARWStack V) (x : V) :
    freeTerminalBool (initConfig η) ω x = decide (sleepField Finset.univ η ω x = 1) := by
  rw [freeTerminalBool_apply, terminalBoolConfig_apply, sleepField_def,
    terminalStateConfig_initConfig]
private lemma freeConfigCount_freeTerminalBool_of_stabilizesOn {V : Type*} [Fintype V]
    [DecidableEq V] {η₀ : V → ARWState} {ω : ARWStack V} (hstab : StabilizesOn Finset.univ ω η₀) :
    freeConfigCount (freeTerminalBool η₀ ω) = ∑ x : V, (η₀ x).particleCount := by
  rcases (stabilizesOn_iff Finset.univ ω η₀).mp hstab with ⟨_, hβ⟩
  rw [← sum_particleCount_boolToFreeARW, show boolToFreeARW (freeTerminalBool η₀ ω) =
    terminalStateConfig Finset.univ η₀ ω from by
    rw [boolToFreeARW_eq_boolToARWConfig]; exact boolToARWConfig_terminalBoolConfig hstab,
    terminalStateConfig_eq_of_isStabilizingSeq hβ]
  exact sum_particleCount_toppleOn_univ hβ.1

end FreeBasics

/-! ### 2. Coupled free Markov chain trajectory, walk counts, and threshold time -/

section FreeTrajectory

/-- Sample space for the free ARW Markov chain on `V`: `(ℕ → V) × (ℕ → ARWStack V)`. -/
abbrev FreeChainSample (V : Type*) : Type _ := (ℕ → V) × (ℕ → ARWStack V)
/-- Product probability law on `FreeChainSample V` with uniform vertices and i.i.d. stacks. -/
@[expose] noncomputable def freeChainSampleMeasure (V : Type*) [MeasurableSpace V]
    (adj : V → Finset V) (lam : ℝ) : Measure (FreeChainSample V) :=
  (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set V)).prod
    (Measure.infinitePi fun _ : ℕ ↦ arwStackMeasure adj lam)
/-- Definitional expansion of `freeChainSampleMeasure`. -/
theorem freeChainSampleMeasure_def (V : Type*) [MeasurableSpace V]
    (adj : V → Finset V) (lam : ℝ) :
    freeChainSampleMeasure V adj lam =
      (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set V)).prod
        (Measure.infinitePi fun _ : ℕ ↦ arwStackMeasure adj lam) := rfl
/-- `freeChainSampleMeasure V adj lam` is a probability measure under nonempty adjacency. -/
theorem isProbabilityMeasure_freeChainSampleMeasure (V : Type*) [Finite V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (lam : ℝ) :
    IsProbabilityMeasure (freeChainSampleMeasure V adj lam) := by
  have _ := isProbabilityMeasure_uniformOn_univ V
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  unfold freeChainSampleMeasure; infer_instance
/-- Coupled trajectory `(φ_k)_{k ≥ 0}` of the free ARW Markov chain on `V` starting from `φ₀`. -/
@[expose] noncomputable def freeChainTrajectory {V : Type*} [Fintype V] [DecidableEq V]
    (φ₀ : V → Bool) (s : FreeChainSample V) : ℕ → (V → Bool)
  | 0 => φ₀
  | k + 1 => freeTerminalBool (freeAddActive (s.1 k) (freeChainTrajectory φ₀ s k)) (s.2 k)
/-- Initial state of `freeChainTrajectory`. -/
@[simp] theorem freeChainTrajectory_zero {V : Type*} [Fintype V] [DecidableEq V]
    (φ₀ : V → Bool) (s : FreeChainSample V) : freeChainTrajectory φ₀ s 0 = φ₀ := rfl
/-- One-step recurrence of `freeChainTrajectory`. -/
@[simp] theorem freeChainTrajectory_succ {V : Type*} [Fintype V] [DecidableEq V]
    (φ₀ : V → Bool) (s : FreeChainSample V) (k : ℕ) : freeChainTrajectory φ₀ s (k + 1) =
      freeTerminalBool (freeAddActive (s.1 k) (freeChainTrajectory φ₀ s k)) (s.2 k) := rfl

private lemma measurable_uncurry_discrete {A B Ω α : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace Ω] [MeasurableSpace α] (g : A × B → Ω → α) (hg : ∀ p, Measurable (g p)) :
    Measurable (fun q : (A × B) × Ω ↦ g q.1 q.2) := fun U hU ↦ by
  rw [show (fun q : (A × B) × Ω ↦ g q.1 q.2) ⁻¹' U = ⋃ p : A × B,
      ((Prod.fst ⁻¹' {p}) ∩ ((fun q : (A × B) × Ω ↦ g p q.2) ⁻¹' U)) by ext q; simp]
  exact MeasurableSet.iUnion fun p ↦
    (measurable_fst (measurableSet_singleton p)).inter ((hg p).comp measurable_snd hU)
private lemma measurable_freeStep {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] : Measurable (fun q : ((V → Bool) × V) × ARWStack V ↦
      freeTerminalBool (freeAddActive q.1.2 q.1.1) q.2) :=
  measurable_uncurry_discrete (fun p ω ↦ freeTerminalBool (freeAddActive p.2 p.1) ω)
    fun _ ↦ measurable_freeTerminalBool _
/-- At every step `k`, `freeChainTrajectory φ₀ · k` is measurable on `FreeChainSample V`. -/
@[fun_prop] theorem measurable_freeChainTrajectory {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (φ₀ : V → Bool) (k : ℕ) :
    Measurable (fun s : FreeChainSample V ↦ freeChainTrajectory φ₀ s k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact measurable_freeStep.comp ((ih.prodMk
      ((measurable_pi_apply k).comp measurable_fst)).prodMk
      ((measurable_pi_apply k).comp measurable_snd))
private lemma ae_stabilizesOn_freeChainStep {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) (k : ℕ) : ∀ᵐ s ∂freeChainSampleMeasure V adj lam, ∀ φ : V → Bool, ∀ v : V,
      freeConfigCount φ + 1 ≤ Fintype.card V →
        StabilizesOn Finset.univ (s.2 k) (freeAddActive v φ) := by
  have _ := isProbabilityMeasure_uniformOn_univ V
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have hmp : MeasurePreserving (fun s : FreeChainSample V ↦ s.2 k)
      (freeChainSampleMeasure V adj lam) (arwStackMeasure adj lam) :=
    ⟨(measurable_pi_apply k).comp measurable_snd, by
      change (freeChainSampleMeasure V adj lam).map ((fun f : ℕ → ARWStack V ↦ f k) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply k) measurable_snd, freeChainSampleMeasure,
        Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  refine ae_all_iff.mpr fun φ ↦ ae_all_iff.mpr fun v ↦ ae_iff.mpr ?_
  by_cases hle : freeConfigCount φ + 1 ≤ Fintype.card V
  · simpa [hle] using ae_iff.mp (hmp.quasiMeasurePreserving.ae (ae_stabilizesOn_univ_of_sum_le_card
      hadj hconn hlam ((sum_particleCount_freeAddActive v φ).symm ▸ hle)))
  · simp [hle]
/-- **Free-chain particle conservation and stabilization** (Section 6, lines 540–541): whenever
`freeConfigCount φ₀ + k ≤ Fintype.card V`, almost surely `|φ_k| = |φ₀| + k` and every step
`j < k` stabilizes on `Finset.univ`. -/
theorem ae_freeChainTrajectory_count_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) (φ₀ : V → Bool) (k : ℕ) (hk : freeConfigCount φ₀ + k ≤ Fintype.card V) :
    ∀ᵐ s ∂freeChainSampleMeasure V adj lam,
      freeConfigCount (freeChainTrajectory φ₀ s k) = freeConfigCount φ₀ + k ∧
        ∀ j < k, StabilizesOn Finset.univ (s.2 j)
          (freeAddActive (s.1 j) (freeChainTrajectory φ₀ s j)) := by
  induction k with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ ⟨rfl, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ k ih =>
    filter_upwards [ih (by omega), ae_stabilizesOn_freeChainStep hadj hconn hlam k] with s hs hstep
    have hstab_k := hstep (freeChainTrajectory φ₀ s k) (s.1 k) (by omega)
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [freeChainTrajectory_succ, freeConfigCount_freeTerminalBool_of_stabilizesOn hstab_k,
        sum_particleCount_freeAddActive, hs.1, add_assoc]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exacts [hs.2 j hlt, hstab_k]
/-- Total random walk steps `U_k` needed to stabilize `φ_k + δ_{v_{k+1}}` from `φ₀ = 0`. -/
@[expose] noncomputable def freeStepWalkCount {V : Type*} [Fintype V] [DecidableEq V]
    (s : FreeChainSample V) (k : ℕ) : ℕ∞ :=
  ∑ x : V, leastActionMoveOdometer Finset.univ
    (freeAddActive (s.1 k) (freeChainTrajectory (fun _ ↦ false) s k)) (s.2 k) x
/-- Definitional expansion of `freeStepWalkCount`. -/
theorem freeStepWalkCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (s : FreeChainSample V) (k : ℕ) : freeStepWalkCount s k = ∑ x : V, leastActionMoveOdometer
      Finset.univ (freeAddActive (s.1 k) (freeChainTrajectory (fun _ ↦ false) s k)) (s.2 k) x := rfl
/-- At every step `k`, `freeStepWalkCount · k` is measurable on `FreeChainSample V`. -/
@[fun_prop] theorem measurable_freeStepWalkCount {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (k : ℕ) :
    Measurable (fun s : FreeChainSample V ↦ freeStepWalkCount s k) :=
  Finset.measurable_sum Finset.univ fun x _ ↦ (measurable_uncurry_discrete
      (fun p ω ↦ leastActionMoveOdometer Finset.univ (freeAddActive p.2 p.1) ω x)
      fun _ ↦ measurable_leastActionMoveOdometer Finset.univ _ x).comp
    (((measurable_freeChainTrajectory (fun _ ↦ false) k).prodMk
      ((measurable_pi_apply k).comp measurable_fst)).prodMk
      ((measurable_pi_apply k).comp measurable_snd))
/-- At `k = Fintype.card V`, adding one more active particle exceeds `#V`, so almost surely
`freeStepWalkCount s (Fintype.card V) = ⊤`. -/
theorem ae_freeStepWalkCount_card_eq_top {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) :
    ∀ᵐ s ∂freeChainSampleMeasure V adj lam, freeStepWalkCount s (Fintype.card V) = ⊤ := by
  filter_upwards [ae_freeChainTrajectory_count_eq hadj hconn hlam (fun _ : V ↦ false)
    (Fintype.card V) (by simp)] with s ⟨hcnt, _⟩
  exact sum_leastActionMoveOdometer_univ_eq_top
    (by rw [sum_particleCount_freeAddActive, hcnt, freeConfigCount_false, zero_add]; omega)
/-- Predicate `U_k ≥ f(#V)` defining threshold exceedance in the free ARW chain. -/
@[expose] def freeStepWalkExceeds {V : Type*} [Fintype V] [DecidableEq V]
    (f : ℕ → ℝ) (s : FreeChainSample V) (k : ℕ) : Prop :=
  freeStepWalkCount s k = ⊤ ∨ f (Fintype.card V) ≤ ((freeStepWalkCount s k).toNat : ℝ)
/-- Definitional expansion of `freeStepWalkExceeds`. -/
theorem freeStepWalkExceeds_def {V : Type*} [Fintype V] [DecidableEq V]
    (f : ℕ → ℝ) (s : FreeChainSample V) (k : ℕ) : freeStepWalkExceeds f s k =
      (freeStepWalkCount s k = ⊤ ∨ f (Fintype.card V) ≤ ((freeStepWalkCount s k).toNat : ℝ)) := rfl
/-- Measurability of the exceedance event `{s | freeStepWalkExceeds f s k}`. -/
theorem measurableSet_freeStepWalkExceeds {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (f : ℕ → ℝ) (k : ℕ) :
    MeasurableSet {s : FreeChainSample V | freeStepWalkExceeds f s k} :=
  (measurable_freeStepWalkCount k : Measurable fun s ↦ freeStepWalkCount s k)
    (MeasurableSet.of_discrete (s := {u : ℕ∞ | u = ⊤ ∨ f (Fintype.card V) ≤ (u.toNat : ℝ)}))
/-- Threshold time `τ_f(V) = inf {k ≥ 0 : U_k ≥ f(#V)}` of the free ARW chain. -/
@[expose] noncomputable def freeThresholdTime {V : Type*} [Fintype V] [DecidableEq V]
    (f : ℕ → ℝ) (s : FreeChainSample V) : ℕ := sInf {k : ℕ | freeStepWalkExceeds f s k}
/-- Definitional expansion of `freeThresholdTime`. -/
theorem freeThresholdTime_def {V : Type*} [Fintype V] [DecidableEq V]
    (f : ℕ → ℝ) (s : FreeChainSample V) :
    freeThresholdTime f s = sInf {k : ℕ | freeStepWalkExceeds f s k} := rfl
/-- Measurability of `freeThresholdTime f` on `FreeChainSample V`. -/
@[fun_prop] theorem measurable_freeThresholdTime {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (f : ℕ → ℝ) :
    Measurable (freeThresholdTime (V := V) f) := by
  refine measurable_to_countable' fun m ↦ ?_; cases m with
  | zero =>
    rw [show freeThresholdTime (V := V) f ⁻¹' {0} =
        {s | freeStepWalkExceeds f s 0} ∪ ⋂ k, {s | ¬ freeStepWalkExceeds f s k} by
      ext s; simp [freeThresholdTime_def, Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem]]
    exact (measurableSet_freeStepWalkExceeds f 0).union
      (MeasurableSet.iInter fun k ↦ (measurableSet_freeStepWalkExceeds f k).compl)
  | succ m =>
    rw [show freeThresholdTime (V := V) f ⁻¹' {m + 1} = {s | freeStepWalkExceeds f s (m + 1)} ∩
        ⋂ j : Fin (m + 1), {s | ¬ freeStepWalkExceeds f s j.1} by
      ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, freeThresholdTime_def]
      exact ⟨fun hs ↦ ⟨by
          have hne : ({k : ℕ | freeStepWalkExceeds f s k} : Set ℕ).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr fun he ↦ by
              have hs' := hs; rw [he, Nat.sInf_empty] at hs'; exact Nat.succ_ne_zero m hs'.symm
          by_contra h; exact h (hs ▸ Nat.sInf_mem hne),
        fun j hj ↦ by have := Nat.sInf_le (s := {k | freeStepWalkExceeds f s k}) hj; omega⟩,
        fun ⟨h1, h2⟩ ↦ le_antisymm (Nat.sInf_le h1)
          (le_csInf ⟨_, h1⟩ fun k hk ↦ not_lt.mp fun hlt ↦ h2 ⟨k, hlt⟩ hk)⟩]
    exact (measurableSet_freeStepWalkExceeds f (m + 1)).inter
      (MeasurableSet.iInter fun j ↦ (measurableSet_freeStepWalkExceeds f j.1).compl)
/-- Almost surely under `freeChainSampleMeasure V adj lam`, the exceedance set is nonempty and
`freeThresholdTime f s ≤ Fintype.card V` (ruling out any `sInf ∅ = 0` junk value). -/
theorem ae_freeThresholdTime_le_card {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) (f : ℕ → ℝ) :
    ∀ᵐ s ∂freeChainSampleMeasure V adj lam,
      freeStepWalkExceeds f s (Fintype.card V) ∧ freeThresholdTime f s ≤ Fintype.card V := by
  filter_upwards [ae_freeStepWalkCount_card_eq_top hadj hconn hlam] with s hs
  exact ⟨Or.inl hs, Nat.sInf_le (Or.inl hs)⟩

end FreeTrajectory

/-! ### 3. Abelian identity for the free chain on finite graphs and the discrete torus -/

section FreeAbelianIdentity

private noncomputable def freeChainTrajFin {V : Type*} [Fintype V] [DecidableEq V] (φ₀ : V → Bool) :
    ∀ k : ℕ, (Fin k → V) × (Fin k → ARWStack V) → (V → Bool)
  | 0, _ => φ₀
  | k + 1, p => freeTerminalBool (freeAddActive (p.1 (Fin.last k))
      (freeChainTrajFin φ₀ k (fun i ↦ p.1 i.castSucc, fun i ↦ p.2 i.castSucc))) (p.2 (Fin.last k))
private lemma freeChainTrajFin_eq {V : Type*} [Fintype V] [DecidableEq V] (φ₀ : V → Bool)
    (s : FreeChainSample V) (k : ℕ) :
    freeChainTrajFin φ₀ k (fun i : Fin k ↦ s.1 i.1, fun i : Fin k ↦ s.2 i.1) =
      freeChainTrajectory φ₀ s k := by
  induction k with | zero => rfl | succ k ih => simp [freeChainTrajFin, ih]
private lemma measurable_freeChainTrajFin {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (φ₀ : V → Bool) (k : ℕ) :
    Measurable (freeChainTrajFin φ₀ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hm1 : Measurable (fun p : (Fin (k + 1) → V) × (Fin (k + 1) → ARWStack V) ↦
        (fun i : Fin k ↦ p.1 i.castSucc, fun i : Fin k ↦ p.2 i.castSucc)) :=
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd)
    exact measurable_freeStep.comp (((ih.comp hm1).prodMk
      ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).prodMk
      ((measurable_pi_apply (Fin.last k)).comp measurable_snd))
private def prodFourSwap {A B C D : Type*} (p : (A × B) × (C × D)) : (A × C) × (B × D) :=
  ((p.1.1, p.2.1), (p.1.2, p.2.2))
private lemma measurable_prodFourSwap {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] :
    Measurable (prodFourSwap : (A × B) × (C × D) → (A × C) × (B × D)) :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
private lemma map_prodFourSwap_prod {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μA : Measure A) (μB : Measure B) (μC : Measure C)
    (μD : Measure D) [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μD] :
    ((μA.prod μB).prod (μC.prod μD)).map prodFourSwap = (μA.prod μC).prod (μB.prod μD) := by
  refine Measure.ext_prod fun {S₁} {S₂} hS₁ hS₂ ↦ ?_
  rw [Measure.prod_prod, Measure.map_apply measurable_prodFourSwap (hS₁.prod hS₂),
    Measure.prod_apply (measurable_prodFourSwap (hS₁.prod hS₂))]
  have hpre (x : A × B) : Prod.mk x ⁻¹' (prodFourSwap ⁻¹' (S₁ ×ˢ S₂)) =
      (Prod.mk x.1 ⁻¹' S₁) ×ˢ (Prod.mk x.2 ⁻¹' S₂) := by ext y; rfl
  simp_rw [hpre, Measure.prod_prod]
  rw [lintegral_prod_mul (measurable_measure_prodMk_left hS₁).aemeasurable
    (measurable_measure_prodMk_left hS₂).aemeasurable, ← Measure.prod_apply hS₁,
    ← Measure.prod_apply hS₂]
private lemma map_infinitePi_prefix_snoc {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ₀).map (fun x : ℕ → X ↦ (fun i : Fin k ↦ x i.1, x k)) =
      ((Measure.infinitePi fun _ : ℕ ↦ μ₀).map (fun x ↦ fun i : Fin k ↦ x i.1)).prod μ₀ := by
  have hdisj : Disjoint (Set.range fun i : Fin k ↦ (i.1 : ℕ))
      (Set.range fun _ : Unit ↦ (k : ℕ)) :=
    Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨_, hk⟩ ↦ (Nat.ne_of_lt i.isLt) (hi.trans hk.symm)
  have hm0 : Measurable (fun x : ℕ → X ↦ (fun i : Fin k ↦ x i.1, fun _ : Unit ↦ x k)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply k)
  rw [show (fun x : ℕ → X ↦ (fun i : Fin k ↦ x i.1, x k)) = Prod.map id (fun f : Unit → X ↦ f ()) ∘
      fun x ↦ (fun i : Fin k ↦ x i.1, fun _ : Unit ↦ x k) from rfl,
    ← Measure.map_map (measurable_id.prodMap (measurable_pi_apply ())) hm0,
    TauCeti.Probability.infinitePi_map_pair_comp _ (fun _ _ _ ↦ rfl) hdisj,
    ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply ()), Measure.map_id,
    Measure.infinitePi_map_eval (fun _ : Unit ↦ μ₀) ()]
private lemma map_freeChainSampleMeasure_prefix_and_next {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] (adj : V → Finset V)
    (hadj : ∀ x : V, (adj x).Nonempty) (lam : ℝ) (φ₀ : V → Bool) (k : ℕ) :
    (freeChainSampleMeasure V adj lam).map
        (fun s ↦ (freeChainTrajectory φ₀ s k, (s.1 k, s.2 k))) =
      ((freeChainSampleMeasure V adj lam).map (fun s ↦ freeChainTrajectory φ₀ s k)).prod
        ((ProbabilityTheory.uniformOn (Set.univ : Set V)).prod (arwStackMeasure adj lam)) := by
  have _ := isProbabilityMeasure_uniformOn_univ V
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  let μV := Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set V)
  let μW := Measure.infinitePi fun _ : ℕ ↦ arwStackMeasure adj lam
  have hmV : Measurable (fun x : ℕ → V ↦ fun i : Fin k ↦ x i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmW : Measurable (fun y : ℕ → ARWStack V ↦ fun i : Fin k ↦ y i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmV_snoc : Measurable (fun x : ℕ → V ↦ (fun i : Fin k ↦ x i.1, x k)) :=
    hmV.prodMk (measurable_pi_apply k)
  have hmW_snoc : Measurable (fun y : ℕ → ARWStack V ↦ (fun i : Fin k ↦ y i.1, y k)) :=
    hmW.prodMk (measurable_pi_apply k)
  have hm_traj := measurable_freeChainTrajFin φ₀ k
  rw [freeChainSampleMeasure_def]; change (μV.prod μW).map _ = ((μV.prod μW).map _).prod _
  rw [show (fun s : FreeChainSample V ↦ (freeChainTrajectory φ₀ s k, (s.1 k, s.2 k))) =
      (Prod.map (freeChainTrajFin φ₀ k) id ∘ prodFourSwap) ∘ Prod.map
        (fun x : ℕ → V ↦ (fun i : Fin k ↦ x i.1, x k))
        (fun y : ℕ → ARWStack V ↦ (fun i : Fin k ↦ y i.1, y k)) from
      funext fun s ↦ Prod.ext (freeChainTrajFin_eq φ₀ s k).symm rfl,
    ← Measure.map_map ((hm_traj.prodMap measurable_id).comp measurable_prodFourSwap)
      (hmV_snoc.prodMap hmW_snoc),
    ← Measure.map_prod_map μV μW hmV_snoc hmW_snoc, map_infinitePi_prefix_snoc _ k,
    map_infinitePi_prefix_snoc _ k, ← Measure.map_map (hm_traj.prodMap measurable_id)
      measurable_prodFourSwap, map_prodFourSwap_prod,
    ← Measure.map_prod_map _ _ hm_traj measurable_id, Measure.map_id,
    show (fun s : FreeChainSample V ↦ freeChainTrajectory φ₀ s k) =
      freeChainTrajFin φ₀ k ∘ Prod.map (fun x i ↦ x i.1) (fun y i ↦ y i.1) from
      funext fun s ↦ (freeChainTrajFin_eq φ₀ s k).symm,
    ← Measure.map_map hm_traj (hmV.prodMap hmW), ← Measure.map_prod_map μV μW hmV hmW]
private noncomputable def vertexCountProfile {V : Type*} [DecidableEq V] {k : ℕ}
    (v : Fin k → V) : V → ℕ := fun x ↦ (Finset.univ.filter fun j : Fin k ↦ v j = x).card
private lemma sum_vertexCountProfile {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (v : Fin k → V) : ∑ x : V, vertexCountProfile v x = k := by
  simp_rw [vertexCountProfile, Finset.card_filter]; rw [Finset.sum_comm]; simp
private lemma initConfig_vertexCountProfile_snoc {V : Type*} [DecidableEq V] {k : ℕ}
    (v : Fin k → V) (u : V) : Function.update (initConfig (vertexCountProfile v)) u
        ((initConfig (vertexCountProfile v) u).addActive) =
      initConfig (vertexCountProfile (Fin.snoc v u)) := by
  ext x
  have hcnt : vertexCountProfile (Fin.snoc v u) x =
      vertexCountProfile v x + if x = u then 1 else 0 := by
    simp only [vertexCountProfile, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]; by_cases hxu : x = u <;> simp [hxu, Ne.symm]
  by_cases hxu : x = u
  · subst hxu; simp only [Function.update_self, initConfig_apply, hcnt, ↓reduceIte]
    cases vertexCountProfile v x <;> rfl
  · simp [initConfig_apply, hcnt, hxu]

private lemma freeChain_abelian_finite_graph {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) {k : ℕ} (hk : k ≤ Fintype.card V) (φ : V → Bool) :
    (freeChainSampleMeasure V adj lam).real {s | freeChainTrajectory (fun _ ↦ false) s k = φ} =
      ((Fintype.card V : ℝ) ^ k)⁻¹ * ∑ v : Fin k → V, (arwStackMeasure adj lam).real
        {ω | freeTerminalBool (initConfig (vertexCountProfile v)) ω = φ} := by
  have _ := isProbabilityMeasure_uniformOn_univ V
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have _ := isProbabilityMeasure_freeChainSampleMeasure V hadj lam
  induction k generalizing φ with
  | zero =>
    have htriv (ω : ARWStack V) : freeTerminalBool (initConfig (0 : V → ℕ)) ω = fun _ ↦ false := by
      have hstab : IsStabilizingSeq Finset.univ ω (initConfig (0 : V → ℕ)) [] :=
        (isStabilizingSeq_iff _ _ _ _).mpr ⟨isLegalSeq_nil _ _ _, by
          simp [isStableOn_iff, toppleOn_nil, restrictConfig_apply, initConfig_apply]⟩
      ext x; simp [terminalStateConfig_eq_of_isStabilizingSeq hstab, toppleOn_nil,
        restrictConfig_apply, initConfig_apply]
    rw [pow_zero, inv_one, one_mul, Fintype.sum_unique,
      show vertexCountProfile (default : Fin 0 → V) = 0 by ext x; simp [vertexCountProfile]]
    by_cases hφ : φ = fun _ ↦ false <;> simp [htriv, hφ, Ne.symm, probReal_univ]
  | succ k ih =>
    have hk_le : k ≤ Fintype.card V := Nat.le_of_succ_le hk
    let P := freeChainSampleMeasure V adj lam
    let μk := P.map (fun s ↦ freeChainTrajectory (fun _ ↦ false) s k)
    let E : Set ((V → Bool) × (V × ARWStack V)) :=
      {q | freeTerminalBool (freeAddActive q.2.1 q.1) q.2.2 = φ}
    have hmE : MeasurableSet E := (measurable_freeStep.comp ((measurable_fst.prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
      (measurableSet_singleton φ)
    let a (v : Fin k → V) (ψ : V → Bool) : ℝ := (arwStackMeasure adj lam).real
      {ω | freeTerminalBool (initConfig (vertexCountProfile v)) ω = ψ}
    let b (u : V) (ψ : V → Bool) : ℝ :=
      (arwStackMeasure adj lam).real {ω | freeTerminalBool (freeAddActive u ψ) ω = φ}
    have hne1 (ψ : V → Bool) (u : V) : (Fintype.card V : ℝ≥0∞)⁻¹ *
        arwStackMeasure adj lam {ω | freeTerminalBool (freeAddActive u ψ) ω = φ} ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (measure_ne_top _ _)
    have hstep1 : P.real {s | freeChainTrajectory (fun _ ↦ false) s (k + 1) = φ} =
        ∑ ψ : V → Bool, μk.real {ψ} * ∑ u : V, (Fintype.card V : ℝ)⁻¹ * b u ψ := by
      have hinner (ψ : V → Bool) : ((ProbabilityTheory.uniformOn (Set.univ : Set V)).prod
          (arwStackMeasure adj lam)) (Prod.mk ψ ⁻¹' E) = ∑ u : V, (Fintype.card V : ℝ≥0∞)⁻¹ *
            arwStackMeasure adj lam {ω | freeTerminalBool (freeAddActive u ψ) ω = φ} := by
        rw [Measure.prod_apply (hmE.preimage measurable_prodMk_left), lintegral_fintype]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply (measurableSet_singleton u),
          Set.encard_singleton, ENat.toENNReal_one, one_div, mul_comm]; rfl
      have hf_eq : {s : FreeChainSample V | freeChainTrajectory (fun _ ↦ false) s (k + 1) = φ} =
          (fun s : FreeChainSample V ↦ (freeChainTrajectory (fun _ ↦ false) s k,
            (s.1 k, s.2 k))) ⁻¹' E := rfl
      have hmap_apply : P ((fun s : FreeChainSample V ↦ (freeChainTrajectory (fun _ ↦ false) s k,
            (s.1 k, s.2 k))) ⁻¹' E) = (P.map (fun s : FreeChainSample V ↦
            (freeChainTrajectory (fun _ ↦ false) s k, (s.1 k, s.2 k)))) E :=
        (Measure.map_apply ((measurable_freeChainTrajectory _ k).prodMk
          (((measurable_pi_apply k).comp measurable_fst).prodMk
            ((measurable_pi_apply k).comp measurable_snd))) hmE).symm
      rw [hf_eq, Measure.real_def, hmap_apply,
        map_freeChainSampleMeasure_prefix_and_next adj hadj lam (fun _ ↦ false) k,
        Measure.prod_apply hmE, lintegral_fintype,
        Finset.sum_congr rfl fun ψ _ ↦ by rw [hinner ψ, mul_comm],
        ENNReal.toReal_sum fun ψ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
          (ENNReal.sum_ne_top.mpr fun u _ ↦ hne1 ψ u)]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [ENNReal.toReal_mul, ← Measure.real_def, ENNReal.toReal_sum fun u _ ↦ hne1 ψ u]
      exact congrArg _ (Finset.sum_congr rfl fun u _ ↦ by
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Measure.real_def])
    have hterm_abelian (v : Fin k → V) (u : V) : (arwStackMeasure adj lam).real
          {ω | freeTerminalBool (initConfig (vertexCountProfile (Fin.snoc v u))) ω = φ} =
        ∑ ψ : V → Bool, a v ψ * b u ψ := by
      let η₀ := initConfig (vertexCountProfile v)
      have heq (η : V → ARWState) (θ : V → Bool) : (arwStackMeasure adj lam).real
          {ω | terminalBoolConfig Finset.univ η ω = fun x ↦ θ x.1} =
          (arwStackMeasure adj lam).real {ω | freeTerminalBool η ω = θ} := by
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, funext_iff, freeTerminalBool_apply]
        exact ⟨fun h x ↦ h ⟨x, Finset.mem_univ x⟩, fun h x ↦ h x.1⟩
      have hmr := measureReal_terminalBoolConfig_update_addActive_of_ae_stabilizesOn hadj
        (Finset.mem_univ u) (ae_stabilizesOn_univ_of_sum_le_card hadj hconn hlam (η₀ := η₀)
          (by simp [η₀, sum_vertexCountProfile, hk_le]))
        (ae_stabilizesOn_univ_of_sum_le_card hadj hconn hlam
          (η₀ := Function.update η₀ u (η₀ u).addActive)
          (by rw [initConfig_vertexCountProfile_snoc]; simp [sum_vertexCountProfile, hk]))
        (fun x : ↥(Finset.univ : Finset V) ↦ φ x.1)
      rw [initConfig_vertexCountProfile_snoc, heq _ φ] at hmr; rw [hmr, Matrix.vecMul, dotProduct]
      let eB : (V → Bool) ≃ (↥(Finset.univ : Finset V) → Bool) :=
        ⟨fun ψ x ↦ ψ x.1, fun w x ↦ w ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← eB.sum_comp]; refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [show eB ψ = fun x ↦ ψ x.1 from rfl, heq η₀ ψ, wiredSingleSiteMatrix_apply,
        ← freeAddActive_eq_wiredAddActive, heq _ φ]
    rw [hstep1]
    simp_rw [show ∀ ψ : V → Bool, μk.real {ψ} = ((Fintype.card V : ℝ) ^ k)⁻¹ * ∑ v, a v ψ from
      fun ψ ↦ by rw [Measure.real_def, Measure.map_apply (measurable_freeChainTrajectory _ k)
        (measurableSet_singleton ψ), ← Measure.real_def]; exact ih hk_le ψ]
    rw [show ∑ w : Fin (k + 1) → V, (arwStackMeasure adj lam).real
        {ω | freeTerminalBool (initConfig (vertexCountProfile w)) ω = φ} =
        ∑ u : V, ∑ v : Fin k → V, (arwStackMeasure adj lam).real
          {ω | freeTerminalBool (initConfig (vertexCountProfile (Fin.snoc v u))) ω = φ} from by
      rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ V)).sum_comp, Fintype.sum_prod_type]; rfl]
    simp_rw [hterm_abelian]
    have hpow : ∑ ψ : V → Bool, ((Fintype.card V : ℝ) ^ k)⁻¹ * (∑ v, a v ψ) *
        ∑ u : V, (Fintype.card V : ℝ)⁻¹ * b u ψ =
        ((Fintype.card V : ℝ) ^ (k + 1))⁻¹ * ∑ ψ, (∑ v, a v ψ) * ∑ u, b u ψ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [← Finset.mul_sum, pow_succ', mul_inv]; ring
    rw [hpow]; congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset V)),
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm (s := (Finset.univ : Finset V)),
      Finset.sum_comm]

/-- Marginal law of the free ARW chain on the discrete torus `Fin d → ZMod L` at step `k`. -/
@[expose] noncomputable def torusFreeChainLaw (d L : ℕ) [NeZero L] (lam : ℝ) (k : ℕ) :
    Measure ((Fin d → ZMod L) → Bool) :=
  (freeChainSampleMeasure (Fin d → ZMod L) (torusNeighbors d L) lam).map
    (fun s ↦ freeChainTrajectory (fun _ ↦ false) s k)
/-- Definitional expansion of `torusFreeChainLaw`. -/
theorem torusFreeChainLaw_def (d L : ℕ) [NeZero L] (lam : ℝ) (k : ℕ) :
    torusFreeChainLaw d L lam k = (freeChainSampleMeasure (Fin d → ZMod L)
      (torusNeighbors d L) lam).map (fun s ↦ freeChainTrajectory (fun _ ↦ false) s k) := rfl
/-- `torusFreeChainLaw d L lam k` is a probability measure whenever `d ≥ 1` and `L ≥ 1`. -/
theorem isProbabilityMeasure_torusFreeChainLaw (d L : ℕ) [NeZero d] [NeZero L] (lam : ℝ)
    (k : ℕ) : IsProbabilityMeasure (torusFreeChainLaw d L lam k) := by
  have _ := isProbabilityMeasure_freeChainSampleMeasure (Fin d → ZMod L)
    (torusNeighbors_nonempty d L) lam
  rw [torusFreeChainLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_freeChainTrajectory (fun _ ↦ false) k).aemeasurable).mpr inferInstance

private lemma measurable_decide_sleepField (d L : ℕ) [NeZero L] (η : (Fin d → ZMod L) → ℕ) :
    Measurable (fun (ω : ARWStack (Fin d → ZMod L)) (x : Fin d → ZMod L) ↦
      decide (sleepField Finset.univ η ω x = 1)) :=
  Measurable.of_eval fun x ↦ (Measurable.of_discrete (f := fun n : ℕ ↦ decide (n = 1))).comp
    (measurable_sleepField Finset.univ η x)

private lemma torusSleepLaw_real_singleton (d L : ℕ) [NeZero L] (lam : ℝ)
    (η : (Fin d → ZMod L) → ℕ) (φ : (Fin d → ZMod L) → Bool) :
    (torusSleepLaw d L lam η).real {φ} = (arwStackMeasure (torusNeighbors d L) lam).real
      {ω | freeTerminalBool (initConfig η) ω = φ} := by
  rw [torusSleepLaw_def, Measure.real_def,
    Measure.map_apply (measurable_decide_sleepField d L η) (measurableSet_singleton φ),
    Measure.real_def]
  congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
    freeTerminalBool_initConfig_eq_decide_sleepField]
/-- **Abelian mixture identity for the free chain on the discrete torus** (Section 6): for `d ≥ 1`,
`L ≥ 1`, `0 < lam`, and `k ≤ L ^ d`, `torusFreeChainLaw d L lam k` equals the uniform average over
`v : Fin k → (Fin d → ZMod L)` of `torusSleepLaw d L lam (fun x ↦ #{j : Fin k | v j = x})`. -/
theorem torusFreeChainLaw_eq_average_torusSleepLaw (d L : ℕ) [NeZero d] [NeZero L] {lam : ℝ}
    (hlam : 0 < lam) {k : ℕ} (hk : k ≤ L ^ d) :
    torusFreeChainLaw d L lam k = ∑ v : Fin k → (Fin d → ZMod L), ((L ^ d : ℝ≥0∞) ^ k)⁻¹ •
      torusSleepLaw d L lam (fun x ↦ (Finset.univ.filter fun j : Fin k ↦ v j = x).card) := by
  have _ := isProbabilityMeasure_torusFreeChainLaw d L lam k
  have hcard : Fintype.card (Fin d → ZMod L) = L ^ d := by simp [ZMod.card]
  have hLd_pos : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) d
  refine Measure.ext_of_singleton fun φ ↦ ?_
  have h_fin : (torusFreeChainLaw d L lam k).real {φ} =
      (((L : ℝ) ^ d) ^ k)⁻¹ * ∑ v : Fin k → (Fin d → ZMod L), (torusSleepLaw d L lam
        (fun x ↦ (Finset.univ.filter fun j : Fin k ↦ v j = x).card)).real {φ} := by
    rw [torusFreeChainLaw_def, Measure.real_def,
      Measure.map_apply (measurable_freeChainTrajectory (fun _ ↦ false) k)
        (measurableSet_singleton φ), ← Measure.real_def]
    change (freeChainSampleMeasure (Fin d → ZMod L) (torusNeighbors d L) lam).real
      {s | freeChainTrajectory (fun _ ↦ false) s k = φ} = _
    rw [freeChain_abelian_finite_graph (torusNeighbors_nonempty d L)
        (isAdjConnected_torusNeighbors d L) hlam (hcard ▸ hk) φ, hcard, Nat.cast_pow]
    exact congrArg _
      (Finset.sum_congr rfl fun v _ ↦ (torusSleepLaw_real_singleton d L lam _ φ).symm)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (torusFreeChainLaw d L lam k) {φ}),
    ← Measure.real_def, h_fin, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (pow_pos hLd_pos k),
    ENNReal.ofReal_pow hLd_pos.le, ENNReal.ofReal_pow (Nat.cast_nonneg L), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
  exact congrArg (((((L : ℝ≥0∞) ^ d) ^ k)⁻¹) * ·)
    (Finset.sum_congr rfl fun v _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _))

end FreeAbelianIdentity

/-! ### 4. Conjecture 20 and Question 21 -/

section FreeConjectures

/-- Superlinearity of `f : ℕ → ℝ`: `f(n) / n → ∞` as `n → ∞`. -/
@[expose] def IsSuperlinear (f : ℕ → ℝ) : Prop := Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop atTop
/-- Characterization of `IsSuperlinear`. -/
@[simp] theorem isSuperlinear_iff {f : ℕ → ℝ} :
    IsSuperlinear f ↔ Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop atTop := Iff.rfl
/-- **Concentration of the free-chain threshold time** (`\label{c.freethreshold}`, Conjecture 20):
there exists a superlinear `f : ℕ → ℝ` such that `τ_f(ℤ_L^d) / L^d → ζ_c` in probability. -/
@[expose] def FreeThresholdConcentrationProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, IsSuperlinear f ∧ ∀ ε : ℝ, 0 < ε → Tendsto (fun L : ℕ ↦
    if hL : 2 ≤ L then have : NeZero L := ⟨by omega⟩
      (freeChainSampleMeasure (Fin d → ZMod L) (torusNeighbors d L) lam).real
        {s | ε ≤ |(freeThresholdTime f s : ℝ) / ((L : ℝ) ^ d) - arwCriticalDensity d lam|}
    else 0) atTop (𝓝 0)
/-- Equivalence between the `L : ℕ` formulation of `FreeThresholdConcentrationProp` and the
shifted `L + 2` indexing over all tori of side-length `L ≥ 2`. -/
theorem freeThresholdConcentrationProp_iff_add_two (d : ℕ) (lam : ℝ) :
    FreeThresholdConcentrationProp d lam ↔
      ∃ f : ℕ → ℝ, IsSuperlinear f ∧ ∀ ε : ℝ, 0 < ε → Tendsto (fun L : ℕ ↦
        (freeChainSampleMeasure (Fin d → ZMod (L + 2)) (torusNeighbors d (L + 2)) lam).real
          {s | ε ≤ |(freeThresholdTime f s : ℝ) / (((L + 2 : ℕ) : ℝ) ^ d) -
            arwCriticalDensity d lam|}) atTop (𝓝 0) :=
  ⟨fun ⟨f, hf, hT⟩ ↦ ⟨f, hf, fun ε hε ↦ ((hT ε hε).comp (tendsto_add_atTop_nat 2)).congr
      fun _ ↦ by simp [show 2 ≤ _ + 2 by omega]⟩,
    fun ⟨f, hf, hT⟩ ↦ ⟨f, hf, fun ε hε ↦ (tendsto_add_atTop_iff_nat 2).mp
      ((hT ε hε).congr fun _ ↦ by simp [show 2 ≤ _ + 2 by omega])⟩⟩
/-- **Slow-to-fast stabilization transition in the free chain** (`\label{q.slowfast}`,
Question 21): `U_{⌊t L^d⌋}` is `O(L^d)` in probability for `0 ≤ t < ζ_c` and `exp(Ω(L^d))`
for `t > ζ_c`. -/
@[expose] def FreeSlowFastTransitionProp (d : ℕ) (lam : ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → t < arwCriticalDensity d lam → ∃ C : ℝ, 0 < C ∧ Tendsto (fun L : ℕ ↦
    if hL : 2 ≤ L then have : NeZero L := ⟨by omega⟩
      (freeChainSampleMeasure (Fin d → ZMod L) (torusNeighbors d L) lam).real
        {s | freeStepWalkCount s ⌊t * ((L : ℝ) ^ d)⌋₊ < ⊤ ∧
          ((freeStepWalkCount s ⌊t * ((L : ℝ) ^ d)⌋₊).toNat : ℝ) ≤ C * ((L : ℝ) ^ d)}
    else 1) atTop (𝓝 1)) ∧
  (∀ t : ℝ, arwCriticalDensity d lam < t → ∃ c : ℝ, 0 < c ∧ Tendsto (fun L : ℕ ↦
    if hL : 2 ≤ L then have : NeZero L := ⟨by omega⟩
      (freeChainSampleMeasure (Fin d → ZMod L) (torusNeighbors d L) lam).real
        {s | freeStepWalkExceeds (fun n ↦ Real.exp (c * (n : ℝ))) s ⌊t * ((L : ℝ) ^ d)⌋₊}
    else 1) atTop (𝓝 1))

end FreeConjectures

/-! ### 5. The Wake Markov chain: transition matrix, primitivity, and unique stationary law -/

section WakeChain

/-- Fixed-mass stable Boolean configurations `{φ : V → Bool // freeConfigCount φ = m}`. -/
abbrev FixedCountConfig (V : Type*) [Fintype V] (m : ℕ) : Type _ :=
  {φ : V → Bool // freeConfigCount φ = m}
/-- Whenever `m ≤ Fintype.card V`, `FixedCountConfig V m` is nonempty. -/
theorem nonempty_fixedCountConfig {V : Type*} [Fintype V] {m : ℕ}
    (hm : m ≤ Fintype.card V) : Nonempty (FixedCountConfig V m) := by
  classical
  obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (hm.trans_eq Finset.card_univ.symm)
  exact ⟨⟨fun x ↦ decide (x ∈ S), by rw [freeConfigCount_def, ← hSc]; congr 1; ext x; simp⟩⟩
/-- Whenever `1 ≤ m` and `m < Fintype.card V`, `FixedCountConfig V m` has at least two states. -/
theorem nontrivial_fixedCountConfig {V : Type*} [Fintype V] {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m < Fintype.card V) : Nontrivial (FixedCountConfig V m) := by
  classical
  obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (hm2.le.trans_eq Finset.card_univ.symm)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]; omega :
      0 < (Finset.univ \ S).card)
  have hy₀_not : y₀ ∉ S := (Finset.mem_sdiff.mp hy₀).2
  have hTc : (insert y₀ (S.erase x₀)).card = m := by
    rw [Finset.card_insert_of_notMem fun h ↦ hy₀_not (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem hx₀, hSc]; omega
  exact ⟨⟨⟨fun x ↦ decide (x ∈ S), by rw [freeConfigCount_def, ← hSc]; congr 1; ext x; simp⟩,
    ⟨fun x ↦ decide (x ∈ insert y₀ (S.erase x₀)),
      by rw [freeConfigCount_def, ← hTc]; congr 1; ext x; simp⟩,
    fun h ↦ by have hv := congrFun (congrArg Subtype.val h) y₀; simp [hy₀_not] at hv⟩⟩
/-- The `Wake` operator waking every sleeping particle into an active particle. -/
@[expose] def wakeOperator {V : Type*} (φ : V → Bool) : V → ℕ := fun x ↦ if φ x then 1 else 0
/-- Definitional expansion of `wakeOperator`. -/
theorem wakeOperator_def {V : Type*} (φ : V → Bool) :
    wakeOperator φ = fun x ↦ if φ x then 1 else 0 := rfl
/-- Pointwise evaluation of `wakeOperator`. -/
@[simp] theorem wakeOperator_apply {V : Type*} (φ : V → Bool) (x : V) :
    wakeOperator φ x = if φ x then 1 else 0 := rfl
private lemma sum_wakeOperator_eq {V : Type*} [Fintype V] (φ : V → Bool) :
    ∑ x : V, wakeOperator φ x = freeConfigCount φ := by
  rw [freeConfigCount_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by cases h : φ x <;> simp [h]
private lemma sum_initConfig_wakeOperator {V : Type*} [Fintype V] (φ : V → Bool) :
    ∑ x : V, (initConfig (wakeOperator φ) x).particleCount = freeConfigCount φ := by
  simp_rw [particleCount_initConfig]; exact sum_wakeOperator_eq φ
/-- Transition matrix of the ARW wake Markov chain on `FixedCountConfig V m`. -/
@[expose] noncomputable def wakeMatrix (V : Type*) [Fintype V] [DecidableEq V] [MeasurableSpace V]
    (adj : V → Finset V) (lam : ℝ) (m : ℕ) :
    Matrix (FixedCountConfig V m) (FixedCountConfig V m) ℝ := fun φ ψ ↦
  (arwStackMeasure adj lam).real {ω | freeTerminalBool (initConfig (wakeOperator φ.1)) ω = ψ.1}
/-- Definitional expansion of `wakeMatrix`. -/
theorem wakeMatrix_def (V : Type*) [Fintype V] [DecidableEq V] [MeasurableSpace V]
    (adj : V → Finset V) (lam : ℝ) (m : ℕ) :
    wakeMatrix V adj lam m = fun φ ψ ↦ (arwStackMeasure adj lam).real
      {ω | freeTerminalBool (initConfig (wakeOperator φ.1)) ω = ψ.1} := rfl
/-- Entrywise evaluation of `wakeMatrix`. -/
@[simp] theorem wakeMatrix_apply (V : Type*) [Fintype V] [DecidableEq V] [MeasurableSpace V]
    (adj : V → Finset V) (lam : ℝ) (m : ℕ)
    (φ ψ : FixedCountConfig V m) : wakeMatrix V adj lam m φ ψ = (arwStackMeasure adj lam).real
      {ω | freeTerminalBool (initConfig (wakeOperator φ.1)) ω = ψ.1} := rfl
/-- Every entry of `wakeMatrix V adj lam m` is strictly positive under the well-posed hypotheses. -/
theorem wakeMatrix_entry_pos {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (φ ψ : FixedCountConfig V m) :
    0 < wakeMatrix V adj lam m φ ψ := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam; rw [wakeMatrix_apply, Measure.real_def]
  have hpos := measure_sleepField_univ_eq_pos hadj hconn hlam (wakeOperator φ.1)
    (Finset.univ.filter fun x : V ↦ ψ.1 x = true)
    (by rw [sum_wakeOperator_eq, φ.2, ← freeConfigCount_def, ψ.2])
  refine ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono fun ω hω ↦ ?_)).ne'
    (measure_ne_top _ _)
  ext x; rw [freeTerminalBool_initConfig_eq_decide_sleepField]; cases hx : ψ.1 x
  · rw [decide_eq_false_iff_not]; exact fun h1 ↦ by
      have hm := Finset.mem_filter.mp ((hω.2 x).mp h1); simp [hx] at hm
  · rw [decide_eq_true_eq]; exact (hω.2 x).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
/-- `wakeMatrix V adj lam m` is row-stochastic when `m ≤ Fintype.card V`. -/
theorem isStochasticMatrix_wakeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm : m ≤ Fintype.card V) :
    IsStochasticMatrix (wakeMatrix V adj lam m) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam; rw [isStochasticMatrix_iff]
  refine ⟨fun _ _ ↦ measureReal_nonneg, fun φ ↦ ?_⟩
  let f : ARWStack V → (V → Bool) := freeTerminalBool (initConfig (wakeOperator φ.1))
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (FixedCountConfig V m)) : Set (FixedCountConfig V m))
      (fun ψ ↦ {ω : ARWStack V | f ω = ψ.1}) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
  simp only [wakeMatrix_apply]
  rw [← measureReal_biUnion_finset hdisj fun ψ _ ↦
    measurable_freeTerminalBool _ (measurableSet_singleton ψ.1)]
  have hae : ∀ᵐ ω ∂arwStackMeasure adj lam,
      ω ∈ ⋃ ψ ∈ (Finset.univ : Finset (FixedCountConfig V m)), {ω' : ARWStack V | f ω' = ψ.1} := by
    filter_upwards [ae_stabilizesOn_univ_of_sum_le_card hadj hconn hlam
      ((sum_initConfig_wakeOperator φ.1).trans φ.2 ▸ hm)] with ω hω
    exact Set.mem_iUnion₂.mpr ⟨⟨f ω, by rw [freeConfigCount_freeTerminalBool_of_stabilizesOn hω,
      sum_initConfig_wakeOperator, φ.2]⟩, Finset.mem_univ _, rfl⟩
  have hmU : MeasurableSet (⋃ ψ ∈ (Finset.univ : Finset (FixedCountConfig V m)),
      {ω : ARWStack V | f ω = ψ.1}) := Finset.measurableSet_biUnion _ fun ψ _ ↦
    measurable_freeTerminalBool _ (measurableSet_singleton ψ.1)
  rw [Measure.real_def, (prob_compl_eq_zero_iff hmU).mp (ae_iff.mp hae), ENNReal.toReal_one]
/-- `wakeMatrix V adj lam m` is primitive (all entries of its first power are positive). -/
theorem isPrimitive_wakeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} : (wakeMatrix V adj lam m).IsPrimitive :=
  ⟨fun _ _ ↦ measureReal_nonneg, 1, zero_lt_one, fun φ ψ ↦ by
    simpa [pow_one] using wakeMatrix_entry_pos hadj hconn hlam φ ψ⟩
/-- Existence and uniqueness of the stationary distribution for `wakeMatrix V adj lam m`. -/
theorem existsUnique_stationary_wakeMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm : m ≤ Fintype.card V) :
    ∃! π : FixedCountConfig V m → ℝ,
      IsProbDist π ∧ IsStationaryMeasure (wakeMatrix V adj lam m) π := by
  have _ : Nonempty (FixedCountConfig V m) := nonempty_fixedCountConfig hm
  have hP := isStochasticMatrix_wakeMatrix hadj hconn hlam hm
  have hPrim := isPrimitive_wakeMatrix (V := V) hadj hconn hlam (m := m)
  obtain ⟨r, u, v, _, hu_pos, hv_pos, hAu, hvA, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hPrim.isIrreducible
  have hr1 : r = 1 := hPrim.isIrreducible.eq_of_mulVec_eq_smul_of_nonneg (fun _ ↦ zero_lt_one)
    (by ext φ; rw [Matrix.mulVec, dotProduct]; simpa using hP.row_sum φ) (fun i ↦ (hu_pos i).le)
    (fun h ↦ by obtain ⟨i₀⟩ := ‹Nonempty _›; exact (hu_pos i₀).ne' (congrFun h i₀)) hAu
  rw [hr1, one_smul] at hvA
  have hv_sum_pos : 0 < ∑ φ : FixedCountConfig V m, v φ :=
    Finset.sum_pos (fun φ _ ↦ hv_pos φ) Finset.univ_nonempty
  let π : FixedCountConfig V m → ℝ := (∑ φ, v φ)⁻¹ • v
  have hπ_prob : IsProbDist π := ⟨fun φ ↦ mul_nonneg (inv_nonneg.mpr hv_sum_pos.le) (hv_pos φ).le,
    by simp [π, ← Finset.mul_sum, inv_mul_cancel₀ hv_sum_pos.ne']⟩
  have hπ_stat : IsStationaryMeasure (wakeMatrix V adj lam m) π := by
    rw [isStationaryMeasure_iff, Matrix.smul_vecMul, hvA]
  refine ⟨π, ⟨hπ_prob, hπ_stat⟩, fun π' ⟨hπ'_prob, hπ'_stat⟩ ↦ ?_⟩; by_contra hne
  let d : FixedCountConfig V m → ℝ := fun φ ↦ π' φ - π φ
  have hd_sum : ∑ φ, d φ = 0 := by simp [d, hπ'_prob.sum_eq_one, hπ_prob.sum_eq_one]
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁, 0 < d φ₁ := by_contra fun h ↦ by
    push Not at h; exact hne (funext fun φ ↦ sub_eq_zero.mp (neg_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ neg_nonneg.mpr (h x)).mp
        (by simp [Finset.sum_neg_distrib, hd_sum]) φ (Finset.mem_univ φ))))
  obtain ⟨φ₂, hφ₂⟩ : ∃ φ₂, d φ₂ < 0 := by_contra fun h ↦ by
    push Not at h; exact hne (funext fun φ ↦ sub_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ h x).mp hd_sum φ (Finset.mem_univ φ)))
  have hne12 : φ₁ ≠ φ₂ := fun h ↦ by linarith [h ▸ hφ₁]
  have hlt (ψ : FixedCountConfig V m) : |d ψ| < ∑ φ, |d φ| * wakeMatrix V adj lam m φ ψ := by
    have hdψ : d ψ = ∑ φ, d φ * wakeMatrix V adj lam m φ ψ := by
      have h1 := congrFun hπ'_stat ψ; have h2 := congrFun hπ_stat ψ
      simp only [Matrix.vecMul, dotProduct] at h1 h2
      dsimp [d]; rw [← h1, ← h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (sub_mul _ _ _).symm
    let g : FixedCountConfig V m → ℝ := fun φ ↦ d φ * wakeMatrix V adj lam m φ ψ
    have hpair : |g φ₁ + g φ₂| < |g φ₁| + |g φ₂| := by
      have hg1 : 0 < g φ₁ := mul_pos hφ₁ (wakeMatrix_entry_pos hadj hconn hlam φ₁ ψ)
      have hg2 : g φ₂ < 0 := mul_neg_of_neg_of_pos hφ₂ (wakeMatrix_entry_pos hadj hconn hlam φ₂ ψ)
      rw [abs_of_pos hg1, abs_of_neg hg2]
      rcases le_or_gt 0 (g φ₁ + g φ₂) with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;>
        linarith
    have hs_split (f : FixedCountConfig V m → ℝ) :
        ∑ φ, f φ = (f φ₁ + f φ₂) + ∑ φ ∈ (Finset.univ.erase φ₁).erase φ₂, f φ := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ φ₁),
        ← Finset.add_sum_erase (Finset.univ.erase φ₁) f
          (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ φ₂⟩), add_assoc]
    rw [hdψ, hs_split g]; refine (abs_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hpair
      (Finset.abs_sum_le_sum_abs _ _)).trans_eq ?_)
    rw [← hs_split (fun φ ↦ |g φ|)]; exact Finset.sum_congr rfl fun φ _ ↦ by
      rw [abs_mul, abs_of_nonneg (wakeMatrix_entry_pos hadj hconn hlam φ ψ).le]
  have hsum_lt := Finset.sum_lt_sum (fun ψ _ ↦ (hlt ψ).le) ⟨φ₁, Finset.mem_univ _, hlt φ₁⟩
  have hsum_eq : ∑ ψ, ∑ φ, |d φ| * wakeMatrix V adj lam m φ ψ = ∑ φ, |d φ| := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun φ _ ↦ by rw [← Finset.mul_sum, hP.row_sum φ, mul_one]
  linarith
/-- Unique stationary distribution vector of the wake Markov chain on `FixedCountConfig V m`
(defaulting to `0` outside the well-posed regime). -/
noncomputable def wakeStationaryVec (V : Type*) [Fintype V] [DecidableEq V] [MeasurableSpace V]
    (adj : V → Finset V) (lam : ℝ) (m : ℕ) :
    FixedCountConfig V m → ℝ :=
  @dite _ (∃! π : FixedCountConfig V m → ℝ,
      IsProbDist π ∧ IsStationaryMeasure (wakeMatrix V adj lam m) π)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ _ ↦ 0)
/-- `wakeStationaryVec` is a probability distribution under the well-posed wake hypotheses. -/
theorem isProbDist_wakeStationaryVec {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm : m ≤ Fintype.card V) :
    IsProbDist (wakeStationaryVec V adj lam m) := by
  have hex := existsUnique_stationary_wakeMatrix hadj hconn hlam hm
  rw [wakeStationaryVec, dite_eq_left hex]; exact hex.choose_spec.1.1
/-- `wakeStationaryVec` is stationary for `wakeMatrix` under the well-posed wake hypotheses. -/
theorem isStationaryMeasure_wakeStationaryVec {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm : m ≤ Fintype.card V) :
    IsStationaryMeasure (wakeMatrix V adj lam m) (wakeStationaryVec V adj lam m) := by
  have hex := existsUnique_stationary_wakeMatrix hadj hconn hlam hm
  rw [wakeStationaryVec, dite_eq_left hex]; exact hex.choose_spec.1.2
/-- Uniqueness of `wakeStationaryVec`: any stationary probability vector equals it. -/
theorem eq_wakeStationaryVec_of_isStationary {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm : m ≤ Fintype.card V) {π : FixedCountConfig V m → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure (wakeMatrix V adj lam m) π) :
    π = wakeStationaryVec V adj lam m := by
  have hex := existsUnique_stationary_wakeMatrix hadj hconn hlam hm
  rw [wakeStationaryVec, dite_eq_left hex]; exact hex.choose_spec.2 π ⟨hπ_prob, hπ_stat⟩
/-- Every entry of `wakeStationaryVec` is strictly positive. -/
theorem wakeStationaryVec_pos {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj) {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm : m ≤ Fintype.card V) (ψ : FixedCountConfig V m) :
    0 < wakeStationaryVec V adj lam m ψ := by
  have hprob := isProbDist_wakeStationaryVec hadj hconn hlam hm
  obtain ⟨φ₀, hφ₀⟩ := hprob.exists_pos
  rw [(congrFun (isStationaryMeasure_wakeStationaryVec hadj hconn hlam hm) ψ).symm]
  exact Finset.sum_pos' (fun φ _ ↦ mul_nonneg (hprob.nonneg φ) measureReal_nonneg)
    ⟨φ₀, Finset.mem_univ φ₀, mul_pos hφ₀ (wakeMatrix_entry_pos hadj hconn hlam φ₀ ψ)⟩
private lemma card_torus (d L : ℕ) [NeZero L] : Fintype.card (Fin d → ZMod L) = L ^ d := by
  simp [ZMod.card]
private lemma isProbDist_torusWake (d L : ℕ) [NeZero d] [NeZero L] {lam : ℝ} (hlam : 0 < lam)
    {m : ℕ} (hm : m ≤ L ^ d) :
    IsProbDist (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m) :=
  isProbDist_wakeStationaryVec (torusNeighbors_nonempty d L) (isAdjConnected_torusNeighbors d L)
    hlam ((card_torus d L).symm ▸ hm)
private lemma isStat_torusWake (d L : ℕ) [NeZero d] [NeZero L] {lam : ℝ} (hlam : 0 < lam)
    {m : ℕ} (hm : m ≤ L ^ d) : IsStationaryMeasure (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L)
      lam m) (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m) :=
  isStationaryMeasure_wakeStationaryVec (torusNeighbors_nonempty d L)
    (isAdjConnected_torusNeighbors d L) hlam ((card_torus d L).symm ▸ hm)
/-- Stationary measure `ν_{L,ζ}` of the ARW wake chain on `(Fin d → ZMod L) → Bool` at mass `m`. -/
@[expose] noncomputable def wakeStationaryLaw (d L : ℕ) [NeZero L] (lam : ℝ) (m : ℕ) :
    Measure ((Fin d → ZMod L) → Bool) :=
  ∑ φ : FixedCountConfig (Fin d → ZMod L) m,
    ENNReal.ofReal (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m φ) •
      Measure.dirac φ.1
/-- Definitional expansion of `wakeStationaryLaw`. -/
theorem wakeStationaryLaw_def (d L : ℕ) [NeZero L] (lam : ℝ) (m : ℕ) :
    wakeStationaryLaw d L lam m = ∑ φ : FixedCountConfig (Fin d → ZMod L) m,
      ENNReal.ofReal (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m φ) •
        Measure.dirac φ.1 := rfl
/-- `wakeStationaryLaw d L lam m` is a probability measure whenever `d ≥ 1`, `L ≥ 1`, `0 < lam`,
and `m ≤ L ^ d`. -/
theorem isProbabilityMeasure_wakeStationaryLaw (d L : ℕ) [NeZero d] [NeZero L] {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm : m ≤ L ^ d) :
    IsProbabilityMeasure (wakeStationaryLaw d L lam m) := by
  refine ⟨?_⟩; rw [wakeStationaryLaw_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]; exact (isProbDist_torusWake d L hlam hm).sum_ofReal
/-- **Stationary wake mixture identity**: `wakeStationaryLaw d L lam m` is the `wakeStationaryVec`-
weighted convex combination of `torusSleepLaw d L lam (wakeOperator φ.1)` over
`φ : FixedCountConfig (Fin d → ZMod L) m`. -/
theorem wakeStationaryLaw_eq_mixture_torusSleepLaw (d L : ℕ) [NeZero d] [NeZero L] {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm : m ≤ L ^ d) :
    wakeStationaryLaw d L lam m = ∑ φ : FixedCountConfig (Fin d → ZMod L) m,
      ENNReal.ofReal (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m φ) •
        torusSleepLaw d L lam (wakeOperator φ.1) := by
  have hm_card : m ≤ Fintype.card (Fin d → ZMod L) := (card_torus d L).symm ▸ hm
  have hprob := isProbDist_torusWake d L hlam hm; have hstat := isStat_torusWake d L hlam hm
  have _ := isProbabilityMeasure_arwStackMeasure (torusNeighbors_nonempty d L) lam
  refine Measure.ext_of_singleton fun ψ ↦ ?_
  rw [wakeStationaryLaw_def, measure_finset_sum_apply, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton ψ),
    Set.indicator_apply, Set.mem_singleton_iff]
  by_cases hψ : freeConfigCount ψ = m
  · rw [Finset.sum_eq_single ⟨ψ, hψ⟩ (fun φ _ hne ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ (hne (Subtype.ext h)).elim, mul_zero])
      fun h ↦ (h (Finset.mem_univ _)).elim]
    simp only [↓reduceIte, Pi.one_apply, mul_one]
    have hrow : wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m ⟨ψ, hψ⟩ =
        ∑ φ : FixedCountConfig (Fin d → ZMod L) m,
          wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m φ *
            (torusSleepLaw d L lam (wakeOperator φ.1)).real {ψ} := by
      have hs := (congrFun hstat ⟨ψ, hψ⟩).symm; rw [Matrix.vecMul, dotProduct] at hs
      exact hs.trans (Finset.sum_congr rfl fun φ _ ↦ by
        rw [wakeMatrix_apply, ← torusSleepLaw_real_singleton])
    rw [hrow, ENNReal.ofReal_sum_of_nonneg fun φ _ ↦ mul_nonneg (hprob.nonneg φ) measureReal_nonneg]
    exact Finset.sum_congr rfl fun φ _ ↦ by
      rw [ENNReal.ofReal_mul (hprob.nonneg φ), Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [Finset.sum_eq_zero fun φ _ ↦ by simp [show φ.1 ≠ ψ from fun h ↦ hψ (h ▸ φ.2)]]
    symm; refine Finset.sum_eq_zero fun φ _ ↦ ?_
    have hstab := ae_stabilizesOn_univ_of_sum_le_card (torusNeighbors_nonempty d L)
      (isAdjConnected_torusNeighbors d L) hlam
      (by rw [sum_initConfig_wakeOperator, φ.2]; exact hm_card)
    have h0 : torusSleepLaw d L lam (wakeOperator φ.1) {ψ} = 0 := by
      rw [torusSleepLaw_def, Measure.map_apply (measurable_decide_sleepField d L _)
        (measurableSet_singleton ψ)]
      refine measure_mono_null (t := {ω | ¬ StabilizesOn Finset.univ ω
        (initConfig (wakeOperator φ.1))}) ?_ (ae_iff.mp hstab)
      intro ω hω hstab_ω; have hcnt := freeConfigCount_freeTerminalBool_of_stabilizesOn hstab_ω
      rw [show freeTerminalBool (initConfig (wakeOperator φ.1)) ω = ψ from funext fun x ↦ by
          rw [freeTerminalBool_initConfig_eq_decide_sleepField]; exact congrFun hω x,
        sum_initConfig_wakeOperator, φ.2] at hcnt
      exact hψ hcnt
    rw [h0, mul_zero]

end WakeChain

/-! ### 6. Conjecture 22, Conjecture 23, implication -/

section DenseToFreeWake

/-- **Total-variation equivalence of free and wake stationary laws** (`\label{c.freewake}`,
Conjecture 22): for every `ζ ∈ (ζ_c, 1]`, `d_TV(ν_{L,ζ}, \tilde{ν}_{L,ζ}) → 0` as `L → ∞`. -/
@[expose] def FreeWakeTvEquivalenceProp (d : ℕ) (lam : ℝ) : Prop :=
  ∀ ζ : ℝ, arwCriticalDensity d lam < ζ → ζ ≤ 1 → Tendsto (fun L : ℕ ↦
    if hL : 2 ≤ L then have : NeZero L := ⟨by omega⟩
      probTvDist (wakeStationaryLaw d L lam ⌊ζ * ((L : ℝ) ^ d)⌋₊)
        (torusFreeChainLaw d L lam ⌊ζ * ((L : ℝ) ^ d)⌋₊)
    else 0) atTop (𝓝 0)
/-- **Dense stabilized configurations are hard to distinguish** (`\label{c.dense}`, Conjecture 23):
canonical torus formulation `ARWDenseIndistinguishableConjecture d lam`. -/
@[expose] def DenseStabilizedIndistinguishableProp (d : ℕ) (lam : ℝ) : Prop :=
  ARWDenseIndistinguishableConjecture d lam
/-- Definitional expansion of `DenseStabilizedIndistinguishableProp`. -/
theorem denseStabilizedIndistinguishableProp_def (d : ℕ) (lam : ℝ) :
    DenseStabilizedIndistinguishableProp d lam = ARWDenseIndistinguishableConjecture d lam := rfl
private lemma probTvDist_convex_mixture_le {E I J : Type*} [MeasurableSpace E] [Fintype I]
    [Fintype J] (a : I → ℝ) (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : ∑ i : I, a i = 1)
    (b : J → ℝ) (hb_nn : ∀ j, 0 ≤ b j) (hb_sum : ∑ j : J, b j = 1) (μ : I → Measure E)
    (ν : J → Measure E) [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (ν j)]
    {ε : ℝ} (hε : 0 ≤ ε) (hpair : ∀ i j, probTvDist (μ i) (ν j) ≤ ε) :
    probTvDist (∑ i : I, ENNReal.ofReal (a i) • μ i) (∑ j : J, ENNReal.ofReal (b j) • ν j) ≤ ε := by
  have _ := isProbabilityMeasure_ofReal_sum a ha_nn ha_sum μ
  have _ := isProbabilityMeasure_ofReal_sum b hb_nn hb_sum ν
  rw [probTvDist_eq_iSup_abs_measureReal_sub]; refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB, measureReal_ofReal_sum a ha_nn μ B, measureReal_ofReal_sum b hb_nn ν B]
    have hdiff : ∑ i : I, a i * (μ i).real B - ∑ j : J, b j * (ν j).real B =
        ∑ i : I, ∑ j : J, a i * b j * ((μ i).real B - (ν j).real B) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [mul_right_comm (a i) _ ((μ i).real B), ← Finset.mul_sum, hb_sum, mul_one]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.sum_mul, ha_sum, one_mul]
    rw [hdiff]; calc |∑ i : I, ∑ j : J, a i * b j * ((μ i).real B - (ν j).real B)|
        ≤ ∑ i : I, ∑ j : J, a i * b j * |(μ i).real B - (ν j).real B| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (ha_nn i) (hb_nn j))]))
      _ ≤ ∑ i : I, ∑ j : J, a i * b j * ε := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left ((abs_measureReal_sub_le_probTvDist (μ i) (ν j) hB).trans
            (hpair i j)) (mul_nonneg (ha_nn i) (hb_nn j))
      _ = ε := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hb_sum, mul_one, ha_sum, one_mul]
  · simp [hB, hε]
/-- **Paper implication `\label{c.dense} → \label{c.freewake}`** (Section 7, line 580):
dense indistinguishability implies total-variation equivalence of the wake stationary law and the
free chain law in the supercritical regime `ζ > ζ_c`. -/
theorem freeWakeTvEquivalence_of_denseIndistinguishable (d : ℕ) [NeZero d] {lam : ℝ}
    (hlam : 0 < lam) (hdense : DenseStabilizedIndistinguishableProp d lam) :
    FreeWakeTvEquivalenceProp d lam := by
  rw [denseStabilizedIndistinguishableProp_def, arwDenseIndistinguishableConjecture_iff] at hdense
  intro ζ hζ_gt hζ_le; rw [Metric.tendsto_atTop]; intro ε hε
  let ζ' : ℝ := (arwCriticalDensity d lam + ζ) / 2
  have hζ'_gt : arwCriticalDensity d lam < ζ' := by dsimp [ζ']; linarith
  have hζ'_lt : ζ' < ζ := by dsimp [ζ']; linarith
  obtain ⟨L₀, hL₀⟩ := hdense ζ' hζ'_gt (hζ'_lt.le.trans hζ_le) (ε / 2) (half_pos hε)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp ((Tendsto.const_mul_atTop (sub_pos.mpr hζ'_lt)
    ((tendsto_pow_atTop (NeZero.ne d)).comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1)
  refine ⟨max (max L₀ L₁) 2, fun L hL ↦ ?_⟩
  have h2L : 2 ≤ L := (le_max_right _ _).trans hL; let _ : NeZero L := ⟨by omega⟩
  rw [dite_eq_left h2L, Real.dist_eq, sub_zero, abs_of_nonneg (probTvDist_nonneg _ _)]
  set m : ℕ := ⌊ζ * ((L : ℝ) ^ d)⌋₊
  have hm_le_Ld : m ≤ L ^ d := Nat.floor_le_of_le <|
    (mul_le_mul_of_nonneg_right hζ_le (by positivity)).trans_eq (by simp)
  have hm_ge_ζ' : ζ' * ((L : ℝ) ^ d) ≤ (m : ℝ) := by
    have h1 := hL₁ L ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
    change 1 ≤ (ζ - ζ') * (L : ℝ) ^ d at h1
    have hlt := Nat.lt_floor_add_one (ζ * ((L : ℝ) ^ d)); linarith
  have hprob_wake := isProbDist_torusWake d L hlam hm_le_Ld
  let b : (Fin m → (Fin d → ZMod L)) → ℝ := fun _ ↦ ((L ^ d : ℝ) ^ m)⁻¹
  have hLd_pos : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (by positivity) d
  have hfree : torusFreeChainLaw d L lam m = ∑ v : Fin m → (Fin d → ZMod L), ENNReal.ofReal (b v) •
      torusSleepLaw d L lam (fun x ↦ (Finset.univ.filter fun j : Fin m ↦ v j = x).card) := by
    rw [torusFreeChainLaw_eq_average_torusSleepLaw d L hlam hm_le_Ld]
    refine Finset.sum_congr rfl fun v _ ↦ congrArg (· • _) ?_
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hLd_pos m), ENNReal.ofReal_pow hLd_pos.le,
      ENNReal.ofReal_pow (Nat.cast_nonneg L), ENNReal.ofReal_natCast]
  have hb_sum : ∑ v : Fin m → (Fin d → ZMod L), b v = 1 := by
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero m (pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))))
  rw [wakeStationaryLaw_eq_mixture_torusSleepLaw d L hlam hm_le_Ld, hfree]
  refine lt_of_le_of_lt (probTvDist_convex_mixture_le _ hprob_wake.nonneg hprob_wake.sum_eq_one b
    (fun _ ↦ by positivity) hb_sum _ _ (half_pos hε).le fun φ v ↦ ?_) (half_lt_self hε)
  have hsum1 : ∑ x : Fin d → ZMod L, wakeOperator φ.1 x = m := by rw [sum_wakeOperator_eq, φ.2]
  exact (hL₀ L ((le_max_left _ _).trans ((le_max_left _ _).trans hL)) h2L (wakeOperator φ.1) _
    (hsum1.trans (sum_vertexCountProfile v).symm)
    (by rwa [← Nat.cast_sum, hsum1]) (by rwa [hsum1])).le

end DenseToFreeWake

/-! ### 7. Conjecture 24, torus shift invariance, and `t_mix = 1` -/

section WakeMixing

/-- Per-starting-state total-variation mixing time `inf {t : ℕ | d_TV(δ_φ P^t, π) ≤ ε}`. -/
@[expose] noncomputable def stateMixingTime {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) (φ : S) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | tvDistVec ((fun ψ ↦ if ψ = φ then (1 : ℝ) else 0) ᵥ* P ^ t) π ≤ ε}
/-- Definitional expansion of `stateMixingTime`. -/
theorem stateMixingTime_def {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) (φ : S) (ε : ℝ) : stateMixingTime P π φ ε =
      sInf {t : ℕ | tvDistVec ((fun ψ ↦ if ψ = φ then (1 : ℝ) else 0) ᵥ* P ^ t) π ≤ ε} := rfl
private lemma stateMixingTime_le_of_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} {φ : S} {ε : ℝ} {t : ℕ}
    (ht : tvDistVec ((fun ψ ↦ if ψ = φ then (1 : ℝ) else 0) ᵥ* P ^ t) π ≤ ε) :
    stateMixingTime P π φ ε ≤ t := Nat.sInf_le ht
private lemma stateMixingTime_eq_one_of_bounds {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} {φ : S} {ε : ℝ}
    (h0 : ε < tvDistVec (fun ψ ↦ if ψ = φ then (1 : ℝ) else 0) π) (h1 : tvDistVec (P φ) π ≤ ε) :
    stateMixingTime P π φ ε = 1 := by
  have hrow : (fun ψ ↦ if ψ = φ then (1 : ℝ) else 0) ᵥ* P ^ 1 = P φ := by
    ext ψ; simp [pow_one, Matrix.vecMul, dotProduct]
  have hne0 : stateMixingTime P π φ ε ≠ 0 := fun hzero ↦ by
    have h1mem : 1 ∈ {t : ℕ | tvDistVec ((fun ψ ↦ if ψ = φ then (1 : ℝ) else 0) ᵥ* P ^ t) π ≤ ε} :=
      by simpa only [Set.mem_ofPred_eq, hrow] using h1
    have hmem : tvDistVec ((fun ψ ↦ if ψ = φ then (1 : ℝ) else 0) ᵥ*
        P ^ stateMixingTime P π φ ε) π ≤ ε := Nat.sInf_mem ⟨1, h1mem⟩
    rw [hzero, pow_zero, Matrix.vecMul_one] at hmem; linarith
  exact Nat.le_antisymm (stateMixingTime_le_of_le (hrow ▸ h1)) (Nat.pos_of_ne_zero hne0)
/-- **Slow-to-fast mixing transition for the wake Markov chain** (`\label{c.slowfastwake}`,
Conjecture 24): for `ζ > ζ_c` (`1 ≤ m < L^d`) the per-state mixing time is `1`, while for
`0 < ζ < ζ_c` it is `Ω(L^2)`. -/
@[expose] def WakeSlowFastMixingProp (d : ℕ) (lam : ℝ) : Prop :=
  (∀ ζ₀ : ℝ, arwCriticalDensity d lam < ζ₀ → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L → ∀ m : ℕ, m < L ^ d →
      ζ₀ * ((L : ℝ) ^ d) ≤ (m : ℝ) → ∀ φ : FixedCountConfig (Fin d → ZMod L) m,
        stateMixingTime (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m)
          (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m) φ ε = 1) ∧
  (∀ ζ₁ : ℝ, 0 < ζ₁ → ζ₁ < arwCriticalDensity d lam → ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ,
    ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ ζ₁ * ((L : ℝ) ^ d) →
      ∀ φ : FixedCountConfig (Fin d → ZMod L) m, c * ((L : ℝ) ^ 2) ≤
        (stateMixingTime (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m)
          (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m) φ (1 / 4) : ℝ))
private lemma tvDistVec_wakeMatrix_row_le_probTvDist {V : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) {lam : ℝ} {m : ℕ} (φ ψ : FixedCountConfig V m) :
    tvDistVec (wakeMatrix V adj lam m φ) (wakeMatrix V adj lam m ψ) ≤ probTvDist
      ((arwStackMeasure adj lam).map (freeTerminalBool (initConfig (wakeOperator φ.1))))
      ((arwStackMeasure adj lam).map (freeTerminalBool (initConfig (wakeOperator ψ.1)))) := by
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have hmφ := measurable_freeTerminalBool (initConfig (wakeOperator φ.1))
  have hmψ := measurable_freeTerminalBool (initConfig (wakeOperator ψ.1))
  have _ : IsProbabilityMeasure
      ((arwStackMeasure adj lam).map (freeTerminalBool (initConfig (wakeOperator φ.1)))) :=
    Measure.isProbabilityMeasure_map_iff hmφ.aemeasurable |>.mpr inferInstance
  have _ : IsProbabilityMeasure
      ((arwStackMeasure adj lam).map (freeTerminalBool (initConfig (wakeOperator ψ.1)))) :=
    Measure.isProbabilityMeasure_map_iff hmψ.aemeasurable |>.mpr inferInstance
  rw [probTvDist_def, MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, tvDistVec_apply]
  let g : (V → Bool) → ℝ := fun χ ↦
    |((arwStackMeasure adj lam).map (freeTerminalBool (initConfig (wakeOperator φ.1)))).real {χ} -
      ((arwStackMeasure adj lam).map (freeTerminalBool (initConfig (wakeOperator ψ.1)))).real {χ}|
  have hsub : ∑ χ : FixedCountConfig V m,
      |wakeMatrix V adj lam m φ χ - wakeMatrix V adj lam m ψ χ| ≤ ∑ χ : V → Bool, g χ := by
    simp_rw [show ∀ χ : FixedCountConfig V m,
        |wakeMatrix V adj lam m φ χ - wakeMatrix V adj lam m ψ χ| = g χ.1 from fun χ ↦ by
      simp only [g, wakeMatrix_apply, Measure.real_def,
        Measure.map_apply hmφ (measurableSet_singleton _),
        Measure.map_apply hmψ (measurableSet_singleton _)]; rfl]
    rw [← Finset.sum_image (f := g) (fun a _ b _ hab ↦ Subtype.val_injective hab)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  linarith
private def arwTorusShift {d L : ℕ} (h : Fin d → ZMod L)
    (ω : ARWStack (Fin d → ZMod L)) : ARWStack (Fin d → ZMod L) :=
  ⟨fun x k ↦ ω.move (x + h) k - h, fun x k ↦ ω.sleep (x + h) k⟩
private lemma measurePreserving_arwTorusShift (d L : ℕ) [NeZero d] [NeZero L] (lam : ℝ)
    (h : Fin d → ZMod L) : MeasurePreserving (arwTorusShift h)
      (arwStackMeasure (torusNeighbors d L) lam) (arwStackMeasure (torusNeighbors d L) lam) := by
  let _ : MeasurableAdd (Fin d → ZMod L) := ⟨fun _ ↦ .of_discrete, fun _ ↦ .of_discrete⟩
  have _ := isProbabilityMeasure_siteMoveStackMeasure (torusNeighbors_nonempty d L 0)
  let ρ := (siteMoveStackMeasure (torusNeighbors d L) 0).prod (siteSleepStackMeasure lam)
  have hmp_e := measurePreserving_arwStackIncrementEquiv (torusNeighbors_nonempty d L)
    (torusNeighbors_add d L) lam
  have hconj : arwTorusShift h = (arwStackIncrementEquiv (Fin d → ZMod L)).symm ∘
      (fun (f : (Fin d → ZMod L) → (ℕ → Fin d → ZMod L) × (ℕ → ℕ)) x ↦ f (x + h)) ∘
      arwStackIncrementEquiv (Fin d → ZMod L) := by
    funext ω; refine ARWStack.ext (funext fun x ↦ funext fun k ↦ ?_) rfl
    simp only [Function.comp_apply, arwStackIncrementEquiv_symm_move, arwStackIncrementEquiv_apply,
      arwTorusShift]; abel
  have hmp_shift : MeasurePreserving
      (fun (f : (Fin d → ZMod L) → (ℕ → Fin d → ZMod L) × (ℕ → ℕ)) x ↦ f (x + h))
      (Measure.infinitePi fun _ ↦ ρ) (Measure.infinitePi fun _ ↦ ρ) :=
    ⟨Measurable.of_eval fun x ↦ measurable_pi_apply (x + h),
      Measure.map_infinitePi_infinitePi_of_inj (add_left_injective h)⟩
  rw [hconj]; exact hmp_e.symm.comp (hmp_shift.comp hmp_e)
private lemma toppleOn_and_isLegalSeq_torusShift {d L : ℕ} [NeZero L] (h : Fin d → ZMod L)
    (η : (Fin d → ZMod L) → ARWState) (ω : ARWStack (Fin d → ZMod L)) (α : List (Fin d → ZMod L)) :
    (∀ z, toppleOn Finset.univ (arwTorusShift h ω) (fun x ↦ η (x + h)) α z =
      toppleOn Finset.univ ω η (α.map (· + h)) (z + h)) ∧
    (IsLegalSeq Finset.univ (arwTorusShift h ω) (fun x ↦ η (x + h)) α ↔
      IsLegalSeq Finset.univ ω η (α.map (· + h))) := by
  have hwo (β : List (Fin d → ZMod L)) (x : Fin d → ZMod L) :
      wordOdom (β.map (· + h)) (x + h) = wordOdom β x := by
    induction β with | nil => simp | cons y γ ih => simp [wordOdom_cons, ih]
  have hadd_eq (a b : Fin d → ZMod L) : a + h = b + h ↔ a = b := ⟨add_right_cancel, (· ▸ rfl)⟩
  induction α with
  | nil => exact ⟨fun z ↦ by simp [toppleOn_nil, restrictConfig_apply], by simp⟩
  | cons x β ih =>
    rcases ih with ⟨htop, hleg⟩; have hs : (arwTorusShift h ω).sleep x = ω.sleep (x + h) := rfl
    refine ⟨fun z ↦ ?_, by simp [hleg, htop x]⟩
    simp only [List.map_cons, toppleOn_cons, restrictConfig_apply, Finset.mem_univ, ↓reduceIte, hwo]
    cases h0 : flatInstr (ω.move (x + h)) (ω.sleep (x + h)) (wordOdom β x) with
    | sleep =>
      rw [(flatInstr_eq_sleep_iff _ _ _).mpr <|
          by rw [hs]; exact (flatInstr_eq_sleep_iff _ _ _).mp h0,
        applyInstr_sleep, applyInstr_sleep, sleepTrans_apply, sleepTrans_apply]
      by_cases hzx : z = x <;> simp [hzx, htop, hadd_eq]
    | move y =>
      have hfm : flatInstr ((arwTorusShift h ω).move x) ((arwTorusShift h ω).sleep x)
          (wordOdom β x) = .move (y - h) := by
        rcases (flatInstr_eq_move_iff _ _ _ _).mp h0 with ⟨hge, hy⟩
        rw [flatInstr_eq_move_iff, hs]; exact ⟨hge, by simp [arwTorusShift, hy]⟩
      rw [hfm, applyInstr_move, applyInstr_move, moveTrans_apply, moveTrans_apply]
      have hsub_eq (w : Fin d → ZMod L) : (if w = x then
            (toppleOn Finset.univ (arwTorusShift h ω) (fun x ↦ η (x + h)) β x).subActive
          else toppleOn Finset.univ (arwTorusShift h ω) (fun x ↦ η (x + h)) β w) =
          if w + h = x + h then (toppleOn Finset.univ ω η (β.map (· + h)) (x + h)).subActive
          else toppleOn Finset.univ ω η (β.map (· + h)) (w + h) := by
        by_cases e : w = x <;> simp [e, htop, hadd_eq]
      by_cases e2 : z = y - h
      · rw [ite_eq_left e2, ite_eq_left (by simp [e2] : z + h = y)]
        have h1 := hsub_eq z; rw [e2, sub_add_cancel] at h1; exact congrArg ARWState.addActive h1
      · rw [ite_eq_right e2, ite_eq_right (fun eq ↦ e2 (eq_sub_of_add_eq eq)), hsub_eq z]
private lemma freeTerminalBool_torusShift {d L : ℕ} [NeZero L] (h : Fin d → ZMod L)
    (η : (Fin d → ZMod L) → ARWState) (ω : ARWStack (Fin d → ZMod L)) :
    freeTerminalBool (fun x ↦ η (x + h)) (arwTorusShift h ω) =
      fun x ↦ freeTerminalBool η ω (x + h) := by
  by_cases hstab : StabilizesOn Finset.univ ω η
  · rcases (stabilizesOn_iff Finset.univ ω η).mp hstab with ⟨β, hβ⟩
    have hmap : (β.map (· - h)).map (· + h) = β := by simp [List.map_map, Function.comp_def]
    have hbr := toppleOn_and_isLegalSeq_torusShift h η ω (β.map (· - h))
    have hstab' : IsStabilizingSeq Finset.univ (arwTorusShift h ω) (fun x ↦ η (x + h))
        (β.map (· - h)) := (isStabilizingSeq_iff _ _ _ _).mpr
      ⟨hbr.2.mpr (by rw [hmap]; exact hβ.1), (isStableOn_iff _ _).mpr fun z _ ↦ by
        rw [hbr.1, hmap]; exact (isStableOn_iff _ _).mp hβ.2 (z + h) (Finset.mem_univ _)⟩
    ext x; simp only [freeTerminalBool_apply, terminalBoolConfig_apply,
      terminalStateConfig_eq_of_isStabilizingSeq hstab',
      terminalStateConfig_eq_of_isStabilizingSeq hβ, hbr.1, hmap]
  · have hstab' : ¬ StabilizesOn Finset.univ (arwTorusShift h ω) (fun x ↦ η (x + h)) := by
      intro hs; rcases (stabilizesOn_iff Finset.univ _ _).mp hs with ⟨α, hα⟩
      have hbr := toppleOn_and_isLegalSeq_torusShift h η ω α
      exact hstab ((stabilizesOn_iff Finset.univ ω η).mpr ⟨α.map (· + h),
        (isStabilizingSeq_iff _ _ _ _).mpr ⟨hbr.2.mp hα.1, (isStableOn_iff _ _).mpr fun z _ ↦ by
          have hz := (isStableOn_iff _ _).mp hα.2 (z - h) (Finset.mem_univ _)
          rwa [hbr.1, sub_add_cancel] at hz⟩⟩)
    ext x; simp only [freeTerminalBool_apply, terminalBoolConfig_apply,
      terminalStateConfig_of_not_stabilizesOn hstab', terminalStateConfig_of_not_stabilizesOn hstab,
      restrictConfig_apply, Finset.mem_univ, ↓reduceIte]
private lemma freeConfigCount_shift {d L : ℕ} [NeZero L] (h : Fin d → ZMod L)
    (φ : (Fin d → ZMod L) → Bool) : freeConfigCount (fun x ↦ φ (x + h)) = freeConfigCount φ := by
  rw [freeConfigCount_def, freeConfigCount_def, Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv (Equiv.addRight h) _ _ fun _ ↦ rfl
private def shiftFixedEquiv {d L : ℕ} [NeZero L] (m : ℕ) (h : Fin d → ZMod L) :
    FixedCountConfig (Fin d → ZMod L) m ≃ FixedCountConfig (Fin d → ZMod L) m where
  toFun φ := ⟨fun x ↦ φ.1 (x + h), (freeConfigCount_shift h φ.1).trans φ.2⟩
  invFun φ := ⟨fun x ↦ φ.1 (x + (-h)), (freeConfigCount_shift (-h) φ.1).trans φ.2⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (funext fun _ ↦ by simp)
private lemma wakeMatrix_shiftFixedEquiv {d L : ℕ} [NeZero d] [NeZero L] (lam : ℝ) (m : ℕ)
    (h : Fin d → ZMod L) (φ ψ : FixedCountConfig (Fin d → ZMod L) m) :
    wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m (shiftFixedEquiv m h φ)
        (shiftFixedEquiv m h ψ) =
      wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m φ ψ := by
  rw [wakeMatrix_apply, wakeMatrix_apply]
  have hset : {ω : ARWStack (Fin d → ZMod L) |
      freeTerminalBool (initConfig (wakeOperator (shiftFixedEquiv m h φ).1)) ω =
        (shiftFixedEquiv m h ψ).1} =
      (arwTorusShift (-h)) ⁻¹' {ω | freeTerminalBool (initConfig (wakeOperator φ.1)) ω = ψ.1} := by
    ext ω
    have hlhs : freeTerminalBool (fun x ↦ initConfig (wakeOperator φ.1) (x + h)) ω = fun x ↦
        freeTerminalBool (initConfig (wakeOperator φ.1)) (arwTorusShift (-h) ω) (x + h) := by
      conv_lhs => rw [show ω = arwTorusShift h (arwTorusShift (-h) ω) from ARWStack.ext
        (funext fun _ ↦ funext fun _ ↦ by simp [arwTorusShift])
        (funext fun _ ↦ funext fun _ ↦ by simp [arwTorusShift])]
      exact freeTerminalBool_torusShift h (initConfig (wakeOperator φ.1)) (arwTorusShift (-h) ω)
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq,
      show initConfig (wakeOperator (shiftFixedEquiv m h φ).1) =
        fun x ↦ initConfig (wakeOperator φ.1) (x + h) from rfl, hlhs]
    exact ⟨fun heq ↦ funext fun x ↦ by simpa [shiftFixedEquiv] using congrFun heq (x - h),
      fun heq ↦ funext fun x ↦ by simpa [shiftFixedEquiv] using congrFun heq (x + h)⟩
  rw [hset, Measure.real_def, Measure.real_def]
  exact congrArg ENNReal.toReal ((measurePreserving_arwTorusShift d L lam (-h)).measure_preimage
    ((measurable_freeTerminalBool _ (measurableSet_singleton ψ.1)).nullMeasurableSet))

private lemma wakeStationaryVec_shift {d L : ℕ} [NeZero d] [NeZero L] {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm : m ≤ L ^ d) (h : Fin d → ZMod L)
    (φ : FixedCountConfig (Fin d → ZMod L) m) :
    wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m (shiftFixedEquiv m h φ) =
      wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m φ := by
  let π := wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m
  have hstat' : IsStationaryMeasure (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m)
      (fun ψ ↦ π (shiftFixedEquiv m h ψ)) := by
    ext ψ; rw [Matrix.vecMul, dotProduct, ← (shiftFixedEquiv m (-h)).sum_comp]
    have hc (χ : FixedCountConfig (Fin d → ZMod L) m) :
        shiftFixedEquiv m h (shiftFixedEquiv m (-h) χ) = χ :=
      Subtype.ext (funext fun x ↦ by simp [shiftFixedEquiv])
    refine (Finset.sum_congr rfl fun χ _ ↦ ?_).trans
      (congrFun (isStat_torusWake d L hlam hm) (shiftFixedEquiv m h ψ))
    have h2 := (wakeMatrix_shiftFixedEquiv lam m h (shiftFixedEquiv m (-h) χ) ψ).symm
    rw [hc χ] at h2; rw [congrArg π (hc χ), h2]
  exact congrFun (eq_wakeStationaryVec_of_isStationary (torusNeighbors_nonempty d L)
    (isAdjConnected_torusNeighbors d L) hlam ((card_torus d L).symm ▸ hm)
    ((isProbDist_torusWake d L hlam hm).comp_equiv (shiftFixedEquiv m h)) hstat') φ
private lemma wakeStationaryVec_le_half_of_lt_card {d L : ℕ} [NeZero d] [NeZero L] {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < L ^ d)
    (φ : FixedCountConfig (Fin d → ZMod L) m) :
    wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m φ ≤ 1 / 2 := by
  have hprob := isProbDist_torusWake d L hlam hm2.le
  obtain ⟨x₀, hx₀⟩ : ∃ x, φ.1 x = true := by_contra fun h ↦ by
    push Not at h; have h0 := φ.2
    rw [show φ.1 = fun _ ↦ false from funext fun x ↦ Bool.eq_false_iff.mpr (h x),
      freeConfigCount_false] at h0; omega
  obtain ⟨y₀, hy₀⟩ : ∃ y, φ.1 y = false := by_contra fun h ↦ by
    push Not at h; have hc := φ.2
    rw [show φ.1 = fun _ ↦ true from funext fun y ↦ Bool.eq_true_of_not_eq_false (h y),
      freeConfigCount_true, card_torus] at hc; omega
  have hne : shiftFixedEquiv m (x₀ - y₀) φ ≠ φ := fun heq ↦ by
    have hval := congrFun (congrArg Subtype.val heq) y₀
    simp only [shiftFixedEquiv, Equiv.coe_fn_mk, add_sub_cancel, hx₀, hy₀] at hval; cases hval
  have hpair : wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m φ +
      wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m
        (shiftFixedEquiv m (x₀ - y₀) φ) ≤ 1 := by
    rw [← hprob.sum_eq_one, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ φ)]
    linarith [Finset.single_le_sum (fun χ _ ↦ hprob.nonneg χ)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
  linarith [wakeStationaryVec_shift hlam hm2.le (x₀ - y₀) φ]
private lemma tvDistVec_delta_eq_one_sub {S : Type*} [Fintype S] [DecidableEq S]
    {π : S → ℝ} (hπ : IsProbDist π) (φ : S) :
    tvDistVec (fun ψ ↦ if ψ = φ then (1 : ℝ) else 0) π = 1 - π φ := by
  rw [tvDistVec_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ φ),
    Finset.sum_congr rfl fun ψ hψ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hψ).1 h).elim,
        zero_sub, abs_neg, abs_of_nonneg (hπ.nonneg ψ)]]
  simp only [↓reduceIte]
  have h1 := hπ.sum_eq_one ▸ Finset.add_sum_erase Finset.univ π (Finset.mem_univ φ)
  rw [abs_of_nonneg (sub_nonneg.mpr (hπ.le_one φ))]; linarith
private lemma wakeMatrix_row_tvDistVec_pi_le (d : ℕ) [NeZero d] {lam : ℝ} (hlam : 0 < lam)
    (hdense : DenseStabilizedIndistinguishableProp d lam) {ζ₀ ε : ℝ}
    (hζ₀ : arwCriticalDensity d lam < ζ₀) (hε0 : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L → ∀ m : ℕ, m ≤ L ^ d →
      ζ₀ * ((L : ℝ) ^ d) ≤ (m : ℝ) → ∀ φ : FixedCountConfig (Fin d → ZMod L) m,
        tvDistVec (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m φ)
          (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m) ≤ ε := by
  rw [denseStabilizedIndistinguishableProp_def, arwDenseIndistinguishableConjecture_iff] at hdense
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 2 ≤ L → ∀ m : ℕ, m ≤ L ^ d →
      ζ₀ * ((L : ℝ) ^ d) ≤ (m : ℝ) → ∀ φ ψ : FixedCountConfig (Fin d → ZMod L) m,
        tvDistVec (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m φ)
          (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m ψ) ≤ ε := by
    by_cases hζ₀_le1 : ζ₀ ≤ 1
    · obtain ⟨L₀, hL₀⟩ := hdense ζ₀ hζ₀ hζ₀_le1 ε hε0
      refine ⟨L₀, fun L _ hL0 hL2 m _ hm_ge φ ψ ↦ ?_⟩
      have hsum1 : ∑ x : Fin d → ZMod L, wakeOperator φ.1 x = m := by rw [sum_wakeOperator_eq, φ.2]
      have hsum2 : ∑ x : Fin d → ZMod L, wakeOperator ψ.1 x = m := by rw [sum_wakeOperator_eq, ψ.2]
      have htv := hL₀ L hL0 hL2 (wakeOperator φ.1) (wakeOperator ψ.1) (hsum1.trans hsum2.symm)
        (by rwa [← Nat.cast_sum, hsum1]) (by rwa [hsum1])
      have htv_eq (χ : FixedCountConfig (Fin d → ZMod L) m) :
          (arwStackMeasure (torusNeighbors d L) lam).map
            (freeTerminalBool (initConfig (wakeOperator χ.1))) =
            torusSleepLaw d L lam (wakeOperator χ.1) := by
        rw [torusSleepLaw_def]; congr 1; ext ω x
        exact freeTerminalBool_initConfig_eq_decide_sleepField (wakeOperator χ.1) ω x
      have hrow := tvDistVec_wakeMatrix_row_le_probTvDist (torusNeighbors_nonempty d L)
        (lam := lam) φ ψ
      rw [htv_eq φ, htv_eq ψ] at hrow; exact hrow.trans htv.le
    · refine ⟨1, fun L _ _ _ m hm_le hm_ge _ _ ↦ ?_⟩; exfalso
      have hLd_pos : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) d
      have hm_le_r : (m : ℝ) ≤ (L : ℝ) ^ d := by exact_mod_cast hm_le
      linarith [mul_lt_mul_of_pos_right (not_le.mp hζ₀_le1) hLd_pos]
  refine ⟨L₀, fun L _ hL m hm_le hm_ge φ ↦ ?_⟩
  let P := wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m
  let π := wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m
  have hprob := isProbDist_torusWake d L hlam hm_le
  have hstat : π ᵥ* P = π := isStat_torusWake d L hlam hm_le
  rw [tvDistVec_comm]; change tvDistVec π (P φ) ≤ ε; rw [← hstat]
  calc tvDistVec (π ᵥ* P) (P φ) ≤ ∑ ψ, π ψ * tvDistVec (P ψ) (P φ) :=
        Matrix.tvDistVec_vecMul_le_sum P (P φ) hprob
    _ ≤ ∑ ψ, π ψ * ε := Finset.sum_le_sum fun ψ _ ↦ mul_le_mul_of_nonneg_left
        (hL₀ L ((le_max_left L₀ 2).trans hL) ((le_max_right L₀ 2).trans hL) m hm_le hm_ge ψ φ)
        (hprob.nonneg ψ)
    _ = ε := by rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul]
private lemma one_le_of_supercrit {d L m : ℕ} [NeZero L] {lam ζ₀ : ℝ}
    (hζ₀ : arwCriticalDensity d lam < ζ₀) (hm_ge : ζ₀ * ((L : ℝ) ^ d) ≤ (m : ℝ)) : 1 ≤ m :=
  Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos
    (lt_of_le_of_lt (arwCriticalDensity_nonneg d lam) hζ₀)
    (pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) d)) hm_ge))
/-- **Paper implication `\label{c.dense} →` supercritical mixing time `1`** (Section 7,
line 606): assuming `DenseStabilizedIndistinguishableProp d lam`, for every `ζ₀ > ζ_c` and
`ε ∈ (0, 1 / 2)`, sufficiently large tori with `ζ₀ L^d ≤ m < L^d` have mixing time `= 1`. -/
theorem wakeFastMixing_of_denseIndistinguishable (d : ℕ) [NeZero d] {lam : ℝ}
    (hlam : 0 < lam) (hdense : DenseStabilizedIndistinguishableProp d lam) :
    ∀ ζ₀ : ℝ, arwCriticalDensity d lam < ζ₀ → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L → ∀ m : ℕ, m ≤ L ^ d →
        ζ₀ * ((L : ℝ) ^ d) ≤ (m : ℝ) → ∀ φ : FixedCountConfig (Fin d → ZMod L) m,
          stateMixingTime (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m)
            (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m) φ ε ≤ 1 ∧
            (m < L ^ d → stateMixingTime (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m)
              (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m) φ ε = 1) := by
  intro ζ₀ hζ₀ ε hε0 _; obtain ⟨L₀, hL₀⟩ := wakeMatrix_row_tvDistVec_pi_le d hlam hdense hζ₀ hε0
  refine ⟨L₀, fun L _ hL m hm_le hm_ge φ ↦ ?_⟩
  have hPφ_le := hL₀ L hL m hm_le hm_ge φ
  have hrow1 : (fun ψ ↦ if ψ = φ then (1 : ℝ) else 0) ᵥ*
      (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m) ^ 1 =
      wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m φ := by
    ext ψ; simp [pow_one, Matrix.vecMul, dotProduct]
  exact ⟨stateMixingTime_le_of_le (hrow1 ▸ hPφ_le), fun hm_lt ↦ stateMixingTime_eq_one_of_bounds
    (by rw [tvDistVec_delta_eq_one_sub (isProbDist_torusWake d L hlam hm_le) φ]
        linarith [wakeStationaryVec_le_half_of_lt_card hlam (one_le_of_supercrit hζ₀ hm_ge)
          hm_lt φ]) hPφ_le⟩
/-- **Uniform supercritical wake mixing time `= 1`** under `DenseStabilizedIndistinguishableProp`:
for every `ζ₀ > ζ_c` and `ε ∈ (0, 1 / 2)`, all sufficiently large tori with `ζ₀ L^d ≤ m < L^d`
satisfy `(wakeMatrix ... m).mixingTime (wakeStationaryVec ... m) ε = 1`. -/
theorem wakeMatrix_mixingTime_eq_one_of_denseIndistinguishable (d : ℕ) [NeZero d] {lam : ℝ}
    (hlam : 0 < lam) (hdense : DenseStabilizedIndistinguishableProp d lam) :
    ∀ ζ₀ : ℝ, arwCriticalDensity d lam < ζ₀ → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L →
        ∀ m : ℕ, m < L ^ d → ζ₀ * ((L : ℝ) ^ d) ≤ (m : ℝ) →
          (wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m).mixingTime
            (wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m) ε = 1 := by
  intro ζ₀ hζ₀ ε hε0 _; obtain ⟨L₀, hL₀⟩ := wakeMatrix_row_tvDistVec_pi_le d hlam hdense hζ₀ hε0
  refine ⟨L₀, fun L _ hL m hm_lt hm_ge ↦ ?_⟩
  have _ : Nonempty (FixedCountConfig (Fin d → ZMod L) m) :=
    nonempty_fixedCountConfig ((card_torus d L).symm ▸ hm_lt.le)
  let P := wakeMatrix (Fin d → ZMod L) (torusNeighbors d L) lam m
  let π := wakeStationaryVec (Fin d → ZMod L) (torusNeighbors d L) lam m
  have hmax_le1 : P.maxTvDist π 1 ≤ ε := Matrix.maxTvDist_le_of_forall hε0.le fun ν hν ↦ by
    rw [pow_one]; calc tvDistVec (ν ᵥ* P) π ≤ ∑ φ, ν φ * tvDistVec (P φ) π :=
          Matrix.tvDistVec_vecMul_le_sum P π hν
      _ ≤ ∑ φ, ν φ * ε := Finset.sum_le_sum fun φ _ ↦
          mul_le_mul_of_nonneg_left (hL₀ L hL m hm_lt.le hm_ge φ) (hν.nonneg φ)
      _ = ε := by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]
  refine Nat.le_antisymm (Matrix.mixingTime_le_of_le hmax_le1) (Nat.pos_of_ne_zero fun h0 ↦ ?_)
  obtain ⟨φ₀⟩ := ‹Nonempty (FixedCountConfig (Fin d → ZMod L) m)›
  have hle := (Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π 0 (isProbDist_ite_eq φ₀)).trans
    (h0 ▸ Matrix.maxTvDist_mixingTime_le ⟨1, hmax_le1⟩)
  rw [pow_zero, Matrix.vecMul_one,
    tvDistVec_delta_eq_one_sub (isProbDist_torusWake d L hlam hm_lt.le) φ₀] at hle
  linarith [wakeStationaryVec_le_half_of_lt_card hlam (one_le_of_supercrit hζ₀ hm_ge) hm_lt φ₀]
/-- **Joint intended-domain non-vacuity witness** on `Fin 2 → ZMod 2` (`d = 2, L = 2, lam = 1`,
`m = 2`): `FixedCountConfig` is nontrivial, `wakeMatrix` is stochastic and primitive,
`wakeStationaryVec` is strictly positive, and `freeThresholdTime f s ≤ 4` almost surely. -/
theorem exists_nontrivial_freeAndWake_witness (f : ℕ → ℝ) :
    Nontrivial (FixedCountConfig (Fin 2 → ZMod 2) 2) ∧
      IsStochasticMatrix (wakeMatrix (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1 2) ∧
      (wakeMatrix (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1 2).IsPrimitive ∧
      IsProbDist (wakeStationaryVec (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1 2) ∧
      IsStationaryMeasure (wakeMatrix (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1 2)
        (wakeStationaryVec (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1 2) ∧
      (∀ φ : FixedCountConfig (Fin 2 → ZMod 2) 2,
        0 < wakeStationaryVec (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1 2 φ) ∧
      IsProbabilityMeasure (wakeStationaryLaw 2 2 1 2) ∧
      IsProbabilityMeasure (torusFreeChainLaw 2 2 1 2) ∧
      (∀ᵐ s ∂freeChainSampleMeasure (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1,
        freeStepWalkExceeds f s 4 ∧ freeThresholdTime f s ≤ 4) := by
  have hn := torusNeighbors_nonempty 2 2; have hc := isAdjConnected_torusNeighbors 2 2
  have hcard : Fintype.card (Fin 2 → ZMod 2) = 4 := card_torus 2 2
  exact ⟨nontrivial_fixedCountConfig (by omega) (by rw [hcard]; omega),
    isStochasticMatrix_wakeMatrix hn hc one_pos (by rw [hcard]; omega),
    isPrimitive_wakeMatrix hn hc one_pos,
    isProbDist_wakeStationaryVec hn hc one_pos (by rw [hcard]; omega),
    isStationaryMeasure_wakeStationaryVec hn hc one_pos (by rw [hcard]; omega),
    wakeStationaryVec_pos hn hc one_pos (by rw [hcard]; omega),
    isProbabilityMeasure_wakeStationaryLaw 2 2 one_pos (by norm_num),
    isProbabilityMeasure_torusFreeChainLaw 2 2 1 2,
    hcard ▸ ae_freeThresholdTime_le_card (V := Fin 2 → ZMod 2) hn hc one_pos f⟩

end WakeMixing

end Papers.arxiv_2306_01698
