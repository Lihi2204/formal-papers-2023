module

public import PaperLib.Probability.Decision.FiniteHorizonMDP.HistoryPolicy
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shared Definitions for Offline Preference-Based Reinforcement Learning

Core carriers, preference models, empirical log-likelihoods, confidence sets, concentrability
coefficients, and algorithm specifications (`FREEHAND`, `FREEHAND-transition`, and
`FREEHAND-action`) for `arXiv:2305.14816v2` (*Provable Offline Preference-Based Reinforcement
Learning*).

## Main declarations

- `Papers.arxiv_2305_14816.Traj`, `bernoulliReal`, `prefPMF`, `prefPairPMF`, `prefClass`,
  `actionPrefPMF`, `actionPrefTriplePMF`, `advPrefClass`, `initClass`, `transClass`:
  trajectory spaces, Bradley–Terry–Luce / general link preference models, and conditional PMF
  classes compatible with `ProbabilityTheory.condBracketingNumber`.
- `trajSamplePMF`, `trajDatasetMeasure`, `actionStepSamplePMF`, `actionDatasetMeasure`:
  offline pairwise-comparison dataset distributions.
- `expReward`, `rewardConc`, `empRewardConc`, `empFeatureCov`, `linearConc`, `trajConc`,
  `stepConc`, `transConc`, `actionConc`: `ℝ≥0∞`-valued concentrability coefficients guarding
  zero denominators and unbounded suprema.
- `rewardLogLik`, `IsRewardMLE`, `rewardConfSet`, `rewardConfSetDirect`, `IsFreehandPolicy`:
  extended log-likelihoods (`WithBot ℝ`), MLE confidence sets, and pessimistic planning for
  trajectory-based comparison with known transitions.
- `initLogLik`, `stepLogLik`, `IsInitMLE`, `IsStepMLE`, `initConfSet`, `stepConfSet`,
  `IsFreehandUnknownPolicy`: confidence sets and pessimistic planning for unknown transitions.
- `advLogLik`, `IsAdvMLE`, `IsGreedyAdvPolicy`: action-based MLE and greedy policy extraction.

## Source correspondence

Corresponds to `preliminary.tex`, `known.tex`, `unknown.tex`, and
`action.tex` (`arXiv:2305.14816v2`).

## Formalization notes

None in definitions; see individual theorem modules and `Papers/arxiv_2305_14816/README.md`
(`## Formalization Notes`) for log-offset, clipping, and tie-breaking repairs.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2305_14816

universe u v

/-! ### 1. Trajectories, Link Preference Models, and Function Classes -/

section PreferenceModels

/-- Finite-horizon state-action trajectory of horizon `H`. -/
abbrev Traj (S : Type u) (A : Type v) (H : ℕ) : Type (max u v) := Fin H → S × A

/-- Real-parameterized Bernoulli `PMF Bool` assigning mass `p` to `true` and `1 - p` to `false`. -/
def bernoulliReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
      simp)

/-- Definitional unfolding of `bernoulliReal`. -/
lemma bernoulliReal_def (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliReal p hp =
      PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
          simp) := by
  rw [bernoulliReal]

/-- Real-valued probability of `true` under `bernoulliReal`. -/
@[simp] lemma bernoulliReal_true_toReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliReal p hp true).toReal = p := by
  rw [bernoulliReal_def, PMF.ofFintype_apply]
  simp [hp.1]

/-- Real-valued probability of `false` under `bernoulliReal`. -/
@[simp] lemma bernoulliReal_false_toReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliReal p hp false).toReal = 1 - p := by
  rw [bernoulliReal_def, PMF.ofFintype_apply]
  simp [sub_nonneg.mpr hp.2]

/-- Real-valued point mass of `bernoulliReal` on `b : Bool`. -/
lemma bernoulliReal_toReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (bernoulliReal p hp b).toReal = if b then p else 1 - p := by
  cases b <;> simp

/-- Trajectory pairwise comparison model `P_r(· | τ₀, τ₁)` with link function `Φ`. -/
def prefPMF {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (r : Traj S A H → ℝ) (τ₀ τ₁ : Traj S A H) : PMF Bool :=
  bernoulliReal (Φ (r τ₁ - r τ₀)) (hΦ _)

/-- Definitional unfolding of `prefPMF`. -/
lemma prefPMF_def {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (r : Traj S A H → ℝ) (τ₀ τ₁ : Traj S A H) :
    prefPMF Φ hΦ r τ₀ τ₁ = bernoulliReal (Φ (r τ₁ - r τ₀)) (hΦ _) := by
  rw [prefPMF]

/-- Preference probability of preferring `τ₁` over `τ₀` (`o = true`). -/
@[simp] lemma prefPMF_true_toReal {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (r : Traj S A H → ℝ) (τ₀ τ₁ : Traj S A H) :
    (prefPMF Φ hΦ r τ₀ τ₁ true).toReal = Φ (r τ₁ - r τ₀) := by
  rw [prefPMF_def, bernoulliReal_true_toReal]

/-- Preference probability of preferring `τ₀` over `τ₁` (`o = false`). -/
@[simp] lemma prefPMF_false_toReal {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (r : Traj S A H → ℝ) (τ₀ τ₁ : Traj S A H) :
    (prefPMF Φ hΦ r τ₀ τ₁ false).toReal = 1 - Φ (r τ₁ - r τ₀) := by
  rw [prefPMF_def, bernoulliReal_false_toReal]

/-- Real-valued preference probability `P_r(o | τ₀, τ₁)`. -/
lemma prefPMF_toReal {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (r : Traj S A H → ℝ) (τ₀ τ₁ : Traj S A H)
    (b : Bool) :
    (prefPMF Φ hΦ r τ₀ τ₁ b).toReal =
      if b then Φ (r τ₁ - r τ₀) else 1 - Φ (r τ₁ - r τ₀) := by
  cases b <;> simp

/-- Uncurried pair form of `prefPMF` for conditional bracketing. -/
def prefPairPMF {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (r : Traj S A H → ℝ)
    (p : Traj S A H × Traj S A H) : PMF Bool :=
  prefPMF Φ hΦ r p.1 p.2

/-- Definitional unfolding of `prefPairPMF`. -/
lemma prefPairPMF_def {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (r : Traj S A H → ℝ) :
    prefPairPMF Φ hΦ r = fun p ↦ prefPMF Φ hΦ r p.1 p.2 := by
  funext p; rw [prefPairPMF]

/-- Pointwise evaluation of `prefPairPMF`. -/
@[simp] lemma prefPairPMF_apply {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (r : Traj S A H → ℝ)
    (p : Traj S A H × Traj S A H) :
    prefPairPMF Φ hΦ r p = prefPMF Φ hΦ r p.1 p.2 := by
  rw [prefPairPMF]

/-- Induced preference-model class `{P_r : r ∈ 𝒢_r}` on trajectory pairs. -/
def prefClass {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢r : Set (Traj S A H → ℝ)) :
    Set ((Traj S A H × Traj S A H) → PMF Bool) :=
  prefPairPMF Φ hΦ '' 𝒢r

/-- Definitional unfolding of `prefClass`. -/
lemma prefClass_def {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢r : Set (Traj S A H → ℝ)) :
    prefClass Φ hΦ 𝒢r = prefPairPMF Φ hΦ '' 𝒢r := by
  rw [prefClass]

/-- Membership characterization for `prefClass`. -/
@[simp] lemma mem_prefClass_iff {S : Type u} {A : Type v} {H : ℕ} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢r : Set (Traj S A H → ℝ))
    (p : (Traj S A H × Traj S A H) → PMF Bool) :
    p ∈ prefClass Φ hΦ 𝒢r ↔ ∃ r ∈ 𝒢r, prefPairPMF Φ hΦ r = p := Iff.rfl

/-- Action-based pairwise comparison model `P_{A_h}(· | s, a₀, a₁)` with link `Φ`. -/
def actionPrefPMF {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (Ah : S → A → ℝ) (s : S) (a₀ a₁ : A) : PMF Bool :=
  bernoulliReal (Φ (Ah s a₁ - Ah s a₀)) (hΦ _)

/-- Definitional unfolding of `actionPrefPMF`. -/
lemma actionPrefPMF_def {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (Ah : S → A → ℝ) (s : S) (a₀ a₁ : A) :
    actionPrefPMF Φ hΦ Ah s a₀ a₁ = bernoulliReal (Φ (Ah s a₁ - Ah s a₀)) (hΦ _) := by
  rw [actionPrefPMF]

/-- Preference probability of preferring `a₁` over `a₀` at state `s`. -/
@[simp] lemma actionPrefPMF_true_toReal {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (Ah : S → A → ℝ) (s : S) (a₀ a₁ : A) :
    (actionPrefPMF Φ hΦ Ah s a₀ a₁ true).toReal = Φ (Ah s a₁ - Ah s a₀) := by
  rw [actionPrefPMF_def, bernoulliReal_true_toReal]

/-- Preference probability of preferring `a₀` over `a₁` at state `s`. -/
@[simp] lemma actionPrefPMF_false_toReal {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (Ah : S → A → ℝ) (s : S) (a₀ a₁ : A) :
    (actionPrefPMF Φ hΦ Ah s a₀ a₁ false).toReal = 1 - Φ (Ah s a₁ - Ah s a₀) := by
  rw [actionPrefPMF_def, bernoulliReal_false_toReal]

/-- Real-valued action comparison probability `P_{A_h}(o | s, a₀, a₁)`. -/
lemma actionPrefPMF_toReal {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (Ah : S → A → ℝ) (s : S) (a₀ a₁ : A) (b : Bool) :
    (actionPrefPMF Φ hΦ Ah s a₀ a₁ b).toReal =
      if b then Φ (Ah s a₁ - Ah s a₀) else 1 - Φ (Ah s a₁ - Ah s a₀) := by
  cases b <;> simp

/-- Uncurried triple form of `actionPrefPMF` for conditional bracketing. -/
def actionPrefTriplePMF {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (Ah : S → A → ℝ) (t : S × A × A) : PMF Bool :=
  actionPrefPMF Φ hΦ Ah t.1 t.2.1 t.2.2

/-- Definitional unfolding of `actionPrefTriplePMF`. -/
lemma actionPrefTriplePMF_def {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (Ah : S → A → ℝ) :
    actionPrefTriplePMF Φ hΦ Ah = fun t ↦ actionPrefPMF Φ hΦ Ah t.1 t.2.1 t.2.2 := by
  funext t; rw [actionPrefTriplePMF]

/-- Pointwise evaluation of `actionPrefTriplePMF`. -/
@[simp] lemma actionPrefTriplePMF_apply {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (Ah : S → A → ℝ) (t : S × A × A) :
    actionPrefTriplePMF Φ hΦ Ah t = actionPrefPMF Φ hΦ Ah t.1 t.2.1 t.2.2 := by
  rw [actionPrefTriplePMF]

/-- Induced preference-model class `{P_{A_h} : A_h ∈ 𝒢_{A_h}}` on `(S × A × A)`. -/
def advPrefClass {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢Ah : Set (S → A → ℝ)) :
    Set ((S × A × A) → PMF Bool) :=
  actionPrefTriplePMF Φ hΦ '' 𝒢Ah

/-- Definitional unfolding of `advPrefClass`. -/
lemma advPrefClass_def {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢Ah : Set (S → A → ℝ)) :
    advPrefClass Φ hΦ 𝒢Ah = actionPrefTriplePMF Φ hΦ '' 𝒢Ah := by
  rw [advPrefClass]

/-- Membership characterization for `advPrefClass`. -/
@[simp] lemma mem_advPrefClass_iff {S : Type u} {A : Type v} (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (𝒢Ah : Set (S → A → ℝ))
    (p : (S × A × A) → PMF Bool) :
    p ∈ advPrefClass Φ hΦ 𝒢Ah ↔ ∃ Ah ∈ 𝒢Ah, actionPrefTriplePMF Φ hΦ Ah = p := Iff.rfl

/-- Conditional `Unit → PMF S` representation of an initial-state distribution class. -/
def initClass {S : Type u} (𝒢P₀ : Set (PMF S)) : Set (Unit → PMF S) :=
  (fun ρ _ ↦ ρ) '' 𝒢P₀

/-- Definitional unfolding of `initClass`. -/
lemma initClass_def {S : Type u} (𝒢P₀ : Set (PMF S)) :
    initClass 𝒢P₀ = (fun ρ _ ↦ ρ) '' 𝒢P₀ := by
  rw [initClass]

/-- Membership characterization for `initClass`. -/
@[simp] lemma mem_initClass_iff {S : Type u} (𝒢P₀ : Set (PMF S)) (p : Unit → PMF S) :
    p ∈ initClass 𝒢P₀ ↔ ∃ ρ ∈ 𝒢P₀, (fun _ : Unit ↦ ρ) = p := Iff.rfl

/-- Uncurried `(S × A) → PMF S` representation of a transition-kernel class. -/
def transClass {S : Type u} {A : Type v} (𝒢Ph : Set (S → A → PMF S)) :
    Set ((S × A) → PMF S) :=
  Function.uncurry '' 𝒢Ph

/-- Definitional unfolding of `transClass`. -/
lemma transClass_def {S : Type u} {A : Type v} (𝒢Ph : Set (S → A → PMF S)) :
    transClass 𝒢Ph = Function.uncurry '' 𝒢Ph := by
  rw [transClass]

/-- Membership characterization for `transClass`. -/
@[simp] lemma mem_transClass_iff {S : Type u} {A : Type v} (𝒢Ph : Set (S → A → PMF S))
    (p : (S × A) → PMF S) :
    p ∈ transClass 𝒢Ph ↔ ∃ Ph ∈ 𝒢Ph, Function.uncurry Ph = p := Iff.rfl

end PreferenceModels

/-! ### 2. Offline Dataset Types and Product Sampling Measures -/

section DatasetMeasures

/-- Offline trajectory-comparison dataset `{(τ^{n,0}, τ^{n,1}, o^n)}_{n=0}^{N-1}`. -/
abbrev TrajDataset (S : Type u) (A : Type v) (H N : ℕ) : Type (max u v) :=
  Fin N → (Traj S A H × Traj S A H) × Bool

/-- Joint distribution of one trajectory pair `(τ₀, τ₁) ~ μ₀ ⊗ μ₁` and preference `o`. -/
def trajSamplePMF {S : Type u} {A : Type v} {H : ℕ} (μ₀ μ₁ : PMF (Traj S A H))
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ) :
    PMF ((Traj S A H × Traj S A H) × Bool) :=
  (μ₀.bind fun τ₀ ↦ μ₁.map fun τ₁ ↦ (τ₀, τ₁)).bind fun p ↦
    (prefPMF Φ hΦ rStar p.1 p.2).map fun o ↦ (p, o)

/-- Definitional unfolding of `trajSamplePMF`. -/
lemma trajSamplePMF_def {S : Type u} {A : Type v} {H : ℕ} (μ₀ μ₁ : PMF (Traj S A H))
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ) :
    trajSamplePMF μ₀ μ₁ Φ hΦ rStar =
      (μ₀.bind fun τ₀ ↦ μ₁.map fun τ₁ ↦ (τ₀, τ₁)).bind fun p ↦
        (prefPMF Φ hΦ rStar p.1 p.2).map fun o ↦ (p, o) := by
  rw [trajSamplePMF]

/-- I.i.d. `N`-sample trajectory-comparison dataset measure on `TrajDataset S A H N`. -/
def trajDatasetMeasure {S : Type u} {A : Type v} {H : ℕ} [MeasurableSpace S]
    [MeasurableSpace A] (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ) (N : ℕ) :
    Measure (TrajDataset S A H N) :=
  Measure.pi fun _ : Fin N ↦ (trajSamplePMF μ₀ μ₁ Φ hΦ rStar).toMeasure

/-- Definitional unfolding of `trajDatasetMeasure`. -/
lemma trajDatasetMeasure_def {S : Type u} {A : Type v} {H : ℕ} [MeasurableSpace S]
    [MeasurableSpace A] (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ) (N : ℕ) :
    trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N =
      Measure.pi fun _ : Fin N ↦ (trajSamplePMF μ₀ μ₁ Φ hΦ rStar).toMeasure := by
  rw [trajDatasetMeasure]

/-- Probability measure instance for `trajDatasetMeasure`. -/
instance instIsProbabilityMeasureTrajDatasetMeasure {S : Type u} {A : Type v} {H : ℕ}
    [MeasurableSpace S] [MeasurableSpace A] (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ) (N : ℕ) :
    IsProbabilityMeasure (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N) := by
  rw [trajDatasetMeasure_def]
  infer_instance

/-- Offline action-comparison dataset `{D_h}_{h=0}^{H-1}` with `D_h = {(s, a⁰, a¹, o)}_n`. -/
abbrev ActionDataset (S : Type u) (A : Type v) (H N : ℕ) : Type (max u v) :=
  Fin H → Fin N → (S × A × A) × Bool

/-- Joint distribution of one stage-`h` action-comparison datum `(s, a⁰, a¹, o)`. -/
def actionStepSamplePMF {S : Type u} {A : Type v} (μh : PMF S) (μ₀h μ₁h : S → PMF A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (QStarh : S → A → ℝ) :
    PMF ((S × A × A) × Bool) :=
  (μh.bind fun s ↦ (μ₀h s).bind fun a₀ ↦ (μ₁h s).map fun a₁ ↦ (s, a₀, a₁)).bind fun t ↦
    (actionPrefPMF Φ hΦ QStarh t.1 t.2.1 t.2.2).map fun o ↦ (t, o)

/-- Definitional unfolding of `actionStepSamplePMF`. -/
lemma actionStepSamplePMF_def {S : Type u} {A : Type v} (μh : PMF S) (μ₀h μ₁h : S → PMF A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (QStarh : S → A → ℝ) :
    actionStepSamplePMF μh μ₀h μ₁h Φ hΦ QStarh =
      (μh.bind fun s ↦ (μ₀h s).bind fun a₀ ↦ (μ₁h s).map fun a₁ ↦ (s, a₀, a₁)).bind fun t ↦
        (actionPrefPMF Φ hΦ QStarh t.1 t.2.1 t.2.2).map fun o ↦ (t, o) := by
  rw [actionStepSamplePMF]

/-- Independent stagewise `N`-sample action-comparison dataset measure on `ActionDataset`. -/
def actionDatasetMeasure {S : Type u} {A : Type v} (H N : ℕ) [MeasurableSpace S]
    [MeasurableSpace A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (QStar : ℕ → S → A → ℝ) :
    Measure (ActionDataset S A H N) :=
  Measure.pi fun h : Fin H ↦
    Measure.pi fun _ : Fin N ↦ (actionStepSamplePMF (μ h) (μ₀ h) (μ₁ h) Φ hΦ (QStar h.1)).toMeasure

/-- Definitional unfolding of `actionDatasetMeasure`. -/
lemma actionDatasetMeasure_def {S : Type u} {A : Type v} (H N : ℕ) [MeasurableSpace S]
    [MeasurableSpace A] (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (QStar : ℕ → S → A → ℝ) :
    actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ QStar =
      Measure.pi fun h : Fin H ↦ Measure.pi fun _ : Fin N ↦
        (actionStepSamplePMF (μ h) (μ₀ h) (μ₁ h) Φ hΦ (QStar h.1)).toMeasure := by
  rw [actionDatasetMeasure]

/-- Probability measure instance for `actionDatasetMeasure`. -/
instance instIsProbabilityMeasureActionDatasetMeasure {S : Type u} {A : Type v} (H N : ℕ)
    [MeasurableSpace S] [MeasurableSpace A] (μ : Fin H → PMF S)
    (μ₀ μ₁ : Fin H → S → PMF A) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (QStar : ℕ → S → A → ℝ) :
    IsProbabilityMeasure (actionDatasetMeasure H N μ μ₀ μ₁ Φ hΦ QStar) := by
  rw [actionDatasetMeasure_def]
  infer_instance

end DatasetMeasures

/-! ### 3. Trajectory Expectations and Concentrability Coefficients -/

section Concentrability

variable {S : Type u} {A : Type v}

/-- Empirical feature-difference covariance matrix `Σ_D` for linear reward classes. -/
def empFeatureCov {H N d : ℕ} (φ : Traj S A H → Fin d → ℝ)
    (D : TrajDataset S A H N) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ (1 / (N : ℝ)) * ∑ n : Fin N,
    (φ (D n).1.1 i - φ (D n).1.2 i) * (φ (D n).1.1 j - φ (D n).1.2 j)

/-- Entrywise evaluation of `empFeatureCov`. -/
@[simp] lemma empFeatureCov_apply {H N d : ℕ} (φ : Traj S A H → Fin d → ℝ)
    (D : TrajDataset S A H N) (i j : Fin d) :
    empFeatureCov φ D i j = (1 / (N : ℝ)) * ∑ n : Fin N,
      (φ (D n).1.1 i - φ (D n).1.2 i) * (φ (D n).1.1 j - φ (D n).1.2 j) := by
  rw [empFeatureCov]

/-- Definitional unfolding of `empFeatureCov`. -/
lemma empFeatureCov_def {H N d : ℕ} (φ : Traj S A H → Fin d → ℝ)
    (D : TrajDataset S A H N) :
    empFeatureCov φ D = fun i j ↦ (1 / (N : ℝ)) * ∑ n : Fin N,
      (φ (D n).1.1 i - φ (D n).1.2 i) * (φ (D n).1.1 j - φ (D n).1.2 j) := by
  funext i j; rw [empFeatureCov_apply]

/-- Action-based comparison squared-difference loss
`(A*(s, a⁰) - A*(s, a¹) - A(s, a⁰) + A(s, a¹))^2`. -/
def actionAdvLoss (AStarh Ah : S → A → ℝ) (s : S) (a₀ a₁ : A) : ℝ :=
  (AStarh s a₀ - AStarh s a₁ - Ah s a₀ + Ah s a₁) ^ 2

/-- Pointwise evaluation of `actionAdvLoss`. -/
@[simp] lemma actionAdvLoss_apply (AStarh Ah : S → A → ℝ) (s : S) (a₀ a₁ : A) :
    actionAdvLoss AStarh Ah s a₀ a₁ =
      (AStarh s a₀ - AStarh s a₁ - Ah s a₀ + Ah s a₁) ^ 2 := by
  rw [actionAdvLoss]

/-- Definitional unfolding of `actionAdvLoss`. -/
lemma actionAdvLoss_def (AStarh Ah : S → A → ℝ) :
    actionAdvLoss AStarh Ah = fun s a₀ a₁ ↦
      (AStarh s a₀ - AStarh s a₁ - Ah s a₀ + Ah s a₁) ^ 2 := by
  funext s a₀ a₁; rw [actionAdvLoss_apply]

/-- Nonnegativity of `actionAdvLoss`. -/
lemma actionAdvLoss_nonneg (AStarh Ah : S → A → ℝ) (s : S) (a₀ a₁ : A) :
    0 ≤ actionAdvLoss AStarh Ah s a₀ a₁ := sq_nonneg _

/-- Single-policy per-trajectory concentrability coefficient `C_tr = sup_τ d^{π_tar}(τ) / μ₀(τ)`
in `ℝ≥0∞`. -/
def trajConc (H : ℕ) (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μ₀ : PMF (Traj S A H)) : ℝ≥0∞ :=
  ⨆ τ : Traj S A H, fhTrajPMF H PStar πTar τ / μ₀ τ

/-- Definitional unfolding of `trajConc`. -/
lemma trajConc_def (H : ℕ) (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μ₀ : PMF (Traj S A H)) :
    trajConc H PStar πTar μ₀ = ⨆ τ : Traj S A H, fhTrajPMF H PStar πTar τ / μ₀ τ := by
  rw [trajConc]

/-- Single-policy per-step concentrability coefficient `C_st = sup_{h,s,a} d_h^{π_tar}(s,a) /
μ_{0,h}(s,a)` in `ℝ≥0∞`. -/
def stepConc (H : ℕ) (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μ₀ : PMF (Traj S A H)) : ℝ≥0∞ :=
  ⨆ (h : Fin H) (sa : S × A),
    fhVisitationPMF H PStar πTar h sa / (μ₀.map (fun τ ↦ τ h)) sa

/-- Definitional unfolding of `stepConc`. -/
lemma stepConc_def (H : ℕ) (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μ₀ : PMF (Traj S A H)) :
    stepConc H PStar πTar μ₀ =
      ⨆ (h : Fin H) (sa : S × A),
        fhVisitationPMF H PStar πTar h sa / (μ₀.map (fun τ ↦ τ h)) sa := by
  rw [stepConc]

section FintypeConc

variable [Fintype S] [Fintype A]

/-- Expected trajectory reward `E_{τ ~ μ}[r(τ)]`. -/
def expReward {H : ℕ} (μ : PMF (Traj S A H)) (r : Traj S A H → ℝ) : ℝ :=
  ∑ τ : Traj S A H, (μ τ).toReal * r τ

/-- Definitional unfolding of `expReward`. -/
lemma expReward_def {H : ℕ} (μ : PMF (Traj S A H)) (r : Traj S A H → ℝ) :
    expReward μ r = ∑ τ : Traj S A H, (μ τ).toReal * r τ := by
  rw [expReward]

/-- Identification of `expReward (fhTrajPMF H P π) r` with `fhTrajValue H r P π`. -/
@[simp] lemma expReward_fhTrajPMF_eq {H : ℕ} (r : Traj S A H → ℝ)
    (P : FhTransition S A) (π : FhHistoryPolicy S A) :
    expReward (fhTrajPMF H P π) r = fhTrajValue H r P π := by
  rw [expReward_def, fhTrajValue_def]

/-- Preference-based concentrability coefficient `C_r(𝒢_r, π_tar, μ_ref)` in `ℝ≥0∞`. -/
def rewardConc {H : ℕ} (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ)
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μRef μ₀ μ₁ : PMF (Traj S A H)) : ℝ≥0∞ :=
  ⨆ r : 𝒢r,
    ENNReal.ofReal (∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H,
      ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) *
        (rStar τ₀ - rStar τ₁ - r.1 τ₀ + r.1 τ₁)) /
    ENNReal.ofReal (Real.sqrt (∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H,
      ((μ₀ τ₀).toReal * (μ₁ τ₁).toReal) *
        (rStar τ₀ - rStar τ₁ - r.1 τ₀ + r.1 τ₁) ^ 2))

/-- Definitional unfolding of `rewardConc`. -/
lemma rewardConc_def {H : ℕ} (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ)
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μRef μ₀ μ₁ : PMF (Traj S A H)) :
    rewardConc 𝒢r rStar PStar πTar μRef μ₀ μ₁ =
      ⨆ r : 𝒢r,
        ENNReal.ofReal (∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H,
          ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) *
            (rStar τ₀ - rStar τ₁ - r.1 τ₀ + r.1 τ₁)) /
        ENNReal.ofReal (Real.sqrt (∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H,
          ((μ₀ τ₀).toReal * (μ₁ τ₁).toReal) *
            (rStar τ₀ - rStar τ₁ - r.1 τ₀ + r.1 τ₁) ^ 2)) := by
  rw [rewardConc]

/-- Empirical preference-based concentrability coefficient `C'_r(𝒢_r, π_tar, μ_ref)` in `ℝ≥0∞`. -/
def empRewardConc {H N : ℕ} (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ)
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μRef : PMF (Traj S A H)) (D : TrajDataset S A H N) : ℝ≥0∞ :=
  ⨆ r : 𝒢r,
    ENNReal.ofReal (∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H,
      ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) *
        (rStar τ₀ - rStar τ₁ - r.1 τ₀ + r.1 τ₁)) /
    ENNReal.ofReal (Real.sqrt ((1 / (N : ℝ)) * ∑ n : Fin N,
      (rStar (D n).1.1 - rStar (D n).1.2 - r.1 (D n).1.1 + r.1 (D n).1.2) ^ 2))

/-- Definitional unfolding of `empRewardConc`. -/
lemma empRewardConc_def {H N : ℕ} (𝒢r : Set (Traj S A H → ℝ)) (rStar : Traj S A H → ℝ)
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μRef : PMF (Traj S A H)) (D : TrajDataset S A H N) :
    empRewardConc 𝒢r rStar PStar πTar μRef D =
      ⨆ r : 𝒢r,
        ENNReal.ofReal (∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H,
          ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) *
            (rStar τ₀ - rStar τ₁ - r.1 τ₀ + r.1 τ₁)) /
        ENNReal.ofReal (Real.sqrt ((1 / (N : ℝ)) * ∑ n : Fin N,
          (rStar (D n).1.1 - rStar (D n).1.2 - r.1 (D n).1.1 + r.1 (D n).1.2) ^ 2)) := by
  rw [empRewardConc]

/-- Target-minus-reference expected feature difference vector. -/
def featureDiffMean {H d : ℕ} (φ : Traj S A H → Fin d → ℝ)
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μRef : PMF (Traj S A H)) : Fin d → ℝ :=
  fun i ↦ ∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H,
    ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) * (φ τ₀ i - φ τ₁ i)

/-- Pointwise evaluation of `featureDiffMean`. -/
@[simp] lemma featureDiffMean_apply {H d : ℕ} (φ : Traj S A H → Fin d → ℝ)
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μRef : PMF (Traj S A H)) (i : Fin d) :
    featureDiffMean φ PStar πTar μRef i = ∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H,
      ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) * (φ τ₀ i - φ τ₁ i) := by
  rw [featureDiffMean]

/-- Definitional unfolding of `featureDiffMean`. -/
lemma featureDiffMean_def {H d : ℕ} (φ : Traj S A H → Fin d → ℝ)
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μRef : PMF (Traj S A H)) :
    featureDiffMean φ PStar πTar μRef = fun i ↦ ∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H,
      ((fhTrajPMF H PStar πTar τ₀).toReal * (μRef τ₁).toReal) * (φ τ₀ i - φ τ₁ i) := by
  funext i; rw [featureDiffMean_apply]

/-- Linear concentrability coefficient `C_lin = ‖E[φ(τ⁰) - φ(τ¹)]‖_{Σ_D⁻¹}`. -/
def linearConc {H N d : ℕ} (φ : Traj S A H → Fin d → ℝ)
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μRef : PMF (Traj S A H)) (D : TrajDataset S A H N) : ℝ :=
  Real.sqrt (featureDiffMean φ PStar πTar μRef ⬝ᵥ
    (empFeatureCov φ D)⁻¹ *ᵥ featureDiffMean φ PStar πTar μRef)

/-- Definitional unfolding of `linearConc`. -/
lemma linearConc_def {H N d : ℕ} (φ : Traj S A H → Fin d → ℝ)
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μRef : PMF (Traj S A H)) (D : TrajDataset S A H N) :
    linearConc φ PStar πTar μRef D =
      Real.sqrt (featureDiffMean φ PStar πTar μRef ⬝ᵥ
        (empFeatureCov φ D)⁻¹ *ᵥ featureDiffMean φ PStar πTar μRef) := by
  rw [linearConc]

/-- Transition concentrability coefficient `C_P` combining the `h = 0` initial-state ratio and the
one-step transition `ℓ₁` ratio over `k : Fin (H - 1)` in `ℝ≥0∞`. -/
def transConc (H : ℕ) (𝒢P₀ : Set (PMF S)) (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S))
    (PStar : FhTransition S A) (πTar : FhHistoryPolicy S A)
    (μ₀ μ₁ : PMF (Traj S A H)) : ℝ≥0∞ :=
  if 0 < H then
    max
      (⨆ ρ : 𝒢P₀,
        ENNReal.ofReal (∑ s : S, |(ρ.1 s).toReal - (PStar.init s).toReal|) /
        ENNReal.ofReal (Real.sqrt ((∑ s : S, |(ρ.1 s).toReal - (PStar.init s).toReal|) ^ 2)))
      (⨆ (k : Fin (H - 1)) (Ph : 𝒢Ph k),
        ENNReal.ofReal (∑ sa : S × A,
          (fhVisitationPMF H PStar πTar ⟨k.1, by omega⟩ sa).toReal *
            ∑ s' : S, |(Ph.1 sa.1 sa.2 s').toReal - (PStar.step k.1 sa.1 sa.2 s').toReal|) /
        ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) * ∑ sa : S × A,
          (((μ₀.map (fun τ ↦ τ ⟨k.1, by omega⟩)) sa).toReal +
            ((μ₁.map (fun τ ↦ τ ⟨k.1, by omega⟩)) sa).toReal) *
          (∑ s' : S, |(Ph.1 sa.1 sa.2 s').toReal - (PStar.step k.1 sa.1 sa.2 s').toReal|) ^ 2)))
  else 0

/-- Definitional unfolding of `transConc`. -/
lemma transConc_def (H : ℕ) (𝒢P₀ : Set (PMF S))
    (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) (PStar : FhTransition S A)
    (πTar : FhHistoryPolicy S A) (μ₀ μ₁ : PMF (Traj S A H)) :
    transConc H 𝒢P₀ 𝒢Ph PStar πTar μ₀ μ₁ =
      if 0 < H then
        max
          (⨆ ρ : 𝒢P₀,
            ENNReal.ofReal (∑ s : S, |(ρ.1 s).toReal - (PStar.init s).toReal|) /
            ENNReal.ofReal (Real.sqrt
              ((∑ s : S, |(ρ.1 s).toReal - (PStar.init s).toReal|) ^ 2)))
          (⨆ (k : Fin (H - 1)) (Ph : 𝒢Ph k),
            ENNReal.ofReal (∑ sa : S × A,
              (fhVisitationPMF H PStar πTar ⟨k.1, by omega⟩ sa).toReal *
                ∑ s' : S,
                  |(Ph.1 sa.1 sa.2 s').toReal - (PStar.step k.1 sa.1 sa.2 s').toReal|) /
            ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) * ∑ sa : S × A,
              (((μ₀.map (fun τ ↦ τ ⟨k.1, by omega⟩)) sa).toReal +
                ((μ₁.map (fun τ ↦ τ ⟨k.1, by omega⟩)) sa).toReal) *
              (∑ s' : S,
                |(Ph.1 sa.1 sa.2 s').toReal - (PStar.step k.1 sa.1 sa.2 s').toReal|) ^ 2)))
      else 0 := by
  rw [transConc]

/-- Action-based comparison concentrability coefficient `C_act` in `ℝ≥0∞`. -/
def actionConc (H : ℕ) (PStar : FhTransition S A) (πStar : FhDetMarkovPolicy S A)
    (AStar : ℕ → S → A → ℝ) (𝒢Ah : Fin H → Set (S → A → ℝ))
    (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A) : ℝ≥0∞ :=
  ⨆ (h : Fin H) (Ah : 𝒢Ah h),
    ENNReal.ofReal (∑ s : S,
      (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
        ((1 / (Fintype.card A : ℝ)) *
          ∑ a₁ : A, actionAdvLoss (AStar h.1) Ah.1 s (πStar h.1 s) a₁)) /
    ENNReal.ofReal (∑ s : S, (μ h s).toReal *
      ∑ a₀ : A, (μ₀ h s a₀).toReal *
        ∑ a₁ : A, (μ₁ h s a₁).toReal * actionAdvLoss (AStar h.1) Ah.1 s a₀ a₁)

/-- Definitional unfolding of `actionConc`. -/
lemma actionConc_def (H : ℕ) (PStar : FhTransition S A) (πStar : FhDetMarkovPolicy S A)
    (AStar : ℕ → S → A → ℝ) (𝒢Ah : Fin H → Set (S → A → ℝ))
    (μ : Fin H → PMF S) (μ₀ μ₁ : Fin H → S → PMF A) :
    actionConc H PStar πStar AStar 𝒢Ah μ μ₀ μ₁ =
      ⨆ (h : Fin H) (Ah : 𝒢Ah h),
        ENNReal.ofReal (∑ s : S,
          (fhStateVisitationPMF H PStar πStar.toHistoryPolicy h s).toReal *
            ((1 / (Fintype.card A : ℝ)) *
              ∑ a₁ : A, actionAdvLoss (AStar h.1) Ah.1 s (πStar h.1 s) a₁)) /
        ENNReal.ofReal (∑ s : S, (μ h s).toReal *
          ∑ a₀ : A, (μ₀ h s a₀).toReal *
            ∑ a₁ : A, (μ₁ h s a₁).toReal * actionAdvLoss (AStar h.1) Ah.1 s a₀ a₁) := by
  rw [actionConc]

end FintypeConc

end Concentrability

/-! ### 4. Extended Log-Likelihoods, Confidence Sets, and Algorithm Specifications -/

section Algorithms

variable {S : Type u} {A : Type v}

/-- Extended log-likelihood `∑_n log P_r(o^n | τ^{n,0}, τ^{n,1})` in `WithBot ℝ`, returning `⊥`
when any observed sample receives zero probability. -/
def rewardLogLik {H N : ℕ} (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (r : Traj S A H → ℝ) (D : TrajDataset S A H N) : WithBot ℝ := by
  classical
  exact if ∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal then
    ↑(∑ n : Fin N, Real.log (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal)
  else ⊥

/-- When every observed preference probability is positive, `rewardLogLik` equals the finite sum
of real logarithms. -/
lemma rewardLogLik_eq_coe {H N : ℕ} {Φ : ℝ → ℝ} {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1}
    {r : Traj S A H → ℝ} {D : TrajDataset S A H N}
    (hpos : ∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) :
    rewardLogLik Φ hΦ r D =
      ↑(∑ n : Fin N, Real.log (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) := by
  classical
  rw [rewardLogLik]
  split_ifs
  rfl

/-- When some observed preference probability vanishes, `rewardLogLik` equals `⊥`. -/
lemma rewardLogLik_eq_bot {H N : ℕ} {Φ : ℝ → ℝ} {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1}
    {r : Traj S A H → ℝ} {D : TrajDataset S A H N}
    (hnot : ¬ ∀ n : Fin N, 0 < (prefPMF Φ hΦ r (D n).1.1 (D n).1.2 (D n).2).toReal) :
    rewardLogLik Φ hΦ r D = ⊥ := by
  classical
  rw [rewardLogLik]
  split_ifs
  rfl

/-- Reward MLE predicate `rHat ∈ argmax_{r ∈ 𝒢_r} rewardLogLik Φ r D`. -/
def IsRewardMLE {H N : ℕ} (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (D : TrajDataset S A H N)
    (rHat : Traj S A H → ℝ) : Prop :=
  rHat ∈ 𝒢r ∧ ∀ r ∈ 𝒢r, rewardLogLik Φ hΦ r D ≤ rewardLogLik Φ hΦ rHat D

/-- Definitional characterization of `IsRewardMLE`. -/
@[simp] lemma isRewardMLE_iff {H N : ℕ} (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (D : TrajDataset S A H N) (rHat : Traj S A H → ℝ) :
    IsRewardMLE Φ hΦ 𝒢r D rHat ↔
      rHat ∈ 𝒢r ∧ ∀ r ∈ 𝒢r, rewardLogLik Φ hΦ r D ≤ rewardLogLik Φ hΦ rHat D := Iff.rfl

/-- MLE-based reward confidence set `R(D)` of models within log-likelihood slack `ζ` of `rHat`. -/
def rewardConfSet {H N : ℕ} (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (D : TrajDataset S A H N)
    (rHat : Traj S A H → ℝ) (ζ : ℝ) : Set (Traj S A H → ℝ) :=
  {r ∈ 𝒢r | rewardLogLik Φ hΦ rHat D ≤ rewardLogLik Φ hΦ r D + (ζ : WithBot ℝ)}

/-- Membership characterization for `rewardConfSet`. -/
@[simp] lemma mem_rewardConfSet_iff {H N : ℕ} {Φ : ℝ → ℝ}
    {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1} {𝒢r : Set (Traj S A H → ℝ)}
    {D : TrajDataset S A H N} {rHat : Traj S A H → ℝ} {ζ : ℝ} {r : Traj S A H → ℝ} :
    r ∈ rewardConfSet Φ hΦ 𝒢r D rHat ζ ↔
      r ∈ 𝒢r ∧ rewardLogLik Φ hΦ rHat D ≤ rewardLogLik Φ hΦ r D + (ζ : WithBot ℝ) := Iff.rfl

/-- Supremum-free reward confidence set `{r ∈ 𝒢_r | ∀ r' ∈ 𝒢_r, ℓ(r') ≤ ℓ(r) + ζ}`. -/
def rewardConfSetDirect {H N : ℕ} (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢r : Set (Traj S A H → ℝ)) (D : TrajDataset S A H N) (ζ : ℝ) :
    Set (Traj S A H → ℝ) :=
  {r ∈ 𝒢r | ∀ r' ∈ 𝒢r, rewardLogLik Φ hΦ r' D ≤ rewardLogLik Φ hΦ r D + (ζ : WithBot ℝ)}

/-- Membership characterization for `rewardConfSetDirect`. -/
@[simp] lemma mem_rewardConfSetDirect_iff {H N : ℕ} {Φ : ℝ → ℝ}
    {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1} {𝒢r : Set (Traj S A H → ℝ)}
    {D : TrajDataset S A H N} {ζ : ℝ} {r : Traj S A H → ℝ} :
    r ∈ rewardConfSetDirect Φ hΦ 𝒢r D ζ ↔
      r ∈ 𝒢r ∧
        ∀ r' ∈ 𝒢r, rewardLogLik Φ hΦ r' D ≤ rewardLogLik Φ hΦ r D + (ζ : WithBot ℝ) := Iff.rfl

/-- Whenever `rHat` maximizes `rewardLogLik` over `𝒢_r`, `rewardConfSet` coincides with
`rewardConfSetDirect`. -/
lemma rewardConfSet_eq_direct_of_isMLE {H N : ℕ} {Φ : ℝ → ℝ}
    {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1} {𝒢r : Set (Traj S A H → ℝ)}
    {D : TrajDataset S A H N} {rHat : Traj S A H → ℝ}
    (hmle : IsRewardMLE Φ hΦ 𝒢r D rHat) (ζ : ℝ) :
    rewardConfSet Φ hΦ 𝒢r D rHat ζ = rewardConfSetDirect Φ hΦ 𝒢r D ζ := by
  ext r
  simp only [mem_rewardConfSet_iff, mem_rewardConfSetDirect_iff]
  constructor
  · rintro ⟨hr, hle⟩
    exact ⟨hr, fun r' hr' ↦ (hmle.2 r' hr').trans hle⟩
  · rintro ⟨hr, hall⟩
    exact ⟨hr, hall rHat hmle.1⟩

/-- Pessimistic optimality predicate for `FREEHAND` (`Alg. 1`) over confidence set `R`. -/
def IsFreehandPolicy [Fintype S] [Fintype A] {H : ℕ} (PStar : FhTransition S A)
    (μRef : PMF (Traj S A H)) (R : Set (Traj S A H → ℝ)) (hpi : FhHistoryPolicy S A) : Prop :=
  ∀ π : FhHistoryPolicy S A,
    (⨅ r : R, (fhTrajValue H r.1 PStar π - expReward μRef r.1)) ≤
      (⨅ r : R, (fhTrajValue H r.1 PStar hpi - expReward μRef r.1))

/-- Characterization of `IsFreehandPolicy`. -/
lemma isFreehandPolicy_iff [Fintype S] [Fintype A] {H : ℕ} (PStar : FhTransition S A)
    (μRef : PMF (Traj S A H)) (R : Set (Traj S A H → ℝ)) (hpi : FhHistoryPolicy S A) :
    IsFreehandPolicy PStar μRef R hpi ↔
      ∀ π : FhHistoryPolicy S A,
        (⨅ r : R, (fhTrajValue H r.1 PStar π - expReward μRef r.1)) ≤
          (⨅ r : R, (fhTrajValue H r.1 PStar hpi - expReward μRef r.1)) := Iff.rfl

/-- Extended initial-state log-likelihood `∑_{n,i} log ρ(s_0^{n,i})` in `WithBot ℝ`. -/
def initLogLik {H N : ℕ} (hH : 0 < H) (ρ : PMF S) (D : TrajDataset S A H N) : WithBot ℝ := by
  classical
  exact if ∀ p : Fin N × Fin 2,
      0 < (ρ (if p.2 = 0 then (D p.1).1.1 ⟨0, hH⟩ else (D p.1).1.2 ⟨0, hH⟩).1).toReal then
    ↑(∑ p : Fin N × Fin 2,
      Real.log (ρ (if p.2 = 0 then (D p.1).1.1 ⟨0, hH⟩ else (D p.1).1.2 ⟨0, hH⟩).1).toReal)
  else ⊥

/-- When all observed initial states have positive mass under `ρ`, `initLogLik` equals the finite
sum of real logarithms. -/
lemma initLogLik_eq_coe {H N : ℕ} {hH : 0 < H} {ρ : PMF S} {D : TrajDataset S A H N}
    (hpos : ∀ p : Fin N × Fin 2,
      0 < (ρ (if p.2 = 0 then (D p.1).1.1 ⟨0, hH⟩ else (D p.1).1.2 ⟨0, hH⟩).1).toReal) :
    initLogLik hH ρ D = ↑(∑ p : Fin N × Fin 2,
      Real.log (ρ (if p.2 = 0 then (D p.1).1.1 ⟨0, hH⟩ else (D p.1).1.2 ⟨0, hH⟩).1).toReal) := by
  classical
  rw [initLogLik]
  split_ifs with h
  · rfl
  · exact absurd hpos h

/-- When some observed initial state receives zero mass under `ρ`, `initLogLik` equals `⊥`. -/
lemma initLogLik_eq_bot {H N : ℕ} {hH : 0 < H} {ρ : PMF S} {D : TrajDataset S A H N}
    (hnot : ¬ ∀ p : Fin N × Fin 2,
      0 < (ρ (if p.2 = 0 then (D p.1).1.1 ⟨0, hH⟩ else (D p.1).1.2 ⟨0, hH⟩).1).toReal) :
    initLogLik hH ρ D = ⊥ := by
  classical
  rw [initLogLik]
  split_ifs with h
  · exact absurd h hnot
  · rfl

/-- Initial-state MLE predicate over `𝒢_{P_0}`. -/
def IsInitMLE {H N : ℕ} (hH : 0 < H) (𝒢P₀ : Set (PMF S)) (D : TrajDataset S A H N)
    (ρHat : PMF S) : Prop :=
  ρHat ∈ 𝒢P₀ ∧ ∀ ρ ∈ 𝒢P₀, initLogLik hH ρ D ≤ initLogLik hH ρHat D

/-- Definitional characterization of `IsInitMLE`. -/
@[simp] lemma isInitMLE_iff {H N : ℕ} (hH : 0 < H) (𝒢P₀ : Set (PMF S)) (D : TrajDataset S A H N)
    (ρHat : PMF S) :
    IsInitMLE hH 𝒢P₀ D ρHat ↔
      ρHat ∈ 𝒢P₀ ∧ ∀ ρ ∈ 𝒢P₀, initLogLik hH ρ D ≤ initLogLik hH ρHat D := Iff.rfl

/-- Initial-state MLE confidence set `𝒫_0(D)`. -/
def initConfSet {H N : ℕ} (hH : 0 < H) (𝒢P₀ : Set (PMF S)) (D : TrajDataset S A H N)
    (ρHat : PMF S) (ζ₀ : ℝ) : Set (PMF S) :=
  {ρ ∈ 𝒢P₀ | initLogLik hH ρHat D ≤ initLogLik hH ρ D + (ζ₀ : WithBot ℝ)}

/-- Membership characterization for `initConfSet`. -/
@[simp] lemma mem_initConfSet_iff {H N : ℕ} {hH : 0 < H} {𝒢P₀ : Set (PMF S)}
    {D : TrajDataset S A H N} {ρHat : PMF S} {ζ₀ : ℝ} {ρ : PMF S} :
    ρ ∈ initConfSet hH 𝒢P₀ D ρHat ζ₀ ↔
      ρ ∈ 𝒢P₀ ∧ initLogLik hH ρHat D ≤ initLogLik hH ρ D + (ζ₀ : WithBot ℝ) := Iff.rfl

/-- Supremum-free initial-state confidence set. -/
def initConfSetDirect {H N : ℕ} (hH : 0 < H) (𝒢P₀ : Set (PMF S))
    (D : TrajDataset S A H N) (ζ₀ : ℝ) : Set (PMF S) :=
  {ρ ∈ 𝒢P₀ | ∀ ρ' ∈ 𝒢P₀, initLogLik hH ρ' D ≤ initLogLik hH ρ D + (ζ₀ : WithBot ℝ)}

/-- Membership characterization for `initConfSetDirect`. -/
@[simp] lemma mem_initConfSetDirect_iff {H N : ℕ} {hH : 0 < H} {𝒢P₀ : Set (PMF S)}
    {D : TrajDataset S A H N} {ζ₀ : ℝ} {ρ : PMF S} :
    ρ ∈ initConfSetDirect hH 𝒢P₀ D ζ₀ ↔
      ρ ∈ 𝒢P₀ ∧ ∀ ρ' ∈ 𝒢P₀, initLogLik hH ρ' D ≤ initLogLik hH ρ D + (ζ₀ : WithBot ℝ) := Iff.rfl

/-- Coincidence of `initConfSet` and `initConfSetDirect` at an MLE `ρHat`. -/
lemma initConfSet_eq_direct_of_isMLE {H N : ℕ} {hH : 0 < H} {𝒢P₀ : Set (PMF S)}
    {D : TrajDataset S A H N} {ρHat : PMF S} (hmle : IsInitMLE hH 𝒢P₀ D ρHat) (ζ₀ : ℝ) :
    initConfSet hH 𝒢P₀ D ρHat ζ₀ = initConfSetDirect hH 𝒢P₀ D ζ₀ := by
  ext ρ
  simp only [mem_initConfSet_iff, mem_initConfSetDirect_iff]
  constructor
  · rintro ⟨hρ, hle⟩
    exact ⟨hρ, fun ρ' hρ' ↦ (hmle.2 ρ' hρ').trans hle⟩
  · rintro ⟨hρ, hall⟩
    exact ⟨hρ, hall ρHat hmle.1⟩

/-- Extended stage-`k` transition log-likelihood `∑_{n,i} log P_k(s'_{n,i} | s_{n,i}, a_{n,i})`
in `WithBot ℝ`. -/
def stepLogLik {H N : ℕ} (k : Fin (H - 1)) (Ph : S → A → PMF S)
    (D : TrajDataset S A H N) : WithBot ℝ := by
  classical
  exact if ∀ p : Fin N × Fin 2,
      let τ := if p.2 = 0 then (D p.1).1.1 else (D p.1).1.2
      0 < (Ph (τ ⟨k.1, by omega⟩).1 (τ ⟨k.1, by omega⟩).2 (τ ⟨k.1 + 1, by omega⟩).1).toReal then
    ↑(∑ p : Fin N × Fin 2,
      let τ := if p.2 = 0 then (D p.1).1.1 else (D p.1).1.2
      Real.log
        (Ph (τ ⟨k.1, by omega⟩).1 (τ ⟨k.1, by omega⟩).2 (τ ⟨k.1 + 1, by omega⟩).1).toReal)
  else ⊥

/-- Real sum evaluation of `stepLogLik` when all observed transition probabilities are positive. -/
lemma stepLogLik_eq_coe {H N : ℕ} {k : Fin (H - 1)} {Ph : S → A → PMF S}
    {D : TrajDataset S A H N}
    (hpos : ∀ p : Fin N × Fin 2,
      let τ := if p.2 = 0 then (D p.1).1.1 else (D p.1).1.2
      0 < (Ph (τ ⟨k.1, by omega⟩).1 (τ ⟨k.1, by omega⟩).2 (τ ⟨k.1 + 1, by omega⟩).1).toReal) :
    stepLogLik k Ph D = ↑(∑ p : Fin N × Fin 2,
      let τ := if p.2 = 0 then (D p.1).1.1 else (D p.1).1.2
      Real.log
        (Ph (τ ⟨k.1, by omega⟩).1 (τ ⟨k.1, by omega⟩).2 (τ ⟨k.1 + 1, by omega⟩).1).toReal) := by
  classical
  rw [stepLogLik]
  split_ifs with h
  · rfl
  · exact absurd hpos h

/-- When some observed transition probability vanishes, `stepLogLik` equals `⊥`. -/
lemma stepLogLik_eq_bot {H N : ℕ} {k : Fin (H - 1)} {Ph : S → A → PMF S}
    {D : TrajDataset S A H N}
    (hnot : ¬ ∀ p : Fin N × Fin 2,
      let τ := if p.2 = 0 then (D p.1).1.1 else (D p.1).1.2
      0 < (Ph (τ ⟨k.1, by omega⟩).1 (τ ⟨k.1, by omega⟩).2 (τ ⟨k.1 + 1, by omega⟩).1).toReal) :
    stepLogLik k Ph D = ⊥ := by
  classical
  rw [stepLogLik]
  split_ifs with h
  · exact absurd h hnot
  · rfl

/-- Stage-`k` transition MLE predicate over `𝒢_{P_h}`. -/
def IsStepMLE {H N : ℕ} (k : Fin (H - 1)) (𝒢Ph : Set (S → A → PMF S))
    (D : TrajDataset S A H N) (PhHat : S → A → PMF S) : Prop :=
  PhHat ∈ 𝒢Ph ∧ ∀ Ph ∈ 𝒢Ph, stepLogLik k Ph D ≤ stepLogLik k PhHat D

/-- Definitional characterization of `IsStepMLE`. -/
@[simp] lemma isStepMLE_iff {H N : ℕ} (k : Fin (H - 1)) (𝒢Ph : Set (S → A → PMF S))
    (D : TrajDataset S A H N) (PhHat : S → A → PMF S) :
    IsStepMLE k 𝒢Ph D PhHat ↔
      PhHat ∈ 𝒢Ph ∧ ∀ Ph ∈ 𝒢Ph, stepLogLik k Ph D ≤ stepLogLik k PhHat D := Iff.rfl

/-- Stage-`k` transition confidence set `𝒫_h(D)`. -/
def stepConfSet {H N : ℕ} (k : Fin (H - 1)) (𝒢Ph : Set (S → A → PMF S))
    (D : TrajDataset S A H N) (PhHat : S → A → PMF S) (ζh : ℝ) : Set (S → A → PMF S) :=
  {Ph ∈ 𝒢Ph | stepLogLik k PhHat D ≤ stepLogLik k Ph D + (ζh : WithBot ℝ)}

/-- Membership characterization for `stepConfSet`. -/
@[simp] lemma mem_stepConfSet_iff {H N : ℕ} {k : Fin (H - 1)} {𝒢Ph : Set (S → A → PMF S)}
    {D : TrajDataset S A H N} {PhHat : S → A → PMF S} {ζh : ℝ} {Ph : S → A → PMF S} :
    Ph ∈ stepConfSet k 𝒢Ph D PhHat ζh ↔
      Ph ∈ 𝒢Ph ∧ stepLogLik k PhHat D ≤ stepLogLik k Ph D + (ζh : WithBot ℝ) := Iff.rfl

/-- Supremum-free stage-`k` transition confidence set. -/
def stepConfSetDirect {H N : ℕ} (k : Fin (H - 1)) (𝒢Ph : Set (S → A → PMF S))
    (D : TrajDataset S A H N) (ζh : ℝ) : Set (S → A → PMF S) :=
  {Ph ∈ 𝒢Ph | ∀ Ph' ∈ 𝒢Ph, stepLogLik k Ph' D ≤ stepLogLik k Ph D + (ζh : WithBot ℝ)}

/-- Membership characterization for `stepConfSetDirect`. -/
@[simp] lemma mem_stepConfSetDirect_iff {H N : ℕ} {k : Fin (H - 1)} {𝒢Ph : Set (S → A → PMF S)}
    {D : TrajDataset S A H N} {ζh : ℝ} {Ph : S → A → PMF S} :
    Ph ∈ stepConfSetDirect k 𝒢Ph D ζh ↔
      Ph ∈ 𝒢Ph ∧ ∀ Ph' ∈ 𝒢Ph, stepLogLik k Ph' D ≤ stepLogLik k Ph D + (ζh : WithBot ℝ) :=
  Iff.rfl

/-- Coincidence of `stepConfSet` and `stepConfSetDirect` at an MLE `PhHat`. -/
lemma stepConfSet_eq_direct_of_isMLE {H N : ℕ} {k : Fin (H - 1)} {𝒢Ph : Set (S → A → PMF S)}
    {D : TrajDataset S A H N} {PhHat : S → A → PMF S}
    (hmle : IsStepMLE k 𝒢Ph D PhHat) (ζh : ℝ) :
    stepConfSet k 𝒢Ph D PhHat ζh = stepConfSetDirect k 𝒢Ph D ζh := by
  ext Ph
  simp only [mem_stepConfSet_iff, mem_stepConfSetDirect_iff]
  constructor
  · rintro ⟨hP, hle⟩
    exact ⟨hP, fun Ph' hPh' ↦ (hmle.2 Ph' hPh').trans hle⟩
  · rintro ⟨hP, hall⟩
    exact ⟨hP, hall PhHat hmle.1⟩

/-- Transition-model confidence set `{P = (ρ, P_step) | ρ ∈ P₀, ∀ k, P_step k ∈ P_k}`. -/
def transitionConfSet (H : ℕ) (P₀ : Set (PMF S)) (Ph : Fin (H - 1) → Set (S → A → PMF S)) :
    Set (FhTransition S A) :=
  {P | P.init ∈ P₀ ∧ ∀ k : Fin (H - 1), P.step k.1 ∈ Ph k}

/-- Membership characterization for `transitionConfSet`. -/
@[simp] lemma mem_transitionConfSet_iff {H : ℕ} {P₀ : Set (PMF S)}
    {Ph : Fin (H - 1) → Set (S → A → PMF S)} {P : FhTransition S A} :
    P ∈ transitionConfSet H P₀ Ph ↔ P.init ∈ P₀ ∧ ∀ k : Fin (H - 1), P.step k.1 ∈ Ph k := Iff.rfl

/-- Pessimistic optimality predicate for `FREEHAND-transition` (`Alg. 2`). -/
def IsFreehandUnknownPolicy [Fintype S] [Fintype A] {H : ℕ} (μRef : PMF (Traj S A H))
    (R : Set (Traj S A H → ℝ)) (PSet : Set (FhTransition S A))
    (hpi : FhHistoryPolicy S A) : Prop :=
  ∀ π : FhHistoryPolicy S A,
    (⨅ rp : R ×ˢ PSet, (fhTrajValue H rp.1.1 rp.1.2 π - expReward μRef rp.1.1)) ≤
      (⨅ rp : R ×ˢ PSet, (fhTrajValue H rp.1.1 rp.1.2 hpi - expReward μRef rp.1.1))

/-- Characterization of `IsFreehandUnknownPolicy`. -/
lemma isFreehandUnknownPolicy_iff [Fintype S] [Fintype A] {H : ℕ} (μRef : PMF (Traj S A H))
    (R : Set (Traj S A H → ℝ)) (PSet : Set (FhTransition S A))
    (hpi : FhHistoryPolicy S A) :
    IsFreehandUnknownPolicy μRef R PSet hpi ↔
      ∀ π : FhHistoryPolicy S A,
        (⨅ rp : R ×ˢ PSet, (fhTrajValue H rp.1.1 rp.1.2 π - expReward μRef rp.1.1)) ≤
          (⨅ rp : R ×ˢ PSet, (fhTrajValue H rp.1.1 rp.1.2 hpi - expReward μRef rp.1.1)) :=
  Iff.rfl

/-- Extended action-comparison log-likelihood `∑_n log P_{A_h}(o_h^n | s_h^n, a_h^{n,0},
a_h^{n,1})` in `WithBot ℝ`. -/
def advLogLik {N : ℕ} (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (Ah : S → A → ℝ) (Dh : Fin N → (S × A × A) × Bool) : WithBot ℝ := by
  classical
  exact if ∀ n : Fin N,
      0 < (actionPrefPMF Φ hΦ Ah (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal then
    ↑(∑ n : Fin N,
      Real.log
        (actionPrefPMF Φ hΦ Ah (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal)
  else ⊥

/-- When all observed action preference probabilities are positive, `advLogLik` equals the finite
sum of real logarithms. -/
lemma advLogLik_eq_coe {N : ℕ} {Φ : ℝ → ℝ} {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1}
    {Ah : S → A → ℝ} {Dh : Fin N → (S × A × A) × Bool}
    (hpos : ∀ n : Fin N,
      0 < (actionPrefPMF Φ hΦ Ah (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal) :
    advLogLik Φ hΦ Ah Dh = ↑(∑ n : Fin N,
      Real.log
        (actionPrefPMF Φ hΦ Ah (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal) := by
  classical
  rw [advLogLik]
  split_ifs
  rfl

/-- When some observed action preference probability vanishes, `advLogLik` equals `⊥`. -/
lemma advLogLik_eq_bot {N : ℕ} {Φ : ℝ → ℝ} {hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1}
    {Ah : S → A → ℝ} {Dh : Fin N → (S × A × A) × Bool}
    (hnot : ¬ ∀ n : Fin N,
      0 < (actionPrefPMF Φ hΦ Ah (Dh n).1.1 (Dh n).1.2.1 (Dh n).1.2.2 (Dh n).2).toReal) :
    advLogLik Φ hΦ Ah Dh = ⊥ := by
  classical
  rw [advLogLik]
  split_ifs
  rfl

/-- Advantage MLE predicate `AhHat ∈ argmax_{Ah ∈ 𝒢_{A_h}} advLogLik Φ Ah Dh`. -/
def IsAdvMLE {N : ℕ} (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢Ah : Set (S → A → ℝ)) (Dh : Fin N → (S × A × A) × Bool)
    (AhHat : S → A → ℝ) : Prop :=
  AhHat ∈ 𝒢Ah ∧ ∀ Ah ∈ 𝒢Ah, advLogLik Φ hΦ Ah Dh ≤ advLogLik Φ hΦ AhHat Dh

/-- Definitional characterization of `IsAdvMLE`. -/
@[simp] lemma isAdvMLE_iff {N : ℕ} (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (𝒢Ah : Set (S → A → ℝ)) (Dh : Fin N → (S × A × A) × Bool) (AhHat : S → A → ℝ) :
    IsAdvMLE Φ hΦ 𝒢Ah Dh AhHat ↔
      AhHat ∈ 𝒢Ah ∧ ∀ Ah ∈ 𝒢Ah, advLogLik Φ hΦ Ah Dh ≤ advLogLik Φ hΦ AhHat Dh := Iff.rfl

/-- Greedy deterministic policy predicate `hpi_h(s) ∈ argmax_a A_h(s, a)` for `Alg. 3`. -/
def IsGreedyAdvPolicy {H : ℕ} (AhHat : Fin H → S → A → ℝ)
    (hpi : FhDetMarkovPolicy S A) : Prop :=
  ∀ (h : Fin H) (s : S) (a : A), AhHat h s a ≤ AhHat h s (hpi h.1 s)

/-- Characterization of `IsGreedyAdvPolicy`. -/
@[simp] lemma isGreedyAdvPolicy_iff {H : ℕ} (AhHat : Fin H → S → A → ℝ)
    (hpi : FhDetMarkovPolicy S A) :
    IsGreedyAdvPolicy AhHat hpi ↔
      ∀ (h : Fin H) (s : S) (a : A), AhHat h s a ≤ AhHat h s (hpi h.1 s) := Iff.rfl

end Algorithms

end Papers.arxiv_2305_14816

end
end
