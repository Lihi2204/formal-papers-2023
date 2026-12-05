module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

import Mathlib.Probability.Process.HittingTime

/-!
# Continuous-Space Markov Chain Definitions and Petite-Set Equivalence

Foundational definitions for general-state-space Markov chains (`cylinderMass`,
`IsTimeHomogeneousMarkovChain`, `IsPhiIrreducible`, `totalOccupation`, `IsSetRecurrent`,
`IsChainRecurrent`, `IsSetPositive`, `IsChainPositiveRecurrent`, `IsSetHarrisRecurrent`,
`IsChainHarrisRecurrent`, `IsStronglyAperiodic`, `SatisfiesMinorization`, `IsSmallSet`,
`sampledKernel`, `IsPetiteSet`, `SatisfiesGeometricDrift`) and equivalence bridges to
`TauCeti` and `PaperLib` Markov chain APIs, formalized under standard Lean axioms.

## Main declarations

- `IsTimeHomogeneousMarkovChain`, `markovChainLaw_cylinder_eq_cylinderMass`,
  `isTimeHomogeneousMarkovChain_markovChainLaw`, `HasLaw.isTimeHomogeneousMarkovChain`.
- `IsPhiIrreducible`, `isPhiIrreducible_iff_isIrreducible`.
- `totalOccupation`, `IsSetRecurrent`, `IsChainRecurrent`, `IsSetPositive`,
  `IsChainPositiveRecurrent`, `IsSetHarrisRecurrent`, `IsChainHarrisRecurrent`,
  `isChainHarrisRecurrent_iff_isHarrisRecurrent`.
- `IsStronglyAperiodic`, `SatisfiesMinorization`, `SatisfiesMinorization.isStronglyAperiodic`,
  `IsSmallSet`, `sampledKernel`, `IsPetiteSet`, `IsSmallSet.isPetiteSet_dirac`,
  `SatisfiesGeometricDrift`.

## Source correspondence

Anchored to `arXiv:2306.16502v1`:
- `Appendix/App-MarkovChains.tex`: `\label{def:hom}`, `K_a`, petite sets, `\label{def:drift}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

/-! ### 1. Total Occupation Count -/

section TotalOccupation

variable {S : Type*}

/-- Total occupation count `η_A(ω) = ∑' t : ℕ, A.indicator 1 (ω t)` starting from `t = 0`. -/
def totalOccupation (A : Set S) (ω : ℕ → S) : ℝ≥0∞ :=
  ∑' t : ℕ, A.indicator 1 (ω t)

/-- Definitional unfolding of `totalOccupation`. -/
theorem totalOccupation_def (A : Set S) (ω : ℕ → S) :
    totalOccupation A ω = ∑' t : ℕ, A.indicator 1 (ω t) := by
  rfl

@[simp, grind =]
theorem totalOccupation_apply (A : Set S) (ω : ℕ → S) :
    totalOccupation A ω = ∑' t : ℕ, A.indicator 1 (ω t) := by
  rfl

/-- Splitting `totalOccupation A ω` into the initial indicator at `t = 0` plus positive-time
`Kernel.visitCount A ω`. -/
theorem totalOccupation_eq_add_visitCount (A : Set S) (ω : ℕ → S) :
    totalOccupation A ω = A.indicator 1 (ω 0) + Kernel.visitCount A ω := by
  have hs : Summable (fun n ↦ A.indicator (1 : S → ℝ≥0∞) (ω (n + 1))) :=
    CompleteLattice.summable
  rw [totalOccupation_def, tsum_eq_zero_add' hs, Kernel.visitCount_def]

/-- Infinite total occupation `totalOccupation A ω = ⊤` is equivalent to visiting `A` infinitely
often. -/
theorem totalOccupation_eq_top_iff {A : Set S} {ω : ℕ → S} :
    totalOccupation A ω = ⊤ ↔ ∃ᶠ t in atTop, ω t ∈ A := by
  rw [totalOccupation_eq_add_visitCount, ENNReal.add_eq_top, Kernel.visitCount_eq_top_iff]
  have h0 : A.indicator (1 : S → ℝ≥0∞) (ω 0) ≠ ⊤ := by
    by_cases h : ω 0 ∈ A <;> simp [h]
  simp [h0]

end TotalOccupation

/-! ### 2. Continuous-Space Markov Chains, Small and Petite Sets, and Geometric Drift -/

section ContinuousMarkovChains

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- Iterated Chapman–Kolmogorov cylinder integral
`∫_{y₀ ∈ A₀} ⋯ ∫_{y_{n-1} ∈ A_{n-1}} κ(y_{n-1}, A_n) ⋯ μ(dy₀)` of initial law `μ` and transition
kernel `κ`. -/
def cylinderMass (μ : Measure S) (κ : Kernel S S) : ∀ n : ℕ, (Fin (n + 1) → Set S) → ℝ≥0∞
  | 0, A => μ (A 0)
  | n + 1, A => ∫⁻ y₀ in A 0, cylinderMass (κ y₀) κ n (Fin.tail A) ∂μ

@[simp, grind =]
theorem cylinderMass_zero (μ : Measure S) (κ : Kernel S S) (A : Fin 1 → Set S) :
    cylinderMass μ κ 0 A = μ (A 0) := by
  rfl

@[simp, grind =]
theorem cylinderMass_succ (μ : Measure S) (κ : Kernel S S) (n : ℕ) (A : Fin (n + 2) → Set S) :
    cylinderMass μ κ (n + 1) A = ∫⁻ y₀ in A 0, cylinderMass (κ y₀) κ n (Fin.tail A) ∂μ := by
  rfl

/-- A stochastic process `Φ : ℕ → Ω → S` under `P` is a time-homogeneous Markov chain with initial
distribution `μ` and transition kernel `κ` if each `Φ t` is measurable and all finite-dimensional
cylinder probabilities match `cylinderMass μ κ`. -/
def IsTimeHomogeneousMarkovChain (P : Measure Ω) (Φ : ℕ → Ω → S) (μ : Measure S)
    (κ : Kernel S S) : Prop :=
  (∀ t, Measurable (Φ t)) ∧
    ∀ (n : ℕ) (A : Fin (n + 1) → Set S), (∀ i, MeasurableSet (A i)) →
      P {ω | ∀ i : Fin (n + 1), Φ i ω ∈ A i} = cylinderMass μ κ n A

/-- Definitional unfolding of `IsTimeHomogeneousMarkovChain`. -/
theorem isTimeHomogeneousMarkovChain_def (P : Measure Ω) (Φ : ℕ → Ω → S) (μ : Measure S)
    (κ : Kernel S S) :
    IsTimeHomogeneousMarkovChain P Φ μ κ =
      ((∀ t, Measurable (Φ t)) ∧
        ∀ (n : ℕ) (A : Fin (n + 1) → Set S), (∀ i, MeasurableSet (A i)) →
          P {ω | ∀ i : Fin (n + 1), Φ i ω ∈ A i} = cylinderMass μ κ n A) := by
  rfl

@[simp, grind =]
theorem isTimeHomogeneousMarkovChain_iff {P : Measure Ω} {Φ : ℕ → Ω → S} {μ : Measure S}
    {κ : Kernel S S} :
    IsTimeHomogeneousMarkovChain P Φ μ κ ↔
      (∀ t, Measurable (Φ t)) ∧
        ∀ (n : ℕ) (A : Fin (n + 1) → Set S), (∀ i, MeasurableSet (A i)) →
          P {ω | ∀ i : Fin (n + 1), Φ i ω ∈ A i} = cylinderMass μ κ n A := by
  rfl

private lemma measurableSet_cylinder {n : ℕ} {A : Fin (n + 1) → Set S}
    (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet {ω : ℕ → S | ∀ i : Fin (n + 1), ω i ∈ A i} := by
  have heq : {ω : ℕ → S | ∀ i : Fin (n + 1), ω i ∈ A i} =
      ⋂ i : Fin (n + 1), (fun ω : ℕ → S ↦ ω (i : ℕ)) ⁻¹' A i := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (hA i).preimage (measurable_pi_apply (i : ℕ))

/-- Finite-dimensional cylinder probabilities under `markovChainLaw μ κ` equal `cylinderMass μ κ`.
-/
theorem markovChainLaw_cylinder_eq_cylinderMass (μ : Measure S) (κ : Kernel S S) [IsMarkovKernel κ]
    (n : ℕ) {A : Fin (n + 1) → Set S} (hA : ∀ i, MeasurableSet (A i)) :
    markovChainLaw μ κ {ω : ℕ → S | ∀ i : Fin (n + 1), ω i ∈ A i} = cylinderMass μ κ n A := by
  induction n generalizing μ with
  | zero =>
    have heq : {ω : ℕ → S | ∀ i : Fin 1, ω i ∈ A i} = (fun ω : ℕ → S ↦ ω 0) ⁻¹' A 0 := by
      ext ω; simp [Fin.forall_fin_one]
    rw [heq, ← Measure.map_apply (measurable_pi_apply 0) (hA 0), markovChainLaw_map_eval_zero,
      cylinderMass_zero]
  | succ n ih =>
    have hcyl := measurableSet_cylinder hA
    have htail : ∀ j : Fin (n + 1), MeasurableSet (Fin.tail A j) := fun j ↦ hA j.succ
    have hcyl_tail := measurableSet_cylinder htail
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hcyl (Kernel.aemeasurable _),
      cylinderMass_succ, ← lintegral_indicator (hA 0)]
    refine lintegral_congr fun y₀ ↦ ?_
    rw [Kernel.markovChainKernel_apply]
    have hsplit : {ω : ℕ → S | ∀ i : Fin (n + 2), ω i ∈ A i} =
        {ω : ℕ → S | ω 0 ∈ A 0} ∩
          shift S ⁻¹' {ω : ℕ → S | ∀ j : Fin (n + 1), ω j ∈ Fin.tail A j} := by
      ext ω
      simp [Fin.forall_fin_succ, Fin.tail, shift_apply]
    rw [hsplit]
    by_cases hy₀ : y₀ ∈ A 0
    · rw [indicator_of_mem hy₀]
      have hcompl_zero : markovChainLaw (Measure.dirac y₀) κ ({ω : ℕ → S | ω 0 ∈ A 0}ᶜ) = 0 := by
        change markovChainLaw (Measure.dirac y₀) κ ((fun ω : ℕ → S ↦ ω 0) ⁻¹' (A 0)ᶜ) = 0
        rw [← Measure.map_apply (measurable_pi_apply 0) (hA 0).compl, markovChainLaw_map_eval_zero,
          Measure.dirac_apply' y₀ (hA 0).compl, indicator_of_notMem (by simp [hy₀])]
      have hpre_meas : MeasurableSet
          (shift S ⁻¹' {ω : ℕ → S | ∀ j : Fin (n + 1), ω j ∈ Fin.tail A j}) :=
        hcyl_tail.preimage measurable_shift
      have h0_meas : MeasurableSet {ω : ℕ → S | ω 0 ∈ A 0} :=
        (hA 0).preimage (measurable_pi_apply 0)
      have hinter : markovChainLaw (Measure.dirac y₀) κ
          ({ω : ℕ → S | ω 0 ∈ A 0} ∩
            shift S ⁻¹' {ω : ℕ → S | ∀ j : Fin (n + 1), ω j ∈ Fin.tail A j}) =
          markovChainLaw (Measure.dirac y₀) κ
            (shift S ⁻¹' {ω : ℕ → S | ∀ j : Fin (n + 1), ω j ∈ Fin.tail A j}) := by
        refine le_antisymm (measure_mono inter_subset_right) ?_
        have hcov : shift S ⁻¹' {ω : ℕ → S | ∀ j : Fin (n + 1), ω j ∈ Fin.tail A j} ⊆
            ({ω : ℕ → S | ω 0 ∈ A 0} ∩
              shift S ⁻¹' {ω : ℕ → S | ∀ j : Fin (n + 1), ω j ∈ Fin.tail A j}) ∪
              {ω : ℕ → S | ω 0 ∈ A 0}ᶜ := by
          intro ω hω
          by_cases h0 : ω 0 ∈ A 0
          · exact Or.inl ⟨h0, hω⟩
          · exact Or.inr h0
        calc markovChainLaw (Measure.dirac y₀) κ
              (shift S ⁻¹' {ω : ℕ → S | ∀ j : Fin (n + 1), ω j ∈ Fin.tail A j})
            ≤ markovChainLaw (Measure.dirac y₀) κ
                (({ω : ℕ → S | ω 0 ∈ A 0} ∩
                  shift S ⁻¹' {ω : ℕ → S | ∀ j : Fin (n + 1), ω j ∈ Fin.tail A j}) ∪
                  {ω : ℕ → S | ω 0 ∈ A 0}ᶜ) := measure_mono hcov
          _ ≤ markovChainLaw (Measure.dirac y₀) κ
                ({ω : ℕ → S | ω 0 ∈ A 0} ∩
                  shift S ⁻¹' {ω : ℕ → S | ∀ j : Fin (n + 1), ω j ∈ Fin.tail A j}) +
              markovChainLaw (Measure.dirac y₀) κ ({ω : ℕ → S | ω 0 ∈ A 0}ᶜ) :=
                measure_union_le _ _
          _ = markovChainLaw (Measure.dirac y₀) κ
                ({ω : ℕ → S | ω 0 ∈ A 0} ∩
                  shift S ⁻¹' {ω : ℕ → S | ∀ j : Fin (n + 1), ω j ∈ Fin.tail A j}) := by
                rw [hcompl_zero, add_zero]
      rw [hinter, ← Function.iterate_one (shift S),
        ← Measure.map_apply (measurable_shift_iterate 1) hcyl_tail,
        Measure.markovChainLaw_map_shift_iterate (Measure.dirac y₀) κ 1, pow_one,
        Measure.dirac_bind κ.measurable, ih (κ y₀) htail]
    · rw [indicator_of_notMem hy₀]
      have h0 : markovChainLaw (Measure.dirac y₀) κ {ω : ℕ → S | ω 0 ∈ A 0} = 0 := by
        change markovChainLaw (Measure.dirac y₀) κ ((fun ω : ℕ → S ↦ ω 0) ⁻¹' A 0) = 0
        rw [← Measure.map_apply (measurable_pi_apply 0) (hA 0), markovChainLaw_map_eval_zero,
          Measure.dirac_apply' y₀ (hA 0), indicator_of_notMem hy₀]
      exact measure_mono_null inter_subset_left h0

/-- The canonical coordinate process under `markovChainLaw μ κ` satisfies
`IsTimeHomogeneousMarkovChain`. -/
theorem isTimeHomogeneousMarkovChain_markovChainLaw (μ : Measure S) (κ : Kernel S S)
    [IsMarkovKernel κ] :
    IsTimeHomogeneousMarkovChain (markovChainLaw μ κ) (fun t ω ↦ ω t) μ κ :=
  ⟨fun t ↦ measurable_pi_apply t, fun n _ hA ↦ markovChainLaw_cylinder_eq_cylinderMass μ κ n hA⟩

/-- Any measurable process `Φ` with path law `markovChainLaw μ κ` under `P` satisfies
`IsTimeHomogeneousMarkovChain P Φ μ κ`. -/
theorem HasLaw.isTimeHomogeneousMarkovChain {P : Measure Ω} {Φ : ℕ → Ω → S} {μ : Measure S}
    {κ : Kernel S S} [IsMarkovKernel κ] (hΦ_meas : ∀ t, Measurable (Φ t))
    (hlaw : HasLaw (fun ω t ↦ Φ t ω) (markovChainLaw μ κ) P) :
    IsTimeHomogeneousMarkovChain P Φ μ κ := by
  refine ⟨hΦ_meas, fun n A hA ↦ ?_⟩
  have hpre : {ω : Ω | ∀ i : Fin (n + 1), Φ i ω ∈ A i} =
      (fun ω t ↦ Φ t ω) ⁻¹' {w : ℕ → S | ∀ i : Fin (n + 1), w i ∈ A i} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_iff.mpr hΦ_meas) (measurableSet_cylinder hA),
    hlaw.map_eq, markovChainLaw_cylinder_eq_cylinderMass μ κ n hA]

/-- `φ`-irreducibility of a transition kernel `κ`: for every state `x` and measurable `A` with
`0 < φ A`, there exists a positive step count `n > 0` such that `0 < (κ ^ n) x A`. -/
def IsPhiIrreducible (κ : Kernel S S) (φ : Measure S) : Prop :=
  ∀ x : S, ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < φ A → ∃ n > 0, 0 < (κ ^ n) x A

/-- Definitional unfolding of `IsPhiIrreducible`. -/
theorem isPhiIrreducible_def (κ : Kernel S S) (φ : Measure S) :
    IsPhiIrreducible κ φ =
      (∀ x : S, ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < φ A → ∃ n > 0, 0 < (κ ^ n) x A) := by
  rfl

@[simp, grind =]
theorem isPhiIrreducible_iff {κ : Kernel S S} {φ : Measure S} :
    IsPhiIrreducible κ φ ↔
      ∀ x : S, ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < φ A → ∃ n > 0, 0 < (κ ^ n) x A := by
  rfl

/-- For a Markov kernel `κ`, positive-step `IsPhiIrreducible κ φ` is equivalent to Mathlib's
`ProbabilityTheory.Kernel.IsIrreducible φ κ`. -/
theorem isPhiIrreducible_iff_isIrreducible {κ : Kernel S S} [IsMarkovKernel κ] {φ : Measure S} :
    IsPhiIrreducible κ φ ↔ ProbabilityTheory.Kernel.IsIrreducible φ κ := by
  rw [isPhiIrreducible_iff, Kernel.isIrreducible_iff_lintegral_visitCount_pos]
  refine ⟨fun h A hA hφ x ↦ ?_, fun h x A hA hφ ↦ ?_⟩
  · obtain ⟨n, hn, hpos⟩ := h x hA hφ
    rw [Kernel.lintegral_visitCount_dirac κ x hA]
    have hle : (κ ^ n) x A ≤ ∑' m : ℕ, (κ ^ (m + 1)) x A := by
      have hm : (n - 1) + 1 = n := Nat.sub_add_cancel hn
      rw [← hm]
      exact le_tsum (f := fun m : ℕ ↦ (κ ^ (m + 1)) x A) (n - 1)
    exact hpos.trans_le hle
  · have hpos := h hA hφ x
    rw [Kernel.lintegral_visitCount_dirac κ x hA] at hpos
    by_contra! hzero
    exact hpos.ne' (by simp [fun m ↦ le_antisymm (hzero (m + 1) (Nat.succ_pos m)) bot_le])

/-- Set recurrence: a measurable set `A` is recurrent for `κ` if the expected occupation count
`∫⁻ ω, totalOccupation A ω ∂markovChainLaw (Measure.dirac x) κ` is `⊤` for every `x ∈ A`. -/
def IsSetRecurrent (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) : Prop :=
  MeasurableSet A ∧ ∀ x ∈ A,
    ∫⁻ ω, totalOccupation A ω ∂markovChainLaw (Measure.dirac x) κ = ⊤

/-- Definitional unfolding of `IsSetRecurrent`. -/
theorem isSetRecurrent_def (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) :
    IsSetRecurrent κ A =
      (MeasurableSet A ∧ ∀ x ∈ A,
        ∫⁻ ω, totalOccupation A ω ∂markovChainLaw (Measure.dirac x) κ = ⊤) := by
  rfl

@[simp, grind =]
theorem isSetRecurrent_iff {κ : Kernel S S} [IsMarkovKernel κ] {A : Set S} :
    IsSetRecurrent κ A ↔
      MeasurableSet A ∧ ∀ x ∈ A,
        ∫⁻ ω, totalOccupation A ω ∂markovChainLaw (Measure.dirac x) κ = ⊤ := by
  rfl

/-- Chain recurrence: `κ` is `ψ`-irreducible and every measurable `ψ`-positive set is recurrent. -/
def IsChainRecurrent (κ : Kernel S S) [IsMarkovKernel κ] (ψ : Measure S) : Prop :=
  IsPhiIrreducible κ ψ ∧ ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < ψ A → IsSetRecurrent κ A

/-- Definitional unfolding of `IsChainRecurrent`. -/
theorem isChainRecurrent_def (κ : Kernel S S) [IsMarkovKernel κ] (ψ : Measure S) :
    IsChainRecurrent κ ψ =
      (IsPhiIrreducible κ ψ ∧ ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < ψ A → IsSetRecurrent κ A) := by
  rfl

@[simp, grind =]
theorem isChainRecurrent_iff {κ : Kernel S S} [IsMarkovKernel κ] {ψ : Measure S} :
    IsChainRecurrent κ ψ ↔
      IsPhiIrreducible κ ψ ∧ ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < ψ A → IsSetRecurrent κ A := by
  rfl

/-- Set positivity: a measurable set `A` is positive for `κ` if
`0 < Filter.limsup (fun n ↦ (κ ^ n) x A) atTop` for all `x ∈ A`. -/
def IsSetPositive (κ : Kernel S S) (A : Set S) : Prop :=
  MeasurableSet A ∧ ∀ x ∈ A, 0 < Filter.limsup (fun n : ℕ ↦ (κ ^ n) x A) atTop

/-- Definitional unfolding of `IsSetPositive`. -/
theorem isSetPositive_def (κ : Kernel S S) (A : Set S) :
    IsSetPositive κ A =
      (MeasurableSet A ∧ ∀ x ∈ A, 0 < Filter.limsup (fun n : ℕ ↦ (κ ^ n) x A) atTop) := by
  rfl

@[simp, grind =]
theorem isSetPositive_iff {κ : Kernel S S} {A : Set S} :
    IsSetPositive κ A ↔
      MeasurableSet A ∧ ∀ x ∈ A, 0 < Filter.limsup (fun n : ℕ ↦ (κ ^ n) x A) atTop := by
  rfl

/-- Chain positive recurrence: `κ` is `ψ`-irreducible and every measurable `ψ`-positive set is
positive. -/
def IsChainPositiveRecurrent (κ : Kernel S S) (ψ : Measure S) : Prop :=
  IsPhiIrreducible κ ψ ∧ ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < ψ A → IsSetPositive κ A

/-- Definitional unfolding of `IsChainPositiveRecurrent`. -/
theorem isChainPositiveRecurrent_def (κ : Kernel S S) (ψ : Measure S) :
    IsChainPositiveRecurrent κ ψ =
      (IsPhiIrreducible κ ψ ∧ ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < ψ A → IsSetPositive κ A) := by
  rfl

@[simp, grind =]
theorem isChainPositiveRecurrent_iff {κ : Kernel S S} {ψ : Measure S} :
    IsChainPositiveRecurrent κ ψ ↔
      IsPhiIrreducible κ ψ ∧ ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < ψ A → IsSetPositive κ A := by
  rfl

/-- Set Harris recurrence: a measurable set `A` is Harris recurrent for `κ` if
`markovChainLaw (Measure.dirac x) κ {ω | totalOccupation A ω = ⊤} = 1` for every `x ∈ A`. -/
def IsSetHarrisRecurrent (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) : Prop :=
  MeasurableSet A ∧ ∀ x ∈ A,
    markovChainLaw (Measure.dirac x) κ {ω : ℕ → S | totalOccupation A ω = ⊤} = 1

/-- Definitional unfolding of `IsSetHarrisRecurrent`. -/
theorem isSetHarrisRecurrent_def (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) :
    IsSetHarrisRecurrent κ A =
      (MeasurableSet A ∧ ∀ x ∈ A,
        markovChainLaw (Measure.dirac x) κ {ω : ℕ → S | totalOccupation A ω = ⊤} = 1) := by
  rfl

@[simp, grind =]
theorem isSetHarrisRecurrent_iff {κ : Kernel S S} [IsMarkovKernel κ] {A : Set S} :
    IsSetHarrisRecurrent κ A ↔
      MeasurableSet A ∧ ∀ x ∈ A,
        markovChainLaw (Measure.dirac x) κ {ω : ℕ → S | totalOccupation A ω = ⊤} = 1 := by
  rfl

/-- Chain Harris recurrence: `κ` is `ψ`-irreducible and every measurable `ψ`-positive set is Harris
recurrent. -/
def IsChainHarrisRecurrent (κ : Kernel S S) [IsMarkovKernel κ] (ψ : Measure S) : Prop :=
  IsPhiIrreducible κ ψ ∧ ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < ψ A → IsSetHarrisRecurrent κ A

/-- Definitional unfolding of `IsChainHarrisRecurrent`. -/
theorem isChainHarrisRecurrent_def (κ : Kernel S S) [IsMarkovKernel κ] (ψ : Measure S) :
    IsChainHarrisRecurrent κ ψ =
      (IsPhiIrreducible κ ψ ∧
        ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < ψ A → IsSetHarrisRecurrent κ A) := by
  rfl

@[simp, grind =]
theorem isChainHarrisRecurrent_iff {κ : Kernel S S} [IsMarkovKernel κ] {ψ : Measure S} :
    IsChainHarrisRecurrent κ ψ ↔
      IsPhiIrreducible κ ψ ∧
        ∀ ⦃A : Set S⦄, MeasurableSet A → 0 < ψ A → IsSetHarrisRecurrent κ A := by
  rfl

private lemma measurableSet_avoid_and_freq [MeasurableSingletonClass S] {A : Set S}
    (hA : MeasurableSet A) (x : S) (N : ℕ) :
    MeasurableSet {ω : ℕ → S | (∀ n ≥ N, ω n ∉ A) ∧ (∃ᶠ n in atTop, ω n = x)} := by
  have h₁ : {ω : ℕ → S | ∀ n ≥ N, ω n ∉ A} =
      ⋂ n : ℕ, ⋂ (_ : N ≤ n), (fun ω : ℕ → S ↦ ω n) ⁻¹' Aᶜ := by
    ext ω; simp
  have h₂ : {ω : ℕ → S | ∃ᶠ n in atTop, ω n = x} =
      ⋂ m : ℕ, ⋃ n ≥ m, (fun ω : ℕ → S ↦ ω n) ⁻¹' {x} := by
    ext ω; simp [Filter.frequently_atTop]
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [h₁]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      hA.compl.preimage (measurable_pi_apply n)
  · rw [h₂]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ (measurableSet_singleton x).preimage (measurable_pi_apply n)

/-- On any state space with measurable singletons, `IsChainHarrisRecurrent κ ψ` (requiring return
from `x ∈ A` plus `ψ`-irreducibility) is equivalent to global
`ProbabilityTheory.Kernel.IsHarrisRecurrent κ ψ` (from every `x : S`). -/
theorem isChainHarrisRecurrent_iff_isHarrisRecurrent [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {ψ : Measure S} :
    IsChainHarrisRecurrent κ ψ ↔ ProbabilityTheory.Kernel.IsHarrisRecurrent κ ψ := by
  refine ⟨fun ⟨hirr, hset⟩ ↦ ?_, fun hg ↦ ?_⟩
  · rw [Kernel.isHarrisRecurrent_iff]
    intro x A hA hψA
    by_cases hxA : x ∈ A
    · have h1 := (hset hA hψA).2 x hxA
      simpa only [totalOccupation_eq_top_iff] using h1
    · have hB_meas : MeasurableSet (A ∪ {x}) := hA.union (measurableSet_singleton x)
      have hψB : 0 < ψ (A ∪ {x}) := hψA.trans_le (measure_mono subset_union_left)
      have hBx : markovChainLaw (Measure.dirac x) κ
          {ω : ℕ → S | ∃ᶠ t in atTop, ω t ∈ A ∪ {x}} = 1 := by
        simpa only [totalOccupation_eq_top_iff] using (hset hB_meas hψB).2 x (Or.inr rfl)
      obtain ⟨m, hm_pos, hm_reach⟩ := hirr x hA hψA
      let E : ℕ → Set (ℕ → S) := fun N ↦
        {ω | (∀ n ≥ N, ω n ∉ A) ∧ (∃ᶠ n in atTop, ω n = x)}
      have hE_meas : ∀ N, MeasurableSet (E N) := fun N ↦ measurableSet_avoid_and_freq hA x N
      let τ : ℕ → (ℕ → S) → WithTop ℕ := fun N ↦
        hittingAfter (fun n (w : ℕ → S) ↦ w n) {x} N
      have hτ_stop : ∀ N, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (τ N) := fun N ↦
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ S)).isStoppingTime_hittingAfter
          (measurableSet_singleton x)
      have hτ_val : ∀ N ω, τ N ω ≠ ⊤ → stoppedValue (fun n (w : ℕ → S) ↦ w n) (τ N) ω = x :=
        fun N ω hfin ↦ mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hfin)
      have hE_shift : ∀ N ω, ω ∈ E N → τ N ω ≠ ⊤ ∧
          stoppedValue (fun n ↦ (shift S)^[n]) (τ N) ω ∈ E 0 := by
        intro N ω ⟨havoid, hfreq⟩
        obtain ⟨k, hkN, hkx⟩ := (Filter.frequently_atTop.mp hfreq) N
        have hfin : τ N ω ≠ ⊤ :=
          ne_top_of_le_ne_top (WithTop.coe_ne_top (a := k))
            (hittingAfter_le_of_mem hkN (mem_singleton_iff.mpr hkx))
        refine ⟨hfin, fun j _ ↦ ?_, Filter.frequently_atTop.mpr fun M ↦ ?_⟩
        · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
          have hN_le : N ≤ t := WithTop.coe_le_coe.mp
            (ht ▸ (MeasureTheory.le_hittingAfter ω : (N : WithTop ℕ) ≤ τ N ω))
          have huntop : (τ N ω).untopA = t := by
            rw [← ht, WithTop.untopA, WithTop.untopD_coe]
          simp only [stoppedValue, huntop, shift_iterate_apply]
          exact havoid (j + t) (by omega)
        · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
          obtain ⟨r, hr, hrx⟩ := (Filter.frequently_atTop.mp hfreq) (M + t)
          have huntop : (τ N ω).untopA = t := by
            rw [← ht, WithTop.untopA, WithTop.untopD_coe]
          refine ⟨r - t, by omega, ?_⟩
          rw [stoppedValue, huntop, shift_iterate_apply, Nat.sub_add_cancel (by omega), hrx]
      have hE0_zero : markovChainLaw (Measure.dirac x) κ (E 0) = 0 := by
        let H : Set (ℕ → S) := (fun ω : ℕ → S ↦ ω m) ⁻¹' Aᶜ
        have hH_m : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) m] H :=
          Filtration.adapted_piLE (X := fun _ : ℕ ↦ S) m hA.compl
        have hle_τ : ∀ ω, (m : WithTop ℕ) ≤ τ m ω := fun ω ↦ MeasureTheory.le_hittingAfter ω
        have hH_τ : MeasurableSet[(hτ_stop m).measurableSpace] H := by
          refine ⟨(le_iSup (Filtration.piLE (X := fun _ : ℕ ↦ S)) m) H hH_m, fun i ↦ ?_⟩
          by_cases hmi : m ≤ i
          · exact (Filtration.piLE.mono hmi _ hH_m).inter ((hτ_stop m).measurableSet_le i)
          · convert @MeasurableSet.empty (ℕ → S) (Filtration.piLE i)
            ext ω
            simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            intro _ hle
            exact hmi (WithTop.coe_le_coe.mp ((hle_τ ω).trans hle))
        have hsub : E 0 ⊆ (H ∩ {ω | τ m ω ≠ ⊤}) ∩
            stoppedValue (fun n ↦ (shift S)^[n]) (τ m) ⁻¹' E 0 := by
          intro ω hω
          have hωm : ω ∈ E m := ⟨fun n _ ↦ hω.1 n (Nat.zero_le n), hω.2⟩
          obtain ⟨hfin, hsh⟩ := hE_shift m ω hωm
          exact ⟨⟨hω.1 m (Nat.zero_le m), hfin⟩, hsh⟩
        have hsmul := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
          (Measure.dirac x) κ (hτ_stop m) hH_τ (fun ω hω ↦ hτ_val m ω hω.2)
        have hθ_meas : Measurable (stoppedValue (fun n ↦ (shift S)^[n]) (τ m)) :=
          measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
            (hτ_stop m).measurable'
        have hineq : markovChainLaw (Measure.dirac x) κ (E 0) ≤
            markovChainLaw (Measure.dirac x) κ H *
              markovChainLaw (Measure.dirac x) κ (E 0) := by
          calc markovChainLaw (Measure.dirac x) κ (E 0)
              ≤ markovChainLaw (Measure.dirac x) κ
                  ((H ∩ {ω | τ m ω ≠ ⊤}) ∩
                    stoppedValue (fun n ↦ (shift S)^[n]) (τ m) ⁻¹' E 0) := measure_mono hsub
            _ = (((markovChainLaw (Measure.dirac x) κ).restrict (H ∩ {ω | τ m ω ≠ ⊤})).map
                  (stoppedValue (fun n ↦ (shift S)^[n]) (τ m))) (E 0) := by
                rw [Measure.map_apply hθ_meas (hE_meas 0),
                  Measure.restrict_apply (hθ_meas (hE_meas 0)), inter_comm]
            _ = markovChainLaw (Measure.dirac x) κ (H ∩ {ω | τ m ω ≠ ⊤}) *
                  markovChainLaw (Measure.dirac x) κ (E 0) := by
                rw [hsmul, smul_apply, smul_eq_mul]
            _ ≤ markovChainLaw (Measure.dirac x) κ H *
                  markovChainLaw (Measure.dirac x) κ (E 0) :=
                mul_le_mul_left (measure_mono inter_subset_left) _
        have hH_lt_one : markovChainLaw (Measure.dirac x) κ H < 1 := by
          have hHit : markovChainLaw (Measure.dirac x) κ Hᶜ = (κ ^ m) x A := by
            change markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → S ↦ ω m) ⁻¹' Aᶜᶜ) = _
            rw [compl_compl, ← Measure.map_apply (measurable_pi_apply m) hA,
              Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ m).measurable]
          have hsum := prob_compl_eq_one_sub (μ := markovChainLaw (Measure.dirac x) κ)
            (hA.compl.preimage (measurable_pi_apply m))
          rw [hHit] at hsum
          exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hm_reach.ne'
            |>.trans_eq' (by
              have hadd := measure_add_measure_compl (μ := markovChainLaw (Measure.dirac x) κ)
                (s := H) (hA.compl.preimage (measurable_pi_apply m))
              rw [measure_univ, hHit] at hadd
              exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
                hadd).symm)
        by_contra hne0
        have hlt : markovChainLaw (Measure.dirac x) κ H *
            markovChainLaw (Measure.dirac x) κ (E 0) <
            1 * markovChainLaw (Measure.dirac x) κ (E 0) :=
          ENNReal.mul_lt_mul_left hne0 (measure_ne_top _ _) hH_lt_one
        rw [one_mul] at hlt
        exact hlt.not_ge hineq
      have hEN_zero : ∀ N, markovChainLaw (Measure.dirac x) κ (E N) = 0 := fun N ↦ by
        have hsubN : E N ⊆ (univ ∩ {ω | τ N ω ≠ ⊤}) ∩
            stoppedValue (fun n ↦ (shift S)^[n]) (τ N) ⁻¹' E 0 := by
          intro ω hω
          obtain ⟨hfin, hsh⟩ := hE_shift N ω hω
          exact ⟨⟨mem_univ ω, hfin⟩, hsh⟩
        have hsmulN := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
          (Measure.dirac x) κ (hτ_stop N) MeasurableSet.univ (fun ω hω ↦ hτ_val N ω hω.2)
        have hθN_meas : Measurable (stoppedValue (fun n ↦ (shift S)^[n]) (τ N)) :=
          measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
            (hτ_stop N).measurable'
        refine le_antisymm ?_ bot_le
        calc markovChainLaw (Measure.dirac x) κ (E N)
            ≤ (((markovChainLaw (Measure.dirac x) κ).restrict (univ ∩ {ω | τ N ω ≠ ⊤})).map
                (stoppedValue (fun n ↦ (shift S)^[n]) (τ N))) (E 0) := by
              rw [Measure.map_apply hθN_meas (hE_meas 0),
                Measure.restrict_apply (hθN_meas (hE_meas 0)), inter_comm]
              exact measure_mono hsubN
          _ = markovChainLaw (Measure.dirac x) κ (univ ∩ {ω | τ N ω ≠ ⊤}) *
                markovChainLaw (Measure.dirac x) κ (E 0) := by
              rw [hsmulN, smul_apply, smul_eq_mul]
          _ = 0 := by rw [hE0_zero, mul_zero]
      have hunion_zero : markovChainLaw (Measure.dirac x) κ (⋃ N : ℕ, E N) = 0 :=
        measure_iUnion_null hEN_zero
      have hcov : {ω : ℕ → S | ∃ᶠ t in atTop, ω t ∈ A ∪ {x}} ⊆
          {ω : ℕ → S | ∃ᶠ t in atTop, ω t ∈ A} ∪ ⋃ N : ℕ, E N := by
        intro ω hω
        by_cases hωA : ∃ᶠ t in atTop, ω t ∈ A
        · exact Or.inl hωA
        · right
          have hωx : ∃ᶠ t in atTop, ω t = x := by
            have hor : (∃ᶠ t in atTop, ω t ∈ A) ∨ (∃ᶠ t in atTop, ω t ∈ ({x} : Set S)) :=
              Filter.frequently_or_distrib.mp hω
            simpa using hor.resolve_left hωA
          rw [Filter.not_frequently, Filter.eventually_atTop] at hωA
          obtain ⟨N, hN⟩ := hωA
          exact mem_iUnion.mpr ⟨N, hN, hωx⟩
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞)
          = markovChainLaw (Measure.dirac x) κ {ω : ℕ → S | ∃ᶠ t in atTop, ω t ∈ A ∪ {x}} :=
            hBx.symm
        _ ≤ markovChainLaw (Measure.dirac x) κ
              ({ω : ℕ → S | ∃ᶠ t in atTop, ω t ∈ A} ∪ ⋃ N : ℕ, E N) := measure_mono hcov
        _ ≤ markovChainLaw (Measure.dirac x) κ {ω : ℕ → S | ∃ᶠ t in atTop, ω t ∈ A} +
              markovChainLaw (Measure.dirac x) κ (⋃ N : ℕ, E N) := measure_union_le _ _
        _ = markovChainLaw (Measure.dirac x) κ {ω : ℕ → S | ∃ᶠ t in atTop, ω t ∈ A} := by
            rw [hunion_zero, add_zero]
  · refine ⟨isPhiIrreducible_iff_isIrreducible.mpr hg.isIrreducible, fun A hA hψA ↦ ⟨hA, ?_⟩⟩
    intro x _
    rw [Kernel.isHarrisRecurrent_iff] at hg
    simpa only [totalOccupation_eq_top_iff] using hg x hA hψA

/-- Strong aperiodicity of a transition kernel `κ`: there exist a measurable set `A` and a nonzero
measure `ν₁` with `0 < ν₁ A` such that `ν₁ B ≤ κ x B` for all `x ∈ A` and measurable `B`. -/
def IsStronglyAperiodic (κ : Kernel S S) : Prop :=
  ∃ (A : Set S) (ν₁ : Measure S),
    MeasurableSet A ∧ ν₁ ≠ 0 ∧ 0 < ν₁ A ∧ ∀ x ∈ A, ∀ ⦃B : Set S⦄, MeasurableSet B → ν₁ B ≤ κ x B

/-- Definitional unfolding of `IsStronglyAperiodic`. -/
theorem isStronglyAperiodic_def (κ : Kernel S S) :
    IsStronglyAperiodic κ =
      (∃ (A : Set S) (ν₁ : Measure S),
        MeasurableSet A ∧ ν₁ ≠ 0 ∧ 0 < ν₁ A ∧
          ∀ x ∈ A, ∀ ⦃B : Set S⦄, MeasurableSet B → ν₁ B ≤ κ x B) := by
  rfl

@[simp, grind =]
theorem isStronglyAperiodic_iff {κ : Kernel S S} :
    IsStronglyAperiodic κ ↔
      ∃ (A : Set S) (ν₁ : Measure S),
        MeasurableSet A ∧ ν₁ ≠ 0 ∧ 0 < ν₁ A ∧
          ∀ x ∈ A, ∀ ⦃B : Set S⦄, MeasurableSet B → ν₁ B ≤ κ x B := by
  rfl

/-- One-step minorization condition on a measurable set `C`: `0 < δ`, `ν` is a probability measure
supported on `C` (`ν C = 1` and `ν Cᶜ = 0`), and `ENNReal.ofReal δ * C.indicator 1 x * ν A ≤ κ x A`
for all `x` and measurable `A`. -/
def SatisfiesMinorization (κ : Kernel S S) (C : Set S) (δ : ℝ) (ν : Measure S) : Prop :=
  0 < δ ∧ MeasurableSet C ∧ IsProbabilityMeasure ν ∧ ν C = 1 ∧ ν Cᶜ = 0 ∧
    IsSmallSetDoeblinMinorized κ C δ ν

/-- Definitional unfolding of `SatisfiesMinorization`. -/
theorem satisfiesMinorization_def (κ : Kernel S S) (C : Set S) (δ : ℝ) (ν : Measure S) :
    SatisfiesMinorization κ C δ ν =
      (0 < δ ∧ MeasurableSet C ∧ IsProbabilityMeasure ν ∧ ν C = 1 ∧ ν Cᶜ = 0 ∧
        IsSmallSetDoeblinMinorized κ C δ ν) := by
  rfl

@[simp, grind =]
theorem satisfiesMinorization_iff {κ : Kernel S S} {C : Set S} {δ : ℝ} {ν : Measure S} :
    SatisfiesMinorization κ C δ ν ↔
      0 < δ ∧ MeasurableSet C ∧ IsProbabilityMeasure ν ∧ ν C = 1 ∧ ν Cᶜ = 0 ∧
        IsSmallSetDoeblinMinorized κ C δ ν := by
  rfl

/-- Equivalence between `SatisfiesMinorization` and the indicator inequality
`ENNReal.ofReal δ * C.indicator 1 x * ν A ≤ κ x A` for all `x` and measurable `A`. -/
theorem satisfiesMinorization_iff_indicator_le {κ : Kernel S S} {C : Set S} {δ : ℝ}
    {ν : Measure S} :
    SatisfiesMinorization κ C δ ν ↔
      0 < δ ∧ MeasurableSet C ∧ IsProbabilityMeasure ν ∧ ν C = 1 ∧ ν Cᶜ = 0 ∧
        ∀ (x : S) ⦃A : Set S⦄, MeasurableSet A →
          ENNReal.ofReal δ * C.indicator 1 x * ν A ≤ κ x A := by
  rw [satisfiesMinorization_iff, isSmallSetDoeblinMinorized_iff]
  refine and_congr_right fun hδ ↦ and_congr_right fun _ ↦ and_congr_right fun hprob ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x A hA ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x ∈ C
    · simpa [hx] using h.2.2 x hx hA
    · simp [hx]
  · refine ⟨hδ.le, hprob, fun x hx A hA ↦ ?_⟩
    simpa [hx] using h x hA

/-- Any kernel satisfying `SatisfiesMinorization κ C δ ν` is strongly aperiodic. -/
theorem SatisfiesMinorization.isStronglyAperiodic {κ : Kernel S S} {C : Set S} {δ : ℝ}
    {ν : Measure S} (h : SatisfiesMinorization κ C δ ν) :
    IsStronglyAperiodic κ := by
  obtain ⟨hδ, hC, _, hνC, _, hmin⟩ := h
  have hpos : 0 < (ENNReal.ofReal δ • ν) C := by
    simp [hνC, hδ]
  refine ⟨C, ENNReal.ofReal δ • ν, hC, ?_, hpos, fun x hx B hB ↦ ?_⟩
  · intro h0
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  · simpa using hmin.le_apply hx hB

/-- Small-set property (`(m, ν_m)`-smallness): `0 < m`, `C` is measurable, `ν_m` is nonzero, and
`ν_m B ≤ (κ ^ m) x B` for all `x ∈ C` and measurable `B`. -/
def IsSmallSet (κ : Kernel S S) (C : Set S) (m : ℕ) (ν_m : Measure S) : Prop :=
  0 < m ∧ MeasurableSet C ∧ ν_m ≠ 0 ∧
    ∀ x ∈ C, ∀ ⦃B : Set S⦄, MeasurableSet B → ν_m B ≤ (κ ^ m) x B

/-- Definitional unfolding of `IsSmallSet`. -/
theorem isSmallSet_def (κ : Kernel S S) (C : Set S) (m : ℕ) (ν_m : Measure S) :
    IsSmallSet κ C m ν_m =
      (0 < m ∧ MeasurableSet C ∧ ν_m ≠ 0 ∧
        ∀ x ∈ C, ∀ ⦃B : Set S⦄, MeasurableSet B → ν_m B ≤ (κ ^ m) x B) := by
  rfl

@[simp, grind =]
theorem isSmallSet_iff {κ : Kernel S S} {C : Set S} {m : ℕ} {ν_m : Measure S} :
    IsSmallSet κ C m ν_m ↔
      0 < m ∧ MeasurableSet C ∧ ν_m ≠ 0 ∧
        ∀ x ∈ C, ∀ ⦃B : Set S⦄, MeasurableSet B → ν_m B ≤ (κ ^ m) x B := by
  rfl

/-- `SatisfiesMinorization κ C δ ν` implies that `C` is `(1, ENNReal.ofReal δ • ν)`-small. -/
theorem SatisfiesMinorization.isSmallSet {κ : Kernel S S} {C : Set S} {δ : ℝ} {ν : Measure S}
    (h : SatisfiesMinorization κ C δ ν) :
    IsSmallSet κ C 1 (ENNReal.ofReal δ • ν) := by
  obtain ⟨hδ, hC, _, hνC, _, hmin⟩ := h
  have hne : ENNReal.ofReal δ • ν ≠ 0 := by
    intro h0
    have hpos : 0 < (ENNReal.ofReal δ • ν) C := by simp [hνC, hδ]
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨one_pos, hC, hne, fun x hx B hB ↦ ?_⟩
  rw [pow_one]
  simpa using hmin.le_apply hx hB

/-- Sampled transition kernel `K_a(x, B) = ∑' n : ℕ, a {n} * (κ ^ n) x B` associated with a
sampling distribution `a : Measure ℕ`. -/
def sampledKernel (κ : Kernel S S) (a : Measure ℕ) : Kernel S S where
  toFun x := Measure.sum fun n : ℕ ↦ a {n} • (κ ^ n) x
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    have heq : (fun x ↦ (Measure.sum fun n : ℕ ↦ a {n} • (κ ^ n) x) B) =
        fun x ↦ ∑' n : ℕ, a {n} * (κ ^ n) x B := by
      ext x
      simp [Measure.sum_apply _ hB]
    rw [heq]
    exact Measurable.tsum fun n ↦ ((κ ^ n).measurable_coe hB).const_mul (a {n})

/-- Definitional unfolding of `sampledKernel` at state `x`. -/
theorem sampledKernel_def (κ : Kernel S S) (a : Measure ℕ) (x : S) :
    sampledKernel κ a x = Measure.sum fun n : ℕ ↦ a {n} • (κ ^ n) x := by
  rfl

@[simp, grind =]
theorem sampledKernel_apply (κ : Kernel S S) (a : Measure ℕ) (x : S) {B : Set S}
    (hB : MeasurableSet B) :
    sampledKernel κ a x B = ∑' n : ℕ, a {n} * (κ ^ n) x B := by
  simp [sampledKernel, Measure.sum_apply _ hB]

/-- For a probability measure `a` on `ℕ` and Markov kernel `κ`, `sampledKernel κ a` is a Markov
kernel. -/
instance instIsMarkovKernelSampledKernel (κ : Kernel S S) [IsMarkovKernel κ] (a : Measure ℕ)
    [IsProbabilityMeasure a] : IsMarkovKernel (sampledKernel κ a) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [sampledKernel_apply κ a x MeasurableSet.univ]
  simp only [measure_univ, mul_one]
  have hsum : ∑' n : ℕ, a {n} = a Set.univ := by
    have huniv : (Set.univ : Set ℕ) = ⋃ n : ℕ, ({n} : Set ℕ) := by ext n; simp
    rw [huniv, measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ ↦ measurableSet_singleton _)]
  rw [hsum, measure_univ]

/-- Sampling at `Measure.dirac m` recovers the `m`-skeleton `κ ^ m`. -/
@[simp]
theorem sampledKernel_dirac (κ : Kernel S S) (m : ℕ) :
    sampledKernel κ (Measure.dirac m) = κ ^ m := by
  ext x B hB
  rw [sampledKernel_apply κ (Measure.dirac m) x hB, tsum_eq_single m]
  · simp
  · intro n hnm
    have h0 : (Measure.dirac m : Measure ℕ) {n} = 0 := by
      simp [Measure.dirac_apply' m (measurableSet_singleton n), hnm]
    simp [h0]

/-- Petite-set property (`(a, ν_a)`-petiteness): `a` is a probability measure on `ℕ`, `C` is
measurable, `ν_a` is nonzero, and `ν_a B ≤ sampledKernel κ a x B` for all `x ∈ C` and measurable
`B`. -/
def IsPetiteSet (κ : Kernel S S) (C : Set S) (a : Measure ℕ) (ν_a : Measure S) : Prop :=
  IsProbabilityMeasure a ∧ MeasurableSet C ∧ ν_a ≠ 0 ∧
    ∀ x ∈ C, ∀ ⦃B : Set S⦄, MeasurableSet B → ν_a B ≤ sampledKernel κ a x B

/-- Definitional unfolding of `IsPetiteSet`. -/
theorem isPetiteSet_def (κ : Kernel S S) (C : Set S) (a : Measure ℕ) (ν_a : Measure S) :
    IsPetiteSet κ C a ν_a =
      (IsProbabilityMeasure a ∧ MeasurableSet C ∧ ν_a ≠ 0 ∧
        ∀ x ∈ C, ∀ ⦃B : Set S⦄, MeasurableSet B → ν_a B ≤ sampledKernel κ a x B) := by
  rfl

@[simp, grind =]
theorem isPetiteSet_iff {κ : Kernel S S} {C : Set S} {a : Measure ℕ} {ν_a : Measure S} :
    IsPetiteSet κ C a ν_a ↔
      IsProbabilityMeasure a ∧ MeasurableSet C ∧ ν_a ≠ 0 ∧
        ∀ x ∈ C, ∀ ⦃B : Set S⦄, MeasurableSet B → ν_a B ≤ sampledKernel κ a x B := by
  rfl

/-- Every `(m, ν_m)`-small set (`0 < m`) is `(Measure.dirac m, ν_m)`-petite, with sampling law
supported on positive integers `Set.Ioi 0`. -/
theorem IsSmallSet.isPetiteSet_dirac {κ : Kernel S S} {C : Set S} {m : ℕ} {ν_m : Measure S}
    (h : IsSmallSet κ C m ν_m) :
    IsPetiteSet κ C (Measure.dirac m) ν_m ∧ (Measure.dirac m : Measure ℕ) (Set.Ioi 0) = 1 := by
  obtain ⟨hm, hC, hν, hle⟩ := h
  refine ⟨⟨inferInstance, hC, hν, fun x hx B hB ↦ ?_⟩, ?_⟩
  · rw [sampledKernel_dirac]
    exact hle x hx hB
  · simp [Measure.dirac_apply' m (measurableSet_Ioi), hm]

/-- Foster–Lyapunov geometric drift condition (`(V4)`): `f : S → ℝ` is measurable with `1 ≤ f x`
everywhere, `C` is measurable, `0 < beta`, `0 ≤ b`, and
`(∫ y, f y ∂(κ x)) - f x ≤ -beta * f x + C.indicator (fun _ ↦ b) x` for all `x`. -/
def SatisfiesGeometricDrift (κ : Kernel S S) (f : S → ℝ) (C : Set S) (beta b : ℝ) : Prop :=
  Measurable f ∧ (∀ x, 1 ≤ f x) ∧ MeasurableSet C ∧ 0 < beta ∧ 0 ≤ b ∧
    ∀ x, Integrable f (κ x) ∧
      (∫ y, f y ∂(κ x)) - f x ≤ -beta * f x + C.indicator (fun _ ↦ b) x

/-- Definitional unfolding of `SatisfiesGeometricDrift`. -/
theorem satisfiesGeometricDrift_def (κ : Kernel S S) (f : S → ℝ) (C : Set S) (beta b : ℝ) :
    SatisfiesGeometricDrift κ f C beta b =
      (Measurable f ∧ (∀ x, 1 ≤ f x) ∧ MeasurableSet C ∧ 0 < beta ∧ 0 ≤ b ∧
        ∀ x, Integrable f (κ x) ∧
          (∫ y, f y ∂(κ x)) - f x ≤ -beta * f x + C.indicator (fun _ ↦ b) x) := by
  rfl

@[simp, grind =]
theorem satisfiesGeometricDrift_iff {κ : Kernel S S} {f : S → ℝ} {C : Set S} {beta b : ℝ} :
    SatisfiesGeometricDrift κ f C beta b ↔
      Measurable f ∧ (∀ x, 1 ≤ f x) ∧ MeasurableSet C ∧ 0 < beta ∧ 0 ≤ b ∧
        ∀ x, Integrable f (κ x) ∧
          (∫ y, f y ∂(κ x)) - f x ≤ -beta * f x + C.indicator (fun _ ↦ b) x := by
  rfl

/-- Rearranged one-step expectation bound
`∫ y, f y ∂(κ x) ≤ (1 - beta) * f x + C.indicator (fun _ ↦ b) x` from `SatisfiesGeometricDrift`. -/
theorem SatisfiesGeometricDrift.integral_le {κ : Kernel S S} {f : S → ℝ} {C : Set S} {beta b : ℝ}
    (h : SatisfiesGeometricDrift κ f C beta b) (x : S) :
    ∫ y, f y ∂(κ x) ≤ (1 - beta) * f x + C.indicator (fun _ ↦ b) x := by
  have hd := (h.2.2.2.2.2 x).2
  linarith

end ContinuousMarkovChains

end Papers.arxiv_2306_16502
