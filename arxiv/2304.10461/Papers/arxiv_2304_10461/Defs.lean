module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Alexeenko, Vasileios Charisopoulos,
   "Reducing Aggregate Electric Vehicle Battery Capacity through Sharing", arXiv:2304.10461
   (v2), https://arxiv.org/abs/2304.10461. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile

/-!
# Core Definitions for Shared EV Battery Capacity Planning

Core mathematical definitions and basic API for the EV battery capacity planning model with and
without a shared battery resource.

## Main declarations

- `shortfall`, `totalShortfall`: individual and aggregate battery energy shortfall `(ξ_i - x_i)_+`.
- `AllocationRule`, `IsValidAllocation`: shared battery allocation rules and budget/nonnegativity
  constraints.
- `IsShortfallMinimizing`: shortfall-minimizing allocation rules.
- `IsFeasibleNonSharedStrict`, `IsFeasibleNonShared`: chance constraints for the non-shared
  problem `(P-NS)`.
- `IsFeasibleShared`: chance constraints for the shared problem `(P-S)`.
- `IsFeasibleInnerApprox`: chance constraint for the inner approximation `(P-SI)`.
- `IsFeasibleScenario`: scenario approximation constraints.
- `nonSharedCapacity`, `sharedCapacity`, `quantileCapacity`, `relativeCapacityReduction`:
  objective functions, quantile capacity, and relative capacity savings.

## Source correspondence

- `introduction.tex:56` (`(x)_+ := \max\{x, 0\}`)
- `formulation.tex:10-49`
- `formulation.tex:62-70`
- `results.tex:6-35`
- `results.tex:73-82`
- `study_results.tex:90` (relative capacity reduction)

## Formalization notes

None in this module; see `Papers/arxiv_2304_10461/README.md`.
-/

namespace Papers.arxiv_2304_10461

open MeasureTheory ProbabilityTheory

public section

/-- Individual battery energy shortfall `(ξ - x)_+ := max (ξ - x) 0` for personal battery capacity
`x` and realized trip energy requirement `ξ`. -/
def shortfall (x ξ : ℝ) : ℝ := max (ξ - x) 0

theorem shortfall_def (x ξ : ℝ) : shortfall x ξ = max (ξ - x) 0 := by rfl

@[simp]
theorem shortfall_nonneg (x ξ : ℝ) : 0 ≤ shortfall x ξ := by
  rw [shortfall_def]
  exact le_max_right _ _

@[simp]
theorem shortfall_eq_zero_iff {x ξ : ℝ} : shortfall x ξ = 0 ↔ ξ ≤ x := by
  simp [shortfall_def]

@[simp]
theorem shortfall_pos_iff {x ξ : ℝ} : 0 < shortfall x ξ ↔ x < ξ := by
  simp [shortfall_def]

theorem sub_le_shortfall (x ξ : ℝ) : ξ - x ≤ shortfall x ξ := by
  rw [shortfall_def]
  exact le_max_left _ _

theorem shortfall_of_le {x ξ : ℝ} (h : ξ ≤ x) : shortfall x ξ = 0 :=
  shortfall_eq_zero_iff.mpr h

theorem shortfall_of_ge {x ξ : ℝ} (h : x ≤ ξ) : shortfall x ξ = ξ - x := by
  rw [shortfall_def]
  exact max_eq_left (sub_nonneg.mpr h)

theorem shortfall_antitone_left (ξ : ℝ) : Antitone (fun x ↦ shortfall x ξ) := by
  intro x₁ x₂ hx
  simp only [shortfall_def]
  exact max_le_max_right 0 (sub_le_sub_left hx ξ)

theorem shortfall_monotone_right (x : ℝ) : Monotone (fun ξ ↦ shortfall x ξ) := by
  intro ξ₁ ξ₂ hξ
  simp only [shortfall_def]
  exact max_le_max_right 0 (sub_le_sub_right hξ x)

theorem convexOn_shortfall (ξ : ℝ) : ConvexOn ℝ Set.univ (fun x ↦ shortfall x ξ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [shortfall_def, smul_eq_mul]
  have h0 : 0 ≤ a * max (ξ - x) 0 + b * max (ξ - y) 0 :=
    add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  refine max_le ?_ h0
  have hx : a * (ξ - x) ≤ a * max (ξ - x) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  have hy : b * (ξ - y) ≤ b * max (ξ - y) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hb
  have hlin : ξ - (a * x + b * y) = a * (ξ - x) + b * (ξ - y) := by
    calc ξ - (a * x + b * y) = (a + b) * ξ - (a * x + b * y) := by rw [hab, one_mul]
    _ = a * (ξ - x) + b * (ξ - y) := by ring
  linarith

/-- Aggregate battery energy shortfall `∑ i, (ξ i - x i)_+` across a finite index set `ι` of
drivers. -/
def totalShortfall {ι : Type*} [Fintype ι] (x ξ : ι → ℝ) : ℝ :=
  ∑ i, shortfall (x i) (ξ i)

theorem totalShortfall_def {ι : Type*} [Fintype ι] (x ξ : ι → ℝ) :
    totalShortfall x ξ = ∑ i, shortfall (x i) (ξ i) := by rfl

@[simp]
theorem totalShortfall_nonneg {ι : Type*} [Fintype ι] (x ξ : ι → ℝ) :
    0 ≤ totalShortfall x ξ := by
  rw [totalShortfall_def]
  exact Finset.sum_nonneg fun i _ ↦ shortfall_nonneg (x i) (ξ i)

@[simp]
theorem totalShortfall_zero_index {ι : Type*} [Fintype ι] [IsEmpty ι] (x ξ : ι → ℝ) :
    totalShortfall x ξ = 0 := by
  simp [totalShortfall_def]

theorem shortfall_le_totalShortfall {ι : Type*} [Fintype ι] (x ξ : ι → ℝ) (i : ι) :
    shortfall (x i) (ξ i) ≤ totalShortfall x ξ := by
  rw [totalShortfall_def]
  exact Finset.single_le_sum (fun j _ ↦ shortfall_nonneg (x j) (ξ j)) (Finset.mem_univ i)

theorem sub_le_totalShortfall {ι : Type*} [Fintype ι] (x ξ : ι → ℝ) (i : ι) :
    ξ i - x i ≤ totalShortfall x ξ :=
  (sub_le_shortfall (x i) (ξ i)).trans (shortfall_le_totalShortfall x ξ i)

theorem convexOn_totalShortfall {ι : Type*} [Fintype ι] (ξ : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun x : ι → ℝ ↦ totalShortfall x ξ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [totalShortfall_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [smul_eq_mul] using
    (convexOn_shortfall (ξ i)).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab

/-- An allocation rule `f x ξ s i` assigns to each driver `i` a share of the shared battery
resource `s` given personal battery capacities `x` and realized trip energies `ξ`. -/
abbrev AllocationRule (ι : Type*) : Type _ :=
  (ι → ℝ) → (ι → ℝ) → ℝ → (ι → ℝ)

/-- Validity of a shared battery allocation rule: whenever shared capacity `0 ≤ s`, allocations
are nonnegative and sum to at most `s`. -/
def IsValidAllocation {ι : Type*} [Fintype ι] (f : AllocationRule ι) : Prop :=
  (∀ (x ξ : ι → ℝ) (s : ℝ) (i : ι), 0 ≤ s → 0 ≤ f x ξ s i) ∧
  (∀ (x ξ : ι → ℝ) (s : ℝ), 0 ≤ s → ∑ i, f x ξ s i ≤ s)

theorem isValidAllocation_iff {ι : Type*} [Fintype ι] (f : AllocationRule ι) :
    IsValidAllocation f ↔
      (∀ (x ξ : ι → ℝ) (s : ℝ) (i : ι), 0 ≤ s → 0 ≤ f x ξ s i) ∧
      (∀ (x ξ : ι → ℝ) (s : ℝ), 0 ≤ s → ∑ i, f x ξ s i ≤ s) := by
  rfl

/-- A shortfall-minimizing allocation rule covers every driver's shortfall whenever the shared
capacity `s` is at least the aggregate shortfall `∑ i, (ξ i - x i)_+`. -/
def IsShortfallMinimizing {ι : Type*} [Fintype ι] (f : AllocationRule ι) : Prop :=
  ∀ (x ξ : ι → ℝ) (s : ℝ), totalShortfall x ξ ≤ s → ∀ i, ξ i - x i ≤ f x ξ s i

theorem isShortfallMinimizing_iff {ι : Type*} [Fintype ι] (f : AllocationRule ι) :
    IsShortfallMinimizing f ↔
      ∀ (x ξ : ι → ℝ) (s : ℝ), totalShortfall x ξ ≤ s → ∀ i, ξ i - x i ≤ f x ξ s i := by
  rfl

/-- Strict-inequality feasibility for the non-shared battery sizing problem `(P-NS)`:
`Pr(ξ_i < x_i) ≥ α_i` for every driver `i`. -/
def IsFeasibleNonSharedStrict {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ι → Ω → ℝ) (α : ι → ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, ENNReal.ofReal (α i) ≤ P {ω | ξ i ω < x i}

theorem isFeasibleNonSharedStrict_iff {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ι → Ω → ℝ) (α : ι → ℝ) (x : ι → ℝ) :
    IsFeasibleNonSharedStrict P ξ α x ↔ ∀ i, ENNReal.ofReal (α i) ≤ P {ω | ξ i ω < x i} := by
  rfl

/-- Non-strict feasibility for the non-shared battery sizing problem `(P-NS)`:
`Pr(ξ_i ≤ x_i) ≥ α_i` for every driver `i`. -/
def IsFeasibleNonShared {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ι → Ω → ℝ) (α : ι → ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, ENNReal.ofReal (α i) ≤ P {ω | ξ i ω ≤ x i}

theorem isFeasibleNonShared_iff {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ι → Ω → ℝ) (α : ι → ℝ) (x : ι → ℝ) :
    IsFeasibleNonShared P ξ α x ↔ ∀ i, ENNReal.ofReal (α i) ≤ P {ω | ξ i ω ≤ x i} := by
  rfl

theorem IsFeasibleNonSharedStrict.toIsFeasibleNonShared {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ι → Ω → ℝ} {α : ι → ℝ} {x : ι → ℝ}
    (h : IsFeasibleNonSharedStrict P ξ α x) : IsFeasibleNonShared P ξ α x := by
  rw [isFeasibleNonSharedStrict_iff] at h
  rw [isFeasibleNonShared_iff]
  exact fun i ↦ (h i).trans (measure_mono fun _ (hlt : ξ i _ < x i) ↦ le_of_lt hlt)

/-- Feasibility for the shared battery sizing problem `(P-S)` under allocation rule `f`:
`Pr(x_i + f_i(x, ξ, s) ≥ ξ_i) ≥ α_i` for every driver `i`. -/
def IsFeasibleShared {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ι → Ω → ℝ) (α : ι → ℝ) (f : AllocationRule ι) (x : ι → ℝ) (s : ℝ) : Prop :=
  ∀ i, ENNReal.ofReal (α i) ≤ P {ω | ξ i ω ≤ x i + f x (fun j ↦ ξ j ω) s i}

theorem isFeasibleShared_iff {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ι → Ω → ℝ) (α : ι → ℝ) (f : AllocationRule ι) (x : ι → ℝ) (s : ℝ) :
    IsFeasibleShared P ξ α f x s ↔
      ∀ i, ENNReal.ofReal (α i) ≤ P {ω | ξ i ω ≤ x i + f x (fun j ↦ ξ j ω) s i} := by
  rfl

/-- Feasibility for the tractable inner approximation `(P-SI)`:
`Pr(∑ i, (ξ_i - x_i)_+ ≤ s) ≥ α`. -/
def IsFeasibleInnerApprox {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (ξ : ι → Ω → ℝ) (α : ℝ) (x : ι → ℝ) (s : ℝ) : Prop :=
  ENNReal.ofReal α ≤ P {ω | totalShortfall x (fun j ↦ ξ j ω) ≤ s}

theorem isFeasibleInnerApprox_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (ξ : ι → Ω → ℝ) (α : ℝ) (x : ι → ℝ) (s : ℝ) :
    IsFeasibleInnerApprox P ξ α x s ↔
      ENNReal.ofReal α ≤ P {ω | totalShortfall x (fun j ↦ ξ j ω) ≤ s} := by
  rfl

/-- Feasibility for the scenario approximation of `(P-SI)` over a sample family `samples`. -/
def IsFeasibleScenario {ι κ : Type*} [Fintype ι] (samples : κ → ι → ℝ)
    (x : ι → ℝ) (s : ℝ) : Prop :=
  ∀ j, totalShortfall x (samples j) ≤ s

theorem isFeasibleScenario_iff {ι κ : Type*} [Fintype ι] (samples : κ → ι → ℝ)
    (x : ι → ℝ) (s : ℝ) :
    IsFeasibleScenario samples x s ↔ ∀ j, totalShortfall x (samples j) ≤ s := by
  rfl

/-- Total battery capacity deployed in the non-shared setting: `∑ i, x_i`. -/
def nonSharedCapacity {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i

theorem nonSharedCapacity_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    nonSharedCapacity x = ∑ i, x i := by rfl

/-- Total battery capacity deployed in the shared setting: `s + ∑ i, x_i`. -/
def sharedCapacity {ι : Type*} [Fintype ι] (x : ι → ℝ) (s : ℝ) : ℝ := s + ∑ i, x i

theorem sharedCapacity_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (s : ℝ) :
    sharedCapacity x s = s + ∑ i, x i := by rfl

/-- Quantile personal battery capacity `F_i⁻¹(α_i)` for driver `i` under distribution `P`. -/
noncomputable def quantileCapacity {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ι → Ω → ℝ) (α : ι → ℝ) (i : ι) : ℝ :=
  (P.map (ξ i)).quantile (α i)

theorem quantileCapacity_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ι → Ω → ℝ) (α : ι → ℝ) (i : ι) :
    quantileCapacity P ξ α i = (P.map (ξ i)).quantile (α i) := by rfl

/-- Relative reduction in deployed battery capacity achieved by sharing:
`1 - capShared / capNonShared`. -/
noncomputable def relativeCapacityReduction (capNonShared capShared : ℝ) : ℝ :=
  1 - capShared / capNonShared

theorem relativeCapacityReduction_def (capNonShared capShared : ℝ) :
    relativeCapacityReduction capNonShared capShared = 1 - capShared / capNonShared := by rfl

/-- Nonnegative battery capacity domain `{(x, s) | (∀ i, 0 ≤ x_i) ∧ 0 ≤ s}` on `(Fin N → ℝ) × ℝ`. -/
def nonnegCapacitySet (N : ℕ) : Set ((Fin N → ℝ) × ℝ) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2}

@[simp]
theorem mem_nonnegCapacitySet_iff {N : ℕ} (p : (Fin N → ℝ) × ℝ) :
    p ∈ nonnegCapacitySet N ↔ (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2 := by
  rfl

/-- State of the binary search loop (`\label{alg:binary-search}`, `results.tex:135-172`),
tracking the current sample-count bracket `[mLo, mHi]`, the latest candidate battery capacities
`(x, s)`, and its empirical reliability `alphaHat`. -/
@[ext]
structure BinarySearchState (N : ℕ) where
  /-- Lower endpoint `m_{\mathrm{lo}}` of the scenario sample-count bracket. -/
  mLo : ℕ
  /-- Upper endpoint `m_{\mathrm{hi}}` of the scenario sample-count bracket. -/
  mHi : ℕ
  /-- Current personal battery capacity vector `x \in \mathbb{R}^N`. -/
  x : Fin N → ℝ
  /-- Current shared battery capacity `s \in \mathbb{R}`. -/
  s : ℝ
  /-- Empirical reliability `\hat{\alpha}` of the current candidate `(x, s)`. -/
  alphaHat : ℝ

end

end Papers.arxiv_2304_10461
