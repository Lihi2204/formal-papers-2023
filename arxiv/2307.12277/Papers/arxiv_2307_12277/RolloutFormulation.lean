module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kin Cheong Sou, Henrik Sandberg, "Resilient
   Scheduling of Control Software Updates in Radial Power Distribution Systems",
   arXiv:2307.12277 (v1), https://arxiv.org/abs/2307.12277v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous-Time Rollout Formulation and Vector Bin Packing Reformulation

Formalizes binary support indicator vectors, continuous-time software update rollout, discrete
vector bin packing reformulation, and singleton feasibility from Kin Cheong Sou and Henrik
Sandberg, *Resilient Scheduling of Control Software Updates in Radial Power Distribution Systems*
(`arXiv:2307.12277v1`), under standard Lean axioms.

## Source correspondence

- `\label{subsec:notations}` (`main.tex` L109–111): `indicatorVec`, `mulVec_indicatorVec`, and
  `diagonal_mulVec_indicatorVec`.
- `\label{sec:formulation}`, `\label{opt:bin_packing}`
  (`main.tex` L554–592): `activeUpdatesClosed`, `activeUpdates`, `rolloutMakespan`,
  `IsContinuousRolloutFeasible`, `IsContinuousRolloutFeasibleClosed`, `IsSetPartition`,
  `IsVectorBinPackingFeasible`, `slottedSchedule_isContinuousRolloutFeasible`,
  `exists_vectorBinPacking_of_continuousRollout`, and
  `slottedScheduleGap_isContinuousRolloutFeasibleClosed`.
- `\label{sec:solution}` (`main.tex` L594–596): `IsSingletonFeasible`,
  `isVectorBinPackingFeasible_singletons_of_isSingletonFeasible`, and
  `exists_vectorBinPackingFeasible_iff_isSingletonFeasible`.

## Formalization Notes

1. **Closed vs. half-open active fault window (`\eqref{eqn:It}`, `main.tex` L557, L579–582)**:
   Under `t_i = (j - 1)\Delta\tau`, closed windows `[t_i, t_i + \Delta\tau]` overlap at boundary
   instants `j\Delta\tau` (`activeUpdatesClosed_slotted_boundary`). Exact slot isolation holds for
   half-open windows `[t_i, t_i + \Delta\tau)` and for closed windows with any guard gap
   `\delta > 0` (`slottedScheduleGap_isContinuousRolloutFeasibleClosed`).
2. **Nonnegativity in singleton feasibility (`\ref{sec:solution}`, `main.tex` L595)**:
   Singleton feasibility is sufficient unconditionally and necessary when `0 ≤ H k i`.
-/

public section

namespace Papers.arxiv_2307_12277

open Matrix

/-! ### Binary support indicator vectors -/

/-- Binary `0`–`1` indicator vector on `Fin N` associated with a subset `I`. -/
def indicatorVec {N : ℕ} (I : Finset (Fin N)) : Fin N → ℝ := fun i ↦ if i ∈ I then 1 else 0

/-- Unapplied definitional unfolding of `indicatorVec`. -/
theorem indicatorVec_def {N : ℕ} (I : Finset (Fin N)) :
    indicatorVec I = fun i ↦ if i ∈ I then 1 else 0 := by rfl

/-- Coordinate evaluation of `indicatorVec`. -/
@[simp, grind =] theorem indicatorVec_apply {N : ℕ} (I : Finset (Fin N)) (i : Fin N) :
    indicatorVec I i = if i ∈ I then 1 else 0 := by rfl

/-- The indicator vector of the empty finset is the zero vector. -/
@[simp] theorem indicatorVec_empty {N : ℕ} : indicatorVec (∅ : Finset (Fin N)) = 0 := by
  ext i; simp

/-- The indicator vector of the full finset is the all-ones vector. -/
@[simp] theorem indicatorVec_univ {N : ℕ} : indicatorVec (Finset.univ : Finset (Fin N)) = 1 := by
  ext i; simp

/-- Every entry of `indicatorVec I` is nonnegative. -/
theorem indicatorVec_nonneg {N : ℕ} (I : Finset (Fin N)) (i : Fin N) : 0 ≤ indicatorVec I i := by
  rw [indicatorVec_apply]; split_ifs <;> norm_num

/-- Every entry of `indicatorVec I` is bounded above by `1`. -/
theorem indicatorVec_le_one {N : ℕ} (I : Finset (Fin N)) (i : Fin N) : indicatorVec I i ≤ 1 := by
  rw [indicatorVec_apply]; split_ifs <;> norm_num

/-- Monotonicity of `indicatorVec` with respect to finset inclusion. -/
theorem indicatorVec_mono {N : ℕ} {I₁ I₂ : Finset (Fin N)} (h : I₁ ⊆ I₂) :
    indicatorVec I₁ ≤ indicatorVec I₂ := fun i ↦ by
  simp only [indicatorVec_apply]; split_ifs with h₁ h₂
  exacts [le_rfl, absurd (h h₁) h₂, zero_le_one, le_rfl]

/-- The indicator vector of a singleton `{i}` equals `Pi.single i 1`. -/
theorem indicatorVec_singleton {N : ℕ} (i : Fin N) :
    indicatorVec ({i} : Finset (Fin N)) = Pi.single i 1 := by ext j; simp [Pi.single_apply]

/-- For disjoint finsets, the indicator vector of the union is the sum of indicator vectors. -/
theorem indicatorVec_union_disjoint {N : ℕ} {I₁ I₂ : Finset (Fin N)} (h : Disjoint I₁ I₂) :
    indicatorVec (I₁ ∪ I₂) = indicatorVec I₁ + indicatorVec I₂ := by
  ext i; simp only [indicatorVec_apply, Finset.mem_union, Pi.add_apply]
  by_cases h₁ : i ∈ I₁
  · simp [h₁, Finset.disjoint_left.mp h h₁]
  · simp [h₁]

/-- Multiplying a matrix by `indicatorVec I` sums the columns indexed by `I`. -/
theorem mulVec_indicatorVec {m : Type*} {N : ℕ} (H : Matrix m (Fin N) ℝ)
    (I : Finset (Fin N)) (k : m) : (H *ᵥ indicatorVec I) k = ∑ i ∈ I, H k i := by
  simp [Matrix.mulVec, dotProduct]

/-- Multiplying a matrix by a singleton indicator vector extracts the corresponding column. -/
theorem mulVec_indicatorVec_singleton {m : Type*} {N : ℕ} (H : Matrix m (Fin N) ℝ) (i : Fin N) :
    H *ᵥ indicatorVec ({i} : Finset (Fin N)) = fun k ↦ H k i := by ext k; simp [mulVec_indicatorVec]

/-- Multiplying a diagonal matrix `diagonal v` by `indicatorVec I` masks `v` onto `I`. -/
theorem diagonal_mulVec_indicatorVec {N : ℕ} (v : Fin N → ℝ) (I : Finset (Fin N)) (i : Fin N) :
    (Matrix.diagonal v *ᵥ indicatorVec I) i = if i ∈ I then v i else 0 := by
  rw [Matrix.mulVec_diagonal, indicatorVec_apply]; split_ifs <;> ring

/-! ### Continuous-time rollout and discrete vector bin packing -/

/-- Closed-interval active update set `{i | sched i ≤ t ∧ t ≤ sched i + Δτ}` at instant `t`. -/
noncomputable def activeUpdatesClosed {N : ℕ} (Δτ : ℝ) (sched : Fin N → ℝ) (t : ℝ) :
    Finset (Fin N) := Finset.univ.filter fun i ↦ sched i ≤ t ∧ t ≤ sched i + Δτ

/-- Definitional unfolding of `activeUpdatesClosed`. -/
theorem activeUpdatesClosed_def {N : ℕ} (Δτ : ℝ) (sched : Fin N → ℝ) (t : ℝ) :
    activeUpdatesClosed Δτ sched t =
      Finset.univ.filter fun i ↦ sched i ≤ t ∧ t ≤ sched i + Δτ := by rfl

/-- Membership characterization for `activeUpdatesClosed`. -/
@[simp, grind =] theorem mem_activeUpdatesClosed_iff {N : ℕ} {Δτ : ℝ} {sched : Fin N → ℝ}
    {t : ℝ} {i : Fin N} :
    i ∈ activeUpdatesClosed Δτ sched t ↔ sched i ≤ t ∧ t ≤ sched i + Δτ := by
  simp [activeUpdatesClosed_def]

/-- Half-open active fault window `{i | sched i ≤ t ∧ t < sched i + Δτ}` at instant `t`. -/
noncomputable def activeUpdates {N : ℕ} (Δτ : ℝ) (sched : Fin N → ℝ) (t : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ sched i ≤ t ∧ t < sched i + Δτ

/-- Definitional unfolding of `activeUpdates`. -/
theorem activeUpdates_def {N : ℕ} (Δτ : ℝ) (sched : Fin N → ℝ) (t : ℝ) :
    activeUpdates Δτ sched t = Finset.univ.filter fun i ↦ sched i ≤ t ∧ t < sched i + Δτ := by rfl

/-- Membership characterization for `activeUpdates`. -/
@[simp, grind =] theorem mem_activeUpdates_iff {N : ℕ} {Δτ : ℝ} {sched : Fin N → ℝ}
    {t : ℝ} {i : Fin N} : i ∈ activeUpdates Δτ sched t ↔ sched i ≤ t ∧ t < sched i + Δτ := by
  simp [activeUpdates_def]

/-- Rollout makespan `max_i sched(i)` over `Fin N`, defaulting to `0` when `N = 0`. -/
def rolloutMakespan {N : ℕ} (sched : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.sup' h sched else 0

/-- Definitional unfolding of `rolloutMakespan`. -/
theorem rolloutMakespan_def {N : ℕ} (sched : Fin N → ℝ) : rolloutMakespan sched =
    if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.sup' h sched else 0 := by rfl

/-- Every scheduled start time is bounded above by `rolloutMakespan sched`. -/
theorem le_rolloutMakespan {N : ℕ} (sched : Fin N → ℝ) (i : Fin N) :
    sched i ≤ rolloutMakespan sched := by
  rw [rolloutMakespan_def]; split_ifs with hne
  exacts [Finset.le_sup' sched (Finset.mem_univ i), absurd ⟨i, Finset.mem_univ i⟩ hne]

/-- Nonnegative start times imply a nonnegative rollout makespan. -/
theorem rolloutMakespan_nonneg {N : ℕ} {sched : Fin N → ℝ} (h0 : ∀ i, 0 ≤ sched i) :
    0 ≤ rolloutMakespan sched := by
  rw [rolloutMakespan_def]; split_ifs with hne
  · rcases hne with ⟨i, hi⟩; exact (h0 i).trans (Finset.le_sup' sched hi)
  · exact le_rfl

/-- On a nonempty bus set, `rolloutMakespan sched ≤ M` holds iff every `sched i ≤ M`. -/
@[simp] theorem rolloutMakespan_le_iff {N : ℕ} [Nonempty (Fin N)] {sched : Fin N → ℝ} {M : ℝ} :
    rolloutMakespan sched ≤ M ↔ ∀ i : Fin N, sched i ≤ M := by
  rw [rolloutMakespan_def]; split_ifs with hne
  exacts [by simp [Finset.sup'_le_iff], absurd Finset.univ_nonempty hne]

/-- Continuous-time rollout feasibility under half-open windows `[sched i, sched i + Δτ)`. -/
@[expose] def IsContinuousRolloutFeasible {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ)
    (b : Fin K → ℝ) (Δτ : ℝ) (sched : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 ≤ sched i) ∧ ∀ t : ℝ, H *ᵥ indicatorVec (activeUpdates Δτ sched t) ≤ b

/-- Logical equivalence for `IsContinuousRolloutFeasible`. -/
@[simp] theorem isContinuousRolloutFeasible_iff {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ}
    {b : Fin K → ℝ} {Δτ : ℝ} {sched : Fin N → ℝ} : IsContinuousRolloutFeasible H b Δτ sched ↔
      (∀ i : Fin N, 0 ≤ sched i) ∧ ∀ t : ℝ, H *ᵥ indicatorVec (activeUpdates Δτ sched t) ≤ b :=
  Iff.rfl

/-- Any feasible continuous-time rollout forces `0 ≤ b` by evaluating prior to time `0`. -/
theorem nonneg_of_isContinuousRolloutFeasible {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ}
    {b : Fin K → ℝ} {Δτ : ℝ} {sched : Fin N → ℝ}
    (h : IsContinuousRolloutFeasible H b Δτ sched) : 0 ≤ b := by
  have hempty : activeUpdates Δτ sched (-1) = ∅ := by
    ext i; simp only [mem_activeUpdates_iff, Finset.notMem_empty, iff_false, not_and]
    intro hle; linarith [h.1 i]
  have ht := h.2 (-1); rwa [hempty, indicatorVec_empty, Matrix.mulVec_zero] at ht

/-- Continuous-time rollout feasibility under closed windows `[sched i, sched i + Δτ]`. -/
@[expose] def IsContinuousRolloutFeasibleClosed {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ)
    (b : Fin K → ℝ) (Δτ : ℝ) (sched : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 ≤ sched i) ∧ ∀ t : ℝ, H *ᵥ indicatorVec (activeUpdatesClosed Δτ sched t) ≤ b

/-- Logical equivalence for `IsContinuousRolloutFeasibleClosed`. -/
@[simp] theorem isContinuousRolloutFeasibleClosed_iff {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ}
    {b : Fin K → ℝ} {Δτ : ℝ} {sched : Fin N → ℝ} :
    IsContinuousRolloutFeasibleClosed H b Δτ sched ↔ (∀ i : Fin N, 0 ≤ sched i) ∧
      ∀ t : ℝ, H *ᵥ indicatorVec (activeUpdatesClosed Δτ sched t) ≤ b := Iff.rfl

/-- Indexed family of `T` pairwise-disjoint finsets covering `Fin N`. -/
@[expose] def IsSetPartition {N T : ℕ} (bins : Fin T → Finset (Fin N)) : Prop :=
  (∀ j₁ j₂ : Fin T, j₁ ≠ j₂ → Disjoint (bins j₁) (bins j₂)) ∧ ∀ i : Fin N, ∃ j : Fin T, i ∈ bins j

/-- Logical equivalence for `IsSetPartition`. -/
@[simp] theorem isSetPartition_iff {N T : ℕ} {bins : Fin T → Finset (Fin N)} :
    IsSetPartition bins ↔ (∀ j₁ j₂ : Fin T, j₁ ≠ j₂ → Disjoint (bins j₁) (bins j₂)) ∧
      ∀ i : Fin N, ∃ j : Fin T, i ∈ bins j := Iff.rfl

/-- Under `IsSetPartition bins`, every element `i : Fin N` belongs to a unique bin `j : Fin T`. -/
theorem IsSetPartition.existsUnique {N T : ℕ} {bins : Fin T → Finset (Fin N)}
    (h : IsSetPartition bins) (i : Fin N) : ∃! j : Fin T, i ∈ bins j := by
  rcases h.2 i with ⟨j, hj⟩
  exact ⟨j, hj, fun j' hj' ↦ by by_contra hne; exact Finset.disjoint_left.mp (h.1 j' j hne) hj' hj⟩

/-- Unique time-slot index assigned to update `i` by a partition `bins`. -/
noncomputable def binSlotIndex {N T : ℕ} {bins : Fin T → Finset (Fin N)}
    (h : IsSetPartition bins) (i : Fin N) : Fin T := (h.existsUnique i).choose

/-- Update `i` belongs to the bin indexed by `binSlotIndex h i`. -/
@[simp] theorem mem_bins_binSlotIndex {N T : ℕ} {bins : Fin T → Finset (Fin N)}
    (h : IsSetPartition bins) (i : Fin N) : i ∈ bins (binSlotIndex h i) :=
  (h.existsUnique i).choose_spec.1

/-- Characterization of `binSlotIndex h i = j` by membership `i ∈ bins j`. -/
theorem binSlotIndex_eq_iff {N T : ℕ} {bins : Fin T → Finset (Fin N)}
    (h : IsSetPartition bins) (i : Fin N) (j : Fin T) : binSlotIndex h i = j ↔ i ∈ bins j :=
  ⟨fun heq ↦ heq ▸ mem_bins_binSlotIndex h i,
    fun hj ↦ ((h.existsUnique i).choose_spec.2 j hj).symm⟩

/-- Discrete vector bin packing feasibility of `bins : Fin T → Finset (Fin N)` for `(H, b)`. -/
@[expose] def IsVectorBinPackingFeasible {K N T : ℕ} (H : Matrix (Fin K) (Fin N) ℝ)
    (b : Fin K → ℝ) (bins : Fin T → Finset (Fin N)) : Prop :=
  IsSetPartition bins ∧ ∀ j : Fin T, H *ᵥ indicatorVec (bins j) ≤ b

/-- Logical equivalence for `IsVectorBinPackingFeasible`. -/
@[simp] theorem isVectorBinPackingFeasible_iff {K N T : ℕ} {H : Matrix (Fin K) (Fin N) ℝ}
    {b : Fin K → ℝ} {bins : Fin T → Finset (Fin N)} : IsVectorBinPackingFeasible H b bins ↔
      IsSetPartition bins ∧ ∀ j : Fin T, H *ᵥ indicatorVec (bins j) ≤ b := Iff.rfl

/-! ### Exact continuous-to-discrete rollout reformulation -/

/-- Continuous-time rollout schedule placing each update in `bins j` at time `(j : ℕ) * Δτ`. -/
noncomputable def slottedSchedule {N T : ℕ} (Δτ : ℝ) {bins : Fin T → Finset (Fin N)}
    (h : IsSetPartition bins) (i : Fin N) : ℝ := ((binSlotIndex h i : ℕ) : ℝ) * Δτ

/-- Unapplied definitional unfolding of `slottedSchedule`. -/
theorem slottedSchedule_def {N T : ℕ} (Δτ : ℝ) {bins : Fin T → Finset (Fin N)}
    (h : IsSetPartition bins) :
    slottedSchedule Δτ h = fun i ↦ ((binSlotIndex h i : ℕ) : ℝ) * Δτ := by rfl

/-- Coordinate evaluation of `slottedSchedule`. -/
@[simp] theorem slottedSchedule_apply {N T : ℕ} (Δτ : ℝ) {bins : Fin T → Finset (Fin N)}
    (h : IsSetPartition bins) (i : Fin N) :
    slottedSchedule Δτ h i = ((binSlotIndex h i : ℕ) : ℝ) * Δτ := by rfl

private theorem nat_eq_of_mul_window {m₁ m₂ : ℕ} {W t : ℝ} (hW : 0 < W)
    (h₁ : (m₁ : ℝ) * W ≤ t) (h₁' : t < ((m₁ : ℝ) + 1) * W)
    (h₂ : (m₂ : ℝ) * W ≤ t) (h₂' : t < ((m₂ : ℝ) + 1) * W) : m₁ = m₂ := by
  have hr₁ : (m₁ : ℝ) < ((m₂ + 1 : ℕ) : ℝ) :=
    lt_of_mul_lt_mul_right (by push_cast; linarith) hW.le
  have hr₂ : (m₂ : ℝ) < ((m₁ + 1 : ℕ) : ℝ) :=
    lt_of_mul_lt_mul_right (by push_cast; linarith) hW.le
  have hn₁ : m₁ < m₂ + 1 := by exact_mod_cast hr₁
  have hn₂ : m₂ < m₁ + 1 := by exact_mod_cast hr₂
  omega

/-- At integer-multiple instant `(j : ℕ) * Δτ`, the half-open active set of `slottedSchedule`
recovers `bins j` exactly. -/
theorem activeUpdates_slottedSchedule_mul {N T : ℕ} {Δτ : ℝ} {bins : Fin T → Finset (Fin N)}
    (hΔ : 0 < Δτ) (h : IsSetPartition bins) (j : Fin T) :
    activeUpdates Δτ (slottedSchedule Δτ h) ((j : ℕ) * Δτ) = bins j := by
  ext i; rw [mem_activeUpdates_iff, slottedSchedule_apply, ← binSlotIndex_eq_iff h i j]
  exact ⟨fun ⟨hle, _⟩ ↦ Fin.ext (nat_eq_of_mul_window hΔ hle (by linarith) le_rfl (by linarith)),
    fun heq ↦ by rw [heq]; exact ⟨le_rfl, by linarith⟩⟩

/-- Makespan bound for `slottedSchedule` whenever `0 ≤ Δτ`. -/
theorem rolloutMakespan_slottedSchedule_le {N T : ℕ} {Δτ : ℝ} {bins : Fin T → Finset (Fin N)}
    (hΔ : 0 ≤ Δτ) (h : IsSetPartition bins) :
    rolloutMakespan (slottedSchedule Δτ h) ≤ ((T - 1 : ℕ) : ℝ) * Δτ := by
  rw [rolloutMakespan_def]; split_ifs with hne
  · rw [Finset.sup'_le_iff]; intro i _; rw [slottedSchedule_apply]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_sub_one_of_lt (binSlotIndex h i).isLt) hΔ
  · positivity

/-- **Discrete-to-Continuous Reformulation**: any feasible `T`-slot vector bin packing with
`0 < Δτ` and `0 ≤ b` yields a feasible continuous-time rollout schedule via `slottedSchedule`
recovering each bin at `(j : ℕ) * Δτ` with makespan at most `(T - 1) * Δτ`. -/
theorem slottedSchedule_isContinuousRolloutFeasible {K N T : ℕ}
    {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ} {Δτ : ℝ} {bins : Fin T → Finset (Fin N)}
    (hΔ : 0 < Δτ) (hb : 0 ≤ b) (h : IsVectorBinPackingFeasible H b bins) :
    (∀ j : Fin T, activeUpdates Δτ (slottedSchedule Δτ h.1) ((j : ℕ) * Δτ) = bins j) ∧
      IsContinuousRolloutFeasible H b Δτ (slottedSchedule Δτ h.1) ∧
      rolloutMakespan (slottedSchedule Δτ h.1) ≤ ((T - 1 : ℕ) : ℝ) * Δτ := by
  refine ⟨activeUpdates_slottedSchedule_mul hΔ h.1, ⟨fun i ↦ ?_, fun t ↦ ?_⟩,
    rolloutMakespan_slottedSchedule_le hΔ.le h.1⟩
  · rw [slottedSchedule_apply]; positivity
  · rcases (activeUpdates Δτ (slottedSchedule Δτ h.1) t).eq_empty_or_nonempty with
      hempty | ⟨i₀, hi₀⟩
    · rw [hempty, indicatorVec_empty, Matrix.mulVec_zero]; exact hb
    · have heq : activeUpdates Δτ (slottedSchedule Δτ h.1) t = bins (binSlotIndex h.1 i₀) := by
        rw [mem_activeUpdates_iff, slottedSchedule_apply] at hi₀; ext i
        rw [mem_activeUpdates_iff, slottedSchedule_apply, ← binSlotIndex_eq_iff h.1 i]
        exact ⟨fun ⟨hle, _⟩ ↦ Fin.ext
          (nat_eq_of_mul_window hΔ hle (by linarith) hi₀.1 (by linarith)), fun hidx ↦ hidx ▸ hi₀⟩
      rw [heq]; exact h.2 (binSlotIndex h.1 i₀)

/-- **Continuous-to-Discrete Reformulation**: from any feasible continuous-time rollout schedule
with `0 < Δτ` (with zero sign assumptions on `H`), one extracts a feasible `T`-slot vector bin
packing satisfying `(T - 1) * Δτ ≤ rolloutMakespan sched`. -/
theorem exists_vectorBinPacking_of_continuousRollout {K N : ℕ}
    {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ} {Δτ : ℝ} {sched : Fin N → ℝ}
    (hΔ : 0 < Δτ) (h : IsContinuousRolloutFeasible H b Δτ sched) :
    ∃ (T : ℕ) (bins : Fin T → Finset (Fin N)),
      0 < T ∧ IsVectorBinPackingFeasible H b bins ∧
      ((T - 1 : ℕ) : ℝ) * Δτ ≤ rolloutMakespan sched := by
  set M : ℝ := rolloutMakespan sched
  set T : ℕ := ⌊M / Δτ⌋₊ + 1
  let bins : Fin T → Finset (Fin N) := fun j ↦ Finset.univ.filter fun i ↦
    sched i < (((j : ℕ) : ℝ) + 1) * Δτ ∧ (((j : ℕ) : ℝ) + 1) * Δτ ≤ sched i + Δτ
  refine ⟨T, bins, Nat.succ_pos _, ⟨⟨fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_,
    fun i ↦ ?_⟩, fun j ↦ ?_⟩, ?_⟩
  · simp only [bins, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (Fin.ext (nat_eq_of_mul_window hΔ (by linarith) hi₁.1 (by linarith) hi₂.1))
  · have hi_le : sched i / Δτ ≤ M / Δτ :=
      div_le_div_of_nonneg_right (le_rolloutMakespan sched i) hΔ.le
    refine ⟨⟨⌊sched i / Δτ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hi_le)⟩, ?_⟩
    simp only [bins, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfl_le : (⌊sched i / Δτ⌋₊ : ℝ) * Δτ ≤ sched i :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (h.1 i) hΔ.le)) hΔ.le).trans_eq
        (div_mul_cancel₀ (sched i) hΔ.ne')
    have hfl_lt : sched i < ((⌊sched i / Δτ⌋₊ : ℝ) + 1) * Δτ :=
      (div_mul_cancel₀ (sched i) hΔ.ne').symm.trans_lt
        (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (sched i / Δτ)) hΔ)
    exact ⟨hfl_lt, by linarith⟩
  · set R : ℝ := (((j : ℕ) : ℝ) + 1) * Δτ
    let gaps : Finset ℝ := (Finset.univ.filter (fun i ↦ sched i < R)).image (fun i ↦ R - sched i) ∪
      (Finset.univ.filter (fun i ↦ sched i + Δτ < R)).image (fun i ↦ R - (sched i + Δτ)) ∪ {1}
    set ε : ℝ := gaps.min' ⟨1, by simp [gaps]⟩
    have hε_pos : 0 < ε := by
      refine (Finset.lt_min'_iff gaps _).mpr fun g hg ↦ ?_
      simp only [gaps, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] at hg
      rcases hg with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | rfl <;> linarith
    have hact : activeUpdates Δτ sched (R - ε) = bins j := by
      ext i; simp only [mem_activeUpdates_iff, bins, Finset.mem_filter, Finset.mem_univ, true_and]
      change (sched i ≤ R - ε ∧ R - ε < sched i + Δτ) ↔ (sched i < R ∧ R ≤ sched i + Δτ)
      refine ⟨fun ⟨hle, hlt⟩ ↦ ⟨by linarith, ?_⟩, fun ⟨hlt, hle⟩ ↦ ?_⟩
      · by_contra hnot; push Not at hnot
        have hmem : R - (sched i + Δτ) ∈ gaps := by
          simp only [gaps, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]; exact Or.inl (Or.inr ⟨i, hnot, rfl⟩)
        linarith [Finset.min'_le gaps _ hmem]
      · have hmem : R - sched i ∈ gaps := by
          simp only [gaps, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]; exact Or.inl (Or.inl ⟨i, hlt, rfl⟩)
        have hmin := Finset.min'_le gaps _ hmem; exact ⟨by linarith, by linarith⟩
    rw [← hact]; exact h.2 (R - ε)
  · calc ((T - 1 : ℕ) : ℝ) * Δτ = (⌊M / Δτ⌋₊ : ℝ) * Δτ := by simp [T]
      _ ≤ (M / Δτ) * Δτ :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (rolloutMakespan_nonneg h.1) hΔ.le))
          hΔ.le
      _ = M := div_mul_cancel₀ M hΔ.ne'

/-- Corollary showing that any feasible continuous-time rollout schedule can be replaced by an
integer-multiple `slottedSchedule` that remains feasible without increasing the makespan. -/
theorem exists_slottedSchedule_le_makespan_of_continuousRollout {K N : ℕ}
    {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ} {Δτ : ℝ} {sched : Fin N → ℝ}
    (hΔ : 0 < Δτ) (h : IsContinuousRolloutFeasible H b Δτ sched) :
    ∃ (T : ℕ) (bins : Fin T → Finset (Fin N)) (hbins : IsVectorBinPackingFeasible H b bins),
      IsContinuousRolloutFeasible H b Δτ (slottedSchedule Δτ hbins.1) ∧
      rolloutMakespan (slottedSchedule Δτ hbins.1) ≤ rolloutMakespan sched := by
  obtain ⟨T, bins, _, hbins, hT⟩ := exists_vectorBinPacking_of_continuousRollout hΔ h
  have hslot :=
    slottedSchedule_isContinuousRolloutFeasible hΔ (nonneg_of_isContinuousRolloutFeasible h) hbins
  exact ⟨T, bins, hbins, hslot.2.1, hslot.2.2.trans hT⟩

/-- Guard-gapped schedule placing each update in `bins j` at time `(j : ℕ) * (Δτ + δ)`. -/
noncomputable def slottedScheduleGap {N T : ℕ} (Δτ δ : ℝ) {bins : Fin T → Finset (Fin N)}
    (h : IsSetPartition bins) (i : Fin N) : ℝ := ((binSlotIndex h i : ℕ) : ℝ) * (Δτ + δ)

/-- Unapplied definitional unfolding of `slottedScheduleGap`. -/
theorem slottedScheduleGap_def {N T : ℕ} (Δτ δ : ℝ) {bins : Fin T → Finset (Fin N)}
    (h : IsSetPartition bins) :
    slottedScheduleGap Δτ δ h = fun i ↦ ((binSlotIndex h i : ℕ) : ℝ) * (Δτ + δ) := by rfl

/-- Coordinate evaluation of `slottedScheduleGap`. -/
@[simp] theorem slottedScheduleGap_apply {N T : ℕ} (Δτ δ : ℝ) {bins : Fin T → Finset (Fin N)}
    (h : IsSetPartition bins) (i : Fin N) :
    slottedScheduleGap Δτ δ h i = ((binSlotIndex h i : ℕ) : ℝ) * (Δτ + δ) := by rfl

/-- **Closed-Interval Guard-Gap Theorem**: with any positive inter-slot gap `0 < δ`, any feasible
vector bin packing yields a schedule feasible for `IsContinuousRolloutFeasibleClosed`. -/
theorem slottedScheduleGap_isContinuousRolloutFeasibleClosed {K N T : ℕ}
    {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ} {Δτ δ : ℝ} {bins : Fin T → Finset (Fin N)}
    (hΔ : 0 < Δτ) (hδ : 0 < δ) (hb : 0 ≤ b) (h : IsVectorBinPackingFeasible H b bins) :
    IsContinuousRolloutFeasibleClosed H b Δτ (slottedScheduleGap Δτ δ h.1) := by
  refine ⟨fun i ↦ by rw [slottedScheduleGap_apply]; positivity, fun t ↦ ?_⟩
  rcases (activeUpdatesClosed Δτ (slottedScheduleGap Δτ δ h.1) t).eq_empty_or_nonempty with
    hempty | ⟨i₀, hi₀⟩
  · rw [hempty, indicatorVec_empty, Matrix.mulVec_zero]; exact hb
  · have heq : activeUpdatesClosed Δτ (slottedScheduleGap Δτ δ h.1) t =
        bins (binSlotIndex h.1 i₀) := by
      rw [mem_activeUpdatesClosed_iff, slottedScheduleGap_apply] at hi₀; ext i
      rw [mem_activeUpdatesClosed_iff, slottedScheduleGap_apply, ← binSlotIndex_eq_iff h.1 i]
      exact ⟨fun ⟨hle, _⟩ ↦ Fin.ext
        (nat_eq_of_mul_window (by positivity) hle (by linarith) hi₀.1 (by linarith)),
        fun hidx ↦ hidx ▸ hi₀⟩
    rw [heq]; exact h.2 (binSlotIndex h.1 i₀)

/-- **Closed-Interval Boundary Overlap**: without a guard gap, at the shared boundary instant
`((j₁ : ℕ) + 1) * Δτ` between consecutive slots `j₁` and `j₂` (`(j₁ : ℕ) + 1 = (j₂ : ℕ)`),
`activeUpdatesClosed` simultaneously activates `bins j₁ ∪ bins j₂`. -/
theorem activeUpdatesClosed_slotted_boundary {N T : ℕ} {Δτ : ℝ}
    {bins : Fin T → Finset (Fin N)} (hΔ : 0 < Δτ) (h : IsSetPartition bins)
    (j₁ j₂ : Fin T) (hj : (j₁ : ℕ) + 1 = (j₂ : ℕ)) :
    activeUpdatesClosed Δτ (slottedSchedule Δτ h) ((((j₁ : ℕ) : ℝ) + 1) * Δτ) =
      bins j₁ ∪ bins j₂ := by
  ext i; rw [mem_activeUpdatesClosed_iff, Finset.mem_union, slottedSchedule_apply,
    ← binSlotIndex_eq_iff h i j₁, ← binSlotIndex_eq_iff h i j₂]
  refine ⟨fun ⟨hle, hge⟩ ↦ ?_, ?_⟩
  · have hn₁ : (binSlotIndex h i : ℕ) ≤ (j₁ : ℕ) + 1 := by
      exact_mod_cast le_of_mul_le_mul_right hle hΔ
    have hn₂ : (j₁ : ℕ) ≤ (binSlotIndex h i : ℕ) := by
      have : ((j₁ : ℕ) : ℝ) + 1 ≤ ((binSlotIndex h i : ℕ) : ℝ) + 1 :=
        le_of_mul_le_mul_right (by linarith) hΔ
      exact_mod_cast (by linarith : ((j₁ : ℕ) : ℝ) ≤ (binSlotIndex h i : ℕ))
    rcases Nat.eq_or_lt_of_le hn₂ with heq | _
    exacts [Or.inl (Fin.ext heq.symm), Or.inr (Fin.ext (by omega))]
  · rintro (h₁ | h₂)
    · rw [h₁]; exact ⟨by linarith, by linarith⟩
    · have hj_real : ((j₂ : ℕ) : ℝ) = ((j₁ : ℕ) : ℝ) + 1 := by exact_mod_cast hj.symm
      rw [h₂, hj_real]; exact ⟨le_rfl, by linarith⟩

/-! ### Singleton feasibility and best-fit-decreasing greedy scheduling -/

/-- Singleton feasibility condition requiring every column of `H` to be bounded above by `b`. -/
@[expose] def IsSingletonFeasible {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℝ) (b : Fin K → ℝ) :
    Prop := ∀ i : Fin N, (fun k ↦ H k i) ≤ b

/-- Pointwise characterization of `IsSingletonFeasible`. -/
@[simp] theorem isSingletonFeasible_iff {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ} :
    IsSingletonFeasible H b ↔ ∀ (i : Fin N) (k : Fin K), H k i ≤ b k := Iff.rfl

/-- Assigning each update `j : Fin N` to its own singleton bin `{j}` forms a set partition. -/
theorem isSetPartition_singletons (N : ℕ) :
    IsSetPartition (fun j : Fin N ↦ ({j} : Finset (Fin N))) :=
  ⟨fun _ _ hne ↦ by simp [hne], fun i ↦ ⟨i, by simp⟩⟩

/-- Every singleton-feasible instance `(H, b)` admits the `N`-slot singleton bin packing,
with no sign restriction on `H` or `b`. -/
theorem isVectorBinPackingFeasible_singletons_of_isSingletonFeasible {K N : ℕ}
    {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ} (h : IsSingletonFeasible H b) :
    IsVectorBinPackingFeasible H b (fun j : Fin N ↦ ({j} : Finset (Fin N))) :=
  ⟨isSetPartition_singletons N, fun j k ↦ by rw [mulVec_indicatorVec_singleton]; exact h j k⟩

/-- Under nonnegative matrix weights `0 ≤ H k i`, a vector bin packing instance `(H, b)` is
feasible for some slot count `T` if and only if it is singleton-feasible. -/
theorem exists_vectorBinPackingFeasible_iff_isSingletonFeasible {K N : ℕ}
    {H : Matrix (Fin K) (Fin N) ℝ} {b : Fin K → ℝ} (hH : ∀ (k : Fin K) (i : Fin N), 0 ≤ H k i) :
    (∃ (T : ℕ) (bins : Fin T → Finset (Fin N)), IsVectorBinPackingFeasible H b bins) ↔
      IsSingletonFeasible H b := by
  refine ⟨fun ⟨T, bins, hpart, hcap⟩ i k ↦ ?_,
    fun h ↦ ⟨N, fun j ↦ {j}, isVectorBinPackingFeasible_singletons_of_isSingletonFeasible h⟩⟩
  rcases hpart.2 i with ⟨j, hj⟩
  calc H k i ≤ ∑ m ∈ bins j, H k m := Finset.single_le_sum (fun m _ ↦ hH k m) hj
    _ = (H *ᵥ indicatorVec (bins j)) k := (mulVec_indicatorVec H (bins j) k).symm
    _ ≤ b k := hcap j k


end Papers.arxiv_2307_12277
