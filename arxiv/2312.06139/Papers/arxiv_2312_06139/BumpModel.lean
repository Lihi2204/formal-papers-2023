module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Gawas, Antoine Legrain,
   Louis-Martin Rousseau, "Notification Timing for On-Demand Personnel Scheduling",
   arXiv:2312.06139, https://arxiv.org/abs/2312.06139. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Offline Notification Timing Problem: Bump Model and MIP Formulation

This module formalizes the offline Notification Timing Problem (NTP), employee shift-preference
bump chains, and the mixed-integer linear programming formulation from Gawas, Legrain, and
Rousseau, *Notification Timing for On-Demand Personnel Scheduling* (arXiv:2312.06139), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06139.NTPInstance`: offline NTP instance `(M, H, r)`.
* `Papers.arxiv_2312_06139.responseTime`, `RespectsSeniority`, `WithinHorizon`,
  `IsFeasibleSchedule`: discrete schedule semantics and feasibility characterization.
* `Papers.arxiv_2312_06139.potentialBumpSet`, `potentialBumpsBy`, `totalPotentialBumps`,
  `IsOptimalPotentialSchedule`, `minPotentialBumps`: potential bump sets, counts, and optima.
* `Papers.arxiv_2312_06139.PreferenceProfile`, `identicalPreferences`,
  `IsPartialShiftBijection`, `computeBumpChain`, `applyEmployeeArrival`, `realizedBumpChain`,
  `realizedBumpsBy`, `totalRealizedBumps`: preference-driven shift selection, sequential vs.
  static bump chains, chronological simulation, and worst-case exactness of identical preferences.
* `Papers.arxiv_2312_06139.MIPNTPSolution`, `mipNTPObjective`: real-valued big-M MIP model and
  discrete-continuous equivalence via earliest-start integerization.

## Source correspondence

* Offline parameters, variables, and feasible schedules: `pdes.tex`, Table 1 and Section 2.2.
* Shift-selection rules and bump chain equation: `pdes.tex`, Section 2.2 and
  `appendix.tex`, Algorithm 2.
* Potential bump set and worst-case optimality under identical preferences: `pdes.tex`, Section
  2.3 and `appendix.tex`.
* Big-M MIP formulation: `pdes.tex`, Section 2.4 (`\label{eq1}`–`\label{eq7}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06139

/-! ### 1. Offline NTP Instances, Notification Schedules, and Potential Bumps -/

/-- An offline instance of the Notification Timing Problem consisting of `M` employees ordered by
seniority (`0` most senior), integer planning horizon `H`, and employee response delays `r`. -/
@[ext]
structure NTPInstance where
  /-- Number of employees (and shifts), indexed by `Fin M` in seniority order. -/
  M : ℕ
  /-- Planning horizon within which all employee responses must occur. -/
  H : ℕ
  /-- Response delay `r i` of each employee `i : Fin M`. -/
  r : Fin M → ℕ

/-- Response time `e_i = s_i + r_i` of employee `i` when notified at time `s i`. -/
def responseTime (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) : ℕ := s i + I.r i

/-- Definitional expansion of `responseTime`. -/
theorem responseTime_def (I : NTPInstance) (s : Fin I.M → ℕ) :
    responseTime I s = fun i ↦ s i + I.r i := by rfl

/-- Evaluation of `responseTime` at employee `i`. -/
@[simp, grind =] theorem responseTime_apply (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) :
    responseTime I s i = s i + I.r i := by rfl

/-- A notification schedule respects seniority if senior employees are notified no later than
junior employees. -/
def RespectsSeniority {M : ℕ} (s : Fin M → ℕ) : Prop := Monotone s

/-- Definitional characterization of `RespectsSeniority` as monotonicity. -/
theorem respectsSeniority_def {M : ℕ} (s : Fin M → ℕ) :
    RespectsSeniority s ↔ Monotone s := by rfl

/-- Pairwise non-strict characterization of `RespectsSeniority`. -/
@[simp, grind =] theorem respectsSeniority_iff {M : ℕ} (s : Fin M → ℕ) :
    RespectsSeniority s ↔ ∀ i j : Fin M, i ≤ j → s i ≤ s j := by rfl

/-- Strict-pair characterization of `RespectsSeniority`. -/
theorem respectsSeniority_iff_lt {M : ℕ} (s : Fin M → ℕ) :
    RespectsSeniority s ↔ ∀ i j : Fin M, i < j → s i ≤ s j := by
  refine ⟨fun hs i j hij ↦ hs (le_of_lt hij), fun hs i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact hs i j hlt

/-- A notification schedule lies within the horizon if every employee responds by `I.H`. -/
def WithinHorizon (I : NTPInstance) (s : Fin I.M → ℕ) : Prop :=
  ∀ i : Fin I.M, responseTime I s i ≤ I.H

/-- Definitional expansion of `WithinHorizon`. -/
theorem withinHorizon_def (I : NTPInstance) (s : Fin I.M → ℕ) :
    WithinHorizon I s ↔ ∀ i : Fin I.M, responseTime I s i ≤ I.H := by rfl

/-- Pairwise evaluation of `WithinHorizon` in terms of notification times and response delays. -/
@[simp, grind =] theorem withinHorizon_iff (I : NTPInstance) (s : Fin I.M → ℕ) :
    WithinHorizon I s ↔ ∀ i : Fin I.M, s i + I.r i ≤ I.H := by rfl

/-- A discrete notification schedule is feasible for `I` if it respects seniority and every
employee responds within the planning horizon `I.H`. -/
def IsFeasibleSchedule (I : NTPInstance) (s : Fin I.M → ℕ) : Prop :=
  RespectsSeniority s ∧ WithinHorizon I s

/-- Definitional expansion of `IsFeasibleSchedule`. -/
@[simp, grind =] theorem isFeasibleSchedule_iff (I : NTPInstance) (s : Fin I.M → ℕ) :
    IsFeasibleSchedule I s ↔ RespectsSeniority s ∧ WithinHorizon I s := by rfl
alias isFeasibleSchedule_def := isFeasibleSchedule_iff

/-- An offline NTP instance admits a feasible notification schedule if and only if every employee's
response delay is at most the planning horizon. -/
theorem exists_isFeasibleSchedule_iff (I : NTPInstance) :
    (∃ s, IsFeasibleSchedule I s) ↔ ∀ i : Fin I.M, I.r i ≤ I.H := by
  refine ⟨?_, fun hr ↦ ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun i ↦ by simpa using hr i⟩⟩
  rintro ⟨s, -, hH⟩ i; have hi := hH i; simp only [responseTime_apply] at hi; omega

/-- Set of junior employees `j > i` who respond strictly earlier than employee `i` under `s`. -/
def potentialBumpSet (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) : Finset (Fin I.M) :=
  Finset.univ.filter fun j ↦ i < j ∧ responseTime I s j < responseTime I s i

/-- Definitional expansion of `potentialBumpSet`. -/
theorem potentialBumpSet_def (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) :
    potentialBumpSet I s i =
      Finset.univ.filter fun j ↦ i < j ∧ responseTime I s j < responseTime I s i := by rfl

/-- Membership characterization for `potentialBumpSet`. -/
@[simp, grind =] theorem mem_potentialBumpSet (I : NTPInstance) (s : Fin I.M → ℕ) (i j : Fin I.M) :
    j ∈ potentialBumpSet I s i ↔ i < j ∧ responseTime I s j < responseTime I s i := by
  simp [potentialBumpSet]

/-- If `s` respects seniority and `I.r i ≤ I.r j` for `i < j`, then `j` cannot be potentially
bumped by `i`. -/
theorem notMem_potentialBumpSet_of_le (I : NTPInstance) {s : Fin I.M → ℕ}
    (hs : RespectsSeniority s) {i j : Fin I.M} (hij : i < j) (hr : I.r i ≤ I.r j) :
    j ∉ potentialBumpSet I s i := by
  rw [mem_potentialBumpSet]; rintro ⟨-, hlt⟩
  have hsij : s i ≤ s j := hs (le_of_lt hij)
  simp only [responseTime_apply] at hlt; omega

/-- Number of potential bumps induced by employee `i` under schedule `s`. -/
def potentialBumpsBy (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) : ℕ :=
  (potentialBumpSet I s i).card

/-- Definitional expansion of `potentialBumpsBy`. -/
theorem potentialBumpsBy_def (I : NTPInstance) (s : Fin I.M → ℕ) :
    potentialBumpsBy I s = fun i ↦ (potentialBumpSet I s i).card := by rfl

/-- Evaluation of `potentialBumpsBy` at employee `i`. -/
@[simp, grind =] theorem potentialBumpsBy_apply (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) :
    potentialBumpsBy I s i = (potentialBumpSet I s i).card := by rfl

/-- Total number of potential bumps summed across all employees under schedule `s`. -/
def totalPotentialBumps (I : NTPInstance) (s : Fin I.M → ℕ) : ℕ :=
  ∑ i : Fin I.M, potentialBumpsBy I s i

/-- Definitional expansion of `totalPotentialBumps`. -/
@[grind =] theorem totalPotentialBumps_apply (I : NTPInstance) (s : Fin I.M → ℕ) :
    totalPotentialBumps I s = ∑ i : Fin I.M, potentialBumpsBy I s i := by rfl
alias totalPotentialBumps_def := totalPotentialBumps_apply

private theorem sum_card_Ioi_fin (M : ℕ) :
    (∑ i : Fin M, (Finset.univ.filter fun j : Fin M ↦ i < j).card) = M.choose 2 := by
  have hsum : (∑ i : Fin M, (Finset.univ.filter fun j : Fin M ↦ i < j).card) =
      ((Finset.univ : Finset (Fin M × Fin M)).filter fun p ↦ p.1 < p.2).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun ⟨i, j⟩ _ ↦ (i, j)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ h; simpa using h
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact ⟨⟨i, j⟩, by simp [h], rfl⟩
  have hpow : (Finset.powersetCard 2 (Finset.univ : Finset (Fin M))).card = M.choose 2 := by
    simp [Finset.card_powersetCard]
  rw [hsum, ← hpow]
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin M))) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair h.ne⟩
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at h₁ h₂
    dsimp only at heq
    have hi₁ : i₁ ∈ ({i₂, j₂} : Finset (Fin M)) := heq ▸ Finset.mem_insert_self i₁ {j₁}
    have hj₁ : j₁ ∈ ({i₂, j₂} : Finset (Fin M)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi₁ hj₁
    ext <;> (dsimp only; omega)
  · intro S hS
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨a, b, hab, rfl⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨(a, b), by simp [hlt], rfl⟩
    · exact absurd rfl hab
    · exact ⟨(b, a), by simp [hgt], by ext x; simp [or_comm]⟩

/-- Total potential bumps under any schedule is at most `I.M.choose 2`. -/
theorem totalPotentialBumps_le_choose_two (I : NTPInstance) (s : Fin I.M → ℕ) :
    totalPotentialBumps I s ≤ I.M.choose 2 := by
  rw [totalPotentialBumps_apply, ← sum_card_Ioi_fin]
  exact Finset.sum_le_sum fun i _ ↦ Finset.card_le_card fun j hj ↦ by
    simp [(mem_potentialBumpSet I s i j).mp hj |>.1]

/-- A schedule `s` is optimal for potential bumps if it is feasible and minimizes
`totalPotentialBumps I` over all feasible schedules. -/
def IsOptimalPotentialSchedule (I : NTPInstance) (s : Fin I.M → ℕ) : Prop :=
  IsFeasibleSchedule I s ∧
    ∀ s', IsFeasibleSchedule I s' → totalPotentialBumps I s ≤ totalPotentialBumps I s'

/-- Definitional expansion of `IsOptimalPotentialSchedule`. -/
@[simp, grind =] theorem isOptimalPotentialSchedule_iff (I : NTPInstance) (s : Fin I.M → ℕ) :
    IsOptimalPotentialSchedule I s ↔
      IsFeasibleSchedule I s ∧
        ∀ s', IsFeasibleSchedule I s' → totalPotentialBumps I s ≤ totalPotentialBumps I s' := by
  rfl
alias isOptimalPotentialSchedule_def := isOptimalPotentialSchedule_iff

/-- Minimum total potential bumps achievable over all feasible schedules of `I`. -/
noncomputable def minPotentialBumps (I : NTPInstance) : ℕ :=
  sInf (totalPotentialBumps I '' {s | IsFeasibleSchedule I s})

/-- Definitional expansion of `minPotentialBumps`. -/
theorem minPotentialBumps_def (I : NTPInstance) :
    minPotentialBumps I = sInf (totalPotentialBumps I '' {s | IsFeasibleSchedule I s}) := by rfl

/-- Every feasible schedule has total potential bumps at least `minPotentialBumps I`. -/
theorem minPotentialBumps_le_of_feasible (I : NTPInstance) {s : Fin I.M → ℕ}
    (hs : IsFeasibleSchedule I s) : minPotentialBumps I ≤ totalPotentialBumps I s := by
  exact Nat.sInf_le ⟨s, hs, rfl⟩

/-- Whenever `I` has response delays within the horizon, an optimal potential-bump schedule
exists. -/
theorem exists_isOptimalPotentialSchedule (I : NTPInstance) (hr : ∀ i : Fin I.M, I.r i ≤ I.H) :
    ∃ s, IsOptimalPotentialSchedule I s := by
  obtain ⟨s₀, hs₀⟩ := (exists_isFeasibleSchedule_iff I).mpr hr
  have hmem : minPotentialBumps I ∈ totalPotentialBumps I '' {s | IsFeasibleSchedule I s} :=
    Nat.sInf_mem ⟨totalPotentialBumps I s₀, s₀, hs₀, rfl⟩
  rcases hmem with ⟨s, hs, hval⟩
  exact ⟨s, hs, fun _ hs' ↦ hval ▸ minPotentialBumps_le_of_feasible I hs'⟩

/-- When `I` admits a feasible schedule, `s` is optimal for potential bumps if and only if `s` is
feasible and achieves `minPotentialBumps I`. -/
theorem isOptimalPotentialSchedule_iff_eq_minPotentialBumps (I : NTPInstance)
    (hfeas : ∃ s, IsFeasibleSchedule I s) (s : Fin I.M → ℕ) :
    IsOptimalPotentialSchedule I s ↔
      IsFeasibleSchedule I s ∧ totalPotentialBumps I s = minPotentialBumps I := by
  refine ⟨fun ⟨hs, hmin⟩ ↦ ⟨hs, le_antisymm ?_ (minPotentialBumps_le_of_feasible I hs)⟩,
    fun ⟨hs, heq⟩ ↦ ⟨hs, fun _ hs' ↦ heq ▸ minPotentialBumps_le_of_feasible I hs'⟩⟩
  rcases hfeas with ⟨s₀, hs₀⟩
  have hmem : minPotentialBumps I ∈ totalPotentialBumps I '' {s' | IsFeasibleSchedule I s'} :=
    Nat.sInf_mem ⟨totalPotentialBumps I s₀, s₀, hs₀, rfl⟩
  rcases hmem with ⟨sOpt, hsOpt, hval⟩; rw [← hval]; exact hmin sOpt hsOpt

/-! ### 2. Employee Shift Preferences, Bump Chains, and Worst-Case Identical Preferences -/

/-- A profile of strict shift preferences for `M` employees over `M` shifts: `(prefs i) r` is the
shift at preference rank `r : Fin M` for employee `i` (`0` most preferred), and `(prefs i).symm l`
is the rank of shift `l` for employee `i`. -/
abbrev PreferenceProfile (M : ℕ) : Type := Fin M → Equiv.Perm (Fin M)

/-- Identical employee preferences ranking shifts `0, 1, ..., M - 1` in the same order. -/
def identicalPreferences (M : ℕ) : PreferenceProfile M := fun _ ↦ Equiv.refl (Fin M)

/-- Definitional expansion of `identicalPreferences`. -/
theorem identicalPreferences_def (M : ℕ) :
    identicalPreferences M = fun _ ↦ Equiv.refl (Fin M) := by rfl

/-- Evaluation of `identicalPreferences` at employee `i` and rank `r`. -/
@[simp, grind =] theorem identicalPreferences_apply (M : ℕ) (i r : Fin M) :
    identicalPreferences M i r = r := by rfl

/-- Evaluation of the inverse rank map under `identicalPreferences`. -/
@[simp, grind =] theorem identicalPreferences_symm_apply (M : ℕ) (i l : Fin M) :
    (identicalPreferences M i).symm l = l := by rfl

/-- Assignment state mapping each shift `l : Fin M` to its currently assigned employee (if any). -/
abbrev ShiftAssignment (M : ℕ) : Type := Fin M → Option (Fin M)

/-- Initial empty shift assignment in which all shifts are unoccupied. -/
def emptyAssignment (M : ℕ) : ShiftAssignment M := fun _ ↦ none

/-- Definitional expansion of `emptyAssignment`. -/
theorem emptyAssignment_def (M : ℕ) : emptyAssignment M = fun _ ↦ none := by rfl

/-- Evaluation of `emptyAssignment` at shift `l`. -/
@[simp, grind =] theorem emptyAssignment_apply (M : ℕ) (l : Fin M) :
    emptyAssignment M l = none := by rfl

/-- Shift `l` is available to employee `i` in state `asgn` if it is unoccupied or occupied by a
strictly junior employee `j > i`. -/
def IsShiftAvailable {M : ℕ} (asgn : ShiftAssignment M) (i l : Fin M) : Prop :=
  match asgn l with | none => True | some j => i < j

/-- Definitional expansion of `IsShiftAvailable`. -/
theorem isShiftAvailable_def {M : ℕ} (asgn : ShiftAssignment M) (i l : Fin M) :
    IsShiftAvailable asgn i l ↔ match asgn l with | none => True | some j => i < j := by rfl

/-- Universal quantifier characterization of `IsShiftAvailable`. -/
@[simp, grind =]
theorem isShiftAvailable_iff {M : ℕ} (asgn : ShiftAssignment M) (i l : Fin M) :
    IsShiftAvailable asgn i l ↔ ∀ j : Fin M, asgn l = some j → i < j := by
  unfold IsShiftAvailable
  cases asgn l <;> simp

/-- Decidability of `IsShiftAvailable`. -/
instance instDecidableIsShiftAvailable {M : ℕ} (asgn : ShiftAssignment M) (i l : Fin M) :
    Decidable (IsShiftAvailable asgn i l) :=
  match h : asgn l with
  | none => isTrue ((isShiftAvailable_iff asgn i l).mpr fun _ hj ↦ by simp [h] at hj)
  | some j => decidable_of_iff (i < j) (by rw [isShiftAvailable_iff]; simp [h])

private theorem isShiftAvailable_iff_of_some {M : ℕ} {asgn : ShiftAssignment M} {i l j : Fin M}
    (h : asgn l = some j) : IsShiftAvailable asgn i l ↔ i < j := by
  simp [IsShiftAvailable, h]

private theorem isShiftAvailable_update_of_ne {M : ℕ} {asgn : ShiftAssignment M} {i l l' : Fin M}
    {v : Option (Fin M)} (h : l' ≠ l) :
    IsShiftAvailable (Function.update asgn l v) i l' ↔ IsShiftAvailable asgn i l' := by
  simp [IsShiftAvailable, Function.update_of_ne h]

/-- Employee `i`'s most preferred available shift in state `asgn` under `prefs`, or `none` if all
shifts are occupied by employees at least as senior as `i`. -/
def nextPreferredShift {M : ℕ} (prefs : PreferenceProfile M) (asgn : ShiftAssignment M)
    (i : Fin M) : Option (Fin M) :=
  let avail := (Finset.univ : Finset (Fin M)).filter fun r ↦ IsShiftAvailable asgn i (prefs i r)
  if h : avail.Nonempty then some (prefs i (avail.min' h)) else none

/-- Definitional expansion of `nextPreferredShift`. -/
theorem nextPreferredShift_def {M : ℕ} (prefs : PreferenceProfile M) (asgn : ShiftAssignment M)
    (i : Fin M) :
    nextPreferredShift prefs asgn i =
      let avail :=
        (Finset.univ : Finset (Fin M)).filter fun r ↦ IsShiftAvailable asgn i (prefs i r)
      if h : avail.Nonempty then some (prefs i (avail.min' h)) else none := by rfl

/-- `nextPreferredShift` returns `none` if and only if no shift is available to `i`. -/
@[simp, grind =]
theorem nextPreferredShift_eq_none_iff {M : ℕ} (prefs : PreferenceProfile M)
    (asgn : ShiftAssignment M) (i : Fin M) :
    nextPreferredShift prefs asgn i = none ↔ ∀ l : Fin M, ¬ IsShiftAvailable asgn i l := by
  unfold nextPreferredShift
  dsimp only
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    rcases h with ⟨r, hr⟩
    exact ⟨prefs i r, (Finset.mem_filter.mp hr).2⟩
  · refine ⟨fun _ l hl ↦ h ⟨(prefs i).symm l, ?_⟩, fun _ ↦ rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Equiv.apply_symm_apply]⟩

/-- `nextPreferredShift` returns `some l` if and only if `l` is available to `i` and every shift
strictly higher in `i`'s preference order is unavailable to `i`. -/
@[simp, grind =]
theorem nextPreferredShift_eq_some_iff {M : ℕ} (prefs : PreferenceProfile M)
    (asgn : ShiftAssignment M) (i l : Fin M) :
    nextPreferredShift prefs asgn i = some l ↔
      IsShiftAvailable asgn i l ∧
        ∀ l' : Fin M, (prefs i).symm l' < (prefs i).symm l → ¬ IsShiftAvailable asgn i l' := by
  unfold nextPreferredShift
  dsimp only
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ h)).2, fun l' hlt hl' ↦ ?_⟩
      simp only [Equiv.symm_apply_apply] at hlt
      exact not_le_of_gt hlt (Finset.min'_le _ _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Equiv.apply_symm_apply]⟩))
    · rintro ⟨hl, hmin⟩
      have hmem : (prefs i).symm l ∈
          (Finset.univ : Finset (Fin M)).filter fun r ↦ IsShiftAvailable asgn i (prefs i r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Equiv.apply_symm_apply]⟩
      have hle := Finset.min'_le _ _ hmem
      have hge : (prefs i).symm l ≤ Finset.min' _ h := by
        by_contra! hlt
        exact hmin (prefs i (Finset.min' _ h)) (by simpa using hlt)
          (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      rw [le_antisymm hle hge, Equiv.apply_symm_apply]
  · simp only [false_iff, not_and]
    exact fun hl _ ↦ h ⟨(prefs i).symm l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rwa [Equiv.apply_symm_apply]⟩⟩

private theorem lt_of_nextPreferredShift_some {M : ℕ} {prefs : PreferenceProfile M}
    {asgn : ShiftAssignment M} {i l j : Fin M}
    (hnext : nextPreferredShift prefs asgn i = some l) (hasgn : asgn l = some j) :
    i < j :=
  (isShiftAvailable_iff_of_some hasgn).mp ((nextPreferredShift_eq_some_iff prefs asgn i l).mp
    hnext).1

/-- Sequential bump chain induced by employee `i`'s arrival on `asgn` under `prefs`, updating the
shift assignment at each displacement step. -/
def computeBumpChain {M : ℕ} (prefs : PreferenceProfile M) (asgn : ShiftAssignment M)
    (i : Fin M) : List (Fin M) :=
  match _hnext : nextPreferredShift prefs asgn i with
  | none => []
  | some l =>
    match _hasgn : asgn l with
    | none => []
    | some j => j :: computeBumpChain prefs (Function.update asgn l (some i)) j
termination_by M - i.val
decreasing_by
  exact Nat.sub_lt_sub_left i.isLt (lt_of_nextPreferredShift_some _hnext _hasgn)

/-- Updated shift assignment resulting from employee `i`'s arrival and any resulting bump chain. -/
def applyEmployeeArrival {M : ℕ} (prefs : PreferenceProfile M) (asgn : ShiftAssignment M)
    (i : Fin M) : ShiftAssignment M :=
  match _hnext : nextPreferredShift prefs asgn i with
  | none => asgn
  | some l =>
    let asgn' := Function.update asgn l (some i)
    match _hasgn : asgn l with
    | none => asgn'
    | some j => applyEmployeeArrival prefs asgn' j
termination_by M - i.val
decreasing_by
  exact Nat.sub_lt_sub_left i.isLt (lt_of_nextPreferredShift_some _hnext _hasgn)

/-- Static bump chain computed by repeatedly looking up `nextPreferredShift` and occupant against
the unmodified pre-arrival assignment `asgn`. -/
def staticBumpChain {M : ℕ} (prefs : PreferenceProfile M) (asgn : ShiftAssignment M)
    (i : Fin M) : List (Fin M) :=
  match _hnext : nextPreferredShift prefs asgn i with
  | none => []
  | some l =>
    match _hasgn : asgn l with
    | none => []
    | some j => j :: staticBumpChain prefs asgn j
termination_by M - i.val
decreasing_by
  exact Nat.sub_lt_sub_left i.isLt (lt_of_nextPreferredShift_some _hnext _hasgn)

/-- Unfolding equation for `computeBumpChain`. -/
theorem computeBumpChain_def {M : ℕ} (prefs : PreferenceProfile M) (asgn : ShiftAssignment M)
    (i : Fin M) :
    computeBumpChain prefs asgn i =
      match nextPreferredShift prefs asgn i with
      | none => []
      | some l =>
        match asgn l with
        | none => []
        | some j => j :: computeBumpChain prefs (Function.update asgn l (some i)) j := by
  conv_lhs => unfold computeBumpChain
  split
  · rename_i h; simp [h]
  · rename_i l h; simp only [h]; split <;> (rename_i h2; simp [h2])

/-- Unfolding equation for `applyEmployeeArrival`. -/
theorem applyEmployeeArrival_def {M : ℕ} (prefs : PreferenceProfile M) (asgn : ShiftAssignment M)
    (i : Fin M) :
    applyEmployeeArrival prefs asgn i =
      match nextPreferredShift prefs asgn i with
      | none => asgn
      | some l =>
        let asgn' := Function.update asgn l (some i)
        match asgn l with
        | none => asgn'
        | some j => applyEmployeeArrival prefs asgn' j := by
  conv_lhs => unfold applyEmployeeArrival
  split
  · rename_i h; simp [h]
  · rename_i l h; simp only [h]; split <;> (rename_i h2; simp [h2])

/-- Unfolding equation for `staticBumpChain`. -/
theorem staticBumpChain_def {M : ℕ} (prefs : PreferenceProfile M) (asgn : ShiftAssignment M)
    (i : Fin M) :
    staticBumpChain prefs asgn i =
      match nextPreferredShift prefs asgn i with
      | none => []
      | some l =>
        match asgn l with
        | none => []
        | some j => j :: staticBumpChain prefs asgn j := by
  conv_lhs => unfold staticBumpChain
  split
  · rename_i h; simp [h]
  · rename_i l h; simp only [h]; split <;> (rename_i h2; simp [h2])

private def SameAvailableFrom {M : ℕ} (i : Fin M) (asgn₁ asgn₂ : ShiftAssignment M) : Prop :=
  ∀ u : Fin M, i ≤ u → ∀ l' : Fin M,
    (IsShiftAvailable asgn₁ u l' ↔ IsShiftAvailable asgn₂ u l') ∧
      (IsShiftAvailable asgn₁ u l' → asgn₁ l' = asgn₂ l')

private theorem computeBumpChain_eq_staticBumpChain_aux {M : ℕ} (prefs : PreferenceProfile M) :
    ∀ (k : ℕ) (i : Fin M) (asgn₁ asgn₂ : ShiftAssignment M),
      M - i.val ≤ k → SameAvailableFrom i asgn₁ asgn₂ →
        computeBumpChain prefs asgn₁ i = staticBumpChain prefs asgn₂ i
  | 0, i, _, _, hk, _ => absurd i.isLt (by omega)
  | k + 1, i, asgn₁, asgn₂, hk, hsame => by
    have hnext_eq : nextPreferredShift prefs asgn₁ i = nextPreferredShift prefs asgn₂ i := by
      cases h₂ : nextPreferredShift prefs asgn₂ i with
      | none =>
        rw [nextPreferredShift_eq_none_iff] at h₂ ⊢
        exact fun l ↦ (hsame i le_rfl l).1.not.mpr (h₂ l)
      | some l =>
        rw [nextPreferredShift_eq_some_iff] at h₂ ⊢
        exact ⟨(hsame i le_rfl l).1.mpr h₂.1,
          fun l' hlt ↦ (hsame i le_rfl l').1.not.mpr (h₂.2 l' hlt)⟩
    rw [computeBumpChain_def, staticBumpChain_def, ← hnext_eq]
    cases hnext : nextPreferredShift prefs asgn₁ i with
    | none => rfl
    | some l =>
      have havail := ((nextPreferredShift_eq_some_iff prefs asgn₁ i l).mp hnext).1
      dsimp only
      rw [← (hsame i le_rfl l).2 havail]
      cases hasgn : asgn₁ l with
      | none => rfl
      | some j =>
        have hij : i < j := lt_of_nextPreferredShift_some hnext hasgn
        dsimp only
        congr 1
        refine computeBumpChain_eq_staticBumpChain_aux prefs k j
          (Function.update asgn₁ l (some i)) asgn₂ (by omega) fun u hju l' ↦ ?_
        by_cases hll : l' = l
        · subst hll
          have hn₁ : ¬ IsShiftAvailable (Function.update asgn₁ l' (some i)) u l' := by
            rw [isShiftAvailable_iff_of_some (Function.update_self ..)]
            exact not_lt_of_ge (le_of_lt (lt_of_lt_of_le hij hju))
          have hn₀ : ¬ IsShiftAvailable asgn₁ u l' := by
            rw [isShiftAvailable_iff_of_some hasgn]
            exact not_lt_of_ge hju
          have hn₂ := mt (hsame u (le_of_lt (lt_of_lt_of_le hij hju)) l').1.mpr hn₀
          exact ⟨iff_of_false hn₁ hn₂, fun h ↦ absurd h hn₁⟩
        · rw [isShiftAvailable_update_of_ne hll, Function.update_of_ne hll]
          exact hsame u (le_of_lt (lt_of_lt_of_le hij hju)) l'

/-- Evaluating `computeBumpChain` by sequentially updating the assignment at each displacement is
identical to `staticBumpChain`, which evaluates every lookup against the pre-arrival assignment. -/
theorem computeBumpChain_eq_staticBumpChain {M : ℕ} (prefs : PreferenceProfile M)
    (asgn : ShiftAssignment M) (i : Fin M) :
    computeBumpChain prefs asgn i = staticBumpChain prefs asgn i := by
  exact computeBumpChain_eq_staticBumpChain_aux prefs (M - i.val) i asgn asgn le_rfl
    fun _ _ _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

/-- `asgn` bijectively assigns shifts to the subset `R : Finset (Fin M)` of employees. -/
def IsPartialShiftBijection {M : ℕ} (asgn : ShiftAssignment M) (R : Finset (Fin M)) : Prop :=
  (∀ l u : Fin M, asgn l = some u → u ∈ R) ∧
    (∀ l₁ l₂ u : Fin M, asgn l₁ = some u → asgn l₂ = some u → l₁ = l₂) ∧
    (∀ u ∈ R, ∃ l : Fin M, asgn l = some u)

/-- Definitional expansion of `IsPartialShiftBijection`. -/
@[simp, grind =] theorem isPartialShiftBijection_iff {M : ℕ} (asgn : ShiftAssignment M)
    (R : Finset (Fin M)) :
    IsPartialShiftBijection asgn R ↔
      (∀ l u : Fin M, asgn l = some u → u ∈ R) ∧
        (∀ l₁ l₂ u : Fin M, asgn l₁ = some u → asgn l₂ = some u → l₁ = l₂) ∧
        (∀ u ∈ R, ∃ l : Fin M, asgn l = some u) := by rfl
alias isPartialShiftBijection_def := isPartialShiftBijection_iff

/-- The empty assignment is a partial shift bijection onto `∅`. -/
theorem isPartialShiftBijection_emptyAssignment (M : ℕ) :
    IsPartialShiftBijection (emptyAssignment M) ∅ := by simp [IsPartialShiftBijection]

private theorem card_filter_lt_fin {M : ℕ} (i : Fin M) :
    ((Finset.univ : Finset (Fin M)).filter (· < i)).card = i.val := by
  refine (Finset.card_bij (fun (u : Fin M) _ ↦ u.val)
    (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
    (Finset.card_range i.val)

/-- Whenever `asgn` is a partial shift bijection onto `R` and `i ∉ R`, at least one shift is
available to `i`, so `nextPreferredShift prefs asgn i` is `some l` (never `none`). -/
theorem exists_nextPreferredShift_of_isPartialShiftBijection {M : ℕ}
    (prefs : PreferenceProfile M) {asgn : ShiftAssignment M} {R : Finset (Fin M)} {i : Fin M}
    (hbij : IsPartialShiftBijection asgn R) (hi : i ∉ R) :
    ∃ l : Fin M, nextPreferredShift prefs asgn i = some l := by
  rcases hbij with ⟨hmem, hinj, -⟩; by_contra hnone
  have hall : ∀ l : Fin M, ¬ IsShiftAvailable asgn i l := by
    rw [← nextPreferredShift_eq_none_iff prefs]
    cases h : nextPreferredShift prefs asgn i with
    | none => rfl
    | some l => exact absurd ⟨l, h⟩ hnone
  have hsub : ∀ l : Fin M, ∃ u : Fin M, asgn l = some u ∧ u < i := fun l ↦ by
    have hnl := hall l; rw [isShiftAvailable_iff] at hnl; push Not at hnl
    rcases hnl with ⟨u, hu, hle⟩
    exact ⟨u, hu, lt_of_le_of_ne hle fun heq ↦ hi (heq ▸ hmem l u hu)⟩
  let g : Fin M → Fin M := fun l ↦ (hsub l).choose
  have hcard : (Finset.univ : Finset (Fin M)).card ≤
      ((Finset.univ : Finset (Fin M)).filter (· < i)).card :=
    Finset.card_le_card_of_injOn g
      (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsub l).choose_spec.2⟩)
      (fun l₁ _ l₂ _ heq ↦ hinj l₁ l₂ (g l₁) (hsub l₁).choose_spec.1
        (heq ▸ (hsub l₂).choose_spec.1))
  rw [Finset.card_univ, Fintype.card_fin, card_filter_lt_fin] at hcard
  exact not_le_of_gt i.isLt hcard

private theorem update_inj_of_notMem {M : ℕ} {asgn : ShiftAssignment M} {R : Finset (Fin M)}
    {i l : Fin M} (hmem : ∀ l' u, asgn l' = some u → u ∈ R)
    (hinj : ∀ l₁ l₂ u, asgn l₁ = some u → asgn l₂ = some u → l₁ = l₂) (hi : i ∉ R) :
    ∀ l₁ l₂ u, Function.update asgn l (some i) l₁ = some u →
      Function.update asgn l (some i) l₂ = some u → l₁ = l₂ := fun l₁ l₂ u h₁ h₂ ↦ by
  by_cases h1 : l₁ = l <;> by_cases h2 : l₂ = l
  · exact h1.trans h2.symm
  · obtain rfl : i = u := Option.some.inj (by simpa [h1] using h₁)
    exact absurd (hmem l₂ i (by simpa [Function.update_of_ne h2] using h₂)) hi
  · obtain rfl : i = u := Option.some.inj (by simpa [h2] using h₂)
    exact absurd (hmem l₁ i (by simpa [Function.update_of_ne h1] using h₁)) hi
  · exact hinj l₁ l₂ u (by simpa [Function.update_of_ne h1] using h₁)
      (by simpa [Function.update_of_ne h2] using h₂)

private theorem isPartialShiftBijection_update_none {M : ℕ} {asgn : ShiftAssignment M}
    {R : Finset (Fin M)} {i l : Fin M} (hbij : IsPartialShiftBijection asgn R) (hi : i ∉ R)
    (hasgn : asgn l = none) :
    IsPartialShiftBijection (Function.update asgn l (some i)) (insert i R) := by
  rcases hbij with ⟨hmem, hinj, hsurj⟩
  refine ⟨fun l' u h ↦ ?_, update_inj_of_notMem hmem hinj hi, fun u hu ↦ ?_⟩
  · by_cases hll : l' = l
    · obtain rfl : i = u := Option.some.inj (by simpa [hll] using h)
      exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (hmem l' u (by simpa [Function.update_of_ne hll] using h))
  · rcases Finset.mem_insert.mp hu with rfl | huR
    · exact ⟨l, by simp⟩
    · rcases hsurj u huR with ⟨l', hl'⟩
      have hne : l' ≠ l := fun heq ↦ by rw [heq, hasgn] at hl'; cases hl'
      exact ⟨l', by rw [Function.update_of_ne hne]; exact hl'⟩

private theorem isPartialShiftBijection_update_some {M : ℕ} {asgn : ShiftAssignment M}
    {R : Finset (Fin M)} {i l j : Fin M} (hbij : IsPartialShiftBijection asgn R) (hi : i ∉ R)
    (hasgn : asgn l = some j) :
    IsPartialShiftBijection (Function.update asgn l (some i)) (insert i (R.erase j)) := by
  rcases hbij with ⟨hmem, hinj, hsurj⟩
  refine ⟨fun l' u h ↦ ?_, update_inj_of_notMem hmem hinj hi, fun u hu ↦ ?_⟩
  · by_cases hll : l' = l
    · obtain rfl : i = u := Option.some.inj (by simpa [hll] using h)
      exact Finset.mem_insert_self ..
    · have hu' : asgn l' = some u := by simpa [Function.update_of_ne hll] using h
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun heq ↦ hll (hinj l' l j (heq ▸ hu') hasgn), hmem l' u hu'⟩)
  · rcases Finset.mem_insert.mp hu with rfl | huE
    · exact ⟨l, by simp⟩
    · rcases Finset.mem_erase.mp huE with ⟨huj, huR⟩
      rcases hsurj u huR with ⟨l', hl'⟩
      have hne : l' ≠ l := fun heq ↦ huj (Option.some.inj (hl'.symm.trans (heq ▸ hasgn)))
      exact ⟨l', by rw [Function.update_of_ne hne]; exact hl'⟩

private theorem arrival_invariant_aux {M : ℕ} (prefs : PreferenceProfile M) :
    ∀ (k : ℕ) (asgn : ShiftAssignment M) (R : Finset (Fin M)) (i : Fin M),
      M - i.val ≤ k → IsPartialShiftBijection asgn R → i ∉ R →
        List.Pairwise (· < ·) (i :: computeBumpChain prefs asgn i) ∧
          (∀ j ∈ computeBumpChain prefs asgn i, i < j ∧ j ∈ R) ∧
          IsPartialShiftBijection (applyEmployeeArrival prefs asgn i) (insert i R)
  | 0, _, _, i, hk, _, _ => absurd i.isLt (by omega)
  | k + 1, asgn, R, i, hk, hbij, hi => by
    obtain ⟨l, hnext⟩ := exists_nextPreferredShift_of_isPartialShiftBijection prefs hbij hi
    rw [computeBumpChain_def, applyEmployeeArrival_def, hnext]; dsimp only
    cases hasgn : asgn l with
    | none =>
      exact ⟨List.pairwise_singleton _ _, fun _ h ↦ absurd h List.not_mem_nil,
        isPartialShiftBijection_update_none hbij hi hasgn⟩
    | some j =>
      have hij : i < j := lt_of_nextPreferredShift_some hnext hasgn
      have hjR : j ∈ R := hbij.1 l j hasgn
      let R' := insert i (R.erase j)
      have hjR' : j ∉ R' := fun hm ↦ (Finset.mem_insert.mp hm).elim hij.ne'
        fun h ↦ (Finset.mem_erase.mp h).1 rfl
      obtain ⟨hpair, hmem', hfinal⟩ := arrival_invariant_aux prefs k
        (Function.update asgn l (some i)) R' j (by omega)
        (isPartialShiftBijection_update_some hbij hi hasgn) hjR'
      dsimp only
      refine ⟨List.pairwise_cons.mpr ⟨fun u hu ↦ (List.mem_cons.mp hu).elim (· ▸ hij)
        fun hu' ↦ lt_trans hij (hmem' u hu').1, hpair⟩, fun u hu ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨hij, hjR⟩
        · obtain ⟨hju, huR'⟩ := hmem' u hu'
          exact ⟨lt_trans hij hju, Finset.mem_of_mem_erase
            ((Finset.mem_insert.mp huR').resolve_left (lt_trans hij hju).ne')⟩
      · rwa [show insert j R' = insert i R by rw [Finset.insert_comm, Finset.insert_erase hjR]]
          at hfinal

/-- When `asgn` is a partial shift bijection onto `R` and `i ∉ R`, `i :: computeBumpChain` is
strictly increasing in seniority. -/
theorem computeBumpChain_pairwise_lt {M : ℕ} (prefs : PreferenceProfile M)
    {asgn : ShiftAssignment M} {R : Finset (Fin M)} {i : Fin M}
    (hbij : IsPartialShiftBijection asgn R) (hi : i ∉ R) :
    List.Pairwise (· < ·) (i :: computeBumpChain prefs asgn i) := by
  exact (arrival_invariant_aux prefs (M - i.val) asgn R i le_rfl hbij hi).1

/-- When `asgn` is a partial shift bijection onto `R` and `i ∉ R`, `computeBumpChain` has no
duplicate employees. -/
theorem computeBumpChain_nodup {M : ℕ} (prefs : PreferenceProfile M)
    {asgn : ShiftAssignment M} {R : Finset (Fin M)} {i : Fin M}
    (hbij : IsPartialShiftBijection asgn R) (hi : i ∉ R) :
    (computeBumpChain prefs asgn i).Nodup := by
  exact ((computeBumpChain_pairwise_lt prefs hbij hi).tail).imp ne_of_lt

/-- Every employee in `computeBumpChain prefs asgn i` is strictly junior to `i` and belongs to the
pre-arrival assigned set `R`. -/
theorem mem_computeBumpChain_lt_and_mem {M : ℕ} (prefs : PreferenceProfile M)
    {asgn : ShiftAssignment M} {R : Finset (Fin M)} {i : Fin M}
    (hbij : IsPartialShiftBijection asgn R) (hi : i ∉ R) :
    ∀ j ∈ computeBumpChain prefs asgn i, i < j ∧ j ∈ R := by
  exact (arrival_invariant_aux prefs (M - i.val) asgn R i le_rfl hbij hi).2.1

/-- `applyEmployeeArrival` preserves `IsPartialShiftBijection`, extending `R` to `insert i R`. -/
theorem isPartialShiftBijection_applyEmployeeArrival {M : ℕ} (prefs : PreferenceProfile M)
    {asgn : ShiftAssignment M} {R : Finset (Fin M)} {i : Fin M}
    (hbij : IsPartialShiftBijection asgn R) (hi : i ∉ R) :
    IsPartialShiftBijection (applyEmployeeArrival prefs asgn i) (insert i R) := by
  exact (arrival_invariant_aux prefs (M - i.val) asgn R i le_rfl hbij hi).2.2

private def IsIdenticalAssignment {M : ℕ} (asgn : ShiftAssignment M) (R : Finset (Fin M)) : Prop :=
  IsPartialShiftBijection asgn R ∧
    (∀ l : Fin M, (∃ u : Fin M, asgn l = some u) ↔ l.val < R.card) ∧
    (∀ l₁ l₂ u₁ u₂ : Fin M, l₁ < l₂ → asgn l₁ = some u₁ → asgn l₂ = some u₂ → u₁ < u₂)

private theorem isIdenticalAssignment_emptyAssignment (M : ℕ) :
    IsIdenticalAssignment (emptyAssignment M) ∅ :=
  ⟨isPartialShiftBijection_emptyAssignment M, by simp, by simp⟩

private theorem identical_arrival_aux {M : ℕ} :
    ∀ (k : ℕ) (asgn : ShiftAssignment M) (R : Finset (Fin M)) (i : Fin M),
      M - i.val ≤ k → IsIdenticalAssignment asgn R → i ∉ R →
        (computeBumpChain (identicalPreferences M) asgn i).toFinset = R.filter (i < ·) ∧
          IsIdenticalAssignment (applyEmployeeArrival (identicalPreferences M) asgn i) (insert i R)
  | 0, _, _, i, hk, _, _ => absurd i.isLt (by omega)
  | k + 1, asgn, R, i, hk, ⟨hbij, hdom, hmono⟩, hi => by
    by_cases hne : (R.filter (i < ·)).Nonempty
    · let j := (R.filter (i < ·)).min' hne
      obtain ⟨hjR, hij⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      obtain ⟨l₀, hl₀⟩ := hbij.2.2 j hjR
      have hl₀_lt : l₀.val < R.card := (hdom l₀).mp ⟨j, hl₀⟩
      have hlt_l₀ : ∀ l : Fin M, l < l₀ → ∃ u : Fin M, asgn l = some u ∧ u < i := fun l hll ↦ by
        obtain ⟨u, hu⟩ := (hdom l).mpr (lt_trans hll hl₀_lt)
        have huj : u < j := hmono l l₀ u j hll hu hl₀
        have huR : u ∈ R := hbij.1 l u hu
        have hui : u ≤ i := by
          by_contra! hgt
          exact not_le_of_gt huj (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨huR, hgt⟩))
        exact ⟨u, hu, lt_of_le_of_ne hui fun heq ↦ hi (heq ▸ huR)⟩
      have hnext : nextPreferredShift (identicalPreferences M) asgn i = some l₀ := by
        rw [nextPreferredShift_eq_some_iff]
        refine ⟨(isShiftAvailable_iff_of_some hl₀).mpr hij, fun l' hlt ↦ ?_⟩
        obtain ⟨u, hu, hui⟩ := hlt_l₀ l' (by simpa using hlt)
        exact (isShiftAvailable_iff_of_some hu).not.mpr (not_lt_of_gt hui)
      rw [computeBumpChain_def, applyEmployeeArrival_def, hnext]; dsimp only; rw [hl₀]; dsimp only
      let R' := insert i (R.erase j)
      let asgn' := Function.update asgn l₀ (some i)
      have hjR' : j ∉ R' := fun hm ↦ (Finset.mem_insert.mp hm).elim hij.ne'
        fun h ↦ (Finset.mem_erase.mp h).1 rfl
      have hcard_R' : R'.card = R.card := by
        rw [Finset.card_insert_of_notMem fun h ↦ hi (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem hjR]
        have := Finset.card_pos.mpr ⟨j, hjR⟩; omega
      have hident' : IsIdenticalAssignment asgn' R' := by
        refine ⟨isPartialShiftBijection_update_some hbij hi hl₀, fun l ↦ ?_,
          fun l₁ l₂ u₁ u₂ hlt h₁ h₂ ↦ ?_⟩
        · rw [hcard_R', ← hdom l]
          by_cases hll : l = l₀
          · subst hll; simp [asgn', hl₀]
          · simp [asgn', Function.update_of_ne hll]
        · by_cases h1 : l₁ = l₀ <;> by_cases h2 : l₂ = l₀
          · exact absurd (h1.trans h2.symm) hlt.ne
          · obtain rfl : i = u₁ := Option.some.inj (by simpa [asgn', h1] using h₁)
            exact lt_trans hij (hmono l₁ l₂ j u₂ hlt (h1 ▸ hl₀)
              (by simpa [asgn', Function.update_of_ne h2] using h₂))
          · obtain rfl : i = u₂ := Option.some.inj (by simpa [asgn', h2] using h₂)
            obtain ⟨u', hu', hu'i⟩ := hlt_l₀ l₁ (h2 ▸ hlt)
            have hu₁ : asgn l₁ = some u₁ := by simpa [asgn', Function.update_of_ne h1] using h₁
            exact Option.some.inj (hu₁.symm.trans hu') ▸ hu'i
          · exact hmono l₁ l₂ u₁ u₂ hlt (by simpa [asgn', Function.update_of_ne h1] using h₁)
              (by simpa [asgn', Function.update_of_ne h2] using h₂)
      obtain ⟨hchain, hfinal⟩ := identical_arrival_aux k asgn' R' j (by omega) hident' hjR'
      refine ⟨?_, ?_⟩
      · rw [List.toFinset_cons, hchain]; ext u
        simp only [R', Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
        refine ⟨?_, fun ⟨huR, hiu⟩ ↦ ?_⟩
        · rintro (rfl | ⟨rfl | ⟨_, huR⟩, hju⟩)
          · exact ⟨hjR, hij⟩
          · exact absurd hju (not_lt_of_gt hij)
          · exact ⟨huR, lt_trans hij hju⟩
        · by_cases huj : u = j
          · exact Or.inl huj
          · have hju := lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨huR, hiu⟩))
              (Ne.symm huj)
            exact Or.inr ⟨Or.inr ⟨huj, huR⟩, hju⟩
      · rwa [show insert j R' = insert i R by rw [Finset.insert_comm, Finset.insert_erase hjR]]
          at hfinal
    · have hEmpty : R.filter (i < ·) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hall_lt : ∀ u ∈ R, u < i := fun u huR ↦ by
        have hnot : u ∉ R.filter (i < ·) := by simp [hEmpty]
        rw [Finset.mem_filter] at hnot; push Not at hnot
        exact lt_of_le_of_ne (hnot huR) fun heq ↦ hi (heq ▸ huR)
      have hcard_lt : R.card < M := lt_of_le_of_lt
        ((Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_lt u hu⟩
          ).trans_eq (card_filter_lt_fin i)) i.isLt
      let l₀ : Fin M := ⟨R.card, hcard_lt⟩
      have hl₀_none : asgn l₀ = none := by
        cases h : asgn l₀ with
        | none => rfl
        | some u => exact absurd ((hdom l₀).mp ⟨u, h⟩) (lt_irrefl R.card)
      have hnext : nextPreferredShift (identicalPreferences M) asgn i = some l₀ := by
        rw [nextPreferredShift_eq_some_iff]
        refine ⟨by simp [IsShiftAvailable, hl₀_none], fun l' hlt ↦ ?_⟩
        simp only [identicalPreferences_symm_apply] at hlt
        obtain ⟨u, hu⟩ := (hdom l').mpr hlt
        exact (isShiftAvailable_iff_of_some hu).not.mpr
          (not_lt_of_gt (hall_lt u (hbij.1 l' u hu)))
      rw [computeBumpChain_def, applyEmployeeArrival_def, hnext]; dsimp only
      rw [hl₀_none]; dsimp only
      refine ⟨by simp [hEmpty], isPartialShiftBijection_update_none hbij hi hl₀_none,
        fun l ↦ ?_, fun l₁ l₂ u₁ u₂ hlt h₁ h₂ ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        by_cases hll : l = l₀
        · subst hll; simp [l₀]
        · have : l.val ≠ R.card := fun heq ↦ hll (Fin.ext heq)
          simp only [Function.update_of_ne hll, hdom l]; omega
      · have hl₂_lt : l₂.val < R.card + 1 := by
          by_cases h2 : l₂ = l₀
          · subst h2; exact Nat.lt_succ_self R.card
          · exact Nat.lt_succ_of_lt
              ((hdom l₂).mp ⟨u₂, by simpa [Function.update_of_ne h2] using h₂⟩)
        have h1 : l₁ ≠ l₀ := fun heq ↦ by
          have : l₀.val < l₂.val := heq ▸ hlt; change R.card < l₂.val at this; omega
        have hu₁ : asgn l₁ = some u₁ := by simpa [Function.update_of_ne h1] using h₁
        by_cases h2 : l₂ = l₀
        · obtain rfl : i = u₂ := Option.some.inj (by simpa [h2] using h₂)
          exact hall_lt u₁ (hbij.1 l₁ u₁ hu₁)
        · exact hmono l₁ l₂ u₁ u₂ hlt hu₁ (by simpa [Function.update_of_ne h2] using h₂)

/-- Strict chronological processing order on employees under schedule `s`: employee `i` is
processed before `j` if `i` responds strictly earlier, or simultaneously with higher seniority
(`i < j`). -/
def RespondsBefore (I : NTPInstance) (s : Fin I.M → ℕ) (i j : Fin I.M) : Prop :=
  responseTime I s i < responseTime I s j ∨
    (responseTime I s i = responseTime I s j ∧ i < j)

/-- Definitional expansion of `RespondsBefore`. -/
@[simp, grind =]
theorem respondsBefore_iff (I : NTPInstance) (s : Fin I.M → ℕ) (i j : Fin I.M) :
    RespondsBefore I s i j ↔
      responseTime I s i < responseTime I s j ∨
        (responseTime I s i = responseTime I s j ∧ i < j) := by rfl

alias respondsBefore_def := respondsBefore_iff

/-- Decidability of `RespondsBefore`. -/
instance instDecidableRespondsBefore (I : NTPInstance) (s : Fin I.M → ℕ) (i j : Fin I.M) :
    Decidable (RespondsBefore I s i j) :=
  decidable_of_iff
    (responseTime I s i < responseTime I s j ∨ (responseTime I s i = responseTime I s j ∧ i < j))
    (respondsBefore_iff I s i j).symm

private theorem respondsBefore_irrefl (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) :
    ¬ RespondsBefore I s i i := by simp [RespondsBefore]

private theorem respondsBefore_trans (I : NTPInstance) (s : Fin I.M → ℕ) {i j k : Fin I.M}
    (hij : RespondsBefore I s i j) (hjk : RespondsBefore I s j k) :
    RespondsBefore I s i k := by
  simp only [respondsBefore_iff, Fin.lt_def] at hij hjk ⊢; omega

private theorem respondsBefore_asymm (I : NTPInstance) (s : Fin I.M → ℕ) {i j : Fin I.M}
    (hij : RespondsBefore I s i j) : ¬ RespondsBefore I s j i :=
  fun hji ↦ respondsBefore_irrefl I s i (respondsBefore_trans I s hij hji)

private def RespondsBeforeOrEq (I : NTPInstance) (s : Fin I.M → ℕ) (i j : Fin I.M) : Prop :=
  RespondsBefore I s i j ∨ i = j

private instance instDecidableRespondsBeforeOrEq (I : NTPInstance) (s : Fin I.M → ℕ)
    (i j : Fin I.M) : Decidable (RespondsBeforeOrEq I s i j) :=
  decidable_of_iff (RespondsBefore I s i j ∨ i = j) Iff.rfl

private instance instIsTransRespondsBeforeOrEq (I : NTPInstance) (s : Fin I.M → ℕ) :
    IsTrans (Fin I.M) (RespondsBeforeOrEq I s) where
  trans _ _ _ hij hjk := hij.elim
    (fun h1 ↦ hjk.elim (fun h2 ↦ Or.inl (respondsBefore_trans I s h1 h2)) fun h2 ↦ h2 ▸ Or.inl h1)
    fun h1 ↦ h1 ▸ hjk

private instance instAntisymmRespondsBeforeOrEq (I : NTPInstance) (s : Fin I.M → ℕ) :
    Std.Antisymm (RespondsBeforeOrEq I s) where
  antisymm _ _ hij hji := hij.elim
    (fun h1 ↦ hji.elim (fun h2 ↦ absurd h2 (respondsBefore_asymm I s h1)) Eq.symm) id

private instance instTotalRespondsBeforeOrEq (I : NTPInstance) (s : Fin I.M → ℕ) :
    Std.Total (RespondsBeforeOrEq I s) where
  total i j := by
    rcases lt_trichotomy (responseTime I s i) (responseTime I s j) with hlt | heq | hgt
    · exact Or.inl (Or.inl (Or.inl hlt))
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inl (Or.inl (Or.inr ⟨heq, hij⟩))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr ⟨heq.symm, hji⟩))
    · exact Or.inr (Or.inl (Or.inl hgt))

/-- Chronological arrival order of all employees under schedule `s`, breaking simultaneous
responses in seniority order. -/
def chronologicalOrder (I : NTPInstance) (s : Fin I.M → ℕ) : List (Fin I.M) :=
  (Finset.univ : Finset (Fin I.M)).sort (RespondsBeforeOrEq I s)

/-- `chronologicalOrder I s` contains no duplicate employees. -/
theorem chronologicalOrder_nodup (I : NTPInstance) (s : Fin I.M → ℕ) :
    (chronologicalOrder I s).Nodup := by exact Finset.sort_nodup _ _

/-- Every employee appears in `chronologicalOrder I s`. -/
@[simp]
theorem mem_chronologicalOrder (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) :
    i ∈ chronologicalOrder I s := by
  rw [chronologicalOrder, Finset.mem_sort]; exact Finset.mem_univ i

/-- `chronologicalOrder I s` is strictly sorted by `RespondsBefore I s`. -/
theorem chronologicalOrder_pairwise_respondsBefore (I : NTPInstance) (s : Fin I.M → ℕ) :
    List.Pairwise (RespondsBefore I s) (chronologicalOrder I s) := by
  suffices ∀ L : List (Fin I.M),
      List.Pairwise (RespondsBeforeOrEq I s) L → L.Nodup → List.Pairwise (RespondsBefore I s) L from
    this _ (Finset.pairwise_sort _ _) (chronologicalOrder_nodup I s)
  intro L hsort hnodup
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    rw [List.pairwise_cons] at hsort ⊢; rw [List.nodup_cons] at hnodup
    exact ⟨fun b hb ↦ (hsort.1 b hb).resolve_right fun h ↦ hnodup.1 (h ▸ hb), ih hsort.2 hnodup.2⟩

private theorem pairwise_filter_split {α : Type*} {R : α → α → Prop} [DecidableRel R]
    (hirr : ∀ x, ¬ R x x) (hasym : ∀ {x y}, R x y → ¬ R y x) :
    ∀ {L : List α} {i : α}, List.Pairwise R L → i ∈ L →
      L = L.filter (fun j ↦ decide (R j i)) ++ i :: L.filter (fun j ↦ decide (R i j))
  | [], _, _, hi => absurd hi List.not_mem_nil
  | a :: tl, i, hpair, hi => by
    rw [List.pairwise_cons] at hpair
    by_cases hia : i = a
    · subst hia
      have h1 : tl.filter (fun j ↦ decide (R j i)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [hasym (hpair.1 b hb)]
      have h2 : tl.filter (fun j ↦ decide (R i j)) = tl :=
        List.filter_eq_self.mpr fun b hb ↦ decide_eq_true (hpair.1 b hb)
      simp [hirr i, h1, h2]
    · have hitl : i ∈ tl := (List.mem_cons.mp hi).resolve_left hia
      have hai : R a i := hpair.1 i hitl
      have heq := pairwise_filter_split hirr hasym hpair.2 hitl
      simp [hai, hasym hai, ← heq]

/-- `chronologicalOrder I s` splits around any employee `i` into those who respond before `i`, `i`
itself, and those after `i`. -/
theorem chronologicalOrder_eq_append (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) :
    chronologicalOrder I s =
      (chronologicalOrder I s).filter (fun j ↦ decide (RespondsBefore I s j i)) ++
        i :: (chronologicalOrder I s).filter (fun j ↦ decide (RespondsBefore I s i j)) := by
  exact pairwise_filter_split (respondsBefore_irrefl I s) (respondsBefore_asymm I s)
    (chronologicalOrder_pairwise_respondsBefore I s) (mem_chronologicalOrder I s i)

/-- Shift assignment right before employee `i` is processed in the chronological simulation. -/
def assignmentBefore (I : NTPInstance) (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ)
    (i : Fin I.M) : ShiftAssignment I.M :=
  ((chronologicalOrder I s).filter fun j ↦ decide (RespondsBefore I s j i)).foldl
    (applyEmployeeArrival prefs) (emptyAssignment I.M)

/-- Definitional expansion of `assignmentBefore`. -/
theorem assignmentBefore_def (I : NTPInstance) (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ)
    (i : Fin I.M) :
    assignmentBefore I prefs s i =
      ((chronologicalOrder I s).filter fun j ↦ decide (RespondsBefore I s j i)).foldl
        (applyEmployeeArrival prefs) (emptyAssignment I.M) := by rfl

/-- Final shift assignment after all employees in `chronologicalOrder I s` have responded. -/
def finalScheduleAssignment (I : NTPInstance) (prefs : PreferenceProfile I.M)
    (s : Fin I.M → ℕ) : ShiftAssignment I.M :=
  (chronologicalOrder I s).foldl (applyEmployeeArrival prefs) (emptyAssignment I.M)

/-- Definitional expansion of `finalScheduleAssignment`. -/
theorem finalScheduleAssignment_def (I : NTPInstance) (prefs : PreferenceProfile I.M)
    (s : Fin I.M → ℕ) :
    finalScheduleAssignment I prefs s =
      (chronologicalOrder I s).foldl (applyEmployeeArrival prefs) (emptyAssignment I.M) := by rfl

/-- Folding `applyEmployeeArrival` over the full `chronologicalOrder` factors through
`assignmentBefore I prefs s i` at employee `i`'s arrival. -/
theorem finalScheduleAssignment_eq_foldl_from_arrival (I : NTPInstance)
    (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ) (i : Fin I.M) :
    finalScheduleAssignment I prefs s =
      ((chronologicalOrder I s).filter fun j ↦ decide (RespondsBefore I s i j)).foldl
        (applyEmployeeArrival prefs)
        (applyEmployeeArrival prefs (assignmentBefore I prefs s i) i) := by
  conv_lhs => rw [finalScheduleAssignment_def, chronologicalOrder_eq_append I s i]
  rw [List.foldl_append, List.foldl_cons, ← assignmentBefore_def]

private theorem foldl_step_invariant {M : ℕ} {P : ShiftAssignment M → Finset (Fin M) → Prop}
    (step : ShiftAssignment M → Fin M → ShiftAssignment M)
    (hstep : ∀ {asgn R i}, P asgn R → i ∉ R → P (step asgn i) (insert i R)) :
    ∀ (L : List (Fin M)) (asgn : ShiftAssignment M) (R : Finset (Fin M)),
      L.Nodup → (∀ u ∈ L, u ∉ R) → P asgn R → P (L.foldl step asgn) (R ∪ L.toFinset)
  | [], asgn, R, _, _, hP => by simpa using hP
  | a :: tl, asgn, R, hnodup, hdisj, hP => by
    rw [List.nodup_cons] at hnodup
    have hrec := foldl_step_invariant step hstep tl (step asgn a) (insert a R) hnodup.2
      (fun u hu hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hnodup.1 (h ▸ hu))
        (hdisj u (List.mem_cons_of_mem a hu)))
      (hstep hP (hdisj a (List.mem_cons_self ..)))
    have heq : insert a R ∪ tl.toFinset = R ∪ (a :: tl).toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    rwa [heq] at hrec

private theorem toFinset_filter_chronologicalOrder (I : NTPInstance) (s : Fin I.M → ℕ)
    (i : Fin I.M) :
    ((chronologicalOrder I s).filter fun j ↦ decide (RespondsBefore I s j i)).toFinset =
      Finset.univ.filter fun j ↦ RespondsBefore I s j i := by
  ext j; simp [mem_chronologicalOrder]

/-- `assignmentBefore I prefs s i` is a partial shift bijection onto the set of employees who
respond before `i`. -/
theorem isPartialShiftBijection_assignmentBefore (I : NTPInstance)
    (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ) (i : Fin I.M) :
    IsPartialShiftBijection (assignmentBefore I prefs s i)
      (Finset.univ.filter fun j ↦ RespondsBefore I s j i) := by
  have h := foldl_step_invariant (applyEmployeeArrival prefs)
    (isPartialShiftBijection_applyEmployeeArrival prefs)
    ((chronologicalOrder I s).filter fun j ↦ decide (RespondsBefore I s j i))
    (emptyAssignment I.M) ∅ ((chronologicalOrder_nodup I s).filter _) (by simp)
    (isPartialShiftBijection_emptyAssignment I.M)
  rwa [Finset.empty_union, toFinset_filter_chronologicalOrder] at h

/-- `finalScheduleAssignment I prefs s` bijectively assigns all `I.M` shifts to all employees. -/
theorem isPartialShiftBijection_finalScheduleAssignment (I : NTPInstance)
    (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ) :
    IsPartialShiftBijection (finalScheduleAssignment I prefs s) Finset.univ := by
  have h := foldl_step_invariant (applyEmployeeArrival prefs)
    (isPartialShiftBijection_applyEmployeeArrival prefs) (chronologicalOrder I s)
    (emptyAssignment I.M) ∅ (chronologicalOrder_nodup I s) (by simp)
    (isPartialShiftBijection_emptyAssignment I.M)
  have hfin : (chronologicalOrder I s).toFinset = Finset.univ := by ext; simp
  rwa [Finset.empty_union, hfin] at h

/-- Realized bump chain induced by employee `i`'s arrival during the chronological simulation of
schedule `s` under `prefs`. -/
def realizedBumpChain (I : NTPInstance) (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ)
    (i : Fin I.M) : List (Fin I.M) :=
  computeBumpChain prefs (assignmentBefore I prefs s i) i

/-- Definitional expansion of `realizedBumpChain`. -/
theorem realizedBumpChain_def (I : NTPInstance) (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ)
    (i : Fin I.M) :
    realizedBumpChain I prefs s i = computeBumpChain prefs (assignmentBefore I prefs s i) i := by
  rfl

/-- Number of realized bumps induced by employee `i` under schedule `s` and preferences `prefs`. -/
def realizedBumpsBy (I : NTPInstance) (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ)
    (i : Fin I.M) : ℕ :=
  (realizedBumpChain I prefs s i).length

/-- Definitional expansion of `realizedBumpsBy`. -/
@[grind =] theorem realizedBumpsBy_apply (I : NTPInstance) (prefs : PreferenceProfile I.M)
    (s : Fin I.M → ℕ) (i : Fin I.M) :
    realizedBumpsBy I prefs s i = (realizedBumpChain I prefs s i).length := by rfl
alias realizedBumpsBy_def := realizedBumpsBy_apply

/-- Total realized bumps summed across all employees under schedule `s` and preferences `prefs`. -/
def totalRealizedBumps (I : NTPInstance) (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ) : ℕ :=
  ∑ i : Fin I.M, realizedBumpsBy I prefs s i

/-- Definitional expansion of `totalRealizedBumps`. -/
@[grind =] theorem totalRealizedBumps_apply (I : NTPInstance) (prefs : PreferenceProfile I.M)
    (s : Fin I.M → ℕ) :
    totalRealizedBumps I prefs s = ∑ i : Fin I.M, realizedBumpsBy I prefs s i := by rfl
alias totalRealizedBumps_def := totalRealizedBumps_apply

private theorem filter_respondsBefore_inter_gt_eq_potentialBumpSet (I : NTPInstance)
    (s : Fin I.M → ℕ) (i : Fin I.M) :
    (Finset.univ.filter fun j ↦ RespondsBefore I s j i).filter (i < ·) =
      potentialBumpSet I s i := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, respondsBefore_iff,
    mem_potentialBumpSet, Fin.lt_def]; omega

/-- Every employee bumped in `realizedBumpChain I prefs s i` belongs to `potentialBumpSet I s i`. -/
theorem mem_realizedBumpChain_mem_potentialBumpSet (I : NTPInstance)
    (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ) {i j : Fin I.M}
    (hj : j ∈ realizedBumpChain I prefs s i) : j ∈ potentialBumpSet I s i := by
  have hi : i ∉ (Finset.univ.filter fun u ↦ RespondsBefore I s u i) := by simp
  obtain ⟨hij, hjR⟩ := mem_computeBumpChain_lt_and_mem prefs
    (isPartialShiftBijection_assignmentBefore I prefs s i) hi j hj
  rw [← filter_respondsBefore_inter_gt_eq_potentialBumpSet]
  exact Finset.mem_filter.mpr ⟨hjR, hij⟩

/-- `realizedBumpChain I prefs s i` has no duplicate employees. -/
theorem realizedBumpChain_nodup (I : NTPInstance) (prefs : PreferenceProfile I.M)
    (s : Fin I.M → ℕ) (i : Fin I.M) : (realizedBumpChain I prefs s i).Nodup :=
  computeBumpChain_nodup prefs (isPartialShiftBijection_assignmentBefore I prefs s i) (by simp)

/-- Realized bumps per employee under any preference profile are at most potential bumps. -/
theorem realizedBumpsBy_le_potentialBumpsBy (I : NTPInstance) (prefs : PreferenceProfile I.M)
    (s : Fin I.M → ℕ) (i : Fin I.M) : realizedBumpsBy I prefs s i ≤ potentialBumpsBy I s i := by
  rw [realizedBumpsBy_apply, potentialBumpsBy_apply,
    ← List.toFinset_card_of_nodup (realizedBumpChain_nodup I prefs s i)]
  exact Finset.card_le_card fun j hj ↦
    mem_realizedBumpChain_mem_potentialBumpSet I prefs s (List.mem_toFinset.mp hj)

/-- Total realized bumps under any preference profile are at most total potential bumps. -/
theorem totalRealizedBumps_le_totalPotentialBumps (I : NTPInstance)
    (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ) :
    totalRealizedBumps I prefs s ≤ totalPotentialBumps I s := by
  rw [totalRealizedBumps_apply, totalPotentialBumps_apply]
  exact Finset.sum_le_sum fun i _ ↦ realizedBumpsBy_le_potentialBumpsBy I prefs s i

/-- Under identical preferences, the set of employees in `realizedBumpChain` equals
`potentialBumpSet I s i`. -/
@[simp] theorem toFinset_realizedBumpChain_identicalPreferences (I : NTPInstance)
    (s : Fin I.M → ℕ) (i : Fin I.M) :
    (realizedBumpChain I (identicalPreferences I.M) s i).toFinset = potentialBumpSet I s i := by
  have hident : IsIdenticalAssignment
      (assignmentBefore I (identicalPreferences I.M) s i)
      (Finset.univ.filter fun j ↦ RespondsBefore I s j i) := by
    have h := foldl_step_invariant (applyEmployeeArrival (identicalPreferences I.M))
      (fun {asgn R a} hI ha ↦ (identical_arrival_aux (I.M - a.val) asgn R a le_rfl hI ha).2)
      ((chronologicalOrder I s).filter fun j ↦ decide (RespondsBefore I s j i))
      (emptyAssignment I.M) ∅ ((chronologicalOrder_nodup I s).filter _) (by simp)
      (isIdenticalAssignment_emptyAssignment I.M)
    rwa [Finset.empty_union, toFinset_filter_chronologicalOrder] at h
  have hchain := (identical_arrival_aux (I.M - i.val)
    (assignmentBefore I (identicalPreferences I.M) s i)
    (Finset.univ.filter fun j ↦ RespondsBefore I s j i) i le_rfl hident (by simp)).1
  rw [realizedBumpChain_def, hchain, filter_respondsBefore_inter_gt_eq_potentialBumpSet]

/-- Under identical preferences, employee `i` induces `potentialBumpsBy I s i` realized bumps. -/
@[simp, grind =]
theorem realizedBumpsBy_identicalPreferences (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) :
    realizedBumpsBy I (identicalPreferences I.M) s i = potentialBumpsBy I s i := by
  rw [realizedBumpsBy_apply, potentialBumpsBy_apply,
    ← List.toFinset_card_of_nodup (realizedBumpChain_nodup I (identicalPreferences I.M) s i),
    toFinset_realizedBumpChain_identicalPreferences]

/-- Under identical preferences, total realized bumps equal total potential bumps. -/
@[simp, grind =]
theorem totalRealizedBumps_identicalPreferences (I : NTPInstance) (s : Fin I.M → ℕ) :
    totalRealizedBumps I (identicalPreferences I.M) s = totalPotentialBumps I s := by
  simp only [totalRealizedBumps_apply, totalPotentialBumps_apply,
    realizedBumpsBy_identicalPreferences, potentialBumpsBy_apply]

/-- A schedule `s` is optimal for realized bumps under `prefs` if it is feasible and minimizes
`totalRealizedBumps I prefs` over all feasible schedules. -/
def IsOptimalRealizedSchedule (I : NTPInstance) (prefs : PreferenceProfile I.M)
    (s : Fin I.M → ℕ) : Prop :=
  IsFeasibleSchedule I s ∧
    ∀ s', IsFeasibleSchedule I s' → totalRealizedBumps I prefs s ≤ totalRealizedBumps I prefs s'

/-- Definitional expansion of `IsOptimalRealizedSchedule`. -/
@[simp, grind =] theorem isOptimalRealizedSchedule_iff (I : NTPInstance)
    (prefs : PreferenceProfile I.M) (s : Fin I.M → ℕ) :
    IsOptimalRealizedSchedule I prefs s ↔
      IsFeasibleSchedule I s ∧
        ∀ s', IsFeasibleSchedule I s' →
          totalRealizedBumps I prefs s ≤ totalRealizedBumps I prefs s' := by rfl
alias isOptimalRealizedSchedule_def := isOptimalRealizedSchedule_iff

/-- Minimum total realized bumps under `prefs` achievable over all feasible schedules of `I`. -/
noncomputable def minRealizedBumps (I : NTPInstance) (prefs : PreferenceProfile I.M) : ℕ :=
  sInf (totalRealizedBumps I prefs '' {s | IsFeasibleSchedule I s})

/-- Definitional expansion of `minRealizedBumps`. -/
theorem minRealizedBumps_def (I : NTPInstance) (prefs : PreferenceProfile I.M) :
    minRealizedBumps I prefs =
      sInf (totalRealizedBumps I prefs '' {s | IsFeasibleSchedule I s}) := by rfl

/-- Every feasible schedule has total realized bumps at least `minRealizedBumps I prefs`. -/
theorem minRealizedBumps_le_of_feasible (I : NTPInstance) (prefs : PreferenceProfile I.M)
    {s : Fin I.M → ℕ} (hs : IsFeasibleSchedule I s) :
    minRealizedBumps I prefs ≤ totalRealizedBumps I prefs s := by
  exact Nat.sInf_le ⟨s, hs, rfl⟩

/-- Whenever `I` has response delays within the horizon, an optimal realized-bump schedule exists
for every preference profile `prefs`. -/
theorem exists_isOptimalRealizedSchedule (I : NTPInstance) (prefs : PreferenceProfile I.M)
    (hr : ∀ i : Fin I.M, I.r i ≤ I.H) : ∃ s, IsOptimalRealizedSchedule I prefs s := by
  obtain ⟨s₀, hs₀⟩ := (exists_isFeasibleSchedule_iff I).mpr hr
  have hmem : minRealizedBumps I prefs ∈
      totalRealizedBumps I prefs '' {s | IsFeasibleSchedule I s} :=
    Nat.sInf_mem ⟨totalRealizedBumps I prefs s₀, s₀, hs₀, rfl⟩
  rcases hmem with ⟨s, hs, hval⟩
  exact ⟨s, hs, fun _ hs' ↦ hval ▸ minRealizedBumps_le_of_feasible I prefs hs'⟩

/-- When `I` admits a feasible schedule, minimum realized bumps under any preference profile are at
most `minPotentialBumps I`. -/
theorem minRealizedBumps_le_minPotentialBumps (I : NTPInstance) (prefs : PreferenceProfile I.M)
    (hfeas : ∃ s, IsFeasibleSchedule I s) :
    minRealizedBumps I prefs ≤ minPotentialBumps I := by
  rcases hfeas with ⟨s₀, hs₀⟩
  have hmem : minPotentialBumps I ∈ totalPotentialBumps I '' {s | IsFeasibleSchedule I s} :=
    Nat.sInf_mem ⟨totalPotentialBumps I s₀, s₀, hs₀, rfl⟩
  rcases hmem with ⟨sOpt, hsOpt, hval⟩
  rw [← hval]
  exact (minRealizedBumps_le_of_feasible I prefs hsOpt).trans
    (totalRealizedBumps_le_totalPotentialBumps I prefs sOpt)

/-- Minimum realized bumps under identical preferences equal `minPotentialBumps I`. -/
@[simp, grind =] theorem minRealizedBumps_identicalPreferences_eq (I : NTPInstance) :
    minRealizedBumps I (identicalPreferences I.M) = minPotentialBumps I := by
  rw [minRealizedBumps_def, minPotentialBumps_def]; congr 1; ext b; simp

/-- Optimal realized bumps under any preference profile `prefs` are bounded above by optimal
potential bumps, which coincide with optimal realized bumps under identical preferences. -/
theorem optimalRealizedBumps_le_potential_eq_identical (I : NTPInstance)
    (prefs : PreferenceProfile I.M) {sX sP sI : Fin I.M → ℕ}
    (hsX : IsOptimalRealizedSchedule I prefs sX)
    (hsP : IsOptimalPotentialSchedule I sP)
    (hsI : IsOptimalRealizedSchedule I (identicalPreferences I.M) sI) :
    totalRealizedBumps I prefs sX ≤ totalPotentialBumps I sP ∧
      totalPotentialBumps I sP = totalRealizedBumps I (identicalPreferences I.M) sI := by
  refine ⟨(hsX.2 sP hsP.1).trans (totalRealizedBumps_le_totalPotentialBumps I prefs sP),
    le_antisymm ?_ ?_⟩
  · rw [totalRealizedBumps_identicalPreferences I sI]; exact hsP.2 sI hsI.1
  · have hle := hsI.2 sP hsP.1; rwa [totalRealizedBumps_identicalPreferences I sP] at hle

/-- Minimizing total realized bumps under identical preferences is equivalent to minimizing total
potential bumps. -/
@[grind =] theorem isOptimalRealizedSchedule_identicalPreferences_iff (I : NTPInstance)
    (s : Fin I.M → ℕ) :
    IsOptimalRealizedSchedule I (identicalPreferences I.M) s ↔
      IsOptimalPotentialSchedule I s := by
  simp [IsOptimalRealizedSchedule, IsOptimalPotentialSchedule]

/-! ### 3. Mixed-Integer Linear Programming Model and Discrete–Continuous Equivalence -/

/-- A feasible solution to the big-M mixed-integer linear program `MIP_NTP` with real notification
and response times `s, e : Fin I.M → ℝ` and binary bump indicators `y : Fin I.M → Fin I.M → ℕ`. -/
@[ext]
structure MIPNTPSolution (I : NTPInstance) where
  /-- Notification time `s_i` sent to employee `i`. -/
  s : Fin I.M → ℝ
  /-- Response time `e_i` of employee `i`. -/
  e : Fin I.M → ℝ
  /-- Binary indicator `y_{ij}` for whether senior employee `i` potentially bumps `j`. -/
  y : Fin I.M → Fin I.M → ℕ
  /-- Employees are notified in seniority order. -/
  seniority : ∀ i j : Fin I.M, i < j → s i ≤ s j
  /-- Every employee responds within the planning horizon `I.H`. -/
  horizon : ∀ i : Fin I.M, e i ≤ (I.H : ℝ)
  /-- Response times equal notification times plus response delays. -/
  response_eq : ∀ i : Fin I.M, e i = s i + (I.r i : ℝ)
  /-- Big-M constraint counting potential bumps whenever `i < j` and `I.r j < I.r i`. -/
  bigM_bump : ∀ i j : Fin I.M, i < j → I.r j < I.r i →
    e i - e j ≤ ((I.r i : ℝ) - (I.r j : ℝ)) * (y i j : ℝ)
  /-- Binary domain constraint on `y i j` for `i < j`. -/
  y_binary : ∀ i j : Fin I.M, i < j → y i j = 0 ∨ y i j = 1
  /-- Nonnegativity of notification and response times. -/
  nonneg : ∀ i : Fin I.M, 0 ≤ s i ∧ 0 ≤ e i

/-- Objective value `∑_{i} ∑_{j : i < j} y_{ij}` of a feasible `MIPNTPSolution`. -/
def mipNTPObjective (I : NTPInstance) (sol : MIPNTPSolution I) : ℕ :=
  ∑ i : Fin I.M, ∑ j ∈ Finset.univ.filter (i < ·), sol.y i j

/-- Definitional expansion of `mipNTPObjective`. -/
@[grind =] theorem mipNTPObjective_apply (I : NTPInstance) (sol : MIPNTPSolution I) :
    mipNTPObjective I sol = ∑ i : Fin I.M, ∑ j ∈ Finset.univ.filter (i < ·), sol.y i j := by rfl
alias mipNTPObjective_def := mipNTPObjective_apply

/-- Canonical `MIPNTPSolution` induced by a discrete feasible schedule `s`. -/
def MIPNTPSolution.ofSchedule {I : NTPInstance} (s : Fin I.M → ℕ)
    (hs : IsFeasibleSchedule I s) : MIPNTPSolution I where
  s i := (s i : ℝ)
  e i := (responseTime I s i : ℝ)
  y i j := if j ∈ potentialBumpSet I s i then 1 else 0
  seniority i j hij := by exact_mod_cast hs.1 (le_of_lt hij)
  horizon i := by exact_mod_cast hs.2 i
  response_eq i := by simp [responseTime_apply]
  bigM_bump i j hij hr := by
    have hsij : (s i : ℝ) ≤ (s j : ℝ) := by exact_mod_cast hs.1 (le_of_lt hij)
    split_ifs with hmem
    · simp only [responseTime_apply, Nat.cast_add, Nat.cast_one, mul_one]; linarith
    · rw [mem_potentialBumpSet] at hmem; push Not at hmem
      have hle : (responseTime I s i : ℝ) ≤ (responseTime I s j : ℝ) := by
        exact_mod_cast hmem hij
      simp only [Nat.cast_zero, mul_zero]; linarith
  y_binary _ _ _ := by split_ifs <;> simp
  nonneg _ := ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

/-- Notification times of `MIPNTPSolution.ofSchedule`. -/
@[simp, grind =] theorem MIPNTPSolution.ofSchedule_s {I : NTPInstance} (s : Fin I.M → ℕ)
    (hs : IsFeasibleSchedule I s) (i : Fin I.M) :
    (MIPNTPSolution.ofSchedule s hs).s i = (s i : ℝ) := by rfl

/-- Response times of `MIPNTPSolution.ofSchedule`. -/
@[simp, grind =] theorem MIPNTPSolution.ofSchedule_e {I : NTPInstance} (s : Fin I.M → ℕ)
    (hs : IsFeasibleSchedule I s) (i : Fin I.M) :
    (MIPNTPSolution.ofSchedule s hs).e i = (responseTime I s i : ℝ) := by rfl

/-- Bump indicators of `MIPNTPSolution.ofSchedule`. -/
@[simp, grind =] theorem MIPNTPSolution.ofSchedule_y {I : NTPInstance} (s : Fin I.M → ℕ)
    (hs : IsFeasibleSchedule I s) (i j : Fin I.M) :
    (MIPNTPSolution.ofSchedule s hs).y i j = if j ∈ potentialBumpSet I s i then 1 else 0 := by rfl

/-- The MIP objective of `MIPNTPSolution.ofSchedule s hs` equals `totalPotentialBumps I s`. -/
@[simp, grind =] theorem mipNTPObjective_ofSchedule {I : NTPInstance} (s : Fin I.M → ℕ)
    (hs : IsFeasibleSchedule I s) :
    mipNTPObjective I (MIPNTPSolution.ofSchedule s hs) = totalPotentialBumps I s := by
  rw [mipNTPObjective_apply, totalPotentialBumps_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [MIPNTPSolution.ofSchedule_y, potentialBumpsBy_apply, Finset.sum_ite, Finset.sum_const,
    smul_eq_mul, mul_one, mul_zero, add_zero]
  congr 1; ext j; simp [mem_potentialBumpSet]

/-- Earliest-start integer schedule extracted recursively from any real `MIPNTPSolution I`. -/
def MIPNTPSolution.toSchedule {I : NTPInstance} (sol : MIPNTPSolution I) (j : Fin I.M) : ℕ :=
  max (if h : 0 < j.val then sol.toSchedule ⟨j.val - 1, by omega⟩ else 0)
    (((Finset.univ.filter fun i : Fin I.M ↦ i < j ∧ sol.y i j = 0 ∧ I.r j < I.r i).attach).sup
      fun ⟨i, _hi⟩ ↦ sol.toSchedule i + I.r i - I.r j)
termination_by j.val
decreasing_by
  · omega
  · exact (Finset.mem_filter.mp _hi).2.1

/-- Employee `0` is notified at time `0` in `MIPNTPSolution.toSchedule`. -/
theorem MIPNTPSolution.toSchedule_zero {I : NTPInstance} (sol : MIPNTPSolution I) (hM : 0 < I.M) :
    sol.toSchedule ⟨0, hM⟩ = 0 := by
  conv_lhs => unfold MIPNTPSolution.toSchedule
  simp only [lt_self_iff_false, ↓reduceDIte]
  exact max_eq_left (Finset.sup_le fun ⟨a, ha⟩ _ ↦
    absurd (Finset.mem_filter.mp ha).2.1 (Nat.not_lt_zero _))

private theorem cast_finset_sup_le {α : Type*} (S : Finset α) (f : α → ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hf : ∀ a ∈ S, (f a : ℝ) ≤ x) : ((S.sup f : ℕ) : ℝ) ≤ x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hx0
  | insert a S _ ih =>
    rw [Finset.sup_insert]
    have ha := hf a (Finset.mem_insert_self a S)
    have hS := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rcases le_total (f a) (S.sup f) with h | h
    · rwa [sup_eq_right.mpr h]
    · rwa [sup_eq_left.mpr h]

private theorem toSchedule_le_real {I : NTPInstance} (sol : MIPNTPSolution I) :
    ∀ (k : ℕ) (j : Fin I.M), j.val ≤ k → (sol.toSchedule j : ℝ) ≤ sol.s j
  | 0, j, hk => by
    have hj0 : j.val = 0 := by omega
    have hjeq : j = ⟨0, lt_of_eq_of_lt hj0.symm j.isLt⟩ := Fin.ext hj0
    rw [hjeq, sol.toSchedule_zero]; simpa using (sol.nonneg _).1
  | k + 1, j, hk => by
    by_cases hj : j.val ≤ k
    · exact toSchedule_le_real sol k j hj
    · have hpos : 0 < j.val := by omega
      have h1 : ((if h : 0 < j.val then sol.toSchedule ⟨j.val - 1, by omega⟩ else 0 : ℕ) : ℝ) ≤
          sol.s j := by
        split_ifs
        exact (toSchedule_le_real sol k ⟨j.val - 1, by omega⟩ (by dsimp only; omega)).trans
          (sol.seniority ⟨j.val - 1, by omega⟩ j (by rw [Fin.lt_def]; dsimp only; omega))
      have h2 : ((((Finset.univ.filter fun i : Fin I.M ↦
            i < j ∧ sol.y i j = 0 ∧ I.r j < I.r i).attach).sup
            (fun ⟨i, _⟩ ↦ sol.toSchedule i + I.r i - I.r j) : ℕ) : ℝ) ≤ sol.s j := by
        refine cast_finset_sup_le _ _ (sol.nonneg j).1 fun ⟨i, hi⟩ _ ↦ ?_
        obtain ⟨hij, hy0, hr⟩ := (Finset.mem_filter.mp hi).2
        have hih : (sol.toSchedule i : ℝ) ≤ sol.s i :=
          toSchedule_le_real sol k i (by change i.val < j.val at hij; omega)
        have hbm := sol.bigM_bump i j hij hr
        rw [hy0, sol.response_eq i, sol.response_eq j, Nat.cast_zero, mul_zero] at hbm
        have hsub : I.r j ≤ sol.toSchedule i + I.r i := by omega
        rw [Nat.cast_sub hsub, Nat.cast_add]; linarith
      conv_lhs => unfold MIPNTPSolution.toSchedule
      rcases le_total (if h : 0 < j.val then sol.toSchedule ⟨j.val - 1, by omega⟩ else 0)
        (((Finset.univ.filter fun i : Fin I.M ↦ i < j ∧ sol.y i j = 0 ∧ I.r j < I.r i).attach).sup
          fun ⟨i, _⟩ ↦ sol.toSchedule i + I.r i - I.r j) with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]

private theorem toSchedule_step_mono {I : NTPInstance} (sol : MIPNTPSolution I)
    (k : ℕ) (hk : k + 1 < I.M) :
    sol.toSchedule ⟨k, by omega⟩ ≤ sol.toSchedule ⟨k + 1, hk⟩ := by
  conv_rhs => unfold MIPNTPSolution.toSchedule
  refine le_trans ?_ (le_max_left _ _)
  split_ifs with hpos
  · exact le_rfl
  · exact absurd (Nat.succ_pos k) hpos

private theorem toSchedule_no_bump_of_y_zero {I : NTPInstance} (sol : MIPNTPSolution I)
    {i j : Fin I.M} (hij : i < j) (hy : sol.y i j = 0) (hr : I.r j < I.r i) :
    responseTime I sol.toSchedule i ≤ responseTime I sol.toSchedule j := by
  have hmem : i ∈ Finset.univ.filter fun u : Fin I.M ↦ u < j ∧ sol.y u j = 0 ∧ I.r j < I.r u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, hy, hr⟩
  have hsup : sol.toSchedule i + I.r i - I.r j ≤ sol.toSchedule j := by
    conv_rhs => unfold MIPNTPSolution.toSchedule
    exact (Finset.le_sup (f := fun ⟨u, _⟩ ↦ sol.toSchedule u + I.r u - I.r j)
      (Finset.mem_attach _ ⟨i, hmem⟩)).trans (le_max_right _ _)
  simp only [responseTime_apply]; omega

/-- The integer schedule `sol.toSchedule` extracted from any real `MIPNTPSolution I` is feasible. -/
theorem MIPNTPSolution.isFeasibleSchedule_toSchedule {I : NTPInstance} (sol : MIPNTPSolution I) :
    IsFeasibleSchedule I sol.toSchedule := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
    have haux : ∀ (m : ℕ) (hm : i.val + m < I.M),
        sol.toSchedule i ≤ sol.toSchedule ⟨i.val + m, hm⟩ := by
      intro m; induction m with
      | zero =>
        intro hm; exact le_of_eq (congrArg sol.toSchedule (Fin.ext (Nat.add_zero i.val).symm))
      | succ m ih => intro hm; exact (ih (by omega)).trans (toSchedule_step_mono sol (i.val + m) hm)
    have hjeq : j = ⟨i.val + d, hd ▸ j.isLt⟩ := Fin.ext hd
    exact hjeq ▸ haux d (hd ▸ j.isLt)
  · have hle : (sol.toSchedule i + I.r i : ℝ) ≤ (I.H : ℝ) := by
      have hs : (sol.toSchedule i : ℝ) ≤ sol.s i := toSchedule_le_real sol i.val i le_rfl
      have he := sol.horizon i; rw [sol.response_eq i] at he; linarith
    rw [responseTime_apply]; exact_mod_cast hle

/-- The integer schedule `sol.toSchedule` has total potential bumps at most `mipNTPObjective`. -/
theorem MIPNTPSolution.totalPotentialBumps_toSchedule_le {I : NTPInstance}
    (sol : MIPNTPSolution I) :
    totalPotentialBumps I sol.toSchedule ≤ mipNTPObjective I sol := by
  rw [totalPotentialBumps_apply, mipNTPObjective_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [potentialBumpsBy_apply, Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
    (Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_potentialBumpSet ..).mp hj).1⟩)
  obtain ⟨hij, hlt⟩ := (mem_potentialBumpSet I sol.toSchedule i j).mp hj
  have hr : I.r j < I.r i := by
    by_contra! hle
    exact notMem_potentialBumpSet_of_le I sol.isFeasibleSchedule_toSchedule.1 hij hle hj
  rcases sol.y_binary i j hij with hy0 | hy1
  · exact absurd (toSchedule_no_bump_of_y_zero sol hij hy0 hr) (not_le_of_gt hlt)
  · omega

/-- `MIPNTPSolution I` is nonempty if and only if `I` admits a discrete feasible schedule. -/
theorem nonempty_mipNTPSolution_iff (I : NTPInstance) :
    Nonempty (MIPNTPSolution I) ↔ ∃ s, IsFeasibleSchedule I s :=
  ⟨fun ⟨sol⟩ ↦ ⟨sol.toSchedule, sol.isFeasibleSchedule_toSchedule⟩,
    fun ⟨s, hs⟩ ↦ ⟨MIPNTPSolution.ofSchedule s hs⟩⟩

/-- Existential feasibility equivalence between `MIPNTPSolution I` and discrete schedules. -/
theorem exists_mipNTPSolution_iff (I : NTPInstance) :
    (∃ _ : MIPNTPSolution I, True) ↔ ∃ s, IsFeasibleSchedule I s := by
  simpa using nonempty_mipNTPSolution_iff I

/-- Minimum objective value of `MIP_NTP` over all real-valued feasible solutions. -/
noncomputable def minMIPNTPObjective (I : NTPInstance) : ℕ :=
  sInf (Set.range (mipNTPObjective I))

/-- Definitional expansion of `minMIPNTPObjective`. -/
theorem minMIPNTPObjective_def (I : NTPInstance) :
    minMIPNTPObjective I = sInf (Set.range (mipNTPObjective I)) := by rfl

/-- Every feasible `MIPNTPSolution` has objective at least `minMIPNTPObjective I`. -/
theorem minMIPNTPObjective_le (I : NTPInstance) (sol : MIPNTPSolution I) :
    minMIPNTPObjective I ≤ mipNTPObjective I sol := by
  exact Nat.sInf_le ⟨sol, rfl⟩

/-- Minimum `MIP_NTP` objective over continuous notification times equals `minPotentialBumps I`. -/
@[simp, grind =] theorem minMIPNTPObjective_eq_minPotentialBumps (I : NTPInstance) :
    minMIPNTPObjective I = minPotentialBumps I := by
  by_cases hfeas : ∃ s, IsFeasibleSchedule I s
  · rcases hfeas with ⟨s₀, hs₀⟩
    apply le_antisymm
    · have hmem : minPotentialBumps I ∈ totalPotentialBumps I '' {s | IsFeasibleSchedule I s} :=
        Nat.sInf_mem ⟨totalPotentialBumps I s₀, s₀, hs₀, rfl⟩
      rcases hmem with ⟨sOpt, hsOpt, hval⟩
      rw [← hval, ← mipNTPObjective_ofSchedule sOpt hsOpt]; exact minMIPNTPObjective_le I _
    · have hmem : minMIPNTPObjective I ∈ Set.range (mipNTPObjective I) :=
        Nat.sInf_mem ⟨mipNTPObjective I (MIPNTPSolution.ofSchedule s₀ hs₀), _, rfl⟩
      rcases hmem with ⟨solOpt, hval⟩
      rw [← hval]
      exact (minPotentialBumps_le_of_feasible I solOpt.isFeasibleSchedule_toSchedule).trans
        solOpt.totalPotentialBumps_toSchedule_le
  · have hemp1 : {s | IsFeasibleSchedule I s} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs ↦ hfeas ⟨s, hs⟩
    have hemp2 : Set.range (mipNTPObjective I) = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨sol, rfl⟩; exact hfeas ((nonempty_mipNTPSolution_iff I).mp ⟨sol⟩)
    rw [minMIPNTPObjective_def, minPotentialBumps_def, hemp1, hemp2, Set.image_empty]

end Papers.arxiv_2312_06139
