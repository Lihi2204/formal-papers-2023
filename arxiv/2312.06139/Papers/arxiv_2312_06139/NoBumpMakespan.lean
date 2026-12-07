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

public import Papers.arxiv_2312_06139.BumpModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Makespan, No-Bump Schedules, and Proposition 1

This module formalizes schedule makespans, no-bump schedules (NBS), the canonical minimum-makespan
NBS formula (Proposition 1), positive-delay shift invariance, and the illustrative instance from
Gawas, Legrain, and Rousseau, *Notification Timing for On-Demand Personnel Scheduling*
(arXiv:2312.06139), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06139.makespan`: schedule makespan `C(S) = max_i e_i`, together with
  feasibility and monotone-response-time characterizations.
* `Papers.arxiv_2312_06139.IsNoBumpSchedule`: no-bump schedules and optimality of any feasible
  NBS for both potential bumps and realized bumps under arbitrary preferences.
* `Papers.arxiv_2312_06139.canonicalNBS`, `Papers.arxiv_2312_06139.minNBSMakespan`,
  `minNBSMakespan_eq_sum_nat`, `minNBSMakespan_intCast_eq_sum_posPart`: canonical point-wise
  minimal NBS and closed-form minimum NBS makespan `C_0^*`.
* `Papers.arxiv_2312_06139.NTPInstance.shiftDelay`: uniform response-delay and horizon shift
  invariance for feasibility, potential bumps, optima, and `minNBSMakespan`.
* `Papers.arxiv_2312_06139.example1Instance`, `example1ScheduleA`, `example1ScheduleB`,
  `example1ScheduleC`, `figure1c_discrepancy`: verification of Example 1 and structural analysis
  of its optimal schedules.

## Source correspondence

* Makespan, no-bump schedules, and Proposition 1: `pdes.tex`, Section 2.5 and `appendix.tex`,
  Proof of Proposition 1.
* Illustrative example and Gantt charts: `pdes.tex`, Section 2.5, Example 1 and Figure 1.

## Formalization Notes

In `pdes.tex` (Section 2.5, Figure 1(c)), the schedule
`S_2^* = [0, 3, 3, 5, 5, 5]` for `M = 6`, `H = 10`, and `r = [4, 1, 5, 3, 2, 5]` is described in
the caption and text as achieving `B(S_2^*) = 1` potential bump (for `E_5`) and hence belonging
to the optimal schedule set `O_{NTP}(I)`. Under the resulting response times `[4, 4, 8, 8, 7, 10]`,
however, both `E_3` (`e_2 = 8`) and `E_4` (`e_3 = 8`) respond strictly after `E_5` (`e_4 = 7`),
giving `B(S_2^*) = 2` while the minimum feasible potential-bump count is `1` (attained by `S_1^*`
in Figure 1(b)). Moreover, every optimal schedule for this instance must have `E_1` potentially
bump `E_2` and cannot have any employee potentially bump `E_5`.
-/

public section

namespace Papers.arxiv_2312_06139

/-! ### 1. Makespan and Horizon Feasibility -/

/-- Makespan `C(S) = max_i (s_i + r_i)` of a notification schedule `s` on instance `I`.
For `I.M = 0`, `Finset.sup` returns `0`. -/
def makespan (I : NTPInstance) (s : Fin I.M → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin I.M)).sup (responseTime I s)

/-- Definitional expansion of `makespan`. -/
theorem makespan_def (I : NTPInstance) (s : Fin I.M → ℕ) :
    makespan I s = (Finset.univ : Finset (Fin I.M)).sup (responseTime I s) := by rfl

/-- When `0 < I.M`, `makespan I s` equals the nonempty supremum `Finset.sup'`. -/
theorem makespan_eq_sup' (I : NTPInstance) (s : Fin I.M → ℕ) (hM : 0 < I.M) :
    makespan I s =
      (Finset.univ : Finset (Fin I.M)).sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (responseTime I s) := by
  rw [makespan_def]
  exact le_antisymm
    (Finset.sup_le fun i _ ↦ Finset.le_sup' (responseTime I s) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup (Finset.mem_univ i))

/-- On an empty instance (`I.M = 0`), the makespan of any schedule is `0`. -/
theorem makespan_eq_zero_of_zero (I : NTPInstance) (s : Fin I.M → ℕ) (hM : I.M = 0) :
    makespan I s = 0 := by
  rw [makespan_def]
  exact Nat.eq_zero_of_le_zero
    (Finset.sup_le fun i _ ↦ absurd i.isLt (by omega))

/-- Every employee's response time is bounded above by the makespan. -/
theorem responseTime_le_makespan (I : NTPInstance) (s : Fin I.M → ℕ) (i : Fin I.M) :
    responseTime I s i ≤ makespan I s := by
  rw [makespan_def]
  exact Finset.le_sup (Finset.mem_univ i)

/-- The makespan is at most `k` if and only if every employee responds by time `k`. -/
theorem makespan_le_iff (I : NTPInstance) (s : Fin I.M → ℕ) (k : ℕ) :
    makespan I s ≤ k ↔ ∀ i : Fin I.M, responseTime I s i ≤ k := by
  rw [makespan_def, Finset.sup_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- A schedule lies within the horizon if and only if its makespan is at most `I.H`. -/
theorem withinHorizon_iff_makespan_le (I : NTPInstance) (s : Fin I.M → ℕ) :
    WithinHorizon I s ↔ makespan I s ≤ I.H := by
  rw [withinHorizon_def, makespan_le_iff]

/-- A schedule is feasible if and only if it respects seniority and has makespan at most `I.H`. -/
theorem isFeasibleSchedule_iff_makespan_le (I : NTPInstance) (s : Fin I.M → ℕ) :
    IsFeasibleSchedule I s ↔ RespectsSeniority s ∧ makespan I s ≤ I.H := by
  rw [isFeasibleSchedule_iff, withinHorizon_iff_makespan_le]

/-- When `0 < I.M` and response times are monotone in seniority, the makespan equals the last
employee's response time. -/
theorem makespan_eq_last_of_monotone_responseTime (I : NTPInstance) (s : Fin I.M → ℕ)
    (hM : 0 < I.M) (hmono : Monotone (responseTime I s)) :
    makespan I s = responseTime I s ⟨I.M - 1, Nat.sub_lt hM Nat.one_pos⟩ := by
  refine le_antisymm ?_ (responseTime_le_makespan I s _)
  rw [makespan_le_iff]
  intro i
  exact hmono (Nat.le_pred_of_lt i.isLt)

/-! ### 2. No-Bump Schedules -/

/-- A no-bump schedule (NBS) is a schedule that respects seniority and incurs zero potential
bumps. -/
def IsNoBumpSchedule (I : NTPInstance) (s : Fin I.M → ℕ) : Prop :=
  RespectsSeniority s ∧ totalPotentialBumps I s = 0

/-- Definitional characterization of `IsNoBumpSchedule`. -/
@[simp, grind =] theorem isNoBumpSchedule_iff (I : NTPInstance) (s : Fin I.M → ℕ) :
    IsNoBumpSchedule I s ↔ RespectsSeniority s ∧ totalPotentialBumps I s = 0 := by rfl
alias isNoBumpSchedule_def := isNoBumpSchedule_iff

/-- A schedule incurs zero total potential bumps if and only if its response times are monotone
nondecreasing in seniority. -/
theorem totalPotentialBumps_eq_zero_iff_monotone_responseTime (I : NTPInstance)
    (s : Fin I.M → ℕ) :
    totalPotentialBumps I s = 0 ↔ Monotone (responseTime I s) := by
  rw [totalPotentialBumps_apply, Finset.sum_eq_zero_iff]
  constructor
  · intro h i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_contra! hgt
      have hcard := h i (Finset.mem_univ i)
      rw [potentialBumpsBy_apply, Finset.card_eq_zero] at hcard
      have hj : j ∈ potentialBumpSet I s i := (mem_potentialBumpSet I s i j).mpr ⟨hlt, hgt⟩
      rw [hcard] at hj
      exact Finset.notMem_empty j hj
  · intro hmono i _
    rw [potentialBumpsBy_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨hij, hlt⟩ := (mem_potentialBumpSet I s i j).mp hj
    exact not_le_of_gt hlt (hmono (le_of_lt hij))

/-- A schedule is a no-bump schedule if and only if both notification times and response times are
monotone in seniority. -/
theorem isNoBumpSchedule_iff_monotone_responseTime (I : NTPInstance) (s : Fin I.M → ℕ) :
    IsNoBumpSchedule I s ↔ RespectsSeniority s ∧ Monotone (responseTime I s) := by
  rw [isNoBumpSchedule_iff, totalPotentialBumps_eq_zero_iff_monotone_responseTime]

/-- A schedule is a no-bump schedule if and only if it respects seniority and incurs zero realized
bumps under identical preferences. -/
theorem isNoBumpSchedule_iff_realizedBumps_identicalPreferences (I : NTPInstance)
    (s : Fin I.M → ℕ) :
    IsNoBumpSchedule I s ↔
      RespectsSeniority s ∧ totalRealizedBumps I (identicalPreferences I.M) s = 0 := by
  rw [isNoBumpSchedule_iff, totalRealizedBumps_identicalPreferences]

/-- Every no-bump schedule incurs zero realized bumps under any preference profile. -/
theorem totalRealizedBumps_eq_zero_of_isNoBumpSchedule (I : NTPInstance)
    (prefs : PreferenceProfile I.M) {s : Fin I.M → ℕ} (hs : IsNoBumpSchedule I s) :
    totalRealizedBumps I prefs s = 0 := by
  exact Nat.eq_zero_of_le_zero
    ((totalRealizedBumps_le_totalPotentialBumps I prefs s).trans_eq hs.2)

/-- Any no-bump schedule within the planning horizon is optimal for potential bumps. -/
theorem isOptimalPotentialSchedule_of_isNoBumpSchedule (I : NTPInstance) {s : Fin I.M → ℕ}
    (hnbs : IsNoBumpSchedule I s) (hH : WithinHorizon I s) :
    IsOptimalPotentialSchedule I s := by
  rw [isOptimalPotentialSchedule_iff, isFeasibleSchedule_iff]
  exact ⟨⟨hnbs.1, hH⟩, fun s' _ ↦ by rw [hnbs.2]; exact Nat.zero_le _⟩

/-- Any no-bump schedule within the planning horizon is optimal for realized bumps under every
preference profile. -/
theorem isOptimalRealizedSchedule_of_isNoBumpSchedule (I : NTPInstance)
    (prefs : PreferenceProfile I.M) {s : Fin I.M → ℕ} (hnbs : IsNoBumpSchedule I s)
    (hH : WithinHorizon I s) :
    IsOptimalRealizedSchedule I prefs s := by
  rw [isOptimalRealizedSchedule_iff, isFeasibleSchedule_iff]
  exact ⟨⟨hnbs.1, hH⟩, fun s' _ ↦ by
    rw [totalRealizedBumps_eq_zero_of_isNoBumpSchedule I prefs hnbs]
    exact Nat.zero_le _⟩

/-! ### 3. Canonical No-Bump Schedule and Proposition 1 -/

private def canonicalNBSNat (I : NTPInstance) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if h : k + 1 < I.M then
      canonicalNBSNat I k + (I.r ⟨k, Nat.lt_of_succ_lt h⟩ - I.r ⟨k + 1, h⟩)
    else 0

/-- Canonical point-wise minimal no-bump schedule: employee `0` is notified at `0`, and each
subsequent employee `k + 1` is notified at `s_k + (r_k - r_{k+1})` (with truncated `ℕ`
subtraction). -/
def canonicalNBS (I : NTPInstance) (i : Fin I.M) : ℕ :=
  canonicalNBSNat I i.val

/-- Under `canonicalNBS`, the most senior employee is notified at time `0`. -/
theorem canonicalNBS_zero (I : NTPInstance) (hM : 0 < I.M) :
    canonicalNBS I ⟨0, hM⟩ = 0 := by rfl

/-- Step recurrence for `canonicalNBS` from employee `k` to employee `k + 1`. -/
theorem canonicalNBS_succ (I : NTPInstance) {k : ℕ} (hk : k + 1 < I.M) :
    canonicalNBS I ⟨k + 1, hk⟩ =
      canonicalNBS I ⟨k, Nat.lt_of_succ_lt hk⟩ +
        (I.r ⟨k, Nat.lt_of_succ_lt hk⟩ - I.r ⟨k + 1, hk⟩) := by
  change canonicalNBSNat I (k + 1) =
    canonicalNBSNat I k + (I.r ⟨k, Nat.lt_of_succ_lt hk⟩ - I.r ⟨k + 1, hk⟩)
  simp [canonicalNBSNat, hk]

/-- Initial response time of employee `0` under `canonicalNBS`. -/
theorem responseTime_canonicalNBS_zero (I : NTPInstance) (hM : 0 < I.M) :
    responseTime I (canonicalNBS I) ⟨0, hM⟩ = I.r ⟨0, hM⟩ := by
  rw [responseTime_apply, canonicalNBS_zero I hM, zero_add]

/-- Step recurrence for response times under `canonicalNBS`: `e_{k+1} = e_k + (r_{k+1} - r_k)`. -/
theorem responseTime_canonicalNBS_succ (I : NTPInstance) {k : ℕ} (hk : k + 1 < I.M) :
    responseTime I (canonicalNBS I) ⟨k + 1, hk⟩ =
      responseTime I (canonicalNBS I) ⟨k, Nat.lt_of_succ_lt hk⟩ +
        (I.r ⟨k + 1, hk⟩ - I.r ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  rw [responseTime_apply, responseTime_apply, canonicalNBS_succ I hk]
  omega

/-- Equivalent maximum form of `responseTime_canonicalNBS_succ`. -/
theorem responseTime_canonicalNBS_succ_eq_max (I : NTPInstance) {k : ℕ} (hk : k + 1 < I.M) :
    responseTime I (canonicalNBS I) ⟨k + 1, hk⟩ =
      max (responseTime I (canonicalNBS I) ⟨k, Nat.lt_of_succ_lt hk⟩)
        (canonicalNBS I ⟨k, Nat.lt_of_succ_lt hk⟩ + I.r ⟨k + 1, hk⟩) := by
  rw [responseTime_canonicalNBS_succ I hk, responseTime_apply]
  omega

private theorem monotone_of_step_le {M : ℕ} (f : Fin M → ℕ)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < M), f ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ f ⟨k + 1, hk⟩) :
    Monotone f := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  have haux : ∀ (m : ℕ) (hm : i.val + m < M), f i ≤ f ⟨i.val + m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact le_of_eq (congrArg f (Fin.ext (Nat.add_zero i.val).symm))
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (hstep (i.val + m) hm)
  have hjeq : j = ⟨i.val + d, hd ▸ j.isLt⟩ := Fin.ext hd
  exact hjeq ▸ haux d (hd ▸ j.isLt)

/-- `canonicalNBS I` respects employee seniority. -/
theorem respectsSeniority_canonicalNBS (I : NTPInstance) :
    RespectsSeniority (canonicalNBS I) := by
  rw [respectsSeniority_def]
  exact monotone_of_step_le (canonicalNBS I) fun k hk ↦ by
    rw [canonicalNBS_succ I hk]
    exact Nat.le_add_right _ _

/-- Response times under `canonicalNBS I` are monotone nondecreasing in seniority. -/
theorem monotone_responseTime_canonicalNBS (I : NTPInstance) :
    Monotone (responseTime I (canonicalNBS I)) :=
  monotone_of_step_le (responseTime I (canonicalNBS I)) fun k hk ↦ by
    rw [responseTime_canonicalNBS_succ I hk]
    exact Nat.le_add_right _ _

/-- `canonicalNBS I` is a no-bump schedule. -/
theorem isNoBumpSchedule_canonicalNBS (I : NTPInstance) :
    IsNoBumpSchedule I (canonicalNBS I) := by
  rw [isNoBumpSchedule_iff_monotone_responseTime]
  exact ⟨respectsSeniority_canonicalNBS I, monotone_responseTime_canonicalNBS I⟩

/-- Point-wise minimality of `canonicalNBS`: every no-bump schedule `s` satisfies
`canonicalNBS I i ≤ s i` for all employees `i`. -/
theorem canonicalNBS_le_of_isNoBumpSchedule (I : NTPInstance) {s : Fin I.M → ℕ}
    (hs : IsNoBumpSchedule I s) (i : Fin I.M) :
    canonicalNBS I i ≤ s i := by
  rw [isNoBumpSchedule_iff_monotone_responseTime] at hs
  have haux : ∀ (k : ℕ) (hk : k < I.M), canonicalNBS I ⟨k, hk⟩ ≤ s ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [canonicalNBS_zero I hk]
      exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.lt_of_succ_lt hk)
      have hs_step : s ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ s ⟨k + 1, hk⟩ :=
        (respectsSeniority_iff s).mp hs.1 _ _
          (Fin.le_def.mpr (Nat.le_succ k))
      have he_step : responseTime I s ⟨k, Nat.lt_of_succ_lt hk⟩ ≤
          responseTime I s ⟨k + 1, hk⟩ :=
        hs.2 (Fin.le_def.mpr (Nat.le_succ k))
      rw [responseTime_apply, responseTime_apply] at he_step
      rw [canonicalNBS_succ I hk]
      omega
  exact haux i.val i.isLt

/-- `canonicalNBS I` achieves the minimum makespan among all no-bump schedules. -/
theorem makespan_canonicalNBS_le_of_isNoBumpSchedule (I : NTPInstance) {s : Fin I.M → ℕ}
    (hs : IsNoBumpSchedule I s) :
    makespan I (canonicalNBS I) ≤ makespan I s := by
  rw [makespan_le_iff]
  intro i
  rw [responseTime_apply]
  have hle : canonicalNBS I i + I.r i ≤ s i + I.r i :=
    Nat.add_le_add_right (canonicalNBS_le_of_isNoBumpSchedule I hs i) (I.r i)
  rw [← responseTime_apply I s i] at hle
  exact hle.trans (responseTime_le_makespan I s i)

/-- Minimum makespan `C_0^*` over all no-bump schedules of `I`. -/
noncomputable def minNBSMakespan (I : NTPInstance) : ℕ :=
  sInf (makespan I '' {s | IsNoBumpSchedule I s})

/-- Definitional expansion of `minNBSMakespan`. -/
theorem minNBSMakespan_def (I : NTPInstance) :
    minNBSMakespan I = sInf (makespan I '' {s | IsNoBumpSchedule I s}) := by rfl

/-- Every no-bump schedule has makespan at least `minNBSMakespan I`. -/
theorem minNBSMakespan_le_of_isNoBumpSchedule (I : NTPInstance) {s : Fin I.M → ℕ}
    (hs : IsNoBumpSchedule I s) :
    minNBSMakespan I ≤ makespan I s := by
  exact Nat.sInf_le ⟨s, hs, rfl⟩

/-- `minNBSMakespan I` equals the makespan of `canonicalNBS I`. -/
theorem minNBSMakespan_eq_makespan_canonicalNBS (I : NTPInstance) :
    minNBSMakespan I = makespan I (canonicalNBS I) := by
  refine le_antisymm
    (minNBSMakespan_le_of_isNoBumpSchedule I (isNoBumpSchedule_canonicalNBS I)) ?_
  have hne : (makespan I '' {s | IsNoBumpSchedule I s}).Nonempty :=
    ⟨makespan I (canonicalNBS I), canonicalNBS I, isNoBumpSchedule_canonicalNBS I, rfl⟩
  rcases Nat.sInf_mem hne with ⟨s, hs, hval⟩
  rw [← minNBSMakespan_def] at hval
  rw [← hval]
  exact makespan_canonicalNBS_le_of_isNoBumpSchedule I hs

private theorem responseTime_canonicalNBS_eq_sum_nat (I : NTPInstance) (hM : 0 < I.M) :
    ∀ (n : ℕ) (hn : n < I.M),
      responseTime I (canonicalNBS I) ⟨n, hn⟩ =
        I.r ⟨0, hM⟩ + ∑ k : Fin n, (I.r ⟨k.val + 1, by omega⟩ - I.r ⟨k.val, by omega⟩)
  | 0, hn => by
    rw [responseTime_canonicalNBS_zero I hn]
    simp
  | n + 1, hn => by
    rw [responseTime_canonicalNBS_succ I hn,
      responseTime_canonicalNBS_eq_sum_nat I hM n (Nat.lt_of_succ_lt hn),
      Fin.sum_univ_castSucc, add_assoc]
    rfl

/-- Closed-form natural-number expression for `minNBSMakespan I` when `0 < I.M`:
`C_0^* = r_0 + ∑_{k=0}^{M-2} (r_{k+1} - r_k)`. -/
theorem minNBSMakespan_eq_sum_nat (I : NTPInstance) (hM : 0 < I.M) :
    minNBSMakespan I =
      I.r ⟨0, hM⟩ + ∑ k : Fin (I.M - 1), (I.r ⟨k.val + 1, by omega⟩ - I.r ⟨k.val, by omega⟩) := by
  rw [minNBSMakespan_eq_makespan_canonicalNBS,
    makespan_eq_last_of_monotone_responseTime I (canonicalNBS I) hM
      (monotone_responseTime_canonicalNBS I)]
  exact responseTime_canonicalNBS_eq_sum_nat I hM (I.M - 1) (Nat.sub_lt hM Nat.one_pos)

/-- Signed integer positive-part formula for `minNBSMakespan I` when `0 < I.M`:
`(C_0^* : ℤ) = r_0 + ∑_{k=0}^{M-2} max (r_{k+1} - r_k) 0`. -/
theorem minNBSMakespan_intCast_eq_sum_posPart (I : NTPInstance) (hM : 0 < I.M) :
    (minNBSMakespan I : ℤ) =
      (I.r ⟨0, hM⟩ : ℤ) +
        ∑ k : Fin (I.M - 1),
          max ((I.r ⟨k.val + 1, by omega⟩ : ℤ) - (I.r ⟨k.val, by omega⟩ : ℤ)) 0 := by
  rw [minNBSMakespan_eq_sum_nat I hM, Nat.cast_add, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  omega

/-- A feasible no-bump schedule exists if and only if `minNBSMakespan I ≤ I.H`. -/
theorem exists_feasible_noBumpSchedule_iff (I : NTPInstance) :
    (∃ s, IsFeasibleSchedule I s ∧ totalPotentialBumps I s = 0) ↔ minNBSMakespan I ≤ I.H := by
  constructor
  · rintro ⟨s, hfeas, hzero⟩
    rw [isFeasibleSchedule_iff_makespan_le] at hfeas
    exact (minNBSMakespan_le_of_isNoBumpSchedule I ⟨hfeas.1, hzero⟩).trans hfeas.2
  · intro hle
    refine ⟨canonicalNBS I, ?_, (isNoBumpSchedule_canonicalNBS I).2⟩
    rw [isFeasibleSchedule_iff_makespan_le, ← minNBSMakespan_eq_makespan_canonicalNBS]
    exact ⟨respectsSeniority_canonicalNBS I, hle⟩

/-- Whenever `minNBSMakespan I ≤ I.H`, the minimum total potential bumps equal `0`. -/
theorem minPotentialBumps_eq_zero_of_minNBSMakespan_le (I : NTPInstance)
    (hle : minNBSMakespan I ≤ I.H) :
    minPotentialBumps I = 0 := by
  obtain ⟨s, hfeas, hzero⟩ := (exists_feasible_noBumpSchedule_iff I).mpr hle
  exact Nat.eq_zero_of_le_zero ((minPotentialBumps_le_of_feasible I hfeas).trans_eq hzero)

/-- When `I` admits a feasible schedule and `I.H < minNBSMakespan I`, every feasible schedule
incurs at least one potential bump (`0 < minPotentialBumps I`). -/
theorem minPotentialBumps_pos_of_lt_minNBSMakespan (I : NTPInstance)
    (hfeas : ∃ s, IsFeasibleSchedule I s) (hlt : I.H < minNBSMakespan I) :
    0 < minPotentialBumps I := by
  rcases hfeas with ⟨s₀, hs₀⟩
  have hne : (totalPotentialBumps I '' {s | IsFeasibleSchedule I s}).Nonempty :=
    ⟨totalPotentialBumps I s₀, s₀, hs₀, rfl⟩
  rcases Nat.sInf_mem hne with ⟨s, hs, hval⟩
  rw [← minPotentialBumps_def] at hval
  by_contra! hzero
  have h0 : minPotentialBumps I = 0 := Nat.eq_zero_of_le_zero hzero
  rw [← hval] at h0
  exact not_le_of_gt hlt ((exists_feasible_noBumpSchedule_iff I).mp ⟨s, hs, h0⟩)

/-! ### 4. Delay-Shift Invariance -/

/-- Uniformly shift all response delays and the planning horizon by a constant `c : ℕ`. -/
@[expose, reducible] def NTPInstance.shiftDelay (I : NTPInstance) (c : ℕ) : NTPInstance :=
  { M := I.M, H := I.H + c, r := fun i ↦ I.r i + c }

/-- Number of employees of `I.shiftDelay c`. -/
@[simp] theorem NTPInstance.shiftDelay_M (I : NTPInstance) (c : ℕ) :
    (I.shiftDelay c).M = I.M := by rfl

/-- Planning horizon of `I.shiftDelay c`. -/
@[simp, grind =] theorem NTPInstance.shiftDelay_H (I : NTPInstance) (c : ℕ) :
    (I.shiftDelay c).H = I.H + c := by rfl

/-- Response delay of employee `i` under `I.shiftDelay c`. -/
@[simp, grind =] theorem NTPInstance.shiftDelay_r (I : NTPInstance) (c : ℕ) (i : Fin I.M) :
    (I.shiftDelay c).r i = I.r i + c := by rfl

/-- Shifting all delays by `c` shifts every employee's response time by `c`. -/
theorem responseTime_shiftDelay (I : NTPInstance) (c : ℕ) (s : Fin I.M → ℕ) (i : Fin I.M) :
    responseTime (I.shiftDelay c) s i = responseTime I s i + c := by
  simp only [responseTime_apply, add_assoc]

/-- On a nonempty instance (`0 < I.M`), shifting delays by `c` shifts makespan by `c`. -/
theorem makespan_shiftDelay (I : NTPInstance) (c : ℕ) (s : Fin I.M → ℕ) (hM : 0 < I.M) :
    makespan (I.shiftDelay c) s = makespan I s + c := by
  refine le_antisymm ?_ ?_
  · rw [makespan_le_iff]
    intro i
    rw [responseTime_shiftDelay]
    exact Nat.add_le_add_right (responseTime_le_makespan I s i) c
  · have hmem : (Finset.univ : Finset (Fin I.M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' hmem (responseTime I s)
    rw [← makespan_eq_sup' I s hM] at hi₀
    rw [hi₀, ← responseTime_shiftDelay]
    exact responseTime_le_makespan (I.shiftDelay c) s i₀

/-- `WithinHorizon` is invariant under shifting both delays and horizon by `c`. -/
theorem withinHorizon_shiftDelay_iff (I : NTPInstance) (c : ℕ) (s : Fin I.M → ℕ) :
    WithinHorizon (I.shiftDelay c) s ↔ WithinHorizon I s := by
  rw [withinHorizon_iff, withinHorizon_iff]
  refine forall_congr' fun i ↦ ?_
  rw [NTPInstance.shiftDelay_r, NTPInstance.shiftDelay_H]
  omega

/-- Schedule feasibility is invariant under `shiftDelay`. -/
theorem isFeasibleSchedule_shiftDelay_iff (I : NTPInstance) (c : ℕ) (s : Fin I.M → ℕ) :
    IsFeasibleSchedule (I.shiftDelay c) s ↔ IsFeasibleSchedule I s := by
  rw [isFeasibleSchedule_iff, isFeasibleSchedule_iff, withinHorizon_shiftDelay_iff]

/-- Potential bump sets are invariant under `shiftDelay`. -/
@[simp] theorem potentialBumpSet_shiftDelay (I : NTPInstance) (c : ℕ) (s : Fin I.M → ℕ)
    (i : Fin I.M) :
    potentialBumpSet (I.shiftDelay c) s i = potentialBumpSet I s i := by
  ext j
  rw [mem_potentialBumpSet, mem_potentialBumpSet, responseTime_shiftDelay, responseTime_shiftDelay]
  omega

/-- Per-employee potential bump counts are invariant under `shiftDelay`. -/
theorem potentialBumpsBy_shiftDelay (I : NTPInstance) (c : ℕ) (s : Fin I.M → ℕ) (i : Fin I.M) :
    potentialBumpsBy (I.shiftDelay c) s i = potentialBumpsBy I s i := by
  rw [potentialBumpsBy_apply, potentialBumpsBy_apply, potentialBumpSet_shiftDelay]

/-- Total potential bumps are invariant under `shiftDelay`. -/
@[simp] theorem totalPotentialBumps_shiftDelay (I : NTPInstance) (c : ℕ) (s : Fin I.M → ℕ) :
    totalPotentialBumps (I.shiftDelay c) s = totalPotentialBumps I s := by
  rw [totalPotentialBumps_apply, totalPotentialBumps_apply]
  exact Finset.sum_congr rfl fun i _ ↦ potentialBumpsBy_shiftDelay I c s i

/-- No-bump schedule membership is invariant under `shiftDelay`. -/
theorem isNoBumpSchedule_shiftDelay_iff (I : NTPInstance) (c : ℕ) (s : Fin I.M → ℕ) :
    IsNoBumpSchedule (I.shiftDelay c) s ↔ IsNoBumpSchedule I s := by
  rw [isNoBumpSchedule_iff, isNoBumpSchedule_iff, totalPotentialBumps_shiftDelay]

/-- `canonicalNBS` is invariant under `shiftDelay`. -/
@[simp] theorem canonicalNBS_shiftDelay (I : NTPInstance) (c : ℕ) :
    canonicalNBS (I.shiftDelay c) = canonicalNBS I := by
  ext i
  have haux : ∀ (k : ℕ) (hk : k < I.M),
      canonicalNBS (I.shiftDelay c) ⟨k, hk⟩ = canonicalNBS I ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [canonicalNBS_zero (I.shiftDelay c) hk, canonicalNBS_zero I hk]
    | succ k ih =>
      intro hk
      rw [canonicalNBS_succ (I.shiftDelay c) hk, canonicalNBS_succ I hk,
        ih (Nat.lt_of_succ_lt hk), NTPInstance.shiftDelay_r, NTPInstance.shiftDelay_r]
      omega
  exact haux i.val i.isLt

/-- Optimality for potential bumps is invariant under `shiftDelay`. -/
theorem isOptimalPotentialSchedule_shiftDelay_iff (I : NTPInstance) (c : ℕ) (s : Fin I.M → ℕ) :
    IsOptimalPotentialSchedule (I.shiftDelay c) s ↔ IsOptimalPotentialSchedule I s := by
  rw [isOptimalPotentialSchedule_iff, isOptimalPotentialSchedule_iff]
  simp only [isFeasibleSchedule_shiftDelay_iff, totalPotentialBumps_shiftDelay]

/-- Minimum total potential bumps are invariant under `shiftDelay`. -/
@[simp] theorem minPotentialBumps_shiftDelay (I : NTPInstance) (c : ℕ) :
    minPotentialBumps (I.shiftDelay c) = minPotentialBumps I := by
  rw [minPotentialBumps_def, minPotentialBumps_def]
  congr 1
  ext b
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, (isFeasibleSchedule_shiftDelay_iff I c s).mp hs,
      (totalPotentialBumps_shiftDelay I c s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, (isFeasibleSchedule_shiftDelay_iff I c s).mpr hs,
      totalPotentialBumps_shiftDelay I c s⟩

/-- On a nonempty instance (`0 < I.M`), `minNBSMakespan` shifts by `+ c` under `shiftDelay c`. -/
@[simp] theorem minNBSMakespan_shiftDelay (I : NTPInstance) (c : ℕ) (hM : 0 < I.M) :
    minNBSMakespan (I.shiftDelay c) = minNBSMakespan I + c := by
  rw [minNBSMakespan_eq_makespan_canonicalNBS, minNBSMakespan_eq_makespan_canonicalNBS,
    canonicalNBS_shiftDelay, makespan_shiftDelay I c (canonicalNBS I) hM]

/-! ### 5. Example 1 and Figure 1 Analysis -/

/-- Benchmark 6-employee offline instance (`M = 6`, `H = 10`, `r = [4, 1, 5, 3, 2, 5]`). -/
@[expose, reducible] def example1Instance : NTPInstance :=
  { M := 6, H := 10, r := ![4, 1, 5, 3, 2, 5] }

/-- Canonical no-bump schedule `[0, 3, 3, 5, 6, 6]` for `example1Instance`. -/
@[expose] def example1ScheduleA : Fin 6 → ℕ := ![0, 3, 3, 5, 6, 6]

/-- Optimal schedule `[0, 2, 2, 4, 5, 5]` for `example1Instance`. -/
@[expose] def example1ScheduleB : Fin 6 → ℕ := ![0, 2, 2, 4, 5, 5]

/-- Suboptimal schedule `[0, 3, 3, 5, 5, 5]` for `example1Instance`. -/
@[expose] def example1ScheduleC : Fin 6 → ℕ := ![0, 3, 3, 5, 5, 5]

/-- The canonical NBS for `example1Instance` coincides with `example1ScheduleA`. -/
theorem canonicalNBS_example1Instance :
    canonicalNBS example1Instance = example1ScheduleA := by
  ext i
  fin_cases i <;> simp [canonicalNBS, canonicalNBSNat, example1Instance, example1ScheduleA]

/-- `example1ScheduleA` has makespan `11`. -/
theorem makespan_example1ScheduleA :
    makespan example1Instance example1ScheduleA = 11 := by
  refine le_antisymm ?_ ?_
  · rw [makespan_le_iff]
    intro i
    rw [responseTime_apply]
    fin_cases i <;> decide
  · simpa [responseTime_apply, example1Instance, example1ScheduleA] using
      responseTime_le_makespan example1Instance example1ScheduleA 5

/-- The minimum no-bump makespan for `example1Instance` is `11`. -/
theorem minNBSMakespan_example1Instance :
    minNBSMakespan example1Instance = 11 := by
  rw [minNBSMakespan_eq_makespan_canonicalNBS, canonicalNBS_example1Instance,
    makespan_example1ScheduleA]

/-- Since `minNBSMakespan example1Instance = 11 > 10`, no feasible no-bump schedule exists for
`example1Instance`. -/
theorem not_exists_feasible_noBumpSchedule_example1Instance :
    ¬ ∃ s, IsFeasibleSchedule example1Instance s ∧ totalPotentialBumps example1Instance s = 0 := by
  rw [exists_feasible_noBumpSchedule_iff, minNBSMakespan_example1Instance]
  decide

private theorem one_le_totalPotentialBumps_of_feasible_example1 {s : Fin 6 → ℕ}
    (hs : IsFeasibleSchedule example1Instance s) :
    1 ≤ totalPotentialBumps example1Instance s := by
  by_contra! hlt
  have h0 : totalPotentialBumps example1Instance s = 0 := Nat.lt_one_iff.mp hlt
  exact not_exists_feasible_noBumpSchedule_example1Instance ⟨s, hs, h0⟩

/-- `example1ScheduleB` is feasible for `example1Instance`. -/
theorem isFeasibleSchedule_example1ScheduleB :
    IsFeasibleSchedule example1Instance example1ScheduleB := by
  rw [isFeasibleSchedule_iff, respectsSeniority_iff, withinHorizon_iff]
  exact ⟨by decide, by decide⟩

/-- `example1ScheduleB` has makespan `10`. -/
theorem makespan_example1ScheduleB :
    makespan example1Instance example1ScheduleB = 10 := by
  refine le_antisymm ?_ ?_
  · rw [makespan_le_iff]
    intro i
    rw [responseTime_apply]
    fin_cases i <;> decide
  · simpa [responseTime_apply, example1Instance, example1ScheduleB] using
      responseTime_le_makespan example1Instance example1ScheduleB 5

/-- `example1ScheduleB` incurs `1` potential bump (employee `0` bumps employee `1`). -/
theorem totalPotentialBumps_example1ScheduleB :
    totalPotentialBumps example1Instance example1ScheduleB = 1 := by
  have hset : ∀ i : Fin 6,
      potentialBumpSet example1Instance example1ScheduleB i = if i = 0 then {1} else ∅ := by
    intro i
    ext j
    rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply]
    fin_cases i <;> fin_cases j <;> decide
  rw [totalPotentialBumps_apply, Fin.sum_univ_six]
  simp only [potentialBumpsBy_apply, hset]
  decide

/-- The minimum number of potential bumps for `example1Instance` is `1`. -/
theorem minPotentialBumps_example1Instance :
    minPotentialBumps example1Instance = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← totalPotentialBumps_example1ScheduleB]
    exact minPotentialBumps_le_of_feasible example1Instance isFeasibleSchedule_example1ScheduleB
  · have hne : (totalPotentialBumps example1Instance ''
        {s | IsFeasibleSchedule example1Instance s}).Nonempty :=
      ⟨totalPotentialBumps example1Instance example1ScheduleB,
        example1ScheduleB, isFeasibleSchedule_example1ScheduleB, rfl⟩
    rcases Nat.sInf_mem hne with ⟨s, hs, hval⟩
    rw [← minPotentialBumps_def] at hval
    rw [← hval]
    exact one_le_totalPotentialBumps_of_feasible_example1 hs

/-- `example1ScheduleB` is an optimal potential-bump schedule for `example1Instance`. -/
theorem isOptimalPotentialSchedule_example1ScheduleB :
    IsOptimalPotentialSchedule example1Instance example1ScheduleB := by
  rw [isOptimalPotentialSchedule_iff]
  refine ⟨isFeasibleSchedule_example1ScheduleB, fun s' hs' ↦ ?_⟩
  rw [totalPotentialBumps_example1ScheduleB]
  exact one_le_totalPotentialBumps_of_feasible_example1 hs'

/-- `example1ScheduleC` is feasible for `example1Instance`. -/
theorem isFeasibleSchedule_example1ScheduleC :
    IsFeasibleSchedule example1Instance example1ScheduleC := by
  rw [isFeasibleSchedule_iff, respectsSeniority_iff, withinHorizon_iff]
  exact ⟨by decide, by decide⟩

/-- `example1ScheduleC` has makespan `10`. -/
theorem makespan_example1ScheduleC :
    makespan example1Instance example1ScheduleC = 10 := by
  refine le_antisymm ?_ ?_
  · rw [makespan_le_iff]
    intro i
    rw [responseTime_apply]
    fin_cases i <;> decide
  · simpa [responseTime_apply, example1Instance, example1ScheduleC] using
      responseTime_le_makespan example1Instance example1ScheduleC 5

/-- `example1ScheduleC` incurs `2` potential bumps (`2` bumps `4`, and `3` bumps `4`). -/
theorem totalPotentialBumps_example1ScheduleC :
    totalPotentialBumps example1Instance example1ScheduleC = 2 := by
  have hset : ∀ i : Fin 6,
      potentialBumpSet example1Instance example1ScheduleC i =
        if i = 2 ∨ i = 3 then {4} else ∅ := by
    intro i
    ext j
    rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply]
    fin_cases i <;> fin_cases j <;> decide
  rw [totalPotentialBumps_apply, Fin.sum_univ_six]
  simp only [potentialBumpsBy_apply, hset]
  decide

/-- `example1ScheduleC` is not optimal for `example1Instance`. -/
theorem not_isOptimalPotentialSchedule_example1ScheduleC :
    ¬ IsOptimalPotentialSchedule example1Instance example1ScheduleC := by
  intro hopt
  rw [isOptimalPotentialSchedule_iff] at hopt
  have hle := hopt.2 example1ScheduleB isFeasibleSchedule_example1ScheduleB
  rw [totalPotentialBumps_example1ScheduleC, totalPotentialBumps_example1ScheduleB] at hle
  omega

/-- Combined verification that `example1ScheduleC` is feasible with makespan `10`, incurs `2`
potential bumps, and is therefore suboptimal for `example1Instance`. -/
theorem figure1c_discrepancy :
    IsFeasibleSchedule example1Instance example1ScheduleC ∧
      makespan example1Instance example1ScheduleC = 10 ∧
      totalPotentialBumps example1Instance example1ScheduleC = 2 ∧
      ¬ IsOptimalPotentialSchedule example1Instance example1ScheduleC :=
  ⟨isFeasibleSchedule_example1ScheduleC, makespan_example1ScheduleC,
    totalPotentialBumps_example1ScheduleC, not_isOptimalPotentialSchedule_example1ScheduleC⟩

/-- In every optimal schedule of `example1Instance`, employee `0` potentially bumps employee `1`. -/
theorem mem_potentialBumpSet_zero_one_of_isOptimal_example1 {s : Fin 6 → ℕ}
    (hs : IsOptimalPotentialSchedule example1Instance s) :
    (1 : Fin 6) ∈ potentialBumpSet example1Instance s 0 := by
  rw [isOptimalPotentialSchedule_iff] at hs
  obtain ⟨hfeas, hopt⟩ := hs
  have htot : totalPotentialBumps example1Instance s ≤ 1 := by
    simpa [totalPotentialBumps_example1ScheduleB] using
      hopt example1ScheduleB isFeasibleSchedule_example1ScheduleB
  rw [isFeasibleSchedule_iff, respectsSeniority_iff, withinHorizon_iff] at hfeas
  obtain ⟨hsen, hhor⟩ := hfeas
  have hs01 : s 0 ≤ s 1 := hsen 0 1 (by decide)
  have hs12 : s 1 ≤ s 2 := hsen 1 2 (by decide)
  have hs23 : s 2 ≤ s 3 := hsen 2 3 (by decide)
  have hs34 : s 3 ≤ s 4 := hsen 3 4 (by decide)
  have hs45 : s 4 ≤ s 5 := hsen 4 5 (by decide)
  have hh5 : s 5 + 5 ≤ 10 := by simpa [example1Instance] using hhor 5
  by_contra h01
  rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply] at h01
  push Not at h01
  have h01' : s 0 + 4 ≤ s 1 + 1 := by
    simpa [example1Instance] using h01 (by decide)
  have h24 : (4 : Fin 6) ∈ potentialBumpSet example1Instance s 2 := by
    rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply]
    refine ⟨by decide, ?_⟩
    change s 4 + 2 < s 2 + 5
    omega
  by_cases hs3 : s 3 ≤ 4
  · have h23 : (3 : Fin 6) ∈ potentialBumpSet example1Instance s 2 := by
      rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply]
      refine ⟨by decide, ?_⟩
      change s 3 + 3 < s 2 + 5
      omega
    have hsub : ({3, 4} : Finset (Fin 6)) ⊆ potentialBumpSet example1Instance s 2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard : 2 ≤ potentialBumpsBy example1Instance s 2 := by
      rw [potentialBumpsBy_apply]
      exact le_trans (by decide) (Finset.card_le_card hsub)
    have hle : potentialBumpsBy example1Instance s 2 ≤ totalPotentialBumps example1Instance s := by
      rw [totalPotentialBumps_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (2 : Fin 6))
    omega
  · have h34 : (4 : Fin 6) ∈ potentialBumpSet example1Instance s 3 := by
      rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply]
      refine ⟨by decide, ?_⟩
      change s 4 + 2 < s 3 + 3
      omega
    have hc2 : 1 ≤ potentialBumpsBy example1Instance s 2 := by
      rw [potentialBumpsBy_apply]
      exact Finset.card_pos.mpr ⟨4, h24⟩
    have hc3 : 1 ≤ potentialBumpsBy example1Instance s 3 := by
      rw [potentialBumpsBy_apply]
      exact Finset.card_pos.mpr ⟨4, h34⟩
    have hsum : potentialBumpsBy example1Instance s 2 + potentialBumpsBy example1Instance s 3 ≤
        totalPotentialBumps example1Instance s := by
      rw [totalPotentialBumps_apply, Fin.sum_univ_six]
      omega
    omega

/-- In every optimal schedule of `example1Instance`, the unique potential bump is employee `0`
bumping employee `1`. -/
theorem potentialBumpSet_of_isOptimal_example1 {s : Fin 6 → ℕ}
    (hs : IsOptimalPotentialSchedule example1Instance s) (i : Fin 6) :
    potentialBumpSet example1Instance s i = if i = 0 then {(1 : Fin 6)} else ∅ := by
  have h01 := mem_potentialBumpSet_zero_one_of_isOptimal_example1 hs
  rw [isOptimalPotentialSchedule_iff] at hs
  have htot : totalPotentialBumps example1Instance s ≤ 1 := by
    simpa [totalPotentialBumps_example1ScheduleB] using
      hs.2 example1ScheduleB isFeasibleSchedule_example1ScheduleB
  rw [totalPotentialBumps_apply] at htot
  have hc0 : 1 ≤ (potentialBumpSet example1Instance s 0).card := Finset.card_pos.mpr ⟨1, h01⟩
  split_ifs with hi
  · subst hi
    have hle0 : (potentialBumpSet example1Instance s 0).card ≤ 1 := by
      have := Finset.single_le_sum (f := fun k ↦ potentialBumpsBy example1Instance s k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin 6))
      rw [potentialBumpsBy_apply] at this
      exact this.trans htot
    have hc_eq : (potentialBumpSet example1Instance s 0).card = 1 := le_antisymm hle0 hc0
    rcases Finset.card_eq_one.mp hc_eq with ⟨a, ha⟩
    rw [ha] at h01 ⊢
    rw [Finset.mem_singleton] at h01
    rw [h01]
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have hpos : 1 ≤ (potentialBumpSet example1Instance s i).card := Finset.card_pos.mpr ⟨j, hj⟩
    have hpair : potentialBumpsBy example1Instance s 0 + potentialBumpsBy example1Instance s i ≤
        ∑ k : Fin 6, potentialBumpsBy example1Instance s k := by
      rw [← Finset.sum_pair (Ne.symm hi)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    simp only [potentialBumpsBy_apply] at hpair htot
    omega

/-- In every optimal schedule of `example1Instance`, employee `4` (`E_5`) causes no bumps. -/
theorem potentialBumpSet_four_eq_empty_of_isOptimal_example1 {s : Fin 6 → ℕ}
    (hs : IsOptimalPotentialSchedule example1Instance s) :
    potentialBumpSet example1Instance s 4 = ∅ := by
  simp [potentialBumpSet_of_isOptimal_example1 hs 4]

/-- In every optimal schedule of `example1Instance`, employee `2` (`E_3`) does not bump employee `4`
(`E_5`). -/
theorem four_notMem_potentialBumpSet_two_of_isOptimal_example1 {s : Fin 6 → ℕ}
    (hs : IsOptimalPotentialSchedule example1Instance s) :
    (4 : Fin 6) ∉ potentialBumpSet example1Instance s 2 := by
  simp [potentialBumpSet_of_isOptimal_example1 hs 2]

/-- In every optimal schedule of `example1Instance`, no employee potentially bumps employee `4`
(`E_5`). -/
theorem four_notMem_potentialBumpSet_of_isOptimal_example1 {s : Fin 6 → ℕ}
    (hs : IsOptimalPotentialSchedule example1Instance s) (i : Fin 6) :
    (4 : Fin 6) ∉ potentialBumpSet example1Instance s i := by
  rw [potentialBumpSet_of_isOptimal_example1 hs i]
  split_ifs <;> simp

end Papers.arxiv_2312_06139
