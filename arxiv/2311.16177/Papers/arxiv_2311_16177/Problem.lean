module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roel Brouwer, Marjan van den Akker, Han
   Hoogeveen, "A hybrid local search algorithm for the Continuous Energy-Constrained Scheduling
   Problem", arXiv:2311.16177, https://arxiv.org/abs/2311.16177, DOI:
   https://doi.org/10.1007/s10951-024-00824-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous Energy-Constrained Scheduling Problem (CECSP): Core Problem Definition

Formalization of Section 3 (`sec:prob-desc`) and the shared release/deadline interval partition
from Sections 6.3 and 7.2 of Roel Brouwer, Marjan van den Akker, and Han Hoogeveen,
*A hybrid local search algorithm for the Continuous Energy-Constrained Scheduling Problem*
(arXiv:2311.16177).

## Main declarations

* `Papers.arxiv_2311_16177.CECSPInstance`: CECSP instance parameters `(P, E, r, d, pMin, pMax, w,
B)`.
* `Papers.arxiv_2311_16177.CECSPSchedule`: schedule tuple `(S, C, p)` of start times, completion
times, and
  consumption rate functions `ℝ → ℝ`.
* `Papers.arxiv_2311_16177.CECSPInstance.IsWellFormed`: basic parameter nonnegativity and bound
ordering.
* `Papers.arxiv_2311_16177.CECSPInstance.objective`: total weighted completion time `∑ j, (w j * C
j + B j)`.
* `Papers.arxiv_2311_16177.CECSPInstance.IsFeasibleSchedule`,
`Papers.arxiv_2311_16177.CECSPInstance.IsOptimalSchedule`:
  CECSP feasibility constraints C1–C6 using Lebesgue integration on `ℝ` and optimality.
* `Papers.arxiv_2311_16177.CECSPInstance.IsRelaxedFeasibleSchedule`: lower-bound relaxation
dropping `P_j^-`.
* `Papers.arxiv_2311_16177.CECSPInstance.IsLiteralClosedC5Feasible`,
  `Papers.arxiv_2311_16177.not_isLiteralClosedC5Feasible_of_pMin_pos`: literal closed-interval C5
  statement
  and proof of infeasibility whenever some job has `0 < P_j^-`.
* `Papers.arxiv_2311_16177.CECSPInstance.breakpoints`,
`Papers.arxiv_2311_16177.CECSPInstance.breakpoints_sortedLT`,
  `Papers.arxiv_2311_16177.CECSPInstance.Ico_release_deadline_eq_biUnion`: sorted distinct
  release/deadline
  breakpoints and pairwise disjoint interval partition.

## Source correspondence

* `\label{sec:prob-desc}` (Section 3, lines 148–170): `CECSPInstance`, `CECSPSchedule`,
  `CECSPInstance.objective`, `CECSPInstance.IsFeasibleSchedule`,
  `CECSPInstance.IsOptimalSchedule`, `CECSPInstance.IsRelaxedFeasibleSchedule`.
* `\label{sec:init-sol}` and `\label{sec:flow}` (Sections 6.3 and 7.2, lines 432 and 509):
  `CECSPInstance.breakpointFinset`, `CECSPInstance.breakpoints`, and partition lemmas.

## Formalization Notes

* Constraint C5 (`sn-article.tex`, line 168) specifies `P_j^- ≤ p_j(t) ≤ P_j^+` for the closed
  interval `S_j ≤ t ≤ C_j`, whereas C4 (`line 167`) enforces `p_j(t) = 0` for `t ≥ C_j`. At
  `t = C_j`, both constraints conflict whenever `P_j^- > 0`. `IsFeasibleSchedule` uses the
  half-open active interval `S_j ≤ t < C_j` matching C4, while
  `not_isLiteralClosedC5Feasible_of_pMin_pos` verifies the literal closed-interval obstruction.
-/

@[expose] public section

namespace Papers.arxiv_2311_16177

open MeasureTheory

/-! ### Problem instances, schedules, and feasibility -/

/-- An instance of the Continuous Energy-Constrained Scheduling Problem (CECSP) with `n` jobs on
a continuous shared resource of capacity `P`. -/
@[ext]
structure CECSPInstance (n : ℕ) where
  /-- Total available shared resource capacity `P`. -/
  P : ℝ
  /-- Resource requirement `E_j` of each job `j`. -/
  E : Fin n → ℝ
  /-- Release time `r_j` of each job `j`. -/
  r : Fin n → ℝ
  /-- Deadline `\bar{d}_j` of each job `j`. -/
  d : Fin n → ℝ
  /-- Minimum active consumption rate `P^-_j` of each job `j`. -/
  pMin : Fin n → ℝ
  /-- Maximum active consumption rate `P^+_j` of each job `j`. -/
  pMax : Fin n → ℝ
  /-- Completion-time objective weight `w_j` of each job `j`. -/
  w : Fin n → ℝ
  /-- Fixed objective constant `B_j` of each job `j`. -/
  B : Fin n → ℝ

/-- A candidate schedule for an `n`-job CECSP instance, consisting of start times `S`, completion
times `C`, and resource consumption rate functions `p`. -/
@[ext]
structure CECSPSchedule (n : ℕ) where
  /-- Start time `S_j` of each job `j`. -/
  S : Fin n → ℝ
  /-- Completion time `C_j` of each job `j`. -/
  C : Fin n → ℝ
  /-- Instantaneous resource consumption rate `p_j(t)` of job `j` at time `t`. -/
  p : Fin n → ℝ → ℝ

namespace CECSPInstance

section Core

variable {n : ℕ} (inst : CECSPInstance n) (sched : CECSPSchedule n)

/-- Standing nonnegativity and lower-vs-upper rate ordering on a CECSP instance. -/
def IsWellFormed : Prop :=
  0 ≤ inst.P ∧ (∀ j, 0 ≤ inst.E j) ∧ (∀ j, 0 ≤ inst.pMin j) ∧ (∀ j, inst.pMin j ≤ inst.pMax j)

lemma isWellFormed_def :
    inst.IsWellFormed =
      (0 ≤ inst.P ∧ (∀ j, 0 ≤ inst.E j) ∧ (∀ j, 0 ≤ inst.pMin j) ∧
        (∀ j, inst.pMin j ≤ inst.pMax j)) :=
  rfl

@[simp, grind =]
lemma isWellFormed_iff :
    inst.IsWellFormed ↔
      0 ≤ inst.P ∧ (∀ j, 0 ≤ inst.E j) ∧ (∀ j, 0 ≤ inst.pMin j) ∧
        (∀ j, inst.pMin j ≤ inst.pMax j) :=
  Iff.rfl

theorem IsWellFormed.P_nonneg {inst : CECSPInstance n} (h : inst.IsWellFormed) : 0 ≤ inst.P :=
  h.1

theorem IsWellFormed.E_nonneg {inst : CECSPInstance n} (h : inst.IsWellFormed) (j : Fin n) :
    0 ≤ inst.E j :=
  h.2.1 j

theorem IsWellFormed.pMin_nonneg {inst : CECSPInstance n} (h : inst.IsWellFormed) (j : Fin n) :
    0 ≤ inst.pMin j :=
  h.2.2.1 j

theorem IsWellFormed.pMin_le_pMax {inst : CECSPInstance n} (h : inst.IsWellFormed) (j : Fin n) :
    inst.pMin j ≤ inst.pMax j :=
  h.2.2.2 j

theorem IsWellFormed.pMax_nonneg {inst : CECSPInstance n} (h : inst.IsWellFormed) (j : Fin n) :
    0 ≤ inst.pMax j :=
  (h.pMin_nonneg j).trans (h.pMin_le_pMax j)

/-- Total weighted completion-time objective `\sum_j (w_j C_j + B_j)`. -/
def objective : ℝ :=
  ∑ j, (inst.w j * sched.C j + inst.B j)

lemma objective_def : inst.objective sched = ∑ j, (inst.w j * sched.C j + inst.B j) := rfl

/-- Feasibility of a schedule `sched` for a CECSP instance `inst`: Lebesgue integrability of each
consumption profile `p_j`, non-inverted execution windows `S_j ≤ C_j`, total work C1, release and
deadline windows C2–C3, inactivity C4 outside `[S_j, C_j)`, active rate bounds C5 on `[S_j, C_j)`,
and shared capacity C6 at every time `t`. -/
def IsFeasibleSchedule : Prop :=
  (∀ j, Integrable (sched.p j)) ∧
  (∀ j, sched.S j ≤ sched.C j) ∧
  (∀ j, ∫ t, sched.p j t = inst.E j) ∧
  (∀ j, inst.r j ≤ sched.S j) ∧
  (∀ j, sched.C j ≤ inst.d j) ∧
  (∀ j t, t < sched.S j ∨ sched.C j ≤ t → sched.p j t = 0) ∧
  (∀ j t, sched.S j ≤ t ∧ t < sched.C j → inst.pMin j ≤ sched.p j t ∧ sched.p j t ≤ inst.pMax j) ∧
  (∀ t, ∑ j, sched.p j t ≤ inst.P)

lemma isFeasibleSchedule_def :
    inst.IsFeasibleSchedule sched =
      ((∀ j, Integrable (sched.p j)) ∧
      (∀ j, sched.S j ≤ sched.C j) ∧
      (∀ j, ∫ t, sched.p j t = inst.E j) ∧
      (∀ j, inst.r j ≤ sched.S j) ∧
      (∀ j, sched.C j ≤ inst.d j) ∧
      (∀ j t, t < sched.S j ∨ sched.C j ≤ t → sched.p j t = 0) ∧
      (∀ j t, sched.S j ≤ t ∧ t < sched.C j →
        inst.pMin j ≤ sched.p j t ∧ sched.p j t ≤ inst.pMax j) ∧
      (∀ t, ∑ j, sched.p j t ≤ inst.P)) :=
  rfl

@[simp, grind =]
lemma isFeasibleSchedule_iff :
    inst.IsFeasibleSchedule sched ↔
      (∀ j, Integrable (sched.p j)) ∧
      (∀ j, sched.S j ≤ sched.C j) ∧
      (∀ j, ∫ t, sched.p j t = inst.E j) ∧
      (∀ j, inst.r j ≤ sched.S j) ∧
      (∀ j, sched.C j ≤ inst.d j) ∧
      (∀ j t, t < sched.S j ∨ sched.C j ≤ t → sched.p j t = 0) ∧
      (∀ j t, sched.S j ≤ t ∧ t < sched.C j →
        inst.pMin j ≤ sched.p j t ∧ sched.p j t ≤ inst.pMax j) ∧
      (∀ t, ∑ j, sched.p j t ≤ inst.P) :=
  Iff.rfl

/-- A schedule `sched` is optimal if it is feasible and minimizes `inst.objective`. -/
def IsOptimalSchedule : Prop :=
  inst.IsFeasibleSchedule sched ∧
    ∀ sched', inst.IsFeasibleSchedule sched' → inst.objective sched ≤ inst.objective sched'

lemma isOptimalSchedule_def :
    inst.IsOptimalSchedule sched =
      (inst.IsFeasibleSchedule sched ∧
        ∀ sched', inst.IsFeasibleSchedule sched' → inst.objective sched ≤ inst.objective sched') :=
  rfl

@[simp, grind =]
lemma isOptimalSchedule_iff :
    inst.IsOptimalSchedule sched ↔
      inst.IsFeasibleSchedule sched ∧
        ∀ sched', inst.IsFeasibleSchedule sched' → inst.objective sched ≤ inst.objective sched' :=
  Iff.rfl

/-- Lower-bound relaxation of CECSP feasibility obtained by replacing `P^-_j` with `0`. -/
def IsRelaxedFeasibleSchedule : Prop :=
  (∀ j, Integrable (sched.p j)) ∧
  (∀ j, sched.S j ≤ sched.C j) ∧
  (∀ j, ∫ t, sched.p j t = inst.E j) ∧
  (∀ j, inst.r j ≤ sched.S j) ∧
  (∀ j, sched.C j ≤ inst.d j) ∧
  (∀ j t, t < sched.S j ∨ sched.C j ≤ t → sched.p j t = 0) ∧
  (∀ j t, sched.S j ≤ t ∧ t < sched.C j → 0 ≤ sched.p j t ∧ sched.p j t ≤ inst.pMax j) ∧
  (∀ t, ∑ j, sched.p j t ≤ inst.P)

lemma isRelaxedFeasibleSchedule_def :
    inst.IsRelaxedFeasibleSchedule sched =
      ((∀ j, Integrable (sched.p j)) ∧
      (∀ j, sched.S j ≤ sched.C j) ∧
      (∀ j, ∫ t, sched.p j t = inst.E j) ∧
      (∀ j, inst.r j ≤ sched.S j) ∧
      (∀ j, sched.C j ≤ inst.d j) ∧
      (∀ j t, t < sched.S j ∨ sched.C j ≤ t → sched.p j t = 0) ∧
      (∀ j t, sched.S j ≤ t ∧ t < sched.C j → 0 ≤ sched.p j t ∧ sched.p j t ≤ inst.pMax j) ∧
      (∀ t, ∑ j, sched.p j t ≤ inst.P)) :=
  rfl

@[simp, grind =]
lemma isRelaxedFeasibleSchedule_iff :
    inst.IsRelaxedFeasibleSchedule sched ↔
      (∀ j, Integrable (sched.p j)) ∧
      (∀ j, sched.S j ≤ sched.C j) ∧
      (∀ j, ∫ t, sched.p j t = inst.E j) ∧
      (∀ j, inst.r j ≤ sched.S j) ∧
      (∀ j, sched.C j ≤ inst.d j) ∧
      (∀ j t, t < sched.S j ∨ sched.C j ≤ t → sched.p j t = 0) ∧
      (∀ j t, sched.S j ≤ t ∧ t < sched.C j → 0 ≤ sched.p j t ∧ sched.p j t ≤ inst.pMax j) ∧
      (∀ t, ∑ j, sched.p j t ≤ inst.P) :=
  Iff.rfl

/-- Literal reading of constraint C5 on the closed interval `S_j ≤ t ≤ C_j` together with C4. -/
def IsLiteralClosedC5Feasible : Prop :=
  (∀ j, Integrable (sched.p j)) ∧
  (∀ j, sched.S j ≤ sched.C j) ∧
  (∀ j, ∫ t, sched.p j t = inst.E j) ∧
  (∀ j, inst.r j ≤ sched.S j) ∧
  (∀ j, sched.C j ≤ inst.d j) ∧
  (∀ j t, t < sched.S j ∨ sched.C j ≤ t → sched.p j t = 0) ∧
  (∀ j t, sched.S j ≤ t ∧ t ≤ sched.C j → inst.pMin j ≤ sched.p j t ∧ sched.p j t ≤ inst.pMax j) ∧
  (∀ t, ∑ j, sched.p j t ≤ inst.P)

lemma isLiteralClosedC5Feasible_def :
    inst.IsLiteralClosedC5Feasible sched =
      ((∀ j, Integrable (sched.p j)) ∧
      (∀ j, sched.S j ≤ sched.C j) ∧
      (∀ j, ∫ t, sched.p j t = inst.E j) ∧
      (∀ j, inst.r j ≤ sched.S j) ∧
      (∀ j, sched.C j ≤ inst.d j) ∧
      (∀ j t, t < sched.S j ∨ sched.C j ≤ t → sched.p j t = 0) ∧
      (∀ j t, sched.S j ≤ t ∧ t ≤ sched.C j →
        inst.pMin j ≤ sched.p j t ∧ sched.p j t ≤ inst.pMax j) ∧
      (∀ t, ∑ j, sched.p j t ≤ inst.P)) :=
  rfl

/-- Whenever some job has `P_j^- > 0`, combining C4 (`p_j(t) = 0` for `t ≥ C_j`) with literal
closed-interval C5 (`P_j^- ≤ p_j(t)` for `S_j ≤ t ≤ C_j`) renders the problem infeasible. -/
theorem not_isLiteralClosedC5Feasible_of_pMin_pos (hpos : ∃ j, 0 < inst.pMin j) :
    ¬ inst.IsLiteralClosedC5Feasible sched := by
  rintro ⟨_, hSC, _, _, _, hC4, hC5, _⟩
  obtain ⟨j, hj⟩ := hpos
  have hzero : sched.p j (sched.C j) = 0 := hC4 j (sched.C j) (Or.inr le_rfl)
  have hlo : inst.pMin j ≤ sched.p j (sched.C j) := (hC5 j (sched.C j) ⟨hSC j, le_rfl⟩).1
  linarith

/-- Concrete single-job instance demonstrating feasibility under half-open C5 `[S_j, C_j)` and
infeasibility under literal closed C5 `[S_j, C_j]`. -/
theorem exists_feasibleSchedule_not_literalClosedC5 :
    ∃ (inst : CECSPInstance 1), inst.IsWellFormed ∧
      (∃ sched, inst.IsFeasibleSchedule sched) ∧
      (∀ sched, ¬ inst.IsLiteralClosedC5Feasible sched) := by
  let inst : CECSPInstance 1 :=
    { P := 2, E := fun _ ↦ 1, r := fun _ ↦ 0, d := fun _ ↦ 1,
      pMin := fun _ ↦ 1, pMax := fun _ ↦ 2, w := fun _ ↦ 1, B := fun _ ↦ 0 }
  let sched : CECSPSchedule 1 :=
    { S := fun _ ↦ 0, C := fun _ ↦ 1, p := fun _ ↦ Set.indicator (Set.Ico 0 1) (fun _ ↦ 1) }
  refine ⟨inst, ?_, ⟨sched, ?_⟩,
    fun s hs ↦ inst.not_isLiteralClosedC5Feasible_of_pMin_pos s ⟨0, ?_⟩ hs⟩
  · refine ⟨by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ zero_le_one, fun _ ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun _ t ht ↦ ?_, fun _ t ht ↦ ?_, fun t ↦ ?_⟩
    · simpa [sched] using
        (integrableOn_const (hs := measure_Ico_lt_top.ne) :
          IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ico 0 1)).integrable_indicator measurableSet_Ico
    · dsimp [sched, inst]
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico]
      norm_num
    · have hnmem : t ∉ Set.Ico (0 : ℝ) 1 := by
        simp only [Set.mem_Ico, not_and, not_lt]
        intro _
        rcases ht with h | h
        · linarith
        · exact h
      dsimp [sched]
      rw [Set.indicator_of_notMem hnmem]
    · have hmem : t ∈ Set.Ico (0 : ℝ) 1 := ht
      dsimp [sched, inst]
      rw [Set.indicator_of_mem hmem]
      norm_num
    · rw [Fin.sum_univ_one]
      dsimp [sched, inst, Set.indicator]
      split_ifs <;> norm_num
  · norm_num [inst]

end Core

/-! ### Projection lemmas and interval integral bounds -/

section FeasibleProps

variable {n : ℕ} {inst : CECSPInstance n} {sched : CECSPSchedule n}

theorem IsFeasibleSchedule.integrable (h : inst.IsFeasibleSchedule sched) (j : Fin n) :
    Integrable (sched.p j) := h.1 j

theorem IsFeasibleSchedule.start_le_comp (h : inst.IsFeasibleSchedule sched) (j : Fin n) :
    sched.S j ≤ sched.C j := h.2.1 j

theorem IsFeasibleSchedule.totalEnergy (h : inst.IsFeasibleSchedule sched) (j : Fin n) :
    ∫ t, sched.p j t = inst.E j := h.2.2.1 j

theorem IsFeasibleSchedule.release_le_start (h : inst.IsFeasibleSchedule sched) (j : Fin n) :
    inst.r j ≤ sched.S j := h.2.2.2.1 j

theorem IsFeasibleSchedule.comp_le_deadline (h : inst.IsFeasibleSchedule sched) (j : Fin n) :
    sched.C j ≤ inst.d j := h.2.2.2.2.1 j

theorem IsFeasibleSchedule.inactive_zero (h : inst.IsFeasibleSchedule sched) {j : Fin n} {t : ℝ}
    (ht : t < sched.S j ∨ sched.C j ≤ t) : sched.p j t = 0 :=
  h.2.2.2.2.2.1 j t ht

theorem IsFeasibleSchedule.active_bounds (h : inst.IsFeasibleSchedule sched) {j : Fin n} {t : ℝ}
    (ht : sched.S j ≤ t ∧ t < sched.C j) :
    inst.pMin j ≤ sched.p j t ∧ sched.p j t ≤ inst.pMax j :=
  h.2.2.2.2.2.2.1 j t ht

theorem IsFeasibleSchedule.capacity (h : inst.IsFeasibleSchedule sched) (t : ℝ) :
    ∑ j, sched.p j t ≤ inst.P :=
  h.2.2.2.2.2.2.2 t

theorem IsFeasibleSchedule.to_isRelaxedFeasibleSchedule
    (h : inst.IsFeasibleSchedule sched) (hpMin : ∀ j, 0 ≤ inst.pMin j) :
    inst.IsRelaxedFeasibleSchedule sched :=
  ⟨h.integrable, h.start_le_comp, h.totalEnergy, h.release_le_start, h.comp_le_deadline,
    fun _ _ ht ↦ h.inactive_zero ht,
    fun j _ ht ↦ ⟨(hpMin j).trans (h.active_bounds ht).1, (h.active_bounds ht).2⟩,
    h.capacity⟩

/-- Any feasible schedule forces `0 ≤ inst.P` via C4 and C6 outside the scheduling horizon. -/
theorem IsFeasibleSchedule.P_nonneg (h : inst.IsFeasibleSchedule sched) : 0 ≤ inst.P := by
  by_cases hn : n = 0
  · subst hn
    have h0 := h.capacity 0
    simpa using h0
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let t₀ : ℝ := Finset.univ.inf' hne sched.S - 1
    have hsum : ∑ j, sched.p j t₀ = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have hlt : t₀ < sched.S j :=
        lt_of_lt_of_le (sub_one_lt _) (Finset.inf'_le sched.S (Finset.mem_univ j))
      exact h.inactive_zero (Or.inl hlt)
    simpa [hsum] using h.capacity t₀

/-- For any feasible schedule, `p_j` equals the indicator of `[S_j, C_j)` times `p_j`. -/
theorem IsFeasibleSchedule.indicator_Ico_eq (h : inst.IsFeasibleSchedule sched) (j : Fin n) :
    (Set.Ico (sched.S j) (sched.C j)).indicator (sched.p j) = sched.p j := by
  ext t
  rw [Set.indicator_apply]
  split_ifs with ht
  · rfl
  · simp only [Set.mem_Ico, not_and, not_lt] at ht
    refine (h.inactive_zero ?_).symm
    exact if hlt : t < sched.S j then Or.inl hlt else Or.inr (ht (not_lt.mp hlt))

theorem IsFeasibleSchedule.integral_Ico_eq (h : inst.IsFeasibleSchedule sched) (j : Fin n) :
    ∫ t in Set.Ico (sched.S j) (sched.C j), sched.p j t = inst.E j := by
  rw [← integral_indicator measurableSet_Ico, h.indicator_Ico_eq, h.totalEnergy]

theorem IsFeasibleSchedule.integrableOn_Ico (h : inst.IsFeasibleSchedule sched)
    (j : Fin n) (a b : ℝ) : IntegrableOn (sched.p j) (Set.Ico a b) :=
  (h.integrable j).integrableOn

/-- On any subinterval `[a, b) ⊆ [S_j, C_j)` with `a ≤ b`, the integrated consumption of job `j`
lies between `P_j^- (b - a)` and `P_j^+ (b - a)`. -/
theorem IsFeasibleSchedule.integral_Ico_bounds (h : inst.IsFeasibleSchedule sched) {j : Fin n}
    {a b : ℝ} (hab : a ≤ b) (ha : sched.S j ≤ a) (hb : b ≤ sched.C j) :
    inst.pMin j * (b - a) ≤ ∫ t in Set.Ico a b, sched.p j t ∧
      ∫ t in Set.Ico a b, sched.p j t ≤ inst.pMax j * (b - a) := by
  have hint : IntegrableOn (sched.p j) (Set.Ico a b) := h.integrableOn_Ico j a b
  have hconst : ∀ c : ℝ, IntegrableOn (fun _ : ℝ ↦ c) (Set.Ico a b) := fun _ ↦
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hvol : volume.real (Set.Ico a b) = b - a := Real.volume_real_Ico_of_le hab
  constructor
  · calc inst.pMin j * (b - a) = ∫ _ in Set.Ico a b, inst.pMin j := by
          rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
      _ ≤ ∫ t in Set.Ico a b, sched.p j t := by
          refine setIntegral_mono_on (hconst _) hint measurableSet_Ico fun t ht ↦ ?_
          exact (h.active_bounds ⟨ha.trans ht.1, ht.2.trans_le hb⟩).1
  · calc ∫ t in Set.Ico a b, sched.p j t ≤ ∫ _ in Set.Ico a b, inst.pMax j := by
          refine setIntegral_mono_on hint (hconst _) measurableSet_Ico fun t ht ↦ ?_
          exact (h.active_bounds ⟨ha.trans ht.1, ht.2.trans_le hb⟩).2
      _ = inst.pMax j * (b - a) := by rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]

/-- Duration bounds implied by C1 and C5: `P_j^- (C_j - S_j) ≤ E_j ≤ P_j^+ (C_j - S_j)`. -/
theorem IsFeasibleSchedule.duration_bounds (h : inst.IsFeasibleSchedule sched) (j : Fin n) :
    inst.pMin j * (sched.C j - sched.S j) ≤ inst.E j ∧
      inst.E j ≤ inst.pMax j * (sched.C j - sched.S j) := by
  simpa [h.integral_Ico_eq j] using h.integral_Ico_bounds (h.start_le_comp j) le_rfl le_rfl

theorem IsFeasibleSchedule.duration_le_div_pMin (h : inst.IsFeasibleSchedule sched) {j : Fin n}
    (hpMin : 0 < inst.pMin j) :
    sched.C j - sched.S j ≤ inst.E j / inst.pMin j := by
  have h1 := (h.duration_bounds j).1
  rw [mul_comm] at h1
  exact (le_div_iff₀ hpMin).mpr h1

theorem IsFeasibleSchedule.div_pMax_le_duration (h : inst.IsFeasibleSchedule sched) {j : Fin n}
    (hpMax : 0 < inst.pMax j) :
    inst.E j / inst.pMax j ≤ sched.C j - sched.S j := by
  have h2 := (h.duration_bounds j).2
  rw [mul_comm] at h2
  exact (div_le_iff₀ hpMax).mpr h2

theorem IsFeasibleSchedule.pMin_le_pMax_of_lt (h : inst.IsFeasibleSchedule sched) {j : Fin n}
    (hlt : sched.S j < sched.C j) : inst.pMin j ≤ inst.pMax j := by
  have hb := h.active_bounds ⟨le_rfl, hlt⟩
  exact hb.1.trans hb.2

theorem IsFeasibleSchedule.start_lt_comp_of_E_pos (h : inst.IsFeasibleSchedule sched) {j : Fin n}
    (hE : 0 < inst.E j) : sched.S j < sched.C j := by
  refine lt_of_le_of_ne (h.start_le_comp j) fun heq ↦ ?_
  have hint := h.integral_Ico_eq j
  rw [heq, Set.Ico_self, setIntegral_empty] at hint
  linarith

/-- Integrated shared capacity over any interval `[a, b)` with `a ≤ b`. -/
theorem IsFeasibleSchedule.sum_integral_Ico_le (h : inst.IsFeasibleSchedule sched)
    {a b : ℝ} (hab : a ≤ b) :
    ∑ j, ∫ t in Set.Ico a b, sched.p j t ≤ inst.P * (b - a) := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)), IntegrableOn (sched.p j) (Set.Ico a b) :=
    fun j _ ↦ h.integrableOn_Ico j a b
  rw [← integral_finsetSum Finset.univ hint]
  have hconst : IntegrableOn (fun _ : ℝ ↦ inst.P) (Set.Ico a b) :=
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  calc ∫ t in Set.Ico a b, ∑ j, sched.p j t
      ≤ ∫ _ in Set.Ico a b, inst.P :=
        setIntegral_mono_on (integrable_finsetSum Finset.univ hint)
          hconst measurableSet_Ico fun t _ ↦ h.capacity t
    _ = inst.P * (b - a) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab, mul_comm]

theorem IsRelaxedFeasibleSchedule.integrable (h : inst.IsRelaxedFeasibleSchedule sched)
    (j : Fin n) : Integrable (sched.p j) := h.1 j

theorem IsRelaxedFeasibleSchedule.start_le_comp (h : inst.IsRelaxedFeasibleSchedule sched)
    (j : Fin n) : sched.S j ≤ sched.C j := h.2.1 j

theorem IsRelaxedFeasibleSchedule.totalEnergy (h : inst.IsRelaxedFeasibleSchedule sched)
    (j : Fin n) : ∫ t, sched.p j t = inst.E j := h.2.2.1 j

theorem IsRelaxedFeasibleSchedule.release_le_start (h : inst.IsRelaxedFeasibleSchedule sched)
    (j : Fin n) : inst.r j ≤ sched.S j := h.2.2.2.1 j

theorem IsRelaxedFeasibleSchedule.comp_le_deadline (h : inst.IsRelaxedFeasibleSchedule sched)
    (j : Fin n) : sched.C j ≤ inst.d j := h.2.2.2.2.1 j

theorem IsRelaxedFeasibleSchedule.inactive_zero (h : inst.IsRelaxedFeasibleSchedule sched)
    {j : Fin n} {t : ℝ} (ht : t < sched.S j ∨ sched.C j ≤ t) : sched.p j t = 0 :=
  h.2.2.2.2.2.1 j t ht

theorem IsRelaxedFeasibleSchedule.active_bounds (h : inst.IsRelaxedFeasibleSchedule sched)
    {j : Fin n} {t : ℝ} (ht : sched.S j ≤ t ∧ t < sched.C j) :
    0 ≤ sched.p j t ∧ sched.p j t ≤ inst.pMax j :=
  h.2.2.2.2.2.2.1 j t ht

theorem IsRelaxedFeasibleSchedule.capacity (h : inst.IsRelaxedFeasibleSchedule sched) (t : ℝ) :
    ∑ j, sched.p j t ≤ inst.P :=
  h.2.2.2.2.2.2.2 t

theorem IsRelaxedFeasibleSchedule.nonneg (h : inst.IsRelaxedFeasibleSchedule sched)
    (j : Fin n) (t : ℝ) : 0 ≤ sched.p j t := by
  by_cases hs : sched.S j ≤ t
  · by_cases hc : t < sched.C j
    · exact (h.active_bounds ⟨hs, hc⟩).1
    · rw [h.inactive_zero (Or.inr (not_lt.mp hc))]
  · rw [h.inactive_zero (Or.inl (not_le.mp hs))]

theorem IsRelaxedFeasibleSchedule.le_pMax (h : inst.IsRelaxedFeasibleSchedule sched)
    {j : Fin n} (hpMax : 0 ≤ inst.pMax j) (t : ℝ) : sched.p j t ≤ inst.pMax j := by
  by_cases hs : sched.S j ≤ t
  · by_cases hc : t < sched.C j
    · exact (h.active_bounds ⟨hs, hc⟩).2
    · rw [h.inactive_zero (Or.inr (not_lt.mp hc))]
      exact hpMax
  · rw [h.inactive_zero (Or.inl (not_le.mp hs))]
    exact hpMax

theorem IsRelaxedFeasibleSchedule.integral_Ico_eq (h : inst.IsRelaxedFeasibleSchedule sched)
    (j : Fin n) : ∫ t in Set.Ico (sched.S j) (sched.C j), sched.p j t = inst.E j := by
  have hind : (Set.Ico (sched.S j) (sched.C j)).indicator (sched.p j) = sched.p j := by
    ext t
    rw [Set.indicator_apply]
    split_ifs with ht
    · rfl
    · simp only [Set.mem_Ico, not_and, not_lt] at ht
      refine (h.inactive_zero ?_).symm
      exact if hlt : t < sched.S j then Or.inl hlt else Or.inr (ht (not_lt.mp hlt))
  rw [← integral_indicator measurableSet_Ico, hind, h.totalEnergy]

/-- For a relaxed feasible schedule, the energy consumed over `[a, b)` is nonnegative and at most
`(b - a) * P_j^+` whenever `0 ≤ P_j^+` and `a ≤ b`. -/
theorem IsRelaxedFeasibleSchedule.integral_Ico_le (h : inst.IsRelaxedFeasibleSchedule sched)
    {j : Fin n} (hpMax : 0 ≤ inst.pMax j) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ ∫ t in Set.Ico a b, sched.p j t ∧
      ∫ t in Set.Ico a b, sched.p j t ≤ inst.pMax j * (b - a) := by
  have hint : IntegrableOn (sched.p j) (Set.Ico a b) := (h.integrable j).integrableOn
  have hconst : ∀ c : ℝ, IntegrableOn (fun _ : ℝ ↦ c) (Set.Ico a b) := fun _ ↦
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hvol : volume.real (Set.Ico a b) = b - a := Real.volume_real_Ico_of_le hab
  constructor
  · calc (0 : ℝ) = ∫ _ in Set.Ico a b, (0 : ℝ) := by simp
      _ ≤ ∫ t in Set.Ico a b, sched.p j t :=
        setIntegral_mono_on (hconst 0) hint measurableSet_Ico fun t _ ↦ h.nonneg j t
  · calc ∫ t in Set.Ico a b, sched.p j t ≤ ∫ _ in Set.Ico a b, inst.pMax j :=
        setIntegral_mono_on hint (hconst _) measurableSet_Ico fun t _ ↦ h.le_pMax hpMax t
      _ = inst.pMax j * (b - a) := by rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]

theorem IsRelaxedFeasibleSchedule.sum_integral_Ico_le (h : inst.IsRelaxedFeasibleSchedule sched)
    {a b : ℝ} (hab : a ≤ b) :
    ∑ j, ∫ t in Set.Ico a b, sched.p j t ≤ inst.P * (b - a) := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)), IntegrableOn (sched.p j) (Set.Ico a b) :=
    fun j _ ↦ (h.integrable j).integrableOn
  rw [← integral_finsetSum Finset.univ hint]
  have hconst : IntegrableOn (fun _ : ℝ ↦ inst.P) (Set.Ico a b) :=
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  calc ∫ t in Set.Ico a b, ∑ j, sched.p j t
      ≤ ∫ _ in Set.Ico a b, inst.P :=
        setIntegral_mono_on (integrable_finsetSum Finset.univ hint)
          hconst measurableSet_Ico fun t _ ↦ h.capacity t
    _ = inst.P * (b - a) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le hab, mul_comm]

end FeasibleProps

/-! ### Sorted release/deadline breakpoints and interval partitions -/

section Breakpoints

variable {n : ℕ} (inst : CECSPInstance n)

/-- Finite set of all distinct release times `r_j` and deadlines `\bar{d}_j`. -/
noncomputable def breakpointFinset : Finset ℝ := by
  classical
  exact (Finset.univ.image inst.r) ∪ (Finset.univ.image inst.d)

/-- Sorted strictly ascending list of distinct release times and deadlines. -/
noncomputable def breakpoints : List ℝ :=
  (inst.breakpointFinset).sort (· ≤ ·)

lemma mem_breakpointFinset_iff {x : ℝ} :
    x ∈ inst.breakpointFinset ↔ (∃ j, inst.r j = x) ∨ (∃ j, inst.d j = x) := by
  classical
  simp [breakpointFinset]

@[simp]
lemma mem_breakpoints_iff {x : ℝ} :
    x ∈ inst.breakpoints ↔ (∃ j, inst.r j = x) ∨ (∃ j, inst.d j = x) := by
  rw [breakpoints, Finset.mem_sort, mem_breakpointFinset_iff]

lemma release_mem_breakpoints (j : Fin n) : inst.r j ∈ inst.breakpoints :=
  inst.mem_breakpoints_iff.mpr (Or.inl ⟨j, rfl⟩)

lemma deadline_mem_breakpoints (j : Fin n) : inst.d j ∈ inst.breakpoints :=
  inst.mem_breakpoints_iff.mpr (Or.inr ⟨j, rfl⟩)

theorem breakpoints_sortedLT : inst.breakpoints.SortedLT :=
  inst.breakpointFinset.sortedLT_sort

theorem breakpoints_nodup : inst.breakpoints.Nodup :=
  inst.breakpoints_sortedLT.nodup

theorem breakpoints_length_le : inst.breakpoints.length ≤ 2 * n := by
  classical
  rw [breakpoints, Finset.length_sort]
  calc (inst.breakpointFinset).card
      ≤ (Finset.univ.image inst.r).card + (Finset.univ.image inst.d).card :=
        Finset.card_union_le _ _
    _ ≤ Finset.univ.card + Finset.univ.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * n := by simp [two_mul]

/-- Number of consecutive intervals formed by distinct release/deadline breakpoints (`≤ 2n - 1`). -/
noncomputable def breakpointIntervalCount : ℕ :=
  inst.breakpoints.length - 1

theorem breakpointIntervalCount_le : inst.breakpointIntervalCount ≤ 2 * n - 1 :=
  Nat.sub_le_sub_right inst.breakpoints_length_le 1

/-- Left endpoint of breakpoint interval `e`. -/
noncomputable def intervalLeft (e : Fin inst.breakpointIntervalCount) : ℝ :=
  inst.breakpoints[e.val]'(lt_of_lt_of_le e.isLt (Nat.sub_le _ _))

/-- Right endpoint of breakpoint interval `e`. -/
noncomputable def intervalRight (e : Fin inst.breakpointIntervalCount) : ℝ :=
  inst.breakpoints[e.val + 1]'(by
    have hlt := e.isLt
    simp only [breakpointIntervalCount] at hlt
    omega)

theorem intervalLeft_lt_intervalRight (e : Fin inst.breakpointIntervalCount) :
    inst.intervalLeft e < inst.intervalRight e :=
  inst.breakpoints_sortedLT.getElem_lt_getElem_of_lt (Nat.lt_succ_self e.val)

theorem intervalRight_le_intervalLeft_of_lt {e e' : Fin inst.breakpointIntervalCount}
    (h : e < e') : inst.intervalRight e ≤ inst.intervalLeft e' := by
  by_cases heq : e.val + 1 = e'.val
  · simp [intervalRight, intervalLeft, heq]
  · have hlt : e.val + 1 < e'.val := lt_of_le_of_ne h heq
    exact (inst.breakpoints_sortedLT.getElem_lt_getElem_of_lt hlt).le

theorem pairwiseDisjoint_Ico_breakpoint :
    Pairwise fun e e' : Fin inst.breakpointIntervalCount ↦
      Disjoint (Set.Ico (inst.intervalLeft e) (inst.intervalRight e))
        (Set.Ico (inst.intervalLeft e') (inst.intervalRight e')) := by
  intro e e' hne
  wlog hlt : e < e'
  · exact (this inst hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  exact Set.disjoint_left.2 fun _ hx1 hx2 ↦
    by linarith [hx1.2, hx2.1, inst.intervalRight_le_intervalLeft_of_lt hlt]

/-- Telescoping union identity for consecutive half-open intervals of a monotone list. -/
theorem biUnion_Ico_consecutive_eq {pts : List ℝ} (hm : pts.SortedLE) {a b : ℕ}
    (hab : a ≤ b) (hb : b < pts.length) :
    (⋃ (e : Fin (pts.length - 1)) (_ : a ≤ e.val ∧ e.val < b),
      Set.Ico (pts[e.val]'(lt_of_lt_of_le e.isLt (Nat.sub_le _ _)))
        (pts[e.val + 1]'(by have := e.isLt; omega))) =
      Set.Ico (pts[a]'(lt_of_le_of_lt hab hb)) (pts[b]'hb) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ico]
  constructor
  · rintro ⟨e, ⟨ha, hlt⟩, hle1, hlt2⟩
    have hae : pts[a]'(lt_of_le_of_lt hab hb) ≤
        pts[e.val]'(lt_of_lt_of_le e.isLt (Nat.sub_le _ _)) := hm.getElem_le_getElem_of_le ha
    have heb : pts[e.val + 1]'(by have := e.isLt; omega) ≤ pts[b]'hb :=
      hm.getElem_le_getElem_of_le hlt
    exact ⟨hae.trans hle1, lt_of_lt_of_le hlt2 heb⟩
  · rintro ⟨hax, hxb⟩
    let S : Finset (Fin (pts.length - 1)) :=
      Finset.univ.filter fun e ↦ a ≤ e.val ∧ e.val < b ∧
        pts[e.val]'(lt_of_lt_of_le e.isLt (Nat.sub_le _ _)) ≤ x
    have hlt_ab : a < b := by
      by_contra hle
      have heq : a = b := le_antisymm hab (not_lt.mp hle)
      subst heq
      exact not_lt_of_ge hax hxb
    have hS : S.Nonempty := ⟨⟨a, by omega⟩, by simp [S, hlt_ab, hax]⟩
    let eMax := S.max' hS
    have heMax_mem : eMax ∈ S := Finset.max'_mem S hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at heMax_mem
    refine ⟨eMax, ⟨heMax_mem.1, heMax_mem.2.1⟩, heMax_mem.2.2, ?_⟩
    by_contra hge
    have hx_ge : pts[eMax.val + 1]'(by have := eMax.isLt; omega) ≤ x := not_lt.mp hge
    by_cases hlast : eMax.val + 1 = b
    · have hx_b : pts[b]'hb ≤ x := by simp only [← hlast]; exact hx_ge
      exact not_lt_of_ge hx_b hxb
    · have hlt_next : eMax.val + 1 < b := lt_of_le_of_ne heMax_mem.2.1 hlast
      let eNext : Fin (pts.length - 1) := ⟨eMax.val + 1, by omega⟩
      have heNext_mem : eNext ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.le_succ_of_le heMax_mem.1, hlt_next, hx_ge⟩
      have hle_max := Finset.le_max' S eNext heNext_mem
      change eMax.val + 1 ≤ eMax.val at hle_max
      omega

/-- Every job window `[r_j, \bar{d}_j)` with `r_j ≤ \bar{d}_j` is the disjoint union of the
compatible consecutive breakpoint intervals `[t_s, t_e)` satisfying `r_j ≤ t_s` and
`t_e ≤ \bar{d}_j`. -/
theorem Ico_release_deadline_eq_biUnion {j : Fin n} (hrd : inst.r j ≤ inst.d j) :
    Set.Ico (inst.r j) (inst.d j) =
      ⋃ (e : Fin inst.breakpointIntervalCount)
        (_ : inst.r j ≤ inst.intervalLeft e ∧ inst.intervalRight e ≤ inst.d j),
        Set.Ico (inst.intervalLeft e) (inst.intervalRight e) := by
  have hm := inst.breakpoints_sortedLT.sortedLE
  obtain ⟨a, ha, rfl_a⟩ := List.mem_iff_getElem.mp (inst.release_mem_breakpoints j)
  obtain ⟨b, hb, rfl_b⟩ := List.mem_iff_getElem.mp (inst.deadline_mem_breakpoints j)
  have hab : a ≤ b := by
    by_contra hlt
    have hlt' : b < a := not_le.mp hlt
    have hbd : inst.breakpoints[b] < inst.breakpoints[a] :=
      inst.breakpoints_sortedLT.getElem_lt_getElem_of_lt hlt'
    linarith
  have hU := biUnion_Ico_consecutive_eq hm hab hb
  rw [← rfl_a, ← rfl_b, ← hU]
  ext x
  simp only [Set.mem_iUnion]
  refine exists_congr fun e ↦
    ⟨fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨⟨?_, ?_⟩, hx⟩, fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨⟨?_, ?_⟩, hx⟩⟩
  · exact hm.getElem_le_getElem_of_le h1
  · exact hm.getElem_le_getElem_of_le h2
  · by_contra hlt
    exact not_lt_of_ge h1 (inst.breakpoints_sortedLT.getElem_lt_getElem_of_lt (not_le.mp hlt))
  · by_contra hlt
    have hle_b : b < e.val + 1 := not_le.mp hlt
    exact not_lt_of_ge h2 (inst.breakpoints_sortedLT.getElem_lt_getElem_of_lt hle_b)

end Breakpoints

end CECSPInstance

end Papers.arxiv_2311_16177
