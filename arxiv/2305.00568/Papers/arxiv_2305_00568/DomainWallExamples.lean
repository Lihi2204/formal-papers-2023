module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Zaborniak, Ulrike Stege, "Discrete
   quadratic model QUBO solution landscapes", arXiv:2305.00568,
   https://arxiv.org/abs/2305.00568. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00568.DomainWall
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Domain-Wall Counterexamples, Corollary 4.1, and Eq. (31) Analysis

This module formalizes Corollary 4.1 (`main.tex:585-587`) and provides a complete formal analysis
of the paper's `k = 2, l = 3` matrix Eq. (31) (`main.tex:593-603`):

- **Corollary 4.1**: `dwCounterexample` (`k = 1, l = 4`, standard diagonal DQM
  `C = (-2, 2, -1, 0)`) proves `γ''_{DW} = 0 < 1 = γ*_{DW}` under the paper's strict local-minimum
  definition (`main.tex:232`), with non-optimal valid solution `(1, 1, 0)` already occupying a
  strict local minimum for every `γ > 0`.
- **Formalization Note on Eq. (31)**: `dwPaperEq31` (`k = 2, l = 3`, standard DQM realizing
  `x^T Q_3 x - 5` identically on `{0, 1}^4`) has `γ*_{DW} = 3`, exact strict-local-minimum
  threshold `5 > 3` (since optimal valid solutions `(0, 0, 1, 0)` and `(0, 0, 1, 1)` are adjacent
  and tied at `-6`), and exact weak-local-minimum threshold `-3 < 3` (recovering `main.tex:603`).
-/

public section

namespace Papers.arxiv_2305_00568

open Finset Function
open scoped BigOperators

/-! ### Corollary 4.1 (`main.tex:585-587`): `γ''_{DW} < γ*_{DW}` under strict local minima -/

/-- Global-minimum penalty threshold `γ*_{DW}` for a domain-wall QUBO-encoded DQM
(`k ≥ 1, l ≥ 3`; Eq. 9). -/
noncomputable def dwGammaStar {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 3 ≤ l) : ℝ :=
  gammaStar (dwCost M) dwPenalty (dwValidFinset_nonempty (by omega))
    (dwInvalidFinset_nonempty hk hl)

/-- Clean `k = 1, l = 4` standard diagonal DQM witnessing Corollary 4.1 under the paper's strict
local-minimum definition: `C = (-2, 2, -1, 0)` has `γ*_{DW} = 1` and `γ''_{DW} = 0`. -/
def dwCounterexample : DQM 1 4 :=
  DQM.ofDiagonal fun _ α ↦
    match α.val with
    | 0 => -2
    | 1 => 2
    | 2 => -1
    | _ => 0

theorem dwCounterexample_isStandard : dwCounterexample.IsStandard :=
  DQM.ofDiagonal_isStandard _

/-- Helper constructing a `DWVec 1 4` from three explicit Booleans `(b0, b1, b2)`. -/
def dwVec14 (b0 b1 b2 : Bool) : DWVec 1 4 :=
  fun p ↦ match p.2.val with
    | 0 => b0
    | 1 => b1
    | _ => b2

private theorem forall_dwVec14 {P : DWVec 1 4 → Prop}
    (h : ∀ b0 b1 b2 : Bool, P (dwVec14 b0 b1 b2)) (x : DWVec 1 4) : P x := by
  have heq : x = dwVec14 (x (0, 0)) (x (0, 1)) (x (0, 2)) := by
    funext ⟨i, α⟩
    fin_cases i; fin_cases α <;> rfl
  rw [heq]
  exact h _ _ _

private theorem dwPenalty_14 (x : DWVec 1 4) :
    dwPenalty x =
      (if x (0, 0) = false ∧ x (0, 1) = true then (1 : ℝ) else 0) +
      (if x (0, 1) = false ∧ x (0, 2) = true then (1 : ℝ) else 0) := by
  rw [dwPenalty_eq_sum_reg, Fin.sum_univ_one, dwRegPenalty_eq_sum_ind, Fin.sum_univ_three]
  rw [dwRegPrevBit_of_zero _ _ rfl, dwRegPrevBit_of_pos _ _ (by simp),
    dwRegPrevBit_of_pos _ _ (by simp)]
  simp

private theorem dwSubvar_14_0 (x : DWVec 1 4) :
    dwSubvar x 0 (0 : Fin 4) = 1 - bitVal (x (0, 0)) := by
  rw [dwSubvar_eq, dwPrevBit_of_zero _ _ rfl, dwCurrBit_of_lt _ _ (by decide), bitVal_true]
  rfl

private theorem dwSubvar_14_1 (x : DWVec 1 4) :
    dwSubvar x 0 (1 : Fin 4) = bitVal (x (0, 0)) - bitVal (x (0, 1)) := by
  rw [dwSubvar_eq, dwPrevBit_of_pos _ _ (by decide), dwCurrBit_of_lt _ _ (by decide)]
  rfl

private theorem dwSubvar_14_2 (x : DWVec 1 4) :
    dwSubvar x 0 (2 : Fin 4) = bitVal (x (0, 1)) - bitVal (x (0, 2)) := by
  rw [dwSubvar_eq, dwPrevBit_of_pos _ _ (by decide), dwCurrBit_of_lt _ _ (by decide)]
  rfl

private theorem dwCost_dwCounterexample (x : DWVec 1 4) :
    dwCost dwCounterexample x =
      -2 * (1 - bitVal (x (0, 0))) ^ 2 +
      2 * (bitVal (x (0, 0)) - bitVal (x (0, 1))) ^ 2 -
      (bitVal (x (0, 1)) - bitVal (x (0, 2))) ^ 2 := by
  rw [dwCounterexample, dwCost_ofDiagonal, Fin.sum_univ_one, Fin.sum_univ_four]
  rw [dwSubvar_14_0, dwSubvar_14_1, dwSubvar_14_2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

private theorem optValidCost_dwCounterexample :
    optValidCost (dwCost dwCounterexample) dwPenalty (dwValidFinset_nonempty (by omega)) = -2 := by
  refine optValidCost_eq_of_bounds _ (fun x hval ↦ ?_) ⟨dwVec14 false false false, ?_, ?_⟩
  · revert hval
    refine forall_dwVec14 (P := fun x ↦ dwPenalty x = 0 → -2 ≤ dwCost dwCounterexample x)
      (fun b0 b1 b2 ↦ ?_) x
    cases b0 <;> cases b1 <;> cases b2 <;>
      simp [dwPenalty_14, dwCost_dwCounterexample, dwVec14]
  · rw [dwPenalty_14]; simp [dwVec14]
  · rw [dwCost_dwCounterexample]; norm_num [dwVec14]

/-- For `dwCounterexample` (`k = 1, l = 4`), `γ*_{DW} = 1`. -/
theorem dwGammaStar_dwCounterexample :
    dwGammaStar dwCounterexample (by omega) (by omega) = 1 := by
  unfold dwGammaStar
  refine gammaStar_eq_of_bounds _ _ (fun x hne ↦ ?_) ⟨dwVec14 false false true, ?_, ?_⟩
  · rw [optValidCost_dwCounterexample]
    revert hne
    refine forall_dwVec14
      (P := fun x ↦ dwPenalty x ≠ 0 → (-2 - dwCost dwCounterexample x) / dwPenalty x ≤ 1)
      (fun b0 b1 b2 ↦ ?_) x
    cases b0 <;> cases b1 <;> cases b2 <;>
      simp [dwPenalty_14, dwCost_dwCounterexample, dwVec14]; norm_num
  · rw [dwPenalty_14]; simp [dwVec14]
  · rw [optValidCost_dwCounterexample, dwCost_dwCounterexample, dwPenalty_14]
    norm_num [dwVec14]

/-- For `dwCounterexample`, no valid solution is a local minimum when `γ < 0`, while for every
`γ > 0` the non-optimal valid solution `(1, 1, 0)` (cost `-1 > -2`) is already a strict local
minimum (so `γ''_{DW} = 0 < 1 = γ*_{DW}`). -/
theorem dwCounterexample_valid_threshold :
    (∀ γ : ℝ, γ < 0 →
      ∀ x_a : DWVec 1 4, IsDWValid x_a → ¬IsHammingLocalMin (dwEnergy dwCounterexample γ) x_a) ∧
    (∀ γ : ℝ, 0 < γ →
      IsDWValid (dwVec14 true true false) ∧
        optValidCost (dwCost dwCounterexample) dwPenalty (dwValidFinset_nonempty (by omega)) <
          dwCost dwCounterexample (dwVec14 true true false) ∧
        IsHammingLocalMin (dwEnergy dwCounterexample γ) (dwVec14 true true false)) := by
  constructor
  · intro γ hγ x_a hval
    have hpx : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval
    revert hpx
    refine forall_dwVec14
      (P := fun x ↦ dwPenalty x = 0 → ¬IsHammingLocalMin (dwEnergy dwCounterexample γ) x)
      (fun b0 b1 b2 ↦ ?_) x_a
    cases b0 <;> cases b1 <;> cases b2
    · intro _; refine not_isHammingLocalMin_of_lt
        (y := update (dwVec14 false false false) (0, 2) true)
        (hammingDist_update_of_ne (by decide)) ?_
      simp [dwEnergy_eq, dwCost_dwCounterexample, dwPenalty_14, dwVec14]; linarith
    · intro h; exfalso; rw [dwPenalty_14] at h; simp [dwVec14] at h
    · intro h; exfalso; rw [dwPenalty_14] at h; simp [dwVec14] at h
    · intro h; exfalso; rw [dwPenalty_14] at h; simp [dwVec14] at h
    · intro _; refine not_isHammingLocalMin_of_lt
        (y := update (dwVec14 true false false) (0, 0) false)
        (hammingDist_update_of_ne (by decide)) ?_
      simp [dwEnergy_eq, dwCost_dwCounterexample, dwPenalty_14, dwVec14]
    · intro h; exfalso; rw [dwPenalty_14] at h; simp [dwVec14] at h
    · intro _; refine not_isHammingLocalMin_of_lt
        (y := update (dwVec14 true true false) (0, 0) false)
        (hammingDist_update_of_ne (by decide)) ?_
      simp [dwEnergy_eq, dwCost_dwCounterexample, dwPenalty_14, dwVec14]; linarith
    · intro _; refine not_isHammingLocalMin_of_lt
        (y := update (dwVec14 true true true) (0, 2) false)
        (hammingDist_update_of_ne (by decide)) ?_
      simp [dwEnergy_eq, dwCost_dwCounterexample, dwPenalty_14, dwVec14]
  · intro γ hγ
    refine ⟨?_, ?_, ?_⟩
    · rw [← dwPenalty_eq_zero_iff, dwPenalty_14]; simp [dwVec14]
    · rw [optValidCost_dwCounterexample, dwCost_dwCounterexample]; norm_num [dwVec14]
    · rw [isHammingLocalMin_iff_update]
      intro ⟨i, α⟩
      fin_cases i; fin_cases α <;>
        simp [dwEnergy_eq, dwCost_dwCounterexample, dwPenalty_14, dwVec14] <;> linarith

/-- **Corollary 4.1** (unlabeled corollary after `\label{theorem 6}`, `main.tex:585-587`):
it is not true in general that `γ*_{DW} = γ''_{DW}`; specifically, there exist standard
domain-wall QUBO-encoded DQMs (such as `dwCounterexample` at `k = 1, l = 4`, with `γ''_{DW} = 0`
and `γ*_{DW} = 1`) for which `γ''_{DW} < γ*_{DW}` — every threshold `γ''` eliminating all valid
local minima satisfies `γ'' < γ*_{DW}`. -/
theorem corollary_4_1_dw_gammaDoublePrime_lt_gammaStar :
    ∃ (M : DQM 1 4), M.IsStandard ∧
      (∀ γ : ℝ, γ < 0 →
        ∀ x_a : DWVec 1 4, IsDWValid x_a → ¬IsHammingLocalMin (dwEnergy M γ) x_a) ∧
      0 < dwGammaStar M (by omega) (by omega) ∧
      (∀ γ'' : ℝ,
        (∀ γ : ℝ, γ < γ'' →
          ∀ x_a : DWVec 1 4, IsDWValid x_a → ¬IsHammingLocalMin (dwEnergy M γ) x_a) →
        γ'' < dwGammaStar M (by omega) (by omega)) := by
  refine ⟨dwCounterexample, dwCounterexample_isStandard,
    dwCounterexample_valid_threshold.1, ?_, ?_⟩
  · rw [dwGammaStar_dwCounterexample]; norm_num
  · intro γ'' hγ''
    rw [dwGammaStar_dwCounterexample]
    by_contra hge
    push Not at hge
    have ⟨hval, _, hlmin⟩ := dwCounterexample_valid_threshold.2 (1 / 2) (by norm_num)
    exact hγ'' (1 / 2) (by linarith) _ hval hlmin

/-! ### Formalization Note on the paper's Eq. (31) matrix (`k = 2, l = 3`, `main.tex:593-603`) -/

/-- Exact standard `DQM 2 3` realizing the paper's Eq. (31) cost matrix `x^T Q_3 x - 5`
(`main.tex:594-601`). -/
def dwPaperEq31 : DQM 2 3 where
  coeff i j α β :=
    match i.val, j.val, α.val, β.val with
    | 0, 0, 0, 0 => -7
    | 0, 0, 1, 1 => 1
    | 1, 1, 0, 0 => -2
    | 1, 1, 1, 1 => -2
    | 1, 1, 2, 2 => 1
    | 1, 0, 0, 0 => 4
    | 1, 0, 1, 0 => 3
    | 1, 0, 1, 1 => 2
    | 1, 0, 1, 2 => 4
    | _, _, _, _ => 0

theorem dwPaperEq31_isStandard : dwPaperEq31.IsStandard := by
  rw [DQM.isStandard_iff]
  refine ⟨fun i j α β hij ↦ ?_, fun i α β hαβ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;> simp_all [dwPaperEq31]
  · fin_cases i <;> fin_cases α <;> fin_cases β <;> simp_all [dwPaperEq31]

/-- Helper constructing a `DWVec 2 3` from four explicit Booleans `(b0, b1, b2, b3)`. -/
def dwVec23 (b0 b1 b2 b3 : Bool) : DWVec 2 3 :=
  fun p ↦ match p.1.val, p.2.val with
    | 0, 0 => b0
    | 0, 1 => b1
    | 1, 0 => b2
    | _, _ => b3

private theorem forall_dwVec23 {P : DWVec 2 3 → Prop}
    (h : ∀ b0 b1 b2 b3 : Bool, P (dwVec23 b0 b1 b2 b3)) (x : DWVec 2 3) : P x := by
  have heq : x = dwVec23 (x (0, 0)) (x (0, 1)) (x (1, 0)) (x (1, 1)) := by
    funext ⟨i, α⟩
    fin_cases i <;> fin_cases α <;> rfl
  rw [heq]
  exact h _ _ _ _

private theorem dwSubvar_23_0 (x : DWVec 2 3) (i : Fin 2) :
    dwSubvar x i (0 : Fin 3) = 1 - bitVal (x (i, 0)) := by
  rw [dwSubvar_eq, dwPrevBit_of_zero _ _ rfl, dwCurrBit_of_lt _ _ (by decide), bitVal_true]
  rfl

private theorem dwSubvar_23_1 (x : DWVec 2 3) (i : Fin 2) :
    dwSubvar x i (1 : Fin 3) = bitVal (x (i, 0)) - bitVal (x (i, 1)) := by
  rw [dwSubvar_eq, dwPrevBit_of_pos _ _ (by decide), dwCurrBit_of_lt _ _ (by decide)]
  rfl

private theorem dwSubvar_23_2 (x : DWVec 2 3) (i : Fin 2) :
    dwSubvar x i (2 : Fin 3) = bitVal (x (i, 1)) := by
  rw [dwSubvar_eq, dwPrevBit_of_pos _ _ (by decide), dwCurrBit_of_last _ _ rfl, bitVal_false,
    sub_zero]
  rfl

/-- `dwPaperEq31` reproduces the exact Eq. (31) quadratic form `x^T Q_3 x - 5` on all of
`{0, 1}^4`. -/
theorem dwCost_dwPaperEq31 (x : DWVec 2 3) :
    dwCost dwPaperEq31 x =
      4 * bitVal (x (0, 0)) + bitVal (x (0, 1)) - bitVal (x (1, 0)) - 4 * bitVal (x (1, 1)) -
      2 * bitVal (x (0, 0)) * bitVal (x (0, 1)) +
      3 * bitVal (x (0, 0)) * bitVal (x (1, 0)) +
      bitVal (x (0, 0)) * bitVal (x (1, 1)) +
      2 * bitVal (x (0, 1)) * bitVal (x (1, 0)) -
      2 * bitVal (x (0, 1)) * bitVal (x (1, 1)) +
      4 * bitVal (x (1, 0)) * bitVal (x (1, 1)) - 5 := by
  rw [dwCost_of_isStandard dwPaperEq31_isStandard]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, dwPaperEq31, Fin.val_zero, Fin.val_one,
    Fin.val_two, lt_self_iff_false, ↓reduceIte, Fin.zero_lt_one,
    not_lt_of_ge (Fin.zero_le _)]
  rw [dwSubvar_23_0, dwSubvar_23_1, dwSubvar_23_2,
    dwSubvar_23_0, dwSubvar_23_1, dwSubvar_23_2]
  cases x (0, 0) <;> cases x (0, 1) <;> cases x (1, 0) <;> cases x (1, 1) <;> norm_num

private theorem dwPenalty_23 (x : DWVec 2 3) :
    dwPenalty x =
      (if x (0, 0) = false ∧ x (0, 1) = true then (1 : ℝ) else 0) +
      (if x (1, 0) = false ∧ x (1, 1) = true then (1 : ℝ) else 0) := by
  rw [dwPenalty_eq_sum_reg, Fin.sum_univ_two, dwRegPenalty_eq_sum_ind, dwRegPenalty_eq_sum_ind,
    Fin.sum_univ_two, Fin.sum_univ_two]
  rw [dwRegPrevBit_of_zero _ _ rfl, dwRegPrevBit_of_pos _ _ (by simp),
    dwRegPrevBit_of_zero _ _ rfl, dwRegPrevBit_of_pos _ _ (by simp)]
  simp

private theorem optValidCost_dwPaperEq31 :
    optValidCost (dwCost dwPaperEq31) dwPenalty (dwValidFinset_nonempty (by omega)) = -6 := by
  refine optValidCost_eq_of_bounds _ (fun x hval ↦ ?_) ⟨dwVec23 false false true false, ?_, ?_⟩
  · revert hval
    refine forall_dwVec23 (P := fun x ↦ dwPenalty x = 0 → -6 ≤ dwCost dwPaperEq31 x)
      (fun b0 b1 b2 b3 ↦ ?_) x
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [dwPenalty_23, dwCost_dwPaperEq31, dwVec23] <;> norm_num
  · rw [dwPenalty_23]; simp [dwVec23]
  · rw [dwCost_dwPaperEq31]; norm_num [dwVec23]

/-- In Eq. (31), `γ*_{DW} = 3` (`main.tex:603`). -/
theorem dwGammaStar_dwPaperEq31 :
    dwGammaStar dwPaperEq31 (by omega) (by omega) = 3 := by
  unfold dwGammaStar
  refine gammaStar_eq_of_bounds _ _ (fun x hne ↦ ?_) ⟨dwVec23 false false false true, ?_, ?_⟩
  · rw [optValidCost_dwPaperEq31]
    revert hne
    refine forall_dwVec23
      (P := fun x ↦ dwPenalty x ≠ 0 → (-6 - dwCost dwPaperEq31 x) / dwPenalty x ≤ 3)
      (fun b0 b1 b2 b3 ↦ ?_) x
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [dwPenalty_23, dwCost_dwPaperEq31, dwVec23] <;> norm_num
  · rw [dwPenalty_23]; simp [dwVec23]
  · rw [optValidCost_dwPaperEq31, dwCost_dwPaperEq31, dwPenalty_23]
    norm_num [dwVec23]

/-- Formalization note on Eq. (31) (`main.tex:593-603`): under the paper's strict local-minimum
definition (`main.tex:232`), the two optimal valid solutions `(0, 0, 1, 0)` and `(0, 0, 1, 1)` are
adjacent with equal cost `-6`, so neither is a strict local minimum; the exact strict threshold of
Eq. (31) is `5 > 3 = γ*_{DW}` (not `-3`). -/
theorem dwPaperEq31_strict_threshold_eq_five :
    (∀ γ : ℝ, γ ≤ 5 →
      ∀ x_a : DWVec 2 3, IsDWValid x_a → ¬IsHammingLocalMin (dwEnergy dwPaperEq31 γ) x_a) ∧
    (∀ γ : ℝ, 5 < γ →
      IsDWValid (dwVec23 true true false false) ∧
        IsHammingLocalMin (dwEnergy dwPaperEq31 γ) (dwVec23 true true false false)) := by
  constructor
  · intro γ hγ x_a hval
    have hpx : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval
    revert hpx
    refine forall_dwVec23
      (P := fun x ↦ dwPenalty x = 0 → ¬IsHammingLocalMin (dwEnergy dwPaperEq31 γ) x)
      (fun b0 b1 b2 b3 ↦ ?_) x_a
    have hnot : ∀ (v : DWVec 2 3) (p : Fin 2 × Fin 2) (b : Bool),
        v p ≠ b → dwEnergy dwPaperEq31 γ (update v p b) ≤ dwEnergy dwPaperEq31 γ v →
        ¬IsHammingLocalMin (dwEnergy dwPaperEq31 γ) v :=
      fun v p b hne hle hlmin ↦
        not_le_of_gt (isHammingLocalMin_iff.mp hlmin (update v p b) (hammingDist_update_of_ne hne))
          hle
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    · intro _; exact hnot _ (1, 0) true (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23])
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro _; exact hnot _ (1, 1) true (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23])
    · intro _; exact hnot _ (1, 1) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23])
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h; norm_num at h
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro _; exact hnot _ (0, 0) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23])
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro _; exact hnot _ (0, 0) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; norm_num)
    · intro _; exact hnot _ (0, 0) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; norm_num)
    · intro _; exact hnot _ (1, 1) true (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; linarith)
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro _; exact hnot _ (1, 0) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; norm_num)
    · intro _; exact hnot _ (1, 0) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; linarith)
  · intro γ hγ
    refine ⟨by rw [← dwPenalty_eq_zero_iff, dwPenalty_23]; simp [dwVec23], ?_⟩
    rw [isHammingLocalMin_iff_update]
    intro ⟨i, α⟩
    fin_cases i <;> fin_cases α <;>
      simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23] <;> linarith

/-- Under weak (non-strict) local minima (`f(x_b) ≥ f(x_a)`), the exact threshold of Eq. (31) is
`-3 < 3 = γ*_{DW}` (attained at `(0, 0, 1, 0)`), recovering the numerical value reported on
`main.tex:603`. -/
theorem dwPaperEq31_weak_threshold_eq_neg_three :
    (∀ γ : ℝ, γ < -3 →
      ∀ x_a : DWVec 2 3, IsDWValid x_a → ¬IsWeakHammingLocalMin (dwEnergy dwPaperEq31 γ) x_a) ∧
    (∀ γ : ℝ, -3 ≤ γ →
      IsDWValid (dwVec23 false false true false) ∧
        IsWeakHammingLocalMin (dwEnergy dwPaperEq31 γ) (dwVec23 false false true false)) := by
  constructor
  · intro γ hγ x_a hval
    have hpx : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval
    revert hpx
    refine forall_dwVec23
      (P := fun x ↦ dwPenalty x = 0 → ¬IsWeakHammingLocalMin (dwEnergy dwPaperEq31 γ) x)
      (fun b0 b1 b2 b3 ↦ ?_) x_a
    have hnot : ∀ (v : DWVec 2 3) (p : Fin 2 × Fin 2) (b : Bool),
        v p ≠ b → dwEnergy dwPaperEq31 γ (update v p b) < dwEnergy dwPaperEq31 γ v →
        ¬IsWeakHammingLocalMin (dwEnergy dwPaperEq31 γ) v :=
      fun v p b hne hlt ↦ not_isWeakHammingLocalMin_of_lt (hammingDist_update_of_ne hne) hlt
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    · intro _; exact hnot _ (1, 0) true (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; norm_num)
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro _; exact hnot _ (0, 1) true (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; linarith)
    · intro _; exact hnot _ (0, 1) true (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; linarith)
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h; norm_num at h
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro _; exact hnot _ (0, 0) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23])
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro _; exact hnot _ (0, 0) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; norm_num)
    · intro _; exact hnot _ (0, 0) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; norm_num)
    · intro _; exact hnot _ (1, 1) true (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; linarith)
    · intro h; exfalso; rw [dwPenalty_23] at h; simp [dwVec23] at h
    · intro _; exact hnot _ (1, 0) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; norm_num)
    · intro _; exact hnot _ (1, 0) false (by decide)
        (by simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23]; linarith)
  · intro γ hγ
    refine ⟨by rw [← dwPenalty_eq_zero_iff, dwPenalty_23]; simp [dwVec23], ?_⟩
    rw [isWeakHammingLocalMin_iff_update]
    intro ⟨i, α⟩
    fin_cases i <;> fin_cases α <;>
      simp [dwEnergy_eq, dwCost_dwPaperEq31, dwPenalty_23, dwVec23] <;> linarith

end Papers.arxiv_2305_00568
