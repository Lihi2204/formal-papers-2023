/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "New Sampling Lower Bounds
   via the Separator", lipics-ccc-2023-26, DOI: https://doi.org/10.4230/LIPIcs.CCC.2023.26.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.DNF
public import Papers.lipics_ccc_2023_26.CMPredAndHierarchies
public import Papers.lipics_ccc_2023_26.CMPredCore
public import Papers.lipics_ccc_2023_26.Defs
public import Papers.lipics_ccc_2023_26.HierarchyCore
public import Papers.lipics_ccc_2023_26.RankAndProtocols

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling and Data-Structure Hierarchies, and Data-Structure Lower Bounds

This module formalizes the data-structure lower bounds and sampling hierarchy of Emanuele Viola's
CCC 2023 paper "New Sampling Lower Bounds via the Separator":
- `rank_dataStructure_lower_bound` and `cmPred_dataStructure_lower_bound` (Section 1.1),
- `corollary_9` (sampling hierarchy separating depth-`O(q)` forests and `poly(m)`-size DNFs from
  depth-`q` forests),
together with unconditional non-vacuity witnesses. See `HierarchyDataStructures.lean` for
`corollary_10` and `corollary_10_large_m`.
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF Cslib.Logic.PL

/-! ### 1. Exact Block-Local Formula for `cmPred` -/

/-- Exact local value of `cmPred (piMatrixOfChoice hw ch) i j` given block `b = j / L` and the
preceding block's color `prevColor`. -/
@[expose]
def cmPredAtBlock {L : ℕ} (off : ℕ) (cur : Fin L × Bool) (prevColor : Option Bool) : CMOut :=
  if cur.1.1 = off then (if cur.2 then .hatStar else .hatO)
  else if cur.1.1 < off then (if cur.2 then .star else .O)
  else match prevColor with
    | some true => .star
    | _ => .O

private theorem piMatrixOfChoice_mem_block' {r m w : ℕ} (hw : 1 ≤ w) (ch : PiBlockChoice r m w)
    (i : Fin r) (b : Fin (m / w ^ (i.1 + 1))) (hdiv : w ^ (i.1 + 1) ∣ m) :
    let L := w ^ (i.1 + 1)
    let pos := (ch i b).1.1
    ∃ hj : b.1 * L + pos < m,
      piMatrixOfChoice hw ch i ⟨b.1 * L + pos, hj⟩ =
        if (ch i b).2 then .hatStar else .hatO := by
  intro L pos
  have hL : 0 < L := pow_pos (by omega) _
  have hmul : (m / L) * L = m := Nat.div_mul_cancel hdiv
  have hj : b.1 * L + pos < m := by
    calc b.1 * L + pos < b.1 * L + L := Nat.add_lt_add_left (ch i b).1.2 _
      _ = (b.1 + 1) * L := by ring
      _ ≤ (m / L) * L := Nat.mul_le_mul_right L b.2
      _ = m := hmul
  refine ⟨hj, ?_⟩
  have hdiv_j : (b.1 * L + pos) / L = b.1 := by
    rw [Nat.mul_comm b.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt (ch i b).1.2, add_zero]
  have hmod_j : (b.1 * L + pos) % L = pos := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (ch i b).1.2]
  have hb_lt : (b.1 * L + pos) / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := by
    change (b.1 * L + pos) / L < m / L
    rw [hdiv_j]; exact b.2
  rw [piMatrixOfChoice_apply_lt hw ch i ⟨b.1 * L + pos, hj⟩ hb_lt]
  have hfin : (⟨(b.1 * L + pos) / w ^ (i.1 + 1), hb_lt⟩ : Fin (m / w ^ (i.1 + 1))) = b :=
    Fin.ext hdiv_j
  rw [hfin]
  change (if (ch i b).1.1 = (b.1 * L + pos) % L then _ else _) = _
  rw [hmod_j]
  simp [pos]

theorem cmPred_piMatrixOfChoice_eq_cmPredAtBlock
    {r m w : ℕ} (hw : 1 ≤ w) (i : Fin r) (hdiv : w ^ (i.1 + 1) ∣ m)
    (ch : PiBlockChoice r m w) (j : Fin m) :
    let L := w ^ (i.1 + 1)
    let hbj_lt : j.1 / L < m / L := Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_div_cancel' hdiv]; exact j.2)
    let b : Fin (m / L) := ⟨j.1 / L, hbj_lt⟩
    let prevColor : Option Bool :=
      if h0 : 0 < j.1 / L then
        some (ch i ⟨j.1 / L - 1, (Nat.sub_le _ _).trans_lt hbj_lt⟩).2
      else none
    cmPred (piMatrixOfChoice hw ch) i j =
      cmPredAtBlock (j.1 % L) (ch i b) prevColor := by
  intro L hbj_lt b prevColor
  have hL_pos : 0 < L := pow_pos (by omega) _
  let M := piMatrixOfChoice hw ch
  let pos_b := b.1 * L + (ch i b).1.1
  have hpos_b_mem := piMatrixOfChoice_mem_block' hw ch i b hdiv
  have hdiv_mod : b.1 * L + j.1 % L = j.1 := by
    have h1 := Nat.div_add_mod j.1 L
    change L * b.1 + j.1 % L = j.1 at h1
    linarith [mul_comm L b.1]
  by_cases hle : (ch i b).1.1 ≤ j.1 % L
  · rcases eq_or_lt_of_le hle with heq | hlt
    · have hj_fin : j = ⟨pos_b, hpos_b_mem.1⟩ := Fin.ext (by
        change j.1 = b.1 * L + (ch i b).1.1; omega)
      rw [hj_fin]
      have hM := hpos_b_mem.2
      change piMatrixOfChoice hw ch i ⟨pos_b, hpos_b_mem.1⟩ =
        if (ch i b).2 then .hatStar else .hatO at hM
      have heq_mod : (ch i b).1.1 = j.1 % L := heq
      have hmod_pos : (⟨pos_b, hpos_b_mem.1⟩ : Fin m).1 % L = j.1 % L := by
        rw [show (⟨pos_b, hpos_b_mem.1⟩ : Fin m).1 = j.1 from congrArg Fin.val hj_fin.symm]
      dsimp only [cmPredAtBlock]
      rw [hmod_pos, ite_eq_left heq_mod]
      cases hcb : (ch i b).2
      · rw [hcb, ite_eq_right (by decide)] at hM
        rw [cmPred_of_hatO _ _ _ hM]
        simp
      · rw [hcb, ite_eq_left rfl] at hM
        rw [cmPred_of_hatStar _ _ _ hM]
        simp
    · have hj_dash : M i j = .dash := by
        have hlt' : j.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := hbj_lt
        change piMatrixOfChoice hw ch i j = .dash
        rw [piMatrixOfChoice_apply_lt hw ch i j hlt']
        have hfin_b : (⟨j.1 / w ^ (i.1 + 1), hlt'⟩ : Fin (m / w ^ (i.1 + 1))) = b := rfl
        rw [hfin_b]
        have hne : (ch i b).1.1 ≠ j.1 % w ^ (i.1 + 1) := by
          change (ch i b).1.1 ≠ j.1 % L; omega
        rw [ite_eq_right hne]
      let S := Finset.univ.filter fun j' : Fin m => j' < j ∧ M i j' ≠ .dash
      have hpos_lt_j : (⟨pos_b, hpos_b_mem.1⟩ : Fin m) < j := by
        change pos_b < j.1
        dsimp [pos_b]; omega
      have hS_ne : S.Nonempty := ⟨⟨pos_b, hpos_b_mem.1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hpos_lt_j, by
          have hM := hpos_b_mem.2
          change M i ⟨pos_b, hpos_b_mem.1⟩ = _ at hM
          rw [hM]; split_ifs <;> simp⟩⟩
      have hmax : S.max' hS_ne = ⟨pos_b, hpos_b_mem.1⟩ := by
        refine le_antisymm ?_ (Finset.le_max' S _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hpos_lt_j, by
            have hM := hpos_b_mem.2
            change M i ⟨pos_b, hpos_b_mem.1⟩ = _ at hM
            rw [hM]; split_ifs <;> simp⟩))
        refine Finset.max'_le S hS_ne _ fun j' hj' => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        change j'.1 ≤ pos_b
        by_contra hgt
        push Not at hgt
        have hj'_ge : b.1 * L ≤ j'.1 := le_trans (Nat.le_add_right _ _) hgt.le
        have hj'_lt_next : j'.1 < (b.1 + 1) * L := by
          have : j.1 < (b.1 + 1) * L := by
            rw [← hdiv_mod, add_mul, one_mul]
            exact Nat.add_lt_add_left (Nat.mod_lt _ hL_pos) _
          exact lt_of_lt_of_le hj'.1 this.le
        have hj'_div : j'.1 / L = b.1 :=
          Nat.div_eq_of_lt_le hj'_ge (by linarith)
        have hdiv_lt' : j'.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := by
          change j'.1 / L < m / L; rw [hj'_div]; exact b.2
        have hM_j' : M i j' =
            if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).1.1 = j'.1 % w ^ (i.1 + 1) then
              (if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).2 then .hatStar else .hatO)
            else .dash :=
          piMatrixOfChoice_apply_lt hw ch i j' hdiv_lt'
        rw [hM_j'] at hj'
        have hfin' : (⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩ : Fin (m / w ^ (i.1 + 1))) = b :=
          Fin.ext hj'_div
        rw [hfin'] at hj'
        by_cases hmod_eq : (ch i b).1.1 = j'.1 % w ^ (i.1 + 1)
        · have hmod := Nat.div_add_mod j'.1 L
          change L * (j'.1 / L) + j'.1 % w ^ (i.1 + 1) = j'.1 at hmod
          rw [hj'_div, ← hmod_eq, mul_comm L b.1] at hmod
          omega
        · rw [ite_eq_right hmod_eq] at hj'
          exact hj'.2 rfl
      rw [cmPred_of_dash _ i j hj_dash]
      dsimp only [cmPredAtBlock]
      rw [dite_eq_left hS_ne, hmax]
      have hM := hpos_b_mem.2
      change M i ⟨pos_b, hpos_b_mem.1⟩ =
        if (ch i b).2 then .hatStar else .hatO at hM
      rw [hM, ite_eq_right (ne_of_lt hlt), ite_eq_left hlt]
      cases hcb : (ch i b).2 <;> simp
  · have hlt_mod : j.1 % L < (ch i b).1.1 := Nat.lt_of_not_ge hle
    have hj_dash : M i j = .dash := by
      have hlt' : j.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := hbj_lt
      change piMatrixOfChoice hw ch i j = .dash
      rw [piMatrixOfChoice_apply_lt hw ch i j hlt']
      have hfin_b : (⟨j.1 / w ^ (i.1 + 1), hlt'⟩ : Fin (m / w ^ (i.1 + 1))) = b := rfl
      rw [hfin_b]
      have hne : (ch i b).1.1 ≠ j.1 % w ^ (i.1 + 1) := by
        change (ch i b).1.1 ≠ j.1 % L; omega
      rw [ite_eq_right hne]
    rw [cmPred_of_dash _ i j hj_dash]
    dsimp only [cmPredAtBlock]
    rw [ite_eq_right (ne_of_gt hlt_mod), ite_eq_right (not_lt.mpr (le_of_lt hlt_mod))]
    by_cases h0 : 0 < j.1 / L
    · have hprev_eq : prevColor =
          some (ch i ⟨j.1 / L - 1, (Nat.sub_le _ _).trans_lt hbj_lt⟩).2 := dite_eq_left h0
      rw [hprev_eq]
      let b_prev : Fin (m / L) := ⟨j.1 / L - 1, by omega⟩
      let pos_prev := b_prev.1 * L + (ch i b_prev).1.1
      have hpos_prev_mem := piMatrixOfChoice_mem_block' hw ch i b_prev hdiv
      have hlt_prev : (⟨pos_prev, hpos_prev_mem.1⟩ : Fin m) < j := by
        change b_prev.1 * L + (ch i b_prev).1.1 < j.1
        calc b_prev.1 * L + (ch i b_prev).1.1
          _ < b_prev.1 * L + L := Nat.add_lt_add_left (ch i b_prev).1.2 _
          _ = (b_prev.1 + 1) * L := by ring
          _ = (j.1 / L) * L := by congr 1; simp [b_prev]; omega
          _ ≤ j.1 := Nat.div_mul_le_self j.1 L
      have hmem_prev : M i ⟨pos_prev, hpos_prev_mem.1⟩ ≠ .dash := by
        have hM := hpos_prev_mem.2
        change M i ⟨pos_prev, hpos_prev_mem.1⟩ = _ at hM
        rw [hM]; split_ifs <;> simp
      let S := Finset.univ.filter fun j' : Fin m => j' < j ∧ M i j' ≠ .dash
      have hS_ne : S.Nonempty := ⟨⟨pos_prev, hpos_prev_mem.1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt_prev, hmem_prev⟩⟩
      have hmax : S.max' hS_ne = ⟨pos_prev, hpos_prev_mem.1⟩ := by
        refine le_antisymm ?_ (Finset.le_max' S _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hlt_prev, hmem_prev⟩))
        refine Finset.max'_le S hS_ne _ fun j' hj' => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        change j'.1 ≤ pos_prev
        by_contra hgt
        push Not at hgt
        have hj'_ge_b : b.1 * L ≤ j'.1 := by
          by_contra hlt_b
          push Not at hlt_b
          have hj'_ge_prev : b_prev.1 * L ≤ j'.1 := le_trans (Nat.le_add_right _ _) hgt.le
          have hj'_div : j'.1 / L = b_prev.1 := by
            have h1 : b_prev.1 * L + L = b.1 * L := by
              dsimp only [b_prev, b]
              rw [← Nat.succ_mul]
              congr 1
              omega
            exact Nat.div_eq_of_lt_le hj'_ge_prev (by rw [add_mul, one_mul, h1]; exact hlt_b)
          have hdiv_lt' : j'.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := by
            change j'.1 / L < m / L; rw [hj'_div]; exact b_prev.2
          have hM_j' : M i j' =
              if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).1.1 = j'.1 % w ^ (i.1 + 1) then
                (if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).2 then .hatStar else .hatO)
              else .dash :=
            piMatrixOfChoice_apply_lt hw ch i j' hdiv_lt'
          rw [hM_j'] at hj'
          have hfin' : (⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩ : Fin (m / w ^ (i.1 + 1))) = b_prev :=
            Fin.ext hj'_div
          rw [hfin'] at hj'
          by_cases hmod_eq : (ch i b_prev).1.1 = j'.1 % w ^ (i.1 + 1)
          · have hmod := Nat.div_add_mod j'.1 L
            change L * (j'.1 / L) + j'.1 % w ^ (i.1 + 1) = j'.1 at hmod
            rw [hj'_div, ← hmod_eq, mul_comm L b_prev.1] at hmod
            omega
          · rw [ite_eq_right hmod_eq] at hj'
            exact hj'.2 rfl
        have hj'_div : j'.1 / L = b.1 := by
          have hj'_lt : j'.1 < (b.1 + 1) * L := by
            have : j.1 < (b.1 + 1) * L := by
              rw [← hdiv_mod, add_mul, one_mul]
              exact Nat.add_lt_add_left (Nat.mod_lt _ hL_pos) _
            exact lt_of_lt_of_le hj'.1 this.le
          exact Nat.div_eq_of_lt_le hj'_ge_b hj'_lt
        have hdiv_lt' : j'.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := by
          change j'.1 / L < m / L; rw [hj'_div]; exact b.2
        have hM_j' : M i j' =
            if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).1.1 = j'.1 % w ^ (i.1 + 1) then
              (if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).2 then .hatStar else .hatO)
            else .dash :=
          piMatrixOfChoice_apply_lt hw ch i j' hdiv_lt'
        rw [hM_j'] at hj'
        have hfin' : (⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩ : Fin (m / w ^ (i.1 + 1))) = b :=
          Fin.ext hj'_div
        rw [hfin'] at hj'
        by_cases hmod_eq : (ch i b).1.1 = j'.1 % w ^ (i.1 + 1)
        · have hmod := Nat.div_add_mod j'.1 L
          change L * (j'.1 / L) + j'.1 % w ^ (i.1 + 1) = j'.1 at hmod
          rw [hj'_div, ← hmod_eq, mul_comm L b.1] at hmod
          have hj'_lt_j : j'.1 < j.1 := hj'.1
          omega
        · rw [ite_eq_right hmod_eq] at hj'
          exact hj'.2 rfl
      rw [dite_eq_left hS_ne, hmax]
      have hM := hpos_prev_mem.2
      change M i ⟨pos_prev, hpos_prev_mem.1⟩ =
        if (ch i b_prev).2 then .hatStar else .hatO at hM
      rw [hM]
      cases hcb : (ch i b_prev).2 <;> simp
    · have hprev_eq : prevColor = none := dite_eq_right h0
      rw [hprev_eq]
      have hzero : j.1 / L = 0 := Nat.eq_zero_of_not_pos h0
      have hj_lt_L : j.1 < L := (Nat.div_eq_zero_iff_lt hL_pos).mp hzero
      have hS_empty :
          ¬ (Finset.univ.filter fun j' : Fin m => j' < j ∧ M i j' ≠ .dash).Nonempty := by
        rintro ⟨j', hj'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        have hj'_lt_L : j'.1 < L := lt_of_lt_of_le hj'.1 hj_lt_L.le
        have hj'_div : j'.1 / L = 0 := Nat.div_eq_of_lt hj'_lt_L
        have hj'_mod : j'.1 % L = j'.1 := Nat.mod_eq_of_lt hj'_lt_L
        have hb0_eq : b = ⟨0, hzero ▸ hbj_lt⟩ := Fin.ext hzero
        have hj_mod : j.1 % L = j.1 := Nat.mod_eq_of_lt hj_lt_L
        have hdiv_lt' : j'.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := by
          change j'.1 / L < m / L; rw [hj'_div, ← hzero]; exact hbj_lt
        have hM_j' : M i j' =
            if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).1.1 = j'.1 % w ^ (i.1 + 1) then
              (if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).2 then .hatStar else .hatO)
            else .dash :=
          piMatrixOfChoice_apply_lt hw ch i j' hdiv_lt'
        rw [hM_j'] at hj'
        have hfin' : (⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩ : Fin (m / w ^ (i.1 + 1))) = b := by
          apply Fin.ext
          change j'.1 / w ^ (i.1 + 1) = b.1
          rw [show w ^ (i.1 + 1) = L from rfl, hj'_div, ← hzero]
        rw [hfin'] at hj'
        by_cases hmod_eq : (ch i b).1.1 = j'.1 % w ^ (i.1 + 1)
        · change (ch i b).1.1 = j'.1 % L at hmod_eq
          have : j'.1 < j.1 := hj'.1
          omega
        · rw [ite_eq_right hmod_eq] at hj'
          exact hj'.2 rfl
      rw [dite_eq_right hS_empty]

/-! ### 2. Word-Size Lifting and Bit-Level Local Evaluation -/

/-- Lift a decision tree over `Word w` to `Word w'` when `w ≤ w'` by reading the first `w` bits
of each probed word. -/
def dtreeLiftWord {I : Type*} {w w' : ℕ} (hw : w ≤ w') {Out : Type*} :
    DTree I (Word w) Out → DTree I (Word w') Out
  | .leaf o => .leaf o
  | .node addr br =>
    .node addr fun word' => dtreeLiftWord hw (br fun j => word' ⟨j.1, lt_of_lt_of_le j.2 hw⟩)

theorem dtreeLiftWord_depth_le {I : Type*} {w w' : ℕ} (hw : w ≤ w') {Out : Type*}
    (t : DTree I (Word w) Out) : (dtreeLiftWord hw t).depth ≤ t.depth := by
  induction t with
  | leaf o => simp [dtreeLiftWord]
  | node addr br ih =>
    simp only [dtreeLiftWord, DTree.depth_node]
    refine Nat.add_le_add_left (Finset.sup_le fun word' _ => ?_) 1
    exact (ih _).trans (Finset.le_sup (f := fun u => (br u).depth) (Finset.mem_univ _))

theorem dtreeLiftWord_eval {I : Type*} {w w' : ℕ} (hw : w ≤ w') {Out : Type*}
    (t : DTree I (Word w) Out) (x' : I → Word w') :
    (dtreeLiftWord hw t).eval x' =
      t.eval (fun addr j => x' addr ⟨j.1, lt_of_lt_of_le j.2 hw⟩) := by
  induction t with
  | leaf o => simp [dtreeLiftWord]
  | node addr br ih =>
    simp only [dtreeLiftWord, DTree.eval_node]
    exact ih _

theorem dtreeLiftWord_maxCoord_le {w w' : ℕ} (hw : w ≤ w') {Out : Type*}
    (t : DTree ℕ (Word w) Out) :
    dtreeMaxCoord (dtreeLiftWord hw t) ≤ dtreeMaxCoord t := by
  induction t with
  | leaf o => simp [dtreeLiftWord]
  | node addr br ih =>
    simp only [dtreeLiftWord, dtreeMaxCoord_node, max_le_iff]
    refine ⟨le_max_left _ _, Finset.sup_le fun word' _ => ?_⟩
    exact (ih _).trans ((Finset.le_sup (f := fun u => dtreeMaxCoord (br u))
      (Finset.mem_univ _)).trans (le_max_right _ _))

/-- Lift a depth-`q` forest with word size `w` to word size `w' ≥ w` with identical output
distribution. -/
def DepthQForest.liftWord {m w w' q : ℕ} {Out : Type*} (hw : w ≤ w')
    (f : DepthQForest m w Out q) : DepthQForest m w' Out q where
  trees i := dtreeLiftWord hw (f.trees i)
  depth_le i := (dtreeLiftWord_depth_le hw (f.trees i)).trans (f.depth_le i)

theorem DepthQForest.liftWord_outputPMF {m w w' q : ℕ} {Out : Type*}
    (hw : w ≤ w') (f : DepthQForest m w Out q) :
    (f.liftWord hw).outputPMF = f.outputPMF := by
  let s : ℕ := max f.supportBound (f.liftWord hw).supportBound
  have hs1 : f.supportBound ≤ s := le_max_left _ _
  have hs2 : (f.liftWord hw).supportBound ≤ s := le_max_right _ _
  rw [(f.liftWord hw).outputPMF_eq_map_uniform hs2, f.outputPMF_eq_map_uniform hs1]
  let trunc : (Fin s → Word w') → (Fin s → Word w) :=
    fun x' i j => x' i ⟨j.1, lt_of_lt_of_le j.2 hw⟩
  have htrunc_unif : (uniformOfFintype (Fin s → Word w')).map trunc =
      uniformOfFintype (Fin s → Word w) := by
    let splitEquiv : (Fin s → Word w') ≃ (Fin s → Word w) × (Fin s → Fin (w' - w) → Bool) :=
      { toFun := fun x' =>
          (trunc x', fun i j => x' i ⟨w + j.1, by omega⟩)
        invFun := fun p i j =>
          if hj : j.1 < w then p.1 i ⟨j.1, hj⟩ else p.2 i ⟨j.1 - w, by omega⟩
        left_inv := fun x' => by
          funext i j
          by_cases hj : j.1 < w
          · simp [trunc, hj]
          · simp only [hj, ↓reduceDIte]
            exact congrArg (x' i) (Fin.ext (by dsimp; omega))
        right_inv := fun p => by
          ext1
          · funext i j; simp [trunc, j.2]
          · funext i j
            have hnot : ¬ w + j.1 < w := by omega
            simp only [hnot, ↓reduceDIte]
            exact congrArg (p.2 i) (Fin.ext (by dsimp; omega)) }
    have hfst : (uniformOfFintype ((Fin s → Word w) × (Fin s → Fin (w' - w) → Bool))).map Prod.fst =
        uniformOfFintype (Fin s → Word w) := by
      ext a
      rw [PMF.map_apply, uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type]
      dsimp only
      trans ∑ x : Fin s → Word w,
        (if a = x then (Fintype.card (Fin s → Fin (w' - w) → Bool) : ENNReal) *
          ((Fintype.card ((Fin s → Word w) × (Fin s → Fin (w' - w) → Bool)) : ENNReal)⁻¹)
        else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hax : a = x
        · simp [hax, uniformOfFintype_apply]
        · simp [hax]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, Fintype.card_prod, Nat.cast_mul]
      rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm,
        ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), mul_one]
    have heq : trunc = Prod.fst ∘ splitEquiv := rfl
    rw [heq, ← PMF.map_comp, uniformOfFintype_map_equiv splitEquiv, hfst]
  have heval : (fun x' : Fin s → Word w' =>
      (f.liftWord hw).eval (extendFin (fun _ => false) x')) =
      fun x' : Fin s → Word w' => f.eval (extendFin (fun _ => false) (trunc x')) := by
    funext x' i
    simp only [DepthQForest.liftWord, DepthQForest.eval_apply, dtreeLiftWord_eval]
    congr 1
    funext addr j
    by_cases ha : addr < s
    · simp [extendFin_lt _ _ ha, trunc]
    · simp [extendFin_ge _ _ (Nat.le_of_not_lt ha)]
  rw [heval, ← htrunc_unif, PMF.map_comp]
  rfl

/-- List of bit indices in `Fin (piTotalBits r m' k)` needed to evaluate row `i` at column `j`
for `w' = 2 ^ k`. -/
def cmPredRowBitAddrs (r m' k : ℕ) (i : Fin r) (j : Fin m')
    (hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1) :
    List (Fin (piTotalBits r m' k)) :=
  let b : Fin (rowNumBlocks m' k i.1) := ⟨j.1 / (2 ^ k) ^ (i.1 + 1), hb⟩
  let curAddrs := (List.finRange (blockBitWidth k i.1)).map fun t =>
    ⟨blockBitStart m' k i.1 b.1 + t.1, blockBitStart_add_lt i b t⟩
  if h0 : 0 < b.1 then
    let b_prev : Fin (rowNumBlocks m' k i.1) := ⟨b.1 - 1, by omega⟩
    let prevAddr : Fin (piTotalBits r m' k) :=
      ⟨blockBitStart m' k i.1 b_prev.1 + (i.1 + 1) * k,
        blockBitStart_add_lt i b_prev ⟨(i.1 + 1) * k, by rw [blockBitWidth_eq]; omega⟩⟩
    prevAddr :: curAddrs
  else curAddrs

theorem cmPredRowBitAddrs_length_le (r m' k : ℕ) (i : Fin r) (j : Fin m')
    (hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1) :
    (cmPredRowBitAddrs r m' k i j hb).length ≤ (i.1 + 1) * k + 2 := by
  dsimp only [cmPredRowBitAddrs]
  split_ifs <;> simp [blockBitWidth_eq]

/-- Evaluate row `i`, column `j` of `cmPred (piMatrixOfChoice _ (bitsToPiChoice r m' k bits))`
reading only the bits in `cmPredRowBitAddrs`. -/
def cmPredRowFromBits (r m' k : ℕ) (i : Fin r) (j : Fin m')
    (hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1)
    (bits : Fin (piTotalBits r m' k) → Bool) : CMOut :=
  let L := (2 ^ k) ^ (i.1 + 1)
  let b : Fin (rowNumBlocks m' k i.1) := ⟨j.1 / L, hb⟩
  let ch := bitsToPiChoice r m' k bits
  let prevColor : Option Bool :=
    if _h0 : 0 < j.1 / L then
      some (ch i ⟨j.1 / L - 1, (Nat.sub_le _ _).trans_lt hb⟩).2
    else none
  cmPredAtBlock (j.1 % L) (ch i b) prevColor

theorem cmPredRowFromBits_eq (r m' k : ℕ) (hdiv : (2 ^ k) ^ r ∣ m')
    (i : Fin r) (j : Fin m') (bits : Fin (piTotalBits r m' k) → Bool) :
    let hdiv_i : (2 ^ k) ^ (i.1 + 1) ∣ m' :=
      dvd_trans (pow_dvd_pow (2 ^ k) (Nat.succ_le_of_lt i.2)) hdiv
    let hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1 :=
      Nat.div_lt_of_lt_mul (by
        rw [rowNumBlocks_eq, Nat.mul_div_cancel' hdiv_i]; exact j.2)
    cmPredRowFromBits r m' k i j hb bits =
      cmPred (piMatrixOfChoice (Nat.one_le_pow k 2 (by norm_num))
        (bitsToPiChoice r m' k bits)) i j := by
  intro hdiv_i hb
  exact (cmPred_piMatrixOfChoice_eq_cmPredAtBlock (Nat.one_le_pow k 2 (by norm_num))
    i hdiv_i (bitsToPiChoice r m' k bits) j).symm

theorem cmPredRowFromBits_congr (r m' k : ℕ) (i : Fin r) (j : Fin m')
    (hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1)
    {bits₁ bits₂ : Fin (piTotalBits r m' k) → Bool}
    (hagree : ∀ a ∈ cmPredRowBitAddrs r m' k i j hb, bits₁ a = bits₂ a) :
    cmPredRowFromBits r m' k i j hb bits₁ = cmPredRowFromBits r m' k i j hb bits₂ := by
  let b : Fin (rowNumBlocks m' k i.1) := ⟨j.1 / (2 ^ k) ^ (i.1 + 1), hb⟩
  have hcur_eq : bitsToPiChoice r m' k bits₁ i b = bitsToPiChoice r m' k bits₂ i b := by
    refine bitsToPiChoice_congr r m' k i b (fun t => ?_) ?_
    · refine hagree _ ?_
      dsimp only [cmPredRowBitAddrs]
      have hmem : (⟨blockBitStart m' k i.1 b.1 + t.1,
          blockBitStart_add_lt i b ⟨t.1, by rw [blockBitWidth_eq]; omega⟩⟩ :
            Fin (piTotalBits r m' k)) ∈
          (List.finRange (blockBitWidth k i.1)).map (fun t' =>
            ⟨blockBitStart m' k i.1 b.1 + t'.1, blockBitStart_add_lt i b t'⟩) := by
        refine List.mem_map.mpr
          ⟨⟨t.1, by rw [blockBitWidth_eq]; omega⟩, List.mem_finRange _, rfl⟩
      dsimp only [b] at hmem
      split_ifs
      · exact List.mem_cons_of_mem _ hmem
      · exact hmem
    · refine hagree _ ?_
      dsimp only [cmPredRowBitAddrs]
      have hmem : (⟨blockBitStart m' k i.1 b.1 + (i.1 + 1) * k,
          blockBitStart_add_lt i b ⟨(i.1 + 1) * k, by rw [blockBitWidth_eq]; omega⟩⟩ :
            Fin (piTotalBits r m' k)) ∈
          (List.finRange (blockBitWidth k i.1)).map (fun t' =>
            ⟨blockBitStart m' k i.1 b.1 + t'.1, blockBitStart_add_lt i b t'⟩) := by
        refine List.mem_map.mpr
          ⟨⟨(i.1 + 1) * k, by rw [blockBitWidth_eq]; omega⟩, List.mem_finRange _, rfl⟩
      dsimp only [b] at hmem
      split_ifs
      · exact List.mem_cons_of_mem _ hmem
      · exact hmem
  have hprev_eq : (if _h0 : 0 < j.1 / (2 ^ k) ^ (i.1 + 1) then
        some (bitsToPiChoice r m' k bits₁ i
          ⟨j.1 / (2 ^ k) ^ (i.1 + 1) - 1, (Nat.sub_le _ _).trans_lt hb⟩).2
      else none) =
      if _h0 : 0 < j.1 / (2 ^ k) ^ (i.1 + 1) then
        some (bitsToPiChoice r m' k bits₂ i
          ⟨j.1 / (2 ^ k) ^ (i.1 + 1) - 1, (Nat.sub_le _ _).trans_lt hb⟩).2
      else none := by
    by_cases h0 : 0 < j.1 / (2 ^ k) ^ (i.1 + 1)
    · rw [dite_eq_left h0, dite_eq_left h0]
      congr 1
      refine bitsToPiChoice_snd_congr r m' k i
        ⟨j.1 / (2 ^ k) ^ (i.1 + 1) - 1, (Nat.sub_le _ _).trans_lt hb⟩ (hagree _ ?_)
      dsimp only [cmPredRowBitAddrs]
      rw [dite_eq_left h0]
      simp
    · rw [dite_eq_right h0, dite_eq_right h0]
  dsimp only [cmPredRowFromBits]
  rw [hcur_eq, hprev_eq]

/-- Read bit `idx` from a `Word w` oracle `x : ℕ → Word w`. -/
def readBitFromWords (w : ℕ) (hw : 1 ≤ w) (x : ℕ → Word w) (idx : ℕ) : Bool :=
  x (idx / w) ⟨idx % w, Nat.mod_lt idx hw⟩

/-- Semantic characterization of `readBitFromWords`. -/
theorem readBitFromWords_eq (w : ℕ) (hw : 1 ≤ w) (x : ℕ → Word w) (idx : ℕ) :
    readBitFromWords w hw x idx = x (idx / w) ⟨idx % w, Nat.mod_lt idx hw⟩ := by
  unfold readBitFromWords
  rfl

theorem readBitFromWords_packBits {N w : ℕ} (hw : 1 ≤ w) (bits : Fin N → Bool) (idx : Fin N) :
    readBitFromWords w hw (extendFin (fun _ => false) (packBits bits)) idx.1 = bits idx := by
  have hdiv_lt : idx.1 / w < (N + w - 1) / w :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.2 (by
      rw [Nat.mul_comm]; exact le_mul_ceil_div N w hw))
  rw [readBitFromWords_eq, extendFin_lt _ _ hdiv_lt, packBits_apply]
  have hdiv_mod : (idx.1 / w) * w + idx.1 % w = idx.1 := by
    have := Nat.div_add_mod idx.1 w
    linarith [mul_comm w (idx.1 / w)]
  rw [dite_eq_left (by rw [hdiv_mod]; exact idx.2)]
  congr 1
  exact Fin.ext hdiv_mod

/-- List of at most `3` word addresses covering `cmPredRowBitAddrs` when `k * r ≤ w`. -/
def cmPredRowWordAddrs (r m' k w : ℕ) (i : Fin r) (j : Fin m')
    (_hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1) : List ℕ :=
  let b := j.1 / (2 ^ k) ^ (i.1 + 1)
  let sCur := blockBitStart m' k i.1 b
  if 0 < b then
    let sPrev := blockBitStart m' k i.1 (b - 1) + (i.1 + 1) * k
    [sCur / w, sCur / w + 1, sPrev / w]
  else
    [sCur / w, sCur / w + 1]

theorem cmPredRowWordAddrs_length_le (r m' k w : ℕ) (i : Fin r) (j : Fin m')
    (hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1) :
    (cmPredRowWordAddrs r m' k w i j hb).length ≤ 3 := by
  dsimp only [cmPredRowWordAddrs]
  split_ifs <;> simp

theorem cmPredRowWordAddrs_covers (r m' k w : ℕ) (hw : 1 ≤ w) (hkr : r * k ≤ w)
    (i : Fin r) (j : Fin m') (hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1)
    {a : Fin (piTotalBits r m' k)} (ha : a ∈ cmPredRowBitAddrs r m' k i j hb) :
    a.1 / w ∈ cmPredRowWordAddrs r m' k w i j hb := by
  let b := j.1 / (2 ^ k) ^ (i.1 + 1)
  let sCur := blockBitStart m' k i.1 b
  have hB_le : blockBitWidth k i.1 ≤ w + 1 := by
    have hi : i.1 + 1 ≤ r := i.2
    have hmul : (i.1 + 1) * k ≤ r * k := Nat.mul_le_mul_right k hi
    rw [blockBitWidth_eq]; omega
  have hcur_mem : ∀ t : Fin (blockBitWidth k i.1),
      (sCur + t.1) / w ∈ [sCur / w, sCur / w + 1] := fun t => by
    have hge : sCur / w ≤ (sCur + t.1) / w := Nat.div_le_div_right (Nat.le_add_right _ _)
    have hlt : (sCur + t.1) / w < sCur / w + 2 := by
      rw [Nat.div_lt_iff_lt_mul hw]
      have h1 : sCur < (sCur / w + 1) * w := by
        have := Nat.div_add_mod sCur w
        have := Nat.mod_lt sCur hw
        rw [add_mul, one_mul]; linarith [mul_comm w (sCur / w)]
      have h2 : t.1 ≤ w := by have := t.2; omega
      rw [show sCur / w + 2 = (sCur / w + 1) + 1 by omega, add_mul, one_mul]
      omega
    simp only [List.mem_cons]
    omega
  dsimp only [cmPredRowBitAddrs, cmPredRowWordAddrs] at ha ⊢
  split_ifs at ha with h0
  · simp only [List.mem_cons, List.mem_map, List.mem_finRange] at ha
    rw [ite_eq_left h0]
    rcases ha with rfl | ⟨t, _, rfl⟩
    · simp
    · have ht := hcur_mem t
      simp only [List.mem_cons] at ht ⊢
      rcases ht with h | h | h
      · left; exact h
      · right; left; exact h
      · simp at h
  · simp only [List.mem_map, List.mem_finRange] at ha
    rw [ite_eq_right h0]
    rcases ha with ⟨t, _, rfl⟩
    exact hcur_mem t

/-- All `Word w` addresses probed for column `j` across all `r` rows. -/
def cmPredColWordAddrs (r m' k w : ℕ) (hdiv : (2 ^ k) ^ r ∣ m') (j : Fin m') : List ℕ :=
  (List.finRange r).flatMap fun i : Fin r =>
    let hdiv_i : (2 ^ k) ^ (i.1 + 1) ∣ m' :=
      dvd_trans (pow_dvd_pow (2 ^ k) (Nat.succ_le_of_lt i.2)) hdiv
    let hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1 :=
      Nat.div_lt_of_lt_mul (by
        rw [rowNumBlocks_eq, Nat.mul_div_cancel' hdiv_i]; exact j.2)
    cmPredRowWordAddrs r m' k w i j hb

/-- Membership inheritance from a row word-address list into `cmPredColWordAddrs`. -/
theorem mem_cmPredColWordAddrs_of_row (r m' k w : ℕ) (hdiv : (2 ^ k) ^ r ∣ m')
    (i : Fin r) (j : Fin m') (hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1)
    {a : ℕ} (ha : a ∈ cmPredRowWordAddrs r m' k w i j hb) :
    a ∈ cmPredColWordAddrs r m' k w hdiv j := by
  dsimp only [cmPredColWordAddrs]
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ha⟩

theorem cmPredColWordAddrs_length_le (r m' k w : ℕ) (hdiv : (2 ^ k) ^ r ∣ m') (j : Fin m') :
    (cmPredColWordAddrs r m' k w hdiv j).length ≤ 3 * r := by
  dsimp only [cmPredColWordAddrs]
  rw [List.length_flatMap]
  have hsum : ∀ (l : List (Fin r)),
      (l.map fun i : Fin r =>
        (cmPredRowWordAddrs r m' k w i j
          (Nat.div_lt_of_lt_mul (by
            have hdiv_i := dvd_trans (pow_dvd_pow (2 ^ k) (Nat.succ_le_of_lt i.2)) hdiv
            rw [rowNumBlocks_eq, Nat.mul_div_cancel' hdiv_i]; exact j.2))).length).sum ≤
        l.length * 3 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := cmPredRowWordAddrs_length_le r m' k w a j
        (Nat.div_lt_of_lt_mul (by
          have hdiv_i := dvd_trans (pow_dvd_pow (2 ^ k) (Nat.succ_le_of_lt a.2)) hdiv
          rw [rowNumBlocks_eq, Nat.mul_div_cancel' hdiv_i]; exact j.2))
      omega
  simpa [List.length_finRange, mul_comm] using hsum (List.finRange r)

/-! ### 3. Data-Structure Lower Bounds (Section 1.1) -/

/-- **Rank Data-Structure Lower Bound** (Section 1.1): any static data structure with word size
`w ≥ max(2, log₂ m)` and query depth `q` solving `Rank` requires redundancy
`r ≥ m / w^{C(q+1)} - 1`. -/
theorem rank_dataStructure_lower_bound :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {m r w q : ℕ},
      2 ≤ w → Real.logb 2 m ≤ (w : ℝ) →
      ∀ (D : DataStructure m r m (Fin (m + 1)) w q),
        D.Solves rankMap →
          (m : ℝ) / (w : ℝ) ^ (C * (q + 1)) - 1 ≤ (r : ℝ) := by
  obtain ⟨C, hC_pos, h4⟩ := theorem_4
  refine ⟨C, hC_pos, ?_⟩
  intro m r w q hw2 hlog D hsol
  have hw1 : 1 ≤ w := by omega
  have hupper := dist_dataStructure_queryForest_le hw1 D rankMap_injective hsol
  have hlower := h4 hw2 hlog D.toSamplerForest
  change 1 - 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) ≤
    dist D.toSamplerForest.outputPMF (rankUniformPMF m) at hlower
  change dist D.toSamplerForest.outputPMF (rankUniformPMF m) ≤ 1 - (2 : ℝ) ^ (-(r : ℝ)) at hupper
  have hpow_le : (2 : ℝ) ^ (-(r : ℝ)) ≤
      (2 : ℝ) ^ (1 - (m : ℝ) / (w : ℝ) ^ (C * (q + 1))) := by
    have h1 : (2 : ℝ) ^ (-(r : ℝ)) ≤
        2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) := by linarith
    have h2 : 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C * (q + 1))) =
        (2 : ℝ) ^ (1 - (m : ℝ) / (w : ℝ) ^ (C * (q + 1))) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one, neg_div, Real.rpow_neg two_pos.le]; ring
    exact h1.trans_eq h2
  have hexp : -(r : ℝ) ≤ 1 - (m : ℝ) / (w : ℝ) ^ (C * (q + 1)) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_le
  linarith

/-- **CMPred Data-Structure Lower Bound** (Section 1.1): for `r₀ = c * (q + 1)`, `w' = 2 ^ k`
with `4 ≤ k`, `w' ^ r₀ ∣ m`, and `2 ≤ w ≤ w'`, any static data structure with word size `w` and
depth `q` computing `CMPred` from `n := piTotalBits r₀ m k` bits requires redundancy
`r ≥ m / w'^{C(q+1)} - 1`. -/
theorem cmPred_dataStructure_lower_bound :
    ∃ c C : ℕ, 1 ≤ c ∧ 1 ≤ C ∧ ∀ {m r w k q : ℕ} (hk : 4 ≤ k),
      2 ≤ w → w ≤ 2 ^ k → Real.logb 2 m ≤ (w : ℝ) →
      (2 ^ k) ^ (c * (q + 1)) ∣ m →
      let r₀ := c * (q + 1)
      let n := piTotalBits r₀ m k
      let f : (Fin n → Bool) → (Fin m → Fin r₀ → CMOut) :=
        fun bits => transposeCMOut
          (cmPred (piMatrixOfChoice (Nat.one_le_pow k 2 (by norm_num))
            (bitsToPiChoice r₀ m k bits)))
      ∀ (D : DataStructure n r m (Fin r₀ → CMOut) w q),
        D.Solves f →
          (m : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ (C * (q + 1)) - 1 ≤ (r : ℝ) := by
  obtain ⟨c, C, hc_pos, hC_pos, h8⟩ := theorem_8
  refine ⟨c, C, hc_pos, hC_pos, ?_⟩
  intro m r w k q hk hw2 hww' hlogm hdiv r₀ n f D hsol
  have hw1 : 1 ≤ w := by omega
  have hw'2 : 2 ≤ 2 ^ k := le_trans hw2 hww'
  have hw'1 : 1 ≤ 2 ^ k := by omega
  have hlogm' : Real.logb 2 m ≤ ((2 ^ k : ℕ) : ℝ) :=
    hlogm.trans (by exact_mod_cast hww')
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ heq
    have htr := congrArg transposeCMOut heq
    have hcm : cmPred (piMatrixOfChoice hw'1 (bitsToPiChoice r₀ m k b₁)) =
        cmPred (piMatrixOfChoice hw'1 (bitsToPiChoice r₀ m k b₂)) := htr
    exact bitsToPiChoice_injective r₀ m k
      (cmPred_piMatrixOfChoice_injective hw'1 hdiv hcm)
  have hupper := dist_dataStructure_queryForest_le hw1 D hf_inj hsol
  have hlower := h8 hw'2 hlogm' hw'1 hdiv (D.toSamplerForest.liftWord hww')
  rw [DepthQForest.liftWord_outputPMF] at hlower
  have htarget : ((uniformOfFintype (Fin n → Bool)).map f).map transposeCMOut =
      cmPredPMF r₀ m (2 ^ k) hw'1 := by
    rw [PMF.map_comp]
    have hcomp : transposeCMOut ∘ f =
        fun bits => cmPred (piMatrixOfChoice hw'1 (bitsToPiChoice r₀ m k bits)) := rfl
    rw [hcomp]
    have h1 : (uniformOfFintype (Fin n → Bool)).map
        (fun bits => cmPred (piMatrixOfChoice hw'1 (bitsToPiChoice r₀ m k bits))) =
        ((uniformOfFintype (Fin n → Bool)).map (bitsToPiChoice r₀ m k)).map
          (fun ch => cmPred (piMatrixOfChoice hw'1 ch)) := by
      rw [PMF.map_comp]; rfl
    rw [h1, bitsToPiChoice_uniform, cmPredPMF_eq_map_piBlockChoice]
  have hdist_map := (dist_map_le D.toSamplerForest.outputPMF
    ((uniformOfFintype (Fin n → Bool)).map f) transposeCMOut).trans hupper
  rw [htarget] at hdist_map
  have hpow_le : (2 : ℝ) ^ (-(r : ℝ)) ≤
      (2 : ℝ) ^ (1 - (m : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ (C * (q + 1))) := by
    have h1 : (2 : ℝ) ^ (-(r : ℝ)) ≤
        2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ (C * (q + 1))) := by linarith
    have h2 : 2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ (C * (q + 1))) =
        (2 : ℝ) ^ (1 - (m : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ (C * (q + 1))) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one, neg_div, Real.rpow_neg two_pos.le]; ring
    exact h1.trans_eq h2
  have hexp : -(r : ℝ) ≤ 1 - (m : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ (C * (q + 1)) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_le
  linarith

/-! ### 4. Sampling Hierarchy and DNF Separation (Corollary 9) -/

theorem uniform_map_takePrefixBits {N M : ℕ} (hNM : N ≤ M) :
    (uniformOfFintype (Fin M → Bool)).map
        (fun x : Fin M → Bool => fun idx : Fin N => x ⟨idx.1, lt_of_lt_of_le idx.2 hNM⟩) =
      uniformOfFintype (Fin N → Bool) := by
  have h1 := uniform_map_unpackBits (k := N) (w := 1) (s := M) le_rfl (by simpa using hNM)
  have heq : unpackBits (k := N) (w := 1) (s := M) le_rfl (by simpa using hNM) =
      fun x (idx : Fin N) => x ⟨idx.1, lt_of_lt_of_le idx.2 hNM⟩ 0 := by
    funext x idx
    rw [unpackBits_apply]
    have h1 : (⟨idx.1 / 1, by omega⟩ : Fin M) = ⟨idx.1, lt_of_lt_of_le idx.2 hNM⟩ :=
      Fin.ext (Nat.div_one idx.1)
    have h2 : (⟨idx.1 % 1, Nat.mod_lt _ Nat.one_pos⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    rw [h1, h2]
  let equiv1 : (Fin M → Bool) ≃ (Fin M → Word 1) :=
    { toFun := fun x i _ => x i
      invFun := fun x i => x i 0
      left_inv := fun _ => rfl
      right_inv := fun x => by funext i j; have hj : j = 0 := Subsingleton.elim _ _; subst hj; rfl }
  have hcomp : (fun x : Fin M → Word 1 =>
      fun idx : Fin N => x ⟨idx.1, lt_of_lt_of_le idx.2 hNM⟩ 0) ∘ equiv1 =
      fun x : Fin M → Bool => fun idx : Fin N => x ⟨idx.1, lt_of_lt_of_le idx.2 hNM⟩ := rfl
  have h2 : (uniformOfFintype (Fin M → Bool)).map
      (fun x : Fin M → Bool => fun idx : Fin N => x ⟨idx.1, lt_of_lt_of_le idx.2 hNM⟩) =
      (uniformOfFintype (Fin M → Word 1)).map
        (unpackBits le_rfl (by simpa using hNM)) := by
    rw [← uniformOfFintype_map_equiv equiv1, PMF.map_comp, ← hcomp, heq]
  exact h2.trans h1

/-- Project an `m`-column `DepthQForest` over `Fin (2 * r₀) → Bool` to its first `m'` columns
over `Fin r₀ → CMOut` (`m' ≤ m`). -/
@[expose]
def projectForestToCMOut {m m' w r₀ q : ℕ} (hm' : m' ≤ m)
    (f : DepthQForest m w (Fin (2 * r₀) → Bool) q) :
    DepthQForest m' w (Fin r₀ → CMOut) q where
  trees j := dtreeMap decodeCMOutRow (f.trees ⟨j.1, lt_of_lt_of_le j.2 hm'⟩)
  depth_le j := (dtreeMap_depth_le _ _).trans (f.depth_le ⟨j.1, lt_of_lt_of_le j.2 hm'⟩)

theorem projectForestToCMOut_outputPMF {m m' w r₀ q : ℕ} (hm' : m' ≤ m)
    (f : DepthQForest m w (Fin (2 * r₀) → Bool) q) :
    (projectForestToCMOut hm' f).outputPMF =
      f.outputPMF.map fun out j => decodeCMOutRow (out ⟨j.1, lt_of_lt_of_le j.2 hm'⟩) := by
  let s := max f.supportBound (projectForestToCMOut hm' f).supportBound
  have hs1 : f.supportBound ≤ s := le_max_left _ _
  have hs2 : (projectForestToCMOut hm' f).supportBound ≤ s := le_max_right _ _
  rw [(projectForestToCMOut hm' f).outputPMF_eq_map_uniform hs2, f.outputPMF_eq_map_uniform hs1,
    PMF.map_comp]
  congr 1
  funext x j
  simp [projectForestToCMOut, DepthQForest.eval_apply]

/-- **Corollary 9** (Viola, CCC 2023, Sampling Hierarchy and DNF Separation):
For every `m, q, w` with `2 ≤ w` and `log₂ m ≤ w`, there exists an explicit target distribution `S`
over `({0,1}^{c_out * (q + 1)})^m` such that:
- any depth-`q` forest with word size `w` has statistical distance
  `≥ 1 - 2 · 2^{-m / w^{C_lb(q+1)}}` from `S`, yet
- `S` is sampled with distance `0` both by an explicit depth-`C_q * (q + 1)` forest with word
  size `w` and by an explicit `poly(m)`-size family of DNFs over `N ≤ max 1 m` variables (with at
  most `4 * (m + 1) ^ 2` terms per output bit, each of width `≤ m + 2`). -/
theorem corollary_9 :
    ∃ (c_out C_q C_lb : ℕ), 1 ≤ c_out ∧ 1 ≤ C_q ∧ 1 ≤ C_lb ∧
      ∀ {m q w : ℕ}, 2 ≤ w → Real.logb 2 m ≤ (w : ℝ) →
        ∃ (S : PMF (Fin m → Fin (c_out * (q + 1)) → Bool)),
          (∀ (f : DepthQForest m w (Fin (c_out * (q + 1)) → Bool) q),
            1 - 2 * (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ (C_lb * (q + 1))) ≤
              dist f.outputPMF S) ∧
          (∃ (f_hi : DepthQForest m w (Fin (c_out * (q + 1)) → Bool) (C_q * (q + 1))),
            f_hi.outputPMF = S) ∧
          (∃ (N : ℕ) (φ : Fin m → Fin (c_out * (q + 1)) → DNF (Fin N)),
            N ≤ max 1 m ∧
            (∀ j i, (φ j i).length ≤ 4 * (m + 1) ^ 2) ∧
            (∀ j i, ∀ t ∈ φ j i, t.length ≤ m + 2) ∧
            ((uniformOfFintype (Fin N → Bool)).map
              (fun bits j i => (φ j i).eval bits)) = S) := by
  obtain ⟨c, C, hc_pos, hC_pos, h8⟩ := theorem_8
  let Cmax : ℕ := max c C
  refine ⟨2 * c, 3 * c, 4 * Cmax + 1, by omega, by omega, by omega, ?_⟩
  intro m q w hw2 hlogm
  let r₀ : ℕ := c * (q + 1)
  have h2r : 2 * c * (q + 1) = 2 * r₀ := by dsimp [r₀]; ring
  let k : ℕ := max 4 (Nat.clog 2 w)
  let w' : ℕ := 2 ^ k
  have hk4 : 4 ≤ k := le_max_left _ _
  have hww' : w ≤ w' :=
    (Nat.le_pow_clog (by norm_num) w).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hw'2 : 2 ≤ w' := le_trans hw2 hww'
  have hw'1 : 1 ≤ w' := by omega
  have hw'pos : 0 < w' := by omega
  have hw'_le_pow4 : w' ≤ w ^ 4 := by
    by_cases hclog : Nat.clog 2 w ≤ 4
    · have hk_eq : k = 4 := max_eq_left hclog
      have h16 : w' = 16 := by dsimp [w']; rw [hk_eq]; norm_num
      have hw4 : 16 ≤ w ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hw2 4)
      omega
    · push Not at hclog
      have hk_eq : k = Nat.clog 2 w := max_eq_right hclog.le
      have hk_pos : 1 ≤ k := by omega
      have hnot : ¬ w ≤ 2 ^ (k - 1) := fun h => by
        have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h
        omega
      have hlt_pow : 2 ^ (k - 1) < w := Nat.lt_of_not_ge hnot
      have hlt : w' < 2 * w := by
        have hpow : w' = 2 * 2 ^ (k - 1) := by
          dsimp [w']; rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        omega
      have hsq : 2 * w ≤ w ^ 2 := by nlinarith
      have h4 : w ^ 2 ≤ w ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
  have hw1 : 1 ≤ w := by omega
  by_cases hm_small : m < w' ^ (Cmax * (q + 1))
  · let S : PMF (Fin m → Fin (2 * c * (q + 1)) → Bool) := PMF.pure (fun _ _ => false)
    refine ⟨S, ?_, ?_, ?_⟩
    · intro f
      have hbase_le : (w' : ℝ) ^ (Cmax * (q + 1)) ≤ (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) := by
        have h1 : (w' : ℝ) ^ (Cmax * (q + 1)) ≤ ((w : ℝ) ^ 4) ^ (Cmax * (q + 1)) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw'_le_pow4) _
        have h2 : ((w : ℝ) ^ 4) ^ (Cmax * (q + 1)) = (w : ℝ) ^ (4 * Cmax * (q + 1)) := by
          rw [← pow_mul]; congr 1; ring
        have h3 : (w : ℝ) ^ (4 * Cmax * (q + 1)) ≤ (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) :=
          pow_le_pow_right₀ (by exact_mod_cast hw1) (by nlinarith)
        exact h1.trans (h2.trans_le h3)
      have hm_lt_w : (m : ℝ) < (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) :=
        lt_of_lt_of_le (by exact_mod_cast hm_small) hbase_le
      have hratio : (m : ℝ) / (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) < 1 :=
        (div_lt_one (by positivity)).mpr hm_lt_w
      have hrpow_gt :
          (1 / 2 : ℝ) < (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1))) := by
        have h1 : (-1 : ℝ) < -(m : ℝ) / (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) := by
          rw [neg_div]; linarith
        simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] using
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
      linarith [dist_nonneg (x := f.outputPMF) (y := S)]
    · let f₀ : DepthQForest m w (Fin (2 * c * (q + 1)) → Bool) 0 :=
        ⟨fun _ => .leaf (fun _ => false), fun _ => by simp⟩
      let f_hi : DepthQForest m w (Fin (2 * c * (q + 1)) → Bool) (3 * c * (q + 1)) :=
        ⟨f₀.trees, fun j => (f₀.depth_le j).trans (Nat.zero_le _)⟩
      refine ⟨f_hi, ?_⟩
      have heval0 : f₀.eval (fun _ _ => false) = fun _ _ => false := by
        funext j; simp [f₀]
      change f₀.outputPMF = S
      rw [depth_zero_outputPMF_eq_pure, heval0]
    · refine ⟨1, fun _ _ => [], le_max_left _ _, fun _ _ => by simp,
        fun _ _ t ht => by simp at ht, ?_⟩
      ext y
      simp only [S, PMF.map_apply, PMF.pure_apply, tsum_fintype, uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one, Nat.cast_ofNat]
      by_cases hy : y = fun _ _ => false
      · subst hy
        simp only [↓reduceIte, DNF.eval_nil]
        have hconst : (fun (_ : Fin 1 → Bool) (_ : Fin m) (_ : Fin (2 * c * (q + 1))) => false) =
            fun _ => fun _ _ => false := rfl
        simp [ENNReal.mul_inv_cancel (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num)]
      · have hne : ∀ x : Fin 1 → Bool, y ≠ (fun _ _ => DNF.eval x []) := by
          intro x h; apply hy; funext j i; exact congrFun (congrFun h j) i
        simp [hy]
  · push Not at hm_small
    have hm_pos : 1 ≤ m := le_trans (Nat.one_le_pow _ _ hw'pos) hm_small
    have hw'r_le_m : w' ^ r₀ ≤ m :=
      (Nat.pow_le_pow_right hw'1 (Nat.mul_le_mul_right _ (le_max_left c C))).trans hm_small
    let m' : ℕ := (m / w' ^ r₀) * w' ^ r₀
    have hm'_le_m : m' ≤ m := Nat.div_mul_le_self _ _
    have hdiv' : w' ^ r₀ ∣ m' := dvd_mul_left _ _
    have hw'r_le_m' : w' ^ r₀ ≤ m' := by
      have hq1 : 1 ≤ m / w' ^ r₀ :=
        (Nat.le_div_iff_mul_le (pow_pos hw'pos _)).mpr (by rw [one_mul]; exact hw'r_le_m)
      simpa using Nat.mul_le_mul_right (w' ^ r₀) hq1
    have hm_le_2m' : m ≤ 2 * m' := by
      have hdivmod := Nat.div_add_mod m (w' ^ r₀)
      have hmod := Nat.mod_lt m (pow_pos hw'pos r₀)
      change w' ^ r₀ * (m / w' ^ r₀) + m % w' ^ r₀ = m at hdivmod
      have hmul : w' ^ r₀ * (m / w' ^ r₀) = m' := mul_comm _ _
      omega
    have hm'_pos : 1 ≤ m' := le_trans (Nat.one_le_pow _ _ hw'pos) hw'r_le_m'
    have hm_le_pow2w : m ≤ 2 ^ w := by
      have hmR : (m : ℝ) ≤ (2 : ℝ) ^ (w : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogm
        rwa [Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast hm_pos)] at h1
      exact_mod_cast (by simpa using hmR : (m : ℝ) ≤ ((2 ^ w : ℕ) : ℝ))
    have hrk_le_w : r₀ * k ≤ w := by
      have hpow : 2 ^ (r₀ * k) ≤ 2 ^ w := by
        calc 2 ^ (r₀ * k) = (2 ^ k) ^ r₀ := by rw [mul_comm, pow_mul]
          _ = w' ^ r₀ := rfl
          _ ≤ m := hw'r_le_m
          _ ≤ 2 ^ w := hm_le_pow2w
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    let N : ℕ := piTotalBits r₀ m' k
    have hN_pos : 1 ≤ N := by
      have h0 : 0 < r₀ := Nat.mul_pos hc_pos (Nat.succ_pos q)
      have hblk0 : 1 ≤ rowNumBlocks m' k 0 := by
        rw [rowNumBlocks_eq]
        have hw'_div : w' ≤ m' := le_trans (Nat.le_self_pow h0.ne' w') hw'r_le_m'
        change 1 ≤ m' / (2 ^ k) ^ 1
        rw [pow_one]
        exact (Nat.le_div_iff_mul_le hw'pos).mpr (by rw [one_mul]; exact hw'_div)
      have hmono := rowBitStart_mono m' k h0
      have h1 : 1 ≤ rowBitStart m' k 1 := by
        rw [rowBitStart_succ]
        have hbw : 1 ≤ blockBitWidth k 0 := by simp [blockBitWidth_eq]
        have hprod : 1 ≤ rowNumBlocks m' k 0 * blockBitWidth k 0 := Nat.mul_pos hblk0 hbw
        omega
      exact h1.trans hmono
    have hN_le_m : N ≤ max 1 m :=
      ((piTotalBits_le r₀ m' k hk4).trans hm'_le_m).trans (le_max_right 1 m)
    have : NeZero N := ⟨by omega⟩
    let outOfBits : (Fin N → Bool) → (Fin m → Fin (2 * c * (q + 1)) → Bool) :=
      fun bits j t =>
        if hj : j.1 < m' then
          encodeCMOutRow (fun i =>
            cmPred (piMatrixOfChoice hw'1 (bitsToPiChoice r₀ m' k bits)) i ⟨j.1, hj⟩)
            ⟨t.1, by omega⟩
        else false
    let S : PMF (Fin m → Fin (2 * c * (q + 1)) → Bool) :=
      (uniformOfFintype (Fin N → Bool)).map outOfBits
    refine ⟨S, ?_, ?_, ?_⟩
    · -- Lower bound for every depth-`q` forest `f`
      intro f
      let castOut : (Fin (2 * c * (q + 1)) → Bool) → (Fin (2 * r₀) → Bool) :=
        fun out t => out ⟨t.1, by omega⟩
      let fCast : DepthQForest m w (Fin (2 * r₀) → Bool) q :=
        { trees := fun j => dtreeMap castOut (f.trees j)
          depth_le := fun j => (dtreeMap_depth_le _ _).trans (f.depth_le j) }
      have hfCast_out : fCast.outputPMF =
          f.outputPMF.map (fun out j => castOut (out j)) := by
        rw [fCast.outputPMF_eq_map_uniform (le_max_right f.supportBound fCast.supportBound),
          f.outputPMF_eq_map_uniform (le_max_left f.supportBound fCast.supportBound), PMF.map_comp]
        congr 1
        funext x j
        simp [fCast]
      let fCM := projectForestToCMOut hm'_le_m fCast
      have hlogm' : Real.logb 2 m' ≤ (w' : ℝ) := by
        have hm'R : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
        have hleR : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le_m
        exact (Real.logb_le_logb_of_le (by norm_num) hm'R hleR).trans
          (hlogm.trans (by exact_mod_cast hww'))
      have hlower := h8 hw'2 hlogm' hw'1 hdiv' (fCM.liftWord hww')
      rw [DepthQForest.liftWord_outputPMF, projectForestToCMOut_outputPMF, hfCast_out,
        PMF.map_comp, PMF.map_comp] at hlower
      let projCM : (Fin m → Fin (2 * c * (q + 1)) → Bool) → (Fin r₀ → Fin m' → CMOut) :=
        fun out i j => decodeCMOutRow (castOut (out ⟨j.1, lt_of_lt_of_le j.2 hm'_le_m⟩)) i
      have hLHS_eq : ((f.outputPMF.map fun out j => castOut (out j)).map
          fun out j => decodeCMOutRow (out ⟨j.1, lt_of_lt_of_le j.2 hm'_le_m⟩)).map transposeCMOut =
          f.outputPMF.map projCM := by
        rw [PMF.map_comp, PMF.map_comp]; rfl
      have hRHS_eq : S.map projCM = cmPredPMF r₀ m' w' hw'1 := by
        dsimp only [S]
        rw [PMF.map_comp]
        have hcomp : projCM ∘ outOfBits =
            fun bits => cmPred (piMatrixOfChoice hw'1 (bitsToPiChoice r₀ m' k bits)) := by
          funext bits i j
          simp only [Function.comp_apply, projCM, castOut, outOfBits, j.2, ↓reduceDIte]
          have heq : (fun t : Fin (2 * r₀) =>
              encodeCMOutRow (fun i' =>
                cmPred (piMatrixOfChoice hw'1 (bitsToPiChoice r₀ m' k bits)) i' j)
                ⟨t.1, by omega⟩) =
              encodeCMOutRow (fun i' =>
                cmPred (piMatrixOfChoice hw'1 (bitsToPiChoice r₀ m' k bits)) i' j) := by
            funext t; rfl
          rw [heq]
          exact congrFun (decodeCMOutRow_encodeCMOutRow r₀ _) i
        rw [hcomp]
        have h1 : (uniformOfFintype (Fin N → Bool)).map
            (fun bits => cmPred (piMatrixOfChoice hw'1 (bitsToPiChoice r₀ m' k bits))) =
            ((uniformOfFintype (Fin N → Bool)).map (bitsToPiChoice r₀ m' k)).map
              (fun ch => cmPred (piMatrixOfChoice hw'1 ch)) := by
          rw [PMF.map_comp]; rfl
        rw [h1, bitsToPiChoice_uniform, cmPredPMF_eq_map_piBlockChoice]
      have hlower' : 1 - 2 * (2 : ℝ) ^ (-(m' : ℝ) / (w' : ℝ) ^ (C * (q + 1))) ≤
          dist (f.outputPMF.map projCM) (S.map projCM) := by
        rw [hRHS_eq, ← hLHS_eq, PMF.map_comp, PMF.map_comp]
        exact hlower
      have hdist_le := hlower'.trans (dist_map_le f.outputPMF S projCM)
      have hexp_le : (m : ℝ) / (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) ≤
          (m' : ℝ) / (w' : ℝ) ^ (C * (q + 1)) := by
        have h1 : (m : ℝ) ≤ 2 * (m' : ℝ) := by exact_mod_cast hm_le_2m'
        have hw'C : (w' : ℝ) ^ (C * (q + 1)) ≤ (w : ℝ) ^ (4 * Cmax * (q + 1)) := by
          have ha : (w' : ℝ) ^ (C * (q + 1)) ≤ ((w : ℝ) ^ 4) ^ (C * (q + 1)) :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw'_le_pow4) _
          have hb : ((w : ℝ) ^ 4) ^ (C * (q + 1)) = (w : ℝ) ^ (4 * C * (q + 1)) := by
            rw [← pow_mul]; congr 1; ring
          have hc : (w : ℝ) ^ (4 * C * (q + 1)) ≤ (w : ℝ) ^ (4 * Cmax * (q + 1)) :=
            pow_le_pow_right₀ (by exact_mod_cast hw1)
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (le_max_right c C)))
          exact ha.trans (hb.trans_le hc)
        have h2w : 2 * (w : ℝ) ^ (4 * Cmax * (q + 1)) ≤
            (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) := by
          have hw2R : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
          have hpow : (w : ℝ) ^ (4 * Cmax * (q + 1) + 1) =
              (w : ℝ) * (w : ℝ) ^ (4 * Cmax * (q + 1)) := by rw [pow_succ']
          have hpow2 : (w : ℝ) ^ (4 * Cmax * (q + 1) + 1) ≤
              (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) :=
            pow_le_pow_right₀ (by exact_mod_cast hw1) (by nlinarith)
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ w) (4 * Cmax * (q + 1))]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc (m : ℝ) * (w' : ℝ) ^ (C * (q + 1))
            ≤ (2 * (m' : ℝ)) * (w : ℝ) ^ (4 * Cmax * (q + 1)) := by gcongr
          _ = (m' : ℝ) * (2 * (w : ℝ) ^ (4 * Cmax * (q + 1))) := by ring
          _ ≤ (m' : ℝ) * (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1)) := by gcongr
      have hrpow_le : (2 : ℝ) ^ (-(m' : ℝ) / (w' : ℝ) ^ (C * (q + 1))) ≤
          (2 : ℝ) ^ (-(m : ℝ) / (w : ℝ) ^ ((4 * Cmax + 1) * (q + 1))) := by
        rw [neg_div, neg_div]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hexp_le)
      linarith
    · -- Upper bound (1): explicit depth-`3 * c * (q + 1)` forest with word size `w`
      let evalCol : (j : Fin m') → (ℕ → Word w) → Fin (2 * c * (q + 1)) → Bool :=
        fun j x t =>
          let bits := fun idx : Fin N => readBitFromWords w hw1 x idx.1
          encodeCMOutRow (fun i =>
            let hdiv_i : (2 ^ k) ^ (i.1 + 1) ∣ m' :=
              dvd_trans (pow_dvd_pow (2 ^ k) (Nat.succ_le_of_lt i.2)) hdiv'
            let hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1 :=
              Nat.div_lt_of_lt_mul (by
                rw [rowNumBlocks_eq, Nat.mul_div_cancel' hdiv_i]; exact j.2)
            cmPredRowFromBits r₀ m' k i j hb bits) ⟨t.1, by omega⟩
      let f_hi : DepthQForest m w (Fin (2 * c * (q + 1)) → Bool) (3 * c * (q + 1)) :=
        { trees := fun j =>
            if hj : j.1 < m' then
              dtreeReadList (cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩)
                (evalCol ⟨j.1, hj⟩) (fun _ _ => false)
            else .leaf (fun _ => false)
          depth_le := fun j => by
            split_ifs with hj
            · refine (dtreeReadList_depth_le _ _ _).trans ?_
              have hlen := cmPredColWordAddrs_length_le r₀ m' k w hdiv' ⟨j.1, hj⟩
              calc (cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩).length ≤ 3 * r₀ := hlen
                _ = 3 * c * (q + 1) := by dsimp [r₀]; ring
            · simp }
      refine ⟨f_hi, ?_⟩
      let s : ℕ := max f_hi.supportBound ((N + w - 1) / w)
      have hs1 : f_hi.supportBound ≤ s := le_max_left _ _
      have hs2 : N ≤ s * w :=
        (le_mul_ceil_div N w hw1).trans (Nat.mul_le_mul_right w (le_max_right _ _))
      dsimp only [S]
      rw [f_hi.outputPMF_eq_map_uniform hs1, ← uniform_map_unpackBits hw1 hs2, PMF.map_comp]
      congr 1
      funext x j t
      let bits : Fin N → Bool := unpackBits hw1 hs2 x
      have hread_eq : ∀ idx : Fin N,
          readBitFromWords w hw1 (extendFin (fun _ => false) x) idx.1 = bits idx := by
        intro idx
        have hidx_div : idx.1 / w < s :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.2 (by rw [Nat.mul_comm]; exact hs2))
        dsimp only [bits]
        rw [readBitFromWords_eq, extendFin_lt _ _ hidx_div, unpackBits_apply]
      simp only [DepthQForest.eval_apply, f_hi, outOfBits]
      split_ifs with hj
      · have heval_tree :
            (dtreeReadList (cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩)
              (evalCol ⟨j.1, hj⟩) (fun _ _ => false)).eval (extendFin (fun _ => false) x) =
            evalCol ⟨j.1, hj⟩ (extendFin (fun _ => false) x) := by
          refine dtreeReadList_eval _ _ _ _ fun oracle' hor => ?_
          funext t'
          dsimp only [evalCol]
          refine congrFun (congrArg encodeCMOutRow (funext fun i => ?_))
            ⟨t'.1, lt_of_lt_of_eq t'.2 h2r⟩
          refine cmPredRowFromBits_congr r₀ m' k i ⟨j.1, hj⟩ _ fun a ha => ?_
          have ha_mem : a.1 / w ∈ cmPredColWordAddrs r₀ m' k w hdiv' ⟨j.1, hj⟩ :=
            mem_cmPredColWordAddrs_of_row r₀ m' k w hdiv' i ⟨j.1, hj⟩ _
              (cmPredRowWordAddrs_covers r₀ m' k w hw1 hrk_le_w i ⟨j.1, hj⟩ _ ha)
          have hword := hor (a.1 / w) ha_mem
          rw [readBitFromWords_eq, readBitFromWords_eq, hword]
        rw [heval_tree]
        dsimp only [evalCol]
        dsimp only [Function.comp_apply]
        rw [dite_eq_left hj]
        refine congrFun (congrArg encodeCMOutRow (funext fun i => ?_))
          ⟨t.1, lt_of_lt_of_eq t.2 h2r⟩
        have hbits_eq : (fun idx : Fin N =>
            readBitFromWords w hw1 (extendFin (fun _ => false) x) idx.1) = bits :=
          funext hread_eq
        rw [hbits_eq]
        exact cmPredRowFromBits_eq r₀ m' k hdiv' i ⟨j.1, hj⟩ bits
      · dsimp only [Function.comp_apply]
        rw [dite_eq_right hj]
        simp
    · -- Upper bound (2): explicit `poly(m)`-size DNF
      let φ : Fin m → Fin (2 * c * (q + 1)) → DNF (Fin N) := fun j idx =>
        if hj : j.1 < m' then
          let i : Fin r₀ := ⟨idx.1 / 2, by omega⟩
          let t : Fin 2 := ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩
          let hdiv_i : (2 ^ k) ^ (i.1 + 1) ∣ m' :=
            dvd_trans (pow_dvd_pow (2 ^ k) (Nat.succ_le_of_lt i.2)) hdiv'
          let hb : j.1 / (2 ^ k) ^ (i.1 + 1) < rowNumBlocks m' k i.1 :=
            Nat.div_lt_of_lt_mul (by
              rw [rowNumBlocks_eq, Nat.mul_div_cancel' hdiv_i]; exact hj)
          dtreeToDNF (cmPredRowBitAddrs r₀ m' k i ⟨j.1, hj⟩ hb)
            (fun bits => cmOutToBits (cmPredRowFromBits r₀ m' k i ⟨j.1, hj⟩ hb bits) t)
            (fun _ => false)
        else []
      refine ⟨N, φ, hN_le_m, ?_, ?_, ?_⟩
      · intro j idx
        dsimp only [φ]
        split_ifs with hj
        · have hlen := cmPredRowBitAddrs_length_le r₀ m' k ⟨idx.1 / 2, by omega⟩ ⟨j.1, hj⟩
            (Nat.div_lt_of_lt_mul (by
              have hdiv_i := dvd_trans (pow_dvd_pow (2 ^ k)
                (Nat.succ_le_of_lt (show idx.1 / 2 < r₀ by omega))) hdiv'
              rw [rowNumBlocks_eq, Nat.mul_div_cancel' hdiv_i]; exact hj))
          have hpow1 : 2 ^ (cmPredRowBitAddrs r₀ m' k ⟨idx.1 / 2, by omega⟩ ⟨j.1, hj⟩ _).length ≤
              2 ^ ((idx.1 / 2 + 1) * k + 2) :=
            Nat.pow_le_pow_right (by norm_num) hlen
          have hpow2 : 2 ^ ((idx.1 / 2 + 1) * k + 2) ≤ 2 ^ (r₀ * k + 2) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            have hle_r : idx.1 / 2 + 1 ≤ r₀ := by omega
            have := Nat.mul_le_mul_right k hle_r
            omega
          have hpow3 : 2 ^ (r₀ * k + 2) ≤ 4 * (m + 1) ^ 2 := by
            rw [pow_add, show 2 ^ 2 = 4 by norm_num, mul_comm (2 ^ (r₀ * k)) 4,
              show 2 ^ (r₀ * k) = w' ^ r₀ by rw [mul_comm, pow_mul]]
            calc 4 * w' ^ r₀ ≤ 4 * m := Nat.mul_le_mul_left 4 hw'r_le_m
              _ ≤ 4 * (m + 1) ^ 2 := by nlinarith
          exact (dtreeToDNF_length_le _ _ _).trans (hpow1.trans (hpow2.trans hpow3))
        · simp
      · intro j idx t ht
        dsimp only [φ] at ht
        split_ifs at ht with hj
        · have hterm := dtreeToDNF_term_length_le
            (cmPredRowBitAddrs r₀ m' k ⟨idx.1 / 2, by omega⟩ ⟨j.1, hj⟩ _)
            (fun bits => cmOutToBits (cmPredRowFromBits r₀ m' k ⟨idx.1 / 2, by omega⟩
              ⟨j.1, hj⟩ _ bits) ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
            (fun _ => false) t ht
          have hlen := cmPredRowBitAddrs_length_le r₀ m' k ⟨idx.1 / 2, by omega⟩ ⟨j.1, hj⟩
            (Nat.div_lt_of_lt_mul (by
              have hdiv_i := dvd_trans (pow_dvd_pow (2 ^ k)
                (Nat.succ_le_of_lt (show idx.1 / 2 < r₀ by omega))) hdiv'
              rw [rowNumBlocks_eq, Nat.mul_div_cancel' hdiv_i]; exact hj))
          have hle_rk : ((⟨idx.1 / 2, by omega⟩ : Fin r₀).1 + 1) * k ≤ r₀ * k :=
            Nat.mul_le_mul_right k (by dsimp; omega)
          have hrk_le_m : r₀ * k ≤ m := by
            have h1 : r₀ * k ≤ 2 ^ (r₀ * k) := (Nat.lt_pow_self (a := 2) (by norm_num)).le
            have h2 : 2 ^ (r₀ * k) = w' ^ r₀ := by rw [mul_comm, pow_mul]
            exact h1.trans (h2.trans_le hw'r_le_m)
          exact hterm.trans (hlen.trans (Nat.add_le_add_right (hle_rk.trans hrk_le_m) 2))
        · simp at ht
      · dsimp only [S]
        congr 1
        funext bits j idx
        dsimp only [φ, outOfBits]
        split_ifs with hj
        · have hb : j.1 / (2 ^ k) ^ (idx.1 / 2 + 1) < rowNumBlocks m' k (idx.1 / 2) := by
            have hdiv_i := dvd_trans (pow_dvd_pow (2 ^ k)
              (Nat.succ_le_of_lt (show idx.1 / 2 < r₀ by omega))) hdiv'
            exact Nat.div_lt_of_lt_mul (by
              rw [rowNumBlocks_eq, Nat.mul_div_cancel' hdiv_i]; exact hj)
          have heval := dtreeToDNF_eval
            (cmPredRowBitAddrs r₀ m' k ⟨idx.1 / 2, by omega⟩ ⟨j.1, hj⟩ hb)
            (fun bits' => cmOutToBits (cmPredRowFromBits r₀ m' k ⟨idx.1 / 2, by omega⟩
              ⟨j.1, hj⟩ hb bits') ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
            (fun _ => false) bits (fun o hor => by
              congr 1; exact cmPredRowFromBits_congr _ _ _ _ _ _ hor)
          rw [heval, cmPredRowFromBits_eq r₀ m' k hdiv' ⟨idx.1 / 2, by omega⟩ ⟨j.1, hj⟩ bits]
          rfl
        · simp

/-! ### 5. Unconditional Non-Vacuity Witnesses -/

/-- Non-degenerate witness inhabiting `rank_dataStructure_lower_bound` at `m = 2, w = 2, q = 1`. -/
private theorem rank_dataStructure_nonvacuous :
    ∃ C : ℕ, 1 ≤ C ∧
      ∃ (m r w q : ℕ) (D : DataStructure m r m (Fin (m + 1)) w q),
        2 ≤ m ∧ 1 ≤ q ∧ 2 ≤ w ∧ Real.logb 2 m ≤ (w : ℝ) ∧ D.Solves rankMap ∧
        (m : ℝ) / (w : ℝ) ^ (C * (q + 1)) - 1 ≤ (r : ℝ) := by
  obtain ⟨C, hC_pos, hlb⟩ := rank_dataStructure_lower_bound
  let D : DataStructure 2 0 2 (Fin 3) 2 1 :=
    { encode := fun x idx => x ⟨idx.1, idx.2⟩
      queryForest :=
        { trees := fun j =>
            DTree.node 0 fun word =>
              .leaf (rankMap (fun i => word ⟨i.1, i.2⟩) j)
          depth_le := fun _ => by
            simp only [DTree.depth_node, DTree.depth_leaf]
            exact le_of_eq (by
              have hsup : (Finset.univ.sup fun _ : Word 2 => (0 : ℕ)) = 0 :=
                Finset.sup_le_iff.mpr (fun _ _ => le_rfl) |>.antisymm (Nat.zero_le _)
              rw [hsup]) } }
  have hsol : D.Solves rankMap := by
    intro x
    funext j
    rw [DataStructure.eval_eq]
    simp only [FiniteForest.eval_apply, D, DTree.eval_node, DTree.eval_leaf]
    congr 1
    funext i
    rw [packBits_apply, dite_eq_left (by omega)]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hlog : Real.logb 2 (2 : ℕ) ≤ ((2 : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    norm_num
  exact ⟨C, hC_pos, 2, 0, 2, 1, D, le_rfl, le_rfl, le_rfl, hlog, hsol, hlb le_rfl hlog D hsol⟩

/-- Non-degenerate witness inhabiting `cmPred_dataStructure_lower_bound` at `m ≥ 2, q = 2`. -/
private theorem cmPred_dataStructure_nonvacuous :
    ∃ c C : ℕ, 1 ≤ c ∧ 1 ≤ C ∧
      ∃ (m r w k q : ℕ),
        2 ≤ m ∧ 1 ≤ q ∧ 4 ≤ k ∧ (2 ^ k) ^ (c * (q + 1)) ∣ m ∧
        2 ≤ w ∧ w ≤ 2 ^ k ∧ Real.logb 2 m ≤ (w : ℝ) ∧
        let r₀ := c * (q + 1)
        let n := piTotalBits r₀ m k
        let f : (Fin n → Bool) → (Fin m → Fin r₀ → CMOut) :=
          fun bits => transposeCMOut
            (cmPred (piMatrixOfChoice (Nat.one_le_pow k 2 (by norm_num))
              (bitsToPiChoice r₀ m k bits)))
        ∃ (D : DataStructure n r m (Fin r₀ → CMOut) w q),
          D.Solves f ∧ (m : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ (C * (q + 1)) - 1 ≤ (r : ℝ) := by
  obtain ⟨c, C, hc, hC, hlb⟩ := cmPred_dataStructure_lower_bound
  let k : ℕ := 2 * c + 5
  let w : ℕ := 2 ^ k
  let q : ℕ := 2
  let r₀ : ℕ := c * (q + 1)
  let m : ℕ := w ^ r₀
  have hk4 : 4 ≤ k := by dsimp [k]; omega
  have hw2 : 2 ≤ w := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k))
  have hw1 : 1 ≤ w := by omega
  have hm2 : 2 ≤ m := le_trans hw2 (Nat.le_self_pow (by positivity : r₀ ≠ 0) w)
  have hdiv : (2 ^ k) ^ r₀ ∣ m := dvd_refl m
  have hlog : Real.logb 2 m ≤ (w : ℝ) := by
    have hck_le : r₀ * k ≤ w := by
      have haux : ∀ n : ℕ, 6 * n ^ 2 + 15 * n ≤ 2 ^ (2 * n + 5) := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih =>
          have hlin4 : 4 * n + 7 ≤ 2 ^ (2 * n + 5) := by
            clear ih
            induction n with
            | zero => norm_num
            | succ n ih4 =>
              have hpos : 1 ≤ 2 ^ (2 * n + 5) := Nat.one_le_pow _ _ (by norm_num)
              have hpow4 : 2 ^ (2 * (n + 1) + 5) = 4 * 2 ^ (2 * n + 5) := by
                rw [show 2 * (n + 1) + 5 = (2 * n + 5) + 2 by omega, pow_add]; ring
              omega
          have hlin : 12 * n + 21 ≤ 3 * 2 ^ (2 * n + 5) := by omega
          calc 6 * (n + 1) ^ 2 + 15 * (n + 1)
              = (6 * n ^ 2 + 15 * n) + (12 * n + 21) := by ring
            _ ≤ 2 ^ (2 * n + 5) + 3 * 2 ^ (2 * n + 5) := Nat.add_le_add ih hlin
            _ = 2 ^ (2 * (n + 1) + 5) := by
                rw [show 2 * (n + 1) + 5 = (2 * n + 5) + 2 by omega, pow_add]; ring
      have hrk : r₀ * k = 6 * c ^ 2 + 15 * c := by dsimp [r₀, k, q]; ring
      rw [hrk]; exact haux c
    have hm_eq : (m : ℝ) = (2 : ℝ) ^ (r₀ * k : ℕ) := by
      have : m = 2 ^ (k * r₀) := by dsimp [m, w]; rw [← pow_mul]
      rw [this, mul_comm k r₀]; norm_cast
    rw [hm_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact_mod_cast hck_le
  have h2r_le_w : 2 * r₀ ≤ w := by
    have hpow : ∀ n : ℕ, 6 * n ≤ 2 ^ (2 * n + 5) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have h1 : 2 ≤ 2 ^ (2 * n + 5) :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2 * n + 5))
        calc 6 * (n + 1) = 6 * n + 6 := by ring
          _ ≤ 2 ^ (2 * n + 5) + 3 * 2 ^ (2 * n + 5) := by omega
          _ = 2 ^ (2 * (n + 1) + 5) := by
              rw [show 2 * (n + 1) + 5 = (2 * n + 5) + 2 by omega, pow_add]; ring
    have h2r : 2 * r₀ = 6 * c := by dsimp [r₀, q]; ring
    rw [h2r]; exact hpow c
  let n : ℕ := piTotalBits r₀ m k
  let f : (Fin n → Bool) → (Fin m → Fin r₀ → CMOut) :=
    fun bits => transposeCMOut
      (cmPred (piMatrixOfChoice (Nat.one_le_pow k 2 (by norm_num))
        (bitsToPiChoice r₀ m k bits)))
  let r : ℕ := m * w
  let encodeD : (Fin n → Bool) → (Fin (n + r) → Bool) := fun bits idx =>
    if h : idx.1 < n then bits ⟨idx.1, h⟩
    else
      let off := idx.1 - n
      let j := off / w
      let t := off % w
      if hj : j < m then
        if ht : t < 2 * r₀ then encodeCMOutRow (f bits ⟨j, hj⟩) ⟨t, ht⟩ else false
      else false
  have hword_lt : ∀ (j : Fin m) (t : Fin (2 * r₀)),
      (n + j.1 * w + t.1) / w < (n + r + w - 1) / w := by
    intro j t
    have hjm : j.1 + 1 ≤ m := j.2
    have ht_lt : t.1 < w := lt_of_lt_of_le t.2 h2r_le_w
    have hjw : j.1 * w + t.1 < r := by
      have : j.1 * w + w ≤ m * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hjm
      dsimp [r]; omega
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (by omega : n + j.1 * w + t.1 < n + r)
      (by rw [Nat.mul_comm]; exact le_mul_ceil_div (n + r) w hw1))
  let D : DataStructure n r m (Fin r₀ → CMOut) w q :=
    { encode := encodeD
      queryForest :=
        { trees := fun j =>
            dtreeReadList
              [⟨(n + j.1 * w) / w, by
                  have := hword_lt j ⟨0, Nat.mul_pos (by omega) (Nat.mul_pos hc (by omega))⟩
                  simpa using this⟩,
               ⟨(n + j.1 * w + (2 * r₀ - 1)) / w, by
                  have := hword_lt j ⟨2 * r₀ - 1, by
                    have hpos : 0 < 2 * r₀ := Nat.mul_pos (by omega) (Nat.mul_pos hc (by omega))
                    omega⟩
                  exact this⟩]
              (fun x => decodeCMOutRow fun t : Fin (2 * r₀) =>
                readBitFromWords w hw1 (extendFin (fun _ => false) x) (n + j.1 * w + t.1))
              (fun _ _ => false)
          depth_le := fun j => (dtreeReadList_depth_le _ _ _).trans (by simp [q]) } }
  have hsol : D.Solves f := by
    intro bits
    funext j
    rw [DataStructure.eval_eq]
    simp only [FiniteForest.eval_apply, D]
    have h2r_pos : 0 < 2 * r₀ := Nat.mul_pos (by omega) (Nat.mul_pos hc (by omega))
    let w0 : Fin ((n + r + w - 1) / w) :=
      ⟨(n + j.1 * w) / w, by simpa using hword_lt j ⟨0, h2r_pos⟩⟩
    let w1 : Fin ((n + r + w - 1) / w) :=
      ⟨(n + j.1 * w + (2 * r₀ - 1)) / w, hword_lt j ⟨2 * r₀ - 1, by omega⟩⟩
    have heval : (dtreeReadList [w0, w1]
          (fun x => decodeCMOutRow fun t : Fin (2 * r₀) =>
            readBitFromWords w hw1 (extendFin (fun _ => false) x) (n + j.1 * w + t.1))
          (fun _ _ => false)).eval (packBits (encodeD bits)) =
        decodeCMOutRow fun t : Fin (2 * r₀) =>
          readBitFromWords w hw1 (extendFin (fun _ => false) (packBits (encodeD bits)))
            (n + j.1 * w + t.1) := by
      refine dtreeReadList_eval _ _ _ _ fun oracle' hor => ?_
      congr 1
      funext t
      have ht_lt : t.1 < w := lt_of_lt_of_le t.2 h2r_le_w
      let wt : Fin ((n + r + w - 1) / w) := ⟨(n + j.1 * w + t.1) / w, hword_lt j t⟩
      have hdiv_w : (n + j.1 * w + t.1) / w = (n + j.1 * w) / w ∨
          (n + j.1 * w + t.1) / w = (n + j.1 * w + (2 * r₀ - 1)) / w := by
        have hlo : (n + j.1 * w) / w ≤ (n + j.1 * w + t.1) / w :=
          Nat.div_le_div_right (Nat.le_add_right _ _)
        have hhi : (n + j.1 * w + t.1) / w ≤ (n + j.1 * w + (2 * r₀ - 1)) / w :=
          Nat.div_le_div_right (by have := t.2; omega)
        have hdiff : (n + j.1 * w + (2 * r₀ - 1)) / w ≤ (n + j.1 * w) / w + 1 := by
          have hlt2 : (n + j.1 * w + (2 * r₀ - 1)) / w < (n + j.1 * w) / w + 2 := by
            rw [Nat.div_lt_iff_lt_mul hw1]
            have h1 : n + j.1 * w < ((n + j.1 * w) / w + 1) * w := by
              have := Nat.div_add_mod (n + j.1 * w) w
              have := Nat.mod_lt (n + j.1 * w) hw1
              rw [add_mul, one_mul]; linarith [mul_comm w ((n + j.1 * w) / w)]
            have h2 : 2 * r₀ - 1 < w := by omega
            rw [show (n + j.1 * w) / w + 2 = ((n + j.1 * w) / w + 1) + 1 by omega,
              add_mul, one_mul]
            omega
          omega
        omega
      have hwt_mem : wt ∈ [w0, w1] := by
        simp only [List.mem_cons]
        rcases hdiv_w with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
      have hword := hor wt hwt_mem
      have hlt_wt : (n + j.1 * w + t.1) / w < (n + r + w - 1) / w := wt.2
      simp only [readBitFromWords, extendFin_lt _ _ hlt_wt]
      exact congrFun hword _
    rw [heval]
    have hbits_eq : (fun t : Fin (2 * r₀) =>
        readBitFromWords w hw1 (extendFin (fun _ => false) (packBits (encodeD bits)))
          (n + j.1 * w + t.1)) = encodeCMOutRow (f bits j) := by
      funext t
      have ht_lt : t.1 < w := lt_of_lt_of_le t.2 h2r_le_w
      have hidx_lt : n + j.1 * w + t.1 < n + r := by
        have hjm : j.1 + 1 ≤ m := j.2
        have hjw : j.1 * w + w ≤ m * w := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hjm
        dsimp [r]; omega
      rw [readBitFromWords_packBits hw1 (encodeD bits) ⟨n + j.1 * w + t.1, hidx_lt⟩]
      have hnot : ¬ (n + j.1 * w + t.1 < n) := by omega
      have hdiv_j : (n + j.1 * w + t.1 - n) / w = j.1 := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm j.1 w,
          Nat.add_mul_div_left _ _ hw1, Nat.div_eq_of_lt ht_lt, zero_add]
      have hmod_t : (n + j.1 * w + t.1 - n) % w = t.1 := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm j.1 w,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht_lt]
      simp only [encodeD, hnot, ↓reduceDIte, hdiv_j, j.2, hmod_t, t.2]
    rw [hbits_eq]
    exact decodeCMOutRow_encodeCMOutRow r₀ (f bits j)
  exact ⟨c, C, hc, hC, m, r, w, k, q, hm2, by omega, hk4, hdiv, hw2, le_rfl, hlog, D, hsol,
    hlb hk4 hw2 le_rfl hlog hdiv D hsol⟩

/-- Non-degenerate witness inhabiting `corollary_9` at `m = 2, q = 1, w = 2`. -/
private theorem corollary_9_nonvacuous :
    ∃ (c_out C_q C_lb : ℕ), 1 ≤ c_out ∧ 1 ≤ C_q ∧ 1 ≤ C_lb ∧
      ∃ (S : PMF (Fin 2 → Fin (c_out * 2) → Bool))
        (f : DepthQForest 2 2 (Fin (c_out * 2) → Bool) 1)
        (f_hi : DepthQForest 2 2 (Fin (c_out * 2) → Bool) (C_q * 2))
        (N : ℕ) (φ : Fin 2 → Fin (c_out * 2) → DNF (Fin N)),
        1 - 2 * (2 : ℝ) ^ (-(2 : ℝ) / (2 : ℝ) ^ (C_lb * 2)) ≤ dist f.outputPMF S ∧
        f_hi.outputPMF = S ∧
        N ≤ max 1 2 ∧
        (∀ j i, (φ j i).length ≤ 4 * (2 + 1) ^ 2) ∧
        (∀ j i, ∀ t ∈ φ j i, t.length ≤ 2 + 2) ∧
        ((uniformOfFintype (Fin N → Bool)).map (fun bits j i => (φ j i).eval bits)) = S := by
  obtain ⟨c_out, C_q, C_lb, hc, hCq, hClb, h9⟩ := corollary_9
  have hlog : Real.logb 2 (2 : ℕ) ≤ ((2 : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    norm_num
  obtain ⟨S, hlb, ⟨f_hi, hf_hi⟩, ⟨N, φ, hN_le, hlen, hwidth, hdnf⟩⟩ :=
    h9 (m := 2) (q := 1) (w := 2) le_rfl hlog
  let f : DepthQForest 2 2 (Fin (c_out * 2) → Bool) 1 :=
    ⟨fun _ => .leaf (fun _ => false), fun _ => by simp⟩
  exact ⟨c_out, C_q, C_lb, hc, hCq, hClb, S, f, f_hi, N, φ, hlb f, hf_hi, hN_le, hlen, hwidth,
    hdnf⟩

end Papers.lipics_ccc_2023_26
