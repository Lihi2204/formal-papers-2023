module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Sonnleitner, "Unlocking Your Bike
   the Easy Way", arXiv:2308.10321 (v1), https://arxiv.org/abs/2308.10321, DOI:
   https://doi.org/10.1080/00029890.2024.2346070. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10321.Optimization

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Worked Examples and Variation Checks (`arXiv:2308.10321v1`)

Verifies the concrete lock configurations, optimal rotation counts, and total-variation identities
from Mathias Sonnleitner, *Unlocking Your Bike the Easy Way* (`arXiv:2308.10321v1`):

- Figure 1 (`UnlockingYourBikeTheEasyWay.tex:84`): `n = 4, N = 10`, transforming `(9, 1, 6, 7)` into
  `(9, 1, 6, 6)` in `2` suboptimal rotations versus the optimal `1` rotation.
- Example 2 (`ex:1`, `UnlockingYourBikeTheEasyWay.tex:138`): `n = 5, N = 10`, transforming
  `(0, 0, 0, 0, 0)` into `(9, 0, 9, 0, 9)` with optimal rotation count `3` (and explicit 3-step
  witness).
- Example 3 (`ex:2`, `UnlockingYourBikeTheEasyWay.tex:146`): `n = 9, N = 10`, transforming
  `(0, 0, 0, 0, 0, 0, 0, 0, 0)` into `(9, 8, 7, 6, 5, 4, 3, 2, 1)` with optimal rotation count
  `9`.
- Figure 3 (`fig:solution-example`, `UnlockingYourBikeTheEasyWay.tex:461`): `n = 15, N = 7`,
  `f^{\mathrm{diff}} = (2, 4, 6, 2, 3, 2, 2, 6, 5, 2, 1, 0, 5, 1, 6)`, with positive jumps
  `{5, 5, 4, 2, 2, 2, 1}`, negative jumps `{-6, -4, -4, -3, -1, -1, -1, -1}`, optimal gain `7`,
  optimal rotation count `21 - 7 = 14`, and total variation
  `V((f^{\mathrm{diff}})^{\mathrm{ext}}) = 42`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2308_10321

public section

private theorem eq_of_perm_of_pairwise_ge :
    ∀ (l₁ l₂ : List ℕ),
      l₁.Pairwise (fun a b ↦ b ≤ a) →
      l₂.Pairwise (fun a b ↦ b ≤ a) →
      l₁.Perm l₂ →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, hperm => by
    have := hperm.length_eq
    simp at this
  | x :: xs, [], _, _, hperm => by
    have := hperm.length_eq
    simp at this
  | x :: xs, y :: ys, hp1, hp2, hperm => by
    rw [List.pairwise_cons] at hp1 hp2
    have hx_mem : x ∈ y :: ys := hperm.mem_iff.mp (List.mem_cons_self ..)
    have hy_mem : y ∈ x :: xs := hperm.symm.mem_iff.mp (List.mem_cons_self ..)
    have hxy : x ≤ y := by
      rcases List.mem_cons.mp hx_mem with rfl | hx_ys
      · exact le_rfl
      · exact hp2.1 x hx_ys
    have hyx : y ≤ x := by
      rcases List.mem_cons.mp hy_mem with rfl | hy_xs
      · exact le_rfl
      · exact hp1.1 y hy_xs
    have heq : x = y := le_antisymm hxy hyx
    subst heq
    congr 1
    exact eq_of_perm_of_pairwise_ge xs ys hp1.2 hp2.2 (List.Perm.cons_inv hperm)

private theorem getD_map_eq {α β : Type*} (l : List α) (f : α → β) (x₀ : α) (y₀ : β)
    {k : ℕ} (hk : k < l.length) :
    f (l.getD k x₀) = (l.map f).getD k y₀ := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem sortedPosJumps_map_eq {n : ℕ} (g : Fin n → ℤ) (target : List ℕ)
    (htarget_pw : target.Pairwise (fun a b ↦ b ≤ a))
    (htarget_perm : ((posJumps n g).toList.map (fun i ↦ (fwdDiff n g i).natAbs)).Perm target) :
    (sortedPosJumps n g).map (fun i ↦ (fwdDiff n g i).natAbs) = target := by
  refine eq_of_perm_of_pairwise_ge _ target ?_ htarget_pw ?_
  · exact (sortedPosJumps_pairwise n g).map _ (fun _ _ h ↦ h)
  · exact ((sortedPosJumps_perm n g).map _).trans htarget_perm

private theorem sortedNegJumps_map_eq {n : ℕ} (g : Fin n → ℤ) (target : List ℕ)
    (htarget_pw : target.Pairwise (fun a b ↦ b ≤ a))
    (htarget_perm : ((negJumps n g).toList.map (fun i ↦ (fwdDiff n g i).natAbs)).Perm target) :
    (sortedNegJumps n g).map (fun i ↦ (fwdDiff n g i).natAbs) = target := by
  refine eq_of_perm_of_pairwise_ge _ target ?_ htarget_pw ?_
  · exact (sortedNegJumps_pairwise n g).map _ (fun _ _ h ↦ h)
  · exact ((sortedNegJumps_perm n g).map _).trans htarget_perm

private theorem optimalFormula_eq_of_jump_lists {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) (posTarget negTarget : List ℕ)
    (hpos_pw : posTarget.Pairwise (fun a b ↦ b ≤ a))
    (hneg_pw : negTarget.Pairwise (fun a b ↦ b ≤ a))
    (hpos_perm : ((posJumps n (combToInt (diffComb fUnlock fLock))).toList.map
      (fun i ↦ (fwdDiff n (combToInt (diffComb fUnlock fLock)) i).natAbs)).Perm posTarget)
    (hneg_perm : ((negJumps n (combToInt (diffComb fUnlock fLock))).toList.map
      (fun i ↦ (fwdDiff n (combToInt (diffComb fUnlock fLock)) i).natAbs)).Perm negTarget) :
    optimalFormula fUnlock fLock =
      (∑ i : Fin (n + 1), (fwdDiff n (combToInt (diffComb fUnlock fLock)) i).natAbs) / 2 -
        ∑ k ∈ Finset.range (min posTarget.length negTarget.length),
          (((posTarget.getD k 0 : ℤ) + (negTarget.getD k 0 : ℤ)) - (N : ℤ)).toNat := by
  rw [optimalFormula_def]
  dsimp only
  set g := combToInt (diffComb fUnlock fLock)
  set d := fwdDiff n g
  have hps := sortedPosJumps_map_eq g posTarget hpos_pw hpos_perm
  have hns := sortedNegJumps_map_eq g negTarget hneg_pw hneg_perm
  have hlen_ps : (sortedPosJumps n g).length = posTarget.length := by
    rw [← List.length_map (f := fun i ↦ (d i).natAbs), hps]
  have hlen_ns : (sortedNegJumps n g).length = negTarget.length := by
    rw [← List.length_map (f := fun i ↦ (d i).natAbs), hns]
  rw [hlen_ps, hlen_ns]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_ps : k < (sortedPosJumps n g).length := by omega
  have hk_ns : k < (sortedNegJumps n g).length := by omega
  have h1 : (d ((sortedPosJumps n g).getD k 0)).natAbs = posTarget.getD k 0 := by
    rw [getD_map_eq (sortedPosJumps n g) (fun i ↦ (d i).natAbs) 0 0 hk_ps, hps]
  have h2 : (d ((sortedNegJumps n g).getD k 0)).natAbs = negTarget.getD k 0 := by
    rw [getD_map_eq (sortedNegJumps n g) (fun i ↦ (d i).natAbs) 0 0 hk_ns, hns]
  rw [h1, h2]

private theorem multiset_toList_perm_of_eq {α : Type*}
    (s : Finset α) (f : α → ℕ) (l : List ℕ)
    (h : s.val.map f = (l : Multiset ℕ)) :
    (s.toList.map f).Perm l := by
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList, h]

private theorem fwdDiff_val_eq (n : ℕ) (f : Fin n → ℤ) (i : Fin (n + 1)) :
    fwdDiff n f i =
      (if h1 : i.1 < n then f ⟨i.1, h1⟩ else 0) -
        (if h0 : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0) := by
  rw [fwdDiff_def]
  congr 1
  · split_ifs with h1
    · have heq : ((i : ℤ) + 1) = ((⟨i.1, h1⟩ : Fin n) : ℤ) + 1 := rfl
      rw [heq, extZero_fin]
    · have hi : i.1 = n := by omega
      have heq : ((i : ℤ) + 1) = (n : ℤ) + 1 := by exact_mod_cast congrArg (· + 1) hi
      rw [heq, extZero_succ_last]
  · split_ifs with h0
    · have heq : (i : ℤ) = ((⟨i.1 - 1, by omega⟩ : Fin n) : ℤ) + 1 := by
        have : i.1 = (i.1 - 1) + 1 := by omega
        exact_mod_cast this
      rw [heq, extZero_fin]
    · have hi : i.1 = 0 := by omega
      have heq : (i : ℤ) = 0 := by exact_mod_cast hi
      rw [heq, extZero_zero]

private theorem diffComb_val_nat {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) (i : Fin n) :
    (diffComb fUnlock fLock i : ℕ) = (((fUnlock i : ℤ) - (fLock i : ℤ)).emod N).toNat := by
  have h := diffComb_val fUnlock fLock i
  exact Int.ofNat.inj (h.trans (Int.toNat_of_nonneg (Int.emod_nonneg _
    (Int.ofNat_ne_zero.mpr (NeZero.ne N)))).symm)

private theorem isRotationSeq_of_pointwise {n N : ℕ} [NeZero N]
    (fUnlock fLock : Combination n N) (rs : List (Rotation n))
    (h : ∀ i : Fin n,
      ((fLock i : ℤ) +
        (rs.map (fun r ↦ r.dir * (if r.a ≤ i ∧ i ≤ r.b then 1 else 0))).sum).emod N =
      (fUnlock i : ℤ)) :
    IsRotationSeq fUnlock fLock rs := by
  rw [isRotationSeq_iff]
  funext i
  ext
  have hi := applyRotations_val rs fLock i
  simp only [intervalInd_def] at hi
  exact Int.ofNat.inj (hi.trans (h i))

/-- Initial combination `(9, 1, 6, 7)` in Figure 1 (`UnlockingYourBikeTheEasyWay.tex:84`). -/
def fig1Lock : Combination 4 10 := ![9, 1, 6, 7]

/-- Target combination `(9, 1, 6, 6)` in Figure 1 (`UnlockingYourBikeTheEasyWay.tex:84`). -/
def fig1Unlock : Combination 4 10 := ![9, 1, 6, 6]

/-- Suboptimal 2-rotation sequence from Figure 1: rotate `[1, 4]` by `-1`, then `[1, 3]` by `+1`. -/
def fig1TwoStepRotations : List (Rotation 4) :=
  [⟨0, 3, by decide, -1, Or.inr rfl⟩, ⟨0, 2, by decide, 1, Or.inl rfl⟩]

/-- Optimal 1-rotation sequence from Figure 1: rotate dial `4` by `-1`. -/
def fig1OptimalRotations : List (Rotation 4) :=
  [⟨3, 3, by decide, -1, Or.inr rfl⟩]

theorem fig1TwoStepRotations_spec :
    IsRotationSeq fig1Unlock fig1Lock fig1TwoStepRotations ∧ fig1TwoStepRotations.length = 2 := by
  refine ⟨isRotationSeq_of_pointwise _ _ _ fun i ↦ ?_, rfl⟩
  dsimp [fig1Lock, fig1Unlock, fig1TwoStepRotations]
  fin_cases i <;> decide

theorem fig1OptimalRotations_spec :
    IsRotationSeq fig1Unlock fig1Lock fig1OptimalRotations ∧
      fig1OptimalRotations.length = 1 ∧
      optimalFormula fig1Unlock fig1Lock = 1 := by
  refine ⟨isRotationSeq_of_pointwise _ _ _ fun i ↦ ?_, rfl, ?_⟩
  · dsimp [fig1Lock, fig1Unlock, fig1OptimalRotations]
    fin_cases i <;> decide
  · have hpos_set : posJumps 4 (combToInt (diffComb fig1Unlock fig1Lock)) = {3} := by
      ext i
      simp only [mem_posJumps, fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
      dsimp [fig1Unlock, fig1Lock]
      fin_cases i <;> decide
    have hneg_set : negJumps 4 (combToInt (diffComb fig1Unlock fig1Lock)) = {4} := by
      ext i
      simp only [mem_negJumps, fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
      dsimp [fig1Unlock, fig1Lock]
      fin_cases i <;> decide
    have h := optimalFormula_eq_of_jump_lists fig1Unlock fig1Lock [9] [9]
      (by decide) (by decide)
      (multiset_toList_perm_of_eq _ _ _ (by
        rw [hpos_set]
        simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
        dsimp [fig1Unlock, fig1Lock]
        decide))
      (multiset_toList_perm_of_eq _ _ _ (by
        rw [hneg_set]
        simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
        dsimp [fig1Unlock, fig1Lock]
        decide))
    rw [h]
    simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
    dsimp [fig1Unlock, fig1Lock]
    decide

/-- Target combination `(9, 0, 9, 0, 9)` in Example 2 (`ex:1`). -/
def ex1Unlock : Combination 5 10 := ![9, 0, 9, 0, 9]

/-- Explicit 3-rotation solution from Example 2 (`ex:1`):
`[1..5]` by `-1`, `[2]` by `+1`, `[4]` by `+1`. -/
def ex1ThreeStepRotations : List (Rotation 5) :=
  [⟨0, 4, by decide, -1, Or.inr rfl⟩,
   ⟨1, 1, by decide, 1, Or.inl rfl⟩,
   ⟨3, 3, by decide, 1, Or.inl rfl⟩]

theorem ex1_optimal_eq_three :
    optimalFormula ex1Unlock (fun _ ↦ 0) = 3 ∧
      IsRotationSeq ex1Unlock (fun _ ↦ 0) ex1ThreeStepRotations ∧
      ex1ThreeStepRotations.length = 3 := by
  refine ⟨?_, isRotationSeq_of_pointwise _ _ _ fun i ↦ ?_, rfl⟩
  · have hpos_set : posJumps 5 (combToInt (diffComb ex1Unlock (fun _ ↦ 0))) = {0, 2, 4} := by
      ext i
      simp only [mem_posJumps, fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
      dsimp [ex1Unlock]
      fin_cases i <;> decide
    have hneg_set : negJumps 5 (combToInt (diffComb ex1Unlock (fun _ ↦ 0))) = {1, 3, 5} := by
      ext i
      simp only [mem_negJumps, fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
      dsimp [ex1Unlock]
      fin_cases i <;> decide
    have h := optimalFormula_eq_of_jump_lists ex1Unlock (fun _ ↦ 0) [9, 9, 9] [9, 9, 9]
      (by decide) (by decide)
      (multiset_toList_perm_of_eq _ _ _ (by
        rw [hpos_set]
        simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
        dsimp [ex1Unlock]
        decide))
      (multiset_toList_perm_of_eq _ _ _ (by
        rw [hneg_set]
        simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
        dsimp [ex1Unlock]
        decide))
    rw [h]
    simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
    dsimp [ex1Unlock]
    decide
  · dsimp [ex1Unlock, ex1ThreeStepRotations]
    fin_cases i <;> decide

/-- Target combination `(9, 8, 7, 6, 5, 4, 3, 2, 1)` in Example 3 (`ex:2`). -/
def ex2Unlock : Combination 9 10 := ![9, 8, 7, 6, 5, 4, 3, 2, 1]

theorem ex2_optimal_eq_nine :
    optimalFormula ex2Unlock (fun _ ↦ 0) = 9 ∧
      IsRotationSeq ex2Unlock (fun _ ↦ 0) (optimalRotations ex2Unlock (fun _ ↦ 0)) ∧
      (optimalRotations ex2Unlock (fun _ ↦ 0)).length = 9 := by
  have hopt : optimalFormula ex2Unlock (fun _ ↦ 0) = 9 := by
    have hpos_set : posJumps 9 (combToInt (diffComb ex2Unlock (fun _ ↦ 0))) = {0} := by
      ext i
      simp only [mem_posJumps, fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
      dsimp [ex2Unlock]
      fin_cases i <;> decide
    have hneg_set : negJumps 9 (combToInt (diffComb ex2Unlock (fun _ ↦ 0))) =
        {1, 2, 3, 4, 5, 6, 7, 8, 9} := by
      ext i
      simp only [mem_negJumps, fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
      dsimp [ex2Unlock]
      fin_cases i <;> decide
    have h := optimalFormula_eq_of_jump_lists ex2Unlock (fun _ ↦ 0)
      [9] [1, 1, 1, 1, 1, 1, 1, 1, 1]
      (by decide) (by decide)
      (multiset_toList_perm_of_eq _ _ _ (by
        rw [hpos_set]
        simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
        dsimp [ex2Unlock]
        decide))
      (multiset_toList_perm_of_eq _ _ _ (by
        rw [hneg_set]
        simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
        dsimp [ex2Unlock]
        decide))
    rw [h]
    simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
    dsimp [ex2Unlock]
    decide
  refine ⟨hopt, isRotationSeq_optimalRotations _ _, ?_⟩
  rw [length_optimalRotations, hopt]

/-- Difference combination `f^{\mathrm{diff}} = (2, 4, 6, 2, 3, 2, 2, 6, 5, 2, 1, 0, 5, 1, 6)`
with `n = 15, N = 7` from Figure 3 (`fig:solution-example`). -/
def fig3DiffComb : Combination 15 7 := ![2, 4, 6, 2, 3, 2, 2, 6, 5, 2, 1, 0, 5, 1, 6]

theorem fig3_optimal_eq_fourteen :
    optimalFormula fig3DiffComb (fun _ ↦ 0) = 14 ∧
      IsRotationSeq fig3DiffComb (fun _ ↦ 0) (optimalRotations fig3DiffComb (fun _ ↦ 0)) ∧
      (optimalRotations fig3DiffComb (fun _ ↦ 0)).length = 14 ∧
      intCost 15 (combToInt fig3DiffComb) = 21 ∧
      eVariationOn (fun x ↦ (rescaledExt 15 (combToInt fig3DiffComb) x : ℝ)) (Set.Icc 0 2) =
        ENNReal.ofReal 42 := by
  have hopt : optimalFormula fig3DiffComb (fun _ ↦ 0) = 14 := by
    have hpos_set : posJumps 15 (combToInt (diffComb fig3DiffComb (fun _ ↦ 0))) =
        {0, 1, 2, 4, 7, 12, 14} := by
      ext i
      simp only [mem_posJumps, fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
      dsimp [fig3DiffComb]
      fin_cases i <;> decide
    have hneg_set : negJumps 15 (combToInt (diffComb fig3DiffComb (fun _ ↦ 0))) =
        {3, 5, 8, 9, 10, 11, 13, 15} := by
      ext i
      simp only [mem_negJumps, fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
      dsimp [fig3DiffComb]
      fin_cases i <;> decide
    have h := optimalFormula_eq_of_jump_lists fig3DiffComb (fun _ ↦ 0)
      [5, 5, 4, 2, 2, 2, 1] [6, 4, 4, 3, 1, 1, 1, 1]
      (by decide) (by decide)
      (multiset_toList_perm_of_eq _ _ _ (by
        rw [hpos_set]
        simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
        dsimp [fig3DiffComb]
        decide))
      (multiset_toList_perm_of_eq _ _ _ (by
        rw [hneg_set]
        simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
        dsimp [fig3DiffComb]
        decide))
    rw [h]
    simp only [fwdDiff_val_eq, combToInt_apply, diffComb_val_nat]
    dsimp [fig3DiffComb]
    decide
  have hcost : intCost 15 (combToInt fig3DiffComb) = 21 := by
    rw [intCost_eq_sum_intPosPart]
    simp only [intPosPart_def, fwdDiff_val_eq, combToInt_apply]
    dsimp [fig3DiffComb]
    decide
  refine ⟨hopt, isRotationSeq_optimalRotations _ _, ?_, hcost, ?_⟩
  · rw [length_optimalRotations, hopt]
  · rw [eVariationOn_rescaledExt_eq_two_mul_intCost 15 (by decide) _ le_rfl (by norm_num), hcost]
    norm_num

end

end Papers.arxiv_2308_10321
