module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04113.CycleOrderDescent

/-!
# Cycle Splitting and Merging on `CycleOrderedWeightedPerm`

This module defines cycle-index helpers (`cycleIndexOfElem`, `cyclePredIndex`, `cyclePredOfElem`)
and the inverse cycle-surgery operations `splitCycleCOWP` and `mergeCycleCOWP` on
`CycleOrderedWeightedPerm n`, preserving the convention that the cycle containing `0` is ordered
last and bounding the change in `descentCount`.

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.cycleIndexOfElem`,
  `Papers.arxiv_2303_04113.Combinatorics.cyclePredIndex`,
  `Papers.arxiv_2303_04113.Combinatorics.cyclePredOfElem`:
  cycle-position lookup and cyclic predecessor of a cycle inside `CycleOrderedWeightedPerm n`.
- `Papers.arxiv_2303_04113.Combinatorics.splitCycleCOWP`,
  `Papers.arxiv_2303_04113.Combinatorics.mergeCycleCOWP`:
  inverse cycle-splitting and cycle-merging constructors on `CycleOrderedWeightedPerm n` with
  `descentCount` bounds (`0` or `+1`) used by `f₁` and `f₂`.

## Source correspondence

In `main.tex` (Section 4):

- Theorem 4.3 (`\label{thm:positivity}`, lines 512–564):
  `Combinatorics.splitCycleCOWP`, `Combinatorics.mergeCycleCOWP`, `Combinatorics.cyclePredOfElem`.

## Formalization Notes

None (the Theorem 4.3 `k = n - 1, m = 2` erratum is repaired in
`Papers.arxiv_2303_04113.EhrhartPositivity`).
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Finset

namespace Combinatorics

section CycleSurgeryCOWP

/-- Extensionality for `CycleOrderedWeightedPerm n` in terms of `perm`, `orderedCycle`, and
`weight` on `permCycles`. -/
lemma cycleOrderedWeightedPerm_eq_of_orderedCycle {n : ℕ}
    {x₁ x₂ : CycleOrderedWeightedPerm n} (hp : x₁.perm = x₂.perm)
    (ho : ∀ j : Fin #(permCycles x₁.perm),
      x₁.orderedCycle j = x₂.orderedCycle (finCongr (by rw [hp]) j))
    (hw : ∀ C ∈ permCycles x₁.perm, x₁.weight C = x₂.weight C) :
    x₁ = x₂ := by
  cases x₁ with
  | mk perm₁ orderPerm₁ last₁ weight₁ hnot₁ =>
    cases x₂ with
    | mk perm₂ orderPerm₂ last₂ weight₂ hnot₂ =>
      dsimp only at hp ho hw
      subst hp
      have ho' : orderPerm₁ = orderPerm₂ :=
        Equiv.ext fun j ↦ permSortedCycle_injective perm₁ (ho j)
      subst ho'
      congr
      funext C
      by_cases hC : C ∈ permCycles perm₁
      · exact hw C hC
      · rw [hnot₁ C hC, hnot₂ C hC]

/-- The unique index `j : Fin #(permCycles x.perm)` such that
`x.orderedCycle j = permCycleOfElem x.perm z`. -/
noncomputable def cycleIndexOfElem {n : ℕ} (x : CycleOrderedWeightedPerm n) (z : Fin n) :
    Fin #(permCycles x.perm) :=
  x.orderedCycleEquiv.symm
    ⟨permCycleOfElem x.perm z, permCycleOfElem_mem_permCycles x.perm z⟩

lemma orderedCycle_cycleIndexOfElem {n : ℕ} (x : CycleOrderedWeightedPerm n) (z : Fin n) :
    x.orderedCycle (cycleIndexOfElem x z) = permCycleOfElem x.perm z :=
  congr_arg Subtype.val (x.orderedCycleEquiv.apply_symm_apply _)

lemma cycleIndexOfElem_eq_of_orderedCycle_eq {n : ℕ} (x : CycleOrderedWeightedPerm n)
    {z : Fin n} {j : Fin #(permCycles x.perm)}
    (h : x.orderedCycle j = permCycleOfElem x.perm z) :
    cycleIndexOfElem x z = j :=
  x.orderedCycle_injective ((orderedCycle_cycleIndexOfElem x z).trans h.symm)

/-- Cyclic predecessor index on `Fin m` (`2 ≤ m`): maps `0` to `m - 1` and `j > 0` to `j - 1`. -/
def cyclePredIndex (m : ℕ) (hm : 2 ≤ m) (j : Fin m) : Fin m :=
  if j.val = 0 then ⟨m - 1, by omega⟩ else ⟨j.val - 1, by omega⟩

/-- The cyclic predecessor of `permCycleOfElem x.perm b` in the cycle order of `x` (when
`2 ≤ #(permCycles x.perm)`). -/
noncomputable def cyclePredOfElem {n : ℕ} (x : CycleOrderedWeightedPerm n)
    (b : Fin n) : Finset (Fin n) :=
  if h2 : 2 ≤ #(permCycles x.perm) then
    x.orderedCycle (cyclePredIndex #(permCycles x.perm) h2 (cycleIndexOfElem x b))
  else
    ∅

/-- Splits `permCycleOfElem x.perm b` at `a` (`a ∈ permCycleOfElem x.perm b`, `a ≠ b`) inside
`x : CycleOrderedWeightedPerm n` with cycle weights `w`. If `0 ∈ permCycleOfElem (splitCyclePerm
x.perm a b) a`, the back cycle `permCycleOfElem (splitCyclePerm x.perm a b) b` is prepended at
position `0` and `permCycleOfElem (splitCyclePerm x.perm a b) a` stays last; otherwise `(Cf, Cb)`
replaces `permCycleOfElem x.perm b` in place. -/
noncomputable def splitCycleCOWP {n : ℕ} (hn0 : 0 < n) (x : CycleOrderedWeightedPerm n)
    (hm2 : 2 ≤ #(permCycles x.perm)) {a b : Fin n}
    (ha : a ∈ permCycleOfElem x.perm b) (hne : a ≠ b) (w : Finset (Fin n) → ℕ) :
    CycleOrderedWeightedPerm n :=
  let m := #(permCycles x.perm)
  let σ' := splitCyclePerm x.perm a b
  let Cf := permCycleOfElem σ' a
  let Cb := permCycleOfElem σ' b
  let j₀ := cycleIndexOfElem x b
  if h0Cf : ⟨0, hn0⟩ ∈ Cf then
    let cyc' : Fin (m + 1) → Finset (Fin n) := fun i ↦
      if hi0 : i.val = 0 then Cb
      else if hil : i.val = m then Cf
      else x.orderedCycle ⟨i.val - 1, by omega⟩
    have h0Cb_eq : permCycleOfElem x.perm ⟨0, hn0⟩ = permCycleOfElem x.perm b := by
      obtain ⟨_, hun⟩ := permCycleOfElem_splitCyclePerm_union ha hne
      have h0Cb : ⟨0, hn0⟩ ∈ permCycleOfElem x.perm b :=
        hun ▸ Finset.mem_union_left _ h0Cf
      exact (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b) h0Cb).symm
    have hj0_last : j₀ = ⟨m - 1, by omega⟩ :=
      cycleIndexOfElem_eq_of_orderedCycle_eq x
        ((x.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)).trans h0Cb_eq)
    have hmem' : ∀ i, cyc' i ∈ permCycles σ' := by
      intro i
      dsimp [cyc']
      split_ifs with hi0 hil
      · exact permCycleOfElem_mem_permCycles σ' b
      · exact permCycleOfElem_mem_permCycles σ' a
      · have hne_b : x.orderedCycle ⟨i.val - 1, by omega⟩ ≠ permCycleOfElem x.perm b := by
          intro heq
          have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq x heq
          have := congr_arg Fin.val (hidx.symm.trans hj0_last); dsimp at this; omega
        obtain ⟨z, hz_eq⟩ := (mem_permCycles_iff x.perm).mp (x.orderedCycle_mem_permCycles _)
        have hz_not : z ∉ permCycleOfElem x.perm b := fun hzb ↦
          hne_b (hz_eq.symm.trans
            (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b) hzb).symm)
        rw [← hz_eq, ← permCycleOfElem_splitCyclePerm_of_not_mem ha hz_not]
        exact permCycleOfElem_mem_permCycles σ' z
    have hinj' : Function.Injective cyc' := by
      intro i₁ i₂ h
      obtain ⟨hdj, hun⟩ := permCycleOfElem_splitCyclePerm_union ha hne
      have hneAB : Cf ≠ Cb := fun heq ↦
        Finset.disjoint_left.mp hdj (self_mem_permCycleOfElem σ' a)
          (by change a ∈ Cb; rw [← heq]; exact self_mem_permCycleOfElem σ' a)
      have hCb_sub : Cb ⊆ permCycleOfElem x.perm b := fun z hz ↦
        hun ▸ Finset.mem_union_right _ hz
      have hCf_sub : Cf ⊆ permCycleOfElem x.perm b := fun z hz ↦
        hun ▸ Finset.mem_union_left _ hz
      dsimp [cyc'] at h
      split_ifs at h
      · exact Fin.ext (by omega)
      · exact absurd h.symm hneAB
      · exfalso
        have hne_b : x.orderedCycle ⟨i₂.val - 1, by omega⟩ ≠ permCycleOfElem x.perm b :=
          fun heq ↦ by
            have := congr_arg Fin.val
              ((cycleIndexOfElem_eq_of_orderedCycle_eq x heq).symm.trans hj0_last)
            dsimp at this; omega
        have hdj_i := disjoint_of_mem_permCycles (x.orderedCycle_mem_permCycles _)
          (permCycleOfElem_mem_permCycles x.perm b) hne_b
        exact Finset.disjoint_left.mp hdj_i
          (h ▸ self_mem_permCycleOfElem σ' b) (hCb_sub (self_mem_permCycleOfElem σ' b))
      · exact absurd h hneAB
      · exact Fin.ext (by omega)
      · exfalso
        have hne_b : x.orderedCycle ⟨i₂.val - 1, by omega⟩ ≠ permCycleOfElem x.perm b :=
          fun heq ↦ by
            have := congr_arg Fin.val
              ((cycleIndexOfElem_eq_of_orderedCycle_eq x heq).symm.trans hj0_last)
            dsimp at this; omega
        have hdj_i := disjoint_of_mem_permCycles (x.orderedCycle_mem_permCycles _)
          (permCycleOfElem_mem_permCycles x.perm b) hne_b
        exact Finset.disjoint_left.mp hdj_i
          (h ▸ self_mem_permCycleOfElem σ' a) (hCf_sub (self_mem_permCycleOfElem σ' a))
      · exfalso
        have hne_b : x.orderedCycle ⟨i₁.val - 1, by omega⟩ ≠ permCycleOfElem x.perm b :=
          fun heq ↦ by
            have := congr_arg Fin.val
              ((cycleIndexOfElem_eq_of_orderedCycle_eq x heq).symm.trans hj0_last)
            dsimp at this; omega
        have hdj_i := disjoint_of_mem_permCycles (x.orderedCycle_mem_permCycles _)
          (permCycleOfElem_mem_permCycles x.perm b) hne_b
        exact Finset.disjoint_left.mp hdj_i
          (h.symm ▸ self_mem_permCycleOfElem σ' b) (hCb_sub (self_mem_permCycleOfElem σ' b))
      · exfalso
        have hne_b : x.orderedCycle ⟨i₁.val - 1, by omega⟩ ≠ permCycleOfElem x.perm b :=
          fun heq ↦ by
            have := congr_arg Fin.val
              ((cycleIndexOfElem_eq_of_orderedCycle_eq x heq).symm.trans hj0_last)
            dsimp at this; omega
        have hdj_i := disjoint_of_mem_permCycles (x.orderedCycle_mem_permCycles _)
          (permCycleOfElem_mem_permCycles x.perm b) hne_b
        exact Finset.disjoint_left.mp hdj_i
          (h.symm ▸ self_mem_permCycleOfElem σ' a) (hCf_sub (self_mem_permCycleOfElem σ' a))
      · have hidx := x.orderedCycle_injective h
        have := congr_arg Fin.val hidx; dsimp at this
        exact Fin.ext (by omega)
    have hcard' : #(permCycles σ') = m + 1 := (permCycles_splitCyclePerm ha hne).2
    have hlast' : cyc' ⟨m + 1 - 1, by omega⟩ = permCycleOfElem σ' ⟨0, hn0⟩ := by
      dsimp [cyc']
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ' a) h0Cf
    mkCOWPOfOrderedCycles hn0 (by omega) σ' cyc' hmem' hinj' hcard' hlast' w
  else
    let cyc' : Fin (m + 1) → Finset (Fin n) := fun i ↦
      if hlt : i.val < j₀.val then x.orderedCycle ⟨i.val, by omega⟩
      else if heq : i.val = j₀.val then Cf
      else if heq1 : i.val = j₀.val + 1 then Cb
      else x.orderedCycle ⟨i.val - 1, by omega⟩
    have hmem' : ∀ i, cyc' i ∈ permCycles σ' := by
      intro i
      dsimp [cyc']
      split_ifs with hlt heq heq1
      · have hne_b : x.orderedCycle ⟨i.val, by omega⟩ ≠ permCycleOfElem x.perm b := by
          intro h; have := congr_arg Fin.val (cycleIndexOfElem_eq_of_orderedCycle_eq x h)
          dsimp at this; omega
        obtain ⟨z, hz_eq⟩ := (mem_permCycles_iff x.perm).mp (x.orderedCycle_mem_permCycles _)
        have hz_not : z ∉ permCycleOfElem x.perm b := fun hzb ↦
          hne_b (hz_eq.symm.trans
            (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b) hzb).symm)
        rw [← hz_eq, ← permCycleOfElem_splitCyclePerm_of_not_mem ha hz_not]
        exact permCycleOfElem_mem_permCycles σ' z
      · exact permCycleOfElem_mem_permCycles σ' a
      · exact permCycleOfElem_mem_permCycles σ' b
      · have hne_b : x.orderedCycle ⟨i.val - 1, by omega⟩ ≠ permCycleOfElem x.perm b := by
          intro h; have := congr_arg Fin.val (cycleIndexOfElem_eq_of_orderedCycle_eq x h)
          dsimp at this; omega
        obtain ⟨z, hz_eq⟩ := (mem_permCycles_iff x.perm).mp (x.orderedCycle_mem_permCycles _)
        have hz_not : z ∉ permCycleOfElem x.perm b := fun hzb ↦
          hne_b (hz_eq.symm.trans
            (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b) hzb).symm)
        rw [← hz_eq, ← permCycleOfElem_splitCyclePerm_of_not_mem ha hz_not]
        exact permCycleOfElem_mem_permCycles σ' z
    have hinj' : Function.Injective cyc' := by
      obtain ⟨hdj, hun⟩ := permCycleOfElem_splitCyclePerm_union ha hne
      have hneAB : Cf ≠ Cb := fun h ↦
        Finset.disjoint_left.mp hdj (self_mem_permCycleOfElem σ' a)
          (by change a ∈ Cb; rw [← h]; exact self_mem_permCycleOfElem σ' a)
      have hnot_old : ∀ (k : Fin m), k ≠ j₀ →
          x.orderedCycle k ≠ Cf ∧ x.orderedCycle k ≠ Cb := by
        intro k hk
        have hne_b : x.orderedCycle k ≠ permCycleOfElem x.perm b := fun h ↦
          hk (cycleIndexOfElem_eq_of_orderedCycle_eq x h).symm
        have hdj_k := disjoint_of_mem_permCycles (x.orderedCycle_mem_permCycles k)
          (permCycleOfElem_mem_permCycles x.perm b) hne_b
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have ha_mem : a ∈ x.orderedCycle k := h ▸ self_mem_permCycleOfElem σ' a
          exact Finset.disjoint_left.mp hdj_k ha_mem ha
        · have hb_mem : b ∈ x.orderedCycle k := h ▸ self_mem_permCycleOfElem σ' b
          exact Finset.disjoint_left.mp hdj_k hb_mem (self_mem_permCycleOfElem x.perm b)
      intro i₁ i₂ h
      dsimp [cyc'] at h
      split_ifs at h
      · have := congr_arg Fin.val (x.orderedCycle_injective h); dsimp at this
        exact Fin.ext (by omega)
      · exact absurd h (hnot_old ⟨i₁.val, by omega⟩
          (fun heq' ↦ by have := congr_arg Fin.val heq'; dsimp at this; omega)).1
      · exact absurd h (hnot_old ⟨i₁.val, by omega⟩
          (fun heq' ↦ by have := congr_arg Fin.val heq'; dsimp at this; omega)).2
      · have := congr_arg Fin.val (x.orderedCycle_injective h); dsimp at this
        exact Fin.ext (by omega)
      · exact absurd h.symm (hnot_old ⟨i₂.val, by omega⟩
          (fun heq' ↦ by have := congr_arg Fin.val heq'; dsimp at this; omega)).1
      · exact Fin.ext (by omega)
      · exact absurd h hneAB
      · exact absurd h.symm (hnot_old ⟨i₂.val - 1, by omega⟩
          (fun heq' ↦ by have := congr_arg Fin.val heq'; dsimp at this; omega)).1
      · exact absurd h.symm (hnot_old ⟨i₂.val, by omega⟩
          (fun heq' ↦ by have := congr_arg Fin.val heq'; dsimp at this; omega)).2
      · exact absurd h.symm hneAB
      · exact Fin.ext (by omega)
      · exact absurd h.symm (hnot_old ⟨i₂.val - 1, by omega⟩
          (fun heq' ↦ by have := congr_arg Fin.val heq'; dsimp at this; omega)).2
      · have := congr_arg Fin.val (x.orderedCycle_injective h); dsimp at this
        exact Fin.ext (by omega)
      · exact absurd h (hnot_old ⟨i₁.val - 1, by omega⟩
          (fun heq' ↦ by have := congr_arg Fin.val heq'; dsimp at this; omega)).1
      · exact absurd h (hnot_old ⟨i₁.val - 1, by omega⟩
          (fun heq' ↦ by have := congr_arg Fin.val heq'; dsimp at this; omega)).2
      · have := congr_arg Fin.val (x.orderedCycle_injective h); dsimp at this
        exact Fin.ext (by omega)
    have hcard' : #(permCycles σ') = m + 1 := (permCycles_splitCyclePerm ha hne).2
    have hlast' : cyc' ⟨m + 1 - 1, by omega⟩ = permCycleOfElem σ' ⟨0, hn0⟩ := by
      have hj0_lt := j₀.isLt
      by_cases hj0_last : j₀.val = m - 1
      · dsimp [cyc']
        rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        obtain ⟨_, hun⟩ := permCycleOfElem_splitCyclePerm_union ha hne
        have h0_mem : ⟨0, hn0⟩ ∈ permCycleOfElem x.perm b := by
          rw [← orderedCycle_cycleIndexOfElem x b]
          change ⟨0, hn0⟩ ∈ x.orderedCycle j₀
          rw [show j₀ = ⟨m - 1, by omega⟩ from Fin.ext hj0_last,
            x.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)]
          exact self_mem_permCycleOfElem x.perm ⟨0, hn0⟩
        rw [← hun] at h0_mem
        rcases Finset.mem_union.mp h0_mem with h0Cf' | h0Cb'
        · exact absurd h0Cf' h0Cf
        · exact eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ' b) h0Cb'
      · dsimp [cyc']
        rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [x.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)]
        have h0_not : ⟨0, hn0⟩ ∉ permCycleOfElem x.perm b := by
          intro h0b
          have hidx0 := cycleIndexOfElem_eq_of_orderedCycle_eq x
            ((x.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)).trans
              (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b) h0b).symm)
          have := congr_arg Fin.val hidx0; dsimp at this; omega
        exact (permCycleOfElem_splitCyclePerm_of_not_mem ha h0_not).symm
    mkCOWPOfOrderedCycles hn0 (by omega) σ' cyc' hmem' hinj' hcard' hlast' w

@[simp]
lemma splitCycleCOWP_perm {n : ℕ} (hn0 : 0 < n) (x : CycleOrderedWeightedPerm n)
    (hm2 : 2 ≤ #(permCycles x.perm)) {a b : Fin n}
    (ha : a ∈ permCycleOfElem x.perm b) (hne : a ≠ b) (w : Finset (Fin n) → ℕ) :
    (splitCycleCOWP hn0 x hm2 ha hne w).perm = splitCyclePerm x.perm a b := by
  dsimp [splitCycleCOWP]; split_ifs <;> rfl

@[simp]
theorem weight_splitCycleCOWP {n : ℕ} (hn0 : 0 < n) (x : CycleOrderedWeightedPerm n)
    (hm2 : 2 ≤ #(permCycles x.perm)) {a b : Fin n}
    (ha : a ∈ permCycleOfElem x.perm b) (hne : a ≠ b) (w : Finset (Fin n) → ℕ)
    (C : Finset (Fin n)) :
    (splitCycleCOWP hn0 x hm2 ha hne w).weight C =
      if C ∈ permCycles (splitCyclePerm x.perm a b) then w C else 0 := by
  unfold splitCycleCOWP
  by_cases h0 : ⟨0, hn0⟩ ∈ permCycleOfElem (splitCyclePerm x.perm a b) a
  · rw [dite_eq_left h0]; exact weight_mkCOWPOfOrderedCycles _ _ _ _ _ _ _ _ _ _
  · rw [dite_eq_right h0]; exact weight_mkCOWPOfOrderedCycles _ _ _ _ _ _ _ _ _ _

/-- `splitCycleCOWP.descentCount` is independent of the cycle-weight assignment `w`. -/
theorem descentCount_splitCycleCOWP_eq {n : ℕ} (hn0 : 0 < n) (x : CycleOrderedWeightedPerm n)
    (hm2 : 2 ≤ #(permCycles x.perm)) {a b : Fin n}
    (ha : a ∈ permCycleOfElem x.perm b) (hne : a ≠ b) (w₁ w₂ : Finset (Fin n) → ℕ) :
    (splitCycleCOWP hn0 x hm2 ha hne w₁).descentCount =
      (splitCycleCOWP hn0 x hm2 ha hne w₂).descentCount := by
  dsimp [splitCycleCOWP]
  split_ifs <;> simp only [descentCount_mkCOWPOfOrderedCycles]

private theorem orderedCycle_eq_of_eq_mkCOWP {n m : ℕ} {x : CycleOrderedWeightedPerm n}
    {hn0 : 0 < n} {hm0 : 0 < m} {σ : Equiv.Perm (Fin n)} {cyc : Fin m → Finset (Fin n)}
    {hmem : ∀ j, cyc j ∈ permCycles σ} {hinj : Function.Injective cyc}
    {hcard : #(permCycles σ) = m}
    {hlast : cyc ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ = permCycleOfElem σ ⟨0, hn0⟩}
    {w : Finset (Fin n) → ℕ}
    (h : x = mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w)
    (i : Fin #(permCycles x.perm)) :
    x.orderedCycle i = cyc (finCongr (by rw [h]; exact hcard) i) := by
  subst h
  exact orderedCycle_mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w i

/-- Cycle-order lookup for `splitCycleCOWP` when `0` belongs to the split front cycle
`permCycleOfElem (splitCyclePerm x.perm a b) a`. -/
theorem orderedCycle_splitCycleCOWP_of_mem_zero {n : ℕ} (hn0 : 0 < n)
    (x : CycleOrderedWeightedPerm n) (hm2 : 2 ≤ #(permCycles x.perm)) {a b : Fin n}
    (ha : a ∈ permCycleOfElem x.perm b) (hne : a ≠ b) (w : Finset (Fin n) → ℕ)
    (h0Cf : ⟨0, hn0⟩ ∈ permCycleOfElem (splitCyclePerm x.perm a b) a)
    (i : Fin #(permCycles (splitCycleCOWP hn0 x hm2 ha hne w).perm)) :
    (splitCycleCOWP hn0 x hm2 ha hne w).orderedCycle i =
      if i.val = 0 then permCycleOfElem (splitCyclePerm x.perm a b) b
      else if i.val = #(permCycles x.perm) then permCycleOfElem (splitCyclePerm x.perm a b) a
      else x.orderedCycle ⟨i.val - 1, by
        have hcard_eq : #(permCycles (splitCycleCOWP hn0 x hm2 ha hne w).perm) =
            #(permCycles x.perm) + 1 := by
          rw [splitCycleCOWP_perm]; exact (permCycles_splitCyclePerm ha hne).2
        have := i.isLt; omega⟩ :=
  orderedCycle_eq_of_eq_mkCOWP (by unfold splitCycleCOWP; rw [dite_eq_left h0Cf]) i

/-- Cycle-order lookup for `splitCycleCOWP` when `0` does not belong to the split front cycle
`permCycleOfElem (splitCyclePerm x.perm a b) a`. -/
theorem orderedCycle_splitCycleCOWP_of_not_mem_zero {n : ℕ} (hn0 : 0 < n)
    (x : CycleOrderedWeightedPerm n) (hm2 : 2 ≤ #(permCycles x.perm)) {a b : Fin n}
    (ha : a ∈ permCycleOfElem x.perm b) (hne : a ≠ b) (w : Finset (Fin n) → ℕ)
    (h0Cf : ⟨0, hn0⟩ ∉ permCycleOfElem (splitCyclePerm x.perm a b) a)
    (i : Fin #(permCycles (splitCycleCOWP hn0 x hm2 ha hne w).perm)) :
    (splitCycleCOWP hn0 x hm2 ha hne w).orderedCycle i =
      let j₀ := cycleIndexOfElem x b
      let σ' := splitCyclePerm x.perm a b
      if hlt : i.val < j₀.val then x.orderedCycle ⟨i.val, by
        have := j₀.isLt; omega⟩
      else if i.val = j₀.val then permCycleOfElem σ' a
      else if i.val = j₀.val + 1 then permCycleOfElem σ' b
      else x.orderedCycle ⟨i.val - 1, by
        have hcard_eq : #(permCycles (splitCycleCOWP hn0 x hm2 ha hne w).perm) =
            #(permCycles x.perm) + 1 := by
          rw [splitCycleCOWP_perm]; exact (permCycles_splitCyclePerm ha hne).2
        have := i.isLt; omega⟩ :=
  orderedCycle_eq_of_eq_mkCOWP (by unfold splitCycleCOWP; rw [dite_eq_right h0Cf]) i

lemma cyclePredOfElem_splitCycleCOWP {n : ℕ} (x : CycleOrderedWeightedPerm n)
    (hm2 : 2 ≤ #(permCycles x.perm)) {a b : Fin n}
    (ha : a ∈ permCycleOfElem x.perm b) (hne : a ≠ b) (w : Finset (Fin n) → ℕ) :
    cyclePredOfElem (splitCycleCOWP (Nat.zero_lt_of_lt b.isLt) x hm2 ha hne w) b =
      permCycleOfElem (splitCyclePerm x.perm a b) a := by
  let hn0 : 0 < n := Nat.zero_lt_of_lt b.isLt
  let x' := splitCycleCOWP hn0 x hm2 ha hne w
  have hperm' : x'.perm = splitCyclePerm x.perm a b := splitCycleCOWP_perm hn0 x hm2 ha hne w
  have hcard' : #(permCycles x'.perm) = #(permCycles x.perm) + 1 := by
    rw [hperm']; exact (permCycles_splitCyclePerm ha hne).2
  have h2' : 2 ≤ #(permCycles x'.perm) := by omega
  change cyclePredOfElem x' b = _
  dsimp [cyclePredOfElem]
  rw [dite_eq_left h2']
  by_cases h0Cf : ⟨0, hn0⟩ ∈ permCycleOfElem (splitCyclePerm x.perm a b) a
  · have hcb : x'.orderedCycle ⟨0, by omega⟩ = permCycleOfElem x'.perm b := by
      rw [orderedCycle_splitCycleCOWP_of_mem_zero hn0 x hm2 ha hne w h0Cf]
      simp [hperm']
    have hidx_b : cycleIndexOfElem x' b = ⟨0, by omega⟩ :=
      cycleIndexOfElem_eq_of_orderedCycle_eq x' hcb
    rw [hidx_b]
    dsimp [cyclePredIndex]
    rw [orderedCycle_splitCycleCOWP_of_mem_zero hn0 x hm2 ha hne w h0Cf]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · let j₀ := cycleIndexOfElem x b
    have hj0_lt := j₀.isLt
    have hcb : x'.orderedCycle ⟨j₀.val + 1, by omega⟩ = permCycleOfElem x'.perm b := by
      rw [orderedCycle_splitCycleCOWP_of_not_mem_zero hn0 x hm2 ha hne w h0Cf]
      dsimp only
      rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hperm']
    have hidx_b : cycleIndexOfElem x' b = ⟨j₀.val + 1, by omega⟩ :=
      cycleIndexOfElem_eq_of_orderedCycle_eq x' hcb
    rw [hidx_b]
    dsimp [cyclePredIndex]
    rw [orderedCycle_splitCycleCOWP_of_not_mem_zero hn0 x hm2 ha hne w h0Cf]
    dsimp only
    rw [dite_eq_right (by omega), ite_eq_left (by omega)]

lemma descentCount_splitCycleCOWP_bounds {n : ℕ} (hn0 : 0 < n) (x : CycleOrderedWeightedPerm n)
    (hm2 : 2 ≤ #(permCycles x.perm)) {a b : Fin n}
    (ha : a ∈ permCycleOfElem x.perm b) (hne : a ≠ b) (w : Finset (Fin n) → ℕ) :
    x.descentCount ≤ (splitCycleCOWP hn0 x hm2 ha hne w).descentCount ∧
      (splitCycleCOWP hn0 x hm2 ha hne w).descentCount ≤ x.descentCount + 1 := by
  let m := #(permCycles x.perm)
  let σ' := splitCyclePerm x.perm a b
  let Cf := permCycleOfElem σ' a
  let Cb := permCycleOfElem σ' b
  let M : Fin m → Fin n := fun j ↦
    (x.orderedCycle j).min' (nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles j))
  have hx_des : x.descentCount = seqDesCount M := by
    rw [descentCount_eq_card_orderedCycleMin, seqDesCount_def]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← x.min'_orderedCycle]
    dsimp [M]; rfl
  rw [hx_des]
  dsimp [splitCycleCOWP]
  split_ifs with h0Cf
  · rw [descentCount_mkCOWPOfOrderedCycles_eq_seqDesCount]
    let bMin : Fin n := Cb.min' (nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' b))
    have haMin_eq : Cf.min' (nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' a)) =
        M ⟨m - 1, by omega⟩ := by
      have h0_cf_min :
          Cf.min' (nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' a)) =
          ⟨0, hn0⟩ := by
        apply le_antisymm
        · exact Finset.min'_le _ _ h0Cf
        · exact Fin.le_def.mpr (Nat.zero_le _)
      have h0_m_min : M ⟨m - 1, by omega⟩ = ⟨0, hn0⟩ := by
        apply le_antisymm
        · dsimp [M]
          exact Finset.min'_le _ _ (by
            rw [x.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)]
            exact self_mem_permCycleOfElem x.perm ⟨0, hn0⟩)
        · exact Fin.le_def.mpr (Nat.zero_le _)
      exact h0_cf_min.trans h0_m_min.symm
    have hseq_eq :
        (fun j : Fin (m + 1) ↦
          ((if j.val = 0 then permCycleOfElem (splitCyclePerm x.perm a b) b
            else if j.val = #(permCycles x.perm) then permCycleOfElem (splitCyclePerm x.perm a b) a
            else x.orderedCycle ⟨j.val - 1, by omega⟩).min' (by
              split_ifs
              · exact nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' b)
              · exact nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' a)
              · exact nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles _)))) =
        prependSeq M bMin := by
      funext j
      simp only [prependSeq_def, M, bMin]
      split_ifs with hj0 hjm
      · rfl
      · have hidx : (⟨j.val - 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]; exact haMin_eq
      · rfl
    have hdes_eq :
        seqDesCount (fun j : Fin (m + 1) ↦
          (if j.val = 0 then permCycleOfElem (splitCyclePerm x.perm a b) b
            else if j.val = #(permCycles x.perm) then permCycleOfElem (splitCyclePerm x.perm a b) a
            else x.orderedCycle ⟨j.val - 1, by omega⟩).min' (by
              split_ifs
              · exact nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' b)
              · exact nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' a)
              · exact nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles _))) =
        seqDesCount (prependSeq M bMin) :=
      congr_arg seqDesCount hseq_eq
    change seqDesCount M ≤ _ ∧ _ ≤ seqDesCount M + 1
    rw [hdes_eq, seqDesCount_prependSeq (by omega)]
    split_ifs <;> omega
  · rw [descentCount_mkCOWPOfOrderedCycles_eq_seqDesCount]
    let j₀ := cycleIndexOfElem x b
    let aMin : Fin n := Cf.min' (nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' a))
    let bMin : Fin n := Cb.min' (nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' b))
    have hseq_eq :
        (fun j : Fin (m + 1) ↦
          ((if hlt : j.val < (cycleIndexOfElem x b).val then
              x.orderedCycle ⟨j.val, by have := (cycleIndexOfElem x b).isLt; omega⟩
            else if j.val = (cycleIndexOfElem x b).val then
              permCycleOfElem (splitCyclePerm x.perm a b) a
            else if j.val = (cycleIndexOfElem x b).val + 1 then
              permCycleOfElem (splitCyclePerm x.perm a b) b
            else x.orderedCycle ⟨j.val - 1, by omega⟩).min' (by
              split_ifs
              · exact nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles _)
              · exact nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' a)
              · exact nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' b)
              · exact nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles _)))) =
        insertTwoSeq M j₀ aMin bMin := by
      funext j
      simp only [insertTwoSeq_def, M, aMin, bMin]
      split_ifs with h1 h2 h3 <;> rfl
    have hdes_eq :
        seqDesCount (fun j : Fin (m + 1) ↦
          (if hlt : j.val < (cycleIndexOfElem x b).val then
              x.orderedCycle ⟨j.val, by have := (cycleIndexOfElem x b).isLt; omega⟩
            else if j.val = (cycleIndexOfElem x b).val then
              permCycleOfElem (splitCyclePerm x.perm a b) a
            else if j.val = (cycleIndexOfElem x b).val + 1 then
              permCycleOfElem (splitCyclePerm x.perm a b) b
            else x.orderedCycle ⟨j.val - 1, by omega⟩).min' (by
              split_ifs
              · exact nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles _)
              · exact nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' a)
              · exact nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' b)
              · exact nonempty_of_mem_permCycles (x.orderedCycle_mem_permCycles _))) =
        seqDesCount (insertTwoSeq M j₀ aMin bMin) :=
      congr_arg seqDesCount hseq_eq
    change seqDesCount M ≤ _ ∧ _ ≤ seqDesCount M + 1
    rw [hdes_eq]
    refine seqDesCount_insertTwoSeq_le_and_ge hm2 M j₀ aMin bMin ?_ ?_
    · obtain ⟨_, hun⟩ := permCycleOfElem_splitCyclePerm_union ha hne
      have h0_eq : x.orderedCycle j₀ = Cf ∪ Cb :=
        (orderedCycle_cycleIndexOfElem x b).trans hun.symm
      apply le_antisymm
      · dsimp [aMin, bMin, M]
        apply Finset.le_min'
        intro z hz
        rcases Finset.mem_union.mp (h0_eq ▸ hz) with hzA | hzB
        · exact le_trans (min_le_left _ _) (Finset.min'_le _ z hzA)
        · exact le_trans (min_le_right _ _) (Finset.min'_le _ z hzB)
      · apply le_min
        · dsimp [aMin, M]
          exact Finset.min'_le _ _ (h0_eq ▸ Finset.subset_union_left (Finset.min'_mem _ _))
        · dsimp [bMin, M]
          exact Finset.min'_le _ _ (h0_eq ▸ Finset.subset_union_right (Finset.min'_mem _ _))
    · intro hj0_last
      have hidx : j₀ = ⟨m - 1, by omega⟩ := Fin.ext hj0_last
      have hlast0 : x.orderedCycle j₀ = permCycleOfElem x.perm ⟨0, hn0⟩ := by
        rw [hidx]; exact x.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)
      obtain ⟨_, hun⟩ := permCycleOfElem_splitCyclePerm_union ha hne
      have h0Cb : ⟨0, hn0⟩ ∈ Cb := by
        have h0_mem : ⟨0, hn0⟩ ∈ Cf ∪ Cb := by
          rw [hun, ← orderedCycle_cycleIndexOfElem x b, hlast0]
          exact self_mem_permCycleOfElem x.perm ⟨0, hn0⟩
        exact (Finset.mem_union.mp h0_mem).resolve_left h0Cf
      have h0x : ⟨0, hn0⟩ ∈ x.orderedCycle j₀ := by
        rw [hlast0]; exact self_mem_permCycleOfElem x.perm ⟨0, hn0⟩
      apply le_antisymm
      · dsimp [bMin, M]
        calc Cb.min' _ ≤ ⟨0, hn0⟩ := Finset.min'_le _ _ h0Cb
          _ ≤ (x.orderedCycle j₀).min' _ := Fin.le_def.mpr (Nat.zero_le _)
      · dsimp [bMin, M]
        calc (x.orderedCycle j₀).min' _ ≤ ⟨0, hn0⟩ := Finset.min'_le _ _ h0x
          _ ≤ Cb.min' _ := Fin.le_def.mpr (Nat.zero_le _)


/-- Reconstructs a `CycleOrderedWeightedPerm n` on `σ := splitCyclePerm y.perm a b` by merging
`permCycleOfElem y.perm a` and `permCycleOfElem y.perm b` back into `permCycleOfElem σ b`,
inverting `splitCycleCOWP` when `3 ≤ #(permCycles y.perm)`. -/
noncomputable def mergeCycleCOWP {n : ℕ} (hn0 : 0 < n) (y : CycleOrderedWeightedPerm n)
    (hm3 : 3 ≤ #(permCycles y.perm)) (a b : Fin n)
    (hpart : Disjoint (permCycleOfElem y.perm a) (permCycleOfElem y.perm b) ∧
      permCycleOfElem y.perm a ∪ permCycleOfElem y.perm b =
        permCycleOfElem (splitCyclePerm y.perm a b) b ∧
      ∀ z ∉ permCycleOfElem (splitCyclePerm y.perm a b) b,
        permCycleOfElem (splitCyclePerm y.perm a b) z = permCycleOfElem y.perm z)
    (hadj : (⟨0, hn0⟩ ∈ permCycleOfElem y.perm a → (cycleIndexOfElem y b).val = 0) ∧
      (⟨0, hn0⟩ ∉ permCycleOfElem y.perm a →
        (cycleIndexOfElem y b).val = (cycleIndexOfElem y a).val + 1))
    (hcard_m : #(permCycles (splitCyclePerm y.perm a b)) = #(permCycles y.perm) - 1)
    (w : Finset (Fin n) → ℕ) : CycleOrderedWeightedPerm n :=
  let m := #(permCycles y.perm) - 1
  let σ := splitCyclePerm y.perm a b
  let Cf := permCycleOfElem y.perm a
  let Cb := permCycleOfElem y.perm b
  let C₀ := permCycleOfElem σ b
  have hC₀_eq : C₀ = Cf ∪ Cb := hpart.2.1.symm
  have ha_in_C₀ : a ∈ C₀ :=
    hC₀_eq ▸ Finset.mem_union_left _ (self_mem_permCycleOfElem y.perm a)
  if h0Cf : ⟨0, hn0⟩ ∈ Cf then
    let cyc : Fin m → Finset (Fin n) := fun j ↦
      if hj : j.val = m - 1 then permCycleOfElem σ ⟨0, hn0⟩
      else y.orderedCycle ⟨j.val + 1, by omega⟩
    have hjb0 : (cycleIndexOfElem y b).val = 0 := hadj.1 h0Cf
    have hmem : ∀ j, cyc j ∈ permCycles σ := by
      intro j
      dsimp [cyc]
      split_ifs with hj
      · exact permCycleOfElem_mem_permCycles σ ⟨0, hn0⟩
      · have hy_mem := y.orderedCycle_mem_permCycles ⟨j.val + 1, by omega⟩
        obtain ⟨z, hz_eq⟩ := (mem_permCycles_iff y.perm).mp hy_mem
        have hz_not_Cf : z ∉ Cf := fun hzCf ↦ by
          have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
            (hz_eq.symm.trans
              (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles y.perm a) hzCf).symm)
          have hCf_last : Cf = permCycleOfElem y.perm ⟨0, hn0⟩ :=
            eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles y.perm a) h0Cf
          have hidx_last := cycleIndexOfElem_eq_of_orderedCycle_eq y
            ((y.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)).trans hCf_last.symm)
          have := congr_arg Fin.val (hidx.symm.trans hidx_last); dsimp at this; omega
        have hz_not_Cb : z ∉ Cb := fun hzCb ↦ by
          have hidx_b := cycleIndexOfElem_eq_of_orderedCycle_eq y
            (hz_eq.symm.trans
              (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles y.perm b) hzCb).symm)
          have := congr_arg Fin.val hidx_b; dsimp at this; omega
        have hz_not_C₀ : z ∉ C₀ := by rw [hC₀_eq, Finset.mem_union]; tauto
        rw [← hz_eq, ← hpart.2.2 z hz_not_C₀]
        exact permCycleOfElem_mem_permCycles σ z
    have hinj : Function.Injective cyc := by
      intro j₁ j₂ h
      dsimp [cyc] at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by omega)
      · exfalso
        have h0_mem : permCycleOfElem σ ⟨0, hn0⟩ = C₀ :=
          (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ b)
            (by change ⟨0, hn0⟩ ∈ C₀; rw [hC₀_eq]; exact Finset.mem_union_left _ h0Cf)).symm
        rw [h0_mem] at h
        have ha_in : a ∈ y.orderedCycle ⟨j₂.val + 1, by omega⟩ := h ▸ ha_in_C₀
        have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
          (eq_permCycleOfElem_of_mem (y.orderedCycle_mem_permCycles _) ha_in)
        have hCf_last : Cf = permCycleOfElem y.perm ⟨0, hn0⟩ :=
          eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles y.perm a) h0Cf
        have hidx_last := cycleIndexOfElem_eq_of_orderedCycle_eq y
          ((y.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)).trans hCf_last.symm)
        have := congr_arg Fin.val (hidx.symm.trans hidx_last); dsimp at this; omega
      · exfalso
        have h0_mem : permCycleOfElem σ ⟨0, hn0⟩ = C₀ :=
          (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ b)
            (by change ⟨0, hn0⟩ ∈ C₀; rw [hC₀_eq]; exact Finset.mem_union_left _ h0Cf)).symm
        rw [h0_mem] at h
        have ha_in : a ∈ y.orderedCycle ⟨j₁.val + 1, by omega⟩ := h.symm ▸ ha_in_C₀
        have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
          (eq_permCycleOfElem_of_mem (y.orderedCycle_mem_permCycles _) ha_in)
        have hCf_last : Cf = permCycleOfElem y.perm ⟨0, hn0⟩ :=
          eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles y.perm a) h0Cf
        have hidx_last := cycleIndexOfElem_eq_of_orderedCycle_eq y
          ((y.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)).trans hCf_last.symm)
        have := congr_arg Fin.val (hidx.symm.trans hidx_last); dsimp at this; omega
      · have := congr_arg Fin.val (y.orderedCycle_injective h); dsimp at this
        exact Fin.ext (by omega)
    have hlast : cyc ⟨m - 1, by omega⟩ = permCycleOfElem σ ⟨0, hn0⟩ := by
      dsimp [cyc]; rw [dite_eq_left rfl]
    mkCOWPOfOrderedCycles hn0 (by omega) σ cyc hmem hinj hcard_m hlast w
  else
    let ja := cycleIndexOfElem y a
    have hja_lt := ja.isLt
    have hjb_succ : (cycleIndexOfElem y b).val = ja.val + 1 := hadj.2 h0Cf
    let cyc : Fin m → Finset (Fin n) := fun j ↦
      if hlt : j.val < ja.val then y.orderedCycle ⟨j.val, by omega⟩
      else if heq : j.val = ja.val then C₀
      else y.orderedCycle ⟨j.val + 1, by omega⟩
    have hmem : ∀ j, cyc j ∈ permCycles σ := by
      intro j
      dsimp [cyc]
      split_ifs with hlt heq
      · obtain ⟨z, hz_eq⟩ := (mem_permCycles_iff y.perm).mp
          (y.orderedCycle_mem_permCycles ⟨j.val, by omega⟩)
        have hz_not_Cf : z ∉ Cf := fun hzCf ↦ by
          have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
            (hz_eq.symm.trans
              (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles y.perm a) hzCf).symm)
          have := congr_arg Fin.val hidx; dsimp at this; omega
        have hz_not_Cb : z ∉ Cb := fun hzCb ↦ by
          have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
            (hz_eq.symm.trans
              (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles y.perm b) hzCb).symm)
          have := congr_arg Fin.val hidx; dsimp at this; omega
        have hz_not_C₀ : z ∉ C₀ := by rw [hC₀_eq, Finset.mem_union]; tauto
        rw [← hz_eq, ← hpart.2.2 z hz_not_C₀]
        exact permCycleOfElem_mem_permCycles σ z
      · exact permCycleOfElem_mem_permCycles σ b
      · obtain ⟨z, hz_eq⟩ := (mem_permCycles_iff y.perm).mp
          (y.orderedCycle_mem_permCycles ⟨j.val + 1, by omega⟩)
        have hz_not_Cf : z ∉ Cf := fun hzCf ↦ by
          have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
            (hz_eq.symm.trans
              (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles y.perm a) hzCf).symm)
          have := congr_arg Fin.val hidx; dsimp at this; omega
        have hz_not_Cb : z ∉ Cb := fun hzCb ↦ by
          have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
            (hz_eq.symm.trans
              (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles y.perm b) hzCb).symm)
          have := congr_arg Fin.val hidx; dsimp at this; omega
        have hz_not_C₀ : z ∉ C₀ := by rw [hC₀_eq, Finset.mem_union]; tauto
        rw [← hz_eq, ← hpart.2.2 z hz_not_C₀]
        exact permCycleOfElem_mem_permCycles σ z
    have hinj : Function.Injective cyc := by
      intro j₁ j₂ h
      dsimp [cyc] at h
      split_ifs at h
      · have := congr_arg Fin.val (y.orderedCycle_injective h); dsimp at this
        exact Fin.ext this
      · exfalso
        have ha_mem : a ∈ y.orderedCycle ⟨j₁.val, by omega⟩ := h ▸ ha_in_C₀
        have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
          (eq_permCycleOfElem_of_mem (y.orderedCycle_mem_permCycles ⟨j₁.val, by omega⟩) ha_mem)
        have := congr_arg Fin.val hidx; dsimp at this; omega
      · have := congr_arg Fin.val (y.orderedCycle_injective h); dsimp at this
        exact Fin.ext (by omega)
      · exfalso
        have ha_mem : a ∈ y.orderedCycle ⟨j₂.val, by omega⟩ := h.symm ▸ ha_in_C₀
        have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
          (eq_permCycleOfElem_of_mem (y.orderedCycle_mem_permCycles ⟨j₂.val, by omega⟩) ha_mem)
        have := congr_arg Fin.val hidx; dsimp at this; omega
      · exact Fin.ext (by omega)
      · exfalso
        have ha_mem : a ∈ y.orderedCycle ⟨j₂.val + 1, by omega⟩ := h.symm ▸ ha_in_C₀
        have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
          (eq_permCycleOfElem_of_mem
            (y.orderedCycle_mem_permCycles ⟨j₂.val + 1, by omega⟩) ha_mem)
        have := congr_arg Fin.val hidx; dsimp at this; omega
      · have := congr_arg Fin.val (y.orderedCycle_injective h); dsimp at this
        exact Fin.ext (by omega)
      · exfalso
        have ha_mem : a ∈ y.orderedCycle ⟨j₁.val + 1, by omega⟩ := h ▸ ha_in_C₀
        have hidx := cycleIndexOfElem_eq_of_orderedCycle_eq y
          (eq_permCycleOfElem_of_mem
            (y.orderedCycle_mem_permCycles ⟨j₁.val + 1, by omega⟩) ha_mem)
        have := congr_arg Fin.val hidx; dsimp at this; omega
      · have := congr_arg Fin.val (y.orderedCycle_injective h); dsimp at this
        exact Fin.ext (by omega)
    have hlast : cyc ⟨m - 1, by omega⟩ = permCycleOfElem σ ⟨0, hn0⟩ := by
      have hjb_lt := (cycleIndexOfElem y b).isLt
      have h0Cb_iff : ⟨0, hn0⟩ ∈ Cb ↔ ja.val = m - 1 := by
        constructor
        · intro h0Cb
          have hCb_last : Cb = permCycleOfElem y.perm ⟨0, hn0⟩ :=
            eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles y.perm b) h0Cb
          have hidx_b := cycleIndexOfElem_eq_of_orderedCycle_eq y
            ((y.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)).trans hCb_last.symm)
          have := congr_arg Fin.val hidx_b; dsimp at this; omega
        · intro hja_prev
          have hjb_last : cycleIndexOfElem y b = ⟨#(permCycles y.perm) - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp only [Cb]
          rw [← orderedCycle_cycleIndexOfElem y b, hjb_last,
            y.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)]
          exact self_mem_permCycleOfElem y.perm ⟨0, hn0⟩
      by_cases hja_prev : ja.val = m - 1
      · dsimp [cyc]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        have h0Cb : ⟨0, hn0⟩ ∈ Cb := h0Cb_iff.mpr hja_prev
        exact eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ b)
          (by change ⟨0, hn0⟩ ∈ C₀; rw [hC₀_eq]; exact Finset.mem_union_right _ h0Cb)
      · dsimp [cyc]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have hidx : (⟨m - 1 + 1, by omega⟩ : Fin #(permCycles y.perm)) =
            ⟨#(permCycles y.perm) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, y.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega)]
        have h0_not_Cb : ⟨0, hn0⟩ ∉ Cb := fun h0Cb ↦ hja_prev (h0Cb_iff.mp h0Cb)
        have h0_not_C₀ : ⟨0, hn0⟩ ∉ C₀ := by rw [hC₀_eq, Finset.mem_union]; tauto
        exact (hpart.2.2 ⟨0, hn0⟩ h0_not_C₀).symm
    mkCOWPOfOrderedCycles hn0 (by omega) σ cyc hmem hinj hcard_m hlast w

/-- `mergeCycleCOWP.descentCount` is independent of the cycle-weight assignment `w`. -/
theorem descentCount_mergeCycleCOWP_eq {n : ℕ} (hn0 : 0 < n) (y : CycleOrderedWeightedPerm n)
    (hm3 : 3 ≤ #(permCycles y.perm)) (a b : Fin n)
    (hpart : Disjoint (permCycleOfElem y.perm a) (permCycleOfElem y.perm b) ∧
      permCycleOfElem y.perm a ∪ permCycleOfElem y.perm b =
        permCycleOfElem (splitCyclePerm y.perm a b) b ∧
      ∀ z ∉ permCycleOfElem (splitCyclePerm y.perm a b) b,
        permCycleOfElem (splitCyclePerm y.perm a b) z = permCycleOfElem y.perm z)
    (hadj : (⟨0, hn0⟩ ∈ permCycleOfElem y.perm a → (cycleIndexOfElem y b).val = 0) ∧
      (⟨0, hn0⟩ ∉ permCycleOfElem y.perm a →
        (cycleIndexOfElem y b).val = (cycleIndexOfElem y a).val + 1))
    (hcard_m : #(permCycles (splitCyclePerm y.perm a b)) = #(permCycles y.perm) - 1)
    (w₁ w₂ : Finset (Fin n) → ℕ) :
    (mergeCycleCOWP hn0 y hm3 a b hpart hadj hcard_m w₁).descentCount =
      (mergeCycleCOWP hn0 y hm3 a b hpart hadj hcard_m w₂).descentCount := by
  dsimp [mergeCycleCOWP]
  split_ifs <;> simp only [descentCount_mkCOWPOfOrderedCycles]

lemma mergeCycleCOWP_eq_of_splitCycleCOWP {n : ℕ} (hn0 : 0 < n) (x : CycleOrderedWeightedPerm n)
    (hm2 : 2 ≤ #(permCycles x.perm)) {a b : Fin n}
    (ha : a ∈ permCycleOfElem x.perm b) (hne : a ≠ b) (w' w : Finset (Fin n) → ℕ)
    (hw : ∀ C ∈ permCycles x.perm, w C = x.weight C) :
    let y := splitCycleCOWP hn0 x hm2 ha hne w'
    have hy_perm : y.perm = splitCyclePerm x.perm a b := splitCycleCOWP_perm _ _ _ _ _ _
    have hm3 : 3 ≤ #(permCycles y.perm) := by
      rw [hy_perm, (permCycles_splitCyclePerm ha hne).2]; omega
    have hpart : Disjoint (permCycleOfElem y.perm a) (permCycleOfElem y.perm b) ∧
        permCycleOfElem y.perm a ∪ permCycleOfElem y.perm b =
          permCycleOfElem (splitCyclePerm y.perm a b) b ∧
        ∀ z ∉ permCycleOfElem (splitCyclePerm y.perm a b) b,
          permCycleOfElem (splitCyclePerm y.perm a b) z = permCycleOfElem y.perm z := by
      rw [hy_perm, splitCyclePerm_involutive]
      exact ⟨(permCycleOfElem_splitCyclePerm_union ha hne).1,
        (permCycleOfElem_splitCyclePerm_union ha hne).2,
        fun z hz ↦ (permCycleOfElem_splitCyclePerm_of_not_mem ha hz).symm⟩
    have hadj : (⟨0, hn0⟩ ∈ permCycleOfElem y.perm a → (cycleIndexOfElem y b).val = 0) ∧
        (⟨0, hn0⟩ ∉ permCycleOfElem y.perm a →
          (cycleIndexOfElem y b).val = (cycleIndexOfElem y a).val + 1) := by
      have hcard_y : #(permCycles y.perm) = #(permCycles x.perm) + 1 := by
        rw [hy_perm]; exact (permCycles_splitCyclePerm ha hne).2
      refine ⟨fun h0Cf ↦ ?_, fun h0Cf ↦ ?_⟩
      · have h0Cf' : ⟨0, hn0⟩ ∈ permCycleOfElem (splitCyclePerm x.perm a b) a := hy_perm ▸ h0Cf
        have hjb : cycleIndexOfElem y b = ⟨0, by omega⟩ := by
          apply cycleIndexOfElem_eq_of_orderedCycle_eq
          rw [orderedCycle_splitCycleCOWP_of_mem_zero hn0 x hm2 ha hne w' h0Cf']
          simp [hy_perm]
        exact congr_arg Fin.val hjb
      · have h0Cf' : ⟨0, hn0⟩ ∉ permCycleOfElem (splitCyclePerm x.perm a b) a := fun h ↦
          h0Cf (hy_perm ▸ h)
        have hj0_lt := (cycleIndexOfElem x b).isLt
        have hja : cycleIndexOfElem y a = ⟨(cycleIndexOfElem x b).val, by omega⟩ := by
          apply cycleIndexOfElem_eq_of_orderedCycle_eq
          rw [orderedCycle_splitCycleCOWP_of_not_mem_zero hn0 x hm2 ha hne w' h0Cf']
          dsimp only; rw [dite_eq_right (by omega), ite_eq_left (by omega), hy_perm]
        have hjb : cycleIndexOfElem y b = ⟨(cycleIndexOfElem x b).val + 1, by omega⟩ := by
          apply cycleIndexOfElem_eq_of_orderedCycle_eq
          rw [orderedCycle_splitCycleCOWP_of_not_mem_zero hn0 x hm2 ha hne w' h0Cf']
          dsimp only
          rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hy_perm]
        rw [congr_arg Fin.val hja, congr_arg Fin.val hjb]
    have hcard_m : #(permCycles (splitCyclePerm y.perm a b)) = #(permCycles y.perm) - 1 := by
      rw [hy_perm, splitCyclePerm_involutive, (permCycles_splitCyclePerm ha hne).2]; omega
    mergeCycleCOWP hn0 y hm3 a b hpart hadj hcard_m w = x := by
  intro y hy_perm hm3 hpart hadj hcard_m
  have hcard_y : #(permCycles y.perm) = #(permCycles x.perm) + 1 := by
    rw [hy_perm]; exact (permCycles_splitCyclePerm ha hne).2
  have hp : (mergeCycleCOWP hn0 y hm3 a b hpart hadj hcard_m w).perm = x.perm := by
    dsimp [mergeCycleCOWP]; split_ifs <;>
      simp [hy_perm, splitCyclePerm_involutive]
  refine cycleOrderedWeightedPerm_eq_of_orderedCycle hp (fun j ↦ ?_) (fun C hC ↦ ?_)
  · have hcard_m_eq : #(permCycles (mergeCycleCOWP hn0 y hm3 a b hpart hadj hcard_m w).perm) =
        #(permCycles x.perm) := congr_arg (fun σ ↦ #(permCycles σ)) hp
    have hj_lt : j.val < #(permCycles x.perm) := hcard_m_eq ▸ j.isLt
    have h_lhs :
        (mergeCycleCOWP hn0 y hm3 a b hpart hadj hcard_m w).orderedCycle j =
        if h0Cf : ⟨0, hn0⟩ ∈ permCycleOfElem y.perm a then
          if hk : j.val = #(permCycles y.perm) - 1 - 1 then
            permCycleOfElem (splitCyclePerm y.perm a b) ⟨0, hn0⟩
          else y.orderedCycle ⟨j.val + 1, by omega⟩
        else
          if hlt : j.val < (cycleIndexOfElem y a).val then
            y.orderedCycle ⟨j.val, by have := (cycleIndexOfElem y a).isLt; omega⟩
          else if heq : j.val = (cycleIndexOfElem y a).val then
            permCycleOfElem (splitCyclePerm y.perm a b) b
          else y.orderedCycle ⟨j.val + 1, by omega⟩ := by
      by_cases h0Cf : ⟨0, hn0⟩ ∈ permCycleOfElem y.perm a
      · rw [dite_eq_left h0Cf]
        exact orderedCycle_eq_of_eq_mkCOWP (by unfold mergeCycleCOWP; rw [dite_eq_left h0Cf]) j
      · rw [dite_eq_right h0Cf]
        exact orderedCycle_eq_of_eq_mkCOWP (by unfold mergeCycleCOWP; rw [dite_eq_right h0Cf]) j
    rw [h_lhs]
    by_cases h0Cf : ⟨0, hn0⟩ ∈ permCycleOfElem y.perm a
    · rw [dite_eq_left h0Cf]
      have h0Cf' : ⟨0, hn0⟩ ∈ permCycleOfElem (splitCyclePerm x.perm a b) a := hy_perm ▸ h0Cf
      by_cases hj : j.val = #(permCycles y.perm) - 1 - 1
      · rw [dite_eq_left hj]
        have hidx : finCongr (congr_arg (fun σ ↦ #(permCycles σ)) hp) j =
            ⟨#(permCycles x.perm) - 1, by omega⟩ :=
          Fin.ext (by dsimp [finCongr]; omega)
        rw [hidx, x.orderedCycle_last_eq_permCycleOfElem_zero hn0 (by omega), hy_perm,
          splitCyclePerm_involutive]
      · rw [dite_eq_right hj, orderedCycle_splitCycleCOWP_of_mem_zero hn0 x hm2 ha hne w' h0Cf']
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact congr_arg x.orderedCycle (Fin.ext (by dsimp [finCongr]))
    · rw [dite_eq_right h0Cf]
      have h0Cf' : ⟨0, hn0⟩ ∉ permCycleOfElem (splitCyclePerm x.perm a b) a := fun h ↦
        h0Cf (hy_perm ▸ h)
      have hja_eq : (cycleIndexOfElem y a).val = (cycleIndexOfElem x b).val := by
        have hj0_lt := (cycleIndexOfElem x b).isLt
        have h1 : cycleIndexOfElem y a = ⟨(cycleIndexOfElem x b).val, by omega⟩ := by
          apply cycleIndexOfElem_eq_of_orderedCycle_eq
          rw [orderedCycle_splitCycleCOWP_of_not_mem_zero hn0 x hm2 ha hne w' h0Cf']
          dsimp only; rw [dite_eq_right (by omega), ite_eq_left (by omega), hy_perm]
        exact congr_arg Fin.val h1
      by_cases hlt : j.val < (cycleIndexOfElem y a).val
      · rw [dite_eq_left hlt, orderedCycle_splitCycleCOWP_of_not_mem_zero hn0 x hm2 ha hne w' h0Cf']
        dsimp only; rw [dite_eq_left (by omega)]
        exact congr_arg x.orderedCycle (Fin.ext (by dsimp [finCongr]))
      · rw [dite_eq_right hlt]
        by_cases heq : j.val = (cycleIndexOfElem y a).val
        · rw [dite_eq_left heq]
          have hidx : finCongr (congr_arg (fun σ ↦ #(permCycles σ)) hp) j =
              cycleIndexOfElem x b :=
            Fin.ext (by dsimp [finCongr]; omega)
          rw [hidx, orderedCycle_cycleIndexOfElem, hy_perm, splitCyclePerm_involutive]
        · rw [dite_eq_right heq,
            orderedCycle_splitCycleCOWP_of_not_mem_zero hn0 x hm2 ha hne w' h0Cf']
          dsimp only
          rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact congr_arg x.orderedCycle (Fin.ext (by dsimp [finCongr]))
  · have hCx : C ∈ permCycles x.perm := hp ▸ hC
    have hCy : C ∈ permCycles (splitCyclePerm y.perm a b) := by
      rw [hy_perm, splitCyclePerm_involutive]; exact hCx
    unfold mergeCycleCOWP
    by_cases h0Cf : ⟨0, hn0⟩ ∈ permCycleOfElem y.perm a
    · rw [dite_eq_left h0Cf, weight_mkCOWPOfOrderedCycles, ite_eq_left hCy]; exact hw C hCx
    · rw [dite_eq_right h0Cf, weight_mkCOWPOfOrderedCycles, ite_eq_left hCy]; exact hw C hCx

end CycleSurgeryCOWP

end Combinatorics

end Papers.arxiv_2303_04113
