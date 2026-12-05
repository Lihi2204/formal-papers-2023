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

public import Papers.arxiv_2303_04113.CycleSplitMerge

/-!
# Cycle-Order Descent Bounds and Unhit Witness for Panhandle Ehrhart Positivity

This module supplies two combinatorial ingredients used in Theorem 4.3
of Daniel McGinnis, *Ehrhart positivity for a certain class of panhandle matroids*
(`arXiv:2303.04113`):

1. Exact descent-change bounds (`seqDesCount_insertTwoSeq_le_and_ge` and `seqDesCount_prependSeq`)
   showing that splitting a cycle into two adjacent cycles or rotating the back split cycle to the
   front changes the cycle-order descent count by either `0` or `+1`.
2. An explicit unhit witness (`exists_unhit_panhandleS1`) in `S₁` for `2 ≤ m < n - 1` and
   `1 ≤ k ≤ n - 2` in which `elemPrev` and `elemLast` belong to the same cycle, so it cannot lie
   in `Im(f₁) ∪ Im(f₂)`.

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.seqDesCount`,
  `Papers.arxiv_2303_04113.Combinatorics.insertTwoSeq`,
  `Papers.arxiv_2303_04113.Combinatorics.prependSeq`:
  adjacent-descent count on finite minimum sequences and descent-change bounds (`0` or `+1`)
  under cycle splitting/rotation.
- `Papers.arxiv_2303_04113.Combinatorics.exists_unhit_panhandleS1`:
  explicit unhit element in `panhandleS1 k hn (fun _ ↦ 1) m` (`2 ≤ m < n - 1`, `1 ≤ k ≤ n - 2`)
  whose shared `{elemPrev, elemLast}` cycle avoids `Im(f₁) ∪ Im(f₂)`.

## Source correspondence

In `main.tex` (Section 4):

- Theorem 4.3 (`\label{thm:positivity}`, lines 520 and 566):
  `Combinatorics.seqDesCount_insertTwoSeq_le_and_ge`,
  `Combinatorics.seqDesCount_prependSeq`,
  `Combinatorics.exists_unhit_panhandleS1`.

## Formalization Notes

None (the Theorem 4.3 `k = n - 1, m = 2` erratum is repaired in
`Papers.arxiv_2303_04113.EhrhartPositivity`).
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Finset

namespace Combinatorics

/-- Number of adjacent decreases in a finite sequence `M : Fin m → Fin n`. -/
def seqDesCount {m n : ℕ} (M : Fin m → Fin n) : ℕ :=
  #{i : Fin (m - 1) | M ⟨i.val + 1, by omega⟩ < M ⟨i.val, by omega⟩}

/-- Unfolded definition of `Combinatorics.seqDesCount`. -/
theorem seqDesCount_def {m n : ℕ} (M : Fin m → Fin n) :
    seqDesCount M = #{i : Fin (m - 1) | M ⟨i.val + 1, by omega⟩ < M ⟨i.val, by omega⟩} := rfl

lemma seqDesCount_eq_sum_range {m n : ℕ} (M : Fin m → Fin n) :
    seqDesCount M =
      ∑ i ∈ Finset.range (m - 1),
        if h : i + 1 < m then (if M ⟨i + 1, h⟩ < M ⟨i, by omega⟩ then 1 else 0) else 0 := by
  rw [seqDesCount, Finset.card_filter, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [dite_eq_left hi, dite_eq_left (by omega : i + 1 < m)]

lemma descentCount_mkCOWPOfOrderedCycles_eq_seqDesCount {n m : ℕ} (hn0 : 0 < n) (hm0 : 0 < m)
    (σ : Equiv.Perm (Fin n)) (cyc : Fin m → Finset (Fin n))
    (hmem : ∀ j, cyc j ∈ permCycles σ) (hinj : Function.Injective cyc)
    (hcard : #(permCycles σ) = m)
    (hlast : cyc ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ = permCycleOfElem σ ⟨0, hn0⟩)
    (w : Finset (Fin n) → ℕ) :
    (mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w).descentCount =
      seqDesCount (fun j : Fin m ↦ (cyc j).min' (nonempty_of_mem_permCycles (hmem j))) := by
  rw [descentCount_mkCOWPOfOrderedCycles, seqDesCount]

/-- Replaces index `j₀ : Fin m` of `M : Fin m → Fin n` with `a` at `j₀` and `b` at `j₀ + 1`,
shifting indices `> j₀` up by `1`. -/
def insertTwoSeq {m n : ℕ} (M : Fin m → Fin n) (j₀ : Fin m) (a b : Fin n) :
    Fin (m + 1) → Fin n := fun i ↦
  if hlt : i.val < j₀.val then M ⟨i.val, by omega⟩
  else if heq : i.val = j₀.val then a
  else if heq1 : i.val = j₀.val + 1 then b
  else M ⟨i.val - 1, by omega⟩

/-- Unfolded definition of `Combinatorics.insertTwoSeq`. -/
theorem insertTwoSeq_def {m n : ℕ} (M : Fin m → Fin n) (j₀ : Fin m) (a b : Fin n)
    (i : Fin (m + 1)) :
    insertTwoSeq M j₀ a b i =
      if hlt : i.val < j₀.val then M ⟨i.val, by omega⟩
      else if heq : i.val = j₀.val then a
      else if _heq1 : i.val = j₀.val + 1 then b
      else M ⟨i.val - 1, by omega⟩ := rfl

lemma insertTwoSeq_of_lt {m n : ℕ} (M : Fin m → Fin n) (j₀ : Fin m) (a b : Fin n)
    (i : Fin (m + 1)) (hi : i.val < j₀.val) :
    insertTwoSeq M j₀ a b i = M ⟨i.val, by omega⟩ := by
  simp only [insertTwoSeq, dite_eq_left hi]

lemma insertTwoSeq_of_eq {m n : ℕ} (M : Fin m → Fin n) (j₀ : Fin m) (a b : Fin n)
    (i : Fin (m + 1)) (hi : i.val = j₀.val) :
    insertTwoSeq M j₀ a b i = a := by
  simp only [insertTwoSeq, dite_eq_right (by omega : ¬ i.val < j₀.val), dite_eq_left hi]

lemma insertTwoSeq_of_eq_succ {m n : ℕ} (M : Fin m → Fin n) (j₀ : Fin m) (a b : Fin n)
    (i : Fin (m + 1)) (hi : i.val = j₀.val + 1) :
    insertTwoSeq M j₀ a b i = b := by
  simp only [insertTwoSeq, dite_eq_right (by omega : ¬ i.val < j₀.val),
    dite_eq_right (by omega : ¬ i.val = j₀.val), dite_eq_left hi]

lemma insertTwoSeq_of_gt_succ {m n : ℕ} (M : Fin m → Fin n) (j₀ : Fin m) (a b : Fin n)
    (i : Fin (m + 1)) (hi : j₀.val + 1 < i.val) :
    insertTwoSeq M j₀ a b i = M ⟨i.val - 1, by omega⟩ := by
  simp only [insertTwoSeq, dite_eq_right (by omega : ¬ i.val < j₀.val),
    dite_eq_right (by omega : ¬ i.val = j₀.val),
    dite_eq_right (by omega : ¬ i.val = j₀.val + 1)]

/-- Prepends `b : Fin n` at index `0` in front of `M : Fin m → Fin n`. -/
def prependSeq {m n : ℕ} (M : Fin m → Fin n) (b : Fin n) : Fin (m + 1) → Fin n := fun i ↦
  if h0 : i.val = 0 then b else M ⟨i.val - 1, by omega⟩

/-- Unfolded definition of `Combinatorics.prependSeq`. -/
theorem prependSeq_def {m n : ℕ} (M : Fin m → Fin n) (b : Fin n) (i : Fin (m + 1)) :
    prependSeq M b i = if h0 : i.val = 0 then b else M ⟨i.val - 1, by omega⟩ := rfl

lemma seqDesCount_prependSeq {m n : ℕ} (hm : 1 ≤ m) (M : Fin m → Fin n) (b : Fin n) :
    seqDesCount (prependSeq M b) =
      seqDesCount M + if M ⟨0, by omega⟩ < b then 1 else 0 := by
  rw [seqDesCount_eq_sum_range, seqDesCount_eq_sum_range]
  have hm1 : m + 1 - 1 = (m - 1) + 1 := by omega
  rw [hm1, Finset.sum_range_succ']
  have h0 :
      (if h : 0 + 1 < m + 1 then
        if prependSeq M b ⟨0 + 1, h⟩ < prependSeq M b ⟨0, by omega⟩ then 1 else 0 else 0) =
      if M ⟨0, by omega⟩ < b then 1 else 0 := by
    rw [dite_eq_left (by omega)]
    simp [prependSeq]
  have hrest :
      (∑ k ∈ Finset.range (m - 1),
        if h : k + 1 + 1 < m + 1 then
          if prependSeq M b ⟨k + 1 + 1, h⟩ < prependSeq M b ⟨k + 1, by omega⟩ then 1 else 0
        else 0) =
      ∑ k ∈ Finset.range (m - 1),
        if h : k + 1 < m then if M ⟨k + 1, h⟩ < M ⟨k, by omega⟩ then 1 else 0 else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    simp [prependSeq]
  rw [h0, hrest, Nat.add_comm]

lemma seqDesCount_insertTwoSeq_le_and_ge {m n : ℕ} (hm : 2 ≤ m)
    (M : Fin m → Fin n) (j₀ : Fin m) (a b : Fin n)
    (hmin : min a b = M j₀) (hlast : j₀.val = m - 1 → b = M j₀) :
    seqDesCount M ≤ seqDesCount (insertTwoSeq M j₀ a b) ∧
      seqDesCount (insertTwoSeq M j₀ a b) ≤ seqDesCount M + 1 := by
  let f : ℕ → ℕ := fun i ↦
    if h : i + 1 < m then (if M ⟨i + 1, h⟩ < M ⟨i, by omega⟩ then 1 else 0) else 0
  let g : ℕ → ℕ := fun i ↦
    if h : i + 1 < m + 1 then
      (if insertTwoSeq M j₀ a b ⟨i + 1, h⟩ < insertTwoSeq M j₀ a b ⟨i, by omega⟩ then 1 else 0)
    else 0
  have hM : seqDesCount M = ∑ i ∈ Finset.range (m - 1), f i := seqDesCount_eq_sum_range M
  have hM' : seqDesCount (insertTwoSeq M j₀ a b) = ∑ i ∈ Finset.range m, g i := by
    simpa [g] using seqDesCount_eq_sum_range (insertTwoSeq M j₀ a b)
  rw [hM, hM']
  have hj_lt : j₀.val < m := j₀.isLt
  by_cases hj0 : j₀.val = 0
  · have hsplitM : ∑ i ∈ Finset.range (m - 1), f i =
        f 0 + ∑ r ∈ Finset.range (m - 2), f (r + 1) := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hm1, Finset.sum_range_succ']
      ring
    have hsplitM' : ∑ i ∈ Finset.range m, g i =
        g 0 + g 1 + ∑ r ∈ Finset.range (m - 2), g (r + 2) := by
      have hm0 : m = 2 + (m - 2) := by omega
      rw [hm0, Finset.sum_range_add]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_sub_cancel_left]
      ac_rfl
    have hrest : ∑ r ∈ Finset.range (m - 2), g (r + 2) =
        ∑ r ∈ Finset.range (m - 2), f (r + 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      dsimp [f, g]
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      have h1 := insertTwoSeq_of_gt_succ M j₀ a b ⟨r + 2 + 1, by omega⟩ (by dsimp; omega)
      have h2 := insertTwoSeq_of_gt_succ M j₀ a b ⟨r + 2, by omega⟩ (by dsimp; omega)
      have hidx1 : (⟨r + 2 + 1 - 1, by omega⟩ : Fin m) = ⟨r + 1 + 1, by omega⟩ :=
        Fin.ext rfl
      have hidx2 : (⟨r + 2 - 1, by omega⟩ : Fin m) = ⟨r + 1, by omega⟩ :=
        Fin.ext rfl
      simp only [h1, h2, hidx1, hidx2]
    have hj_eq0 : j₀ = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_eq0] at hmin
    have hf0 : f 0 = if M ⟨1, by omega⟩ < M ⟨0, by omega⟩ then 1 else 0 := by
      dsimp [f]; rw [dite_eq_left (by omega)]
    have hg0 : g 0 = if b < a then 1 else 0 := by
      dsimp [g]; rw [dite_eq_left (by omega)]
      have h1 := insertTwoSeq_of_eq_succ M j₀ a b ⟨1, by omega⟩ (by dsimp; omega)
      have h2 := insertTwoSeq_of_eq M j₀ a b 0 hj0.symm
      simp only [h1, h2]
    have hg1 : g 1 = if M ⟨1, by omega⟩ < b then 1 else 0 := by
      dsimp [g]; rw [dite_eq_left (by omega)]
      have h1 := insertTwoSeq_of_gt_succ M j₀ a b ⟨2, by omega⟩ (by dsimp; omega)
      have h2 := insertTwoSeq_of_eq_succ M j₀ a b ⟨1, by omega⟩ (by dsimp; omega)
      simp only [h1, h2]
    rw [hsplitM, hsplitM', hrest, hf0, hg0, hg1]
    rcases le_total a b with hab | hba
    · have ha_eq : a = M ⟨0, by omega⟩ := (min_eq_left hab).symm.trans hmin
      have hnot_ba : ¬ (b < a) := not_lt.mpr hab
      have hle_b : M ⟨0, by omega⟩ ≤ b := ha_eq ▸ hab
      split_ifs with h1 h2 <;> simp only [Fin.lt_def, Fin.le_def] at * <;> omega
    · have hb_eq : b = M ⟨0, by omega⟩ := (min_eq_right hba).symm.trans hmin
      rcases eq_or_lt_of_le hba with rfl | hlt_ba
      · simp only [lt_self_iff_false, ite_false]
        split_ifs with h1 <;> simp only [Fin.lt_def] at * <;> omega
      · simp only [hlt_ba, ite_true]
        split_ifs with h1 <;> simp only [Fin.lt_def, hb_eq] at * <;> omega
  · by_cases hjlast : j₀.val = m - 1
    · have hsplitM : ∑ i ∈ Finset.range (m - 1), f i =
          (∑ r ∈ Finset.range (m - 2), f r) + f (m - 2) := by
        have hm1 : m - 1 = (m - 2) + 1 := by omega
        rw [hm1, Finset.sum_range_succ]
      have hsplitM' : ∑ i ∈ Finset.range m, g i =
          (∑ r ∈ Finset.range (m - 2), g r) + g (m - 2) + g (m - 1) := by
        have hm0 : m = (m - 2) + 2 := by omega
        rw [hm0, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add, Nat.add_zero]
        have heq1 : m - 2 + 2 - 2 = m - 2 := by omega
        have heq2 : m - 2 + 1 = m - 1 := by omega
        have heq3 : m - 2 + 2 - 1 = m - 1 := by omega
        rw [heq1, heq2, heq3]; ring
      have hrest : ∑ r ∈ Finset.range (m - 2), g r = ∑ r ∈ Finset.range (m - 2), f r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        dsimp [f, g]
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        have h1 := insertTwoSeq_of_lt M j₀ a b ⟨r + 1, by omega⟩ (by dsimp; omega)
        have h2 := insertTwoSeq_of_lt M j₀ a b ⟨r, by omega⟩ (by dsimp; omega)
        simp only [h1, h2]
      have hb_eq : b = M j₀ := hlast hjlast
      have ha_ge : M j₀ ≤ a := by
        have := min_le_left a b
        rw [hmin] at this; exact this
      have hj_eq : j₀ = ⟨m - 1, by omega⟩ := Fin.ext hjlast
      have hf_end : f (m - 2) = if M ⟨m - 1, by omega⟩ < M ⟨m - 2, by omega⟩ then 1 else 0 := by
        dsimp [f]; rw [dite_eq_left (by omega)]
        have hidx : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hidx]
      have hg_end1 : g (m - 2) = if a < M ⟨m - 2, by omega⟩ then 1 else 0 := by
        dsimp [g]; rw [dite_eq_left (by omega)]
        have h1 := insertTwoSeq_of_eq M j₀ a b ⟨m - 2 + 1, by omega⟩ (by dsimp; omega)
        have h2 := insertTwoSeq_of_lt M j₀ a b ⟨m - 2, by omega⟩ (by dsimp; omega)
        simp only [h1, h2]
      have hg_end2 : g (m - 1) = if b < a then 1 else 0 := by
        dsimp [g]; rw [dite_eq_left (by omega)]
        have h1 := insertTwoSeq_of_eq_succ M j₀ a b ⟨m - 1 + 1, by omega⟩ (by dsimp; omega)
        have h2 := insertTwoSeq_of_eq M j₀ a b ⟨m - 1, by omega⟩ (by dsimp; omega)
        simp only [h1, h2]
      rw [hsplitM, hsplitM', hrest, hf_end, hg_end1, hg_end2]
      rw [hj_eq] at hb_eq ha_ge
      split_ifs with h1 h2 h3 <;> simp only [Fin.lt_def, Fin.le_def, hb_eq] at * <;> omega
    · have hj_mid1 : 1 ≤ j₀.val := by omega
      have hj_mid2 : j₀.val ≤ m - 2 := by omega
      have hsplitM : ∑ i ∈ Finset.range (m - 1), f i =
          (∑ r ∈ Finset.range (j₀.val - 1), f r) + f (j₀.val - 1) + f j₀.val +
            ∑ r ∈ Finset.range (m - 2 - j₀.val), f (j₀.val + 1 + r) := by
        have h1 : m - 1 = ((j₀.val - 1) + 2) + (m - 2 - j₀.val) := by omega
        rw [h1, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]
        have heq1 : (j₀.val - 1) + 1 = j₀.val := by omega
        have heq2 : (j₀.val - 1) + 2 = j₀.val + 1 := by omega
        rw [heq1, heq2]
      have hsplitM' : ∑ i ∈ Finset.range m, g i =
          (∑ r ∈ Finset.range (j₀.val - 1), g r) + g (j₀.val - 1) + g j₀.val + g (j₀.val + 1) +
            ∑ r ∈ Finset.range (m - 2 - j₀.val), g (j₀.val + 2 + r) := by
        have h1 : m = ((j₀.val - 1) + 3) + (m - 2 - j₀.val) := by omega
        have hsplit1 : ∑ i ∈ Finset.range m, g i =
            ∑ i ∈ Finset.range (((j₀.val - 1) + 3) + (m - 2 - j₀.val)), g i :=
          congrArg (fun k ↦ ∑ i ∈ Finset.range k, g i) h1
        rw [hsplit1, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ]
        have heq1 : (j₀.val - 1) + 1 = j₀.val := by omega
        have heq2 : (j₀.val - 1) + 2 = j₀.val + 1 := by omega
        have heq3 : (j₀.val - 1) + 3 = j₀.val + 2 := by omega
        rw [heq1, heq2, heq3]
      have hleft : ∑ r ∈ Finset.range (j₀.val - 1), g r =
          ∑ r ∈ Finset.range (j₀.val - 1), f r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        dsimp [f, g]
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        have h1 := insertTwoSeq_of_lt M j₀ a b ⟨r + 1, by omega⟩ (by dsimp; omega)
        have h2 := insertTwoSeq_of_lt M j₀ a b ⟨r, by omega⟩ (by dsimp; omega)
        simp only [h1, h2]
      have hright : ∑ r ∈ Finset.range (m - 2 - j₀.val), g (j₀.val + 2 + r) =
          ∑ r ∈ Finset.range (m - 2 - j₀.val), f (j₀.val + 1 + r) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        dsimp [f, g]
        rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        have h1 := insertTwoSeq_of_gt_succ M j₀ a b ⟨j₀.val + 2 + r + 1, by omega⟩ (by dsimp; omega)
        have h2 := insertTwoSeq_of_gt_succ M j₀ a b ⟨j₀.val + 2 + r, by omega⟩ (by dsimp; omega)
        have hidx1 : (⟨j₀.val + 2 + r + 1 - 1, by omega⟩ : Fin m) =
            ⟨j₀.val + 1 + r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨j₀.val + 2 + r - 1, by omega⟩ : Fin m) =
            ⟨j₀.val + 1 + r, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [h1, h2, hidx1, hidx2]
      have hfj1 : f (j₀.val - 1) = if M j₀ < M ⟨j₀.val - 1, by omega⟩ then 1 else 0 := by
        dsimp [f]; rw [dite_eq_left (by omega)]
        have hidx : (⟨j₀.val - 1 + 1, by omega⟩ : Fin m) = j₀ := Fin.ext (by dsimp; omega)
        simp only [hidx]
      have hfj2 : f j₀.val = if M ⟨j₀.val + 1, by omega⟩ < M j₀ then 1 else 0 := by
        dsimp [f]; rw [dite_eq_left (by omega)]
      have hgj1 : g (j₀.val - 1) = if a < M ⟨j₀.val - 1, by omega⟩ then 1 else 0 := by
        dsimp [g]; rw [dite_eq_left (by omega)]
        have h1 := insertTwoSeq_of_eq M j₀ a b ⟨j₀.val - 1 + 1, by omega⟩ (by dsimp; omega)
        have h2 := insertTwoSeq_of_lt M j₀ a b ⟨j₀.val - 1, by omega⟩ (by dsimp; omega)
        simp only [h1, h2]
      have hgj2 : g j₀.val = if b < a then 1 else 0 := by
        dsimp [g]; rw [dite_eq_left (by omega)]
        have h1 := insertTwoSeq_of_eq_succ M j₀ a b ⟨j₀.val + 1, by omega⟩ (by dsimp)
        have h2 := insertTwoSeq_of_eq M j₀ a b ⟨j₀.val, by omega⟩ (by dsimp)
        simp only [h1, h2]
      have hgj3 : g (j₀.val + 1) = if M ⟨j₀.val + 1, by omega⟩ < b then 1 else 0 := by
        dsimp [g]; rw [dite_eq_left (by omega)]
        have h1 := insertTwoSeq_of_gt_succ M j₀ a b ⟨j₀.val + 1 + 1, by omega⟩ (by dsimp; omega)
        have h2 := insertTwoSeq_of_eq_succ M j₀ a b ⟨j₀.val + 1, by omega⟩ (by dsimp)
        have hidx1 : (⟨j₀.val + 1 + 1 - 1, by omega⟩ : Fin m) =
            ⟨j₀.val + 1, by omega⟩ := Fin.ext rfl
        simp only [h1, h2, hidx1]
      rw [hsplitM, hsplitM', hleft, hright, hfj1, hfj2, hgj1, hgj2, hgj3]
      rcases le_total a b with hab | hba
      · have ha_eq : a = M j₀ := (min_eq_left hab).symm.trans hmin
        split_ifs <;> simp only [Fin.lt_def, Fin.le_def, ha_eq] at * <;> omega
      · have hb_eq : b = M j₀ := (min_eq_right hba).symm.trans hmin
        split_ifs <;> simp only [Fin.lt_def, Fin.le_def, hb_eq] at * <;> omega

private def unhitWitnessPerm (n m : ℕ) (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hmn : m + 3 ≤ n) :
    Equiv.Perm (Fin n) where
  toFun j :=
    if h1 : j.val < n - 2 - m then
      if h2 : j.val + 1 < n - 2 - m then ⟨j.val + 1, by omega⟩ else elemPrev n hn
    else if h3 : j = elemPrev n hn then elemLast n hn
    else if h4 : j = elemLast n hn then ⟨0, by omega⟩
    else j
  invFun j :=
    if h1 : j = ⟨0, by omega⟩ then elemLast n hn
    else if h2 : j = elemLast n hn then elemPrev n hn
    else if h3 : j = elemPrev n hn then ⟨n - 2 - m - 1, by omega⟩
    else if h4 : j.val < n - 2 - m then ⟨j.val - 1, by omega⟩
    else j
  left_inv j := by
    have hj_lt := j.isLt
    by_cases h1 : j.val < n - 2 - m
    · by_cases h2 : j.val + 1 < n - 2 - m
      · simp only [dite_eq_left h1, dite_eq_left h2]
        have hc1 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
          simp [Fin.ext_iff]
        have hc2 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ elemLast n hn := by
          simp [Fin.ext_iff, elemLast_def]; omega
        have hc3 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ elemPrev n hn := by
          simp [Fin.ext_iff, elemPrev_def]; omega
        simp only [dite_eq_right hc1, dite_eq_right hc2, dite_eq_right hc3]
        ext; dsimp only; omega
      · simp only [dite_eq_left h1, dite_eq_right h2]
        have hc1 : elemPrev n hn ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff, elemPrev_def]; omega
        simp only [dite_eq_right hc1, dite_eq_right (elemPrev_ne_elemLast hn), dite_true]
        ext; dsimp only; omega
    · simp only [dite_eq_right h1]
      by_cases h3 : j = elemPrev n hn
      · simp only [dite_eq_left h3]
        have hc1 : elemLast n hn ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff, elemLast_def]; omega
        simp only [dite_eq_right hc1, dite_true, h3]
      · simp only [dite_eq_right h3]
        by_cases h4 : j = elemLast n hn
        · simp only [dite_true, h4]
        · simp only [dite_eq_right h4]
          have hc1 : j ≠ ⟨0, by omega⟩ := by
            intro h; rw [h] at h1; dsimp only at h1; omega
          simp only [dite_eq_right hc1, dite_eq_right h3, dite_eq_right h1]
  right_inv j := by
    have hj_lt := j.isLt
    have hmn' : m + 3 ≤ n := hmn
    by_cases h1 : j = ⟨0, by omega⟩
    · simp only [dite_eq_left h1]
      have hc1 : ¬ (elemLast n hn).val < n - 2 - m := by simp [elemLast_def]; omega
      simp only [dite_eq_right hc1, dite_eq_right (elemLast_ne_elemPrev hn), dite_true, h1]
    · simp only [dite_eq_right h1]
      by_cases h2 : j = elemLast n hn
      · simp only [dite_eq_left h2]
        have hc1 : ¬ (elemPrev n hn).val < n - 2 - m := by simp [elemPrev_def]
        simp only [dite_eq_right hc1, dite_true, h2]
      · simp only [dite_eq_right h2]
        by_cases h3 : j = elemPrev n hn
        · simp only [dite_eq_left h3]
          have hc1 : (⟨n - 2 - m - 1, by omega⟩ : Fin n).val < n - 2 - m :=
            Nat.sub_lt (by omega) Nat.one_pos
          have hc2 : ¬ ((⟨n - 2 - m - 1, by omega⟩ : Fin n).val + 1 < n - 2 - m) := by
            change ¬ (n - 2 - m - 1 + 1 < n - 2 - m)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ n - 2 - m)]
            exact lt_irrefl _
          simp only [dite_eq_left hc1, dite_eq_right hc2, h3]
        · simp only [dite_eq_right h3]
          by_cases h4 : j.val < n - 2 - m
          · simp only [dite_eq_left h4]
            have hc1 : (⟨j.val - 1, by omega⟩ : Fin n).val < n - 2 - m :=
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) h4
            have hc2 : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 < n - 2 - m := by
              change j.val - 1 + 1 < n - 2 - m
              have hjpos : 1 ≤ j.val := by
                rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
                · exact absurd (Fin.ext hj0) h1
                · exact hjpos
              rw [Nat.sub_add_cancel hjpos]; exact h4
            simp only [dite_eq_left hc1, dite_eq_left hc2]
            ext; change j.val - 1 + 1 = j.val
            have hjpos : 1 ≤ j.val := by
              rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
              · exact absurd (Fin.ext hj0) h1
              · exact hjpos
            exact Nat.sub_add_cancel hjpos
          · simp only [dite_eq_right h4, dite_eq_right h3, dite_eq_right h2]

private lemma unhitWitnessPerm_apply_lt {n m : ℕ} {hn : 2 ≤ n} {hm2 : 2 ≤ m} {hmn : m + 3 ≤ n}
    {j : Fin n} (hj : j.val + 1 < n - 2 - m) :
    unhitWitnessPerm n m hn hm2 hmn j = ⟨j.val + 1, by omega⟩ := by
  dsimp [unhitWitnessPerm]
  rw [ite_eq_left (Nat.lt_of_succ_lt hj), dite_eq_left hj]

private lemma unhitWitnessPerm_apply_edge {n m : ℕ} {hn : 2 ≤ n} {hm2 : 2 ≤ m} {hmn : m + 3 ≤ n}
    {j : Fin n} (hj1 : j.val < n - 2 - m) (hj2 : ¬ j.val + 1 < n - 2 - m) :
    unhitWitnessPerm n m hn hm2 hmn j = elemPrev n hn := by
  dsimp [unhitWitnessPerm]
  rw [ite_eq_left hj1, dite_eq_right hj2]

private lemma unhitWitnessPerm_apply_elemPrev {n m : ℕ} {hn : 2 ≤ n} {hm2 : 2 ≤ m}
    {hmn : m + 3 ≤ n} :
    unhitWitnessPerm n m hn hm2 hmn (elemPrev n hn) = elemLast n hn := by
  have hc1 : ¬ (elemPrev n hn).val < n - 2 - m := by
    change ¬ (n - 2 < n - 2 - m); exact not_lt.mpr (Nat.sub_le _ _)
  dsimp [unhitWitnessPerm]
  rw [ite_eq_right hc1, ite_eq_left rfl]

private lemma unhitWitnessPerm_apply_elemLast {n m : ℕ} {hn : 2 ≤ n} {hm2 : 2 ≤ m}
    {hmn : m + 3 ≤ n} :
    unhitWitnessPerm n m hn hm2 hmn (elemLast n hn) = ⟨0, by omega⟩ := by
  have hc1 : ¬ (elemLast n hn).val < n - 2 - m := by
    change ¬ (n - 1 < n - 2 - m); exact not_lt.mpr (le_trans (Nat.sub_le _ _) (by omega))
  dsimp [unhitWitnessPerm]
  rw [ite_eq_right hc1, ite_eq_right (elemLast_ne_elemPrev hn), ite_eq_left rfl]

private lemma unhitWitnessPerm_apply_fixed {n m : ℕ} {hn : 2 ≤ n} {hm2 : 2 ≤ m}
    {hmn : m + 3 ≤ n} {j : Fin n} (hj1 : n - 2 - m ≤ j.val) (hj2 : j.val < n - 2) :
    unhitWitnessPerm n m hn hm2 hmn j = j := by
  have hc1 : ¬ j.val < n - 2 - m := not_lt.mpr hj1
  have hc2 : j ≠ elemPrev n hn := fun h ↦ by
    have hv := congr_arg Fin.val h; change j.val = n - 2 at hv; omega
  have hc3 : j ≠ elemLast n hn := fun h ↦ by
    have hv := congr_arg Fin.val h; change j.val = n - 1 at hv; omega
  dsimp [unhitWitnessPerm]
  rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]

private lemma unhitWitnessPerm_symm_apply_zero {n m : ℕ} {hn : 2 ≤ n} {hm2 : 2 ≤ m}
    {hmn : m + 3 ≤ n} :
    (unhitWitnessPerm n m hn hm2 hmn).symm ⟨0, by omega⟩ = elemLast n hn := by
  apply (unhitWitnessPerm n m hn hm2 hmn).symm_apply_eq.mpr
  exact unhitWitnessPerm_apply_elemLast.symm

private lemma unhitWitnessPerm_symm_apply_elemLast {n m : ℕ} {hn : 2 ≤ n} {hm2 : 2 ≤ m}
    {hmn : m + 3 ≤ n} :
    (unhitWitnessPerm n m hn hm2 hmn).symm (elemLast n hn) = elemPrev n hn := by
  apply (unhitWitnessPerm n m hn hm2 hmn).symm_apply_eq.mpr
  exact unhitWitnessPerm_apply_elemPrev.symm

private lemma unhitWitnessPerm_symm_apply_elemPrev {n m : ℕ} {hn : 2 ≤ n} {hm2 : 2 ≤ m}
    {hmn : m + 3 ≤ n} :
    (unhitWitnessPerm n m hn hm2 hmn).symm (elemPrev n hn) = ⟨n - 2 - m - 1, by omega⟩ := by
  have hmn' : m + 3 ≤ n := hmn
  apply (unhitWitnessPerm n m hn hm2 hmn).symm_apply_eq.mpr
  have hc1 : (⟨n - 2 - m - 1, by omega⟩ : Fin n).val < n - 2 - m :=
    Nat.sub_lt (by omega) Nat.one_pos
  have hc2 : ¬ ((⟨n - 2 - m - 1, by omega⟩ : Fin n).val + 1 < n - 2 - m) := by
    change ¬ (n - 2 - m - 1 + 1 < n - 2 - m)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n - 2 - m)]; exact lt_irrefl _
  exact (unhitWitnessPerm_apply_edge hc1 hc2).symm

private lemma unhitWitnessPerm_symm_apply_pos_lt {n m : ℕ} {hn : 2 ≤ n} {hm2 : 2 ≤ m}
    {hmn : m + 3 ≤ n} {j : Fin n} (hj0 : 0 < j.val) (hjL : j.val < n - 2 - m) :
    (unhitWitnessPerm n m hn hm2 hmn).symm j = ⟨j.val - 1, by omega⟩ := by
  apply (unhitWitnessPerm n m hn hm2 hmn).symm_apply_eq.mpr
  have hc1 : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 < n - 2 - m := by
    change j.val - 1 + 1 < n - 2 - m
    rw [Nat.sub_add_cancel hj0]; exact hjL
  have h1 := unhitWitnessPerm_apply_lt (hn := hn) (hm2 := hm2) (hmn := hmn) hc1
  have hidx : (⟨(⟨j.val - 1, by omega⟩ : Fin n).val + 1, by omega⟩ : Fin n) = j :=
    Fin.ext (by change j.val - 1 + 1 = j.val; exact Nat.sub_add_cancel hj0)
  exact (h1.trans hidx).symm

private lemma exists_unhit_panhandleS1_of_lt {k n m : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k)
    (hkn2 : k ≤ n - 2) (hm2 : 2 ≤ m) (hmn : m + 3 ≤ n) :
    ∃ x ∈ panhandleS1 k hn (fun _ ↦ 1) m,
      permCycleOfElem x.perm (elemPrev n hn) = permCycleOfElem x.perm (elemLast n hn) := by
  have hmn' : m + 3 ≤ n := hmn
  have hk_bound : k + 2 ≤ n := Nat.add_le_of_le_sub (by omega) hkn2
  let L := n - 2 - m
  let R := n - 3
  have hL_eq : L = n - 2 - m := rfl
  have hL1 : 1 ≤ L := by omega
  let z₀ : Fin n := ⟨0, by omega⟩
  let C_m : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n ↦ j.val < L ∨ n - 2 ≤ j.val)
  let σ := unhitWitnessPerm n m hn hm2 hmn
  have hσ_pow : ∀ (s : ℕ) (hs : s < n - 2 - m),
      (σ ^ s) z₀ =
        ⟨s, Nat.lt_of_lt_of_le hs (le_trans (Nat.sub_le (n - 2) m) (Nat.sub_le n 2))⟩ := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hs)]
      exact unhitWitnessPerm_apply_lt hs
  have hσ_prev : (σ ^ L) z₀ = elemPrev n hn := by
    rw [show L = (L - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
      hσ_pow (L - 1) (by omega)]
    exact unhitWitnessPerm_apply_edge (by dsimp [L] at *; omega) (by dsimp [L] at *; omega)
  have hσ_last : (σ ^ (L + 1)) z₀ = elemLast n hn := by
    rw [pow_succ', Equiv.Perm.mul_apply, hσ_prev]
    exact unhitWitnessPerm_apply_elemPrev
  have hcyc0 : permCycleOfElem σ z₀ = C_m := by
    ext y
    simp only [mem_permCycleOfElem_iff, C_m, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩
      have hstay : ∀ r : ℤ,
          ((σ ^ r) z₀).val < L ∨ n - 2 ≤ ((σ ^ r) z₀).val := by
        intro r
        induction r using Int.induction_on with
        | zero => exact Or.inl hL1
        | succ r ih =>
          rw [add_comm (r : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          have hstep : ∀ z : Fin n, (z.val < L ∨ n - 2 ≤ z.val) →
              ((unhitWitnessPerm n m hn hm2 hmn z).val < L ∨
                n - 2 ≤ (unhitWitnessPerm n m hn hm2 hmn z).val) := fun z hz ↦ by
            rcases hz with hlt | hge
            · by_cases hlt2 : z.val + 1 < n - 2 - m
              · rw [unhitWitnessPerm_apply_lt hlt2]; left; dsimp [L] at *; omega
              · rw [unhitWitnessPerm_apply_edge (by dsimp [L] at hlt; omega) hlt2]
                right; simp [elemPrev_def]
            · have hz_cases : z = elemPrev n hn ∨ z = elemLast n hn := by
                have := z.isLt; simp only [Fin.ext_iff, elemPrev_def, elemLast_def]; omega
              rcases hz_cases with rfl | rfl
              · rw [unhitWitnessPerm_apply_elemPrev]; right; simp [elemLast_def]; omega
              · rw [unhitWitnessPerm_apply_elemLast]; left; exact hL1
          exact hstep _ ih
        | pred r ih =>
          rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
          have hstep : ∀ z : Fin n, (z.val < L ∨ n - 2 ≤ z.val) →
              (((unhitWitnessPerm n m hn hm2 hmn).symm z).val < L ∨
                n - 2 ≤ ((unhitWitnessPerm n m hn hm2 hmn).symm z).val) := fun z hz ↦ by
            rcases hz with hlt | hge
            · by_cases hz0 : z.val = 0
              · have hz_eq : z = ⟨0, by omega⟩ := Fin.ext hz0
                rw [hz_eq, unhitWitnessPerm_symm_apply_zero]; right; simp [elemLast_def]; omega
              · rw [unhitWitnessPerm_symm_apply_pos_lt (by omega) (by dsimp [L] at hlt; omega)]
                left; dsimp [L] at *; omega
            · have hz_cases : z = elemPrev n hn ∨ z = elemLast n hn := by
                have := z.isLt; simp only [Fin.ext_iff, elemPrev_def, elemLast_def]; omega
              rcases hz_cases with rfl | rfl
              · rw [unhitWitnessPerm_symm_apply_elemPrev]; left; dsimp [L] at *; omega
              · rw [unhitWitnessPerm_symm_apply_elemLast]; right; simp [elemPrev_def]
          exact hstep _ ih
      exact hstay r
    · rintro (hlt | hge)
      · exact ⟨(y.val : ℤ), by rw [zpow_natCast, hσ_pow y.val hlt]⟩
      · have hy_cases : y = elemPrev n hn ∨ y = elemLast n hn := by
          have := y.isLt; simp only [Fin.ext_iff, elemPrev_def, elemLast_def]; omega
        rcases hy_cases with rfl | rfl
        · exact ⟨(L : ℤ), by rw [zpow_natCast, hσ_prev]⟩
        · exact ⟨((L + 1 : ℕ) : ℤ), by rw [zpow_natCast, hσ_last]⟩
  have hcycs_singleton : ∀ s : Fin m,
      permCycleOfElem σ ⟨L + s.val, by dsimp [L]; omega⟩ =
        {⟨L + s.val, by dsimp [L]; omega⟩} := by
    intro s
    have hs_lt := s.isLt
    let x₀ : Fin n := ⟨L + s.val, by dsimp [L]; omega⟩
    change permCycleOfElem σ x₀ = {x₀}
    ext y
    simp only [mem_permCycleOfElem_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ Equiv.Perm.SameCycle.refl _ _⟩
    rintro ⟨r, hk⟩
    have hfix : ∀ r : ℤ, (σ ^ r) x₀ = x₀ := by
      intro r
      induction r using Int.induction_on with
      | zero => rfl
      | succ r ih =>
        rw [add_comm (r : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
        exact unhitWitnessPerm_apply_fixed (by dsimp [x₀, L]; omega) (by dsimp [x₀, L]; omega)
      | pred r ih =>
        rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, ih]
        apply (unhitWitnessPerm n m hn hm2 hmn).symm_apply_eq.mpr
        exact (unhitWitnessPerm_apply_fixed
          (by dsimp [x₀, L]; omega) (by dsimp [x₀, L]; omega)).symm
    exact hk.symm.trans (hfix r)
  let singletonElem : Fin m → Fin n := fun s ↦
    if hmk : m ≤ k then
      ⟨R - s.val, by dsimp [R]; omega⟩
    else if hsk : s.val < m - k then
      ⟨L + s.val, by dsimp [L]; omega⟩
    else
      ⟨R - (s.val - (m - k)), by dsimp [R]; omega⟩
  have hsing_bounds : ∀ s : Fin m,
      L ≤ (singletonElem s).val ∧ (singletonElem s).val ≤ R := fun s ↦ by
    dsimp [singletonElem, L, R]
    split_ifs <;> dsimp <;> omega
  have hsing_inj : Function.Injective singletonElem := fun s₁ s₂ h ↦ by
    have hv := congr_arg Fin.val h
    dsimp [singletonElem, L, R] at hv
    split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)
  let cyc : Fin (m + 1) → Finset (Fin n) := fun i ↦
    if hi : i.val < m then {singletonElem ⟨i.val, hi⟩} else C_m
  have hmem : ∀ i : Fin (m + 1), cyc i ∈ permCycles σ := fun i ↦ by
    dsimp [cyc]
    split_ifs with hi
    · rw [mem_permCycles_iff]
      refine ⟨singletonElem ⟨i.val, hi⟩, ?_⟩
      have hb := hsing_bounds ⟨i.val, hi⟩
      have hidx : singletonElem ⟨i.val, hi⟩ =
          ⟨L + ((singletonElem ⟨i.val, hi⟩).val - L), by dsimp [L]; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hcycs_singleton
        ⟨(singletonElem ⟨i.val, hi⟩).val - L, by dsimp [L, R] at hb ⊢; omega⟩]
    · rw [mem_permCycles_iff]
      exact ⟨z₀, hcyc0⟩
  have hinj : Function.Injective cyc := fun i₁ i₂ h ↦ by
    have : 2 ≤ n := hn
    dsimp [cyc] at h
    by_cases h1 : i₁.val < m <;> by_cases h2 : i₂.val < m
    · rw [dite_eq_left h1, dite_eq_left h2] at h
      exact Fin.ext (congr_arg (Fin.val : Fin m → ℕ)
        (hsing_inj (Finset.singleton_injective h)))
    · exfalso
      rw [dite_eq_left h1, dite_eq_right h2] at h
      have hmem0 : z₀ ∈ C_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hL1⟩
      rw [← h, Finset.mem_singleton] at hmem0
      have hb := hsing_bounds ⟨i₁.val, h1⟩
      rw [← hmem0] at hb; dsimp [z₀] at hb; omega
    · exfalso
      rw [dite_eq_right h1, dite_eq_left h2] at h
      have hmem0 : z₀ ∈ C_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hL1⟩
      rw [h, Finset.mem_singleton] at hmem0
      have hb := hsing_bounds ⟨i₂.val, h2⟩
      rw [← hmem0] at hb; dsimp [z₀] at hb; omega
    · have := i₁.isLt; have := i₂.isLt
      exact Fin.ext (by omega)
  have huniv_eq : permCycles σ = Finset.univ.image cyc := by
    ext C
    simp only [mem_permCycles_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      by_cases hz : z.val < L ∨ n - 2 ≤ z.val
      · have hzCm : z ∈ C_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩
        dsimp [cyc]; rw [dite_eq_right (Nat.lt_irrefl m), ← hcyc0]
        exact eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ z₀)
          (hcyc0 ▸ hzCm)
      · have hz_range : L ≤ z.val ∧ z.val ≤ R := by
          have := z.isLt; dsimp [L, R]; omega
        have hsurj : ∃ s : Fin m, singletonElem s = z := by
          by_cases hmk : m ≤ k
          · refine ⟨⟨R - z.val, by dsimp [L, R] at hz_range ⊢; omega⟩, ?_⟩
            ext; dsimp [singletonElem]; rw [dite_eq_left hmk]; dsimp; omega
          · by_cases hzk : z.val ≤ R - k
            · refine ⟨⟨z.val - L, by dsimp [L, R] at hz_range ⊢; omega⟩, ?_⟩
              ext; dsimp [singletonElem]
              rw [dite_eq_right hmk]
              split_ifs <;> dsimp [L, R] at hz_range ⊢ <;> omega
            · refine ⟨⟨(m - k) + (R - z.val), by dsimp [L, R] at hz_range ⊢; omega⟩, ?_⟩
              ext; dsimp [singletonElem]
              rw [dite_eq_right hmk]
              split_ifs <;> dsimp [L, R] at hz_range ⊢ <;> omega
        obtain ⟨s, rfl⟩ := hsurj
        refine ⟨⟨s.val, by omega⟩, ?_⟩
        have hmem_s := hmem ⟨s.val, by have := s.isLt; omega⟩
        have hcyc_s : cyc ⟨s.val, by have := s.isLt; omega⟩ = {singletonElem s} := by
          dsimp [cyc]; rw [ite_eq_left s.isLt]
        rw [hcyc_s] at hmem_s ⊢
        exact eq_permCycleOfElem_of_mem hmem_s (Finset.mem_singleton_self _)
    · rintro ⟨i, rfl⟩
      exact (mem_permCycles_iff σ).mp (hmem i)
  have hcard : #(permCycles σ) = m + 1 := by
    rw [huniv_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hlast : cyc ⟨m + 1 - 1, by omega⟩ = permCycleOfElem σ ⟨0, by omega⟩ := by
    dsimp [cyc]; rw [dite_eq_right (by omega), hcyc0]
  let w : Finset (Fin n) → ℕ := fun C ↦ if C = C_m then (if m ≤ k then k - m else 0) else 0
  let x := mkCOWPOfOrderedCycles (by omega : 0 < n) (by omega : 0 < m + 1) σ cyc
    hmem hinj hcard hlast w
  refine ⟨x, ?_, ?_⟩
  · have hdes : x.descentCount = if m ≤ k then m else k := by
      rw [descentCount_mkCOWPOfOrderedCycles_eq_seqDesCount, seqDesCount_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      by_cases hmk : m ≤ k
      · rw [ite_eq_left hmk]
        have hall : ∀ i ∈ Finset.range m,
            (if h : i + 1 < m + 1 then
              if (cyc ⟨i + 1, h⟩).min' (nonempty_of_mem_permCycles (hmem _)) <
                 (cyc ⟨i, by omega⟩).min' (nonempty_of_mem_permCycles (hmem _)) then 1 else 0
            else 0) = 1 := fun i hi ↦ by
          rw [Finset.mem_range] at hi
          rw [dite_eq_left (by omega)]
          by_cases hi1 : i + 1 < m
          · simp only [cyc, hi, hi1, dite_true, Finset.min'_singleton]
            split_ifs with hlt
            · rfl
            · exfalso
              simp only [singletonElem, dite_eq_left hmk, Fin.lt_def] at hlt; omega
          · have hi_eq : i + 1 = m := by omega
            have hmin_m : (cyc ⟨i + 1, by omega⟩).min'
                (nonempty_of_mem_permCycles (hmem _)) = z₀ := by
              apply le_antisymm
              · apply Finset.min'_le
                simp only [cyc, hi1, dite_false, C_m, Finset.mem_filter, Finset.mem_univ,
                  true_and, z₀]
                exact Or.inl hL1
              · exact Fin.le_def.mpr (Nat.zero_le _)
            simp only [hmin_m, cyc, hi, dite_true, Finset.min'_singleton]
            split_ifs with hlt
            · rfl
            · exfalso
              have hb := hsing_bounds ⟨i, hi⟩
              simp only [Fin.lt_def, z₀] at hlt hb; omega
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      · rw [ite_eq_right hmk]
        let gTerm : ℕ → ℕ := fun i ↦
          if h : i + 1 < m + 1 then
            if (cyc ⟨i + 1, h⟩).min' (nonempty_of_mem_permCycles (hmem _)) <
               (cyc ⟨i, by omega⟩).min' (nonempty_of_mem_permCycles (hmem _)) then 1 else 0
          else 0
        change ∑ i ∈ Finset.range m, gTerm i = k
        have hsplit : m = (m - k) + k := by omega
        rw [hsplit, Finset.sum_range_add]
        have hzero_part : ∑ r ∈ Finset.range (m - k), gTerm r = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          dsimp [gTerm]
          rw [dite_eq_left (by omega)]
          simp only [cyc, show r < m by omega, show r + 1 < m by omega, dite_true,
            Finset.min'_singleton]
          rw [ite_eq_right]
          simp only [singletonElem, dite_eq_right hmk]
          split_ifs <;> simp only [Fin.lt_def, not_lt, L, R] <;> omega
        have hone_part : ∑ r ∈ Finset.range k, gTerm ((m - k) + r) = k := by
          have hall : ∀ r ∈ Finset.range k, gTerm ((m - k) + r) = 1 := fun r hr ↦ by
            rw [Finset.mem_range] at hr
            dsimp [gTerm]
            rw [dite_eq_left (by omega)]
            by_cases hr1 : r + 1 < k
            · simp only [cyc, show (m - k) + r < m by omega,
                show (m - k) + r + 1 < m by omega, dite_true, Finset.min'_singleton]
              split_ifs with hlt
              · rfl
              · exfalso
                simp only [singletonElem, dite_eq_right hmk,
                  dite_eq_right (show ¬ ((m - k) + r < m - k) by omega),
                  dite_eq_right (show ¬ ((m - k) + r + 1 < m - k) by omega), Fin.lt_def] at hlt
                omega
            · have hr_eq : (m - k) + r + 1 = m := by omega
              have hmin_m : (cyc ⟨(m - k) + r + 1, by omega⟩).min'
                  (nonempty_of_mem_permCycles (hmem _)) = z₀ := by
                apply le_antisymm
                · apply Finset.min'_le
                  simp only [cyc, show ¬ ((m - k) + r + 1 < m) by omega, dite_false, C_m,
                    Finset.mem_filter, Finset.mem_univ, true_and, z₀]
                  exact Or.inl hL1
                · exact Fin.le_def.mpr (Nat.zero_le _)
              simp only [hmin_m, cyc, show (m - k) + r < m by omega, dite_true,
                Finset.min'_singleton]
              split_ifs with hlt
              · rfl
              · exfalso
                have hb := hsing_bounds ⟨(m - k) + r, by omega⟩
                simp only [Fin.lt_def, z₀] at hlt hb; omega
          rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        rw [hzero_part, hone_part, zero_add]
    have hwt_tot : x.totalWeight = if m ≤ k then k - m else 0 := by
      rw [totalWeight_mkCOWPOfOrderedCycles, Fin.sum_univ_castSucc]
      have h0 : ∑ i : Fin m, w (cyc i.castSucc) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : cyc i.castSucc ≠ C_m := fun h ↦ by
          have : cyc i.castSucc = cyc ⟨m, Nat.lt_succ_self m⟩ := by
            rw [h]; dsimp [cyc]; rw [dite_eq_right (Nat.lt_irrefl m)]
          exact absurd (congr_arg Fin.val (hinj this)) (by dsimp; omega)
        simp [w, hne]
      have hlast_w : w (cyc (Fin.last m)) = if m ≤ k then k - m else 0 := by
        have heq : cyc (Fin.last m) = C_m := by
          dsimp [cyc]; rw [dite_eq_right (Nat.lt_irrefl m)]
        simp [w, heq]
      rw [h0, hlast_w, zero_add]
    have hmem_type : x ∈ cowpOfTypeFinset n (m + 1) k := by
      rw [mem_cowpOfTypeFinset_iff]
      refine ⟨hcard, ?_⟩
      rw [hwt_tot, hdes]
      split_ifs <;> omega
    simp only [panhandleS1_def, ite_eq_left (Or.inr (by omega : 0 < m)), Finset.mem_filter]
    refine ⟨hmem_type, fun C hcC ↦ ?_⟩
    have hcC' : C ∈ Finset.univ.image cyc := by
      dsimp only [x] at hcC
      simp only [perm_mkCOWPOfOrderedCycles] at hcC
      rwa [huniv_eq] at hcC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hcC'
    dsimp [cyc]
    split_ifs with hi
    · rw [isProperlyPanhandleWeighted_def, panhandleCycleCap_one]
      have hwt_s : x.weight {singletonElem ⟨i.val, hi⟩} = 0 := by
        simp only [x, weight_mkCOWPOfOrderedCycles]
        have hne : ({singletonElem ⟨i.val, hi⟩} : Finset (Fin n)) ≠ C_m := fun h ↦ by
          have hmem0 : z₀ ∈ C_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hL1⟩
          rw [← h, Finset.mem_singleton] at hmem0
          have hb := hsing_bounds ⟨i.val, hi⟩
          rw [← hmem0] at hb; dsimp [z₀] at hb; omega
        rw [ite_eq_left (by
          have hm_i := hmem ⟨i.val, by have := hi; omega⟩
          dsimp [cyc] at hm_i; rw [dite_eq_left hi] at hm_i; exact hm_i)]
        simp [w, hne]
      have hnp : elemPrev n (by omega) ∉ ({singletonElem ⟨i.val, hi⟩} : Finset (Fin n)) := by
        rw [Finset.mem_singleton]; intro h
        have hb := hsing_bounds ⟨i.val, hi⟩
        have : 2 ≤ n := hn
        rw [← h] at hb; simp [elemPrev_def, R] at hb; omega
      rw [ite_eq_right (fun h ↦ hnp h.1), Finset.card_singleton, hwt_s]
      exact Nat.one_pos
    · rw [isProperlyPanhandleWeighted_def, panhandleCycleCap_one]
      have hp_cm : elemPrev n (by omega) ∈ C_m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp [elemPrev_def])⟩
      have hl_cm : elemLast n (by omega) ∈ C_m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp [elemLast_def]; omega)⟩
      have hwt_cm : x.weight C_m = if m ≤ k then k - m else 0 := by
        simp only [x, weight_mkCOWPOfOrderedCycles]
        rw [ite_eq_left (by
          have hm_i := hmem ⟨m, Nat.lt_succ_self m⟩
          dsimp [cyc] at hm_i; rw [dite_eq_right (Nat.lt_irrefl m)] at hm_i; exact hm_i)]
        simp [w]
      have hcard_cm : #C_m = n - m := by
        let fInit : Fin L → Fin n := fun t ↦ ⟨t.val, by have := t.isLt; omega⟩
        have hfInit_inj : Function.Injective fInit := fun a b h ↦
          Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h)
        let S_init : Finset (Fin n) := (Finset.univ : Finset (Fin L)).image fInit
        let S_tail : Finset (Fin n) := {elemPrev n hn, elemLast n hn}
        have heq_cm : C_m = S_init ∪ S_tail := by
          ext y
          simp only [C_m, S_init, fInit, S_tail, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, elemPrev_def, elemLast_def]
          have := y.isLt
          refine ⟨?_, ?_⟩
          · rintro (hlt | hge)
            · left; exact ⟨⟨y.val, hlt⟩, rfl⟩
            · right; omega
          · rintro (⟨t, hy⟩ | hy | hy) <;> dsimp [L] at * <;> omega
        have hdisj_cm : Disjoint S_init S_tail := by
          refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy1
          have ht := t.isLt
          simp only [S_tail, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hy2
          dsimp [fInit, L] at hy2 ht
          rw [elemPrev_def, elemLast_def] at hy2
          dsimp only at hy2
          omega
        rw [heq_cm, Finset.card_union_of_disjoint hdisj_cm]
        dsimp [S_init, S_tail]
        rw [Finset.card_image_of_injective _ hfInit_inj,
          Finset.card_univ, Fintype.card_fin, Finset.card_pair (elemPrev_ne_elemLast hn)]
        omega
      rw [ite_eq_left ⟨hp_cm, hl_cm⟩, hwt_cm, hcard_cm]
      split_ifs <;> omega
  · dsimp only [x]
    have hp_cm : elemPrev n hn ∈ C_m :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp [elemPrev_def])⟩
    have hl_cm : elemLast n hn ∈ C_m :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simp [elemLast_def]; omega)⟩
    have hcm_cyc : C_m ∈ permCycles σ := (mem_permCycles_iff σ).mpr ⟨z₀, hcyc0⟩
    exact (eq_permCycleOfElem_of_mem hcm_cyc hp_cm).symm.trans
      (eq_permCycleOfElem_of_mem hcm_cyc hl_cm)

private lemma exists_unhit_panhandleS1_eq_sub_two {k n m : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k)
    (hkn2 : k ≤ n - 2) (hm2 : 2 ≤ m) (hmeq : m = n - 2) :
    ∃ x ∈ panhandleS1 k hn (fun _ ↦ 1) m,
      permCycleOfElem x.perm (elemPrev n hn) = permCycleOfElem x.perm (elemLast n hn) := by
  have hk_bound : k + 2 ≤ n := Nat.add_le_of_le_sub (by omega) hkn2
  have hkm : k ≤ m := by omega
  let p := elemPrev n hn
  let b := elemLast n hn
  let σ : Equiv.Perm (Fin n) := Equiv.swap p b
  let C_pair : Finset (Fin n) := {p, b}
  have hcyc_pair : permCycleOfElem σ p = C_pair := by
    ext y
    simp only [mem_permCycleOfElem_iff, C_pair, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩
      induction r using Int.induction_on with
      | zero => exact Or.inl rfl
      | succ r ih =>
        rw [add_comm (r : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · right; exact Equiv.swap_apply_left p b
        · left; exact Equiv.swap_apply_right p b
      | pred r ih =>
        rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        rcases ih with h | h <;> rw [h]
        · right; exact Equiv.swap_apply_left p b
        · left; exact Equiv.swap_apply_right p b
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp [σ]⟩
  have hcyc_fix : ∀ z : Fin n, z.val < m → permCycleOfElem σ z = {z} := by
    intro z hz
    have hzp : z ≠ p := by simp [Fin.ext_iff, p, elemPrev_def]; omega
    have hzb : z ≠ b := by simp [Fin.ext_iff, b, elemLast_def]; omega
    ext y
    simp only [mem_permCycleOfElem_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ Equiv.Perm.SameCycle.refl _ _⟩
    rintro ⟨r, hk⟩
    have hfix : ∀ r : ℤ, (σ ^ r) z = z := by
      intro r
      induction r using Int.induction_on with
      | zero => rfl
      | succ r ih =>
        rw [add_comm (r : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
        exact Equiv.swap_apply_of_ne_of_ne hzp hzb
      | pred r ih =>
        rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by omega, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ih]
        exact Equiv.swap_apply_of_ne_of_ne hzp hzb
    exact hk.symm.trans (hfix r)
  let singVal : Fin (m - 1) → Fin n := fun s ↦
    if hs : s.val < m - k then
      ⟨s.val + 1, by omega⟩
    else
      ⟨m - 1 - (s.val - (m - k)), by omega⟩
  have hsing_bounds : ∀ s : Fin (m - 1), 1 ≤ (singVal s).val ∧ (singVal s).val ≤ m - 1 := by
    intro s; have := s.isLt; dsimp [singVal]; split_ifs <;> dsimp <;> omega
  have hsing_inj : Function.Injective singVal := by
    intro s₁ s₂ h
    have hv := congr_arg Fin.val h
    have := s₁.isLt; have := s₂.isLt
    dsimp [singVal] at hv
    split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)
  have hn0 : 0 < n := by omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk0) with hk1_lt | hk2
  · have hk1 : k = 1 := hk1_lt.symm
    let cyc : Fin (m + 1) → Finset (Fin n) := fun i ↦
      if hi1 : i.val < m - 1 then {⟨i.val + 1, by omega⟩}
      else if i.val = m - 1 then C_pair
      else {⟨0, hn0⟩}
    have hmem : ∀ i : Fin (m + 1), cyc i ∈ permCycles σ := fun i ↦ by
      dsimp [cyc]
      split_ifs with hi1 hi2
      · rw [mem_permCycles_iff]
        exact ⟨⟨i.val + 1, by omega⟩, hcyc_fix _ (by dsimp only; omega)⟩
      · rw [mem_permCycles_iff]; exact ⟨p, hcyc_pair⟩
      · rw [mem_permCycles_iff]; exact ⟨⟨0, hn0⟩, hcyc_fix _ (by dsimp only; omega)⟩
    have hinj : Function.Injective cyc := fun i₁ i₂ h ↦ by
      have := i₁.isLt; have := i₂.isLt
      dsimp [cyc] at h
      split_ifs at h with h1a h2a h2b h1b h2c
      · have hv := congr_arg Fin.val (Finset.singleton_injective h)
        dsimp only at hv; exact Fin.ext (by omega)
      · exfalso
        have hm : p ∈ C_pair := Finset.mem_insert_self _ _
        rw [← h, Finset.mem_singleton] at hm
        have hv := congr_arg Fin.val hm; dsimp [p] at hv; rw [elemPrev_def] at hv
        dsimp only at hv; omega
      · exfalso
        have hv := congr_arg Fin.val (Finset.singleton_injective h); dsimp only at hv; omega
      · exfalso
        have hm : p ∈ C_pair := Finset.mem_insert_self _ _
        rw [h, Finset.mem_singleton] at hm
        have hv := congr_arg Fin.val hm; dsimp [p] at hv; rw [elemPrev_def] at hv
        dsimp only at hv; omega
      · exact Fin.ext (by omega)
      · exfalso
        have hm : (⟨0, hn0⟩ : Fin n) ∈ C_pair := by rw [h]; exact Finset.mem_singleton_self _
        simp [C_pair, p, b, elemPrev_def, elemLast_def, Fin.ext_iff] at hm; omega
      · exfalso
        have hv := congr_arg Fin.val (Finset.singleton_injective h); dsimp only at hv; omega
      · exfalso
        have hm : (⟨0, hn0⟩ : Fin n) ∈ C_pair := by rw [← h]; exact Finset.mem_singleton_self _
        simp [C_pair, p, b, elemPrev_def, elemLast_def, Fin.ext_iff] at hm; omega
      · exact Fin.ext (by omega)
    have huniv_eq : permCycles σ = Finset.univ.image cyc := by
      ext C
      simp only [mem_permCycles_iff, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, rfl⟩
        have := z.isLt
        by_cases hz0 : z.val = 0
        · have hz_eq : z = ⟨0, hn0⟩ := Fin.ext hz0
          refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩
          dsimp [cyc]; rw [dite_eq_right (by omega), ite_eq_right (by omega), hz_eq,
            hcyc_fix _ (by dsimp only; omega)]
        · by_cases hzm : z.val < m
          · refine ⟨⟨z.val - 1, by omega⟩, ?_⟩
            dsimp [cyc]; rw [dite_eq_left (by omega)]
            have hz_eq : (⟨z.val - 1 + 1, by omega⟩ : Fin n) = z := Fin.ext (by dsimp; omega)
            rw [hz_eq, hcyc_fix _ hzm]
          · have hz_pair : z = p ∨ z = b := by
              simp only [Fin.ext_iff, p, b, elemPrev_def, elemLast_def]; omega
            refine ⟨⟨m - 1, by omega⟩, ?_⟩
            dsimp [cyc]; rw [dite_eq_right (by omega), ite_eq_left rfl, ← hcyc_pair]
            rcases hz_pair with rfl | rfl
            · rfl
            · exact eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ p)
                (hcyc_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rintro ⟨i, rfl⟩
        exact (mem_permCycles_iff σ).mp (hmem i)
    have hcard : #(permCycles σ) = m + 1 := by
      rw [huniv_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hlast : cyc ⟨m + 1 - 1, by omega⟩ = permCycleOfElem σ ⟨0, hn0⟩ := by
      dsimp [cyc]; rw [dite_eq_right (by omega), ite_eq_right (by omega),
        hcyc_fix _ (by dsimp only; omega)]
    let x := mkCOWPOfOrderedCycles hn0 (by omega : 0 < m + 1) σ cyc
      hmem hinj hcard hlast (fun _ ↦ 0)
    refine ⟨x, ?_, ?_⟩
    · have hcyc_prev : cyc ⟨m - 1, by omega⟩ = C_pair := by
        dsimp [cyc]; rw [dite_eq_right (by omega), ite_eq_left rfl]
      have hmin_prev : (cyc ⟨m - 1, by omega⟩).min'
          (nonempty_of_mem_permCycles (hmem _)) = p := by
        apply le_antisymm
        · apply Finset.min'_le; rw [hcyc_prev]; exact Finset.mem_insert_self _ _
        · apply Finset.le_min'; intro y hy
          rw [hcyc_prev] at hy
          rcases Finset.mem_insert.mp hy with rfl | hyb
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hyb]
            simp [Fin.le_def, p, b, elemPrev_def, elemLast_def]; omega
      have hdes : x.descentCount = 1 := by
        rw [descentCount_mkCOWPOfOrderedCycles_eq_seqDesCount, seqDesCount_eq_sum_range]
        simp only [Nat.add_sub_cancel]
        let gTerm : ℕ → ℕ := fun i ↦
          if h : i + 1 < m + 1 then
            if (cyc ⟨i + 1, h⟩).min' (nonempty_of_mem_permCycles (hmem _)) <
               (cyc ⟨i, by omega⟩).min' (nonempty_of_mem_permCycles (hmem _)) then 1 else 0
          else 0
        change ∑ i ∈ Finset.range m, gTerm i = 1
        have hm1 : m = (m - 1) + 1 := by omega
        have hsplit_m : ∑ i ∈ Finset.range m, gTerm i =
            ∑ i ∈ Finset.range ((m - 1) + 1), gTerm i :=
          congrArg (fun r ↦ ∑ i ∈ Finset.range r, gTerm i) hm1
        rw [hsplit_m, Finset.sum_range_succ]
        have hzero_part : ∑ r ∈ Finset.range (m - 1), gTerm r = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          dsimp [gTerm]; rw [dite_eq_left (by omega)]
          by_cases hr1 : r + 1 < m - 1
          · simp only [cyc, hr, hr1, dite_true, Finset.min'_singleton]
            refine ite_eq_right fun hlt ↦ ?_
            change r + 1 + 1 < r + 1 at hlt; omega
          · have hr_eq : (⟨r + 1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hr_eq, hmin_prev]
            simp only [cyc, hr, dite_true, Finset.min'_singleton]
            refine ite_eq_right fun hlt ↦ ?_
            change n - 2 < r + 1 at hlt; omega
        have hlast_des : gTerm (m - 1) = 1 := by
          dsimp [gTerm]; rw [dite_eq_left (by omega)]
          have hmin_last : (cyc ⟨m - 1 + 1, by omega⟩).min'
              (nonempty_of_mem_permCycles (hmem _)) = ⟨0, hn0⟩ := by
            apply le_antisymm
            · apply Finset.min'_le
              dsimp [cyc]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]
              exact Finset.mem_singleton_self _
            · exact Fin.le_def.mpr (Nat.zero_le _)
          rw [hmin_last, hmin_prev, ite_eq_left (by simp [Fin.lt_def, p, elemPrev_def]; omega)]
        rw [hzero_part, hlast_des, zero_add]
      have hwt_tot : x.totalWeight = 0 := by
        rw [totalWeight_mkCOWPOfOrderedCycles]; simp
      have hmem_type : x ∈ cowpOfTypeFinset n (m + 1) k := by
        rw [mem_cowpOfTypeFinset_iff]
        refine ⟨hcard, ?_⟩
        rw [hwt_tot, hdes, zero_add, hk1]
      simp only [panhandleS1_def, ite_eq_left (Or.inr (by omega : 0 < m)), Finset.mem_filter]
      refine ⟨hmem_type, fun C hcC ↦ ?_⟩
      have hwt0 : x.weight C = 0 := by dsimp [x]; simp
      rw [isProperlyPanhandleWeighted_def, hwt0, panhandleCycleCap_one]
      have hpos_C : 0 < #C := nonempty_of_mem_permCycles hcC |>.card_pos
      split_ifs with hboth
      · have h2_le : 2 ≤ #C := by
          rw [← Finset.card_pair (elemPrev_ne_elemLast hn)]
          exact Finset.card_le_card
            (Finset.insert_subset hboth.1 (Finset.singleton_subset_iff.mpr hboth.2))
        omega
      · exact hpos_C
    · dsimp [x]
      have hcp_cyc : C_pair ∈ permCycles σ := (mem_permCycles_iff σ).mpr ⟨p, hcyc_pair⟩
      exact (eq_permCycleOfElem_of_mem hcp_cyc (Finset.mem_insert_self _ _)).symm.trans
        (eq_permCycleOfElem_of_mem hcp_cyc
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  · have hk2 : 2 ≤ k := hk2
    let singVal : Fin (m - 1) → Fin n := fun s ↦
      if hs : s.val < m - k then
        ⟨s.val + 1, by omega⟩
      else
        ⟨m - 1 - (s.val - (m - k)), by omega⟩
    have hsing_bounds : ∀ s : Fin (m - 1), 1 ≤ (singVal s).val ∧ (singVal s).val ≤ m - 1 := by
      intro s; have := s.isLt; dsimp [singVal]; split_ifs <;> dsimp <;> omega
    have hsing_inj : Function.Injective singVal := by
      intro s₁ s₂ h
      have hv := congr_arg Fin.val h
      have := s₁.isLt; have := s₂.isLt
      dsimp [singVal] at hv
      split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)
    let cyc : Fin (m + 1) → Finset (Fin n) := fun i ↦
      if hi0 : i.val = 0 then C_pair
      else if him : i.val < m then {singVal ⟨i.val - 1, by omega⟩}
      else {⟨0, hn0⟩}
    have hmem : ∀ i : Fin (m + 1), cyc i ∈ permCycles σ := fun i ↦ by
      dsimp [cyc]
      split_ifs with hi0 him
      · rw [mem_permCycles_iff]; exact ⟨p, hcyc_pair⟩
      · rw [mem_permCycles_iff]
        have hb := hsing_bounds ⟨i.val - 1, by omega⟩
        exact ⟨singVal ⟨i.val - 1, by omega⟩, hcyc_fix _ (by omega)⟩
      · rw [mem_permCycles_iff]; exact ⟨⟨0, hn0⟩, hcyc_fix _ (by dsimp only; omega)⟩
    have hinj : Function.Injective cyc := fun i₁ i₂ h ↦ by
      have := i₁.isLt; have := i₂.isLt
      dsimp [cyc] at h
      split_ifs at h with h0a hma h0b hmb h0c hmc
      · exact Fin.ext (by omega)
      · exfalso
        have hm : p ∈ C_pair := Finset.mem_insert_self _ _
        rw [h, Finset.mem_singleton] at hm
        have hb := hsing_bounds ⟨i₂.val - 1, by omega⟩
        rw [← hm] at hb; dsimp [p] at hb; rw [elemPrev_def] at hb; dsimp only at hb; omega
      · exfalso
        have hm : (⟨0, hn0⟩ : Fin n) ∈ C_pair := by rw [h]; exact Finset.mem_singleton_self _
        simp [C_pair, p, b, elemPrev_def, elemLast_def, Fin.ext_iff] at hm; omega
      · exfalso
        have hm : p ∈ C_pair := Finset.mem_insert_self _ _
        rw [← h, Finset.mem_singleton] at hm
        have hb := hsing_bounds ⟨i₁.val - 1, by omega⟩
        rw [← hm] at hb; dsimp [p] at hb; rw [elemPrev_def] at hb; dsimp only at hb; omega
      · have hs := hsing_inj (Finset.singleton_injective h)
        have hv := congr_arg Fin.val hs; dsimp only at hv
        exact Fin.ext (by omega)
      · exfalso
        have hm := Finset.singleton_injective h
        have hb := hsing_bounds ⟨i₁.val - 1, by omega⟩
        rw [hm] at hb; dsimp at hb; omega
      · exfalso
        have hm : (⟨0, hn0⟩ : Fin n) ∈ C_pair := by rw [← h]; exact Finset.mem_singleton_self _
        simp [C_pair, p, b, elemPrev_def, elemLast_def, Fin.ext_iff] at hm; omega
      · exfalso
        have hm := Finset.singleton_injective h
        have hb := hsing_bounds ⟨i₂.val - 1, by omega⟩
        rw [← hm] at hb; dsimp at hb; omega
      · exact Fin.ext (by omega)
    have huniv_eq : permCycles σ = Finset.univ.image cyc := by
      ext C
      simp only [mem_permCycles_iff, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, rfl⟩
        have := z.isLt
        by_cases hz0 : z.val = 0
        · have hz_eq : z = ⟨0, hn0⟩ := Fin.ext hz0
          refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩
          dsimp [cyc]; rw [ite_eq_right (by omega), dite_eq_right (by omega), hz_eq,
            hcyc_fix _ (by dsimp only; omega)]
        · by_cases hzm : z.val < m
          · have hsurj : ∃ s : Fin (m - 1), singVal s = z := by
              by_cases hzk : z.val ≤ m - k
              · refine ⟨⟨z.val - 1, by omega⟩, ?_⟩
                ext; dsimp [singVal]
                split_ifs <;> dsimp <;> omega
              · refine ⟨⟨(m - k) + (m - 1 - z.val), by omega⟩, ?_⟩
                ext; dsimp [singVal]
                split_ifs <;> dsimp <;> omega
            obtain ⟨s, rfl⟩ := hsurj
            refine ⟨⟨s.val + 1, by have := s.isLt; omega⟩, ?_⟩
            have hb := hsing_bounds s
            have hs_lt : s.val < m - 1 := s.isLt
            dsimp [cyc]
            rw [ite_eq_left (show s.val + 1 < m by omega), hcyc_fix _ (by omega)]
          · have hz_pair : z = p ∨ z = b := by
              simp only [Fin.ext_iff, p, b, elemPrev_def, elemLast_def]; omega
            refine ⟨⟨0, by omega⟩, ?_⟩
            dsimp [cyc]; rw [← hcyc_pair]
            rcases hz_pair with rfl | rfl
            · rfl
            · exact eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ p)
                (hcyc_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rintro ⟨i, rfl⟩
        exact (mem_permCycles_iff σ).mp (hmem i)
    have hcard : #(permCycles σ) = m + 1 := by
      rw [huniv_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hlast : cyc ⟨m + 1 - 1, by omega⟩ = permCycleOfElem σ ⟨0, hn0⟩ := by
      dsimp [cyc]
      rw [ite_eq_right (show ¬ (m = 0) by omega),
        dite_eq_right (show ¬ (m < m) by omega),
        hcyc_fix _ (by dsimp only; omega)]
    let x := mkCOWPOfOrderedCycles hn0 (by omega : 0 < m + 1) σ cyc
      hmem hinj hcard hlast (fun _ ↦ 0)
    refine ⟨x, ?_, ?_⟩
    · have hmin0 : (cyc ⟨0, by omega⟩).min' (nonempty_of_mem_permCycles (hmem _)) = p := by
        have hcyc0 : cyc ⟨0, by omega⟩ = C_pair := rfl
        apply le_antisymm
        · apply Finset.min'_le; rw [hcyc0]; exact Finset.mem_insert_self _ _
        · apply Finset.le_min'; intro y hy
          rw [hcyc0] at hy
          rcases Finset.mem_insert.mp hy with rfl | hyb
          · exact le_rfl
          · rw [Finset.mem_singleton.mp hyb]
            simp [Fin.le_def, p, b, elemPrev_def, elemLast_def]; omega
      have hdes : x.descentCount = k := by
        rw [descentCount_mkCOWPOfOrderedCycles_eq_seqDesCount, seqDesCount_eq_sum_range]
        simp only [Nat.add_sub_cancel]
        let gTerm : ℕ → ℕ := fun i ↦
          if h : i + 1 < m + 1 then
            if (cyc ⟨i + 1, h⟩).min' (nonempty_of_mem_permCycles (hmem _)) <
               (cyc ⟨i, by omega⟩).min' (nonempty_of_mem_permCycles (hmem _)) then 1 else 0
          else 0
        change ∑ i ∈ Finset.range m, gTerm i = k
        have hm1 : m = (m - 1) + 1 := by omega
        have hsplit_m : ∑ i ∈ Finset.range m, gTerm i =
            ∑ i ∈ Finset.range ((m - 1) + 1), gTerm i :=
          congrArg (fun r ↦ ∑ i ∈ Finset.range r, gTerm i) hm1
        rw [hsplit_m, Finset.sum_range_succ]
        have hlast_des : gTerm (m - 1) = 1 := by
          dsimp [gTerm]; rw [dite_eq_left (show m - 1 + 1 < m + 1 by omega)]
          have hmin_last : (cyc ⟨m - 1 + 1, by omega⟩).min'
              (nonempty_of_mem_permCycles (hmem _)) = ⟨0, hn0⟩ := by
            apply le_antisymm
            · apply Finset.min'_le
              dsimp [cyc]
              rw [dite_eq_right (show ¬ (m - 1 + 1 < m) by omega)]
              exact Finset.mem_singleton_self _
            · exact Fin.le_def.mpr (Nat.zero_le _)
          have hidx_prev : (⟨m - 1, by omega⟩ : Fin (m + 1)) = ⟨(m - 2) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hmin_last, hidx_prev]
          simp only [cyc, dite_eq_right (show ¬ ((m - 2) + 1 = 0) by omega),
            dite_eq_left (show (m - 2) + 1 < m by omega), Finset.min'_singleton]
          obtain ⟨hb1, _⟩ := hsing_bounds ⟨(m - 2) + 1 - 1, by omega⟩
          by_cases hlt : (⟨0, hn0⟩ : Fin n) < singVal ⟨(m - 2) + 1 - 1, by omega⟩
          · rw [ite_eq_left hlt]
          · simp only [Fin.lt_def] at hlt; omega
        have hfront_des : ∑ i ∈ Finset.range (m - 1), gTerm i = k - 1 := by
          have hm1' : m - 1 = (m - 2) + 1 := by omega
          rw [hm1', Finset.sum_range_succ']
          have h0_des : gTerm 0 = 1 := by
            simp only [gTerm, dite_eq_left (show 0 + 1 < m + 1 by omega), hmin0]
            simp only [cyc, dite_eq_right (show ¬ ((0 + 1 : ℕ) = 0) by omega),
              dite_eq_left (show (0 + 1 : ℕ) < m by omega), Finset.min'_singleton]
            obtain ⟨_, hb2⟩ := hsing_bounds ⟨0 + 1 - 1, by omega⟩
            by_cases hlt : singVal ⟨0 + 1 - 1, by omega⟩ < p
            · rw [ite_eq_left hlt]
            · simp only [Fin.lt_def, p, elemPrev_def] at hlt
              generalize (singVal ⟨0 + 1 - 1, by omega⟩).val = v at hb2 hlt
              omega
          have hmid_des : ∑ r ∈ Finset.range (m - 2), gTerm (r + 1) = k - 2 := by
            have hsplit : m - 2 = (m - k) + (k - 2) := by omega
            rw [hsplit, Finset.sum_range_add]
            have hzero_mid : ∑ r ∈ Finset.range (m - k), gTerm (r + 1) = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              rw [Finset.mem_range] at hr
              dsimp [gTerm]; rw [dite_eq_left (show r + 1 + 1 < m + 1 by omega)]
              simp only [cyc, dite_eq_right (show ¬ (r + 1 + 1 = 0) by omega),
                dite_eq_left (show r + 1 + 1 < m by omega),
                dite_eq_right (show ¬ (r + 1 = 0) by omega),
                dite_eq_left (show r + 1 < m by omega), Finset.min'_singleton]
              by_cases hlt : singVal ⟨r + 1 + 1 - 1, by omega⟩ < singVal ⟨r + 1 - 1, by omega⟩
              · exfalso
                simp only [Fin.lt_def, singVal] at hlt
                by_cases hr_lt : r + 1 < m - k
                · have hc1 : r + 1 - 1 < m - k := by omega
                  have hc2 : r + 1 + 1 - 1 < m - k := by omega
                  rw [dite_eq_left hc1, dite_eq_left hc2] at hlt
                  dsimp only at hlt; omega
                · have hc1 : r + 1 - 1 < m - k := by omega
                  have hc2 : ¬ (r + 1 + 1 - 1 < m - k) := by omega
                  rw [dite_eq_left hc1, dite_eq_right hc2] at hlt
                  dsimp only at hlt; omega
              · rw [ite_eq_right hlt]
            have hone_mid : ∑ t ∈ Finset.range (k - 2), gTerm ((m - k) + t + 1) = k - 2 := by
              have hall : ∀ t ∈ Finset.range (k - 2), gTerm ((m - k) + t + 1) = 1 := fun t ht ↦ by
                rw [Finset.mem_range] at ht
                dsimp [gTerm]; rw [dite_eq_left (show (m - k) + t + 1 + 1 < m + 1 by omega)]
                simp only [cyc, dite_eq_right (show ¬ ((m - k) + t + 1 + 1 = 0) by omega),
                  dite_eq_left (show (m - k) + t + 1 + 1 < m by omega),
                  dite_eq_right (show ¬ ((m - k) + t + 1 = 0) by omega),
                  dite_eq_left (show (m - k) + t + 1 < m by omega), Finset.min'_singleton]
                by_cases hlt : singVal ⟨(m - k) + t + 1 + 1 - 1, by omega⟩ <
                    singVal ⟨(m - k) + t + 1 - 1, by omega⟩
                · rw [ite_eq_left hlt]
                · exfalso
                  simp only [Fin.lt_def, singVal] at hlt
                  have hc1 : ¬ ((m - k) + t + 1 - 1 < m - k) := by omega
                  have hc2 : ¬ ((m - k) + t + 1 + 1 - 1 < m - k) := by omega
                  rw [dite_eq_right hc1, dite_eq_right hc2] at hlt
                  dsimp only at hlt
                  omega
              rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range,
                smul_eq_mul, mul_one]
            rw [hzero_mid, hone_mid, zero_add]
          rw [h0_des, hmid_des]; omega
        rw [hfront_des, hlast_des]; omega
      have hwt_tot : x.totalWeight = 0 := by
        rw [totalWeight_mkCOWPOfOrderedCycles]; simp
      have hmem_type : x ∈ cowpOfTypeFinset n (m + 1) k := by
        rw [mem_cowpOfTypeFinset_iff]
        refine ⟨hcard, ?_⟩
        rw [hwt_tot, hdes, zero_add]
      simp only [panhandleS1_def, ite_eq_left (Or.inr (by omega : 0 < m)), Finset.mem_filter]
      refine ⟨hmem_type, fun C hcC ↦ ?_⟩
      have hwt0 : x.weight C = 0 := by dsimp [x]; simp
      rw [isProperlyPanhandleWeighted_def, hwt0, panhandleCycleCap_one]
      have hpos_C : 0 < #C := nonempty_of_mem_permCycles hcC |>.card_pos
      split_ifs with hboth
      · have h2_le : 2 ≤ #C := by
          rw [← Finset.card_pair (elemPrev_ne_elemLast hn)]
          exact Finset.card_le_card
            (Finset.insert_subset hboth.1 (Finset.singleton_subset_iff.mpr hboth.2))
        omega
      · exact hpos_C
    · dsimp [x]
      have hcp_cyc : C_pair ∈ permCycles σ := (mem_permCycles_iff σ).mpr ⟨p, hcyc_pair⟩
      exact (eq_permCycleOfElem_of_mem hcp_cyc (Finset.mem_insert_self _ _)).symm.trans
        (eq_permCycleOfElem_of_mem hcp_cyc
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

/-- Explicit unhit witness in `(S₁ ∪ S₂) \ (Im(f₁) ∪ Im(f₂))` for `2 ≤ m < n - 1` and
`1 ≤ k ≤ n - 2`: `elemPrev` and `elemLast` belong to the same cycle `C_m`, so it lies in `S₁`
and cannot lie in the image of either injection `f₁` or `f₂`. -/
lemma exists_unhit_panhandleS1 {k n m : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k) (hkn2 : k ≤ n - 2)
    (hm2 : 2 ≤ m) (hmn1 : m < n - 1) :
    ∃ x ∈ panhandleS1 k hn (fun _ ↦ 1) m,
      permCycleOfElem x.perm (elemPrev n hn) = permCycleOfElem x.perm (elemLast n hn) := by
  have hle_sub2 : m ≤ n - 2 := by
    have h1 : (m + 1) + 1 ≤ n := Nat.add_le_of_le_sub (by omega) hmn1
    omega
  rcases eq_or_lt_of_le hle_sub2 with hmeq | hmlt
  · exact exists_unhit_panhandleS1_eq_sub_two hn hk0 hkn2 hm2 hmeq
  · have hmn : m + 3 ≤ n := by
      have h1 : m + 1 ≤ n - 2 := hmlt
      have h2 : (m + 1) + 2 ≤ n := Nat.add_le_of_le_sub (by omega) h1
      omega
    exact exists_unhit_panhandleS1_of_lt hn hk0 hkn2 hm2 hmn

end Combinatorics

end Papers.arxiv_2303_04113
