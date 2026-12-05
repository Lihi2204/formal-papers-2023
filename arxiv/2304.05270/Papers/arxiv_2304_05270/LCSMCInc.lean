module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Maria Kosche, Tore Koß,
   Florin Manea, Stefan Siemer, "Longest Common Subsequence with Gap Constraints",
   arXiv:2304.05270, https://arxiv.org/abs/2304.05270. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Function
public import Papers.arxiv_2304_05270.Defs
public import Papers.arxiv_2304_05270.LCSMC
public import Papers.arxiv_2304_05270.LCSMCModel
public import Papers.arxiv_2304_05270.RAMUtil
public import Papers.arxiv_2304_05270.SegTree2D
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(N log² N)` Word-RAM Algorithm for `LCS-MC-INC` (Lemma 3 & Theorem 1)

Formalizes the `O(N log² N)` Word-RAM algorithm for `LCS-MC-INC` (Lemma 3, `lem:inc`,
`main.tex:343-365`) using the 2D segment tree of `SegTree2D.lean`, together with the combined
Theorem 1 (`main.tex:368-370`) covering both `LCS-MC` in `O(N k)` and `LCS-MC-INC` in
`O(N log² N)` time.

## Main definitions

* `incDP`: exact DP value `M[i, j]`, the greatest length `p` of a common `gc[1:p-1]`-subsequence
  ending at matching positions `(i, j)` (`0` when `v[i] ≠ w[j]`).
* `incSegState`: invariant specification of the 2D segment-tree logical matrix after processing
  all cells lexicographically before `(i, j)`.
* `lcsmcIncProgram`: fixed 26-register standard-basis Word-RAM program implementing Lemma 3.

## Main results

* `incDP_eq_max_one_incSegState`: forward-push DP recurrence under `IsIncreasingGC`.
* `sup_incDP_eq_lcsMCLength`: `max_{i < m, j < n} incDP I i j = lcsMCLength I.v I.w I.gc`.
* `computesInTime_lcsmcIncProgram`, `uniformComputableInTime_lcsMCInc`,
  `uniformComputableInTime_lcsMCInc_pos`: **Lemma 3 (`lem:inc`, `main.tex:343-345`)** in
  `O(m n (log m + 1) (log n + 1)) ⊆ O(N log² N)` Word-RAM instructions.
* `theorem_1_lcsmc_and_lcsmcInc`: **Theorem 1 (`main.tex:368-370`)**.
* `lcsmcInc_nonvacuity_witness`: non-degenerate execution witness with strictly increasing
  gap constraints.
-/

public section

namespace Papers.arxiv_2304_05270

open Cslib.WordRAM

/-! ## Pure Mathematical Forward DP for `LCS-MC-INC` -/

/-- The DP value `M[i, j]` (`main.tex:347`): the greatest length `p ≤ |v|` such that
`mcMat I p i j = 1` (i.e., there exists a common `gc[1:p-1]`-subsequence of `v[1:i]` and
`w[1:j]` ending at `(i, j)`), or `0` if none exists. -/
public def incDP (I : LCSMCInstance) (i j : ℕ) : ℕ :=
  ((Finset.range (I.v.length + 1)).filter fun p ↦ mcMat I p i j = 1).sup id

/-- `incDP I i j ≤ |v|`. -/
public theorem incDP_le_v (I : LCSMCInstance) (i j : ℕ) : incDP I i j ≤ I.v.length := by
  unfold incDP
  refine Finset.sup_le fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range, id_eq] at hp ⊢
  omega

/-- If `mcMat I p i j = 1` with `p ≤ |v|`, then `p ≤ incDP I i j`. -/
public theorem le_incDP_of_mcMat {I : LCSMCInstance} {p i j : ℕ}
    (hp : p ≤ I.v.length) (h : mcMat I p i j = 1) : p ≤ incDP I i j := by
  unfold incDP
  exact Finset.le_sup (f := id) (by simp [Finset.mem_filter, Finset.mem_range, hp, h])

/-- If `1 ≤ incDP I i j`, then `mcMat I (incDP I i j) i j = 1`. -/
public theorem mcMat_incDP_eq_one {I : LCSMCInstance} {i j : ℕ} (hpos : 1 ≤ incDP I i j) :
    mcMat I (incDP I i j) i j = 1 := by
  let S := (Finset.range (I.v.length + 1)).filter fun p ↦ mcMat I p i j = 1
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : incDP I i j = 0 := by simp [incDP, S, hemp]
    omega
  obtain ⟨p, hpS, hpmax⟩ := Finset.exists_mem_eq_sup S hne id
  have hpeq : incDP I i j = p := hpmax
  rw [hpeq]
  exact (Finset.mem_filter.mp hpS).2

/-- If `v[i] ≠ w[j]`, then `incDP I i j = 0`. -/
public theorem incDP_eq_zero_of_ne {I : LCSMCInstance} {i j : ℕ}
    (hi : i < I.v.length) (hj : j < I.w.length) (hne : I.v[i] ≠ I.w[j]) :
    incDP I i j = 0 := by
  by_contra hpos
  have h1 : 1 ≤ incDP I i j := by omega
  have hm := mcMat_incDP_eq_one h1
  have hle := incDP_le_v I i j
  cases hp : incDP I i j with
  | zero => omega
  | succ q =>
    cases q with
    | zero =>
      rw [hp, mcMat_one I hi hj] at hm
      simp [hne] at hm
    | succ r =>
      have hr : r < I.gc.length := by have := I.hgc_len; omega
      rw [hp, mcMat_succ_succ I hr hi hj] at hm
      simp [hne] at hm

/-- If `v[i] = w[j]`, then `1 ≤ incDP I i j`. -/
public theorem one_le_incDP_of_eq {I : LCSMCInstance} {i j : ℕ}
    (hi : i < I.v.length) (hj : j < I.w.length) (heq : I.v[i] = I.w[j]) :
    1 ≤ incDP I i j := by
  apply le_incDP_of_mcMat (by omega)
  rw [mcMat_one I hi hj, ite_eq_left heq]

/-- Helper: every order embedding `e : Fin p ↪o Fin m` satisfies `k ≤ (e ⟨k, hk⟩).1`. -/
private theorem le_orderEmbedding_val {p m : ℕ} (e : Fin p ↪o Fin m) :
    ∀ k (hk : k < p), k ≤ (e ⟨k, hk⟩).1 := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hlt : (e ⟨k, by omega⟩).1 < (e ⟨k + 1, hk⟩).1 :=
      e.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self k))
    omega

/-- Any common subsequence ending at `(i, j)` has length at most `i + 1`. -/
public theorem incDP_le_succ_left {I : LCSMCInstance} {i j : ℕ} :
    incDP I i j ≤ i + 1 := by
  by_cases hpos : 1 ≤ incDP I i j
  · have hm := mcMat_incDP_eq_one hpos
    have hle := incDP_le_v I i j
    obtain ⟨_, ev, _, _, _, _, hlastv, _⟩ := (mcMat_eq_one_iff I _ hpos hle i j).mp hm
    have hbound := le_orderEmbedding_val ev (incDP I i j - 1) (by omega)
    rw [hlastv] at hbound
    omega
  · omega

/-- Predicate capturing whether cell `(i', j')` pushes its extension `incDP I i' j' + 1` onto
target cell `(r, c)`. -/
@[expose] public def incPushesTo (I : LCSMCInstance) (i' j' r c : ℕ) : Prop :=
  ∃ (hi' : i' < I.v.length) (hj' : j' < I.w.length),
    I.v[i'] = I.w[j'] ∧
    ∃ (hp : incDP I i' j' - 1 < I.gc.length),
      let gc := I.gc[incDP I i' j' - 1]'hp
      i' + gc.lower + 1 ≤ r ∧ r < i' + gc.upper + 2 ∧
      j' + gc.lower + 1 ≤ c ∧ c < j' + gc.upper + 2

/-- Logical matrix value at `(r, c)` after processing the first `idx` cells in row-major order
(`0 ≤ idx ≤ m * n`): maximum of `incDP I i' j' + 1` over all `i' * n + j' < idx` pushing to
`(r, c)`. -/
public noncomputable def incSegSpec (I : LCSMCInstance) (idx r c : ℕ) : ℕ :=
  if r < I.v.length ∧ c < I.w.length then
    (@Finset.filter ℕ (fun t ↦ incPushesTo I (t / I.w.length) (t % I.w.length) r c)
      (Classical.decPred _) (Finset.range idx)).sup
      fun t ↦ incDP I (t / I.w.length) (t % I.w.length) + 1
  else 0

/-- At `idx = 0`, `incSegSpec I 0 r c = 0`. -/
public theorem incSegSpec_zero (I : LCSMCInstance) (r c : ℕ) : incSegSpec I 0 r c = 0 := by
  simp [incSegSpec]

/-- One row-major step of `incSegSpec`: processing cell `(i, j)` (at `idx = i * n + j`) updates
`incSegSpec` by the exact rectangle pushed from `(i, j)` when `v[i] = w[j]` and `incDP I i j < m`,
and leaves it unchanged otherwise. -/
public theorem incSegSpec_succ (I : LCSMCInstance) {i j r c : ℕ}
    (hi : i < I.v.length) (hj : j < I.w.length)
    (hr : r < I.v.length) (hc : c < I.w.length) :
    let m := I.v.length
    let n := I.w.length
    let p := incDP I i j
    incSegSpec I (i * n + j + 1) r c =
      if hmatch : I.v[i] = I.w[j] ∧ p < m then
        let cgc := I.gc[p - 1]'(by
          have := one_le_incDP_of_eq hi hj hmatch.1
          have := I.hgc_len; omega)
        let l₁ := min m (i + cgc.lower + 1)
        let r₁ := min m (i + cgc.upper + 2)
        let l₂ := min n (j + cgc.lower + 1)
        let r₂ := min n (j + cgc.upper + 2)
        if l₁ ≤ r ∧ r < r₁ ∧ l₂ ≤ c ∧ c < r₂ then
          max (incSegSpec I (i * n + j) r c) (p + 1)
        else incSegSpec I (i * n + j) r c
      else incSegSpec I (i * n + j) r c := by
  classical
  dsimp only
  have hn : 0 < I.w.length := by omega
  have hdiv : (i * I.w.length + j) / I.w.length = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj]; omega
  have hmod : (i * I.w.length + j) % I.w.length = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hpush_iff : incPushesTo I i j r c ↔
      ∃ (hmatch : I.v[i] = I.w[j] ∧ incDP I i j < I.v.length),
        let cgc := I.gc[incDP I i j - 1]'(by
          have := one_le_incDP_of_eq hi hj hmatch.1
          have := I.hgc_len; omega)
        min I.v.length (i + cgc.lower + 1) ≤ r ∧ r < min I.v.length (i + cgc.upper + 2) ∧
        min I.w.length (j + cgc.lower + 1) ≤ c ∧ c < min I.w.length (j + cgc.upper + 2) := by
    constructor
    · rintro ⟨_, _, heq, hp, h1, h2, h3, h4⟩
      have h1le := one_le_incDP_of_eq hi hj heq
      have hplt : incDP I i j < I.v.length := by have := I.hgc_len; omega
      exact ⟨⟨heq, hplt⟩, by omega, by omega, by omega, by omega⟩
    · rintro ⟨⟨heq, hplt⟩, h1, h2, h3, h4⟩
      have h1le := one_le_incDP_of_eq hi hj heq
      refine ⟨hi, hj, heq, by have := I.hgc_len; omega, by omega, by omega, by omega, by omega⟩
  simp only [incSegSpec, hr, hc, and_self, ↓reduceIte, Finset.range_add_one, Finset.filter_insert]
  by_cases hp : incPushesTo I ((i * I.w.length + j) / I.w.length)
      ((i * I.w.length + j) % I.w.length) r c
  · rw [ite_eq_left hp, Finset.sup_insert, hdiv, hmod]
    rw [hdiv, hmod, hpush_iff] at hp
    obtain ⟨hmatch, hbox⟩ := hp
    rw [dite_eq_left hmatch, ite_eq_left hbox, max_comm]
  · rw [ite_eq_right hp]
    rw [hdiv, hmod, hpush_iff] at hp
    by_cases hmatch : I.v[i] = I.w[j] ∧ incDP I i j < I.v.length
    · rw [dite_eq_left hmatch]
      have h1le := one_le_incDP_of_eq hi hj hmatch.1
      have hpgc : incDP I i j - 1 < I.gc.length := by have := I.hgc_len; omega
      have hnotbox : ¬(min I.v.length (i + (I.gc[incDP I i j - 1]'hpgc).lower + 1) ≤ r ∧
          r < min I.v.length (i + (I.gc[incDP I i j - 1]'hpgc).upper + 2) ∧
          min I.w.length (j + (I.gc[incDP I i j - 1]'hpgc).lower + 1) ≤ c ∧
          c < min I.w.length (j + (I.gc[incDP I i j - 1]'hpgc).upper + 2)) :=
        fun hb ↦ hp ⟨hmatch, hb⟩
      rw [ite_eq_right hnotbox]
    · rw [dite_eq_right hmatch]

/-- **Core DP Recurrence (`main.tex:347-353`)**: under `IsIncreasingGC I.gc`, at every matching
pair `(i, j)` (`I.v[i] = I.w[j]`), `max 1 (incSegSpec I (i * n + j) i j) = incDP I i j`. -/
public theorem max_one_incSegSpec_eq_incDP (I : LCSMCInstance) (hinc : IsIncreasingGC I.gc)
    {i j : ℕ} (hi : i < I.v.length) (hj : j < I.w.length) (heq : I.v[i] = I.w[j]) :
    max 1 (incSegSpec I (i * I.w.length + j) i j) = incDP I i j := by
  classical
  have hn : 0 < I.w.length := by omega
  apply le_antisymm
  · -- Direction `≤`: every pushed candidate is realized by a valid `mcMat` entry
    rw [max_le_iff]
    refine ⟨one_le_incDP_of_eq hi hj heq, ?_⟩
    simp only [incSegSpec, hi, hj, and_self, ↓reduceIte]
    refine Finset.sup_le fun t ht ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨_, hi', hj', heq', hp', h1, h2, h3, h4⟩ := ht
    set i' := t / I.w.length
    set j' := t % I.w.length
    set p' := incDP I i' j'
    set gc' := I.gc[p' - 1]'hp'
    have h1' : i' + gc'.lower + 1 ≤ i := h1
    have h2' : i < i' + gc'.upper + 2 := h2
    have h3' : j' + gc'.lower + 1 ≤ j := h3
    have h4' : j < j' + gc'.upper + 2 := h4
    have h1le : 1 ≤ p' := one_le_incDP_of_eq hi' hj' heq'
    have hm' : mcMat I p' i' j' = 1 := mcMat_incDP_eq_one h1le
    clear_value i' j'
    have hp'_eq : p' + 1 = (p' - 1) + 2 := by omega
    have hpm : p' + 1 ≤ I.v.length := by have := I.hgc_len; omega
    apply le_incDP_of_mcMat hpm
    rw [hp'_eq, mcMat_succ_succ I hp' hi hj]
    have hcond : I.v[i] = I.w[j] ∧ gc'.lower < i ∧ gc'.lower < j ∧
        0 < boxWinSum (mcMat I ((p' - 1) + 1)) (gc'.upper - gc'.lower + 1)
          (i - gc'.lower - 1) (j - gc'.lower - 1) := by
      refine ⟨heq, by omega, by omega, ?_⟩
      rw [boxWinSum_pos_iff]
      have hp1eq : p' - 1 + 1 = p' := by omega
      rw [hp1eq]
      have hvalid := I.hgc_valid gc' (List.getElem_mem hp')
      have hlu : gc'.lower ≤ gc'.upper := hvalid.1
      have hm'pos : 0 < mcMat I p' i' j' := by rw [hm']; exact Nat.one_pos
      exact ⟨i', j', by omega, by omega, by omega, by omega, hm'pos⟩
    rw [ite_eq_left hcond]
  · -- Direction `≥`: optimal extension at `(i, j)` is pushed by its predecessor `(i', j')`
    set p := incDP I i j
    have h1le : 1 ≤ p := one_le_incDP_of_eq hi hj heq
    by_cases hp1 : p = 1
    · rw [hp1]; exact le_max_left _ _
    · have hp2 : 2 ≤ p := by omega
      have hple : p ≤ I.v.length := incDP_le_v I i j
      have hm : mcMat I p i j = 1 := mcMat_incDP_eq_one h1le
      set r := p - 2
      have hpeq : p = r + 2 := by omega
      have hrgc : r < I.gc.length := by have := I.hgc_len; omega
      rw [hpeq, mcMat_succ_succ I hrgc hi hj] at hm
      split_ifs at hm with hcond
      · obtain ⟨_, hli, hlj, hbox⟩ := hcond
        rw [boxWinSum_pos_iff] at hbox
        obtain ⟨i', j', hi'le, hi'd, hj'le, hj'd, hm'pos⟩ := hbox
        have hvalid := I.hgc_valid _ (List.getElem_mem hrgc)
        have hlu : (I.gc[r]'hrgc).lower ≤ (I.gc[r]'hrgc).upper := hvalid.1
        have hi'lt : i' < i := by omega
        have hj'lt : j' < j := by omega
        have hi'm : i' < I.v.length := by omega
        have hj'n : j' < I.w.length := by omega
        have hm'1 : mcMat I (r + 1) i' j' = 1 := by
          have := mcMat_le_one I (r + 1) i' j'; omega
        have hr1_le_p' : r + 1 ≤ incDP I i' j' := le_incDP_of_mcMat (by omega) hm'1
        have heq' : I.v[i'] = I.w[j'] := by
          by_contra hne'
          have h0 := incDP_eq_zero_of_ne hi'm hj'n hne'
          omega
        have hp'lt : incDP I i' j' < I.v.length := by
          have hbound := incDP_le_succ_left (I := I) (i := i') (j := j')
          omega
        have hp'gc : incDP I i' j' - 1 < I.gc.length := by have := I.hgc_len; omega
        have hsub : (I.gc[r]'hrgc).Subset (I.gc[incDP I i' j' - 1]'hp'gc) :=
          hinc.subset_of_le (by omega) hp'gc
        have hgap_i : (I.gc[incDP I i' j' - 1]'hp'gc).Contains (i - i' - 1) :=
          GapConstraint.contains_of_subset hsub ⟨by omega, by omega⟩
        have hgap_j : (I.gc[incDP I i' j' - 1]'hp'gc).Contains (j - j' - 1) :=
          GapConstraint.contains_of_subset hsub ⟨by omega, by omega⟩
        let t := i' * I.w.length + j'
        have ht_lt : t < i * I.w.length + j := by
          dsimp only [t]
          have h1 : (i' + 1) * I.w.length ≤ i * I.w.length := Nat.mul_le_mul_right _ hi'lt
          nlinarith
        have ht_div : t / I.w.length = i' := by
          dsimp only [t]
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj'n]; omega
        have ht_mod : t % I.w.length = j' := by
          dsimp only [t]
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj'n]
        have ht_mem : t ∈ (Finset.range (i * I.w.length + j)).filter
            fun u ↦ incPushesTo I (u / I.w.length) (u % I.w.length) i j := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨ht_lt, ?_⟩
          rw [ht_div, ht_mod]
          exact ⟨hi'm, hj'n, heq', hp'gc, by have := hgap_i.1; omega, by have := hgap_i.2; omega,
            by have := hgap_j.1; omega, by have := hgap_j.2; omega⟩
        have hle_sup : incDP I i' j' + 1 ≤ incSegSpec I (i * I.w.length + j) i j := by
          simp only [incSegSpec, hi, hj, and_self, ↓reduceIte]
          have := Finset.le_sup (f := fun u ↦ incDP I (u / I.w.length) (u % I.w.length) + 1) ht_mem
          simpa only [ht_div, ht_mod] using this
        have : p ≤ incDP I i' j' + 1 := by omega
        exact this.trans (hle_sup.trans (le_max_right _ _))

/-- Running maximum of `incDP` over the first `idx` cells in row-major order. -/
public def incMaxPrefix (I : LCSMCInstance) (idx : ℕ) : ℕ :=
  (Finset.range idx).sup fun t ↦ incDP I (t / I.w.length) (t % I.w.length)

/-- `incMaxPrefix I 0 = 0`. -/
public theorem incMaxPrefix_zero (I : LCSMCInstance) : incMaxPrefix I 0 = 0 := by
  simp [incMaxPrefix]

/-- One step of `incMaxPrefix` at `(i, j)`. -/
public theorem incMaxPrefix_succ (I : LCSMCInstance) {i j : ℕ} (hj : j < I.w.length) :
    incMaxPrefix I (i * I.w.length + j + 1) = max (incMaxPrefix I (i * I.w.length + j))
      (incDP I i j) := by
  have hn : 0 < I.w.length := by omega
  have hdiv : (i * I.w.length + j) / I.w.length = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj]; omega
  have hmod : (i * I.w.length + j) % I.w.length = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [incMaxPrefix, Finset.range_add_one, Finset.sup_insert, hdiv, hmod, max_comm]

/-- The maximum of `incDP` over all `m * n` cells equals `lcsMCLength I.v I.w I.gc`. -/
public theorem incMaxPrefix_full_eq_lcsMCLength (I : LCSMCInstance) :
    incMaxPrefix I (I.v.length * I.w.length) = lcsMCLength I.v I.w I.gc := by
  apply le_antisymm
  · unfold incMaxPrefix
    refine Finset.sup_le fun t _ ↦ ?_
    set p := incDP I (t / I.w.length) (t % I.w.length)
    by_cases hp : 1 ≤ p
    · have hm := mcMat_incDP_eq_one hp
      have hple := incDP_le_v I (t / I.w.length) (t % I.w.length)
      obtain ⟨_, ev, ew, _, _, _, hlastv, hlastw⟩ := (mcMat_eq_one_iff I p hp hple _ _).mp hm
      have hi : t / I.w.length < I.v.length := hlastv ▸ (ev ⟨p - 1, by omega⟩).2
      have hj : t % I.w.length < I.w.length := hlastw ▸ (ew ⟨p - 1, by omega⟩).2
      have hex : HasCommonGCSubseqOfLen I.v I.w I.gc p :=
        (exists_mcMat_eq_one_iff I hp hple).mp ⟨_, hi, _, hj, hm⟩
      exact (isGreatest_lcsMCLength I.v I.w I.gc).2 hex
    · omega
  · set k := lcsMCLength I.v I.w I.gc
    by_cases hk : 1 ≤ k
    · have hkle : k ≤ I.v.length := lcsMCLength_le_left I.v I.w I.gc
      have hG := (isGreatest_lcsMCLength I.v I.w I.gc).1
      obtain ⟨i, hi, j, hj, hm⟩ := (exists_mcMat_eq_one_iff I hk hkle).mpr hG
      have hn : 0 < I.w.length := by omega
      have ht_lt : i * I.w.length + j < I.v.length * I.w.length := by
        have h1 : (i + 1) * I.w.length ≤ I.v.length * I.w.length := Nat.mul_le_mul_right _ hi
        nlinarith
      have hdiv : (i * I.w.length + j) / I.w.length = i := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj]; omega
      have hmod : (i * I.w.length + j) % I.w.length = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have h1 : k ≤ incDP I i j := le_incDP_of_mcMat hkle hm
      have h2 : incDP I i j ≤ incMaxPrefix I (I.v.length * I.w.length) := by
        unfold incMaxPrefix
        have := Finset.le_sup
          (f := fun t ↦ incDP I (t / I.w.length) (t % I.w.length))
          (Finset.mem_range.mpr ht_lt)
        simpa only [hdiv, hmod] using this
      exact h1.trans h2
    · omega

/-! ## Word-RAM Implementation of Lemma 3 (`lcsmcIncProgram`) -/

/-- Base address of the `(2 * m) × (2 * n)` 2D segment tree table: `3 + 3 * m + n`, strictly
disjoint from the encoded `LCS-MC` input (`encode.length ≤ 2 + 3 * m + n`). -/
@[expose] public def incSegBase (m n : ℕ) : ℕ := 3 + 3 * m + n

/-- Caller environment invariant for `lcsmcIncProgram`, extending `Seg2DEnv`. -/
private structure IncEnv (I : LCSMCInstance) (st : Data 26) : Prop where
  seg : Seg2DEnv (incSegBase I.v.length I.w.length) I.v.length I.w.length st
  hv : st.regs stVBase = 3
  hw : st.regs stWBase = 3 + I.v.length
  hgc : st.regs stGCBase = 3 + I.v.length + I.w.length
  hmod : Modifies (Block.mk (incSegBase I.v.length I.w.length)
      ((2 * I.v.length) * (2 * I.w.length))).footprint (Data.init I.encode : Data 26).mem st.mem

private theorem IncEnv.mem_v {I : LCSMCInstance} {st : Data 26} (h : IncEnv I st)
    {i : ℕ} (hi : i < I.v.length) : st.mem (3 + i) = I.v[i] := by
  have hnot : (3 + i) ∉ (Block.mk (incSegBase I.v.length I.w.length)
      ((2 * I.v.length) * (2 * I.w.length))).footprint := by
    simp [Block.footprint, incSegBase]; omega
  rw [h.hmod _ hnot]
  exact I.init_mem_v hi

private theorem IncEnv.mem_w {I : LCSMCInstance} {st : Data 26} (h : IncEnv I st)
    {j : ℕ} (hj : j < I.w.length) : st.mem (3 + I.v.length + j) = I.w[j] := by
  have hnot : (3 + I.v.length + j) ∉ (Block.mk (incSegBase I.v.length I.w.length)
      ((2 * I.v.length) * (2 * I.w.length))).footprint := by
    simp [Block.footprint, incSegBase]; omega
  rw [h.hmod _ hnot]
  exact I.init_mem_w hj

private theorem IncEnv.mem_gc_lower {I : LCSMCInstance} {st : Data 26} (h : IncEnv I st)
    {r : ℕ} (hr : r < I.gc.length) : st.mem (3 + I.v.length + I.w.length + 2 * r) =
      I.gc[r].lower := by
  have hnot : (3 + I.v.length + I.w.length + 2 * r) ∉ (Block.mk (incSegBase I.v.length I.w.length)
      ((2 * I.v.length) * (2 * I.w.length))).footprint := by
    simp [Block.footprint, incSegBase]; have := I.hgc_len; omega
  rw [h.hmod _ hnot]
  exact I.init_mem_gc_lower hr

private theorem IncEnv.mem_gc_upper {I : LCSMCInstance} {st : Data 26} (h : IncEnv I st)
    {r : ℕ} (hr : r < I.gc.length) :
    st.mem (3 + I.v.length + I.w.length + 2 * r + 1) = I.gc[r].upper := by
  have hnot : (3 + I.v.length + I.w.length + 2 * r + 1) ∉
      (Block.mk (incSegBase I.v.length I.w.length)
      ((2 * I.v.length) * (2 * I.w.length))).footprint := by
    simp [Block.footprint, incSegBase]; have := I.hgc_len; omega
  rw [h.hmod _ hnot]
  exact I.init_mem_gc_upper hr

private theorem IncEnv.of_mem_eq {I : LCSMCInstance} {x y : Data 26}
    (hx : IncEnv I x) (hmem : y.mem = x.mem)
    (hseg : Seg2DEnv (incSegBase I.v.length I.w.length) I.v.length I.w.length y)
    (hv : y.regs stVBase = 3) (hw : y.regs stWBase = 3 + I.v.length)
    (hgc : y.regs stGCBase = 3 + I.v.length + I.w.length) : IncEnv I y :=
  ⟨hseg, hv, hw, hgc, by rw [hmem]; exact hx.hmod⟩

private theorem segFit_of_fitsWidth {I : LCSMCInstance} {w : ℕ} (hw : I.FitsWidth w) :
    Fits w (incSegBase I.v.length I.w.length + 4 * I.v.length * I.w.length +
      2 * I.v.length + 2 * I.w.length + 8) := by
  have hmn := I.hmn
  have h48 : 4 * I.v.length * I.w.length ≤ 8 * I.v.length * I.w.length := by nlinarith
  exact hw.1.of_le (by unfold incSegBase; omega)

/-- Subroutine pushing the rectangle update for `p = stRes < m` at `(stI, stJ)`. -/
private def incPushCode : Code .standard 26 :=
  .seq (ram[
      stS0 ← stRes - stOne;
      stS0 ← stS0 * stTwo;
      stS0 ← stGCBase + stS0;
      stS1 ← *stS0;
      stS0 ← stS0 + stOne;
      stS2 ← *stS0;
      stL1 ← stI + stS1;
      stL1 ← stL1 + stOne;
      stR1 ← stI + stS2;
      stR1 ← stR1 + stTwo;
      stL2 ← stJ + stS1;
      stL2 ← stL2 + stOne;
      stR2 ← stJ + stS2;
      stR2 ← stR2 + stTwo;
      stVal ← stRes + stOne ])
    (.seq (.branch (.lt stM stL1) (ram[ stL1 ← stM ]) (ram[ stS0 ← stZero ]))
      (.seq (.branch (.lt stM stR1) (ram[ stR1 ← stM ]) (ram[ stS0 ← stZero ]))
        (.seq (.branch (.lt stN stL2) (ram[ stL2 ← stN ]) (ram[ stS0 ← stZero ]))
          (.seq (.branch (.lt stN stR2) (ram[ stR2 ← stN ]) (ram[ stS0 ← stZero ]))
            seg2DUpdateCode))))

/-- Inner cell body executed at `(stI, stJ)`. -/
private def incCellBody : Code .standard 26 :=
  .seq (ram[
      stS0 ← stVBase + stI;
      stS0 ← *stS0;
      stS1 ← stWBase + stJ;
      stS1 ← *stS1 ])
    (.branch (.eq stS0 stS1)
      (.seq (ram[ stL1 ← stI; stL2 ← stJ ])
        (.seq seg2DQueryCode
          (.seq (.branch (.lt stRes stOne) (ram[ stRes ← stOne ]) (ram[ stS0 ← stZero ]))
            (.seq (.branch (.lt stAns stRes) (ram[ stAns ← stRes ]) (ram[ stS0 ← stZero ]))
              (.branch (.lt stRes stM) incPushCode (ram[ stS0 ← stZero ]))))))
      (ram[ stS0 ← stZero ]))

/-- Inner column loop body: process `(stI, stJ)` then increment `stJ`. -/
private def incInnerLoopBody : Code .standard 26 :=
  .seq incCellBody (ram[ stJ ← stJ + stOne ])

/-- Outer row loop body: reset `stJ ← 0`, scan `0..n`, then increment `stI`. -/
private def incOuterLoopBody : Code .standard 26 :=
  .seq (ram[ stJ ← #0 ])
    (.seq (.loop (.lt stJ stN) incInnerLoopBody)
      (ram[ stI ← stI + stOne ]))

/-- Setup code initializing registers for `lcsmcIncProgram`. -/
private def incSetup : Code .standard 26 :=
  ram[
    stZero ← #0;
    stOne ← #1;
    stTwo ← #2;
    stM ← *stOne;
    stN ← *stTwo;
    stTwoN ← stN + stN;
    stVBase ← #3;
    stWBase ← stVBase + stM;
    stGCBase ← stWBase + stN;
    stBase ← stM + stM;
    stBase ← stGCBase + stBase;
    stAns ← #0;
    stI ← #0
  ]

private def lcsmcIncCode : Code .standard 26 :=
  .seq incSetup (.loop (.lt stI stM) incOuterLoopBody)

/-- Fixed standard-basis Word-RAM program implementing the `O(N log² N)` algorithm for
`LCS-MC-INC` (Lemma 3, `lem:inc`, `main.tex:343-365`). -/
public def lcsmcIncProgram : Program .standard 26 :=
  lcsmcIncCode.program stAns

/-- Helper: clamping a register `r` to `≤ boundReg` via a single branch. -/
private theorem exec_clamp {w : ℕ} {r b : Fin 26} {x : Data 26}
    (hr : r ≠ stS0) (_hb : b ≠ stS0) (hzero : x.regs stZero = 0)
    (hFit : Fits w (max (x.regs r) (x.regs b))) :
    ∃ y, ExecWithin (B := .standard) w
        (.branch (.lt b r) (ram[ r ← b ]) (ram[ stS0 ← stZero ])) x y 3 ∧
      y.mem = x.mem ∧
      y.regs r = min (x.regs b) (x.regs r) ∧
      (∀ q : Fin 26, q ≠ r → q ≠ stS0 → y.regs q = x.regs q) := by
  by_cases hlt : x.regs b < x.regs r
  · have hc : (Cond.lt b r).Holds x := by rw [Cond.holds_lt]; exact hlt
    have hst : ExecWithin (B := .standard) w (ram[ r ← b ]) x (x.set r (x.regs b)) 1 := by
      have hFb : Fits w (x.regs b) := hFit.of_le (le_max_right _ _)
      wram_exec
    refine ⟨x.set r (x.regs b), (ExecWithin.branch_pos hc hst).mono (by omega), rfl,
      by simp [min_eq_left (Nat.le_of_lt hlt)], fun q hqr _ ↦ by simp [hqr]⟩
  · have hc : ¬(Cond.lt b r).Holds x := by rw [Cond.holds_lt]; exact hlt
    have hst : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) x (x.set stS0 0) 1 := by
      wram_exec [hzero]
    refine ⟨x.set stS0 0, (ExecWithin.branch_neg hc hst).mono (by omega), rfl,
      by simp [hr, min_eq_right (Nat.le_of_not_lt hlt)], fun q _ hq0 ↦ by simp [hq0]⟩

/-- Execution certificate for `incPushCode` when `1 ≤ p < m`. -/
private theorem exec_incPush {I : LCSMCInstance} {w i j p : ℕ} {T : ℕ → ℕ → ℕ} {x : Data 26}
    (hw : I.FitsWidth w) (hi : i < I.v.length) (hj : j < I.w.length)
    (hp1 : 1 ≤ p) (hpm : p < I.v.length)
    (hEnv : IncEnv I x) (hI : x.regs stI = i) (hJ : x.regs stJ = j)
    (hRes : x.regs stRes = p) (hMat : MatAt (incSegBase I.v.length I.w.length)
      (2 * I.v.length) (2 * I.w.length) T x.mem) :
    let m := I.v.length
    let n := I.w.length
    let cgc := I.gc[p - 1]'(by have := I.hgc_len; omega)
    ∃ y, ExecWithin w incPushCode x y
        ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 48 + 26) + 33) ∧
      MatAt (incSegBase m n) (2 * m) (2 * n)
        (segUpdateTable T m n
          (min m (i + cgc.lower + 1)) (min m (i + cgc.upper + 2))
          (min n (j + cgc.lower + 1)) (min n (j + cgc.upper + 2)) (p + 1)) y.mem ∧
      IncEnv I y ∧ y.regs stI = i ∧ y.regs stJ = j ∧ y.regs stAns = x.regs stAns := by
  set m := I.v.length
  set n := I.w.length
  have hm : 1 ≤ m := by omega
  have hn : 1 ≤ n := by omega
  have hpgc : p - 1 < I.gc.length := by have := I.hgc_len; omega
  set cgc := I.gc[p - 1]'hpgc
  have hvalid := I.hgc_valid cgc (List.getElem_mem hpgc)
  have hlu : cgc.lower ≤ cgc.upper := hvalid.1
  have hun : cgc.upper ≤ n := hvalid.2
  have hFitBig : Fits w (8 * m * n + 4 * m + 4 * n + 32) := hw.1
  have hSegFit := segFit_of_fitsWidth hw
  have hmlo := hEnv.mem_gc_lower hpgc
  have hmhi := hEnv.mem_gc_upper hpgc
  have hmlo' : x.mem (3 + I.v.length + I.w.length + (p - 1) * 2) = cgc.lower := by
    have hmul2 : (p - 1) * 2 = 2 * (p - 1) := by omega
    rw [hmul2]; exact hmlo
  have hmhi' : x.mem (3 + I.v.length + I.w.length + (p - 1) * 2 + 1) = cgc.upper := by
    have hmul2 : (p - 1) * 2 = 2 * (p - 1) := by omega
    rw [hmul2]; exact hmhi
  have hpre : ExecWithin w (ram[
      stS0 ← stRes - stOne; stS0 ← stS0 * stTwo; stS0 ← stGCBase + stS0;
      stS1 ← *stS0; stS0 ← stS0 + stOne; stS2 ← *stS0;
      stL1 ← stI + stS1; stL1 ← stL1 + stOne;
      stR1 ← stI + stS2; stR1 ← stR1 + stTwo;
      stL2 ← stJ + stS1; stL2 ← stL2 + stOne;
      stR2 ← stJ + stS2; stR2 ← stR2 + stTwo;
      stVal ← stRes + stOne ]) x
      (((((((((((((((x.set stS0 (p - 1)).set stS0 ((p - 1) * 2)).set
        stS0 (3 + m + n + (p - 1) * 2)).set stS1 cgc.lower).set
        stS0 (3 + m + n + (p - 1) * 2 + 1)).set stS2 cgc.upper).set
        stL1 (i + cgc.lower)).set stL1 (i + cgc.lower + 1)).set
        stR1 (i + cgc.upper)).set stR1 (i + cgc.upper + 2)).set
        stL2 (j + cgc.lower)).set stL2 (j + cgc.lower + 1)).set
        stR2 (j + cgc.upper)).set stR2 (j + cgc.upper + 2)).set stVal (p + 1)) 15 := by
    wram_exec [hRes, hEnv.seg.hone, hEnv.seg.htwo, hEnv.hgc, hmlo', hmhi', hI, hJ]
  let s0 := ((((((((((((((x.set stS0 (p - 1)).set stS0 ((p - 1) * 2)).set
    stS0 (3 + m + n + (p - 1) * 2)).set stS1 cgc.lower).set
    stS0 (3 + m + n + (p - 1) * 2 + 1)).set stS2 cgc.upper).set
    stL1 (i + cgc.lower)).set stL1 (i + cgc.lower + 1)).set
    stR1 (i + cgc.upper)).set stR1 (i + cgc.upper + 2)).set
    stL2 (j + cgc.lower)).set stL2 (j + cgc.lower + 1)).set
    stR2 (j + cgc.upper)).set stR2 (j + cgc.upper + 2)).set stVal (p + 1)
  obtain ⟨s1, hs1, hs1mem, hs1L1, hs1regs⟩ := exec_clamp (r := stL1) (b := stM) (x := s0)
    (by decide) (by decide) hEnv.seg.hzero (hFitBig.of_le (by
      have hm_eq : s0.regs stM = m := hEnv.seg.hm
      have hl_eq : s0.regs stL1 = i + cgc.lower + 1 := rfl
      rw [hm_eq, hl_eq]; omega))
  obtain ⟨s2, hs2, hs2mem, hs2R1, hs2regs⟩ := exec_clamp (r := stR1) (b := stM) (x := s1)
    (by decide) (by decide) (by rw [hs1regs _ (by decide) (by decide)]; exact hEnv.seg.hzero)
    (hFitBig.of_le (by
      rw [hs1regs _ (by decide) (by decide), hs1regs _ (by decide) (by decide)]
      have hm_eq : s0.regs stM = m := hEnv.seg.hm
      have hr_eq : s0.regs stR1 = i + cgc.upper + 2 := rfl
      rw [hm_eq, hr_eq]; omega))
  obtain ⟨s3, hs3, hs3mem, hs3L2, hs3regs⟩ := exec_clamp (r := stL2) (b := stN) (x := s2)
    (by decide) (by decide)
    (by rw [hs2regs _ (by decide) (by decide),
      hs1regs _ (by decide) (by decide)]; exact hEnv.seg.hzero)
    (hFitBig.of_le (by
      rw [hs2regs _ (by decide) (by decide), hs1regs _ (by decide) (by decide),
          hs2regs _ (by decide) (by decide), hs1regs _ (by decide) (by decide)]
      have hn_eq : s0.regs stN = n := hEnv.seg.hn
      have hl_eq : s0.regs stL2 = j + cgc.lower + 1 := rfl
      rw [hn_eq, hl_eq]; omega))
  obtain ⟨s4, hs4, hs4mem, hs4R2, hs4regs⟩ := exec_clamp (r := stR2) (b := stN) (x := s3)
    (by decide) (by decide)
    (by rw [hs3regs _ (by decide) (by decide), hs2regs _ (by decide) (by decide),
            hs1regs _ (by decide) (by decide)]; exact hEnv.seg.hzero)
    (hFitBig.of_le (by
      rw [hs3regs _ (by decide) (by decide), hs2regs _ (by decide) (by decide),
          hs1regs _ (by decide) (by decide), hs3regs _ (by decide) (by decide),
          hs2regs _ (by decide) (by decide), hs1regs _ (by decide) (by decide)]
      have hn_eq : s0.regs stN = n := hEnv.seg.hn
      have hr_eq : s0.regs stR2 = j + cgc.upper + 2 := rfl
      rw [hn_eq, hr_eq]; omega))
  have hclamps := hpre.seq (hs1.seq (hs2.seq (hs3.seq hs4)))
  obtain ⟨_, -, hce⟩ := id hclamps
  have hs4mem_eq : s4.mem = x.mem := by rw [hs4mem, hs3mem, hs2mem, hs1mem]; rfl
  have hs4Seg : Seg2DEnv (incSegBase m n) m n s4 :=
    ⟨(hce.regs_eq (by decide)).trans hEnv.seg.hm,
     (hce.regs_eq (by decide)).trans hEnv.seg.hn,
     (hce.regs_eq (by decide)).trans hEnv.seg.htwoN,
     (hce.regs_eq (by decide)).trans hEnv.seg.hbase,
     (hce.regs_eq (by decide)).trans hEnv.seg.hone,
     (hce.regs_eq (by decide)).trans hEnv.seg.htwo,
     (hce.regs_eq (by decide)).trans hEnv.seg.hzero⟩
  have hL1eq : s4.regs stL1 = min m (i + cgc.lower + 1) := by
    rw [hs4regs _ (by decide) (by decide), hs3regs _ (by decide) (by decide),
        hs2regs _ (by decide) (by decide), hs1L1]
    change min (x.regs stM) (i + cgc.lower + 1) = _
    rw [hEnv.seg.hm]
  have hR1eq : s4.regs stR1 = min m (i + cgc.upper + 2) := by
    rw [hs4regs _ (by decide) (by decide), hs3regs _ (by decide) (by decide), hs2R1,
        hs1regs _ (by decide) (by decide), hs1regs _ (by decide) (by decide)]
    change min (x.regs stM) (i + cgc.upper + 2) = _
    rw [hEnv.seg.hm]
  have hL2eq : s4.regs stL2 = min n (j + cgc.lower + 1) := by
    rw [hs4regs _ (by decide) (by decide), hs3L2,
        hs2regs _ (by decide) (by decide), hs1regs _ (by decide) (by decide),
        hs2regs _ (by decide) (by decide), hs1regs _ (by decide) (by decide)]
    change min (x.regs stN) (j + cgc.lower + 1) = _
    rw [hEnv.seg.hn]
  have hR2eq : s4.regs stR2 = min n (j + cgc.upper + 2) := by
    rw [hs4R2, hs3regs _ (by decide) (by decide), hs2regs _ (by decide) (by decide),
        hs1regs _ (by decide) (by decide), hs3regs _ (by decide) (by decide),
        hs2regs _ (by decide) (by decide), hs1regs _ (by decide) (by decide)]
    change min (x.regs stN) (j + cgc.upper + 2) = _
    rw [hEnv.seg.hn]
  have hValeq : s4.regs stVal = p + 1 := by
    rw [hs4regs _ (by decide) (by decide), hs3regs _ (by decide) (by decide),
        hs2regs _ (by decide) (by decide), hs1regs _ (by decide) (by decide)]
    rfl
  obtain ⟨y, hy, hyMat, hyMod, hySeg, hyRegs⟩ := exec_seg2DUpdate hm hn
    (by omega : min m (i + cgc.lower + 1) ≤ min m (i + cgc.upper + 2))
    (Nat.min_le_left _ _)
    (by omega : min n (j + cgc.lower + 1) ≤ min n (j + cgc.upper + 2))
    (Nat.min_le_left _ _)
    hs4Seg hL1eq hR1eq hL2eq hR2eq hValeq (hs4mem_eq ▸ hMat) hSegFit
  have hall : ExecWithin w incPushCode x y
      ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 48 + 26) + 33) :=
    (hpre.seq (hs1.seq (hs2.seq (hs3.seq (hs4.seq hy))))).mono (by omega)
  have hyEnv : IncEnv I y :=
    ⟨hySeg,
     (hyRegs _ (by decide)).trans ((hce.regs_eq (by decide)).trans hEnv.hv),
     (hyRegs _ (by decide)).trans ((hce.regs_eq (by decide)).trans hEnv.hw),
     (hyRegs _ (by decide)).trans ((hce.regs_eq (by decide)).trans hEnv.hgc),
     modifies_trans hEnv.hmod (hs4mem_eq ▸ hyMod)⟩
  exact ⟨y, hall, hyMat, hyEnv,
    (hyRegs _ (by decide)).trans ((hce.regs_eq (by decide)).trans hI),
    (hyRegs _ (by decide)).trans ((hce.regs_eq (by decide)).trans hJ),
    (hyRegs _ (by decide)).trans (hce.regs_eq (by decide))⟩

/-- Execution certificate for `incCellBody` at cell `(i, j)`. -/
private theorem exec_incCellBody {I : LCSMCInstance} (hinc : IsIncreasingGC I.gc)
    {w i j : ℕ} {T : ℕ → ℕ → ℕ} {x : Data 26}
    (hw : I.FitsWidth w) (hi : i < I.v.length) (hj : j < I.w.length)
    (hEnv : IncEnv I x) (hI : x.regs stI = i) (hJ : x.regs stJ = j)
    (hAns : x.regs stAns = incMaxPrefix I (i * I.w.length + j))
    (hMat : MatAt (incSegBase I.v.length I.w.length)
      (2 * I.v.length) (2 * I.w.length) T x.mem)
    (hSpec : ∀ r < I.v.length, ∀ c < I.w.length,
      segQueryVal T I.v.length I.w.length r c = incSegSpec I (i * I.w.length + j) r c) :
    let m := I.v.length
    let n := I.w.length
    ∃ y T', ExecWithin w incCellBody x y
        ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 58 + 36) + 55) ∧
      MatAt (incSegBase m n) (2 * m) (2 * n) T' y.mem ∧
      (∀ r < m, ∀ c < n, segQueryVal T' m n r c = incSegSpec I (i * n + j + 1) r c) ∧
      IncEnv I y ∧ y.regs stI = i ∧ y.regs stJ = j ∧
      y.regs stAns = incMaxPrefix I (i * n + j + 1) := by
  set m := I.v.length
  set n := I.w.length
  have hm : 1 ≤ m := by omega
  have hn : 1 ≤ n := by omega
  have hFitBig : Fits w (8 * m * n + 4 * m + 4 * n + 32) := hw.1
  have hSegFit := segFit_of_fitsWidth hw
  have hvi := hEnv.mem_v hi
  have hwj := hEnv.mem_w hj
  have hfv : Fits w I.v[i] := hw.2.1 _ (List.getElem_mem hi)
  have hfw : Fits w I.w[j] := hw.2.2 _ (List.getElem_mem hj)
  have hload : ExecWithin w (ram[
      stS0 ← stVBase + stI; stS0 ← *stS0;
      stS1 ← stWBase + stJ; stS1 ← *stS1 ]) x
      ((((x.set stS0 (3 + i)).set stS0 I.v[i]).set stS1 (3 + m + j)).set stS1 I.w[j]) 4 := by
    wram_exec [hEnv.hv, hI, hvi, hEnv.hw, hJ, hwj]
  let s0 := (((x.set stS0 (3 + i)).set stS0 I.v[i]).set stS1 (3 + m + j)).set stS1 I.w[j]
  have hs0Env : IncEnv I s0 :=
    hEnv.of_mem_eq rfl
      ⟨hEnv.seg.hm, hEnv.seg.hn, hEnv.seg.htwoN, hEnv.seg.hbase,
       hEnv.seg.hone, hEnv.seg.htwo, hEnv.seg.hzero⟩
      hEnv.hv hEnv.hw hEnv.hgc
  by_cases heq : I.v[i] = I.w[j]
  · have hcMatch : (Cond.eq stS0 stS1).Holds s0 := by rw [Cond.holds_eq]; exact heq
    have hset : ExecWithin (B := .standard) w (ram[ stL1 ← stI; stL2 ← stJ ]) s0
        ((s0.set stL1 i).set stL2 j) 2 := by
      wram_exec [show s0.regs stI = i from hI, show s0.regs stJ = j from hJ]
    let s1 := (s0.set stL1 i).set stL2 j
    have hs1Seg : Seg2DEnv (incSegBase m n) m n s1 :=
      ⟨hEnv.seg.hm, hEnv.seg.hn, hEnv.seg.htwoN, hEnv.seg.hbase,
       hEnv.seg.hone, hEnv.seg.htwo, hEnv.seg.hzero⟩
    obtain ⟨s2, hs2, hs2mem, hs2Res, hs2Seg, hs2Regs⟩ :=
      exec_seg2DQuery hm hn hi hj hs1Seg rfl rfl hMat hSegFit
    have hq_val : s2.regs stRes = incSegSpec I (i * n + j) i j := by
      rw [hs2Res, hSpec i hi j hj]
    have hdp_eq : max 1 (s2.regs stRes) = incDP I i j := by
      rw [hq_val]; exact max_one_incSegSpec_eq_incDP I hinc hi hj heq
    -- Branch 1: `stRes ← max 1 stRes`
    have hmax1 : ∃ s3, ExecWithin (B := .standard) w
        (.branch (.lt stRes stOne) (ram[ stRes ← stOne ]) (ram[ stS0 ← stZero ])) s2 s3 3 ∧
        s3.mem = s2.mem ∧ s3.regs stRes = incDP I i j ∧
        (∀ q : Fin 26, q ≠ stRes → q ≠ stS0 → s3.regs q = s2.regs q) := by
      by_cases hlt1 : s2.regs stRes < 1
      · have hc1 : (Cond.lt stRes stOne).Holds s2 := by
          rw [Cond.holds_lt, hs2Seg.hone]; exact hlt1
        have hst : ExecWithin (B := .standard) w (ram[ stRes ← stOne ]) s2
            (s2.set stRes 1) 1 := by wram_exec [hs2Seg.hone]
        refine ⟨s2.set stRes 1, (ExecWithin.branch_pos hc1 hst).mono (by omega), rfl,
          by change 1 = incDP I i j; omega, fun q hq1 _ ↦ by simp [hq1]⟩
      · have hc1 : ¬(Cond.lt stRes stOne).Holds s2 := by
          rw [Cond.holds_lt, hs2Seg.hone]; exact hlt1
        have hst : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) s2
            (s2.set stS0 0) 1 := by wram_exec [hs2Seg.hzero]
        refine ⟨s2.set stS0 0, (ExecWithin.branch_neg hc1 hst).mono (by omega), rfl,
          by change s2.regs stRes = incDP I i j; omega, fun q _ hq0 ↦ by simp [hq0]⟩
    obtain ⟨s3, hs3, hs3mem, hs3Res, hs3Regs⟩ := hmax1
    have hs3Ans : s3.regs stAns = incMaxPrefix I (i * n + j) := by
      rw [hs3Regs _ (by decide) (by decide), hs2Regs _ (by decide)]; exact hAns
    have hdp_le_m : incDP I i j ≤ m := incDP_le_v I i j
    have hans_le_m : incMaxPrefix I (i * n + j) ≤ m :=
      Finset.sup_le fun _ _ ↦ incDP_le_v I _ _
    -- Branch 2: `stAns ← max stAns stRes`
    have hmaxAns : ∃ s4, ExecWithin (B := .standard) w
        (.branch (.lt stAns stRes) (ram[ stAns ← stRes ]) (ram[ stS0 ← stZero ])) s3 s4 3 ∧
        s4.mem = s3.mem ∧ s4.regs stAns = incMaxPrefix I (i * n + j + 1) ∧
        (∀ q : Fin 26, q ≠ stAns → q ≠ stS0 → s4.regs q = s3.regs q) := by
      have hsucc : incMaxPrefix I (i * n + j + 1) =
          max (incMaxPrefix I (i * n + j)) (incDP I i j) := incMaxPrefix_succ I (i := i) hj
      by_cases hltA : s3.regs stAns < s3.regs stRes
      · have hcA : (Cond.lt stAns stRes).Holds s3 := by rw [Cond.holds_lt]; exact hltA
        have hst : ExecWithin (B := .standard) w (ram[ stAns ← stRes ]) s3
            (s3.set stAns (incDP I i j)) 1 := by
          wram_exec [hs3Res]
        refine ⟨s3.set stAns (incDP I i j), (ExecWithin.branch_pos hcA hst).mono (by omega), rfl,
          by change incDP I i j = _; rw [hsucc, hs3Ans, hs3Res] at *; omega,
          fun q hq1 _ ↦ by simp [hq1]⟩
      · have hcA : ¬(Cond.lt stAns stRes).Holds s3 := by rw [Cond.holds_lt]; exact hltA
        have hst : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) s3
            (s3.set stS0 0) 1 := by
          wram_exec [show s3.regs stZero = 0 from by
            rw [hs3Regs _ (by decide) (by decide)]; exact hs2Seg.hzero]
        refine ⟨s3.set stS0 0, (ExecWithin.branch_neg hcA hst).mono (by omega), rfl,
          by change s3.regs stAns = _; rw [hsucc, hs3Ans, hs3Res] at *; omega,
          fun q _ hq0 ↦ by simp [hq0]⟩
    obtain ⟨s4, hs4, hs4mem, hs4Ans, hs4Regs⟩ := hmaxAns
    have hs4mem_eq : s4.mem = x.mem := by rw [hs4mem, hs3mem, hs2mem]; rfl
    have hpres4 : ∀ q : Fin 26, q ≠ stAns → q ≠ stRes → q ≠ stS0 →
        s4.regs q = s2.regs q := fun q hA hR h0 ↦ by
      rw [hs4Regs q hA h0, hs3Regs q hR h0]
    have hs4Env : IncEnv I s4 :=
      hEnv.of_mem_eq hs4mem_eq
        ⟨(hpres4 _ (by decide) (by decide) (by decide)).trans hs2Seg.hm,
         (hpres4 _ (by decide) (by decide) (by decide)).trans hs2Seg.hn,
         (hpres4 _ (by decide) (by decide) (by decide)).trans hs2Seg.htwoN,
         (hpres4 _ (by decide) (by decide) (by decide)).trans hs2Seg.hbase,
         (hpres4 _ (by decide) (by decide) (by decide)).trans hs2Seg.hone,
         (hpres4 _ (by decide) (by decide) (by decide)).trans hs2Seg.htwo,
         (hpres4 _ (by decide) (by decide) (by decide)).trans hs2Seg.hzero⟩
        ((hpres4 _ (by decide) (by decide) (by decide)).trans
          ((hs2Regs _ (by decide)).trans hEnv.hv))
        ((hpres4 _ (by decide) (by decide) (by decide)).trans
          ((hs2Regs _ (by decide)).trans hEnv.hw))
        ((hpres4 _ (by decide) (by decide) (by decide)).trans
          ((hs2Regs _ (by decide)).trans hEnv.hgc))
    have hs4I : s4.regs stI = i :=
      (hpres4 _ (by decide) (by decide) (by decide)).trans ((hs2Regs _ (by decide)).trans hI)
    have hs4J : s4.regs stJ = j :=
      (hpres4 _ (by decide) (by decide) (by decide)).trans ((hs2Regs _ (by decide)).trans hJ)
    have hs4Res : s4.regs stRes = incDP I i j := by
      rw [hs4Regs _ (by decide) (by decide), hs3Res]
    -- Branch 3: `if stRes < stM then incPushCode`
    by_cases hpm : incDP I i j < m
    · have hcP : (Cond.lt stRes stM).Holds s4 := by
        rw [Cond.holds_lt, hs4Res, hs4Env.seg.hm]; exact hpm
      have hp1 : 1 ≤ incDP I i j := one_le_incDP_of_eq hi hj heq
      obtain ⟨y, hy, hyMat, hyEnv, hyI, hyJ, hyAns⟩ :=
        exec_incPush hw hi hj hp1 hpm hs4Env hs4I hs4J hs4Res (hs4mem_eq ▸ hMat)
      have hall : ExecWithin w incCellBody x y
          ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 58 + 36) + 55) :=
        (hload.seq (ExecWithin.branch_pos hcMatch
          (hset.seq (hs2.seq (hs3.seq (hs4.seq (ExecWithin.branch_pos hcP hy))))))).mono
          (by nlinarith)
      set cgc := I.gc[incDP I i j - 1]'(by have := I.hgc_len; omega)
      have hvalid := I.hgc_valid cgc (List.getElem_mem _)
      have hlu : cgc.lower ≤ cgc.upper := hvalid.1
      refine ⟨y, _, hall, hyMat, fun r hr c hc ↦ ?_, hyEnv, hyI, hyJ, hyAns.trans hs4Ans⟩
      rw [segQueryVal_segUpdateTable T hm hn (by omega) (Nat.min_le_left _ _)
        (by omega) (Nat.min_le_left _ _) hr hc, hSpec r hr c hc]
      have hstep := incSegSpec_succ I hi hj hr hc
      dsimp only at hstep
      rw [dite_eq_left (⟨heq, hpm⟩ : I.v[i] = I.w[j] ∧ incDP I i j < m)] at hstep
      exact hstep.symm
    · have hcP : ¬(Cond.lt stRes stM).Holds s4 := by
        rw [Cond.holds_lt, hs4Res, hs4Env.seg.hm]; exact hpm
      have hnoop : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) s4
          (s4.set stS0 0) 1 := by wram_exec [hs4Env.seg.hzero]
      let y := s4.set stS0 0
      have hall : ExecWithin w incCellBody x y
          ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 58 + 36) + 55) :=
        (hload.seq (ExecWithin.branch_pos hcMatch
          (hset.seq (hs2.seq (hs3.seq (hs4.seq (ExecWithin.branch_neg hcP hnoop))))))).mono
          (by nlinarith)
      have hyEnv : IncEnv I y :=
        hs4Env.of_mem_eq rfl
          ⟨hs4Env.seg.hm, hs4Env.seg.hn, hs4Env.seg.htwoN, hs4Env.seg.hbase,
           hs4Env.seg.hone, hs4Env.seg.htwo, hs4Env.seg.hzero⟩
          hs4Env.hv hs4Env.hw hs4Env.hgc
      refine ⟨y, T, hall, hs4mem_eq ▸ hMat, fun r hr c hc ↦ ?_, hyEnv, hs4I, hs4J, hs4Ans⟩
      rw [hSpec r hr c hc]
      have hstep := incSegSpec_succ I hi hj hr hc
      dsimp only at hstep
      rw [dite_eq_right (show ¬(I.v[i] = I.w[j] ∧ incDP I i j < m) from fun h ↦ hpm h.2)] at hstep
      exact hstep.symm
  · have hcMatch : ¬(Cond.eq stS0 stS1).Holds s0 := by rw [Cond.holds_eq]; exact heq
    have hnoop : ExecWithin (B := .standard) w (ram[ stS0 ← stZero ]) s0
        (s0.set stS0 0) 1 := by wram_exec [hs0Env.seg.hzero]
    let y := s0.set stS0 0
    have hall : ExecWithin w incCellBody x y
        ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 58 + 36) + 55) :=
      (hload.seq (ExecWithin.branch_neg hcMatch hnoop)).mono (by nlinarith)
    have hyEnv : IncEnv I y :=
      hs0Env.of_mem_eq rfl
        ⟨hs0Env.seg.hm, hs0Env.seg.hn, hs0Env.seg.htwoN, hs0Env.seg.hbase,
         hs0Env.seg.hone, hs0Env.seg.htwo, hs0Env.seg.hzero⟩
        hs0Env.hv hs0Env.hw hs0Env.hgc
    have hdp0 : incDP I i j = 0 := incDP_eq_zero_of_ne hi hj heq
    refine ⟨y, T, hall, hMat, fun r hr c hc ↦ ?_, hyEnv, hI, hJ, ?_⟩
    · rw [hSpec r hr c hc]
      have hstep := incSegSpec_succ I hi hj hr hc
      dsimp only at hstep
      rw [dite_eq_right (show ¬(I.v[i] = I.w[j] ∧ incDP I i j < m) from fun h ↦ heq h.1)] at hstep
      exact hstep.symm
    · change x.regs stAns = _
      rw [incMaxPrefix_succ I hj, hdp0, max_eq_left (Nat.zero_le _), hAns]

/-- Full execution certificate for `lcsmcIncProgram` on any increasing `LCS-MC` instance. -/
public theorem computesInTime_lcsmcIncProgram :
    lcsmcIncProgram.ComputesInTime
      (fun _ (I : { I : LCSMCInstance // IsIncreasingGC I.gc }) ↦ I.1.encode)
      (fun I _ ↦
        let m := I.1.v.length
        let n := I.1.w.length
        m * n * ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 58 + 36) + 58) + 6 * m + 20)
      (fun I w ↦ I.1.FitsWidth w)
      (fun I ↦ lcsMCLength I.1.v I.1.w I.1.gc) := by
  unfold lcsmcIncProgram
  refine lcsmcIncCode.computesInTime_program
    (encode := fun _ (I : { I : LCSMCInstance // IsIncreasingGC I.gc }) ↦ I.1.encode)
    (time := fun I _ ↦
      let m := I.1.v.length
      let n := I.1.w.length
      m * n * ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 58 + 36) + 58) + 6 * m + 19)
    (allowed := fun I w ↦ I.1.FitsWidth w)
    (f := fun I ↦ lcsMCLength I.1.v I.1.w I.1.gc) stAns fun ⟨I, hinc⟩ w hw _ ↦ ?_
  set m := I.v.length
  set n := I.w.length
  have hFitBig : Fits w (8 * m * n + 4 * m + 4 * n + 32) := hw.1
  have hm_mem : (Data.init I.encode : Data 26).mem 1 = m := I.init_mem_m
  have hn_mem : (Data.init I.encode : Data 26).mem 2 = n := I.init_mem_n
  have hsetup : ExecWithin w incSetup (.init I.encode)
      ((((((((((((((Data.init I.encode : Data 26).set stZero 0).set stOne 1).set stTwo 2).set
        stM m).set stN n).set stTwoN (n + n)).set stVBase 3).set stWBase (3 + m)).set
        stGCBase (3 + m + n)).set stBase (m + m)).set stBase (3 + m + n + (m + m))).set
        stAns 0).set stI 0) 13 := by
    unfold incSetup
    wram_exec [hm_mem, hn_mem]
  let s0 := (((((((((((((Data.init I.encode : Data 26).set stZero 0).set stOne 1).set
    stTwo 2).set stM m).set stN n).set stTwoN (n + n)).set stVBase 3).set stWBase (3 + m)).set
    stGCBase (3 + m + n)).set stBase (m + m)).set stBase (3 + m + n + (m + m))).set
    stAns 0).set stI 0
  have hEnv0 : IncEnv I s0 :=
    ⟨⟨rfl, rfl, by change n + n = 2 * n; omega,
      by change 3 + m + n + (m + m) = incSegBase m n; unfold incSegBase; omega,
      rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ _ ↦ rfl⟩
  have hMat0 : MatAt (incSegBase m n) (2 * m) (2 * n) (fun _ _ ↦ 0) s0.mem :=
    matAt_zero_init (r := 26) (by rw [I.length_encode]; unfold incSegBase; omega)
  let B_cell := (Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 58 + 36) + 58
  let P_out (i : ℕ) (st : Data 26) : Prop :=
    i ≤ m ∧ IncEnv I st ∧ st.regs stI = i ∧ st.regs stAns = incMaxPrefix I (i * n) ∧
    ∃ T, MatAt (incSegBase m n) (2 * m) (2 * n) T st.mem ∧
      ∀ r < m, ∀ c < n, segQueryVal T m n r c = incSegSpec I (i * n) r c
  have hOuter := ExecWithin.loop_count
    (index := stI) (limit := stM) (body := incOuterLoopBody)
    (T := n * B_cell + 4) (N := m) (P := P_out)
    (hlimit := fun _ h ↦ h.2.1.seg.hm)
    (hbody := fun s hs hi ↦ by
      set i := s.regs stI with hi_eq
      rcases hs with ⟨_, hsEnv, _, hsAns, T0, hMatS, hSpecS⟩
      have hsetJ : ExecWithin (B := .standard) w (ram[ stJ ← #0 ]) s (s.set stJ 0) 1 := by
        wram_exec
      let t0 := s.set stJ 0
      have ht0Env : IncEnv I t0 :=
        hsEnv.of_mem_eq rfl
          ⟨hsEnv.seg.hm, hsEnv.seg.hn, hsEnv.seg.htwoN, hsEnv.seg.hbase,
           hsEnv.seg.hone, hsEnv.seg.htwo, hsEnv.seg.hzero⟩
          hsEnv.hv hsEnv.hw hsEnv.hgc
      let P_in (j : ℕ) (st : Data 26) : Prop :=
        j ≤ n ∧ IncEnv I st ∧ st.regs stI = i ∧ st.regs stJ = j ∧
        st.regs stAns = incMaxPrefix I (i * n + j) ∧
        ∃ T, MatAt (incSegBase m n) (2 * m) (2 * n) T st.mem ∧
          ∀ r < m, ∀ c < n, segQueryVal T m n r c = incSegSpec I (i * n + j) r c
      have hInner := ExecWithin.loop_count
        (index := stJ) (limit := stN) (body := incInnerLoopBody)
        (T := B_cell - 2) (N := n) (P := P_in)
        (hlimit := fun _ h ↦ h.2.1.seg.hn)
        (hbody := fun u hu hj ↦ by
          set j := u.regs stJ with hj_eq
          rcases hu with ⟨_, huEnv, huI, _, huAns, Tu, hMatU, hSpecU⟩
          obtain ⟨u1, Tu', hu1, hMatU1, hSpecU1, hu1Env, hu1I, hu1J, hu1Ans⟩ :=
            exec_incCellBody hinc hw hi hj huEnv huI hj_eq.symm huAns hMatU hSpecU
          have hincJ : ExecWithin w (ram[ stJ ← stJ + stOne ]) u1 (u1.set stJ (j + 1)) 1 := by
            wram_exec [hu1J, hu1Env.seg.hone]
          let u2 := u1.set stJ (j + 1)
          have hu2Env : IncEnv I u2 :=
            hu1Env.of_mem_eq rfl
              ⟨hu1Env.seg.hm, hu1Env.seg.hn, hu1Env.seg.htwoN, hu1Env.seg.hbase,
               hu1Env.seg.hone, hu1Env.seg.htwo, hu1Env.seg.hzero⟩
              hu1Env.hv hu1Env.hw hu1Env.hgc
          exact ⟨u2, (hu1.seq hincJ).mono (by dsimp only [B_cell, m, n]; omega),
            ⟨by omega, hu2Env, hu1I, rfl, hu1Ans, Tu', hMatU1, hSpecU1⟩, rfl⟩)
        (x := t0) (by change 0 ≤ n; omega)
        (by
          have ht0J : t0.regs stJ = 0 := rfl
          rw [ht0J]
          exact ⟨Nat.zero_le _, ht0Env, hi_eq.symm, rfl,
            by change s.regs stAns = _; simpa using hsAns, T0, hMatS,
            by simpa using hSpecS⟩)
      obtain ⟨t1, ht1, ht1P, _⟩ := hInner
      rcases ht1P with ⟨_, ht1Env, ht1I, _, ht1Ans, T1, hMat1, hSpec1⟩
      have hincI : ExecWithin w (ram[ stI ← stI + stOne ]) t1 (t1.set stI (i + 1)) 1 := by
        wram_exec [ht1I, ht1Env.seg.hone]
      let t2 := t1.set stI (i + 1)
      have ht2Env : IncEnv I t2 :=
        ht1Env.of_mem_eq rfl
          ⟨ht1Env.seg.hm, ht1Env.seg.hn, ht1Env.seg.htwoN, ht1Env.seg.hbase,
           ht1Env.seg.hone, ht1Env.seg.htwo, ht1Env.seg.hzero⟩
          ht1Env.hv ht1Env.hw ht1Env.hgc
      have hmul_idx : i * n + n = (i + 1) * n := by ring
      have ht0J : t0.regs stJ = 0 := rfl
      refine ⟨t2, (hsetJ.seq (ht1.seq hincI)).mono ?_,
        ⟨by omega, ht2Env, rfl, by change t1.regs stAns = _; simpa [hmul_idx] using ht1Ans,
         T1, hMat1, by simpa [hmul_idx] using hSpec1⟩, rfl⟩
      rw [ht0J, Nat.sub_zero]
      have hBc : B_cell - 2 + 2 = B_cell := by dsimp only [B_cell]; omega
      rw [hBc]; omega)
    (x := s0) (by change 0 ≤ m; omega)
    (by
      have hs0I : s0.regs stI = 0 := rfl
      rw [hs0I]
      exact ⟨Nat.zero_le _, hEnv0, rfl, by change 0 = _; simp [incMaxPrefix_zero],
        fun _ _ ↦ 0, hMat0, fun r hr c hc ↦ by
          rw [segQueryVal_zero, zero_mul, incSegSpec_zero]⟩)
  obtain ⟨y, hy, hyP, _⟩ := hOuter
  have hs0I : s0.regs stI = 0 := rfl
  rw [hs0I, Nat.sub_zero] at hy
  have hExec : ExecWithin w lcsmcIncCode (.init I.encode) y (m * n * B_cell + 6 * m + 19) :=
    (hsetup.seq hy).mono (by
      have h1 : m * (n * B_cell + 4 + 2) = m * n * B_cell + 6 * m := by ring
      omega)
  exact ⟨y, hExec, by
    change y.regs stAns = lcsMCLength I.v I.w I.gc
    rw [hyP.2.2.2.1, incMaxPrefix_full_eq_lcsMCLength]⟩

/-- **Lemma 3 (`lem:inc`, `main.tex:343-345`)**: `LCS-MC-INC` is uniformly computable on a
standard-basis Word-RAM in `O(m n (log m + 1) (log n + 1) + m + 1)` instructions. -/
public theorem uniformComputableInTime_lcsMCInc :
    UniformComputableInTime .standard
      (fun I : { I : LCSMCInstance // IsIncreasingGC I.gc } ↦ lcsMCLength I.1.v I.1.w I.1.gc)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦
        let m := I.1.v.length
        let n := I.1.w.length
        m * n * ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 58 + 36) + 58) + 6 * m + 20)
      (fun I w ↦ I.1.FitsWidth w) :=
  ⟨26, lcsmcIncProgram, computesInTime_lcsmcIncProgram, fun I ↦ LCSMCInstance.inputAdmissible I.1⟩

/-- Exact `O(N log² N)` specialization of Lemma 3 (`lem:inc`, `main.tex:343-345`) for non-empty
strings with `N = |v| * |w| ≥ 2` (so `Nat.log 2 N ≥ 1`). -/
public theorem uniformComputableInTime_lcsMCInc_pos :
    UniformComputableInTime .standard
      (fun I : { I : LCSMCInstance //
          IsIncreasingGC I.gc ∧ 1 ≤ I.v.length ∧ 1 ≤ I.w.length ∧
          2 ≤ I.v.length * I.w.length } ↦
        lcsMCLength I.1.v I.1.w I.1.gc)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦
        let N := I.1.v.length * I.1.w.length
        900 * N * (Nat.log 2 N) ^ 2)
      (fun I w ↦ I.1.FitsWidth w) := by
  refine ⟨26, lcsmcIncProgram, ?_, fun I ↦ LCSMCInstance.inputAdmissible I.1⟩
  intro ⟨I, hinc, hm, hn, hN2⟩ w hw hfit
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsmcIncProgram ⟨I, hinc⟩ w hw hfit
  refine ⟨t, ht, htle.trans ?_⟩
  set m := I.v.length
  set n := I.w.length
  set N := m * n
  have hmN : m ≤ N := Nat.le_mul_of_pos_right m hn
  have hnN : n ≤ N := Nat.le_mul_of_pos_left n hm
  have hlogm : Nat.log 2 m ≤ Nat.log 2 N := Nat.log_mono_right hmN
  have hlogn : Nat.log 2 n ≤ Nat.log 2 N := Nat.log_mono_right hnN
  have hlogN1 : 1 ≤ Nat.log 2 N := by
    have h22 : Nat.log 2 2 = 1 := by decide
    have := Nat.log_mono_right (b := 2) hN2
    omega
  set L := Nat.log 2 N
  have hA : Nat.log 2 m + 2 ≤ 3 * L := by omega
  have hB : (Nat.log 2 n + 2) * 58 + 36 ≤ 210 * L := by omega
  have hAB : (Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 58 + 36) ≤ (3 * L) * (210 * L) :=
    Nat.mul_le_mul hA hB
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  have hNLsq : N ≤ N * L ^ 2 := Nat.le_mul_of_pos_right N hLsq
  have h1 : N * ((Nat.log 2 m + 2) * ((Nat.log 2 n + 2) * 58 + 36) + 58) ≤
      N * (630 * L ^ 2 + 58 * L ^ 2) := by
    apply Nat.mul_le_mul_left N
    nlinarith
  nlinarith

/-- **Theorem 1 (`main.tex:368-370`)**: `LCS-MC` is uniformly solvable on a standard-basis Word-RAM
in `O(N k)` time (`k = lcsMCLength v w gc`), and `LCS-MC-INC` is uniformly solvable in
`O(N log² N)` time. -/
public theorem theorem_1_lcsmc_and_lcsmcInc :
    UniformComputableInTime .standard
      (fun I : { I : LCSMCInstance //
          1 ≤ I.v.length ∧ 1 ≤ I.w.length ∧ 1 ≤ lcsMCLength I.v I.w I.gc } ↦
        lcsMCLength I.1.v I.1.w I.1.gc)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦ 1600 * (I.1.v.length * I.1.w.length) * lcsMCLength I.1.v I.1.w I.1.gc)
      (fun I w ↦ I.1.FitsWidth w) ∧
    UniformComputableInTime .standard
      (fun I : { I : LCSMCInstance //
          IsIncreasingGC I.gc ∧ 1 ≤ I.v.length ∧ 1 ≤ I.w.length ∧
          2 ≤ I.v.length * I.w.length } ↦
        lcsMCLength I.1.v I.1.w I.1.gc)
      (fun _ I ↦ I.1.encode)
      (fun I _ ↦
        let N := I.1.v.length * I.1.w.length
        900 * N * (Nat.log 2 N) ^ 2)
      (fun I w ↦ I.1.FitsWidth w) :=
  ⟨uniformComputableInTime_lcsMCLength_pos, uniformComputableInTime_lcsMCInc_pos⟩

/-- Non-vacuity witness for Lemma 3 / Theorem 1 on a concrete non-degenerate `LCS-MC-INC` instance
with strictly increasing gap constraints `[(1, 1), (0, 1), (0, 3)]`, `|v| = 4`, `|w| = 5`, and
`lcsMCLength = 3`. -/
public theorem lcsmcInc_nonvacuity_witness :
    ∃ (I : LCSMCInstance),
      IsIncreasingGC I.gc ∧ I.v.length = 4 ∧ I.w.length = 5 ∧ lcsMCLength I.v I.w I.gc = 3 ∧
      ∃ w, I.FitsWidth w ∧
        ∃ t, Executes w lcsmcIncProgram (.init I.encode) 3 t ∧
          t ≤ 900 * (I.v.length * I.w.length) * (Nat.log 2 (I.v.length * I.w.length)) ^ 2 := by
  let I : LCSMCInstance := {
    v := [1, 8, 2, 3]
    w := [1, 9, 2, 7, 3]
    gc := [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩]
    hmn := by decide
    hgc_len := rfl
    hgc_valid := by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  }
  have hinc : IsIncreasingGC I.gc := by
    intro i hi
    have hlen : I.gc.length = 3 := rfl
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl <;> exact ⟨by simp [I], by simp [I]⟩
  have hle3 : lcsMCLength I.v I.w I.gc ≤ 3 := by
    have hG := isGreatest_lcsMCLength I.v I.w I.gc
    by_contra hgt
    have h4 : HasCommonGCSubseqOfLen I.v I.w I.gc 4 :=
      hasCommonGCSubseqOfLen_mono (by omega) hG.1
    obtain ⟨s, hs, ⟨ev, hev, _⟩, ⟨ew, hew, _⟩⟩ := h4
    have h1v : (ev ⟨1, by omega⟩).1 = 1 := by
      have h0 : (ev ⟨0, by omega⟩).1 < (ev ⟨1, by omega⟩).1 :=
        ev.lt_iff_lt.mpr (show (⟨0, by omega⟩ : Fin s.length) < ⟨1, by omega⟩ from
          Fin.lt_def.mpr (by simp))
      have h1 : (ev ⟨1, by omega⟩).1 < (ev ⟨2, by omega⟩).1 :=
        ev.lt_iff_lt.mpr (show (⟨1, by omega⟩ : Fin s.length) < ⟨2, by omega⟩ from
          Fin.lt_def.mpr (by simp))
      have h2 : (ev ⟨2, by omega⟩).1 < (ev ⟨3, by omega⟩).1 :=
        ev.lt_iff_lt.mpr (show (⟨2, by omega⟩ : Fin s.length) < ⟨3, by omega⟩ from
          Fin.lt_def.mpr (by simp))
      have hlt3 := (ev ⟨3, by omega⟩).2
      simp only [I, List.length_cons, List.length_nil] at hlt3
      omega
    have hmem8 : 8 ∈ I.w := by
      have h1 := congrArg (fun l ↦ l[1]?) (hev.trans hew.symm)
      have hl1 : 1 < (subseqOf I.v ev).length := by simp [hs]
      have hl2 : 1 < (subseqOf I.w ew).length := by simp [hs]
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, Option.some.injEq,
        getElem_subseqOf, getElem_subseqOf] at h1
      have hval : I.v[(ev ⟨1, by omega⟩).1] = 8 := by simp [h1v, I]
      rw [hval] at h1
      rw [h1]; exact List.getElem_mem _
    simp [I] at hmem8
  have hge3 : 3 ≤ lcsMCLength I.v I.w I.gc := by
    have h3 : HasCommonGCSubseqOfLen I.v I.w I.gc 3 := by
      let fv : Fin 3 → ℕ := ![0, 2, 3]
      let fw : Fin 3 → ℕ := ![0, 2, 4]
      let ev : Fin 3 ↪o Fin 4 :=
        ⟨⟨fun r ↦ ⟨fv r, by fin_cases r <;> decide⟩,
          fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [fv] at h ⊢⟩,
          fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
      let ew : Fin 3 ↪o Fin 5 :=
        ⟨⟨fun r ↦ ⟨fw r, by fin_cases r <;> decide⟩,
          fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [fw] at h ⊢⟩,
          fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
      refine ⟨[1, 2, 3], rfl, ⟨ev, ?_, ?_⟩, ⟨ew, ?_, ?_⟩⟩
      · apply List.ext_getElem
        · simp
        · intro r hr1 _
          rw [getElem_subseqOf]
          rcases (show r = 0 ∨ r = 1 ∨ r = 2 by simp at hr1; omega) with rfl | rfl | rfl <;> rfl
      · refine ⟨by decide, fun r hr _ ↦ ?_⟩
        rcases (show r = 0 ∨ r = 1 by simp at hr; omega) with rfl | rfl
        · change 1 ≤ 2 - 0 - 1 ∧ 2 - 0 - 1 ≤ 1; omega
        · change 0 ≤ 3 - 2 - 1 ∧ 3 - 2 - 1 ≤ 1; omega
      · apply List.ext_getElem
        · simp
        · intro r hr1 _
          rw [getElem_subseqOf]
          rcases (show r = 0 ∨ r = 1 ∨ r = 2 by simp at hr1; omega) with rfl | rfl | rfl <;> rfl
      · refine ⟨by decide, fun r hr _ ↦ ?_⟩
        rcases (show r = 0 ∨ r = 1 by simp at hr; omega) with rfl | rfl
        · change 1 ≤ 2 - 0 - 1 ∧ 2 - 0 - 1 ≤ 1; omega
        · change 0 ≤ 4 - 2 - 1 ∧ 4 - 2 - 1 ≤ 1; omega
    exact (isGreatest_lcsMCLength I.v I.w I.gc).2 h3
  have hlcs : lcsMCLength I.v I.w I.gc = 3 := by omega
  obtain ⟨w, hw, hif⟩ := LCSMCInstance.inputAdmissible I
  obtain ⟨t, ht, htle⟩ := computesInTime_lcsmcIncProgram ⟨I, hinc⟩ w hw hif
  refine ⟨I, hinc, rfl, rfl, hlcs, w, hw, t, hlcs ▸ ht, htle.trans ?_⟩
  simp only [I, List.length_cons, List.length_nil]
  decide

end Papers.arxiv_2304_05270
